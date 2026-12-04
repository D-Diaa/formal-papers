module

public import PaperLib.Probability.StochasticProcess.GaussianJet

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Derivative Covariance Identities and Stochastic Independence for Smooth Gaussian Fields

This module proves the core second-order jet covariance identities and stochastic independence
results for smooth centered Gaussian random fields (`IsSmoothGaussianField`), together with
non-vacuity witnesses separating unit-variance, stationary, isotropic, nonstationary, and
uncentered fields.

For the foundational `L²` closure of Gaussian laws, pathwise gradient/Hessian calculus, and
automatic joint `2`-jet Gaussianity, see `PaperLib.Probability.StochasticProcess.GaussianJet`.

## Main declarations

* `IsSmoothGaussianField.integral_mul_fieldGrad_eq_zero_of_const_sq`,
  `IsSmoothGaussianField.integral_mul_fieldGrad_eq_zero_of_unit_variance`,
  `IsSmoothGaussianField.indepFun_eval_fieldGrad_of_unit_variance`,
  `IsSmoothGaussianField.integral_mul_fieldHessian_eq_neg_integral_fieldGrad_mul_of_unit_variance`:
  field–gradient orthogonality, independence of `X(t)` and `∇X(t)`, and the
  `Cov(X(t), ∇²X(t)_{i,j}) = -Cov(∇X(t)_i, ∇X(t)_j)` identity under constant variance.
* `IsSmoothGaussianField.integral_mul_fieldGrad_eq_zero_of_stationary`,
  `IsSmoothGaussianField.integral_fieldGrad_mul_fieldGrad_eq_of_stationary`,
  `IsSmoothGaussianField.integral_fieldGrad_mul_fieldHessian_eq_zero_of_stationary`,
  `IsSmoothGaussianField.indepFun_fieldGrad_eval_prod_fieldHessian_of_stationary`,
  `IsSmoothGaussianField.integral_fieldHessian_mul_fieldHessian_exchange_of_stationary`,
  `IsSmoothGaussianField.integral_fieldHessian_diag_mul_diag_eq_sq_of_stationary`:
  stationary jet covariance identities, stochastic independence of `∇X(t)` from
  `(X(t), ∇²X(t))`, and the fourth-order Hessian index-exchange identity.
* `IsSmoothGaussianField.integral_fieldGrad_mul_of_isotropic`,
  `IsSmoothGaussianField.integral_mul_fieldHessian_of_isotropic`,
  `IsSmoothGaussianField.integral_fieldHessian_mul_of_isotropic`:
  explicit isotropic gradient, field–Hessian, and GOE-type Hessian fourth-moment formulas in terms
  of `deriv φ 0` and `deriv (deriv φ) 0`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Derivative covariance and independence identities: unit variance, stationarity, isotropy -/

section CovarianceIdentities

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {N : ℕ}

namespace IsSmoothGaussianField

variable {X : EuclideanSpace ℝ (Fin N) → Ω → ℝ}

/-- Pointwise bound on `‖X s ω‖` on `{‖s‖ ≤ R}` from the local `L²` envelope. -/
private lemma norm_eval_le_of_ball {R : ℝ} {M : Ω → ℝ}
    (hM : ∀ k ≤ 3, ∀ s, ‖s‖ ≤ R → ∀ ω, ‖iteratedFDeriv ℝ k (X · ω) s‖ ≤ M ω)
    {s : EuclideanSpace ℝ (Fin N)} (hs : ‖s‖ ≤ R) (ω : Ω) :
    ‖X s ω‖ ≤ M ω := by
  simpa only [norm_iteratedFDeriv_zero] using hM 0 (by decide) s hs ω

/-- Pointwise bound on `‖fieldGrad X s ω j‖` on `{‖s‖ ≤ R}` from the local `L²` envelope. -/
private lemma norm_fieldGrad_le_of_ball {R : ℝ} {M : Ω → ℝ}
    (hM : ∀ k ≤ 3, ∀ s, ‖s‖ ≤ R → ∀ ω, ‖iteratedFDeriv ℝ k (X · ω) s‖ ≤ M ω)
    {s : EuclideanSpace ℝ (Fin N)} (hs : ‖s‖ ≤ R) (j : Fin N) (ω : Ω) :
    ‖fieldGrad X s ω j‖ ≤ M ω := by
  calc
    ‖fieldGrad X s ω j‖ = ‖fderiv ℝ (X · ω) s (EuclideanSpace.single j 1)‖ := rfl
    _ ≤ ‖fderiv ℝ (X · ω) s‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
        (fderiv ℝ (X · ω) s).le_opNorm _
    _ ≤ ‖fderiv ℝ (X · ω) s‖ * 1 := by gcongr; exact norm_single_one_le j
    _ ≤ M ω := by rw [mul_one]; exact norm_fderiv_le_of_ball hM hs ω

/-- Pointwise bound on `‖fieldHessian X s ω j k‖` on `{‖s‖ ≤ R}` from the local `L²` envelope. -/
private lemma norm_fieldHessian_le_of_ball (hX : IsSmoothGaussianField X P) {R : ℝ} {M : Ω → ℝ}
    (hM : ∀ k ≤ 3, ∀ s, ‖s‖ ≤ R → ∀ ω, ‖iteratedFDeriv ℝ k (X · ω) s‖ ≤ M ω)
    {s : EuclideanSpace ℝ (Fin N)} (hs : ‖s‖ ≤ R) (j k : Fin N) (ω : Ω) :
    ‖fieldHessian X s ω j k‖ ≤ M ω := by
  rw [fieldHessian_eq_fderiv_fieldGrad]
  calc
    ‖fderiv ℝ (fun u ↦ fieldGrad X u ω k) s (EuclideanSpace.single j 1)‖
        ≤ ‖fderiv ℝ (fun u ↦ fieldGrad X u ω k) s‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
          (fderiv ℝ (fun u ↦ fieldGrad X u ω k) s).le_opNorm _
    _ ≤ ‖fderiv ℝ (fun u ↦ fieldGrad X u ω k) s‖ * 1 := by gcongr; exact norm_single_one_le j
    _ ≤ M ω := by rw [mul_one]; exact hX.norm_fderiv_fieldGrad_le_of_ball hM hs k ω

/-- Every third partial derivative `ω ↦ fderiv ℝ (fun u ↦ fieldHessian X u ω k l) t (single j 1)`
of a smooth centered Gaussian field is `P`-almost everywhere strongly measurable. -/
private lemma aestronglyMeasurable_thirdPartial (hX : IsSmoothGaussianField X P)
    (t : EuclideanSpace ℝ (Fin N)) (j k l : Fin N) :
    AEStronglyMeasurable
      (fun ω ↦ fderiv ℝ (fun u ↦ fieldHessian X u ω k l) t (EuclideanSpace.single j 1)) P := by
  let ej : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single j 1
  let Q_n : ℕ → Ω → ℝ := fun n ω ↦ ((n : ℝ) + 1) *
    (fieldHessian X (t + ((n : ℝ) + 1)⁻¹ • ej) ω k l - fieldHessian X t ω k l)
  have hQn_meas : ∀ n, AEStronglyMeasurable (Q_n n) P := fun n ↦
    (((hX.memLp_two_fieldHessian _ k l).sub
      (hX.memLp_two_fieldHessian t k l)).aestronglyMeasurable).const_mul ((n : ℝ) + 1)
  have hpt : ∀ ω, Tendsto (fun n ↦ Q_n n ω) atTop
      (𝓝 (fderiv ℝ (fun u ↦ fieldHessian X u ω k l) t ej)) := fun ω ↦ by
    have hlin : HasDerivAt (fun τ : ℝ ↦ t + τ • ej) ej 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const ej |>.const_add t
    let ev_l : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l 1)
    let ev_kl : (EuclideanSpace ℝ (Fin N) →L[ℝ] (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)) →L[ℝ] ℝ :=
      ev_l.comp (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single k 1))
    have heq_fn : (fun u ↦ fieldHessian X u ω k l) =
        fun u ↦ ev_kl (fderiv ℝ (fderiv ℝ (X · ω)) u) := by
      ext u; exact fieldHessian_eq_sndFDeriv (hX.contDiff_two ω) k l
    have hc2 : ContDiff ℝ 2 (fderiv ℝ (X · ω)) :=
      (hX.contDiff ω).fderiv_right (m := 2) (by norm_num)
    have hdiff_H : DifferentiableAt ℝ (fun u ↦ fieldHessian X u ω k l) t := by
      rw [heq_fn]
      exact ev_kl.differentiableAt.comp t
        (((hc2.contDiffAt).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    have hfd : HasFDerivAt (fun u ↦ fieldHessian X u ω k l)
        (fderiv ℝ (fun u ↦ fieldHessian X u ω k l) t) t := hdiff_H.hasFDerivAt
    have hfd0 : HasFDerivAt (fun u ↦ fieldHessian X u ω k l)
        (fderiv ℝ (fun u ↦ fieldHessian X u ω k l) t) (t + (0 : ℝ) • ej) := by
      simpa only [zero_smul, add_zero] using hfd
    have hd : HasDerivAt (fun τ : ℝ ↦ fieldHessian X (t + τ • ej) ω k l)
        (fderiv ℝ (fun u ↦ fieldHessian X u ω k l) t ej) 0 := by
      have hg : HasFDerivAt (fun u ↦ fieldHessian X u ω k l)
          (fderiv ℝ (fun u ↦ fieldHessian X u ω k l) t) (t + (0 : ℝ) • ej) := hfd0
      exact hg.comp_hasDerivAt (0 : ℝ) hlin
    rw [hasDerivAt_iff_tendsto_slope_zero] at hd
    have hinv_nhds : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_inv_nat_add_one
        (Eventually.of_forall fun n ↦ inv_ne_zero (by positivity))
    have hcomp := hd.comp hinv_nhds
    refine hcomp.congr fun n ↦ ?_
    simp [Q_n, Function.comp_apply, inv_inv, smul_eq_mul]
  exact aestronglyMeasurable_of_tendsto_ae atTop hQn_meas (.of_forall hpt)

/-- General dominated differentiation along `e_i` for expectations of products `Φ(s, ω) * Ψ(s, ω)`
whose values and `e_i`-directional derivatives on `{‖s‖ ≤ ‖t‖ + 1}` are bounded by `K ∈ L²(P)`. -/
private lemma hasDerivAt_integral_mul_along_single
    {Φ Ψ : EuclideanSpace ℝ (Fin N) → Ω → ℝ}
    {t : EuclideanSpace ℝ (Fin N)} {i : Fin N} {K : Ω → ℝ}
    (hK_lp : MemLp K 2 P)
    (hΦ_meas : ∀ s, AEStronglyMeasurable (Φ s) P)
    (hΨ_meas : ∀ s, AEStronglyMeasurable (Ψ s) P)
    (hΦ_diff : ∀ s ω, DifferentiableAt ℝ (Φ · ω) s)
    (hΨ_diff : ∀ s ω, DifferentiableAt ℝ (Ψ · ω) s)
    (hΦ'_meas : AEStronglyMeasurable (fun ω ↦ fderiv ℝ (Φ · ω) t (EuclideanSpace.single i 1)) P)
    (hΨ'_meas : AEStronglyMeasurable (fun ω ↦ fderiv ℝ (Ψ · ω) t (EuclideanSpace.single i 1)) P)
    (hΦ_bd : ∀ s, ‖s‖ ≤ ‖t‖ + 1 → ∀ ω, ‖Φ s ω‖ ≤ K ω)
    (hΨ_bd : ∀ s, ‖s‖ ≤ ‖t‖ + 1 → ∀ ω, ‖Ψ s ω‖ ≤ K ω)
    (hΦ'_bd : ∀ s, ‖s‖ ≤ ‖t‖ + 1 → ∀ ω, ‖fderiv ℝ (Φ · ω) s (EuclideanSpace.single i 1)‖ ≤ K ω)
    (hΨ'_bd : ∀ s, ‖s‖ ≤ ‖t‖ + 1 → ∀ ω, ‖fderiv ℝ (Ψ · ω) s (EuclideanSpace.single i 1)‖ ≤ K ω) :
    HasDerivAt (fun τ : ℝ ↦ ∫ ω, Φ (t + τ • EuclideanSpace.single i 1) ω *
        Ψ (t + τ • EuclideanSpace.single i 1) ω ∂P)
      (∫ ω, (fderiv ℝ (Φ · ω) t (EuclideanSpace.single i 1) * Ψ t ω +
        Φ t ω * fderiv ℝ (Ψ · ω) t (EuclideanSpace.single i 1)) ∂P) 0 := by
  let ei : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single i 1
  let F : ℝ → Ω → ℝ := fun τ ω ↦ Φ (t + τ • ei) ω * Ψ (t + τ • ei) ω
  let F' : ℝ → Ω → ℝ := fun τ ω ↦
    fderiv ℝ (Φ · ω) (t + τ • ei) ei * Ψ (t + τ • ei) ω +
      Φ (t + τ • ei) ω * fderiv ℝ (Ψ · ω) (t + τ • ei) ei
  have hs_ball : ∀ τ ∈ Metric.ball (0 : ℝ) 1, ‖t + τ • ei‖ ≤ ‖t‖ + 1 := fun τ hτ ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hτ
    have h1 : ‖τ • ei‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (norm_single_one_le i) (abs_nonneg τ)).trans
        (by linarith [hτ.le])
    linarith [norm_add_le t (τ • ei)]
  have hK_nonneg : ∀ ω, 0 ≤ K ω := fun ω ↦
    (norm_nonneg (Φ t ω)).trans (hΦ_bd t (by linarith) ω)
  have hF0_int : Integrable (F 0) P := by
    refine (hK_lp.integrable_sq).mono' ((hΦ_meas _).mul (hΨ_meas _)) (.of_forall fun ω ↦ ?_)
    have ht_le : ‖t + (0 : ℝ) • ei‖ ≤ ‖t‖ + 1 := hs_ball 0 (Metric.mem_ball_self zero_lt_one)
    rw [norm_mul]
    calc
      ‖Φ (t + (0 : ℝ) • ei) ω‖ * ‖Ψ (t + (0 : ℝ) • ei) ω‖
          ≤ K ω * K ω := mul_le_mul (hΦ_bd _ ht_le ω) (hΨ_bd _ ht_le ω)
              (norm_nonneg _) (hK_nonneg ω)
      _ = K ω ^ 2 := (sq (K ω)).symm
  have hF'0_meas : AEStronglyMeasurable (F' 0) P := by
    change AEStronglyMeasurable (fun ω ↦ fderiv ℝ (Φ · ω) (t + (0 : ℝ) • ei) ei *
      Ψ (t + (0 : ℝ) • ei) ω + Φ (t + (0 : ℝ) • ei) ω * fderiv ℝ (Ψ · ω) (t + (0 : ℝ) • ei) ei) P
    simp only [zero_smul, add_zero]
    exact (hΦ'_meas.mul (hΨ_meas t)).add ((hΦ_meas t).mul hΨ'_meas)
  have hbound_int : Integrable (fun ω ↦ 2 * K ω ^ 2) P :=
    (hK_lp.integrable_sq).const_mul 2
  have h_diff : ∀ᵐ ω ∂P, ∀ τ ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (F · ω) (F' τ ω) τ :=
    .of_forall fun ω τ _ ↦ by
      have hlin : HasDerivAt (fun u : ℝ ↦ t + u • ei) ei τ := by
        simpa using (hasDerivAt_id τ).smul_const ei |>.const_add t
      have hdΦ : HasDerivAt (fun u : ℝ ↦ Φ (t + u • ei) ω)
          (fderiv ℝ (Φ · ω) (t + τ • ei) ei) τ := by
        have hfd : HasFDerivAt (Φ · ω) (fderiv ℝ (Φ · ω) (t + τ • ei)) (t + τ • ei) :=
          (hΦ_diff (t + τ • ei) ω).hasFDerivAt
        exact hfd.comp_hasDerivAt τ hlin
      have hdΨ : HasDerivAt (fun u : ℝ ↦ Ψ (t + u • ei) ω)
          (fderiv ℝ (Ψ · ω) (t + τ • ei) ei) τ := by
        have hfd : HasFDerivAt (Ψ · ω) (fderiv ℝ (Ψ · ω) (t + τ • ei)) (t + τ • ei) :=
          (hΨ_diff (t + τ • ei) ω).hasFDerivAt
        exact hfd.comp_hasDerivAt τ hlin
      exact hdΦ.mul hdΨ
  have h_bd : ∀ᵐ ω ∂P, ∀ τ ∈ Metric.ball (0 : ℝ) 1, ‖F' τ ω‖ ≤ 2 * K ω ^ 2 :=
    .of_forall fun ω τ hτ ↦ by
      have ht_le := hs_ball τ hτ
      have h1 : ‖fderiv ℝ (Φ · ω) (t + τ • ei) ei * Ψ (t + τ • ei) ω‖ ≤ K ω ^ 2 := by
        rw [norm_mul, sq]
        exact mul_le_mul (hΦ'_bd _ ht_le ω) (hΨ_bd _ ht_le ω) (norm_nonneg _) (hK_nonneg ω)
      have h2 : ‖Φ (t + τ • ei) ω * fderiv ℝ (Ψ · ω) (t + τ • ei) ei‖ ≤ K ω ^ 2 := by
        rw [norm_mul, sq]
        exact mul_le_mul (hΦ_bd _ ht_le ω) (hΨ'_bd _ ht_le ω) (norm_nonneg _) (hK_nonneg ω)
      exact (norm_add_le _ _).trans (by linarith)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (s := Metric.ball (0 : ℝ) 1)
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    (.of_forall fun τ ↦ (hΦ_meas _).mul (hΨ_meas _))
    hF0_int hF'0_meas h_bd hbound_int h_diff).2
  simpa only [F, F', ei, zero_smul, add_zero] using hmain

/-- Single-factor differentiation under the integral sign along `e_i` for `s ↦ ∫ Φ(s, ω) * Y(ω) ∂P`
where `Y ∈ L²(P)` does not depend on `s`. -/
private lemma hasDerivAt_integral_mul_const_right_along_single
    {Φ : EuclideanSpace ℝ (Fin N) → Ω → ℝ} {Y : Ω → ℝ}
    {t : EuclideanSpace ℝ (Fin N)} {i : Fin N} {K : Ω → ℝ}
    (hK_lp : MemLp K 2 P) (hY_lp : MemLp Y 2 P)
    (hΦ_meas : ∀ s, AEStronglyMeasurable (Φ s) P)
    (hΦ_diff : ∀ s ω, DifferentiableAt ℝ (Φ · ω) s)
    (hΦ'_meas : AEStronglyMeasurable (fun ω ↦ fderiv ℝ (Φ · ω) t (EuclideanSpace.single i 1)) P)
    (hΦ_bd : ∀ s, ‖s‖ ≤ ‖t‖ + 1 → ∀ ω, ‖Φ s ω‖ ≤ K ω)
    (hΦ'_bd : ∀ s, ‖s‖ ≤ ‖t‖ + 1 → ∀ ω, ‖fderiv ℝ (Φ · ω) s (EuclideanSpace.single i 1)‖ ≤ K ω) :
    HasDerivAt (fun τ : ℝ ↦ ∫ ω, Φ (t + τ • EuclideanSpace.single i 1) ω * Y ω ∂P)
      (∫ ω, fderiv ℝ (Φ · ω) t (EuclideanSpace.single i 1) * Y ω ∂P) 0 := by
  let K' : Ω → ℝ := fun ω ↦ K ω + ‖Y ω‖
  have hK'_lp : MemLp K' 2 P := hK_lp.add hY_lp.norm
  have hK0 : ∀ ω, 0 ≤ K ω := fun ω ↦ (norm_nonneg (Φ t ω)).trans (hΦ_bd t (by linarith) ω)
  have hd := hasDerivAt_integral_mul_along_single (Ψ := fun _ ω ↦ Y ω) (K := K')
    hK'_lp hΦ_meas (fun _ ↦ hY_lp.aestronglyMeasurable) hΦ_diff (fun _ _ ↦ differentiableAt_const _)
    hΦ'_meas (by simp only [fderiv_fun_const, Pi.zero_apply, zero_apply]
                 exact aestronglyMeasurable_const)
    (fun s hs ω ↦ (hΦ_bd s hs ω).trans (le_add_of_nonneg_right (norm_nonneg _)))
    (fun _ _ ω ↦ le_add_of_nonneg_left (hK0 ω))
    (fun s hs ω ↦ (hΦ'_bd s hs ω).trans (le_add_of_nonneg_right (norm_nonneg _)))
    (fun _ _ ω ↦ by
      simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, norm_zero]
      exact add_nonneg (hK0 ω) (norm_nonneg _))
  simpa using hd

/-- **Orthogonality of field value and gradient under constant variance**: if
`∫ ω, X s ω ^ 2 ∂P = c` is independent of `s`, then `∫ ω, X t ω * fieldGrad X t ω i ∂P = 0`. -/
theorem integral_mul_fieldGrad_eq_zero_of_const_sq (hX : IsSmoothGaussianField X P) {c : ℝ}
    (hvar : ∀ s, ∫ ω, X s ω ^ 2 ∂P = c) (t : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    ∫ ω, X t ω * fieldGrad X t ω i ∂P = 0 := by
  have := hX.isProbabilityMeasure
  obtain ⟨M, hM_lp, hM_bd⟩ := hX.exists_memLp_two_bound (‖t‖ + 1) (by positivity)
  have hd := hasDerivAt_integral_mul_along_single (Φ := X) (Ψ := X) (t := t) (i := i)
    hM_lp
    (fun s ↦ (hX.memLp_two_eval s).aestronglyMeasurable)
    (fun s ↦ (hX.memLp_two_eval s).aestronglyMeasurable)
    (fun s ω ↦ (hX.contDiff ω).differentiable (by norm_num) s)
    (fun s ω ↦ (hX.contDiff ω).differentiable (by norm_num) s)
    (hX.memLp_two_fieldGrad t i).aestronglyMeasurable
    (hX.memLp_two_fieldGrad t i).aestronglyMeasurable
    (fun s hs ω ↦ norm_eval_le_of_ball hM_bd hs ω)
    (fun s hs ω ↦ norm_eval_le_of_ball hM_bd hs ω)
    (fun s hs ω ↦ norm_fieldGrad_le_of_ball hM_bd hs i ω)
    (fun s hs ω ↦ norm_fieldGrad_le_of_ball hM_bd hs i ω)
  have hconst : (fun τ : ℝ ↦ ∫ ω, X (t + τ • EuclideanSpace.single i 1) ω *
      X (t + τ • EuclideanSpace.single i 1) ω ∂P) = fun _ ↦ c := by
    ext τ; simpa only [sq] using hvar (t + τ • EuclideanSpace.single i 1)
  rw [hconst] at hd
  have hzero : ∫ ω, (fieldGrad X t ω i * X t ω + X t ω * fieldGrad X t ω i) ∂P = 0 :=
    hd.unique (hasDerivAt_const 0 c)
  have heq : (fun ω ↦ fieldGrad X t ω i * X t ω + X t ω * fieldGrad X t ω i) =
      fun ω ↦ 2 * (X t ω * fieldGrad X t ω i) := by
    ext ω; ring
  rw [heq, integral_const_mul] at hzero
  linarith

/-- **Unit-variance field–gradient orthogonality**: if `∫ ω, X s ω ^ 2 ∂P = 1` for all `s`, then
`∫ ω, X t ω * fieldGrad X t ω i ∂P = 0`. -/
theorem integral_mul_fieldGrad_eq_zero_of_unit_variance (hX : IsSmoothGaussianField X P)
    (hunit : ∀ s, ∫ ω, X s ω ^ 2 ∂P = 1) (t : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    ∫ ω, X t ω * fieldGrad X t ω i ∂P = 0 :=
  hX.integral_mul_fieldGrad_eq_zero_of_const_sq hunit t i

/-- **Stochastic independence of `X(t)` and `∇X(t)`** under constant unit variance
`∫ ω, X s ω ^ 2 ∂P = 1`. -/
theorem indepFun_eval_fieldGrad_of_unit_variance (hX : IsSmoothGaussianField X P)
    (hunit : ∀ s, ∫ ω, X s ω ^ 2 ∂P = 1) (t : EuclideanSpace ℝ (Fin N)) :
    IndepFun (X t) (fieldGrad X t) P := by
  have := hX.isProbabilityMeasure
  let Idx := Unit ⊕ Fin N ⊕ (Fin N × Fin N)
  let L_pair : (Idx → ℝ) →L[ℝ] (Unit → ℝ) × (Fin N → ℝ) :=
    (ContinuousLinearMap.pi fun _ : Unit ↦ ContinuousLinearMap.proj (Sum.inl ())).prod
      (ContinuousLinearMap.pi fun i : Fin N ↦ ContinuousLinearMap.proj (Sum.inr (Sum.inl i)))
  have hjoint :
      HasGaussianLaw (fun ω ↦ (fun _ : Unit ↦ X t ω, fun i : Fin N ↦ fieldGrad X t ω i)) P :=
    (hX.hasGaussianLaw_jetCoords t).map L_pair
  have hind_pi :
      IndepFun (fun ω (_ : Unit) ↦ X t ω) (fun ω (i : Fin N) ↦ fieldGrad X t ω i) P := by
    refine hjoint.indepFun_of_covariance_eval fun _ i ↦ ?_
    rw [covariance_eq_sub (hX.memLp_two_eval t) (hX.memLp_two_fieldGrad t i),
      hX.integral_eq_zero t, zero_mul, sub_zero]
    exact hX.integral_mul_fieldGrad_eq_zero_of_unit_variance hunit t i
  have h1 : X t = (fun f : Unit → ℝ ↦ f ()) ∘ (fun ω (_ : Unit) ↦ X t ω) := rfl
  have h2 : fieldGrad X t =
      ⇑(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm ∘
        (fun ω (i : Fin N) ↦ fieldGrad X t ω i) := rfl
  rw [h1, h2]
  exact hind_pi.comp (measurable_pi_apply ())
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm.continuous.measurable

/-- **Field–Hessian and gradient covariance identity under constant variance**: if
`∫ ω, X s ω ^ 2 ∂P = c` is independent of `s`, then
`∫ ω, X t ω * fieldHessian X t ω i j ∂P = -∫ ω, fieldGrad X t ω i * fieldGrad X t ω j ∂P`. -/
theorem integral_mul_fieldHessian_eq_neg_integral_fieldGrad_mul_of_const_sq
    (hX : IsSmoothGaussianField X P) {c : ℝ} (hvar : ∀ s, ∫ ω, X s ω ^ 2 ∂P = c)
    (t : EuclideanSpace ℝ (Fin N)) (i j : Fin N) :
    ∫ ω, X t ω * fieldHessian X t ω i j ∂P =
      -∫ ω, fieldGrad X t ω i * fieldGrad X t ω j ∂P := by
  have := hX.isProbabilityMeasure
  obtain ⟨M, hM_lp, hM_bd⟩ := hX.exists_memLp_two_bound (‖t‖ + 1) (by positivity)
  have hd := hasDerivAt_integral_mul_along_single
    (Φ := X) (Ψ := fun s ω ↦ fieldGrad X s ω j) (t := t) (i := i)
    hM_lp
    (fun s ↦ (hX.memLp_two_eval s).aestronglyMeasurable)
    (fun s ↦ (hX.memLp_two_fieldGrad s j).aestronglyMeasurable)
    (fun s ω ↦ (hX.contDiff ω).differentiable (by norm_num) s)
    (fun s ω ↦ by
      let ev : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)
      exact ev.differentiableAt.comp s
        ((((hX.contDiff_two ω).contDiffAt).fderiv_right (m := 1) (by norm_num)).differentiableAt
          one_ne_zero))
    (hX.memLp_two_fieldGrad t i).aestronglyMeasurable
    (hX.memLp_two_fieldHessian t i j).aestronglyMeasurable
    (fun s hs ω ↦ norm_eval_le_of_ball hM_bd hs ω)
    (fun s hs ω ↦ norm_fieldGrad_le_of_ball hM_bd hs j ω)
    (fun s hs ω ↦ norm_fieldGrad_le_of_ball hM_bd hs i ω)
    (fun s hs ω ↦ hX.norm_fieldHessian_le_of_ball hM_bd hs i j ω)
  have hconst : (fun τ : ℝ ↦ ∫ ω, X (t + τ • EuclideanSpace.single i 1) ω *
      fieldGrad X (t + τ • EuclideanSpace.single i 1) ω j ∂P) = fun _ ↦ 0 := by
    ext τ
    exact hX.integral_mul_fieldGrad_eq_zero_of_const_sq hvar _ j
  rw [hconst] at hd
  have hzero : ∫ ω, (fieldGrad X t ω i * fieldGrad X t ω j +
      X t ω * fieldHessian X t ω i j) ∂P = 0 :=
    hd.unique (hasDerivAt_const 0 0)
  have hint1 : Integrable (fun ω ↦ fieldGrad X t ω i * fieldGrad X t ω j) P :=
    (hX.memLp_two_fieldGrad t i).integrable_mul (hX.memLp_two_fieldGrad t j)
  have hint2 : Integrable (fun ω ↦ X t ω * fieldHessian X t ω i j) P :=
    (hX.memLp_two_eval t).integrable_mul (hX.memLp_two_fieldHessian t i j)
  have hsplit := integral_add hint1 hint2
  linarith

/-- **Unit-variance field–Hessian and gradient covariance identity**: if `∫ ω, X s ω ^ 2 ∂P = 1`
for all `s`, then
`∫ ω, X t ω * fieldHessian X t ω i j ∂P = -∫ ω, fieldGrad X t ω i * fieldGrad X t ω j ∂P`. -/
theorem integral_mul_fieldHessian_eq_neg_integral_fieldGrad_mul_of_unit_variance
    (hX : IsSmoothGaussianField X P) (hunit : ∀ s, ∫ ω, X s ω ^ 2 ∂P = 1)
    (t : EuclideanSpace ℝ (Fin N)) (i j : Fin N) :
    ∫ ω, X t ω * fieldHessian X t ω i j ∂P =
      -∫ ω, fieldGrad X t ω i * fieldGrad X t ω j ∂P :=
  hX.integral_mul_fieldHessian_eq_neg_integral_fieldGrad_mul_of_const_sq hunit t i j

/-- Helper: under `L²` convergence `U_n → U` and `V_n → V` on a probability space, expectations of
products `∫ U_n * V_n ∂P` converge to `∫ U * V ∂P`. -/
private lemma tendsto_integral_mul_of_tendsto_eLpNorm
    {U_n V_n : ℕ → Ω → ℝ} {U V : Ω → ℝ}
    (hUn : ∀ n, MemLp (U_n n) 2 P) (hVn : ∀ n, MemLp (V_n n) 2 P)
    (hU : MemLp U 2 P) (hV : MemLp V 2 P)
    (hU_lim : Tendsto (fun n ↦ eLpNorm (U_n n - U) 2 P) atTop (𝓝 0))
    (hV_lim : Tendsto (fun n ↦ eLpNorm (V_n n - V) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, U_n n ω * V_n n ω ∂P) atTop (𝓝 (∫ ω, U ω * V ω ∂P)) := by
  have hHolder : ∀ {f g : Ω → ℝ}, MemLp f 2 P → MemLp g 2 P →
      ‖∫ ω, f ω * g ω ∂P‖ ≤ (eLpNorm f 2 P).toReal * (eLpNorm g 2 P).toReal := by
    intro f g hf hg
    have hp2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    have hf' : MemLp f (ENNReal.ofReal 2) P := by rwa [hp2]
    have hg' : MemLp g (ENNReal.ofReal 2) P := by rwa [hp2]
    have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf' hg'
    have heq_f : (∫ ω, ‖f ω‖ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) = (eLpNorm f 2 P).toReal := by
      rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
      simp only [ENNReal.toReal_ofNat, one_div]
      exact (ENNReal.toReal_ofReal
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)).symm
    have heq_g : (∫ ω, ‖g ω‖ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) = (eLpNorm g 2 P).toReal := by
      rw [hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
      simp only [ENNReal.toReal_ofNat, one_div]
      exact (ENNReal.toReal_ofReal
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)).symm
    calc
      ‖∫ ω, f ω * g ω ∂P‖ ≤ ∫ ω, ‖f ω * g ω‖ ∂P := norm_integral_le_integral_norm _
      _ = ∫ ω, ‖f ω‖ * ‖g ω‖ ∂P := by simp_rw [norm_mul]
      _ ≤ (∫ ω, ‖f ω‖ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) *
            (∫ ω, ‖g ω‖ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) := hcs
      _ = (eLpNorm f 2 P).toReal * (eLpNorm g 2 P).toReal := by rw [heq_f, heq_g]
  have hU_toReal : Tendsto (fun n ↦ (eLpNorm (U_n n - U) 2 P).toReal) atTop (𝓝 0) :=
    ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hU_lim).trans_eq (by simp)
  have hV_toReal : Tendsto (fun n ↦ (eLpNorm (V_n n - V) 2 P).toReal) atTop (𝓝 0) :=
    ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hV_lim).trans_eq (by simp)
  have hVn_norm_lim : Tendsto (fun n ↦ (eLpNorm (V_n n) 2 P).toReal) atTop
      (𝓝 ((eLpNorm V 2 P).toReal)) := by
    have htri : ∀ n, |(eLpNorm (V_n n) 2 P).toReal - (eLpNorm V 2 P).toReal| ≤
        (eLpNorm (V_n n - V) 2 P).toReal := fun n ↦ by
      rw [abs_sub_le_iff]
      constructor
      · have hle : eLpNorm (V_n n) 2 P ≤ eLpNorm (V_n n - V) 2 P + eLpNorm V 2 P := by
          have heq : V_n n = (V_n n - V) + V := by ext ω; simp
          conv_lhs => rw [heq]
          exact eLpNorm_add_le one_le_two
        have hadd := ENNReal.toReal_mono
          (ENNReal.add_ne_top.2 ⟨((hVn n).sub hV).eLpNorm_ne_top, hV.eLpNorm_ne_top⟩) hle
        rw [ENNReal.toReal_add ((hVn n).sub hV).eLpNorm_ne_top hV.eLpNorm_ne_top] at hadd
        linarith
      · have hle : eLpNorm V 2 P ≤ eLpNorm (V_n n) 2 P + eLpNorm (V_n n - V) 2 P := by
          have heq : V = V_n n - (V_n n - V) := by ext ω; simp
          conv_lhs => rw [heq, sub_eq_add_neg]
          exact (eLpNorm_add_le one_le_two).trans_eq (by rw [eLpNorm_neg])
        have hadd := ENNReal.toReal_mono
          (ENNReal.add_ne_top.2 ⟨(hVn n).eLpNorm_ne_top, ((hVn n).sub hV).eLpNorm_ne_top⟩) hle
        rw [ENNReal.toReal_add (hVn n).eLpNorm_ne_top ((hVn n).sub hV).eLpNorm_ne_top] at hadd
        linarith
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by simpa [Real.norm_eq_abs] using htri n)
      hV_toReal
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hrhs_lim : Tendsto (fun n ↦
      (eLpNorm (U_n n - U) 2 P).toReal * (eLpNorm (V_n n) 2 P).toReal +
        (eLpNorm U 2 P).toReal * (eLpNorm (V_n n - V) 2 P).toReal) atTop (𝓝 0) := by
    simpa using (hU_toReal.mul hVn_norm_lim).add (hV_toReal.const_mul (eLpNorm U 2 P).toReal)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hrhs_lim
  have hint_n : Integrable (fun ω ↦ U_n n ω * V_n n ω) P := (hUn n).integrable_mul (hVn n)
  have hint_0 : Integrable (fun ω ↦ U ω * V ω) P := hU.integrable_mul hV
  have hint_1 : Integrable (fun ω ↦ (U_n n - U) ω * V_n n ω) P :=
    ((hUn n).sub hU).integrable_mul (hVn n)
  have hint_2 : Integrable (fun ω ↦ U ω * (V_n n - V) ω) P :=
    hU.integrable_mul ((hVn n).sub hV)
  have hsplit : (∫ ω, U_n n ω * V_n n ω ∂P) - (∫ ω, U ω * V ω ∂P) =
      (∫ ω, (U_n n - U) ω * V_n n ω ∂P) + (∫ ω, U ω * (V_n n - V) ω ∂P) := by
    rw [← integral_sub hint_n hint_0, ← integral_add hint_1 hint_2]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    simp only [Pi.sub_apply]
    ring
  rw [hsplit]
  exact (norm_add_le _ _).trans
    (add_le_add (hHolder ((hUn n).sub hU) (hVn n)) (hHolder hU ((hVn n).sub hV)))

/-- **Stationary field–gradient orthogonality**: if `∫ ω, X t ω * X s ω ∂P = C (t - s)` for all
`t, s`, then `∫ ω, X t ω * fieldGrad X t ω i ∂P = 0`. -/
theorem integral_mul_fieldGrad_eq_zero_of_stationary (hX : IsSmoothGaussianField X P)
    {C : EuclideanSpace ℝ (Fin N) → ℝ}
    (hstat : ∀ t s, ∫ ω, X t ω * X s ω ∂P = C (t - s))
    (t : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    ∫ ω, X t ω * fieldGrad X t ω i ∂P = 0 := by
  refine hX.integral_mul_fieldGrad_eq_zero_of_const_sq (c := C 0) (fun s ↦ ?_) t i
  simpa only [sq, sub_self] using hstat s s

/-- Under translation stationarity `∫ ω, X t ω * X s ω ∂P = C (t - s)`, the gradient covariance
`∫ ω, fieldGrad X s ω i * fieldGrad X s ω j ∂P` does not depend on `s`. -/
theorem integral_fieldGrad_mul_fieldGrad_eq_of_stationary (hX : IsSmoothGaussianField X P)
    {C : EuclideanSpace ℝ (Fin N) → ℝ}
    (hstat : ∀ t s, ∫ ω, X t ω * X s ω ∂P = C (t - s))
    (t s : EuclideanSpace ℝ (Fin N)) (i j : Fin N) :
    ∫ ω, fieldGrad X t ω i * fieldGrad X t ω j ∂P =
      ∫ ω, fieldGrad X s ω i * fieldGrad X s ω j ∂P := by
  have := hX.isProbabilityMeasure
  let h_step : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let D_t : ℕ → Fin N → Ω → ℝ := fun n k ω ↦
    ((n : ℝ) + 1) * (X (t + h_step n • EuclideanSpace.single k 1) ω - X t ω)
  let D_s : ℕ → Fin N → Ω → ℝ := fun n k ω ↦
    ((n : ℝ) + 1) * (X (s + h_step n • EuclideanSpace.single k 1) ω - X s ω)
  have hDt_lp : ∀ n k, MemLp (D_t n k) 2 P := fun n k ↦
    ((hX.memLp_two_eval _).sub (hX.memLp_two_eval t)).const_mul _
  have hDs_lp : ∀ n k, MemLp (D_s n k) 2 P := fun n k ↦
    ((hX.memLp_two_eval _).sub (hX.memLp_two_eval s)).const_mul _
  have hlim_t := tendsto_integral_mul_of_tendsto_eLpNorm
    (fun n ↦ hDt_lp n i) (fun n ↦ hDt_lp n j)
    (hX.memLp_two_fieldGrad t i) (hX.memLp_two_fieldGrad t j)
    (hX.tendsto_eLpNorm_firstDiff_fieldGrad t i)
    (hX.tendsto_eLpNorm_firstDiff_fieldGrad t j)
  have hlim_s := tendsto_integral_mul_of_tendsto_eLpNorm
    (fun n ↦ hDs_lp n i) (fun n ↦ hDs_lp n j)
    (hX.memLp_two_fieldGrad s i) (hX.memLp_two_fieldGrad s j)
    (hX.tendsto_eLpNorm_firstDiff_fieldGrad s i)
    (hX.tendsto_eLpNorm_firstDiff_fieldGrad s j)
  have heq_n : ∀ n, (∫ ω, D_t n i ω * D_t n j ω ∂P) = (∫ ω, D_s n i ω * D_s n j ω ∂P) :=
    fun n ↦ by
      let ei := h_step n • EuclideanSpace.single i (1 : ℝ)
      let ej := h_step n • EuclideanSpace.single j (1 : ℝ)
      have expand : ∀ u : EuclideanSpace ℝ (Fin N),
          (∫ ω, (((n : ℝ) + 1) * (X (u + ei) ω - X u ω)) *
              (((n : ℝ) + 1) * (X (u + ej) ω - X u ω)) ∂P) =
            ((n : ℝ) + 1) ^ 2 *
              (C (ei - ej) - C ei - C (-ej) + C 0) := fun u ↦ by
        have h_alg : (fun ω ↦ (((n : ℝ) + 1) * (X (u + ei) ω - X u ω)) *
              (((n : ℝ) + 1) * (X (u + ej) ω - X u ω))) =
            fun ω ↦ ((n : ℝ) + 1) ^ 2 *
              (X (u + ei) ω * X (u + ej) ω - X (u + ei) ω * X u ω -
                X u ω * X (u + ej) ω + X u ω * X u ω) := by
          ext ω; ring
        have hi1 := (hX.memLp_two_eval (u + ei)).integrable_mul (hX.memLp_two_eval (u + ej))
        have hi2 := (hX.memLp_two_eval (u + ei)).integrable_mul (hX.memLp_two_eval u)
        have hi3 := (hX.memLp_two_eval u).integrable_mul (hX.memLp_two_eval (u + ej))
        have hi4 := (hX.memLp_two_eval u).integrable_mul (hX.memLp_two_eval u)
        rw [h_alg, integral_const_mul]
        have h_add := integral_add ((hi1.sub hi2).sub hi3) hi4
        have h_sub1 := integral_sub (hi1.sub hi2) hi3
        have h_sub2 := integral_sub hi1 hi2
        simp only [Pi.mul_apply, Pi.sub_apply] at h_add h_sub1 h_sub2
        rw [h_add, h_sub1, h_sub2, hstat, hstat, hstat, hstat]
        have hd1 : (u + ei) - (u + ej) = ei - ej := by abel
        have hd2 : (u + ei) - u = ei := by abel
        have hd3 : u - (u + ej) = -ej := by abel
        rw [hd1, hd2, hd3, sub_self]
      exact (expand t).trans (expand s).symm
  simp_rw [heq_n] at hlim_t
  exact tendsto_nhds_unique hlim_t hlim_s

/-- **Stationary gradient–Hessian orthogonality**: if `∫ ω, X t ω * X s ω ∂P = C (t - s)` for all
`t, s`, then `∫ ω, fieldGrad X t ω i * fieldHessian X t ω j k ∂P = 0` for all `i, j, k`. -/
theorem integral_fieldGrad_mul_fieldHessian_eq_zero_of_stationary (hX : IsSmoothGaussianField X P)
    {C : EuclideanSpace ℝ (Fin N) → ℝ}
    (hstat : ∀ t s, ∫ ω, X t ω * X s ω ∂P = C (t - s))
    (t : EuclideanSpace ℝ (Fin N)) (i j k : Fin N) :
    ∫ ω, fieldGrad X t ω i * fieldHessian X t ω j k ∂P = 0 := by
  have := hX.isProbabilityMeasure
  obtain ⟨M, hM_lp, hM_bd⟩ := hX.exists_memLp_two_bound (‖t‖ + 1) (by positivity)
  let B : Fin N → Fin N → Fin N → ℝ := fun a b c ↦
    ∫ ω, fieldGrad X t ω a * fieldHessian X t ω b c ∂P
  have hB_symm : ∀ a b c, B a b c = B a c b := fun a b c ↦ by
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    have hsy : fieldHessian X t ω b c = fieldHessian X t ω c b := by
      have hsymm : (fieldHessian X t ω)ᵀ = fieldHessian X t ω :=
        isSymm_fieldHessian (hX.contDiff_two ω) (t := t)
      have hcb := congrFun (congrFun hsymm c) b
      simpa only [Matrix.transpose_apply] using hcb
    change fieldGrad X t ω a * fieldHessian X t ω b c =
      fieldGrad X t ω a * fieldHessian X t ω c b
    rw [hsy]
  have hB_skew : ∀ a b c, B a b c + B b a c = 0 := fun a b c ↦ by
    have hd := hasDerivAt_integral_mul_along_single
      (Φ := fun s ω ↦ fieldGrad X s ω a) (Ψ := fun s ω ↦ fieldGrad X s ω b) (t := t) (i := c)
      hM_lp
      (fun s ↦ (hX.memLp_two_fieldGrad s a).aestronglyMeasurable)
      (fun s ↦ (hX.memLp_two_fieldGrad s b).aestronglyMeasurable)
      (fun s ω ↦ by
        let ev : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a 1)
        exact ev.differentiableAt.comp s
          ((((hX.contDiff_two ω).contDiffAt).fderiv_right (m := 1) (by norm_num)).differentiableAt
            one_ne_zero))
      (fun s ω ↦ by
        let ev : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b 1)
        exact ev.differentiableAt.comp s
          ((((hX.contDiff_two ω).contDiffAt).fderiv_right (m := 1) (by norm_num)).differentiableAt
            one_ne_zero))
      (hX.memLp_two_fieldHessian t c a).aestronglyMeasurable
      (hX.memLp_two_fieldHessian t c b).aestronglyMeasurable
      (fun s hs ω ↦ norm_fieldGrad_le_of_ball hM_bd hs a ω)
      (fun s hs ω ↦ norm_fieldGrad_le_of_ball hM_bd hs b ω)
      (fun s hs ω ↦ hX.norm_fieldHessian_le_of_ball hM_bd hs c a ω)
      (fun s hs ω ↦ hX.norm_fieldHessian_le_of_ball hM_bd hs c b ω)
    have hconst : (fun τ : ℝ ↦ ∫ ω, fieldGrad X (t + τ • EuclideanSpace.single c 1) ω a *
        fieldGrad X (t + τ • EuclideanSpace.single c 1) ω b ∂P) =
        fun _ ↦ ∫ ω, fieldGrad X t ω a * fieldGrad X t ω b ∂P := by
      ext τ
      exact hX.integral_fieldGrad_mul_fieldGrad_eq_of_stationary hstat _ t a b
    rw [hconst] at hd
    have hzero : ∫ ω, (fieldHessian X t ω c a * fieldGrad X t ω b +
        fieldGrad X t ω a * fieldHessian X t ω c b) ∂P = 0 :=
      hd.unique (hasDerivAt_const 0 _)
    have hint1 : Integrable (fun ω ↦ fieldHessian X t ω c a * fieldGrad X t ω b) P :=
      (hX.memLp_two_fieldHessian t c a).integrable_mul (hX.memLp_two_fieldGrad t b)
    have hint2 : Integrable (fun ω ↦ fieldGrad X t ω a * fieldHessian X t ω c b) P :=
      (hX.memLp_two_fieldGrad t a).integrable_mul (hX.memLp_two_fieldHessian t c b)
    have hsplit := integral_add hint1 hint2
    have hrew1 : (∫ ω, fieldHessian X t ω c a * fieldGrad X t ω b ∂P) = B b c a := by
      refine integral_congr_ae (.of_forall fun ω ↦ mul_comm _ _)
    change (∫ ω, (fieldHessian X t ω c a * fieldGrad X t ω b +
      fieldGrad X t ω a * fieldHessian X t ω c b) ∂P) =
      (∫ ω, fieldHessian X t ω c a * fieldGrad X t ω b ∂P) +
      (∫ ω, fieldGrad X t ω a * fieldHessian X t ω c b ∂P) at hsplit
    change B a b c + B b a c = 0
    rw [← hB_symm b c a, ← hB_symm a c b]
    change (∫ ω, fieldGrad X t ω a * fieldHessian X t ω c b ∂P) + B b c a = 0
    rw [← hrew1]
    linarith
  have h1 := hB_skew i j k
  have h2 := hB_skew j k i
  have h3 := hB_skew k i j
  rw [hB_symm j i k] at h1
  rw [hB_symm k j i] at h2
  rw [hB_symm i k j] at h3
  linarith

/-- **Stochastic independence of `∇X(t)` and `(X(t), ∇²X(t))`** for any smooth centered stationary
Gaussian field. -/
theorem indepFun_fieldGrad_eval_prod_fieldHessian_of_stationary (hX : IsSmoothGaussianField X P)
    {C : EuclideanSpace ℝ (Fin N) → ℝ}
    (hstat : ∀ t s, ∫ ω, X t ω * X s ω ∂P = C (t - s))
    (t : EuclideanSpace ℝ (Fin N)) :
    IndepFun (fieldGrad X t) (fun ω ↦ (X t ω, fieldHessian X t ω)) P := by
  have := hX.isProbabilityMeasure
  let Idx := Unit ⊕ Fin N ⊕ (Fin N × Fin N)
  let Rest := Unit ⊕ (Fin N × Fin N)
  let L_split : (Idx → ℝ) →L[ℝ] (Fin N → ℝ) × (Rest → ℝ) :=
    (ContinuousLinearMap.pi fun i : Fin N ↦ ContinuousLinearMap.proj (Sum.inr (Sum.inl i))).prod
      (ContinuousLinearMap.pi fun r : Rest ↦ match r with
        | .inl () => ContinuousLinearMap.proj (Sum.inl ())
        | .inr p => ContinuousLinearMap.proj (Sum.inr (Sum.inr p)))
  let g_pi : Ω → Fin N → ℝ := fun ω i ↦ fieldGrad X t ω i
  let r_pi : Ω → Rest → ℝ := fun ω r ↦ match r with
    | .inl () => X t ω
    | .inr p => fieldHessian X t ω p.1 p.2
  have hjoint : HasGaussianLaw (fun ω ↦ (g_pi ω, r_pi ω)) P := by
    have heq : (fun ω ↦ (g_pi ω, r_pi ω)) = L_split ∘ (fun ω k ↦ jetCoords X t k ω) := by
      ext ω
      · rfl
      · rename_i r
        rcases r with ⟨⟩ | ⟨j, k⟩ <;> rfl
    rw [heq]
    exact (hX.hasGaussianLaw_jetCoords t).map L_split
  have hind_pi : IndepFun g_pi r_pi P := by
    refine hjoint.indepFun_of_covariance_eval fun i r ↦ ?_
    rcases r with ⟨⟩ | ⟨j, k⟩
    · dsimp only [g_pi, r_pi]
      rw [covariance_eq_sub (hX.memLp_two_fieldGrad t i) (hX.memLp_two_eval t),
        hX.integral_fieldGrad_eq_zero t i, zero_mul, sub_zero]
      change (∫ ω, fieldGrad X t ω i * X t ω ∂P) = 0
      have hcomm : (∫ ω, fieldGrad X t ω i * X t ω ∂P) = ∫ ω, X t ω * fieldGrad X t ω i ∂P :=
        integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
      rw [hcomm]
      exact hX.integral_mul_fieldGrad_eq_zero_of_stationary hstat t i
    · dsimp only [g_pi, r_pi]
      rw [covariance_eq_sub (hX.memLp_two_fieldGrad t i) (hX.memLp_two_fieldHessian t j k),
        hX.integral_fieldGrad_eq_zero t i, zero_mul, sub_zero]
      exact hX.integral_fieldGrad_mul_fieldHessian_eq_zero_of_stationary hstat t i j k
  let φ1 : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm
  let φ2 : (Rest → ℝ) → ℝ × Matrix (Fin N) (Fin N) ℝ :=
    fun f ↦ (f (.inl ()), Matrix.of fun j k ↦ f (.inr (j, k)))
  have hφ1_meas : Measurable φ1 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm.continuous.measurable
  have hφ2_meas : Measurable φ2 :=
    Measurable.prodMk (measurable_pi_apply (Sum.inl () : Rest))
      (Measurable.of_eval_matrix _ fun j k ↦ measurable_pi_apply (Sum.inr (j, k) : Rest))
  exact hind_pi.comp hφ1_meas hφ2_meas

/-- **Fourth-order Hessian exchange identity** for smooth centered stationary Gaussian fields:
`∫ (∇²X(t))_{i, j} (∇²X(t))_{k, l} ∂P = ∫ (∇²X(t))_{i, k} (∇²X(t))_{j, l} ∂P`. -/
theorem integral_fieldHessian_mul_fieldHessian_exchange_of_stationary
    (hX : IsSmoothGaussianField X P)
    {C : EuclideanSpace ℝ (Fin N) → ℝ}
    (hstat : ∀ t s, ∫ ω, X t ω * X s ω ∂P = C (t - s))
    (t : EuclideanSpace ℝ (Fin N)) (i j k l : Fin N) :
    ∫ ω, fieldHessian X t ω i j * fieldHessian X t ω k l ∂P =
      ∫ ω, fieldHessian X t ω i k * fieldHessian X t ω j l ∂P := by
  have := hX.isProbabilityMeasure
  obtain ⟨M, hM_lp, hM_bd⟩ := hX.exists_memLp_two_bound (‖t‖ + 1) (by positivity)
  have hrel : ∀ a b : Fin N,
      (∫ ω, fieldHessian X t ω i a * fieldHessian X t ω b l ∂P) =
        -(∫ ω, fieldGrad X t ω i *
          fderiv ℝ (fun u ↦ fieldHessian X u ω b l) t (EuclideanSpace.single a 1) ∂P) := by
    intro a b
    have hd := hasDerivAt_integral_mul_along_single
      (Φ := fun s ω ↦ fieldGrad X s ω i) (Ψ := fun s ω ↦ fieldHessian X s ω b l)
      (t := t) (i := a) hM_lp
      (fun s ↦ (hX.memLp_two_fieldGrad s i).aestronglyMeasurable)
      (fun s ↦ (hX.memLp_two_fieldHessian s b l).aestronglyMeasurable)
      (fun s ω ↦ by
        let ev : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
        exact ev.differentiableAt.comp s
          ((((hX.contDiff_two ω).contDiffAt).fderiv_right (m := 1) (by norm_num)).differentiableAt
            one_ne_zero))
      (fun s ω ↦ by
        let ev_l : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l 1)
        let ev_bl :
            (EuclideanSpace ℝ (Fin N) →L[ℝ] (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)) →L[ℝ] ℝ :=
          ev_l.comp (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single b 1))
        have heq_fn : (fun u ↦ fieldHessian X u ω b l) =
            fun u ↦ ev_bl (fderiv ℝ (fderiv ℝ (X · ω)) u) := by
          ext u; exact fieldHessian_eq_sndFDeriv (hX.contDiff_two ω) b l
        rw [heq_fn]
        have hc2 : ContDiff ℝ 2 (fderiv ℝ (X · ω)) :=
          (hX.contDiff ω).fderiv_right (m := 2) (by norm_num)
        exact ev_bl.differentiableAt.comp s
          (((hc2.contDiffAt).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero))
      (hX.memLp_two_fieldHessian t a i).aestronglyMeasurable
      (hX.aestronglyMeasurable_thirdPartial t a b l)
      (fun s hs ω ↦ norm_fieldGrad_le_of_ball hM_bd hs i ω)
      (fun s hs ω ↦ hX.norm_fieldHessian_le_of_ball hM_bd hs b l ω)
      (fun s hs ω ↦ hX.norm_fieldHessian_le_of_ball hM_bd hs a i ω)
      (fun s hs ω ↦ by
        calc
          ‖fderiv ℝ (fun u ↦ fieldHessian X u ω b l) s (EuclideanSpace.single a 1)‖
              ≤ ‖fderiv ℝ (fun u ↦ fieldHessian X u ω b l) s‖ *
                  ‖EuclideanSpace.single a (1 : ℝ)‖ :=
                (fderiv ℝ (fun u ↦ fieldHessian X u ω b l) s).le_opNorm _
          _ ≤ ‖fderiv ℝ (fun u ↦ fieldHessian X u ω b l) s‖ * 1 := by
                gcongr; exact norm_single_one_le a
          _ ≤ M ω := by
                rw [mul_one]; exact hX.norm_fderiv_fieldHessian_le_of_ball hM_bd hs b l ω)
    have hconst : (fun τ : ℝ ↦ ∫ ω, fieldGrad X (t + τ • EuclideanSpace.single a 1) ω i *
        fieldHessian X (t + τ • EuclideanSpace.single a 1) ω b l ∂P) = fun _ ↦ 0 := by
      ext τ
      exact hX.integral_fieldGrad_mul_fieldHessian_eq_zero_of_stationary hstat _ i b l
    rw [hconst] at hd
    have hzero : ∫ ω, (fieldHessian X t ω a i * fieldHessian X t ω b l +
        fieldGrad X t ω i *
          fderiv ℝ (fun u ↦ fieldHessian X u ω b l) t (EuclideanSpace.single a 1)) ∂P = 0 :=
      hd.unique (hasDerivAt_const 0 0)
    have hint1 : Integrable (fun ω ↦ fieldHessian X t ω a i * fieldHessian X t ω b l) P :=
      (hX.memLp_two_fieldHessian t a i).integrable_mul (hX.memLp_two_fieldHessian t b l)
    have hthird_lp : MemLp
        (fun ω ↦ fderiv ℝ (fun u ↦ fieldHessian X u ω b l) t (EuclideanSpace.single a 1)) 2 P := by
      refine hM_lp.mono' (hX.aestronglyMeasurable_thirdPartial t a b l) (.of_forall fun ω ↦ ?_)
      have ht_le : ‖t‖ ≤ ‖t‖ + 1 := by linarith
      calc
        ‖fderiv ℝ (fun u ↦ fieldHessian X u ω b l) t (EuclideanSpace.single a 1)‖
            ≤ ‖fderiv ℝ (fun u ↦ fieldHessian X u ω b l) t‖ *
                ‖EuclideanSpace.single a (1 : ℝ)‖ :=
              (fderiv ℝ (fun u ↦ fieldHessian X u ω b l) t).le_opNorm _
        _ ≤ ‖fderiv ℝ (fun u ↦ fieldHessian X u ω b l) t‖ * 1 := by
              gcongr; exact norm_single_one_le a
        _ ≤ M ω := by
              rw [mul_one]; exact hX.norm_fderiv_fieldHessian_le_of_ball hM_bd ht_le b l ω
    have hint2 : Integrable (fun ω ↦ fieldGrad X t ω i *
        fderiv ℝ (fun u ↦ fieldHessian X u ω b l) t (EuclideanSpace.single a 1)) P :=
      (hX.memLp_two_fieldGrad t i).integrable_mul hthird_lp
    have hsplit := integral_add hint1 hint2
    have hsymm_ai : (∫ ω, fieldHessian X t ω a i * fieldHessian X t ω b l ∂P) =
        ∫ ω, fieldHessian X t ω i a * fieldHessian X t ω b l ∂P := by
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      have hsy : fieldHessian X t ω a i = fieldHessian X t ω i a := by
        have hsymm : (fieldHessian X t ω)ᵀ = fieldHessian X t ω :=
          isSymm_fieldHessian (hX.contDiff_two ω) (t := t)
        have hia := congrFun (congrFun hsymm i) a
        simpa only [Matrix.transpose_apply] using hia
      change fieldHessian X t ω a i * fieldHessian X t ω b l =
        fieldHessian X t ω i a * fieldHessian X t ω b l
      rw [hsy]
    change (∫ ω, (fieldHessian X t ω a i * fieldHessian X t ω b l +
      fieldGrad X t ω i *
        fderiv ℝ (fun u ↦ fieldHessian X u ω b l) t (EuclideanSpace.single a 1)) ∂P) =
      (∫ ω, fieldHessian X t ω a i * fieldHessian X t ω b l ∂P) +
      (∫ ω, fieldGrad X t ω i *
        fderiv ℝ (fun u ↦ fieldHessian X u ω b l) t (EuclideanSpace.single a 1) ∂P) at hsplit
    linarith
  rw [hrel j k, hrel k j]
  congr 1
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  let ev_l : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l 1)
  have hc2 : ContDiff ℝ 2 (fderiv ℝ (X · ω)) :=
    (hX.contDiff ω).fderiv_right (m := 2) (by norm_num)
  have h3_eq : ∀ a b : Fin N,
      fderiv ℝ (fun u ↦ fieldHessian X u ω b l) t (EuclideanSpace.single a 1) =
        fderiv ℝ (fderiv ℝ (fderiv ℝ (X · ω))) t
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) (EuclideanSpace.single l 1) := by
    intro a b
    let ev_bl : (EuclideanSpace ℝ (Fin N) →L[ℝ] (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)) →L[ℝ] ℝ :=
      ev_l.comp (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single b 1))
    have heq_fn : (fun u ↦ fieldHessian X u ω b l) =
        fun u ↦ ev_bl (fderiv ℝ (fderiv ℝ (X · ω)) u) := by
      ext u; exact fieldHessian_eq_sndFDeriv (hX.contDiff_two ω) b l
    have hdf2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ (X · ω))) t :=
      ((hc2.contDiffAt).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hcomp : HasFDerivAt (fun u ↦ ev_bl (fderiv ℝ (fderiv ℝ (X · ω)) u))
        (ev_bl.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ (X · ω))) t)) t :=
      ev_bl.hasFDerivAt.comp t hdf2.hasFDerivAt
    rw [heq_fn]
    exact congrArg (fun L ↦ L (EuclideanSpace.single a 1)) hcomp.fderiv
  have hsymm_2nd : IsSymmSndFDerivAt ℝ (fderiv ℝ (X · ω)) t :=
    (hc2.contDiffAt).isSymmSndFDerivAt (by simp)
  have h3_symm :
      fderiv ℝ (fun u ↦ fieldHessian X u ω k l) t (EuclideanSpace.single j 1) =
        fderiv ℝ (fun u ↦ fieldHessian X u ω j l) t (EuclideanSpace.single k 1) := by
    rw [h3_eq j k, h3_eq k j]
    exact congrArg (fun L ↦ L (EuclideanSpace.single l 1))
      (hsymm_2nd.eq (EuclideanSpace.single j 1) (EuclideanSpace.single k 1))
  change fieldGrad X t ω i *
      fderiv ℝ (fun u ↦ fieldHessian X u ω k l) t (EuclideanSpace.single j 1) =
    fieldGrad X t ω i *
      fderiv ℝ (fun u ↦ fieldHessian X u ω j l) t (EuclideanSpace.single k 1)
  rw [h3_symm]

/-- Diagonal-vs-off-diagonal corollary of
`integral_fieldHessian_mul_fieldHessian_exchange_of_stationary`:
`∫ (∇²X(t))_{i, i} (∇²X(t))_{j, j} ∂P = ∫ (∇²X(t))_{i, j} ^ 2 ∂P`. -/
theorem integral_fieldHessian_diag_mul_diag_eq_sq_of_stationary
    (hX : IsSmoothGaussianField X P)
    {C : EuclideanSpace ℝ (Fin N) → ℝ}
    (hstat : ∀ t s, ∫ ω, X t ω * X s ω ∂P = C (t - s))
    (t : EuclideanSpace ℝ (Fin N)) (i j : Fin N) :
    ∫ ω, fieldHessian X t ω i i * fieldHessian X t ω j j ∂P =
      ∫ ω, fieldHessian X t ω i j ^ 2 ∂P := by
  have hex := hX.integral_fieldHessian_mul_fieldHessian_exchange_of_stationary hstat t i i j j
  refine hex.trans (integral_congr_ae (.of_forall fun ω ↦ ?_))
  ring

/-! #### Isotropic covariance identities -/

/-- Directional derivative of `s ↦ φ ‖s‖ ^ 2` along `e_i` is `2 * s i * deriv φ (‖s‖ ^ 2)`. -/
private lemma hasDerivAt_radial_along_single {φ : ℝ → ℝ} (hφ : ContDiff ℝ 4 φ)
    (u : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    HasDerivAt (fun τ : ℝ ↦ φ (‖u + τ • EuclideanSpace.single i 1‖ ^ 2))
      (2 * u i * deriv φ (‖u‖ ^ 2)) 0 := by
  let ei : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single i 1
  have hlin : HasDerivAt (fun τ : ℝ ↦ u + τ • ei) ei 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const ei |>.const_add u
  have hnorm : HasDerivAt (fun τ : ℝ ↦ ‖u + τ • ei‖ ^ 2) (2 * ⟪u, ei⟫) 0 := by
    simpa using hlin.norm_sq
  have hinner : ⟪u, ei⟫ = u i := by
    simp [ei, PiLp.inner_apply]
  rw [hinner] at hnorm
  have hdiffφ : DifferentiableAt ℝ φ (‖u‖ ^ 2) :=
    hφ.differentiable (by norm_num) _
  have hnorm0 : HasDerivAt (fun τ : ℝ ↦ ‖u + τ • EuclideanSpace.single i 1‖ ^ 2) (2 * u i) 0 := by
    simpa [ei] using hnorm
  have hdiffφ0 : DifferentiableAt ℝ φ (‖u + (0 : ℝ) • EuclideanSpace.single i 1‖ ^ 2) := by
    simpa only [zero_smul, add_zero] using hdiffφ
  have hcomp := hdiffφ0.hasDerivAt.comp (0 : ℝ) hnorm0
  simpa only [Function.comp_def, zero_smul, add_zero, mul_assoc, mul_comm, mul_left_comm] using
    hcomp

/-- **Isotropic field–gradient cross-expectation**: for `Z` with covariance `φ (‖t - s‖ ^ 2)`,
`∫ ω, fieldGrad Z t' ω i * Z s' ω ∂P = 2 * (t' - s') i * deriv φ (‖t' - s'‖ ^ 2)`. -/
private lemma integral_fieldGrad_mul_eval_of_isotropic {Z : EuclideanSpace ℝ (Fin N) → Ω → ℝ}
    (hZ : IsSmoothGaussianField Z P) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 4 φ)
    (hiso : ∀ t s, ∫ ω, Z t ω * Z s ω ∂P = φ (‖t - s‖ ^ 2))
    (t' s' : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    ∫ ω, fieldGrad Z t' ω i * Z s' ω ∂P = 2 * (t' - s') i * deriv φ (‖t' - s'‖ ^ 2) := by
  have := hZ.isProbabilityMeasure
  obtain ⟨M, hM_lp, hM_bd⟩ := hZ.exists_memLp_two_bound (‖t'‖ + 1) (by positivity)
  have hd_int := hasDerivAt_integral_mul_const_right_along_single
    (Φ := Z) (Y := Z s') (t := t') (i := i) hM_lp (hZ.memLp_two_eval s')
    (fun u ↦ (hZ.memLp_two_eval u).aestronglyMeasurable)
    (fun u ω ↦ (hZ.contDiff ω).differentiable (by norm_num) u)
    (hZ.memLp_two_fieldGrad t' i).aestronglyMeasurable
    (fun u hu ω ↦ norm_eval_le_of_ball hM_bd hu ω)
    (fun u hu ω ↦ norm_fieldGrad_le_of_ball hM_bd hu i ω)
  have h_eq : (fun τ : ℝ ↦ ∫ ω, Z (t' + τ • EuclideanSpace.single i 1) ω * Z s' ω ∂P) =
      fun τ ↦ φ (‖(t' - s') + τ • EuclideanSpace.single i 1‖ ^ 2) := by
    ext τ
    rw [hiso]
    congr 2
    abel_nf
  rw [h_eq] at hd_int
  exact hd_int.unique (hasDerivAt_radial_along_single hφ (t' - s') i)

/-- **Isotropic gradient covariance**: if `∫ ω, Z t ω * Z s ω ∂P = φ (‖t - s‖ ^ 2)` with
`ContDiff ℝ 4 φ`, then
`∫ ω, fieldGrad Z t ω i * fieldGrad Z t ω j ∂P = if i = j then -2 * deriv φ 0 else 0`. -/
theorem integral_fieldGrad_mul_of_isotropic {Z : EuclideanSpace ℝ (Fin N) → Ω → ℝ}
    (hZ : IsSmoothGaussianField Z P) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 4 φ)
    (hiso : ∀ t s, ∫ ω, Z t ω * Z s ω ∂P = φ (‖t - s‖ ^ 2))
    (t : EuclideanSpace ℝ (Fin N)) (i j : Fin N) :
    ∫ ω, fieldGrad Z t ω i * fieldGrad Z t ω j ∂P =
      if i = j then -2 * deriv φ 0 else 0 := by
  have := hZ.isProbabilityMeasure
  obtain ⟨M, hM_lp, hM_bd⟩ := hZ.exists_memLp_two_bound (‖t‖ + 1) (by positivity)
  have hd_int := hasDerivAt_integral_mul_const_right_along_single
    (Φ := Z) (Y := fun ω ↦ fieldGrad Z t ω i) (t := t) (i := j) hM_lp
    (hZ.memLp_two_fieldGrad t i)
    (fun u ↦ (hZ.memLp_two_eval u).aestronglyMeasurable)
    (fun u ω ↦ (hZ.contDiff ω).differentiable (by norm_num) u)
    (hZ.memLp_two_fieldGrad t j).aestronglyMeasurable
    (fun u hu ω ↦ norm_eval_le_of_ball hM_bd hu ω)
    (fun u hu ω ↦ norm_fieldGrad_le_of_ball hM_bd hu j ω)
  have h_eq : (fun τ : ℝ ↦ ∫ ω, Z (t + τ • EuclideanSpace.single j 1) ω *
        fieldGrad Z t ω i ∂P) =
      fun τ ↦ -2 * τ * (EuclideanSpace.single j (1 : ℝ)) i *
        deriv φ (‖(-τ) • EuclideanSpace.single j (1 : ℝ)‖ ^ 2) := by
    ext τ
    have hcomm : (∫ ω, Z (t + τ • EuclideanSpace.single j 1) ω * fieldGrad Z t ω i ∂P) =
        ∫ ω, fieldGrad Z t ω i * Z (t + τ • EuclideanSpace.single j 1) ω ∂P :=
      integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
    rw [hcomm, integral_fieldGrad_mul_eval_of_isotropic hZ hφ hiso]
    have hdiff : t - (t + τ • EuclideanSpace.single j 1) =
        (-τ) • EuclideanSpace.single j (1 : ℝ) := by
      rw [neg_smul]; abel
    rw [hdiff]
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  rw [h_eq] at hd_int
  let ej : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single j 1
  have hderivφ_cont : ContDiff ℝ 3 (deriv φ) :=
    ((contDiff_succ_iff_deriv (n := 3)).1 hφ).2.2
  have hder_g : HasDerivAt (fun τ : ℝ ↦ deriv φ (‖(-τ) • ej‖ ^ 2)) 0 0 := by
    have hnorm : HasDerivAt (fun τ : ℝ ↦ ‖(-τ) • ej‖ ^ 2) (2 * ⟪-(0 : ℝ) • ej, -ej⟫) 0 := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ (-τ) • ej) (-ej) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).neg.smul_const ej
      exact hlin.norm_sq
    have h0' : 2 * ⟪-(0 : ℝ) • ej, -ej⟫ = 0 := by simp
    rw [h0'] at hnorm
    have hdiff_d : DifferentiableAt ℝ (deriv φ) (‖-(0 : ℝ) • ej‖ ^ 2) :=
      hderivφ_cont.differentiable (by norm_num) _
    have hcomp := hdiff_d.hasDerivAt.comp (0 : ℝ) hnorm
    change HasDerivAt (fun τ : ℝ ↦ deriv φ (‖(-τ) • ej‖ ^ 2)) _ 0 at hcomp
    simpa only [neg_zero, zero_smul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero] using hcomp
  have hlin_zero : HasDerivAt (fun τ : ℝ ↦ -2 * τ * ej i * deriv φ (‖(-τ) • ej‖ ^ 2))
      (-2 * ej i * deriv φ 0) 0 := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ -2 * τ * ej i) (-2 * 1 * ej i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)).mul_const (ej i)
    have hmul := h1.mul hder_g
    change HasDerivAt (fun τ : ℝ ↦ (-2 * τ * ej i) * deriv φ (‖(-τ) • ej‖ ^ 2)) _ 0 at hmul
    simpa [ej] using hmul
  have heq_res := hd_int.unique hlin_zero
  change (∫ ω, fieldGrad Z t ω j * fieldGrad Z t ω i ∂P) = -2 * ej i * deriv φ 0 at heq_res
  have hcomm_res : (∫ ω, fieldGrad Z t ω i * fieldGrad Z t ω j ∂P) =
      ∫ ω, fieldGrad Z t ω j * fieldGrad Z t ω i ∂P :=
    integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
  rw [hcomm_res, heq_res]
  by_cases hij : i = j
  · subst hij; simp [ej]
  · simp [ej, hij]

/-- **Isotropic field–Hessian covariance**: if `∫ ω, Z t ω * Z s ω ∂P = φ (‖t - s‖ ^ 2)` with
`ContDiff ℝ 4 φ`, then
`∫ ω, Z t ω * fieldHessian Z t ω i j ∂P = if i = j then 2 * deriv φ 0 else 0`. -/
theorem integral_mul_fieldHessian_of_isotropic {Z : EuclideanSpace ℝ (Fin N) → Ω → ℝ}
    (hZ : IsSmoothGaussianField Z P) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 4 φ)
    (hiso : ∀ t s, ∫ ω, Z t ω * Z s ω ∂P = φ (‖t - s‖ ^ 2))
    (t : EuclideanSpace ℝ (Fin N)) (i j : Fin N) :
    ∫ ω, Z t ω * fieldHessian Z t ω i j ∂P =
      if i = j then 2 * deriv φ 0 else 0 := by
  have hconst_sq : ∀ s, ∫ ω, Z s ω ^ 2 ∂P = φ 0 := fun s ↦ by
    have hss := hiso s s
    simpa only [sq, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero] using hss
  rw [hZ.integral_mul_fieldHessian_eq_neg_integral_fieldGrad_mul_of_const_sq hconst_sq t i j,
    hZ.integral_fieldGrad_mul_of_isotropic hφ hiso t i j]
  split_ifs <;> ring

private lemma integral_fieldHessian_mul_eval_of_isotropic
    {Z : EuclideanSpace ℝ (Fin N) → Ω → ℝ}
    (hZ : IsSmoothGaussianField Z P) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 4 φ)
    (hiso : ∀ t s, ∫ ω, Z t ω * Z s ω ∂P = φ (‖t - s‖ ^ 2))
    (u s : EuclideanSpace ℝ (Fin N)) (k l : Fin N) :
    ∫ ω, fieldHessian Z u ω k l * Z s ω ∂P =
      2 * (if k = l then (1 : ℝ) else 0) * deriv φ (‖u - s‖ ^ 2) +
        4 * (u - s) k * (u - s) l * deriv (deriv φ) (‖u - s‖ ^ 2) := by
  have := hZ.isProbabilityMeasure
  obtain ⟨Mu, hMu_lp, hMu_bd⟩ := hZ.exists_memLp_two_bound (‖u‖ + 1) (by positivity)
  have hd_int := hasDerivAt_integral_mul_const_right_along_single
    (Φ := fun v ω ↦ fieldGrad Z v ω l) (Y := Z s) (t := u) (i := k)
    hMu_lp (hZ.memLp_two_eval s)
    (fun v ↦ (hZ.memLp_two_fieldGrad v l).aestronglyMeasurable)
    (fun v ω ↦ by
      let ev : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l 1)
      exact ev.differentiableAt.comp v
        ((((hZ.contDiff_two ω).contDiffAt).fderiv_right (m := 1) (by norm_num)).differentiableAt
          one_ne_zero))
    (hZ.memLp_two_fieldHessian u k l).aestronglyMeasurable
    (fun v hv ω ↦ norm_fieldGrad_le_of_ball hMu_bd hv l ω)
    (fun v hv ω ↦ hZ.norm_fieldHessian_le_of_ball hMu_bd hv k l ω)
  let ek : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single k 1
  have h_eq :
      (fun τ : ℝ ↦ ∫ ω, fieldGrad Z (u + τ • ek) ω l * Z s ω ∂P) =
      fun τ ↦ 2 * ((u - s) l + τ * ek l) * deriv φ (‖(u - s) + τ • ek‖ ^ 2) := by
    ext τ
    rw [integral_fieldGrad_mul_eval_of_isotropic hZ hφ hiso]
    have hsub : u + τ • ek - s = (u - s) + τ • ek := by abel
    rw [hsub]
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [h_eq] at hd_int
  have hd_lin : HasDerivAt (fun τ : ℝ ↦ 2 * ((u - s) l + τ * ek l)) (2 * ek l) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ek l) |>.const_add ((u - s) l)).const_mul 2
  have hderivφ_cont : ContDiff ℝ 3 (deriv φ) :=
    ((contDiff_succ_iff_deriv (n := 3)).1 hφ).2.2
  have hd_phi : HasDerivAt (fun τ : ℝ ↦ deriv φ (‖(u - s) + τ • ek‖ ^ 2))
      (deriv (deriv φ) (‖u - s‖ ^ 2) * (2 * (u - s) k)) 0 := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ (u - s) + τ • ek) ek 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const ek |>.const_add (u - s)
    have hnorm := hlin.norm_sq
    have hinner : ⟪(u - s) + (0 : ℝ) • ek, ek⟫ = (u - s) k := by
      simp [ek, PiLp.inner_apply]
    rw [hinner] at hnorm
    have hnorm0 : HasDerivAt (fun τ : ℝ ↦ ‖(u - s) + τ • ek‖ ^ 2) (2 * (u - s) k) 0 := by
      simpa using hnorm
    have hdiff_d : DifferentiableAt ℝ (deriv φ) (‖(u - s) + (0 : ℝ) • ek‖ ^ 2) := by
      simpa only [zero_smul, add_zero] using hderivφ_cont.differentiable (by norm_num) (‖u - s‖ ^ 2)
    have hcomp := hdiff_d.hasDerivAt.comp (0 : ℝ) hnorm0
    simpa only [Function.comp_def, zero_smul, add_zero] using hcomp
  have heq_res := hd_int.unique (hd_lin.mul hd_phi)
  change (∫ ω, fieldHessian Z u ω k l * Z s ω ∂P) = _ at heq_res
  rw [heq_res]
  have hekl : ek l = if k = l then (1 : ℝ) else 0 := by
    simp [ek, PiLp.single_apply, eq_comm]
  simp only [zero_mul, add_zero, zero_smul, hekl]
  ring

private lemma integral_fieldHessian_mul_fieldGrad_of_isotropic
    {Z : EuclideanSpace ℝ (Fin N) → Ω → ℝ}
    (hZ : IsSmoothGaussianField Z P) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 4 φ)
    (hiso : ∀ t s, ∫ ω, Z t ω * Z s ω ∂P = φ (‖t - s‖ ^ 2))
    (t s : EuclideanSpace ℝ (Fin N)) (j k l : Fin N) :
    ∫ ω, fieldHessian Z t ω k l * fieldGrad Z s ω j ∂P =
      -4 * (t - s) j * (if k = l then (1 : ℝ) else 0) * deriv (deriv φ) (‖t - s‖ ^ 2) -
        4 * ((if j = k then (1 : ℝ) else 0) * (t - s) l +
          (if j = l then (1 : ℝ) else 0) * (t - s) k) * deriv (deriv φ) (‖t - s‖ ^ 2) -
        8 * (t - s) k * (t - s) l * (t - s) j * deriv (deriv (deriv φ)) (‖t - s‖ ^ 2) := by
  have := hZ.isProbabilityMeasure
  obtain ⟨Ms, hMs_lp, hMs_bd⟩ := hZ.exists_memLp_two_bound (‖s‖ + 1) (by positivity)
  have hd_int := hasDerivAt_integral_mul_const_right_along_single
    (Φ := Z) (Y := fun ω ↦ fieldHessian Z t ω k l) (t := s) (i := j)
    hMs_lp (hZ.memLp_two_fieldHessian t k l)
    (fun v ↦ (hZ.memLp_two_eval v).aestronglyMeasurable)
    (fun v ω ↦ (hZ.contDiff ω).differentiable (by norm_num) v)
    (hZ.memLp_two_fieldGrad s j).aestronglyMeasurable
    (fun v hv ω ↦ norm_eval_le_of_ball hMs_bd hv ω)
    (fun v hv ω ↦ norm_fieldGrad_le_of_ball hMs_bd hv j ω)
  let ej : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single j 1
  have h_eq : (fun τ : ℝ ↦ ∫ ω, Z (s + τ • ej) ω * fieldHessian Z t ω k l ∂P) =
      fun τ ↦ 2 * (if k = l then (1 : ℝ) else 0) * deriv φ (‖(t - s) - τ • ej‖ ^ 2) +
        4 * ((t - s) k - τ * ej k) * ((t - s) l - τ * ej l) *
          deriv (deriv φ) (‖(t - s) - τ • ej‖ ^ 2) := by
    ext τ
    have hcomm : (∫ ω, Z (s + τ • ej) ω * fieldHessian Z t ω k l ∂P) =
        ∫ ω, fieldHessian Z t ω k l * Z (s + τ • ej) ω ∂P :=
      integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
    rw [hcomm, integral_fieldHessian_mul_eval_of_isotropic hZ hφ hiso]
    have hsub : t - (s + τ • ej) = (t - s) - τ • ej := by abel
    rw [hsub]
    simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [h_eq] at hd_int
  have hderivφ_cont : ContDiff ℝ 3 (deriv φ) :=
    ((contDiff_succ_iff_deriv (n := 3)).1 hφ).2.2
  have hderiv2φ_cont : ContDiff ℝ 2 (deriv (deriv φ)) :=
    ((contDiff_succ_iff_deriv (n := 2)).1 hderivφ_cont).2.2
  have hd_norm : HasDerivAt (fun τ : ℝ ↦ ‖(t - s) - τ • ej‖ ^ 2) (-2 * (t - s) j) 0 := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ (t - s) - τ • ej) (-ej) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ej).const_sub (t - s)
    have hnorm := hlin.norm_sq
    have hinner : ⟪(t - s) - (0 : ℝ) • ej, -ej⟫ = -(t - s) j := by
      simp [ej, PiLp.inner_apply, inner_neg_right]
    rw [hinner] at hnorm
    have hval : 2 * -(t - s) j = -2 * (t - s) j := by ring
    rwa [hval] at hnorm
  have hd_d1 : HasDerivAt (fun τ : ℝ ↦ deriv φ (‖(t - s) - τ • ej‖ ^ 2))
      (deriv (deriv φ) (‖t - s‖ ^ 2) * (-2 * (t - s) j)) 0 := by
    have hdiff_d : DifferentiableAt ℝ (deriv φ) (‖(t - s) - (0 : ℝ) • ej‖ ^ 2) := by
      simpa only [zero_smul, sub_zero] using hderivφ_cont.differentiable (by norm_num) (‖t - s‖ ^ 2)
    have hcomp := hdiff_d.hasDerivAt.comp (0 : ℝ) hd_norm
    simpa only [Function.comp_def, zero_smul, sub_zero] using hcomp
  have hd_d2 : HasDerivAt (fun τ : ℝ ↦ deriv (deriv φ) (‖(t - s) - τ • ej‖ ^ 2))
      (deriv (deriv (deriv φ)) (‖t - s‖ ^ 2) * (-2 * (t - s) j)) 0 := by
    have hdiff_d2 : DifferentiableAt ℝ (deriv (deriv φ)) (‖(t - s) - (0 : ℝ) • ej‖ ^ 2) := by
      simpa only [zero_smul, sub_zero] using
        hderiv2φ_cont.differentiable (by norm_num) (‖t - s‖ ^ 2)
    have hcomp := hdiff_d2.hasDerivAt.comp (0 : ℝ) hd_norm
    simpa only [Function.comp_def, zero_smul, sub_zero] using hcomp
  have hd_poly : HasDerivAt (fun τ : ℝ ↦ 4 * ((t - s) k - τ * ej k) * ((t - s) l - τ * ej l))
      (4 * (-ej k * (t - s) l + (t - s) k * (-ej l))) 0 := by
    have hk : HasDerivAt (fun τ : ℝ ↦ (t - s) k - τ * ej k) (-ej k) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ej k)).const_sub ((t - s) k)
    have hl : HasDerivAt (fun τ : ℝ ↦ (t - s) l - τ * ej l) (-ej l) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ej l)).const_sub ((t - s) l)
    simpa [mul_assoc] using (hk.mul hl).const_mul (4 : ℝ)
  have heq_res := hd_int.unique ((hd_d1.const_mul (2 * (if k = l then (1 : ℝ) else 0))).add
    (hd_poly.mul hd_d2))
  change (∫ ω, fieldGrad Z s ω j * fieldHessian Z t ω k l ∂P) = _ at heq_res
  have hcomm_res : (∫ ω, fieldHessian Z t ω k l * fieldGrad Z s ω j ∂P) =
      ∫ ω, fieldGrad Z s ω j * fieldHessian Z t ω k l ∂P :=
    integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
  rw [hcomm_res, heq_res]
  have hejk : ej k = if j = k then (1 : ℝ) else 0 := by simp [ej, PiLp.single_apply, eq_comm]
  have hejl : ej l = if j = l then (1 : ℝ) else 0 := by simp [ej, PiLp.single_apply, eq_comm]
  simp only [zero_mul, sub_zero, zero_smul, hejk, hejl]
  ring

/-- **Isotropic Hessian–Hessian fourth-moment (GOE) formula**: if
`∫ ω, Z t ω * Z s ω ∂P = φ (‖t - s‖ ^ 2)` with `ContDiff ℝ 4 φ`, then
`∫ ω, fieldHessian Z t ω i j * fieldHessian Z t ω k l ∂P =
  4 * deriv (deriv φ) 0 * ((if i = j then 1 else 0) * (if k = l then 1 else 0) +
    (if i = k then 1 else 0) * (if j = l then 1 else 0) +
    (if i = l then 1 else 0) * (if j = k then 1 else 0))`. -/
theorem integral_fieldHessian_mul_of_isotropic {Z : EuclideanSpace ℝ (Fin N) → Ω → ℝ}
    (hZ : IsSmoothGaussianField Z P) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 4 φ)
    (hiso : ∀ t s, ∫ ω, Z t ω * Z s ω ∂P = φ (‖t - s‖ ^ 2))
    (t : EuclideanSpace ℝ (Fin N)) (i j k l : Fin N) :
    ∫ ω, fieldHessian Z t ω i j * fieldHessian Z t ω k l ∂P =
      4 * deriv (deriv φ) 0 *
        ((if i = j then (1 : ℝ) else 0) * (if k = l then 1 else 0) +
          (if i = k then 1 else 0) * (if j = l then 1 else 0) +
          (if i = l then 1 else 0) * (if j = k then 1 else 0)) := by
  have := hZ.isProbabilityMeasure
  obtain ⟨M, hM_lp, hM_bd⟩ := hZ.exists_memLp_two_bound (‖t‖ + 1) (by positivity)
  have hd_int := hasDerivAt_integral_mul_const_right_along_single
    (Φ := fun v ω ↦ fieldGrad Z v ω j) (Y := fun ω ↦ fieldHessian Z t ω k l) (t := t) (i := i)
    hM_lp (hZ.memLp_two_fieldHessian t k l)
    (fun v ↦ (hZ.memLp_two_fieldGrad v j).aestronglyMeasurable)
    (fun v ω ↦ by
      let ev : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)
      exact ev.differentiableAt.comp v
        ((((hZ.contDiff_two ω).contDiffAt).fderiv_right (m := 1) (by norm_num)).differentiableAt
          one_ne_zero))
    (hZ.memLp_two_fieldHessian t i j).aestronglyMeasurable
    (fun v hv ω ↦ norm_fieldGrad_le_of_ball hM_bd hv j ω)
    (fun v hv ω ↦ hZ.norm_fieldHessian_le_of_ball hM_bd hv i j ω)
  let ei : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single i 1
  let c1 : ℝ := 4 * ei j * (if k = l then (1 : ℝ) else 0) +
    4 * ((if j = k then (1 : ℝ) else 0) * ei l + (if j = l then (1 : ℝ) else 0) * ei k)
  let c2 : ℝ := 8 * ei k * ei l * ei j
  have h_eq : (fun τ : ℝ ↦ ∫ ω, fieldGrad Z (t + τ • ei) ω j * fieldHessian Z t ω k l ∂P) =
      fun τ ↦ τ * c1 * deriv (deriv φ) (‖(-τ) • ei‖ ^ 2) +
        τ ^ 3 * c2 * deriv (deriv (deriv φ)) (‖(-τ) • ei‖ ^ 2) := by
    ext τ
    have hcomm : (∫ ω, fieldGrad Z (t + τ • ei) ω j * fieldHessian Z t ω k l ∂P) =
        ∫ ω, fieldHessian Z t ω k l * fieldGrad Z (t + τ • ei) ω j ∂P :=
      integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
    rw [hcomm, integral_fieldHessian_mul_fieldGrad_of_isotropic hZ hφ hiso]
    have hsub : t - (t + τ • ei) = (-τ) • ei := by rw [neg_smul]; abel
    rw [hsub]
    simp only [PiLp.smul_apply, smul_eq_mul, c1, c2]
    ring
  rw [h_eq] at hd_int
  have hderivφ_cont : ContDiff ℝ 3 (deriv φ) :=
    ((contDiff_succ_iff_deriv (n := 3)).1 hφ).2.2
  have hderiv2φ_cont : ContDiff ℝ 2 (deriv (deriv φ)) :=
    ((contDiff_succ_iff_deriv (n := 2)).1 hderivφ_cont).2.2
  have hderiv3φ_cont : ContDiff ℝ 1 (deriv (deriv (deriv φ))) :=
    ((contDiff_succ_iff_deriv (n := 1)).1 hderiv2φ_cont).2.2
  have hd_norm0 : HasDerivAt (fun τ : ℝ ↦ ‖(-τ) • ei‖ ^ 2) 0 0 := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ (-τ) • ei) (-ei) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).neg.smul_const ei
    simpa using hlin.norm_sq
  have hd_d2 : HasDerivAt (fun τ : ℝ ↦ deriv (deriv φ) (‖(-τ) • ei‖ ^ 2)) 0 0 := by
    have hdiff := hderiv2φ_cont.differentiable (by norm_num) (‖-(0 : ℝ) • ei‖ ^ 2)
    have hcomp := hdiff.hasDerivAt.comp (0 : ℝ) hd_norm0
    change HasDerivAt (fun τ : ℝ ↦ deriv (deriv φ) (‖(-τ) • ei‖ ^ 2)) _ 0 at hcomp
    simpa only [mul_zero] using hcomp
  have hd_d3 : HasDerivAt (fun τ : ℝ ↦ deriv (deriv (deriv φ)) (‖(-τ) • ei‖ ^ 2)) 0 0 := by
    have hdiff := hderiv3φ_cont.differentiable (by norm_num) (‖-(0 : ℝ) • ei‖ ^ 2)
    have hcomp := hdiff.hasDerivAt.comp (0 : ℝ) hd_norm0
    change HasDerivAt (fun τ : ℝ ↦ deriv (deriv (deriv φ)) (‖(-τ) • ei‖ ^ 2)) _ 0 at hcomp
    simpa only [mul_zero] using hcomp
  have hd_t1 : HasDerivAt (fun τ : ℝ ↦ τ * c1 * deriv (deriv φ) (‖(-τ) • ei‖ ^ 2))
      (c1 * deriv (deriv φ) 0) 0 := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ τ * c1) (1 * c1) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul_const c1
    have hmul := hlin.mul hd_d2
    change HasDerivAt (fun τ : ℝ ↦ (τ * c1) * deriv (deriv φ) (‖(-τ) • ei‖ ^ 2)) _ 0 at hmul
    simpa only [one_mul, zero_mul, neg_zero, zero_smul, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero] using hmul
  have hd_t2 : HasDerivAt (fun τ : ℝ ↦ τ ^ 3 * c2 * deriv (deriv (deriv φ)) (‖(-τ) • ei‖ ^ 2))
      0 0 := by
    have hpow : HasDerivAt (fun τ : ℝ ↦ τ ^ 3 * c2) (3 * (0 : ℝ) ^ 2 * c2) 0 :=
      (hasDerivAt_pow 3 (0 : ℝ)).mul_const c2
    have hmul := hpow.mul hd_d3
    change HasDerivAt (fun τ : ℝ ↦ (τ ^ 3 * c2) * deriv (deriv (deriv φ)) (‖(-τ) • ei‖ ^ 2)) _ 0
      at hmul
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
      add_zero] using hmul
  have heq_res := hd_int.unique (hd_t1.add hd_t2)
  change (∫ ω, fieldHessian Z t ω i j * fieldHessian Z t ω k l ∂P) = c1 * deriv (deriv φ) 0 + 0
    at heq_res
  rw [heq_res]
  have heij : ei j = if i = j then (1 : ℝ) else 0 := by simp [ei, PiLp.single_apply, eq_comm]
  have heik : ei k = if i = k then (1 : ℝ) else 0 := by simp [ei, PiLp.single_apply, eq_comm]
  have heil : ei l = if i = l then (1 : ℝ) else 0 := by simp [ei, PiLp.single_apply, eq_comm]
  simp only [c1, add_zero, heij, heik, heil]
  by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hil : i = l <;>
    by_cases hjk : j = k <;> by_cases hjl : j = l <;> by_cases hkl : k = l
  all_goals
    simp only [hij, hik, hil, hjk, hjl, hkl, ↓reduceIte]
    ring

end IsSmoothGaussianField

end CovarianceIdentities

end ProbabilityTheory
