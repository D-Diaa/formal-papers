module

public import PaperLib.Optimization.TrustRegion.Bundle.Model

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Convergence of Nonsmooth Bundle Trust-Region Algorithms

Inner-loop and global outer-loop convergence for nonsmooth bundle trust-region methods on real
inner-product spaces: step tests and KKT residual bounds, shrinking-radius criticality, Kiwiel
quadratic aggregate growth and fixed-radius convergence ($Q \succ 0$), cumulative-bundle
($Q \succeq 0$) and evasive-fallback inner loops, and global outer-loop Clarke criticality under
general symmetric PSD operators $Q_j \succeq 0$ (no coercivity required).

## Main definitions

- `PaperLib.BundleTrustRegion.predGain`: predicted model reduction $f(x) - \Phi_k(y)$.
- `PaperLib.BundleTrustRegion.IsAdmissibleTrial`,
  `PaperLib.BundleTrustRegion.IsAcceptableTrial`,
  `PaperLib.BundleTrustRegion.IsCuttingPlaneStep`: admissible trial-step, serious-step acceptance,
  and cutting-plane model-inaccuracy tests.

## Main results

- **KKT residual bounds**: `PaperLib.BundleTrustRegion.predGain_bounds_optimality`.
- **Inner-loop convergence**:
  `PaperLib.BundleTrustRegion.zero_mem_clarkeGradSubdiff_of_shrinking_radius`,
  `PaperLib.BundleTrustRegion.secondOrderModel_kiwiel_step_growth`,
  `PaperLib.BundleTrustRegion.tendsto_sub_zero_of_kiwiel_inner_loop`,
  `PaperLib.BundleTrustRegion.zero_mem_clarkeGradSubdiff_of_kiwiel_fixed_radius`,
  `PaperLib.BundleTrustRegion.zero_mem_clarkeGradSubdiff_of_cumulative_bundle`,
  `PaperLib.BundleTrustRegion.zero_mem_clarkeGradSubdiff_of_kiwiel_evasive_fallback`.
- **Outer-loop convergence ($Q_j \succeq 0$)**:
  `PaperLib.BundleTrustRegion.tendsto_predGain_zero_of_serious_steps`,
  `PaperLib.BundleTrustRegion.zero_mem_clarkeGradSubdiff_of_predGain_tendsto_zero`,
  `PaperLib.BundleTrustRegion.zero_mem_clarkeGradSubdiff_of_nonconvergent_serious_iterates`,
  `PaperLib.BundleTrustRegion.zero_mem_clarkeGradSubdiff_of_strict_shrinking_radius`,
  `PaperLib.BundleTrustRegion.zero_mem_clarkeGradSubdiff_of_serious_iterates`.
  Concrete non-degenerate witnesses on `ℝ` are proved as `private` theorems.

## References

- H. Schramm and J. Zowe, *A Version of the Bundle Idea for Minimizing a Nonsmooth Function:
  Conceptual Idea, Convergence Analysis, Numerical Results*, SIAM Journal on Optimization 2 (1992),
  DOI: 10.1137/0802008.
- K. C. Kiwiel, *Proximity control in bundle methods for convex nondifferentiable minimization*,
  Mathematical Programming 46 (1990), DOI: 10.1007/bf01585731.
- P. Apkarian, D. Noll, and L. Ravanbod, *Nonsmooth Bundle Trust-region Algorithm with
  Applications to Robust Stability*, Set-Valued and Variational Analysis 24 (2016),
  DOI: 10.1007/s11228-015-0352-5.
- K. C. Kiwiel, *Methods of Descent for Nondifferentiable Optimization*, Springer (1985),
  DOI: 10.1007/bfb0074500.
- J. F. Bonnans, J. C. Gilbert, C. Lemaréchal, and C. A. Sagastizábal, *Numerical Optimization*,
  Springer (2006), DOI: 10.1007/978-3-540-35447-5.
- M. M. Mäkelä and P. Neittaanmäki, *Nonsmooth Optimization*, World Scientific (1992),
  DOI: 10.1142/1493.
-/

public section

open Filter Set
open scoped Topology InnerProductSpace

namespace PaperLib.BundleTrustRegion

section ConvergenceTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Step Gains, Admissibility, Acceptance Tests, and Optimality-Residual Control -/

/-- Predicted reduction $f(x) - \Phi_k(y)$ achieved by `secondOrderModel φk Q x` at `y`. -/
noncomputable def predGain (f φk : E → ℝ) (Q : E →L[ℝ] E) (x y : E) : ℝ :=
  f x - secondOrderModel φk Q x y

/-- Definitional unfolding of `PaperLib.BundleTrustRegion.predGain`. -/
@[grind =] theorem predGain_def (f φk : E → ℝ) (Q : E →L[ℝ] E) (x y : E) :
    predGain f φk Q x y = f x - secondOrderModel φk Q x y := by rfl

theorem predGain_self {f φk : E → ℝ} {Q : E →L[ℝ] E} {x : E} (h : φk x = f x) :
    predGain f φk Q x x = 0 := by simp [predGain_def, h]

/-- Under PSD $Q$, the second-order predicted gain is at most $f(x) - \phi_k(y)$. -/
theorem predGain_le_workingModel_sub {f φk : E → ℝ} {Q : E →L[ℝ] E} {x y : E}
    (hQ_psd : ∀ v : E, 0 ≤ ⟪v, Q v⟫_ℝ) : predGain f φk Q x y ≤ f x - φk y := by
  simp only [predGain_def, secondOrderModel_def]; linarith [hQ_psd (y - x)]

/-- Trial-step admissibility for $z^k$ relative to $y^k$: $\|z^k - x\| \le M \|y^k - x\|$ and
$\theta (f(x) - \Phi_k(y^k)) \le f(x) - \Phi_k(z^k)$. -/
@[expose] def IsAdmissibleTrial (f φk : E → ℝ) (Q : E →L[ℝ] E) (x yk zk : E) (θ M : ℝ) : Prop :=
  ‖zk - x‖ ≤ M * ‖yk - x‖ ∧ θ * predGain f φk Q x yk ≤ predGain f φk Q x zk

@[simp, grind =] theorem isAdmissibleTrial_iff {f φk : E → ℝ} {Q : E →L[ℝ] E} {x yk zk : E}
    {θ M : ℝ} : IsAdmissibleTrial f φk Q x yk zk θ M ↔
      ‖zk - x‖ ≤ M * ‖yk - x‖ ∧ θ * predGain f φk Q x yk ≤ predGain f φk Q x zk := Iff.rfl

/-- The tangent solution `yk` is admissible when `θ ≤ 1`, `1 ≤ M`, and `0 ≤ predGain`. -/
theorem isAdmissibleTrial_self {f φk : E → ℝ} {Q : E →L[ℝ] E} {x yk : E} {θ M : ℝ}
    (hθ : θ ≤ 1) (hM : 1 ≤ M) (hgain : 0 ≤ predGain f φk Q x yk) :
    IsAdmissibleTrial f φk Q x yk yk θ M := ⟨by nlinarith [norm_nonneg (yk - x)], by nlinarith⟩

/-- Serious-step acceptance test in multiplicative form:
$\gamma (f(x) - \Phi_k(z^k)) \le f(x) - f(z^k)$. -/
@[expose] def IsAcceptableTrial (f φk : E → ℝ) (Q : E →L[ℝ] E) (x zk : E) (γ : ℝ) : Prop :=
  γ * predGain f φk Q x zk ≤ f x - f zk

@[simp, grind =] theorem isAcceptableTrial_iff {f φk : E → ℝ} {Q : E →L[ℝ] E} {x zk : E} {γ : ℝ} :
    IsAcceptableTrial f φk Q x zk γ ↔ γ * predGain f φk Q x zk ≤ f x - f zk := Iff.rfl

/-- Cutting-plane model-inaccuracy test in multiplicative form:
$f(x) - \phi(z^k, x) \le \widetilde{\gamma} (f(x) - \Phi_k(z^k))$. -/
@[expose] def IsCuttingPlaneStep (f : E → ℝ) (φ : E → E → ℝ) (φk : E → ℝ) (Q : E →L[ℝ] E)
    (x zk : E) (γTilde : ℝ) : Prop := f x - φ zk x ≤ γTilde * predGain f φk Q x zk

@[simp, grind =] theorem isCuttingPlaneStep_iff {f : E → ℝ} {φ : E → E → ℝ} {φk : E → ℝ}
    {Q : E →L[ℝ] E} {x zk : E} {γTilde : ℝ} :
    IsCuttingPlaneStep f φ φk Q x zk γTilde ↔ f x - φ zk x ≤ γTilde * predGain f φk Q x zk :=
  Iff.rfl

/-- **Unified optimality-residual estimate**: at any KKT pair `(gkStar, vk)` of the trust-region
tangent subproblem on `Metric.closedBall x R` with PSD `Q`, `predGain` simultaneously bounds the
normal-cone pairing, quadratic energy, working-model gap, and (for symmetric `Q` and `0 < R`) both
`‖Q (yk - x)‖ ^ 2` and `R * ‖vk‖`. -/
theorem predGain_bounds_optimality {f φk : E → ℝ} {Q : E →L[ℝ] E} {x yk gkStar vk : E} {R : ℝ}
    (hQ_psd : ∀ v : E, 0 ≤ ⟪v, Q v⟫_ℝ) (hφk_x : φk x ≤ f x)
    (hgk : gkStar ∈ firstVarSubdiff (fun z _ ↦ φk z) yk x)
    (hvk : vk ∈ VariationalAnalysis.convexNormalCone (Metric.closedBall x R) yk)
    (hopt : gkStar + Q (yk - x) + vk = 0) :
    ⟪vk, yk - x⟫_ℝ + (1 / 2 : ℝ) * ⟪yk - x, Q (yk - x)⟫_ℝ ≤ predGain f φk Q x yk ∧
      0 ≤ predGain f φk Q x yk ∧ 0 ≤ ⟪gkStar, x - yk⟫_ℝ ∧
      f x - φk yk ≤ 2 * predGain f φk Q x yk ∧
      ((∀ u v : E, ⟪Q u, v⟫_ℝ = ⟪u, Q v⟫_ℝ) →
        ‖Q (yk - x)‖ ^ 2 ≤ 2 * ‖Q‖ * predGain f φk Q x yk) ∧
      (0 < R → R * ‖vk‖ ≤ predGain f φk Q x yk) := by
  have hvk_inner : ⟪vk, yk - x⟫_ℝ = ⟪gkStar, x - yk⟫_ℝ - ⟪yk - x, Q (yk - x)⟫_ℝ := by
    rw [eq_neg_of_add_eq_zero_right hopt, inner_neg_left, inner_add_left,
      real_inner_comm (Q (yk - x)) (yk - x), show x - yk = -(yk - x) by abel, inner_neg_right]
    ring
  have hvk_nn : 0 ≤ ⟪vk, yk - x⟫_ℝ := by
    rw [inner_eq_norm_mul_norm_of_mem_convexNormalCone_closedBall hvk]; positivity
  have hq_nn := hQ_psd (yk - x)
  have hmain : ⟪vk, yk - x⟫_ℝ + (1 / 2 : ℝ) * ⟪yk - x, Q (yk - x)⟫_ℝ ≤ predGain f φk Q x yk := by
    simp only [predGain_def, secondOrderModel_def]; linarith [hgk x]
  have hgain_nn : 0 ≤ predGain f φk Q x yk := by linarith
  have hgap : f x - φk yk ≤ 2 * predGain f φk Q x yk := by
    simp only [predGain_def, secondOrderModel_def] at hmain ⊢; linarith
  refine ⟨hmain, hgain_nn, by linarith, hgap, fun hQ_symm ↦ ?_, fun _ ↦ ?_⟩
  · exact (norm_apply_sq_le_opNorm_mul_inner hQ_symm hQ_psd (yk - x)).trans
      (by nlinarith [norm_nonneg Q])
  · by_cases hv0 : vk = 0
    · rw [hv0, norm_zero, mul_zero]; exact hgain_nn
    · rw [← (inner_eq_radius_mul_norm_of_mem_convexNormalCone_closedBall hvk hv0).2]; linarith

omit [InnerProductSpace ℝ E] in
private lemma tendsto_norm_zero_of_norm_sq_tendsto_zero {u : ℕ → E}
    (h : Tendsto (fun k ↦ ‖u k‖ ^ 2) atTop (𝓝 0)) : Tendsto u atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.2 <| by
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp h

private lemma sum_Ico_sub_succ {G : Type*} [AddCommGroup G] (u : ℕ → G) {a b : ℕ} (h : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, (u (j + 1) - u j) = u b - u a := by
  induction b, h using Nat.le_induction with
  | base => simp | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; abel

omit [InnerProductSpace ℝ E] in
private lemma continuousAt_of_isLocallyLipschitzAt {f : E → ℝ} {xBar : E}
    (hf : VariationalAnalysis.IsLocallyLipschitzAt f xBar) : ContinuousAt f xBar := by
  obtain ⟨K, hK, U, hU, hlip⟩ := hf
  exact VariationalAnalysis.IsLocallyLipschitzWithAt.continuousAt ⟨hK, U, hU, hlip⟩

private lemma eventually_norm_le_of_isLocallyLipschitzAt {f : E → ℝ} {xBar : E}
    (hf : VariationalAnalysis.IsLocallyLipschitzAt f xBar) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ x in 𝓝 xBar, ∀ g ∈ VariationalAnalysis.clarkeGradSubdiff f x, ‖g‖ ≤ L := by
  obtain ⟨L, hL, U, hU, hlip⟩ := hf
  exact ⟨L, hL, Filter.eventually_of_mem (interior_mem_nhds.2 hU) fun x hx g hg ↦
    VariationalAnalysis.IsLocallyLipschitzWithAt.norm_le_of_mem_clarkeGradSubdiff
      ⟨hL, interior U, isOpen_interior.mem_nhds hx,
        fun y hy z hz ↦ hlip y (interior_subset hy) z (interior_subset hz)⟩ hg⟩

private lemma zero_mem_clarkeGradSubdiff_of_fixed_center_limit {f : E → ℝ} {φ : E → E → ℝ}
    {φk : ℕ → E → ℝ} {yk gkStar : ℕ → E} {x : E} (hM1 : IsFirstOrderModelM1 f φ)
    (hle : ∀ k y, φk k y ≤ φ y x)
    (hgk : ∀ k, gkStar k ∈ firstVarSubdiff (fun z _ ↦ φk k z) (yk k) x)
    (hgk_zero : Tendsto gkStar atTop (𝓝 0)) (hyk : Tendsto yk atTop (𝓝 x))
    (hval : Tendsto (fun k ↦ φk k (yk k)) atTop (𝓝 (f x))) :
    (0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff f x := by
  refine hM1.2.2 x (zero_mem_firstVarSubdiff_iff.2 fun z ↦ ?_); rw [hM1.2.1 x]
  have hlim : Tendsto (fun k ↦ φk k (yk k) + ⟪gkStar k, z - yk k⟫_ℝ) atTop (𝓝 (f x)) := by
    simpa only [inner_zero_left, add_zero] using
      hval.add (hgk_zero.inner (tendsto_const_nhds.sub hyk))
  exact le_of_tendsto hlim (Eventually.of_forall fun k ↦ (hgk k z).trans (hle k z))

private lemma zero_mem_clarkeGradSubdiff_of_moving_center_limit {f : E → ℝ} {φ : E → E → ℝ}
    {φk : ℕ → E → ℝ} {xk yk gkStar : ℕ → E} {xBar : E}
    (hM1 : IsFirstOrderModelM1 f φ) (hM3 : IsFirstOrderModelM3 φ) (hle : ∀ k y, φk k y ≤ φ y (xk k))
    (hgk : ∀ k, gkStar k ∈ firstVarSubdiff (fun z _ ↦ φk k z) (yk k) (xk k))
    (hgk_zero : Tendsto gkStar atTop (𝓝 0)) (hxk : Tendsto xk atTop (𝓝 xBar))
    (hval : Tendsto (fun k ↦ φk k (yk k)) atTop (𝓝 (f xBar)))
    (hinner_nn : ∀ k, 0 ≤ ⟪gkStar k, xk k - yk k⟫_ℝ) :
    (0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff f xBar := by
  refine hM1.2.2 xBar (zero_mem_firstVarSubdiff_iff.2 fun z ↦ ?_); rw [hM1.2.1 xBar]
  have hlim : Tendsto (fun k ↦ ((φk k (yk k) + ⟪gkStar k, z - xk k⟫_ℝ : ℝ) : EReal))
      atTop (𝓝 (f xBar : EReal)) :=
    ((EReal.continuous_coe_iff.2 continuous_id).tendsto _).comp <| by
      simpa only [inner_zero_left, add_zero] using
        hval.add (hgk_zero.inner (tendsto_const_nhds.sub hxk))
  have hle_seq : ∀ k, φk k (yk k) + ⟪gkStar k, z - xk k⟫_ℝ ≤ φ z (xk k) := fun k ↦ by
    have h1 := hgk k z
    rw [show z - yk k = (z - xk k) + (xk k - yk k) by abel, inner_add_right] at h1
    linarith [hle k z, hinner_nn k]
  refine EReal.coe_le_coe_iff.1 ((?_ : (f xBar : EReal) ≤
      Filter.limsup (fun k ↦ (φ z (xk k) : EReal)) atTop).trans
    (hM3.limsup_le tendsto_const_nhds hxk))
  rw [← hlim.limsup_eq]
  exact Filter.limsup_le_limsup (Eventually.of_forall fun k ↦ EReal.coe_le_coe_iff.2 (hle_seq k))

private lemma contracting_limits_of_rejected {f : E → ℝ} {φ : E → E → ℝ} {φk : ℕ → E → ℝ}
    {Q : ℕ → E →L[ℝ] E} {xk yk zk gkStar vk : ℕ → E} {R : ℕ → ℝ} {xBar : E} {q γ γTilde θ M : ℝ}
    (hM1 : IsFirstOrderModelM1 f φ) (hf_lip : VariationalAnalysis.IsLocallyLipschitzAt f xBar)
    (hγT : γ < γTilde) (hθ : 0 < θ) (hM : 0 < M)
    (hQ_psd : ∀ k v, 0 ≤ ⟪v, Q k v⟫_ℝ) (hQ_bdd : ∀ k, ‖Q k‖ ≤ q)
    (hxk : Tendsto xk atTop (𝓝 xBar)) (hR : Tendsto R atTop (𝓝 0))
    (hwk : ∀ k, IsWorkingModelAt f φ (xk k) (φk k))
    (hgk : ∀ k, gkStar k ∈ firstVarSubdiff (fun z _ ↦ φk k z) (yk k) (xk k))
    (hvk : ∀ k, vk k ∈ VariationalAnalysis.convexNormalCone (Metric.closedBall (xk k) (R k)) (yk k))
    (hopt : ∀ k, gkStar k + Q k (yk k - xk k) + vk k = 0)
    (hadm : ∀ k, IsAdmissibleTrial f (φk k) (Q k) (xk k) (yk k) (zk k) θ M)
    (hrej : ∀ k, ¬ IsAcceptableTrial f (φk k) (Q k) (xk k) (zk k) γ)
    (hcontract : ∀ k, γTilde * predGain f (φk k) (Q k) (xk k) (zk k) ≤ f (xk k) - φ (zk k) (xk k))
    (hrem : Tendsto zk atTop (𝓝 xBar) →
      ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, f (zk k) ≤ φ (zk k) (xk k) + ε * ‖zk k - xk k‖) :
    Tendsto yk atTop (𝓝 xBar) ∧ Tendsto (fun k ↦ φk k (yk k)) atTop (𝓝 (f xBar)) ∧
      Tendsto gkStar atTop (𝓝 0) := by
  have hyk_sub : Tendsto (fun k ↦ yk k - xk k) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k ↦ by simpa [Metric.mem_closedBall, dist_eq_norm] using (hvk k).1) hR
  have hyk : Tendsto yk atTop (𝓝 xBar) := by simpa using hyk_sub.add hxk
  have hzk_sub : Tendsto (fun k ↦ zk k - xk k) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k ↦ (hadm k).1) (by simpa using tendsto_const_nhds.mul hyk_sub.norm)
  have hzk : Tendsto zk atTop (𝓝 xBar) := by simpa using hzk_sub.add hxk
  obtain ⟨L, _, hL_ev⟩ := eventually_norm_le_of_isLocallyLipschitzAt hf_lip
  have hfx_lim : Tendsto (fun k ↦ f (xk k)) atTop (𝓝 (f xBar)) :=
    (continuousAt_of_isLocallyLipschitzAt hf_lip).tendsto.comp hxk
  have hval : Tendsto (fun k ↦ φk k (yk k)) atTop (𝓝 (f xBar)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using hfx_lim.sub ((tendsto_const_nhds (x := L)).mul hyk_sub.norm)) hfx_lim ?_
      (Eventually.of_forall fun k ↦ by
        linarith [(predGain_bounds_optimality (hQ_psd k) ((hwk k).eval_self (hM1.2.1 (xk k))).le
          (hgk k) (hvk k) (hopt k)).2.1.trans (predGain_le_workingModel_sub (hQ_psd k))])
    filter_upwards [hxk.eventually hL_ev] with k hk
    obtain ⟨_, _, g0, hg0, hex⟩ := hwk k
    have h1 := hex (yk k); simp only [exactnessPlane_def] at h1
    have hcs := (neg_le_abs _).trans ((abs_real_inner_le_norm g0 (yk k - xk k)).trans
      (mul_le_mul_of_nonneg_right (hk g0 (hM1.2.2 (xk k) hg0)) (norm_nonneg _)))
    linarith
  have hσ : 0 < (γTilde - γ) * (θ / M) := mul_pos (sub_pos.2 hγT) (div_pos hθ hM)
  have hsum : Tendsto (fun k ↦ gkStar k + Q k (yk k - xk k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]; intro ε hε
    filter_upwards [hrem hzk (((γTilde - γ) * (θ / M)) * (ε / 2)) (by positivity)] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hkol := kolmogorov_estimate_secondOrderModel (hQ_psd k)
      ((hwk k).eval_self (hM1.2.1 (xk k))).le (hgk k) (hvk k) (hopt k) hθ hM (hadm k).1 (hadm k).2
    rw [← predGain_def] at hkol
    have hdiff : (γTilde - γ) * predGain f (φk k) (Q k) (xk k) (zk k) <
        f (zk k) - φ (zk k) (xk k) := by linarith [hcontract k, lt_of_not_ge (hrej k)]
    have hznz : 0 < ‖zk k - xk k‖ := by
      by_contra h0
      have hzx : zk k = xk k := sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_not_gt h0))
      have hgn : 0 ≤ predGain f (φk k) (Q k) (xk k) (zk k) := le_trans (by positivity) hkol
      rw [hzx, hM1.2.1 (xk k), sub_self] at hdiff; rw [hzx] at hgn
      linarith [mul_nonneg (sub_pos.2 hγT).le hgn]
    have hprod : ((γTilde - γ) * (θ / M)) * (‖gkStar k + Q k (yk k - xk k)‖ * ‖zk k - xk k‖) <
        ((γTilde - γ) * (θ / M)) * ((ε / 2) * ‖zk k - xk k‖) := by
      have h1 := mul_le_mul_of_nonneg_left hkol (sub_pos.2 hγT).le
      linarith [show ((γTilde - γ) * (θ / M)) * (‖gkStar k + Q k (yk k - xk k)‖ * ‖zk k - xk k‖) =
          (γTilde - γ) * ((θ / M) * ‖gkStar k + Q k (yk k - xk k)‖ * ‖zk k - xk k‖) by ring,
        show ((γTilde - γ) * (θ / M)) * ((ε / 2) * ‖zk k - xk k‖) =
          ((γTilde - γ) * (θ / M)) * (ε / 2) * ‖zk k - xk k‖ by ring]
    linarith [lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_left hprod hσ.le) hznz.le]
  have hQ_zero : Tendsto (fun k ↦ Q k (yk k - xk k)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k ↦ ((Q k).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hQ_bdd k) (norm_nonneg _)))
      (by simpa using tendsto_const_nhds.mul hyk_sub.norm)
  exact ⟨hyk, hval, by simpa using hsum.sub hQ_zero⟩

private lemma tendsto_Q_and_gap_of_predGain_zero {f : E → ℝ} {φ : E → E → ℝ} {φk : ℕ → E → ℝ}
    {Q : ℕ → E →L[ℝ] E} {xk yk gkStar vk : ℕ → E} {R : ℕ → ℝ} {q : ℝ}
    (hdiag : ∀ z : E, φ z z = f z) (hQ_symm : ∀ k u v, ⟪Q k u, v⟫_ℝ = ⟪u, Q k v⟫_ℝ)
    (hQ_psd : ∀ k v, 0 ≤ ⟪v, Q k v⟫_ℝ) (hQ_bdd : ∀ k, ‖Q k‖ ≤ q)
    (hwk : ∀ k, IsWorkingModelAt f φ (xk k) (φk k))
    (hgk : ∀ k, gkStar k ∈ firstVarSubdiff (fun z _ ↦ φk k z) (yk k) (xk k))
    (hvk : ∀ k, vk k ∈ VariationalAnalysis.convexNormalCone (Metric.closedBall (xk k) (R k)) (yk k))
    (hopt : ∀ k, gkStar k + Q k (yk k - xk k) + vk k = 0)
    (hgain : Tendsto (fun k ↦ predGain f (φk k) (Q k) (xk k) (yk k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ Q k (yk k - xk k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ f (xk k) - φk k (yk k)) atTop (𝓝 0) := by
  have hbd := fun k ↦ predGain_bounds_optimality (hQ_psd k)
    ((hwk k).eval_self (hdiag (xk k))).le (hgk k) (hvk k) (hopt k)
  exact ⟨tendsto_norm_zero_of_norm_sq_tendsto_zero (squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun k ↦ ((hbd k).2.2.2.2.1 (hQ_symm k)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hQ_bdd k) zero_le_two) (hbd k).2.1))
      (by simpa using (tendsto_const_nhds (x := 2 * q)).mul hgain)),
    squeeze_zero (fun k ↦ by linarith [(hbd k).2.1.trans (predGain_le_workingModel_sub (hQ_psd k))])
      (fun k ↦ (hbd k).2.2.2.1) (by simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hgain)⟩

/-! ### Shrinking Trust-Region Radius Criticality -/

/-- **Shrinking trust-region radius criticality**: if at a fixed serious iterate $x$ a sequence of
working models $\phi_k$, bounded PSD operators $Q_k$ ($\|Q_k\| \le q$), and shrinking trust-region
radii $R_k \to 0$ produces admissible trial steps $z^k$ failing acceptance at level $\gamma$ while
triggering trust-region contraction at level $\widetilde{\gamma} > \gamma$, then
$0 \in \partial_C^H f(x)$. -/
theorem zero_mem_clarkeGradSubdiff_of_shrinking_radius {f : E → ℝ} {φ : E → E → ℝ}
    {φk : ℕ → E → ℝ} {Q : ℕ → E →L[ℝ] E} {yk zk gkStar vk : ℕ → E} {R : ℕ → ℝ}
    {x : E} {q γ γTilde θ M : ℝ}
    (hmod : IsFirstOrderModel f φ) (hf_lip : VariationalAnalysis.IsLocallyLipschitzAt f x)
    (hγT : γ < γTilde) (hθ : 0 < θ) (hM : 0 < M)
    (hQ_psd : ∀ k v, 0 ≤ ⟪v, Q k v⟫_ℝ) (hQ_bdd : ∀ k, ‖Q k‖ ≤ q)
    (hR : Tendsto R atTop (𝓝 0)) (hwk : ∀ k, IsWorkingModelAt f φ x (φk k))
    (hgk : ∀ k, gkStar k ∈ firstVarSubdiff (fun z _ ↦ φk k z) (yk k) x)
    (hvk : ∀ k, vk k ∈ VariationalAnalysis.convexNormalCone (Metric.closedBall x (R k)) (yk k))
    (hopt : ∀ k, gkStar k + Q k (yk k - x) + vk k = 0)
    (hadm : ∀ k, IsAdmissibleTrial f (φk k) (Q k) x (yk k) (zk k) θ M)
    (hrej : ∀ k, ¬ IsAcceptableTrial f (φk k) (Q k) x (zk k) γ)
    (hcontract : ∀ k, γTilde * predGain f (φk k) (Q k) x (zk k) ≤ f x - φ (zk k) x) :
    (0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff f x := by
  have ⟨hyk, hval, hgk_zero⟩ := contracting_limits_of_rejected (xk := fun _ ↦ x) hmod.1 hf_lip
    hγT hθ hM hQ_psd hQ_bdd tendsto_const_nhds hR hwk hgk hvk hopt hadm hrej hcontract
    fun hzk ε hε ↦ hzk.eventually (hmod.2.1 x ε hε)
  exact zero_mem_clarkeGradSubdiff_of_fixed_center_limit hmod.1 (fun k ↦ (hwk k).2.1) hgk
    hgk_zero hyk hval

/-! ### Kiwiel Quadratic Aggregate Growth and Fixed-Radius Inner-Loop Convergence -/

/-- **Kiwiel's quadratic aggregate growth inequality**: when `φkNext` dominates the aggregate plane
at `(yk, gkStar)` and `gkStar + Q (yk - x) + vk = 0` with `vk` in the normal cone to
`Metric.closedBall x R` at `yk`, every `y ∈ Metric.closedBall x R` satisfies
$\Phi_k(y^k) + \frac{1}{2}\langle y - y^k, Q(y - y^k)\rangle \le \Phi_{k+1}(y)$. -/
theorem secondOrderModel_kiwiel_step_growth {φk φkNext : E → ℝ} {Q : E →L[ℝ] E}
    {x yk gkStar vk y : E} {R : ℝ} (hQ_symm : ∀ u v : E, ⟪Q u, v⟫_ℝ = ⟪u, Q v⟫_ℝ)
    (hvk : vk ∈ VariationalAnalysis.convexNormalCone (Metric.closedBall x R) yk)
    (hopt : gkStar + Q (yk - x) + vk = 0)
    (hagg : ∀ z : E, aggregatePlane φk yk gkStar z ≤ φkNext z) (hy : y ∈ Metric.closedBall x R) :
    secondOrderModel φk Q x yk + (1 / 2 : ℝ) * ⟪y - yk, Q (y - yk)⟫_ℝ ≤
      secondOrderModel φkNext Q x y := by
  have h1 : quadraticAggregateModel φk Q x yk gkStar y ≤ secondOrderModel φkNext Q x y := by
    have ha := hagg y; simp only [aggregatePlane_def] at ha
    simp only [quadraticAggregateModel_def, secondOrderModel_def]; linarith
  have hexp := quadraticAggregateModel_expansion (φk := φk) hQ_symm x yk gkStar y
  rw [quadraticAggregateModel_self, show gkStar + Q (yk - x) = -vk from
    eq_neg_of_add_eq_zero_left hopt, inner_neg_left] at hexp
  linarith [hvk.2 y hy]

/-- **Telescoping consequences of Kiwiel inner-loop aggregation** under $\alpha$-coercive symmetric
$Q$: $\Phi_k(y^k)$ is monotone nondecreasing and converges to a limit $\Phi^* \le f(x)$,
$\|y^{k+1} - y^k\| \to 0$, and $\phi_{k+1}(y^{k+1}) - \phi_k(y^k) \to 0$. -/
theorem tendsto_sub_zero_of_kiwiel_inner_loop {f : E → ℝ} {φk : ℕ → E → ℝ} {Q : E →L[ℝ] E}
    {yk : ℕ → E} {x : E} {R α : ℝ} (hQ_symm : ∀ u v : E, ⟪Q u, v⟫_ℝ = ⟪u, Q v⟫_ℝ)
    (hα : 0 < α) (hQ_coerc : ∀ v : E, α * ‖v‖ ^ 2 ≤ ⟪v, Q v⟫_ℝ)
    (hyk_mem : ∀ k, yk k ∈ Metric.closedBall x R)
    (hstep : ∀ k, secondOrderModel (φk k) Q x (yk k) +
      (1 / 2 : ℝ) * ⟪yk (k + 1) - yk k, Q (yk (k + 1) - yk k)⟫_ℝ ≤
        secondOrderModel (φk (k + 1)) Q x (yk (k + 1)))
    (hub : ∀ k, secondOrderModel (φk k) Q x (yk k) ≤ f x) :
    Monotone (fun k ↦ secondOrderModel (φk k) Q x (yk k)) ∧
      (∃ ΦStar : ℝ, ΦStar ≤ f x ∧
        Tendsto (fun k ↦ secondOrderModel (φk k) Q x (yk k)) atTop (𝓝 ΦStar)) ∧
      Tendsto (fun k ↦ ‖yk (k + 1) - yk k‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ φk (k + 1) (yk (k + 1)) - φk k (yk k)) atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun k ↦ secondOrderModel (φk k) Q x (yk k)
  have hmono : Monotone a := monotone_nat_of_le_succ fun k ↦ by
    linarith [hstep k, (mul_nonneg hα.le (sq_nonneg ‖yk (k + 1) - yk k‖)).trans (hQ_coerc _)]
  have hconv : Tendsto a atTop (𝓝 (⨆ k, a k)) :=
    tendsto_atTop_ciSup hmono ⟨f x, fun _ ⟨k, hk⟩ ↦ hk ▸ hub k⟩
  have hdiff_a : Tendsto (fun k ↦ a (k + 1) - a k) atTop (𝓝 0) := by
    simpa using (hconv.comp (tendsto_add_atTop_nat 1)).sub hconv
  have hsq_le : ∀ k, ‖yk (k + 1) - yk k‖ ^ 2 ≤ (a (k + 1) - a k) / (α / 2) := fun k ↦
    (le_div_iff₀' (half_pos hα)).2 (by linarith [hstep k, hQ_coerc (yk (k + 1) - yk k)])
  have hnorm_zero : Tendsto (fun k ↦ ‖yk (k + 1) - yk k‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.1 <| tendsto_norm_zero_of_norm_sq_tendsto_zero <|
      squeeze_zero (fun _ ↦ sq_nonneg _) hsq_le (by simpa using hdiff_a.div_const (α / 2))
  have hquad_zero : Tendsto (fun k ↦ (1 / 2 : ℝ) * ⟪yk (k + 1) - x, Q (yk (k + 1) - x)⟫_ℝ -
      (1 / 2 : ℝ) * ⟪yk k - x, Q (yk k - x)⟫_ℝ) atTop (𝓝 0) := by
    have hR_nn : 0 ≤ R := (norm_nonneg (yk 0 - x)).trans
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hyk_mem 0)
    have hq_le : ∀ k, ‖(1 / 2 : ℝ) * ⟪yk (k + 1) - x, Q (yk (k + 1) - x)⟫_ℝ -
        (1 / 2 : ℝ) * ⟪yk k - x, Q (yk k - x)⟫_ℝ‖ ≤ ‖Q‖ * R * ‖yk (k + 1) - yk k‖ := fun k ↦ by
      set u := yk (k + 1) - x; set v := yk k - x
      have hident : (1 / 2 : ℝ) * ⟪u, Q u⟫_ℝ - (1 / 2 : ℝ) * ⟪v, Q v⟫_ℝ =
          (1 / 2 : ℝ) * ⟪u + v, Q (u - v)⟫_ℝ := by
        rw [map_sub Q u v, inner_add_left, inner_sub_right, inner_sub_right,
          show ⟪v, Q u⟫_ℝ = ⟪u, Q v⟫_ℝ by rw [real_inner_comm, hQ_symm]]; ring
      have hu_le : ‖u‖ ≤ R := by simpa [u, Metric.mem_closedBall, dist_eq_norm] using hyk_mem (k+1)
      have hv_le : ‖v‖ ≤ R := by simpa [v, Metric.mem_closedBall, dist_eq_norm] using hyk_mem k
      have h1 : ‖u + v‖ ≤ 2 * R := (norm_add_le u v).trans (by linarith)
      have h2 : ‖Q (u - v)‖ ≤ ‖Q‖ * ‖yk (k + 1) - yk k‖ := by
        have huv : u - v = yk (k + 1) - yk k := by dsimp [u, v]; abel
        simpa only [huv] using Q.le_opNorm (u - v)
      have h3 := (abs_real_inner_le_norm (u + v) (Q (u - v))).trans
        (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
      rw [Real.norm_eq_abs, hident, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
      linarith
    exact squeeze_zero_norm hq_le
      (by simpa using (tendsto_const_nhds (x := ‖Q‖ * R)).mul hnorm_zero)
  have hsub : Tendsto (fun k ↦ (a (k + 1) - a k) -
      ((1 / 2 : ℝ) * ⟪yk (k + 1) - x, Q (yk (k + 1) - x)⟫_ℝ -
        (1 / 2 : ℝ) * ⟪yk k - x, Q (yk k - x)⟫_ℝ)) atTop (𝓝 0) := by
    simpa using hdiff_a.sub hquad_zero
  exact ⟨hmono, ⟨⨆ k, a k, ciSup_le hub, hconv⟩, hnorm_zero,
    hsub.congr fun k ↦ by simp only [a, secondOrderModel_def]; ring⟩

/-- **Fixed-radius inner-loop convergence under Kiwiel aggregation**: if at fixed serious iterate
$x$, fixed radius $R > 0$, and symmetric $\alpha$-coercive $Q \succ 0$, the inner loop runs
infinitely with cutting-plane steps at $y^k$, bounded subgradients $\|g_k\| \le C$, and Kiwiel's
aggregation rule (dominating the aggregate plane and the new cut at $y^k$), then
$\phi_k(y^k) \to f(x)$, $y^k \to x$, and $0 \in \partial_C^H f(x)$. -/
theorem zero_mem_clarkeGradSubdiff_of_kiwiel_fixed_radius {f : E → ℝ} {φ : E → E → ℝ}
    {φk : ℕ → E → ℝ} {Q : E →L[ℝ] E} {yk gkStar vk gk : ℕ → E} {x : E} {R α γTilde C : ℝ}
    (hM1 : IsFirstOrderModelM1 f φ) (hR : 0 < R) (hQ_symm : ∀ u v : E, ⟪Q u, v⟫_ℝ = ⟪u, Q v⟫_ℝ)
    (hα : 0 < α) (hQ_coerc : ∀ v : E, α * ‖v‖ ^ 2 ≤ ⟪v, Q v⟫_ℝ)
    (hγT_nn : 0 ≤ γTilde) (hγT_lt : γTilde < 1) (hwk : ∀ k, IsWorkingModelAt f φ x (φk k))
    (hgkStar : ∀ k, gkStar k ∈ firstVarSubdiff (fun z _ ↦ φk k z) (yk k) x)
    (hvk : ∀ k, vk k ∈ VariationalAnalysis.convexNormalCone (Metric.closedBall x R) (yk k))
    (hopt : ∀ k, gkStar k + Q (yk k - x) + vk k = 0)
    (hagg : ∀ k y, aggregatePlane (φk k) (yk k) (gkStar k) y ≤ φk (k + 1) y)
    (hcut : ∀ k y, cuttingPlane φ (yk k) x (gk k) y ≤ φk (k + 1) y)
    (hgk_bdd : ∀ k, ‖gk k‖ ≤ C)
    (hstep : ∀ k, IsCuttingPlaneStep f φ (φk k) Q x (yk k) γTilde) :
    Tendsto (fun k ↦ φk k (yk k)) atTop (𝓝 (f x)) ∧ Tendsto yk atTop (𝓝 x) ∧
      (0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff f x := by
  have hQ_psd : ∀ v : E, 0 ≤ ⟪v, Q v⟫_ℝ := fun v ↦
    (mul_nonneg hα.le (sq_nonneg ‖v‖)).trans (hQ_coerc v)
  have hbounds := fun k ↦ predGain_bounds_optimality hQ_psd
    ((hwk k).eval_self (hM1.2.1 x)).le (hgkStar k) (hvk k) (hopt k)
  have ⟨_, _, hnorm_diff, hφ_diff⟩ := tendsto_sub_zero_of_kiwiel_inner_loop (f := f) hQ_symm hα
    hQ_coerc (fun k ↦ (hvk k).1)
    (fun k ↦ secondOrderModel_kiwiel_step_growth hQ_symm (hvk k) (hopt k) (hagg k) (hvk (k + 1)).1)
    (fun k ↦ by have hg := (hbounds k).2.1; simp only [predGain_def] at hg; linarith)
  have hinner_le : ∀ k, ‖⟪gk k, yk (k + 1) - yk k⟫_ℝ‖ ≤ C * ‖yk (k + 1) - yk k‖ := fun k ↦ by
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hgk_bdd k) (norm_nonneg _))
  have hinner_zero : Tendsto (fun k ↦ ⟪gk k, yk (k + 1) - yk k⟫_ℝ) atTop (𝓝 0) :=
    squeeze_zero_norm hinner_le (by simpa using (tendsto_const_nhds (x := C)).mul hnorm_diff)
  have hgap_le : ∀ k, φ (yk k) x - φk k (yk k) ≤
      (φk (k + 1) (yk (k + 1)) - φk k (yk k)) - ⟪gk k, yk (k + 1) - yk k⟫_ℝ := fun k ↦ by
    have h1 := hcut k (yk (k + 1)); simp only [cuttingPlane_def] at h1; linarith
  have hgap_zero : Tendsto (fun k ↦ φ (yk k) x - φk k (yk k)) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ sub_nonneg.2 ((hwk k).2.1 (yk k))) hgap_le
      (by simpa using hφ_diff.sub hinner_zero)
  have hfx_le : ∀ k, f x - φk k (yk k) ≤ (φ (yk k) x - φk k (yk k)) / (1 - γTilde) := fun k ↦
    (le_div_iff₀' (sub_pos.2 hγT_lt)).2 <| by
      linarith [(hstep k).trans
        (mul_le_mul_of_nonneg_left (predGain_le_workingModel_sub hQ_psd) hγT_nn)]
  have hfx_sub_zero : Tendsto (fun k ↦ f x - φk k (yk k)) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ by linarith [(hbounds k).2.1.trans (predGain_le_workingModel_sub hQ_psd)])
      hfx_le (by simpa using hgap_zero.div_const (1 - γTilde))
  have hval : Tendsto (fun k ↦ φk k (yk k)) atTop (𝓝 (f x)) := by
    simpa using (tendsto_const_nhds (x := f x)).sub hfx_sub_zero
  have hyk_le : ∀ k, ‖yk k - x‖ ^ 2 ≤ (f x - φk k (yk k)) / (α / 2) := fun k ↦
    (le_div_iff₀' (half_pos hα)).2 <| by
      have hg := (hbounds k).2.1; simp only [predGain_def, secondOrderModel_def] at hg
      linarith [hQ_coerc (yk k - x)]
  have hyk_sub : Tendsto (fun k ↦ yk k - x) atTop (𝓝 0) :=
    tendsto_norm_zero_of_norm_sq_tendsto_zero <|
      squeeze_zero (fun _ ↦ sq_nonneg _) hyk_le (by simpa using hfx_sub_zero.div_const (α / 2))
  have hyk : Tendsto yk atTop (𝓝 x) := by simpa using hyk_sub.add (tendsto_const_nhds (x := x))
  have hvk_ev : ∀ᶠ k in atTop, vk k = 0 := by
    filter_upwards [hyk_sub.norm.eventually (Iio_mem_nhds (by simpa using hR))] with k hk
    simpa [convexNormalCone_closedBall_of_lt hk] using hvk k
  have hQ_lim : Tendsto (fun k ↦ -Q (yk k - x)) atTop (𝓝 0) := by
    simpa using ((Q.continuous.tendsto 0).comp hyk_sub).neg
  have hgk_zero : Tendsto gkStar atTop (𝓝 0) :=
    hQ_lim.congr' (hvk_ev.mono fun k hk ↦
      (eq_neg_of_add_eq_zero_left (by simpa [hk] using hopt k)).symm)
  exact ⟨hval, hyk, zero_mem_clarkeGradSubdiff_of_fixed_center_limit hM1 (fun k ↦ (hwk k).2.1)
    hgkStar hgk_zero hyk hval⟩

/-! ### Outer-Loop Convergence and Cumulative / Fallback Inner-Loop Corollaries -/

/-- **Non-vanishing radius / vanishing predicted-gain criticality (Regime A)**: along any sequence
of centers $x_k \to \bar{x}$ with $f(x_k) \to f(\bar{x})$, general symmetric PSD operators
$Q_k \succeq 0$ ($\|Q_k\| \le q$), radii $R_k \ge r_0 > 0$, and $f(x_k) - \Phi_k(y^k) \to 0$,
one has $0 \in \partial_C^H f(\bar{x})$ without coercivity of $Q_k$ or compactness of $E$. -/
theorem zero_mem_clarkeGradSubdiff_of_predGain_tendsto_zero {f : E → ℝ} {φ : E → E → ℝ}
    {φk : ℕ → E → ℝ} {Q : ℕ → E →L[ℝ] E} {xk yk gkStar vk : ℕ → E} {R : ℕ → ℝ} {xBar : E}
    {q r₀ : ℝ} (hM1 : IsFirstOrderModelM1 f φ) (hM3 : IsFirstOrderModelM3 φ) (hr₀ : 0 < r₀)
    (hQ_symm : ∀ k u v, ⟪Q k u, v⟫_ℝ = ⟪u, Q k v⟫_ℝ) (hQ_psd : ∀ k v, 0 ≤ ⟪v, Q k v⟫_ℝ)
    (hQ_bdd : ∀ k, ‖Q k‖ ≤ q) (hR : ∀ k, r₀ ≤ R k)
    (hwk : ∀ k, IsWorkingModelAt f φ (xk k) (φk k))
    (hgk : ∀ k, gkStar k ∈ firstVarSubdiff (fun z _ ↦ φk k z) (yk k) (xk k))
    (hvk : ∀ k, vk k ∈ VariationalAnalysis.convexNormalCone (Metric.closedBall (xk k) (R k)) (yk k))
    (hopt : ∀ k, gkStar k + Q k (yk k - xk k) + vk k = 0)
    (hxk : Tendsto xk atTop (𝓝 xBar)) (hfx : Tendsto (fun k ↦ f (xk k)) atTop (𝓝 (f xBar)))
    (hgain : Tendsto (fun k ↦ predGain f (φk k) (Q k) (xk k) (yk k)) atTop (𝓝 0)) :
    (0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff f xBar := by
  have hbd := fun k ↦ predGain_bounds_optimality (hQ_psd k)
    ((hwk k).eval_self (hM1.2.1 (xk k))).le (hgk k) (hvk k) (hopt k)
  have ⟨hQ_zero, hgap_zero⟩ := tendsto_Q_and_gap_of_predGain_zero hM1.2.1 hQ_symm hQ_psd hQ_bdd
    hwk hgk hvk hopt hgain
  have hvk_zero : Tendsto vk atTop (𝓝 0) :=
    squeeze_zero_norm (fun k ↦ (le_div_iff₀' hr₀).2 <|
      (mul_le_mul_of_nonneg_right (hR k) (norm_nonneg _)).trans
        ((hbd k).2.2.2.2.2 (hr₀.trans_le (hR k)))) (by simpa using hgain.div_const r₀)
  have hneg_zero : Tendsto (fun k ↦ -(Q k (yk k - xk k) + vk k)) atTop (𝓝 0) := by
    simpa using (hQ_zero.add hvk_zero).neg
  have hgk_zero : Tendsto gkStar atTop (𝓝 0) :=
    hneg_zero.congr fun k ↦ (eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hopt k)).symm
  have hval : Tendsto (fun k ↦ φk k (yk k)) atTop (𝓝 (f xBar)) := by
    simpa [sub_sub_cancel] using hfx.sub hgap_zero
  exact zero_mem_clarkeGradSubdiff_of_moving_center_limit hM1 hM3 (fun k ↦ (hwk k).2.1) hgk
    hgk_zero hxk hval (fun k ↦ (hbd k).2.2.1)

/-- **Automatic boundedness of cutting-plane subgradients in finite dimensions**: on a
finite-dimensional real inner-product space, if $\phi$ satisfies $(M_1)$ and $(M_3)$, $\phi_0$ is a
working model at $x$, the query points $p_k$ lie in `Metric.closedBall x B`, and each cutting plane
with slope $g_k$ lies below $\phi(\cdot, x)$, then $\|g_k\|$ is uniformly bounded. -/
theorem exists_cuttingPlane_subdiff_norm_le [FiniteDimensional ℝ E] {f : E → ℝ} {φ : E → E → ℝ}
    {φ₀ : E → ℝ} {p gk : ℕ → E} {x : E} {B : ℝ} (hM1 : IsFirstOrderModelM1 f φ)
    (hM3 : IsFirstOrderModelM3 φ) (hw0 : IsWorkingModelAt f φ x φ₀)
    (hp : ∀ k, p k ∈ Metric.closedBall x B)
    (hcut : ∀ k y, cuttingPlane φ (p k) x (gk k) y ≤ φ y x) :
    ∃ C : ℝ, ∀ k, ‖gk k‖ ≤ C := by
  have hB_nn : 0 ≤ B := dist_nonneg.trans (Metric.mem_closedBall.1 (hp 0))
  have husc : ∀ y₀ : E, ∃ U ∈ 𝓝 y₀, ∀ y ∈ U, φ y x < φ y₀ x + 1 := fun y₀ ↦ by
    have h1 := ((Continuous.prodMk_left x).continuousAt (x := y₀)).eventually
      (hM3 (y₀, x) (φ y₀ x + 1) (by linarith))
    exact ⟨{y | φ y x < φ y₀ x + 1}, h1, fun _ hy ↦ hy⟩
  choose U hU_nhds hU_lt using husc
  have hcover : Metric.closedBall x (B + 1) ⊆
      ⋃ y₀ ∈ Metric.closedBall x (B + 1), interior (U y₀) :=
    fun y₀ hy₀ ↦ Set.mem_biUnion hy₀ (mem_interior_iff_mem_nhds.2 (hU_nhds y₀))
  obtain ⟨t, _, ht_fin, ht_cov⟩ := (isCompact_closedBall x (B + 1)).elim_finite_subcover_image
    (fun y₀ _ ↦ isOpen_interior) hcover
  have ht_ne : ht_fin.toFinset.Nonempty := by
    obtain ⟨y₀, hy₀, _⟩ := Set.mem_iUnion₂.1 (ht_cov (Metric.mem_closedBall_self (by linarith)))
    exact ⟨y₀, ht_fin.mem_toFinset.2 hy₀⟩
  let M_U : ℝ := ht_fin.toFinset.sup' ht_ne (fun y₀ ↦ φ y₀ x + 1)
  have hyU : ∀ y ∈ Metric.closedBall x (B + 1), φ y x ≤ M_U := fun y hy ↦ by
    obtain ⟨y₀, hy₀t, hyU₀⟩ := Set.mem_iUnion₂.1 (ht_cov hy)
    exact (hU_lt y₀ y (interior_subset hyU₀)).le.trans
      (Finset.le_sup' (fun z ↦ φ z x + 1) (ht_fin.mem_toFinset.2 hy₀t))
  obtain ⟨_, _, g0, hg0, _⟩ := hw0
  refine ⟨max 0 (M_U - f x + ‖g0‖ * B), fun k ↦ ?_⟩
  by_cases hg : gk k = 0
  · rw [hg, norm_zero]; exact le_max_left _ _
  · have hgn : 0 < ‖gk k‖ := norm_pos_iff.2 hg
    let y : E := p k + (‖gk k‖⁻¹) • gk k
    have hy_mem : y ∈ Metric.closedBall x (B + 1) := by
      rw [Metric.mem_closedBall, dist_eq_norm, show y - x = (p k - x) + (‖gk k‖⁻¹) • gk k by
        dsimp [y]; abel]
      have h1 : ‖p k - x‖ ≤ B := by simpa [Metric.mem_closedBall, dist_eq_norm] using hp k
      have h2 : ‖(‖gk k‖⁻¹) • gk k‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hgn.le), inv_mul_cancel₀ hgn.ne']
      exact (norm_add_le _ _).trans (by linarith)
    have hlow : f x - ‖g0‖ * B ≤ φ (p k) x := by
      have h1 := hg0 (p k); rw [hM1.2.1 x] at h1
      have hcs := (neg_le_abs _).trans ((abs_real_inner_le_norm g0 (p k - x)).trans
        (mul_le_mul_of_nonneg_left
          (by simpa [Metric.mem_closedBall, dist_eq_norm] using hp k) (norm_nonneg g0)))
      linarith
    have hup := (hcut k y).trans (hyU y hy_mem)
    simp only [cuttingPlane_def, y, add_sub_cancel_left, inner_smul_right,
      real_inner_self_eq_norm_sq] at hup
    have hinv : ‖gk k‖⁻¹ * ‖gk k‖ ^ 2 = ‖gk k‖ := by rw [sq, inv_mul_cancel_left₀ hgn.ne']
    rw [hinv] at hup
    exact le_trans (by linarith) (le_max_right _ _)

/-- **Cumulative-bundle inner-loop convergence under general PSD $Q \succeq 0$**: in finite
dimensions, if all prior cutting planes are retained in the working model at fixed $x$ and $R > 0$
with general symmetric PSD $Q$, admissible $z^k$, and cutting-plane steps at $z^k$, then
$0 \in \partial_C^H f(x)$. -/
theorem zero_mem_clarkeGradSubdiff_of_cumulative_bundle [FiniteDimensional ℝ E]
    {f : E → ℝ} {φ : E → E → ℝ} {φk : ℕ → E → ℝ} {Q : E →L[ℝ] E}
    {yk zk gkStar vk gk : ℕ → E} {x : E} {R θ M γTilde : ℝ}
    (hM1 : IsFirstOrderModelM1 f φ) (hM3 : IsFirstOrderModelM3 φ)
    (hR : 0 < R) (hθ : 0 < θ) (hM : 0 < M)
    (hQ_symm : ∀ u v : E, ⟪Q u, v⟫_ℝ = ⟪u, Q v⟫_ℝ) (hQ_psd : ∀ v : E, 0 ≤ ⟪v, Q v⟫_ℝ)
    (hγT_nn : 0 ≤ γTilde) (hγT_lt : γTilde < 1) (hwk : ∀ k, IsWorkingModelAt f φ x (φk k))
    (hgkStar : ∀ k, gkStar k ∈ firstVarSubdiff (fun z _ ↦ φk k z) (yk k) x)
    (hvk : ∀ k, vk k ∈ VariationalAnalysis.convexNormalCone (Metric.closedBall x R) (yk k))
    (hopt : ∀ k, gkStar k + Q (yk k - x) + vk k = 0)
    (hadm : ∀ k, IsAdmissibleTrial f (φk k) Q x (yk k) (zk k) θ M)
    (hcum : ∀ j k, j < k → ∀ y, cuttingPlane φ (zk j) x (gk j) y ≤ φk k y)
    (hstep : ∀ k, IsCuttingPlaneStep f φ (φk k) Q x (zk k) γTilde) :
    (0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff f x := by
  have hz_mem : ∀ k, zk k ∈ Metric.closedBall x (M * R) := fun k ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hadm k).1.trans (mul_le_mul_of_nonneg_left
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using (hvk k).1) hM.le)
  obtain ⟨C, hgk_bdd⟩ := exists_cuttingPlane_subdiff_norm_le hM1 hM3 (hwk 0) hz_mem
    fun k y ↦ (hcum k (k + 1) (Nat.lt_succ_self k) y).trans ((hwk (k + 1)).2.1 y)
  obtain ⟨zBar, _, σ, hσ, hzk_lim⟩ := (isCompact_closedBall x (M * R)).tendsto_subseq hz_mem
  have hC_nn : 0 ≤ C := (norm_nonneg (gk 0)).trans (hgk_bdd 0)
  have hcut_pair : ∀ m n, m < n →
      φ (zk (σ m)) x - C * ‖zk (σ n) - zk (σ m)‖ ≤ φk (σ n) (zk (σ n)) := fun m n hmn ↦ by
    have h1 := hcum (σ m) (σ n) (hσ hmn) (zk (σ n)); simp only [cuttingPlane_def] at h1
    have hcs := (neg_le_abs _).trans
      ((abs_real_inner_le_norm (gk (σ m)) (zk (σ n) - zk (σ m))).trans
        (mul_le_mul_of_nonneg_right (hgk_bdd (σ m)) (norm_nonneg _)))
    linarith
  let a : ℕ → ℝ := fun m ↦ φ (zk (σ m)) x
  let L : ℝ := Filter.liminf a atTop
  have hU_bdd : Filter.IsBoundedUnder (· ≤ ·) atTop a := by
    refine ⟨φ zBar x + 1, eventually_map.2 ?_⟩
    exact ((show Tendsto (fun m ↦ (zk (σ m), x)) atTop (𝓝 (zBar, x)) by
        rw [nhds_prod_eq]; exact hzk_lim.prodMk tendsto_const_nhds).eventually
      (hM3 (zBar, x) (φ zBar x + 1) (by linarith))).mono fun _ h ↦ h.le
  have hB_bdd : Filter.IsBoundedUnder (· ≥ ·) atTop a := by
    obtain ⟨_, _, g0, hg0, _⟩ := hwk 0
    refine ⟨f x - ‖g0‖ * (M * R), eventually_map.2 (Eventually.of_forall fun m ↦ ?_)⟩
    have h1 := hg0 (zk (σ m)); rw [hM1.2.1 x] at h1
    have hcs := (neg_le_abs _).trans ((abs_real_inner_le_norm g0 (zk (σ m) - x)).trans
      (mul_le_mul_of_nonneg_left
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz_mem (σ m)) (norm_nonneg g0)))
    linarith
  have ha_lim : Tendsto a atTop (𝓝 L) := by
    refine tendsto_of_le_liminf_of_limsup_le le_rfl (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      hU_bdd hB_bdd
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hzk_lim (ε / (2 * (C + 1))) (by positivity)
    refine Filter.limsup_le_of_le hB_bdd.isCobounded_le (eventually_atTop.2 ⟨N, fun m hm ↦ ?_⟩)
    suffices a m - ε ≤ L by linarith
    refine Filter.le_liminf_of_le hU_bdd.isCobounded_ge (eventually_atTop.2 ⟨m + 1, fun n hn ↦ ?_⟩)
    have hsum : ε / (2 * (C + 1)) + ε / (2 * (C + 1)) = ε / (C + 1) := by
      have hC1 : (C + 1 : ℝ) ≠ 0 := by linarith
      field_simp [hC1]; ring
    have hdist : ‖zk (σ n) - zk (σ m)‖ ≤ ε / (C + 1) := by
      have h1 : dist (zk (σ n)) zBar ≤ ε / (2 * (C + 1)) := (hN n (by omega)).le
      have h2 : dist (zk (σ m)) zBar ≤ ε / (2 * (C + 1)) := (hN m hm).le
      rw [← dist_eq_norm]; exact (dist_triangle_right _ _ zBar).trans (by linarith)
    have hmul : C * ‖zk (σ n) - zk (σ m)‖ ≤ ε := (mul_le_mul_of_nonneg_left hdist hC_nn).trans <| by
      rw [mul_div_assoc', div_le_iff₀ (by linarith : (0 : ℝ) < C + 1)]; nlinarith
    linarith [(hcut_pair m n (by omega)).trans ((hwk (σ n)).2.1 (zk (σ n)))]
  have hφk_lim : Tendsto (fun m ↦ φk (σ (m + 1)) (zk (σ (m + 1)))) atTop (𝓝 L) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using ha_lim.sub ((tendsto_const_nhds (x := C)).mul
        ((hzk_lim.comp (tendsto_add_atTop_nat 1)).sub hzk_lim).norm))
      (ha_lim.comp (tendsto_add_atTop_nat 1))
      (fun m ↦ hcut_pair m (m + 1) (Nat.lt_succ_self m))
      (fun m ↦ (hwk (σ (m + 1))).2.1 (zk (σ (m + 1))))
  have hbd_y := fun k ↦ (predGain_bounds_optimality hQ_psd
    ((hwk k).eval_self (hM1.2.1 x)).le (hgkStar k) (hvk k) (hopt k)).2.1
  have hgz_le : ∀ m, predGain f (φk (σ (m + 1))) Q x (zk (σ (m + 1))) ≤
      (φ (zk (σ (m + 1))) x - φk (σ (m + 1)) (zk (σ (m + 1)))) / (1 - γTilde) := fun m ↦
    (predGain_le_workingModel_sub hQ_psd).trans ((le_div_iff₀' (sub_pos.2 hγT_lt)).2 <| by
      linarith [(hstep (σ (m + 1))).trans
        (mul_le_mul_of_nonneg_left (predGain_le_workingModel_sub hQ_psd) hγT_nn)])
  have hgain_z_zero : Tendsto (fun m ↦ predGain f (φk (σ (m + 1))) Q x (zk (σ (m + 1))))
      atTop (𝓝 0) :=
    squeeze_zero (fun m ↦ (mul_nonneg hθ.le (hbd_y _)).trans (hadm _).2) hgz_le
      (by simpa using ((ha_lim.comp (tendsto_add_atTop_nat 1)).sub hφk_lim).div_const (1 - γTilde))
  exact zero_mem_clarkeGradSubdiff_of_predGain_tendsto_zero (q := ‖Q‖) (r₀ := R) hM1 hM3 hR
    (fun _ ↦ hQ_symm) (fun _ ↦ hQ_psd) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun m ↦ hwk (σ (m + 1)))
    (fun m ↦ hgkStar (σ (m + 1))) (fun m ↦ hvk (σ (m + 1))) (fun m ↦ hopt (σ (m + 1)))
    tendsto_const_nhds tendsto_const_nhds
    (squeeze_zero (fun m ↦ hbd_y _) (fun m ↦ (le_div_iff₀' hθ).2 (hadm _).2)
      (by simpa using hgain_z_zero.div_const θ))

/-- **Evasive fallback inner-loop convergence under Kiwiel aggregation and $Q \succ 0$**: if at
fixed $x$ with $R_0 > 0$ and symmetric $\alpha$-coercive $Q \succ 0$, each rejected inner iteration
either halves $R_k$ on a contracting trial step $z^k$ or keeps $R_k$ fixed and falls back to $y^k$
with Kiwiel aggregation and bounded $\|g_k\| \le C$, then $0 \in \partial_C^H f(x)$. -/
theorem zero_mem_clarkeGradSubdiff_of_kiwiel_evasive_fallback {f : E → ℝ} {φ : E → E → ℝ}
    {φk : ℕ → E → ℝ} {Q : E →L[ℝ] E} {yk zk gkStar vk gk : ℕ → E} {R : ℕ → ℝ}
    {x : E} {α γ γTilde θ M C : ℝ}
    (hmod : IsFirstOrderModel f φ) (hf_lip : VariationalAnalysis.IsLocallyLipschitzAt f x)
    (hR0 : 0 < R 0) (hQ_symm : ∀ u v : E, ⟪Q u, v⟫_ℝ = ⟪u, Q v⟫_ℝ)
    (hα : 0 < α) (hQ_coerc : ∀ v : E, α * ‖v‖ ^ 2 ≤ ⟪v, Q v⟫_ℝ)
    (hγ_nn : 0 ≤ γ) (hγT : γ < γTilde) (hγT_lt : γTilde < 1) (hθ : 0 < θ) (hM : 0 < M)
    (hwk : ∀ k, IsWorkingModelAt f φ x (φk k))
    (hgkStar : ∀ k, gkStar k ∈ firstVarSubdiff (fun z _ ↦ φk k z) (yk k) x)
    (hvk : ∀ k, vk k ∈ VariationalAnalysis.convexNormalCone (Metric.closedBall x (R k)) (yk k))
    (hopt : ∀ k, gkStar k + Q (yk k - x) + vk k = 0) (hgk_bdd : ∀ k, ‖gk k‖ ≤ C)
    (hbranch : ∀ k,
      (R (k + 1) = R k / 2 ∧ IsAdmissibleTrial f (φk k) Q x (yk k) (zk k) θ M ∧
        ¬ IsAcceptableTrial f (φk k) Q x (zk k) γ ∧
        γTilde * predGain f (φk k) Q x (zk k) ≤ f x - φ (zk k) x) ∨
      (R (k + 1) = R k ∧ IsCuttingPlaneStep f φ (φk k) Q x (yk k) γTilde ∧
        (∀ y, aggregatePlane (φk k) (yk k) (gkStar k) y ≤ φk (k + 1) y) ∧
        (∀ y, cuttingPlane φ (yk k) x (gk k) y ≤ φk (k + 1) y))) :
    (0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff f x := by
  have hQ_psd : ∀ v : E, 0 ≤ ⟪v, Q v⟫_ℝ := fun v ↦
    (mul_nonneg hα.le (sq_nonneg ‖v‖)).trans (hQ_coerc v)
  have hR_pos : ∀ k, 0 < R k := fun k ↦ by
    induction k with | zero => exact hR0 | succ k ih =>
      exact (hbranch k).elim (fun h ↦ by linarith [h.1]) (fun h ↦ by linarith [h.1])
  have hR_anti : Antitone R := antitone_nat_of_succ_le fun k ↦
    (hbranch k).elim (fun h ↦ by linarith [h.1, hR_pos k]) (fun h ↦ by linarith [h.1])
  by_cases hinf : ∀ N : ℕ, ∃ k ≥ N, R (k + 1) = R k / 2
  · choose next hnext_ge hnext_half using hinf
    let σ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next (prev + 1))
    have hσ_mono : StrictMono σ := strictMono_nat_of_lt_succ fun m ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self (σ m)) (hnext_ge (σ m + 1))
    have hσ_half : ∀ m, R (σ m + 1) = R (σ m) / 2 := fun m ↦ by
      cases m with | zero => exact hnext_half 0 | succ m => exact hnext_half (σ m + 1)
    have hR_geom : ∀ m, R (σ m) ≤ R 0 * (1 / 2 : ℝ) ^ m := fun m ↦ by
      induction m with | zero => simpa using hR_anti (Nat.zero_le (σ 0)) | succ m ih =>
        have h1 := hR_anti (hσ_mono (Nat.lt_succ_self m)); rw [hσ_half m] at h1
        rw [pow_succ]; linarith
    have hR_zero : Tendsto (fun m ↦ R (σ m)) atTop (𝓝 0) :=
      squeeze_zero (fun m ↦ (hR_pos (σ m)).le) hR_geom <| by
        simpa using (tendsto_const_nhds (x := R 0)).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
    have hσ_c := fun m ↦
      (hbranch (σ m)).elim (fun h ↦ h.2) fun h ↦ by linarith [h.1, hσ_half m, hR_pos (σ m)]
    exact zero_mem_clarkeGradSubdiff_of_shrinking_radius (q := ‖Q‖) hmod hf_lip hγT hθ hM
      (fun _ ↦ hQ_psd) (fun _ ↦ le_rfl) hR_zero (fun m ↦ hwk (σ m)) (fun m ↦ hgkStar (σ m))
      (fun m ↦ hvk (σ m)) (fun m ↦ hopt (σ m)) (fun m ↦ (hσ_c m).1) (fun m ↦ (hσ_c m).2.1)
      (fun m ↦ (hσ_c m).2.2)
  · push Not at hinf; obtain ⟨k₀, hk₀⟩ := hinf
    have hfb := fun k (hk : k₀ ≤ k) ↦ (hbranch k).elim (fun h ↦ absurd h.1 (hk₀ k hk)) id
    have hR_const : ∀ m, R (k₀ + m) = R k₀ := fun m ↦ by
      induction m with | zero => simp | succ m ih =>
        rw [← Nat.add_assoc, (hfb (k₀ + m) (Nat.le_add_right k₀ m)).1, ih]
    exact (zero_mem_clarkeGradSubdiff_of_kiwiel_fixed_radius (R := R k₀) hmod.1 (hR_pos k₀) hQ_symm
      hα hQ_coerc (hγ_nn.trans hγT.le) hγT_lt (fun m ↦ hwk (k₀ + m)) (fun m ↦ hgkStar (k₀ + m))
      (fun m ↦ hR_const m ▸ hvk (k₀ + m)) (fun m ↦ hopt (k₀ + m))
      (fun m ↦ (hfb (k₀ + m) (Nat.le_add_right k₀ m)).2.2.1)
      (fun m ↦ (hfb (k₀ + m) (Nat.le_add_right k₀ m)).2.2.2) (fun m ↦ hgk_bdd (k₀ + m))
      (fun m ↦ (hfb (k₀ + m) (Nat.le_add_right k₀ m)).2.1)).2.2

/-- **Outer-loop descent and vanishing predicted gains**: if serious steps satisfy
$\gamma (f(x_j) - \Phi_j(z^j)) \le f(x_j) - f(x_{j+1})$ with admissible $z^j$, nonnegative
predicted gain at $y^j$, and $\{f(x_j)\}$ bounded below, then $\{f(x_j)\}$ is antitone and
converges, and both predicted gains at $z^j$ and $y^j$ converge to $0$. -/
theorem tendsto_predGain_zero_of_serious_steps {f : E → ℝ} {φk : ℕ → E → ℝ}
    {Q : ℕ → E →L[ℝ] E} {x yk zk : ℕ → E} {γ θ : ℝ} (hγ : 0 < γ) (hθ : 0 < θ)
    (hgain_y_nn : ∀ j, 0 ≤ predGain f (φk j) (Q j) (x j) (yk j))
    (hadm_dec : ∀ j, θ * predGain f (φk j) (Q j) (x j) (yk j) ≤
      predGain f (φk j) (Q j) (x j) (zk j))
    (hdec : ∀ j, γ * predGain f (φk j) (Q j) (x j) (zk j) ≤ f (x j) - f (x (j + 1)))
    (hbdd : ∃ c : ℝ, ∀ j, c ≤ f (x j)) :
    Antitone (fun j ↦ f (x j)) ∧
      (∃ fStar : ℝ, Tendsto (fun j ↦ f (x j)) atTop (𝓝 fStar)) ∧
      Tendsto (fun j ↦ predGain f (φk j) (Q j) (x j) (zk j)) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ predGain f (φk j) (Q j) (x j) (yk j)) atTop (𝓝 0) := by
  have hgain_z_nn : ∀ j, 0 ≤ predGain f (φk j) (Q j) (x j) (zk j) := fun j ↦
    (mul_nonneg hθ.le (hgain_y_nn j)).trans (hadm_dec j)
  have hanti : Antitone (fun j ↦ f (x j)) := antitone_nat_of_succ_le fun j ↦ by
    linarith [hdec j, mul_nonneg hγ.le (hgain_z_nn j)]
  obtain ⟨c, hc⟩ := hbdd
  have hconv : Tendsto (fun j ↦ f (x j)) atTop (𝓝 (⨅ j, f (x j))) :=
    tendsto_atTop_ciInf hanti ⟨c, fun _ ⟨j, hj⟩ ↦ hj ▸ hc j⟩
  have hgz : Tendsto (fun j ↦ predGain f (φk j) (Q j) (x j) (zk j)) atTop (𝓝 0) :=
    squeeze_zero hgain_z_nn (fun j ↦ (le_div_iff₀' hγ).2 (hdec j))
      (by simpa using (hconv.sub (hconv.comp (tendsto_add_atTop_nat 1))).div_const γ)
  exact ⟨hanti, ⟨⨅ j, f (x j), hconv⟩, hgz,
    squeeze_zero hgain_y_nn (fun j ↦ (le_div_iff₀' hθ).2 (hadm_dec j))
      (by simpa using hgz.div_const θ)⟩

private lemma serious_steps_limit_at_accum {f : E → ℝ} {φ : E → E → ℝ} {φk : ℕ → E → ℝ}
    {Q : ℕ → E →L[ℝ] E} {x yk zk gkStar vk : ℕ → E} {R : ℕ → ℝ} {σ : ℕ → ℕ} {xBar : E}
    {γ θ M : ℝ} (hdiag : ∀ z : E, φ z z = f z) (hf_cont : ContinuousAt f xBar)
    (hγ : 0 < γ) (hθ : 0 < θ) (hQ_psd : ∀ j v, 0 ≤ ⟪v, Q j v⟫_ℝ)
    (hwk : ∀ j, IsWorkingModelAt f φ (x j) (φk j))
    (hgk : ∀ j, gkStar j ∈ firstVarSubdiff (fun z _ ↦ φk j z) (yk j) (x j))
    (hvk : ∀ j, vk j ∈ VariationalAnalysis.convexNormalCone (Metric.closedBall (x j) (R j)) (yk j))
    (hopt : ∀ j, gkStar j + Q j (yk j - x j) + vk j = 0)
    (hadm : ∀ j, IsAdmissibleTrial f (φk j) (Q j) (x j) (yk j) (zk j) θ M)
    (hacc : ∀ j, IsAcceptableTrial f (φk j) (Q j) (x j) (zk j) γ)
    (hstep : ∀ j, x (j + 1) = zk j) (hσ : StrictMono σ) (hx_sub : Tendsto (x ∘ σ) atTop (𝓝 xBar)) :
    (∀ j, f xBar ≤ f (x j)) ∧ Tendsto (fun j ↦ f (x j)) atTop (𝓝 (f xBar)) ∧
      Tendsto (fun j ↦ predGain f (φk j) (Q j) (x j) (yk j)) atTop (𝓝 0) := by
  have hbd := fun j ↦ predGain_bounds_optimality (hQ_psd j)
    ((hwk j).eval_self (hdiag (x j))).le (hgk j) (hvk j) (hopt j)
  have hdec : ∀ j, γ * predGain f (φk j) (Q j) (x j) (zk j) ≤ f (x j) - f (x (j + 1)) := fun j ↦
    hstep j ▸ hacc j
  have hanti : Antitone (fun j ↦ f (x j)) := antitone_nat_of_succ_le fun j ↦ by
    linarith [hdec j, mul_nonneg hγ.le ((mul_nonneg hθ.le (hbd j).2.1).trans (hadm j).2)]
  have hfx_sub : Tendsto (fun m ↦ f (x (σ m))) atTop (𝓝 (f xBar)) := hf_cont.tendsto.comp hx_sub
  have hfx_lb : ∀ j, f xBar ≤ f (x j) := fun j ↦
    le_of_tendsto hfx_sub (eventually_atTop.2 ⟨j, fun m hm ↦ hanti (hm.trans (hσ.id_le m))⟩)
  have ⟨_, ⟨fStar, hfx_conv⟩, _, hgain_y⟩ := tendsto_predGain_zero_of_serious_steps hγ hθ
    (fun j ↦ (hbd j).2.1) (fun j ↦ (hadm j).2) hdec ⟨f xBar, hfx_lb⟩
  rw [tendsto_nhds_unique (hfx_conv.comp hσ.tendsto_atTop) hfx_sub] at hfx_conv
  exact ⟨hfx_lb, hfx_conv, hgain_y⟩

/-- **Oscillatory trajectory criticality (non-convergent serious sequence)**: if serious iterates
$x_{j+1} = z^j$ have an accumulation point $\bar{x}$ along $\sigma$ where $f$ is continuous, yet
$\{x_j\}$ does not converge to $\bar{x}$, then under general symmetric PSD operators $Q_j \succeq 0$
with $\|Q_j\| \le q$ one has $0 \in \partial_C^H f(\bar{x})$ regardless of trust-region radii. -/
theorem zero_mem_clarkeGradSubdiff_of_nonconvergent_serious_iterates {f : E → ℝ} {φ : E → E → ℝ}
    {φk : ℕ → E → ℝ} {Q : ℕ → E →L[ℝ] E} {x yk zk gkStar vk : ℕ → E} {R : ℕ → ℝ}
    {σ : ℕ → ℕ} {xBar : E} {q γ θ M : ℝ}
    (hM1 : IsFirstOrderModelM1 f φ) (hM3 : IsFirstOrderModelM3 φ)
    (hf_cont : ContinuousAt f xBar) (hγ : 0 < γ) (hθ : 0 < θ) (hM : 0 < M)
    (hQ_symm : ∀ j u v, ⟪Q j u, v⟫_ℝ = ⟪u, Q j v⟫_ℝ) (hQ_psd : ∀ j v, 0 ≤ ⟪v, Q j v⟫_ℝ)
    (hQ_bdd : ∀ j, ‖Q j‖ ≤ q) (hwk : ∀ j, IsWorkingModelAt f φ (x j) (φk j))
    (hgk : ∀ j, gkStar j ∈ firstVarSubdiff (fun z _ ↦ φk j z) (yk j) (x j))
    (hvk : ∀ j, vk j ∈ VariationalAnalysis.convexNormalCone (Metric.closedBall (x j) (R j)) (yk j))
    (hopt : ∀ j, gkStar j + Q j (yk j - x j) + vk j = 0)
    (hadm : ∀ j, IsAdmissibleTrial f (φk j) (Q j) (x j) (yk j) (zk j) θ M)
    (hacc : ∀ j, IsAcceptableTrial f (φk j) (Q j) (x j) (zk j) γ) (hstep : ∀ j, x (j + 1) = zk j)
    (hσ : StrictMono σ) (hx_sub : Tendsto (x ∘ σ) atTop (𝓝 xBar))
    (hx_not : ¬ Tendsto x atTop (𝓝 xBar)) :
    (0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff f xBar := by
  have ⟨hfx_lb, hfx_conv, hgain_y⟩ := serious_steps_limit_at_accum hM1.2.1 hf_cont hγ hθ hQ_psd
    hwk hgk hvk hopt hadm hacc hstep hσ hx_sub
  rw [Metric.tendsto_atTop] at hx_not; push Not at hx_not
  obtain ⟨δ, hδ, hfar⟩ := hx_not
  have hex_good : ∀ n : ℕ, ∃ j ≥ n,
      ‖x j - xBar‖ < 1 / ((n : ℝ) + 1) ∧ ‖gkStar j + Q j (yk j - x j)‖ < 1 / ((n : ℝ) + 1) :=
    fun n ↦ by
    set ε : ℝ := 1 / ((n : ℝ) + 1); have hε : 0 < ε := by positivity
    set r : ℝ := min (δ / 2) ε; have hr : 0 < r := lt_min (half_pos hδ) hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hfx_conv (γ * (θ / M) * (r / 2) * ε) (by positivity)
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.1 hx_sub (r / 2) (half_pos hr)
    let m₀ : ℕ := max m (max N₁ n)
    have hσm_ge : max N₁ n ≤ σ m₀ := (le_max_right m _).trans (hσ.id_le m₀)
    have hxm_close : ‖x (σ m₀) - xBar‖ < r / 2 := by
      simpa [dist_eq_norm] using hm m₀ (le_max_left m _)
    have hex_exit : ∃ l : ℕ, σ m₀ < l ∧ r ≤ ‖x l - xBar‖ := by
      obtain ⟨l, hl, hdl⟩ := hfar (σ m₀ + 1); rw [dist_eq_norm] at hdl
      exact ⟨l, by omega, (min_le_left _ _).trans (by linarith)⟩
    classical
    let l : ℕ := Nat.find hex_exit; have hl_spec := Nat.find_spec hex_exit
    have hl_min : ∀ j, σ m₀ ≤ j → j < l → ‖x j - xBar‖ < r := fun j hj1 hj2 ↦
      (eq_or_lt_of_le hj1).elim (fun h ↦ by linarith [h ▸ hxm_close])
        (fun hlt ↦ lt_of_not_ge fun hge ↦ Nat.find_min hex_exit hj2 ⟨hlt, hge⟩)
    have hsum_norm : r / 2 ≤ ∑ j ∈ Finset.Ico (σ m₀) l, ‖x (j + 1) - x j‖ := by
      have htri : ‖x l - x (σ m₀)‖ ≤ ∑ j ∈ Finset.Ico (σ m₀) l, ‖x (j + 1) - x j‖ := by
        rw [← sum_Ico_sub_succ x hl_spec.1.le]; exact norm_sum_le _ _
      have hrev := norm_sub_norm_le (x l - xBar) (x (σ m₀) - xBar)
      rw [show (x l - xBar) - (x (σ m₀) - xBar) = x l - x (σ m₀) by abel] at hrev
      linarith [hl_spec.2, hxm_close]
    have hsum_f : ∑ j ∈ Finset.Ico (σ m₀) l, (f (x j) - f (x (j + 1))) <
        γ * (θ / M) * (r / 2) * ε := by
      have htele : ∑ j ∈ Finset.Ico (σ m₀) l, (f (x j) - f (x (j + 1))) =
          f (x (σ m₀)) - f (x l) := by
        simpa only [sub_neg_eq_add, neg_add_eq_sub] using
          sum_Ico_sub_succ (fun j ↦ -f (x j)) hl_spec.1.le
      have hdist := hN₁ (σ m₀) ((le_max_left N₁ n).trans hσm_ge)
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hfx_lb (σ m₀)))] at hdist
      linarith [hfx_lb l]
    by_contra hall; push Not at hall
    have hbad : γ * (θ / M) * (r / 2) * ε ≤
        ∑ j ∈ Finset.Ico (σ m₀) l, (f (x j) - f (x (j + 1))) := by
      have h1 : γ * (θ / M) * (r / 2) * ε ≤
          ∑ j ∈ Finset.Ico (σ m₀) l, (γ * (θ / M) * ε * ‖x (j + 1) - x j‖) := by
        rw [← Finset.mul_sum, mul_right_comm (γ * (θ / M))]
        exact mul_le_mul_of_nonneg_left hsum_norm (by positivity)
      refine h1.trans (Finset.sum_le_sum fun j hj ↦ ?_)
      rw [Finset.mem_Ico] at hj
      have hg_ge := hall j (((le_max_right N₁ n).trans hσm_ge).trans hj.1)
        ((hl_min j hj.1 hj.2).trans_le (min_le_right _ _))
      have hkol := kolmogorov_estimate_secondOrderModel (hQ_psd j)
        ((hwk j).eval_self (hM1.2.1 (x j))).le (hgk j) (hvk j) (hopt j) hθ hM
        (hadm j).1 (hadm j).2
      have h2 : γ * (θ / M) * ε * ‖x (j + 1) - x j‖ ≤
          γ * ((θ / M) * ‖gkStar j + Q j (yk j - x j)‖ * ‖zk j - x j‖) := by
        rw [hstep j, ← mul_assoc γ, ← mul_assoc γ]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hg_ge (by positivity)) (norm_nonneg _)
      exact (h2.trans (mul_le_mul_of_nonneg_left hkol hγ.le)).trans (hstep j ▸ hacc j)
    linarith
  choose τ hτ_ge hτ_x hτ_g using hex_good
  have hτ_top : Tendsto τ atTop atTop := tendsto_atTop_mono hτ_ge tendsto_id
  have h1n : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hxτ : Tendsto (fun n ↦ x (τ n)) atTop (𝓝 xBar) := by
    simpa using (squeeze_zero_norm (fun n ↦ (hτ_x n).le) h1n).add (tendsto_const_nhds (x := xBar))
  have ⟨hQ_zero, hgap_zero⟩ := tendsto_Q_and_gap_of_predGain_zero hM1.2.1 (fun n ↦ hQ_symm (τ n))
    (fun n ↦ hQ_psd (τ n)) (fun n ↦ hQ_bdd (τ n)) (fun n ↦ hwk (τ n)) (fun n ↦ hgk (τ n))
    (fun n ↦ hvk (τ n)) (fun n ↦ hopt (τ n)) (hgain_y.comp hτ_top)
  have hval : Tendsto (fun n ↦ φk (τ n) (yk (τ n))) atTop (𝓝 (f xBar)) := by
    simpa [sub_sub_cancel] using (hfx_conv.comp hτ_top).sub hgap_zero
  exact zero_mem_clarkeGradSubdiff_of_moving_center_limit hM1 hM3 (fun n ↦ (hwk (τ n)).2.1)
    (fun n ↦ hgk (τ n))
    (by simpa using (squeeze_zero_norm (fun n ↦ (hτ_g n).le) h1n).sub hQ_zero) hxτ hval
    (fun n ↦ (predGain_bounds_optimality (hQ_psd (τ n))
      ((hwk (τ n)).eval_self (hM1.2.1 (x (τ n)))).le (hgk (τ n)) (hvk (τ n)) (hopt (τ n))).2.2.1)

/-- **Strict-model vanishing-radius criticality (Regime B)**: along centers $x_k \to \bar{x}$ with
shrinking radii $R_k \to 0$, bounded PSD operators $Q_k$ ($\|Q_k\| \le q$), and rejected contracting
trial steps under a strict first-order model $(\widehat{M}_2)$, one has
$0 \in \partial_C^H f(\bar{x})$. -/
theorem zero_mem_clarkeGradSubdiff_of_strict_shrinking_radius {f : E → ℝ} {φ : E → E → ℝ}
    {φk : ℕ → E → ℝ} {Q : ℕ → E →L[ℝ] E} {xk yk zk gkStar vk : ℕ → E} {R : ℕ → ℝ}
    {xBar : E} {q γ γTilde θ M : ℝ}
    (hmod : IsStrictFirstOrderModel f φ) (hf_lip : VariationalAnalysis.IsLocallyLipschitzAt f xBar)
    (hγT : γ < γTilde) (hθ : 0 < θ) (hM : 0 < M)
    (hQ_psd : ∀ k v, 0 ≤ ⟪v, Q k v⟫_ℝ) (hQ_bdd : ∀ k, ‖Q k‖ ≤ q)
    (hxk : Tendsto xk atTop (𝓝 xBar)) (hR : Tendsto R atTop (𝓝 0))
    (hwk : ∀ k, IsWorkingModelAt f φ (xk k) (φk k))
    (hgk : ∀ k, gkStar k ∈ firstVarSubdiff (fun z _ ↦ φk k z) (yk k) (xk k))
    (hvk : ∀ k, vk k ∈ VariationalAnalysis.convexNormalCone (Metric.closedBall (xk k) (R k)) (yk k))
    (hopt : ∀ k, gkStar k + Q k (yk k - xk k) + vk k = 0)
    (hadm : ∀ k, IsAdmissibleTrial f (φk k) (Q k) (xk k) (yk k) (zk k) θ M)
    (hrej : ∀ k, ¬ IsAcceptableTrial f (φk k) (Q k) (xk k) (zk k) γ)
    (hcontract : ∀ k, γTilde * predGain f (φk k) (Q k) (xk k) (zk k) ≤ f (xk k) - φ (zk k) (xk k)) :
    (0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff f xBar := by
  have ⟨_, hval, hgk_zero⟩ := contracting_limits_of_rejected hmod.1 hf_lip hγT hθ hM hQ_psd hQ_bdd
    hxk hR hwk hgk hvk hopt hadm hrej hcontract fun hzk ε hε ↦
      (show Tendsto (fun k ↦ (zk k, xk k)) atTop (𝓝 (xBar, xBar)) by
        rw [nhds_prod_eq]; exact hzk.prodMk hxk).eventually (hmod.2.1 xBar ε hε)
  exact zero_mem_clarkeGradSubdiff_of_moving_center_limit hmod.1 hmod.2.2 (fun k ↦ (hwk k).2.1) hgk
    hgk_zero hxk hval fun k ↦ (predGain_bounds_optimality (hQ_psd k)
      ((hwk k).eval_self (hmod.1.2.1 (xk k))).le (hgk k) (hvk k) (hopt k)).2.2.1

/-- **Global outer-loop convergence of the nonsmooth bundle trust-region method** under general
symmetric PSD Hessian substitutes $Q_j \succeq 0$ ($\|Q_j\| \le q$, no coercivity required):
every accumulation point $\bar{x}$ of the serious-iterate sequence $\{x_j\}$ where $f$ is locally
Lipschitz satisfies $0 \in \partial_C^H f(\bar{x})$. -/
theorem zero_mem_clarkeGradSubdiff_of_serious_iterates {f : E → ℝ} {φ : E → E → ℝ}
    {φk : ℕ → E → ℝ} {Q : ℕ → E →L[ℝ] E} {x yk zk gkStar vk : ℕ → E} {R : ℕ → ℝ}
    {σ : ℕ → ℕ} {xBar : E} {q γ γTilde θ M : ℝ}
    (hmod : IsStrictFirstOrderModel f φ) (hf_lip : VariationalAnalysis.IsLocallyLipschitzAt f xBar)
    (hγ : 0 < γ) (hγT : γ < γTilde) (hθ : 0 < θ) (hM : 0 < M)
    (hQ_symm : ∀ j u v, ⟪Q j u, v⟫_ℝ = ⟪u, Q j v⟫_ℝ) (hQ_psd : ∀ j v, 0 ≤ ⟪v, Q j v⟫_ℝ)
    (hQ_bdd : ∀ j, ‖Q j‖ ≤ q) (hwk : ∀ j, IsWorkingModelAt f φ (x j) (φk j))
    (hgk : ∀ j, gkStar j ∈ firstVarSubdiff (fun z _ ↦ φk j z) (yk j) (x j))
    (hvk : ∀ j, vk j ∈ VariationalAnalysis.convexNormalCone (Metric.closedBall (x j) (R j)) (yk j))
    (hopt : ∀ j, gkStar j + Q j (yk j - x j) + vk j = 0)
    (hadm : ∀ j, IsAdmissibleTrial f (φk j) (Q j) (x j) (yk j) (zk j) θ M)
    (hacc : ∀ j, IsAcceptableTrial f (φk j) (Q j) (x j) (zk j) γ) (hstep : ∀ j, x (j + 1) = zk j)
    (hσ : StrictMono σ) (hx_sub : Tendsto (x ∘ σ) atTop (𝓝 xBar))
    (hshrink : (∀ r₀ > (0 : ℝ), ∃ᶠ m in atTop, R (σ m) < r₀) →
      ∃ (l : ℕ → ℕ) (φHat : ℕ → E → ℝ) (QHat : ℕ → E →L[ℝ] E) (RHat : ℕ → ℝ)
        (yHat zHat gHat vHat : ℕ → E),
        Tendsto l atTop atTop ∧ Tendsto RHat atTop (𝓝 0) ∧
        (∀ m v, 0 ≤ ⟪v, QHat m v⟫_ℝ) ∧ (∀ m, ‖QHat m‖ ≤ q) ∧
        (∀ m, IsWorkingModelAt f φ (x (l m)) (φHat m)) ∧
        (∀ m, gHat m ∈ firstVarSubdiff (fun z _ ↦ φHat m z) (yHat m) (x (l m))) ∧
        (∀ m, vHat m ∈ VariationalAnalysis.convexNormalCone
          (Metric.closedBall (x (l m)) (RHat m)) (yHat m)) ∧
        (∀ m, gHat m + QHat m (yHat m - x (l m)) + vHat m = 0) ∧
        (∀ m, IsAdmissibleTrial f (φHat m) (QHat m) (x (l m)) (yHat m) (zHat m) θ M) ∧
        (∀ m, ¬ IsAcceptableTrial f (φHat m) (QHat m) (x (l m)) (zHat m) γ) ∧
        (∀ m, γTilde * predGain f (φHat m) (QHat m) (x (l m)) (zHat m) ≤
          f (x (l m)) - φ (zHat m) (x (l m)))) :
    (0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff f xBar := by
  have hf_cont := continuousAt_of_isLocallyLipschitzAt hf_lip
  by_cases hpos : ∃ r₀ > (0 : ℝ), ∀ᶠ m in atTop, r₀ ≤ R (σ m)
  · obtain ⟨r₀, hr₀, hm_ev⟩ := hpos; obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 hm_ev
    have ⟨_, hfx_conv, hgain_y⟩ := serious_steps_limit_at_accum hmod.1.2.1 hf_cont hγ hθ hQ_psd
      hwk hgk hvk hopt hadm hacc hstep hσ hx_sub
    let τ : ℕ → ℕ := fun m ↦ σ (m + m₀)
    have hτ_top := hσ.tendsto_atTop.comp (tendsto_add_atTop_nat m₀)
    exact zero_mem_clarkeGradSubdiff_of_predGain_tendsto_zero (q := q) (r₀ := r₀) hmod.1 hmod.2.2
      hr₀ (fun m ↦ hQ_symm (τ m)) (fun m ↦ hQ_psd (τ m)) (fun m ↦ hQ_bdd (τ m))
      (fun m ↦ hm₀ (m + m₀) (Nat.le_add_left m₀ m)) (fun m ↦ hwk (τ m)) (fun m ↦ hgk (τ m))
      (fun m ↦ hvk (τ m)) (fun m ↦ hopt (τ m)) (hx_sub.comp (tendsto_add_atTop_nat m₀))
      (hfx_conv.comp hτ_top) (hgain_y.comp hτ_top)
  · by_cases hx_all : Tendsto x atTop (𝓝 xBar)
    · have hfreq : ∀ r₀ > (0 : ℝ), ∃ᶠ m in atTop, R (σ m) < r₀ := fun r₀ hr₀ ↦ by
        rw [Filter.frequently_iff_forall_eventually_exists_and]
        intro p hp; by_contra hnone; push Not at hnone
        exact hpos ⟨r₀, hr₀, hp.mono fun m hm ↦ le_of_not_gt fun hlt ↦ hnone m hlt hm⟩
      obtain ⟨l, φHat, QHat, RHat, yHat, zHat, gHat, vHat, hl, hRHat, hQHat_psd, hQHat_bdd,
        hφHat, hgHat, hvHat, hoptHat, hadmHat, hrejHat, hconHat⟩ := hshrink hfreq
      exact zero_mem_clarkeGradSubdiff_of_strict_shrinking_radius hmod hf_lip hγT hθ hM
        hQHat_psd hQHat_bdd (hx_all.comp hl) hRHat hφHat hgHat hvHat hoptHat hadmHat hrejHat hconHat
    · exact zero_mem_clarkeGradSubdiff_of_nonconvergent_serious_iterates hmod.1 hmod.2.2 hf_cont
        hγ hθ hM hQ_symm hQ_psd hQ_bdd hwk hgk hvk hopt hadm hacc hstep hσ hx_sub hx_all

end ConvergenceTheory

/-! ### Concrete Non-Vacuity Witnesses -/

section Witnesses

private lemma isLocallyLipschitzAt_sq_zero :
    VariationalAnalysis.IsLocallyLipschitzAt (fun x : ℝ ↦ x ^ 2) 0 := by
  refine ⟨2, by norm_num, Metric.ball 0 1, Metric.ball_mem_nhds 0 zero_lt_one, fun y hy z hz ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy hz
  rw [show y ^ 2 - z ^ 2 = (y + z) * (y - z) by ring, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((abs_add_le y z).trans (by linarith)) (abs_nonneg _)

private lemma isWorkingModelAt_sq_zero :
    IsWorkingModelAt (fun x : ℝ ↦ x ^ 2)
      (linearModel (fun x : ℝ ↦ x ^ 2) (fun x : ℝ ↦ (2 : ℝ) * x)) 0 (fun _ ↦ 0) :=
  ⟨convexOn_const 0 convex_univ, fun _ ↦ by simp [linearModel_def], 0,
    fun _ ↦ by simp [linearModel_def], fun _ ↦ by simp [exactnessPlane_def]⟩

/-- Positive and negative `[Nontrivial]` witnesses for `IsAcceptableTrial` and `IsCuttingPlaneStep`
on `ℝ`. -/
private theorem exists_nontrivial_step_tests_pos_neg :
    ∃ (f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (φk : ℝ → ℝ) (Q : ℝ →L[ℝ] ℝ) (x zGood zBad : ℝ),
      IsStrictFirstOrderModel f φ ∧
      IsAcceptableTrial f φk Q x zGood (1 / 2) ∧ ¬ IsAcceptableTrial f φk Q x zBad (1 / 2) ∧
      IsCuttingPlaneStep f φ φk Q x zGood (3 / 4) ∧
      ¬ IsCuttingPlaneStep f φ φk Q x zBad (3 / 4) := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2
  let φ : ℝ → ℝ → ℝ := linearModel f (fun x : ℝ ↦ (2 : ℝ) * x)
  refine ⟨f, φ, fun y ↦ φ y 1 - 1 / 2, 0, 1, 1 / 2, -1, isStrictFirstOrderModel_sq, ?_, ?_, ?_, ?_⟩
    <;> (simp [φ, f, predGain_def, secondOrderModel_def, linearModel_def]; norm_num)

/-- Active `[Nontrivial]` witness on `ℝ` (`f x = x ^ 2`, $Q_k = 0$) for
`zero_mem_clarkeGradSubdiff_of_shrinking_radius`. -/
private theorem witness_shrinking_radius_critical_sq :
    (0 : ℝ) ∈ VariationalAnalysis.clarkeGradSubdiff (fun x : ℝ ↦ x ^ 2) 0 := by
  let R : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  exact zero_mem_clarkeGradSubdiff_of_shrinking_radius (Q := fun _ ↦ 0) (yk := R) (zk := R)
    (gkStar := fun _ ↦ 0) (vk := fun _ ↦ 0) (R := R) (q := 0) (γ := 1 / 4) (γTilde := 1 / 2)
    (θ := 1 / 2) (M := 1) isStrictFirstOrderModel_sq.toIsFirstOrderModel
    isLocallyLipschitzAt_sq_zero (by norm_num) (by norm_num) (by norm_num) (fun _ _ ↦ by simp)
    (fun _ ↦ by simp) tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ isWorkingModelAt_sq_zero)
    (fun _ _ ↦ by simp) (fun k ↦ ⟨by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero,
      abs_of_pos (by positivity : 0 < R k)], fun _ _ ↦ by simp⟩) (fun _ ↦ by simp)
    (fun _ ↦ ⟨by simp, by simp [predGain_def, secondOrderModel_def]⟩) (fun k ↦ by
      simp only [isAcceptableTrial_iff, predGain_def, secondOrderModel_def, zero_apply,
        inner_zero_right, mul_zero, add_zero, zero_pow two_ne_zero, sub_zero, zero_sub, not_le]
      exact neg_lt_zero.2 (sq_pos_of_pos (by positivity : 0 < R k)))
    (fun _ ↦ by simp [predGain_def, secondOrderModel_def, linearModel_def])

/-- Active `[Nontrivial]` witness on `ℝ` (`f x = |x|`, $Q = \mathrm{id}$) for
`zero_mem_clarkeGradSubdiff_of_kiwiel_fixed_radius`. -/
private theorem witness_kiwiel_fixed_radius_critical_abs :
    (0 : ℝ) ∈ VariationalAnalysis.clarkeGradSubdiff (fun x : ℝ ↦ |x|) 0 :=
  (zero_mem_clarkeGradSubdiff_of_kiwiel_fixed_radius (φ := fun y _ : ℝ ↦ |y|) (φk := fun _ _ ↦ 0)
    (Q := ContinuousLinearMap.id ℝ ℝ) (yk := fun _ ↦ 0) (gkStar := fun _ ↦ 0) (vk := fun _ ↦ 0)
    (gk := fun _ ↦ 0) (R := 1) (α := 1) (γTilde := 1 / 2) (C := 0) isStrictFirstOrderModel_abs.1
    zero_lt_one (fun _ _ ↦ by simp) zero_lt_one (fun v ↦ by simp) (by norm_num) (by norm_num)
    (fun _ ↦ ⟨convexOn_const 0 convex_univ, fun _ ↦ abs_nonneg _, 0, fun _ ↦ by simp,
      fun _ ↦ by simp [exactnessPlane_def]⟩) (fun _ _ ↦ by simp)
    (fun _ ↦ ⟨Metric.mem_closedBall_self zero_le_one, fun _ _ ↦ by simp⟩) (fun _ ↦ by simp)
    (fun _ _ ↦ by simp [aggregatePlane_def]) (fun _ _ ↦ by simp [cuttingPlane_def])
    (fun _ ↦ by simp) (fun _ ↦ by simp [predGain_def])).2.2

/-- Active `[Nontrivial]` witness on `ℝ` (`f x = x ^ 2`, $Q_j = 0$ non-coercive PSD) for
`zero_mem_clarkeGradSubdiff_of_serious_iterates`. -/
private theorem witness_serious_iterates_critical_sq_noncoercive :
    (0 : ℝ) ∈ VariationalAnalysis.clarkeGradSubdiff (fun x : ℝ ↦ x ^ 2) 0 :=
  zero_mem_clarkeGradSubdiff_of_serious_iterates (Q := fun _ ↦ 0) (x := fun _ ↦ 0)
    (yk := fun _ ↦ 0) (zk := fun _ ↦ 0) (gkStar := fun _ ↦ 0) (vk := fun _ ↦ 0) (R := fun _ ↦ 1)
    (σ := id) (q := 0) (γ := 1 / 4) (γTilde := 1 / 2) (θ := 1 / 2) (M := 1)
    isStrictFirstOrderModel_sq isLocallyLipschitzAt_sq_zero (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun _ _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ ↦ by simp)
    (fun _ ↦ isWorkingModelAt_sq_zero) (fun _ _ ↦ by simp)
    (fun _ ↦ ⟨Metric.mem_closedBall_self zero_le_one, fun _ _ ↦ by simp⟩) (fun _ ↦ by simp)
    (fun _ ↦ ⟨by simp, by simp [predGain_def]⟩)
    (fun _ ↦ by simp [predGain_def]) (fun _ ↦ rfl) strictMono_id
    tendsto_const_nhds (fun h ↦ absurd (h 1 zero_lt_one) (by simp))

end Witnesses

end PaperLib.BundleTrustRegion
