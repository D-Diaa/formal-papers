module

public import PaperLib.Optimization.NonsmoothOptimization.DualNormMoments
public import PaperLib.Optimization.NonsmoothOptimization.RandomizedSmoothing
public import PaperLib.Optimization.NonsmoothOptimization.SetSmoothness
public import PaperLib.Optimization.NonsmoothOptimization.VectorBallSmoothing
public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity

/-!
# Nonsmooth Optimization: Weak Convexity, Set Smoothness, and Randomized Ball Smoothing

Umbrella module for `PaperLib.Optimization.NonsmoothOptimization`, developing the
variational, set-valued, and stochastic zeroth-order foundations of structured nonsmooth
optimization on top of `Mathlib` and `TauCeti`:

- Weak convexity and weak concavity on real Hilbert spaces
  (`NonsmoothOptimization.IsWeaklyConvexOn`, `NonsmoothOptimization.IsWeaklyConcaveOn`),
  Riesz-identified Clarke subdifferentials (`NonsmoothOptimization.clarkeGradSet`), three-way
  equivalence with quadratic subgradient support and hypomonotonicity
  (`NonsmoothOptimization.isWeaklyConvex_tfae`), weakly convex Moreau envelopes and proximal
  operators on `TauCeti.moreauEnvelope` / `TauCeti.proximalMap`, approximate Clarke and Goldstein
  stationarity, and Tian et al.'s separation witness
  (`PaperLib.Optimization.NonsmoothOptimization.WeakConvexity`).
- Effective domains (`NonsmoothOptimization.setDom`), extended Hausdorff Lipschitz continuity
  (`NonsmoothOptimization.IsHausdorffLipschitzOn`), quadratic set approximation and set smoothness
  (`NonsmoothOptimization.HasQuadSetApproxOn`, `NonsmoothOptimization.IsSetSmoothOn`) with exact
  Minkowski ball inclusions, parametric supremum/infimum value functions
  (`NonsmoothOptimization.pessimisticValue`, `NonsmoothOptimization.optimisticValue`) with
  non-compact Hausdorff-Lipschitz and weak convexity/concavity theorems, second-order Hessian
  Lipschitz remainders, and residual backfilling identities
  (`PaperLib.Optimization.NonsmoothOptimization.SetSmoothness`).
- Robinson–Atenas approximate-to-exact subdifferential transport
  (`NonsmoothOptimization.robinson_atenas_transport`), uniform ball smoothing
  (`NonsmoothOptimization.ballSmoothedFun`), unconditional all-dimension ($m \ge 1$)
  differentiability, unbiasedness, $\sqrt{m} M / \varepsilon$ gradient Lipschitzness, and
  $9 m M^2 \le 16\sqrt{2\pi}\,m M^2$ second-moment bounds for the two-point spherical estimator via
  De Giorgi–Gauss–Green and Gaussian Poincaré concentration, together with the 1D sphere-smoothing
  non-differentiability counterexample
  (`PaperLib.Optimization.NonsmoothOptimization.RandomizedSmoothing`).
- Non-Euclidean dual-norm moment bounds for two-point spherical gradient estimators via canonical
  dual functionals (`NonsmoothOptimization.dualOfInner`), spherical dual-norm fourth-moment factors
  (`NonsmoothOptimization.sphereDualNormFourthMoment`), convexity preservation and one-point
  unbiasedness, fourth-moment spherical difference concentration, Shamir's dual-norm second-moment
  bound, and $\ell_2$/$\ell_1$ specializations
  (`PaperLib.Optimization.NonsmoothOptimization.DualNormMoments`).
- Continuous and Banach- or Hilbert-valued uniform ball smoothing
  (`NonsmoothOptimization.vecBallSmooth`), closed-convex-set invariance via Hahn–Banach separation,
  one-point and two-point spherical Jacobian estimators
  (`NonsmoothOptimization.onePointJacobianEst`, `NonsmoothOptimization.twoPointJacobianEst`,
  `NonsmoothOptimization.vecSphereSmoothJac`), unconditional $C^1$ Fréchet differentiability and
  scalar gradient formulas for arbitrary continuous maps (no Lipschitz assumption), sharp
  $k_1 = 1$ operator-norm Jacobian Lipschitzness ($\sqrt{d}\,L/\varepsilon$), Rademacher integral
  representation of the smoothed Jacobian, Shamir's universal constant sharpness ($k_2 \ge 1$),
  Hilbert-space variance identities, and i.i.d. mini-batch spherical product measures
  (`NonsmoothOptimization.uniformSphereBatchMeasure`) with $1/Q$ variance reduction
  (`PaperLib.Optimization.NonsmoothOptimization.VectorBallSmoothing`).

## Cross-module unifying theorems

- `NonsmoothOptimization.IsSetSmoothOn.isWeaklyConvexOn_pessimisticValue`,
  `NonsmoothOptimization.IsSetSmoothOn.isWeaklyConcaveOn_optimisticValue`: set-smoothness
  weak-convexity/weak-concavity theorems for parametric value functions directly in terms of
  `IsWeaklyConvexOn` and `IsWeaklyConcaveOn`.
- `NonsmoothOptimization.IsWeaklyConvex.ballSmoothedFun`,
  `NonsmoothOptimization.IsWeaklyConcave.ballSmoothedFun`: preservation of `IsWeaklyConvex` and
  `IsWeaklyConcave` under uniform ball smoothing.
- `NonsmoothOptimization.exists_mem_clarkeGradSet_near_of_hasGradientAt_ballSmoothedFun`,
  `NonsmoothOptimization.isApproxClarkeStationary_of_hasGradientAt_ballSmoothedFun`,
  `NonsmoothOptimization.infDist_zero_clarkeGradBall_sq_le_of_hasGradientAt_ballSmoothedFun`:
  direct transport from ball-smoothing gradients of weakly concave Lipschitz functions to exact
  near-point Clarke subgradients and $(\delta, \varepsilon)$-Clarke stationarity.
-/

@[expose] public section

namespace NonsmoothOptimization

section ValueWeakConvexityBridge

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- **Set smoothness induces weak convexity of `pessimisticValue`**: if $Y$ is $L_Y$-set-smooth on
$D$, $g(x, \cdot)$ is $M_g$-Lipschitz on $\mathrm{Conv}(\bigcup_{x' \in D} Y(x'))$, and $g$ is
$L_g$-smooth on $D \times \mathrm{Conv}(\bigcup_{x' \in D} Y(x'))$, then `pessimisticValue g Y` is
$(M_g L_Y + L_g (1 + L_Y))$-weakly convex on $D$. -/
theorem IsSetSmoothOn.isWeaklyConvexOn_pessimisticValue
    {D : Set E₁} {L_Y M_g L_g : ℝ} {Y : E₁ → Set E₂} {g : E₁ × E₂ → ℝ}
    {g' : WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂) →L[ℝ] ℝ}
    (hY : IsSetSmoothOn L_Y D Y) (hMg : 0 ≤ M_g) (hLg : 0 ≤ L_g)
    (hne : ∀ x ∈ D, (Y x).Nonempty)
    (hlipY : ∀ x ∈ D, ∀ z₁ ∈ convexHull ℝ (⋃ x' ∈ D, Y x'), ∀ z₂ ∈ convexHull ℝ (⋃ x' ∈ D, Y x'),
      |g (x, z₁) - g (x, z₂)| ≤ M_g * ‖z₁ - z₂‖)
    (hderiv : ∀ z ∈ WithLp.ofLp ⁻¹' (D ×ˢ convexHull ℝ (⋃ x ∈ D, Y x)),
      HasFDerivWithinAt (fun w : WithLp 2 (E₁ × E₂) ↦ g (WithLp.ofLp w)) (g' z)
        (WithLp.ofLp ⁻¹' (D ×ˢ convexHull ℝ (⋃ x ∈ D, Y x))) z)
    (hlipG : ∀ z₁ ∈ WithLp.ofLp ⁻¹' (D ×ˢ convexHull ℝ (⋃ x ∈ D, Y x)),
      ∀ z₂ ∈ WithLp.ofLp ⁻¹' (D ×ˢ convexHull ℝ (⋃ x ∈ D, Y x)),
      ‖g' z₁ - g' z₂‖ ≤ L_g * ‖z₁ - z₂‖)
    (hbdd : ∀ x ∈ D, BddAbove ((fun y' ↦ g (x, y')) '' Y x)) :
    IsWeaklyConvexOn (hyperObjWeakModulus M_g L_g L_Y) D (pessimisticValue g Y) :=
  hY.convexOn_pessimisticValue_of_lipschitz_fderiv hMg hLg hne hlipY hderiv hlipG hbdd

/-- **Set smoothness induces weak concavity of `optimisticValue`**: if $Y$ is $L_Y$-set-smooth on
$D$, $g(x, \cdot)$ is $M_g$-Lipschitz on $\mathrm{Conv}(\bigcup_{x' \in D} Y(x'))$, and $g$ is
$L_g$-smooth on $D \times \mathrm{Conv}(\bigcup_{x' \in D} Y(x'))$, then `optimisticValue g Y` is
$(M_g L_Y + L_g (1 + L_Y))$-weakly concave on $D$. -/
theorem IsSetSmoothOn.isWeaklyConcaveOn_optimisticValue
    {D : Set E₁} {L_Y M_g L_g : ℝ} {Y : E₁ → Set E₂} {g : E₁ × E₂ → ℝ}
    {g' : WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂) →L[ℝ] ℝ}
    (hY : IsSetSmoothOn L_Y D Y) (hMg : 0 ≤ M_g) (hLg : 0 ≤ L_g)
    (hne : ∀ x ∈ D, (Y x).Nonempty)
    (hlipY : ∀ x ∈ D, ∀ z₁ ∈ convexHull ℝ (⋃ x' ∈ D, Y x'), ∀ z₂ ∈ convexHull ℝ (⋃ x' ∈ D, Y x'),
      |g (x, z₁) - g (x, z₂)| ≤ M_g * ‖z₁ - z₂‖)
    (hderiv : ∀ z ∈ WithLp.ofLp ⁻¹' (D ×ˢ convexHull ℝ (⋃ x ∈ D, Y x)),
      HasFDerivWithinAt (fun w : WithLp 2 (E₁ × E₂) ↦ g (WithLp.ofLp w)) (g' z)
        (WithLp.ofLp ⁻¹' (D ×ˢ convexHull ℝ (⋃ x ∈ D, Y x))) z)
    (hlipG : ∀ z₁ ∈ WithLp.ofLp ⁻¹' (D ×ˢ convexHull ℝ (⋃ x ∈ D, Y x)),
      ∀ z₂ ∈ WithLp.ofLp ⁻¹' (D ×ˢ convexHull ℝ (⋃ x ∈ D, Y x)),
      ‖g' z₁ - g' z₂‖ ≤ L_g * ‖z₁ - z₂‖)
    (hbdd : ∀ x ∈ D, BddBelow ((fun y' ↦ g (x, y')) '' Y x)) :
    IsWeaklyConcaveOn (hyperObjWeakModulus M_g L_g L_Y) D (optimisticValue g Y) :=
  isWeaklyConcaveOn_iff.2
    (hY.convexOn_neg_optimisticValue_of_lipschitz_fderiv hMg hLg hne hlipY hderiv hlipG hbdd)

end ValueWeakConvexityBridge

section BallSmoothingClarkeBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Uniform ball smoothing preserves `IsWeaklyConvex` for continuous functions. -/
theorem IsWeaklyConvex.ballSmoothedFun {ρ : ℝ} {g : E → ℝ} (hg : IsWeaklyConvex ρ g)
    (hcont : Continuous g) (ε : ℝ) : IsWeaklyConvex ρ (ballSmoothedFun ε g) :=
  isWeaklyConvex_iff.2 (convexOn_ballSmoothedFun_add_half_norm_sq hcont (isWeaklyConvex_iff.1 hg) ε)

/-- Uniform ball smoothing preserves `IsWeaklyConcave` for continuous functions. -/
theorem IsWeaklyConcave.ballSmoothedFun {ρ : ℝ} {g : E → ℝ} (hg : IsWeaklyConcave ρ g)
    (hcont : Continuous g) (ε : ℝ) : IsWeaklyConcave ρ (ballSmoothedFun ε g) := by
  have hconv : ConvexOn ℝ Set.univ (fun z ↦ (ρ / 2) * ‖z‖ ^ 2 - g z) := by
    convert isWeaklyConvex_iff.1 hg using 1
    ext z; simp [sub_eq_add_neg, add_comm]
  have hsm := convexOn_half_norm_sq_sub_ballSmoothedFun hcont hconv ε
  rw [isWeaklyConcave_iff, isWeaklyConvex_iff]
  convert hsm using 1
  ext z; simp [sub_eq_add_neg, add_comm]

/-- **Exact near-point Clarke subgradient transport from ball-smoothing gradients** of `M`-Lipschitz
`ρ`-weakly concave functions (`0 ≤ ρ`). -/
theorem exists_mem_clarkeGradSet_near_of_hasGradientAt_ballSmoothedFun
    {g : E → ℝ} {M : NNReal} (hg : LipschitzWith M g) {ε ρ : ℝ} (hε : 0 ≤ ε) (hρ : 0 ≤ ρ)
    (hwc : IsWeaklyConcave ρ g) {x G : E} (hgrad : HasGradientAt (ballSmoothedFun ε g) G x) :
    ∃ y ∈ Metric.closedBall x (Real.sqrt (2 * ε * (M : ℝ))), ∃ w ∈ clarkeGradSet g y,
      ‖w‖ ≤ ‖G‖ + (ρ + 1) * Real.sqrt (2 * ε * (M : ℝ)) ∧
      ‖w‖ ^ 2 ≤ 2 * ‖G‖ ^ 2 + 4 * (ρ + 1) ^ 2 * ε * (M : ℝ) := by
  have hconv : ConvexOn ℝ Set.univ (fun z ↦ (ρ / 2) * ‖z‖ ^ 2 - g z) := by
    convert isWeaklyConvex_iff.1 hwc using 1
    ext z; simp [sub_eq_add_neg, add_comm]
  obtain ⟨y, w, hquad, hy, hw, hwsq⟩ :=
    approx_subgradient_transport_ballSmoothedFun_weaklyConcave hg hε hρ hconv hgrad
  have hmem_neg : -w ∈ clarkeGradSet (-g) y := by
    rw [clarkeGradSet_eq_strongSubdifferential_of_isWeaklyConvex hwc hg.continuous.neg y,
      TauCeti.mem_strongSubdifferential_iff]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun z ↦ ?_⟩
    have hz := hquad z
    simp only [Pi.neg_apply, inner_neg_left]
    norm_cast
    linarith
  have hmem : w ∈ clarkeGradSet g y := by
    simpa only [clarkeGradSet_neg, Set.mem_neg, neg_neg] using hmem_neg
  exact ⟨y, by simpa [Metric.mem_closedBall, dist_eq_norm] using hy, w, hmem, hw, hwsq⟩

/-- Approximate Clarke stationarity at radius `√(2 * ε * M)` controlled by the gradient norm of
`ballSmoothedFun ε g` for `M`-Lipschitz `ρ`-weakly concave `g`. -/
theorem isApproxClarkeStationary_of_hasGradientAt_ballSmoothedFun
    {g : E → ℝ} {M : NNReal} (hg : LipschitzWith M g) {ε ρ : ℝ} (hε : 0 ≤ ε) (hρ : 0 ≤ ρ)
    (hwc : IsWeaklyConcave ρ g) {x G : E} (hgrad : HasGradientAt (ballSmoothedFun ε g) G x) :
    IsApproxClarkeStationary g (Real.sqrt (2 * ε * (M : ℝ)))
      (‖G‖ + (ρ + 1) * Real.sqrt (2 * ε * (M : ℝ))) x :=
  let ⟨y, hy, w, hw, hnorm, _⟩ :=
    exists_mem_clarkeGradSet_near_of_hasGradientAt_ballSmoothedFun hg hε hρ hwc hgrad
  ⟨y, hy, w, hw, hnorm⟩

/-- Squared near-point Clarke stationarity distance bound:
`dist(0, clarkeGradBall g √(2 ε M) x) ^ 2 ≤ 2 ‖G‖^2 + 4 (ρ + 1)^2 ε M` for `M`-Lipschitz
`ρ`-weakly concave `g` (`0 ≤ ρ`). -/
theorem infDist_zero_clarkeGradBall_sq_le_of_hasGradientAt_ballSmoothedFun
    {g : E → ℝ} {M : NNReal} (hg : LipschitzWith M g) {ε ρ : ℝ} (hε : 0 ≤ ε) (hρ : 0 ≤ ρ)
    (hwc : IsWeaklyConcave ρ g) {x G : E} (hgrad : HasGradientAt (ballSmoothedFun ε g) G x) :
    Metric.infDist (0 : E) (clarkeGradBall g (Real.sqrt (2 * ε * (M : ℝ))) x) ^ 2 ≤
      2 * ‖G‖ ^ 2 + 4 * (ρ + 1) ^ 2 * ε * (M : ℝ) := by
  obtain ⟨y, hy, w, hw, _, hwsq⟩ :=
    exists_mem_clarkeGradSet_near_of_hasGradientAt_ballSmoothedFun hg hε hρ hwc hgrad
  have hmem : w ∈ clarkeGradBall g (Real.sqrt (2 * ε * (M : ℝ))) x := by
    rw [clarkeGradBall_def, Set.mem_iUnion₂]
    exact ⟨y, hy, hw⟩
  have hdist : Metric.infDist (0 : E) (clarkeGradBall g (Real.sqrt (2 * ε * (M : ℝ))) x) ≤ ‖w‖ :=
    (Metric.infDist_le_dist_of_mem hmem).trans_eq (by simp [dist_zero_left])
  have hsq : Metric.infDist (0 : E) (clarkeGradBall g (Real.sqrt (2 * ε * (M : ℝ))) x) ^ 2 ≤
      ‖w‖ ^ 2 := by
    nlinarith [Metric.infDist_nonneg (x := (0 : E))
      (s := clarkeGradBall g (Real.sqrt (2 * ε * (M : ℝ))) x), norm_nonneg w]
  exact hsq.trans hwsq

end BallSmoothingClarkeBridge

end NonsmoothOptimization
