module

public import PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.CollisionGeometry
public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannCollision

/-!
# Multi-Species Boltzmann Collision Operators, Weak Forms, and Conservation Laws

Inverse-power and VHS collision kernels, isotropic kernel symmetries, multi-species collision
operators, weak formulations, binary and $M$-species conservation laws, and non-vacuity witnesses.

## Main declarations

- Kernels & symmetries:
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.inversePowerVhsExponent`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.tendsto_inversePowerVhsExponent_atTop`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.vhsCollisionKernel`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.isBoltzmannCollisionKernel_vhsCollisionKernel`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.isotropicCollisionKernel`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.IsBoltzmannCollisionKernel.ae_multiSigmaTransform`,
  `IsBoltzmannCollisionKernel.ae_multiSigmaSwapTransform`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.ae_multiSigmaTransform_involutive`.
- Operators & bridges:
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.multiBoltzmannLossOp`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.multiBoltzmannGainOp`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.multiBoltzmannCollisionOp`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.multiBoltzmannGainIntegrand`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.multiBoltzmannGainSmulIntegrand`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.multiBoltzmannLossIntegrand`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.multiBoltzmannLossSmulIntegrand`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.multiBoltzmannCollisionOp_same_globalMaxwellian`.
- Weak forms, conservation & witnesses:
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integral_multiBoltzmannCollisionOp_smul_eq`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integral_multiBoltzmannCollisionOp_mul_eq`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integral_multiBoltzmannCollisionOp_add_smul_eq`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integral_multiBoltzmannCollisionOp_add_mul_eq`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integral_multiBoltzmannCollisionOp_eq_zero`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integral_multiBoltzmannCollisionOp_momentum_eq_zero`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integral_multiBoltzmannCollisionOp_energy_eq_zero`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.sum_integral_multiBoltzmannCollisionOp_eq_zero`,
  `sum_integral_multiBoltzmannCollisionOp_momentum_eq_zero`,
  `sum_integral_multiBoltzmannCollisionOp_energy_eq_zero`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.exists_isBoltzmannCollisionKernel_vhs`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.exists_not_isBoltzmannCollisionKernel_vhs`.
-/

public section

open Real MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace PaperLib.Analysis.PDE.MultiSpeciesBoltzmann

/-! ### Section 1: Inverse-Power, VHS, and Isotropic Collision Kernels -/

/-- Variable hard sphere (VHS) exponent $\gamma(k, d) = (k - (2 d - 1)) / (k - 1)$. -/
noncomputable def inversePowerVhsExponent (k d : ℝ) : ℝ := (k - (2 * d - 1)) / (k - 1)

/-- Unfolding identity for `inversePowerVhsExponent`. -/
theorem inversePowerVhsExponent_def :
    inversePowerVhsExponent = fun k d ↦ (k - (2 * d - 1)) / (k - 1) := by rfl

/-- Pointwise evaluation formula for `inversePowerVhsExponent`. -/
@[simp, grind =] lemma inversePowerVhsExponent_apply (k d : ℝ) :
    inversePowerVhsExponent k d = (k - (2 * d - 1)) / (k - 1) := by rfl

/-- In dimension $d = 3$, the Maxwell-molecule exponent $k = 5$ gives $\gamma = 0$. -/
lemma inversePowerVhsExponent_five_three : inversePowerVhsExponent 5 3 = 0 := by
  norm_num [inversePowerVhsExponent_apply]

/-- Hard-sphere limit $\lim_{k \to \infty} \gamma(k, d) = 1$ of the inverse-power VHS exponent. -/
theorem tendsto_inversePowerVhsExponent_atTop (d : ℝ) :
    Filter.Tendsto (fun k ↦ inversePowerVhsExponent k d) Filter.atTop (nhds 1) := by
  have hrew : (fun k : ℝ ↦ inversePowerVhsExponent k d) =ᶠ[Filter.atTop]
      fun k ↦ (1 - (2 * d - 1) / k) / (1 - 1 / k) := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with k hk
    rw [inversePowerVhsExponent_apply]; field_simp [(zero_lt_one.trans hk).ne']
  have h1 : Filter.Tendsto (fun k : ℝ ↦ 1 - (2 * d - 1) / k) Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Filter.tendsto_id)
  have h2 : Filter.Tendsto (fun k : ℝ ↦ 1 - 1 / k) Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Filter.tendsto_id)
  have hdiv := h1.div h2 (by norm_num); rw [Pi.div_def] at hdiv
  exact Filter.Tendsto.congr' hrew.symm (by simpa only [sub_zero, div_one] using hdiv)

/-- Variable hard sphere (VHS) collision kernel $B(z, \sigma) = C \lVert z \rVert^\gamma$. -/
noncomputable def vhsCollisionKernel (C γ : ℝ) {d : ℕ}
    (z _σ : EuclideanSpace ℝ (Fin d)) : ℝ := C * ‖z‖ ^ γ

/-- Unfolding identity for `vhsCollisionKernel`. -/
theorem vhsCollisionKernel_def (C γ : ℝ) {d : ℕ} :
    vhsCollisionKernel (d := d) C γ = fun z _ ↦ C * ‖z‖ ^ γ := by rfl

/-- Pointwise evaluation formula for `vhsCollisionKernel`. -/
@[simp, grind =] lemma vhsCollisionKernel_apply (C γ : ℝ) {d : ℕ}
    (z σ : EuclideanSpace ℝ (Fin d)) : vhsCollisionKernel C γ z σ = C * ‖z‖ ^ γ := by rfl

/-- Pseudo-Maxwellian specialization $\gamma = 0$: `vhsCollisionKernel C 0 z σ = C`. -/
lemma vhsCollisionKernel_zero (C : ℝ) {d : ℕ} (z σ : EuclideanSpace ℝ (Fin d)) :
    vhsCollisionKernel C 0 z σ = C := by simp [vhsCollisionKernel_apply]

/-- Pseudo-Maxwellian VHS kernel equals `C * constBoltzmannKernel d`. -/
lemma vhsCollisionKernel_zero_eq_constBoltzmannKernel (C : ℝ) {d : ℕ}
    (z σ : EuclideanSpace ℝ (Fin d)) :
    vhsCollisionKernel C 0 z σ = C * constBoltzmannKernel d z σ := by
  simp [vhsCollisionKernel_apply, constBoltzmannKernel_apply]

/-- Hard-sphere specialization $\gamma = 1$: `vhsCollisionKernel C 1 z σ = C * ‖z‖`. -/
lemma vhsCollisionKernel_one (C : ℝ) {d : ℕ} (z σ : EuclideanSpace ℝ (Fin d)) :
    vhsCollisionKernel C 1 z σ = C * ‖z‖ := by simp [vhsCollisionKernel_apply]

/-- Angular cross-section of `vhsCollisionKernel C γ`. -/
lemma boltzmannAngularIntegral_vhsCollisionKernel (C γ : ℝ) (d : ℕ)
    (z : EuclideanSpace ℝ (Fin d)) : boltzmannAngularIntegral (vhsCollisionKernel C γ) z =
      C * (sphereSurfaceMeasure d).real Set.univ * ‖z‖ ^ γ := by
  rw [boltzmannAngularIntegral_apply]; simp_rw [vhsCollisionKernel_apply]
  rw [integral_const, smul_eq_mul]; ring

private lemma volume_real_closedBall {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    volume.real (Metric.closedBall z R) =
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) := by
  have hpre : Metric.closedBall z R =
      (· + (-z)) ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
    ext w; simp [Metric.mem_closedBall, dist_eq_norm, sub_eq_add_neg]
  simp only [Measure.real, hpre, measure_preimage_add_right]

/-- Any VHS kernel $B(z, \sigma) = C \lVert z \rVert^\gamma$ with $C \ge 0$ and $0 \le \gamma < 2$
satisfies `IsBoltzmannCollisionKernel`. -/
theorem isBoltzmannCollisionKernel_vhsCollisionKernel {C γ : ℝ} (hC : 0 ≤ C) (hγ₀ : 0 ≤ γ)
    (hγ₂ : γ < 2) (d : ℕ) : IsBoltzmannCollisionKernel (vhsCollisionKernel (d := d) C γ) := by
  refine ⟨Continuous.measurable (by
      simpa [Function.uncurry_def, Pi.mul_def, vhsCollisionKernel_apply] using
        (continuous_const (X := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
          (y := C)).mul ((continuous_norm.comp continuous_fst).rpow_const fun _ ↦ Or.inr hγ₀)),
    fun z _ ↦ mul_nonneg hC (Real.rpow_nonneg (norm_nonneg z) γ),
    fun _ _ _ _ _ _ hz _ ↦ by simp only [vhsCollisionKernel_apply, hz],
    Filter.Eventually.of_forall fun _ ↦ integrable_const _,
    Continuous.locallyIntegrable (by
      simpa only [funext (boltzmannAngularIntegral_vhsCollisionKernel C γ d), Pi.mul_def] using
        (continuous_const (X := EuclideanSpace ℝ (Fin d))
          (y := C * (sphereSurfaceMeasure d).real Set.univ)).mul
          (continuous_norm.rpow_const fun _ ↦ Or.inr hγ₀)),
    fun R _hR ↦ ?_⟩
  set S := (sphereSurfaceMeasure d).real Set.univ
  set K := C * S * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
  have htend_r : Filter.Tendsto (fun r : ℝ ↦ (1 + r ^ 2)⁻¹ * (r + R) ^ γ)
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hγ₂)).const_mul ((2 : ℝ) ^ γ))
      (by filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with r hr
          exact mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) γ)) ?_
    filter_upwards [Filter.eventually_ge_atTop (max 1 R)] with r hr
    have hr0 : 0 < r := zero_lt_one.trans_le ((le_max_left 1 R).trans hr)
    have h1 : (1 + r ^ 2)⁻¹ ≤ r ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hr0.le, Real.rpow_two]; exact inv_anti₀ (sq_pos_of_pos hr0) (by linarith)
    have h2 : (r + R) ^ γ ≤ (2 : ℝ) ^ γ * r ^ γ := by
      rw [← Real.mul_rpow two_pos.le hr0.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith [(le_max_right 1 R).trans hr]) hγ₀
    calc (1 + r ^ 2)⁻¹ * (r + R) ^ γ ≤ r ^ (-2 : ℝ) * ((2 : ℝ) ^ γ * r ^ γ) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (2 : ℝ) ^ γ * r ^ (γ - 2) := by
          rw [mul_left_comm, ← Real.rpow_add hr0]; congr 2; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (htend_r.comp tendsto_norm_cobounded_atTop).const_mul K)
    (Filter.Eventually.of_forall fun z ↦ mul_nonneg (by positivity)
      (setIntegral_nonneg measurableSet_closedBall fun w _ ↦ by
        rw [boltzmannAngularIntegral_vhsCollisionKernel]; positivity))
    (Filter.Eventually.of_forall fun z ↦ ?_)
  have hbound : ∫ w in Metric.closedBall z R,
        boltzmannAngularIntegral (vhsCollisionKernel C γ) w ≤
      ∫ _w in Metric.closedBall z R, C * S * (‖z‖ + R) ^ γ := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun w ↦ by
        rw [boltzmannAngularIntegral_vhsCollisionKernel]; positivity)
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)) ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with w hw
    rw [boltzmannAngularIntegral_vhsCollisionKernel]
    have hd : ‖w - z‖ ≤ R := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hw
    have htr := norm_add_le (w - z) z; rw [sub_add_cancel] at htr
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg w) (by linarith) hγ₀)
      (by positivity)
  rw [setIntegral_const, smul_eq_mul, volume_real_closedBall] at hbound
  nlinarith [show 0 ≤ (1 + ‖z‖ ^ 2)⁻¹ by positivity,
    show K * (‖z‖ + R) ^ γ = volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) *
      (C * S * (‖z‖ + R) ^ γ) by dsimp only [K]; ring]

/-- Pseudo-Maxwellian VHS kernel $B(z, \sigma) = C$ ($C \ge 0$) is a Boltzmann kernel. -/
theorem isBoltzmannCollisionKernel_vhsCollisionKernel_zero {C : ℝ} (hC : 0 ≤ C) (d : ℕ) :
    IsBoltzmannCollisionKernel (vhsCollisionKernel (d := d) C 0) :=
  isBoltzmannCollisionKernel_vhsCollisionKernel hC le_rfl (by norm_num) d

/-- Hard-sphere VHS kernel $B(z, \sigma) = C \lVert z \rVert$ ($C \ge 0$) is a Boltzmann kernel. -/
theorem isBoltzmannCollisionKernel_vhsCollisionKernel_one {C : ℝ} (hC : 0 ≤ C) (d : ℕ) :
    IsBoltzmannCollisionKernel (vhsCollisionKernel (d := d) C 1) :=
  isBoltzmannCollisionKernel_vhsCollisionKernel hC zero_le_one one_lt_two d

/-- Isotropic angular collision kernel $B(z, \sigma) = b(\lVert z \rVert, \cos\theta)$. -/
noncomputable def isotropicCollisionKernel (b : ℝ → ℝ → ℝ) {d : ℕ}
    (z σ : EuclideanSpace ℝ (Fin d)) : ℝ := b ‖z‖ (collCosTheta z 0 σ)

/-- Unfolding identity for `isotropicCollisionKernel`. -/
theorem isotropicCollisionKernel_def (b : ℝ → ℝ → ℝ) {d : ℕ} :
    isotropicCollisionKernel (d := d) b = fun z σ ↦ b ‖z‖ (collCosTheta z 0 σ) := by rfl

/-- Pointwise evaluation formula for `isotropicCollisionKernel`. -/
@[simp, grind =] lemma isotropicCollisionKernel_apply (b : ℝ → ℝ → ℝ) {d : ℕ}
    (z σ : EuclideanSpace ℝ (Fin d)) :
    isotropicCollisionKernel b z σ = b ‖z‖ (collCosTheta z 0 σ) := by rfl

/-- Relating `collCosTheta (v - vStar) 0 σ` to `collCosTheta v vStar σ`. -/
@[simp] lemma collCosTheta_sub_zero {d : ℕ} (v vStar σ : EuclideanSpace ℝ (Fin d)) :
    collCosTheta (v - vStar) 0 σ = collCosTheta v vStar σ := by simp [collCosTheta_def]

/-- Micro-reversibility of the scattering cosine under `multiSigmaTransform`. -/
lemma collCosTheta_multiSigmaTransform (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0) {d : ℕ}
    (v vStar : EuclideanSpace ℝ (Fin d)) {σ : EuclideanSpace ℝ (Fin d)} (hσ : ‖σ‖ = 1) :
    collCosTheta (multiSigmaTransform m₁ m₂ ((v, vStar), σ)).1.1
        (multiSigmaTransform m₁ m₂ ((v, vStar), σ)).1.2
        (multiSigmaTransform m₁ m₂ ((v, vStar), σ)).2 = collCosTheta v vStar σ := by
  rw [multiSigmaTransform_apply, collCosTheta_def, collCosTheta_def]; dsimp only
  rw [norm_multiSigmaPostVel_sub_eq m₁ m₂ hm v vStar hσ,
    multiSigmaPostVel_sub_multiSigmaPostVelStar m₁ m₂ hm]
  by_cases hvv : v - vStar = 0
  · simp [hvv]
  · rw [smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvv), one_smul, real_inner_comm]

/-- Micro-reversibility of `isotropicCollisionKernel b` under `multiSigmaTransform`. -/
theorem isotropicCollisionKernel_multiSigmaTransform (b : ℝ → ℝ → ℝ) (m₁ m₂ : ℝ)
    (hm : m₁ + m₂ ≠ 0) {d : ℕ} (v vStar : EuclideanSpace ℝ (Fin d))
    {σ : EuclideanSpace ℝ (Fin d)} (hσ : ‖σ‖ = 1) :
    isotropicCollisionKernel b ((multiSigmaTransform m₁ m₂ ((v, vStar), σ)).1.1 -
        (multiSigmaTransform m₁ m₂ ((v, vStar), σ)).1.2)
        (multiSigmaTransform m₁ m₂ ((v, vStar), σ)).2 =
      isotropicCollisionKernel b (v - vStar) σ := by
  simp only [isotropicCollisionKernel_apply, collCosTheta_sub_zero,
    collCosTheta_multiSigmaTransform m₁ m₂ hm v vStar hσ]
  rw [multiSigmaTransform_apply]; dsimp only
  rw [norm_multiSigmaPostVel_sub_eq m₁ m₂ hm v vStar hσ]

/-- Partner-swap symmetry of `collCosTheta`. -/
@[simp] lemma collCosTheta_swap {d : ℕ} (v vStar σ : EuclideanSpace ℝ (Fin d)) :
    collCosTheta vStar v (-σ) = collCosTheta v vStar σ := by
  rw [collCosTheta_def, collCosTheta_def, norm_sub_rev,
    show vStar - v = -(v - vStar) by abel, smul_neg, inner_neg_neg]

/-- Partner-swap symmetry of `isotropicCollisionKernel b` under `multiSigmaSwapTransform`. -/
theorem isotropicCollisionKernel_swap (b : ℝ → ℝ → ℝ) {d : ℕ}
    (v vStar σ : EuclideanSpace ℝ (Fin d)) :
    isotropicCollisionKernel b (vStar - v) (-σ) = isotropicCollisionKernel b (v - vStar) σ := by
  rw [isotropicCollisionKernel_apply, isotropicCollisionKernel_apply, norm_sub_rev,
    collCosTheta_sub_zero, collCosTheta_sub_zero, collCosTheta_swap]

section KernelSymmetries
variable {d : ℕ}

/-- Micro-reversibility of any `IsBoltzmannCollisionKernel` under `multiSigmaTransform`. -/
theorem IsBoltzmannCollisionKernel.multiSigmaTransform
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) {m₁ m₂ : ℝ} (hm : m₁ + m₂ ≠ 0)
    {v vStar : EuclideanSpace ℝ (Fin d)} (hvv : v ≠ vStar)
    {σ : EuclideanSpace ℝ (Fin d)} (hσ : ‖σ‖ = 1) :
    B ((MultiSpeciesBoltzmann.multiSigmaTransform m₁ m₂ ((v, vStar), σ)).1.1 -
        (MultiSpeciesBoltzmann.multiSigmaTransform m₁ m₂ ((v, vStar), σ)).1.2)
      (MultiSpeciesBoltzmann.multiSigmaTransform m₁ m₂ ((v, vStar), σ)).2 = B (v - vStar) σ := by
  rw [multiSigmaTransform_apply]; dsimp only
  have hne : ‖v - vStar‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hvv)
  exact hB.apply_eq_of_norm_eq _ _ _ _
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hne]) hσ
    (norm_multiSigmaPostVel_sub_eq m₁ m₂ hm v vStar hσ) (by
      rw [multiSigmaPostVel_sub_multiSigmaPostVelStar m₁ m₂ hm, real_inner_smul_left,
        real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, real_inner_comm])

/-- Partner-swap invariance of any `IsBoltzmannCollisionKernel`. -/
theorem IsBoltzmannCollisionKernel.multiSigmaSwapTransform
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (v vStar : EuclideanSpace ℝ (Fin d))
    {σ : EuclideanSpace ℝ (Fin d)} (hσ : ‖σ‖ = 1) : B (vStar - v) (-σ) = B (v - vStar) σ := by
  rw [show vStar - v = -(v - vStar) by abel, hB.neg_left _ ((norm_neg σ).trans hσ),
    hB.neg_right _ hσ]

/-- For $1 \le d$, almost every velocity pair $(v, v_*)$ satisfies $v \neq v_*$. -/
lemma ae_fst_ne_snd_volume_prod (hd : 1 ≤ d) :
    ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ∂volume.prod volume,
      p.1 ≠ p.2 := by
  rw [ae_iff, show {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | ¬ p.1 ≠ p.2} =
    {p | p.1 = p.2} by ext p; simp,
    Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  simp_rw [show ∀ v : EuclideanSpace ℝ (Fin d), Prod.mk v ⁻¹'
    {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | p.1 = p.2} = {v} from
      fun v ↦ Set.ext fun w ↦ by simp [eq_comm], measure_singleton, lintegral_zero]

private lemma ae_ne_and_norm_eq_one (hd : 1 ≤ d) :
    ∀ᵐ q ∂(((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume).prod
      (sphereSurfaceMeasure d)), q.1.1 ≠ q.1.2 ∧ ‖q.2‖ = 1 :=
  (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
    (ae_fst_ne_snd_volume_prod hd)).and (QuasiMeasurePreserving.ae
      Measure.quasiMeasurePreserving_snd (ae_norm_eq_one_sphereSurfaceMeasure (d := d)))

/-- Almost-everywhere involutivity of `multiSigmaTransform` for $1 \le d$, $m_1 + m_2 \neq 0$. -/
theorem ae_multiSigmaTransform_involutive (hd : 1 ≤ d) (m₁ m₂ : ℝ) (hm : m₁ + m₂ ≠ 0) :
    ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
      multiSigmaTransform m₁ m₂ (multiSigmaTransform m₁ m₂ q) = q := by
  filter_upwards [ae_ne_and_norm_eq_one hd] with q ⟨hvv, hσ⟩
  exact multiSigmaTransform_involutive m₁ m₂ hm hvv hσ

/-- Commutation `multiSigmaTransform m₂ m₁ ∘ multiSigmaSwapTransform =
multiSigmaSwapTransform ∘ multiSigmaTransform m₁ m₂`. -/
lemma multiSigmaTransform_comp_multiSigmaSwapTransform (m₁ m₂ : ℝ)
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :
    multiSigmaTransform m₂ m₁ (multiSigmaSwapTransform q) =
      multiSigmaSwapTransform (multiSigmaTransform m₁ m₂ q) := by
  rw [multiSigmaSwapTransform_apply, multiSigmaTransform_apply, multiSigmaTransform_apply,
    multiSigmaSwapTransform_apply]
  refine Prod.ext (Prod.ext (multiSigmaPostVel_swap m₁ m₂ q.1.1 q.1.2 q.2)
    (multiSigmaPostVelStar_swap m₁ m₂ q.1.1 q.1.2 q.2)) ?_
  dsimp only [Prod.fst_swap, Prod.snd_swap]
  rw [norm_sub_rev, show q.1.2 - q.1.1 = -(q.1.1 - q.1.2) by abel, smul_neg]

/-- Almost-everywhere micro-reversibility of an `IsBoltzmannCollisionKernel`. -/
theorem IsBoltzmannCollisionKernel.ae_multiSigmaTransform (hd : 1 ≤ d)
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) {m₁ m₂ : ℝ} (hm : m₁ + m₂ ≠ 0) :
    ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
      B ((MultiSpeciesBoltzmann.multiSigmaTransform m₁ m₂ q).1.1 -
          (MultiSpeciesBoltzmann.multiSigmaTransform m₁ m₂ q).1.2)
        (MultiSpeciesBoltzmann.multiSigmaTransform m₁ m₂ q).2 = B (q.1.1 - q.1.2) q.2 := by
  filter_upwards [ae_ne_and_norm_eq_one hd] with q ⟨hvv, hσ⟩
  exact IsBoltzmannCollisionKernel.multiSigmaTransform hB hm hvv hσ

/-- Almost-everywhere partner-swap invariance of an `IsBoltzmannCollisionKernel`. -/
theorem IsBoltzmannCollisionKernel.ae_multiSigmaSwapTransform
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) :
    ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
      B (q.1.2 - q.1.1) (-q.2) = B (q.1.1 - q.1.2) q.2 := by
  filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
    (ae_norm_eq_one_sphereSurfaceMeasure (d := d))] with q hσ
  exact IsBoltzmannCollisionKernel.multiSigmaSwapTransform hB q.1.1 q.1.2 hσ

end KernelSymmetries

/-! ### Section 2: Multi-Species Collision Operators, Integrands, and Equal-Mass Bridge -/

section MultiSpeciesOperators
variable {d : ℕ}

/-- Multi-species Boltzmann loss operator $Q_{12}^-(f, g)(v)$ in the $\sigma$-representation. -/
noncomputable def multiBoltzmannLossOp (_m₁ _m₂ : ℝ)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f v * ∫ vStar, boltzmannAngularIntegral B (v - vStar) * g vStar

section
variable (m₁ m₂ : ℝ) (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
  (f g : EuclideanSpace ℝ (Fin d) → ℝ)

/-- Unfolding identity for `multiBoltzmannLossOp`. -/
theorem multiBoltzmannLossOp_def : multiBoltzmannLossOp m₁ m₂ B f g = fun v ↦
    f v * ∫ vStar, boltzmannAngularIntegral B (v - vStar) * g vStar := by rfl

/-- Pointwise evaluation formula for `multiBoltzmannLossOp`. -/
@[simp, grind =] lemma multiBoltzmannLossOp_apply (v : EuclideanSpace ℝ (Fin d)) :
    multiBoltzmannLossOp m₁ m₂ B f g v =
      f v * ∫ vStar, boltzmannAngularIntegral B (v - vStar) * g vStar := by rfl

/-- Multi-species Boltzmann gain operator $Q_{12}^+(f, g)(v)$ in the $\sigma$-representation. -/
noncomputable def multiBoltzmannGainOp (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ vStar, ∫ σ, B (v - vStar) σ * f (multiSigmaPostVel m₁ m₂ v vStar σ) *
    g (multiSigmaPostVelStar m₁ m₂ v vStar σ) ∂sphereSurfaceMeasure d

/-- Unfolding identity for `multiBoltzmannGainOp`. -/
theorem multiBoltzmannGainOp_def : multiBoltzmannGainOp m₁ m₂ B f g = fun v ↦
    ∫ vStar, ∫ σ, B (v - vStar) σ * f (multiSigmaPostVel m₁ m₂ v vStar σ) *
      g (multiSigmaPostVelStar m₁ m₂ v vStar σ) ∂sphereSurfaceMeasure d := by rfl

/-- Pointwise evaluation formula for `multiBoltzmannGainOp`. -/
@[simp, grind =] lemma multiBoltzmannGainOp_apply (v : EuclideanSpace ℝ (Fin d)) :
    multiBoltzmannGainOp m₁ m₂ B f g v = ∫ vStar, ∫ σ, B (v - vStar) σ *
      f (multiSigmaPostVel m₁ m₂ v vStar σ) *
      g (multiSigmaPostVelStar m₁ m₂ v vStar σ) ∂sphereSurfaceMeasure d := by rfl

/-- Multi-species Boltzmann collision operator $Q_{12} = Q_{12}^+ - Q_{12}^-$. -/
noncomputable def multiBoltzmannCollisionOp (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  multiBoltzmannGainOp m₁ m₂ B f g v - multiBoltzmannLossOp m₁ m₂ B f g v

/-- Unfolding identity for `multiBoltzmannCollisionOp`. -/
theorem multiBoltzmannCollisionOp_def : multiBoltzmannCollisionOp m₁ m₂ B f g = fun v ↦
    multiBoltzmannGainOp m₁ m₂ B f g v - multiBoltzmannLossOp m₁ m₂ B f g v := by rfl

/-- Pointwise evaluation formula for `multiBoltzmannCollisionOp`. -/
@[simp, grind =] lemma multiBoltzmannCollisionOp_apply (v : EuclideanSpace ℝ (Fin d)) :
    multiBoltzmannCollisionOp m₁ m₂ B f g v =
      multiBoltzmannGainOp m₁ m₂ B f g v - multiBoltzmannLossOp m₁ m₂ B f g v := by rfl

/-- Scalar-valued multi-species gain collision integrand. -/
noncomputable def multiBoltzmannGainIntegrand (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  B (q.1.1 - q.1.2) q.2 * f (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) *
    g (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2) * ψ q.1.1

/-- Unfolding identity for `multiBoltzmannGainIntegrand`. -/
theorem multiBoltzmannGainIntegrand_def (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    multiBoltzmannGainIntegrand m₁ m₂ B f g ψ = fun q ↦ B (q.1.1 - q.1.2) q.2 *
      f (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) *
      g (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2) * ψ q.1.1 := by rfl

/-- Pointwise evaluation formula for `multiBoltzmannGainIntegrand`. -/
@[simp, grind =] lemma multiBoltzmannGainIntegrand_apply (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :
    multiBoltzmannGainIntegrand m₁ m₂ B f g ψ q = B (q.1.1 - q.1.2) q.2 *
      f (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) *
      g (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2) * ψ q.1.1 := by rfl

/-- Banach-space-valued multi-species gain collision integrand. -/
noncomputable def multiBoltzmannGainSmulIntegrand {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ψ : EuclideanSpace ℝ (Fin d) → E)
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) : E :=
  (B (q.1.1 - q.1.2) q.2 * f (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) *
    g (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2)) • ψ q.1.1

/-- Unfolding identity for `multiBoltzmannGainSmulIntegrand`. -/
theorem multiBoltzmannGainSmulIntegrand_def {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ψ : EuclideanSpace ℝ (Fin d) → E) :
    multiBoltzmannGainSmulIntegrand m₁ m₂ B f g ψ = fun q ↦ (B (q.1.1 - q.1.2) q.2 *
      f (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) *
      g (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2)) • ψ q.1.1 := by rfl

/-- Pointwise evaluation formula for `multiBoltzmannGainSmulIntegrand`. -/
@[simp, grind =] lemma multiBoltzmannGainSmulIntegrand_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ψ : EuclideanSpace ℝ (Fin d) → E)
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :
    multiBoltzmannGainSmulIntegrand m₁ m₂ B f g ψ q = (B (q.1.1 - q.1.2) q.2 *
      f (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) *
      g (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2)) • ψ q.1.1 := by rfl
end

section
variable (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
  (f g : EuclideanSpace ℝ (Fin d) → ℝ)

/-- Scalar-valued multi-species loss collision integrand. -/
noncomputable def multiBoltzmannLossIntegrand (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  B (q.1.1 - q.1.2) q.2 * f q.1.1 * g q.1.2 * ψ q.1.1

/-- Unfolding identity for `multiBoltzmannLossIntegrand`. -/
theorem multiBoltzmannLossIntegrand_def (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    multiBoltzmannLossIntegrand B f g ψ = fun q ↦
      B (q.1.1 - q.1.2) q.2 * f q.1.1 * g q.1.2 * ψ q.1.1 := by rfl

/-- Pointwise evaluation formula for `multiBoltzmannLossIntegrand`. -/
@[simp, grind =] lemma multiBoltzmannLossIntegrand_apply (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :
    multiBoltzmannLossIntegrand B f g ψ q =
      B (q.1.1 - q.1.2) q.2 * f q.1.1 * g q.1.2 * ψ q.1.1 := by rfl

/-- Banach-space-valued multi-species loss collision integrand. -/
noncomputable def multiBoltzmannLossSmulIntegrand {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ψ : EuclideanSpace ℝ (Fin d) → E)
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) : E :=
  (B (q.1.1 - q.1.2) q.2 * f q.1.1 * g q.1.2) • ψ q.1.1

/-- Unfolding identity for `multiBoltzmannLossSmulIntegrand`. -/
theorem multiBoltzmannLossSmulIntegrand_def {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ψ : EuclideanSpace ℝ (Fin d) → E) :
    multiBoltzmannLossSmulIntegrand B f g ψ = fun q ↦
      (B (q.1.1 - q.1.2) q.2 * f q.1.1 * g q.1.2) • ψ q.1.1 := by rfl

/-- Pointwise evaluation formula for `multiBoltzmannLossSmulIntegrand`. -/
@[simp, grind =] lemma multiBoltzmannLossSmulIntegrand_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ψ : EuclideanSpace ℝ (Fin d) → E)
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :
    multiBoltzmannLossSmulIntegrand B f g ψ q =
      (B (q.1.1 - q.1.2) q.2 * f q.1.1 * g q.1.2) • ψ q.1.1 := by rfl
end

/-- Equal-species loss operator agrees identically with `boltzmannLossOp`. -/
lemma multiBoltzmannLossOp_eq_boltzmannLossOp (m₁ m₂ : ℝ)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    multiBoltzmannLossOp m₁ m₂ B f f v = boltzmannLossOp B f v := by
  rw [multiBoltzmannLossOp_apply, boltzmannLossOp_apply]

/-- Pointwise equal-mass $\sigma$/$\omega$ bridge on the post-collisional gain product. -/
lemma multiSigmaPostVel_gain_prod_collSigmaOfOmega {m : ℝ} (hm : m ≠ 0)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) (v vStar : EuclideanSpace ℝ (Fin d))
    (hvv : v ≠ vStar) (ω : EuclideanSpace ℝ (Fin d)) :
    f (multiSigmaPostVel m m v vStar (collSigmaOfOmega v vStar ω)) *
        g (multiSigmaPostVelStar m m v vStar (collSigmaOfOmega v vStar ω)) =
      f (elasticPostVel v vStar ω) * g (elasticPostVelStar v vStar ω) := by
  have hm2 : m + m ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero hm
  rw [← multiElasticPostVel_eq_multiSigmaPostVel m m hm2 v vStar hvv ω,
    ← multiElasticPostVelStar_eq_multiSigmaPostVelStar m m hm2 v vStar hvv ω,
    multiElasticPostVel_same hm, multiElasticPostVelStar_same hm]

/-- Equal-mass global Maxwellian equilibrium:
$Q_{m,m}(\mathcal{M}_{\rho, u, T}, \mathcal{M}_{\rho, u, T}) = 0$ for every $m \neq 0$. -/
theorem multiBoltzmannCollisionOp_same_globalMaxwellian {m : ℝ} (hm : m ≠ 0)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    multiBoltzmannCollisionOp m m B (globalMaxwellian ρ u T) (globalMaxwellian ρ u T) v = 0 := by
  have hm2 : m + m ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero hm
  rw [multiBoltzmannCollisionOp_apply, multiBoltzmannGainOp_apply, multiBoltzmannLossOp_apply]
  simp_rw [boltzmannAngularIntegral_apply]
  have hinner (vStar : EuclideanSpace ℝ (Fin d)) :
      (∫ σ, B (v - vStar) σ * globalMaxwellian ρ u T (multiSigmaPostVel m m v vStar σ) *
          globalMaxwellian ρ u T (multiSigmaPostVelStar m m v vStar σ) ∂sphereSurfaceMeasure d) =
        globalMaxwellian ρ u T v *
          ((∫ σ, B (v - vStar) σ ∂sphereSurfaceMeasure d) * globalMaxwellian ρ u T vStar) := by
    rw [← integral_mul_const, ← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := d)] with σ hσ
    have hshift : multiSigmaPostVel m m (v - u) (vStar - u) σ =
        multiSigmaPostVel m m v vStar σ - u ∧
        multiSigmaPostVelStar m m (v - u) (vStar - u) σ =
          multiSigmaPostVelStar m m v vStar σ - u := by
      constructor <;> (ext i; simp [multiSigmaPostVel_apply, multiSigmaPostVelStar_apply,
        collCenterOfMass_def]; field_simp [hm2]; ring)
    have hsq_m := hshift.1 ▸ hshift.2 ▸
      multiSigmaPostVel_weighted_norm_sq m m hm2 (v - u) (vStar - u) hσ
    have hsq : ‖multiSigmaPostVel m m v vStar σ - u‖ ^ 2 +
          ‖multiSigmaPostVelStar m m v vStar σ - u‖ ^ 2 = ‖v - u‖ ^ 2 + ‖vStar - u‖ ^ 2 := by
      simpa [mul_add, ← mul_assoc, inv_mul_cancel₀ hm] using congrArg (m⁻¹ * ·) hsq_m
    have hexp : Real.exp (-‖multiSigmaPostVel m m v vStar σ - u‖ ^ 2 / (2 * T)) *
          Real.exp (-‖multiSigmaPostVelStar m m v vStar σ - u‖ ^ 2 / (2 * T)) =
        Real.exp (-‖v - u‖ ^ 2 / (2 * T)) * Real.exp (-‖vStar - u‖ ^ 2 / (2 * T)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; linear_combination -hsq / (2 * T)
    simp only [globalMaxwellian_apply]
    linear_combination B (v - vStar) σ * (ρ * (2 * Real.pi * T) ^ (-(d : ℝ) / 2)) ^ 2 * hexp
  simp_rw [hinner, integral_const_mul, sub_self]

end MultiSpeciesOperators

/-! ### Section 3: Weak Formulations (`weak_bispecies`, `weak_bispecies_sum`,
`weak_monospecies`) -/

section WeakFormulations

section BispeciesWeak
variable {d : ℕ} (hd : 1 ≤ d) {m₁ m₂ : ℝ} (hm : m₁ + m₂ ≠ 0)
  {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  (hB_trans : ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
    B ((multiSigmaTransform m₁ m₂ q).1.1 - (multiSigmaTransform m₁ m₂ q).1.2)
      (multiSigmaTransform m₁ m₂ q).2 = B (q.1.1 - q.1.2) q.2)
  {f g : EuclideanSpace ℝ (Fin d) → ℝ}
include hd hm hB_trans

private lemma weak_bispecies_aux
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ψ : EuclideanSpace ℝ (Fin d) → E}
    (hGain : Integrable (multiBoltzmannGainSmulIntegrand m₁ m₂ B f g ψ)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hLoss : Integrable (multiBoltzmannLossSmulIntegrand B f g ψ)
      ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    Integrable (fun q ↦ (B (q.1.1 - q.1.2) q.2 * f q.1.1 * g q.1.2) •
        (ψ (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) - ψ q.1.1))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) ∧
      (∫ v, (multiBoltzmannCollisionOp m₁ m₂ B f g v) • ψ v) =
        ∫ q, (B (q.1.1 - q.1.2) q.2 * f q.1.1 * g q.1.2) •
            (ψ (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) - ψ q.1.1)
          ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
  let μ : Measure ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d)) := (volume.prod volume).prod (sphereSurfaceMeasure d)
  let G := multiBoltzmannGainSmulIntegrand m₁ m₂ B f g ψ
  let L := multiBoltzmannLossSmulIntegrand B f g ψ
  let G' : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) → E :=
    fun q ↦ (B (q.1.1 - q.1.2) q.2 * f q.1.1 * g q.1.2) •
      ψ (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2)
  have hae : (fun q ↦ G (multiSigmaTransform m₁ m₂ q)) =ᵐ[μ] G' := by
    filter_upwards [ae_multiSigmaTransform_involutive hd m₁ m₂ hm, hB_trans] with q hinv hBq
    dsimp only [G, G']
    rw [multiBoltzmannGainSmulIntegrand_apply, hBq,
      show multiSigmaPostVel m₁ m₂ (multiSigmaTransform m₁ m₂ q).1.1
          (multiSigmaTransform m₁ m₂ q).1.2 (multiSigmaTransform m₁ m₂ q).2 = q.1.1 from by
        simpa [multiSigmaTransform_apply] using congrArg (·.1.1) hinv,
      show multiSigmaPostVelStar m₁ m₂ (multiSigmaTransform m₁ m₂ q).1.1
          (multiSigmaTransform m₁ m₂ q).1.2 (multiSigmaTransform m₁ m₂ q).2 = q.1.2 from by
        simpa [multiSigmaTransform_apply] using congrArg (·.1.2) hinv,
      multiSigmaTransform_apply]
  have hG'_int : Integrable G' μ := (((measurePreserving_multiSigmaTransform hd m₁ m₂
    hm).integrable_comp hGain.aestronglyMeasurable).mpr hGain).congr hae
  have hGain_pt (v) : (∫ vStar, ∫ σ, G ((v, vStar), σ) ∂sphereSurfaceMeasure d) =
      (multiBoltzmannGainOp m₁ m₂ B f g v) • ψ v := by
    simp only [G, multiBoltzmannGainSmulIntegrand_apply, multiBoltzmannGainOp_apply]
    simp_rw [integral_smul_const]
  have hLoss_pt (v) : (∫ vStar, ∫ σ, L ((v, vStar), σ) ∂sphereSurfaceMeasure d) =
      (multiBoltzmannLossOp m₁ m₂ B f g v) • ψ v := by
    simp only [L, multiBoltzmannLossSmulIntegrand_apply, multiBoltzmannLossOp_apply,
      boltzmannAngularIntegral_apply, integral_smul_const]
    simp_rw [mul_assoc (B _ _), integral_mul_const, ← mul_assoc _ (f v), mul_comm _ (f v),
      mul_assoc (f v), integral_const_mul]
  refine ⟨(hG'_int.sub hLoss).congr (Filter.Eventually.of_forall fun q ↦ by
    dsimp only [G', L]; rw [Pi.sub_apply, multiBoltzmannLossSmulIntegrand_apply, smul_sub]), ?_⟩
  have h1 : (∫ v, (multiBoltzmannCollisionOp m₁ m₂ B f g v) • ψ v) =
      (∫ q, G q ∂μ) - ∫ q, L q ∂μ := by
    simp_rw [multiBoltzmannCollisionOp_apply, sub_smul]
    rw [integral_sub (hGain.integral_prod_left.integral_prod_left.congr
          (Filter.Eventually.of_forall hGain_pt))
        (hLoss.integral_prod_left.integral_prod_left.congr (Filter.Eventually.of_forall hLoss_pt)),
      integral_prod _ hGain, integral_prod _ hGain.integral_prod_left,
      integral_prod _ hLoss, integral_prod _ hLoss.integral_prod_left]
    congr 1
    · exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ (hGain_pt v).symm)
    · exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ (hLoss_pt v).symm)
  rw [h1, ← integral_multiSigmaTransform_eq hd m₁ m₂ hm G, integral_congr_ae hae,
    ← integral_sub hG'_int hLoss]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q ↦ by
    dsimp only [G', L]; rw [multiBoltzmannLossSmulIntegrand_apply, smul_sub])

/-- Single-species weak formulation (`weak_bispecies`) for Banach-space-valued observables. -/
theorem integral_multiBoltzmannCollisionOp_smul_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ψ : EuclideanSpace ℝ (Fin d) → E}
    (hGain : Integrable (multiBoltzmannGainSmulIntegrand m₁ m₂ B f g ψ)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hLoss : Integrable (multiBoltzmannLossSmulIntegrand B f g ψ)
      ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    (∫ v, (multiBoltzmannCollisionOp m₁ m₂ B f g v) • ψ v) =
      ∫ q, (B (q.1.1 - q.1.2) q.2 * f q.1.1 * g q.1.2) •
          (ψ (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) - ψ q.1.1)
        ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
  (weak_bispecies_aux hd hm hB_trans hGain hLoss).2

/-- Single-species weak formulation (`weak_bispecies`) for real-valued observables. -/
theorem integral_multiBoltzmannCollisionOp_mul_eq {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hGain : Integrable (multiBoltzmannGainIntegrand m₁ m₂ B f g ψ)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hLoss : Integrable (multiBoltzmannLossIntegrand B f g ψ)
      ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    (∫ v, multiBoltzmannCollisionOp m₁ m₂ B f g v * ψ v) =
      ∫ q, B (q.1.1 - q.1.2) q.2 * f q.1.1 * g q.1.2 *
          (ψ (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) - ψ q.1.1)
        ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
  simpa only [smul_eq_mul] using
    integral_multiBoltzmannCollisionOp_smul_eq hd hm hB_trans hGain hLoss

section
variable (hB_swap : ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
  B (q.1.2 - q.1.1) (-q.2) = B (q.1.1 - q.1.2) q.2)
include hB_swap

private lemma ae_multiSigmaTransform_rev :
    ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
      B ((multiSigmaTransform m₂ m₁ q).1.1 - (multiSigmaTransform m₂ m₁ q).1.2)
        (multiSigmaTransform m₂ m₁ q).2 = B (q.1.1 - q.1.2) q.2 := by
  have hmp_swap := measurePreserving_multiSigmaSwapTransform d
  filter_upwards [hB_swap, hmp_swap.quasiMeasurePreserving.ae hB_trans,
    ((measurePreserving_multiSigmaTransform hd m₁ m₂ hm).comp
      hmp_swap).quasiMeasurePreserving.ae hB_swap] with q h0 h1 h2
  simp only [Function.comp_apply] at h2
  have hcomm : multiSigmaTransform m₂ m₁ q =
      multiSigmaSwapTransform (multiSigmaTransform m₁ m₂ (multiSigmaSwapTransform q)) := by
    rw [← multiSigmaTransform_comp_multiSigmaSwapTransform]; simp [multiSigmaSwapTransform_apply]
  rw [hcomm, multiSigmaSwapTransform_apply]; dsimp only [Prod.fst_swap, Prod.snd_swap]
  rw [h2, h1]; simpa [multiSigmaSwapTransform_apply] using h0

/-- Symmetric two-species weak formulation (`weak_bispecies_sum`) for Banach-space-valued
observables. -/
theorem integral_multiBoltzmannCollisionOp_add_smul_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ψ φ : EuclideanSpace ℝ (Fin d) → E}
    (hGain₁ : Integrable (multiBoltzmannGainSmulIntegrand m₁ m₂ B f g ψ)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hLoss₁ : Integrable (multiBoltzmannLossSmulIntegrand B f g ψ)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hGain₂ : Integrable (multiBoltzmannGainSmulIntegrand m₂ m₁ B g f φ)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hLoss₂ : Integrable (multiBoltzmannLossSmulIntegrand B g f φ)
      ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    (∫ v, (multiBoltzmannCollisionOp m₁ m₂ B f g v) • ψ v) +
        (∫ v, (multiBoltzmannCollisionOp m₂ m₁ B g f v) • φ v) =
      ∫ q, (B (q.1.1 - q.1.2) q.2 * f q.1.1 * g q.1.2) •
          (ψ (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) +
            φ (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2) - ψ q.1.1 - φ q.1.2)
        ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
  let μ : Measure ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d)) := (volume.prod volume).prod (sphereSurfaceMeasure d)
  have hm' : m₂ + m₁ ≠ 0 := by rwa [add_comm]
  obtain ⟨hR₁_int, hR₁_eq⟩ := weak_bispecies_aux hd hm hB_trans hGain₁ hLoss₁
  obtain ⟨hR₂_int, hR₂_eq⟩ :=
    weak_bispecies_aux hd hm' (ae_multiSigmaTransform_rev hd hm hB_trans hB_swap) hGain₂ hLoss₂
  let R₂ : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) → E :=
    fun q ↦ (B (q.1.1 - q.1.2) q.2 * g q.1.1 * f q.1.2) •
      (φ (multiSigmaPostVel m₂ m₁ q.1.1 q.1.2 q.2) - φ q.1.1)
  let R₂' : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) → E :=
    fun q ↦ (B (q.1.1 - q.1.2) q.2 * f q.1.1 * g q.1.2) •
      (φ (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2) - φ q.1.2)
  have hae₂ : (fun q ↦ R₂ (multiSigmaSwapTransform q)) =ᵐ[μ] R₂' := by
    filter_upwards [hB_swap] with q hq
    dsimp only [R₂, R₂']
    rw [multiSigmaSwapTransform_apply, Prod.fst_swap, Prod.snd_swap, hq, multiSigmaPostVel_swap,
      mul_assoc (B _ _) (g q.1.2) (f q.1.1), mul_comm (g q.1.2) (f q.1.1), ← mul_assoc]
  have hR₂'_int : Integrable R₂' μ := (((measurePreserving_multiSigmaSwapTransform
    d).integrable_comp hR₂_int.aestronglyMeasurable).mpr hR₂_int).congr hae₂
  rw [hR₁_eq, hR₂_eq, ← integral_multiSigmaSwapTransform_eq R₂, integral_congr_ae hae₂,
    ← integral_add hR₁_int hR₂'_int]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q ↦ by
    dsimp only [R₂']; rw [← smul_add]; congr 1; abel)

/-- Symmetric two-species weak formulation (`weak_bispecies_sum`) for real-valued observables. -/
theorem integral_multiBoltzmannCollisionOp_add_mul_eq {ψ φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hGain₁ : Integrable (multiBoltzmannGainIntegrand m₁ m₂ B f g ψ)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hLoss₁ : Integrable (multiBoltzmannLossIntegrand B f g ψ)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hGain₂ : Integrable (multiBoltzmannGainIntegrand m₂ m₁ B g f φ)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hLoss₂ : Integrable (multiBoltzmannLossIntegrand B g f φ)
      ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    (∫ v, multiBoltzmannCollisionOp m₁ m₂ B f g v * ψ v) +
        (∫ v, multiBoltzmannCollisionOp m₂ m₁ B g f v * φ v) =
      ∫ q, B (q.1.1 - q.1.2) q.2 * f q.1.1 * g q.1.2 *
          (ψ (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) +
            φ (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2) - ψ q.1.1 - φ q.1.2)
        ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
  simpa only [smul_eq_mul] using
    integral_multiBoltzmannCollisionOp_add_smul_eq hd hm hB_trans hB_swap
      hGain₁ hLoss₁ hGain₂ hLoss₂
end
end BispeciesWeak

section MonospeciesWeak
variable {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : m ≠ 0)
  {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  (hB_trans : ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
    B ((multiSigmaTransform m m q).1.1 - (multiSigmaTransform m m q).1.2)
      (multiSigmaTransform m m q).2 = B (q.1.1 - q.1.2) q.2)
  (hB_swap : ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
    B (q.1.2 - q.1.1) (-q.2) = B (q.1.1 - q.1.2) q.2)
include hd hm hB_trans hB_swap

/-- Single-species symmetric weak formulation (`weak_monospecies`) for Banach-space-valued
observables. -/
theorem integral_multiBoltzmannCollisionOp_same_smul_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ψ : EuclideanSpace ℝ (Fin d) → E}
    (hGain : Integrable (multiBoltzmannGainSmulIntegrand m m B f f ψ)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hLoss : Integrable (multiBoltzmannLossSmulIntegrand B f f ψ)
      ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    (∫ v, (multiBoltzmannCollisionOp m m B f f v) • ψ v) =
      (1 / 2 : ℝ) • ∫ q, (B (q.1.1 - q.1.2) q.2 * f q.1.1 * f q.1.2) •
          (ψ (multiSigmaPostVel m m q.1.1 q.1.2 q.2) +
            ψ (multiSigmaPostVelStar m m q.1.1 q.1.2 q.2) - ψ q.1.1 - ψ q.1.2)
        ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
  have hm2 : m + m ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero hm
  have hadd := integral_multiBoltzmannCollisionOp_add_smul_eq hd hm2 hB_trans hB_swap
    hGain hLoss hGain hLoss
  rw [← two_smul ℝ] at hadd; simpa [smul_smul] using congrArg ((1 / 2 : ℝ) • ·) hadd

/-- Single-species symmetric weak formulation (`weak_monospecies`) for real-valued observables. -/
theorem integral_multiBoltzmannCollisionOp_same_mul_eq {f ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hGain : Integrable (multiBoltzmannGainIntegrand m m B f f ψ)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hLoss : Integrable (multiBoltzmannLossIntegrand B f f ψ)
      ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    (∫ v, multiBoltzmannCollisionOp m m B f f v * ψ v) =
      (1 / 2 : ℝ) * ∫ q, B (q.1.1 - q.1.2) q.2 * f q.1.1 * f q.1.2 *
          (ψ (multiSigmaPostVel m m q.1.1 q.1.2 q.2) +
            ψ (multiSigmaPostVelStar m m q.1.1 q.1.2 q.2) - ψ q.1.1 - ψ q.1.2)
        ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
  simpa only [smul_eq_mul] using
    integral_multiBoltzmannCollisionOp_same_smul_eq hd hm hB_trans hB_swap hGain hLoss
end MonospeciesWeak
end WeakFormulations

/-! ### Section 4: Binary and Multi-Species Conservation Laws and Non-Vacuity Witnesses -/

section ConservationLaws

section BinaryConservation
variable {d : ℕ} (hd : 1 ≤ d) {m₁ m₂ : ℝ} (hm : m₁ + m₂ ≠ 0)
  {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  (hB_trans : ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
    B ((multiSigmaTransform m₁ m₂ q).1.1 - (multiSigmaTransform m₁ m₂ q).1.2)
      (multiSigmaTransform m₁ m₂ q).2 = B (q.1.1 - q.1.2) q.2)
  {f g : EuclideanSpace ℝ (Fin d) → ℝ}
include hd hm hB_trans

/-- Species mass conservation: $\int_{\mathbb{R}^d} Q_{12}(f, g)(v) \, dv = 0$. -/
theorem integral_multiBoltzmannCollisionOp_eq_zero
    (hGain : Integrable (multiBoltzmannGainIntegrand m₁ m₂ B f g (fun _ ↦ 1))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hLoss : Integrable (multiBoltzmannLossIntegrand B f g (fun _ ↦ 1))
      ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    (∫ v, multiBoltzmannCollisionOp m₁ m₂ B f g v) = 0 := by
  simpa using integral_multiBoltzmannCollisionOp_mul_eq hd hm hB_trans hGain hLoss

section
variable (hB_swap : ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
  B (q.1.2 - q.1.1) (-q.2) = B (q.1.1 - q.1.2) q.2)
include hB_swap

/-- Binary mass-weighted momentum conservation:
$m_1 \int v Q_{12}(f, g)(v) \, dv + m_2 \int v Q_{21}(g, f)(v) \, dv = 0$. -/
theorem integral_multiBoltzmannCollisionOp_momentum_eq_zero
    (hGain₁ : Integrable (multiBoltzmannGainSmulIntegrand m₁ m₂ B f g id)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hLoss₁ : Integrable (multiBoltzmannLossSmulIntegrand B f g id)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hGain₂ : Integrable (multiBoltzmannGainSmulIntegrand m₂ m₁ B g f id)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hLoss₂ : Integrable (multiBoltzmannLossSmulIntegrand B g f id)
      ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    m₁ • (∫ v, (multiBoltzmannCollisionOp m₁ m₂ B f g v) • v) +
        m₂ • (∫ v, (multiBoltzmannCollisionOp m₂ m₁ B g f v) • v) = 0 := by
  have hlhs (c : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) :
      c • (∫ v, (F v) • v) = ∫ v, (F v) • (c • v) := by
    rw [← integral_smul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ smul_comm _ _ _)
  rw [hlhs, hlhs, integral_multiBoltzmannCollisionOp_add_smul_eq hd hm hB_trans hB_swap
    ((hGain₁.smul m₁).congr (Filter.Eventually.of_forall fun _ ↦ by
      simp only [Pi.smul_apply, multiBoltzmannGainSmulIntegrand_apply, id_eq]
      exact smul_comm _ _ _))
    ((hLoss₁.smul m₁).congr (Filter.Eventually.of_forall fun _ ↦ by
      simp only [Pi.smul_apply, multiBoltzmannLossSmulIntegrand_apply, id_eq]
      exact smul_comm _ _ _))
    ((hGain₂.smul m₂).congr (Filter.Eventually.of_forall fun _ ↦ by
      simp only [Pi.smul_apply, multiBoltzmannGainSmulIntegrand_apply, id_eq]
      exact smul_comm _ _ _))
    ((hLoss₂.smul m₂).congr (Filter.Eventually.of_forall fun _ ↦ by
      simp only [Pi.smul_apply, multiBoltzmannLossSmulIntegrand_apply, id_eq]
      exact smul_comm _ _ _))]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun q ↦ ?_)
  have hz : m₁ • multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2 +
      m₂ • multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2 - m₁ • q.1.1 - m₂ • q.1.2 = 0 := by
    rw [sub_sub, sub_eq_zero]; exact multiSigmaPostVel_weighted_add m₁ m₂ hm _ _ _
  simp only [Pi.zero_apply, hz, smul_zero]

/-- Binary mass-weighted kinetic energy conservation:
$m_1 \int \lVert v \rVert^2 Q_{12}(f, g)(v) \, dv +
m_2 \int \lVert v \rVert^2 Q_{21}(g, f)(v) \, dv = 0$. -/
theorem integral_multiBoltzmannCollisionOp_energy_eq_zero
    (hGain₁ : Integrable (multiBoltzmannGainIntegrand m₁ m₂ B f g (fun v ↦ ‖v‖ ^ 2))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hLoss₁ : Integrable (multiBoltzmannLossIntegrand B f g (fun v ↦ ‖v‖ ^ 2))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hGain₂ : Integrable (multiBoltzmannGainIntegrand m₂ m₁ B g f (fun v ↦ ‖v‖ ^ 2))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hLoss₂ : Integrable (multiBoltzmannLossIntegrand B g f (fun v ↦ ‖v‖ ^ 2))
      ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    m₁ * (∫ v, multiBoltzmannCollisionOp m₁ m₂ B f g v * ‖v‖ ^ 2) +
        m₂ * (∫ v, multiBoltzmannCollisionOp m₂ m₁ B g f v * ‖v‖ ^ 2) = 0 := by
  have hlhs (c : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) :
      c * (∫ v, F v * ‖v‖ ^ 2) = ∫ v, F v * (c * ‖v‖ ^ 2) := by
    rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  rw [hlhs, hlhs, integral_multiBoltzmannCollisionOp_add_mul_eq hd hm hB_trans hB_swap
    ((hGain₁.const_mul m₁).congr (Filter.Eventually.of_forall fun _ ↦ by simp; ring))
    ((hLoss₁.const_mul m₁).congr (Filter.Eventually.of_forall fun _ ↦ by simp; ring))
    ((hGain₂.const_mul m₂).congr (Filter.Eventually.of_forall fun _ ↦ by simp; ring))
    ((hLoss₂.const_mul m₂).congr (Filter.Eventually.of_forall fun _ ↦ by simp; ring))]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
    (ae_norm_eq_one_sphereSurfaceMeasure (d := d))] with q hσ
  have hE := multiSigmaPostVel_weighted_norm_sq m₁ m₂ hm q.1.1 q.1.2 hσ
  simp only [Pi.zero_apply, mul_eq_zero]; right; linarith
end
end BinaryConservation

private lemma sum_sum_eq_zero_of_skew {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (F : ι → ι → E) (hskew : ∀ p q, F p q + F q p = 0) :
    (∑ p : ι, ∑ q : ι, F p q) = 0 := by
  have hdouble : (2 : ℝ) • (∑ p : ι, ∑ q : ι, F p q) = 0 := by
    rw [two_smul]
    calc (∑ p : ι, ∑ q : ι, F p q) + (∑ p : ι, ∑ q : ι, F p q)
        = (∑ p : ι, ∑ q : ι, F p q) + (∑ p : ι, ∑ q : ι, F q p) := by rw [Finset.sum_comm]
      _ = ∑ p : ι, ∑ q : ι, (F p q + F q p) := by simp_rw [← Finset.sum_add_distrib]
      _ = 0 := by simp [hskew]
  exact (smul_eq_zero.mp hdouble).resolve_left two_ne_zero

section MultiSpeciesConservation
variable {ι : Type*} [Fintype ι] {d : ℕ} (hd : 1 ≤ d) (m : ι → ℝ)
  (hm : ∀ p q, m p + m q ≠ 0)
  (B : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
include hd m hm B

/-- $M$-species conservation of individual species mass. -/
theorem sum_integral_multiBoltzmannCollisionOp_eq_zero
    (hB_trans : ∀ p q, ∀ᵐ r ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
      B p q ((multiSigmaTransform (m p) (m q) r).1.1 - (multiSigmaTransform (m p) (m q) r).1.2)
        (multiSigmaTransform (m p) (m q) r).2 = B p q (r.1.1 - r.1.2) r.2)
    (f : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGain : ∀ p q, Integrable (multiBoltzmannGainIntegrand (m p) (m q) (B p q) (f p) (f q)
      (fun _ ↦ 1)) ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hLoss : ∀ p q, Integrable (multiBoltzmannLossIntegrand (B p q) (f p) (f q) (fun _ ↦ 1))
      ((volume.prod volume).prod (sphereSurfaceMeasure d))) (p : ι) :
    (∑ q : ι, ∫ v, multiBoltzmannCollisionOp (m p) (m q) (B p q) (f p) (f q) v) = 0 :=
  Finset.sum_eq_zero fun q _ ↦ integral_multiBoltzmannCollisionOp_eq_zero hd (hm p q)
    (hB_trans p q) (hGain p q) (hLoss p q)

section
variable (hB_symm : ∀ p q z σ, B p q z σ = B q p z σ)
  (hB_trans : ∀ p q, ∀ᵐ r ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
    B p q ((multiSigmaTransform (m p) (m q) r).1.1 - (multiSigmaTransform (m p) (m q) r).1.2)
      (multiSigmaTransform (m p) (m q) r).2 = B p q (r.1.1 - r.1.2) r.2)
  (hB_swap : ∀ p q, ∀ᵐ r ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
    B p q (r.1.2 - r.1.1) (-r.2) = B p q (r.1.1 - r.1.2) r.2)
  (f : ι → EuclideanSpace ℝ (Fin d) → ℝ)
include hB_symm hB_trans hB_swap f

/-- $M$-species total mass-weighted momentum conservation. -/
theorem sum_integral_multiBoltzmannCollisionOp_momentum_eq_zero
    (hGain : ∀ p q, Integrable (multiBoltzmannGainSmulIntegrand (m p) (m q) (B p q)
      (f p) (f q) id) ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hLoss : ∀ p q, Integrable (multiBoltzmannLossSmulIntegrand (B p q) (f p) (f q) id)
      ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    (∑ p : ι, ∑ q : ι,
      m p • (∫ v, (multiBoltzmannCollisionOp (m p) (m q) (B p q) (f p) (f q) v) • v)) = 0 := by
  refine sum_sum_eq_zero_of_skew _ fun p q ↦ ?_
  have hBeq : B q p = B p q := funext₂ (hB_symm q p)
  have hGain_qp := hGain q p; have hLoss_qp := hLoss q p; rw [hBeq] at hGain_qp hLoss_qp ⊢
  exact integral_multiBoltzmannCollisionOp_momentum_eq_zero hd (hm p q)
    (hB_trans p q) (hB_swap p q) (hGain p q) (hLoss p q) hGain_qp hLoss_qp

/-- $M$-species total mass-weighted kinetic energy conservation. -/
theorem sum_integral_multiBoltzmannCollisionOp_energy_eq_zero
    (hGain : ∀ p q, Integrable (multiBoltzmannGainIntegrand (m p) (m q) (B p q)
      (f p) (f q) (fun v ↦ ‖v‖ ^ 2)) ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hLoss : ∀ p q, Integrable (multiBoltzmannLossIntegrand (B p q) (f p) (f q)
      (fun v ↦ ‖v‖ ^ 2)) ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    (∑ p : ι, ∑ q : ι, m p *
      (∫ v, multiBoltzmannCollisionOp (m p) (m q) (B p q) (f p) (f q) v * ‖v‖ ^ 2)) = 0 := by
  refine sum_sum_eq_zero_of_skew _ fun p q ↦ ?_
  have hBeq : B q p = B p q := funext₂ (hB_symm q p)
  have hGain_qp := hGain q p; have hLoss_qp := hLoss q p; rw [hBeq] at hGain_qp hLoss_qp ⊢
  exact integral_multiBoltzmannCollisionOp_energy_eq_zero hd (hm p q)
    (hB_trans p q) (hB_swap p q) (hGain p q) (hLoss p q) hGain_qp hLoss_qp
end
end MultiSpeciesConservation

/-- Non-vacuity witness: in dimension $3$, `vhsCollisionKernel 1 1` is a nontrivial
`IsBoltzmannCollisionKernel`. -/
theorem exists_isBoltzmannCollisionKernel_vhs :
    ∃ B : {B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ //
        boltzmannAngularIntegral B (EuclideanSpace.single 0 1) ≠ 0},
      IsBoltzmannCollisionKernel B.1 := by
  refine ⟨⟨vhsCollisionKernel 1 1, ?_⟩,
    isBoltzmannCollisionKernel_vhsCollisionKernel_one zero_le_one 3⟩
  rw [boltzmannAngularIntegral_vhsCollisionKernel, sphereSurfaceMeasure_real_univ_three]
  have hnorm : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  rw [hnorm, Real.rpow_one, one_mul, mul_one]; positivity

/-- Non-tautology witness: the quadratic VHS kernel `vhsCollisionKernel 1 2` in dimension $3$
fails the subquadratic decay condition of `IsBoltzmannCollisionKernel`. -/
theorem exists_not_isBoltzmannCollisionKernel_vhs :
    ¬ IsBoltzmannCollisionKernel (vhsCollisionKernel (d := 3) 1 2) := by
  intro hB
  set c := 4 * Real.pi * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hc_pos : 0 < c := mul_pos (mul_pos (by norm_num) Real.pi_pos) (by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos ((Metric.measure_ball_pos volume 0 zero_lt_one).trans_le
      (measure_mono Metric.ball_subset_closedBall)).ne' measure_closedBall_lt_top.ne)
  have hge : ∀ᶠ z : EuclideanSpace ℝ (Fin 3) in Bornology.cobounded (EuclideanSpace ℝ (Fin 3)),
      c / 4 ≤ (1 + ‖z‖ ^ 2)⁻¹ * ∫ w in Metric.closedBall z 1,
        boltzmannAngularIntegral (vhsCollisionKernel (d := 3) 1 2) w := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (3 : ℝ)] with z hz
    have hint : ∫ _w in Metric.closedBall z 1, (4 * Real.pi * (‖z‖ - 1) ^ 2) ≤
        ∫ w in Metric.closedBall z 1,
          boltzmannAngularIntegral (vhsCollisionKernel (d := 3) 1 2) w := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ by positivity)
        (hB.locallyIntegrable_angularIntegral.integrableOn_isCompact
          (isCompact_closedBall z 1)) ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with w hw
      rw [boltzmannAngularIntegral_vhsCollisionKernel, sphereSurfaceMeasure_real_univ_three,
        one_mul, Real.rpow_two]
      have hzw : ‖z - w‖ ≤ 1 := by
        simpa [dist_eq_norm, norm_sub_rev] using Metric.mem_closedBall.mp hw
      have htr := norm_add_le w (z - w); rw [add_sub_cancel] at htr
      exact mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg w]) (by positivity)
    rw [setIntegral_const, smul_eq_mul, volume_real_closedBall] at hint
    have hq : c / 4 ≤ (1 + ‖z‖ ^ 2)⁻¹ * (c * (‖z‖ - 1) ^ 2) := by
      rw [← mul_div_assoc', le_inv_mul_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : 1 + ‖z‖ ^ 2 ≤ 4 * (‖z‖ - 1) ^ 2)
        hc_pos.le]
    exact hq.trans (mul_le_mul_of_nonneg_left (hint.trans_eq' (by dsimp only [c]; ring))
      (by positivity))
  have hlt := (hB.tendsto_angularIntegral_cobounded 1 zero_lt_one).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < c / 4))
  have : Filter.NeBot (Bornology.cobounded (EuclideanSpace ℝ (Fin 3))) :=
    NormedSpace.cobounded_neBot ℝ (EuclideanSpace ℝ (Fin 3))
  obtain ⟨_, hz1, hz2⟩ := (hlt.and hge).exists
  linarith

end ConservationLaws
end PaperLib.Analysis.PDE.MultiSpeciesBoltzmann
