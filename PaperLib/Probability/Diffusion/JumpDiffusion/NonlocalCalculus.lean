module

public import PaperLib.Probability.Diffusion.JumpDiffusion.Basic
public import PaperLib.Probability.Diffusion.JumpDiffusion.StableMeasure

/-!
# Nonlocal Stable Jump-Operator Estimates and Fractional Lyapunov Bounds

Quantitative nonlocal calculus for Euclidean jump-diffusion operators driven by the isotropic
$\alpha$-stable Lévy measure `isotropicStableLevyMeasure d α c`:

1. **Nonlocal $\alpha$-stable contraction constant**
(`PaperLib.ProbabilityTheory.stableNonlocalConst`):
   explicit constant
   $C_{\alpha, d, c} = c\,|\mathbb{S}^{d-1}|\,\bigl(\frac{2^{\alpha - 2}}{2 - \alpha} +
   \frac{2^\alpha}{\alpha - 1}\bigr)$, dimension-zero and zero-intensity vanishing, nonnegativity,
   and strict positivity for $d \ge 1$, $1 < \alpha < 2$, and $c > 0$.
2. **Adaptive scale-splitting jump bound for `smoothedNorm`** (`smoothedNorm_jumpDiff`):
   global quadratic Taylor bound for $V_\eta(z) = \sqrt{\|z\|^2 + \eta^2}$ ($\eta \neq 0$),
   $\nu_{\alpha, c}$-integrability of the compensated jump increment for $1 < \alpha < 2$,
   adaptive scale-splitting estimate at radius $\|z\| / 2$ yielding
   $\le C_{\alpha, d, c}\,\|z\|^{1 - \alpha}$ for contractions $\|K\| \le 1$, $\alpha$-homogeneous
   operator-norm scaling $\le C_{\alpha, d, c}\,\|G\|^\alpha\,\|z\|^{1 - \alpha}$, and the global
   Lipschitz-difference corollary $\le C_{\alpha, d, c}\,L_\delta^\alpha\,\|z\|$ valid for all
   $z \in \mathbb{R}^d$ (including $z = 0$).
3. **Fractional Japanese-bracket Lyapunov generator inequality and fast-scale covariance**:
   $\nu_{\alpha, c}$-integrability of the compensated jump increment of $U_m(y) =
   (\|y\|^2 + 1)^{m/2}$ for $1 \le m < \alpha < 2$ under bounded dispersion, global dissipative
   Lyapunov bound $\mathcal{L}_{f, \delta, \nu_{\alpha, c}} U_m(y) \le C - \frac{m \lambda}{4}
   U_m(y)$ for arbitrary $\lambda > 0$, exact $\varepsilon^{-1}$-homogeneity of the fast-scale
   generator $\mathcal{L}_{\varepsilon^{-1} f, \varepsilon^{-1/\alpha} \delta, \nu_{\alpha, c}}$,
   and the fast-scale fractional Lyapunov inequality.

## Main declarations

- `PaperLib.ProbabilityTheory.stableNonlocalConst`,
  `PaperLib.ProbabilityTheory.stableNonlocalConst_nonneg`,
  `PaperLib.ProbabilityTheory.stableNonlocalConst_pos`.
- `PaperLib.ProbabilityTheory.abs_smoothedNorm_taylor_le`,
  `PaperLib.ProbabilityTheory.integrable_smoothedNorm_jumpDiff`,
  `PaperLib.ProbabilityTheory.integrableOn_smoothedNorm_jumpDiff`,
  `PaperLib.ProbabilityTheory.integrableOn_smoothedNorm_jumpDiff_op`,
  `PaperLib.ProbabilityTheory.integral_smoothedNorm_jumpDiff_le`,
  `PaperLib.ProbabilityTheory.integral_smoothedNorm_jumpDiff_op_le`,
  `PaperLib.ProbabilityTheory.integral_smoothedNorm_jumpDiff_lipschitz_le`.
- `PaperLib.ProbabilityTheory.integrableOn_japaneseBracketPow_jumpDiff`,
  `PaperLib.ProbabilityTheory.jumpDiffusionGenerator_japaneseBracketPow_le`,
  `PaperLib.ProbabilityTheory.jumpDiffusionGenerator_rescaled_isotropic_eq`,
  `PaperLib.ProbabilityTheory.jumpDiffusionGenerator_rescaled_japaneseBracketPow_eq`,
  `PaperLib.ProbabilityTheory.jumpDiffusionGenerator_rescaled_japaneseBracketPow_le`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Nonlocal $\alpha$-stable jump contraction constant -/

section StableNonlocalConst

/-- Nonlocal $\alpha$-stable jump contraction constant
$C_{\alpha, d, c} = c\,|\mathbb{S}^{d-1}|\,\bigl(\frac{2^{\alpha - 2}}{2 - \alpha} +
\frac{2^\alpha}{\alpha - 1}\bigr)$ governing the adaptive scale-splitting estimate for
`smoothedNorm` under `isotropicStableLevyMeasure d α c`. -/
def stableNonlocalConst (d : ℕ) (α c : ℝ) : ℝ :=
  c * sphereSurfaceArea d * ((2 : ℝ) ^ (α - 2) / (2 - α) + (2 : ℝ) ^ α / (α - 1))

theorem stableNonlocalConst_def (d : ℕ) (α c : ℝ) :
    stableNonlocalConst d α c =
      c * sphereSurfaceArea d * ((2 : ℝ) ^ (α - 2) / (2 - α) + (2 : ℝ) ^ α / (α - 1)) := by rfl

@[simp, grind =]
theorem stableNonlocalConst_dim_zero (α c : ℝ) :
    stableNonlocalConst 0 α c = 0 := by
  simp [stableNonlocalConst_def]

@[simp, grind =]
theorem stableNonlocalConst_zero_const (d : ℕ) (α : ℝ) :
    stableNonlocalConst d α 0 = 0 := by
  simp [stableNonlocalConst_def]

/-- Nonnegativity of `stableNonlocalConst d α c` for $1 < \alpha < 2$ and $c \ge 0$. -/
theorem stableNonlocalConst_nonneg {d : ℕ} {α c : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc : 0 ≤ c) :
    0 ≤ stableNonlocalConst d α c := by
  rw [stableNonlocalConst_def]
  have _hsub1 : 0 < α - 1 := sub_pos.mpr hα1
  have _hsub2 : 0 < 2 - α := sub_pos.mpr hα2
  have hsurf : 0 ≤ sphereSurfaceArea d := sphereSurfaceArea_nonneg d
  positivity

/-- Strict positivity of `stableNonlocalConst d α c` for $d \ge 1$, $1 < \alpha < 2$, and
$c > 0$. -/
theorem stableNonlocalConst_pos {d : ℕ} (hd : 1 ≤ d) {α c : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc : 0 < c) :
    0 < stableNonlocalConst d α c := by
  rw [stableNonlocalConst_def]
  have _hsub1 : 0 < α - 1 := sub_pos.mpr hα1
  have _hsub2 : 0 < 2 - α := sub_pos.mpr hα2
  have hsurf : 0 < sphereSurfaceArea d := sphereSurfaceArea_pos hd
  positivity

end StableNonlocalConst

/-! ### 2. Symmetric integration helpers for `isotropicStableLevyMeasure` -/

section SymmetricIntegralHelpers

private lemma integrable_neg_of_map_neg {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hsymm : μ.map Neg.neg = μ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Integrable g μ) :
    Integrable (fun h ↦ g (-h)) μ := by
  let e : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) := Homeomorph.neg _
  have hmap : μ.map e = μ := hsymm
  have h1 : Integrable g (μ.map e) := by rw [hmap]; exact hg
  exact e.measurableEmbedding.integrable_map_iff.mp h1

private lemma integral_eq_half_add_neg_of_map_neg {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hsymm : μ.map Neg.neg = μ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Integrable g μ) :
    ∫ h, g h ∂μ = ∫ h, (1 / 2 : ℝ) * (g h + g (-h)) ∂μ := by
  let e : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) := Homeomorph.neg _
  have hg_neg : Integrable (fun h ↦ g (-h)) μ := integrable_neg_of_map_neg hsymm hg
  have hmap : μ.map e = μ := hsymm
  have hint_neg : ∫ h, g (-h) ∂μ = ∫ h, g h ∂μ := by
    have hchg := (e.measurableEmbedding.integral_map (μ := μ) g).symm
    rw [hmap] at hchg
    exact hchg
  rw [integral_const_mul, integral_add hg hg_neg, hint_neg]
  ring

private lemma indicator_closedBall_zero_neg {d : ℕ} (R : ℝ)
    {L : EuclideanSpace ℝ (Fin d) → ℝ} (hodd : ∀ x, L (-x) = -L x)
    (w : EuclideanSpace ℝ (Fin d)) :
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator L (-w) =
      -(Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator L w := by
  by_cases hw : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
  · have hnw : -w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hw
    rw [indicator_of_mem hnw, indicator_of_mem hw, hodd]
  · have hnw : -w ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hw
    rw [indicator_of_notMem hnw, indicator_of_notMem hw, neg_zero]

private lemma map_neg_restrict_closedBall_isotropicStableLevyMeasure (d : ℕ) (α c r : ℝ) :
    ((isotropicStableLevyMeasure d α c).restrict (Metric.closedBall 0 r)).map Neg.neg =
      (isotropicStableLevyMeasure d α c).restrict (Metric.closedBall 0 r) := by
  ext B hB
  rw [Measure.map_apply measurable_neg hB, Measure.restrict_apply (measurable_neg hB),
    Measure.restrict_apply hB]
  have hpre : Neg.neg ⁻¹' B ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r =
      Neg.neg ⁻¹' (B ∩ Metric.closedBall 0 r) := by
    ext x
    simp [Metric.mem_closedBall, dist_zero_right]
  rw [hpre, ← Measure.map_apply measurable_neg (hB.inter isClosed_closedBall.measurableSet),
    map_neg_isotropicStableLevyMeasure]

private lemma integrable_indicator_closedBall_sub_isotropicStableLevyMeasure {d : ℕ} {α : ℝ}
    (hα : 0 < α) (c : ℝ) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    Integrable
      (fun w : EuclideanSpace ℝ (Fin d) ↦
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₁).indicator L w -
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₂).indicator L w)
      (isotropicStableLevyMeasure d α c) := by
  set r₀ : ℝ := min R₁ R₂
  set r₁ : ℝ := max R₁ R₂
  have hr₀ : 0 < r₀ := lt_min hR₁ hR₂
  have hr₁_nonneg : 0 ≤ r₁ := hr₀.le.trans min_le_max
  have hmeas : Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₁).indicator L w -
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₂).indicator L w) :=
    (L.continuous.measurable.indicator isClosed_closedBall.measurableSet).sub
      (L.continuous.measurable.indicator isClosed_closedBall.measurableSet)
  have hdom_int : Integrable
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r₀)ᶜ.indicator
        (fun _ ↦ 2 * ‖L‖ * r₁))
      (isotropicStableLevyMeasure d α c) := by
    rw [integrable_indicator_iff isClosed_closedBall.measurableSet.compl]
    exact integrableOn_const (isotropicStableLevyMeasure_compl_closedBall_lt_top d c hα hr₀).ne
  refine hdom_int.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
  by_cases hw0 : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r₀
  · have hwnorm : ‖w‖ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw0
    have hw1 : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₁ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hwnorm.trans (min_le_left R₁ R₂)
    have hw2 : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₂ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hwnorm.trans (min_le_right R₁ R₂)
    have hnot : w ∉ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r₀)ᶜ :=
      notMem_compl_iff.mpr hw0
    rw [indicator_of_mem hw1, indicator_of_mem hw2, indicator_of_notMem hnot, sub_self, norm_zero]
  · have hmem_compl : w ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r₀)ᶜ := hw0
    rw [indicator_of_mem hmem_compl]
    by_cases hwmax : ‖w‖ ≤ r₁
    · have hb1 : ‖(Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₁).indicator L w‖ ≤
          ‖L‖ * r₁ := by
        by_cases h1 : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₁
        · rw [indicator_of_mem h1]
          exact (L.le_opNorm w).trans (mul_le_mul_of_nonneg_left hwmax (norm_nonneg L))
        · rw [indicator_of_notMem h1, norm_zero]
          exact mul_nonneg (norm_nonneg L) hr₁_nonneg
      have hb2 : ‖(Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₂).indicator L w‖ ≤
          ‖L‖ * r₁ := by
        by_cases h2 : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₂
        · rw [indicator_of_mem h2]
          exact (L.le_opNorm w).trans (mul_le_mul_of_nonneg_left hwmax (norm_nonneg L))
        · rw [indicator_of_notMem h2, norm_zero]
          exact mul_nonneg (norm_nonneg L) hr₁_nonneg
      calc ‖(Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₁).indicator L w -
              (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₂).indicator L w‖
          ≤ ‖(Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₁).indicator L w‖ +
              ‖(Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₂).indicator L w‖ :=
            norm_sub_le _ _
        _ ≤ 2 * ‖L‖ * r₁ := by linarith
    · push Not at hwmax
      have hnot1 : w ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₁ := by
        simp [Metric.mem_closedBall, dist_zero_right, not_le, (le_max_left R₁ R₂).trans_lt hwmax]
      have hnot2 : w ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₂ := by
        simp [Metric.mem_closedBall, dist_zero_right, not_le, (le_max_right R₁ R₂).trans_lt hwmax]
      rw [indicator_of_notMem hnot1, indicator_of_notMem hnot2, sub_self, norm_zero]
      positivity

private lemma integral_indicator_closedBall_sub_isotropicStableLevyMeasure_eq_zero {d : ℕ}
    {α : ℝ} (hα : 0 < α) (c : ℝ) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    ∫ w : EuclideanSpace ℝ (Fin d),
        ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₁).indicator L w -
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₂).indicator L w)
          ∂isotropicStableLevyMeasure d α c = 0 := by
  have hint := integrable_indicator_closedBall_sub_isotropicStableLevyMeasure hα c hR₁ hR₂ L
  rw [integral_eq_half_add_neg_of_map_neg (map_neg_isotropicStableLevyMeasure d α c) hint]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun w ↦ ?_)
  simp only [Pi.zero_apply]
  rw [indicator_closedBall_zero_neg R₁ L.map_neg w, indicator_closedBall_zero_neg R₂ L.map_neg w]
  ring

end SymmetricIntegralHelpers

/-! ### 3. Pointwise nonlocal jump-operator estimate for `smoothedNorm` -/

section SmoothedNormNonlocal

variable {d : ℕ}

/-- Global quadratic Taylor remainder bound for `smoothedNorm η` ($\eta \neq 0$):
$|V_\eta(z + u) - V_\eta(z) - D V_\eta(z)(u)| \le |\eta|^{-1}\,\|u\|^2$ for all
$z, u \in \mathbb{R}^d$. -/
theorem abs_smoothedNorm_taylor_le {η : ℝ} (hη : η ≠ 0)
    (z u : EuclideanSpace ℝ (Fin d)) :
    |smoothedNorm η (z + u) - smoothedNorm η z - fderiv ℝ (smoothedNorm η) z u| ≤
      |η|⁻¹ * ‖u‖ ^ 2 := by
  have hη_pos : 0 < |η| := abs_pos.mpr hη
  have hM : 0 ≤ |η|⁻¹ := inv_nonneg.mpr hη_pos.le
  have hcd : ContDiff ℝ (1 + 1) (smoothedNorm (d := d) η) := contDiff_smoothedNorm hη
  have hdiff2 : Differentiable ℝ (fderiv ℝ (smoothedNorm (d := d) η)) :=
    (contDiff_succ_iff_fderiv.mp hcd).2.2.differentiable one_ne_zero
  have hhess : ∀ y : EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ (fderiv ℝ (smoothedNorm η)) y‖ ≤ |η|⁻¹ := fun y ↦
    (norm_fderiv_fderiv_smoothedNorm_le hη y).trans
      (inv_anti₀ hη_pos (abs_le_smoothedNorm η y))
  have hseg_diff : ∀ x ∈ segment ℝ z (z + u),
      ‖fderiv ℝ (smoothedNorm η) x - fderiv ℝ (smoothedNorm η) z‖ ≤ |η|⁻¹ * ‖u‖ := by
    rintro x hx
    have hxz : ‖x - z‖ ≤ ‖u‖ := by
      rcases hx with ⟨a, b, _, hb, hab, rfl⟩
      have heq : a • z + b • (z + u) - z = b • u := by
        rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul, add_sub_cancel_left]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
      have _hb1 : b ≤ 1 := by linarith
      nlinarith [norm_nonneg u]
    have hmvt1 := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ hdiff2 y) (fun y _ ↦ hhess y) (mem_univ z) (mem_univ x)
    exact hmvt1.trans (mul_le_mul_of_nonneg_left hxz hM)
  have hmvt2 := (convex_segment z (z + u)).norm_image_sub_le_of_norm_fderiv_le'
    (fun x _ ↦ (hasFDerivAt_smoothedNorm hη x).differentiableAt)
    hseg_diff (left_mem_segment ℝ z (z + u)) (right_mem_segment ℝ z (z + u))
  simpa only [Real.norm_eq_abs, add_sub_cancel_left, mul_assoc, ← sq] using hmvt2

/-- Integrability of the compensated jump increment of `smoothedNorm η` with radius-$R$ cutoff
($R > 0$) against `isotropicStableLevyMeasure d α c` for $1 < \alpha < 2$ and $\eta \neq 0$. -/
theorem integrable_smoothedNorm_jumpDiff {α c η R : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hη : η ≠ 0) (hR : 0 < R)
    (z : EuclideanSpace ℝ (Fin d))
    (K : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    Integrable
      (fun h : EuclideanSpace ℝ (Fin d) ↦
        smoothedNorm η (z + K h) - smoothedNorm η z -
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
            (fun h' ↦ ⟪smoothedNormGrad η z, K h'⟫_ℝ) h)
      (isotropicStableLevyMeasure d α c) := by
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun h ↦
    smoothedNorm η (z + K h) - smoothedNorm η z -
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
        (fun h' ↦ ⟪smoothedNormGrad η z, K h'⟫_ℝ) h
  have hmeas : Measurable ψ := by
    have hcont1 : Continuous (fun h : EuclideanSpace ℝ (Fin d) ↦ smoothedNorm η (z + K h)) :=
      (contDiff_smoothedNorm hη).continuous.comp (continuous_const.add K.continuous)
    have hcont2 : Continuous (fun h' : EuclideanSpace ℝ (Fin d) ↦
        ⟪smoothedNormGrad η z, K h'⟫_ℝ) :=
      continuous_const.inner K.continuous
    exact (hcont1.measurable.sub measurable_const).sub
      (hcont2.measurable.indicator isClosed_closedBall.measurableSet)
  rw [← integrableOn_univ,
    ← union_compl_self (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)]
  refine IntegrableOn.union ?_ ?_
  · refine ((integrableOn_norm_rpow_closedBall_isotropicStableLevyMeasure d c hα2 R).const_mul
        (|η|⁻¹ * ‖K‖ ^ 2)).mono' hmeas.aestronglyMeasurable
      (ae_restrict_of_forall_mem isClosed_closedBall.measurableSet fun h hh ↦ ?_)
    rw [indicator_of_mem hh, ← fderiv_smoothedNorm_apply hη z (K h), Real.norm_eq_abs,
      Real.rpow_two]
    have hKh : ‖K h‖ ^ 2 ≤ ‖K‖ ^ 2 * ‖h‖ ^ 2 := by
      calc ‖K h‖ ^ 2 ≤ (‖K‖ * ‖h‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (K.le_opNorm h) 2
        _ = ‖K‖ ^ 2 * ‖h‖ ^ 2 := mul_pow _ _ 2
    calc |smoothedNorm η (z + K h) - smoothedNorm η z - fderiv ℝ (smoothedNorm η) z (K h)|
        ≤ |η|⁻¹ * ‖K h‖ ^ 2 := abs_smoothedNorm_taylor_le hη z (K h)
      _ ≤ |η|⁻¹ * (‖K‖ ^ 2 * ‖h‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hKh (inv_nonneg.mpr (abs_nonneg η))
      _ = (|η|⁻¹ * ‖K‖ ^ 2) * ‖h‖ ^ 2 := by ring
  · refine ((integrableOn_norm_rpow_compl_closedBall_isotropicStableLevyMeasure d c hα1
        hR).const_mul ‖K‖).mono' hmeas.aestronglyMeasurable
      (ae_restrict_of_forall_mem isClosed_closedBall.measurableSet.compl fun h hh ↦ ?_)
    have hnot : h ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := hh
    rw [indicator_of_notMem hnot, sub_zero, Real.norm_eq_abs, Real.rpow_one]
    calc |smoothedNorm η (z + K h) - smoothedNorm η z|
        ≤ ‖(z + K h) - z‖ := abs_smoothedNorm_sub_le η (z + K h) z
      _ = ‖K h‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖K‖ * ‖h‖ := K.le_opNorm h

/-- Integrability on $\mathbb{R}^d \setminus \{0\}$ of the compensated jump increment of
`smoothedNorm η` with radius-$R$ cutoff ($R > 0$) against `isotropicStableLevyMeasure d α c`. -/
theorem integrableOn_smoothedNorm_jumpDiff {α c η R : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hη : η ≠ 0) (hR : 0 < R)
    (z : EuclideanSpace ℝ (Fin d))
    (K : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    IntegrableOn
      (fun h : EuclideanSpace ℝ (Fin d) ↦
        smoothedNorm η (z + K h) - smoothedNorm η z -
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
            (fun h' ↦ ⟪smoothedNormGrad η z, K h'⟫_ℝ) h)
      ({0}ᶜ) (isotropicStableLevyMeasure d α c) :=
  (integrable_smoothedNorm_jumpDiff hα1 hα2 hη hR z K).integrableOn

/-- Fréchet-derivative formulation of `integrable_smoothedNorm_jumpDiff` for $\eta \neq 0$ and
$R > 0$. -/
theorem integrable_smoothedNorm_jumpDiff_fderiv {α c η R : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hη : η ≠ 0) (hR : 0 < R)
    (z : EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    Integrable
      (fun h : EuclideanSpace ℝ (Fin d) ↦
        smoothedNorm η (z + G h) - smoothedNorm η z -
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
            (fun h' ↦ fderiv ℝ (smoothedNorm η) z (G h')) h)
      (isotropicStableLevyMeasure d α c) := by
  simp_rw [fderiv_smoothedNorm_apply hη z]
  exact integrable_smoothedNorm_jumpDiff hα1 hα2 hη hR z G

/-- Fréchet-derivative formulation of `integrableOn_smoothedNorm_jumpDiff` on
$\mathbb{R}^d \setminus \{0\}$ for arbitrary $G$ and $R > 0$. -/
theorem integrableOn_smoothedNorm_jumpDiff_fderiv {α c η R : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hη : η ≠ 0) (hR : 0 < R)
    (z : EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    IntegrableOn
      (fun h : EuclideanSpace ℝ (Fin d) ↦
        smoothedNorm η (z + G h) - smoothedNorm η z -
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
            (fun h' ↦ fderiv ℝ (smoothedNorm η) z (G h')) h)
      ({0}ᶜ) (isotropicStableLevyMeasure d α c) :=
  (integrable_smoothedNorm_jumpDiff_fderiv hα1 hα2 hη hR z G).integrableOn

/-- Unit-ball Fréchet-derivative integrability on $\mathbb{R}^d \setminus \{0\}$ of the
compensated `smoothedNorm η` jump increment for every $z \in \mathbb{R}^d$ (including $z = 0$)
and every continuous linear operator $G$. -/
theorem integrableOn_smoothedNorm_jumpDiff_op {α c η : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hη : η ≠ 0)
    (z : EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    IntegrableOn
      (fun h : EuclideanSpace ℝ (Fin d) ↦
        smoothedNorm η (z + G h) - smoothedNorm η z -
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
            (fun h' ↦ fderiv ℝ (smoothedNorm η) z (G h')) h)
      ({0}ᶜ) (isotropicStableLevyMeasure d α c) :=
  integrableOn_smoothedNorm_jumpDiff_fderiv hα1 hα2 hη zero_lt_one z G

/-- **Adaptive scale-splitting nonlocal bound for `smoothedNorm` (whole-space integral)**: for
$1 < \alpha < 2$, $c \ge 0$, $\eta \neq 0$, $R > 0$, $z \neq 0$, and any contraction $\|K\| \le 1$,
the compensated jump integral against `isotropicStableLevyMeasure d α c` is bounded above by
`stableNonlocalConst d α c * ‖z‖ ^ (1 - α)`. -/
theorem integral_smoothedNorm_jumpDiff_univ_le {α c η R : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc : 0 ≤ c) (hη : η ≠ 0) (hR : 0 < R)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0)
    {K : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} (hK : ‖K‖ ≤ 1) :
    ∫ h : EuclideanSpace ℝ (Fin d),
        (smoothedNorm η (z + K h) - smoothedNorm η z -
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
            (fun h' ↦ ⟪smoothedNormGrad η z, K h'⟫_ℝ) h)
          ∂isotropicStableLevyMeasure d α c ≤
      stableNonlocalConst d α c * ‖z‖ ^ (1 - α) := by
  set ν := isotropicStableLevyMeasure d α c
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun h ↦
    smoothedNorm η (z + K h) - smoothedNorm η z -
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
        (fun h' ↦ ⟪smoothedNormGrad η z, K h'⟫_ℝ) h
  have hψ : Integrable ψ ν := integrable_smoothedNorm_jumpDiff hα1 hα2 hη hR z K
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  set r : ℝ := ‖z‖ / 2
  have hr_pos : 0 < r := half_pos hz_pos
  have hKh_le : ∀ h : EuclideanSpace ℝ (Fin d), ‖K h‖ ≤ ‖h‖ := fun h ↦
    (K.le_opNorm h).trans (mul_le_of_le_one_left (norm_nonneg h) hK)
  rw [← integral_add_compl isClosed_closedBall.measurableSet hψ (s := Metric.closedBall 0 r)]
  -- 1. Inner closed-ball estimate via reflection symmetrization and symmetric 2nd-order bound
  have h_inner : ∫ h in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r, ψ h ∂ν ≤
      c * sphereSurfaceArea d * ((2 : ℝ) ^ (α - 2) / (2 - α)) * ‖z‖ ^ (1 - α) := by
    have hsymm_ball := map_neg_restrict_closedBall_isotropicStableLevyMeasure d α c r
    have hψ_ball : Integrable ψ (ν.restrict (Metric.closedBall 0 r)) := hψ.integrableOn
    rw [integral_eq_half_add_neg_of_map_neg hsymm_ball hψ_ball]
    have hψ_neg_ball : Integrable (fun h ↦ ψ (-h)) (ν.restrict (Metric.closedBall 0 r)) :=
      integrable_neg_of_map_neg hsymm_ball hψ_ball
    have hdom_inner : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦ ‖z‖⁻¹ * ‖h‖ ^ (2 : ℝ))
        (Metric.closedBall 0 r) ν :=
      (integrableOn_norm_rpow_closedBall_isotropicStableLevyMeasure d c hα2 r).const_mul ‖z‖⁻¹
    have hpt_inner : ∀ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r,
        (1 / 2 : ℝ) * (ψ h + ψ (-h)) ≤ ‖z‖⁻¹ * ‖h‖ ^ (2 : ℝ) := by
      intro h hh
      have hh_le : ‖h‖ ≤ ‖z‖ / 2 := by simpa [Metric.mem_closedBall, dist_zero_right, r] using hh
      have hind_odd := indicator_closedBall_zero_neg R
        (L := fun h' : EuclideanSpace ℝ (Fin d) ↦ ⟪smoothedNormGrad η z, K h'⟫_ℝ)
        (fun x ↦ by rw [map_neg, inner_neg_right]) h
      have hsum : ψ h + ψ (-h) =
          smoothedNorm η (z + K h) + smoothedNorm η (z - K h) - 2 * smoothedNorm η z := by
        dsimp only [ψ]
        rw [hind_odd, map_neg, ← sub_eq_add_neg z (K h)]
        ring
      rw [hsum]
      have h2nd := smoothedNorm_add_add_sub_two_le hη hz ((hKh_le h).trans hh_le)
      have hsq : ‖K h‖ ^ 2 ≤ ‖h‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hKh_le h) 2
      rw [Real.rpow_two]
      calc (1 / 2 : ℝ) *
              (smoothedNorm η (z + K h) + smoothedNorm η (z - K h) - 2 * smoothedNorm η z)
          ≤ (1 / 2 : ℝ) * (2 * ‖K h‖ ^ 2 / ‖z‖) :=
            mul_le_mul_of_nonneg_left h2nd (by norm_num)
        _ = ‖z‖⁻¹ * ‖K h‖ ^ 2 := by ring
        _ ≤ ‖z‖⁻¹ * ‖h‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hz_pos.le)
    calc ∫ h in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r,
            (1 / 2 : ℝ) * (ψ h + ψ (-h)) ∂ν
        ≤ ∫ h in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r,
            ‖z‖⁻¹ * ‖h‖ ^ (2 : ℝ) ∂ν :=
          setIntegral_mono_on ((hψ_ball.add hψ_neg_ball).const_mul (1 / 2)) hdom_inner
            isClosed_closedBall.measurableSet hpt_inner
      _ = ‖z‖⁻¹ * (c * sphereSurfaceArea d * r ^ (2 - α) / (2 - α)) := by
          rw [integral_const_mul,
            integral_norm_rpow_closedBall_isotropicStableLevyMeasure d hc hα2 hr_pos.le]
      _ = c * sphereSurfaceArea d * ((2 : ℝ) ^ (α - 2) / (2 - α)) * ‖z‖ ^ (1 - α) := by
          have hr_pow : r ^ (2 - α) = ‖z‖ ^ (2 - α) * (2 : ℝ) ^ (α - 2) := by
            dsimp only [r]
            rw [div_eq_mul_inv, Real.mul_rpow hz_pos.le (by norm_num),
              Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
            congr 2; ring
          have hz_pow : ‖z‖⁻¹ * ‖z‖ ^ (2 - α) = ‖z‖ ^ (1 - α) := by
            rw [← Real.rpow_neg_one ‖z‖, ← Real.rpow_add hz_pos]
            congr 1; ring
          rw [hr_pow]
          calc ‖z‖⁻¹ * (c * sphereSurfaceArea d * (‖z‖ ^ (2 - α) * (2 : ℝ) ^ (α - 2)) / (2 - α))
              = c * sphereSurfaceArea d * ((2 : ℝ) ^ (α - 2) / (2 - α)) *
                  (‖z‖⁻¹ * ‖z‖ ^ (2 - α)) := by ring
            _ = c * sphereSurfaceArea d * ((2 : ℝ) ^ (α - 2) / (2 - α)) * ‖z‖ ^ (1 - α) := by
                rw [hz_pow]
  -- 2. Outer ball-complement estimate via global 1-Lipschitz and unit-gradient bounds
  have h_outer : ∫ h in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ, ψ h ∂ν ≤
      c * sphereSurfaceArea d * ((2 : ℝ) ^ α / (α - 1)) * ‖z‖ ^ (1 - α) := by
    have hdom_outer : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦ 2 * ‖h‖ ^ (1 : ℝ))
        (Metric.closedBall 0 r)ᶜ ν :=
      (integrableOn_norm_rpow_compl_closedBall_isotropicStableLevyMeasure d c hα1
        hr_pos).const_mul 2
    have hpt_outer : ∀ h : EuclideanSpace ℝ (Fin d), ψ h ≤ 2 * ‖h‖ ^ (1 : ℝ) := by
      intro h
      dsimp only [ψ]
      rw [Real.rpow_one]
      have h1 : smoothedNorm η (z + K h) - smoothedNorm η z ≤ ‖h‖ := by
        calc smoothedNorm η (z + K h) - smoothedNorm η z
            ≤ |smoothedNorm η (z + K h) - smoothedNorm η z| := le_abs_self _
          _ ≤ ‖(z + K h) - z‖ := abs_smoothedNorm_sub_le η (z + K h) z
          _ = ‖K h‖ := by rw [add_sub_cancel_left]
          _ ≤ ‖h‖ := hKh_le h
      have h2 : -((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
          (fun h' ↦ ⟪smoothedNormGrad η z, K h'⟫_ℝ) h) ≤ ‖h‖ := by
        by_cases hmem : h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
        · rw [indicator_of_mem hmem]
          calc -⟪smoothedNormGrad η z, K h⟫_ℝ
              ≤ |⟪smoothedNormGrad η z, K h⟫_ℝ| := neg_le_abs _
            _ ≤ ‖smoothedNormGrad η z‖ * ‖K h‖ := abs_real_inner_le_norm _ _
            _ ≤ 1 * ‖h‖ := mul_le_mul (norm_smoothedNormGrad_le_one η z) (hKh_le h)
                (norm_nonneg _) zero_le_one
            _ = ‖h‖ := one_mul _
        · rw [indicator_of_notMem hmem, neg_zero]
          exact norm_nonneg h
      linarith
    calc ∫ h in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ, ψ h ∂ν
        ≤ ∫ h in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ,
            2 * ‖h‖ ^ (1 : ℝ) ∂ν :=
          setIntegral_mono hψ.integrableOn hdom_outer hpt_outer
      _ = 2 * (c * sphereSurfaceArea d * r ^ (1 - α) / (α - 1)) := by
          rw [integral_const_mul,
            integral_norm_rpow_compl_closedBall_isotropicStableLevyMeasure d hc hα1 hr_pos]
      _ = c * sphereSurfaceArea d * ((2 : ℝ) ^ α / (α - 1)) * ‖z‖ ^ (1 - α) := by
          have hr_pow : r ^ (1 - α) = ‖z‖ ^ (1 - α) * (2 : ℝ) ^ (α - 1) := by
            dsimp only [r]
            rw [div_eq_mul_inv, Real.mul_rpow hz_pos.le (by norm_num),
              Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
            congr 2; ring
          have htwo_pow : (2 : ℝ) * (2 : ℝ) ^ (α - 1) = (2 : ℝ) ^ α := by
            calc (2 : ℝ) * (2 : ℝ) ^ (α - 1)
                = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (α - 1) := by rw [Real.rpow_one]
              _ = (2 : ℝ) ^ α := by rw [← Real.rpow_add two_pos]; congr 1; ring
          rw [hr_pow]
          calc 2 * (c * sphereSurfaceArea d * (‖z‖ ^ (1 - α) * (2 : ℝ) ^ (α - 1)) / (α - 1))
              = c * sphereSurfaceArea d * (((2 : ℝ) * (2 : ℝ) ^ (α - 1)) / (α - 1)) *
                  ‖z‖ ^ (1 - α) := by ring
            _ = c * sphereSurfaceArea d * ((2 : ℝ) ^ α / (α - 1)) * ‖z‖ ^ (1 - α) := by
                rw [htwo_pow]
  rw [stableNonlocalConst_def]
  linarith

/-- **Adaptive scale-splitting nonlocal bound for `smoothedNorm` on
$\mathbb{R}^d \setminus \{0\}$**: for $1 < \alpha < 2$, $c \ge 0$, $\eta \neq 0$, $R > 0$,
$z \neq 0$, and $\|K\| \le 1$,
$\int_{\mathbb{R}^d \setminus \{0\}} \bigl(V_\eta(z + K h) - V_\eta(z) -
\langle \nabla V_\eta(z), K h \rangle \mathbf{1}_{\{\|h\| \le R\}}\bigr)\,\mathrm{d}\nu_{\alpha, c}
\le C_{\alpha, d, c}\,\|z\|^{1 - \alpha}$. -/
theorem integral_smoothedNorm_jumpDiff_le {α c η R : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc : 0 ≤ c) (hη : η ≠ 0) (hR : 0 < R)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0)
    {K : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} (hK : ‖K‖ ≤ 1) :
    ∫ h in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))),
        (smoothedNorm η (z + K h) - smoothedNorm η z -
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
            (fun h' ↦ ⟪smoothedNormGrad η z, K h'⟫_ℝ) h)
          ∂isotropicStableLevyMeasure d α c ≤
      stableNonlocalConst d α c * ‖z‖ ^ (1 - α) := by
  rw [isotropicStableLevyMeasure_restrict_compl_zero]
  exact integral_smoothedNorm_jumpDiff_univ_le hα1 hα2 hc hη hR hz hK

/-- Fréchet-derivative formulation of `integral_smoothedNorm_jumpDiff_le` for contractions
$\|K\| \le 1$ and cutoff radius $R > 0$. -/
theorem integral_smoothedNorm_jumpDiff_fderiv_le {α c η R : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc : 0 ≤ c) (hη : η ≠ 0) (hR : 0 < R)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0)
    {K : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} (hK : ‖K‖ ≤ 1) :
    ∫ h in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))),
        (smoothedNorm η (z + K h) - smoothedNorm η z -
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
            (fun h' ↦ fderiv ℝ (smoothedNorm η) z (K h')) h)
          ∂isotropicStableLevyMeasure d α c ≤
      stableNonlocalConst d α c * ‖z‖ ^ (1 - α) := by
  simp_rw [fderiv_smoothedNorm_apply hη z]
  exact integral_smoothedNorm_jumpDiff_le hα1 hα2 hc hη hR hz hK

/-- Operator-norm $\alpha$-scaling bound for the compensated `smoothedNorm` jump integral with
general cutoff radius $R > 0$. -/
theorem integral_smoothedNorm_jumpDiff_op_radius_le {α c η R : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc : 0 ≤ c) (hη : η ≠ 0) (hR : 0 < R)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0)
    (G : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ∫ h in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))),
        (smoothedNorm η (z + G h) - smoothedNorm η z -
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
            (fun h' ↦ fderiv ℝ (smoothedNorm η) z (G h')) h)
          ∂isotropicStableLevyMeasure d α c ≤
      stableNonlocalConst d α c * ‖G‖ ^ α * ‖z‖ ^ (1 - α) := by
  rw [isotropicStableLevyMeasure_restrict_compl_zero]
  rcases eq_or_ne G 0 with rfl | hG
  · have hα_ne : α ≠ 0 := by linarith
    simp [Real.zero_rpow hα_ne]
  · set a : ℝ := ‖G‖
    have ha : 0 < a := norm_pos_iff.mpr hG
    let K : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := a⁻¹ • G
    have hK : ‖K‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), inv_mul_cancel₀ ha.ne']
    let Φ : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦
      smoothedNorm η (z + K w) - smoothedNorm η z -
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (a * R)).indicator
          (fun w' ↦ ⟪smoothedNormGrad η z, K w'⟫_ℝ) w
    have hpt : ∀ h : EuclideanSpace ℝ (Fin d),
        smoothedNorm η (z + G h) - smoothedNorm η z -
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
              (fun h' ↦ fderiv ℝ (smoothedNorm η) z (G h')) h =
          Φ (a • h) := by
      intro h
      have hKG : K (a • h) = G h := by
        simp [K, map_smul, smul_smul, mul_inv_cancel₀ ha.ne']
      have hball : (a • h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (a * R)) ↔
          h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
        simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos ha]
        exact mul_le_mul_iff_right₀ ha
      dsimp only [Φ]
      rw [hKG]
      by_cases hh : h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
      · rw [indicator_of_mem hh, indicator_of_mem (hball.mpr hh), hKG,
          fderiv_smoothedNorm_apply hη z (G h)]
      · rw [indicator_of_notMem hh, indicator_of_notMem (mt hball.mp hh)]
    simp_rw [hpt]
    rw [integral_smul_isotropicStableLevyMeasure d α c ha Φ]
    have hbound := integral_smoothedNorm_jumpDiff_univ_le hα1 hα2 hc hη (mul_pos ha hR) hz hK
    calc a ^ α * ∫ w, Φ w ∂isotropicStableLevyMeasure d α c
        ≤ a ^ α * (stableNonlocalConst d α c * ‖z‖ ^ (1 - α)) :=
          mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg ha.le α)
      _ = stableNonlocalConst d α c * a ^ α * ‖z‖ ^ (1 - α) := by ring

/-- **Operator-norm scaling bound for `smoothedNorm` (unit-ball cutoff)**: for arbitrary
$G \in \mathcal{L}(\mathbb{R}^d)$, $1 < \alpha < 2$, $c \ge 0$, $\eta \neq 0$, and $z \neq 0$,
$\int_{\mathbb{R}^d \setminus \{0\}} \bigl(V_\eta(z + G h) - V_\eta(z) -
D V_\eta(z)(G h)\,\mathbf{1}_{\{\|h\| \le 1\}}\bigr)\,\mathrm{d}\nu_{\alpha, c} \le
C_{\alpha, d, c}\,\|G\|^\alpha\,\|z\|^{1 - \alpha}$. -/
theorem integral_smoothedNorm_jumpDiff_op_le {α c η : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc : 0 ≤ c) (hη : η ≠ 0)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0)
    (G : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ∫ h in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))),
        (smoothedNorm η (z + G h) - smoothedNorm η z -
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
            (fun h' ↦ fderiv ℝ (smoothedNorm η) z (G h')) h)
          ∂isotropicStableLevyMeasure d α c ≤
      stableNonlocalConst d α c * ‖G‖ ^ α * ‖z‖ ^ (1 - α) :=
  integral_smoothedNorm_jumpDiff_op_radius_le hα1 hα2 hc hη zero_lt_one hz G

/-- Inner-product (`smoothedNormGrad`) formulation of `integral_smoothedNorm_jumpDiff_op_le`. -/
theorem integral_smoothedNorm_jumpDiff_op_grad_le {α c η : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc : 0 ≤ c) (hη : η ≠ 0)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0)
    (G : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ∫ h in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))),
        (smoothedNorm η (z + G h) - smoothedNorm η z -
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
            (fun h' ↦ ⟪smoothedNormGrad η z, G h'⟫_ℝ) h)
          ∂isotropicStableLevyMeasure d α c ≤
      stableNonlocalConst d α c * ‖G‖ ^ α * ‖z‖ ^ (1 - α) := by
  simp_rw [← fderiv_smoothedNorm_apply hη z]
  exact integral_smoothedNorm_jumpDiff_op_le hα1 hα2 hc hη hz G

/-- Lipschitz-difference bound for the compensated `smoothedNorm` jump integral with general cutoff
radius $R > 0$, valid for all $z \in \mathbb{R}^d$ (including $z = 0$) whenever
$\|G\| \le L_\delta\,\|z\|$. -/
theorem integral_smoothedNorm_jumpDiff_lipschitz_radius_le {α c η R L_δ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc : 0 ≤ c) (hη : η ≠ 0) (hR : 0 < R) (hL : 0 ≤ L_δ)
    (z : EuclideanSpace ℝ (Fin d))
    {G : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hG : ‖G‖ ≤ L_δ * ‖z‖) :
    ∫ h in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))),
        (smoothedNorm η (z + G h) - smoothedNorm η z -
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
            (fun h' ↦ fderiv ℝ (smoothedNorm η) z (G h')) h)
          ∂isotropicStableLevyMeasure d α c ≤
      stableNonlocalConst d α c * L_δ ^ α * ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · have hG0 : G = 0 := norm_le_zero_iff.mp (by simpa using hG)
    subst hG0
    simp
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hα_nonneg : 0 ≤ α := by linarith
    have hG_pow : ‖G‖ ^ α ≤ L_δ ^ α * ‖z‖ ^ α := by
      rw [← Real.mul_rpow hL hz_pos.le]
      exact Real.rpow_le_rpow (norm_nonneg G) hG hα_nonneg
    have hz_pow : ‖z‖ ^ α * ‖z‖ ^ (1 - α) = ‖z‖ := by
      rw [← Real.rpow_add hz_pos, show α + (1 - α) = (1 : ℝ) by ring, Real.rpow_one]
    have hC_nonneg : 0 ≤ stableNonlocalConst d α c := stableNonlocalConst_nonneg hα1 hα2 hc
    calc ∫ h in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))),
            (smoothedNorm η (z + G h) - smoothedNorm η z -
              (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
                (fun h' ↦ fderiv ℝ (smoothedNorm η) z (G h')) h)
              ∂isotropicStableLevyMeasure d α c
        ≤ stableNonlocalConst d α c * ‖G‖ ^ α * ‖z‖ ^ (1 - α) :=
          integral_smoothedNorm_jumpDiff_op_radius_le hα1 hα2 hc hη hR hz G
      _ ≤ stableNonlocalConst d α c * (L_δ ^ α * ‖z‖ ^ α) * ‖z‖ ^ (1 - α) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hG_pow hC_nonneg)
            (Real.rpow_nonneg hz_pos.le _)
      _ = stableNonlocalConst d α c * L_δ ^ α * (‖z‖ ^ α * ‖z‖ ^ (1 - α)) := by ring
      _ = stableNonlocalConst d α c * L_δ ^ α * ‖z‖ := by rw [hz_pow]

/-- **Lipschitz-difference nonlocal bound for `smoothedNorm` (unit-ball cutoff)**: for
$1 < \alpha < 2$, $c \ge 0$, $\eta \neq 0$, $L_\delta \ge 0$, **every** $z \in \mathbb{R}^d$
(including $z = 0$), and any $G \in \mathcal{L}(\mathbb{R}^d)$ with $\|G\| \le L_\delta\,\|z\|$,
$\int_{\mathbb{R}^d \setminus \{0\}} \bigl(V_\eta(z + G h) - V_\eta(z) -
D V_\eta(z)(G h)\,\mathbf{1}_{\{\|h\| \le 1\}}\bigr)\,\mathrm{d}\nu_{\alpha, c} \le
C_{\alpha, d, c}\,L_\delta^\alpha\,\|z\|$. -/
theorem integral_smoothedNorm_jumpDiff_lipschitz_le {α c η L_δ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc : 0 ≤ c) (hη : η ≠ 0) (hL : 0 ≤ L_δ)
    (z : EuclideanSpace ℝ (Fin d))
    {G : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hG : ‖G‖ ≤ L_δ * ‖z‖) :
    ∫ h in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))),
        (smoothedNorm η (z + G h) - smoothedNorm η z -
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
            (fun h' ↦ fderiv ℝ (smoothedNorm η) z (G h')) h)
          ∂isotropicStableLevyMeasure d α c ≤
      stableNonlocalConst d α c * L_δ ^ α * ‖z‖ :=
  integral_smoothedNorm_jumpDiff_lipschitz_radius_le hα1 hα2 hc hη zero_lt_one hL z hG

/-- Inner-product (`smoothedNormGrad`) formulation of
`integral_smoothedNorm_jumpDiff_lipschitz_le`, valid for all $z \in \mathbb{R}^d$. -/
theorem integral_smoothedNorm_jumpDiff_lipschitz_grad_le {α c η L_δ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc : 0 ≤ c) (hη : η ≠ 0) (hL : 0 ≤ L_δ)
    (z : EuclideanSpace ℝ (Fin d))
    {G : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hG : ‖G‖ ≤ L_δ * ‖z‖) :
    ∫ h in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))),
        (smoothedNorm η (z + G h) - smoothedNorm η z -
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
            (fun h' ↦ ⟪smoothedNormGrad η z, G h'⟫_ℝ) h)
          ∂isotropicStableLevyMeasure d α c ≤
      stableNonlocalConst d α c * L_δ ^ α * ‖z‖ := by
  simp_rw [← fderiv_smoothedNorm_apply hη z]
  exact integral_smoothedNorm_jumpDiff_lipschitz_le hα1 hα2 hc hη hL z hG

end SmoothedNormNonlocal

/-! ### 4. Pointwise nonlocal Lyapunov generator bound for `japaneseBracketPow` and rescaling -/

section JapaneseBracketNonlocal

variable {d : ℕ}

private lemma abs_japaneseBracketPow_jumpDiff_small_le {m C_δ : ℝ}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hm1 : 1 ≤ m) (hm2 : m ≤ 2) (hδ : IsBoundedDispersion C_δ δ)
    (y z : EuclideanSpace ℝ (Fin d)) :
    |japaneseBracketPow m (y + δ y z) - japaneseBracketPow m y -
        fderiv ℝ (japaneseBracketPow m) y (δ y z)| ≤
      (m * (1 + |m - 2|) * C_δ ^ 2) * ‖z‖ ^ (2 : ℝ) := by
  have _hm0 : 0 ≤ m := zero_le_one.trans hm1
  have hsq : ‖δ y z‖ ^ 2 ≤ C_δ ^ 2 * ‖z‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (hδ.norm_apply_le y z) 2).trans_eq (mul_pow _ _ 2)
  rw [Real.rpow_two]
  calc |japaneseBracketPow m (y + δ y z) - japaneseBracketPow m y -
          fderiv ℝ (japaneseBracketPow m) y (δ y z)|
      ≤ m * (1 + |m - 2|) * ‖δ y z‖ ^ 2 := abs_japaneseBracketPow_taylor_le hm1 hm2 y (δ y z)
    _ ≤ m * (1 + |m - 2|) * (C_δ ^ 2 * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (m * (1 + |m - 2|) * C_δ ^ 2) * ‖z‖ ^ 2 := by ring

private lemma abs_japaneseBracketPow_jumpDiff_large_le {m C_δ : ℝ}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hm1 : 1 ≤ m) (hm2 : m ≤ 2) (hδ : IsBoundedDispersion C_δ δ)
    (y z : EuclideanSpace ℝ (Fin d)) :
    |japaneseBracketPow m (y + δ y z) - japaneseBracketPow m y| ≤
      (m * C_δ * ‖y‖ ^ (m - 1)) * ‖z‖ ^ (1 : ℝ) + (m * C_δ ^ m) * ‖z‖ ^ m := by
  have hm0 : 0 ≤ m := zero_le_one.trans hm1
  have hb_lin : ‖y‖ ^ (m - 1) * ‖δ y z‖ ≤ C_δ * ‖y‖ ^ (m - 1) * ‖z‖ := by
    calc ‖y‖ ^ (m - 1) * ‖δ y z‖
        ≤ ‖y‖ ^ (m - 1) * (C_δ * ‖z‖) :=
          mul_le_mul_of_nonneg_left (hδ.norm_apply_le y z) (Real.rpow_nonneg (norm_nonneg y) _)
      _ = C_δ * ‖y‖ ^ (m - 1) * ‖z‖ := by ring
  have hb_pow : ‖δ y z‖ ^ m ≤ C_δ ^ m * ‖z‖ ^ m := by
    rw [← Real.mul_rpow hδ.nonneg (norm_nonneg z)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hδ.norm_apply_le y z) hm0
  rw [Real.rpow_one]
  calc |japaneseBracketPow m (y + δ y z) - japaneseBracketPow m y|
      ≤ m * (‖y‖ ^ (m - 1) * ‖δ y z‖ + ‖δ y z‖ ^ m) :=
        abs_japaneseBracketPow_add_sub_le hm1 hm2 y (δ y z)
    _ ≤ m * (C_δ * ‖y‖ ^ (m - 1) * ‖z‖ + C_δ ^ m * ‖z‖ ^ m) :=
        mul_le_mul_of_nonneg_left (add_le_add hb_lin hb_pow) hm0
    _ = (m * C_δ * ‖y‖ ^ (m - 1)) * ‖z‖ + (m * C_δ ^ m) * ‖z‖ ^ m := by ring

/-- Whole-space integrability of the compensated jump increment of `japaneseBracketPow m` under
`isotropicStableLevyMeasure d α c` when $1 \le m < \alpha < 2$ and $\delta$ has bounded dispersion.
-/
theorem integrable_japaneseBracketPow_jumpDiff {m α c C_δ : ℝ}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hm1 : 1 ≤ m) (hmα : m < α) (hα2 : α < 2)
    (hδ : IsBoundedDispersion C_δ δ) (y : EuclideanSpace ℝ (Fin d)) :
    Integrable
      (fun z : EuclideanSpace ℝ (Fin d) ↦
        japaneseBracketPow m (y + δ y z) - japaneseBracketPow m y -
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
            (fun z' ↦ fderiv ℝ (japaneseBracketPow m) y (δ y z')) z)
      (isotropicStableLevyMeasure d α c) := by
  have hm2 : m ≤ 2 := (hmα.trans hα2).le
  have hα1 : 1 < α := hm1.trans_lt hmα
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    japaneseBracketPow m (y + δ y z) - japaneseBracketPow m y -
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
        (fun z' ↦ fderiv ℝ (japaneseBracketPow m) y (δ y z')) z
  have hmeas : Measurable ψ := by
    have hcont1 : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦
        japaneseBracketPow m (y + δ y z)) :=
      (contDiff_japaneseBracketPow m).continuous.comp (continuous_const.add (δ y).continuous)
    have hcont2 : Continuous (fun z' : EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (japaneseBracketPow m) y (δ y z')) :=
      (fderiv ℝ (japaneseBracketPow m) y).continuous.comp (δ y).continuous
    exact (hcont1.measurable.sub measurable_const).sub
      (hcont2.measurable.indicator isClosed_closedBall.measurableSet)
  rw [← integrableOn_univ,
    ← union_compl_self (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)]
  refine IntegrableOn.union ?_ ?_
  · refine ((integrableOn_norm_rpow_closedBall_isotropicStableLevyMeasure d c hα2 1).const_mul
        (m * (1 + |m - 2|) * C_δ ^ 2)).mono' hmeas.aestronglyMeasurable
      (ae_restrict_of_forall_mem isClosed_closedBall.measurableSet fun z hz ↦ ?_)
    rw [indicator_of_mem hz, Real.norm_eq_abs]
    exact abs_japaneseBracketPow_jumpDiff_small_le hm1 hm2 hδ y z
  · have hint1 := (integrableOn_norm_rpow_compl_closedBall_isotropicStableLevyMeasure d c hα1
        zero_lt_one).const_mul (m * C_δ * ‖y‖ ^ (m - 1))
    have hintm := (integrableOn_norm_rpow_compl_closedBall_isotropicStableLevyMeasure d c hmα
        zero_lt_one).const_mul (m * C_δ ^ m)
    refine (hint1.add hintm).mono' hmeas.aestronglyMeasurable
      (ae_restrict_of_forall_mem isClosed_closedBall.measurableSet.compl fun z hz ↦ ?_)
    have hnot : z ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := hz
    rw [indicator_of_notMem hnot, sub_zero, Real.norm_eq_abs, Pi.add_apply]
    exact abs_japaneseBracketPow_jumpDiff_large_le hm1 hm2 hδ y z

/-- Integrability on $\mathbb{R}^d \setminus \{0\}$ of the compensated jump increment of
`japaneseBracketPow m` under `isotropicStableLevyMeasure d α c` when $1 \le m < \alpha < 2$ and
`IsBoundedDispersion C_δ δ`. -/
theorem integrableOn_japaneseBracketPow_jumpDiff {m α c C_δ : ℝ}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hm1 : 1 ≤ m) (hmα : m < α) (hα2 : α < 2)
    (hδ : IsBoundedDispersion C_δ δ) (y : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn
      (fun z : EuclideanSpace ℝ (Fin d) ↦
        japaneseBracketPow m (y + δ y z) - japaneseBracketPow m y -
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
            (fun z' ↦ fderiv ℝ (japaneseBracketPow m) y (δ y z')) z)
      ({0}ᶜ) (isotropicStableLevyMeasure d α c) :=
  (integrable_japaneseBracketPow_jumpDiff hm1 hmα hα2 hδ y).integrableOn

/-- **Fractional Japanese-bracket Lyapunov generator inequality**: for $1 \le m < \alpha < 2$,
$c \ge 0$, every dissipative drift rate $\lambda > 0$ (`IsDissipativeDrift lam f`), and bounded
dispersion `IsBoundedDispersion C_δ δ`, there exists $C > 0$ such that
$\mathcal{L}_{f, \delta, \nu_{\alpha, c}} U_m(y) \le C - \frac{m \lambda}{4}\,U_m(y)$ for all
$y \in \mathbb{R}^d$. -/
theorem jumpDiffusionGenerator_japaneseBracketPow_le {m α c lam C_δ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hm1 : 1 ≤ m) (hmα : m < α) (hα2 : α < 2) (hc : 0 ≤ c)
    (hdiss : IsDissipativeDrift lam f) (hδ : IsBoundedDispersion C_δ δ) :
    ∃ C > 0, ∀ y : EuclideanSpace ℝ (Fin d),
      jumpDiffusionGenerator f δ (isotropicStableLevyMeasure d α c)
        (japaneseBracketPow m) y ≤
        C - (m * lam / 4) * japaneseBracketPow m y := by
  have _hm_pos : 0 < m := zero_lt_one.trans_le hm1
  have hm2 : m ≤ 2 := (hmα.trans hα2).le
  have hα1 : 1 < α := hm1.trans_lt hmα
  have hlam_pos : 0 < lam := hdiss.pos
  have hCδ : 0 ≤ C_δ := hδ.nonneg
  have hsurf : 0 ≤ sphereSurfaceArea d := sphereSurfaceArea_nonneg d
  have _hsub2 : 0 < 2 - α := sub_pos.mpr hα2
  have _hsub1 : 0 < α - 1 := sub_pos.mpr hα1
  have _hsubm : 0 < α - m := sub_pos.mpr hmα
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := fderiv_japaneseBracketPow_drift_le hdiss hm1 hm2
  set K₁ : ℝ := m * (1 + |m - 2|) * C_δ ^ 2 *
    (c * sphereSurfaceArea d * (1 : ℝ) ^ (2 - α) / (2 - α))
  set A : ℝ := m * C_δ * (c * sphereSurfaceArea d * (1 : ℝ) ^ (1 - α) / (α - 1))
  set K₂ : ℝ := m * C_δ ^ m * (c * sphereSurfaceArea d * (1 : ℝ) ^ (m - α) / (α - m))
  have _hK₁_nonneg : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hA_nonneg : 0 ≤ A := by dsimp only [A]; positivity
  have _hK₂_nonneg : 0 ≤ K₂ := by dsimp only [K₂]; positivity
  set A' : ℝ := A + 1
  have hA'_pos : 0 < A' := by linarith
  obtain ⟨C₃, hC₃_pos, hC₃⟩ :=
    rpow_sub_one_le_mul_japaneseBracketPow_add (d := d) hm1
      (div_pos (by positivity : 0 < m * lam / 4) hA'_pos)
  refine ⟨C₁ + K₁ + K₂ + A' * C₃, by positivity, fun y ↦ ?_⟩
  rw [jumpDiffusionGenerator_def, isotropicStableLevyMeasure_restrict_compl_zero]
  set ν := isotropicStableLevyMeasure d α c
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    japaneseBracketPow m (y + δ y z) - japaneseBracketPow m y -
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
        (fun z' ↦ fderiv ℝ (japaneseBracketPow m) y (δ y z')) z
  have hψ : Integrable ψ ν := integrable_japaneseBracketPow_jumpDiff hm1 hmα hα2 hδ y
  rw [← integral_add_compl isClosed_closedBall.measurableSet hψ (s := Metric.closedBall 0 1)]
  have h_small : ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ψ z ∂ν ≤ K₁ := by
    have hdom : IntegrableOn
        (fun z : EuclideanSpace ℝ (Fin d) ↦ (m * (1 + |m - 2|) * C_δ ^ 2) * ‖z‖ ^ (2 : ℝ))
        (Metric.closedBall 0 1) ν :=
      (integrableOn_norm_rpow_closedBall_isotropicStableLevyMeasure d c hα2 1).const_mul _
    calc ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ψ z ∂ν
        ≤ ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
            (m * (1 + |m - 2|) * C_δ ^ 2) * ‖z‖ ^ (2 : ℝ) ∂ν :=
          setIntegral_mono_on hψ.integrableOn hdom isClosed_closedBall.measurableSet fun z hz ↦ by
            dsimp only [ψ]
            rw [indicator_of_mem hz]
            exact (le_abs_self _).trans (abs_japaneseBracketPow_jumpDiff_small_le hm1 hm2 hδ y z)
      _ = K₁ := by
          rw [integral_const_mul,
            integral_norm_rpow_closedBall_isotropicStableLevyMeasure d hc hα2 zero_le_one]
  have h_large : ∫ z in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ, ψ z ∂ν ≤
      A * ‖y‖ ^ (m - 1) + K₂ := by
    have hint1 := (integrableOn_norm_rpow_compl_closedBall_isotropicStableLevyMeasure d c hα1
        zero_lt_one).const_mul (m * C_δ * ‖y‖ ^ (m - 1))
    have hintm := (integrableOn_norm_rpow_compl_closedBall_isotropicStableLevyMeasure d c hmα
        zero_lt_one).const_mul (m * C_δ ^ m)
    calc ∫ z in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ, ψ z ∂ν
        ≤ ∫ z in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ,
            ((m * C_δ * ‖y‖ ^ (m - 1)) * ‖z‖ ^ (1 : ℝ) +
              (m * C_δ ^ m) * ‖z‖ ^ m) ∂ν :=
          setIntegral_mono_on hψ.integrableOn (hint1.add hintm)
            isClosed_closedBall.measurableSet.compl fun z hz ↦ by
              have hnot : z ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := hz
              dsimp only [ψ]
              rw [indicator_of_notMem hnot, sub_zero]
              exact (le_abs_self _).trans (abs_japaneseBracketPow_jumpDiff_large_le hm1 hm2 hδ y z)
      _ = A * ‖y‖ ^ (m - 1) + K₂ := by
          rw [integral_add hint1 hintm, integral_const_mul, integral_const_mul,
            integral_norm_rpow_compl_closedBall_isotropicStableLevyMeasure d hc hα1 zero_lt_one,
            integral_norm_rpow_compl_closedBall_isotropicStableLevyMeasure d hc hmα zero_lt_one]
          dsimp only [A, K₂]; ring
  have h_young : A * ‖y‖ ^ (m - 1) ≤ (m * lam / 4) * japaneseBracketPow m y + A' * C₃ := by
    calc A * ‖y‖ ^ (m - 1)
        ≤ A' * ‖y‖ ^ (m - 1) :=
          mul_le_mul_of_nonneg_right (by dsimp only [A']; linarith)
            (Real.rpow_nonneg (norm_nonneg y) _)
      _ ≤ A' * ((m * lam / 4 / A') * japaneseBracketPow m y + C₃) :=
          mul_le_mul_of_nonneg_left (hC₃ y) hA'_pos.le
      _ = (m * lam / 4) * japaneseBracketPow m y + A' * C₃ := by
          field_simp [hA'_pos.ne']
  have hdrift := hC₁ y
  linarith

/-- Positive dilation $\alpha$-homogeneity of any unit-ball compensated jump integral against
`isotropicStableLevyMeasure d α c` for $\alpha > 0$ and $r > 0$. -/
theorem integral_rescaled_jumpDiff_isotropic_eq {α c r : ℝ}
    (hα : 0 < α) (hr : 0 < r)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (hint : IntegrableOn
      (fun z : EuclideanSpace ℝ (Fin d) ↦
        u (y + G z) - u y -
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
            (fun z' ↦ L (G z')) z)
      ({0}ᶜ) (isotropicStableLevyMeasure d α c)) :
    ∫ z in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))),
        (u (y + (r • G) z) - u y -
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
            (fun z' ↦ L ((r • G) z')) z)
          ∂isotropicStableLevyMeasure d α c =
      r ^ α * ∫ z in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))),
        (u (y + G z) - u y -
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
            (fun z' ↦ L (G z')) z)
          ∂isotropicStableLevyMeasure d α c := by
  rw [IntegrableOn, isotropicStableLevyMeasure_restrict_compl_zero] at hint
  rw [isotropicStableLevyMeasure_restrict_compl_zero]
  let ψ₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦
    u (y + G w) - u y -
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (L.comp G) w
  let ψᵣ : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦
    u (y + G w) - u y -
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r).indicator (L.comp G) w
  have hpt : ∀ z : EuclideanSpace ℝ (Fin d),
      u (y + (r • G) z) - u y -
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
            (fun z' ↦ L ((r • G) z')) z =
        ψᵣ (r • z) := by
    intro z
    have hGz : (r • G) z = G (r • z) := by simp [map_smul]
    have hball : (r • z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) ↔
        z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr]
      simpa using mul_le_mul_iff_right₀ hr (b := ‖z‖) (c := 1)
    dsimp only [ψᵣ]
    rw [hGz]
    by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
    · rw [indicator_of_mem hz, indicator_of_mem (hball.mpr hz), hGz,
        ContinuousLinearMap.comp_apply]
    · rw [indicator_of_notMem hz, indicator_of_notMem (mt hball.mp hz)]
  simp_rw [hpt]
  rw [integral_smul_isotropicStableLevyMeasure d α c hr ψᵣ]
  congr 1
  have hdiff_eq : ∀ w : EuclideanSpace ℝ (Fin d), ψᵣ w = ψ₁ w +
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (L.comp G) w -
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r).indicator (L.comp G) w) := fun w ↦ by
    dsimp only [ψ₁, ψᵣ]; ring
  have hint₁ : Integrable ψ₁ (isotropicStableLevyMeasure d α c) := hint
  have hΔ_int := integrable_indicator_closedBall_sub_isotropicStableLevyMeasure hα c zero_lt_one
    hr (L.comp G)
  have hΔ_zero := integral_indicator_closedBall_sub_isotropicStableLevyMeasure_eq_zero hα c
    zero_lt_one hr (L.comp G)
  simp_rw [hdiff_eq]
  rw [integral_add hint₁ hΔ_int, hΔ_zero, add_zero]
  rfl

/-- **Fast-scale $\varepsilon^{-1}$-homogeneity of `jumpDiffusionGenerator` under
`isotropicStableLevyMeasure`**: for $\alpha > 0$, $\varepsilon > 0$, and any observable $u$ whose
unit-ball compensated jump integrand is integrable at $y$,
$\mathcal{L}_{\varepsilon^{-1} f, \varepsilon^{-1/\alpha} \delta, \nu_{\alpha, c}} u(y) =
\varepsilon^{-1}\,\mathcal{L}_{f, \delta, \nu_{\alpha, c}} u(y)$. -/
theorem jumpDiffusionGenerator_rescaled_isotropic_eq {α c ε : ℝ}
    (hα : 0 < α) (hε : 0 < ε)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d))
    (hint : IntegrableOn
      (fun z : EuclideanSpace ℝ (Fin d) ↦
        u (y + δ y z) - u y -
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
            (fun z' ↦ fderiv ℝ u y (δ y z')) z)
      ({0}ᶜ) (isotropicStableLevyMeasure d α c)) :
    jumpDiffusionGenerator (ε⁻¹ • f) (ε ^ (-1 / α) • δ)
        (isotropicStableLevyMeasure d α c) u y =
      ε⁻¹ * jumpDiffusionGenerator f δ (isotropicStableLevyMeasure d α c) u y := by
  set r : ℝ := ε ^ (-1 / α)
  have hr : 0 < r := Real.rpow_pos_of_pos hε _
  have hrα : r ^ α = ε⁻¹ := by
    dsimp only [r]
    rw [← Real.rpow_mul hε.le, div_mul_cancel₀ (-1) hα.ne', Real.rpow_neg_one]
  rw [jumpDiffusionGenerator_def, jumpDiffusionGenerator_def]
  have hjump :
      ∫ z in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))),
          (u (y + (r • δ) y z) - u y -
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
              (fun z' ↦ fderiv ℝ u y ((r • δ) y z')) z)
            ∂isotropicStableLevyMeasure d α c =
        ε⁻¹ * ∫ z in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))),
          (u (y + δ y z) - u y -
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
              (fun z' ↦ fderiv ℝ u y (δ y z')) z)
            ∂isotropicStableLevyMeasure d α c := by
    rw [← hrα]
    exact integral_rescaled_jumpDiff_isotropic_eq hα hr u y (δ y) (fderiv ℝ u y) hint
  have hdrift : fderiv ℝ u y ((ε⁻¹ • f) y) = ε⁻¹ * fderiv ℝ u y (f y) := by
    simp [Pi.smul_apply, map_smul, smul_eq_mul]
  rw [hjump, hdrift, mul_add]

/-- Fast-scale $\varepsilon^{-1}$-homogeneity of `jumpDiffusionGenerator` specialized to
`japaneseBracketPow m` for $1 \le m < \alpha < 2$, `IsBoundedDispersion C_δ δ`, and
$\varepsilon > 0$. -/
theorem jumpDiffusionGenerator_rescaled_japaneseBracketPow_eq {m α c C_δ ε : ℝ}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hm1 : 1 ≤ m) (hmα : m < α) (hα2 : α < 2)
    (hδ : IsBoundedDispersion C_δ δ) (hε : 0 < ε)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    jumpDiffusionGenerator (ε⁻¹ • f) (ε ^ (-1 / α) • δ)
        (isotropicStableLevyMeasure d α c) (japaneseBracketPow m) y =
      ε⁻¹ * jumpDiffusionGenerator f δ (isotropicStableLevyMeasure d α c)
        (japaneseBracketPow m) y :=
  jumpDiffusionGenerator_rescaled_isotropic_eq ((zero_lt_one.trans_le hm1).trans hmα) hε f δ
    (japaneseBracketPow m) y (integrableOn_japaneseBracketPow_jumpDiff hm1 hmα hα2 hδ y)

/-- **Fast-scale fractional Japanese-bracket Lyapunov inequality**: for $1 \le m < \alpha < 2$,
$c \ge 0$, every dissipative drift rate $\lambda > 0$ (`IsDissipativeDrift lam f`), and bounded
dispersion `IsBoundedDispersion C_δ δ`, there exists $C > 0$ (independent of $\varepsilon$ and $y$)
such that for all $\varepsilon > 0$ and $y \in \mathbb{R}^d$,
$\mathcal{L}_{\varepsilon^{-1} f, \varepsilon^{-1/\alpha} \delta, \nu_{\alpha, c}} U_m(y) \le
\varepsilon^{-1}\,\bigl(C - \frac{m \lambda}{4}\,U_m(y)\bigr)$. -/
theorem jumpDiffusionGenerator_rescaled_japaneseBracketPow_le {m α c lam C_δ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hm1 : 1 ≤ m) (hmα : m < α) (hα2 : α < 2) (hc : 0 ≤ c)
    (hdiss : IsDissipativeDrift lam f) (hδ : IsBoundedDispersion C_δ δ) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ∀ y : EuclideanSpace ℝ (Fin d),
      jumpDiffusionGenerator (ε⁻¹ • f) (ε ^ (-1 / α) • δ)
        (isotropicStableLevyMeasure d α c) (japaneseBracketPow m) y ≤
        ε⁻¹ * (C - (m * lam / 4) * japaneseBracketPow m y) := by
  obtain ⟨C, hC_pos, hC⟩ := jumpDiffusionGenerator_japaneseBracketPow_le hm1 hmα hα2 hc hdiss hδ
  refine ⟨C, hC_pos, fun {ε} hε y ↦ ?_⟩
  rw [jumpDiffusionGenerator_rescaled_japaneseBracketPow_eq hm1 hmα hα2 hδ hε f y]
  exact mul_le_mul_of_nonneg_left (hC y) (inv_nonneg.mpr hε.le)

end JapaneseBracketNonlocal

end PaperLib.ProbabilityTheory
