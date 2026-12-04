module

public import PaperLib.Analysis.DelayDifferential.FractionalWellPosedness
public import Mathlib.Topology.EMetricSpace.Lipschitz

import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Scalar Two-Delay Caputo Fractional Vector Fields and Concrete Witnesses

Specializes the Banach-space well-posedness theory for Caputo fractional delay differential
equations of order $\alpha \in (0, 1]$ from
`PaperLib.Analysis.DelayDifferential.FractionalWellPosedness` to scalar nonautonomous and
autonomous two-delay nonlinear and affine-linear equations
$$({}^C D_{0^+}^\alpha x)(t) = f\bigl(t, x(t), x(t - \tau_1(t)), x(t - \tau_2(t))\bigr),$$
connects the causal Lipschitz hypotheses to `LocallyLipschitzOn`, `LocallyLipschitz`, and
`LipschitzWith` on $\mathbb{R} \times \mathbb{R} \times \mathbb{R}$, and provides concrete
fractional-order power, delayed exponential, and quadratic finite-time blow-up witnesses under
standard Lean axioms.

## Main declarations (in `namespace FractionalDelayDifferential`)

* `twoDelayNonlinearField`, `twoDelayNonlinearField_def`, `twoDelayNonlinearField_apply`: scalar
  two-delay nonlinear causal vector field
  $F(t, x) = f(t, x(t), x(t - \tau_1(t)), x(t - \tau_2(t)))$.
* `isLocallyLipschitzCausalField_twoDelayNonlinearField`,
  `isLocallyLipschitzCausalField_twoDelayNonlinearField_of_locallyLipschitzOn`,
  `isLocallyLipschitzCausalField_twoDelayNonlinearField_of_locallyLipschitz`,
  `isLocallyLipschitzCausalField_autonomous_twoDelay`,
  `isGloballyLipschitzCausalField_twoDelayNonlinearField_of_lipschitzWith`: local and global
  Lipschitz causal field criteria for nonautonomous and autonomous two-delay nonlinearities.
* `twoDelayLinearField`, `twoDelayLinearField_def`, `twoDelayLinearField_apply`,
  `isGloballyLipschitzCausalField_twoDelayLinearField`: scalar nonautonomous affine-linear
  two-delay field and global Lipschitz causal verification.
* `hasCaputoDerivAt_rpow_pos`, `isGlobalFracDelaySol_exp_delay`, `blowupQuadField`,
  `blowupQuadField_def`, `blowupQuadField_apply`, `isLocallyLipschitzCausalField_blowupQuadField`,
  `exists_maximal_isFracDelaySol_blowupQuad`: explicit Caputo fractional power evaluation
  ($0 < \alpha < 1$), delayed exponential global solution, and finite-time quadratic blow-up
  witness ($T_{\max} = 1$).
-/

public section

open Filter MeasureTheory Metric Set
open scoped NNReal Topology

namespace FractionalDelayDifferential

/-! ### 1. Scalar Two-Delay Nonlinear Vector Fields and Lipschitz Criteria -/

section NonlinearTwoDelay

/-- Scalar two-delay nonlinear vector field
$F(t, x) = f(t, x(t), x(t - \tau_1(t)), x(t - \tau_2(t)))$. -/
def twoDelayNonlinearField (τ₁ τ₂ : ℝ → ℝ) (f : ℝ → ℝ × ℝ × ℝ → ℝ)
    (t : ℝ) (x : ℝ → ℝ) : ℝ :=
  f t (x t, x (t - τ₁ t), x (t - τ₂ t))

/-- Definitional unfolding of `FractionalDelayDifferential.twoDelayNonlinearField`. -/
lemma twoDelayNonlinearField_def (τ₁ τ₂ : ℝ → ℝ) (f : ℝ → ℝ × ℝ × ℝ → ℝ) :
    twoDelayNonlinearField τ₁ τ₂ f =
      fun t x ↦ f t (x t, x (t - τ₁ t), x (t - τ₂ t)) := by
  rfl

/-- Pointwise evaluation of `FractionalDelayDifferential.twoDelayNonlinearField`. -/
@[simp, grind =]
theorem twoDelayNonlinearField_apply (τ₁ τ₂ : ℝ → ℝ) (f : ℝ → ℝ × ℝ × ℝ → ℝ)
    (t : ℝ) (x : ℝ → ℝ) :
    twoDelayNonlinearField τ₁ τ₂ f t x = f t (x t, x (t - τ₁ t), x (t - τ₂ t)) := by
  rfl

private lemma twoDelay_mem_Icc {r t : ℝ} (ht : 0 ≤ t) {τ : ℝ → ℝ}
    (hτ_nn : ∀ s ≥ 0, 0 ≤ τ s) (hτ_le : ∀ s ≥ 0, τ s ≤ s + r) :
    t - τ t ∈ Icc (-r) t :=
  ⟨by linarith [hτ_le t ht], by linarith [hτ_nn t ht]⟩

private lemma isContinuousCausalField_twoDelayNonlinearField
    {r : ℝ} {τ₁ τ₂ : ℝ → ℝ} {f : ℝ → ℝ × ℝ × ℝ → ℝ}
    (hr : 0 ≤ r)
    (hτ₁_cont : ContinuousOn τ₁ (Ici 0)) (hτ₁_nn : ∀ t ≥ 0, 0 ≤ τ₁ t)
    (hτ₁_le : ∀ t ≥ 0, τ₁ t ≤ t + r)
    (hτ₂_cont : ContinuousOn τ₂ (Ici 0)) (hτ₂_nn : ∀ t ≥ 0, 0 ≤ τ₂ t)
    (hτ₂_le : ∀ t ≥ 0, τ₂ t ≤ t + r)
    (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ)) :
    IsContinuousCausalField r (twoDelayNonlinearField τ₁ τ₂ f) := by
  refine (isContinuousCausalField_iff _ _).mpr
    ⟨(isCausalField_iff _ _).mpr fun t ht x y hxy ↦ ?_, fun T x _ hx ↦ ?_⟩
  · simp only [twoDelayNonlinearField_apply, hxy ⟨by linarith, le_rfl⟩,
      hxy (twoDelay_mem_Icc ht hτ₁_nn hτ₁_le), hxy (twoDelay_mem_Icc ht hτ₂_nn hτ₂_le)]
  · have hx0 : ContinuousOn x (Icc 0 T) := hx.mono (Icc_subset_Icc_left (neg_nonpos.mpr hr))
    have hx1 : ContinuousOn (fun t ↦ x (t - τ₁ t)) (Icc 0 T) :=
      hx.comp (continuousOn_id.sub (hτ₁_cont.mono Icc_subset_Ici_self))
        fun t ht ↦ ⟨(twoDelay_mem_Icc ht.1 hτ₁_nn hτ₁_le).1,
          (twoDelay_mem_Icc ht.1 hτ₁_nn hτ₁_le).2.trans ht.2⟩
    have hx2 : ContinuousOn (fun t ↦ x (t - τ₂ t)) (Icc 0 T) :=
      hx.comp (continuousOn_id.sub (hτ₂_cont.mono Icc_subset_Ici_self))
        fun t ht ↦ ⟨(twoDelay_mem_Icc ht.1 hτ₂_nn hτ₂_le).1,
          (twoDelay_mem_Icc ht.1 hτ₂_nn hτ₂_le).2.trans ht.2⟩
    exact hf_cont.comp (continuousOn_id.prodMk (hx0.prodMk (hx1.prodMk hx2)))
      fun t ht ↦ ⟨ht.1, mem_univ _⟩

/-- A scalar two-delay nonlinear field with continuous bounded delays and locally Lipschitz
nonlinearity on bounded sets is an `IsLocallyLipschitzCausalField`. -/
theorem isLocallyLipschitzCausalField_twoDelayNonlinearField
    {r : ℝ} {τ₁ τ₂ : ℝ → ℝ} {f : ℝ → ℝ × ℝ × ℝ → ℝ}
    (hr : 0 ≤ r)
    (hτ₁_cont : ContinuousOn τ₁ (Ici 0)) (hτ₁_nn : ∀ t ≥ 0, 0 ≤ τ₁ t)
    (hτ₁_le : ∀ t ≥ 0, τ₁ t ≤ t + r)
    (hτ₂_cont : ContinuousOn τ₂ (Ici 0)) (hτ₂_nn : ∀ t ≥ 0, 0 ≤ τ₂ t)
    (hτ₂_le : ∀ t ≥ 0, τ₂ t ≤ t + r)
    (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hf_lip : ∀ T ≥ 0, ∀ R ≥ 0, ∃ L ≥ 0, ∀ t ∈ Icc 0 T, ∀ u v : ℝ × ℝ × ℝ,
      ‖u‖ ≤ R → ‖v‖ ≤ R → ‖f t u - f t v‖ ≤ L * ‖u - v‖) :
    IsLocallyLipschitzCausalField r (twoDelayNonlinearField τ₁ τ₂ f) := by
  refine (isLocallyLipschitzCausalField_iff _ _).mpr
    ⟨isContinuousCausalField_twoDelayNonlinearField hr hτ₁_cont hτ₁_nn hτ₁_le
      hτ₂_cont hτ₂_nn hτ₂_le hf_cont, fun T hT R hR ↦ ?_⟩
  obtain ⟨L, hL, hlip⟩ := hf_lip T hT R hR
  refine ⟨L, hL, fun t ht x y _ _ hxR hyR d _ hxy ↦ ?_⟩
  have ht0 : t ∈ Icc (-r) t := ⟨by linarith [ht.1], le_rfl⟩
  have ht1 := twoDelay_mem_Icc ht.1 hτ₁_nn hτ₁_le
  have ht2 := twoDelay_mem_Icc ht.1 hτ₂_nn hτ₂_le
  have hsub : Icc (-r) t ⊆ Icc (-r) T := Icc_subset_Icc_right ht.2
  have huR : ‖(x t, x (t - τ₁ t), x (t - τ₂ t))‖ ≤ R :=
    max_le (hxR t (hsub ht0)) (max_le (hxR _ (hsub ht1)) (hxR _ (hsub ht2)))
  have hvR : ‖(y t, y (t - τ₁ t), y (t - τ₂ t))‖ ≤ R :=
    max_le (hyR t (hsub ht0)) (max_le (hyR _ (hsub ht1)) (hyR _ (hsub ht2)))
  have huv_d : ‖(x t, x (t - τ₁ t), x (t - τ₂ t)) - (y t, y (t - τ₁ t), y (t - τ₂ t))‖ ≤ d :=
    max_le (hxy t ht0) (max_le (hxy _ ht1) (hxy _ ht2))
  exact (hlip t ht _ _ huR hvR).trans (mul_le_mul_of_nonneg_left huv_d hL)

/-- An autonomous scalar two-delay field whose nonlinearity $f : \mathbb{R} \times \mathbb{R}
\times \mathbb{R} \to \mathbb{R}$ is `LocallyLipschitzOn` every closed ball centered at the origin
is an `IsLocallyLipschitzCausalField`. -/
theorem isLocallyLipschitzCausalField_twoDelayNonlinearField_of_locallyLipschitzOn
    {r : ℝ} {τ₁ τ₂ : ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ}
    (hr : 0 ≤ r)
    (hτ₁_cont : ContinuousOn τ₁ (Ici 0)) (hτ₁_nn : ∀ t ≥ 0, 0 ≤ τ₁ t)
    (hτ₁_le : ∀ t ≥ 0, τ₁ t ≤ t + r)
    (hτ₂_cont : ContinuousOn τ₂ (Ici 0)) (hτ₂_nn : ∀ t ≥ 0, 0 ≤ τ₂ t)
    (hτ₂_le : ∀ t ≥ 0, τ₂ t ≤ t + r)
    (hf : ∀ R ≥ 0, LocallyLipschitzOn (closedBall 0 R) f) :
    IsLocallyLipschitzCausalField r (twoDelayNonlinearField τ₁ τ₂ (fun _ u ↦ f u)) := by
  have hf_cont : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun u ↦ ?_
    have hR : 0 ≤ ‖u‖ + 1 := by positivity
    have hmem : closedBall (0 : ℝ × ℝ × ℝ) (‖u‖ + 1) ∈ 𝓝 u := by
      refine mem_of_superset (ball_mem_nhds u zero_lt_one) fun w hw ↦ ?_
      rw [mem_closedBall_zero_iff]
      have hdist : ‖w - u‖ < 1 := by simpa [dist_eq_norm] using mem_ball.mp hw
      linarith [norm_le_norm_sub_add w u]
    exact (hf (‖u‖ + 1) hR).continuousOn.continuousAt hmem
  refine isLocallyLipschitzCausalField_twoDelayNonlinearField hr hτ₁_cont hτ₁_nn hτ₁_le
    hτ₂_cont hτ₂_nn hτ₂_le (hf_cont.comp continuous_snd).continuousOn fun _ _ R hR ↦ ?_
  obtain ⟨K, hK⟩ :=
    (hf R hR).exists_lipschitzOnWith_of_compact (isCompact_closedBall (0 : ℝ × ℝ × ℝ) R)
  refine ⟨K, K.coe_nonneg, fun _ _ u v huR hvR ↦ ?_⟩
  simpa only [dist_eq_norm] using
    hK.dist_le_mul u (mem_closedBall_zero_iff.mpr huR) v (mem_closedBall_zero_iff.mpr hvR)

/-- An autonomous scalar two-delay field whose nonlinearity $f : \mathbb{R} \times \mathbb{R}
\times \mathbb{R} \to \mathbb{R}$ is `LocallyLipschitz` is an `IsLocallyLipschitzCausalField`. -/
theorem isLocallyLipschitzCausalField_twoDelayNonlinearField_of_locallyLipschitz
    {r : ℝ} {τ₁ τ₂ : ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ}
    (hr : 0 ≤ r)
    (hτ₁_cont : ContinuousOn τ₁ (Ici 0)) (hτ₁_nn : ∀ t ≥ 0, 0 ≤ τ₁ t)
    (hτ₁_le : ∀ t ≥ 0, τ₁ t ≤ t + r)
    (hτ₂_cont : ContinuousOn τ₂ (Ici 0)) (hτ₂_nn : ∀ t ≥ 0, 0 ≤ τ₂ t)
    (hτ₂_le : ∀ t ≥ 0, τ₂ t ≤ t + r)
    (hf : LocallyLipschitz f) :
    IsLocallyLipschitzCausalField r (twoDelayNonlinearField τ₁ τ₂ (fun _ u ↦ f u)) :=
  isLocallyLipschitzCausalField_twoDelayNonlinearField_of_locallyLipschitzOn
    hr hτ₁_cont hτ₁_nn hτ₁_le hτ₂_cont hτ₂_nn hτ₂_le fun _ _ ↦ hf.locallyLipschitzOn

/-- Autonomous scalar two-delay feedback field
$F(t, x) = a_0 x(t) + c_1 g_1(x(t - \tau_1(t))) + c_2 g_2(x(t - \tau_2(t)))$ with locally
Lipschitz scalar feedback nonlinearities $g_1, g_2 : \mathbb{R} \to \mathbb{R}$ is an
`IsLocallyLipschitzCausalField`. -/
theorem isLocallyLipschitzCausalField_autonomous_twoDelay
    {r a₀ c₁ c₂ : ℝ} {τ₁ τ₂ g₁ g₂ : ℝ → ℝ}
    (hr : 0 ≤ r)
    (hτ₁_cont : ContinuousOn τ₁ (Ici 0)) (hτ₁_nn : ∀ t ≥ 0, 0 ≤ τ₁ t)
    (hτ₁_le : ∀ t ≥ 0, τ₁ t ≤ t + r)
    (hτ₂_cont : ContinuousOn τ₂ (Ici 0)) (hτ₂_nn : ∀ t ≥ 0, 0 ≤ τ₂ t)
    (hτ₂_le : ∀ t ≥ 0, τ₂ t ≤ t + r)
    (hg₁ : LocallyLipschitz g₁) (hg₂ : LocallyLipschitz g₂) :
    IsLocallyLipschitzCausalField r
      (twoDelayNonlinearField τ₁ τ₂
        (fun _ u ↦ a₀ * u.1 + c₁ * g₁ u.2.1 + c₂ * g₂ u.2.2)) := by
  refine isLocallyLipschitzCausalField_twoDelayNonlinearField_of_locallyLipschitz
    hr hτ₁_cont hτ₁_nn hτ₁_le hτ₂_cont hτ₂_nn hτ₂_le ?_
  have hmul : ∀ c : ℝ, LocallyLipschitz (fun s : ℝ ↦ c * s) := fun c ↦
    (LipschitzWith.of_dist_le' (K := |c|) fun x y ↦ by
      simp [dist_eq_norm, ← mul_sub]).locallyLipschitz
  have hproj0 : LocallyLipschitz (fun u : ℝ × ℝ × ℝ ↦ u.1) :=
    (LipschitzWith.mk_one fun _ _ ↦ le_max_left _ _).locallyLipschitz
  have hproj1 : LocallyLipschitz (fun u : ℝ × ℝ × ℝ ↦ u.2.1) :=
    (LipschitzWith.mk_one fun _ _ ↦
      (le_max_left _ _).trans (le_max_right _ _)).locallyLipschitz
  have hproj2 : LocallyLipschitz (fun u : ℝ × ℝ × ℝ ↦ u.2.2) :=
    (LipschitzWith.mk_one fun _ _ ↦
      (le_max_right _ _).trans (le_max_right _ _)).locallyLipschitz
  have h0 : LocallyLipschitz (fun u : ℝ × ℝ × ℝ ↦ a₀ * u.1) := (hmul a₀).comp hproj0
  have h1 : LocallyLipschitz (fun u : ℝ × ℝ × ℝ ↦ c₁ * g₁ u.2.1) :=
    (hmul c₁).comp (hg₁.comp hproj1)
  have h2 : LocallyLipschitz (fun u : ℝ × ℝ × ℝ ↦ c₂ * g₂ u.2.2) :=
    (hmul c₂).comp (hg₂.comp hproj2)
  exact (h0.add h1).add h2

/-- A scalar two-delay nonlinear field whose nonlinearity $f(t, \cdot)$ is uniformly
`LipschitzWith K` for $t \ge 0$ is an `IsGloballyLipschitzCausalField`. -/
theorem isGloballyLipschitzCausalField_twoDelayNonlinearField_of_lipschitzWith
    {r : ℝ} {τ₁ τ₂ : ℝ → ℝ} {f : ℝ → ℝ × ℝ × ℝ → ℝ}
    (hr : 0 ≤ r)
    (hτ₁_cont : ContinuousOn τ₁ (Ici 0)) (hτ₁_nn : ∀ t ≥ 0, 0 ≤ τ₁ t)
    (hτ₁_le : ∀ t ≥ 0, τ₁ t ≤ t + r)
    (hτ₂_cont : ContinuousOn τ₂ (Ici 0)) (hτ₂_nn : ∀ t ≥ 0, 0 ≤ τ₂ t)
    (hτ₂_le : ∀ t ≥ 0, τ₂ t ≤ t + r)
    (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    {K : ℝ≥0} (hf_lip : ∀ t ≥ 0, LipschitzWith K (f t)) :
    IsGloballyLipschitzCausalField r (twoDelayNonlinearField τ₁ τ₂ f) := by
  refine (isGloballyLipschitzCausalField_iff _ _).mpr
    ⟨isContinuousCausalField_twoDelayNonlinearField hr hτ₁_cont hτ₁_nn hτ₁_le
      hτ₂_cont hτ₂_nn hτ₂_le hf_cont, K, K.coe_nonneg, fun t ht x y d _ hxy ↦ ?_⟩
  let ux : ℝ × ℝ × ℝ := (x t, x (t - τ₁ t), x (t - τ₂ t))
  let uy : ℝ × ℝ × ℝ := (y t, y (t - τ₁ t), y (t - τ₂ t))
  have huv_d : dist ux uy ≤ d := by
    rw [dist_eq_norm]
    exact max_le (hxy t ⟨by linarith, le_rfl⟩)
      (max_le (hxy _ (twoDelay_mem_Icc ht hτ₁_nn hτ₁_le))
        (hxy _ (twoDelay_mem_Icc ht hτ₂_nn hτ₂_le)))
  rw [twoDelayNonlinearField_apply, twoDelayNonlinearField_apply, ← dist_eq_norm]
  exact ((hf_lip t ht).dist_le_mul ux uy).trans (mul_le_mul_of_nonneg_left huv_d K.coe_nonneg)

end NonlinearTwoDelay

/-! ### 2. Scalar Nonautonomous Affine-Linear Two-Delay Fields -/

section LinearTwoDelay

/-- Scalar two-delay nonautonomous affine-linear vector field
$F(t, x) = a_0(t) x(t) + a_1(t) x(t - \tau_1(t)) + a_2(t) x(t - \tau_2(t)) + g(t)$. -/
def twoDelayLinearField (a₀ a₁ a₂ g τ₁ τ₂ : ℝ → ℝ) (t : ℝ) (x : ℝ → ℝ) : ℝ :=
  a₀ t * x t + a₁ t * x (t - τ₁ t) + a₂ t * x (t - τ₂ t) + g t

/-- Definitional unfolding of `FractionalDelayDifferential.twoDelayLinearField`. -/
lemma twoDelayLinearField_def (a₀ a₁ a₂ g τ₁ τ₂ : ℝ → ℝ) :
    twoDelayLinearField a₀ a₁ a₂ g τ₁ τ₂ =
      fun t x ↦ a₀ t * x t + a₁ t * x (t - τ₁ t) + a₂ t * x (t - τ₂ t) + g t := by
  rfl

/-- Pointwise evaluation of `FractionalDelayDifferential.twoDelayLinearField`. -/
@[simp, grind =]
theorem twoDelayLinearField_apply (a₀ a₁ a₂ g τ₁ τ₂ : ℝ → ℝ) (t : ℝ) (x : ℝ → ℝ) :
    twoDelayLinearField a₀ a₁ a₂ g τ₁ τ₂ t x =
      a₀ t * x t + a₁ t * x (t - τ₁ t) + a₂ t * x (t - τ₂ t) + g t := by
  rfl

/-- A scalar two-delay linear field with continuous bounded coefficients on $[0, \infty)$ is an
`IsGloballyLipschitzCausalField`. -/
theorem isGloballyLipschitzCausalField_twoDelayLinearField
    {r M₀ M₁ M₂ : ℝ} {a₀ a₁ a₂ g τ₁ τ₂ : ℝ → ℝ}
    (hr : 0 ≤ r)
    (ha₀_cont : ContinuousOn a₀ (Ici 0)) (ha₀_bd : ∀ t ≥ 0, |a₀ t| ≤ M₀)
    (ha₁_cont : ContinuousOn a₁ (Ici 0)) (ha₁_bd : ∀ t ≥ 0, |a₁ t| ≤ M₁)
    (ha₂_cont : ContinuousOn a₂ (Ici 0)) (ha₂_bd : ∀ t ≥ 0, |a₂ t| ≤ M₂)
    (hg_cont : ContinuousOn g (Ici 0))
    (hτ₁_cont : ContinuousOn τ₁ (Ici 0)) (hτ₁_nn : ∀ t ≥ 0, 0 ≤ τ₁ t)
    (hτ₁_le : ∀ t ≥ 0, τ₁ t ≤ t + r)
    (hτ₂_cont : ContinuousOn τ₂ (Ici 0)) (hτ₂_nn : ∀ t ≥ 0, 0 ≤ τ₂ t)
    (hτ₂_le : ∀ t ≥ 0, τ₂ t ≤ t + r) :
    IsGloballyLipschitzCausalField r (twoDelayLinearField a₀ a₁ a₂ g τ₁ τ₂) := by
  let f : ℝ → ℝ × ℝ × ℝ → ℝ := fun t u ↦ a₀ t * u.1 + a₁ t * u.2.1 + a₂ t * u.2.2 + g t
  have hf_eq : twoDelayLinearField a₀ a₁ a₂ g τ₁ τ₂ = twoDelayNonlinearField τ₁ τ₂ f := rfl
  rw [hf_eq]
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (ha₀_bd 0 le_rfl)
  have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans (ha₁_bd 0 le_rfl)
  have hM₂ : 0 ≤ M₂ := (abs_nonneg _).trans (ha₂_bd 0 le_rfl)
  let K : ℝ≥0 := ⟨M₀ + M₁ + M₂, by positivity⟩
  have hmaps : MapsTo (Prod.fst : ℝ × ℝ × ℝ × ℝ → ℝ) (Ici 0 ×ˢ univ) (Ici 0) :=
    fun _ h ↦ h.1
  refine isGloballyLipschitzCausalField_twoDelayNonlinearField_of_lipschitzWith hr
    hτ₁_cont hτ₁_nn hτ₁_le hτ₂_cont hτ₂_nn hτ₂_le ?_ (K := K) fun t ht ↦ ?_
  · have ha₀ : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ a₀ p.1 * p.2.1) (Ici 0 ×ˢ univ) :=
      (ha₀_cont.comp continuousOn_fst hmaps).mul
        (continuous_fst.comp continuous_snd).continuousOn
    have ha₁ : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ a₁ p.1 * p.2.2.1) (Ici 0 ×ˢ univ) :=
      (ha₁_cont.comp continuousOn_fst hmaps).mul
        (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousOn
    have ha₂ : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ a₂ p.1 * p.2.2.2) (Ici 0 ×ˢ univ) :=
      (ha₂_cont.comp continuousOn_fst hmaps).mul
        (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousOn
    exact ((ha₀.add ha₁).add ha₂).add (hg_cont.comp continuousOn_fst hmaps)
  · refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [dist_eq_norm, Real.norm_eq_abs]
    have hdiff : f t u - f t v =
        a₀ t * (u.1 - v.1) + a₁ t * (u.2.1 - v.2.1) + a₂ t * (u.2.2 - v.2.2) := by
      dsimp only [f]; ring
    have h1 : |u.1 - v.1| ≤ dist u v := le_max_left _ _
    have h2 : |u.2.1 - v.2.1| ≤ dist u v := (le_max_left _ _).trans (le_max_right _ _)
    have h3 : |u.2.2 - v.2.2| ≤ dist u v := (le_max_right _ _).trans (le_max_right _ _)
    have habs : |f t u - f t v| ≤
        |a₀ t| * |u.1 - v.1| + |a₁ t| * |u.2.1 - v.2.1| + |a₂ t| * |u.2.2 - v.2.2| := by
      rw [hdiff]
      calc |a₀ t * (u.1 - v.1) + a₁ t * (u.2.1 - v.2.1) + a₂ t * (u.2.2 - v.2.2)|
          ≤ |a₀ t * (u.1 - v.1)| + |a₁ t * (u.2.1 - v.2.1)| + |a₂ t * (u.2.2 - v.2.2)| := by
            linarith [abs_add_le (a₀ t * (u.1 - v.1) + a₁ t * (u.2.1 - v.2.1))
                (a₂ t * (u.2.2 - v.2.2)),
              abs_add_le (a₀ t * (u.1 - v.1)) (a₁ t * (u.2.1 - v.2.1))]
        _ = |a₀ t| * |u.1 - v.1| + |a₁ t| * |u.2.1 - v.2.1| + |a₂ t| * |u.2.2 - v.2.2| := by
            simp only [abs_mul]
    calc |f t u - f t v|
        ≤ |a₀ t| * |u.1 - v.1| + |a₁ t| * |u.2.1 - v.2.1| + |a₂ t| * |u.2.2 - v.2.2| := habs
      _ ≤ M₀ * dist u v + M₁ * dist u v + M₂ * dist u v := by
          gcongr <;> [exact ha₀_bd t ht; exact ha₁_bd t ht; exact ha₂_bd t ht]
      _ = (K : ℝ) * dist u v := by change _ = (M₀ + M₁ + M₂) * dist u v; ring

end LinearTwoDelay

/-! ### 3. Fractional-Order, Delayed Exponential, and Finite-Time Blow-Up Witnesses -/

section ConcreteWitnesses

/-- Fractional-order Caputo derivative evaluation ($0 < \alpha < 1$):
$({}^C D_{0^+}^\alpha s_+^\alpha)(t) = \Gamma(\alpha + 1)$ for all $t > 0$. -/
theorem hasCaputoDerivAt_rpow_pos {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    HasCaputoDerivAt α 0 (fun s : ℝ ↦ if s ≤ 0 then 0 else s ^ α) (Real.Gamma (α + 1)) t := by
  rw [hasCaputoDerivAt_of_ne_one_iff hα1.ne]
  have hev : MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
      (fun s : ℝ ↦ (if s ≤ 0 then (0 : ℝ) else s ^ α) -
        if (0 : ℝ) ≤ 0 then 0 else 0 ^ α) =ᶠ[𝓝 t]
      fun y : ℝ ↦ Real.Gamma (α + 1) * y := by
    filter_upwards [Ioi_mem_nhds ht] with y hy
    have hcongr : MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
        (fun s : ℝ ↦ (if s ≤ 0 then (0 : ℝ) else s ^ α) -
          if (0 : ℝ) ≤ 0 then 0 else 0 ^ α) y =
        MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (fun s : ℝ ↦ (s - 0) ^ α) y :=
      MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ by simp [not_le.mpr hs.1]
    rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_sub_rpow (by linarith) (by linarith)
        (mem_Ioi.mp hy),
      show 1 - α + α + 1 = (1 : ℝ) + 1 by ring, show 1 - α + α = 1 by ring,
      Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, div_one, sub_zero, Real.rpow_one]
  exact (((hasDerivAt_id t).const_mul (Real.Gamma (α + 1))).congr_deriv
    (mul_one _)).congr_of_eventuallyEq (hev.trans (Filter.Eventually.of_forall fun _ ↦ rfl))

/-- Global exponential solution witness for a genuine delayed differential equation:
$x(t) = e^t$ solves $x'(t) = e\,x(t - 1)$ on $[-1, \infty)$ with history $\varphi(t) = e^t$. -/
theorem isGlobalFracDelaySol_exp_delay :
    IsGlobalFracDelaySol 1 1
      (twoDelayLinearField (fun _ ↦ 0) (fun _ ↦ Real.exp 1) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ 1) (fun _ ↦ 0))
      Real.exp Real.exp := by
  refine (isGlobalFracDelaySol_iff _ _ _ _ _).mpr
    ⟨Real.continuous_exp.continuousOn, fun _ _ ↦ rfl, fun t _ ↦ ?_⟩
  rw [hasCaputoDerivAt_one_iff]
  have hval : twoDelayLinearField (fun _ ↦ 0) (fun _ ↦ Real.exp 1) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ 1) (fun _ ↦ 0) t Real.exp = Real.exp t := by
    simp only [twoDelayLinearField_apply, zero_mul, zero_add, add_zero]
    rw [← Real.exp_add, add_sub_cancel]
  rw [hval]
  exact Real.hasDerivAt_exp t

/-- Quadratic scalar nonlinearity $F(t, x) = x(t)^2$ exhibiting finite-time blow-up. -/
def blowupQuadField : ℝ → (ℝ → ℝ) → ℝ :=
  twoDelayNonlinearField (fun _ ↦ 0) (fun _ ↦ 0) (fun _ u ↦ u.1 ^ 2)

/-- Definitional unfolding of `FractionalDelayDifferential.blowupQuadField`. -/
lemma blowupQuadField_def :
    blowupQuadField =
      twoDelayNonlinearField (fun _ ↦ 0) (fun _ ↦ 0) (fun _ u ↦ u.1 ^ 2) := by
  rfl

/-- Pointwise evaluation of `FractionalDelayDifferential.blowupQuadField`. -/
@[simp, grind =]
theorem blowupQuadField_apply (t : ℝ) (x : ℝ → ℝ) :
    blowupQuadField t x = x t ^ 2 := by
  rfl

/-- `blowupQuadField` is a locally Lipschitz causal field with delay horizon $r = 0$. -/
theorem isLocallyLipschitzCausalField_blowupQuadField :
    IsLocallyLipschitzCausalField 0 blowupQuadField := by
  refine isLocallyLipschitzCausalField_twoDelayNonlinearField le_rfl
    continuousOn_const (fun _ _ ↦ le_rfl) (fun t ht ↦ by linarith)
    continuousOn_const (fun _ _ ↦ le_rfl) (fun t ht ↦ by linarith)
    ((continuous_fst.comp continuous_snd).pow 2).continuousOn
    fun _ _ R _ ↦ ⟨2 * R, by positivity, fun _ _ u v huR hvR ↦ ?_⟩
  rw [Real.norm_eq_abs, show u.1 ^ 2 - v.1 ^ 2 = (u.1 + v.1) * (u.1 - v.1) by ring, abs_mul]
  have hu1 : |u.1| ≤ R := le_max_left _ _ |>.trans huR
  have hv1 : |v.1| ≤ R := le_max_left _ _ |>.trans hvR
  have huv1 : |u.1 - v.1| ≤ ‖u - v‖ := le_max_left _ _
  calc |u.1 + v.1| * |u.1 - v.1|
      ≤ (|u.1| + |v.1|) * |u.1 - v.1| :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) (abs_nonneg _)
    _ ≤ (R + R) * ‖u - v‖ :=
        mul_le_mul (add_le_add hu1 hv1) huv1 (abs_nonneg _) (by positivity)
    _ = 2 * R * ‖u - v‖ := by ring

/-- Finite-time blow-up witness for $D^1 x = x^2$, $x(0) = 1$: the maximal solution has
lifespan $T_{\max} = 1$, equals $(1 - t)^{-1}$ on $[0, 1)$, and no global solution exists. -/
theorem exists_maximal_isFracDelaySol_blowupQuad :
    ∃ x : ℝ → ℝ,
      (∀ t ∈ Icc (0 : ℝ) 0, x t = 1) ∧
      (∀ T : ℝ, 0 ≤ T → (T : WithTop ℝ) < (1 : WithTop ℝ) →
        IsFracDelaySolOn 1 0 blowupQuadField (fun _ ↦ 1) T x) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, x t = (1 - t)⁻¹) ∧
      ¬ ∃ x_glob : ℝ → ℝ, IsGlobalFracDelaySol 1 0 blowupQuadField (fun _ ↦ 1) x_glob := by
  obtain ⟨Tmax, x, hTmax_pos, hx_init, hx_sol, hx_uniq, _⟩ :=
    exists_maximal_isFracDelaySol zero_lt_one le_rfl le_rfl
      isLocallyLipschitzCausalField_blowupQuadField (continuousOn_const (c := (1 : ℝ)))
  let y : ℝ → ℝ := fun t ↦ (1 - t)⁻¹
  have hy_sol :
      ∀ T : ℝ, 0 ≤ T → T < 1 → IsFracDelaySolOn 1 0 blowupQuadField (fun _ ↦ 1) T y := by
    intro T _ hT1
    refine (isFracDelaySolOn_iff _ _ _ _ _ _).mpr
      ⟨ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id) fun t ht ↦ by
          linarith [ht.2, hT1],
        fun t ht ↦ by have ht0 : t = 0 := le_antisymm ht.2 (by linarith [ht.1]); simp [y, ht0],
        fun t ht ↦ ?_⟩
    rw [hasCaputoDerivAt_one_iff]
    have hne : 1 - t ≠ 0 := by linarith [ht.2, hT1]
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - s) (-1) t :=
      (hasDerivAt_id t).const_sub (1 : ℝ)
    have hinv : HasDerivAt y (y t ^ 2) t :=
      (h1.inv hne).congr_deriv (by dsimp only [y]; field_simp)
    simpa only [blowupQuadField_apply] using hinv
  have hTmax_eq : Tmax = (1 : WithTop ℝ) := by
    refine le_antisymm ?_ ?_
    · by_contra! hlt
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hx_sol 1 zero_le_one hlt).continuousOn
      have hM_nn : 0 ≤ M := (norm_nonneg (x 0)).trans (hM 0 ⟨by norm_num, zero_le_one⟩)
      let t₀ : ℝ := 1 - (2 * (M + 1))⁻¹
      have ht₀_pos : 0 < t₀ := by
        have hlt1 : (2 * (M + 1))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        dsimp only [t₀]; linarith
      have ht₀_lt : t₀ < 1 := sub_lt_self 1 (inv_pos.mpr (by linarith))
      have hxt₀ : x t₀ = (1 - t₀)⁻¹ :=
        ((hx_uniq t₀ y ht₀_pos.le (hy_sol t₀ ht₀_pos.le ht₀_lt)).2 ⟨by linarith, le_rfl⟩).symm
      have hle_M : |x t₀| ≤ M := by
        simpa only [Real.norm_eq_abs] using hM t₀ ⟨by linarith [ht₀_pos], ht₀_lt.le⟩
      have hval : |x t₀| = 2 * (M + 1) := by
        rw [hxt₀, show 1 - t₀ = (2 * (M + 1))⁻¹ by ring, inv_inv, abs_of_pos (by linarith)]
      linarith
    · by_contra! hlt
      obtain ⟨T, hT_eq⟩ := WithTop.ne_top_iff_exists.mp hlt.ne_top
      have hT_pos : 0 < T := WithTop.coe_lt_coe.mp (hT_eq ▸ hTmax_pos)
      have hT1 : T < 1 := WithTop.coe_lt_coe.mp (hT_eq.symm ▸ hlt)
      have hlt_self := (hx_uniq T y hT_pos.le (hy_sol T hT_pos.le hT1)).1
      rw [hT_eq] at hlt_self
      exact lt_irrefl Tmax hlt_self
  refine ⟨x, by simpa using hx_init, fun T hT hT1 ↦ hx_sol T hT (hTmax_eq ▸ hT1),
    fun t ht ↦ ((hx_uniq t y ht.1 (hy_sol t ht.1 ht.2)).2 ⟨by linarith [ht.1], le_rfl⟩).symm,
    ?_⟩
  rintro ⟨x_glob, hx_glob⟩
  have hlt := (hx_uniq 1 x_glob zero_le_one (hx_glob.isFracDelaySolOn 1)).1
  rw [hTmax_eq] at hlt
  exact lt_irrefl (1 : WithTop ℝ) hlt

end ConcreteWitnesses

end FractionalDelayDifferential
