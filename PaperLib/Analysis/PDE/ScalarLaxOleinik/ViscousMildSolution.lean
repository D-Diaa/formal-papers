module

public import TauCeti.Analysis.PDE.HeatKernel.Basic
public import TauCeti.Analysis.PDE.HeatKernel.Derivatives
public import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
public import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
public import TauCeti.Analysis.PDE.HeatKernel.Semigroup
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Global Mild Solutions of 1D Viscous Scalar Conservation Laws

This module constructs global mild (Duhamel) solutions of the unit-viscosity one-dimensional
scalar conservation law `∂_t u + ∂_x (g (u)) = ∂_{xx} u`, `u(0, ·) = u₀`, for globally bounded
Lipschitz fluxes `g : ℝ → ℝ` and essentially bounded initial data `u₀ ∈ L^∞(ℝ)`.

## Main definitions and results

* `PaperLib.ConservationLaw.fluxBumpTrunc`: smooth compactly supported truncation of a `C^3` flux
  agreeing with the original flux on `[-(M + 1), M + 1]`.
* `PaperLib.ConservationLaw.heatDerivConv`: spatial convolution with the spatial derivative of the
  1D heat kernel, together with its `L^1` kernel bound, Lipschitz estimate, and identity
  with `deriv (heatKernel t ⋆ g)`.
* `PaperLib.ConservationLaw.tendsto_eLpNorm_heatKernel_conv_zero`: `L^1_loc` convergence of
  `heatKernel t ⋆ u₀` to `u₀` as `t → 0⁺` for `u₀ ∈ L^∞(ℝ)`.
* `PaperLib.ConservationLaw.IsMildViscousSol`: mild Duhamel solution predicate on `(0, ∞) × ℝ`.
* `PaperLib.ConservationLaw.exists_unique_isMildViscousSol`: global existence and uniqueness on
  `(0, ∞) × ℝ` via an exponentially weighted Banach contraction argument.
* `PaperLib.ConservationLaw.isMildViscousSol_tendsto_zero`: `L^1_loc` convergence of mild solutions
  to the initial datum as `t → 0⁺`.
* `PaperLib.ConservationLaw.isMildViscousSol_restart`: semigroup restart identity at positive times.
* `PaperLib.ConservationLaw.isMildViscousSol_continuousOn_Icc_of_uniformContinuous`: continuity up
  to
  `t = 0` for bounded uniformly continuous initial data.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Real
open scoped Convolution NNReal ENNReal

namespace PaperLib.ConservationLaw

/-! ### Smooth compactly supported flux truncation -/

private def fluxBump (M : ℝ) (hM : 0 ≤ M) : ContDiffBump (0 : ℝ) :=
  ⟨M + 1, M + 2, by linarith, by linarith⟩

/-- Smooth compactly supported truncation of a flux `f : ℝ → ℝ` agreeing with `f` on
`[-(M + 1), M + 1]` and vanishing outside `(-(M + 2), M + 2)`. -/
def fluxBumpTrunc (M : ℝ) (hM : 0 ≤ M) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  (fluxBump M hM : ℝ → ℝ) s * f s

/-- The truncated flux agrees with `f` on `[-(M + 1), M + 1]`. -/
theorem fluxBumpTrunc_eq_of_abs_le {M : ℝ} (hM : 0 ≤ M) (f : ℝ → ℝ) {s : ℝ}
    (hs : |s| ≤ M + 1) :
    fluxBumpTrunc M hM f s = f s := by
  have hmem : s ∈ Metric.closedBall (0 : ℝ) (fluxBump M hM).rIn := by
    simpa [Metric.mem_closedBall, dist_zero_right, fluxBump] using hs
  simp [fluxBumpTrunc, (fluxBump M hM).one_of_mem_closedBall hmem]

/-- Smoothness of the truncated flux for any `C^3` flux. -/
theorem contDiff_fluxBumpTrunc {M : ℝ} (hM : 0 ≤ M) {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) :
    ContDiff ℝ 3 (fluxBumpTrunc M hM f) :=
  ((fluxBump M hM).contDiff (n := 3)).mul hf

/-- The truncated flux has compact support. -/
theorem hasCompactSupport_fluxBumpTrunc {M : ℝ} (hM : 0 ≤ M) (f : ℝ → ℝ) :
    HasCompactSupport (fluxBumpTrunc M hM f) :=
  (fluxBump M hM).hasCompactSupport.mul_right

private lemma exists_nonneg_abs_bound_of_compactSupport {h : ℝ → ℝ}
    (hcont : Continuous h) (hsupp : HasCompactSupport h) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ, |h s| ≤ B := by
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hcont
  exact ⟨max C 0, le_max_right _ _, fun s ↦ (hC s).trans (le_max_left _ _)⟩

/-- Global uniform `C^3` bounds and Lipschitz constant for the truncated flux. -/
theorem exists_bounds_fluxBumpTrunc {M : ℝ} (hM : 0 ≤ M) {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) :
    ∃ (B₀ B₁ B₂ B₃ : ℝ), 0 ≤ B₀ ∧ ∃ (hB₁ : 0 ≤ B₁), 0 ≤ B₂ ∧ 0 ≤ B₃ ∧
      (∀ s : ℝ,
        |fluxBumpTrunc M hM f s| ≤ B₀ ∧
        |deriv (fluxBumpTrunc M hM f) s| ≤ B₁ ∧
        |deriv (deriv (fluxBumpTrunc M hM f)) s| ≤ B₂ ∧
        |deriv (deriv (deriv (fluxBumpTrunc M hM f))) s| ≤ B₃) ∧
      LipschitzWith ⟨B₁, hB₁⟩ (fluxBumpTrunc M hM f) := by
  set g := fluxBumpTrunc M hM f
  have hg3 : ContDiff ℝ 3 g := contDiff_fluxBumpTrunc hM hf
  have hg2 : ContDiff ℝ 2 (deriv g) := hg3.deriv'
  have hg1 : ContDiff ℝ 1 (deriv (deriv g)) := hg2.deriv'
  have hg0 : ContDiff ℝ 0 (deriv (deriv (deriv g))) := hg1.deriv'
  have hsupp0 : HasCompactSupport g := hasCompactSupport_fluxBumpTrunc hM f
  obtain ⟨B₀, hB₀, h0⟩ := exists_nonneg_abs_bound_of_compactSupport hg3.continuous hsupp0
  obtain ⟨B₁, hB₁, h1⟩ := exists_nonneg_abs_bound_of_compactSupport hg2.continuous hsupp0.deriv
  obtain ⟨B₂, hB₂, h2⟩ :=
    exists_nonneg_abs_bound_of_compactSupport hg1.continuous hsupp0.deriv.deriv
  obtain ⟨B₃, hB₃, h3⟩ :=
    exists_nonneg_abs_bound_of_compactSupport hg0.continuous hsupp0.deriv.deriv.deriv
  exact ⟨B₀, B₁, B₂, B₃, hB₀, hB₁, hB₂, hB₃, fun s ↦ ⟨h0 s, h1 s, h2 s, h3 s⟩,
    lipschitzWith_of_nnNorm_deriv_le (hg3.differentiable (by norm_num))
      (fun s ↦ by exact_mod_cast h1 s)⟩

/-! ### 1D heat kernel derivative and convolution primitives -/

/-- Explicit 1D formula for the spatial derivative of the heat kernel. -/
theorem deriv_heatKernel_eq {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (TauCeti.heatKernel t : ℝ → ℝ) x = -(x / (2 * t)) * TauCeti.heatKernel t x := by
  have hfn : (TauCeti.heatKernel t : ℝ → ℝ) =
      fun y ↦ (4 * π * t) ^ (-(1 : ℝ) / 2) * Real.exp (-(y ^ 2) / (4 * t)) := by
    ext y; rw [TauCeti.heatKernel_apply]; simp [Module.finrank_self]
  rw [hfn]
  have h1 : HasDerivAt (fun y : ℝ ↦ -(y ^ 2) / (4 * t)) (-(x / (2 * t))) x := by
    have hsq : HasDerivAt (fun y : ℝ ↦ -(y ^ 2)) (-(2 * x)) x := by
      simpa [Pi.neg_def] using (hasDerivAt_pow 2 x).neg
    convert hsq.div_const (4 * t) using 1; field_simp [ht.ne']; ring
  rw [((h1.exp).const_mul ((4 * π * t) ^ (-(1 : ℝ) / 2))).deriv]; ring

private lemma continuous_deriv_heatKernel {t : ℝ} (ht : 0 < t) :
    Continuous (deriv (TauCeti.heatKernel t : ℝ → ℝ)) := by
  rw [show deriv (TauCeti.heatKernel t : ℝ → ℝ) =
      fun x ↦ -(x / (2 * t)) * TauCeti.heatKernel t x from funext (deriv_heatKernel_eq ht)]
  exact ((continuous_id.div_const (2 * t)).neg).mul
    (TauCeti.contDiff_heatKernel t (k := (0 : WithTop ℕ∞))).continuous

/-- The spatial derivative of the 1D heat kernel is integrable for `t > 0`. -/
theorem integrable_deriv_heatKernel {t : ℝ} (ht : 0 < t) :
    Integrable (deriv (TauCeti.heatKernel t : ℝ → ℝ)) := by
  have hdom := (TauCeti.integrable_norm_rpow_mul_heatKernel (E := ℝ) ht
    (by norm_num : (0 : ℝ) ≤ 1)).const_mul (2 * t)⁻¹
  refine hdom.mono' (continuous_deriv_heatKernel ht).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [deriv_heatKernel_eq ht, Real.norm_eq_abs, abs_mul, abs_neg, abs_div,
    abs_of_pos (by positivity : 0 < 2 * t), abs_of_pos (TauCeti.heatKernel_pos ht x)]
  simp only [Real.rpow_one, Real.norm_eq_abs]; rw [div_eq_inv_mul]; ring_nf; exact le_rfl

/-- `L^1` scaling bound for the spatial derivative of the 1D heat kernel. -/
theorem integral_abs_deriv_heatKernel_le :
    ∃ C > 0, ∀ t > 0,
      ∫ x : ℝ, |deriv (TauCeti.heatKernel t : ℝ → ℝ) x| ≤ C * t ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ :=
    TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_mul_rpow_le (E := ℝ) 1 (α := 0) le_rfl
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  have heq : (fun x : ℝ ↦ |deriv (TauCeti.heatKernel t : ℝ → ℝ) x|) =
      fun x : ℝ ↦ ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel t : ℝ → ℝ) x‖ * ‖x‖ ^ (0 : ℝ) := by
    ext x
    rw [Real.rpow_zero, mul_one, norm_iteratedFDeriv_one, ← norm_deriv_eq_norm_fderiv,
      Real.norm_eq_abs]
  rw [heq]; have h := hbound t ht
  rwa [show ((0 : ℝ) - (1 : ℕ)) / 2 = -(1 / 2 : ℝ) by norm_num] at h

/-- Spatial convolution with the spatial derivative of the 1D heat kernel. -/
def heatDerivConv (t : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, deriv (TauCeti.heatKernel t : ℝ → ℝ) (x - y) * g y

theorem heatDerivConv_def (t : ℝ) (g : ℝ → ℝ) :
    heatDerivConv t g = fun x ↦ ∫ y : ℝ, deriv (TauCeti.heatKernel t : ℝ → ℝ) (x - y) * g y := by
  rfl

@[simp]
theorem heatDerivConv_apply (t : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    heatDerivConv t g x = ∫ y : ℝ, deriv (TauCeti.heatKernel t : ℝ → ℝ) (x - y) * g y := by rfl

private lemma heatDerivConv_eq_integral_sub (t : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    heatDerivConv t g x = ∫ z : ℝ, deriv (TauCeti.heatKernel t : ℝ → ℝ) z * g (x - z) := by
  rw [heatDerivConv_apply, ← MeasureTheory.integral_sub_left_eq_self
    (fun y ↦ deriv (TauCeti.heatKernel t : ℝ → ℝ) (x - y) * g y) volume x]; simp

private lemma heatKernel_conv_eq_integral_sub (r : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    (TauCeti.heatKernel r ⋆ h) x = ∫ y : ℝ, TauCeti.heatKernel r (x - y) * h y := by
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← MeasureTheory.integral_sub_left_eq_self
    (fun y ↦ TauCeti.heatKernel r (x - y) * h y) volume x]; simp

private lemma integrable_kernel_sub_mul {K g : ℝ → ℝ} (hKc : Continuous K) (hKi : Integrable K)
    (hg : AEStronglyMeasurable g volume) {B : ℝ} (hB : ∀ᵐ y, |g y| ≤ B) (x : ℝ) :
    Integrable (fun y : ℝ ↦ K (x - y) * g y) := by
  have hdom : Integrable (fun y : ℝ ↦ |K (x - y)| * B) := by
    simpa [Real.norm_eq_abs] using (hKi.norm.comp_sub_left x).mul_const B
  refine hdom.mono' ((hKc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hg) ?_
  filter_upwards [hB] with y hy
  rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)

/-- Spatial differentiation commutes with 1D heat-kernel convolution for bounded measurable data. -/
theorem heatDerivConv_eq_deriv_heatConv {t : ℝ} (ht : 0 < t) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g volume) {B : ℝ} (hB : ∀ᵐ y, |g y| ≤ B) (x : ℝ) :
    deriv (TauCeti.heatKernel t ⋆ g) x = heatDerivConv t g x := by
  have hB' : ∀ᵐ y, ‖g y‖ ≤ B := by simpa only [Real.norm_eq_abs] using hB
  have hiter := TauCeti.iteratedFDeriv_heatKernel_convolution ht hg hB' 1 x
  have hint : Integrable (fun z : ℝ ↦
      (iteratedFDeriv ℝ 1 (TauCeti.heatKernel t : ℝ → ℝ) z).smulRight (g (x - z))) := by
    have hdom := (TauCeti.integrable_iteratedFDeriv_heatKernel (E := ℝ) ht 1).norm.mul_const B
    refine hdom.mono' ?_ ?_
    · have hcont := (TauCeti.contDiff_heatKernel (E := ℝ) t
        (k := (⊤ : WithTop ℕ∞))).continuous_iteratedFDeriv (m := 1) (by simp)
      have hmeas_g := hg.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
      have hsmul : Continuous
          (fun p : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ ℝ) ℝ × ℝ ↦ p.1.smulRight p.2) := by
        have hlin : Continuous (fun p : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ ℝ) ℝ × ℝ ↦
            p.2 • p.1) := continuous_snd.smul continuous_fst
        convert hlin using 1; funext ⟨m, c⟩; apply ContinuousMultilinearMap.ext; intro v
        simp [ContinuousMultilinearMap.smulRight_apply, mul_comm]
      exact hsmul.comp_aestronglyMeasurable (hcont.aestronglyMeasurable.prodMk hmeas_g)
    · filter_upwards [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hB']
        with z hz
      rw [ContinuousMultilinearMap.norm_smulRight]
      exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
  have hlhs : deriv (TauCeti.heatKernel t ⋆ g) x =
      iteratedFDeriv ℝ 1 (TauCeti.heatKernel t ⋆ g) x (fun _ ↦ (1 : ℝ)) := by
    rw [iteratedFDeriv_one_apply]; rfl
  rw [hlhs, hiter, ContinuousMultilinearMap.integral_apply hint, heatDerivConv_eq_integral_sub]
  congr 1; ext z; rw [ContinuousMultilinearMap.smulRight_apply, iteratedFDeriv_one_apply]; rfl

/-- Pointwise bound on `heatDerivConv t g` in terms of the `L^1` norm of `∂_x G_t`. -/
theorem abs_heatDerivConv_le {t : ℝ} (ht : 0 < t) {g : ℝ → ℝ}
    {B : ℝ} (hB : ∀ᵐ y, |g y| ≤ B) (x : ℝ) :
    |heatDerivConv t g x| ≤ (∫ z : ℝ, |deriv (TauCeti.heatKernel t : ℝ → ℝ) z|) * B := by
  have hB0 : 0 ≤ B := by obtain ⟨y, hy⟩ := hB.exists; exact (abs_nonneg _).trans hy
  by_cases hi : Integrable (fun y : ℝ ↦ deriv (TauCeti.heatKernel t : ℝ → ℝ) (x - y) * g y)
  · calc |heatDerivConv t g x|
        = ‖∫ y : ℝ, deriv (TauCeti.heatKernel t : ℝ → ℝ) (x - y) * g y‖ := rfl
      _ ≤ ∫ y : ℝ, ‖deriv (TauCeti.heatKernel t : ℝ → ℝ) (x - y) * g y‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ, |deriv (TauCeti.heatKernel t : ℝ → ℝ) (x - y)| * B := by
          refine integral_mono_ae hi.norm
            (by simpa [Real.norm_eq_abs] using (integrable_deriv_heatKernel ht).norm.comp_sub_left x
              |>.mul_const B) ?_
          filter_upwards [hB] with y hy
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
      _ = (∫ z : ℝ, |deriv (TauCeti.heatKernel t : ℝ → ℝ) z|) * B := by
          rw [integral_mul_const, MeasureTheory.integral_sub_left_eq_self
            (fun z ↦ |deriv (TauCeti.heatKernel t : ℝ → ℝ) z|) volume x]
  · rw [heatDerivConv_apply, integral_undef hi, abs_zero]
    exact mul_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) hB0

private lemma abs_heatDerivConv_le_rpow {C₁ B r : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    (hC₁ : ∀ t > 0, ∫ z : ℝ, |deriv (TauCeti.heatKernel t : ℝ → ℝ) z| ≤ C₁ * t ^ (-(1 / 2 : ℝ)))
    {g : ℝ → ℝ} (hg : ∀ y, |g y| ≤ B) (x : ℝ) :
    |heatDerivConv r g x| ≤ C₁ * B * r ^ (-(1 / 2 : ℝ)) := by
  calc |heatDerivConv r g x| ≤ (∫ z : ℝ, |deriv (TauCeti.heatKernel r : ℝ → ℝ) z|) * B :=
        abs_heatDerivConv_le hr (Eventually.of_forall hg) x
    _ ≤ (C₁ * r ^ (-(1 / 2 : ℝ))) * B := mul_le_mul_of_nonneg_right (hC₁ r hr) hB
    _ = C₁ * B * r ^ (-(1 / 2 : ℝ)) := by ring

/-- Difference (Lipschitz) bound on `heatDerivConv t g₁ - heatDerivConv t g₂`. -/
theorem abs_heatDerivConv_sub_le {t : ℝ} (ht : 0 < t) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : AEStronglyMeasurable g₁ volume) (hg₂ : AEStronglyMeasurable g₂ volume)
    {B₁ B₂ D : ℝ} (hB₁ : ∀ᵐ y, |g₁ y| ≤ B₁) (hB₂ : ∀ᵐ y, |g₂ y| ≤ B₂)
    (hD : ∀ᵐ y, |g₁ y - g₂ y| ≤ D) (x : ℝ) :
    |heatDerivConv t g₁ x - heatDerivConv t g₂ x| ≤
      (∫ z : ℝ, |deriv (TauCeti.heatKernel t : ℝ → ℝ) z|) * D := by
  have hi₁ := integrable_kernel_sub_mul (continuous_deriv_heatKernel ht)
    (integrable_deriv_heatKernel ht) hg₁ hB₁ x
  have hi₂ := integrable_kernel_sub_mul (continuous_deriv_heatKernel ht)
    (integrable_deriv_heatKernel ht) hg₂ hB₂ x
  have hsub : heatDerivConv t g₁ x - heatDerivConv t g₂ x =
      heatDerivConv t (fun y ↦ g₁ y - g₂ y) x := by
    simp only [heatDerivConv_apply]; rw [← integral_sub hi₁ hi₂]; congr 1; ext y; ring
  rw [hsub]; exact abs_heatDerivConv_le ht hD x

/-! ### Local `L^1` initial trace convergence of the heat semigroup -/

private lemma integrable_heatKernel_mul_sub {t : ℝ} (ht : 0 < t) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g volume) {B : ℝ} (hB : ∀ᵐ y, |g y| ≤ B) (x : ℝ) :
    Integrable (fun z : ℝ ↦ TauCeti.heatKernel t z * g (x - z)) := by
  have h := integrable_kernel_sub_mul
    (TauCeti.contDiff_heatKernel t (k := (0 : WithTop ℕ∞))).continuous
    (TauCeti.integrable_heatKernel ht) hg hB x
  simpa using h.comp_sub_left x

/-- Local `L^1` convergence of `heatKernel t ⋆ u₀` to `u₀` as `t → 0⁺` for essentially bounded
initial data `u₀ ∈ L^∞(ℝ)`. -/
theorem tendsto_eLpNorm_heatKernel_conv_zero {u₀ : ℝ → ℝ}
    (hu₀_meas : AEStronglyMeasurable u₀ volume) {M : ℝ} (hu₀_bd : ∀ᵐ x, |u₀ x| ≤ M)
    {K : Set ℝ} (hK : IsCompact K) :
    Tendsto
      (fun t ↦ eLpNorm (fun x ↦ (TauCeti.heatKernel t ⋆ u₀) x - u₀ x) 1 (volume.restrict K))
      (𝓝[>] 0) (𝓝 0) := by
  have hM0 : 0 ≤ M := by obtain ⟨x, hx⟩ := hu₀_bd.exists; exact (abs_nonneg _).trans hx
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  set R : ℝ := max R₀ 1
  have hKR : ∀ x ∈ K, |x| ≤ R := fun x hx ↦ by
    have hmem := hR₀ hx; rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    exact hmem.trans (le_max_left _ _)
  set S : Set ℝ := Set.Icc (-(R + 1)) (R + 1)
  set u₁ : ℝ → ℝ := S.indicator u₀; set u₂ : ℝ → ℝ := Sᶜ.indicator u₀
  have hu₁_meas : AEStronglyMeasurable u₁ volume := hu₀_meas.indicator measurableSet_Icc
  have hu₂_meas : AEStronglyMeasurable u₂ volume := hu₀_meas.indicator measurableSet_Icc.compl
  have hu₁_bd : ∀ᵐ x, |u₁ x| ≤ M :=
    hu₀_bd.mono fun x hx ↦ by by_cases h : x ∈ S <;> simp [u₁, h, hx, hM0]
  have hu₂_bd : ∀ᵐ x, |u₂ x| ≤ M :=
    hu₀_bd.mono fun x hx ↦ by by_cases h : x ∈ S <;> simp [u₂, h, hx, hM0]
  have hu₁_mem : MemLp u₁ 1 volume := memLp_one_iff_integrable.mpr <| by
    have hfin : volume S ≠ ∞ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    refine ((integrableOn_const hfin).integrable_indicator measurableSet_Icc).mono' hu₁_meas ?_
    exact hu₀_bd.mono fun x hx ↦ by by_cases h : x ∈ S <;> simp [u₁, h, hx]
  set f₁ : Lp ℝ 1 (volume : Measure ℝ) := hu₁_mem.toLp u₁
  have hpart1 : Tendsto
      (fun t ↦ eLpNorm (fun x ↦ (TauCeti.heatKernel t ⋆ u₁) x - u₁ x) 1 (volume.restrict K))
      (𝓝[>] 0) (𝓝 0) := by
    have hnorm : Tendsto (fun t : ℝ ↦ ENNReal.ofReal
        ‖TauCeti.convolutionLp ENNReal.one_ne_top (TauCeti.heatKernel t) volume f₁ - f₁‖)
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_iff_norm_sub_tendsto_zero.mp
          (TauCeti.tendsto_convolutionLp_heatKernel ENNReal.one_ne_top f₁))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    set t' : ℝ≥0 := ⟨t, ht.le⟩; have ht' : t' ≠ 0 := fun h ↦ ht.ne' (congrArg Subtype.val h)
    have hae1 : (TauCeti.convolutionLp ENNReal.one_ne_top (TauCeti.heatKernel t) volume f₁ :
        ℝ → ℝ) =ᵐ[volume] TauCeti.heatKernel t ⋆ u₁ := by
      have h1 := TauCeti.heatSemigroup_ae_eq_convolution ENNReal.one_ne_top ht' hu₁_mem
      rwa [TauCeti.heatSemigroup_apply (E := ℝ) (F := ℝ) ENNReal.one_ne_top ht'] at h1
    have haesub : (fun x ↦ (TauCeti.heatKernel t ⋆ u₁) x - u₁ x) =ᵐ[volume]
        (TauCeti.convolutionLp ENNReal.one_ne_top (TauCeti.heatKernel t) volume f₁ - f₁ :
          Lp ℝ 1 (volume : Measure ℝ)) := by
      filter_upwards [hae1, hu₁_mem.coeFn_toLp, Lp.coeFn_sub
        (TauCeti.convolutionLp ENNReal.one_ne_top (TauCeti.heatKernel t) volume f₁) f₁]
        with x hx1 hx2 hx3
      simp only [Pi.sub_apply] at hx3; rw [hx3, hx1, hx2]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq <| by
      rw [eLpNorm_congr_ae haesub, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  have hpart2 : Tendsto
      (fun t ↦ eLpNorm (fun x ↦ (TauCeti.heatKernel t ⋆ u₂) x) 1 (volume.restrict K))
      (𝓝[>] 0) (𝓝 0) := by
    have htail : Tendsto (fun t ↦ ENNReal.ofReal
        ((∫ z in (Metric.ball (0 : ℝ) 1)ᶜ, TauCeti.heatKernel t z) * M) * volume K)
        (𝓝[>] 0) (𝓝 0) := by
      have h1 := (TauCeti.tendsto_setIntegral_compl_ball_heatKernel (E := ℝ) one_pos).mul_const M
      simpa using ENNReal.Tendsto.mul_const
        ((ENNReal.continuous_ofReal.tendsto 0).comp (by simpa using h1))
        (Or.inr (hK.measure_lt_top (μ := volume)).ne)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hbound : ∀ᵐ x ∂volume.restrict K, ‖(TauCeti.heatKernel t ⋆ u₂) x‖ ≤
        (∫ z in (Metric.ball (0 : ℝ) 1)ᶜ, TauCeti.heatKernel t z) * M := by
      refine (ae_restrict_mem hK.measurableSet).mono fun x hx ↦ ?_
      have hxR : |x| ≤ R := hKR x hx
      rw [show (TauCeti.heatKernel t ⋆ u₂) x = ∫ z : ℝ, TauCeti.heatKernel t z * u₂ (x - z) by
        simp [convolution_def]]
      have hdom := ((TauCeti.integrable_heatKernel (E := ℝ) ht).mul_const M).indicator
        (s := (Metric.ball (0 : ℝ) 1)ᶜ) Metric.isOpen_ball.measurableSet.compl
      calc ‖∫ z : ℝ, TauCeti.heatKernel t z * u₂ (x - z)‖
          ≤ ∫ z : ℝ, ‖TauCeti.heatKernel t z * u₂ (x - z)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ z : ℝ, (Metric.ball (0 : ℝ) 1)ᶜ.indicator
              (fun z : ℝ ↦ TauCeti.heatKernel t z * M) z := by
            refine integral_mono_ae
              (integrable_heatKernel_mul_sub ht hu₂_meas hu₂_bd x).norm hdom ?_
            filter_upwards
              [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hu₂_bd]
              with z hz
            by_cases hzball : z ∈ Metric.ball (0 : ℝ) 1
            · have hz1 : |z| < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hzball
              have hxz : x - z ∈ S := abs_le.mp ((abs_sub x z).trans (by linarith))
              simp [u₂, hzball, hxz]
            · rw [Set.indicator_of_mem (show z ∈ (Metric.ball (0 : ℝ) 1)ᶜ from hzball),
                Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos ht z)]
              exact mul_le_mul_of_nonneg_left hz (TauCeti.heatKernel_pos ht z).le
        _ = (∫ z in (Metric.ball (0 : ℝ) 1)ᶜ, TauCeti.heatKernel t z) * M := by
            rw [integral_indicator Metric.isOpen_ball.measurableSet.compl, integral_mul_const]
    have hm2 : AEStronglyMeasurable (fun x ↦ (TauCeti.heatKernel t ⋆ u₂) x) (volume.restrict K) :=
      (TauCeti.contDiff_heatKernel_convolution (g := u₂) ht
        (by simpa only [Real.norm_eq_abs] using hu₂_bd)).continuous.aestronglyMeasurable
    simpa [Measure.restrict_apply_univ, mul_comm] using eLpNorm_le_of_ae_bound (p := 1) hm2 hbound
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hpart1.add hpart2) (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have haeq : (fun x ↦ (TauCeti.heatKernel t ⋆ u₀) x - u₀ x) =ᵐ[volume.restrict K]
      ((fun x ↦ (TauCeti.heatKernel t ⋆ u₁) x - u₁ x) +
        (fun x ↦ (TauCeti.heatKernel t ⋆ u₂) x)) := by
    refine (ae_restrict_mem hK.measurableSet).mono fun x hx ↦ ?_
    have hu1x : u₁ x = u₀ x := Set.indicator_of_mem (abs_le.mp ((hKR x hx).trans (by linarith))) u₀
    have hsplit : (TauCeti.heatKernel t ⋆ u₀) x =
        (TauCeti.heatKernel t ⋆ u₁) x + (TauCeti.heatKernel t ⋆ u₂) x := by
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [← integral_add (integrable_heatKernel_mul_sub ht hu₁_meas hu₁_bd x)
        (integrable_heatKernel_mul_sub ht hu₂_meas hu₂_bd x)]
      congr 1; ext z; by_cases hz : x - z ∈ S <;> simp [u₁, u₂, hz]
    simp only [Pi.add_apply]; rw [hsplit, hu1x]; ring
  rw [eLpNorm_congr_ae haeq]; exact eLpNorm_add_le le_rfl

/-! ### Mild (Duhamel) viscous conservation law solutions -/

/-- A function `u : ℝ → ℝ → ℝ` is a global mild (Duhamel) solution of the 1D viscous
conservation law `∂_t u + ∂_x (g (u)) = ∂_{xx} u` with initial datum `u₀` if `u 0 = u₀`,
`u` is bounded and jointly continuous on `(0, T] × ℝ` for every `T > 0`, and `u` satisfies
the Duhamel integral equation for all `t > 0` and `x ∈ ℝ`. -/
def IsMildViscousSol (g : ℝ → ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  u 0 = u₀ ∧
  (∀ T > 0, ContinuousOn (Function.uncurry u) (Set.Ioc 0 T ×ˢ Set.univ) ∧
    ∃ B, ∀ t ∈ Set.Ioc 0 T, ∀ x : ℝ, |u t x| ≤ B) ∧
  ∀ t > 0, ∀ x : ℝ,
    u t x = (TauCeti.heatKernel t ⋆ u₀) x -
      ∫ s in (0 : ℝ)..t, heatDerivConv (t - s) (fun y ↦ g (u s y)) x

theorem isMildViscousSol_def (g : ℝ → ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsMildViscousSol g u₀ u =
      (u 0 = u₀ ∧
        (∀ T > 0, ContinuousOn (Function.uncurry u) (Set.Ioc 0 T ×ˢ Set.univ) ∧
          ∃ B, ∀ t ∈ Set.Ioc 0 T, ∀ x : ℝ, |u t x| ≤ B) ∧
        ∀ t > 0, ∀ x : ℝ,
          u t x = (TauCeti.heatKernel t ⋆ u₀) x -
            ∫ s in (0 : ℝ)..t, heatDerivConv (t - s) (fun y ↦ g (u s y)) x) := by rfl

theorem isMildViscousSol_iff (g : ℝ → ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsMildViscousSol g u₀ u ↔
      u 0 = u₀ ∧
      (∀ T > 0, ContinuousOn (Function.uncurry u) (Set.Ioc 0 T ×ˢ Set.univ) ∧
        ∃ B, ∀ t ∈ Set.Ioc 0 T, ∀ x : ℝ, |u t x| ≤ B) ∧
      ∀ t > 0, ∀ x : ℝ,
        u t x = (TauCeti.heatKernel t ⋆ u₀) x -
          ∫ s in (0 : ℝ)..t, heatDerivConv (t - s) (fun y ↦ g (u s y)) x := by rfl

/-! #### Continuity and integrability of the heat and Duhamel operators -/

private lemma heatKernel_le_of_mem_Ioo_ball {t₀ t x₀ x y : ℝ}
    (ht₀ : 0 < t₀) (ht1 : t₀ / 2 < t) (ht2 : t < 2 * t₀) (hx : |x - x₀| ≤ 1) :
    TauCeti.heatKernel t (x - y) ≤ 2 * (2 : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (1 / (8 * t₀)) *
      TauCeti.heatKernel (4 * t₀) (x₀ - y) := by
  have ht : 0 < t := by linarith
  have hstep1 : TauCeti.heatKernel t (x - y) ≤ 2 * TauCeti.heatKernel (2 * t₀) (x - y) := by
    have h := TauCeti.heatKernel_le_mul_heatKernel ht ht2.le (x - y)
    simp only [Module.finrank_self, Nat.cast_one] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (TauCeti.heatKernel_pos (by linarith) _).le)
    have hdiv : 2 * t₀ / t ≤ 4 := by rw [div_le_iff₀ ht]; linarith
    calc (2 * t₀ / t) ^ ((1 : ℝ) / 2) ≤ (4 : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) hdiv (by norm_num)
      _ = 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hstep2 : TauCeti.heatKernel (2 * t₀) (x - y) ≤
      (2 : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (1 / (8 * t₀)) *
        TauCeti.heatKernel (4 * t₀) (x₀ - y) := by
    have h := TauCeti.heatKernel_add_le (by linarith : 0 < 2 * t₀) (x₀ - y) (x - x₀)
    rw [show x₀ - y + (x - x₀) = x - y by ring, show 2 * (2 * t₀) = 4 * t₀ by ring,
      show 4 * (2 * t₀) = 8 * t₀ by ring] at h
    simp only [Module.finrank_self, Nat.cast_one, Real.norm_eq_abs] at h
    have hsq : |x - x₀| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (x - x₀)]
    have hk0 : 0 ≤ TauCeti.heatKernel (4 * t₀) (x₀ - y) :=
      (TauCeti.heatKernel_pos (by linarith) _).le
    exact h.trans (by gcongr)
  calc TauCeti.heatKernel t (x - y) ≤ 2 * TauCeti.heatKernel (2 * t₀) (x - y) := hstep1
    _ ≤ 2 * ((2 : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (1 / (8 * t₀)) *
          TauCeti.heatKernel (4 * t₀) (x₀ - y)) := mul_le_mul_of_nonneg_left hstep2 (by norm_num)
    _ = _ := by ring

private lemma continuousAt_heatKernel_conv {u₀ : ℝ → ℝ}
    (hu₀_meas : AEStronglyMeasurable u₀ volume) {M : ℝ} (hu₀_bd : ∀ᵐ y, |u₀ y| ≤ M)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (x₀ : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ ↦ (TauCeti.heatKernel p.1 ⋆ u₀) p.2) (t₀, x₀) := by
  rw [show (fun p : ℝ × ℝ ↦ (TauCeti.heatKernel p.1 ⋆ u₀) p.2) =
      fun p : ℝ × ℝ ↦ ∫ y : ℝ, TauCeti.heatKernel p.1 (p.2 - y) * u₀ y from
    funext fun ⟨t, x⟩ ↦ heatKernel_conv_eq_integral_sub t u₀ x]
  set C₀ : ℝ := 2 * (2 : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (1 / (8 * t₀)) * M
  set bound : ℝ → ℝ := fun y ↦ C₀ * TauCeti.heatKernel (4 * t₀) (x₀ - y)
  have hU : Set.Ioo (t₀ / 2) (2 * t₀) ×ˢ Metric.ball x₀ 1 ∈ 𝓝 (t₀, x₀) :=
    prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)) (Metric.ball_mem_nhds x₀ one_pos)
  refine MeasureTheory.continuousAt_of_dominated (bound := bound) ?_ ?_ ?_ ?_
  · refine Filter.mem_of_superset hU fun ⟨t, x⟩ _ ↦
      (((TauCeti.contDiff_heatKernel t (k := (0 : WithTop ℕ∞))).continuous).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hu₀_meas
  · refine Filter.mem_of_superset hU fun ⟨t, x⟩ ⟨⟨ht1, ht2⟩, hx⟩ ↦ ?_
    have ht : 0 < t := by linarith
    have hx1 : |x - x₀| ≤ 1 := by rw [← Real.dist_eq]; exact le_of_lt hx
    filter_upwards [hu₀_bd] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos ht (x - y))]
    have hdom_nn : 0 ≤ 2 * (2 : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (1 / (8 * t₀)) *
        TauCeti.heatKernel (4 * t₀) (x₀ - y) :=
      mul_nonneg (by positivity) (TauCeti.heatKernel_pos (by linarith) _).le
    calc TauCeti.heatKernel t (x - y) * |u₀ y|
        ≤ (2 * (2 : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (1 / (8 * t₀)) *
            TauCeti.heatKernel (4 * t₀) (x₀ - y)) * M :=
          mul_le_mul (heatKernel_le_of_mem_Ioo_ball ht₀ ht1 ht2 hx1) hy (abs_nonneg _) hdom_nn
      _ = bound y := by simp only [bound, C₀]; ring
  · exact ((TauCeti.integrable_heatKernel (by linarith : 0 < 4 * t₀)).comp_sub_left x₀).const_mul C₀
  · refine Eventually.of_forall fun y ↦ ?_
    have h1 : ContinuousAt (fun p : ℝ × ℝ ↦ (4 * π * p.1) ^ (-(1 : ℝ) / 2)) (t₀, x₀) :=
      (continuousAt_const.mul continuousAt_fst).rpow_const
        (Or.inl (by positivity : (4 : ℝ) * π * t₀ ≠ 0))
    have h2 : ContinuousAt (fun p : ℝ × ℝ ↦ Real.exp (-((p.2 - y) ^ 2) / (4 * p.1))) (t₀, x₀) :=
      Real.continuous_exp.continuousAt.comp
        ((((continuousAt_snd.sub continuousAt_const).pow 2).neg).div
          (continuousAt_const.mul continuousAt_fst) (by positivity : (4 : ℝ) * t₀ ≠ 0))
    refine ((h1.mul h2).mul (continuousAt_const (y := u₀ y))).congr
      (Filter.mem_of_superset hU fun ⟨t, x⟩ _ ↦ ?_)
    change (4 * π * t) ^ (-(1 : ℝ) / 2) * Real.exp (-((x - y) ^ 2) / (4 * t)) * u₀ y =
      TauCeti.heatKernel t (x - y) * u₀ y
    rw [TauCeti.heatKernel_apply]; simp [Module.finrank_self]

private lemma continuous_heatDerivConv_of_continuousOn {T B₀ : ℝ}
    {F : ℝ → ℝ → ℝ} (hF_cont : ContinuousOn (Function.uncurry F) (Set.Ioc 0 T ×ˢ Set.univ))
    (hF_bd : ∀ s ∈ Set.Ioc 0 T, ∀ y : ℝ, |F s y| ≤ B₀) :
    Continuous (fun p : Set.Ioi (0 : ℝ) × Set.Ioc (0 : ℝ) T × ℝ ↦
      heatDerivConv p.1.1 (F p.2.1.1) p.2.2) := by
  rw [continuous_iff_continuousAt]; intro ⟨⟨r₀, hr₀⟩, ⟨s₀, hs₀⟩, x₀⟩
  have hr₀' : 0 < r₀ := hr₀; have hB₀ : 0 ≤ B₀ := (abs_nonneg _).trans (hF_bd s₀ hs₀ 0)
  change ContinuousAt (fun p : Set.Ioi (0 : ℝ) × Set.Ioc (0 : ℝ) T × ℝ ↦
    ∫ y : ℝ, deriv (TauCeti.heatKernel p.1.1 : ℝ → ℝ) (p.2.2 - y) * F p.2.1.1 y)
    (⟨r₀, hr₀⟩, ⟨s₀, hs₀⟩, x₀)
  obtain ⟨K₁, hK₁, hK₁_bd⟩ :=
    TauCeti.exists_one_add_norm_pow_mul_heatKernel_le (E := ℝ) (by linarith : 0 < 4 * r₀) 1
  set C₀ : ℝ := (1 / r₀) * 2 * (2 : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (1 / (8 * r₀)) * K₁ * B₀
  set bound : ℝ → ℝ := fun y ↦ C₀ * TauCeti.heatKernel (8 * r₀) (x₀ - y)
  have hU : (Subtype.val ⁻¹' Set.Ioo (r₀ / 2) (2 * r₀)) ×ˢ
      ((Set.univ : Set (Set.Ioc (0 : ℝ) T)) ×ˢ Metric.ball x₀ 1) ∈
      𝓝 ((⟨r₀, hr₀⟩ : Set.Ioi (0 : ℝ)), (⟨s₀, hs₀⟩ : Set.Ioc (0 : ℝ) T), x₀) :=
    prod_mem_nhds (continuous_subtype_val.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (by linarith) (by linarith)))
      (prod_mem_nhds Filter.univ_mem (Metric.ball_mem_nhds x₀ one_pos))
  refine MeasureTheory.continuousAt_of_dominated (bound := bound) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun ⟨⟨r, hr⟩, ⟨s, hs⟩, x⟩ ↦ ?_
    have hFc : Continuous (F s) :=
      hF_cont.comp_continuous (continuous_const.prodMk continuous_id) (fun _ ↦ ⟨hs, trivial⟩)
    exact (((continuous_deriv_heatKernel hr).comp (continuous_const.sub continuous_id)).mul
      hFc).aestronglyMeasurable
  · refine Filter.mem_of_superset hU fun ⟨⟨r, hr⟩, ⟨s, hs⟩, x⟩ ⟨⟨hr1, hr2⟩, _, hx⟩ ↦ ?_
    have hr' : 0 < r := hr; have hx1 : |x - x₀| ≤ 1 := by rw [← Real.dist_eq]; exact le_of_lt hx
    change ∀ᵐ y, ‖deriv (TauCeti.heatKernel r : ℝ → ℝ) (x - y) * F s y‖ ≤ bound y
    refine Eventually.of_forall fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, deriv_heatKernel_eq hr', abs_mul, abs_neg, abs_div,
      abs_of_pos (by positivity : 0 < 2 * r), abs_of_pos (TauCeti.heatKernel_pos hr' (x - y))]
    have hinv : (2 * r)⁻¹ ≤ 1 / r₀ := by rw [one_div]; exact inv_anti₀ hr₀' (by linarith)
    have hxy : |x - y| ≤ 1 + ‖x₀ - y‖ := by
      rw [Real.norm_eq_abs, show x - y = (x - x₀) + (x₀ - y) by ring]
      exact (abs_add_le _ _).trans (by linarith)
    have hstep3 : (1 + ‖x₀ - y‖) * TauCeti.heatKernel (4 * r₀) (x₀ - y) ≤
        K₁ * TauCeti.heatKernel (8 * r₀) (x₀ - y) := by
      simpa [pow_one, show 2 * (4 * r₀) = 8 * r₀ by ring] using hK₁_bd (x₀ - y)
    have hk_pos : 0 ≤ TauCeti.heatKernel r (x - y) := (TauCeti.heatKernel_pos hr' _).le
    have hker := heatKernel_le_of_mem_Ioo_ball hr₀' hr1 hr2 hx1 (y := y)
    have hk_le : |x - y| / (2 * r) * TauCeti.heatKernel r (x - y) ≤
        (1 / r₀) * 2 * (2 : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (1 / (8 * r₀)) * K₁ *
          TauCeti.heatKernel (8 * r₀) (x₀ - y) := by
      rw [div_eq_mul_inv]
      calc |x - y| * (2 * r)⁻¹ * TauCeti.heatKernel r (x - y)
          ≤ (1 + ‖x₀ - y‖) * (1 / r₀) * (2 * (2 : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (1 / (8 * r₀)) *
              TauCeti.heatKernel (4 * r₀) (x₀ - y)) := by gcongr
        _ = (1 / r₀) * 2 * (2 : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (1 / (8 * r₀)) *
              ((1 + ‖x₀ - y‖) * TauCeti.heatKernel (4 * r₀) (x₀ - y)) := by ring
        _ ≤ (1 / r₀) * 2 * (2 : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (1 / (8 * r₀)) *
              (K₁ * TauCeti.heatKernel (8 * r₀) (x₀ - y)) := by gcongr
        _ = _ := by ring
    have hrhs_nn : 0 ≤ (1 / r₀) * 2 * (2 : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (1 / (8 * r₀)) * K₁ *
        TauCeti.heatKernel (8 * r₀) (x₀ - y) :=
      mul_nonneg (by positivity) (TauCeti.heatKernel_pos (by linarith) _).le
    calc |x - y| / (2 * r) * TauCeti.heatKernel r (x - y) * |F s y|
        ≤ _ * B₀ := mul_le_mul hk_le (hF_bd s hs y) (abs_nonneg _) hrhs_nn
      _ = bound y := by simp only [bound, C₀]; ring
  · exact ((TauCeti.integrable_heatKernel (by linarith : 0 < 8 * r₀)).comp_sub_left x₀).const_mul C₀
  · refine Eventually.of_forall fun y ↦ ?_
    set p₀ : Set.Ioi (0 : ℝ) × Set.Ioc (0 : ℝ) T × ℝ := (⟨r₀, hr₀⟩, ⟨s₀, hs₀⟩, x₀)
    have hF_c : Continuous (fun p : Set.Ioi (0 : ℝ) × Set.Ioc (0 : ℝ) T × ℝ ↦ F p.2.1.1 y) :=
      hF_cont.comp_continuous
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk continuous_const)
        (fun p ↦ ⟨p.2.1.2, trivial⟩)
    have hr : ContinuousAt (fun p : Set.Ioi (0 : ℝ) × Set.Ioc (0 : ℝ) T × ℝ ↦ p.1.1) p₀ :=
      continuous_subtype_val.continuousAt.comp continuousAt_fst
    have hx : ContinuousAt (fun p : Set.Ioi (0 : ℝ) × Set.Ioc (0 : ℝ) T × ℝ ↦ p.2.2) p₀ :=
      continuousAt_snd.comp continuousAt_snd
    have h1 := ((hx.sub (continuousAt_const (y := y))).div
      ((continuousAt_const (y := (2 : ℝ))).mul hr) (by positivity : (2 : ℝ) * r₀ ≠ 0)).neg
    have h2 := ((continuousAt_const (y := (4 : ℝ) * π)).mul hr).rpow_const (p := -(1 : ℝ) / 2)
      (Or.inl (by positivity : (4 : ℝ) * π * r₀ ≠ 0))
    have h3 := Real.continuous_exp.continuousAt.comp
      ((((hx.sub (continuousAt_const (y := y))).pow 2).neg).div
        ((continuousAt_const (y := (4 : ℝ))).mul hr) (by positivity : (4 : ℝ) * r₀ ≠ 0))
    refine ((h1.mul (h2.mul h3)).mul hF_c.continuousAt).congr
      (Eventually.of_forall fun ⟨⟨r, hr⟩, ⟨s, hs⟩, x⟩ ↦ ?_)
    have hr' : 0 < r := hr
    change -((x - y) / (2 * r)) * ((4 * π * r) ^ (-(1 : ℝ) / 2) *
        Real.exp (-((x - y) ^ 2) / (4 * r))) * F s y =
      deriv (TauCeti.heatKernel r : ℝ → ℝ) (x - y) * F s y
    rw [deriv_heatKernel_eq hr', TauCeti.heatKernel_apply]; simp [Module.finrank_self]

private lemma integral_rpow_neg_half_sub (a b t : ℝ) :
    ∫ s in a..b, (t - s) ^ (-(1 / 2 : ℝ)) = 2 * √(t - a) - 2 * √(t - b) := by
  rw [intervalIntegral.integral_comp_sub_left (fun r ↦ r ^ (-(1 / 2 : ℝ))) t,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
  rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]; ring

private lemma intervalIntegrable_rpow_neg_half_sub (a b t : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ))) volume a b := by
  have hr := intervalIntegral.intervalIntegrable_rpow'
    (a := t - b) (b := t - a) (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
  simpa [sub_sub_cancel] using (hr.comp_sub_left t).symm

private lemma intervalIntegrable_duhamel {T B₀ : ℝ} {F : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (Function.uncurry F) (Set.Ioc 0 T ×ˢ Set.univ))
    (hF_bd : ∀ s ∈ Set.Ioc 0 T, ∀ y : ℝ, |F s y| ≤ B₀)
    {t a b : ℝ} (ht : t ∈ Set.Ioc 0 T) (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t) (x : ℝ) :
    IntervalIntegrable (fun s ↦ heatDerivConv (t - s) (F s) x) volume a b := by
  obtain ⟨C₁, hC₁, hC₁_bd⟩ := integral_abs_deriv_heatKernel_le
  have hB₀ : 0 ≤ B₀ := (abs_nonneg _).trans (hF_bd t ht 0)
  refine ((intervalIntegrable_rpow_neg_half_sub a b t).const_mul (C₁ * B₀)).mono_fun' ?_ ?_
  · have hG := continuous_heatDerivConv_of_continuousOn hF_cont hF_bd
    have hcont : ContinuousOn (fun s ↦ heatDerivConv (t - s) (F s) x) (Set.Ioo a b) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hmap : Continuous (fun s : Set.Ioo a b ↦
          ((⟨t - s.1, by change 0 < t - s.1; have := s.2.2; linarith⟩ : Set.Ioi (0 : ℝ)),
           (⟨s.1, ⟨by have := s.2.1; linarith, by have := s.2.2; linarith [ht.2]⟩⟩ :
              Set.Ioc (0 : ℝ) T), x)) :=
        ((continuous_const.sub continuous_subtype_val).subtype_mk _).prodMk
          ((continuous_subtype_val.subtype_mk _).prodMk continuous_const)
      exact hG.comp hmap
    have hset : Set.uIoc a b =ᵐ[volume] Set.Ioo a b := by
      rw [Set.uIoc_of_le hab]; exact Ioo_ae_eq_Ioc.symm
    rw [Measure.restrict_congr_set hset]; exact hcont.aestronglyMeasurable measurableSet_Ioo
  · change ∀ᵐ s ∂volume.restrict (Set.uIoc a b),
      ‖heatDerivConv (t - s) (F s) x‖ ≤ C₁ * B₀ * (t - s) ^ (-(1 / 2 : ℝ))
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [show ∀ᵐ s : ℝ, s ≠ b by rw [ae_iff]; simp] with s hsne hsIoc
    rw [Set.uIoc_of_le hab] at hsIoc
    exact abs_heatDerivConv_le_rpow (by linarith [lt_of_le_of_ne hsIoc.2 hsne]) hB₀ hC₁_bd
      (hF_bd s ⟨by linarith [hsIoc.1], by linarith [hsIoc.2, ht.2]⟩) x

private lemma abs_integral_duhamel_le {B₀ C₁ : ℝ}
    (hC₁ : ∀ r > 0, ∫ z : ℝ, |deriv (TauCeti.heatKernel r : ℝ → ℝ) z| ≤ C₁ * r ^ (-(1 / 2 : ℝ)))
    (hB₀ : 0 ≤ B₀) {F : ℝ → ℝ → ℝ} {t a b : ℝ} (hab : a ≤ b) (hbt : b ≤ t)
    (hF_bd : ∀ s ∈ Set.Ioo a b, ∀ y : ℝ, |F s y| ≤ B₀) (x : ℝ) :
    |∫ s in a..b, heatDerivConv (t - s) (F s) x| ≤
      C₁ * B₀ * (2 * √(t - a) - 2 * √(t - b)) := by
  have hC₁0 : 0 ≤ C₁ := by
    have h := hC₁ 1 one_pos; simp only [Real.one_rpow, mul_one] at h
    exact (integral_nonneg fun _ ↦ abs_nonneg _).trans h
  have hdom := (intervalIntegrable_rpow_neg_half_sub a b t).const_mul (C₁ * B₀)
  by_cases hi : IntervalIntegrable (fun s ↦ heatDerivConv (t - s) (F s) x) volume a b
  · rw [← Real.norm_eq_abs]
    calc ‖∫ s in a..b, heatDerivConv (t - s) (F s) x‖
        ≤ ∫ s in a..b, C₁ * B₀ * (t - s) ^ (-(1 / 2 : ℝ)) := by
          refine intervalIntegral.norm_integral_le_of_norm_le hab ?_ hdom
          filter_upwards [show ∀ᵐ s : ℝ, s ≠ b by rw [ae_iff]; simp] with s hsne hsIoc
          have hsb : s < b := lt_of_le_of_ne hsIoc.2 hsne
          exact abs_heatDerivConv_le_rpow (by linarith) hB₀ hC₁ (hF_bd s ⟨hsIoc.1, hsb⟩) x
      _ = C₁ * B₀ * (2 * √(t - a) - 2 * √(t - b)) := by
          rw [intervalIntegral.integral_const_mul, integral_rpow_neg_half_sub]
  · rw [intervalIntegral.integral_undef hi, abs_zero]
    have hsq : √(t - b) ≤ √(t - a) := Real.sqrt_le_sqrt (by linarith)
    nlinarith [mul_nonneg hC₁0 hB₀]

private lemma continuous_duhamel {T B₀ : ℝ} {F : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (Function.uncurry F) (Set.Ioc 0 T ×ˢ Set.univ))
    (hF_bd : ∀ s ∈ Set.Ioc 0 T, ∀ y : ℝ, |F s y| ≤ B₀) :
    Continuous (fun p : Set.Ioc (0 : ℝ) T × ℝ ↦
      ∫ s in (0 : ℝ)..p.1.1, heatDerivConv (p.1.1 - s) (F s) p.2) := by
  obtain ⟨C₁, hC₁, hC₁_bd⟩ := integral_abs_deriv_heatKernel_le
  have hG := continuous_heatDerivConv_of_continuousOn hF_cont hF_bd
  rw [continuous_iff_continuousAt]; intro ⟨⟨t₀, ht₀⟩, x₀⟩
  have ht₀' : 0 < t₀ := ht₀.1; have hB₀ : 0 ≤ B₀ := (abs_nonneg _).trans (hF_bd t₀ ht₀ 0)
  rw [Metric.continuousAt_iff]; intro ε hε
  set K : ℝ := C₁ * B₀ + 1; have hK : 0 < K := by positivity
  set δ : ℝ := min (t₀ / 5)
    (min (ε / (12 * K * (t₀ / 2) ^ (-(1 / 2 : ℝ)))) ((ε / (12 * K)) ^ 2 / 3))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδ1 : δ ≤ t₀ / 5 := min_le_left _ _
  have hδ2 : δ ≤ ε / (12 * K * (t₀ / 2) ^ (-(1 / 2 : ℝ))) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ (ε / (12 * K)) ^ 2 / 3 := (min_le_right _ _).trans (min_le_right _ _)
  set a : ℝ := δ; set b : ℝ := t₀ - 2 * δ; have hab : a < b := by linarith
  have htail_hi : 2 * C₁ * B₀ * √(3 * δ) < ε / 6 := by
    have hsq : √(3 * δ) ≤ ε / (12 * K) :=
      (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq (by positivity))
    have : 0 < ε / (12 * K) := by positivity
    calc 2 * C₁ * B₀ * √(3 * δ) ≤ 2 * C₁ * B₀ * (ε / (12 * K)) := by gcongr
      _ < 2 * K * (ε / (12 * K)) := by nlinarith
      _ = ε / 6 := by field_simp [hK.ne']; ring
  have htail_lo : C₁ * B₀ * (t₀ / 2) ^ (-(1 / 2 : ℝ)) * δ < ε / 6 := by
    have hpos : (0 : ℝ) < (t₀ / 2) ^ (-(1 / 2 : ℝ)) := by positivity
    have h1 : (t₀ / 2) ^ (-(1 / 2 : ℝ)) * δ ≤ ε / (12 * K) :=
      (mul_le_mul_of_nonneg_left hδ2 hpos.le).trans_eq (by field_simp [hK.ne', hpos.ne'])
    have : 0 < ε / (12 * K) := by positivity
    calc C₁ * B₀ * (t₀ / 2) ^ (-(1 / 2 : ℝ)) * δ
        = C₁ * B₀ * ((t₀ / 2) ^ (-(1 / 2 : ℝ)) * δ) := by ring
      _ ≤ C₁ * B₀ * (ε / (12 * K)) := by gcongr
      _ < K * (ε / (12 * K)) := by nlinarith
      _ = ε / 12 := by field_simp [hK.ne']
      _ < ε / 6 := by linarith
  have hmid_cont : ContinuousAt
      (fun p : Set.Ioc (0 : ℝ) T × ℝ ↦ ∫ s in a..b, heatDerivConv (p.1.1 - s) (F s) p.2)
      (⟨t₀, ht₀⟩, x₀) := by
    rw [show (fun p : Set.Ioc (0 : ℝ) T × ℝ ↦ ∫ s in a..b, heatDerivConv (p.1.1 - s) (F s) p.2) =
        fun p : Set.Ioc (0 : ℝ) T × ℝ ↦ ∫ s in Set.Ioc a b, heatDerivConv (p.1.1 - s) (F s) p.2 from
      funext fun _ ↦ intervalIntegral.integral_of_le hab.le]
    have hU : (Subtype.val ⁻¹' Set.Ioo (t₀ - δ) (t₀ + δ)) ×ˢ (Set.univ : Set ℝ) ∈
        𝓝 ((⟨t₀, ht₀⟩ : Set.Ioc (0 : ℝ) T), x₀) :=
      prod_mem_nhds (continuous_subtype_val.continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (by linarith) (by linarith))) Filter.univ_mem
    refine MeasureTheory.continuousAt_of_dominated
      (bound := fun _ : ℝ ↦ C₁ * B₀ * δ ^ (-(1 / 2 : ℝ))) ?_ ?_ ?_ ?_
    · refine Filter.mem_of_superset hU fun ⟨⟨t, ht⟩, x⟩ ⟨⟨ht1, _⟩, _⟩ ↦
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
          (intervalIntegrable_duhamel hF_cont hF_bd ht hδ_pos.le hab.le (by linarith) x)).1
    · refine Filter.mem_of_superset hU fun ⟨⟨t, ht⟩, x⟩ ⟨⟨ht1, _⟩, _⟩ ↦
        (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
          have hrpow := Real.rpow_le_rpow_of_nonpos hδ_pos (by linarith [hs.2] : δ ≤ t - s)
            (by norm_num : -(1 / 2 : ℝ) ≤ 0)
          exact (abs_heatDerivConv_le_rpow (by linarith [hs.2]) hB₀ hC₁_bd
            (hF_bd s ⟨by linarith [hs.1], by linarith [hs.2, ht₀.2]⟩) x).trans (by gcongr)
    · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_
      have hsT : s ∈ Set.Ioc 0 T := ⟨by linarith [hs.1], by linarith [hs.2, ht₀.2]⟩
      have hmap : Continuous (fun p : Set.Ioc (0 : ℝ) T × ℝ ↦
          ((⟨max (p.1.1 - s) (δ / 2), lt_of_lt_of_le (half_pos hδ_pos) (le_max_right _ _)⟩ :
              Set.Ioi (0 : ℝ)), (⟨s, hsT⟩ : Set.Ioc (0 : ℝ) T), p.2)) :=
        (((continuous_subtype_val.comp continuous_fst).sub continuous_const).max
          continuous_const |>.subtype_mk _).prodMk (continuous_const.prodMk continuous_snd)
      refine (hG.comp hmap).continuousAt.congr
        (Filter.mem_of_superset hU fun ⟨⟨t, ht⟩, x⟩ ⟨⟨ht1, _⟩, _⟩ ↦ ?_)
      change heatDerivConv (max (t - s) (δ / 2)) (F s) x = heatDerivConv (t - s) (F s) x
      rw [max_eq_left (by linarith [hs.2] : δ / 2 ≤ t - s)]
  obtain ⟨η, hη, hmid_close⟩ := Metric.continuousAt_iff.mp hmid_cont (ε / 3) (by positivity)
  refine ⟨min δ η, lt_min hδ_pos hη, fun ⟨⟨t, ht⟩, x⟩ hdist ↦ ?_⟩
  have ht_close : |t - t₀| < δ := by
    have h1 : dist (⟨t, ht⟩ : Set.Ioc (0 : ℝ) T) ⟨t₀, ht₀⟩ < δ :=
      lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hdist (min_le_left _ _))
    simpa [Subtype.dist_eq, Real.dist_eq] using h1
  have hbt : b < t := by linarith [(abs_lt.mp ht_close).1]
  have hbt₀ : b < t₀ := by linarith
  have hsplit : ∀ (t' : ℝ) (ht' : t' ∈ Set.Ioc 0 T) (hbt' : b < t') (x' : ℝ),
      ∫ s in (0 : ℝ)..t', heatDerivConv (t' - s) (F s) x' =
        (∫ s in (0 : ℝ)..a, heatDerivConv (t' - s) (F s) x') +
        (∫ s in a..b, heatDerivConv (t' - s) (F s) x') +
        (∫ s in b..t', heatDerivConv (t' - s) (F s) x') := fun t' ht' hbt' x' ↦ by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_duhamel hF_cont hF_bd ht' le_rfl hδ_pos.le (by linarith) x')
      (intervalIntegrable_duhamel hF_cont hF_bd ht' hδ_pos.le hab.le hbt'.le x')
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_duhamel hF_cont hF_bd ht' le_rfl (by linarith) hbt'.le x')
      (intervalIntegrable_duhamel hF_cont hF_bd ht' (by linarith) hbt'.le le_rfl x')
    linarith
  have hlo_bound : ∀ (t' : ℝ) (_ : t₀ - δ < t') (x' : ℝ),
      |∫ s in (0 : ℝ)..a, heatDerivConv (t' - s) (F s) x'| < ε / 6 := fun t' ht'_lo x' ↦ by
    have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) a,
        ‖heatDerivConv (t' - s) (F s) x'‖ ≤ C₁ * B₀ * (t₀ / 2) ^ (-(1 / 2 : ℝ)) := fun s hs ↦ by
      rw [Set.uIoc_of_le hδ_pos.le] at hs
      have hrpow := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hs.2] : t₀ / 2 ≤
        t' - s) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      exact (abs_heatDerivConv_le_rpow (by linarith [hs.2]) hB₀ hC₁_bd
        (hF_bd s ⟨hs.1, by linarith [hs.2, ht₀.2]⟩) x').trans (by gcongr)
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hδ_pos] at h; exact lt_of_le_of_lt h htail_lo
  have hhi_bound : ∀ (t' : ℝ) (ht' : t' ∈ Set.Ioc 0 T) (hbt' : b ≤ t') (ht'_hi : t' - b ≤ 3 * δ)
      (x' : ℝ), |∫ s in b..t', heatDerivConv (t' - s) (F s) x'| < ε / 6 :=
      fun t' ht' hbt' ht'_hi x' ↦ by
    have h1 := abs_integral_duhamel_le hC₁_bd hB₀ hbt' le_rfl
      (fun s hs y ↦ hF_bd s ⟨by linarith [hs.1], by linarith [hs.2, ht'.2]⟩ y) x'
    rw [sub_self, Real.sqrt_zero, mul_zero, sub_zero] at h1
    have hsq : √(t' - b) ≤ √(3 * δ) := Real.sqrt_le_sqrt ht'_hi
    exact lt_of_le_of_lt ((by linarith : _ ≤ 2 * C₁ * B₀ * √(t' - b)).trans (by gcongr)) htail_hi
  have hlo1 := abs_lt.mp (hlo_bound t (by linarith [(abs_lt.mp ht_close).1]) x)
  have hlo2 := abs_lt.mp (hlo_bound t₀ (by linarith) x₀)
  have hhi1 := abs_lt.mp (hhi_bound t ht hbt.le (by linarith [(abs_lt.mp ht_close).2]) x)
  have hhi2 := abs_lt.mp (hhi_bound t₀ ht₀ hbt₀.le (by linarith) x₀)
  have hmid := abs_lt.mp (by
    simpa only [Real.dist_eq] using hmid_close (lt_of_lt_of_le hdist (min_le_right _ _)))
  rw [Real.dist_eq, hsplit t ht hbt x, hsplit t₀ ht₀ hbt₀ x₀, abs_lt]; constructor <;> linarith

/-! #### Exponentially weighted Banach contraction and global existence/uniqueness -/

private lemma exists_weight_rpow_exp_le {A : ℝ} (hA : 0 ≤ A) :
    ∃ lam > 0, ∀ t > 0,
      A * ∫ r in (0 : ℝ)..t, r ^ (-(1 / 2 : ℝ)) * Real.exp (-lam * r) ≤ 1 / 2 := by
  set δ : ℝ := (1 / (8 * (A + 1))) ^ 2; have hδ : 0 < δ := by positivity
  have hsqrt_δ : √δ = 1 / (8 * (A + 1)) := Real.sqrt_sq (by positivity)
  set lam : ℝ := 4 * (A + 1) / √δ; have hlam : 0 < lam := by positivity
  refine ⟨lam, hlam, fun t ht ↦ ?_⟩
  set m : ℝ := min t δ; have hm0 : 0 < m := lt_min ht hδ
  have hmt : m ≤ t := min_le_left _ _; have hmδ : m ≤ δ := min_le_right _ _
  have hint_full : IntervalIntegrable
      (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ)) * Real.exp (-lam * r)) volume 0 t := by
    refine (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
      (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).mono_fun' ?_ ?_
    · have hcont : ContinuousOn (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ)) * Real.exp (-lam * r))
          (Set.Ioo 0 t) := fun r hr ↦ ((continuousAt_id.rpow_const (Or.inl hr.1.ne')).mul
        (Real.continuous_exp.continuousAt.comp
          (continuousAt_const.mul continuousAt_id))).continuousWithinAt
      have hset : Set.uIoc 0 t =ᵐ[volume] Set.Ioo 0 t := by
        rw [Set.uIoc_of_le ht.le]; exact Ioo_ae_eq_Ioc.symm
      rw [Measure.restrict_congr_set hset]; exact hcont.aestronglyMeasurable measurableSet_Ioo
    · change ∀ᵐ r ∂volume.restrict (Set.uIoc 0 t),
        ‖r ^ (-(1 / 2 : ℝ)) * Real.exp (-lam * r)‖ ≤ r ^ (-(1 / 2 : ℝ))
      rw [ae_restrict_iff' measurableSet_uIoc]
      refine Eventually.of_forall fun r hr ↦ ?_
      rw [Set.uIoc_of_le ht.le] at hr
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr.1.le _),
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hr.1.le _)
        (Real.exp_le_one_iff.mpr (by nlinarith [hr.1]))
  have hsplit : ∫ r in (0 : ℝ)..t, r ^ (-(1 / 2 : ℝ)) * Real.exp (-lam * r) =
      (∫ r in (0 : ℝ)..m, r ^ (-(1 / 2 : ℝ)) * Real.exp (-lam * r)) +
      (∫ r in m..t, r ^ (-(1 / 2 : ℝ)) * Real.exp (-lam * r)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_full.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hm0.le hmt)))
      (hint_full.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hm0.le hmt)))).symm
  have hpart1 : ∫ r in (0 : ℝ)..m, r ^ (-(1 / 2 : ℝ)) * Real.exp (-lam * r) ≤ 2 * √δ := by
    have hle := intervalIntegral.integral_mono_on hm0.le
      (hint_full.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hm0.le hmt)))
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))
      fun r hr ↦ mul_le_of_le_one_right (Real.rpow_nonneg hr.1 _)
        (Real.exp_le_one_iff.mpr (by nlinarith [hr.1]))
    have hval : ∫ r in (0 : ℝ)..m, r ^ (-(1 / 2 : ℝ)) = 2 * √m := by
      rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))),
        show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num),
        sub_zero, ← Real.sqrt_eq_rpow]; ring
    exact (hval ▸ hle).trans (by gcongr)
  have hpart2 : ∫ r in m..t, r ^ (-(1 / 2 : ℝ)) * Real.exp (-lam * r) ≤ (√δ)⁻¹ / lam := by
    by_cases htm : t ≤ δ
    · rw [show m = t from min_eq_left htm, intervalIntegral.integral_same]; positivity
    · push Not at htm; have hm_eq : m = δ := min_eq_right htm.le
      have hexp_c : Continuous (fun r : ℝ ↦ Real.exp (-lam * r)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      have hle := intervalIntegral.integral_mono_on hmt
        (hint_full.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hm0.le hmt)))
        ((hexp_c.const_mul _).intervalIntegrable m t) fun r hr ↦ by
          have hrpow : r ^ (-(1 / 2 : ℝ)) ≤ (√δ)⁻¹ := by
            have h1 := Real.rpow_le_rpow_of_nonpos hδ (hm_eq ▸ hr.1) (by norm_num : -(1/2:ℝ) ≤ 0)
            rwa [Real.rpow_neg hδ.le, ← Real.sqrt_eq_rpow] at h1
          exact mul_le_mul_of_nonneg_right hrpow (Real.exp_pos _).le
      have hftc : ∫ r in m..t, Real.exp (-lam * r) =
          (Real.exp (-lam * m) - Real.exp (-lam * t)) / lam := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := m) (b := t)
          (f := fun r ↦ -Real.exp (-lam * r) / lam) (f' := fun r ↦ Real.exp (-lam * r))
          (fun r _ ↦ by
            have h1 : HasDerivAt (fun r : ℝ ↦ -lam * r) (-lam) r := by
              simpa using (hasDerivAt_id r).const_mul (-lam)
            convert (h1.exp.neg).div_const lam using 1; field_simp [hlam.ne'])
          (hexp_c.intervalIntegrable _ _)
        rw [h]; ring
      have hexp_le : ∫ r in m..t, Real.exp (-lam * r) ≤ 1 / lam := by
        rw [hftc]; have h1 : Real.exp (-lam * m) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-lam * t)]) hlam.le
      calc ∫ r in m..t, r ^ (-(1 / 2 : ℝ)) * Real.exp (-lam * r)
          ≤ (√δ)⁻¹ * ∫ r in m..t, Real.exp (-lam * r) := by
            simpa [intervalIntegral.integral_const_mul] using hle
        _ ≤ (√δ)⁻¹ * (1 / lam) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = (√δ)⁻¹ / lam := by ring
  have hA1 : (A + 1 : ℝ) ≠ 0 := by linarith
  have h1 : A * (2 * √δ) ≤ 1 / 4 := by
    rw [hsqrt_δ, show A * (2 * (1 / (8 * (A + 1)))) = A / (4 * (A + 1)) by field_simp [hA1]; ring,
      div_le_iff₀ (by positivity)]; linarith
  have h2 : A * ((√δ)⁻¹ / lam) ≤ 1 / 4 := by
    have hsqrt_pos : 0 < √δ := Real.sqrt_pos.mpr hδ
    rw [show A * ((√δ)⁻¹ / (4 * (A + 1) / √δ)) = A / (4 * (A + 1)) by field_simp [hsqrt_pos.ne'],
      div_le_iff₀ (by positivity)]; linarith
  rw [hsplit]; nlinarith

private def mildUnweight {T : ℝ} (lam : ℝ)
    (v : BoundedContinuousFunction (Set.Ioc (0 : ℝ) T × ℝ) ℝ) (t x : ℝ) : ℝ :=
  if ht : t ∈ Set.Ioc 0 T then Real.exp (lam * t) * v (⟨t, ht⟩, x) else 0

private lemma continuousOn_mildUnweight {T : ℝ} (lam : ℝ)
    (v : BoundedContinuousFunction (Set.Ioc (0 : ℝ) T × ℝ) ℝ) :
    ContinuousOn (Function.uncurry (mildUnweight lam v)) (Set.Ioc 0 T ×ˢ Set.univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hcont : Continuous (fun p : Set.Ioc (0 : ℝ) T × ℝ ↦ Real.exp (lam * p.1.1) * v p) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).mul v.continuous
  have heq : (Set.Ioc 0 T ×ˢ (Set.univ : Set ℝ)).domRestrict
      (Function.uncurry (mildUnweight lam v)) =
      fun p : Set.Ioc 0 T ×ˢ (Set.univ : Set ℝ) ↦
        Real.exp (lam * p.1.1) * v (⟨p.1.1, p.2.1⟩, p.1.2) := by
    ext ⟨⟨t, x⟩, ⟨ht, _⟩⟩; exact dite_eq_left ht
  rw [heq]
  exact hcont.comp (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
    (continuous_snd.comp continuous_subtype_val))

private def mildOp {g u₀ : ℝ → ℝ} {B₀ M T : ℝ}
    (hg_cont : Continuous g) (hg_bd : ∀ s, |g s| ≤ B₀)
    (hu₀_meas : AEStronglyMeasurable u₀ volume) (hu₀_bd : ∀ᵐ x, |u₀ x| ≤ M)
    (lam : ℝ) (hlam : 0 < lam)
    (v : BoundedContinuousFunction (Set.Ioc (0 : ℝ) T × ℝ) ℝ) :
    BoundedContinuousFunction (Set.Ioc (0 : ℝ) T × ℝ) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p : Set.Ioc (0 : ℝ) T × ℝ ↦
      Real.exp (-lam * p.1.1) * ((TauCeti.heatKernel p.1.1 ⋆ u₀) p.2 -
        ∫ s in (0 : ℝ)..p.1.1, heatDerivConv (p.1.1 - s)
          (fun y ↦ g (mildUnweight lam v s y)) p.2))
    (by
      have hexp : Continuous (fun p : Set.Ioc (0 : ℝ) T × ℝ ↦ Real.exp (-lam * p.1.1)) :=
        Real.continuous_exp.comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
      have hheat : Continuous (fun p : Set.Ioc (0 : ℝ) T × ℝ ↦
          (TauCeti.heatKernel p.1.1 ⋆ u₀) p.2) := by
        rw [continuous_iff_continuousAt]; intro ⟨⟨t, ht⟩, x⟩
        have hmap : ContinuousAt (fun p : Set.Ioc (0 : ℝ) T × ℝ ↦ (p.1.1, p.2)) (⟨t, ht⟩, x) :=
          (continuous_subtype_val.continuousAt.comp continuousAt_fst).prodMk continuousAt_snd
        exact ContinuousAt.comp (f := fun p : Set.Ioc (0 : ℝ) T × ℝ ↦ (p.1.1, p.2))
          (continuousAt_heatKernel_conv hu₀_meas hu₀_bd ht.1 x) hmap
      have hF_cont : ContinuousOn (Function.uncurry fun s y ↦ g (mildUnweight lam v s y))
          (Set.Ioc 0 T ×ˢ Set.univ) :=
        hg_cont.comp_continuousOn (continuousOn_mildUnweight lam v)
      exact hexp.mul (hheat.sub (continuous_duhamel hF_cont (fun _ _ _ ↦ hg_bd _))))
    (M + 2 * (Classical.choose integral_abs_deriv_heatKernel_le) * B₀ * √T)
    (fun ⟨⟨t, ht⟩, x⟩ ↦ by
      have hC₁ := Classical.choose_spec integral_abs_deriv_heatKernel_le
      have hB₀ : 0 ≤ B₀ := (abs_nonneg _).trans (hg_bd 0)
      have h1 : |(TauCeti.heatKernel t ⋆ u₀) x| ≤ M :=
        TauCeti.norm_heatKernel_convolution_le (g := u₀) ht.1
          (by simpa only [Real.norm_eq_abs] using hu₀_bd) x
      have h2 : |∫ s in (0 : ℝ)..t, heatDerivConv (t - s)
            (fun y ↦ g (mildUnweight lam v s y)) x| ≤
          2 * (Classical.choose integral_abs_deriv_heatKernel_le) * B₀ * √T := by
        have h := abs_integral_duhamel_le (F := fun s y ↦ g (mildUnweight lam v s y))
          hC₁.2 hB₀ ht.1.le le_rfl (fun _ _ _ ↦ hg_bd _) x
        rw [sub_zero, sub_self, Real.sqrt_zero, mul_zero, sub_zero] at h
        have hsq : √t ≤ √T := Real.sqrt_le_sqrt ht.2
        have hC0 : 0 ≤ Classical.choose integral_abs_deriv_heatKernel_le := hC₁.1.le
        exact (by linarith : _ ≤
          2 * (Classical.choose integral_abs_deriv_heatKernel_le) * B₀ * √t).trans
          (by gcongr)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
      calc Real.exp (-lam * t) * |(TauCeti.heatKernel t ⋆ u₀) x - _|
          ≤ 1 * |(TauCeti.heatKernel t ⋆ u₀) x - _| :=
            mul_le_mul_of_nonneg_right hexp (abs_nonneg _)
        _ ≤ |(TauCeti.heatKernel t ⋆ u₀) x| +
            |∫ s in (0 : ℝ)..t, heatDerivConv (t - s) (fun y ↦ g (mildUnweight lam v s y)) x| := by
            rw [one_mul]; exact abs_sub _ _
        _ ≤ M + 2 * (Classical.choose integral_abs_deriv_heatKernel_le) * B₀ * √T :=
            add_le_add h1 h2)

private lemma contractingWith_mildOp {g u₀ : ℝ → ℝ} {B₀ M T : ℝ} {L : ℝ≥0}
    (hg_bd : ∀ s, |g s| ≤ B₀) (hg_lip : LipschitzWith L g)
    (hu₀_meas : AEStronglyMeasurable u₀ volume) (hu₀_bd : ∀ᵐ x, |u₀ x| ≤ M)
    {lam : ℝ} (hlam : 0 < lam)
    (hlam_bd : ∀ t > 0,
      (Classical.choose integral_abs_deriv_heatKernel_le) * (L : ℝ) *
        ∫ r in (0 : ℝ)..t, r ^ (-(1 / 2 : ℝ)) * Real.exp (-lam * r) ≤ 1 / 2) :
    ContractingWith (1 / 2 : ℝ≥0)
      (mildOp (T := T) hg_lip.continuous hg_bd hu₀_meas hu₀_bd lam hlam) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
  rw [BoundedContinuousFunction.dist_le (by positivity)]
  intro ⟨⟨t, ht⟩, x⟩
  set C₁ := Classical.choose integral_abs_deriv_heatKernel_le
  have hC₁ := Classical.choose_spec integral_abs_deriv_heatKernel_le
  have hF1_cont : ContinuousOn (Function.uncurry fun s y ↦ g (mildUnweight lam v₁ s y))
      (Set.Ioc 0 T ×ˢ Set.univ) :=
    hg_lip.continuous.comp_continuousOn (continuousOn_mildUnweight lam v₁)
  have hF2_cont : ContinuousOn (Function.uncurry fun s y ↦ g (mildUnweight lam v₂ s y))
      (Set.Ioc 0 T ×ˢ Set.univ) :=
    hg_lip.continuous.comp_continuousOn (continuousOn_mildUnweight lam v₂)
  have hi1 := intervalIntegrable_duhamel hF1_cont (fun _ _ _ ↦ hg_bd _) ht le_rfl ht.1.le le_rfl x
  have hi2 := intervalIntegrable_duhamel hF2_cont (fun _ _ _ ↦ hg_bd _) ht le_rfl ht.1.le le_rfl x
  have hdiff :
      (mildOp (T := T) hg_lip.continuous hg_bd hu₀_meas hu₀_bd lam hlam v₁ (⟨t, ht⟩, x)) -
      (mildOp (T := T) hg_lip.continuous hg_bd hu₀_meas hu₀_bd lam hlam v₂ (⟨t, ht⟩, x)) =
      Real.exp (-lam * t) * ∫ s in (0 : ℝ)..t,
          (heatDerivConv (t - s) (fun y ↦ g (mildUnweight lam v₂ s y)) x -
           heatDerivConv (t - s) (fun y ↦ g (mildUnweight lam v₁ s y)) x) := by
    simp only [mildOp, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    rw [intervalIntegral.integral_sub hi2 hi1]; ring
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hdom : IntervalIntegrable
      (fun s : ℝ ↦ C₁ * (L : ℝ) * dist v₁ v₂ * (t - s) ^ (-(1 / 2 : ℝ)) * Real.exp (lam * s))
      volume 0 t := by
    have hexp_c : Continuous (fun s : ℝ ↦ Real.exp (lam * s)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    simpa [mul_assoc] using
      ((intervalIntegrable_rpow_neg_half_sub 0 t t).mul_continuousOn hexp_c.continuousOn).const_mul
        (C₁ * (L : ℝ) * dist v₁ v₂)
  have hint_le :
      |∫ s in (0 : ℝ)..t,
        (heatDerivConv (t - s) (fun y ↦ g (mildUnweight lam v₂ s y)) x -
         heatDerivConv (t - s) (fun y ↦ g (mildUnweight lam v₁ s y)) x)| ≤
      ∫ s in (0 : ℝ)..t,
        C₁ * (L : ℝ) * dist v₁ v₂ * (t - s) ^ (-(1 / 2 : ℝ)) * Real.exp (lam * s) := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1.le ?_ hdom
    filter_upwards [show ∀ᵐ s : ℝ, s ≠ t by rw [ae_iff]; simp] with s hsne hsIoc
    have hts : 0 < t - s := by linarith [lt_of_le_of_ne hsIoc.2 hsne]
    have hsT : s ∈ Set.Ioc 0 T := ⟨hsIoc.1, hsIoc.2.trans ht.2⟩
    have hm1 : AEStronglyMeasurable (fun y ↦ g (mildUnweight lam v₂ s y)) volume :=
      (hF2_cont.comp_continuous (continuous_const.prodMk continuous_id)
        (fun _ ↦ ⟨hsT, trivial⟩)).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun y ↦ g (mildUnweight lam v₁ s y)) volume :=
      (hF1_cont.comp_continuous (continuous_const.prodMk continuous_id)
        (fun _ ↦ ⟨hsT, trivial⟩)).aestronglyMeasurable
    have hlip_s : ∀ᵐ y, |g (mildUnweight lam v₂ s y) - g (mildUnweight lam v₁ s y)| ≤
        (L : ℝ) * Real.exp (lam * s) * dist v₁ v₂ := Eventually.of_forall fun y ↦ by
      have hl := hg_lip.dist_le_mul (mildUnweight lam v₂ s y) (mildUnweight lam v₁ s y)
      rw [Real.dist_eq, Real.dist_eq] at hl
      have hu_diff : |mildUnweight lam v₂ s y - mildUnweight lam v₁ s y| ≤
          Real.exp (lam * s) * dist v₁ v₂ := by
        simp only [mildUnweight, dite_eq_left hsT, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hd : |v₂ (⟨s, hsT⟩, y) - v₁ (⟨s, hsT⟩, y)| ≤ dist v₁ v₂ := by
          rw [abs_sub_comm, ← Real.dist_eq]; exact BoundedContinuousFunction.dist_coe_le_dist _
        exact mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le
      calc |g (mildUnweight lam v₂ s y) - g (mildUnweight lam v₁ s y)|
          ≤ (L : ℝ) * |mildUnweight lam v₂ s y - mildUnweight lam v₁ s y| := hl
        _ ≤ (L : ℝ) * (Real.exp (lam * s) * dist v₁ v₂) :=
            mul_le_mul_of_nonneg_left hu_diff L.coe_nonneg
        _ = (L : ℝ) * Real.exp (lam * s) * dist v₁ v₂ := by ring
    calc ‖heatDerivConv (t - s) (fun y ↦ g (mildUnweight lam v₂ s y)) x -
            heatDerivConv (t - s) (fun y ↦ g (mildUnweight lam v₁ s y)) x‖
        ≤ (∫ z : ℝ, |deriv (TauCeti.heatKernel (t - s) : ℝ → ℝ) z|) *
            ((L : ℝ) * Real.exp (lam * s) * dist v₁ v₂) :=
          abs_heatDerivConv_sub_le hts hm1 hm2
            (Eventually.of_forall fun _ ↦ hg_bd _) (Eventually.of_forall fun _ ↦ hg_bd _) hlip_s x
      _ ≤ (C₁ * (t - s) ^ (-(1 / 2 : ℝ))) * ((L : ℝ) * Real.exp (lam * s) * dist v₁ v₂) :=
          mul_le_mul_of_nonneg_right (hC₁.2 (t - s) hts) (by positivity)
      _ = C₁ * (L : ℝ) * dist v₁ v₂ * (t - s) ^ (-(1 / 2 : ℝ)) * Real.exp (lam * s) := by ring
  set J : ℝ := ∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) * Real.exp (lam * s)
  have hmul : ∫ s in (0 : ℝ)..t,
        C₁ * (L : ℝ) * dist v₁ v₂ * (t - s) ^ (-(1 / 2 : ℝ)) * Real.exp (lam * s) =
      C₁ * (L : ℝ) * dist v₁ v₂ * J := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext s; ring
  have hexp_in : Real.exp (-lam * t) * J =
      ∫ r in (0 : ℝ)..t, r ^ (-(1 / 2 : ℝ)) * Real.exp (-lam * r) := by
    rw [← intervalIntegral.integral_const_mul]
    have hrew : (fun s : ℝ ↦ Real.exp (-lam * t) *
          ((t - s) ^ (-(1 / 2 : ℝ)) * Real.exp (lam * s))) =
        fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ)) * Real.exp (-lam * (t - s)) := by
      ext s
      rw [show Real.exp (-lam * t) * ((t - s) ^ (-(1 / 2 : ℝ)) * Real.exp (lam * s)) =
          (t - s) ^ (-(1 / 2 : ℝ)) * (Real.exp (-lam * t) * Real.exp (lam * s)) by ring,
        ← Real.exp_add]; congr 2; ring
    rw [hrew, intervalIntegral.integral_comp_sub_left
      (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ)) * Real.exp (-lam * r)) t]; simp
  calc Real.exp (-lam * t) * |∫ s in (0 : ℝ)..t, _|
      ≤ Real.exp (-lam * t) * (C₁ * (L : ℝ) * dist v₁ v₂ * J) :=
        hmul ▸ mul_le_mul_of_nonneg_left hint_le (Real.exp_pos _).le
    _ = (C₁ * (L : ℝ) * (Real.exp (-lam * t) * J)) * dist v₁ v₂ := by ring
    _ ≤ (1 / 2 : ℝ) * dist v₁ v₂ := by
        rw [hexp_in]; exact mul_le_mul_of_nonneg_right (hlam_bd t ht.1) dist_nonneg
    _ = ↑(1 / 2 : ℝ≥0) * dist v₁ v₂ := by norm_num

private lemma isMildViscousSol_eq_fixedPoint {g u₀ : ℝ → ℝ} {B₀ M T lam : ℝ} {L : ℝ≥0}
    (hg_bd : ∀ s, |g s| ≤ B₀) (hg_lip : LipschitzWith L g)
    (hu₀_meas : AEStronglyMeasurable u₀ volume) (hu₀_bd : ∀ᵐ x, |u₀ x| ≤ M)
    (hT : 0 < T) (hlam : 0 < lam)
    (hlam_bd : ∀ t > 0, (Classical.choose integral_abs_deriv_heatKernel_le) * (L : ℝ) *
      ∫ r in (0 : ℝ)..t, r ^ (-(1 / 2 : ℝ)) * Real.exp (-lam * r) ≤ 1 / 2)
    {u : ℝ → ℝ → ℝ} (hu : IsMildViscousSol g u₀ u) {s : ℝ} (hs : s ∈ Set.Ioc 0 T) (y : ℝ) :
    u s y = Real.exp (lam * s) * ContractingWith.fixedPoint
      (mildOp (T := T) hg_lip.continuous hg_bd hu₀_meas hu₀_bd lam hlam)
      (contractingWith_mildOp hg_bd hg_lip hu₀_meas hu₀_bd hlam hlam_bd) (⟨s, hs⟩, y) := by
  obtain ⟨hcont, B, hB⟩ := hu.2.1 T hT
  set v : BoundedContinuousFunction (Set.Ioc (0 : ℝ) T × ℝ) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p : Set.Ioc (0 : ℝ) T × ℝ ↦ Real.exp (-lam * p.1.1) * u p.1.1 p.2)
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).mul
        (hcont.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
          (fun p ↦ ⟨p.1.2, trivial⟩))) (max B 0)
      (fun ⟨⟨r, hr⟩, z⟩ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (-lam * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hr.1])
        exact (mul_le_mul_of_nonneg_right hexp (abs_nonneg _)).trans
          (by rw [one_mul]; exact (hB r hr z).trans (le_max_left _ _)))
  have hv_fix : Function.IsFixedPt
      (mildOp (T := T) hg_lip.continuous hg_bd hu₀_meas hu₀_bd lam hlam) v := by
    ext ⟨⟨r, hr⟩, z⟩
    simp only [mildOp, BoundedContinuousFunction.coe_ofNormedAddCommGroup, v]
    have heq_int : ∫ τ in (0 : ℝ)..r,
          heatDerivConv (r - τ) (fun w ↦ g (mildUnweight lam v τ w)) z =
        ∫ τ in (0 : ℝ)..r, heatDerivConv (r - τ) (fun w ↦ g (u τ w)) z := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ ?_)
      rw [Set.uIoc_of_le hr.1.le] at hτ
      have hτT : τ ∈ Set.Ioc 0 T := ⟨hτ.1, hτ.2.trans hr.2⟩
      congr 1; ext w
      simp only [mildUnweight, dite_eq_left hτT, v,
        BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      rw [← mul_assoc, ← Real.exp_add]; simp
    rw [heq_int, ← hu.2.2 r hr.1 z]
  rw [← (contractingWith_mildOp hg_bd hg_lip hu₀_meas hu₀_bd hlam hlam_bd).fixedPoint_unique hv_fix]
  simp only [v, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
  rw [← mul_assoc, ← Real.exp_add]; simp

/-- Uniqueness of mild viscous solutions on `(0, ∞) × ℝ` for globally bounded Lipschitz fluxes. -/
theorem isMildViscousSol_unique {g u₀ : ℝ → ℝ} {B₀ M : ℝ} {L : ℝ≥0}
    (hg_bd : ∀ s, |g s| ≤ B₀) (hg_lip : LipschitzWith L g)
    (hu₀_meas : AEStronglyMeasurable u₀ volume) (hu₀_bd : ∀ᵐ x, |u₀ x| ≤ M)
    {u₁ u₂ : ℝ → ℝ → ℝ} (hu₁ : IsMildViscousSol g u₀ u₁) (hu₂ : IsMildViscousSol g u₀ u₂)
    {t : ℝ} (ht : 0 < t) (x : ℝ) : u₁ t x = u₂ t x := by
  have hC₁ := Classical.choose_spec integral_abs_deriv_heatKernel_le
  obtain ⟨lam, hlam, hlam_bd⟩ := exists_weight_rpow_exp_le
    (A := Classical.choose integral_abs_deriv_heatKernel_le * (L : ℝ))
    (mul_nonneg hC₁.1.le L.coe_nonneg)
  rw [isMildViscousSol_eq_fixedPoint hg_bd hg_lip hu₀_meas hu₀_bd ht hlam hlam_bd hu₁ ⟨ht,
    le_rfl⟩ x,
    isMildViscousSol_eq_fixedPoint hg_bd hg_lip hu₀_meas hu₀_bd ht hlam hlam_bd hu₂ ⟨ht, le_rfl⟩ x]

/-- Global existence and uniqueness on `(0, ∞) × ℝ` of the mild viscous conservation law
solution for any globally bounded Lipschitz flux `g` and essentially bounded initial datum `u₀`. -/
theorem exists_unique_isMildViscousSol {g u₀ : ℝ → ℝ} {B₀ M : ℝ} {L : ℝ≥0}
    (hg_bd : ∀ s, |g s| ≤ B₀) (hg_lip : LipschitzWith L g)
    (hu₀_meas : AEStronglyMeasurable u₀ volume) (hu₀_bd : ∀ᵐ x, |u₀ x| ≤ M) :
    (∃ u, IsMildViscousSol g u₀ u) ∧
    (∀ u₁ u₂, IsMildViscousSol g u₀ u₁ → IsMildViscousSol g u₀ u₂ →
      ∀ t > 0, ∀ x : ℝ, u₁ t x = u₂ t x) := by
  refine ⟨?_, fun u₁ u₂ hu₁ hu₂ t ht x ↦
    isMildViscousSol_unique hg_bd hg_lip hu₀_meas hu₀_bd hu₁ hu₂ ht x⟩
  have hC₁ := Classical.choose_spec integral_abs_deriv_heatKernel_le
  obtain ⟨lam, hlam, hlam_bd⟩ := exists_weight_rpow_exp_le
    (A := Classical.choose integral_abs_deriv_heatKernel_le * (L : ℝ))
    (mul_nonneg hC₁.1.le L.coe_nonneg)
  let vSol : ∀ (T : ℝ), BoundedContinuousFunction (Set.Ioc (0 : ℝ) T × ℝ) ℝ :=
    fun T ↦ ContractingWith.fixedPoint
      (mildOp (T := T) hg_lip.continuous hg_bd hu₀_meas hu₀_bd lam hlam)
      (contractingWith_mildOp hg_bd hg_lip hu₀_meas hu₀_bd hlam hlam_bd)
  have hvSol_fix : ∀ T : ℝ, Function.IsFixedPt
      (mildOp (T := T) hg_lip.continuous hg_bd hu₀_meas hu₀_bd lam hlam) (vSol T) := fun T ↦
    ContractingWith.fixedPoint_isFixedPt
      (contractingWith_mildOp hg_bd hg_lip hu₀_meas hu₀_bd hlam hlam_bd)
  have hvSol_compat : ∀ {T₁ T₂ : ℝ} (h12 : T₁ ≤ T₂) (s : ℝ) (hs : s ∈ Set.Ioc 0 T₁) (x : ℝ),
      vSol T₂ (⟨s, ⟨hs.1, hs.2.trans h12⟩⟩, x) = vSol T₁ (⟨s, hs⟩, x) := by
    intro T₁ T₂ h12
    set w : BoundedContinuousFunction (Set.Ioc (0 : ℝ) T₁ × ℝ) ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun p : Set.Ioc (0 : ℝ) T₁ × ℝ ↦ vSol T₂ (⟨p.1.1, ⟨p.1.2.1, p.1.2.2.trans h12⟩⟩, p.2))
        ((vSol T₂).continuous.comp
          (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd))
        ‖vSol T₂‖ (fun _ ↦ BoundedContinuousFunction.norm_coe_le_norm _ _)
    have hw_fix : Function.IsFixedPt
        (mildOp (T := T₁) hg_lip.continuous hg_bd hu₀_meas hu₀_bd lam hlam) w := by
      ext ⟨⟨s, hs⟩, x⟩
      have h2 := congrArg (fun f ↦ f (⟨s, ⟨hs.1, hs.2.trans h12⟩⟩, x)) (hvSol_fix T₂)
      simp only [mildOp, BoundedContinuousFunction.coe_ofNormedAddCommGroup, w] at h2 ⊢
      rw [← h2]; congr 2
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
      rw [Set.uIoc_of_le hs.1.le] at hr
      have hr₁ : r ∈ Set.Ioc 0 T₁ := ⟨hr.1, hr.2.trans hs.2⟩
      have hr₂ : r ∈ Set.Ioc 0 T₂ := ⟨hr₁.1, hr₁.2.trans h12⟩
      congr 1; ext y
      simp only [mildUnweight, dite_eq_left hr₁, dite_eq_left hr₂,
        BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    intro s hs x
    exact congrArg (fun f ↦ f (⟨s, hs⟩, x))
      ((contractingWith_mildOp hg_bd hg_lip hu₀_meas hu₀_bd hlam hlam_bd).fixedPoint_unique hw_fix)
  let u : ℝ → ℝ → ℝ := fun t x ↦ if ht : 0 < t then
      Real.exp (lam * t) * vSol ((⌊t⌋₊ : ℝ) + 1) (⟨t, ⟨ht, (Nat.lt_floor_add_one t).le⟩⟩, x)
    else u₀ x
  have hu_eq_on : ∀ {T s : ℝ} (hs : s ∈ Set.Ioc 0 T) (x : ℝ),
      u s x = Real.exp (lam * s) * vSol T (⟨s, hs⟩, x) := by
    intro T s hs x; simp only [u, dite_eq_left hs.1]
    rcases le_total ((⌊s⌋₊ : ℝ) + 1) T with hle | hle
    · rw [← hvSol_compat hle s ⟨hs.1, (Nat.lt_floor_add_one s).le⟩ x]
    · rw [hvSol_compat hle s hs x]
  refine ⟨u, by ext x; simp [u], fun T _ ↦ ⟨?_, Real.exp (lam * T) * ‖vSol T‖, fun s hs x ↦ ?_⟩, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict,
      show (Set.Ioc 0 T ×ˢ (Set.univ : Set ℝ)).domRestrict (Function.uncurry u) =
        fun p ↦ Real.exp (lam * p.1.1) * vSol T (⟨p.1.1, p.2.1⟩, p.1.2) from
      funext fun ⟨⟨s, x⟩, ⟨hs, _⟩⟩ ↦ hu_eq_on hs x]
    exact (Real.continuous_exp.comp
      (continuous_const.mul (continuous_fst.comp continuous_subtype_val))).mul
      ((vSol T).continuous.comp (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)))
  · rw [hu_eq_on hs x, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hs.2]))
      (by rw [← Real.norm_eq_abs]; exact BoundedContinuousFunction.norm_coe_le_norm _ _)
      (abs_nonneg _) (Real.exp_pos _).le
  · intro t ht x
    have hfix := congrArg (fun f ↦ f (⟨t, ⟨ht, le_rfl⟩⟩, x)) (hvSol_fix t)
    simp only [mildOp, BoundedContinuousFunction.coe_ofNormedAddCommGroup] at hfix
    rw [hu_eq_on ⟨ht, le_rfl⟩ x, ← hfix, ← mul_assoc, ← Real.exp_add,
      show lam * t + -lam * t = 0 by ring, Real.exp_zero, one_mul]
    congr 1; refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [Set.uIoc_of_le ht.le] at hs; congr 1; ext y
    rw [mildUnweight, dite_eq_left hs, hu_eq_on hs y]

/-! ### Initial trace convergence, semigroup restart, and continuity up to `t = 0` -/

/-- Local `L^1` convergence of a mild viscous solution `u(t, ·)` to its initial datum `u₀`
as `t → 0⁺`. -/
theorem isMildViscousSol_tendsto_zero {g u₀ : ℝ → ℝ} {B₀ M : ℝ} (hg_bd : ∀ s, |g s| ≤ B₀)
    (hu₀_meas : AEStronglyMeasurable u₀ volume) (hu₀_bd : ∀ᵐ x, |u₀ x| ≤ M)
    {u : ℝ → ℝ → ℝ} (hu : IsMildViscousSol g u₀ u) {K : Set ℝ} (hK : IsCompact K) :
    Tendsto (fun t ↦ eLpNorm (fun x ↦ u t x - u₀ x) 1 (volume.restrict K)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C₁, hC₁, hC₁_bd⟩ := integral_abs_deriv_heatKernel_le
  have hB₀ : 0 ≤ B₀ := (abs_nonneg _).trans (hg_bd 0)
  have hpart1 := tendsto_eLpNorm_heatKernel_conv_zero hu₀_meas hu₀_bd hK
  have hpart2 : Tendsto
      (fun t ↦ eLpNorm (fun x ↦ u t x - (TauCeti.heatKernel t ⋆ u₀) x) 1 (volume.restrict K))
      (𝓝[>] 0) (𝓝 0) := by
    have htail : Tendsto
        (fun t : ℝ ↦ volume K * ENNReal.ofReal (2 * C₁ * B₀ * √t)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ 2 * C₁ * B₀ * √t) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).const_mul _
      have h1 : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (2 * C₁ * B₀ * √t)) (𝓝[>] 0) (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp h0
      simpa using ENNReal.Tendsto.const_mul h1 (Or.inr (hK.measure_lt_top (μ := volume)).ne)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have huc : Continuous (u t) := (hu.2.1 t ht).1.comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ ↦ ⟨⟨ht, le_rfl⟩, trivial⟩)
    have hkc : Continuous (TauCeti.heatKernel t ⋆ u₀) :=
      (TauCeti.contDiff_heatKernel_convolution ht
        (by simpa only [Real.norm_eq_abs] using hu₀_bd)).continuous
    have hbd : ∀ᵐ x ∂volume.restrict K,
        ‖u t x - (TauCeti.heatKernel t ⋆ u₀) x‖ ≤ 2 * C₁ * B₀ * √t :=
      Eventually.of_forall fun x ↦ by
        rw [hu.2.2 t ht x, sub_sub_cancel_left, Real.norm_eq_abs, abs_neg]
        have h := abs_integral_duhamel_le (F := fun s y ↦ g (u s y)) hC₁_bd hB₀ ht.le le_rfl
          (fun _ _ _ ↦ hg_bd _) x
        rw [sub_zero, sub_self, Real.sqrt_zero, mul_zero, sub_zero] at h; linarith
    simpa [Measure.restrict_apply_univ] using eLpNorm_le_of_ae_bound (p := 1)
      (f := fun x ↦ u t x - (TauCeti.heatKernel t ⋆ u₀) x) (huc.sub hkc).aestronglyMeasurable hbd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hpart1.add hpart2) (Eventually.of_forall fun _ ↦ zero_le)
    (Eventually.of_forall fun t ↦ ?_)
  rw [show (fun x ↦ u t x - u₀ x) = (fun x ↦ (TauCeti.heatKernel t ⋆ u₀) x - u₀ x) +
      (fun x ↦ u t x - (TauCeti.heatKernel t ⋆ u₀) x) by ext x; simp only [Pi.add_apply]; ring]
  exact eLpNorm_add_le le_rfl

private lemma heatKernel_conv_integral_swap {r₁ B : ℝ} (hr₁ : 0 < r₁)
    {K : ℝ → ℝ} (hKc : Continuous K) (hKi : Integrable K)
    {g : ℝ → ℝ} (hg : AEStronglyMeasurable g volume) (hB : ∀ᵐ z, |g z| ≤ B) (x : ℝ) :
    (TauCeti.heatKernel r₁ ⋆ (fun y ↦ ∫ z : ℝ, K (y - z) * g z)) x =
      ∫ z : ℝ, (∫ y : ℝ, TauCeti.heatKernel r₁ (x - y) * K (y - z)) * g z := by
  rw [heatKernel_conv_eq_integral_sub]
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun y z : ℝ ↦ TauCeti.heatKernel r₁ (x - y) * (K (y - z) * g z))
      (volume.prod volume) :=
    (((TauCeti.contDiff_heatKernel r₁ (k := (0 : WithTop ℕ∞))).continuous).comp
      (continuous_const.sub continuous_fst)).aestronglyMeasurable.mul
      ((hKc.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
        (hg.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_snd
          (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))))
  have hint_prod : Integrable
      (Function.uncurry fun y z : ℝ ↦ TauCeti.heatKernel r₁ (x - y) * (K (y - z) * g z))
      (volume.prod volume) := by
    rw [MeasureTheory.integrable_prod_iff hmeas]
    refine ⟨Eventually.of_forall fun y ↦
      (integrable_kernel_sub_mul hKc hKi hg hB y).const_mul (TauCeti.heatKernel r₁ (x - y)), ?_⟩
    set I_K : ℝ := ∫ w : ℝ, |K w|
    refine (((TauCeti.integrable_heatKernel hr₁).comp_sub_left x).mul_const (I_K * B)).mono'
      (hmeas.norm.integral_prod_right') (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have h1 := ((integrable_kernel_sub_mul hKc hKi hg hB y).const_mul
      (TauCeti.heatKernel r₁ (x - y))).norm
    have h2 : Integrable
        (fun z : ℝ ↦ TauCeti.heatKernel r₁ (x - y) * (|K (y - z)| * B)) volume := by
      simpa [Real.norm_eq_abs] using ((hKi.norm.comp_sub_left y).mul_const B).const_mul
        (TauCeti.heatKernel r₁ (x - y))
    calc ∫ z : ℝ, ‖TauCeti.heatKernel r₁ (x - y) * (K (y - z) * g z)‖
        ≤ ∫ z : ℝ, TauCeti.heatKernel r₁ (x - y) * (|K (y - z)| * B) := by
          refine integral_mono_ae h1 h2 (hB.mono fun z hz ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (TauCeti.heatKernel_pos hr₁ _)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hz (abs_nonneg _)) (TauCeti.heatKernel_pos hr₁ _).le
      _ = TauCeti.heatKernel r₁ (x - y) * (I_K * B) := by
          rw [integral_const_mul, integral_mul_const,
            MeasureTheory.integral_sub_left_eq_self (fun w ↦ |K w|) volume y]
  calc ∫ y : ℝ, TauCeti.heatKernel r₁ (x - y) * ∫ z : ℝ, K (y - z) * g z
      = ∫ y : ℝ, ∫ z : ℝ, TauCeti.heatKernel r₁ (x - y) * (K (y - z) * g z) := by
        congr 1; ext y; rw [← integral_const_mul]
    _ = ∫ z : ℝ, ∫ y : ℝ, TauCeti.heatKernel r₁ (x - y) * (K (y - z) * g z) :=
        MeasureTheory.integral_integral_swap hint_prod
    _ = ∫ z : ℝ, (∫ y : ℝ, TauCeti.heatKernel r₁ (x - y) * K (y - z)) * g z := by
        congr 1; ext z; rw [← integral_mul_const]; congr 1; ext y; ring

private lemma heatKernel_conv_heatKernel_conv {r₁ r₂ B : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {g : ℝ → ℝ} (hg : AEStronglyMeasurable g volume) (hB : ∀ᵐ z, |g z| ≤ B) (x : ℝ) :
    (TauCeti.heatKernel r₁ ⋆ (TauCeti.heatKernel r₂ ⋆ g)) x =
      (TauCeti.heatKernel (r₁ + r₂) ⋆ g) x := by
  have heq : (TauCeti.heatKernel r₂ ⋆ g) = fun y ↦ ∫ z : ℝ, TauCeti.heatKernel r₂ (y - z) * g z :=
    funext (heatKernel_conv_eq_integral_sub r₂ g)
  rw [heq, heatKernel_conv_integral_swap hr₁
    (TauCeti.contDiff_heatKernel r₂ (k := (0 : WithTop ℕ∞))).continuous
    (TauCeti.integrable_heatKernel hr₂) hg hB x, heatKernel_conv_eq_integral_sub]
  congr 1; ext z; congr 1
  have hsemi := congrFun (TauCeti.heatKernel_convolution_heatKernel (E := ℝ) hr₁ hr₂) (x - z)
  rw [← hsemi, heatKernel_conv_eq_integral_sub, ← MeasureTheory.integral_add_right_eq_self
    (fun w ↦ TauCeti.heatKernel r₁ (x - z - w) * TauCeti.heatKernel r₂ w) (-z)]
  congr 1; ext y; ring_nf

private lemma heatKernel_conv_heatDerivConv {r₁ r₂ B : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {g : ℝ → ℝ} (hg : AEStronglyMeasurable g volume) (hB : ∀ᵐ z, |g z| ≤ B) (x : ℝ) :
    (TauCeti.heatKernel r₁ ⋆ heatDerivConv r₂ g) x = heatDerivConv (r₁ + r₂) g x := by
  rw [heatDerivConv_def, heatKernel_conv_integral_swap hr₁ (continuous_deriv_heatKernel hr₂)
    (integrable_deriv_heatKernel hr₂) hg hB x, heatDerivConv_apply]
  congr 1; ext z; congr 1
  have hker : ∫ y : ℝ, TauCeti.heatKernel r₁ (x - y) *
        deriv (TauCeti.heatKernel r₂ : ℝ → ℝ) (y - z) =
      heatDerivConv r₂ (TauCeti.heatKernel r₁ : ℝ → ℝ) (x - z) := by
    rw [heatDerivConv_apply, ← MeasureTheory.integral_sub_left_eq_self
      (fun w ↦ deriv (TauCeti.heatKernel r₂ : ℝ → ℝ) (x - z - w) * TauCeti.heatKernel r₁ w)
      volume x]
    congr 1; ext y; rw [show x - z - (x - y) = y - z by ring, mul_comm]
  rw [hker, ← heatDerivConv_eq_deriv_heatConv hr₂
    (TauCeti.contDiff_heatKernel r₁ (k := (0 : WithTop ℕ∞))).continuous.aestronglyMeasurable
    (Eventually.of_forall fun w ↦ by
      rw [abs_of_pos (TauCeti.heatKernel_pos hr₁ w)]; exact TauCeti.heatKernel_le hr₁ w),
    TauCeti.heatKernel_convolution_heatKernel hr₂ hr₁, add_comm r₂ r₁]

/-- Semigroup restart property for mild viscous solutions at any positive intermediate time `a`. -/
theorem isMildViscousSol_restart {g u₀ : ℝ → ℝ} {B₀ M : ℝ}
    (hg_cont : Continuous g) (hg_bd : ∀ s, |g s| ≤ B₀)
    (hu₀_meas : AEStronglyMeasurable u₀ volume) (hu₀_bd : ∀ᵐ x, |u₀ x| ≤ M)
    {u : ℝ → ℝ → ℝ} (hu : IsMildViscousSol g u₀ u)
    {a t : ℝ} (ha : 0 < a) (hat : a < t) (x : ℝ) :
    u t x = (TauCeti.heatKernel (t - a) ⋆ u a) x -
      ∫ s in a..t, heatDerivConv (t - s) (fun y ↦ g (u s y)) x := by
  have ht : 0 < t := ha.trans hat
  have hta : 0 < t - a := sub_pos.mpr hat
  have hB₀ : 0 ≤ B₀ := (abs_nonneg _).trans (hg_bd 0)
  obtain ⟨C₁, hC₁, hC₁_bd⟩ := integral_abs_deriv_heatKernel_le
  have hF_cont : ContinuousOn (Function.uncurry fun s y ↦ g (u s y)) (Set.Ioc 0 t ×ˢ Set.univ) :=
    hg_cont.comp_continuousOn (hu.2.1 t ht).1
  have hF_cont_a : ContinuousOn (Function.uncurry fun s y ↦ g (u s y)) (Set.Ioc 0 a ×ˢ Set.univ) :=
    hg_cont.comp_continuousOn (hu.2.1 a ha).1
  have hsplit : ∫ s in (0 : ℝ)..t, heatDerivConv (t - s) (fun y ↦ g (u s y)) x =
      (∫ s in (0 : ℝ)..a, heatDerivConv (t - s) (fun y ↦ g (u s y)) x) +
      (∫ s in a..t, heatDerivConv (t - s) (fun y ↦ g (u s y)) x) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_duhamel hF_cont (fun _ _ _ ↦ hg_bd _) ⟨ht, le_rfl⟩ le_rfl ha.le hat.le x)
      (intervalIntegrable_duhamel hF_cont (fun _ _ _ ↦ hg_bd _) ⟨ht, le_rfl⟩
        ha.le hat.le le_rfl x)).symm
  have hua_conv : (TauCeti.heatKernel (t - a) ⋆ u a) x =
      (TauCeti.heatKernel (t - a) ⋆ (TauCeti.heatKernel a ⋆ u₀)) x -
        ∫ y : ℝ, TauCeti.heatKernel (t - a) (x - y) *
          ∫ s in (0 : ℝ)..a, heatDerivConv (a - s) (fun z ↦ g (u s z)) y := by
    rw [heatKernel_conv_eq_integral_sub, heatKernel_conv_eq_integral_sub]
    have hKc : Continuous (TauCeti.heatKernel (t - a) : ℝ → ℝ) :=
      (TauCeti.contDiff_heatKernel (E := ℝ) (t - a) (k := (0 : WithTop ℕ∞))).continuous
    have h1 := integrable_kernel_sub_mul hKc (TauCeti.integrable_heatKernel hta)
      (TauCeti.contDiff_heatKernel_convolution (g := u₀) ha
        (by simpa only [Real.norm_eq_abs] using hu₀_bd)).continuous.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ TauCeti.norm_heatKernel_convolution_le (g := u₀) ha
        (by simpa only [Real.norm_eq_abs] using hu₀_bd) y) x
    have h2 : Integrable (fun y : ℝ ↦ TauCeti.heatKernel (t - a) (x - y) *
          ∫ s in (0 : ℝ)..a, heatDerivConv (a - s) (fun z ↦ g (u s z)) y) volume := by
      have hc : Continuous (fun y : ℝ ↦
          ∫ s in (0 : ℝ)..a, heatDerivConv (a - s) (fun z ↦ g (u s z)) y) :=
        (continuous_duhamel hF_cont_a (fun _ _ _ ↦ hg_bd _)).comp
          ((continuous_const (y := (⟨a, ⟨ha, le_rfl⟩⟩ : Set.Ioc (0 : ℝ) a))).prodMk continuous_id)
      refine integrable_kernel_sub_mul (B := 2 * C₁ * B₀ * √a) hKc
        (TauCeti.integrable_heatKernel hta) hc.aestronglyMeasurable
        (Eventually.of_forall fun y ↦ ?_) x
      have h := abs_integral_duhamel_le (F := fun s z ↦ g (u s z)) hC₁_bd hB₀ ha.le le_rfl
        (fun _ _ _ ↦ hg_bd _) y
      rw [sub_zero, sub_self, Real.sqrt_zero, mul_zero, sub_zero] at h; linarith
    rw [← integral_sub h1 h2]; congr 1; ext y; rw [hu.2.2 a ha y]; ring
  have hswap :
      (∫ y : ℝ, TauCeti.heatKernel (t - a) (x - y) *
        ∫ s in (0 : ℝ)..a, heatDerivConv (a - s) (fun z ↦ g (u s z)) y) =
      ∫ s in (0 : ℝ)..a, heatDerivConv (t - s) (fun z ↦ g (u s z)) x := by
    have hIoo : ∀ f : ℝ → ℝ, ∫ s in (0 : ℝ)..a, f s = ∫ s in Set.Ioo 0 a, f s := fun f ↦ by
      rw [intervalIntegral.integral_of_le ha.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    simp_rw [hIoo]
    have hres : (volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Set.Ioo 0 a)) =
        ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
          ((Set.univ : Set ℝ) ×ˢ Set.Ioo 0 a) := by
      simpa [Measure.restrict_univ] using Measure.prod_restrict
        (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) (Set.univ : Set ℝ) (Set.Ioo 0 a)
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun y s : ℝ ↦
          TauCeti.heatKernel (t - a) (x - y) * heatDerivConv (a - s) (fun z ↦ g (u s z)) y)
        (volume.prod (volume.restrict (Set.Ioo 0 a))) := by
      have hG := continuous_heatDerivConv_of_continuousOn hF_cont_a (fun _ _ _ ↦ hg_bd _)
      have hcont : ContinuousOn (Function.uncurry fun y s : ℝ ↦
            TauCeti.heatKernel (t - a) (x - y) * heatDerivConv (a - s) (fun z ↦ g (u s z)) y)
          (Set.univ ×ˢ Set.Ioo 0 a) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hc1 : Continuous (fun p : (Set.univ : Set ℝ) ×ˢ Set.Ioo 0 a ↦
            TauCeti.heatKernel (t - a) (x - p.1.1)) :=
          ((TauCeti.contDiff_heatKernel (t - a) (k := (0 : WithTop ℕ∞))).continuous).comp
            (continuous_const.sub (continuous_fst.comp continuous_subtype_val))
        have hmap : Continuous (fun p : (Set.univ : Set ℝ) ×ˢ Set.Ioo 0 a ↦
            ((⟨a - p.1.2, sub_pos.mpr p.2.2.2⟩ : Set.Ioi (0 : ℝ)),
             (⟨p.1.2, ⟨p.2.2.1, p.2.2.2.le⟩⟩ : Set.Ioc (0 : ℝ) a), p.1.1)) :=
          ((continuous_const.sub (continuous_snd.comp continuous_subtype_val)).subtype_mk _).prodMk
            (((continuous_snd.comp continuous_subtype_val).subtype_mk _).prodMk
              (continuous_fst.comp continuous_subtype_val))
        exact hc1.mul (hG.comp hmap)
      rw [hres]; exact hcont.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Ioo)
    have hprod_int : Integrable
        (Function.uncurry fun y s : ℝ ↦
          TauCeti.heatKernel (t - a) (x - y) * heatDerivConv (a - s) (fun z ↦ g (u s z)) y)
        (volume.prod (volume.restrict (Set.Ioo 0 a))) := by
      have hdom2 : Integrable (fun s : ℝ ↦ C₁ * B₀ * (a - s) ^ (-(1 / 2 : ℝ)))
          (volume.restrict (Set.Ioo 0 a)) := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mp
          ((intervalIntegrable_rpow_neg_half_sub 0 a a).const_mul (C₁ * B₀))
      refine (((TauCeti.integrable_heatKernel hta).comp_sub_left x).mul_prod hdom2).mono' hmeas ?_
      rw [hres]
      refine (ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioo)).mono fun ⟨y, s⟩
          ⟨_, hs⟩ ↦ ?_
      dsimp only [Function.uncurry]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos hta _)]
      exact mul_le_mul_of_nonneg_left
        (abs_heatDerivConv_le_rpow (sub_pos.mpr hs.2) hB₀ hC₁_bd (fun _ ↦ hg_bd _) y)
        (TauCeti.heatKernel_pos hta _).le
    have hpt : ∀ s ∈ Set.Ioo 0 a,
        (∫ y : ℝ, TauCeti.heatKernel (t - a) (x - y) *
          heatDerivConv (a - s) (fun z ↦ g (u s z)) y) =
        heatDerivConv (t - s) (fun z ↦ g (u s z)) x := fun s hs ↦ by
      have hm : AEStronglyMeasurable (fun z ↦ g (u s z)) volume :=
        (hF_cont_a.comp_continuous (continuous_const.prodMk continuous_id)
          (fun _ ↦ ⟨⟨hs.1, hs.2.le⟩, trivial⟩)).aestronglyMeasurable
      have hker := heatKernel_conv_heatDerivConv hta (sub_pos.mpr hs.2) hm
        (Eventually.of_forall fun _ ↦ hg_bd _) x
      rw [show t - a + (a - s) = t - s by ring, heatKernel_conv_eq_integral_sub] at hker
      exact hker
    calc (∫ y : ℝ, TauCeti.heatKernel (t - a) (x - y) *
            ∫ s in Set.Ioo 0 a, heatDerivConv (a - s) (fun z ↦ g (u s z)) y)
        = ∫ y : ℝ, ∫ s in Set.Ioo 0 a,
            TauCeti.heatKernel (t - a) (x - y) * heatDerivConv (a - s) (fun z ↦ g (u s z)) y := by
          congr 1; ext y; rw [← integral_const_mul]
      _ = ∫ s in Set.Ioo 0 a, ∫ y : ℝ,
            TauCeti.heatKernel (t - a) (x - y) * heatDerivConv (a - s) (fun z ↦ g (u s z)) y :=
          MeasureTheory.integral_integral_swap hprod_int
      _ = ∫ s in Set.Ioo 0 a, heatDerivConv (t - s) (fun z ↦ g (u s z)) x :=
          setIntegral_congr_fun measurableSet_Ioo hpt
  have hsemi := heatKernel_conv_heatKernel_conv hta ha hu₀_meas hu₀_bd x
  rw [show t - a + a = t by ring] at hsemi
  rw [hu.2.2 t ht x, hsplit, hua_conv, hsemi, hswap]; ring

/-- Continuity of a mild viscous solution up to `t = 0` when the initial datum `u₀` is bounded
and uniformly continuous. -/
theorem isMildViscousSol_continuousOn_Icc_of_uniformContinuous {g u₀ : ℝ → ℝ} {B₀ M : ℝ}
    (hg_bd : ∀ s, |g s| ≤ B₀) (hu₀_uc : UniformContinuous u₀) (hu₀_bd : ∀ x, |u₀ x| ≤ M)
    {u : ℝ → ℝ → ℝ} (hu : IsMildViscousSol g u₀ u) {T : ℝ} (hT : 0 < T) :
    ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ) := by
  obtain ⟨C₁, hC₁, hC₁_bd⟩ := integral_abs_deriv_heatKernel_le
  have hB₀ : 0 ≤ B₀ := (abs_nonneg _).trans (hg_bd 0)
  intro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
  by_cases ht₀_pos : 0 < t₀
  · refine ((hu.2.1 T hT).1 (t₀, x₀) ⟨⟨ht₀_pos, ht₀.2⟩, trivial⟩).mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin]
    exact ⟨Set.Ioi 0 ×ˢ Set.univ, isOpen_Ioi.prod isOpen_univ, ⟨ht₀_pos, trivial⟩,
      fun ⟨_, _⟩ ⟨⟨h1, _⟩, ⟨⟨_, h2⟩, _⟩⟩ ↦ ⟨⟨h1, h2⟩, trivial⟩⟩
  · have ht₀_zero : t₀ = 0 := le_antisymm (le_of_not_gt ht₀_pos) ht₀.1
    subst ht₀_zero; rw [Metric.continuousWithinAt_iff]; intro ε hε
    have hheat_t := TauCeti.tendsto_heatKernel_convolution hu₀_uc.continuous.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by simpa only [Real.norm_eq_abs] using hu₀_bd y)
      hu₀_uc.continuous.continuousAt (x₀ := x₀)
    have hheat_mem : {p : ℝ × ℝ | |(TauCeti.heatKernel p.1 ⋆ u₀) p.2 - u₀ x₀| < ε / 2} ∈
        𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀ := by
      have h := (Metric.tendsto_nhds.mp hheat_t) (ε / 2) (by positivity)
      rw [Filter.eventually_iff] at h; simpa only [Real.dist_eq] using h
    obtain ⟨U₁, hU₁, U₂, hU₂, hU_sub⟩ := Filter.mem_prod_iff.mp hheat_mem
    obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.mem_nhdsWithin_iff.mp hU₁
    obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.mem_nhds_iff.mp hU₂
    obtain ⟨δ₃, hδ₃, hδ₃_bd⟩ := Metric.continuousAt_iff.mp hu₀_uc.continuous.continuousAt ε hε
    set K : ℝ := 2 * C₁ * B₀ + 1; have hK : 0 < K := by positivity
    set δ₄ : ℝ := (ε / (2 * K)) ^ 2; have hδ₄ : 0 < δ₄ := by positivity
    refine ⟨min (min δ₁ δ₂) (min δ₃ δ₄), lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄),
      fun ⟨t, x⟩ ⟨ht, _⟩ hdist ↦ ?_⟩
    have hd1 : dist t 0 < min (min δ₁ δ₂) (min δ₃ δ₄) := (le_max_left _ _).trans_lt hdist
    have hd2 : dist x x₀ < min (min δ₁ δ₂) (min δ₃ δ₄) := (le_max_right _ _).trans_lt hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1] at hd1
    have ht1 : t < δ₁ := hd1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have ht4 : t < δ₄ := hd1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hx2 : dist x x₀ < δ₂ := hd2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hx3 : dist x x₀ < δ₃ := hd2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    change dist (u t x) (u 0 x₀) < ε; rw [hu.1, Real.dist_eq]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [hu.1]; simpa [Real.dist_eq] using hδ₃_bd hx3
    · have h1 : |u t x - (TauCeti.heatKernel t ⋆ u₀) x| < ε / 2 := by
        rw [hu.2.2 t ht_pos x, sub_sub_cancel_left, abs_neg]
        have h := abs_integral_duhamel_le (F := fun s y ↦ g (u s y)) hC₁_bd hB₀ ht_pos.le le_rfl
          (fun _ _ _ ↦ hg_bd _) x
        rw [sub_zero, sub_self, Real.sqrt_zero, mul_zero, sub_zero] at h
        have hsq : √t ≤ ε / (2 * K) :=
          (Real.sqrt_le_sqrt ht4.le).trans_eq (Real.sqrt_sq (by positivity))
        have : 0 < ε / (2 * K) := by positivity
        calc |∫ s in (0 : ℝ)..t, heatDerivConv (t - s) (fun y ↦ g (u s y)) x|
            ≤ 2 * C₁ * B₀ * √t := by linarith
          _ ≤ 2 * C₁ * B₀ * (ε / (2 * K)) := by gcongr
          _ < K * (ε / (2 * K)) := by nlinarith
          _ = ε / 2 := by field_simp [hK.ne']
      have ht_ball : t ∈ Metric.ball (0 : ℝ) δ₁ := by
        rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht_pos.le]
      have h2 : |(TauCeti.heatKernel t ⋆ u₀) x - u₀ x₀| < ε / 2 :=
        hU_sub (Set.mk_mem_prod (hδ₁_sub ⟨ht_ball, ht_pos⟩) (hδ₂_sub hx2))
      have htri := abs_sub_le (u t x) ((TauCeti.heatKernel t ⋆ u₀) x) (u₀ x₀)
      linarith

end PaperLib.ConservationLaw
