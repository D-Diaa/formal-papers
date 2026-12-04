module

public import PaperLib.NumericalAnalysis.Quadrature.SincQuadrature

import PaperLib.Analysis.Interpolation.StripPoisson
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Stenger Hardy-Strip Function Space $\mathbf{B}(\mathscr{D}_d)$ and Horizontal $L^1$ Bounds

This module defines Stenger's Hardy-type analytic strip space `Approximation.FuncSpaceBDd`
($\mathbf{B}(\mathscr{D}_d)$) and the two-sided boundary Hardy norm `Approximation.stripHardyNorm`
($\mathcal{N}(f, d)$), and establishes the core structural theory inside the strip
`{z : ℂ | |z.im| < d}`: area mean-value bounds, uniform horizontal decay on closed substrips,
the strip Poisson integral representation, $L^1(\mathbb{R})$ integrability on every horizontal
slice, and the uniform horizontal $L^1$ bound `≤ stripHardyNorm f d`.

## Main declarations

* `Approximation.FuncSpaceBDd`: Stenger strip space $\mathbf{B}(\mathscr{D}_d)$ of functions
  holomorphic on `{z : ℂ | |z.im| < d}` whose vertical $L^1$ slices vanish at $\pm\infty$ and
  whose two-sided horizontal boundary $L^1$ norm has a finite limit as $y \to d^-$.
* `Approximation.stripHardyNorm`: the two-sided boundary norm
  $\mathcal{N}(f, d) = \lim_{y \to d^-} \int_{\mathbb{R}} (\|f(x + i y)\| + \|f(x - i y)\|)\,dx$.
* `Approximation.norm_mul_sq_le_integral_rect_of_openStrip`: area mean-value estimate on closed
  squares inside `Quadrature.openStrip d`.
* `Approximation.FuncSpaceBDd.tendsto_uniform_horiz`: uniform decay as $|x| \to \infty$ on every
  closed substrip $|\mathrm{Im}\,z| \le b < d$.
* `Approximation.FuncSpaceBDd.integrable_horiz`, `Approximation.FuncSpaceBDd.integrable_real`:
  $L^1(\mathbb{R})$ integrability on every horizontal line inside the strip.
* `Approximation.FuncSpaceBDd.integral_norm_horiz_le`: uniform $L^1$ bound
  $\int_{\mathbb{R}} \|f(x + iy)\|\,dx \le \mathcal{N}(f, d)$ for all $|y| < d$.

## Source correspondence

* F. Stenger (1981), *Numerical methods based on Whittaker cardinal, or sinc functions*,
  SIAM Review 23(2), Section 3, and F. Stenger (1993), *Numerical Methods Based on Sinc and
  Analytic Functions*, Definition 3.6.1.
-/

public section

open Complex MeasureTheory Filter Set TopologicalSpace
open scoped Topology Interval

namespace Approximation

/-! ### 1. Stenger Strip Space `B(D_d)` and Boundary Norm `N(f, d)` -/

section Defs

/-- Stenger's analytic strip space $\mathbf{B}(\mathscr{D}_d)$ for $d > 0$: functions analytic
on `Quadrature.openStrip d = {z : ℂ | |z.im| < d}` whose vertical $L^1$ slices on `(-d, d)`
vanish as `x → ±∞` and whose two-sided horizontal $L^1$ norm has a finite limit as `y → d⁻`. -/
def FuncSpaceBDd (d : ℝ) (f : ℂ → ℂ) : Prop :=
  0 < d ∧
  DifferentiableOn ℂ f (Quadrature.openStrip d) ∧
  (∀ x : ℝ, IntegrableOn (fun y : ℝ ↦ ‖f ((x : ℂ) + (y : ℂ) * I)‖) (Set.Ioo (-d) d)) ∧
  Tendsto (fun x : ℝ ↦ ∫ y in Set.Ioo (-d) d, ‖f ((x : ℂ) + (y : ℂ) * I)‖) atTop (𝓝 0) ∧
  Tendsto (fun x : ℝ ↦ ∫ y in Set.Ioo (-d) d, ‖f ((x : ℂ) + (y : ℂ) * I)‖) atBot (𝓝 0) ∧
  (∀ᶠ (y : ℝ) in 𝓝[<] d,
    Integrable (fun x : ℝ ↦ ‖f ((x : ℂ) + (y : ℂ) * I)‖ + ‖f ((x : ℂ) - (y : ℂ) * I)‖)) ∧
  ∃ N : ℝ, Tendsto
    (fun y : ℝ ↦ ∫ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ + ‖f ((x : ℂ) - (y : ℂ) * I)‖)
    (𝓝[<] d) (𝓝 N)

/-- Definitional unfolding of `Approximation.FuncSpaceBDd`. -/
theorem funcSpaceBDd_def (d : ℝ) (f : ℂ → ℂ) :
    FuncSpaceBDd d f = (0 < d ∧
      DifferentiableOn ℂ f (Quadrature.openStrip d) ∧
      (∀ x : ℝ, IntegrableOn (fun y : ℝ ↦ ‖f ((x : ℂ) + (y : ℂ) * I)‖) (Set.Ioo (-d) d)) ∧
      Tendsto (fun x : ℝ ↦ ∫ y in Set.Ioo (-d) d, ‖f ((x : ℂ) + (y : ℂ) * I)‖) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ ∫ y in Set.Ioo (-d) d, ‖f ((x : ℂ) + (y : ℂ) * I)‖) atBot (𝓝 0) ∧
      (∀ᶠ (y : ℝ) in 𝓝[<] d,
        Integrable (fun x : ℝ ↦ ‖f ((x : ℂ) + (y : ℂ) * I)‖ + ‖f ((x : ℂ) - (y : ℂ) * I)‖)) ∧
      ∃ N : ℝ, Tendsto
        (fun y : ℝ ↦ ∫ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ + ‖f ((x : ℂ) - (y : ℂ) * I)‖)
        (𝓝[<] d) (𝓝 N)) := by
  rfl

/-- Characterization of `Approximation.FuncSpaceBDd`. -/
theorem funcSpaceBDd_iff (d : ℝ) (f : ℂ → ℂ) :
    FuncSpaceBDd d f ↔
      0 < d ∧
      DifferentiableOn ℂ f (Quadrature.openStrip d) ∧
      (∀ x : ℝ, IntegrableOn (fun y : ℝ ↦ ‖f ((x : ℂ) + (y : ℂ) * I)‖) (Set.Ioo (-d) d)) ∧
      Tendsto (fun x : ℝ ↦ ∫ y in Set.Ioo (-d) d, ‖f ((x : ℂ) + (y : ℂ) * I)‖) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ ∫ y in Set.Ioo (-d) d, ‖f ((x : ℂ) + (y : ℂ) * I)‖) atBot (𝓝 0) ∧
      (∀ᶠ (y : ℝ) in 𝓝[<] d,
        Integrable (fun x : ℝ ↦ ‖f ((x : ℂ) + (y : ℂ) * I)‖ + ‖f ((x : ℂ) - (y : ℂ) * I)‖)) ∧
      ∃ N : ℝ, Tendsto
        (fun y : ℝ ↦ ∫ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ + ‖f ((x : ℂ) - (y : ℂ) * I)‖)
        (𝓝[<] d) (𝓝 N) := by
  rfl

/-- Two-sided boundary Hardy $L^1$ norm $\mathcal{N}(f, d)$ on the strip
$\{|\mathrm{Im}\,z| < d\}$. -/
noncomputable def stripHardyNorm (f : ℂ → ℂ) (d : ℝ) : ℝ :=
  limUnder (𝓝[<] d) fun y : ℝ ↦
    ∫ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ + ‖f ((x : ℂ) - (y : ℂ) * I)‖

/-- Definitional unfolding of `Approximation.stripHardyNorm`. -/
theorem stripHardyNorm_def (f : ℂ → ℂ) (d : ℝ) :
    stripHardyNorm f d =
      limUnder (𝓝[<] d) fun y : ℝ ↦
        ∫ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ + ‖f ((x : ℂ) - (y : ℂ) * I)‖ := by
  rfl

theorem FuncSpaceBDd.pos {d : ℝ} {f : ℂ → ℂ} (hf : FuncSpaceBDd d f) : 0 < d := hf.1

theorem FuncSpaceBDd.differentiableOn {d : ℝ} {f : ℂ → ℂ} (hf : FuncSpaceBDd d f) :
    DifferentiableOn ℂ f (Quadrature.openStrip d) := hf.2.1

theorem FuncSpaceBDd.integrableOn_vert {d : ℝ} {f : ℂ → ℂ} (hf : FuncSpaceBDd d f) (x : ℝ) :
    IntegrableOn (fun y : ℝ ↦ ‖f ((x : ℂ) + (y : ℂ) * I)‖) (Set.Ioo (-d) d) := hf.2.2.1 x

theorem FuncSpaceBDd.tendsto_vert_atTop {d : ℝ} {f : ℂ → ℂ} (hf : FuncSpaceBDd d f) :
    Tendsto (fun x : ℝ ↦ ∫ y in Set.Ioo (-d) d, ‖f ((x : ℂ) + (y : ℂ) * I)‖) atTop (𝓝 0) :=
  hf.2.2.2.1

theorem FuncSpaceBDd.tendsto_vert_atBot {d : ℝ} {f : ℂ → ℂ} (hf : FuncSpaceBDd d f) :
    Tendsto (fun x : ℝ ↦ ∫ y in Set.Ioo (-d) d, ‖f ((x : ℂ) + (y : ℂ) * I)‖) atBot (𝓝 0) :=
  hf.2.2.2.2.1

theorem FuncSpaceBDd.eventually_integrable_horiz {d : ℝ} {f : ℂ → ℂ} (hf : FuncSpaceBDd d f) :
    ∀ᶠ (y : ℝ) in 𝓝[<] d,
      Integrable (fun x : ℝ ↦ ‖f ((x : ℂ) + (y : ℂ) * I)‖ + ‖f ((x : ℂ) - (y : ℂ) * I)‖) :=
  hf.2.2.2.2.2.1

theorem FuncSpaceBDd.tendsto_stripHardyNorm {d : ℝ} {f : ℂ → ℂ} (hf : FuncSpaceBDd d f) :
    Tendsto
      (fun y : ℝ ↦ ∫ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ + ‖f ((x : ℂ) - (y : ℂ) * I)‖)
      (𝓝[<] d) (𝓝 (stripHardyNorm f d)) := by
  rw [stripHardyNorm_def]
  exact tendsto_nhds_limUnder hf.2.2.2.2.2.2

/-- Nonnegativity of `Approximation.stripHardyNorm` for `f ∈ B(D_d)`. -/
theorem stripHardyNorm_nonneg {d : ℝ} {f : ℂ → ℂ} (hf : FuncSpaceBDd d f) :
    0 ≤ stripHardyNorm f d := by
  refine ge_of_tendsto hf.tendsto_stripHardyNorm ?_
  exact Filter.Eventually.of_forall fun _ ↦
    integral_nonneg fun _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Upper bound on `Approximation.stripHardyNorm` from an eventual upper bound on the boundary
integrals as `y → d⁻`. -/
theorem FuncSpaceBDd.stripHardyNorm_le_of_eventually {d M : ℝ} {f : ℂ → ℂ}
    (hf : FuncSpaceBDd d f)
    (hM : ∀ᶠ (y : ℝ) in 𝓝[<] d,
      ∫ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ + ‖f ((x : ℂ) - (y : ℂ) * I)‖ ≤ M) :
    stripHardyNorm f d ≤ M :=
  le_of_tendsto hf.tendsto_stripHardyNorm hM

theorem FuncSpaceBDd.congr {d : ℝ} {f g : ℂ → ℂ} (hf : FuncSpaceBDd d f)
    (hfg : ∀ z ∈ Quadrature.openStrip d, f z = g z) : FuncSpaceBDd d g := by
  have him : ∀ (x y : ℝ), |y| < d → (x : ℂ) + (y : ℂ) * I ∈ Quadrature.openStrip d := by
    intro x y hy
    rw [Quadrature.mem_openStrip_iff]
    simpa [add_im, ofReal_im, mul_im, I_im, I_re] using hy
  have hsub : ∀ (x y : ℝ), |y| < d → (x : ℂ) - (y : ℂ) * I ∈ Quadrature.openStrip d := by
    intro x y hy
    rw [Quadrature.mem_openStrip_iff]
    simpa [sub_im, ofReal_im, mul_im, I_im, I_re, abs_neg] using hy
  refine ⟨hf.pos, hf.differentiableOn.congr (fun z hz ↦ (hfg z hz).symm), ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    refine (hf.integrableOn_vert x).congr_fun ?_ measurableSet_Ioo
    intro y hy
    dsimp only
    rw [hfg _ (him x y (abs_lt.mpr hy))]
  · refine hf.tendsto_vert_atTop.congr fun x ↦ ?_
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    rw [hfg _ (him x y (abs_lt.mpr hy))]
  · refine hf.tendsto_vert_atBot.congr fun x ↦ ?_
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    rw [hfg _ (him x y (abs_lt.mpr hy))]
  · filter_upwards [hf.eventually_integrable_horiz, Ioo_mem_nhdsLT hf.pos] with y hy hyIoo
    have hy_abs : |y| < d := abs_lt.mpr ⟨by linarith [hf.pos, hyIoo.1], hyIoo.2⟩
    refine hy.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [hfg _ (him x y hy_abs), hfg _ (hsub x y hy_abs)]
  · obtain ⟨N, hN⟩ := hf.2.2.2.2.2.2
    refine ⟨N, hN.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hf.pos] with y hyIoo
    have hy_abs : |y| < d := abs_lt.mpr ⟨by linarith [hf.pos, hyIoo.1], hyIoo.2⟩
    congr 1 with x
    rw [hfg _ (him x y hy_abs), hfg _ (hsub x y hy_abs)]

theorem stripHardyNorm_congr {d : ℝ} {f g : ℂ → ℂ} (hd : 0 < d)
    (hfg : ∀ z ∈ Quadrature.openStrip d, f z = g z) :
    stripHardyNorm f d = stripHardyNorm g d := by
  have him : ∀ (x y : ℝ), |y| < d → (x : ℂ) + (y : ℂ) * I ∈ Quadrature.openStrip d := by
    intro x y hy
    rw [Quadrature.mem_openStrip_iff]
    simpa [add_im, ofReal_im, mul_im, I_im, I_re] using hy
  have hsub : ∀ (x y : ℝ), |y| < d → (x : ℂ) - (y : ℂ) * I ∈ Quadrature.openStrip d := by
    intro x y hy
    rw [Quadrature.mem_openStrip_iff]
    simpa [sub_im, ofReal_im, mul_im, I_im, I_re, abs_neg] using hy
  have heq : (fun y : ℝ ↦ ∫ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ + ‖f ((x : ℂ) - (y : ℂ) * I)‖)
      =ᶠ[𝓝[<] d]
      fun y : ℝ ↦ ∫ x : ℝ, ‖g ((x : ℂ) + (y : ℂ) * I)‖ + ‖g ((x : ℂ) - (y : ℂ) * I)‖ := by
    filter_upwards [Ioo_mem_nhdsLT hd] with y hyIoo
    have hy_abs : |y| < d := abs_lt.mpr ⟨by linarith [hd, hyIoo.1], hyIoo.2⟩
    congr 1 with x
    rw [hfg _ (him x y hy_abs), hfg _ (hsub x y hy_abs)]
  simp only [stripHardyNorm_def]
  by_cases hlim : ∃ N : ℝ, Tendsto
      (fun y : ℝ ↦ ∫ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ + ‖f ((x : ℂ) - (y : ℂ) * I)‖)
      (𝓝[<] d) (𝓝 N)
  · obtain ⟨N, hN⟩ := hlim
    rw [hN.limUnder_eq, (hN.congr' heq).limUnder_eq]
  · have hnot : ¬ ∃ N : ℝ, Tendsto
        (fun y : ℝ ↦ ∫ x : ℝ, ‖g ((x : ℂ) + (y : ℂ) * I)‖ + ‖g ((x : ℂ) - (y : ℂ) * I)‖)
        (𝓝[<] d) (𝓝 N) := fun ⟨N, hN⟩ ↦ hlim ⟨N, hN.congr' heq.symm⟩
    rw [limUnder_of_not_tendsto hlim, limUnder_of_not_tendsto hnot]

end Defs

/-! ### 2. Mean-Value Vertical Decay, Strip Poisson Kernel & Horizontal $L^1$ Bounds -/

section PoissonStrip

private lemma intervalIntegral_intervalIntegral_of_continuousOn {F : ℝ → ℝ → ℝ}
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d)) :
    IntervalIntegrable (fun x : ℝ ↦ ∫ y in c..d, F x y) volume a b := by
  have hInt : Integrable (fun p : ℝ × ℝ ↦ F p.1 p.2)
      ((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc c d))) := by
    rw [Measure.prod_restrict]
    exact hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hleft : IntegrableOn (fun x : ℝ ↦ ∫ y in Set.Icc c d, F x y) (Set.Icc a b) :=
    hInt.integral_prod_left
  have hleft_eq : IntegrableOn (fun x : ℝ ↦ ∫ y in c..d, F x y) (Set.Icc a b) := by
    refine hleft.congr_fun (fun x _ ↦ ?_) measurableSet_Icc
    rw [intervalIntegral.integral_of_le hcd, ← integral_Icc_eq_integral_Ioc]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (hleft_eq.mono_set Ioc_subset_Icc_self)

/-- Area mean-value inequality on a closed square inside `Quadrature.openStrip d`: for
`f` holomorphic on `openStrip d`, `0 < r₀`, and `|y₀| ≤ d - 2 * r₀`,
`π * r₀ ^ 2 * ‖f (x₀ + y₀ * I)‖ ≤ ∫ u in (x₀ - r₀)..(x₀ + r₀), ∫ v in (y₀ - r₀)..(y₀ + r₀), ‖f‖`. -/
theorem norm_mul_sq_le_integral_rect_of_openStrip {f : ℂ → ℂ} {d r₀ : ℝ}
    (hf_diff : DifferentiableOn ℂ f (Quadrature.openStrip d))
    (hr₀_pos : 0 < r₀) (x₀ y₀ : ℝ) (hy₀ : |y₀| ≤ d - 2 * r₀) :
    Real.pi * r₀ ^ 2 * ‖f ((x₀ : ℂ) + (y₀ : ℂ) * I)‖ ≤
      ∫ u in (x₀ - r₀)..(x₀ + r₀), ∫ v in (y₀ - r₀)..(y₀ + r₀),
        ‖f ((u : ℂ) + (v : ℂ) * I)‖ := by
  let z₀ : ℂ := (x₀ : ℂ) + (y₀ : ℂ) * I
  have hz₀_mem : ∀ u v : ℝ, u ∈ Set.Icc (-r₀) r₀ → v ∈ Set.Icc (-r₀) r₀ →
      ((x₀ + u : ℝ) : ℂ) + ((y₀ + v : ℝ) : ℂ) * I ∈ Quadrature.openStrip d := by
    intro u v hu hv
    rw [Quadrature.mem_openStrip_iff]
    have h1 : |y₀ + v| ≤ |y₀| + |v| := abs_add_le y₀ v
    have h2 : |v| ≤ r₀ := abs_le.mpr hv
    simpa [add_im, ofReal_im, mul_im, I_im, I_re] using by linarith
  let B : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < r₀ ^ 2}
  have hB_open : IsOpen B :=
    isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have hB_sub_box : B ⊆ Set.Icc (-r₀) r₀ ×ˢ Set.Icc (-r₀) r₀ := by
    intro p hp
    have h1 : p.1 ^ 2 < r₀ ^ 2 := by
      linarith [sq_nonneg p.2, show p.1 ^ 2 + p.2 ^ 2 < r₀ ^ 2 from hp]
    have h2 : p.2 ^ 2 < r₀ ^ 2 := by
      linarith [sq_nonneg p.1, show p.1 ^ 2 + p.2 ^ 2 < r₀ ^ 2 from hp]
    rw [← sq_abs p.1, ← sq_abs r₀, abs_of_pos hr₀_pos] at h1
    rw [← sq_abs p.2, ← sq_abs r₀, abs_of_pos hr₀_pos] at h2
    exact ⟨abs_le.mp ((sq_lt_sq₀ (abs_nonneg _) hr₀_pos.le).mp h1).le,
      abs_le.mp ((sq_lt_sq₀ (abs_nonneg _) hr₀_pos.le).mp h2).le⟩
  let φ : ℝ × ℝ → ℝ :=
    B.indicator fun p : ℝ × ℝ ↦ ‖f (((x₀ + p.1 : ℝ) : ℂ) + ((y₀ + p.2 : ℝ) : ℂ) * I)‖
  have hcont_box : ContinuousOn
      (fun p : ℝ × ℝ ↦ ‖f (((x₀ + p.1 : ℝ) : ℂ) + ((y₀ + p.2 : ℝ) : ℂ) * I)‖)
      (Set.Icc (-r₀) r₀ ×ˢ Set.Icc (-r₀) r₀) := by
    refine ContinuousOn.norm (hf_diff.continuousOn.comp (by fun_prop) fun p hp ↦ ?_)
    exact hz₀_mem p.1 p.2 hp.1 hp.2
  have hInt_box : IntegrableOn
      (fun p : ℝ × ℝ ↦ ‖f (((x₀ + p.1 : ℝ) : ℂ) + ((y₀ + p.2 : ℝ) : ℂ) * I)‖)
      (Set.Icc (-r₀) r₀ ×ˢ Set.Icc (-r₀) r₀) :=
    hcont_box.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hφ_int : Integrable φ :=
    (integrable_indicator_iff hB_open.measurableSet).mpr (hInt_box.mono_set hB_sub_box)
  have hpolar := integral_comp_polarCoord_symm φ
  have hφ_le_box : ∀ p : ℝ × ℝ, φ p ≤
      (Set.Icc (-r₀) r₀ ×ˢ Set.Icc (-r₀) r₀).indicator
        (fun p : ℝ × ℝ ↦ ‖f (((x₀ + p.1 : ℝ) : ℂ) + ((y₀ + p.2 : ℝ) : ℂ) * I)‖) p := by
    intro p
    by_cases hp : p ∈ B
    · dsimp [φ]; rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hB_sub_box hp)]
    · dsimp [φ]
      rw [Set.indicator_of_notMem hp]
      exact Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _
  have hInt_upper : ∫ p : ℝ × ℝ, φ p ≤
      ∫ u in (x₀ - r₀)..(x₀ + r₀), ∫ v in (y₀ - r₀)..(y₀ + r₀),
        ‖f ((u : ℂ) + (v : ℂ) * I)‖ := by
    have hle1 : ∫ p : ℝ × ℝ, φ p ≤
        ∫ p in Set.Icc (-r₀) r₀ ×ˢ Set.Icc (-r₀) r₀,
          ‖f (((x₀ + p.1 : ℝ) : ℂ) + ((y₀ + p.2 : ℝ) : ℂ) * I)‖ := by
      rw [← integral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
      exact integral_mono hφ_int
        ((integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr hInt_box)
        hφ_le_box
    have hInt_box_prod : IntegrableOn
        (fun p : ℝ × ℝ ↦ ‖f (((x₀ + p.1 : ℝ) : ℂ) + ((y₀ + p.2 : ℝ) : ℂ) * I)‖)
        (Set.Icc (-r₀) r₀ ×ˢ Set.Icc (-r₀) r₀) (volume.prod volume) := by
      simpa only [← Measure.volume_eq_prod] using hInt_box
    have hprod : ∫ p in Set.Icc (-r₀) r₀ ×ˢ Set.Icc (-r₀) r₀,
          ‖f (((x₀ + p.1 : ℝ) : ℂ) + ((y₀ + p.2 : ℝ) : ℂ) * I)‖ =
        ∫ u in (x₀ - r₀)..(x₀ + r₀), ∫ v in (y₀ - r₀)..(y₀ + r₀),
          ‖f ((u : ℂ) + (v : ℂ) * I)‖ := by
      have hinner : ∀ u : ℝ,
          (∫ v in Set.Icc (-r₀) r₀, ‖f (((x₀ + u : ℝ) : ℂ) + ((y₀ + v : ℝ) : ℂ) * I)‖) =
            ∫ v in (y₀ - r₀)..(y₀ + r₀), ‖f (((x₀ + u : ℝ) : ℂ) + (v : ℂ) * I)‖ := by
        intro u
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
        have heq : (∫ v in (-r₀)..r₀, ‖f (((x₀ + u : ℝ) : ℂ) + ((y₀ + v : ℝ) : ℂ) * I)‖) =
            ∫ v in (-r₀)..r₀, ‖f (((x₀ + u : ℝ) : ℂ) + ((v + y₀ : ℝ) : ℂ) * I)‖ :=
          intervalIntegral.integral_congr fun v _ ↦ by rw [add_comm y₀ v]
        rw [heq, intervalIntegral.integral_comp_add_right
          (fun v : ℝ ↦ ‖f (((x₀ + u : ℝ) : ℂ) + (v : ℂ) * I)‖) y₀,
          show -r₀ + y₀ = y₀ - r₀ by ring, show r₀ + y₀ = y₀ + r₀ by ring]
      have houter : (∫ u in Set.Icc (-r₀) r₀,
            ∫ v in Set.Icc (-r₀) r₀, ‖f (((x₀ + u : ℝ) : ℂ) + ((y₀ + v : ℝ) : ℂ) * I)‖) =
          ∫ u in Set.Icc (-r₀) r₀,
            ∫ v in (y₀ - r₀)..(y₀ + r₀), ‖f (((x₀ + u : ℝ) : ℂ) + (v : ℂ) * I)‖ :=
        setIntegral_congr_fun measurableSet_Icc fun u _ ↦ hinner u
      rw [Measure.volume_eq_prod, setIntegral_prod _ hInt_box_prod, houter,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      have heq_out : (∫ u in (-r₀)..r₀, ∫ v in (y₀ - r₀)..(y₀ + r₀),
            ‖f (((x₀ + u : ℝ) : ℂ) + (v : ℂ) * I)‖) =
          ∫ u in (-r₀)..r₀, ∫ v in (y₀ - r₀)..(y₀ + r₀),
            ‖f (((u + x₀ : ℝ) : ℂ) + (v : ℂ) * I)‖ :=
        intervalIntegral.integral_congr fun u _ ↦ by simp_rw [add_comm x₀ u]
      rw [heq_out, intervalIntegral.integral_comp_add_right
        (fun u : ℝ ↦ ∫ v in (y₀ - r₀)..(y₀ + r₀), ‖f ((u : ℂ) + (v : ℂ) * I)‖) x₀,
        show -r₀ + x₀ = x₀ - r₀ by ring, show r₀ + x₀ = x₀ + r₀ by ring]
    exact hle1.trans_eq hprod
  let g_cyl : ℝ × ℝ → ℝ :=
    fun p : ℝ × ℝ ↦ p.1 * ‖f (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I))‖
  have hcont_cyl : ContinuousOn g_cyl (Set.Icc 0 r₀ ×ˢ Set.Icc (-Real.pi) Real.pi) := by
    refine (continuous_fst.continuousOn).mul (ContinuousOn.norm ?_)
    refine hf_diff.continuousOn.comp (by fun_prop) fun p hp ↦ ?_
    have him : (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)).im = y₀ + p.1 * Real.sin p.2 := by
      simp [z₀, add_im, ofReal_im, mul_im, Complex.exp_ofReal_mul_I_im]
    rw [Quadrature.mem_openStrip_iff, him]
    have h1 : |y₀ + p.1 * Real.sin p.2| ≤ |y₀| + p.1 * |Real.sin p.2| := by
      simpa [abs_mul, abs_of_nonneg hp.1.1] using abs_add_le y₀ (p.1 * Real.sin p.2)
    have h2 : p.1 * |Real.sin p.2| ≤ r₀ :=
      (mul_le_of_le_one_right hp.1.1 (Real.abs_sin_le_one p.2)).trans hp.1.2
    linarith
  have hInt_cyl : IntegrableOn g_cyl (Set.Ioo 0 r₀ ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
    (hcont_cyl.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hpolar_eq : ∫ p in polarCoord.target, p.1 • φ (polarCoord.symm p) =
      ∫ r in (0 : ℝ)..r₀, ∫ θ in (-Real.pi)..Real.pi, g_cyl (r, θ) := by
    have h_eqOn : Set.EqOn (fun p ↦ p.1 • φ (polarCoord.symm p))
        ((Set.Ioo 0 r₀ ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator g_cyl) polarCoord.target := by
      intro p hp
      have hsq : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
        simp only [polarCoord_symm_apply]
        calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
            = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
          _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      have hmem_iff : polarCoord.symm p ∈ B ↔ p.1 < r₀ := by
        change (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 < r₀ ^ 2 ↔ p.1 < r₀
        rw [hsq]
        exact sq_lt_sq₀ hp.1.le hr₀_pos.le
      by_cases hpr : p.1 < r₀
      · have hp_mem : p ∈ Set.Ioo 0 r₀ ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hp.1, hpr⟩, hp.2⟩
        dsimp only
        rw [Set.indicator_of_mem hp_mem, smul_eq_mul]
        dsimp [φ, g_cyl]
        rw [Set.indicator_of_mem (hmem_iff.mpr hpr)]
        congr 3
        simp only [polarCoord_symm_apply, Complex.exp_ofReal_mul_I, z₀]
        push_cast
        ring
      · have hp_nmem : p ∉ Set.Ioo 0 r₀ ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h ↦ hpr h.1.2
        dsimp only
        rw [Set.indicator_of_notMem hp_nmem, smul_eq_mul]
        dsimp [φ]
        rw [Set.indicator_of_notMem (mt hmem_iff.mp hpr), mul_zero]
    rw [setIntegral_congr_fun polarCoord.open_target.measurableSet h_eqOn]
    have hsub_target : Set.Ioo 0 r₀ ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target :=
      fun p hp ↦ ⟨hp.1.1, hp.2⟩
    have hInt_cyl_prod : IntegrableOn g_cyl
        (Set.Ioo 0 r₀ ×ˢ Set.Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
      simpa only [← Measure.volume_eq_prod] using hInt_cyl
    rw [setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
      Set.inter_comm, Set.inter_eq_left.mpr hsub_target, Measure.volume_eq_prod,
      setIntegral_prod _ hInt_cyl_prod,
      intervalIntegral.integral_of_le hr₀_pos.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      integral_Ioc_eq_integral_Ioo]
  have hcircle_lower : ∀ r ∈ Set.Icc 0 r₀,
      (2 * Real.pi) * r * ‖f z₀‖ ≤ ∫ θ in (-Real.pi)..Real.pi, g_cyl (r, θ) := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · simp [g_cyl]
    have hball : Metric.closedBall z₀ r ⊆ Quadrature.openStrip d := by
      intro w hw
      have him : |w.im| ≤ |z₀.im| + |w.im - z₀.im| := by
        simpa [sub_add_cancel] using abs_add_le z₀.im (w.im - z₀.im)
      have hdist : |w.im - z₀.im| ≤ r := by
        calc |w.im - z₀.im| = |(w - z₀).im| := by simp
          _ ≤ ‖w - z₀‖ := Complex.abs_im_le_norm _
          _ ≤ r := mem_closedBall_iff_norm.mp hw
      have hz₀im : |z₀.im| ≤ d - 2 * r₀ := by simpa [z₀] using hy₀
      rw [Quadrature.mem_openStrip_iff]
      linarith [hr.2]
    have hdiff_c : DiffContOnCl ℂ f (Metric.ball z₀ |r|) := by
      rw [abs_of_pos hr_pos]
      exact (hf_diff.mono (Metric.closure_ball_subset_closedBall.trans hball)).diffContOnCl
    have havg := hdiff_c.circleAverage
    have hnorm_avg : ‖f z₀‖ ≤ (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi, ‖f (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ := by
      rw [← havg, Real.circleAverage_def, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (by positivity))]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
      simpa [circleMap] using intervalIntegral.norm_integral_le_integral_norm
        (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    have hper : (∫ θ in (0 : ℝ)..2 * Real.pi,
          ‖f (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * I))‖) =
        ∫ θ in (-Real.pi)..Real.pi, ‖f (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ := by
      have hfn_per : Function.Periodic
          (fun θ : ℝ ↦ ‖f (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * I))‖) (2 * Real.pi) := by
        intro θ
        have hexp : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * I) =
            Complex.exp ((θ : ℂ) * I) := by
          rw [ofReal_add, add_mul, Complex.exp_add]
          simp [ofReal_mul, ofReal_ofNat]
        simp only [hexp]
      have hint_per := hfn_per.intervalIntegral_add_eq (-Real.pi) 0
      simpa [show (-Real.pi : ℝ) + 2 * Real.pi = Real.pi by ring, zero_add] using hint_per.symm
    have hle : (2 * Real.pi) * ‖f z₀‖ ≤
        ∫ θ in (-Real.pi)..Real.pi, ‖f (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ := by
      rw [← hper]
      exact (le_inv_mul_iff₀ Real.two_pi_pos).mp hnorm_avg
    have hr_mul : (2 * Real.pi) * r * ‖f z₀‖ ≤
        r * ∫ θ in (-Real.pi)..Real.pi, ‖f (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ := by
      calc (2 * Real.pi) * r * ‖f z₀‖ = r * ((2 * Real.pi) * ‖f z₀‖) := by ring
        _ ≤ r * ∫ θ in (-Real.pi)..Real.pi, ‖f (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ :=
          mul_le_mul_of_nonneg_left hle hr.1
    simpa only [g_cyl, intervalIntegral.integral_const_mul] using hr_mul
  have hint_lhs : (∫ r in (0 : ℝ)..r₀, (2 * Real.pi) * r * ‖f z₀‖) =
      Real.pi * r₀ ^ 2 * ‖f z₀‖ := by
    have heq : (fun r : ℝ ↦ (2 * Real.pi) * r * ‖f z₀‖) =
        fun r : ℝ ↦ (2 * Real.pi * ‖f z₀‖) * r := by ext r; ring
    rw [heq, intervalIntegral.integral_const_mul, integral_id]
    ring
  have hint_mono : Real.pi * r₀ ^ 2 * ‖f z₀‖ ≤
      ∫ r in (0 : ℝ)..r₀, ∫ θ in (-Real.pi)..Real.pi, g_cyl (r, θ) := by
    rw [← hint_lhs]
    refine intervalIntegral.integral_mono_on hr₀_pos.le ?_ ?_ hcircle_lower
    · exact ((continuous_const.mul continuous_id).mul continuous_const).intervalIntegrable 0 r₀
    · exact intervalIntegral_intervalIntegral_of_continuousOn hr₀_pos.le
        (by linarith [Real.pi_pos]) hcont_cyl
  calc Real.pi * r₀ ^ 2 * ‖f z₀‖
      ≤ ∫ r in (0 : ℝ)..r₀, ∫ θ in (-Real.pi)..Real.pi, g_cyl (r, θ) := hint_mono
    _ = ∫ p : ℝ × ℝ, φ p := by rw [← hpolar_eq, hpolar]
    _ ≤ ∫ u in (x₀ - r₀)..(x₀ + r₀), ∫ v in (y₀ - r₀)..(y₀ + r₀),
          ‖f ((u : ℂ) + (v : ℂ) * I)‖ := hInt_upper

/-- Uniform horizontal decay on every closed substrip `|Im z| ≤ b < d` for
`f ∈ Approximation.FuncSpaceBDd d`. -/
theorem FuncSpaceBDd.tendsto_uniform_horiz {d : ℝ} {f : ℂ → ℂ} (hf : FuncSpaceBDd d f)
    {b : ℝ} (hb_lt : b < d) :
    ∀ ε > 0, ∃ R : ℝ, ∀ x : ℝ, R ≤ |x| → ∀ y ∈ Set.Icc (-b) b,
      ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ ε := by
  intro ε hε
  let r₀ : ℝ := (d - b) / 2
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith
  have hhy : ∀ y ∈ Set.Icc (-b) b, |y| ≤ d - 2 * r₀ := by
    intro y hy
    have h2r : d - 2 * r₀ = b := by dsimp [r₀]; ring
    rw [h2r]
    exact abs_le.mpr hy
  let δ : ℝ := (Real.pi * r₀ ^ 2 * ε) / (2 * r₀)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp hf.tendsto_vert_atTop) δ hδ_pos
  obtain ⟨R₂, hR₂⟩ := Filter.eventually_atBot.mp
    ((Metric.tendsto_nhds.mp hf.tendsto_vert_atBot) δ hδ_pos)
  refine ⟨max R₁ (-R₂) + r₀, fun x hx y hy ↦ ?_⟩
  have hbox : ∀ u ∈ Set.Icc (x - r₀) (x + r₀),
      ∫ v in (y - r₀)..(y + r₀), ‖f ((u : ℂ) + (v : ℂ) * I)‖ ≤ δ := by
    intro u hu
    have hsub : Set.Icc (y - r₀) (y + r₀) ⊆ Set.Ioo (-d) d := fun v hv ↦ by
      dsimp [r₀] at hv ⊢
      exact ⟨by linarith [hv.1, hy.1], by linarith [hv.2, hy.2]⟩
    have hv_le : ∫ v in (y - r₀)..(y + r₀), ‖f ((u : ℂ) + (v : ℂ) * I)‖ ≤
        ∫ v in Set.Ioo (-d) d, ‖f ((u : ℂ) + (v : ℂ) * I)‖ := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_mono_set (hf.integrableOn_vert u)
        (ae_of_all _ fun _ ↦ norm_nonneg _)
        (Filter.Eventually.of_forall (Ioc_subset_Icc_self.trans hsub))
    have hu_abs : max R₁ (-R₂) ≤ |u| := by
      rcases le_or_gt 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0] at hx
        exact le_trans (by linarith [hu.1]) (le_abs_self u)
      · rw [abs_of_neg hx0] at hx
        have hu2 : max R₁ (-R₂) ≤ -u := by linarith [hu.2]
        exact hu2.trans (neg_le_abs u)
    have hvert_le : ∫ v in Set.Ioo (-d) d, ‖f ((u : ℂ) + (v : ℂ) * I)‖ ≤ δ := by
      rcases le_or_gt 0 u with hu0 | hu0
      · have huR1 : R₁ ≤ u := (le_max_left R₁ (-R₂)).trans (by rwa [abs_of_nonneg hu0] at hu_abs)
        have hdist := (hR₁ u huR1).le
        rw [Real.dist_eq, sub_zero, abs_of_nonneg
          (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _)] at hdist
        exact hdist
      · rw [abs_of_neg hu0] at hu_abs
        have huR2 : u ≤ R₂ := by linarith [(le_max_right R₁ (-R₂)).trans hu_abs]
        have hdist := (hR₂ u huR2).le
        rw [Real.dist_eq, sub_zero, abs_of_nonneg
          (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _)] at hdist
        exact hdist
    exact hv_le.trans hvert_le
  have hmean := norm_mul_sq_le_integral_rect_of_openStrip hf.differentiableOn
    hr₀_pos x y (hhy y hy)
  have hint_le : ∫ u in (x - r₀)..(x + r₀), ∫ v in (y - r₀)..(y + r₀),
      ‖f ((u : ℂ) + (v : ℂ) * I)‖ ≤ 2 * r₀ * δ := by
    have hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ‖f ((p.1 : ℂ) + (p.2 : ℂ) * I)‖)
        (Set.Icc (x - r₀) (x + r₀) ×ˢ Set.Icc (y - r₀) (y + r₀)) := by
      refine ContinuousOn.norm (hf.differentiableOn.continuousOn.comp (by fun_prop) fun p hp ↦ ?_)
      rw [Quadrature.mem_openStrip_iff]
      have : p.2 ∈ Set.Ioo (-d) d := by
        dsimp [r₀] at hp ⊢
        exact ⟨by linarith [hp.2.1, hy.1], by linarith [hp.2.2, hy.2]⟩
      simpa [add_im, ofReal_im, mul_im, I_im, I_re] using abs_lt.mpr this
    have h_int := intervalIntegral_intervalIntegral_of_continuousOn
      (F := fun u v ↦ ‖f ((u : ℂ) + (v : ℂ) * I)‖)
      (by linarith : x - r₀ ≤ x + r₀) (by linarith : y - r₀ ≤ y + r₀) hF_cont
    calc ∫ u in (x - r₀)..(x + r₀), ∫ v in (y - r₀)..(y + r₀), ‖f ((u : ℂ) + (v : ℂ) * I)‖
        ≤ ∫ _u in (x - r₀)..(x + r₀), δ :=
          intervalIntegral.integral_mono_on (by linarith) h_int intervalIntegrable_const hbox
      _ = 2 * r₀ * δ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hprod : Real.pi * r₀ ^ 2 * ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ Real.pi * r₀ ^ 2 * ε := by
    refine hmean.trans (hint_le.trans_eq ?_)
    dsimp [δ]; field_simp
  exact le_of_mul_le_mul_left hprod (by positivity)

private lemma bounded_on_closedStrip_of_funcSpaceBDd {d : ℝ} {f : ℂ → ℂ} (hf : FuncSpaceBDd d f)
    {b : ℝ} (hb_lt : b < d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ∀ y ∈ Set.Icc (-b) b, ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ M := by
  obtain ⟨R, hR⟩ := hf.tendsto_uniform_horiz hb_lt 1 one_pos
  let R' : ℝ := max R 0
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ f ((p.1 : ℂ) + (p.2 : ℂ) * I))
      (Set.Icc (-R') R' ×ˢ Set.Icc (-b) b) := by
    refine hf.differentiableOn.continuousOn.comp (by fun_prop) fun p hp ↦ ?_
    rw [Quadrature.mem_openStrip_iff]
    simpa [add_im, ofReal_im, mul_im, I_im, I_re] using (abs_le.mpr hp.2).trans_lt hb_lt
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont
  refine ⟨max M₀ 1, le_trans zero_le_one (le_max_right _ _), fun x y hy ↦ ?_⟩
  by_cases hx : |x| ≤ R'
  · exact (hM₀ (x, y) ⟨abs_le.mp hx, hy⟩).trans (le_max_left _ _)
  · have hRx : R ≤ |x| := (le_max_left R 0).trans (not_le.mp hx).le
    exact (hR x hRx y hy).trans (le_max_right _ _)

private lemma strip_poisson_rep {d : ℝ} {f : ℂ → ℂ} (hf : FuncSpaceBDd d f)
    {b x y : ℝ} (hb_pos : 0 < b) (hb_lt : b < d) (hy : |y| < b) :
    let x' : ℝ := 1 / 2 + y / (2 * b)
    f ((x : ℂ) + (y : ℂ) * I) =
      (∫ t : ℝ, Complex.stripPoissonKernel₀ x' (-(x / (2 * b)) - t) •
        f (((-2 * b * t : ℝ) : ℂ) - (b : ℂ) * I)) +
      ∫ t : ℝ, Complex.stripPoissonKernel₁ x' (-(x / (2 * b)) - t) •
        f (((-2 * b * t : ℝ) : ℂ) + (b : ℂ) * I) := by
  intro x'
  let F : ℂ → ℂ := fun ζ ↦ f (I * (b : ℂ) * (2 * ζ - 1))
  have hmap_cl : MapsTo (fun ζ : ℂ ↦ I * (b : ℂ) * (2 * ζ - 1))
      (Complex.HadamardThreeLines.verticalClosedStrip 0 1) (Quadrature.openStrip d) := by
    intro ζ hζ
    have hre : ζ.re ∈ Set.Icc (0 : ℝ) 1 := hζ
    have him : (I * (b : ℂ) * (2 * ζ - 1)).im = b * (2 * ζ.re - 1) := by
      simp [mul_assoc, Complex.mul_im, Complex.mul_re]
    rw [Quadrature.mem_openStrip_iff, him, abs_mul, abs_of_pos hb_pos]
    have h2 : |2 * ζ.re - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hre.1], by linarith [hre.2]⟩
    calc b * |2 * ζ.re - 1| ≤ b * 1 := mul_le_mul_of_nonneg_left h2 hb_pos.le
      _ < d := by linarith
  have hF_diff_cl : DifferentiableOn ℂ F (Complex.HadamardThreeLines.verticalClosedStrip 0 1) :=
    hf.differentiableOn.comp (by fun_prop) hmap_cl
  have hsub_cl : closure (Complex.HadamardThreeLines.verticalStrip 0 1) ⊆
      Complex.HadamardThreeLines.verticalClosedStrip 0 1 :=
    closure_minimal (preimage_mono Ioo_subset_Icc_self)
      (isClosed_Icc.preimage Complex.continuous_re)
  have hF_dcl : DiffContOnCl ℂ F (Complex.HadamardThreeLines.verticalStrip 0 1) :=
    ⟨hF_diff_cl.mono (preimage_mono Ioo_subset_Icc_self), hF_diff_cl.continuousOn.mono hsub_cl⟩
  obtain ⟨M, _, hM⟩ := bounded_on_closedStrip_of_funcSpaceBDd hf hb_lt
  have hF_bdd : Bornology.IsBounded (F '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨M, ?_⟩
    rintro _ ⟨ζ, hζ, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hre : ζ.re ∈ Set.Icc (0 : ℝ) 1 := hζ
    have harg : I * (b : ℂ) * (2 * ζ - 1) =
        ((-2 * b * ζ.im : ℝ) : ℂ) + ((b * (2 * ζ.re - 1) : ℝ) : ℂ) * I := by
      apply Complex.ext
      · simp [mul_assoc]; ring
      · simp [mul_assoc]
    rw [show F ζ = f (I * (b : ℂ) * (2 * ζ - 1)) from rfl, harg]
    exact hM _ _ ⟨by nlinarith [hre.1, hb_pos], by nlinarith [hre.2, hb_pos]⟩
  have hx' : x' ∈ Set.Ioo (0 : ℝ) 1 := by
    rcases abs_lt.mp hy with ⟨hy1, hy2⟩
    have hb2 : 0 < 2 * b := by positivity
    have hx'eq : x' = (b + y) / (2 * b) := by dsimp [x']; field_simp [hb_pos.ne']
    have h1sub : 1 - x' = (b - y) / (2 * b) := by dsimp [x']; field_simp [hb_pos.ne']; ring
    exact ⟨hx'eq ▸ div_pos (by linarith) hb2, sub_pos.mp (h1sub ▸ div_pos (by linarith) hb2)⟩
  have hζ_val : I * (b : ℂ) * (2 * ((x' : ℂ) + ((-(x / (2 * b)) : ℝ) : ℂ) * I) - 1) =
      (x : ℂ) + (y : ℂ) * I := by
    have hbC : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb_pos.ne'
    dsimp [x']; push_cast; field_simp [hbC]
    linear_combination -((x : ℂ) * I_sq)
  have hleft_val : ∀ t : ℝ, I * (b : ℂ) * (2 * ((t : ℂ) * I) - 1) =
      (((-2 * b * t : ℝ) : ℂ) - (b : ℂ) * I) := fun t ↦ by
    push_cast; linear_combination 2 * (b : ℂ) * (t : ℂ) * I_sq
  have hright_val : ∀ t : ℝ, I * (b : ℂ) * (2 * (1 + (t : ℂ) * I) - 1) =
      (((-2 * b * t : ℝ) : ℂ) + (b : ℂ) * I) := fun t ↦ by
    push_cast; linear_combination 2 * (b : ℂ) * (t : ℂ) * I_sq
  have hrep := Complex.strip_poisson_integral_eq hF_dcl hF_bdd hx' (-(x / (2 * b)))
  simpa only [F, hζ_val, hleft_val, hright_val] using hrep

private lemma lintegral_horiz_le_of_bd {d b y : ℝ} {f : ℂ → ℂ} (hf : FuncSpaceBDd d f)
    (hb_pos : 0 < b) (hb_lt : b < d) (hy : |y| < b)
    (hb_int : Integrable
      (fun u : ℝ ↦ ‖f ((u : ℂ) + (b : ℂ) * I)‖ + ‖f ((u : ℂ) - (b : ℂ) * I)‖)) :
    (∫⁻ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ₑ) ≤
      ENNReal.ofReal (∫ u : ℝ, ‖f ((u : ℂ) + (b : ℂ) * I)‖ + ‖f ((u : ℂ) - (b : ℂ) * I)‖) := by
  let x' : ℝ := 1 / 2 + y / (2 * b)
  have hx' : x' ∈ Set.Ioo (0 : ℝ) 1 := by
    rcases abs_lt.mp hy with ⟨hy1, hy2⟩
    have hb2 : 0 < 2 * b := by positivity
    have hx'eq : x' = (b + y) / (2 * b) := by dsimp [x']; field_simp [hb_pos.ne']
    have h1sub : 1 - x' = (b - y) / (2 * b) := by dsimp [x']; field_simp [hb_pos.ne']; ring
    exact ⟨hx'eq ▸ div_pos (by linarith) hb2, sub_pos.mp (h1sub ▸ div_pos (by linarith) hb2)⟩
  have hf_top_cont : Continuous fun u : ℝ ↦ f ((u : ℂ) + (b : ℂ) * I) :=
    hf.differentiableOn.continuousOn.comp_continuous (by fun_prop) fun u ↦ by
      rw [Quadrature.mem_openStrip_iff]
      simpa [add_im, ofReal_im, mul_im, I_im, I_re, abs_of_pos hb_pos] using hb_lt
  have hf_bot_cont : Continuous fun u : ℝ ↦ f ((u : ℂ) - (b : ℂ) * I) :=
    hf.differentiableOn.continuousOn.comp_continuous (by fun_prop) fun u ↦ by
      rw [Quadrature.mem_openStrip_iff]
      simpa [sub_im, ofReal_im, mul_im, I_im, I_re, abs_of_pos hb_pos] using hb_lt
  have hf_top_int : Integrable (fun u : ℝ ↦ f ((u : ℂ) + (b : ℂ) * I)) :=
    hb_int.mono' hf_top_cont.aestronglyMeasurable
      (ae_of_all _ fun u ↦ le_add_of_nonneg_right (norm_nonneg _))
  have hf_bot_int : Integrable (fun u : ℝ ↦ f ((u : ℂ) - (b : ℂ) * I)) :=
    hb_int.mono' hf_bot_cont.aestronglyMeasurable
      (ae_of_all _ fun u ↦ le_add_of_nonneg_left (norm_nonneg _))
  have h2b_ne : -2 * b ≠ 0 := by linarith
  have hf_top_s_int : Integrable (fun t : ℝ ↦ ‖f (((-2 * b * t : ℝ) : ℂ) + (b : ℂ) * I)‖) :=
    (hf_top_int.norm.comp_mul_left' h2b_ne).congr (ae_of_all _ fun _ ↦ rfl)
  have hf_bot_s_int : Integrable (fun t : ℝ ↦ ‖f (((-2 * b * t : ℝ) : ℂ) - (b : ℂ) * I)‖) :=
    (hf_bot_int.norm.comp_mul_left' h2b_ne).congr (ae_of_all _ fun _ ↦ rfl)
  have hK0_bound : ∀ τ : ℝ, Complex.stripPoissonKernel₀ x' τ ≤ (Real.sin (Real.pi * x'))⁻¹ :=
    fun τ ↦ by
      have h1 := Complex.stripPoissonKernel₀_le_inv_sin_mul_exp hx' τ
      have h2 : Real.exp (-(Real.pi * |τ|)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      exact h1.trans (mul_le_of_le_one_right (inv_nonneg.mpr (Real.sin_pos_of_pos_of_lt_pi
        (mul_pos Real.pi_pos hx'.1) (by nlinarith [Real.pi_pos, hx'.2])).le) h2)
  have hK1_bound : ∀ τ : ℝ, Complex.stripPoissonKernel₁ x' τ ≤ (Real.sin (Real.pi * x'))⁻¹ :=
    fun τ ↦ by
      have h1 := Complex.stripPoissonKernel₁_le_inv_sin_mul_exp hx' τ
      have h2 : Real.exp (-(Real.pi * |τ|)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      exact h1.trans (mul_le_of_le_one_right (inv_nonneg.mpr (Real.sin_pos_of_pos_of_lt_pi
        (mul_pos Real.pi_pos hx'.1) (by nlinarith [Real.pi_pos, hx'.2])).le) h2)
  have hpt_enorm : ∀ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ₑ ≤
      (∫⁻ t : ℝ, ENNReal.ofReal (Complex.stripPoissonKernel₀ x' (-(x / (2 * b)) - t) *
        ‖f (((-2 * b * t : ℝ) : ℂ) - (b : ℂ) * I)‖)) +
      ∫⁻ t : ℝ, ENNReal.ofReal (Complex.stripPoissonKernel₁ x' (-(x / (2 * b)) - t) *
        ‖f (((-2 * b * t : ℝ) : ℂ) + (b : ℂ) * I)‖) := by
    intro x
    have hrep := strip_poisson_rep hf hb_pos hb_lt hy (x := x)
    dsimp only at hrep
    have hK0_cont : Continuous (fun t : ℝ ↦ Complex.stripPoissonKernel₀ x' (-(x / (2 * b)) - t)) :=
      (Complex.continuous_stripPoissonKernel₀ hx').comp (continuous_const.sub continuous_id)
    have hK1_cont : Continuous (fun t : ℝ ↦ Complex.stripPoissonKernel₁ x' (-(x / (2 * b)) - t)) :=
      (Complex.continuous_stripPoissonKernel₁ hx').comp (continuous_const.sub continuous_id)
    have hint0 : Integrable (fun t : ℝ ↦ Complex.stripPoissonKernel₀ x' (-(x / (2 * b)) - t) •
        f (((-2 * b * t : ℝ) : ℂ) - (b : ℂ) * I)) :=
      (hf_bot_s_int.const_mul (Real.sin (Real.pi * x'))⁻¹).mono'
        (hK0_cont.smul (hf_bot_cont.comp (by fun_prop))).aestronglyMeasurable
        (ae_of_all _ fun t ↦ by
          rw [norm_smul, Real.norm_of_nonneg (Complex.stripPoissonKernel₀_pos hx' _).le]
          exact mul_le_mul_of_nonneg_right (hK0_bound _) (norm_nonneg _))
    have hint1 : Integrable (fun t : ℝ ↦ Complex.stripPoissonKernel₁ x' (-(x / (2 * b)) - t) •
        f (((-2 * b * t : ℝ) : ℂ) + (b : ℂ) * I)) :=
      (hf_top_s_int.const_mul (Real.sin (Real.pi * x'))⁻¹).mono'
        (hK1_cont.smul (hf_top_cont.comp (by fun_prop))).aestronglyMeasurable
        (ae_of_all _ fun t ↦ by
          rw [norm_smul, Real.norm_of_nonneg (Complex.stripPoissonKernel₁_pos hx' _).le]
          exact mul_le_mul_of_nonneg_right (hK1_bound _) (norm_nonneg _))
    have hnorm : ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤
        (∫ t : ℝ, Complex.stripPoissonKernel₀ x' (-(x / (2 * b)) - t) *
          ‖f (((-2 * b * t : ℝ) : ℂ) - (b : ℂ) * I)‖) +
        ∫ t : ℝ, Complex.stripPoissonKernel₁ x' (-(x / (2 * b)) - t) *
          ‖f (((-2 * b * t : ℝ) : ℂ) + (b : ℂ) * I)‖ := by
      rw [hrep]
      refine (norm_add_le _ _).trans ((add_le_add
        (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _)).trans_eq ?_)
      congr 1 <;> refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      · dsimp only [x']
        rw [norm_smul, Real.norm_of_nonneg (Complex.stripPoissonKernel₀_pos hx' _).le]
      · dsimp only [x']
        rw [norm_smul, Real.norm_of_nonneg (Complex.stripPoissonKernel₁_pos hx' _).le]
    have h0_nn : 0 ≤ᵐ[volume] fun t : ℝ ↦ Complex.stripPoissonKernel₀ x' (-(x / (2 * b)) - t) *
        ‖f (((-2 * b * t : ℝ) : ℂ) - (b : ℂ) * I)‖ :=
      ae_of_all _ fun t ↦ mul_nonneg (Complex.stripPoissonKernel₀_pos hx' _).le (norm_nonneg _)
    have h1_nn : 0 ≤ᵐ[volume] fun t : ℝ ↦ Complex.stripPoissonKernel₁ x' (-(x / (2 * b)) - t) *
        ‖f (((-2 * b * t : ℝ) : ℂ) + (b : ℂ) * I)‖ :=
      ae_of_all _ fun t ↦ mul_nonneg (Complex.stripPoissonKernel₁_pos hx' _).le (norm_nonneg _)
    have h0_int : Integrable (fun t : ℝ ↦ Complex.stripPoissonKernel₀ x' (-(x / (2 * b)) - t) *
        ‖f (((-2 * b * t : ℝ) : ℂ) - (b : ℂ) * I)‖) := by
      simpa only [norm_smul, Real.norm_of_nonneg (Complex.stripPoissonKernel₀_pos hx' _).le]
        using hint0.norm
    have h1_int : Integrable (fun t : ℝ ↦ Complex.stripPoissonKernel₁ x' (-(x / (2 * b)) - t) *
        ‖f (((-2 * b * t : ℝ) : ℂ) + (b : ℂ) * I)‖) := by
      simpa only [norm_smul, Real.norm_of_nonneg (Complex.stripPoissonKernel₁_pos hx' _).le]
        using hint1.norm
    calc ‖f ((x : ℂ) + (y : ℂ) * I)‖ₑ
        = ENNReal.ofReal ‖f ((x : ℂ) + (y : ℂ) * I)‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal ((∫ t : ℝ, Complex.stripPoissonKernel₀ x' (-(x / (2 * b)) - t) *
            ‖f (((-2 * b * t : ℝ) : ℂ) - (b : ℂ) * I)‖) +
          ∫ t : ℝ, Complex.stripPoissonKernel₁ x' (-(x / (2 * b)) - t) *
            ‖f (((-2 * b * t : ℝ) : ℂ) + (b : ℂ) * I)‖) := ENNReal.ofReal_le_ofReal hnorm
      _ = _ := by
        rw [ENNReal.ofReal_add (integral_nonneg fun _ ↦ mul_nonneg
            (Complex.stripPoissonKernel₀_pos hx' _).le (norm_nonneg _))
          (integral_nonneg fun _ ↦ mul_nonneg
            (Complex.stripPoissonKernel₁_pos hx' _).le (norm_nonneg _)),
          ofReal_integral_eq_lintegral_ofReal h0_int h0_nn,
          ofReal_integral_eq_lintegral_ofReal h1_int h1_nn]
  have hc_ne : -(2 * b)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by positivity))
  have hK0_slice : ∀ t : ℝ,
      (∫⁻ x : ℝ, ENNReal.ofReal (Complex.stripPoissonKernel₀ x' (-(x / (2 * b)) - t))) =
        ENNReal.ofReal ((2 * b) * (1 - x')) := fun t ↦ by
    have heq : (fun x : ℝ ↦ Complex.stripPoissonKernel₀ x' (-(x / (2 * b)) - t)) =
        fun x : ℝ ↦ Complex.stripPoissonKernel₀ x' ((-(2 * b)⁻¹) * x - t) := by
      ext x; ring_nf
    have hint_x : Integrable (fun x : ℝ ↦ Complex.stripPoissonKernel₀ x' (-(x / (2 * b)) - t)) :=
      heq ▸ ((Complex.integrable_stripPoissonKernel₀ hx').comp_sub_right t).comp_mul_left' hc_ne
    rw [← ofReal_integral_eq_lintegral_ofReal hint_x
      (ae_of_all _ fun _ ↦ (Complex.stripPoissonKernel₀_pos hx' _).le), heq,
      Measure.integral_comp_mul_left
        (fun u : ℝ ↦ Complex.stripPoissonKernel₀ x' (u - t)) (-(2 * b)⁻¹),
      integral_sub_right_eq_self, Complex.integral_stripPoissonKernel₀ hx']
    congr 1
    rw [inv_neg, inv_inv, abs_neg, abs_of_pos (by positivity), smul_eq_mul]
  have hK1_slice : ∀ t : ℝ,
      (∫⁻ x : ℝ, ENNReal.ofReal (Complex.stripPoissonKernel₁ x' (-(x / (2 * b)) - t))) =
        ENNReal.ofReal ((2 * b) * x') := fun t ↦ by
    have heq : (fun x : ℝ ↦ Complex.stripPoissonKernel₁ x' (-(x / (2 * b)) - t)) =
        fun x : ℝ ↦ Complex.stripPoissonKernel₁ x' ((-(2 * b)⁻¹) * x - t) := by
      ext x; ring_nf
    have hint_x : Integrable (fun x : ℝ ↦ Complex.stripPoissonKernel₁ x' (-(x / (2 * b)) - t)) :=
      heq ▸ ((Complex.integrable_stripPoissonKernel₁ hx').comp_sub_right t).comp_mul_left' hc_ne
    rw [← ofReal_integral_eq_lintegral_ofReal hint_x
      (ae_of_all _ fun _ ↦ (Complex.stripPoissonKernel₁_pos hx' _).le), heq,
      Measure.integral_comp_mul_left
        (fun u : ℝ ↦ Complex.stripPoissonKernel₁ x' (u - t)) (-(2 * b)⁻¹),
      integral_sub_right_eq_self, Complex.integral_stripPoissonKernel₁ hx']
    congr 1
    rw [inv_neg, inv_inv, abs_neg, abs_of_pos (by positivity), smul_eq_mul]
  have hm0 : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal (Complex.stripPoissonKernel₀ x' (-(p.1 / (2 * b)) - p.2) *
        ‖f (((-2 * b * p.2 : ℝ) : ℂ) - (b : ℂ) * I)‖) :=
    (ENNReal.continuous_ofReal.comp <|
      ((Complex.continuous_stripPoissonKernel₀ hx').comp (by fun_prop)).mul
        (Continuous.norm (hf_bot_cont.comp (by fun_prop)))).measurable
  have hm1 : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal (Complex.stripPoissonKernel₁ x' (-(p.1 / (2 * b)) - p.2) *
        ‖f (((-2 * b * p.2 : ℝ) : ℂ) + (b : ℂ) * I)‖) :=
    (ENNReal.continuous_ofReal.comp <|
      ((Complex.continuous_stripPoissonKernel₁ hx').comp (by fun_prop)).mul
        (Continuous.norm (hf_top_cont.comp (by fun_prop)))).measurable
  have hI0 : (∫⁻ x : ℝ, ∫⁻ t : ℝ, ENNReal.ofReal
      (Complex.stripPoissonKernel₀ x' (-(x / (2 * b)) - t) *
        ‖f (((-2 * b * t : ℝ) : ℂ) - (b : ℂ) * I)‖)) =
      ENNReal.ofReal ((1 - x') * ∫ u : ℝ, ‖f ((u : ℂ) - (b : ℂ) * I)‖) := by
    rw [lintegral_lintegral_swap hm0.aemeasurable]
    have hsplit : ∀ t : ℝ, (∫⁻ x : ℝ, ENNReal.ofReal
        (Complex.stripPoissonKernel₀ x' (-(x / (2 * b)) - t) *
          ‖f (((-2 * b * t : ℝ) : ℂ) - (b : ℂ) * I)‖)) =
        ENNReal.ofReal ((2 * b) * (1 - x')) *
          ENNReal.ofReal ‖f (((-2 * b * t : ℝ) : ℂ) - (b : ℂ) * I)‖ := by
      intro t
      have hmeasK0 : Measurable fun x : ℝ ↦
          ENNReal.ofReal (Complex.stripPoissonKernel₀ x' (-(x / (2 * b)) - t)) :=
        (ENNReal.continuous_ofReal.comp
          ((Complex.continuous_stripPoissonKernel₀ hx').comp (by fun_prop))).measurable
      simp_rw [ENNReal.ofReal_mul (Complex.stripPoissonKernel₀_pos hx' _).le]
      rw [lintegral_mul_const _ hmeasK0, hK0_slice t]
    simp_rw [hsplit]
    have hmeasBot : Measurable fun t : ℝ ↦
        ENNReal.ofReal ‖f (((-2 * b * t : ℝ) : ℂ) - (b : ℂ) * I)‖ :=
      (ENNReal.continuous_ofReal.comp
        (Continuous.norm (hf_bot_cont.comp (by fun_prop)))).measurable
    rw [lintegral_const_mul _ hmeasBot,
      ← ofReal_integral_eq_lintegral_ofReal hf_bot_s_int (ae_of_all _ fun _ ↦ norm_nonneg _),
      ← ENNReal.ofReal_mul (by nlinarith [hx'.2, hb_pos]),
      Measure.integral_comp_mul_left (fun u : ℝ ↦ ‖f ((u : ℂ) - (b : ℂ) * I)‖) (-2 * b)]
    congr 1
    rw [abs_of_neg (inv_lt_zero.mpr (by linarith)), neg_inv, smul_eq_mul]
    have hb0 : b ≠ 0 := hb_pos.ne'
    field_simp
  have hI1 : (∫⁻ x : ℝ, ∫⁻ t : ℝ, ENNReal.ofReal
      (Complex.stripPoissonKernel₁ x' (-(x / (2 * b)) - t) *
        ‖f (((-2 * b * t : ℝ) : ℂ) + (b : ℂ) * I)‖)) =
      ENNReal.ofReal (x' * ∫ u : ℝ, ‖f ((u : ℂ) + (b : ℂ) * I)‖) := by
    rw [lintegral_lintegral_swap hm1.aemeasurable]
    have hsplit : ∀ t : ℝ, (∫⁻ x : ℝ, ENNReal.ofReal
        (Complex.stripPoissonKernel₁ x' (-(x / (2 * b)) - t) *
          ‖f (((-2 * b * t : ℝ) : ℂ) + (b : ℂ) * I)‖)) =
        ENNReal.ofReal ((2 * b) * x') *
          ENNReal.ofReal ‖f (((-2 * b * t : ℝ) : ℂ) + (b : ℂ) * I)‖ := by
      intro t
      have hmeasK1 : Measurable fun x : ℝ ↦
          ENNReal.ofReal (Complex.stripPoissonKernel₁ x' (-(x / (2 * b)) - t)) :=
        (ENNReal.continuous_ofReal.comp
          ((Complex.continuous_stripPoissonKernel₁ hx').comp (by fun_prop))).measurable
      simp_rw [ENNReal.ofReal_mul (Complex.stripPoissonKernel₁_pos hx' _).le]
      rw [lintegral_mul_const _ hmeasK1, hK1_slice t]
    simp_rw [hsplit]
    have hmeasTop : Measurable fun t : ℝ ↦
        ENNReal.ofReal ‖f (((-2 * b * t : ℝ) : ℂ) + (b : ℂ) * I)‖ :=
      (ENNReal.continuous_ofReal.comp
        (Continuous.norm (hf_top_cont.comp (by fun_prop)))).measurable
    rw [lintegral_const_mul _ hmeasTop,
      ← ofReal_integral_eq_lintegral_ofReal hf_top_s_int (ae_of_all _ fun _ ↦ norm_nonneg _),
      ← ENNReal.ofReal_mul (by nlinarith [hx'.1, hb_pos]),
      Measure.integral_comp_mul_left (fun u : ℝ ↦ ‖f ((u : ℂ) + (b : ℂ) * I)‖) (-2 * b)]
    congr 1
    rw [abs_of_neg (inv_lt_zero.mpr (by linarith)), neg_inv, smul_eq_mul]
    have hb0 : b ≠ 0 := hb_pos.ne'
    field_simp
  calc ∫⁻ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ₑ
      ≤ ∫⁻ x : ℝ, ((∫⁻ t : ℝ, ENNReal.ofReal
            (Complex.stripPoissonKernel₀ x' (-(x / (2 * b)) - t) *
              ‖f (((-2 * b * t : ℝ) : ℂ) - (b : ℂ) * I)‖)) +
          ∫⁻ t : ℝ, ENNReal.ofReal
            (Complex.stripPoissonKernel₁ x' (-(x / (2 * b)) - t) *
              ‖f (((-2 * b * t : ℝ) : ℂ) + (b : ℂ) * I)‖)) := lintegral_mono hpt_enorm
    _ = (∫⁻ x : ℝ, ∫⁻ t : ℝ, ENNReal.ofReal
            (Complex.stripPoissonKernel₀ x' (-(x / (2 * b)) - t) *
              ‖f (((-2 * b * t : ℝ) : ℂ) - (b : ℂ) * I)‖)) +
        ∫⁻ x : ℝ, ∫⁻ t : ℝ, ENNReal.ofReal
          (Complex.stripPoissonKernel₁ x' (-(x / (2 * b)) - t) *
            ‖f (((-2 * b * t : ℝ) : ℂ) + (b : ℂ) * I)‖) :=
      lintegral_add_left' (by simpa using hm0.lintegral_prod_right'.aemeasurable) _
    _ = ENNReal.ofReal ((1 - x') * ∫ u : ℝ, ‖f ((u : ℂ) - (b : ℂ) * I)‖) +
        ENNReal.ofReal (x' * ∫ u : ℝ, ‖f ((u : ℂ) + (b : ℂ) * I)‖) := by rw [hI0, hI1]
    _ = ENNReal.ofReal ((1 - x') * (∫ u : ℝ, ‖f ((u : ℂ) - (b : ℂ) * I)‖) +
        x' * (∫ u : ℝ, ‖f ((u : ℂ) + (b : ℂ) * I)‖)) := by
      rw [ENNReal.ofReal_add
        (mul_nonneg (by linarith [hx'.2]) (integral_nonneg fun _ ↦ norm_nonneg _))
        (mul_nonneg hx'.1.le (integral_nonneg fun _ ↦ norm_nonneg _))]
    _ ≤ ENNReal.ofReal (∫ u : ℝ, ‖f ((u : ℂ) + (b : ℂ) * I)‖ + ‖f ((u : ℂ) - (b : ℂ) * I)‖) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have h0_nn : 0 ≤ ∫ u : ℝ, ‖f ((u : ℂ) - (b : ℂ) * I)‖ :=
        integral_nonneg fun _ ↦ norm_nonneg _
      have h1_nn : 0 ≤ ∫ u : ℝ, ‖f ((u : ℂ) + (b : ℂ) * I)‖ :=
        integral_nonneg fun _ ↦ norm_nonneg _
      rw [integral_add hf_top_int.norm hf_bot_int.norm]
      nlinarith [hx'.1, hx'.2]

/-- Every function in `Approximation.FuncSpaceBDd d` is `L¹(ℝ)`-integrable on every horizontal
line `x ↦ f (x + y * I)` inside `{z : ℂ | |z.im| < d}`. -/
theorem FuncSpaceBDd.integrable_horiz {d : ℝ} {f : ℂ → ℂ} (hf : FuncSpaceBDd d f)
    {y : ℝ} (hy : |y| < d) :
    Integrable (fun x : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) := by
  have hmem : ∀ᶠ b : ℝ in 𝓝[<] d, b ∈ Set.Ioo |y| d := Ioo_mem_nhdsLT hy
  obtain ⟨b, ⟨hb1, hb2⟩, hb_int⟩ := (hmem.and hf.eventually_integrable_horiz).exists
  have hb_pos : 0 < b := lt_of_le_of_lt (abs_nonneg y) hb1
  have hcont : Continuous (fun x : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) :=
    hf.differentiableOn.continuousOn.comp_continuous (by fun_prop) fun x ↦ by
      rw [Quadrature.mem_openStrip_iff]
      simpa [add_im, ofReal_im, mul_im, I_im, I_re] using hy
  have hfin : HasFiniteIntegral (fun x : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) :=
    (lintegral_horiz_le_of_bd hf hb_pos hb2 hb1 hb_int).trans_lt ENNReal.ofReal_lt_top
  exact ⟨hcont.aestronglyMeasurable, hfin⟩

/-- Every function in `Approximation.FuncSpaceBDd d` is `L¹(ℝ)`-integrable along the real axis. -/
theorem FuncSpaceBDd.integrable_real {d : ℝ} {f : ℂ → ℂ} (hf : FuncSpaceBDd d f) :
    Integrable (fun x : ℝ ↦ f (x : ℂ)) := by
  simpa using hf.integrable_horiz (y := 0) (by simpa using hf.pos)

/-- Uniform horizontal `L¹` bound: for `f ∈ B(D_d)` and every `|y| < d`,
`∫ x : ℝ, ‖f (x + y * I)‖ ≤ stripHardyNorm f d`. -/
theorem FuncSpaceBDd.integral_norm_horiz_le {d : ℝ} {f : ℂ → ℂ} (hf : FuncSpaceBDd d f)
    {y : ℝ} (hy : |y| < d) :
    ∫ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ stripHardyNorm f d := by
  have hint_y := hf.integrable_horiz hy
  have hev : ∀ᶠ (b : ℝ) in 𝓝[<] d,
      ∫ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤
        ∫ u : ℝ, ‖f ((u : ℂ) + (b : ℂ) * I)‖ + ‖f ((u : ℂ) - (b : ℂ) * I)‖ := by
    filter_upwards [Ioo_mem_nhdsLT hy, hf.eventually_integrable_horiz] with b hb hb_int
    have hb_pos : 0 < b := lt_of_le_of_lt (abs_nonneg y) hb.1
    have hle := lintegral_horiz_le_of_bd hf hb_pos hb.2 hb.1 hb_int
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hint_y] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦
      add_nonneg (norm_nonneg _) (norm_nonneg _))).mp hle
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hf.tendsto_stripHardyNorm hev

end PoissonStrip

end Approximation
