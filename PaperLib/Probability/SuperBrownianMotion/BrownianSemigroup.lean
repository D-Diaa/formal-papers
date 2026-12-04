module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential

import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Brownian Heat Semigroup on Euclidean Space

This module develops the Brownian heat semigroup $P_t f$ on $\mathbb{R}^d$ (for any $d \ge 0$,
with generator $\frac{1}{2}\Delta$, realized via `TauCeti.heatCauchyPotential` at time $t / 2$)
and establishes its positivity, monotonicity, $L^\infty$-contraction, linearity,
Chapman-Kolmogorov semigroup law, joint continuity, $C^\infty$ smoothing, $L^1(\mathbb{R}^d)$ mass
conservation, parabolic rescaling, spatial translation equivariance, and Fubini/measurability
properties for time-dependent kernels.

## Main declarations

* `ProbabilityTheory.sbmHeatSemigroup`, `ProbabilityTheory.sbmHeatSemigroup_def`,
  `ProbabilityTheory.sbmHeatSemigroup_apply`, `ProbabilityTheory.sbmHeatSemigroup_of_nonpos`,
  `ProbabilityTheory.sbmHeatSemigroup_zero`, `ProbabilityTheory.sbmHeatSemigroup_of_pos`.
* `ProbabilityTheory.sbmHeatSemigroup_nonneg`, `ProbabilityTheory.sbmHeatSemigroup_mono`,
  `ProbabilityTheory.abs_sbmHeatSemigroup_le`, `ProbabilityTheory.sbmHeatSemigroup_const`,
  `ProbabilityTheory.sbmHeatSemigroup_add_fun`, `ProbabilityTheory.sbmHeatSemigroup_smul`,
  `ProbabilityTheory.sbmHeatSemigroup_sub_fun`, `ProbabilityTheory.abs_sbmHeatSemigroup_sub_le`.
* `ProbabilityTheory.sbmHeatSemigroup_semigroup`, `ProbabilityTheory.continuous_sbmHeatSemigroup`,
  `ProbabilityTheory.tendsto_sbmHeatSemigroup_zero`,
  `ProbabilityTheory.contDiff_sbmHeatSemigroup`, `ProbabilityTheory.integrable_sbmHeatSemigroup`,
  `ProbabilityTheory.integral_sbmHeatSemigroup_eq`, `ProbabilityTheory.sbmHeatSemigroup_rescale`,
  `ProbabilityTheory.sbmHeatSemigroup_translate`.
* `ProbabilityTheory.stronglyMeasurable_sbmHeatSemigroup_comp`,
  `ProbabilityTheory.intervalIntegrable_sbmHeatSemigroup`,
  `ProbabilityTheory.sbmHeatSemigroup_integral_sbmHeatSemigroup`.
-/

@[expose] public section

noncomputable section

namespace ProbabilityTheory

open Filter MeasureTheory Real Set Topology
open scoped Convolution ContDiff Interval NNReal

/-! ### 1. Definition and Basic Kernel Representation -/

section BrownianSemigroup

/-- The **Brownian heat semigroup** $P_t f$ on $\mathbb{R}^d$ ($d \ge 0$, with generator
$\frac{1}{2}\Delta$), realized via `TauCeti.heatCauchyPotential` at time $t / 2$. For $t \le 0$ it
acts as the identity $P_t f = f$, and for $t > 0$ it is convolution with the standard Brownian
transition density $p(t, x) = (2 \pi t)^{-d/2} \exp(-\|x\|^2 / (2 t))$. -/
def sbmHeatSemigroup {d : ℕ} (t : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  TauCeti.heatCauchyPotential f (t / 2) x

/-- Function-level definitional formula for `ProbabilityTheory.sbmHeatSemigroup`. -/
lemma sbmHeatSemigroup_def {d : ℕ} (t : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    sbmHeatSemigroup t f = fun x ↦ TauCeti.heatCauchyPotential f (t / 2) x := rfl

/-- Pointwise definitional formula for `ProbabilityTheory.sbmHeatSemigroup`. -/
lemma sbmHeatSemigroup_apply {d : ℕ} (t : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    sbmHeatSemigroup t f x = TauCeti.heatCauchyPotential f (t / 2) x := rfl

/-- For nonpositive time $t \le 0$, `sbmHeatSemigroup t` acts as the identity. -/
lemma sbmHeatSemigroup_of_nonpos {d : ℕ} {t : ℝ} (ht : t ≤ 0)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sbmHeatSemigroup t f x = f x :=
  TauCeti.heatCauchyPotential_of_nonpos f (by linarith) x

/-- At $t = 0$, `sbmHeatSemigroup 0` is the identity. -/
@[simp, grind =]
lemma sbmHeatSemigroup_zero {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    sbmHeatSemigroup 0 f x = f x :=
  sbmHeatSemigroup_of_nonpos le_rfl f x

/-- For $t > 0$, `sbmHeatSemigroup t f x` is the integral against the Brownian transition kernel
`TauCeti.heatKernel (t / 2) (x - y)`. -/
theorem sbmHeatSemigroup_of_pos {d : ℕ} {t : ℝ} (ht : 0 < t)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sbmHeatSemigroup t f x = ∫ y, TauCeti.heatKernel (t / 2) (x - y) * f y := by
  rw [sbmHeatSemigroup_apply, TauCeti.heatCauchyPotential_eq_convolution f (half_pos ht) x,
    convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  exact (integral_sub_left_eq_self
    (fun y ↦ TauCeti.heatKernel (t / 2) y * f (x - y)) volume x).symm.trans
    (by simp [sub_sub_cancel])

private lemma integrable_heatKernel_one_mul_bdd {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {M : ℝ} (hf_m : Measurable f) (hf_b : ∀ y, |f y| ≤ M) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ TauCeti.heatKernel 1 y * f (x - √(t / 2) • y)) volume := by
  by_cases hst : √(t / 2) = 0
  · simpa [hst] using (TauCeti.integrable_heatKernel
      (E := EuclideanSpace ℝ (Fin d)) one_pos).mul_const (f x)
  · have hmap : QuasiMeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) ↦ x - √(t / 2) • y)
        volume volume :=
      (quasiMeasurePreserving_sub_left_of_right_invariant volume x).comp
        (Measure.quasiMeasurePreserving_smul volume hst)
    refine ((TauCeti.integrable_heatKernel
      (E := EuclideanSpace ℝ (Fin d)) one_pos).mul_const M).mono'
      (((TauCeti.contDiff_heatKernel (E := EuclideanSpace ℝ (Fin d)) (k := 0)
        1).continuous.aestronglyMeasurable).mul
        (hf_m.aestronglyMeasurable.comp_quasiMeasurePreserving hmap))
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.heatKernel_pos one_pos y).le]
    exact mul_le_mul_of_nonneg_left (hf_b _) (TauCeti.heatKernel_pos one_pos y).le

/-! ### 2. Order, Contraction, Linearity, Semigroup, Regularity, and Scaling -/

/-- The Brownian heat semigroup preserves pointwise nonnegativity. -/
theorem sbmHeatSemigroup_nonneg {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ y, 0 ≤ f y) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ sbmHeatSemigroup t f x := by
  rw [sbmHeatSemigroup_apply, TauCeti.heatCauchyPotential_def]
  exact integral_nonneg fun y ↦ mul_nonneg (TauCeti.heatKernel_pos one_pos y).le (hf _)

/-- Monotonicity of `sbmHeatSemigroup` on bounded measurable functions. -/
theorem sbmHeatSemigroup_mono {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_m : Measurable f) (hf_b : ∃ M₁, ∀ y, |f y| ≤ M₁)
    (hg_m : Measurable g) (hg_b : ∃ M₂, ∀ y, |g y| ≤ M₂)
    (hle : ∀ y, f y ≤ g y) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sbmHeatSemigroup t f x ≤ sbmHeatSemigroup t g x := by
  obtain ⟨M₁, hM₁⟩ := hf_b; obtain ⟨M₂, hM₂⟩ := hg_b
  simp only [sbmHeatSemigroup_apply, TauCeti.heatCauchyPotential_def, smul_eq_mul]
  exact integral_mono (integrable_heatKernel_one_mul_bdd hf_m hM₁ t x)
    (integrable_heatKernel_one_mul_bdd hg_m hM₂ t x)
    fun y ↦ mul_le_mul_of_nonneg_left (hle _) (TauCeti.heatKernel_pos one_pos y).le

/-- Uniform $L^\infty$-contraction bound for `sbmHeatSemigroup`. -/
theorem abs_sbmHeatSemigroup_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ}
    (hM : ∀ y, |f y| ≤ M) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    |sbmHeatSemigroup t f x| ≤ M := by
  rw [sbmHeatSemigroup_apply]
  simpa only [Real.norm_eq_abs] using TauCeti.norm_heatCauchyPotential_le (g := f)
    (fun y ↦ by simpa only [Real.norm_eq_abs] using hM y) (t / 2) x

/-- `sbmHeatSemigroup` fixes constant functions. -/
theorem sbmHeatSemigroup_const {d : ℕ} (c : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sbmHeatSemigroup t (fun _ ↦ c) x = c := by
  rw [sbmHeatSemigroup_apply, TauCeti.heatCauchyPotential_def, integral_smul_const,
    TauCeti.integral_heatKernel one_pos, one_smul]

/-- Additivity of `sbmHeatSemigroup` on bounded measurable functions. -/
theorem sbmHeatSemigroup_add_fun {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_m : Measurable f) (hf_b : ∃ M₁, ∀ y, |f y| ≤ M₁)
    (hg_m : Measurable g) (hg_b : ∃ M₂, ∀ y, |g y| ≤ M₂)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sbmHeatSemigroup t (fun y ↦ f y + g y) x =
      sbmHeatSemigroup t f x + sbmHeatSemigroup t g x := by
  obtain ⟨M₁, hM₁⟩ := hf_b; obtain ⟨M₂, hM₂⟩ := hg_b
  simp only [sbmHeatSemigroup_apply, TauCeti.heatCauchyPotential_def, smul_eq_mul, mul_add]
  exact integral_add (integrable_heatKernel_one_mul_bdd hf_m hM₁ t x)
    (integrable_heatKernel_one_mul_bdd hg_m hM₂ t x)

/-- Linearity of `sbmHeatSemigroup` under scalar multiplication. -/
theorem sbmHeatSemigroup_smul {d : ℕ} (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sbmHeatSemigroup t (fun y ↦ c * f y) x = c * sbmHeatSemigroup t f x :=
  TauCeti.heatCauchyPotential_smul c f (t / 2) x

/-- Difference linearity of `sbmHeatSemigroup` on bounded measurable functions. -/
theorem sbmHeatSemigroup_sub_fun {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_m : Measurable f) (hf_b : ∃ M₁, ∀ y, |f y| ≤ M₁)
    (hg_m : Measurable g) (hg_b : ∃ M₂, ∀ y, |g y| ≤ M₂)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sbmHeatSemigroup t (fun y ↦ f y - g y) x = sbmHeatSemigroup t f x - sbmHeatSemigroup t g x := by
  obtain ⟨M₂, hM₂⟩ := hg_b
  have h1 := sbmHeatSemigroup_add_fun hf_m hf_b (hg_m.const_mul (-1))
    ⟨M₂, fun y ↦ by simpa using hM₂ y⟩ t x
  rw [sbmHeatSemigroup_smul (-1)] at h1
  simpa [sub_eq_add_neg] using h1

/-- Pointwise modulus domination $|P_t f(x) - P_t g(x)| \le P_t(|f - g|)(x)$. -/
theorem abs_sbmHeatSemigroup_sub_le {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {M₁ M₂ : ℝ} (hf_m : Measurable f) (hf_b : ∀ y, |f y| ≤ M₁)
    (hg_m : Measurable g) (hg_b : ∀ y, |g y| ≤ M₂) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    |sbmHeatSemigroup t f x - sbmHeatSemigroup t g x| ≤
      sbmHeatSemigroup t (fun y ↦ |f y - g y|) x := by
  rw [← sbmHeatSemigroup_sub_fun hf_m ⟨M₁, hf_b⟩ hg_m ⟨M₂, hg_b⟩ t x]
  have hsub_m : Measurable (fun y ↦ f y - g y) := hf_m.sub hg_m
  have habs_m : Measurable (fun y ↦ |f y - g y|) := continuous_abs.measurable.comp hsub_m
  have hneg_m : Measurable (fun y ↦ -|f y - g y|) := continuous_neg.measurable.comp habs_m
  have hbd : ∃ B, ∀ y, |f y - g y| ≤ B := ⟨M₁ + M₂, fun y ↦ (abs_sub _ _).trans
    (add_le_add (hf_b y) (hg_b y))⟩
  have hle := sbmHeatSemigroup_mono hsub_m hbd habs_m
    (by simpa [abs_abs] using hbd) (fun y ↦ le_abs_self _) t x
  have hge := sbmHeatSemigroup_mono hneg_m (by simpa [abs_neg, abs_abs] using hbd)
    hsub_m hbd (fun y ↦ neg_abs_le _) t x
  rw [show (fun y ↦ -|f y - g y|) = fun y ↦ (-1 : ℝ) * |f y - g y| from funext fun _ ↦ by ring,
    sbmHeatSemigroup_smul (-1)] at hge
  exact abs_le.mpr ⟨by linarith, hle⟩

/-- **Semigroup property** of `sbmHeatSemigroup` on bounded measurable functions:
$P_s (P_t f) = P_{s + t} f$ for $s, t \ge 0$. -/
theorem sbmHeatSemigroup_semigroup {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hf_m : Measurable f) (hf_b : ∃ M, ∀ y, |f y| ≤ M) (x : EuclideanSpace ℝ (Fin d)) :
    sbmHeatSemigroup s (sbmHeatSemigroup t f) x = sbmHeatSemigroup (s + t) f x := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp
  rcases ht.eq_or_lt with rfl | ht_pos
  · have h0 : sbmHeatSemigroup 0 f = f := funext (sbmHeatSemigroup_zero f)
    rw [h0, add_zero]
  obtain ⟨M, hM⟩ := hf_b
  rw [sbmHeatSemigroup_apply, sbmHeatSemigroup_def,
    TauCeti.heatCauchyPotential_eq_convolution _ (half_pos hs_pos),
    show (fun y ↦ TauCeti.heatCauchyPotential f (t / 2) y) = TauCeti.heatKernel (t / 2) ⋆ f from
      TauCeti.heatCauchyPotential_eq_convolution_fun f (half_pos ht_pos),
    sbmHeatSemigroup_apply, show (s + t) / 2 = s / 2 + t / 2 by ring,
    TauCeti.heatCauchyPotential_eq_convolution f (add_pos (half_pos hs_pos) (half_pos ht_pos)),
    ← TauCeti.heatKernel_convolution_heatKernel (half_pos hs_pos) (half_pos ht_pos)]
  exact (congrFun (convolution_assoc_of_integrable_of_ae_norm_le
    (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
    (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
    (fun a b c ↦ mul_smul a b c)
    (TauCeti.integrable_heatKernel (half_pos hs_pos))
    (TauCeti.integrable_heatKernel (half_pos ht_pos))
    hf_m.aestronglyMeasurable (ae_of_all _ hM)) x).symm

/-- Joint continuity of $(t, x) \mapsto P_t f(x)$ for bounded continuous $f$. -/
theorem continuous_sbmHeatSemigroup {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (hb : ∃ M, ∀ y, |f y| ≤ M) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ sbmHeatSemigroup p.1 f p.2) := by
  obtain ⟨M, hM⟩ := hb
  exact (TauCeti.continuous_heatCauchyPotential hf hM).comp
    ((continuous_fst.div_const 2).prodMk continuous_snd)

/-- Initial-value convergence $P_t f(x) \to f(x_0)$ as $(t, x) \to (0, x_0)$ for bounded
continuous $f$. -/
theorem tendsto_sbmHeatSemigroup_zero {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (hb : ∃ M, ∀ y, |f y| ≤ M) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ sbmHeatSemigroup p.1 f p.2)
      (𝓝 (0, x₀)) (𝓝 (f x₀)) := by
  simpa using (continuous_sbmHeatSemigroup hf hb).tendsto (0, x₀)

/-- Smoothness ($C^\infty$) of $x \mapsto P_t f(x)$ for $t > 0$ and bounded measurable $f$. -/
theorem contDiff_sbmHeatSemigroup {d : ℕ} {t : ℝ} (ht : 0 < t)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_m : Measurable f) (hf_b : ∃ M, ∀ y, |f y| ≤ M) :
    ContDiff ℝ ∞ (sbmHeatSemigroup t f) := by
  obtain ⟨M, hM⟩ := hf_b
  rw [sbmHeatSemigroup_def, show (fun x ↦ TauCeti.heatCauchyPotential f (t / 2) x) =
    TauCeti.heatKernel (t / 2) ⋆ f from
    TauCeti.heatCauchyPotential_eq_convolution_fun f (half_pos ht)]
  exact contDiff_convolution_left_of_dominated (ContinuousLinearMap.lsmul ℝ ℝ)
    (TauCeti.contDiff_heatKernel (t / 2))
    (fun k _ ↦ TauCeti.exists_integrable_norm_iteratedFDeriv_heatKernel_add_le (half_pos ht) k 1)
    hf_m.aestronglyMeasurable (ae_of_all _ hM)

/-- Integrability preservation of `sbmHeatSemigroup t` on $L^1(\mathbb{R}^d)$ for $t \ge 0$. -/
theorem integrable_sbmHeatSemigroup {d : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f volume) :
    Integrable (sbmHeatSemigroup t f) volume := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · have h0 : sbmHeatSemigroup 0 f = f := funext (sbmHeatSemigroup_zero f)
    rwa [h0]
  rw [sbmHeatSemigroup_def, show (fun x ↦ TauCeti.heatCauchyPotential f (t / 2) x) =
    TauCeti.heatKernel (t / 2) ⋆ f from
    TauCeti.heatCauchyPotential_eq_convolution_fun f (half_pos ht_pos)]
  exact (TauCeti.integrable_heatKernel (half_pos ht_pos)).integrable_convolution
    (ContinuousLinearMap.lsmul ℝ ℝ) hf

/-- Mass conservation $\int_{\mathbb{R}^d} P_t f(x)\,\mathrm{d}x = \int_{\mathbb{R}^d}
f(x)\,\mathrm{d}x$ for $t \ge 0$ and $f \in L^1(\mathbb{R}^d)$. -/
theorem integral_sbmHeatSemigroup_eq {d : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f volume) :
    ∫ x, sbmHeatSemigroup t f x = ∫ x, f x := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  rw [sbmHeatSemigroup_def, show (fun x ↦ TauCeti.heatCauchyPotential f (t / 2) x) =
    TauCeti.heatKernel (t / 2) ⋆ f from
    TauCeti.heatCauchyPotential_eq_convolution_fun f (half_pos ht_pos),
    integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
      (TauCeti.integrable_heatKernel (half_pos ht_pos)) hf]
  simp [TauCeti.integral_heatKernel (half_pos ht_pos)]

/-- Parabolic rescaling of `sbmHeatSemigroup`: for $\varepsilon > 0$,
$P_s(f(\varepsilon^{-1} \cdot))(x) = P_{\varepsilon^{-2} s} f(\varepsilon^{-1} x)$. -/
theorem sbmHeatSemigroup_rescale {d : ℕ} {ε : ℝ} (hε : 0 < ε) (s : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sbmHeatSemigroup s (fun y ↦ f (ε⁻¹ • y)) x =
      sbmHeatSemigroup (ε ^ (-2 : ℝ) * s) f (ε⁻¹ • x) := by
  have hsq : √(ε ^ (-2 : ℝ) * s / 2) = ε⁻¹ * √(s / 2) := by
    rw [show ε ^ (-2 : ℝ) * s / 2 = (ε⁻¹) ^ 2 * (s / 2) by
        rw [rpow_neg hε.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, inv_pow]; ring,
      sqrt_mul (sq_nonneg _), sqrt_sq (inv_pos.mpr hε).le]
  simp only [sbmHeatSemigroup_apply, TauCeti.heatCauchyPotential_def, smul_eq_mul]
  congr 1 with y
  rw [hsq, smul_sub, smul_smul]

/-- Spatial translation equivariance of `sbmHeatSemigroup`. -/
theorem sbmHeatSemigroup_translate {d : ℕ} (s : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x h : EuclideanSpace ℝ (Fin d)) :
    sbmHeatSemigroup s (fun y ↦ f (y + h)) x = sbmHeatSemigroup s f (x + h) := by
  simp only [sbmHeatSemigroup_apply, TauCeti.heatCauchyPotential_def, smul_eq_mul,
    sub_add_eq_add_sub]

/-! ### 3. Joint Measurability and Time-Integral Fubini Laws -/

/-- Strong measurability of parameter compositions $b \mapsto P_{\tau(b)}(g(\sigma(b)))(\xi(b))$. -/
theorem stronglyMeasurable_sbmHeatSemigroup_comp {d : ℕ} {β : Type*} [MeasurableSpace β]
    {g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable (Function.uncurry g))
    {τ σ : β → ℝ} {ξ : β → EuclideanSpace ℝ (Fin d)}
    (hτ : Measurable τ) (hσ : Measurable σ) (hξ : Measurable ξ) :
    StronglyMeasurable (fun b : β ↦ sbmHeatSemigroup (τ b) (g (σ b)) (ξ b)) := by
  have heq : (fun b : β ↦ sbmHeatSemigroup (τ b) (g (σ b)) (ξ b)) =
      fun b ↦ ∫ z : EuclideanSpace ℝ (Fin d),
        TauCeti.heatKernel 1 z * g (σ b) (ξ b - √(τ b / 2) • z) := funext fun b ↦ by
    simp only [sbmHeatSemigroup_apply, TauCeti.heatCauchyPotential_def, smul_eq_mul]
  rw [heq]
  have hm_arg : Measurable (fun p : β × EuclideanSpace ℝ (Fin d) ↦
      (σ p.1, ξ p.1 - √(τ p.1 / 2) • p.2)) :=
    (hσ.comp measurable_fst).prodMk ((hξ.comp measurable_fst).sub
      ((Real.continuous_sqrt.measurable.comp ((hτ.comp measurable_fst).div_const 2)).smul
        measurable_snd))
  have hm_k : StronglyMeasurable (fun p : β × EuclideanSpace ℝ (Fin d) ↦
      TauCeti.heatKernel (1 : ℝ) p.2) :=
    ((TauCeti.contDiff_heatKernel (E := EuclideanSpace ℝ (Fin d)) (k := 0)
      1).continuous.stronglyMeasurable).comp_measurable measurable_snd
  exact (hm_k.mul (hg.stronglyMeasurable.comp_measurable hm_arg)).integral_prod_right'

/-- Interval integrability of $s \mapsto P_{t - s}(g(s))(x)$ on $[0, t]$ for uniformly bounded
jointly measurable $g$ on $[0, T]$ with $t \in [0, T]$. -/
theorem intervalIntegrable_sbmHeatSemigroup {d : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {t T M : ℝ} (hg : Measurable (Function.uncurry g)) (hM : ∀ s ∈ Icc 0 T, ∀ y, |g s y| ≤ M)
    (ht : t ∈ Icc 0 T) (x : EuclideanSpace ℝ (Fin d)) :
    IntervalIntegrable (fun s ↦ sbmHeatSemigroup (t - s) (g s) x) volume 0 t := by
  have hsm : StronglyMeasurable (fun s ↦ sbmHeatSemigroup (t - s) (g s) x) :=
    stronglyMeasurable_sbmHeatSemigroup_comp hg (measurable_const.sub measurable_id)
      measurable_id measurable_const
  refine (intervalIntegrable_const (c := M)).mono_fun' hsm.aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_uIoc).mono fun s hs ↦ ?_
  rw [uIoc_of_le ht.1] at hs
  exact abs_sbmHeatSemigroup_le (hM s ⟨hs.1.le, hs.2.trans ht.2⟩) _ x

/-- Fubini interchange of $P_\tau$ with Duhamel time integration:
$P_\tau\bigl(\int_0^a P_{a - s}(g(s))\,\mathrm{d}s\bigr)(x) =
\int_0^a P_{\tau + (a - s)}(g(s))(x)\,\mathrm{d}s$. -/
theorem sbmHeatSemigroup_integral_sbmHeatSemigroup {d : ℕ}
    {g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {a τ M : ℝ} (ha : 0 ≤ a) (hτ : 0 ≤ τ)
    (hg : Measurable (Function.uncurry g)) (hM : ∀ s ∈ Icc 0 a, ∀ y, |g s y| ≤ M)
    (x : EuclideanSpace ℝ (Fin d)) :
    sbmHeatSemigroup τ (fun z ↦ ∫ s in (0 : ℝ)..a, sbmHeatSemigroup (a - s) (g s) z) x =
      ∫ s in (0 : ℝ)..a, sbmHeatSemigroup (τ + (a - s)) (g s) x := by
  rw [sbmHeatSemigroup_apply, TauCeti.heatCauchyPotential_def]
  simp only [smul_eq_mul]
  set Φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s z ↦
    TauCeti.heatKernel 1 z * sbmHeatSemigroup (a - s) (g s) (x - √(τ / 2) • z)
  have hΦ_sm : StronglyMeasurable (Function.uncurry Φ) :=
    (((TauCeti.contDiff_heatKernel (E := EuclideanSpace ℝ (Fin d)) (k := 0)
      1).continuous.stronglyMeasurable).comp_measurable measurable_snd).mul
      (stronglyMeasurable_sbmHeatSemigroup_comp hg (measurable_const.sub measurable_fst)
        measurable_fst
        (measurable_const.sub ((measurable_const (a := √(τ / 2))).smul measurable_snd)))
  have hΦ_int : Integrable (Function.uncurry Φ) ((volume.restrict (Ioc 0 a)).prod volume) := by
    have hdom : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        (1 : ℝ) * (TauCeti.heatKernel 1 p.2 * max M 0))
        ((volume.restrict (Ioc 0 a)).prod volume) :=
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mul_prod
        ((TauCeti.integrable_heatKernel one_pos).mul_const (max M 0))
    refine hdom.mono' hΦ_sm.aestronglyMeasurable ?_
    have hprod : (volume.restrict (Ioc 0 a)).prod (volume : Measure (EuclideanSpace ℝ (Fin d))) =
        volume.restrict (Ioc 0 a ×ˢ univ) := by
      have h1 : (volume.restrict (Ioc 0 a)).prod
          ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict univ) =
          (volume.prod volume).restrict (Ioc 0 a ×ˢ univ) := Measure.prod_restrict (Ioc 0 a) univ
      rw [Measure.restrict_univ] at h1
      exact h1
    rw [hprod]
    refine (ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun p hp ↦ ?_
    change |TauCeti.heatKernel 1 p.2 * sbmHeatSemigroup (a - p.1) (g p.1) (x - √(τ / 2) • p.2)| ≤
      1 * (TauCeti.heatKernel 1 p.2 * max M 0)
    rw [abs_mul, one_mul, abs_of_nonneg (TauCeti.heatKernel_pos one_pos p.2).le]
    exact mul_le_mul_of_nonneg_left
      ((abs_sbmHeatSemigroup_le (hM p.1 ⟨hp.1.1.le, hp.1.2⟩) _ _).trans (le_max_left _ _))
      (TauCeti.heatKernel_pos one_pos p.2).le
  have hswap := intervalIntegral_integral_swap (a := 0) (b := a) (f := Φ)
    (by simpa [uIoc_of_le ha] using hΦ_int)
  have hcongr : (fun z ↦ TauCeti.heatKernel 1 z *
      ∫ s in (0 : ℝ)..a, sbmHeatSemigroup (a - s) (g s) (x - √(τ / 2) • z)) =
      fun z ↦ ∫ s in (0 : ℝ)..a, Φ s z :=
    funext fun z ↦ (intervalIntegral.integral_const_mul _ _).symm
  rw [hcongr, ← hswap]
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le ha]
  refine ae_of_all _ fun s hs ↦ ?_
  simpa [Φ, sbmHeatSemigroup_apply, TauCeti.heatCauchyPotential_def, smul_eq_mul] using
    sbmHeatSemigroup_semigroup hτ (sub_nonneg.mpr hs.2) (hg.comp (measurable_prodMk_left (x := s)))
      ⟨M, hM s ⟨hs.1.le, hs.2⟩⟩ x

end BrownianSemigroup

end ProbabilityTheory
