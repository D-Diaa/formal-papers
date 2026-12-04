module

public import PaperLib.Analysis.Microlocal.ConormalSymbol
public import Mathlib.Analysis.Calculus.BumpFunction.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Curved Two-Dimensional Hyperbolic-Saddle and Coupled Convolution Stationary Phase

Two-dimensional stationary-phase expansions for curved semi-linear hyperbolic phases
$\Phi(s, \mu) = \mu s - \psi(s)$ and coupled frequency-rescaled convolutions, all with full smooth
Hörmander remainders `IsSmoothSymbol1D`.

## Main declarations

* `Microlocal.schwartzOfCompactSupport`, `Microlocal.contDiff_mul_of_tsupport_subset`,
  `Microlocal.phaseQuotient`, `Microlocal.phaseQuadRem`, `Microlocal.contDiffOn_integral_mul_scale`,
  `Microlocal.contDiffOn_phaseQuotient`, `Microlocal.contDiffOn_phaseQuadRem`
* `Microlocal.curvedSaddleIntegral`, `Microlocal.curvedSaddleIntegral_eq_fourier_scale`,
  `Microlocal.hasPolyhomogeneousExpansion_curvedSaddleIntegral`,
  `Microlocal.isPolyhomogeneous1D_curvedSaddleIntegral`,
  `Microlocal.principalSymbol_curvedSaddleIntegral`
* `Microlocal.schwartzDivOfNotMemTsupport`, `Microlocal.tendsto_curvedSaddleIntegral_div_add_I`
* `Microlocal.coupledSaddleIntegral`, `Microlocal.coupledSaddleIntegral_eq_shifted_conv`,
  `Microlocal.isSmoothSymbol1D_coupledSaddleIntegral`,
  `Microlocal.hasPolyhomogeneousExpansion_coupledSaddleIntegral`,
  `Microlocal.isPolyhomogeneous1D_coupledSaddleIntegral`,
  `Microlocal.principalSymbol_coupledSaddleIntegral`
* `Microlocal.curvedSaddleIntegral_quadratic_principal`,
  `Microlocal.coupledSaddleIntegral_gaussian_principal`
-/

@[expose] public section

namespace Microlocal

open Complex Filter Function MeasureTheory Set Topology
open scoped ContDiff FourierTransform Nat Real SchwartzMap

section SchwartzAndQuotientHelpers

/-- Smooth compactly supported functions on $\mathbb{R}$ canonically define Schwartz maps. -/
noncomputable def schwartzOfCompactSupport {f : ℝ → ℂ} (hcs : HasCompactSupport f)
    (hs : ContDiff ℝ ∞ f) : 𝓢(ℝ, ℂ) := hcs.toSchwartzMap hs

@[simp] lemma schwartzOfCompactSupport_apply {f : ℝ → ℂ} (hcs : HasCompactSupport f)
    (hs : ContDiff ℝ ∞ f) (x : ℝ) : schwartzOfCompactSupport hcs hs x = f x := rfl

/-- If $f \in C^\infty(\mathbb{R}, \mathbb{C})$ has $\mathrm{tsupport}(f) \subseteq U$ for open
$U$, then any $a \in C^\infty(U, \mathbb{C})$ yields a smooth product $s \mapsto f(s) a(s)$. -/
lemma contDiff_mul_of_tsupport_subset {U : Set ℝ} (hU : IsOpen U) {f a : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (ha : ContDiffOn ℝ ∞ a U) (hsub : tsupport f ⊆ U) :
    ContDiff ℝ ∞ (fun s ↦ f s * a s) := contDiff_iff_contDiffAt.mpr fun s ↦ by
  by_cases hs : s ∈ tsupport f
  · exact hf.contDiffAt.mul ((ha s (hsub hs)).contDiffAt (hU.mem_nhds (hsub hs)))
  · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (eventually_of_mem
      ((isOpen_compl_iff.mpr (isClosed_tsupport f)).mem_nhds hs) fun t ht ↦ by
        simp [image_eq_zero_of_notMem_tsupport ht])

private lemma contDiffAt_iteratedDeriv_infty {f : ℝ → ℂ} {x : ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (n : ℕ) : ContDiffAt ℝ ∞ (iteratedDeriv n f) x := by
  induction n with
  | zero => simpa using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact contDiffAt_infty.mpr fun m ↦
      ((contDiffAt_infty.mp ih (m + 1)).fderiv_right (by simp)).clm_apply contDiffAt_const

private lemma contDiffOn_iteratedDeriv_infty {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) : ContDiffOn ℝ ∞ (iteratedDeriv n f) U := fun s hs ↦
  (contDiffAt_iteratedDeriv_infty ((hf s hs).contDiffAt (hU.mem_nhds hs)) n).contDiffWithinAt

/-- Hadamard quotient $q(s) = \int_0^1 \psi'(t s)\,dt$. -/
noncomputable def phaseQuotient (ψ : ℝ → ℝ) (s : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, deriv ψ (t * s)

/-- Quadratic Taylor remainder $r_\psi(s) = \int_0^1 (1 - t)\,\psi''(t s)\,dt$. -/
noncomputable def phaseQuadRem (ψ : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (1 - t) * deriv (deriv ψ) (t * s)

lemma phaseQuotient_def (ψ : ℝ → ℝ) (s : ℝ) :
    phaseQuotient ψ s = ∫ t in (0 : ℝ)..1, deriv ψ (t * s) := rfl

lemma phaseQuadRem_def (ψ : ℝ → ℝ) (s : ℝ) :
    phaseQuadRem ψ s = ∫ t in (0 : ℝ)..1, (1 - t) * deriv (deriv ψ) (t * s) := rfl

@[simp] lemma phaseQuotient_zero (ψ : ℝ → ℝ) : phaseQuotient ψ 0 = deriv ψ 0 := by
  simp [phaseQuotient_def]

@[simp] lemma phaseQuadRem_zero (ψ : ℝ → ℝ) :
    phaseQuadRem ψ 0 = (2 : ℝ)⁻¹ * deriv (deriv ψ) 0 := by
  simp only [phaseQuadRem_def, mul_zero, intervalIntegral.integral_mul_const]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ t - t ^ 2 / 2) (f' := fun t : ℝ ↦ 1 - t) (a := 0) (b := 1)
    (fun t _ ↦ (hasDerivAt_id t).sub (by simpa [mul_comm] using (hasDerivAt_pow 2 t).div_const 2))
    ((continuous_const.sub continuous_id).intervalIntegrable 0 1)
  norm_num at h; rw [show (∫ t in (0 : ℝ)..1, (1 - t)) = (2 : ℝ)⁻¹ by simpa [one_div] using h]

private lemma starConvex_mul_mem {U : Set ℝ} (hstar : StarConvex ℝ 0 U) {s t : ℝ} (hs : s ∈ U)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : t * s ∈ U := by
  simpa using hstar hs (a := 1 - t) (b := t) (by linarith) ht0 (by ring)

private lemma contDiffOn_iteratedDeriv_real {U : Set ℝ} (hU : IsOpen U) {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ U) (j : ℕ) : ContDiffOn ℝ ∞ (iteratedDeriv j ψ) U := by
  induction j with
  | zero => simpa using hψ
  | succ k ih =>
    intro s hs; rw [iteratedDeriv_succ]
    have hcd := (ih s hs).contDiffAt (hU.mem_nhds hs)
    exact (contDiffAt_infty.mpr fun n ↦
      ((contDiffAt_infty.mp hcd (n + 1)).fderiv_right (by simp)).clm_apply
        contDiffAt_const).contDiffWithinAt

lemma mul_phaseQuotient_eq {U : Set ℝ} (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ U) (hψ0 : ψ 0 = 0) {s : ℝ} (hs : s ∈ U) :
    s * phaseQuotient ψ s = ψ s := by
  rw [phaseQuotient_def, ← intervalIntegral.integral_const_mul]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun τ ↦ ψ (τ * s)) (s * deriv ψ (t * s)) t :=
    fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      have hts := starConvex_mul_mem hstar hs ht.1 ht.2
      exact ((((hψ (t * s) hts).contDiffAt (hU.mem_nhds hts)).differentiableAt
        (by simp)).hasDerivAt.comp t
        (by simpa using (hasDerivAt_id t).mul_const s)).congr_deriv (mul_comm _ _)
  have hd1 : ContinuousOn (deriv ψ) U := by
    simpa [iteratedDeriv_one] using (contDiffOn_iteratedDeriv_real hU hψ 1).continuousOn
  have hcont : ContinuousOn (fun t : ℝ ↦ s * deriv ψ (t * s)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.mul (hd1.comp (continuous_id.mul continuous_const).continuousOn
      fun t ht ↦ starConvex_mul_mem hstar hs ht.1 ht.2)
  simpa [hψ0] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable

lemma phaseQuotient_eq_add_mul_phaseQuadRem {U : Set ℝ} (hU : IsOpen U)
    (hstar : StarConvex ℝ 0 U) {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ ∞ ψ U) {s : ℝ} (hs : s ∈ U) :
    phaseQuotient ψ s = deriv ψ 0 + s * phaseQuadRem ψ s := by
  have hd1 : ContDiffOn ℝ ∞ (deriv ψ) U := by
    simpa [iteratedDeriv_one] using contDiffOn_iteratedDeriv_real hU hψ 1
  have hd2 : ContDiffOn ℝ ∞ (deriv (deriv ψ)) U := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using contDiffOn_iteratedDeriv_real hU hψ 2
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ ↦ (τ - 1) * deriv ψ (τ * s))
        (deriv ψ (t * s) + (t - 1) * (s * deriv (deriv ψ) (t * s))) t := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    have hts := starConvex_mul_mem hstar hs ht.1 ht.2
    have h1 : HasDerivAt (fun τ : ℝ ↦ τ - 1) 1 t := by
      simpa using (hasDerivAt_id t).sub_const (1 : ℝ)
    have h2 : HasDerivAt (fun τ : ℝ ↦ deriv ψ (τ * s)) (s * deriv (deriv ψ) (t * s)) t :=
      ((((hd1 (t * s) hts).contDiffAt (hU.mem_nhds hts)).differentiableAt (by simp)).hasDerivAt.comp
        t (by simpa using (hasDerivAt_id t).mul_const s)).congr_deriv (mul_comm _ _)
    exact (h1.fun_mul h2).congr_deriv (by ring)
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ deriv ψ (t * s)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le zero_le_one]
    exact hd1.continuousOn.comp (continuous_id.mul continuous_const).continuousOn
      fun t ht ↦ starConvex_mul_mem hstar hs ht.1 ht.2
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ (t - 1) * (s * deriv (deriv ψ) (t * s)))
      volume 0 1 := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le zero_le_one]
    exact (continuous_id.sub continuous_const).continuousOn.mul
      (continuousOn_const.mul (hd2.continuousOn.comp
        (continuous_id.mul continuous_const).continuousOn
        fun t ht ↦ starConvex_mul_mem hstar hs ht.1 ht.2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  have hneg : ∫ t in (0 : ℝ)..1, (t - 1) * (s * deriv (deriv ψ) (t * s)) =
      -(s * phaseQuadRem ψ s) := by
    rw [phaseQuadRem_def, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  simp only [sub_self, zero_mul, zero_sub, neg_mul, one_mul, sub_neg_eq_add] at hftc
  linarith [hftc, hneg, phaseQuotient_def ψ s]

/-- Smoothness of parametric interval integrals $\int_0^1 w(t)\,f(t s)\,dt$ on a star-convex open
set $U \ni 0$. -/
lemma contDiffOn_integral_mul_scale {U : Set ℝ} (hU : IsOpen U) (hstar : StarConvex ℝ 0 U)
    {w f : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1)) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun s : ℝ ↦ ∫ t in (0 : ℝ)..1, w t * f (t * s)) U := by
  let F : ℕ → ℝ → ℝ → ℂ := fun k s t ↦
    if t ∈ Ioc (0 : ℝ) 1 then ((w t * t ^ k * iteratedDeriv k f (t * s) : ℝ) : ℂ) else 0
  have hdom := hasDerivAt_and_contDiffOn_integral_of_dominated
    (μ := volume.restrict (Ioc (0 : ℝ) 1)) hU F
    (fun k s hs ↦ by
      have hcont : ContinuousOn (fun t : ℝ ↦ ((w t * t ^ k * iteratedDeriv k f (t * s) : ℝ) : ℂ))
          (Icc (0 : ℝ) 1) :=
        Complex.ofRealCLM.continuous.comp_continuousOn <|
          (hw.mul (continuous_id.pow k).continuousOn).mul
            ((contDiffOn_iteratedDeriv_real hU hf k).continuousOn.comp
              (continuous_id.mul continuous_const).continuousOn
              fun t ht ↦ starConvex_mul_mem hstar hs ht.1 ht.2)
      refine ((hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; simp only [F, ht, ↓reduceIte])
    (fun k s₀ hs₀ ↦ by
      obtain ⟨_, V, _, hVopen, hIccU, hs₀V, htube⟩ :=
        generalized_tube_lemma isCompact_Icc isCompact_singleton (hU.preimage continuous_mul)
          (by rintro ⟨t, s⟩ ⟨ht, rfl⟩; exact starConvex_mul_mem hstar hs₀ ht.1 ht.2)
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hVopen s₀ (hs₀V rfl)
      have hIccV : Icc (s₀ - δ / 2) (s₀ + δ / 2) ⊆ V := fun s hs ↦ hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
      let Pset : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (s₀ - δ / 2) (s₀ + δ / 2)
      have hfk_cont : ContinuousOn
          (fun p : ℝ × ℝ ↦ w p.1 * p.1 ^ k * iteratedDeriv k f (p.1 * p.2)) Pset :=
        ((hw.comp continuousOn_fst (fun _ hp ↦ (mem_prod.mp hp).1)).mul
          (continuous_fst.pow k).continuousOn).mul
          ((contDiffOn_iteratedDeriv_real hU hf k).continuousOn.comp continuous_mul.continuousOn
            fun _ hp ↦ htube ⟨hIccU (mem_prod.mp hp).1, hIccV (mem_prod.mp hp).2⟩)
      obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hfk_cont
      refine ⟨Icc (s₀ - δ / 2) (s₀ + δ / 2), Icc_mem_nhds (by linarith) (by linarith),
        fun _ ↦ max M 0, integrableOn_const (hs := measure_Ioc_lt_top.ne), fun s hs t ↦ ?_⟩
      by_cases ht : t ∈ Ioc (0 : ℝ) 1
      · simp only [F, ht, ↓reduceIte, Complex.norm_real]
        exact (hM (t, s) ⟨Ioc_subset_Icc_self ht, hs⟩).trans (le_max_left _ _)
      · simp only [F, ht, ↓reduceIte, norm_zero, le_max_right])
    (fun k t s hs ↦ by
      by_cases ht : t ∈ Ioc (0 : ℝ) 1
      · simp only [F, ht, ↓reduceIte]
        have hts := starConvex_mul_mem hstar hs ht.1.le ht.2
        have h1 : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f (t * s)) (t * s) := by
          rw [iteratedDeriv_succ]
          exact (((contDiffOn_iteratedDeriv_real hU hf k (t * s) hts).contDiffAt
            (hU.mem_nhds hts)).differentiableAt (by simp)).hasDerivAt
        exact (((h1.comp s (by simpa using (hasDerivAt_id s).const_mul t)).const_mul
          (w t * t ^ k)).ofReal_comp).congr_deriv (by push_cast; rw [pow_succ]; ring)
      · simp only [F, ht, ↓reduceIte]; exact hasDerivAt_const s (0 : ℂ))
  intro s hs
  refine ((Complex.reCLM.contDiff.contDiffAt.comp s (hdom.2.2 0 s hs)).congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ ?_)).contDiffWithinAt
  dsimp only [Function.comp_def]; rw [intervalIntegral.integral_of_le zero_le_one]
  have hcongr : (∫ t in Ioc (0 : ℝ) 1, F 0 τ t) =
      ∫ t in Ioc (0 : ℝ) 1, Complex.ofRealCLM (w t * f (t * τ)) :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      simp only [F, ht, ↓reduceIte, pow_zero, mul_one, iteratedDeriv_zero, Complex.ofRealCLM_apply]
  have heq : (∫ t in Ioc (0 : ℝ) 1, F 0 τ t) =
      Complex.ofRealCLM (∫ t in Ioc (0 : ℝ) 1, w t * f (t * τ)) := by
    rw [hcongr]
    by_cases hint : Integrable (fun t : ℝ ↦ w t * f (t * τ)) (volume.restrict (Ioc (0 : ℝ) 1))
    · exact Complex.ofRealCLM.integral_comp_comm hint
    · have hnot : ¬ Integrable (fun t : ℝ ↦ Complex.ofRealCLM (w t * f (t * τ)))
          (volume.restrict (Ioc (0 : ℝ) 1)) := fun h ↦
        hint (by simpa using Complex.reCLM.integrable_comp h)
      rw [integral_undef hint, integral_undef hnot, map_zero]
  rw [heq]; rfl

lemma contDiffOn_phaseQuotient {U : Set ℝ} (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ U) : ContDiffOn ℝ ∞ (phaseQuotient ψ) U :=
  (contDiffOn_integral_mul_scale hU hstar (w := fun _ ↦ 1) continuousOn_const
    (by simpa [iteratedDeriv_one] using contDiffOn_iteratedDeriv_real hU hψ 1)).congr
    fun s _ ↦ by simp [phaseQuotient_def]

lemma contDiffOn_phaseQuadRem {U : Set ℝ} (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ U) : ContDiffOn ℝ ∞ (phaseQuadRem ψ) U :=
  contDiffOn_integral_mul_scale hU hstar (w := fun t ↦ 1 - t)
    (continuous_const.sub continuous_id).continuousOn
    (by simpa [iteratedDeriv_succ, iteratedDeriv_one] using contDiffOn_iteratedDeriv_real hU hψ 2)

end SchwartzAndQuotientHelpers

section CurvedSaddleStationaryPhase

/-- General 2D curved semi-linear hyperbolic-saddle integral
$\iint e^{i \omega (\mu s - \psi(s))} g(\mu) h(s)\,d\mu\,ds$. -/
noncomputable def curvedSaddleIntegral (ψ : ℝ → ℝ) (g h : ℝ → ℂ) (w : ℝ) : ℂ :=
  ∫ s : ℝ, ∫ μ : ℝ, Complex.exp (Complex.I * ((w * (μ * s - ψ s) : ℝ) : ℂ)) * g μ * h s

lemma curvedSaddleIntegral_def (ψ : ℝ → ℝ) (g h : ℝ → ℂ) (w : ℝ) :
    curvedSaddleIntegral ψ g h w =
      ∫ s : ℝ, ∫ μ : ℝ, Complex.exp (Complex.I * ((w * (μ * s - ψ s) : ℝ) : ℂ)) * g μ * h s := rfl

/-- Exact Fourier-scale reduction of `curvedSaddleIntegral` via $\mu = \nu + q(s)$ and
$\zeta = \omega s / (2\pi)$. -/
theorem curvedSaddleIntegral_eq_fourier_scale {U : Set ℝ} (hU : IsOpen U)
    (hstar : StarConvex ℝ 0 U) {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ ∞ ψ U) (hψ0 : ψ 0 = 0)
    (g : ℝ → ℂ) {h : ℝ → ℂ} (hsub : tsupport h ⊆ U) {w : ℝ} (hw : w ≠ 0) :
    curvedSaddleIntegral ψ g h w =
      (((2 * Real.pi / |w|) : ℝ) : ℂ) *
        ∫ ζ : ℝ, Complex.exp (-Complex.I *
            (((2 * Real.pi * ζ) ^ 2 * w⁻¹ * phaseQuadRem ψ (2 * Real.pi * ζ / w) : ℝ) : ℂ)) *
          h (2 * Real.pi * ζ / w) *
          (Complex.exp (-Complex.I * ((2 * Real.pi * ζ * deriv ψ 0 : ℝ) : ℂ)) * 𝓕⁻ g ζ) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hinner : ∀ s : ℝ, ∫ μ : ℝ,
        Complex.exp (Complex.I * ((w * (μ * s - ψ s) : ℝ) : ℂ)) * g μ * h s =
      Complex.exp (-Complex.I * ((w * s * phaseQuotient ψ s : ℝ) : ℂ)) * h s *
        𝓕⁻ g (w * s / (2 * Real.pi)) := fun s ↦ by
    by_cases hs : s ∈ tsupport h
    · have hψs := mul_phaseQuotient_eq hU hstar hψ hψ0 (hsub hs)
      rw [Real.fourierInv_eq', ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun μ ↦ ?_)
      simp only [RCLike.inner_apply', conj_trivial, smul_eq_mul,
        show 2 * Real.pi * (μ * (w * s / (2 * Real.pi))) = w * μ * s by field_simp [h2pi.ne']]
      rw [show Complex.exp (-Complex.I * ((w * s * phaseQuotient ψ s : ℝ) : ℂ)) * h s *
          (Complex.exp (((w * μ * s : ℝ) : ℂ) * Complex.I) * g μ) =
          (Complex.exp (-Complex.I * ((w * s * phaseQuotient ψ s : ℝ) : ℂ)) *
            Complex.exp (((w * μ * s : ℝ) : ℂ) * Complex.I)) * g μ * h s by ring,
        ← Complex.exp_add]
      congr 3; rw [← hψs]; push_cast; ring
    · simp [image_eq_zero_of_notMem_tsupport hs]
  rw [curvedSaddleIntegral_def]; simp_rw [hinner]
  let c : ℝ := w / (2 * Real.pi)
  have hrew : (fun s : ℝ ↦
        Complex.exp (-Complex.I * ((w * s * phaseQuotient ψ s : ℝ) : ℂ)) * h s *
          𝓕⁻ g (w * s / (2 * Real.pi))) =
      fun s : ℝ ↦ Complex.exp (-Complex.I *
          (((2 * Real.pi * (c * s)) ^ 2 * w⁻¹ * phaseQuadRem ψ (2 * Real.pi * (c * s) / w) :
            ℝ) : ℂ)) * h (2 * Real.pi * (c * s) / w) *
        (Complex.exp (-Complex.I * ((2 * Real.pi * (c * s) * deriv ψ 0 : ℝ) : ℂ)) *
          𝓕⁻ g (c * s)) := by
    ext s
    rw [show 2 * Real.pi * (c * s) / w = s by dsimp [c]; field_simp [hw, h2pi.ne'],
      show 2 * Real.pi * (c * s) = w * s by dsimp [c]; field_simp [h2pi.ne'],
      show c * s = w * s / (2 * Real.pi) by dsimp [c]; ring]
    by_cases hs : s ∈ tsupport h
    · rw [phaseQuotient_eq_add_mul_phaseQuadRem hU hstar hψ (hsub hs),
        show Complex.exp (-Complex.I * ((((w * s) ^ 2 * w⁻¹ * phaseQuadRem ψ s : ℝ) : ℂ))) * h s *
          (Complex.exp (-Complex.I * ((w * s * deriv ψ 0 : ℝ) : ℂ)) *
            𝓕⁻ g (w * s / (2 * Real.pi))) =
          (Complex.exp (-Complex.I * (((w * s) ^ 2 * w⁻¹ * phaseQuadRem ψ s : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((w * s * deriv ψ 0 : ℝ) : ℂ))) * h s *
            𝓕⁻ g (w * s / (2 * Real.pi)) by ring, ← Complex.exp_add]
      congr 3; push_cast; have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
      field_simp [hwC]; ring
    · simp [image_eq_zero_of_notMem_tsupport hs]
  rw [hrew, Measure.integral_comp_mul_left (fun ζ ↦ Complex.exp (-Complex.I *
        (((2 * Real.pi * ζ) ^ 2 * w⁻¹ * phaseQuadRem ψ (2 * Real.pi * ζ / w) : ℝ) : ℂ)) *
      h (2 * Real.pi * ζ / w) *
      (Complex.exp (-Complex.I * ((2 * Real.pi * ζ * deriv ψ 0 : ℝ) : ℂ)) * 𝓕⁻ g ζ)) c,
    show |c⁻¹| = 2 * Real.pi / |w| by dsimp [c]; rw [inv_div, abs_div, abs_of_pos h2pi],
    Complex.real_smul]

private lemma curvedPhase_deriv_poly_bound {U : Set ℝ} (hU : IsOpen U) {ρ : ℝ → ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ U) {h : ℝ → ℂ} (hh : ContDiff ℝ ∞ h) (hcs : HasCompactSupport h)
    (hsub : tsupport h ⊆ U) :
    let K : ℝ → ℝ → ℂ := fun x r ↦
      Complex.exp (-Complex.I * ((x ^ 2 * r * ρ (x * r) : ℝ) : ℂ)) * h (x * r)
    (∀ x, ContDiff ℝ ∞ (K x)) ∧ (∀ k r, Continuous (fun x : ℝ ↦ iteratedDeriv k (K x) r)) ∧
    ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x r : ℝ,
      ‖iteratedDeriv k (K x) r‖ ≤ C * (1 + |x|) ^ (2 * k) := by
  intro K
  have hsmooth_all : ∀ ψ₀ : ℝ → ℂ, ContDiff ℝ ∞ ψ₀ → tsupport ψ₀ ⊆ tsupport h →
      ∀ x : ℝ, ContDiff ℝ ∞ (fun r ↦
        Complex.exp (-Complex.I * ((x ^ 2 * r * ρ (x * r) : ℝ) : ℂ)) * ψ₀ (x * r)) :=
    fun ψ₀ hψ₀ hψ₀sub x ↦ contDiff_iff_contDiffAt.mpr fun r ↦ by
      by_cases hxr : x * r ∈ tsupport ψ₀
      · have hUmem := hsub (hψ₀sub hxr)
        exact ((contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp r
          ((contDiffAt_const.mul contDiffAt_id).mul
            (((hρ (x * r) hUmem).contDiffAt (hU.mem_nhds hUmem)).comp r
              (contDiffAt_const.mul contDiffAt_id))))).cexp).mul
          (hψ₀.contDiffAt.comp r (contDiffAt_const.mul contDiffAt_id))
      · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (eventually_of_mem
          (((isOpen_compl_iff.mpr (isClosed_tsupport ψ₀)).preimage
            (continuous_const.mul continuous_id)).mem_nhds hxr) fun t ht ↦ by
              have hnt : x * t ∉ tsupport ψ₀ := ht
              simp [image_eq_zero_of_notMem_tsupport hnt])
  have hcont_x_base : ∀ ψ₀ : ℝ → ℂ, ContDiff ℝ ∞ ψ₀ → tsupport ψ₀ ⊆ tsupport h →
      ∀ r : ℝ, Continuous (fun x : ℝ ↦
        Complex.exp (-Complex.I * ((x ^ 2 * r * ρ (x * r) : ℝ) : ℂ)) * ψ₀ (x * r)) :=
    fun ψ₀ hψ₀ hψ₀sub r ↦ continuous_iff_continuousAt.mpr fun x ↦ by
      by_cases hxr : x * r ∈ tsupport ψ₀
      · have hUmem := hsub (hψ₀sub hxr)
        have hρat : ContinuousAt (fun t : ℝ ↦ ρ (t * r)) x :=
          ContinuousAt.comp (g := ρ) (f := fun t : ℝ ↦ t * r)
            (hρ.continuousOn.continuousAt (hU.mem_nhds hUmem))
            (continuous_id.mul continuous_const).continuousAt
        exact ((continuousAt_const.mul (Complex.ofRealCLM.continuous.continuousAt.comp
          ((((continuous_id.pow 2).mul continuous_const).continuousAt).mul hρat))).cexp).mul
          (hψ₀.continuous.continuousAt.comp (continuous_id.mul continuous_const).continuousAt)
      · have hzero : (fun t : ℝ ↦ Complex.exp (-Complex.I *
            ((t ^ 2 * r * ρ (t * r) : ℝ) : ℂ)) * ψ₀ (t * r)) =ᶠ[𝓝 x] 0 :=
          eventually_of_mem (((isOpen_compl_iff.mpr (isClosed_tsupport ψ₀)).preimage
            (continuous_id.mul continuous_const)).mem_nhds hxr) fun t ht ↦ by
              have hnt : t * r ∉ tsupport ψ₀ := ht
              simp [image_eq_zero_of_notMem_tsupport hnt]
        exact (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℂ)) x).congr hzero.symm
  have hstep : ∀ k : ℕ, ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → tsupport f ⊆ tsupport h →
      (∀ r : ℝ, Continuous (fun x : ℝ ↦ iteratedDeriv k (fun r ↦
        Complex.exp (-Complex.I * ((x ^ 2 * r * ρ (x * r) : ℝ) : ℂ)) * f (x * r)) r)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x r : ℝ, ‖iteratedDeriv k (fun r ↦
          Complex.exp (-Complex.I * ((x ^ 2 * r * ρ (x * r) : ℝ) : ℂ)) * f (x * r)) r‖ ≤
        C * (1 + |x|) ^ (2 * k) := by
    intro k; induction k with
    | zero =>
      intro f hf hfsub
      refine ⟨fun r ↦ by simpa [iteratedDeriv_zero] using hcont_x_base f hf hfsub r, ?_⟩
      obtain ⟨M, hM⟩ := (hcs.of_isClosed_subset (isClosed_tsupport f) hfsub)
        |>.exists_bound_of_continuousOn hf.continuous.continuousOn
      refine ⟨max M 0, le_max_right _ _, fun x r ↦ ?_⟩
      simp only [iteratedDeriv_zero, mul_zero, pow_zero, mul_one, norm_mul,
        show -Complex.I * ((x ^ 2 * r * ρ (x * r) : ℝ) : ℂ) =
          ((-(x ^ 2 * r * ρ (x * r)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      by_cases hxr : x * r ∈ tsupport f
      · exact (hM (x * r) hxr).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hxr, norm_zero]; exact le_max_right _ _
    | succ k ih =>
      intro f hf hfsub
      let f₁ : ℝ → ℂ := fun s ↦ -Complex.I * (((ρ s + s * deriv ρ s : ℝ) : ℂ) * f s)
      let f₂ : ℝ → ℂ := deriv f
      have hf₁_cd : ContDiff ℝ ∞ f₁ := by
        have hρ' : ContDiffOn ℝ ∞ (fun s ↦ ((ρ s + s * deriv ρ s : ℝ) : ℂ)) U :=
          Complex.ofRealCLM.contDiff.comp_contDiffOn (hρ.add (contDiffOn_id.mul
            (by simpa [iteratedDeriv_one] using contDiffOn_iteratedDeriv_real hU hρ 1)))
        exact contDiff_const.mul ((show (fun s ↦ ((ρ s + s * deriv ρ s : ℝ) : ℂ) * f s) =
          fun s ↦ f s * ((ρ s + s * deriv ρ s : ℝ) : ℂ) from funext fun s ↦ mul_comm _ _) ▸
          contDiff_mul_of_tsupport_subset hU hf hρ' (hfsub.trans hsub))
      have hf₁_sub : tsupport f₁ ⊆ tsupport h :=
        (closure_mono (show Function.support f₁ ⊆ Function.support f from
          fun s hs h0 ↦ hs (by simp [f₁, h0]))).trans hfsub
      have hf₂_cd : ContDiff ℝ ∞ f₂ := (hf.of_le (by simp)).deriv'
      have hf₂_sub : tsupport f₂ ⊆ tsupport h := (tsupport_deriv_subset (f := f)).trans hfsub
      obtain ⟨hcont₁, C₁, hC₁, hb₁⟩ := ih f₁ hf₁_cd hf₁_sub
      obtain ⟨hcont₂, C₂, hC₂, hb₂⟩ := ih f₂ hf₂_cd hf₂_sub
      have hiter_eq : ∀ x r : ℝ,
          iteratedDeriv (k + 1) (fun t : ℝ ↦
            Complex.exp (-Complex.I * ((x ^ 2 * t * ρ (x * t) : ℝ) : ℂ)) * f (x * t)) r =
          ((x ^ 2 : ℝ) : ℂ) * iteratedDeriv k (fun t : ℝ ↦
            Complex.exp (-Complex.I * ((x ^ 2 * t * ρ (x * t) : ℝ) : ℂ)) * f₁ (x * t)) r +
          ((x : ℝ) : ℂ) * iteratedDeriv k (fun t : ℝ ↦
            Complex.exp (-Complex.I * ((x ^ 2 * t * ρ (x * t) : ℝ) : ℂ)) * f₂ (x * t)) r := by
        intro x r
        have hderiv_eq : deriv (fun t : ℝ ↦
              Complex.exp (-Complex.I * ((x ^ 2 * t * ρ (x * t) : ℝ) : ℂ)) * f (x * t)) =
            fun t : ℝ ↦ ((x ^ 2 : ℝ) : ℂ) *
              (Complex.exp (-Complex.I * ((x ^ 2 * t * ρ (x * t) : ℝ) : ℂ)) * f₁ (x * t)) +
              ((x : ℝ) : ℂ) *
              (Complex.exp (-Complex.I * ((x ^ 2 * t * ρ (x * t) : ℝ) : ℂ)) * f₂ (x * t)) := by
          ext t
          by_cases hxt : x * t ∈ tsupport f
          · have hUmem := hsub (hfsub hxt)
            have hm : HasDerivAt (fun τ : ℝ ↦ x * τ) x t := by
              simpa using (hasDerivAt_id t).const_mul x
            have hρc : HasDerivAt (fun τ : ℝ ↦ ρ (x * τ)) (deriv ρ (x * t) * x) t :=
              ((((hρ (x * t) hUmem).contDiffAt (hU.mem_nhds hUmem)).differentiableAt
                (by simp)).hasDerivAt.comp t hm)
            have harg : HasDerivAt (fun τ : ℝ ↦ x ^ 2 * τ * ρ (x * τ))
                (x ^ 2 * (ρ (x * t) + x * t * deriv ρ (x * t))) t :=
              ((by simpa using (hasDerivAt_id t).const_mul (x ^ 2) :
                  HasDerivAt (fun τ : ℝ ↦ x ^ 2 * τ) (x ^ 2) t).fun_mul hρc).congr_deriv (by ring)
            have hexp := (harg.ofReal_comp.const_mul (-Complex.I)).cexp
            have hfcomp : HasDerivAt (fun τ : ℝ ↦ f (x * τ)) ((x : ℂ) * deriv f (x * t)) t :=
              (((hf.differentiable (by simp) (x * t)).hasDerivAt).scomp t hm).congr_deriv
                Complex.real_smul
            rw [(hexp.fun_mul hfcomp).deriv]; dsimp only [f₁, f₂]; push_cast; ring
          · have hzero : (fun τ : ℝ ↦ Complex.exp (-Complex.I *
                ((x ^ 2 * τ * ρ (x * τ) : ℝ) : ℂ)) * f (x * τ)) =ᶠ[𝓝 t] 0 :=
              eventually_of_mem (((isOpen_compl_iff.mpr (isClosed_tsupport f)).preimage
                (continuous_const.mul continuous_id)).mem_nhds hxt) fun τ hτ ↦ by
                  have hnτ : x * τ ∉ tsupport f := hτ
                  simp [image_eq_zero_of_notMem_tsupport hnτ]
            have hf'0 : deriv f (x * t) = 0 := by
              have hz : f =ᶠ[𝓝 (x * t)] 0 := eventually_of_mem
                ((isOpen_compl_iff.mpr (isClosed_tsupport f)).mem_nhds hxt)
                fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
              rw [hz.deriv_eq]; simp
            rw [hzero.deriv_eq]; simp [f₁, f₂, image_eq_zero_of_notMem_tsupport hxt, hf'0]
        rw [iteratedDeriv_succ', hderiv_eq,
          iteratedDeriv_fun_add
            ((contDiff_const.mul (hsmooth_all f₁ hf₁_cd hf₁_sub x)).contDiffAt.of_le
              (mod_cast le_top))
            ((contDiff_const.mul (hsmooth_all f₂ hf₂_cd hf₂_sub x)).contDiffAt.of_le
              (mod_cast le_top)),
          iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
      refine ⟨fun r ↦ ?_, C₁ + C₂, add_nonneg hC₁ hC₂, fun x r ↦ ?_⟩
      · rw [show (fun x : ℝ ↦ iteratedDeriv (k + 1) (fun t : ℝ ↦
              Complex.exp (-Complex.I * ((x ^ 2 * t * ρ (x * t) : ℝ) : ℂ)) * f (x * t)) r) = _ from
            funext fun x ↦ hiter_eq x r]
        exact ((Complex.ofRealCLM.continuous.comp (continuous_id.pow 2)).mul (hcont₁ r)).add
          (Complex.ofRealCLM.continuous.mul (hcont₂ r))
      · rw [hiter_eq x r]
        have hx2_le : |x| ^ 2 ≤ (1 + |x|) ^ 2 := by nlinarith [abs_nonneg x]
        have hx1_le : |x| ≤ (1 + |x|) ^ 2 := by nlinarith [abs_nonneg x]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_pow]
        have hpow : (1 + |x|) ^ 2 * (1 + |x|) ^ (2 * k) = (1 + |x|) ^ (2 * (k + 1)) := by
          rw [← pow_add]; congr 1; omega
        calc |x| ^ 2 * ‖iteratedDeriv k _ r‖ + |x| * ‖iteratedDeriv k _ r‖
            ≤ (1 + |x|) ^ 2 * (C₁ * (1 + |x|) ^ (2 * k)) +
              (1 + |x|) ^ 2 * (C₂ * (1 + |x|) ^ (2 * k)) := add_le_add
                (mul_le_mul hx2_le (hb₁ x r) (norm_nonneg _) (by positivity))
                (mul_le_mul hx1_le (hb₂ x r) (norm_nonneg _) (by positivity))
          _ = (C₁ + C₂) * (1 + |x|) ^ (2 * (k + 1)) := by rw [← hpow]; ring
  exact ⟨hsmooth_all h hh Subset.rfl, fun k r ↦ (hstep k h hh Subset.rfl).1 r,
    fun k ↦ (hstep k h hh Subset.rfl).2⟩

private lemma integrable_one_add_abs_pow_mul_fourierInv (g : 𝓢(ℝ, ℂ)) (n : ℕ) :
    Integrable (fun ζ : ℝ ↦ (1 + |2 * Real.pi * ζ|) ^ n * ‖𝓕⁻ (g : ℝ → ℂ) ζ‖) := by
  have hpow : ∀ j : ℕ, Integrable (fun ζ : ℝ ↦ |2 * Real.pi * ζ| ^ j * ‖𝓕⁻ (g : ℝ → ℂ) ζ‖) :=
    fun j ↦ by
      simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] using
        (integrable_pow_mul_fourierInv_schwartz g j).norm
  have hexpand : (fun ζ : ℝ ↦ (1 + |2 * Real.pi * ζ|) ^ n * ‖𝓕⁻ (g : ℝ → ℂ) ζ‖) =
      fun ζ : ℝ ↦ ∑ j ∈ Finset.range (n + 1),
        ((n.choose j : ℝ) * (|2 * Real.pi * ζ| ^ j * ‖𝓕⁻ (g : ℝ → ℂ) ζ‖)) := by
    ext ζ; rw [add_comm, add_pow, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [one_pow, mul_one]; ring
  rw [hexpand]; clear hexpand
  refine Finset.induction_on (Finset.range (n + 1)) (by simp) fun j s hj ih ↦
    (((hpow j).const_mul (n.choose j : ℝ)).add ih).congr (Eventually.of_forall fun ζ ↦ by
      simp only [Pi.add_apply, Finset.sum_insert hj])

/-- Full smooth polyhomogeneous expansion of order $-1$ for the curved semi-linear hyperbolic
saddle integral $\iint e^{i\omega(\mu s - \psi(s))} g(\mu) h(s)\,d\mu\,ds$. -/
theorem hasPolyhomogeneousExpansion_curvedSaddleIntegral {U : Set ℝ} (hU : IsOpen U)
    (hstar : StarConvex ℝ 0 U) {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ ∞ ψ U) (hψ0 : ψ 0 = 0)
    (g : 𝓢(ℝ, ℂ)) {h : ℝ → ℂ} (hh : ContDiff ℝ ∞ h) (hcs : HasCompactSupport h)
    (hsub : tsupport h ⊆ U) :
    ∃ terms : ℕ → Unit → ℝ → ℂ,
      HasPolyhomogeneousExpansion (-1 : ℝ)
        (fun (_ : Unit) (w : ℝ) ↦ curvedSaddleIntegral ψ g h w) terms ∧
      ∀ w : ℝ, w ≠ 0 →
        terms 0 () w = (((2 * Real.pi / |w|) : ℝ) : ℂ) * (g (deriv ψ 0) * h 0) := by
  let ρ : ℝ → ℝ := phaseQuadRem ψ
  let K : ℝ → ℝ → ℂ := fun x r ↦
    Complex.exp (-Complex.I * ((x ^ 2 * r * ρ (x * r) : ℝ) : ℂ)) * h (x * r)
  obtain ⟨hK_cd, hK_cont, hK_bound⟩ :=
    curvedPhase_deriv_poly_bound hU (contDiffOn_phaseQuadRem hU hstar hψ) hh hcs hsub
  let F : ℕ → ℝ → ℝ → ℂ := fun k r ζ ↦
    iteratedDeriv k (K (2 * Real.pi * ζ)) r *
      (Complex.exp (-Complex.I * ((2 * Real.pi * ζ * deriv ψ 0 : ℝ) : ℂ)) * 𝓕⁻ (g : ℝ → ℂ) ζ)
  have hFg_cont : Continuous (fun ζ : ℝ ↦ 𝓕⁻ (g : ℝ → ℂ) ζ) := by
    simpa [SchwartzMap.fourierInv_coe] using (𝓕⁻ g : 𝓢(ℝ, ℂ)).continuous
  have hdom := hasDerivAt_and_contDiffOn_integral_of_dominated (μ := volume) isOpen_univ F
    (fun k r _ ↦ (((hK_cont k r).comp (continuous_const.mul continuous_id)).mul
      ((Complex.continuous_exp.comp (continuous_const.mul (Complex.ofRealCLM.continuous.comp
        ((continuous_const.mul continuous_id).mul continuous_const)))).mul
        hFg_cont)).aestronglyMeasurable)
    (fun k _ _ ↦ by
      obtain ⟨C, _, hb⟩ := hK_bound k
      refine ⟨univ, univ_mem,
        fun ζ ↦ C * ((1 + |2 * Real.pi * ζ|) ^ (2 * k) * ‖𝓕⁻ (g : ℝ → ℂ) ζ‖),
        (integrable_one_add_abs_pow_mul_fourierInv g (2 * k)).const_mul C, fun r _ ζ ↦ ?_⟩
      dsimp only [F]
      rw [norm_mul, norm_mul,
        show -Complex.I * ((2 * Real.pi * ζ * deriv ψ 0 : ℝ) : ℂ) =
          ((-(2 * Real.pi * ζ * deriv ψ 0) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hb (2 * Real.pi * ζ) r) (norm_nonneg _))
    (fun k ζ r _ ↦ by
      have hd : HasDerivAt (iteratedDeriv k (K (2 * Real.pi * ζ)))
          (iteratedDeriv (k + 1) (K (2 * Real.pi * ζ)) r) r := by
        rw [iteratedDeriv_succ]
        exact ((hK_cd (2 * Real.pi * ζ)).differentiable_iteratedDeriv k
          (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)) r).hasDerivAt
      exact hd.mul_const _)
  let H : ℝ → ℂ := fun r ↦ ∫ ζ : ℝ, F 0 r ζ
  have hH_cd : ContDiff ℝ ∞ H := contDiff_iff_contDiffAt.mpr fun r ↦ hdom.2.2 0 r (mem_univ r)
  have hH0 : H 0 = g (deriv ψ 0) * h 0 := by
    rw [show H 0 = ∫ ζ : ℝ, F 0 0 ζ from rfl,
      show (fun ζ : ℝ ↦ F 0 0 ζ) = fun ζ : ℝ ↦ h 0 *
        (Complex.exp (-Complex.I * ((2 * Real.pi * ζ * deriv ψ 0 : ℝ) : ℂ)) * 𝓕⁻ (g : ℝ → ℂ) ζ)
        from funext fun ζ ↦ by simp [F, K], integral_const_mul]
    have hf := congrFun (g.continuous.fourier_fourierInv_eq (g.integrable (μ := volume))
      (by simpa [SchwartzMap.fourier_coe] using
        (𝓕 g : 𝓢(ℝ, ℂ)).integrable (μ := volume))) (deriv ψ 0)
    rw [Real.fourier_eq'] at hf
    rw [show (∫ ζ : ℝ, Complex.exp (-Complex.I * ((2 * Real.pi * ζ * deriv ψ 0 : ℝ) : ℂ)) *
        𝓕⁻ (g : ℝ → ℂ) ζ) = g (deriv ψ 0) by
      rw [← hf]; refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
      simp only [RCLike.inner_apply', conj_trivial, smul_eq_mul]
      congr 2; push_cast; ring, mul_comm]
  have hexp := ((hasPolyhomogeneousExpansion_comp_inv (X := Unit) hH_cd).shift_rpow_abs
    (s := (-1 : ℝ))).smul (fun _ ↦ ((2 * Real.pi : ℝ) : ℂ))
  rw [zero_add] at hexp
  refine ⟨_, hexp.congr_ne_zero fun _ w hw ↦ ?_, fun w hw ↦ ?_⟩
  · rw [curvedSaddleIntegral_eq_fourier_scale hU hstar hψ hψ0 (g : ℝ → ℂ) hsub hw,
      Real.rpow_neg_one]
    simp only [H, F, K, ρ, iteratedDeriv_zero, div_eq_mul_inv]; push_cast; ring
  · simp only [hH0, Real.rpow_neg_one, div_eq_mul_inv, pow_zero, Nat.factorial_zero,
      Nat.cast_one, inv_one, iteratedDeriv_zero]; push_cast; ring

/-- `curvedSaddleIntegral ψ g h` is polyhomogeneous of order $-1$. -/
theorem isPolyhomogeneous1D_curvedSaddleIntegral {U : Set ℝ} (hU : IsOpen U)
    (hstar : StarConvex ℝ 0 U) {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ ∞ ψ U) (hψ0 : ψ 0 = 0)
    (g : 𝓢(ℝ, ℂ)) {h : ℝ → ℂ} (hh : ContDiff ℝ ∞ h) (hcs : HasCompactSupport h)
    (hsub : tsupport h ⊆ U) :
    IsPolyhomogeneous1D (-1 : ℝ) (fun (_ : Unit) (w : ℝ) ↦ curvedSaddleIntegral ψ g h w) :=
  let ⟨terms, hexp, _⟩ :=
    hasPolyhomogeneousExpansion_curvedSaddleIntegral hU hstar hψ hψ0 g hh hcs hsub
  ⟨terms, hexp⟩

/-- Principal symbol of `curvedSaddleIntegral ψ g h`:
$\sigma_{-1}(I_{\mathrm{curved}})(\omega) = \frac{2\pi}{|\omega|} g(\psi'(0)) h(0)$. -/
theorem principalSymbol_curvedSaddleIntegral {U : Set ℝ} (hU : IsOpen U)
    (hstar : StarConvex ℝ 0 U) {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ ∞ ψ U) (hψ0 : ψ 0 = 0)
    (g : 𝓢(ℝ, ℂ)) {h : ℝ → ℂ} (hh : ContDiff ℝ ∞ h) (hcs : HasCompactSupport h)
    (hsub : tsupport h ⊆ U) {w : ℝ} (hw : w ≠ 0) :
    principalSymbol (-1 : ℝ) (fun (_ : Unit) (ξ : ℝ) ↦ curvedSaddleIntegral ψ g h ξ) () w =
      (((2 * Real.pi / |w|) : ℝ) : ℂ) * (g (deriv ψ 0) * h 0) := by
  obtain ⟨terms, hexp, h0⟩ :=
    hasPolyhomogeneousExpansion_curvedSaddleIntegral hU hstar hψ hψ0 g hh hcs hsub
  rw [hexp.principalSymbol_eq_of_expansion () hw, h0 w hw]

/-- Dividing a smooth compactly supported amplitude $\chi$ away from $0$ by $\mu$ produces a
Schwartz function $\mu \mapsto \chi(\mu) / \mu$. -/
noncomputable def schwartzDivOfNotMemTsupport {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hcs : HasCompactSupport χ) (h0 : (0 : ℝ) ∉ tsupport χ) : 𝓢(ℝ, ℂ) :=
  schwartzOfCompactSupport
    (hcs.of_isClosed_subset (isClosed_tsupport (fun μ : ℝ ↦ χ μ / (μ : ℂ)))
      (closure_mono fun μ hμ hχ0 ↦ hμ (by simp [hχ0])))
    (by
      have hinv : ContDiffOn ℝ ∞ (fun μ : ℝ ↦ ((μ : ℂ)⁻¹)) {μ : ℝ | μ ≠ 0} := fun μ hμ ↦
        (Complex.ofRealCLM.contDiff.contDiffAt.inv (Complex.ofReal_ne_zero.mpr hμ)).contDiffWithinAt
      simpa [div_eq_mul_inv] using
        contDiff_mul_of_tsupport_subset isOpen_ne hχ hinv (fun μ hμ hEq ↦ h0 (hEq ▸ hμ)))

@[simp] lemma schwartzDivOfNotMemTsupport_apply {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hcs : HasCompactSupport χ) (h0 : (0 : ℝ) ∉ tsupport χ) (μ : ℝ) :
    schwartzDivOfNotMemTsupport hχ hcs h0 μ = χ μ / (μ : ℂ) := rfl

/-- Off-pole regularization limit: when $0 \notin \mathrm{tsupport}(\chi)$, the
curved-saddle integral with regularized amplitude $\mu \mapsto \chi(\mu)/(\mu + i\varepsilon)$
converges as $\varepsilon \to 0^+$ to the integral with the Schwartz limit $\chi(\mu)/\mu$. -/
theorem tendsto_curvedSaddleIntegral_div_add_I {ψ : ℝ → ℝ} {χ h : ℝ → ℂ}
    (hψ : ContinuousOn ψ (tsupport h))
    (hχ : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ) (h0 : (0 : ℝ) ∉ tsupport χ)
    (hh : ContDiff ℝ ∞ h) (hh_cs : HasCompactSupport h) (w : ℝ) :
    Tendsto (fun ε : ℝ ↦ curvedSaddleIntegral ψ
        (fun μ : ℝ ↦ χ μ / ((μ : ℂ) + (ε : ℂ) * Complex.I)) h w)
      (𝓝[>] (0 : ℝ))
      (𝓝 (curvedSaddleIntegral ψ (schwartzDivOfNotMemTsupport hχ hχ_cs h0) h w)) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_compl_iff.mpr (isClosed_tsupport χ)) 0 h0
  have hδ_le : ∀ μ ∈ tsupport χ, δ ≤ |μ| := fun μ hμ ↦ by
    by_contra hlt; exact hball (by simpa [Metric.mem_ball, Real.dist_eq] using not_le.mp hlt) hμ
  obtain ⟨Mχ, hMχ⟩ := hχ_cs.exists_bound_of_continuousOn hχ.continuous.continuousOn
  obtain ⟨Mh, hMh⟩ := hh_cs.exists_bound_of_continuousOn hh.continuous.continuousOn
  have hnorm_ge : ∀ (μ ε : ℝ), μ ∈ tsupport χ → δ ≤ ‖(μ : ℂ) + (ε : ℂ) * Complex.I‖ :=
    fun μ ε hμ ↦ (hδ_le μ hμ).trans
      (by simpa using Complex.abs_re_le_norm ((μ : ℂ) + (ε : ℂ) * Complex.I))
  have hcont_reg : ∀ ε : ℝ, Continuous (fun μ : ℝ ↦ χ μ / ((μ : ℂ) + (ε : ℂ) * Complex.I)) :=
    fun ε ↦ continuous_iff_continuousAt.mpr fun μ ↦ by
      by_cases hμ : μ ∈ tsupport χ
      · have hne : (μ : ℂ) + (ε : ℂ) * Complex.I ≠ 0 := fun hz ↦ by
          have := hnorm_ge μ ε hμ; rw [hz, norm_zero] at this; linarith
        exact hχ.continuous.continuousAt.div
          (Complex.ofRealCLM.continuous.continuousAt.add continuousAt_const) hne
      · have hzero : (fun t : ℝ ↦ χ t / ((t : ℂ) + (ε : ℂ) * Complex.I)) =ᶠ[𝓝 μ] 0 :=
          eventually_of_mem ((isOpen_compl_iff.mpr (isClosed_tsupport χ)).mem_nhds hμ) fun t ht ↦ by
            simp [image_eq_zero_of_notMem_tsupport ht]
        exact (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℂ)) μ).congr hzero.symm
  have hinner_lim : ∀ s : ℝ, Tendsto (fun ε : ℝ ↦
        ∫ μ : ℝ, Complex.exp (Complex.I * ((w * (μ * s - ψ s) : ℝ) : ℂ)) *
          (χ μ / ((μ : ℂ) + (ε : ℂ) * Complex.I)) * h s)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ μ : ℝ, Complex.exp (Complex.I * ((w * (μ * s - ψ s) : ℝ) : ℂ)) *
          (χ μ / (μ : ℂ)) * h s)) := fun s ↦
    tendsto_integral_filter_of_dominated_convergence
      (fun μ : ℝ ↦ (tsupport χ).indicator (fun _ ↦ max Mχ 0 / δ * ‖h s‖) μ)
      (Eventually.of_forall fun ε ↦ (((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.ofRealCLM.continuous.comp (continuous_const.mul
          ((continuous_id.mul continuous_const).sub continuous_const))))).mul
        (hcont_reg ε)).mul continuous_const).aestronglyMeasurable)
      (Eventually.of_forall fun ε ↦ Eventually.of_forall fun μ ↦ by
        by_cases hμ : μ ∈ tsupport χ
        · simp only [Set.indicator_of_mem hμ, norm_mul, norm_div,
            mul_comm Complex.I ((w * (μ * s - ψ s) : ℝ) : ℂ),
            Complex.norm_exp_ofReal_mul_I, one_mul]
          exact mul_le_mul_of_nonneg_right
            (div_le_div₀ (le_max_right Mχ 0) ((hMχ μ hμ).trans (le_max_left _ _)) hδ
              (hnorm_ge μ ε hμ)) (norm_nonneg _)
        · simp [Set.indicator_of_notMem hμ, image_eq_zero_of_notMem_tsupport hμ])
      ((integrableOn_const (hs := hχ_cs.measure_lt_top.ne)).integrable_indicator
        (isClosed_tsupport χ).measurableSet)
      (Eventually.of_forall fun μ ↦ by
        by_cases hμ : μ ∈ tsupport χ
        · have hden : Tendsto (fun ε : ℝ ↦ (μ : ℂ) + (ε : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 (μ : ℂ)) := by
            have hcont : Continuous (fun ε : ℝ ↦ (μ : ℂ) + (ε : ℂ) * Complex.I) :=
              continuous_const.add (Complex.ofRealCLM.continuous.mul continuous_const)
            simpa using (hcont.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
          exact ((tendsto_const_nhds.div hden
            (Complex.ofReal_ne_zero.mpr fun hz ↦ h0 (hz ▸ hμ))).const_mul _).mul_const _
        · simp only [image_eq_zero_of_notMem_tsupport hμ, zero_div, mul_zero, zero_mul]
          exact tendsto_const_nhds)
  let B : ℝ := max Mχ 0 / δ * (volume (tsupport χ)).toReal
  refine tendsto_integral_filter_of_dominated_convergence
    (fun s : ℝ ↦ (tsupport h).indicator (fun _ ↦ B * max Mh 0) s) ?_ ?_
    ((integrableOn_const (hs := hh_cs.measure_lt_top.ne)).integrable_indicator
      (isClosed_tsupport h).measurableSet) (Eventually.of_forall hinner_lim)
  · refine Eventually.of_forall fun ε ↦ ?_
    have hsub_eq : (fun s : ℝ ↦ ∫ μ : ℝ, Complex.exp (Complex.I * ((w * (μ * s - ψ s) : ℝ) : ℂ)) *
          (χ μ / ((μ : ℂ) + (ε : ℂ) * Complex.I)) * h s) =
      fun s : ℝ ↦ Complex.exp (-Complex.I * ((w * ψ s : ℝ) : ℂ)) * h s *
        ∫ μ : ℝ, Complex.exp (Complex.I * ((w * μ * s : ℝ) : ℂ)) *
          (χ μ / ((μ : ℂ) + (ε : ℂ) * Complex.I)) := by
      ext s; rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun μ ↦ ?_)
      dsimp only
      rw [show Complex.exp (-Complex.I * ((w * ψ s : ℝ) : ℂ)) * h s *
          (Complex.exp (Complex.I * ((w * μ * s : ℝ) : ℂ)) *
            (χ μ / ((μ : ℂ) + (ε : ℂ) * Complex.I))) =
          (Complex.exp (-Complex.I * ((w * ψ s : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((w * μ * s : ℝ) : ℂ))) *
            (χ μ / ((μ : ℂ) + (ε : ℂ) * Complex.I)) * h s by ring, ← Complex.exp_add]
      congr 3; push_cast; ring
    rw [hsub_eq]
    have hcont_int : Continuous (fun s : ℝ ↦ ∫ μ : ℝ,
        Complex.exp (Complex.I * ((w * μ * s : ℝ) : ℂ)) *
          (χ μ / ((μ : ℂ) + (ε : ℂ) * Complex.I))) :=
      continuous_of_dominated
        (bound := fun μ : ℝ ↦ (tsupport χ).indicator (fun _ ↦ max Mχ 0 / δ) μ)
        (fun s ↦ ((Complex.continuous_exp.comp
          (continuous_const.mul (Complex.ofRealCLM.continuous.comp
            ((continuous_const.mul continuous_id).mul continuous_const)))).mul
          (hcont_reg ε)).aestronglyMeasurable)
        (fun s ↦ Eventually.of_forall fun μ ↦ by
          by_cases hμ : μ ∈ tsupport χ
          · simp only [Set.indicator_of_mem hμ, norm_mul, norm_div,
              mul_comm Complex.I ((w * μ * s : ℝ) : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
            exact div_le_div₀ (le_max_right Mχ 0) ((hMχ μ hμ).trans (le_max_left _ _)) hδ
              (hnorm_ge μ ε hμ)
          · simp [Set.indicator_of_notMem hμ, image_eq_zero_of_notMem_tsupport hμ])
        ((integrableOn_const (hs := hχ_cs.measure_lt_top.ne)).integrable_indicator
          (isClosed_tsupport χ).measurableSet)
        (Eventually.of_forall fun μ ↦ (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.ofRealCLM.continuous.comp (continuous_const.mul continuous_id)))).mul
          continuous_const)
    have hmeas1 : AEStronglyMeasurable
        (fun s : ℝ ↦ Complex.exp (-Complex.I * ((w * ψ s : ℝ) : ℂ)) * h s) volume := by
      rw [show (fun s : ℝ ↦ Complex.exp (-Complex.I * ((w * ψ s : ℝ) : ℂ)) * h s) =
          (tsupport h).indicator (fun s ↦ Complex.exp (-Complex.I * ((w * ψ s : ℝ) : ℂ)) * h s)
        from funext fun s ↦ by
          by_cases hs : s ∈ tsupport h
          · simp [Set.indicator_of_mem hs]
          · simp [Set.indicator_of_notMem hs, image_eq_zero_of_notMem_tsupport hs]]
      exact (aestronglyMeasurable_indicator_iff (isClosed_tsupport h).measurableSet).mpr
        (((Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
          (Complex.ofRealCLM.continuous.comp_continuousOn (continuousOn_const.mul hψ)))).mul
          hh.continuous.continuousOn).aestronglyMeasurable (isClosed_tsupport h).measurableSet)
    exact hmeas1.mul hcont_int.aestronglyMeasurable
  · refine Eventually.of_forall fun ε ↦ Eventually.of_forall fun s ↦ ?_
    by_cases hs : s ∈ tsupport h
    · simp only [Set.indicator_of_mem hs]
      let c_bd : ℝ := max Mχ 0 / δ * max Mh 0
      refine ((norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
        (g := (tsupport χ).indicator (fun _ ↦ c_bd))
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((integrableOn_const (hs := hχ_cs.measure_lt_top.ne)).integrable_indicator
          (isClosed_tsupport χ).measurableSet)
        (Eventually.of_forall fun μ ↦ by
          by_cases hμ : μ ∈ tsupport χ
          · simp only [Set.indicator_of_mem hμ, norm_mul, norm_div, c_bd,
              mul_comm Complex.I ((w * (μ * s - ψ s) : ℝ) : ℂ),
              Complex.norm_exp_ofReal_mul_I, one_mul]
            exact mul_le_mul
              (div_le_div₀ (le_max_right Mχ 0) ((hMχ μ hμ).trans (le_max_left _ _)) hδ
                (hnorm_ge μ ε hμ))
              ((hMh s hs).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
          · simp [Set.indicator_of_notMem hμ, image_eq_zero_of_notMem_tsupport hμ]))).trans_eq ?_
      rw [integral_indicator (isClosed_tsupport χ).measurableSet, setIntegral_const,
        smul_eq_mul, Measure.real_def]; dsimp only [B, c_bd]; ring
    · simp [Set.indicator_of_notMem hs, image_eq_zero_of_notMem_tsupport hs]

end CurvedSaddleStationaryPhase

section CoupledSaddleStationaryPhase

/-- Coupled frequency-rescaled convolution stationary-phase integral
$|w| \iint e^{i w u v} f(u) \chi(v) (1 + v)^\gamma a(x, w(1 + v))\,dv\,du$. -/
noncomputable def coupledSaddleIntegral {X : Type*} (f χ : ℝ → ℂ) (γ : ℝ) (a : X → ℝ → ℂ)
    (x : X) (w : ℝ) : ℂ :=
  ((|w| : ℝ) : ℂ) * ∫ u : ℝ, ∫ v : ℝ,
    Complex.exp (Complex.I * ((w * u * v : ℝ) : ℂ)) * f u * χ v *
      (((1 + v) ^ γ : ℝ) : ℂ) * a x (w * (1 + v))

lemma coupledSaddleIntegral_def {X : Type*} (f χ : ℝ → ℂ) (γ : ℝ) (a : X → ℝ → ℂ)
    (x : X) (w : ℝ) :
    coupledSaddleIntegral f χ γ a x w = ((|w| : ℝ) : ℂ) * ∫ u : ℝ, ∫ v : ℝ,
      Complex.exp (Complex.I * ((w * u * v : ℝ) : ℂ)) * f u * χ v *
        (((1 + v) ^ γ : ℝ) : ℂ) * a x (w * (1 + v)) := rfl

/-- Change-of-variables identity reducing the shifted $(s, \xi)$ oscillatory convolution integral
to `coupledSaddleIntegral` for $w \neq 0$, assuming $1 + v \ge 0$ on the support of $\chi$. -/
theorem coupledSaddleIntegral_eq_shifted_conv {X : Type*} (f χ : ℝ → ℂ) (γ : ℝ) (a : X → ℝ → ℂ)
    (hpos : ∀ v : ℝ, χ v ≠ 0 → 0 ≤ 1 + v) (x : X) (t r₁ r₂ : ℝ) {w : ℝ} (hw : w ≠ 0) :
    ∫ s : ℝ, ∫ ξ : ℝ,
        Complex.exp (Complex.I * ((w * (t - s - r₁) + ξ * (s - r₂) : ℝ) : ℂ)) *
          f (s - r₂) * χ ((ξ - w) / w) * (((|ξ / w| ^ γ : ℝ) : ℂ)) * a x ξ =
      Complex.exp (Complex.I * ((w * (t - r₁ - r₂) : ℝ) : ℂ)) *
        coupledSaddleIntegral f χ γ a x w := by
  have hinner : ∀ s : ℝ, ∫ ξ : ℝ,
        Complex.exp (Complex.I * ((w * (t - s - r₁) + ξ * (s - r₂) : ℝ) : ℂ)) *
          f (s - r₂) * χ ((ξ - w) / w) * (((|ξ / w| ^ γ : ℝ) : ℂ)) * a x ξ =
      Complex.exp (Complex.I * ((w * (t - r₁ - r₂) : ℝ) : ℂ)) * ((|w| : ℝ) : ℂ) *
        ∫ v : ℝ, Complex.exp (Complex.I * ((w * (s - r₂) * v : ℝ) : ℂ)) *
          f (s - r₂) * χ v * (((1 + v) ^ γ : ℝ) : ℂ) * a x (w * (1 + v)) := fun s ↦ by
    let F : ℝ → ℂ := fun η ↦
      Complex.exp (Complex.I * ((w * (t - s - r₁) + η * (s - r₂) : ℝ) : ℂ)) *
        f (s - r₂) * χ ((η - w) / w) * (((|η / w| ^ γ : ℝ) : ℂ)) * a x η
    have hc : ((|w| : ℝ) : ℂ) * ((|w⁻¹| : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, abs_inv, mul_inv_cancel₀ (abs_ne_zero.mpr hw), Complex.ofReal_one]
    have hsmul : ((|w⁻¹| : ℝ) : ℂ) * ∫ η : ℝ, F (η + w) = ∫ v : ℝ, F (w * v + w) := by
      simpa [Complex.real_smul] using (Measure.integral_comp_mul_left (fun η ↦ F (η + w)) w).symm
    have hpull : ∫ η : ℝ, F η = ((|w| : ℝ) : ℂ) * ∫ v : ℝ, F (w * v + w) := by
      rw [← integral_add_right_eq_self F w]
      calc _ = 1 * _ := (one_mul _).symm
        _ = ((|w| : ℝ) : ℂ) * (((|w⁻¹| : ℝ) : ℂ) * _) := by rw [← mul_assoc, hc]
        _ = _ := by rw [hsmul]
    change ∫ η : ℝ, F η = _
    rw [hpull, mul_comm (Complex.exp _) ((|w| : ℝ) : ℂ), mul_assoc]
    refine congrArg (((|w| : ℝ) : ℂ) * ·) ?_
    rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    have hv1 : (w * v + w - w) / w = v := by field_simp [hw]; ring
    have hv2 : (w * v + w) / w = 1 + v := by field_simp [hw]; ring
    have hv3 : w * v + w = w * (1 + v) := by ring
    dsimp only [F]; rw [hv1, hv2, hv3]
    by_cases hχ0 : χ v = 0
    · simp [hχ0]
    · rw [abs_of_nonneg (hpos v hχ0),
        show Complex.exp (Complex.I * ((w * (t - r₁ - r₂) : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((w * (s - r₂) * v : ℝ) : ℂ)) *
            f (s - r₂) * χ v * (((1 + v) ^ γ : ℝ) : ℂ) * a x (w * (1 + v))) =
          (Complex.exp (Complex.I * ((w * (t - r₁ - r₂) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((w * (s - r₂) * v : ℝ) : ℂ))) *
            f (s - r₂) * χ v * (((1 + v) ^ γ : ℝ) : ℂ) * a x (w * (1 + v)) by ring,
        ← Complex.exp_add]
      congr 6; push_cast; ring
  simp_rw [hinner]
  rw [integral_const_mul, integral_sub_right_eq_self (fun u : ℝ ↦ ∫ v : ℝ,
    Complex.exp (Complex.I * ((w * u * v : ℝ) : ℂ)) * f u * χ v *
      (((1 + v) ^ γ : ℝ) : ℂ) * a x (w * (1 + v))) r₂,
    coupledSaddleIntegral_def, mul_assoc]

private lemma integrable_fourierInv_mul_cutoff (f : 𝓢(ℝ, ℂ)) {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hcs : HasCompactSupport χ) (hsub : tsupport χ ⊆ Ioo (-(2 : ℝ)⁻¹) (2⁻¹)) (γ : ℝ)
    {b : ℝ → ℂ} (hb : ∀ ξ, ξ ≠ 0 → ContinuousAt b ξ) {w : ℝ} (hw : w ≠ 0) :
    Integrable (fun ζ : ℝ ↦ (𝓕⁻ (f : ℝ → ℂ) ζ) * χ (2 * Real.pi * ζ / w) *
      (((1 + 2 * Real.pi * ζ / w) ^ γ : ℝ) : ℂ) * b (w + 2 * Real.pi * ζ)) volume := by
  let G : ℝ → ℂ := fun ζ ↦
    χ (2 * Real.pi * ζ / w) * (((1 + 2 * Real.pi * ζ / w) ^ γ : ℝ) : ℂ) * b (w + 2 * Real.pi * ζ)
  have hlin : Continuous (fun z : ℝ ↦ 2 * Real.pi * z / w) :=
    (continuous_const.mul continuous_id).div_const w
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun ζ ↦ by
    by_cases hζ : 2 * Real.pi * ζ / w ∈ tsupport χ
    · have h1v : 0 < 1 + 2 * Real.pi * ζ / w := by linarith [(hsub hζ).1]
      have hne : w + 2 * Real.pi * ζ ≠ 0 := by
        have := mul_ne_zero hw h1v.ne'
        rwa [show w * (1 + 2 * Real.pi * ζ / w) = w + 2 * Real.pi * ζ by field_simp [hw]] at this
      exact ((hχ.continuous.continuousAt.comp hlin.continuousAt).mul
        (Complex.ofRealCLM.continuous.continuousAt.comp
          (ContinuousAt.comp (g := fun y : ℝ ↦ y ^ γ) (f := fun z : ℝ ↦ 1 + 2 * Real.pi * z / w)
            (Real.continuousAt_rpow_const (1 + 2 * Real.pi * ζ / w) γ (Or.inl h1v.ne'))
            (continuous_const.add hlin).continuousAt))).mul
        (ContinuousAt.comp (g := b) (f := fun z : ℝ ↦ w + 2 * Real.pi * z)
          (hb (w + 2 * Real.pi * ζ) hne)
          (continuous_const.add (continuous_const.mul continuous_id)).continuousAt)
    · have hzero : (fun z : ℝ ↦ χ (2 * Real.pi * z / w) *
          (((1 + 2 * Real.pi * z / w) ^ γ : ℝ) : ℂ) * b (w + 2 * Real.pi * z)) =ᶠ[𝓝 ζ] 0 :=
        (hlin.continuousAt.eventually
          ((isOpen_compl_iff.mpr (isClosed_tsupport χ)).mem_nhds hζ)).mono fun z hz ↦ by
            have hnz : 2 * Real.pi * z / w ∉ tsupport χ := hz
            simp [image_eq_zero_of_notMem_tsupport hnz]
      exact (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℂ)) ζ).congr hzero.symm
  have hG_cs : HasCompactSupport G := by
    have hc : 2 * Real.pi / w ≠ 0 := div_ne_zero (by positivity) hw
    have hcomp : HasCompactSupport (fun ζ : ℝ ↦ χ (2 * Real.pi * ζ / w)) := by
      rw [show (fun ζ : ℝ ↦ χ (2 * Real.pi * ζ / w)) = χ ∘ Homeomorph.mulLeft₀ (2 * Real.pi / w) hc
        from funext fun ζ ↦ by simp [Homeomorph.mulLeft₀, mul_div_right_comm]]
      exact hcs.comp_homeomorph _
    exact hcomp.of_isClosed_subset (isClosed_tsupport G)
      (closure_mono fun z hz h0 ↦ hz (by simp [G, h0]))
  obtain ⟨M, hM⟩ := hG_cs.exists_bound_of_continuousOn hG_cont.continuousOn
  have hFf_cont : Continuous (fun ζ : ℝ ↦ 𝓕⁻ (f : ℝ → ℂ) ζ) := by
    simpa [SchwartzMap.fourierInv_coe] using (𝓕⁻ f : 𝓢(ℝ, ℂ)).continuous
  have hFf_int : Integrable (fun ζ : ℝ ↦ ‖𝓕⁻ (f : ℝ → ℂ) ζ‖) volume := by
    simpa [SchwartzMap.fourierInv_coe] using ((𝓕⁻ f : 𝓢(ℝ, ℂ)).integrable (μ := volume)).norm
  refine (hFf_int.const_mul (max M 0)).mono'
    ((hFf_cont.mul hG_cont).congr (fun ζ ↦ by dsimp [G]; ring) |>.aestronglyMeasurable)
    (Eventually.of_forall fun ζ ↦ ?_)
  rw [show 𝓕⁻ (f : ℝ → ℂ) ζ * χ (2 * Real.pi * ζ / w) *
      (((1 + 2 * Real.pi * ζ / w) ^ γ : ℝ) : ℂ) * b (w + 2 * Real.pi * ζ) =
      𝓕⁻ (f : ℝ → ℂ) ζ * G ζ by dsimp [G]; ring, norm_mul, mul_comm (max M 0)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  by_cases hz : ζ ∈ tsupport G
  · exact (hM ζ hz).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]; exact le_max_right _ _

private lemma coupledSaddleIntegral_eq_fourier_v {X : Type*} (f : 𝓢(ℝ, ℂ)) {χ : ℝ → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hcs : HasCompactSupport χ) (hsub : tsupport χ ⊆ Ioo (-(2 : ℝ)⁻¹) (2⁻¹))
    (γ : ℝ) (a : X → ℝ → ℂ) (ha_cont : ∀ x ξ, ξ ≠ 0 → ContinuousAt (a x) ξ) (x : X)
    {w : ℝ} (hw : w ≠ 0) :
    coupledSaddleIntegral (f : ℝ → ℂ) χ γ a x w =
      ((2 * Real.pi : ℝ) : ℂ) * ∫ ζ : ℝ,
        (𝓕⁻ (f : ℝ → ℂ) ζ) * χ (2 * Real.pi * ζ / w) *
          (((1 + 2 * Real.pi * ζ / w) ^ γ : ℝ) : ℂ) * a x (w + 2 * Real.pi * ζ) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  let G : ℝ → ℂ := fun v ↦ χ v * (((1 + v) ^ γ : ℝ) : ℂ) * a x (w * (1 + v))
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun v ↦ by
    by_cases hv : v ∈ tsupport χ
    · have h1v : 0 < 1 + v := by linarith [(hsub hv).1]
      exact (hχ.continuous.continuousAt.mul (Complex.ofRealCLM.continuous.continuousAt.comp
        (ContinuousAt.comp (g := fun y : ℝ ↦ y ^ γ) (f := fun t : ℝ ↦ 1 + t)
          (Real.continuousAt_rpow_const (1 + v) γ (Or.inl h1v.ne'))
          (continuous_const.add continuous_id).continuousAt))).mul
        (ContinuousAt.comp (g := a x) (f := fun t : ℝ ↦ w * (1 + t))
          (ha_cont x (w * (1 + v)) (mul_ne_zero hw h1v.ne'))
          (continuous_const.mul (continuous_const.add continuous_id)).continuousAt)
    · have hzero : (fun t : ℝ ↦ χ t * (((1 + t) ^ γ : ℝ) : ℂ) * a x (w * (1 + t))) =ᶠ[𝓝 v] 0 :=
        eventually_of_mem ((isOpen_compl_iff.mpr (isClosed_tsupport χ)).mem_nhds hv) fun t ht ↦ by
          have hnt : t ∉ tsupport χ := ht
          simp [image_eq_zero_of_notMem_tsupport hnt]
      exact (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℂ)) v).congr hzero.symm
  have hG_int : Integrable G volume := hG_cont.integrable_of_hasCompactSupport
    (hcs.of_isClosed_subset (isClosed_tsupport G)
      (closure_mono fun v hv hχ0 ↦ hv (by simp [G, hχ0])))
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦
      Complex.exp (Complex.I * ((w * p.1 * p.2 : ℝ) : ℂ)) * f p.1 * G p.2)
      (volume.prod volume) := by
    refine ((f.integrable (μ := volume)).norm.mul_prod hG_int.norm).mono'
      ((((Complex.continuous_exp.comp (continuous_const.mul (Complex.ofRealCLM.continuous.comp
        ((continuous_const.mul continuous_fst).mul continuous_snd)))).mul
        (f.continuous.comp continuous_fst)).mul (hG_cont.comp continuous_snd)).aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul, norm_mul, mul_comm Complex.I ((w * p.1 * p.2 : ℝ) : ℂ),
      Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [coupledSaddleIntegral_def]
  have hswap : ∫ u : ℝ, ∫ v : ℝ,
        Complex.exp (Complex.I * ((w * u * v : ℝ) : ℂ)) * f u * χ v *
          (((1 + v) ^ γ : ℝ) : ℂ) * a x (w * (1 + v)) =
      ∫ v : ℝ, (∫ u : ℝ, Complex.exp (Complex.I * ((w * u * v : ℝ) : ℂ)) * f u) * G v := by
    rw [show (∫ u : ℝ, ∫ v : ℝ, Complex.exp (Complex.I * ((w * u * v : ℝ) : ℂ)) * f u * χ v *
          (((1 + v) ^ γ : ℝ) : ℂ) * a x (w * (1 + v))) =
        ∫ u : ℝ, ∫ v : ℝ, Complex.exp (Complex.I * ((w * u * v : ℝ) : ℂ)) * f u * G v from
      integral_congr_ae (Eventually.of_forall fun u ↦
        integral_congr_ae (Eventually.of_forall fun v ↦ by dsimp only [G]; ring)),
      integral_integral_swap hprod_int]
    exact integral_congr_ae (Eventually.of_forall fun v ↦ integral_mul_const _ _)
  rw [hswap]
  have hinner : ∀ v : ℝ, ∫ u : ℝ, Complex.exp (Complex.I * ((w * u * v : ℝ) : ℂ)) * f u =
      𝓕⁻ (f : ℝ → ℂ) (w * v / (2 * Real.pi)) := fun v ↦ by
    rw [Real.fourierInv_eq']
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    simp only [RCLike.inner_apply', conj_trivial, smul_eq_mul,
      show 2 * Real.pi * (u * (w * v / (2 * Real.pi))) = w * u * v by field_simp [h2pi.ne'],
      mul_comm Complex.I ((w * u * v : ℝ) : ℂ)]
  simp_rw [hinner]
  let c : ℝ := w / (2 * Real.pi)
  have hrew : (fun v : ℝ ↦ 𝓕⁻ (f : ℝ → ℂ) (w * v / (2 * Real.pi)) * G v) =
      fun v : ℝ ↦ 𝓕⁻ (f : ℝ → ℂ) (c * v) * G (2 * Real.pi * (c * v) / w) := by
    ext v; dsimp [c]
    rw [show 2 * Real.pi * (w / (2 * Real.pi) * v) / w = v by field_simp [hw, h2pi.ne'],
      mul_div_right_comm]
  rw [hrew, Measure.integral_comp_mul_left (fun ζ ↦ 𝓕⁻ (f : ℝ → ℂ) ζ * G (2 * Real.pi * ζ / w)) c,
    show |c⁻¹| = 2 * Real.pi / |w| by dsimp [c]; rw [inv_div, abs_div, abs_of_pos h2pi],
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_div_cancel₀ _ (abs_ne_zero.mpr hw)]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
  dsimp only [G]
  rw [show w * (1 + 2 * Real.pi * ζ / w) = w + 2 * Real.pi * ζ by field_simp [hw]]; ring

private lemma abs_add_bounds_of_div_mem_Ioo {w c : ℝ} (hw : (2 : ℝ)⁻¹ < |w|)
    (hI : c / w ∈ Ioo (-(2 : ℝ)⁻¹) (2⁻¹)) :
    |w| / 2 ≤ |w + c| ∧ |w + c| ≤ 3 / 2 * |w| ∧ (4 : ℝ)⁻¹ ≤ |w + c| ∧ w + c ≠ 0 := by
  have hwpos : 0 < |w| := by linarith
  have habs : |c| < |w| / 2 := by
    have := abs_lt.mpr hI; rw [abs_div] at this
    exact ((div_lt_iff₀ hwpos).mp this).trans_eq (by ring)
  exact ⟨by linarith [abs_sub_abs_le_abs_add w c], by linarith [abs_add_le w c],
    by linarith [abs_sub_abs_le_abs_add w c],
    abs_pos.mp (by linarith [abs_sub_abs_le_abs_add w c])⟩

/-- If $b \in \mathrm{IsSmoothSymbol1D}\ m$ and $f \in \mathcal{S}(\mathbb{R}, \mathbb{C})$,
$\chi \in C^\infty_c((-1/2, 1/2))$, then `coupledSaddleIntegral f χ γ b` lies in
`IsSmoothSymbol1D m`. -/
lemma isSmoothSymbol1D_coupledSaddleIntegral {X : Type*} {m : ℝ} (f : 𝓢(ℝ, ℂ)) {χ : ℝ → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hcs : HasCompactSupport χ) (hsub : tsupport χ ⊆ Ioo (-(2 : ℝ)⁻¹) (2⁻¹))
    (γ : ℝ) {b : X → ℝ → ℂ} (hb : IsSmoothSymbol1D m b)
    (hsmooth : ∀ x ξ, ξ ≠ 0 → ContDiffAt ℝ ∞ (b x) ξ) :
    IsSmoothSymbol1D m (coupledSaddleIntegral (f : ℝ → ℂ) χ γ b) := by
  intro x
  let ψ : ℝ → ℂ := fun s ↦ χ s * (((1 + s) ^ γ : ℝ) : ℂ)
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    contDiff_mul_of_tsupport_subset isOpen_Ioo hχ
      (fun s hs ↦ (Complex.ofRealCLM.contDiff.contDiffAt.comp s
        ((Real.contDiffAt_rpow_const_of_ne (p := γ) (by linarith [hs.1] : 1 + s ≠ 0)).comp s
          (contDiffAt_const.add contDiffAt_id))).contDiffWithinAt) hsub
  have hψ_sub : tsupport ψ ⊆ tsupport χ := closure_mono fun s hs hχ0 ↦ hs (by simp [ψ, hχ0])
  have hU_open : IsOpen {w : ℝ | (2 : ℝ)⁻¹ < |w|} := isOpen_lt continuous_const continuous_abs
  have hFf_cont : Continuous (fun ζ : ℝ ↦ 𝓕⁻ (f : ℝ → ℂ) ζ) := by
    simpa [SchwartzMap.fourierInv_coe] using (𝓕⁻ f : 𝓢(ℝ, ℂ)).continuous
  have hFf_int : Integrable (fun ζ : ℝ ↦ ‖𝓕⁻ (f : ℝ → ℂ) ζ‖) volume := by
    simpa [SchwartzMap.fourierInv_coe] using ((𝓕⁻ f : 𝓢(ℝ, ℂ)).integrable (μ := volume)).norm
  have hb_half : ∀ l : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : ℝ, (4 : ℝ)⁻¹ ≤ |ξ| →
      ‖iteratedDeriv l (b x) ξ‖ ≤ C * |ξ| ^ (m - l) := fun l ↦ by
    obtain ⟨C, hC, hbl⟩ := (hb x).2 l
    let K : Set ℝ := Icc (-1 : ℝ) 1 ∩ {ξ : ℝ | (4 : ℝ)⁻¹ ≤ |ξ|}
    have hK_cont : ContinuousOn (fun ξ : ℝ ↦ ‖iteratedDeriv l (b x) ξ‖) K :=
      continuous_norm.comp_continuousOn fun ξ hξ ↦ by
        have hξ4 : (4 : ℝ)⁻¹ ≤ |ξ| := hξ.2
        exact (contDiffAt_iteratedDeriv_infty (hsmooth x ξ (abs_pos.mp (by linarith))) l)
          |>.continuousAt.continuousWithinAt
    obtain ⟨M, hM⟩ := (isCompact_Icc.inter_right
      (isClosed_le continuous_const continuous_abs)).exists_bound_of_continuousOn hK_cont
    refine ⟨max C (max M 0 * max 1 ((4 : ℝ) ^ (m - l))), le_trans hC (le_max_left _ _),
      fun ξ hξ ↦ ?_⟩
    by_cases h1 : 1 ≤ |ξ|
    · exact (hbl ξ h1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · have hξle : |ξ| ≤ 1 := (not_le.mp h1).le
      have hξpos : 0 < |ξ| := by linarith
      have hKm : ‖iteratedDeriv l (b x) ξ‖ ≤ max M 0 :=
        (le_abs_self _).trans
          ((Real.norm_eq_abs _ ▸ hM ξ ⟨abs_le.mp hξle, hξ⟩).trans (le_max_left _ _))
      have h1le : 1 ≤ max 1 ((4 : ℝ) ^ (m - l)) * |ξ| ^ (m - l) := by
        by_cases hexp : 0 ≤ m - l
        · have hinv : (4 : ℝ) ^ (m - l) * ((4 : ℝ)⁻¹) ^ (m - l) = 1 := by
            rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
          exact (hinv ▸ mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by norm_num) hξ hexp) (by positivity)).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        · have hge : 1 ≤ |ξ| ^ (m - l) := by
            simpa using Real.rpow_le_rpow_of_nonpos hξpos hξle (le_of_not_ge hexp)
          nlinarith [le_max_left (1 : ℝ) ((4 : ℝ) ^ (m - l))]
      exact (show ‖iteratedDeriv l (b x) ξ‖ ≤
          max M 0 * max 1 ((4 : ℝ) ^ (m - l)) * |ξ| ^ (m - l) by
        nlinarith [le_max_right M 0]).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hsmooth_G : ∀ (p l : ℕ) (u : ℝ → ℂ), ContDiff ℝ ∞ u → tsupport u ⊆ tsupport χ →
      ∀ c : ℝ, ∀ w ∈ {w : ℝ | (2 : ℝ)⁻¹ < |w|},
        ContDiffAt ℝ ∞ (fun t : ℝ ↦ ((t ^ p : ℝ) : ℂ)⁻¹ * u (c / t) *
          iteratedDeriv l (b x) (t + c)) w := by
    intro p l u hu husub c w hw
    have hwgt : (2 : ℝ)⁻¹ < |w| := hw
    have hwne : w ≠ 0 := abs_pos.mp (by linarith)
    by_cases hcw : c / w ∈ tsupport u
    · have hwc_ne := (abs_add_bounds_of_div_mem_Ioo hwgt (hsub (husub hcw))).2.2.2
      exact (((Complex.ofRealCLM.contDiff.contDiffAt.comp w (contDiffAt_id.pow p)).inv
          (by simpa [Function.comp] using pow_ne_zero p hwne)).mul
        (hu.contDiffAt.comp w (contDiffAt_const.div contDiffAt_id hwne))).mul
        ((contDiffAt_iteratedDeriv_infty (hsmooth x (w + c) hwc_ne) l).comp w
          (contDiffAt_id.add contDiffAt_const))
    · have hzero : (fun t : ℝ ↦ ((t ^ p : ℝ) : ℂ)⁻¹ * u (c / t) *
          iteratedDeriv l (b x) (t + c)) =ᶠ[𝓝 w] 0 :=
        ((continuousAt_const.div continuousAt_id hwne).eventually
          ((isOpen_compl_iff.mpr (isClosed_tsupport u)).mem_nhds hcw)).mono fun t ht ↦ by
            have hnt : c / t ∉ tsupport u := ht; simp [image_eq_zero_of_notMem_tsupport hnt]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  have hG_step : ∀ (k p l : ℕ) (u : ℝ → ℂ), ContDiff ℝ ∞ u → tsupport u ⊆ tsupport χ →
      (∀ w ∈ {w : ℝ | (2 : ℝ)⁻¹ < |w|},
        Continuous (fun c : ℝ ↦ iteratedDeriv k (fun t : ℝ ↦
          ((t ^ p : ℝ) : ℂ)⁻¹ * u (c / t) * iteratedDeriv l (b x) (t + c)) w)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℝ), ∀ w ∈ {w : ℝ | (2 : ℝ)⁻¹ < |w|},
        ‖iteratedDeriv k (fun t : ℝ ↦
          ((t ^ p : ℝ) : ℂ)⁻¹ * u (c / t) * iteratedDeriv l (b x) (t + c)) w‖ ≤
          C * |w| ^ (m - l - p - k) := by
    intro k; induction k with
    | zero =>
      intro p l u hu husub
      refine ⟨fun w hw ↦ continuous_iff_continuousAt.mpr fun c ↦ ?_, ?_⟩
      · have hwgt : (2 : ℝ)⁻¹ < |w| := hw; simp only [iteratedDeriv_zero]
        by_cases hcw : c / w ∈ tsupport u
        · have hwc_ne := (abs_add_bounds_of_div_mem_Ioo hwgt (hsub (husub hcw))).2.2.2
          exact (continuousAt_const.mul (hu.continuous.continuousAt.comp
            (continuous_id.div_const w).continuousAt)).mul
            ((contDiffAt_iteratedDeriv_infty (hsmooth x (w + c) hwc_ne) l).continuousAt.comp
              (continuous_const.add continuous_id).continuousAt)
        · have hzero : (fun y : ℝ ↦ ((w ^ p : ℝ) : ℂ)⁻¹ * u (y / w) *
              iteratedDeriv l (b x) (w + y)) =ᶠ[𝓝 c] 0 :=
            ((continuous_id.div_const w).continuousAt.eventually
              ((isOpen_compl_iff.mpr (isClosed_tsupport u)).mem_nhds hcw)).mono fun y hy ↦ by
                have hny : y / w ∉ tsupport u := hy; simp [image_eq_zero_of_notMem_tsupport hny]
          exact continuousAt_const.congr hzero.symm
      · obtain ⟨Mu, hMu⟩ := (hcs.of_isClosed_subset (isClosed_tsupport u) husub)
          |>.exists_bound_of_continuousOn hu.continuous.continuousOn
        obtain ⟨Cb, hCb, hbb⟩ := hb_half l
        let scale : ℝ := max ((2 : ℝ)⁻¹ ^ (m - l)) ((3 / 2 : ℝ) ^ (m - l))
        refine ⟨max Mu 0 * Cb * scale, by positivity, fun c w hw ↦ ?_⟩
        have hwgt : (2 : ℝ)⁻¹ < |w| := hw; simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero]
        by_cases hcw : c / w ∈ tsupport u
        · have hwpos : 0 < |w| := by linarith
          obtain ⟨hwc_lo, hwc_hi, hwc_q, _⟩ := abs_add_bounds_of_div_mem_Ioo hwgt (hsub (husub hcw))
          have hrpow : |w + c| ^ (m - l) ≤ scale * |w| ^ (m - l) := by
            by_cases hexp : 0 ≤ m - l
            · exact ((Real.rpow_le_rpow (by linarith) hwc_hi hexp).trans_eq
                (Real.mul_rpow (by norm_num) hwpos.le)).trans
                (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
            · exact ((Real.rpow_le_rpow_of_nonpos (by positivity)
                (by linarith : (2 : ℝ)⁻¹ * |w| ≤ |w + c|) (le_of_not_ge hexp)).trans_eq
                (Real.mul_rpow (by norm_num) hwpos.le)).trans
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
          rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_pow]
          have hpow : (|w| ^ p)⁻¹ * |w| ^ (m - l) = |w| ^ (m - l - p) := by
            rw [← Real.rpow_natCast, ← Real.rpow_neg hwpos.le, ← Real.rpow_add hwpos]; congr 1; ring
          calc (|w| ^ p)⁻¹ * ‖u (c / w)‖ * ‖iteratedDeriv l (b x) (w + c)‖
              ≤ (|w| ^ p)⁻¹ * max Mu 0 * (Cb * (scale * |w| ^ (m - l))) := mul_le_mul
                (mul_le_mul_of_nonneg_left ((hMu _ hcw).trans (le_max_left _ _)) (by positivity))
                ((hbb (w + c) hwc_q).trans (mul_le_mul_of_nonneg_left hrpow hCb))
                (norm_nonneg _) (by positivity)
            _ = max Mu 0 * Cb * scale * |w| ^ (m - l - p) := by rw [← hpow]; ring
        · rw [image_eq_zero_of_notMem_tsupport hcw, mul_zero, zero_mul, norm_zero]; positivity
    | succ k ih =>
      intro p l u hu husub
      let u₁ : ℝ → ℂ := fun s ↦ -(s : ℂ) * deriv u s
      have hu₁_cd : ContDiff ℝ ∞ u₁ :=
        (Complex.ofRealCLM.contDiff.neg).mul ((hu.of_le (by simp)).deriv')
      have hu₁_sub : tsupport u₁ ⊆ tsupport χ :=
        (closure_mono (show Function.support u₁ ⊆ Function.support (deriv u) from
          fun s hs h0 ↦ hs (by simp [u₁, h0]))).trans (tsupport_deriv_subset.trans husub)
      obtain ⟨hcont₁, C₁, hC₁, hb₁⟩ := ih (p + 1) l u hu husub
      obtain ⟨hcont₂, C₂, hC₂, hb₂⟩ := ih (p + 1) l u₁ hu₁_cd hu₁_sub
      obtain ⟨hcont₃, C₃, hC₃, hb₃⟩ := ih p (l + 1) u hu husub
      have hiter_eq : ∀ (c : ℝ), ∀ w ∈ {w : ℝ | (2 : ℝ)⁻¹ < |w|},
          iteratedDeriv (k + 1) (fun t : ℝ ↦
            ((t ^ p : ℝ) : ℂ)⁻¹ * u (c / t) * iteratedDeriv l (b x) (t + c)) w =
          (-(p : ℂ)) * iteratedDeriv k (fun t : ℝ ↦
            ((t ^ (p + 1) : ℝ) : ℂ)⁻¹ * u (c / t) * iteratedDeriv l (b x) (t + c)) w +
          iteratedDeriv k (fun t : ℝ ↦
            ((t ^ (p + 1) : ℝ) : ℂ)⁻¹ * u₁ (c / t) * iteratedDeriv l (b x) (t + c)) w +
          iteratedDeriv k (fun t : ℝ ↦
            ((t ^ p : ℝ) : ℂ)⁻¹ * u (c / t) * iteratedDeriv (l + 1) (b x) (t + c)) w := by
        intro c w hw
        have hloc : deriv (fun t : ℝ ↦
              ((t ^ p : ℝ) : ℂ)⁻¹ * u (c / t) * iteratedDeriv l (b x) (t + c)) =ᶠ[𝓝 w]
            fun t : ℝ ↦
              (-(p : ℂ)) * (((t ^ (p + 1) : ℝ) : ℂ)⁻¹ * u (c / t) *
                iteratedDeriv l (b x) (t + c)) +
              (((t ^ (p + 1) : ℝ) : ℂ)⁻¹ * u₁ (c / t) * iteratedDeriv l (b x) (t + c)) +
              (((t ^ p : ℝ) : ℂ)⁻¹ * u (c / t) * iteratedDeriv (l + 1) (b x) (t + c)) := by
          filter_upwards [hU_open.mem_nhds hw] with t ht
          have htgt : (2 : ℝ)⁻¹ < |t| := ht
          have htne : t ≠ 0 := abs_pos.mp (by linarith)
          have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htne
          by_cases hct : c / t ∈ tsupport u
          · have htc_ne := (abs_add_bounds_of_div_mem_Ioo htgt (hsub (husub hct))).2.2.2
            have hd1 : HasDerivAt (fun v : ℝ ↦ ((v ^ p : ℝ) : ℂ)⁻¹)
                ((-(p : ℂ)) * ((t ^ (p + 1) : ℝ) : ℂ)⁻¹) t := by
              refine ((((hasDerivAt_pow p (t : ℂ)).comp_ofReal).inv
                (pow_ne_zero p htC)).congr_of_eventuallyEq
                (Eventually.of_forall fun _ ↦ by simp)).congr_deriv ?_
              cases p with | zero => simp | succ _ => push_cast; field_simp; ring
            have hdiv : HasDerivAt (fun v : ℝ ↦ c / v) (-(c / t) * t⁻¹) t :=
              (((hasDerivAt_inv htne).const_mul c).congr_of_eventuallyEq
                (Eventually.of_forall fun v ↦ by simp [div_eq_mul_inv])).congr_deriv
                (by field_simp [htne])
            have hd2 : HasDerivAt (fun v : ℝ ↦ u (c / v)) (((t : ℂ)⁻¹) * u₁ (c / t)) t :=
              (((hu.differentiable (by simp) (c / t)).hasDerivAt).scomp t hdiv).congr_deriv
                (by rw [Complex.real_smul]; dsimp only [u₁]; push_cast; ring)
            have hd3 : HasDerivAt (fun v : ℝ ↦ iteratedDeriv l (b x) (v + c))
                (iteratedDeriv (l + 1) (b x) (t + c)) t := by
              have h1 : HasDerivAt (iteratedDeriv l (b x))
                  (iteratedDeriv (l + 1) (b x) (t + c)) (t + c) := by
                rw [iteratedDeriv_succ]
                exact ((contDiffAt_iteratedDeriv_infty (hsmooth x (t + c) htc_ne) l)
                  |>.differentiableAt (by simp)).hasDerivAt
              exact h1.comp_add_const t c
            rw [((hd1.fun_mul hd2).fun_mul hd3).deriv]; push_cast; field_simp [htC]; ring
          · have hzero : (fun v : ℝ ↦ ((v ^ p : ℝ) : ℂ)⁻¹ * u (c / v) *
                iteratedDeriv l (b x) (v + c)) =ᶠ[𝓝 t] 0 :=
              ((continuousAt_const.div continuousAt_id htne).eventually
                ((isOpen_compl_iff.mpr (isClosed_tsupport u)).mem_nhds hct)).mono fun v hv ↦ by
                  have hnv : c / v ∉ tsupport u := hv; simp [image_eq_zero_of_notMem_tsupport hnv]
            have hu₁0 : u₁ (c / t) = 0 := by
              have hz : u =ᶠ[𝓝 (c / t)] 0 := eventually_of_mem
                ((isOpen_compl_iff.mpr (isClosed_tsupport u)).mem_nhds hct)
                fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
              simp [u₁, hz.deriv_eq]
            rw [hzero.deriv_eq]; simp [image_eq_zero_of_notMem_tsupport hct, hu₁0]
        rw [iteratedDeriv_succ', hloc.iteratedDeriv_eq k,
          iteratedDeriv_fun_add
            (((contDiffAt_const.mul (hsmooth_G (p + 1) l u hu husub c w hw)).add
              (hsmooth_G (p + 1) l u₁ hu₁_cd hu₁_sub c w hw)).of_le (mod_cast le_top))
            ((hsmooth_G p (l + 1) u hu husub c w hw).of_le (mod_cast le_top)),
          iteratedDeriv_fun_add
            ((contDiffAt_const.mul (hsmooth_G (p + 1) l u hu husub c w hw)).of_le (mod_cast le_top))
            ((hsmooth_G (p + 1) l u₁ hu₁_cd hu₁_sub c w hw).of_le (mod_cast le_top)),
          iteratedDeriv_const_mul_field]
      refine ⟨fun w hw ↦ ?_, (p : ℝ) * C₁ + C₂ + C₃, by positivity, fun c w hw ↦ ?_⟩
      · rw [show (fun c : ℝ ↦ iteratedDeriv (k + 1) (fun t : ℝ ↦
              ((t ^ p : ℝ) : ℂ)⁻¹ * u (c / t) * iteratedDeriv l (b x) (t + c)) w) = _ from
            funext fun c ↦ hiter_eq c w hw]
        exact ((continuous_const.mul (hcont₁ w hw)).add (hcont₂ w hw)).add (hcont₃ w hw)
      · rw [hiter_eq c w hw]
        have h1 := hb₁ c w hw; have h2 := hb₂ c w hw; have h3 := hb₃ c w hw
        rw [show m - l - (p + 1 : ℕ) - k = m - l - p - (k + 1 : ℕ) by push_cast; ring] at h1 h2
        rw [show m - (l + 1 : ℕ) - p - k = m - l - p - (k + 1 : ℕ) by push_cast; ring] at h3
        refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
        rw [norm_mul, norm_neg, Complex.norm_natCast]
        linarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg p)]
  let F : ℕ → ℝ → ℝ → ℂ := fun k w ζ ↦
    𝓕⁻ (f : ℝ → ℂ) ζ * iteratedDeriv k (fun t : ℝ ↦
      ((t ^ (0 : ℕ) : ℝ) : ℂ)⁻¹ * ψ (2 * Real.pi * ζ / t) *
        iteratedDeriv 0 (b x) (t + 2 * Real.pi * ζ)) w
  have hdom := hasDerivAt_and_contDiffOn_integral_of_dominated (μ := volume) hU_open F
    (fun k w hw ↦ (hFf_cont.mul (((hG_step k 0 0 ψ hψ_cd hψ_sub).1 w hw).comp
      (continuous_const.mul continuous_id))).aestronglyMeasurable)
    (fun k w₀ hw₀ ↦ by
      obtain ⟨C, hC, hbC⟩ := (hG_step k 0 0 ψ hψ_cd hψ_sub).2
      have hw₀gt : (2 : ℝ)⁻¹ < |w₀| := hw₀
      let r₀ : ℝ := |w₀| - (2 : ℝ)⁻¹
      have hr₀ : 0 < r₀ := sub_pos.mpr hw₀gt
      let V : Set ℝ := Icc (w₀ - r₀ / 2) (w₀ + r₀ / 2)
      have hVsub : ∀ w ∈ V, (2 : ℝ)⁻¹ < |w| ∧ |w| ≤ |w₀| + r₀ / 2 := fun w hw ↦ by
        have hdist : |w - w₀| ≤ r₀ / 2 := abs_le.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩
        have htri1 : |w₀| - |w| ≤ |w - w₀| := by
          simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub w₀ w
        have htri2 : |w| - |w₀| ≤ |w - w₀| := abs_sub_abs_le_abs_sub w w₀
        exact ⟨by dsimp [r₀] at hdist; linarith, by linarith⟩
      let Mpow : ℝ := max (((2 : ℝ)⁻¹) ^ (m - k)) ((|w₀| + r₀ / 2) ^ (m - k))
      refine ⟨V, Icc_mem_nhds (by linarith) (by linarith),
        fun ζ ↦ C * Mpow * ‖𝓕⁻ (f : ℝ → ℂ) ζ‖, hFf_int.const_mul (C * Mpow), fun w hw ζ ↦ ?_⟩
      dsimp only [F]; rw [norm_mul]
      have hbw := hbC (2 * Real.pi * ζ) w (hVsub w hw).1
      simp only [Nat.cast_zero, sub_zero] at hbw
      have hpow_le : |w| ^ (m - k) ≤ Mpow := by
        by_cases hexp : 0 ≤ m - k
        · exact (Real.rpow_le_rpow (by linarith [(hVsub w hw).1]) (hVsub w hw).2 hexp).trans
            (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) (hVsub w hw).1.le
            (le_of_not_ge hexp)).trans (le_max_left _ _)
      calc ‖𝓕⁻ (f : ℝ → ℂ) ζ‖ * ‖iteratedDeriv k _ w‖
          ≤ ‖𝓕⁻ (f : ℝ → ℂ) ζ‖ * (C * Mpow) :=
            mul_le_mul_of_nonneg_left (hbw.trans (mul_le_mul_of_nonneg_left hpow_le hC))
              (norm_nonneg _)
        _ = C * Mpow * ‖𝓕⁻ (f : ℝ → ℂ) ζ‖ := by ring)
    (fun k ζ w hw ↦ by
      have hd : HasDerivAt (iteratedDeriv k (fun t : ℝ ↦
            ((t ^ (0 : ℕ) : ℝ) : ℂ)⁻¹ * ψ (2 * Real.pi * ζ / t) *
              iteratedDeriv 0 (b x) (t + 2 * Real.pi * ζ)))
          (iteratedDeriv (k + 1) (fun t : ℝ ↦
            ((t ^ (0 : ℕ) : ℝ) : ℂ)⁻¹ * ψ (2 * Real.pi * ζ / t) *
              iteratedDeriv 0 (b x) (t + 2 * Real.pi * ζ)) w) w := by
        rw [iteratedDeriv_succ]
        exact ((contDiffAt_iteratedDeriv_infty
          (hsmooth_G 0 0 ψ hψ_cd hψ_sub (2 * Real.pi * ζ) w hw) k).differentiableAt
          (by simp)).hasDerivAt
      exact hd.const_mul _)
  have heq_on : ∀ w ∈ {w : ℝ | (2 : ℝ)⁻¹ < |w|},
      coupledSaddleIntegral (f : ℝ → ℂ) χ γ b x w =
        ((2 * Real.pi : ℝ) : ℂ) * ∫ ζ : ℝ, F 0 w ζ := fun w hw ↦ by
    have hwgt : (2 : ℝ)⁻¹ < |w| := hw
    rw [coupledSaddleIntegral_eq_fourier_v f hχ hcs hsub γ b
      (fun y ξ hξ ↦ (hsmooth y ξ hξ).continuousAt) x (abs_pos.mp (by linarith))]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
    simp only [F, ψ, iteratedDeriv_zero, pow_zero, Complex.ofReal_one, inv_one, one_mul]; ring
  refine ⟨fun w hw ↦ ?_, fun β ↦ ?_⟩
  · have hwU : w ∈ {w : ℝ | (2 : ℝ)⁻¹ < |w|} := by change (2 : ℝ)⁻¹ < |w|; linarith
    exact (contDiffAt_const.mul (hdom.2.2 0 w hwU)).congr_of_eventuallyEq
      (eventually_of_mem (hU_open.mem_nhds hwU) heq_on)
  · obtain ⟨C, hC, hbC⟩ := (hG_step β 0 0 ψ hψ_cd hψ_sub).2
    let I_f : ℝ := ∫ ζ : ℝ, ‖𝓕⁻ (f : ℝ → ℂ) ζ‖
    have hIf_nn : 0 ≤ I_f := integral_nonneg fun _ ↦ norm_nonneg _
    refine ⟨2 * Real.pi * C * I_f, by positivity, fun w hw ↦ ?_⟩
    have hwU : w ∈ {w : ℝ | (2 : ℝ)⁻¹ < |w|} := by change (2 : ℝ)⁻¹ < |w|; linarith
    have hloc : coupledSaddleIntegral (f : ℝ → ℂ) χ γ b x =ᶠ[𝓝 w]
        fun t ↦ ((2 * Real.pi : ℝ) : ℂ) * ∫ ζ : ℝ, F 0 t ζ :=
      eventually_of_mem (hU_open.mem_nhds hwU) heq_on
    rw [hloc.iteratedDeriv_eq β, iteratedDeriv_const_mul_field, hdom.2.1 β w hwU,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have hbound_int : ‖∫ ζ : ℝ, F β w ζ‖ ≤ C * |w| ^ (m - β) * I_f := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hFf_int.const_mul _) (Eventually.of_forall fun ζ ↦ ?_)).trans_eq (integral_const_mul _ _)
      dsimp only [F]; rw [norm_mul, mul_comm ‖𝓕⁻ (f : ℝ → ℂ) ζ‖]
      have hbw := hbC (2 * Real.pi * ζ) w hwU; simp only [Nat.cast_zero, sub_zero] at hbw
      exact mul_le_mul_of_nonneg_right hbw (norm_nonneg _)
    calc 2 * Real.pi * ‖∫ ζ : ℝ, F β w ζ‖
        ≤ 2 * Real.pi * (C * |w| ^ (m - β) * I_f) :=
          mul_le_mul_of_nonneg_left hbound_int (by positivity)
      _ = 2 * Real.pi * C * I_f * |w| ^ (m - β) := by ring

/-- Full smooth polyhomogeneous expansion of order $0$ for `coupledSaddleIntegral f χ γ a`,
with principal symbol $2\pi f(0) \chi(0) \sigma_0(a)(x, w)$. -/
theorem hasPolyhomogeneousExpansion_coupledSaddleIntegral {X : Type*} (f : 𝓢(ℝ, ℂ)) {χ : ℝ → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hcs : HasCompactSupport χ) (hsub : tsupport χ ⊆ Ioo (-(2 : ℝ)⁻¹) (2⁻¹))
    (γ : ℝ) {a : X → ℝ → ℂ} {terms : ℕ → X → ℝ → ℂ}
    (ha : HasPolyhomogeneousExpansion (0 : ℝ) a terms)
    (hsmooth : ∀ x ξ, ξ ≠ 0 → ContDiffAt ℝ ∞ (a x) ξ) :
    ∃ cterms : ℕ → X → ℝ → ℂ,
      HasPolyhomogeneousExpansion (0 : ℝ) (coupledSaddleIntegral (f : ℝ → ℂ) χ γ a) cterms ∧
      ∀ x : X, ∀ w : ℝ, w ≠ 0 →
        cterms 0 x w = ((2 * Real.pi : ℝ) : ℂ) * f 0 * χ 0 * terms 0 x w := by
  let g : ℕ → 𝓢(ℝ, ℂ) := fun j ↦
    schwartzOfCompactSupport
      (hcs.of_isClosed_subset
        (isClosed_tsupport (fun v : ℝ ↦ χ v * (((1 + v) ^ (γ - j) : ℝ) : ℂ)))
        (closure_mono fun v hv hχ0 ↦ hv (by simp [hχ0])))
      (contDiff_mul_of_tsupport_subset isOpen_Ioo hχ
        (fun v hv ↦ (Complex.ofRealCLM.contDiff.contDiffAt.comp v
          ((Real.contDiffAt_rpow_const_of_ne (p := γ - j) (by linarith [hv.1] : 1 + v ≠ 0)).comp v
            (contDiffAt_const.add contDiffAt_id))).contDiffWithinAt) hsub)
  have hterm_eq : ∀ j : ℕ, ∀ x : X, ∀ w : ℝ, w ≠ 0 →
      coupledSaddleIntegral (f : ℝ → ℂ) χ γ (terms j) x w =
        ((|w| : ℝ) : ℂ) * hyperbolicSaddleIntegral (f : ℝ → ℂ) (g j : ℝ → ℂ) w * terms j x w := by
    intro j x w hw
    rw [coupledSaddleIntegral_def, hyperbolicSaddleIntegral_def, mul_assoc, ← integral_mul_const]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only; rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    dsimp only; by_cases hv : v ∈ tsupport χ
    · have h1v : 0 < 1 + v := by linarith [(hsub hv).1]
      have hhom := ha.1 j x w hw (1 + v) h1v; rw [mul_comm (1 + v) w] at hhom
      rw [hhom, show (g j : ℝ → ℂ) v = χ v * (((1 + v) ^ (γ - j) : ℝ) : ℂ) from rfl,
        show (0 : ℝ) - j = -(j : ℝ) by ring, Real.rpow_sub h1v, Real.rpow_neg h1v.le]
      push_cast; ring
    · have hg0 : (g j : ℝ → ℂ) v = 0 := by
        change χ v * (((1 + v) ^ (γ - j) : ℝ) : ℂ) = 0
        simp [image_eq_zero_of_notMem_tsupport hv]
      simp [hg0, image_eq_zero_of_notMem_tsupport hv]
  have hexp_j : ∀ j : ℕ,
      HasPolyhomogeneousExpansion (-(j : ℝ)) (coupledSaddleIntegral (f : ℝ → ℂ) χ γ (terms j))
        (fun k x w ↦ ((|w| : ℝ) : ℂ) * hyperbolicSaddleTerm k f (g j) w * terms j x w) := by
    intro j
    have h1' : HasPolyhomogeneousExpansion (0 : ℝ)
        (fun (_ : X) (w : ℝ) ↦ ((|w| : ℝ) : ℂ) * hyperbolicSaddleIntegral f (g j) w)
        (fun k _ w ↦ ((|w| : ℝ) : ℂ) * hyperbolicSaddleTerm k f (g j) w) := by
      convert ((hasPolyhomogeneousExpansion_hyperbolicSaddleIntegral f (g j)).pullback
        (fun _ : X ↦ ())).shift_rpow_abs (s := (1 : ℝ)) using 1
      · ring
      · ext x w; simp [Real.rpow_one]
      · ext k x w; simp [Real.rpow_one]
    have hmul' : HasPolyhomogeneousExpansion (-(j : ℝ))
        (fun x w ↦ ((|w| : ℝ) : ℂ) * hyperbolicSaddleIntegral f (g j) w * terms j x w)
        (fun k x w ↦ ((|w| : ℝ) : ℂ) * hyperbolicSaddleTerm k f (g j) w * terms j x w) := by
      convert h1'.mul (HasPolyhomogeneousExpansion.of_isHomogeneous1D (m := -(j : ℝ))
        (a := terms j) (fun x ↦ by simpa using ha.1 j x)) using 1
      · ring
      · ext k x w
        rw [Finset.sum_eq_single k (fun i hi hik ↦ by
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); simp [show k - i ≠ 0 by omega])
          (fun hk ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk)]
        simp
    exact hmul'.congr_ne_zero fun x w hw ↦ (hterm_eq j x w hw).symm
  let cterms : ℕ → X → ℝ → ℂ := fun n x w ↦ ∑ j ∈ Finset.range (n + 1),
    ((|w| : ℝ) : ℂ) * hyperbolicSaddleTerm (n - j) f (g j) w * terms j x w
  have htri : ∀ (N : ℕ) (x : X) (w : ℝ), ∑ n ∈ Finset.range N, cterms n x w =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range (N - j),
        ((|w| : ℝ) : ℂ) * hyperbolicSaddleTerm k f (g j) w * terms j x w := by
    intro N x w; dsimp only [cterms]; induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
      have hcongr : ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range (n + 1 - j),
            ((|w| : ℝ) : ℂ) * hyperbolicSaddleTerm k f (g j) w * terms j x w =
          ∑ j ∈ Finset.range n, ((∑ k ∈ Finset.range (n - j),
              ((|w| : ℝ) : ℂ) * hyperbolicSaddleTerm k f (g j) w * terms j x w) +
              ((|w| : ℝ) : ℂ) * hyperbolicSaddleTerm (n - j) f (g j) w * terms j x w) :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [show n + 1 - j = (n - j) + 1 by have := Finset.mem_range.mp hj; omega,
            Finset.sum_range_succ]
      rw [hcongr, Finset.sum_add_distrib]
      simp only [Nat.sub_self, Nat.add_sub_cancel_left, Finset.range_one, Finset.sum_singleton]
      ring
  refine ⟨cterms, ⟨fun n x ↦ ?_, fun N ↦ ?_⟩, fun x w hw ↦ ?_⟩
  · refine isHomogeneous1D_sum (Finset.range (n + 1)) fun j hj ↦ ?_
    rw [show (0 : ℝ) - n = -(j : ℝ) - ((n - j : ℕ) : ℝ) by
      rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]; ring]
    exact (hexp_j j).1 (n - j) x
  · have hrem_a : IsSmoothSymbol1D ((0 : ℝ) - N) (coupledSaddleIntegral (f : ℝ → ℂ) χ γ
          (fun x ξ ↦ a x ξ - ∑ j ∈ Finset.range N, terms j x ξ)) :=
      isSmoothSymbol1D_coupledSaddleIntegral f hχ hcs hsub γ (ha.2 N) fun x ξ hξ ↦
        (hsmooth x ξ hξ).sub (ContDiffAt.sum fun j _ ↦ (ha.1 j x).contDiffAt hξ)
    have hrem_t : IsSmoothSymbol1D ((0 : ℝ) - N) (fun x w ↦ ∑ j ∈ Finset.range N,
          (coupledSaddleIntegral (f : ℝ → ℂ) χ γ (terms j) x w - ∑ k ∈ Finset.range (N - j),
            ((|w| : ℝ) : ℂ) * hyperbolicSaddleTerm k f (g j) w * terms j x w)) :=
      isSmoothSymbol1D_sum (Finset.range N) fun j hj ↦ by
        convert (hexp_j j).2 (N - j) using 1; rw [Nat.cast_sub (Finset.mem_range.mp hj).le]; ring
    refine (hrem_a.add hrem_t).congr_ne_zero fun x w hw ↦ ?_
    have hlin : coupledSaddleIntegral (f : ℝ → ℂ) χ γ a x w -
          ∑ j ∈ Finset.range N, coupledSaddleIntegral (f : ℝ → ℂ) χ γ (terms j) x w =
        coupledSaddleIntegral (f : ℝ → ℂ) χ γ
          (fun y ξ ↦ a y ξ - ∑ j ∈ Finset.range N, terms j y ξ) x w := by
      have ha_c : ∀ y ξ, ξ ≠ 0 → ContinuousAt (a y) ξ := fun y ξ hξ ↦ (hsmooth y ξ hξ).continuousAt
      have ht_c : ∀ j y ξ, ξ ≠ 0 → ContinuousAt (terms j y) ξ :=
        fun j y ξ hξ ↦ ((ha.1 j y).contDiffAt hξ).continuousAt
      have hr_c : ∀ y ξ, ξ ≠ 0 → ContinuousAt (fun η ↦ a y η -
            ∑ j ∈ Finset.range N, terms j y η) ξ := fun y ξ hξ ↦
        (ha_c y ξ hξ).sub ((ContDiffAt.sum fun j _ ↦ (ha.1 j y).contDiffAt hξ).continuousAt)
      rw [coupledSaddleIntegral_eq_fourier_v f hχ hcs hsub γ a ha_c x hw,
        coupledSaddleIntegral_eq_fourier_v f hχ hcs hsub γ
          (fun y ξ ↦ a y ξ - ∑ j ∈ Finset.range N, terms j y ξ) hr_c x hw]
      have hint_j : ∀ j, Integrable (fun ζ : ℝ ↦ (𝓕⁻ (f : ℝ → ℂ) ζ) * χ (2 * Real.pi * ζ / w) *
          (((1 + 2 * Real.pi * ζ / w) ^ γ : ℝ) : ℂ) * terms j x (w + 2 * Real.pi * ζ)) volume :=
        fun j ↦ integrable_fourierInv_mul_cutoff f hχ hcs hsub γ (ht_c j x) hw
      have hint_a := integrable_fourierInv_mul_cutoff f hχ hcs hsub γ (ha_c x) hw
      have htsum_int : ∀ s : Finset ℕ,
          Integrable (fun ζ : ℝ ↦ ∑ j ∈ s, (𝓕⁻ (f : ℝ → ℂ) ζ) * χ (2 * Real.pi * ζ / w) *
            (((1 + 2 * Real.pi * ζ / w) ^ γ : ℝ) : ℂ) * terms j x (w + 2 * Real.pi * ζ)) volume ∧
          ∑ j ∈ s, coupledSaddleIntegral (f : ℝ → ℂ) χ γ (terms j) x w =
            ((2 * Real.pi : ℝ) : ℂ) * ∫ ζ : ℝ, ∑ j ∈ s,
              (𝓕⁻ (f : ℝ → ℂ) ζ) * χ (2 * Real.pi * ζ / w) *
                (((1 + 2 * Real.pi * ζ / w) ^ γ : ℝ) : ℂ) * terms j x (w + 2 * Real.pi * ζ) :=
        fun s ↦ Finset.induction_on s (by simp) fun j s hj ih ↦ by
          refine ⟨((hint_j j).add ih.1).congr (Eventually.of_forall fun ζ ↦ by
            simp only [Pi.add_apply, Finset.sum_insert hj]), ?_⟩
          rw [Finset.sum_insert hj, ih.2,
            coupledSaddleIntegral_eq_fourier_v f hχ hcs hsub γ (terms j) (ht_c j) x hw,
            ← mul_add, ← integral_add (hint_j j) ih.1]
          exact congrArg _ (integral_congr_ae (Eventually.of_forall fun ζ ↦ by
            simp only [Finset.sum_insert hj]))
      obtain ⟨hsum_int, hsum_eq⟩ := htsum_int (Finset.range N)
      have hint_s := hsum_int.congr (Eventually.of_forall fun ζ ↦ (Finset.mul_sum _ _ _).symm)
      rw [hsum_eq, congrArg (((2 * Real.pi : ℝ) : ℂ) * ·)
          (integral_congr_ae (Eventually.of_forall fun ζ ↦ (Finset.mul_sum _ _ _).symm)),
        ← mul_sub, ← integral_sub hint_a hint_s]
      exact congrArg _ (integral_congr_ae (Eventually.of_forall fun ζ ↦ by ring))
    change _ + _ = _; rw [← hlin, Finset.sum_sub_distrib, ← htri N x w]; ring
  · dsimp only [cterms]
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self,
      hyperbolicSaddleTerm_zero]
    have hg0 : (g 0 : ℝ → ℂ) 0 = χ 0 := by
      change χ 0 * (((1 + 0) ^ (γ - (0 : ℕ)) : ℝ) : ℂ) = χ 0; simp
    have habs : ((|w| : ℝ) : ℂ) * (((2 * Real.pi / |w|) : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, mul_div_cancel₀ _ (abs_ne_zero.mpr hw)]
    rw [hg0, ← mul_assoc, ← mul_assoc, habs]

/-- `coupledSaddleIntegral f χ γ a` is polyhomogeneous of order $0$. -/
theorem isPolyhomogeneous1D_coupledSaddleIntegral {X : Type*} (f : 𝓢(ℝ, ℂ)) {χ : ℝ → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hcs : HasCompactSupport χ) (hsub : tsupport χ ⊆ Ioo (-(2 : ℝ)⁻¹) (2⁻¹))
    (γ : ℝ) {a : X → ℝ → ℂ} (ha : IsPolyhomogeneous1D (0 : ℝ) a)
    (hsmooth : ∀ x ξ, ξ ≠ 0 → ContDiffAt ℝ ∞ (a x) ξ) :
    IsPolyhomogeneous1D (0 : ℝ) (coupledSaddleIntegral (f : ℝ → ℂ) χ γ a) :=
  let ⟨_, hexp, _⟩ := hasPolyhomogeneousExpansion_coupledSaddleIntegral f hχ hcs hsub γ
    ha.choose_spec hsmooth
  ⟨_, hexp⟩

/-- Principal symbol of `coupledSaddleIntegral f χ γ a`:
$\sigma_0(I_{\mathrm{coup}})(x, w) = 2\pi f(0) \chi(0) \sigma_0(a)(x, w)$. -/
theorem principalSymbol_coupledSaddleIntegral {X : Type*} (f : 𝓢(ℝ, ℂ)) {χ : ℝ → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hcs : HasCompactSupport χ) (hsub : tsupport χ ⊆ Ioo (-(2 : ℝ)⁻¹) (2⁻¹))
    (γ : ℝ) {a : X → ℝ → ℂ} (ha : IsPolyhomogeneous1D (0 : ℝ) a)
    (hsmooth : ∀ x ξ, ξ ≠ 0 → ContDiffAt ℝ ∞ (a x) ξ) (x : X) {w : ℝ} (hw : w ≠ 0) :
    principalSymbol (0 : ℝ) (coupledSaddleIntegral (f : ℝ → ℂ) χ γ a) x w =
      ((2 * Real.pi : ℝ) : ℂ) * f 0 * χ 0 * principalSymbol (0 : ℝ) a x w := by
  obtain ⟨cterms, hexp, h0⟩ := hasPolyhomogeneousExpansion_coupledSaddleIntegral f hχ hcs hsub γ
    ha.choose_spec hsmooth
  rw [hexp.principalSymbol_eq_of_expansion x hw, h0 x w hw,
    ha.choose_spec.principalSymbol_eq_of_expansion x hw]

end CoupledSaddleStationaryPhase

section CurvedSaddleWitnesses

/-- Quadratic phase witness $\psi(s) = s^2 / 2$ with Schwartz Gaussian $g_1$ and smooth compactly
supported cutoff $h$: $\sigma_{-1}(I_{\mathrm{curved}})(\omega) = \frac{2\pi}{|\omega|} h(0)$. -/
theorem curvedSaddleIntegral_quadratic_principal {h : ℝ → ℂ} (hh : ContDiff ℝ ∞ h)
    (hcs : HasCompactSupport h) {w : ℝ} (hw : w ≠ 0) :
    let g₁ : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num)
    principalSymbol (-1 : ℝ)
        (fun (_ : Unit) (ξ : ℝ) ↦ curvedSaddleIntegral (fun s : ℝ ↦ s ^ 2 / 2) g₁ h ξ) () w =
      (((2 * Real.pi / |w|) : ℝ) : ℂ) * h 0 := by
  intro g₁
  have hd0 : deriv (fun s : ℝ ↦ s ^ 2 / 2) 0 = 0 :=
    (by simpa [mul_comm] using (hasDerivAt_pow 2 (0 : ℝ)).div_const 2 :
      HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) (0 : ℝ) 0).deriv
  have hψ : ContDiffOn ℝ ∞ (fun s : ℝ ↦ s ^ 2 / 2) univ :=
    (((contDiff_id : ContDiff ℝ ∞ (fun s : ℝ ↦ s)).pow 2).div_const 2).contDiffOn
  have h1 := principalSymbol_curvedSaddleIntegral isOpen_univ (convex_univ.starConvex (mem_univ 0))
    hψ (by norm_num) g₁ hh hcs (subset_univ _) hw
  rw [hd0] at h1; simpa [g₁] using h1

/-- Coupled Gaussian witness for `coupledSaddleIntegral` with $a \equiv 1$. -/
theorem coupledSaddleIntegral_gaussian_principal {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hcs : HasCompactSupport χ) (hsub : tsupport χ ⊆ Ioo (-(2 : ℝ)⁻¹) (2⁻¹)) (γ : ℝ)
    {w : ℝ} (hw : w ≠ 0) :
    let g₁ : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num)
    principalSymbol (0 : ℝ)
        (coupledSaddleIntegral (g₁ : ℝ → ℂ) χ γ (fun (_ : Unit) (_ : ℝ) ↦ (1 : ℂ))) () w =
      ((2 * Real.pi : ℝ) : ℂ) * χ 0 := by
  intro g₁
  have h1p := HasPolyhomogeneousExpansion.of_isHomogeneous1D (X := Unit) (m := (0 : ℝ))
    (a := fun _ _ ↦ (1 : ℂ)) (fun _ _ _ _ _ ↦ by simp)
  have h1 : IsPolyhomogeneous1D (0 : ℝ) (fun (_ : Unit) (_ : ℝ) ↦ (1 : ℂ)) := ⟨_, h1p⟩
  rw [principalSymbol_coupledSaddleIntegral g₁ hχ hcs hsub γ h1
    (fun _ _ _ ↦ contDiffAt_const) () hw,
    h1.choose_spec.principalSymbol_eq_of_expansion () hw,
    h1.choose_spec.unique_terms h1p 0 () hw]
  simp [g₁]

end CurvedSaddleWitnesses
end Microlocal
