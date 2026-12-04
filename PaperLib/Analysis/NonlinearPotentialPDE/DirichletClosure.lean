/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.DirichletAlgebra

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Subsequence

import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic

/-!
# Nonlinear Closures and Capacity-Decomposition Pairing for `HasWeakDirichletGrad`

Nonlinear algebraic closures, Hahn total-variation estimates, and diffuse-measure pairing
identities for `HasWeakDirichletGrad` functions on open subsets of $\mathbb{R}^N$:

1. Scalar-composition chain rule, dominated $L^p$ convergence for bounded scalar multipliers,
   smooth global $C^1$ truncations (`exists_contDiff_trunc`), multiplication by bounded $C^1$
   functions with bounded gradients (`mul_contDiff_bounded`), composition with Lipschitz $C^1$
   functions vanishing at $0$ (`comp_contDiff_zero`), positive truncation above $k \ge 0$
   (`posPartAbove`), symmetric truncation (`comp_symmTrunc`), and products of bounded
   `HasWeakDirichletGrad` functions (`mul_bounded`).
2. Hahn total-variation bound from $C_c^1(\Omega)$ testing
   (`abs_sub_integral_le_of_contDiff_one`) and exact diffuse-measure pairing for bounded
   `HasWeakDirichletGrad` functions against a signed capacity decomposition
   (`signedCapacityDecomp_pairing_of_hasWeakDirichletGrad`).

## Main declarations

* `TauCeti.PDE.gradient_comp_real`: chain rule `gradient (fun y ↦ h (φ y)) x = deriv h (φ x) •
  gradient φ x` for $C^1$ maps $h : \mathbb{R} \to \mathbb{R}$ and $\varphi : \mathbb{R}^N \to
  \mathbb{R}$.
* `TauCeti.PDE.tendsto_eLpNorm_smul_zero`: dominated $L^p$ convergence to zero for uniformly
  bounded scalar multipliers $a_j \to 0$ a.e. multiplying a fixed $v \in L^p$.
* `TauCeti.PDE.exists_contDiff_trunc`: constructs a global $C^1$ truncation $\tau$ fixing
  $[-M - 1, M + 1]$ with $\tau(0) = 0$, $|\tau| \le M + 2$, and $0 \le \tau' \le 1$.
* `TauCeti.PDE.HasWeakDirichletGrad.mul_contDiff_bounded`: closure of `HasWeakDirichletGrad`
  under multiplication by globally bounded $C^1$ functions with globally bounded gradient.
* `TauCeti.PDE.HasWeakDirichletGrad.comp_contDiff_zero`: closure of `HasWeakDirichletGrad` under
  composition with Lipschitz $C^1$ functions vanishing at $0$.
* `TauCeti.PDE.HasWeakDirichletGrad.posPartAbove`: closure under positive truncation
  $(w - k)^+ = \max(w - k, 0)$ for $k \ge 0$, with gradient $\mathbf{1}_{\{w > k\}} \nabla w$.
* `TauCeti.PDE.HasWeakDirichletGrad.comp_symmTrunc`: closure under symmetric truncation
  `symmTrunc k ∘ w` for $k \ge 0$, with gradient $\mathbf{1}_{\{-k \le w \le k\}} \nabla w$.
* `TauCeti.PDE.HasWeakDirichletGrad.mul_bounded`: Leibniz-rule closure for the product of two
  bounded `HasWeakDirichletGrad` functions.
* `TauCeti.PDE.abs_sub_integral_le_of_contDiff_one`: Hahn total-variation estimate upgrading a
  uniform bound on $|\int_\Omega \varphi\,d\mu^+ - \int_\Omega \varphi\,d\mu^-|$ over
  $C_c^1(\Omega)$ test functions $|\varphi| \le 1$ to all bounded measurable functions on $\Omega$.
* `TauCeti.PDE.signedCapacityDecomp_pairing_of_hasWeakDirichletGrad`: exact diffuse-measure pairing
  identity for bounded `HasWeakDirichletGrad` functions against a signed capacity decomposition.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

/-! ### 1. Nonlinear Closures: Multiplication, Composition, and Truncation -/

section NonlinearClosures

variable {N : ℕ}

/-- Chain rule for `gradient (h ∘ φ)` when `h : ℝ → ℝ` and `φ : ℝ^N → ℝ` are `C^1`. -/
theorem gradient_comp_real {h : ℝ → ℝ} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hh : ContDiff ℝ 1 h) (hφ : ContDiff ℝ 1 φ) (x : EuclideanSpace ℝ (Fin N)) :
    gradient (fun y ↦ h (φ y)) x = deriv h (φ x) • gradient φ x := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).injective
  ext v
  simp only [gradient, LinearIsometryEquiv.apply_symm_apply, map_smul,
    smul_apply, smul_eq_mul]
  have hd := (hh.differentiable one_ne_zero (φ x)).hasDerivAt.comp_hasFDerivAt x
    (hφ.differentiable one_ne_zero x).hasFDerivAt
  change (fderiv ℝ (h ∘ φ) x) v = _
  rw [hd.fderiv]; rfl

/-- Dominated `L^p` convergence to zero for bounded scalar multipliers `a_j • v` with `a_j → 0`
almost everywhere and `v ∈ L^p`. -/
theorem tendsto_eLpNorm_smul_zero {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ} {C : ℝ} (hC : 0 ≤ C)
    {a : ℕ → α → ℝ} {v : α → E} (hv : MemLp v (ENNReal.ofReal p) μ)
    (ha_meas : ∀ j, AEStronglyMeasurable (a j) μ)
    (ha_bdd : ∀ j, ∀ᵐ x ∂μ, |a j x| ≤ C)
    (ha_lim : ∀ᵐ x ∂μ, Tendsto (fun j ↦ a j x) atTop (𝓝 0)) :
    Tendsto (fun j ↦ eLpNorm (fun x ↦ a j x • v x) (ENNReal.ofReal p) μ) atTop (𝓝 0) := by
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun j ↦ a j x • v x) atTop (𝓝 0) := by
    filter_upwards [ha_lim] with x hx
    simpa using hx.smul_const (v x)
  let Cnn : ℝ≥0 := ⟨C, hC⟩
  have hdom : ∀ᶠ j in atTop, ∀ᵐ x ∂μ,
      ‖a j x • v x - 0‖ₑ ≤ (Cnn : ℝ≥0∞) * ‖v x‖ₑ :=
    Eventually.of_forall fun j ↦ by
      filter_upwards [ha_bdd j] with x hx
      rw [sub_zero, ← ofReal_norm, ← ofReal_norm,
        show (Cnn : ℝ≥0∞) = ENNReal.ofReal C from (ENNReal.ofReal_eq_coe_nnreal hC).symm,
        ← ENNReal.ofReal_mul hC]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  simpa only [sub_zero] using TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (f := fun j x ↦ a j x • v x)
    (g := 0) ENNReal.ofReal_ne_top
    (Eventually.of_forall fun j ↦ (ha_meas j).smul hv.aestronglyMeasurable) hv hdom hlim

/-- For `M ≥ 0`, constructs a global `C^1` truncation `τ : ℝ → ℝ` with `τ 0 = 0`, `τ(t) = t` and
`deriv τ t = 1` on `[-M - 1, M + 1]`, `|τ t| ≤ M + 2`, and `0 ≤ deriv τ t ≤ 1` everywhere. -/
theorem exists_contDiff_trunc {M : ℝ} (hM : 0 ≤ M) :
    ∃ τ : ℝ → ℝ,
      ContDiff ℝ 1 τ ∧ τ 0 = 0 ∧
      (∀ t, |t| ≤ M + 1 → τ t = t) ∧
      (∀ t, |t| ≤ M + 1 → deriv τ t = 1) ∧
      (∀ t, |τ t| ≤ M + 2) ∧
      (∀ t, 0 ≤ deriv τ t ∧ deriv τ t ≤ 1) := by
  let g : ℝ → ℝ := fun s ↦
    (1 - Real.smoothTransition (s - (M + 1))) * (1 - Real.smoothTransition (-s - (M + 1)))
  have hg_cont : Continuous g :=
    (continuous_const.sub ((Real.smoothTransition.contDiff (n := 1)).continuous.comp
      (continuous_id.sub continuous_const))).mul
      (continuous_const.sub ((Real.smoothTransition.contDiff (n := 1)).continuous.comp
        (continuous_neg.sub continuous_const)))
  have hg_bounds : ∀ s, 0 ≤ g s ∧ g s ≤ 1 := fun s ↦ by
    have h1 : 0 ≤ 1 - Real.smoothTransition (s - (M + 1)) :=
      sub_nonneg.mpr (Real.smoothTransition.le_one _)
    have h2 : 0 ≤ 1 - Real.smoothTransition (-s - (M + 1)) :=
      sub_nonneg.mpr (Real.smoothTransition.le_one _)
    have h3 : 1 - Real.smoothTransition (s - (M + 1)) ≤ 1 :=
      sub_le_self _ (Real.smoothTransition.nonneg _)
    have h4 : 1 - Real.smoothTransition (-s - (M + 1)) ≤ 1 :=
      sub_le_self _ (Real.smoothTransition.nonneg _)
    exact ⟨mul_nonneg h1 h2, by nlinarith⟩
  have hg_one : ∀ s, |s| ≤ M + 1 → g s = 1 := fun s hs ↦ by
    rcases abs_le.mp hs with ⟨hl, hr⟩
    simp only [g, Real.smoothTransition.zero_of_nonpos (by linarith : s - (M + 1) ≤ 0),
      Real.smoothTransition.zero_of_nonpos (by linarith : -s - (M + 1) ≤ 0), sub_zero, mul_one]
  have hg_zero : ∀ s, M + 2 ≤ |s| → g s = 0 := fun s hs ↦ by
    rcases le_abs.mp hs with h | h
    · simp only [g, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ s - (M + 1)),
        sub_self, zero_mul]
    · simp only [g, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ -s - (M + 1)),
        sub_self, mul_zero]
  let τ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  have hderiv : ∀ t, HasDerivAt τ (g t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt
  have hτ_cd : ContDiff ℝ 1 τ :=
    contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hderiv t).differentiableAt,
      by simpa only [show deriv τ = g from funext fun t ↦ (hderiv t).deriv] using hg_cont⟩
  refine ⟨τ, hτ_cd, intervalIntegral.integral_same, fun t ht ↦ ?_,
    fun t ht ↦ (hderiv t).deriv.trans (hg_one t ht), fun t ↦ ?_,
    fun t ↦ (hderiv t).deriv.symm ▸ hg_bounds t⟩
  · have heq : ∫ s in (0 : ℝ)..t, g s = ∫ _ in (0 : ℝ)..t, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ hg_one s ?_
      rcases abs_le.mp ht with ⟨hl, hr⟩
      rcases le_total 0 t with h0t | ht0
      · rw [Set.uIcc_of_le h0t] at hs
        exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · rw [Set.uIcc_of_ge ht0] at hs
        exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simpa [τ] using heq
  · rcases le_total 0 t with h0t | ht0
    · have hnn : 0 ≤ τ t := intervalIntegral.integral_nonneg h0t fun s _ ↦ (hg_bounds s).1
      rw [abs_of_nonneg hnn]
      by_cases htm : t ≤ M + 2
      · calc ∫ s in (0 : ℝ)..t, g s ≤ ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
              intervalIntegral.integral_mono_on h0t (hg_cont.intervalIntegrable 0 t)
                intervalIntegrable_const fun s _ ↦ (hg_bounds s).2
          _ = t := by simp
          _ ≤ M + 2 := htm
      · push Not at htm
        have hsplit : ∫ s in (0 : ℝ)..t, g s =
            (∫ s in (0 : ℝ)..(M + 2), g s) + ∫ s in (M + 2)..t, g s :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hg_cont.intervalIntegrable 0 (M + 2)) (hg_cont.intervalIntegrable (M + 2) t)).symm
        have htail : ∫ s in (M + 2)..t, g s = 0 := by
          rw [← intervalIntegral.integral_zero (a := M + 2) (b := t)]
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [Set.uIcc_of_le htm.le] at hs
          exact hg_zero s (by rw [abs_of_nonneg (by linarith [hs.1])]; exact hs.1)
        have hhead : ∫ s in (0 : ℝ)..(M + 2), g s ≤ M + 2 := by
          calc ∫ s in (0 : ℝ)..(M + 2), g s ≤ ∫ _ in (0 : ℝ)..(M + 2), (1 : ℝ) :=
                intervalIntegral.integral_mono_on (by linarith)
                  (hg_cont.intervalIntegrable 0 (M + 2)) intervalIntegrable_const
                  fun s _ ↦ (hg_bounds s).2
            _ = M + 2 := by simp
        change ∫ s in (0 : ℝ)..t, g s ≤ M + 2
        linarith
    · have hrev : τ t = -∫ s in t..(0 : ℝ), g s := intervalIntegral.integral_symm t 0
      have hnn : 0 ≤ ∫ s in t..(0 : ℝ), g s :=
        intervalIntegral.integral_nonneg ht0 fun s _ ↦ (hg_bounds s).1
      rw [hrev, abs_neg, abs_of_nonneg hnn]
      by_cases htm : -(M + 2) ≤ t
      · calc ∫ s in t..(0 : ℝ), g s ≤ ∫ _ in t..(0 : ℝ), (1 : ℝ) :=
              intervalIntegral.integral_mono_on ht0 (hg_cont.intervalIntegrable t 0)
                intervalIntegrable_const fun s _ ↦ (hg_bounds s).2
          _ = -t := by simp
          _ ≤ M + 2 := by linarith
      · push Not at htm
        have hsplit : ∫ s in t..(0 : ℝ), g s =
            (∫ s in t..(-(M + 2)), g s) + ∫ s in (-(M + 2))..(0 : ℝ), g s :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hg_cont.intervalIntegrable t (-(M + 2)))
            (hg_cont.intervalIntegrable (-(M + 2)) 0)).symm
        have htail : ∫ s in t..(-(M + 2)), g s = 0 := by
          rw [← intervalIntegral.integral_zero (a := t) (b := -(M + 2))]
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [Set.uIcc_of_le htm.le] at hs
          exact hg_zero s (by rw [abs_of_nonpos (by linarith [hs.2])]; linarith [hs.2])
        have hhead : ∫ s in (-(M + 2))..(0 : ℝ), g s ≤ M + 2 := by
          calc ∫ s in (-(M + 2))..(0 : ℝ), g s ≤ ∫ _ in (-(M + 2))..(0 : ℝ), (1 : ℝ) :=
                intervalIntegral.integral_mono_on (by linarith)
                  (hg_cont.intervalIntegrable (-(M + 2)) 0) intervalIntegrable_const
                  fun s _ ↦ (hg_bounds s).2
            _ = M + 2 := by simp
        linarith

/-- Multiplication of a `HasWeakDirichletGrad` function by a globally bounded `C^1` function with
globally bounded gradient. -/
theorem HasWeakDirichletGrad.mul_contDiff_bounded {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {w : EuclideanSpace ℝ (Fin N) → ℝ} {gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hw : HasWeakDirichletGrad p Ω w gw)
    {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη : ContDiff ℝ 1 η)
    {M G : ℝ} (hM : 0 ≤ M) (hG : 0 ≤ G)
    (hηM : ∀ x, |η x| ≤ M) (hηG : ∀ x, ‖gradient η x‖ ≤ G) :
    HasWeakDirichletGrad p Ω (fun x ↦ w x * η x)
      (Ω.indicator fun x ↦ η x • gw x + w x • gradient η x) := by
  rcases hasWeakDirichletGrad_iff.mp hw with
    ⟨hw0, hw_lp, hgw_lp, _, φSeq, hφ_r, hφ_v, hφ_g, hφ_ae⟩
  set pE := ENNReal.ofReal p
  have hpE_ge : (1 : ℝ≥0∞) ≤ pE := ENNReal.one_le_ofReal.mpr hp.le
  have hwη_lp : MemLp (fun x ↦ w x * η x) pE (volume.restrict Ω) :=
    (hw_lp.const_smul M).mono (hw_lp.aestronglyMeasurable.mul hη.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM]
        rw [mul_comm |w x|]; exact mul_le_mul_of_nonneg_right (hηM x) (abs_nonneg _))
  have hgrad_lp : MemLp (fun x ↦ η x • gw x + w x • gradient η x) pE (volume.restrict Ω) := by
    have h1 : MemLp (fun x ↦ η x • gw x) pE (volume.restrict Ω) :=
      (hgw_lp.const_smul M).mono
        (hη.continuous.aestronglyMeasurable.smul hgw_lp.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hM]
          exact mul_le_mul_of_nonneg_right (hηM x) (norm_nonneg _))
    have h2 : MemLp (fun x ↦ w x • gradient η x) pE (volume.restrict Ω) :=
      (hw_lp.const_smul G).mono
        (hw_lp.aestronglyMeasurable.smul (hη.continuous_gradient one_ne_zero).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg hG]
          rw [mul_comm |w x|]; exact mul_le_mul_of_nonneg_right (hηG x) (abs_nonneg _))
    exact h1.add h2
  have hprod_grad : ∀ j x, gradient (fun y ↦ φSeq j y * η y) x =
      η x • gradient (φSeq j) x + φSeq j x • gradient η x := fun j x ↦ by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).injective
    ext v
    simp only [gradient, LinearIsometryEquiv.apply_symm_apply, map_add, map_smul,
      add_apply, smul_apply, smul_eq_mul]
    have hd := ((hφ_r j).1.differentiable one_ne_zero x).hasFDerivAt.mul
      (hη.differentiable one_ne_zero x).hasFDerivAt
    change (fderiv ℝ (φSeq j * η) x) v = _
    rw [hd.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  refine hasWeakDirGrad_of_approx hp
    (fun x hx ↦ by simp [hw0 x hx]) (fun x hx ↦ indicator_of_notMem hx _)
    hwη_lp (hgrad_lp.ae_eq (indicator_ae_eq_restrict hΩ.measurableSet _).symm)
    (φSeq := fun j x ↦ φSeq j x * η x)
    (fun j ↦ ⟨(hφ_r j).1.mul hη, (hφ_r j).2.1.mul_right,
      (tsupport_mul_subset_left (f := φSeq j) (g := η)).trans (hφ_r j).2.2⟩)
    (?_) (?_) (fun ν hνf hνd ↦ by
      filter_upwards [hφ_ae ν hνf hνd] with x hx
      exact hx.mul_const (η x))
  · have hM_tend : Tendsto (fun j ↦ ENNReal.ofReal M * eLpNorm (fun x ↦ φSeq j x - w x) pE
        (volume.restrict Ω)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hφ_v (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hM_tend (fun _ ↦ zero_le)
      fun j ↦ ?_
    calc eLpNorm (fun x ↦ φSeq j x * η x - w x * η x) pE (volume.restrict Ω)
        ≤ eLpNorm (M • fun x ↦ φSeq j x - w x) pE (volume.restrict Ω) :=
          eLpNorm_mono ((((hφ_r j).1.continuous.mul hη.continuous).aestronglyMeasurable).sub
            hwη_lp.aestronglyMeasurable) fun x ↦ by
              change |φSeq j x * η x - w x * η x| ≤ |M * (φSeq j x - w x)|
              rw [← sub_mul, abs_mul, abs_mul, abs_of_nonneg hM, mul_comm M]
              exact mul_le_mul_of_nonneg_left (hηM x) (abs_nonneg _)
      _ = ENNReal.ofReal M * eLpNorm (fun x ↦ φSeq j x - w x) pE (volume.restrict Ω) := by
          rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hM]
  · have hbound_tend : Tendsto (fun j ↦ ENNReal.ofReal M * eLpNorm (fun x ↦ gradient (φSeq j) x -
        gw x) pE (volume.restrict Ω) + ENNReal.ofReal G * eLpNorm (fun x ↦ φSeq j x - w x) pE
        (volume.restrict Ω)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun j ↦ ENNReal.ofReal M * eLpNorm (fun x ↦ gradient (φSeq j) x - gw x)
          pE (volume.restrict Ω)) atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.const_mul hφ_g (Or.inr ENNReal.ofReal_ne_top)
      have h2 : Tendsto (fun j ↦ ENNReal.ofReal G * eLpNorm (fun x ↦ φSeq j x - w x) pE
          (volume.restrict Ω)) atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.const_mul hφ_v (Or.inr ENNReal.ofReal_ne_top)
      simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_tend
      (fun _ ↦ zero_le) fun j ↦ ?_
    have hae : (fun x ↦ gradient (fun y ↦ φSeq j y * η y) x -
        Ω.indicator (fun x ↦ η x • gw x + w x • gradient η x) x) =ᵐ[volume.restrict Ω]
        (fun x ↦ η x • (gradient (φSeq j) x - gw x)) +
        fun x ↦ (φSeq j x - w x) • gradient η x := by
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
      rw [hprod_grad j x, indicator_of_mem hx]
      simp only [Pi.add_apply, smul_sub, sub_smul]; abel
    rw [eLpNorm_congr_ae hae]
    refine (eLpNorm_add_le hpE_ge).trans (add_le_add ?_ ?_)
    · calc eLpNorm (fun x ↦ η x • (gradient (φSeq j) x - gw x)) pE (volume.restrict Ω)
          ≤ eLpNorm (M • fun x ↦ gradient (φSeq j) x - gw x) pE (volume.restrict Ω) :=
            eLpNorm_mono (hη.continuous.aestronglyMeasurable.smul
              (((hφ_r j).1.continuous_gradient one_ne_zero).aestronglyMeasurable.sub
                hgw_lp.aestronglyMeasurable)) fun x ↦ by
              simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hM]
              exact mul_le_mul_of_nonneg_right (hηM x) (norm_nonneg _)
        _ = ENNReal.ofReal M * eLpNorm (fun x ↦ gradient (φSeq j) x - gw x) pE
              (volume.restrict Ω) := by
            rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hM]
    · calc eLpNorm (fun x ↦ (φSeq j x - w x) • gradient η x) pE (volume.restrict Ω)
          ≤ eLpNorm (G • fun x ↦ φSeq j x - w x) pE (volume.restrict Ω) :=
            eLpNorm_mono (((hφ_r j).1.continuous.aestronglyMeasurable.sub
              hw_lp.aestronglyMeasurable).smul
              (hη.continuous_gradient one_ne_zero).aestronglyMeasurable) fun x ↦ by
              simp only [Pi.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_mul,
                abs_of_nonneg hG]
              rw [mul_comm |φSeq j x - w x|]
              exact mul_le_mul_of_nonneg_right (hηG x) (abs_nonneg _)
        _ = ENNReal.ofReal G * eLpNorm (fun x ↦ φSeq j x - w x) pE (volume.restrict Ω) := by
            rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hG]

/-- Composition of a `HasWeakDirichletGrad` function with a `C^1` Lipschitz function `h : ℝ → ℝ`
vanishing at `0`. -/
theorem HasWeakDirichletGrad.comp_contDiff_zero {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {w : EuclideanSpace ℝ (Fin N) → ℝ} {gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hw : HasWeakDirichletGrad p Ω w gw)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (hh0 : h 0 = 0)
    {M : ℝ} (hM : 0 ≤ M) (hhM : ∀ t, |deriv h t| ≤ M) :
    HasWeakDirichletGrad p Ω (fun x ↦ h (w x))
      (Ω.indicator fun x ↦ deriv h (w x) • gw x) := by
  rcases hasWeakDirichletGrad_iff.mp hw with
    ⟨hw0, hw_lp, hgw_lp, _, φSeq, hφ_r, hφ_v, hφ_g, hφ_ae⟩
  set pE := ENNReal.ofReal p
  have hp0 : pE ≠ 0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp)).ne'
  have hpE_ge : (1 : ℝ≥0∞) ≤ pE := ENNReal.one_le_ofReal.mpr hp.le
  have hlip : ∀ a b : ℝ, |h a - h b| ≤ M * |a - b| := fun a b ↦ by
    simpa only [Real.norm_eq_abs] using
      convex_univ.norm_image_sub_le_of_norm_deriv_le (fun t _ ↦ hh.differentiable one_ne_zero t)
        (fun t _ ↦ by simpa only [Real.norm_eq_abs] using hhM t) (mem_univ b) (mem_univ a)
  obtain ⟨idx, hidx_mono, hidx_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm hp0 hφ_v).exists_seq_tendsto_ae
  let ψSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun j x ↦ h (φSeq (idx j) x)
  have hhw_lp : MemLp (fun x ↦ h (w x)) pE (volume.restrict Ω) :=
    (hw_lp.const_smul M).mono (hh.continuous.comp_aestronglyMeasurable hw_lp.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM]
        simpa [hh0] using hlip (w x) 0)
  have hgrad_lp : MemLp (fun x ↦ deriv h (w x) • gw x) pE (volume.restrict Ω) :=
    (hgw_lp.const_smul M).mono
      (((hh.continuous_deriv le_rfl).comp_aestronglyMeasurable
        hw_lp.aestronglyMeasurable).smul hgw_lp.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hM]
        exact mul_le_mul_of_nonneg_right (hhM (w x)) (norm_nonneg _))
  refine hasWeakDirGrad_of_approx hp
    (fun x hx ↦ by simp [hw0 x hx, hh0]) (fun x hx ↦ indicator_of_notMem hx _)
    hhw_lp (hgrad_lp.ae_eq (indicator_ae_eq_restrict hΩ.measurableSet _).symm)
    (φSeq := ψSeq)
    (fun j ↦ ⟨hh.comp (hφ_r (idx j)).1, (hφ_r (idx j)).2.1.comp_left hh0,
      (tsupport_comp_subset hh0 (φSeq (idx j))).trans (hφ_r (idx j)).2.2⟩)
    (?_) (?_) (fun ν hνf hνd ↦ by
      filter_upwards [hφ_ae ν hνf hνd] with x hx
      exact (hh.continuous.continuousAt.tendsto).comp (hx.comp hidx_mono.tendsto_atTop))
  · have hM_tend : Tendsto (fun j ↦ ENNReal.ofReal M * eLpNorm (fun x ↦ φSeq (idx j) x - w x) pE
        (volume.restrict Ω)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (hφ_v.comp hidx_mono.tendsto_atTop)
        (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hM_tend (fun _ ↦ zero_le)
      fun j ↦ ?_
    calc eLpNorm (fun x ↦ ψSeq j x - h (w x)) pE (volume.restrict Ω)
        ≤ eLpNorm (M • fun x ↦ φSeq (idx j) x - w x) pE (volume.restrict Ω) :=
          eLpNorm_mono ((hh.continuous.comp (hφ_r (idx j)).1.continuous).aestronglyMeasurable.sub
            hhw_lp.aestronglyMeasurable) fun x ↦ by
              change |h (φSeq (idx j) x) - h (w x)| ≤ |M * (φSeq (idx j) x - w x)|
              rw [abs_mul, abs_of_nonneg hM]; exact hlip _ _
      _ = ENNReal.ofReal M * eLpNorm (fun x ↦ φSeq (idx j) x - w x) pE (volume.restrict Ω) := by
          rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hM]
  · have hterm1 : Tendsto (fun j ↦ ENNReal.ofReal M * eLpNorm (fun x ↦
        gradient (φSeq (idx j)) x - gw x) pE (volume.restrict Ω)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (hφ_g.comp hidx_mono.tendsto_atTop)
        (Or.inr ENNReal.ofReal_ne_top)
    have hterm2 : Tendsto (fun j ↦ eLpNorm (fun x ↦
        (deriv h (φSeq (idx j) x) - deriv h (w x)) • gw x) pE (volume.restrict Ω)) atTop (𝓝 0) :=
      tendsto_eLpNorm_smul_zero (by positivity : 0 ≤ 2 * M) hgw_lp
        (fun j ↦ ((hh.continuous_deriv le_rfl).comp
          (hφ_r (idx j)).1.continuous).aestronglyMeasurable.sub
          ((hh.continuous_deriv le_rfl).comp_aestronglyMeasurable hw_lp.aestronglyMeasurable))
        (fun j ↦ Eventually.of_forall fun x ↦ by
          linarith [abs_sub (deriv h (φSeq (idx j) x)) (deriv h (w x)),
            hhM (φSeq (idx j) x), hhM (w x)])
        (by
          filter_upwards [hidx_ae] with x hx
          simpa using ((hh.continuous_deriv le_rfl).continuousAt.tendsto.comp hx).sub
            (tendsto_const_nhds (x := deriv h (w x))))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hterm1.add hterm2) (fun _ ↦ zero_le) fun j ↦ ?_
    have hae : (fun x ↦ gradient (ψSeq j) x - Ω.indicator (fun x ↦ deriv h (w x) • gw x) x)
        =ᵐ[volume.restrict Ω]
        (fun x ↦ deriv h (φSeq (idx j) x) • (gradient (φSeq (idx j)) x - gw x)) +
        fun x ↦ (deriv h (φSeq (idx j) x) - deriv h (w x)) • gw x := by
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
      rw [gradient_comp_real hh (hφ_r (idx j)).1 x, indicator_of_mem hx]
      simp only [Pi.add_apply, smul_sub, sub_smul]; abel
    rw [eLpNorm_congr_ae hae]
    refine (eLpNorm_add_le hpE_ge).trans (add_le_add ?_ le_rfl)
    calc eLpNorm (fun x ↦ deriv h (φSeq (idx j) x) • (gradient (φSeq (idx j)) x - gw x))
            pE (volume.restrict Ω)
        ≤ eLpNorm (M • fun x ↦ gradient (φSeq (idx j)) x - gw x) pE (volume.restrict Ω) :=
          eLpNorm_mono (((hh.continuous_deriv le_rfl).comp
            (hφ_r (idx j)).1.continuous).aestronglyMeasurable.smul
            (((hφ_r (idx j)).1.continuous_gradient one_ne_zero).aestronglyMeasurable.sub
              hgw_lp.aestronglyMeasurable)) fun x ↦ by
            simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hM]
            exact mul_le_mul_of_nonneg_right (hhM _) (norm_nonneg _)
      _ = ENNReal.ofReal M * eLpNorm (fun x ↦ gradient (φSeq (idx j)) x - gw x) pE
            (volume.restrict Ω) := by
          rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hM]

/-- Positive truncation `(w - k)⁺ = max (w - k) 0` above any level `k ≥ 0` preserves
`HasWeakDirichletGrad` with weak gradient `1_{w > k} • gw`. -/
theorem HasWeakDirichletGrad.posPartAbove {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {k : ℝ} (hk : 0 ≤ k)
    {w : EuclideanSpace ℝ (Fin N) → ℝ} {gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hw : HasWeakDirichletGrad p Ω w gw) :
    HasWeakDirichletGrad p Ω (fun x ↦ max (w x - k) 0)
      (Ω.indicator fun x ↦ if k < w x then gw x else 0) := by
  rcases hasWeakDirichletGrad_iff.mp hw with ⟨hw0, hw_lp, hgw_lp, _, _⟩
  set pE := ENNReal.ofReal p
  let g : ℕ → ℝ → ℝ := fun n s ↦ Real.smoothTransition (((n : ℝ) + 1) * (s - k))
  let h : ℕ → ℝ → ℝ := fun n t ↦ ∫ s in (0 : ℝ)..t, g n s
  have hg_cont : ∀ n, Continuous (g n) := fun n ↦
    (Real.smoothTransition.contDiff (n := 1)).continuous.comp
      (continuous_const.mul (continuous_id.sub continuous_const))
  have hh_deriv : ∀ n t, HasDerivAt (h n) (g n t) t := fun n t ↦
    intervalIntegral.integral_hasDerivAt_right ((hg_cont n).intervalIntegrable 0 t)
      ((hg_cont n).stronglyMeasurableAtFilter volume (𝓝 t)) (hg_cont n).continuousAt
  have hh_cd : ∀ n, ContDiff ℝ 1 (h n) := fun n ↦
    contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hh_deriv n t).differentiableAt,
      by simpa only [show deriv (h n) = g n from funext fun t ↦ (hh_deriv n t).deriv] using
        hg_cont n⟩
  have hh_deriv_le : ∀ n t, |deriv (h n) t| ≤ 1 := fun n t ↦ by
    rw [(hh_deriv n t).deriv, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hh_approx : ∀ n t, |h n t - max (t - k) 0| ≤ 1 / ((n : ℝ) + 1) := fun n t ↦ by
    by_cases htk : t ≤ k
    · have hzero : h n t = 0 := by
        have heq : ∫ s in (0 : ℝ)..t, g n s = ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          have hsk : s ≤ k := by
            rcases le_total 0 t with h0t | ht0
            · rw [Set.uIcc_of_le h0t] at hs; linarith [hs.2]
            · rw [Set.uIcc_of_ge ht0] at hs; linarith [hs.2]
          exact Real.smoothTransition.zero_of_nonpos
            (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hsk))
        simpa [h] using heq
      rw [hzero, max_eq_right (sub_nonpos.mpr htk), sub_self, abs_zero]
      positivity
    · push Not at htk
      have h0k : ∫ s in (0 : ℝ)..k, g n s = 0 := by
        have heq : ∫ s in (0 : ℝ)..k, g n s = ∫ _ in (0 : ℝ)..k, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [Set.uIcc_of_le hk] at hs
          exact Real.smoothTransition.zero_of_nonpos
            (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hs.2))
        simpa using heq
      have hkt : h n t = ∫ s in k..t, g n s := by
        have hsp := intervalIntegral.integral_add_adjacent_intervals
          ((hg_cont n).intervalIntegrable (μ := volume) 0 k)
          ((hg_cont n).intervalIntegrable (μ := volume) k t)
        change (∫ s in (0 : ℝ)..t, g n s) = _
        linarith
      have hle : h n t ≤ t - k := by
        rw [hkt]
        calc ∫ s in k..t, g n s ≤ ∫ _ in k..t, (1 : ℝ) :=
              intervalIntegral.integral_mono_on htk.le ((hg_cont n).intervalIntegrable k t)
                intervalIntegrable_const fun _ _ ↦ Real.smoothTransition.le_one _
          _ = t - k := by simp
      have hge : t - k - 1 / ((n : ℝ) + 1) ≤ h n t := by
        rw [hkt]
        by_cases hsmall : t ≤ k + 1 / ((n : ℝ) + 1)
        · have hnn : 0 ≤ ∫ s in k..t, g n s :=
            intervalIntegral.integral_nonneg htk.le fun _ _ ↦ Real.smoothTransition.nonneg _
          linarith
        · push Not at hsmall
          set m := k + 1 / ((n : ℝ) + 1)
          have hsp := (intervalIntegral.integral_add_adjacent_intervals
            ((hg_cont n).intervalIntegrable (μ := volume) k m)
            ((hg_cont n).intervalIntegrable (μ := volume) m t)).symm
          have hnn1 : 0 ≤ ∫ s in k..m, g n s :=
            intervalIntegral.integral_nonneg (le_add_of_nonneg_right (by positivity)) fun _ _ ↦
              Real.smoothTransition.nonneg _
          have hone : ∫ s in m..t, g n s = t - m := by
            have heq : ∫ s in m..t, g n s = ∫ _ in m..t, (1 : ℝ) := by
              refine intervalIntegral.integral_congr fun s hs ↦ ?_
              rw [Set.uIcc_of_le hsmall.le] at hs
              refine Real.smoothTransition.one_of_one_le ?_
              have h1 : 1 / ((n : ℝ) + 1) ≤ s - k := by linarith [hs.1]
              have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
              calc (1 : ℝ) = ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) := by field_simp [hpos.ne']
                _ ≤ ((n : ℝ) + 1) * (s - k) := mul_le_mul_of_nonneg_left h1 hpos.le
            simpa using heq
          linarith
      rw [max_eq_left (sub_nonneg.mpr htk.le), abs_le]
      exact ⟨by linarith, by linarith⟩
  have hg_tend : ∀ t : ℝ, Tendsto (fun n ↦ g n t) atTop (𝓝 (if k < t then (1 : ℝ) else 0)) := by
    intro t
    by_cases htk : k < t
    · simp only [htk, ↓reduceIte]
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / (t - k))
      refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
      symm; refine Real.smoothTransition.one_of_one_le ?_
      have hpos : 0 < t - k := sub_pos.mpr htk
      have hle : 1 / (t - k) ≤ (n : ℝ) + 1 := by
        have : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      calc (1 : ℝ) = (1 / (t - k)) * (t - k) := by field_simp [hpos.ne']
        _ ≤ ((n : ℝ) + 1) * (t - k) := mul_le_mul_of_nonneg_right hle hpos.le
    · simp only [htk, ↓reduceIte]
      refine tendsto_const_nhds.congr fun n ↦ ?_
      symm; exact Real.smoothTransition.zero_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (le_of_not_gt htk)))
  have hw_n : ∀ n, HasWeakDirichletGrad p Ω (fun x ↦ h n (w x))
      (Ω.indicator fun x ↦ deriv (h n) (w x) • gw x) := fun n ↦
    hw.comp_contDiff_zero hp hΩ (hh_cd n) intervalIntegral.integral_same zero_le_one
      (hh_deriv_le n)
  have hpos_lp : MemLp (fun x ↦ max (w x - k) 0) pE (volume.restrict Ω) :=
    hw_lp.mono ((hw_lp.aestronglyMeasurable.sub aestronglyMeasurable_const).sup
      aestronglyMeasurable_const) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right (w x - k) 0)]
        exact max_le (by linarith [le_abs_self (w x)]) (abs_nonneg _))
  have hind_meas : AEStronglyMeasurable (fun x ↦ if k < w x then (1 : ℝ) else 0)
      (volume.restrict Ω) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ (hg_cont n).comp_aestronglyMeasurable hw_lp.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ hg_tend (w x))
  have hgrad_lp : MemLp (fun x ↦ if k < w x then gw x else 0) pE (volume.restrict Ω) := by
    have hmeas : AEStronglyMeasurable (fun x ↦ if k < w x then gw x else 0)
        (volume.restrict Ω) := by
      have hind : (fun x ↦ if k < w x then gw x else 0) =
          (fun x ↦ (if k < w x then (1 : ℝ) else 0) • gw x) :=
        funext fun x ↦ by split_ifs <;> simp
      rw [hind]
      exact hind_meas.smul hgw_lp.aestronglyMeasurable
    exact hgw_lp.mono hmeas (Eventually.of_forall fun x ↦ by split_ifs <;> simp)
  have hval_tend : Tendsto (fun n ↦ eLpNorm (fun x ↦ h n (w x) - max (w x - k) 0) pE
      (volume.restrict Ω)) atTop (𝓝 0) := by
    have hvol_fin : volume Ω ≠ (∞ : ℝ≥0∞) := hΩb.measure_lt_top.ne
    have hconst_tend : Tendsto (fun n : ℕ ↦ (volume.restrict Ω Set.univ) ^ p⁻¹ *
        ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.continuousAt (x := 0)).tendsto.comp
            tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using ENNReal.Tendsto.const_mul h1
        (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by positivity)
          (by simpa [Measure.restrict_apply_univ] using hvol_fin)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconst_tend
      (fun _ ↦ zero_le) fun n ↦ ?_
    refine (eLpNorm_le_of_ae_bound (((hh_cd n).continuous.comp_aestronglyMeasurable
      hw_lp.aestronglyMeasurable).sub hpos_lp.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ hh_approx n (w x))).trans ?_
    simp [pE, ENNReal.toReal_ofReal (zero_lt_one.trans hp).le, one_div]
  have hgrad_tend : Tendsto (fun n ↦ eLpNorm (fun x ↦
      Ω.indicator (fun x ↦ deriv (h n) (w x) • gw x) x -
      (if k < w x then gw x else 0)) pE (volume.restrict Ω)) atTop (𝓝 0) := by
    have hcongr : ∀ n, eLpNorm (fun x ↦ Ω.indicator (fun x ↦ deriv (h n) (w x) • gw x) x -
        (if k < w x then gw x else 0)) pE (volume.restrict Ω) =
        eLpNorm (fun x ↦ (g n (w x) - (if k < w x then (1 : ℝ) else 0)) • gw x) pE
          (volume.restrict Ω) := fun n ↦ eLpNorm_congr_ae (by
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
      rw [indicator_of_mem hx, (hh_deriv n (w x)).deriv, sub_smul]
      split_ifs <;> simp)
    simp_rw [hcongr]
    exact tendsto_eLpNorm_smul_zero zero_le_two hgw_lp
      (fun n ↦ ((hg_cont n).comp_aestronglyMeasurable hw_lp.aestronglyMeasurable).sub hind_meas)
      (fun n ↦ Eventually.of_forall fun x ↦ by
        have h1 := Real.smoothTransition.nonneg (((n : ℝ) + 1) * (w x - k))
        have h2 := Real.smoothTransition.le_one (((n : ℝ) + 1) * (w x - k))
        split_ifs <;> rw [abs_le] <;> constructor <;> linarith)
      (Eventually.of_forall fun x ↦ by
        simpa using (hg_tend (w x)).sub (tendsto_const_nhds (x := if k < w x then (1 : ℝ) else 0)))
  exact HasWeakDirichletGrad.of_tendsto_ae hp hΩ hΩb hw_n
    (fun x hx ↦ by simp [hw0 x hx, max_eq_right (neg_nonpos.mpr hk)])
    hpos_lp hgrad_lp hval_tend hgrad_tend fun ν _ _ ↦ Eventually.of_forall fun x ↦ by
      have hsub : Tendsto (fun n ↦ h n (w x) - max (w x - k) 0) atTop (𝓝 0) :=
        squeeze_zero_norm (fun n ↦ hh_approx n (w x)) tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using hsub.add (tendsto_const_nhds (x := max (w x - k) 0))

/-- Symmetric truncation `symmTrunc k ∘ w` preserves `HasWeakDirichletGrad` with weak gradient
`1_{-k ≤ w ≤ k} • gw` on `Ω`. -/
theorem HasWeakDirichletGrad.comp_symmTrunc {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {k : ℝ} (hk : 0 ≤ k)
    {w : EuclideanSpace ℝ (Fin N) → ℝ} {gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hw : HasWeakDirichletGrad p Ω w gw) :
    HasWeakDirichletGrad p Ω (fun x ↦ symmTrunc k (w x))
      (Ω.indicator fun x ↦ if -k ≤ w x ∧ w x ≤ k then gw x else 0) := by
  have h1 := hw.posPartAbove hp hΩ hΩb hk
  have h2 := (hw.neg hp hΩ).posPartAbove hp hΩ hΩb hk
  have hcomb := (hw.sub hp hΩ h1).add' hp hΩ h2
  have hfun : (w - fun x ↦ max (w x - k) 0) + (fun x ↦ max ((-w) x - k) 0) =
      fun x ↦ symmTrunc k (w x) := funext fun x ↦ by
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, symmTrunc_def]
    rcases le_total (w x) k with hwk | hkw
    · rw [max_eq_right (sub_nonpos.mpr hwk), sub_zero, min_eq_right hwk]
      rcases le_total (-k) (w x) with hmk | hwm
      · rw [max_eq_right (by linarith : -w x - k ≤ 0), add_zero, max_eq_right hmk]
      · rw [max_eq_left (by linarith : 0 ≤ -w x - k), max_eq_left hwm]; ring
    · rw [max_eq_left (sub_nonneg.mpr hkw), max_eq_right (by linarith : -w x - k ≤ 0),
        min_eq_left hkw, max_eq_right (by linarith)]; ring
  rw [hfun] at hcomb
  refine hcomb.congr_grad hp hΩ ?_
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  simp only [indicator_of_mem hx, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  by_cases hgt : k < w x
  · have hn1 : ¬(-k ≤ w x ∧ w x ≤ k) := fun h ↦ not_lt_of_ge h.2 hgt
    have hn2 : ¬(k < -w x) := by linarith
    simp [hgt, hn1, hn2]
  · by_cases hlt : k < -w x
    · have hn1 : ¬(-k ≤ w x ∧ w x ≤ k) := fun h ↦ not_lt_of_ge h.1 (by linarith)
      simp [hgt, hlt, hn1]
    · have hmem : -k ≤ w x ∧ w x ≤ k := ⟨by linarith, le_of_not_gt hgt⟩
      simp [hgt, hlt, hmem]

/-- Product of two bounded `HasWeakDirichletGrad` functions is `HasWeakDirichletGrad` with the
Leibniz product gradient on `Ω`. -/
theorem HasWeakDirichletGrad.mul_bounded {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {w₁ w₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    {gw₁ gw₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (h₁ : HasWeakDirichletGrad p Ω w₁ gw₁) (h₂ : HasWeakDirichletGrad p Ω w₂ gw₂)
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hb₁ : ∀ x, |w₁ x| ≤ M₁) (hb₂ : ∀ x, |w₂ x| ≤ M₂) :
    HasWeakDirichletGrad p Ω (fun x ↦ w₁ x * w₂ x)
      (Ω.indicator fun x ↦ w₂ x • gw₁ x + w₁ x • gw₂ x) := by
  rcases hasWeakDirichletGrad_iff.mp h₁ with
    ⟨hw10, hw1_lp, hgw1_lp, _, φSeq, hφ_r, hφ_v, hφ_g, hφ_ae⟩
  rcases hasWeakDirichletGrad_iff.mp h₂ with ⟨_, hw2_lp, hgw2_lp, _, _⟩
  set pE := ENNReal.ofReal p
  have hp0 : pE ≠ 0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp)).ne'
  have hpE_ge : (1 : ℝ≥0∞) ≤ pE := ENNReal.one_le_ofReal.mpr hp.le
  obtain ⟨τ, hτ_cd, hτ0, hτ_id, hτ_d1, hτ_bdd, hτ_dbdd⟩ := exists_contDiff_trunc hM₁
  have hτ_lip : ∀ a b : ℝ, |τ a - τ b| ≤ |a - b| := fun a b ↦ by
    have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun t _ ↦ hτ_cd.differentiable one_ne_zero t)
      (fun t _ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hτ_dbdd t).1]; exact (hτ_dbdd t).2)
      (mem_univ b) (mem_univ a)
    simpa only [Real.norm_eq_abs, one_mul] using h
  obtain ⟨idx, hidx_mono, hidx_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm hp0 hφ_v).exists_seq_tendsto_ae
  let η : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun j x ↦ τ (φSeq (idx j) x)
  have hη_hw : ∀ j, HasWeakDirichletGrad p Ω (fun x ↦ w₂ x * η j x)
      (Ω.indicator fun x ↦ η j x • gw₂ x + w₂ x • gradient (η j) x) := fun j ↦ by
    have hcs : HasCompactSupport (gradient (φSeq (idx j))) :=
      ((hφ_r (idx j)).2.1.fderiv ℝ).comp_left (map_zero _)
    obtain ⟨G, hG⟩ := ((hφ_r (idx j)).1.continuous_gradient
      one_ne_zero).bounded_above_of_compact_support hcs
    exact h₂.mul_contDiff_bounded hp hΩ (hτ_cd.comp (hφ_r (idx j)).1)
      (by linarith) (le_max_right G 0) (fun x ↦ hτ_bdd _) fun x ↦ by
        rw [gradient_comp_real hτ_cd (hφ_r (idx j)).1 x, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (hτ_dbdd _).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hτ_dbdd _).2).trans
          ((hG x).trans (le_max_left G 0))
  have hprod_lp : MemLp (fun x ↦ w₁ x * w₂ x) pE (volume.restrict Ω) :=
    (hw1_lp.const_smul M₂).mono (hw1_lp.aestronglyMeasurable.mul hw2_lp.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM₂]
        rw [mul_comm M₂]; exact mul_le_mul_of_nonneg_left (hb₂ x) (abs_nonneg _))
  have hgrad_lp : MemLp (fun x ↦ w₂ x • gw₁ x + w₁ x • gw₂ x) pE (volume.restrict Ω) := by
    have ha : MemLp (fun x ↦ w₂ x • gw₁ x) pE (volume.restrict Ω) :=
      (hgw1_lp.const_smul M₂).mono
        (hw2_lp.aestronglyMeasurable.smul hgw1_lp.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hM₂]
          exact mul_le_mul_of_nonneg_right (hb₂ x) (norm_nonneg _))
    have hb : MemLp (fun x ↦ w₁ x • gw₂ x) pE (volume.restrict Ω) :=
      (hgw2_lp.const_smul M₁).mono
        (hw1_lp.aestronglyMeasurable.smul hgw2_lp.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hM₁]
          exact mul_le_mul_of_nonneg_right (hb₁ x) (norm_nonneg _))
    exact ha.add hb
  have hval_tend : Tendsto (fun j ↦ eLpNorm (fun x ↦ w₂ x * η j x - w₁ x * w₂ x) pE
      (volume.restrict Ω)) atTop (𝓝 0) := by
    have hM2_tend : Tendsto (fun j ↦ ENNReal.ofReal M₂ * eLpNorm (fun x ↦ φSeq (idx j) x - w₁ x)
        pE (volume.restrict Ω)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (hφ_v.comp hidx_mono.tendsto_atTop)
        (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hM2_tend (fun _ ↦ zero_le)
      fun j ↦ ?_
    calc eLpNorm (fun x ↦ w₂ x * η j x - w₁ x * w₂ x) pE (volume.restrict Ω)
        ≤ eLpNorm (M₂ • fun x ↦ φSeq (idx j) x - w₁ x) pE (volume.restrict Ω) :=
          eLpNorm_mono ((hw2_lp.aestronglyMeasurable.mul
            (hτ_cd.continuous.comp (hφ_r (idx j)).1.continuous).aestronglyMeasurable).sub
            hprod_lp.aestronglyMeasurable) fun x ↦ by
              change |w₂ x * τ (φSeq (idx j) x) - w₁ x * w₂ x| ≤ |M₂ * (φSeq (idx j) x - w₁ x)|
              have hτw : τ (w₁ x) = w₁ x := hτ_id (w₁ x) ((hb₁ x).trans (by linarith))
              rw [show w₂ x * τ (φSeq (idx j) x) - w₁ x * w₂ x =
                w₂ x * (τ (φSeq (idx j) x) - τ (w₁ x)) by rw [hτw]; ring,
                abs_mul, abs_mul, abs_of_nonneg hM₂]
              exact mul_le_mul (hb₂ x) (hτ_lip _ _) (abs_nonneg _) hM₂
      _ = ENNReal.ofReal M₂ * eLpNorm (fun x ↦ φSeq (idx j) x - w₁ x) pE (volume.restrict Ω) := by
          rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hM₂]
  have hgrad_tend : Tendsto (fun j ↦ eLpNorm (fun x ↦
      Ω.indicator (fun x ↦ η j x • gw₂ x + w₂ x • gradient (η j) x) x -
      (w₂ x • gw₁ x + w₁ x • gw₂ x)) pE (volume.restrict Ω)) atTop (𝓝 0) := by
    have hA : Tendsto (fun j ↦ eLpNorm (fun x ↦ (η j x - w₁ x) • gw₂ x) pE
        (volume.restrict Ω)) atTop (𝓝 0) :=
      tendsto_eLpNorm_smul_zero (by positivity : 0 ≤ 2 * M₁ + 2) hgw2_lp
        (fun j ↦ ((hτ_cd.continuous.comp
          (hφ_r (idx j)).1.continuous).aestronglyMeasurable).sub hw1_lp.aestronglyMeasurable)
        (fun j ↦ Eventually.of_forall fun x ↦ by
          linarith [abs_sub (η j x) (w₁ x), hτ_bdd (φSeq (idx j) x), hb₁ x])
        (by
          filter_upwards [hidx_ae] with x hx
          have hτw : τ (w₁ x) = w₁ x := hτ_id (w₁ x) ((hb₁ x).trans (by linarith))
          simpa [hτw] using (hτ_cd.continuous.continuousAt.tendsto.comp hx).sub
            (tendsto_const_nhds (x := τ (w₁ x))))
    have hB1 : Tendsto (fun j ↦ ENNReal.ofReal M₂ * eLpNorm (fun x ↦
        gradient (φSeq (idx j)) x - gw₁ x) pE (volume.restrict Ω)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (hφ_g.comp hidx_mono.tendsto_atTop)
        (Or.inr ENNReal.ofReal_ne_top)
    have hB2 : Tendsto (fun j ↦ eLpNorm (fun x ↦
        (w₂ x * (deriv τ (φSeq (idx j) x) - 1)) • gw₁ x) pE (volume.restrict Ω)) atTop (𝓝 0) :=
      tendsto_eLpNorm_smul_zero (by positivity : 0 ≤ 2 * M₂) hgw1_lp
        (fun j ↦ hw2_lp.aestronglyMeasurable.mul
          (((hτ_cd.continuous_deriv le_rfl).comp
            (hφ_r (idx j)).1.continuous).aestronglyMeasurable.sub aestronglyMeasurable_const))
        (fun j ↦ Eventually.of_forall fun x ↦ by
          rw [abs_mul]
          have hd := hτ_dbdd (φSeq (idx j) x)
          have hsub : |deriv τ (φSeq (idx j) x) - 1| ≤ 2 :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          exact (mul_le_mul (hb₂ x) hsub (abs_nonneg _) hM₂).trans_eq (mul_comm _ _))
        (by
          filter_upwards [hidx_ae] with x hx
          have hd1 : deriv τ (w₁ x) = 1 := hτ_d1 (w₁ x) ((hb₁ x).trans (by linarith))
          simpa [hd1] using (tendsto_const_nhds (x := w₂ x)).mul
            (((hτ_cd.continuous_deriv le_rfl).continuousAt.tendsto.comp hx).sub
              (tendsto_const_nhds (x := (1 : ℝ)))))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hA.add (hB1.add hB2)) (fun _ ↦ zero_le) fun j ↦ ?_
    have hae : (fun x ↦ Ω.indicator (fun x ↦ η j x • gw₂ x + w₂ x • gradient (η j) x) x -
        (w₂ x • gw₁ x + w₁ x • gw₂ x)) =ᵐ[volume.restrict Ω]
        (fun x ↦ (η j x - w₁ x) • gw₂ x) +
        ((fun x ↦ (w₂ x * deriv τ (φSeq (idx j) x)) • (gradient (φSeq (idx j)) x - gw₁ x)) +
          fun x ↦ (w₂ x * (deriv τ (φSeq (idx j) x) - 1)) • gw₁ x) := by
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
      rw [indicator_of_mem hx, gradient_comp_real hτ_cd (hφ_r (idx j)).1 x]
      simp only [Pi.add_apply, sub_smul, smul_sub, mul_smul, one_smul]; abel
    rw [eLpNorm_congr_ae hae]
    refine (eLpNorm_add_le hpE_ge).trans (add_le_add le_rfl
      ((eLpNorm_add_le hpE_ge).trans (add_le_add ?_ le_rfl)))
    calc eLpNorm (fun x ↦ (w₂ x * deriv τ (φSeq (idx j) x)) •
            (gradient (φSeq (idx j)) x - gw₁ x)) pE (volume.restrict Ω)
        ≤ eLpNorm (M₂ • fun x ↦ gradient (φSeq (idx j)) x - gw₁ x) pE (volume.restrict Ω) :=
          eLpNorm_mono ((hw2_lp.aestronglyMeasurable.mul
            ((hτ_cd.continuous_deriv le_rfl).comp
              (hφ_r (idx j)).1.continuous).aestronglyMeasurable).smul
            (((hφ_r (idx j)).1.continuous_gradient one_ne_zero).aestronglyMeasurable.sub
              hgw1_lp.aestronglyMeasurable)) fun x ↦ by
            simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM₂]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            have hd := hτ_dbdd (φSeq (idx j) x)
            rw [abs_of_nonneg hd.1]
            exact (mul_le_of_le_one_right (abs_nonneg _) hd.2).trans (hb₂ x)
      _ = ENNReal.ofReal M₂ * eLpNorm (fun x ↦ gradient (φSeq (idx j)) x - gw₁ x) pE
            (volume.restrict Ω) := by
          rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hM₂]
  refine HasWeakDirichletGrad.of_tendsto_ae hp hΩ hΩb hη_hw
    (fun x hx ↦ by simp [hw10 x hx]) hprod_lp hgrad_lp hval_tend hgrad_tend fun ν hνf hνd ↦ ?_
  filter_upwards [hφ_ae ν hνf hνd] with x hx
  have hτw : τ (w₁ x) = w₁ x := hτ_id (w₁ x) ((hb₁ x).trans (by linarith))
  have h1 : Tendsto (fun j ↦ η j x) atTop (𝓝 (w₁ x)) := by
    simpa only [Function.comp_def, hτw] using
      hτ_cd.continuous.continuousAt.tendsto.comp (hx.comp hidx_mono.tendsto_atTop)
  simpa [mul_comm] using (tendsto_const_nhds (x := w₂ x)).mul h1

end NonlinearClosures

/-! ### 2. Hahn Total-Variation Bound and Capacity-Decomposition Pairing -/

section HahnAndPairing

variable {N : ℕ}

/-- Monotone-difference integral bound: if `μ₂ ≤ μ₁` on measurable subsets of `S` and `|ψ| ≤ B`,
then `|∫_S ψ dμ₁ - ∫_S ψ dμ₂| ≤ B * (μ₁(S) - μ₂(S))`. -/
private theorem abs_sub_setIntegral_le_of_le {α : Type*} [MeasurableSpace α]
    {μ₁ μ₂ : Measure α} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {S : Set α} (hSm : MeasurableSet S)
    (hle : ∀ t, MeasurableSet t → t ⊆ S → μ₂ t ≤ μ₁ t)
    {ψ : α → ℝ} {B : ℝ} (hψm : Measurable ψ) (hψB : ∀ x, |ψ x| ≤ B) :
    |(∫ x in S, ψ x ∂μ₁) - (∫ x in S, ψ x ∂μ₂)| ≤ B * ((μ₁ S).toReal - (μ₂ S).toReal) := by
  have hle_res : μ₂.restrict S ≤ μ₁.restrict S := Measure.le_iff.mpr fun t ht ↦ by
    rw [Measure.restrict_apply ht, Measure.restrict_apply ht]
    exact hle (t ∩ S) (ht.inter hSm) inter_subset_right
  have hψ1 : Integrable ψ (μ₁.restrict S) := Integrable.of_bound hψm.aestronglyMeasurable B
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hψB x)
  have hψ2 : Integrable ψ (μ₂.restrict S) := Integrable.of_bound hψm.aestronglyMeasurable B
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hψB x)
  have hmono_nonneg : ∀ {f : α → ℝ}, Integrable f (μ₁.restrict S) → Integrable f (μ₂.restrict S) →
      (∀ x, 0 ≤ f x) → ∫ x in S, f x ∂μ₂ ≤ ∫ x in S, f x ∂μ₁ := fun hf1 hf2 hnn ↦ by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hf2.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hf1.aestronglyMeasurable]
    exact ENNReal.toReal_mono
      (((hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn)).mp hf1.2).ne)
      (lintegral_mono' hle_res le_rfl)
  have hplus := hmono_nonneg (f := fun x ↦ B - ψ x)
    ((integrable_const B).sub hψ1) ((integrable_const B).sub hψ2)
    fun x ↦ by linarith [(abs_le.mp (hψB x)).2]
  have hminus := hmono_nonneg (f := fun x ↦ B + ψ x)
    ((integrable_const B).add hψ1) ((integrable_const B).add hψ2)
    fun x ↦ by linarith [(abs_le.mp (hψB x)).1]
  rw [integral_sub (integrable_const B) hψ2, integral_sub (integrable_const B) hψ1,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
    Measure.real_def, Measure.real_def] at hplus
  rw [integral_add (integrable_const B) hψ2, integral_add (integrable_const B) hψ1,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
    Measure.real_def, Measure.real_def] at hminus
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

/-- **Hahn total-variation bound from `C_c^1(Ω)` testing**: on an open set `Ω` with finite
restricted measures `μPos.restrict Ω` and `μNeg.restrict Ω`, if
`|∫_Ω φ dμPos - ∫_Ω φ dμNeg| ≤ C` for every `φ ∈ C_c^1(Ω)` with `|φ| ≤ 1`, then
`|∫_Ω ψ dμPos - ∫_Ω ψ dμNeg| ≤ B * C` for every measurable `ψ` and `B ≥ 0` with `|ψ| ≤ B`. -/
theorem abs_sub_integral_le_of_contDiff_one {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {μPos μNeg : Measure (EuclideanSpace ℝ (Fin N))}
    [IsFiniteMeasure (μPos.restrict Ω)] [IsFiniteMeasure (μNeg.restrict Ω)] {C : ℝ}
    (htest : ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω → (∀ x, |φ x| ≤ 1) →
      |(∫ x in Ω, φ x ∂μPos) - (∫ x in Ω, φ x ∂μNeg)| ≤ C) :
    ∀ {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {B : ℝ},
      Measurable ψ → 0 ≤ B → (∀ x, |ψ x| ≤ B) →
      |(∫ x in Ω, ψ x ∂μPos) - (∫ x in Ω, ψ x ∂μNeg)| ≤ B * C := by
  set μP := μPos.restrict Ω
  set μN := μNeg.restrict Ω
  set μTot := μP + μN
  obtain ⟨P, hPm, hP_ge, hPc_ge⟩ := MeasureTheory.hahn_decomposition μP μN
  have hTV_le : ((μP P).toReal - (μN P).toReal) + ((μN Pᶜ).toReal - (μP Pᶜ).toReal) ≤ C := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε4 : ENNReal.ofReal (ε / 4) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hPΩ_m : MeasurableSet (P ∩ Ω) := hPm.inter hΩ.measurableSet
    have hPcΩ_m : MeasurableSet (Pᶜ ∩ Ω) := hPm.compl.inter hΩ.measurableSet
    obtain ⟨K₁, hK₁_sub, hK₁_c, hK₁_lt⟩ :=
      hPΩ_m.exists_isCompact_sdiff_lt (measure_ne_top μTot (P ∩ Ω)) hε4
    obtain ⟨K₂, hK₂_sub, hK₂_c, hK₂_lt⟩ :=
      hPcΩ_m.exists_isCompact_sdiff_lt (measure_ne_top μTot (Pᶜ ∩ Ω)) hε4
    have hdisj : Disjoint K₁ K₂ :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ (hK₂_sub hx2).1 (hK₁_sub hx1).1
    obtain ⟨U₁, U₂, hU₁o, hU₂o, hK₁U₁, hK₂U₂, hUdisj⟩ :=
      normal_separation hK₁_c.isClosed hK₂_c.isClosed hdisj
    obtain ⟨χ₁, hχ₁_cd, hχ₁_rng, hχ₁_one, hχ₁_cs, hχ₁_ts⟩ :=
      hK₁_c.exists_contDiff_cutoff (hU₁o.inter hΩ)
        (subset_inter hK₁U₁ (hK₁_sub.trans inter_subset_right))
    obtain ⟨χ₂, hχ₂_cd, hχ₂_rng, hχ₂_one, hχ₂_cs, hχ₂_ts⟩ :=
      hK₂_c.exists_contDiff_cutoff (hU₂o.inter hΩ)
        (subset_inter hK₂U₂ (hK₂_sub.trans inter_subset_right))
    let φ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ χ₁ x - χ₂ x
    have hφ_cd : ContDiff ℝ 1 φ := (hχ₁_cd.sub hχ₂_cd).of_le (by simp)
    have hφ_cs : HasCompactSupport φ := hχ₁_cs.sub hχ₂_cs
    have hφ_ts : tsupport φ ⊆ Ω :=
      (tsupport_sub χ₁ χ₂).trans (union_subset (hχ₁_ts.trans inter_subset_right)
        (hχ₂_ts.trans inter_subset_right))
    have hφ_bdd : ∀ x, |φ x| ≤ 1 := fun x ↦ by
      have h1 := hχ₁_rng (mem_range_self x)
      have h2 := hχ₂_rng (mem_range_self x)
      rw [abs_le]; exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    have hφ_K₁ : ∀ x ∈ K₁, φ x = 1 := fun x hx ↦ by
      have h1 : χ₁ x = 1 := interior_subset (hχ₁_one hx)
      have h2 : χ₂ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
        Set.disjoint_left.mp hUdisj (hK₁U₁ hx) (hχ₂_ts hmem).1
      simp [φ, h1, h2]
    have hφ_K₂ : ∀ x ∈ K₂, φ x = -1 := fun x hx ↦ by
      have h2 : χ₂ x = 1 := interior_subset (hχ₂_one hx)
      have h1 : χ₁ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
        Set.disjoint_left.mp hUdisj (hχ₁_ts hmem).1 (hK₂U₂ hx)
      simp [φ, h1, h2]
    let sgn : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun x ↦ P.indicator (fun _ ↦ (1 : ℝ)) x - Pᶜ.indicator (fun _ ↦ (1 : ℝ)) x
    have hsgn_P : ∀ x ∈ P, sgn x = 1 := fun x hx ↦ by
      simp [sgn, indicator_of_mem hx, indicator_of_notMem (show x ∉ Pᶜ from fun h ↦ h hx)]
    have hsgn_Pc : ∀ x ∉ P, sgn x = -1 := fun x hx ↦ by
      simp [sgn, indicator_of_notMem hx, indicator_of_mem (show x ∈ Pᶜ from hx)]
    have hsgn_abs : ∀ x, |sgn x| ≤ 1 := fun x ↦ by
      by_cases hx : x ∈ P
      · rw [hsgn_P x hx]; norm_num
      · rw [hsgn_Pc x hx]; norm_num
    have hsgn_meas : Measurable sgn :=
      (measurable_const.indicator hPm).sub (measurable_const.indicator hPm.compl)
    have hφ_intP : Integrable φ μP := Integrable.of_bound hφ_cd.continuous.aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hφ_bdd x)
    have hφ_intN : Integrable φ μN := Integrable.of_bound hφ_cd.continuous.aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hφ_bdd x)
    have hsgn_intP : Integrable sgn μP := Integrable.of_bound hsgn_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hsgn_abs x)
    have hsgn_intN : Integrable sgn μN := Integrable.of_bound hsgn_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hsgn_abs x)
    have hsgn_eq : (∫ x, sgn x ∂μP) - (∫ x, sgn x ∂μN) =
        ((μP P).toReal - (μN P).toReal) + ((μN Pᶜ).toReal - (μP Pᶜ).toReal) := by
      have hsplit : ∀ (ν : Measure (EuclideanSpace ℝ (Fin N))) [IsFiniteMeasure ν],
          ∫ x, sgn x ∂ν = (ν P).toReal - (ν Pᶜ).toReal := fun ν _ ↦ by
        rw [← integral_add_compl hPm (Integrable.of_bound hsgn_meas.aestronglyMeasurable 1
          (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hsgn_abs x))]
        have h1 : ∫ x in P, sgn x ∂ν = (ν P).toReal := by
          rw [setIntegral_congr_fun hPm hsgn_P, setIntegral_const,
            smul_eq_mul, mul_one, Measure.real_def]
        have h2 : ∫ x in Pᶜ, sgn x ∂ν = -(ν Pᶜ).toReal := by
          rw [setIntegral_congr_fun hPm.compl fun x hx ↦ hsgn_Pc x hx,
            setIntegral_const, smul_eq_mul, mul_neg_one, Measure.real_def]
        rw [h1, h2, sub_eq_add_neg]
      rw [hsplit μP, hsplit μN]; ring
    set E := ((P ∩ Ω) \ K₁) ∪ ((Pᶜ ∩ Ω) \ K₂)
    have hE_lt : (μTot E).toReal < ε / 2 := by
      have h1 : μTot E ≤ μTot ((P ∩ Ω) \ K₁) + μTot ((Pᶜ ∩ Ω) \ K₂) := measure_union_le _ _
      have h2 : μTot ((P ∩ Ω) \ K₁) + μTot ((Pᶜ ∩ Ω) \ K₂) <
          ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) := ENNReal.add_lt_add hK₁_lt hK₂_lt
      have hlt : μTot E < ENNReal.ofReal (ε / 2) := by
        refine h1.trans_lt (h2.trans_eq ?_)
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
      exact (ENNReal.toReal_lt_toReal (measure_ne_top μTot E) ENNReal.ofReal_ne_top).mpr hlt
        |>.trans_eq (ENNReal.toReal_ofReal (by positivity))
    have hdiff_bound : ∀ (ν : Measure (EuclideanSpace ℝ (Fin N))), ν = μP ∨ ν = μN →
        Integrable sgn ν → Integrable φ ν →
        |∫ x, (sgn x - φ x) ∂ν| ≤ 2 * (ν E).toReal := fun ν hν hsgn_i hφ_i ↦ by
      have hν_fin : IsFiniteMeasure ν := by rcases hν with rfl | rfl <;> infer_instance
      have hsub_eq : ∫ x, (sgn x - φ x) ∂ν = ∫ x in E, (sgn x - φ x) ∂ν := by
        symm
        refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
        have hΩ_ae : ∀ᵐ x ∂ν, x ∈ Ω := by
          rcases hν with rfl | rfl <;> exact ae_restrict_mem hΩ.measurableSet
        filter_upwards [hΩ_ae] with x hxΩ hxE
        by_cases hxP : x ∈ P
        · have hxK₁ : x ∈ K₁ := by
            by_contra hnot
            exact hxE (Or.inl ⟨⟨hxP, hxΩ⟩, hnot⟩)
          rw [hsgn_P x hxP, hφ_K₁ x hxK₁, sub_self]
        · have hxK₂ : x ∈ K₂ := by
            by_contra hnot
            exact hxE (Or.inr ⟨⟨hxP, hxΩ⟩, hnot⟩)
          rw [hsgn_Pc x hxP, hφ_K₂ x hxK₂, sub_self]
      rw [hsub_eq, ← Real.norm_eq_abs]
      calc ‖∫ x in E, (sgn x - φ x) ∂ν‖
          ≤ ∫ x in E, ‖sgn x - φ x‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in E, (2 : ℝ) ∂ν := by
            refine integral_mono (hsgn_i.sub hφ_i).integrableOn.norm (integrable_const 2) fun x ↦ ?_
            rw [Real.norm_eq_abs]
            linarith [abs_sub (sgn x) (φ x), hsgn_abs x, hφ_bdd x]
        _ = 2 * (ν E).toReal := by rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
    have hP_diff := hdiff_bound μP (Or.inl rfl) hsgn_intP hφ_intP
    have hN_diff := hdiff_bound μN (Or.inr rfl) hsgn_intN hφ_intN
    have hadd_meas : (μP E).toReal + (μN E).toReal = (μTot E).toReal := by
      rw [← ENNReal.toReal_add (measure_ne_top μP E) (measure_ne_top μN E)]; rfl
    have htest_φ := htest φ hφ_cd hφ_cs hφ_ts hφ_bdd
    have hdiff_id : ((∫ x, sgn x ∂μP) - (∫ x, sgn x ∂μN)) -
        ((∫ x, φ x ∂μP) - (∫ x, φ x ∂μN)) =
        (∫ x, (sgn x - φ x) ∂μP) - (∫ x, (sgn x - φ x) ∂μN) := by
      rw [integral_sub hsgn_intP hφ_intP, integral_sub hsgn_intN hφ_intN]; ring
    have hbound : |((∫ x, sgn x ∂μP) - (∫ x, sgn x ∂μN)) -
        ((∫ x, φ x ∂μP) - (∫ x, φ x ∂μN))| ≤ 2 * (μTot E).toReal := by
      rw [hdiff_id]
      calc |(∫ x, (sgn x - φ x) ∂μP) - (∫ x, (sgn x - φ x) ∂μN)|
          ≤ |∫ x, (sgn x - φ x) ∂μP| + |∫ x, (sgn x - φ x) ∂μN| := abs_sub _ _
        _ ≤ 2 * (μP E).toReal + 2 * (μN E).toReal := add_le_add hP_diff hN_diff
        _ = 2 * (μTot E).toReal := by linarith
    have hle1 : (∫ x, φ x ∂μP) - (∫ x, φ x ∂μN) ≤ C := (le_abs_self _).trans htest_φ
    have hle2 : ((∫ x, sgn x ∂μP) - (∫ x, sgn x ∂μN)) -
        ((∫ x, φ x ∂μP) - (∫ x, φ x ∂μN)) ≤ 2 * (μTot E).toReal := (le_abs_self _).trans hbound
    linarith [hsgn_eq, hE_lt]
  intro ψ B hψm hB hψB
  have hψ_intP : Integrable ψ μP := Integrable.of_bound hψm.aestronglyMeasurable B
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hψB x)
  have hψ_intN : Integrable ψ μN := Integrable.of_bound hψm.aestronglyMeasurable B
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hψB x)
  have h1 := abs_sub_setIntegral_le_of_le hPm hP_ge hψm hψB
  have h2 : |(∫ x in Pᶜ, ψ x ∂μP) - (∫ x in Pᶜ, ψ x ∂μN)| ≤
      B * ((μN Pᶜ).toReal - (μP Pᶜ).toReal) := by
    rw [abs_sub_comm]
    exact abs_sub_setIntegral_le_of_le hPm.compl hPc_ge hψm hψB
  rw [← integral_add_compl hPm hψ_intP, ← integral_add_compl hPm hψ_intN,
    show ((∫ x in P, ψ x ∂μP) + ∫ x in Pᶜ, ψ x ∂μP) -
      ((∫ x in P, ψ x ∂μN) + ∫ x in Pᶜ, ψ x ∂μN) =
      ((∫ x in P, ψ x ∂μP) - ∫ x in P, ψ x ∂μN) +
      ((∫ x in Pᶜ, ψ x ∂μP) - ∫ x in Pᶜ, ψ x ∂μN) by ring]
  calc |((∫ x in P, ψ x ∂μP) - ∫ x in P, ψ x ∂μN) +
          ((∫ x in Pᶜ, ψ x ∂μP) - ∫ x in Pᶜ, ψ x ∂μN)|
      ≤ |(∫ x in P, ψ x ∂μP) - ∫ x in P, ψ x ∂μN| +
        |(∫ x in Pᶜ, ψ x ∂μP) - ∫ x in Pᶜ, ψ x ∂μN| := abs_add_le _ _
    _ ≤ B * ((μP P).toReal - (μN P).toReal) + B * ((μN Pᶜ).toReal - (μP Pᶜ).toReal) :=
        add_le_add h1 h2
    _ = B * (((μP P).toReal - (μN P).toReal) + ((μN Pᶜ).toReal - (μP Pᶜ).toReal)) := by ring
    _ ≤ B * C := mul_le_mul_of_nonneg_left hTV_le hB

/-- Exact diffuse-measure pairing identity for every bounded `HasWeakDirichletGrad` function `w`
against a signed capacity decomposition `(μ₀⁺ - μ₀⁻) = f - div g`. -/
theorem signedCapacityDecomp_pairing_of_hasWeakDirichletGrad {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {μ₀Pos μ₀Neg μsPos μsNeg : Measure (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hd : IsSignedCapacityDecomp p Ω μ₀Pos μ₀Neg μsPos μsNeg f g)
    {w : EuclideanSpace ℝ (Fin N) → ℝ} {gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hw : HasWeakDirichletGrad p Ω w gw) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x, |w x| ≤ M) :
    (∫ x in Ω, w x ∂μ₀Pos) - (∫ x in Ω, w x ∂μ₀Neg) =
      (∫ x in Ω, f x * w x ∂volume) + ∫ x in Ω, ⟪gw x, g x⟫_ℝ ∂volume := by
  rcases isSignedCapacityDecomp_iff.mp hd with
    ⟨hμ0P_fin, hμ0N_fin, _, _, hμ0P_dif, hμ0N_dif, _, _, _, hf_int, hg_lp, hrep⟩
  rcases hasWeakDirichletGrad_iff.mp hw with
    ⟨_, hw_lp, hgw_lp, _, φSeq, hφ_r, hφ_v, hφ_g, hφ_ae⟩
  set pE := ENNReal.ofReal p
  have hp0 : pE ≠ 0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp)).ne'
  have hpE_ge : (1 : ℝ≥0∞) ≤ pE := ENNReal.one_le_ofReal.mpr hp.le
  obtain ⟨τ, hτ_cd, hτ0, hτ_id, hτ_d1, hτ_bdd, hτ_dbdd⟩ := exists_contDiff_trunc hM
  obtain ⟨idx, hidx_mono, hidx_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm hp0 hφ_v).exists_seq_tendsto_ae
  let ψ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun j x ↦ τ (φSeq (idx j) x)
  have hψ_reg : ∀ j, ContDiff ℝ 1 (ψ j) ∧ HasCompactSupport (ψ j) ∧ tsupport (ψ j) ⊆ Ω :=
    fun j ↦ ⟨hτ_cd.comp (hφ_r (idx j)).1, (hφ_r (idx j)).2.1.comp_left hτ0,
      (tsupport_comp_subset hτ0 (φSeq (idx j))).trans (hφ_r (idx j)).2.2⟩
  have hψ_rep : ∀ j, (∫ x in Ω, ψ j x ∂μ₀Pos) - (∫ x in Ω, ψ j x ∂μ₀Neg) =
      (∫ x in Ω, f x * ψ j x ∂volume) + ∫ x in Ω, ⟪gradient (ψ j) x, g x⟫_ℝ ∂volume := fun j ↦ by
    have h := hrep (ψ j) (hψ_reg j).1 (hψ_reg j).2.1 (hψ_reg j).2.2
    simpa only [gradient, InnerProductSpace.toDual_symm_apply] using h
  have hψ_tend_μ : ∀ (ν : Measure (EuclideanSpace ℝ (Fin N))), IsFiniteMeasure (ν.restrict Ω) →
      IsPCapDiffuseOn p Ω ν →
      Tendsto (fun j ↦ ∫ x in Ω, ψ j x ∂ν) atTop (𝓝 (∫ x in Ω, w x ∂ν)) := fun ν hνf hνd ↦ by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M + 2)
      (fun j ↦ (hψ_reg j).1.continuous.aestronglyMeasurable) (integrable_const (M + 2))
      (fun j ↦ Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hτ_bdd _) ?_
    filter_upwards [hφ_ae ν hνf hνd] with x hx
    have hτw : τ (w x) = w x := hτ_id (w x) ((hb x).trans (by linarith))
    simpa only [Function.comp_def, hτw] using
      hτ_cd.continuous.continuousAt.tendsto.comp (hx.comp hidx_mono.tendsto_atTop)
  have hLHS : Tendsto (fun j ↦ (∫ x in Ω, ψ j x ∂μ₀Pos) - (∫ x in Ω, ψ j x ∂μ₀Neg)) atTop
      (𝓝 ((∫ x in Ω, w x ∂μ₀Pos) - (∫ x in Ω, w x ∂μ₀Neg))) :=
    (hψ_tend_μ μ₀Pos hμ0P_fin hμ0P_dif).sub (hψ_tend_μ μ₀Neg hμ0N_fin hμ0N_dif)
  have hRHS1 : Tendsto (fun j ↦ ∫ x in Ω, f x * ψ j x ∂volume) atTop
      (𝓝 (∫ x in Ω, f x * w x ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (M + 2) * |f x|)
      (fun j ↦ hf_int.aestronglyMeasurable.mul (hψ_reg j).1.continuous.aestronglyMeasurable)
      (hf_int.norm.const_mul (M + 2))
      (fun j ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm (M + 2)]
        exact mul_le_mul_of_nonneg_left (hτ_bdd _) (abs_nonneg _)) ?_
    filter_upwards [hidx_ae] with x hx
    have hτw : τ (w x) = w x := hτ_id (w x) ((hb x).trans (by linarith))
    simpa [hτw] using (tendsto_const_nhds (x := f x)).mul
      (hτ_cd.continuous.continuousAt.tendsto.comp hx)
  have hgrad_tend : Tendsto (fun j ↦ eLpNorm (fun x ↦ gradient (ψ j) x - gw x) pE
      (volume.restrict Ω)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j ↦ eLpNorm (fun x ↦ gradient (φSeq (idx j)) x - gw x) pE
        (volume.restrict Ω)) atTop (𝓝 0) := hφ_g.comp hidx_mono.tendsto_atTop
    have h2 : Tendsto (fun j ↦ eLpNorm (fun x ↦ (deriv τ (φSeq (idx j) x) - 1) • gw x) pE
        (volume.restrict Ω)) atTop (𝓝 0) :=
      tendsto_eLpNorm_smul_zero zero_le_two hgw_lp
        (fun j ↦ ((hτ_cd.continuous_deriv le_rfl).comp
          (hφ_r (idx j)).1.continuous).aestronglyMeasurable.sub aestronglyMeasurable_const)
        (fun j ↦ Eventually.of_forall fun x ↦ by
          have hd := hτ_dbdd (φSeq (idx j) x)
          exact abs_le.mpr ⟨by linarith, by linarith⟩)
        (by
          filter_upwards [hidx_ae] with x hx
          have hd1 : deriv τ (w x) = 1 := hτ_d1 (w x) ((hb x).trans (by linarith))
          simpa [hd1] using ((hτ_cd.continuous_deriv le_rfl).continuousAt.tendsto.comp hx).sub
            (tendsto_const_nhds (x := (1 : ℝ))))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h1.add h2) (fun _ ↦ zero_le) fun j ↦ ?_
    have hsplit : (fun x ↦ gradient (ψ j) x - gw x) =
        (fun x ↦ deriv τ (φSeq (idx j) x) • (gradient (φSeq (idx j)) x - gw x)) +
        fun x ↦ (deriv τ (φSeq (idx j) x) - 1) • gw x := funext fun x ↦ by
      rw [gradient_comp_real hτ_cd (hφ_r (idx j)).1 x]
      simp only [Pi.add_apply, smul_sub, sub_smul, one_smul]; abel
    rw [hsplit]
    refine (eLpNorm_add_le hpE_ge).trans (add_le_add ?_ le_rfl)
    exact eLpNorm_mono (((hτ_cd.continuous_deriv le_rfl).comp
      (hφ_r (idx j)).1.continuous).aestronglyMeasurable.smul
      (((hφ_r (idx j)).1.continuous_gradient one_ne_zero).aestronglyMeasurable.sub
        hgw_lp.aestronglyMeasurable)) fun x ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hτ_dbdd _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hτ_dbdd _).2
  have hRHS2 : Tendsto (fun j ↦ ∫ x in Ω, ⟪gradient (ψ j) x, g x⟫_ℝ ∂volume) atTop
      (𝓝 (∫ x in Ω, ⟪gw x, g x⟫_ℝ ∂volume)) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    have hto0 : Tendsto (fun j ↦ (eLpNorm (fun x ↦ gradient (ψ j) x - gw x) pE
        (volume.restrict Ω)).toReal *
        (eLpNorm g (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
      simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hgrad_tend).mul_const _
    obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hto0) ε hε
    refine ⟨J, fun j hj ↦ ?_⟩
    have hgψ_lp : MemLp (gradient (ψ j)) pE (volume.restrict Ω) :=
      (((hψ_reg j).1.continuous_gradient one_ne_zero).memLp_of_hasCompactSupport
        (((hψ_reg j).2.1.fderiv ℝ).comp_left (map_zero _))).restrict Ω
    rw [Real.dist_eq, ← integral_sub (integrable_inner_of_memLp hp hgψ_lp hg_lp)
      (integrable_inner_of_memLp hp hgw_lp hg_lp)]
    have hsub : (fun x ↦ ⟪gradient (ψ j) x, g x⟫_ℝ - ⟪gw x, g x⟫_ℝ) =
        fun x ↦ ⟪gradient (ψ j) x - gw x, g x⟫_ℝ := funext fun x ↦ by rw [inner_sub_left]
    rw [hsub]
    refine (abs_integral_inner_le_eLpNorm_mul hp (hgψ_lp.sub hgw_lp) hg_lp).trans_lt ?_
    have hlt := hJ j hj
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg)] at hlt
  exact tendsto_nhds_unique hLHS ((hRHS1.add hRHS2).congr fun j ↦ (hψ_rep j).symm)

end HahnAndPairing

end TauCeti.PDE
