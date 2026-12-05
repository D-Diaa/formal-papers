module

public import PaperLib.Analysis.RotationalWaterWaves.CriticalSlaving

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Single-Wave Critical Center-Manifold Reduction and Basic Slice Bounds

This module develops the single-wave center-manifold reduction of classical Dubreil–Jacotin
solutions $h \in C^{2,\gamma}(\overline{S})$ near a critical laminar speed $s_c$ ($I(s_c) = 1$),
building directly on the exponential energy calculus in `CriticalEnergy` and the master transverse
slaving inequality in `CriticalSlaving`.

## Main declarations

- `WaterWave.isStripHolderVorticity_of_contDiffOn`: converts $C^1([0, 1])$ vorticity into
  `IsStripHolderVorticity`.
- `WaterWave.interval_cauchy_schwarz`, `WaterWave.abs_interval_mul_le_sqrt`,
  `WaterWave.expWeight_cauchy_schwarz`, `WaterWave.abs_expWeight_mul_le_sqrt`: Cauchy–Schwarz
  inequalities on $[0, 1]$ and for the exponential weight $e^{-2\nu|q-q_0|}$.
- `WaterWave.waveAmp`, `WaterWave.waveMomentum`, `WaterWave.waveTransverseEnergy`,
  `WaterWave.waveAmpError`, `WaterWave.waveMomError`: canonical center amplitude $A(q)$, center
  momentum $P(q)$, slice transverse $H^1$ energy $E_v(q)$, and ODE remainders $E_A(q), E_P(q)$.
- `WaterWave.div_form_of_heightSolution_bdd`: exact divergence-form Dubreil–Jacotin PDE with a
  uniform bound on the horizontal flux derivative $D = \partial_q(h_q / h_p)$.
- `WaterWave.slice_v1_sq_le_Ev`: slice nonnegativity $0 \le E_v(q)$ and trace bound
  $v(q, 1)^2 \le M_H^3 E_v(q)$.
- `WaterWave.single_wave_derivs_and_cont`: exact center ODEs $m_0 A' = P + E_A$ and
  $P' = \mu A - \frac{3}{2}\beta A^2 + E_P$ with continuity of all fields.
- `WaterWave.single_wave_basic_bounds`: uniform $O(\varepsilon)$ bounds and slice control of
  $A'$, $\int_0^1 w_q^2$, and $\int_0^1 w_p^2$ by $(A, P, E_v)$.
-/

@[expose] public section

namespace WaterWave

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

/-! ### Vorticity regularity, Cauchy–Schwarz inequalities, and single-wave center variables -/

section WaveCenterVariables

/-- Every $C^1([0, 1])$ vorticity $\omega$ satisfies `IsStripHolderVorticity γ ω` for any
$\gamma \in (0, 1)$. -/
theorem isStripHolderVorticity_of_contDiffOn {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {ω : ℝ → ℝ}
    (hω : ContDiffOn ℝ 1 ω (Icc (0 : ℝ) 1)) : IsStripHolderVorticity γ ω :=
  isStripHolderVorticity_of_hasDerivWithinAt hγ₀ hγ₁
    (fun _ hp ↦ (hω.differentiableOn one_ne_zero _ hp).hasDerivWithinAt)
    (contDiffOn_zero.mp
      ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)).mp hω).2.2)

/-- Cauchy–Schwarz inequality on $[0, 1]$ for continuous functions $f, g \in C([0, 1])$. -/
theorem interval_cauchy_schwarz {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    (∫ p in (0 : ℝ)..1, f p * g p) ^ 2 ≤
      (∫ p in (0 : ℝ)..1, f p ^ 2) * (∫ p in (0 : ℝ)..1, g p ^ 2) := by
  set X := ∫ p in (0 : ℝ)..1, f p ^ 2
  set Y := ∫ p in (0 : ℝ)..1, g p ^ 2
  set Z := ∫ p in (0 : ℝ)..1, f p * g p
  have hf2 : IntervalIntegrable (fun p ↦ f p ^ 2) volume 0 1 :=
    (hf.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hg2 : IntervalIntegrable (fun p ↦ g p ^ 2) volume 0 1 :=
    (hg.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hfg : IntervalIntegrable (fun p ↦ f p * g p) volume 0 1 :=
    (hf.mul hg).intervalIntegrable_of_Icc zero_le_one
  have hY_nn : 0 ≤ Y := integral_nonneg zero_le_one fun p _ ↦ sq_nonneg (g p)
  have hquad : ∀ t : ℝ, 0 ≤ X + 2 * t * Z + t ^ 2 * Y := fun t ↦ by
    have hnn : 0 ≤ ∫ p in (0 : ℝ)..1, (f p + t * g p) ^ 2 :=
      integral_nonneg zero_le_one fun p _ ↦ sq_nonneg _
    have hexp : (∫ p in (0 : ℝ)..1, (f p + t * g p) ^ 2) = X + 2 * t * Z + t ^ 2 * Y := by
      have hcongr : EqOn (fun p ↦ (f p + t * g p) ^ 2)
          (fun p ↦ f p ^ 2 + (2 * t) * (f p * g p) + t ^ 2 * g p ^ 2) (uIcc (0 : ℝ) 1) :=
        fun p _ ↦ by ring
      rw [integral_congr hcongr,
        integral_add (hf2.add (hfg.const_mul _)) (hg2.const_mul _),
        integral_add hf2 (hfg.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  rcases hY_nn.eq_or_lt with hY0 | hYpos
  · rw [← hY0, mul_zero]
    by_contra hlt
    push Not at hlt
    have hZne : Z ≠ 0 := fun hZ ↦ by rw [hZ] at hlt; norm_num at hlt
    have hq := hquad (-(X + 1) / (2 * Z))
    rw [← hY0, mul_zero, add_zero] at hq
    have hsimp : 2 * (-(X + 1) / (2 * Z)) * Z = -(X + 1) := by field_simp [hZne]
    linarith
  · have hq := hquad (-Z / Y)
    have hsimp : 2 * (-Z / Y) * Z + (-Z / Y) ^ 2 * Y = -Z ^ 2 / Y := by
      field_simp [hYpos.ne']; ring
    have hq' : 0 ≤ X + -Z ^ 2 / Y := by linarith
    have hmul := mul_le_mul_of_nonneg_right hq' hYpos.le
    have hlhs : (X + -Z ^ 2 / Y) * Y = X * Y - Z ^ 2 := by field_simp [hYpos.ne']; ring
    linarith

/-- Square-root form of Cauchy–Schwarz on $[0, 1]$. -/
theorem abs_interval_mul_le_sqrt {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    |∫ p in (0 : ℝ)..1, f p * g p| ≤
      Real.sqrt (∫ p in (0 : ℝ)..1, f p ^ 2) * Real.sqrt (∫ p in (0 : ℝ)..1, g p ^ 2) := by
  have hX : 0 ≤ ∫ p in (0 : ℝ)..1, f p ^ 2 := integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hY : 0 ≤ ∫ p in (0 : ℝ)..1, g p ^ 2 := integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  rw [← Real.sqrt_mul hX]
  calc |∫ p in (0 : ℝ)..1, f p * g p|
      = Real.sqrt ((∫ p in (0 : ℝ)..1, f p * g p) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((∫ p in (0 : ℝ)..1, f p ^ 2) * (∫ p in (0 : ℝ)..1, g p ^ 2)) :=
        Real.sqrt_le_sqrt (interval_cauchy_schwarz hf hg)

/-- Exponentially-weighted Cauchy–Schwarz inequality on $\mathbb{R}$. -/
theorem expWeight_cauchy_schwarz {ν : ℝ} (hν : 0 < ν) (q₀ : ℝ) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf_bdd : ∃ M : ℝ, ∀ q : ℝ, |f q| ≤ M) (hg_bdd : ∃ M : ℝ, ∀ q : ℝ, |g q| ≤ M) :
    (∫ q : ℝ, expWeight ν (q - q₀) * (f q * g q)) ^ 2 ≤
      (∫ q : ℝ, expWeight ν (q - q₀) * f q ^ 2) *
        (∫ q : ℝ, expWeight ν (q - q₀) * g q ^ 2) := by
  obtain ⟨Mf, hMf⟩ := hf_bdd; obtain ⟨Mg, hMg⟩ := hg_bdd
  have hIf2 : Integrable (fun q ↦ expWeight ν (q - q₀) * f q ^ 2) :=
    integrable_expWeight_shift_mul hν q₀ (hf.pow 2) ⟨max Mf 0 ^ 2, fun q ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ((hMf q).trans (le_max_left _ _)) 2⟩
  have hIg2 : Integrable (fun q ↦ expWeight ν (q - q₀) * g q ^ 2) :=
    integrable_expWeight_shift_mul hν q₀ (hg.pow 2) ⟨max Mg 0 ^ 2, fun q ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ((hMg q).trans (le_max_left _ _)) 2⟩
  have hIfg : Integrable (fun q ↦ expWeight ν (q - q₀) * (f q * g q)) :=
    integrable_expWeight_shift_mul hν q₀ (hf.mul hg)
      ⟨max Mf 0 * max Mg 0, fun q ↦ by
        rw [abs_mul]
        exact mul_le_mul ((hMf q).trans (le_max_left _ _)) ((hMg q).trans (le_max_left _ _))
          (abs_nonneg _) (le_max_right _ _)⟩
  set X := ∫ q : ℝ, expWeight ν (q - q₀) * f q ^ 2
  set Y := ∫ q : ℝ, expWeight ν (q - q₀) * g q ^ 2
  set Z := ∫ q : ℝ, expWeight ν (q - q₀) * (f q * g q)
  have hY_nn : 0 ≤ Y := integral_nonneg fun q ↦ mul_nonneg (expWeight_nonneg _ _) (sq_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ X + 2 * t * Z + t ^ 2 * Y := fun t ↦ by
    have hnn : 0 ≤ ∫ q : ℝ, expWeight ν (q - q₀) * (f q + t * g q) ^ 2 :=
      integral_nonneg fun q ↦ mul_nonneg (expWeight_nonneg _ _) (sq_nonneg _)
    have heq : (fun q ↦ expWeight ν (q - q₀) * (f q + t * g q) ^ 2) =
        fun q ↦ expWeight ν (q - q₀) * f q ^ 2 +
          (2 * t) * (expWeight ν (q - q₀) * (f q * g q)) +
          t ^ 2 * (expWeight ν (q - q₀) * g q ^ 2) := by ext q; ring
    have hL1 : Integrable (fun q ↦ expWeight ν (q - q₀) * f q ^ 2 +
        (2 * t) * (expWeight ν (q - q₀) * (f q * g q))) := hIf2.add (hIfg.const_mul _)
    rw [heq, integral_add hL1 (hIg2.const_mul _), integral_add hIf2 (hIfg.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hnn
    linarith
  rcases hY_nn.eq_or_lt with hY0 | hYpos
  · rw [← hY0, mul_zero]
    by_contra hlt; push Not at hlt
    have hZne : Z ≠ 0 := fun hZ ↦ by rw [hZ] at hlt; norm_num at hlt
    have hq := hquad (-(X + 1) / (2 * Z))
    rw [← hY0, mul_zero, add_zero] at hq
    have hsimp : 2 * (-(X + 1) / (2 * Z)) * Z = -(X + 1) := by field_simp [hZne]
    linarith
  · have hq := hquad (-Z / Y)
    have hsimp : 2 * (-Z / Y) * Z + (-Z / Y) ^ 2 * Y = -Z ^ 2 / Y := by
      field_simp [hYpos.ne']; ring
    have hq' : 0 ≤ X + -Z ^ 2 / Y := by linarith
    have hmul := mul_le_mul_of_nonneg_right hq' hYpos.le
    have hlhs : (X + -Z ^ 2 / Y) * Y = X * Y - Z ^ 2 := by field_simp [hYpos.ne']; ring
    linarith

/-- Square-root form of the exponentially-weighted Cauchy–Schwarz inequality. -/
theorem abs_expWeight_mul_le_sqrt {ν : ℝ} (hν : 0 < ν) (q₀ : ℝ) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf_bdd : ∃ M : ℝ, ∀ q : ℝ, |f q| ≤ M) (hg_bdd : ∃ M : ℝ, ∀ q : ℝ, |g q| ≤ M) :
    |∫ q : ℝ, expWeight ν (q - q₀) * (f q * g q)| ≤
      Real.sqrt (∫ q : ℝ, expWeight ν (q - q₀) * f q ^ 2) *
        Real.sqrt (∫ q : ℝ, expWeight ν (q - q₀) * g q ^ 2) := by
  have hX : 0 ≤ ∫ q : ℝ, expWeight ν (q - q₀) * f q ^ 2 :=
    integral_nonneg fun q ↦ mul_nonneg (expWeight_nonneg _ _) (sq_nonneg _)
  rw [← Real.sqrt_mul hX]
  calc |∫ q : ℝ, expWeight ν (q - q₀) * (f q * g q)|
      = Real.sqrt ((∫ q : ℝ, expWeight ν (q - q₀) * (f q * g q)) ^ 2) :=
        (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((∫ q : ℝ, expWeight ν (q - q₀) * f q ^ 2) *
          (∫ q : ℝ, expWeight ν (q - q₀) * g q ^ 2)) :=
        Real.sqrt_le_sqrt (expWeight_cauchy_schwarz hν q₀ hf hg hf_bdd hg_bdd)

/-- Center amplitude $A(q)$ of a Dubreil–Jacotin height solution $h$ relative to $H(\cdot; s)$. -/
noncomputable def waveAmp (Ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ) (q : ℝ) : ℝ :=
  centerAmp Ω s (fun x p ↦ h x p - laminarHeightProfile Ω s p) q

/-- Definitional function formula for `waveAmp`. -/
lemma waveAmp_def (Ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ) :
    waveAmp Ω s h = centerAmp Ω s (fun x p ↦ h x p - laminarHeightProfile Ω s p) := rfl

/-- Pointwise evaluation of `waveAmp`. -/
@[simp, grind =] lemma waveAmp_apply (Ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ) (q : ℝ) :
    waveAmp Ω s h q = centerAmp Ω s (fun x p ↦ h x p - laminarHeightProfile Ω s p) q := rfl

/-- Center momentum $P(q) = \int_0^1 \psi_s(p)\frac{h_q(q, p)}{h_p(q, p)}\,dp$ of a height
solution $h$. -/
noncomputable def waveMomentum (Ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ) (q : ℝ) : ℝ :=
  centerMomentum Ω s (fun x p ↦ stripDerivQ h x p / stripDerivP h x p) q

/-- Definitional function formula for `waveMomentum`. -/
lemma waveMomentum_def (Ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ) :
    waveMomentum Ω s h = centerMomentum Ω s (fun x p ↦ stripDerivQ h x p / stripDerivP h x p) :=
  rfl

/-- Pointwise evaluation of `waveMomentum`. -/
@[simp, grind =] lemma waveMomentum_apply (Ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ) (q : ℝ) :
    waveMomentum Ω s h q =
      centerMomentum Ω s (fun x p ↦ stripDerivQ h x p / stripDerivP h x p) q := rfl

/-- Slice transverse $H^1$ energy $E_v(q)$ of a height solution $h$ relative to $H(\cdot; s)$. -/
noncomputable def waveTransverseEnergy (Ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ) (q : ℝ) : ℝ :=
  ∫ p in (0 : ℝ)..1,
    (transversePart Ω s (fun x p' ↦ h x p' - laminarHeightProfile Ω s p') q p ^ 2 /
        laminarDerivProfile Ω s p +
      (stripDerivQ h q p - centerAmp Ω s (stripDerivQ h) q * criticalMode Ω s p) ^ 2 /
        laminarDerivProfile Ω s p +
      ((stripDerivP h q p - laminarDerivProfile Ω s p) -
        waveAmp Ω s h q * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 2 /
        (laminarDerivProfile Ω s p) ^ 3)

/-- Definitional function formula for `waveTransverseEnergy`. -/
lemma waveTransverseEnergy_def (Ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ) :
    waveTransverseEnergy Ω s h = fun q ↦
      ∫ p in (0 : ℝ)..1,
        (transversePart Ω s (fun x p' ↦ h x p' - laminarHeightProfile Ω s p') q p ^ 2 /
            laminarDerivProfile Ω s p +
          (stripDerivQ h q p - centerAmp Ω s (stripDerivQ h) q * criticalMode Ω s p) ^ 2 /
            laminarDerivProfile Ω s p +
          ((stripDerivP h q p - laminarDerivProfile Ω s p) -
            waveAmp Ω s h q *
              ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 2 /
            (laminarDerivProfile Ω s p) ^ 3) := rfl

/-- Pointwise evaluation of `waveTransverseEnergy`. -/
@[simp, grind =] lemma waveTransverseEnergy_apply (Ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ) (q : ℝ) :
    waveTransverseEnergy Ω s h q =
      ∫ p in (0 : ℝ)..1,
        (transversePart Ω s (fun x p' ↦ h x p' - laminarHeightProfile Ω s p') q p ^ 2 /
            laminarDerivProfile Ω s p +
          (stripDerivQ h q p - centerAmp Ω s (stripDerivQ h) q * criticalMode Ω s p) ^ 2 /
            laminarDerivProfile Ω s p +
          ((stripDerivP h q p - laminarDerivProfile Ω s p) -
            waveAmp Ω s h q *
              ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 2 /
            (laminarDerivProfile Ω s p) ^ 3) := rfl

/-- Translation equivariance of `waveAmp`. -/
lemma waveAmp_horizShift (Ω : ℝ → ℝ) (s q₀ : ℝ) (h : ℝ → ℝ → ℝ) (q : ℝ) :
    waveAmp Ω s (horizShift q₀ h) q = waveAmp Ω s h (q + q₀) := by
  simp only [waveAmp_apply, centerAmp_apply, horizShift_apply]

/-- Reflection equivariance of `waveAmp`. -/
lemma waveAmp_horizReflect (Ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ) (q : ℝ) :
    waveAmp Ω s (horizReflect h) q = waveAmp Ω s h (-q) := by
  simp only [waveAmp_apply, centerAmp_apply, horizReflect_apply]

/-- Translation equivariance of `waveMomentum`. -/
lemma waveMomentum_horizShift (Ω : ℝ → ℝ) (s q₀ : ℝ) (h : ℝ → ℝ → ℝ) (q : ℝ) :
    waveMomentum Ω s (horizShift q₀ h) q = waveMomentum Ω s h (q + q₀) := by
  simp only [waveMomentum_apply, centerMomentum_apply, stripDerivQ_horizShift,
    stripDerivP_horizShift]

/-- Reflection oddness of `waveMomentum`. -/
lemma waveMomentum_horizReflect (Ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ) (q : ℝ) :
    waveMomentum Ω s (horizReflect h) q = -waveMomentum Ω s h (-q) := by
  simp only [waveMomentum_apply, centerMomentum_apply, stripDerivQ_horizReflect,
    stripDerivP_horizReflect]
  have heq : (fun p ↦ criticalMode Ω s p * (-stripDerivQ h (-q) p / stripDerivP h (-q) p)) =
      fun p ↦ -(criticalMode Ω s p * (stripDerivQ h (-q) p / stripDerivP h (-q) p)) := by
    ext p; ring
  rw [heq, intervalIntegral.integral_neg]

/-- Translation equivariance of `waveTransverseEnergy`. -/
lemma waveTransverseEnergy_horizShift (Ω : ℝ → ℝ) (s q₀ : ℝ) (h : ℝ → ℝ → ℝ) (q : ℝ) :
    waveTransverseEnergy Ω s (horizShift q₀ h) q = waveTransverseEnergy Ω s h (q + q₀) := by
  simp only [waveTransverseEnergy_apply, transversePart_apply, waveAmp_apply, centerAmp_apply,
    horizShift_apply, stripDerivQ_horizShift, stripDerivP_horizShift]

/-- Reflection evenness of `waveTransverseEnergy`. -/
lemma waveTransverseEnergy_horizReflect (Ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ) (q : ℝ) :
    waveTransverseEnergy Ω s (horizReflect h) q = waveTransverseEnergy Ω s h (-q) := by
  have hAq : centerAmp Ω s (stripDerivQ (horizReflect h)) q =
      -centerAmp Ω s (stripDerivQ h) (-q) := by
    simp only [centerAmp_apply, stripDerivQ_horizReflect]
    have heq : (fun p ↦ -stripDerivQ h (-q) p * criticalMode Ω s p / laminarDerivProfile Ω s p) =
        fun p ↦ -(stripDerivQ h (-q) p * criticalMode Ω s p / laminarDerivProfile Ω s p) := by
      ext p; ring
    rw [heq, intervalIntegral.integral_neg, mul_neg]
  simp only [waveTransverseEnergy_apply, transversePart_apply, waveAmp_apply, centerAmp_apply,
    horizReflect_apply, stripDerivQ_horizReflect, stripDerivP_horizReflect]
  refine integral_congr fun p _ ↦ ?_
  have hAq' : (criticalModeNorm Ω s)⁻¹ *
      (∫ p' in (0 : ℝ)..1,
        -stripDerivQ h (-q) p' * criticalMode Ω s p' / laminarDerivProfile Ω s p') =
      -((criticalModeNorm Ω s)⁻¹ *
        ∫ p' in (0 : ℝ)..1,
          stripDerivQ h (-q) p' * criticalMode Ω s p' / laminarDerivProfile Ω s p') := by
    simpa only [centerAmp_apply, stripDerivQ_horizReflect] using hAq
  rw [hAq']; ring

/-- $C^2(\overline{S})$ regularity of the perturbation $w(q, p) = h(q, p) - H(p; s)$. -/
theorem contDiffOn_sub_laminar {γ : ℝ} {ω : ℝ → ℝ} (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s) {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) h) :
    ContDiffOn ℝ 2 (Function.uncurry fun q p ↦
      h q p - laminarHeightProfile (vorticityPrimitive ω) s p) closedUnitStrip :=
  hh.memStripC2Holder.contDiffOn.sub
    ((contDiffOn_two_laminarHeightProfile hω hs).comp contDiff_snd.contDiffOn
      fun _ hz ↦ mem_closedUnitStrip_iff.mp hz)

/-- Horizontal derivative of $w(q, p) = h(q, p) - H(p; s)$ equals $h_q(q, p)$. -/
lemma stripDerivQ_sub_laminar (Ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ) (q p : ℝ) :
    stripDerivQ (fun x p' ↦ h x p' - laminarHeightProfile Ω s p') q p = stripDerivQ h q p := by
  simp only [stripDerivQ_apply, sub_eq_add_neg, deriv_add_const]

/-- Vertical derivative of $w(q, p) = h(q, p) - H(p; s)$ on $p \in [0, 1]$ equals
$h_p(q, p) - H_p(p; s)$. -/
lemma stripDerivP_sub_laminar {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) {h : ℝ → ℝ → ℝ}
    (hh : ContDiffOn ℝ 1 (Function.uncurry h) closedUnitStrip) {q p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    stripDerivP (fun x p' ↦ h x p' - laminarHeightProfile Ω s p') q p =
      stripDerivP h q p - laminarDerivProfile Ω s p := by
  have hdh : HasDerivWithinAt (fun p' ↦ h q p') (stripDerivP h q p) (Icc (0 : ℝ) 1) p := by
    have h1 := hasDerivWithinAt_stripDerivP_of_contDiffOn_one hh (q := q) hp
    rwa [← stripDerivP_eq_fderivWithin_of_contDiffOn_one hh hp] at h1
  have hdH := hasDerivWithinAt_laminarHeightProfile hΩ hs hp
  rw [stripDerivP_apply]
  exact (hdh.sub hdH).derivWithin (uniqueDiffOn_Icc zero_lt_one p hp)

end WaveCenterVariables

/-! ### Single-wave divergence form, reduced ODEs, and slice estimates -/

section SingleWaveEquations

/-- Private helper: transfer `ContinuousOn` on `closedUnitStrip` to `Function.uncurry F`. -/
private lemma uncurry_cont_of_eq {F : ℝ → ℝ → ℝ} {G : ℝ × ℝ → ℝ}
    (h : ∀ q p, F q p = G (q, p)) (hG : ContinuousOn G closedUnitStrip) :
    ContinuousOn (Function.uncurry F) closedUnitStrip :=
  hG.congr fun ⟨q, p⟩ _ ↦ h q p

/-- Exact divergence-form Dubreil–Jacotin PDE for $w = h - H$ with a uniform bound on the
horizontal derivative $D = \partial_q(h_q / h_p)$ across $\overline{S}$. -/
theorem div_form_of_heightSolution_bdd {γ : ℝ} {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s) {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) h) :
    let Ω := vorticityPrimitive ω
    let w : ℝ → ℝ → ℝ := fun q p ↦ h q p - laminarHeightProfile Ω s p
    let Ψ : ℝ → ℝ → ℝ := fun q p ↦ stripDerivQ h q p / stripDerivP h q p
    let Φ : ℝ → ℝ → ℝ := fun q p ↦
      (stripDerivP h q p - laminarDerivProfile Ω s p) / (laminarDerivProfile Ω s p) ^ 3 -
        djQuadFlux Ω s p (stripDerivQ h q p) (stripDerivP h q p - laminarDerivProfile Ω s p)
    (∀ q : ℝ, w q 0 = 0) ∧
    (∀ q : ℝ, Φ q 1 = w q 1) ∧
    (∃ D : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry D) closedUnitStrip ∧
      (∃ M : ℝ, ∀ z ∈ closedUnitStrip, |D z.1 z.2| ≤ M) ∧
      (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, HasDerivAt (fun x ↦ Ψ x p) (D q p) q) ∧
      (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (Φ q) (-D q p) (Icc (0 : ℝ) 1) p)) := by
  intro Ω w Ψ Φ
  obtain ⟨hbot, htop, D, hD_cont, hdψ, hdΦ⟩ := div_form_of_heightSolution hω hs hh
  refine ⟨hbot, htop, D, hD_cont, ?_, hdψ, hdΦ⟩
  have hcd := hh.memStripC2Holder.contDiffOn
  have hQ1 := contDiffOn_stripDerivQ_of_contDiffOn_two hcd
  have hP1 := contDiffOn_stripDerivP_of_contDiffOn_two hcd
  obtain ⟨B, _, hB, _, hbdd, _⟩ := hh.memStripC2Holder.exists_common_bounds
  obtain ⟨δ, hδ, hδ_le⟩ := hh.exists_pos_le_stripDerivP
  refine ⟨2 * B ^ 2 / δ ^ 2, fun ⟨q, p⟩ hz ↦ ?_⟩
  have hp : p ∈ Icc (0 : ℝ) 1 := mem_closedUnitStrip_iff.mp hz
  have hdQ : HasDerivAt (fun x ↦ stripDerivQ h x p) (stripDerivQQ h q p) q := by
    have h1 := hasDerivAt_stripDerivQ_of_contDiffOn_one hQ1 (q := q) hp
    rwa [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one hQ1 hp] at h1
  have hdP : HasDerivAt (fun x ↦ stripDerivP h x p) (stripDerivQP h q p) q := by
    have h1 := hasDerivAt_stripDerivQ_of_contDiffOn_one hP1 (q := q) hp
    rwa [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one hP1 hp] at h1
  have hDeq : D q p =
      (stripDerivQQ h q p * stripDerivP h q p - stripDerivQ h q p * stripDerivQP h q p) /
        (stripDerivP h q p) ^ 2 :=
    (hdψ q p hp).unique (hdQ.div hdP (hh.stripDerivP_ne_zero (q := q) hp))
  rw [hDeq, abs_div, abs_pow]
  have hb := hbdd (q, p) hz
  have hnum : |stripDerivQQ h q p * stripDerivP h q p - stripDerivQ h q p * stripDerivQP h q p| ≤
      2 * B ^ 2 := by
    have h1 : |stripDerivQQ h q p * stripDerivP h q p| ≤ B ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul hb.2.2.2.1 hb.2.2.1 (abs_nonneg _) hB
    have h2 : |stripDerivQ h q p * stripDerivQP h q p| ≤ B ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul hb.2.1 hb.2.2.2.2.1 (abs_nonneg _) hB
    linarith [abs_sub (stripDerivQQ h q p * stripDerivP h q p)
      (stripDerivQ h q p * stripDerivQP h q p)]
  have hden : δ ^ 2 ≤ |stripDerivP h q p| ^ 2 := by
    have hle : δ ≤ |stripDerivP h q p| := (hδ_le (q, p) hz).trans (le_abs_self _)
    exact pow_le_pow_left₀ hδ.le hle 2
  exact div_le_div₀ (by positivity) hnum (pow_pos hδ 2) hden

/-- Slice bound $|v(q, 1)| \le M_H^{3/2} \sqrt{E_v(q)}$ and nonnegativity $0 \le E_v(q)$ for any
height solution $h$. -/
theorem slice_v1_sq_le_Ev {γ : ℝ} {ω : ℝ → ℝ} (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s) {mH MH : ℝ}
    (hmH : 0 < mH) (hHp_b : ∀ p ∈ Icc (0 : ℝ) 1,
      mH ≤ laminarDerivProfile (vorticityPrimitive ω) s p ∧
        laminarDerivProfile (vorticityPrimitive ω) s p ≤ MH)
    {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) h)
    (q : ℝ) :
    let Ω := vorticityPrimitive ω
    0 ≤ waveTransverseEnergy Ω s h q ∧
    transversePart Ω s (fun x p ↦ h x p - laminarHeightProfile Ω s p) q 1 ^ 2 ≤
      MH ^ 3 * waveTransverseEnergy Ω s h q := by
  intro Ω
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hcd1 := hh.memStripC2Holder.contDiffOn.of_le one_le_two
  obtain ⟨_, hcQ, hcP⟩ := hh.continuousOn_slice_jet q
  have hHp_pos : ∀ p ∈ Icc (0 : ℝ) 1, 0 < laminarDerivProfile Ω s p :=
    fun p hp ↦ hmH.trans_le (hHp_b p hp).1
  have hMH_pos : 0 < MH := hmH.trans_le ((hHp_b 0 (left_mem_Icc.mpr zero_le_one)).1.trans
    (hHp_b 0 (left_mem_Icc.mpr zero_le_one)).2)
  set A := waveAmp Ω s h q
  set v : ℝ → ℝ := fun p ↦
    transversePart Ω s (fun x p' ↦ h x p' - laminarHeightProfile Ω s p') q p
  set vp : ℝ → ℝ := fun p ↦ (stripDerivP h q p - laminarDerivProfile Ω s p) -
    A * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)
  have hcvp : ContinuousOn vp (Icc (0 : ℝ) 1) :=
    (hcP.sub hcHp).sub (continuousOn_const.mul ((hcHp.pow 3).div_const _))
  have hEv_nn : 0 ≤ waveTransverseEnergy Ω s h q := by
    rw [waveTransverseEnergy_apply]
    refine integral_nonneg zero_le_one fun p hp ↦ ?_
    have hp_pos := hHp_pos p hp
    positivity
  have hv_deriv : ∀ p ∈ Icc (0 : ℝ) 1, HasDerivWithinAt v (vp p) (Icc (0 : ℝ) 1) p := fun p hp ↦ by
    have hdh : HasDerivWithinAt (fun p' ↦ h q p') (stripDerivP h q p) (Icc (0 : ℝ) 1) p := by
      have h1 := hasDerivWithinAt_stripDerivP_of_contDiffOn_one hcd1 (q := q) hp
      rwa [← stripDerivP_eq_fderivWithin_of_contDiffOn_one hcd1 hp] at h1
    have hdH := hasDerivWithinAt_laminarHeightProfile hΩ hs hp
    have hdψ := hasDerivWithinAt_criticalMode hΩ hs hp
    exact (hdh.sub hdH).sub (hdψ.const_mul A)
  have hv1_eq : ∫ p in (0 : ℝ)..1, vp p = v 1 := by
    have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc zero_le_one hv_deriv hcvp
    have hv0 : v 0 = 0 := by
      simp only [v, transversePart_apply, hh.bot_zero q, laminarHeightProfile_zero,
        criticalMode_zero, sub_self, mul_zero]
    linarith
  have hcs : v 1 ^ 2 ≤ ∫ p in (0 : ℝ)..1, vp p ^ 2 := by
    have h1 := interval_cauchy_schwarz hcvp (continuousOn_const (c := (1 : ℝ)))
    simp only [mul_one, one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      hv1_eq] at h1
    exact h1
  have hEv_cont : ContinuousOn (fun p ↦
      v p ^ 2 / laminarDerivProfile Ω s p +
        (stripDerivQ h q p - centerAmp Ω s (stripDerivQ h) q * criticalMode Ω s p) ^ 2 /
          laminarDerivProfile Ω s p +
        vp p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) (Icc (0 : ℝ) 1) := by
    have hcv : ContinuousOn v (Icc (0 : ℝ) 1) :=
      ((hh.continuousOn_slice_jet q).1.sub (continuousOn_laminarHeightProfile hΩ hs)).sub
        (continuousOn_const.mul (continuousOn_criticalMode hΩ hs))
    have hcvq : ContinuousOn (fun p ↦ stripDerivQ h q p -
        centerAmp Ω s (stripDerivQ h) q * criticalMode Ω s p) (Icc (0 : ℝ) 1) :=
      hcQ.sub (continuousOn_const.mul (continuousOn_criticalMode hΩ hs))
    exact (((hcv.pow 2).div hcHp fun _ hp ↦ (hHp_pos _ hp).ne').add
      ((hcvq.pow 2).div hcHp fun _ hp ↦ (hHp_pos _ hp).ne')).add
      ((hcvp.pow 2).div (hcHp.pow 3) fun _ hp ↦ pow_ne_zero 3 (hHp_pos _ hp).ne')
  have hvp_le : (∫ p in (0 : ℝ)..1, vp p ^ 2) ≤ MH ^ 3 * waveTransverseEnergy Ω s h q := by
    rw [waveTransverseEnergy_apply, ← intervalIntegral.integral_const_mul]
    refine integral_mono_on zero_le_one ((hcvp.pow 2).intervalIntegrable_of_Icc zero_le_one)
      ((continuousOn_const.mul hEv_cont).intervalIntegrable_of_Icc zero_le_one) fun p hp ↦ ?_
    have hp_pos := hHp_pos p hp
    have hHp_le : laminarDerivProfile Ω s p ≤ MH := (hHp_b p hp).2
    have h1 : vp p ^ 2 ≤ MH ^ 3 * (vp p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) := by
      have hrat : 1 ≤ MH ^ 3 / (laminarDerivProfile Ω s p) ^ 3 :=
        (one_le_div (pow_pos hp_pos 3)).mpr (pow_le_pow_left₀ hp_pos.le hHp_le 3)
      have hmul := mul_le_mul_of_nonneg_left hrat (sq_nonneg (vp p))
      have hr : vp p ^ 2 * (MH ^ 3 / (laminarDerivProfile Ω s p) ^ 3) =
          MH ^ 3 * (vp p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) := by ring
      linarith
    have hnn1 : 0 ≤ v p ^ 2 / laminarDerivProfile Ω s p +
        (stripDerivQ h q p - centerAmp Ω s (stripDerivQ h) q * criticalMode Ω s p) ^ 2 /
          laminarDerivProfile Ω s p := by positivity
    have h2 := mul_le_mul_of_nonneg_left hnn1 (pow_nonneg hMH_pos.le 3)
    linarith
  exact ⟨hEv_nn, hcs.trans hvp_le⟩

/-- Nonlinear error $E_A(q) = m_0(s) A'(q) - P(q)$ in the single-wave amplitude ODE. -/
noncomputable def waveAmpError (Ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ) (q : ℝ) : ℝ :=
  ∫ p in (0 : ℝ)..1,
    criticalMode Ω s p *
      (stripDerivQ h q p * (stripDerivP h q p - laminarDerivProfile Ω s p) /
        (stripDerivP h q p * laminarDerivProfile Ω s p))

/-- Definitional function formula for `waveAmpError`. -/
lemma waveAmpError_def (Ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ) :
    waveAmpError Ω s h = fun q ↦
      ∫ p in (0 : ℝ)..1,
        criticalMode Ω s p *
          (stripDerivQ h q p * (stripDerivP h q p - laminarDerivProfile Ω s p) /
            (stripDerivP h q p * laminarDerivProfile Ω s p)) := rfl

/-- Pointwise evaluation of `waveAmpError`. -/
@[simp, grind =] lemma waveAmpError_apply (Ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ) (q : ℝ) :
    waveAmpError Ω s h q =
      ∫ p in (0 : ℝ)..1,
        criticalMode Ω s p *
          (stripDerivQ h q p * (stripDerivP h q p - laminarDerivProfile Ω s p) /
            (stripDerivP h q p * laminarDerivProfile Ω s p)) := rfl

/-- Nonlinear and transverse error $E_P(q) = P'(q) - \mu A(q) + \frac{3}{2}\beta A(q)^2$ in the
single-wave momentum ODE. -/
noncomputable def waveMomError (Ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ) (q : ℝ) : ℝ :=
  criticalExcess Ω s *
      transversePart Ω s (fun x p ↦ h x p - laminarHeightProfile Ω s p) q 1 -
    ∫ p in (0 : ℝ)..1,
      (laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s *
        (djQuadFlux Ω s p (stripDerivQ h q p) (stripDerivP h q p - laminarDerivProfile Ω s p) -
          (3 / 2 : ℝ) * waveAmp Ω s h q ^ 2 *
            ((laminarDerivProfile Ω s p) ^ 2 / (laminarDispersionIntegral Ω s) ^ 2))

/-- Definitional function formula for `waveMomError`. -/
lemma waveMomError_def (Ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ) :
    waveMomError Ω s h = fun q ↦
      criticalExcess Ω s *
          transversePart Ω s (fun x p ↦ h x p - laminarHeightProfile Ω s p) q 1 -
        ∫ p in (0 : ℝ)..1,
          (laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s *
            (djQuadFlux Ω s p (stripDerivQ h q p)
              (stripDerivP h q p - laminarDerivProfile Ω s p) -
              (3 / 2 : ℝ) * waveAmp Ω s h q ^ 2 *
                ((laminarDerivProfile Ω s p) ^ 2 / (laminarDispersionIntegral Ω s) ^ 2)) := rfl

/-- Pointwise evaluation of `waveMomError`. -/
@[simp, grind =] lemma waveMomError_apply (Ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ) (q : ℝ) :
    waveMomError Ω s h q =
      criticalExcess Ω s *
          transversePart Ω s (fun x p ↦ h x p - laminarHeightProfile Ω s p) q 1 -
        ∫ p in (0 : ℝ)..1,
          (laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s *
            (djQuadFlux Ω s p (stripDerivQ h q p)
              (stripDerivP h q p - laminarDerivProfile Ω s p) -
              (3 / 2 : ℝ) * waveAmp Ω s h q ^ 2 *
                ((laminarDerivProfile Ω s p) ^ 2 / (laminarDispersionIntegral Ω s) ^ 2)) := rfl

/-- Exact single-wave reduced center ODEs $m_0 A' = P + E_A$ and
$P' = \mu A - \frac{3}{2}\beta A^2 + E_P$, together with continuity of $A, P, E_A, E_P, E_v$
and the identity $A'(q) = \mathrm{centerAmp}(h_q)(q)$. -/
theorem single_wave_derivs_and_cont {γ : ℝ} {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s) {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) h) :
    let Ω := vorticityPrimitive ω
    (∀ q : ℝ, HasDerivAt (waveAmp Ω s h) (centerAmp Ω s (stripDerivQ h) q) q) ∧
    (∀ q : ℝ, criticalModeNorm Ω s * centerAmp Ω s (stripDerivQ h) q =
      waveMomentum Ω s h q + waveAmpError Ω s h q) ∧
    (∀ q : ℝ, HasDerivAt (waveAmp Ω s h)
      ((waveMomentum Ω s h q + waveAmpError Ω s h q) / criticalModeNorm Ω s) q) ∧
    (∀ q : ℝ, HasDerivAt (waveMomentum Ω s h)
      (criticalExcess Ω s * waveAmp Ω s h q -
        (3 / 2 : ℝ) * criticalCubicCoeff Ω s * waveAmp Ω s h q ^ 2 + waveMomError Ω s h q) q) ∧
    Continuous (waveAmp Ω s h) ∧
    Continuous (centerAmp Ω s (stripDerivQ h)) ∧
    Continuous (waveMomentum Ω s h) ∧
    Continuous (waveAmpError Ω s h) ∧
    Continuous (waveMomError Ω s h) ∧
    Continuous (waveTransverseEnergy Ω s h) := by
  intro Ω
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hcψ := continuousOn_criticalMode hΩ hs
  have hIpos := laminarDispersionIntegral_pos hΩ hs
  have hHp_pos : ∀ p ∈ Icc (0 : ℝ) 1, 0 < laminarDerivProfile Ω s p :=
    fun _ hp ↦ laminarDerivProfile_pos (hs.radicand_pos hp)
  have hHp_ne : ∀ p ∈ Icc (0 : ℝ) 1, laminarDerivProfile Ω s p ≠ 0 :=
    fun p hp ↦ (hHp_pos p hp).ne'
  have hm0_pos : 0 < criticalModeNorm Ω s := by
    rw [criticalModeNorm_apply]
    have hcont : ContinuousOn (fun p ↦ criticalMode Ω s p ^ 2 / laminarDerivProfile Ω s p)
        (Icc (0 : ℝ) 1) := (hcψ.pow 2).div hcHp hHp_ne
    have hnn : ∀ p ∈ Ioc (0 : ℝ) 1, 0 ≤ criticalMode Ω s p ^ 2 / laminarDerivProfile Ω s p :=
      fun p hp ↦ div_nonneg (sq_nonneg _) (hHp_pos p (Ioc_subset_Icc_self hp)).le
    have hpos1 : 0 < criticalMode Ω s 1 ^ 2 / laminarDerivProfile Ω s 1 := by
      rw [criticalMode_one hΩ hs, one_pow]
      exact div_pos zero_lt_one (hHp_pos 1 (right_mem_Icc.mpr zero_le_one))
    exact integral_pos zero_lt_one hcont hnn ⟨1, right_mem_Icc.mpr zero_le_one, hpos1⟩
  have hw_c2 := contDiffOn_sub_laminar hω hs hh
  have hw_c1 := hw_c2.of_le one_le_two
  have hh_c1 := hh.memStripC2Holder.contDiffOn.of_le one_le_two
  have hcQ := continuousOn_stripDerivQ_of_contDiffOn_one hh_c1
  have hcP := continuousOn_stripDerivP_of_contDiffOn_one hh_c1
  have hcHp_s : ContinuousOn (fun z : ℝ × ℝ ↦ laminarDerivProfile Ω s z.2) closedUnitStrip :=
    hcHp.comp continuousOn_snd fun _ hz ↦ mem_closedUnitStrip_iff.mp hz
  have hcψ_s : ContinuousOn (fun z : ℝ × ℝ ↦ criticalMode Ω s z.2) closedUnitStrip :=
    hcψ.comp continuousOn_snd fun _ hz ↦ mem_closedUnitStrip_iff.mp hz
  have hhp_ne_s : ∀ z ∈ closedUnitStrip, stripDerivP h z.1 z.2 ≠ 0 :=
    fun z hz ↦ hh.stripDerivP_ne_zero (mem_closedUnitStrip_iff.mp hz)
  have hHp_ne_s : ∀ z ∈ closedUnitStrip, laminarDerivProfile Ω s z.2 ≠ 0 :=
    fun z hz ↦ hHp_ne _ (mem_closedUnitStrip_iff.mp hz)
  have hdA : ∀ q : ℝ, HasDerivAt (waveAmp Ω s h) (centerAmp Ω s (stripDerivQ h) q) q := fun q ↦ by
    have hd := hasDerivAt_centerAmp hΩ hs hw_c1 q
    have hsub : stripDerivQ (fun x p ↦ h x p - laminarHeightProfile Ω s p) = stripDerivQ h :=
      funext fun x ↦ funext fun p ↦ stripDerivQ_sub_laminar Ω s h x p
    rw [hsub] at hd
    exact hd
  have hm0Aq : ∀ q : ℝ, criticalModeNorm Ω s * centerAmp Ω s (stripDerivQ h) q =
      waveMomentum Ω s h q + waveAmpError Ω s h q := fun q ↦ by
    obtain ⟨_, hcq, hcp⟩ := hh.continuousOn_slice_jet q
    rw [centerAmp_apply, ← mul_assoc, mul_inv_cancel₀ hm0_pos.ne', one_mul,
      waveMomentum_apply, centerMomentum_apply, waveAmpError_apply]
    have hI1 : IntervalIntegrable
        (fun p ↦ criticalMode Ω s p * (stripDerivQ h q p / stripDerivP h q p)) volume 0 1 :=
      (hcψ.mul (hcq.div hcp fun _ hp ↦ hh.stripDerivP_ne_zero hp)).intervalIntegrable_of_Icc
        zero_le_one
    have hI2 : IntervalIntegrable
        (fun p ↦ criticalMode Ω s p * (stripDerivQ h q p *
          (stripDerivP h q p - laminarDerivProfile Ω s p) /
            (stripDerivP h q p * laminarDerivProfile Ω s p))) volume 0 1 :=
      (hcψ.mul ((hcq.mul (hcp.sub hcHp)).div (hcp.mul hcHp) fun _ hp ↦
        mul_ne_zero (hh.stripDerivP_ne_zero hp) (hHp_ne _ hp))).intervalIntegrable_of_Icc
        zero_le_one
    rw [← integral_add hI1 hI2]
    refine integral_congr fun p hp ↦ ?_
    rw [uIcc_of_le zero_le_one] at hp
    have h1 := hh.stripDerivP_ne_zero (q := q) hp
    have h2 := hHp_ne p hp
    field_simp [h1, h2]; ring
  have hdA' : ∀ q : ℝ, HasDerivAt (waveAmp Ω s h)
      ((waveMomentum Ω s h q + waveAmpError Ω s h q) / criticalModeNorm Ω s) q := fun q ↦ by
    have h1 := hdA q
    have heq : centerAmp Ω s (stripDerivQ h) q =
        (waveMomentum Ω s h q + waveAmpError Ω s h q) / criticalModeNorm Ω s := by
      rw [← hm0Aq q, mul_div_cancel_left₀ _ hm0_pos.ne']
    rwa [heq] at h1
  obtain ⟨hbot, htop, D, hD_cont, hdψ, hdΦ⟩ := div_form_of_heightSolution hω hs hh
  let R₂ : ℝ → ℝ → ℝ := fun q p ↦
    -djQuadFlux Ω s p (stripDerivQ h q p) (stripDerivP h q p - laminarDerivProfile Ω s p)
  have hΨ_cont : ContinuousOn (Function.uncurry fun q p ↦ stripDerivQ h q p / stripDerivP h q p)
      closedUnitStrip := uncurry_cont_of_eq (fun _ _ ↦ rfl) (hcQ.div hcP hhp_ne_s)
  have hR₂_cont : ContinuousOn (Function.uncurry R₂) closedUnitStrip := by
    have hcwp : ContinuousOn (fun z : ℝ × ℝ ↦ stripDerivP h z.1 z.2 - laminarDerivProfile Ω s z.2)
        closedUnitStrip := hcP.sub hcHp_s
    have hden1 : ∀ z ∈ closedUnitStrip,
        2 * (laminarDerivProfile Ω s z.2 +
          (stripDerivP h z.1 z.2 - laminarDerivProfile Ω s z.2)) ^ 2 *
          (laminarDerivProfile Ω s z.2) ^ 3 ≠ 0 := fun z hz ↦ by
      rw [add_sub_cancel]
      exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 (hhp_ne_s z hz)))
        (pow_ne_zero 3 (hHp_ne_s z hz))
    have hden2 : ∀ z ∈ closedUnitStrip,
        2 * (laminarDerivProfile Ω s z.2 +
          (stripDerivP h z.1 z.2 - laminarDerivProfile Ω s z.2)) ^ 2 ≠ 0 := fun z hz ↦ by
      rw [add_sub_cancel]
      exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (hhp_ne_s z hz))
    have hG_cont : ContinuousOn (fun z : ℝ × ℝ ↦
        -((stripDerivP h z.1 z.2 - laminarDerivProfile Ω s z.2) ^ 2 *
          (3 * laminarDerivProfile Ω s z.2 +
            2 * (stripDerivP h z.1 z.2 - laminarDerivProfile Ω s z.2)) /
          (2 * (laminarDerivProfile Ω s z.2 +
            (stripDerivP h z.1 z.2 - laminarDerivProfile Ω s z.2)) ^ 2 *
            (laminarDerivProfile Ω s z.2) ^ 3) +
        (stripDerivQ h z.1 z.2) ^ 2 /
          (2 * (laminarDerivProfile Ω s z.2 +
            (stripDerivP h z.1 z.2 - laminarDerivProfile Ω s z.2)) ^ 2))) closedUnitStrip :=
      ((((hcwp.pow 2).mul ((continuousOn_const.mul hcHp_s).add
        (continuousOn_const.mul hcwp))).div
        ((continuousOn_const.mul ((hcHp_s.add hcwp).pow 2)).mul (hcHp_s.pow 3)) hden1).add
        ((hcQ.pow 2).div (continuousOn_const.mul ((hcHp_s.add hcwp).pow 2)) hden2)).neg
    exact uncurry_cont_of_eq (fun _ _ ↦ by dsimp only [R₂]; rw [djQuadFlux_apply]) hG_cont
  have hdP : ∀ q : ℝ, HasDerivAt (waveMomentum Ω s h)
      (criticalExcess Ω s * waveAmp Ω s h q -
        (3 / 2 : ℝ) * criticalCubicCoeff Ω s * waveAmp Ω s h q ^ 2 + waveMomError Ω s h q) q := by
    intro q
    have htop' : ∀ x : ℝ, stripDerivP (fun q' p' ↦ h q' p' - laminarHeightProfile Ω s p') x 1 /
        (laminarDerivProfile Ω s 1) ^ 3 + R₂ x 1 =
        (fun q' p' ↦ h q' p' - laminarHeightProfile Ω s p') x 1 := fun x ↦ by
      rw [stripDerivP_sub_laminar hΩ hs hh_c1 (right_mem_Icc.mpr zero_le_one)]
      simpa only [R₂, sub_eq_add_neg] using htop x
    have hdΦ' : ∀ x : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun p' ↦
          stripDerivP (fun q' p'' ↦ h q' p'' - laminarHeightProfile Ω s p'') x p' /
            (laminarDerivProfile Ω s p') ^ 3 + R₂ x p') (-D x p) (Icc (0 : ℝ) 1) p := by
      intro x p hp
      refine (hdΦ x p hp).congr (fun p' hp' ↦ ?_) ?_
      · rw [stripDerivP_sub_laminar hΩ hs hh_c1 hp']; dsimp only [R₂]; ring
      · rw [stripDerivP_sub_laminar hΩ hs hh_c1 hp]; dsimp only [R₂]; ring
    have hd0 := hasDerivAt_centerMomentum hΩ hs hw_c1 hΨ_cont hR₂_cont hD_cont hbot htop'
      hdψ hdΦ' q
    refine hd0.congr_deriv ?_
    have hsplit_w1 : h q 1 - laminarHeightProfile Ω s 1 = waveAmp Ω s h q +
        transversePart Ω s (fun x p ↦ h x p - laminarHeightProfile Ω s p) q 1 := by
      rw [transversePart_apply, criticalMode_one hΩ hs, mul_one, waveAmp_apply]; ring
    have hR₂_q : ContinuousOn (R₂ q) (Icc (0 : ℝ) 1) := by
      have heq : R₂ q = (Function.uncurry R₂) ∘ fun p ↦ (q, p) := rfl
      rw [heq]
      exact hR₂_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ q, hp⟩
    have hI_dj : IntervalIntegrable (fun p ↦ (laminarDerivProfile Ω s p) ^ 3 /
        laminarDispersionIntegral Ω s * djQuadFlux Ω s p (stripDerivQ h q p)
          (stripDerivP h q p - laminarDerivProfile Ω s p)) volume 0 1 := by
      have h1 : ContinuousOn (fun p ↦ (laminarDerivProfile Ω s p) ^ 3 /
          laminarDispersionIntegral Ω s * (-R₂ q p)) (Icc (0 : ℝ) 1) :=
        ((hcHp.pow 3).div_const _).mul hR₂_q.neg
      simpa only [R₂, neg_neg] using h1.intervalIntegrable_of_Icc zero_le_one
    have hI_cub : IntervalIntegrable (fun p ↦ (laminarDerivProfile Ω s p) ^ 3 /
        laminarDispersionIntegral Ω s * ((3 / 2 : ℝ) * waveAmp Ω s h q ^ 2 *
          ((laminarDerivProfile Ω s p) ^ 2 / (laminarDispersionIntegral Ω s) ^ 2))) volume 0 1 :=
      (((hcHp.pow 3).div_const _).mul (continuousOn_const.mul
        ((hcHp.pow 2).div_const _))).intervalIntegrable_of_Icc zero_le_one
    have hcub_val : (∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p) ^ 3 /
        laminarDispersionIntegral Ω s * ((3 / 2 : ℝ) * waveAmp Ω s h q ^ 2 *
          ((laminarDerivProfile Ω s p) ^ 2 / (laminarDispersionIntegral Ω s) ^ 2))) =
        (3 / 2 : ℝ) * criticalCubicCoeff Ω s * waveAmp Ω s h q ^ 2 := by
      have hcongr : EqOn (fun p ↦ (laminarDerivProfile Ω s p) ^ 3 /
          laminarDispersionIntegral Ω s * ((3 / 2 : ℝ) * waveAmp Ω s h q ^ 2 *
            ((laminarDerivProfile Ω s p) ^ 2 / (laminarDispersionIntegral Ω s) ^ 2)))
          (fun p ↦ ((3 / 2 : ℝ) * (laminarDispersionIntegral Ω s)⁻¹ ^ 3 * waveAmp Ω s h q ^ 2) *
            (laminarDerivProfile Ω s p) ^ 5) (uIcc (0 : ℝ) 1) := fun p _ ↦ by ring
      rw [integral_congr hcongr, intervalIntegral.integral_const_mul, criticalCubicCoeff_apply]
      ring
    have hneg_R₂ : (∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p) ^ 3 /
        laminarDispersionIntegral Ω s * R₂ q p) =
        -(∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s *
          djQuadFlux Ω s p (stripDerivQ h q p)
            (stripDerivP h q p - laminarDerivProfile Ω s p)) := by
      have hcongr : EqOn (fun p ↦ (laminarDerivProfile Ω s p) ^ 3 /
          laminarDispersionIntegral Ω s * R₂ q p)
          (fun p ↦ -((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s *
            djQuadFlux Ω s p (stripDerivQ h q p)
              (stripDerivP h q p - laminarDerivProfile Ω s p))) (uIcc (0 : ℝ) 1) := fun p _ ↦ by
        dsimp only [R₂]; ring
      rw [integral_congr hcongr, intervalIntegral.integral_neg]
    have hsub_int : (∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p) ^ 3 /
        laminarDispersionIntegral Ω s *
          (djQuadFlux Ω s p (stripDerivQ h q p)
            (stripDerivP h q p - laminarDerivProfile Ω s p) -
            (3 / 2 : ℝ) * waveAmp Ω s h q ^ 2 *
              ((laminarDerivProfile Ω s p) ^ 2 / (laminarDispersionIntegral Ω s) ^ 2))) =
        (∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s *
          djQuadFlux Ω s p (stripDerivQ h q p)
            (stripDerivP h q p - laminarDerivProfile Ω s p)) -
          (3 / 2 : ℝ) * criticalCubicCoeff Ω s * waveAmp Ω s h q ^ 2 := by
      have hcongr : EqOn (fun p ↦ (laminarDerivProfile Ω s p) ^ 3 /
          laminarDispersionIntegral Ω s *
            (djQuadFlux Ω s p (stripDerivQ h q p)
              (stripDerivP h q p - laminarDerivProfile Ω s p) -
              (3 / 2 : ℝ) * waveAmp Ω s h q ^ 2 *
                ((laminarDerivProfile Ω s p) ^ 2 / (laminarDispersionIntegral Ω s) ^ 2)))
          (fun p ↦ (laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s *
            djQuadFlux Ω s p (stripDerivQ h q p)
              (stripDerivP h q p - laminarDerivProfile Ω s p) -
            (laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s *
              ((3 / 2 : ℝ) * waveAmp Ω s h q ^ 2 *
                ((laminarDerivProfile Ω s p) ^ 2 / (laminarDispersionIntegral Ω s) ^ 2)))
          (uIcc (0 : ℝ) 1) := fun p _ ↦ by ring
      rw [integral_congr hcongr, integral_sub hI_dj hI_cub, hcub_val]
    rw [waveMomError_apply, hsplit_w1, hneg_R₂, hsub_int]; ring
  have hA_cont : Continuous (waveAmp Ω s h) :=
    continuous_iff_continuousAt.mpr fun q ↦ (hdA q).continuousAt
  have hP_cont : Continuous (waveMomentum Ω s h) :=
    continuous_iff_continuousAt.mpr fun q ↦ (hdP q).continuousAt
  have hAq_cont : Continuous (centerAmp Ω s (stripDerivQ h)) := by
    rw [centerAmp_def]
    exact continuous_const.mul (continuous_strip_integral (uncurry_cont_of_eq (fun _ _ ↦ rfl)
      ((hcQ.mul hcψ_s).div hcHp_s hHp_ne_s)))
  have hEA_cont : Continuous (waveAmpError Ω s h) := by
    have heq : waveAmpError Ω s h =
        fun q ↦ criticalModeNorm Ω s * centerAmp Ω s (stripDerivQ h) q - waveMomentum Ω s h q := by
      ext q; linarith [hm0Aq q]
    rw [heq]; exact (continuous_const.mul hAq_cont).sub hP_cont
  have hEP_cont : Continuous (waveMomError Ω s h) := by
    rw [waveMomError_def]
    have hv1_cont : Continuous (fun q ↦
        transversePart Ω s (fun x p ↦ h x p - laminarHeightProfile Ω s p) q 1) := by
      have hw1_cont : Continuous (fun q ↦ h q 1 - laminarHeightProfile Ω s 1) :=
        hw_c1.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
          fun q ↦ ⟨mem_univ q, right_mem_Icc.mpr zero_le_one⟩
      have heq : (fun q ↦ transversePart Ω s (fun x p ↦ h x p - laminarHeightProfile Ω s p) q 1) =
          fun q ↦ (h q 1 - laminarHeightProfile Ω s 1) - waveAmp Ω s h q := by
        ext q; rw [transversePart_apply, criticalMode_one hΩ hs, mul_one, waveAmp_apply]
      rw [heq]; exact hw1_cont.sub hA_cont
    have hint_cont : Continuous (fun q ↦ ∫ p in (0 : ℝ)..1,
        (laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s *
          (djQuadFlux Ω s p (stripDerivQ h q p) (stripDerivP h q p - laminarDerivProfile Ω s p) -
            (3 / 2 : ℝ) * waveAmp Ω s h q ^ 2 *
              ((laminarDerivProfile Ω s p) ^ 2 / (laminarDispersionIntegral Ω s) ^ 2))) := by
      have hG_ep : ContinuousOn (fun z : ℝ × ℝ ↦
          (laminarDerivProfile Ω s z.2) ^ 3 / laminarDispersionIntegral Ω s *
            (-(Function.uncurry R₂ z) - (3 / 2 : ℝ) * waveAmp Ω s h z.1 ^ 2 *
              ((laminarDerivProfile Ω s z.2) ^ 2 / (laminarDispersionIntegral Ω s) ^ 2)))
          closedUnitStrip :=
        ((hcHp_s.pow 3).div_const _).mul (hR₂_cont.neg.sub
          ((continuousOn_const.mul ((hA_cont.comp continuous_fst).continuousOn.pow 2)).mul
            ((hcHp_s.pow 2).div_const _)))
      exact continuous_strip_integral (uncurry_cont_of_eq
        (fun _ _ ↦ by dsimp only [Function.uncurry, R₂]; ring) hG_ep)
    exact (continuous_const.mul hv1_cont).sub hint_cont
  have hEv_cont : Continuous (waveTransverseEnergy Ω s h) := by
    rw [waveTransverseEnergy_def]
    have hv_s : ContinuousOn (fun z : ℝ × ℝ ↦
        transversePart Ω s (fun x p' ↦ h x p' - laminarHeightProfile Ω s p') z.1 z.2)
        closedUnitStrip := by
      have heq : (fun z : ℝ × ℝ ↦
          transversePart Ω s (fun x p' ↦ h x p' - laminarHeightProfile Ω s p') z.1 z.2) =
          fun z ↦ (h z.1 z.2 - laminarHeightProfile Ω s z.2) -
            waveAmp Ω s h z.1 * criticalMode Ω s z.2 := by
        ext z; rw [transversePart_apply, waveAmp_apply]
      rw [heq]
      exact hw_c1.continuousOn.sub ((hA_cont.comp continuous_fst).continuousOn.mul hcψ_s)
    have hvq_s : ContinuousOn (fun z : ℝ × ℝ ↦
        stripDerivQ h z.1 z.2 - centerAmp Ω s (stripDerivQ h) z.1 * criticalMode Ω s z.2)
        closedUnitStrip :=
      hcQ.sub ((hAq_cont.comp continuous_fst).continuousOn.mul hcψ_s)
    have hvp_s : ContinuousOn (fun z : ℝ × ℝ ↦
        (stripDerivP h z.1 z.2 - laminarDerivProfile Ω s z.2) -
          waveAmp Ω s h z.1 *
            ((laminarDerivProfile Ω s z.2) ^ 3 / laminarDispersionIntegral Ω s)) closedUnitStrip :=
      (hcP.sub hcHp_s).sub ((hA_cont.comp continuous_fst).continuousOn.mul
        ((hcHp_s.pow 3).div_const _))
    exact continuous_strip_integral (uncurry_cont_of_eq (fun _ _ ↦ rfl)
      ((((hv_s.pow 2).div hcHp_s hHp_ne_s).add ((hvq_s.pow 2).div hcHp_s hHp_ne_s)).add
        ((hvp_s.pow 2).div (hcHp_s.pow 3) fun z hz ↦ pow_ne_zero 3 (hHp_ne_s z hz))))
  exact ⟨hdA, hm0Aq, hdA', hdP, hA_cont, hAq_cont, hP_cont, hEA_cont, hEP_cont, hEv_cont⟩

/-- Basic uniform $O(\varepsilon)$ and slice energy bounds for any small-amplitude height solution
$h$ in the near-critical regime. -/
theorem single_wave_basic_bounds {mH MH m0Min : ℝ}
    (hmH : 0 < mH) (hMH : mH ≤ MH) (hm0Min : 0 < m0Min) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {γ : ℝ} {ω : ℝ → ℝ}, ContinuousOn ω (Icc (0 : ℝ) 1) → ∀ {s : ℝ},
        IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s →
        (1 / 2 : ℝ) ≤ laminarDispersionIntegral (vorticityPrimitive ω) s →
        laminarDispersionIntegral (vorticityPrimitive ω) s ≤ 1 →
        (∀ p ∈ Icc (0 : ℝ) 1,
          mH ≤ laminarDerivProfile (vorticityPrimitive ω) s p ∧
            laminarDerivProfile (vorticityPrimitive ω) s p ≤ MH) →
        m0Min ≤ criticalModeNorm (vorticityPrimitive ω) s →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ min (mH / 2) (min 1 (m0Min * mH ^ 2 / 4)) →
        ∀ {h : ℝ → ℝ → ℝ},
        IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) h →
        (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
          |h q p - laminarHeightProfile (vorticityPrimitive ω) s p| +
            |stripDerivQ h q p| +
            |stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε) →
        ∀ q : ℝ,
        let Ω := vorticityPrimitive ω
        let A := waveAmp Ω s h q
        let Aq := centerAmp Ω s (stripDerivQ h) q
        let P := waveMomentum Ω s h q
        let Ev := waveTransverseEnergy Ω s h q
        let vq : ℝ → ℝ := fun p ↦ stripDerivQ h q p - Aq * criticalMode Ω s p
        let vp : ℝ → ℝ := fun p ↦ (stripDerivP h q p - laminarDerivProfile Ω s p) -
          A * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)
        (∀ p ∈ Icc (0 : ℝ) 1, mH / 2 ≤ stripDerivP h q p ∧ stripDerivP h q p ≤ MH + mH / 2) ∧
        |A| ≤ C * ε ∧ |Aq| ≤ C * ε ∧ |P| ≤ C * ε ∧ Ev ≤ C * ε ^ 2 ∧
        (∫ p in (0 : ℝ)..1, vq p ^ 2) ≤ MH * Ev ∧
        (∫ p in (0 : ℝ)..1, vp p ^ 2) ≤ MH ^ 3 * Ev ∧
        |Aq| ≤ C * (|P| + ε * Real.sqrt Ev) ∧
        (∫ p in (0 : ℝ)..1, (stripDerivQ h q p) ^ 2) ≤ C * (P ^ 2 + Ev) ∧
        (∫ p in (0 : ℝ)..1, (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2) ≤
          C * (A ^ 2 + Ev) := by
  have hMH_pos : 0 < MH := hmH.trans_le hMH
  let cA : ℝ := (m0Min * mH)⁻¹
  let cP : ℝ := 2 / mH
  let cEv : ℝ := 2 * ((1 + cA) ^ 2 / mH + (1 + cA) ^ 2 / mH +
    (1 + 2 * MH ^ 3 * cA) ^ 2 / mH ^ 3)
  let cAq1 : ℝ := 2 / m0Min
  let cAq2 : ℝ := 4 * Real.sqrt MH / (m0Min * mH ^ 2)
  let cWq : ℝ := max (4 * cAq1 ^ 2) (4 * cAq2 ^ 2 + 2 * MH)
  let cWp : ℝ := max (8 * MH ^ 6) (2 * MH ^ 3)
  let C : ℝ := max (max (max (max cA cP) (max cEv cAq1)) (max cAq2 cWq)) cWp + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ cWp := by positivity
    have : cWp ≤ max (max (max (max cA cP) (max cEv cAq1)) (max cAq2 cWq)) cWp := le_max_right _ _
    linarith
  refine ⟨C, hC_pos, ?_⟩
  intro γ ω hω s hs hI_lo _ hHp_b hm0_lo ε hε₀ hε_hi h hh hsmall q Ω A Aq P Ev vq vp
  have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hcψ := continuousOn_criticalMode hΩ hs
  have hIpos : 0 < laminarDispersionIntegral Ω s := by linarith
  have hHp_pos : ∀ p ∈ Icc (0 : ℝ) 1, 0 < laminarDerivProfile Ω s p :=
    fun p hp ↦ hmH.trans_le (hHp_b p hp).1
  have hm0_pos : 0 < criticalModeNorm Ω s := hm0Min.trans_le hm0_lo
  obtain ⟨hch, hcQ, hcP⟩ := hh.continuousOn_slice_jet q
  have hε_mH : ε ≤ mH / 2 := hε_hi.trans (min_le_left _ _)
  have hε_1 : ε ≤ 1 := hε_hi.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_m0 : ε ≤ m0Min * mH ^ 2 / 4 :=
    hε_hi.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsm : ∀ p ∈ Icc (0 : ℝ) 1,
      |h q p - laminarHeightProfile Ω s p| ≤ ε ∧
      |stripDerivQ h q p| ≤ ε ∧
      |stripDerivP h q p - laminarDerivProfile Ω s p| ≤ ε := fun p hp ↦ by
    have hlt := hsmall q p hp
    have h1 := abs_nonneg (h q p - laminarHeightProfile Ω s p)
    have h2 := abs_nonneg (stripDerivQ h q p)
    have h3 := abs_nonneg (stripDerivP h q p - laminarDerivProfile Ω s p)
    exact ⟨by linarith, by linarith, by linarith⟩
  have hhp_b : ∀ p ∈ Icc (0 : ℝ) 1, mH / 2 ≤ stripDerivP h q p ∧
      stripDerivP h q p ≤ MH + mH / 2 := fun p hp ↦ by
    have hwp := abs_le.mp (hsm p hp).2.2
    have hHp := hHp_b p hp
    exact ⟨by linarith, by linarith⟩
  have hA_b : |A| ≤ cA * ε := by
    have hcont : ContinuousOn (fun p ↦ (h q p - laminarHeightProfile Ω s p) *
        criticalMode Ω s p / laminarDerivProfile Ω s p) (Icc (0 : ℝ) 1) :=
      (((hch.sub (continuousOn_laminarHeightProfile hΩ hs)).mul hcψ).div hcHp
        fun _ hp ↦ (hHp_pos _ hp).ne')
    have hint_le : |∫ p in (0 : ℝ)..1, (h q p - laminarHeightProfile Ω s p) *
        criticalMode Ω s p / laminarDerivProfile Ω s p| ≤ ε / mH := by
      calc |∫ p in (0 : ℝ)..1, (h q p - laminarHeightProfile Ω s p) *
            criticalMode Ω s p / laminarDerivProfile Ω s p|
          ≤ ∫ p in (0 : ℝ)..1, |(h q p - laminarHeightProfile Ω s p) *
              criticalMode Ω s p / laminarDerivProfile Ω s p| :=
            intervalIntegral.abs_integral_le_integral_abs zero_le_one
        _ ≤ ∫ _ in (0 : ℝ)..1, (ε / mH) := by
            refine integral_mono_on zero_le_one (hcont.abs.intervalIntegrable_of_Icc zero_le_one)
              intervalIntegrable_const fun p hp ↦ ?_
            have hψb := criticalMode_mem_Icc hΩ hs hp
            rw [abs_div, abs_mul, abs_of_pos (hHp_pos p hp), abs_of_nonneg hψb.1]
            have hnum : |h q p - laminarHeightProfile Ω s p| * criticalMode Ω s p ≤ ε := by
              nlinarith [(hsm p hp).1, hψb.1, hψb.2]
            exact div_le_div₀ hε₀.le hnum hmH (hHp_b p hp).1
        _ = ε / mH := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    rw [show A = (criticalModeNorm Ω s)⁻¹ * ∫ p in (0 : ℝ)..1,
        (h q p - laminarHeightProfile Ω s p) * criticalMode Ω s p /
          laminarDerivProfile Ω s p from rfl,
      abs_mul, abs_of_pos (inv_pos.mpr hm0_pos)]
    have hinv : (criticalModeNorm Ω s)⁻¹ ≤ m0Min⁻¹ :=
      (inv_le_inv₀ hm0_pos hm0Min).mpr hm0_lo
    have h1 := mul_le_mul hinv hint_le (abs_nonneg _) (inv_nonneg.mpr hm0Min.le)
    have h2 : m0Min⁻¹ * (ε / mH) = cA * ε := by dsimp only [cA]; field_simp [hm0Min.ne', hmH.ne']
    linarith
  have hAq_b : |Aq| ≤ cA * ε := by
    have hcont : ContinuousOn (fun p ↦ stripDerivQ h q p *
        criticalMode Ω s p / laminarDerivProfile Ω s p) (Icc (0 : ℝ) 1) :=
      ((hcQ.mul hcψ).div hcHp fun _ hp ↦ (hHp_pos _ hp).ne')
    have hint_le : |∫ p in (0 : ℝ)..1, stripDerivQ h q p *
        criticalMode Ω s p / laminarDerivProfile Ω s p| ≤ ε / mH := by
      calc |∫ p in (0 : ℝ)..1, stripDerivQ h q p *
            criticalMode Ω s p / laminarDerivProfile Ω s p|
          ≤ ∫ p in (0 : ℝ)..1, |stripDerivQ h q p *
              criticalMode Ω s p / laminarDerivProfile Ω s p| :=
            intervalIntegral.abs_integral_le_integral_abs zero_le_one
        _ ≤ ∫ _ in (0 : ℝ)..1, (ε / mH) := by
            refine integral_mono_on zero_le_one (hcont.abs.intervalIntegrable_of_Icc zero_le_one)
              intervalIntegrable_const fun p hp ↦ ?_
            have hψb := criticalMode_mem_Icc hΩ hs hp
            rw [abs_div, abs_mul, abs_of_pos (hHp_pos p hp), abs_of_nonneg hψb.1]
            have hnum : |stripDerivQ h q p| * criticalMode Ω s p ≤ ε := by
              nlinarith [(hsm p hp).2.1, hψb.1, hψb.2]
            exact div_le_div₀ hε₀.le hnum hmH (hHp_b p hp).1
        _ = ε / mH := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    rw [show Aq = (criticalModeNorm Ω s)⁻¹ * ∫ p in (0 : ℝ)..1,
        stripDerivQ h q p * criticalMode Ω s p / laminarDerivProfile Ω s p from rfl,
      abs_mul, abs_of_pos (inv_pos.mpr hm0_pos)]
    have hinv : (criticalModeNorm Ω s)⁻¹ ≤ m0Min⁻¹ :=
      (inv_le_inv₀ hm0_pos hm0Min).mpr hm0_lo
    have h1 := mul_le_mul hinv hint_le (abs_nonneg _) (inv_nonneg.mpr hm0Min.le)
    have h2 : m0Min⁻¹ * (ε / mH) = cA * ε := by dsimp only [cA]; field_simp [hm0Min.ne', hmH.ne']
    linarith
  have hP_b : |P| ≤ cP * ε := by
    have hcont : ContinuousOn (fun p ↦ criticalMode Ω s p *
        (stripDerivQ h q p / stripDerivP h q p)) (Icc (0 : ℝ) 1) :=
      hcψ.mul (hcQ.div hcP fun _ hp ↦ hh.stripDerivP_ne_zero hp)
    calc |P|
        ≤ ∫ p in (0 : ℝ)..1, |criticalMode Ω s p * (stripDerivQ h q p / stripDerivP h q p)| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ _ in (0 : ℝ)..1, (cP * ε) := by
          refine integral_mono_on zero_le_one (hcont.abs.intervalIntegrable_of_Icc zero_le_one)
            intervalIntegrable_const fun p hp ↦ ?_
          have hψb : criticalMode Ω s p ∈ Icc (0 : ℝ) 1 := criticalMode_mem_Icc hΩ hs hp
          have hhp_pos : 0 < stripDerivP h q p := by linarith [(hhp_b p hp).1]
          rw [abs_mul, abs_div, abs_of_nonneg hψb.1, abs_of_pos hhp_pos]
          have h1 : |stripDerivQ h q p| / stripDerivP h q p ≤ ε / (mH / 2) :=
            div_le_div₀ hε₀.le (hsm p hp).2.1 (half_pos hmH) (hhp_b p hp).1
          have h2 : ε / (mH / 2) = cP * ε := by dsimp only [cP]; field_simp [hmH.ne']
          have h3 : criticalMode Ω s p * (|stripDerivQ h q p| / stripDerivP h q p) ≤
              1 * (cP * ε) :=
            mul_le_mul hψb.2 (by linarith) (div_nonneg (abs_nonneg _) hhp_pos.le) zero_le_one
          linarith
      _ = cP * ε := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  have hcv : ContinuousOn (fun p ↦
      transversePart Ω s (fun x p' ↦ h x p' - laminarHeightProfile Ω s p') q p) (Icc (0 : ℝ) 1) :=
    (hch.sub (continuousOn_laminarHeightProfile hΩ hs)).sub (continuousOn_const.mul hcψ)
  have hcvq : ContinuousOn vq (Icc (0 : ℝ) 1) := hcQ.sub (continuousOn_const.mul hcψ)
  have hcvp : ContinuousOn vp (Icc (0 : ℝ) 1) :=
    (hcP.sub hcHp).sub (continuousOn_const.mul ((hcHp.pow 3).div_const _))
  have hEv_cont : ContinuousOn (fun p ↦
      transversePart Ω s (fun x p' ↦ h x p' - laminarHeightProfile Ω s p') q p ^ 2 /
          laminarDerivProfile Ω s p +
        vq p ^ 2 / laminarDerivProfile Ω s p +
        vp p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) (Icc (0 : ℝ) 1) :=
    (((hcv.pow 2).div hcHp fun _ hp ↦ (hHp_pos _ hp).ne').add
      ((hcvq.pow 2).div hcHp fun _ hp ↦ (hHp_pos _ hp).ne')).add
      ((hcvp.pow 2).div (hcHp.pow 3) fun _ hp ↦ pow_ne_zero 3 (hHp_pos _ hp).ne')
  have hEv_b : Ev ≤ cEv * ε ^ 2 := by
    calc Ev
        ≤ ∫ _ in (0 : ℝ)..1, (cEv * ε ^ 2) := by
          refine integral_mono_on zero_le_one (hEv_cont.intervalIntegrable_of_Icc zero_le_one)
            intervalIntegrable_const fun p hp ↦ ?_
          have hψb : criticalMode Ω s p ∈ Icc (0 : ℝ) 1 := criticalMode_mem_Icc hΩ hs hp
          have hHp_lo := (hHp_b p hp).1; have hHp_hi := (hHp_b p hp).2
          have hv_abs : |transversePart Ω s (fun x p' ↦ h x p' - laminarHeightProfile Ω s p') q p| ≤
              (1 + cA) * ε := by
            rw [transversePart_apply, ← waveAmp_apply]
            have h1 := abs_sub (h q p - laminarHeightProfile Ω s p) (A * criticalMode Ω s p)
            rw [abs_mul, abs_of_nonneg hψb.1] at h1
            have h2 : |A| * criticalMode Ω s p ≤ (cA * ε) * 1 :=
              mul_le_mul hA_b hψb.2 hψb.1 (by positivity)
            linarith [(hsm p hp).1]
          have hvq_abs : |vq p| ≤ (1 + cA) * ε := by
            dsimp only [vq]
            have h1 := abs_sub (stripDerivQ h q p) (Aq * criticalMode Ω s p)
            rw [abs_mul, abs_of_nonneg hψb.1] at h1
            have h2 : |Aq| * criticalMode Ω s p ≤ (cA * ε) * 1 :=
              mul_le_mul hAq_b hψb.2 hψb.1 (by positivity)
            linarith [(hsm p hp).2.1]
          have hvp_abs : |vp p| ≤ (1 + 2 * MH ^ 3 * cA) * ε := by
            dsimp only [vp]
            have h1 := abs_sub (stripDerivP h q p - laminarDerivProfile Ω s p)
              (A * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s))
            have hrat : |(laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s| ≤
                2 * MH ^ 3 := by
              rw [abs_of_pos (div_pos (pow_pos (hHp_pos p hp) 3) hIpos), div_le_iff₀ hIpos]
              have h3 : (laminarDerivProfile Ω s p) ^ 3 ≤ MH ^ 3 :=
                pow_le_pow_left₀ (hHp_pos p hp).le hHp_hi 3
              nlinarith [hI_lo, pow_pos hMH_pos 3]
            rw [abs_mul] at h1
            have hprod : |A| * |(laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s| ≤
                (cA * ε) * (2 * MH ^ 3) :=
              mul_le_mul hA_b hrat (abs_nonneg _) (by positivity)
            linarith [(hsm p hp).2.2]
          have hsq1 : transversePart Ω s (fun x p' ↦ h x p' - laminarHeightProfile Ω s p') q p ^ 2 /
              laminarDerivProfile Ω s p ≤ ((1 + cA) ^ 2 / mH) * ε ^ 2 := by
            have hs1 : transversePart Ω s
                (fun x p' ↦ h x p' - laminarHeightProfile Ω s p') q p ^ 2 ≤
                ((1 + cA) * ε) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hv_abs 2
            have hd := div_le_div₀ (sq_nonneg _) hs1 hmH hHp_lo
            have hr : ((1 + cA) * ε) ^ 2 / mH = ((1 + cA) ^ 2 / mH) * ε ^ 2 := by ring
            linarith
          have hsq2 : vq p ^ 2 / laminarDerivProfile Ω s p ≤ ((1 + cA) ^ 2 / mH) * ε ^ 2 := by
            have hs2 : vq p ^ 2 ≤ ((1 + cA) * ε) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hvq_abs 2
            have hd := div_le_div₀ (sq_nonneg _) hs2 hmH hHp_lo
            have hr : ((1 + cA) * ε) ^ 2 / mH = ((1 + cA) ^ 2 / mH) * ε ^ 2 := by ring
            linarith
          have hsq3 : vp p ^ 2 / (laminarDerivProfile Ω s p) ^ 3 ≤
              ((1 + 2 * MH ^ 3 * cA) ^ 2 / mH ^ 3) * ε ^ 2 := by
            have hs3 : vp p ^ 2 ≤ ((1 + 2 * MH ^ 3 * cA) * ε) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hvp_abs 2
            have hd := div_le_div₀ (sq_nonneg _) hs3 (pow_pos hmH 3)
              (pow_le_pow_left₀ hmH.le hHp_lo 3)
            have hr : ((1 + 2 * MH ^ 3 * cA) * ε) ^ 2 / mH ^ 3 =
                ((1 + 2 * MH ^ 3 * cA) ^ 2 / mH ^ 3) * ε ^ 2 := by ring
            linarith
          have hsum_nn : 0 ≤ ((1 + cA) ^ 2 / mH + (1 + cA) ^ 2 / mH +
              (1 + 2 * MH ^ 3 * cA) ^ 2 / mH ^ 3) * ε ^ 2 := by positivity
          dsimp only [cEv]; linarith
      _ = cEv * ε ^ 2 := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  have hvq_le : (∫ p in (0 : ℝ)..1, vq p ^ 2) ≤ MH * Ev := by
    rw [show Ev = ∫ p in (0 : ℝ)..1,
        (transversePart Ω s (fun x p' ↦ h x p' - laminarHeightProfile Ω s p') q p ^ 2 /
          laminarDerivProfile Ω s p + vq p ^ 2 / laminarDerivProfile Ω s p +
          vp p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) from rfl,
      ← intervalIntegral.integral_const_mul]
    refine integral_mono_on zero_le_one ((hcvq.pow 2).intervalIntegrable_of_Icc zero_le_one)
      ((continuousOn_const.mul hEv_cont).intervalIntegrable_of_Icc zero_le_one) fun p hp ↦ ?_
    have hp_pos := hHp_pos p hp
    have h1 : vq p ^ 2 ≤ MH * (vq p ^ 2 / laminarDerivProfile Ω s p) := by
      have hrat : 1 ≤ MH / laminarDerivProfile Ω s p := (one_le_div hp_pos).mpr (hHp_b p hp).2
      have hmul := mul_le_mul_of_nonneg_left hrat (sq_nonneg (vq p))
      have hr : vq p ^ 2 * (MH / laminarDerivProfile Ω s p) =
          MH * (vq p ^ 2 / laminarDerivProfile Ω s p) := by ring
      linarith
    have hnn : 0 ≤ MH * (transversePart Ω s
        (fun x p' ↦ h x p' - laminarHeightProfile Ω s p') q p ^ 2 /
        laminarDerivProfile Ω s p + vp p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) := by positivity
    linarith
  have hvp_le : (∫ p in (0 : ℝ)..1, vp p ^ 2) ≤ MH ^ 3 * Ev := by
    rw [show Ev = ∫ p in (0 : ℝ)..1,
        (transversePart Ω s (fun x p' ↦ h x p' - laminarHeightProfile Ω s p') q p ^ 2 /
          laminarDerivProfile Ω s p + vq p ^ 2 / laminarDerivProfile Ω s p +
          vp p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) from rfl,
      ← intervalIntegral.integral_const_mul]
    refine integral_mono_on zero_le_one ((hcvp.pow 2).intervalIntegrable_of_Icc zero_le_one)
      ((continuousOn_const.mul hEv_cont).intervalIntegrable_of_Icc zero_le_one) fun p hp ↦ ?_
    have hp_pos := hHp_pos p hp
    have h1 : vp p ^ 2 ≤ MH ^ 3 * (vp p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) := by
      have hrat : 1 ≤ MH ^ 3 / (laminarDerivProfile Ω s p) ^ 3 :=
        (one_le_div (pow_pos hp_pos 3)).mpr (pow_le_pow_left₀ hp_pos.le (hHp_b p hp).2 3)
      have hmul := mul_le_mul_of_nonneg_left hrat (sq_nonneg (vp p))
      have hr : vp p ^ 2 * (MH ^ 3 / (laminarDerivProfile Ω s p) ^ 3) =
          MH ^ 3 * (vp p ^ 2 / (laminarDerivProfile Ω s p) ^ 3) := by ring
      linarith
    have hnn : 0 ≤ MH ^ 3 * (transversePart Ω s
        (fun x p' ↦ h x p' - laminarHeightProfile Ω s p') q p ^ 2 / laminarDerivProfile Ω s p +
        vq p ^ 2 / laminarDerivProfile Ω s p) := by positivity
    linarith
  have hEv_nn : 0 ≤ Ev := (slice_v1_sq_le_Ev hω hs hmH hHp_b hh q).1
  have hAq_by_P : |Aq| ≤ cAq1 * |P| + cAq2 * (ε * Real.sqrt Ev) := by
    have hm0eq := (single_wave_derivs_and_cont hω hs hh).2.1 q
    have hEA_le : |waveAmpError Ω s h q| ≤ (2 * ε / mH ^ 2) * (|Aq| + Real.sqrt (MH * Ev)) := by
      have hEA_cont_q : ContinuousOn (fun p ↦ criticalMode Ω s p *
          (stripDerivQ h q p * (stripDerivP h q p - laminarDerivProfile Ω s p) /
            (stripDerivP h q p * laminarDerivProfile Ω s p))) (Icc (0 : ℝ) 1) :=
        hcψ.mul ((hcQ.mul (hcP.sub hcHp)).div (hcP.mul hcHp) fun _ hp ↦
          mul_ne_zero (hh.stripDerivP_ne_zero hp) (hHp_pos _ hp).ne')
      have h1 : |waveAmpError Ω s h q| ≤
          (2 * ε / mH ^ 2) * ∫ p in (0 : ℝ)..1, |stripDerivQ h q p| := by
        rw [waveAmpError_apply, ← intervalIntegral.integral_const_mul]
        calc |∫ p in (0 : ℝ)..1, criticalMode Ω s p *
              (stripDerivQ h q p * (stripDerivP h q p - laminarDerivProfile Ω s p) /
                (stripDerivP h q p * laminarDerivProfile Ω s p))|
            ≤ ∫ p in (0 : ℝ)..1, |criticalMode Ω s p *
                (stripDerivQ h q p * (stripDerivP h q p - laminarDerivProfile Ω s p) /
                  (stripDerivP h q p * laminarDerivProfile Ω s p))| :=
              intervalIntegral.abs_integral_le_integral_abs zero_le_one
          _ ≤ ∫ p in (0 : ℝ)..1, (2 * ε / mH ^ 2) * |stripDerivQ h q p| := by
              refine integral_mono_on zero_le_one
                (hEA_cont_q.abs.intervalIntegrable_of_Icc zero_le_one)
                ((continuousOn_const.mul hcQ.abs).intervalIntegrable_of_Icc zero_le_one)
                fun p hp ↦ ?_
              have hψb : criticalMode Ω s p ∈ Icc (0 : ℝ) 1 := criticalMode_mem_Icc hΩ hs hp
              have hhp_pos : 0 < stripDerivP h q p := by linarith [(hhp_b p hp).1]
              have hHp_p : 0 < laminarDerivProfile Ω s p := hHp_pos p hp
              rw [abs_mul, abs_div, abs_mul, abs_mul, abs_of_nonneg hψb.1,
                abs_of_pos hhp_pos, abs_of_pos hHp_p]
              have hden : mH ^ 2 / 2 ≤ stripDerivP h q p * laminarDerivProfile Ω s p := by
                have := mul_le_mul (hhp_b p hp).1 (hHp_b p hp).1 hmH.le hhp_pos.le
                linarith
              have hfrac : |stripDerivQ h q p| * |stripDerivP h q p - laminarDerivProfile Ω s p| /
                  (stripDerivP h q p * laminarDerivProfile Ω s p) ≤
                  (|stripDerivQ h q p| * ε) / (mH ^ 2 / 2) :=
                div_le_div₀ (by positivity)
                  (mul_le_mul_of_nonneg_left (hsm p hp).2.2 (abs_nonneg _))
                  (by positivity) hden
              have hr : |stripDerivQ h q p| * ε / (mH ^ 2 / 2) =
                  (2 * ε / mH ^ 2) * |stripDerivQ h q p| := by field_simp [hmH.ne']
              have hfrac' : |stripDerivQ h q p| * |stripDerivP h q p - laminarDerivProfile Ω s p| /
                  (stripDerivP h q p * laminarDerivProfile Ω s p) ≤
                  (2 * ε / mH ^ 2) * |stripDerivQ h q p| := by linarith
              calc criticalMode Ω s p *
                    (|stripDerivQ h q p| * |stripDerivP h q p - laminarDerivProfile Ω s p| /
                      (stripDerivP h q p * laminarDerivProfile Ω s p))
                  ≤ 1 * ((2 * ε / mH ^ 2) * |stripDerivQ h q p|) :=
                    mul_le_mul hψb.2 hfrac' (by positivity) zero_le_one
                _ = (2 * ε / mH ^ 2) * |stripDerivQ h q p| := one_mul _
      have h2 : (∫ p in (0 : ℝ)..1, |stripDerivQ h q p|) ≤ |Aq| + Real.sqrt (MH * Ev) := by
        have hstep1 : (∫ p in (0 : ℝ)..1, |stripDerivQ h q p|) ≤
            (∫ _ in (0 : ℝ)..1, |Aq|) + (∫ p in (0 : ℝ)..1, |vq p|) := by
          have hvqa_i : IntervalIntegrable (fun p ↦ |vq p|) volume 0 1 :=
            hcvq.abs.intervalIntegrable_of_Icc zero_le_one
          rw [← integral_add intervalIntegrable_const hvqa_i]
          refine integral_mono_on zero_le_one (hcQ.abs.intervalIntegrable_of_Icc zero_le_one)
            ((continuousOn_const.add hcvq.abs).intervalIntegrable_of_Icc zero_le_one) fun p hp ↦ ?_
          have hψb : criticalMode Ω s p ∈ Icc (0 : ℝ) 1 := criticalMode_mem_Icc hΩ hs hp
          have heq : stripDerivQ h q p = Aq * criticalMode Ω s p + vq p := by dsimp only [vq]; ring
          rw [heq]
          have htri := abs_add_le (Aq * criticalMode Ω s p) (vq p)
          rw [abs_mul, abs_of_nonneg hψb.1] at htri
          have hmul : |Aq| * criticalMode Ω s p ≤ |Aq| * 1 :=
            mul_le_mul_of_nonneg_left hψb.2 (abs_nonneg Aq)
          linarith
        have hconst : (∫ _ in (0 : ℝ)..1, |Aq|) = |Aq| := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
        have hcs : (∫ p in (0 : ℝ)..1, |vq p|) ≤ Real.sqrt (MH * Ev) := by
          have hcs0 := abs_interval_mul_le_sqrt hcvq.abs (continuousOn_const (c := (1 : ℝ)))
          simp only [mul_one, sq_abs, one_pow, intervalIntegral.integral_const, sub_zero,
            smul_eq_mul, Real.sqrt_one] at hcs0
          have hnn : 0 ≤ ∫ p in (0 : ℝ)..1, |vq p| :=
            integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
          rw [abs_of_nonneg hnn] at hcs0
          exact hcs0.trans (Real.sqrt_le_sqrt hvq_le)
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hlow : m0Min * |Aq| ≤ |P| + |waveAmpError Ω s h q| := by
      have h1 : m0Min * |Aq| ≤ criticalModeNorm Ω s * |Aq| :=
        mul_le_mul_of_nonneg_right hm0_lo (abs_nonneg _)
      have h2 : criticalModeNorm Ω s * |Aq| = |P + waveAmpError Ω s h q| := by
        rw [← hm0eq, abs_mul, abs_of_pos hm0_pos]
      linarith [abs_add_le P (waveAmpError Ω s h q)]
    have hcoeff : 2 * ε / mH ^ 2 ≤ m0Min / 2 := by
      rw [div_le_iff₀ (pow_pos hmH 2)]; linarith
    have hhalf : (m0Min / 2) * |Aq| ≤ |P| + (2 * ε / mH ^ 2) * (Real.sqrt MH * Real.sqrt Ev) := by
      rw [Real.sqrt_mul hMH_pos.le] at hEA_le
      have hmul := mul_le_mul_of_nonneg_right hcoeff (abs_nonneg Aq)
      have hexp : 2 * ε / mH ^ 2 * (|Aq| + Real.sqrt MH * Real.sqrt Ev) =
          (2 * ε / mH ^ 2) * |Aq| + (2 * ε / mH ^ 2) * (Real.sqrt MH * Real.sqrt Ev) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hhalf (show (0 : ℝ) ≤ 2 / m0Min by positivity)
    have hlhs : 2 / m0Min * (m0Min / 2 * |Aq|) = |Aq| := by field_simp [hm0Min.ne']
    have hrhs : 2 / m0Min * (|P| + 2 * ε / mH ^ 2 * (Real.sqrt MH * Real.sqrt Ev)) =
        cAq1 * |P| + cAq2 * (ε * Real.sqrt Ev) := by
      dsimp only [cAq1, cAq2]; field_simp [hm0Min.ne', hmH.ne']; ring
    linarith
  have hwq_sq : (∫ p in (0 : ℝ)..1, (stripDerivQ h q p) ^ 2) ≤ cWq * (P ^ 2 + Ev) := by
    have h1 : (∫ p in (0 : ℝ)..1, (stripDerivQ h q p) ^ 2) ≤
        2 * Aq ^ 2 + 2 * (∫ p in (0 : ℝ)..1, vq p ^ 2) := by
      have hvq2_i : IntervalIntegrable (fun p ↦ vq p ^ 2) volume 0 1 :=
        (hcvq.pow 2).intervalIntegrable_of_Icc zero_le_one
      have hrhs_eq : 2 * Aq ^ 2 + 2 * (∫ p in (0 : ℝ)..1, vq p ^ 2) =
          ∫ p in (0 : ℝ)..1, (2 * Aq ^ 2 + 2 * vq p ^ 2) := by
        rw [integral_add intervalIntegrable_const (hvq2_i.const_mul 2),
          intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
          intervalIntegral.integral_const_mul]
      rw [hrhs_eq]
      refine integral_mono_on zero_le_one ((hcQ.pow 2).intervalIntegrable_of_Icc zero_le_one)
        ((continuousOn_const.add (continuousOn_const.mul (hcvq.pow 2))).intervalIntegrable_of_Icc
          zero_le_one) fun p hp ↦ ?_
      have hψb : criticalMode Ω s p ∈ Icc (0 : ℝ) 1 := criticalMode_mem_Icc hΩ hs hp
      have heq : stripDerivQ h q p = Aq * criticalMode Ω s p + vq p := by dsimp only [vq]; ring
      rw [heq]
      have hsq : (Aq * criticalMode Ω s p + vq p) ^ 2 ≤
          2 * (Aq * criticalMode Ω s p) ^ 2 + 2 * vq p ^ 2 := by
        have h0 := sq_nonneg (Aq * criticalMode Ω s p - vq p)
        have h1 : (Aq * criticalMode Ω s p - vq p) ^ 2 =
            2 * (Aq * criticalMode Ω s p) ^ 2 + 2 * vq p ^ 2 -
              (Aq * criticalMode Ω s p + vq p) ^ 2 := by ring
        linarith
      have hψ2 : criticalMode Ω s p ^ 2 ≤ 1 := by
        have h1 : criticalMode Ω s p ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ hψb.1 hψb.2 2
        linarith
      have hmul : (Aq * criticalMode Ω s p) ^ 2 ≤ Aq ^ 2 := by
        rw [mul_pow]; have := mul_le_mul_of_nonneg_left hψ2 (sq_nonneg Aq); linarith
      linarith
    have hAq2 : Aq ^ 2 ≤ 2 * cAq1 ^ 2 * P ^ 2 + 2 * cAq2 ^ 2 * Ev := by
      have hsq : |Aq| ^ 2 ≤ (cAq1 * |P| + cAq2 * (ε * Real.sqrt Ev)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hAq_by_P 2
      have h2 : (cAq1 * |P| + cAq2 * (ε * Real.sqrt Ev)) ^ 2 ≤
          2 * (cAq1 * |P|) ^ 2 + 2 * (cAq2 * (ε * Real.sqrt Ev)) ^ 2 := by
        have h0 := sq_nonneg (cAq1 * |P| - cAq2 * (ε * Real.sqrt Ev))
        have hd : (cAq1 * |P| - cAq2 * (ε * Real.sqrt Ev)) ^ 2 =
            2 * (cAq1 * |P|) ^ 2 + 2 * (cAq2 * (ε * Real.sqrt Ev)) ^ 2 -
              (cAq1 * |P| + cAq2 * (ε * Real.sqrt Ev)) ^ 2 := by ring
        linarith
      have h3 : (cAq2 * (ε * Real.sqrt Ev)) ^ 2 ≤ cAq2 ^ 2 * Ev := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hEv_nn]
        have hε2 : ε ^ 2 ≤ 1 := by have := pow_le_pow_left₀ hε₀.le hε_1 2; simpa using this
        have hmul := mul_le_mul_of_nonneg_left hε2 (sq_nonneg cAq2)
        have hmul2 := mul_le_mul_of_nonneg_right hmul hEv_nn
        linarith [show cAq2 ^ 2 * (ε ^ 2 * Ev) = (cAq2 ^ 2 * ε ^ 2) * Ev by ring]
      rw [sq_abs] at hsq
      have hP2 : (cAq1 * |P|) ^ 2 = cAq1 ^ 2 * P ^ 2 := by rw [mul_pow, sq_abs]
      linarith
    have hle1 : 4 * cAq1 ^ 2 ≤ cWq := le_max_left _ _
    have hle2 : 4 * cAq2 ^ 2 + 2 * MH ≤ cWq := le_max_right _ _
    have hm1 := mul_le_mul_of_nonneg_right hle1 (sq_nonneg P)
    have hm2 := mul_le_mul_of_nonneg_right hle2 hEv_nn
    linarith
  have hwp_sq : (∫ p in (0 : ℝ)..1, (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2) ≤
      cWp * (A ^ 2 + Ev) := by
    have h1 : (∫ p in (0 : ℝ)..1, (stripDerivP h q p - laminarDerivProfile Ω s p) ^ 2) ≤
        8 * MH ^ 6 * A ^ 2 + 2 * (∫ p in (0 : ℝ)..1, vp p ^ 2) := by
      have hvp2_i : IntervalIntegrable (fun p ↦ vp p ^ 2) volume 0 1 :=
        (hcvp.pow 2).intervalIntegrable_of_Icc zero_le_one
      have hrhs_eq : 8 * MH ^ 6 * A ^ 2 + 2 * (∫ p in (0 : ℝ)..1, vp p ^ 2) =
          ∫ p in (0 : ℝ)..1, (8 * MH ^ 6 * A ^ 2 + 2 * vp p ^ 2) := by
        rw [integral_add intervalIntegrable_const (hvp2_i.const_mul 2),
          intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
          intervalIntegral.integral_const_mul]
      rw [hrhs_eq]
      refine integral_mono_on zero_le_one
        (((hcP.sub hcHp).pow 2).intervalIntegrable_of_Icc zero_le_one)
        ((continuousOn_const.add (continuousOn_const.mul (hcvp.pow 2))).intervalIntegrable_of_Icc
          zero_le_one) fun p hp ↦ ?_
      have heq : stripDerivP h q p - laminarDerivProfile Ω s p =
          A * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s) + vp p := by
        dsimp only [vp]; ring
      rw [heq]
      have hsq : (A * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s) +
          vp p) ^ 2 ≤
          2 * (A * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 2 +
            2 * vp p ^ 2 := by
        have h0 := sq_nonneg (A * ((laminarDerivProfile Ω s p) ^ 3 /
          laminarDispersionIntegral Ω s) - vp p)
        have hd : (A * ((laminarDerivProfile Ω s p) ^ 3 /
            laminarDispersionIntegral Ω s) - vp p) ^ 2 =
            2 * (A * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 2 +
              2 * vp p ^ 2 -
              (A * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s) +
                vp p) ^ 2 := by
          ring
        linarith
      have hrat : (laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s ≤ 2 * MH ^ 3 := by
        rw [div_le_iff₀ hIpos]
        have h3 : (laminarDerivProfile Ω s p) ^ 3 ≤ MH ^ 3 :=
          pow_le_pow_left₀ (hHp_pos p hp).le (hHp_b p hp).2 3
        have hm := mul_le_mul_of_nonneg_left hI_lo (show (0 : ℝ) ≤ 2 * MH ^ 3 by positivity)
        linarith
      have hrat2 : ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s) ^ 2 ≤
          4 * MH ^ 6 := by
        have hnn : 0 ≤ (laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s :=
          div_nonneg (pow_nonneg (hHp_pos p hp).le 3) hIpos.le
        have := pow_le_pow_left₀ hnn hrat 2
        linarith [show (2 * MH ^ 3) ^ 2 = 4 * MH ^ 6 by ring]
      have hmul : (A * ((laminarDerivProfile Ω s p) ^ 3 / laminarDispersionIntegral Ω s)) ^ 2 ≤
          4 * MH ^ 6 * A ^ 2 := by
        rw [mul_pow]
        have := mul_le_mul_of_nonneg_left hrat2 (sq_nonneg A); linarith
      linarith
    have hle1 : 8 * MH ^ 6 ≤ cWp := le_max_left _ _
    have hle2 : 2 * MH ^ 3 ≤ cWp := le_max_right _ _
    have hm1 := mul_le_mul_of_nonneg_right hle1 (sq_nonneg A)
    have hm2 := mul_le_mul_of_nonneg_right hle2 hEv_nn
    linarith
  have hcA_le : cA ≤ C := by
    dsimp only [C]
    linarith [le_max_left cA cP, le_max_left (max cA cP) (max cEv cAq1),
      le_max_left (max (max cA cP) (max cEv cAq1)) (max cAq2 cWq),
      le_max_left (max (max (max cA cP) (max cEv cAq1)) (max cAq2 cWq)) cWp]
  have hcP_le : cP ≤ C := by
    dsimp only [C]
    linarith [le_max_right cA cP, le_max_left (max cA cP) (max cEv cAq1),
      le_max_left (max (max cA cP) (max cEv cAq1)) (max cAq2 cWq),
      le_max_left (max (max (max cA cP) (max cEv cAq1)) (max cAq2 cWq)) cWp]
  have hcEv_le : cEv ≤ C := by
    dsimp only [C]
    linarith [le_max_left cEv cAq1, le_max_right (max cA cP) (max cEv cAq1),
      le_max_left (max (max cA cP) (max cEv cAq1)) (max cAq2 cWq),
      le_max_left (max (max (max cA cP) (max cEv cAq1)) (max cAq2 cWq)) cWp]
  have hcAq1_le : cAq1 ≤ C := by
    dsimp only [C]
    linarith [le_max_right cEv cAq1, le_max_right (max cA cP) (max cEv cAq1),
      le_max_left (max (max cA cP) (max cEv cAq1)) (max cAq2 cWq),
      le_max_left (max (max (max cA cP) (max cEv cAq1)) (max cAq2 cWq)) cWp]
  have hcAq2_le : cAq2 ≤ C := by
    dsimp only [C]
    linarith [le_max_left cAq2 cWq,
      le_max_right (max (max cA cP) (max cEv cAq1)) (max cAq2 cWq),
      le_max_left (max (max (max cA cP) (max cEv cAq1)) (max cAq2 cWq)) cWp]
  have hcWq_le : cWq ≤ C := by
    dsimp only [C]
    linarith [le_max_right cAq2 cWq,
      le_max_right (max (max cA cP) (max cEv cAq1)) (max cAq2 cWq),
      le_max_left (max (max (max cA cP) (max cEv cAq1)) (max cAq2 cWq)) cWp]
  have hcWp_le : cWp ≤ C := by
    dsimp only [C]
    linarith [le_max_right (max (max (max cA cP) (max cEv cAq1)) (max cAq2 cWq)) cWp]
  refine ⟨hhp_b, hA_b.trans (mul_le_mul_of_nonneg_right hcA_le hε₀.le),
    hAq_b.trans (mul_le_mul_of_nonneg_right hcA_le hε₀.le),
    hP_b.trans (mul_le_mul_of_nonneg_right hcP_le hε₀.le),
    hEv_b.trans (mul_le_mul_of_nonneg_right hcEv_le (sq_nonneg ε)),
    hvq_le, hvp_le, ?_,
    hwq_sq.trans (mul_le_mul_of_nonneg_right hcWq_le (by positivity)),
    hwp_sq.trans (mul_le_mul_of_nonneg_right hcWp_le (by positivity))⟩
  have h1 := mul_le_mul_of_nonneg_right hcAq1_le (abs_nonneg P)
  have h2 := mul_le_mul_of_nonneg_right hcAq2_le (mul_nonneg hε₀.le (Real.sqrt_nonneg Ev))
  linarith

end SingleWaveEquations

end WaterWave
