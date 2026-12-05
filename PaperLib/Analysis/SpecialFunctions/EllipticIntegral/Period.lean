/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Complex Elliptic Period Integrals, Picard-Fuchs System, and Global Legendre Relation

Holomorphic period integrals of $\mathrm{d}x / y$ and $x\,\mathrm{d}x / y$ on the Legendre curve
$y^2 = x(x - 1)(x - \lambda)$ over $\mathbb{C} \setminus [0, \infty)$
(`PaperLib.EllipticIntegral.slitCut`), proving integrability, real-axis bridges, Schwarz
reflection, dominated differentiation, strict
complex differentiability, the global Picard-Fuchs ODE system, the global Legendre relation
$\omega_1(\lambda)\Phi_2(\lambda) - \omega_2(\lambda)\Phi_1(\lambda) = 8\pi\mathrm{i}$,
Gamma/Beta evaluations, the square-torus period-ratio inequality at $\lambda = -1$, and linear
elimination for conjugate-period systems.

## Main declarations

- `slitCut`, `isOpen_slitCut`, `isConnected_slitCut`, `exists_ball_subset_slitCut_norm_ge`:
  slit domain and uniform local slit-plane bounds.
- `omega1`, `phi1`, `omega2`, `phi2`, `omega1Real`, `phi1Real`, `omega2Imag`, `phi2Imag`:
  complex/real periods, real bridges, conjugation symmetries, and sign properties.
- `hasDerivAt_omega1`..`hasDerivAt_phi2`, `hasStrictDerivAt_omega1`..`hasStrictDerivAt_phi2`,
  `picardFuchs_omega1`..`picardFuchs_phi2`, `legendreWronskian`, `legendre_relation`:
  Picard-Fuchs ODEs, strict complex derivatives, and global Legendre relation.
- `omega1Real_neg_one`, `phi1Real_neg_one`, `neg_phi1Real_neg_one_lt_half_omega1Real`,
  `hasStrictDerivAt_omega1_neg_one`..`hasStrictDerivAt_phi2_neg_one`,
  `hasStrictDerivAt_omega1Real_neg_one`..`hasStrictDerivAt_phi2Imag_neg_one`,
  `eq_zero_of_linear_comb_periods_eq_zero`, `eq_zero_of_conj_period_relation`:
  square-torus evaluations, strict derivatives at $-1$, and conjugate-period linear algebra.
-/

public section

namespace PaperLib.EllipticIntegral

open MeasureTheory Filter Topology

/-! ### Section 1: The Slit Domain and Uniform Slit-Plane Bounds -/

/-- The slit plane $\mathbb{C} \setminus [0, \infty)$ for the Legendre period integrals. -/
def slitCut : Set ℂ := {lam : ℂ | lam.im ≠ 0 ∨ lam.re < 0}

lemma slitCut_def : slitCut = {lam : ℂ | lam.im ≠ 0 ∨ lam.re < 0} := by rfl

@[simp, grind =] lemma mem_slitCut {lam : ℂ} : lam ∈ slitCut ↔ lam.im ≠ 0 ∨ lam.re < 0 := Iff.rfl

lemma neg_one_mem_slitCut : (-1 : ℂ) ∈ slitCut := Or.inr (by norm_num)

lemma I_mem_slitCut : Complex.I ∈ slitCut := Or.inl (by norm_num)

lemma zero_not_mem_slitCut : (0 : ℂ) ∉ slitCut := by simp

lemma one_not_mem_slitCut : (1 : ℂ) ∉ slitCut := by simp

lemma ofReal_mem_slitCut_of_neg {lam : ℝ} (h : lam < 0) : (lam : ℂ) ∈ slitCut :=
  Or.inr (by simpa using h)

lemma conj_mem_slitCut {lam : ℂ} (h : lam ∈ slitCut) : starRingEnd ℂ lam ∈ slitCut :=
  h.imp (by simp) (by simp)

lemma ne_zero_of_mem_slitCut {lam : ℂ} (h : lam ∈ slitCut) : lam ≠ 0 :=
  fun h0 ↦ zero_not_mem_slitCut (h0 ▸ h)

lemma ne_one_of_mem_slitCut {lam : ℂ} (h : lam ∈ slitCut) : lam ≠ 1 :=
  fun h1 ↦ one_not_mem_slitCut (h1 ▸ h)

/-- The slit domain `slitCut` is open in `ℂ`. -/
theorem isOpen_slitCut : IsOpen slitCut :=
  (isOpen_ne.preimage Complex.continuous_im).union (isOpen_Iio.preimage Complex.continuous_re)

/-- The slit domain `slitCut` is connected in `ℂ`. -/
theorem isConnected_slitCut : IsConnected slitCut := by
  have hP : IsConnected {z : ℂ | 0 < z.im} := ⟨⟨Complex.I, by simp⟩,
    (convex_halfSpace_gt Complex.imCLM.toLinearMap.isLinear 0).isPreconnected⟩
  have hN : IsConnected {z : ℂ | z.im < 0} := ⟨⟨-Complex.I, by simp⟩,
    (convex_halfSpace_lt Complex.imCLM.toLinearMap.isLinear 0).isPreconnected⟩
  have hL : IsConnected {z : ℂ | z.re < 0} := ⟨⟨-1, by simp⟩,
    (convex_halfSpace_lt Complex.reCLM.toLinearMap.isLinear 0).isPreconnected⟩
  convert (hP.union ⟨-1 + Complex.I, by simp, by simp⟩ hL).union
    ⟨-1 - Complex.I, Or.inr (by simp), by simp⟩ hN using 1
  ext z; simp only [Set.mem_union, Set.mem_ofPred_eq, mem_slitCut]
  exact ⟨fun | .inl h => (lt_or_gt_of_ne h).elim .inr (.inl ∘ .inl) | .inr h => .inl (.inr h),
    fun | .inl (.inl h) => .inl h.ne' | .inl (.inr h) => .inr h | .inr h => .inl h.ne⟩

/-- For $\lambda \in \mathrm{slitCut}$ and $t \ge 0$, $1 - t\lambda \in \mathrm{slitPlane}$. -/
theorem one_sub_mul_mem_slitPlane {lam : ℂ} (hlam : lam ∈ slitCut) {t : ℝ} (ht : 0 ≤ t) :
    1 - (t : ℂ) * lam ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases eq_or_lt_of_le ht with rfl | ht'
  · exact Or.inl (by simp)
  · exact hlam.elim (fun h ↦ Or.inr (by simp [h, ht'.ne'])) fun h ↦ Or.inl (by
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]; nlinarith)

/-- For $\lambda \in \mathrm{slitCut}$ and $t \ge 0$, $t - \lambda \in \mathrm{slitPlane}$. -/
theorem ofReal_sub_mem_slitPlane {lam : ℂ} (hlam : lam ∈ slitCut) {t : ℝ} (ht : 0 ≤ t) :
    (t : ℂ) - lam ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  exact hlam.elim (fun h ↦ Or.inr (by simp [h]))
    (fun h ↦ Or.inl (by simp only [Complex.sub_re, Complex.ofReal_re]; linarith))

/-- Uniform local lower bound on $\|1 - t\lambda\|$ and $\|t - \lambda\|$ on a ball in `slitCut`. -/
theorem exists_ball_subset_slitCut_norm_ge {lam₀ : ℂ} (hlam₀ : lam₀ ∈ slitCut) :
    ∃ r > 0, ∃ δ > 0, Metric.ball lam₀ r ⊆ slitCut ∧
      ∀ lam ∈ Metric.ball lam₀ r, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        δ ≤ ‖1 - (t : ℂ) * lam‖ ∧ δ ≤ ‖(t : ℂ) - lam‖ := by
  obtain ⟨r₁, hr₁, hsub₁⟩ := Metric.isOpen_iff.mp isOpen_slitCut lam₀ hlam₀
  let φ : ℝ → ℝ := fun t ↦ min ‖1 - (t : ℂ) * lam₀‖ ‖(t : ℂ) - lam₀‖
  have hφ : Continuous φ :=
    (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).norm.min
      (Complex.continuous_ofReal.sub continuous_const).norm
  obtain ⟨t₀, ht₀, hmin⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn ⟨0, by norm_num⟩ hφ.continuousOn
  have hm : 0 < φ t₀ := lt_min
    (norm_pos_iff.mpr (Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane hlam₀ ht₀.1)))
    (norm_pos_iff.mpr (Complex.slitPlane_ne_zero (ofReal_sub_mem_slitPlane hlam₀ ht₀.1)))
  refine ⟨min r₁ (φ t₀ / 2), lt_min hr₁ (half_pos hm), φ t₀ / 2, half_pos hm,
    (Metric.ball_subset_ball (min_le_left _ _)).trans hsub₁, fun lam hlam t ht ↦ ?_⟩
  have hdist : ‖lam - lam₀‖ < φ t₀ / 2 :=
    (Complex.dist_eq lam lam₀ ▸ Metric.mem_ball.mp hlam).trans_le (min_le_right _ _)
  have hle : φ t₀ ≤ φ t := hmin ht
  have h1 : ‖(1 - (t : ℂ) * lam₀) - (1 - (t : ℂ) * lam)‖ ≤ ‖lam - lam₀‖ := by
    rw [show (1 - (t : ℂ) * lam₀) - (1 - (t : ℂ) * lam) = (t : ℂ) * (lam - lam₀) by ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have h2 : ‖((t : ℂ) - lam₀) - ((t : ℂ) - lam)‖ = ‖lam - lam₀‖ := by congr 1; ring
  exact ⟨by linarith [norm_sub_norm_le (1 - (t : ℂ) * lam₀) (1 - (t : ℂ) * lam),
      min_le_left ‖1 - (t : ℂ) * lam₀‖ ‖(t : ℂ) - lam₀‖],
    by linarith [norm_sub_norm_le ((t : ℂ) - lam₀) ((t : ℂ) - lam),
      min_le_right ‖1 - (t : ℂ) * lam₀‖ ‖(t : ℂ) - lam₀‖]⟩

/-! ### Section 2: Period Integrals, Integrability, Real Bridges, Conjugation, and Positivity -/

/-- The first-kind real-cycle period $\omega_1(\lambda)$ on $y^2 = x(x - 1)(x - \lambda)$. -/
noncomputable def omega1 (lam : ℂ) : ℂ :=
  2 * ∫ t in (0 : ℝ)..1,
    (((t * (1 - t)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (1 - (t : ℂ) * lam) ^ (-(1 / 2 : ℂ))

/-- The second-kind real-cycle period $\Phi_1(\lambda)$ on $y^2 = x(x - 1)(x - \lambda)$. -/
noncomputable def phi1 (lam : ℂ) : ℂ :=
  2 * lam * ∫ t in (0 : ℝ)..1,
    (((t * (1 - t)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (t : ℂ) * (1 - (t : ℂ) * lam) ^ (-(1 / 2 : ℂ))

/-- The first-kind imaginary-cycle period $\omega_2(\lambda)$ on $y^2 = x(x - 1)(x - \lambda)$. -/
noncomputable def omega2 (lam : ℂ) : ℂ :=
  2 * Complex.I * ∫ x in (0 : ℝ)..1,
    (((x * (1 - x)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((x : ℂ) - lam) ^ (-(1 / 2 : ℂ))

/-- The second-kind imaginary-cycle period $\Phi_2(\lambda)$ on $y^2 = x(x - 1)(x - \lambda)$. -/
noncomputable def phi2 (lam : ℂ) : ℂ :=
  2 * Complex.I * ∫ x in (0 : ℝ)..1,
    (((x * (1 - x)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (x : ℂ) * ((x : ℂ) - lam) ^ (-(1 / 2 : ℂ))

lemma omega1_def (lam : ℂ) : omega1 lam = 2 * ∫ t in (0 : ℝ)..1,
    (((t * (1 - t)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (1 - (t : ℂ) * lam) ^ (-(1 / 2 : ℂ)) := by rfl

lemma phi1_def (lam : ℂ) : phi1 lam = 2 * lam * ∫ t in (0 : ℝ)..1, (((t * (1 - t)) ^
    (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (t : ℂ) * (1 - (t : ℂ) * lam) ^ (-(1 / 2 : ℂ)) := by rfl

lemma omega2_def (lam : ℂ) : omega2 lam = 2 * Complex.I * ∫ x in (0 : ℝ)..1,
    (((x * (1 - x)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((x : ℂ) - lam) ^ (-(1 / 2 : ℂ)) := by rfl

lemma phi2_def (lam : ℂ) : phi2 lam = 2 * Complex.I * ∫ x in (0 : ℝ)..1,
    (((x * (1 - x)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (x : ℂ) * ((x : ℂ) - lam) ^ (-(1 / 2 : ℂ)) := by
  rfl

/-- Real-valued representation of $\omega_1(\lambda)$ for $\lambda < 0$. -/
noncomputable def omega1Real (lam : ℝ) : ℝ :=
  2 * ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ (-(1 / 2 : ℝ)) * (1 - t * lam) ^ (-(1 / 2 : ℝ))

/-- Real-valued representation of $\Phi_1(\lambda)$ for $\lambda < 0$. -/
noncomputable def phi1Real (lam : ℝ) : ℝ :=
  2 * lam * ∫ t in (0 : ℝ)..1,
    (t * (1 - t)) ^ (-(1 / 2 : ℝ)) * t * (1 - t * lam) ^ (-(1 / 2 : ℝ))

/-- Real-valued imaginary part of $\omega_2(\lambda)$ for $\lambda < 0$. -/
noncomputable def omega2Imag (lam : ℝ) : ℝ :=
  2 * ∫ x in (0 : ℝ)..1, (x * (1 - x)) ^ (-(1 / 2 : ℝ)) * (x - lam) ^ (-(1 / 2 : ℝ))

/-- Real-valued imaginary part of $\Phi_2(\lambda)$ for $\lambda < 0$. -/
noncomputable def phi2Imag (lam : ℝ) : ℝ :=
  2 * ∫ x in (0 : ℝ)..1, (x * (1 - x)) ^ (-(1 / 2 : ℝ)) * x * (x - lam) ^ (-(1 / 2 : ℝ))

lemma omega1Real_def (lam : ℝ) : omega1Real lam =
    2 * ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ (-(1 / 2 : ℝ)) * (1 - t * lam) ^ (-(1 / 2 : ℝ)) := by rfl

lemma phi1Real_def (lam : ℝ) : phi1Real lam = 2 * lam * ∫ t in (0 : ℝ)..1,
    (t * (1 - t)) ^ (-(1 / 2 : ℝ)) * t * (1 - t * lam) ^ (-(1 / 2 : ℝ)) := by rfl

lemma omega2Imag_def (lam : ℝ) : omega2Imag lam =
    2 * ∫ x in (0 : ℝ)..1, (x * (1 - x)) ^ (-(1 / 2 : ℝ)) * (x - lam) ^ (-(1 / 2 : ℝ)) := by rfl

lemma phi2Imag_def (lam : ℝ) : phi2Imag lam =
    2 * ∫ x in (0 : ℝ)..1, (x * (1 - x)) ^ (-(1 / 2 : ℝ)) * x * (x - lam) ^ (-(1 / 2 : ℝ)) := by rfl

private noncomputable abbrev wt (t : ℝ) : ℝ := (t * (1 - t)) ^ (-(1 / 2 : ℝ))

private lemma cpow_neg_half_eq_mul {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    w ^ (-(1 / 2 : ℂ)) = w * w ^ (-(3 / 2 : ℂ)) := by
  conv_lhs => rw [show (-(1 / 2 : ℂ)) = 1 + (-(3 / 2 : ℂ)) by ring]
  rw [Complex.cpow_add _ _ (Complex.slitPlane_ne_zero hw), Complex.cpow_one]

private lemma intervalIntegrable_weight : IntervalIntegrable wt volume 0 1 := by
  have hLeft : IntervalIntegrable wt volume 0 (1 / 2) := by
    refine ((intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ))
      (by norm_num)).mul_continuousOn (ContinuousOn.rpow_const
        (by fun_prop : ContinuousOn (fun x : ℝ ↦ 1 - x) _) fun _ hx ↦ by
          rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
          exact Or.inl (sub_ne_zero.mpr (by linarith [hx.2])))).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun _ ht ↦ by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
        exact (Real.mul_rpow ht.1.le (by linarith [ht.2])).symm))
  have hcomp := hLeft.comp_sub_left 1
  rw [show (1 : ℝ) - 0 = 1 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hcomp
  exact hLeft.trans (hcomp.symm.congr_ae (Eventually.of_forall fun _ ↦ by
    simp only [wt]; congr 1; ring))

private lemma intervalIntegrable_wt_real {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) :
    IntervalIntegrable (fun t : ℝ ↦ wt t * h t) volume 0 1 :=
  intervalIntegrable_weight.mul_continuousOn (by rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)])

private lemma intervalIntegrable_wt_c {h : ℝ → ℂ} (hh : ContinuousOn h (Set.Icc 0 1)) :
    IntervalIntegrable (fun t : ℝ ↦ (wt t : ℂ) * h t) volume 0 1 := by
  have hw : IntervalIntegrable (fun t : ℝ ↦ (wt t : ℂ)) volume 0 1 :=
    ⟨Complex.ofRealCLM.integrable_comp intervalIntegrable_weight.1,
      Complex.ofRealCLM.integrable_comp intervalIntegrable_weight.2⟩
  exact hw.mul_continuousOn (by rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)])

private lemma intervalIntegrable_wt_mul_c {p h : ℝ → ℂ} (hp : ContinuousOn p (Set.Icc 0 1))
    (hh : ContinuousOn h (Set.Icc 0 1)) :
    IntervalIntegrable (fun t : ℝ ↦ (wt t : ℂ) * p t * h t) volume 0 1 := by
  simpa only [mul_assoc] using intervalIntegrable_wt_c (hp.fun_mul hh)

private lemma contOn_one_sub_cpow {lam : ℂ} (hlam : lam ∈ slitCut) (s : ℂ) :
    ContinuousOn (fun t : ℝ ↦ (1 - (t : ℂ) * lam) ^ s) (Set.Icc 0 1) := fun _ ht ↦
  (ContinuousAt.cpow (continuousAt_const.sub (Complex.continuous_ofReal.continuousAt.mul
    continuousAt_const)) continuousAt_const
    (Complex.mem_slitPlane_iff.mp (one_sub_mul_mem_slitPlane hlam ht.1))).continuousWithinAt

private lemma contOn_sub_cpow {lam : ℂ} (hlam : lam ∈ slitCut) (s : ℂ) :
    ContinuousOn (fun x : ℝ ↦ ((x : ℂ) - lam) ^ s) (Set.Icc 0 1) := fun _ hx ↦
  (ContinuousAt.cpow (Complex.continuous_ofReal.continuousAt.sub continuousAt_const)
    continuousAt_const
    (Complex.mem_slitPlane_iff.mp (ofReal_sub_mem_slitPlane hlam hx.1))).continuousWithinAt

/-- Interval integrability of the `omega1` integrand on `[0, 1]`. -/
theorem intervalIntegrable_omega1_integrand {lam : ℂ} (hlam : lam ∈ slitCut) :
    IntervalIntegrable (fun t : ℝ ↦ (((t * (1 - t)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      (1 - (t : ℂ) * lam) ^ (-(1 / 2 : ℂ))) volume 0 1 :=
  intervalIntegrable_wt_c (contOn_one_sub_cpow hlam _)

/-- Interval integrability of the `phi1` integrand on `[0, 1]`. -/
theorem intervalIntegrable_phi1_integrand {lam : ℂ} (hlam : lam ∈ slitCut) :
    IntervalIntegrable (fun t : ℝ ↦ (((t * (1 - t)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      (t : ℂ) * (1 - (t : ℂ) * lam) ^ (-(1 / 2 : ℂ))) volume 0 1 :=
  intervalIntegrable_wt_mul_c Complex.continuous_ofReal.continuousOn (contOn_one_sub_cpow hlam _)

/-- Interval integrability of the `omega2` integrand on `[0, 1]`. -/
theorem intervalIntegrable_omega2_integrand {lam : ℂ} (hlam : lam ∈ slitCut) :
    IntervalIntegrable (fun x : ℝ ↦ (((x * (1 - x)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      ((x : ℂ) - lam) ^ (-(1 / 2 : ℂ))) volume 0 1 :=
  intervalIntegrable_wt_c (contOn_sub_cpow hlam _)

/-- Interval integrability of the `phi2` integrand on `[0, 1]`. -/
theorem intervalIntegrable_phi2_integrand {lam : ℂ} (hlam : lam ∈ slitCut) :
    IntervalIntegrable (fun x : ℝ ↦ (((x * (1 - x)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      (x : ℂ) * ((x : ℂ) - lam) ^ (-(1 / 2 : ℂ))) volume 0 1 :=
  intervalIntegrable_wt_mul_c Complex.continuous_ofReal.continuousOn (contOn_sub_cpow hlam _)

/-- Interval integrability of the `deriv omega1` integrand on `[0, 1]`. -/
theorem intervalIntegrable_omega1_deriv_integrand {lam : ℂ} (hlam : lam ∈ slitCut) :
    IntervalIntegrable (fun t : ℝ ↦ (((t * (1 - t)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      (t : ℂ) * (1 - (t : ℂ) * lam) ^ (-(3 / 2 : ℂ))) volume 0 1 :=
  intervalIntegrable_wt_mul_c Complex.continuous_ofReal.continuousOn (contOn_one_sub_cpow hlam _)

/-- Interval integrability of the `deriv phi1` integrand on `[0, 1]`. -/
theorem intervalIntegrable_phi1_deriv_integrand {lam : ℂ} (hlam : lam ∈ slitCut) :
    IntervalIntegrable (fun t : ℝ ↦ (((t * (1 - t)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      (2 * (t : ℂ) - lam * (t : ℂ) ^ 2) * (1 - (t : ℂ) * lam) ^ (-(3 / 2 : ℂ))) volume 0 1 :=
  intervalIntegrable_wt_mul_c (by fun_prop) (contOn_one_sub_cpow hlam _)

/-- Interval integrability of the `deriv omega2` integrand on `[0, 1]`. -/
theorem intervalIntegrable_omega2_deriv_integrand {lam : ℂ} (hlam : lam ∈ slitCut) :
    IntervalIntegrable (fun x : ℝ ↦ (((x * (1 - x)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      ((x : ℂ) - lam) ^ (-(3 / 2 : ℂ))) volume 0 1 :=
  intervalIntegrable_wt_c (contOn_sub_cpow hlam _)

/-- Interval integrability of the `deriv phi2` integrand on `[0, 1]`. -/
theorem intervalIntegrable_phi2_deriv_integrand {lam : ℂ} (hlam : lam ∈ slitCut) :
    IntervalIntegrable (fun x : ℝ ↦ (((x * (1 - x)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      (x : ℂ) * ((x : ℂ) - lam) ^ (-(3 / 2 : ℂ))) volume 0 1 :=
  intervalIntegrable_wt_mul_c Complex.continuous_ofReal.continuousOn (contOn_sub_cpow hlam _)

private lemma integral_wt_ofReal_eq {p q : ℝ → ℝ} (hq : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ q t) :
    ∫ t in (0 : ℝ)..1, (wt t : ℂ) * (p t : ℂ) * ((q t : ℂ)) ^ (-(1 / 2 : ℂ)) =
      ((∫ t in (0 : ℝ)..1, wt t * p t * (q t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (hq t ht), ← Complex.ofReal_mul, ← Complex.ofReal_mul]

/-- For real $\lambda < 0$, `omega1 (lam : ℂ) = omega1Real lam`. -/
theorem omega1_ofReal {lam : ℝ} (h : lam < 0) : omega1 (lam : ℂ) = (omega1Real lam : ℂ) := by
  rw [omega1_def, omega1Real_def, Complex.ofReal_mul, Complex.ofReal_ofNat]; congr 1
  simpa [wt, Complex.ofReal_sub, Complex.ofReal_mul] using integral_wt_ofReal_eq (p := fun _ ↦ 1)
    (q := fun t ↦ 1 - t * lam) (fun _ ht ↦ by nlinarith [ht.1])

/-- For real $\lambda < 0$, `phi1 (lam : ℂ) = phi1Real lam`. -/
theorem phi1_ofReal {lam : ℝ} (h : lam < 0) : phi1 (lam : ℂ) = (phi1Real lam : ℂ) := by
  rw [phi1_def, phi1Real_def, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]; congr 1
  simpa [wt, Complex.ofReal_sub, Complex.ofReal_mul] using
    integral_wt_ofReal_eq (p := id) (q := fun t ↦ 1 - t * lam) (fun _ ht ↦ by nlinarith [ht.1])

/-- For real $\lambda < 0$, `omega2 (lam : ℂ) = Complex.I * omega2Imag lam`. -/
theorem omega2_ofReal {lam : ℝ} (h : lam < 0) :
    omega2 (lam : ℂ) = Complex.I * (omega2Imag lam : ℂ) := by
  rw [omega2_def, omega2Imag_def, Complex.ofReal_mul, Complex.ofReal_ofNat, ← mul_assoc,
    mul_comm Complex.I (2 : ℂ)]; congr 1
  simpa [wt, Complex.ofReal_sub] using
    integral_wt_ofReal_eq (p := fun _ ↦ 1) (q := fun x ↦ x - lam) (fun _ hx ↦ by linarith [hx.1])

/-- For real $\lambda < 0$, `phi2 (lam : ℂ) = Complex.I * phi2Imag lam`. -/
theorem phi2_ofReal {lam : ℝ} (h : lam < 0) :
    phi2 (lam : ℂ) = Complex.I * (phi2Imag lam : ℂ) := by
  rw [phi2_def, phi2Imag_def, Complex.ofReal_mul, Complex.ofReal_ofNat, ← mul_assoc,
    mul_comm Complex.I (2 : ℂ)]; congr 1
  simpa [wt, Complex.ofReal_sub] using
    integral_wt_ofReal_eq (p := id) (q := fun x ↦ x - lam) (fun _ hx ↦ by linarith [hx.1])

private lemma rpow_cubic_scale {lam t : ℝ} (h : lam < 0) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    (t * lam * (t * lam - 1) * (t * lam - lam)) ^ (-(1 / 2 : ℝ)) =
      (-lam)⁻¹ * (wt t * (1 - t * lam) ^ (-(1 / 2 : ℝ))) := by
  have h1 : 0 ≤ t * (1 - t) := mul_nonneg ht.1.le (sub_nonneg.mpr ht.2)
  have h2 : 0 ≤ 1 - t * lam := by nlinarith [ht.1]
  rw [show t * lam * (t * lam - 1) * (t * lam - lam) =
      (-lam) ^ 2 * (t * (1 - t) * (1 - t * lam)) by ring,
    Real.mul_rpow (by positivity) (mul_nonneg h1 h2), ← Real.rpow_natCast (-lam) 2,
    ← Real.rpow_mul (by linarith : 0 ≤ -lam), show (2 : ℕ) * (-(1 / 2 : ℝ)) = -1 by norm_num,
    Real.rpow_neg_one, Real.mul_rpow h1 h2]

private lemma integral_Icc_neg_sub {lam : ℝ} (h : lam < 0) (f : ℝ → ℝ) :
    ∫ x in lam..0, f x = (-lam) * ∫ t in (0 : ℝ)..1, f (t * lam) := by
  have hsub := intervalIntegral.integral_comp_mul_right f h.ne (a := 1) (b := 0)
  simp only [one_mul, zero_mul, smul_eq_mul] at hsub
  rw [intervalIntegral.integral_symm 1 0, mul_neg, neg_mul, neg_neg]
  have hmul := (congrArg (lam * ·) hsub).symm
  simp only [← mul_assoc, mul_inv_cancel₀ h.ne, one_mul] at hmul; exact hmul

/-- Change-of-variables bridge for $\omega_1(\lambda)$ ($\lambda < 0$). -/
theorem omega1Real_eq_integral_Icc_neg {lam : ℝ} (h : lam < 0) :
    omega1Real lam = 2 * ∫ x in lam..0, (x * (x - 1) * (x - lam)) ^ (-(1 / 2 : ℝ)) := by
  rw [omega1Real_def, integral_Icc_neg_sub h, ← intervalIntegral.integral_const_mul (-lam)]
  congr 1; refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun _ ht ↦ ?_)
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  rw [rpow_cubic_scale h ht, ← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul]

/-- Change-of-variables bridge for $\Phi_1(\lambda)$ ($\lambda < 0$). -/
theorem phi1Real_eq_integral_Icc_neg {lam : ℝ} (h : lam < 0) :
    phi1Real lam = 2 * ∫ x in lam..0, x * (x * (x - 1) * (x - lam)) ^ (-(1 / 2 : ℝ)) := by
  rw [phi1Real_def, mul_assoc, integral_Icc_neg_sub h, ← intervalIntegral.integral_const_mul lam,
    ← intervalIntegral.integral_const_mul (-lam)]
  congr 1; refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun _ ht ↦ ?_)
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  rw [rpow_cubic_scale h ht]; simp only [wt]; have hne : -lam ≠ 0 := by linarith
  field_simp [hne]

private lemma integral_wt_conj_eq {p : ℝ → ℝ} {q : ℝ → ℂ}
    (hq : ∀ t ∈ Set.Ioc (0 : ℝ) 1, q t ∈ Complex.slitPlane) :
    ∫ t in (0 : ℝ)..1, (wt t : ℂ) * (p t : ℂ) * (starRingEnd ℂ (q t)) ^ (-(1 / 2 : ℂ)) =
      starRingEnd ℂ (∫ t in (0 : ℝ)..1, (wt t : ℂ) * (p t : ℂ) * (q t) ^ (-(1 / 2 : ℂ))) := by
  rw [← intervalIntegral.intervalIntegral_conj]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  have hc := Complex.cpow_conj (q t) (-(1 / 2 : ℂ)) fun hpi ↦ by
    rw [Complex.arg_eq_pi_iff] at hpi
    exact (Complex.mem_slitPlane_iff.mp (hq t ht)).elim (fun hre ↦ by linarith [hpi.1]) (· hpi.2)
  rw [show starRingEnd ℂ (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) by simp [map_ofNat]] at hc
  rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    show (starRingEnd ℂ (q t)) ^ (-(1 / 2 : ℂ)) = starRingEnd ℂ ((q t) ^ (-(1 / 2 : ℂ))) by
      simpa using (congrArg (starRingEnd ℂ) hc).symm]

/-- Schwarz reflection for `omega1` on `slitCut`. -/
theorem omega1_conj {lam : ℂ} (hlam : lam ∈ slitCut) :
    omega1 (starRingEnd ℂ lam) = starRingEnd ℂ (omega1 lam) := by
  rw [omega1_def, omega1_def, map_mul, map_ofNat]; congr 1
  simpa [wt] using integral_wt_conj_eq (p := fun _ ↦ 1) (q := fun t ↦ 1 - (t : ℂ) * lam)
    (fun _ ht ↦ one_sub_mul_mem_slitPlane hlam ht.1.le)

/-- Schwarz reflection for `phi1` on `slitCut`. -/
theorem phi1_conj {lam : ℂ} (hlam : lam ∈ slitCut) :
    phi1 (starRingEnd ℂ lam) = starRingEnd ℂ (phi1 lam) := by
  rw [phi1_def, phi1_def, map_mul, map_mul, map_ofNat]; congr 1
  simpa [wt] using integral_wt_conj_eq (p := id) (q := fun t ↦ 1 - (t : ℂ) * lam)
    (fun _ ht ↦ one_sub_mul_mem_slitPlane hlam ht.1.le)

/-- Schwarz reflection for `omega2` on `slitCut`. -/
theorem omega2_conj {lam : ℂ} (hlam : lam ∈ slitCut) :
    omega2 (starRingEnd ℂ lam) = -starRingEnd ℂ (omega2 lam) := by
  rw [omega2_def, omega2_def, map_mul, map_mul, map_ofNat, Complex.conj_I,
    mul_neg, neg_mul, neg_neg]; congr 1
  simpa [wt] using integral_wt_conj_eq (p := fun _ ↦ 1) (q := fun x ↦ (x : ℂ) - lam)
    (fun _ hx ↦ ofReal_sub_mem_slitPlane hlam hx.1.le)

/-- Schwarz reflection for `phi2` on `slitCut`. -/
theorem phi2_conj {lam : ℂ} (hlam : lam ∈ slitCut) :
    phi2 (starRingEnd ℂ lam) = -starRingEnd ℂ (phi2 lam) := by
  rw [phi2_def, phi2_def, map_mul, map_mul, map_ofNat, Complex.conj_I,
    mul_neg, neg_mul, neg_neg]; congr 1
  simpa [wt] using integral_wt_conj_eq (p := id) (q := fun x ↦ (x : ℂ) - lam)
    (fun _ hx ↦ ofReal_sub_mem_slitPlane hlam hx.1.le)

private lemma integral_wt_mul_pos {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1))
    (hnn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h t) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4))
    (hpos : 0 < h t₀) : 0 < ∫ t in (0 : ℝ)..1, wt t * h t := by
  have hnn_f : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ wt t * h t := fun t ht ↦
    mul_nonneg (Real.rpow_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) _) (hnn t ht)
  have hmono : ∫ t in (1 / 4 : ℝ)..(3 / 4), wt t * h t ≤ ∫ t in (0 : ℝ)..1, wt t * h t := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num)]
    exact MeasureTheory.setIntegral_mono_set (intervalIntegrable_wt_real hh).1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ hnn_f t ⟨ht.1.le, ht.2⟩)
      (Eventually.of_forall (Set.Ioc_subset_Ioc (by norm_num) (by norm_num)))
  exact (intervalIntegral.integral_pos (by norm_num : (1 / 4 : ℝ) < 3 / 4)
    ((ContinuousOn.rpow_const (by fun_prop : ContinuousOn (fun t : ℝ ↦ t * (1 - t)) _)
      fun _ ht ↦ Or.inl (mul_ne_zero (by linarith [ht.1]) (by linarith [ht.2]))).fun_mul
      (hh.mono fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    (fun t ht ↦ hnn_f t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    ⟨t₀, ht₀, mul_pos (Real.rpow_pos_of_pos (by nlinarith [ht₀.1, ht₀.2]) _) hpos⟩).trans_le hmono

private lemma integral_wt_rpow_pos {p q : ℝ → ℝ} (hp : ContinuousOn p (Set.Icc 0 1))
    (hq : ContinuousOn q (Set.Icc 0 1)) (hp_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p t)
    (hq_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < q t) (hp_mid : 0 < p (1 / 2)) :
    0 < ∫ t in (0 : ℝ)..1, wt t * p t * (q t) ^ (-(1 / 2 : ℝ)) := by
  simpa only [← mul_assoc] using integral_wt_mul_pos (h := fun t ↦ p t * (q t) ^ (-(1 / 2 : ℝ)))
    (hp.fun_mul (hq.rpow_const fun t ht ↦ Or.inl (hq_pos t ht).ne'))
    (fun t ht ↦ mul_nonneg (hp_nn t ht) (Real.rpow_nonneg (hq_pos t ht).le _)) (t₀ := 1 / 2)
    (by norm_num) (mul_pos hp_mid (Real.rpow_pos_of_pos (hq_pos (1 / 2) (by norm_num)) _))

/-- Strict positivity of `omega1Real lam` for `lam < 0`. -/
theorem omega1Real_pos {lam : ℝ} (h : lam < 0) : 0 < omega1Real lam := by
  have hp := integral_wt_rpow_pos (p := fun _ ↦ 1) (q := fun t ↦ 1 - t * lam) continuousOn_const
    (by fun_prop) (fun _ _ ↦ zero_le_one) (fun _ ht ↦ by nlinarith [ht.1]) zero_lt_one
  rw [omega1Real_def]; exact mul_pos (by norm_num) (by simpa [wt] using hp)

/-- Strict negativity of `phi1Real lam` for `lam < 0`. -/
theorem phi1Real_neg {lam : ℝ} (h : lam < 0) : phi1Real lam < 0 :=
  mul_neg_of_neg_of_pos (by linarith) (integral_wt_rpow_pos (p := id) (q := fun t ↦ 1 - t * lam)
    continuousOn_id (by fun_prop) (fun _ ht ↦ ht.1) (fun _ ht ↦ by nlinarith [ht.1]) (by norm_num))

/-- Strict positivity of `omega2Imag lam` for `lam < 0`. -/
theorem omega2Imag_pos {lam : ℝ} (h : lam < 0) : 0 < omega2Imag lam := by
  have hp := integral_wt_rpow_pos (p := fun _ ↦ 1) (q := fun x ↦ x - lam) continuousOn_const
    (by fun_prop) (fun _ _ ↦ zero_le_one) (fun _ hx ↦ by linarith [hx.1]) zero_lt_one
  rw [omega2Imag_def]; exact mul_pos (by norm_num) (by simpa [wt] using hp)

/-- Strict positivity of `phi2Imag lam` for `lam < 0`. -/
theorem phi2Imag_pos {lam : ℝ} (h : lam < 0) : 0 < phi2Imag lam :=
  mul_pos (by norm_num) (integral_wt_rpow_pos (p := id) (q := fun x ↦ x - lam)
    continuousOn_id (by fun_prop) (fun _ hx ↦ hx.1) (fun _ hx ↦ by linarith [hx.1]) (by norm_num))

/-! ### Section 3: Dominated Differentiation and Global Picard-Fuchs ODE on `slitCut` -/

private lemma hasDerivAt_integral_wt_cpow {p a b : ℝ → ℂ} {lam₀ : ℂ} {r δ : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) (hp : ContinuousOn p (Set.Icc 0 1)) (ha : ContinuousOn a (Set.Icc 0 1))
    (hb : ContinuousOn b (Set.Icc 0 1)) (hp_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖p t‖ ≤ 1)
    (hb_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖b t‖ ≤ 1)
    (hslit : ∀ lam ∈ Metric.ball lam₀ r, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      a t - b t * lam ∈ Complex.slitPlane)
    (hnorm : ∀ lam ∈ Metric.ball lam₀ r, ∀ t ∈ Set.Icc (0 : ℝ) 1, δ ≤ ‖a t - b t * lam‖) :
    HasDerivAt
      (fun lam ↦ ∫ t in (0 : ℝ)..1, (wt t : ℂ) * p t * (a t - b t * lam) ^ (-(1 / 2 : ℂ)))
      (∫ t in (0 : ℝ)..1, (wt t : ℂ) * p t *
        ((1 / 2 : ℂ) * b t * (a t - b t * lam₀) ^ (-(3 / 2 : ℂ)))) lam₀ := by
  have hIoc : Set.uIoc (0 : ℝ) 1 = Set.Ioc 0 1 := Set.uIoc_of_le (by norm_num)
  have hcp : ∀ lam ∈ Metric.ball lam₀ r, ∀ s : ℂ,
      ContinuousOn (fun t : ℝ ↦ (a t - b t * lam) ^ s) (Set.Icc 0 1) := fun lam hlam _ t ht ↦
    ((ha t ht).sub ((hb t ht).mul continuousWithinAt_const)).cpow continuousWithinAt_const
      (Complex.mem_slitPlane_iff.mp (hslit lam hlam t ht))
  have hInt : ∀ lam ∈ Metric.ball lam₀ r, IntervalIntegrable
      (fun t : ℝ ↦ (wt t : ℂ) * p t * (a t - b t * lam) ^ (-(1 / 2 : ℂ))) volume 0 1 :=
    fun lam hlam ↦ intervalIntegrable_wt_mul_c hp (hcp lam hlam _)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := (0 : ℝ)) (b := 1) (F := fun lam t ↦ (wt t : ℂ) * p t * (a t - b t * lam) ^ (-(1 / 2 : ℂ)))
    (F' := fun lam t ↦ (wt t : ℂ) * p t * ((1 / 2 : ℂ) * b t * (a t - b t * lam) ^ (-(3 / 2 : ℂ))))
    (bound := fun t ↦ (1 / 2 : ℝ) * δ ^ (-(3 / 2 : ℝ)) * wt t) (Metric.ball_mem_nhds lam₀ hr)
    (by filter_upwards [Metric.ball_mem_nhds lam₀ hr] with lam hlam
        rw [hIoc]; exact (hInt lam hlam).aestronglyMeasurable)
    (hInt lam₀ (Metric.mem_ball_self hr))
    (by rw [hIoc]; exact (intervalIntegrable_wt_mul_c hp ((continuousOn_const.fun_mul hb).fun_mul
          (hcp lam₀ (Metric.mem_ball_self hr) _))).aestronglyMeasurable)
    (Eventually.of_forall fun t ht lam hlam ↦ by
      rw [hIoc] at ht; have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      have hwt : 0 ≤ wt t := Real.rpow_nonneg (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2)) _
      have hcn : ‖(a t - b t * lam) ^ (-(3 / 2 : ℂ))‖ ≤ δ ^ (-(3 / 2 : ℝ)) := by
        rw [show (-(3 / 2 : ℂ)) = ((-(3 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_cpow_real]
        exact Real.rpow_le_rpow_of_nonpos hδ (hnorm lam hlam t htIcc) (by norm_num)
      calc ‖(wt t : ℂ) * p t * ((1 / 2 : ℂ) * b t * (a t - b t * lam) ^ (-(3 / 2 : ℂ)))‖
          = wt t * ‖p t‖ * ((1 / 2 : ℝ) * ‖b t‖ * ‖(a t - b t * lam) ^ (-(3 / 2 : ℂ))‖) := by
              simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hwt,
                show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
        _ ≤ wt t * 1 * ((1 / 2 : ℝ) * 1 * δ ^ (-(3 / 2 : ℝ))) := by
              gcongr; · exact hp_le t htIcc
              · exact hb_le t htIcc
        _ = (1 / 2 : ℝ) * δ ^ (-(3 / 2 : ℝ)) * wt t := by ring)
    (intervalIntegrable_weight.const_mul _)
    (Eventually.of_forall fun t ht lam hlam ↦ by
      rw [hIoc] at ht
      have hlin : HasDerivAt (fun z : ℂ ↦ a t - b t * z) (-b t) lam := by
        simpa using (hasDerivAt_const lam (a t)).fun_sub ((hasDerivAt_id lam).const_mul (b t))
      exact ((hlin.cpow_const (c := -(1 / 2 : ℂ)) (hslit lam hlam t ⟨ht.1.le, ht.2⟩)).const_mul
        ((wt t : ℂ) * p t)).congr_deriv (by
          rw [show -(1 / 2 : ℂ) - 1 = -(3 / 2 : ℂ) by ring]; ring))).2

private lemma hasDerivAt_branch1 {p : ℝ → ℂ} {lam : ℂ} (hlam : lam ∈ slitCut)
    (hp : ContinuousOn p (Set.Icc 0 1)) (hp_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖p t‖ ≤ 1) :
    HasDerivAt (fun z ↦ ∫ t in (0 : ℝ)..1, (wt t : ℂ) * p t * (1 - (t : ℂ) * z) ^ (-(1 / 2 : ℂ)))
      (∫ t in (0 : ℝ)..1, (wt t : ℂ) * p t * ((1 / 2 : ℂ) * (t : ℂ) *
        (1 - (t : ℂ) * lam) ^ (-(3 / 2 : ℂ)))) lam := by
  obtain ⟨r, hr, δ, hδ, hsub, hnorm⟩ := exists_ball_subset_slitCut_norm_ge hlam
  exact hasDerivAt_integral_wt_cpow hr hδ hp continuousOn_const
    Complex.continuous_ofReal.continuousOn hp_le
    (fun t ht ↦ by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2)
    (fun _ hz _ ht ↦ one_sub_mul_mem_slitPlane (hsub hz) ht.1) (fun z hz t ht ↦ (hnorm z hz t ht).1)

private lemma hasDerivAt_branch2 {p : ℝ → ℂ} {lam : ℂ} (hlam : lam ∈ slitCut)
    (hp : ContinuousOn p (Set.Icc 0 1)) (hp_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖p t‖ ≤ 1) :
    HasDerivAt (fun z ↦ 2 * Complex.I * ∫ x in (0 : ℝ)..1,
      (((x * (1 - x)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * p x * ((x : ℂ) - z) ^ (-(1 / 2 : ℂ)))
      (Complex.I * ∫ x in (0 : ℝ)..1, (((x * (1 - x)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        p x * ((x : ℂ) - lam) ^ (-(3 / 2 : ℂ))) lam := by
  obtain ⟨r, hr, δ, hδ, hsub, hnorm⟩ := exists_ball_subset_slitCut_norm_ge hlam
  have h2 := (hasDerivAt_integral_wt_cpow (a := fun x : ℝ ↦ (x : ℂ)) (b := fun _ ↦ 1) hr hδ hp
    Complex.continuous_ofReal.continuousOn continuousOn_const hp_le (fun _ _ ↦ by simp)
    (fun _ hz _ hx ↦ by simpa using ofReal_sub_mem_slitPlane (hsub hz) hx.1)
    (fun z hz x hx ↦ by simpa using (hnorm z hz x hx).2)).const_mul (2 * Complex.I)
  simp only [one_mul] at h2; refine h2.congr_deriv ?_
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun _ _ ↦ by ring)

/-- Complex derivative of `omega1` on `slitCut`. -/
theorem hasDerivAt_omega1 {lam : ℂ} (hlam : lam ∈ slitCut) :
    HasDerivAt omega1 (∫ t in (0 : ℝ)..1, (((t * (1 - t)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      (t : ℂ) * (1 - (t : ℂ) * lam) ^ (-(3 / 2 : ℂ))) lam := by
  have h2 := (hasDerivAt_branch1 (p := fun _ ↦ 1) hlam continuousOn_const
    (fun _ _ ↦ by simp)).const_mul (2 : ℂ)
  simp only [mul_one] at h2; refine h2.congr_deriv ?_
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun _ _ ↦ by ring)

/-- Complex derivative of `phi1` on `slitCut`. -/
theorem hasDerivAt_phi1 {lam : ℂ} (hlam : lam ∈ slitCut) :
    HasDerivAt phi1 (∫ t in (0 : ℝ)..1, (((t * (1 - t)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      (2 * (t : ℂ) - lam * (t : ℂ) ^ 2) * (1 - (t : ℂ) * lam) ^ (-(3 / 2 : ℂ))) lam := by
  have h := ((hasDerivAt_id' lam).const_mul (2 : ℂ)).fun_mul (hasDerivAt_branch1
    (p := fun t : ℝ ↦ (t : ℂ)) hlam Complex.continuous_ofReal.continuousOn
    (fun t ht ↦ by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2))
  simp only [mul_one] at h; refine h.congr_deriv ?_
  rw [← intervalIntegral.integral_const_mul (2 : ℂ),
    ← intervalIntegral.integral_const_mul (2 * lam),
    ← intervalIntegral.integral_add ((intervalIntegrable_phi1_integrand hlam).const_mul 2)
      ((intervalIntegrable_wt_mul_c Complex.continuous_ofReal.continuousOn
        (((continuousOn_const (c := (1 / 2 : ℂ))).fun_mul
          Complex.continuous_ofReal.continuousOn).fun_mul
          (contOn_one_sub_cpow hlam (-(3 / 2 : ℂ))))).const_mul (2 * lam))]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  rw [cpow_neg_half_eq_mul (one_sub_mul_mem_slitPlane hlam ht.1.le)]; simp only [wt]; ring

/-- Complex derivative of `omega2` on `slitCut`. -/
theorem hasDerivAt_omega2 {lam : ℂ} (hlam : lam ∈ slitCut) :
    HasDerivAt omega2 (Complex.I * ∫ x in (0 : ℝ)..1,
      (((x * (1 - x)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((x : ℂ) - lam) ^ (-(3 / 2 : ℂ))) lam := by
  have h := hasDerivAt_branch2 (p := fun _ ↦ 1) hlam continuousOn_const (fun _ _ ↦ by simp)
  simp only [mul_one] at h; exact h

/-- Complex derivative of `phi2` on `slitCut`. -/
theorem hasDerivAt_phi2 {lam : ℂ} (hlam : lam ∈ slitCut) :
    HasDerivAt phi2 (Complex.I * ∫ x in (0 : ℝ)..1, (((x * (1 - x)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      (x : ℂ) * ((x : ℂ) - lam) ^ (-(3 / 2 : ℂ))) lam :=
  hasDerivAt_branch2 (p := fun x : ℝ ↦ (x : ℂ)) hlam Complex.continuous_ofReal.continuousOn
    (fun x hx ↦ by rw [Complex.norm_real, Real.norm_of_nonneg hx.1]; exact hx.2)

private lemma integral_ibp_sqrt_affine {c d : ℂ}
    (hslit : ∀ t ∈ Set.Icc (0 : ℝ) 1, c + d * (t : ℂ) ∈ Complex.slitPlane) :
    ∫ t in (0 : ℝ)..1, (wt t : ℂ) * ((1 / 2 : ℂ) *
        ((1 - 2 * (t : ℂ)) * (c + d * (t : ℂ)) - (t : ℂ) * (1 - (t : ℂ)) * d) *
          (c + d * (t : ℂ)) ^ (-(3 / 2 : ℂ))) = 0 := by
  let g : ℝ → ℂ := fun t ↦ ((Real.sqrt (t * (1 - t)) : ℝ) : ℂ) * (c + d * (t : ℂ)) ^ (-(1 / 2 : ℂ))
  have hcp : ∀ s : ℂ, ContinuousOn (fun t : ℝ ↦ (c + d * (t : ℂ)) ^ s) (Set.Icc 0 1) :=
    fun _ _ ht ↦ (ContinuousAt.cpow
      (continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt))
      continuousAt_const (Complex.mem_slitPlane_iff.mp (hslit _ ht))).continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g ((wt t : ℂ) * ((1 / 2 : ℂ) *
      ((1 - 2 * (t : ℂ)) * (c + d * (t : ℂ)) - (t : ℂ) * (1 - (t : ℂ)) * d) *
        (c + d * (t : ℂ)) ^ (-(3 / 2 : ℂ)))) t := fun t ht ↦ by
    have hpos : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
    have hsqrt_d : HasDerivAt (fun s : ℝ ↦ Real.sqrt (s * (1 - s)))
        ((1 / 2 : ℝ) * wt t * (1 - 2 * t)) t := by
      have hr := ((hasDerivAt_id' t).fun_mul ((hasDerivAt_const t (1 : ℝ)).fun_sub
        (hasDerivAt_id' t))).rpow_const (p := (1 / 2 : ℝ)) (Or.inl hpos.ne')
      rw [show (fun s : ℝ ↦ (s * (1 - s)) ^ (1 / 2 : ℝ)) = fun s ↦ Real.sqrt (s * (1 - s)) from
        funext fun s ↦ (Real.sqrt_eq_rpow _).symm] at hr
      exact hr.congr_deriv (by rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]; ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ (c + d * (s : ℂ)) ^ (-(1 / 2 : ℂ)))
        ((-(1 / 2 : ℂ)) * (c + d * (t : ℂ)) ^ (-(3 / 2 : ℂ)) * d) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ c + d * (s : ℂ)) d t := by
        simpa using (hasDerivAt_const t c).fun_add
          ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul d)
      have hsc := (Complex.hasStrictDerivAt_cpow_const (c := -(1 / 2 : ℂ))
        (hslit t ⟨ht.1.le, ht.2.le⟩)).hasDerivAt.scomp t hlin
      exact hsc.congr_deriv (by
        rw [show (-(1 / 2 : ℂ)) - 1 = -(3 / 2 : ℂ) by ring, smul_eq_mul]; ring)
    refine (hsqrt_d.ofReal_comp.fun_mul h2).congr_deriv ?_
    rw [show Real.sqrt (t * (1 - t)) = t * (1 - t) * wt t by
        rw [wt, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
        field_simp [Real.sqrt_ne_zero'.mpr hpos]; linarith [Real.sq_sqrt hpos.le],
      cpow_neg_half_eq_mul (hslit t ⟨ht.1.le, ht.2.le⟩)]; push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
    ((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
      (continuous_id.mul (continuous_const.sub continuous_id)))).continuousOn.fun_mul (hcp _))
    hderiv (intervalIntegrable_wt_c ((by fun_prop : ContinuousOn (fun t : ℝ ↦ (1 / 2 : ℂ) *
      ((1 - 2 * (t : ℂ)) * (c + d * (t : ℂ)) - (t : ℂ) * (1 - (t : ℂ)) * d))
      (Set.Icc 0 1)).fun_mul (hcp (-(3 / 2 : ℂ)))))]; simp

private lemma integral_comb3_eq_zero {f₁ f₂ f₃ g : ℝ → ℂ} {c₁ c₂ c₃ d : ℂ}
    (h₁ : IntervalIntegrable f₁ volume 0 1) (h₂ : IntervalIntegrable f₂ volume 0 1)
    (h₃ : IntervalIntegrable f₃ volume 0 1) (hg : ∫ t in (0 : ℝ)..1, g t = 0)
    (heq : ∀ t ∈ Set.Ioc (0 : ℝ) 1, c₁ * f₁ t + c₂ * f₂ t - c₃ * f₃ t = d * g t) :
    c₁ * (∫ t in (0 : ℝ)..1, f₁ t) + c₂ * (∫ t in (0 : ℝ)..1, f₂ t) -
      c₃ * (∫ t in (0 : ℝ)..1, f₃ t) = 0 := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (h₁.const_mul c₁)
      (h₂.const_mul c₂), ← intervalIntegral.integral_sub ((h₁.const_mul c₁).add (h₂.const_mul c₂))
      (h₃.const_mul c₃), intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦
        heq t (Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸ ht)),
    intervalIntegral.integral_const_mul, hg, mul_zero]

/-- Picard-Fuchs ODE for `omega1` on `slitCut`. -/
theorem picardFuchs_omega1 {lam : ℂ} (hlam : lam ∈ slitCut) :
    2 * lam * (lam - 1) * deriv omega1 lam = -lam * omega1 lam + phi1 lam := by
  rw [(hasDerivAt_omega1 hlam).deriv, omega1_def, phi1_def]
  have hibp := integral_ibp_sqrt_affine (c := 1) (d := -lam) fun _ ht ↦ by
    simpa [sub_eq_add_neg, mul_comm] using one_sub_mul_mem_slitPlane hlam ht.1
  linear_combination integral_comb3_eq_zero (c₁ := 2 * lam * (lam - 1)) (c₂ := 2 * lam)
    (c₃ := 2 * lam) (d := 4 * lam) (intervalIntegrable_omega1_deriv_integrand hlam)
    (intervalIntegrable_omega1_integrand hlam) (intervalIntegrable_phi1_integrand hlam) hibp
    fun t ht ↦ by
      rw [show (1 : ℂ) + -lam * (t : ℂ) = 1 - (t : ℂ) * lam by ring,
        cpow_neg_half_eq_mul (one_sub_mul_mem_slitPlane hlam ht.1.le)]; simp only [wt]; ring

/-- Picard-Fuchs ODE for `phi1` on `slitCut`. -/
theorem picardFuchs_phi1 {lam : ℂ} (hlam : lam ∈ slitCut) :
    2 * lam * (lam - 1) * deriv phi1 lam = -lam * omega1 lam + lam * phi1 lam := by
  have hdiff : 2 * lam * (deriv phi1 lam - deriv omega1 lam) = phi1 lam := by
    rw [(hasDerivAt_phi1 hlam).deriv, (hasDerivAt_omega1 hlam).deriv, phi1_def,
      ← intervalIntegral.integral_sub (intervalIntegrable_phi1_deriv_integrand hlam)
        (intervalIntegrable_omega1_deriv_integrand hlam)]
    congr 1; refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    rw [cpow_neg_half_eq_mul (one_sub_mul_mem_slitPlane hlam ht.1.le)]; ring
  linear_combination picardFuchs_omega1 hlam + (lam - 1) * hdiff

/-- Picard-Fuchs ODE for `omega2` on `slitCut`. -/
theorem picardFuchs_omega2 {lam : ℂ} (hlam : lam ∈ slitCut) :
    2 * lam * (lam - 1) * deriv omega2 lam = -lam * omega2 lam + phi2 lam := by
  rw [(hasDerivAt_omega2 hlam).deriv, omega2_def, phi2_def]
  have hibp := integral_ibp_sqrt_affine (c := -lam) (d := 1) fun _ hx ↦ by
    simpa [sub_eq_add_neg, add_comm] using ofReal_sub_mem_slitPlane hlam hx.1
  linear_combination integral_comb3_eq_zero (c₁ := 2 * lam * (lam - 1) * Complex.I)
    (c₂ := 2 * lam * Complex.I) (c₃ := 2 * Complex.I) (d := 4 * Complex.I)
    (intervalIntegrable_omega2_deriv_integrand hlam) (intervalIntegrable_omega2_integrand hlam)
    (intervalIntegrable_phi2_integrand hlam) hibp fun x hx ↦ by
      rw [show -lam + 1 * (x : ℂ) = (x : ℂ) - lam by ring,
        cpow_neg_half_eq_mul (ofReal_sub_mem_slitPlane hlam hx.1.le)]; simp only [wt]; ring

/-- Picard-Fuchs ODE for `phi2` on `slitCut`. -/
theorem picardFuchs_phi2 {lam : ℂ} (hlam : lam ∈ slitCut) :
    2 * lam * (lam - 1) * deriv phi2 lam = -lam * omega2 lam + lam * phi2 lam := by
  have hdiff : 2 * (deriv phi2 lam - lam * deriv omega2 lam) = omega2 lam := by
    rw [(hasDerivAt_phi2 hlam).deriv, (hasDerivAt_omega2 hlam).deriv, omega2_def]
    have h0 : (∫ x in (0 : ℝ)..1, (wt x : ℂ) * (x : ℂ) * ((x : ℂ) - lam) ^ (-(3 / 2 : ℂ))) -
        lam * ∫ x in (0 : ℝ)..1, (wt x : ℂ) * ((x : ℂ) - lam) ^ (-(3 / 2 : ℂ)) =
        ∫ x in (0 : ℝ)..1, (wt x : ℂ) * ((x : ℂ) - lam) ^ (-(1 / 2 : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        (intervalIntegrable_phi2_deriv_integrand hlam)
        ((intervalIntegrable_omega2_deriv_integrand hlam).const_mul lam)]
      exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun _ hx ↦ by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
        rw [cpow_neg_half_eq_mul (ofReal_sub_mem_slitPlane hlam hx.1.le)]; ring)
    linear_combination 2 * Complex.I * h0
  linear_combination lam * picardFuchs_omega2 hlam + lam * (lam - 1) * hdiff

/-- The Legendre Wronskian $W(\lambda) = \omega_1(\lambda)\Phi_2(\lambda) -
\omega_2(\lambda)\Phi_1(\lambda)$. -/
noncomputable def legendreWronskian (lam : ℂ) : ℂ := omega1 lam * phi2 lam - omega2 lam * phi1 lam

lemma legendreWronskian_def (lam : ℂ) :
    legendreWronskian lam = omega1 lam * phi2 lam - omega2 lam * phi1 lam := by rfl

/-- The Legendre Wronskian has zero complex derivative everywhere on `slitCut`. -/
theorem hasDerivAt_legendreWronskian {lam : ℂ} (hlam : lam ∈ slitCut) :
    HasDerivAt legendreWronskian 0 lam := by
  have hW := ((hasDerivAt_omega1 hlam).differentiableAt.hasDerivAt.mul
      (hasDerivAt_phi2 hlam).differentiableAt.hasDerivAt).sub
    ((hasDerivAt_omega2 hlam).differentiableAt.hasDerivAt.mul
      (hasDerivAt_phi1 hlam).differentiableAt.hasDerivAt)
  have hzero : 2 * lam * (lam - 1) * (deriv omega1 lam * phi2 lam + omega1 lam * deriv phi2 lam -
      (deriv omega2 lam * phi1 lam + omega2 lam * deriv phi1 lam)) = 0 := by
    linear_combination phi2 lam * picardFuchs_omega1 hlam + omega1 lam * picardFuchs_phi2 hlam -
      phi1 lam * picardFuchs_omega2 hlam - omega2 lam * picardFuchs_phi1 hlam
  rwa [(mul_eq_zero.mp hzero).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num)
    (ne_zero_of_mem_slitCut hlam)) (sub_ne_zero.mpr (ne_one_of_mem_slitCut hlam)))] at hW

/-- The Legendre Wronskian is constant on the connected slit domain `slitCut`. -/
theorem legendreWronskian_eq_neg_one {lam : ℂ} (hlam : lam ∈ slitCut) :
    legendreWronskian lam = legendreWronskian (-1) :=
  isOpen_slitCut.is_const_of_deriv_eq_zero isConnected_slitCut.isPreconnected
    (fun _ hz ↦ (hasDerivAt_legendreWronskian hz).differentiableAt.differentiableWithinAt)
    (fun _ hz ↦ (hasDerivAt_legendreWronskian hz).deriv) hlam neg_one_mem_slitCut

/-! ### Section 4: Gamma/Beta Evaluation at $\lambda = -1$ and Global Legendre Relation -/

private lemma omega1_neg_one_ofReal : omega1 (-1) = (omega1Real (-1) : ℂ) := by
  rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, omega1_ofReal (by norm_num)]

private lemma phi1_neg_one_ofReal : phi1 (-1) = (phi1Real (-1) : ℂ) := by
  rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, phi1_ofReal (by norm_num)]

/-- Symmetry at $\lambda = -1$: `omega2Imag (-1) = omega1Real (-1)`. -/
lemma omega2Imag_neg_one : omega2Imag (-1) = omega1Real (-1) := by
  rw [omega2Imag_def, omega1Real_def]; congr 1
  exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun _ _ ↦ by ring_nf)

/-- Symmetry at $\lambda = -1$: `phi2Imag (-1) = -phi1Real (-1)`. -/
lemma phi2Imag_neg_one : phi2Imag (-1) = -phi1Real (-1) := by
  rw [phi2Imag_def, phi1Real_def]
  have h : ∫ x in (0 : ℝ)..1, wt x * x * (x - (-1 : ℝ)) ^ (-(1 / 2 : ℝ)) =
      ∫ t in (0 : ℝ)..1, wt t * t * (1 - t * (-1 : ℝ)) ^ (-(1 / 2 : ℝ)) :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun _ _ ↦ by simp only [wt]; ring_nf)
  simp only [wt] at h; linarith [h]

/-- At $\lambda = -1$, $\omega_2(-1) = \mathrm{i}\,\omega_1(-1)$. -/
theorem omega2_neg_one : omega2 (-1) = Complex.I * omega1 (-1) := by
  rw [omega1_neg_one_ofReal, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num,
    omega2_ofReal (by norm_num), omega2Imag_neg_one]

/-- At $\lambda = -1$, $\Phi_2(-1) = -\mathrm{i}\,\Phi_1(-1)$. -/
theorem phi2_neg_one : phi2 (-1) = -Complex.I * phi1 (-1) := by
  rw [phi1_neg_one_ofReal, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num,
    phi2_ofReal (by norm_num), phi2Imag_neg_one]; push_cast; ring

private lemma two_mul_integral_sq_eq_Gamma {u : ℝ} (hu : 0 < u) :
    2 * ∫ t in (0 : ℝ)..1, t ^ (2 * u - 1) * (1 - t ^ 2) ^ (-(1 / 2 : ℝ)) =
      Real.Gamma u * Real.sqrt Real.pi / Real.Gamma (u + 1 / 2) := by
  have himg : (fun t : ℝ ↦ t ^ 2) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext v; simp only [Set.mem_image, Set.mem_Ioo]
    exact ⟨fun ⟨_, ⟨h0, h1⟩, h⟩ ↦ h ▸ ⟨sq_pos_of_pos h0, by nlinarith⟩, fun ⟨h0, h1⟩ ↦
      ⟨Real.sqrt v, ⟨Real.sqrt_pos.mpr h0, (Real.sqrt_lt' (by norm_num)).mpr (by simpa using h1)⟩,
        Real.sq_sqrt h0.le⟩⟩
  have hbeta : Complex.betaIntegral (u : ℂ) (1 / 2 : ℂ) =
      ((2 * ∫ t in (0 : ℝ)..1, t ^ (2 * u - 1) * (1 - t ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo, ← himg,
      MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun t _ ↦ by simpa using (hasDerivAt_pow 2 t).hasDerivWithinAt)
        (fun _ ha _ hb hab ↦ by nlinarith [ha.1, hb.1]),
      Complex.ofReal_mul, Complex.ofReal_ofNat, ← intervalIntegral.integral_ofReal,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [abs_of_pos (by linarith [ht.1] : 0 < 2 * t), Complex.real_smul,
      show ((t ^ 2 : ℝ) : ℂ) ^ ((u : ℂ) - 1) = ((t ^ (2 * (u - 1)) : ℝ) : ℂ) by
        rw [show (u : ℂ) - 1 = ((u - 1 : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cpow (sq_nonneg t), ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.1.le]
        norm_cast,
      show (1 - ((t ^ 2 : ℝ) : ℂ)) ^ ((1 / 2 : ℂ) - 1) =
          (((1 - t ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) by
        rw [show (1 : ℂ) - ((t ^ 2 : ℝ) : ℂ) = ((1 - t ^ 2 : ℝ) : ℂ) by push_cast; ring,
          show (1 / 2 : ℂ) - 1 = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cpow (by nlinarith [ht.1, ht.2] : 0 ≤ 1 - t ^ 2)],
      Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, ← mul_assoc,
      mul_assoc (2 : ℂ), ← Complex.ofReal_mul, show t * t ^ (2 * (u - 1)) = t ^ (2 * u - 1) by
        have h1 := (Real.rpow_add ht.1 1 (2 * (u - 1))).symm
        rw [Real.rpow_one] at h1; rw [h1]; congr 1; ring, mul_assoc]
  rw [Complex.betaIntegral_eq_Gamma_mul_div (u : ℂ) (1 / 2 : ℂ) (by simpa) (by norm_num)] at hbeta
  exact Complex.ofReal_injective (hbeta.symm.trans (by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_add,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Real.Gamma_one_half_eq]
    push_cast; rfl))

/-- Exact Gamma evaluation: $\omega_1(-1) = \Gamma(1/4)\sqrt{\pi} / \Gamma(3/4)$. -/
theorem omega1Real_neg_one :
    omega1Real (-1) = Real.Gamma (1 / 4) * Real.sqrt Real.pi / Real.Gamma (3 / 4) := by
  rw [show (3 / 4 : ℝ) = 1 / 4 + 1 / 2 by norm_num, ← two_mul_integral_sq_eq_Gamma (by norm_num),
    omega1Real_def]
  congr 1; refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  rw [show 1 - t * (-1 : ℝ) = 1 + t by ring, Real.mul_rpow ht.1.le (sub_nonneg.mpr ht.2),
    mul_assoc, ← Real.mul_rpow (sub_nonneg.mpr ht.2) (by linarith [ht.1]),
    show (1 - t) * (1 + t) = 1 - t ^ 2 by ring, show 2 * (1 / 4 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]

/-- Exact Gamma evaluation: $\Phi_1(-1) = -4\,\Gamma(3/4)\sqrt{\pi} / \Gamma(1/4)$. -/
theorem phi1Real_neg_one :
    phi1Real (-1) = -(4 * Real.Gamma (3 / 4) * Real.sqrt Real.pi / Real.Gamma (1 / 4)) := by
  have hEq : -phi1Real (-1) =
      2 * ∫ t in (0 : ℝ)..1, t ^ (2 * (3 / 4 : ℝ) - 1) * (1 - t ^ 2) ^ (-(1 / 2 : ℝ)) := by
    rw [← phi2Imag_neg_one, phi2Imag_def]; congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    rw [show t - (-1 : ℝ) = 1 + t by ring, Real.mul_rpow ht.1.le (sub_nonneg.mpr ht.2),
      show t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) * t * (1 + t) ^ (-(1 / 2 : ℝ)) =
        (t ^ (-(1 / 2 : ℝ)) * t) * ((1 - t) ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-(1 / 2 : ℝ))) by ring,
      show t ^ (-(1 / 2 : ℝ)) * t = t ^ (2 * (3 / 4 : ℝ) - 1) by
        have h1 := (Real.rpow_add ht.1 (-(1 / 2 : ℝ)) 1).symm
        rw [Real.rpow_one] at h1; rw [h1]; congr 1; norm_num,
      ← Real.mul_rpow (sub_nonneg.mpr ht.2) (by linarith [ht.1]),
      show (1 - t) * (1 + t) = 1 - t ^ 2 by ring]
  rw [two_mul_integral_sq_eq_Gamma (by norm_num),
    show Real.Gamma (3 / 4 + 1 / 2 : ℝ) = (1 / 4 : ℝ) * Real.Gamma (1 / 4) by
      rw [show (3 / 4 : ℝ) + 1 / 2 = (1 / 4 : ℝ) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num)]] at hEq
  have hG : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  linarith [show -phi1Real (-1) = 4 * Real.Gamma (3 / 4) * Real.sqrt Real.pi / Real.Gamma (1 / 4) by
    rw [hEq]; field_simp [hG]]

/-- Complex Gamma evaluation of `omega1 (-1)`. -/
theorem omega1_neg_one :
    omega1 (-1) = ((Real.Gamma (1 / 4) * Real.sqrt Real.pi / Real.Gamma (3 / 4) : ℝ) : ℂ) := by
  rw [omega1_neg_one_ofReal, omega1Real_neg_one]

/-- Complex Gamma evaluation of `phi1 (-1)`. -/
theorem phi1_neg_one :
    phi1 (-1) = ((-(4 * Real.Gamma (3 / 4) * Real.sqrt Real.pi / Real.Gamma (1 / 4)) : ℝ) : ℂ) := by
  rw [phi1_neg_one_ofReal, phi1Real_neg_one]

/-- Evaluation of the Legendre Wronskian at $\lambda = -1$: $W(-1) = 8\pi\mathrm{i}$. -/
theorem legendreWronskian_neg_one : legendreWronskian (-1) = 8 * Real.pi * Complex.I := by
  rw [legendreWronskian_def, omega2_neg_one, phi2_neg_one, omega1_neg_one, phi1_neg_one]
  have hG1 : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG3 : Real.Gamma (3 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hprod := congrArg ((↑) : ℝ → ℂ)
    (show (Real.Gamma (1 / 4) * Real.sqrt Real.pi / Real.Gamma (3 / 4)) *
      (4 * Real.Gamma (3 / 4) * Real.sqrt Real.pi / Real.Gamma (1 / 4)) = 4 * Real.pi by
        field_simp [hG1, hG3]; linarith [Real.mul_self_sqrt Real.pi_pos.le])
  push_cast at hprod ⊢; linear_combination 2 * Complex.I * hprod

/-- **Global Legendre Relation** on `slitCut`:
$\omega_1(\lambda)\Phi_2(\lambda) - \omega_2(\lambda)\Phi_1(\lambda) = 8\pi\mathrm{i}$. -/
theorem legendre_relation {lam : ℂ} (hlam : lam ∈ slitCut) :
    omega1 lam * phi2 lam - omega2 lam * phi1 lam = 8 * Real.pi * Complex.I := by
  rw [← legendreWronskian_def, legendreWronskian_eq_neg_one hlam, legendreWronskian_neg_one]

/-- Strict period-ratio inequality: $-\Phi_1(-1) < \frac{1}{2}\omega_1(-1)$. -/
theorem neg_phi1Real_neg_one_lt_half_omega1Real :
    -phi1Real (-1) < (1 / 2) * omega1Real (-1) := by
  let f : ℝ → ℝ := fun t ↦ wt t * ((1 - 2 * t) * (1 + t) ^ (-(1 / 2 : ℝ)))
  let g : ℝ → ℝ := fun t ↦ (1 - 2 * t) * ((1 + t) ^ (-(1 / 2 : ℝ)) - (2 - t) ^ (-(1 / 2 : ℝ)))
  have hc1 : ContinuousOn (fun t : ℝ ↦ (1 + t) ^ (-(1 / 2 : ℝ))) (Set.Icc 0 1) :=
    ContinuousOn.rpow_const (by fun_prop) fun _ ht ↦ Or.inl (by linarith [ht.1])
  have hc2 : ContinuousOn (fun t : ℝ ↦ (2 - t) ^ (-(1 / 2 : ℝ))) (Set.Icc 0 1) :=
    ContinuousOn.rpow_const (by fun_prop) fun _ ht ↦ Or.inl (by linarith [ht.2])
  have hf_int : IntervalIntegrable f volume 0 1 :=
    intervalIntegrable_wt_real ((by fun_prop : ContinuousOn (fun t : ℝ ↦ 1 - 2 * t) _).fun_mul hc1)
  have hdiff : (1 / 2) * omega1Real (-1) - (-phi1Real (-1)) = ∫ t in (0 : ℝ)..1, f t := by
    have h1 : IntervalIntegrable (fun t : ℝ ↦ wt t * (1 - t * (-1 : ℝ)) ^ (-(1 / 2 : ℝ)))
        volume 0 1 := by simpa [mul_neg, sub_neg_eq_add] using intervalIntegrable_wt_real hc1
    have h2 : IntervalIntegrable (fun x : ℝ ↦ wt x * x * (x - (-1 : ℝ)) ^ (-(1 / 2 : ℝ)))
        volume 0 1 := by simpa [mul_assoc, sub_neg_eq_add, add_comm] using
      intervalIntegrable_wt_real (continuousOn_id.fun_mul hc1)
    rw [omega1Real_def, ← phi2Imag_neg_one, phi2Imag_def, ← mul_assoc,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul, ← intervalIntegral.integral_const_mul (2 : ℝ),
      ← intervalIntegral.integral_sub h1 (h2.const_mul 2)]
    exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun _ _ ↦ by
      simp only [f, wt]; ring_nf)
  have hpair : 2 * ∫ t in (0 : ℝ)..1, f t = ∫ t in (0 : ℝ)..1, wt t * g t := by
    have hsym := intervalIntegral.integral_comp_sub_left f (1 : ℝ) (a := 0) (b := 1)
    rw [sub_self, sub_zero] at hsym
    have hadd := intervalIntegral.integral_add hf_int (by
      have h := (hf_int.comp_sub_left 1).symm; simpa using h)
    rw [hsym, ← two_mul] at hadd; rw [← hadd]
    exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ by
      simp only [f, g, wt, show (1 - t) * (1 - (1 - t)) = t * (1 - t) by ring,
        show 1 + (1 - t) = 2 - t by ring]; ring)
  linarith [integral_wt_mul_pos (h := g) ((by fun_prop : ContinuousOn (fun t : ℝ ↦ 1 - 2 * t)
      (Set.Icc 0 1)).fun_mul (hc1.sub hc2)) (t₀ := 1 / 4)
    (fun t ht ↦ if hle : t ≤ 1 / 2 then mul_nonneg (by linarith) (sub_nonneg.mpr
        (Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) (by linarith) (by norm_num)))
      else mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr
        (Real.rpow_le_rpow_of_nonpos (by linarith [ht.2]) (by linarith) (by norm_num))))
    (by norm_num) (mul_pos (by norm_num) (sub_pos.mpr (by
      rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num)]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)))))]

/-! ### Section 5: Strict Derivatives at $\lambda = -1$ and Conjugate-Period Linear Algebra -/

private lemma hasStrictDerivAt_of_holomorphic_slitCut {f f' : ℂ → ℂ} {lam : ℂ}
    (hf : ∀ z ∈ slitCut, HasDerivAt f (f' z) z) (hlam : lam ∈ slitCut) :
    HasStrictDerivAt f (deriv f lam) lam := by
  have hdiff : DifferentiableOn ℂ f slitCut :=
    fun z hz ↦ (hf z hz).differentiableAt.differentiableWithinAt
  exact ((hdiff.contDiffOn isOpen_slitCut (n := 1)).contDiffAt
    (isOpen_slitCut.mem_nhds hlam)).hasStrictDerivAt_deriv (by norm_num)

private lemma hasStrictDerivAt_real_of_holomorphic {f f' : ℂ → ℂ} {g : ℝ → ℝ}
    {L : ℂ →L[ℝ] ℝ} {d : ℂ} (hf : ∀ z ∈ slitCut, HasDerivAt f (f' z) z)
    (hd : deriv f (-1) = d) (hfg : ∀ x : ℝ, x < 0 → L (f (x : ℂ)) = g x) :
    HasStrictDerivAt g (L d) (-1) := by
  have hsd : HasStrictDerivAt f d ((-1 : ℝ) : ℂ) := by
    simpa [hd] using hasStrictDerivAt_of_holomorphic_slitCut hf neg_one_mem_slitCut
  have h1 : HasStrictDerivAt (f ∘ Complex.ofReal) d (-1) := by
    simpa using hsd.scomp (-1) Complex.ofRealCLM.hasStrictDerivAt
  refine (L.hasStrictFDerivAt.comp_hasStrictDerivAt (-1) h1).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Iio.mem_nhds (by norm_num : (-1 : ℝ) ∈ Set.Iio 0)] with x hx using hfg x hx

/-- Holomorphy of `omega1` on `slitCut`. -/
theorem differentiableOn_omega1 : DifferentiableOn ℂ omega1 slitCut :=
  fun _ hz ↦ (hasDerivAt_omega1 hz).differentiableAt.differentiableWithinAt

/-- Holomorphy of `phi1` on `slitCut`. -/
theorem differentiableOn_phi1 : DifferentiableOn ℂ phi1 slitCut :=
  fun _ hz ↦ (hasDerivAt_phi1 hz).differentiableAt.differentiableWithinAt

/-- Holomorphy of `omega2` on `slitCut`. -/
theorem differentiableOn_omega2 : DifferentiableOn ℂ omega2 slitCut :=
  fun _ hz ↦ (hasDerivAt_omega2 hz).differentiableAt.differentiableWithinAt

/-- Holomorphy of `phi2` on `slitCut`. -/
theorem differentiableOn_phi2 : DifferentiableOn ℂ phi2 slitCut :=
  fun _ hz ↦ (hasDerivAt_phi2 hz).differentiableAt.differentiableWithinAt

/-- Strict complex derivative of `omega1` on `slitCut`. -/
theorem hasStrictDerivAt_omega1 {lam : ℂ} (hlam : lam ∈ slitCut) :
    HasStrictDerivAt omega1 (deriv omega1 lam) lam :=
  hasStrictDerivAt_of_holomorphic_slitCut (fun _ h ↦ hasDerivAt_omega1 h) hlam

/-- Strict complex derivative of `phi1` on `slitCut`. -/
theorem hasStrictDerivAt_phi1 {lam : ℂ} (hlam : lam ∈ slitCut) :
    HasStrictDerivAt phi1 (deriv phi1 lam) lam :=
  hasStrictDerivAt_of_holomorphic_slitCut (fun _ h ↦ hasDerivAt_phi1 h) hlam

/-- Strict complex derivative of `omega2` on `slitCut`. -/
theorem hasStrictDerivAt_omega2 {lam : ℂ} (hlam : lam ∈ slitCut) :
    HasStrictDerivAt omega2 (deriv omega2 lam) lam :=
  hasStrictDerivAt_of_holomorphic_slitCut (fun _ h ↦ hasDerivAt_omega2 h) hlam

/-- Strict complex derivative of `phi2` on `slitCut`. -/
theorem hasStrictDerivAt_phi2 {lam : ℂ} (hlam : lam ∈ slitCut) :
    HasStrictDerivAt phi2 (deriv phi2 lam) lam :=
  hasStrictDerivAt_of_holomorphic_slitCut (fun _ h ↦ hasDerivAt_phi2 h) hlam

/-- Value of `deriv omega1 (-1)` from the Picard-Fuchs ODE. -/
theorem deriv_omega1_neg_one :
    deriv omega1 (-1) = (((omega1Real (-1) + phi1Real (-1)) / 4 : ℝ) : ℂ) := by
  have hpf := picardFuchs_omega1 neg_one_mem_slitCut
  rw [omega1_neg_one_ofReal, phi1_neg_one_ofReal] at hpf; push_cast; linear_combination hpf / 4

/-- Value of `deriv phi1 (-1)` from the Picard-Fuchs ODE. -/
theorem deriv_phi1_neg_one :
    deriv phi1 (-1) = (((omega1Real (-1) - phi1Real (-1)) / 4 : ℝ) : ℂ) := by
  have hpf := picardFuchs_phi1 neg_one_mem_slitCut
  rw [omega1_neg_one_ofReal, phi1_neg_one_ofReal] at hpf; push_cast; linear_combination hpf / 4

/-- Value of `deriv omega2 (-1)` from the Picard-Fuchs ODE. -/
theorem deriv_omega2_neg_one :
    deriv omega2 (-1) = Complex.I * (((omega1Real (-1) - phi1Real (-1)) / 4 : ℝ) : ℂ) := by
  have hpf := picardFuchs_omega2 neg_one_mem_slitCut
  rw [omega2_neg_one, phi2_neg_one, omega1_neg_one_ofReal, phi1_neg_one_ofReal] at hpf
  push_cast; linear_combination hpf / 4

/-- Value of `deriv phi2 (-1)` from the Picard-Fuchs ODE. -/
theorem deriv_phi2_neg_one :
    deriv phi2 (-1) = Complex.I * (((omega1Real (-1) + phi1Real (-1)) / 4 : ℝ) : ℂ) := by
  have hpf := picardFuchs_phi2 neg_one_mem_slitCut
  rw [omega2_neg_one, phi2_neg_one, omega1_neg_one_ofReal, phi1_neg_one_ofReal] at hpf
  push_cast; linear_combination hpf / 4

/-- Strict complex derivative of `omega1` at $\lambda = -1$. -/
theorem hasStrictDerivAt_omega1_neg_one :
    HasStrictDerivAt omega1 (((omega1Real (-1) + phi1Real (-1)) / 4 : ℝ) : ℂ) (-1) := by
  simpa [deriv_omega1_neg_one] using hasStrictDerivAt_omega1 neg_one_mem_slitCut

/-- Strict complex derivative of `phi1` at $\lambda = -1$. -/
theorem hasStrictDerivAt_phi1_neg_one :
    HasStrictDerivAt phi1 (((omega1Real (-1) - phi1Real (-1)) / 4 : ℝ) : ℂ) (-1) := by
  simpa [deriv_phi1_neg_one] using hasStrictDerivAt_phi1 neg_one_mem_slitCut

/-- Strict complex derivative of `omega2` at $\lambda = -1$. -/
theorem hasStrictDerivAt_omega2_neg_one :
    HasStrictDerivAt omega2
      (Complex.I * (((omega1Real (-1) - phi1Real (-1)) / 4 : ℝ) : ℂ)) (-1) := by
  simpa [deriv_omega2_neg_one] using hasStrictDerivAt_omega2 neg_one_mem_slitCut

/-- Strict complex derivative of `phi2` at $\lambda = -1$. -/
theorem hasStrictDerivAt_phi2_neg_one :
    HasStrictDerivAt phi2
      (Complex.I * (((omega1Real (-1) + phi1Real (-1)) / 4 : ℝ) : ℂ)) (-1) := by
  simpa [deriv_phi2_neg_one] using hasStrictDerivAt_phi2 neg_one_mem_slitCut

/-- Strict real derivative of `omega1Real` at $\lambda = -1$. -/
theorem hasStrictDerivAt_omega1Real_neg_one :
    HasStrictDerivAt omega1Real ((omega1Real (-1) + phi1Real (-1)) / 4) (-1) := by
  simpa using hasStrictDerivAt_real_of_holomorphic (L := Complex.reCLM) (g := omega1Real)
    (fun _ h ↦ hasDerivAt_omega1 h) deriv_omega1_neg_one (fun x hx ↦ by rw [omega1_ofReal hx]; simp)

/-- Strict real derivative of `phi1Real` at $\lambda = -1$. -/
theorem hasStrictDerivAt_phi1Real_neg_one :
    HasStrictDerivAt phi1Real ((omega1Real (-1) - phi1Real (-1)) / 4) (-1) := by
  simpa using hasStrictDerivAt_real_of_holomorphic (L := Complex.reCLM) (g := phi1Real)
    (fun _ h ↦ hasDerivAt_phi1 h) deriv_phi1_neg_one (fun x hx ↦ by rw [phi1_ofReal hx]; simp)

/-- Strict real derivative of `omega2Imag` at $\lambda = -1$. -/
theorem hasStrictDerivAt_omega2Imag_neg_one :
    HasStrictDerivAt omega2Imag ((omega1Real (-1) - phi1Real (-1)) / 4) (-1) := by
  simpa using hasStrictDerivAt_real_of_holomorphic (L := Complex.imCLM) (g := omega2Imag)
    (fun _ h ↦ hasDerivAt_omega2 h) deriv_omega2_neg_one (fun x hx ↦ by rw [omega2_ofReal hx]; simp)

/-- Strict real derivative of `phi2Imag` at $\lambda = -1$. -/
theorem hasStrictDerivAt_phi2Imag_neg_one :
    HasStrictDerivAt phi2Imag ((omega1Real (-1) + phi1Real (-1)) / 4) (-1) := by
  simpa using hasStrictDerivAt_real_of_holomorphic (L := Complex.imCLM) (g := phi2Imag)
    (fun _ h ↦ hasDerivAt_phi2 h) deriv_phi2_neg_one (fun x hx ↦ by rw [phi2_ofReal hx]; simp)

/-- Two-by-two linear independence criterion for a pair of periods with nonzero determinant. -/
theorem eq_zero_of_linear_comb_periods_eq_zero {ω₁ ω₂ Φ₁ Φ₂ u v : ℂ}
    (hdet : ω₁ * Φ₂ - ω₂ * Φ₁ ≠ 0) (h₁ : u * ω₁ + v * Φ₁ = 0) (h₂ : u * ω₂ + v * Φ₂ = 0) :
    u = 0 ∧ v = 0 :=
  ⟨(mul_eq_zero.mp (show u * (ω₁ * Φ₂ - ω₂ * Φ₁) = 0 by
      linear_combination Φ₂ * h₁ - Φ₁ * h₂)).resolve_right hdet,
   (mul_eq_zero.mp (show v * (ω₁ * Φ₂ - ω₂ * Φ₁) = 0 by
      linear_combination ω₁ * h₂ - ω₂ * h₁)).resolve_right hdet⟩

/-- Conjugate-period elimination for purely imaginary multiples of `Φ₁, Φ₂`. -/
theorem eq_zero_of_conj_period_relation {ω₁ ω₂ Φ₁ Φ₂ A B c : ℂ}
    (hdet : ω₁ * Φ₂ - ω₂ * Φ₁ ≠ 0) (hB : B ≠ 0) (hre₁ : (c * Φ₁).re = 0) (hre₂ : (c * Φ₂).re = 0)
    (h₁ : -starRingEnd ℂ Φ₁ = A * Φ₁ + B * ω₁) (h₂ : -starRingEnd ℂ Φ₂ = A * Φ₂ + B * ω₂) :
    c = 0 := by
  have hconj (z : ℂ) (hz : z.re = 0) : starRingEnd ℂ z = -z := by apply Complex.ext <;> simp [hz]
  have hlin {ω Φ : ℂ} (hre : (c * Φ).re = 0) (h : -starRingEnd ℂ Φ = A * Φ + B * ω) :
      (B * starRingEnd ℂ c) * ω + (A * starRingEnd ℂ c - c) * Φ = 0 := by
    have hneg : -(starRingEnd ℂ c * starRingEnd ℂ Φ) = c * Φ := by
      rw [← map_mul, hconj (c * Φ) hre, neg_neg]
    linear_combination -(congrArg (fun z ↦ starRingEnd ℂ c * z) h) + hneg
  exact (map_eq_zero (starRingEnd ℂ)).mp ((mul_eq_zero.mp
    (eq_zero_of_linear_comb_periods_eq_zero hdet (hlin hre₁ h₁) (hlin hre₂ h₂)).1).resolve_left hB)

/-- Conjugate-period elimination for purely imaginary multiples of `ω₁, ω₂`. -/
theorem eq_zero_right_of_conj_period_relation {ω₁ ω₂ Φ₁ Φ₂ A B c : ℂ}
    (hdet : ω₁ * Φ₂ - ω₂ * Φ₁ ≠ 0) (hA : A ≠ 0) (hre₁ : (c * ω₁).re = 0) (hre₂ : (c * ω₂).re = 0)
    (h₁ : -starRingEnd ℂ ω₁ = A * Φ₁ + B * ω₁) (h₂ : -starRingEnd ℂ ω₂ = A * Φ₂ + B * ω₂) :
    c = 0 :=
  eq_zero_of_conj_period_relation (ω₁ := Φ₁) (ω₂ := Φ₂) (Φ₁ := ω₁) (Φ₂ := ω₂)
    (fun h ↦ hdet (by linear_combination -h)) hA hre₁ hre₂
    (by rw [add_comm]; exact h₁) (by rw [add_comm]; exact h₂)

/-- Non-vacuity witness: $\omega_1(-1) \ne 0$. -/
theorem omega1_neg_one_ne_zero : omega1 (-1) ≠ 0 := by
  rw [omega1_neg_one_ofReal]; exact Complex.ofReal_ne_zero.mpr (omega1Real_pos (by norm_num)).ne'

/-- Non-vacuity witness: the global Legendre relation evaluated at $\mathrm{i}$. -/
theorem legendreWronskian_I : legendreWronskian Complex.I = 8 * Real.pi * Complex.I := by
  rw [legendreWronskian_def, legendre_relation I_mem_slitCut]

end PaperLib.EllipticIntegral
