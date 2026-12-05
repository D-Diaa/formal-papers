/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.EllipticIntegral.Period

/-!
# Elliptic Period Quotients, Cohomological Reduction, and Weber's Uniqueness Theorem

Cohomologically reduced periods $\alpha_1(0,1,1;\lambda)$ and $\alpha_2(0,1,1;\lambda)$ of the
meromorphic $1$-form $(x-1)(x-\lambda)\,\mathrm{d}x/y$ on the Legendre curve
$y^2 = x(x-1)(x-\lambda)$ over the slit plane $\mathbb{C} \setminus [0, \infty)$
(`PaperLib.EllipticIntegral.slitCut`), together with their integral representations, global
non-vanishing, Legendre cross-period identities, and a (under standard Lean axioms) global proof of
the uniqueness equation
$\overline{\sigma(1,0,0;\lambda)} = \sigma(0,1,1;\lambda) \iff \lambda = -1$ across all of
`slitCut`.

## Main declarations

- `alpha1`, `alpha2`, `tauQuotient`, `sigma100`, `sigma011`: cohomologically reduced periods and
  period quotients, with conjugation symmetries (`alpha1_conj`..`sigma011_conj`) and square-torus
  evaluations (`alpha1_neg_one`..`sigma011_neg_one`).
- `alpha1_eq_integral`, `alpha2_eq_integral`: integral representations of $\alpha_1, \alpha_2$ on
  `slitCut` via integration by parts.
- `omega1_ne_zero_of_mem_slitCut`, `omega2_ne_zero_of_mem_slitCut`,
  `phi1_ne_zero_of_mem_slitCut`, `phi2_ne_zero_of_mem_slitCut`,
  `alpha1_ne_zero_of_mem_slitCut`, `alpha2_ne_zero_of_mem_slitCut`: global non-vanishing on
  `slitCut`.
- `phi2_mul_alpha1_sub_phi1_mul_alpha2`, `sigma100_sub_sigma011`, `inv_sigma100_sub_inv_sigma011`:
  Legendre-type cross-period and period-quotient difference identities on `slitCut`.
- `conj_sigma100_eq_sigma011_iff_of_neg`, `conj_sigma100_ne_sigma011_of_im_pos`,
  `conj_sigma100_eq_sigma011_iff`: global uniqueness of $\lambda = -1$ for
  $\overline{\sigma(1,0,0;\lambda)} = \sigma(0,1,1;\lambda)$ on `slitCut`, with non-vacuity
  witnesses `sigma100_neg_one_ne_zero`, `conj_sigma100_neg_one_eq_sigma011`, and
  `conj_sigma100_I_ne_sigma011`.
-/

public section

namespace PaperLib.EllipticIntegral

open MeasureTheory Filter Topology

/-! ### Section 1: Cohomologically Reduced Periods, Quotients, Conjugation, and $\lambda = -1$ -/

/-- The cohomologically reduced real-cycle period
$\alpha_1(0,1,1;\lambda) = \frac{2\lambda}{3}\omega_1(\lambda) -
\frac{\lambda+1}{3}\Phi_1(\lambda)$. -/
noncomputable def alpha1 (lam : ℂ) : ℂ :=
  (2 * lam / 3) * omega1 lam - ((lam + 1) / 3) * phi1 lam

/-- The cohomologically reduced imaginary-cycle period
$\alpha_2(0,1,1;\lambda) = \frac{2\lambda}{3}\omega_2(\lambda) -
\frac{\lambda+1}{3}\Phi_2(\lambda)$. -/
noncomputable def alpha2 (lam : ℂ) : ℂ :=
  (2 * lam / 3) * omega2 lam - ((lam + 1) / 3) * phi2 lam

/-- The modular period quotient $\tau(\lambda) = \omega_2(\lambda) / \omega_1(\lambda)$. -/
noncomputable def tauQuotient (lam : ℂ) : ℂ := omega2 lam / omega1 lam

/-- The second-kind period quotient $\sigma(1,0,0;\lambda) = \Phi_2(\lambda) / \Phi_1(\lambda)$. -/
noncomputable def sigma100 (lam : ℂ) : ℂ := phi2 lam / phi1 lam

/-- The reduced period quotient
$\sigma(0,1,1;\lambda) = \alpha_2(0,1,1;\lambda) / \alpha_1(0,1,1;\lambda)$. -/
noncomputable def sigma011 (lam : ℂ) : ℂ := alpha2 lam / alpha1 lam

lemma alpha1_def (lam : ℂ) :
    alpha1 lam = (2 * lam / 3) * omega1 lam - ((lam + 1) / 3) * phi1 lam := by rfl

lemma alpha2_def (lam : ℂ) :
    alpha2 lam = (2 * lam / 3) * omega2 lam - ((lam + 1) / 3) * phi2 lam := by rfl

lemma tauQuotient_def (lam : ℂ) : tauQuotient lam = omega2 lam / omega1 lam := by rfl

lemma sigma100_def (lam : ℂ) : sigma100 lam = phi2 lam / phi1 lam := by rfl

lemma sigma011_def (lam : ℂ) : sigma011 lam = alpha2 lam / alpha1 lam := by rfl

/-- Schwarz reflection for `alpha1` on `slitCut`. -/
theorem alpha1_conj {lam : ℂ} (hlam : lam ∈ slitCut) :
    alpha1 (starRingEnd ℂ lam) = starRingEnd ℂ (alpha1 lam) := by
  rw [alpha1_def, alpha1_def, omega1_conj hlam, phi1_conj hlam]
  simp only [map_sub, map_mul, map_div₀, map_add, map_one, map_ofNat]

/-- Schwarz reflection for `alpha2` on `slitCut`. -/
theorem alpha2_conj {lam : ℂ} (hlam : lam ∈ slitCut) :
    alpha2 (starRingEnd ℂ lam) = -starRingEnd ℂ (alpha2 lam) := by
  rw [alpha2_def, alpha2_def, omega2_conj hlam, phi2_conj hlam]
  simp only [map_sub, map_mul, map_div₀, map_add, map_one, map_ofNat]; ring

/-- Schwarz reflection for `tauQuotient` on `slitCut`. -/
theorem tauQuotient_conj {lam : ℂ} (hlam : lam ∈ slitCut) :
    tauQuotient (starRingEnd ℂ lam) = -starRingEnd ℂ (tauQuotient lam) := by
  rw [tauQuotient_def, tauQuotient_def, omega1_conj hlam, omega2_conj hlam, map_div₀, neg_div]

/-- Schwarz reflection for `sigma100` on `slitCut`. -/
theorem sigma100_conj {lam : ℂ} (hlam : lam ∈ slitCut) :
    sigma100 (starRingEnd ℂ lam) = -starRingEnd ℂ (sigma100 lam) := by
  rw [sigma100_def, sigma100_def, phi1_conj hlam, phi2_conj hlam, map_div₀, neg_div]

/-- Schwarz reflection for `sigma011` on `slitCut`. -/
theorem sigma011_conj {lam : ℂ} (hlam : lam ∈ slitCut) :
    sigma011 (starRingEnd ℂ lam) = -starRingEnd ℂ (sigma011 lam) := by
  rw [sigma011_def, sigma011_def, alpha1_conj hlam, alpha2_conj hlam, map_div₀, neg_div]

/-- Evaluation of `alpha1` at $\lambda = -1$. -/
theorem alpha1_neg_one : alpha1 (-1) = -(2 / 3 : ℂ) * omega1 (-1) := by rw [alpha1_def]; ring

/-- Evaluation of `alpha2` at $\lambda = -1$. -/
theorem alpha2_neg_one : alpha2 (-1) = -(2 / 3 : ℂ) * omega2 (-1) := by rw [alpha2_def]; ring

/-- At $\lambda = -1$, $\tau(-1) = \mathrm{i}$. -/
@[simp] theorem tauQuotient_neg_one : tauQuotient (-1) = Complex.I := by
  rw [tauQuotient_def, omega2_neg_one, mul_div_cancel_right₀ _ omega1_neg_one_ne_zero]

/-- At $\lambda = -1$, $\sigma(1,0,0;-1) = -\mathrm{i}$. -/
@[simp] theorem sigma100_neg_one : sigma100 (-1) = -Complex.I := by
  have hphi : phi1 (-1) ≠ 0 := by
    rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, phi1_ofReal (by norm_num)]
    exact Complex.ofReal_ne_zero.mpr (phi1Real_neg (by norm_num)).ne
  rw [sigma100_def, phi2_neg_one, mul_div_cancel_right₀ _ hphi]

/-- At $\lambda = -1$, $\sigma(0,1,1;-1) = \mathrm{i}$. -/
@[simp] theorem sigma011_neg_one : sigma011 (-1) = Complex.I := by
  rw [sigma011_def, alpha1_neg_one, alpha2_neg_one, omega2_neg_one]
  field_simp [show -(2 / 3 : ℂ) ≠ 0 by norm_num, omega1_neg_one_ne_zero]

/-! ### Section 2: Integral Representations of $\alpha_1$ and $\alpha_2$ on `slitCut` -/

private noncomputable abbrev wt (t : ℝ) : ℝ := (t * (1 - t)) ^ (-(1 / 2 : ℝ))

private lemma intervalIntegrable_wt : IntervalIntegrable wt volume 0 1 := by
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

private lemma intervalIntegrable_wt_c {h : ℝ → ℂ} (hh : ContinuousOn h (Set.Icc 0 1)) :
    IntervalIntegrable (fun t : ℝ ↦ (wt t : ℂ) * h t) volume 0 1 :=
  IntervalIntegrable.mul_continuousOn
    ⟨Complex.ofRealCLM.integrable_comp intervalIntegrable_wt.1,
      Complex.ofRealCLM.integrable_comp intervalIntegrable_wt.2⟩
    (by rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)])

private lemma contOn_cpow_affine {c d : ℂ}
    (hslit : ∀ t ∈ Set.Icc (0 : ℝ) 1, c + d * (t : ℂ) ∈ Complex.slitPlane) (s : ℂ) :
    ContinuousOn (fun t : ℝ ↦ (c + d * (t : ℂ)) ^ s) (Set.Icc 0 1) := fun _ ht ↦
  (ContinuousAt.cpow
    (continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt))
    continuousAt_const (Complex.mem_slitPlane_iff.mp (hslit _ ht))).continuousWithinAt

private lemma cpow_half_eq_mul {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    w ^ (1 / 2 : ℂ) = w * w ^ (-(1 / 2 : ℂ)) := by
  conv_lhs => rw [show (1 / 2 : ℂ) = 1 + (-(1 / 2 : ℂ)) by ring]
  rw [Complex.cpow_add _ _ (Complex.slitPlane_ne_zero hw), Complex.cpow_one]

private lemma wt_mul_one_sub_eq_rpow {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    wt t * (1 - t) = ((1 - t) / t) ^ (1 / 2 : ℝ) := by
  have ht0 : 0 < t := ht.1; have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  rw [wt, Real.mul_rpow ht0.le ht1.le, Real.div_rpow ht1.le ht0.le, Real.rpow_neg ht0.le,
    div_eq_mul_inv ((1 - t) ^ (1 / 2 : ℝ)), mul_comm ((1 - t) ^ (1 / 2 : ℝ)), mul_assoc]
  congr 1; have h1 := (Real.rpow_add ht1 (-(1 / 2 : ℝ)) 1).symm
  rw [Real.rpow_one] at h1; rw [h1]; congr 1; norm_num

private lemma integral_ibp_sqrt_pos_half {c d : ℂ}
    (hslit : ∀ t ∈ Set.Icc (0 : ℝ) 1, c + d * (t : ℂ) ∈ Complex.slitPlane) :
    ∫ t in (0 : ℝ)..1, (wt t : ℂ) * ((1 / 2 : ℂ) *
        ((1 - 2 * (t : ℂ)) * (c + d * (t : ℂ)) + (t : ℂ) * (1 - (t : ℂ)) * d) *
          (c + d * (t : ℂ)) ^ (-(1 / 2 : ℂ))) = 0 := by
  let g : ℝ → ℂ := fun t ↦ ((Real.sqrt (t * (1 - t)) : ℝ) : ℂ) * (c + d * (t : ℂ)) ^ (1 / 2 : ℂ)
  have hcp := contOn_cpow_affine hslit
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g ((wt t : ℂ) * ((1 / 2 : ℂ) *
      ((1 - 2 * (t : ℂ)) * (c + d * (t : ℂ)) + (t : ℂ) * (1 - (t : ℂ)) * d) *
        (c + d * (t : ℂ)) ^ (-(1 / 2 : ℂ)))) t := fun t ht ↦ by
    have hpos : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
    have hsqrt_d : HasDerivAt (fun s : ℝ ↦ Real.sqrt (s * (1 - s)))
        ((1 / 2 : ℝ) * wt t * (1 - 2 * t)) t := by
      have hr := ((hasDerivAt_id' t).fun_mul ((hasDerivAt_const t (1 : ℝ)).fun_sub
        (hasDerivAt_id' t))).rpow_const (p := (1 / 2 : ℝ)) (Or.inl hpos.ne')
      rw [show (fun s : ℝ ↦ (s * (1 - s)) ^ (1 / 2 : ℝ)) = fun s ↦ Real.sqrt (s * (1 - s)) from
        funext fun s ↦ (Real.sqrt_eq_rpow _).symm] at hr
      exact hr.congr_deriv (by rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]; ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ (c + d * (s : ℂ)) ^ (1 / 2 : ℂ))
        ((1 / 2 : ℂ) * (c + d * (t : ℂ)) ^ (-(1 / 2 : ℂ)) * d) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ c + d * (s : ℂ)) d t := by
        simpa using (hasDerivAt_const t c).fun_add
          ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul d)
      have hsc := (Complex.hasStrictDerivAt_cpow_const (c := (1 / 2 : ℂ))
        (hslit t ⟨ht.1.le, ht.2.le⟩)).hasDerivAt.scomp t hlin
      exact hsc.congr_deriv (by
        rw [show (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) by ring, smul_eq_mul]; ring)
    refine (hsqrt_d.ofReal_comp.fun_mul h2).congr_deriv ?_
    rw [show Real.sqrt (t * (1 - t)) = t * (1 - t) * wt t by
        rw [wt, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
        field_simp [Real.sqrt_ne_zero'.mpr hpos]; linarith [Real.sq_sqrt hpos.le],
      cpow_half_eq_mul (hslit t ⟨ht.1.le, ht.2.le⟩)]; push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
    ((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
      (continuous_id.mul (continuous_const.sub continuous_id)))).continuousOn.fun_mul (hcp _))
    hderiv (intervalIntegrable_wt_c ((by fun_prop : ContinuousOn (fun t : ℝ ↦ (1 / 2 : ℂ) *
      ((1 - 2 * (t : ℂ)) * (c + d * (t : ℂ)) + (t : ℂ) * (1 - (t : ℂ)) * d))
      (Set.Icc 0 1)).fun_mul (hcp (-(1 / 2 : ℂ)))))]; simp

private lemma intervalIntegrable_wt_one_sub_cpow {c d : ℂ}
    (hslit : ∀ t ∈ Set.Icc (0 : ℝ) 1, c + d * (t : ℂ) ∈ Complex.slitPlane) :
    IntervalIntegrable (fun t : ℝ ↦ (wt t : ℂ) * (1 - (t : ℂ)) *
      (c + d * (t : ℂ)) ^ (1 / 2 : ℂ)) volume 0 1 := by
  simpa only [mul_assoc] using intervalIntegrable_wt_c
    ((by fun_prop : ContinuousOn (fun t : ℝ ↦ (1 : ℂ) - (t : ℂ)) _).fun_mul
      (contOn_cpow_affine hslit _))

private lemma integral_wt_one_sub_eq_ratio {f : ℝ → ℂ} :
    ∫ t in (0 : ℝ)..1, (wt t : ℂ) * (1 - (t : ℂ)) * f t =
      ∫ t in (0 : ℝ)..1, ((((1 - t) / t) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * f t := by
  rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [← wt_mul_one_sub_eq_rpow ht]; push_cast; ring

private lemma integral_comb3_sub_eq_zero {f₁ f₂ f₃ g : ℝ → ℂ} {c₁ c₂ c₃ d : ℂ}
    (h₁ : IntervalIntegrable f₁ volume 0 1) (h₂ : IntervalIntegrable f₂ volume 0 1)
    (h₃ : IntervalIntegrable f₃ volume 0 1) (hg : ∫ t in (0 : ℝ)..1, g t = 0)
    (heq : ∀ t ∈ Set.Ioc (0 : ℝ) 1, c₁ * f₁ t - c₂ * f₂ t - c₃ * f₃ t = d * g t) :
    c₁ * (∫ t in (0 : ℝ)..1, f₁ t) - c₂ * (∫ t in (0 : ℝ)..1, f₂ t) -
      c₃ * (∫ t in (0 : ℝ)..1, f₃ t) = 0 := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (h₁.const_mul c₁)
      (h₂.const_mul c₂), ← intervalIntegral.integral_sub ((h₁.const_mul c₁).sub (h₂.const_mul c₂))
      (h₃.const_mul c₃), intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦
        heq t (Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸ ht)),
    intervalIntegral.integral_const_mul, hg, mul_zero]

/-- Integral representation of `alpha1` on `slitCut` obtained by integration by parts. -/
theorem alpha1_eq_integral {lam : ℂ} (hlam : lam ∈ slitCut) :
    alpha1 lam = 2 * lam * ∫ t in (0 : ℝ)..1,
      ((((1 - t) / t) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (1 - (t : ℂ) * lam) ^ (1 / 2 : ℂ) := by
  rw [← integral_wt_one_sub_eq_ratio, alpha1_def, omega1_def, phi1_def]
  have hslit : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 : ℂ) + (-lam) * (t : ℂ) ∈ Complex.slitPlane :=
    fun _ ht ↦ by simpa [sub_eq_add_neg, mul_comm] using one_sub_mul_mem_slitPlane hlam ht.1
  have hK : IntervalIntegrable (fun t : ℝ ↦ (wt t : ℂ) * (1 - (t : ℂ)) *
      (1 - (t : ℂ) * lam) ^ (1 / 2 : ℂ)) volume 0 1 :=
    (intervalIntegrable_wt_one_sub_cpow hslit).congr_ae (Eventually.of_forall fun t ↦ by
      dsimp only; rw [show (1 : ℂ) + -lam * (t : ℂ) = 1 - (t : ℂ) * lam by ring])
  linear_combination integral_comb3_sub_eq_zero (c₁ := 4 * lam / 3) (c₂ := 2 * lam * (lam + 1) / 3)
    (c₃ := 2 * lam) (d := -(4 * lam / 3)) (intervalIntegrable_omega1_integrand hlam)
    (intervalIntegrable_phi1_integrand hlam) hK (integral_ibp_sqrt_pos_half hslit) fun t ht ↦ by
      rw [show (1 : ℂ) + -lam * (t : ℂ) = 1 - (t : ℂ) * lam by ring,
        cpow_half_eq_mul (one_sub_mul_mem_slitPlane hlam ht.1.le)]; simp only [wt]; ring

/-- Integral representation of `alpha2` on `slitCut` obtained by integration by parts. -/
theorem alpha2_eq_integral {lam : ℂ} (hlam : lam ∈ slitCut) :
    alpha2 lam = -2 * Complex.I * ∫ x in (0 : ℝ)..1,
      ((((1 - x) / x) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((x : ℂ) - lam) ^ (1 / 2 : ℂ) := by
  rw [← integral_wt_one_sub_eq_ratio, alpha2_def, omega2_def, phi2_def]
  have hslit : ∀ x ∈ Set.Icc (0 : ℝ) 1, (-lam) + (1 : ℂ) * (x : ℂ) ∈ Complex.slitPlane :=
    fun _ hx ↦ by simpa [sub_eq_add_neg, add_comm] using ofReal_sub_mem_slitPlane hlam hx.1
  have hK : IntervalIntegrable (fun x : ℝ ↦ (wt x : ℂ) * (1 - (x : ℂ)) *
      ((x : ℂ) - lam) ^ (1 / 2 : ℂ)) volume 0 1 :=
    (intervalIntegrable_wt_one_sub_cpow hslit).congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [show -lam + (1 : ℂ) * (x : ℂ) = (x : ℂ) - lam by ring])
  linear_combination integral_comb3_sub_eq_zero (c₁ := 4 * lam * Complex.I / 3)
    (c₂ := 2 * (lam + 1) * Complex.I / 3) (c₃ := -2 * Complex.I) (d := 4 * Complex.I / 3)
    (intervalIntegrable_omega2_integrand hlam) (intervalIntegrable_phi2_integrand hlam) hK
    (integral_ibp_sqrt_pos_half hslit) fun x hx ↦ by
      rw [show -lam + 1 * (x : ℂ) = (x : ℂ) - lam by ring,
        cpow_half_eq_mul (ofReal_sub_mem_slitPlane hlam hx.1.le)]; simp only [wt]; ring

/-! ### Section 3: Principal Square-Root Positivity, Non-Vanishing, and Legendre Identities -/

private lemma integral_pos_of_pos_Ioo {f : ℝ → ℝ}
    (hf_int : IntervalIntegrable f volume 0 1) (hf_cont : ContinuousOn f (Set.Ioo 0 1))
    (hf_nn : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ f t) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hpos : 0 < f t₀) : 0 < ∫ t in (0 : ℝ)..1, f t := by
  have hab : t₀ / 2 < (t₀ + 1) / 2 := by linarith [ht₀.1, ht₀.2]
  have hsub : Set.Icc (t₀ / 2) ((t₀ + 1) / 2) ⊆ Set.Ioo 0 1 := fun _ hx ↦
    ⟨lt_of_lt_of_le (half_pos ht₀.1) hx.1, lt_of_le_of_lt hx.2 (by linarith [ht₀.2])⟩
  have hmono : ∫ t in (t₀ / 2)..((t₀ + 1) / 2), f t ≤ ∫ t in (0 : ℝ)..1, f t := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le (by norm_num),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.setIntegral_mono_set (hf_int.1.mono_set Set.Ioo_subset_Ioc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioo hf_nn)
      (Eventually.of_forall (Set.Ioo_subset_Ioo (half_pos ht₀.1).le (by linarith [ht₀.2])))
  exact (intervalIntegral.integral_pos hab (hf_cont.mono hsub)
    (fun x hx ↦ hf_nn x (hsub (Set.Ioc_subset_Icc_self hx)))
    ⟨t₀, ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩, hpos⟩).trans_le hmono

private lemma intervalIntegrable_congr_Ioo {f g : ℝ → ℝ} (hfg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f t = g t)
    (hf : IntervalIntegrable f volume 0 1) : IntervalIntegrable g volume 0 1 := by
  refine hf.congr_ae ?_; change ∀ᵐ t ∂volume.restrict (Set.uIoc 0 1), f t = g t
  rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le (by norm_num)]
  have h1 : ({(1 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]; exact measure_singleton 1
  filter_upwards [h1] with t ht hmem using hfg t ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩

private lemma contOn_wt_Ioo : ContinuousOn wt (Set.Ioo 0 1) :=
  ContinuousOn.rpow_const (by fun_prop) fun _ ht ↦ Or.inl (mul_pos ht.1 (sub_pos.mpr ht.2)).ne'

private lemma cpow_half_re_pos_im_neg {z : ℂ} (hz : z.im < 0) :
    0 < (z ^ (1 / 2 : ℂ)).re ∧ (z ^ (1 / 2 : ℂ)).im < 0 := by
  have hne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have harg : z.arg < 0 := by
    by_contra h; push Not at h
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi h (Complex.arg_le_pi z)
    rw [Complex.sin_arg] at hsin
    linarith [(div_nonneg_iff.mp hsin).elim (·.1) fun hc ↦ by linarith [norm_pos_iff.mpr hne, hc.2]]
  rw [show z ^ (1 / 2 : ℂ) = Complex.exp (((Real.log ‖z‖ / 2 : ℝ) : ℂ) +
      ((z.arg / 2 : ℝ) : ℂ) * Complex.I) by
      rw [Complex.cpow_def_of_ne_zero hne, Complex.log]; congr 1; push_cast; ring,
    Complex.exp_add_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
    zero_add, mul_one]
  exact ⟨mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith [Real.pi_pos]⟩),
    mul_neg_of_pos_of_neg (Real.exp_pos _)
      (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [Complex.neg_pi_lt_arg z]))⟩

private lemma cpow_half_re_im_identities {z : ℂ} (hz : z.im < 0) :
    let a := (z ^ (1 / 2 : ℂ)).re; let b := -(z ^ (1 / 2 : ℂ)).im
    a ^ 2 - b ^ 2 = z.re ∧ 2 * a * b = -z.im ∧ 2 * a ^ 2 = ‖z‖ + z.re ∧
      (z ^ (-(1 / 2 : ℂ))).re = a / ‖z‖ ∧ (z ^ (-(1 / 2 : ℂ))).im = b / ‖z‖ := by
  intro a b
  have hsq : (z ^ (1 / 2 : ℂ)) * (z ^ (1 / 2 : ℂ)) = z := by
    rw [← Complex.cpow_add _ _ (fun h0 ↦ by simp [h0] at hz),
      show (1 / 2 : ℂ) + (1 / 2 : ℂ) = 1 by ring, Complex.cpow_one]
  have hre : a ^ 2 - b ^ 2 = z.re := by
    have h := congrArg Complex.re hsq; simp only [Complex.mul_re] at h; dsimp only [a, b]; nlinarith
  have him : 2 * a * b = -z.im := by
    have h := congrArg Complex.im hsq; simp only [Complex.mul_im] at h; dsimp only [a, b]; nlinarith
  have hns' : Complex.normSq (z ^ (1 / 2 : ℂ)) = ‖z‖ := by
    rw [Complex.normSq_eq_norm_sq, sq, ← norm_mul, hsq]
  have hns : a ^ 2 + b ^ 2 = ‖z‖ := by
    have hn := hns'; rw [Complex.normSq_apply] at hn; dsimp only [a, b]; nlinarith
  have hinv := Complex.cpow_neg z (1 / 2 : ℂ)
  exact ⟨hre, him, by linarith, by rw [hinv, Complex.inv_re, hns'],
    by rw [hinv, Complex.inv_im, hns', neg_div]⟩

private lemma cpow_half_cot_eq {z : ℂ} (hz : z.im < 0) :
    let u := (z ^ (1 / 2 : ℂ)).re; let w := -(z ^ (1 / 2 : ℂ)).im
    (w / u)⁻¹ - w / u = 2 * z.re / (-z.im) := by
  intro u w; have ⟨hre, him, _, _, _⟩ := cpow_half_re_im_identities hz
  have ⟨hu, hw⟩ := cpow_half_re_pos_im_neg hz
  rw [show (w / u)⁻¹ - w / u = (u ^ 2 - w ^ 2) / (u * w) by
    field_simp [hu.ne', (neg_pos.mpr hw).ne'], hre, show u * w = -z.im / 2 by linarith]
  field_simp [(neg_pos.mpr hz).ne']

private lemma chebyshev_strict_Ioo {p q r : ℝ → ℝ}
    (hp_int : IntervalIntegrable p volume 0 1) (hq_int : IntervalIntegrable q volume 0 1)
    (hpr_int : IntervalIntegrable (fun t ↦ p t * r t) volume 0 1)
    (hqr_int : IntervalIntegrable (fun t ↦ q t * r t) volume 0 1)
    (hp_cont : ContinuousOn p (Set.Ioo 0 1)) (hq_cont : ContinuousOn q (Set.Ioo 0 1))
    (hr_cont : ContinuousOn r (Set.Ioo 0 1)) (hq_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < q t)
    (hrat_mono : StrictMonoOn (fun t ↦ p t / q t) (Set.Ioo 0 1))
    (hr_mono : StrictMonoOn r (Set.Ioo 0 1)) :
    (∫ t in (0 : ℝ)..1, p t) * (∫ t in (0 : ℝ)..1, q t * r t) <
      (∫ t in (0 : ℝ)..1, p t * r t) * (∫ t in (0 : ℝ)..1, q t) := by
  have hA2 : 0 < ∫ t in (0 : ℝ)..1, q t := integral_pos_of_pos_Ioo hq_int hq_cont
    (fun t ht ↦ (hq_pos t ht).le) (by norm_num) (hq_pos (1 / 2) (by norm_num))
  let c : ℝ := (∫ t in (0 : ℝ)..1, p t) / (∫ t in (0 : ℝ)..1, q t)
  have hzero : ∫ t in (0 : ℝ)..1, (p t - c * q t) = 0 := by
    rw [intervalIntegral.integral_sub hp_int (hq_int.const_mul c),
      intervalIntegral.integral_const_mul]; dsimp only [c]; field_simp [hA2.ne']; ring
  have hrat14 := hrat_mono (by norm_num) (by norm_num) (by norm_num : (1 / 4 : ℝ) < 3 / 4)
  obtain ⟨t₁, ht₁, hlt₁⟩ : ∃ t₁ ∈ Set.Ioo (0 : ℝ) 1, p t₁ / q t₁ < c := by
    by_contra hall; push Not at hall
    linarith [integral_pos_of_pos_Ioo (hp_int.sub (hq_int.const_mul c))
      (hp_cont.sub (continuousOn_const.fun_mul hq_cont))
      (fun t ht ↦ sub_nonneg.mpr ((le_div_iff₀ (hq_pos t ht)).mp (hall t ht))) (by norm_num)
      (sub_pos.mpr ((lt_div_iff₀ (hq_pos (3 / 4) (by norm_num))).mp
        ((hall (1 / 4) (by norm_num)).trans_lt hrat14)))]
  obtain ⟨t₂, ht₂, hlt₂⟩ : ∃ t₂ ∈ Set.Ioo (0 : ℝ) 1, c < p t₂ / q t₂ := by
    by_contra hall; push Not at hall
    have hp0 := integral_pos_of_pos_Ioo ((hq_int.const_mul c).sub hp_int)
      ((continuousOn_const.fun_mul hq_cont).sub hp_cont)
      (fun t ht ↦ sub_nonneg.mpr ((div_le_iff₀ (hq_pos t ht)).mp (hall t ht))) (by norm_num)
      (sub_pos.mpr ((div_lt_iff₀ (hq_pos (1 / 4) (by norm_num))).mp
        (hrat14.trans_le (hall (3 / 4) (by norm_num)))))
    rw [show (fun t ↦ c * q t - p t) = fun t ↦ -(p t - c * q t) by ext; ring,
      intervalIntegral.integral_neg, hzero, neg_zero] at hp0; linarith
  have ht12 : t₁ < t₂ := by
    by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hgt
    · linarith
    · linarith [hrat_mono ht₂ ht₁ hgt]
  have hsub12 : Set.Icc t₁ t₂ ⊆ Set.Ioo 0 1 := fun _ hx ↦ ⟨ht₁.1.trans_le hx.1, hx.2.trans_lt ht₂.2⟩
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc ht12.le
    ((hp_cont.mono hsub12).div (hq_cont.mono hsub12) fun t ht ↦ (hq_pos t (hsub12 ht)).ne')
    ⟨hlt₁.le, hlt₂.le⟩
  have ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1 := hsub12 ht₀_mem
  have ht₀_eq' : p t₀ / q t₀ = c := ht₀_eq
  let h : ℝ → ℝ := fun t ↦ (p t * r t - c * (q t * r t)) - r t₀ * (p t - c * q t)
  have hfac : ∀ t, h t = (p t - c * q t) * (r t - r t₀) := fun _ ↦ by dsimp only [h]; ring
  have hm : t₀ / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨half_pos ht₀.1, by linarith [ht₀.2]⟩
  have hh_pos : 0 < ∫ t in (0 : ℝ)..1, h t := integral_pos_of_pos_Ioo
    ((hpr_int.sub (hqr_int.const_mul c)).sub ((hp_int.sub (hq_int.const_mul c)).const_mul _))
    (((hp_cont.sub (continuousOn_const.fun_mul hq_cont)).fun_mul
      (hr_cont.sub continuousOn_const)).congr fun t _ ↦ hfac t)
    (fun t ht ↦ by
      rw [hfac]; rcases lt_trichotomy t t₀ with hlt | rfl | hgt
      · have h1 : p t / q t < c := ht₀_eq' ▸ hrat_mono ht ht₀ hlt
        exact mul_nonneg_of_nonpos_of_nonpos (sub_neg.mpr ((div_lt_iff₀ (hq_pos t ht)).mp h1)).le
          (sub_neg.mpr (hr_mono ht ht₀ hlt)).le
      · simp
      · have h1 : c < p t / q t := ht₀_eq' ▸ hrat_mono ht₀ ht hgt
        exact mul_nonneg (sub_pos.mpr ((lt_div_iff₀ (hq_pos t ht)).mp h1)).le
          (sub_pos.mpr (hr_mono ht₀ ht hgt)).le)
    hm (by
      rw [hfac]; have hlt := half_lt_self ht₀.1
      have h1 : p (t₀ / 2) / q (t₀ / 2) < c := ht₀_eq' ▸ hrat_mono hm ht₀ hlt
      exact mul_pos_of_neg_of_neg (sub_neg.mpr ((div_lt_iff₀ (hq_pos _ hm)).mp h1))
        (sub_neg.mpr (hr_mono hm ht₀ hlt)))
  rw [intervalIntegral.integral_sub (hpr_int.sub (hqr_int.const_mul c))
      ((hp_int.sub (hq_int.const_mul c)).const_mul _), intervalIntegral.integral_const_mul,
    hzero, mul_zero, sub_zero, intervalIntegral.integral_sub hpr_int (hqr_int.const_mul c),
    intervalIntegral.integral_const_mul] at hh_pos
  have hmul := mul_pos hh_pos hA2
  dsimp only [c] at hmul; rw [sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hA2.ne'] at hmul
  linarith

private lemma ik_pair_properties {c d : ℂ}
    (hslit : ∀ t ∈ Set.Icc (0 : ℝ) 1, c + d * (t : ℂ) ∈ Complex.slitPlane)
    (hzim : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (c + d * (t : ℂ)).im < 0) :
    let z : ℝ → ℂ := fun t ↦ c + d * (t : ℂ)
    let I : ℂ := ∫ t in (0 : ℝ)..1, (wt t : ℂ) * (t : ℂ) * (z t) ^ (-(1 / 2 : ℂ))
    let K : ℂ := ∫ t in (0 : ℝ)..1, (wt t : ℂ) * (1 - (t : ℂ)) * (z t) ^ (1 / 2 : ℂ)
    let a : ℝ → ℝ := fun t ↦ ((z t) ^ (1 / 2 : ℂ)).re
    let b : ℝ → ℝ := fun t ↦ -((z t) ^ (1 / 2 : ℂ)).im
    0 < I.re ∧ 0 < I.im ∧ 0 < K.re ∧ 0 < -K.im ∧
      (∀ M : ℝ, (∀ t ∈ Set.Ioo (0 : ℝ) 1, b t ≤ M * a t) → I.im ≤ M * I.re) ∧
      (StrictMonoOn (fun t ↦ t / ((1 - t) * ‖z t‖)) (Set.Ioo 0 1) →
        StrictMonoOn (fun t ↦ b t / a t) (Set.Ioo 0 1) → 0 < (I * K).im) ∧
      (StrictMonoOn (fun t ↦ t / ((1 - t) * ‖z t‖)) (Set.Ioo 0 1) →
        StrictAntiOn (fun t ↦ b t / a t) (Set.Ioo 0 1) → (I * K).im < 0) := by
  intro z I K a b
  let n : ℝ → ℝ := fun t ↦ ‖z t‖
  have hI_int : IntervalIntegrable (fun t : ℝ ↦ (wt t : ℂ) * (t : ℂ) * (z t) ^ (-(1 / 2 : ℂ)))
      volume 0 1 := by
    simpa only [mul_assoc] using intervalIntegrable_wt_c
      (Complex.continuous_ofReal.continuousOn.fun_mul (contOn_cpow_affine hslit _))
  have hK_int := intervalIntegrable_wt_one_sub_cpow hslit
  have ha_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < a t := fun t ht ↦
    (cpow_half_re_pos_im_neg (hzim t ht)).1
  have hb_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < b t := fun t ht ↦
    neg_pos.mpr (cpow_half_re_pos_im_neg (hzim t ht)).2
  have hn_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < n t := fun t ht ↦
    norm_pos_iff.mpr fun h0 ↦ by have := hzim t ht; simp [z, h0] at this
  let p : ℝ → ℝ := fun t ↦ wt t * t * (a t / n t)
  let q : ℝ → ℝ := fun t ↦ wt t * (1 - t) * a t
  let r : ℝ → ℝ := fun t ↦ b t / a t
  have hreI_pt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ((wt t : ℂ) * (t : ℂ) * (z t) ^ (-(1 / 2 : ℂ))).re = p t := fun t ht ↦ by
    have ⟨_, _, _, hre, _⟩ := cpow_half_re_im_identities (hzim t ht)
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, zero_mul, add_zero, p, a, n, z]; rw [hre]
  have himI_pt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ((wt t : ℂ) * (t : ℂ) * (z t) ^ (-(1 / 2 : ℂ))).im = p t * r t := fun t ht ↦ by
    have ⟨_, _, _, _, him⟩ := cpow_half_re_im_identities (hzim t ht)
    have ha0 : ((c + d * (t : ℂ)) ^ (1 / 2 : ℂ)).re ≠ 0 := (ha_pos t ht).ne'
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, zero_mul, add_zero, p, r, a, b, n, z]; rw [him]; field_simp [ha0]
  have hreK_pt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ((wt t : ℂ) * (1 - (t : ℂ)) * (z t) ^ (1 / 2 : ℂ)).re = q t := fun _ _ ↦ by
    simp [Complex.mul_re, q, a, z]
  have himK_pt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      -((wt t : ℂ) * (1 - (t : ℂ)) * (z t) ^ (1 / 2 : ℂ)).im = q t * r t := fun t ht ↦ by
    have ha0 : ((c + d * (t : ℂ)) ^ (1 / 2 : ℂ)).re ≠ 0 := (ha_pos t ht).ne'
    simp only [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_mul,
      add_zero, q, r, a, b, z]; field_simp [ha0]
  have hclm : ∀ (L : ℂ →L[ℝ] ℝ) {F : ℝ → ℂ} {g : ℝ → ℝ}, IntervalIntegrable F volume 0 1 →
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, L (F t) = g t) →
      IntervalIntegrable g volume 0 1 ∧ L (∫ t in (0 : ℝ)..1, F t) = ∫ t in (0 : ℝ)..1, g t :=
    fun L _ _ hF hpt ↦ ⟨intervalIntegrable_congr_Ioo hpt ⟨L.integrable_comp hF.1,
      L.integrable_comp hF.2⟩, by
      rw [← L.intervalIntegral_comp_comm hF, intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hpt⟩
  obtain ⟨hp_int, hI_re'⟩ := hclm Complex.reCLM hI_int hreI_pt
  obtain ⟨hpr_int, hI_im'⟩ := hclm Complex.imCLM hI_int himI_pt
  obtain ⟨hq_int, hK_re'⟩ := hclm Complex.reCLM hK_int hreK_pt
  obtain ⟨hqr_int, hK_im'⟩ := hclm (-Complex.imCLM) hK_int himK_pt
  have hI_re : I.re = ∫ t in (0 : ℝ)..1, p t := hI_re'
  have hI_im : I.im = ∫ t in (0 : ℝ)..1, p t * r t := hI_im'
  have hK_re : K.re = ∫ t in (0 : ℝ)..1, q t := hK_re'
  have hK_im : -K.im = ∫ t in (0 : ℝ)..1, q t * r t := hK_im'
  have hc_cpow := (contOn_cpow_affine hslit (1 / 2 : ℂ)).mono Set.Ioo_subset_Icc_self
  have ha_cont : ContinuousOn a (Set.Ioo 0 1) := Complex.continuous_re.comp_continuousOn hc_cpow
  have hn_cont : ContinuousOn n (Set.Ioo 0 1) :=
    (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).norm.continuousOn
  have hp_cont : ContinuousOn p (Set.Ioo 0 1) := (contOn_wt_Ioo.fun_mul continuousOn_id).fun_mul
    (ha_cont.div hn_cont fun t ht ↦ (hn_pos t ht).ne')
  have hq_cont : ContinuousOn q (Set.Ioo 0 1) :=
    (contOn_wt_Ioo.fun_mul (by fun_prop)).fun_mul ha_cont
  have hr_cont : ContinuousOn r (Set.Ioo 0 1) :=
    (Complex.continuous_im.comp_continuousOn hc_cpow).neg.div ha_cont fun t ht ↦ (ha_pos t ht).ne'
  have hwt_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < wt t := fun _ ht ↦
    Real.rpow_pos_of_pos (mul_pos ht.1 (sub_pos.mpr ht.2)) _
  have hp_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < p t := fun t ht ↦
    mul_pos (mul_pos (hwt_pos t ht) ht.1) (div_pos (ha_pos t ht) (hn_pos t ht))
  have hq_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < q t := fun t ht ↦
    mul_pos (mul_pos (hwt_pos t ht) (sub_pos.mpr ht.2)) (ha_pos t ht)
  have hr_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < r t := fun t ht ↦ div_pos (hb_pos t ht) (ha_pos t ht)
  have hrat_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, p t / q t = t / ((1 - t) * ‖z t‖) := fun t ht ↦ by
    dsimp only [p, q, n]
    field_simp [(hwt_pos t ht).ne', (ha_pos t ht).ne', (hn_pos t ht).ne', (sub_pos.mpr ht.2).ne']
  have hpos_int : ∀ {f : ℝ → ℝ}, IntervalIntegrable f volume 0 1 → ContinuousOn f (Set.Ioo 0 1) →
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t) → 0 < ∫ t in (0 : ℝ)..1, f t := fun hi hc hp ↦
    integral_pos_of_pos_Ioo hi hc (fun t ht ↦ (hp t ht).le) (by norm_num) (hp (1 / 2) (by norm_num))
  refine ⟨hI_re ▸ hpos_int hp_int hp_cont hp_pos,
    hI_im ▸ hpos_int hpr_int (hp_cont.fun_mul hr_cont)
      (fun t ht ↦ mul_pos (hp_pos t ht) (hr_pos t ht)),
    hK_re ▸ hpos_int hq_int hq_cont hq_pos,
    hK_im ▸ hpos_int hqr_int (hq_cont.fun_mul hr_cont)
      (fun t ht ↦ mul_pos (hq_pos t ht) (hr_pos t ht)),
    fun M hM ↦ ?_, fun hrat hrm ↦ ?_, fun hrat hra ↦ ?_⟩
  · rw [hI_im, hI_re, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.setIntegral_mono_on (hpr_int.1.mono_set Set.Ioo_subset_Ioc_self)
      ((hp_int.const_mul M).1.mono_set Set.Ioo_subset_Ioc_self) measurableSet_Ioo fun t ht ↦ by
      linarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ (ha_pos t ht)).mpr (hM t ht))
        (hp_pos t ht).le]
  · have hc := chebyshev_strict_Ioo hp_int hq_int hpr_int hqr_int hp_cont hq_cont hr_cont hq_pos
      (fun x hx y hy hxy ↦ by dsimp only; rw [hrat_eq x hx, hrat_eq y hy]; exact hrat hx hy hxy) hrm
    rw [← hI_re, ← hI_im, ← hK_re, ← hK_im] at hc; rw [Complex.mul_im]; linarith
  · have hc := chebyshev_strict_Ioo hp_int hq_int (r := fun t ↦ -r t)
      (hpr_int.neg.congr_ae (Eventually.of_forall fun _ ↦ by dsimp only [Pi.neg_apply]; ring))
      (hqr_int.neg.congr_ae (Eventually.of_forall fun _ ↦ by dsimp only [Pi.neg_apply]; ring))
      hp_cont hq_cont hr_cont.neg hq_pos
      (fun x hx y hy hxy ↦ by dsimp only; rw [hrat_eq x hx, hrat_eq y hy]; exact hrat hx hy hxy)
      fun _ hx _ hy hxy ↦ neg_lt_neg (hra hx hy hxy)
    simp only [mul_neg, intervalIntegral.integral_neg] at hc
    rw [← hI_re, ← hI_im, ← hK_re, ← hK_im] at hc; rw [Complex.mul_im]; linarith

private lemma integral_wt_cpow_re_pos {c d : ℂ}
    (hslit : ∀ t ∈ Set.Icc (0 : ℝ) 1, c + d * (t : ℂ) ∈ Complex.slitPlane)
    (hzim : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (c + d * (t : ℂ)).im < 0) :
    0 < (∫ t in (0 : ℝ)..1, (wt t : ℂ) * (c + d * (t : ℂ)) ^ (-(1 / 2 : ℂ))).re := by
  have hint := intervalIntegrable_wt_c (contOn_cpow_affine hslit (-(1 / 2 : ℂ)))
  have hcomm : (∫ t in (0 : ℝ)..1, (wt t : ℂ) * (c + d * (t : ℂ)) ^ (-(1 / 2 : ℂ))).re =
      ∫ t in (0 : ℝ)..1, ((wt t : ℂ) * (c + d * (t : ℂ)) ^ (-(1 / 2 : ℂ))).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hint).symm
  rw [hcomm]
  have heq : ∀ t : ℝ, ((wt t : ℂ) * (c + d * (t : ℂ)) ^ (-(1 / 2 : ℂ))).re =
      wt t * ((c + d * (t : ℂ)) ^ (-(1 / 2 : ℂ))).re := fun _ ↦ by simp [Complex.mul_re]
  have hre_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      0 < ((c + d * (t : ℂ)) ^ (-(1 / 2 : ℂ))).re := fun t ht ↦ by
    have ⟨_, _, _, hre, _⟩ := cpow_half_re_im_identities (hzim t ht); rw [hre]
    exact div_pos (cpow_half_re_pos_im_neg (hzim t ht)).1
      (norm_pos_iff.mpr fun h0 ↦ by have := hzim t ht; rw [h0] at this; simp at this)
  exact integral_pos_of_pos_Ioo
    ⟨Complex.reCLM.integrable_comp hint.1, Complex.reCLM.integrable_comp hint.2⟩
    ((contOn_wt_Ioo.fun_mul (Complex.continuous_re.comp_continuousOn
      ((contOn_cpow_affine hslit _).mono Set.Ioo_subset_Icc_self))).congr fun t _ ↦ heq t)
    (fun t ht ↦ (heq t).symm ▸ mul_nonneg (Real.rpow_nonneg
      (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)) _) (hre_pos t ht).le) (by norm_num)
    ((heq (1 / 2)).symm ▸ mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (hre_pos (1 / 2) (by norm_num)))

private lemma integral_ne_zero_of_re_pos_congr {f g : ℝ → ℂ}
    (hre : 0 < (∫ t in (0 : ℝ)..1, f t).re) (heq : ∀ t, f t = g t) :
    ∫ t in (0 : ℝ)..1, g t ≠ 0 := fun h0 ↦ by
  have : ∫ t in (0 : ℝ)..1, f t = 0 :=
    h0 ▸ intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ heq t)
  rw [this] at hre; simp at hre

private lemma ne_zero_of_im_pos_helpers {lam : ℂ} (him : 0 < lam.im) :
    omega1 lam ≠ 0 ∧ omega2 lam ≠ 0 ∧ phi1 lam ≠ 0 ∧ phi2 lam ≠ 0 ∧
      alpha1 lam ≠ 0 ∧ alpha2 lam ≠ 0 := by
  have hlam : lam ∈ slitCut := mem_slitCut.mpr (Or.inl him.ne')
  have hne := ne_zero_of_mem_slitCut hlam
  have hslit1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 : ℂ) + (-lam) * (t : ℂ) ∈ Complex.slitPlane :=
    fun _ ht ↦ by simpa [sub_eq_add_neg, mul_comm] using one_sub_mul_mem_slitPlane hlam ht.1
  have hslit2 : ∀ x ∈ Set.Icc (0 : ℝ) 1, (-lam) + (1 : ℂ) * (x : ℂ) ∈ Complex.slitPlane :=
    fun _ hx ↦ by simpa [sub_eq_add_neg, add_comm] using ofReal_sub_mem_slitPlane hlam hx.1
  have h1im : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ((1 : ℂ) + (-lam) * (t : ℂ)).im < 0 := fun _ ht ↦ by
    simp only [neg_mul, Complex.add_im, Complex.one_im, Complex.neg_im, Complex.mul_im,
      Complex.ofReal_im, mul_zero, Complex.ofReal_re, zero_add, Left.neg_neg_iff]
    exact mul_pos him ht.1
  have h2im : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ((-lam) + (1 : ℂ) * (x : ℂ)).im < 0 := fun _ _ ↦ by
    simp [him]
  have ⟨hI1, _, hK1, _, _, _, _⟩ := ik_pair_properties hslit1 h1im
  have ⟨hI2, _, hK2, _, _, _, _⟩ := ik_pair_properties hslit2 h2im
  have h2I : 2 * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have h2l : 2 * lam ≠ 0 := mul_ne_zero (by norm_num) hne
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [omega1_def]; exact mul_ne_zero (by norm_num)
      (integral_ne_zero_of_re_pos_congr (integral_wt_cpow_re_pos hslit1 h1im) fun _ ↦ by ring_nf)
  · rw [omega2_def]; exact mul_ne_zero h2I
      (integral_ne_zero_of_re_pos_congr (integral_wt_cpow_re_pos hslit2 h2im) fun _ ↦ by ring_nf)
  · rw [phi1_def]; exact mul_ne_zero h2l (integral_ne_zero_of_re_pos_congr hI1 fun _ ↦ by ring_nf)
  · rw [phi2_def]; exact mul_ne_zero h2I (integral_ne_zero_of_re_pos_congr hI2 fun _ ↦ by ring_nf)
  · rw [alpha1_eq_integral hlam, ← integral_wt_one_sub_eq_ratio]
    exact mul_ne_zero h2l (integral_ne_zero_of_re_pos_congr hK1 fun _ ↦ by ring_nf)
  · rw [alpha2_eq_integral hlam, ← integral_wt_one_sub_eq_ratio]
    exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (integral_ne_zero_of_re_pos_congr hK2 fun _ ↦ by ring_nf)

private lemma integral_wt_one_sub_ofReal {q : ℝ → ℝ} (hq : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ q t) :
    ∫ t in (0 : ℝ)..1, (wt t : ℂ) * (1 - (t : ℂ)) * ((q t : ℂ)) ^ (1 / 2 : ℂ) =
      ((∫ t in (0 : ℝ)..1, wt t * (1 - t) * (q t) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (hq t (Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸ ht))]; push_cast; ring

private lemma alpha1_ofReal_neg {r : ℝ} (hr : r < 0) :
    alpha1 (r : ℂ) = ((2 * r * ∫ t in (0 : ℝ)..1, wt t * (1 - t) * (1 - t * r) ^ (1 / 2 : ℝ) :
      ℝ) : ℂ) := by
  rw [alpha1_eq_integral (ofReal_mem_slitCut_of_neg hr), ← integral_wt_one_sub_eq_ratio,
    Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1; simpa [Complex.ofReal_sub, Complex.ofReal_mul] using
    integral_wt_one_sub_ofReal (q := fun t ↦ 1 - t * r) fun _ ht ↦ by nlinarith [ht.1]

private lemma alpha2_ofReal_neg {r : ℝ} (hr : r < 0) :
    alpha2 (r : ℂ) = Complex.I *
      ((-2 * ∫ x in (0 : ℝ)..1, wt x * (1 - x) * (x - r) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
  rw [alpha2_eq_integral (ofReal_mem_slitCut_of_neg hr), ← integral_wt_one_sub_eq_ratio,
    Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, ← mul_assoc,
    mul_comm Complex.I (-2 : ℂ)]
  congr 1; simpa [Complex.ofReal_sub] using
    integral_wt_one_sub_ofReal (q := fun x ↦ x - r) fun _ hx ↦ by linarith [hx.1]

private lemma real_K_integral_pos {q : ℝ → ℝ} (hq_cont : ContinuousOn q (Set.Icc 0 1))
    (hq_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < q t) :
    0 < ∫ t in (0 : ℝ)..1, wt t * (1 - t) * (q t) ^ (1 / 2 : ℝ) := by
  have hqr := hq_cont.rpow_const (p := (1 / 2 : ℝ)) fun t ht ↦ Or.inl (hq_pos t ht).ne'
  have hint : IntervalIntegrable (fun t : ℝ ↦ wt t * (1 - t) * (q t) ^ (1 / 2 : ℝ)) volume 0 1 := by
    simpa only [mul_assoc] using intervalIntegrable_wt.mul_continuousOn
      (by rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
          exact (by fun_prop : ContinuousOn (fun t : ℝ ↦ 1 - t) _).fun_mul hqr)
  exact integral_pos_of_pos_Ioo hint
    ((contOn_wt_Ioo.fun_mul (by fun_prop)).fun_mul (hqr.mono Set.Ioo_subset_Icc_self))
    (fun t ht ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg
      (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)) _) (sub_nonneg.mpr ht.2.le))
      (Real.rpow_nonneg (hq_pos t ⟨ht.1.le, ht.2.le⟩).le _)) (by norm_num)
    (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num))
      (Real.rpow_pos_of_pos (hq_pos (1 / 2) (by norm_num)) _))

private lemma ne_zero_of_slitCut_split {f : ℂ → ℂ} {lam : ℂ} (hlam : lam ∈ slitCut)
    (hpos : ∀ z : ℂ, 0 < z.im → f z ≠ 0) (hneg : ∀ r : ℝ, r < 0 → f (r : ℂ) ≠ 0)
    (hconj : ∀ z ∈ slitCut, f (starRingEnd ℂ z) = starRingEnd ℂ (f z) ∨
      f (starRingEnd ℂ z) = -starRingEnd ℂ (f z)) : f lam ≠ 0 := by
  rcases lt_trichotomy lam.im 0 with hlt | heq | hgt
  · have hne' := hpos (starRingEnd ℂ lam) (by simp [hlt])
    rcases hconj lam hlam with h | h <;> rw [h] at hne' <;> exact fun h0 ↦ hne' (by simp [h0])
  · have hre : lam.re < 0 := (mem_slitCut.mp hlam).resolve_left (not_not.mpr heq)
    rw [show lam = (lam.re : ℂ) from Complex.ext rfl (by simp [heq])]; exact hneg lam.re hre
  · exact hpos lam hgt

/-- Non-vanishing of `omega1` everywhere on `slitCut`. -/
theorem omega1_ne_zero_of_mem_slitCut {lam : ℂ} (hlam : lam ∈ slitCut) : omega1 lam ≠ 0 :=
  ne_zero_of_slitCut_split hlam (fun _ h ↦ (ne_zero_of_im_pos_helpers h).1)
    (fun _ hr ↦ omega1_ofReal hr ▸ Complex.ofReal_ne_zero.mpr (omega1Real_pos hr).ne')
    (fun _ hz ↦ Or.inl (omega1_conj hz))

/-- Non-vanishing of `omega2` everywhere on `slitCut`. -/
theorem omega2_ne_zero_of_mem_slitCut {lam : ℂ} (hlam : lam ∈ slitCut) : omega2 lam ≠ 0 :=
  ne_zero_of_slitCut_split hlam (fun _ h ↦ (ne_zero_of_im_pos_helpers h).2.1)
    (fun _ hr ↦ omega2_ofReal hr ▸
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (omega2Imag_pos hr).ne'))
    (fun _ hz ↦ Or.inr (omega2_conj hz))

/-- Non-vanishing of `phi1` everywhere on `slitCut`. -/
theorem phi1_ne_zero_of_mem_slitCut {lam : ℂ} (hlam : lam ∈ slitCut) : phi1 lam ≠ 0 :=
  ne_zero_of_slitCut_split hlam (fun _ h ↦ (ne_zero_of_im_pos_helpers h).2.2.1)
    (fun _ hr ↦ phi1_ofReal hr ▸ Complex.ofReal_ne_zero.mpr (phi1Real_neg hr).ne)
    (fun _ hz ↦ Or.inl (phi1_conj hz))

/-- Non-vanishing of `phi2` everywhere on `slitCut`. -/
theorem phi2_ne_zero_of_mem_slitCut {lam : ℂ} (hlam : lam ∈ slitCut) : phi2 lam ≠ 0 :=
  ne_zero_of_slitCut_split hlam (fun _ h ↦ (ne_zero_of_im_pos_helpers h).2.2.2.1)
    (fun _ hr ↦ phi2_ofReal hr ▸
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (phi2Imag_pos hr).ne'))
    (fun _ hz ↦ Or.inr (phi2_conj hz))

/-- Non-vanishing of `alpha1` everywhere on `slitCut`. -/
theorem alpha1_ne_zero_of_mem_slitCut {lam : ℂ} (hlam : lam ∈ slitCut) : alpha1 lam ≠ 0 :=
  ne_zero_of_slitCut_split hlam (fun _ h ↦ (ne_zero_of_im_pos_helpers h).2.2.2.2.1)
    (fun _ hr ↦ alpha1_ofReal_neg hr ▸ Complex.ofReal_ne_zero.mpr (mul_ne_zero
      (mul_ne_zero (by norm_num) hr.ne)
      (real_K_integral_pos (by fun_prop) (fun _ ht ↦ by nlinarith [ht.1])).ne'))
    (fun _ hz ↦ Or.inl (alpha1_conj hz))

/-- Non-vanishing of `alpha2` everywhere on `slitCut`. -/
theorem alpha2_ne_zero_of_mem_slitCut {lam : ℂ} (hlam : lam ∈ slitCut) : alpha2 lam ≠ 0 :=
  ne_zero_of_slitCut_split hlam (fun _ h ↦ (ne_zero_of_im_pos_helpers h).2.2.2.2.2)
    (fun _ hr ↦ alpha2_ofReal_neg hr ▸ mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (by norm_num)
        (real_K_integral_pos (by fun_prop) (fun _ hx ↦ by linarith [hx.1])).ne')))
    (fun _ hz ↦ Or.inr (alpha2_conj hz))

/-- Legendre cross-period identity relating `phi1`, `phi2`, `alpha1`, and `alpha2` on `slitCut`. -/
theorem phi2_mul_alpha1_sub_phi1_mul_alpha2 {lam : ℂ} (hlam : lam ∈ slitCut) :
    phi2 lam * alpha1 lam - phi1 lam * alpha2 lam = (16 * Real.pi * Complex.I / 3) * lam := by
  rw [alpha1_def, alpha2_def]; linear_combination (2 * lam / 3) * legendre_relation hlam

/-- Period-quotient difference identity on `slitCut`:
$\sigma(1,0,0;\lambda) - \sigma(0,1,1;\lambda) =
\frac{16\pi\mathrm{i}}{3}\frac{\lambda}{\Phi_1(\lambda)\alpha_1(\lambda)}$. -/
theorem sigma100_sub_sigma011 {lam : ℂ} (hlam : lam ∈ slitCut) :
    sigma100 lam - sigma011 lam =
      (16 * Real.pi * Complex.I / 3) * lam / (phi1 lam * alpha1 lam) := by
  rw [sigma100_def, sigma011_def,
    div_sub_div _ _ (phi1_ne_zero_of_mem_slitCut hlam) (alpha1_ne_zero_of_mem_slitCut hlam),
    phi2_mul_alpha1_sub_phi1_mul_alpha2 hlam]

/-- Reciprocal period-quotient difference identity on `slitCut`:
$\sigma(1,0,0;\lambda)^{-1} - \sigma(0,1,1;\lambda)^{-1} =
-\frac{16\pi\mathrm{i}}{3}\frac{\lambda}{\Phi_2(\lambda)\alpha_2(\lambda)}$. -/
theorem inv_sigma100_sub_inv_sigma011 {lam : ℂ} (hlam : lam ∈ slitCut) :
    (sigma100 lam)⁻¹ - (sigma011 lam)⁻¹ =
      -(16 * Real.pi * Complex.I / 3) * lam / (phi2 lam * alpha2 lam) := by
  rw [sigma100_def, sigma011_def, inv_div, inv_div,
    div_sub_div _ _ (phi2_ne_zero_of_mem_slitCut hlam) (alpha2_ne_zero_of_mem_slitCut hlam),
    show phi1 lam * alpha2 lam - phi2 lam * alpha1 lam = -(16 * Real.pi * Complex.I / 3) * lam
      by linear_combination -phi2_mul_alpha1_sub_phi1_mul_alpha2 hlam]

/-! ### Section 4: Global Uniqueness of $\lambda = -1$ on `slitCut` -/

private lemma inv_sub_lt_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b⁻¹ - b < a⁻¹ - a ↔ a < b := by
  have hfac : (a⁻¹ - a) - (b⁻¹ - b) = (b - a) * ((a * b)⁻¹ + 1) := by
    field_simp [ha.ne', hb.ne']; ring
  have hden : 0 < (a * b)⁻¹ + 1 := by positivity
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith [mul_pos (sub_pos.mpr h) hden]⟩

private lemma integral_wt_rpow_lt {p q₁ q₂ : ℝ → ℝ} {e : ℝ}
    (hp_cont : ContinuousOn p (Set.Icc 0 1)) (hp_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < p t)
    (hq₁_cont : ContinuousOn q₁ (Set.Icc 0 1)) (hq₂_cont : ContinuousOn q₂ (Set.Icc 0 1))
    (hq₁_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < q₁ t) (hq₂_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < q₂ t)
    (hcmp : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (q₁ t) ^ e < (q₂ t) ^ e) :
    ∫ t in (0 : ℝ)..1, wt t * p t * (q₁ t) ^ e < ∫ t in (0 : ℝ)..1, wt t * p t * (q₂ t) ^ e := by
  have hr1 := hq₁_cont.rpow_const (p := e) fun t ht ↦ Or.inl (hq₁_pos t ht).ne'
  have hr2 := hq₂_cont.rpow_const (p := e) fun t ht ↦ Or.inl (hq₂_pos t ht).ne'
  have hi : ∀ {h : ℝ → ℝ}, ContinuousOn h (Set.Icc 0 1) →
      IntervalIntegrable (fun t ↦ wt t * p t * h t) volume 0 1 := fun hh ↦ by
    simpa only [mul_assoc] using intervalIntegrable_wt.mul_continuousOn
      (by rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; exact hp_cont.fun_mul hh)
  have hpm := contOn_wt_Ioo.fun_mul (hp_cont.mono Set.Ioo_subset_Icc_self)
  have hpos := integral_pos_of_pos_Ioo ((hi hr2).sub (hi hr1))
    ((hpm.fun_mul (hr2.mono Set.Ioo_subset_Icc_self)).sub
      (hpm.fun_mul (hr1.mono Set.Ioo_subset_Icc_self)))
    (fun t ht ↦ sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hcmp t ht).le
      (mul_nonneg (Real.rpow_nonneg (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)) _)
        (hp_pos t ht).le))) (by norm_num)
    (sub_pos.mpr (mul_lt_mul_of_pos_left (hcmp (1 / 2) (by norm_num))
      (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (hp_pos (1 / 2) (by norm_num)))))
  rw [intervalIntegral.integral_sub (hi hr2) (hi hr1)] at hpos; linarith

/-- On the negative real axis $(-\infty, 0)$, $\overline{\sigma(1,0,0;r)} = \sigma(0,1,1;r)$ holds
if and only if $r = -1$. -/
theorem conj_sigma100_eq_sigma011_iff_of_neg {r : ℝ} (hr : r < 0) :
    starRingEnd ℂ (sigma100 (r : ℂ)) = sigma011 (r : ℂ) ↔ r = -1 := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; simp⟩
  let s : ℝ := -r; have hs : 0 < s := neg_pos.mpr hr
  let I₁ := ∫ t in (0 : ℝ)..1, wt t * t * (1 + s * t) ^ (-(1 / 2 : ℝ))
  let I₂ := ∫ x in (0 : ℝ)..1, wt x * x * (x + s) ^ (-(1 / 2 : ℝ))
  let K₁ := ∫ t in (0 : ℝ)..1, wt t * (1 - t) * (1 + s * t) ^ (1 / 2 : ℝ)
  let K₂ := ∫ x in (0 : ℝ)..1, wt x * (1 - x) * (x + s) ^ (1 / 2 : ℝ)
  have hI1_eq : phi1Real r = -2 * s * I₁ := by
    rw [phi1Real_def, show 2 * r = -2 * s by dsimp only [s]; ring]; congr 1
    exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ by
      rw [show 1 - t * r = 1 + s * t by dsimp only [s]; ring])
  have hK1_eq : alpha1 (r : ℂ) = ((-2 * s * K₁ : ℝ) : ℂ) := by
    rw [alpha1_ofReal_neg hr]; congr 1; rw [show 2 * r = -2 * s by dsimp only [s]; ring]; congr 1
    exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ by
      rw [show 1 - t * r = 1 + s * t by dsimp only [s]; ring])
  have hI2_eq : phi2Imag r = 2 * I₂ := by rw [phi2Imag_def]; congr 1
  have hK2_eq : alpha2 (r : ℂ) = Complex.I * ((-2 * K₂ : ℝ) : ℂ) := by
    rw [alpha2_ofReal_neg hr]; congr 2
  have hI1_pos : 0 < I₁ := by have := phi1Real_neg hr; rw [hI1_eq] at this; nlinarith
  have hK1_pos : 0 < K₁ := real_K_integral_pos (by fun_prop) fun _ ht ↦ by nlinarith [ht.1]
  rw [show starRingEnd ℂ (sigma100 (r : ℂ)) = Complex.I * ((I₂ / (s * I₁) : ℝ) : ℂ) by
      rw [sigma100_def, phi1_ofReal hr, phi2_ofReal hr, hI1_eq, hI2_eq,
        show Complex.I * ((2 * I₂ : ℝ) : ℂ) / ((-2 * s * I₁ : ℝ) : ℂ) =
          -Complex.I * ((I₂ / (s * I₁) : ℝ) : ℂ) by push_cast; field_simp [hs.ne', hI1_pos.ne'],
        map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg],
    show sigma011 (r : ℂ) = Complex.I * ((K₂ / (s * K₁) : ℝ) : ℂ) by
      rw [sigma011_def, hK1_eq, hK2_eq]; push_cast; field_simp [hs.ne', hK1_pos.ne']] at heq
  have hrat : I₂ / I₁ = K₂ / K₁ := by
    have := congrArg (s * ·) (Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero heq))
    field_simp [hs.ne', hI1_pos.ne', hK1_pos.ne'] at this ⊢; linarith
  rcases lt_trichotomy s 1 with hs_lt | hs_eq | hs_gt
  · have hI : I₁ < I₂ := integral_wt_rpow_lt continuousOn_id (fun _ ht ↦ ht.1) (by fun_prop)
      (by fun_prop) (fun _ ht ↦ by nlinarith [ht.1]) (fun _ ht ↦ by linarith [ht.1]) fun _ ht ↦ by
        rw [Real.rpow_neg (by nlinarith [ht.1]), Real.rpow_neg (by linarith [ht.1])]
        exact inv_strictAnti₀ (Real.rpow_pos_of_pos (by linarith [ht.1]) _)
          (Real.rpow_lt_rpow (by linarith [ht.1]) (by nlinarith [ht.2]) (by norm_num))
    have hK : K₂ < K₁ := integral_wt_rpow_lt (by fun_prop) (fun _ ht ↦ sub_pos.mpr ht.2)
      (by fun_prop) (by fun_prop) (fun _ ht ↦ by linarith [ht.1]) (fun _ ht ↦ by nlinarith [ht.1])
      fun _ ht ↦ Real.rpow_lt_rpow (by linarith [ht.1]) (by nlinarith [ht.2]) (by norm_num)
    linarith [(one_lt_div hI1_pos).mpr hI, (div_lt_one hK1_pos).mpr hK]
  · linarith
  · have hI : I₂ < I₁ := integral_wt_rpow_lt continuousOn_id (fun _ ht ↦ ht.1) (by fun_prop)
      (by fun_prop) (fun _ ht ↦ by linarith [ht.1]) (fun _ ht ↦ by nlinarith [ht.1]) fun _ ht ↦ by
        rw [Real.rpow_neg (by linarith [ht.1]), Real.rpow_neg (by nlinarith [ht.1])]
        exact inv_strictAnti₀ (Real.rpow_pos_of_pos (by nlinarith [ht.1]) _)
          (Real.rpow_lt_rpow (by nlinarith [ht.1]) (by nlinarith [ht.2]) (by norm_num))
    have hK : K₁ < K₂ := integral_wt_rpow_lt (by fun_prop) (fun _ ht ↦ sub_pos.mpr ht.2)
      (by fun_prop) (by fun_prop) (fun _ ht ↦ by nlinarith [ht.1]) (fun _ ht ↦ by linarith [ht.1])
      fun _ ht ↦ Real.rpow_lt_rpow (by nlinarith [ht.1]) (by nlinarith [ht.2]) (by norm_num)
    linarith [(div_lt_one hI1_pos).mpr hI, (one_lt_div hK1_pos).mpr hK]

private lemma conj_sigma100_ne_sigma011_of_im_pos_re_le_one {lam : ℂ} (hv : 0 < lam.im)
    (hu : lam.re ≤ 1) : starRingEnd ℂ (sigma100 lam) ≠ sigma011 lam := by
  intro heq
  have hlam : lam ∈ slitCut := mem_slitCut.mpr (Or.inl hv.ne')
  have hne := ne_zero_of_mem_slitCut hlam
  have hslit : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 : ℂ) + (-lam) * (t : ℂ) ∈ Complex.slitPlane :=
    fun _ ht ↦ by simpa [sub_eq_add_neg, mul_comm] using one_sub_mul_mem_slitPlane hlam ht.1
  have hzim : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ((1 : ℂ) + (-lam) * (t : ℂ)).im < 0 := fun _ ht ↦ by
    simp only [neg_mul, Complex.add_im, Complex.one_im, Complex.neg_im, Complex.mul_im,
      Complex.ofReal_im, mul_zero, Complex.ofReal_re, zero_add, Left.neg_neg_iff]
    exact mul_pos hv ht.1
  have ⟨hA1, hB1, hA2, hB2, hM_le, hcheb_pos, _⟩ := ik_pair_properties hslit hzim
  set I₁ : ℂ := ∫ t in (0 : ℝ)..1,
    (wt t : ℂ) * (t : ℂ) * ((1 : ℂ) + (-lam) * (t : ℂ)) ^ (-(1 / 2 : ℂ))
  set K₁ : ℂ := ∫ t in (0 : ℝ)..1,
    (wt t : ℂ) * (1 - (t : ℂ)) * ((1 : ℂ) + (-lam) * (t : ℂ)) ^ (1 / 2 : ℂ)
  have hn_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < ‖(1 : ℂ) + (-lam) * (t : ℂ)‖ := fun t ht ↦
    norm_pos_iff.mpr fun h0 ↦ by have := hzim t ht; rw [h0] at this; simp at this
  have hnsq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (‖(1 : ℂ) + (-lam) * (t : ℂ)‖ / t) ^ 2 = (1 / t - lam.re) ^ 2 + lam.im ^ 2 := fun t ht ↦ by
    rw [div_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.mul_re, Complex.mul_im]; field_simp [ht.1.ne']; ring
  have hIK_im : 0 < (I₁ * K₁).im := hcheb_pos
    (fun t₁ ht₁ t₂ ht₂ hlt ↦ by
      dsimp only
      have hs : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t / ((1 - t) * ‖(1 : ℂ) + (-lam) * (t : ℂ)‖) =
          ((1 - t) * (‖(1 : ℂ) + (-lam) * (t : ℂ)‖ / t))⁻¹ := fun t ht ↦ by
        field_simp [ht.1.ne', (sub_pos.mpr ht.2).ne', (hn_pos t ht).ne']
      rw [hs t₁ ht₁, hs t₂ ht₂]
      refine inv_strictAnti₀ (mul_pos (sub_pos.mpr ht₂.2) (div_pos (hn_pos t₂ ht₂) ht₂.1))
        (mul_lt_mul (by linarith) ?_ (div_pos (hn_pos t₂ ht₂) ht₂.1) (sub_pos.mpr ht₁.2).le)
      have hsq : (‖(1 : ℂ) + (-lam) * (t₂ : ℂ)‖ / t₂) ^ 2 <
          (‖(1 : ℂ) + (-lam) * (t₁ : ℂ)‖ / t₁) ^ 2 := by
        rw [hnsq t₂ ht₂, hnsq t₁ ht₁]
        nlinarith [one_div_lt_one_div_of_lt ht₁.1 hlt, (one_lt_div ht₂.1).mpr ht₂.2]
      nlinarith [div_pos (hn_pos t₂ ht₂) ht₂.1, div_pos (hn_pos t₁ ht₁) ht₁.1])
    (fun t₁ ht₁ t₂ ht₂ hlt ↦ by
      dsimp only; rw [← inv_sub_lt_iff
        (div_pos (neg_pos.mpr (cpow_half_re_pos_im_neg (hzim t₁ ht₁)).2)
          (cpow_half_re_pos_im_neg (hzim t₁ ht₁)).1)
        (div_pos (neg_pos.mpr (cpow_half_re_pos_im_neg (hzim t₂ ht₂)).2)
          (cpow_half_re_pos_im_neg (hzim t₂ ht₂)).1),
        cpow_half_cot_eq (hzim t₁ ht₁), cpow_half_cot_eq (hzim t₂ ht₂)]
      have hv' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 2 * ((1 : ℂ) + (-lam) * (t : ℂ)).re /
          (-((1 : ℂ) + (-lam) * (t : ℂ)).im) = (2 / lam.im) * (1 / t - lam.re) := fun t ht ↦ by
        simp [Complex.mul_re, Complex.mul_im]; field_simp [hv.ne', ht.1.ne']; ring
      rw [hv' t₂ ht₂, hv' t₁ ht₁]
      exact mul_lt_mul_of_pos_left (sub_lt_sub_right (one_div_lt_one_div_of_lt ht₁.1 hlt) _)
        (div_pos (by norm_num) hv))
  have hW_im : 0 < (lam * I₁ * K₁).im := by
    rw [mul_assoc, Complex.mul_im]
    by_cases hre0 : 0 ≤ lam.re
    · rw [Complex.mul_re]; nlinarith [mul_pos hA1 hA2, mul_pos hB1 hB2]
    · push Not at hre0; set R := ‖lam‖
      have hRsq : R ^ 2 = lam.re ^ 2 + lam.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hRadd : 0 < R + lam.re := by nlinarith [norm_pos_iff.mpr hne, sq_nonneg (R + lam.re)]
      have hB1_le : I₁.im ≤ ((R + lam.re) / lam.im) * I₁.re := hM_le _ fun t ht ↦ by
        set zt : ℂ := (1 : ℂ) + (-lam) * (t : ℂ)
        have ⟨_, him, h2a, _, _⟩ := cpow_half_re_im_identities (hzim t ht)
        have hzre : zt.re = 1 - lam.re * t := by simp [zt, Complex.mul_re]; ring
        have hzim' : -zt.im = lam.im * t := by simp [zt, Complex.mul_im]
        set u := (zt ^ (1 / 2 : ℂ)).re; set w := -(zt ^ (1 / 2 : ℂ)).im
        have htri : t * R ≤ 1 + ‖zt‖ := by
          simpa [show (1 : ℂ) - zt = (t : ℂ) * lam by dsimp only [zt]; ring, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg ht.1.le] using norm_sub_le (1 : ℂ) zt
        have hmul1 := mul_le_mul_of_nonneg_right (by linarith : t * (R - lam.re) ≤ 2 * u ^ 2)
          (mul_pos hv (neg_pos.mpr (cpow_half_re_pos_im_neg (hzim t ht)).2)).le
        have hrhs : (2 * u ^ 2) * (lam.im * w) = t * lam.im * (lam.im * u) := by
          linear_combination lam.im * u * (by linarith : 2 * u * w = lam.im * t)
        have h3 := le_of_mul_le_mul_left
          (by linarith : t * lam.im * ((R - lam.re) * w) ≤ t * lam.im * (lam.im * u))
          (mul_pos ht.1 hv)
        have h4 : lam.im ^ 2 * w ≤ (R + lam.re) * (lam.im * u) := by
          have hm := mul_le_mul_of_nonneg_left h3 hRadd.le
          have hdiff : (R + lam.re) * ((R - lam.re) * w) = lam.im ^ 2 * w := by
            linear_combination w * hRsq
          linarith
        dsimp only; rw [div_mul_eq_mul_div, le_div_iff₀ hv]; nlinarith
      have h1 : (I₁ * K₁).im < ((R + lam.re) / lam.im) * I₁.re * K₁.re := by
        rw [Complex.mul_im]; nlinarith [mul_le_mul_of_nonneg_right hB1_le hA2.le, mul_pos hA1 hB2]
      have h4 : lam.im * (I₁.re * K₁.re) + lam.re * (((R + lam.re) / lam.im) * I₁.re * K₁.re) =
          (R * (R + lam.re) / lam.im) * (I₁.re * K₁.re) := by field_simp [hv.ne']; nlinarith
      have hpos : 0 < (R * (R + lam.re) / lam.im) * (I₁.re * K₁.re) := by
        have := norm_pos_iff.mpr hne; positivity
      rw [Complex.mul_re]; nlinarith [mul_lt_mul_of_neg_left h1 hre0, mul_pos hB1 hB2]
  have hdiff : sigma100 lam - sigma011 lam = (4 * Real.pi * Complex.I / 3) / (lam * I₁ * K₁) := by
    rw [sigma100_sub_sigma011 hlam,
      show phi1 lam = 2 * lam * I₁ from phi1_def lam ▸ congrArg (2 * lam * ·)
        (intervalIntegral.integral_congr_ae (Eventually.of_forall fun _ _ ↦ by ring_nf)),
      show alpha1 lam = 2 * lam * K₁ by
        rw [alpha1_eq_integral hlam, ← integral_wt_one_sub_eq_ratio]; congr 1
        exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun _ _ ↦ by ring_nf)]
    field_simp [hne, show I₁ ≠ 0 from fun h0 ↦ by simp [h0] at hA1,
      show K₁ ≠ 0 from fun h0 ↦ by simp [h0] at hA2]; ring
  have hns : 0 < Complex.normSq (lam * I₁ * K₁) :=
    Complex.normSq_pos.mpr fun h0 ↦ by rw [h0] at hW_im; simp at hW_im
  have hre : 0 < (sigma100 lam - sigma011 lam).re := by
    rw [hdiff, div_eq_mul_inv, Complex.mul_re, Complex.inv_re, Complex.inv_im,
      show (4 * Real.pi * Complex.I / 3).re = 0 by simp [Complex.div_ofNat_re, Complex.mul_re],
      show (4 * Real.pi * Complex.I / 3).im = 4 * Real.pi / 3 by
        simp [Complex.div_ofNat_im, Complex.mul_im], zero_mul, zero_sub, neg_div, mul_neg, neg_neg]
    exact mul_pos (by positivity) (div_pos hW_im hns)
  linarith [show (sigma100 lam - sigma011 lam).re = 0 by rw [← heq]; simp]

private lemma conj_sigma100_ne_sigma011_of_im_pos_one_le_re {lam : ℂ} (hv : 0 < lam.im)
    (hu : 1 ≤ lam.re) : starRingEnd ℂ (sigma100 lam) ≠ sigma011 lam := by
  intro heq; have hlam : lam ∈ slitCut := mem_slitCut.mpr (Or.inl hv.ne')
  have hslit : ∀ x ∈ Set.Icc (0 : ℝ) 1, (-lam) + (1 : ℂ) * (x : ℂ) ∈ Complex.slitPlane :=
    fun _ hx ↦ by simpa [sub_eq_add_neg, add_comm] using ofReal_sub_mem_slitPlane hlam hx.1
  have hzim : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ((-lam) + (1 : ℂ) * (x : ℂ)).im < 0 := fun _ _ ↦ by simp [hv]
  have ⟨hC1, hD1, hC2, hD2, _, _, hcheb_neg⟩ := ik_pair_properties hslit hzim
  set I₂ : ℂ := ∫ x in (0 : ℝ)..1,
    (wt x : ℂ) * (x : ℂ) * ((-lam) + (1 : ℂ) * (x : ℂ)) ^ (-(1 / 2 : ℂ))
  set K₂ : ℂ := ∫ x in (0 : ℝ)..1,
    (wt x : ℂ) * (1 - (x : ℂ)) * ((-lam) + (1 : ℂ) * (x : ℂ)) ^ (1 / 2 : ℂ)
  have hm_pos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < ‖(-lam) + (1 : ℂ) * (x : ℂ)‖ := fun x hx ↦
    norm_pos_iff.mpr fun h0 ↦ by have := hzim x hx; rw [h0] at this; simp at this
  have hmsq : ∀ x : ℝ, ‖(-lam) + (1 : ℂ) * (x : ℂ)‖ ^ 2 = (lam.re - x) ^ 2 + lam.im ^ 2 := fun x ↦
    by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have hIK_im : (I₂ * K₂).im < 0 := hcheb_neg
    (fun x₁ hx₁ x₂ hx₂ hlt ↦ by
      dsimp only
      have hm_lt : ‖(-lam) + (1 : ℂ) * (x₂ : ℂ)‖ < ‖(-lam) + (1 : ℂ) * (x₁ : ℂ)‖ := by
        have : ‖(-lam) + (1 : ℂ) * (x₂ : ℂ)‖ ^ 2 < ‖(-lam) + (1 : ℂ) * (x₁ : ℂ)‖ ^ 2 := by
          rw [hmsq, hmsq]; nlinarith [hx₁.2, hx₂.2]
        nlinarith [hm_pos x₁ hx₁, hm_pos x₂ hx₂]
      rw [div_lt_div_iff₀ (mul_pos (sub_pos.mpr hx₁.2) (hm_pos x₁ hx₁))
        (mul_pos (sub_pos.mpr hx₂.2) (hm_pos x₂ hx₂))]
      exact mul_lt_mul hlt (mul_lt_mul (by linarith) hm_lt.le (hm_pos x₂ hx₂)
        (sub_pos.mpr hx₁.2).le).le (mul_pos (sub_pos.mpr hx₂.2) (hm_pos x₂ hx₂)) hx₂.1.le)
    (fun a ha b hb hab ↦ by
      dsimp only; rw [← inv_sub_lt_iff
        (div_pos (neg_pos.mpr (cpow_half_re_pos_im_neg (hzim b hb)).2)
          (cpow_half_re_pos_im_neg (hzim b hb)).1)
        (div_pos (neg_pos.mpr (cpow_half_re_pos_im_neg (hzim a ha)).2)
          (cpow_half_re_pos_im_neg (hzim a ha)).1),
        cpow_half_cot_eq (hzim a ha), cpow_half_cot_eq (hzim b hb)]
      simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.mul_re,
        Complex.mul_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_mul, sub_zero, add_zero, neg_neg]
      exact div_lt_div_of_pos_right (by linarith) hv)
  have hIK_re : 0 < (I₂ * K₂).re := by
    rw [Complex.mul_re]; nlinarith [mul_pos hC1 hC2, mul_pos hD1 hD2]
  have hZ_im : 0 < (lam * starRingEnd ℂ (I₂ * K₂)).im := by
    rw [Complex.mul_im, Complex.conj_re, Complex.conj_im]; nlinarith
  have hinv_diff : (sigma100 lam)⁻¹ - (sigma011 lam)⁻¹ =
      (-(4 * Real.pi * Complex.I / 3)) * (lam / (I₂ * K₂)) := by
    rw [inv_sigma100_sub_inv_sigma011 hlam,
      show phi2 lam = 2 * Complex.I * I₂ from phi2_def lam ▸ congrArg (2 * Complex.I * ·)
        (intervalIntegral.integral_congr_ae (Eventually.of_forall fun _ _ ↦ by ring_nf)),
      show alpha2 lam = -2 * Complex.I * K₂ by
        rw [alpha2_eq_integral hlam, ← integral_wt_one_sub_eq_ratio]; congr 1
        exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun _ _ ↦ by ring_nf),
      show (2 * Complex.I * I₂) * (-2 * Complex.I * K₂) = 4 * (I₂ * K₂) by
        linear_combination -4 * (I₂ * K₂) * Complex.I_sq]
    field_simp [show I₂ ≠ 0 from fun h0 ↦ by simp [h0] at hC1,
      show K₂ ≠ 0 from fun h0 ↦ by simp [h0] at hC2]; ring
  have hns : 0 < Complex.normSq (I₂ * K₂) :=
    Complex.normSq_pos.mpr fun h0 ↦ by rw [h0] at hIK_re; simp at hIK_re
  have hre : 0 < ((sigma100 lam)⁻¹ - (sigma011 lam)⁻¹).re := by
    rw [hinv_diff, Complex.mul_re,
      show (-(4 * Real.pi * Complex.I / 3)).re = 0 by simp [Complex.div_ofNat_re, Complex.mul_re],
      show (-(4 * Real.pi * Complex.I / 3)).im = -(4 * Real.pi / 3) by
        simp [Complex.div_ofNat_im, Complex.mul_im],
      show (lam / (I₂ * K₂)).im = (lam * starRingEnd ℂ (I₂ * K₂)).im / Complex.normSq (I₂ * K₂) by
        rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, zero_add, div_eq_mul_inv]]
    linarith [mul_pos (by positivity : 0 < 4 * Real.pi / 3) (div_pos hZ_im hns)]
  linarith [show ((sigma100 lam)⁻¹ - (sigma011 lam)⁻¹).re = 0 by
    rw [← show starRingEnd ℂ ((sigma100 lam)⁻¹) = (sigma011 lam)⁻¹ by rw [map_inv₀, heq]]; simp]

/-- On the upper half-plane $\mathrm{Im}(\lambda) > 0$, the period-quotient equation
$\overline{\sigma(1,0,0;\lambda)} = \sigma(0,1,1;\lambda)$ has no solutions. -/
theorem conj_sigma100_ne_sigma011_of_im_pos {lam : ℂ} (h : 0 < lam.im) :
    starRingEnd ℂ (sigma100 lam) ≠ sigma011 lam :=
  (le_total lam.re 1).elim
    (conj_sigma100_ne_sigma011_of_im_pos_re_le_one h)
    (conj_sigma100_ne_sigma011_of_im_pos_one_le_re h)

/-- **Global uniqueness of the period-quotient equation on `slitCut`**: for every
$\lambda \in \mathbb{C} \setminus [0, \infty)$,
$\overline{\sigma(1,0,0;\lambda)} = \sigma(0,1,1;\lambda)$ if and only if $\lambda = -1$. -/
theorem conj_sigma100_eq_sigma011_iff {lam : ℂ} (hlam : lam ∈ slitCut) :
    starRingEnd ℂ (sigma100 lam) = sigma011 lam ↔ lam = -1 := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; simp⟩
  rcases lt_trichotomy lam.im 0 with hlt | heq_im | hgt
  · refine absurd (a := starRingEnd ℂ (sigma100 (starRingEnd ℂ lam)) =
      sigma011 (starRingEnd ℂ lam)) ?_ (conj_sigma100_ne_sigma011_of_im_pos (by simp [hlt]))
    rw [sigma100_conj hlam, sigma011_conj hlam, map_neg, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
    have h := congrArg (starRingEnd ℂ) heq
    simp only [RingHomCompTriple.comp_apply, RingHom.id_apply] at h; rw [h]
  · have hre : lam.re < 0 := (mem_slitCut.mp hlam).resolve_left (not_not.mpr heq_im)
    have hcast : lam = (lam.re : ℂ) := Complex.ext rfl (by simp [heq_im])
    rw [hcast] at heq ⊢; rw [(conj_sigma100_eq_sigma011_iff_of_neg hre).mp heq]; norm_num
  · exact absurd heq (conj_sigma100_ne_sigma011_of_im_pos hgt)

/-- Non-vacuity witness: $\sigma(1,0,0;-1) \ne 0$. -/
theorem sigma100_neg_one_ne_zero : sigma100 (-1) ≠ 0 := by simp

/-- Non-vacuity positive witness: $\overline{\sigma(1,0,0;-1)} = \sigma(0,1,1;-1)$. -/
theorem conj_sigma100_neg_one_eq_sigma011 : starRingEnd ℂ (sigma100 (-1)) = sigma011 (-1) :=
  (conj_sigma100_eq_sigma011_iff neg_one_mem_slitCut).mpr rfl

/-- Non-vacuity negative witness:
$\overline{\sigma(1,0,0;\mathrm{i})} \ne \sigma(0,1,1;\mathrm{i})$. -/
theorem conj_sigma100_I_ne_sigma011 : starRingEnd ℂ (sigma100 Complex.I) ≠ sigma011 Complex.I :=
  conj_sigma100_ne_sigma011_of_im_pos (by simp)

end PaperLib.EllipticIntegral
