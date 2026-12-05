module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Markovian Exponential-Memory Localization and Continuous-Time Energy Estimates

Reusable Banach-space, normed-space, and symmetric-bilinear infrastructure for localizing Volterra
convolution operators with finite exponential-sum kernels into Markovian systems of first-order
ordinary differential equations, together with continuous-time a priori energy-dissipation
estimates.

## Main declarations

- `NumericalAnalysis.expMemoryAux` and its algebraic, norm, and operator-commutation API
  (`expMemoryAux_def`, `expMemoryAux_zero`, `expMemoryAux_zero_fun`, `expMemoryAux_zero_rate`,
  `expMemoryAux_congr`, `expMemoryAux_eq_exp_smul_integral`, `expMemoryAux_add`,
  `expMemoryAux_neg`, `expMemoryAux_sub`, `expMemoryAux_smul`, `norm_expMemoryAux_le`,
  `norm_expMemoryAux_le_of_norm_le`, `map_expMemoryAux_of_intervalIntegrable`, `map_expMemoryAux`,
  `expMemoryAux_const`).
- ODE localization, Duhamel uniqueness, and multi-mode convolution collapse:
  `NumericalAnalysis.hasDerivAt_expMemoryAux`,
  `NumericalAnalysis.hasDerivAt_expMemoryAux_of_continuous`,
  `NumericalAnalysis.deriv_expMemoryAux`,
  `NumericalAnalysis.deriv_expMemoryAux_add_smul_sub`,
  `NumericalAnalysis.eq_expMemoryAux_of_hasDerivAt`,
  `NumericalAnalysis.eq_expMemoryAux_of_hasDerivAt_Ioo`,
  `NumericalAnalysis.sum_map_expMemoryAux_eq_intervalIntegral_of_continuousOn`,
  `NumericalAnalysis.sum_map_expMemoryAux_eq_intervalIntegral`.
- Continuous-time bilinear energy estimate and bilinear chain rule:
  `NumericalAnalysis.bilinear_young_le`, `NumericalAnalysis.bilinear_aux_eq_sub_of_ode`,
  `NumericalAnalysis.memory_pointwise_energy_eq`,
  `NumericalAnalysis.memory_pointwise_dissipation_le`,
  `NumericalAnalysis.memory_pointwise_young_le`,
  `NumericalAnalysis.intervalIntegral_memory_energy_le`,
  `NumericalAnalysis.intervalIntegral_memory_energy_le_of_ode`,
  `NumericalAnalysis.hasDerivAt_clm_bilinear_self`.
-/

@[expose] public section

open MeasureTheory

namespace NumericalAnalysis

/-! ### Markovian Internal-Variable Exponential Memory Functional -/

section ExpMemoryBasic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Markovian internal-variable exponential memory functional
`∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) • u s` associated with relaxation rate `lam : ℝ`
and normed-space-valued history `u : ℝ → E`. -/
noncomputable def expMemoryAux (lam : ℝ) (u : ℝ → E) (t : ℝ) : E :=
  ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) • u s

lemma expMemoryAux_def (lam : ℝ) (u : ℝ → E) (t : ℝ) :
    expMemoryAux lam u t = ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) • u s := rfl

@[simp, grind =] lemma expMemoryAux_zero (lam : ℝ) (u : ℝ → E) : expMemoryAux lam u 0 = 0 := by
  simp only [expMemoryAux_def, intervalIntegral.integral_same]

@[simp, grind =] lemma expMemoryAux_zero_fun (lam : ℝ) (t : ℝ) :
    expMemoryAux lam (0 : ℝ → E) t = 0 := by
  simp only [expMemoryAux_def, Pi.zero_apply, smul_zero, intervalIntegral.integral_zero]

@[simp, grind =] lemma expMemoryAux_zero_rate (u : ℝ → E) (t : ℝ) :
    expMemoryAux 0 u t = ∫ s in (0 : ℝ)..t, u s := by
  simp only [expMemoryAux_def, neg_zero, zero_mul, Real.exp_zero, one_smul]

/-- Congruence of `expMemoryAux` for histories agreeing on `Set.uIcc 0 t`. -/
theorem expMemoryAux_congr (lam : ℝ) {u v : ℝ → E} {t : ℝ} (h : Set.EqOn u v (Set.uIcc 0 t)) :
    expMemoryAux lam u t = expMemoryAux lam v t := by
  rw [expMemoryAux_def, expMemoryAux_def]
  exact intervalIntegral.integral_congr fun s hs ↦ by rw [h hs]

/-- Factorized representation pulling the outer decay factor `Real.exp (-lam * t)` outside the
Bochner interval integral. -/
theorem expMemoryAux_eq_exp_smul_integral (lam : ℝ) (u : ℝ → E) (t : ℝ) :
    expMemoryAux lam u t = Real.exp (-lam * t) • ∫ s in (0 : ℝ)..t, Real.exp (lam * s) • u s := by
  rw [expMemoryAux_def, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hexp : -lam * (t - s) = -lam * t + lam * s := by ring
  rw [smul_smul, ← Real.exp_add, hexp]

private lemma intervalIntegrable_exp_smul (lam : ℝ) {u : ℝ → E} {t : ℝ}
    (hu : IntervalIntegrable u volume 0 t) :
    IntervalIntegrable (fun s ↦ Real.exp (-lam * (t - s)) • u s) volume 0 t := by
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (-lam * (t - s))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  exact hu.continuousOn_smul hcont.continuousOn

/-- Additivity of `expMemoryAux` in the input history under `IntervalIntegrable` on `0..t`. -/
theorem expMemoryAux_add (lam : ℝ) {u v : ℝ → E} {t : ℝ}
    (hu : IntervalIntegrable u volume 0 t) (hv : IntervalIntegrable v volume 0 t) :
    expMemoryAux lam (u + v) t = expMemoryAux lam u t + expMemoryAux lam v t := by
  simp only [expMemoryAux_def, Pi.add_apply, smul_add]
  exact intervalIntegral.integral_add
    (intervalIntegrable_exp_smul lam hu) (intervalIntegrable_exp_smul lam hv)

@[simp, grind =] lemma expMemoryAux_neg (lam : ℝ) (u : ℝ → E) (t : ℝ) :
    expMemoryAux lam (-u) t = -expMemoryAux lam u t := by
  simp only [expMemoryAux_def, Pi.neg_apply, smul_neg, intervalIntegral.integral_neg]

/-- Subtraction linearity of `expMemoryAux` under `IntervalIntegrable` on `0..t`. -/
theorem expMemoryAux_sub (lam : ℝ) {u v : ℝ → E} {t : ℝ}
    (hu : IntervalIntegrable u volume 0 t) (hv : IntervalIntegrable v volume 0 t) :
    expMemoryAux lam (u - v) t = expMemoryAux lam u t - expMemoryAux lam v t := by
  simp only [expMemoryAux_def, Pi.sub_apply, smul_sub]
  exact intervalIntegral.integral_sub
    (intervalIntegrable_exp_smul lam hu) (intervalIntegrable_exp_smul lam hv)

/-- Scalar homogeneity of `expMemoryAux` in the input history. -/
@[simp, grind =] theorem expMemoryAux_smul (lam c : ℝ) (u : ℝ → E) (t : ℝ) :
    expMemoryAux lam (c • u) t = c • expMemoryAux lam u t := by
  simp only [expMemoryAux_def, Pi.smul_apply, smul_comm _ c, intervalIntegral.integral_smul]

/-- Bochner norm estimate for `expMemoryAux` on `[0, t]` (`0 ≤ t`). -/
theorem norm_expMemoryAux_le (lam : ℝ) {u : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hu : IntervalIntegrable u volume 0 t) :
    ‖expMemoryAux lam u t‖ ≤ ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * ‖u s‖ := by
  rw [expMemoryAux_def]
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (-lam * (t - s))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  refine intervalIntegral.norm_integral_le_of_norm_le ht
    (Filter.Eventually.of_forall fun s _ ↦ ?_) (hu.norm.continuousOn_mul hcont.continuousOn)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- Uniform norm bound `‖expMemoryAux lam u t‖ ≤ M * t` for nonnegative relaxation rate `0 ≤ lam`
and `0 ≤ t`. -/
theorem norm_expMemoryAux_le_of_norm_le {lam t M : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t)
    {u : ℝ → E} (hM : ∀ s ∈ Set.Ioc 0 t, ‖u s‖ ≤ M) :
    ‖expMemoryAux lam u t‖ ≤ M * t := by
  rw [expMemoryAux_def]
  have hbound : ∀ s ∈ Set.uIoc 0 t, ‖Real.exp (-lam * (t - s)) • u s‖ ≤ M := by
    rw [Set.uIoc_of_le ht]
    intro s hs
    have hexp : Real.exp (-lam * (t - s)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [sub_nonneg.2 hs.2]
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hexp).trans (hM s hs)
  calc ‖∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) • u s‖
      ≤ M * |t - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = M * t := by rw [sub_zero, abs_of_nonneg ht]

private lemma hasDerivAt_exp_const_mul (a s : ℝ) :
    HasDerivAt (fun r ↦ Real.exp (a * r)) (Real.exp (a * s) * a) s := by
  have hlin : HasDerivAt (fun r : ℝ ↦ a * r) a s := by
    simpa only [smul_eq_mul, mul_one] using (hasDerivAt_id' s).fun_const_smul a
  exact hlin.exp

private lemma hasDerivAt_exp_smul_of_ode {lam s : ℝ} {u c : ℝ → E}
    (hc : HasDerivAt c (u s - lam • c s) s) :
    HasDerivAt (fun r ↦ Real.exp (lam * r) • c r) (Real.exp (lam * s) • u s) s := by
  convert (hasDerivAt_exp_const_mul lam s).fun_smul hc using 1
  rw [smul_sub, smul_smul, mul_comm (Real.exp (lam * s)) lam]; abel

end ExpMemoryBasic

section ExpMemoryComplete
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Any continuous linear map commutes with `expMemoryAux` for an interval-integrable history on
`0..t`. -/
theorem map_expMemoryAux_of_intervalIntegrable
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) (lam : ℝ) {u : ℝ → E} {t : ℝ} (hu : IntervalIntegrable u volume 0 t) :
    L (expMemoryAux lam u t) = expMemoryAux lam (L ∘ u) t := by
  rw [expMemoryAux_def, expMemoryAux_def,
    ← L.intervalIntegral_comp_comm (intervalIntegrable_exp_smul lam hu)]
  exact intervalIntegral.integral_congr fun s _ ↦ by simp only [Function.comp_apply, map_smul]

/-- Any continuous linear map commutes with `expMemoryAux` for a history continuous on
`Set.uIcc 0 t`. -/
theorem map_expMemoryAux
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) (lam : ℝ) {u : ℝ → E} {t : ℝ} (hu : ContinuousOn u (Set.uIcc 0 t)) :
    L (expMemoryAux lam u t) = expMemoryAux lam (L ∘ u) t :=
  map_expMemoryAux_of_intervalIntegrable L lam hu.intervalIntegrable

/-- Closed-form evaluation of `expMemoryAux` on a constant history `fun _ ↦ x` for `lam ≠ 0`. -/
theorem expMemoryAux_const {lam : ℝ} (hlam : lam ≠ 0) (x : E) (t : ℝ) :
    expMemoryAux lam (fun _ ↦ x) t = ((1 - Real.exp (-lam * t)) / lam) • x := by
  rw [expMemoryAux_eq_exp_smul_integral, intervalIntegral.integral_smul_const]
  have hderiv : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt (fun r ↦ Real.exp (lam * r) / lam) (Real.exp (lam * s)) s := fun s _ ↦ by
    simpa only [mul_div_cancel_right₀ _ hlam] using (hasDerivAt_exp_const_mul lam s).div_const lam
  have hint : IntervalIntegrable (fun s ↦ Real.exp (lam * s)) volume 0 t :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, mul_zero, Real.exp_zero,
    smul_smul]
  congr 1
  have h1 : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  linear_combination (1 / lam) * h1

/-- Exact ODE localization of the exponential memory functional: if `u` is interval-integrable on
`0..t`, strongly measurable at `nhds t`, and continuous at `t`, then `c = expMemoryAux lam u`
satisfies `HasDerivAt c (u t - lam • c t) t`. -/
theorem hasDerivAt_expMemoryAux (lam : ℝ) {u : ℝ → E} {t : ℝ}
    (hu_int : IntervalIntegrable u volume 0 t)
    (hu_meas : StronglyMeasurableAtFilter u (nhds t))
    (hu_cont : ContinuousAt u t) :
    HasDerivAt (expMemoryAux lam u) (u t - lam • expMemoryAux lam u t) t := by
  have hfun : expMemoryAux lam u =
      fun τ ↦ Real.exp (-lam * τ) • ∫ s in (0 : ℝ)..τ, Real.exp (lam * s) • u s := by
    ext τ; exact expMemoryAux_eq_exp_smul_integral lam u τ
  rw [hfun]
  have hexp_cont : Continuous (fun s : ℝ ↦ Real.exp (lam * s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hint' : IntervalIntegrable (fun s ↦ Real.exp (lam * s) • u s) volume 0 t :=
    hu_int.continuousOn_smul hexp_cont.continuousOn
  have hmeas' : StronglyMeasurableAtFilter (fun s ↦ Real.exp (lam * s) • u s) (nhds t) := by
    rcases hu_meas with ⟨s, hs, hsm⟩
    exact ⟨s, hs, hexp_cont.aestronglyMeasurable.smul hsm⟩
  have hF : HasDerivAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, Real.exp (lam * s) • u s)
      (Real.exp (lam * t) • u t) t :=
    intervalIntegral.integral_hasDerivAt_right hint' hmeas' (hexp_cont.continuousAt.smul hu_cont)
  convert (hasDerivAt_exp_const_mul (-lam) t).fun_smul hF using 1
  rw [smul_smul, smul_smul, ← Real.exp_add]
  have h0 : -lam * t + lam * t = 0 := by ring
  have h1 : Real.exp (-lam * t) * -lam = -(lam * Real.exp (-lam * t)) := by ring
  rw [h0, Real.exp_zero, one_smul, h1, neg_smul, ← sub_eq_add_neg]

/-- Exact ODE localization of `expMemoryAux` for any globally continuous input `u : ℝ → E`. -/
theorem hasDerivAt_expMemoryAux_of_continuous (lam : ℝ) {u : ℝ → E} (hu : Continuous u) (t : ℝ) :
    HasDerivAt (expMemoryAux lam u) (u t - lam • expMemoryAux lam u t) t :=
  hasDerivAt_expMemoryAux lam (hu.intervalIntegrable 0 t)
    (hu.stronglyMeasurableAtFilter volume (nhds t)) hu.continuousAt

/-- Explicit `deriv` formula for `expMemoryAux` on a continuous input `u : ℝ → E`. -/
theorem deriv_expMemoryAux (lam : ℝ) {u : ℝ → E} (hu : Continuous u) (t : ℝ) :
    deriv (expMemoryAux lam u) t = u t - lam • expMemoryAux lam u t :=
  (hasDerivAt_expMemoryAux_of_continuous lam hu t).deriv

/-- Residual form `c'(t) + lam • c(t) - u(t) = 0` of the localized auxiliary ODE for
`c = expMemoryAux lam u`. -/
theorem deriv_expMemoryAux_add_smul_sub (lam : ℝ) {u : ℝ → E} (hu : Continuous u) (t : ℝ) :
    deriv (expMemoryAux lam u) t + lam • expMemoryAux lam u t - u t = 0 := by
  rw [deriv_expMemoryAux lam hu t]; abel

/-- Duhamel ODE uniqueness for the localized memory equation: any curve `c : ℝ → E` with `c 0 = 0`
satisfying `HasDerivAt c (u s - lam • c s) s` on `Set.uIcc 0 t` coincides at `t` with
`expMemoryAux lam u t`. -/
theorem eq_expMemoryAux_of_hasDerivAt {lam : ℝ} {u c : ℝ → E} {t : ℝ}
    (hu : ContinuousOn u (Set.uIcc 0 t)) (hc0 : c 0 = 0)
    (hc : ∀ s ∈ Set.uIcc 0 t, HasDerivAt c (u s - lam • c s) s) :
    c t = expMemoryAux lam u t := by
  have hint : IntervalIntegrable (fun s ↦ Real.exp (lam * s) • u s) volume 0 t :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
      hu).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hasDerivAt_exp_smul_of_ode (hc s hs)) hint
  rw [hc0, smul_zero, sub_zero] at hftc
  have h0 : -lam * t + lam * t = 0 := by ring
  rw [expMemoryAux_eq_exp_smul_integral, hftc, smul_smul, ← Real.exp_add, h0, Real.exp_zero,
    one_smul]

/-- Interior-differentiability variant of Duhamel ODE uniqueness on `[0, t]` (`0 ≤ t`), assuming
continuity of `c` on `Set.Icc 0 t` and differentiability on the open interval `Set.Ioo 0 t`. -/
theorem eq_expMemoryAux_of_hasDerivAt_Ioo {lam : ℝ} {u c : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hu : ContinuousOn u (Set.Icc 0 t)) (hc_cont : ContinuousOn c (Set.Icc 0 t)) (hc0 : c 0 = 0)
    (hc : ∀ s ∈ Set.Ioo 0 t, HasDerivAt c (u s - lam • c s) s) :
    c t = expMemoryAux lam u t := by
  have hg_cont : ContinuousOn (fun r ↦ Real.exp (lam * r) • c r) (Set.Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul hc_cont
  have hint : IntervalIntegrable (fun s ↦ Real.exp (lam * s) • u s) volume 0 t := by
    rw [← Set.uIcc_of_le ht] at hu
    exact ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousOn.smul hu).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hg_cont
    (fun s hs ↦ hasDerivAt_exp_smul_of_ode (hc s hs)) hint
  rw [hc0, smul_zero, sub_zero] at hftc
  have h0 : -lam * t + lam * t = 0 := by ring
  rw [expMemoryAux_eq_exp_smul_integral, hftc, smul_smul, ← Real.exp_add, h0, Real.exp_zero,
    one_smul]

/-- Multi-mode Volterra convolution collapse for a history continuous on `Set.uIcc 0 t`: summing
`D k (expMemoryAux (lam k) u t)` over `k ∈ Finset.range m` recovers the Volterra integral with
exponential-sum operator kernel `∑ k, exp(-lam k * (t - s)) • D k`. -/
theorem sum_map_expMemoryAux_eq_intervalIntegral_of_continuousOn
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (m : ℕ) (lam : ℕ → ℝ) (D : ℕ → E →L[ℝ] F) {u : ℝ → E} {t : ℝ}
    (hu : ContinuousOn u (Set.uIcc 0 t)) :
    ∑ k ∈ Finset.range m, D k (expMemoryAux (lam k) u t) =
      ∫ s in (0 : ℝ)..t, ∑ k ∈ Finset.range m, Real.exp (-lam k * (t - s)) • D k (u s) := by
  have hint : ∀ k ∈ Finset.range m,
      IntervalIntegrable (fun s ↦ Real.exp (-lam k * (t - s)) • D k (u s)) volume 0 t := fun k _ ↦
    intervalIntegrable_exp_smul (lam k) ((D k).continuous.comp_continuousOn hu).intervalIntegrable
  rw [intervalIntegral.integral_finsetSum hint]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_expMemoryAux (D k) (lam k) hu, expMemoryAux_def]; rfl

/-- Multi-mode Volterra convolution collapse for a globally continuous history `u : ℝ → E`. -/
theorem sum_map_expMemoryAux_eq_intervalIntegral
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (m : ℕ) (lam : ℕ → ℝ) (D : ℕ → E →L[ℝ] F) {u : ℝ → E} (hu : Continuous u) (t : ℝ) :
    ∑ k ∈ Finset.range m, D k (expMemoryAux (lam k) u t) =
      ∫ s in (0 : ℝ)..t, ∑ k ∈ Finset.range m, Real.exp (-lam k * (t - s)) • D k (u s) :=
  sum_map_expMemoryAux_eq_intervalIntegral_of_continuousOn m lam D hu.continuousOn

end ExpMemoryComplete

/-! ### Continuous-Time Symmetric Bilinear-Form Energy Estimate -/

section ContinuousMemoryEnergy
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Symmetric positive semidefinite bilinear Young inequality:
`B₀ w p ≤ (1 / 2) * B₀ p p + (1 / 2) * B₀ w w`. -/
theorem bilinear_young_le {B₀ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hB₀_symm : ∀ x y, B₀ x y = B₀ y x) (hB₀_nonneg : ∀ x, 0 ≤ B₀ x x) (p w : V) :
    B₀ w p ≤ (1 / 2) * B₀ p p + (1 / 2) * B₀ w w := by
  have hnn : 0 ≤ B₀ (p - w) (p - w) := hB₀_nonneg (p - w)
  simp only [map_sub, LinearMap.sub_apply, hB₀_symm p w] at hnn; linarith

/-- Weak-ODE elimination of the auxiliary memory mode: if `B k = lam k • Btilde k` and
`Btilde k (cDeriv k) z + lam k * Btilde k (c k) z - Btilde k p z = 0`, then
`B k (c k) z = Btilde k (p - cDeriv k) z`. -/
theorem bilinear_aux_eq_sub_of_ode {B Btilde : ℕ → V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {lam : ℕ → ℝ} {k : ℕ}
    (hB_eq : B k = lam k • Btilde k) {p ck cDerivk z : V}
    (hode : Btilde k cDerivk z + lam k * Btilde k ck z - Btilde k p z = 0) :
    B k ck z = Btilde k (p - cDerivk) z := by
  rw [hB_eq, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, map_sub, LinearMap.sub_apply]
  linarith

/-- Exact pointwise algebraic energy identity for a localized `m`-mode memory system: splits
`B₀ p p + ∑ k, B k (c k) p = rhs` into instantaneous `Btilde`-dissipation of `p - cDeriv k` plus
the auxiliary rate pairing `∑ k, B k (c k) (cDeriv k)`. -/
theorem memory_pointwise_energy_eq (B₀ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (B Btilde : ℕ → V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (m : ℕ) {p : V} {c cDeriv : ℕ → V} {rhs : ℝ}
    (hprimal : B₀ p p + ∑ k ∈ Finset.range m, B k (c k) p = rhs)
    (haux : ∀ k ∈ Finset.range m, ∀ z : V, B k (c k) z = Btilde k (p - cDeriv k) z) :
    B₀ p p + ∑ k ∈ Finset.range m, Btilde k (p - cDeriv k) (p - cDeriv k) +
      ∑ k ∈ Finset.range m, B k (c k) (cDeriv k) = rhs := by
  have hmode : ∀ k ∈ Finset.range m,
      Btilde k (p - cDeriv k) (p - cDeriv k) + B k (c k) (cDeriv k) = B k (c k) p := fun k hk ↦ by
    rw [map_sub, haux k hk p, haux k hk (cDeriv k)]; ring
  rw [add_assoc, ← Finset.sum_add_distrib, Finset.sum_congr rfl hmode, hprimal]

/-- Pointwise dissipation bound obtained from `memory_pointwise_energy_eq` when each `Btilde k` is
positive semidefinite. -/
theorem memory_pointwise_dissipation_le (B₀ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (B Btilde : ℕ → V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (m : ℕ) {p : V} {c cDeriv : ℕ → V} {rhs : ℝ}
    (hBtilde_nonneg : ∀ k ∈ Finset.range m, ∀ x : V, 0 ≤ Btilde k x x)
    (hprimal : B₀ p p + ∑ k ∈ Finset.range m, B k (c k) p = rhs)
    (haux : ∀ k ∈ Finset.range m, ∀ z : V, B k (c k) z = Btilde k (p - cDeriv k) z) :
    B₀ p p + ∑ k ∈ Finset.range m, B k (c k) (cDeriv k) ≤ rhs := by
  have hid := memory_pointwise_energy_eq B₀ B Btilde m hprimal haux
  have hnn := Finset.sum_nonneg fun k hk ↦ hBtilde_nonneg k hk (p - cDeriv k)
  linarith

/-- Pointwise Young-absorbed energy-dissipation inequality: combining
`memory_pointwise_dissipation_le` with `rhs ≤ (1 / 2) * B₀ p p + (1 / 2) * G` yields
`B₀ p p + 2 * ∑ k, B k (c k) (cDeriv k) ≤ G`. -/
theorem memory_pointwise_young_le (B₀ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (B Btilde : ℕ → V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (m : ℕ) {p : V} {c cDeriv : ℕ → V} {rhs G : ℝ}
    (hBtilde_nonneg : ∀ k ∈ Finset.range m, ∀ x : V, 0 ≤ Btilde k x x)
    (hprimal : B₀ p p + ∑ k ∈ Finset.range m, B k (c k) p = rhs)
    (haux : ∀ k ∈ Finset.range m, ∀ z : V, B k (c k) z = Btilde k (p - cDeriv k) z)
    (hYoung : rhs ≤ (1 / 2) * B₀ p p + (1 / 2) * G) :
    B₀ p p + 2 * ∑ k ∈ Finset.range m, B k (c k) (cDeriv k) ≤ G := by
  linarith [memory_pointwise_dissipation_le B₀ B Btilde m hBtilde_nonneg hprimal haux]

/-- Integrated continuous-time a priori energy estimate on `[0, T]` (`0 ≤ T`) for a localized
multi-mode memory system with zero initial memory energy `B k (c k 0) (c k 0) = 0`. -/
theorem intervalIntegral_memory_energy_le (B₀ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (B Btilde : ℕ → V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (m : ℕ)
    {p : ℝ → V} {c cDeriv : ℕ → ℝ → V} {rhs G : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hBtilde_nonneg : ∀ k ∈ Finset.range m, ∀ x : V, 0 ≤ Btilde k x x)
    (hprimal : ∀ t ∈ Set.Icc 0 T,
      B₀ (p t) (p t) + ∑ k ∈ Finset.range m, B k (c k t) (p t) = rhs t)
    (haux : ∀ k ∈ Finset.range m, ∀ t ∈ Set.Icc 0 T, ∀ z : V,
      B k (c k t) z = Btilde k (p t - cDeriv k t) z)
    (hYoung : ∀ t ∈ Set.Icc 0 T, rhs t ≤ (1 / 2) * B₀ (p t) (p t) + (1 / 2) * G t)
    (hc0 : ∀ k ∈ Finset.range m, B k (c k 0) (c k 0) = 0)
    (hderiv : ∀ k ∈ Finset.range m, ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun s ↦ B k (c k s) (c k s)) (2 * B k (c k t) (cDeriv k t)) t)
    (hint_B₀ : IntervalIntegrable (fun t ↦ B₀ (p t) (p t)) volume 0 T)
    (hint_c : ∀ k ∈ Finset.range m,
      IntervalIntegrable (fun t ↦ B k (c k t) (cDeriv k t)) volume 0 T)
    (hint_G : IntervalIntegrable G volume 0 T) :
    (∫ t in (0 : ℝ)..T, B₀ (p t) (p t)) +
      ∑ k ∈ Finset.range m, B k (c k T) (c k T) ≤ ∫ t in (0 : ℝ)..T, G t := by
  have hint_2c : ∀ k ∈ Finset.range m,
      IntervalIntegrable (fun t ↦ 2 * B k (c k t) (cDeriv k t)) volume 0 T :=
    fun k hk ↦ (hint_c k hk).const_mul 2
  have hint_sum : IntervalIntegrable
      (fun t ↦ ∑ k ∈ Finset.range m, 2 * B k (c k t) (cDeriv k t)) volume 0 T := by
    convert IntervalIntegrable.sum (Finset.range m) hint_2c with t
    exact (Finset.sum_apply t (Finset.range m) (fun k s ↦ 2 * B k (c k s) (cDeriv k s))).symm
  have hmono : (∫ t in (0 : ℝ)..T,
      B₀ (p t) (p t) + ∑ k ∈ Finset.range m, 2 * B k (c k t) (cDeriv k t)) ≤
      ∫ t in (0 : ℝ)..T, G t := by
    refine intervalIntegral.integral_mono_on hT (hint_B₀.add hint_sum) hint_G fun t ht ↦ ?_
    rw [← Finset.mul_sum]
    exact memory_pointwise_young_le B₀ B Btilde m hBtilde_nonneg (hprimal t ht)
      (fun k hk z ↦ haux k hk t ht z) (hYoung t ht)
  rw [intervalIntegral.integral_add hint_B₀ hint_sum,
    intervalIntegral.integral_finsetSum hint_2c] at hmono
  have hftc : ∀ k ∈ Finset.range m,
      (∫ t in (0 : ℝ)..T, 2 * B k (c k t) (cDeriv k t)) = B k (c k T) (c k T) := by
    intro k hk
    have hd_uIcc : ∀ t ∈ Set.uIcc 0 T,
        HasDerivAt (fun s ↦ B k (c k s) (c k s)) (2 * B k (c k t) (cDeriv k t)) t := by
      rw [Set.uIcc_of_le hT]; exact hderiv k hk
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_uIcc (hint_2c k hk), hc0 k hk, sub_zero]
  rwa [Finset.sum_congr rfl hftc] at hmono

/-- Specialization of `intervalIntegral_memory_energy_le` directly taking scaled modes
`B k = lam k • Btilde k` and the weak auxiliary ODE
`Btilde k (cDeriv k t) z + lam k * Btilde k (c k t) z - Btilde k (p t) z = 0`. -/
theorem intervalIntegral_memory_energy_le_of_ode (B₀ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (B Btilde : ℕ → V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (lam : ℕ → ℝ) (m : ℕ)
    {p : ℝ → V} {c cDeriv : ℕ → ℝ → V} {rhs G : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hB_eq : ∀ k ∈ Finset.range m, B k = lam k • Btilde k)
    (hBtilde_nonneg : ∀ k ∈ Finset.range m, ∀ x : V, 0 ≤ Btilde k x x)
    (hprimal : ∀ t ∈ Set.Icc 0 T,
      B₀ (p t) (p t) + ∑ k ∈ Finset.range m, B k (c k t) (p t) = rhs t)
    (hode : ∀ k ∈ Finset.range m, ∀ t ∈ Set.Icc 0 T, ∀ z : V,
      Btilde k (cDeriv k t) z + lam k * Btilde k (c k t) z - Btilde k (p t) z = 0)
    (hYoung : ∀ t ∈ Set.Icc 0 T, rhs t ≤ (1 / 2) * B₀ (p t) (p t) + (1 / 2) * G t)
    (hc0 : ∀ k ∈ Finset.range m, B k (c k 0) (c k 0) = 0)
    (hderiv : ∀ k ∈ Finset.range m, ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun s ↦ B k (c k s) (c k s)) (2 * B k (c k t) (cDeriv k t)) t)
    (hint_B₀ : IntervalIntegrable (fun t ↦ B₀ (p t) (p t)) volume 0 T)
    (hint_c : ∀ k ∈ Finset.range m,
      IntervalIntegrable (fun t ↦ B k (c k t) (cDeriv k t)) volume 0 T)
    (hint_G : IntervalIntegrable G volume 0 T) :
    (∫ t in (0 : ℝ)..T, B₀ (p t) (p t)) +
      ∑ k ∈ Finset.range m, B k (c k T) (c k T) ≤ ∫ t in (0 : ℝ)..T, G t :=
  intervalIntegral_memory_energy_le B₀ B Btilde m hT hBtilde_nonneg hprimal
    (fun k hk t ht z ↦ bilinear_aux_eq_sub_of_ode (hB_eq k hk) (hode k hk t ht z))
    hYoung hc0 hderiv hint_B₀ hint_c hint_G

end ContinuousMemoryEnergy

section ContinuousBilinearChainRule
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Time-derivative chain rule `d/dt B(f(t), f(t)) = 2 * B(f(t), f'(t))` for any symmetric
continuous bilinear form `B : E →L[ℝ] E →L[ℝ] ℝ` along a differentiable curve `f : ℝ → E`. -/
theorem hasDerivAt_clm_bilinear_self (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB_symm : ∀ x y, B x y = B y x) {f : ℝ → E} {f' : E} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ B (f s) (f s)) (2 * B (f t) f') t := by
  convert B.hasDerivAt_of_bilinear (fun _ ↦ hf) (fun _ ↦ hf) using 1
  rw [hB_symm f' (f t)]; ring

end ContinuousBilinearChainRule

end NumericalAnalysis
