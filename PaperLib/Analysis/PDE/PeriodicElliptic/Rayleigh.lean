/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.PeriodicElliptic.Eigenvalue

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Rayleigh Variational Formula and Exponential Tilting for Periodic Elliptic Operators

Building on `PaperLib.Analysis.PDE.PeriodicElliptic.Eigenvalue`, this module develops the
variational theory of divergence-form $T$-periodic elliptic operators via Picone's identity and
the spectral properties of the exponentially tilted family $k(\lambda)$ associated with
$L^\lambda \psi(x) = e^{\lambda x} L_{a,b,c}(e^{-\lambda \cdot} \psi)(x)$:

1. **Picone identity and Rayleigh variational formula**: Picone identity for divergence-form
   periodic eigenpairs, division-free and quotient Rayleigh bounds, and attainment at the
   principal eigenfunction.
2. **Exponentially tilted principal eigenvalue**: definition, shift/normalization API, global
   convexity in $\lambda$, and in the self-adjoint case $b = a'$, evenness, strict minimum at
   $\lambda = 0$, quadratic lower bound with potential average, and uniform quadratic upper bound.
3. **Concrete examples**.

## Main declarations

* `PeriodicElliptic.picone_identity_periodic`,
  `PeriodicElliptic.integral_mul_sq_pos_of_isPeriodicEllipticEigenpair`,
  `PeriodicElliptic.neg_integral_add_integral_le_mul_periodicEigenvalue`,
  `PeriodicElliptic.rayleigh_le_of_isPeriodicEllipticEigenpair`,
  `PeriodicElliptic.rayleigh_le_periodicEigenvalue`,
  `PeriodicElliptic.rayleigh_eq_of_isPeriodicEllipticEigenpair`,
  `PeriodicElliptic.rayleigh_eq_periodicEigenvalue`.
* `PeriodicElliptic.tiltedEigenvalue`, `PeriodicElliptic.tiltedEigenvalue_def`,
  `PeriodicElliptic.tiltedEigenvalue_zero`, `PeriodicElliptic.tiltedEigenvalue_add_const`,
  `PeriodicElliptic.isPeriodicEllipticEigenpair_tiltedEigenvalue`,
  `PeriodicElliptic.convexOn_tiltedEigenvalue`.
* `PeriodicElliptic.tiltedEigenvalue_neg_eq`, `PeriodicElliptic.tiltedEigenvalue_zero_le`,
  `PeriodicElliptic.tiltedEigenvalue_zero_lt_of_ne_zero`,
  `PeriodicElliptic.le_tiltedEigenvalue_add_avg`,
  `PeriodicElliptic.exists_tiltedEigenvalue_le_add_mul_sq`.
-/

public section

noncomputable section

namespace PeriodicElliptic

open Filter MeasureTheory Set Topology
open scoped ContDiff

/-! ### Private Calculus and Periodicity Helpers -/

private lemma contDiff_one_deriv_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) :=
  (contDiff_succ_iff_deriv.mp (by exact_mod_cast hf : ContDiff ℝ ((1 : ℕ) + 1) f)).2.2

private lemma logDeriv_props {T : ℝ} {φ : ℝ → ℝ}
    (hφ_cd : ContDiff ℝ 2 φ) (hφ_per : Function.Periodic φ T) (hφ_pos : ∀ x, 0 < φ x) :
    let z : ℝ → ℝ := fun x ↦ deriv φ x / φ x
    ContDiff ℝ 1 z ∧ Function.Periodic z T ∧ ∫ x in (0 : ℝ)..T, z x = 0 := by
  intro z
  have hφ1 : Differentiable ℝ φ := hφ_cd.differentiable two_ne_zero
  have hφ'_cd : ContDiff ℝ 1 (deriv φ) := contDiff_one_deriv_of_contDiff_two hφ_cd
  have hz_cd : ContDiff ℝ 1 z :=
    hφ'_cd.div (hφ_cd.of_le one_le_two) fun x ↦ (hφ_pos x).ne'
  have hz_per : Function.Periodic z T := fun x ↦ by
    dsimp only [z]; rw [hφ_per.deriv x, hφ_per x]
  have hderiv : ∀ x, HasDerivAt (fun y ↦ Real.log (φ y)) (z x) x := fun x ↦ by
    have hlog := (Real.hasDerivAt_log (hφ_pos x).ne').comp x (hφ1 x).hasDerivAt
    simpa [z, Function.comp_def, div_eq_inv_mul] using hlog
  have hz_int : ∫ x in (0 : ℝ)..T, z x = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
      (hz_cd.continuous.intervalIntegrable 0 T)]
    have hT : φ T = φ 0 := by simpa using hφ_per 0
    rw [hT, sub_self]
  exact ⟨hz_cd, hz_per, hz_int⟩

private lemma periodic_primitive_contDiff_two {T : ℝ} {g : ℝ → ℝ}
    (hg_cd : ContDiff ℝ 1 g) (hg_per : Function.Periodic g T)
    (hg_int : ∫ x in (0 : ℝ)..T, g x = 0) :
    let η : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, g t
    ContDiff ℝ 2 η ∧ Function.Periodic η T ∧ ∀ x, HasDerivAt η (g x) x := by
  intro η
  have hg_cont : Continuous g := hg_cd.continuous
  have hη_deriv : ∀ x, HasDerivAt η (g x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 x)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hg_cont.continuousAt
  have hη_diff : Differentiable ℝ η := fun x ↦ (hη_deriv x).differentiableAt
  have hη_d : deriv η = g := funext fun x ↦ (hη_deriv x).deriv
  have hη_cd2 : ContDiff ℝ 2 η := by
    have hsucc : ContDiff ℝ ((1 : ℕ∞) + 1) η := by
      refine contDiff_succ_iff_deriv.2 ⟨hη_diff, by simp, ?_⟩
      rw [hη_d]
      exact_mod_cast hg_cd
    exact_mod_cast hsucc
  have hη_per : Function.Periodic η T := fun x ↦ by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) 0 x)
      (hg_cont.intervalIntegrable (μ := volume) x (x + T))
    have hper_int : ∫ t in x..x + T, g t = 0 := by
      rw [hg_per.intervalIntegral_add_eq x 0, zero_add, hg_int]
    change η (x + T) = η x
    dsimp only [η]
    linarith
  exact ⟨hη_cd2, hη_per, hη_deriv⟩

private lemma periodic_le_max_on_Icc {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f T) :
    ∃ xmax ∈ Icc 0 T, ∀ x : ℝ, f x ≤ f xmax := by
  obtain ⟨xmax, hxmax_mem, hxmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le) hf_cont.continuousOn
  refine ⟨xmax, hxmax_mem, fun x ↦ ?_⟩
  let m : ℤ := ⌊x / T⌋
  let z : ℝ := x - (m : ℝ) * T
  have hz_mem : z ∈ Icc 0 T := by
    have h1 : (m : ℝ) ≤ x / T := Int.floor_le (x / T)
    have h2 : x / T < (m : ℝ) + 1 := Int.lt_floor_add_one (x / T)
    exact ⟨by linarith [(le_div_iff₀ hT).mp h1], by linarith [(div_lt_iff₀ hT).mp h2]⟩
  have hx_eq : f x = f z := by
    have hs := hf_per.int_mul m z
    rwa [show z + (m : ℝ) * T = x by ring] at hs
  rw [hx_eq]
  exact hxmax hz_mem

private lemma div_coeffs_props {T : ℝ} {p w r : ℝ → ℝ}
    (hp_cd : ContDiff ℝ 1 p) (hw_cont : Continuous w) (hr_cont : Continuous r)
    (hp_per : Function.Periodic p T) (hw_per : Function.Periodic w T)
    (hr_per : Function.Periodic r T) (hp_pos : ∀ x, 0 < p x) (hw_pos : ∀ x, 0 < w x) :
    Continuous (fun x ↦ p x / w x) ∧ Continuous (fun x ↦ deriv p x / w x) ∧
      Continuous (fun x ↦ r x / w x) ∧
      Function.Periodic (fun x ↦ p x / w x) T ∧
      Function.Periodic (fun x ↦ deriv p x / w x) T ∧
      Function.Periodic (fun x ↦ r x / w x) T ∧
      ∀ x, 0 < p x / w x := by
  have hp'_cont : Continuous (deriv p) := (contDiff_one_iff_deriv.mp hp_cd).2
  refine ⟨hp_cd.continuous.div hw_cont fun x ↦ (hw_pos x).ne',
    hp'_cont.div hw_cont fun x ↦ (hw_pos x).ne',
    hr_cont.div hw_cont fun x ↦ (hw_pos x).ne',
    fun x ↦ by dsimp only; rw [hp_per x, hw_per x],
    fun x ↦ by dsimp only; rw [hp_per.deriv x, hw_per x],
    fun x ↦ by dsimp only; rw [hr_per x, hw_per x],
    fun x ↦ div_pos (hp_pos x) (hw_pos x)⟩

private lemma tilted_coeffs_props {T : ℝ} {a b c : ℝ → ℝ}
    (ha_cont : Continuous a) (hb_cont : Continuous b) (hc_cont : Continuous c)
    (ha_per : Function.Periodic a T) (hb_per : Function.Periodic b T)
    (hc_per : Function.Periodic c T) (lam : ℝ) :
    Continuous (fun x ↦ b x - 2 * lam * a x) ∧
      Continuous (fun x ↦ lam ^ 2 * a x - lam * b x + c x) ∧
      Function.Periodic (fun x ↦ b x - 2 * lam * a x) T ∧
      Function.Periodic (fun x ↦ lam ^ 2 * a x - lam * b x + c x) T :=
  ⟨hb_cont.sub (continuous_const.mul ha_cont),
    ((continuous_const.mul ha_cont).sub (continuous_const.mul hb_cont)).add hc_cont,
    fun x ↦ by dsimp only; rw [hb_per x, ha_per x],
    fun x ↦ by dsimp only; rw [ha_per x, hb_per x, hc_per x]⟩

private lemma tilted_riccati_eq {T : ℝ} {a b c : ℝ → ℝ} {lam k : ℝ} {φ : ℝ → ℝ}
    (hφ : IsPeriodicEllipticEigenpair T a (fun x ↦ b x - 2 * lam * a x)
      (fun x ↦ lam ^ 2 * a x - lam * b x + c x) k φ) :
    let w : ℝ → ℝ := fun x ↦ deriv φ x / φ x - lam
    ContDiff ℝ 1 w ∧ Function.Periodic w T ∧
      ∀ x, a x * (deriv w x + (w x) ^ 2) + b x * w x + c x = k := by
  intro w
  have hφ'_cd : ContDiff ℝ 1 (deriv φ) := contDiff_one_deriv_of_contDiff_two hφ.contDiff
  have hφ1 : Differentiable ℝ φ := hφ.contDiff.differentiable two_ne_zero
  have hφ2 : Differentiable ℝ (deriv φ) := hφ'_cd.differentiable one_ne_zero
  have hw_cd : ContDiff ℝ 1 w :=
    (hφ'_cd.div (hφ.contDiff.of_le one_le_two) fun x ↦ (hφ.pos x).ne').sub contDiff_const
  have hw_per : Function.Periodic w T := fun x ↦ by
    dsimp only [w]
    rw [hφ.periodic.deriv x, hφ.periodic x]
  refine ⟨hw_cd, hw_per, fun x ↦ ?_⟩
  have hdw : HasDerivAt w
      ((deriv (deriv φ) x * φ x - deriv φ x * deriv φ x) / (φ x) ^ 2) x :=
    ((hφ2 x).hasDerivAt.div (hφ1 x).hasDerivAt (hφ.pos x).ne').sub_const lam
  have hdw_eq : deriv w x = (deriv (deriv φ) x * φ x - (deriv φ x) ^ 2) / (φ x) ^ 2 := by
    rw [hdw.deriv]; ring
  have heig := hφ.eigen_eq x
  rw [periodicEllipticOp_apply] at heig
  have hφ_ne : φ x ≠ 0 := (hφ.pos x).ne'
  rw [hdw_eq]
  dsimp only [w]
  calc a x * ((deriv (deriv φ) x * φ x - (deriv φ x) ^ 2) / (φ x) ^ 2 +
          (deriv φ x / φ x - lam) ^ 2) +
        b x * (deriv φ x / φ x - lam) + c x
      = (a x * deriv (deriv φ) x + (b x - 2 * lam * a x) * deriv φ x +
          (lam ^ 2 * a x - lam * b x + c x) * φ x) / φ x := by
        field_simp [hφ_ne]; ring
    _ = (k * φ x) / φ x := by rw [heig]
    _ = k := mul_div_cancel_right₀ k hφ_ne

/-! ### 1. Picone Identity and Rayleigh Variational Formula -/

section Rayleigh

/-- **Periodic Picone identity**: for `p ∈ C¹(ℝ)`, `w, r ∈ C⁰(ℝ)` with `p` `T`-periodic and
`w > 0`, a `T`-periodic principal eigenpair `(k, v)` of `(p v')' + r v = k w v`, and any
`T`-periodic `φ ∈ C¹(ℝ)`,
`∫ p (φ')² - ∫ r φ² + k ∫ w φ² = ∫ p (φ' - φ v' / v)²` over `[0, T]`. -/
theorem picone_identity_periodic {T : ℝ} {p w r v φ : ℝ → ℝ} {k : ℝ}
    (hp_cd : ContDiff ℝ 1 p) (hw_cont : Continuous w) (hr_cont : Continuous r)
    (hp_per : Function.Periodic p T) (hw_pos : ∀ x, 0 < w x)
    (hv : IsPeriodicEllipticEigenpair T (fun x ↦ p x / w x) (fun x ↦ deriv p x / w x)
      (fun x ↦ r x / w x) k v)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_per : Function.Periodic φ T) :
    (∫ x in (0 : ℝ)..T, p x * (deriv φ x) ^ 2) -
        (∫ x in (0 : ℝ)..T, r x * (φ x) ^ 2) +
        k * (∫ x in (0 : ℝ)..T, w x * (φ x) ^ 2) =
      ∫ x in (0 : ℝ)..T, p x * (deriv φ x - φ x * deriv v x / v x) ^ 2 := by
  have hp1 : Differentiable ℝ p := hp_cd.differentiable one_ne_zero
  have hφ1 : Differentiable ℝ φ := hφ_cd.differentiable one_ne_zero
  have hφ'_cont : Continuous (deriv φ) := (contDiff_one_iff_deriv.mp hφ_cd).2
  have hv'_cd : ContDiff ℝ 1 (deriv v) := contDiff_one_deriv_of_contDiff_two hv.contDiff
  have hv1 : Differentiable ℝ v := hv.contDiff.differentiable two_ne_zero
  have hv2 : Differentiable ℝ (deriv v) := hv'_cd.differentiable one_ne_zero
  let F : ℝ → ℝ := fun x ↦ (p x * deriv v x) * ((φ x) ^ 2 / v x)
  have hF_deriv : ∀ x, HasDerivAt F
      (p x * (deriv φ x) ^ 2 - r x * (φ x) ^ 2 + k * (w x * (φ x) ^ 2) -
        p x * (deriv φ x - φ x * deriv v x / v x) ^ 2) x := fun x ↦ by
    have hv_ne : v x ≠ 0 := (hv.pos x).ne'
    have hw_ne : w x ≠ 0 := (hw_pos x).ne'
    have heig := hv.eigen_eq x
    rw [periodicEllipticOp_apply] at heig
    have hpv' : deriv p x * deriv v x + p x * deriv (deriv v) x =
        k * w x * v x - r x * v x := by
      have heig_mul := congr_arg (· * w x) heig
      have hdiv : (p x / w x * deriv (deriv v) x + deriv p x / w x * deriv v x +
          r x / w x * v x) * w x =
          p x * deriv (deriv v) x + deriv p x * deriv v x + r x * v x := by
        field_simp [hw_ne]
      rw [hdiv] at heig_mul
      linarith
    have hD1 : HasDerivAt (fun y ↦ p y * deriv v y) (k * w x * v x - r x * v x) x :=
      ((hp1 x).hasDerivAt.mul (hv2 x).hasDerivAt).congr_deriv hpv'
    have hD2 : HasDerivAt (fun y ↦ (φ y) ^ 2 / v y)
        ((2 * φ x ^ 1 * deriv φ x * v x - (φ x) ^ 2 * deriv v x) / (v x) ^ 2) x :=
      ((hφ1 x).hasDerivAt.pow 2).div (hv1 x).hasDerivAt hv_ne
    refine (hD1.mul hD2).congr_deriv ?_
    field_simp [hv_ne]
    ring
  have hF_per : Function.Periodic F T := fun x ↦ by
    dsimp only [F]
    rw [hp_per x, hv.periodic.deriv x, hφ_per x, hv.periodic x]
  have hcont1 : Continuous (fun x ↦ p x * (deriv φ x) ^ 2) :=
    hp_cd.continuous.mul (hφ'_cont.pow 2)
  have hcont2 : Continuous (fun x ↦ r x * (φ x) ^ 2) := hr_cont.mul (hφ_cd.continuous.pow 2)
  have hcont3 : Continuous (fun x ↦ w x * (φ x) ^ 2) := hw_cont.mul (hφ_cd.continuous.pow 2)
  have hcont4 : Continuous (fun x ↦ p x * (deriv φ x - φ x * deriv v x / v x) ^ 2) :=
    hp_cd.continuous.mul ((hφ'_cont.sub ((hφ_cd.continuous.mul hv'_cd.continuous).div hv.continuous
      fun x ↦ (hv.pos x).ne')).pow 2)
  have hcont_diff : Continuous (fun x ↦ p x * (deriv φ x) ^ 2 - r x * (φ x) ^ 2 +
      k * (w x * (φ x) ^ 2) - p x * (deriv φ x - φ x * deriv v x / v x) ^ 2) :=
    ((hcont1.sub hcont2).add (continuous_const.mul hcont3)).sub hcont4
  have hint_zero : ∫ x in (0 : ℝ)..T, (p x * (deriv φ x) ^ 2 - r x * (φ x) ^ 2 +
      k * (w x * (φ x) ^ 2) - p x * (deriv φ x - φ x * deriv v x / v x) ^ 2) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF_deriv x)
      (hcont_diff.intervalIntegrable 0 T)]
    have hFT : F T = F 0 := by simpa using hF_per 0
    linarith
  have hi1 : IntervalIntegrable (fun x ↦ p x * (deriv φ x) ^ 2) volume 0 T :=
    hcont1.intervalIntegrable 0 T
  have hi2 : IntervalIntegrable (fun x ↦ r x * (φ x) ^ 2) volume 0 T :=
    hcont2.intervalIntegrable 0 T
  have hi3 : IntervalIntegrable (fun x ↦ k * (w x * (φ x) ^ 2)) volume 0 T :=
    (continuous_const.mul hcont3).intervalIntegrable 0 T
  have hi4 : IntervalIntegrable (fun x ↦ p x * (deriv φ x - φ x * deriv v x / v x) ^ 2)
      volume 0 T := hcont4.intervalIntegrable 0 T
  rw [intervalIntegral.integral_sub ((hi1.sub hi2).add hi3) hi4,
    intervalIntegral.integral_add (hi1.sub hi2) hi3,
    intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul] at hint_zero
  linarith

/-- Positivity of the weighted `L²` norm `∫ w v²` over `[0, T]` for any `T`-periodic positive
eigenfunction `v` when `w` is continuous and strictly positive. -/
theorem integral_mul_sq_pos_of_isPeriodicEllipticEigenpair {T k : ℝ}
    {a b c w v : ℝ → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x)
    (hv : IsPeriodicEllipticEigenpair T a b c k v) :
    0 < ∫ x in (0 : ℝ)..T, w x * (v x) ^ 2 :=
  intervalIntegral.intervalIntegral_pos_of_pos
    ((hw_cont.mul (hv.continuous.pow 2)).intervalIntegrable 0 T)
    (fun x ↦ mul_pos (hw_pos x) (sq_pos_of_pos (hv.pos x))) hv.period_pos

private lemma neg_integral_add_integral_le_mul_of_isPeriodicEllipticEigenpair
    {T : ℝ} {p w r v φ : ℝ → ℝ} {k : ℝ}
    (hp_cd : ContDiff ℝ 1 p) (hw_cont : Continuous w) (hr_cont : Continuous r)
    (hp_per : Function.Periodic p T) (hp_pos : ∀ x, 0 < p x) (hw_pos : ∀ x, 0 < w x)
    (hv : IsPeriodicEllipticEigenpair T (fun x ↦ p x / w x) (fun x ↦ deriv p x / w x)
      (fun x ↦ r x / w x) k v)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_per : Function.Periodic φ T) :
    -(∫ x in (0 : ℝ)..T, p x * (deriv φ x) ^ 2) + ∫ x in (0 : ℝ)..T, r x * (φ x) ^ 2 ≤
      k * ∫ x in (0 : ℝ)..T, w x * (φ x) ^ 2 := by
  have hpic := picone_identity_periodic hp_cd hw_cont hr_cont hp_per hw_pos hv hφ_cd hφ_per
  have hrhs : 0 ≤ ∫ x in (0 : ℝ)..T, p x * (deriv φ x - φ x * deriv v x / v x) ^ 2 :=
    intervalIntegral.integral_nonneg hv.period_pos.le
      fun x _ ↦ mul_nonneg (hp_pos x).le (sq_nonneg _)
  linarith

/-- **Division-free Rayleigh variational bound**: for `T > 0`, `p ∈ C¹(ℝ)`, `w, r ∈ C⁰(ℝ)`
`T`-periodic with `p > 0` and `w > 0`, and any `T`-periodic `φ ∈ C¹(ℝ)`,
`-∫ p (φ')² + ∫ r φ² ≤ k * ∫ w φ²` where `k` is the `T`-periodic principal eigenvalue of
`L_{p/w, p'/w, r/w}`. -/
theorem neg_integral_add_integral_le_mul_periodicEigenvalue {T : ℝ} (hT : 0 < T)
    {p w r φ : ℝ → ℝ}
    (hp_cd : ContDiff ℝ 1 p) (hw_cont : Continuous w) (hr_cont : Continuous r)
    (hp_per : Function.Periodic p T) (hw_per : Function.Periodic w T)
    (hr_per : Function.Periodic r T) (hp_pos : ∀ x, 0 < p x) (hw_pos : ∀ x, 0 < w x)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_per : Function.Periodic φ T) :
    -(∫ x in (0 : ℝ)..T, p x * (deriv φ x) ^ 2) + ∫ x in (0 : ℝ)..T, r x * (φ x) ^ 2 ≤
      periodicEigenvalue T (fun x ↦ p x / w x) (fun x ↦ deriv p x / w x)
          (fun x ↦ r x / w x) *
        ∫ x in (0 : ℝ)..T, w x * (φ x) ^ 2 := by
  obtain ⟨hc1, hc2, hc3, hp1, hp2, hp3, ha_pos⟩ :=
    div_coeffs_props hp_cd hw_cont hr_cont hp_per hw_per hr_per hp_pos hw_pos
  exact neg_integral_add_integral_le_mul_of_isPeriodicEllipticEigenpair hp_cd hw_cont hr_cont
    hp_per hp_pos hw_pos
    (isPeriodicEllipticEigenpair_periodicEigenvalue hT hc1 hc2 hc3 hp1 hp2 hp3 ha_pos)
    hφ_cd hφ_per

/-- **Rayleigh quotient upper bound** for a given divergence-form principal eigenpair `(k, v)`:
for every `T`-periodic `φ ∈ C¹(ℝ)` with `0 < ∫ w φ²`,
`(-∫ p (φ')² + ∫ r φ²) / ∫ w φ² ≤ k`. -/
theorem rayleigh_le_of_isPeriodicEllipticEigenpair {T : ℝ} {p w r v φ : ℝ → ℝ} {k : ℝ}
    (hp_cd : ContDiff ℝ 1 p) (hw_cont : Continuous w) (hr_cont : Continuous r)
    (hp_per : Function.Periodic p T) (hp_pos : ∀ x, 0 < p x) (hw_pos : ∀ x, 0 < w x)
    (hv : IsPeriodicEllipticEigenpair T (fun x ↦ p x / w x) (fun x ↦ deriv p x / w x)
      (fun x ↦ r x / w x) k v)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_per : Function.Periodic φ T)
    (hφ_int : 0 < ∫ x in (0 : ℝ)..T, w x * (φ x) ^ 2) :
    (-(∫ x in (0 : ℝ)..T, p x * (deriv φ x) ^ 2) + ∫ x in (0 : ℝ)..T, r x * (φ x) ^ 2) /
        (∫ x in (0 : ℝ)..T, w x * (φ x) ^ 2) ≤
      k :=
  (div_le_iff₀ hφ_int).mpr
    (neg_integral_add_integral_le_mul_of_isPeriodicEllipticEigenpair hp_cd hw_cont hr_cont hp_per
      hp_pos hw_pos hv hφ_cd hφ_per)

/-- **Rayleigh quotient upper bound** for `periodicEigenvalue`: for `T > 0`, `p ∈ C¹(ℝ)`,
`w, r ∈ C⁰(ℝ)` `T`-periodic with `p > 0` and `w > 0`, and any `T`-periodic `φ ∈ C¹(ℝ)` with
`0 < ∫ w φ²`, `(-∫ p (φ')² + ∫ r φ²) / ∫ w φ² ≤ periodicEigenvalue T (p/w) (p'/w) (r/w)`. -/
theorem rayleigh_le_periodicEigenvalue {T : ℝ} (hT : 0 < T) {p w r φ : ℝ → ℝ}
    (hp_cd : ContDiff ℝ 1 p) (hw_cont : Continuous w) (hr_cont : Continuous r)
    (hp_per : Function.Periodic p T) (hw_per : Function.Periodic w T)
    (hr_per : Function.Periodic r T) (hp_pos : ∀ x, 0 < p x) (hw_pos : ∀ x, 0 < w x)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_per : Function.Periodic φ T)
    (hφ_int : 0 < ∫ x in (0 : ℝ)..T, w x * (φ x) ^ 2) :
    (-(∫ x in (0 : ℝ)..T, p x * (deriv φ x) ^ 2) + ∫ x in (0 : ℝ)..T, r x * (φ x) ^ 2) /
        (∫ x in (0 : ℝ)..T, w x * (φ x) ^ 2) ≤
      periodicEigenvalue T (fun x ↦ p x / w x) (fun x ↦ deriv p x / w x)
        (fun x ↦ r x / w x) :=
  (div_le_iff₀ hφ_int).mpr
    (neg_integral_add_integral_le_mul_periodicEigenvalue hT hp_cd hw_cont hr_cont hp_per hw_per
      hr_per hp_pos hw_pos hφ_cd hφ_per)

/-- **Rayleigh quotient equality at a principal eigenfunction**: if `(k, v)` is a `T`-periodic
principal eigenpair of `L_{p/w, p'/w, r/w}`, then the Rayleigh quotient at `v` equals `k`. -/
theorem rayleigh_eq_of_isPeriodicEllipticEigenpair {T : ℝ} {p w r v : ℝ → ℝ} {k : ℝ}
    (hp_cd : ContDiff ℝ 1 p) (hw_cont : Continuous w) (hr_cont : Continuous r)
    (hp_per : Function.Periodic p T) (hw_pos : ∀ x, 0 < w x)
    (hv : IsPeriodicEllipticEigenpair T (fun x ↦ p x / w x) (fun x ↦ deriv p x / w x)
      (fun x ↦ r x / w x) k v) :
    (-(∫ x in (0 : ℝ)..T, p x * (deriv v x) ^ 2) + ∫ x in (0 : ℝ)..T, r x * (v x) ^ 2) /
        (∫ x in (0 : ℝ)..T, w x * (v x) ^ 2) =
      k := by
  have hpic := picone_identity_periodic hp_cd hw_cont hr_cont hp_per hw_pos hv
    (hv.contDiff.of_le one_le_two) hv.periodic
  have hvan : (fun x ↦ p x * (deriv v x - v x * deriv v x / v x) ^ 2) = fun _ ↦ 0 := by
    ext x
    have hv_ne : v x ≠ 0 := (hv.pos x).ne'
    have hzero : deriv v x - v x * deriv v x / v x = 0 := by field_simp [hv_ne]; ring
    simp [hzero]
  rw [hvan, intervalIntegral.integral_zero] at hpic
  have hden_pos := integral_mul_sq_pos_of_isPeriodicEllipticEigenpair hw_cont hw_pos hv
  exact (div_eq_iff hden_pos.ne').mpr (by linarith)

/-- **Rayleigh quotient equality at `periodicEigenfunction`**: for `T > 0`, `p ∈ C¹(ℝ)`,
`w, r ∈ C⁰(ℝ)` `T`-periodic with `p > 0` and `w > 0`, the canonical principal eigenfunction of
`L_{p/w, p'/w, r/w}` achieves equality in the Rayleigh variational formula. -/
theorem rayleigh_eq_periodicEigenvalue {T : ℝ} (hT : 0 < T) {p w r : ℝ → ℝ}
    (hp_cd : ContDiff ℝ 1 p) (hw_cont : Continuous w) (hr_cont : Continuous r)
    (hp_per : Function.Periodic p T) (hw_per : Function.Periodic w T)
    (hr_per : Function.Periodic r T) (hp_pos : ∀ x, 0 < p x) (hw_pos : ∀ x, 0 < w x) :
    (-(∫ x in (0 : ℝ)..T, p x * (deriv (periodicEigenfunction T (fun x ↦ p x / w x)
        (fun x ↦ deriv p x / w x) (fun x ↦ r x / w x)) x) ^ 2) +
      ∫ x in (0 : ℝ)..T, r x * (periodicEigenfunction T (fun x ↦ p x / w x)
        (fun x ↦ deriv p x / w x) (fun x ↦ r x / w x) x) ^ 2) /
      (∫ x in (0 : ℝ)..T, w x * (periodicEigenfunction T (fun x ↦ p x / w x)
        (fun x ↦ deriv p x / w x) (fun x ↦ r x / w x) x) ^ 2) =
      periodicEigenvalue T (fun x ↦ p x / w x) (fun x ↦ deriv p x / w x)
        (fun x ↦ r x / w x) := by
  obtain ⟨hc1, hc2, hc3, hp1, hp2, hp3, ha_pos⟩ :=
    div_coeffs_props hp_cd hw_cont hr_cont hp_per hw_per hr_per hp_pos hw_pos
  exact rayleigh_eq_of_isPeriodicEllipticEigenpair hp_cd hw_cont hr_cont hp_per hw_pos
    (isPeriodicEllipticEigenpair_periodicEigenvalue hT hc1 hc2 hc3 hp1 hp2 hp3 ha_pos)

end Rayleigh

/-! ### 2. Exponentially Tilted Principal Eigenvalue -/

section TiltedEigenvalue

/-- Exponentially tilted `T`-periodic principal eigenvalue `k(λ)` of the conjugated operator
`L^λ ψ(x) = e^{λ x} L_{a,b,c}(y ↦ e^{-λ y} ψ y)(x) = L_{a, b - 2 λ a, λ² a - λ b + c} ψ(x)`. -/
def tiltedEigenvalue (T : ℝ) (a b c : ℝ → ℝ) (lam : ℝ) : ℝ :=
  periodicEigenvalue T a (fun x ↦ b x - 2 * lam * a x)
    (fun x ↦ lam ^ 2 * a x - lam * b x + c x)

/-- Definitional unfolding of `PeriodicElliptic.tiltedEigenvalue`. -/
lemma tiltedEigenvalue_def (T : ℝ) (a b c : ℝ → ℝ) (lam : ℝ) :
    tiltedEigenvalue T a b c lam =
      periodicEigenvalue T a (fun x ↦ b x - 2 * lam * a x)
        (fun x ↦ lam ^ 2 * a x - lam * b x + c x) := by
  rw [tiltedEigenvalue]

/-- At tilt parameter `λ = 0`, `tiltedEigenvalue` coincides with `periodicEigenvalue`. -/
@[simp, grind =]
theorem tiltedEigenvalue_zero (T : ℝ) (a b c : ℝ → ℝ) :
    tiltedEigenvalue T a b c 0 = periodicEigenvalue T a b c := by
  rw [tiltedEigenvalue_def]
  have hb : (fun x ↦ b x - 2 * (0 : ℝ) * a x) = b := by ext x; ring
  have hc : (fun x ↦ (0 : ℝ) ^ 2 * a x - (0 : ℝ) * b x + c x) = c := by ext x; ring
  rw [hb, hc]

/-- Shifting the zeroth-order coefficient `c` by a constant `κ` shifts `tiltedEigenvalue` by `κ`. -/
theorem tiltedEigenvalue_add_const {T : ℝ} (hT : 0 < T) {a b c : ℝ → ℝ}
    (ha_cont : Continuous a) (hb_cont : Continuous b) (hc_cont : Continuous c)
    (ha_per : Function.Periodic a T) (hb_per : Function.Periodic b T)
    (hc_per : Function.Periodic c T) (ha : ∀ x, 0 < a x) (lam κ : ℝ) :
    tiltedEigenvalue T a b (fun x ↦ c x + κ) lam = tiltedEigenvalue T a b c lam + κ := by
  rw [tiltedEigenvalue_def, tiltedEigenvalue_def]
  obtain ⟨hb_t_cont, hc_t_cont, hb_t_per, hc_t_per⟩ :=
    tilted_coeffs_props ha_cont hb_cont hc_cont ha_per hb_per hc_per lam
  have heq : (fun x ↦ lam ^ 2 * a x - lam * b x + (c x + κ)) =
      fun x ↦ (lam ^ 2 * a x - lam * b x + c x) + κ := by
    ext x; ring
  rw [heq]
  exact periodicEigenvalue_add_const hT ha_cont hb_t_cont hc_t_cont ha_per hb_t_per hc_t_per ha κ

/-- Under standard regularity, periodicity, and uniform ellipticity (`T > 0`, `a > 0`),
`tiltedEigenvalue T a b c lam` is realized by the canonical tilted eigenpair. -/
theorem isPeriodicEllipticEigenpair_tiltedEigenvalue {T : ℝ} (hT : 0 < T) {a b c : ℝ → ℝ}
    (ha_cont : Continuous a) (hb_cont : Continuous b) (hc_cont : Continuous c)
    (ha_per : Function.Periodic a T) (hb_per : Function.Periodic b T)
    (hc_per : Function.Periodic c T) (ha : ∀ x, 0 < a x) (lam : ℝ) :
    IsPeriodicEllipticEigenpair T a (fun x ↦ b x - 2 * lam * a x)
      (fun x ↦ lam ^ 2 * a x - lam * b x + c x) (tiltedEigenvalue T a b c lam)
      (periodicEigenfunction T a (fun x ↦ b x - 2 * lam * a x)
        (fun x ↦ lam ^ 2 * a x - lam * b x + c x)) := by
  rw [tiltedEigenvalue_def]
  obtain ⟨hb_t_cont, hc_t_cont, hb_t_per, hc_t_per⟩ :=
    tilted_coeffs_props ha_cont hb_cont hc_cont ha_per hb_per hc_per lam
  exact isPeriodicEllipticEigenpair_periodicEigenvalue hT ha_cont hb_t_cont hc_t_cont
    ha_per hb_t_per hc_t_per ha

private lemma tilted_convex_of_eigenpairs {T : ℝ} {a b c : ℝ → ℝ} (ha : ∀ x, 0 < a x)
    {lam₁ lam₂ θ₁ θ₂ k₁ k₂ k : ℝ} {φ₁ φ₂ φ : ℝ → ℝ}
    (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) (hθsum : θ₁ + θ₂ = 1)
    (hφ₁ : IsPeriodicEllipticEigenpair T a (fun x ↦ b x - 2 * lam₁ * a x)
      (fun x ↦ lam₁ ^ 2 * a x - lam₁ * b x + c x) k₁ φ₁)
    (hφ₂ : IsPeriodicEllipticEigenpair T a (fun x ↦ b x - 2 * lam₂ * a x)
      (fun x ↦ lam₂ ^ 2 * a x - lam₂ * b x + c x) k₂ φ₂)
    (hφ : IsPeriodicEllipticEigenpair T a
      (fun x ↦ b x - 2 * (θ₁ * lam₁ + θ₂ * lam₂) * a x)
      (fun x ↦ (θ₁ * lam₁ + θ₂ * lam₂) ^ 2 * a x - (θ₁ * lam₁ + θ₂ * lam₂) * b x + c x) k φ) :
    k ≤ θ₁ * k₁ + θ₂ * k₂ := by
  let lam : ℝ := θ₁ * lam₁ + θ₂ * lam₂
  let w₁ : ℝ → ℝ := fun x ↦ deriv φ₁ x / φ₁ x - lam₁
  let w₂ : ℝ → ℝ := fun x ↦ deriv φ₂ x / φ₂ x - lam₂
  obtain ⟨hw₁_cd, _, hric₁⟩ := tilted_riccati_eq hφ₁
  obtain ⟨hw₂_cd, _, hric₂⟩ := tilted_riccati_eq hφ₂
  let z₁ : ℝ → ℝ := fun x ↦ deriv φ₁ x / φ₁ x
  let z₂ : ℝ → ℝ := fun x ↦ deriv φ₂ x / φ₂ x
  obtain ⟨hz₁_cd, hz₁_per, hz₁_int⟩ := logDeriv_props hφ₁.contDiff hφ₁.periodic hφ₁.pos
  obtain ⟨hz₂_cd, hz₂_per, hz₂_int⟩ := logDeriv_props hφ₂.contDiff hφ₂.periodic hφ₂.pos
  let z : ℝ → ℝ := fun x ↦ θ₁ * z₁ x + θ₂ * z₂ x
  have hz_cd : ContDiff ℝ 1 z := (contDiff_const.mul hz₁_cd).add (contDiff_const.mul hz₂_cd)
  have hz_per : Function.Periodic z T := fun x ↦ by
    have hz₁x : z₁ (x + T) = z₁ x := hz₁_per x
    have hz₂x : z₂ (x + T) = z₂ x := hz₂_per x
    dsimp only [z]; rw [hz₁x, hz₂x]
  have hz_int : ∫ x in (0 : ℝ)..T, z x = 0 := by
    have hi1 : IntervalIntegrable (fun x ↦ θ₁ * z₁ x) volume 0 T :=
      (continuous_const.mul hz₁_cd.continuous).intervalIntegrable 0 T
    have hi2 : IntervalIntegrable (fun x ↦ θ₂ * z₂ x) volume 0 T :=
      (continuous_const.mul hz₂_cd.continuous).intervalIntegrable 0 T
    change ∫ x in (0 : ℝ)..T, (θ₁ * z₁ x + θ₂ * z₂ x) = 0
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hz₁_int, hz₂_int, mul_zero, mul_zero, add_zero]
  let η : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, z t
  obtain ⟨hη_cd2, hη_per, hη_deriv⟩ := periodic_primitive_contDiff_two hz_cd hz_per hz_int
  let ψ : ℝ → ℝ := fun x ↦ Real.exp (η x)
  have hψ_cd2 : ContDiff ℝ 2 ψ := hη_cd2.exp
  have hψ_per : Function.Periodic ψ T := fun x ↦ by
    have hη_x : η (x + T) = η x := hη_per x
    dsimp only [ψ]; rw [hη_x]
  have hψ_pos : ∀ x, 0 < ψ x := fun x ↦ Real.exp_pos (η x)
  have hz_diff : Differentiable ℝ z := hz_cd.differentiable one_ne_zero
  have hψ_d1 : ∀ x, deriv ψ x = z x * ψ x := fun x ↦ by
    simpa [ψ, mul_comm] using (hη_deriv x).exp.deriv
  have hψ_d2 : ∀ x, deriv (deriv ψ) x = (deriv z x + (z x) ^ 2) * ψ x := fun x ↦ by
    have hψ1 : HasDerivAt ψ (z x * ψ x) x := by
      simpa [ψ, mul_comm] using (hη_deriv x).exp
    have hs : HasDerivAt (fun y ↦ z y * ψ y) (deriv z x * ψ x + z x * (z x * ψ x)) x :=
      (hz_diff x).hasDerivAt.mul hψ1
    rw [show deriv ψ = fun y ↦ z y * ψ y from funext hψ_d1, hs.deriv]
    ring
  let w : ℝ → ℝ := fun x ↦ θ₁ * w₁ x + θ₂ * w₂ x
  have hw₁_diff : Differentiable ℝ w₁ := hw₁_cd.differentiable one_ne_zero
  have hw₂_diff : Differentiable ℝ w₂ := hw₂_cd.differentiable one_ne_zero
  have hz_eq_w : z = fun x ↦ w x + lam := by
    ext x; dsimp only [z, w, w₁, w₂, z₁, z₂, lam]; ring
  have hdz_eq_dw : ∀ x, deriv z x = θ₁ * deriv w₁ x + θ₂ * deriv w₂ x := fun x ↦ by
    rw [hz_eq_w]
    exact ((((hw₁_diff x).hasDerivAt.const_mul θ₁).add
      ((hw₂_diff x).hasDerivAt.const_mul θ₂)).add_const lam).deriv
  refine le_of_subsol_periodicElliptic ha hφ hψ_cd2 hψ_per hψ_pos fun x ↦ ?_
  rw [periodicEllipticOp_apply, hψ_d1 x, hψ_d2 x]
  have hzx : z x = w x + lam := congrFun hz_eq_w x
  have hconv_sq : (w x) ^ 2 ≤ θ₁ * (w₁ x) ^ 2 + θ₂ * (w₂ x) ^ 2 := by
    have h1m : 1 - θ₁ = θ₂ := by linarith
    have h2m : 1 - θ₂ = θ₁ := by linarith
    have hdiff : θ₁ * (w₁ x) ^ 2 + θ₂ * (w₂ x) ^ 2 - (w x) ^ 2 =
        θ₁ * θ₂ * (w₁ x - w₂ x) ^ 2 := by
      dsimp only [w]
      calc θ₁ * (w₁ x) ^ 2 + θ₂ * (w₂ x) ^ 2 - (θ₁ * w₁ x + θ₂ * w₂ x) ^ 2
          = θ₁ * (1 - θ₁) * (w₁ x) ^ 2 + θ₂ * (1 - θ₂) * (w₂ x) ^ 2 -
              2 * θ₁ * θ₂ * w₁ x * w₂ x := by ring
        _ = θ₁ * θ₂ * (w₁ x - w₂ x) ^ 2 := by rw [h1m, h2m]; ring
    nlinarith [mul_nonneg (mul_nonneg hθ₁ hθ₂) (sq_nonneg (w₁ x - w₂ x))]
  have hric_le : a x * (deriv z x + (w x) ^ 2) + b x * w x + c x ≤ θ₁ * k₁ + θ₂ * k₂ := by
    have he₁ := hric₁ x
    have he₂ := hric₂ x
    have hlin : a x * deriv z x + b x * w x + c x =
        θ₁ * (a x * deriv w₁ x + b x * w₁ x + c x) +
          θ₂ * (a x * deriv w₂ x + b x * w₂ x + c x) := by
      rw [hdz_eq_dw x]; dsimp only [w]
      have hc_split : c x = θ₁ * c x + θ₂ * c x := by rw [← add_mul, hθsum, one_mul]
      linarith
    have ha_sq : a x * (w x) ^ 2 ≤ θ₁ * (a x * (w₁ x) ^ 2) + θ₂ * (a x * (w₂ x) ^ 2) := by
      nlinarith [(ha x).le]
    nlinarith
  have hid : a x * ((deriv z x + (z x) ^ 2) * ψ x) + (b x - 2 * lam * a x) * (z x * ψ x) +
      (lam ^ 2 * a x - lam * b x + c x) * ψ x =
      (a x * (deriv z x + (w x) ^ 2) + b x * w x + c x) * ψ x := by rw [hzx]; ring
  change a x * ((deriv z x + z x ^ 2) * ψ x) + (b x - 2 * lam * a x) * (z x * ψ x) +
      (lam ^ 2 * a x - lam * b x + c x) * ψ x ≤ (θ₁ * k₁ + θ₂ * k₂) * ψ x
  rw [hid]
  exact mul_le_mul_of_nonneg_right hric_le (hψ_pos x).le

/-- **Convexity of the exponentially tilted principal eigenvalue**: for `T > 0` and continuous
`T`-periodic `a, b, c` with `a > 0`, the map `λ ↦ tiltedEigenvalue T a b c λ` is convex on `ℝ`. -/
theorem convexOn_tiltedEigenvalue {T : ℝ} (hT : 0 < T) {a b c : ℝ → ℝ}
    (ha_cont : Continuous a) (hb_cont : Continuous b) (hc_cont : Continuous c)
    (ha_per : Function.Periodic a T) (hb_per : Function.Periodic b T)
    (hc_per : Function.Periodic c T) (ha : ∀ x, 0 < a x) :
    ConvexOn ℝ univ (tiltedEigenvalue T a b c) := by
  refine ⟨convex_univ, fun lam₁ _ lam₂ _ θ₁ θ₂ hθ₁ hθ₂ hθsum ↦ ?_⟩
  simp only [smul_eq_mul]
  exact tilted_convex_of_eigenpairs ha hθ₁ hθ₂ hθsum
    (isPeriodicEllipticEigenpair_tiltedEigenvalue hT ha_cont hb_cont hc_cont ha_per hb_per hc_per
      ha lam₁)
    (isPeriodicEllipticEigenpair_tiltedEigenvalue hT ha_cont hb_cont hc_cont ha_per hb_per hc_per
      ha lam₂)
    (isPeriodicEllipticEigenpair_tiltedEigenvalue hT ha_cont hb_cont hc_cont ha_per hb_per hc_per
      ha (θ₁ * lam₁ + θ₂ * lam₂))

/-- **Even reflection symmetry in the self-adjoint case**: when `b = deriv a` (`a ∈ C²(ℝ)`),
`tiltedEigenvalue T a (deriv a) c (-lam) = tiltedEigenvalue T a (deriv a) c lam`. -/
theorem tiltedEigenvalue_neg_eq {T : ℝ} (hT : 0 < T) {a c : ℝ → ℝ}
    (ha_cd : ContDiff ℝ 2 a) (hc_cont : Continuous c)
    (ha_per : Function.Periodic a T) (hc_per : Function.Periodic c T)
    (ha : ∀ x, 0 < a x) (lam : ℝ) :
    tiltedEigenvalue T a (deriv a) c (-lam) = tiltedEigenvalue T a (deriv a) c lam := by
  rw [tiltedEigenvalue_def, tiltedEigenvalue_def]
  have ha1 : Differentiable ℝ a := ha_cd.differentiable two_ne_zero
  have ha'_cd : ContDiff ℝ 1 (deriv a) := contDiff_one_deriv_of_contDiff_two ha_cd
  have ha2 : Differentiable ℝ (deriv a) := ha'_cd.differentiable one_ne_zero
  let b : ℝ → ℝ := fun x ↦ deriv a x - 2 * lam * a x
  let c₀ : ℝ → ℝ := fun x ↦ lam ^ 2 * a x - lam * deriv a x + c x
  have hb_cd : ContDiff ℝ 1 b := ha'_cd.sub (contDiff_const.mul (ha_cd.of_le one_le_two))
  obtain ⟨_, hc₀_cont, hb_per, hc₀_per⟩ :=
    tilted_coeffs_props ha_cd.continuous ha'_cd.continuous hc_cont ha_per ha_per.deriv hc_per lam
  have hadj := periodicEigenvalue_adjoint_eq hT ha_cd hb_cd hc₀_cont ha_per hb_per hc₀_per ha
  have h1 : (fun x ↦ 2 * deriv a x - b x) = fun x ↦ deriv a x - 2 * (-lam) * a x := by
    ext x; dsimp only [b]; ring
  have hdb : ∀ x, deriv b x = deriv (deriv a) x - 2 * lam * deriv a x := fun x ↦
    ((ha2 x).hasDerivAt.sub ((ha1 x).hasDerivAt.const_mul (2 * lam))).deriv
  have h2 : (fun x ↦ deriv (deriv a) x - deriv b x + c₀ x) =
      fun x ↦ (-lam) ^ 2 * a x - (-lam) * deriv a x + c x := by
    ext x; rw [hdb x]; dsimp only [c₀]; ring
  rw [h1, h2] at hadj
  exact hadj

/-- **Global minimum at `λ = 0` in the self-adjoint case**: when `b = deriv a`,
`tiltedEigenvalue T a (deriv a) c 0 ≤ tiltedEigenvalue T a (deriv a) c lam`. -/
theorem tiltedEigenvalue_zero_le {T : ℝ} (hT : 0 < T) {a c : ℝ → ℝ}
    (ha_cd : ContDiff ℝ 2 a) (hc_cont : Continuous c)
    (ha_per : Function.Periodic a T) (hc_per : Function.Periodic c T)
    (ha : ∀ x, 0 < a x) (lam : ℝ) :
    tiltedEigenvalue T a (deriv a) c 0 ≤ tiltedEigenvalue T a (deriv a) c lam := by
  have ha'_cd : ContDiff ℝ 1 (deriv a) := contDiff_one_deriv_of_contDiff_two ha_cd
  have hconv := convexOn_tiltedEigenvalue hT ha_cd.continuous ha'_cd.continuous hc_cont
    ha_per ha_per.deriv hc_per ha
  have hev := tiltedEigenvalue_neg_eq hT ha_cd hc_cont ha_per hc_per ha lam
  have hmid := hconv.2 (mem_univ lam) (mem_univ (-lam))
    (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hzero : (1 / 2 : ℝ) • lam + (1 / 2 : ℝ) • (-lam) = 0 := by
    simp only [smul_eq_mul]; ring
  rw [hzero] at hmid
  simp only [smul_eq_mul] at hmid
  linarith

private lemma tilted_strict_min_of_eigenpairs {T : ℝ} (hT : 0 < T) {a c : ℝ → ℝ}
    (ha_cd : ContDiff ℝ 2 a) (ha_per : Function.Periodic a T) (ha : ∀ x, 0 < a x)
    {lam k₀ k₁ : ℝ} (hlam : lam ≠ 0) {φ₀ φ₁ : ℝ → ℝ}
    (hφ₀ : IsPeriodicEllipticEigenpair T a (fun x ↦ deriv a x - 2 * (0 : ℝ) * a x)
      (fun x ↦ (0 : ℝ) ^ 2 * a x - (0 : ℝ) * deriv a x + c x) k₀ φ₀)
    (hφ₁ : IsPeriodicEllipticEigenpair T a (fun x ↦ deriv a x - 2 * lam * a x)
      (fun x ↦ lam ^ 2 * a x - lam * deriv a x + c x) k₁ φ₁) :
    k₀ < k₁ := by
  have ha1 : Differentiable ℝ a := ha_cd.differentiable two_ne_zero
  let q₀ : ℝ → ℝ := fun x ↦ deriv φ₀ x / φ₀ x - 0
  let q₁ : ℝ → ℝ := fun x ↦ deriv φ₁ x / φ₁ x - lam
  obtain ⟨hq₀_cd, hq₀_per, hric₀⟩ := tilted_riccati_eq hφ₀
  obtain ⟨hq₁_cd, hq₁_per, hric₁⟩ := tilted_riccati_eq hφ₁
  have hq₀_diff : Differentiable ℝ q₀ := hq₀_cd.differentiable one_ne_zero
  have hq₁_diff : Differentiable ℝ q₁ := hq₁_cd.differentiable one_ne_zero
  have hφ₀_diff : Differentiable ℝ φ₀ := hφ₀.contDiff.differentiable two_ne_zero
  let G : ℝ → ℝ := fun x ↦ a x * (q₁ x - q₀ x) * (φ₀ x) ^ 2
  have hG_deriv : ∀ x, HasDerivAt G
      ((k₁ - k₀) * (φ₀ x) ^ 2 - a x * (φ₀ x) ^ 2 * (q₁ x - q₀ x) ^ 2) x := fun x ↦ by
    have hD1_raw : HasDerivAt (fun y ↦ a y * (q₁ y - q₀ y))
        (deriv a x * (q₁ x - q₀ x) + a x * (deriv q₁ x - deriv q₀ x)) x := by
      have hq_sub_d : HasDerivAt (fun y ↦ q₁ y - q₀ y) (deriv q₁ x - deriv q₀ x) x :=
        (hq₁_diff x).hasDerivAt.sub (hq₀_diff x).hasDerivAt
      exact (ha1 x).hasDerivAt.mul hq_sub_d
    have hD1' : HasDerivAt (fun y ↦ a y * (q₁ y - q₀ y))
        ((k₁ - k₀) - a x * ((q₁ x) ^ 2 - (q₀ x) ^ 2)) x := by
      refine hD1_raw.congr_deriv ?_
      have e₀ : a x * (deriv q₀ x + (q₀ x) ^ 2) + deriv a x * q₀ x + c x = k₀ := hric₀ x
      have e₁ : a x * (deriv q₁ x + (q₁ x) ^ 2) + deriv a x * q₁ x + c x = k₁ := hric₁ x
      linarith
    have hD2 : HasDerivAt (fun y ↦ (φ₀ y) ^ 2) (2 * φ₀ x ^ 1 * deriv φ₀ x) x :=
      (hφ₀_diff x).hasDerivAt.pow 2
    refine (hD1'.mul hD2).congr_deriv ?_
    have hdφ₀ : deriv φ₀ x = q₀ x * φ₀ x := by
      dsimp only [q₀]; rw [sub_zero, div_mul_cancel₀ _ (hφ₀.pos x).ne']
    rw [hdφ₀]; ring
  have hG_per : Function.Periodic G T := fun x ↦ by
    have hq₁x : q₁ (x + T) = q₁ x := hq₁_per x
    have hq₀x : q₀ (x + T) = q₀ x := hq₀_per x
    dsimp only [G]; rw [ha_per x, hq₁x, hq₀x, hφ₀.periodic x]
  let g : ℝ → ℝ := fun x ↦ a x * (φ₀ x) ^ 2 * (q₁ x - q₀ x) ^ 2
  have hg_cont : Continuous g :=
    (ha_cd.continuous.mul (hφ₀.continuous.pow 2)).mul
      ((hq₁_cd.continuous.sub hq₀_cd.continuous).pow 2)
  have hdiff_cont : Continuous (fun x ↦ (k₁ - k₀) * (φ₀ x) ^ 2 - g x) :=
    (continuous_const.mul (hφ₀.continuous.pow 2)).sub hg_cont
  have hint_zero : ∫ x in (0 : ℝ)..T, ((k₁ - k₀) * (φ₀ x) ^ 2 - g x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hG_deriv x)
      (hdiff_cont.intervalIntegrable 0 T)]
    have hGT : G T = G 0 := by simpa using hG_per 0
    linarith
  have hi1 : IntervalIntegrable (fun x ↦ (k₁ - k₀) * (φ₀ x) ^ 2) volume 0 T :=
    (continuous_const.mul (hφ₀.continuous.pow 2)).intervalIntegrable 0 T
  rw [intervalIntegral.integral_sub hi1 (hg_cont.intervalIntegrable 0 T),
    intervalIntegral.integral_const_mul] at hint_zero
  have hden_pos : 0 < ∫ x in (0 : ℝ)..T, (φ₀ x) ^ 2 :=
    intervalIntegral.intervalIntegral_pos_of_pos
      ((hφ₀.continuous.pow 2).intervalIntegrable 0 T) (fun x ↦ sq_pos_of_pos (hφ₀.pos x)) hT
  have hex_ne : ∃ x₀ ∈ Ioo 0 T, q₁ x₀ ≠ q₀ x₀ := by
    by_contra! hall
    have hq_ae : (fun x ↦ q₁ x - q₀ x) =ᵐ[volume.restrict (Ioc 0 T)] 0 := by
      refine ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc ?_
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards with x hx; simp [hall x hx]
    have hq_int_zero : ∫ x in (0 : ℝ)..T, (q₁ x - q₀ x) = 0 := by
      rw [intervalIntegral.integral_of_le hT.le]; exact integral_eq_zero_of_ae hq_ae
    obtain ⟨hld₁_cd, _, hld₁_int⟩ := logDeriv_props hφ₁.contDiff hφ₁.periodic hφ₁.pos
    obtain ⟨hld₀_cd, _, hld₀_int⟩ := logDeriv_props hφ₀.contDiff hφ₀.periodic hφ₀.pos
    have hq_sub : (fun x ↦ q₁ x - q₀ x) =
        fun x ↦ (deriv φ₁ x / φ₁ x - deriv φ₀ x / φ₀ x) - lam := by
      ext x; dsimp only [q₁, q₀]; ring
    rw [hq_sub, intervalIntegral.integral_sub
        ((hld₁_cd.continuous.intervalIntegrable 0 T).sub
          (hld₀_cd.continuous.intervalIntegrable 0 T))
        intervalIntegrable_const,
      intervalIntegral.integral_sub (hld₁_cd.continuous.intervalIntegrable 0 T)
        (hld₀_cd.continuous.intervalIntegrable 0 T),
      hld₁_int, hld₀_int, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hq_int_zero
    exact (mul_ne_zero hT.ne' hlam) (by linarith)
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hex_ne
  have hg_pos_ex : 0 < g x₀ :=
    mul_pos (mul_pos (ha x₀) (sq_pos_of_pos (hφ₀.pos x₀)))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hx₀_ne))
  have hg_nonneg : 0 ≤ᵐ[volume] g := Filter.Eventually.of_forall fun x ↦
    mul_nonneg (mul_nonneg (ha x).le (sq_nonneg _)) (sq_nonneg _)
  have hg_int_pos : 0 < ∫ x in (0 : ℝ)..T, g x := by
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae hg_nonneg
      (hg_cont.intervalIntegrable 0 T)]
    exact ⟨hT, ((isOpen_Ioo.inter (isOpen_lt continuous_const hg_cont)).measure_pos volume
      ⟨x₀, hx₀_mem, hg_pos_ex⟩).trans_le (measure_mono fun x hx ↦
      ⟨Function.mem_support.mpr hx.2.ne', Ioo_subset_Ioc_self hx.1⟩)⟩
  have hk_diff_pos : 0 < k₁ - k₀ := pos_of_mul_pos_left (by linarith) hden_pos.le
  linarith

/-- **Strict minimum at `λ = 0` in the self-adjoint case**: when `b = deriv a` and `lam ≠ 0`,
`tiltedEigenvalue T a (deriv a) c 0 < tiltedEigenvalue T a (deriv a) c lam`. -/
theorem tiltedEigenvalue_zero_lt_of_ne_zero {T : ℝ} (hT : 0 < T) {a c : ℝ → ℝ}
    (ha_cd : ContDiff ℝ 2 a) (hc_cont : Continuous c)
    (ha_per : Function.Periodic a T) (hc_per : Function.Periodic c T)
    (ha : ∀ x, 0 < a x) {lam : ℝ} (hlam : lam ≠ 0) :
    tiltedEigenvalue T a (deriv a) c 0 < tiltedEigenvalue T a (deriv a) c lam := by
  have ha'_cd : ContDiff ℝ 1 (deriv a) := contDiff_one_deriv_of_contDiff_two ha_cd
  exact tilted_strict_min_of_eigenpairs hT ha_cd ha_per ha hlam
    (isPeriodicEllipticEigenpair_tiltedEigenvalue hT ha_cd.continuous ha'_cd.continuous hc_cont
      ha_per ha_per.deriv hc_per ha 0)
    (isPeriodicEllipticEigenpair_tiltedEigenvalue hT ha_cd.continuous ha'_cd.continuous hc_cont
      ha_per ha_per.deriv hc_per ha lam)

private lemma tilted_lower_bound_of_eigenpair {T : ℝ} (hT : 0 < T) {a c : ℝ → ℝ}
    (ha_cd : ContDiff ℝ 2 a) (hc_cont : Continuous c) (ha_per : Function.Periodic a T)
    (ha : ∀ x, 0 < a x) {aMin : ℝ} (ha_min : ∀ x, aMin ≤ a x) {lam k : ℝ} {φ : ℝ → ℝ}
    (hφ : IsPeriodicEllipticEigenpair T a (fun x ↦ deriv a x - 2 * lam * a x)
      (fun x ↦ lam ^ 2 * a x - lam * deriv a x + c x) k φ) :
    aMin * lam ^ 2 + T⁻¹ * ∫ x in (0 : ℝ)..T, c x ≤ k := by
  have ha1 : Differentiable ℝ a := ha_cd.differentiable two_ne_zero
  let q : ℝ → ℝ := fun x ↦ deriv φ x / φ x - lam
  obtain ⟨hq_cd, hq_per, hric⟩ := tilted_riccati_eq hφ
  have hq_diff : Differentiable ℝ q := hq_cd.differentiable one_ne_zero
  have haq_deriv : ∀ x, HasDerivAt (fun y ↦ a y * q y) (k - a x * (q x) ^ 2 - c x) x :=
    fun x ↦ ((ha1 x).hasDerivAt.mul (hq_diff x).hasDerivAt).congr_deriv
      (by have := hric x; linarith)
  have haq_cont : Continuous (fun x ↦ k - a x * (q x) ^ 2 - c x) :=
    (continuous_const.sub (ha_cd.continuous.mul (hq_cd.continuous.pow 2))).sub hc_cont
  have hint_zero : ∫ x in (0 : ℝ)..T, (k - a x * (q x) ^ 2 - c x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ haq_deriv x)
      (haq_cont.intervalIntegrable 0 T)]
    have ha0 : a T = a 0 := by simpa only [zero_add] using ha_per 0
    have hq0 : q T = q 0 := by simpa only [zero_add] using hq_per 0
    rw [ha0, hq0, sub_self]
  have hi_aq : IntervalIntegrable (fun x ↦ a x * (q x) ^ 2) volume 0 T :=
    (ha_cd.continuous.mul (hq_cd.continuous.pow 2)).intervalIntegrable 0 T
  rw [intervalIntegral.integral_sub (intervalIntegrable_const.sub hi_aq)
      (hc_cont.intervalIntegrable 0 T),
    intervalIntegral.integral_sub intervalIntegrable_const hi_aq,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_zero
  have hTk : T * k = (∫ x in (0 : ℝ)..T, a x * (q x) ^ 2) + ∫ x in (0 : ℝ)..T, c x := by
    linarith
  have haq_lb : aMin * (T * lam ^ 2) ≤ ∫ x in (0 : ℝ)..T, a x * (q x) ^ 2 := by
    rcases le_or_gt aMin 0 with haMin_le | haMin_pos
    · exact (mul_nonpos_of_nonpos_of_nonneg haMin_le (mul_nonneg hT.le (sq_nonneg _))).trans
        (intervalIntegral.integral_nonneg hT.le fun x _ ↦ mul_nonneg (ha x).le (sq_nonneg _))
    · obtain ⟨hld_cd, _, hld_int⟩ := logDeriv_props hφ.contDiff hφ.periodic hφ.pos
      have hq_sq : (fun x ↦ (q x) ^ 2) =
          fun x ↦ (deriv φ x / φ x) ^ 2 - 2 * lam * (deriv φ x / φ x) + lam ^ 2 := by
        ext x; dsimp only [q]; ring
      have hi_ld2 : IntervalIntegrable (fun x ↦ (deriv φ x / φ x) ^ 2) volume 0 T :=
        (hld_cd.continuous.pow 2).intervalIntegrable 0 T
      have hi_ld1 : IntervalIntegrable (fun x ↦ 2 * lam * (deriv φ x / φ x)) volume 0 T :=
        (continuous_const.mul hld_cd.continuous).intervalIntegrable 0 T
      have hq_int : T * lam ^ 2 ≤ ∫ x in (0 : ℝ)..T, (q x) ^ 2 := by
        rw [hq_sq, intervalIntegral.integral_add (hi_ld2.sub hi_ld1) intervalIntegrable_const,
          intervalIntegral.integral_sub hi_ld2 hi_ld1, intervalIntegral.integral_const_mul,
          hld_int, mul_zero, sub_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        have hpos_sq : 0 ≤ ∫ x in (0 : ℝ)..T, (deriv φ x / φ x) ^ 2 :=
          intervalIntegral.integral_nonneg hT.le fun x _ ↦ sq_nonneg _
        linarith
      have ha_mono : aMin * ∫ x in (0 : ℝ)..T, (q x) ^ 2 ≤
          ∫ x in (0 : ℝ)..T, a x * (q x) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on hT.le
          (intervalIntegrable_const.mul_continuousOn (hq_cd.continuous.pow 2).continuousOn)
          hi_aq fun x _ ↦ mul_le_mul_of_nonneg_right (ha_min x) (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_left hq_int haMin_pos.le).trans ha_mono
  have hmul_le : T * (aMin * lam ^ 2 + T⁻¹ * ∫ x in (0 : ℝ)..T, c x) ≤ T * k := by
    calc T * (aMin * lam ^ 2 + T⁻¹ * ∫ x in (0 : ℝ)..T, c x)
        = aMin * (T * lam ^ 2) + (T * T⁻¹) * ∫ x in (0 : ℝ)..T, c x := by ring
      _ = aMin * (T * lam ^ 2) + ∫ x in (0 : ℝ)..T, c x := by rw [mul_inv_cancel₀ hT.ne', one_mul]
      _ ≤ T * k := by linarith
  exact le_of_mul_le_mul_left hmul_le hT

/-- **Quadratic lower bound in the self-adjoint case**: if `b = deriv a` and `∀ x, aMin ≤ a x`,
then `aMin * lam ^ 2 + T⁻¹ * ∫ x in (0 : ℝ)..T, c x ≤ tiltedEigenvalue T a (deriv a) c lam`. -/
theorem le_tiltedEigenvalue_add_avg {T : ℝ} (hT : 0 < T) {a c : ℝ → ℝ}
    (ha_cd : ContDiff ℝ 2 a) (hc_cont : Continuous c)
    (ha_per : Function.Periodic a T) (hc_per : Function.Periodic c T)
    (ha : ∀ x, 0 < a x) {aMin : ℝ} (ha_min : ∀ x, aMin ≤ a x) (lam : ℝ) :
    aMin * lam ^ 2 + T⁻¹ * ∫ x in (0 : ℝ)..T, c x ≤
      tiltedEigenvalue T a (deriv a) c lam := by
  have ha'_cd : ContDiff ℝ 1 (deriv a) := contDiff_one_deriv_of_contDiff_two ha_cd
  exact tilted_lower_bound_of_eigenpair hT ha_cd hc_cont ha_per ha ha_min
    (isPeriodicEllipticEigenpair_tiltedEigenvalue hT ha_cd.continuous ha'_cd.continuous hc_cont
      ha_per ha_per.deriv hc_per ha lam)

private lemma tilted_upper_bound_of_eigenpairs {T k₀ : ℝ} (hT : 0 < T) {a c φ₀ : ℝ → ℝ}
    (ha_cd : ContDiff ℝ 2 a) (hc_cont : Continuous c) (ha_per : Function.Periodic a T)
    (hc_per : Function.Periodic c T) (ha : ∀ x, 0 < a x)
    (hφ₀ : IsPeriodicEllipticEigenpair T a (deriv a) c k₀ φ₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ lam : ℝ, tiltedEigenvalue T a (deriv a) c lam ≤ k₀ + C * lam ^ 2 := by
  have ha1 : Differentiable ℝ a := ha_cd.differentiable two_ne_zero
  have ha'_cd : ContDiff ℝ 1 (deriv a) := contDiff_one_deriv_of_contDiff_two ha_cd
  have hφ₀1 : Differentiable ℝ φ₀ := hφ₀.contDiff.differentiable two_ne_zero
  have hφ₀2 : Differentiable ℝ (deriv φ₀) :=
    (contDiff_one_deriv_of_contDiff_two hφ₀.contDiff).differentiable one_ne_zero
  let invWeight : ℝ → ℝ := fun x ↦ (a x * (φ₀ x) ^ 2)⁻¹
  have hweight_pos : ∀ x, 0 < a x * (φ₀ x) ^ 2 := fun x ↦
    mul_pos (ha x) (sq_pos_of_pos (hφ₀.pos x))
  have hinvW_cd : ContDiff ℝ 1 invWeight :=
    ((ha_cd.of_le one_le_two).mul ((hφ₀.contDiff.of_le one_le_two).pow 2)).inv
      fun x ↦ (hweight_pos x).ne'
  have hinvW_per : Function.Periodic invWeight T := fun x ↦ by
    dsimp only [invWeight]; rw [ha_per x, hφ₀.periodic x]
  let I : ℝ := ∫ x in (0 : ℝ)..T, invWeight x
  have hI_pos : 0 < I := intervalIntegral.intervalIntegral_pos_of_pos
    (hinvW_cd.continuous.intervalIntegrable 0 T) (fun x ↦ inv_pos.mpr (hweight_pos x)) hT
  let C₀ : ℝ := -T / I
  let g : ℝ → ℝ := fun x ↦ 1 + C₀ * invWeight x
  have hg_cd : ContDiff ℝ 1 g := contDiff_const.add (contDiff_const.mul hinvW_cd)
  have hg_per : Function.Periodic g T := fun x ↦ by dsimp only [g]; rw [hinvW_per x]
  have hg_int : ∫ x in (0 : ℝ)..T, g x = 0 := by
    have hi : IntervalIntegrable (fun x ↦ C₀ * invWeight x) volume 0 T :=
      (continuous_const.mul hinvW_cd.continuous).intervalIntegrable 0 T
    change ∫ x in (0 : ℝ)..T, (1 + C₀ * invWeight x) = 0
    rw [intervalIntegral.integral_add intervalIntegrable_const hi,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
      intervalIntegral.integral_const_mul]
    change T + C₀ * I = 0
    dsimp only [C₀]; field_simp [hI_pos.ne']; ring
  let η : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, g t
  obtain ⟨hη_cd2, hη_per, hη_deriv⟩ := periodic_primitive_contDiff_two hg_cd hg_per hg_int
  let quadCoeff : ℝ → ℝ := fun x ↦ C₀ ^ 2 / (a x * (φ₀ x) ^ 4)
  have hq_cont : Continuous quadCoeff :=
    continuous_const.div (ha_cd.continuous.mul (hφ₀.continuous.pow 4))
      fun x ↦ (mul_pos (ha x) (pow_pos (hφ₀.pos x) 4)).ne'
  have hq_per : Function.Periodic quadCoeff T := fun x ↦ by
    dsimp only [quadCoeff]; rw [ha_per x, hφ₀.periodic x]
  obtain ⟨xmax, _, hxmax⟩ := periodic_le_max_on_Icc hT hq_cont hq_per
  refine ⟨quadCoeff xmax, div_nonneg (sq_nonneg _)
    (mul_pos (ha xmax) (pow_pos (hφ₀.pos xmax) 4)).le, fun lam ↦ ?_⟩
  let ψ : ℝ → ℝ := fun x ↦ φ₀ x * Real.exp (lam * η x)
  have hψ_cd2 : ContDiff ℝ 2 ψ := hφ₀.contDiff.mul (contDiff_const.mul hη_cd2).exp
  have hψ_per : Function.Periodic ψ T := fun x ↦ by
    have hη_x : η (x + T) = η x := hη_per x
    dsimp only [ψ]; rw [hφ₀.periodic x, hη_x]
  have hψ_pos : ∀ x, 0 < ψ x := fun x ↦ mul_pos (hφ₀.pos x) (Real.exp_pos _)
  have hφ_lam := isPeriodicEllipticEigenpair_tiltedEigenvalue hT ha_cd.continuous
    ha'_cd.continuous hc_cont ha_per ha_per.deriv hc_per ha lam
  refine le_of_subsol_periodicElliptic ha hφ_lam hψ_cd2 hψ_per hψ_pos fun x ↦ ?_
  let ζ : ℝ → ℝ := fun y ↦ η y - y
  have hζ_deriv : ∀ y, HasDerivAt ζ (C₀ * invWeight y) y := fun y ↦ by
    refine ((hη_deriv y).sub (hasDerivAt_id y)).congr_deriv ?_
    dsimp only [g, id_eq]; ring
  let u : ℝ → ℝ := fun y ↦ Real.exp (-lam * y) * ψ y
  have hu_cd2 : ContDiff ℝ 2 u := ((contDiff_const.mul contDiff_id).exp).mul hψ_cd2
  have hu_eq : u = fun y ↦ φ₀ y * Real.exp (lam * ζ y) := by
    ext y; dsimp only [u, ψ, ζ]; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hderiv_u : ∀ y, HasDerivAt u
      ((deriv φ₀ y + lam * (C₀ * invWeight y) * φ₀ y) * Real.exp (lam * ζ y)) y := fun y ↦ by
    rw [hu_eq]
    have hexp : HasDerivAt (fun z ↦ Real.exp (lam * ζ z))
        (lam * (C₀ * invWeight y) * Real.exp (lam * ζ y)) y :=
      (((hζ_deriv y).const_mul lam).exp).congr_deriv (by ring)
    refine ((hφ₀1 y).hasDerivAt.mul hexp).congr_deriv ?_; ring
  have hau_eq : (fun y ↦ a y * deriv u y) = fun y ↦
      (a y * deriv φ₀ y + lam * C₀ * (φ₀ y)⁻¹) * Real.exp (lam * ζ y) := by
    ext y; rw [(hderiv_u y).deriv]; dsimp only [invWeight]
    field_simp [(ha y).ne', (hφ₀.pos y).ne']
  have hu2 : Differentiable ℝ (deriv u) :=
    (contDiff_one_deriv_of_contDiff_two hu_cd2).differentiable one_ne_zero
  have hau_lhs : HasDerivAt (fun y ↦ a y * deriv u y)
      (deriv a x * deriv u x + a x * deriv (deriv u) x) x :=
    (ha1 x).hasDerivAt.mul (hu2 x).hasDerivAt
  have haφ₀' : HasDerivAt (fun y ↦ a y * deriv φ₀ y) ((k₀ - c x) * φ₀ x) x := by
    refine ((ha1 x).hasDerivAt.mul (hφ₀2 x).hasDerivAt).congr_deriv ?_
    have he := hφ₀.eigen_eq x; rw [periodicEllipticOp_apply] at he; linarith
  have hinv_φ₀ : HasDerivAt (fun y ↦ lam * C₀ * (φ₀ y)⁻¹)
      (-(lam * C₀ * deriv φ₀ x / (φ₀ x) ^ 2)) x :=
    (((hφ₀1 x).hasDerivAt.inv (hφ₀.pos x).ne').const_mul (lam * C₀)).congr_deriv (by ring)
  have hexp_ζ : HasDerivAt (fun y ↦ Real.exp (lam * ζ y))
      (lam * (C₀ * invWeight x) * Real.exp (lam * ζ x)) x :=
    (((hζ_deriv x).const_mul lam).exp).congr_deriv (by ring)
  have hau_rhs : HasDerivAt (fun y ↦ a y * deriv u y)
      (((k₀ - c x) * φ₀ x - lam * C₀ * deriv φ₀ x / (φ₀ x) ^ 2) * Real.exp (lam * ζ x) +
        (a x * deriv φ₀ x + lam * C₀ * (φ₀ x)⁻¹) *
          (lam * (C₀ * invWeight x) * Real.exp (lam * ζ x))) x := by
    rw [hau_eq]; exact (haφ₀'.add hinv_φ₀).mul hexp_ζ
  have hau_uniq := hau_lhs.unique hau_rhs
  have hu_op : periodicEllipticOp a (deriv a) c u x = (k₀ + lam ^ 2 * quadCoeff x) * u x := by
    rw [periodicEllipticOp_apply]
    have hux : u x = φ₀ x * Real.exp (lam * ζ x) := congrFun hu_eq x
    have hau_eq_val : deriv a x * deriv u x + a x * deriv (deriv u) x =
        ((k₀ - c x) * φ₀ x + lam ^ 2 * C₀ ^ 2 / (a x * (φ₀ x) ^ 3)) *
          Real.exp (lam * ζ x) := by
      rw [hau_uniq]; dsimp only [invWeight]; field_simp [(ha x).ne', (hφ₀.pos x).ne']; ring
    rw [hux]
    calc a x * deriv (deriv u) x + deriv a x * deriv u x + c x * (φ₀ x * Real.exp (lam * ζ x))
        = (deriv a x * deriv u x + a x * deriv (deriv u) x) +
            c x * (φ₀ x * Real.exp (lam * ζ x)) := by ring
      _ = ((k₀ - c x) * φ₀ x + lam ^ 2 * C₀ ^ 2 / (a x * (φ₀ x) ^ 3)) *
            Real.exp (lam * ζ x) + c x * (φ₀ x * Real.exp (lam * ζ x)) := by rw [hau_eq_val]
      _ = (k₀ + lam ^ 2 * quadCoeff x) * (φ₀ x * Real.exp (lam * ζ x)) := by
          dsimp only [quadCoeff]; field_simp [(ha x).ne', (hφ₀.pos x).ne']; ring
  have htilt := periodicEllipticOp_tilt a (deriv a) c lam hψ_cd2 x
  have hu_def : (fun y ↦ Real.exp (-lam * y) * ψ y) = u := rfl
  rw [hu_def, hu_op] at htilt
  have hexp_cancel : Real.exp (lam * x) * ((k₀ + lam ^ 2 * quadCoeff x) * u x) =
      (k₀ + lam ^ 2 * quadCoeff x) * ψ x := by
    dsimp only [u]
    calc Real.exp (lam * x) * ((k₀ + lam ^ 2 * quadCoeff x) * (Real.exp (-lam * x) * ψ x))
        = (Real.exp (lam * x) * Real.exp (-lam * x)) *
            ((k₀ + lam ^ 2 * quadCoeff x) * ψ x) := by ring
      _ = (k₀ + lam ^ 2 * quadCoeff x) * ψ x := by rw [← Real.exp_add]; simp
  rw [← htilt, hexp_cancel]
  exact mul_le_mul_of_nonneg_right (by nlinarith [hxmax x, sq_nonneg lam]) (hψ_pos x).le

/-- **Uniform quadratic upper bound in the self-adjoint case**: when `b = deriv a`, there exists
`C ≥ 0` (independent of `λ`) such that
`tiltedEigenvalue T a (deriv a) c lam ≤ tiltedEigenvalue T a (deriv a) c 0 + C * lam ^ 2`
for all `lam : ℝ`. -/
theorem exists_tiltedEigenvalue_le_add_mul_sq {T : ℝ} (hT : 0 < T) {a c : ℝ → ℝ}
    (ha_cd : ContDiff ℝ 2 a) (hc_cont : Continuous c)
    (ha_per : Function.Periodic a T) (hc_per : Function.Periodic c T)
    (ha : ∀ x, 0 < a x) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ lam : ℝ, tiltedEigenvalue T a (deriv a) c lam ≤
        tiltedEigenvalue T a (deriv a) c 0 + C * lam ^ 2 := by
  have ha'_cd : ContDiff ℝ 1 (deriv a) := contDiff_one_deriv_of_contDiff_two ha_cd
  have hφ₀ := isPeriodicEllipticEigenpair_periodicEigenvalue hT ha_cd.continuous ha'_cd.continuous
    hc_cont ha_per ha_per.deriv hc_per ha
  simpa only [tiltedEigenvalue_zero] using
    tilted_upper_bound_of_eigenpairs hT ha_cd hc_cont ha_per hc_per ha hφ₀

end TiltedEigenvalue

/-! ### 3. Concrete Examples -/

section Witnesses

/-- Explicit evaluation for constant coefficients:
`tiltedEigenvalue 1 (fun _ ↦ 1) (deriv (fun _ ↦ 1)) (fun _ ↦ 3) lam` equals `3 + lam ^ 2`. -/
theorem tiltedEigenvalue_const_witness (lam : ℝ) :
    tiltedEigenvalue 1 (fun _ ↦ 1) (deriv (fun _ ↦ (1 : ℝ))) (fun _ ↦ 3) lam =
      3 + lam ^ 2 := by
  have hd : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ 1
  rw [tiltedEigenvalue_def, hd]
  have heq : (fun _ : ℝ ↦ lam ^ 2 * 1 - lam * 0 + 3) = fun _ ↦ 3 + lam ^ 2 := by
    ext _; ring
  rw [heq]
  exact periodicEigenvalue_const one_pos continuous_const continuous_const
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ zero_lt_one) (3 + lam ^ 2)

/-- Sharpness witness: in the non-self-adjoint case `a = 1, b = 1, c = 0`,
`tiltedEigenvalue` is not even in `λ`: `k(-1) = 2 ≠ 0 = k(1)`. -/
theorem tiltedEigenvalue_non_selfAdjoint_ne_witness :
    tiltedEigenvalue 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (-1) ≠
      tiltedEigenvalue 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) 1 := by
  have hm1 : tiltedEigenvalue 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (-1) = 2 := by
    rw [tiltedEigenvalue_def]
    have heq : (fun _ : ℝ ↦ (-1 : ℝ) ^ 2 * 1 - (-1 : ℝ) * 1 + 0) = fun _ ↦ 2 := by
      ext _; norm_num
    rw [heq]
    exact periodicEigenvalue_const one_pos continuous_const continuous_const
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ zero_lt_one) 2
  have hp1 : tiltedEigenvalue 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) 1 = 0 := by
    rw [tiltedEigenvalue_def]
    have heq : (fun _ : ℝ ↦ (1 : ℝ) ^ 2 * 1 - (1 : ℝ) * 1 + 0) = fun _ ↦ 0 := by
      ext _; norm_num
    rw [heq]
    exact periodicEigenvalue_const one_pos continuous_const continuous_const
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ zero_lt_one) 0
  rw [hm1, hp1]
  norm_num

end Witnesses

end PeriodicElliptic
