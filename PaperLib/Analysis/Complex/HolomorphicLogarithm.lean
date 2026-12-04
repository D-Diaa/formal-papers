module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import TauCeti.Analysis.Contour.LogDerivFTC
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Holomorphic Logarithms on Simply Connected Domains and Piecewise-C¹ Path Integrals

This module develops global holomorphic logarithms on simply connected open domains in `ℂ`,
connectedness uniqueness, and path-integral evaluation along piecewise-`C¹` curves:

1. **Holomorphic logarithm existence and uniqueness**:
   `Complex.analyticOnNhd_of_continuousOn_exp_eq`,
   `Complex.exists_analyticOnNhd_exp_eq_of_isSimplyConnected`,
   `Complex.exists_analyticOnNhd_exp_eq_at`,
   `Complex.AnalyticOnNhd.eqOn_of_exp_eq_of_isConnected`.
2. **Piecewise-`C¹` logarithmic-derivative integrals and path independence**:
   `Complex.intervalIntegrable_deriv_mul_logDeriv`,
   `Complex.integral_deriv_mul_logDeriv_eq_sub_of_exp_eq`,
   `Complex.eq_add_integral_logDeriv_of_exp_eq`,
   `Complex.exists_analyticOnNhd_exp_eq_at_integral`,
   `Complex.integral_logDeriv_eq_of_endpoints`.
3. **Non-vacuity and punctured-plane sharpness witnesses**:
   `Complex.exists_analyticOnNhd_exp_eq_one_add_ball`,
   `Complex.not_exists_continuousOn_exp_eq_id_compl_zero`,
   `Complex.integral_logDeriv_id_circleMap_ne_zero`.

## Main declarations

* `Complex.analyticOnNhd_of_continuousOn_exp_eq`
* `Complex.exists_analyticOnNhd_exp_eq_of_isSimplyConnected`
* `Complex.exists_analyticOnNhd_exp_eq_at`
* `Complex.AnalyticOnNhd.eqOn_of_exp_eq_of_isConnected`
* `Complex.intervalIntegrable_deriv_mul_logDeriv`
* `Complex.integral_deriv_mul_logDeriv_eq_sub_of_exp_eq`
* `Complex.eq_add_integral_logDeriv_of_exp_eq`
* `Complex.exists_analyticOnNhd_exp_eq_at_integral`
* `Complex.integral_logDeriv_eq_of_endpoints`
* `Complex.exists_analyticOnNhd_exp_eq_one_add_ball`
* `Complex.not_exists_continuousOn_exp_eq_id_compl_zero`
* `Complex.integral_logDeriv_id_circleMap_ne_zero`
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Complex

/-! ### 1. Holomorphic logarithm existence and uniqueness -/

private lemma deriv_eq_logDeriv_of_exp_eq {Ω : Set ℂ} (hΩo : IsOpen Ω) {f g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g Ω) (hexp : ∀ z ∈ Ω, Complex.exp (g z) = f z) :
    ∀ z ∈ Ω, deriv g z = deriv f z / f z := by
  intro z hz
  have hgd : HasDerivAt g (deriv g z) z := (hg z hz).differentiableAt.hasDerivAt
  have hexp_d : HasDerivAt (fun w ↦ Complex.exp (g w)) (Complex.exp (g z) * deriv g z) z :=
    (Complex.hasDerivAt_exp (g z)).comp z hgd
  have hev : (fun w ↦ Complex.exp (g w)) =ᶠ[𝓝 z] f :=
    Filter.eventually_of_mem (hΩo.mem_nhds hz) hexp
  have hfd : HasDerivAt f (Complex.exp (g z) * deriv g z) z :=
    hexp_d.congr_of_eventuallyEq hev.symm
  rw [hfd.deriv, ← hexp z hz]
  exact (mul_div_cancel_left₀ (deriv g z) (Complex.exp_ne_zero (g z))).symm

/-- Any continuous logarithm `g` of an analytic function `f` on an open set `Ω ⊆ ℂ` is itself
analytic on `Ω`, with derivative `deriv g z = deriv f z / f z`. -/
theorem analyticOnNhd_of_continuousOn_exp_eq {Ω : Set ℂ} (hΩo : IsOpen Ω) {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f Ω) (hg_cont : ContinuousOn g Ω)
    (hexp : ∀ z ∈ Ω, Complex.exp (g z) = f z) :
    AnalyticOnNhd ℂ g Ω ∧ ∀ z ∈ Ω, deriv g z = deriv f z / f z := by
  have hg_diff : DifferentiableOn ℂ g Ω := by
    intro z₀ hz₀
    have hcont : ContinuousAt g z₀ := hg_cont.continuousAt (hΩo.mem_nhds hz₀)
    have hstrip : ∀ᶠ z in 𝓝 z₀, |(g z - g z₀).im| < Real.pi := by
      have h_abs : ContinuousAt (fun z ↦ |(g z - g z₀).im|) z₀ :=
        (continuous_abs.comp Complex.continuous_im).continuousAt.comp
          (hcont.sub continuousAt_const)
      exact h_abs (Iio_mem_nhds (by simpa using Real.pi_pos))
    have hev : g =ᶠ[𝓝 z₀] fun z ↦ g z₀ + Complex.log (f z / f z₀) := by
      filter_upwards [hstrip, hΩo.mem_nhds hz₀] with z hz_im hzΩ
      have h_abs := abs_lt.mp hz_im
      have hexp_sub : Complex.exp (g z - g z₀) = f z / f z₀ := by
        rw [Complex.exp_sub, hexp z hzΩ, hexp z₀ hz₀]
      rw [← hexp_sub, Complex.log_exp h_abs.1 h_abs.2.le]
      ring
    have hf_ne0 : f z₀ ≠ 0 := by
      rw [← hexp z₀ hz₀]
      exact Complex.exp_ne_zero _
    have hdiv_slit : f z₀ / f z₀ ∈ Complex.slitPlane := by
      rw [div_self hf_ne0]
      exact Complex.one_mem_slitPlane
    exact ((((hf z₀ hz₀).differentiableAt.div_const (f z₀)).clog hdiv_slit).const_add (g z₀)
      |>.congr_of_eventuallyEq hev).differentiableWithinAt
  have hg_an : AnalyticOnNhd ℂ g Ω := hg_diff.analyticOnNhd hΩo
  exact ⟨hg_an, deriv_eq_logDeriv_of_exp_eq hΩo hg_an hexp⟩

/-- **Existence of a holomorphic logarithm on a simply connected domain.** Every zero-free
analytic function `f` on a simply connected open set `Ω ⊆ ℂ` admits an analytic branch `g` on `Ω`
satisfying `Complex.exp (g z) = f z` and `deriv g z = deriv f z / f z` for all `z ∈ Ω`. -/
theorem exists_analyticOnNhd_exp_eq_of_isSimplyConnected {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩs : IsSimplyConnected Ω) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω)
    (hf_ne : ∀ z ∈ Ω, f z ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g Ω ∧ (∀ z ∈ Ω, Complex.exp (g z) = f z) ∧
      (∀ z ∈ Ω, deriv g z = deriv f z / f z) := by
  have hΩ₀ : (0 : ℂ) ∉ f '' Ω := by
    rintro ⟨z, hz, hfz⟩
    exact hf_ne z hz hfz
  obtain ⟨g, hg_cont, hg_exp⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp hΩs hΩo hf.continuousOn hΩ₀
  have hexp : ∀ z ∈ Ω, Complex.exp (g z) = f z := fun z hz ↦ hg_exp hz
  obtain ⟨hg_an, hg_deriv⟩ := analyticOnNhd_of_continuousOn_exp_eq hΩo hf hg_cont hexp
  exact ⟨g, hg_an, hexp, hg_deriv⟩

/-- **Normalized holomorphic logarithm at a base point.** Under the hypotheses of
`Complex.exists_analyticOnNhd_exp_eq_of_isSimplyConnected`, given `z₀ ∈ Ω` and `L₀ : ℂ` with
`Complex.exp L₀ = f z₀`, there exists an analytic logarithm `g` on `Ω` satisfying `g z₀ = L₀`. -/
theorem exists_analyticOnNhd_exp_eq_at {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩs : IsSimplyConnected Ω) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω)
    (hf_ne : ∀ z ∈ Ω, f z ≠ 0) {z₀ L₀ : ℂ} (hz₀ : z₀ ∈ Ω)
    (hL₀ : Complex.exp L₀ = f z₀) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g Ω ∧ g z₀ = L₀ ∧ (∀ z ∈ Ω, Complex.exp (g z) = f z) ∧
      (∀ z ∈ Ω, deriv g z = deriv f z / f z) := by
  obtain ⟨g₀, hg₀_an, hg₀_exp, hg₀_deriv⟩ :=
    exists_analyticOnNhd_exp_eq_of_isSimplyConnected hΩo hΩs hf hf_ne
  let c : ℂ := L₀ - g₀ z₀
  let g : ℂ → ℂ := fun z ↦ g₀ z + c
  refine ⟨g, hg₀_an.add analyticOnNhd_const, by simp [g, c], fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [show g z = g₀ z + (L₀ - g₀ z₀) by rfl, Complex.exp_add, Complex.exp_sub,
      hg₀_exp z hz, hL₀, hg₀_exp z₀ hz₀, div_self (hf_ne z₀ hz₀), mul_one]
  · simp [g, hg₀_deriv z hz]

/-- **Uniqueness of holomorphic logarithms on connected open sets.** If `g₁` and `g₂` are
analytic on a connected open set `Ω ⊆ ℂ`, satisfy `Complex.exp (g₁ z) = f z = Complex.exp (g₂ z)`
on `Ω`, and agree at a point `z₀ ∈ Ω`, then `g₁` and `g₂` agree throughout `Ω`. -/
theorem AnalyticOnNhd.eqOn_of_exp_eq_of_isConnected {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) {g₁ g₂ f : ℂ → ℂ} (hg₁ : AnalyticOnNhd ℂ g₁ Ω)
    (hg₂ : AnalyticOnNhd ℂ g₂ Ω) (h₁ : ∀ z ∈ Ω, Complex.exp (g₁ z) = f z)
    (h₂ : ∀ z ∈ Ω, Complex.exp (g₂ z) = f z) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω)
    (h0 : g₁ z₀ = g₂ z₀) : Set.EqOn g₁ g₂ Ω := by
  have hdiff_cont : ContinuousAt (fun z ↦ ‖g₁ z - g₂ z‖) z₀ :=
    ((hg₁ z₀ hz₀).continuousAt.sub (hg₂ z₀ hz₀).continuousAt).norm
  have hsmall : ∀ᶠ z in 𝓝 z₀, ‖g₁ z - g₂ z‖ < 2 * Real.pi :=
    hdiff_cont (Iio_mem_nhds (by simpa [h0] using Real.two_pi_pos))
  have hev_zero : (fun z ↦ g₁ z - g₂ z) =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [hΩo.mem_nhds hz₀, hsmall] with z hzΩ hlt
    have hexp : Complex.exp (g₁ z) = Complex.exp (g₂ z) := (h₁ z hzΩ).trans (h₂ z hzΩ).symm
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have hdiff : g₁ z - g₂ z = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      linear_combination hk
    by_cases hk0 : k = 0
    · simp [hdiff, hk0]
    · exfalso
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have hnorm : ‖g₁ z - g₂ z‖ = |(k : ℝ)| * (2 * Real.pi) := by
        simp [hdiff, Complex.norm_intCast, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_assoc]
      rw [hnorm] at hlt
      nlinarith [Real.pi_pos]
  have hzero : Set.EqOn (fun z ↦ g₁ z - g₂ z) 0 Ω :=
    (hg₁.sub hg₂).eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩc.isPreconnected hz₀ hev_zero
  intro z hz
  exact sub_eq_zero.mp (hzero hz)

/-! ### 2. Piecewise-C¹ path-integral evaluation and path independence -/

/-- Along a piecewise-`C¹` curve `γ` in `Ω` on which `f` is analytic and zero-free, the
logarithmic-derivative integrand `t ↦ deriv γ t * (deriv f (γ t) / f (γ t))` is
interval-integrable. -/
theorem intervalIntegrable_deriv_mul_logDeriv {Ω : Set ℂ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f Ω) (hf_ne : ∀ z ∈ Ω, f z ≠ 0) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hmap : Set.MapsTo γ (Set.uIcc a b) Ω) :
    IntervalIntegrable (fun t ↦ deriv γ t * (deriv f (γ t) / f (γ t)))
      MeasureTheory.volume a b := by
  simpa only [smul_eq_mul, logDeriv_apply] using
    TauCeti.Contour.intervalIntegrable_deriv_smul_logDeriv hγ
      (fun t ht ↦ hf (γ t) (hmap ht)) (fun t ht ↦ hf_ne (γ t) (hmap ht))

/-- **Fundamental theorem of calculus for holomorphic logarithms along piecewise-`C¹` curves.**
If `g` is analytic on an open set `Ω ⊆ ℂ` with `Complex.exp (g z) = f z` on `Ω`, then for every
piecewise-`C¹` curve `γ` mapping `Set.uIcc a b` into `Ω`,
`∫ t in a..b, deriv γ t * (deriv f (γ t) / f (γ t)) = g (γ b) - g (γ a)`. -/
theorem integral_deriv_mul_logDeriv_eq_sub_of_exp_eq {Ω : Set ℂ} (hΩo : IsOpen Ω)
    {f g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g Ω) (hexp : ∀ z ∈ Ω, Complex.exp (g z) = f z)
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (hmap : Set.MapsTo γ (Set.uIcc a b) Ω) :
    ∫ t in a..b, deriv γ t * (deriv f (γ t) / f (γ t)) = g (γ b) - g (γ a) := by
  obtain ⟨P, hPc, hPd⟩ := hγ.exists_countable_differentiableAt
  have hderiv_eq : ∀ z ∈ Ω, deriv g z = deriv f z / f z :=
    deriv_eq_logDeriv_of_exp_eq hΩo hg hexp
  have hint_g : IntervalIntegrable (fun t ↦ deriv γ t * deriv g (γ t)) volume a b := by
    simpa only [smul_eq_mul] using
      hγ.intervalIntegrable_deriv_smul_comp_of_mapsTo hg.deriv.continuousOn hmap
  have hftc : ∫ t in a..b, deriv γ t * deriv g (γ t) = g (γ b) - g (γ a) := by
    refine MeasureTheory.integral_eq_of_hasDerivAt_off_countable (fun t ↦ g (γ t))
      (fun t ↦ deriv γ t * deriv g (γ t)) hPc
      (hg.continuousOn.comp hγ.continuousOn hmap) (fun t ht ↦ ?_) hint_g
    have htu : t ∈ Set.uIcc a b := by
      rw [← Set.Icc_min_max]
      exact Set.Ioo_subset_Icc_self ht.1
    have hcomp := ((hg (γ t) (hmap htu)).differentiableAt.hasDerivAt).scomp t
      (hPd t ht).hasDerivAt
    simpa only [Function.comp_def, smul_eq_mul] using hcomp
  rw [← hftc]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [hderiv_eq (γ t) (hmap ht)]

/-- **Endpoint-integral representation of a holomorphic logarithm.** If `g` is analytic on an open
set `Ω ⊆ ℂ` with `Complex.exp (g z) = f z` on `Ω` and `γ` is a piecewise-`C¹` curve in `Ω` from
`z₀` to `z`, then `g z = g z₀ + ∫ t in a..b, deriv γ t * (deriv f (γ t) / f (γ t))`. -/
theorem eq_add_integral_logDeriv_of_exp_eq {Ω : Set ℂ} (hΩo : IsOpen Ω) {f g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g Ω) (hexp : ∀ z ∈ Ω, Complex.exp (g z) = f z)
    {z₀ z : ℂ} {γ : ℝ → ℂ} {a b : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (hmap : Set.MapsTo γ (Set.uIcc a b) Ω) (ha : γ a = z₀) (hb : γ b = z) :
    g z = g z₀ + ∫ t in a..b, deriv γ t * (deriv f (γ t) / f (γ t)) := by
  have hsub := integral_deriv_mul_logDeriv_eq_sub_of_exp_eq hΩo hg hexp hγ hmap
  rw [ha, hb] at hsub
  exact eq_add_of_sub_eq' hsub.symm

/-- **Simply connected existence together with piecewise-`C¹` contour representation.** On a
simply connected open set `Ω ⊆ ℂ`, a zero-free analytic function `f` with base value
`Complex.exp L₀ = f z₀` admits an analytic logarithm `g` computed along every piecewise-`C¹` path
in `Ω` starting at `z₀`. -/
theorem exists_analyticOnNhd_exp_eq_at_integral {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩs : IsSimplyConnected Ω) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω)
    (hf_ne : ∀ z ∈ Ω, f z ≠ 0) {z₀ L₀ : ℂ} (hz₀ : z₀ ∈ Ω)
    (hL₀ : Complex.exp L₀ = f z₀) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g Ω ∧ g z₀ = L₀ ∧ (∀ z ∈ Ω, Complex.exp (g z) = f z) ∧
      (∀ z ∈ Ω, deriv g z = deriv f z / f z) ∧
      ∀ {γ : ℝ → ℂ} {a b : ℝ}, TauCeti.IsPiecewiseC1On γ a b →
        Set.MapsTo γ (Set.uIcc a b) Ω → γ a = z₀ →
        g (γ b) = L₀ + ∫ t in a..b, deriv γ t * (deriv f (γ t) / f (γ t)) := by
  obtain ⟨g, hg_an, hg0, hg_exp, hg_deriv⟩ :=
    exists_analyticOnNhd_exp_eq_at hΩo hΩs hf hf_ne hz₀ hL₀
  refine ⟨g, hg_an, hg0, hg_exp, hg_deriv, fun {γ a b} hγ hmap ha ↦ ?_⟩
  rw [← hg0]
  exact eq_add_integral_logDeriv_of_exp_eq hΩo hg_an hg_exp hγ hmap ha rfl

/-- **Path independence of logarithmic-derivative integrals on simply connected domains.** Two
piecewise-`C¹` curves `γ₁` and `γ₂` in a simply connected open set `Ω ⊆ ℂ` sharing their initial
and terminal endpoints give the same integral of `f' / f` for any zero-free analytic `f`. -/
theorem integral_logDeriv_eq_of_endpoints {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩs : IsSimplyConnected Ω) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω)
    (hf_ne : ∀ z ∈ Ω, f z ≠ 0) {γ₁ γ₂ : ℝ → ℂ} {a₁ b₁ a₂ b₂ : ℝ}
    (hγ₁ : TauCeti.IsPiecewiseC1On γ₁ a₁ b₁) (hγ₂ : TauCeti.IsPiecewiseC1On γ₂ a₂ b₂)
    (hmap₁ : Set.MapsTo γ₁ (Set.uIcc a₁ b₁) Ω) (hmap₂ : Set.MapsTo γ₂ (Set.uIcc a₂ b₂) Ω)
    (ha : γ₁ a₁ = γ₂ a₂) (hb : γ₁ b₁ = γ₂ b₂) :
    ∫ t in a₁..b₁, deriv γ₁ t * (deriv f (γ₁ t) / f (γ₁ t)) =
      ∫ t in a₂..b₂, deriv γ₂ t * (deriv f (γ₂ t) / f (γ₂ t)) := by
  obtain ⟨g, hg_an, hexp, _⟩ :=
    exists_analyticOnNhd_exp_eq_of_isSimplyConnected hΩo hΩs hf hf_ne
  rw [integral_deriv_mul_logDeriv_eq_sub_of_exp_eq hΩo hg_an hexp hγ₁ hmap₁,
    integral_deriv_mul_logDeriv_eq_sub_of_exp_eq hΩo hg_an hexp hγ₂ hmap₂, ha, hb]

/-! ### 3. Non-vacuity and punctured-plane sharpness witnesses -/

/-- **Non-vacuity witness on the unit disk**: `z ↦ 1 + z` is zero-free and analytic on the simply
connected open ball `Metric.ball 0 1`, and its normalized holomorphic logarithm at `0` with value
`0` is uniquely `z ↦ Complex.log (1 + z)`. -/
theorem exists_analyticOnNhd_exp_eq_one_add_ball :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1) ∧ g 0 = 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp (g z) = 1 + z) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, g z = Complex.log (1 + z)) := by
  have hΩo : IsOpen (Metric.ball (0 : ℂ) 1) := Metric.isOpen_ball
  have hΩs : IsSimplyConnected (Metric.ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).isSimplyConnected (Metric.nonempty_ball.mpr zero_lt_one)
  have hf : AnalyticOnNhd ℂ (fun z : ℂ ↦ 1 + z) (Metric.ball (0 : ℂ) 1) :=
    analyticOnNhd_const.add analyticOnNhd_id
  have hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (1 + z).re := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hre_le : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    have hre_gt : -1 < z.re := by linarith [(abs_le.mp hre_le).1]
    simp only [add_re, one_re]; linarith
  have hslit : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + z ∈ Complex.slitPlane := fun z hz ↦
    Or.inl (hre z hz)
  have hf_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 : ℂ) + z ≠ 0 := fun z hz ↦
    Complex.slitPlane_ne_zero (hslit z hz)
  obtain ⟨g, hg_an, hg0, hg_exp, _⟩ := exists_analyticOnNhd_exp_eq_at hΩo hΩs hf hf_ne
    (z₀ := 0) (L₀ := 0) (Metric.mem_ball_self zero_lt_one) (by simp)
  have hlog_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ Complex.log (1 + z)) (Metric.ball (0 : ℂ) 1) :=
    fun z hz ↦ (hf z hz).clog (hslit z hz)
  have hlog_exp : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Complex.exp (Complex.log (1 + z)) = 1 + z :=
    fun z hz ↦ Complex.exp_log (hf_ne z hz)
  have hΩc : IsConnected (Metric.ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).isConnected (Metric.nonempty_ball.mpr zero_lt_one)
  have heq : Set.EqOn g (fun z ↦ Complex.log (1 + z)) (Metric.ball (0 : ℂ) 1) :=
    AnalyticOnNhd.eqOn_of_exp_eq_of_isConnected hΩo hΩc hg_an hlog_an hg_exp hlog_exp
      (Metric.mem_ball_self zero_lt_one) (by simp [hg0])
  exact ⟨g, hg_an, hg0, hg_exp, fun z hz ↦ heq hz⟩

/-- **Sharpness of simple connectivity**: there is no continuous (and hence no holomorphic)
branch of `log z` on the punctured plane `Set.univ \ {(0 : ℂ)}`. -/
theorem not_exists_continuousOn_exp_eq_id_compl_zero :
    ¬ ∃ g : ℂ → ℂ, ContinuousOn g (Set.univ \ {(0 : ℂ)}) ∧
      ∀ z ∈ Set.univ \ {(0 : ℂ)}, Complex.exp (g z) = z := by
  rintro ⟨g, hg_cont, hg_exp⟩
  have hmap : ∀ θ : ℝ, circleMap 0 1 θ ∈ Set.univ \ {(0 : ℂ)} := fun θ ↦
    ⟨Set.mem_univ _, circleMap_ne_center one_ne_zero⟩
  let h : ℝ → ℝ := fun θ ↦ ((g (circleMap 0 1 θ) - Complex.I * θ) /
    (2 * Real.pi * Complex.I)).re
  have hc : Continuous h := by
    have hg_comp : Continuous (fun θ : ℝ ↦ g (circleMap 0 1 θ)) :=
      hg_cont.comp_continuous (continuous_circleMap 0 1) hmap
    exact Complex.continuous_re.comp
      ((hg_comp.sub (continuous_const.mul Complex.continuous_ofReal)).div_const _)
  have hint : ∀ θ : ℝ, ∃ k : ℤ, h θ = (k : ℝ) := fun θ ↦ by
    have hexp : Complex.exp (g (circleMap 0 1 θ)) =
        Complex.exp (Complex.I * θ) := by
      rw [hg_exp _ (hmap θ), circleMap_zero, Complex.ofReal_one, one_mul, mul_comm]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have hdiv : (g (circleMap 0 1 θ) - Complex.I * θ) /
        (2 * Real.pi * Complex.I) = (k : ℂ) := by
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      exact (div_eq_iff h2piI).mpr (by linear_combination hk)
    exact ⟨k, by simp [h, hdiv]⟩
  have hconst : h (2 * Real.pi) = h 0 := by
    by_contra hne
    have hval : ∃ k : ℤ, (h 0 < (k : ℝ) + 1 / 2 ∧ (k : ℝ) + 1 / 2 < h (2 * Real.pi)) ∨
        (h (2 * Real.pi) < (k : ℝ) + 1 / 2 ∧ (k : ℝ) + 1 / 2 < h 0) := by
      obtain ⟨k₀, hk₀⟩ := hint 0
      obtain ⟨k₁, hk₁⟩ := hint (2 * Real.pi)
      rcases lt_trichotomy k₀ k₁ with hlt | heq | hgt
      · refine ⟨k₀, Or.inl ⟨by linarith, ?_⟩⟩
        have hk' : (k₀ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hlt
        linarith
      · exact absurd (hk₁.trans (by rw [← heq, ← hk₀])) hne
      · refine ⟨k₁, Or.inr ⟨by linarith, ?_⟩⟩
        have hk' : (k₁ : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast hgt
        linarith
    obtain ⟨k, hmid | hmid⟩ := hval
    · obtain ⟨θ, _, hθ⟩ :=
        intermediate_value_Icc Real.two_pi_pos.le hc.continuousOn ⟨hmid.1.le, hmid.2.le⟩
      obtain ⟨m, hm⟩ := hint θ
      rw [hθ] at hm
      have h1 : ((m : ℤ) : ℝ) - (k : ℝ) = 1 / 2 := by linarith
      have h2 : ((m - k : ℤ) : ℝ) = 1 / 2 := by push_cast; exact h1
      have : (2 : ℝ) * ((m - k : ℤ) : ℝ) = 1 := by linarith
      have : (2 * (m - k) : ℤ) = 1 := by exact_mod_cast this
      omega
    · obtain ⟨θ, _, hθ⟩ :=
        intermediate_value_Icc' Real.two_pi_pos.le hc.continuousOn ⟨hmid.1.le, hmid.2.le⟩
      obtain ⟨m, hm⟩ := hint θ
      rw [hθ] at hm
      have h1 : ((m : ℤ) : ℝ) - (k : ℝ) = 1 / 2 := by linarith
      have h2 : ((m - k : ℤ) : ℝ) = 1 / 2 := by push_cast; exact h1
      have : (2 : ℝ) * ((m - k : ℤ) : ℝ) = 1 := by linarith
      have : (2 * (m - k) : ℤ) = 1 := by exact_mod_cast this
      omega
  have hdiff_val : h (2 * Real.pi) - h 0 = -1 := by
    have hcirc : circleMap 0 1 (2 * Real.pi) = circleMap 0 1 0 := by
      simp [circleMap, Complex.exp_two_pi_mul_I]
    simp only [h, hcirc]
    have hsub : (g (circleMap 0 1 0) - Complex.I * ((2 * Real.pi : ℝ) : ℂ)) /
        (2 * Real.pi * Complex.I) -
        (g (circleMap 0 1 0) - Complex.I * ((0 : ℝ) : ℂ)) /
        (2 * Real.pi * Complex.I) = -1 := by
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      field_simp [h2piI]
      push_cast; ring
    rw [← Complex.sub_re, hsub]
    simp
  linarith

/-- **Closed-loop obstruction on the punctured plane**: around the unit circle `circleMap 0 1`,
the logarithmic-derivative integral of `id` equals `2 * π * I ≠ 0`. -/
theorem integral_logDeriv_id_circleMap_ne_zero :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv (circleMap 0 1) θ *
        (deriv (fun z : ℂ ↦ z) (circleMap 0 1 θ) / circleMap 0 1 θ)) =
      2 * Real.pi * Complex.I ∧
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv (circleMap 0 1) θ *
        (deriv (fun z : ℂ ↦ z) (circleMap 0 1 θ) / circleMap 0 1 θ)) ≠ 0 := by
  have hint : ∀ θ : ℝ,
      deriv (circleMap 0 1) θ *
        (deriv (fun z : ℂ ↦ z) (circleMap 0 1 θ) / circleMap 0 1 θ) =
        Complex.I := fun θ ↦ by
    have hne : circleMap 0 1 θ ≠ 0 := circleMap_ne_center one_ne_zero
    rw [deriv_id'', deriv_circleMap]
    dsimp only
    field_simp [hne]
  have hval : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv (circleMap 0 1) θ *
        (deriv (fun z : ℂ ↦ z) (circleMap 0 1 θ) / circleMap 0 1 θ)) =
      2 * Real.pi * Complex.I := by
    simp_rw [hint]
    rw [intervalIntegral.integral_const, Complex.real_smul]
    push_cast; ring
  refine ⟨hval, ?_⟩
  rw [hval]
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

end Complex
