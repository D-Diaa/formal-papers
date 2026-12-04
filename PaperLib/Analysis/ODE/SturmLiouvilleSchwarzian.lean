module

public import PaperLib.Analysis.ODE.LinearScalar
public import PaperLib.Analysis.ODE.Wronskian
public import PaperLib.Dynamics.Interval.Schwarzian
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Complex.Conformal.Schwarzian

import PaperLib.Analysis.ODE.Schwarzian
import PaperLib.Analysis.ODE.Sturm
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sturm–Liouville Equations, Normal Form, and Schwarzian Invariance

Develops the relationship between second-order linear ordinary differential equations
`ψ'' + p ψ' + q ψ = 0`, the Liouville normal-form transformation `ψ = u v`, the
Sturm–Liouville Schwarzian invariant `-(1/2) p^2 + 2 q - p'`, and real and complex
Schwarzian–Möbius invariance characterizations, under standard Lean axioms.

## Main declarations

* Sturm–Liouville Schwarzian invariant: `ODE.sturmLiouvilleSchwarzian`,
  `ODE.sturmLiouvilleSchwarzian_def`, `ODE.sturmLiouvilleSchwarzian_apply`,
  `ODE.sturmLiouvilleSchwarzian_zero_left`.
* Sturm–Liouville Schwarzian reconstruction: `ODE.schwarzian_div_of_sturmLiouville`,
  `ODE.schwarzian_div_of_isSecondOrderLinearSolOn`,
  `ODE.tauCeti_schwarzian_div_of_sturmLiouville`, `ODE.schwarzian_div_of_schrodinger`,
  `ODE.scalarWronskian_ne_zero_of_linearIndependent_isSecondOrderLinearSolOn`,
  `ODE.schwarzian_div_of_linearIndependent`,
  `ODE.schwarzian_div_of_linearIndependent_schrodinger`.
* Liouville normal form transformation: `ODE.sturmLiouville_gauge_identity`,
  `ODE.liouvilleGaugeFactor`, `ODE.liouvilleGaugeFactor_def`,
  `ODE.liouvilleGaugeFactor_apply`, `ODE.liouvilleGaugeFactor_pos`,
  `ODE.liouvilleGaugeFactor_ne_zero`, `ODE.hasDerivAt_liouvilleGaugeFactor`,
  `ODE.sturmLiouville_normalForm_iff_real`, `ODE.sturmLiouville_normalForm_ratio_iff_real`.
* Schwarzian–Möbius invariance characterizations: `ODE.schwarzian_eq_iff_moebius_real`,
  `ODE.schwarzian_eq_iff_moebius_complex_nhds`, `ODE.schwarzian_eq_iff_moebius_complex`.
-/

public section

namespace ODE

open Filter Metric Set Topology

/-! ### 0. Calculus and Hill–Wronskian helpers -/

private lemma contDiffAt_deriv_of_succ {𝕜 : Type*} [NontriviallyNormedField 𝕜] {m : ℕ}
    {f : 𝕜 → 𝕜} {x : 𝕜} (hf : ContDiffAt 𝕜 (m + 1) f x) : ContDiffAt 𝕜 m (deriv f) x := by
  obtain ⟨f', ⟨u, hu, hff'⟩, hf'⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hf
  exact (((ContinuousLinearMap.apply 𝕜 𝕜 (1 : 𝕜)).contDiff.contDiffAt).comp x hf'
    ).congr_of_eventuallyEq (eventually_of_mem hu fun τ hτ ↦ (hff' τ hτ).hasDerivAt.deriv)

private lemma contDiffAt_iteratedDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜] {r m : ℕ}
    {f : 𝕜 → 𝕜} {x : 𝕜} (hf : ContDiffAt 𝕜 (r + m : ℕ) f x) :
    ContDiffAt 𝕜 r (iteratedDeriv m f) x := by
  induction m generalizing f with
  | zero => simpa only [iteratedDeriv_zero, add_zero] using hf
  | succ m ih =>
    rw [iteratedDeriv_succ']
    have hf' : ContDiffAt 𝕜 (r + m : ℕ) (deriv f) x := by
      refine contDiffAt_deriv_of_succ (m := r + m) ?_
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hf
    exact ih hf'

private lemma differentiableAt_iteratedDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n m : ℕ}
    {f : 𝕜 → 𝕜} {x : 𝕜} (hf : ContDiffAt 𝕜 n f x) (hmn : m < n) :
    DifferentiableAt 𝕜 (iteratedDeriv m f) x := by
  have hle : ((1 + m : ℕ) : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by
    exact_mod_cast (show 1 + m ≤ n by omega)
  exact (contDiffAt_iteratedDeriv (hf.of_le hle)).differentiableAt one_ne_zero

private lemma contDiffAt_succ_of_hasDerivAt {n : ℕ} {v v' : ℝ → ℝ} {t : ℝ}
    (hv : ∀ᶠ τ in 𝓝 t, HasDerivAt v (v' τ) τ) (hv' : ContDiffAt ℝ n v' t) :
    ContDiffAt ℝ (n + 1) v t := by
  rcases eventually_iff_exists_mem.mp hv with ⟨u, hu, hvu⟩
  exact contDiffAt_succ_iff_hasFDerivAt.mpr
    ⟨fun τ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (v' τ),
      ⟨u, hu, fun τ hτ ↦ (hvu τ hτ).hasFDerivAt⟩,
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).contDiff.contDiffAt).comp t hv'⟩

/-! ### 1. Sturm–Liouville Schwarzian invariant -/

/-- The **Sturm–Liouville Schwarzian invariant**
`-(1 / 2) * p(x)^2 + 2 * q(x) - p'(x)` reconstructed by the Schwarzian derivative of a ratio
of two linearly independent solutions to `ψ'' + p ψ' + q ψ = 0`. -/
noncomputable def sturmLiouvilleSchwarzian {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (p q : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  -(1 / 2 : 𝕜) * p x ^ 2 + 2 * q x - deriv p x

/-- Function-level unfolding of `sturmLiouvilleSchwarzian`. -/
theorem sturmLiouvilleSchwarzian_def {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (p q : 𝕜 → 𝕜) :
    sturmLiouvilleSchwarzian p q = fun x ↦ -(1 / 2 : 𝕜) * p x ^ 2 + 2 * q x - deriv p x := by
  rfl

/-- Pointwise evaluation of `sturmLiouvilleSchwarzian`. -/
@[simp, grind =]
theorem sturmLiouvilleSchwarzian_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (p q : 𝕜 → 𝕜) (x : 𝕜) :
    sturmLiouvilleSchwarzian p q x = -(1 / 2 : 𝕜) * p x ^ 2 + 2 * q x - deriv p x := by
  rfl

/-- For the Schrödinger equation (`p = 0`), the Sturm–Liouville Schwarzian expression reduces to
`2 * q(x)`. -/
theorem sturmLiouvilleSchwarzian_zero_left {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (q : 𝕜 → 𝕜) (x : 𝕜) :
    sturmLiouvilleSchwarzian 0 q x = 2 * q x := by
  simp [sturmLiouvilleSchwarzian_apply]

/-! ### 2. Sturm–Liouville Schwarzian reconstruction -/

/-- If `ψ₁, ψ₂` are `C²` solutions of the Sturm–Liouville equation `ψ'' + p ψ' + q ψ = 0` in a
neighborhood of `x` with nonvanishing Wronskian and `ψ₂ x ≠ 0`, then the Schwarzian derivative of
the ratio `ψ₁ / ψ₂` at `x` equals `sturmLiouvilleSchwarzian p q x`. -/
theorem schwarzian_div_of_sturmLiouville {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {p q ψ₁ ψ₂ : 𝕜 → 𝕜} {x : 𝕜}
    (hψ₁_diff : ContDiffAt 𝕜 2 ψ₁ x) (hψ₂_diff : ContDiffAt 𝕜 2 ψ₂ x)
    (hp : DifferentiableAt 𝕜 p x)
    (hψ₁_sol : ∀ᶠ t in nhds x, iteratedDeriv 2 ψ₁ t + p t * deriv ψ₁ t + q t * ψ₁ t = 0)
    (hψ₂_sol : ∀ᶠ t in nhds x, iteratedDeriv 2 ψ₂ t + p t * deriv ψ₂ t + q t * ψ₂ t = 0)
    (hψ₂_ne : ψ₂ x ≠ 0)
    (hW : TauCeti.scalarWronskian ψ₁ (deriv ψ₁) ψ₂ (deriv ψ₂) x ≠ 0) :
    Dynamics.schwarzian (fun t ↦ ψ₁ t / ψ₂ t) x = sturmLiouvilleSchwarzian p q x := by
  let f : 𝕜 → 𝕜 := fun t ↦ ψ₁ t / ψ₂ t
  let W : 𝕜 → 𝕜 := fun t ↦ ψ₁ t * deriv ψ₂ t - deriv ψ₁ t * ψ₂ t
  have hψ₂_0 : DifferentiableAt 𝕜 ψ₂ x := hψ₂_diff.differentiableAt (by simp)
  have hψ₂_1 : DifferentiableAt 𝕜 (deriv ψ₂) x := by
    simpa only [iteratedDeriv_one] using
      differentiableAt_iteratedDeriv hψ₂_diff (by omega : 1 < 2)
  have hW_ne : W x ≠ 0 := by simpa only [W, TauCeti.scalarWronskian_apply] using hW
  have hW_sol_ev : ∀ᶠ t in nhds x, DifferentiableAt 𝕜 ψ₁ t ∧ DifferentiableAt 𝕜 ψ₂ t ∧
      DifferentiableAt 𝕜 (deriv ψ₁) t ∧ DifferentiableAt 𝕜 (deriv ψ₂) t ∧
      iteratedDeriv 2 ψ₁ t + p t * deriv ψ₁ t + q t * ψ₁ t = 0 ∧
      iteratedDeriv 2 ψ₂ t + p t * deriv ψ₂ t + q t * ψ₂ t = 0 ∧
      ψ₂ t ≠ 0 := by
    filter_upwards [hψ₁_diff.eventually (by simp), hψ₂_diff.eventually (by simp),
      hψ₁_sol, hψ₂_sol, hψ₂_0.continuousAt.eventually_ne hψ₂_ne] with t ht₁ ht₂ h1 h2 ht2ne
    refine ⟨ht₁.differentiableAt (by simp), ht₂.differentiableAt (by simp), ?_, ?_, h1, h2, ht2ne⟩
    · simpa only [iteratedDeriv_one] using differentiableAt_iteratedDeriv ht₁ (by omega : 1 < 2)
    · simpa only [iteratedDeriv_one] using differentiableAt_iteratedDeriv ht₂ (by omega : 1 < 2)
  have hf'_ev : deriv f =ᶠ[𝓝 x] fun t ↦ -W t / ψ₂ t ^ 2 := by
    filter_upwards [hW_sol_ev] with t ⟨ht₁, ht₂, _, _, _, _, ht2ne⟩
    have hd : deriv f t = (deriv ψ₁ t * ψ₂ t - ψ₁ t * deriv ψ₂ t) / ψ₂ t ^ 2 :=
      (ht₁.hasDerivAt.div ht₂.hasDerivAt ht2ne).deriv
    rw [hd]
    simp only [W]
    ring
  have hf'_ne : deriv f x ≠ 0 := by
    rw [hf'_ev.eq_of_nhds]
    exact div_ne_zero (neg_ne_zero.mpr hW_ne) (pow_ne_zero 2 hψ₂_ne)
  have hW_deriv_ev : ∀ᶠ t in nhds x, HasDerivAt W (-p t * W t) t := by
    filter_upwards [hW_sol_ev] with t ⟨h1, h2, h1', h2', hsol1, hsol2, _⟩
    have hd := (h1.hasDerivAt.mul h2'.hasDerivAt).sub (h1'.hasDerivAt.mul h2.hasDerivAt)
    refine hd.congr_deriv ?_
    rw [iteratedDeriv_succ, iteratedDeriv_one] at hsol1 hsol2
    simp only [W]
    linear_combination ψ₁ t * hsol2 - ψ₂ t * hsol1
  have hW_hasDeriv : HasDerivAt W (-p x * W x) x := hW_deriv_ev.self_of_nhds
  have hf''_ev : deriv (deriv f) =ᶠ[𝓝 x]
      fun t ↦ W t * (p t * ψ₂ t + 2 * deriv ψ₂ t) / ψ₂ t ^ 3 := by
    refine hf'_ev.deriv.trans ?_
    filter_upwards [hW_deriv_ev, hW_sol_ev] with t hWd ⟨_, h2, _, _, _, _, ht2ne⟩
    have hsq : HasDerivAt (fun s ↦ ψ₂ s ^ 2) (2 * ψ₂ t * deriv ψ₂ t) t := by
      simpa [mul_comm, mul_assoc] using h2.hasDerivAt.fun_pow 2
    have hd : deriv (fun t ↦ -W t / ψ₂ t ^ 2) t =
        (-(-p t * W t) * ψ₂ t ^ 2 - -W t * (2 * ψ₂ t * deriv ψ₂ t)) / (ψ₂ t ^ 2) ^ 2 :=
      (hWd.neg.div hsq (pow_ne_zero 2 ht2ne)).deriv
    rw [hd]
    field_simp [ht2ne]
    ring
  have hd1 : DifferentiableAt 𝕜 (deriv f) x := by
    have h := hW_hasDeriv.differentiableAt.neg.div (hψ₂_0.pow 2) (pow_ne_zero 2 hψ₂_ne)
    exact h.congr_of_eventuallyEq hf'_ev
  have hd2 : DifferentiableAt 𝕜 (deriv (deriv f)) x := by
    have h := (hW_hasDeriv.differentiableAt.mul
      ((hp.mul hψ₂_0).add (hψ₂_1.const_mul 2))).div (hψ₂_0.pow 3) (pow_ne_zero 3 hψ₂_ne)
    exact h.congr_of_eventuallyEq hf''_ev
  have hW_ev_ne : ∀ᶠ t in 𝓝 x, W t ≠ 0 := hW_hasDeriv.continuousAt.eventually_ne hW_ne
  have hquot_ev : (fun t ↦ deriv (deriv f) t / deriv f t) =ᶠ[𝓝 x]
      fun t ↦ -p t - 2 * (deriv ψ₂ t / ψ₂ t) := by
    filter_upwards [hf'_ev, hf''_ev, hW_ev_ne, hW_sol_ev] with t h1 h2 hWne ⟨_, _, _, _, _, _, h2ne⟩
    rw [h1, h2]
    field_simp [hWne, h2ne]
    ring
  rw [← curveSchwarzian_self_eq, curveSchwarzian_eq_preSchwarzian hd1 hd2 hf'_ne,
    hquot_ev.deriv_eq, hquot_ev.eq_of_nhds]
  have hqd := hp.hasDerivAt.neg.sub ((hψ₂_1.hasDerivAt.div hψ₂_0.hasDerivAt hψ₂_ne).const_mul 2)
  have hqd_eq : deriv (fun t ↦ -p t - 2 * (deriv ψ₂ t / ψ₂ t)) x =
      -deriv p x - 2 * ((deriv (deriv ψ₂) x * ψ₂ x - deriv ψ₂ x * deriv ψ₂ x) / ψ₂ x ^ 2) :=
    hqd.deriv
  have hψ₂_eq : deriv (deriv ψ₂) x = -p x * deriv ψ₂ x - q x * ψ₂ x := by
    have h := hψ₂_sol.self_of_nhds
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h
    linear_combination h
  rw [hqd_eq, hψ₂_eq, sturmLiouvilleSchwarzian_apply]
  have h2 : (2 : 𝕜) ≠ 0 := by norm_num
  field_simp [hψ₂_ne, h2]
  ring

/-- `IsSecondOrderLinearSolOn` wrapper for `schwarzian_div_of_sturmLiouville`. -/
theorem schwarzian_div_of_isSecondOrderLinearSolOn {p q ψ₁ ψ₂ : ℝ → ℝ} {S : Set ℝ} {x : ℝ}
    (hS : IsOpen S) (hx : x ∈ S)
    (hψ₁ : IsSecondOrderLinearSolOn 1 p q 0 S ψ₁)
    (hψ₂ : IsSecondOrderLinearSolOn 1 p q 0 S ψ₂)
    (hp : DifferentiableAt ℝ p x)
    (hψ₂_ne : ψ₂ x ≠ 0)
    (hW : TauCeti.scalarWronskian ψ₁ (deriv ψ₁) ψ₂ (deriv ψ₂) x ≠ 0) :
    Dynamics.schwarzian (fun t ↦ ψ₁ t / ψ₂ t) x = sturmLiouvilleSchwarzian p q x := by
  rw [isSecondOrderLinearSolOn_iff] at hψ₁ hψ₂
  have hψ₁_sol : ∀ᶠ t in nhds x, iteratedDeriv 2 ψ₁ t + p t * deriv ψ₁ t + q t * ψ₁ t = 0 := by
    filter_upwards [hS.mem_nhds hx] with t ht
    simpa [secondOrderLinearOp_apply] using hψ₁.2 t ht
  have hψ₂_sol : ∀ᶠ t in nhds x, iteratedDeriv 2 ψ₂ t + p t * deriv ψ₂ t + q t * ψ₂ t = 0 := by
    filter_upwards [hS.mem_nhds hx] with t ht
    simpa [secondOrderLinearOp_apply] using hψ₂.2 t ht
  exact schwarzian_div_of_sturmLiouville (hψ₁.1 x hx) (hψ₂.1 x hx) hp
    hψ₁_sol hψ₂_sol hψ₂_ne hW

/-- Complex `TauCeti.schwarzian` specialization of `schwarzian_div_of_sturmLiouville`. -/
theorem tauCeti_schwarzian_div_of_sturmLiouville {p q ψ₁ ψ₂ : ℂ → ℂ} {z : ℂ}
    (hψ₁_diff : ContDiffAt ℂ 2 ψ₁ z) (hψ₂_diff : ContDiffAt ℂ 2 ψ₂ z)
    (hp : DifferentiableAt ℂ p z)
    (hψ₁_sol : ∀ᶠ t in nhds z, iteratedDeriv 2 ψ₁ t + p t * deriv ψ₁ t + q t * ψ₁ t = 0)
    (hψ₂_sol : ∀ᶠ t in nhds z, iteratedDeriv 2 ψ₂ t + p t * deriv ψ₂ t + q t * ψ₂ t = 0)
    (hψ₂_ne : ψ₂ z ≠ 0)
    (hW : TauCeti.scalarWronskian ψ₁ (deriv ψ₁) ψ₂ (deriv ψ₂) z ≠ 0) :
    TauCeti.schwarzian (fun t ↦ ψ₁ t / ψ₂ t) z = sturmLiouvilleSchwarzian p q z := by
  rw [← Dynamics.schwarzian_complex_eq]
  exact schwarzian_div_of_sturmLiouville hψ₁_diff hψ₂_diff hp hψ₁_sol hψ₂_sol hψ₂_ne hW

/-- Schrödinger potential specialization (`p = 0`): the Schwarzian derivative of the ratio of two
independent solutions of `ψ'' + q ψ = 0` reconstructs `2 * q(x)`. -/
theorem schwarzian_div_of_schrodinger {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {q ψ₁ ψ₂ : 𝕜 → 𝕜} {x : 𝕜}
    (hψ₁_diff : ContDiffAt 𝕜 2 ψ₁ x) (hψ₂_diff : ContDiffAt 𝕜 2 ψ₂ x)
    (hψ₁_sol : ∀ᶠ t in nhds x, iteratedDeriv 2 ψ₁ t + q t * ψ₁ t = 0)
    (hψ₂_sol : ∀ᶠ t in nhds x, iteratedDeriv 2 ψ₂ t + q t * ψ₂ t = 0)
    (hψ₂_ne : ψ₂ x ≠ 0)
    (hW : TauCeti.scalarWronskian ψ₁ (deriv ψ₁) ψ₂ (deriv ψ₂) x ≠ 0) :
    Dynamics.schwarzian (fun t ↦ ψ₁ t / ψ₂ t) x = 2 * q x := by
  have h1 : ∀ᶠ t in nhds x, iteratedDeriv 2 ψ₁ t + (0 : 𝕜 → 𝕜) t * deriv ψ₁ t + q t * ψ₁ t = 0 :=
    hψ₁_sol.mono fun t ht ↦ by simpa using ht
  have h2 : ∀ᶠ t in nhds x, iteratedDeriv 2 ψ₂ t + (0 : 𝕜 → 𝕜) t * deriv ψ₂ t + q t * ψ₂ t = 0 :=
    hψ₂_sol.mono fun t ht ↦ by simpa using ht
  have h := schwarzian_div_of_sturmLiouville hψ₁_diff hψ₂_diff (differentiableAt_const (0 : 𝕜))
    h1 h2 hψ₂_ne hW
  change Dynamics.schwarzian (fun t ↦ ψ₁ t / ψ₂ t) x = sturmLiouvilleSchwarzian 0 q x at h
  rw [sturmLiouvilleSchwarzian_zero_left] at h
  exact h

private lemma eq_zero_of_isSecondOrderLinearSolOn {p q ψ : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hSc : IsConnected S) (hp : ContinuousOn p S) (hq : ContinuousOn q S)
    (hψ : IsSecondOrderLinearSolOn 1 p q 0 S ψ) {x₀ : ℝ} (hx₀ : x₀ ∈ S)
    (hψ₀ : ψ x₀ = 0) (hψ'₀ : deriv ψ x₀ = 0) :
    ∀ x ∈ S, ψ x = 0 := by
  intro x hx
  let a : ℝ := min x₀ x
  let b : ℝ := max x₀ x
  have hord : S.OrdConnected := hSc.isPreconnected.ordConnected
  have habS : Icc a b ⊆ S := hord.uIcc_subset hx₀ hx
  have hx₀_Icc : x₀ ∈ Icc a b := ⟨min_le_left x₀ x, le_max_left x₀ x⟩
  have hx_Icc : x ∈ Icc a b := ⟨min_le_right x₀ x, le_max_right x₀ x⟩
  have haS : a ∈ S := habS ⟨le_rfl, min_le_max⟩
  let μ : ℝ → ℝ := fun t ↦ Real.exp (∫ s in a..t, p s)
  have hμ_deriv : ∀ t ∈ S, HasDerivAt μ (p t * μ t) t := by
    intro t ht
    have hint : IntervalIntegrable p MeasureTheory.volume a t :=
      (hp.mono (hord.uIcc_subset haS ht)).intervalIntegrable
    have hI_deriv := intervalIntegral.integral_hasDerivAt_right hint
      (hp.stronglyMeasurableAtFilter hS t ht) (hp.continuousAt (hS.mem_nhds ht))
    refine hI_deriv.exp.congr_deriv ?_
    change Real.exp (∫ s in a..t, p s) * p t = p t * μ t
    ring
  have hμ_cont : ContinuousOn μ (Icc a b) := fun t ht ↦
    (hμ_deriv t (habS ht)).continuousAt.continuousWithinAt
  have hsl : IsSturmLiouvilleSolOn μ (fun t ↦ μ t * q t) ψ (fun t ↦ μ t * deriv ψ t)
      (Icc a b) := by
    rw [isSturmLiouvilleSolOn_iff]
    intro t ht
    have htS : t ∈ S := habS ht
    have hψ_at : ContDiffAt ℝ 2 ψ t := hψ.1 t htS
    have hψ0 : DifferentiableAt ℝ ψ t := hψ_at.differentiableAt (by simp)
    have hψ1 : DifferentiableAt ℝ (deriv ψ) t := by
      simpa only [iteratedDeriv_one] using differentiableAt_iteratedDeriv hψ_at (by omega : 1 < 2)
    have hμ_pos : 0 < μ t := Real.exp_pos _
    refine ⟨hμ_pos, ?_, ?_⟩
    · rw [mul_div_cancel_left₀ (deriv ψ t) hμ_pos.ne']
      exact hψ0.hasDerivAt.hasDerivWithinAt
    · have hmul : HasDerivAt (fun τ ↦ μ τ * deriv ψ τ)
          ((p t * μ t) * deriv ψ t + μ t * deriv (deriv ψ) t) t :=
        (hμ_deriv t htS).mul hψ1.hasDerivAt
      have hode : iteratedDeriv 2 ψ t + p t * deriv ψ t + q t * ψ t = 0 := by
        simpa [secondOrderLinearOp_apply] using hψ.2 t htS
      rw [iteratedDeriv_succ, iteratedDeriv_one] at hode
      have heq : (p t * μ t) * deriv ψ t + μ t * deriv (deriv ψ) t = -(μ t * q t * ψ t) := by
        linear_combination μ t * hode
      rw [← heq]
      exact hmul.hasDerivWithinAt
  exact (eq_zero_on_Icc_of_isSturmLiouvilleSolOn hμ_cont (hμ_cont.mul (hq.mono habS))
    hsl hx₀_Icc hψ₀ (by simp [hψ'₀]) x hx_Icc).1

private lemma isSecondOrderLinearSolOn_comb {p q ψ₁ ψ₂ : ℝ → ℝ} {S : Set ℝ}
    (hψ₁ : IsSecondOrderLinearSolOn 1 p q 0 S ψ₁)
    (hψ₂ : IsSecondOrderLinearSolOn 1 p q 0 S ψ₂) (c₁ c₂ : ℝ) :
    IsSecondOrderLinearSolOn 1 p q 0 S (fun t ↦ c₁ * ψ₁ t + c₂ * ψ₂ t) := by
  have h1 := (isSecondOrderLinearSolOn_iff_nthOrder ..).mp hψ₁
  have h2 := (isSecondOrderLinearSolOn_iff_nthOrder ..).mp hψ₂
  have hcomb := (h1.smul c₁).add (h2.smul c₂)
  have hzero : c₁ • (0 : ℝ → ℝ) + c₂ • (0 : ℝ → ℝ) = 0 := by simp
  have hfn : c₁ • ψ₁ + c₂ • ψ₂ = fun t ↦ c₁ * ψ₁ t + c₂ * ψ₂ t := rfl
  rw [hzero, hfn] at hcomb
  exact (isSecondOrderLinearSolOn_iff_nthOrder ..).mpr hcomb

/-- Two `ℝ`-linearly independent solutions `ψ₁, ψ₂` of `ψ'' + p ψ' + q ψ = 0` on an open
connected interval `S ⊆ ℝ` with continuous coefficients have nonvanishing Wronskian everywhere on
`S`. -/
theorem scalarWronskian_ne_zero_of_linearIndependent_isSecondOrderLinearSolOn
    {p q ψ₁ ψ₂ : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S) (hSc : IsConnected S)
    (hp : ContinuousOn p S) (hq : ContinuousOn q S)
    (hψ₁ : IsSecondOrderLinearSolOn 1 p q 0 S ψ₁)
    (hψ₂ : IsSecondOrderLinearSolOn 1 p q 0 S ψ₂)
    (hli : LinearIndependent ℝ (fun i : Fin 2 ↦ Set.domRestrict S (![ψ₁, ψ₂] i))) :
    ∀ x ∈ S, TauCeti.scalarWronskian ψ₁ (deriv ψ₁) ψ₂ (deriv ψ₂) x ≠ 0 := by
  have hli_zero : ∀ c₁ c₂ : ℝ, (∀ t ∈ S, c₁ * ψ₁ t + c₂ * ψ₂ t = 0) → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ hcomb
    have hsum : (∑ i : Fin 2, ![c₁, c₂] i • Set.domRestrict S (![ψ₁, ψ₂] i)) = 0 := by
      ext ⟨t, ht⟩
      simp [Fin.sum_univ_two, hcomb t ht]
    have hg := Fintype.linearIndependent_iff.mp hli ![c₁, c₂] hsum
    exact ⟨by simpa using hg 0, by simpa using hg 1⟩
  intro x₀ hx₀ hW₀
  rw [TauCeti.scalarWronskian_apply] at hW₀
  have hcoeff : ∃ c₁ c₂ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧
      c₁ * ψ₁ x₀ + c₂ * ψ₂ x₀ = 0 ∧ c₁ * deriv ψ₁ x₀ + c₂ * deriv ψ₂ x₀ = 0 := by
    by_cases hd : deriv ψ₁ x₀ = 0 ∧ deriv ψ₂ x₀ = 0
    · by_cases hv : ψ₁ x₀ = 0 ∧ ψ₂ x₀ = 0
      · have hψ₁_zero := eq_zero_of_isSecondOrderLinearSolOn hS hSc hp hq hψ₁ hx₀ hv.1 hd.1
        have hc10 := hli_zero 1 0 (fun t ht ↦ by simp [hψ₁_zero t ht])
        exact False.elim (one_ne_zero hc10.1)
      · refine ⟨ψ₂ x₀, -ψ₁ x₀, ?_, by ring, by simp [hd.1, hd.2]⟩
        by_contra h0
        push Not at h0
        exact hv ⟨neg_eq_zero.mp h0.2, h0.1⟩
    · refine ⟨deriv ψ₂ x₀, -deriv ψ₁ x₀, ?_, by linear_combination hW₀, by ring⟩
      by_contra h0
      push Not at h0
      exact hd ⟨neg_eq_zero.mp h0.2, h0.1⟩
  obtain ⟨c₁, c₂, hne, hval₀, hder₀⟩ := hcoeff
  let ψ : ℝ → ℝ := fun t ↦ c₁ * ψ₁ t + c₂ * ψ₂ t
  have hψ_sol : IsSecondOrderLinearSolOn 1 p q 0 S ψ :=
    isSecondOrderLinearSolOn_comb hψ₁ hψ₂ c₁ c₂
  have hψ'_x₀ : deriv ψ x₀ = 0 := by
    have h1 : DifferentiableAt ℝ ψ₁ x₀ := (hψ₁.1 x₀ hx₀).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ ψ₂ x₀ := (hψ₂.1 x₀ hx₀).differentiableAt (by simp)
    have hd := ((h1.hasDerivAt.const_mul c₁).add (h2.hasDerivAt.const_mul c₂)).deriv
    change deriv ψ x₀ = c₁ * deriv ψ₁ x₀ + c₂ * deriv ψ₂ x₀ at hd
    rw [hd, hder₀]
  have hψ_zero : ∀ t ∈ S, ψ t = 0 :=
    eq_zero_of_isSecondOrderLinearSolOn hS hSc hp hq hψ_sol hx₀ hval₀ hψ'_x₀
  obtain ⟨hc₁, hc₂⟩ := hli_zero c₁ c₂ hψ_zero
  rcases hne with h1 | h2
  · exact h1 hc₁
  · exact h2 hc₂

/-- Schwarzian derivative of the ratio `ψ₁ / ψ₂` of two `ℝ`-linearly independent solutions of
`ψ'' + p ψ' + q ψ = 0` on an open connected interval `S ⊆ ℝ`. -/
theorem schwarzian_div_of_linearIndependent {p q ψ₁ ψ₂ : ℝ → ℝ} {S : Set ℝ} {x : ℝ}
    (hS : IsOpen S) (hSc : IsConnected S) (hx : x ∈ S)
    (hp_cont : ContinuousOn p S) (hp_diff : DifferentiableAt ℝ p x)
    (hq : ContinuousOn q S)
    (hψ₁ : IsSecondOrderLinearSolOn 1 p q 0 S ψ₁)
    (hψ₂ : IsSecondOrderLinearSolOn 1 p q 0 S ψ₂)
    (hli : LinearIndependent ℝ (fun i : Fin 2 ↦ Set.domRestrict S (![ψ₁, ψ₂] i)))
    (hψ₂_ne : ψ₂ x ≠ 0) :
    Dynamics.schwarzian (fun t ↦ ψ₁ t / ψ₂ t) x = sturmLiouvilleSchwarzian p q x :=
  schwarzian_div_of_isSecondOrderLinearSolOn hS hx hψ₁ hψ₂ hp_diff hψ₂_ne
    (scalarWronskian_ne_zero_of_linearIndependent_isSecondOrderLinearSolOn
      hS hSc hp_cont hq hψ₁ hψ₂ hli x hx)

/-- Schrödinger potential specialization (`p = 0`) of `schwarzian_div_of_linearIndependent`. -/
theorem schwarzian_div_of_linearIndependent_schrodinger {q ψ₁ ψ₂ : ℝ → ℝ} {S : Set ℝ} {x : ℝ}
    (hS : IsOpen S) (hSc : IsConnected S) (hx : x ∈ S)
    (hq : ContinuousOn q S)
    (hψ₁ : IsSecondOrderLinearSolOn 1 0 q 0 S ψ₁)
    (hψ₂ : IsSecondOrderLinearSolOn 1 0 q 0 S ψ₂)
    (hli : LinearIndependent ℝ (fun i : Fin 2 ↦ Set.domRestrict S (![ψ₁, ψ₂] i)))
    (hψ₂_ne : ψ₂ x ≠ 0) :
    Dynamics.schwarzian (fun t ↦ ψ₁ t / ψ₂ t) x = 2 * q x := by
  rw [← sturmLiouvilleSchwarzian_zero_left]
  exact schwarzian_div_of_linearIndependent hS hSc hx continuousOn_const
    (differentiableAt_const (0 : ℝ)) hq hψ₁ hψ₂ hli hψ₂_ne

/-! ### 3. Liouville normal form transformation -/

/-- Pointwise Liouville gauge identity: under `2 u' + p u = 0` near `x`, substituting `ψ = u v`
removes the first-derivative term and produces the potential
`(1 / 2) * sturmLiouvilleSchwarzian p q x`. -/
theorem sturmLiouville_gauge_identity {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {p q u v : 𝕜 → 𝕜} {x : 𝕜}
    (hu_diff : ContDiffAt 𝕜 2 u x) (hv_diff : ContDiffAt 𝕜 2 v x) (hp : DifferentiableAt 𝕜 p x)
    (hu_ode : ∀ᶠ t in nhds x, 2 * deriv u t + p t * u t = 0) :
    iteratedDeriv 2 (fun t ↦ u t * v t) x + p x * deriv (fun t ↦ u t * v t) x +
        q x * (u x * v x) =
      u x * (iteratedDeriv 2 v x + ((1 / 2 : 𝕜) * sturmLiouvilleSchwarzian p q x) * v x) := by
  have hu0 : DifferentiableAt 𝕜 u x := hu_diff.differentiableAt (by simp)
  have hv0 : DifferentiableAt 𝕜 v x := hv_diff.differentiableAt (by simp)
  have hu1 : DifferentiableAt 𝕜 (deriv u) x := by
    simpa only [iteratedDeriv_one] using differentiableAt_iteratedDeriv hu_diff (by omega : 1 < 2)
  have hv1 : DifferentiableAt 𝕜 (deriv v) x := by
    simpa only [iteratedDeriv_one] using differentiableAt_iteratedDeriv hv_diff (by omega : 1 < 2)
  have huv_d1_ev : deriv (fun t ↦ u t * v t) =ᶠ[𝓝 x]
      fun t ↦ deriv u t * v t + u t * deriv v t := by
    filter_upwards [hu_diff.eventually (by simp), hv_diff.eventually (by simp)] with t ht1 ht2
    exact ((ht1.differentiableAt (by simp)).hasDerivAt.mul
      (ht2.differentiableAt (by simp)).hasDerivAt).deriv
  have huv_d1 : deriv (fun t ↦ u t * v t) x = deriv u x * v x + u x * deriv v x :=
    huv_d1_ev.eq_of_nhds
  have huv_d2_at : HasDerivAt (fun t ↦ deriv u t * v t + u t * deriv v t)
      ((deriv (deriv u) x * v x + deriv u x * deriv v x) +
        (deriv u x * deriv v x + u x * deriv (deriv v) x)) x :=
    (hu1.hasDerivAt.mul hv0.hasDerivAt).add (hu0.hasDerivAt.mul hv1.hasDerivAt)
  have huv_d2 : iteratedDeriv 2 (fun t ↦ u t * v t) x =
      iteratedDeriv 2 u x * v x + 2 * deriv u x * deriv v x + u x * iteratedDeriv 2 v x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, huv_d1_ev.deriv_eq, huv_d2_at.deriv]
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    ring
  have h2 : (2 : 𝕜) ≠ 0 := by norm_num
  have hu'_x : deriv u x = -(1 / 2 : 𝕜) * p x * u x := by
    have h := hu_ode.self_of_nhds
    field_simp [h2]
    linear_combination h
  have hu'_ev : deriv u =ᶠ[𝓝 x] fun t ↦ -(1 / 2 : 𝕜) * p t * u t := by
    filter_upwards [hu_ode] with t ht
    field_simp [h2]
    linear_combination ht
  have hu''_at : HasDerivAt (fun t ↦ -(1 / 2 : 𝕜) * p t * u t)
      (-(1 / 2 : 𝕜) * deriv p x * u x + -(1 / 2 : 𝕜) * p x * deriv u x) x :=
    (hp.hasDerivAt.const_mul (-(1 / 2 : 𝕜))).mul hu0.hasDerivAt
  have hu''_x : iteratedDeriv 2 u x =
      (-(1 / 2 : 𝕜) * deriv p x + (1 / 4 : 𝕜) * p x ^ 2) * u x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hu'_ev.deriv_eq, hu''_at.deriv, hu'_x]
    ring
  rw [huv_d2, huv_d1, hu''_x, hu'_x, sturmLiouvilleSchwarzian_apply]
  field_simp [h2]
  ring

/-- Exponential integrating factor `u(x) = exp(-(1 / 2) ∫_{x₀}^x p(t) dt)` reducing the
Sturm–Liouville equation `ψ'' + p ψ' + q ψ = 0` to normal form `v'' + λ v = 0`. -/
noncomputable def liouvilleGaugeFactor (p : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * ∫ t in x₀..x, p t)

/-- Function-level unfolding of `liouvilleGaugeFactor`. -/
theorem liouvilleGaugeFactor_def (p : ℝ → ℝ) (x₀ : ℝ) :
    liouvilleGaugeFactor p x₀ = fun x ↦ Real.exp (-(1 / 2 : ℝ) * ∫ t in x₀..x, p t) := by
  rfl

/-- Pointwise evaluation of `liouvilleGaugeFactor`. -/
@[simp, grind =]
theorem liouvilleGaugeFactor_apply (p : ℝ → ℝ) (x₀ x : ℝ) :
    liouvilleGaugeFactor p x₀ x = Real.exp (-(1 / 2 : ℝ) * ∫ t in x₀..x, p t) := by
  rfl

/-- Positivity of `liouvilleGaugeFactor` everywhere on `ℝ`. -/
theorem liouvilleGaugeFactor_pos (p : ℝ → ℝ) (x₀ x : ℝ) : 0 < liouvilleGaugeFactor p x₀ x :=
  Real.exp_pos _

/-- Nonvanishing of `liouvilleGaugeFactor` everywhere on `ℝ`. -/
theorem liouvilleGaugeFactor_ne_zero (p : ℝ → ℝ) (x₀ x : ℝ) :
    liouvilleGaugeFactor p x₀ x ≠ 0 :=
  (liouvilleGaugeFactor_pos p x₀ x).ne'

/-- Derivative of `liouvilleGaugeFactor p x₀` on an open interval `I` where `p` is continuous. -/
theorem hasDerivAt_liouvilleGaugeFactor {p : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hIc : IsConnected I) (hp : ContinuousOn p I) {x₀ x : ℝ} (hx₀ : x₀ ∈ I) (hx : x ∈ I) :
    HasDerivAt (liouvilleGaugeFactor p x₀)
      (-(1 / 2 : ℝ) * p x * liouvilleGaugeFactor p x₀ x) x := by
  have hint : IntervalIntegrable p MeasureTheory.volume x₀ x :=
    (hp.mono (hIc.isPreconnected.ordConnected.uIcc_subset hx₀ hx)).intervalIntegrable
  have hI_deriv := intervalIntegral.integral_hasDerivAt_right hint
    (hp.stronglyMeasurableAtFilter hI x hx) (hp.continuousAt (hI.mem_nhds hx))
  have hexp := (hI_deriv.const_mul (-(1 / 2 : ℝ))).exp
  rw [liouvilleGaugeFactor_def]
  refine hexp.congr_deriv ?_
  change Real.exp (-(1 / 2 : ℝ) * ∫ t in x₀..x, p t) * (-(1 / 2 : ℝ) * p x) =
    -(1 / 2 : ℝ) * p x * Real.exp (-(1 / 2 : ℝ) * ∫ t in x₀..x, p t)
  ring

private lemma contDiffAt_liouvilleGaugeFactor_two {p : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hIc : IsConnected I) (hp : ContDiffOn ℝ 1 p I) {x₀ x : ℝ} (hx₀ : x₀ ∈ I) (hx : x ∈ I) :
    ContDiffAt ℝ 2 (liouvilleGaugeFactor p x₀) x := by
  have hcont : ContinuousOn p I := hp.continuousOn
  have hd_ev : ∀ᶠ τ in 𝓝 x, HasDerivAt (liouvilleGaugeFactor p x₀)
      (-(1 / 2 : ℝ) * p τ * liouvilleGaugeFactor p x₀ τ) τ := by
    filter_upwards [hI.mem_nhds hx] with τ hτ
    exact hasDerivAt_liouvilleGaugeFactor hI hIc hcont hx₀ hτ
  have hu_c1 : ContDiffAt ℝ 1 (liouvilleGaugeFactor p x₀) x := by
    refine contDiffAt_succ_of_hasDerivAt hd_ev ?_
    rw [Nat.cast_zero, contDiffAt_zero]
    refine ⟨I, hI.mem_nhds hx, fun τ hτ ↦ ?_⟩
    exact (continuousWithinAt_const.mul (hcont τ hτ)).mul
      (hasDerivAt_liouvilleGaugeFactor hI hIc hcont hx₀ hτ).continuousAt.continuousWithinAt
  have hp_c1 : ContDiffAt ℝ 1 p x := hp.contDiffAt (hI.mem_nhds hx)
  exact contDiffAt_succ_of_hasDerivAt hd_ev ((contDiffAt_const.mul hp_c1).mul hu_c1)

/-- Normal-form equivalence for the Sturm–Liouville ODE on a connected open interval `I`: `v`
solves `v'' + (1 / 2) * sturmLiouvilleSchwarzian p q * v = 0` on `I` if and only if
`ψ(x) = liouvilleGaugeFactor p x₀ x * v(x)` solves `ψ'' + p ψ' + q ψ = 0` on `I`. -/
theorem sturmLiouville_normalForm_iff_real {p q v : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hIc : IsConnected I) (hp : ContDiffOn ℝ 1 p I) {x₀ : ℝ} (hx₀ : x₀ ∈ I) :
    IsSecondOrderLinearSolOn 1 0
        (fun x ↦ (1 / 2 : ℝ) * sturmLiouvilleSchwarzian p q x) 0 I v ↔
      IsSecondOrderLinearSolOn 1 p q 0 I
        (fun x ↦ liouvilleGaugeFactor p x₀ x * v x) := by
  let u : ℝ → ℝ := liouvilleGaugeFactor p x₀
  have hu_c2 : ∀ x ∈ I, ContDiffAt ℝ 2 u x := fun x hx ↦
    contDiffAt_liouvilleGaugeFactor_two hI hIc hp hx₀ hx
  have hu_ode : ∀ x ∈ I, ∀ᶠ t in 𝓝 x, 2 * deriv u t + p t * u t = 0 := by
    intro x hx
    filter_upwards [hI.mem_nhds hx] with t ht
    rw [(hasDerivAt_liouvilleGaugeFactor hI hIc hp.continuousOn hx₀ ht).deriv]
    ring
  have hinv_c2 : ∀ x ∈ I, ContDiffAt ℝ 2 (fun t ↦ (u t)⁻¹) x := fun x hx ↦
    (hu_c2 x hx).inv (liouvilleGaugeFactor_ne_zero p x₀ x)
  rw [isSecondOrderLinearSolOn_iff, isSecondOrderLinearSolOn_iff]
  constructor
  · rintro ⟨hv_c2, hv_ode⟩
    refine ⟨fun x hx ↦ (hu_c2 x hx).mul (hv_c2 x hx), fun x hx ↦ ?_⟩
    simp only [secondOrderLinearOp_apply, Pi.one_apply, Pi.zero_apply, one_mul]
    have hid := sturmLiouville_gauge_identity (q := q) (hu_c2 x hx) (hv_c2 x hx)
      ((hp.contDiffAt (hI.mem_nhds hx)).differentiableAt one_ne_zero) (hu_ode x hx)
    have hvx := hv_ode x hx
    simp only [secondOrderLinearOp_apply, Pi.one_apply, Pi.zero_apply, one_mul, zero_mul,
      add_zero] at hvx
    rw [hid, hvx, mul_zero]
  · rintro ⟨huv_c2, huv_ode⟩
    have hv_c2 : ∀ x ∈ I, ContDiffAt ℝ 2 v x := by
      intro x hx
      have hev : (fun t ↦ (u t)⁻¹ * (u t * v t)) =ᶠ[𝓝 x] v := by
        filter_upwards with t
        rw [← mul_assoc, inv_mul_cancel₀ (liouvilleGaugeFactor_ne_zero p x₀ t), one_mul]
      exact ((hinv_c2 x hx).mul (huv_c2 x hx)).congr_of_eventuallyEq hev.symm
    refine ⟨hv_c2, fun x hx ↦ ?_⟩
    simp only [secondOrderLinearOp_apply, Pi.one_apply, Pi.zero_apply, one_mul, zero_mul,
      add_zero]
    have hid := sturmLiouville_gauge_identity (q := q) (hu_c2 x hx) (hv_c2 x hx)
      ((hp.contDiffAt (hI.mem_nhds hx)).differentiableAt one_ne_zero) (hu_ode x hx)
    have huvx := huv_ode x hx
    simp only [secondOrderLinearOp_apply, Pi.one_apply, Pi.zero_apply, one_mul] at huvx
    rw [huvx] at hid
    exact (mul_eq_zero.mp hid.symm).resolve_left (liouvilleGaugeFactor_ne_zero p x₀ x)

/-- Normal-form equivalence on an open connected interval `S ⊆ ℝ` expressed directly in terms
of the Schwarzian derivative of a ratio `ψ₁ / ψ₂` of two `ℝ`-linearly independent solutions. -/
theorem sturmLiouville_normalForm_ratio_iff_real {p q ψ₁ ψ₂ : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hSc : IsConnected S)
    (hp : ContDiffOn ℝ 1 p S) (hq : ContinuousOn q S)
    (hψ₁ : IsSecondOrderLinearSolOn 1 p q 0 S ψ₁)
    (hψ₂ : IsSecondOrderLinearSolOn 1 p q 0 S ψ₂)
    (hli : LinearIndependent ℝ (fun i : Fin 2 ↦ Set.domRestrict S (![ψ₁, ψ₂] i)))
    (hψ₂_ne : ∀ x ∈ S, ψ₂ x ≠ 0)
    {x₀ : ℝ} (hx₀ : x₀ ∈ S) {v : ℝ → ℝ} :
    IsSecondOrderLinearSolOn 1 0 (fun x ↦ Dynamics.schwarzian (fun t ↦ ψ₁ t / ψ₂ t) x / 2)
        0 S v ↔
      IsSecondOrderLinearSolOn 1 p q 0 S (fun x ↦ liouvilleGaugeFactor p x₀ x * v x) := by
  have hS_eq : ∀ x ∈ S, Dynamics.schwarzian (fun t ↦ ψ₁ t / ψ₂ t) x / 2 =
      (1 / 2 : ℝ) * sturmLiouvilleSchwarzian p q x := by
    intro x hx
    have hp_diff : DifferentiableAt ℝ p x :=
      (hp.contDiffAt (hS.mem_nhds hx)).differentiableAt one_ne_zero
    rw [schwarzian_div_of_linearIndependent hS hSc hx hp.continuousOn hp_diff hq hψ₁ hψ₂ hli
      (hψ₂_ne x hx)]
    ring
  rw [← sturmLiouville_normalForm_iff_real hS hSc hp hx₀]
  simp only [isSecondOrderLinearSolOn_iff, secondOrderLinearOp_apply,
    Pi.one_apply, Pi.zero_apply, one_mul, zero_mul, add_zero]
  exact and_congr_right fun _ ↦ forall₂_congr fun x hx ↦ by rw [hS_eq x hx]

/-! ### 4. Real and complex Schwarzian–Möbius invariance characterizations -/

private lemma wronskian_const_of_hill_on {𝕜 : Type*} [RCLike 𝕜] {S : Set 𝕜}
    (hS : IsOpen S) (hSpc : IsPreconnected S) {u v K : 𝕜 → 𝕜}
    (hu : ∀ z ∈ S, DifferentiableAt 𝕜 u z ∧ DifferentiableAt 𝕜 (deriv u) z ∧
      deriv (deriv u) z + K z * u z = 0)
    (hv : ∀ z ∈ S, DifferentiableAt 𝕜 v z ∧ DifferentiableAt 𝕜 (deriv v) z ∧
      deriv (deriv v) z + K z * v z = 0) :
    ∀ z ∈ S, ∀ z₀ ∈ S,
      u z * deriv v z - deriv u z * v z = u z₀ * deriv v z₀ - deriv u z₀ * v z₀ := by
  let W : 𝕜 → 𝕜 := TauCeti.scalarWronskian u (deriv u) v (deriv v)
  have hW_hasDeriv : ∀ z ∈ S, HasDerivAt W 0 z := by
    intro z hz
    obtain ⟨hu1, hu2, hueq⟩ := hu z hz
    obtain ⟨hv1, hv2, hveq⟩ := hv z hz
    have hdu : HasDerivAt (deriv u) (-K z * u z) z := by
      have : deriv (deriv u) z = -K z * u z := by linear_combination hueq
      exact this ▸ hu2.hasDerivAt
    have hdv : HasDerivAt (deriv v) (-K z * v z) z := by
      have : deriv (deriv v) z = -K z * v z := by linear_combination hveq
      exact this ▸ hv2.hasDerivAt
    exact hasDerivAt_wronskian_of_hill hu1.hasDerivAt hv1.hasDerivAt hdu hdv
  have hW_diff : DifferentiableOn 𝕜 W S := fun z hz ↦
    (hW_hasDeriv z hz).differentiableAt.differentiableWithinAt
  have hW_deriv : S.EqOn (deriv W) 0 := fun z hz ↦ (hW_hasDeriv z hz).deriv
  obtain ⟨c, hc⟩ := hS.exists_is_const_of_deriv_eq_zero hSpc hW_diff hW_deriv
  intro z hz z₀ hz₀
  have hW_eq : W z = W z₀ := (hc z hz).trans (hc z₀ hz₀).symm
  simpa only [W, TauCeti.scalarWronskian_apply] using hW_eq

private lemma hill_basis_of_sq_deriv {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {g s K : 𝕜 → 𝕜} {x : 𝕜}
    (hg_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 g y)
    (hs_sq : (fun y ↦ s y ^ 2) =ᶠ[𝓝 x] deriv g)
    (hs_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 s y)
    (hds : DifferentiableAt 𝕜 (deriv s) x)
    (hs_ne : s x ≠ 0)
    (hsch : curveSchwarzian g x = 2 * K x) :
    let φ₁ : 𝕜 → 𝕜 := fun y ↦ (s y)⁻¹
    let φ₂ : 𝕜 → 𝕜 := fun y ↦ g y / s y
    (DifferentiableAt 𝕜 φ₁ x ∧ DifferentiableAt 𝕜 (deriv φ₁) x ∧
      deriv (deriv φ₁) x + K x * φ₁ x = 0) ∧
    (DifferentiableAt 𝕜 φ₂ x ∧ DifferentiableAt 𝕜 (deriv φ₂) x ∧
      deriv (deriv φ₂) x + K x * φ₂ x = 0) ∧
    φ₁ x ≠ 0 ∧ φ₁ x * deriv φ₂ x - deriv φ₁ x * φ₂ x = 1 := by
  intro φ₁ φ₂
  have hs_x : DifferentiableAt 𝕜 s x := hs_ev.self_of_nhds
  have hg_x : DifferentiableAt 𝕜 g x := hg_ev.self_of_nhds
  have hs_ne_ev : ∀ᶠ y in 𝓝 x, s y ≠ 0 := hs_x.continuousAt.eventually_ne hs_ne
  have hdφ₁_ev : deriv φ₁ =ᶠ[𝓝 x] fun y ↦ -deriv s y / s y ^ 2 := by
    filter_upwards [hs_ev, hs_ne_ev] with y hsy hsne
    exact (hsy.hasDerivAt.fun_inv hsne).deriv
  have hdφ₁_diff : DifferentiableAt 𝕜 (deriv φ₁) x :=
    ((hds.neg.div (hs_x.pow 2) (pow_ne_zero 2 hs_ne))).congr_of_eventuallyEq hdφ₁_ev
  have hdφ₂_ev : deriv φ₂ =ᶠ[𝓝 x] fun y ↦ s y + g y * (-deriv s y / s y ^ 2) := by
    filter_upwards [hg_ev, hs_ev, hs_ne_ev, hs_sq] with y hgy hsy hsne hsq
    have hd : deriv φ₂ y = (deriv g y * s y - g y * deriv s y) / s y ^ 2 :=
      (hgy.hasDerivAt.div hsy.hasDerivAt hsne).deriv
    rw [hd, ← hsq]
    field_simp [hsne]
    ring
  have hdφ₂_diff : DifferentiableAt 𝕜 (deriv φ₂) x :=
    (hs_x.add (hg_x.mul (hds.neg.div (hs_x.pow 2) (pow_ne_zero 2 hs_ne)))).congr_of_eventuallyEq
      hdφ₂_ev
  have hW := wronskian_hill_basis_of_curveSchwarzian hg_x hs_x hs_sq.eq_of_nhds hs_ne
  rw [TauCeti.scalarWronskian_apply] at hW
  refine ⟨⟨hs_x.inv hs_ne, hdφ₁_diff,
      hill_inv_sqrt_of_curveSchwarzian hs_sq hs_ev hds hs_ne hsch⟩,
    ⟨hg_x.div hs_x hs_ne, hdφ₂_diff,
      hill_div_sqrt_of_curveSchwarzian hg_ev hs_sq hs_ev hds hs_ne hsch⟩,
    inv_ne_zero hs_ne, ?_⟩
  linear_combination -hW

private lemma moebius_of_hill_wronskians {𝕜 : Type*} [Field 𝕜] {S : Set 𝕜} {x₀ : 𝕜} (hx₀ : x₀ ∈ S)
    {f g φ₁ φ₂ ψ₁ ψ₂ φ₁' φ₂' ψ₁' ψ₂' : 𝕜 → 𝕜}
    (hφ₂ : ∀ x ∈ S, φ₂ x = f x * φ₁ x) (hψ₂ : ∀ x ∈ S, ψ₂ x = g x * ψ₁ x)
    (hφ₁_ne : ∀ x ∈ S, φ₁ x ≠ 0) (hψ₁_ne : ∀ x ∈ S, ψ₁ x ≠ 0)
    (hWφ : ∀ x ∈ S, φ₁ x * φ₂' x - φ₁' x * φ₂ x = 1)
    (hWψ₀ : ψ₁ x₀ * ψ₂' x₀ - ψ₁' x₀ * ψ₂ x₀ = 1)
    (hW11 : ∀ x ∈ S, φ₁ x * ψ₁' x - φ₁' x * ψ₁ x = φ₁ x₀ * ψ₁' x₀ - φ₁' x₀ * ψ₁ x₀)
    (hW21 : ∀ x ∈ S, φ₂ x * ψ₁' x - φ₂' x * ψ₁ x = φ₂ x₀ * ψ₁' x₀ - φ₂' x₀ * ψ₁ x₀)
    (hW12 : ∀ x ∈ S, φ₁ x * ψ₂' x - φ₁' x * ψ₂ x = φ₁ x₀ * ψ₂' x₀ - φ₁' x₀ * ψ₂ x₀)
    (hW22 : ∀ x ∈ S, φ₂ x * ψ₂' x - φ₂' x * ψ₂ x = φ₂ x₀ * ψ₂' x₀ - φ₂' x₀ * ψ₂ x₀) :
    ∃ a b c d : 𝕜, a * d - b * c ≠ 0 ∧
      ∀ x ∈ S, c * f x + d ≠ 0 ∧ g x = (a * f x + b) / (c * f x + d) := by
  let c : 𝕜 := φ₁ x₀ * ψ₁' x₀ - φ₁' x₀ * ψ₁ x₀
  let d : 𝕜 := -(φ₂ x₀ * ψ₁' x₀ - φ₂' x₀ * ψ₁ x₀)
  let a : 𝕜 := φ₁ x₀ * ψ₂' x₀ - φ₁' x₀ * ψ₂ x₀
  let b : 𝕜 := -(φ₂ x₀ * ψ₂' x₀ - φ₂' x₀ * ψ₂ x₀)
  have hdet : a * d - b * c = 1 := by
    have hWφ₀ : φ₁ x₀ * φ₂' x₀ - φ₁' x₀ * φ₂ x₀ = 1 := hWφ x₀ hx₀
    have hid : a * d - b * c =
        (φ₁ x₀ * φ₂' x₀ - φ₁' x₀ * φ₂ x₀) * (ψ₁ x₀ * ψ₂' x₀ - ψ₁' x₀ * ψ₂ x₀) := by
      simp only [a, b, c, d]
      ring
    rw [hid, hWφ₀, hWψ₀, one_mul]
  refine ⟨a, b, c, d, by rw [hdet]; exact one_ne_zero, fun x hx ↦ ?_⟩
  have hψ₁_eq : ψ₁ x = c * φ₂ x + d * φ₁ x := by
    have h1 := hW11 x hx
    have h2 := hW21 x hx
    have hW := hWφ x hx
    linear_combination (φ₂ x) * h1 - (φ₁ x) * h2 - (ψ₁ x) * hW
  have hψ₂_eq : ψ₂ x = a * φ₂ x + b * φ₁ x := by
    have h1 := hW12 x hx
    have h2 := hW22 x hx
    have hW := hWφ x hx
    linear_combination (φ₂ x) * h1 - (φ₁ x) * h2 - (ψ₂ x) * hW
  have hden_eq : (c * f x + d) * φ₁ x = ψ₁ x := by
    have h1 : (c * f x + d) * φ₁ x = c * φ₂ x + d * φ₁ x := by rw [hφ₂ x hx]; ring
    rw [h1, ← hψ₁_eq]
  have hnum_eq : (a * f x + b) * φ₁ x = ψ₂ x := by
    have h1 : (a * f x + b) * φ₁ x = a * φ₂ x + b * φ₁ x := by rw [hφ₂ x hx]; ring
    rw [h1, ← hψ₂_eq]
  have hden : c * f x + d ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hden_eq
    exact hψ₁_ne x hx hden_eq.symm
  refine ⟨hden, ?_⟩
  have hg_mul : g x * ((c * f x + d) * φ₁ x) = (a * f x + b) * φ₁ x := by
    rw [hden_eq, hnum_eq, hψ₂ x hx]
  have hcancel : g x * (c * f x + d) = a * f x + b :=
    mul_right_cancel₀ (hφ₁_ne x hx) (by linear_combination hg_mul)
  exact eq_div_of_mul_eq hden hcancel

private lemma deriv_sign_const_on_connected {I : Set ℝ} (hI : IsOpen I) (hIc : IsConnected I)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0) :
    (∀ x ∈ I, 0 < deriv f x) ∨ (∀ x ∈ I, deriv f x < 0) := by
  have hcont : ContinuousOn (deriv f) I := by
    intro x hx
    have hf1 : DifferentiableAt ℝ (deriv f) x := by
      simpa only [iteratedDeriv_one] using
        differentiableAt_iteratedDeriv (hf.contDiffAt (hI.mem_nhds hx)) (by omega : 1 < 3)
    exact hf1.continuousAt.continuousWithinAt
  obtain ⟨x₀, hx₀⟩ := hIc.nonempty
  rcases lt_or_gt_of_ne (hf' x₀ hx₀) with hneg | hpos
  · right
    intro x hx
    by_contra hx_ge
    push Not at hx_ge
    rcases hx_ge.eq_or_lt with hx0 | hx_pos
    · exact hf' x hx hx0.symm
    · obtain ⟨y, hyI, hy0⟩ := hIc.isPreconnected.intermediate_value hx₀ hx hcont
        ⟨hneg.le, hx_pos.le⟩
      exact hf' y hyI hy0
  · left
    intro x hx
    by_contra hx_le
    push Not at hx_le
    rcases hx_le.eq_or_lt with hx0 | hx_neg
    · exact hf' x hx hx0
    · obtain ⟨y, hyI, hy0⟩ := hIc.isPreconnected.intermediate_value hx hx₀ hcont
        ⟨hx_neg.le, hpos.le⟩
      exact hf' y hyI hy0

private lemma real_hill_basis_of_pos {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f I) (hpos : ∀ x ∈ I, 0 < deriv f x) :
    let s : ℝ → ℝ := fun x ↦ Real.exp ((1 / 2 : ℝ) * Real.log (deriv f x))
    let φ₁ : ℝ → ℝ := fun x ↦ (s x)⁻¹
    let φ₂ : ℝ → ℝ := fun x ↦ f x / s x
    (∀ x ∈ I, DifferentiableAt ℝ φ₁ x ∧ DifferentiableAt ℝ (deriv φ₁) x ∧
      deriv (deriv φ₁) x + ((1 / 2 : ℝ) * Dynamics.schwarzian f x) * φ₁ x = 0) ∧
    (∀ x ∈ I, DifferentiableAt ℝ φ₂ x ∧ DifferentiableAt ℝ (deriv φ₂) x ∧
      deriv (deriv φ₂) x + ((1 / 2 : ℝ) * Dynamics.schwarzian f x) * φ₂ x = 0) ∧
    (∀ x ∈ I, φ₁ x ≠ 0) ∧
    ∀ x ∈ I, φ₁ x * deriv φ₂ x - deriv φ₁ x * φ₂ x = 1 := by
  intro s φ₁ φ₂
  have hs_c2 : ∀ x ∈ I, ContDiffAt ℝ 2 s x := fun x hx ↦
    ((contDiffAt_const (c := (1 / 2 : ℝ))).mul
      ((contDiffAt_deriv_of_succ (m := 2) (hf.contDiffAt (hI.mem_nhds hx))).log
        (hpos x hx).ne')).exp
  have hs_sq : ∀ x ∈ I, s x ^ 2 = deriv f x := fun x hx ↦ by
    calc
      s x ^ 2 = Real.exp (2 * ((1 / 2 : ℝ) * Real.log (deriv f x))) := by
        simp only [s, sq, ← Real.exp_add]
        ring_nf
      _ = Real.exp (Real.log (deriv f x)) := by congr 1; ring
      _ = deriv f x := Real.exp_log (hpos x hx)
  have hpt : ∀ x ∈ I,
      (DifferentiableAt ℝ φ₁ x ∧ DifferentiableAt ℝ (deriv φ₁) x ∧
        deriv (deriv φ₁) x + ((1 / 2 : ℝ) * Dynamics.schwarzian f x) * φ₁ x = 0) ∧
      (DifferentiableAt ℝ φ₂ x ∧ DifferentiableAt ℝ (deriv φ₂) x ∧
        deriv (deriv φ₂) x + ((1 / 2 : ℝ) * Dynamics.schwarzian f x) * φ₂ x = 0) ∧
      φ₁ x ≠ 0 ∧ φ₁ x * deriv φ₂ x - deriv φ₁ x * φ₂ x = 1 := by
    intro x hx
    refine hill_basis_of_sq_deriv (g := f) (s := s)
      (K := fun y ↦ (1 / 2 : ℝ) * Dynamics.schwarzian f y) (x := x)
      ?_ ?_ ?_ ?_ (show s x ≠ 0 from Real.exp_ne_zero _) ?_
    · exact (hf.contDiffAt (hI.mem_nhds hx)).eventually (by simp) |>.mono fun y hy ↦
        hy.differentiableAt (by simp)
    · filter_upwards [hI.mem_nhds hx] with y hy
      exact hs_sq y hy
    · exact (hs_c2 x hx).eventually (by simp) |>.mono fun y hy ↦ hy.differentiableAt (by simp)
    · exact (contDiffAt_deriv_of_succ (m := 1) (hs_c2 x hx)).differentiableAt one_ne_zero
    · rw [curveSchwarzian_self_eq]; ring
  exact ⟨fun x hx ↦ (hpt x hx).1, fun x hx ↦ (hpt x hx).2.1,
    fun x hx ↦ (hpt x hx).2.2.1, fun x hx ↦ (hpt x hx).2.2.2⟩

private lemma schwarzian_eq_imp_moebius_real_pos {I : Set ℝ} (hI : IsOpen I) (hIc : IsConnected I)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f I) (hg : ContDiffOn ℝ 3 g I)
    (hf_pos : ∀ x ∈ I, 0 < deriv f x) (hg_pos : ∀ x ∈ I, 0 < deriv g x)
    (hS : ∀ x ∈ I, Dynamics.schwarzian f x = Dynamics.schwarzian g x) :
    ∃ a b c d : ℝ, a * d - b * c ≠ 0 ∧
      ∀ x ∈ I, c * f x + d ≠ 0 ∧ g x = (a * f x + b) / (c * f x + d) := by
  obtain ⟨hφ₁, hφ₂, hφ₁_ne, hWφ⟩ := real_hill_basis_of_pos hI hf hf_pos
  obtain ⟨hψ₁_raw, hψ₂_raw, hψ₁_ne, hWψ⟩ := real_hill_basis_of_pos hI hg hg_pos
  let sf : ℝ → ℝ := fun x ↦ Real.exp ((1 / 2 : ℝ) * Real.log (deriv f x))
  let φ₁ : ℝ → ℝ := fun x ↦ (sf x)⁻¹
  let φ₂ : ℝ → ℝ := fun x ↦ f x / sf x
  let sg : ℝ → ℝ := fun x ↦ Real.exp ((1 / 2 : ℝ) * Real.log (deriv g x))
  let ψ₁ : ℝ → ℝ := fun x ↦ (sg x)⁻¹
  let ψ₂ : ℝ → ℝ := fun x ↦ g x / sg x
  have hψ₁ : ∀ x ∈ I, DifferentiableAt ℝ ψ₁ x ∧ DifferentiableAt ℝ (deriv ψ₁) x ∧
      deriv (deriv ψ₁) x + ((1 / 2 : ℝ) * Dynamics.schwarzian f x) * ψ₁ x = 0 := by
    intro x hx
    simpa only [hS x hx] using hψ₁_raw x hx
  have hψ₂ : ∀ x ∈ I, DifferentiableAt ℝ ψ₂ x ∧ DifferentiableAt ℝ (deriv ψ₂) x ∧
      deriv (deriv ψ₂) x + ((1 / 2 : ℝ) * Dynamics.schwarzian f x) * ψ₂ x = 0 := by
    intro x hx
    simpa only [hS x hx] using hψ₂_raw x hx
  obtain ⟨x₀, hx₀⟩ := hIc.nonempty
  refine moebius_of_hill_wronskians (f := f) (g := g) (φ₁ := φ₁) (φ₂ := φ₂)
    (ψ₁ := ψ₁) (ψ₂ := ψ₂) hx₀ (fun _ _ ↦ by ring) (fun _ _ ↦ by ring) hφ₁_ne hψ₁_ne
    hWφ (hWψ x₀ hx₀) ?_ ?_ ?_ ?_
  · intro x hx; exact wronskian_const_of_hill_on hI hIc.isPreconnected hφ₁ hψ₁ x hx x₀ hx₀
  · intro x hx; exact wronskian_const_of_hill_on hI hIc.isPreconnected hφ₂ hψ₁ x hx x₀ hx₀
  · intro x hx; exact wronskian_const_of_hill_on hI hIc.isPreconnected hφ₁ hψ₂ x hx x₀ hx₀
  · intro x hx; exact wronskian_const_of_hill_on hI hIc.isPreconnected hφ₂ hψ₂ x hx x₀ hx₀

private lemma schwarzian_eq_imp_moebius_real_pos_left {I : Set ℝ} (hI : IsOpen I)
    (hIc : IsConnected I) {f g : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f I) (hg : ContDiffOn ℝ 3 g I)
    (hf_pos : ∀ x ∈ I, 0 < deriv f x) (hg' : ∀ x ∈ I, deriv g x ≠ 0)
    (hS : ∀ x ∈ I, Dynamics.schwarzian f x = Dynamics.schwarzian g x) :
    ∃ a b c d : ℝ, a * d - b * c ≠ 0 ∧
      ∀ x ∈ I, c * f x + d ≠ 0 ∧ g x = (a * f x + b) / (c * f x + d) := by
  rcases deriv_sign_const_on_connected hI hIc hg hg' with hg_pos | hg_neg
  · exact schwarzian_eq_imp_moebius_real_pos hI hIc hf hg hf_pos hg_pos hS
  · have hg_pos' : ∀ x ∈ I, 0 < deriv (fun t ↦ -g t) x := fun x hx ↦ by
      rw [deriv.fun_neg]; exact neg_pos.mpr (hg_neg x hx)
    have hS' : ∀ x ∈ I, Dynamics.schwarzian f x = Dynamics.schwarzian (fun t ↦ -g t) x := by
      intro x hx
      have hmoeb := Dynamics.schwarzian_moebius_comp (a := -1) (b := 0) (c := 0) (d := 1)
        (by norm_num) (hg.contDiffAt (hI.mem_nhds hx)) (by norm_num)
      simpa [hS x hx] using hmoeb.symm
    obtain ⟨a, b, c, d, hdet, hfg⟩ :=
      schwarzian_eq_imp_moebius_real_pos hI hIc hf hg.neg hf_pos hg_pos' hS'
    refine ⟨-a, -b, c, d, fun h ↦ hdet (by linear_combination -h),
      fun x hx ↦ ⟨(hfg x hx).1, ?_⟩⟩
    have hx' : -g x = (a * f x + b) / (c * f x + d) := (hfg x hx).2
    have hgx : g x = -((a * f x + b) / (c * f x + d)) := by linarith
    rw [hgx, ← neg_div]
    congr 1
    ring

/-- On a nonempty connected open interval `I ⊆ ℝ`, two `C³` maps `f, g` with nonvanishing
derivative have equal Schwarzian derivative on `I` if and only if `g` is a nondegenerate
Möbius postcomposition of `f` on `I`. -/
theorem schwarzian_eq_iff_moebius_real {I : Set ℝ} (hI : IsOpen I) (hIc : IsConnected I)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f I) (hg : ContDiffOn ℝ 3 g I)
    (hf' : ∀ x ∈ I, deriv f x ≠ 0) (hg' : ∀ x ∈ I, deriv g x ≠ 0) :
    (∀ x ∈ I, Dynamics.schwarzian f x = Dynamics.schwarzian g x) ↔
      ∃ a b c d : ℝ, a * d - b * c ≠ 0 ∧
        ∀ x ∈ I, c * f x + d ≠ 0 ∧ g x = (a * f x + b) / (c * f x + d) := by
  constructor
  · intro hS
    rcases deriv_sign_const_on_connected hI hIc hf hf' with hf_pos | hf_neg
    · exact schwarzian_eq_imp_moebius_real_pos_left hI hIc hf hg hf_pos hg' hS
    · have hf_pos' : ∀ x ∈ I, 0 < deriv (fun t ↦ -f t) x := fun x hx ↦ by
        rw [deriv.fun_neg]; exact neg_pos.mpr (hf_neg x hx)
      have hS' : ∀ x ∈ I, Dynamics.schwarzian (fun t ↦ -f t) x = Dynamics.schwarzian g x := by
        intro x hx
        have hmoeb := Dynamics.schwarzian_moebius_comp (a := -1) (b := 0) (c := 0) (d := 1)
          (by norm_num) (hf.contDiffAt (hI.mem_nhds hx)) (by norm_num)
        simpa [hS x hx] using hmoeb
      obtain ⟨a, b, c, d, hdet, hfg⟩ :=
        schwarzian_eq_imp_moebius_real_pos_left hI hIc hf.neg hg hf_pos' hg' hS'
      refine ⟨-a, b, -c, d, fun h ↦ hdet (by linear_combination -h), fun x hx ↦ ?_⟩
      obtain ⟨hden, hgx⟩ := hfg x hx
      refine ⟨by convert hden using 1; ring, ?_⟩
      rw [hgx]
      congr 1 <;> ring
  · rintro ⟨a, b, c, d, hdet, hfg⟩ x hx
    have h_ev : g =ᶠ[𝓝 x] fun t ↦ (a * f t + b) / (c * f t + d) := by
      filter_upwards [hI.mem_nhds hx] with t ht
      exact (hfg t ht).2
    rw [Dynamics.schwarzian_congr_nhds h_ev]
    exact (Dynamics.schwarzian_moebius_comp hdet (hf.contDiffAt (hI.mem_nhds hx))
      (hfg x hx).1).symm

private lemma mem_slitPlane_of_norm_sub_one_lt {w : ℂ} (hw : ‖w - 1‖ < 1) :
    w ∈ Complex.slitPlane := by
  refine Or.inl ?_
  have hre : 1 - w.re ≤ ‖w - 1‖ := by
    calc
      1 - w.re = (1 - w).re := by simp
      _ ≤ |(1 - w).re| := le_abs_self _
      _ ≤ ‖1 - w‖ := Complex.abs_re_le_norm _
      _ = ‖w - 1‖ := norm_sub_rev _ _
  linarith

private lemma complex_hill_basis_on_ball {U : Set ℂ} {f : ℂ → ℂ} {z₀ : ℂ} {r : ℝ}
    (hfan : AnalyticOnNhd ℂ f U) (hf' : ∀ z ∈ ball z₀ r, deriv f z ≠ 0)
    (hr : 0 < r) (hBU : ball z₀ r ⊆ U)
    (hball : ∀ z ∈ ball z₀ r, ‖deriv f z / deriv f z₀ - 1‖ < 1) :
    let s : ℂ → ℂ := fun z ↦ Complex.exp ((1 / 2 : ℂ) * Complex.log (deriv f z / deriv f z₀))
    let φ₁ : ℂ → ℂ := fun z ↦ (s z)⁻¹
    let φ₂ : ℂ → ℂ := fun z ↦ (f z / deriv f z₀) / s z
    (∀ z ∈ ball z₀ r, DifferentiableAt ℂ φ₁ z ∧ DifferentiableAt ℂ (deriv φ₁) z ∧
      deriv (deriv φ₁) z + ((1 / 2 : ℂ) * TauCeti.schwarzian f z) * φ₁ z = 0) ∧
    (∀ z ∈ ball z₀ r, DifferentiableAt ℂ φ₂ z ∧ DifferentiableAt ℂ (deriv φ₂) z ∧
      deriv (deriv φ₂) z + ((1 / 2 : ℂ) * TauCeti.schwarzian f z) * φ₂ z = 0) ∧
    (∀ z ∈ ball z₀ r, φ₁ z ≠ 0) ∧
    ∀ z ∈ ball z₀ r, φ₁ z * deriv φ₂ z - deriv φ₁ z * φ₂ z = 1 := by
  intro s φ₁ φ₂
  have hdz₀ : deriv f z₀ ≠ 0 := hf' z₀ (mem_ball_self hr)
  let f₀ : ℂ → ℂ := fun z ↦ f z / deriv f z₀
  have hf₀_an : ∀ z ∈ U, AnalyticAt ℂ f₀ z := fun z hz ↦
    (hfan z hz).div analyticAt_const hdz₀
  have hf₀_deriv : ∀ z ∈ U, deriv f₀ z = deriv f z / deriv f z₀ := fun z hz ↦
    ((hfan z hz).differentiableAt.hasDerivAt.div_const (deriv f z₀)).deriv
  have hs_diff : DifferentiableOn ℂ s (ball z₀ r) := by
    intro z hz
    have hdz : HasDerivAt (fun w ↦ deriv f w / deriv f z₀)
        (deriv (deriv f) z / deriv f z₀) z :=
      (hfan z (hBU hz)).deriv.differentiableAt.hasDerivAt.div_const (deriv f z₀)
    have hslit : deriv f z / deriv f z₀ ∈ Complex.slitPlane :=
      mem_slitPlane_of_norm_sub_one_lt (hball z hz)
    have hlog := (Complex.hasDerivAt_log hslit).comp z hdz
    exact ((hlog.const_mul (1 / 2 : ℂ)).cexp).differentiableAt.differentiableWithinAt
  have hs_an : AnalyticOnNhd ℂ s (ball z₀ r) := hs_diff.analyticOnNhd isOpen_ball
  have hs_sq : ∀ z ∈ ball z₀ r, s z ^ 2 = deriv f₀ z := by
    intro z hz
    have hslit : deriv f z / deriv f z₀ ∈ Complex.slitPlane :=
      mem_slitPlane_of_norm_sub_one_lt (hball z hz)
    have hne : deriv f z / deriv f z₀ ≠ 0 := Complex.slitPlane_ne_zero hslit
    rw [hf₀_deriv z (hBU hz)]
    calc
      s z ^ 2 = Complex.exp (2 * ((1 / 2 : ℂ) * Complex.log (deriv f z / deriv f z₀))) := by
        simp only [s, sq, ← Complex.exp_add]
        ring_nf
      _ = Complex.exp (Complex.log (deriv f z / deriv f z₀)) := by congr 1; ring
      _ = deriv f z / deriv f z₀ := Complex.exp_log hne
  have hpt : ∀ z ∈ ball z₀ r,
      (DifferentiableAt ℂ φ₁ z ∧ DifferentiableAt ℂ (deriv φ₁) z ∧
        deriv (deriv φ₁) z + ((1 / 2 : ℂ) * TauCeti.schwarzian f z) * φ₁ z = 0) ∧
      (DifferentiableAt ℂ φ₂ z ∧ DifferentiableAt ℂ (deriv φ₂) z ∧
        deriv (deriv φ₂) z + ((1 / 2 : ℂ) * TauCeti.schwarzian f z) * φ₂ z = 0) ∧
      φ₁ z ≠ 0 ∧ φ₁ z * deriv φ₂ z - deriv φ₁ z * φ₂ z = 1 := by
    intro z hz
    refine hill_basis_of_sq_deriv (g := f₀) (s := s)
      (K := fun w ↦ (1 / 2 : ℂ) * TauCeti.schwarzian f w) (x := z)
      ?_ ?_ ?_ (hs_an z hz).deriv.differentiableAt
      (show s z ≠ 0 from Complex.exp_ne_zero _) ?_
    · filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact (hf₀_an w (hBU hw)).differentiableAt
    · filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact hs_sq w hw
    · filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact (hs_an w hw).differentiableAt
    · rw [curveSchwarzian_complex_eq]
      have hmoeb := TauCeti.schwarzian_moebius (f := f) (a := (deriv f z₀)⁻¹) (b := 0)
        (c := 0) (d := 1) (by simp [hdz₀]) (hfan z (hBU hz)) (by simp)
      have hf₀_eq : (fun w ↦ ((deriv f z₀)⁻¹ * f w + 0) / (0 * f w + 1)) = f₀ := by
        ext w; simp [f₀, div_eq_inv_mul]
      rw [hf₀_eq] at hmoeb
      rw [hmoeb]
      ring
  exact ⟨fun z hz ↦ (hpt z hz).1, fun z hz ↦ (hpt z hz).2.1,
    fun z hz ↦ (hpt z hz).2.2.1, fun z hz ↦ (hpt z hz).2.2.2⟩

/-- Local complex Möbius invariance: at a point `z₀` of an open set `U` where holomorphic `f, g`
have nonvanishing derivatives, `TauCeti.schwarzian f = TauCeti.schwarzian g` near `z₀` if and
only if `g` is a nondegenerate Möbius postcomposition of `f` near `z₀`. -/
theorem schwarzian_eq_iff_moebius_complex_nhds {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (hf' : deriv f z₀ ≠ 0) (hg' : deriv g z₀ ≠ 0) :
    (∀ᶠ z in nhds z₀, TauCeti.schwarzian f z = TauCeti.schwarzian g z) ↔
      ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
        ∀ᶠ z in nhds z₀, c * f z + d ≠ 0 ∧ g z = (a * f z + b) / (c * f z + d) := by
  have hfan_f : AnalyticOnNhd ℂ f U := hf.analyticOnNhd hU
  have hfan_g : AnalyticOnNhd ℂ g U := hg.analyticOnNhd hU
  constructor
  · intro hS_ev
    have hcont_f : ContinuousAt (fun z ↦ ‖deriv f z / deriv f z₀ - 1‖) z₀ :=
      ((((hfan_f z₀ hz₀).deriv.continuousAt).div_const (deriv f z₀)).sub
        continuousAt_const).norm
    have hcont_g : ContinuousAt (fun z ↦ ‖deriv g z / deriv g z₀ - 1‖) z₀ :=
      ((((hfan_g z₀ hz₀).deriv.continuousAt).div_const (deriv g z₀)).sub
        continuousAt_const).norm
    have hev : ∀ᶠ z in 𝓝 z₀, z ∈ U ∧ TauCeti.schwarzian f z = TauCeti.schwarzian g z ∧
        deriv f z ≠ 0 ∧ deriv g z ≠ 0 ∧
        ‖deriv f z / deriv f z₀ - 1‖ < 1 ∧ ‖deriv g z / deriv g z₀ - 1‖ < 1 := by
      refine Filter.Eventually.and (hU.mem_nhds hz₀) (hS_ev.and
        ((((hfan_f z₀ hz₀).deriv.continuousAt.eventually_ne hf')).and
        ((((hfan_g z₀ hz₀).deriv.continuousAt.eventually_ne hg')).and
        ((hcont_f.eventually_lt continuousAt_const (by simp [hf'])).and
        (hcont_g.eventually_lt continuousAt_const (by simp [hg']))))))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
    have hBU : ball z₀ r ⊆ U := fun z hz ↦ (hball z hz).1
    obtain ⟨hφ₁, hφ₂, hφ₁_ne, hWφ⟩ := complex_hill_basis_on_ball hfan_f
      (fun z hz ↦ (hball z hz).2.2.1) hr hBU (fun z hz ↦ (hball z hz).2.2.2.2.1)
    obtain ⟨hψ₁_raw, hψ₂_raw, hψ₁_ne, hWψ⟩ := complex_hill_basis_on_ball hfan_g
      (fun z hz ↦ (hball z hz).2.2.2.1) hr hBU (fun z hz ↦ (hball z hz).2.2.2.2.2)
    let sg : ℂ → ℂ :=
      fun z ↦ Complex.exp ((1 / 2 : ℂ) * Complex.log (deriv g z / deriv g z₀))
    let ψ₁ : ℂ → ℂ := fun z ↦ (sg z)⁻¹
    let ψ₂ : ℂ → ℂ := fun z ↦ (g z / deriv g z₀) / sg z
    have hψ₁ : ∀ z ∈ ball z₀ r, DifferentiableAt ℂ ψ₁ z ∧ DifferentiableAt ℂ (deriv ψ₁) z ∧
        deriv (deriv ψ₁) z + ((1 / 2 : ℂ) * TauCeti.schwarzian f z) * ψ₁ z = 0 := by
      intro z hz; simpa only [(hball z hz).2.1] using hψ₁_raw z hz
    have hψ₂ : ∀ z ∈ ball z₀ r, DifferentiableAt ℂ ψ₂ z ∧ DifferentiableAt ℂ (deriv ψ₂) z ∧
        deriv (deriv ψ₂) z + ((1 / 2 : ℂ) * TauCeti.schwarzian f z) * ψ₂ z = 0 := by
      intro z hz; simpa only [(hball z hz).2.1] using hψ₂_raw z hz
    have hpc := (convex_ball z₀ r).isPreconnected
    obtain ⟨a, b, c, d, hdet, hfg_ball⟩ := moebius_of_hill_wronskians (mem_ball_self hr)
      (f := fun z ↦ f z / deriv f z₀) (g := fun z ↦ g z / deriv g z₀)
      (fun _ _ ↦ by ring) (fun _ _ ↦ by ring) hφ₁_ne hψ₁_ne hWφ (hWψ z₀ (mem_ball_self hr))
      (fun z hz ↦ wronskian_const_of_hill_on isOpen_ball hpc hφ₁ hψ₁ z hz z₀ (mem_ball_self hr))
      (fun z hz ↦ wronskian_const_of_hill_on isOpen_ball hpc hφ₂ hψ₁ z hz z₀ (mem_ball_self hr))
      (fun z hz ↦ wronskian_const_of_hill_on isOpen_ball hpc hφ₁ hψ₂ z hz z₀ (mem_ball_self hr))
      (fun z hz ↦ wronskian_const_of_hill_on isOpen_ball hpc hφ₂ hψ₂ z hz z₀ (mem_ball_self hr))
    refine ⟨deriv g z₀ * a, deriv g z₀ * deriv f z₀ * b, c, deriv f z₀ * d, ?_, ?_⟩
    · have hid : (deriv g z₀ * a) * (deriv f z₀ * d) - (deriv g z₀ * deriv f z₀ * b) * c =
          deriv g z₀ * deriv f z₀ * (a * d - b * c) := by ring
      rw [hid]
      exact mul_ne_zero (mul_ne_zero hg' hf') hdet
    · filter_upwards [ball_mem_nhds z₀ hr] with z hz
      obtain ⟨hden, hgz⟩ := hfg_ball z hz
      have hden' : c * f z + deriv f z₀ * d ≠ 0 := by
        intro h0
        apply hden
        have hmul : (c * (f z / deriv f z₀) + d) * deriv f z₀ = c * f z + deriv f z₀ * d := by
          field_simp [hf']
        rw [h0] at hmul
        exact (mul_eq_zero.mp hmul).resolve_right hf'
      refine ⟨hden', ?_⟩
      have hgz' : g z =
        ((a * (f z / deriv f z₀) + b) / (c * (f z / deriv f z₀) + d)) * deriv g z₀ :=
        (div_eq_iff hg').mp hgz
      rw [hgz']
      field_simp [hf', hden']
  · rintro ⟨a, b, c, d, hdet, hfg_ev⟩
    have hev : ∀ᶠ z in 𝓝 z₀, z ∈ U ∧ c * f z + d ≠ 0 ∧ g z = (a * f z + b) / (c * f z + d) :=
      Filter.Eventually.and (hU.mem_nhds hz₀) hfg_ev
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
    filter_upwards [ball_mem_nhds z₀ hr] with z hz
    have hfz_an : AnalyticAt ℂ f z := hfan_f z (hball z hz).1
    have hg_eq : g =ᶠ[𝓝 z] fun w ↦ (a * f w + b) / (c * f w + d) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact (hball w hw).2.2
    rw [hg_eq.schwarzian_eq, TauCeti.schwarzian_moebius hdet hfz_an (hball z hz).2.1]

/-- Global complex Möbius invariance: if `f, g` are holomorphic with nonvanishing derivatives on
an open connected set `U ⊆ ℂ`, then `TauCeti.schwarzian f = TauCeti.schwarzian g` on `U` if and
only if `g` is a nondegenerate Möbius postcomposition of `f` on `U`. -/
theorem schwarzian_eq_iff_moebius_complex {U : Set ℂ} (hU : IsOpen U) (hIc : IsConnected U)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hf' : ∀ z ∈ U, deriv f z ≠ 0) (hg' : ∀ z ∈ U, deriv g z ≠ 0) :
    (∀ z ∈ U, TauCeti.schwarzian f z = TauCeti.schwarzian g z) ↔
      ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
        ∀ z ∈ U, c * f z + d ≠ 0 ∧ g z = (a * f z + b) / (c * f z + d) := by
  have hfan_f : AnalyticOnNhd ℂ f U := hf.analyticOnNhd hU
  have hfan_g : AnalyticOnNhd ℂ g U := hg.analyticOnNhd hU
  constructor
  · intro hS
    obtain ⟨z₀, hz₀⟩ := hIc.nonempty
    have hS_ev : ∀ᶠ z in 𝓝 z₀, TauCeti.schwarzian f z = TauCeti.schwarzian g z := by
      filter_upwards [hU.mem_nhds hz₀] with z hz
      exact hS z hz
    obtain ⟨a, b, c, d, hdet, hfg_ev⟩ :=
      (schwarzian_eq_iff_moebius_complex_nhds hU hf hg hz₀ (hf' z₀ hz₀) (hg' z₀ hz₀)).mp hS_ev
    have h_eq : ∀ z ∈ U, g z * (c * f z + d) = a * f z + b := by
      have hlhs : AnalyticOnNhd ℂ (fun z ↦ g z * (c * f z + d)) U :=
        hfan_g.mul ((analyticOnNhd_const.mul hfan_f).add analyticOnNhd_const)
      have hrhs : AnalyticOnNhd ℂ (fun z ↦ a * f z + b) U :=
        (analyticOnNhd_const.mul hfan_f).add analyticOnNhd_const
      have hev_eq : (fun z ↦ g z * (c * f z + d)) =ᶠ[𝓝 z₀] fun z ↦ a * f z + b := by
        filter_upwards [hfg_ev] with z hz
        rw [hz.2, div_mul_cancel₀ _ hz.1]
      exact fun z hz ↦ hlhs.eqOn_of_preconnected_of_eventuallyEq hrhs hIc.isPreconnected
        hz₀ hev_eq hz
    have hden_U : ∀ z ∈ U, c * f z + d ≠ 0 := by
      intro z hz hden0
      have hnum0 : a * f z + b = 0 := by
        have h := h_eq z hz
        rw [hden0, mul_zero] at h
        exact h.symm
      by_cases hc : c = 0
      · subst hc
        simp only [zero_mul, zero_add] at hden0
        rw [hden0, mul_zero, zero_sub, mul_zero, neg_zero] at hdet
        exact hdet rfl
      · have hfz_eq : f z = -d / c :=
          eq_div_of_mul_eq hc (by linear_combination add_eq_zero_iff_eq_neg.mp hden0)
        have hnum_sub : a * (-d / c) + b = 0 := by rw [← hfz_eq]; exact hnum0
        have hdet0 : a * d - b * c = 0 := by
          have hmul : (a * (-d / c) + b) * c = 0 := by rw [hnum_sub, zero_mul]
          field_simp [hc] at hmul
          linear_combination -hmul
        exact hdet hdet0
    refine ⟨a, b, c, d, hdet, fun z hz ↦ ⟨hden_U z hz, ?_⟩⟩
    exact eq_div_of_mul_eq (hden_U z hz) (h_eq z hz)
  · rintro ⟨a, b, c, d, hdet, hfg⟩ z hz
    have hfz_an : AnalyticAt ℂ f z := hfan_f z hz
    have hg_eq : g =ᶠ[𝓝 z] fun w ↦ (a * f w + b) / (c * f w + d) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact (hfg w hw).2
    rw [hg_eq.schwarzian_eq, TauCeti.schwarzian_moebius hdet hfz_an (hfg z hz).1]

end ODE
