/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Analysis.ODE.Sturm
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.Wirtinger
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Carathéodory Sturm–Liouville Equations, 1D Dirichlet Poincaré, and $L^1$ Lyapunov–Rapoport Bounds

Domain-agnostic infrastructure for first-order Carathéodory Sturm–Liouville equations
`(p y')' + Q y = 0` with `L¹` coefficients `(p⁻¹, Q)` on compact intervals `[a, b]`, together with
the sharp one-dimensional Dirichlet Poincaré inequality and the classical `L¹` Lyapunov and Rapoport
oscillation lower bounds:

1. **Carathéodory Sturm–Liouville systems**: `ODE.IsCaratheodoryQuasiSLSolOn` for
   `(p⁻¹ : L¹([a, b]))` and `Q ∈ L¹([a, b])` with values in a normed field `K` satisfying
   `[NormedAlgebra ℝ K]` (covering both `ℝ` and `ℂ`), linearity (`zero`, `smul`, `add`, `sub`,
   `neg`, `star`, `re`, `im`), compatibility bridge from `ODE.IsSturmLiouvilleSolOn`, two-sided
   `L¹`-Grönwall Cauchy uniqueness (`ODE.eq_zero_on_Icc_of_isCaratheodoryQuasiSLSolOn`), zero
   simplicity, and compactness finiteness of the zero set
   (`ODE.finite_zeros_of_isCaratheodoryQuasiSLSolOn`, plus interior-zero enumeration).
2. **Sharp 1D Dirichlet Poincaré inequality**: `ODE.integral_sq_le_of_zero_endpoints_of_ac` and
   `ODE.integral_sq_le_of_zero_endpoints`, derived from `TauCeti.integral_norm_sub_average_sq_le`
   via odd reflection across the left endpoint.
3. **`L¹` Lyapunov and Rapoport inequalities**: `ODE.lyapunov_ineq_caratheodory`,
   `ODE.lyapunov_ineq_caratheodory_subinterval`, `ODE.rapoport_ineq_caratheodory`, and
   `ODE.rapoport_ineq_caratheodory_of_ncard`, proving
   `4 * (n + 1)² / (b - a) ≤ ∫ x in a..b, max (Q x) 0` when `y` vanishes at `a`, `b`, and `n`
   interior points.
4. **Concrete `[Nontrivial]` witnesses on `ℝ`**: harmonic oscillators `sin ((n + 1) x)` on
   `[0, π]` (including sharp Poincaré equality at `sin x`) and negative non-oscillation
   witnesses for constant `1` and `y'' - y = 0`.

## Main declarations

* `ODE.IsCaratheodoryQuasiSLSolOn`, `ODE.isCaratheodoryQuasiSLSolOn_def`,
  `ODE.isCaratheodoryQuasiSLSolOn_iff`, `ODE.IsCaratheodoryQuasiSLSolOn.le`,
  `ODE.IsCaratheodoryQuasiSLSolOn.integrableOn_inv_p`,
  `ODE.IsCaratheodoryQuasiSLSolOn.integrableOn_Q`,
  `ODE.IsCaratheodoryQuasiSLSolOn.continuousOn_left`,
  `ODE.IsCaratheodoryQuasiSLSolOn.continuousOn_right`,
  `ODE.IsCaratheodoryQuasiSLSolOn.eq_add_intervalIntegral_left`,
  `ODE.IsCaratheodoryQuasiSLSolOn.eq_sub_intervalIntegral_right`,
  `ODE.IsCaratheodoryQuasiSLSolOn.absolutelyContinuousOnInterval_left`,
  `ODE.IsCaratheodoryQuasiSLSolOn.absolutelyContinuousOnInterval_right`,
  `ODE.IsCaratheodoryQuasiSLSolOn.ae_hasDerivAt_left`,
  `ODE.IsCaratheodoryQuasiSLSolOn.ae_hasDerivAt_right`.
* `ODE.isCaratheodoryQuasiSLSolOn_zero`, `ODE.IsCaratheodoryQuasiSLSolOn.smul`,
  `ODE.IsCaratheodoryQuasiSLSolOn.neg`, `ODE.IsCaratheodoryQuasiSLSolOn.add`,
  `ODE.IsCaratheodoryQuasiSLSolOn.sub`, `ODE.IsCaratheodoryQuasiSLSolOn.star`,
  `ODE.IsCaratheodoryQuasiSLSolOn.re`, `ODE.IsCaratheodoryQuasiSLSolOn.im`,
  `ODE.IsCaratheodoryQuasiSLSolOn.mono`,
  `ODE.IsSturmLiouvilleSolOn.isCaratheodoryQuasiSLSolOn`.
* `ODE.eq_zero_on_Icc_of_isCaratheodoryQuasiSLSolOn`,
  `ODE.eq_on_Icc_of_isCaratheodoryQuasiSLSolOn`,
  `ODE.caratheodoryQuasiSL_quasiDeriv_ne_zero_of_eq_zero`,
  `ODE.finite_zeros_of_isCaratheodoryQuasiSLSolOn`,
  `ODE.exists_strictMono_interiorZeros_of_isCaratheodoryQuasiSLSolOn`.
* `ODE.integral_sq_le_of_zero_endpoints_of_ac`, `ODE.integral_sq_le_of_zero_endpoints`.
* `ODE.lyapunov_ineq_caratheodory`, `ODE.lyapunov_ineq_caratheodory_subinterval`,
  `ODE.rapoport_ineq_caratheodory`, `ODE.rapoport_ineq_caratheodory_of_ncard`.
* `ODE.isCaratheodoryQuasiSLSolOn_sin_cos`, `ODE.isCaratheodoryQuasiSLSolOn_sin_nat_mul`,
  `ODE.poincare_eq_sin_witness`, `ODE.lyapunov_sin_witness`, `ODE.rapoport_sin_witness`,
  `ODE.not_isCaratheodoryQuasiSLSolOn_const_one`, `ODE.not_exists_dirichlet_sub_witness`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace ODE

/-! ### 1. Carathéodory Sturm–Liouville Quasi-Derivative Systems -/

section CaratheodorySLDefs

variable {K : Type*} [NormedField K] [NormedAlgebra ℝ K]

/-- First-order Carathéodory integral formulation of the Sturm–Liouville equation
`(p y')' + Q y = 0` on `[a, b]` with `K`-valued trajectory `(y, y₁)` (where `y₁` represents the
quasi-derivative `p y'`), requiring `a ≤ b`, `p⁻¹ ∈ L¹([a, b])`, `Q ∈ L¹([a, b])`, continuity of
`y` and `y₁` on `[a, b]`, and the coupled integral equations
`y(t) = y(a) + ∫_{a}^{t} (p(s))⁻¹ • y₁(s) ds` and
`y₁(t) = y₁(a) - ∫_{a}^{t} Q(s) • y(s) ds` for all `t ∈ [a, b]`. -/
def IsCaratheodoryQuasiSLSolOn (p Q : ℝ → ℝ) (y y₁ : ℝ → K) (a b : ℝ) : Prop :=
  a ≤ b ∧ IntegrableOn (fun s ↦ (p s)⁻¹) (Icc a b) ∧ IntegrableOn Q (Icc a b) ∧
    ContinuousOn y (Icc a b) ∧ ContinuousOn y₁ (Icc a b) ∧
    (∀ t ∈ Icc a b, y t = y a + ∫ s in a..t, (p s)⁻¹ • y₁ s) ∧
    (∀ t ∈ Icc a b, y₁ t = y₁ a - ∫ s in a..t, Q s • y s)

/-- Definitional unfolding of `ODE.IsCaratheodoryQuasiSLSolOn`. -/
theorem isCaratheodoryQuasiSLSolOn_def (p Q : ℝ → ℝ) (y y₁ : ℝ → K) (a b : ℝ) :
    IsCaratheodoryQuasiSLSolOn p Q y y₁ a b =
      (a ≤ b ∧ IntegrableOn (fun s ↦ (p s)⁻¹) (Icc a b) ∧ IntegrableOn Q (Icc a b) ∧
        ContinuousOn y (Icc a b) ∧ ContinuousOn y₁ (Icc a b) ∧
        (∀ t ∈ Icc a b, y t = y a + ∫ s in a..t, (p s)⁻¹ • y₁ s) ∧
        (∀ t ∈ Icc a b, y₁ t = y₁ a - ∫ s in a..t, Q s • y s)) := rfl

/-- Characterization of `ODE.IsCaratheodoryQuasiSLSolOn`. -/
@[simp, grind =]
theorem isCaratheodoryQuasiSLSolOn_iff {p Q : ℝ → ℝ} {y y₁ : ℝ → K} {a b : ℝ} :
    IsCaratheodoryQuasiSLSolOn p Q y y₁ a b ↔
      a ≤ b ∧ IntegrableOn (fun s ↦ (p s)⁻¹) (Icc a b) ∧ IntegrableOn Q (Icc a b) ∧
        ContinuousOn y (Icc a b) ∧ ContinuousOn y₁ (Icc a b) ∧
        (∀ t ∈ Icc a b, y t = y a + ∫ s in a..t, (p s)⁻¹ • y₁ s) ∧
        (∀ t ∈ Icc a b, y₁ t = y₁ a - ∫ s in a..t, Q s • y s) := Iff.rfl

section Accessors

variable {p Q : ℝ → ℝ} {y y₁ z z₁ : ℝ → K} {a b c d : ℝ}

/-- Endpoint order `a ≤ b` from `ODE.IsCaratheodoryQuasiSLSolOn`. -/
theorem IsCaratheodoryQuasiSLSolOn.le (h : IsCaratheodoryQuasiSLSolOn p Q y y₁ a b) : a ≤ b := h.1

/-- `L¹([a, b])` integrability of `s ↦ (p s)⁻¹`. -/
theorem IsCaratheodoryQuasiSLSolOn.integrableOn_inv_p
    (h : IsCaratheodoryQuasiSLSolOn p Q y y₁ a b) :
    IntegrableOn (fun s ↦ (p s)⁻¹) (Icc a b) := h.2.1

/-- `L¹([a, b])` integrability of `Q`. -/
theorem IsCaratheodoryQuasiSLSolOn.integrableOn_Q (h : IsCaratheodoryQuasiSLSolOn p Q y y₁ a b) :
    IntegrableOn Q (Icc a b) := h.2.2.1

/-- Continuity of `y` on `[a, b]`. -/
theorem IsCaratheodoryQuasiSLSolOn.continuousOn_left (h : IsCaratheodoryQuasiSLSolOn p Q y y₁ a b) :
    ContinuousOn y (Icc a b) := h.2.2.2.1

/-- Continuity of the quasi-derivative `y₁` on `[a, b]`. -/
theorem IsCaratheodoryQuasiSLSolOn.continuousOn_right
    (h : IsCaratheodoryQuasiSLSolOn p Q y y₁ a b) :
    ContinuousOn y₁ (Icc a b) := h.2.2.2.2.1

/-- Forward integral identity for `y` on `[a, b]`. -/
theorem IsCaratheodoryQuasiSLSolOn.eq_add_intervalIntegral_left
    (h : IsCaratheodoryQuasiSLSolOn p Q y y₁ a b) {t : ℝ} (ht : t ∈ Icc a b) :
    y t = y a + ∫ s in a..t, (p s)⁻¹ • y₁ s := h.2.2.2.2.2.1 t ht

/-- Forward integral identity for `y₁` on `[a, b]`. -/
theorem IsCaratheodoryQuasiSLSolOn.eq_sub_intervalIntegral_right
    (h : IsCaratheodoryQuasiSLSolOn p Q y y₁ a b) {t : ℝ} (ht : t ∈ Icc a b) :
    y₁ t = y₁ a - ∫ s in a..t, Q s • y s := h.2.2.2.2.2.2 t ht

private lemma integrableOn_smul_continuousOn_Icc {g : ℝ → ℝ} {u : ℝ → K} {a b : ℝ}
    (hg : IntegrableOn g (Icc a b)) (hu : ContinuousOn u (Icc a b)) :
    IntegrableOn (fun s ↦ g s • u s) (Icc a b) :=
  hg.smul_continuousOn hu isCompact_Icc

private lemma intervalIntegrable_of_integrableOn_Icc_sub {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {a b c d : ℝ} (hg : IntegrableOn g (Icc a b))
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) :
    IntervalIntegrable g volume c d := by
  rcases le_total c d with hcd | hdc
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr
      (hg.mono_set (Icc_subset_Icc hc.1 hd.2))
  · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hdc).mpr
      (hg.mono_set (Icc_subset_Icc hd.1 hc.2))).symm

/-- Integrability of `s ↦ (p s)⁻¹ • y₁ s` on `[a, b]`. -/
theorem IsCaratheodoryQuasiSLSolOn.integrableOn_inv_p_smul
    (h : IsCaratheodoryQuasiSLSolOn p Q y y₁ a b) :
    IntegrableOn (fun s ↦ (p s)⁻¹ • y₁ s) (Icc a b) :=
  integrableOn_smul_continuousOn_Icc h.integrableOn_inv_p h.continuousOn_right

/-- Integrability of `s ↦ Q s • y s` on `[a, b]`. -/
theorem IsCaratheodoryQuasiSLSolOn.integrableOn_Q_smul
    (h : IsCaratheodoryQuasiSLSolOn p Q y y₁ a b) :
    IntegrableOn (fun s ↦ Q s • y s) (Icc a b) :=
  integrableOn_smul_continuousOn_Icc h.integrableOn_Q h.continuousOn_left

/-- Subinterval integral equation for `y` between arbitrary `c, d ∈ [a, b]`. -/
theorem IsCaratheodoryQuasiSLSolOn.sub_eq_intervalIntegral_left
    (h : IsCaratheodoryQuasiSLSolOn p Q y y₁ a b) {c d : ℝ} (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) :
    y d - y c = ∫ s in c..d, (p s)⁻¹ • y₁ s := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr h.le
  have hi₁ := intervalIntegrable_of_integrableOn_Icc_sub h.integrableOn_inv_p_smul ha hc
  have hi₂ := intervalIntegrable_of_integrableOn_Icc_sub h.integrableOn_inv_p_smul hc hd
  have hadd := intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂
  rw [h.eq_add_intervalIntegral_left hc, h.eq_add_intervalIntegral_left hd, ← hadd]
  abel

/-- Subinterval integral equation for `y₁` between arbitrary `c, d ∈ [a, b]`. -/
theorem IsCaratheodoryQuasiSLSolOn.sub_eq_intervalIntegral_right
    (h : IsCaratheodoryQuasiSLSolOn p Q y y₁ a b) {c d : ℝ} (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) :
    y₁ d - y₁ c = -∫ s in c..d, Q s • y s := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr h.le
  have hi₁ := intervalIntegrable_of_integrableOn_Icc_sub h.integrableOn_Q_smul ha hc
  have hi₂ := intervalIntegrable_of_integrableOn_Icc_sub h.integrableOn_Q_smul hc hd
  have hadd := intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂
  rw [h.eq_sub_intervalIntegral_right hc, h.eq_sub_intervalIntegral_right hd, ← hadd]
  abel

/-- Restriction of a Carathéodory Sturm–Liouville solution to a subinterval `[c, d] ⊆ [a, b]`
with `c ≤ d`. -/
theorem IsCaratheodoryQuasiSLSolOn.mono (h : IsCaratheodoryQuasiSLSolOn p Q y y₁ a b)
    (hcd : c ≤ d) (hca : a ≤ c) (hdb : d ≤ b) :
    IsCaratheodoryQuasiSLSolOn p Q y y₁ c d := by
  have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hca hdb
  have hc : c ∈ Icc a b := hsub (left_mem_Icc.mpr hcd)
  refine ⟨hcd, h.integrableOn_inv_p.mono_set hsub, h.integrableOn_Q.mono_set hsub,
    h.continuousOn_left.mono hsub, h.continuousOn_right.mono hsub, ?_, ?_⟩
  · intro t ht
    have hdiff := h.sub_eq_intervalIntegral_left hc (hsub ht)
    exact eq_add_of_sub_eq' hdiff
  · intro t ht
    have hdiff := h.sub_eq_intervalIntegral_right hc (hsub ht)
    rw [sub_eq_iff_eq_add] at hdiff
    rw [hdiff]
    abel

section Complete

variable [CompleteSpace K]

/-- Absolute continuity of `y` on `[a, b]` for a Carathéodory Sturm–Liouville solution. -/
theorem IsCaratheodoryQuasiSLSolOn.absolutelyContinuousOnInterval_left
    (h : IsCaratheodoryQuasiSLSolOn p Q y y₁ a b) :
    AbsolutelyContinuousOnInterval y a b :=
  ((absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral h.le
    h.integrableOn_inv_p_smul).mpr fun _ ht ↦ h.eq_add_intervalIntegral_left ht).1

/-- Absolute continuity of the quasi-derivative `y₁` on `[a, b]`. -/
theorem IsCaratheodoryQuasiSLSolOn.absolutelyContinuousOnInterval_right
    (h : IsCaratheodoryQuasiSLSolOn p Q y y₁ a b) :
    AbsolutelyContinuousOnInterval y₁ a b := by
  have hneg_int : IntegrableOn (fun s ↦ -(Q s • y s)) (Icc a b) := h.integrableOn_Q_smul.neg
  refine ((absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral h.le
    hneg_int).mpr fun t ht ↦ ?_).1
  rw [intervalIntegral.integral_neg, ← sub_eq_add_neg]
  exact h.eq_sub_intervalIntegral_right ht

/-- Almost-everywhere differentiability `HasDerivAt y ((p t)⁻¹ • y₁ t) t` on `[a, b]`. -/
theorem IsCaratheodoryQuasiSLSolOn.ae_hasDerivAt_left
    (h : IsCaratheodoryQuasiSLSolOn p Q y y₁ a b) :
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt y ((p t)⁻¹ • y₁ t) t :=
  ((absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral h.le
    h.integrableOn_inv_p_smul).mpr fun _ ht ↦ h.eq_add_intervalIntegral_left ht).2

/-- Almost-everywhere differentiability `HasDerivAt y₁ (-(Q t • y t)) t` on `[a, b]`. -/
theorem IsCaratheodoryQuasiSLSolOn.ae_hasDerivAt_right
    (h : IsCaratheodoryQuasiSLSolOn p Q y y₁ a b) :
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt y₁ (-(Q t • y t)) t := by
  have hneg_int : IntegrableOn (fun s ↦ -(Q s • y s)) (Icc a b) := h.integrableOn_Q_smul.neg
  refine ((absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral h.le
    hneg_int).mpr fun t ht ↦ ?_).2
  rw [intervalIntegral.integral_neg, ← sub_eq_add_neg]
  exact h.eq_sub_intervalIntegral_right ht

end Complete

end Accessors

section LinearClosure

variable {p Q : ℝ → ℝ} {y y₁ z z₁ : ℝ → K} {a b : ℝ}

/-- The zero pair `(0, 0)` solves the Carathéodory Sturm–Liouville system on `[a, b]` whenever
`a ≤ b`, `p⁻¹ ∈ L¹([a, b])`, and `Q ∈ L¹([a, b])`. -/
theorem isCaratheodoryQuasiSLSolOn_zero (hab : a ≤ b)
    (hp : IntegrableOn (fun s ↦ (p s)⁻¹) (Icc a b)) (hQ : IntegrableOn Q (Icc a b)) :
    IsCaratheodoryQuasiSLSolOn p Q (fun _ ↦ (0 : K)) (fun _ ↦ (0 : K)) a b :=
  ⟨hab, hp, hQ, continuousOn_const, continuousOn_const,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Scalar multiplication of a Carathéodory Sturm–Liouville solution `(y, y₁)` by `c : K`. -/
theorem IsCaratheodoryQuasiSLSolOn.smul
    (h : IsCaratheodoryQuasiSLSolOn p Q y y₁ a b) (c : K) :
    IsCaratheodoryQuasiSLSolOn p Q (fun t ↦ c * y t) (fun t ↦ c * y₁ t) a b := by
  refine ⟨h.le, h.integrableOn_inv_p, h.integrableOn_Q,
    continuousOn_const.mul h.continuousOn_left, continuousOn_const.mul h.continuousOn_right,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hsm : (fun s ↦ (p s)⁻¹ • (c * y₁ s)) = fun s ↦ c * ((p s)⁻¹ • y₁ s) := by
      ext s; rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm]
    rw [hsm, intervalIntegral.integral_const_mul, ← mul_add, ← h.eq_add_intervalIntegral_left ht]
  · have hsm : (fun s ↦ Q s • (c * y s)) = fun s ↦ c * (Q s • y s) := by
      ext s; rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm]
    rw [hsm, intervalIntegral.integral_const_mul, ← mul_sub, ← h.eq_sub_intervalIntegral_right ht]

/-- Negation of a Carathéodory Sturm–Liouville solution `(y, y₁)`. -/
theorem IsCaratheodoryQuasiSLSolOn.neg (h : IsCaratheodoryQuasiSLSolOn p Q y y₁ a b) :
    IsCaratheodoryQuasiSLSolOn p Q (fun t ↦ -y t) (fun t ↦ -y₁ t) a b := by
  refine ⟨h.le, h.integrableOn_inv_p, h.integrableOn_Q,
    h.continuousOn_left.neg, h.continuousOn_right.neg, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simp_rw [smul_neg, intervalIntegral.integral_neg, ← neg_add]
    exact congrArg Neg.neg (h.eq_add_intervalIntegral_left ht)
  · simp_rw [smul_neg, intervalIntegral.integral_neg]
    have hsub := congrArg Neg.neg (h.eq_sub_intervalIntegral_right ht)
    rw [neg_sub] at hsub
    rw [hsub]
    abel

/-- Pointwise sum of two Carathéodory Sturm–Liouville solutions `(y, y₁)` and `(z, z₁)`. -/
theorem IsCaratheodoryQuasiSLSolOn.add (hy : IsCaratheodoryQuasiSLSolOn p Q y y₁ a b)
    (hz : IsCaratheodoryQuasiSLSolOn p Q z z₁ a b) :
    IsCaratheodoryQuasiSLSolOn p Q (fun t ↦ y t + z t) (fun t ↦ y₁ t + z₁ t) a b := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hy.le
  refine ⟨hy.le, hy.integrableOn_inv_p, hy.integrableOn_Q,
    hy.continuousOn_left.add hz.continuousOn_left,
    hy.continuousOn_right.add hz.continuousOn_right, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hiy := intervalIntegrable_of_integrableOn_Icc_sub hy.integrableOn_inv_p_smul ha ht
    have hiz := intervalIntegrable_of_integrableOn_Icc_sub hz.integrableOn_inv_p_smul ha ht
    simp_rw [smul_add, intervalIntegral.integral_add hiy hiz]
    rw [hy.eq_add_intervalIntegral_left ht, hz.eq_add_intervalIntegral_left ht]
    abel
  · have hiy := intervalIntegrable_of_integrableOn_Icc_sub hy.integrableOn_Q_smul ha ht
    have hiz := intervalIntegrable_of_integrableOn_Icc_sub hz.integrableOn_Q_smul ha ht
    simp_rw [smul_add, intervalIntegral.integral_add hiy hiz]
    rw [hy.eq_sub_intervalIntegral_right ht, hz.eq_sub_intervalIntegral_right ht]
    abel

/-- Pointwise difference of two Carathéodory Sturm–Liouville solutions `(y, y₁)` and `(z, z₁)`. -/
theorem IsCaratheodoryQuasiSLSolOn.sub (hy : IsCaratheodoryQuasiSLSolOn p Q y y₁ a b)
    (hz : IsCaratheodoryQuasiSLSolOn p Q z z₁ a b) :
    IsCaratheodoryQuasiSLSolOn p Q (fun t ↦ y t - z t) (fun t ↦ y₁ t - z₁ t) a b := by
  simpa only [sub_eq_add_neg] using hy.add hz.neg

end LinearClosure

section ComplexAndRealBridge

/-- Complex conjugation preserves `ODE.IsCaratheodoryQuasiSLSolOn` for `ℂ`-valued solutions. -/
theorem IsCaratheodoryQuasiSLSolOn.star {p Q : ℝ → ℝ} {y y₁ : ℝ → ℂ} {a b : ℝ}
    (h : IsCaratheodoryQuasiSLSolOn p Q y y₁ a b) :
    IsCaratheodoryQuasiSLSolOn p Q (fun t ↦ Star.star (y t)) (fun t ↦ Star.star (y₁ t)) a b := by
  refine ⟨h.le, h.integrableOn_inv_p, h.integrableOn_Q,
    continuous_star.comp_continuousOn h.continuousOn_left,
    continuous_star.comp_continuousOn h.continuousOn_right, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hsm : (fun s ↦ (p s)⁻¹ • Star.star (y₁ s)) =
        fun s ↦ Star.star ((p s)⁻¹ • y₁ s) :=
      funext fun s ↦ by
        simpa only [RCLike.star_def] using (RCLike.conj_smul (p s)⁻¹ (y₁ s)).symm
    have hconj : Star.star (∫ s in a..t, (p s)⁻¹ • y₁ s) =
        ∫ s in a..t, Star.star ((p s)⁻¹ • y₁ s) := by
      simpa only [RCLike.star_def] using
        (intervalIntegral.intervalIntegral_conj
          (f := fun s ↦ (p s)⁻¹ • y₁ s) (a := a) (b := t) (μ := volume)).symm
    have heq : Star.star (y t) =
        Star.star (y a) + Star.star (∫ s in a..t, (p s)⁻¹ • y₁ s) := by
      calc Star.star (y t) = Star.star (y a + ∫ s in a..t, (p s)⁻¹ • y₁ s) :=
            congrArg (Star.star : ℂ → ℂ) (h.eq_add_intervalIntegral_left ht)
        _ = Star.star (y a) + Star.star (∫ s in a..t, (p s)⁻¹ • y₁ s) :=
            star_add _ _
    change Star.star (y t) = Star.star (y a) + ∫ s in a..t, (p s)⁻¹ • Star.star (y₁ s)
    rw [heq, hconj, hsm]
  · have hsm : (fun s ↦ Q s • Star.star (y s)) = fun s ↦ Star.star (Q s • y s) :=
      funext fun s ↦ by
        simpa only [RCLike.star_def] using (RCLike.conj_smul (Q s) (y s)).symm
    have hconj : Star.star (∫ s in a..t, Q s • y s) =
        ∫ s in a..t, Star.star (Q s • y s) := by
      simpa only [RCLike.star_def] using
        (intervalIntegral.intervalIntegral_conj
          (f := fun s ↦ Q s • y s) (a := a) (b := t) (μ := volume)).symm
    have heq : Star.star (y₁ t) =
        Star.star (y₁ a) - Star.star (∫ s in a..t, Q s • y s) := by
      calc Star.star (y₁ t) = Star.star (y₁ a - ∫ s in a..t, Q s • y s) :=
            congrArg (Star.star : ℂ → ℂ) (h.eq_sub_intervalIntegral_right ht)
        _ = Star.star (y₁ a) - Star.star (∫ s in a..t, Q s • y s) :=
            star_sub _ _
    change Star.star (y₁ t) = Star.star (y₁ a) - ∫ s in a..t, Q s • Star.star (y s)
    rw [heq, hconj, hsm]

/-- Real-part projection of a complex Carathéodory Sturm–Liouville solution solves the same real
equation on `[a, b]`. -/
theorem IsCaratheodoryQuasiSLSolOn.re {p Q : ℝ → ℝ} {y y₁ : ℝ → ℂ} {a b : ℝ}
    (h : IsCaratheodoryQuasiSLSolOn p Q y y₁ a b) :
    IsCaratheodoryQuasiSLSolOn p Q (fun t ↦ (y t).re) (fun t ↦ (y₁ t).re) a b := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr h.le
  refine ⟨h.le, h.integrableOn_inv_p, h.integrableOn_Q,
    Complex.continuous_re.comp_continuousOn h.continuousOn_left,
    Complex.continuous_re.comp_continuousOn h.continuousOn_right, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hi := intervalIntegrable_of_integrableOn_Icc_sub h.integrableOn_inv_p_smul ha ht
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm hi
    have hsm : (fun s ↦ (p s)⁻¹ • (y₁ s).re) = fun s ↦ Complex.reCLM ((p s)⁻¹ • y₁ s) := by
      ext s; simp [smul_eq_mul]
    rw [hsm, hcomm]
    calc (y t).re = (y a + ∫ s in a..t, (p s)⁻¹ • y₁ s).re :=
          congrArg Complex.re (h.eq_add_intervalIntegral_left ht)
      _ = (y a).re + Complex.reCLM (∫ s in a..t, (p s)⁻¹ • y₁ s) := by simp
  · have hi := intervalIntegrable_of_integrableOn_Icc_sub h.integrableOn_Q_smul ha ht
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm hi
    have hsm : (fun s ↦ Q s • (y s).re) = fun s ↦ Complex.reCLM (Q s • y s) := by
      ext s; simp [smul_eq_mul]
    rw [hsm, hcomm]
    calc (y₁ t).re = (y₁ a - ∫ s in a..t, Q s • y s).re :=
          congrArg Complex.re (h.eq_sub_intervalIntegral_right ht)
      _ = (y₁ a).re - Complex.reCLM (∫ s in a..t, Q s • y s) := by simp

/-- Imaginary-part projection of a complex Carathéodory Sturm–Liouville solution solves the same
real equation on `[a, b]`. -/
theorem IsCaratheodoryQuasiSLSolOn.im {p Q : ℝ → ℝ} {y y₁ : ℝ → ℂ} {a b : ℝ}
    (h : IsCaratheodoryQuasiSLSolOn p Q y y₁ a b) :
    IsCaratheodoryQuasiSLSolOn p Q (fun t ↦ (y t).im) (fun t ↦ (y₁ t).im) a b := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr h.le
  refine ⟨h.le, h.integrableOn_inv_p, h.integrableOn_Q,
    Complex.continuous_im.comp_continuousOn h.continuousOn_left,
    Complex.continuous_im.comp_continuousOn h.continuousOn_right, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hi := intervalIntegrable_of_integrableOn_Icc_sub h.integrableOn_inv_p_smul ha ht
    have hcomm := Complex.imCLM.intervalIntegral_comp_comm hi
    have hsm : (fun s ↦ (p s)⁻¹ • (y₁ s).im) = fun s ↦ Complex.imCLM ((p s)⁻¹ • y₁ s) := by
      ext s; simp [smul_eq_mul]
    rw [hsm, hcomm]
    calc (y t).im = (y a + ∫ s in a..t, (p s)⁻¹ • y₁ s).im :=
          congrArg Complex.im (h.eq_add_intervalIntegral_left ht)
      _ = (y a).im + Complex.imCLM (∫ s in a..t, (p s)⁻¹ • y₁ s) := by simp
  · have hi := intervalIntegrable_of_integrableOn_Icc_sub h.integrableOn_Q_smul ha ht
    have hcomm := Complex.imCLM.intervalIntegral_comp_comm hi
    have hsm : (fun s ↦ Q s • (y s).im) = fun s ↦ Complex.imCLM (Q s • y s) := by
      ext s; simp [smul_eq_mul]
    rw [hsm, hcomm]
    calc (y₁ t).im = (y₁ a - ∫ s in a..t, Q s • y s).im :=
          congrArg Complex.im (h.eq_sub_intervalIntegral_right ht)
      _ = (y₁ a).im - Complex.imCLM (∫ s in a..t, Q s • y s) := by simp

/-- Compatibility bridge: every classical Sturm–Liouville solution `ODE.IsSturmLiouvilleSolOn`
with continuous coefficients `(p, Q)` on `[a, b]` (`a ≤ b`) is a Carathéodory Sturm–Liouville
solution `ODE.IsCaratheodoryQuasiSLSolOn`. -/
theorem IsSturmLiouvilleSolOn.isCaratheodoryQuasiSLSolOn {p Q y y₁ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hQ : ContinuousOn Q (Icc a b))
    (h : IsSturmLiouvilleSolOn p Q y y₁ (Icc a b)) :
    IsCaratheodoryQuasiSLSolOn p Q y y₁ a b := by
  have hpinv : ContinuousOn (fun s ↦ (p s)⁻¹) (Icc a b) :=
    hp.inv₀ fun s hs ↦ h.ne_zero_weight hs
  have hy_cont : ContinuousOn y (Icc a b) := h.continuousOn_left
  have hy₁_cont : ContinuousOn y₁ (Icc a b) := h.continuousOn_right
  have hg₁ : ContinuousOn (fun s ↦ (p s)⁻¹ • y₁ s) (Icc a b) := hpinv.smul hy₁_cont
  have hg₂ : ContinuousOn (fun s ↦ -(Q s • y s)) (Icc a b) := (hQ.smul hy_cont).neg
  refine ⟨hab, hpinv.integrableOn_Icc, hQ.integrableOn_Icc, hy_cont, hy₁_cont, ?_, ?_⟩
  · intro t ht
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have hderiv : ∀ s ∈ Ioo a t, HasDerivAt y ((p s)⁻¹ • y₁ s) s := fun s hs ↦
      ((h.hasDerivWithinAt_left (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
        (Icc_mem_nhds (hs.1) (hs.2.trans_le ht.2))).congr_deriv
        (by rw [smul_eq_mul, div_eq_inv_mul])
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hy_cont.mono hsub) hderiv ((hg₁.mono hsub).intervalIntegrable_of_Icc ht.1)
    linarith
  · intro t ht
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have hderiv : ∀ s ∈ Ioo a t, HasDerivAt y₁ (-(Q s • y s)) s := fun s hs ↦
      ((h.hasDerivWithinAt_right (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
        (Icc_mem_nhds (hs.1) (hs.2.trans_le ht.2))).congr_deriv
        (by rw [smul_eq_mul])
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hy₁_cont.mono hsub) hderiv ((hg₂.mono hsub).intervalIntegrable_of_Icc ht.1)
    rw [intervalIntegral.integral_neg] at hint
    linarith

end ComplexAndRealBridge

end CaratheodorySLDefs

/-! ### 2. Carathéodory Cauchy Uniqueness, Zero Simplicity, and Finiteness of Zeros -/

section UniquenessAndZeros

variable {K : Type*} [NormedField K] [NormedAlgebra ℝ K]

/-- **Two-sided Cauchy uniqueness for Carathéodory Sturm–Liouville equations.** If `(y, y₁)` solves
`ODE.IsCaratheodoryQuasiSLSolOn p Q y y₁ a b` with `y t₀ = 0` and `y₁ t₀ = 0` at some `t₀ ∈ [a, b]`,
then `y t = 0` and `y₁ t = 0` for all `t ∈ [a, b]`. -/
theorem eq_zero_on_Icc_of_isCaratheodoryQuasiSLSolOn {p Q : ℝ → ℝ} {y y₁ : ℝ → K} {a b t₀ : ℝ}
    (h : IsCaratheodoryQuasiSLSolOn p Q y y₁ a b) (ht₀ : t₀ ∈ Icc a b)
    (hy₀ : y t₀ = 0) (hy₁₀ : y₁ t₀ = 0) :
    ∀ t ∈ Icc a b, y t = 0 ∧ y₁ t = 0 := by
  let u : ℝ → ℝ := fun t ↦ max ‖y t‖ ‖y₁ t‖
  let k : ℝ → ℝ := fun s ↦ |(p s)⁻¹| + |Q s|
  have hu_cont : ContinuousOn u (Icc a b) :=
    continuous_max.comp_continuousOn (h.continuousOn_left.norm.prodMk h.continuousOn_right.norm)
  have hk_int : IntegrableOn k (Icc a b) := h.integrableOn_inv_p.abs.add h.integrableOn_Q.abs
  have hk_nn : ∀ s, 0 ≤ k s := fun s ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hku_int : IntegrableOn (fun s ↦ k s * u s) (Icc a b) :=
    hk_int.mul_continuousOn hu_cont isCompact_Icc
  have hy_sub : ∀ r ∈ Icc a b, y r = ∫ s in t₀..r, (p s)⁻¹ • y₁ s := fun r hr ↦ by
    have hd := h.sub_eq_intervalIntegral_left ht₀ hr
    simpa only [hy₀, sub_zero] using hd
  have hy₁_sub : ∀ r ∈ Icc a b, y₁ r = -∫ s in t₀..r, Q s • y s := fun r hr ↦ by
    have hd := h.sub_eq_intervalIntegral_right ht₀ hr
    simpa only [hy₁₀, sub_zero] using hd
  have hnorm_inv : ∀ s, ‖(p s)⁻¹ • y₁ s‖ ≤ k s * u s := fun s ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    calc |(p s)⁻¹| * ‖y₁ s‖ ≤ k s * ‖y₁ s‖ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) (norm_nonneg _)
      _ ≤ k s * u s := mul_le_mul_of_nonneg_left (le_max_right _ _) (hk_nn s)
  have hnorm_Q : ∀ s, ‖Q s • y s‖ ≤ k s * u s := fun s ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    calc |Q s| * ‖y s‖ ≤ k s * ‖y s‖ :=
          mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_left (abs_nonneg (p s)⁻¹)) (norm_nonneg _)
      _ ≤ k s * u s := mul_le_mul_of_nonneg_left (le_max_left _ _) (hk_nn s)
  intro t ht
  have hu0 : u t = 0 := by
    rcases le_total t₀ t with hle | hle
    · have hsub : Icc t₀ b ⊆ Icc a b := Icc_subset_Icc_left ht₀.1
      have hgr := le_mul_exp_integral_of_le_add_integral_mul_l1 (C := 0) (hu_cont.mono hsub)
        (hk_int.mono_set hsub) (Eventually.of_forall fun _ ↦ hk_nn _)
        (fun r hr ↦ by
          have hrb : r ∈ Icc a b := hsub hr
          have hi_ku := intervalIntegrable_of_integrableOn_Icc_sub hku_int ht₀ hrb
          rw [zero_add]
          refine max_le ?_ ?_
          · rw [hy_sub r hrb]
            exact intervalIntegral.norm_integral_le_of_norm_le hr.1
              (Eventually.of_forall fun s _ ↦ hnorm_inv s) hi_ku
          · rw [hy₁_sub r hrb, norm_neg]
            exact intervalIntegral.norm_integral_le_of_norm_le hr.1
              (Eventually.of_forall fun s _ ↦ hnorm_Q s) hi_ku)
        t ⟨hle, ht.2⟩
      rw [zero_mul] at hgr
      exact le_antisymm hgr (le_max_of_le_left (norm_nonneg _))
    · have hsub : Icc a t₀ ⊆ Icc a b := Icc_subset_Icc_right ht₀.2
      have hgr := le_mul_exp_integral_of_le_add_integral_mul_l1_right (C := 0) (hu_cont.mono hsub)
        (hk_int.mono_set hsub) (Eventually.of_forall fun _ ↦ hk_nn _)
        (fun r hr ↦ by
          have hrb : r ∈ Icc a b := hsub hr
          have hi_ku := intervalIntegrable_of_integrableOn_Icc_sub hku_int hrb ht₀
          rw [zero_add]
          refine max_le ?_ ?_
          · rw [hy_sub r hrb, intervalIntegral.integral_symm, norm_neg]
            exact intervalIntegral.norm_integral_le_of_norm_le hr.2
              (Eventually.of_forall fun s _ ↦ hnorm_inv s) hi_ku
          · rw [hy₁_sub r hrb, intervalIntegral.integral_symm, neg_neg]
            exact intervalIntegral.norm_integral_le_of_norm_le hr.2
              (Eventually.of_forall fun s _ ↦ hnorm_Q s) hi_ku)
        t ⟨ht.1, hle⟩
      rw [zero_mul] at hgr
      exact le_antisymm hgr (le_max_of_le_left (norm_nonneg _))
  exact ⟨norm_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hu0.le) (norm_nonneg _)),
    norm_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hu0.le) (norm_nonneg _))⟩

/-- **Cauchy uniqueness for Carathéodory Sturm–Liouville equations.** Two solutions agreeing in
both value and quasi-derivative at `t₀ ∈ [a, b]` agree everywhere on `[a, b]`. -/
theorem eq_on_Icc_of_isCaratheodoryQuasiSLSolOn {p Q : ℝ → ℝ} {y y₁ z z₁ : ℝ → K} {a b t₀ : ℝ}
    (hy : IsCaratheodoryQuasiSLSolOn p Q y y₁ a b) (hz : IsCaratheodoryQuasiSLSolOn p Q z z₁ a b)
    (ht₀ : t₀ ∈ Icc a b) (h₀ : y t₀ = z t₀) (h₁ : y₁ t₀ = z₁ t₀) :
    ∀ t ∈ Icc a b, y t = z t ∧ y₁ t = z₁ t := fun t ht ↦ by
  obtain ⟨hd, hd₁⟩ := eq_zero_on_Icc_of_isCaratheodoryQuasiSLSolOn (hy.sub hz) ht₀
    (sub_eq_zero.mpr h₀) (sub_eq_zero.mpr h₁) t ht
  exact ⟨sub_eq_zero.mp hd, sub_eq_zero.mp hd₁⟩

/-- **Simplicity of zeros for nontrivial Carathéodory Sturm–Liouville solutions.** If `(y, y₁)` is
not identically zero on `[a, b]`, then at every zero `t₀ ∈ [a, b]` of `y` one has `y₁ t₀ ≠ 0`. -/
theorem caratheodoryQuasiSL_quasiDeriv_ne_zero_of_eq_zero {p Q : ℝ → ℝ} {y y₁ : ℝ → K} {a b t₀ : ℝ}
    (h : IsCaratheodoryQuasiSLSolOn p Q y y₁ a b) (hne : ∃ t ∈ Icc a b, y t ≠ 0)
    (ht₀ : t₀ ∈ Icc a b) (hy₀ : y t₀ = 0) : y₁ t₀ ≠ 0 := fun hy₁₀ ↦ by
  obtain ⟨t, ht, hyt⟩ := hne
  exact hyt (eq_zero_on_Icc_of_isCaratheodoryQuasiSLSolOn h ht₀ hy₀ hy₁₀ t ht).1

/-- **Finiteness of the zero set of a nontrivial Carathéodory Sturm–Liouville solution.** If
`0 < p s` for a.e. `s ∈ [a, b]` and `(y, y₁)` is a nontrivial solution on `[a, b]`, then
`{t ∈ Icc a b | y t = 0}` is finite. -/
theorem finite_zeros_of_isCaratheodoryQuasiSLSolOn {p Q : ℝ → ℝ} {y y₁ : ℝ → K} {a b : ℝ}
    (h : IsCaratheodoryQuasiSLSolOn p Q y y₁ a b) (hp : ∀ᵐ s ∂volume.restrict (Icc a b), 0 < p s)
    (hne : ∃ t ∈ Icc a b, y t ≠ 0) :
    {t ∈ Icc a b | y t = 0}.Finite := by
  by_contra hinf
  have hZ_inf : {t ∈ Icc a b | y t = 0}.Infinite := hinf
  obtain ⟨t₀, ht₀, hacc⟩ :=
    hZ_inf.exists_accPt_cofinite_inf_principal_of_subset_isCompact isCompact_Icc (sep_subset _ _)
  have hy_zero : y t₀ = 0 := by
    have hcl : t₀ ∈ closure {t ∈ Icc a b | y t = 0} :=
      mem_closure_iff_clusterPt.mpr (hacc.mono inf_le_right).clusterPt
    have hZ_closed : IsClosed {t ∈ Icc a b | y t = 0} :=
      h.continuousOn_left.preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_singleton (x := (0 : K)))
    exact (hZ_closed.closure_eq ▸ hcl).2
  have hy₁_ne : y₁ t₀ ≠ 0 := caratheodoryQuasiSL_quasiDeriv_ne_zero_of_eq_zero h hne ht₀ hy_zero
  have hy₁_pos : 0 < ‖y₁ t₀‖ := norm_pos_iff.mpr hy₁_ne
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousWithinAt_iff.mp
    (h.continuousOn_right t₀ ht₀) (‖y₁ t₀‖ / 2) (half_pos hy₁_pos)
  obtain ⟨z, ⟨hz_ball, hz_mem, hyz⟩, hz_ne⟩ :=
    accPt_iff_nhds.mp (hacc.mono inf_le_right) (Metric.ball t₀ δ)
      (Metric.ball_mem_nhds t₀ hδ_pos)
  let u : ℝ := min t₀ z
  let v : ℝ := max t₀ z
  have huv : u < v := by
    rcases lt_or_gt_of_ne hz_ne.symm with hlt | hgt
    · simp only [u, v, min_eq_left hlt.le, max_eq_right hlt.le]; exact hlt
    · simp only [u, v, min_eq_right hgt.le, max_eq_left hgt.le]; exact hgt
  have hu_mem : u ∈ Icc a b := by
    rcases min_cases t₀ z with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [u, h1] <;> assumption
  have hv_mem : v ∈ Icc a b := by
    rcases max_cases t₀ z with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [v, h1] <;> assumption
  have hy_u : y u = 0 := by
    rcases min_cases t₀ z with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [u, h1] <;> assumption
  have hy_v : y v = 0 := by
    rcases max_cases t₀ z with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [v, h1] <;> assumption
  have hint_zero : (∫ s in u..v, (p s)⁻¹ • y₁ s) = 0 := by
    have hsub := h.sub_eq_intervalIntegral_left hu_mem hv_mem
    rw [hy_u, hy_v, sub_self] at hsub
    exact hsub.symm
  by_cases hK : CompleteSpace K
  swap
  · obtain ⟨t, ht, hyt⟩ := hne
    have hsub := h.sub_eq_intervalIntegral_left ht₀ ht
    rw [hy_zero, sub_zero, intervalIntegral, integral_of_not_completeSpace hK,
      integral_of_not_completeSpace hK, sub_self] at hsub
    exact hyt hsub
  have hsub_uv : Icc u v ⊆ Icc a b := Icc_subset_Icc hu_mem.1 hv_mem.2
  have hi_inv : IntervalIntegrable (fun s ↦ (p s)⁻¹) volume u v :=
    intervalIntegrable_of_integrableOn_Icc_sub h.integrableOn_inv_p hu_mem hv_mem
  have hi_err : IntervalIntegrable (fun s ↦ (p s)⁻¹ • (y₁ s - y₁ t₀)) volume u v := by
    have hcont_diff : ContinuousOn (fun s ↦ y₁ s - y₁ t₀) (Icc a b) :=
      h.continuousOn_right.sub continuousOn_const
    exact intervalIntegrable_of_integrableOn_Icc_sub
      (integrableOn_smul_continuousOn_Icc h.integrableOn_inv_p hcont_diff) hu_mem hv_mem
  have hi_main : IntervalIntegrable (fun s ↦ (p s)⁻¹ • y₁ t₀) volume u v :=
    hi_inv.smul_continuousOn continuousOn_const
  have hdecomp : (∫ s in u..v, (p s)⁻¹ • y₁ t₀) = -∫ s in u..v, (p s)⁻¹ • (y₁ s - y₁ t₀) := by
    have hadd : (∫ s in u..v, (p s)⁻¹ • y₁ t₀) + ∫ s in u..v, (p s)⁻¹ • (y₁ s - y₁ t₀) =
        ∫ s in u..v, (p s)⁻¹ • y₁ s := by
      rw [← intervalIntegral.integral_add hi_main hi_err]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [← smul_add, add_sub_cancel]
    rw [hint_zero] at hadd
    exact eq_neg_of_add_eq_zero_left hadd
  have hmain_comm : (∫ s in u..v, (p s)⁻¹ • y₁ t₀) = (∫ s in u..v, (p s)⁻¹) • y₁ t₀ := by
    let L : ℝ →L[ℝ] K := (1 : ℝ →L[ℝ] ℝ).smulRight (y₁ t₀)
    have hL : ∀ r : ℝ, L r = r • y₁ t₀ := fun r ↦ by simp [L]
    simpa only [hL] using L.intervalIntegral_comp_comm hi_inv
  have hp_pos_ae : ∀ᵐ s ∂volume.restrict (Icc u v), 0 < (p s)⁻¹ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_uv hp] with s hs
    exact inv_pos.mpr hs
  have hp_nonneg_ae : ∀ᵐ s ∂volume.restrict (uIoc u v), 0 ≤ (p s)⁻¹ := by
    rw [uIoc_of_le huv.le]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hp_pos_ae] with s hs
    exact hs.le
  have hint_pos : 0 < ∫ s in u..v, (p s)⁻¹ := by
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hp_nonneg_ae hi_inv]
    refine ⟨huv, ?_⟩
    have hIoc_pos : 0 < volume (Ioc u v) := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)
    have hnull : volume (Ioc u v \ (support (fun r ↦ (p r)⁻¹) ∩ Ioc u v)) = 0 := by
      have hae_not : ∀ᵐ s ∂volume.restrict (Ioc u v),
          s ∉ Ioc u v \ (support (fun r ↦ (p r)⁻¹) ∩ Ioc u v) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hp_pos_ae] with s hs hps hmem
        exact hmem.2 ⟨hps.ne', hs⟩
      have hres : volume.restrict (Ioc u v)
          (Ioc u v \ (support (fun r ↦ (p r)⁻¹) ∩ Ioc u v)) = 0 := by
        refine measure_mono_null (fun s hs ↦ ?_) (ae_iff.mp hae_not)
        exact not_not.mpr hs
      simpa only [Measure.restrict_apply' measurableSet_Ioc,
        inter_eq_left.mpr sdiff_subset] using hres
    by_contra hzero
    have hle0 : volume (support (fun r ↦ (p r)⁻¹) ∩ Ioc u v) = 0 :=
      le_antisymm (not_lt.mp hzero) bot_le
    have hsub_u : Ioc u v ⊆
        (support (fun r ↦ (p r)⁻¹) ∩ Ioc u v) ∪
          (Ioc u v \ (support (fun r ↦ (p r)⁻¹) ∩ Ioc u v)) := fun s hs ↦ by
      by_cases hm : s ∈ support (fun r ↦ (p r)⁻¹) ∩ Ioc u v
      · exact Or.inl hm
      · exact Or.inr ⟨hs, hm⟩
    have hle_sum : volume (Ioc u v) ≤ volume (support (fun r ↦ (p r)⁻¹) ∩ Ioc u v) +
        volume (Ioc u v \ (support (fun r ↦ (p r)⁻¹) ∩ Ioc u v)) :=
      (measure_mono hsub_u).trans (measure_union_le _ _)
    rw [hle0, hnull, zero_add] at hle_sum
    exact hIoc_pos.not_ge hle_sum
  have hnorm_bound : ∀ s ∈ Ioc u v, dist s t₀ < δ → ‖(p s)⁻¹ • (y₁ s - y₁ t₀)‖ ≤
      |(p s)⁻¹| * (‖y₁ t₀‖ / 2) := fun s hs hdist ↦ by
    rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left
      (hδ_ball (hsub_uv (Ioc_subset_Icc_self hs)) hdist).le (abs_nonneg _)
  have hdist_all : ∀ s ∈ Ioc u v, dist s t₀ < δ := fun s hs ↦ by
    have hz_d : dist z t₀ < δ := Metric.mem_ball.mp hz_ball
    rw [Real.dist_eq] at hz_d ⊢
    rcases le_total t₀ z with htz | hzt
    · have hs1 : t₀ ≤ s := by simpa [u, min_eq_left htz] using hs.1.le
      have hs2 : s ≤ z := by simpa [v, max_eq_right htz] using hs.2
      rw [abs_of_nonneg (sub_nonneg.mpr hs1)]
      rw [abs_of_nonneg (sub_nonneg.mpr htz)] at hz_d
      linarith
    · have hs1 : z ≤ s := by simpa [u, min_eq_right hzt] using hs.1.le
      have hs2 : s ≤ t₀ := by simpa [v, max_eq_left hzt] using hs.2
      rw [abs_of_nonpos (sub_nonpos.mpr hs2)]
      rw [abs_of_nonpos (sub_nonpos.mpr hzt)] at hz_d
      linarith
  have hpt_ae : ∀ᵐ s, s ∈ Ioc u v → ‖(p s)⁻¹ • (y₁ s - y₁ t₀)‖ ≤ (p s)⁻¹ * (‖y₁ t₀‖ / 2) := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp
      (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hp_pos_ae)] with s hps hs
    have h1 := hnorm_bound s hs (hdist_all s hs)
    rwa [abs_of_pos (hps hs)] at h1
  have hle_final : (∫ s in u..v, (p s)⁻¹) * ‖y₁ t₀‖ ≤
      (∫ s in u..v, (p s)⁻¹) * (‖y₁ t₀‖ / 2) := by
    calc (∫ s in u..v, (p s)⁻¹) * ‖y₁ t₀‖
        = ‖(∫ s in u..v, (p s)⁻¹) • y₁ t₀‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hint_pos]
      _ = ‖-∫ s in u..v, (p s)⁻¹ • (y₁ s - y₁ t₀)‖ := by rw [← hmain_comm, hdecomp]
      _ = ‖∫ s in u..v, (p s)⁻¹ • (y₁ s - y₁ t₀)‖ := norm_neg _
      _ ≤ ∫ s in u..v, (p s)⁻¹ * (‖y₁ t₀‖ / 2) :=
            intervalIntegral.norm_integral_le_of_norm_le huv.le hpt_ae (hi_inv.mul_const _)
      _ = (∫ s in u..v, (p s)⁻¹) * (‖y₁ t₀‖ / 2) := intervalIntegral.integral_mul_const _ _
  nlinarith

/-- **Ordered interior-zero enumeration for Dirichlet Carathéodory Sturm–Liouville solutions.**
If `a < b`, `0 < p` a.e. on `[a, b]`, and `(y, y₁)` is a nontrivial solution on `[a, b]` vanishing
at `a` and `b`, then letting `n := {t ∈ Ioo a b | y t = 0}.ncard`, there exists a strictly
increasing map `z : Fin (n + 2) → ℝ` with `z 0 = a`, `z (Fin.last (n + 1)) = b`, `y (z i) = 0` for
all `i`, and `Set.range (fun i : Fin n ↦ z i.succ.castSucc) = {t ∈ Ioo a b | y t = 0}`. -/
theorem exists_strictMono_interiorZeros_of_isCaratheodoryQuasiSLSolOn {p Q : ℝ → ℝ} {y y₁ : ℝ → K}
    {a b : ℝ} (hab : a < b) (h : IsCaratheodoryQuasiSLSolOn p Q y y₁ a b)
    (hp : ∀ᵐ s ∂volume.restrict (Icc a b), 0 < p s)
    (hne : ∃ t ∈ Icc a b, y t ≠ 0) (hya : y a = 0) (hyb : y b = 0) :
    ∃ z : Fin ({t ∈ Ioo a b | y t = 0}.ncard + 2) → ℝ,
      StrictMono z ∧ z 0 = a ∧ z (Fin.last ({t ∈ Ioo a b | y t = 0}.ncard + 1)) = b ∧
      (∀ i, y (z i) = 0) ∧
      Set.range (fun i : Fin {t ∈ Ioo a b | y t = 0}.ncard ↦ z i.succ.castSucc) =
        {t ∈ Ioo a b | y t = 0} := by
  classical
  set Z : Set ℝ := {t ∈ Ioo a b | y t = 0}
  have hZ_fin : Z.Finite :=
    (finite_zeros_of_isCaratheodoryQuasiSLSolOn h hp hne).subset fun t ht ↦
      ⟨Ioo_subset_Icc_self ht.1, ht.2⟩
  set n : ℕ := Z.ncard
  let S : Finset ℝ := hZ_fin.toFinset
  have hS_card : S.card = n := by
    rw [← Set.ncard_coe_finset S, Finite.coe_toFinset]
  let e : Fin n ↪o ℝ := S.orderEmbOfFin hS_card
  have he_mem : ∀ k : Fin n, e k ∈ Ioo a b ∧ y (e k) = 0 := fun k ↦ by
    have hmem : e k ∈ (S : Set ℝ) := S.orderEmbOfFin_mem hS_card k
    rwa [Finite.coe_toFinset] at hmem
  let z : Fin (n + 2) → ℝ := fun i ↦
    if hi0 : i.val = 0 then a
    else if hin : i.val ≤ n then e ⟨i.val - 1, by omega⟩
    else b
  have hz0 : z 0 = a := by simp [z]
  have hzlast : z (Fin.last (n + 1)) = b := by simp [z]
  have hz_interior : ∀ k : Fin n, z k.succ.castSucc = e k := fun k ↦ by
    have hk_ne : (k.succ.castSucc : Fin (n + 2)).val ≠ 0 := by
      change k.val + 1 ≠ 0; omega
    have hk_le : (k.succ.castSucc : Fin (n + 2)).val ≤ n := by
      change k.val + 1 ≤ n; omega
    dsimp only [z]
    rw [dite_eq_right hk_ne, dite_eq_left hk_le]
    rfl
  have hz_strict : StrictMono z := by
    intro i j hij
    rcases eq_or_ne i.val 0 with hi0 | hi0
    · have hj_ne : j.val ≠ 0 := by omega
      by_cases hjn : j.val ≤ n
      · simp only [z, hi0, ↓reduceDIte, hj_ne, hjn]
        exact (he_mem _).1.1
      · simp only [z, hi0, ↓reduceDIte, hj_ne, hjn]
        exact hab
    · have hj_ne : j.val ≠ 0 := by omega
      by_cases hin : i.val ≤ n
      · by_cases hjn : j.val ≤ n
        · simp only [z, hi0, ↓reduceDIte, hin, hj_ne, hjn]
          apply e.strictMono
          change i.val - 1 < j.val - 1
          omega
        · simp only [z, hi0, ↓reduceDIte, hin, hj_ne, hjn]
          exact (he_mem _).1.2
      · exfalso
        have : i.val = n + 1 := by omega
        have : j.val < n + 2 := j.isLt
        omega
  refine ⟨z, hz_strict, hz0, hzlast, fun i ↦ ?_, ?_⟩
  · by_cases hi0 : i.val = 0
    · simp only [z, hi0, ↓reduceDIte, hya]
    · by_cases hin : i.val ≤ n
      · simp only [z, hi0, ↓reduceDIte, hin]
        exact (he_mem _).2
      · simp only [z, hi0, ↓reduceDIte, hin, hyb]
  · ext t
    simp only [Set.mem_range, hz_interior]
    constructor
    · rintro ⟨k, rfl⟩
      exact he_mem k
    · intro ht
      have htS : t ∈ (S : Set ℝ) := by rwa [Finite.coe_toFinset]
      have htr : t ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact htS
      exact htr

end UniquenessAndZeros

/-! ### 3. Sharp One-Dimensional Dirichlet Poincaré Inequality -/

section DirichletPoincare

/-- **Sharp 1D Dirichlet Poincaré inequality (AC form).** If `a < b`, `f` is absolutely
continuous on `[a, b]` with `f a = 0`, `f b = 0`, almost-everywhere derivative `f'` satisfying
`MemLp f' 2 (volume.restrict (Ioc a b))`, then
`∫ x in a..b, (f x) ^ 2 ≤ ((b - a) / Real.pi) ^ 2 * ∫ x in a..b, (f' x) ^ 2`. -/
theorem integral_sq_le_of_zero_endpoints_of_ac {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hff' : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt f (f' t) t)
    (hfa : f a = 0) (hfb : f b = 0)
    (hf' : MemLp f' 2 (volume.restrict (Ioc a b))) :
    ∫ x in a..b, (f x) ^ 2 ≤ ((b - a) / Real.pi) ^ 2 * ∫ x in a..b, (f' x) ^ 2 := by
  let c : ℝ := 2 * a - b
  have hca : c < a := by dsimp [c]; linarith
  have hcb : c < b := hca.trans hab
  let g : ℝ → ℝ := fun t ↦ if t ≤ a then -f (2 * a - t) else f t
  let g' : ℝ → ℝ := fun t ↦ if t ≤ a then f' (2 * a - t) else f' t
  have hgc : g c = 0 := by simp [g, c, hca.le, hfb]
  have hgb : g b = 0 := by simp [g, hab.not_ge, hfb]
  have hmp : MeasurePreserving (fun t : ℝ ↦ 2 * a - t) volume volume :=
    Measure.measurePreserving_sub_left volume (2 * a)
  have hf'_int : IntegrableOn f' (Icc a b) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact hf'.integrable one_le_two
  have hf_eq : ∀ t ∈ Icc a b, f t = ∫ s in a..t, f' s := by
    have hderiv_icc : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt f (f' t) t := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hff', (by simp [ae_iff, measure_singleton] : ∀ᵐ t : ℝ, t ≠ a)]
        with t ht hta hmem
      exact ht (uIoc_of_le hab.le ▸ ⟨hmem.1.lt_of_ne' hta, hmem.2⟩)
    have hre := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab.le hf'_int).mp ⟨hf, hderiv_icc⟩
    intro t ht
    simpa only [hfa, zero_add] using hre t ht
  have hg'_int_left : IntegrableOn (fun t ↦ f' (2 * a - t)) (Icc c a) := by
    have hpre : (fun t : ℝ ↦ 2 * a - t) ⁻¹' Icc a b = Icc c a := by
      ext t; simp only [mem_preimage, mem_Icc, c]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    exact ((hpre ▸ hmp.restrict_preimage (s := Icc a b)
      measurableSet_Icc).integrable_comp_of_integrable hf'_int)
  have hg'_int : IntegrableOn g' (Icc c b) := by
    have hsplit : Icc c b = Icc c a ∪ Icc a b := (Icc_union_Icc_eq_Icc hca.le hab.le).symm
    rw [hsplit]
    refine IntegrableOn.union ?_ ?_
    · exact hg'_int_left.congr_fun (fun t ht ↦ by simp [g', ht.2]) measurableSet_Icc
    · have hcongr : EqOn g' f' (Ioc a b) := fun t ht ↦ by simp [g', ht.1.not_ge]
      rw [integrableOn_Icc_iff_integrableOn_Ioc]
      exact (hf'_int.mono_set Ioc_subset_Icc_self).congr_fun hcongr.symm measurableSet_Ioc
  have hg_eq : ∀ t ∈ Icc c b, g t = g c + ∫ s in c..t, g' s := by
    have hi_all : IntervalIntegrable g' volume c b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hcb.le).mpr hg'_int
    have hi_ca : IntervalIntegrable g' volume c a :=
      hi_all.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hcb.le ▸ ⟨hca.le, hab.le⟩))
    have hleft_int : ∀ t ∈ Icc c a, ∫ s in c..t, g' s = g t := by
      intro t ht
      have hcongr : EqOn g' (fun s ↦ f' (2 * a - s)) (Icc c t) := fun s hs ↦ by
        simp [g', hs.2.trans ht.2]
      have hsub_int : ∫ s in c..t, g' s = ∫ s in c..t, f' (2 * a - s) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le ht.1] at hs; exact hcongr hs
      rw [hsub_int, intervalIntegral.integral_comp_sub_left f' (2 * a)]
      have h2ac : 2 * a - c = b := by dsimp [c]; ring
      rw [h2ac]
      have ht_img : 2 * a - t ∈ Icc a b := ⟨by linarith [ht.2], by dsimp [c] at ht; linarith [ht.1]⟩
      have hi_ft := (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hf'_int
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hi_ft.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hab.le ▸ ht_img)))
        (hi_ft.mono_set (uIcc_subset_uIcc (uIcc_of_le hab.le ▸ ht_img) right_mem_uIcc))
      have hfb_int : ∫ s in a..b, f' s = 0 := by rw [← hf_eq b (right_mem_Icc.mpr hab.le), hfb]
      have hft_int : ∫ s in a..(2 * a - t), f' s = f (2 * a - t) := (hf_eq _ ht_img).symm
      rw [hfb_int, hft_int] at hadd
      have hval : ∫ s in (2 * a - t)..b, f' s = -f (2 * a - t) := eq_neg_of_add_eq_zero_right hadd
      rw [hval]
      simp [g, ht.2]
    intro t ht
    rw [hgc, zero_add]
    rcases le_total t a with hta | hat
    · exact (hleft_int t ⟨ht.1, hta⟩).symm
    · have hi_at : IntervalIntegrable g' volume a t :=
        hi_all.mono_set (uIcc_subset_uIcc (uIcc_of_le hcb.le ▸ ⟨hca.le, hab.le⟩)
          (uIcc_of_le hcb.le ▸ ht))
      have hadd := intervalIntegral.integral_add_adjacent_intervals hi_ca hi_at
      have ha_zero : ∫ s in c..a, g' s = 0 := by
        rw [hleft_int a (right_mem_Icc.mpr hca.le)]
        simp [g, show 2 * a - a = a by ring, hfa]
      have hat_int : ∫ s in a..t, g' s = ∫ s in a..t, f' s := by
        rw [intervalIntegral.integral_of_le hat, intervalIntegral.integral_of_le hat]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        simp [g', hs.1.not_ge]
      rw [← hadd, ha_zero, zero_add, hat_int, ← hf_eq t ⟨hat, ht.2⟩]
      by_cases hta_eq : t = a
      · subst hta_eq; simp [g, show 2 * t - t = t by ring, hfa]
      · have hgt : a < t := hat.lt_of_ne' hta_eq
        simp [g, hgt.not_ge]
  obtain ⟨hg_ac, hg_deriv_icc⟩ :=
    (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hcb.le hg'_int).mpr hg_eq
  have hg_deriv : ∀ᵐ t, t ∈ uIoc c b → HasDerivAt g (g' t) t := by
    rw [uIoc_of_le hcb.le]
    have hae := (ae_restrict_iff' measurableSet_Icc).mp hg_deriv_icc
    filter_upwards [hae] with t ht hmem
    exact ht (Ioc_subset_Icc_self hmem)
  have hg'_L2 : MemLp g' 2 (volume.restrict (Ioc c b)) := by
    have hsplit : Ioc c b = Ioc c a ∪ Ioc a b := (Ioc_union_Ioc_eq_Ioc hca.le hab.le).symm
    have h1 : MemLp g' 2 (volume.restrict (Ioc c a)) := by
      have hcongr : (fun t ↦ f' (2 * a - t)) =ᵐ[volume.restrict (Ioc c a)] g' := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        simp [g', ht.2]
      refine MemLp.ae_eq hcongr ?_
      have hmp_ioc : MeasurePreserving (fun t : ℝ ↦ 2 * a - t)
          (volume.restrict (Ioc c a)) (volume.restrict (Ico a b)) := by
        have hpre : (fun t : ℝ ↦ 2 * a - t) ⁻¹' Ico a b = Ioc c a := by
          ext t; simp only [mem_preimage, mem_Ico, mem_Ioc, c]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
            fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
        simpa only [hpre] using hmp.restrict_preimage (s := Ico a b) measurableSet_Ico
      have hf'_ico : MemLp f' 2 (volume.restrict (Ico a b)) := by
        simpa only [restrict_Ico_eq_restrict_Ioc] using hf'
      exact hf'_ico.comp_measurePreserving hmp_ioc
    have h2 : MemLp g' 2 (volume.restrict (Ioc a b)) := by
      have hcongr : f' =ᵐ[volume.restrict (Ioc a b)] g' := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        simp [g', ht.1.not_ge]
      exact hf'.ae_eq hcongr
    rw [hsplit]
    exact (h1.add_measure h2).mono_measure
      (Measure.restrict_union_le (Ioc c a) (Ioc a b) :
        volume.restrict (Ioc c a ∪ Ioc a b) ≤
          volume.restrict (Ioc c a) + volume.restrict (Ioc a b))
  have hw := TauCeti.integral_norm_sub_average_sq_le hcb hg_ac hg_deriv (hgc.trans hgb.symm) hg'_L2
  have hg_cont : ContinuousOn g (Icc c b) := uIcc_of_le hcb.le ▸ hg_ac.continuousOn
  have hca_mem : a ∈ Icc c b := ⟨hca.le, hab.le⟩
  have hg_avg : (⨍ y in c..b, g y) = 0 := by
    rw [interval_average_eq_div]
    have hint_g : (∫ y in c..b, g y) = 0 := by
      have hi_g : IntervalIntegrable g volume c b := hg_cont.intervalIntegrable_of_Icc hcb.le
      have hi_g1 : IntervalIntegrable g volume c a :=
        hi_g.mono_set (by
          rw [uIcc_of_le hcb.le, uIcc_of_le hca.le]; exact Icc_subset_Icc_right hab.le)
      have hi_g2 : IntervalIntegrable g volume a b :=
        hi_g.mono_set (by
          rw [uIcc_of_le hcb.le, uIcc_of_le hab.le]; exact Icc_subset_Icc_left hca.le)
      have hadd := intervalIntegral.integral_add_adjacent_intervals hi_g1 hi_g2
      have hleft : (∫ y in c..a, g y) = -∫ y in a..b, f y := by
        have hcon : ∫ y in c..a, g y = ∫ y in c..a, -f (2 * a - y) :=
          intervalIntegral.integral_congr fun y hy ↦ by
            rw [uIcc_of_le hca.le] at hy; simp [g, hy.2]
        rw [hcon, intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left f (2 * a),
          show 2 * a - a = a by ring, show 2 * a - c = b by dsimp [c]; ring]
      have hright : (∫ y in a..b, g y) = ∫ y in a..b, f y := by
        rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le]
        exact setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ by simp [g, hy.1.not_ge]
      rw [← hadd, hleft, hright, neg_add_cancel]
    simp [hint_g]
  have hg_sq : (∫ x in c..b, (g x) ^ 2) = 2 * ∫ x in a..b, (f x) ^ 2 := by
    have hi_g2 : IntervalIntegrable (fun x ↦ (g x) ^ 2) volume c b :=
      (hg_cont.pow 2).intervalIntegrable_of_Icc hcb.le
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hi_g2.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hcb.le ▸ hca_mem)))
      (hi_g2.mono_set (uIcc_subset_uIcc (uIcc_of_le hcb.le ▸ hca_mem) right_mem_uIcc))
    have hleft : (∫ x in c..a, (g x) ^ 2) = ∫ x in a..b, (f x) ^ 2 := by
      have hcon : (∫ x in c..a, (g x) ^ 2) = ∫ x in c..a, (f (2 * a - x)) ^ 2 :=
        intervalIntegral.integral_congr fun x hx ↦ by
          rw [uIcc_of_le hca.le] at hx; simp [g, hx.2]
      rw [hcon, intervalIntegral.integral_comp_sub_left (fun y ↦ (f y) ^ 2) (2 * a),
        show 2 * a - a = a by ring, show 2 * a - c = b by dsimp [c]; ring]
    have hright : (∫ x in a..b, (g x) ^ 2) = ∫ x in a..b, (f x) ^ 2 := by
      rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by simp [g, hx.1.not_ge]
    rw [← hadd, hleft, hright, two_mul]
  have hg'_sq : (∫ x in c..b, (g' x) ^ 2) = 2 * ∫ x in a..b, (f' x) ^ 2 := by
    have hi_g'2 : IntervalIntegrable (fun x ↦ (g' x) ^ 2) volume c b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hcb.le).mpr
        ((memLp_two_iff_integrable_sq hg'_L2.aestronglyMeasurable).mp hg'_L2)
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hi_g'2.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hcb.le ▸ hca_mem)))
      (hi_g'2.mono_set (uIcc_subset_uIcc (uIcc_of_le hcb.le ▸ hca_mem) right_mem_uIcc))
    have hleft : (∫ x in c..a, (g' x) ^ 2) = ∫ x in a..b, (f' x) ^ 2 := by
      have hcon : (∫ x in c..a, (g' x) ^ 2) = ∫ x in c..a, (f' (2 * a - x)) ^ 2 :=
        intervalIntegral.integral_congr fun x hx ↦ by
          rw [uIcc_of_le hca.le] at hx; simp [g', hx.2]
      rw [hcon, intervalIntegral.integral_comp_sub_left (fun y ↦ (f' y) ^ 2) (2 * a),
        show 2 * a - a = a by ring, show 2 * a - c = b by dsimp [c]; ring]
    have hright : (∫ x in a..b, (g' x) ^ 2) = ∫ x in a..b, (f' x) ^ 2 := by
      rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by simp [g', hx.1.not_ge]
    rw [← hadd, hleft, hright, two_mul]
  simp only [hg_avg, sub_zero, Real.norm_eq_abs, sq_abs] at hw
  rw [hg_sq, hg'_sq] at hw
  have hconst : (b - c) / (2 * Real.pi) = (b - a) / Real.pi := by dsimp [c]; ring
  rw [hconst] at hw
  linarith

/-- **Sharp 1D Dirichlet Poincaré inequality.** If `a < b`, `f` is continuous on `[a, b]` with
`f a = 0`, `f b = 0`, `HasDerivAt f (f' t) t` on `(a, b)`, and
`MemLp f' 2 (volume.restrict (Ioc a b))`, then
`∫ x in a..b, (f x) ^ 2 ≤ ((b - a) / Real.pi) ^ 2 * ∫ x in a..b, (f' x) ^ 2`. -/
theorem integral_sq_le_of_zero_endpoints {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hfa : f a = 0) (hfb : f b = 0)
    (hff' : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hf' : MemLp f' 2 (volume.restrict (Ioc a b))) :
    ∫ x in a..b, (f x) ^ 2 ≤ ((b - a) / Real.pi) ^ 2 * ∫ x in a..b, (f' x) ^ 2 := by
  have hi : IntervalIntegrable f' volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr (hf'.integrable one_le_two)
  have hf_ac : AbsolutelyContinuousOnInterval f a b :=
    (uIcc_of_le hab.le ▸ hf).absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      countable_empty
      (fun t ht ↦ hff' t (by simpa [min_eq_left hab.le, max_eq_right hab.le] using ht.1)) hi
  have hae : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt f (f' t) t := by
    have hneb : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
    filter_upwards [hneb] with t htb ht
    rw [uIoc_of_le hab.le] at ht
    exact hff' t ⟨ht.1, ht.2.lt_of_ne htb⟩
  exact integral_sq_le_of_zero_endpoints_of_ac hab hf_ac hae hfa hfb hf'

end DirichletPoincare

/-! ### 4. $L^1$ Lyapunov and Rapoport Inequalities -/

section LyapunovAndRapoport

private lemma sq_integral_le_length_mul_integral_sq {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) :
    (∫ t in a..b, g t) ^ 2 ≤ (b - a) * ∫ t in a..b, (g t) ^ 2 := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  set L : ℝ := b - a
  have hL : 0 < L := sub_pos.mpr hlt
  set A : ℝ := ∫ t in a..b, g t
  have hg_i : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc hab
  have hg2_i : IntervalIntegrable (fun t ↦ g t ^ 2) volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc hab
  have hnonneg : 0 ≤ ∫ t in a..b, (L * g t - A) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hexp : (∫ t in a..b, (L * g t - A) ^ 2) =
      L ^ 2 * (∫ t in a..b, g t ^ 2) - 2 * L * A * A + A ^ 2 * L := by
    have hcon : (∫ t in a..b, (L * g t - A) ^ 2) =
        ∫ t in a..b, (L ^ 2 * g t ^ 2 - 2 * L * A * g t + A ^ 2) :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hcon, intervalIntegral.integral_add ((hg2_i.const_mul _).sub (hg_i.const_mul _))
      intervalIntegrable_const, intervalIntegral.integral_sub (hg2_i.const_mul _)
      (hg_i.const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    simp [A, L, smul_eq_mul, mul_comm]
  have hprod : 0 ≤ L * (L * (∫ t in a..b, g t ^ 2) - A ^ 2) := by
    nlinarith [hnonneg, hexp]
  have hdiff : 0 ≤ L * (∫ t in a..b, g t ^ 2) - A ^ 2 :=
    nonneg_of_mul_nonneg_right hprod hL
  linarith

/-- **$L^1$ Lyapunov inequality for Carathéodory Sturm–Liouville equations.** If `a < b`,
`(y, y₁)` solves `ODE.IsCaratheodoryQuasiSLSolOn (fun _ ↦ 1) Q y y₁ a b` (modeling `y'' + Q y = 0`),
`y a = 0`, `y b = 0`, and `y` is not identically zero on `[a, b]`, then
`4 / (b - a) ≤ ∫ x in a..b, max (Q x) 0`. -/
theorem lyapunov_ineq_caratheodory {a b : ℝ} (hab : a < b) {Q y y₁ : ℝ → ℝ}
    (h : IsCaratheodoryQuasiSLSolOn (fun _ ↦ 1) Q y y₁ a b)
    (hya : y a = 0) (hyb : y b = 0) (hne : ∃ t ∈ Icc a b, y t ≠ 0) :
    4 / (b - a) ≤ ∫ x in a..b, max (Q x) 0 := by
  obtain ⟨c, hc, hc_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab.le⟩ h.continuousOn_left.abs
  set M : ℝ := |y c|
  have hM_pos : 0 < M := by
    obtain ⟨t, ht, hyt⟩ := hne
    exact (abs_pos.mpr hyt).trans_le (hc_max ht)
  have hM_bound : ∀ t ∈ Icc a b, |y t| ≤ M := fun t ht ↦ hc_max ht
  have hy₁_i : IntervalIntegrable y₁ volume a b := by
    simpa only [inv_one, one_smul] using
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr h.integrableOn_inv_p_smul
  have hy₁_abs_i : IntervalIntegrable (fun s ↦ |y₁ s|) volume a b := hy₁_i.abs
  have hy_ac_diff : ∀ t ∈ Icc a b, y t = ∫ s in a..t, y₁ s := fun t ht ↦ by
    simpa only [hya, zero_add, inv_one, one_smul] using h.eq_add_intervalIntegral_left ht
  have hMc_left : M ≤ ∫ s in a..c, |y₁ s| := by
    calc M = |y c| := rfl
      _ = |∫ s in a..c, y₁ s| := by rw [← hy_ac_diff c hc]
      _ ≤ ∫ s in a..c, |y₁ s| := intervalIntegral.abs_integral_le_integral_abs hc.1
  have hMc_right : M ≤ ∫ s in c..b, |y₁ s| := by
    have hsub : y b - y c = ∫ s in c..b, y₁ s := by
      simpa only [inv_one, one_smul] using
        h.sub_eq_intervalIntegral_left hc (right_mem_Icc.mpr hab.le)
    calc M = |y c| := rfl
      _ = |y b - y c| := by rw [hyb, zero_sub, abs_neg]
      _ = |∫ s in c..b, y₁ s| := by rw [hsub]
      _ ≤ ∫ s in c..b, |y₁ s| := intervalIntegral.abs_integral_le_integral_abs hc.2
  have h2M : 2 * M ≤ ∫ s in a..b, |y₁ s| := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hy₁_abs_i.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hab.le ▸ hc)))
      (hy₁_abs_i.mono_set (uIcc_subset_uIcc (uIcc_of_le hab.le ▸ hc) right_mem_uIcc))
    linarith
  have hCS : (∫ s in a..b, |y₁ s|) ^ 2 ≤ (b - a) * ∫ s in a..b, y₁ s ^ 2 := by
    have hsq := sq_integral_le_length_mul_integral_sq hab.le h.continuousOn_right.abs
    simpa only [sq_abs] using hsq
  have h4M_sq : 4 * M ^ 2 ≤ (b - a) * ∫ s in a..b, y₁ s ^ 2 := by
    have h1 : (2 * M) ^ 2 ≤ (∫ s in a..b, |y₁ s|) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2M 2
    linarith [h1, hCS]
  have hy_ac := h.absolutelyContinuousOnInterval_left
  have hy₁_ac := h.absolutelyContinuousOnInterval_right
  have hy_ae : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt y (y₁ t) t := by
    rw [uIoc_of_le hab.le]
    have hae := (ae_restrict_iff' measurableSet_Icc).mp h.ae_hasDerivAt_left
    filter_upwards [hae] with t ht hmem
    simpa only [inv_one, one_smul] using ht (Ioc_subset_Icc_self hmem)
  have hy₁_ae : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt y₁ (-(Q t * y t)) t := by
    rw [uIoc_of_le hab.le]
    have hae := (ae_restrict_iff' measurableSet_Icc).mp h.ae_hasDerivAt_right
    filter_upwards [hae] with t ht hmem
    simpa only [smul_eq_mul] using ht (Ioc_subset_Icc_self hmem)
  have hibp := hy_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hy₁_ac hy_ae hy₁_ae
  rw [hya, hyb, zero_mul, zero_mul, sub_self, zero_sub] at hibp
  have henergy : ∫ t in a..b, y₁ t ^ 2 = ∫ t in a..b, Q t * y t ^ 2 := by
    have h1 : (∫ t in a..b, y t * (-(Q t * y t))) = -∫ t in a..b, Q t * y t ^ 2 := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    have h2 : (∫ t in a..b, y₁ t * y₁ t) = ∫ t in a..b, y₁ t ^ 2 :=
      intervalIntegral.integral_congr fun t _ ↦ (sq (y₁ t)).symm
    rw [h1, h2] at hibp
    linarith
  have hQpos_int : IntervalIntegrable (fun t ↦ max (Q t) 0) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr h.integrableOn_Q.pos_part
  have hQy_int : IntervalIntegrable (fun t ↦ Q t * y t ^ 2) volume a b := by
    have hsm : IntegrableOn (fun t ↦ (Q t * y t) * y t) (Icc a b) :=
      (h.integrableOn_Q_smul.mul_continuousOn h.continuousOn_left isCompact_Icc).congr_fun
        (fun t _ ↦ by simp [smul_eq_mul]) measurableSet_Icc
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr
      (hsm.congr_fun (fun t _ ↦ by ring) measurableSet_Icc)
  have henergy_le : ∫ t in a..b, y₁ t ^ 2 ≤ (∫ t in a..b, max (Q t) 0) * M ^ 2 := by
    rw [henergy, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on hab.le hQy_int (hQpos_int.mul_const _) fun t ht ↦ ?_
    have hyt_sq : y t ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (y t)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM_bound t ht) 2
    calc Q t * y t ^ 2 ≤ max (Q t) 0 * y t ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      _ ≤ max (Q t) 0 * M ^ 2 := mul_le_mul_of_nonneg_left hyt_sq (le_max_right _ _)
  have hL : 0 < b - a := sub_pos.mpr hab
  have hM2_pos : 0 < M ^ 2 := sq_pos_of_pos hM_pos
  have hmul : 4 * M ^ 2 ≤ (b - a) * ((∫ t in a..b, max (Q t) 0) * M ^ 2) :=
    h4M_sq.trans (mul_le_mul_of_nonneg_left henergy_le hL.le)
  have h4M_le : 4 * M ^ 2 / (b - a) ≤ (∫ t in a..b, max (Q t) 0) * M ^ 2 := by
    rw [div_le_iff₀ hL]
    linarith
  have hfinal : 4 / (b - a) * M ^ 2 ≤ (∫ t in a..b, max (Q t) 0) * M ^ 2 := by
    simpa only [div_mul_eq_mul_div] using h4M_le
  exact le_of_mul_le_mul_right hfinal hM2_pos

/-- **Subinterval $L^1$ Lyapunov inequality.** If `(y, y₁)` solves
`ODE.IsCaratheodoryQuasiSLSolOn (fun _ ↦ 1) Q y y₁ a b`, `y` is not identically zero on `[a, b]`,
and `c < d` are two zeros of `y` in `[a, b]`, then `4 / (d - c) ≤ ∫ x in c..d, max (Q x) 0`. -/
theorem lyapunov_ineq_caratheodory_subinterval {a b c d : ℝ} {Q y y₁ : ℝ → ℝ}
    (h : IsCaratheodoryQuasiSLSolOn (fun _ ↦ 1) Q y y₁ a b)
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c < d)
    (hyc : y c = 0) (hyd : y d = 0) (hne : ∃ t ∈ Icc a b, y t ≠ 0) :
    4 / (d - c) ≤ ∫ x in c..d, max (Q x) 0 := by
  have hsub := h.mono hcd.le hc.1 hd.2
  have hne_sub : ∃ t ∈ Icc c d, y t ≠ 0 := by
    by_contra hall
    push Not at hall
    set m : ℝ := (c + d) / 2
    have hm_ioo : m ∈ Ioo c d := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hm_icc : m ∈ Icc a b := ⟨hc.1.trans hm_ioo.1.le, hm_ioo.2.le.trans hd.2⟩
    have hym : y m = 0 := hall m (Ioo_subset_Icc_self hm_ioo)
    have hderiv0 : HasDerivAt y 0 m :=
      (hasDerivAt_const m (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hm_ioo.1 hm_ioo.2) fun t ht ↦
          hall t (Ioo_subset_Icc_self ht))
    have hderiv1 : HasDerivAt y (y₁ m) m := by
      have hint : ∀ t ∈ Icc c d, y t = y c + ∫ s in c..t, y₁ s := fun t ht ↦ by
        simpa only [inv_one, one_smul] using hsub.eq_add_intervalIntegral_left ht
      have hcongr : y =ᶠ[𝓝 m] fun t ↦ y c + ∫ s in c..t, y₁ s :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hm_ioo.1 hm_ioo.2) fun t ht ↦
          hint t (Ioo_subset_Icc_self ht)
      have hi_cd : IntervalIntegrable y₁ volume c d := by
        simpa only [inv_one, one_smul] using
          (intervalIntegrable_iff_integrableOn_Icc_of_le hcd.le).mpr hsub.integrableOn_inv_p_smul
      have hcont_m : ContinuousAt y₁ m :=
        hsub.continuousOn_right.continuousAt (Icc_mem_nhds hm_ioo.1 hm_ioo.2)
      have hsm_m : StronglyMeasurableAtFilter y₁ (𝓝 m) volume :=
        (hsub.continuousOn_right.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter
          isOpen_Ioo m hm_ioo
      have hint_d := intervalIntegral.integral_hasDerivAt_right
        (hi_cd.mono_set
          (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hcd.le ▸ Ioo_subset_Icc_self hm_ioo)))
        hsm_m hcont_m
      exact (hint_d.const_add (y c)).congr_of_eventuallyEq hcongr
    have hy₁m : y₁ m = 0 := hderiv1.unique hderiv0
    obtain ⟨t, ht, hyt⟩ := hne
    exact hyt (eq_zero_on_Icc_of_isCaratheodoryQuasiSLSolOn h hm_icc hym hy₁m t ht).1
  exact lyapunov_ineq_caratheodory hcd hsub hyc hyd hne_sub

/-- **$L^1$ Rapoport inequality for Carathéodory Sturm–Liouville equations.** If `a < b`,
`(y, y₁)` solves `ODE.IsCaratheodoryQuasiSLSolOn (fun _ ↦ 1) Q y y₁ a b`, `y` is not identically
zero on `[a, b]`, and `z : Fin (n + 2) → ℝ` is a strictly increasing sequence of zeros of `y` with
`z 0 = a` and `z (Fin.last (n + 1)) = b`, then
`4 * ((n : ℝ) + 1) ^ 2 / (b - a) ≤ ∫ x in a..b, max (Q x) 0`. -/
theorem rapoport_ineq_caratheodory {a b : ℝ} (_hab : a < b) {Q y y₁ : ℝ → ℝ}
    (h : IsCaratheodoryQuasiSLSolOn (fun _ ↦ 1) Q y y₁ a b)
    (hne : ∃ t ∈ Icc a b, y t ≠ 0) {n : ℕ} (z : Fin (n + 2) → ℝ)
    (hz : StrictMono z) (hz0 : z 0 = a) (hzlast : z (Fin.last (n + 1)) = b)
    (hyz : ∀ i, y (z i) = 0) :
    4 * ((n : ℝ) + 1) ^ 2 / (b - a) ≤ ∫ x in a..b, max (Q x) 0 := by
  have hz_mem : ∀ i : Fin (n + 2), z i ∈ Icc a b := fun i ↦
    ⟨hz0 ▸ hz.monotone (Fin.zero_le i), hzlast ▸ hz.monotone (Fin.le_last i)⟩
  have hsub_ineq : ∀ i : Fin (n + 1),
      4 / (z i.succ - z i.castSucc) ≤ ∫ x in z i.castSucc..z i.succ, max (Q x) 0 := fun i ↦
    lyapunov_ineq_caratheodory_subinterval h (hz_mem i.castSucc) (hz_mem i.succ)
      (hz (Fin.castSucc_lt_succ (i := i))) (hyz i.castSucc) (hyz i.succ) hne
  have hQpos_int : IntegrableOn (fun x ↦ max (Q x) 0) (Icc a b) := h.integrableOn_Q.pos_part
  have hsum_int :
      ∑ i : Fin (n + 1), ∫ x in z i.castSucc..z i.succ, max (Q x) 0 =
        ∫ x in a..b, max (Q x) 0 := by
    let z' : ℕ → ℝ := fun k ↦ if hk : k < n + 2 then z ⟨k, hk⟩ else b
    have hz'_eq : ∀ k (hk : k < n + 1), z' k = z ⟨k, by omega⟩ := fun k hk ↦ by
      simp [z', Nat.lt_succ_of_lt hk]
    have hz'_succ : ∀ k (hk : k < n + 1), z' (k + 1) = z ⟨k + 1, by omega⟩ := fun k hk ↦ by
      simp [z', Nat.add_lt_add_right hk 1]
    have hconv : ∑ i : Fin (n + 1), ∫ x in z i.castSucc..z i.succ, max (Q x) 0 =
        ∑ k ∈ Finset.range (n + 1), ∫ x in z' k..z' (k + 1), max (Q x) 0 := by
      have hsum_eq : ∑ i : Fin (n + 1), ∫ x in z i.castSucc..z i.succ, max (Q x) 0 =
          ∑ k ∈ Finset.range (n + 1),
            ∫ x in z' k..z' (k + 1), max (Q x) 0 := by
        rw [← Fin.sum_univ_eq_sum_range (n := n + 1) (fun k ↦ ∫ x in z' k..z' (k + 1), max (Q x) 0)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hz'_eq i.val i.isLt, hz'_succ i.val i.isLt]
        rfl
      exact hsum_eq
    have hi_sub : ∀ k < n + 1,
        IntervalIntegrable (fun x ↦ max (Q x) 0) volume (z' k) (z' (k + 1)) := fun k hk ↦ by
      rw [hz'_eq k hk, hz'_succ k hk]
      exact intervalIntegrable_of_integrableOn_Icc_sub hQpos_int (hz_mem _) (hz_mem _)
    rw [hconv, intervalIntegral.sum_integral_adjacent_intervals hi_sub]
    have hz'0 : z' 0 = a := by simp [z', hz0]
    have hz'n : z' (n + 1) = b := by simp [z', ← hzlast, Fin.last]
    rw [hz'0, hz'n]
  have hsum_len : ∑ i : Fin (n + 1), (z i.succ - z i.castSucc) = b - a := by
    let f' : ℕ → ℝ := fun k ↦ if hk : k < n + 2 then z ⟨k, hk⟩ else b
    have hf'_eq : ∀ k (hk : k < n + 1), f' k = z ⟨k, by omega⟩ := fun k hk ↦ by
      simp [f', Nat.lt_succ_of_lt hk]
    have hf'_succ : ∀ k (hk : k < n + 1), f' (k + 1) = z ⟨k + 1, by omega⟩ := fun k hk ↦ by
      simp [f', Nat.add_lt_add_right hk 1]
    have hconv : ∑ i : Fin (n + 1), (z i.succ - z i.castSucc) =
        ∑ k ∈ Finset.range (n + 1), (f' (k + 1) - f' k) := by
      rw [← Fin.sum_univ_eq_sum_range (n := n + 1) (fun k ↦ f' (k + 1) - f' k)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hf'_eq i.val i.isLt, hf'_succ i.val i.isLt]
      rfl
    rw [hconv, Finset.sum_range_sub f' (n + 1)]
    simp [f', hz0, ← hzlast, Fin.last]
  have hCS := Finset.sq_sum_div_le_sum_sq_div (Finset.univ : Finset (Fin (n + 1)))
    (fun _ ↦ (1 : ℝ)) (g := fun i : Fin (n + 1) ↦ z i.succ - z i.castSucc)
    (fun i _ ↦ sub_pos.mpr (hz (Fin.castSucc_lt_succ (i := i))))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    one_pow, Nat.cast_add, Nat.cast_one, hsum_len] at hCS
  calc 4 * ((n : ℝ) + 1) ^ 2 / (b - a)
      = 4 * (((n : ℝ) + 1) ^ 2 / (b - a)) := by ring
    _ ≤ 4 * ∑ i : Fin (n + 1), 1 / (z i.succ - z i.castSucc) :=
        mul_le_mul_of_nonneg_left hCS (by norm_num)
    _ = ∑ i : Fin (n + 1), 4 / (z i.succ - z i.castSucc) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ i : Fin (n + 1), ∫ x in z i.castSucc..z i.succ, max (Q x) 0 :=
        Finset.sum_le_sum fun i _ ↦ hsub_ineq i
    _ = ∫ x in a..b, max (Q x) 0 := hsum_int

/-- **Cardinality form of the $L^1$ Rapoport inequality.** If `a < b`, `(y, y₁)` solves
`ODE.IsCaratheodoryQuasiSLSolOn (fun _ ↦ 1) Q y y₁ a b`, `y a = 0`, `y b = 0`, `y` is not
identically zero on `[a, b]`, and `y` has `n` interior zeros in `Ioo a b`, then
`4 * ((n : ℝ) + 1) ^ 2 / (b - a) ≤ ∫ x in a..b, max (Q x) 0`. -/
theorem rapoport_ineq_caratheodory_of_ncard {a b : ℝ} (hab : a < b) {Q y y₁ : ℝ → ℝ}
    (h : IsCaratheodoryQuasiSLSolOn (fun _ ↦ 1) Q y y₁ a b)
    (hya : y a = 0) (hyb : y b = 0) (hne : ∃ t ∈ Icc a b, y t ≠ 0)
    {n : ℕ} (hcard : {t ∈ Ioo a b | y t = 0}.ncard = n) :
    4 * ((n : ℝ) + 1) ^ 2 / (b - a) ≤ ∫ x in a..b, max (Q x) 0 := by
  obtain ⟨z, hz, hz0, hzlast, hyz, _⟩ :=
    exists_strictMono_interiorZeros_of_isCaratheodoryQuasiSLSolOn hab h
      (Eventually.of_forall fun _ ↦ zero_lt_one) hne hya hyb
  subst hcard
  exact rapoport_ineq_caratheodory hab h hne z hz hz0 hzlast hyz

end LyapunovAndRapoport

/-! ### 5. Concrete `[Nontrivial]` Witnesses on `ℝ` -/

section Witnesses

/-- Unit-frequency harmonic oscillator `(sin, cos)` solves `ODE.IsCaratheodoryQuasiSLSolOn` with
`p = 1`, `Q = 1` on every compact interval `[a, b]` (`a ≤ b`). -/
theorem isCaratheodoryQuasiSLSolOn_sin_cos {a b : ℝ} (hab : a ≤ b) :
    IsCaratheodoryQuasiSLSolOn (fun _ ↦ 1) (fun _ ↦ 1) Real.sin Real.cos a b :=
  (isSturmLiouvilleSolOn_sin_cos (Icc a b)).isCaratheodoryQuasiSLSolOn hab continuousOn_const
    continuousOn_const

/-- Higher-frequency harmonic oscillator `(sin ((n + 1) t), (n + 1) cos ((n + 1) t))` solves
`ODE.IsCaratheodoryQuasiSLSolOn` with `p = 1` and `Q = (n + 1) ^ 2` on `[a, b]` (`a ≤ b`). -/
theorem isCaratheodoryQuasiSLSolOn_sin_nat_mul (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    IsCaratheodoryQuasiSLSolOn (fun _ ↦ 1) (fun _ ↦ ((n : ℝ) + 1) ^ 2)
      (fun t ↦ Real.sin (((n : ℝ) + 1) * t))
      (fun t ↦ ((n : ℝ) + 1) * Real.cos (((n : ℝ) + 1) * t)) a b := by
  let ω : ℝ := (n : ℝ) + 1
  have hsl : IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ ω ^ 2)
      (fun t ↦ Real.sin (ω * t)) (fun t ↦ ω * Real.cos (ω * t)) (Icc a b) := by
    rw [isSturmLiouvilleSolOn_iff]
    intro t _
    have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul ω
    exact ⟨zero_lt_one,
      (((Real.hasDerivAt_sin (ω * t)).scomp t hlin).hasDerivWithinAt).congr_deriv (by ring),
      ((((Real.hasDerivAt_cos (ω * t)).scomp t hlin).const_mul ω).hasDerivWithinAt).congr_deriv
        (by ring)⟩
  exact hsl.isCaratheodoryQuasiSLSolOn hab continuousOn_const continuousOn_const

/-- Concrete equality witness for `ODE.integral_sq_le_of_zero_endpoints`: on `[0, π]`,
`f x = sin x` satisfies `∫_0^π sin^2 x dx = π / 2 = ((π - 0) / π)^2 * ∫_0^π cos^2 x dx`. -/
theorem poincare_eq_sin_witness :
    (∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ 2) =
      ((Real.pi - 0) / Real.pi) ^ 2 * ∫ x in (0 : ℝ)..Real.pi, Real.cos x ^ 2 ∧
    (∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ 2) = Real.pi / 2 := by
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsin : (∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ 2) = Real.pi / 2 := by
    rw [integral_sin_sq]; simp
  have hcos : (∫ x in (0 : ℝ)..Real.pi, Real.cos x ^ 2) = Real.pi / 2 := by
    rw [integral_cos_sq]; simp
  refine ⟨?_, hsin⟩
  rw [hsin, hcos, sub_zero, div_self hpi_ne, one_pow, one_mul]

/-- Concrete active witness for `ODE.lyapunov_ineq_caratheodory`: `(sin, cos)` on `[0, π]` gives
`4 / π ≤ ∫_0^π max 1 0 = π`. -/
theorem lyapunov_sin_witness :
    4 / (Real.pi - 0) ≤ ∫ _ in (0 : ℝ)..Real.pi, max (1 : ℝ) 0 ∧
    (∫ _ in (0 : ℝ)..Real.pi, max (1 : ℝ) 0) = Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmid : Real.pi / 2 ∈ Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
  have hne : ∃ t ∈ Icc (0 : ℝ) Real.pi, Real.sin t ≠ 0 :=
    ⟨Real.pi / 2, hmid, by simp⟩
  have hly := lyapunov_ineq_caratheodory hpi (isCaratheodoryQuasiSLSolOn_sin_cos hpi.le)
    Real.sin_zero Real.sin_pi hne
  refine ⟨hly, ?_⟩
  simp

/-- Concrete active witness for `ODE.rapoport_ineq_caratheodory`: `sin ((n + 1) x)` on `[0, π]`
vanishes at `k π / (n + 1)` (`0 ≤ k ≤ n + 1`), yielding
`4 * (n + 1)^2 / π ≤ ∫_0^π max ((n + 1)^2) 0 = (n + 1)^2 * π`. -/
theorem rapoport_sin_witness (n : ℕ) :
    4 * ((n : ℝ) + 1) ^ 2 / (Real.pi - 0) ≤
      ∫ _ in (0 : ℝ)..Real.pi, max (((n : ℝ) + 1) ^ 2) 0 ∧
    (∫ _ in (0 : ℝ)..Real.pi, max (((n : ℝ) + 1) ^ 2) 0) = ((n : ℝ) + 1) ^ 2 * Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hω : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let z : Fin (n + 2) → ℝ := fun i ↦ (i : ℝ) * Real.pi / ((n : ℝ) + 1)
  have hz : StrictMono z := fun i j hij ↦ by
    dsimp [z]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hpi) hω
  have hz0 : z 0 = 0 := by simp [z]
  have hzlast : z (Fin.last (n + 1)) = Real.pi := by
    dsimp [z]; simp only [Nat.cast_add, Nat.cast_one]
    exact mul_div_cancel_left₀ Real.pi hω.ne'
  have hyz : ∀ i, Real.sin (((n : ℝ) + 1) * z i) = 0 := fun i ↦ by
    dsimp [z]
    rw [mul_div_cancel₀ _ hω.ne']
    exact Real.sin_nat_mul_pi i
  have hmid : Real.pi / (2 * ((n : ℝ) + 1)) ∈ Icc (0 : ℝ) Real.pi :=
    ⟨by positivity, div_le_self hpi.le (by linarith)⟩
  have hne : ∃ t ∈ Icc (0 : ℝ) Real.pi, Real.sin (((n : ℝ) + 1) * t) ≠ 0 := by
    refine ⟨Real.pi / (2 * ((n : ℝ) + 1)), hmid, ?_⟩
    have heq : ((n : ℝ) + 1) * (Real.pi / (2 * ((n : ℝ) + 1))) = Real.pi / 2 := by
      field_simp [hω.ne']
    rw [heq]; simp
  have hrap := rapoport_ineq_caratheodory hpi (isCaratheodoryQuasiSLSolOn_sin_nat_mul n hpi.le)
    hne z hz hz0 hzlast hyz
  refine ⟨hrap, ?_⟩
  have hnn : 0 ≤ ((n : ℝ) + 1) ^ 2 := by positivity
  simp [max_eq_left hnn, mul_comm]

/-- Negative witness: the constant pair `(y, y₁) = (1, 0)` does not satisfy
`ODE.IsCaratheodoryQuasiSLSolOn (fun _ ↦ 1) (fun _ ↦ 1) y y₁ 0 π`. -/
theorem not_isCaratheodoryQuasiSLSolOn_const_one :
    ¬ IsCaratheodoryQuasiSLSolOn (fun _ ↦ 1) (fun _ ↦ 1)
        (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0) 0 Real.pi := by
  intro h
  have hpi : 0 < Real.pi := Real.pi_pos
  have heq := h.eq_sub_intervalIntegral_right (right_mem_Icc.mpr hpi.le)
  simp only [zero_sub, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at heq
  linarith

/-- Negative non-oscillation witness: the hyperbolic equation `y'' - y = 0` (`Q = -1`) admits no
nontrivial Dirichlet Carathéodory solution on `[a, b]` for any `a < b`, since
`∫ Q_+ = 0 < 4 / (b - a)`. -/
theorem not_exists_dirichlet_sub_witness {a b : ℝ} (hab : a < b) :
    ¬ ∃ y y₁ : ℝ → ℝ,
      IsCaratheodoryQuasiSLSolOn (fun _ ↦ 1) (fun _ ↦ -1) y y₁ a b ∧
      y a = 0 ∧ y b = 0 ∧ ∃ t ∈ Icc a b, y t ≠ 0 := by
  rintro ⟨y, y₁, h, hya, hyb, hne⟩
  have hly := lyapunov_ineq_caratheodory hab h hya hyb hne
  have hint0 : (∫ _ in a..b, max (-1 : ℝ) 0) = 0 := by
    simp
  rw [hint0] at hly
  have hpos : 0 < 4 / (b - a) := div_pos (by norm_num) (sub_pos.mpr hab)
  linarith

end Witnesses

end ODE

end
