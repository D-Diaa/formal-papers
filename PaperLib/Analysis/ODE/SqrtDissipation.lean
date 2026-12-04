/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.DifferentialInclusion
public import PaperLib.Optimization.VariationalAnalysis.VectorFieldProj
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Absolutely Continuous Square-Root Dissipation, First-Exit Tube Invariance, and Orthant Flows

This module develops four reusable analytical tools for dissipative absolutely continuous flows,
projected dynamical systems, and barrier-invariance arguments:

1. **Absolutely continuous calculus and quadratic-energy differentiation**:
   bridges between `ODE.IsAbsolutelyContinuousOn` and `AbsolutelyContinuousOnInterval`, closure
   under restriction, addition, subtraction, scalar multiplication, and Lipschitz composition,
   almost-everywhere differentiability via `deriv`, and quadratic-energy differentiation
   (`ODE.isAbsolutelyContinuousOn_norm_sq`, `ODE.isAbsolutelyContinuousOn_half_norm_sq`,
   `ODE.ae_hasDerivAt_half_norm_sq`, `ODE.ae_deriv_norm_sq`).
2. **Absolutely continuous square-root dissipation comparison**:
   for a nonnegative absolutely continuous Lyapunov functional `V` satisfying
   `(1 / 2) * deriv V t ≤ -m * V t + B * Real.sqrt (V t)` almost everywhere (`m > 0`, `B ≥ 0`),
   `ε`-regularization of `Real.sqrt (V t + ε ^ 2)` yields the sharp exponential envelope
   `Real.sqrt (V t) ≤ Real.exp (-m * t) * Real.sqrt (V 0) + (B / m) * (1 - Real.exp (-m * t))`
   on compact intervals and `[0, ∞)`, together with the asymptotic upper bound
   `Filter.limsup (fun t ↦ Real.sqrt (V t)) Filter.atTop ≤ B / m`
   (`ODE.sqrt_le_exp_add_div_of_ac_deriv_le`, `ODE.sqrt_le_exp_add_div_of_local_ac_deriv_le`,
   `ODE.limsup_le_div_of_exp_bound`, `ODE.limsup_sqrt_le_div_of_local_ac_deriv_le`).
3. **First-exit tube invariance**:
   a topological bootstrap showing that a continuous scalar radius `r` on `[0, tf]` starting with
   `max (r 0) (B / A) < R` (`A > 0`) and obeying the exponential comparison bound up to any
   subhorizon on which `r < R` remains strictly inside `(-∞, R)` and satisfies the exponential
   bound on the entire interval `[0, tf]` (`ODE.forall_lt_and_exp_bound_of_first_exit_bound`).
4. **Projected-orthant dissipation and forward invariance**:
   for `PaperLib.Optimization.posOrthantProj`, contractivity
   `‖PaperLib.Optimization.posOrthantProj q v‖ ≤ ‖v‖`, monotone inner-product dissipation
   `⟪q - qHat, PaperLib.Optimization.posOrthantProj q v⟫_ℝ ≤ ⟪q - qHat, v⟫_ℝ`, and forward
   invariance of `PaperLib.Optimization.euclidNonnegOrthant n` along every absolutely continuous
   trajectory solving `deriv q t = PaperLib.Optimization.posOrthantProj (q t) (v t)` almost
   everywhere (`ODE.inner_sub_posOrthantProj_le`, `ODE.norm_posOrthantProj_le`,
   `ODE.mem_euclidNonnegOrthant_of_ac_deriv_eq_posOrthantProj`).
5. **Equality witnesses and sharpness counterexamples**:
   parametric exact equality witness achieving the exponential envelope and `limsup = B / m`, a
   non-smooth zero-crossing witness `(max (1 - t) 0) ^ 2` on `[0, 2]`, a sharpness counterexample
   for first-exit tube invariance when `B / A ≥ R`, and a boundary witness on
   `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `ODE.IsAbsolutelyContinuousOn.absolutelyContinuousOnInterval`,
  `ODE.isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval`,
  `ODE.IsAbsolutelyContinuousOn.mono`, `ODE.isAbsolutelyContinuousOn_add`,
  `ODE.isAbsolutelyContinuousOn_sub`, `ODE.isAbsolutelyContinuousOn_smul`,
  `ODE.isAbsolutelyContinuousOn_comp_lipschitz`, `ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt_deriv`,
  `ODE.IsAbsolutelyContinuousOn.intervalIntegrable_deriv`,
  `ODE.IsAbsolutelyContinuousOn.integral_deriv_eq_sub`,
  `ODE.isAbsolutelyContinuousOn_norm_sq`, `ODE.isAbsolutelyContinuousOn_half_norm_sq`,
  `ODE.ae_hasDerivAt_norm_sq`, `ODE.ae_deriv_norm_sq`, `ODE.ae_hasDerivAt_half_norm_sq`,
  `ODE.ae_deriv_half_norm_sq`.
- `ODE.sqrt_le_exp_add_div_of_ac_deriv_le_Icc`, `ODE.sqrt_le_exp_add_div_of_ac_deriv_le`,
  `ODE.sqrt_le_exp_add_div_of_local_ac_deriv_le`, `ODE.limsup_le_div_of_exp_bound`,
  `ODE.limsup_sqrt_le_div_of_local_ac_deriv_le`.
- `ODE.forall_lt_and_exp_bound_of_first_exit_bound`.
- `ODE.inner_sub_posOrthantProj_le`, `ODE.norm_posOrthantProj_le`,
  `ODE.mem_euclidNonnegOrthant_of_ac_deriv_eq_posOrthantProj`.
- `ODE.sqrt_dissipation_equality_witness`, `ODE.sqrt_dissipation_zero_crossing_witness`,
  `ODE.first_exit_tube_invariance_sharpness_counterexample`,
  `ODE.posOrthantProj_invariance_boundary_witness`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace NNReal

namespace ODE

/-! ### 1. Absolutely Continuous Calculus and Quadratic-Energy Differentiation -/

section ACCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every Bochner-integral absolutely continuous curve `ODE.IsAbsolutelyContinuousOn γ a b`
(`a ≤ b`) satisfies `AbsolutelyContinuousOnInterval γ a b`. -/
theorem IsAbsolutelyContinuousOn.absolutelyContinuousOnInterval {γ : ℝ → E} {a b : ℝ}
    (hab : a ≤ b) (hγ : IsAbsolutelyContinuousOn γ a b) :
    AbsolutelyContinuousOnInterval γ a b := by
  obtain ⟨v, hv, hrep⟩ := hγ
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ γ a) a b :=
    (LipschitzWith.const (γ a)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hint : AbsolutelyContinuousOnInterval (fun t ↦ ∫ s in a..t, v s) a b :=
    hv.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  exact (hconst.add hint).congr fun t ht ↦ (hrep t (uIcc_of_le hab ▸ ht)).symm

/-- On a finite-dimensional real normed space, `AbsolutelyContinuousOnInterval γ a b` implies
`ODE.IsAbsolutelyContinuousOn γ a b` for `a ≤ b`. -/
theorem isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval [FiniteDimensional ℝ E]
    {γ : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hγ : AbsolutelyContinuousOnInterval γ a b) :
    IsAbsolutelyContinuousOn γ a b := by
  refine ⟨deriv γ, hγ.intervalIntegrable_deriv_of_finiteDimensional, fun t ht ↦ ?_⟩
  have hsub : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]
    exact Icc_subset_Icc_right ht.2
  have hftc := (hγ.mono hsub).integral_deriv_eq_sub_of_finiteDimensional
  rw [hftc, add_sub_cancel]

/-- Restriction of `ODE.IsAbsolutelyContinuousOn` to a subinterval `[c, d] ⊆ [a, b]`. -/
theorem IsAbsolutelyContinuousOn.mono {γ : ℝ → E} {a b c d : ℝ}
    (hγ : IsAbsolutelyContinuousOn γ a b) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    IsAbsolutelyContinuousOn γ c d := by
  obtain ⟨v, hv, hrep⟩ := hγ
  have hab : a ≤ b := hac.trans (hcd.trans hdb)
  have hcd_sub : uIcc c d ⊆ uIcc a b := by
    rw [uIcc_of_le hcd, uIcc_of_le hab]
    exact Icc_subset_Icc hac hdb
  refine ⟨v, hv.mono_set hcd_sub, fun t ht ↦ ?_⟩
  have hct_int : IntervalIntegrable v volume c t :=
    hv.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc hac (ht.2.trans hdb))
  have hac_int : IntervalIntegrable v volume a c :=
    hv.mono_set (by rw [uIcc_of_le hac, uIcc_of_le hab]; exact Icc_subset_Icc_right (hcd.trans hdb))
  rw [hrep t ⟨hac.trans ht.1, ht.2.trans hdb⟩, hrep c ⟨hac, hcd.trans hdb⟩, add_assoc,
    intervalIntegral.integral_add_adjacent_intervals hac_int hct_int]

/-- Sum of two Bochner-integral absolutely continuous curves on `[a, b]`. -/
theorem isAbsolutelyContinuousOn_add {u v : ℝ → E} {a b : ℝ}
    (hu : IsAbsolutelyContinuousOn u a b) (hv : IsAbsolutelyContinuousOn v a b) :
    IsAbsolutelyContinuousOn (fun t ↦ u t + v t) a b := by
  obtain ⟨u', hu', hru⟩ := hu
  obtain ⟨v', hv', hrv⟩ := hv
  refine ⟨fun t ↦ u' t + v' t, hu'.add hv', fun t ht ↦ ?_⟩
  have hab : a ≤ b := ht.1.trans ht.2
  have hsub : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]
    exact Icc_subset_Icc_right ht.2
  rw [intervalIntegral.integral_add (hu'.mono_set hsub) (hv'.mono_set hsub)]
  change u t + v t = (u a + v a) + ((∫ s in a..t, u' s) + ∫ s in a..t, v' s)
  rw [hru t ht, hrv t ht]
  abel

/-- Scalar multiple of a Bochner-integral absolutely continuous curve on `[a, b]`. -/
theorem isAbsolutelyContinuousOn_smul (c : ℝ) {u : ℝ → E} {a b : ℝ}
    (hu : IsAbsolutelyContinuousOn u a b) :
    IsAbsolutelyContinuousOn (fun t ↦ c • u t) a b := by
  obtain ⟨u', hu', hru⟩ := hu
  refine ⟨fun t ↦ c • u' t, hu'.smul c, fun t ht ↦ ?_⟩
  rw [intervalIntegral.integral_smul]
  change c • u t = c • u a + c • ∫ s in a..t, u' s
  rw [hru t ht, smul_add]

/-- Difference of two Bochner-integral absolutely continuous curves on `[a, b]`. -/
theorem isAbsolutelyContinuousOn_sub {u v : ℝ → E} {a b : ℝ}
    (hu : IsAbsolutelyContinuousOn u a b) (hv : IsAbsolutelyContinuousOn v a b) :
    IsAbsolutelyContinuousOn (fun t ↦ u t - v t) a b := by
  have hneg : IsAbsolutelyContinuousOn (fun t ↦ (-1 : ℝ) • v t) a b :=
    isAbsolutelyContinuousOn_smul (-1) hv
  simpa only [neg_one_smul, sub_eq_add_neg] using isAbsolutelyContinuousOn_add hu hneg

/-- Composing an absolutely continuous curve `γ` on `[a, b]` with a Lipschitz map `f : E → F` into
a finite-dimensional real normed space `F` yields an absolutely continuous curve `f ∘ γ`. -/
theorem isAbsolutelyContinuousOn_comp_lipschitz [FiniteDimensional ℝ F]
    {f : E → F} {γ : ℝ → E} {s : Set E} {K : ℝ≥0} {a b : ℝ} (hab : a ≤ b)
    (hf : LipschitzOnWith K f s) (hmap : MapsTo γ (Icc a b) s)
    (hγ : IsAbsolutelyContinuousOn γ a b) :
    IsAbsolutelyContinuousOn (f ∘ γ) a b :=
  isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval hab
    (hf.comp_absolutelyContinuousOnInterval (uIcc_of_le hab ▸ hmap)
      (hγ.absolutelyContinuousOnInterval hab))

/-- In a complete real normed space, an absolutely continuous curve `γ` on `[a, b]` (`a ≤ b`)
satisfies `HasDerivAt γ (deriv γ t) t` almost everywhere on `Icc a b`. -/
theorem IsAbsolutelyContinuousOn.ae_hasDerivAt_deriv [CompleteSpace E] {γ : ℝ → E} {a b : ℝ}
    (hab : a ≤ b) (hγ : IsAbsolutelyContinuousOn γ a b) :
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt γ (deriv γ t) t := by
  obtain ⟨v, hv, hrep⟩ := hγ
  filter_upwards [IsAbsolutelyContinuousOn.ae_hasDerivAt hab hv hrep] with t hdt
  rwa [hdt.deriv]

/-- On a finite-dimensional real normed space, the derivative of an absolutely continuous curve on
`[a, b]` (`a ≤ b`) is interval integrable on `a..b`. -/
theorem IsAbsolutelyContinuousOn.intervalIntegrable_deriv [FiniteDimensional ℝ E] {γ : ℝ → E}
    {a b : ℝ} (hab : a ≤ b) (hγ : IsAbsolutelyContinuousOn γ a b) :
    IntervalIntegrable (deriv γ) volume a b :=
  (hγ.absolutelyContinuousOnInterval hab).intervalIntegrable_deriv_of_finiteDimensional

/-- Fundamental theorem of calculus for `ODE.IsAbsolutelyContinuousOn` on a finite-dimensional
real normed space: `∫ s in a..b, deriv γ s = γ b - γ a`. -/
theorem IsAbsolutelyContinuousOn.integral_deriv_eq_sub [FiniteDimensional ℝ E] {γ : ℝ → E}
    {a b : ℝ} (hab : a ≤ b) (hγ : IsAbsolutelyContinuousOn γ a b) :
    ∫ s in a..b, deriv γ s = γ b - γ a :=
  (hγ.absolutelyContinuousOnInterval hab).integral_deriv_eq_sub_of_finiteDimensional

end ACCalculus

section QuadraticEnergy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `u : ℝ → E` is absolutely continuous on `[a, b]` (`a ≤ b`) in a real inner product space,
then `t ↦ ‖u t‖ ^ 2` is absolutely continuous on `[a, b]`. -/
theorem isAbsolutelyContinuousOn_norm_sq {u : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hu : IsAbsolutelyContinuousOn u a b) :
    IsAbsolutelyContinuousOn (fun t ↦ ‖u t‖ ^ 2) a b := by
  have hsmooth : ContDiff ℝ 1 (fun x : E ↦ ‖x‖ ^ 2) := (contDiff_norm_sq ℝ).of_le le_top
  exact isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval hab
    ((hu.absolutelyContinuousOnInterval hab).comp_of_contDiffAt fun _ _ ↦ hsmooth.contDiffAt)

/-- If `u : ℝ → E` is absolutely continuous on `[a, b]` (`a ≤ b`) in a real inner product space,
then `t ↦ (1 / 2) * ‖u t‖ ^ 2` is absolutely continuous on `[a, b]`. -/
theorem isAbsolutelyContinuousOn_half_norm_sq {u : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hu : IsAbsolutelyContinuousOn u a b) :
    IsAbsolutelyContinuousOn (fun t ↦ (1 / 2) * ‖u t‖ ^ 2) a b :=
  isAbsolutelyContinuousOn_smul (1 / 2 : ℝ) (isAbsolutelyContinuousOn_norm_sq hab hu)

/-- Almost-everywhere chain rule for `t ↦ ‖u t‖ ^ 2` along an absolutely continuous curve in a real
Hilbert space. -/
theorem ae_hasDerivAt_norm_sq [CompleteSpace E] {u : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hu : IsAbsolutelyContinuousOn u a b) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (fun s ↦ ‖u s‖ ^ 2) (2 * ⟪u t, deriv u t⟫_ℝ) t := by
  filter_upwards [hu.ae_hasDerivAt_deriv hab] with t hdt
  have hinner : HasDerivAt (fun s ↦ ‖u s‖ ^ 2) (⟪u t, deriv u t⟫_ℝ + ⟪deriv u t, u t⟫_ℝ) t := by
    simpa only [real_inner_self_eq_norm_sq] using hdt.inner ℝ hdt
  exact hinner.congr_deriv (by rw [real_inner_comm (deriv u t) (u t), two_mul])

/-- Almost-everywhere derivative formula `deriv (fun s ↦ ‖u s‖ ^ 2) t = 2 * ⟪u t, deriv u t⟫_ℝ`
along an absolutely continuous curve in a real Hilbert space. -/
theorem ae_deriv_norm_sq [CompleteSpace E] {u : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hu : IsAbsolutelyContinuousOn u a b) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      deriv (fun s ↦ ‖u s‖ ^ 2) t = 2 * ⟪u t, deriv u t⟫_ℝ := by
  filter_upwards [ae_hasDerivAt_norm_sq hab hu] with t hdt
  exact hdt.deriv

/-- Almost-everywhere chain rule for the quadratic energy `t ↦ (1 / 2) * ‖u t‖ ^ 2` along an
absolutely continuous curve in a real Hilbert space. -/
theorem ae_hasDerivAt_half_norm_sq [CompleteSpace E] {u : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hu : IsAbsolutelyContinuousOn u a b) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (fun s ↦ (1 / 2) * ‖u s‖ ^ 2) ⟪u t, deriv u t⟫_ℝ t := by
  filter_upwards [ae_hasDerivAt_norm_sq hab hu] with t hdt
  exact (hdt.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)

/-- Almost-everywhere derivative formula
`deriv (fun s ↦ (1 / 2) * ‖u s‖ ^ 2) t = ⟪u t, deriv u t⟫_ℝ` along an absolutely continuous curve
in a real Hilbert space. -/
theorem ae_deriv_half_norm_sq [CompleteSpace E] {u : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hu : IsAbsolutelyContinuousOn u a b) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      deriv (fun s ↦ (1 / 2) * ‖u s‖ ^ 2) t = ⟪u t, deriv u t⟫_ℝ := by
  filter_upwards [ae_hasDerivAt_half_norm_sq hab hu] with t hdt
  exact hdt.deriv

end QuadraticEnergy

/-! ### 2. Absolutely Continuous Square-Root Dissipation Comparison -/

section SqrtDissipation

/-- **Absolutely continuous square-root dissipation comparison on `[a, b]`**: if `V : ℝ → ℝ` is
nonnegative and absolutely continuous on `[a, b]` (`a ≤ b`) and satisfies
`(1 / 2) * deriv V t ≤ -m * V t + B * Real.sqrt (V t)` almost everywhere on `[a, b]` (`0 < m`,
`0 ≤ B`), then for every `t ∈ Icc a b`,
`Real.sqrt (V t) ≤ Real.exp (-m * (t - a)) * Real.sqrt (V a) +`
`(B / m) * (1 - Real.exp (-m * (t - a)))`. -/
theorem sqrt_le_exp_add_div_of_ac_deriv_le_Icc {V : ℝ → ℝ} {a b m B : ℝ}
    (hab : a ≤ b) (hm : 0 < m) (hB : 0 ≤ B)
    (hV_nn : ∀ t ∈ Icc a b, 0 ≤ V t) (hV_ac : IsAbsolutelyContinuousOn V a b)
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc a b),
      (1 / 2) * deriv V t ≤ -m * V t + B * Real.sqrt (V t)) :
    ∀ t ∈ Icc a b,
      Real.sqrt (V t) ≤
        Real.exp (-m * (t - a)) * Real.sqrt (V a) + (B / m) * (1 - Real.exp (-m * (t - a))) := by
  intro t ht
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hV_ac_t : AbsolutelyContinuousOnInterval V a t :=
    (hV_ac.mono le_rfl ht.1 ht.2).absolutelyContinuousOnInterval ht.1
  have hε_bound : ∀ ε > 0, Real.sqrt (V t) ≤
      Real.exp (-m * (t - a)) * Real.sqrt (V a + ε ^ 2) +
        (ε + B / m) * (1 - Real.exp (-m * (t - a))) := by
    intro ε hε
    let W : ℝ → ℝ := fun s ↦ Real.exp (m * (s - a)) * Real.sqrt (V s + ε ^ 2)
    have hVeps_pos : ∀ s ∈ Icc a t, 0 < V s + ε ^ 2 := fun s hs ↦
      add_pos_of_nonneg_of_pos (hV_nn s (hsub hs)) (sq_pos_of_pos hε)
    have hsqrt_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.sqrt (V s + ε ^ 2)) a t := by
      have hadd : AbsolutelyContinuousOnInterval (fun s ↦ V s + ε ^ 2) a t :=
        hV_ac_t.add (LipschitzWith.const (ε ^ 2)).lipschitzOnWith.absolutelyContinuousOnInterval
      exact hadd.comp_of_contDiffAt fun _ ⟨s, hs, hEq⟩ ↦
        hEq ▸ Real.contDiffAt_sqrt (hVeps_pos s (uIcc_of_le ht.1 ▸ hs)).ne'
    have hexp_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (m * (s - a))) a t := by
      have hsmooth : ContDiff ℝ 1 (fun s : ℝ ↦ Real.exp (m * (s - a))) :=
        Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
      have hid : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ s) a t :=
        LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
      exact hid.comp_of_contDiffAt fun _ _ ↦ hsmooth.contDiffAt
    have hW_ac : AbsolutelyContinuousOnInterval W a t := hexp_ac.mul hsqrt_ac
    have hW_deriv_le : ∀ᵐ s ∂volume.restrict (Icc a t),
        deriv W s ≤ Real.exp (m * (s - a)) * (m * ε + B) := by
      have hae_V : ∀ᵐ s ∂volume.restrict (Icc a t), HasDerivAt V (deriv V s) s :=
        ae_restrict_of_ae_restrict_of_subset hsub (hV_ac.ae_hasDerivAt_deriv hab)
      have hae_ineq := ae_restrict_of_ae_restrict_of_subset hsub hderiv
      filter_upwards [ae_restrict_mem measurableSet_Icc, hae_V, hae_ineq] with s hs hdV hineq
      have hpos : 0 < V s + ε ^ 2 := hVeps_pos s hs
      have hsq_pos : 0 < Real.sqrt (V s + ε ^ 2) := Real.sqrt_pos.mpr hpos
      have hd_exp : HasDerivAt (fun r ↦ Real.exp (m * (r - a)))
          (m * Real.exp (m * (s - a))) s := by
        simpa [mul_comm] using (((hasDerivAt_id s).sub_const a).const_mul m).exp
      have hd_sqrt : HasDerivAt (fun r ↦ Real.sqrt (V r + ε ^ 2))
          (deriv V s / (2 * Real.sqrt (V s + ε ^ 2))) s := by
        have h := (Real.hasDerivAt_sqrt hpos.ne').comp s (hdV.add_const (ε ^ 2))
        exact h.congr_deriv (by ring)
      have hdW : HasDerivAt W
          (Real.exp (m * (s - a)) *
            ((m * (V s + ε ^ 2) + (1 / 2) * deriv V s) / Real.sqrt (V s + ε ^ 2))) s := by
        refine (hd_exp.mul hd_sqrt).congr_deriv ?_
        have hsq_eq : Real.sqrt (V s + ε ^ 2) * Real.sqrt (V s + ε ^ 2) = V s + ε ^ 2 :=
          Real.mul_self_sqrt hpos.le
        field_simp [hsq_pos.ne']
        nlinarith [hsq_eq]
      rw [hdW.deriv]
      have hnum :
          m * (V s + ε ^ 2) + (1 / 2) * deriv V s ≤ m * ε ^ 2 + B * Real.sqrt (V s) := by
        linarith
      have hε_le : ε ≤ Real.sqrt (V s + ε ^ 2) := by
        calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.le).symm
          _ ≤ Real.sqrt (V s + ε ^ 2) :=
            Real.sqrt_le_sqrt (le_add_of_nonneg_left (hV_nn s (hsub hs)))
      have hsqrt_le : Real.sqrt (V s) ≤ Real.sqrt (V s + ε ^ 2) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
      have hfrac_le : (m * (V s + ε ^ 2) + (1 / 2) * deriv V s) / Real.sqrt (V s + ε ^ 2) ≤
          m * ε + B := by
        rw [div_le_iff₀ hsq_pos]
        have h1 : m * ε ^ 2 ≤ m * ε * Real.sqrt (V s + ε ^ 2) := by
          have := mul_le_mul_of_nonneg_left hε_le (mul_nonneg hm.le hε.le)
          linarith
        have h2 : B * Real.sqrt (V s) ≤ B * Real.sqrt (V s + ε ^ 2) :=
          mul_le_mul_of_nonneg_left hsqrt_le hB
        linarith
      exact mul_le_mul_of_nonneg_left hfrac_le (Real.exp_nonneg _)
    have hrhs_int :
        IntervalIntegrable (fun s ↦ Real.exp (m * (s - a)) * (m * ε + B)) volume a t :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
        |>.mul continuous_const).intervalIntegrable a t
    have hint_le : W t - W a ≤ ∫ s in a..t, Real.exp (m * (s - a)) * (m * ε + B) := by
      rw [← hW_ac.integral_deriv_eq_sub]
      exact intervalIntegral.integral_mono_ae_restrict ht.1 hW_ac.intervalIntegrable_deriv
        hrhs_int hW_deriv_le
    have hrhs_eval : ∫ s in a..t, Real.exp (m * (s - a)) * (m * ε + B) =
        (ε + B / m) * (Real.exp (m * (t - a)) - 1) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s ↦ (ε + B / m) * Real.exp (m * (s - a)))
        (f' := fun s ↦ Real.exp (m * (s - a)) * (m * ε + B))
        (fun s _ ↦ by
          have hd : HasDerivAt (fun r ↦ Real.exp (m * (r - a)))
              (m * Real.exp (m * (s - a))) s := by
            simpa [mul_comm] using (((hasDerivAt_id s).sub_const a).const_mul m).exp
          exact (hd.const_mul (ε + B / m)).congr_deriv (by field_simp [hm.ne']))
        hrhs_int
      rw [hftc]
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
      ring
    rw [hrhs_eval] at hint_le
    have hWa : W a = Real.sqrt (V a + ε ^ 2) := by simp [W]
    have hWt_le : Real.exp (m * (t - a)) * Real.sqrt (V t + ε ^ 2) ≤
        Real.sqrt (V a + ε ^ 2) + (ε + B / m) * (Real.exp (m * (t - a)) - 1) := by
      dsimp only [W] at hint_le; linarith [hWa]
    have hmul := mul_le_mul_of_nonneg_left hWt_le (Real.exp_nonneg (-m * (t - a)))
    have hexp_cancel : Real.exp (-m * (t - a)) * Real.exp (m * (t - a)) = 1 := by
      rw [← Real.exp_add]; simp [neg_mul]
    have hsqrt_le : Real.sqrt (V t) ≤ Real.sqrt (V t + ε ^ 2) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
    have hstep : Real.sqrt (V t + ε ^ 2) ≤
        Real.exp (-m * (t - a)) * Real.sqrt (V a + ε ^ 2) +
          (ε + B / m) * (1 - Real.exp (-m * (t - a))) := by
      calc Real.sqrt (V t + ε ^ 2)
          = Real.exp (-m * (t - a)) * (Real.exp (m * (t - a)) * Real.sqrt (V t + ε ^ 2)) := by
              rw [← mul_assoc, hexp_cancel, one_mul]
        _ ≤ Real.exp (-m * (t - a)) *
              (Real.sqrt (V a + ε ^ 2) + (ε + B / m) * (Real.exp (m * (t - a)) - 1)) := hmul
        _ = Real.exp (-m * (t - a)) * Real.sqrt (V a + ε ^ 2) +
              (ε + B / m) * (1 - Real.exp (-m * (t - a))) := by
              linear_combination (ε + B / m) * hexp_cancel
    exact hsqrt_le.trans hstep
  have htend : Tendsto
      (fun ε : ℝ ↦ Real.exp (-m * (t - a)) * Real.sqrt (V a + ε ^ 2) +
        (ε + B / m) * (1 - Real.exp (-m * (t - a))))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.exp (-m * (t - a)) * Real.sqrt (V a) +
        (B / m) * (1 - Real.exp (-m * (t - a))))) := by
    have hcont : Continuous (fun ε : ℝ ↦ Real.exp (-m * (t - a)) * Real.sqrt (V a + ε ^ 2) +
        (ε + B / m) * (1 - Real.exp (-m * (t - a)))) := by
      fun_prop
    have hlim :=
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa only [sq, mul_zero, add_zero, zero_add] using hlim
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε ↦ hε_bound ε hε)

/-- **Absolutely continuous square-root dissipation comparison on `[0, T]`**: if `V : ℝ → ℝ` is
nonnegative and absolutely continuous on `[0, T]` (`0 ≤ T`) and satisfies
`(1 / 2) * deriv V t ≤ -m * V t + B * Real.sqrt (V t)` almost everywhere on `[0, T]` (`0 < m`,
`0 ≤ B`), then for every `t ∈ Icc 0 T`,
`Real.sqrt (V t) ≤ Real.exp (-m * t) * Real.sqrt (V 0) + (B / m) * (1 - Real.exp (-m * t))`. -/
theorem sqrt_le_exp_add_div_of_ac_deriv_le {V : ℝ → ℝ} {T m B : ℝ}
    (hT : 0 ≤ T) (hm : 0 < m) (hB : 0 ≤ B)
    (hV_nn : ∀ t ∈ Icc 0 T, 0 ≤ V t) (hV_ac : IsAbsolutelyContinuousOn V 0 T)
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      (1 / 2) * deriv V t ≤ -m * V t + B * Real.sqrt (V t)) :
    ∀ t ∈ Icc 0 T,
      Real.sqrt (V t) ≤
        Real.exp (-m * t) * Real.sqrt (V 0) + (B / m) * (1 - Real.exp (-m * t)) := by
  simpa only [sub_zero] using sqrt_le_exp_add_div_of_ac_deriv_le_Icc hT hm hB hV_nn hV_ac hderiv

/-- **Half-line square-root dissipation comparison on `[0, ∞)`**: if `V : ℝ → ℝ` is nonnegative
on `[0, ∞)`, absolutely continuous on every `[0, T]` (`T ≥ 0`), and satisfies
`(1 / 2) * deriv V t ≤ -m * V t + B * Real.sqrt (V t)` almost everywhere on `Ici 0` (`0 < m`,
`0 ≤ B`), then for all `t ≥ 0`,
`Real.sqrt (V t) ≤ Real.exp (-m * t) * Real.sqrt (V 0) + (B / m) * (1 - Real.exp (-m * t))`. -/
theorem sqrt_le_exp_add_div_of_local_ac_deriv_le {V : ℝ → ℝ} {m B : ℝ}
    (hm : 0 < m) (hB : 0 ≤ B) (hV_nn : ∀ t ≥ 0, 0 ≤ V t)
    (hV_ac : ∀ T ≥ 0, IsAbsolutelyContinuousOn V 0 T)
    (hderiv : ∀ᵐ t ∂volume.restrict (Ici 0),
      (1 / 2) * deriv V t ≤ -m * V t + B * Real.sqrt (V t)) :
    ∀ t ≥ 0,
      Real.sqrt (V t) ≤
        Real.exp (-m * t) * Real.sqrt (V 0) + (B / m) * (1 - Real.exp (-m * t)) := by
  intro t ht
  exact sqrt_le_exp_add_div_of_ac_deriv_le ht hm hB (fun s hs ↦ hV_nn s hs.1) (hV_ac t ht)
    (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hderiv) t ⟨ht, le_rfl⟩

/-- **Asymptotic `limsup` bound from an exponential envelope**: if `r : ℝ → ℝ` is nonnegative
on `[0, ∞)` and satisfies
`r t ≤ Real.exp (-m * t) * r 0 + (B / m) * (1 - Real.exp (-m * t))` for all `t ≥ 0` (`0 < m`),
then `Filter.limsup r Filter.atTop ≤ B / m`. -/
theorem limsup_le_div_of_exp_bound {r : ℝ → ℝ} {m B : ℝ} (hm : 0 < m)
    (hr_nn : ∀ t ≥ 0, 0 ≤ r t)
    (hbound : ∀ t ≥ 0, r t ≤ Real.exp (-m * t) * r 0 + (B / m) * (1 - Real.exp (-m * t))) :
    limsup r atTop ≤ B / m := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-m * t) * r 0 + (B / m) * (1 - Real.exp (-m * t))
  have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-m * t)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ ↦ m * t) atTop atTop :=
      Tendsto.const_mul_atTop hm tendsto_id
    simpa only [Function.comp_def, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
  have hg_lim : Tendsto g atTop (𝓝 (B / m)) := by
    have h := (hexp_lim.mul_const (r 0)).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_lim).const_mul (B / m))
    simpa only [zero_mul, sub_zero, mul_one, zero_add] using h
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop r :=
    isCoboundedUnder_le_of_eventually_le (l := atTop) (x := (0 : ℝ))
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hr_nn t ht)
  have hle : limsup r atTop ≤ limsup g atTop :=
    limsup_le_limsup (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hbound t ht)
      hcobdd hg_lim.isBoundedUnder_le
  exact hle.trans_eq hg_lim.limsup_eq

/-- **Asymptotic `limsup` bound for square-root dissipation on `[0, ∞)`**: under the hypotheses of
`ODE.sqrt_le_exp_add_div_of_local_ac_deriv_le`,
`Filter.limsup (fun t ↦ Real.sqrt (V t)) Filter.atTop ≤ B / m`. -/
theorem limsup_sqrt_le_div_of_local_ac_deriv_le {V : ℝ → ℝ} {m B : ℝ}
    (hm : 0 < m) (hB : 0 ≤ B) (hV_nn : ∀ t ≥ 0, 0 ≤ V t)
    (hV_ac : ∀ T ≥ 0, IsAbsolutelyContinuousOn V 0 T)
    (hderiv : ∀ᵐ t ∂volume.restrict (Ici 0),
      (1 / 2) * deriv V t ≤ -m * V t + B * Real.sqrt (V t)) :
    limsup (fun t ↦ Real.sqrt (V t)) atTop ≤ B / m :=
  limsup_le_div_of_exp_bound hm (fun t _ ↦ Real.sqrt_nonneg (V t))
    (sqrt_le_exp_add_div_of_local_ac_deriv_le hm hB hV_nn hV_ac hderiv)

end SqrtDissipation

/-! ### 3. First-Exit Tube Invariance Lemma -/

section FirstExitTube

/-- **First-exit tube invariance**: if `r : ℝ → ℝ` is continuous on `[0, tf]` (`0 ≤ tf`),
`0 < A`, `max (r 0) (B / A) < R`, and for every subhorizon `T ∈ Icc 0 tf` the strict tube
condition `∀ t ∈ Icc 0 T, r t < R` implies the exponential envelope
`∀ t ∈ Icc 0 T, r t ≤ Real.exp (-A * t) * r 0 + (B / A) * (1 - Real.exp (-A * t))`, then both
`∀ t ∈ Icc 0 tf, r t < R` and the exponential envelope hold on the entire interval `[0, tf]`. -/
theorem forall_lt_and_exp_bound_of_first_exit_bound {r : ℝ → ℝ} {tf A B R : ℝ}
    (htf : 0 ≤ tf) (hA : 0 < A) (hr : ContinuousOn r (Icc 0 tf))
    (hinit : max (r 0) (B / A) < R)
    (hstep : ∀ T ∈ Icc 0 tf, (∀ t ∈ Icc 0 T, r t < R) →
      ∀ t ∈ Icc 0 T, r t ≤ Real.exp (-A * t) * r 0 + (B / A) * (1 - Real.exp (-A * t))) :
    (∀ t ∈ Icc 0 tf, r t < R) ∧
      (∀ t ∈ Icc 0 tf,
        r t ≤ Real.exp (-A * t) * r 0 + (B / A) * (1 - Real.exp (-A * t))) := by
  have hlt : ∀ t ∈ Icc 0 tf, r t < R := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t₀, ht₀, hRt₀⟩ := hnot
    let S : Set ℝ := {t ∈ Icc 0 tf | R ≤ r t}
    have hS_closed : IsClosed S := hr.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_ne : S.Nonempty := ⟨t₀, ht₀, hRt₀⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    let tstar : ℝ := sInf S
    have htstar_mem : tstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hr0_lt : r 0 < R := (le_max_left _ _).trans_lt hinit
    have htstar_pos : 0 < tstar :=
      lt_of_le_of_ne htstar_mem.1.1 fun h0 ↦ by linarith [h0 ▸ htstar_mem.2, hr0_lt]
    have hIco_bound : ∀ T ∈ Ico 0 tstar, r T ≤ max (r 0) (B / A) := by
      intro T hT
      have hT_mem : T ∈ Icc 0 tf := ⟨hT.1, hT.2.le.trans htstar_mem.1.2⟩
      have hT_lt : ∀ t ∈ Icc 0 T, r t < R := by
        intro t ht
        by_contra hge
        exact not_le_of_gt (ht.2.trans_lt hT.2)
          (csInf_le hS_bdd ⟨⟨ht.1, ht.2.trans hT_mem.2⟩, not_lt.mp hge⟩)
      have hexp := hstep T hT_mem hT_lt T ⟨hT.1, le_rfl⟩
      have hα_le : Real.exp (-A * T) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA.le) hT.1)
      have hα_nn : 0 ≤ Real.exp (-A * T) := Real.exp_nonneg _
      have h1α_nn : 0 ≤ 1 - Real.exp (-A * T) := sub_nonneg.mpr hα_le
      have hconv : Real.exp (-A * T) * r 0 + (B / A) * (1 - Real.exp (-A * T)) ≤
          max (r 0) (B / A) := by
        calc Real.exp (-A * T) * r 0 + (B / A) * (1 - Real.exp (-A * T))
            ≤ Real.exp (-A * T) * max (r 0) (B / A) +
                max (r 0) (B / A) * (1 - Real.exp (-A * T)) :=
              add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hα_nn)
                (mul_le_mul_of_nonneg_right (le_max_right _ _) h1α_nn)
          _ = max (r 0) (B / A) := by ring
      exact hexp.trans hconv
    have hcont_at : ContinuousWithinAt r (Ico 0 tstar) tstar :=
      (hr tstar htstar_mem.1).mono fun s hs ↦ ⟨hs.1, hs.2.le.trans htstar_mem.1.2⟩
    have hne : (𝓝[Ico 0 tstar] tstar).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT htstar_pos]; infer_instance
    have hle_max : r tstar ≤ max (r 0) (B / A) :=
      le_of_tendsto hcont_at (eventually_nhdsWithin_of_forall hIco_bound)
    linarith [htstar_mem.2, hinit]
  exact ⟨hlt, hstep tf ⟨htf, le_rfl⟩ hlt⟩

end FirstExitTube

/-! ### 4. Projected-Orthant Inner Product Dissipation and AC Forward Invariance -/

section PosOrthantInvariance

/-- Monotone inner-product dissipation for `PaperLib.Optimization.posOrthantProj`: for any
`q, qHat ∈ PaperLib.Optimization.euclidNonnegOrthant n` and `v : EuclideanSpace ℝ (Fin n)`,
`⟪q - qHat, PaperLib.Optimization.posOrthantProj q v⟫_ℝ ≤ ⟪q - qHat, v⟫_ℝ`. -/
theorem inner_sub_posOrthantProj_le {n : ℕ} {q qHat : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ PaperLib.Optimization.euclidNonnegOrthant n)
    (hqHat : qHat ∈ PaperLib.Optimization.euclidNonnegOrthant n)
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪q - qHat, PaperLib.Optimization.posOrthantProj q v⟫_ℝ ≤ ⟪q - qHat, v⟫_ℝ := by
  rw [← PaperLib.Optimization.vectorFieldProj_euclidNonnegOrthant_eq hq v]
  have hvi := PaperLib.Optimization.inner_sub_vectorFieldProj_le_zero'
    (PaperLib.Optimization.convex_euclidNonnegOrthant n) hq hqHat v
  rw [inner_sub_right] at hvi
  linarith

/-- Unconditional contractivity of `PaperLib.Optimization.posOrthantProj`:
`‖PaperLib.Optimization.posOrthantProj q v‖ ≤ ‖v‖` for all `q, v : EuclideanSpace ℝ (Fin n)`. -/
theorem norm_posOrthantProj_le {n : ℕ} (q v : EuclideanSpace ℝ (Fin n)) :
    ‖PaperLib.Optimization.posOrthantProj q v‖ ≤ ‖v‖ := by
  have hsq : ‖PaperLib.Optimization.posOrthantProj q v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [PaperLib.Optimization.posOrthantProj_apply,
      PaperLib.Optimization.scalarPosProj_def]
    split_ifs
    · simp only [norm_zero, zero_pow two_ne_zero]
      exact sq_nonneg _
    · exact le_rfl
  nlinarith [norm_nonneg (PaperLib.Optimization.posOrthantProj q v), norm_nonneg v]

/-- Auxiliary $C^1$ quadratic negative-part penalty `ψ(x) = (max (-x) 0)^2 / 2` and its exact
derivative `-max (-x) 0`. -/
private lemma hasDerivAt_half_sq_max_neg (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (max (-y) 0) ^ 2 / 2) (-max (-x) 0) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun y : ℝ ↦ (max (-y) 0) ^ 2 / 2) =ᶠ[𝓝 x] fun y : ℝ ↦ y ^ 2 / 2 := by
      filter_upwards [gt_mem_nhds hx] with y hy
      rw [max_eq_left (by linarith : (0 : ℝ) ≤ -y), neg_sq]
    have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
      simpa using ((hasDerivAt_id x).pow 2).div_const 2
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ -x), neg_neg]
    exact hd.congr_of_eventuallyEq hev
  · rw [neg_zero, max_self, neg_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (mul_pos zero_lt_two hc)] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    simp only [zero_add, neg_zero, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, sub_zero, smul_eq_mul, mul_zero, Real.norm_eq_abs]
    have hmax_le : max (-h) 0 ≤ |h| := max_le (neg_le_abs h) (abs_nonneg h)
    have hmax_nn : 0 ≤ max (-h) 0 := le_max_right (-h) 0
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) zero_le_two)]
    have hsq_le : (max (-h) 0) ^ 2 ≤ |h| ^ 2 := by nlinarith
    have hhalf : |h| ^ 2 / 2 ≤ c * |h| := by
      nlinarith [abs_nonneg h, hh]
    linarith
  · have hev : (fun y : ℝ ↦ (max (-y) 0) ^ 2 / 2) =ᶠ[𝓝 x] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [lt_mem_nhds hx] with y hy
      rw [max_eq_right (by linarith : -y ≤ 0)]; norm_num
    rw [max_eq_right (by linarith : -x ≤ 0), neg_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev

private lemma contDiff_half_sq_max_neg :
    ContDiff ℝ 1 (fun y : ℝ ↦ (max (-y) 0) ^ 2 / 2) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_half_sq_max_neg x).differentiableAt, ?_⟩
  have heq : deriv (fun y : ℝ ↦ (max (-y) 0) ^ 2 / 2) = fun x ↦ -max (-x) 0 := by
    ext x; exact (hasDerivAt_half_sq_max_neg x).deriv
  rw [heq]
  fun_prop

/-- **Forward invariance of the nonnegative orthant under absolutely continuous projected flows**:
if `q : ℝ → EuclideanSpace ℝ (Fin n)` is absolutely continuous on `[a, b]` (`a ≤ b`), starts
in `PaperLib.Optimization.euclidNonnegOrthant n`, and satisfies
`deriv q t = PaperLib.Optimization.posOrthantProj (q t) (v t)` almost everywhere on `[a, b]`, then
`q t ∈ PaperLib.Optimization.euclidNonnegOrthant n` for all `t ∈ Icc a b`. -/
theorem mem_euclidNonnegOrthant_of_ac_deriv_eq_posOrthantProj {n : ℕ}
    {q v : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ} (hab : a ≤ b)
    (hq_ac : IsAbsolutelyContinuousOn q a b)
    (hqa : q a ∈ PaperLib.Optimization.euclidNonnegOrthant n)
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc a b),
      deriv q t = PaperLib.Optimization.posOrthantProj (q t) (v t)) :
    ∀ t ∈ Icc a b, q t ∈ PaperLib.Optimization.euclidNonnegOrthant n := by
  intro t ht i
  let projI : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
  let ψ : ℝ → ℝ := fun y ↦ (max (-y) 0) ^ 2 / 2
  let φ : ℝ → ℝ := fun s ↦ ψ (q s i)
  have hqi_ac : AbsolutelyContinuousOnInterval (fun s ↦ q s i) a b :=
    projI.lipschitzWith.comp_absolutelyContinuousOnInterval
      (hq_ac.absolutelyContinuousOnInterval hab)
  have hφ_ac : AbsolutelyContinuousOnInterval φ a b :=
    hqi_ac.comp_of_contDiffAt fun _ _ ↦ contDiff_half_sq_max_neg.contDiffAt
  have hφ_deriv_nonpos : ∀ᵐ s ∂volume.restrict (Icc a t), deriv φ s ≤ 0 := by
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hq_ac.ae_hasDerivAt_deriv hab),
      ae_restrict_of_ae_restrict_of_subset hsub hderiv] with s hdq hproj
    have hdqi : HasDerivAt (fun r ↦ q r i) (deriv q s i) s :=
      projI.hasFDerivAt.comp_hasDerivAt s hdq
    have hdφ : HasDerivAt φ (-max (-q s i) 0 * deriv q s i) s := by
      have hcomp := (hasDerivAt_half_sq_max_neg (q s i)).comp s hdqi
      exact hcomp
    rw [hdφ.deriv, hproj, PaperLib.Optimization.posOrthantProj_apply]
    rcases le_or_gt 0 (q s i) with hqsi | hqsi
    · rw [max_eq_right (by linarith : -q s i ≤ 0)]; simp
    · rw [PaperLib.Optimization.scalarPosProj_of_nonpos hqsi.le]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_right _ _)) (le_max_right _ _)
  have hφ_sub : φ t - φ a ≤ 0 := by
    have hsub : uIcc a t ⊆ uIcc a b := by
      rw [uIcc_of_le ht.1, uIcc_of_le hab]
      exact Icc_subset_Icc_right ht.2
    have hφ_t := hφ_ac.mono hsub
    rw [← hφ_t.integral_deriv_eq_sub]
    have h0 := intervalIntegral.integral_mono_ae_restrict ht.1 hφ_t.intervalIntegrable_deriv
      intervalIntegrable_const hφ_deriv_nonpos
    simpa only [intervalIntegral.integral_zero] using h0
  have hφa : φ a = 0 := by
    dsimp only [φ, ψ]
    rw [max_eq_right (by linarith [hqa i] : -q a i ≤ 0)]; norm_num
  have hφt_nn : 0 ≤ φ t := div_nonneg (sq_nonneg _) zero_le_two
  have hsq0 : (max (-q t i) 0) ^ 2 = 0 := by dsimp only [φ, ψ] at hφ_sub hφa hφt_nn; linarith
  have hmax0 : max (-q t i) 0 = 0 := sq_eq_zero_iff.mp hsq0
  linarith [le_max_left (-q t i) 0]

end PosOrthantInvariance

/-! ### 5. Equality Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- **Parametric exact equality witness for square-root dissipation**: for every `m > 0`, `B ≥ 0`,
and `r₀ ≥ 0`, the smooth function
`V t = (Real.exp (-m * t) * r₀ + (B / m) * (1 - Real.exp (-m * t))) ^ 2` satisfies all hypotheses
of `ODE.sqrt_le_exp_add_div_of_local_ac_deriv_le` with exact equality in both the pointwise
exponential bound and the asymptotic limit `Filter.limsup = B / m`. -/
theorem sqrt_dissipation_equality_witness {m B r₀ : ℝ}
    (hm : 0 < m) (hB : 0 ≤ B) (hr₀ : 0 ≤ r₀) :
    ∃ V : ℝ → ℝ,
      (∀ t ≥ 0, 0 ≤ V t) ∧
      (∀ T ≥ 0, IsAbsolutelyContinuousOn V 0 T) ∧
      (∀ᵐ t ∂volume.restrict (Ici 0),
        (1 / 2) * deriv V t = -m * V t + B * Real.sqrt (V t)) ∧
      (∀ t ≥ 0, Real.sqrt (V t) =
        Real.exp (-m * t) * Real.sqrt (V 0) + (B / m) * (1 - Real.exp (-m * t))) ∧
      limsup (fun t ↦ Real.sqrt (V t)) atTop = B / m := by
  let r : ℝ → ℝ := fun t ↦ Real.exp (-m * t) * r₀ + (B / m) * (1 - Real.exp (-m * t))
  let V : ℝ → ℝ := fun t ↦ (r t) ^ 2
  have hr_nn : ∀ t ≥ 0, 0 ≤ r t := fun t ht ↦ by
    have h1 : Real.exp (-m * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm.le) ht)
    exact add_nonneg (mul_nonneg (Real.exp_nonneg _) hr₀)
      (mul_nonneg (div_nonneg hB hm.le) (sub_nonneg.mpr h1))
  have hr_deriv : ∀ t : ℝ, HasDerivAt r (-m * r t + B) t := fun t ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp (-m * s)) (-m * Real.exp (-m * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-m)).exp
    have h1 := (hexp.mul_const r₀).add (((hexp.const_sub 1)).const_mul (B / m))
    refine h1.congr_deriv ?_
    dsimp only [r]
    field_simp [hm.ne']
    ring
  have hV_deriv : ∀ t : ℝ, HasDerivAt V (2 * r t * (-m * r t + B)) t := fun t ↦ by
    have h := (hr_deriv t).pow 2
    exact h.congr_deriv (by ring)
  have hV_ac : ∀ T ≥ 0, IsAbsolutelyContinuousOn V 0 T := fun T hT ↦ by
    have hcont : Continuous (fun t ↦ 2 * r t * (-m * r t + B)) := by fun_prop
    refine ⟨fun t ↦ 2 * r t * (-m * r t + B), hcont.intervalIntegrable 0 T, fun t _ ↦ ?_⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hV_deriv s)
      (hcont.intervalIntegrable 0 t)
    linarith
  have hV0 : Real.sqrt (V 0) = r₀ := by
    simp [V, r, Real.sqrt_sq hr₀]
  have hsqrt_eq : ∀ t ≥ 0, Real.sqrt (V t) = r t := fun t ht ↦ Real.sqrt_sq (hr_nn t ht)
  have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-m * t)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ ↦ m * t) atTop atTop := Tendsto.const_mul_atTop hm tendsto_id
    simpa only [Function.comp_def, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
  have hr_lim : Tendsto r atTop (𝓝 (B / m)) := by
    have h := (hexp_lim.mul_const r₀).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_lim).const_mul (B / m))
    simpa only [zero_mul, sub_zero, mul_one, zero_add] using h
  have hsqrt_lim : Tendsto (fun t ↦ Real.sqrt (V t)) atTop (𝓝 (B / m)) :=
    hr_lim.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ (hsqrt_eq t ht).symm)
  refine ⟨V, fun t _ ↦ sq_nonneg (r t), hV_ac, ?_, ?_, hsqrt_lim.limsup_eq⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [(hV_deriv t).deriv, hsqrt_eq t ht]
    dsimp only [V]
    ring
  · intro t ht
    rw [hsqrt_eq t ht, hV0]

/-- **Non-smooth zero-crossing witness**: on `[0, 2]`, `V t = (max (1 - t) 0) ^ 2` is nonnegative
and absolutely continuous, satisfies `(1 / 2) * deriv V t ≤ -V t` everywhere on `[0, 2]`, vanishes
identically on `[1, 2]`, has non-differentiable square root `Real.sqrt (V t) = max (1 - t) 0` at
`t = 1`, and satisfies `Real.sqrt (V t) ≤ Real.exp (-t)` on `[0, 2]`. -/
theorem sqrt_dissipation_zero_crossing_witness :
    ∃ V : ℝ → ℝ,
      (∀ t ∈ Icc (0 : ℝ) 2, 0 ≤ V t) ∧
      IsAbsolutelyContinuousOn V 0 2 ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 2),
        (1 / 2) * deriv V t ≤ -1 * V t + 0 * Real.sqrt (V t)) ∧
      (∀ t ∈ Icc (1 : ℝ) 2, V t = 0) ∧
      ¬ DifferentiableAt ℝ (fun t ↦ Real.sqrt (V t)) 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 2, Real.sqrt (V t) ≤ Real.exp (-t)) := by
  let V : ℝ → ℝ := fun t ↦ (max (1 - t) 0) ^ 2
  have hV_eq : V = fun t ↦ 2 * ((max (-(t - 1)) 0) ^ 2 / 2) := by
    ext t; dsimp only [V]; ring_nf
  have hV_deriv : ∀ t : ℝ, HasDerivAt V (-2 * max (1 - t) 0) t := fun t ↦ by
    rw [hV_eq]
    have hd := ((hasDerivAt_half_sq_max_neg (t - 1)).comp t ((hasDerivAt_id t).sub_const 1))
      |>.const_mul (2 : ℝ)
    refine hd.congr_deriv ?_
    rw [neg_sub]; ring
  have hV_ac : IsAbsolutelyContinuousOn V 0 2 := by
    have hcont : Continuous (fun t : ℝ ↦ -2 * max (1 - t) 0) := by fun_prop
    refine ⟨fun t ↦ -2 * max (1 - t) 0, hcont.intervalIntegrable 0 2, fun t _ ↦ ?_⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hV_deriv s)
      (hcont.intervalIntegrable 0 t)
    linarith
  have hineq : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 2),
      (1 / 2) * deriv V t ≤ -1 * V t + 0 * Real.sqrt (V t) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [(hV_deriv t).deriv]
    have hmax_nn : 0 ≤ max (1 - t) 0 := le_max_right _ _
    have hmax_le1 : max (1 - t) 0 ≤ 1 := max_le (by linarith [ht.1]) zero_le_one
    dsimp only [V]
    nlinarith
  have hnot_diff : ¬ DifferentiableAt ℝ (fun t ↦ Real.sqrt (V t)) 1 := by
    intro hdiff
    have hsqrt : (fun t ↦ Real.sqrt (V t)) = fun t ↦ max (1 - t) 0 := by
      ext t; exact Real.sqrt_sq (le_max_right _ _)
    rw [hsqrt] at hdiff
    have hright : HasDerivWithinAt (fun t : ℝ ↦ max (1 - t) 0) (0 : ℝ) (Ici (1 : ℝ)) 1 := by
      refine (hasDerivWithinAt_const (1 : ℝ) (Ici (1 : ℝ)) (0 : ℝ)).congr ?_ (by norm_num)
      intro t ht
      rw [max_eq_right (by linarith [Set.mem_Ici.mp ht] : 1 - t ≤ 0)]
    have hleft : HasDerivWithinAt (fun t : ℝ ↦ max (1 - t) 0) (-1 : ℝ) (Iic (1 : ℝ)) 1 := by
      have hd : HasDerivWithinAt (fun t : ℝ ↦ 1 - t) (-1 : ℝ) (Iic (1 : ℝ)) 1 := by
        simpa using ((hasDerivAt_id (1 : ℝ)).const_sub 1).hasDerivWithinAt (s := Iic (1 : ℝ))
      refine hd.congr ?_ (by norm_num)
      intro t ht
      rw [max_eq_left (by linarith [Set.mem_Iic.mp ht] : (0 : ℝ) ≤ 1 - t)]
    have h1 := hdiff.hasDerivAt.hasDerivWithinAt (s := Ici (1 : ℝ))
    have h2 := hdiff.hasDerivAt.hasDerivWithinAt (s := Iic (1 : ℝ))
    have heq1 : derivWithin (fun t : ℝ ↦ max (1 - t) 0) (Ici (1 : ℝ)) 1 = (0 : ℝ) :=
      hright.derivWithin (uniqueDiffWithinAt_Ici 1)
    have heq2 : derivWithin (fun t : ℝ ↦ max (1 - t) 0) (Iic (1 : ℝ)) 1 = (-1 : ℝ) :=
      hleft.derivWithin (uniqueDiffWithinAt_Iic 1)
    have h1' : derivWithin (fun t : ℝ ↦ max (1 - t) 0) (Ici (1 : ℝ)) 1 =
        deriv (fun t : ℝ ↦ max (1 - t) 0) 1 :=
      h1.derivWithin (uniqueDiffWithinAt_Ici 1)
    have h2' : derivWithin (fun t : ℝ ↦ max (1 - t) 0) (Iic (1 : ℝ)) 1 =
        deriv (fun t : ℝ ↦ max (1 - t) 0) 1 :=
      h2.derivWithin (uniqueDiffWithinAt_Iic 1)
    linarith
  have hbound := sqrt_le_exp_add_div_of_ac_deriv_le (by norm_num : (0 : ℝ) ≤ 2)
    zero_lt_one le_rfl (fun t _ ↦ sq_nonneg _) hV_ac hineq
  refine ⟨V, fun t _ ↦ sq_nonneg _, hV_ac, hineq, fun t ht ↦ ?_, hnot_diff, fun t ht ↦ ?_⟩
  · dsimp only [V]; rw [max_eq_right (by linarith [ht.1] : 1 - t ≤ 0)]; norm_num
  · have hbt := hbound t ht
    have hV0 : Real.sqrt (V 0) = 1 := by simp [V]
    rw [hV0] at hbt
    simpa only [neg_one_mul, zero_div, zero_mul, add_zero, mul_one] using hbt

/-- **Sharpness counterexample for first-exit tube invariance**: when `B / A ≥ R` (here `A = 1`,
`B = 2`, `R = 1`), the smooth curve `r t = 2 * (1 - Real.exp (-t))` on `[0, 1]` starts strictly
inside `(-∞, R)` (`r 0 = 0 < 1`) and satisfies the exponential comparison bound unconditionally on
every subinterval `[0, T]`, yet exits `(-∞, R)` at `t = 1`. -/
theorem first_exit_tube_invariance_sharpness_counterexample :
    ∃ r : ℝ → ℝ,
      ContinuousOn r (Icc (0 : ℝ) 1) ∧
      r 0 < 1 ∧
      (∀ T ∈ Icc (0 : ℝ) 1, (∀ t ∈ Icc 0 T, r t < 1) →
        ∀ t ∈ Icc 0 T, r t ≤ Real.exp (-1 * t) * r 0 + (2 / 1) * (1 - Real.exp (-1 * t))) ∧
      ¬ (∀ t ∈ Icc (0 : ℝ) 1, r t < 1) := by
  refine ⟨fun t ↦ 2 * (1 - Real.exp (-t)), (by fun_prop : Continuous _).continuousOn,
    by norm_num, fun _ _ _ t _ ↦ ?_, ?_⟩
  · simp only [neg_zero, Real.exp_zero, sub_self, mul_zero, neg_one_mul, div_one, zero_add]
    exact le_rfl
  · intro hall
    have hlt := hall 1 ⟨zero_le_one, le_rfl⟩
    have hexp : Real.exp (-1 : ℝ) < 1 / 2 := by
      have hexp1 : (2 : ℝ) < Real.exp 1 := by
        have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
        linarith
      rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)]
      linarith
    linarith

/-- **Nontrivial boundary witness on `EuclideanSpace ℝ (Fin 2)`**: at the boundary point
`q = (0, 1) ∈ PaperLib.Optimization.euclidNonnegOrthant 2` with outward velocity `v = (-1, 0)` and
interior point `qHat = (1, 1) ∈ PaperLib.Optimization.euclidNonnegOrthant 2`, the constant
trajectory `t ↦ q` solves the projected orthant flow on `[0, 1]`, remains in
`PaperLib.Optimization.euclidNonnegOrthant 2`, and exhibits strict inner-product dissipation
`⟪q 0 - qHat, PaperLib.Optimization.posOrthantProj (q 0) (v 0)⟫_ℝ < ⟪q 0 - qHat, v 0⟫_ℝ`. -/
theorem posOrthantProj_invariance_boundary_witness :
    ∃ q v : ℝ → EuclideanSpace ℝ (Fin 2), ∃ qHat ∈ PaperLib.Optimization.euclidNonnegOrthant 2,
      IsAbsolutelyContinuousOn q 0 1 ∧
      q 0 ∈ PaperLib.Optimization.euclidNonnegOrthant 2 ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        deriv q t = PaperLib.Optimization.posOrthantProj (q t) (v t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, q t ∈ PaperLib.Optimization.euclidNonnegOrthant 2) ∧
      ⟪q 0 - qHat, PaperLib.Optimization.posOrthantProj (q 0) (v 0)⟫_ℝ <
        ⟪q 0 - qHat, v 0⟫_ℝ := by
  let q0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![(0 : ℝ), 1])
  let v0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![(-1 : ℝ), 0])
  let qHat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![(1 : ℝ), 1])
  have hq0 : q0 ∈ PaperLib.Optimization.euclidNonnegOrthant 2 :=
    fun i ↦ by fin_cases i <;> norm_num [q0]
  have hqHat : qHat ∈ PaperLib.Optimization.euclidNonnegOrthant 2 :=
    fun i ↦ by fin_cases i <;> norm_num [qHat]
  have hproj0 : PaperLib.Optimization.posOrthantProj q0 v0 = 0 := by
    ext i
    fin_cases i
    · change PaperLib.Optimization.scalarPosProj 0 (-1) = 0
      exact PaperLib.Optimization.scalarPosProj_of_nonpos_of_neg le_rfl (by norm_num)
    · change PaperLib.Optimization.scalarPosProj 1 0 = 0
      exact PaperLib.Optimization.scalarPosProj_of_pos zero_lt_one 0
  have hq_ac : IsAbsolutelyContinuousOn (fun _ : ℝ ↦ q0) 0 1 :=
    ⟨fun _ ↦ 0, intervalIntegrable_const, fun _ _ ↦ by simp⟩
  have hderiv : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      deriv (fun _ : ℝ ↦ q0) t = PaperLib.Optimization.posOrthantProj q0 v0 :=
    Eventually.of_forall fun _ ↦ by rw [deriv_const, hproj0]
  refine ⟨fun _ ↦ q0, fun _ ↦ v0, qHat, hqHat, hq_ac, hq0, hderiv,
    mem_euclidNonnegOrthant_of_ac_deriv_eq_posOrthantProj zero_le_one hq_ac hq0 hderiv, ?_⟩
  rw [hproj0, inner_zero_right, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]
  simp only [PiLp.sub_apply, star_trivial, q0, v0, qHat]
  norm_num

end Witnesses

end ODE
