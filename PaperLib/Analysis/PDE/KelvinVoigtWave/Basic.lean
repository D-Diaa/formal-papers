/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Function.TimeReverse
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.InnerProductSpace.GelfandTriple
import TauCeti.Analysis.ODE.Inhomogeneous
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Kelvin–Voigt Weak Solutions, Uniqueness, and Galerkin Existence

Weak-solution theory, unconditional uniqueness, a priori acceleration bounds, and Galerkin ODE
existence for strongly damped (Kelvin–Voigt) linear wave evolutions
$M(t) \, u''(t) + C \, u'(t) + K \, u(t) = f(t)$ on a real Hilbert Gelfand pair
$\iota : V \to H$, formalized under standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.PDE.KelvinVoigtWave.IsKelvinVoigtWeakSol`: forward variable-mass
  Kelvin–Voigt weak solution predicate with general initial data `(u₀, v₀)`.
* `PaperLib.Analysis.PDE.KelvinVoigtWave.IsBackwardKelvinVoigtWeakSol`: backward-in-time adjoint
  variable-mass Kelvin–Voigt weak solution predicate with general terminal data `(uT, vT)`.

## Main results

* `PaperLib.Analysis.PDE.KelvinVoigtWave.isKelvinVoigtWeakSol_iff`,
  `PaperLib.Analysis.PDE.KelvinVoigtWave.isKelvinVoigtWeakSol_zero`,
  `PaperLib.Analysis.PDE.KelvinVoigtWave.IsKelvinVoigtWeakSol.add`,
  `PaperLib.Analysis.PDE.KelvinVoigtWave.IsKelvinVoigtWeakSol.neg`,
  `PaperLib.Analysis.PDE.KelvinVoigtWave.IsKelvinVoigtWeakSol.sub`,
  `PaperLib.Analysis.PDE.KelvinVoigtWave.IsKelvinVoigtWeakSol.smul`: unfolding, zero solution,
  and linearity of forward weak solutions.
* `PaperLib.Analysis.PDE.KelvinVoigtWave.isBackwardKelvinVoigtWeakSol_iff`,
  `PaperLib.Analysis.PDE.KelvinVoigtWave.isBackwardKelvinVoigtWeakSol_zero`,
  `PaperLib.Analysis.PDE.KelvinVoigtWave.IsBackwardKelvinVoigtWeakSol.add`,
  `PaperLib.Analysis.PDE.KelvinVoigtWave.IsBackwardKelvinVoigtWeakSol.neg`,
  `PaperLib.Analysis.PDE.KelvinVoigtWave.IsBackwardKelvinVoigtWeakSol.sub`,
  `PaperLib.Analysis.PDE.KelvinVoigtWave.IsBackwardKelvinVoigtWeakSol.smul`: unfolding, zero
  solution, and linearity of backward weak solutions.
* `PaperLib.Analysis.PDE.KelvinVoigtWave.isBackwardKelvinVoigtWeakSol_iff_timeReverse`:
  time-reversal equivalence between backward adjoint and forward weak solutions.
* `PaperLib.Analysis.PDE.KelvinVoigtWave.eq_zero_of_isKelvinVoigtWeakSol_zero`,
  `PaperLib.Analysis.PDE.KelvinVoigtWave.unique_isKelvinVoigtWeakSol_constMass`: unconditional
  uniqueness of constant-mass forward weak solutions for all $T > 0$.
* `PaperLib.Analysis.PDE.KelvinVoigtWave.kv_apriori_acceleration_estimate`: sharp a priori
  acceleration and damping energy estimate under $4 \Lambda T < 1$.
* `PaperLib.Analysis.PDE.KelvinVoigtWave.exists_galerkin_constMass`: global finite-dimensional
  Galerkin ODE existence for constant-mass Kelvin–Voigt evolutions.

## References

* G. Chen and R. Triggiani, *Proof of extensions of two conjectures on structural damping for
  elastic systems*, Pacific J. Math. 136 (1989), 15–55, DOI `10.2140/pjm.1989.136.15`.
* J.-L. Lions and E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*,
  Vol. I, Springer, 1973, DOI `10.1007/978-3-642-65393-3`.
* V. Pata and S. Zelik, *Smooth attractors for strongly damped wave equations*, Nonlinearity 19
  (2006), 1495–1526, DOI `10.1088/0951-7715/19/7/001`.
* T. Roubíček, *Nonlinear Partial Differential Equations with Applications*, Birkhäuser, 2012,
  DOI `10.1007/978-3-0348-0513-1`.
* R. Temam, *Infinite-Dimensional Dynamical Systems in Mechanics and Physics*, Springer, 1997,
  DOI `10.1007/978-1-4612-0645-3`.
* G. F. Webb, *Existence and asymptotic behavior for a strongly damped nonlinear wave equation*,
  Canad. J. Math. 32 (1980), 631–643, DOI `10.4153/cjm-1980-049-5`.
-/

public section
noncomputable section
open MeasureTheory Set Filter Topology PaperLib.MeasureTheory
open scoped ENNReal NNReal InnerProductSpace
namespace PaperLib.Analysis.PDE.KelvinVoigtWave

section Helpers

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma abs_bilin_le_sqrt_mul_sqrt {B : V →L[ℝ] V →L[ℝ] ℝ}
    (hB_symm : ∀ x y, B x y = B y x) (hB_nn : ∀ x, 0 ≤ B x x) (x y : V) :
    |B x y| ≤ Real.sqrt (B x x) * Real.sqrt (B y y) := by
  have hcs : (B x y) ^ 2 ≤ B x x * B y y := by
    have hexp (t : ℝ) :
        B (x + t • y) (x + t • y) = B x x + 2 * t * B x y + t ^ 2 * B y y := by
      simp only [map_add, map_smul, add_apply,
        smul_apply, smul_eq_mul, hB_symm y x]
      ring
    by_cases hy : B y y = 0
    · rw [hy, mul_zero]; suffices h0 : B x y = 0 by rw [h0, sq, mul_zero]
      by_contra hne; let t : ℝ := -B x x / (2 * B x y) - 1 / B x y
      have hq := hB_nn (x + t • y); rw [hexp t, hy, mul_zero, add_zero] at hq
      have : B x x + 2 * t * B x y = -2 := by dsimp [t]; field_simp [hne]; ring
      linarith
    · have hy_pos := lt_of_le_of_ne (hB_nn y) (Ne.symm hy); let t : ℝ := -(B x y) / B y y
      have hq := mul_nonneg (hexp t ▸ hB_nn (x + t • y)) hy_pos.le
      have : (B x x + 2 * t * B x y + t ^ 2 * B y y) * B y y =
          B x x * B y y - (B x y) ^ 2 := by dsimp [t]; field_simp [hy]; ring
      linarith
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (hB_nn x)]; exact Real.sqrt_le_sqrt hcs

private lemma bilin_integral_le_mul_integral [CompleteSpace V] {B : V →L[ℝ] V →L[ℝ] ℝ}
    (hB_symm : ∀ x y, B x y = B y x) (hB_nn : ∀ x, 0 ≤ B x x) {v : ℝ → V} {s : ℝ}
    (hs : 0 ≤ s) (hv : ContinuousOn v (Icc 0 s)) :
    B (∫ r in (0 : ℝ)..s, v r) (∫ r in (0 : ℝ)..s, v r) ≤
      s * ∫ r in (0 : ℝ)..s, B (v r) (v r) := by
  set u := ∫ r in (0 : ℝ)..s, v r
  have hBv_cont : ContinuousOn (fun r ↦ B (v r) (v r)) (Icc 0 s) :=
    B.continuous₂.comp_continuousOn (hv.prodMk hv)
  have h1 : B u u ≤ Real.sqrt (B u u) * ∫ r in (0 : ℝ)..s, Real.sqrt (B (v r) (v r)) := by
    calc B u u = ∫ r in (0 : ℝ)..s, B u (v r) :=
          ((B u).intervalIntegral_comp_comm (hv.intervalIntegrable_of_Icc hs)).symm
      _ ≤ ∫ r in (0 : ℝ)..s, Real.sqrt (B u u) * Real.sqrt (B (v r) (v r)) :=
          intervalIntegral.integral_mono_on hs
            (((B u).continuous.comp_continuousOn hv).intervalIntegrable_of_Icc hs)
            (((Real.continuous_sqrt.comp_continuousOn hBv_cont).intervalIntegrable_of_Icc
              hs).const_mul _)
            fun r _ ↦ (le_abs_self _).trans (abs_bilin_le_sqrt_mul_sqrt hB_symm hB_nn u (v r))
      _ = Real.sqrt (B u u) * ∫ r in (0 : ℝ)..s, Real.sqrt (B (v r) (v r)) :=
          intervalIntegral.integral_const_mul _ _
  have hcs : ∫ r in (0 : ℝ)..s, Real.sqrt (B (v r) (v r)) ≤
      Real.sqrt s * Real.sqrt (∫ r in (0 : ℝ)..s, B (v r) (v r)) := by
    have h := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq hs
      ((hBv_cont.intervalIntegrable_of_Icc hs).congr fun r _ ↦ (Real.sq_sqrt (hB_nn (v r))).symm)
    rw [sub_zero] at h
    exact h.trans_eq (congrArg _ (congrArg _ (intervalIntegral.integral_congr
      fun r _ ↦ Real.sq_sqrt (hB_nn (v r)))))
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _))
  by_cases h0 : B u u = 0
  · rw [h0]; exact mul_nonneg hs (intervalIntegral.integral_nonneg hs fun r _ ↦ hB_nn (v r))
  · have hsqrt_le : Real.sqrt (B u u) ≤
        Real.sqrt s * Real.sqrt (∫ r in (0 : ℝ)..s, B (v r) (v r)) :=
      le_of_mul_le_mul_left (by rw [Real.mul_self_sqrt (hB_nn u)]; exact h2)
        (Real.sqrt_pos.mpr (lt_of_le_of_ne (hB_nn u) (Ne.symm h0)))
    have hI_nn : 0 ≤ ∫ r in (0 : ℝ)..s, B (v r) (v r) :=
      intervalIntegral.integral_nonneg hs fun r _ ↦ hB_nn (v r)
    rw [← Real.sq_sqrt (hB_nn u)]
    exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt hs, Real.sq_sqrt hI_nn])

private lemma intervalIntegral_congr_ae_Ioc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {f g : ℝ → E}
    (hae : f =ᵐ[volume.restrict (Ioc 0 T)] g) :
    ∫ s in (0 : ℝ)..t, f s = ∫ s in (0 : ℝ)..t, g s := by
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
  exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hae)

private lemma intervalIntegrable_of_memLp_Ioc {E : Type*} [NormedAddCommGroup E]
    {T t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {w : ℝ → E}
    (hw : MemLp w 2 (volume.restrict (Ioc 0 T))) : IntervalIntegrable w volume 0 t := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    (hw.integrable one_le_two)).mono_set
    (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)

private lemma intervalIntegrable_of_memLp_Ioc_right {E : Type*} [NormedAddCommGroup E]
    {T t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {w : ℝ → E}
    (hw : MemLp w 2 (volume.restrict (Ioc 0 T))) : IntervalIntegrable w volume t T := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    (hw.integrable one_le_two)).mono_set
    (by rw [uIcc_of_le ht.2, uIcc_of_le hT]; exact Icc_subset_Icc_left ht.1)

private lemma continuousOn_primitive_of_memLp_Ioc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} (hT : 0 ≤ T) {w : ℝ → E}
    (hw : MemLp w 2 (volume.restrict (Ioc 0 T))) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, w s) (Icc 0 T) := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hint : IntegrableOn w (Ioo 0 T) := by
    change Integrable w (volume.restrict (Ioo 0 T))
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact hw.integrable one_le_two
  exact TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
    hint (left_mem_Icc.mpr hT)

end Helpers

section WeakSolutions

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Forward weak solution of the abstract variable-mass Kelvin–Voigt wave equation** on `(0, T]`
with time-dependent mass operator `M : ℝ → H →L[ℝ] H` and initial data `(u₀, v₀)`. -/
def IsKelvinVoigtWeakSol (ι : V →L[ℝ] H) (cForm kForm : V →L[ℝ] V →L[ℝ] ℝ)
    (T : ℝ) (M : ℝ → H →L[ℝ] H) (f : ℝ → H) (u₀ v₀ : V)
    (u v : ℝ → V) (a : ℝ → H) : Prop :=
  MemLp v 2 (volume.restrict (Ioc 0 T)) ∧ MemLp a 2 (volume.restrict (Ioc 0 T)) ∧
  (∀ t ∈ Icc (0 : ℝ) T, u t = u₀ + ∫ s in (0 : ℝ)..t, v s) ∧
  (∀ t ∈ Icc (0 : ℝ) T, ι (v t) = ι v₀ + ∫ s in (0 : ℝ)..t, a s) ∧
  (∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ φ : V,
    ⟪M t (a t), ι φ⟫_ℝ + cForm (v t) φ + kForm (u t) φ = ⟪f t, ι φ⟫_ℝ)

/-- Unfolding equivalence for `IsKelvinVoigtWeakSol`. -/
theorem isKelvinVoigtWeakSol_iff (ι : V →L[ℝ] H) (cForm kForm : V →L[ℝ] V →L[ℝ] ℝ)
    (T : ℝ) (M : ℝ → H →L[ℝ] H) (f : ℝ → H) (u₀ v₀ : V)
    (u v : ℝ → V) (a : ℝ → H) :
    IsKelvinVoigtWeakSol ι cForm kForm T M f u₀ v₀ u v a ↔
      MemLp v 2 (volume.restrict (Ioc 0 T)) ∧ MemLp a 2 (volume.restrict (Ioc 0 T)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, u t = u₀ + ∫ s in (0 : ℝ)..t, v s) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ι (v t) = ι v₀ + ∫ s in (0 : ℝ)..t, a s) ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ φ : V,
        ⟪M t (a t), ι φ⟫_ℝ + cForm (v t) φ + kForm (u t) φ = ⟪f t, ι φ⟫_ℝ) := Iff.rfl

/-- The zero trajectory `(0, 0, 0)` is a forward Kelvin–Voigt weak solution for zero forcing and
zero initial data. -/
theorem isKelvinVoigtWeakSol_zero (ι : V →L[ℝ] H) (cForm kForm : V →L[ℝ] V →L[ℝ] ℝ)
    (T : ℝ) (M : ℝ → H →L[ℝ] H) :
    IsKelvinVoigtWeakSol ι cForm kForm T M 0 0 0 0 0 0 :=
  ⟨MemLp.zero, MemLp.zero, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
    Eventually.of_forall fun _ _ ↦ by simp⟩

/-- Superposition (additivity) of forward Kelvin–Voigt weak solutions. -/
theorem IsKelvinVoigtWeakSol.add {ι : V →L[ℝ] H} {cForm kForm : V →L[ℝ] V →L[ℝ] ℝ}
    {T : ℝ} {M : ℝ → H →L[ℝ] H} {f₁ f₂ : ℝ → H} {u₀₁ v₀₁ u₀₂ v₀₂ : V}
    {u₁ v₁ u₂ v₂ : ℝ → V} {a₁ a₂ : ℝ → H}
    (h₁ : IsKelvinVoigtWeakSol ι cForm kForm T M f₁ u₀₁ v₀₁ u₁ v₁ a₁)
    (h₂ : IsKelvinVoigtWeakSol ι cForm kForm T M f₂ u₀₂ v₀₂ u₂ v₂ a₂) :
    IsKelvinVoigtWeakSol ι cForm kForm T M (f₁ + f₂) (u₀₁ + u₀₂) (v₀₁ + v₀₂)
      (u₁ + u₂) (v₁ + v₂) (a₁ + a₂) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, h₁.2.2.1 t ht, h₂.2.2.1 t ht,
      intervalIntegral.integral_add (intervalIntegrable_of_memLp_Ioc ht h₁.1)
        (intervalIntegrable_of_memLp_Ioc ht h₂.1)]
    abel
  · simp only [Pi.add_apply, map_add, h₁.2.2.2.1 t ht, h₂.2.2.2.1 t ht,
      intervalIntegral.integral_add (intervalIntegrable_of_memLp_Ioc ht h₁.2.1)
        (intervalIntegrable_of_memLp_Ioc ht h₂.2.1)]
    abel
  · filter_upwards [h₁.2.2.2.2, h₂.2.2.2.2] with t ht₁ ht₂ φ
    have e₁ := ht₁ φ
    have e₂ := ht₂ φ
    simp only [Pi.add_apply, map_add, add_apply, inner_add_left]
    linarith

/-- Negation of a forward Kelvin–Voigt weak solution. -/
theorem IsKelvinVoigtWeakSol.neg {ι : V →L[ℝ] H} {cForm kForm : V →L[ℝ] V →L[ℝ] ℝ}
    {T : ℝ} {M : ℝ → H →L[ℝ] H} {f : ℝ → H} {u₀ v₀ : V}
    {u v : ℝ → V} {a : ℝ → H}
    (h : IsKelvinVoigtWeakSol ι cForm kForm T M f u₀ v₀ u v a) :
    IsKelvinVoigtWeakSol ι cForm kForm T M (-f) (-u₀) (-v₀) (-u) (-v) (-a) := by
  refine ⟨h.1.neg, h.2.1.neg, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · simp only [Pi.neg_apply, h.2.2.1 t ht, intervalIntegral.integral_neg]; abel
  · simp only [Pi.neg_apply, map_neg, h.2.2.2.1 t ht, intervalIntegral.integral_neg]; abel
  · filter_upwards [h.2.2.2.2] with t ht φ
    have e := ht φ
    simp only [Pi.neg_apply, map_neg, neg_apply, inner_neg_left]
    linarith

/-- Difference of two forward Kelvin–Voigt weak solutions. -/
theorem IsKelvinVoigtWeakSol.sub {ι : V →L[ℝ] H} {cForm kForm : V →L[ℝ] V →L[ℝ] ℝ}
    {T : ℝ} {M : ℝ → H →L[ℝ] H} {f₁ f₂ : ℝ → H} {u₀₁ v₀₁ u₀₂ v₀₂ : V}
    {u₁ v₁ u₂ v₂ : ℝ → V} {a₁ a₂ : ℝ → H}
    (h₁ : IsKelvinVoigtWeakSol ι cForm kForm T M f₁ u₀₁ v₀₁ u₁ v₁ a₁)
    (h₂ : IsKelvinVoigtWeakSol ι cForm kForm T M f₂ u₀₂ v₀₂ u₂ v₂ a₂) :
    IsKelvinVoigtWeakSol ι cForm kForm T M (f₁ - f₂) (u₀₁ - u₀₂) (v₀₁ - v₀₂)
      (u₁ - u₂) (v₁ - v₂) (a₁ - a₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Real scalar multiple of a forward Kelvin–Voigt weak solution. -/
theorem IsKelvinVoigtWeakSol.smul {ι : V →L[ℝ] H} {cForm kForm : V →L[ℝ] V →L[ℝ] ℝ}
    {T : ℝ} {M : ℝ → H →L[ℝ] H} {f : ℝ → H} {u₀ v₀ : V}
    {u v : ℝ → V} {a : ℝ → H} (r : ℝ)
    (h : IsKelvinVoigtWeakSol ι cForm kForm T M f u₀ v₀ u v a) :
    IsKelvinVoigtWeakSol ι cForm kForm T M (r • f) (r • u₀) (r • v₀)
      (r • u) (r • v) (r • a) := by
  refine ⟨h.1.const_smul r, h.2.1.const_smul r, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · simp only [Pi.smul_apply, h.2.2.1 t ht, intervalIntegral.integral_smul, smul_add]
  · simp only [Pi.smul_apply, map_smul, h.2.2.2.1 t ht, intervalIntegral.integral_smul, smul_add]
  · filter_upwards [h.2.2.2.2] with t ht φ
    have e := congrArg (r * ·) (ht φ)
    simp only [Pi.smul_apply, map_smul, smul_apply, smul_eq_mul,
      inner_smul_left, RCLike.conj_to_real]
    linarith

/-- **Backward-in-time adjoint weak solution of the abstract variable-mass Kelvin–Voigt equation**
on `(0, T]` with time-dependent mass operator `M : ℝ → H →L[ℝ] H` and terminal data `(uT, vT)`. -/
def IsBackwardKelvinVoigtWeakSol (ι : V →L[ℝ] H) (cForm kForm : V →L[ℝ] V →L[ℝ] ℝ)
    (T : ℝ) (M : ℝ → H →L[ℝ] H) (f : ℝ → H) (uT vT : V)
    (u v : ℝ → V) (a : ℝ → H) : Prop :=
  MemLp v 2 (volume.restrict (Ioc 0 T)) ∧ MemLp a 2 (volume.restrict (Ioc 0 T)) ∧
  (∀ t ∈ Icc (0 : ℝ) T, u t = uT - ∫ s in t..T, v s) ∧
  (∀ t ∈ Icc (0 : ℝ) T, ι (v t) = ι vT - ∫ s in t..T, a s) ∧
  (∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ φ : V,
    ⟪M t (a t), ι φ⟫_ℝ - cForm (v t) φ + kForm (u t) φ = ⟪f t, ι φ⟫_ℝ)

/-- Unfolding equivalence for `IsBackwardKelvinVoigtWeakSol`. -/
theorem isBackwardKelvinVoigtWeakSol_iff (ι : V →L[ℝ] H) (cForm kForm : V →L[ℝ] V →L[ℝ] ℝ)
    (T : ℝ) (M : ℝ → H →L[ℝ] H) (f : ℝ → H) (uT vT : V)
    (u v : ℝ → V) (a : ℝ → H) :
    IsBackwardKelvinVoigtWeakSol ι cForm kForm T M f uT vT u v a ↔
      MemLp v 2 (volume.restrict (Ioc 0 T)) ∧ MemLp a 2 (volume.restrict (Ioc 0 T)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, u t = uT - ∫ s in t..T, v s) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ι (v t) = ι vT - ∫ s in t..T, a s) ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ φ : V,
        ⟪M t (a t), ι φ⟫_ℝ - cForm (v t) φ + kForm (u t) φ = ⟪f t, ι φ⟫_ℝ) := Iff.rfl

/-- The zero trajectory `(0, 0, 0)` is a backward adjoint Kelvin–Voigt weak solution for zero
forcing and zero terminal data. -/
theorem isBackwardKelvinVoigtWeakSol_zero (ι : V →L[ℝ] H) (cForm kForm : V →L[ℝ] V →L[ℝ] ℝ)
    (T : ℝ) (M : ℝ → H →L[ℝ] H) :
    IsBackwardKelvinVoigtWeakSol ι cForm kForm T M 0 0 0 0 0 0 :=
  ⟨MemLp.zero, MemLp.zero, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
    Eventually.of_forall fun _ _ ↦ by simp⟩

/-- Superposition (additivity) of backward Kelvin–Voigt weak solutions. -/
theorem IsBackwardKelvinVoigtWeakSol.add {ι : V →L[ℝ] H} {cForm kForm : V →L[ℝ] V →L[ℝ] ℝ}
    {T : ℝ} {M : ℝ → H →L[ℝ] H} {f₁ f₂ : ℝ → H} {uT₁ vT₁ uT₂ vT₂ : V}
    {u₁ v₁ u₂ v₂ : ℝ → V} {a₁ a₂ : ℝ → H}
    (h₁ : IsBackwardKelvinVoigtWeakSol ι cForm kForm T M f₁ uT₁ vT₁ u₁ v₁ a₁)
    (h₂ : IsBackwardKelvinVoigtWeakSol ι cForm kForm T M f₂ uT₂ vT₂ u₂ v₂ a₂) :
    IsBackwardKelvinVoigtWeakSol ι cForm kForm T M (f₁ + f₂) (uT₁ + uT₂) (vT₁ + vT₂)
      (u₁ + u₂) (v₁ + v₂) (a₁ + a₂) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, h₁.2.2.1 t ht, h₂.2.2.1 t ht,
      intervalIntegral.integral_add (intervalIntegrable_of_memLp_Ioc_right ht h₁.1)
        (intervalIntegrable_of_memLp_Ioc_right ht h₂.1)]
    abel
  · simp only [Pi.add_apply, map_add, h₁.2.2.2.1 t ht, h₂.2.2.2.1 t ht,
      intervalIntegral.integral_add (intervalIntegrable_of_memLp_Ioc_right ht h₁.2.1)
        (intervalIntegrable_of_memLp_Ioc_right ht h₂.2.1)]
    abel
  · filter_upwards [h₁.2.2.2.2, h₂.2.2.2.2] with t ht₁ ht₂ φ
    have e₁ := ht₁ φ
    have e₂ := ht₂ φ
    simp only [Pi.add_apply, map_add, add_apply, inner_add_left]
    linarith

/-- Negation of a backward Kelvin–Voigt weak solution. -/
theorem IsBackwardKelvinVoigtWeakSol.neg {ι : V →L[ℝ] H} {cForm kForm : V →L[ℝ] V →L[ℝ] ℝ}
    {T : ℝ} {M : ℝ → H →L[ℝ] H} {f : ℝ → H} {uT vT : V}
    {u v : ℝ → V} {a : ℝ → H}
    (h : IsBackwardKelvinVoigtWeakSol ι cForm kForm T M f uT vT u v a) :
    IsBackwardKelvinVoigtWeakSol ι cForm kForm T M (-f) (-uT) (-vT) (-u) (-v) (-a) := by
  refine ⟨h.1.neg, h.2.1.neg, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · simp only [Pi.neg_apply, h.2.2.1 t ht, intervalIntegral.integral_neg]; abel
  · simp only [Pi.neg_apply, map_neg, h.2.2.2.1 t ht, intervalIntegral.integral_neg]; abel
  · filter_upwards [h.2.2.2.2] with t ht φ
    have e := ht φ
    simp only [Pi.neg_apply, map_neg, neg_apply, inner_neg_left]
    linarith

/-- Difference of two backward Kelvin–Voigt weak solutions. -/
theorem IsBackwardKelvinVoigtWeakSol.sub {ι : V →L[ℝ] H} {cForm kForm : V →L[ℝ] V →L[ℝ] ℝ}
    {T : ℝ} {M : ℝ → H →L[ℝ] H} {f₁ f₂ : ℝ → H} {uT₁ vT₁ uT₂ vT₂ : V}
    {u₁ v₁ u₂ v₂ : ℝ → V} {a₁ a₂ : ℝ → H}
    (h₁ : IsBackwardKelvinVoigtWeakSol ι cForm kForm T M f₁ uT₁ vT₁ u₁ v₁ a₁)
    (h₂ : IsBackwardKelvinVoigtWeakSol ι cForm kForm T M f₂ uT₂ vT₂ u₂ v₂ a₂) :
    IsBackwardKelvinVoigtWeakSol ι cForm kForm T M (f₁ - f₂) (uT₁ - uT₂) (vT₁ - vT₂)
      (u₁ - u₂) (v₁ - v₂) (a₁ - a₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Real scalar multiple of a backward Kelvin–Voigt weak solution. -/
theorem IsBackwardKelvinVoigtWeakSol.smul {ι : V →L[ℝ] H} {cForm kForm : V →L[ℝ] V →L[ℝ] ℝ}
    {T : ℝ} {M : ℝ → H →L[ℝ] H} {f : ℝ → H} {uT vT : V}
    {u v : ℝ → V} {a : ℝ → H} (r : ℝ)
    (h : IsBackwardKelvinVoigtWeakSol ι cForm kForm T M f uT vT u v a) :
    IsBackwardKelvinVoigtWeakSol ι cForm kForm T M (r • f) (r • uT) (r • vT)
      (r • u) (r • v) (r • a) := by
  refine ⟨h.1.const_smul r, h.2.1.const_smul r, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · simp only [Pi.smul_apply, h.2.2.1 t ht, intervalIntegral.integral_smul, smul_sub]
  · simp only [Pi.smul_apply, map_smul, h.2.2.2.1 t ht, intervalIntegral.integral_smul, smul_sub]
  · filter_upwards [h.2.2.2.2] with t ht φ
    have e := congrArg (r * ·) (ht φ)
    simp only [Pi.smul_apply, map_smul, smul_apply, smul_eq_mul,
      inner_smul_left, RCLike.conj_to_real]
    linarith

/-- Time-reversal equivalence between backward adjoint and forward Kelvin–Voigt weak solutions. -/
theorem isBackwardKelvinVoigtWeakSol_iff_timeReverse
    {ι : V →L[ℝ] H} {cForm kForm : V →L[ℝ] V →L[ℝ] ℝ}
    {T : ℝ} {M : ℝ → H →L[ℝ] H} {f : ℝ → H} {uT vT : V}
    {u v : ℝ → V} {a : ℝ → H} :
    IsBackwardKelvinVoigtWeakSol ι cForm kForm T M f uT vT u v a ↔
      IsKelvinVoigtWeakSol ι cForm kForm T (timeReverse T M) (timeReverse T f) uT (-vT)
        (timeReverse T u) (-timeReverse T v) (timeReverse T a) := by
  have hmp := measurePreserving_sub_left_Ioc T
  constructor
  · rintro ⟨hv, ha, hu_int, hv_int, hpde⟩
    refine ⟨(memLp_timeReverse_Ioc_iff.mpr hv).neg, memLp_timeReverse_Ioc_iff.mpr ha,
      fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
    · rw [timeReverse_apply, hu_int (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩]
      simp only [Pi.neg_apply, timeReverse_apply, intervalIntegral.integral_neg]
      rw [intervalIntegral.integral_comp_sub_left, sub_zero, sub_eq_add_neg]
    · rw [Pi.neg_apply, map_neg, timeReverse_apply,
        hv_int (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, map_neg]
      simp only [timeReverse_apply]
      rw [intervalIntegral.integral_comp_sub_left, sub_zero]
      abel
    · filter_upwards [hmp.quasiMeasurePreserving.ae hpde] with t ht φ
      have h := ht φ
      simp only [Pi.neg_apply, timeReverse_apply, map_neg, neg_apply]
      linarith
  · rintro ⟨hv, ha, hu_int, hv_int, hpde⟩
    refine ⟨memLp_timeReverse_Ioc_iff.mp (by simpa only [neg_neg] using hv.neg),
      memLp_timeReverse_Ioc_iff.mp ha, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
    · have h := hu_int (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      simp only [timeReverse_apply, sub_sub_cancel, Pi.neg_apply,
        intervalIntegral.integral_neg] at h
      rw [h, intervalIntegral.integral_comp_sub_left, sub_sub_cancel, sub_zero]
      abel
    · have h := hv_int (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      simp only [Pi.neg_apply, map_neg, timeReverse_apply, sub_sub_cancel] at h
      rw [intervalIntegral.integral_comp_sub_left, sub_sub_cancel, sub_zero] at h
      have h' := congrArg Neg.neg h
      simp only [neg_neg] at h'
      rw [h']
      abel
    · filter_upwards [hmp.quasiMeasurePreserving.ae hpde] with t ht φ
      have h := ht φ
      simp only [Pi.neg_apply, timeReverse_apply, sub_sub_cancel, map_neg,
        neg_apply] at h
      linarith

/-- **Unconditional uniqueness for constant-mass Kelvin–Voigt weak solutions** (for ALL `T > 0`). -/
theorem eq_zero_of_isKelvinVoigtWeakSol_zero [CompleteSpace V] [CompleteSpace H]
    {ι : V →L[ℝ] H} {cForm kForm : V →L[ℝ] V →L[ℝ] ℝ} {T α : ℝ} (hT : 0 < T) (hα : 0 < α)
    (hc_nn : ∀ x, 0 ≤ cForm x x) (hk_symm : ∀ x y, kForm x y = kForm y x)
    (hk_nn : ∀ x, 0 ≤ kForm x x) (hcoer : ∀ x, α * ‖x‖ ^ 2 ≤ ‖ι x‖ ^ 2 + cForm x x)
    {u v : ℝ → V} {a : ℝ → H}
    (hsol : IsKelvinVoigtWeakSol ι cForm kForm T (fun _ ↦ ContinuousLinearMap.id ℝ H) 0 0 0 u v a) :
    (∀ t ∈ Icc (0 : ℝ) T, u t = 0) ∧ (v =ᵐ[volume.restrict (Ioc 0 T)] 0) ∧
    (∀ t ∈ Icc (0 : ℝ) T, ι (v t) = 0) ∧
    (∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ φ : V, ⟪a t, ι φ⟫_ℝ = 0) := by
  obtain ⟨hv, ha, hu_int, hv_int, hpde⟩ := hsol
  have hv_Ioo : MemLp v 2 (volume.restrict (Ioo 0 T)) := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have ha_Ioo : MemLp a 2 (volume.restrict (Ioo 0 T)) := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hu_cont : ContinuousOn u (Icc 0 T) :=
    (continuousOn_primitive_of_memLp_Ioc hT.le hv).congr fun t ht ↦ by
      simpa only [zero_add] using hu_int t ht
  have hιv_cont : ContinuousOn (fun t ↦ ι (v t)) (Icc 0 T) :=
    (continuousOn_primitive_of_memLp_Ioc hT.le ha).congr fun t ht ↦ by
      simpa only [map_zero, zero_add] using hv_int t ht
  have hku_wd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ kForm (u t) (u t)) (fun t ↦ 2 * kForm (v t) (u t)) 1 :=
    (((TauCeti.hasWeakLineDerivOn_intervalIntegral_left (hv_Ioo.integrable one_le_two)).congr_ae
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht ↦ by
        simpa only [zero_add] using (hu_int t (Ioo_subset_Icc_self ht)).symm))).clm_comp
      kForm).bilin_self
      (by ext x y; exact hk_symm y x)
      ((hu_cont.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self).mono_exponent le_top) (kForm.comp_memLp' hv_Ioo)
  have hnorm_wd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ ‖ι (v t)‖ ^ 2) (fun t ↦ 2 * ⟪a t, ι (v t)⟫_ℝ) 1 := by
    simpa only [ContinuousLinearMap.gelfandDual_apply] using
      (((TauCeti.hasWeakLineDerivOn_intervalIntegral_left (ha_Ioo.integrable one_le_two)).congr_ae
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht ↦ by
          simpa only [map_zero, zero_add] using
            (hv_int t (Ioo_subset_Icc_self ht)).symm))).clm_comp
        ι.gelfandDual).norm_sq_of_gelfandDual
        hv_Ioo (ι.gelfandDual.comp_memLp' ha_Ioo)
  have hE_cont : ContinuousOn (fun t ↦ ‖ι (v t)‖ ^ 2 + kForm (u t) (u t)) (Icc 0 T) :=
    (hιv_cont.norm.pow 2).add (kForm.continuous₂.comp_continuousOn (hu_cont.prodMk hu_cont))
  have hE_wd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ ‖ι (v t)‖ ^ 2 + kForm (u t) (u t)) (fun t ↦ -(2 * cForm (v t) (v t))) 1 := by
    refine (hnorm_wd.add hku_wd).congr_ae_deriv ?_
    have hpde_Ioo : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ φ : V,
        ⟪a t, ι φ⟫_ℝ + cForm (v t) φ + kForm (u t) φ = 0 := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [hpde] with t ht φ
      simpa only [ContinuousLinearMap.id_apply, Pi.zero_apply, inner_zero_left] using ht φ
    filter_upwards [hpde_Ioo] with t ht
    have htv := ht (v t); have hsym := hk_symm (v t) (u t); dsimp only [Pi.add_apply]; linarith
  have hE_zero : ∀ s ∈ Icc (0 : ℝ) T,
      ‖ι (v s)‖ ^ 2 + kForm (u s) (u s) + 2 * ∫ t in (0 : ℝ)..s, cForm (v t) (v t) = 0 := by
    intro s hs
    have hftc := hE_wd.integral_eq_sub
      (((memLp_one_iff_integrable.mp (cForm.memLp_of_bilin 1 hv_Ioo hv_Ioo)).const_mul 2).neg)
      hE_cont EventuallyEq.rfl (left_mem_Icc.mpr hT.le) hs
    have hE0 : ‖ι (v 0)‖ ^ 2 + kForm (u 0) (u 0) = 0 := by
      rw [hv_int 0 (left_mem_Icc.mpr hT.le), hu_int 0 (left_mem_Icc.mpr hT.le)]; simp
    rw [hE0, sub_zero, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hftc
    linarith
  have hιv0 : ∀ s ∈ Icc (0 : ℝ) T, ι (v s) = 0 := fun s hs ↦ by
    have h1 := hE_zero s hs; have h2 := hk_nn (u s)
    have h3 : 0 ≤ ∫ t in (0 : ℝ)..s, cForm (v t) (v t) :=
      intervalIntegral.integral_nonneg hs.1 fun t _ ↦ hc_nn (v t)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖ι (v s)‖]))
  have hc_int_zero : ∫ t in Ioc (0 : ℝ) T, cForm (v t) (v t) = 0 := by
    have h1 := hE_zero T (right_mem_Icc.mpr hT.le)
    have h4 : 0 ≤ ∫ t in (0 : ℝ)..T, cForm (v t) (v t) :=
      intervalIntegral.integral_nonneg hT.le fun t _ ↦ hc_nn (v t)
    rw [intervalIntegral.integral_of_le hT.le] at h1 h4
    linarith [sq_nonneg ‖ι (v T)‖, hk_nn (u T)]
  have hv_ae0 : v =ᵐ[volume.restrict (Ioc 0 T)] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun t ↦ hc_nn (v t))
        (memLp_one_iff_integrable.mp (cForm.memLp_of_bilin 1 hv hv))).mp hc_int_zero]
      with t ht hct
    have hco := hcoer (v t)
    rw [hιv0 t (Ioc_subset_Icc_self ht), norm_zero, zero_pow two_ne_zero, zero_add] at hco
    have hct' : cForm (v t) (v t) = 0 := hct; rw [hct'] at hco
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖v t‖]))
  have hu0 : ∀ t ∈ Icc (0 : ℝ) T, u t = 0 := fun t ht ↦ by
    rw [hu_int t ht, intervalIntegral_congr_ae_Ioc ht hv_ae0]; simp
  refine ⟨hu0, hv_ae0, hιv0, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hv_ae0, hpde] with t ht hvt hpdet φ
  have hvt' : v t = 0 := hvt
  simpa [hu0 t (Ioc_subset_Icc_self ht), hvt'] using hpdet φ

/-- **Uniqueness of constant-mass Kelvin–Voigt weak solutions for all `T > 0`.** -/
theorem unique_isKelvinVoigtWeakSol_constMass [CompleteSpace V] [CompleteSpace H]
    {ι : V →L[ℝ] H} {cForm kForm : V →L[ℝ] V →L[ℝ] ℝ} {T α : ℝ} (hT : 0 < T) (hα : 0 < α)
    (hι_dense : DenseRange ι) (hc_nn : ∀ x, 0 ≤ cForm x x)
    (hk_symm : ∀ x y, kForm x y = kForm y x) (hk_nn : ∀ x, 0 ≤ kForm x x)
    (hcoer : ∀ x, α * ‖x‖ ^ 2 ≤ ‖ι x‖ ^ 2 + cForm x x)
    {f : ℝ → H} {u₀ v₀ : V} {u₁ v₁ u₂ v₂ : ℝ → V} {a₁ a₂ : ℝ → H}
    (h₁ : IsKelvinVoigtWeakSol ι cForm kForm T
      (fun _ ↦ ContinuousLinearMap.id ℝ H) f u₀ v₀ u₁ v₁ a₁)
    (h₂ : IsKelvinVoigtWeakSol ι cForm kForm T
      (fun _ ↦ ContinuousLinearMap.id ℝ H) f u₀ v₀ u₂ v₂ a₂) :
    (∀ t ∈ Icc (0 : ℝ) T, u₁ t = u₂ t) ∧
    (v₁ =ᵐ[volume.restrict (Ioc 0 T)] v₂) ∧ (a₁ =ᵐ[volume.restrict (Ioc 0 T)] a₂) := by
  have hdiff : IsKelvinVoigtWeakSol ι cForm kForm T
      (fun _ ↦ ContinuousLinearMap.id ℝ H) 0 0 0 (u₁ - u₂) (v₁ - v₂) (a₁ - a₂) := by
    simpa only [sub_self] using h₁.sub h₂
  obtain ⟨hu, hv, -, ha⟩ := eq_zero_of_isKelvinVoigtWeakSol_zero hT hα hc_nn hk_symm hk_nn
    hcoer hdiff
  exact ⟨fun t ht ↦ sub_eq_zero.mp (hu t ht), hv.mono fun _ ht ↦ sub_eq_zero.mp ht,
    ha.mono fun _ ht ↦ sub_eq_zero.mp (hι_dense.eq_zero_of_inner_left ℝ fun φ ↦ ht φ)⟩

/-- **Sharp a priori acceleration and damping energy estimate for strongly damped wave equations**
under `4 * Λ * T < 1`. -/
theorem kv_apriori_acceleration_estimate [CompleteSpace V]
    {ι : V →L[ℝ] H} {cForm kForm : V →L[ℝ] V →L[ℝ] ℝ} {T Λ : ℝ}
    (hT : 0 ≤ T) (hΛ : 0 ≤ Λ) (hsmall : 4 * Λ * T < 1)
    (hc_symm : ∀ x y, cForm x y = cForm y x) (hc_nn : ∀ x, 0 ≤ cForm x x)
    (hk_symm : ∀ x y, kForm x y = kForm y x) (hk_nn : ∀ x, 0 ≤ kForm x x)
    (hdom : ∀ x, kForm x x ≤ Λ * cForm x x)
    {w w' w'' : ℝ → V} {g : ℝ → H} (hw0 : w 0 = 0) (hw'0 : w' 0 = 0)
    (hw_deriv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt w (w' t) t)
    (hw'_deriv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt w' (w'' t) t)
    (hw''_cont : ContinuousOn w'' (Icc 0 T))
    (hg_int : IntervalIntegrable (fun t ↦ ‖g t‖ ^ 2) volume 0 T)
    (htest : ∀ t ∈ Icc (0 : ℝ) T,
      ⟪ι (w'' t), ι (w'' t)⟫_ℝ + cForm (w' t) (w'' t) + kForm (w t) (w'' t) =
        ⟪g t, ι (w'' t)⟫_ℝ) :
    (∀ s ∈ Icc (0 : ℝ) T,
      cForm (w' s) (w' s) ≤ (1 - 4 * Λ * T)⁻¹ * ∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2) ∧
    (∫ t in (0 : ℝ)..T, ‖ι (w'' t)‖ ^ 2 ≤
      (1 - 4 * Λ * T)⁻¹ * ∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2) := by
  have hw'_cont : ContinuousOn w' (Icc 0 T) :=
    fun t ht ↦ (hw'_deriv t ht).continuousAt.continuousWithinAt
  have hw_cont : ContinuousOn w (Icc 0 T) :=
    fun t ht ↦ (hw_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨s₀, hs₀_mem, hs₀_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT)
    (cForm.continuous₂.comp_continuousOn (hw'_cont.prodMk hw'_cont))
  set S : ℝ := cForm (w' s₀) (w' s₀)
  have hS_ge : ∀ t ∈ Icc (0 : ℝ) T, cForm (w' t) (w' t) ≤ S := fun t ht ↦ hs₀_max ht
  have hS_nn : 0 ≤ S := hc_nn (w' s₀)
  have hkey : ∀ s ∈ Icc (0 : ℝ) T,
      (∫ t in (0 : ℝ)..s, ‖ι (w'' t)‖ ^ 2) + cForm (w' s) (w' s) ≤
        (∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2) + 4 * Λ * T * S := by
    intro s hs; have hsub : Icc (0 : ℝ) s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
    have hint_c : IntervalIntegrable (fun t ↦ 2 * cForm (w' t) (w'' t)) volume 0 s :=
      (continuousOn_const.mul (cForm.continuous₂.comp_continuousOn
        ((hw'_cont.mono hsub).prodMk (hw''_cont.mono hsub)))).intervalIntegrable_of_Icc hs.1
    have hint_kw' : IntervalIntegrable (fun t ↦ kForm (w' t) (w' t)) volume 0 s :=
      (kForm.continuous₂.comp_continuousOn
        ((hw'_cont.mono hsub).prodMk (hw'_cont.mono hsub))).intervalIntegrable_of_Icc hs.1
    have hint_kww'' : IntervalIntegrable (fun t ↦ kForm (w t) (w'' t)) volume 0 s :=
      (kForm.continuous₂.comp_continuousOn
        ((hw_cont.mono hsub).prodMk (hw''_cont.mono hsub))).intervalIntegrable_of_Icc hs.1
    have hint_ιw'' : IntervalIntegrable (fun t ↦ ‖ι (w'' t)‖ ^ 2) volume 0 s :=
      ((ι.continuous.comp_continuousOn (hw''_cont.mono hsub)).norm.pow 2).intervalIntegrable_of_Icc
        hs.1
    have hftc_c : ∫ t in (0 : ℝ)..s, 2 * cForm (w' t) (w'' t) = cForm (w' s) (w' s) := by
      have hderiv_c : ∀ t ∈ uIcc (0 : ℝ) s,
          HasDerivAt (fun r ↦ cForm (w' r) (w' r)) (2 * cForm (w' t) (w'' t)) t := fun t ht ↦ by
        rw [uIcc_of_le hs.1] at ht
        exact (cForm.hasDerivAt_of_bilinear (fun _ ↦ hw'_deriv t (hsub ht))
          (fun _ ↦ hw'_deriv t (hsub ht))).congr_deriv (by rw [hc_symm (w'' t) (w' t)]; ring)
      simpa [hw'0] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_c hint_c
    have hftc_k : ∫ t in (0 : ℝ)..s, (kForm (w' t) (w' t) + kForm (w t) (w'' t)) =
        kForm (w s) (w' s) := by
      have hderiv_k : ∀ t ∈ uIcc (0 : ℝ) s,
          HasDerivAt (fun r ↦ kForm (w r) (w' r))
            (kForm (w' t) (w' t) + kForm (w t) (w'' t)) t := fun t ht ↦ by
        rw [uIcc_of_le hs.1] at ht
        exact (kForm.hasDerivAt_of_bilinear (fun _ ↦ hw_deriv t (hsub ht))
          (fun _ ↦ hw'_deriv t (hsub ht))).congr_deriv (by ring)
      simpa [hw0, hw'0] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_k (hint_kw'.add hint_kww'')
    have hint_le : (∫ t in (0 : ℝ)..s, ‖ι (w'' t)‖ ^ 2) + cForm (w' s) (w' s) +
        2 * ∫ t in (0 : ℝ)..s, kForm (w t) (w'' t) ≤ ∫ t in (0 : ℝ)..s, ‖g t‖ ^ 2 := by
      have h := intervalIntegral.integral_mono_on hs.1
        ((hint_ιw''.add hint_c).add (hint_kww''.const_mul 2))
        (hg_int.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le hT]; exact hsub)) fun t ht ↦ by
          have heq := htest t (hsub ht); rw [real_inner_self_eq_norm_sq] at heq
          have hcs := (le_abs_self _).trans (abs_real_inner_le_norm (g t) (ι (w'' t)))
          nlinarith [sq_nonneg (‖g t‖ - ‖ι (w'' t)‖)]
      rwa [intervalIntegral.integral_add (hint_ιw''.add hint_c) (hint_kww''.const_mul 2),
        intervalIntegral.integral_add hint_ιw'' hint_c, hftc_c,
        intervalIntegral.integral_const_mul] at h
    have hibp : ∫ t in (0 : ℝ)..s, kForm (w t) (w'' t) =
        kForm (w s) (w' s) - ∫ t in (0 : ℝ)..s, kForm (w' t) (w' t) := by
      rw [intervalIntegral.integral_add hint_kw' hint_kww''] at hftc_k; linarith
    have hkw'_le : ∫ t in (0 : ℝ)..s, kForm (w' t) (w' t) ≤ s * (Λ * S) := by
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using
        intervalIntegral.integral_mono_on hs.1 hint_kw' intervalIntegrable_const
          fun t ht ↦ (hdom (w' t)).trans (mul_le_mul_of_nonneg_left (hS_ge t (hsub ht)) hΛ)
    have hkws : kForm (w s) (w s) ≤ s ^ 2 * (Λ * S) := by
      rw [show w s = ∫ r in (0 : ℝ)..s, w' r by
        simpa [hw0] using (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun r hr ↦ hw_deriv r (hsub (uIcc_of_le hs.1 ▸ hr)))
          ((hw'_cont.mono hsub).intervalIntegrable_of_Icc hs.1)).symm]
      exact (bilin_integral_le_mul_integral hk_symm hk_nn hs.1 (hw'_cont.mono hsub)).trans
        ((mul_le_mul_of_nonneg_left hkw'_le hs.1).trans_eq (by ring))
    have hcross : |kForm (w s) (w' s)| ≤ s * (Λ * S) := by
      have h2 : Real.sqrt (kForm (w s) (w s)) ≤ s * Real.sqrt (Λ * S) :=
        (Real.sqrt_le_sqrt hkws).trans_eq
          (by rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.1])
      have h3 := Real.sqrt_le_sqrt
        ((hdom (w' s)).trans (mul_le_mul_of_nonneg_left (hS_ge s hs) hΛ))
      exact ((abs_bilin_le_sqrt_mul_sqrt hk_symm hk_nn (w s) (w' s)).trans
        (mul_le_mul h2 h3 (Real.sqrt_nonneg _)
          (mul_nonneg hs.1 (Real.sqrt_nonneg _)))).trans_eq
        (by rw [mul_assoc, Real.mul_self_sqrt (mul_nonneg hΛ hS_nn)])
    have hg_mono := intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hg_int
    have hsT := mul_le_mul_of_nonneg_right hs.2 (mul_nonneg hΛ hS_nn)
    have hneg_k : -kForm (w s) (w' s) ≤ s * (Λ * S) := (neg_le_abs _).trans hcross
    rw [hibp] at hint_le; linarith
  have hpos : 0 < 1 - 4 * Λ * T := sub_pos.mpr hsmall
  have hS_bound : S ≤ (1 - 4 * Λ * T)⁻¹ * ∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2 := by
    have h0 := hkey s₀ hs₀_mem
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..s₀, ‖ι (w'' t)‖ ^ 2 :=
      intervalIntegral.integral_nonneg hs₀_mem.1 fun _ _ ↦ sq_nonneg _
    rw [← div_eq_inv_mul, le_div_iff₀' hpos]; linarith
  refine ⟨fun s hs ↦ (hS_ge s hs).trans hS_bound, ?_⟩
  have hT_ineq := hkey T (right_mem_Icc.mpr hT)
  have hmul := mul_le_mul_of_nonneg_left hS_bound (by positivity : 0 ≤ 4 * Λ * T)
  have hcoeff : 1 + 4 * Λ * T * (1 - 4 * Λ * T)⁻¹ = (1 - 4 * Λ * T)⁻¹ := by
    field_simp [hpos.ne']; ring
  calc ∫ t in (0 : ℝ)..T, ‖ι (w'' t)‖ ^ 2
      ≤ (1 + 4 * Λ * T * (1 - 4 * Λ * T)⁻¹) * ∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2 := by
        linarith [hc_nn (w' T)]
    _ = (1 - 4 * Λ * T)⁻¹ * ∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2 := by rw [hcoeff]

/-- **Finite-dimensional Galerkin ODE existence for constant-mass Kelvin–Voigt evolutions** on any
finite-dimensional subspace `W ≤ V` with injective embedding `ι : V →L[ℝ] H` and continuous
forcing `g`. -/
theorem exists_galerkin_constMass
    (ι : V →L[ℝ] H) (hι_inj : Function.Injective ι) (cForm kForm : V →L[ℝ] V →L[ℝ] ℝ)
    (W : Submodule ℝ V) [FiniteDimensional ℝ W] {g : ℝ → H} (hg : Continuous g) :
    ∃ w w' w'' : ℝ → V,
      w 0 = 0 ∧ w' 0 = 0 ∧ (∀ t, w t ∈ W ∧ w' t ∈ W ∧ w'' t ∈ W) ∧
      (∀ t, HasDerivAt w (w' t) t) ∧ (∀ t, HasDerivAt w' (w'' t) t) ∧ Continuous w'' ∧
      (∀ t, ∀ φ ∈ W, ⟪ι (w'' t), ι φ⟫_ℝ + cForm (w' t) φ + kForm (w t) φ = ⟪g t, ι φ⟫_ℝ) := by
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  let e : W →L[ℝ] V := W.subtypeL; let j : W →L[ℝ] H := ι.comp e
  obtain ⟨Q, hQ⟩ := ContinuousLinearMap.isInvertible_of_injective
    (j.gelfandDual_comp_injective_iff.mpr (hι_inj.comp Subtype.val_injective))
  replace hQ : ∀ z φ : W, Q z φ = ⟪ι (z : V), ι (φ : V)⟫_ℝ := fun z φ ↦ by
    simpa [j, e] using congr($hQ z φ)
  let Qinv := Q.symm.toContinuousLinearMap
  let A_c : W →L[ℝ] W := -(Qinv.comp (cForm.bilinearComp e e))
  let A_k : W →L[ℝ] W := -(Qinv.comp (kForm.bilinearComp e e))
  let B : (W × W) →L[ℝ] (W × W) := (ContinuousLinearMap.snd ℝ W W).prod
    ((A_k.comp (ContinuousLinearMap.fst ℝ W W)) + (A_c.comp (ContinuousLinearMap.snd ℝ W W)))
  let rhs : ℝ → W × W := fun t ↦ (0, Qinv (j.gelfandDual (g t)))
  have hrhs : Continuous rhs :=
    continuous_const.prodMk (Qinv.continuous.comp (j.gelfandDual.continuous.comp hg))
  obtain ⟨Y, ⟨hY0, hYd⟩, -⟩ := B.existsUnique_hasDerivAt_add hrhs (0, 0) 0
  let w : ℝ → V := fun t ↦ (Y t).1; let w' : ℝ → V := fun t ↦ (Y t).2
  let w'' : ℝ → V := fun t ↦ (A_k (Y t).1 + A_c (Y t).2 + Qinv (j.gelfandDual (g t)) : W)
  have hY_cont : Continuous Y := continuous_iff_continuousAt.mpr fun t ↦ (hYd t).continuousAt
  refine ⟨w, w', w'', by simp [w, hY0], by simp [w', hY0], fun t ↦ ⟨(Y t).1.2, (Y t).2.2,
      (A_k (Y t).1 + A_c (Y t).2 + Qinv (j.gelfandDual (g t))).2⟩,
    fun t ↦ by
      simpa [w, w', e, B, rhs, Function.comp_def] using e.hasFDerivAt.comp_hasDerivAt t
        ((ContinuousLinearMap.fst ℝ W W).hasFDerivAt.comp_hasDerivAt t (hYd t)),
    fun t ↦ by
      simpa [w', w'', e, B, rhs, Function.comp_def] using e.hasFDerivAt.comp_hasDerivAt t
        ((ContinuousLinearMap.snd ℝ W W).hasFDerivAt.comp_hasDerivAt t (hYd t)),
    e.continuous.comp (((A_k.continuous.comp (continuous_fst.comp hY_cont)).add
      (A_c.continuous.comp (continuous_snd.comp hY_cont))).add
      (Qinv.continuous.comp (j.gelfandDual.continuous.comp hg))), ?_⟩
  intro t φ hφ; let φW : W := ⟨φ, hφ⟩
  let accW : W := A_k (Y t).1 + A_c (Y t).2 + Qinv (j.gelfandDual (g t))
  have hQacc : Q accW = j.gelfandDual (g t) - cForm.bilinearComp e e (Y t).2 -
      kForm.bilinearComp e e (Y t).1 := by
    simp only [accW, map_add, A_k, A_c, Qinv, neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, map_neg]; abel
  have hval := congr($hQacc φW)
  have hrhs_val : (j.gelfandDual (g t) - cForm.bilinearComp e e (Y t).2 -
      kForm.bilinearComp e e (Y t).1) φW = ⟪g t, ι φ⟫_ℝ - cForm (w' t) φ - kForm (w t) φ := by
    simp [j, e, w, w', φW]
  rw [hQ accW φW, hrhs_val] at hval; linarith

end WeakSolutions

end PaperLib.Analysis.PDE.KelvinVoigtWave
