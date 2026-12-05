module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Upper Half-Plane Hardy Space `H^p(ℂ_+)` (`1 ≤ p < ∞`)

This module defines the classical Hardy space `H^p(ℂ_+)` (`1 ≤ p < ∞`) on the open upper
half-plane `UpperHalfPlane.upperHalfPlaneSet = {z : ℂ | 0 < z.im}`, together with its norm,
normed vector space structure, interior pointwise evaluation and derivative bounds, rational pole
membership, and boundary `L^p(ℝ)` norm formulas:

1. **Upper half-plane Hardy predicate and norm (`Complex.InUpperHalfPlaneHardy`,
   `Complex.upperHalfPlaneHardyNormPow`, `Complex.upperHalfPlaneHardyNorm`)**:
   holomorphic functions on `ℂ_+` whose horizontal slices `x ↦ f (x + y * I)` (`y > 0`) are
   `L^p(ℝ)`-integrable with uniformly bounded `L^p` integrals.
2. **Normed complex vector space (`Complex.UpperHalfPlaneHardySpace`)**:
   functions supported on `ℂ_+` belonging to `H^p(ℂ_+)`, equipped with `NormedAddCommGroup` and
   `NormedSpace ℂ` instances (via Minkowski's `L^p` inequality) and the constructor `ofInHardy`.
3. **Interior Cauchy/subharmonic bounds**:
   area-averaging on disks inside `ℂ_+` together with Hölder's inequality on horizontal slices
   yields `‖f z‖ ≤ (4 / π) * z.im ^ (-1 / p) * upperHalfPlaneHardyNorm p f` and Cauchy's
   derivative estimate yields `‖deriv f z‖ ≤ (16 / π) * 2 ^ (1 / p) * z.im ^ (-1 - 1 / p) *
   upperHalfPlaneHardyNorm p f` on `ℂ_+`.
4. **Rational pole membership & boundary `L^p(ℝ)` norm**:
   membership of `(z - w)⁻¹`, `((z - w) ^ 2)⁻¹`, and `(a * z + b) / (z - w) ^ 2` for `w.im < 0`
   and `1 < p`, plus dominated-convergence boundary lower bounds and exact boundary norm equality.

## Main declarations

* `Complex.InUpperHalfPlaneHardy`, `Complex.inUpperHalfPlaneHardy_def`,
  `Complex.inUpperHalfPlaneHardy_iff`: Hardy space membership predicate for `1 ≤ p < ∞`.
* `Complex.upperHalfPlaneHardyNormPow`, `Complex.upperHalfPlaneHardyNormPow_def`,
  `Complex.upperHalfPlaneHardyNorm`, `Complex.upperHalfPlaneHardyNorm_def`:
  supremum horizontal slice `L^p` energy and `H^p(ℂ_+)` norm.
* `Complex.UpperHalfPlaneHardySpace`, `Complex.UpperHalfPlaneHardySpace.ofInHardy`,
  `Complex.UpperHalfPlaneHardySpace.ofInHardy_apply`,
  `Complex.UpperHalfPlaneHardySpace.norm_ofInHardy_eq`:
  normed complex vector space `H^p(ℂ_+)` and canonical embedding of `InUpperHalfPlaneHardy` maps.
* `Complex.InUpperHalfPlaneHardy.norm_le_const_mul_im_rpow`,
  `Complex.InUpperHalfPlaneHardy.norm_deriv_le_const_mul_im_rpow`:
  pointwise value and first-derivative bounds in `ℂ_+`.
* `Complex.inUpperHalfPlaneHardy_inv_sub`, `Complex.inUpperHalfPlaneHardy_inv_sub_sq`,
  `Complex.inUpperHalfPlaneHardy_linear_div_sub_sq`,
  `Complex.integral_boundary_le_upperHalfPlaneHardyNormPow`,
  `Complex.upperHalfPlaneHardyNormPow_eq_integral_boundary`:
  rational pole membership and boundary `L^p(ℝ)` norm identities.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace Complex

/-! ### Upper Half-Plane Hardy Predicate and Norm -/

/-- A function `f : ℂ → ℂ` belongs to the upper half-plane Hardy space `H^p(ℂ_+)` (`1 ≤ p < ∞`) if
`1 ≤ p`, `f` is complex-differentiable on `UpperHalfPlane.upperHalfPlaneSet = {z : ℂ | 0 < z.im}`,
and the horizontal `L^p(ℝ)` integrals `∫ x : ℝ, ‖f (x + y * I)‖ ^ p` are integrable and uniformly
bounded for all `y > 0`. -/
def InUpperHalfPlaneHardy (p : ℝ) (f : ℂ → ℂ) : Prop :=
  1 ≤ p ∧ DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, 0 < y →
      Integrable (fun x : ℝ ↦ ‖f ((x : ℂ) + (y : ℂ) * I)‖ ^ p) volume ∧
        (∫ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ ^ p) ≤ M

/-- Definitional expansion of `Complex.InUpperHalfPlaneHardy`. -/
theorem inUpperHalfPlaneHardy_def (p : ℝ) (f : ℂ → ℂ) :
    InUpperHalfPlaneHardy p f =
      (1 ≤ p ∧ DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet ∧
        ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, 0 < y →
          Integrable (fun x : ℝ ↦ ‖f ((x : ℂ) + (y : ℂ) * I)‖ ^ p) volume ∧
            (∫ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ ^ p) ≤ M) := by
  rw [InUpperHalfPlaneHardy]

/-- Characterization of `Complex.InUpperHalfPlaneHardy`. -/
@[simp, grind =]
theorem inUpperHalfPlaneHardy_iff {p : ℝ} {f : ℂ → ℂ} :
    InUpperHalfPlaneHardy p f ↔
      1 ≤ p ∧ DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet ∧
        ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, 0 < y →
          Integrable (fun x : ℝ ↦ ‖f ((x : ℂ) + (y : ℂ) * I)‖ ^ p) volume ∧
            (∫ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ ^ p) ≤ M := by
  rw [InUpperHalfPlaneHardy]

/-- The `p`-th power of the `H^p(ℂ_+)` norm: `sup_{y > 0} ∫ x : ℝ, ‖f (x + y * I)‖ ^ p`. -/
def upperHalfPlaneHardyNormPow (p : ℝ) (f : ℂ → ℂ) : ℝ :=
  sSup (Set.range fun y : Set.Ioi (0 : ℝ) ↦
    ∫ x : ℝ, ‖f ((x : ℂ) + ((y : ℝ) : ℂ) * I)‖ ^ p)

/-- Definitional formula for `Complex.upperHalfPlaneHardyNormPow`. -/
theorem upperHalfPlaneHardyNormPow_def (p : ℝ) (f : ℂ → ℂ) :
    upperHalfPlaneHardyNormPow p f =
      sSup (Set.range fun y : Set.Ioi (0 : ℝ) ↦
        ∫ x : ℝ, ‖f ((x : ℂ) + ((y : ℝ) : ℂ) * I)‖ ^ p) := by
  rw [upperHalfPlaneHardyNormPow]

/-- The `H^p(ℂ_+)` norm `(sup_{y > 0} ∫ x : ℝ, ‖f (x + y * I)‖ ^ p) ^ (1 / p)`. -/
def upperHalfPlaneHardyNorm (p : ℝ) (f : ℂ → ℂ) : ℝ :=
  (upperHalfPlaneHardyNormPow p f) ^ (1 / p)

/-- Definitional formula for `Complex.upperHalfPlaneHardyNorm`. -/
theorem upperHalfPlaneHardyNorm_def (p : ℝ) (f : ℂ → ℂ) :
    upperHalfPlaneHardyNorm p f = (upperHalfPlaneHardyNormPow p f) ^ (1 / p) := by
  rw [upperHalfPlaneHardyNorm]

namespace InUpperHalfPlaneHardy

theorem one_le {p : ℝ} {f : ℂ → ℂ} (hf : InUpperHalfPlaneHardy p f) : 1 ≤ p :=
  hf.1

theorem differentiableOn {p : ℝ} {f : ℂ → ℂ} (hf : InUpperHalfPlaneHardy p f) :
    DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet :=
  hf.2.1

theorem integrable_slice {p : ℝ} {f : ℂ → ℂ} (hf : InUpperHalfPlaneHardy p f)
    {y : ℝ} (hy : 0 < y) :
    Integrable (fun x : ℝ ↦ ‖f ((x : ℂ) + (y : ℂ) * I)‖ ^ p) volume :=
  (hf.2.2.choose_spec.2 y hy).1

theorem bddAbove_slice_range {p : ℝ} {f : ℂ → ℂ} (hf : InUpperHalfPlaneHardy p f) :
    BddAbove (Set.range fun y : Set.Ioi (0 : ℝ) ↦
      ∫ x : ℝ, ‖f ((x : ℂ) + ((y : ℝ) : ℂ) * I)‖ ^ p) := by
  obtain ⟨M, _, hM⟩ := hf.2.2
  refine ⟨M, ?_⟩
  rintro _ ⟨⟨y, hy⟩, rfl⟩
  exact (hM y hy).2

theorem normPow_nonneg {p : ℝ} {f : ℂ → ℂ} (hf : InUpperHalfPlaneHardy p f) :
    0 ≤ upperHalfPlaneHardyNormPow p f := by
  have h0 : 0 ≤ ∫ x : ℝ, ‖f ((x : ℂ) + ((1 : ℝ) : ℂ) * I)‖ ^ p :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hmem : (∫ x : ℝ, ‖f ((x : ℂ) + ((1 : ℝ) : ℂ) * I)‖ ^ p) ∈
      Set.range fun y : Set.Ioi (0 : ℝ) ↦
        ∫ x : ℝ, ‖f ((x : ℂ) + ((y : ℝ) : ℂ) * I)‖ ^ p :=
    ⟨⟨1, zero_lt_one⟩, rfl⟩
  exact h0.trans (le_csSup hf.bddAbove_slice_range hmem)

theorem norm_nonneg {p : ℝ} {f : ℂ → ℂ} (hf : InUpperHalfPlaneHardy p f) :
    0 ≤ upperHalfPlaneHardyNorm p f :=
  Real.rpow_nonneg hf.normPow_nonneg _

theorem slice_integral_le_normPow {p : ℝ} {f : ℂ → ℂ} (hf : InUpperHalfPlaneHardy p f)
    {y : ℝ} (hy : 0 < y) :
    (∫ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ ^ p) ≤ upperHalfPlaneHardyNormPow p f :=
  le_csSup hf.bddAbove_slice_range ⟨⟨y, hy⟩, rfl⟩

theorem slice_rpow_le_norm {p : ℝ} {f : ℂ → ℂ} (hf : InUpperHalfPlaneHardy p f)
    {y : ℝ} (hy : 0 < y) :
    (∫ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ ^ p) ^ (1 / p) ≤ upperHalfPlaneHardyNorm p f := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hf.1
  have hnonneg : 0 ≤ ∫ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ ^ p :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) _
  rw [upperHalfPlaneHardyNorm_def]
  exact Real.rpow_le_rpow hnonneg (hf.slice_integral_le_normPow hy) (by positivity)

theorem normPow_le_of_slice_le {p : ℝ} {f : ℂ → ℂ} (_hf : InUpperHalfPlaneHardy p f)
    {C : ℝ} (_hC : 0 ≤ C)
    (h : ∀ y : ℝ, 0 < y → (∫ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ ^ p) ≤ C) :
    upperHalfPlaneHardyNormPow p f ≤ C := by
  rw [upperHalfPlaneHardyNormPow_def]
  refine csSup_le ⟨_, ⟨⟨1, zero_lt_one⟩, rfl⟩⟩ ?_
  rintro _ ⟨⟨y, hy⟩, rfl⟩
  exact h y hy

theorem norm_le_of_slice_rpow_le {p : ℝ} {f : ℂ → ℂ} (hf : InUpperHalfPlaneHardy p f)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ y : ℝ, 0 < y → (∫ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ ^ p) ^ (1 / p) ≤ C) :
    upperHalfPlaneHardyNorm p f ≤ C := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hf.1
  have hpow : upperHalfPlaneHardyNormPow p f ≤ C ^ p := by
    refine hf.normPow_le_of_slice_le (Real.rpow_nonneg hC p) fun y hy ↦ ?_
    have hnonneg : 0 ≤ ∫ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ ^ p :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) _
    calc
      (∫ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ ^ p)
        = ((∫ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ ^ p) ^ (1 / p)) ^ p := by
          rw [← Real.rpow_mul hnonneg, one_div_mul_cancel hp0.ne', Real.rpow_one]
      _ ≤ C ^ p := Real.rpow_le_rpow (Real.rpow_nonneg hnonneg _) (h y hy) hp0.le
  calc
    upperHalfPlaneHardyNorm p f = (upperHalfPlaneHardyNormPow p f) ^ (1 / p) :=
      upperHalfPlaneHardyNorm_def p f
    _ ≤ (C ^ p) ^ (1 / p) := Real.rpow_le_rpow hf.normPow_nonneg hpow (by positivity)
    _ = C := by rw [← Real.rpow_mul hC, mul_one_div_cancel hp0.ne', Real.rpow_one]

theorem congr {p : ℝ} {f g : ℂ → ℂ} (hf : InUpperHalfPlaneHardy p f)
    (hfg : Set.EqOn f g UpperHalfPlane.upperHalfPlaneSet) :
    InUpperHalfPlaneHardy p g := by
  refine ⟨hf.1, hf.2.1.congr hfg.symm, ?_⟩
  obtain ⟨M, hM0, hM⟩ := hf.2.2
  refine ⟨M, hM0, fun y hy ↦ ?_⟩
  have hslice : (fun x : ℝ ↦ ‖g ((x : ℂ) + (y : ℂ) * I)‖ ^ p) =
      fun x : ℝ ↦ ‖f ((x : ℂ) + (y : ℂ) * I)‖ ^ p := by
    ext x
    have hmem : (x : ℂ) + (y : ℂ) * I ∈ UpperHalfPlane.upperHalfPlaneSet := by
      change 0 < ((x : ℂ) + (y : ℂ) * I).im
      simp [hy]
    rw [hfg hmem]
  rw [hslice]
  exact hM y hy

theorem norm_congr {p : ℝ} {f g : ℂ → ℂ}
    (hfg : Set.EqOn f g UpperHalfPlane.upperHalfPlaneSet) :
    upperHalfPlaneHardyNorm p f = upperHalfPlaneHardyNorm p g := by
  have hpow : upperHalfPlaneHardyNormPow p f = upperHalfPlaneHardyNormPow p g := by
    rw [upperHalfPlaneHardyNormPow_def, upperHalfPlaneHardyNormPow_def]
    congr 1
    ext _
    simp only [Set.mem_range]
    constructor
    · rintro ⟨⟨y, hy⟩, rfl⟩
      refine ⟨⟨y, hy⟩, ?_⟩
      congr 1
      ext x
      have hmem : (x : ℂ) + (y : ℂ) * I ∈ UpperHalfPlane.upperHalfPlaneSet := by
        change 0 < ((x : ℂ) + (y : ℂ) * I).im
        simp [Set.mem_Ioi.mp hy]
      exact congrArg (fun z ↦ ‖z‖ ^ p) (hfg hmem).symm
    · rintro ⟨⟨y, hy⟩, rfl⟩
      refine ⟨⟨y, hy⟩, ?_⟩
      congr 1
      ext x
      have hmem : (x : ℂ) + (y : ℂ) * I ∈ UpperHalfPlane.upperHalfPlaneSet := by
        change 0 < ((x : ℂ) + (y : ℂ) * I).im
        simp [Set.mem_Ioi.mp hy]
      exact congrArg (fun z ↦ ‖z‖ ^ p) (hfg hmem)
  rw [upperHalfPlaneHardyNorm_def, upperHalfPlaneHardyNorm_def, hpow]

theorem indicator {p : ℝ} {f : ℂ → ℂ} (hf : InUpperHalfPlaneHardy p f) :
    InUpperHalfPlaneHardy p (UpperHalfPlane.upperHalfPlaneSet.indicator f) :=
  hf.congr fun _ hz ↦ (Set.indicator_of_mem hz f).symm

end InUpperHalfPlaneHardy

/-! ### Vector Space Operations and Minkowski Triangle Inequality -/

theorem inUpperHalfPlaneHardy_zero {p : ℝ} (hp : 1 ≤ p) :
    InUpperHalfPlaneHardy p (fun _ : ℂ ↦ (0 : ℂ)) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  refine ⟨hp, differentiableOn_const 0, 0, le_rfl, fun y _ ↦ ?_⟩
  simp [Real.zero_rpow hp0]

@[simp]
theorem upperHalfPlaneHardyNorm_zero {p : ℝ} (hp : p ≠ 0) :
    upperHalfPlaneHardyNorm p (fun _ : ℂ ↦ (0 : ℂ)) = 0 := by
  have hpow : upperHalfPlaneHardyNormPow p (fun _ : ℂ ↦ (0 : ℂ)) = 0 := by
    rw [upperHalfPlaneHardyNormPow_def]
    have hr : (Set.range fun _ : Set.Ioi (0 : ℝ) ↦
        ∫ _ : ℝ, ‖(0 : ℂ)‖ ^ p) = {0} := by
      ext r
      simp [Real.zero_rpow hp]
    rw [hr, csSup_singleton]
  rw [upperHalfPlaneHardyNorm_def, hpow, Real.zero_rpow (one_div_ne_zero hp)]

theorem InUpperHalfPlaneHardy.neg {p : ℝ} {f : ℂ → ℂ} (hf : InUpperHalfPlaneHardy p f) :
    InUpperHalfPlaneHardy p (fun z ↦ -f z) := by
  refine ⟨hf.1, hf.2.1.neg, ?_⟩
  obtain ⟨M, hM0, hM⟩ := hf.2.2
  refine ⟨M, hM0, fun y hy ↦ ?_⟩
  simpa using hM y hy

theorem upperHalfPlaneHardyNorm_neg (p : ℝ) (f : ℂ → ℂ) :
    upperHalfPlaneHardyNorm p (fun z ↦ -f z) = upperHalfPlaneHardyNorm p f := by
  rw [upperHalfPlaneHardyNorm_def, upperHalfPlaneHardyNorm_def,
    upperHalfPlaneHardyNormPow_def, upperHalfPlaneHardyNormPow_def]
  simp

theorem InUpperHalfPlaneHardy.smul {p : ℝ} (c : ℂ) {f : ℂ → ℂ}
    (hf : InUpperHalfPlaneHardy p f) :
    InUpperHalfPlaneHardy p (fun z ↦ c * f z) := by
  refine ⟨hf.1, (differentiableOn_const c).mul hf.2.1, ?_⟩
  obtain ⟨M, hM0, hM⟩ := hf.2.2
  refine ⟨‖c‖ ^ p * M, by positivity, fun y hy ↦ ?_⟩
  have heq : (fun x : ℝ ↦ ‖c * f ((x : ℂ) + (y : ℂ) * I)‖ ^ p) =
      fun x : ℝ ↦ ‖c‖ ^ p * ‖f ((x : ℂ) + (y : ℂ) * I)‖ ^ p := by
    ext x
    rw [norm_mul, Real.mul_rpow (_root_.norm_nonneg c) (_root_.norm_nonneg _)]
  rw [heq]
  refine ⟨(hM y hy).1.const_mul _, ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hM y hy).2 (Real.rpow_nonneg (_root_.norm_nonneg c) p)

theorem upperHalfPlaneHardyNorm_smul {p : ℝ} (hp : 1 ≤ p) (c : ℂ) {f : ℂ → ℂ}
    (hf : InUpperHalfPlaneHardy p f) :
    upperHalfPlaneHardyNorm p (fun z ↦ c * f z) = ‖c‖ * upperHalfPlaneHardyNorm p f := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  by_cases hc : c = 0
  · subst hc
    simp [upperHalfPlaneHardyNorm_zero hp0.ne']
  · have hpow : upperHalfPlaneHardyNormPow p (fun z ↦ c * f z) =
        ‖c‖ ^ p * upperHalfPlaneHardyNormPow p f := by
      rw [upperHalfPlaneHardyNormPow_def, upperHalfPlaneHardyNormPow_def]
      have hrange : (Set.range fun y : Set.Ioi (0 : ℝ) ↦
          ∫ x : ℝ, ‖c * f ((x : ℂ) + ((y : ℝ) : ℂ) * I)‖ ^ p) =
          (fun r ↦ ‖c‖ ^ p * r) '' Set.range fun y : Set.Ioi (0 : ℝ) ↦
            ∫ x : ℝ, ‖f ((x : ℂ) + ((y : ℝ) : ℂ) * I)‖ ^ p := by
        ext r
        simp only [Set.mem_range, Set.mem_image]
        constructor
        · rintro ⟨y, rfl⟩
          refine ⟨∫ x : ℝ, ‖f ((x : ℂ) + ((y : ℝ) : ℂ) * I)‖ ^ p, ⟨y, rfl⟩, ?_⟩
          have heq : (fun x : ℝ ↦ ‖c * f ((x : ℂ) + ((y : ℝ) : ℂ) * I)‖ ^ p) =
              fun x : ℝ ↦ ‖c‖ ^ p * ‖f ((x : ℂ) + ((y : ℝ) : ℂ) * I)‖ ^ p := by
            ext x
            rw [norm_mul, Real.mul_rpow (_root_.norm_nonneg c) (_root_.norm_nonneg _)]
          rw [heq, integral_const_mul]
        · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
          refine ⟨y, ?_⟩
          have heq : (fun x : ℝ ↦ ‖c * f ((x : ℂ) + ((y : ℝ) : ℂ) * I)‖ ^ p) =
              fun x : ℝ ↦ ‖c‖ ^ p * ‖f ((x : ℂ) + ((y : ℝ) : ℂ) * I)‖ ^ p := by
            ext x
            rw [norm_mul, Real.mul_rpow (_root_.norm_nonneg c) (_root_.norm_nonneg _)]
          rw [heq, integral_const_mul]
      rw [hrange]
      have hne : (Set.range fun y : Set.Ioi (0 : ℝ) ↦
          ∫ x : ℝ, ‖f ((x : ℂ) + ((y : ℝ) : ℂ) * I)‖ ^ p).Nonempty :=
        ⟨_, ⟨⟨1, zero_lt_one⟩, rfl⟩⟩
      exact (Monotone.map_csSup_of_continuousAt (f := fun r ↦ ‖c‖ ^ p * r)
        (continuous_const.mul continuous_id).continuousAt
        (fun _ _ h ↦ mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (_root_.norm_nonneg c) p))
        hne hf.bddAbove_slice_range).symm
    rw [upperHalfPlaneHardyNorm_def, upperHalfPlaneHardyNorm_def, hpow,
      Real.mul_rpow (Real.rpow_nonneg (_root_.norm_nonneg c) p) hf.normPow_nonneg,
      ← Real.rpow_mul (_root_.norm_nonneg c), mul_one_div_cancel hp0.ne', Real.rpow_one]

private lemma eLpNorm_ofReal_eq_integral_rpow {p : ℝ} (hp : 1 ≤ p) {g : ℝ → ℂ}
    (hg_meas : AEStronglyMeasurable g volume)
    (hg_int : Integrable (fun x : ℝ ↦ ‖g x‖ ^ p) volume) :
    (eLpNorm g (ENNReal.ofReal p) volume).toReal =
      (∫ x : ℝ, ‖g x‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_top hg_meas,
    ENNReal.toReal_ofReal hp0.le]
  have hlin : (∫⁻ x : ℝ, ‖g x‖ₑ ^ p) = ENNReal.ofReal (∫ x : ℝ, ‖g x‖ ^ p) := by
    rw [ofReal_integral_eq_lintegral_ofReal hg_int
      (.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) _)]
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp0.le]
  have hnonneg : 0 ≤ ∫ x : ℝ, ‖g x‖ ^ p :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) _
  rw [hlin, ENNReal.ofReal_rpow_of_nonneg hnonneg (by positivity),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hnonneg _)]

private lemma slice_eLpNorm_add_le {p : ℝ} (hp : 1 ≤ p) {f g : ℂ → ℂ}
    (hf : InUpperHalfPlaneHardy p f) (hg : InUpperHalfPlaneHardy p g)
    {y : ℝ} (hy : 0 < y) :
    Integrable (fun x : ℝ ↦ ‖f ((x : ℂ) + (y : ℂ) * I) + g ((x : ℂ) + (y : ℂ) * I)‖ ^ p) volume ∧
      (∫ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I) + g ((x : ℂ) + (y : ℂ) * I)‖ ^ p) ^ (1 / p) ≤
        upperHalfPlaneHardyNorm p f + upperHalfPlaneHardyNorm p g := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let fy : ℝ → ℂ := fun x ↦ f ((x : ℂ) + (y : ℂ) * I)
  let gy : ℝ → ℂ := fun x ↦ g ((x : ℂ) + (y : ℂ) * I)
  have hline : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I ∈ UpperHalfPlane.upperHalfPlaneSet := fun x ↦ by
    change 0 < ((x : ℂ) + (y : ℂ) * I).im
    simp [hy]
  have hfy_cont : Continuous fy :=
    hf.differentiableOn.continuousOn.comp_continuous (by fun_prop) hline
  have hgy_cont : Continuous gy :=
    hg.differentiableOn.continuousOn.comp_continuous (by fun_prop) hline
  have hsum_int : Integrable (fun x : ℝ ↦ ‖fy x + gy x‖ ^ p) volume := by
    have hdom : Integrable (fun x : ℝ ↦ (2 : ℝ) ^ p * (‖fy x‖ ^ p + ‖gy x‖ ^ p)) volume :=
      ((hf.integrable_slice hy).add (hg.integrable_slice hy)).const_mul _
    refine hdom.mono' ((hfy_cont.add hgy_cont).norm.rpow_const
      (fun _ ↦ Or.inr hp0.le)).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) _)]
    have htri : ‖fy x + gy x‖ ≤ 2 * max ‖fy x‖ ‖gy x‖ := by
      calc
        ‖fy x + gy x‖ ≤ ‖fy x‖ + ‖gy x‖ := norm_add_le _ _
        _ ≤ max ‖fy x‖ ‖gy x‖ + max ‖fy x‖ ‖gy x‖ :=
            add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * max ‖fy x‖ ‖gy x‖ := by ring
    calc
      ‖fy x + gy x‖ ^ p ≤ (2 * max ‖fy x‖ ‖gy x‖) ^ p :=
        Real.rpow_le_rpow (_root_.norm_nonneg _) htri hp0.le
      _ = (2 : ℝ) ^ p * (max ‖fy x‖ ‖gy x‖) ^ p :=
        Real.mul_rpow zero_le_two (le_max_of_le_left (_root_.norm_nonneg _))
      _ ≤ (2 : ℝ) ^ p * (‖fy x‖ ^ p + ‖gy x‖ ^ p) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two p)
        rcases le_total ‖fy x‖ ‖gy x‖ with hle | hge
        · rw [max_eq_right hle]
          linarith [Real.rpow_nonneg (_root_.norm_nonneg (fy x)) p]
        · rw [max_eq_left hge]
          linarith [Real.rpow_nonneg (_root_.norm_nonneg (gy x)) p]
  refine ⟨hsum_int, ?_⟩
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp
  have hmink : eLpNorm (fy + gy) (ENNReal.ofReal p) volume ≤
      eLpNorm fy (ENNReal.ofReal p) volume + eLpNorm gy (ENNReal.ofReal p) volume :=
    eLpNorm_add_le hp1
  have hfy_top : eLpNorm fy (ENNReal.ofReal p) volume ≠ ⊤ := by
    have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
    have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_top hfy_cont.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le]
    refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
    have hlin : (∫⁻ x : ℝ, ‖fy x‖ₑ ^ p) = ENNReal.ofReal (∫ x : ℝ, ‖fy x‖ ^ p) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hf.integrable_slice hy)
        (.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) _)]
      refine lintegral_congr fun x ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp0.le]
    rw [hlin]
    exact ENNReal.ofReal_ne_top
  have hgy_top : eLpNorm gy (ENNReal.ofReal p) volume ≠ ⊤ := by
    have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
    have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_top hgy_cont.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le]
    refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
    have hlin : (∫⁻ x : ℝ, ‖gy x‖ₑ ^ p) = ENNReal.ofReal (∫ x : ℝ, ‖gy x‖ ^ p) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hg.integrable_slice hy)
        (.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) _)]
      refine lintegral_congr fun x ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp0.le]
    rw [hlin]
    exact ENNReal.ofReal_ne_top
  have htoReal : (eLpNorm (fy + gy) (ENNReal.ofReal p) volume).toReal ≤
      (eLpNorm fy (ENNReal.ofReal p) volume).toReal +
        (eLpNorm gy (ENNReal.ofReal p) volume).toReal := by
    rw [← ENNReal.toReal_add hfy_top hgy_top]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfy_top, hgy_top⟩) hmink
  rw [eLpNorm_ofReal_eq_integral_rpow hp (hfy_cont.add hgy_cont).aestronglyMeasurable hsum_int,
    eLpNorm_ofReal_eq_integral_rpow hp hfy_cont.aestronglyMeasurable (hf.integrable_slice hy),
    eLpNorm_ofReal_eq_integral_rpow hp hgy_cont.aestronglyMeasurable (hg.integrable_slice hy)]
    at htoReal
  exact htoReal.trans (add_le_add (hf.slice_rpow_le_norm hy) (hg.slice_rpow_le_norm hy))

theorem InUpperHalfPlaneHardy.add {p : ℝ} {f g : ℂ → ℂ}
    (hf : InUpperHalfPlaneHardy p f) (hg : InUpperHalfPlaneHardy p g) :
    InUpperHalfPlaneHardy p (fun z ↦ f z + g z) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hf.1
  let C : ℝ := upperHalfPlaneHardyNorm p f + upperHalfPlaneHardyNorm p g
  have hC : 0 ≤ C := add_nonneg hf.norm_nonneg hg.norm_nonneg
  refine ⟨hf.1, hf.2.1.add hg.2.1, C ^ p, Real.rpow_nonneg hC p, fun y hy ↦ ?_⟩
  obtain ⟨hint, hrpow⟩ := slice_eLpNorm_add_le hf.1 hf hg hy
  refine ⟨hint, ?_⟩
  have hnonneg : 0 ≤ ∫ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I) + g ((x : ℂ) + (y : ℂ) * I)‖ ^ p :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) _
  calc
    (∫ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I) + g ((x : ℂ) + (y : ℂ) * I)‖ ^ p)
      = ((∫ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I) + g ((x : ℂ) + (y : ℂ) * I)‖ ^ p) ^ (1 / p)) ^ p := by
        rw [← Real.rpow_mul hnonneg, one_div_mul_cancel hp0.ne', Real.rpow_one]
    _ ≤ C ^ p := Real.rpow_le_rpow (Real.rpow_nonneg hnonneg _) hrpow hp0.le

theorem InUpperHalfPlaneHardy.sub {p : ℝ} {f g : ℂ → ℂ}
    (hf : InUpperHalfPlaneHardy p f) (hg : InUpperHalfPlaneHardy p g) :
    InUpperHalfPlaneHardy p (fun z ↦ f z - g z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem upperHalfPlaneHardyNorm_add_le {p : ℝ} {f g : ℂ → ℂ}
    (hf : InUpperHalfPlaneHardy p f) (hg : InUpperHalfPlaneHardy p g) :
    upperHalfPlaneHardyNorm p (fun z ↦ f z + g z) ≤
      upperHalfPlaneHardyNorm p f + upperHalfPlaneHardyNorm p g := by
  have hadd := hf.add hg
  refine hadd.norm_le_of_slice_rpow_le (add_nonneg hf.norm_nonneg hg.norm_nonneg) fun y hy ↦ ?_
  exact (slice_eLpNorm_add_le hf.1 hf hg hy).2

theorem eqOn_zero_of_upperHalfPlaneHardyNorm_eq_zero {p : ℝ} {f : ℂ → ℂ}
    (hf : InUpperHalfPlaneHardy p f) (h0 : upperHalfPlaneHardyNorm p f = 0) :
    Set.EqOn f 0 UpperHalfPlane.upperHalfPlaneSet := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hf.1
  have hpow0 : upperHalfPlaneHardyNormPow p f = 0 := by
    have h := congrArg (fun r : ℝ ↦ r ^ p) h0
    rw [upperHalfPlaneHardyNorm_def, ← Real.rpow_mul hf.normPow_nonneg,
      one_div_mul_cancel hp0.ne', Real.rpow_one, Real.zero_rpow hp0.ne'] at h
    exact h
  intro z hz
  change 0 < z.im at hz
  have hsl_le : (∫ x : ℝ, ‖f ((x : ℂ) + (z.im : ℂ) * I)‖ ^ p) ≤ 0 := by
    rw [← hpow0]
    exact hf.slice_integral_le_normPow hz
  have hsl_nonneg : 0 ≤ ∫ x : ℝ, ‖f ((x : ℂ) + (z.im : ℂ) * I)‖ ^ p :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) _
  have hsl_eq : (∫ x : ℝ, ‖f ((x : ℂ) + (z.im : ℂ) * I)‖ ^ p) = 0 := le_antisymm hsl_le hsl_nonneg
  have hcont : Continuous (fun x : ℝ ↦ ‖f ((x : ℂ) + (z.im : ℂ) * I)‖ ^ p) := by
    have hline : ∀ x : ℝ, (x : ℂ) + (z.im : ℂ) * I ∈ UpperHalfPlane.upperHalfPlaneSet := fun x ↦ by
      change 0 < ((x : ℂ) + (z.im : ℂ) * I).im
      simp [hz]
    exact (hf.differentiableOn.continuousOn.comp_continuous (by fun_prop) hline).norm.rpow_const
      (fun _ ↦ Or.inr hp0.le)
  have hzero_all : ∀ x : ℝ, ‖f ((x : ℂ) + (z.im : ℂ) * I)‖ ^ p = 0 := by
    rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) _)
      (hf.integrable_slice hz)] at hsl_eq
    exact fun x ↦ congrFun ((hcont.ae_eq_iff_eq volume continuous_const).mp hsl_eq) x
  have hz_eq : (z.re : ℂ) + (z.im : ℂ) * I = z := by
    apply Complex.ext <;> simp
  have hnorm0 : ‖f z‖ ^ p = 0 := by
    rw [← hz_eq]
    exact hzero_all z.re
  have hnorm0' : ‖f z‖ = 0 := by
    by_contra hne
    exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (_root_.norm_nonneg _) (Ne.symm hne)) p).ne'
      hnorm0
  exact norm_eq_zero.mp hnorm0'

/-! ### Normed Complex Vector Space `UpperHalfPlaneHardySpace p` -/

/-- The Hardy space `H^p(ℂ_+)` (`1 ≤ p < ∞`) realized as functions on `ℂ` supported on the open
upper half-plane `UpperHalfPlane.upperHalfPlaneSet`. -/
@[ext]
structure UpperHalfPlaneHardySpace (p : ℝ) where
  /-- The underlying function on `ℂ` (vanishing outside `ℂ_+`). -/
  toFun : ℂ → ℂ
  /-- Values outside the open upper half-plane are normalized to `0`. -/
  eq_zero_of_not_mem : ∀ z : ℂ, z ∉ UpperHalfPlane.upperHalfPlaneSet → toFun z = 0
  /-- Membership in `H^p(ℂ_+)`. -/
  mem_hardy : InUpperHalfPlaneHardy p toFun

namespace UpperHalfPlaneHardySpace

instance instCoeFun (p : ℝ) : CoeFun (UpperHalfPlaneHardySpace p) (fun _ ↦ ℂ → ℂ) where
  coe f := f.toFun

@[simp]
theorem coe_mk {p : ℝ} (f : ℂ → ℂ) (h0 : ∀ z, z ∉ UpperHalfPlane.upperHalfPlaneSet → f z = 0)
    (hm : InUpperHalfPlaneHardy p f) :
    ((⟨f, h0, hm⟩ : UpperHalfPlaneHardySpace p) : ℂ → ℂ) = f := rfl

/-- Embeds any function satisfying `InUpperHalfPlaneHardy p f` into `UpperHalfPlaneHardySpace p` by
restricting its support to `UpperHalfPlane.upperHalfPlaneSet`. -/
def ofInHardy {p : ℝ} {f : ℂ → ℂ} (hf : InUpperHalfPlaneHardy p f) :
    UpperHalfPlaneHardySpace p where
  toFun := UpperHalfPlane.upperHalfPlaneSet.indicator f
  eq_zero_of_not_mem _ hz := Set.indicator_of_notMem hz f
  mem_hardy := hf.indicator

@[simp]
theorem ofInHardy_apply {p : ℝ} {f : ℂ → ℂ} (hf : InUpperHalfPlaneHardy p f)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    ofInHardy hf z = f z :=
  Set.indicator_of_mem hz f

theorem eq_of_eqOn {p : ℝ} {f g : UpperHalfPlaneHardySpace p}
    (h : Set.EqOn f g UpperHalfPlane.upperHalfPlaneSet) : f = g := by
  ext z
  by_cases hz : z ∈ UpperHalfPlane.upperHalfPlaneSet
  · exact h hz
  · rw [f.eq_zero_of_not_mem z hz, g.eq_zero_of_not_mem z hz]

instance instAdd (p : ℝ) : Add (UpperHalfPlaneHardySpace p) where
  add f g :=
    { toFun := fun z ↦ f z + g z
      eq_zero_of_not_mem := fun z hz ↦ by
        simp [f.eq_zero_of_not_mem z hz, g.eq_zero_of_not_mem z hz]
      mem_hardy := f.mem_hardy.add g.mem_hardy }

instance instNeg (p : ℝ) : Neg (UpperHalfPlaneHardySpace p) where
  neg f :=
    { toFun := fun z ↦ -f z
      eq_zero_of_not_mem := fun z hz ↦ by simp [f.eq_zero_of_not_mem z hz]
      mem_hardy := f.mem_hardy.neg }

instance instSub (p : ℝ) : Sub (UpperHalfPlaneHardySpace p) where
  sub f g :=
    { toFun := fun z ↦ f z - g z
      eq_zero_of_not_mem := fun z hz ↦ by
        simp [f.eq_zero_of_not_mem z hz, g.eq_zero_of_not_mem z hz]
      mem_hardy := f.mem_hardy.sub g.mem_hardy }

instance instSMul (p : ℝ) : SMul ℂ (UpperHalfPlaneHardySpace p) where
  smul c f :=
    { toFun := fun z ↦ c * f z
      eq_zero_of_not_mem := fun z hz ↦ by simp [f.eq_zero_of_not_mem z hz]
      mem_hardy := f.mem_hardy.smul c }

instance instZero (p : ℝ) [Fact (1 ≤ p)] : Zero (UpperHalfPlaneHardySpace p) where
  zero :=
    { toFun := fun _ ↦ 0
      eq_zero_of_not_mem := fun _ _ ↦ rfl
      mem_hardy := inUpperHalfPlaneHardy_zero Fact.out }

@[simp] theorem add_apply {p : ℝ} (f g : UpperHalfPlaneHardySpace p) (z : ℂ) :
    (f + g) z = f z + g z := rfl

@[simp] theorem neg_apply {p : ℝ} (f : UpperHalfPlaneHardySpace p) (z : ℂ) :
    (-f) z = -f z := rfl

@[simp] theorem sub_apply {p : ℝ} (f g : UpperHalfPlaneHardySpace p) (z : ℂ) :
    (f - g) z = f z - g z := rfl

@[simp] theorem smul_apply {p : ℝ} (c : ℂ) (f : UpperHalfPlaneHardySpace p) (z : ℂ) :
    (c • f) z = c * f z := rfl

@[simp] theorem zero_apply {p : ℝ} [Fact (1 ≤ p)] (z : ℂ) :
    (0 : UpperHalfPlaneHardySpace p) z = 0 := rfl

instance instAddCommGroup (p : ℝ) [Fact (1 ≤ p)] : AddCommGroup (UpperHalfPlaneHardySpace p) where
  add_assoc a b c := by ext z; exact add_assoc (a z) (b z) (c z)
  zero_add a := by ext z; exact zero_add (a z)
  add_zero a := by ext z; exact add_zero (a z)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext z; exact neg_add_cancel (a z)
  add_comm a b := by ext z; exact add_comm (a z) (b z)
  sub_eq_add_neg a b := by ext z; exact sub_eq_add_neg (a z) (b z)

instance instNorm (p : ℝ) : Norm (UpperHalfPlaneHardySpace p) where
  norm f := upperHalfPlaneHardyNorm p f

theorem norm_def {p : ℝ} (f : UpperHalfPlaneHardySpace p) :
    ‖f‖ = upperHalfPlaneHardyNorm p f := rfl

@[simp]
theorem norm_ofInHardy_eq {p : ℝ} {f : ℂ → ℂ} (hf : InUpperHalfPlaneHardy p f) :
    ‖ofInHardy hf‖ = upperHalfPlaneHardyNorm p f :=
  InUpperHalfPlaneHardy.norm_congr fun _ hz ↦ Set.indicator_of_mem hz f

instance instNormedAddCommGroup (p : ℝ) [Fact (1 ≤ p)] :
    NormedAddCommGroup (UpperHalfPlaneHardySpace p) where
  toAddCommGroup := instAddCommGroup p
  norm f := upperHalfPlaneHardyNorm p f
  dist f g := upperHalfPlaneHardyNorm p (f - g)
  dist_self f := by
    rw [sub_self]
    exact upperHalfPlaneHardyNorm_zero (zero_lt_one.trans_le Fact.out).ne'
  dist_comm f g := by
    rw [← neg_sub g.toFun f.toFun]
    exact upperHalfPlaneHardyNorm_neg p (g.toFun - f.toFun)
  dist_triangle f g h := by
    rw [← sub_add_sub_cancel f.toFun g.toFun h.toFun]
    exact upperHalfPlaneHardyNorm_add_le (f - g).mem_hardy (g - h).mem_hardy
  edist_dist f g := (ENNReal.ofReal_eq_coe_nnreal (f - g).mem_hardy.norm_nonneg).symm
  dist_eq f g := by
    rw [← upperHalfPlaneHardyNorm_neg p (-f + g).toFun]
    congr 1
    ext z
    change f z - g z = -(-f z + g z)
    ring
  eq_of_dist_eq_zero {f g} h :=
    sub_eq_zero.mp (eq_of_eqOn (eqOn_zero_of_upperHalfPlaneHardyNorm_eq_zero (f - g).mem_hardy h))

instance instNormedSpace (p : ℝ) [Fact (1 ≤ p)] :
    NormedSpace ℂ (UpperHalfPlaneHardySpace p) where
  smul := (· • ·)
  one_smul a := by ext z; exact one_mul (a z)
  mul_smul c₁ c₂ a := by ext z; exact mul_assoc c₁ c₂ (a z)
  smul_zero c := by
    ext z
    change c * (0 : ℂ) = (0 : ℂ)
    exact mul_zero c
  smul_add c a b := by
    ext z
    change c * (a z + b z) = c * a z + c * b z
    exact mul_add c (a z) (b z)
  add_smul c₁ c₂ a := by
    ext z
    change (c₁ + c₂) * a z = c₁ * a z + c₂ * a z
    exact add_mul c₁ c₂ (a z)
  zero_smul a := by
    ext z
    change (0 : ℂ) * a z = (0 : ℂ)
    exact zero_mul (a z)
  norm_smul_le c f := by
    have hp1 : 1 ≤ p := Fact.out
    change upperHalfPlaneHardyNorm p (fun z ↦ c * f z) ≤ ‖c‖ * upperHalfPlaneHardyNorm p f
    exact (upperHalfPlaneHardyNorm_smul hp1 c f.mem_hardy).le

end UpperHalfPlaneHardySpace

/-! ### Interior Pointwise and Derivative Bounds -/

private lemma pi_mul_sq_mul_norm_le_iterated_integral {g : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R)
    (hg : DifferentiableOn ℂ g {z : ℂ | z.re ∈ Set.Icc (c.re - R) (c.re + R) ∧
      z.im ∈ Set.Icc (c.im - R) (c.im + R)}) :
    Real.pi * R ^ 2 * ‖g c‖ ≤
      ∫ x in Set.Icc (c.re - R) (c.re + R),
        ∫ y in Set.Icc (c.im - R) (c.im + R), ‖g ((x : ℂ) + (y : ℂ) * I)‖ := by
  classical
  let Q : Set ℂ := {z : ℂ | z.re ∈ Set.Icc (c.re - R) (c.re + R) ∧
    z.im ∈ Set.Icc (c.im - R) (c.im + R)}
  have hQ_closed : IsClosed Q :=
    (isClosed_Icc.preimage continuous_re).inter (isClosed_Icc.preimage continuous_im)
  have hcb_sub_Q : Metric.closedBall c R ⊆ Q := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · linarith [(abs_le.mp ((Complex.abs_re_le_norm (z - c)).trans hz)).1, sub_re z c]
    · linarith [(abs_le.mp ((Complex.abs_re_le_norm (z - c)).trans hz)).2, sub_re z c]
    · linarith [(abs_le.mp ((Complex.abs_im_le_norm (z - c)).trans hz)).1, sub_im z c]
    · linarith [(abs_le.mp ((Complex.abs_im_le_norm (z - c)).trans hz)).2, sub_im z c]
  have hg_cb : DifferentiableOn ℂ g (Metric.closedBall c R) := hg.mono hcb_sub_Q
  have hg_cont : ContinuousOn g (Metric.closedBall c R) := hg_cb.continuousOn
  let h : ℂ → ℝ≥0∞ := Set.indicator (Metric.ball (0 : ℂ) R)
    (Set.piecewise (Metric.closedBall (0 : ℂ) R)
      (fun w ↦ ENNReal.ofReal ‖g (c + w)‖) 0)
  have hcont_cb : ContinuousOn (fun w ↦ ENNReal.ofReal ‖g (c + w)‖)
      (Metric.closedBall 0 R) := by
    refine ENNReal.continuous_ofReal.comp_continuousOn ((hg_cont.comp (by fun_prop) ?_).norm)
    intro w hw
    simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  have hmeas_piece : Measurable (Set.piecewise (Metric.closedBall (0 : ℂ) R)
      (fun w ↦ ENNReal.ofReal ‖g (c + w)‖) 0) :=
    hcont_cb.measurable_piecewise continuousOn_const isClosed_closedBall.measurableSet
  have hmeas_h : Measurable h := hmeas_piece.indicator measurableSet_ball
  have hh_apply : ∀ w ∈ Metric.ball (0 : ℂ) R, h w = ENNReal.ofReal ‖g (c + w)‖ := by
    intro w hw
    have hw_cb : w ∈ Metric.closedBall (0 : ℂ) R := Metric.ball_subset_closedBall hw
    dsimp only [h]
    rw [Set.indicator_of_mem hw, Set.piecewise_eq_of_mem _ _ _ hw_cb]
  have hpolar := Complex.lintegral_comp_polarCoord_symm h
  have hmeas_polar : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal p.1 • h (Complex.polarCoord.symm p)) := by
    have hm1 : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1) :=
      ENNReal.measurable_ofReal.comp measurable_fst
    have hm2 : Measurable (fun p : ℝ × ℝ ↦ h (Complex.polarCoord.symm p)) := by
      refine hmeas_h.comp ?_
      have hc : Continuous Complex.polarCoord.symm := by
        have : Complex.polarCoord.symm =
            fun p : ℝ × ℝ ↦ (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * I) :=
          funext Complex.polarCoord_symm_apply
        rw [this]
        fun_prop
      exact hc.measurable
    exact hm1.smul hm2
  have htarget_eq : _root_.polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi :=
    rfl
  rw [htarget_eq, Measure.volume_eq_prod,
    setLIntegral_prod _ hmeas_polar.aemeasurable.restrict] at hpolar
  have hinner : ∀ r ∈ Set.Ioo 0 R,
      ENNReal.ofReal (2 * Real.pi * r * ‖g c‖) ≤
        ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal r • h (Complex.polarCoord.symm (r, θ)) := by
    intro r ⟨hr0, hrR⟩
    have hsub_cb : Metric.closedBall c |r| ⊆ Metric.closedBall c R := by
      rw [abs_of_pos hr0]
      exact Metric.closedBall_subset_closedBall hrR.le
    have hmvp : Real.circleAverage g c r = g c :=
      ((hg_cb.mono hsub_cb).mono closure_ball_subset_closedBall |>.diffContOnCl).circleAverage
    have hnorm_le : ‖g c‖ ≤ Real.circleAverage (fun z ↦ ‖g z‖) c r := by
      rw [← hmvp, Real.circleAverage_def, Real.circleAverage_def, norm_smul, smul_eq_mul,
        Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le) (by positivity)
    have hper : Function.Periodic (fun θ : ℝ ↦ ‖g (circleMap c r θ)‖) (2 * Real.pi) := by
      intro θ
      dsimp only
      rw [periodic_circleMap c r θ]
    have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g (circleMap c r θ)‖ =
        ∫ θ in (-Real.pi)..Real.pi, ‖g (circleMap c r θ)‖ := by
      have h1 := hper.intervalIntegral_add_eq 0 (-Real.pi)
      simpa [show (-Real.pi : ℝ) + 2 * Real.pi = Real.pi by ring] using h1
    have hcave : Real.circleAverage (fun z ↦ ‖g z‖) c r =
        (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖g (circleMap c r θ)‖ := by
      rw [Real.circleAverage_def, smul_eq_mul, hshift,
        intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hcont_θ : Continuous (fun θ : ℝ ↦ r * ‖g (circleMap c r θ)‖) := by
      refine continuous_const.mul ?_
      refine (hg_cont.comp_continuous (continuous_circleMap c r) fun θ ↦ ?_).norm
      exact hsub_cb (Metric.sphere_subset_closedBall (circleMap_mem_sphere' c r θ))
    have hint_θ : IntegrableOn (fun θ : ℝ ↦ r * ‖g (circleMap c r θ)‖)
        (Set.Ioo (-Real.pi) Real.pi) volume :=
      hcont_θ.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hl_eq : ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r • h (Complex.polarCoord.symm (r, θ)) =
        ENNReal.ofReal (∫ θ in Set.Ioo (-Real.pi) Real.pi, r * ‖g (circleMap c r θ)‖) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_θ
        (.of_forall fun θ ↦ mul_nonneg hr0.le (_root_.norm_nonneg _))]
      refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
      have hmem : Complex.polarCoord.symm (r, θ) ∈ Metric.ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hr0]
        exact hrR
      rw [smul_eq_mul, hh_apply _ hmem, ← ENNReal.ofReal_mul hr0.le]
      congr 3
      rw [Complex.polarCoord_symm_apply, circleMap]
      dsimp only
      congr 1
      rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [hl_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_const_mul]
    rw [hcave] at hnorm_le
    have hmul := mul_le_mul_of_nonneg_left hnorm_le (by positivity : 0 ≤ 2 * Real.pi * r)
    have hcancel : 2 * Real.pi * r *
        ((2 * Real.pi)⁻¹ * ∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖g (circleMap c r θ)‖) =
        r * ∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖g (circleMap c r θ)‖ := by
      field_simp [Real.pi_ne_zero]
    linarith
  have houter_le : ENNReal.ofReal (Real.pi * R ^ 2 * ‖g c‖) ≤ ∫⁻ w, h w := by
    rw [← hpolar]
    have hmono1 : ∫⁻ r in Set.Ioo 0 R, ENNReal.ofReal (2 * Real.pi * r * ‖g c‖) ≤
        ∫⁻ r in Set.Ioo 0 R,
          ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal r • h (Complex.polarCoord.symm (r, θ)) :=
      setLIntegral_mono_ae (by measurability) (.of_forall fun r hr ↦ hinner r hr)
    have hmono2 : ∫⁻ r in Set.Ioo 0 R,
          (∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal r • h (Complex.polarCoord.symm (r, θ))) ≤
        ∫⁻ r in Set.Ioi 0,
          ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal r • h (Complex.polarCoord.symm (r, θ)) :=
      lintegral_mono_set Set.Ioo_subset_Ioi_self
    have hlhs : ∫⁻ r in Set.Ioo 0 R, ENNReal.ofReal (2 * Real.pi * r * ‖g c‖) =
        ENNReal.ofReal (Real.pi * R ^ 2 * ‖g c‖) := by
      have hint_lin : IntegrableOn (fun r : ℝ ↦ 2 * Real.pi * r * ‖g c‖) (Set.Ioo 0 R) volume :=
        ((continuous_const.mul continuous_id).mul continuous_const
          |>.continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint_lin
        (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ by have := hr.1; positivity)]
      congr 1
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR.le]
      have hrew : (fun r : ℝ ↦ 2 * Real.pi * r * ‖g c‖) =
          fun r : ℝ ↦ (2 * Real.pi * ‖g c‖) * r ^ 1 := by
        funext r; ring
      rw [hrew, intervalIntegral.integral_const_mul, integral_pow 1]
      norm_num
      ring
    exact hlhs ▸ hmono1.trans hmono2
  let box : Set (ℝ × ℝ) := Set.Icc (c.re - R) (c.re + R) ×ˢ Set.Icc (c.im - R) (c.im + R)
  let G : ℝ × ℝ → ℝ := fun p ↦ ‖g ((p.1 : ℂ) + (p.2 : ℂ) * I)‖
  have hcont_G : ContinuousOn G box := by
    refine (hg.continuousOn.comp ?_ ?_).norm
    · fun_prop
    · intro p hp
      change (((p.1 : ℂ) + (p.2 : ℂ) * I).re ∈ Set.Icc (c.re - R) (c.re + R) ∧
        ((p.1 : ℂ) + (p.2 : ℂ) * I).im ∈ Set.Icc (c.im - R) (c.im + R))
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add]
      exact hp
  have hint_G : IntegrableOn G box volume :=
    hcont_G.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  let H' : ℂ → ℝ≥0∞ := Set.indicator Q (Set.piecewise Q (fun z ↦ ENNReal.ofReal ‖g z‖) 0)
  have hle_H' : ∀ w : ℂ, h w ≤ H' (c + w) := by
    intro w
    by_cases hw : w ∈ Metric.ball (0 : ℂ) R
    · have hcw_cb : c + w ∈ Metric.closedBall c R := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact (by simpa [Metric.mem_ball, dist_zero_right] using hw : ‖w‖ < R).le
      have hcw_Q : c + w ∈ Q := hcb_sub_Q hcw_cb
      rw [hh_apply w hw]
      dsimp only [H']
      rw [Set.indicator_of_mem hcw_Q, Set.piecewise_eq_of_mem _ _ _ hcw_Q]
    · simp [h, Set.indicator_of_notMem hw]
  have hmeas_H' : Measurable H' := by
    have hcQ : ContinuousOn (fun z ↦ ENNReal.ofReal ‖g z‖) Q :=
      ENNReal.continuous_ofReal.comp_continuousOn (hg.continuousOn.norm)
    exact (hcQ.measurable_piecewise continuousOn_const hQ_closed.measurableSet).indicator
      hQ_closed.measurableSet
  have htrans : ∫⁻ w, h w ≤ ∫⁻ z, H' z := by
    calc ∫⁻ w, h w ≤ ∫⁻ w, H' (c + w) := lintegral_mono hle_H'
      _ = ∫⁻ z, H' z :=
          (measurePreserving_add_left volume c).lintegral_comp_emb
            (measurableEmbedding_addLeft c) H'
  have hprod_H' : ∫⁻ z, H' z = ∫⁻ p in box, ENNReal.ofReal (G p) := by
    rw [← (Complex.volume_preserving_equiv_real_prod.symm).lintegral_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding H']
    rw [← lintegral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
    refine lintegral_congr fun p ↦ ?_
    have hsymm : (Complex.measurableEquivRealProd.symm p : ℂ) = (p.1 : ℂ) + (p.2 : ℂ) * I := by
      change Complex.equivRealProdCLM.symm p = _
      simp [Complex.equivRealProdCLM_symm_apply]
    have hmem_iff : (Complex.measurableEquivRealProd.symm p : ℂ) ∈ Q ↔ p ∈ box := by
      rw [hsymm]
      simp only [Q, box, Set.mem_ofPred_eq, Set.mem_prod, add_re, ofReal_re, mul_re, I_re, mul_zero,
        ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
    by_cases hp : p ∈ box
    · have hpQ : (Complex.measurableEquivRealProd.symm p : ℂ) ∈ Q := hmem_iff.mpr hp
      dsimp only [H']
      rw [Set.indicator_of_mem hpQ, Set.piecewise_eq_of_mem _ _ _ hpQ,
        Set.indicator_of_mem hp, hsymm]
    · have hpQ : (Complex.measurableEquivRealProd.symm p : ℂ) ∉ Q := mt hmem_iff.mp hp
      dsimp only [H']
      rw [Set.indicator_of_notMem hpQ, Set.indicator_of_notMem hp]
  have hbox_eq : ∫⁻ p in box, ENNReal.ofReal (G p) =
      ENNReal.ofReal (∫ x in Set.Icc (c.re - R) (c.re + R),
        ∫ y in Set.Icc (c.im - R) (c.im + R), G (x, y)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_G (.of_forall fun _ ↦ _root_.norm_nonneg _)]
    congr 1
    dsimp only [box]
    rw [Measure.volume_eq_prod]
    exact setIntegral_prod G (by rwa [← Measure.volume_eq_prod])
  have hfinal_ennreal : ENNReal.ofReal (Real.pi * R ^ 2 * ‖g c‖) ≤
      ENNReal.ofReal (∫ x in Set.Icc (c.re - R) (c.re + R),
        ∫ y in Set.Icc (c.im - R) (c.im + R), G (x, y)) :=
    houter_le.trans (htrans.trans (hprod_H'.trans hbox_eq).le)
  have hnonneg_rhs : 0 ≤ ∫ x in Set.Icc (c.re - R) (c.re + R),
      ∫ y in Set.Icc (c.im - R) (c.im + R), G (x, y) :=
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ _root_.norm_nonneg _
  exact (ENNReal.ofReal_le_ofReal_iff hnonneg_rhs).mp hfinal_ennreal

private lemma memLp_of_continuous_Icc (a b : ℝ) {r : ℝ} (_hr : 0 < r) {g : ℝ → ℝ}
    (hg : Continuous g) :
    MemLp g (ENNReal.ofReal r) (volume.restrict (Set.Icc a b)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C
    (ae_restrict_of_forall_mem measurableSet_Icc hC)

/-- **Interior pointwise bound in `H^p(ℂ_+)`**: for `f ∈ H^p(ℂ_+)` (`1 ≤ p < ∞`) and `z ∈ ℂ_+`,
`‖f z‖ ≤ (4 / π) * z.im ^ (-1 / p) * upperHalfPlaneHardyNorm p f`. -/
theorem InUpperHalfPlaneHardy.norm_le_const_mul_im_rpow {p : ℝ} {f : ℂ → ℂ}
    (hf : InUpperHalfPlaneHardy p f) {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    ‖f z‖ ≤ (4 / Real.pi) * z.im ^ (-1 / p) * upperHalfPlaneHardyNorm p f := by
  change 0 < z.im at hz
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hf.1
  let R : ℝ := z.im / 2
  have hR : 0 < R := half_pos hz
  have hbox_uhp : ∀ w : ℂ,
      w.re ∈ Set.Icc (z.re - R) (z.re + R) → w.im ∈ Set.Icc (z.im - R) (z.im + R) →
        w ∈ UpperHalfPlane.upperHalfPlaneSet := by
    intro w _ hwim
    change 0 < w.im
    dsimp only [R] at hwim
    linarith [hwim.1]
  have hQ_uhp : {w : ℂ | w.re ∈ Set.Icc (z.re - R) (z.re + R) ∧
      w.im ∈ Set.Icc (z.im - R) (z.im + R)} ⊆ UpperHalfPlane.upperHalfPlaneSet :=
    fun w hw ↦ hbox_uhp w hw.1 hw.2
  have harea := pi_mul_sq_mul_norm_le_iterated_integral hR (hf.differentiableOn.mono hQ_uhp)
  let I_x : Set ℝ := Set.Icc (z.re - R) (z.re + R)
  let I_y : Set ℝ := Set.Icc (z.im - R) (z.im + R)
  have hcont_G : ContinuousOn (fun q : ℝ × ℝ ↦ ‖f ((q.1 : ℂ) + (q.2 : ℂ) * I)‖)
      (I_x ×ˢ I_y) := by
    refine (hf.differentiableOn.continuousOn.comp (by fun_prop) fun q hq ↦ ?_).norm
    obtain ⟨hq1, hq2⟩ := Set.mem_prod.mp hq
    refine hbox_uhp _ ?_ ?_
    · simpa only [I_x, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero] using hq1
    · simpa only [I_y, add_im, ofReal_im, mul_im, ofReal_re, I_re, mul_zero, I_im, mul_one,
        zero_add, add_zero] using hq2
  have hint_prod : Integrable (fun q : ℝ × ℝ ↦ ‖f ((q.1 : ℂ) + (q.2 : ℂ) * I)‖)
      ((volume.restrict I_x).prod (volume.restrict I_y)) := by
    rw [Measure.prod_restrict]
    exact hcont_G.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hfubini : ∫ x in I_x, ∫ η in I_y, ‖f ((x : ℂ) + (η : ℂ) * I)‖ =
      ∫ η in I_y, ∫ x in I_x, ‖f ((x : ℂ) + (η : ℂ) * I)‖ :=
    integral_integral_swap hint_prod
  have hslice_bound : ∀ η ∈ I_y,
      ∫ x in I_x, ‖f ((x : ℂ) + (η : ℂ) * I)‖ ≤
        z.im ^ (1 - 1 / p) * upperHalfPlaneHardyNorm p f := by
    intro η hη
    have hη_pos : 0 < η := by
      dsimp only [I_y, R] at hη
      linarith [hη.1]
    have hcont_x : Continuous (fun x : ℝ ↦ ‖f ((x : ℂ) + (η : ℂ) * I)‖) := by
      refine (hf.differentiableOn.continuousOn.comp_continuous (by fun_prop) fun x ↦ ?_).norm
      change 0 < ((x : ℂ) + (η : ℂ) * I).im
      simp [hη_pos]
    rcases eq_or_lt_of_le hf.1 with rfl | hp1
    · simp only [div_self one_ne_zero, sub_self, Real.rpow_zero, one_mul]
      have hmono1 : ∫ x in I_x, ‖f ((x : ℂ) + (η : ℂ) * I)‖ ≤
          ∫ x : ℝ, ‖f ((x : ℂ) + (η : ℂ) * I)‖ ^ (1 : ℝ) := by
        have hrew : (fun x : ℝ ↦ ‖f ((x : ℂ) + (η : ℂ) * I)‖) =
            fun x : ℝ ↦ ‖f ((x : ℂ) + (η : ℂ) * I)‖ ^ (1 : ℝ) := by
          ext x; rw [Real.rpow_one]
        rw [hrew]
        exact setIntegral_le_integral (hf.integrable_slice hη_pos)
          (.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) _)
      have hnorm1 : (∫ x : ℝ, ‖f ((x : ℂ) + (η : ℂ) * I)‖ ^ (1 : ℝ)) =
          (∫ x : ℝ, ‖f ((x : ℂ) + (η : ℂ) * I)‖ ^ (1 : ℝ)) ^ ((1 : ℝ) / 1) := by
        rw [div_self one_ne_zero, Real.rpow_one]
      exact hmono1.trans (hnorm1 ▸ hf.slice_rpow_le_norm hη_pos)
    · let q : ℝ := p / (p - 1)
      have hconj : Real.HolderConjugate p q :=
        Real.holderConjugate_iff.mpr
          ⟨hp1, by dsimp [q]; field_simp [(sub_pos.mpr hp1).ne']; ring⟩
      have hq0 : 0 < q := hconj.symm.pos
      have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
        (μ := volume.restrict (Set.Icc (z.re - R) (z.re + R))) hconj.symm
        (ae_of_all _ fun _ ↦ zero_le_one) (ae_of_all _ fun _ ↦ _root_.norm_nonneg _)
        (memLp_of_continuous_Icc (z.re - R) (z.re + R) hq0 continuous_const)
        (memLp_of_continuous_Icc (z.re - R) (z.re + R) hp0 hcont_x)
      simp only [one_mul, Real.one_rpow] at hholder
      have hlen : ∫ _ in I_x, (1 : ℝ) = z.im := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (by linarith)]
        dsimp only [R]
        ring
      rw [hlen] at hholder
      have hsub_le : ∫ x in I_x, ‖f ((x : ℂ) + (η : ℂ) * I)‖ ^ p ≤
          ∫ x : ℝ, ‖f ((x : ℂ) + (η : ℂ) * I)‖ ^ p :=
        setIntegral_le_integral (hf.integrable_slice hη_pos)
          (.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) _)
      have hnonneg_sub : 0 ≤ ∫ x in I_x, ‖f ((x : ℂ) + (η : ℂ) * I)‖ ^ p :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) _
      have hrpow_le : (∫ x in I_x, ‖f ((x : ℂ) + (η : ℂ) * I)‖ ^ p) ^ (1 / p) ≤
          upperHalfPlaneHardyNorm p f :=
        (Real.rpow_le_rpow hnonneg_sub hsub_le (by positivity)).trans
          (hf.slice_rpow_le_norm hη_pos)
      have hq_exp : 1 / q = 1 - 1 / p := by
        rw [one_div, one_div]
        exact eq_sub_of_add_eq' hconj.inv_add_inv_eq_one
      rw [hq_exp] at hholder
      exact hholder.trans (mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg hz.le _))
  have houter_le : ∫ η in I_y, ∫ x in I_x, ‖f ((x : ℂ) + (η : ℂ) * I)‖ ≤
      z.im * (z.im ^ (1 - 1 / p) * upperHalfPlaneHardyNorm p f) := by
    calc
      ∫ η in I_y, ∫ x in I_x, ‖f ((x : ℂ) + (η : ℂ) * I)‖
        ≤ ∫ _ in I_y, (z.im ^ (1 - 1 / p) * upperHalfPlaneHardyNorm p f) :=
          setIntegral_mono_on hint_prod.integral_prod_right
            (integrableOn_const (hs := measure_Icc_lt_top.ne))
            measurableSet_Icc hslice_bound
      _ = z.im * (z.im ^ (1 - 1 / p) * upperHalfPlaneHardyNorm p f) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
          dsimp only [R]
          ring
  rw [hfubini] at harea
  have htot := harea.trans houter_le
  have hR_eq : Real.pi * R ^ 2 = (Real.pi / 4) * z.im ^ 2 := by
    dsimp only [R]; ring
  rw [hR_eq] at htot
  have hden : 0 < (Real.pi / 4) * z.im ^ 2 := by positivity [Real.pi_pos]
  rw [← le_div_iff₀' hden] at htot
  have hrpow_id : z.im * z.im ^ (1 - 1 / p) / z.im ^ 2 = z.im ^ (-1 / p) := by
    calc
      z.im * z.im ^ (1 - 1 / p) / z.im ^ 2
        = (z.im ^ (1 : ℝ) * z.im ^ (1 - 1 / p)) * (z.im ^ (2 : ℝ))⁻¹ := by
          rw [Real.rpow_one, Real.rpow_two, div_eq_mul_inv]
      _ = z.im ^ (1 + (1 - 1 / p)) * z.im ^ (-(2 : ℝ)) := by
          rw [← Real.rpow_add hz, ← Real.rpow_neg hz.le]
      _ = z.im ^ (1 + (1 - 1 / p) + -(2 : ℝ)) := by
          rw [← Real.rpow_add hz]
      _ = z.im ^ (-1 / p) := by congr 1; ring
  calc
    ‖f z‖ ≤ z.im * (z.im ^ (1 - 1 / p) * upperHalfPlaneHardyNorm p f) /
        ((Real.pi / 4) * z.im ^ 2) := htot
    _ = (4 / Real.pi) * (z.im * z.im ^ (1 - 1 / p) / z.im ^ 2) *
        upperHalfPlaneHardyNorm p f := by
      field_simp [Real.pi_ne_zero, hz.ne']
    _ = (4 / Real.pi) * z.im ^ (-1 / p) * upperHalfPlaneHardyNorm p f := by
      rw [hrpow_id]

/-- **Interior first-derivative bound in `H^p(ℂ_+)`**: for `f ∈ H^p(ℂ_+)` (`1 ≤ p < ∞`) and
`z ∈ ℂ_+`, `‖deriv f z‖ ≤ (16 / π) * 2 ^ (1 / p) * z.im ^ (-1 - 1 / p) *
upperHalfPlaneHardyNorm p f`. -/
theorem InUpperHalfPlaneHardy.norm_deriv_le_const_mul_im_rpow {p : ℝ} {f : ℂ → ℂ}
    (hf : InUpperHalfPlaneHardy p f) {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    ‖deriv f z‖ ≤
      (16 / Real.pi) * (2 : ℝ) ^ (1 / p) * z.im ^ (-1 - 1 / p) * upperHalfPlaneHardyNorm p f := by
  change 0 < z.im at hz
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hf.1
  let R : ℝ := z.im / 4
  have hR : 0 < R := by dsimp [R]; positivity
  have hcb_uhp : Metric.closedBall z R ⊆ UpperHalfPlane.upperHalfPlaneSet := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    change 0 < w.im
    have him : z.im - w.im ≤ R :=
      ((le_abs_self _).trans (Complex.abs_im_le_norm (z - w))).trans
        (by simpa [norm_sub_rev] using hw)
    dsimp only [R] at him ⊢
    linarith
  have hd : DiffContOnCl ℂ f (Metric.ball z R) :=
    ((hf.differentiableOn.mono hcb_uhp).mono closure_ball_subset_closedBall).diffContOnCl
  let C : ℝ := (4 / Real.pi) * (2 : ℝ) ^ (1 / p) * z.im ^ (-1 / p) * upperHalfPlaneHardyNorm p f
  have hC : ∀ w ∈ Metric.sphere z R, ‖f w‖ ≤ C := by
    intro w hw
    have hw_cb : w ∈ Metric.closedBall z R := Metric.sphere_subset_closedBall hw
    have hw_uhp : w ∈ UpperHalfPlane.upperHalfPlaneSet := hcb_uhp hw_cb
    rw [Metric.mem_sphere, dist_eq_norm] at hw
    have him : z.im - w.im ≤ R :=
      ((le_abs_self _).trans (Complex.abs_im_le_norm (z - w))).trans
        (by simpa [norm_sub_rev] using hw.le)
    have hw_im_ge : z.im / 2 ≤ w.im := by
      dsimp only [R] at him
      linarith
    have hexp_nonpos : -1 / p ≤ 0 := by
      rw [neg_div]
      exact neg_nonpos.mpr (by positivity)
    have hw_rpow : w.im ^ (-1 / p) ≤ (z.im / 2) ^ (-1 / p) :=
      Real.rpow_le_rpow_of_nonpos (half_pos hz) hw_im_ge hexp_nonpos
    have hhalf_rpow : (z.im / 2) ^ (-1 / p) = (2 : ℝ) ^ (1 / p) * z.im ^ (-1 / p) := by
      have h1 : z.im / 2 = z.im * (2 : ℝ)⁻¹ := div_eq_mul_inv z.im 2
      rw [h1, Real.mul_rpow hz.le (by positivity), Real.inv_rpow zero_le_two,
        ← Real.rpow_neg zero_le_two, neg_div, neg_neg, mul_comm]
    calc
      ‖f w‖ ≤ (4 / Real.pi) * w.im ^ (-1 / p) * upperHalfPlaneHardyNorm p f :=
        hf.norm_le_const_mul_im_rpow hw_uhp
      _ ≤ (4 / Real.pi) * ((z.im / 2) ^ (-1 / p)) * upperHalfPlaneHardyNorm p f := by
        gcongr
        exact hf.norm_nonneg
      _ = C := by
        dsimp only [C]
        rw [hhalf_rpow]
        ring
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hd hC
  refine hcauchy.trans_eq ?_
  have hrpow_id : z.im ^ (-1 / p) / R = 4 * z.im ^ (-1 - 1 / p) := by
    dsimp only [R]
    calc
      z.im ^ (-1 / p) / (z.im / 4) = 4 * (z.im ^ (-1 / p) * (z.im ^ (1 : ℝ))⁻¹) := by
        rw [Real.rpow_one]
        field_simp [hz.ne']
      _ = 4 * (z.im ^ (-1 / p) * z.im ^ (-(1 : ℝ))) := by
        rw [← Real.rpow_neg hz.le]
      _ = 4 * z.im ^ (-1 / p + -(1 : ℝ)) := by
        rw [← Real.rpow_add hz]
      _ = 4 * z.im ^ (-1 - 1 / p) := by congr 2; ring
  dsimp only [C]
  calc
    (4 / Real.pi) * (2 : ℝ) ^ (1 / p) * z.im ^ (-1 / p) * upperHalfPlaneHardyNorm p f / R
      = (4 / Real.pi) * (2 : ℝ) ^ (1 / p) * (z.im ^ (-1 / p) / R) *
          upperHalfPlaneHardyNorm p f := by ring
    _ = (16 / Real.pi) * (2 : ℝ) ^ (1 / p) * z.im ^ (-1 - 1 / p) *
          upperHalfPlaneHardyNorm p f := by
      rw [hrpow_id]
      ring

/-! ### Rational Pole Membership and Boundary `L^p(ℝ)` Norm -/

private lemma integrable_one_div_sq_add_one_rpow_real {s : ℝ} (hs : 1 / 2 < s) :
    Integrable (fun x : ℝ ↦ 1 / (x ^ 2 + 1) ^ s) volume := by
  let g : ℝ → ℝ := fun u ↦ u ^ (s - 1 / 2 - 1) * (1 - u) ^ ((1 / 2 : ℝ) - 1)
  let gc : ℝ → ℂ := fun u ↦
    (u : ℂ) ^ (((s - 1 / 2 : ℝ) : ℂ) - 1) * (1 - (u : ℂ)) ^ (((1 / 2 : ℝ) : ℂ) - 1)
  have hc_int : IntervalIntegrable gc volume 0 1 :=
    Complex.betaIntegral_convergent (by simpa using (show 0 < s - 1 / 2 by linarith))
      (by simp)
  have hc_Ioo : IntegrableOn gc (Set.Ioo 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hc_int
  have hcongr : ∀ u ∈ Set.Ioo (0 : ℝ) 1, gc u = ((g u : ℝ) : ℂ) := by
    intro u hu
    dsimp [gc, g]
    have ha' : (((s - 1 / 2 : ℝ) : ℂ) - 1) = (((s - 1 / 2 - 1 : ℝ) : ℂ)) := by push_cast; ring
    have hb' : (((1 / 2 : ℝ) : ℂ) - 1) = ((((1 / 2 : ℝ) - 1 : ℝ) : ℂ)) := by push_cast; ring
    have h1u : (1 - (u : ℂ)) = (((1 - u : ℝ) : ℂ)) := by push_cast; ring
    rw [ha', hb', h1u, ← Complex.ofReal_cpow hu.1.le,
      ← Complex.ofReal_cpow (sub_nonneg.mpr hu.2.le), ← Complex.ofReal_mul]
  have hg_int : IntegrableOn g (Set.Ioo 0 1) volume := by
    have hre : IntegrableOn (fun u ↦ (gc u).re) (Set.Ioo 0 1) volume :=
      Complex.reCLM.integrable_comp hc_Ioo
    refine hre.congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [hcongr u hu, Complex.ofReal_re]
  let φ : ℝ → ℝ := fun x ↦ (x ^ 2 + 1)⁻¹
  let φ' : ℝ → ℝ := fun x ↦ -2 * x / (x ^ 2 + 1) ^ 2
  have hφ_anti : AntitoneOn φ (Set.Ioi 0) := by
    intro x hx y hy hxy
    dsimp [φ]
    exact inv_anti₀ (by positivity) (by nlinarith [Set.mem_Ioi.mp hx, Set.mem_Ioi.mp hy])
  have hφ_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (φ' x) (Set.Ioi 0) x := by
    intro x _
    have hd : HasDerivAt (fun t : ℝ ↦ (t ^ 2 + 1)⁻¹) (-(2 * x ^ 1) / (x ^ 2 + 1) ^ 2) x :=
      ((hasDerivAt_pow 2 x).add_const 1).inv (by positivity)
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    ring
  have hφ_image : φ '' Set.Ioi 0 = Set.Ioo 0 1 := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨inv_pos.mpr (by positivity), inv_lt_one_of_one_lt₀ (by nlinarith)⟩
    · rintro ⟨hu0, hu1⟩
      refine ⟨Real.sqrt ((1 - u) / u), Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hu1) hu0), ?_⟩
      dsimp [φ]
      rw [Real.sq_sqrt (div_nonneg (sub_pos.mpr hu1).le hu0.le)]
      field_simp [hu0.ne']
      ring
  have hcov := integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn
    measurableSet_Ioi hφ_deriv hφ_anti g
  rw [hφ_image] at hcov
  have hIoi : IntegrableOn (fun x : ℝ ↦ 1 / (x ^ 2 + 1) ^ s) (Set.Ioi 0) volume := by
    have hmul : IntegrableOn (fun x : ℝ ↦ (2 : ℝ)⁻¹ * ((-φ' x) • g (φ x)))
        (Set.Ioi 0) volume :=
      (hcov.mp hg_int).const_mul _
    refine hmul.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    rw [Set.mem_Ioi] at hx
    have hden : 0 < x ^ 2 + 1 := by positivity
    dsimp [φ', g, φ, smul_eq_mul]
    have h1sub : 1 - (x ^ 2 + 1)⁻¹ = x ^ 2 / (x ^ 2 + 1) := by
      field_simp [hden.ne']
      ring
    have hx2 : (x ^ 2) ^ ((1 / 2 : ℝ) - 1) = x ^ (-1 : ℝ) := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le]
      congr 1
      ring
    rw [h1sub, Real.inv_rpow hden.le, ← Real.rpow_neg hden.le,
      Real.div_rpow (sq_nonneg x) hden.le, hx2]
    have h1 : x * x ^ (-1 : ℝ) = 1 := by
      conv_lhs =>
        lhs
        rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
    have h2 : (x ^ 2 + 1) ^ (-(s - 1 / 2 - 1)) / (x ^ 2 + 1) ^ ((1 / 2 : ℝ) - 1) =
        (x ^ 2 + 1) ^ (2 - s) := by
      rw [← Real.rpow_sub hden]
      congr 1
      ring
    have h3 : (x ^ 2 + 1) ^ (2 - s) / (x ^ 2 + 1) ^ 2 = 1 / (x ^ 2 + 1) ^ s := by
      rw [← Real.rpow_natCast (x ^ 2 + 1) 2, ← Real.rpow_sub hden, one_div,
        ← Real.rpow_neg hden.le]
      congr 1
      ring
    calc
      (2 : ℝ)⁻¹ * (-(-2 * x / (x ^ 2 + 1) ^ 2) *
          ((x ^ 2 + 1) ^ (-(s - 1 / 2 - 1)) * (x ^ (-1 : ℝ) / (x ^ 2 + 1) ^ ((1 / 2 : ℝ) - 1))))
        = (x * x ^ (-1 : ℝ)) *
            (((x ^ 2 + 1) ^ (-(s - 1 / 2 - 1)) / (x ^ 2 + 1) ^ ((1 / 2 : ℝ) - 1)) /
              (x ^ 2 + 1) ^ 2) := by ring
      _ = 1 / (x ^ 2 + 1) ^ s := by rw [h1, h2, h3, one_mul]
  have hIic : IntegrableOn (fun x : ℝ ↦ 1 / (x ^ 2 + 1) ^ s) (Set.Iic 0) volume := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding (fun x : ℝ ↦ -x) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    have hpre : ((fun x : ℝ ↦ -x) ⁻¹' Set.Iic 0) = Set.Ici 0 := by
      ext x; simp
    rw [hpre]
    refine (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hIoi).congr_fun (fun _ _ ↦ ?_)
      measurableSet_Ici
    dsimp only [Function.comp_def]
    ring_nf
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨hIic, hIoi⟩

/-- A simple pole `z ↦ (z - w)⁻¹` with `w.im < 0` belongs to `H^p(ℂ_+)` for all `1 < p`. -/
theorem inUpperHalfPlaneHardy_inv_sub {p : ℝ} (hp : 1 < p) {w : ℂ} (hw : w.im < 0) :
    InUpperHalfPlaneHardy p (fun z : ℂ ↦ (z - w)⁻¹) := by
  have hp0 : 0 < p := by linarith
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ (z - w)⁻¹) UpperHalfPlane.upperHalfPlaneSet := by
    intro z hz
    change 0 < z.im at hz
    have hne : z - w ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp only [sub_im, zero_im] at him
      linarith
    exact ((differentiableAt_id.sub (differentiableAt_const w)).inv hne).differentiableWithinAt
  let b : ℝ := -w.im
  have hb : 0 < b := neg_pos.mpr hw
  let c : ℝ := min 1 (b ^ 2)
  have hc : 0 < c := lt_min zero_lt_one (sq_pos_of_pos hb)
  let C : ℝ := c ^ (-p / 2)
  have hbase : Integrable (fun x : ℝ ↦ C * (1 / ((x - w.re) ^ 2 + 1) ^ (p / 2))) volume :=
    ((integrable_one_div_sq_add_one_rpow_real (by linarith)).comp_sub_right w.re).const_mul C
  let M : ℝ := ∫ x : ℝ, C * (1 / ((x - w.re) ^ 2 + 1) ^ (p / 2))
  have hM : 0 ≤ M := integral_nonneg fun _ ↦ by positivity
  refine ⟨hp.le, hdiff, M, hM, fun y hy ↦ ?_⟩
  have hcont : Continuous (fun x : ℝ ↦ ‖((x : ℂ) + (y : ℂ) * I - w)⁻¹‖ ^ p) := by
    have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I - w ≠ 0 := fun x h0 ↦ by
      have him := congrArg Complex.im h0
      simp at him
      linarith
    exact ((by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * I - w).inv₀
      hne).norm.rpow_const fun _ ↦ Or.inr hp0.le
  have hdom : ∀ x : ℝ, ‖((x : ℂ) + (y : ℂ) * I - w)⁻¹‖ ^ p ≤
      C * (1 / ((x - w.re) ^ 2 + 1) ^ (p / 2)) := by
    intro x
    have hnormSq : ‖(x : ℂ) + (y : ℂ) * I - w‖ ^ 2 = (x - w.re) ^ 2 + (y + b) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp [b]
      simp
      ring
    have hlow : c * ((x - w.re) ^ 2 + 1) ≤ ‖(x : ℂ) + (y : ℂ) * I - w‖ ^ 2 := by
      rw [hnormSq]
      have h1 : c * (x - w.re) ^ 2 ≤ 1 * (x - w.re) ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      have h2 : c * 1 ≤ b ^ 2 := by
        rw [mul_one]
        exact min_le_right _ _
      have hb2 : b ^ 2 ≤ (y + b) ^ 2 := by nlinarith
      linarith
    have hpos_lhs : 0 < c * ((x - w.re) ^ 2 + 1) := by positivity
    rw [norm_inv, Real.inv_rpow (_root_.norm_nonneg _), one_div]
    have hnorm_p : ‖(x : ℂ) + (y : ℂ) * I - w‖ ^ p =
        (‖(x : ℂ) + (y : ℂ) * I - w‖ ^ 2) ^ (p / 2) := by
      rw [← Real.rpow_natCast ‖_‖ 2, ← Real.rpow_mul (_root_.norm_nonneg _)]
      congr 1
      ring
    rw [hnorm_p]
    have hinv_le : ((‖(x : ℂ) + (y : ℂ) * I - w‖ ^ 2) ^ (p / 2))⁻¹ ≤
        ((c * ((x - w.re) ^ 2 + 1)) ^ (p / 2))⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos hpos_lhs _)
        (Real.rpow_le_rpow hpos_lhs.le hlow (by positivity))
    refine hinv_le.trans_eq ?_
    rw [Real.mul_rpow hc.le (by positivity), mul_inv, ← Real.rpow_neg hc.le]
    dsimp [C]
    ring_nf
  have hint : Integrable (fun x : ℝ ↦ ‖((x : ℂ) + (y : ℂ) * I - w)⁻¹‖ ^ p) volume := by
    refine hbase.mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) _)]
    exact hdom x
  exact ⟨hint, integral_mono hint hbase hdom⟩

/-- A double pole `z ↦ ((z - w) ^ 2)⁻¹` with `w.im < 0` belongs to `H^p(ℂ_+)` for all `1 ≤ p`. -/
theorem inUpperHalfPlaneHardy_inv_sub_sq {p : ℝ} (hp : 1 ≤ p) {w : ℂ} (hw : w.im < 0) :
    InUpperHalfPlaneHardy p (fun z : ℂ ↦ ((z - w) ^ 2)⁻¹) := by
  have hp0 : 0 < p := by linarith
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ ((z - w) ^ 2)⁻¹)
      UpperHalfPlane.upperHalfPlaneSet := by
    intro z hz
    change 0 < z.im at hz
    have hne : (z - w) ^ 2 ≠ 0 := by
      intro h0
      have him := congrArg Complex.im (mul_self_eq_zero.mp (by simpa [sq] using h0))
      simp only [sub_im, zero_im] at him
      linarith
    exact (((differentiableAt_id.sub (differentiableAt_const w)).pow 2).inv
      hne).differentiableWithinAt
  let b : ℝ := -w.im
  have hb : 0 < b := neg_pos.mpr hw
  let c : ℝ := min 1 (b ^ 2)
  have hc : 0 < c := lt_min zero_lt_one (sq_pos_of_pos hb)
  let C : ℝ := c ^ (-p)
  have hbase : Integrable (fun x : ℝ ↦ C * (1 / ((x - w.re) ^ 2 + 1) ^ p)) volume :=
    ((integrable_one_div_sq_add_one_rpow_real (by linarith)).comp_sub_right w.re).const_mul C
  let M : ℝ := ∫ x : ℝ, C * (1 / ((x - w.re) ^ 2 + 1) ^ p)
  have hM : 0 ≤ M := integral_nonneg fun _ ↦ by positivity
  refine ⟨hp, hdiff, M, hM, fun y hy ↦ ?_⟩
  have hcont : Continuous (fun x : ℝ ↦ ‖(((x : ℂ) + (y : ℂ) * I - w) ^ 2)⁻¹‖ ^ p) := by
    have hne : ∀ x : ℝ, ((x : ℂ) + (y : ℂ) * I - w) ^ 2 ≠ 0 := fun x h0 ↦ by
      have him := congrArg Complex.im (mul_self_eq_zero.mp (by simpa [sq] using h0))
      simp at him
      linarith
    exact (((by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * I - w).pow 2).inv₀
      hne).norm.rpow_const fun _ ↦ Or.inr hp0.le
  have hdom : ∀ x : ℝ, ‖(((x : ℂ) + (y : ℂ) * I - w) ^ 2)⁻¹‖ ^ p ≤
      C * (1 / ((x - w.re) ^ 2 + 1) ^ p) := by
    intro x
    have hnormSq : ‖(x : ℂ) + (y : ℂ) * I - w‖ ^ 2 = (x - w.re) ^ 2 + (y + b) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp [b]
      simp
      ring
    have hlow : c * ((x - w.re) ^ 2 + 1) ≤ ‖(x : ℂ) + (y : ℂ) * I - w‖ ^ 2 := by
      rw [hnormSq]
      have h1 : c * (x - w.re) ^ 2 ≤ 1 * (x - w.re) ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      have h2 : c * 1 ≤ b ^ 2 := by
        rw [mul_one]
        exact min_le_right _ _
      have hb2 : b ^ 2 ≤ (y + b) ^ 2 := by nlinarith
      linarith
    have hpos_lhs : 0 < c * ((x - w.re) ^ 2 + 1) := by positivity
    rw [norm_inv, norm_pow, Real.inv_rpow (sq_nonneg _), one_div]
    have hinv_le : ((‖(x : ℂ) + (y : ℂ) * I - w‖ ^ 2) ^ p)⁻¹ ≤
        ((c * ((x - w.re) ^ 2 + 1)) ^ p)⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos hpos_lhs _)
        (Real.rpow_le_rpow hpos_lhs.le hlow hp0.le)
    refine hinv_le.trans_eq ?_
    rw [Real.mul_rpow hc.le (by positivity), mul_inv, ← Real.rpow_neg hc.le]
  have hint : Integrable (fun x : ℝ ↦ ‖(((x : ℂ) + (y : ℂ) * I - w) ^ 2)⁻¹‖ ^ p) volume := by
    refine hbase.mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) _)]
    exact hdom x
  exact ⟨hint, integral_mono hint hbase hdom⟩

/-- A rational function `z ↦ (a * z + d) / (z - w) ^ 2` with `w.im < 0` belongs to `H^p(ℂ_+)` for
all `1 < p`. -/
theorem inUpperHalfPlaneHardy_linear_div_sub_sq {p : ℝ} (hp : 1 < p) (a d : ℂ) {w : ℂ}
    (hw : w.im < 0) :
    InUpperHalfPlaneHardy p (fun z : ℂ ↦ (a * z + d) / (z - w) ^ 2) := by
  have h1 := (inUpperHalfPlaneHardy_inv_sub hp hw).smul a
  have h2 := (inUpperHalfPlaneHardy_inv_sub_sq hp.le hw).smul (a * w + d)
  refine (h1.add h2).congr fun z hz ↦ ?_
  change 0 < z.im at hz
  have hne : z - w ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [sub_im, zero_im] at him
    linarith
  field_simp [hne]
  ring

/-- **Boundary lower bound via dominated convergence**: if `f ∈ H^p(ℂ_+)` extends continuously to
`{z : ℂ | 0 ≤ z.im}` and is uniformly dominated on horizontal strips `0 < y < δ` by an integrable
function `g : ℝ → ℝ`, then `∫ x : ℝ, ‖f x‖ ^ p ≤ upperHalfPlaneHardyNormPow p f`. -/
theorem integral_boundary_le_upperHalfPlaneHardyNormPow {p : ℝ} {f : ℂ → ℂ}
    (hf : InUpperHalfPlaneHardy p f) (hcont : ContinuousOn f {z : ℂ | 0 ≤ z.im})
    {g : ℝ → ℝ} (hg_int : Integrable g volume) {δ : ℝ} (hδ : 0 < δ)
    (hdom : ∀ y : ℝ, 0 < y → y < δ → ∀ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ ^ p ≤ g x) :
    (∫ x : ℝ, ‖f (x : ℂ)‖ ^ p) ≤ upperHalfPlaneHardyNormPow p f := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hf.1
  have htend : Tendsto (fun y : ℝ ↦ ∫ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ ^ p)
      (𝓝[>] 0) (𝓝 (∫ x : ℝ, ‖f (x : ℂ)‖ ^ p)) := by
    refine tendsto_integral_filter_of_dominated_convergence g ?_ ?_ hg_int ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hf.integrable_slice hy).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hδ] with y hy0 hyδ
      refine .of_forall fun x ↦ ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) _)]
      exact hdom y hy0 hyδ.2 x
    · refine .of_forall fun x ↦ ?_
      have hmem : (x : ℂ) ∈ {z : ℂ | 0 ≤ z.im} := by simp
      have h1 : Tendsto (fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * I) (𝓝[>] 0)
          (𝓝[(({z : ℂ | 0 ≤ z.im}))] (x : ℂ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hc : Continuous (fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * I) := by fun_prop
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with y hy
          simp [(Set.mem_Ioi.mp hy).le]
      have h3 := (hcont.continuousWithinAt hmem).tendsto.comp h1
      simpa using (h3.norm).rpow_const (Or.inr hp0.le)
  exact le_of_tendsto htend
    (eventually_mem_nhdsWithin.mono fun y hy ↦ hf.slice_integral_le_normPow hy)

/-- **Exact boundary `L^p(ℝ)` norm identity**: when horizontal slice norms increase monotonically
as `y → 0⁺` toward an integrable boundary function `x ↦ ‖f x‖ ^ p`, the `H^p(ℂ_+)` norm power
equals `∫ x : ℝ, ‖f x‖ ^ p`. -/
theorem upperHalfPlaneHardyNormPow_eq_integral_boundary {p : ℝ} {f : ℂ → ℂ}
    (hf : InUpperHalfPlaneHardy p f) (hcont : ContinuousOn f {z : ℂ | 0 ≤ z.im})
    {g : ℝ → ℝ} (hg_int : Integrable g volume)
    (hanti : ∀ y : ℝ, 0 < y → ∀ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖ ^ p ≤ ‖f (x : ℂ)‖ ^ p)
    (hg_dom : ∀ x : ℝ, ‖f (x : ℂ)‖ ^ p ≤ g x) :
    upperHalfPlaneHardyNormPow p f = ∫ x : ℝ, ‖f (x : ℂ)‖ ^ p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hf.1
  have hlow : (∫ x : ℝ, ‖f (x : ℂ)‖ ^ p) ≤ upperHalfPlaneHardyNormPow p f :=
    integral_boundary_le_upperHalfPlaneHardyNormPow hf hcont hg_int zero_lt_one
      fun y hy _ x ↦ (hanti y hy x).trans (hg_dom x)
  have hbd_cont : Continuous (fun x : ℝ ↦ ‖f (x : ℂ)‖ ^ p) := by
    have hline : ∀ x : ℝ, (x : ℂ) ∈ {z : ℂ | 0 ≤ z.im} := fun x ↦ by simp
    exact ((hcont.comp_continuous continuous_ofReal hline).norm).rpow_const
      fun _ ↦ Or.inr hp0.le
  have hbd_int : Integrable (fun x : ℝ ↦ ‖f (x : ℂ)‖ ^ p) volume := by
    refine hg_int.mono' hbd_cont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) _)]
    exact hg_dom x
  have hhigh : upperHalfPlaneHardyNormPow p f ≤ ∫ x : ℝ, ‖f (x : ℂ)‖ ^ p := by
    refine hf.normPow_le_of_slice_le
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) _) fun y hy ↦ ?_
    exact integral_mono (hf.integrable_slice hy) hbd_int (hanti y hy)
  exact le_antisymm hhigh hlow

end Complex
