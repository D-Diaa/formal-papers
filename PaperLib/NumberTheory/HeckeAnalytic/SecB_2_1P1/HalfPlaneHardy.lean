module

public import PaperLib.Analysis.Complex.HalfPlaneHardy.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Complex.HardySpace.HalfPlane
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Sets.Opens
import TauCeti.Analysis.Complex.HolomorphicFunctions.Lp.Estimates
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.Convolution.Jensen

/-!
# Left Half-Plane Hardy Spaces `H^p(ℂ_{<a})`, Strip Cauchy Formula, and Poisson Representation

This module develops Hardy spaces `H^p` on open left half-planes `{s : ℂ | s.re < a}` for all
exponents `p > 0`, together with the vertical-strip Cauchy integral formula, half-plane Cauchy
and Poisson integral representations, vertical `L^p` slice monotonicity for `p ≥ 1`, and
concrete rational witnesses showing sharpness at `p = 1`.

## Main declarations

* Domains: `Complex.leftHalfPlane`, `Complex.rightHalfPlane`, `Complex.closedVerticalStrip`,
  openness, closedness, and convexity (`Complex.convex_leftHalfPlane`).
* Left half-plane Hardy `ℝ≥0∞`-norm and class: `Complex.leftHalfPlaneHardyENorm`,
  `Complex.IsInLeftHalfPlaneHardy`, `Complex.eLpNorm_vertical_le_leftHalfPlaneHardyENorm`.
* Banach / linear Hardy space: `Complex.LeftHalfPlaneHardySpace`,
  `Complex.LeftHalfPlaneHardySpace.mkOfDifferentiableOn`, algebraic instances (`AddCommGroup`,
  `Module ℂ`, `Module ℝ`, `IsScalarTower ℝ ℂ`), interior pointwise estimate
  `Complex.LeftHalfPlaneHardySpace.norm_apply_le`, and `NormedAddCommGroup`, `NormedSpace ℂ`,
  `NormedSpace ℝ`, `CompleteSpace` for `[Fact (1 ≤ p)]`.
* Strip Cauchy integral formula (`1 ≤ p`): `Complex.integrable_div_sub_vertical`,
  `Complex.integral_cauchy_verticalStrip_eq_of_mem`,
  `Complex.integral_cauchy_verticalStrip_eq_zero_of_notMem`.
* Interior half-plane Cauchy, Poisson, and monotonicity theorems (`1 ≤ p`):
  `Complex.LeftHalfPlaneHardySpace.integrable_div_sub_vertical`,
  `Complex.LeftHalfPlaneHardySpace.cauchy_integral_of_lt_of_re_lt`,
  `Complex.LeftHalfPlaneHardySpace.cauchy_integral_of_lt_of_re_gt`,
  `Complex.LeftHalfPlaneHardySpace.eq_integral_poissonKernelRight_of_lt`,
  `Complex.LeftHalfPlaneHardySpace.eLpNorm_vertical_mono`.
* Non-vacuity and sharpness witnesses: `Complex.isInLeftHalfPlaneHardy_inv_sub_sq`,
  `Complex.isInLeftHalfPlaneHardy_inv_sub`, `Complex.not_isInLeftHalfPlaneHardy_const_one`.

## Source correspondence

Standalone reusable infrastructure for left half-plane Hardy spaces `H^p(ℂ_{<a})`, vertical-strip
Cauchy integration, Poisson kernel representation, and vertical slice `L^p` monotonicity.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Convolution ENNReal Interval

namespace Complex

/-! ### Part 1: Half-Plane and Strip Domains -/

section Domains

/-- The open left half-plane `{s : ℂ | s.re < a}`. -/
@[expose]
def leftHalfPlane (a : ℝ) : Set ℂ := {s : ℂ | s.re < a}

/-- The open right half-plane `{s : ℂ | a < s.re}`. -/
@[expose]
def rightHalfPlane (a : ℝ) : Set ℂ := {s : ℂ | a < s.re}

/-- The closed vertical strip `{s : ℂ | a ≤ s.re ∧ s.re ≤ b}`. -/
@[expose]
def closedVerticalStrip (a b : ℝ) : Set ℂ := {s : ℂ | a ≤ s.re ∧ s.re ≤ b}

/-- Definitional formula for `Complex.leftHalfPlane`. -/
theorem leftHalfPlane_def (a : ℝ) : leftHalfPlane a = {s : ℂ | s.re < a} := rfl

/-- Membership characterization for `Complex.leftHalfPlane`. -/
@[simp]
theorem mem_leftHalfPlane_iff {a : ℝ} {s : ℂ} : s ∈ leftHalfPlane a ↔ s.re < a := Iff.rfl

/-- `Complex.leftHalfPlane a` is open in `ℂ`. -/
theorem isOpen_leftHalfPlane (a : ℝ) : IsOpen (leftHalfPlane a) :=
  isOpen_lt continuous_re continuous_const

/-- `Complex.leftHalfPlane a` is convex in `ℂ`. -/
theorem convex_leftHalfPlane (a : ℝ) : Convex ℝ (leftHalfPlane a) := by
  intro x hx y hy u v hu hv huv
  simp only [mem_leftHalfPlane_iff, real_smul, add_re, mul_re, ofReal_re, ofReal_im,
    zero_mul, sub_zero] at hx hy ⊢
  rcases eq_or_lt_of_le hu with rfl | hu'
  · have hv1 : v = 1 := by linarith
    simpa [hv1] using hy
  · calc u * x.re + v * y.re < u * a + v * a :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx hu')
            (mul_le_mul_of_nonneg_left hy.le hv)
      _ = a := by rw [← add_mul, huv, one_mul]

/-- Definitional formula for `Complex.rightHalfPlane`. -/
theorem rightHalfPlane_def (a : ℝ) : rightHalfPlane a = {s : ℂ | a < s.re} := rfl

/-- Membership characterization for `Complex.rightHalfPlane`. -/
@[simp]
theorem mem_rightHalfPlane_iff {a : ℝ} {s : ℂ} : s ∈ rightHalfPlane a ↔ a < s.re := Iff.rfl

/-- `Complex.rightHalfPlane a` is open in `ℂ`. -/
theorem isOpen_rightHalfPlane (a : ℝ) : IsOpen (rightHalfPlane a) :=
  isOpen_lt continuous_const continuous_re

/-- Definitional formula for `Complex.closedVerticalStrip`. -/
theorem closedVerticalStrip_def (a b : ℝ) :
    closedVerticalStrip a b = {s : ℂ | a ≤ s.re ∧ s.re ≤ b} := rfl

/-- Membership characterization for `Complex.closedVerticalStrip`. -/
@[simp]
theorem mem_closedVerticalStrip_iff {a b : ℝ} {s : ℂ} :
    s ∈ closedVerticalStrip a b ↔ a ≤ s.re ∧ s.re ≤ b := Iff.rfl

/-- `Complex.closedVerticalStrip a b` is closed in `ℂ`. -/
theorem isClosed_closedVerticalStrip (a b : ℝ) : IsClosed (closedVerticalStrip a b) :=
  (isClosed_le continuous_const continuous_re).inter (isClosed_le continuous_re continuous_const)

end Domains

/-! ### Part 2: Left Half-Plane Hardy ENorm and Membership -/

section HardyENorm

/-- The extended nonnegative Hardy `H^p(ℂ_{<a})` seminorm
`⨆ σ < a, ‖y ↦ Φ (σ + i y)‖_{L^p(ℝ)}`. -/
@[expose]
def leftHalfPlaneHardyENorm (a p : ℝ) (Φ : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ σ : Set.Iio a,
    eLpNorm (fun y : ℝ ↦ Φ ((σ : ℝ) + (y : ℂ) * I)) (ENNReal.ofReal p) volume

/-- Definitional formula for `Complex.leftHalfPlaneHardyENorm`. -/
theorem leftHalfPlaneHardyENorm_def (a p : ℝ) (Φ : ℂ → ℂ) :
    leftHalfPlaneHardyENorm a p Φ =
      ⨆ σ : Set.Iio a,
        eLpNorm (fun y : ℝ ↦ Φ ((σ : ℝ) + (y : ℂ) * I)) (ENNReal.ofReal p) volume :=
  rfl

/-- The zero function has zero left half-plane Hardy `ℝ≥0∞`-norm. -/
@[simp]
theorem leftHalfPlaneHardyENorm_zero (a p : ℝ) : leftHalfPlaneHardyENorm a p 0 = 0 := by
  simp [leftHalfPlaneHardyENorm_def]

/-- Negation preserves `Complex.leftHalfPlaneHardyENorm`. -/
@[simp]
theorem leftHalfPlaneHardyENorm_neg (a p : ℝ) (Φ : ℂ → ℂ) :
    leftHalfPlaneHardyENorm a p (-Φ) = leftHalfPlaneHardyENorm a p Φ := by
  refine iSup_congr fun σ ↦ ?_
  change eLpNorm (-(fun y : ℝ ↦ Φ ((σ : ℝ) + (y : ℂ) * I))) (ENNReal.ofReal p) volume = _
  exact eLpNorm_neg (fun y : ℝ ↦ Φ ((σ : ℝ) + (y : ℂ) * I)) (ENNReal.ofReal p) volume

/-- Positive homogeneity of `Complex.leftHalfPlaneHardyENorm` under complex scalar
multiplication. -/
theorem leftHalfPlaneHardyENorm_smul (a p : ℝ) (c : ℂ) (Φ : ℂ → ℂ) :
    leftHalfPlaneHardyENorm a p (c • Φ) = ‖c‖ₑ * leftHalfPlaneHardyENorm a p Φ := by
  rw [leftHalfPlaneHardyENorm_def, leftHalfPlaneHardyENorm_def, ENNReal.mul_iSup]
  refine iSup_congr fun σ ↦ ?_
  change eLpNorm (c • fun y : ℝ ↦ Φ ((σ : ℝ) + (y : ℂ) * I)) (ENNReal.ofReal p) volume = _
  exact eLpNorm_const_smul c (fun y : ℝ ↦ Φ ((σ : ℝ) + (y : ℂ) * I)) (ENNReal.ofReal p) volume

/-- Each vertical slice `L^p` norm on `Re s = σ < a` is bounded by
`Complex.leftHalfPlaneHardyENorm a p Φ`. -/
theorem eLpNorm_vertical_le_leftHalfPlaneHardyENorm {a p : ℝ} {Φ : ℂ → ℂ} {σ : ℝ} (hσ : σ < a) :
    eLpNorm (fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I)) (ENNReal.ofReal p) volume ≤
      leftHalfPlaneHardyENorm a p Φ :=
  le_iSup
    (fun s : Set.Iio a ↦
      eLpNorm (fun y : ℝ ↦ Φ ((s : ℝ) + (y : ℂ) * I)) (ENNReal.ofReal p) volume)
    ⟨σ, hσ⟩

/-- Finiteness of `leftHalfPlaneHardyENorm` is preserved under addition for all `p`. -/
theorem leftHalfPlaneHardyENorm_add_ne_top {a p : ℝ} {Φ Ψ : ℂ → ℂ}
    (hΦ : leftHalfPlaneHardyENorm a p Φ ≠ ⊤) (hΨ : leftHalfPlaneHardyENorm a p Ψ ≠ ⊤) :
    leftHalfPlaneHardyENorm a p (Φ + Ψ) ≠ ⊤ := by
  have hle : leftHalfPlaneHardyENorm a p (Φ + Ψ) ≤
      ENNReal.LpAddConst (ENNReal.ofReal p) *
        (leftHalfPlaneHardyENorm a p Φ + leftHalfPlaneHardyENorm a p Ψ) := by
    refine iSup_le fun σ ↦ (eLpNorm_add_le' (μ := volume)
      (f := fun y : ℝ ↦ Φ ((σ : ℝ) + (y : ℂ) * I))
      (g := fun y : ℝ ↦ Ψ ((σ : ℝ) + (y : ℂ) * I)) (ENNReal.ofReal p)).trans ?_
    exact mul_le_mul_right (add_le_add (eLpNorm_vertical_le_leftHalfPlaneHardyENorm σ.2)
      (eLpNorm_vertical_le_leftHalfPlaneHardyENorm σ.2)) _
  exact ne_of_lt (hle.trans_lt (ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top _)
    (ENNReal.add_lt_top.mpr ⟨hΦ.lt_top, hΨ.lt_top⟩)))

/-- Subadditivity of `leftHalfPlaneHardyENorm` for `1 ≤ p`. -/
theorem leftHalfPlaneHardyENorm_add_le {a p : ℝ} (hp : 1 ≤ p) (Φ Ψ : ℂ → ℂ) :
    leftHalfPlaneHardyENorm a p (Φ + Ψ) ≤
      leftHalfPlaneHardyENorm a p Φ + leftHalfPlaneHardyENorm a p Ψ := by
  refine iSup_le fun σ ↦ ?_
  have hp1 : 1 ≤ ENNReal.ofReal p := by simpa using hp
  exact (eLpNorm_add_le (μ := volume)
    (f := fun y : ℝ ↦ Φ ((σ : ℝ) + (y : ℂ) * I))
    (g := fun y : ℝ ↦ Ψ ((σ : ℝ) + (y : ℂ) * I)) hp1).trans
    (add_le_add (eLpNorm_vertical_le_leftHalfPlaneHardyENorm σ.2)
      (eLpNorm_vertical_le_leftHalfPlaneHardyENorm σ.2))

/-- Predicate asserting that `Φ : ℂ → ℂ` is holomorphic on `leftHalfPlane a` with finite
`H^p(ℂ_{<a})` supremum `L^p` norm. -/
@[expose]
def IsInLeftHalfPlaneHardy (a p : ℝ) (Φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Φ (leftHalfPlane a) ∧ leftHalfPlaneHardyENorm a p Φ ≠ ⊤

/-- Characterization of `Complex.IsInLeftHalfPlaneHardy`. -/
theorem isInLeftHalfPlaneHardy_iff {a p : ℝ} {Φ : ℂ → ℂ} :
    IsInLeftHalfPlaneHardy a p Φ ↔
      DifferentiableOn ℂ Φ (leftHalfPlane a) ∧ leftHalfPlaneHardyENorm a p Φ ≠ ⊤ :=
  Iff.rfl

/-- The zero function belongs to `H^p(ℂ_{<a})`. -/
theorem isInLeftHalfPlaneHardy_zero (a p : ℝ) : IsInLeftHalfPlaneHardy a p 0 :=
  ⟨differentiableOn_const 0, by simp⟩

private lemma lintegral_enorm_rpow_le_of_eLpNorm_le {f : ℝ → ℂ} {p : ℝ} {C : ℝ≥0∞}
    (hp : 0 < p) (hf : Continuous f) (hbd : eLpNorm f (ENNReal.ofReal p) volume ≤ C) :
    ∫⁻ y : ℝ, ‖f y‖ₑ ^ p ≤ C ^ p := by
  have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  rw [eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp.le] at hbd
  have hr := ENNReal.rpow_le_rpow hbd hp.le
  rwa [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one] at hr

private lemma eLpNorm_le_of_lintegral_enorm_rpow_le {f : ℝ → ℂ} {p : ℝ} {C : ℝ≥0∞}
    (hp : 0 < p) (hf : Continuous f) (hbd : ∫⁻ y : ℝ, ‖f y‖ₑ ^ p ≤ C ^ p) :
    eLpNorm f (ENNReal.ofReal p) volume ≤ C := by
  have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  rw [eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp.le]
  calc (∫⁻ y : ℝ, ‖f y‖ₑ ^ p) ^ (1 / p)
      ≤ (C ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hbd (one_div_nonneg.mpr hp.le)
    _ = C := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

end HardyENorm

/-! ### Part 3: Left Half-Plane Hardy Space `LeftHalfPlaneHardySpace a p` -/

/-- The Hardy space `H^p(ℂ_{<a})` of functions holomorphic on `leftHalfPlane a` with finite
`leftHalfPlaneHardyENorm`, normalized to vanish outside `leftHalfPlane a`. -/
structure LeftHalfPlaneHardySpace (a p : ℝ) where
  /-- Underlying complex function, extended by `0` outside `leftHalfPlane a`. -/
  toFun : ℂ → ℂ
  /-- Holomorphicity on `leftHalfPlane a`. -/
  differentiableOn' : DifferentiableOn ℂ toFun (leftHalfPlane a)
  /-- Finiteness of the vertical `L^p` supremum norm. -/
  enorm_ne_top' : leftHalfPlaneHardyENorm a p toFun ≠ ⊤
  /-- Vanishing outside `leftHalfPlane a` for canonical function-space extensionality. -/
  eq_zero_of_notMem' : ∀ z, z ∉ leftHalfPlane a → toFun z = 0

namespace LeftHalfPlaneHardySpace

section BasicAPI

variable {a p : ℝ}

/-- Coercion from `LeftHalfPlaneHardySpace a p` to holomorphic functions `ℂ → ℂ`. -/
instance instFunLike : FunLike (LeftHalfPlaneHardySpace a p) ℂ ℂ where
  coe Φ := Φ.toFun
  coe_injective Φ Ψ h := by cases Φ; cases Ψ; simp only at h; subst h; rfl

/-- Every element of `LeftHalfPlaneHardySpace a p` is holomorphic on `leftHalfPlane a`. -/
theorem differentiableOn (Φ : LeftHalfPlaneHardySpace a p) :
    DifferentiableOn ℂ Φ (leftHalfPlane a) :=
  Φ.differentiableOn'

/-- Every element of `LeftHalfPlaneHardySpace a p` is complex analytic at every point of
`leftHalfPlane a`. -/
theorem analyticAt (Φ : LeftHalfPlaneHardySpace a p) {z : ℂ} (hz : z ∈ leftHalfPlane a) :
    AnalyticAt ℂ Φ z :=
  Φ.differentiableOn.analyticAt ((isOpen_leftHalfPlane a).mem_nhds hz)

/-- Every element of `LeftHalfPlaneHardySpace a p` is continuous on `leftHalfPlane a`. -/
theorem continuousOn (Φ : LeftHalfPlaneHardySpace a p) :
    ContinuousOn Φ (leftHalfPlane a) :=
  Φ.differentiableOn.continuousOn

/-- Every element of `LeftHalfPlaneHardySpace a p` vanishes outside `leftHalfPlane a`. -/
theorem eq_zero_of_notMem (Φ : LeftHalfPlaneHardySpace a p) {z : ℂ} (hz : z ∉ leftHalfPlane a) :
    Φ z = 0 :=
  Φ.eq_zero_of_notMem' z hz

/-- Every element of `LeftHalfPlaneHardySpace a p` has finite Hardy `ℝ≥0∞`-norm. -/
theorem enorm_ne_top (Φ : LeftHalfPlaneHardySpace a p) :
    leftHalfPlaneHardyENorm a p Φ ≠ ⊤ :=
  Φ.enorm_ne_top'

/-- Extensionality on `leftHalfPlane a` for `LeftHalfPlaneHardySpace`. -/
@[ext]
theorem ext {Φ Ψ : LeftHalfPlaneHardySpace a p}
    (h : ∀ z ∈ leftHalfPlane a, Φ z = Ψ z) : Φ = Ψ := by
  refine DFunLike.coe_injective (funext fun z ↦ ?_)
  by_cases hz : z ∈ leftHalfPlane a
  · exact h z hz
  · rw [Φ.eq_zero_of_notMem hz, Ψ.eq_zero_of_notMem hz]

/-- On any vertical line `Re s = σ < a`, the vertical trace is continuous. -/
theorem continuous_vertical (Φ : LeftHalfPlaneHardySpace a p) {σ : ℝ} (hσ : σ < a) :
    Continuous (fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I)) :=
  Φ.continuousOn.comp_continuous (continuous_const.add (continuous_ofReal.mul continuous_const))
    fun _ ↦ by simpa using hσ

/-- On any vertical line `Re s = σ < a`, the vertical trace belongs to `L^p(ℝ)`. -/
theorem memLp_vertical (Φ : LeftHalfPlaneHardySpace a p) {σ : ℝ} (hσ : σ < a) :
    MemLp (fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I)) (ENNReal.ofReal p) volume :=
  (eLpNorm_vertical_le_leftHalfPlaneHardyENorm hσ).trans_lt Φ.enorm_ne_top.lt_top

private lemma mkOfDifferentiableOn_enorm_ne_top {Φ : ℂ → ℂ}
    (hbd : leftHalfPlaneHardyENorm a p Φ ≠ ⊤) :
    leftHalfPlaneHardyENorm a p
        (fun z ↦ @ite _ (z ∈ leftHalfPlane a) (Classical.dec _) (Φ z) 0) ≠ ⊤ := by
  have heq : leftHalfPlaneHardyENorm a p
      (fun z ↦ @ite _ (z ∈ leftHalfPlane a) (Classical.dec _) (Φ z) 0) =
      leftHalfPlaneHardyENorm a p Φ := by
    refine iSup_congr fun σ ↦ ?_
    congr 1
    funext y
    refine ite_eq_left ?_
    change (((σ : ℝ) : ℂ) + (y : ℂ) * I).re < a
    rw [add_re, ofReal_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]
    ring_nf
    exact σ.2
  rwa [heq]

/-- Construct an element of `LeftHalfPlaneHardySpace a p` from a function holomorphic on
`leftHalfPlane a` with finite Hardy `ℝ≥0∞`-norm, extending by `0` outside `leftHalfPlane a`. -/
def mkOfDifferentiableOn (Φ : ℂ → ℂ) (hdiff : DifferentiableOn ℂ Φ (leftHalfPlane a))
    (hbd : leftHalfPlaneHardyENorm a p Φ ≠ ⊤) : LeftHalfPlaneHardySpace a p where
  toFun z := @ite _ (z ∈ leftHalfPlane a) (Classical.dec _) (Φ z) 0
  differentiableOn' := DifferentiableOn.congr hdiff fun _ hz ↦ ite_eq_left hz
  enorm_ne_top' := mkOfDifferentiableOn_enorm_ne_top hbd
  eq_zero_of_notMem' _ hz := ite_eq_right hz

/-- Evaluation of `mkOfDifferentiableOn` inside `leftHalfPlane a`. -/
@[simp]
theorem mkOfDifferentiableOn_apply_of_mem {Φ : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ Φ (leftHalfPlane a))
    (hbd : leftHalfPlaneHardyENorm a p Φ ≠ ⊤) {z : ℂ} (hz : z ∈ leftHalfPlane a) :
    mkOfDifferentiableOn Φ hdiff hbd z = Φ z := by
  change @ite _ (z ∈ leftHalfPlane a) (Classical.dec _) (Φ z) 0 = Φ z
  exact ite_eq_left hz

/-- Evaluation of `mkOfDifferentiableOn` outside `leftHalfPlane a`. -/
@[simp]
theorem mkOfDifferentiableOn_apply_of_notMem {Φ : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ Φ (leftHalfPlane a))
    (hbd : leftHalfPlaneHardyENorm a p Φ ≠ ⊤) {z : ℂ} (hz : z ∉ leftHalfPlane a) :
    mkOfDifferentiableOn Φ hdiff hbd z = 0 := by
  change @ite _ (z ∈ leftHalfPlane a) (Classical.dec _) (Φ z) 0 = 0
  exact ite_eq_right hz

end BasicAPI

section Algebra

variable {a p : ℝ}

/-- Zero element of `LeftHalfPlaneHardySpace a p`. -/
instance instZero : Zero (LeftHalfPlaneHardySpace a p) :=
  ⟨⟨0, (isInLeftHalfPlaneHardy_zero a p).1, (isInLeftHalfPlaneHardy_zero a p).2, fun _ _ ↦ rfl⟩⟩

/-- Pointwise negation on `LeftHalfPlaneHardySpace a p`. -/
instance instNeg : Neg (LeftHalfPlaneHardySpace a p) where
  neg Φ :=
    { toFun := -⇑Φ
      differentiableOn' := DifferentiableOn.neg Φ.differentiableOn
      enorm_ne_top' := by simpa using Φ.enorm_ne_top
      eq_zero_of_notMem' := fun z hz ↦ by simp [Φ.eq_zero_of_notMem hz] }

/-- Pointwise addition on `LeftHalfPlaneHardySpace a p`. -/
instance instAdd : Add (LeftHalfPlaneHardySpace a p) where
  add Φ Ψ :=
    { toFun := ⇑Φ + ⇑Ψ
      differentiableOn' := DifferentiableOn.add Φ.differentiableOn Ψ.differentiableOn
      enorm_ne_top' := leftHalfPlaneHardyENorm_add_ne_top Φ.enorm_ne_top Ψ.enorm_ne_top
      eq_zero_of_notMem' := fun z hz ↦ by
        simp [Φ.eq_zero_of_notMem hz, Ψ.eq_zero_of_notMem hz] }

/-- Pointwise subtraction on `LeftHalfPlaneHardySpace a p`. -/
instance instSub : Sub (LeftHalfPlaneHardySpace a p) where
  sub Φ Ψ :=
    { toFun := ⇑Φ - ⇑Ψ
      differentiableOn' := DifferentiableOn.sub Φ.differentiableOn Ψ.differentiableOn
      enorm_ne_top' := by
        rw [sub_eq_add_neg]
        exact leftHalfPlaneHardyENorm_add_ne_top Φ.enorm_ne_top (by simpa using Ψ.enorm_ne_top)
      eq_zero_of_notMem' := fun z hz ↦ by
        simp [Φ.eq_zero_of_notMem hz, Ψ.eq_zero_of_notMem hz] }

/-- Scalar multiplication by `ℂ` on `LeftHalfPlaneHardySpace a p`. -/
instance instSMul : SMul ℂ (LeftHalfPlaneHardySpace a p) where
  smul c Φ :=
    { toFun := c • ⇑Φ
      differentiableOn' := DifferentiableOn.const_smul Φ.differentiableOn c
      enorm_ne_top' := by
        rw [leftHalfPlaneHardyENorm_smul]
        exact ENNReal.mul_ne_top _root_.eNorm_ne_top Φ.enorm_ne_top
      eq_zero_of_notMem' := fun z hz ↦ by simp [Φ.eq_zero_of_notMem hz] }

@[simp] theorem zero_apply (z : ℂ) : (0 : LeftHalfPlaneHardySpace a p) z = 0 := rfl

@[simp] theorem neg_apply (Φ : LeftHalfPlaneHardySpace a p) (z : ℂ) : (-Φ) z = -Φ z := rfl

@[simp] theorem add_apply (Φ Ψ : LeftHalfPlaneHardySpace a p) (z : ℂ) :
    (Φ + Ψ) z = Φ z + Ψ z := rfl

@[simp] theorem sub_apply (Φ Ψ : LeftHalfPlaneHardySpace a p) (z : ℂ) :
    (Φ - Ψ) z = Φ z - Ψ z := rfl

@[simp] theorem smul_apply (c : ℂ) (Φ : LeftHalfPlaneHardySpace a p) (z : ℂ) :
    (c • Φ) z = c * Φ z := rfl

/-- Additive commutative group structure on `LeftHalfPlaneHardySpace a p`. -/
instance instAddCommGroup : AddCommGroup (LeftHalfPlaneHardySpace a p) where
  add := Add.add
  zero := Zero.zero
  neg := Neg.neg
  sub := Sub.sub
  add_assoc _ _ _ := by ext z _; simp [add_assoc]
  zero_add _ := by ext z _; simp
  add_zero _ := by ext z _; simp
  add_comm _ _ := by ext z _; simp [add_comm]
  neg_add_cancel _ := by ext z _; simp
  sub_eq_add_neg _ _ := by ext z _; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- `ℂ`-module structure on `LeftHalfPlaneHardySpace a p`. -/
instance instModule : Module ℂ (LeftHalfPlaneHardySpace a p) where
  smul := SMul.smul
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp [mul_add]
  add_smul _ _ _ := by ext z _; simp [add_mul]
  zero_smul _ := by ext z _; simp

@[simp]
theorem real_smul_apply (r : ℝ) (Φ : LeftHalfPlaneHardySpace a p) (z : ℂ) :
    (r • Φ) z = (r : ℂ) * Φ z := rfl

end Algebra

section NormAndBanach

variable {a p : ℝ}

/-- Pointwise interior evaluation estimate in `H^p(ℂ_{<a})` for `p ≥ 1`:
`‖Φ z‖ ≤ (4 / (π * (a - z.re))) ^ (1 / p) * ‖Φ‖_{H^p}`. -/
theorem norm_apply_le [hp : Fact (1 ≤ p)] (Φ : LeftHalfPlaneHardySpace a p) {z : ℂ}
    (hz : z ∈ leftHalfPlane a) :
    ‖Φ z‖ ≤ (4 / (Real.pi * (a - z.re))) ^ (1 / p) * (leftHalfPlaneHardyENorm a p Φ).toReal := by
  have hp1 : 1 ≤ p := hp.out
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have ha_pos : 0 < a - z.re := sub_pos.mpr hz
  let r : ℝ := (a - z.re) / 2
  have hr_pos : 0 < r := half_pos ha_pos
  have hball : closedBall z r ⊆ leftHalfPlane a := fun w hw ↦ by
    have hre : w.re - z.re ≤ r := (le_abs_self _).trans <| by
      simpa [sub_re] using (abs_re_le_norm (w - z)).trans (by simpa [dist_eq_norm] using hw)
    change w.re < a
    linarith [show z.re + r < a by dsimp [r]; linarith]
  let U : TopologicalSpace.Opens ℂ := ⟨leftHalfPlane a, isOpen_leftHalfPlane a⟩
  have hmean := TauCeti.HolomorphicFunctions.norm_le_ball_integral (U := U)
    Φ.differentiableOn hr_pos hball
  let μB : Measure ℂ := volume.restrict (ball z r)
  have hfm : AEStronglyMeasurable (⇑Φ) μB :=
    (Φ.continuousOn.mono (ball_subset_closedBall.trans hball)).aestronglyMeasurable
      measurableSet_ball
  have hint_eq : ∫ w in ball z r, ‖Φ w‖ = (eLpNorm (⇑Φ) 1 μB).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hfm, integral_norm_eq_lintegral_eNorm hfm]
  have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := ENNReal.ofReal p)
    (by simpa using hp1) hfm
  have hpi_eq : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
    rw [ENNReal.ofReal]; congr 1; ext; simp [Real.pi_pos.le]
  have hμB_univ : μB Set.univ = ENNReal.ofReal (Real.pi * r ^ 2) := by
    rw [Measure.restrict_apply_univ, Complex.volume_ball, mul_comm,
      ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow hr_pos.le, hpi_eq]
  have hvol_real : volume.real (ball (0 : ℂ) r) = Real.pi * r ^ 2 := by
    rw [Measure.real_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr_pos.le]
    simp [mul_comm]
  have heLp_strip : eLpNorm (⇑Φ) (ENNReal.ofReal p) μB ≤
      ENNReal.ofReal ((2 * r) ^ (1 / p)) * leftHalfPlaneHardyENorm a p Φ := by
    have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp_pos
    rw [eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top hfm, eLpNorm'_eq_lintegral_eNorm,
      ENNReal.toReal_ofReal hp_pos.le]
    let I0 := Ioo (z.re - r) (z.re + r)
    have hball_sub : ball z r ⊆ I0 ×ℂ univ := fun w hw ↦ by
      have hre : |w.re - z.re| < r :=
        (abs_re_le_norm (w - z)).trans_lt (by simpa [dist_eq_norm] using hw)
      exact ⟨⟨by linarith [(abs_lt.mp hre).1], by linarith [(abs_lt.mp hre).2]⟩, mem_univ _⟩
    have hswap := Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding
      (fun q : ℝ × ℝ ↦ ‖Φ ((q.1 : ℂ) + (q.2 : ℂ) * I)‖ₑ ^ p) (I0 ×ˢ univ)
    have hpre : Complex.measurableEquivRealProd ⁻¹' (I0 ×ˢ univ) = I0 ×ℂ univ := by
      ext w; simp [Complex.reProdIm]
    have heq_pre : (fun w : ℂ ↦ ‖Φ (((Complex.measurableEquivRealProd w).1 : ℂ) +
        ((Complex.measurableEquivRealProd w).2 : ℂ) * I)‖ₑ ^ p) =
        fun w : ℂ ↦ ‖Φ w‖ₑ ^ p := by ext w; simp [Complex.re_add_im]
    rw [hpre, heq_pre] at hswap
    have hcont : ContinuousOn (fun q : ℝ × ℝ ↦ Φ ((q.1 : ℂ) + (q.2 : ℂ) * I)) (I0 ×ˢ univ) := by
      refine Φ.continuousOn.comp ((continuous_ofReal.comp continuous_fst).add
        ((continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn fun q hq ↦ ?_
      change ((q.1 : ℂ) + (q.2 : ℂ) * I).re < a
      have hq1 : q.1 < z.re + r := hq.1.2
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero]
      linarith [show z.re + r < a by dsimp [r]; linarith]
    have hg_meas : AEMeasurable (fun q : ℝ × ℝ ↦ ‖Φ ((q.1 : ℂ) + (q.2 : ℂ) * I)‖ₑ ^ p)
        ((volume.restrict I0).prod volume) := by
      refine ENNReal.continuous_rpow_const.measurable.comp_aemeasurable ?_
      rw [Measure.restrict_prod_eq_prod_univ]
      exact (hcont.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)).eNorm
    have hton : ∫⁻ q : ℝ × ℝ in I0 ×ˢ univ, ‖Φ ((q.1 : ℂ) + (q.2 : ℂ) * I)‖ₑ ^ p =
        ∫⁻ x in I0, ∫⁻ y : ℝ, ‖Φ ((x : ℂ) + (y : ℂ) * I)‖ₑ ^ p := by
      have hprod : (volume.restrict (I0 ×ˢ univ) : Measure (ℝ × ℝ)) =
          (volume.restrict I0).prod volume :=
        (Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := volume) I0).symm
      rw [hprod, lintegral_prod _ hg_meas]
    have hI0_meas : MeasurableSet I0 := measurableSet_Ioo
    have hset : ∫⁻ x in I0, ∫⁻ y : ℝ, ‖Φ ((x : ℂ) + (y : ℂ) * I)‖ₑ ^ p ≤
        ENNReal.ofReal (2 * r) * leftHalfPlaneHardyENorm a p Φ ^ p := by
      calc ∫⁻ x in I0, ∫⁻ y : ℝ, ‖Φ ((x : ℂ) + (y : ℂ) * I)‖ₑ ^ p
          ≤ ∫⁻ _ in I0, leftHalfPlaneHardyENorm a p Φ ^ p :=
            setLIntegral_mono_ae aemeasurable_const
              (ae_of_all _ fun x hx ↦ by
                have hx2 : x < z.re + r := hx.2
                have hxa : x < a := by dsimp [r] at hx2; linarith
                exact lintegral_enorm_rpow_le_of_eLpNorm_le hp_pos (Φ.continuous_vertical hxa)
                  (eLpNorm_vertical_le_leftHalfPlaneHardyENorm hxa))
        _ = ENNReal.ofReal (2 * r) * leftHalfPlaneHardyENorm a p Φ ^ p := by
            rw [setLIntegral_const, Real.volume_Ioo, mul_comm]; ring_nf
    have htot := (lintegral_mono_set hball_sub).trans (hswap.trans_le (hton.trans_le hset))
    calc (∫⁻ w in ball z r, ‖Φ w‖ₑ ^ p) ^ (1 / p)
        ≤ (ENNReal.ofReal (2 * r) * leftHalfPlaneHardyENorm a p Φ ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow htot (by positivity)
      _ = ENNReal.ofReal ((2 * r) ^ (1 / p)) * leftHalfPlaneHardyENorm a p Φ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
  have hpow_exp : 1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal p).toReal = 1 - 1 / p := by
    simp [ENNReal.toReal_ofReal hp_pos.le]
  rw [hpow_exp, hμB_univ] at hcomp
  have hexp_nn : 0 ≤ 1 - 1 / p := sub_nonneg.mpr (div_le_one_of_le₀ hp1 hp_pos.le)
  have hpir_rpow : ENNReal.ofReal (Real.pi * r ^ 2) ^ (1 - 1 / p) =
      ENNReal.ofReal ((Real.pi * r ^ 2) ^ (1 - 1 / p)) :=
    (ENNReal.ofReal_rpow_of_nonneg (by positivity) hexp_nn)
  have hfin_rhs : ENNReal.ofReal ((2 * r) ^ (1 / p)) * leftHalfPlaneHardyENorm a p Φ *
      ENNReal.ofReal (Real.pi * r ^ 2) ^ (1 - 1 / p) ≠ ⊤ := by
    rw [hpir_rpow]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top Φ.enorm_ne_top)
      ENNReal.ofReal_ne_top
  have htoReal := ENNReal.toReal_mono hfin_rhs
    (hcomp.trans (mul_le_mul_left heLp_strip _))
  rw [hpir_rpow, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at htoReal
  rw [hvol_real, hint_eq] at hmean
  refine (hmean.trans (mul_le_mul_of_nonneg_left htoReal (by positivity))).trans_eq ?_
  have hpir : 0 < Real.pi * r ^ 2 := by positivity
  have h2r : 0 < 2 * r := by positivity
  calc (Real.pi * r ^ 2)⁻¹ * ((2 * r) ^ (1 / p) * (leftHalfPlaneHardyENorm a p Φ).toReal *
        (Real.pi * r ^ 2) ^ (1 - 1 / p))
      = ((2 * r) ^ (1 / p) * ((Real.pi * r ^ 2)⁻¹ * (Real.pi * r ^ 2) ^ (1 - 1 / p))) *
          (leftHalfPlaneHardyENorm a p Φ).toReal := by ring
    _ = ((2 * r) ^ (1 / p) * (Real.pi * r ^ 2) ^ (-(1 / p))) *
          (leftHalfPlaneHardyENorm a p Φ).toReal := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hpir]; congr 2; ring
    _ = (4 / (Real.pi * (a - z.re))) ^ (1 / p) * (leftHalfPlaneHardyENorm a p Φ).toReal := by
        rw [Real.rpow_neg hpir.le, ← Real.inv_rpow hpir.le, ← Real.mul_rpow h2r.le (by positivity)]
        congr 2; dsimp [r]; field_simp [Real.pi_pos.ne', ha_pos.ne']; norm_num

/-- Subadditivity of `(leftHalfPlaneHardyENorm a p ·).toReal` on `LeftHalfPlaneHardySpace a p`
for `1 ≤ p`. -/
protected theorem norm_toReal_add_le [hp : Fact (1 ≤ p)] (Φ Ψ : LeftHalfPlaneHardySpace a p) :
    (leftHalfPlaneHardyENorm a p (⇑(Φ + Ψ))).toReal ≤
      (leftHalfPlaneHardyENorm a p Φ).toReal + (leftHalfPlaneHardyENorm a p Ψ).toReal := by
  have h1 : leftHalfPlaneHardyENorm a p Φ ≠ ⊤ := Φ.enorm_ne_top
  have h2 : leftHalfPlaneHardyENorm a p Ψ ≠ ⊤ := Ψ.enorm_ne_top
  rw [← ENNReal.toReal_add h1 h2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩)
    (leftHalfPlaneHardyENorm_add_le hp.out Φ Ψ)

/-- Definiteness of `(leftHalfPlaneHardyENorm a p ·).toReal` on `LeftHalfPlaneHardySpace a p`
for `1 ≤ p`. -/
protected theorem eq_zero_of_norm_toReal_eq_zero [Fact (1 ≤ p)]
    (Φ : LeftHalfPlaneHardySpace a p) (h : (leftHalfPlaneHardyENorm a p Φ).toReal = 0) :
    Φ = 0 := by
  ext z hz
  have hle := Φ.norm_apply_le hz
  rw [h, mul_zero] at hle
  exact norm_le_zero_iff.mp hle

/-- Normed additive commutative group structure on `LeftHalfPlaneHardySpace a p` (`1 ≤ p`). -/
instance instNormedAddCommGroup [Fact (1 ≤ p)] :
    NormedAddCommGroup (LeftHalfPlaneHardySpace a p) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun Φ ↦ (leftHalfPlaneHardyENorm a p Φ).toReal
      map_zero' := by
        change (leftHalfPlaneHardyENorm a p (0 : ℂ → ℂ)).toReal = 0
        simp
      add_le' := fun Φ Ψ ↦ Φ.norm_toReal_add_le Ψ
      neg' := fun Φ ↦ by
        change (leftHalfPlaneHardyENorm a p (-⇑Φ)).toReal = (leftHalfPlaneHardyENorm a p Φ).toReal
        simp
      eq_zero_of_map_eq_zero' := fun Φ h ↦ Φ.eq_zero_of_norm_toReal_eq_zero h }

/-- The norm on `LeftHalfPlaneHardySpace a p` (`1 ≤ p`) equals
`(leftHalfPlaneHardyENorm a p Φ).toReal`. -/
theorem norm_eq_toReal [Fact (1 ≤ p)] (Φ : LeftHalfPlaneHardySpace a p) :
    ‖Φ‖ = (leftHalfPlaneHardyENorm a p Φ).toReal := rfl

/-- Every vertical slice `L^p` norm on `Re s = σ < a` is bounded by `ENNReal.ofReal ‖Φ‖`. -/
theorem eLpNorm_vertical_le_norm [Fact (1 ≤ p)] (Φ : LeftHalfPlaneHardySpace a p) {σ : ℝ}
    (hσ : σ < a) :
    eLpNorm (fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ‖Φ‖ := by
  rw [norm_eq_toReal, ENNReal.ofReal_toReal Φ.enorm_ne_top]
  exact eLpNorm_vertical_le_leftHalfPlaneHardyENorm hσ

/-- `ℂ`-normed space structure on `LeftHalfPlaneHardySpace a p` (`1 ≤ p`). -/
instance instNormedSpace [Fact (1 ≤ p)] : NormedSpace ℂ (LeftHalfPlaneHardySpace a p) where
  norm_smul_le c Φ := by
    rw [norm_eq_toReal, norm_eq_toReal]
    have hcoe : ⇑(c • Φ) = c • ⇑Φ := rfl
    rw [hcoe, leftHalfPlaneHardyENorm_smul, ENNReal.toReal_mul]
    simp

/-- Banach completeness of `LeftHalfPlaneHardySpace a p` (`1 ≤ p`). -/
instance instCompleteSpace [hp : Fact (1 ≤ p)] :
    CompleteSpace (LeftHalfPlaneHardySpace a p) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hp1 : 1 ≤ p := hp.out
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  let g : ℂ → ℂ := fun z ↦ limUnder atTop (fun n ↦ u n z)
  have hg_zero : ∀ z, z ∉ leftHalfPlane a → g z = 0 := fun z hz ↦ by
    have hzero : (fun n ↦ u n z) = fun _ ↦ 0 := funext fun n ↦ (u n).eq_zero_of_notMem hz
    exact (hzero ▸ tendsto_const_nhds).limUnder_eq
  have hpt : ∀ z : ℂ, Tendsto (fun n ↦ u n z) atTop (𝓝 (g z)) := fun z ↦ by
    by_cases hz : z ∈ leftHalfPlane a
    · refine CauchySeq.tendsto_limUnder (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
      let C : ℝ := (4 / (Real.pi * (a - z.re))) ^ (1 / p)
      have ha_pos : 0 < a - z.re := sub_pos.mpr hz
      have hC_pos : 0 < C := Real.rpow_pos_of_pos (by positivity) _
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / C) (div_pos hε hC_pos)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm, ← sub_apply]
      have hle := (u m - u n).norm_apply_le hz
      rw [← norm_eq_toReal] at hle
      have hdist : ‖u m - u n‖ < ε / C := by simpa [dist_eq_norm] using hN m hm n hn
      calc ‖(u m - u n) z‖ ≤ C * ‖u m - u n‖ := hle
        _ < C * (ε / C) := mul_lt_mul_of_pos_left hdist hC_pos
        _ = ε := mul_div_cancel₀ ε hC_pos.ne'
    · rw [hg_zero z hz]
      have hzero : (fun n ↦ u n z) = fun _ ↦ 0 := funext fun n ↦ (u n).eq_zero_of_notMem hz
      exact hzero ▸ tendsto_const_nhds
  have hg_diff : DifferentiableOn ℂ g (leftHalfPlane a) := fun z₀ hz₀ ↦ by
    let b : ℝ := (z₀.re + a) / 2
    have hba : b < a := by dsimp [b]; linarith [mem_leftHalfPlane_iff.mp hz₀]
    have hz₀b : z₀ ∈ leftHalfPlane b := by simp [b]; linarith [mem_leftHalfPlane_iff.mp hz₀]
    let Cb : ℝ := (4 / (Real.pi * (a - b))) ^ (1 / p)
    have hCb_pos : 0 < Cb := Real.rpow_pos_of_pos (div_pos zero_lt_four
      (mul_pos Real.pi_pos (sub_pos.mpr hba))) _
    have hunif : TendstoUniformlyOn (fun n ↦ ⇑(u n)) g atTop (leftHalfPlane b) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / (2 * Cb)) (div_pos hε (by positivity))
      filter_upwards [eventually_ge_atTop N] with n hn w hw
      have hwa : w ∈ leftHalfPlane a := (mem_leftHalfPlane_iff.mp hw).trans hba
      have hC_le : (4 / (Real.pi * (a - w.re))) ^ (1 / p) ≤ Cb := by
        refine Real.rpow_le_rpow (div_nonneg zero_le_four
          (mul_nonneg Real.pi_pos.le (sub_pos.mpr hwa).le)) ?_ (one_div_nonneg.mpr hp_pos.le)
        have haw : 0 < a - w.re := sub_pos.mpr hwa
        have hab : 0 < a - b := sub_pos.mpr hba
        gcongr; exact (mem_leftHalfPlane_iff.mp hw).le
      have hlim_le : dist (u n w) (g w) ≤ ε / 2 :=
        le_of_tendsto (tendsto_const_nhds.dist (hpt w)) (eventually_ge_atTop N |>.mono fun m hm ↦ by
          rw [dist_comm, dist_eq_norm, ← sub_apply]
          have hle := (u m - u n).norm_apply_le hwa
          rw [← norm_eq_toReal] at hle
          have hdist : ‖u m - u n‖ < ε / (2 * Cb) := by simpa [dist_eq_norm] using hN m hm n hn
          calc ‖(u m - u n) w‖ ≤ Cb * ‖u m - u n‖ :=
                hle.trans (mul_le_mul_of_nonneg_right hC_le (norm_nonneg _))
            _ ≤ Cb * (ε / (2 * Cb)) := mul_le_mul_of_nonneg_left hdist.le hCb_pos.le
            _ = ε / 2 := by field_simp [hCb_pos.ne'])
      rw [dist_comm]
      exact hlim_le.trans_lt (half_lt_self hε)
    have hdiff_b : DifferentiableOn ℂ g (leftHalfPlane b) := hunif.differentiableOn
      (Eventually.of_forall fun n ↦ (u n).differentiableOn.mono fun w hw ↦ hw.trans hba)
      (isOpen_leftHalfPlane b)
    exact (hdiff_b.differentiableAt ((isOpen_leftHalfPlane b).mem_nhds hz₀b)).differentiableWithinAt
  have htail : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      leftHalfPlaneHardyENorm a p (g - ⇑(u n)) ≤ ENNReal.ofReal ε := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun n hn ↦ iSup_le fun σ ↦ ?_⟩
    have hσa : (σ : ℝ) < a := σ.2
    have hcont_diff : Continuous (fun y : ℝ ↦ g ((σ : ℝ) + (y : ℂ) * I) -
        u n ((σ : ℝ) + (y : ℂ) * I)) :=
      (hg_diff.continuousOn.comp_continuous
        (continuous_const.add (continuous_ofReal.mul continuous_const))
        fun _ ↦ by simp [hσa]).sub ((u n).continuous_vertical hσa)
    have hfatou : ∫⁻ y : ℝ, atTop.liminf
          (fun m ↦ ‖u m ((σ : ℝ) + (y : ℂ) * I) - u n ((σ : ℝ) + (y : ℂ) * I)‖ₑ ^ p) ≤
        atTop.liminf (fun m ↦ ∫⁻ y : ℝ,
          ‖u m ((σ : ℝ) + (y : ℂ) * I) - u n ((σ : ℝ) + (y : ℂ) * I)‖ₑ ^ p) :=
      MeasureTheory.lintegral_liminf_le (μ := volume) (u := atTop)
        (f := fun (m : ℕ) (y : ℝ) ↦
          ‖u m ((σ : ℝ) + (y : ℂ) * I) - u n ((σ : ℝ) + (y : ℂ) * I)‖ₑ ^ p)
        fun m ↦ (ENNReal.continuous_rpow_const (y := p)).measurable.comp
          (((u m).continuous_vertical hσa).sub ((u n).continuous_vertical hσa)).eNorm.measurable
    have hlim_pt : ∀ y : ℝ, ‖g ((σ : ℝ) + (y : ℂ) * I) - u n ((σ : ℝ) + (y : ℂ) * I)‖ₑ ^ p =
        atTop.liminf (fun m ↦ ‖u m ((σ : ℝ) + (y : ℂ) * I) -
          u n ((σ : ℝ) + (y : ℂ) * I)‖ₑ ^ p) := fun y ↦
      ((ENNReal.continuous_rpow_const.tendsto _).comp
        (((hpt ((σ : ℝ) + (y : ℂ) * I)).sub tendsto_const_nhds).eNorm)).liminf_eq.symm
    have hlim_rhs : atTop.liminf (fun m ↦ ∫⁻ y : ℝ, ‖u m ((σ : ℝ) + (y : ℂ) * I) -
        u n ((σ : ℝ) + (y : ℂ) * I)‖ₑ ^ p) ≤ ENNReal.ofReal ε ^ p := by
      refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
      filter_upwards [eventually_ge_atTop N] with m hm
      have hnorm : ‖u m - u n‖ < ε := by simpa [dist_eq_norm] using hN m hm n hn
      simpa only [sub_apply] using lintegral_enorm_rpow_le_of_eLpNorm_le hp_pos
        ((u m - u n).continuous_vertical hσa)
        (((u m - u n).eLpNorm_vertical_le_norm hσa).trans (ENNReal.ofReal_le_ofReal hnorm.le))
    refine eLpNorm_le_of_lintegral_enorm_rpow_le hp_pos hcont_diff ?_
    exact (lintegral_congr hlim_pt).trans_le (hfatou.trans hlim_rhs)
  obtain ⟨N₁, hN₁⟩ := htail 1 zero_lt_one
  have hg_bd : leftHalfPlaneHardyENorm a p g ≠ ⊤ := by
    have hdecomp : g = (g - ⇑(u N₁)) + ⇑(u N₁) := by ext z; simp
    rw [hdecomp]
    exact ne_of_lt ((leftHalfPlaneHardyENorm_add_le hp1 _ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨(hN₁ N₁ le_rfl).trans_lt (by simp), (u N₁).enorm_ne_top.lt_top⟩))
  refine ⟨⟨g, hg_diff, hg_bd, hg_zero⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := htail (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_comm, dist_eq_norm, norm_eq_toReal]
  change (leftHalfPlaneHardyENorm a p (g - ⇑(u n))).toReal < ε
  exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN n hn)).trans_eq
    (ENNReal.toReal_ofReal (half_pos hε).le)).trans_lt (half_lt_self hε)

/-- Concrete normed additive commutative group structure on `LeftHalfPlaneHardySpace a 1`. -/
instance instNormedAddCommGroupOne : NormedAddCommGroup (LeftHalfPlaneHardySpace a 1) :=
  let _ : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
  instNormedAddCommGroup

/-- Concrete `ℂ`-normed space structure on `LeftHalfPlaneHardySpace a 1`. -/
instance instNormedSpaceOne : NormedSpace ℂ (LeftHalfPlaneHardySpace a 1) :=
  let _ : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
  instNormedSpace

/-- Concrete Banach completeness of `LeftHalfPlaneHardySpace a 1`. -/
instance instCompleteSpaceOne : CompleteSpace (LeftHalfPlaneHardySpace a 1) :=
  let _ : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
  instCompleteSpace

/-- Concrete normed additive commutative group structure on `LeftHalfPlaneHardySpace a 2`. -/
instance instNormedAddCommGroupTwo : NormedAddCommGroup (LeftHalfPlaneHardySpace a 2) :=
  let _ : Fact (1 ≤ (2 : ℝ)) := ⟨one_le_two⟩
  instNormedAddCommGroup

/-- Concrete `ℂ`-normed space structure on `LeftHalfPlaneHardySpace a 2`. -/
instance instNormedSpaceTwo : NormedSpace ℂ (LeftHalfPlaneHardySpace a 2) :=
  let _ : Fact (1 ≤ (2 : ℝ)) := ⟨one_le_two⟩
  instNormedSpace

/-- Concrete Banach completeness of `LeftHalfPlaneHardySpace a 2`. -/
instance instCompleteSpaceTwo : CompleteSpace (LeftHalfPlaneHardySpace a 2) :=
  let _ : Fact (1 ≤ (2 : ℝ)) := ⟨one_le_two⟩
  instCompleteSpace

end NormAndBanach

end LeftHalfPlaneHardySpace

/-! ### Part 4: Vertical-Strip Cauchy Integral Formula for `p ≥ 1` -/

section VerticalStripCauchy

private lemma continuous_inv_sub_vertical {σ : ℝ} {z : ℂ} (hσ : z.re ≠ σ) :
    Continuous (fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * I - z)⁻¹) :=
  (continuous_const.add (continuous_ofReal.mul continuous_const) |>.sub continuous_const).inv₀
    fun _ h0 ↦ hσ (by simpa using (congrArg Complex.re (sub_eq_zero.mp h0)).symm)

private lemma integrable_one_add_sq_rpow {r : ℝ} (hr : 1 < r) :
    Integrable (fun t : ℝ ↦ (1 + t ^ 2) ^ (-r / 2)) volume := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := r) (by simpa using hr)
  simpa only [Real.norm_eq_abs, sq_abs] using h

private lemma integrable_and_integral_add_sq_rpow {d r : ℝ} (hd : 0 < d) (hr : 1 < r) (y₀ : ℝ) :
    Integrable (fun y : ℝ ↦ (d ^ 2 + (y - y₀) ^ 2) ^ (-r / 2)) volume ∧
      ∫ y : ℝ, (d ^ 2 + (y - y₀) ^ 2) ^ (-r / 2) =
        d ^ (1 - r) * ∫ t : ℝ, (1 + t ^ 2) ^ (-r / 2) := by
  have hbase := integrable_one_add_sq_rpow hr
  have heq : ∀ t : ℝ, (d ^ 2 + (d * t) ^ 2) ^ (-r / 2) = d ^ (-r) * (1 + t ^ 2) ^ (-r / 2) := by
    intro t
    have hfac : d ^ 2 + (d * t) ^ 2 = d ^ 2 * (1 + t ^ 2) := by ring
    rw [hfac, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast d 2, ← Real.rpow_mul hd.le]
    ring_nf
  have hscaled : Integrable (fun u : ℝ ↦ (d ^ 2 + u ^ 2) ^ (-r / 2)) volume := by
    rw [← (integrable_comp_mul_left_iff (fun u : ℝ ↦ (d ^ 2 + u ^ 2) ^ (-r / 2)) hd.ne')]
    simpa only [Function.comp_def, heq] using hbase.const_mul (d ^ (-r))
  refine ⟨by simpa only [sub_eq_add_neg] using hscaled.comp_add_right (-y₀), ?_⟩
  have hs := Measure.integral_comp_mul_left (fun u : ℝ ↦ (d ^ 2 + u ^ 2) ^ (-r / 2)) d
  rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hd)] at hs
  calc ∫ y : ℝ, (d ^ 2 + (y - y₀) ^ 2) ^ (-r / 2)
      = ∫ u : ℝ, (d ^ 2 + u ^ 2) ^ (-r / 2) := by
          simpa only [sub_eq_add_neg] using
            integral_add_right_eq_self (fun u : ℝ ↦ (d ^ 2 + u ^ 2) ^ (-r / 2)) (-y₀)
    _ = d * (d⁻¹ * ∫ u : ℝ, (d ^ 2 + u ^ 2) ^ (-r / 2)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
    _ = d * ∫ t : ℝ, (d ^ 2 + (d * t) ^ 2) ^ (-r / 2) := by rw [hs]
    _ = (d * d ^ (-r)) * ∫ t : ℝ, (1 + t ^ 2) ^ (-r / 2) := by
          simp_rw [heq]; rw [integral_const_mul]; ring
    _ = d ^ (1 - r) * ∫ t : ℝ, (1 + t ^ 2) ^ (-r / 2) := by
          conv_lhs => lhs; lhs; rw [← Real.rpow_one d]
          rw [← Real.rpow_add hd, sub_eq_add_neg]

private lemma eLpNorm_inv_sub_vertical_le {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ : ℝ) (z : ℂ), σ ≠ z.re →
      ∃ q : ℝ≥0∞, ENNReal.HolderTriple (ENNReal.ofReal p) q 1 ∧
        eLpNorm (fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * I - z)⁻¹) q volume ≤
          ENNReal.ofReal (C * |σ - z.re| ^ (-(1 / p))) := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · refine ⟨1, zero_le_one, fun σ z hσ ↦ ⟨⊤, ⟨by simp⟩, ?_⟩⟩
    have hd : 0 < |σ - z.re| := abs_pos.mpr (sub_ne_zero.mpr hσ)
    rw [one_mul, (show |σ - z.re| ^ (-(1 / (1 : ℝ))) = |σ - z.re|⁻¹ by simp [Real.rpow_neg_one]),
      eLpNorm_exponent_top (continuous_inv_sub_vertical hσ.symm).aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound (C := |σ - z.re|⁻¹) (ae_of_all _ fun y ↦ by
      have hre : |σ - z.re| ≤ ‖(σ : ℂ) + (y : ℂ) * I - z‖ := by
        simpa [show ((σ : ℂ) + (y : ℂ) * I - z).re = σ - z.re by simp] using
          abs_re_le_norm ((σ : ℂ) + (y : ℂ) * I - z)
      rw [norm_inv]
      exact inv_anti₀ hd hre)
  · let q : ℝ := p / (p - 1)
    have hp_pos : 0 < p := zero_lt_one.trans hp1
    have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
    have hq_gt1 : 1 < q := by dsimp [q]; rw [one_lt_div hp_sub]; linarith
    have hq_pos : 0 < q := zero_lt_one.trans hq_gt1
    let C₀ : ℝ := ∫ t : ℝ, (1 + t ^ 2) ^ (-q / 2)
    have hC₀_nn : 0 ≤ C₀ := integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
    have hsum : p⁻¹ + q⁻¹ = 1 := by dsimp [q]; field_simp [hp_pos.ne', hp_sub.ne']; ring
    refine ⟨C₀ ^ (1 / q), Real.rpow_nonneg hC₀_nn _, fun σ z hσ ↦ ⟨ENNReal.ofReal q, ⟨?_⟩, ?_⟩⟩
    · rw [← ENNReal.ofReal_inv_of_pos hp_pos, ← ENNReal.ofReal_inv_of_pos hq_pos,
        ← ENNReal.ofReal_add (inv_nonneg.mpr hp_pos.le) (inv_nonneg.mpr hq_pos.le), hsum,
        ENNReal.ofReal_one, inv_one]
    · let d : ℝ := |σ - z.re|
      have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hσ)
      obtain ⟨hint, heval⟩ := integrable_and_integral_add_sq_rpow hd hq_gt1 z.im
      have hpt : ∀ y : ℝ, ‖((σ : ℂ) + (y : ℂ) * I - z)⁻¹‖ₑ ^ q =
          ENNReal.ofReal ((d ^ 2 + (y - z.im) ^ 2) ^ (-q / 2)) := fun y ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
        congr 1
        have hnsq : ‖(σ : ℂ) + (y : ℂ) * I - z‖ ^ 2 = d ^ 2 + (y - z.im) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [d, sq_abs]; ring
        rw [norm_inv, Real.inv_rpow (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _)]
        calc ‖(σ : ℂ) + (y : ℂ) * I - z‖ ^ (-q)
            = (‖(σ : ℂ) + (y : ℂ) * I - z‖ ^ 2) ^ (-q / 2) := by
                rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; ring_nf
          _ = (d ^ 2 + (y - z.im) ^ 2) ^ (-q / 2) := by rw [hnsq]
      refine eLpNorm_le_of_lintegral_enorm_rpow_le hq_pos (continuous_inv_sub_vertical hσ.symm) ?_
      simp_rw [hpt]
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (by positivity) _), heval,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hq_pos.le]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      change d ^ (1 - q) * C₀ = (C₀ ^ (1 / q) * d ^ (-(1 / p))) ^ q
      rw [Real.mul_rpow (Real.rpow_nonneg hC₀_nn _) (Real.rpow_nonneg hd.le _),
        ← Real.rpow_mul hC₀_nn, one_div, inv_mul_cancel₀ hq_pos.ne', Real.rpow_one,
        ← Real.rpow_mul hd.le, mul_comm C₀]
      congr 2; dsimp [q]; field_simp [hp_pos.ne', hp_sub.ne']; ring

private lemma integrable_and_norm_integral_div_sub_le {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Φ : ℂ → ℂ} {σ M : ℝ} {z : ℂ}, 0 ≤ M →
      Continuous (fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I)) →
      eLpNorm (fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I)) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal M → z.re ≠ σ →
      Integrable (fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I) / ((σ : ℂ) + (y : ℂ) * I - z)) volume ∧
      ‖∫ y : ℝ, Φ ((σ : ℂ) + (y : ℂ) * I) / ((σ : ℂ) + (y : ℂ) * I - z)‖ ≤
        C * |σ - z.re| ^ (-(1 / p)) * M := by
  obtain ⟨C, hC, hK⟩ := eLpNorm_inv_sub_vertical_le hp
  refine ⟨C, hC, fun {Φ σ M z} hM hcont hbd hz ↦ ?_⟩
  obtain ⟨q, htriple, hKq⟩ := hK σ z hz.symm
  have hsmul : (fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I) / ((σ : ℂ) + (y : ℂ) * I - z)) =
      fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * I - z)⁻¹ • Φ ((σ : ℂ) + (y : ℂ) * I) := by
    ext y; simp [div_eq_inv_mul]
  have hKcont := continuous_inv_sub_vertical hz
  have heLp1 := eLpNorm_smul_le_mul_eLpNorm (μ := volume) (p := q) (q := ENNReal.ofReal p)
    (r := 1) hKcont.aestronglyMeasurable hcont.aestronglyMeasurable (hpqr := htriple.symm)
  have hmul_le : eLpNorm (fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * I - z)⁻¹ •
      Φ ((σ : ℂ) + (y : ℂ) * I)) 1 volume ≤ ENNReal.ofReal (C * |σ - z.re| ^ (-(1 / p)) * M) := by
    refine heLp1.trans ((mul_le_mul' hKq hbd).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (mul_nonneg hC (Real.rpow_nonneg (abs_nonneg _) _))]
  have hint : Integrable (fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * I - z)⁻¹ •
      Φ ((σ : ℂ) + (y : ℂ) * I)) volume := by
    rw [← memLp_one_iff_integrable]
    exact hmul_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hsmul ▸ hint, ?_⟩
  rw [hsmul]
  have hnorm_le : ‖∫ y : ℝ, ((σ : ℂ) + (y : ℂ) * I - z)⁻¹ • Φ ((σ : ℂ) + (y : ℂ) * I)‖ ≤
      (eLpNorm (fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * I - z)⁻¹ •
        Φ ((σ : ℂ) + (y : ℂ) * I)) 1 volume).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable]
    exact norm_integral_le_integral_norm _
  exact hnorm_le.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hmul_le).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (abs_nonneg _) _)) hM)))

/-- On a closed vertical strip `a₁ ≤ Re s ≤ a₂` where `Φ` is holomorphic and has uniformly
bounded vertical `L^p` norms (`1 ≤ p`), `y ↦ Φ (σ + i y) / (σ + i y - z)` is integrable on `ℝ`
for every `σ ∈ [a₁, a₂]` and `z` off the line `Re s = σ`. -/
theorem integrable_div_sub_vertical {Φ : ℂ → ℂ} {a₁ a₂ p : ℝ} (hp : 1 ≤ p)
    (hdiff : ∀ z : ℂ, z.re ∈ Set.Icc a₁ a₂ → DifferentiableAt ℂ Φ z)
    (hbd : ∃ M : ℝ, ∀ σ ∈ Set.Icc a₁ a₂,
      eLpNorm (fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I)) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal M)
    {σ : ℝ} (hσ : σ ∈ Set.Icc a₁ a₂) {z : ℂ} (hz : z.re ≠ σ) :
    Integrable (fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I) / ((σ : ℂ) + (y : ℂ) * I - z)) volume := by
  obtain ⟨M, hM⟩ := hbd
  obtain ⟨_, _, hbound⟩ := integrable_and_norm_integral_div_sub_le hp
  have hcont : Continuous (fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I)) :=
    continuous_iff_continuousAt.mpr fun y ↦
      (hdiff _ (by simpa using hσ)).continuousAt.comp
        (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousAt
  exact (hbound (le_max_right M 0) hcont
    ((hM σ hσ).trans (ENNReal.ofReal_le_ofReal (le_max_left M 0))) hz).1

private lemma exists_gt_lt_of_integrable_nonneg {φ : ℝ → ℝ}
    (hφ : Integrable φ volume) (hφ0 : ∀ y, 0 ≤ φ y) (M₀ : ℝ) : ∃ S > M₀, φ S < 1 := by
  by_contra h; push Not at h
  have hI0 : 0 ≤ ∫ y, φ y := integral_nonneg hφ0
  set L : ℝ := M₀ + (∫ y, φ y) + 1
  have hvol : ∫ _ in Ioc M₀ L, (1 : ℝ) = L - M₀ := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith)]
  have hle : L - M₀ ≤ ∫ y in Ioc M₀ L, φ y :=
    hvol ▸ setIntegral_mono_on (integrableOn_const (by simp)) hφ.integrableOn
      measurableSet_Ioc fun y hy ↦ h y hy.1
  linarith [setIntegral_le_integral (s := Ioc M₀ L) hφ (ae_of_all _ hφ0)]

private lemma verticalStrip_cauchy_aux {Φ : ℂ → ℂ} {a₁ a₂ p : ℝ} (ha : a₁ ≤ a₂) (hp : 1 ≤ p)
    (hdiff : ∀ z : ℂ, z.re ∈ Set.Icc a₁ a₂ → DifferentiableAt ℂ Φ z)
    (hbd : ∃ M : ℝ, ∀ σ ∈ Set.Icc a₁ a₂,
      eLpNorm (fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I)) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal M)
    {z c : ℂ} (hz₁ : z.re ≠ a₁) (hz₂ : z.re ≠ a₂)
    (hrect : ∀ S : ℝ, |z.im| + 1 < S →
      (∫ x : ℝ in a₁..a₂, ((x : ℂ) + ((-S : ℝ) : ℂ) * I - z)⁻¹ •
          Φ ((x : ℂ) + ((-S : ℝ) : ℂ) * I)) -
        (∫ x : ℝ in a₁..a₂, ((x : ℂ) + (S : ℂ) * I - z)⁻¹ • Φ ((x : ℂ) + (S : ℂ) * I)) +
        I • (∫ y : ℝ in (-S)..S, ((a₂ : ℂ) + (y : ℂ) * I - z)⁻¹ • Φ ((a₂ : ℂ) + (y : ℂ) * I)) -
        I • (∫ y : ℝ in (-S)..S, ((a₁ : ℂ) + (y : ℂ) * I - z)⁻¹ • Φ ((a₁ : ℂ) + (y : ℂ) * I)) =
        c) :
    (2 * Real.pi : ℂ)⁻¹ *
        ((∫ y : ℝ, Φ ((a₂ : ℂ) + (y : ℂ) * I) / ((a₂ : ℂ) + (y : ℂ) * I - z)) -
          (∫ y : ℝ, Φ ((a₁ : ℂ) + (y : ℂ) * I) / ((a₁ : ℂ) + (y : ℂ) * I - z))) =
      c / (2 * Real.pi * I) := by
  obtain ⟨M, hM⟩ := hbd
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hcont_strip : ContinuousOn Φ (Icc a₁ a₂ ×ℂ univ) := fun w hw ↦
    (hdiff w hw.1).continuousAt.continuousWithinAt
  let g : ℝ × ℝ → ℝ := fun q ↦ ‖Φ ((q.1 : ℂ) + (q.2 : ℂ) * I)‖ ^ p
  have hg_aes : AEStronglyMeasurable g ((volume.restrict (Icc a₁ a₂)).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    have hcomp : ContinuousOn (fun q : ℝ × ℝ ↦ Φ ((q.1 : ℂ) + (q.2 : ℂ) * I))
        (Icc a₁ a₂ ×ˢ univ) :=
      hcont_strip.comp ((continuous_ofReal.comp continuous_fst).add
        ((continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn
        fun q hq ↦ ⟨by simpa using hq.1, mem_univ _⟩
    exact (hcomp.norm.rpow_const fun _ _ ↦ Or.inr hp_pos.le).aestronglyMeasurable
      (measurableSet_Icc.prod MeasurableSet.univ)
  have hg_int : Integrable g ((volume.restrict (Icc a₁ a₂)).prod volume) := by
    refine ⟨hg_aes, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    change ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (g q) ∂((volume.restrict (Icc a₁ a₂)).prod volume) < ⊤
    have hmeas : AEMeasurable (fun q : ℝ × ℝ ↦ ENNReal.ofReal (g q))
        ((volume.restrict (Icc a₁ a₂)).prod volume) :=
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable hg_aes.aemeasurable
    rw [lintegral_prod _ hmeas]
    have hslice : ∫⁻ x in Icc a₁ a₂, ∫⁻ y : ℝ, ENNReal.ofReal (g (x, y)) ≤
        ∫⁻ _ in Icc a₁ a₂, ENNReal.ofReal (max M 0) ^ p := by
      refine setLIntegral_mono_ae aemeasurable_const (ae_of_all _ fun x hx ↦ ?_)
      have hcont_x : Continuous (fun y : ℝ ↦ Φ ((x : ℂ) + (y : ℂ) * I)) :=
        continuous_iff_continuousAt.mpr fun y ↦ (hdiff _ (by simpa using hx)).continuousAt.comp
          (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousAt
      have hrp := lintegral_enorm_rpow_le_of_eLpNorm_le hp_pos hcont_x
        ((hM x hx).trans (ENNReal.ofReal_le_ofReal (le_max_left M 0)))
      refine le_trans (le_of_eq (lintegral_congr fun y ↦ ?_)) hrp
      dsimp [g]; rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
    calc ∫⁻ x in Icc a₁ a₂, ∫⁻ y : ℝ, ENNReal.ofReal (g (x, y))
        ≤ ∫⁻ _ in Icc a₁ a₂, ENNReal.ofReal (max M 0) ^ p := hslice
      _ = ENNReal.ofReal (max M 0) ^ p * volume (Icc a₁ a₂) := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top)
          (by simp [Real.volume_Icc])
  let hE : ℝ → ℝ := fun y ↦ ∫ x in Icc a₁ a₂, ‖Φ ((x : ℂ) + (y : ℂ) * I)‖ ^ p
  have hhE : Integrable hE volume := hg_int.integral_prod_right
  choose S hSgt hSφ using fun n : ℕ ↦ exists_gt_lt_of_integrable_nonneg (hhE.add hhE.comp_neg)
    (fun _ ↦ add_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
    (max (n : ℝ) (|z.im| + 1))
  have hS_top : Tendsto S atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (le_max_left (n : ℝ) _).trans (hSgt n).le)
      tendsto_natCast_atTop_atTop
  have hhoriz : ∀ (n : ℕ) (σ : ℝ), (σ = S n ∨ σ = -S n) →
      ‖∫ x : ℝ in a₁..a₂, ((x : ℂ) + (σ : ℂ) * I - z)⁻¹ • Φ ((x : ℂ) + (σ : ℂ) * I)‖ ≤
        (S n - |z.im|)⁻¹ * (a₂ - a₁ + 1) := fun n σ hσ ↦ by
    have hSn : |z.im| + 1 < S n := (le_max_right _ _).trans_lt (hSgt n)
    have hden_pos : 0 < S n - |z.im| := by linarith
    have hσ_ne : σ ≠ z.im := by
      rcases hσ with rfl | rfl <;> linarith [le_abs_self z.im, neg_abs_le z.im]
    have hFc : ContinuousOn (fun x : ℝ ↦ Φ ((x : ℂ) + (σ : ℂ) * I)) (Icc a₁ a₂) :=
      hcont_strip.comp (continuous_ofReal.add continuous_const).continuousOn
        fun x hx ↦ ⟨by simpa using hx, mem_univ _⟩
    have hinv_c : ContinuousOn (fun x : ℝ ↦ ‖((x : ℂ) + (σ : ℂ) * I - z)⁻¹‖) (Icc a₁ a₂) :=
      (((continuous_ofReal.add continuous_const).sub continuous_const).inv₀ fun _ h0 ↦
        hσ_ne (by simpa [sub_eq_zero] using congrArg Complex.im h0)).norm.continuousOn
    have hrpow_c : ContinuousOn (fun x : ℝ ↦ ‖Φ ((x : ℂ) + (σ : ℂ) * I)‖ ^ p) (Icc a₁ a₂) :=
      hFc.norm.rpow_const fun _ _ ↦ Or.inr hp_pos.le
    have hE_le : hE σ ≤ 1 := by
      have hlt : hE (S n) + hE (-S n) < 1 := hSφ n
      have hnn1 : 0 ≤ hE (S n) := integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      have hnn2 : 0 ≤ hE (-S n) := integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      rcases hσ with rfl | rfl <;> linarith
    have hvol : ∫ _ in Icc a₁ a₂, (1 : ℝ) = a₂ - a₁ := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr ha)]
    calc ‖∫ x : ℝ in a₁..a₂, ((x : ℂ) + (σ : ℂ) * I - z)⁻¹ • Φ ((x : ℂ) + (σ : ℂ) * I)‖
        ≤ ∫ x : ℝ in a₁..a₂, ‖((x : ℂ) + (σ : ℂ) * I - z)⁻¹ • Φ ((x : ℂ) + (σ : ℂ) * I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm ha
      _ = ∫ x in Icc a₁ a₂, ‖((x : ℂ) + (σ : ℂ) * I - z)⁻¹‖ * ‖Φ ((x : ℂ) + (σ : ℂ) * I)‖ := by
          rw [intervalIntegral.integral_of_le ha, ← integral_Icc_eq_integral_Ioc]; simp
      _ ≤ ∫ x in Icc a₁ a₂, (S n - |z.im|)⁻¹ * (1 + ‖Φ ((x : ℂ) + (σ : ℂ) * I)‖ ^ p) :=
          setIntegral_mono_on (hinv_c.mul hFc.norm).integrableOn_Icc
            ((continuousOn_const.add hrpow_c).const_mul _).integrableOn_Icc
            measurableSet_Icc fun x _ ↦ mul_le_mul (by
              have him : S n - |z.im| ≤ |((x : ℂ) + (σ : ℂ) * I - z).im| := by
                simp only [sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
                  mul_zero, add_zero, zero_add]
                rcases hσ with rfl | rfl
                · exact (show _ ≤ S n - z.im by linarith [le_abs_self z.im]).trans (le_abs_self _)
                · exact (show _ ≤ -(-S n - z.im) by linarith [neg_abs_le z.im]).trans
                    (neg_le_abs _)
              rw [norm_inv]; exact inv_anti₀ hden_pos (him.trans (abs_im_le_norm _))) (by
              by_cases hw : ‖Φ ((x : ℂ) + (σ : ℂ) * I)‖ ≤ 1
              · exact hw.trans (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
              · have hpow : ‖Φ ((x : ℂ) + (σ : ℂ) * I)‖ ≤ ‖Φ ((x : ℂ) + (σ : ℂ) * I)‖ ^ p := by
                  simpa only [Real.rpow_one] using
                    Real.rpow_le_rpow_of_exponent_le (not_le.mp hw).le hp
                exact hpow.trans (le_add_of_nonneg_left zero_le_one))
              (norm_nonneg _) (by positivity)
      _ = (S n - |z.im|)⁻¹ * (a₂ - a₁ + hE σ) := by
          rw [integral_const_mul,
            integral_add (integrableOn_const (by simp [Real.volume_Icc])) hrpow_c.integrableOn_Icc,
            hvol]
      _ ≤ (S n - |z.im|)⁻¹ * (a₂ - a₁ + 1) := by gcongr
  have hinv_t : Tendsto (fun n ↦ (S n - |z.im|)⁻¹ * (a₂ - a₁ + 1)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (by simpa only [sub_eq_add_neg] using hS_top.atTop_add tendsto_const_nhds)).mul_const
      (a₂ - a₁ + 1)
  have ha₁_int : Integrable (fun y : ℝ ↦ ((a₁ : ℂ) + (y : ℂ) * I - z)⁻¹ •
      Φ ((a₁ : ℂ) + (y : ℂ) * I)) volume := by
    simpa only [div_eq_inv_mul, smul_eq_mul] using
      integrable_div_sub_vertical hp hdiff ⟨M, hM⟩ (left_mem_Icc.mpr ha) hz₁
  have ha₂_int : Integrable (fun y : ℝ ↦ ((a₂ : ℂ) + (y : ℂ) * I - z)⁻¹ •
      Φ ((a₂ : ℂ) + (y : ℂ) * I)) volume := by
    simpa only [div_eq_inv_mul, smul_eq_mul] using
      integrable_div_sub_vertical hp hdiff ⟨M, hM⟩ (right_mem_Icc.mpr ha) hz₂
  have htot := (((squeeze_zero_norm (fun n ↦ hhoriz n (-S n) (Or.inr rfl)) hinv_t).sub
      (squeeze_zero_norm (fun n ↦ hhoriz n (S n) (Or.inl rfl)) hinv_t)).add
    ((intervalIntegral_tendsto_integral ha₂_int (tendsto_neg_atTop_atBot.comp hS_top)
      hS_top).const_smul I)).sub
    ((intervalIntegral_tendsto_integral ha₁_int (tendsto_neg_atTop_atBot.comp hS_top)
      hS_top).const_smul I)
  have heq_rect : ∀ n : ℕ, (((∫ x : ℝ in a₁..a₂, ((x : ℂ) + ↑(Neg.neg (S n)) * I - z)⁻¹ •
          Φ ((x : ℂ) + ↑(Neg.neg (S n)) * I)) -
        (∫ x : ℝ in a₁..a₂, ((x : ℂ) + (S n : ℂ) * I - z)⁻¹ • Φ ((x : ℂ) + (S n : ℂ) * I))) +
        I • (∫ y : ℝ in ((Neg.neg ∘ S) n)..S n, ((a₂ : ℂ) + (y : ℂ) * I - z)⁻¹ •
          Φ ((a₂ : ℂ) + (y : ℂ) * I))) -
        I • (∫ y : ℝ in ((Neg.neg ∘ S) n)..S n, ((a₁ : ℂ) + (y : ℂ) * I - z)⁻¹ •
          Φ ((a₁ : ℂ) + (y : ℂ) * I)) = c := fun n ↦
    hrect (S n) ((le_max_right (n : ℝ) (|z.im| + 1)).trans_lt (hSgt n))
  have hlim_eq := tendsto_nhds_unique (htot.congr heq_rect) tendsto_const_nhds
  simp only [sub_zero, zero_add, smul_eq_mul, ← mul_sub] at hlim_eq
  have hdiv : (∫ y : ℝ, Φ ((a₂ : ℂ) + (y : ℂ) * I) / ((a₂ : ℂ) + (y : ℂ) * I - z)) -
      (∫ y : ℝ, Φ ((a₁ : ℂ) + (y : ℂ) * I) / ((a₁ : ℂ) + (y : ℂ) * I - z)) = c / I := by
    have hre : ∀ σ : ℝ, (fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I) / ((σ : ℂ) + (y : ℂ) * I - z)) =
        fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * I - z)⁻¹ * Φ ((σ : ℂ) + (y : ℂ) * I) := fun _ ↦ by
      ext y; simp [div_eq_inv_mul]
    rw [hre a₂, hre a₁, eq_div_iff I_ne_zero, mul_comm]
    exact hlim_eq
  rw [hdiv]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  field_simp [hpi, I_ne_zero]

/-- **Vertical-strip Cauchy integral formula** (`p ≥ 1`): for a function `Φ` holomorphic on the
closed strip `a₁ ≤ Re s ≤ a₂` with uniformly bounded vertical `L^p` norms and `z` strictly inside
the strip (`a₁ < z.re < a₂`), the difference of vertical Cauchy integrals equals `Φ z`. -/
theorem integral_cauchy_verticalStrip_eq_of_mem {Φ : ℂ → ℂ} {a₁ a₂ p : ℝ} (hp : 1 ≤ p)
    (hdiff : ∀ z : ℂ, z.re ∈ Set.Icc a₁ a₂ → DifferentiableAt ℂ Φ z)
    (hbd : ∃ M : ℝ, ∀ σ ∈ Set.Icc a₁ a₂,
      eLpNorm (fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I)) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal M)
    {z : ℂ} (hz₁ : a₁ < z.re) (hz₂ : z.re < a₂) :
    (2 * Real.pi : ℂ)⁻¹ *
        ((∫ y : ℝ, Φ ((a₂ : ℂ) + (y : ℂ) * I) / ((a₂ : ℂ) + (y : ℂ) * I - z)) -
          (∫ y : ℝ, Φ ((a₁ : ℂ) + (y : ℂ) * I) / ((a₁ : ℂ) + (y : ℂ) * I - z))) =
      Φ z := by
  have hrect : ∀ S : ℝ, |z.im| + 1 < S →
      (∫ x : ℝ in a₁..a₂, ((x : ℂ) + ((-S : ℝ) : ℂ) * I - z)⁻¹ •
          Φ ((x : ℂ) + ((-S : ℝ) : ℂ) * I)) -
        (∫ x : ℝ in a₁..a₂, ((x : ℂ) + (S : ℂ) * I - z)⁻¹ • Φ ((x : ℂ) + (S : ℂ) * I)) +
        I • (∫ y : ℝ in (-S)..S, ((a₂ : ℂ) + (y : ℂ) * I - z)⁻¹ • Φ ((a₂ : ℂ) + (y : ℂ) * I)) -
        I • (∫ y : ℝ in (-S)..S, ((a₁ : ℂ) + (y : ℂ) * I - z)⁻¹ • Φ ((a₁ : ℂ) + (y : ℂ) * I)) =
        (2 * (Real.pi : ℂ) * I) • Φ z := fun S hS ↦
    integral_boundary_rect_sub_inv_smul (E := ℂ) (F := Φ) hz₁ hz₂
      (by linarith [neg_abs_le z.im]) (by linarith [le_abs_self z.im]) fun w hw ↦ hdiff w hw.1
  have hres := verticalStrip_cauchy_aux (hz₁.trans hz₂).le hp hdiff hbd hz₁.ne' hz₂.ne hrect
  rw [hres, smul_eq_mul]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  field_simp [hpi, I_ne_zero]

/-- **Vertical-strip Cauchy vanishing theorem** (`p ≥ 1`): for `z` outside the closed vertical
strip `a₁ ≤ Re s ≤ a₂` (with `a₁ < a₂`), the difference of vertical Cauchy integrals equals `0`. -/
theorem integral_cauchy_verticalStrip_eq_zero_of_notMem {Φ : ℂ → ℂ} {a₁ a₂ p : ℝ}
    (ha : a₁ < a₂) (hp : 1 ≤ p)
    (hdiff : ∀ z : ℂ, z.re ∈ Set.Icc a₁ a₂ → DifferentiableAt ℂ Φ z)
    (hbd : ∃ M : ℝ, ∀ σ ∈ Set.Icc a₁ a₂,
      eLpNorm (fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I)) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal M)
    {z : ℂ} (hz : z.re < a₁ ∨ a₂ < z.re) :
    (2 * Real.pi : ℂ)⁻¹ *
        ((∫ y : ℝ, Φ ((a₂ : ℂ) + (y : ℂ) * I) / ((a₂ : ℂ) + (y : ℂ) * I - z)) -
          (∫ y : ℝ, Φ ((a₁ : ℂ) + (y : ℂ) * I) / ((a₁ : ℂ) + (y : ℂ) * I - z))) =
      0 := by
  have hz₁ : z.re ≠ a₁ := by rcases hz with h | h <;> linarith
  have hz₂ : z.re ≠ a₂ := by rcases hz with h | h <;> linarith
  have hres := verticalStrip_cauchy_aux ha.le hp hdiff hbd hz₁ hz₂ (c := 0) fun S hS ↦ by
    have hSpos : -S ≤ S := by linarith [abs_nonneg z.im]
    have hrec_diff : DifferentiableOn ℂ (fun w ↦ (w - z)⁻¹ • Φ w)
        ([[a₁, a₂]] ×ℂ [[-S, S]]) := fun w hw ↦ by
      rw [uIcc_of_le ha.le, uIcc_of_le hSpos] at hw
      have hne : w - z ≠ 0 := fun h0 ↦ by
        have hre : w.re = z.re := by simpa [sub_eq_zero] using congrArg Complex.re h0
        rcases hz with h | h <;> linarith [hw.1.1, hw.1.2]
      exact (((differentiableAt_id.sub_const z).inv hne).smul (hdiff w hw.1)).differentiableWithinAt
    exact integral_boundary_rect_eq_zero_of_differentiableOn (fun w ↦ (w - z)⁻¹ • Φ w)
      ⟨a₁, -S⟩ ⟨a₂, S⟩ hrec_diff
  simpa using hres

end VerticalStripCauchy

/-! ### Part 5: Half-Plane Cauchy Formula, Poisson Integral, and Vertical Monotonicity -/

namespace LeftHalfPlaneHardySpace

section CauchyPoissonMono

variable {a p : ℝ} [hp : Fact (1 ≤ p)] (Φ : LeftHalfPlaneHardySpace a p)

/-- On any vertical line `Re s = a' < a`, the Cauchy integrand `y ↦ Φ (a' + i y) / (a' + i y - z)`
is integrable whenever `z.re ≠ a'`. -/
theorem integrable_div_sub_vertical {a' : ℝ} (ha' : a' < a) {z : ℂ} (hz : z.re ≠ a') :
    Integrable (fun y : ℝ ↦ Φ ((a' : ℂ) + (y : ℂ) * I) / ((a' : ℂ) + (y : ℂ) * I - z)) volume :=
  (integrable_and_norm_integral_div_sub_le hp.out).choose_spec.2 (norm_nonneg Φ)
    (Φ.continuous_vertical ha') (Φ.eLpNorm_vertical_le_norm ha') hz |>.1

private lemma tendsto_cauchy_vertical_atBot {x₀ : ℝ} {z : ℂ} (hx₀a : x₀ ≤ a) (hx₀z : x₀ ≤ z.re) :
    Tendsto (fun n : ℕ ↦ ∫ y : ℝ,
      Φ (((x₀ - (n + 1 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I) /
        (((x₀ - (n + 1 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I - z)) atTop (𝓝 0) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp.out
  obtain ⟨C, hC, hbound⟩ := integrable_and_norm_integral_div_sub_le hp.out
  have hdecay : Tendsto (fun n : ℕ ↦ C * ((n : ℝ) + 1) ^ (-(1 / p)) * ‖Φ‖) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(1 / p))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (one_div_pos.mpr hp_pos)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (tendsto_const_nhds.mul ht1).mul_const ‖Φ‖
  refine squeeze_zero_norm (fun n ↦ ?_) hdecay
  let σ : ℝ := x₀ - (n + 1 : ℝ)
  have hσa : σ < a := by dsimp [σ]; linarith
  have hσz : z.re ≠ σ := by dsimp [σ]; linarith
  have hnorm := (hbound (norm_nonneg Φ) (Φ.continuous_vertical hσa)
    (Φ.eLpNorm_vertical_le_norm hσa) hσz).2
  have habs : (n : ℝ) + 1 ≤ |σ - z.re| :=
    (show (n : ℝ) + 1 ≤ -(σ - z.re) by dsimp [σ]; linarith).trans (neg_le_abs _)
  have hrpow : |σ - z.re| ^ (-(1 / p)) ≤ ((n : ℝ) + 1) ^ (-(1 / p)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) habs (by linarith [one_div_pos.mpr hp_pos])
  exact hnorm.trans (by gcongr)

/-- **Half-plane Cauchy integral formula** (`p ≥ 1`): for `a' < a` and `z.re < a'`,
`(2π)⁻¹ ∫ y, Φ (a' + i y) / (a' + i y - z) dy = Φ z`. -/
theorem cauchy_integral_of_lt_of_re_lt {a' : ℝ} (ha' : a' < a) {z : ℂ} (hz : z.re < a') :
    (2 * Real.pi : ℂ)⁻¹ *
        ∫ y : ℝ, Φ ((a' : ℂ) + (y : ℂ) * I) / ((a' : ℂ) + (y : ℂ) * I - z) =
      Φ z := by
  have hstrip : ∀ n : ℕ, (2 * Real.pi : ℂ)⁻¹ *
      ((∫ y : ℝ, Φ ((a' : ℂ) + (y : ℂ) * I) / ((a' : ℂ) + (y : ℂ) * I - z)) -
        (∫ y : ℝ, Φ (((z.re - (n + 1 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I) /
          (((z.re - (n + 1 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I - z))) = Φ z := fun n ↦
    integral_cauchy_verticalStrip_eq_of_mem hp.out
      (fun w hw ↦ Φ.differentiableOn.differentiableAt
        ((isOpen_leftHalfPlane a).mem_nhds (hw.2.trans_lt ha')))
      ⟨‖Φ‖, fun σ hσ ↦ Φ.eLpNorm_vertical_le_norm (hσ.2.trans_lt ha')⟩ (by linarith) hz
  have ht : Tendsto (fun n : ℕ ↦ (2 * Real.pi : ℂ)⁻¹ *
      ((∫ y : ℝ, Φ ((a' : ℂ) + (y : ℂ) * I) / ((a' : ℂ) + (y : ℂ) * I - z)) -
        (∫ y : ℝ, Φ (((z.re - (n + 1 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I) /
          (((z.re - (n + 1 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I - z)))) atTop
      (𝓝 ((2 * Real.pi : ℂ)⁻¹ *
        ((∫ y : ℝ, Φ ((a' : ℂ) + (y : ℂ) * I) / ((a' : ℂ) + (y : ℂ) * I - z)) - 0))) :=
    (tendsto_const_nhds.sub (Φ.tendsto_cauchy_vertical_atBot (hz.trans ha').le le_rfl)).const_mul _
  simpa using tendsto_nhds_unique (ht.congr hstrip) tendsto_const_nhds

/-- **Exterior half-plane Cauchy vanishing theorem** (`p ≥ 1`): for `a' < a` and `a' < z.re`,
`(2π)⁻¹ ∫ y, Φ (a' + i y) / (a' + i y - z) dy = 0`. -/
theorem cauchy_integral_of_lt_of_re_gt {a' : ℝ} (ha' : a' < a) {z : ℂ} (hz : a' < z.re) :
    (2 * Real.pi : ℂ)⁻¹ *
        ∫ y : ℝ, Φ ((a' : ℂ) + (y : ℂ) * I) / ((a' : ℂ) + (y : ℂ) * I - z) =
      0 := by
  have hstrip : ∀ n : ℕ, (2 * Real.pi : ℂ)⁻¹ *
      ((∫ y : ℝ, Φ ((a' : ℂ) + (y : ℂ) * I) / ((a' : ℂ) + (y : ℂ) * I - z)) -
        (∫ y : ℝ, Φ (((a' - (n + 1 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I) /
          (((a' - (n + 1 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I - z))) = 0 := fun n ↦
    integral_cauchy_verticalStrip_eq_zero_of_notMem (by linarith) hp.out
      (fun w hw ↦ Φ.differentiableOn.differentiableAt
        ((isOpen_leftHalfPlane a).mem_nhds (hw.2.trans_lt ha')))
      ⟨‖Φ‖, fun σ hσ ↦ Φ.eLpNorm_vertical_le_norm (hσ.2.trans_lt ha')⟩ (Or.inr hz)
  have ht : Tendsto (fun n : ℕ ↦ (2 * Real.pi : ℂ)⁻¹ *
      ((∫ y : ℝ, Φ ((a' : ℂ) + (y : ℂ) * I) / ((a' : ℂ) + (y : ℂ) * I - z)) -
        (∫ y : ℝ, Φ (((a' - (n + 1 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I) /
          (((a' - (n + 1 : ℝ) : ℝ) : ℂ) + (y : ℂ) * I - z)))) atTop
      (𝓝 ((2 * Real.pi : ℂ)⁻¹ *
        ((∫ y : ℝ, Φ ((a' : ℂ) + (y : ℂ) * I) / ((a' : ℂ) + (y : ℂ) * I - z)) - 0))) :=
    (tendsto_const_nhds.sub (Φ.tendsto_cauchy_vertical_atBot ha'.le hz.le)).const_mul _
  simpa using tendsto_nhds_unique (ht.congr hstrip) tendsto_const_nhds

/-- **Interior Poisson integral representation** on `H^p(ℂ_{<a})` (`p ≥ 1`): for `a' < a` and
`z.re < a'`, `Φ z = ∫ y : ℝ, Real.poissonKernelRight (a' - z.re) (z.im - y) • Φ (a' + i y)`. -/
theorem eq_integral_poissonKernelRight_of_lt {a' : ℝ} (ha' : a' < a) {z : ℂ} (hz : z.re < a') :
    Φ z = ∫ y : ℝ, Real.poissonKernelRight (a' - z.re) (z.im - y) • Φ ((a' : ℂ) + (y : ℂ) * I) := by
  let w : ℂ := ⟨2 * a' - z.re, z.im⟩
  have hw_gt : a' < w.re := by dsimp [w]; linarith
  have hz_eq := Φ.cauchy_integral_of_lt_of_re_lt ha' hz
  have hw_eq := Φ.cauchy_integral_of_lt_of_re_gt ha' hw_gt
  have hint_z := Φ.integrable_div_sub_vertical ha' hz.ne
  have hint_w := Φ.integrable_div_sub_vertical ha' hw_gt.ne'
  have hsub : Φ z = (2 * Real.pi : ℂ)⁻¹ *
      ∫ y : ℝ, (Φ ((a' : ℂ) + (y : ℂ) * I) / ((a' : ℂ) + (y : ℂ) * I - z) -
        Φ ((a' : ℂ) + (y : ℂ) * I) / ((a' : ℂ) + (y : ℂ) * I - w)) := by
    calc Φ z = Φ z - 0 := (sub_zero _).symm
      _ = (2 * Real.pi : ℂ)⁻¹ *
            ((∫ y : ℝ, Φ ((a' : ℂ) + (y : ℂ) * I) / ((a' : ℂ) + (y : ℂ) * I - z)) -
              (∫ y : ℝ, Φ ((a' : ℂ) + (y : ℂ) * I) / ((a' : ℂ) + (y : ℂ) * I - w))) := by
            rw [← hz_eq, ← hw_eq, mul_sub]
      _ = (2 * Real.pi : ℂ)⁻¹ *
            ∫ y : ℝ, (Φ ((a' : ℂ) + (y : ℂ) * I) / ((a' : ℂ) + (y : ℂ) * I - z) -
              Φ ((a' : ℂ) + (y : ℂ) * I) / ((a' : ℂ) + (y : ℂ) * I - w)) := by
            rw [integral_sub hint_z hint_w]
  rw [hsub, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hD : 0 < a' - z.re := sub_pos.mpr hz
  have hden : ((a' - z.re : ℝ) : ℂ) ^ 2 + ((z.im - y : ℝ) : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (show 0 < (a' - z.re) ^ 2 + (z.im - y) ^ 2 by positivity).ne'
  have hz_ne : (a' : ℂ) + (y : ℂ) * I - z ≠ 0 := fun h0 ↦
    hz.ne (by simpa using (congrArg Complex.re (sub_eq_zero.mp h0)).symm)
  have hw_ne : (a' : ℂ) + (y : ℂ) * I - w ≠ 0 := fun h0 ↦
    hw_gt.ne' (by simpa using (congrArg Complex.re (sub_eq_zero.mp h0)).symm)
  have hsz : (a' : ℂ) + (y : ℂ) * I - z = ((a' - z.re : ℝ) : ℂ) - ((z.im - y : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  have hsw : (a' : ℂ) + (y : ℂ) * I - w = -((a' - z.re : ℝ) : ℂ) - ((z.im - y : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [w]; ring
  rw [Real.poissonKernelRight_apply, Complex.real_smul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hsz] at hz_ne
  rw [hsw] at hw_ne
  rw [hsz, hsw]
  set A : ℂ := ((a' - z.re : ℝ) : ℂ)
  set B : ℂ := ((z.im - y : ℝ) : ℂ)
  have hprod : (A - B * I) * (-A - B * I) = -(A ^ 2 + B ^ 2) := by
    ring_nf; simp [I_sq]; ring
  have hden' : A ^ 2 + B ^ 2 ≠ 0 := hden
  push_cast
  have hdiff : (A - B * I)⁻¹ - (-A - B * I)⁻¹ = 2 * A / (A ^ 2 + B ^ 2) := by
    rw [inv_sub_inv hz_ne hw_ne, hprod]
    field_simp [hden']
    ring
  calc (2 * (Real.pi : ℂ))⁻¹ *
        (Φ ((a' : ℂ) + (y : ℂ) * I) / (A - B * I) -
          Φ ((a' : ℂ) + (y : ℂ) * I) / (-A - B * I))
      = (2 * (Real.pi : ℂ))⁻¹ *
          (Φ ((a' : ℂ) + (y : ℂ) * I) * ((A - B * I)⁻¹ - (-A - B * I)⁻¹)) := by
          simp only [div_eq_mul_inv, mul_sub]
    _ = (2 * (Real.pi : ℂ))⁻¹ * (Φ ((a' : ℂ) + (y : ℂ) * I) * (2 * A / (A ^ 2 + B ^ 2))) := by
          rw [hdiff]
    _ = (A / ((Real.pi : ℂ) * (A ^ 2 + B ^ 2))) * Φ ((a' : ℂ) + (y : ℂ) * I) := by
          field_simp [hpi, hden']
    _ = (((a' : ℂ) - (z.re : ℂ)) / ((Real.pi : ℂ) * (((a' : ℂ) - (z.re : ℂ)) ^ 2 +
          ((z.im : ℂ) - (y : ℂ)) ^ 2))) * Φ ((a' : ℂ) + (y : ℂ) * I) := by
          dsimp only [A, B]; push_cast; rfl

/-- **Vertical `L^p` slice monotonicity** on `H^p(ℂ_{<a})` (`p ≥ 1`): for `σ₁ ≤ σ₂ < a`,
`‖y ↦ Φ (σ₁ + i y)‖_{L^p(ℝ)} ≤ ‖y ↦ Φ (σ₂ + i y)‖_{L^p(ℝ)}`. -/
theorem eLpNorm_vertical_mono {σ₁ σ₂ : ℝ} (hσ₁₂ : σ₁ ≤ σ₂) (hσ₂ : σ₂ < a) :
    eLpNorm (fun y : ℝ ↦ Φ ((σ₁ : ℂ) + (y : ℂ) * I)) (ENNReal.ofReal p) volume ≤
      eLpNorm (fun y : ℝ ↦ Φ ((σ₂ : ℂ) + (y : ℂ) * I)) (ENNReal.ofReal p) volume := by
  rcases eq_or_lt_of_le hσ₁₂ with rfl | hlt
  · exact le_rfl
  have hp1 : 1 ≤ p := hp.out
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have hσ₁ : σ₁ < a := hlt.trans hσ₂
  have hD : 0 < σ₂ - σ₁ := sub_pos.mpr hlt
  let ρ : ℝ → ℝ := Real.poissonKernelRight (σ₂ - σ₁)
  let g : ℝ → ℂ := fun t ↦ Φ ((σ₂ : ℂ) + (t : ℂ) * I)
  have hconv : ∀ y : ℝ, Φ ((σ₁ : ℂ) + (y : ℂ) * I) =
      (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) y := fun y ↦ by
    have hre_lt : ((σ₁ : ℂ) + (y : ℂ) * I).re < σ₂ := by simpa using hlt
    have hpois := Φ.eq_integral_poissonKernelRight_of_lt hσ₂ hre_lt
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add] at hpois
    rw [hpois, convolution_def]
    dsimp only [ContinuousLinearMap.lsmul_apply]
    rw [← integral_sub_left_eq_self (fun u : ℝ ↦ ρ (y - u) • g u) volume y]
    simp only [sub_sub_cancel]
  have hjensen := ConvexOn.lintegral_ofReal_map_norm_convolution_le
    (convexOn_rpow hp1) (fun _ hx _ _ hxy ↦ Real.rpow_le_rpow hx hxy hp_pos.le)
    (ae_of_all _ (Real.poissonKernelRight_nonneg hD.le)) (Real.integral_poissonKernelRight hD)
    (Φ.continuous_vertical hσ₂).aestronglyMeasurable
  have hrew : ∀ (ψ : ℝ → ℂ), (fun y : ℝ ↦ ENNReal.ofReal (‖ψ y‖ ^ p)) =
      fun y : ℝ ↦ ‖ψ y‖ₑ ^ p := fun ψ ↦ by
    ext y; rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
  have hlint : ∫⁻ y : ℝ, ‖Φ ((σ₁ : ℂ) + (y : ℂ) * I)‖ₑ ^ p ≤ ∫⁻ t : ℝ, ‖g t‖ₑ ^ p := by
    simpa only [hconv, hrew] using hjensen
  exact eLpNorm_le_of_lintegral_enorm_rpow_le hp_pos (Φ.continuous_vertical hσ₁)
    (hlint.trans (lintegral_enorm_rpow_le_of_eLpNorm_le hp_pos (Φ.continuous_vertical hσ₂) le_rfl))

end CauchyPoissonMono

end LeftHalfPlaneHardySpace

/-! ### Part 6: Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma leftHalfPlaneHardyENorm_inv_sub_pow_ne_top {a p : ℝ} {w : ℂ} (hw : a < w.re)
    (hp : 0 < p) {k : ℕ} (hkp : 1 < (k : ℝ) * p) :
    leftHalfPlaneHardyENorm a p (fun s : ℂ ↦ ((s - w) ^ k)⁻¹) ≠ ⊤ := by
  let d : ℝ := w.re - a
  have hd : 0 < d := sub_pos.mpr hw
  obtain ⟨hint, _⟩ := integrable_and_integral_add_sq_rpow hd hkp w.im
  let C : ℝ≥0∞ := (ENNReal.ofReal (∫ y : ℝ, (d ^ 2 + (y - w.im) ^ 2) ^ (-((k : ℝ) * p) / 2))) ^
    (1 / p)
  have hC : C < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  refine ne_of_lt ((iSup_le fun σ ↦ ?_).trans_lt hC)
  have hσa : (σ : ℝ) < a := σ.2
  have hcont : Continuous (fun y : ℝ ↦ ((((σ : ℝ) : ℂ) + (y : ℂ) * I - w) ^ k)⁻¹) :=
    (((continuous_const.add (continuous_ofReal.mul continuous_const)).sub continuous_const).pow
      k).inv₀ fun y h0 ↦ by
      have hre := congrArg Complex.re (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h0))
      simp at hre
      linarith
  refine eLpNorm_le_of_lintegral_enorm_rpow_le hp hcont ?_
  rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one,
    ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (by positivity) _)]
  refine lintegral_mono fun y ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsq : d ^ 2 ≤ (w.re - σ) ^ 2 := sq_le_sq' (by dsimp [d]; linarith) (by dsimp [d]; linarith)
  have hnsq : d ^ 2 + (y - w.im) ^ 2 ≤ ‖((σ : ℝ) : ℂ) + (y : ℂ) * I - w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    calc d ^ 2 + (y - w.im) ^ 2 ≤ (w.re - σ) ^ 2 + (y - w.im) ^ 2 := by gcongr
      _ = ((σ : ℂ) + (y : ℂ) * I - w).re * ((σ : ℂ) + (y : ℂ) * I - w).re +
            ((σ : ℂ) + (y : ℂ) * I - w).im * ((σ : ℂ) + (y : ℂ) * I - w).im := by
          simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero, sub_im, add_im, mul_im, zero_add]; ring
  rw [norm_inv, norm_pow, Real.inv_rpow (pow_nonneg (norm_nonneg _) _),
    ← Real.rpow_natCast _ k, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _)]
  calc ‖((σ : ℝ) : ℂ) + (y : ℂ) * I - w‖ ^ (-((k : ℝ) * p))
      = (‖((σ : ℝ) : ℂ) + (y : ℂ) * I - w‖ ^ 2) ^ (-((k : ℝ) * p) / 2) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; ring_nf
    _ ≤ (d ^ 2 + (y - w.im) ^ 2) ^ (-((k : ℝ) * p) / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hnsq (by linarith)

/-- Concrete witness in `H^p(ℂ_{<a})` for all `1 ≤ p`: `s ↦ ((s - w) ^ 2)⁻¹` whenever
`a < w.re`. -/
theorem isInLeftHalfPlaneHardy_inv_sub_sq {a p : ℝ} {w : ℂ} (hw : a < w.re) (hp : 1 ≤ p) :
    IsInLeftHalfPlaneHardy a p (fun s ↦ ((s - w) ^ 2)⁻¹) := by
  refine ⟨fun s hs ↦ ?_, leftHalfPlaneHardyENorm_inv_sub_pow_ne_top hw (zero_lt_one.trans_le hp)
      (by push_cast; linarith)⟩
  have hne : s - w ≠ 0 := fun h0 ↦ by
    have hre : s.re = w.re := by simpa [sub_eq_zero] using congrArg Complex.re h0
    linarith [mem_leftHalfPlane_iff.mp hs]
  exact (((differentiableAt_id.sub_const w).pow 2).inv (pow_ne_zero 2 hne)).differentiableWithinAt

/-- Concrete witness in `H^p(ℂ_{<a})` for all `1 < p`: `s ↦ (s - w)⁻¹` whenever `a < w.re`. -/
theorem isInLeftHalfPlaneHardy_inv_sub {a p : ℝ} {w : ℂ} (hw : a < w.re) (hp : 1 < p) :
    IsInLeftHalfPlaneHardy a p (fun s ↦ (s - w)⁻¹) := by
  refine ⟨fun s hs ↦ ?_, ?_⟩
  · have hne : s - w ≠ 0 := fun h0 ↦ by
      have hre : s.re = w.re := by simpa [sub_eq_zero] using congrArg Complex.re h0
      linarith [mem_leftHalfPlane_iff.mp hs]
    exact ((differentiableAt_id.sub_const w).inv hne).differentiableWithinAt
  · simpa using leftHalfPlaneHardyENorm_inv_sub_pow_ne_top hw (zero_lt_one.trans hp) (k := 1)
      (by simpa using hp)

/-- Negative witness: the nonzero constant function `1` never belongs to `H^p(ℂ_{<a})` for
`p > 0`. -/
theorem not_isInLeftHalfPlaneHardy_const_one {a p : ℝ} (hp : 0 < p) :
    ¬ IsInLeftHalfPlaneHardy a p (fun _ ↦ 1) := by
  intro ⟨_, hbd⟩
  have hel := eLpNorm_vertical_le_leftHalfPlaneHardyENorm (a := a) (p := p)
    (Φ := fun _ : ℂ ↦ (1 : ℂ)) (σ := a - 1) (sub_one_lt a)
  have htop : eLpNorm (fun _ : ℝ ↦ (1 : ℂ)) (ENNReal.ofReal p) volume = ⊤ := by
    by_contra hne
    have hlt : eLpNorm (fun _ : ℝ ↦ (1 : ℂ)) (ENNReal.ofReal p) volume < ⊤ :=
      lt_top_iff_ne_top.mpr hne
    rw [eLpNorm_const_lt_top_iff (ENNReal.ofReal_ne_zero_iff.mpr hp)
      ENNReal.ofReal_ne_top] at hlt
    simp at hlt
  rw [htop, top_le_iff] at hel
  exact hbd hel

end Witnesses

end Complex
