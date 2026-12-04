module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Half-Line $L^1$ Convolution and Subcritical Volterra Resolvents

Causal convolution on $[0, \infty)$ for extended-real (`ℝ≥0∞`) and real-valued functions, Tonelli
and Young $L^1([0, \infty))$ multiplicativity, weighted first-moment convolution identities,
Neumann-series construction of the subcritical Volterra resolvent
$\psi = \varphi + \psi * \varphi$ when $\|\varphi\|_{L^1([0, \infty))} < 1$, everywhere
solvability for bounded kernels, $L^1$ uniqueness, exact $L^1$ norm and first-moment formulas,
Fubini's tail-integral identity, and exponential positive and critical sharpness witnesses.

## Main declarations

`halfLineConvENN`, `halfLineConvENN_comm`, `measurable_halfLineConvENN`,
`lintegral_Ici_mul_halfLineConvENN`, `lintegral_Ici_halfLineConvENN`,
`lintegral_Ici_ofReal_mul_halfLineConvENN`, `halfLineConv`, `halfLineConv_eq_zero_of_nonpos`,
`halfLineConv_eq_setIntegral_Ioc`, `halfLineConv_eq_intervalIntegral`, `halfLineConv_nonneg`,
`halfLineConv_comm`, `measurable_halfLineConv`, `ae_integrableOn_Icc_mul_sub`,
`integrableOn_halfLineConv_Ici`, `setIntegral_Ici_halfLineConv`, `halfLineConvPowENN`,
`lintegral_Ici_halfLineConvPowENN`, `lintegral_Ici_ofReal_mul_halfLineConvPowENN`,
`halfLineResolvent`, `IsHalfLineVolterraResolvent`, `integrableOn_halfLineResolvent_Ici`,
`setIntegral_Ici_halfLineResolvent`, `ae_halfLineResolvent_eq`,
`isHalfLineVolterraResolvent_halfLineResolvent_of_bdd`,
`setIntegral_Ici_eq_div_one_sub_of_resolvent`,
`IsHalfLineVolterraResolvent.setIntegral_Ici_eq_div_one_sub`, `ae_eq_of_resolvent_ae`,
`integrableOn_mul_id_Ici_of_resolvent`, `setIntegral_Ici_mul_id_eq_of_resolvent`,
`setIntegral_Ici_mul_id_le_of_resolvent`, `setIntegral_Icc_setIntegral_Ioi_sub`,
`setIntegral_Ioc_setIntegral_Ioi_sub`, `isHalfLineVolterraResolvent_half_exp`,
`setIntegral_Ici_half_exp_resolvent`, `setIntegral_Ici_mul_id_half_exp_resolvent`,
`not_exists_integrableOn_resolvent_exp_neg`.
-/

public section
noncomputable section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

/-! ### 1. Extended-Real Half-Line Convolution -/

section HalfLineConvENN

private lemma volume_Icc_zero_eq_zero {x : ℝ} (hx : x ≤ 0) : volume (Set.Icc (0 : ℝ) x) = 0 := by
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero]; linarith

private lemma sub_mem_Icc_zero_iff {x y : ℝ} : x - y ∈ Set.Icc (0 : ℝ) x ↔ y ∈ Set.Icc (0 : ℝ) x :=
  ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩, fun h ↦ ⟨sub_nonneg.mpr h.2, sub_le_self x h.1⟩⟩

private lemma measurableSet_halfLineTriangle : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1} :=
  (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst)

/-- Extended-real causal convolution on $[0, \infty)$:
$(F * G)(x) = \int_{[0, x]} F(y)\,G(x - y)\,dy \in [0, \infty]$. -/
def halfLineConvENN (F G : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ := ∫⁻ y in Set.Icc 0 x, F y * G (x - y)

/-- Definitional unfolding of `MeasureTheory.halfLineConvENN`. -/
theorem halfLineConvENN_def (F G : ℝ → ℝ≥0∞) :
    halfLineConvENN F G = fun x ↦ ∫⁻ y in Set.Icc 0 x, F y * G (x - y) := by rfl

@[simp, grind =] theorem halfLineConvENN_apply (F G : ℝ → ℝ≥0∞) (x : ℝ) :
    halfLineConvENN F G x = ∫⁻ y in Set.Icc 0 x, F y * G (x - y) := by rfl

/-- The extended-real half-line convolution vanishes for $x \le 0$. -/
theorem halfLineConvENN_eq_zero_of_nonpos {F G : ℝ → ℝ≥0∞} {x : ℝ} (hx : x ≤ 0) :
    halfLineConvENN F G x = 0 := by
  rw [halfLineConvENN_apply, Measure.restrict_eq_zero.mpr (volume_Icc_zero_eq_zero hx),
    lintegral_zero_measure]

/-- Extended-real causal half-line convolution is commutative at every $x \in \mathbb{R}$. -/
theorem halfLineConvENN_comm (F G : ℝ → ℝ≥0∞) (x : ℝ) :
    halfLineConvENN F G x = halfLineConvENN G F x := by
  rw [halfLineConvENN_apply, halfLineConvENN_apply, ← lintegral_indicator measurableSet_Icc,
    ← lintegral_indicator measurableSet_Icc, ← lintegral_sub_left_eq_self _ x]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ Set.Icc (0 : ℝ) x
  · simp [Set.indicator_of_mem hy, Set.indicator_of_mem (sub_mem_Icc_zero_iff.mpr hy), mul_comm]
  · simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt sub_mem_Icc_zero_iff.mp hy)]

/-- Extended-real causal convolution preserves measurability. -/
theorem measurable_halfLineConvENN {F G : ℝ → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) :
    Measurable (halfLineConvENN F G) := by
  let K : ℝ × ℝ → ℝ≥0∞ :=
    {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1}.indicator fun q ↦ F q.2 * G (q.1 - q.2)
  have hK : Measurable K := (by fun_prop : Measurable fun q : ℝ × ℝ ↦
    F q.2 * G (q.1 - q.2)).indicator measurableSet_halfLineTriangle
  have heq : halfLineConvENN F G = fun x ↦ ∫⁻ y, K (x, y) := funext fun x ↦ by
    rw [halfLineConvENN_apply, ← lintegral_indicator measurableSet_Icc]
    exact lintegral_congr fun y ↦ by by_cases hy : 0 ≤ y ∧ y ≤ x <;> simp [K, Set.indicator, hy]
  rw [heq]; exact hK.lintegral_prod_right'

/-- Weighted Tonelli formula for extended-real half-line convolution on $[0, \infty)$. -/
theorem lintegral_Ici_mul_halfLineConvENN {F G w : ℝ → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G) (hw : Measurable w) :
    ∫⁻ x in Set.Ici 0, w x * halfLineConvENN F G x =
      ∫⁻ y in Set.Ici 0, ∫⁻ z in Set.Ici 0, w (y + z) * F y * G z := by
  let T : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1}
  let H : ℝ → ℝ → ℝ≥0∞ := fun x y ↦ T.indicator (fun q ↦ w q.1 * (F q.2 * G (q.1 - q.2))) (x, y)
  have hH : Measurable (Function.uncurry H) := (by fun_prop : Measurable fun q : ℝ × ℝ ↦
    w q.1 * (F q.2 * G (q.1 - q.2))).indicator measurableSet_halfLineTriangle
  have hLHS : ∫⁻ x in Set.Ici 0, w x * halfLineConvENN F G x = ∫⁻ x, ∫⁻ y, H x y := by
    rw [← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ Set.Ici (0 : ℝ)
    · rw [Set.indicator_of_mem hx, halfLineConvENN_apply,
        ← lintegral_const_mul (w x) (by fun_prop : Measurable fun y ↦ F y * G (x - y)),
        ← lintegral_indicator measurableSet_Icc]
      exact lintegral_congr fun y ↦ by
        by_cases hy : 0 ≤ y ∧ y ≤ x <;> simp [H, T, Set.indicator, hy]
    · rw [Set.indicator_of_notMem hx]; symm
      refine (lintegral_eq_zero_iff (hH.comp (measurable_const.prodMk measurable_id))).mpr
        (Filter.Eventually.of_forall fun y ↦ ?_)
      simp [H, Set.indicator_of_notMem (show (x, y) ∉ T from fun hy ↦ hx (hy.1.trans hy.2))]
  rw [hLHS, lintegral_lintegral_swap hH.aemeasurable, ← lintegral_indicator measurableSet_Ici]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ Set.Ici (0 : ℝ)
  · rw [Set.indicator_of_mem hy, ← lintegral_add_left_eq_self _ y,
      ← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ Set.Ici (0 : ℝ)
    · rw [Set.indicator_of_mem hz]
      simp [H, Set.indicator_of_mem (show (y + z, y) ∈ T from ⟨hy, le_add_of_nonneg_right hz⟩),
        mul_assoc]
    · rw [Set.indicator_of_notMem hz]
      have hnot : (y + z, y) ∉ T := fun h ↦ hz (by change 0 ≤ z; linarith [h.2])
      simp [H, Set.indicator_of_notMem hnot]
  · rw [Set.indicator_of_notMem hy]
    refine (lintegral_eq_zero_iff (hH.comp (measurable_id.prodMk measurable_const))).mpr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [H, Set.indicator_of_notMem (show (x, y) ∉ T from fun h ↦ hy h.1)]

/-- Unweighted Tonelli multiplicativity for extended-real half-line convolution on $[0, \infty)$. -/
theorem lintegral_Ici_halfLineConvENN {F G : ℝ → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) :
    ∫⁻ x in Set.Ici 0, halfLineConvENN F G x =
      (∫⁻ y in Set.Ici 0, F y) * (∫⁻ z in Set.Ici 0, G z) := by
  have h := lintegral_Ici_mul_halfLineConvENN hF hG measurable_const (w := fun _ ↦ 1)
  simp only [one_mul] at h
  rw [h]; simp_rw [lintegral_const_mul _ hG]; rw [lintegral_mul_const _ hF]

/-- First-moment Leibniz identity for extended-real half-line convolution on $[0, \infty)$. -/
theorem lintegral_Ici_ofReal_mul_halfLineConvENN {F G : ℝ → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G) :
    ∫⁻ x in Set.Ici 0, ENNReal.ofReal x * halfLineConvENN F G x =
      (∫⁻ y in Set.Ici 0, ENNReal.ofReal y * F y) * (∫⁻ z in Set.Ici 0, G z) +
        (∫⁻ y in Set.Ici 0, F y) * (∫⁻ z in Set.Ici 0, ENNReal.ofReal z * G z) := by
  rw [lintegral_Ici_mul_halfLineConvENN hF hG ENNReal.measurable_ofReal,
    setLIntegral_congr_fun measurableSet_Ici fun y hy ↦ by
      rw [setLIntegral_congr_fun measurableSet_Ici
          (g := fun z ↦ ENNReal.ofReal y * F y * G z + F y * (ENNReal.ofReal z * G z))
          fun z hz ↦ by rw [ENNReal.ofReal_add hy hz, add_mul, add_mul]; ring,
        lintegral_add_left (by fun_prop : Measurable fun z ↦ ENNReal.ofReal y * F y * G z),
        lintegral_const_mul _ hG,
        lintegral_const_mul _ (by fun_prop : Measurable fun z ↦ ENNReal.ofReal z * G z)],
    lintegral_add_left (by fun_prop : Measurable fun y ↦
      ENNReal.ofReal y * F y * ∫⁻ z in Set.Ici 0, G z),
    lintegral_mul_const _ (by fun_prop : Measurable fun y ↦ ENNReal.ofReal y * F y),
    lintegral_mul_const _ hF]

end HalfLineConvENN

/-! ### 2. Real Causal Half-Line Convolution and Young $L^1$ Theory -/

section HalfLineConv

/-- Causal half-line convolution of $f, g \colon \mathbb{R} \to \mathbb{R}$:
$(f * g)(x) = \int_{[0, x]} f(y)\,g(x - y)\,dy$. -/
def halfLineConv (f g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in Set.Icc 0 x, f y * g (x - y)

/-- Definitional unfolding of `MeasureTheory.halfLineConv`. -/
theorem halfLineConv_def (f g : ℝ → ℝ) :
    halfLineConv f g = fun x ↦ ∫ y in Set.Icc 0 x, f y * g (x - y) := by rfl

@[simp, grind =] theorem halfLineConv_apply (f g : ℝ → ℝ) (x : ℝ) :
    halfLineConv f g x = ∫ y in Set.Icc 0 x, f y * g (x - y) := by rfl

/-- The half-line convolution vanishes for $x \le 0$. -/
theorem halfLineConv_eq_zero_of_nonpos {f g : ℝ → ℝ} {x : ℝ} (hx : x ≤ 0) :
    halfLineConv f g x = 0 := by
  rw [halfLineConv_apply, Measure.restrict_eq_zero.mpr (volume_Icc_zero_eq_zero hx),
    integral_zero_measure]

/-- `halfLineConv` agrees with the set integral over $(0, x]$. -/
theorem halfLineConv_eq_setIntegral_Ioc (f g : ℝ → ℝ) (x : ℝ) :
    halfLineConv f g x = ∫ y in Set.Ioc 0 x, f y * g (x - y) := by
  rw [halfLineConv_apply, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]

/-- For $x \ge 0$, `halfLineConv` agrees with the Bochner interval integral $\int_0^x$. -/
theorem halfLineConv_eq_intervalIntegral (f g : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    halfLineConv f g x = ∫ y in (0 : ℝ)..x, f y * g (x - y) := by
  rw [halfLineConv_eq_setIntegral_Ioc, intervalIntegral.integral_of_le hx]

/-- Nonnegativity of `halfLineConv` for functions nonnegative on $[0, \infty)$. -/
theorem halfLineConv_nonneg {f g : ℝ → ℝ} (hf : ∀ y ≥ 0, 0 ≤ f y) (hg : ∀ y ≥ 0, 0 ≤ g y)
    (x : ℝ) : 0 ≤ halfLineConv f g x :=
  setIntegral_nonneg measurableSet_Icc fun y hy ↦
    mul_nonneg (hf y hy.1) (hg (x - y) (sub_nonneg.mpr hy.2))

/-- Causal half-line convolution is commutative at every $x \in \mathbb{R}$. -/
theorem halfLineConv_comm (f g : ℝ → ℝ) (x : ℝ) : halfLineConv f g x = halfLineConv g f x := by
  rw [halfLineConv_apply, halfLineConv_apply, ← integral_indicator measurableSet_Icc,
    ← integral_indicator measurableSet_Icc, ← integral_sub_left_eq_self _ volume x]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ Set.Icc (0 : ℝ) x
  · simp [Set.indicator_of_mem hy, Set.indicator_of_mem (sub_mem_Icc_zero_iff.mpr hy), mul_comm]
  · simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt sub_mem_Icc_zero_iff.mp hy)]

/-- Half-line convolution with `0` on the left vanishes. -/
theorem halfLineConv_zero_left (g : ℝ → ℝ) (x : ℝ) : halfLineConv 0 g x = 0 := by simp

/-- Half-line convolution with `0` on the right vanishes. -/
theorem halfLineConv_zero_right (f : ℝ → ℝ) (x : ℝ) : halfLineConv f 0 x = 0 := by simp

/-- Left additivity of `halfLineConv` when both integrands are integrable on $[0, x]$. -/
theorem halfLineConv_add_left {f₁ f₂ g : ℝ → ℝ} {x : ℝ}
    (h₁ : IntegrableOn (fun y ↦ f₁ y * g (x - y)) (Set.Icc 0 x))
    (h₂ : IntegrableOn (fun y ↦ f₂ y * g (x - y)) (Set.Icc 0 x)) :
    halfLineConv (f₁ + f₂) g x = halfLineConv f₁ g x + halfLineConv f₂ g x := by
  simp only [halfLineConv_apply, Pi.add_apply, add_mul]; exact integral_add h₁ h₂

/-- Right additivity of `halfLineConv` when both integrands are integrable on $[0, x]$. -/
theorem halfLineConv_add_right {f g₁ g₂ : ℝ → ℝ} {x : ℝ}
    (h₁ : IntegrableOn (fun y ↦ f y * g₁ (x - y)) (Set.Icc 0 x))
    (h₂ : IntegrableOn (fun y ↦ f y * g₂ (x - y)) (Set.Icc 0 x)) :
    halfLineConv f (g₁ + g₂) x = halfLineConv f g₁ x + halfLineConv f g₂ x := by
  simp only [halfLineConv_apply, Pi.add_apply, mul_add]; exact integral_add h₁ h₂

/-- Left scalar homogeneity of `halfLineConv`. -/
theorem halfLineConv_const_mul (c : ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    halfLineConv (fun y ↦ c * f y) g x = c * halfLineConv f g x := by
  simp only [halfLineConv_apply, mul_assoc, integral_const_mul]

/-- Right scalar homogeneity of `halfLineConv`. -/
theorem halfLineConv_mul_const (c : ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    halfLineConv f (fun y ↦ c * g y) x = c * halfLineConv f g x := by
  rw [halfLineConv_comm, halfLineConv_const_mul, halfLineConv_comm]

/-- `halfLineConv` depends only on the values of its arguments on $[0, \infty)$. -/
theorem halfLineConv_congr {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf : Set.EqOn f₁ f₂ (Set.Ici 0)) (hg : Set.EqOn g₁ g₂ (Set.Ici 0)) (x : ℝ) :
    halfLineConv f₁ g₁ x = halfLineConv f₂ g₂ x :=
  setIntegral_congr_fun measurableSet_Icc fun y hy ↦ by rw [hf hy.1, hg (sub_nonneg.mpr hy.2)]

/-- Real causal half-line convolution preserves measurability. -/
theorem measurable_halfLineConv {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (halfLineConv f g) := by
  let K : ℝ × ℝ → ℝ :=
    {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1}.indicator fun q ↦ f q.2 * g (q.1 - q.2)
  have hK : Measurable K :=
    (by fun_prop : Measurable fun q : ℝ × ℝ ↦ f q.2 * g (q.1 - q.2)).indicator
      measurableSet_halfLineTriangle
  have heq : halfLineConv f g = fun x ↦ ∫ y, K (x, y) := funext fun x ↦ by
    rw [halfLineConv_apply, ← integral_indicator measurableSet_Icc]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
      by_cases hy : 0 ≤ y ∧ y ≤ x <;> simp [K, Set.indicator, hy])
  rw [heq]; exact hK.stronglyMeasurable.integral_prod_right'.measurable

private lemma lintegral_ofReal_Ici_lt_top {f : ℝ → ℝ} (hf₀ : ∀ y ≥ 0, 0 ≤ f y)
    (hfi : IntegrableOn f (Set.Ici 0)) : ∫⁻ y in Set.Ici 0, ENNReal.ofReal (f y) ≠ ⊤ := by
  rw [setLIntegral_congr_fun measurableSet_Ici fun y hy ↦ (Real.eNorm_eq_ofReal (hf₀ y hy)).symm]
  exact hfi.2.ne

section YoungL1

variable {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
  (hf₀ : ∀ y ≥ 0, 0 ≤ f y) (hg₀ : ∀ y ≥ 0, 0 ≤ g y)
  (hfi : IntegrableOn f (Set.Ici 0)) (hgi : IntegrableOn g (Set.Ici 0))
include hf hg hf₀ hg₀ hfi hgi

/-- For nonnegative $L^1([0, \infty))$ functions $f, g$, the slice $y \mapsto f(y)\,g(x - y)$ is
integrable on $[0, x]$ for almost every $x \in [0, \infty)$. -/
theorem ae_integrableOn_Icc_mul_sub :
    ∀ᵐ x ∂(volume.restrict (Set.Ici 0)), IntegrableOn (fun y ↦ f y * g (x - y)) (Set.Icc 0 x) := by
  have hlt : ∫⁻ x in Set.Ici 0,
      halfLineConvENN (fun y ↦ ENNReal.ofReal (f y)) (fun y ↦ ENNReal.ofReal (g y)) x ≠ ⊤ := by
    rw [lintegral_Ici_halfLineConvENN (by fun_prop) (by fun_prop)]
    exact ENNReal.mul_ne_top (lintegral_ofReal_Ici_lt_top hf₀ hfi)
      (lintegral_ofReal_Ici_lt_top hg₀ hgi)
  filter_upwards [ae_lt_top (measurable_halfLineConvENN (by fun_prop) (by fun_prop)) hlt] with x hx
  refine ⟨(by fun_prop : Measurable fun y ↦ f y * g (x - y)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, setLIntegral_congr_fun measurableSet_Icc fun y hy ↦ by
    rw [Real.eNorm_eq_ofReal (mul_nonneg (hf₀ y hy.1) (hg₀ (x - y) (sub_nonneg.mpr hy.2))),
      ENNReal.ofReal_mul (hf₀ y hy.1)]]
  exact hx

private lemma ae_ofReal_halfLineConv_eq :
    ∀ᵐ x ∂(volume.restrict (Set.Ici 0)), ENNReal.ofReal (halfLineConv f g x) =
      halfLineConvENN (fun y ↦ ENNReal.ofReal (f y)) (fun y ↦ ENNReal.ofReal (g y)) x := by
  filter_upwards [ae_integrableOn_Icc_mul_sub hf hg hf₀ hg₀ hfi hgi] with x hx
  rw [halfLineConv_apply, halfLineConvENN_apply, ofReal_integral_eq_lintegral_ofReal hx
    (ae_restrict_of_forall_mem measurableSet_Icc fun y hy ↦
      mul_nonneg (hf₀ y hy.1) (hg₀ (x - y) (sub_nonneg.mpr hy.2)))]
  exact setLIntegral_congr_fun measurableSet_Icc fun y hy ↦ ENNReal.ofReal_mul (hf₀ y hy.1)

/-- Young $L^1([0, \infty))$ integrability of `halfLineConv` for nonnegative $L^1$ functions. -/
theorem integrableOn_halfLineConv_Ici : IntegrableOn (halfLineConv f g) (Set.Ici 0) := by
  refine ⟨(measurable_halfLineConv hf hg).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_congr_ae (by
      filter_upwards [ae_ofReal_halfLineConv_eq hf hg hf₀ hg₀ hfi hgi] with x hx
      rw [Real.eNorm_eq_ofReal (halfLineConv_nonneg hf₀ hg₀ x), hx]),
    lintegral_Ici_halfLineConvENN (by fun_prop) (by fun_prop)]
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (lintegral_ofReal_Ici_lt_top hf₀ hfi))
    (lt_top_iff_ne_top.mpr (lintegral_ofReal_Ici_lt_top hg₀ hgi))

/-- Tonelli multiplicativity of the $L^1([0, \infty))$ integral under `halfLineConv`. -/
theorem setIntegral_Ici_halfLineConv :
    ∫ x in Set.Ici 0, halfLineConv f g x = (∫ x in Set.Ici 0, f x) * (∫ x in Set.Ici 0, g x) := by
  have hnn_f : 0 ≤ ∫ x in Set.Ici 0, f x := setIntegral_nonneg measurableSet_Ici hf₀
  apply (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg measurableSet_Ici fun x _ ↦ halfLineConv_nonneg hf₀ hg₀ x)
    (mul_nonneg hnn_f (setIntegral_nonneg measurableSet_Ici hg₀))).mp
  rw [ENNReal.ofReal_mul hnn_f,
    ofReal_integral_eq_lintegral_ofReal (integrableOn_halfLineConv_Ici hf hg hf₀ hg₀ hfi hgi)
      (Filter.Eventually.of_forall fun x ↦ halfLineConv_nonneg hf₀ hg₀ x),
    ofReal_integral_eq_lintegral_ofReal hfi (ae_restrict_of_forall_mem measurableSet_Ici hf₀),
    ofReal_integral_eq_lintegral_ofReal hgi (ae_restrict_of_forall_mem measurableSet_Ici hg₀),
    lintegral_congr_ae (ae_ofReal_halfLineConv_eq hf hg hf₀ hg₀ hfi hgi),
    lintegral_Ici_halfLineConvENN (by fun_prop) (by fun_prop)]

end YoungL1

end HalfLineConv

/-! ### 3. Iterated Convolution Powers and Subcritical Volterra Resolvent -/

section HalfLineResolvent

/-- Iterated extended-real half-line convolution powers $\Phi^{*(n+1)}$ on $[0, \infty)$. -/
def halfLineConvPowENN (Φ : ℝ → ℝ≥0∞) : ℕ → ℝ → ℝ≥0∞
  | 0, x => (Set.Ici (0 : ℝ)).indicator Φ x
  | n + 1, x => halfLineConvENN (halfLineConvPowENN Φ n) Φ x

@[simp, grind =] theorem halfLineConvPowENN_zero (Φ : ℝ → ℝ≥0∞) (x : ℝ) :
    halfLineConvPowENN Φ 0 x = (Set.Ici (0 : ℝ)).indicator Φ x := by rfl

@[simp, grind =] theorem halfLineConvPowENN_succ (Φ : ℝ → ℝ≥0∞) (n : ℕ) (x : ℝ) :
    halfLineConvPowENN Φ (n + 1) x = halfLineConvENN (halfLineConvPowENN Φ n) Φ x := by rfl

/-- Every iterated convolution power vanishes for $x < 0$. -/
theorem halfLineConvPowENN_eq_zero_of_neg {Φ : ℝ → ℝ≥0∞} :
    ∀ (n : ℕ) {x : ℝ}, x < 0 → halfLineConvPowENN Φ n x = 0
  | 0, _, hx => Set.indicator_of_notMem (not_le.mpr hx) Φ
  | _ + 1, _, hx => halfLineConvENN_eq_zero_of_nonpos hx.le

/-- Every iterated convolution power of a measurable function is measurable. -/
theorem measurable_halfLineConvPowENN {Φ : ℝ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∀ n : ℕ, Measurable (halfLineConvPowENN Φ n)
  | 0 => hΦ.indicator measurableSet_Ici
  | n + 1 => measurable_halfLineConvENN (measurable_halfLineConvPowENN hΦ n) hΦ

/-- Exact half-line integral of the $(n + 1)$-fold convolution power. -/
theorem lintegral_Ici_halfLineConvPowENN {Φ : ℝ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∀ n : ℕ, ∫⁻ x in Set.Ici 0, halfLineConvPowENN Φ n x = (∫⁻ x in Set.Ici 0, Φ x) ^ (n + 1)
  | 0 => by
      simp only [halfLineConvPowENN_zero, zero_add, pow_one]
      exact setLIntegral_congr_fun measurableSet_Ici fun x hx ↦ Set.indicator_of_mem hx Φ
  | n + 1 => by
      simp_rw [halfLineConvPowENN_succ]
      rw [lintegral_Ici_halfLineConvENN (measurable_halfLineConvPowENN hΦ n) hΦ,
        lintegral_Ici_halfLineConvPowENN hΦ n, ← pow_succ]

/-- Exact first moment of the $(n + 1)$-fold convolution power on $[0, \infty)$. -/
theorem lintegral_Ici_ofReal_mul_halfLineConvPowENN {Φ : ℝ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∀ n : ℕ, ∫⁻ x in Set.Ici 0, ENNReal.ofReal x * halfLineConvPowENN Φ n x =
      ((n + 1 : ℕ) : ℝ≥0∞) * (∫⁻ x in Set.Ici 0, Φ x) ^ n *
        ∫⁻ x in Set.Ici 0, ENNReal.ofReal x * Φ x
  | 0 => by
      simp only [halfLineConvPowENN_zero, zero_add, Nat.cast_one, pow_zero, mul_one, one_mul]
      exact setLIntegral_congr_fun measurableSet_Ici fun x hx ↦ by rw [Set.indicator_of_mem hx]
  | n + 1 => by
      simp_rw [halfLineConvPowENN_succ]
      rw [lintegral_Ici_ofReal_mul_halfLineConvENN (measurable_halfLineConvPowENN hΦ n) hΦ,
        lintegral_Ici_ofReal_mul_halfLineConvPowENN hΦ n, lintegral_Ici_halfLineConvPowENN hΦ n]
      push_cast; ring

/-- Neumann-series Volterra resolvent on $[0, \infty)$, defined via
$\sum_{n = 0}^\infty \varphi_+^{*(n+1)}$ and projected to $\mathbb{R}$. -/
def halfLineResolvent (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∑' n : ℕ, halfLineConvPowENN (fun y ↦ ENNReal.ofReal (φ y)) n x).toReal

/-- Definitional unfolding of `MeasureTheory.halfLineResolvent`. -/
theorem halfLineResolvent_def (φ : ℝ → ℝ) : halfLineResolvent φ =
    fun x ↦ (∑' n : ℕ, halfLineConvPowENN (fun y ↦ ENNReal.ofReal (φ y)) n x).toReal := by rfl

@[simp, grind =] theorem halfLineResolvent_apply (φ : ℝ → ℝ) (x : ℝ) : halfLineResolvent φ x =
    (∑' n : ℕ, halfLineConvPowENN (fun y ↦ ENNReal.ofReal (φ y)) n x).toReal := by rfl

/-- Predicate stating that $\psi$ satisfies the causal half-line Volterra resolvent equation
$\psi(x) = \varphi(x) + (\psi * \varphi)(x)$ at every $x \ge 0$. -/
def IsHalfLineVolterraResolvent (φ ψ : ℝ → ℝ) : Prop := ∀ x ≥ 0, ψ x = φ x + halfLineConv ψ φ x

/-- Definitional unfolding of `MeasureTheory.IsHalfLineVolterraResolvent`. -/
theorem isHalfLineVolterraResolvent_def (φ ψ : ℝ → ℝ) :
    IsHalfLineVolterraResolvent φ ψ = (∀ x ≥ 0, ψ x = φ x + halfLineConv ψ φ x) := by rfl

@[simp, grind =] theorem isHalfLineVolterraResolvent_iff {φ ψ : ℝ → ℝ} :
    IsHalfLineVolterraResolvent φ ψ ↔ ∀ x ≥ 0, ψ x = φ x + halfLineConv ψ φ x := Iff.rfl

/-- An everywhere Volterra resolvent satisfies the resolvent equation a.e. on $[0, \infty)$. -/
theorem IsHalfLineVolterraResolvent.ae_eq {φ ψ : ℝ → ℝ} (h : IsHalfLineVolterraResolvent φ ψ) :
    ∀ᵐ x ∂(volume.restrict (Set.Ici 0)), ψ x = φ x + halfLineConv ψ φ x :=
  ae_restrict_of_forall_mem measurableSet_Ici h

/-- `halfLineResolvent` is pointwise nonnegative on $\mathbb{R}$. -/
theorem halfLineResolvent_nonneg (φ : ℝ → ℝ) (x : ℝ) : 0 ≤ halfLineResolvent φ x :=
  ENNReal.toReal_nonneg

/-- `halfLineResolvent` vanishes identically on $(-\infty, 0)$. -/
theorem halfLineResolvent_eq_zero_of_neg (φ : ℝ → ℝ) {x : ℝ} (hx : x < 0) :
    halfLineResolvent φ x = 0 := by
  simp [halfLineResolvent_apply,
    fun n ↦ halfLineConvPowENN_eq_zero_of_neg (Φ := fun y ↦ ENNReal.ofReal (φ y)) n hx]

/-- `halfLineResolvent` preserves measurability. -/
theorem measurable_halfLineResolvent {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Measurable (halfLineResolvent φ) :=
  ENNReal.measurable_toReal.comp
    (Measurable.tsum fun n ↦ measurable_halfLineConvPowENN (by fun_prop) n)

private lemma tsum_halfLineConvPowENN_eq {Φ : ℝ → ℝ≥0∞} (hΦ : Measurable Φ) {x : ℝ} (hx : 0 ≤ x) :
    (∑' n : ℕ, halfLineConvPowENN Φ n x) =
      Φ x + halfLineConvENN (fun y ↦ ∑' n : ℕ, halfLineConvPowENN Φ n y) Φ x := by
  rw [tsum_eq_zero_add' CompleteLattice.summable, halfLineConvPowENN_zero, Set.indicator_of_mem hx]
  congr 1; simp_rw [halfLineConvPowENN_succ, halfLineConvENN_apply]
  rw [← lintegral_tsum (f := fun n y ↦ halfLineConvPowENN Φ n y * Φ (x - y)) fun n ↦
    ((measurable_halfLineConvPowENN hΦ n).mul
      (hΦ.comp (measurable_const.sub measurable_id))).aemeasurable]
  exact setLIntegral_congr_fun measurableSet_Icc fun y _ ↦ ENNReal.tsum_mul_right

private lemma ennreal_tsum_nat_succ_mul_pow {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal r) ^ n) =
      ENNReal.ofReal (1 / (1 - r) ^ 2) := by
  have hnorm : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr₀]; exact hr₁
  have hsum : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * r ^ n) (1 / (1 - r) ^ 2) := by
    have hadd := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).add
      (hasSum_geometric_of_lt_one hr₀ hr₁)
    have hrhs : r / (1 - r) ^ 2 + (1 - r)⁻¹ = 1 / (1 - r) ^ 2 := by
      have hne : 1 - r ≠ 0 := (sub_pos.mpr hr₁).ne'; field_simp [hne]; ring
    rw [hrhs] at hadd; exact hadd.congr_fun fun n ↦ by push_cast; ring
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr₀ n)) hsum.summable]
  exact tsum_congr fun n ↦ by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_pow hr₀]

section Subcritical

variable {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ₀ : ∀ x ≥ 0, 0 ≤ φ x)
  (hφi : IntegrableOn φ (Set.Ici 0)) (hφlt : ∫ x in Set.Ici 0, φ x < 1)
include hφ hφ₀ hφi hφlt

private lemma lintegral_Ici_tsum_halfLineConvPowENN :
    ∫⁻ x in Set.Ici 0, ∑' n : ℕ, halfLineConvPowENN (fun y ↦ ENNReal.ofReal (φ y)) n x =
      ENNReal.ofReal ((∫ x in Set.Ici 0, φ x) / (1 - ∫ x in Set.Ici 0, φ x)) := by
  have hΦ : Measurable fun y ↦ ENNReal.ofReal (φ y) := by fun_prop
  set r : ℝ := ∫ x in Set.Ici 0, φ x
  have hr₀ : 0 ≤ r := setIntegral_nonneg measurableSet_Ici hφ₀
  rw [lintegral_tsum fun n ↦ (measurable_halfLineConvPowENN hΦ n).aemeasurable]
  simp_rw [lintegral_Ici_halfLineConvPowENN hΦ,
    ← ofReal_integral_eq_lintegral_ofReal hφi (ae_restrict_of_forall_mem measurableSet_Ici hφ₀)]
  rw [ENNReal.tsum_geometric_add_one, div_eq_mul_inv, ENNReal.ofReal_mul hr₀,
    ENNReal.ofReal_inv_of_pos (sub_pos.mpr hφlt), ENNReal.ofReal_sub 1 hr₀, ENNReal.ofReal_one]

private lemma ae_tsum_halfLineConvPowENN_ne_top :
    ∀ᵐ x ∂(volume.restrict (Set.Ici 0)),
      (∑' n : ℕ, halfLineConvPowENN (fun y ↦ ENNReal.ofReal (φ y)) n x) ≠ ⊤ := by
  have hlt : ∫⁻ x in Set.Ici 0,
      ∑' n : ℕ, halfLineConvPowENN (fun y ↦ ENNReal.ofReal (φ y)) n x ≠ ⊤ := by
    rw [lintegral_Ici_tsum_halfLineConvPowENN hφ hφ₀ hφi hφlt]; exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top
    (Measurable.tsum fun n ↦ measurable_halfLineConvPowENN (by fun_prop) n) hlt] with x hx
  exact hx.ne

private lemma lintegral_Ici_ofReal_halfLineResolvent :
    ∫⁻ x in Set.Ici 0, ENNReal.ofReal (halfLineResolvent φ x) =
      ENNReal.ofReal ((∫ x in Set.Ici 0, φ x) / (1 - ∫ x in Set.Ici 0, φ x)) := by
  rw [← lintegral_Ici_tsum_halfLineConvPowENN hφ hφ₀ hφi hφlt]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_tsum_halfLineConvPowENN_ne_top hφ hφ₀ hφi hφlt] with x hx
  rw [halfLineResolvent_apply, ENNReal.ofReal_toReal hx]

/-- In the subcritical regime $\int_0^\infty \varphi < 1$, `halfLineResolvent φ` lies in
$L^1([0, \infty))$. -/
theorem integrableOn_halfLineResolvent_Ici : IntegrableOn (halfLineResolvent φ) (Set.Ici 0) := by
  refine ⟨(measurable_halfLineResolvent hφ).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_congr_ae (Filter.Eventually.of_forall fun x ↦
      Real.eNorm_eq_ofReal (halfLineResolvent_nonneg φ x)),
    lintegral_Ici_ofReal_halfLineResolvent hφ hφ₀ hφi hφlt]
  exact ENNReal.ofReal_lt_top

/-- Exact $L^1([0, \infty))$ integral of the subcritical Neumann-series resolvent. -/
theorem setIntegral_Ici_halfLineResolvent :
    ∫ x in Set.Ici 0, halfLineResolvent φ x =
      (∫ x in Set.Ici 0, φ x) / (1 - ∫ x in Set.Ici 0, φ x) := by
  apply (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg measurableSet_Ici fun x _ ↦ halfLineResolvent_nonneg φ x)
    (div_nonneg (setIntegral_nonneg measurableSet_Ici hφ₀) (sub_nonneg.mpr hφlt.le))).mp
  rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_halfLineResolvent_Ici hφ hφ₀ hφi hφlt)
      (Filter.Eventually.of_forall fun x ↦ halfLineResolvent_nonneg φ x),
    lintegral_Ici_ofReal_halfLineResolvent hφ hφ₀ hφi hφlt]

private lemma halfLineResolvent_eq_at_of_ne_top {x : ℝ} (hx : 0 ≤ x)
    (hfin : (∑' n : ℕ, halfLineConvPowENN (fun y ↦ ENNReal.ofReal (φ y)) n x) ≠ ⊤) :
    halfLineResolvent φ x = φ x + halfLineConv (halfLineResolvent φ) φ x := by
  let Φ : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (φ y)
  let R : ℝ → ℝ≥0∞ := fun y ↦ ∑' n : ℕ, halfLineConvPowENN Φ n y
  have hReq : R x = Φ x + halfLineConvENN R Φ x := tsum_halfLineConvPowENN_eq (by fun_prop) hx
  have hconv_fin : halfLineConvENN R Φ x ≠ ⊤ := fun htop ↦
    hfin (by change R x = ⊤; rw [hReq, htop, add_top])
  have hconv_ae : halfLineConvENN R Φ x =
      ∫⁻ y in Set.Icc 0 x, ENNReal.ofReal (halfLineResolvent φ y * φ (x - y)) := by
    rw [halfLineConvENN_apply]; refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) x ⊆ Set.Ici 0)
      (ae_tsum_halfLineConvPowENN_ne_top hφ hφ₀ hφi hφlt)] with y hy_fin
    rw [ENNReal.ofReal_mul (halfLineResolvent_nonneg φ y), halfLineResolvent_apply,
      ENNReal.ofReal_toReal hy_fin]
  have hint : IntegrableOn (fun y ↦ halfLineResolvent φ y * φ (x - y)) (Set.Icc 0 x) := by
    refine ⟨((measurable_halfLineResolvent hφ).mul
      (hφ.comp (measurable_const.sub measurable_id))).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, setLIntegral_congr_fun measurableSet_Icc fun y hy ↦ Real.eNorm_eq_ofReal
      (mul_nonneg (halfLineResolvent_nonneg φ y) (hφ₀ (x - y) (sub_nonneg.mpr hy.2))), ← hconv_ae]
    exact lt_top_iff_ne_top.mpr hconv_fin
  rw [halfLineResolvent_apply]
  change (R x).toReal = φ x + halfLineConv (halfLineResolvent φ) φ x
  rw [hReq, ENNReal.toReal_add ENNReal.ofReal_ne_top hconv_fin, ENNReal.toReal_ofReal (hφ₀ x hx),
    hconv_ae, ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Icc fun y hy ↦
        mul_nonneg (halfLineResolvent_nonneg φ y) (hφ₀ (x - y) (sub_nonneg.mpr hy.2))),
    ← halfLineConv_apply,
    ENNReal.toReal_ofReal (halfLineConv_nonneg (fun y _ ↦ halfLineResolvent_nonneg φ y) hφ₀ x)]

/-- The subcritical Neumann-series resolvent satisfies the Volterra resolvent equation
almost everywhere on $[0, \infty)$. -/
theorem ae_halfLineResolvent_eq : ∀ᵐ x ∂(volume.restrict (Set.Ici 0)),
    halfLineResolvent φ x = φ x + halfLineConv (halfLineResolvent φ) φ x := by
  filter_upwards [ae_restrict_mem measurableSet_Ici,
    ae_tsum_halfLineConvPowENN_ne_top hφ hφ₀ hφi hφlt] with x hx hfin
  exact halfLineResolvent_eq_at_of_ne_top hφ hφ₀ hφi hφlt hx hfin

/-- For a bounded nonnegative subcritical kernel $\varphi \in L^1([0, \infty))$,
`halfLineResolvent φ` is everywhere finite and solves the Volterra resolvent equation on
$[0, \infty)$. -/
theorem isHalfLineVolterraResolvent_halfLineResolvent_of_bdd (hbdd : ∃ M, ∀ x ≥ 0, φ x ≤ M) :
    IsHalfLineVolterraResolvent φ (halfLineResolvent φ) := by
  rcases hbdd with ⟨M, hM⟩
  have hM₀ : ∀ x ≥ 0, φ x ≤ max M 0 := fun x hx ↦ (hM x hx).trans (le_max_left M 0)
  let Φ : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (φ y)
  have hΦ : Measurable Φ := by fun_prop
  set r : ℝ := ∫ x in Set.Ici 0, φ x
  have hI : ∫⁻ x in Set.Ici 0, Φ x = ENNReal.ofReal r :=
    (ofReal_integral_eq_lintegral_ofReal hφi (ae_restrict_of_forall_mem measurableSet_Ici hφ₀)).symm
  intro x hx
  apply halfLineResolvent_eq_at_of_ne_top hφ hφ₀ hφi hφlt hx
  have hterm : ∀ n : ℕ, halfLineConvPowENN Φ n x ≤
      ENNReal.ofReal (max M 0) * (ENNReal.ofReal r) ^ n := by
    rintro (_ | n)
    · rw [halfLineConvPowENN_zero, Set.indicator_of_mem hx, pow_zero, mul_one]
      exact ENNReal.ofReal_le_ofReal (hM₀ x hx)
    · rw [halfLineConvPowENN_succ, halfLineConvENN_apply]
      calc ∫⁻ y in Set.Icc 0 x, halfLineConvPowENN Φ n y * Φ (x - y)
          ≤ ∫⁻ y in Set.Ici 0, halfLineConvPowENN Φ n y * ENNReal.ofReal (max M 0) :=
            (setLIntegral_mono_ae' measurableSet_Icc (Filter.Eventually.of_forall fun y hy ↦ by
              gcongr; exact ENNReal.ofReal_le_ofReal (hM₀ (x - y) (sub_nonneg.mpr hy.2)))).trans
              (lintegral_mono_set Set.Icc_subset_Ici_self)
        _ = ENNReal.ofReal (max M 0) * (ENNReal.ofReal r) ^ (n + 1) := by
            rw [lintegral_mul_const _ (measurable_halfLineConvPowENN hΦ n),
              lintegral_Ici_halfLineConvPowENN hΦ n, hI, mul_comm]
  refine ne_top_of_le_ne_top ?_ ((tsum_le_tsum hterm).trans_eq
    (by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]))
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
  rw [ENNReal.inv_ne_top, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (setIntegral_nonneg measurableSet_Ici hφ₀)]
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hφlt)).ne'

/-! ### 4. $L^1$ Norm, Uniqueness, First-Moment Identity, and Fubini Tail Identity -/

/-- Almost-everywhere uniqueness in $L^1([0, \infty))$ of nonnegative solutions to the subcritical
half-line Volterra resolvent equation. -/
theorem ae_eq_of_resolvent_ae {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : Measurable ψ₁) (hψ₁₀ : ∀ x ≥ 0, 0 ≤ ψ₁ x) (hψ₁i : IntegrableOn ψ₁ (Set.Ici 0))
    (hψ₂ : Measurable ψ₂) (hψ₂₀ : ∀ x ≥ 0, 0 ≤ ψ₂ x) (hψ₂i : IntegrableOn ψ₂ (Set.Ici 0))
    (hres₁ : ∀ᵐ x ∂(volume.restrict (Set.Ici 0)), ψ₁ x = φ x + halfLineConv ψ₁ φ x)
    (hres₂ : ∀ᵐ x ∂(volume.restrict (Set.Ici 0)), ψ₂ x = φ x + halfLineConv ψ₂ φ x) :
    ψ₁ =ᵐ[volume.restrict (Set.Ici 0)] ψ₂ := by
  let d : ℝ → ℝ := fun x ↦ |ψ₁ x - ψ₂ x|
  have hd : Measurable d := continuous_abs.measurable.comp (hψ₁.sub hψ₂)
  have hd₀ : ∀ x ≥ 0, 0 ≤ d x := fun _ _ ↦ abs_nonneg _
  have hdi : IntegrableOn d (Set.Ici 0) := (hψ₁i.sub hψ₂i).norm
  have hle_ae : ∀ᵐ x ∂(volume.restrict (Set.Ici 0)), d x ≤ halfLineConv d φ x := by
    filter_upwards [hres₁, hres₂, ae_integrableOn_Icc_mul_sub hψ₁ hφ hψ₁₀ hφ₀ hψ₁i hφi,
      ae_integrableOn_Icc_mul_sub hψ₂ hφ hψ₂₀ hφ₀ hψ₂i hφi] with x hx₁ hx₂ hi₁ hi₂
    have hdiff : ψ₁ x - ψ₂ x = ∫ y in Set.Icc 0 x, (ψ₁ y - ψ₂ y) * φ (x - y) := by
      rw [hx₁, hx₂, add_sub_add_left_eq_sub, halfLineConv_apply, halfLineConv_apply,
        ← integral_sub hi₁ hi₂]
      exact setIntegral_congr_fun measurableSet_Icc fun y _ ↦ by ring
    exact (congrArg abs hdiff ▸ abs_integral_le_integral_abs).trans_eq
      (setIntegral_congr_fun measurableSet_Icc fun y hy ↦ by
        rw [abs_mul, abs_of_nonneg (hφ₀ (x - y) (sub_nonneg.mpr hy.2))])
  have hint_le : ∫ x in Set.Ici 0, d x ≤ (∫ x in Set.Ici 0, d x) * (∫ x in Set.Ici 0, φ x) :=
    (integral_mono_ae hdi (integrableOn_halfLineConv_Ici hd hφ hd₀ hφ₀ hdi hφi) hle_ae).trans_eq
      (setIntegral_Ici_halfLineConv hd hφ hd₀ hφ₀ hdi hφi)
  have hint_zero : ∫ x in Set.Ici 0, d x = 0 := by
    have hnn : 0 ≤ ∫ x in Set.Ici 0, d x := setIntegral_nonneg measurableSet_Ici hd₀; nlinarith
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hdi).mp hint_zero] with x hx
  exact sub_eq_zero.mp (abs_eq_zero.mp hx)

/-- Exact $L^1([0, \infty))$ integral of any nonnegative integrable solution of the subcritical
Volterra resolvent equation. -/
theorem setIntegral_Ici_eq_div_one_sub_of_resolvent {ψ : ℝ → ℝ}
    (hψ : Measurable ψ) (hψ₀ : ∀ x ≥ 0, 0 ≤ ψ x) (hψi : IntegrableOn ψ (Set.Ici 0))
    (hres : ∀ᵐ x ∂(volume.restrict (Set.Ici 0)), ψ x = φ x + halfLineConv ψ φ x) :
    ∫ x in Set.Ici 0, ψ x = (∫ x in Set.Ici 0, φ x) / (1 - ∫ x in Set.Ici 0, φ x) := by
  rw [integral_congr_ae (ae_eq_of_resolvent_ae hφ hφ₀ hφi hφlt hψ hψ₀ hψi
      (measurable_halfLineResolvent hφ) (fun x _ ↦ halfLineResolvent_nonneg φ x)
      (integrableOn_halfLineResolvent_Ici hφ hφ₀ hφi hφlt) hres
      (ae_halfLineResolvent_eq hφ hφ₀ hφi hφlt)),
    setIntegral_Ici_halfLineResolvent hφ hφ₀ hφi hφlt]

/-- Exact $L^1([0, \infty))$ integral of an everywhere subcritical Volterra resolvent. -/
theorem IsHalfLineVolterraResolvent.setIntegral_Ici_eq_div_one_sub {ψ : ℝ → ℝ}
    (hres : IsHalfLineVolterraResolvent φ ψ) (hψ : Measurable ψ)
    (hψ₀ : ∀ x ≥ 0, 0 ≤ ψ x) (hψi : IntegrableOn ψ (Set.Ici 0)) :
    ∫ x in Set.Ici 0, ψ x = (∫ x in Set.Ici 0, φ x) / (1 - ∫ x in Set.Ici 0, φ x) :=
  setIntegral_Ici_eq_div_one_sub_of_resolvent hφ hφ₀ hφi hφlt hψ hψ₀ hψi hres.ae_eq

section ResolventMoment

variable (hφm : IntegrableOn (fun t ↦ t * φ t) (Set.Ici 0)) {ψ : ℝ → ℝ}
  (hψ : Measurable ψ) (hψ₀ : ∀ x ≥ 0, 0 ≤ ψ x) (hψi : IntegrableOn ψ (Set.Ici 0))
  (hres : ∀ᵐ x ∂(volume.restrict (Set.Ici 0)), ψ x = φ x + halfLineConv ψ φ x)
include hφm hψ hψ₀ hψi hres

private lemma lintegral_Ici_ofReal_mul_of_resolvent :
    ∫⁻ x in Set.Ici 0, ENNReal.ofReal (x * ψ x) =
      ENNReal.ofReal ((1 / (1 - ∫ x in Set.Ici 0, φ x) ^ 2) * ∫ s in Set.Ici 0, s * φ s) := by
  let Φ : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (φ y)
  have hΦ : Measurable Φ := by fun_prop
  have hI : ∫⁻ x in Set.Ici 0, Φ x = ENNReal.ofReal (∫ x in Set.Ici 0, φ x) :=
    (ofReal_integral_eq_lintegral_ofReal hφi (ae_restrict_of_forall_mem measurableSet_Ici hφ₀)).symm
  have hM : ∫⁻ x in Set.Ici 0, ENNReal.ofReal x * Φ x =
      ENNReal.ofReal (∫ s in Set.Ici 0, s * φ s) := by
    rw [setLIntegral_congr_fun measurableSet_Ici fun s hs ↦ (ENNReal.ofReal_mul hs).symm,
      ← ofReal_integral_eq_lintegral_ofReal hφm
        (ae_restrict_of_forall_mem measurableSet_Ici fun s hs ↦ mul_nonneg hs (hφ₀ s hs))]
  have hae := ae_eq_of_resolvent_ae hφ hφ₀ hφi hφlt hψ hψ₀ hψi (measurable_halfLineResolvent hφ)
    (fun x _ ↦ halfLineResolvent_nonneg φ x) (integrableOn_halfLineResolvent_Ici hφ hφ₀ hφi hφlt)
    hres (ae_halfLineResolvent_eq hφ hφ₀ hφi hφlt)
  have hcongr : ∫⁻ x in Set.Ici 0, ENNReal.ofReal (x * ψ x) =
      ∫⁻ x in Set.Ici 0, ∑' n : ℕ, ENNReal.ofReal x * halfLineConvPowENN Φ n x := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici, hae,
      ae_tsum_halfLineConvPowENN_ne_top hφ hφ₀ hφi hφlt] with x hx hxeq hfin
    rw [hxeq, ENNReal.ofReal_mul hx, halfLineResolvent_apply, ENNReal.ofReal_toReal hfin,
      ENNReal.tsum_mul_left]
  rw [hcongr, lintegral_tsum (f := fun n x ↦ ENNReal.ofReal x * halfLineConvPowENN Φ n x)
    fun n ↦ (ENNReal.measurable_ofReal.mul (measurable_halfLineConvPowENN hΦ n)).aemeasurable]
  simp_rw [lintegral_Ici_ofReal_mul_halfLineConvPowENN hΦ, hI, hM]
  rw [ENNReal.tsum_mul_right,
    ennreal_tsum_nat_succ_mul_pow (setIntegral_nonneg measurableSet_Ici hφ₀) hφlt,
    ENNReal.ofReal_mul (div_nonneg zero_le_one (sq_nonneg _))]

/-- First-moment integrability on $[0, \infty)$ for any nonnegative integrable solution of the
subcritical Volterra resolvent equation when $t \mapsto t\,\varphi(t)$ is integrable. -/
theorem integrableOn_mul_id_Ici_of_resolvent : IntegrableOn (fun t ↦ t * ψ t) (Set.Ici 0) := by
  refine ⟨(measurable_id.mul hψ).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, setLIntegral_congr_fun measurableSet_Ici fun x hx ↦
      Real.eNorm_eq_ofReal (mul_nonneg hx (hψ₀ x hx)),
    lintegral_Ici_ofReal_mul_of_resolvent hφ hφ₀ hφi hφlt hφm hψ hψ₀ hψi hres]
  exact ENNReal.ofReal_lt_top

/-- Exact first-moment identity for any nonnegative integrable solution of the subcritical
half-line Volterra resolvent equation. -/
theorem setIntegral_Ici_mul_id_eq_of_resolvent :
    ∫ t in Set.Ici 0, t * ψ t =
      (1 / (1 - ∫ x in Set.Ici 0, φ x) ^ 2) * ∫ s in Set.Ici 0, s * φ s := by
  apply (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg measurableSet_Ici fun t ht ↦ mul_nonneg ht (hψ₀ t ht))
    (mul_nonneg (div_nonneg zero_le_one (sq_nonneg _))
      (setIntegral_nonneg measurableSet_Ici fun s hs ↦ mul_nonneg hs (hφ₀ s hs)))).mp
  rw [ofReal_integral_eq_lintegral_ofReal
      (integrableOn_mul_id_Ici_of_resolvent hφ hφ₀ hφi hφlt hφm hψ hψ₀ hψi hres)
      (ae_restrict_of_forall_mem measurableSet_Ici fun t ht ↦ mul_nonneg ht (hψ₀ t ht)),
    lintegral_Ici_ofReal_mul_of_resolvent hφ hφ₀ hφi hφlt hφm hψ hψ₀ hψi hres]

/-- First-moment upper bound for any nonnegative integrable solution of the subcritical
half-line Volterra resolvent equation. -/
theorem setIntegral_Ici_mul_id_le_of_resolvent :
    ∫ t in Set.Ici 0, t * ψ t ≤
      (1 / (1 - ∫ x in Set.Ici 0, φ x) ^ 2) * ∫ s in Set.Ici 0, s * φ s :=
  (setIntegral_Ici_mul_id_eq_of_resolvent hφ hφ₀ hφi hφlt hφm hψ hψ₀ hψi hres).le

end ResolventMoment

end Subcritical

end HalfLineResolvent

section TailFubini

/-- Fubini tail-integral identity on $[0, T]$ for any integrable function on $[0, \infty)$ and
any $T \ge 0$:
$\int_0^T (\int_{T - u}^\infty \psi(s)\,ds)\,du =
  \int_0^T s\,\psi(s)\,ds + T \int_T^\infty \psi(s)\,ds$. -/
theorem setIntegral_Icc_setIntegral_Ioi_sub {ψ : ℝ → ℝ}
    (hψ : IntegrableOn ψ (Set.Ici 0)) {T : ℝ} (hT : 0 ≤ T) :
    ∫ u in Set.Icc 0 T, ∫ s in Set.Ioi (T - u), ψ s =
      (∫ s in Set.Icc 0 T, s * ψ s) + T * ∫ s in Set.Ioi T, ψ s := by
  let μ : Measure ℝ := volume.restrict (Set.Icc 0 T)
  let ν : Measure ℝ := volume.restrict (Set.Ici 0)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | T - p.1 < p.2}
  have hS : MeasurableSet S := measurableSet_lt (measurable_const.sub measurable_fst) measurable_snd
  let F : ℝ → ℝ → ℝ := fun u s ↦ S.indicator (fun p ↦ ψ p.2) (u, s)
  have hF_int : Integrable (Function.uncurry F) (μ.prod ν) := by
    have hbase : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * ψ p.2) (μ.prod ν) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).mul_prod hψ
    simp only [one_mul] at hbase; exact hbase.indicator hS
  have hLHS : ∫ u in Set.Icc 0 T, ∫ s in Set.Ioi (T - u), ψ s = ∫ u, ∫ s, F u s ∂ν ∂μ :=
    setIntegral_congr_fun measurableSet_Icc fun u hu ↦ by
      have hsub : Set.Ioi (T - u) ⊆ Set.Ici 0 := fun _ hs ↦ le_trans (sub_nonneg.mpr hu.2) hs.le
      rw [← Measure.restrict_restrict_of_subset hsub, ← integral_indicator measurableSet_Ioi]
      exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by
        by_cases hs : T - u < s <;> simp [F, S, Set.indicator, hs])
  rw [hLHS, integral_integral_swap hF_int]
  have hdisj : Disjoint (Set.Icc (0 : ℝ) T) (Set.Ioi T) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
  have hinner : IntegrableOn (fun s ↦ ∫ u, F u s ∂μ) (Set.Ici 0) := hF_int.integral_prod_right
  change ∫ s in Set.Ici 0, ∫ u, F u s ∂μ = _
  rw [(Set.Icc_union_Ioi_eq_Ici hT).symm, setIntegral_union hdisj measurableSet_Ioi
    (hinner.mono_set Set.Icc_subset_Ici_self) (hinner.mono_set (Set.Ioi_subset_Ici hT))]
  congr 1
  · refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    change ∫ u in Set.Icc 0 T, F u s = s * ψ s
    have hsub : Set.Ioc (T - s) T ⊆ Set.Icc 0 T := fun _ hu ↦ ⟨by linarith [hu.1, hs.2], hu.2⟩
    have hset : ∫ u in Set.Icc 0 T, F u s = ∫ _ in Set.Ioc (T - s) T, ψ s := by
      rw [← Measure.restrict_restrict_of_subset hsub, ← integral_indicator measurableSet_Ioc]
      refine setIntegral_congr_fun measurableSet_Icc fun u hu ↦ ?_
      by_cases hlt : T - s < u
      · have hm1 : (u, s) ∈ S := Set.mem_ofPred.mpr (by linarith)
        have hm2 : u ∈ Set.Ioc (T - s) T := ⟨hlt, hu.2⟩
        simp [F, Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
      · have hm1 : (u, s) ∉ S := fun h ↦ hlt (by linarith [Set.mem_ofPred.mp h])
        have hm2 : u ∉ Set.Ioc (T - s) T := fun h ↦ hlt h.1
        simp [F, Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
    rw [hset, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_sub_cancel,
      ENNReal.toReal_ofReal hs.1]
  · rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    change ∫ u in Set.Icc 0 T, F u s = T * ψ s
    rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ ↦ ψ s) fun u hu ↦ by
        have hm : (u, s) ∈ S := Set.mem_ofPred.mpr (by linarith [hu.1, Set.mem_Ioi.mp hs])
        simp [F, Set.indicator_of_mem hm],
      setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal hT]

/-- Half-open interval form of the Fubini tail-integral identity on $(0, T]$ for any integrable
function on $[0, \infty)$ and any $T \ge 0$. -/
theorem setIntegral_Ioc_setIntegral_Ioi_sub {ψ : ℝ → ℝ}
    (hψ : IntegrableOn ψ (Set.Ici 0)) {T : ℝ} (hT : 0 ≤ T) :
    ∫ u in Set.Ioc 0 T, ∫ s in Set.Ioi (T - u), ψ s =
      (∫ s in Set.Ioc 0 T, s * ψ s) + T * ∫ s in Set.Ioi T, ψ s := by
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]; exact setIntegral_Icc_setIntegral_Ioi_sub hψ hT

end TailFubini

/-! ### 5. Concrete Positive and Critical Sharpness Witnesses -/

section Witnesses

private lemma integrableOn_exp_neg_Ici : IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Set.Ici 0) :=
  (integrableOn_exp_neg_Ioi 0).congr_set_ae Ioi_ae_eq_Ici.symm

private lemma setIntegral_Ici_exp_neg : ∫ x in Set.Ici (0 : ℝ), Real.exp (-x) = 1 := by
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]; exact integral_exp_neg_Ioi_zero

/-- Positive witness: for $\varphi(x) = \frac{1}{2} e^{-x}$, $\psi(x) = \frac{1}{2} e^{-x/2}$
solves the Volterra resolvent equation everywhere on $[0, \infty)$. -/
theorem isHalfLineVolterraResolvent_half_exp :
    IsHalfLineVolterraResolvent
      (fun x ↦ (1 / 2 : ℝ) * Real.exp (-x))
      (fun x ↦ (1 / 2 : ℝ) * Real.exp (-(1 / 2) * x)) := by
  intro x hx
  rw [halfLineConv_eq_intervalIntegral _ _ hx]
  have hrew : ∀ y : ℝ,
      (1 / 2 : ℝ) * Real.exp (-(1 / 2) * y) * ((1 / 2 : ℝ) * Real.exp (-(x - y))) =
        ((1 / 4 : ℝ) * Real.exp (-x)) * Real.exp ((1 / 2 : ℝ) * y) := fun y ↦ by
    have hexp : Real.exp (-(1 / 2) * y) * Real.exp (-(x - y)) =
        Real.exp (-x) * Real.exp ((1 / 2 : ℝ) * y) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linear_combination (1 / 4 : ℝ) * hexp
  have hftc : ∫ y in (0 : ℝ)..x, Real.exp ((1 / 2 : ℝ) * y) =
      2 * Real.exp ((1 / 2 : ℝ) * x) - 2 * Real.exp ((1 / 2 : ℝ) * 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y ↦ 2 * Real.exp ((1 / 2 : ℝ) * y))
      (fun y _ ↦ by
        have h1 : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y) (1 / 2 : ℝ) y := by
          simpa using (hasDerivAt_id y).const_mul (1 / 2 : ℝ)
        convert h1.exp.const_mul (2 : ℝ) using 1; ring)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hexp2 : Real.exp (-x) * Real.exp ((1 / 2 : ℝ) * x) = Real.exp (-(1 / 2) * x) := by
    rw [← Real.exp_add]; congr 1; ring
  simp_rw [hrew, intervalIntegral.integral_const_mul, hftc]
  simp only [mul_zero, Real.exp_zero, mul_one]; linear_combination -(1 / 2 : ℝ) * hexp2

/-- Exact $L^1([0, \infty))$ integral of $\psi(x) = \frac{1}{2} e^{-x/2}$. -/
theorem setIntegral_Ici_half_exp_resolvent :
    ∫ x in Set.Ici (0 : ℝ), (1 / 2 : ℝ) * Real.exp (-(1 / 2) * x) = 1 := by
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici, integral_const_mul,
    integral_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0]; norm_num

/-- Exact first moment on $[0, \infty)$ of $\psi(x) = \frac{1}{2} e^{-x/2}$. -/
theorem setIntegral_Ici_mul_id_half_exp_resolvent :
    ∫ t in Set.Ici (0 : ℝ), t * ((1 / 2 : ℝ) * Real.exp (-(1 / 2) * t)) = 2 := by
  let φ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * Real.exp (-x)
  let ψ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * Real.exp (-(1 / 2) * x)
  have hexp_m : Measurable fun y : ℝ ↦ Real.exp (-y) := by fun_prop
  have hexp_nn : ∀ y ≥ (0 : ℝ), 0 ≤ Real.exp (-y) := fun _ _ ↦ (Real.exp_pos _).le
  have hconv_exp : ∀ x ≥ 0,
      halfLineConv (fun y ↦ Real.exp (-y)) (fun y ↦ Real.exp (-y)) x = x * Real.exp (-x) :=
    fun x hx ↦ by
      rw [halfLineConv_apply, setIntegral_congr_fun measurableSet_Icc (g := fun _ ↦ Real.exp (-x))
          fun y _ ↦ by rw [← Real.exp_add]; congr 1; ring,
        setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal hx]
  have hm_int : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-t)) (Set.Ici 0) :=
    (integrableOn_halfLineConv_Ici hexp_m hexp_m hexp_nn hexp_nn integrableOn_exp_neg_Ici
      integrableOn_exp_neg_Ici).congr_fun hconv_exp measurableSet_Ici
  have hm_val : ∫ t in Set.Ici (0 : ℝ), t * Real.exp (-t) = 1 := by
    rw [← setIntegral_congr_fun measurableSet_Ici hconv_exp,
      setIntegral_Ici_halfLineConv hexp_m hexp_m hexp_nn hexp_nn integrableOn_exp_neg_Ici
        integrableOn_exp_neg_Ici, setIntegral_Ici_exp_neg, mul_one]
  have hφ_val : ∫ x in Set.Ici (0 : ℝ), φ x = 1 / 2 := by
    simp only [φ, integral_const_mul, setIntegral_Ici_exp_neg, mul_one]
  have hφm_eq : (fun t ↦ t * φ t) = fun t ↦ (1 / 2 : ℝ) * (t * Real.exp (-t)) :=
    funext fun t ↦ by simp only [φ]; ring
  rw [setIntegral_Ici_mul_id_eq_of_resolvent (by fun_prop : Measurable φ)
      (fun _ _ ↦ by positivity) (integrableOn_exp_neg_Ici.const_mul _) (by linarith)
      (hφm_eq ▸ hm_int.const_mul _) (by fun_prop : Measurable ψ) (fun _ _ ↦ by positivity)
      (((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).congr_set_ae
        Ioi_ae_eq_Ici.symm).const_mul _) isHalfLineVolterraResolvent_half_exp.ae_eq,
    hφ_val, hφm_eq, integral_const_mul, hm_val]; norm_num

/-- Critical sharpness witness: for $\varphi(x) = e^{-x}$ (where $\int_0^\infty \varphi = 1$),
no measurable nonnegative function $\psi \in L^1([0, \infty))$ satisfies the causal Volterra
resolvent equation almost everywhere on $[0, \infty)$. -/
theorem not_exists_integrableOn_resolvent_exp_neg :
    ¬ ∃ ψ : ℝ → ℝ, Measurable ψ ∧ (∀ x ≥ 0, 0 ≤ ψ x) ∧ IntegrableOn ψ (Set.Ici 0) ∧
      ∀ᵐ x ∂(volume.restrict (Set.Ici 0)),
        ψ x = Real.exp (-x) + halfLineConv ψ (fun y ↦ Real.exp (-y)) x := by
  rintro ⟨ψ, hψ, hψ₀, hψi, hres⟩
  have hφ : Measurable fun y : ℝ ↦ Real.exp (-y) := by fun_prop
  have hφ₀ : ∀ y ≥ 0, 0 ≤ Real.exp (-y) := fun _ _ ↦ (Real.exp_pos _).le
  have heq : ∫ x in Set.Ici 0, ψ x = (∫ x in Set.Ici (0 : ℝ), Real.exp (-x)) +
      (∫ x in Set.Ici 0, ψ x) * (∫ x in Set.Ici (0 : ℝ), Real.exp (-x)) :=
    (integral_congr_ae hres).trans <| (integral_add integrableOn_exp_neg_Ici
      (integrableOn_halfLineConv_Ici hψ hφ hψ₀ hφ₀ hψi integrableOn_exp_neg_Ici)).trans <| by
        rw [setIntegral_Ici_halfLineConv hψ hφ hψ₀ hφ₀ hψi integrableOn_exp_neg_Ici]
  rw [setIntegral_Ici_exp_neg, mul_one] at heq; linarith

end Witnesses

end MeasureTheory
