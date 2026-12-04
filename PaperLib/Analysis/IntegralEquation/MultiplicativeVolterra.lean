module

public import PaperLib.Analysis.IntegralEquation.HalfLineVolterra
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplicative Volterra Convolution and Neumann Resolvents on $[1, \infty)$

Multiplicative causal convolution $(u \star v)(x) = \int_{[1, x]} u(x / y)\,v(y)\,dy / y$ on
$[1, \infty)$, isometric logarithmic bridge to additive `MeasureTheory.halfLineConv` on
$[0, \infty)$, unconditional commutativity, measurability preservation, associativity for locally
bounded measurable functions, logarithmic simplex factorial bounds
$|k^{\star (m + 1)}(x)| \le M^{m + 1} (\log x)^m / m!$ for bounded measurable kernels, absolute
convergence and $M x^M$ growth bound of the alternating Neumann resolvent
`MeasureTheory.mulVolterraResolvent`, the multiplicative Volterra resolvent equation
$R_k + R_k \star k = k$ with locally bounded uniqueness, exact Volterra inversion
$u = g - g \star R_k$ for locally bounded measurable inputs $u$, and the closed-form reciprocal
kernel witness $k(y) = y^{-1} \implies R_k(x) = x^{-2}$.

## Main declarations

- `MeasureTheory.mulVolterraConv`, `MeasureTheory.mulVolterraConv_eq_zero_of_le_one`,
  `MeasureTheory.mulVolterraConv_eq_intervalIntegral`: multiplicative Volterra convolution on
  $[1, \infty)$.
- `MeasureTheory.mulVolterraConv_exp_eq_halfLineConv`,
  `MeasureTheory.mulVolterraConv_eq_halfLineConv_log`, `MeasureTheory.mulVolterraConv_comm`,
  `MeasureTheory.measurable_mulVolterraConv`, `MeasureTheory.mulVolterraConv_assoc`: logarithmic
  bridge to `halfLineConv`, commutativity, measurability, and locally bounded associativity.
- `MeasureTheory.iteratedMulVolterraKernel`, `MeasureTheory.measurable_iteratedMulVolterraKernel`,
  `MeasureTheory.abs_iteratedMulVolterraKernel_le`: iterated multiplicative Volterra kernels and
  logarithmic simplex factorial estimates.
- `MeasureTheory.mulVolterraResolvent`,
  `MeasureTheory.summable_alternating_iteratedMulVolterraKernel`,
  `MeasureTheory.abs_mulVolterraResolvent_le`, `MeasureTheory.measurable_mulVolterraResolvent`,
  `MeasureTheory.mulVolterraResolvent_add_conv_eq`,
  `MeasureTheory.eq_mulVolterraResolvent_of_add_conv_eq`,
  `MeasureTheory.eq_sub_mulVolterraConv_resolvent`: alternating Neumann resolvent, $M x^M$ bound,
  resolvent identity, uniqueness, and exact second-kind inversion.
- `MeasureTheory.mulVolterraResolvent_inv`: closed-form witness $R_{y \mapsto y^{-1}}(x) = x^{-2}$
  for $x \ge 1$.
-/

public section
noncomputable section

open Filter Set
open scoped ENNReal Nat Topology

namespace MeasureTheory

/-! ### 1. Multiplicative Convolution and Logarithmic Bridge to `halfLineConv` -/

section MulConv

/-- Multiplicative causal Volterra convolution on $[1, \infty)$:
$(u \star v)(x) = \int_{[1, x]} u(x / y)\,v(y)\,dy / y$. -/
def mulVolterraConv (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Set.Icc 1 x, u (x / y) * v y / y

/-- Definitional unfolding of `MeasureTheory.mulVolterraConv`. -/
theorem mulVolterraConv_def (u v : ℝ → ℝ) :
    mulVolterraConv u v = fun x ↦ ∫ y in Set.Icc 1 x, u (x / y) * v y / y := by rfl

@[simp, grind =]
theorem mulVolterraConv_apply (u v : ℝ → ℝ) (x : ℝ) :
    mulVolterraConv u v x = ∫ y in Set.Icc 1 x, u (x / y) * v y / y := by rfl

/-- `mulVolterraConv u v x` vanishes whenever $x \le 1$. -/
theorem mulVolterraConv_eq_zero_of_le_one {u v : ℝ → ℝ} {x : ℝ} (hx : x ≤ 1) :
    mulVolterraConv u v x = 0 := by
  have hvol : volume (Set.Icc (1 : ℝ) x) = 0 := by
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero]
    linarith
  rw [mulVolterraConv_apply, Measure.restrict_eq_zero.mpr hvol, integral_zero_measure]

theorem mulVolterraConv_one (u v : ℝ → ℝ) : mulVolterraConv u v 1 = 0 :=
  mulVolterraConv_eq_zero_of_le_one le_rfl

/-- Representation of `mulVolterraConv` as an interval integral on $[1, x]$ for $x \ge 1$. -/
theorem mulVolterraConv_eq_intervalIntegral (u v : ℝ → ℝ) {x : ℝ} (hx : 1 ≤ x) :
    mulVolterraConv u v x = ∫ y in (1 : ℝ)..x, u (x / y) * v y / y := by
  rw [mulVolterraConv_apply, intervalIntegral.integral_of_le hx,
    MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- Isometric logarithmic bridge: $(u \star v)(e^s) = ((u \circ \exp) * (v \circ \exp))(s)$ for all
$s \in \mathbb{R}$. -/
theorem mulVolterraConv_exp_eq_halfLineConv (u v : ℝ → ℝ) (s : ℝ) :
    mulVolterraConv u v (Real.exp s) = halfLineConv (u ∘ Real.exp) (v ∘ Real.exp) s := by
  rcases le_or_gt s 0 with hs | hs
  · rw [mulVolterraConv_eq_zero_of_le_one (Real.exp_le_one_iff.mpr hs),
      halfLineConv_eq_zero_of_nonpos hs]
  · have hs0 : 0 ≤ s := hs.le
    have himg : Real.exp '' Set.Icc 0 s = Set.Icc 1 (Real.exp s) := by
      ext y
      simp only [Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨t, ⟨ht0, hts⟩, rfl⟩
        exact ⟨Real.one_le_exp ht0, Real.exp_le_exp.mpr hts⟩
      · rintro ⟨hy1, hys⟩
        have hy0 : 0 < y := zero_lt_one.trans_le hy1
        exact ⟨Real.log y, ⟨Real.log_nonneg hy1, (Real.log_le_iff_le_exp hy0).mpr hys⟩,
          Real.exp_log hy0⟩
    rw [mulVolterraConv_apply, ← himg,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
        (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn]
    have heq :
        (∫ t in Set.Icc 0 s,
            |Real.exp t| • (u (Real.exp s / Real.exp t) * v (Real.exp t) / Real.exp t)) =
          halfLineConv (v ∘ Real.exp) (u ∘ Real.exp) s := by
      rw [halfLineConv_apply]
      refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
      rw [abs_of_pos (Real.exp_pos t), smul_eq_mul, ← Real.exp_sub]
      dsimp only [Function.comp_apply]
      have hexp : Real.exp t ≠ 0 := Real.exp_ne_zero t
      field_simp [hexp]
    rw [heq, halfLineConv_comm]

/-- Logarithmic representation $(u \star v)(x) = ((u \circ \exp) * (v \circ \exp))(\log x)$ for
$x \ge 1$. -/
theorem mulVolterraConv_eq_halfLineConv_log (u v : ℝ → ℝ) {x : ℝ} (hx : 1 ≤ x) :
    mulVolterraConv u v x = halfLineConv (u ∘ Real.exp) (v ∘ Real.exp) (Real.log x) := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  conv_lhs => rw [← Real.exp_log hx_pos]
  exact mulVolterraConv_exp_eq_halfLineConv u v (Real.log x)

/-- Unconditional commutativity of multiplicative Volterra convolution. -/
theorem mulVolterraConv_comm (u v : ℝ → ℝ) (x : ℝ) :
    mulVolterraConv u v x = mulVolterraConv v u x := by
  by_cases hx : 1 ≤ x
  · rw [mulVolterraConv_eq_halfLineConv_log u v hx, mulVolterraConv_eq_halfLineConv_log v u hx,
      halfLineConv_comm]
  · have hle : x ≤ 1 := le_of_not_ge hx
    rw [mulVolterraConv_eq_zero_of_le_one hle, mulVolterraConv_eq_zero_of_le_one hle]

/-- Multiplicative Volterra convolution preserves measurability on $\mathbb{R}$. -/
theorem measurable_mulVolterraConv {u v : ℝ → ℝ} (hu : Measurable u) (hv : Measurable v) :
    Measurable (mulVolterraConv u v) := by
  have hmh : Measurable (fun x : ℝ ↦ halfLineConv (u ∘ Real.exp) (v ∘ Real.exp) (Real.log x)) :=
    (measurable_halfLineConv (hu.comp Real.measurable_exp) (hv.comp Real.measurable_exp)).comp
      Real.measurable_log
  have heq : mulVolterraConv u v =
      Set.indicator (Set.Ici (1 : ℝ))
        (fun x ↦ halfLineConv (u ∘ Real.exp) (v ∘ Real.exp) (Real.log x)) := by
    ext x
    by_cases hx : 1 ≤ x
    · rw [Set.indicator_of_mem hx, mulVolterraConv_eq_halfLineConv_log u v hx]
    · rw [Set.indicator_of_notMem hx, mulVolterraConv_eq_zero_of_le_one (le_of_not_ge hx)]
  rw [heq]
  exact hmh.indicator measurableSet_Ici

theorem mulVolterraConv_zero_left (v : ℝ → ℝ) (x : ℝ) : mulVolterraConv 0 v x = 0 := by
  simp [mulVolterraConv_apply]

theorem mulVolterraConv_zero_right (u : ℝ → ℝ) (x : ℝ) : mulVolterraConv u 0 x = 0 := by
  simp [mulVolterraConv_apply]

theorem mulVolterraConv_const_mul (c : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    mulVolterraConv (fun y ↦ c * u y) v x = c * mulVolterraConv u v x := by
  rw [mulVolterraConv_apply, mulVolterraConv_apply, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ by ring

theorem mulVolterraConv_mul_const (c : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    mulVolterraConv u (fun y ↦ c * v y) x = c * mulVolterraConv u v x := by
  rw [mulVolterraConv_comm, mulVolterraConv_const_mul, mulVolterraConv_comm]

theorem mulVolterraConv_congr_Icc {u₁ u₂ v₁ v₂ : ℝ → ℝ} {X : ℝ}
    (hu : ∀ y ∈ Set.Icc 1 X, u₁ y = u₂ y) (hv : ∀ y ∈ Set.Icc 1 X, v₁ y = v₂ y)
    {x : ℝ} (hxX : x ≤ X) :
    mulVolterraConv u₁ v₁ x = mulVolterraConv u₂ v₂ x := by
  by_cases hx1 : 1 ≤ x
  · rw [mulVolterraConv_apply, mulVolterraConv_apply]
    refine setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
    rcases hy with ⟨hy1, hyx⟩
    have hy_pos : 0 < y := zero_lt_one.trans_le hy1
    have hxy : x / y ∈ Set.Icc 1 X :=
      ⟨(one_le_div hy_pos).mpr hyx, (div_le_iff₀ hy_pos).mpr (by nlinarith)⟩
    rw [hu (x / y) hxy, hv y ⟨hy1, hyx.trans hxX⟩]
  · rw [mulVolterraConv_eq_zero_of_le_one (le_of_not_ge hx1),
      mulVolterraConv_eq_zero_of_le_one (le_of_not_ge hx1)]

private lemma integrableOn_mul_div_of_bdd {u v : ℝ → ℝ} {x B₁ B₂ : ℝ} (hx : 1 ≤ x)
    (hu_meas : Measurable u) (hv_meas : Measurable v)
    (hu : ∀ y ∈ Set.Icc 1 x, |u y| ≤ B₁) (hv : ∀ y ∈ Set.Icc 1 x, |v y| ≤ B₂) :
    IntegrableOn (fun y ↦ u (x / y) * v y / y) (Set.Icc 1 x) volume := by
  have hB₁ : 0 ≤ B₁ := (abs_nonneg (u 1)).trans (hu 1 ⟨le_rfl, hx⟩)
  have hB₂ : 0 ≤ B₂ := (abs_nonneg (v 1)).trans (hv 1 ⟨le_rfl, hx⟩)
  have hmeas : Measurable (fun y : ℝ ↦ u (x / y) * v y / y) :=
    ((hu_meas.comp (measurable_const.div measurable_id)).mul hv_meas).div measurable_id
  have hfin : volume (Set.Icc (1 : ℝ) x) < ⊤ := isCompact_Icc.measure_lt_top
  refine Integrable.mono' (integrableOn_const (hs := hfin.ne) (C := B₁ * B₂))
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  rcases hy with ⟨hy1, hyx⟩
  have hy_pos : 0 < y := zero_lt_one.trans_le hy1
  have hxy : x / y ∈ Set.Icc 1 x :=
    ⟨(one_le_div hy_pos).mpr hyx, div_le_self (zero_le_one.trans hx) hy1⟩
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hy_pos]
  calc
    |u (x / y)| * |v y| / y ≤ (B₁ * B₂) / 1 := by
      have hprod : |u (x / y)| * |v y| ≤ B₁ * B₂ :=
        mul_le_mul (hu _ hxy) (hv y ⟨hy1, hyx⟩) (abs_nonneg _) hB₁
      exact div_le_div₀ (mul_nonneg hB₁ hB₂) hprod zero_lt_one hy1
    _ = B₁ * B₂ := div_one _

theorem mulVolterraConv_add_left {u₁ u₂ v : ℝ → ℝ} {x B₁ B₂ Bv : ℝ} (hx : 1 ≤ x)
    (hu₁ : Measurable u₁) (hu₂ : Measurable u₂) (hv : Measurable v)
    (hb₁ : ∀ y ∈ Set.Icc 1 x, |u₁ y| ≤ B₁) (hb₂ : ∀ y ∈ Set.Icc 1 x, |u₂ y| ≤ B₂)
    (hbv : ∀ y ∈ Set.Icc 1 x, |v y| ≤ Bv) :
    mulVolterraConv (u₁ + u₂) v x = mulVolterraConv u₁ v x + mulVolterraConv u₂ v x := by
  have hint₁ := integrableOn_mul_div_of_bdd hx hu₁ hv hb₁ hbv
  have hint₂ := integrableOn_mul_div_of_bdd hx hu₂ hv hb₂ hbv
  rw [mulVolterraConv_apply, mulVolterraConv_apply, mulVolterraConv_apply,
    ← integral_add hint₁ hint₂]
  refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
  simp only [Pi.add_apply]
  ring

theorem mulVolterraConv_sub_left {u₁ u₂ v : ℝ → ℝ} {x B₁ B₂ Bv : ℝ} (hx : 1 ≤ x)
    (hu₁ : Measurable u₁) (hu₂ : Measurable u₂) (hv : Measurable v)
    (hb₁ : ∀ y ∈ Set.Icc 1 x, |u₁ y| ≤ B₁) (hb₂ : ∀ y ∈ Set.Icc 1 x, |u₂ y| ≤ B₂)
    (hbv : ∀ y ∈ Set.Icc 1 x, |v y| ≤ Bv) :
    mulVolterraConv (u₁ - u₂) v x = mulVolterraConv u₁ v x - mulVolterraConv u₂ v x := by
  have hint₁ := integrableOn_mul_div_of_bdd hx hu₁ hv hb₁ hbv
  have hint₂ := integrableOn_mul_div_of_bdd hx hu₂ hv hb₂ hbv
  rw [mulVolterraConv_apply, mulVolterraConv_apply, mulVolterraConv_apply,
    ← integral_sub hint₁ hint₂]
  refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
  simp only [Pi.sub_apply]
  ring

private lemma halfLineConv_assoc_bdd {U V W : ℝ → ℝ} {s B₁ B₂ B₃ : ℝ} (hs : 0 ≤ s)
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W)
    (hb₁ : ∀ t ∈ Set.Icc 0 s, |U t| ≤ B₁) (hb₂ : ∀ t ∈ Set.Icc 0 s, |V t| ≤ B₂)
    (hb₃ : ∀ t ∈ Set.Icc 0 s, |W t| ≤ B₃) :
    halfLineConv (halfLineConv U V) W s = halfLineConv U (halfLineConv V W) s := by
  have hB₁ : 0 ≤ B₁ := (abs_nonneg (U 0)).trans (hb₁ 0 ⟨le_rfl, hs⟩)
  have hB₂ : 0 ≤ B₂ := (abs_nonneg (V 0)).trans (hb₂ 0 ⟨le_rfl, hs⟩)
  have hB₃ : 0 ≤ B₃ := (abs_nonneg (W 0)).trans (hb₃ 0 ⟨le_rfl, hs⟩)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ s}
  have hS_meas : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const))
  let G : ℝ × ℝ → ℝ := S.indicator fun p ↦ U p.1 * V (p.2 - p.1) * W (s - p.2)
  have hG_meas : Measurable G :=
    ((hU.comp measurable_fst).mul
      (hV.comp (measurable_snd.sub measurable_fst)) |>.mul
      (hW.comp (measurable_const.sub measurable_snd))).indicator hS_meas
  have hG_int : Integrable G (volume.prod volume) := by
    let box := Set.Icc (0 : ℝ) s ×ˢ Set.Icc (0 : ℝ) s
    have hbox_meas : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc
    have hbox_fin : (volume.prod volume) box < ⊤ :=
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top
    have hdom : Integrable (box.indicator fun _ ↦ B₁ * B₂ * B₃) (volume.prod volume) :=
      (integrableOn_const (hs := hbox_fin.ne) (C := B₁ * B₂ * B₃)).integrable_indicator hbox_meas
    refine hdom.mono' hG_meas.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ S
    · have hp_box : p ∈ box := ⟨⟨hp.1, hp.2.1.trans hp.2.2⟩, ⟨hp.1.trans hp.2.1, hp.2.2⟩⟩
      dsimp only [G]
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp_box, Real.norm_eq_abs, abs_mul, abs_mul]
      rcases hp with ⟨hp1, hp12, hp2s⟩
      have h1 := hb₁ p.1 ⟨hp1, hp12.trans hp2s⟩
      have h2 := hb₂ (p.2 - p.1) ⟨by linarith, by linarith⟩
      have h3 := hb₃ (s - p.2) ⟨by linarith, by linarith⟩
      exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) hB₁) h3 (abs_nonneg _) (mul_nonneg hB₁ hB₂)
    · dsimp only [G]
      rw [Set.indicator_of_notMem hp, norm_zero]
      by_cases hb : p ∈ box
      · rw [Set.indicator_of_mem hb]; positivity
      · rw [Set.indicator_of_notMem hb]
  have hfub : (∫ a, ∫ b, G (a, b)) = ∫ b, ∫ a, G (a, b) :=
    MeasureTheory.integral_integral_swap (f := fun a b ↦ G (a, b)) hG_int
  have hlhs : (∫ b, ∫ a, G (a, b)) = halfLineConv (halfLineConv U V) W s := by
    rw [halfLineConv_apply, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun b ↦ ?_)
    dsimp only
    by_cases hb : b ∈ Set.Icc (0 : ℝ) s
    · rw [Set.indicator_of_mem hb, halfLineConv_apply, ← integral_mul_const,
        ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
      by_cases ha : a ∈ Set.Icc (0 : ℝ) b
      · have hp : (a, b) ∈ S := ⟨ha.1, ha.2, hb.2⟩
        simp [G, Set.indicator_of_mem hp, Set.indicator_of_mem ha]
      · have hp : (a, b) ∉ S := fun h ↦ ha ⟨h.1, h.2.1⟩
        simp [G, Set.indicator_of_notMem hp, Set.indicator_of_notMem ha]
    · rw [Set.indicator_of_notMem hb]
      have h0 : ∀ a, G (a, b) = 0 := fun a ↦
        Set.indicator_of_notMem (fun h : (a, b) ∈ S ↦ hb ⟨h.1.trans h.2.1, h.2.2⟩) _
      simp [h0]
  have hrhs : (∫ a, ∫ b, G (a, b)) = halfLineConv U (halfLineConv V W) s := by
    rw [halfLineConv_apply, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
    dsimp only
    by_cases ha : a ∈ Set.Icc (0 : ℝ) s
    · rw [Set.indicator_of_mem ha, halfLineConv_apply]
      have hslice :
          (∫ b, G (a, b)) = U a * ∫ c in Set.Icc 0 (s - a), V c * W (s - a - c) := by
        have hg_eq : (fun b ↦ G (a, b)) =
            (Set.Icc a s).indicator fun b ↦ U a * (V (b - a) * W (s - b)) := by
          ext b
          by_cases hab : b ∈ Set.Icc a s
          · have hp : (a, b) ∈ S := ⟨ha.1, hab.1, hab.2⟩
            simp [G, Set.indicator_of_mem hp, Set.indicator_of_mem hab, mul_assoc]
          · have hp : (a, b) ∉ S := fun h ↦ hab ⟨h.2.1, h.2.2⟩
            simp [G, Set.indicator_of_notMem hp, Set.indicator_of_notMem hab]
        rw [hg_eq, ← integral_add_left_eq_self _ a, ← integral_indicator measurableSet_Icc,
          ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun c ↦ ?_)
        by_cases hc : c ∈ Set.Icc (0 : ℝ) (s - a)
        · have hac : a + c ∈ Set.Icc a s := ⟨by linarith [hc.1], by linarith [hc.2]⟩
          simp only [Set.indicator_of_mem hac, Set.indicator_of_mem hc]
          have h1 : a + c - a = c := by ring
          have h2 : s - (a + c) = s - a - c := by ring
          rw [h1, h2]
        · have hac : a + c ∉ Set.Icc a s := fun h ↦ hc ⟨by linarith [h.1], by linarith [h.2]⟩
          simp [Set.indicator_of_notMem hac, Set.indicator_of_notMem hc]
      exact hslice
    · rw [Set.indicator_of_notMem ha]
      have h0 : ∀ b, G (a, b) = 0 := fun b ↦
        Set.indicator_of_notMem (fun h : (a, b) ∈ S ↦ ha ⟨h.1, h.2.1.trans h.2.2⟩) _
      simp [h0]
  rw [← hlhs, ← hrhs]
  exact hfub.symm

/-- Associativity of `mulVolterraConv` for measurable functions bounded on $[1, X]$. -/
theorem mulVolterraConv_assoc {u v w : ℝ → ℝ} {X B₁ B₂ B₃ : ℝ}
    (hu : Measurable u) (hv : Measurable v) (hw : Measurable w)
    (hb₁ : ∀ y ∈ Set.Icc 1 X, |u y| ≤ B₁) (hb₂ : ∀ y ∈ Set.Icc 1 X, |v y| ≤ B₂)
    (hb₃ : ∀ y ∈ Set.Icc 1 X, |w y| ≤ B₃) {x : ℝ} (hxX : x ≤ X) :
    mulVolterraConv (mulVolterraConv u v) w x = mulVolterraConv u (mulVolterraConv v w) x := by
  by_cases hx1 : 1 ≤ x
  · set s := Real.log x
    have hs0 : 0 ≤ s := Real.log_nonneg hx1
    have hexp_mem : ∀ t ∈ Set.Icc 0 s, Real.exp t ∈ Set.Icc 1 X := fun t ht ↦ by
      have hx_pos : 0 < x := zero_lt_one.trans_le hx1
      exact ⟨Real.one_le_exp ht.1,
        (Real.exp_le_exp.mpr ht.2).trans (by rw [Real.exp_log hx_pos]; exact hxX)⟩
    have hlhs :
        mulVolterraConv (mulVolterraConv u v) w x =
          halfLineConv (halfLineConv (u ∘ Real.exp) (v ∘ Real.exp)) (w ∘ Real.exp) s := by
      rw [mulVolterraConv_eq_halfLineConv_log _ _ hx1]
      have hcongr : (mulVolterraConv u v ∘ Real.exp) =
          halfLineConv (u ∘ Real.exp) (v ∘ Real.exp) := by
        ext t; exact mulVolterraConv_exp_eq_halfLineConv u v t
      rw [hcongr]
    have hrhs :
        mulVolterraConv u (mulVolterraConv v w) x =
          halfLineConv (u ∘ Real.exp) (halfLineConv (v ∘ Real.exp) (w ∘ Real.exp)) s := by
      rw [mulVolterraConv_eq_halfLineConv_log _ _ hx1]
      have hcongr : (mulVolterraConv v w ∘ Real.exp) =
          halfLineConv (v ∘ Real.exp) (w ∘ Real.exp) := by
        ext t; exact mulVolterraConv_exp_eq_halfLineConv v w t
      rw [hcongr]
    rw [hlhs, hrhs]
    exact halfLineConv_assoc_bdd hs0 (hu.comp Real.measurable_exp) (hv.comp Real.measurable_exp)
      (hw.comp Real.measurable_exp) (fun t ht ↦ hb₁ _ (hexp_mem t ht))
      (fun t ht ↦ hb₂ _ (hexp_mem t ht)) (fun t ht ↦ hb₃ _ (hexp_mem t ht))
  · have hle : x ≤ 1 := le_of_not_ge hx1
    rw [mulVolterraConv_eq_zero_of_le_one hle, mulVolterraConv_eq_zero_of_le_one hle]

end MulConv

/-! ### 2. Iterated Multiplicative Kernels, Neumann Resolvent, and Inversion -/

section MulResolvent

/-- Iterated multiplicative Volterra kernels $k^{\star m}$ ($m \in \mathbb{N}$), with
$k^{\star 0} = 0$, $k^{\star 1} = \mathbf{1}_{[1, \infty)} k$, and
$k^{\star (m + 2)} = k^{\star (m + 1)} \star k$. -/
def iteratedMulVolterraKernel (k : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => 0
  | 1 => Set.indicator (Set.Ici 1) k
  | m + 2 => mulVolterraConv (iteratedMulVolterraKernel k (m + 1)) k

@[simp, grind =]
theorem iteratedMulVolterraKernel_zero (k : ℝ → ℝ) (x : ℝ) :
    iteratedMulVolterraKernel k 0 x = 0 := by rfl

theorem iteratedMulVolterraKernel_one (k : ℝ → ℝ) (x : ℝ) :
    iteratedMulVolterraKernel k 1 x = Set.indicator (Set.Ici 1) k x := by rfl

theorem iteratedMulVolterraKernel_one_of_one_le (k : ℝ → ℝ) {x : ℝ} (hx : 1 ≤ x) :
    iteratedMulVolterraKernel k 1 x = k x := by
  rw [iteratedMulVolterraKernel_one, Set.indicator_of_mem hx]

theorem iteratedMulVolterraKernel_succ_succ (k : ℝ → ℝ) (m : ℕ) (x : ℝ) :
    iteratedMulVolterraKernel k (m + 2) x =
      mulVolterraConv (iteratedMulVolterraKernel k (m + 1)) k x := by rfl

theorem iteratedMulVolterraKernel_eq_zero_of_lt_one (k : ℝ → ℝ) (m : ℕ) {x : ℝ} (hx : x < 1) :
    iteratedMulVolterraKernel k m x = 0 := by
  cases m with
  | zero => simp
  | succ m =>
    cases m with
    | zero =>
      rw [iteratedMulVolterraKernel_one, Set.indicator_of_notMem]
      simpa using hx
    | succ m =>
      rw [iteratedMulVolterraKernel_succ_succ, mulVolterraConv_eq_zero_of_le_one hx.le]

/-- Measurability of `iteratedMulVolterraKernel k m` for measurable $k$. -/
theorem measurable_iteratedMulVolterraKernel {k : ℝ → ℝ} (hk : Measurable k) :
    ∀ m : ℕ, Measurable (iteratedMulVolterraKernel k m)
  | 0 => measurable_const
  | 1 => hk.indicator measurableSet_Ici
  | m + 2 => measurable_mulVolterraConv (measurable_iteratedMulVolterraKernel hk (m + 1)) hk

private lemma integral_sub_pow_div_factorial (s : ℝ) (m : ℕ) :
    (∫ t in (0 : ℝ)..s, (s - t) ^ m / (m ! : ℝ)) = s ^ (m + 1) / ((m + 1)! : ℝ) := by
  let F : ℝ → ℝ := fun t ↦ -((s - t) ^ (m + 1) / ((m + 1)! : ℝ))
  have hderiv : ∀ t ∈ Set.uIcc 0 s, HasDerivAt F ((s - t) ^ m / (m ! : ℝ)) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ ↦ s - u) (-1) t :=
      ((hasDerivAt_const t s).sub (hasDerivAt_id' t)).congr_deriv (zero_sub 1)
    have h2 : HasDerivAt (fun u : ℝ ↦ (s - u) ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * (s - t) ^ m * (-1)) t := h1.pow (m + 1)
    have h3 : HasDerivAt F (-(((m + 1 : ℕ) : ℝ) * (s - t) ^ m * (-1) / ((m + 1)! : ℝ))) t :=
      (h2.div_const ((m + 1)! : ℝ)).neg
    refine h3.congr_deriv ?_
    have hfac : ((m + 1)! : ℝ) = ((m + 1 : ℕ) : ℝ) * (m ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [hfac]
    field_simp [hm1, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]
  have hint : IntervalIntegrable (fun t ↦ (s - t) ^ m / (m ! : ℝ)) volume 0 s :=
    (Continuous.intervalIntegrable (by continuity) 0 s)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  rw [sub_self, sub_zero, zero_pow (Nat.succ_ne_zero m), zero_div, neg_zero, zero_sub, neg_neg]

/-- Logarithmic simplex factorial bound: if $|k(y)| \le M$ on $[1, X]$ ($M \ge 0$), then
$|k^{\star (m + 1)}(x)| \le M^{m + 1} (\log x)^m / m!$ for all $m \in \mathbb{N}$ and
$x \in [1, X]$. -/
theorem abs_iteratedMulVolterraKernel_le_on {k : ℝ → ℝ} (hk : Measurable k) {X M : ℝ}
    (hM0 : 0 ≤ M) (hkM : ∀ y ∈ Set.Icc 1 X, |k y| ≤ M) :
    ∀ (m : ℕ) {x : ℝ}, x ∈ Set.Icc 1 X →
      |iteratedMulVolterraKernel k (m + 1) x| ≤ M ^ (m + 1) * (Real.log x) ^ m / (m ! : ℝ)
  | 0, x, hx => by
    rw [iteratedMulVolterraKernel_one_of_one_le k hx.1]
    simpa using hkM x hx
  | m + 1, x, hx => by
    rw [iteratedMulVolterraKernel_succ_succ, mulVolterraConv_eq_halfLineConv_log _ _ hx.1,
      halfLineConv_comm]
    set s := Real.log x
    have hs0 : 0 ≤ s := Real.log_nonneg hx.1
    rw [halfLineConv_eq_intervalIntegral _ _ hs0]
    have hexp_mem : ∀ t ∈ Set.Icc 0 s, Real.exp t ∈ Set.Icc 1 X := fun t ht ↦ by
      have hx_pos : 0 < x := zero_lt_one.trans_le hx.1
      exact ⟨Real.one_le_exp ht.1,
        (Real.exp_le_exp.mpr ht.2).trans (by rw [Real.exp_log hx_pos]; exact hx.2)⟩
    have hint_rhs :
        IntervalIntegrable (fun t ↦ M ^ (m + 2) * ((s - t) ^ m / (m ! : ℝ))) volume 0 s :=
      Continuous.intervalIntegrable (by continuity) 0 s
    have hnorm2 :
        |∫ t in (0 : ℝ)..s,
            (k ∘ Real.exp) t * (iteratedMulVolterraKernel k (m + 1) ∘ Real.exp) (s - t)| ≤
          ∫ t in (0 : ℝ)..s, M ^ (m + 2) * ((s - t) ^ m / (m ! : ℝ)) := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le hs0 (Eventually.of_forall fun t ht ↦ ?_)
        hint_rhs
      have ht_icc : t ∈ Set.Icc 0 s := ⟨ht.1.le, ht.2⟩
      have hst_icc : s - t ∈ Set.Icc 0 s := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have h1 := abs_iteratedMulVolterraKernel_le_on hk hM0 hkM m (hexp_mem (s - t) hst_icc)
      rw [Real.log_exp] at h1
      have h2 := hkM _ (hexp_mem t ht_icc)
      dsimp only [Function.comp_apply]
      rw [Real.norm_eq_abs, abs_mul]
      calc
        |k (Real.exp t)| * |iteratedMulVolterraKernel k (m + 1) (Real.exp (s - t))|
          ≤ M * (M ^ (m + 1) * (s - t) ^ m / (m ! : ℝ)) :=
            mul_le_mul h2 h1 (abs_nonneg _) hM0
        _ = M ^ (m + 2) * ((s - t) ^ m / (m ! : ℝ)) := by rw [pow_succ]; ring
    calc
      |∫ t in (0 : ℝ)..s,
          (k ∘ Real.exp) t * (iteratedMulVolterraKernel k (m + 1) ∘ Real.exp) (s - t)|
        ≤ ∫ t in (0 : ℝ)..s, M ^ (m + 2) * ((s - t) ^ m / (m ! : ℝ)) := hnorm2
      _ = M ^ (m + 2) * ∫ t in (0 : ℝ)..s, (s - t) ^ m / (m ! : ℝ) :=
          intervalIntegral.integral_const_mul _ _
      _ = M ^ (m + 2) * (s ^ (m + 1) / ((m + 1)! : ℝ)) := by
          rw [integral_sub_pow_div_factorial s m]
      _ = M ^ (m + 2) * s ^ (m + 1) / ((m + 1)! : ℝ) := (mul_div_assoc _ _ _).symm

/-- Global logarithmic simplex factorial bound when $|k(y)| \le M$ for all $y \ge 1$. -/
theorem abs_iteratedMulVolterraKernel_le {k : ℝ → ℝ} (hk : Measurable k) {M : ℝ} (hM0 : 0 ≤ M)
    (hkM : ∀ y ≥ 1, |k y| ≤ M) (m : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    |iteratedMulVolterraKernel k (m + 1) x| ≤ M ^ (m + 1) * (Real.log x) ^ m / (m ! : ℝ) :=
  abs_iteratedMulVolterraKernel_le_on hk hM0 (fun y hy ↦ hkM y hy.1) m ⟨hx, le_rfl⟩

/-- Alternating Neumann-series multiplicative Volterra resolvent on $[1, \infty)$:
$R_k(x) = \sum_{m = 0}^\infty (-1)^m k^{\star (m + 1)}(x)$ for $x \ge 1$, and $0$ for $x < 1$. -/
def mulVolterraResolvent (k : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < 1 then 0 else ∑' m : ℕ, (-1 : ℝ) ^ m * iteratedMulVolterraKernel k (m + 1) x

/-- Definitional unfolding of `MeasureTheory.mulVolterraResolvent`. -/
theorem mulVolterraResolvent_def (k : ℝ → ℝ) (x : ℝ) :
    mulVolterraResolvent k x =
      if x < 1 then 0 else ∑' m : ℕ, (-1 : ℝ) ^ m * iteratedMulVolterraKernel k (m + 1) x := by rfl

theorem mulVolterraResolvent_of_lt_one (k : ℝ → ℝ) {x : ℝ} (hx : x < 1) :
    mulVolterraResolvent k x = 0 := by
  rw [mulVolterraResolvent_def, ite_eq_left_iff]
  exact fun h ↦ absurd hx h

theorem mulVolterraResolvent_of_one_le (k : ℝ → ℝ) {x : ℝ} (hx : 1 ≤ x) :
    mulVolterraResolvent k x =
      ∑' m : ℕ, (-1 : ℝ) ^ m * iteratedMulVolterraKernel k (m + 1) x := by
  rw [mulVolterraResolvent_def, ite_eq_right_iff]
  intro h
  linarith

/-- Measurability of `mulVolterraResolvent k` when $k$ is measurable. -/
theorem measurable_mulVolterraResolvent {k : ℝ → ℝ} (hk : Measurable k) :
    Measurable (mulVolterraResolvent k) := by
  have hsum : Measurable (fun x : ℝ ↦
      ∑' m : ℕ, (-1 : ℝ) ^ m * iteratedMulVolterraKernel k (m + 1) x) :=
    Measurable.tsum fun m ↦
      measurable_const.mul (measurable_iteratedMulVolterraKernel hk (m + 1))
  have heq : mulVolterraResolvent k =
      Set.indicator (Set.Ici 1)
        (fun x ↦ ∑' m : ℕ, (-1 : ℝ) ^ m * iteratedMulVolterraKernel k (m + 1) x) := by
    ext x
    by_cases hx : 1 ≤ x
    · rw [Set.indicator_of_mem hx, mulVolterraResolvent_of_one_le k hx]
    · rw [Set.indicator_of_notMem hx, mulVolterraResolvent_of_lt_one k (lt_of_not_ge hx)]
  rw [heq]
  exact hsum.indicator measurableSet_Ici

/-- Absolute summability of the alternating Neumann series for $R_k(x)$ when $k$ is measurable and
bounded on $[1, x]$. -/
theorem summable_alternating_iteratedMulVolterraKernel {k : ℝ → ℝ} (hk : Measurable k) {x M : ℝ}
    (hx : 1 ≤ x) (hM0 : 0 ≤ M) (hkM : ∀ y ∈ Set.Icc 1 x, |k y| ≤ M) :
    Summable (fun m : ℕ ↦ (-1 : ℝ) ^ m * iteratedMulVolterraKernel k (m + 1) x) := by
  refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial (M * Real.log x)).mul_left M)
    fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  calc
    |iteratedMulVolterraKernel k (m + 1) x|
      ≤ M ^ (m + 1) * (Real.log x) ^ m / (m ! : ℝ) :=
        abs_iteratedMulVolterraKernel_le_on hk hM0 hkM m ⟨hx, le_rfl⟩
    _ = M * ((M * Real.log x) ^ m / (m ! : ℝ)) := by
        rw [pow_succ', mul_pow]
        ring

/-- Power growth bound $|R_k(x)| \le M x^M$ for $x \ge 1$ when $|k(y)| \le M$ on $[1, x]$. -/
theorem abs_mulVolterraResolvent_le {k : ℝ → ℝ} (hk : Measurable k) {x M : ℝ} (hx : 1 ≤ x)
    (hM0 : 0 ≤ M) (hkM : ∀ y ∈ Set.Icc 1 x, |k y| ≤ M) :
    |mulVolterraResolvent k x| ≤ M * x ^ M := by
  rw [mulVolterraResolvent_of_one_le k hx, ← Real.norm_eq_abs]
  have hsum_norm :
      Summable (fun m : ℕ ↦ ‖(-1 : ℝ) ^ m * iteratedMulVolterraKernel k (m + 1) x‖) :=
    (summable_alternating_iteratedMulVolterraKernel hk hx hM0 hkM).norm
  have hdom : Summable (fun m : ℕ ↦ M * ((M * Real.log x) ^ m / (m ! : ℝ))) :=
    (Real.summable_pow_div_factorial (M * Real.log x)).mul_left M
  have hexp : M * Real.exp (M * Real.log x) = M * x ^ M := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hx), mul_comm (Real.log x) M]
  calc
    ‖∑' m : ℕ, (-1 : ℝ) ^ m * iteratedMulVolterraKernel k (m + 1) x‖
      ≤ ∑' m : ℕ, ‖(-1 : ℝ) ^ m * iteratedMulVolterraKernel k (m + 1) x‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' m : ℕ, M * ((M * Real.log x) ^ m / (m ! : ℝ)) := by
        refine hsum_norm.tsum_le_tsum (fun m ↦ ?_) hdom
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact (abs_iteratedMulVolterraKernel_le_on hk hM0 hkM m ⟨hx, le_rfl⟩).trans_eq
          (by rw [pow_succ', mul_pow]; ring)
    _ = M * ∑' m : ℕ, (M * Real.log x) ^ m / (m ! : ℝ) := tsum_mul_left
    _ = M * Real.exp (M * Real.log x) := by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    _ = M * x ^ M := hexp

/-- Multiplicative Volterra resolvent equation $R_k(x) + (R_k \star k)(x) = k(x)$ for $x \ge 1$
when $k$ is measurable and bounded on $[1, x]$. -/
theorem mulVolterraResolvent_add_conv_eq {k : ℝ → ℝ} (hk : Measurable k) {x M : ℝ} (hx : 1 ≤ x)
    (hM0 : 0 ≤ M) (hkM : ∀ y ∈ Set.Icc 1 x, |k y| ≤ M) :
    mulVolterraResolvent k x + mulVolterraConv (mulVolterraResolvent k) k x = k x := by
  let f : ℕ → ℝ → ℝ := fun m y ↦
    (-1 : ℝ) ^ m * iteratedMulVolterraKernel k (m + 1) (x / y) * k y / y
  have hconv_eq :
      mulVolterraConv (mulVolterraResolvent k) k x = ∫ y in Set.Icc 1 x, ∑' m : ℕ, f m y := by
    rw [mulVolterraConv_apply]
    refine setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
    have hy_pos : 0 < y := zero_lt_one.trans_le hy.1
    have hxy1 : 1 ≤ x / y := (one_le_div hy_pos).mpr hy.2
    rw [mulVolterraResolvent_of_one_le k hxy1, ← tsum_mul_right, ← tsum_div_const]
  have hf_meas : ∀ m : ℕ, AEStronglyMeasurable (f m) (volume.restrict (Set.Icc 1 x)) := fun m ↦
    (((measurable_const.mul
      ((measurable_iteratedMulVolterraKernel hk (m + 1)).comp
        (measurable_const.div measurable_id))).mul hk).div measurable_id).aestronglyMeasurable
  have hf_bound : ∀ m : ℕ, ∀ y ∈ Set.Icc 1 x,
      ‖f m y‖ ≤ M ^ 2 * ((M * Real.log x) ^ m / (m ! : ℝ)) := by
    intro m y hy
    have hy_pos : 0 < y := zero_lt_one.trans_le hy.1
    have hxy : x / y ∈ Set.Icc 1 x :=
      ⟨(one_le_div hy_pos).mpr hy.2, div_le_self (zero_le_one.trans hx) hy.1⟩
    have hlog_le : Real.log (x / y) ≤ Real.log x :=
      Real.log_le_log (zero_lt_one.trans_le hxy.1) hxy.2
    have hlog_nonneg : 0 ≤ Real.log (x / y) := Real.log_nonneg hxy.1
    have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
    have h1 := abs_iteratedMulVolterraKernel_le_on hk hM0 hkM m hxy
    have h1' : |iteratedMulVolterraKernel k (m + 1) (x / y)| ≤
        M ^ (m + 1) * (Real.log x) ^ m / (m ! : ℝ) :=
      h1.trans (by gcongr)
    have h2 := hkM y hy
    rw [Real.norm_eq_abs]
    dsimp only [f]
    rw [abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hy_pos]
    calc
      |iteratedMulVolterraKernel k (m + 1) (x / y)| * |k y| / y
        ≤ ((M ^ (m + 1) * (Real.log x) ^ m / (m ! : ℝ)) * M) / 1 := by
          have hcoef : 0 ≤ M ^ (m + 1) * (Real.log x) ^ m / (m ! : ℝ) :=
            div_nonneg (mul_nonneg (pow_nonneg hM0 _) (pow_nonneg hlogx _)) (Nat.cast_nonneg _)
          have hprod : |iteratedMulVolterraKernel k (m + 1) (x / y)| * |k y| ≤
              (M ^ (m + 1) * (Real.log x) ^ m / (m ! : ℝ)) * M :=
            mul_le_mul h1' h2 (abs_nonneg _) hcoef
          exact div_le_div₀ (mul_nonneg hcoef hM0) hprod zero_lt_one hy.1
      _ = M ^ 2 * ((M * Real.log x) ^ m / (m ! : ℝ)) := by
          rw [div_one, pow_succ', mul_pow]
          ring
  have htsum_lint : (∑' m : ℕ, ∫⁻ y in Set.Icc 1 x, ‖f m y‖ₑ) ≠ ⊤ := by
    let c : ℕ → ℝ := fun m ↦ (M ^ 2 * ((M * Real.log x) ^ m / (m ! : ℝ))) * (x - 1)
    have hc_nonneg : ∀ m, 0 ≤ c m := fun m ↦ by
      dsimp only [c]
      have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
      have hx10 : 0 ≤ x - 1 := sub_nonneg.mpr hx
      positivity
    have hc_sum : Summable c :=
      (((Real.summable_pow_div_factorial (M * Real.log x)).mul_left (M ^ 2)).mul_right (x - 1))
    have hle : ∀ m : ℕ, (∫⁻ y in Set.Icc 1 x, ‖f m y‖ₑ) ≤ ENNReal.ofReal (c m) := fun m ↦ by
      calc
        (∫⁻ y in Set.Icc 1 x, ‖f m y‖ₑ)
          ≤ ∫⁻ _y in Set.Icc 1 x,
              ENNReal.ofReal (M ^ 2 * ((M * Real.log x) ^ m / (m ! : ℝ))) := by
            refine setLIntegral_mono' measurableSet_Icc fun y hy ↦ ?_
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hf_bound m y hy)
        _ = ENNReal.ofReal (M ^ 2 * ((M * Real.log x) ^ m / (m ! : ℝ))) *
              volume (Set.Icc (1 : ℝ) x) := setLIntegral_const _ _
        _ = ENNReal.ofReal (c m) := by
            rw [Real.volume_Icc, ← ENNReal.ofReal_mul]
            exact mul_nonneg (sq_nonneg M)
              (div_nonneg (pow_nonneg (mul_nonneg hM0 (Real.log_nonneg hx)) m)
                (Nat.cast_nonneg _))
    have htop : (∑' m : ℕ, ∫⁻ y in Set.Icc 1 x, ‖f m y‖ₑ) ≤ ∑' m : ℕ, ENNReal.ofReal (c m) :=
      tsum_le_tsum hle
    have hfin : (∑' m : ℕ, ENNReal.ofReal (c m)) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hc_nonneg hc_sum]
      exact ENNReal.ofReal_lt_top
    exact (lt_of_le_of_lt htop hfin).ne
  rw [hconv_eq, MeasureTheory.integral_tsum hf_meas htsum_lint]
  have hterm : ∀ m : ℕ, (∫ y in Set.Icc 1 x, f m y) =
      (-1 : ℝ) ^ m * iteratedMulVolterraKernel k (m + 2) x := fun m ↦ by
    rw [iteratedMulVolterraKernel_succ_succ, mulVolterraConv_apply, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
    dsimp only [f]
    ring
  simp_rw [hterm]
  have hsum_R := summable_alternating_iteratedMulVolterraKernel hk hx hM0 hkM
  rw [mulVolterraResolvent_of_one_le k hx, hsum_R.tsum_eq_zero_add,
    iteratedMulVolterraKernel_one_of_one_le k hx]
  have htail :
      (∑' m : ℕ, (-1 : ℝ) ^ (m + 1) * iteratedMulVolterraKernel k (m + 2) x) =
        -∑' m : ℕ, (-1 : ℝ) ^ m * iteratedMulVolterraKernel k (m + 2) x := by
    rw [← tsum_neg]
    refine tsum_congr fun m ↦ by rw [pow_succ]; ring
  rw [pow_zero, one_mul, htail]
  ring

private lemma homogeneous_mulVolterra_zero {D k : ℝ → ℝ} {X B M : ℝ} (hM0 : 0 ≤ M)
    (hDB : ∀ y ∈ Set.Icc 1 X, |D y| ≤ B) (hkM : ∀ y ∈ Set.Icc 1 X, |k y| ≤ M)
    (hhom : ∀ y ∈ Set.Icc 1 X, D y = -mulVolterraConv D k y) :
    ∀ x ∈ Set.Icc 1 X, D x = 0 := by
  have hiter : ∀ (m : ℕ) {x : ℝ}, x ∈ Set.Icc 1 X →
      |D x| ≤ B * (M ^ m * (Real.log x) ^ m / (m ! : ℝ)) := by
    intro m
    induction m with
    | zero =>
      intro x hx
      simpa using hDB x hx
    | succ m ih =>
      intro x hx
      rw [hhom x hx, abs_neg, mulVolterraConv_eq_halfLineConv_log _ _ hx.1]
      set s := Real.log x
      have hs0 : 0 ≤ s := Real.log_nonneg hx.1
      have hexp_mem : ∀ t ∈ Set.Icc 0 s, Real.exp t ∈ Set.Icc 1 X := fun t ht ↦ by
        have hx_pos : 0 < x := zero_lt_one.trans_le hx.1
        exact ⟨Real.one_le_exp ht.1,
          (Real.exp_le_exp.mpr ht.2).trans (by rw [Real.exp_log hx_pos]; exact hx.2)⟩
      rw [halfLineConv_comm, halfLineConv_eq_intervalIntegral _ _ hs0, ← Real.norm_eq_abs]
      have hint_rhs :
          IntervalIntegrable (fun t ↦ (B * M ^ (m + 1)) * ((s - t) ^ m / (m ! : ℝ))) volume 0 s :=
        Continuous.intervalIntegrable (by continuity) 0 s
      refine (intervalIntegral.norm_integral_le_of_norm_le hs0
        (Eventually.of_forall fun t ht ↦ ?_) hint_rhs).trans_eq ?_
      · have ht_icc : t ∈ Set.Icc 0 s := ⟨ht.1.le, ht.2⟩
        have hst_icc : s - t ∈ Set.Icc 0 s := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have h1 := ih (hexp_mem (s - t) hst_icc)
        rw [Real.log_exp] at h1
        have h2 := hkM _ (hexp_mem t ht_icc)
        dsimp only [Function.comp_apply]
        rw [Real.norm_eq_abs, abs_mul]
        calc
          |k (Real.exp t)| * |D (Real.exp (s - t))|
            ≤ M * (B * (M ^ m * (s - t) ^ m / (m ! : ℝ))) :=
              mul_le_mul h2 h1 (abs_nonneg _) hM0
          _ = (B * M ^ (m + 1)) * ((s - t) ^ m / (m ! : ℝ)) := by rw [pow_succ]; ring
      · rw [intervalIntegral.integral_const_mul, integral_sub_pow_div_factorial s m]
        ring
  intro x hx
  have htend :
      Tendsto (fun m : ℕ ↦ B * ((M * Real.log x) ^ m / (m ! : ℝ))) atTop (nhds 0) := by
    simpa [mul_zero] using
      (Real.summable_pow_div_factorial (M * Real.log x)).tendsto_atTop_zero.const_mul B
  have hle : ∀ m : ℕ, |D x| ≤ B * ((M * Real.log x) ^ m / (m ! : ℝ)) := fun m ↦
    (hiter m hx).trans_eq (by rw [mul_pow])
  have habs_le : |D x| ≤ 0 := ge_of_tendsto' htend hle
  exact abs_nonpos_iff.mp habs_le

/-- Locally bounded uniqueness of the multiplicative Volterra resolvent on $[1, X]$. -/
theorem eq_mulVolterraResolvent_of_add_conv_eq {k R' : ℝ → ℝ} {X M B : ℝ}
    (hk : Measurable k) (hR' : Measurable R') (hM0 : 0 ≤ M)
    (hkM : ∀ y ∈ Set.Icc 1 X, |k y| ≤ M) (hR'B : ∀ y ∈ Set.Icc 1 X, |R' y| ≤ B)
    (heq : ∀ y ∈ Set.Icc 1 X, R' y + mulVolterraConv R' k y = k y) :
    ∀ x ∈ Set.Icc 1 X, R' x = mulVolterraResolvent k x := by
  let D : ℝ → ℝ := R' - mulVolterraResolvent k
  have hR_bdd : ∀ y ∈ Set.Icc 1 X, |mulVolterraResolvent k y| ≤ M * X ^ M := fun y hy ↦ by
    have h1 := abs_mulVolterraResolvent_le hk hy.1 hM0 fun z hz ↦ hkM z ⟨hz.1, hz.2.trans hy.2⟩
    refine h1.trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (zero_le_one.trans hy.1) hy.2 hM0) hM0
  have hD_bdd : ∀ y ∈ Set.Icc 1 X, |D y| ≤ B + M * X ^ M := fun y hy ↦ by
    dsimp only [D, Pi.sub_apply]
    exact (abs_sub _ _).trans (add_le_add (hR'B y hy) (hR_bdd y hy))
  have hD_hom : ∀ y ∈ Set.Icc 1 X, D y = -mulVolterraConv D k y := by
    intro y hy
    have h1 := heq y hy
    have h2 := mulVolterraResolvent_add_conv_eq hk hy.1 hM0 fun z hz ↦
      hkM z ⟨hz.1, hz.2.trans hy.2⟩
    have hsub : mulVolterraConv D k y =
        mulVolterraConv R' k y - mulVolterraConv (mulVolterraResolvent k) k y :=
      mulVolterraConv_sub_left hy.1 hR' (measurable_mulVolterraResolvent hk) hk
        (fun z hz ↦ hR'B z ⟨hz.1, hz.2.trans hy.2⟩)
        (fun z hz ↦ hR_bdd z ⟨hz.1, hz.2.trans hy.2⟩)
        (fun z hz ↦ hkM z ⟨hz.1, hz.2.trans hy.2⟩)
    dsimp only [D, Pi.sub_apply]
    linarith
  have hzero := homogeneous_mulVolterra_zero hM0 hD_bdd hkM hD_hom
  intro x hx
  exact sub_eq_zero.mp (hzero x hx)

/-- Exact second-kind Volterra inversion on $[1, X]$: if $u, k$ are measurable and bounded on
$[1, X]$ and $g(y) = u(y) + (u \star k)(y)$ on $[1, X]$, then
$u(x) = g(x) - (g \star R_k)(x)$ for every $x \in [1, X]$. -/
theorem eq_sub_mulVolterraConv_resolvent {u g k : ℝ → ℝ} {X Bu M : ℝ}
    (hu : Measurable u) (hk : Measurable k) (hBu0 : 0 ≤ Bu) (hM0 : 0 ≤ M)
    (huB : ∀ y ∈ Set.Icc 1 X, |u y| ≤ Bu) (hkM : ∀ y ∈ Set.Icc 1 X, |k y| ≤ M)
    (hg_eq : ∀ y ∈ Set.Icc 1 X, g y = u y + mulVolterraConv u k y)
    {x : ℝ} (hx : x ∈ Set.Icc 1 X) :
    u x = g x - mulVolterraConv g (mulVolterraResolvent k) x := by
  have hR_meas : Measurable (mulVolterraResolvent k) := measurable_mulVolterraResolvent hk
  have hR_bdd : ∀ y ∈ Set.Icc 1 X, |mulVolterraResolvent k y| ≤ M * X ^ M := fun y hy ↦
    (abs_mulVolterraResolvent_le hk hy.1 hM0 fun z hz ↦ hkM z ⟨hz.1, hz.2.trans hy.2⟩).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (zero_le_one.trans hy.1) hy.2 hM0) hM0)
  have huk_bdd : ∀ y ∈ Set.Icc 1 X, |mulVolterraConv u k y| ≤ Bu * M * (X - 1) := by
    intro y hy
    rw [mulVolterraConv_eq_intervalIntegral u k hy.1, ← Real.norm_eq_abs]
    have hint_rhs : IntervalIntegrable (fun _ : ℝ ↦ Bu * M) volume 1 y :=
      intervalIntegrable_const
    refine (intervalIntegral.norm_integral_le_of_norm_le hy.1
      (Eventually.of_forall fun z hz ↦ ?_) hint_rhs).trans ?_
    · have hz_pos : 0 < z := zero_lt_one.trans hz.1
      have hyz : y / z ∈ Set.Icc 1 X :=
        ⟨(one_le_div hz_pos).mpr hz.2,
          (div_le_self (zero_le_one.trans hy.1) hz.1.le).trans hy.2⟩
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hz_pos]
      calc
        |u (y / z)| * |k z| / z ≤ (Bu * M) / 1 :=
          div_le_div₀ (by positivity)
            (mul_le_mul (huB _ hyz) (hkM z ⟨hz.1.le, hz.2.trans hy.2⟩) (abs_nonneg _) hBu0)
            zero_lt_one hz.1.le
        _ = Bu * M := div_one _
    · rw [intervalIntegral.integral_const, smul_eq_mul]
      have : y - 1 ≤ X - 1 := by linarith [hy.2]
      nlinarith [mul_nonneg hBu0 hM0]
  have hconv_g :
      mulVolterraConv g (mulVolterraResolvent k) x =
        mulVolterraConv (u + mulVolterraConv u k) (mulVolterraResolvent k) x :=
    mulVolterraConv_congr_Icc (fun y hy ↦ hg_eq y hy) (fun _ _ ↦ rfl) hx.2
  have hadd :
      mulVolterraConv (u + mulVolterraConv u k) (mulVolterraResolvent k) x =
        mulVolterraConv u (mulVolterraResolvent k) x +
          mulVolterraConv (mulVolterraConv u k) (mulVolterraResolvent k) x :=
    mulVolterraConv_add_left hx.1 hu (measurable_mulVolterraConv hu hk) hR_meas
      (fun y hy ↦ huB y ⟨hy.1, hy.2.trans hx.2⟩)
      (fun y hy ↦ huk_bdd y ⟨hy.1, hy.2.trans hx.2⟩)
      (fun y hy ↦ hR_bdd y ⟨hy.1, hy.2.trans hx.2⟩)
  have hassoc :
      mulVolterraConv (mulVolterraConv u k) (mulVolterraResolvent k) x =
        mulVolterraConv u (mulVolterraConv k (mulVolterraResolvent k)) x :=
    mulVolterraConv_assoc hu hk hR_meas huB hkM hR_bdd hx.2
  have hkR_bdd : ∀ y ∈ Set.Icc 1 x, |mulVolterraConv k (mulVolterraResolvent k) y| ≤
      M + M * X ^ M := by
    intro y hy
    rw [mulVolterraConv_comm]
    have hres := mulVolterraResolvent_add_conv_eq hk hy.1 hM0 fun z hz ↦
      hkM z ⟨hz.1, hz.2.trans (hy.2.trans hx.2)⟩
    have heq_conv : mulVolterraConv (mulVolterraResolvent k) k y =
        k y - mulVolterraResolvent k y := by linarith
    rw [heq_conv]
    exact (abs_sub _ _).trans (add_le_add (hkM y ⟨hy.1, hy.2.trans hx.2⟩)
      (hR_bdd y ⟨hy.1, hy.2.trans hx.2⟩))
  have hcomb :
      mulVolterraConv u (mulVolterraResolvent k) x +
          mulVolterraConv u (mulVolterraConv k (mulVolterraResolvent k)) x =
        mulVolterraConv u k x := by
    rw [mulVolterraConv_comm u (mulVolterraResolvent k),
      mulVolterraConv_comm u (mulVolterraConv k (mulVolterraResolvent k)),
      ← mulVolterraConv_add_left hx.1 hR_meas (measurable_mulVolterraConv hk hR_meas) hu
        (fun y hy ↦ hR_bdd y ⟨hy.1, hy.2.trans hx.2⟩) hkR_bdd
        (fun y hy ↦ huB y ⟨hy.1, hy.2.trans hx.2⟩)]
    rw [mulVolterraConv_congr_Icc (X := x) (v₂ := u) ?_ (fun _ _ ↦ rfl) le_rfl,
      mulVolterraConv_comm]
    intro y hy
    rw [Pi.add_apply, mulVolterraConv_comm k (mulVolterraResolvent k)]
    exact mulVolterraResolvent_add_conv_eq hk hy.1 hM0 fun z hz ↦
      hkM z ⟨hz.1, hz.2.trans (hy.2.trans hx.2)⟩
  rw [hconv_g, hadd, hassoc, hcomb, hg_eq x hx]
  ring

/-- Closed-form benchmark witness: for the reciprocal kernel $k(y) = y^{-1}$, the multiplicative
Volterra resolvent is $R_k(x) = x^{-2}$ for all $x \ge 1$. -/
theorem mulVolterraResolvent_inv {x : ℝ} (hx : 1 ≤ x) :
    mulVolterraResolvent (fun y : ℝ ↦ y⁻¹) x = (x ^ 2)⁻¹ := by
  symm
  refine eq_mulVolterraResolvent_of_add_conv_eq (B := 1) (R' := fun y : ℝ ↦ (y ^ 2)⁻¹)
    measurable_inv ((continuous_pow 2).measurable.inv) zero_le_one ?_ ?_ ?_ x ⟨hx, le_rfl⟩
  · intro y hy
    rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le hy.1))]
    exact inv_le_one_of_one_le₀ hy.1
  · intro y hy
    have hy2 : 1 ≤ y ^ 2 := by nlinarith [hy.1]
    rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le hy2))]
    exact inv_le_one_of_one_le₀ hy2
  · intro y hy
    have hy_pos : 0 < y := zero_lt_one.trans_le hy.1
    rw [mulVolterraConv_eq_intervalIntegral _ _ hy.1]
    have hcongr :
        (∫ z in (1 : ℝ)..y, (((y / z) ^ 2)⁻¹ * z⁻¹) / z) = ∫ _z in (1 : ℝ)..y, (y ^ 2)⁻¹ := by
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      have hz1 : 1 ≤ z := (Set.uIcc_of_le hy.1 ▸ hz).1
      have hz_ne : z ≠ 0 := (zero_lt_one.trans_le hz1).ne'
      have hy_ne : y ≠ 0 := hy_pos.ne'
      field_simp [hz_ne, hy_ne]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    have hy_ne : y ≠ 0 := hy_pos.ne'
    field_simp [hy_ne]
    ring

end MulResolvent

end MeasureTheory

