/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import PaperLib.Analysis.DoublePhase.PowerFunctional
import PaperLib.Analysis.DoublePhase.WeakDirectMethod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Carathéodory Superposition Operators and Subcritical $C^1$ Nemytskii Potentials

Under standard Lean axioms, this module develops the $\mu$-Carathéodory superposition and
Stampacchia/piecewise truncation calculus on arbitrary measure spaces, Riemann-sum Carathéodory
preservation and $L^r$ growth bounds for primitives $F(x, t) = \int_0^t f(x, s)\,ds$, and the $C^1$
Fréchet smoothness, sequential weak continuity, and Palais--Smale / $(S_+)$-testing decay of
subcritical Nemytskii potentials on $L^r(\mu)$ ($1 < r < \infty$) and along compact embeddings.

## Main declarations

* `DoublePhase.IsCaratheodory`, `DoublePhase.IsCaratheodory.aestronglyMeasurable_comp`,
  `DoublePhase.IsCaratheodory.comp_min_threshold`, `DoublePhase.IsCaratheodory.comp_max_threshold`,
  `DoublePhase.IsCaratheodory.piecewise_le`, `DoublePhase.isCaratheodory_rpow_signed`
* `DoublePhase.caratheodoryPrimitive`, `DoublePhase.IsCaratheodory.caratheodoryPrimitive`,
  `DoublePhase.abs_caratheodoryPrimitive_le`, `DoublePhase.integrable_caratheodoryPrimitive_lp`,
  `DoublePhase.integrable_caratheodory_mul_lp`, `DoublePhase.abs_integral_caratheodory_mul_lp_le`
* `DoublePhase.nemytskiiPotential`, `DoublePhase.nemytskiiDeriv`,
  `DoublePhase.hasFDerivAt_nemytskiiPotential`, `DoublePhase.contDiff_nemytskiiPotential`,
  `DoublePhase.contDiff_nemytskiiPotential_comp`,
  `DoublePhase.fderiv_nemytskiiPotential_comp_apply`,
  `DoublePhase.tendsto_nemytskiiPotential_comp_of_tendsto_toWeakSpace`,
  `DoublePhase.tendsto_integral_caratheodory_sub_of_tendsto_toWeakSpace`,
  `DoublePhase.modelSignedPower`, `DoublePhase.nemytskiiPotential_modelSignedPower_const_one`
-/
public section
noncomputable section
open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace DoublePhase

/-! ### Part 1: Internal scalar $L^r$ Hölder helpers -/

private lemma add_rpow_le_two_rpow {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) :
    (a + b) ^ s ≤ 2 ^ s * (a ^ s + b ^ s) := by
  have h := ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow (.ofReal a) (.ofReal b) hs
  rw [← ENNReal.ofReal_add ha hb, ENNReal.ofReal_rpow_of_nonneg (add_nonneg ha hb) hs,
    ENNReal.ofReal_rpow_of_nonneg ha hs, ENNReal.ofReal_rpow_of_nonneg hb hs,
    ← ENNReal.ofReal_add (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs,
    ← ENNReal.ofReal_mul (by positivity)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

private lemma integral_norm_rpow_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)] (v : Lp ℝ (ENNReal.ofReal r) μ) :
    ∫ x, ‖(v : α → ℝ) x‖ ^ r ∂μ = ‖v‖ ^ r ∧
      (∫ x, ‖(v : α → ℝ) x‖ ^ r ∂μ) ^ (1 / r) = ‖v‖ := by
  have hr0 : 0 < r := zero_lt_one.trans_le (ENNReal.one_le_ofReal.mp Fact.out)
  have h1 : ∫ x, ‖(v : α → ℝ) x‖ ^ r ∂μ = ‖v‖ ^ r := by
    have h := lpNormRpowFunctional_eq_norm_rpow ℝ μ r v
    rw [lpNormRpowFunctional_apply] at h; exact mul_left_cancel₀ (one_div_ne_zero hr0.ne') h
  refine ⟨h1, ?_⟩
  rw [h1, ← Real.rpow_mul (norm_nonneg v), mul_one_div_cancel hr0.ne', Real.rpow_one]

private lemma integrable_abs_rpow_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)] (v : Lp ℝ (ENNReal.ofReal r) μ) :
    Integrable (fun x ↦ |(v : α → ℝ) x| ^ r) μ := by
  have hr0 : 0 < r := zero_lt_one.trans_le (ENNReal.one_le_ofReal.mp Fact.out)
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr0.le] using
    (Lp.memLp v).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top

private lemma integrable_and_le_of_holder {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {r : ℝ} (hr : 1 < r) {g v : α → ℝ}
    (hg_meas : AEStronglyMeasurable g μ)
    (hg_int : Integrable (fun x ↦ ‖g x‖ ^ (r / (r - 1))) μ)
    (hv : MemLp v (ENNReal.ofReal r) μ) :
    Integrable (fun x ↦ ‖g x‖ * ‖v x‖) μ ∧
      ∫ x, ‖g x‖ * ‖v x‖ ∂μ ≤
        (∫ x, ‖g x‖ ^ (r / (r - 1)) ∂μ) ^ ((r - 1) / r) * (∫ x, ‖v x‖ ^ r ∂μ) ^ (1 / r) := by
  set q : ℝ := r / (r - 1)
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hq_pos : 0 < q := div_pos (zero_lt_one.trans hr) hr1
  have hconj : q.HolderConjugate r := Real.holderConjugate_iff.mpr
    ⟨(one_lt_div hr1).mpr (by linarith), by dsimp [q]; field_simp; ring⟩
  have hg_mem : MemLp g (ENNReal.ofReal q) μ := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top hg_meas,
      ENNReal.toReal_ofReal hq_pos.le]
    refine (lintegral_congr fun x ↦ ?_).trans_lt hg_int.hasFiniteIntegral
    rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
  have : (ENNReal.ofReal q).HolderTriple (ENNReal.ofReal r) 1 := hconj.ennrealOfReal
  refine ⟨hg_mem.norm.integrable_mul hv.norm, ?_⟩
  have h1q : 1 / q = (r - 1) / r := by dsimp [q]; field_simp
  simpa only [h1q, Real.norm_of_nonneg (norm_nonneg _)] using
    integral_mul_norm_le_Lp_mul_Lq hconj hg_mem.norm hv.norm

/-! ### Part 2: $\mu$-Carathéodory integrands, truncation closure, and primitives -/

section Caratheodory
variable {α : Type*} [MeasurableSpace α]

/-- A real integrand $f : \alpha \to \mathbb{R} \to \mathbb{R}$ is $\mu$-Carathéodory if
$x \mapsto f(x, t)$ is $\mu$-a.e. strongly measurable for every $t \in \mathbb{R}$ and
$t \mapsto f(x, t)$ is continuous on $\mathbb{R}$ for $\mu$-a.e. $x$. -/
def IsCaratheodory (μ : Measure α) (f : α → ℝ → ℝ) : Prop :=
  (∀ t : ℝ, AEStronglyMeasurable (fun x ↦ f x t) μ) ∧ (∀ᵐ x ∂μ, Continuous (f x))

theorem isCaratheodory_def (μ : Measure α) (f : α → ℝ → ℝ) :
    IsCaratheodory μ f =
      ((∀ t : ℝ, AEStronglyMeasurable (fun x ↦ f x t) μ) ∧ (∀ᵐ x ∂μ, Continuous (f x))) := by rfl

section Closure
variable {μ : Measure α} {f g : α → ℝ → ℝ}

theorem isCaratheodory_iff :
    IsCaratheodory μ f ↔
      (∀ t : ℝ, AEStronglyMeasurable (fun x ↦ f x t) μ) ∧ (∀ᵐ x ∂μ, Continuous (f x)) := by rfl

/-- Invariance of $\mu$-Carathéodory integrands under $\mu$-a.e. uniform identity in $t$. -/
theorem IsCaratheodory.congr_ae (hf : IsCaratheodory μ f)
    (heq : ∀ᵐ x ∂μ, ∀ t : ℝ, f x t = g x t) : IsCaratheodory μ g :=
  ⟨fun t ↦ (hf.1 t).congr (heq.mono fun _ hx ↦ hx t),
   hf.2.and heq |>.mono fun _ ⟨hc, hx⟩ ↦ hc.congr hx⟩

/-- Superposition measurability of $x \mapsto f(x, u(x))$ for $\mu$-Carathéodory $f$. -/
theorem IsCaratheodory.aestronglyMeasurable_comp (hf : IsCaratheodory μ f) {u : α → ℝ}
    (hu : AEStronglyMeasurable u μ) : AEStronglyMeasurable (fun x ↦ f x (u x)) μ := by
  let sSeq : ℕ → SimpleFunc α ℝ := hu.stronglyMeasurable_mk.approx
  have hs_meas : ∀ n, AEStronglyMeasurable (fun x ↦ f x (sSeq n x)) μ := fun n ↦ by
    have hsum : (fun x ↦ f x (sSeq n x)) =
        fun x ↦ ∑ r ∈ (sSeq n).range, ((sSeq n) ⁻¹' {r}).indicator (fun y ↦ f y r) x := by
      ext x; rw [Finset.sum_eq_single (sSeq n x)]; · simp
      · exact fun r _ hr_ne ↦ indicator_of_notMem (by simpa [eq_comm] using hr_ne) _
      · exact fun hnot ↦ False.elim (hnot ((sSeq n).mem_range_self x))
    rw [hsum]; exact Finset.aestronglyMeasurable_fun_sum _ fun r _ ↦
      (hf.1 r).indicator ((sSeq n).measurableSet_fiber r)
  refine aestronglyMeasurable_of_tendsto_ae atTop hs_meas ?_
  filter_upwards [hf.2, hu.ae_eq_mk] with x hcont hmk
  exact (hcont.tendsto (u x)).comp (hmk ▸ hu.stronglyMeasurable_mk.tendsto_approx x)

/-- Pointwise sum of two $\mu$-Carathéodory integrands is $\mu$-Carathéodory. -/
theorem IsCaratheodory.add (hf : IsCaratheodory μ f) (hg : IsCaratheodory μ g) :
    IsCaratheodory μ (fun x t ↦ f x t + g x t) :=
  ⟨fun t ↦ (hf.1 t).add (hg.1 t), hf.2.and hg.2 |>.mono fun _ ⟨h1, h2⟩ ↦ h1.add h2⟩

/-- Pointwise negation of a $\mu$-Carathéodory integrand is $\mu$-Carathéodory. -/
theorem IsCaratheodory.neg (hf : IsCaratheodory μ f) : IsCaratheodory μ (fun x t ↦ -f x t) :=
  ⟨fun t ↦ (hf.1 t).neg, hf.2.mono fun _ h ↦ h.neg⟩

/-- Pointwise difference of two $\mu$-Carathéodory integrands is $\mu$-Carathéodory. -/
theorem IsCaratheodory.sub (hf : IsCaratheodory μ f) (hg : IsCaratheodory μ g) :
    IsCaratheodory μ (fun x t ↦ f x t - g x t) :=
  ⟨fun t ↦ (hf.1 t).sub (hg.1 t), hf.2.and hg.2 |>.mono fun _ ⟨h1, h2⟩ ↦ h1.sub h2⟩

/-- Left scalar multiplication of a $\mu$-Carathéodory integrand by a real constant. -/
theorem IsCaratheodory.const_mul (hf : IsCaratheodory μ f) (c : ℝ) :
    IsCaratheodory μ (fun x t ↦ c * f x t) :=
  ⟨fun t ↦ (hf.1 t).const_mul c, hf.2.mono fun _ h ↦ continuous_const.mul h⟩

/-- Multiplication of a $\mu$-Carathéodory integrand by an a.e. strongly measurable weight. -/
theorem IsCaratheodory.mul_weight {w : α → ℝ} (hw : AEStronglyMeasurable w μ)
    (hf : IsCaratheodory μ f) : IsCaratheodory μ (fun x t ↦ w x * f x t) :=
  ⟨fun t ↦ hw.mul (hf.1 t), hf.2.mono fun _ h ↦ continuous_const.mul h⟩

/-- Right composition of a $\mu$-Carathéodory integrand with a continuous state map. -/
theorem IsCaratheodory.comp_continuous (hf : IsCaratheodory μ f) {h : ℝ → ℝ} (hh : Continuous h) :
    IsCaratheodory μ (fun x t ↦ f x (h t)) :=
  ⟨fun t ↦ hf.1 (h t), hf.2.mono fun _ hx ↦ hx.comp hh⟩

/-- Composition $(x, t) \mapsto f(x, g(x, t))$ of two $\mu$-Carathéodory integrands. -/
theorem IsCaratheodory.comp (hf : IsCaratheodory μ f) (hg : IsCaratheodory μ g) :
    IsCaratheodory μ (fun x t ↦ f x (g x t)) :=
  ⟨fun t ↦ hf.aestronglyMeasurable_comp (hg.1 t),
   hf.2.and hg.2 |>.mono fun _ ⟨h1, h2⟩ ↦ h1.comp h2⟩

/-- Pointwise minimum of two $\mu$-Carathéodory integrands is $\mu$-Carathéodory. -/
theorem IsCaratheodory.inf (hf : IsCaratheodory μ f) (hg : IsCaratheodory μ g) :
    IsCaratheodory μ (fun x t ↦ min (f x t) (g x t)) :=
  ⟨fun t ↦ continuous_min.comp_aestronglyMeasurable ((hf.1 t).prodMk (hg.1 t)),
   hf.2.and hg.2 |>.mono fun _ ⟨h1, h2⟩ ↦ h1.min h2⟩

/-- Pointwise maximum of two $\mu$-Carathéodory integrands is $\mu$-Carathéodory. -/
theorem IsCaratheodory.sup (hf : IsCaratheodory μ f) (hg : IsCaratheodory μ g) :
    IsCaratheodory μ (fun x t ↦ max (f x t) (g x t)) :=
  ⟨fun t ↦ continuous_max.comp_aestronglyMeasurable ((hf.1 t).prodMk (hg.1 t)),
   hf.2.and hg.2 |>.mono fun _ ⟨h1, h2⟩ ↦ h1.max h2⟩

/-- Upper Stampacchia truncation $(x, t) \mapsto f(x, \min(t, u_0(x)))$ at threshold $u_0$. -/
theorem IsCaratheodory.comp_min_threshold (hf : IsCaratheodory μ f) {u₀ : α → ℝ}
    (hu₀ : AEStronglyMeasurable u₀ μ) : IsCaratheodory μ (fun x t ↦ f x (min t (u₀ x))) :=
  hf.comp <| IsCaratheodory.inf
    ⟨fun _ ↦ aestronglyMeasurable_const, Eventually.of_forall fun _ ↦ continuous_id⟩
    ⟨fun _ ↦ hu₀, Eventually.of_forall fun _ ↦ continuous_const⟩

/-- Lower Stampacchia truncation $(x, t) \mapsto f(x, \max(t, u_0(x)))$ at threshold $u_0$. -/
theorem IsCaratheodory.comp_max_threshold (hf : IsCaratheodory μ f) {u₀ : α → ℝ}
    (hu₀ : AEStronglyMeasurable u₀ μ) : IsCaratheodory μ (fun x t ↦ f x (max t (u₀ x))) :=
  hf.comp <| IsCaratheodory.sup
    ⟨fun _ ↦ aestronglyMeasurable_const, Eventually.of_forall fun _ ↦ continuous_id⟩
    ⟨fun _ ↦ hu₀, Eventually.of_forall fun _ ↦ continuous_const⟩

/-- Continuous piecewise pasting of two $\mu$-Carathéodory integrands across an a.e. strongly
measurable threshold $u_0 : \alpha \to \mathbb{R}$ where $f(x, u_0(x)) = g(x, u_0(x))$ $\mu$-a.e. -/
theorem IsCaratheodory.piecewise_le (hf : IsCaratheodory μ f) (hg : IsCaratheodory μ g)
    {u₀ : α → ℝ} (hu₀ : AEStronglyMeasurable u₀ μ) (hmatch : ∀ᵐ x ∂μ, f x (u₀ x) = g x (u₀ x)) :
    IsCaratheodory μ (fun x t ↦ if t ≤ u₀ x then f x t else g x t) := by
  have hgu₀ : IsCaratheodory μ (fun x _ ↦ g x (u₀ x)) :=
    ⟨fun _ ↦ hg.aestronglyMeasurable_comp hu₀, Eventually.of_forall fun _ ↦ continuous_const⟩
  refine (((hf.comp_min_threshold hu₀).add (hg.comp_max_threshold hu₀)).sub hgu₀).congr_ae
    (hmatch.mono fun x hx t ↦ ?_)
  by_cases hle : t ≤ u₀ x
  · simp [hle]
  · have hge : u₀ x ≤ t := le_of_not_ge hle; simp [hle, min_eq_right hge, max_eq_left hge, hx]

/-- Weighted signed-power nonlinearity $(x, t) \mapsto w(x) |t|^{r - 2} t$ is $\mu$-Carathéodory. -/
theorem isCaratheodory_rpow_signed {w : α → ℝ} (hw : AEStronglyMeasurable w μ) {r : ℝ}
    (hr : 1 < r) : IsCaratheodory μ (fun x t ↦ w x * |t| ^ (r - 2) * t) := by
  have hcont_pow : Continuous (fun t : ℝ ↦ |t| ^ (r - 2) * t) := by
    simpa only [rpowVec_def, Real.norm_eq_abs, smul_eq_mul] using continuous_rpowVec (E := ℝ) hr
  have hpure : IsCaratheodory μ (fun _ t ↦ |t| ^ (r - 2) * t) :=
    ⟨fun _ ↦ aestronglyMeasurable_const, Eventually.of_forall fun _ ↦ hcont_pow⟩
  exact (hpure.mul_weight hw).congr_ae (Eventually.of_forall fun _ _ ↦ by ring)

end Closure
end Caratheodory

section Primitive

/-- Pointwise Carathéodory primitive $F(x, t) = \int_0^t f(x, s)\,ds$. -/
def caratheodoryPrimitive {α : Type*} (f : α → ℝ → ℝ) (x : α) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, f x s

theorem caratheodoryPrimitive_def {α : Type*} (f : α → ℝ → ℝ) :
    caratheodoryPrimitive f = fun x t ↦ ∫ s in (0 : ℝ)..t, f x s := by rfl

theorem caratheodoryPrimitive_apply {α : Type*} (f : α → ℝ → ℝ) (x : α) (t : ℝ) :
    caratheodoryPrimitive f x t = ∫ s in (0 : ℝ)..t, f x s := by rfl

@[simp, grind =]
theorem caratheodoryPrimitive_zero {α : Type*} (f : α → ℝ → ℝ) (x : α) :
    caratheodoryPrimitive f x 0 = 0 := by simp [caratheodoryPrimitive]

/-- If $s \mapsto f(x, s)$ is odd on $\mathbb{R}$, then $t \mapsto \int_0^t f(x, s)\,ds$ is even. -/
theorem caratheodoryPrimitive_neg_of_odd {α : Type*} {f : α → ℝ → ℝ} {x : α}
    (hodd : ∀ s : ℝ, f x (-s) = -f x s) (t : ℝ) :
    caratheodoryPrimitive f x (-t) = caratheodoryPrimitive f x t := by
  rw [caratheodoryPrimitive_apply, caratheodoryPrimitive_apply]
  have hcomp : ∫ s in (0 : ℝ)..t, f x (-s) = -∫ s in (0 : ℝ)..(-t), f x s := by
    rw [intervalIntegral.integral_comp_neg, neg_zero, intervalIntegral.integral_symm]
  have hneg : ∫ s in (0 : ℝ)..t, f x (-s) = -∫ s in (0 : ℝ)..t, f x s := by
    simp_rw [hodd, intervalIntegral.integral_neg]
  linarith

/-- The primitive $(x, t) \mapsto \int_0^t f(x, s)\,ds$ of any $\mu$-Carathéodory integrand is
again $\mu$-Carathéodory (via Riemann-sum approximation on arbitrary measure spaces). -/
theorem IsCaratheodory.caratheodoryPrimitive {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ → ℝ} (hf : IsCaratheodory μ f) :
    IsCaratheodory μ (DoublePhase.caratheodoryPrimitive f) := by
  refine ⟨fun t ↦ ?_, hf.2.mono fun x hx ↦
    (intervalIntegral.differentiable_integral_of_continuous hx).continuous⟩
  let S : ℕ → α → ℝ := fun n x ↦
    (t / ((n : ℝ) + 1)) * ∑ k ∈ Finset.range (n + 1), f x (((k : ℝ) / ((n : ℝ) + 1)) * t)
  have hS_meas : ∀ n, AEStronglyMeasurable (S n) μ := fun n ↦
    (Finset.aestronglyMeasurable_fun_sum (Finset.range (n + 1)) fun k _ ↦
      hf.1 (((k : ℝ) / ((n : ℝ) + 1)) * t)).const_mul (t / ((n : ℝ) + 1))
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ) hS_meas ?_
  filter_upwards [hf.2] with x hcont
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [S]
  · rw [Metric.tendsto_atTop]; intro ε hε
    have ht_pos : 0 < |t| := abs_pos.mpr ht0
    have huc := (isCompact_uIcc (a := (0 : ℝ)) (b := t)).uniformContinuousOn_of_continuous
      hcont.continuousOn
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * |t|)) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt (|t| / δ)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hstep_lt : |t| / ((n : ℝ) + 1) < δ := by
      have hN_lt : |t| / δ < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast hn.trans n.le_succ)
      rw [div_lt_iff₀ hn_pos]; linarith [(div_lt_iff₀ hδ_pos).mp hN_lt]
    let a : ℕ → ℝ := fun k ↦ ((k : ℝ) / ((n : ℝ) + 1)) * t
    have ha_sub : ∀ k : ℕ, a (k + 1) - a k = t / ((n : ℝ) + 1) := fun k ↦ by
      dsimp [a]; push_cast; ring
    have ha_mem : ∀ j ≤ n + 1, a j ∈ uIcc 0 t := fun j hj ↦ by
      have hj0 : (0 : ℝ) ≤ (j : ℝ) / ((n : ℝ) + 1) := by positivity
      have hj1 : (j : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hj) hn_pos.le
      rcases le_total 0 t with ht_nn | ht_neg
      · rw [uIcc_of_le ht_nn]; exact ⟨mul_nonneg hj0 ht_nn, mul_le_of_le_one_left ht_nn hj1⟩
      · rw [uIcc_of_ge ht_neg]
        exact ⟨by dsimp [a]; nlinarith, mul_nonpos_of_nonneg_of_nonpos hj0 ht_neg⟩
    have hadj : ∫ s in (0 : ℝ)..t, f x s =
        ∑ k ∈ Finset.range (n + 1), ∫ s in a k..a (k + 1), f x s := by
      have ha0 : a 0 = 0 := by simp [a]
      have han : a (n + 1) = t := by dsimp [a]; push_cast; rw [div_self hn_pos.ne', one_mul]
      rw [← ha0, ← han]
      exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦
        hcont.intervalIntegrable _ _).symm
    have hS_eq : S n x = ∑ k ∈ Finset.range (n + 1), ∫ _ in a k..a (k + 1), f x (a k) := by
      dsimp [S]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const, smul_eq_mul, ha_sub k]
    rw [Real.dist_eq, hS_eq, DoublePhase.caratheodoryPrimitive_apply, hadj,
      ← Finset.sum_sub_distrib]
    have hterm_le : ∀ k ∈ Finset.range (n + 1),
        |(∫ _ in a k..a (k + 1), f x (a k)) - ∫ s in a k..a (k + 1), f x s| ≤
          (|t| / ((n : ℝ) + 1)) * (ε / (2 * |t|)) := fun k hk ↦ by
      rw [Finset.mem_range] at hk
      rw [← intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable _ _)]
      have hlen : |a (k + 1) - a k| = |t| / ((n : ℝ) + 1) := by
        rw [ha_sub k, abs_div, abs_of_pos hn_pos]
      have hbound_s : ∀ s ∈ uIoc (a k) (a (k + 1)), |f x (a k) - f x s| ≤ ε / (2 * |t|) := by
        intro s hs
        have hs_mem := uIcc_subset_uIcc (ha_mem k hk.le) (ha_mem (k + 1) hk) (uIoc_subset_uIcc hs)
        have hdist_s : |a k - s| ≤ |a (k + 1) - a k| := by
          rcases le_total (a k) (a (k + 1)) with hle | hge
          · rw [uIoc_of_le hle] at hs
            rw [abs_of_nonpos (by linarith [hs.1]), abs_of_nonneg (by linarith)]; linarith [hs.2]
          · rw [uIoc_of_ge hge] at hs
            rw [abs_of_nonneg (by linarith [hs.2]), abs_of_nonpos (by linarith)]; linarith [hs.1]
        simpa only [Real.dist_eq] using (hδ (a k) (ha_mem k hk.le) s hs_mem
          (by rw [Real.dist_eq]; exact hdist_s.trans_lt (hlen ▸ hstep_lt))).le
      simpa only [Real.norm_eq_abs, hlen, mul_comm (ε / (2 * |t|))] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := a k) (b := a (k + 1))
          (C := ε / (2 * |t|)) (f := fun s ↦ f x (a k) - f x s)
          (fun s hs ↦ by rw [Real.norm_eq_abs]; exact hbound_s s hs)
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_le)).trans_lt ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hhalf : ((n : ℝ) + 1) * (|t| / ((n : ℝ) + 1) * (ε / (2 * |t|))) = ε / 2 := by
      field_simp [hn_pos.ne', ht_pos.ne']
    linarith [half_lt_self hε]

/-- Subcritical primitive bound: if $|f(x, t)| \le c (1 + |t|^{r - 1})$ ($1 < r$), then
$|F(x, t)| \le c (|t| + |t|^r / r)$ for $\mu$-a.e. $x$ and all $t \in \mathbb{R}$. -/
theorem abs_caratheodoryPrimitive_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ → ℝ} {r c : ℝ} (hr : 1 < r) (hf : IsCaratheodory μ f)
    (hgrowth : ∀ᵐ x ∂μ, ∀ t : ℝ, |f x t| ≤ c * (1 + |t| ^ (r - 1))) :
    ∀ᵐ x ∂μ, ∀ t : ℝ, |caratheodoryPrimitive f x t| ≤ c * (|t| + |t| ^ r / r) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  filter_upwards [hf.2, hgrowth] with x _ hgr t
  let g : ℝ → ℝ := fun s ↦ c * (1 + s ^ (r - 1))
  have hg_cont : ∀ b ≥ (0 : ℝ), ContinuousOn g (uIcc 0 b) := fun b hb ↦ by
    rw [uIcc_of_le hb]
    exact continuousOn_const.mul (continuousOn_const.add
      (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ .inr hr1.le))
  have hprim_eq : ∫ s in (0 : ℝ)..|t|, g s = c * (|t| + |t| ^ r / r) := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) |t|,
        HasDerivAt (fun τ : ℝ ↦ c * (τ + τ ^ r / r)) (g s) s := fun s _ ↦ by
      have hd_pow : HasDerivAt (fun τ : ℝ ↦ τ ^ r / r) (s ^ (r - 1)) s := by
        have := (Real.hasDerivAt_rpow_const (p := r) (x := s) (.inr hr.le)).div_const r
        convert this using 1; field_simp
      simpa [g] using ((hasDerivAt_id s).add hd_pow).const_mul c
    have hg_ii := (hg_cont |t| (abs_nonneg t)).intervalIntegrable (μ := volume)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hg_ii, Real.zero_rpow hr0.ne']; ring
  rcases le_or_gt 0 t with ht | ht
  · rw [← hprim_eq, abs_of_nonneg ht, caratheodoryPrimitive_apply, ← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (g := g) ht
      (Eventually.of_forall fun s hs ↦ by
        rw [Real.norm_eq_abs]; simpa only [g, abs_of_pos hs.1] using hgr s)
      ((hg_cont t ht).intervalIntegrable (μ := volume))
  · have hflip : caratheodoryPrimitive f x t = -∫ s in (0 : ℝ)..(-t), f x (-s) := by
      rw [caratheodoryPrimitive_apply, intervalIntegral.integral_comp_neg, neg_zero,
        intervalIntegral.integral_symm, neg_neg]
    rw [hflip, abs_neg, ← hprim_eq, abs_of_neg ht, ← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (g := g) (neg_nonneg.mpr ht.le)
      (Eventually.of_forall fun s hs ↦ by
        rw [Real.norm_eq_abs]; simpa only [g, abs_neg, abs_of_pos hs.1] using hgr (-s))
      ((hg_cont (-t) (neg_nonneg.mpr ht.le)).intervalIntegrable (μ := volume))

end Primitive

/-! ### Part 3: Subcritical $C^1$ Nemytskii potentials and compact-embedding continuity -/

section NemytskiiFunctional
variable {α : Type*} [MeasurableSpace α]

/-- On a finite measure space, $x \mapsto F(x, u(x))$ is integrable for every $u \in L^r(\mu)$
($1 < r$) whenever $|f(x, t)| \le c (1 + |t|^{r - 1})$. -/
theorem integrable_caratheodoryPrimitive_lp {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ → ℝ} {r c : ℝ} [Fact (1 ≤ ENNReal.ofReal r)] (hr : 1 < r)
    (hf : IsCaratheodory μ f)
    (hgrowth : ∀ᵐ x ∂μ, ∀ t : ℝ, |f x t| ≤ c * (1 + |t| ^ (r - 1)))
    (u : Lp ℝ (ENNReal.ofReal r) μ) :
    Integrable (fun x ↦ caratheodoryPrimitive f x ((u : α → ℝ) x)) μ := by
  have hu_l1 : Integrable (fun x ↦ |(u : α → ℝ) x|) μ :=
    (memLp_one_iff_integrable.mp ((Lp.memLp u).mono_exponent Fact.out)).abs
  refine ((hu_l1.add ((integrable_abs_rpow_lp u).div_const r)).const_mul c).mono'
    (hf.caratheodoryPrimitive.aestronglyMeasurable_comp (Lp.aestronglyMeasurable u)) ?_
  filter_upwards [abs_caratheodoryPrimitive_le hr hf hgrowth] with x hx
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]; exact hx ((u : α → ℝ) x)

private lemma caratheodory_mul_lp_dom {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ → ℝ} {r c : ℝ} [Fact (1 ≤ ENNReal.ofReal r)] (hr : 1 < r)
    (hgrowth : ∀ᵐ x ∂μ, ∀ t : ℝ, |f x t| ≤ c * (1 + |t| ^ (r - 1)))
    (u v : Lp ℝ (ENNReal.ofReal r) μ) :
    Integrable (fun x ↦ |(v : α → ℝ) x|) μ ∧
      Integrable (fun x ↦ ‖|(u : α → ℝ) x| ^ (r - 1)‖ * ‖(v : α → ℝ) x‖) μ ∧
      ∫ x, ‖|(u : α → ℝ) x| ^ (r - 1)‖ * ‖(v : α → ℝ) x‖ ∂μ ≤ ‖u‖ ^ (r - 1) * ‖v‖ ∧
      (∀ᵐ x ∂μ, |f x ((u : α → ℝ) x) * (v : α → ℝ) x| ≤
        c * (|(v : α → ℝ) x| + ‖|(u : α → ℝ) x| ^ (r - 1)‖ * ‖(v : α → ℝ) x‖)) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hv_l1 : Integrable (fun x ↦ |(v : α → ℝ) x|) μ :=
    (memLp_one_iff_integrable.mp ((Lp.memLp v).mono_exponent Fact.out)).abs
  have hu_pow_meas : AEStronglyMeasurable (fun x ↦ |(u : α → ℝ) x| ^ (r - 1)) μ :=
    ((Lp.aestronglyMeasurable u).norm.aemeasurable.pow_const (r - 1)).aestronglyMeasurable
  have heq : (fun x ↦ ‖|(u : α → ℝ) x| ^ (r - 1)‖ ^ (r / (r - 1))) =
      fun x ↦ ‖(u : α → ℝ) x‖ ^ r := funext fun _ ↦ by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), Real.norm_eq_abs,
      ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hr1.ne']
  have hu_pow_int : Integrable (fun x ↦ ‖|(u : α → ℝ) x| ^ (r - 1)‖ ^ (r / (r - 1))) μ := by
    rw [heq]; simpa only [Real.norm_eq_abs] using integrable_abs_rpow_lp u
  obtain ⟨hprod_int, huv_hold⟩ :=
    integrable_and_le_of_holder hr hu_pow_meas hu_pow_int (Lp.memLp v)
  rw [heq, (integral_norm_rpow_lp u).1, (integral_norm_rpow_lp v).2,
    ← Real.rpow_mul (norm_nonneg u), mul_div_cancel₀ _ hr0.ne'] at huv_hold
  refine ⟨hv_l1, hprod_int, huv_hold, hgrowth.mono fun x hx ↦ ?_⟩
  rw [abs_mul, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), Real.norm_eq_abs]
  linarith [mul_le_mul_of_nonneg_right (hx ((u : α → ℝ) x)) (abs_nonneg ((v : α → ℝ) x))]

/-- On a finite measure space, $x \mapsto f(x, u(x)) v(x)$ is integrable for all $u, v \in L^r(\mu)$
($1 < r$) whenever $|f(x, t)| \le c (1 + |t|^{r - 1})$. -/
theorem integrable_caratheodory_mul_lp {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ → ℝ} {r c : ℝ} [Fact (1 ≤ ENNReal.ofReal r)] (hr : 1 < r)
    (hf : IsCaratheodory μ f)
    (hgrowth : ∀ᵐ x ∂μ, ∀ t : ℝ, |f x t| ≤ c * (1 + |t| ^ (r - 1)))
    (u v : Lp ℝ (ENNReal.ofReal r) μ) :
    Integrable (fun x ↦ f x ((u : α → ℝ) x) * (v : α → ℝ) x) μ := by
  obtain ⟨hv_l1, hprod_int, _, hpt⟩ := caratheodory_mul_lp_dom hr hgrowth u v
  refine ((hv_l1.add hprod_int).const_mul c).mono'
    ((hf.aestronglyMeasurable_comp (Lp.aestronglyMeasurable u)).mul (Lp.aestronglyMeasurable v))
    (hpt.mono fun x hx ↦ ?_)
  dsimp only [Pi.add_apply]; rwa [Real.norm_eq_abs]

/-- Explicit Hölder bound on $\left|\int f(x, u(x)) v(x)\,d\mu\right|$ on $L^r(\mu)$ ($1 < r$). -/
theorem abs_integral_caratheodory_mul_lp_le {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ → ℝ} {r c : ℝ} [Fact (1 ≤ ENNReal.ofReal r)] (hr : 1 < r)
    (hf : IsCaratheodory μ f) (hc : 0 ≤ c)
    (hgrowth : ∀ᵐ x ∂μ, ∀ t : ℝ, |f x t| ≤ c * (1 + |t| ^ (r - 1)))
    (u v : Lp ℝ (ENNReal.ofReal r) μ) :
    |∫ x, f x ((u : α → ℝ) x) * (v : α → ℝ) x ∂μ| ≤
      c * ((μ univ).toReal ^ ((r - 1) / r) + ‖u‖ ^ (r - 1)) * ‖v‖ := by
  obtain ⟨hv_l1, hprod_int, huv_hold, hpt⟩ := caratheodory_mul_lp_dom hr hgrowth u v
  have hv_hold : ∫ x, |(v : α → ℝ) x| ∂μ ≤ (μ univ).toReal ^ ((r - 1) / r) * ‖v‖ := by
    obtain ⟨_, hh⟩ := integrable_and_le_of_holder hr (g := fun _ : α ↦ (1 : ℝ))
      aestronglyMeasurable_const (integrable_const _) (Lp.memLp v)
    rw [(integral_norm_rpow_lp v).2] at hh; simpa [Measure.real] using hh
  have hfuv_int := integrable_caratheodory_mul_lp hr hf hgrowth u v
  calc |∫ x, f x ((u : α → ℝ) x) * (v : α → ℝ) x ∂μ|
      ≤ ∫ x, |f x ((u : α → ℝ) x) * (v : α → ℝ) x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, c * (|(v : α → ℝ) x| + ‖|(u : α → ℝ) x| ^ (r - 1)‖ * ‖(v : α → ℝ) x‖) ∂μ :=
        integral_mono_ae hfuv_int.abs ((hv_l1.add hprod_int).const_mul c) hpt
    _ = c * ((∫ x, |(v : α → ℝ) x| ∂μ) +
          ∫ x, ‖|(u : α → ℝ) x| ^ (r - 1)‖ * ‖(v : α → ℝ) x‖ ∂μ) := by
        rw [integral_const_mul, integral_add hv_l1 hprod_int]
    _ ≤ c * ((μ univ).toReal ^ ((r - 1) / r) * ‖v‖ + ‖u‖ ^ (r - 1) * ‖v‖) := by gcongr
    _ = c * ((μ univ).toReal ^ ((r - 1) / r) + ‖u‖ ^ (r - 1)) * ‖v‖ := by ring

/-- The Nemytskii potential $u \mapsto \int F(x, u(x))\,d\mu$ on $L^r(\mu)$. -/
def nemytskiiPotential (μ : Measure α) (f : α → ℝ → ℝ) {r : ℝ}
    (u : Lp ℝ (ENNReal.ofReal r) μ) : ℝ :=
  ∫ x, caratheodoryPrimitive f x ((u : α → ℝ) x) ∂μ

theorem nemytskiiPotential_def (μ : Measure α) (f : α → ℝ → ℝ) {r : ℝ} :
    nemytskiiPotential μ f (r := r) =
      fun u : Lp ℝ (ENNReal.ofReal r) μ ↦ ∫ x, caratheodoryPrimitive f x ((u : α → ℝ) x) ∂μ :=
  by rfl

theorem nemytskiiPotential_apply (μ : Measure α) (f : α → ℝ → ℝ) {r : ℝ}
    (u : Lp ℝ (ENNReal.ofReal r) μ) :
    nemytskiiPotential μ f u = ∫ x, caratheodoryPrimitive f x ((u : α → ℝ) x) ∂μ := by rfl

@[simp, grind =]
theorem nemytskiiPotential_zero (μ : Measure α) (f : α → ℝ → ℝ) {r : ℝ} :
    nemytskiiPotential μ f (0 : Lp ℝ (ENNReal.ofReal r) μ) = 0 := by
  rw [nemytskiiPotential_apply]
  have hae : (fun x ↦ caratheodoryPrimitive f x (((0 : Lp ℝ (ENNReal.ofReal r) μ) : α → ℝ) x))
      =ᵐ[μ] 0 :=
    (Lp.coeFn_zero ℝ (ENNReal.ofReal r) μ).mono fun x hx ↦ by
      dsimp only; rw [hx, Pi.zero_apply, caratheodoryPrimitive_zero]
  rw [integral_congr_ae hae, Pi.zero_def, integral_zero]

/-- Evenness of `nemytskiiPotential` when $t \mapsto f(x, t)$ is odd for $\mu$-a.e. $x$. -/
theorem nemytskiiPotential_neg_of_odd {μ : Measure α} {f : α → ℝ → ℝ} {r : ℝ}
    (hodd : ∀ᵐ x ∂μ, ∀ t : ℝ, f x (-t) = -f x t) (u : Lp ℝ (ENNReal.ofReal r) μ) :
    nemytskiiPotential μ f (-u) = nemytskiiPotential μ f u := by
  rw [nemytskiiPotential_apply, nemytskiiPotential_apply]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_neg u, hodd] with x hneg hx_odd
  rw [hneg, Pi.neg_apply, caratheodoryPrimitive_neg_of_odd hx_odd]

/-- The Fréchet derivative of `nemytskiiPotential μ f` at $u \in L^r(\mu)$, bundled as a continuous
linear functional $v \mapsto \int f(x, u(x)) v(x)\,d\mu$. -/
def nemytskiiDeriv (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ → ℝ) {r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal r)] (hr : 1 < r) (hf : IsCaratheodory μ f) {c : ℝ} (hc : 0 ≤ c)
    (hgrowth : ∀ᵐ x ∂μ, ∀ t : ℝ, |f x t| ≤ c * (1 + |t| ^ (r - 1)))
    (u : Lp ℝ (ENNReal.ofReal r) μ) : StrongDual ℝ (Lp ℝ (ENNReal.ofReal r) μ) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ∫ x, f x ((u : α → ℝ) x) * (v : α → ℝ) x ∂μ
      map_add' := fun v₁ v₂ ↦ by
        have hae : (fun x ↦ f x ((u : α → ℝ) x) * ((v₁ + v₂ : Lp ℝ _ μ) : α → ℝ) x) =ᵐ[μ]
            fun x ↦ f x ((u : α → ℝ) x) * (v₁ : α → ℝ) x +
              f x ((u : α → ℝ) x) * (v₂ : α → ℝ) x :=
          (Lp.coeFn_add v₁ v₂).mono fun x hx ↦ by dsimp only; rw [hx, Pi.add_apply, mul_add]
        rw [integral_congr_ae hae,
          integral_add (integrable_caratheodory_mul_lp hr hf hgrowth u v₁)
            (integrable_caratheodory_mul_lp hr hf hgrowth u v₂)]
      map_smul' := fun a v ↦ by
        have hae : (fun x ↦ f x ((u : α → ℝ) x) * ((a • v : Lp ℝ _ μ) : α → ℝ) x) =ᵐ[μ]
            fun x ↦ a * (f x ((u : α → ℝ) x) * (v : α → ℝ) x) :=
          (Lp.coeFn_smul a v).mono fun x hx ↦ by
            dsimp only; rw [hx, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae hae, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
    (c * ((μ univ).toReal ^ ((r - 1) / r) + ‖u‖ ^ (r - 1))) fun v ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs] using
        abs_integral_caratheodory_mul_lp_le hr hf hc hgrowth u v

@[simp, grind =]
theorem nemytskiiDeriv_apply (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ → ℝ) {r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal r)] (hr : 1 < r) (hf : IsCaratheodory μ f) {c : ℝ} (hc : 0 ≤ c)
    (hgrowth : ∀ᵐ x ∂μ, ∀ t : ℝ, |f x t| ≤ c * (1 + |t| ^ (r - 1)))
    (u v : Lp ℝ (ENNReal.ofReal r) μ) :
    nemytskiiDeriv μ f hr hf hc hgrowth u v =
      ∫ x, f x ((u : α → ℝ) x) * (v : α → ℝ) x ∂μ := by rfl

private theorem continuous_nemytskiiDeriv (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℝ → ℝ) {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)] (hr : 1 < r)
    (hf : IsCaratheodory μ f) {c : ℝ} (hc : 0 ≤ c)
    (hgrowth : ∀ᵐ x ∂μ, ∀ t : ℝ, |f x t| ≤ c * (1 + |t| ^ (r - 1))) :
    Continuous (nemytskiiDeriv μ f hr hf hc hgrowth) := by
  rw [continuous_iff_seqContinuous]
  intro u u₀ hu
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨φ, B, hφ_mono, hB_int, hB_nn, hae⟩ :=
    exists_subseq_ae_tendsto_and_rpow_bound (hu.comp hns)
  set q : ℝ := r / (r - 1)
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hq_pos : 0 < q := div_pos hr0 hr1
  let F : ℕ → α → ℝ := fun j x ↦ |f x ((u (ns (φ j)) : α → ℝ) x) - f x ((u₀ : α → ℝ) x)| ^ q
  let bound : α → ℝ := fun x ↦
    (2 * c) ^ q * 2 ^ q * (2 + 2 ^ r * B x + (2 ^ r + 1) * |(u₀ : α → ℝ) x| ^ r)
  have hbound_int : Integrable bound μ :=
    (((integrable_const 2).add (hB_int.const_mul (2 ^ r))).add
      ((integrable_abs_rpow_lp u₀).const_mul (2 ^ r + 1))).const_mul ((2 * c) ^ q * 2 ^ q)
  have hF_meas : ∀ j : ℕ, AEStronglyMeasurable (F j) μ := fun j ↦
    ((((hf.aestronglyMeasurable_comp (Lp.aestronglyMeasurable (u (ns (φ j))))).sub
      (hf.aestronglyMeasurable_comp (Lp.aestronglyMeasurable u₀))).norm).aemeasurable
      |>.pow_const q).aestronglyMeasurable
  have hF_dom : ∀ j : ℕ, ∀ᵐ x ∂μ, ‖F j x‖ ≤ bound x := fun j ↦ by
    filter_upwards [hae, hgrowth] with x ⟨_, hBx⟩ hgr
    dsimp only [Function.comp_def] at hBx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have hpt_f : ∀ t : ℝ, |f x t| ^ q ≤ (2 * c) ^ q * (1 + |t| ^ r) := fun t ↦ by
      calc |f x t| ^ q ≤ (c * (1 + |t| ^ (r - 1))) ^ q :=
            Real.rpow_le_rpow (abs_nonneg _) (hgr t) hq_pos.le
        _ = c ^ q * (1 + |t| ^ (r - 1)) ^ q := Real.mul_rpow hc (by positivity)
        _ ≤ c ^ q * (2 ^ q * (1 ^ q + (|t| ^ (r - 1)) ^ q)) := by
            gcongr
            exact add_rpow_le_two_rpow zero_le_one (Real.rpow_nonneg (abs_nonneg _) _) hq_pos.le
        _ = (2 * c) ^ q * (1 + |t| ^ r) := by
            rw [Real.one_rpow, ← Real.rpow_mul (abs_nonneg _), Real.mul_rpow zero_le_two hc]
            dsimp [q]; rw [mul_div_cancel₀ _ hr1.ne']; ring
    have hu_r : |(u (ns (φ j)) : α → ℝ) x| ^ r ≤ 2 ^ r * (B x + |(u₀ : α → ℝ) x| ^ r) := by
      have hntri := abs_add_le ((u (ns (φ j)) : α → ℝ) x - (u₀ : α → ℝ) x) ((u₀ : α → ℝ) x)
      rw [sub_add_cancel] at hntri
      calc |(u (ns (φ j)) : α → ℝ) x| ^ r
          ≤ (|(u (ns (φ j)) : α → ℝ) x - (u₀ : α → ℝ) x| + |(u₀ : α → ℝ) x|) ^ r :=
            Real.rpow_le_rpow (abs_nonneg _) hntri hr0.le
        _ ≤ 2 ^ r * (|(u (ns (φ j)) : α → ℝ) x - (u₀ : α → ℝ) x| ^ r + |(u₀ : α → ℝ) x| ^ r) :=
            add_rpow_le_two_rpow (abs_nonneg _) (abs_nonneg _) hr0.le
        _ ≤ 2 ^ r * (B x + |(u₀ : α → ℝ) x| ^ r) := by
            gcongr; simpa only [Real.norm_eq_abs] using hBx j
    calc F j x
        ≤ (|f x ((u (ns (φ j)) : α → ℝ) x)| + |f x ((u₀ : α → ℝ) x)|) ^ q :=
          Real.rpow_le_rpow (abs_nonneg _) (abs_sub _ _) hq_pos.le
      _ ≤ 2 ^ q * (|f x ((u (ns (φ j)) : α → ℝ) x)| ^ q + |f x ((u₀ : α → ℝ) x)| ^ q) :=
          add_rpow_le_two_rpow (abs_nonneg _) (abs_nonneg _) hq_pos.le
      _ ≤ 2 ^ q * ((2 * c) ^ q * (1 + |(u (ns (φ j)) : α → ℝ) x| ^ r) +
            (2 * c) ^ q * (1 + |(u₀ : α → ℝ) x| ^ r)) := by gcongr <;> exact hpt_f _
      _ ≤ bound x := by
          dsimp [bound]; have : 0 ≤ (2 * c) ^ q * 2 ^ q := by positivity
          nlinarith [hB_nn x, Real.rpow_nonneg (abs_nonneg ((u₀ : α → ℝ) x)) r]
  have hF_lim : ∀ᵐ x ∂μ, Tendsto (fun j ↦ F j x) atTop (𝓝 0) := by
    filter_upwards [hae, hf.2] with x ⟨hux, _⟩ hcont
    dsimp only [Function.comp_def] at hux
    have habs0 : Tendsto (fun j ↦ |f x ((u (ns (φ j)) : α → ℝ) x) - f x ((u₀ : α → ℝ) x)|)
        atTop (𝓝 0) := by
      have hc := continuous_abs.continuousAt.tendsto.comp
        (((hcont.tendsto ((u₀ : α → ℝ) x)).comp hux).sub_const (f x ((u₀ : α → ℝ) x)))
      rw [sub_self, abs_zero] at hc; exact hc.congr fun _ ↦ rfl
    have hpow0 := (Real.continuousAt_rpow_const 0 q (.inr hq_pos.le)).tendsto.comp habs0
    rw [Real.zero_rpow hq_pos.ne'] at hpow0; exact hpow0.congr fun _ ↦ rfl
  have hint_lim : Tendsto (fun j ↦ ∫ x, F j x ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_dom hF_lim
  have hrpow_lim : Tendsto (fun j ↦ (∫ x, F j x ∂μ) ^ ((r - 1) / r)) atTop (𝓝 0) := by
    have hpow := (Real.continuousAt_rpow_const 0 ((r - 1) / r)
      (.inr (div_pos hr1 hr0).le)).tendsto.comp hint_lim
    rw [Real.zero_rpow (div_pos hr1 hr0).ne'] at hpow; exact hpow.congr fun _ ↦ rfl
  refine ⟨φ, tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hrpow_lim⟩
  have hF_int_j : Integrable (fun x ↦ ‖f x ((u (ns (φ j)) : α → ℝ) x) -
      f x ((u₀ : α → ℝ) x)‖ ^ q) μ := by
    simpa only [F, Real.norm_eq_abs] using hbound_int.mono' (hF_meas j) (hF_dom j)
  refine ContinuousLinearMap.opNorm_le_bound _
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _) fun v ↦ ?_
  dsimp only [Function.comp_def]
  rw [sub_apply, nemytskiiDeriv_apply, nemytskiiDeriv_apply,
    ← integral_sub (integrable_caratheodory_mul_lp hr hf hgrowth _ v)
      (integrable_caratheodory_mul_lp hr hf hgrowth _ v), Real.norm_eq_abs]
  have hg_meas : AEStronglyMeasurable
      (fun x ↦ f x ((u (ns (φ j)) : α → ℝ) x) - f x ((u₀ : α → ℝ) x)) μ :=
    (hf.aestronglyMeasurable_comp (Lp.aestronglyMeasurable (u (ns (φ j))))).sub
      (hf.aestronglyMeasurable_comp (Lp.aestronglyMeasurable u₀))
  obtain ⟨hprod_int, hhold⟩ := integrable_and_le_of_holder hr hg_meas hF_int_j (Lp.memLp v)
  rw [(integral_norm_rpow_lp v).2] at hhold
  have hdiff_int := (integrable_caratheodory_mul_lp hr hf hgrowth (u (ns (φ j))) v).sub
    (integrable_caratheodory_mul_lp hr hf hgrowth u₀ v)
  exact (abs_integral_le_integral_abs.trans
    (integral_mono hdiff_int.abs hprod_int fun x ↦ by
      simp only [Pi.sub_apply, ← sub_mul, abs_mul, Real.norm_eq_abs]; exact le_rfl)).trans
    (by simpa only [F, Real.norm_eq_abs] using hhold)

/-- Fréchet differentiability of the subcritical Carathéodory Nemytskii potential on $L^r(\mu)$. -/
theorem hasFDerivAt_nemytskiiPotential (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℝ → ℝ) {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)] (hr : 1 < r)
    (hf : IsCaratheodory μ f) {c : ℝ} (hc : 0 ≤ c)
    (hgrowth : ∀ᵐ x ∂μ, ∀ t : ℝ, |f x t| ≤ c * (1 + |t| ^ (r - 1)))
    (u : Lp ℝ (ENNReal.ofReal r) μ) :
    HasFDerivAt (nemytskiiPotential μ f (r := r))
      (nemytskiiDeriv μ f hr hf hc hgrowth u) u := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  refine hasFDerivAt_of_line_deriv_of_continuous
    (continuous_nemytskiiDeriv μ f hr hf hc hgrowth) (fun w h t ht ↦ ?_) u
  let F : ℝ → α → ℝ := fun s x ↦ caratheodoryPrimitive f x ((w : α → ℝ) x + s * (h : α → ℝ) x)
  let F' : ℝ → α → ℝ := fun s x ↦ f x ((w : α → ℝ) x + s * (h : α → ℝ) x) * (h : α → ℝ) x
  let g_dom : α → ℝ := fun x ↦ (|(w : α → ℝ) x| + 2 * |(h : α → ℝ) x|) ^ (r - 1)
  have hg_meas : AEStronglyMeasurable g_dom μ :=
    (((Lp.aestronglyMeasurable w).norm.add
      ((Lp.aestronglyMeasurable h).norm.const_mul 2)).aemeasurable.pow_const (r - 1))
      |>.aestronglyMeasurable.congr
      (Eventually.of_forall fun x ↦ by simp only [g_dom, Pi.add_apply, Real.norm_eq_abs])
  have hg_q_int : Integrable (fun x ↦ ‖g_dom x‖ ^ (r / (r - 1))) μ := by
    refine (((integrable_abs_rpow_lp w).add
      ((integrable_abs_rpow_lp h).const_mul (2 ^ r))).const_mul (2 ^ r)).mono'
      (hg_meas.norm.aemeasurable.pow_const _).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    calc (g_dom x) ^ (r / (r - 1))
        = (|(w : α → ℝ) x| + 2 * |(h : α → ℝ) x|) ^ r := by
          dsimp [g_dom]; rw [← Real.rpow_mul (by positivity), mul_div_cancel₀ _ hr1.ne']
      _ ≤ 2 ^ r * (|(w : α → ℝ) x| ^ r + (2 * |(h : α → ℝ) x|) ^ r) :=
          add_rpow_le_two_rpow (abs_nonneg _) (by positivity) hr0.le
      _ = 2 ^ r * (|(w : α → ℝ) x| ^ r + 2 ^ r * |(h : α → ℝ) x| ^ r) := by
          rw [Real.mul_rpow zero_le_two (abs_nonneg _)]
  obtain ⟨hprod_int, _⟩ := integrable_and_le_of_holder hr hg_meas hg_q_int (Lp.memLp h)
  have hh_l1 : Integrable (fun x ↦ |(h : α → ℝ) x|) μ :=
    (memLp_one_iff_integrable.mp ((Lp.memLp h).mono_exponent Fact.out)).abs
  let bound : α → ℝ := fun x ↦ c * (|(h : α → ℝ) x| + ‖g_dom x‖ * ‖(h : α → ℝ) x‖)
  have hbound_int : Integrable bound μ := (hh_l1.add hprod_int).const_mul c
  have hF_eq : ∀ s : ℝ, nemytskiiPotential μ f (w + s • h) = ∫ x, F s x ∂μ := fun s ↦ by
    rw [nemytskiiPotential_apply]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add w (s • h), Lp.coeFn_smul s h] with x hx1 hx2
    dsimp only [F]; rw [hx1, Pi.add_apply, hx2, Pi.smul_apply, smul_eq_mul]
  have hF'_eq : nemytskiiDeriv μ f hr hf hc hgrowth (w + t • h) h = ∫ x, F' t x ∂μ := by
    rw [nemytskiiDeriv_apply]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add w (t • h), Lp.coeFn_smul t h] with x hx1 hx2
    dsimp only [F']; rw [hx1, Pi.add_apply, hx2, Pi.smul_apply, smul_eq_mul]
  have hF_t_int : Integrable (F t) μ := by
    refine (integrable_caratheodoryPrimitive_lp hr hf hgrowth (w + t • h)).congr ?_
    filter_upwards [Lp.coeFn_add w (t • h), Lp.coeFn_smul t h] with x hx1 hx2
    dsimp only [F]; rw [hx1, Pi.add_apply, hx2, Pi.smul_apply, smul_eq_mul]
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := bound) (s := ball t 1) (ball_mem_nhds t zero_lt_one)
    (Eventually.of_forall fun s ↦ hf.caratheodoryPrimitive.aestronglyMeasurable_comp
      ((Lp.aestronglyMeasurable w).add ((Lp.aestronglyMeasurable h).const_mul s))) hF_t_int
    ((hf.aestronglyMeasurable_comp
      ((Lp.aestronglyMeasurable w).add ((Lp.aestronglyMeasurable h).const_mul t))).mul
      (Lp.aestronglyMeasurable h))
    (by
      filter_upwards [hgrowth] with x hgr s hs
      have hs_abs : |s| ≤ 2 := by
        rw [mem_ball, Real.dist_eq] at hs; have hsub := abs_sub_lt_iff.mp hs
        exact abs_le.mpr ⟨by linarith [ht.1, hsub.2], by linarith [ht.2, hsub.1]⟩
      have htri : |(w : α → ℝ) x + s * (h : α → ℝ) x| ≤ |(w : α → ℝ) x| + 2 * |(h : α → ℝ) x| :=
        (abs_add_le _ _).trans (add_le_add_right (by rw [abs_mul]; gcongr) _)
      dsimp only [F', bound]
      rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
        Real.norm_eq_abs]
      calc |f x ((w : α → ℝ) x + s * (h : α → ℝ) x)| * |(h : α → ℝ) x|
          ≤ (c * (1 + |(w : α → ℝ) x + s * (h : α → ℝ) x| ^ (r - 1))) * |(h : α → ℝ) x| :=
            mul_le_mul_of_nonneg_right (hgr _) (abs_nonneg _)
        _ ≤ (c * (1 + g_dom x)) * |(h : α → ℝ) x| := by
            gcongr; exact Real.rpow_le_rpow (abs_nonneg _) htri hr1.le
        _ = c * (|(h : α → ℝ) x| + g_dom x * |(h : α → ℝ) x|) := by ring) hbound_int
    (by
      filter_upwards [hf.2] with x hcont s _
      have hd_prim : HasDerivAt (caratheodoryPrimitive f x)
          (f x ((w : α → ℝ) x + s * (h : α → ℝ) x)) ((w : α → ℝ) x + s * (h : α → ℝ) x) :=
        intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
          hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
      have hd_in : HasDerivAt (fun τ : ℝ ↦ (w : α → ℝ) x + τ * (h : α → ℝ) x)
          ((h : α → ℝ) x) s := by
        simpa using ((hasDerivAt_id s).mul_const ((h : α → ℝ) x)).const_add ((w : α → ℝ) x)
      exact hd_prim.comp s hd_in)).2
  simpa only [hF_eq, hF'_eq] using hderiv

/-- $C^1$ Fréchet smoothness of the subcritical Carathéodory Nemytskii potential on $L^r(\mu)$. -/
theorem contDiff_nemytskiiPotential (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℝ → ℝ) {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)] (hr : 1 < r)
    (hf : IsCaratheodory μ f) {c : ℝ} (hc : 0 ≤ c)
    (hgrowth : ∀ᵐ x ∂μ, ∀ t : ℝ, |f x t| ≤ c * (1 + |t| ^ (r - 1))) :
    ContDiff ℝ 1 (nemytskiiPotential μ f (r := r)) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun u ↦ (hasFDerivAt_nemytskiiPotential μ f hr hf hc hgrowth u).differentiableAt, ?_⟩
  have hfeq : fderiv ℝ (nemytskiiPotential μ f (r := r)) = nemytskiiDeriv μ f hr hf hc hgrowth := by
    ext u v; rw [(hasFDerivAt_nemytskiiPotential μ f hr hf hc hgrowth u).fderiv]
  rw [hfeq]; exact continuous_nemytskiiDeriv μ f hr hf hc hgrowth

end NemytskiiFunctional

section ComposedEmbedding
variable {X α : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace α]
  (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ → ℝ) {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)]

/-- $C^1$ smoothness of `u ↦ nemytskiiPotential μ f (T u)` along a continuous linear map $T$. -/
theorem contDiff_nemytskiiPotential_comp (hr : 1 < r) (hf : IsCaratheodory μ f) {c : ℝ}
    (hc : 0 ≤ c) (hgrowth : ∀ᵐ x ∂μ, ∀ t : ℝ, |f x t| ≤ c * (1 + |t| ^ (r - 1)))
    (T : X →L[ℝ] Lp ℝ (ENNReal.ofReal r) μ) :
    ContDiff ℝ 1 (fun u : X ↦ nemytskiiPotential μ f (T u)) :=
  (contDiff_nemytskiiPotential μ f hr hf hc hgrowth).comp T.contDiff

/-- Explicit Fréchet derivative of `u ↦ nemytskiiPotential μ f (T u)` along $T : X \to L^r(\mu)$. -/
theorem hasFDerivAt_nemytskiiPotential_comp (hr : 1 < r) (hf : IsCaratheodory μ f) {c : ℝ}
    (hc : 0 ≤ c) (hgrowth : ∀ᵐ x ∂μ, ∀ t : ℝ, |f x t| ≤ c * (1 + |t| ^ (r - 1)))
    (T : X →L[ℝ] Lp ℝ (ENNReal.ofReal r) μ) (u : X) :
    HasFDerivAt (fun w : X ↦ nemytskiiPotential μ f (T w))
      ((nemytskiiDeriv μ f hr hf hc hgrowth (T u)).comp T) u :=
  (hasFDerivAt_nemytskiiPotential μ f hr hf hc hgrowth (T u)).comp u T.hasFDerivAt

/-- Pointwise evaluation formula for `fderiv ℝ (fun u ↦ nemytskiiPotential μ f (T u)) u v`. -/
theorem fderiv_nemytskiiPotential_comp_apply (hr : 1 < r) (hf : IsCaratheodory μ f) {c : ℝ}
    (hc : 0 ≤ c) (hgrowth : ∀ᵐ x ∂μ, ∀ t : ℝ, |f x t| ≤ c * (1 + |t| ^ (r - 1)))
    (T : X →L[ℝ] Lp ℝ (ENNReal.ofReal r) μ) (u v : X) :
    fderiv ℝ (fun w : X ↦ nemytskiiPotential μ f (T w)) u v =
      ∫ x, f x ((T u : α → ℝ) x) * (T v : α → ℝ) x ∂μ := by
  rw [(hasFDerivAt_nemytskiiPotential_comp μ f hr hf hc hgrowth T u).fderiv,
    ContinuousLinearMap.comp_apply, nemytskiiDeriv_apply]

/-- Sequential weak continuity of `u ↦ nemytskiiPotential μ f (T u)` when $T$ is compact. -/
theorem tendsto_nemytskiiPotential_comp_of_tendsto_toWeakSpace (hr : 1 < r)
    (hf : IsCaratheodory μ f) {c : ℝ} (hc : 0 ≤ c)
    (hgrowth : ∀ᵐ x ∂μ, ∀ t : ℝ, |f x t| ≤ c * (1 + |t| ^ (r - 1)))
    {T : X →L[ℝ] Lp ℝ (ENNReal.ofReal r) μ} (hT : IsCompactOperator T) {u : ℕ → X} {u₀ : X}
    (hbdd : IsBounded (range u))
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X u₀))) :
    Tendsto (fun n ↦ nemytskiiPotential μ f (T (u n))) atTop
      (𝓝 (nemytskiiPotential μ f (T u₀))) :=
  ((contDiff_nemytskiiPotential μ f hr hf hc hgrowth).continuous.tendsto (T u₀)).comp
    (tendsto_compactOperator_of_tendsto_toWeakSpace hT hbdd hw)

/-- Unconditional sequential weak continuity of `u ↦ nemytskiiPotential μ f (T u)` when $T$ is
compact. -/
theorem tendsto_nemytskiiPotential_comp_of_tendsto_toWeakSpace' (hr : 1 < r)
    (hf : IsCaratheodory μ f) {c : ℝ} (hc : 0 ≤ c)
    (hgrowth : ∀ᵐ x ∂μ, ∀ t : ℝ, |f x t| ≤ c * (1 + |t| ^ (r - 1)))
    {T : X →L[ℝ] Lp ℝ (ENNReal.ofReal r) μ} (hT : IsCompactOperator T) {u : ℕ → X} {u₀ : X}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X u₀))) :
    Tendsto (fun n ↦ nemytskiiPotential μ f (T (u n))) atTop
      (𝓝 (nemytskiiPotential μ f (T u₀))) :=
  tendsto_nemytskiiPotential_comp_of_tendsto_toWeakSpace μ f hr hf hc hgrowth hT
    (isBounded_range_of_tendsto_toWeakSpace hw) hw

/-- Palais--Smale / $(S_+)$-testing decay along a compact embedding $T : X \to L^r(\mu)$. -/
theorem tendsto_integral_caratheodory_sub_of_tendsto_toWeakSpace (hr : 1 < r)
    (hf : IsCaratheodory μ f) {c : ℝ} (hc : 0 ≤ c)
    (hgrowth : ∀ᵐ x ∂μ, ∀ t : ℝ, |f x t| ≤ c * (1 + |t| ^ (r - 1)))
    {T : X →L[ℝ] Lp ℝ (ENNReal.ofReal r) μ} (hT : IsCompactOperator T) {u : ℕ → X} {u₀ : X}
    (hbdd : IsBounded (range u))
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X u₀))) :
    Tendsto (fun n ↦
      ∫ x, f x ((T (u n) : α → ℝ) x) * ((T (u n) : α → ℝ) x - (T u₀ : α → ℝ) x) ∂μ)
      atTop (𝓝 0) := by
  have hTu := tendsto_compactOperator_of_tendsto_toWeakSpace hT hbdd hw
  have hD := ((continuous_nemytskiiDeriv μ f hr hf hc hgrowth).tendsto (T u₀)).comp hTu
  have hpair := squeeze_zero_norm
    (fun n ↦ (nemytskiiDeriv μ f hr hf hc hgrowth (T (u n))).le_opNorm (T (u n) - T u₀))
    (by simpa using hD.norm.mul (tendsto_iff_norm_sub_tendsto_zero.mp hTu))
  refine hpair.congr fun n ↦ ?_
  rw [nemytskiiDeriv_apply]
  exact integral_congr_ae
    ((Lp.coeFn_sub (T (u n)) (T u₀)).mono fun x hx ↦ by dsimp only; rw [hx, Pi.sub_apply])

/-- Unconditional Palais--Smale / $(S_+)$-testing decay along a compact embedding $T$. -/
theorem tendsto_integral_caratheodory_sub_of_tendsto_toWeakSpace' (hr : 1 < r)
    (hf : IsCaratheodory μ f) {c : ℝ} (hc : 0 ≤ c)
    (hgrowth : ∀ᵐ x ∂μ, ∀ t : ℝ, |f x t| ≤ c * (1 + |t| ^ (r - 1)))
    {T : X →L[ℝ] Lp ℝ (ENNReal.ofReal r) μ} (hT : IsCompactOperator T) {u : ℕ → X} {u₀ : X}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X u₀))) :
    Tendsto (fun n ↦
      ∫ x, f x ((T (u n) : α → ℝ) x) * ((T (u n) : α → ℝ) x - (T u₀ : α → ℝ) x) ∂μ)
      atTop (𝓝 0) :=
  tendsto_integral_caratheodory_sub_of_tendsto_toWeakSpace μ f hr hf hc hgrowth hT
    (isBounded_range_of_tendsto_toWeakSpace hw) hw

end ComposedEmbedding

/-! ### Part 4: Non-degenerate signed-power witness on the unit interval -/

/-- Spatially inhomogeneous signed-power nonlinearity $f(x, t) = (1 + x) |t|^{r - 2} t$. -/
def modelSignedPower (r : ℝ) (x t : ℝ) : ℝ := (1 + x) * |t| ^ (r - 2) * t

theorem modelSignedPower_def (r : ℝ) :
    modelSignedPower r = fun x t ↦ (1 + x) * |t| ^ (r - 2) * t := by rfl

@[simp, grind =]
theorem modelSignedPower_apply (r x t : ℝ) :
    modelSignedPower r x t = (1 + x) * |t| ^ (r - 2) * t := by rfl

/-- For every $1 < r$, `modelSignedPower r` is $\mu$-Carathéodory on $[0, 1]$. -/
theorem isCaratheodory_modelSignedPower {r : ℝ} (hr : 1 < r) :
    IsCaratheodory (volume.restrict (Icc (0 : ℝ) 1)) (modelSignedPower r) :=
  isCaratheodory_rpow_signed ((continuous_const.add continuous_id).aestronglyMeasurable) hr

/-- Closed-form primitive $\int_0^t (1 + x)|s|^{r-2}s\,ds = (1 + x)|t|^r / r$ for $1 < r$. -/
theorem caratheodoryPrimitive_modelSignedPower {r : ℝ} (hr : 1 < r) (x t : ℝ) :
    caratheodoryPrimitive (modelSignedPower r) x t = (1 + x) * |t| ^ r / r := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hodd : ∀ s : ℝ, modelSignedPower r x (-s) = -modelSignedPower r x s := fun s ↦ by
    simp [modelSignedPower]
  suffices hnn : ∀ τ ≥ (0 : ℝ),
      caratheodoryPrimitive (modelSignedPower r) x τ = (1 + x) * τ ^ r / r by
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht, hnn t ht]
    · have := caratheodoryPrimitive_neg_of_odd hodd (-t)
      rw [neg_neg] at this; rw [this, abs_of_neg ht, hnn (-t) (neg_nonneg.mpr ht.le)]
  intro τ hτ
  rw [caratheodoryPrimitive_apply]
  have hd : ∀ s ∈ uIcc (0 : ℝ) τ,
      HasDerivAt (fun u : ℝ ↦ (1 + x) * u ^ r / r) ((1 + x) * s ^ (r - 1)) s := fun s _ ↦ by
    convert ((Real.hasDerivAt_rpow_const (p := r) (x := s) (.inr hr.le)).const_mul
      (1 + x)).div_const r using 1; field_simp
  have hci : ContinuousOn (fun s : ℝ ↦ (1 + x) * s ^ (r - 1)) (uIcc 0 τ) := by
    rw [uIcc_of_le hτ]
    exact continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ .inr (sub_pos.mpr hr).le)
  have heq : ∫ s in (0 : ℝ)..τ, modelSignedPower r x s = ∫ s in (0 : ℝ)..τ, (1 + x) * s ^ (r - 1) :=
    intervalIntegral.integral_congr_ae <| Eventually.of_forall fun s hs ↦ by
      rw [uIoc_of_le hτ] at hs
      rw [modelSignedPower_apply, abs_of_pos hs.1, mul_assoc, ← Real.rpow_add_one hs.1.ne']; ring_nf
  rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci.intervalIntegrable,
    Real.zero_rpow hr0.ne']; ring

/-- Non-degenerate evaluation on $[0, 1]$: for $1 < r$, the constant function $1 \in L^r([0, 1])$
has Nemytskii potential $\frac{3}{2 r}$ under `modelSignedPower r`. -/
theorem nemytskiiPotential_modelSignedPower_const_one {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)]
    (hr : 1 < r) :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let u₁ : Lp ℝ (ENNReal.ofReal r) μ := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
    (∀ᵐ x ∂μ, ∀ t : ℝ, |modelSignedPower r x t| ≤ 2 * (1 + |t| ^ (r - 1))) ∧
      ContDiff ℝ 1 (nemytskiiPotential μ (modelSignedPower r) (r := r)) ∧
      nemytskiiPotential μ (modelSignedPower r) u₁ = 3 / (2 * r) := by
  intro μ u₁
  have hgr : ∀ᵐ x ∂μ, ∀ t : ℝ, |modelSignedPower r x t| ≤ 2 * (1 + |t| ^ (r - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx t
    have hpow : |(|t| ^ (r - 2) * t)| = |t| ^ (r - 1) := by
      simpa only [rpowVec_apply, Real.norm_eq_abs, smul_eq_mul] using norm_rpowVec (E := ℝ) hr t
    rw [modelSignedPower_apply, mul_assoc, abs_mul, hpow,
      abs_of_nonneg (by linarith [hx.1] : 0 ≤ 1 + x)]
    calc (1 + x) * |t| ^ (r - 1) ≤ 2 * |t| ^ (r - 1) :=
          mul_le_mul_of_nonneg_right (by linarith [hx.2]) (Real.rpow_nonneg (abs_nonneg t) _)
      _ ≤ 2 * (1 + |t| ^ (r - 1)) := by linarith [Real.rpow_nonneg (abs_nonneg t) (r - 1)]
  refine ⟨hgr, contDiff_nemytskiiPotential μ (modelSignedPower r) hr
    (isCaratheodory_modelSignedPower hr) zero_le_two hgr, ?_⟩
  have hae : (fun x ↦ caratheodoryPrimitive (modelSignedPower r) x ((u₁ : ℝ → ℝ) x)) =ᵐ[μ]
      fun x ↦ (1 + x) / r := by
    filter_upwards [MemLp.coeFn_toLp (memLp_const (μ := μ) (1 : ℝ))] with x hx
    rw [hx, caratheodoryPrimitive_modelSignedPower hr, abs_one, Real.one_rpow, mul_one]
  rw [nemytskiiPotential_apply, integral_congr_ae hae,
    show ∫ x, (1 + x) / r ∂μ = ∫ x in (0 : ℝ)..1, (1 + x) / r by
      dsimp only [μ]; rw [intervalIntegral.integral_of_le zero_le_one,
        Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]]
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (s + s ^ 2 / 2) / r) ((1 + x) / r) x := fun x _ ↦ by
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) x x := by
      convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
    exact ((hasDerivAt_id' x).add h2).div_const r
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_const.add continuous_id).div_const r).intervalIntegrable 0 1)]
  field_simp; ring

/-- Strict positivity of the non-degenerate Nemytskii potential witness on $[0, 1]$ ($1 < r$). -/
theorem nemytskiiPotential_modelSignedPower_const_one_pos {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)]
    (hr : 1 < r) :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let u₁ : Lp ℝ (ENNReal.ofReal r) μ := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
    0 < nemytskiiPotential μ (modelSignedPower r) u₁ := by
  intro μ u₁; have := zero_lt_one.trans hr
  rw [(nemytskiiPotential_modelSignedPower_const_one hr).2.2]; positivity

end DoublePhase
