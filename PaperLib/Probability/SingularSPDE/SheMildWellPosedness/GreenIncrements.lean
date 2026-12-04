/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs

import PaperLib.Probability.ParabolicSPDE.DalangRegularity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Whole-Line Heat-Kernel Green Increment Energy Bounds for Mild SHE Well-Posedness

Establishes the $L^2((0, T] \times \mathbb{R})$ Green-function increment estimates for the
diffusivity-$\alpha$ whole-line heat kernel `lineHeatKernel α` required to prove space-time
continuity, exponential moment growth, and narrow-wedge well-posedness for the 1D multiplicative
stochastic heat equation:

1. **Scaling bridges from `DalangRegularity`**: exact $L^2(\mathbb{R})$ and $L^2((s, t] \times
   \mathbb{R})$ norms of `lineHeatKernel α` together with the $O(|x - x'|)$ spatial and
   $O(\sqrt{t - s})$ temporal unweighted Green increment energy bounds via the parabolic time
   rescaling $u = \alpha r / 2$.
2. **Exponentially weighted Green increment bounds**: integrability and uniform bounds on
   $[0, T] \times [-R, R]$ against the spatial weight $\exp(A |y|)$ ($A \ge 0$), proved via the
   exact Gaussian completion-of-the-square shift identity for `lineHeatKernel α`.
3. **Narrow-wedge $G_\alpha(r, y)^2$-weighted Green increment bounds**: uniform spatial and
   temporal Lipschitz bounds away from $u = 0$ together with integrability and uniform
   $O(\sqrt{t - s} + |x - x'|)$ space-time Green increment bounds on $[\varepsilon, T] \times
   [-R, R]$ against the singular narrow-wedge weight $G_\alpha(r, y)^2$, obtained by splitting
   $(0, t]$ at $r = \varepsilon / 2$.

## Main declarations

* `ProbabilityTheory.SheCore.integral_lineHeatKernel_sq`
* `ProbabilityTheory.SheCore.integral_Ioc_lineHeatKernel_sq`
* `ProbabilityTheory.SheCore.integral_Ioc_lineHeatKernel_sq_shift`
* `ProbabilityTheory.SheCore.integral_Ioc_lineHeatKernel_sub_space_sq_le`
* `ProbabilityTheory.SheCore.integral_Ioc_lineHeatKernel_sub_time_sq_le`
* `ProbabilityTheory.SheCore.integrable_Ioc_lineHeatKernel_sub_space_sq_exp`
* `ProbabilityTheory.SheCore.exists_weighted_green_space_increment_bound`
* `ProbabilityTheory.SheCore.integrable_Ioc_lineHeatKernel_sub_time_sq_exp`
* `ProbabilityTheory.SheCore.exists_weighted_green_time_increment_bound`
* `ProbabilityTheory.SheCore.exists_weighted_green_increment_bound`
* `ProbabilityTheory.SheCore.exists_lineHeatKernel_space_lip`
* `ProbabilityTheory.SheCore.exists_lineHeatKernel_time_lip`
* `ProbabilityTheory.SheCore.exists_narrowWedge_green_space_increment_bound`
* `ProbabilityTheory.SheCore.exists_narrowWedge_green_time_increment_bound`
* `ProbabilityTheory.SheCore.exists_narrowWedge_green_increment_bound`
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace ProbabilityTheory.SheCore

/-! ### Private Measurability, Integrability, and Algebraic Helpers -/

section Helpers

private lemma sq_sub_le_two_sq (a b : ℝ) : (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a + b)]

private lemma sq_add_le_two_sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma sq_add3_le (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

private lemma sq_sub_le_two_sq_add (a b c : ℝ) :
    (a - c) ^ 2 ≤ 2 * (a - b) ^ 2 + 2 * (b - c) ^ 2 := by
  rw [show a - c = (a - b) + (b - c) by ring]; nlinarith [sq_nonneg ((a - b) - (b - c))]

private lemma sq_sub_le_mul_sqrt {s t T : ℝ} (hst : s ≤ t) (hsT : t - s ≤ T) (hT : 0 ≤ T) :
    (t - s) ^ 2 ≤ T * Real.sqrt T * Real.sqrt (t - s) := by
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  rw [sq]; nth_rw 1 [← Real.mul_self_sqrt hts]
  calc Real.sqrt (t - s) * Real.sqrt (t - s) * (t - s)
    _ = (t - s) * Real.sqrt (t - s) * Real.sqrt (t - s) := by ring
    _ ≤ T * Real.sqrt T * Real.sqrt (t - s) := mul_le_mul_of_nonneg_right
        (mul_le_mul hsT (Real.sqrt_le_sqrt hsT) (Real.sqrt_nonneg _) hT) (Real.sqrt_nonneg _)

private lemma mul_le_abs_mul_of_mem_Icc {B R x : ℝ} (hx : x ∈ Icc (-R) R) : B * x ≤ |B| * R := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.mpr hx) (abs_nonneg B)

private lemma measurable_lineHeatKernel (α : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ lineHeatKernel α p.1 p.2) := by
  simp_rw [lineHeatKernel_def]
  by_cases hα : 0 < α
  · have hs : MeasurableSet {p : ℝ × ℝ | 0 < α ∧ 0 < p.1} := by
      simp only [hα, true_and]; exact measurableSet_lt measurable_const measurable_fst
    exact Measurable.ite hs (by fun_prop) measurable_const
  · simp [hα]

private lemma measurable_lineHeatKernel_shift (α t x : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ lineHeatKernel α (t - p.1) (x - p.2)) :=
  (measurable_lineHeatKernel α).comp
    ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd))

private lemma measurable_lineHeatKernel_slice (α u x : ℝ) :
    Measurable (fun y : ℝ ↦ lineHeatKernel α u (x - y)) :=
  (measurable_lineHeatKernel α).comp (measurable_const.prodMk (measurable_const.sub measurable_id))

private lemma measurable_lineHeatKernel_sub_sq_mul (α t₁ t₂ x₁ x₂ : ℝ)
    {w : ℝ → ℝ} (hw : Measurable w) :
    Measurable (fun p : ℝ × ℝ ↦
      (lineHeatKernel α (t₁ - p.1) (x₁ - p.2) - lineHeatKernel α (t₂ - p.1) (x₂ - p.2)) ^ 2 *
        w p.2) :=
  (((measurable_lineHeatKernel_shift α t₁ x₁).sub
    (measurable_lineHeatKernel_shift α t₂ x₂)).pow_const 2).mul (hw.comp measurable_snd)

private lemma lineHeatKernel_le_rpow {α u : ℝ} (hα : 0 < α) (hu : 0 < u) (z : ℝ) :
    lineHeatKernel α u z ≤ (2 * Real.pi * α * u) ^ (-(1 / 2 : ℝ)) := by
  rw [lineHeatKernel_of_pos hα hu]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

private lemma lineHeatKernel_sq_le_inv {α δ r : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hr : δ ≤ r)
    (y : ℝ) : lineHeatKernel α r y ^ 2 ≤ (2 * Real.pi * α * δ)⁻¹ := by
  have h1 := lineHeatKernel_le_rpow hα (hδ.trans_le hr) y
  have h2 : (2 * Real.pi * α * r) ^ (-(1 / 2 : ℝ)) ≤ (2 * Real.pi * α * δ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity)
      (mul_le_mul_of_nonneg_left hr (by positivity)) (by norm_num)
  have hsq : lineHeatKernel α r y ^ 2 ≤ ((2 * Real.pi * α * δ) ^ (-(1 / 2 : ℝ))) ^ 2 :=
    sq_le_sq' (by linarith [lineHeatKernel_nonneg α r y]) (h1.trans h2)
  refine hsq.trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num [Real.rpow_neg_one]

private lemma integral_le_integral_add {f g h : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (hh : Integrable h) (hle : ∀ y, f y ≤ g y + h y) :
    ∫ y, f y ≤ (∫ y, g y) + ∫ y, h y :=
  (integral_mono hf (hg.add hh) hle).trans_eq (integral_add hg hh)

private lemma integral_le_integral_add3 {f g₁ g₂ g₃ : ℝ → ℝ} (hf : Integrable f)
    (hg₁ : Integrable g₁) (hg₂ : Integrable g₂) (hg₃ : Integrable g₃)
    (hle : ∀ y, f y ≤ g₁ y + g₂ y + g₃ y) :
    ∫ y, f y ≤ (∫ y, g₁ y) + (∫ y, g₂ y) + ∫ y, g₃ y := by
  have h12 : Integrable (fun y ↦ g₁ y + g₂ y) := hg₁.add hg₂
  have h123 : Integrable (fun y ↦ g₁ y + g₂ y + g₃ y) := h12.add hg₃
  exact (integral_mono hf h123 hle).trans_eq (by rw [integral_add h12 hg₃, integral_add hg₁ hg₂])

private lemma setIntegral_Ioc_le_add {a b : ℝ} {f g h : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc a b)) (hg : IntegrableOn g (Ioc a b))
    (hh : IntegrableOn h (Ioc a b)) (hle : ∀ r ∈ Ioo a b, f r ≤ g r + h r) :
    ∫ r in Ioc a b, f r ≤ (∫ r in Ioc a b, g r) + ∫ r in Ioc a b, h r := by
  have hg' := hg.mono_set Ioo_subset_Ioc_self; have hh' := hh.mono_set Ioo_subset_Ioc_self
  have hgh : IntegrableOn (fun r ↦ g r + h r) (Ioo a b) := hg'.add hh'
  have h1 := setIntegral_mono_on (hf.mono_set Ioo_subset_Ioc_self) hgh measurableSet_Ioo hle
  rwa [integral_add hg' hh', ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo] at h1

private lemma setIntegral_Ioc_le_add3 {a b : ℝ} {f g₁ g₂ g₃ : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc a b)) (hg₁ : IntegrableOn g₁ (Ioc a b))
    (hg₂ : IntegrableOn g₂ (Ioc a b)) (hg₃ : IntegrableOn g₃ (Ioc a b))
    (hle : ∀ r ∈ Ioo a b, f r ≤ g₁ r + g₂ r + g₃ r) :
    ∫ r in Ioc a b, f r ≤
      (∫ r in Ioc a b, g₁ r) + (∫ r in Ioc a b, g₂ r) + ∫ r in Ioc a b, g₃ r := by
  have hg₁' := hg₁.mono_set Ioo_subset_Ioc_self; have hg₂' := hg₂.mono_set Ioo_subset_Ioc_self
  have hg₃' := hg₃.mono_set Ioo_subset_Ioc_self
  have h12 : IntegrableOn (fun r ↦ g₁ r + g₂ r) (Ioo a b) := hg₁'.add hg₂'
  have h123 : IntegrableOn (fun r ↦ g₁ r + g₂ r + g₃ r) (Ioo a b) := h12.add hg₃'
  have h1 := setIntegral_mono_on (hf.mono_set Ioo_subset_Ioc_self) h123 measurableSet_Ioo hle
  rwa [integral_add h12 hg₃', integral_add hg₁' hg₂', ← integral_Ioc_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo] at h1

private lemma lineHeatKernel_mul_exp {α u : ℝ} (hα : 0 < α) (hu : 0 < u) (x y B : ℝ) :
    lineHeatKernel α u (x - y) * Real.exp (B * y) =
      Real.exp (B * x + α * B ^ 2 * u / 2) * lineHeatKernel α u ((x + α * B * u) - y) := by
  rw [lineHeatKernel_of_pos hα hu, lineHeatKernel_of_pos hα hu]
  have hexp : -(x - y) ^ 2 / (2 * α * u) + B * y =
      (B * x + α * B ^ 2 * u / 2) + -((x + α * B * u) - y) ^ 2 / (2 * α * u) := by
    have hne : 2 * α * u ≠ 0 := by positivity
    field_simp; ring
  rw [mul_assoc, ← Real.exp_add, hexp, Real.exp_add]; ring

private lemma lineHeatKernel_sq_mul_exp_eq {α u : ℝ} (hα : 0 < α) (hu : 0 < u) (x y b : ℝ) :
    lineHeatKernel α u (x - y) ^ 2 * Real.exp (2 * b * y) =
      Real.exp (b * x + α * b ^ 2 * u / 2) ^ 2 *
        lineHeatKernel α u ((x + α * b * u) - y) ^ 2 := by
  have h := congrArg (· ^ 2) (lineHeatKernel_mul_exp hα hu x y b)
  simpa only [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat,
    show (2 : ℝ) * (b * y) = 2 * b * y by ring] using h

private lemma integral_lineHeatKernel_sq_shift {α u x c : ℝ} :
    ∫ y : ℝ, lineHeatKernel α u ((x + c) - y) ^ 2 = ∫ y : ℝ, lineHeatKernel α u (x - y) ^ 2 := by
  rw [← integral_add_right_eq_self (fun y ↦ lineHeatKernel α u ((x + c) - y) ^ 2) c]
  congr 1 with y; ring_nf

private lemma integral_lineHeatKernel_sub_shift {α u₁ u₂ x₁ x₂ c : ℝ} :
    ∫ y : ℝ, (lineHeatKernel α u₁ ((x₁ + c) - y) - lineHeatKernel α u₂ ((x₂ + c) - y)) ^ 2 =
      ∫ y : ℝ, (lineHeatKernel α u₁ (x₁ - y) - lineHeatKernel α u₂ (x₂ - y)) ^ 2 := by
  rw [← integral_add_right_eq_self (fun y ↦
    (lineHeatKernel α u₁ ((x₁ + c) - y) - lineHeatKernel α u₂ ((x₂ + c) - y)) ^ 2) c]
  congr 1 with y; ring_nf

private lemma integrableOn_Ioc_inv_sqrt_sub {a b c : ℝ} (hab : a ≤ b) :
    IntegrableOn (fun r : ℝ ↦ (c - r) ^ (-(1 / 2 : ℝ))) (Ioc a b) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  simpa only [sub_sub_cancel] using (intervalIntegral.intervalIntegrable_rpow'
    (r := -(1 / 2 : ℝ)) (by norm_num) (a := c - b) (b := c - a)).symm.comp_sub_left c

private lemma integral_Ioc_inv_sqrt {a : ℝ} (ha : 0 ≤ a) :
    ∫ r in Ioc (0 : ℝ) a, r ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt a := by
  rw [← intervalIntegral.integral_of_le ha, integral_rpow (Or.inl (by norm_num)),
    show -(1 / 2 : ℝ) + 1 = 1 / 2 by ring, Real.zero_rpow (by norm_num), sub_zero,
    ← Real.sqrt_eq_rpow]; ring

private lemma exp_mul_abs_le_add (A y : ℝ) :
    Real.exp (A * |y|) ≤ Real.exp (A * y) + Real.exp (-A * y) := by
  rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; linarith [Real.exp_pos (-A * y)]
  · rw [h, show A * -y = -A * y by ring]; linarith [Real.exp_pos (A * y)]

private lemma integrable_lineHeatKernel_sq {α : ℝ} (hα : 0 < α) (u x : ℝ) :
    Integrable (fun y : ℝ ↦ lineHeatKernel α u (x - y) ^ 2) := by
  by_cases hu : 0 < u
  · have hmem : MemLp (fun y : ℝ ↦ TauCeti.heatKernel (α * u / 2) (x - y)) 2 volume :=
      (TauCeti.memLp_heatKernel (E := ℝ) (by positivity)
        (q := 2)).comp_measurePreserving (volume.measurePreserving_sub_left x)
    refine ((memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem).congr
      (.of_forall fun y ↦ ?_)
    dsimp only; rw [lineHeatKernel_eq_tauCeti_heatKernel hα hu]
  · simp [lineHeatKernel_of_time_nonpos (not_lt.mp hu)]

private lemma integrable_lineHeatKernel_sq_mul_exp {α : ℝ} (hα : 0 < α) (u x b : ℝ) :
    Integrable (fun y : ℝ ↦ lineHeatKernel α u (x - y) ^ 2 * Real.exp (2 * b * y)) := by
  by_cases hu : 0 < u
  · have hcongr : (fun y : ℝ ↦ lineHeatKernel α u (x - y) ^ 2 * Real.exp (2 * b * y)) =
        fun y : ℝ ↦ Real.exp (b * x + α * b ^ 2 * u / 2) ^ 2 *
          lineHeatKernel α u ((x + α * b * u) - y) ^ 2 :=
      funext fun y ↦ lineHeatKernel_sq_mul_exp_eq hα hu x y b
    rw [hcongr]; exact (integrable_lineHeatKernel_sq hα u _).const_mul _
  · simp [lineHeatKernel_of_time_nonpos (not_lt.mp hu)]

private lemma integrable_lineHeatKernel_sq_exp {α A : ℝ} (hα : 0 < α) (u x : ℝ) :
    Integrable (fun y : ℝ ↦ lineHeatKernel α u (x - y) ^ 2 * Real.exp (A * |y|)) := by
  refine ((integrable_lineHeatKernel_sq_mul_exp hα u x (A / 2)).add
    (integrable_lineHeatKernel_sq_mul_exp hα u x (-(A / 2)))).mono' ?_ (.of_forall fun y ↦ ?_)
  · exact ((measurable_lineHeatKernel_slice α u x).pow_const 2 |>.mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul continuous_abs.measurable))
      ).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    calc lineHeatKernel α u (x - y) ^ 2 * Real.exp (A * |y|)
      _ ≤ lineHeatKernel α u (x - y) ^ 2 * (Real.exp (A * y) + Real.exp (-A * y)) :=
          mul_le_mul_of_nonneg_left (exp_mul_abs_le_add A y) (sq_nonneg _)
      _ = _ := by dsimp only [Pi.add_apply]; ring_nf

private lemma integrable_lineHeatKernel_sub_sq_mul {α : ℝ} {w : ℝ → ℝ} (hw : Measurable w)
    (hw_nn : ∀ y, 0 ≤ w y) {u v x x' : ℝ}
    (hu : Integrable (fun y : ℝ ↦ lineHeatKernel α u (x - y) ^ 2 * w y))
    (hv : Integrable (fun y : ℝ ↦ lineHeatKernel α v (x' - y) ^ 2 * w y)) :
    Integrable (fun y : ℝ ↦
      (lineHeatKernel α u (x - y) - lineHeatKernel α v (x' - y)) ^ 2 * w y) := by
  refine ((hu.const_mul 2).add (hv.const_mul 2)).mono'
    ((((measurable_lineHeatKernel_slice α u x).sub
      (measurable_lineHeatKernel_slice α v x')).pow_const 2).mul hw).aestronglyMeasurable
    (.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hw_nn y))]
  have hmul := mul_le_mul_of_nonneg_right
    (sq_sub_le_two_sq (lineHeatKernel α u (x - y)) (lineHeatKernel α v (x' - y))) (hw_nn y)
  dsimp only [Pi.add_apply]; linarith

private lemma integrable_lineHeatKernel_sub_sq_exp {α A : ℝ} (hα : 0 < α) (u v x x' : ℝ) :
    Integrable (fun y : ℝ ↦
      (lineHeatKernel α u (x - y) - lineHeatKernel α v (x' - y)) ^ 2 * Real.exp (A * |y|)) :=
  integrable_lineHeatKernel_sub_sq_mul
    (Real.continuous_exp.measurable.comp (measurable_const.mul continuous_abs.measurable))
    (fun _ ↦ (Real.exp_pos _).le)
    (integrable_lineHeatKernel_sq_exp hα u x) (integrable_lineHeatKernel_sq_exp hα v x')

private lemma integrable_lineHeatKernel_sub_sq {α : ℝ} (hα : 0 < α) (u v x x' : ℝ) :
    Integrable (fun y : ℝ ↦ (lineHeatKernel α u (x - y) - lineHeatKernel α v (x' - y)) ^ 2) := by
  simpa using integrable_lineHeatKernel_sub_sq_exp hα u v x x' (A := 0)

private lemma integrable_lineHeatKernel_sub_sq_mul_exp {α : ℝ} (hα : 0 < α) (u v x x' b : ℝ) :
    Integrable (fun y : ℝ ↦
      (lineHeatKernel α u (x - y) - lineHeatKernel α v (x' - y)) ^ 2 * Real.exp (2 * b * y)) :=
  integrable_lineHeatKernel_sub_sq_mul
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
    (fun _ ↦ (Real.exp_pos _).le)
    (integrable_lineHeatKernel_sq_mul_exp hα u x b)
    (integrable_lineHeatKernel_sq_mul_exp hα v x' b)

private lemma abs_exp_sub_exp_mul_le {B R x x' : ℝ} (hx : x ∈ Icc (-R) R) (hx' : x' ∈ Icc (-R) R) :
    |Real.exp (B * x) - Real.exp (B * x')| ≤ |B| * Real.exp (|B| * R) * |x - x'| := by
  have h := (convex_Icc (-R) R).norm_image_sub_le_of_norm_deriv_le
    (f := fun z : ℝ ↦ Real.exp (B * z)) (C := |B| * Real.exp (|B| * R))
    (fun z _ ↦ Real.differentiable_exp.differentiableAt.comp z
      ((differentiableAt_const B).mul differentiableAt_id))
    (fun z hz ↦ ?_) hx' hx
  · simpa only [Real.norm_eq_abs] using h
  · have hd : HasDerivAt (fun w : ℝ ↦ Real.exp (B * w)) (B * Real.exp (B * z)) z := by
      simpa only [id_eq, mul_one, mul_comm (Real.exp _)] using ((hasDerivAt_id z).const_mul B).exp
    rw [hd.deriv, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_abs_mul_of_mem_Icc hz))
      (abs_nonneg B)

end Helpers

/-! ### Scaling Bridges from `DalangRegularity` to `lineHeatKernel` -/

section ScalingBridges

/-- Squared $L^2(\mathbb{R})$ norm of the shifted diffusivity-$\alpha$ heat kernel: for
$\alpha > 0$, $u > 0$, and $x \in \mathbb{R}$,
$\int_{\mathbb{R}} G_\alpha(u, x - y)^2\,\mathrm{d}y = (4\pi \alpha u)^{-1/2}$. -/
theorem integral_lineHeatKernel_sq {α u : ℝ} (hα : 0 < α) (hu : 0 < u) (x : ℝ) :
    ∫ y : ℝ, lineHeatKernel α u (x - y) ^ 2 = (4 * Real.pi * α * u) ^ (-(1 / 2 : ℝ)) := by
  have hcongr : (fun y : ℝ ↦ lineHeatKernel α u (x - y) ^ 2) =
      fun y : ℝ ↦ TauCeti.heatKernel (α * u / 2) (x - y) ^ 2 := by
    ext y; rw [lineHeatKernel_eq_tauCeti_heatKernel hα hu]
  rw [hcongr, ProbabilityTheory.integral_heatKernel_sq (by positivity) x,
    show 8 * Real.pi * (α * u / 2) = 4 * Real.pi * α * u by ring, Real.sqrt_eq_rpow,
    one_div, Real.rpow_neg (by positivity)]

/-- Shifted space-time $L^2((s, t] \times \mathbb{R})$ energy of `lineHeatKernel α`: for
$\alpha > 0$, $s \le t$, and $x \in \mathbb{R}$,
$\int_{(s, t]} \int_{\mathbb{R}} G_\alpha(t - r, x - y)^2\,\mathrm{d}y\,\mathrm{d}r =
\sqrt{(t - s) / (\pi \alpha)}$. -/
theorem integral_Ioc_lineHeatKernel_sq_shift {α s t : ℝ} (hα : 0 < α) (hst : s ≤ t) (x : ℝ) :
    ∫ r in Ioc s t, ∫ y : ℝ, lineHeatKernel α (t - r) (x - y) ^ 2 =
      Real.sqrt ((t - s) / (Real.pi * α)) := by
  have hcongr : ∫ r in Ioc s t, ∫ y : ℝ, lineHeatKernel α (t - r) (x - y) ^ 2 =
      ∫ r in Ioc s t, (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * (t - r) ^ (-(1 / 2 : ℝ)) := by
    rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have htr : 0 < t - r := sub_pos.mpr hr.2
    rw [integral_lineHeatKernel_sq hα htr x,
      show 4 * Real.pi * α * (t - r) = (4 * Real.pi * α) * (t - r) by ring,
      Real.mul_rpow (by positivity) htr.le]
  rw [hcongr, ← intervalIntegral.integral_of_le hst, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) t, sub_self,
    integral_rpow (Or.inl (by norm_num)), show -(1 / 2 : ℝ) + 1 = 1 / 2 by ring,
    Real.zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow]
  have h4 : (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) = 1 / (2 * Real.sqrt (Real.pi * α)) := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, one_div,
      show 4 * Real.pi * α = 2 ^ 2 * (Real.pi * α) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [h4, Real.sqrt_div (sub_nonneg.mpr hst), Real.sqrt_mul Real.pi_pos.le]; field_simp

/-- Space-time $L^2((0, t] \times \mathbb{R})$ energy of `lineHeatKernel α`: for $\alpha > 0$,
$t \ge 0$, and $x \in \mathbb{R}$,
$\int_{(0, t]} \int_{\mathbb{R}} G_\alpha(t - r, x - y)^2\,\mathrm{d}y\,\mathrm{d}r =
\sqrt{t / (\pi \alpha)}$. -/
theorem integral_Ioc_lineHeatKernel_sq {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (x : ℝ) :
    ∫ r in Ioc (0 : ℝ) t, ∫ y : ℝ, lineHeatKernel α (t - r) (x - y) ^ 2 =
      Real.sqrt (t / (Real.pi * α)) := by
  simpa using integral_Ioc_lineHeatKernel_sq_shift hα ht x

/-- Spatial $L^2((0, t] \times \mathbb{R})$ Green increment bound for `lineHeatKernel α`: for
$\alpha > 0$, $t \ge 0$, and $x, x' \in \mathbb{R}$,
$\int_{(0, t]} \int_{\mathbb{R}} (G_\alpha(t - r, x - y) - G_\alpha(t - r, x' - y))^2\,
\mathrm{d}y\,\mathrm{d}r \le \frac{9}{2\alpha\sqrt{2\pi}} |x - x'|$. -/
theorem integral_Ioc_lineHeatKernel_sub_space_sq_le {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t)
    (x x' : ℝ) :
    ∫ r in Ioc (0 : ℝ) t, ∫ y : ℝ,
        (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (t - r) (x' - y)) ^ 2 ≤
      (9 / (2 * α * Real.sqrt (2 * Real.pi))) * |x - x'| := by
  let g : ℝ → ℝ := fun u ↦ ∫ y : ℝ, (TauCeti.heatKernel (α * t / 2 - u) (x - y) -
    TauCeti.heatKernel (α * t / 2 - u) (x' - y)) ^ 2
  have hcongr : ∫ r in Ioc (0 : ℝ) t, ∫ y : ℝ,
        (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (t - r) (x' - y)) ^ 2 =
      ∫ r in Ioc (0 : ℝ) t, g ((α / 2) * r) := by
    rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have htr : 0 < t - r := sub_pos.mpr hr.2
    simp only [g]; congr 1 with y
    rw [lineHeatKernel_eq_tauCeti_heatKernel hα htr, lineHeatKernel_eq_tauCeti_heatKernel hα htr,
      show α * (t - r) / 2 = α * t / 2 - α / 2 * r by ring]
  have hcov : ∫ r in Ioc (0 : ℝ) t, g ((α / 2) * r) =
      (2 / α) * ProbabilityTheory.sheSpatialIncrementEnergy (α * t / 2) x x' := by
    rw [← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_comp_mul_left g (by positivity : α / 2 ≠ 0), mul_zero,
      show α / 2 * t = α * t / 2 by ring, smul_eq_mul,
      intervalIntegral.integral_of_le (by positivity : 0 ≤ α * t / 2),
      ProbabilityTheory.sheSpatialIncrementEnergy_def, inv_div]
  rw [hcongr, hcov]
  have hbound :=
    ProbabilityTheory.sheSpatialIncrementEnergy_le (t := α * t / 2) (by positivity) x x'
  calc (2 / α) * ProbabilityTheory.sheSpatialIncrementEnergy (α * t / 2) x x'
    _ ≤ (2 / α) * ((9 / (4 * Real.sqrt (2 * Real.pi))) * |x - x'|) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = (9 / (2 * α * Real.sqrt (2 * Real.pi))) * |x - x'| := by ring

/-- Temporal $L^2((0, t] \times \mathbb{R})$ Green increment bound for `lineHeatKernel α`: for
$\alpha > 0$, $0 \le s \le t$, and $x \in \mathbb{R}$,
$\int_{(0, s]} \int_{\mathbb{R}} (G_\alpha(t - r, x - y) - G_\alpha(s - r, x - y))^2\,
\mathrm{d}y\,\mathrm{d}r + \int_{(s, t]} \int_{\mathbb{R}} G_\alpha(t - r, x - y)^2\,
\mathrm{d}y\,\mathrm{d}r \le \sqrt{2 / (\pi \alpha)} \sqrt{t - s}$. -/
theorem integral_Ioc_lineHeatKernel_sub_time_sq_le {α s t : ℝ} (hα : 0 < α) (hs : 0 ≤ s)
    (hst : s ≤ t) (x : ℝ) :
    (∫ r in Ioc (0 : ℝ) s, ∫ y : ℝ,
        (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (s - r) (x - y)) ^ 2) +
      (∫ r in Ioc s t, ∫ y : ℝ, lineHeatKernel α (t - r) (x - y) ^ 2) ≤
      (Real.sqrt (2 / (Real.pi * α))) * Real.sqrt (t - s) := by
  let g₁ : ℝ → ℝ := fun u ↦ ∫ y : ℝ, (TauCeti.heatKernel (α * t / 2 - u) (x - y) -
    TauCeti.heatKernel (α * s / 2 - u) (x - y)) ^ 2
  let g₂ : ℝ → ℝ := fun u ↦ ∫ y : ℝ, TauCeti.heatKernel (α * t / 2 - u) (x - y) ^ 2
  have h1 : ∫ r in Ioc (0 : ℝ) s, ∫ y : ℝ,
        (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (s - r) (x - y)) ^ 2 =
      (2 / α) * ∫ u in Ioc 0 (α * s / 2), g₁ u := by
    have hc : ∫ r in Ioc (0 : ℝ) s, ∫ y : ℝ,
          (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (s - r) (x - y)) ^ 2 =
        ∫ r in Ioc (0 : ℝ) s, g₁ ((α / 2) * r) := by
      rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      have hsr : 0 < s - r := sub_pos.mpr hr.2
      simp only [g₁]; congr 1 with y
      rw [lineHeatKernel_eq_tauCeti_heatKernel hα (lt_of_lt_of_le hsr (sub_le_sub_right hst r)),
        lineHeatKernel_eq_tauCeti_heatKernel hα hsr,
        show α * (t - r) / 2 = α * t / 2 - α / 2 * r by ring,
        show α * (s - r) / 2 = α * s / 2 - α / 2 * r by ring]
    rw [hc, ← intervalIntegral.integral_of_le hs,
      intervalIntegral.integral_comp_mul_left g₁ (by positivity : α / 2 ≠ 0), mul_zero,
      show α / 2 * s = α * s / 2 by ring, smul_eq_mul,
      intervalIntegral.integral_of_le (by positivity : 0 ≤ α * s / 2), inv_div]
  have h2 : ∫ r in Ioc s t, ∫ y : ℝ, lineHeatKernel α (t - r) (x - y) ^ 2 =
      (2 / α) * ∫ u in Ioc (α * s / 2) (α * t / 2), g₂ u := by
    have hc : ∫ r in Ioc s t, ∫ y : ℝ, lineHeatKernel α (t - r) (x - y) ^ 2 =
        ∫ r in Ioc s t, g₂ ((α / 2) * r) := by
      rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      simp only [g₂]; congr 1 with y
      rw [lineHeatKernel_eq_tauCeti_heatKernel hα (sub_pos.mpr hr.2),
        show α * (t - r) / 2 = α * t / 2 - α / 2 * r by ring]
    rw [hc, ← intervalIntegral.integral_of_le hst,
      intervalIntegral.integral_comp_mul_left g₂ (by positivity : α / 2 ≠ 0),
      show α / 2 * s = α * s / 2 by ring, show α / 2 * t = α * t / 2 by ring, smul_eq_mul,
      intervalIntegral.integral_of_le (by nlinarith : α * s / 2 ≤ α * t / 2), inv_div]
  rw [h1, h2, ← mul_add, ← ProbabilityTheory.sheTemporalIncrementEnergy_def]
  have hbound := ProbabilityTheory.sheTemporalIncrementEnergy_le
    (s := α * s / 2) (t := α * t / 2) (by positivity) (by nlinarith) x
  calc (2 / α) * ProbabilityTheory.sheTemporalIncrementEnergy (α * s / 2) (α * t / 2) x
    _ ≤ (2 / α) * (Real.sqrt (α * t / 2 - α * s / 2) / Real.sqrt Real.pi) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = (Real.sqrt (2 / (Real.pi * α))) * Real.sqrt (t - s) := by
        rw [show α * t / 2 - α * s / 2 = (α / 2) * (t - s) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_div hα.le 2,
          Real.sqrt_div (by positivity), Real.sqrt_mul Real.pi_pos.le]
        have hsqα : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        field_simp; rw [hsqα, hsq2]; ring

end ScalingBridges

/-! ### Exponentially Weighted Space-Time Green Increment Bounds -/

section WeightedIncrements

private lemma integral_lineHeatKernel_sq_exp_pt_le {α a t r A : ℝ} (hα : 0 < α)
    (har : a ≤ r) (hrt : 0 < t - r) (hA : 0 ≤ A) (x : ℝ) :
    ∫ y : ℝ, lineHeatKernel α (t - r) (x - y) ^ 2 * Real.exp (A * |y|) ≤
      2 * Real.exp (A * |x| + α * (A / 2) ^ 2 * (t - a)) *
        (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * (t - r) ^ (-(1 / 2 : ℝ)) := by
  let B : ℝ := A / 2; let M : ℝ := Real.exp (A * |x| + α * B ^ 2 * (t - a))
  have hB : 0 ≤ B := by positivity
  have hpt : ∀ b : ℝ, |b| ≤ B →
      ∫ y : ℝ, lineHeatKernel α (t - r) (x - y) ^ 2 * Real.exp (2 * b * y) ≤
        M * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * (t - r) ^ (-(1 / 2 : ℝ)) := fun b hb ↦ by
    have hcongr : (fun y : ℝ ↦ lineHeatKernel α (t - r) (x - y) ^ 2 * Real.exp (2 * b * y)) =
        fun y : ℝ ↦ Real.exp (b * x + α * b ^ 2 * (t - r) / 2) ^ 2 *
          lineHeatKernel α (t - r) ((x + α * b * (t - r)) - y) ^ 2 :=
      funext fun y ↦ lineHeatKernel_sq_mul_exp_eq hα hrt x y b
    rw [hcongr, MeasureTheory.integral_const_mul, integral_lineHeatKernel_sq hα hrt,
      show 4 * Real.pi * α * (t - r) = (4 * Real.pi * α) * (t - r) by ring,
      Real.mul_rpow (by positivity) hrt.le, ← Real.exp_nat_mul]
    have hexp_le : Real.exp ((2 : ℕ) * (b * x + α * b ^ 2 * (t - r) / 2)) ≤ M := by
      refine Real.exp_le_exp.mpr ?_
      have hbx : 2 * b * x ≤ A * |x| := by
        calc 2 * b * x ≤ |2 * b * x| := le_abs_self _
          _ = 2 * |b| * |x| := by rw [abs_mul, abs_mul, abs_of_pos two_pos]
          _ ≤ 2 * B * |x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg x)
          _ = A * |x| := by dsimp only [B]; ring
      have hb2 : b ^ 2 ≤ B ^ 2 := by rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
      have hquad := mul_le_mul (mul_le_mul_of_nonneg_left hb2 hα.le) (sub_le_sub_left har t)
        hrt.le (by positivity)
      push_cast; linarith
    calc _ ≤ M * ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * (t - r) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_right hexp_le (by positivity)
      _ = _ := by ring
  have hle_int := integral_le_integral_add (integrable_lineHeatKernel_sq_exp hα (t - r) x)
    (integrable_lineHeatKernel_sq_mul_exp hα (t - r) x B)
    (integrable_lineHeatKernel_sq_mul_exp hα (t - r) x (-B)) fun y ↦ by
    calc lineHeatKernel α (t - r) (x - y) ^ 2 * Real.exp (A * |y|)
      _ ≤ lineHeatKernel α (t - r) (x - y) ^ 2 * (Real.exp (A * y) + Real.exp (-A * y)) :=
          mul_le_mul_of_nonneg_left (exp_mul_abs_le_add A y) (sq_nonneg _)
      _ = _ := by simp only [B]; ring_nf
  linarith [hpt B (le_of_eq (abs_of_nonneg hB)), hpt (-B) (by rw [abs_neg, abs_of_nonneg hB])]

private lemma integrableOn_Ioc_lineHeatKernel_sq_exp {α a b t A : ℝ} (hα : 0 < α)
    (hab : a ≤ b) (hbt : b ≤ t) (hA : 0 ≤ A) (x : ℝ) :
    IntegrableOn (fun r : ℝ ↦ ∫ y : ℝ, lineHeatKernel α (t - r) (x - y) ^ 2 * Real.exp (A * |y|))
      (Ioc a b) := by
  have hm : Measurable (fun p : ℝ × ℝ ↦
      lineHeatKernel α (t - p.1) (x - p.2) ^ 2 * Real.exp (A * |p.2|)) :=
    ((measurable_lineHeatKernel_shift α t x).pow_const 2).mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul (continuous_abs.measurable.comp measurable_snd)))
  refine ((integrableOn_Ioc_inv_sqrt_sub hab (c := t)).const_mul
    (2 * Real.exp (A * |x| + α * (A / 2) ^ 2 * (t - a)) * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)))
    ).mono' hm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  by_cases hlt : r < t
  · exact integral_lineHeatKernel_sq_exp_pt_le hα hr.1.le (sub_pos.mpr hlt) hA x
  · have htr0 : 0 ≤ t - r := by linarith [hr.2, hbt]
    have htr_le : t - r ≤ 0 := by linarith
    simp only [lineHeatKernel_of_time_nonpos htr_le, zero_pow (by norm_num : 2 ≠ 0), zero_mul,
      integral_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg htr0 _)

private lemma integrableOn_Ioc_lineHeatKernel_sq {α a b t : ℝ} (hα : 0 < α)
    (hab : a ≤ b) (hbt : b ≤ t) (x : ℝ) :
    IntegrableOn (fun r : ℝ ↦ ∫ y : ℝ, lineHeatKernel α (t - r) (x - y) ^ 2) (Ioc a b) := by
  simpa using integrableOn_Ioc_lineHeatKernel_sq_exp hα hab hbt le_rfl x (A := 0)

private lemma integrableOn_Ioc_lineHeatKernel_sub_sq_exp {α a b t₁ t₂ A : ℝ} (hα : 0 < α)
    (hab : a ≤ b) (hb1 : b ≤ t₁) (hb2 : b ≤ t₂) (hA : 0 ≤ A) (x₁ x₂ : ℝ) :
    IntegrableOn (fun r : ℝ ↦ ∫ y : ℝ,
      (lineHeatKernel α (t₁ - r) (x₁ - y) - lineHeatKernel α (t₂ - r) (x₂ - y)) ^ 2 *
        Real.exp (A * |y|)) (Ioc a b) := by
  have hm := measurable_lineHeatKernel_sub_sq_mul α t₁ t₂ x₁ x₂ (w := fun y ↦ Real.exp (A * |y|))
    (Real.continuous_exp.measurable.comp (measurable_const.mul continuous_abs.measurable))
  refine (((integrableOn_Ioc_lineHeatKernel_sq_exp hα hab hb1 hA x₁).const_mul 2).add
    ((integrableOn_Ioc_lineHeatKernel_sq_exp hα hab hb2 hA x₂).const_mul 2)).mono'
    hm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r _
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  dsimp only [Pi.add_apply]
  simpa only [MeasureTheory.integral_const_mul] using
    integral_le_integral_add (integrable_lineHeatKernel_sub_sq_exp hα (t₁ - r) (t₂ - r) x₁ x₂)
      ((integrable_lineHeatKernel_sq_exp hα (t₁ - r) x₁).const_mul 2)
      ((integrable_lineHeatKernel_sq_exp hα (t₂ - r) x₂).const_mul 2) fun y ↦ by
        have hmul := mul_le_mul_of_nonneg_right (sq_sub_le_two_sq
          (lineHeatKernel α (t₁ - r) (x₁ - y)) (lineHeatKernel α (t₂ - r) (x₂ - y)))
          (Real.exp_pos (A * |y|)).le
        linarith

private lemma integrableOn_Ioc_lineHeatKernel_sub_sq {α a b t₁ t₂ : ℝ} (hα : 0 < α)
    (hab : a ≤ b) (hb1 : b ≤ t₁) (hb2 : b ≤ t₂) (x₁ x₂ : ℝ) :
    IntegrableOn (fun r : ℝ ↦ ∫ y : ℝ,
      (lineHeatKernel α (t₁ - r) (x₁ - y) - lineHeatKernel α (t₂ - r) (x₂ - y)) ^ 2) (Ioc a b) := by
  simpa using integrableOn_Ioc_lineHeatKernel_sub_sq_exp hα hab hb1 hb2 le_rfl x₁ x₂ (A := 0)

private lemma integrableOn_Ioc_lineHeatKernel_sq_mul_exp {α a b t : ℝ} (hα : 0 < α)
    (hab : a ≤ b) (hbt : b ≤ t) (x b₀ : ℝ) :
    IntegrableOn (fun r : ℝ ↦ ∫ y : ℝ,
      lineHeatKernel α (t - r) (x - y) ^ 2 * Real.exp (2 * b₀ * y)) (Ioc a b) := by
  have hm : Measurable (fun p : ℝ × ℝ ↦
      lineHeatKernel α (t - p.1) (x - p.2) ^ 2 * Real.exp (2 * b₀ * p.2)) :=
    ((measurable_lineHeatKernel_shift α t x).pow_const 2).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd))
  refine (integrableOn_Ioc_lineHeatKernel_sq_exp hα hab hbt (by positivity : 0 ≤ 2 * |b₀|) x).mono'
    hm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r _
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  refine integral_mono (integrable_lineHeatKernel_sq_mul_exp hα (t - r) x b₀)
    (integrable_lineHeatKernel_sq_exp hα (t - r) x) fun y ↦
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      calc 2 * b₀ * y ≤ |2 * b₀ * y| := le_abs_self _
        _ = 2 * |b₀| * |y| := by rw [abs_mul, abs_mul, abs_of_pos two_pos])) (sq_nonneg _)

private lemma integrableOn_Ioc_lineHeatKernel_sub_sq_mul_exp {α a b t₁ t₂ : ℝ} (hα : 0 < α)
    (hab : a ≤ b) (hb1 : b ≤ t₁) (hb2 : b ≤ t₂) (x₁ x₂ b₀ : ℝ) :
    IntegrableOn (fun r : ℝ ↦ ∫ y : ℝ,
      (lineHeatKernel α (t₁ - r) (x₁ - y) - lineHeatKernel α (t₂ - r) (x₂ - y)) ^ 2 *
        Real.exp (2 * b₀ * y)) (Ioc a b) := by
  have hm := measurable_lineHeatKernel_sub_sq_mul α t₁ t₂ x₁ x₂
    (w := fun y ↦ Real.exp (2 * b₀ * y))
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  refine (integrableOn_Ioc_lineHeatKernel_sub_sq_exp hα hab hb1 hb2
    (by positivity : 0 ≤ 2 * |b₀|) x₁ x₂).mono'
    hm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r _
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  refine integral_mono (integrable_lineHeatKernel_sub_sq_mul_exp hα (t₁ - r) (t₂ - r) x₁ x₂ b₀)
    (integrable_lineHeatKernel_sub_sq_exp hα (t₁ - r) (t₂ - r) x₁ x₂) fun y ↦
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      calc 2 * b₀ * y ≤ |2 * b₀ * y| := le_abs_self _
        _ = 2 * |b₀| * |y| := by rw [abs_mul, abs_mul, abs_of_pos two_pos])) (sq_nonneg _)

private lemma integral_Ioc_mul_exp_abs_le_add {a b A : ℝ} (f : ℝ → ℝ → ℝ)
    (hf_int : IntegrableOn (fun r ↦ ∫ y, f r y ^ 2 * Real.exp (A * |y|)) (Ioc a b))
    (hm_pos : IntegrableOn (fun r ↦ ∫ y, f r y ^ 2 * Real.exp (2 * (A / 2) * y)) (Ioc a b))
    (hm_neg : IntegrableOn (fun r ↦ ∫ y, f r y ^ 2 * Real.exp (2 * (-(A / 2)) * y)) (Ioc a b))
    (hy_int : ∀ r ∈ Ioo a b, Integrable (fun y ↦ f r y ^ 2 * Real.exp (A * |y|)))
    (hy_pos : ∀ r ∈ Ioo a b, Integrable (fun y ↦ f r y ^ 2 * Real.exp (2 * (A / 2) * y)))
    (hy_neg : ∀ r ∈ Ioo a b, Integrable (fun y ↦ f r y ^ 2 * Real.exp (2 * (-(A / 2)) * y))) :
    ∫ r in Ioc a b, ∫ y : ℝ, f r y ^ 2 * Real.exp (A * |y|) ≤
      (∫ r in Ioc a b, ∫ y : ℝ, f r y ^ 2 * Real.exp (2 * (A / 2) * y)) +
      (∫ r in Ioc a b, ∫ y : ℝ, f r y ^ 2 * Real.exp (2 * (-(A / 2)) * y)) := by
  refine setIntegral_Ioc_le_add hf_int hm_pos hm_neg fun r hr ↦
    integral_le_integral_add (hy_int r hr) (hy_pos r hr) (hy_neg r hr) fun y ↦ ?_
  calc f r y ^ 2 * Real.exp (A * |y|)
    _ ≤ f r y ^ 2 * (Real.exp (A * y) + Real.exp (-A * y)) :=
        mul_le_mul_of_nonneg_left (exp_mul_abs_le_add A y) (sq_nonneg _)
    _ = _ := by ring_nf

/-- Integrability of the $\exp(A|y|)$-weighted spatial Green increment energy on $(0, t]$ for
$\alpha > 0$, $t \ge 0$, $A \ge 0$, and $x, x' \in \mathbb{R}$. -/
theorem integrable_Ioc_lineHeatKernel_sub_space_sq_exp {α t A : ℝ} (hα : 0 < α) (ht : 0 ≤ t)
    (hA : 0 ≤ A) (x x' : ℝ) :
    IntegrableOn (fun r : ℝ ↦ ∫ y : ℝ,
      (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (t - r) (x' - y)) ^ 2 *
        Real.exp (A * |y|)) (Ioc 0 t) :=
  integrableOn_Ioc_lineHeatKernel_sub_sq_exp hα ht le_rfl le_rfl hA x x'

private lemma integral_lineHeatKernel_sub_space_sq_mul_exp_pt
    {α T R u x x' B : ℝ} (hα : 0 < α) (hu : 0 < u) (huT : u ≤ T)
    (hx : x ∈ Icc (-R) R) (hx' : x' ∈ Icc (-R) R) :
    ∫ y : ℝ, (lineHeatKernel α u (x - y) - lineHeatKernel α u (x' - y)) ^ 2 *
        Real.exp (2 * B * y) ≤
      2 * Real.exp (|B| * R + α * B ^ 2 * T / 2) ^ 2 *
        (∫ y : ℝ, (lineHeatKernel α u (x - y) - lineHeatKernel α u (x' - y)) ^ 2) +
      2 * (Real.exp (|B| * R + α * B ^ 2 * T / 2) * |B| * |x - x'|) ^ 2 *
        (∫ y : ℝ, lineHeatKernel α u (x' - y) ^ 2) := by
  let M : ℝ := Real.exp (|B| * R + α * B ^ 2 * T / 2)
  let Ex : ℝ → ℝ := fun z ↦ Real.exp (B * z + α * B ^ 2 * u / 2)
  have hαB : 0 ≤ α * B ^ 2 := by positivity
  have hEx_le : Ex x ≤ M :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_abs_mul_of_mem_Icc (B := B) hx])
  have hEx_sub : |Ex x - Ex x'| ≤ M * |B| * |x - x'| := by
    have hfac : Ex x - Ex x' = Real.exp (α * B ^ 2 * u / 2) *
        (Real.exp (B * x) - Real.exp (B * x')) := by simp only [Ex, Real.exp_add]; ring
    rw [hfac, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc _ ≤ Real.exp (α * B ^ 2 * T / 2) * (|B| * Real.exp (|B| * R) * |x - x'|) :=
          mul_le_mul (Real.exp_le_exp.mpr (by nlinarith)) (abs_exp_sub_exp_mul_le hx hx')
            (abs_nonneg _) (Real.exp_pos _).le
      _ = M * |B| * |x - x'| := by simp only [M, Real.exp_add]; ring
  have hm := integral_le_integral_add (integrable_lineHeatKernel_sub_sq_mul_exp hα u u x x' B)
    ((integrable_lineHeatKernel_sub_sq hα u u (x + α * B * u) (x' + α * B * u)).const_mul
      (2 * M ^ 2))
    ((integrable_lineHeatKernel_sq hα u (x' + α * B * u)).const_mul
      (2 * (M * |B| * |x - x'|) ^ 2)) fun y ↦ by
    have hid : (lineHeatKernel α u (x - y) - lineHeatKernel α u (x' - y)) * Real.exp (B * y) =
        Ex x * (lineHeatKernel α u ((x + α * B * u) - y) -
          lineHeatKernel α u ((x' + α * B * u) - y)) +
        (Ex x - Ex x') * lineHeatKernel α u ((x' + α * B * u) - y) := by
      rw [sub_mul, lineHeatKernel_mul_exp hα hu x y B, lineHeatKernel_mul_exp hα hu x' y B]
      dsimp only [Ex]; ring
    have hsq : (lineHeatKernel α u (x - y) - lineHeatKernel α u (x' - y)) ^ 2 *
          Real.exp (2 * B * y) =
        ((lineHeatKernel α u (x - y) - lineHeatKernel α u (x' - y)) * Real.exp (B * y)) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
    have ha := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.exp_pos _).le hEx_le 2)
      (sq_nonneg (lineHeatKernel α u ((x + α * B * u) - y) -
        lineHeatKernel α u ((x' + α * B * u) - y)))
    have hb := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) hEx_sub 2)
      (sq_nonneg (lineHeatKernel α u ((x' + α * B * u) - y)))
    rw [← mul_pow] at ha; rw [sq_abs, ← mul_pow] at hb
    have hstep := sq_add_le_two_sq
      (Ex x * (lineHeatKernel α u ((x + α * B * u) - y) -
        lineHeatKernel α u ((x' + α * B * u) - y)))
      ((Ex x - Ex x') * lineHeatKernel α u ((x' + α * B * u) - y))
    rw [hsq, hid]; linarith
  rwa [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    integral_lineHeatKernel_sub_shift, integral_lineHeatKernel_sq_shift] at hm

private lemma integral_Ioc_lineHeatKernel_sub_space_sq_mul_exp_le
    {α T R t x x' B : ℝ} (hα : 0 < α) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hx : x ∈ Icc (-R) R) (hx' : x' ∈ Icc (-R) R) :
    ∫ r in Ioc (0 : ℝ) t, ∫ y : ℝ,
        (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (t - r) (x' - y)) ^ 2 *
          Real.exp (2 * B * y) ≤
      (2 * Real.exp (2 * (|B| * R + α * B ^ 2 * T / 2)) *
        (9 / (2 * α * Real.sqrt (2 * Real.pi)) +
          B ^ 2 * (2 * R) * (T / (Real.pi * α)) ^ (1 / 2 : ℝ))) * |x - x'| := by
  have hT : 0 ≤ T := ht0.trans htT; have hR : 0 ≤ R := by linarith [hx.1, hx.2]
  let M : ℝ := Real.exp (|B| * R + α * B ^ 2 * T / 2)
  have hM2 : M ^ 2 = Real.exp (2 * (|B| * R + α * B ^ 2 * T / 2)) := by
    simp only [M, ← Real.exp_nat_mul]; push_cast; ring_nf
  have hmono := setIntegral_Ioc_le_add
    (integrableOn_Ioc_lineHeatKernel_sub_sq_mul_exp hα ht0 le_rfl le_rfl x x' B)
    ((integrableOn_Ioc_lineHeatKernel_sub_sq hα ht0 le_rfl le_rfl x x').const_mul (2 * M ^ 2))
    ((integrableOn_Ioc_lineHeatKernel_sq hα ht0 le_rfl x').const_mul
      (2 * (M * |B| * |x - x'|) ^ 2))
    fun r hr ↦ integral_lineHeatKernel_sub_space_sq_mul_exp_pt hα (sub_pos.mpr hr.2)
      (by linarith [hr.1]) hx hx'
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
  have hsqrt_t : Real.sqrt (t / (Real.pi * α)) ≤ (T / (Real.pi * α)) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right htT (by positivity))
  have hxx' : |x - x'| ^ 2 ≤ 2 * R * |x - x'| := by
    have hle : |x - x'| ≤ 2 * R := abs_le.mpr ⟨by linarith [hx.1, hx'.2], by linarith [hx.2, hx'.1]⟩
    rw [sq]; exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  have h1 : 2 * M ^ 2 * ∫ r in Ioc (0 : ℝ) t, ∫ y : ℝ,
        (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (t - r) (x' - y)) ^ 2 ≤
      2 * M ^ 2 * (9 / (2 * α * Real.sqrt (2 * Real.pi))) * |x - x'| := by
    nlinarith [integral_Ioc_lineHeatKernel_sub_space_sq_le hα ht0 x x', sq_nonneg M]
  have h2 : 2 * (M * |B| * |x - x'|) ^ 2 *
        ∫ r in Ioc (0 : ℝ) t, ∫ y : ℝ, lineHeatKernel α (t - r) (x' - y) ^ 2 ≤
      2 * M ^ 2 * B ^ 2 * (2 * R) * (T / (Real.pi * α)) ^ (1 / 2 : ℝ) * |x - x'| := by
    rw [integral_Ioc_lineHeatKernel_sq hα ht0 x']
    calc 2 * (M * |B| * |x - x'|) ^ 2 * Real.sqrt (t / (Real.pi * α))
      _ = 2 * M ^ 2 * B ^ 2 * Real.sqrt (t / (Real.pi * α)) * |x - x'| ^ 2 := by
          rw [mul_pow, mul_pow, sq_abs]; ring
      _ ≤ 2 * M ^ 2 * B ^ 2 * (T / (Real.pi * α)) ^ (1 / 2 : ℝ) * (2 * R * |x - x'|) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_t (by positivity)) hxx'
            (sq_nonneg _) (by positivity)
      _ = _ := by ring
  rw [← hM2]; linarith

/-- Uniform exponentially weighted spatial Green increment bound on $[0, T] \times [-R, R]$:
for $\alpha > 0$, $T \ge 0$, $A \ge 0$, and $R \ge 0$, there exists $C > 0$ such that for all
$t \in [0, T]$ and $x, x' \in [-R, R]$,
$\int_{(0, t]} \int_{\mathbb{R}} (G_\alpha(t - r, x - y) - G_\alpha(t - r, x' - y))^2
e^{A |y|}\,\mathrm{d}y\,\mathrm{d}r \le C |x - x'|$. -/
theorem exists_weighted_green_space_increment_bound {α T A R : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (hA : 0 ≤ A) (hR : 0 ≤ R) :
    ∃ C > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc (-R) R, ∀ x' ∈ Icc (-R) R,
      ∫ r in Ioc (0 : ℝ) t, ∫ y : ℝ,
        (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (t - r) (x' - y)) ^ 2 *
          Real.exp (A * |y|) ≤ C * |x - x'| := by
  let B : ℝ := A / 2
  let C₀ : ℝ := 2 * Real.exp (2 * (|B| * R + α * B ^ 2 * T / 2)) *
    (9 / (2 * α * Real.sqrt (2 * Real.pi)) + B ^ 2 * (2 * R) * (T / (Real.pi * α)) ^ (1 / 2 : ℝ))
  refine ⟨2 * C₀, by positivity, fun t ht x hx x' hx' ↦ ?_⟩
  have h1 := integral_Ioc_lineHeatKernel_sub_space_sq_mul_exp_le (B := B) hα ht.1 ht.2 hx hx'
  have h2 := integral_Ioc_lineHeatKernel_sub_space_sq_mul_exp_le (B := -B) hα ht.1 ht.2 hx hx'
  simp only [abs_neg, neg_sq] at h2
  have hadd := integral_Ioc_mul_exp_abs_le_add (a := 0) (b := t) (A := A)
    (fun r y ↦ lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (t - r) (x' - y))
    (integrable_Ioc_lineHeatKernel_sub_space_sq_exp hα ht.1 hA x x')
    (integrableOn_Ioc_lineHeatKernel_sub_sq_mul_exp hα ht.1 le_rfl le_rfl x x' B)
    (integrableOn_Ioc_lineHeatKernel_sub_sq_mul_exp hα ht.1 le_rfl le_rfl x x' (-B))
    (fun r _ ↦ integrable_lineHeatKernel_sub_sq_exp hα (t - r) (t - r) x x')
    (fun r _ ↦ integrable_lineHeatKernel_sub_sq_mul_exp hα (t - r) (t - r) x x' B)
    (fun r _ ↦ integrable_lineHeatKernel_sub_sq_mul_exp hα (t - r) (t - r) x x' (-B))
  dsimp only [C₀, B] at h1 h2 hadd ⊢; linarith

/-- Integrability of the $\exp(A|y|)$-weighted temporal Green increment energy on $(0, s]$ and
$(s, t]$ for $\alpha > 0$, $0 \le s \le t$, $A \ge 0$, and $x \in \mathbb{R}$. -/
theorem integrable_Ioc_lineHeatKernel_sub_time_sq_exp {α s t A : ℝ} (hα : 0 < α) (hs : 0 ≤ s)
    (hst : s ≤ t) (hA : 0 ≤ A) (x : ℝ) :
    IntegrableOn (fun r : ℝ ↦ ∫ y : ℝ,
      (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (s - r) (x - y)) ^ 2 *
        Real.exp (A * |y|)) (Ioc 0 s) ∧
    IntegrableOn (fun r : ℝ ↦ ∫ y : ℝ,
      lineHeatKernel α (t - r) (x - y) ^ 2 * Real.exp (A * |y|)) (Ioc s t) :=
  ⟨integrableOn_Ioc_lineHeatKernel_sub_sq_exp hα hs hst le_rfl hA x x,
   integrableOn_Ioc_lineHeatKernel_sq_exp hα hst le_rfl hA x⟩

private lemma integral_lineHeatKernel_sq_mul_exp_pt {α T R u x B : ℝ} (hα : 0 < α)
    (hu : 0 < u) (huT : u ≤ T) (hx : x ∈ Icc (-R) R) :
    ∫ y : ℝ, lineHeatKernel α u (x - y) ^ 2 * Real.exp (2 * B * y) ≤
      Real.exp (|B| * R + α * B ^ 2 * T / 2) ^ 2 * ∫ y : ℝ, lineHeatKernel α u (x - y) ^ 2 := by
  have hcongr : (fun y : ℝ ↦ lineHeatKernel α u (x - y) ^ 2 * Real.exp (2 * B * y)) =
      fun y : ℝ ↦ Real.exp (B * x + α * B ^ 2 * u / 2) ^ 2 *
        lineHeatKernel α u (x + α * B * u - y) ^ 2 :=
    funext fun y ↦ lineHeatKernel_sq_mul_exp_eq hα hu x y B
  rw [hcongr, MeasureTheory.integral_const_mul, integral_lineHeatKernel_sq_shift]
  have hEu : Real.exp (B * x + α * B ^ 2 * u / 2) ^ 2 ≤
      Real.exp (|B| * R + α * B ^ 2 * T / 2) ^ 2 := by
    refine pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_) 2
    have hαB : 0 ≤ α * B ^ 2 := by positivity
    nlinarith [mul_le_abs_mul_of_mem_Icc (B := B) hx]
  exact mul_le_mul_of_nonneg_right hEu (integral_nonneg fun _ ↦ sq_nonneg _)

private lemma integral_lineHeatKernel_sub_time_sq_mul_exp_pt
    {α T R u₁ u₂ x B : ℝ} (hα : 0 < α) (hu₂ : 0 < u₂) (hu12 : u₂ ≤ u₁)
    (hu₁T : u₁ ≤ T) (hx : x ∈ Icc (-R) R) :
    ∫ y : ℝ, (lineHeatKernel α u₁ (x - y) - lineHeatKernel α u₂ (x - y)) ^ 2 *
        Real.exp (2 * B * y) ≤
      3 * Real.exp (|B| * R + α * B ^ 2 * T / 2) ^ 2 *
        (∫ y : ℝ, (lineHeatKernel α u₁ (x - y) - lineHeatKernel α u₂ (x - y)) ^ 2) +
      3 * Real.exp (|B| * R + α * B ^ 2 * T / 2) ^ 2 *
        (∫ y : ℝ, (lineHeatKernel α u₂ (α * B * (u₁ - u₂) - y) -
          lineHeatKernel α u₂ (0 - y)) ^ 2) +
      3 * (Real.exp (|B| * R + α * B ^ 2 * T / 2) * (α * B ^ 2 / 2) * (u₁ - u₂)) ^ 2 *
        (∫ y : ℝ, lineHeatKernel α u₂ (x - y) ^ 2) := by
  have hu₁ : 0 < u₁ := hu₂.trans_le hu12
  let M : ℝ := Real.exp (|B| * R + α * B ^ 2 * T / 2)
  let Eu : ℝ → ℝ := fun u ↦ Real.exp (B * x + α * B ^ 2 * u / 2)
  have hαB : 0 ≤ α * B ^ 2 := by positivity
  have hEu_le : Eu u₁ ≤ M :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_abs_mul_of_mem_Icc (B := B) hx])
  have hEu_sub : |Eu u₁ - Eu u₂| ≤ M * (α * B ^ 2 / 2) * (u₁ - u₂) := by
    have hfac : Eu u₁ - Eu u₂ = Real.exp (B * x) *
        (Real.exp (α * B ^ 2 / 2 * u₁) - Real.exp (α * B ^ 2 / 2 * u₂)) := by
      simp only [Eu, Real.exp_add]; ring_nf
    rw [hfac, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h2 := abs_exp_sub_exp_mul_le (B := α * B ^ 2 / 2) (R := T)
      ⟨by linarith, hu₁T⟩ ⟨by linarith, hu12.trans hu₁T⟩
    rw [abs_of_nonneg (by positivity : 0 ≤ α * B ^ 2 / 2),
      abs_of_nonneg (sub_nonneg.mpr hu12)] at h2
    calc _ ≤ Real.exp (|B| * R) * ((α * B ^ 2 / 2) * Real.exp (α * B ^ 2 / 2 * T) * (u₁ - u₂)) :=
          mul_le_mul (Real.exp_le_exp.mpr (mul_le_abs_mul_of_mem_Icc hx)) h2 (abs_nonneg _)
            (Real.exp_pos _).le
      _ = M * (α * B ^ 2 / 2) * (u₁ - u₂) := by simp only [M, Real.exp_add]; ring_nf
  have hshift2 : ∫ y : ℝ, (lineHeatKernel α u₂ (x + α * B * u₁ - y) -
        lineHeatKernel α u₂ (x + α * B * u₂ - y)) ^ 2 =
      ∫ y : ℝ, (lineHeatKernel α u₂ (α * B * (u₁ - u₂) - y) -
        lineHeatKernel α u₂ (0 - y)) ^ 2 := by
    rw [← integral_add_right_eq_self _ (x + α * B * u₂)]; congr 1 with y; ring_nf
  have hm := integral_le_integral_add3
    (integrable_lineHeatKernel_sub_sq_mul_exp hα u₁ u₂ x x B)
    ((integrable_lineHeatKernel_sub_sq hα u₁ u₂ (x + α * B * u₁) (x + α * B * u₁)).const_mul
      (3 * M ^ 2))
    ((integrable_lineHeatKernel_sub_sq hα u₂ u₂ (x + α * B * u₁) (x + α * B * u₂)).const_mul
      (3 * M ^ 2))
    ((integrable_lineHeatKernel_sq hα u₂ (x + α * B * u₂)).const_mul
      (3 * (M * (α * B ^ 2 / 2) * (u₁ - u₂)) ^ 2)) fun y ↦ by
    have hid : (lineHeatKernel α u₁ (x - y) - lineHeatKernel α u₂ (x - y)) * Real.exp (B * y) =
        Eu u₁ * (lineHeatKernel α u₁ (x + α * B * u₁ - y) -
          lineHeatKernel α u₂ (x + α * B * u₁ - y)) +
        Eu u₁ * (lineHeatKernel α u₂ (x + α * B * u₁ - y) -
          lineHeatKernel α u₂ (x + α * B * u₂ - y)) +
        (Eu u₁ - Eu u₂) * lineHeatKernel α u₂ (x + α * B * u₂ - y) := by
      rw [sub_mul, lineHeatKernel_mul_exp hα hu₁ x y B, lineHeatKernel_mul_exp hα hu₂ x y B]
      dsimp only [Eu]; ring
    have hsq : (lineHeatKernel α u₁ (x - y) - lineHeatKernel α u₂ (x - y)) ^ 2 *
          Real.exp (2 * B * y) =
        ((lineHeatKernel α u₁ (x - y) - lineHeatKernel α u₂ (x - y)) * Real.exp (B * y)) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
    have hEu_sq := pow_le_pow_left₀ (Real.exp_pos _).le hEu_le 2
    have ha := mul_le_mul_of_nonneg_right hEu_sq (sq_nonneg
      (lineHeatKernel α u₁ (x + α * B * u₁ - y) - lineHeatKernel α u₂ (x + α * B * u₁ - y)))
    have hb := mul_le_mul_of_nonneg_right hEu_sq (sq_nonneg
      (lineHeatKernel α u₂ (x + α * B * u₁ - y) - lineHeatKernel α u₂ (x + α * B * u₂ - y)))
    have hc := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hEu_sub 2)
      (sq_nonneg (lineHeatKernel α u₂ (x + α * B * u₂ - y)))
    rw [← mul_pow] at ha hb; rw [sq_abs, ← mul_pow] at hc
    have hstep := sq_add3_le
      (Eu u₁ * (lineHeatKernel α u₁ (x + α * B * u₁ - y) -
        lineHeatKernel α u₂ (x + α * B * u₁ - y)))
      (Eu u₁ * (lineHeatKernel α u₂ (x + α * B * u₁ - y) -
        lineHeatKernel α u₂ (x + α * B * u₂ - y)))
      ((Eu u₁ - Eu u₂) * lineHeatKernel α u₂ (x + α * B * u₂ - y))
    rw [hsq, hid]; linarith
  rwa [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, integral_lineHeatKernel_sub_shift, hshift2,
    integral_lineHeatKernel_sq_shift] at hm

private lemma integral_Ioc_lineHeatKernel_sub_time_sq_mul_exp_le
    {α T R s t x B : ℝ} (hα : 0 < α) (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (hx : x ∈ Icc (-R) R) :
    (∫ r in Ioc (0 : ℝ) s, ∫ y : ℝ,
        (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (s - r) (x - y)) ^ 2 *
          Real.exp (2 * B * y)) +
      (∫ r in Ioc s t, ∫ y : ℝ, lineHeatKernel α (t - r) (x - y) ^ 2 * Real.exp (2 * B * y)) ≤
      (3 * Real.exp (2 * (|B| * R + α * B ^ 2 * T / 2)) *
        (Real.sqrt (2 / (Real.pi * α)) +
          (9 / (2 * α * Real.sqrt (2 * Real.pi))) * α * |B| * Real.sqrt T +
          (α * B ^ 2 / 2) ^ 2 * T ^ (3 / 2 : ℝ) * (T / (Real.pi * α)) ^ (1 / 2 : ℝ))) *
        Real.sqrt (t - s) := by
  have hT : 0 ≤ T := hs0.trans (hst.trans htT)
  let M : ℝ := Real.exp (|B| * R + α * B ^ 2 * T / 2)
  have hM2 : M ^ 2 = Real.exp (2 * (|B| * R + α * B ^ 2 * T / 2)) := by
    simp only [M, ← Real.exp_nat_mul]; push_cast; ring_nf
  have hmono1 := setIntegral_Ioc_le_add3
    (integrableOn_Ioc_lineHeatKernel_sub_sq_mul_exp hα hs0 hst le_rfl x x B)
    ((integrableOn_Ioc_lineHeatKernel_sub_sq hα hs0 hst le_rfl x x).const_mul (3 * M ^ 2))
    ((integrableOn_Ioc_lineHeatKernel_sub_sq hα hs0 le_rfl le_rfl (α * B * (t - s)) 0).const_mul
      (3 * M ^ 2))
    ((integrableOn_Ioc_lineHeatKernel_sq hα hs0 le_rfl x).const_mul
      (3 * (M * (α * B ^ 2 / 2) * (t - s)) ^ 2))
    fun r hr ↦ by
      simpa only [show (t - r) - (s - r) = t - s by ring] using
        integral_lineHeatKernel_sub_time_sq_mul_exp_pt hα (sub_pos.mpr hr.2)
          (sub_le_sub_right hst r) (by linarith [hr.1]) hx
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul] at hmono1
  have hmono2 : ∫ r in Ioc s t, ∫ y : ℝ,
        lineHeatKernel α (t - r) (x - y) ^ 2 * Real.exp (2 * B * y) ≤
      3 * M ^ 2 * ∫ r in Ioc s t, ∫ y : ℝ, lineHeatKernel α (t - r) (x - y) ^ 2 := by
    have hm2 : ∫ r in Ioc s t, ∫ y : ℝ,
          lineHeatKernel α (t - r) (x - y) ^ 2 * Real.exp (2 * B * y) ≤
        M ^ 2 * ∫ r in Ioc s t, ∫ y : ℝ, lineHeatKernel α (t - r) (x - y) ^ 2 := by
      rw [← MeasureTheory.integral_const_mul, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      refine setIntegral_mono_on
        ((integrableOn_Ioc_lineHeatKernel_sq_mul_exp hα hst le_rfl x B).mono_set
          Ioo_subset_Ioc_self)
        ((integrableOn_Ioc_lineHeatKernel_sq hα hst le_rfl x).mono_set Ioo_subset_Ioc_self
          |>.const_mul (M ^ 2)) measurableSet_Ioo fun r hr ↦
        integral_lineHeatKernel_sq_mul_exp_pt hα (sub_pos.mpr hr.2) (by linarith [hr.1, hs0, htT])
          hx
    have hnn : 0 ≤ ∫ r in Ioc s t, ∫ y : ℝ, lineHeatKernel α (t - r) (x - y) ^ 2 :=
      setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    nlinarith [sq_nonneg M]
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  have htsT : t - s ≤ T := by linarith
  have hb_time : 3 * M ^ 2 * (∫ r in Ioc (0 : ℝ) s, ∫ y : ℝ,
        (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (s - r) (x - y)) ^ 2) +
      3 * M ^ 2 * (∫ r in Ioc s t, ∫ y : ℝ, lineHeatKernel α (t - r) (x - y) ^ 2) ≤
      3 * M ^ 2 * Real.sqrt (2 / (Real.pi * α)) * Real.sqrt (t - s) := by
    nlinarith [integral_Ioc_lineHeatKernel_sub_time_sq_le hα hs0 hst x, sq_nonneg M]
  have hb_space : 3 * M ^ 2 * (∫ r in Ioc (0 : ℝ) s, ∫ y : ℝ,
        (lineHeatKernel α (s - r) (α * B * (t - s) - y) - lineHeatKernel α (s - r) (0 - y)) ^ 2) ≤
      3 * M ^ 2 * ((9 / (2 * α * Real.sqrt (2 * Real.pi))) * α * |B| * Real.sqrt T) *
        Real.sqrt (t - s) := by
    have hsp := integral_Ioc_lineHeatKernel_sub_space_sq_le hα hs0 (α * B * (t - s)) 0
    rw [sub_zero, abs_mul, abs_mul, abs_of_pos hα, abs_of_nonneg hts] at hsp
    have hle1 : α * |B| * (t - s) ≤ α * |B| * Real.sqrt T * Real.sqrt (t - s) := by
      have hsq : t - s ≤ Real.sqrt T * Real.sqrt (t - s) := by
        nth_rw 1 [← Real.mul_self_sqrt hts]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt htsT) (Real.sqrt_nonneg _)
      calc α * |B| * (t - s) ≤ α * |B| * (Real.sqrt T * Real.sqrt (t - s)) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = _ := by ring
    have hsp2 := hsp.trans (mul_le_mul_of_nonneg_left hle1 (by positivity))
    calc _ ≤ 3 * M ^ 2 * (9 / (2 * α * Real.sqrt (2 * Real.pi)) *
          (α * |B| * Real.sqrt T * Real.sqrt (t - s))) :=
          mul_le_mul_of_nonneg_left hsp2 (by positivity)
      _ = _ := by ring
  have hb_tail : 3 * (M * (α * B ^ 2 / 2) * (t - s)) ^ 2 *
        (∫ r in Ioc (0 : ℝ) s, ∫ y : ℝ, lineHeatKernel α (s - r) (x - y) ^ 2) ≤
      3 * M ^ 2 * ((α * B ^ 2 / 2) ^ 2 * T ^ (3 / 2 : ℝ) * (T / (Real.pi * α)) ^ (1 / 2 : ℝ)) *
        Real.sqrt (t - s) := by
    rw [integral_Ioc_lineHeatKernel_sq hα hs0 x]
    have hsqrt_s : Real.sqrt (s / (Real.pi * α)) ≤ (T / (Real.pi * α)) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hst.trans htT) (by positivity))
    have hts2 : (t - s) ^ 2 ≤ T ^ (3 / 2 : ℝ) * Real.sqrt (t - s) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add' hT (by norm_num),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
      exact sq_sub_le_mul_sqrt hst htsT hT
    calc 3 * (M * (α * B ^ 2 / 2) * (t - s)) ^ 2 * Real.sqrt (s / (Real.pi * α))
      _ = 3 * M ^ 2 * (α * B ^ 2 / 2) ^ 2 * (t - s) ^ 2 *
          Real.sqrt (s / (Real.pi * α)) := by ring
      _ ≤ 3 * M ^ 2 * (α * B ^ 2 / 2) ^ 2 * (T ^ (3 / 2 : ℝ) * Real.sqrt (t - s)) *
          (T / (Real.pi * α)) ^ (1 / 2 : ℝ) := mul_le_mul (mul_le_mul_of_nonneg_left hts2
            (by positivity)) hsqrt_s (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  rw [← hM2]; linarith

/-- Uniform exponentially weighted temporal Green increment bound on $[0, T] \times [-R, R]$:
for $\alpha > 0$, $T \ge 0$, $A \ge 0$, and $R \ge 0$, there exists $C > 0$ such that for all
$s, t \in [0, T]$ with $s \le t$ and $x \in [-R, R]$,
$\int_{(0, s]} \int_{\mathbb{R}} (G_\alpha(t - r, x - y) - G_\alpha(s - r, x - y))^2
e^{A |y|}\,\mathrm{d}y\,\mathrm{d}r + \int_{(s, t]} \int_{\mathbb{R}} G_\alpha(t - r, x - y)^2
e^{A |y|}\,\mathrm{d}y\,\mathrm{d}r \le C \sqrt{t - s}$. -/
theorem exists_weighted_green_time_increment_bound {α T A R : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (hA : 0 ≤ A) (hR : 0 ≤ R) :
    ∃ C > (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, s ≤ t → ∀ x ∈ Icc (-R) R,
      (∫ r in Ioc (0 : ℝ) s, ∫ y : ℝ,
        (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (s - r) (x - y)) ^ 2 *
          Real.exp (A * |y|)) +
      (∫ r in Ioc s t, ∫ y : ℝ,
        lineHeatKernel α (t - r) (x - y) ^ 2 * Real.exp (A * |y|)) ≤
        C * Real.sqrt (t - s) := by
  let B : ℝ := A / 2
  let C₀ : ℝ := 3 * Real.exp (2 * (|B| * R + α * B ^ 2 * T / 2)) *
    (Real.sqrt (2 / (Real.pi * α)) +
      (9 / (2 * α * Real.sqrt (2 * Real.pi))) * α * |B| * Real.sqrt T +
      (α * B ^ 2 / 2) ^ 2 * T ^ (3 / 2 : ℝ) * (T / (Real.pi * α)) ^ (1 / 2 : ℝ))
  have hExp_ge : 1 ≤ Real.exp (2 * (|B| * R + α * B ^ 2 * T / 2)) := Real.one_le_exp (by positivity)
  have hC₀_pos : 0 < 2 * C₀ := mul_pos two_pos <| mul_pos
    (mul_pos (by norm_num) (zero_lt_one.trans_le hExp_ge))
    (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (by positivity) (by positivity))
      (by positivity))
  refine ⟨2 * C₀, hC₀_pos, fun s hs t ht hst x hx ↦ ?_⟩
  have ⟨hi1, hi2⟩ := integrable_Ioc_lineHeatKernel_sub_time_sq_exp hα hs.1 hst hA x
  have hadd1 := integral_Ioc_mul_exp_abs_le_add (a := 0) (b := s) (A := A)
    (fun r y ↦ lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (s - r) (x - y))
    hi1 (integrableOn_Ioc_lineHeatKernel_sub_sq_mul_exp hα hs.1 hst le_rfl x x B)
    (integrableOn_Ioc_lineHeatKernel_sub_sq_mul_exp hα hs.1 hst le_rfl x x (-B))
    (fun r _ ↦ integrable_lineHeatKernel_sub_sq_exp hα (t - r) (s - r) x x)
    (fun r _ ↦ integrable_lineHeatKernel_sub_sq_mul_exp hα (t - r) (s - r) x x B)
    (fun r _ ↦ integrable_lineHeatKernel_sub_sq_mul_exp hα (t - r) (s - r) x x (-B))
  have hadd2 := integral_Ioc_mul_exp_abs_le_add (a := s) (b := t) (A := A)
    (fun r y ↦ lineHeatKernel α (t - r) (x - y))
    hi2 (integrableOn_Ioc_lineHeatKernel_sq_mul_exp hα hst le_rfl x B)
    (integrableOn_Ioc_lineHeatKernel_sq_mul_exp hα hst le_rfl x (-B))
    (fun r _ ↦ integrable_lineHeatKernel_sq_exp hα (t - r) x)
    (fun r _ ↦ integrable_lineHeatKernel_sq_mul_exp hα (t - r) x B)
    (fun r _ ↦ integrable_lineHeatKernel_sq_mul_exp hα (t - r) x (-B))
  have hpos := integral_Ioc_lineHeatKernel_sub_time_sq_mul_exp_le (B := B) hα hs.1 hst ht.2 hx
  have hneg := integral_Ioc_lineHeatKernel_sub_time_sq_mul_exp_le (B := -B) hα hs.1 hst ht.2 hx
  simp only [abs_neg, neg_sq] at hneg
  dsimp only [C₀, B] at hpos hneg hadd1 hadd2 ⊢; linarith

/-- Combined exponentially weighted space-time Green increment bound on $[0, T] \times [-R, R]$:
for $\alpha > 0$, $T \ge 0$, $A \ge 0$, and $R \ge 0$, there exists $C > 0$ such that for all
$s, t \in [0, T]$ with $s \le t$ and $x, x' \in [-R, R]$,
$\int_{(0, s]} \int_{\mathbb{R}} (G_\alpha(t - r, x - y) - G_\alpha(s - r, x' - y))^2
e^{A |y|}\,\mathrm{d}y\,\mathrm{d}r + \int_{(s, t]} \int_{\mathbb{R}} G_\alpha(t - r, x - y)^2
e^{A |y|}\,\mathrm{d}y\,\mathrm{d}r \le C (\sqrt{t - s} + |x - x'|)$. -/
theorem exists_weighted_green_increment_bound {α T A R : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (hA : 0 ≤ A) (hR : 0 ≤ R) :
    ∃ C > (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, s ≤ t →
      ∀ x ∈ Icc (-R) R, ∀ x' ∈ Icc (-R) R,
        (∫ r in Ioc (0 : ℝ) s, ∫ y : ℝ,
          (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (s - r) (x' - y)) ^ 2 *
            Real.exp (A * |y|)) +
        (∫ r in Ioc s t, ∫ y : ℝ,
          lineHeatKernel α (t - r) (x - y) ^ 2 * Real.exp (A * |y|)) ≤
          C * (Real.sqrt (t - s) + |x - x'|) := by
  obtain ⟨C₁, hC₁, htime⟩ := exists_weighted_green_time_increment_bound hα hT hA hR
  obtain ⟨C₂, hC₂, hspace⟩ := exists_weighted_green_space_increment_bound hα hT hA hR
  refine ⟨2 * C₁ + 2 * C₂, by positivity, fun s hs t ht hst x hx x' hx' ↦ ?_⟩
  have ⟨hi_t, _⟩ := integrable_Ioc_lineHeatKernel_sub_time_sq_exp hα hs.1 hst hA x
  have h1 := setIntegral_Ioc_le_add
    (integrableOn_Ioc_lineHeatKernel_sub_sq_exp hα hs.1 hst le_rfl hA x x')
    (hi_t.const_mul 2)
    ((integrable_Ioc_lineHeatKernel_sub_space_sq_exp hα hs.1 hA x x').const_mul 2)
    fun r _ ↦ by
      simpa only [MeasureTheory.integral_const_mul] using
        integral_le_integral_add (integrable_lineHeatKernel_sub_sq_exp hα (t - r) (s - r) x x')
          ((integrable_lineHeatKernel_sub_sq_exp hα (t - r) (s - r) x x).const_mul 2)
          ((integrable_lineHeatKernel_sub_sq_exp hα (s - r) (s - r) x x').const_mul 2) fun y ↦ by
            have hmul := mul_le_mul_of_nonneg_right (sq_sub_le_two_sq_add
              (lineHeatKernel α (t - r) (x - y)) (lineHeatKernel α (s - r) (x - y))
              (lineHeatKernel α (s - r) (x' - y))) (Real.exp_pos (A * |y|)).le
            linarith
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at h1
  have h2_nn : 0 ≤ ∫ r in Ioc s t, ∫ y : ℝ,
      lineHeatKernel α (t - r) (x - y) ^ 2 * Real.exp (A * |y|) :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
      integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have ht_res := htime s hs t ht hst x hx
  have hs_res := hspace s hs x hx x' hx'
  nlinarith [Real.sqrt_nonneg (t - s), abs_nonneg (x - x')]

end WeightedIncrements

/-! ### Narrow-Wedge $G_\alpha(r, y)^2$-Weighted Green Increment Bounds -/

section NarrowWedgeIncrements

/-- Uniform spatial Lipschitz bound for `lineHeatKernel α u` away from $u = 0$: for $\alpha > 0$
and $\delta > 0$, there exists $L > 0$ such that for all $u \ge \delta$ and $z, z' \in \mathbb{R}$,
$|G_\alpha(u, z) - G_\alpha(u, z')| \le L |z - z'|$. -/
theorem exists_lineHeatKernel_space_lip {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    ∃ L > (0 : ℝ), ∀ u ≥ δ, ∀ z z' : ℝ,
      |lineHeatKernel α u z - lineHeatKernel α u z'| ≤ L * |z - z'| := by
  refine ⟨(2 * Real.pi) ^ (-(1 / 2 : ℝ)) / (α * δ), by positivity, fun u hu z z' ↦ ?_⟩
  have hu_pos : 0 < u := hδ.trans_le hu
  let c : ℝ := (2 * Real.pi * α * u) ^ (-(1 / 2 : ℝ))
  let f : ℝ → ℝ := fun w ↦ c * Real.exp (-(w ^ 2) / (2 * α * u))
  have hdiff : ∀ w : ℝ, DifferentiableAt ℝ f w := fun w ↦
    (differentiableAt_const c).mul (Real.differentiable_exp.differentiableAt.comp w
      (((differentiableAt_pow 2).neg).div_const (2 * α * u)))
  have hderiv : ∀ w ∈ (univ : Set ℝ),
      ‖deriv f w‖ ≤ (2 * Real.pi) ^ (-(1 / 2 : ℝ)) / (α * δ) := fun w _ ↦ by
    have hd_pow : HasDerivAt (fun t : ℝ ↦ -(t ^ 2) / (2 * α * u)) (-w / (α * u)) w :=
      (((hasDerivAt_pow 2 w).neg).div_const (2 * α * u)).congr_deriv
        (by simp only [Nat.add_one_sub_one, pow_one]; ring)
    rw [(hd_pow.exp.const_mul c).deriv, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < c), abs_of_pos (Real.exp_pos _), abs_div, abs_neg,
      abs_of_pos (by positivity : 0 < α * u)]
    let s : ℝ := |w| / Real.sqrt (α * u)
    have hs_exp : s * Real.exp (-(s ^ 2) / 2) ≤ 1 := by
      have hs1 : s ≤ Real.exp (s ^ 2 / 2) :=
        (by nlinarith [sq_nonneg (s - 1)] : s ≤ s ^ 2 / 2 + 1).trans (Real.add_one_le_exp _)
      rw [show -(s ^ 2) / 2 = -(s ^ 2 / 2) by ring, Real.exp_neg, ← div_eq_mul_inv]
      exact (div_le_one (Real.exp_pos _)).mpr hs1
    have hexp_eq : -(w ^ 2) / (2 * α * u) = -(s ^ 2) / 2 := by
      dsimp only [s]; rw [div_pow, sq_abs, Real.sq_sqrt (by positivity : 0 ≤ α * u)]
      have hne : α * u ≠ 0 := by positivity
      field_simp
    have hcoeff : c * (|w| / (α * u)) = ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) / (α * u)) * s := by
      have hrpow : (α * u) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (α * u))⁻¹ := by
        rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
      dsimp only [c, s]
      rw [show 2 * Real.pi * α * u = (2 * Real.pi) * (α * u) by ring,
        Real.mul_rpow (by positivity) (by positivity), hrpow]
      have hsq : Real.sqrt (α * u) * Real.sqrt (α * u) = α * u :=
        Real.mul_self_sqrt (by positivity)
      have hne1 : Real.sqrt (α * u) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hne2 : α * u ≠ 0 := by positivity
      field_simp
    have hmul_le := div_le_div_of_nonneg_left (a := (2 * Real.pi) ^ (-(1 / 2 : ℝ)))
      (by positivity) (by positivity : 0 < α * δ) (mul_le_mul_of_nonneg_left hu hα.le)
    calc c * (Real.exp (-(w ^ 2) / (2 * α * u)) * (|w| / (α * u)))
      _ = c * (|w| / (α * u)) * Real.exp (-(w ^ 2) / (2 * α * u)) := by ring
      _ = ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) / (α * u)) * (s * Real.exp (-(s ^ 2) / 2)) := by
          rw [hcoeff, hexp_eq]; ring
      _ ≤ ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) / (α * u)) * 1 :=
          mul_le_mul_of_nonneg_left hs_exp (by positivity)
      _ ≤ (2 * Real.pi) ^ (-(1 / 2 : ℝ)) / (α * δ) := by rw [mul_one]; exact hmul_le
  have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun w _ ↦ hdiff w) hderiv
    (mem_univ z') (mem_univ z)
  simpa only [f, c, lineHeatKernel_of_pos hα hu_pos, Real.norm_eq_abs] using hmv

/-- Uniform temporal Lipschitz bound for `lineHeatKernel α · z` away from $u = 0$: for $\alpha > 0$
and $\delta > 0$, there exists $L > 0$ such that for all $u, v \ge \delta$ and $z \in \mathbb{R}$,
$|G_\alpha(u, z) - G_\alpha(v, z)| \le L |u - v|$. -/
theorem exists_lineHeatKernel_time_lip {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    ∃ L > (0 : ℝ), ∀ u ≥ δ, ∀ v ≥ δ, ∀ z : ℝ,
      |lineHeatKernel α u z - lineHeatKernel α v z| ≤ L * |u - v| := by
  refine ⟨(2 * Real.pi * α * δ) ^ (-(1 / 2 : ℝ)) * δ⁻¹, by positivity, fun u hu v hv z ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦
    (2 * Real.pi * α * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(z ^ 2) / (2 * α * t))
  let g' : ℝ → ℝ := fun t ↦ (2 * Real.pi * α * t) ^ (-(1 / 2 : ℝ)) * t⁻¹ *
    (z ^ 2 / (2 * α * t) - 1 / 2) * Real.exp (-(z ^ 2) / (2 * α * t))
  have hderiv : ∀ t ∈ Ici δ, HasDerivWithinAt g (g' t) (Ici δ) t := fun t ht ↦ by
    have ht_pos : 0 < t := hδ.trans_le ht
    have hd1 : HasDerivAt (fun s : ℝ ↦ (2 * Real.pi * α * s) ^ (-(1 / 2 : ℝ)))
        (-(1 / 2 : ℝ) * (2 * Real.pi * α * t) ^ (-(1 / 2 : ℝ) - 1) * (2 * Real.pi * α)) t :=
      (((hasDerivAt_id t).const_mul (2 * Real.pi * α)).rpow_const (p := -(1 / 2 : ℝ))
        (Or.inl (by dsimp; positivity))).congr_deriv (by simp only [id_eq]; ring)
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(z ^ 2) / (2 * α * s)))
        (Real.exp (-(z ^ 2) / (2 * α * t)) * (z ^ 2 / (2 * α * t ^ 2))) t := by
      have hcongr : (fun s : ℝ ↦ -(z ^ 2) / (2 * α * s)) =
          fun s : ℝ ↦ (-(z ^ 2) / (2 * α)) * s⁻¹ := by ext s; ring
      have harg : HasDerivAt (fun s : ℝ ↦ -(z ^ 2) / (2 * α * s))
          (z ^ 2 / (2 * α * t ^ 2)) t := by
        rw [hcongr]
        exact ((hasDerivAt_inv ht_pos.ne').const_mul (-(z ^ 2) / (2 * α))).congr_deriv
          (by field_simp)
      exact harg.exp
    have hval : (-(1 / 2 : ℝ) * (2 * Real.pi * α * t) ^ (-(1 / 2 : ℝ) - 1) * (2 * Real.pi * α)) *
          Real.exp (-(z ^ 2) / (2 * α * t)) +
        (2 * Real.pi * α * t) ^ (-(1 / 2 : ℝ)) *
          (Real.exp (-(z ^ 2) / (2 * α * t)) * (z ^ 2 / (2 * α * t ^ 2))) = g' t := by
      have hrpow : (2 * Real.pi * α * t) ^ (-(1 / 2 : ℝ) - 1) =
          (2 * Real.pi * α * t) ^ (-(1 / 2 : ℝ)) * (2 * Real.pi * α * t)⁻¹ := by
        rw [sub_eq_add_neg, Real.rpow_add (by positivity), Real.rpow_neg_one]
      rw [hrpow]; dsimp only [g']
      have hne1 : 2 * Real.pi * α * t ≠ 0 := by positivity
      have hne2 : t ≠ 0 := ht_pos.ne'
      have hne3 : α ≠ 0 := hα.ne'
      field_simp; ring
    exact (hval ▸ hd1.mul hd2).hasDerivWithinAt
  have hnorm : ∀ t ∈ Ici δ, ‖g' t‖ ≤ (2 * Real.pi * α * δ) ^ (-(1 / 2 : ℝ)) * δ⁻¹ := fun t ht ↦ by
    have ht_pos : 0 < t := hδ.trans_le ht
    dsimp only [g']
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < (2 * Real.pi * α * t) ^ (-(1 / 2 : ℝ))),
      abs_of_pos (inv_pos.mpr ht_pos), abs_of_pos (Real.exp_pos _)]
    let w : ℝ := z ^ 2 / (2 * α * t)
    have hw_nn : 0 ≤ w := by positivity
    have hw_exp : |w - 1 / 2| * Real.exp (-w) ≤ 1 := by
      have hle : |w - 1 / 2| ≤ Real.exp w :=
        (abs_le.mpr ⟨by linarith, by linarith⟩ : |w - 1 / 2| ≤ w + 1).trans (Real.add_one_le_exp w)
      rw [Real.exp_neg, ← div_eq_mul_inv]; exact (div_le_one (Real.exp_pos w)).mpr hle
    have hcoeff : (2 * Real.pi * α * t) ^ (-(1 / 2 : ℝ)) * t⁻¹ ≤
        (2 * Real.pi * α * δ) ^ (-(1 / 2 : ℝ)) * δ⁻¹ :=
      mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity)
        (mul_le_mul_of_nonneg_left ht (by positivity)) (by norm_num))
        (inv_anti₀ hδ ht) (by positivity) (by positivity)
    calc (2 * Real.pi * α * t) ^ (-(1 / 2 : ℝ)) * t⁻¹ * |z ^ 2 / (2 * α * t) - 1 / 2| *
          Real.exp (-(z ^ 2) / (2 * α * t))
      _ = ((2 * Real.pi * α * t) ^ (-(1 / 2 : ℝ)) * t⁻¹) * (|w - 1 / 2| * Real.exp (-w)) := by
          dsimp only [w]; ring_nf
      _ ≤ ((2 * Real.pi * α * t) ^ (-(1 / 2 : ℝ)) * t⁻¹) * 1 :=
          mul_le_mul_of_nonneg_left hw_exp (by positivity)
      _ ≤ (2 * Real.pi * α * δ) ^ (-(1 / 2 : ℝ)) * δ⁻¹ := by rw [mul_one]; exact hcoeff
  have hmv := (convex_Ici δ).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hnorm hv hu
  simpa only [g, lineHeatKernel_of_pos hα (hδ.trans_le hu),
    lineHeatKernel_of_pos hα (hδ.trans_le hv), Real.norm_eq_abs] using hmv

private lemma integrableOn_Ioc_lineHeatKernel_sq_self {α a : ℝ} (hα : 0 < α) (ha : 0 ≤ a) :
    IntegrableOn (fun r : ℝ ↦ ∫ y : ℝ, lineHeatKernel α r y ^ 2) (Ioc 0 a) := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ lineHeatKernel α p.1 p.2 ^ 2) :=
    (measurable_lineHeatKernel α).pow_const 2
  have hbound : IntegrableOn (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ))) (Ioc 0 a) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le ha]
    exact intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num)
  refine (hbound.const_mul ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)))).mono'
    hm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
    show (fun y : ℝ ↦ lineHeatKernel α r y ^ 2) = fun y ↦ lineHeatKernel α r (0 - y) ^ 2 by
      ext y; simp only [zero_sub, lineHeatKernel_neg],
    integral_lineHeatKernel_sq hα hr.1 0,
    show 4 * Real.pi * α * r = (4 * Real.pi * α) * r by ring,
    Real.mul_rpow (by positivity) hr.1.le]

private lemma integral_Ioc_lineHeatKernel_sq_self {α a : ℝ} (hα : 0 < α) (ha : 0 ≤ a) :
    ∫ r in Ioc (0 : ℝ) a, ∫ y : ℝ, lineHeatKernel α r y ^ 2 = Real.sqrt (a / (Real.pi * α)) := by
  have hcongr : ∫ r in Ioc (0 : ℝ) a, ∫ y : ℝ, lineHeatKernel α r y ^ 2 =
      ∫ r in Ioc (0 : ℝ) a, (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ)) := by
    rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    rw [show (fun y : ℝ ↦ lineHeatKernel α r y ^ 2) = fun y ↦ lineHeatKernel α r (0 - y) ^ 2 by
      ext y; simp only [zero_sub, lineHeatKernel_neg],
      integral_lineHeatKernel_sq hα hr.1 0,
      show 4 * Real.pi * α * r = (4 * Real.pi * α) * r by ring,
      Real.mul_rpow (by positivity) hr.1.le]
  rw [hcongr, MeasureTheory.integral_const_mul, integral_Ioc_inv_sqrt ha]
  have h4 : (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) = 1 / (2 * Real.sqrt (Real.pi * α)) := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, one_div,
      show 4 * Real.pi * α = 2 ^ 2 * (Real.pi * α) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [h4, Real.sqrt_div ha]; field_simp

private lemma narrowWedge_low_le {α a M : ℝ} (hα : 0 < α) (ha : 0 ≤ a)
    (f : ℝ → ℝ → ℝ) (hmf : Measurable (fun p : ℝ × ℝ ↦ f p.1 p.2))
    (hbd : ∀ r ∈ Ioc 0 a, ∀ y : ℝ, f r y ^ 2 ≤ M) :
    IntegrableOn (fun r : ℝ ↦ ∫ y : ℝ, f r y ^ 2 * lineHeatKernel α r y ^ 2) (Ioc 0 a) ∧
    ∫ r in Ioc (0 : ℝ) a, ∫ y : ℝ, f r y ^ 2 * lineHeatKernel α r y ^ 2 ≤
      M * Real.sqrt (a / (Real.pi * α)) := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ f p.1 p.2 ^ 2 * lineHeatKernel α p.1 p.2 ^ 2) :=
    (hmf.pow_const 2).mul ((measurable_lineHeatKernel α).pow_const 2)
  have hint_self : ∀ r : ℝ, Integrable (fun y : ℝ ↦ lineHeatKernel α r y ^ 2) := fun r ↦ by
    simpa only [zero_sub, lineHeatKernel_neg] using integrable_lineHeatKernel_sq hα r 0
  have hint_pt : ∀ r ∈ Ioc 0 a,
      ∫ y : ℝ, f r y ^ 2 * lineHeatKernel α r y ^ 2 ≤ M * ∫ y : ℝ, lineHeatKernel α r y ^ 2 := by
    intro r hr
    have hint_f : Integrable (fun y : ℝ ↦ f r y ^ 2 * lineHeatKernel α r y ^ 2) := by
      refine ((hint_self r).const_mul M).mono' ?_ (.of_forall fun y ↦ ?_)
      · exact ((hmf.comp (measurable_const.prodMk measurable_id)).pow_const 2 |>.mul
          (((measurable_lineHeatKernel α).comp (measurable_const.prodMk measurable_id)).pow_const
            2)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hbd r hr y) (sq_nonneg _)
    simpa only [MeasureTheory.integral_const_mul] using
      integral_mono hint_f ((hint_self r).const_mul M) fun y ↦
        mul_le_mul_of_nonneg_right (hbd r hr y) (sq_nonneg _)
  have hint : IntegrableOn (fun r : ℝ ↦ ∫ y : ℝ, f r y ^ 2 * lineHeatKernel α r y ^ 2)
      (Ioc 0 a) := by
    refine ((integrableOn_Ioc_lineHeatKernel_sq_self hα ha).const_mul M).mono'
      hm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact hint_pt r hr
  refine ⟨hint, ?_⟩
  calc ∫ r in Ioc (0 : ℝ) a, ∫ y : ℝ, f r y ^ 2 * lineHeatKernel α r y ^ 2
    _ ≤ ∫ r in Ioc (0 : ℝ) a, M * ∫ y : ℝ, lineHeatKernel α r y ^ 2 :=
        setIntegral_mono_on hint ((integrableOn_Ioc_lineHeatKernel_sq_self hα ha).const_mul M)
          measurableSet_Ioc hint_pt
    _ = M * Real.sqrt (a / (Real.pi * α)) := by
        rw [MeasureTheory.integral_const_mul, integral_Ioc_lineHeatKernel_sq_self hα ha]

private lemma narrowWedge_high_le {α δ a b : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hδa : δ ≤ a)
    (f : ℝ → ℝ → ℝ) (hmf : Measurable (fun p : ℝ × ℝ ↦ f p.1 p.2))
    (hdom : IntegrableOn (fun r : ℝ ↦ ∫ y : ℝ, f r y ^ 2) (Ioc a b))
    (hy : ∀ r ∈ Ioo a b, Integrable (fun y : ℝ ↦ f r y ^ 2)) :
    IntegrableOn (fun r : ℝ ↦ ∫ y : ℝ, f r y ^ 2 * lineHeatKernel α r y ^ 2) (Ioc a b) ∧
    ∫ r in Ioc a b, ∫ y : ℝ, f r y ^ 2 * lineHeatKernel α r y ^ 2 ≤
      (2 * Real.pi * α * δ)⁻¹ * ∫ r in Ioc a b, ∫ y : ℝ, f r y ^ 2 := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ f p.1 p.2 ^ 2 * lineHeatKernel α p.1 p.2 ^ 2) :=
    (hmf.pow_const 2).mul ((measurable_lineHeatKernel α).pow_const 2)
  have hint_pt : ∀ r ∈ Ioo a b, ∫ y : ℝ, f r y ^ 2 * lineHeatKernel α r y ^ 2 ≤
      (2 * Real.pi * α * δ)⁻¹ * ∫ y : ℝ, f r y ^ 2 := fun r hr ↦ by
    have hpt : ∀ y : ℝ, f r y ^ 2 * lineHeatKernel α r y ^ 2 ≤
        (2 * Real.pi * α * δ)⁻¹ * f r y ^ 2 := fun y ↦ by
      rw [mul_comm (2 * Real.pi * α * δ)⁻¹]
      exact mul_le_mul_of_nonneg_left (lineHeatKernel_sq_le_inv hα hδ (hδa.trans hr.1.le) y)
        (sq_nonneg _)
    have hint_y : Integrable (fun y : ℝ ↦ f r y ^ 2 * lineHeatKernel α r y ^ 2) := by
      refine ((hy r hr).const_mul (2 * Real.pi * α * δ)⁻¹).mono' ?_ (.of_forall fun y ↦ ?_)
      · exact ((hmf.comp (measurable_const.prodMk measurable_id)).pow_const 2 |>.mul
          (((measurable_lineHeatKernel α).comp (measurable_const.prodMk measurable_id)).pow_const
            2)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]; exact hpt y
    simpa only [MeasureTheory.integral_const_mul] using
      integral_mono hint_y ((hy r hr).const_mul _) hpt
  have hint : IntegrableOn (fun r : ℝ ↦ ∫ y : ℝ, f r y ^ 2 * lineHeatKernel α r y ^ 2)
      (Ioc a b) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    refine ((hdom.mono_set Ioo_subset_Ioc_self).const_mul (2 * Real.pi * α * δ)⁻¹).mono'
      hm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact hint_pt r hr
  refine ⟨hint, ?_⟩
  rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_const_mul]
  exact setIntegral_mono_on (hint.mono_set Ioo_subset_Ioc_self)
    ((hdom.mono_set Ioo_subset_Ioc_self).const_mul _) measurableSet_Ioo hint_pt

/-- Narrow-wedge $G_\alpha(r, y)^2$-weighted spatial Green increment bound on
$[\varepsilon, T] \times [-R, R]$: for $\alpha > 0$, $\varepsilon > 0$, and $R \ge 0$, there exists
$C > 0$ such that for all $t \in [\varepsilon, T]$ and $x, x' \in [-R, R]$, the weighted increment
energy is integrable on $(0, t]$ and bounded by $C |x - x'|$. -/
theorem exists_narrowWedge_green_space_increment_bound {α ε T R : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hR : 0 ≤ R) :
    ∃ C > (0 : ℝ), ∀ t ∈ Icc ε T, ∀ x ∈ Icc (-R) R, ∀ x' ∈ Icc (-R) R,
      IntegrableOn (fun r : ℝ ↦ ∫ y : ℝ,
        (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (t - r) (x' - y)) ^ 2 *
          lineHeatKernel α r y ^ 2) (Ioc 0 t) ∧
      ∫ r in Ioc (0 : ℝ) t, ∫ y : ℝ,
        (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (t - r) (x' - y)) ^ 2 *
          lineHeatKernel α r y ^ 2 ≤ C * |x - x'| := by
  obtain ⟨L, hL, hLip⟩ := exists_lineHeatKernel_space_lip hα (half_pos hε)
  let C : ℝ := L ^ 2 * (2 * R) * Real.sqrt ((ε / 2) / (Real.pi * α)) +
    (Real.pi * α * ε)⁻¹ * (9 / (2 * α * Real.sqrt (2 * Real.pi)))
  refine ⟨C, by positivity, fun t ht x hx x' hx' ↦ ?_⟩
  have hε2 : ε / 2 ≤ t := by linarith [ht.1]
  have hxx' : |x - x'| ≤ 2 * R := abs_le.mpr ⟨by linarith [hx.1, hx'.2], by linarith [hx.2, hx'.1]⟩
  have hm : Measurable (fun p : ℝ × ℝ ↦
      lineHeatKernel α (t - p.1) (x - p.2) - lineHeatKernel α (t - p.1) (x' - p.2)) :=
    (measurable_lineHeatKernel_shift α t x).sub (measurable_lineHeatKernel_shift α t x')
  have hlow := narrowWedge_low_le hα (half_pos hε).le (M := L ^ 2 * (2 * R) * |x - x'|)
    (fun r y ↦ lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (t - r) (x' - y)) hm
    fun r hr y ↦ by
      have hpt := hLip (t - r) (by linarith [hr.2, ht.1]) (x - y) (x' - y)
      rw [show (x - y) - (x' - y) = x - x' by ring] at hpt
      have hsq : (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (t - r) (x' - y)) ^ 2 ≤
          L ^ 2 * |x - x'| ^ 2 := by
        rw [← mul_pow, ← sq_abs (lineHeatKernel _ _ _ - _)]
        exact pow_le_pow_left₀ (abs_nonneg _) hpt 2
      have h2r : |x - x'| ^ 2 ≤ 2 * R * |x - x'| := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hxx' (abs_nonneg _)
      calc _ ≤ L ^ 2 * (2 * R * |x - x'|) := hsq.trans (mul_le_mul_of_nonneg_left h2r (sq_nonneg _))
        _ = _ := by ring
  have hhigh := narrowWedge_high_le hα (half_pos hε) le_rfl
    (fun r y ↦ lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (t - r) (x' - y)) hm
    (integrableOn_Ioc_lineHeatKernel_sub_sq hα hε2 le_rfl le_rfl x x')
    fun r _ ↦ integrable_lineHeatKernel_sub_sq hα (t - r) (t - r) x x'
  rw [show 2 * Real.pi * α * (ε / 2) = Real.pi * α * ε by ring] at hhigh
  refine ⟨by rw [← Ioc_union_Ioc_eq_Ioc (half_pos hε).le hε2]; exact hlow.1.union hhigh.1, ?_⟩
  rw [← Ioc_union_Ioc_eq_Ioc (half_pos hε).le hε2,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hlow.1 hhigh.1]
  have hsub_full : ∫ r in Ioc (ε / 2) t, ∫ y : ℝ,
        (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (t - r) (x' - y)) ^ 2 ≤
      (9 / (2 * α * Real.sqrt (2 * Real.pi))) * |x - x'| :=
    (setIntegral_mono_set
      (integrableOn_Ioc_lineHeatKernel_sub_sq hα (by linarith) le_rfl le_rfl x x')
      (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (Ioc_subset_Ioc_left (half_pos hε).le).eventuallySubset).trans
      (integral_Ioc_lineHeatKernel_sub_space_sq_le hα (by linarith) x x')
  have h2 := hhigh.2.trans (mul_le_mul_of_nonneg_left hsub_full (by positivity))
  dsimp only [C]; linarith [hlow.2]

/-- Narrow-wedge $G_\alpha(r, y)^2$-weighted temporal Green increment bound on
$[\varepsilon, T] \times [-R, R]$: for $\alpha > 0$, $\varepsilon > 0$, and $\varepsilon \le T$,
there exists $C > 0$ such that for all $s, t \in [\varepsilon, T]$ with $s \le t$ and
$x \in [-R, R]$, both increment energies are integrable and their sum is bounded by
$C \sqrt{t - s}$. -/
theorem exists_narrowWedge_green_time_increment_bound {α ε T R : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hεT : ε ≤ T) :
    ∃ C > (0 : ℝ), ∀ s ∈ Icc ε T, ∀ t ∈ Icc ε T, s ≤ t → ∀ x ∈ Icc (-R) R,
      IntegrableOn (fun r : ℝ ↦ ∫ y : ℝ,
        (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (s - r) (x - y)) ^ 2 *
          lineHeatKernel α r y ^ 2) (Ioc 0 s) ∧
      IntegrableOn (fun r : ℝ ↦ ∫ y : ℝ,
        lineHeatKernel α (t - r) (x - y) ^ 2 * lineHeatKernel α r y ^ 2) (Ioc s t) ∧
      (∫ r in Ioc (0 : ℝ) s, ∫ y : ℝ,
        (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (s - r) (x - y)) ^ 2 *
          lineHeatKernel α r y ^ 2) +
      (∫ r in Ioc s t, ∫ y : ℝ,
        lineHeatKernel α (t - r) (x - y) ^ 2 * lineHeatKernel α r y ^ 2) ≤
        C * Real.sqrt (t - s) := by
  have hT : 0 ≤ T := hε.le.trans hεT
  obtain ⟨L, hL, hLip⟩ := exists_lineHeatKernel_time_lip hα (half_pos hε)
  let C : ℝ := L ^ 2 * T * Real.sqrt T * Real.sqrt ((ε / 2) / (Real.pi * α)) +
    (Real.pi * α * ε)⁻¹ * Real.sqrt (2 / (Real.pi * α))
  refine ⟨C, by positivity, fun s hs t ht hst x _ ↦ ?_⟩
  have hε2 : ε / 2 ≤ s := by linarith [hs.1]
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  have htsT : t - s ≤ T := by linarith [hs.1, ht.2]
  have hm1 : Measurable (fun p : ℝ × ℝ ↦
      lineHeatKernel α (t - p.1) (x - p.2) - lineHeatKernel α (s - p.1) (x - p.2)) :=
    (measurable_lineHeatKernel_shift α t x).sub (measurable_lineHeatKernel_shift α s x)
  have hlow := narrowWedge_low_le hα (half_pos hε).le
    (M := L ^ 2 * T * Real.sqrt T * Real.sqrt (t - s))
    (fun r y ↦ lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (s - r) (x - y)) hm1
    fun r hr y ↦ by
      have hpt := hLip (t - r) (by linarith [hr.2, hs.1]) (s - r) (by linarith [hr.2, hs.1]) (x - y)
      rw [show (t - r) - (s - r) = t - s by ring, abs_of_nonneg hts] at hpt
      have hsq : (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (s - r) (x - y)) ^ 2 ≤
          L ^ 2 * (t - s) ^ 2 := by
        rw [← mul_pow, ← sq_abs (lineHeatKernel _ _ _ - _)]
        exact pow_le_pow_left₀ (abs_nonneg _) hpt 2
      calc _ ≤ L ^ 2 * (T * Real.sqrt T * Real.sqrt (t - s)) :=
            hsq.trans (mul_le_mul_of_nonneg_left (sq_sub_le_mul_sqrt hst htsT hT) (sq_nonneg _))
        _ = _ := by ring
  have hhigh1 := narrowWedge_high_le hα (half_pos hε) le_rfl
    (fun r y ↦ lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (s - r) (x - y)) hm1
    (integrableOn_Ioc_lineHeatKernel_sub_sq hα hε2 hst le_rfl x x)
    fun r _ ↦ integrable_lineHeatKernel_sub_sq hα (t - r) (s - r) x x
  have hhigh2 := narrowWedge_high_le hα (half_pos hε) hε2
    (fun r y ↦ lineHeatKernel α (t - r) (x - y)) (measurable_lineHeatKernel_shift α t x)
    (integrableOn_Ioc_lineHeatKernel_sq hα hst le_rfl x)
    fun r _ ↦ integrable_lineHeatKernel_sq hα (t - r) x
  rw [show 2 * Real.pi * α * (ε / 2) = Real.pi * α * ε by ring] at hhigh1 hhigh2
  refine ⟨by rw [← Ioc_union_Ioc_eq_Ioc (half_pos hε).le hε2]; exact hlow.1.union hhigh1.1,
    hhigh2.1, ?_⟩
  rw [← Ioc_union_Ioc_eq_Ioc (half_pos hε).le hε2,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hlow.1 hhigh1.1]
  have hsub_s := setIntegral_mono_set
    (integrableOn_Ioc_lineHeatKernel_sub_sq hα (by linarith) hst le_rfl x x)
    (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (Ioc_subset_Ioc_left (half_pos hε).le).eventuallySubset
  have htim := integral_Ioc_lineHeatKernel_sub_time_sq_le hα (by linarith : 0 ≤ s) hst x
  have hcomb : (Real.pi * α * ε)⁻¹ * (∫ r in Ioc (ε / 2) s, ∫ y : ℝ,
        (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (s - r) (x - y)) ^ 2) +
      (Real.pi * α * ε)⁻¹ * (∫ r in Ioc s t, ∫ y : ℝ, lineHeatKernel α (t - r) (x - y) ^ 2) ≤
      (Real.pi * α * ε)⁻¹ * Real.sqrt (2 / (Real.pi * α)) * Real.sqrt (t - s) := by
    rw [← mul_add]
    exact (mul_le_mul_of_nonneg_left ((add_le_add hsub_s le_rfl).trans htim)
      (by positivity : 0 ≤ (Real.pi * α * ε)⁻¹)).trans_eq (by ring)
  dsimp only [C]; linarith [hlow.2, hhigh1.2, hhigh2.2]

private lemma integrable_lineHeatKernel_sub_sq_mul_self {α r u₁ u₂ : ℝ} (hα : 0 < α)
    (hr : 0 < r) (z₁ z₂ : ℝ) :
    Integrable (fun y : ℝ ↦
      (lineHeatKernel α u₁ (z₁ - y) - lineHeatKernel α u₂ (z₂ - y)) ^ 2 *
        lineHeatKernel α r y ^ 2) := by
  let M : ℝ := ((2 * Real.pi * α * r) ^ (-(1 / 2 : ℝ))) ^ 2
  refine ((integrable_lineHeatKernel_sub_sq hα u₁ u₂ z₁ z₂).const_mul M).mono' ?_
    (.of_forall fun y ↦ ?_)
  · exact (((measurable_lineHeatKernel_slice α u₁ z₁).sub
      (measurable_lineHeatKernel_slice α u₂ z₂)).pow_const 2 |>.mul
      (((measurable_lineHeatKernel α).comp (measurable_const.prodMk measurable_id)).pow_const 2)
      ).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), mul_comm M]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (lineHeatKernel_nonneg _ _ _) (lineHeatKernel_le_rpow hα hr y) 2)
      (sq_nonneg _)

/-- Combined narrow-wedge $G_\alpha(r, y)^2$-weighted space-time Green increment bound on
$[\varepsilon, T] \times [-R, R]$: for $\alpha > 0$, $\varepsilon > 0$, $\varepsilon \le T$, and
$R \ge 0$, there exists $C > 0$ such that for all $s, t \in [\varepsilon, T]$ with $s \le t$ and
$x, x' \in [-R, R]$,
$\int_{(0, s]} \int_{\mathbb{R}} (G_\alpha(t - r, x - y) - G_\alpha(s - r, x' - y))^2
G_\alpha(r, y)^2\,\mathrm{d}y\,\mathrm{d}r + \int_{(s, t]} \int_{\mathbb{R}}
G_\alpha(t - r, x - y)^2 G_\alpha(r, y)^2\,\mathrm{d}y\,\mathrm{d}r \le
C (\sqrt{t - s} + |x - x'|)$. -/
theorem exists_narrowWedge_green_increment_bound {α ε T R : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hεT : ε ≤ T) (hR : 0 ≤ R) :
    ∃ C > (0 : ℝ), ∀ s ∈ Icc ε T, ∀ t ∈ Icc ε T, s ≤ t →
      ∀ x ∈ Icc (-R) R, ∀ x' ∈ Icc (-R) R,
        (∫ r in Ioc (0 : ℝ) s, ∫ y : ℝ,
          (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (s - r) (x' - y)) ^ 2 *
            lineHeatKernel α r y ^ 2) +
        (∫ r in Ioc s t, ∫ y : ℝ,
          lineHeatKernel α (t - r) (x - y) ^ 2 * lineHeatKernel α r y ^ 2) ≤
          C * (Real.sqrt (t - s) + |x - x'|) := by
  obtain ⟨C₁, hC₁, htime⟩ := exists_narrowWedge_green_time_increment_bound hα hε hεT
  obtain ⟨C₂, hC₂, hspace⟩ := exists_narrowWedge_green_space_increment_bound hα hε hR
  refine ⟨2 * C₁ + 2 * C₂, by positivity, fun s hs t ht hst x hx x' hx' ↦ ?_⟩
  obtain ⟨hit, _, ht_res⟩ := htime s hs t ht hst x hx
  obtain ⟨his, hs_res⟩ := hspace s hs x hx x' hx'
  have hm : Measurable (fun p : ℝ × ℝ ↦
      (lineHeatKernel α (t - p.1) (x - p.2) - lineHeatKernel α (s - p.1) (x' - p.2)) ^ 2 *
        lineHeatKernel α p.1 p.2 ^ 2) :=
    (((measurable_lineHeatKernel_shift α t x).sub
      (measurable_lineHeatKernel_shift α s x')).pow_const 2).mul
      ((measurable_lineHeatKernel α).pow_const 2)
  have h1_pt : ∀ r ∈ Ioo 0 s,
      ∫ y : ℝ, (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (s - r) (x' - y)) ^ 2 *
          lineHeatKernel α r y ^ 2 ≤
        2 * (∫ y : ℝ, (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (s - r) (x - y)) ^ 2 *
          lineHeatKernel α r y ^ 2) +
        2 * (∫ y : ℝ, (lineHeatKernel α (s - r) (x - y) - lineHeatKernel α (s - r) (x' - y)) ^ 2 *
          lineHeatKernel α r y ^ 2) := fun r hr ↦ by
    simpa only [MeasureTheory.integral_const_mul] using integral_le_integral_add
      (integrable_lineHeatKernel_sub_sq_mul_self hα hr.1 x x')
      ((integrable_lineHeatKernel_sub_sq_mul_self hα hr.1 x x).const_mul 2)
      ((integrable_lineHeatKernel_sub_sq_mul_self hα hr.1 x x').const_mul 2) fun y ↦ by
        have hmul := mul_le_mul_of_nonneg_right (sq_sub_le_two_sq_add
          (lineHeatKernel α (t - r) (x - y)) (lineHeatKernel α (s - r) (x - y))
          (lineHeatKernel α (s - r) (x' - y))) (sq_nonneg (lineHeatKernel α r y))
        linarith
  have hi_lhs : IntegrableOn (fun r : ℝ ↦ ∫ y : ℝ,
      (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (s - r) (x' - y)) ^ 2 *
        lineHeatKernel α r y ^ 2) (Ioc 0 s) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    refine (((hit.mono_set Ioo_subset_Ioc_self).const_mul 2).add
      ((his.mono_set Ioo_subset_Ioc_self).const_mul 2)).mono'
      hm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact h1_pt r hr
  have h1 := setIntegral_Ioc_le_add hi_lhs (hit.const_mul 2) (his.const_mul 2) h1_pt
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at h1
  have h2_nn : 0 ≤ ∫ r in Ioc s t, ∫ y : ℝ,
      lineHeatKernel α (t - r) (x - y) ^ 2 * lineHeatKernel α r y ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
      integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  nlinarith [Real.sqrt_nonneg (t - s), abs_nonneg (x - x')]

end NarrowWedgeIncrements

end ProbabilityTheory.SheCore
