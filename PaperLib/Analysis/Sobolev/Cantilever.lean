module

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# One-Dimensional Sobolev Multiplication, Cantilever Inequalities, and Fourth-Order IBP

This module develops one-dimensional Banach-algebra multiplication on `W^{1,p}(a, b)` and
`W^{2,p}(a, b)` (`1 ≤ p ≤ ∞`, `a < b`), a higher-order weak-derivative ladder connecting
`W^{4,p}(a, b)` to `W^{2,p}(a, b)` with classical `C⁴` constructors and `[a, b]` trace
identifications, the closed clamped-left Sobolev subspace with its Taylor integral representation
and sharp `L²` cantilever trace and Poincaré inequalities, and twice-iterated as well as
variable-rigidity fourth-order Sobolev integration by parts.

## Main declarations

* `TauCeti.W1p.intervalMulBL`, `TauCeti.W1p.intervalMulBL_comm`,
  `TauCeti.W1p.value_intervalMulBL_ae`, `TauCeti.W1p.intervalRepresentativeL_intervalMulBL`,
  `TauCeti.W1p.gradient_intervalMulBL_ae`,
  `TauCeti.W1p.gradient_intervalMulBL_intervalRepresentativeL_ae`: bounded bilinear pointwise
  multiplication on `W^{1,p}(a, b)` and first-order weak Leibniz rules.
* `TauCeti.Wkp.intervalMulTwoBL`, `TauCeti.Wkp.intervalMulTwoBL_comm`,
  `TauCeti.Wkp.lowerOrder_one_intervalMulTwoBL`, `TauCeti.Wkp.value_intervalMulTwoBL_ae`,
  `TauCeti.Wkp.derivW1pL_intervalMulTwoBL`,
  `TauCeti.Wkp.derivIntervalRepresentativeL_intervalMulTwoBL`,
  `TauCeti.Wkp.gradient_derivW1pL_intervalMulTwoBL_ae`: bounded bilinear pointwise multiplication
  on `W^{2,p}(a, b)` and first- and second-order weak Leibniz rules.
* `TauCeti.Wkp.toW2pL`, `TauCeti.Wkp.value_toW2pL`, `TauCeti.Wkp.derivWkpL`,
  `TauCeti.Wkp.lowerOrder_derivWkpL`, `TauCeti.Wkp.hasWeakLineDerivOn_derivWkpL`,
  `TauCeti.Wkp.secondDerivW2pL`, `TauCeti.Wkp.value_secondDerivW2pL`,
  `TauCeti.Wkp.exists_four_of_contDiffOn`, `TauCeti.Wkp.exists_four_of_contDiffOn_Icc`:
  higher-order 1D weak-derivative ladder and classical `C⁴` constructors.
* `TauCeti.Wkp.clampedSubmodule`, `TauCeti.Wkp.mem_clampedSubmodule_iff`,
  `TauCeti.Wkp.isClosed_clampedSubmodule`,
  `TauCeti.Wkp.derivIntervalRepresentativeL_eq_integral_of_mem_clampedSubmodule`,
  `TauCeti.Wkp.intervalRepresentativeL_eq_taylor_integral_of_mem_clampedSubmodule`,
  `TauCeti.Wkp.sq_derivIntervalRepresentativeL_le_of_mem_clampedSubmodule`,
  `TauCeti.Wkp.sq_derivIntervalRepresentativeL_right_le_of_mem_clampedSubmodule`,
  `TauCeti.Wkp.integral_sq_gradient_le_of_mem_clampedSubmodule`,
  `TauCeti.Wkp.sq_intervalRepresentativeL_le_of_mem_clampedSubmodule`,
  `TauCeti.Wkp.sq_intervalRepresentativeL_right_le_of_mem_clampedSubmodule`,
  `TauCeti.Wkp.integral_sq_value_le_of_mem_clampedSubmodule`,
  `TauCeti.Wkp.exists_mem_clampedSubmodule_sq_sub`,
  `TauCeti.Wkp.exists_not_mem_clampedSubmodule_violating_poincare`: closed clamped-left subspace,
  Taylor formula, sharp cantilever inequalities, and sharpness/counterexample witnesses.
* `TauCeti.Wkp.integral_secondDeriv_mul_intervalRepresentativeL_eq`,
  `TauCeti.Wkp.integral_weightedFourthDeriv_mul_eq`,
  `TauCeti.Wkp.integral_weightedFourthDeriv_mul_eq_of_mem_clampedSubmodule`: twice-iterated and
  variable-rigidity fourth-order Sobolev integration by parts.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace TauCeti intervalIntegral
open scoped ContDiff ENNReal Interval Topology

/-! ### Section 1: Pointwise multiplication on `W^{1,p}(a, b)` and `W^{2,p}(a, b)` -/

namespace TauCeti.W1p

section IntervalMultiplicationW1p

variable {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

local instance instIsFiniteMeasureCantileverIooW1p : IsFiniteMeasure (volume.restrict
    ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

omit [Fact (1 ≤ p)] in
private lemma hasWeakFDerivOn_of_hasWeakLineDerivOn_one {f f' : ℝ → ℝ}
    (hf : MemLp f p (volume.restrict (Ioo a b))) (hf' : MemLp f' p (volume.restrict (Ioo a b)))
    (hd : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f f' 1) :
    HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (hf.toLp f)
      (fun x ↦ innerSL ℝ (hf'.toLp f' x)) := by
  refine hasWeakFDerivOn_iff.2 fun v ↦ ?_
  have hsmul := hd.smul_direction v
  simp only [smul_eq_mul, mul_one] at hsmul
  refine (hsmul.congr_ae hf.coeFn_toLp.symm).congr_ae_deriv (hf'.coeFn_toLp.mono fun x hx ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul, hx, innerSL_apply_apply, RCLike.inner_apply, conj_trivial]

private lemma intervalRepresentativeL_inj (hab : a < b) :
    Function.Injective (W1p.intervalRepresentativeL (p := p) hab) := fun u v h ↦ by
  refine W1p.ext_value (Lp.ext ?_)
  filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab u,
    W1p.value_ae_eq_intervalRepresentativeL hab v] with t hu hv
  rw [hu, hv, h]

private lemma memLp_intervalRepresentativeL_mul (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) {h : ℝ → ℝ}
    (hh : MemLp h p (volume.restrict (Ioo a b))) :
    MemLp (fun t ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le t) * h t)
      p (volume.restrict (Ioo a b)) := by
  have hc := (W1p.intervalRepresentativeL hab u).continuous.comp (continuous_projIcc (h := hab.le))
  refine MemLp.of_le (hh.const_mul ‖W1p.intervalRepresentativeL hab u‖)
    (hc.aestronglyMeasurable.mul hh.aestronglyMeasurable) (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (norm_nonneg (W1p.intervalRepresentativeL hab u))]
  exact mul_le_mul_of_nonneg_right
    (ContinuousMap.norm_coe_le_norm (W1p.intervalRepresentativeL hab u) (projIcc a b hab.le t))
    (norm_nonneg (h t))

private lemma memLp_intervalMul_value (hab : a < b) (u v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    MemLp (fun t ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le t) *
      W1p.intervalRepresentativeL hab v (projIcc a b hab.le t)) p (volume.restrict (Ioo a b)) :=
  (memLp_intervalRepresentativeL_mul hab u (Lp.memLp (W1p.value v))).ae_eq <|
    (W1p.value_ae_eq_intervalRepresentativeL hab v).mono fun _ ht ↦ by rw [ht]

private lemma memLp_intervalMul_gradient (hab : a < b) (u v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    MemLp (fun t ↦ W1p.gradient u t * W1p.intervalRepresentativeL hab v (projIcc a b hab.le t) +
      W1p.intervalRepresentativeL hab u (projIcc a b hab.le t) * W1p.gradient v t)
      p (volume.restrict (Ioo a b)) :=
  ((memLp_intervalRepresentativeL_mul hab v (Lp.memLp (W1p.gradient u))).ae_eq
    (Eventually.of_forall fun _ ↦ mul_comm _ _)).add
    (memLp_intervalRepresentativeL_mul hab u (Lp.memLp (W1p.gradient v)))

private lemma hasWeakLineDerivOn_intervalMul (hab : a < b)
    (u v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le t) *
        W1p.intervalRepresentativeL hab v (projIcc a b hab.le t))
      (fun t ↦ W1p.gradient u t * W1p.intervalRepresentativeL hab v (projIcc a b hab.le t) +
        W1p.intervalRepresentativeL hab u (projIcc a b hab.le t) * W1p.gradient v t) 1 := by
  set f : ℝ → ℝ := fun t ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le t)
  set g : ℝ → ℝ := fun t ↦ W1p.intervalRepresentativeL hab v (projIcc a b hab.le t)
  set d : ℝ → ℝ := fun t ↦ W1p.gradient u t * g t + f t * W1p.gradient v t
  have hprod : AbsolutelyContinuousOnInterval (fun t ↦ f t * g t) a b := by
    have hmul : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ q.1 * q.2) := contDiff_mul
    exact ((W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab u).prodMk
      (W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab v)).comp_of_contDiffAt
      (φ := fun q : ℝ × ℝ ↦ q.1 * q.2) fun _ _ ↦ hmul.contDiffAt
  have hw := (hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo a b, isOpen_Ioo⟩)
    (v := (1 : ℝ)) (f a * g a)).add
    (hasWeakLineDerivOn_intervalIntegral_left
      ((memLp_intervalMul_gradient hab u v).integrable Fact.out))
  refine (hw.congr_ae ?_).congr_ae_deriv (EventuallyEq.of_eq (zero_add d))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hsub : uIcc a t ⊆ uIcc a b :=
    uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc (Ioo_subset_Icc_self ht))
  have hder : ∀ᵐ s, s ∈ uIoc a t → HasDerivAt (fun r ↦ f r * g r) (d s) s := by
    filter_upwards [W1p.ae_hasDerivAt_intervalRepresentativeL hab u,
      W1p.ae_hasDerivAt_intervalRepresentativeL hab v] with s hsu hsv hsI
    rw [uIoc_of_le ht.1.le] at hsI
    exact (hsu (by rw [uIoc_of_le hab.le]; exact ⟨hsI.1, hsI.2.trans ht.2.le⟩)).mul
      (hsv (by rw [uIoc_of_le hab.le]; exact ⟨hsI.1, hsI.2.trans ht.2.le⟩))
  have hftc : ∫ s in a..t, d s = f t * g t - f a * g a :=
    (hprod.mono hsub).integral_eq_sub_of_ae_hasDerivAt hder
  simp only [Pi.add_apply]; linarith

private def intervalMulFun (hab : a < b) (u v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p :=
  W1p.mk ((memLp_intervalMul_value hab u v).toLp _) ((memLp_intervalMul_gradient hab u v).toLp _)
    (hasWeakFDerivOn_of_hasWeakLineDerivOn_one (memLp_intervalMul_value hab u v)
      (memLp_intervalMul_gradient hab u v) (hasWeakLineDerivOn_intervalMul hab u v))

private lemma value_intervalMulFun_ae (hab : a < b) (u v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    (W1p.value (intervalMulFun hab u v) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le t) *
        W1p.intervalRepresentativeL hab v (projIcc a b hab.le t) := by
  rw [intervalMulFun, W1p.value_mk]; exact (memLp_intervalMul_value hab u v).coeFn_toLp

private lemma gradient_intervalMulFun_ae (hab : a < b) (u v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    (W1p.gradient (intervalMulFun hab u v) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ W1p.gradient u t * W1p.intervalRepresentativeL hab v (projIcc a b hab.le t) +
        W1p.intervalRepresentativeL hab u (projIcc a b hab.le t) * W1p.gradient v t := by
  rw [intervalMulFun, W1p.gradient_mk]; exact (memLp_intervalMul_gradient hab u v).coeFn_toLp

private lemma intervalRepresentativeL_intervalMulFun (hab : a < b)
    (u v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    W1p.intervalRepresentativeL hab (intervalMulFun hab u v) =
      W1p.intervalRepresentativeL hab u * W1p.intervalRepresentativeL hab v :=
  (W1p.intervalRepresentativeL_eq_iff hab _ _).2 (value_intervalMulFun_ae hab u v)

private lemma norm_intervalMulFun_le (hab : a < b) (u v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    ‖intervalMulFun hab u v‖ ≤ 3 * ‖W1p.intervalRepresentativeL (p := p) hab‖ * ‖u‖ * ‖v‖ := by
  set U := ‖W1p.intervalRepresentativeL hab u‖
  set V := ‖W1p.intervalRepresentativeL hab v‖
  have hval : ‖W1p.value (intervalMulFun hab u v)‖ ≤ U * ‖W1p.value v‖ := by
    have hU : 0 ≤ U := norm_nonneg _
    rw [← Real.norm_of_nonneg hU, ← norm_smul]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [value_intervalMulFun_ae hab u v, W1p.value_ae_eq_intervalRepresentativeL hab v,
      Lp.coeFn_smul U (W1p.value v)] with t ht hvt hsm
    rw [ht, ← hvt, hsm, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Real.norm_of_nonneg hU]
    exact mul_le_mul_of_nonneg_right
      (ContinuousMap.norm_coe_le_norm (W1p.intervalRepresentativeL hab u) (projIcc a b hab.le t))
      (norm_nonneg (W1p.value v t))
  have hgrad : ‖W1p.gradient (intervalMulFun hab u v)‖ ≤
      V * ‖W1p.gradient u‖ + U * ‖W1p.gradient v‖ := by
    refine Lp.norm_le_add_of_ae_norm_le (norm_nonneg _) (norm_nonneg _)
      ((gradient_intervalMulFun_ae hab u v).mono fun t ht ↦ ?_)
    rw [ht]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, mul_comm ‖W1p.gradient u t‖]
      exact mul_le_mul_of_nonneg_right
        (ContinuousMap.norm_coe_le_norm (W1p.intervalRepresentativeL hab v) (projIcc a b hab.le t))
        (norm_nonneg _)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (ContinuousMap.norm_coe_le_norm (W1p.intervalRepresentativeL hab u) (projIcc a b hab.le t))
        (norm_nonneg _)
  have hsum := W1p.norm_le_norm_value_add_norm_gradient (intervalMulFun hab u v)
  have h1 : U * ‖W1p.value v‖ ≤ ‖W1p.intervalRepresentativeL (p := p) hab‖ * ‖u‖ * ‖v‖ :=
    mul_le_mul ((W1p.intervalRepresentativeL (p := p) hab).le_opNorm u)
      (W1p.norm_value_le v) (norm_nonneg _) (by positivity)
  have h2 : V * ‖W1p.gradient u‖ ≤ ‖W1p.intervalRepresentativeL (p := p) hab‖ * ‖u‖ * ‖v‖ := by
    calc
      V * ‖W1p.gradient u‖ ≤ (‖W1p.intervalRepresentativeL (p := p) hab‖ * ‖v‖) * ‖u‖ :=
        mul_le_mul ((W1p.intervalRepresentativeL (p := p) hab).le_opNorm v)
          (W1p.norm_gradient_le u) (norm_nonneg _) (by positivity)
      _ = ‖W1p.intervalRepresentativeL (p := p) hab‖ * ‖u‖ * ‖v‖ := by ring
  have h3 : U * ‖W1p.gradient v‖ ≤ ‖W1p.intervalRepresentativeL (p := p) hab‖ * ‖u‖ * ‖v‖ :=
    mul_le_mul ((W1p.intervalRepresentativeL (p := p) hab).le_opNorm u)
      (W1p.norm_gradient_le v) (norm_nonneg _) (by positivity)
  linarith

/-- **Pointwise Sobolev multiplication on `W^{1,p}(a, b)` (`1 ≤ p ≤ ∞`) as a bounded bilinear
operator.** Every factor in `W^{1,p}(a, b)` admits a bounded absolutely continuous representative
on `[a, b]`, so the pointwise product defines a bounded bilinear map on `W^{1,p}(a, b)`. -/
def intervalMulBL (hab : a < b) :
    W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p →L[ℝ]
      W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p →L[ℝ] W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (intervalMulFun hab)
      (fun u₁ u₂ v ↦ intervalRepresentativeL_inj hab <| by
        rw [map_add, intervalRepresentativeL_intervalMulFun, intervalRepresentativeL_intervalMulFun,
          intervalRepresentativeL_intervalMulFun, map_add, add_mul])
      (fun c u v ↦ intervalRepresentativeL_inj hab <| by
        rw [map_smul, intervalRepresentativeL_intervalMulFun,
          intervalRepresentativeL_intervalMulFun, map_smul, smul_mul_assoc])
      (fun u v₁ v₂ ↦ intervalRepresentativeL_inj hab <| by
        rw [map_add, intervalRepresentativeL_intervalMulFun, intervalRepresentativeL_intervalMulFun,
          intervalRepresentativeL_intervalMulFun, map_add, mul_add])
      (fun c u v ↦ intervalRepresentativeL_inj hab <| by
        rw [map_smul, intervalRepresentativeL_intervalMulFun,
          intervalRepresentativeL_intervalMulFun, map_smul, mul_smul_comm]))
    (3 * ‖W1p.intervalRepresentativeL (p := p) hab‖) (norm_intervalMulFun_le hab)

/-- The canonical continuous representative of `W1p.intervalMulBL hab u v` on `[a, b]` is the
pointwise product of the continuous representatives of `u` and `v`. -/
@[simp↓]
theorem intervalRepresentativeL_intervalMulBL (hab : a < b)
    (u v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    W1p.intervalRepresentativeL hab (W1p.intervalMulBL hab u v) =
      W1p.intervalRepresentativeL hab u * W1p.intervalRepresentativeL hab v :=
  intervalRepresentativeL_intervalMulFun hab u v

/-- Pointwise Sobolev multiplication on `W^{1,p}(a, b)` is commutative. -/
theorem intervalMulBL_comm (hab : a < b) (u v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    W1p.intervalMulBL hab u v = W1p.intervalMulBL hab v u :=
  intervalRepresentativeL_inj hab <| by
    rw [W1p.intervalRepresentativeL_intervalMulBL, W1p.intervalRepresentativeL_intervalMulBL,
      mul_comm]

/-- Almost everywhere on `(a, b)`, the `L^p` value of `W1p.intervalMulBL hab u v` is the pointwise
product of `W1p.value u` and `W1p.value v`. -/
theorem value_intervalMulBL_ae (hab : a < b) (u v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    (W1p.value (W1p.intervalMulBL hab u v) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ W1p.value u x * W1p.value v x := by
  filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab (W1p.intervalMulBL hab u v),
    W1p.value_ae_eq_intervalRepresentativeL hab u,
    W1p.value_ae_eq_intervalRepresentativeL hab v] with x hmul hu hv
  rw [hmul, W1p.intervalRepresentativeL_intervalMulBL, ContinuousMap.mul_apply, ← hu, ← hv]

/-- **First-order weak Leibniz rule (representative form):** almost everywhere on `(a, b)`, the
weak gradient of `W1p.intervalMulBL hab u v` equals `u' * v_rep + u_rep * v'`. -/
theorem gradient_intervalMulBL_intervalRepresentativeL_ae (hab : a < b)
    (u v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    (W1p.gradient (W1p.intervalMulBL hab u v) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ W1p.gradient u x * W1p.intervalRepresentativeL hab v (projIcc a b hab.le x) +
        W1p.intervalRepresentativeL hab u (projIcc a b hab.le x) * W1p.gradient v x :=
  gradient_intervalMulFun_ae hab u v

/-- **First-order weak Leibniz rule (`L^p`-value form):** almost everywhere on `(a, b)`, the weak
gradient of `W1p.intervalMulBL hab u v` equals `u' * v + u * v'`. -/
theorem gradient_intervalMulBL_ae (hab : a < b) (u v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    (W1p.gradient (W1p.intervalMulBL hab u v) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ W1p.gradient u x * W1p.value v x + W1p.value u x * W1p.gradient v x := by
  filter_upwards [W1p.gradient_intervalMulBL_intervalRepresentativeL_ae hab u v,
    W1p.value_ae_eq_intervalRepresentativeL hab u,
    W1p.value_ae_eq_intervalRepresentativeL hab v] with x hgrad hu hv
  rw [hgrad, ← hu, ← hv]

end IntervalMultiplicationW1p

end TauCeti.W1p

namespace TauCeti.Wkp

private lemma intervalIntegral_congr_ae_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo a b)] g) : ∫ x in a..b, f x = ∫ x in a..b, g x := by
  rw [integral_of_le hab, integral_Ioc_eq_integral_Ioo, integral_congr_ae h,
    ← integral_Ioc_eq_integral_Ioo, ← integral_of_le hab]

section IntervalMultiplicationWkp

variable {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

local instance instIsFiniteMeasureCantileverIooWkp : IsFiniteMeasure (volume.restrict
    ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

private def smulOneCLM : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) :=
  ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)

private lemma gradient_intervalMulBL_eq_value_leibniz (hab : a < b)
    (u v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    W1p.gradient (W1p.intervalMulBL hab (Wkp.firstOrderL 1 u) (Wkp.firstOrderL 1 v)) =
      W1p.value (W1p.intervalMulBL hab (Wkp.derivW1pL a b p u) (Wkp.firstOrderL 1 v) +
        W1p.intervalMulBL hab (Wkp.firstOrderL 1 u) (Wkp.derivW1pL a b p v)) := by
  rw [← W1p.valueL_apply (_ + _), map_add, W1p.valueL_apply, W1p.valueL_apply]
  apply Lp.ext
  filter_upwards [W1p.gradient_intervalMulBL_ae hab (Wkp.firstOrderL 1 u) (Wkp.firstOrderL 1 v),
    Lp.coeFn_add (W1p.value (W1p.intervalMulBL hab (Wkp.derivW1pL a b p u) (Wkp.firstOrderL 1 v)))
      (W1p.value (W1p.intervalMulBL hab (Wkp.firstOrderL 1 u) (Wkp.derivW1pL a b p v))),
    W1p.value_intervalMulBL_ae hab (Wkp.derivW1pL a b p u) (Wkp.firstOrderL 1 v),
    W1p.value_intervalMulBL_ae hab (Wkp.firstOrderL 1 u) (Wkp.derivW1pL a b p v)]
    with x hgrad hadd h1 h2
  rw [hgrad, hadd, Pi.add_apply, h1, h2, Wkp.value_derivW1pL u, Wkp.value_derivW1pL v,
    ← Wkp.firstOrder_one u, ← Wkp.firstOrder_one v, Wkp.firstOrderL_apply, Wkp.firstOrderL_apply]

private def intervalMulTwoFun (hab : a < b) (u v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2 :=
  let w₁ := W1p.intervalMulBL hab (Wkp.firstOrderL 1 u) (Wkp.firstOrderL 1 v)
  let dw := W1p.intervalMulBL hab (Wkp.derivW1pL a b p u) (Wkp.firstOrderL 1 v) +
    W1p.intervalMulBL hab (Wkp.firstOrderL 1 u) (Wkp.derivW1pL a b p v)
  let D := smulOneCLM.compLpL p (volume.restrict (Ioo a b)) (W1p.gradient dw)
  Wkp.mk 0 w₁ D <| by
    rw [Wkp.iteratedGradient_zero (w₁ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 1),
      gradient_intervalMulBL_eq_value_leibniz hab u v]
    refine (W1p.hasWeakFDerivOn dw).congr_ae_deriv ?_
    filter_upwards [smulOneCLM.coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := p)
      (W1p.gradient dw)] with x hx
    exact ContinuousLinearMap.ext fun y ↦ by
      rw [hx]; simp [smulOneCLM, innerSL_apply_apply, RCLike.inner_apply]

private lemma lowerOrder_one_intervalMulTwoFun (hab : a < b)
    (u v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    Wkp.lowerOrder 1 (intervalMulTwoFun hab u v) =
      W1p.intervalMulBL hab (Wkp.firstOrderL 1 u) (Wkp.firstOrderL 1 v) :=
  Wkp.lowerOrder_mk 0 _ _ _

private lemma norm_intervalMulTwoFun_le (hab : a < b)
    (u v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    ‖intervalMulTwoFun hab u v‖ ≤ 5 * ‖W1p.intervalMulBL (p := p) hab‖ * ‖u‖ * ‖v‖ := by
  set M := ‖W1p.intervalMulBL (p := p) hab‖
  have hM : 0 ≤ M := norm_nonneg _
  set w₁ := W1p.intervalMulBL hab (Wkp.firstOrderL 1 u) (Wkp.firstOrderL 1 v)
  set dw := W1p.intervalMulBL hab (Wkp.derivW1pL a b p u) (Wkp.firstOrderL 1 v) +
    W1p.intervalMulBL hab (Wkp.firstOrderL 1 u) (Wkp.derivW1pL a b p v)
  have hsum : ‖intervalMulTwoFun hab u v‖ ≤
      ‖w₁‖ + ‖smulOneCLM.compLpL p (volume.restrict (Ioo a b)) (W1p.gradient dw)‖ := by
    have h := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 (intervalMulTwoFun hab u v)
    rwa [lowerOrder_one_intervalMulTwoFun, show Wkp.iteratedGradient 1 (intervalMulTwoFun hab u v) =
      smulOneCLM.compLpL p (volume.restrict (Ioo a b)) (W1p.gradient dw) from
      Wkp.iteratedGradient_mk 0 _ _ _] at h
  have hu₁ : ‖Wkp.firstOrderL 1 u‖ ≤ ‖u‖ := by
    rw [Wkp.firstOrderL_apply, Wkp.firstOrder_one]; exact Wkp.norm_lowerOrder_le 1 u
  have hv₁ : ‖Wkp.firstOrderL 1 v‖ ≤ ‖v‖ := by
    rw [Wkp.firstOrderL_apply, Wkp.firstOrder_one]; exact Wkp.norm_lowerOrder_le 1 v
  have hw₁ : ‖w₁‖ ≤ M * ‖u‖ * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm₂ _ _ _).trans <|
      mul_le_mul (mul_le_mul_of_nonneg_left hu₁ hM) hv₁ (norm_nonneg _) (by positivity)
  have hsmulOne : ‖smulOneCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) fun _ ↦ by
        simp [smulOneCLM, mul_comm]
  have hcomp : ‖smulOneCLM.compLpL p (volume.restrict (Ioo a b))‖ ≤ 1 :=
    (ContinuousLinearMap.norm_compLpL_le (p := p) (μ := volume.restrict (Ioo a b))
      (L := smulOneCLM)).trans hsmulOne
  have hD : ‖smulOneCLM.compLpL p (volume.restrict (Ioo a b)) (W1p.gradient dw)‖ ≤ ‖dw‖ :=
    ((ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right hcomp (norm_nonneg _)).trans_eq (one_mul _))).trans
      (W1p.norm_gradient_le dw)
  have hdu : ‖Wkp.derivW1pL a b p u‖ ≤ 2 * ‖u‖ :=
    ((Wkp.derivW1pL a b p).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right Wkp.norm_derivW1pL_le (norm_nonneg u))
  have hdv : ‖Wkp.derivW1pL a b p v‖ ≤ 2 * ‖v‖ :=
    ((Wkp.derivW1pL a b p).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right Wkp.norm_derivW1pL_le (norm_nonneg v))
  have hdw1 : ‖W1p.intervalMulBL hab (Wkp.derivW1pL a b p u) (Wkp.firstOrderL 1 v)‖ ≤
      2 * M * ‖u‖ * ‖v‖ := by
    calc
      ‖W1p.intervalMulBL hab (Wkp.derivW1pL a b p u) (Wkp.firstOrderL 1 v)‖
          ≤ M * (2 * ‖u‖) * ‖v‖ :=
        (ContinuousLinearMap.le_opNorm₂ _ _ _).trans <|
          mul_le_mul (mul_le_mul_of_nonneg_left hdu hM) hv₁ (norm_nonneg _)
            (mul_nonneg hM (by positivity))
      _ = 2 * M * ‖u‖ * ‖v‖ := by ring
  have hdw2 : ‖W1p.intervalMulBL hab (Wkp.firstOrderL 1 u) (Wkp.derivW1pL a b p v)‖ ≤
      2 * M * ‖u‖ * ‖v‖ := by
    calc
      ‖W1p.intervalMulBL hab (Wkp.firstOrderL 1 u) (Wkp.derivW1pL a b p v)‖
          ≤ M * ‖u‖ * (2 * ‖v‖) :=
        (ContinuousLinearMap.le_opNorm₂ _ _ _).trans <|
          mul_le_mul (mul_le_mul_of_nonneg_left hu₁ hM) hdv (norm_nonneg _)
            (mul_nonneg hM (norm_nonneg _))
      _ = 2 * M * ‖u‖ * ‖v‖ := by ring
  have htri := norm_add_le (W1p.intervalMulBL hab (Wkp.derivW1pL a b p u) (Wkp.firstOrderL 1 v))
    (W1p.intervalMulBL hab (Wkp.firstOrderL 1 u) (Wkp.derivW1pL a b p v))
  linarith

private lemma ext_firstOrderL_one {x y : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2}
    (h : Wkp.firstOrderL 1 x = Wkp.firstOrderL 1 y) : x = y := by
  rw [Wkp.firstOrderL_apply, Wkp.firstOrderL_apply, Wkp.firstOrder_one, Wkp.firstOrder_one] at h
  exact Wkp.ext_lowerOrder 1 h

private lemma firstOrderL_one_intervalMulTwoFun (hab : a < b)
    (u v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    Wkp.firstOrderL 1 (intervalMulTwoFun hab u v) =
      W1p.intervalMulBL hab (Wkp.firstOrderL 1 u) (Wkp.firstOrderL 1 v) := by
  rw [Wkp.firstOrderL_apply, Wkp.firstOrder_one]
  exact lowerOrder_one_intervalMulTwoFun hab u v

private lemma intervalMulTwoFun_add_left (hab : a < b)
    (u₁ u₂ v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    intervalMulTwoFun hab (u₁ + u₂) v =
      intervalMulTwoFun hab u₁ v + intervalMulTwoFun hab u₂ v :=
  ext_firstOrderL_one <| by
    rw [(Wkp.firstOrderL 1).map_add, firstOrderL_one_intervalMulTwoFun,
      firstOrderL_one_intervalMulTwoFun, firstOrderL_one_intervalMulTwoFun,
      (Wkp.firstOrderL 1).map_add, (W1p.intervalMulBL hab).map_add, add_apply]

private lemma intervalMulTwoFun_smul_left (hab : a < b) (c : ℝ)
    (u v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    intervalMulTwoFun hab (c • u) v = c • intervalMulTwoFun hab u v :=
  ext_firstOrderL_one <| by
    rw [(Wkp.firstOrderL 1).map_smul, firstOrderL_one_intervalMulTwoFun,
      firstOrderL_one_intervalMulTwoFun, (Wkp.firstOrderL 1).map_smul,
      (W1p.intervalMulBL hab).map_smul, smul_apply]

private lemma intervalMulTwoFun_add_right (hab : a < b)
    (u v₁ v₂ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    intervalMulTwoFun hab u (v₁ + v₂) =
      intervalMulTwoFun hab u v₁ + intervalMulTwoFun hab u v₂ :=
  ext_firstOrderL_one <| by
    rw [(Wkp.firstOrderL 1).map_add, firstOrderL_one_intervalMulTwoFun,
      firstOrderL_one_intervalMulTwoFun, firstOrderL_one_intervalMulTwoFun,
      (Wkp.firstOrderL 1).map_add, (W1p.intervalMulBL hab (Wkp.firstOrderL 1 u)).map_add]

private lemma intervalMulTwoFun_smul_right (hab : a < b) (c : ℝ)
    (u v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    intervalMulTwoFun hab u (c • v) = c • intervalMulTwoFun hab u v :=
  ext_firstOrderL_one <| by
    rw [(Wkp.firstOrderL 1).map_smul, firstOrderL_one_intervalMulTwoFun,
      firstOrderL_one_intervalMulTwoFun, (Wkp.firstOrderL 1).map_smul,
      (W1p.intervalMulBL hab (Wkp.firstOrderL 1 u)).map_smul]

/-- **Pointwise Sobolev multiplication on `W^{2,p}(a, b)` (`1 ≤ p ≤ ∞`) as a bounded bilinear
operator.** Lifts `W1p.intervalMulBL` to second order via the weak Leibniz derivative in
`W^{1,p}(a, b)`. -/
def intervalMulTwoBL (hab : a < b) :
    Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2 →L[ℝ]
      Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2 →L[ℝ] Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2 :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (intervalMulTwoFun (p := p) hab)
      (intervalMulTwoFun_add_left hab) (intervalMulTwoFun_smul_left hab)
      (intervalMulTwoFun_add_right hab) (intervalMulTwoFun_smul_right hab))
    (5 * ‖W1p.intervalMulBL (p := p) hab‖) (norm_intervalMulTwoFun_le hab)

/-- Forgetting the second derivative of `Wkp.intervalMulTwoBL hab u v` recovers
`W1p.intervalMulBL hab` applied to the first-order parts. -/
theorem lowerOrder_one_intervalMulTwoBL (hab : a < b)
    (u v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    Wkp.lowerOrder 1 (Wkp.intervalMulTwoBL hab u v) =
      W1p.intervalMulBL hab (Wkp.lowerOrder 1 u) (Wkp.lowerOrder 1 v) := by
  change Wkp.lowerOrder 1 (intervalMulTwoFun hab u v) = _
  rw [lowerOrder_one_intervalMulTwoFun, Wkp.firstOrderL_apply, Wkp.firstOrderL_apply,
    Wkp.firstOrder_one, Wkp.firstOrder_one]

/-- Pointwise Sobolev multiplication on `W^{2,p}(a, b)` is commutative. -/
theorem intervalMulTwoBL_comm (hab : a < b) (u v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    Wkp.intervalMulTwoBL hab u v = Wkp.intervalMulTwoBL hab v u := by
  apply Wkp.ext_lowerOrder 1
  rw [Wkp.lowerOrder_one_intervalMulTwoBL, Wkp.lowerOrder_one_intervalMulTwoBL,
    ← Wkp.firstOrder_one u, ← Wkp.firstOrder_one v, W1p.intervalMulBL_comm]

/-- Almost everywhere on `(a, b)`, the `L^p` value of `Wkp.intervalMulTwoBL hab u v` is the
pointwise product of `Wkp.value 2 u` and `Wkp.value 2 v`. -/
theorem value_intervalMulTwoBL_ae (hab : a < b) (u v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    (Wkp.value 2 (Wkp.intervalMulTwoBL hab u v) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ Wkp.value 2 u x * Wkp.value 2 v x := by
  rw [← Wkp.value_lowerOrder_one (Wkp.intervalMulTwoBL hab u v),
    Wkp.lowerOrder_one_intervalMulTwoBL, ← Wkp.firstOrder_one u, ← Wkp.firstOrder_one v]
  filter_upwards [W1p.value_intervalMulBL_ae hab (Wkp.firstOrder 1 u) (Wkp.firstOrder 1 v)]
    with x hx
  rwa [Wkp.value_firstOrder, Wkp.value_firstOrder] at hx

/-- **`W^{1,p}`-level Leibniz rule on `W^{2,p}(a, b)`.** The weak first derivative of
`Wkp.intervalMulTwoBL hab u v` in `W^{1,p}(a, b)` decomposes as `u' * v + u * v'`. -/
theorem derivW1pL_intervalMulTwoBL (hab : a < b) (u v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    Wkp.derivW1pL a b p (Wkp.intervalMulTwoBL hab u v) =
      W1p.intervalMulBL hab (Wkp.derivW1pL a b p u) (Wkp.lowerOrder 1 v) +
        W1p.intervalMulBL hab (Wkp.lowerOrder 1 u) (Wkp.derivW1pL a b p v) := by
  apply W1p.ext_value
  rw [Wkp.value_derivW1pL, Wkp.lowerOrder_one_intervalMulTwoBL, ← Wkp.firstOrder_one u,
    ← Wkp.firstOrder_one v, ← Wkp.firstOrderL_apply, ← Wkp.firstOrderL_apply]
  exact gradient_intervalMulBL_eq_value_leibniz hab u v

/-- **`C([a, b])`-level Leibniz rule on `W^{2,p}(a, b)`.** The continuous representative of the
weak first derivative of `Wkp.intervalMulTwoBL hab u v` satisfies the product rule everywhere on
`[a, b]`. -/
theorem derivIntervalRepresentativeL_intervalMulTwoBL (hab : a < b)
    (u v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    Wkp.derivIntervalRepresentativeL hab (Wkp.intervalMulTwoBL hab u v) =
      Wkp.derivIntervalRepresentativeL hab u *
        W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 v) +
      W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) *
        Wkp.derivIntervalRepresentativeL hab v := by
  rw [Wkp.derivIntervalRepresentativeL_def, Wkp.derivW1pL_intervalMulTwoBL,
    ← Wkp.firstOrder_one u, ← Wkp.firstOrder_one v, map_add,
    W1p.intervalRepresentativeL_intervalMulBL, W1p.intervalRepresentativeL_intervalMulBL,
    ← Wkp.derivIntervalRepresentativeL_def, ← Wkp.derivIntervalRepresentativeL_def]

/-- **Second-order weak Leibniz rule on `W^{2,p}(a, b)`.** Almost everywhere on `(a, b)`, the weak
second derivative of `Wkp.intervalMulTwoBL hab u v` equals `u'' * v + 2 * u' * v' + u * v''`. -/
theorem gradient_derivW1pL_intervalMulTwoBL_ae (hab : a < b)
    (u v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    (W1p.gradient (Wkp.derivW1pL a b p (Wkp.intervalMulTwoBL hab u v)) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦
        W1p.gradient (Wkp.derivW1pL a b p u) x *
          W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 v) (projIcc a b hab.le x) +
        2 * Wkp.derivIntervalRepresentativeL hab u (projIcc a b hab.le x) *
          Wkp.derivIntervalRepresentativeL hab v (projIcc a b hab.le x) +
        W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) (projIcc a b hab.le x) *
          W1p.gradient (Wkp.derivW1pL a b p v) x := by
  have hgu' := Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hab u
  have hgv' := Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hab v
  rw [← Wkp.firstOrder_one u] at hgu'
  rw [← Wkp.firstOrder_one v] at hgv'
  rw [Wkp.derivW1pL_intervalMulTwoBL, ← Wkp.firstOrder_one u, ← Wkp.firstOrder_one v,
    W1p.gradient_add]
  filter_upwards [Lp.coeFn_add
      (W1p.gradient (W1p.intervalMulBL hab (Wkp.derivW1pL a b p u) (Wkp.firstOrder 1 v)))
      (W1p.gradient (W1p.intervalMulBL hab (Wkp.firstOrder 1 u) (Wkp.derivW1pL a b p v))),
    W1p.gradient_intervalMulBL_intervalRepresentativeL_ae hab
      (Wkp.derivW1pL a b p u) (Wkp.firstOrder 1 v),
    W1p.gradient_intervalMulBL_intervalRepresentativeL_ae hab
      (Wkp.firstOrder 1 u) (Wkp.derivW1pL a b p v), hgu', hgv']
    with x hadd h1 h2 hgu hgv
  rw [hadd, Pi.add_apply, h1, h2, hgu, hgv, ← Wkp.derivIntervalRepresentativeL_def,
    ← Wkp.derivIntervalRepresentativeL_def]
  ring

end IntervalMultiplicationWkp

/-! ### Section 2: Higher-order 1D weak-derivative ladder and classical `C⁴` constructors -/

section HigherDerivLadder

/-- Two-step continuous lower-order projection `W^{4,p}(a, b) →L[ℝ] W^{2,p}(a, b)`. -/
def toW2pL (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4 →L[ℝ] Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2 :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ Wkp.lowerOrder 2 (Wkp.lowerOrder 3 w)
      map_add' := fun u v ↦ by simp only [← Wkp.lowerOrderL_apply, map_add]
      map_smul' := fun c u ↦ by simp only [RingHom.id_apply, ← Wkp.lowerOrderL_apply, map_smul] }
    1 fun w ↦ by rw [one_mul]; exact (Wkp.norm_lowerOrder_le 2 _).trans (Wkp.norm_lowerOrder_le 3 w)

/-- Definitional formula for `Wkp.toW2pL`. -/
theorem toW2pL_def (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4) :
    Wkp.toW2pL a b p w = Wkp.lowerOrder 2 (Wkp.lowerOrder 3 w) := (rfl)

/-- `Wkp.toW2pL` preserves the `L^p` value component. -/
theorem value_toW2pL {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4) :
    Wkp.value 2 (Wkp.toW2pL a b p w) = Wkp.value 4 w := by
  rw [Wkp.toW2pL_def, ← Wkp.value_succ 2, ← Wkp.value_succ 3]

private def contractOneL : (j : ℕ) → IteratedGradient ℝ (j + 1) →L[ℝ] IteratedGradient ℝ j
  | 0 => ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  | j + 1 => ContinuousLinearMap.compL ℝ ℝ _ _ (contractOneL j)

private lemma contractOneL_succ_apply (j : ℕ) (A : IteratedGradient ℝ (j + 2)) :
    contractOneL (j + 1) A = (contractOneL j).comp A := (rfl)

private lemma norm_contractOneL_le : ∀ j : ℕ, ‖contractOneL j‖ ≤ 1
  | 0 => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ by
      rw [one_mul]; change ‖A 1‖ ≤ ‖A‖; simpa using A.le_opNorm (1 : ℝ)
  | j + 1 => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ by
      rw [one_mul, contractOneL_succ_apply]
      exact ((contractOneL j).opNorm_comp_le A).trans
        ((mul_le_mul_of_nonneg_right (norm_contractOneL_le j) (norm_nonneg _)).trans_eq (one_mul _))

private def derivWkpStage (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (j : ℕ) →
      { T : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (j + 2) →L[ℝ]
          Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (j + 1) //
        ∀ u, Wkp.iteratedGradient j (T u) =
          (contractOneL j).compLpL p (volume.restrict (Ioo a b)) (Wkp.iteratedGradient (j + 1) u) }
  | 0 =>
      ⟨Wkp.derivW1pL a b p, fun u ↦ by
        rw [Wkp.iteratedGradient_zero]
        apply Lp.ext
        filter_upwards [Wkp.gradient_derivW1pL_ae u,
          (contractOneL 0).coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := p)
            (Wkp.iteratedGradient 1 u)] with x hx1 hx2
        exact hx1.trans hx2.symm⟩
  | j + 1 =>
      let prev := derivWkpStage a b p j
      let stepFun (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (j + 3)) :
          Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (j + 2) :=
        let d := prev.1 (Wkp.lowerOrder (j + 2) u)
        let D := (contractOneL (j + 1)).compLpL p (volume.restrict (Ioo a b))
          (Wkp.iteratedGradient (j + 2) u)
        Wkp.mk j d D <| by
          rw [prev.2 (Wkp.lowerOrder (j + 2) u)]
          refine (((Wkp.hasWeakFDerivOn_iteratedGradient (j + 1) u).clm_comp
            (contractOneL j)).congr_ae ?_).congr_ae_deriv ?_
          · exact ((contractOneL j).coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := p) _).symm
          · filter_upwards [(contractOneL (j + 1)).coeFn_compLpL
              (μ := volume.restrict (Ioo a b)) (p := p) (Wkp.iteratedGradient (j + 2) u)] with x hx
            rw [hx, contractOneL_succ_apply]
      have hlo : ∀ w, Wkp.lowerOrder (j + 1) (stepFun w) = prev.1 (Wkp.lowerOrder (j + 2) w) :=
        fun _ ↦ Wkp.lowerOrder_mk j _ _ _
      let T : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (j + 3) →L[ℝ]
          Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (j + 2) :=
        LinearMap.mkContinuous
          { toFun := stepFun
            map_add' := fun u v ↦ Wkp.ext_lowerOrder (j + 1) <| by
              rw [← Wkp.lowerOrderL_apply (j + 1) (stepFun u + stepFun v), map_add,
                Wkp.lowerOrderL_apply, Wkp.lowerOrderL_apply, hlo, hlo, hlo,
                ← Wkp.lowerOrderL_apply (j + 2) (u + v), map_add, map_add,
                Wkp.lowerOrderL_apply, Wkp.lowerOrderL_apply]
            map_smul' := fun c u ↦ Wkp.ext_lowerOrder (j + 1) <| by
              rw [RingHom.id_apply, ← Wkp.lowerOrderL_apply (j + 1) (c • stepFun u), map_smul,
                Wkp.lowerOrderL_apply, hlo, hlo, ← Wkp.lowerOrderL_apply (j + 2) (c • u),
                map_smul, map_smul, Wkp.lowerOrderL_apply] }
          (‖prev.1‖ + 1) fun u ↦ by
            have hsum := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient (j + 1) (stepFun u)
            have hig : Wkp.iteratedGradient (j + 1) (stepFun u) =
                (contractOneL (j + 1)).compLpL p (volume.restrict (Ioo a b))
                  (Wkp.iteratedGradient (j + 2) u) := Wkp.iteratedGradient_mk j _ _ _
            rw [hlo u, hig] at hsum
            have h1 : ‖prev.1 (Wkp.lowerOrder (j + 2) u)‖ ≤ ‖prev.1‖ * ‖u‖ :=
              (prev.1.le_opNorm _).trans
                (mul_le_mul_of_nonneg_left (Wkp.norm_lowerOrder_le (j + 2) u) (norm_nonneg _))
            have hcomp : ‖(contractOneL (j + 1)).compLpL p (volume.restrict (Ioo a b))‖ ≤ 1 :=
              (ContinuousLinearMap.norm_compLpL_le (p := p) (μ := volume.restrict (Ioo a b))
                (L := contractOneL (j + 1))).trans (norm_contractOneL_le (j + 1))
            have h2 : ‖(contractOneL (j + 1)).compLpL p (volume.restrict (Ioo a b))
                (Wkp.iteratedGradient (j + 2) u)‖ ≤ ‖u‖ :=
              (((ContinuousLinearMap.le_opNorm _ _).trans
                ((mul_le_mul_of_nonneg_right hcomp (norm_nonneg _)).trans_eq (one_mul _))).trans
                (Wkp.norm_iteratedGradient_le (j + 2) u))
            change ‖stepFun u‖ ≤ (‖prev.1‖ + 1) * ‖u‖
            linarith
      ⟨T, fun _ ↦ Wkp.iteratedGradient_mk j _ _ _⟩

/-- **Higher-order one-dimensional weak-derivative operator**
`W^{k+1,p}(a, b) →L[ℝ] W^{k,p}(a, b)` (`1 ≤ p ≤ ∞`), equal to `W1p.gradientL` at `k = 0`,
`Wkp.derivW1pL a b p` at `k = 1`, and contracting the innermost `IteratedGradient ℝ` slot at
`1 : ℝ` for `k ≥ 2`. -/
def derivWkpL (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (k : ℕ) → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1) →L[ℝ]
      Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p k
  | 0 => W1p.gradientL
  | k + 1 => (derivWkpStage a b p k).1

@[simp]
theorem derivWkpL_zero (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Wkp.derivWkpL a b p 0 = W1p.gradientL := (rfl)

@[simp]
theorem derivWkpL_one (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Wkp.derivWkpL a b p 1 = Wkp.derivW1pL a b p := by
  unfold Wkp.derivWkpL derivWkpStage; rfl

private lemma derivWkpL_zero_apply {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    Wkp.derivWkpL a b p 0 u = W1p.gradient u :=
  W1p.gradientL_apply u

private lemma derivWkpL_zero_lowerOrder_one {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    Wkp.derivWkpL a b p 0 (Wkp.lowerOrder 1 u) = W1p.gradient (Wkp.lowerOrder 1 u) := by
  rw [← Wkp.firstOrder_one u]; exact derivWkpL_zero_apply (Wkp.firstOrder 1 u)

private lemma derivWkpL_one_apply {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    Wkp.derivWkpL a b p 1 u = Wkp.derivW1pL a b p u := by
  unfold Wkp.derivWkpL derivWkpStage; rfl

/-- Compatibility of `Wkp.derivWkpL` with `Wkp.lowerOrder`: forgetting the highest derivative
commutes with taking the one-dimensional weak derivative. -/
theorem lowerOrder_derivWkpL {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∀ (k : ℕ) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 2)),
      Wkp.lowerOrder k (Wkp.derivWkpL a b p (k + 1) u) =
        Wkp.derivWkpL a b p k (Wkp.lowerOrder (k + 1) u)
  | 0, u => by
      change Wkp.lowerOrder 0 (Wkp.derivWkpL a b p 1 u) =
        Wkp.derivWkpL a b p 0 (Wkp.lowerOrder 1 u)
      rw [derivWkpL_one_apply u, derivWkpL_zero_lowerOrder_one u,
        ← Wkp.value_derivW1pL u]
      exact Wkp.lowerOrder_zero (Wkp.derivW1pL a b p u)
  | k + 1, u => by
      change Wkp.lowerOrder (k + 1) ((derivWkpStage a b p (k + 1)).1 u) =
        (derivWkpStage a b p k).1 (Wkp.lowerOrder (k + 2) u)
      conv_lhs => rw [derivWkpStage.eq_def]
      dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      exact Wkp.lowerOrder_mk k _ _ _

/-- For every `k : ℕ` and `u ∈ W^{k+1,p}(a, b)`, the `L^p` value of `Wkp.derivWkpL a b p k u` is
the weak derivative in direction `1` of the `L^p` value of `u`. -/
theorem hasWeakLineDerivOn_derivWkpL {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∀ (k : ℕ) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)),
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
        (Wkp.value (k + 1) u) (Wkp.value k (Wkp.derivWkpL a b p k u)) 1
  | 0, u => by
      let u₁ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p := u
      rw [Wkp.derivWkpL_zero, Wkp.value_zero]
      change HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
        (Wkp.value 1 u₁) (W1p.gradientL u₁) 1
      rw [Wkp.value_one, W1p.gradientL_apply]
      simpa using (W1p.hasWeakFDerivOn u₁).hasWeakLineDerivOn (1 : ℝ)
  | k + 1, u => by
      rw [Wkp.value_succ (k + 1) u, Wkp.value_succ k (Wkp.derivWkpL a b p (k + 1) u),
        Wkp.lowerOrder_derivWkpL k u]
      exact Wkp.hasWeakLineDerivOn_derivWkpL k (Wkp.lowerOrder (k + 1) u)

/-- **Second-order weak-derivative extraction `W^{4,p}(a, b) →L[ℝ] W^{2,p}(a, b)`**, defined as
`(Wkp.derivWkpL a b p 2).comp (Wkp.derivWkpL a b p 3)`. -/
def secondDerivW2pL (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4 →L[ℝ] Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2 :=
  (Wkp.derivWkpL a b p 2).comp (Wkp.derivWkpL a b p 3)

/-- Definitional formula for `Wkp.secondDerivW2pL`. -/
theorem secondDerivW2pL_def (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4) :
    Wkp.secondDerivW2pL a b p w = Wkp.derivWkpL a b p 2 (Wkp.derivWkpL a b p 3 w) := (rfl)

/-- The `L^p` value of `Wkp.secondDerivW2pL a b p w` equals the weak second derivative
`W1p.gradient (Wkp.derivW1pL a b p (Wkp.toW2pL a b p w))`, lifting `(toW2pL w)''` into
`W^{2,p}(a, b)`. -/
theorem value_secondDerivW2pL {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4) :
    Wkp.value 2 (Wkp.secondDerivW2pL a b p w) =
      W1p.gradient (Wkp.derivW1pL a b p (Wkp.toW2pL a b p w)) := by
  rw [Wkp.secondDerivW2pL_def, Wkp.value_succ 1, Wkp.lowerOrder_derivWkpL 1,
    Wkp.value_succ 0, Wkp.lowerOrder_derivWkpL 2, Wkp.lowerOrder_derivWkpL 0,
    Wkp.lowerOrder_derivWkpL 1, Wkp.value_zero]
  change Wkp.derivWkpL a b p 0 (Wkp.derivWkpL a b p 1 (Wkp.lowerOrder 2 (Wkp.lowerOrder 3 w))) = _
  rw [← Wkp.toW2pL_def, derivWkpL_one_apply, derivWkpL_zero_apply]

section ClassicalFour

variable {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma contDiffOn_iteratedDeriv_Ioo {f : ℝ → ℝ} :
    ∀ (n j : ℕ), j ≤ n → ContDiffOn ℝ n f (Ioo a b) →
      ContDiffOn ℝ (n - j : ℕ) (iteratedDeriv j f) (Ioo a b)
  | n, 0, _, hf => by simpa using hf
  | n + 1, j + 1, hj, hf => by
      have ih := contDiffOn_iteratedDeriv_Ioo (n + 1) j (by omega) hf
      have h1 : (((n - j : ℕ) : ℕ∞ω) + 1) ≤ ((n + 1 - j : ℕ) : ℕ∞ω) := by
        exact_mod_cast (by omega : (n - j) + 1 ≤ n + 1 - j)
      rw [Nat.succ_sub_succ_eq_sub, iteratedDeriv_succ]
      exact ih.deriv_of_isOpen isOpen_Ioo h1

private lemma hasWeakLineDerivOn_iteratedDeriv_Ioo {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 4 f (Ioo a b)) {j : ℕ} (hj : j < 4) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (iteratedDeriv j f) (iteratedDeriv (j + 1) f) 1 := by
  have hcj : ContDiffOn ℝ 1 (iteratedDeriv j f) (Ioo a b) :=
    (contDiffOn_iteratedDeriv_Ioo 4 j hj.le hf).of_le
      (by exact_mod_cast (by omega : 1 ≤ 4 - j))
  rw [iteratedDeriv_succ]
  refine hasWeakLineDerivOn_of_hasLineDerivAt
    (hcj.continuousOn.locallyIntegrableOn measurableSet_Ioo)
    ((hcj.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).locallyIntegrableOn measurableSet_Ioo)
    fun x hx ↦ ?_
  have hdiff := ((hcj x hx).contDiffAt (Ioo_mem_nhds hx.1 hx.2)).differentiableAt one_ne_zero
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
    hdiff.hasDerivAt.hasFDerivAt.hasLineDerivAt (1 : ℝ)

private lemma exists_wkp_succ_of_hasWeakLineDerivOn_one {k : ℕ} {g : ℝ → ℝ}
    (hg : MemLp g p (volume.restrict (Ioo a b))) (d : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p k)
    (hd : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ g (Wkp.value k d) 1) :
    ∃ W : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1),
      (Wkp.value (k + 1) W : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] g ∧
        Wkp.derivWkpL a b p k W = d := by
  obtain ⟨W, hW⟩ := Wkp.exists_value_ae_eq_of_forall_hasWeakLineDerivOn (mu := volume)
    (Omega := ⟨Ioo a b, isOpen_Ioo⟩) k hg (fun v : ℝ ↦ v • d) fun v ↦ by
      rw [Wkp.value_smul]
      have hv := hd.smul_direction v
      rw [smul_eq_mul, mul_one] at hv
      exact hv.congr_ae_deriv (Lp.coeFn_smul v (Wkp.value k d)).symm
  exact ⟨W, hW, Wkp.ext k (Lp.ext (((Wkp.hasWeakLineDerivOn_derivWkpL k W).congr_ae hW).ae_eq hd))⟩

/-- **Classical `C⁴(a, b)` constructor for `W^{4,p}(a, b)`.**
If `f ∈ C⁴(a, b)` and `iteratedDeriv i f ∈ L^p(a, b)` for all `i ≤ 4`, then `f` lifts to an
element `w ∈ W^{4,p}(a, b)` whose weak derivatives of orders `0..4` agree almost everywhere on
`(a, b)` with `f`, `deriv f`, `iteratedDeriv 2 f`, `iteratedDeriv 3 f`, and `iteratedDeriv 4 f`. -/
theorem exists_four_of_contDiffOn {f : ℝ → ℝ} (hf : ContDiffOn ℝ 4 f (Ioo a b))
    (hmem : ∀ i ≤ 4, MemLp (iteratedDeriv i f) p (volume.restrict (Ioo a b))) :
    ∃ w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4,
      (Wkp.value 4 w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] f ∧
      (W1p.gradient (Wkp.lowerOrder 1 (Wkp.toW2pL a b p w)) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo a b)] deriv f ∧
      (Wkp.value 2 (Wkp.secondDerivW2pL a b p w) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo a b)] iteratedDeriv 2 f ∧
      (W1p.gradient (Wkp.lowerOrder 1 (Wkp.secondDerivW2pL a b p w)) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo a b)] iteratedDeriv 3 f ∧
      (W1p.gradient (Wkp.derivW1pL a b p (Wkp.secondDerivW2pL a b p w)) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo a b)] iteratedDeriv 4 f := by
  let d₄ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 0 := (hmem 4 le_rfl).toLp (iteratedDeriv 4 f)
  have hd₄ : (Wkp.value 0 d₄ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] iteratedDeriv 4 f := by
    rw [Wkp.value_zero]; exact (hmem 4 le_rfl).coeFn_toLp
  obtain ⟨d₃, hd₃_val, hd₃_der⟩ := exists_wkp_succ_of_hasWeakLineDerivOn_one (hmem 3 (by omega))
    d₄ ((hasWeakLineDerivOn_iteratedDeriv_Ioo hf (by omega)).congr_ae_deriv hd₄.symm)
  obtain ⟨d₂, hd₂_val, hd₂_der⟩ := exists_wkp_succ_of_hasWeakLineDerivOn_one (hmem 2 (by omega))
    d₃ ((hasWeakLineDerivOn_iteratedDeriv_Ioo hf (by omega)).congr_ae_deriv hd₃_val.symm)
  obtain ⟨d₁, hd₁_val, hd₁_der⟩ := exists_wkp_succ_of_hasWeakLineDerivOn_one (hmem 1 (by omega))
    d₂ ((hasWeakLineDerivOn_iteratedDeriv_Ioo hf (by omega)).congr_ae_deriv hd₂_val.symm)
  obtain ⟨w, hw_val, hw_der⟩ := exists_wkp_succ_of_hasWeakLineDerivOn_one (hmem 0 (by omega))
    d₁ ((hasWeakLineDerivOn_iteratedDeriv_Ioo hf (by omega)).congr_ae_deriv hd₁_val.symm)
  have hsec : Wkp.secondDerivW2pL a b p w = d₂ := by
    rw [Wkp.secondDerivW2pL_def, hw_der, hd₁_der]
  have hlo0 : ∀ u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 1, Wkp.lowerOrder 0 u = Wkp.value 1 u :=
    fun u ↦ (Wkp.lowerOrder_zero u).trans (Wkp.value_one u).symm
  have h1 : W1p.gradient (Wkp.lowerOrder 1 (Wkp.toW2pL a b p w)) = Wkp.value 3 d₁ := by
    rw [← derivWkpL_zero_lowerOrder_one (Wkp.toW2pL a b p w), Wkp.toW2pL_def,
      ← Wkp.lowerOrder_derivWkpL 0, ← Wkp.lowerOrder_derivWkpL 1, ← Wkp.lowerOrder_derivWkpL 2]
    change Wkp.lowerOrder 0 (Wkp.lowerOrder 1 (Wkp.lowerOrder 2 (Wkp.derivWkpL a b p 3 w))) = _
    rw [hw_der, hlo0, ← Wkp.value_succ 1, ← Wkp.value_succ 2]
  have h3 : W1p.gradient (Wkp.lowerOrder 1 (Wkp.secondDerivW2pL a b p w)) = Wkp.value 1 d₃ := by
    rw [hsec, ← derivWkpL_zero_lowerOrder_one d₂, ← Wkp.lowerOrder_derivWkpL 0]
    change Wkp.lowerOrder 0 (Wkp.derivWkpL a b p 1 d₂) = Wkp.value 1 d₃
    rw [hd₂_der, hlo0]
  have h4 : W1p.gradient (Wkp.derivW1pL a b p (Wkp.secondDerivW2pL a b p w)) =
      Wkp.value 0 d₄ := by
    rw [hsec, ← derivWkpL_zero_apply (Wkp.derivW1pL a b p d₂), ← derivWkpL_one_apply d₂]
    change (Wkp.derivWkpL a b p 0) ((Wkp.derivWkpL a b p (0 + 1)) d₂) = Wkp.value 0 d₄
    rw [hd₂_der, hd₃_der, Wkp.value_zero]
  refine ⟨w, by simpa only [iteratedDeriv_zero] using hw_val, ?_, hsec ▸ hd₂_val,
    h3 ▸ hd₃_val, h4 ▸ hd₄⟩
  rw [h1, ← iteratedDeriv_one]; exact hd₁_val

private lemma iteratedDerivWithin_Icc_eq_iteratedDeriv_of_mem_Ioo (f : ℝ → ℝ) :
    ∀ (i : ℕ) {x : ℝ}, x ∈ Ioo a b →
      iteratedDerivWithin i f (Icc a b) x = iteratedDeriv i f x
  | 0, _, _ => rfl
  | i + 1, x, hx => by
      rw [iteratedDerivWithin_succ, iteratedDeriv_succ,
        derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
      exact Filter.EventuallyEq.deriv_eq <|
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun _ hy ↦
          iteratedDerivWithin_Icc_eq_iteratedDeriv_of_mem_Ioo f i hy

private lemma intervalRepresentativeL_apply_of_continuousOn (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b))
    (hae : (W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] g) (x : Icc a b) :
    W1p.intervalRepresentativeL hab u x = g x := by
  let gMap : C(Icc a b, ℝ) := ⟨fun y ↦ g y, hg.domRestrict⟩
  have hEq : W1p.intervalRepresentativeL hab u = gMap := by
    refine (W1p.intervalRepresentativeL_eq_iff hab u gMap).2 ?_
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, projIcc_of_mem hab.le (Ioo_subset_Icc_self htI)]; rfl
  exact congrArg (fun m : C(Icc a b, ℝ) ↦ m x) hEq

/-- **Classical `C⁴([a, b])` constructor for `W^{4,p}(a, b)` with `[a, b]` trace
identifications.** If `a < b` and `f ∈ C⁴([a, b])`, then `f` lifts to `w ∈ W^{4,p}(a, b)` whose
weak derivatives of orders `0..4` agree almost everywhere on `(a, b)` with `iteratedDeriv i f`,
and whose continuous representatives on `[a, b]` (for `toW2pL w` and `secondDerivW2pL w`, values
and first derivatives) equal the interval derivatives of `f` at every point of `[a, b]`. -/
theorem exists_four_of_contDiffOn_Icc (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 4 f (Icc a b)) :
    ∃ w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4,
      (Wkp.value 4 w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] f ∧
      (W1p.gradient (Wkp.lowerOrder 1 (Wkp.toW2pL a b p w)) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo a b)] deriv f ∧
      (Wkp.value 2 (Wkp.secondDerivW2pL a b p w) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo a b)] iteratedDeriv 2 f ∧
      (W1p.gradient (Wkp.lowerOrder 1 (Wkp.secondDerivW2pL a b p w)) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo a b)] iteratedDeriv 3 f ∧
      (W1p.gradient (Wkp.derivW1pL a b p (Wkp.secondDerivW2pL a b p w)) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo a b)] iteratedDeriv 4 f ∧
      (∀ x : Icc a b,
        W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 (Wkp.toW2pL a b p w)) x = f x) ∧
      (∀ x : Icc a b,
        Wkp.derivIntervalRepresentativeL hab (Wkp.toW2pL a b p w) x =
          derivWithin f (Icc a b) x) ∧
      (∀ x : Icc a b,
        W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 (Wkp.secondDerivW2pL a b p w)) x =
          iteratedDerivWithin 2 f (Icc a b) x) ∧
      (∀ x : Icc a b,
        Wkp.derivIntervalRepresentativeL hab (Wkp.secondDerivW2pL a b p w) x =
          iteratedDerivWithin 3 f (Icc a b) x) := by
  have hud : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hcont : ∀ i ≤ 4, ContinuousOn (iteratedDerivWithin i f (Icc a b)) (Icc a b) := fun i hi ↦
    hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hi) hud
  have hmem : ∀ i ≤ 4, MemLp (iteratedDeriv i f) p (volume.restrict (Ioo a b)) := fun i hi ↦
    ((hcont i hi).memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self p).ae_eq <|
      (ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦
        iteratedDerivWithin_Icc_eq_iteratedDeriv_of_mem_Ioo f i hx
  obtain ⟨w, hw0, hw1, hw2, hw3, hw4⟩ :=
    Wkp.exists_four_of_contDiffOn (p := p) (hf.mono Ioo_subset_Icc_self) hmem
  refine ⟨w, hw0, hw1, hw2, hw3, hw4, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · refine intervalRepresentativeL_apply_of_continuousOn hab _ hf.continuousOn ?_ x
    rwa [Wkp.value_lowerOrder_one, Wkp.value_toW2pL]
  · rw [Wkp.derivIntervalRepresentativeL_def, ← iteratedDerivWithin_one]
    refine intervalRepresentativeL_apply_of_continuousOn hab _ (hcont 1 (by omega)) ?_ x
    rw [Wkp.value_derivW1pL]
    filter_upwards [hw1, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, ← iteratedDeriv_one, ← iteratedDerivWithin_Icc_eq_iteratedDeriv_of_mem_Ioo f 1 htI]
  · refine intervalRepresentativeL_apply_of_continuousOn hab _ (hcont 2 (by omega)) ?_ x
    rw [Wkp.value_lowerOrder_one]
    filter_upwards [hw2, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, ← iteratedDerivWithin_Icc_eq_iteratedDeriv_of_mem_Ioo f 2 htI]
  · rw [Wkp.derivIntervalRepresentativeL_def]
    refine intervalRepresentativeL_apply_of_continuousOn hab _ (hcont 3 (by omega)) ?_ x
    rw [Wkp.value_derivW1pL]
    filter_upwards [hw3, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, ← iteratedDerivWithin_Icc_eq_iteratedDeriv_of_mem_Ioo f 3 htI]

end ClassicalFour

end HigherDerivLadder

/-! ### Section 3: Closed clamped-left subspace and sharp cantilever inequalities -/

section ClampedCantilever

section GeneralExponent

variable {a b : ℝ}

private def leftTraceValueCLM (hab : a < b) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2 →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ (⟨a, left_mem_Icc.2 hab.le⟩ : Icc a b)).comp
    ((W1p.intervalRepresentativeL (p := p) hab).comp (Wkp.firstOrderL 1))

private def leftTraceDerivCLM (hab : a < b) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2 →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ (⟨a, left_mem_Icc.2 hab.le⟩ : Icc a b)).comp
    (Wkp.derivIntervalRepresentativeL (p := p) hab)

/-- **The clamped-left Sobolev subspace** of `W^{2,p}(a, b)` (`1 ≤ p ≤ ∞`), consisting of
second-order Sobolev functions whose continuous value and first-derivative representatives vanish at
the left endpoint `a`. -/
def clampedSubmodule (hab : a < b) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :=
  LinearMap.ker (leftTraceValueCLM hab p).toLinearMap ⊓
    LinearMap.ker (leftTraceDerivCLM hab p).toLinearMap

/-- Definitional characterization of `Wkp.clampedSubmodule` as the intersection of the left
endpoint value and derivative trace kernels. -/
theorem clampedSubmodule_def (hab : a < b) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Wkp.clampedSubmodule hab p =
      LinearMap.ker ((ContinuousMap.evalCLM ℝ (⟨a, left_mem_Icc.2 hab.le⟩ : Icc a b)).comp
        ((W1p.intervalRepresentativeL (p := p) hab).comp (Wkp.firstOrderL 1))).toLinearMap ⊓
      LinearMap.ker ((ContinuousMap.evalCLM ℝ (⟨a, left_mem_Icc.2 hab.le⟩ : Icc a b)).comp
        (Wkp.derivIntervalRepresentativeL (p := p) hab)).toLinearMap := (rfl)

/-- Membership in `Wkp.clampedSubmodule hab p` holds if and only if both left-endpoint traces
vanish. -/
@[grind =]
theorem mem_clampedSubmodule_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {hab : a < b}
    {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2} :
    u ∈ Wkp.clampedSubmodule hab p ↔
      W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) ⟨a, left_mem_Icc.2 hab.le⟩ = 0 ∧
        Wkp.derivIntervalRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0 :=
  Submodule.mem_inf.trans (and_congr
    (LinearMap.mem_ker.trans (by
      rw [ContinuousLinearMap.coe_coe, leftTraceValueCLM, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply, Wkp.firstOrderL_apply,
        Wkp.firstOrder_one]))
    (LinearMap.mem_ker.trans (by
      rw [ContinuousLinearMap.coe_coe, leftTraceDerivCLM, ContinuousLinearMap.comp_apply,
        ContinuousMap.evalCLM_apply])))

/-- `Wkp.clampedSubmodule hab p` is a closed linear subspace of `W^{2,p}(a, b)`. -/
theorem isClosed_clampedSubmodule (hab : a < b) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (Wkp.clampedSubmodule hab p : Set (Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2)) :=
  (ContinuousLinearMap.isClosed_ker (leftTraceValueCLM hab p)).inter
    (ContinuousLinearMap.isClosed_ker (leftTraceDerivCLM hab p))

/-- **First-derivative integral representation on `Wkp.clampedSubmodule`:** for `u` clamped at `a`
and `x ∈ [a, b]`, `u'(x) = ∫ s in a..x, u''(s)`. -/
theorem derivIntervalRepresentativeL_eq_integral_of_mem_clampedSubmodule
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hab : a < b)
    {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2} (hu : u ∈ Wkp.clampedSubmodule hab p)
    (x : Icc a b) :
    Wkp.derivIntervalRepresentativeL hab u x =
      ∫ s in a..x.1, W1p.gradient (Wkp.derivW1pL a b p u) s := by
  obtain ⟨_, hu1⟩ := Wkp.mem_clampedSubmodule_iff.1 hu
  have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub hab (Wkp.derivW1pL a b p u)
    ⟨a, left_mem_Icc.2 hab.le⟩ x
  rw [Wkp.derivIntervalRepresentativeL_def] at hu1 ⊢
  rw [hu1, sub_zero] at hftc
  exact hftc.symm

/-- **Taylor integral representation on `Wkp.clampedSubmodule` (`1 ≤ p ≤ ∞`):** for every
`u ∈ Wkp.clampedSubmodule hab p` and `x ∈ [a, b]`, `u(x) = ∫ s in a..x, (x - s) * u''(s)`. -/
theorem intervalRepresentativeL_eq_taylor_integral_of_mem_clampedSubmodule
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hab : a < b)
    {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2} (hu : u ∈ Wkp.clampedSubmodule hab p)
    (x : Icc a b) :
    W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) x =
      ∫ s in a..x.1, (x.1 - s) * W1p.gradient (Wkp.derivW1pL a b p u) s := by
  obtain ⟨hu0, hu1⟩ := Wkp.mem_clampedSubmodule_iff.1 hu
  rcases eq_or_lt_of_le x.2.1 with hxa | hax
  · have hxEq : x = ⟨a, left_mem_Icc.2 hab.le⟩ := Subtype.ext hxa.symm
    rw [hxEq, hu0]; simp
  · set G : ℝ → ℝ := fun s ↦
      W1p.intervalRepresentativeL hab (Wkp.derivW1pL a b p u) (projIcc a b hab.le s)
    have hφ_ac : AbsolutelyContinuousOnInterval (fun s ↦ x.1 - s) a x.1 :=
      (LipschitzWith.const x.1).lipschitzOnWith.absolutelyContinuousOnInterval.sub
        LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
    have hG_ac : AbsolutelyContinuousOnInterval G a x.1 :=
      (W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab
        (Wkp.derivW1pL a b p u)).mono (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc x.2))
    have hφ_der : ∀ᵐ s, s ∈ uIoc a x.1 → HasDerivAt (fun r ↦ x.1 - r) (-1) s :=
      Eventually.of_forall fun s _ ↦ by simpa using (hasDerivAt_id' s).const_sub x.1
    have hG_der : ∀ᵐ s, s ∈ uIoc a x.1 →
        HasDerivAt G (W1p.gradient (Wkp.derivW1pL a b p u) s) s := by
      filter_upwards [W1p.ae_hasDerivAt_intervalRepresentativeL hab (Wkp.derivW1pL a b p u)]
        with s hs hsI
      rw [uIoc_of_le hax.le] at hsI
      exact hs (by rw [uIoc_of_le hab.le]; exact ⟨hsI.1, hsI.2.trans x.2.2⟩)
    have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      hφ_ac hG_ac hφ_der hG_der
    have hGa : G a = 0 := by
      rw [Wkp.derivIntervalRepresentativeL_def] at hu1
      simpa only [G, projIcc_of_mem hab.le (left_mem_Icc.2 hab.le)] using hu1
    rw [sub_self, zero_mul, hGa, mul_zero, sub_zero, zero_sub] at hibp
    have hcongr : ∫ s in a..x.1, G s =
        ∫ s in a..x.1, (W1p.gradient (Wkp.lowerOrder 1 u) : ℝ → ℝ) s :=
      intervalIntegral_congr_ae_Ioo hax.le <|
        ((Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hab u).symm.filter_mono
          (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right x.2.2) le_rfl))).mono
          fun s hs ↦ by
            dsimp only [G] at hs ⊢
            rwa [Wkp.derivIntervalRepresentativeL_def] at hs
    have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub hab (Wkp.firstOrder 1 u)
      ⟨a, left_mem_Icc.2 hab.le⟩ x
    rw [Wkp.firstOrder_one u, hu0, sub_zero] at hftc
    have hneg : -∫ s in a..x.1, (-1 : ℝ) * G s = ∫ s in a..x.1, G s := by simp [neg_mul]
    rw [hibp, hneg, hcongr, hftc]

end GeneralExponent

section HilbertCantilever

variable {a b : ℝ}

local instance instIsFiniteMeasureCantileverIooHilbert : IsFiniteMeasure (volume.restrict
    ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

private lemma sq_intervalIntegral_mul_le_of_lp_two (hab : a < b) {y : ℝ} (hy : y ∈ Icc a b)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    (∫ s in a..y, φ s * g s) ^ 2 ≤ (∫ s in a..y, (φ s) ^ 2) * ∫ s in a..b, (g s) ^ 2 := by
  have hsub : uIcc a y ⊆ uIcc a b := uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hy)
  have hφ2 : IntervalIntegrable (fun s ↦ (φ s) ^ 2) volume a y := (hφ.pow 2).intervalIntegrable a y
  have hg1 : IntervalIntegrable (g : ℝ → ℝ) volume a y :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
      ((Lp.memLp g).integrable Fact.out)).mono_set hsub
  have hφg : IntervalIntegrable (fun s ↦ φ s * g s) volume a y :=
    hg1.continuousOn_mul hφ.continuousOn
  have hg2_ab : IntervalIntegrable (fun s ↦ (g s) ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 (Lp.memLp g).integrable_sq
  have hg2 : IntervalIntegrable (fun s ↦ (g s) ^ 2) volume a y := hg2_ab.mono_set hsub
  set A := ∫ s in a..y, (φ s) ^ 2
  set B := ∫ s in a..y, φ s * g s
  set C := ∫ s in a..y, (g s) ^ 2
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hy.1 fun _ _ ↦ sq_nonneg _
  have hC0 : 0 ≤ C := intervalIntegral.integral_nonneg hy.1 fun _ _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C := fun t ↦ by
    have hrew : A - 2 * t * B + t ^ 2 * C = ∫ s in a..y, (φ s - t * g s) ^ 2 := by
      have hlin : (fun s ↦ (φ s - t * g s) ^ 2) =
          fun s ↦ ((φ s) ^ 2 - (2 * t) * (φ s * g s)) + t ^ 2 * (g s) ^ 2 := by ext s; ring
      rw [hlin, intervalIntegral.integral_add (hφ2.sub (hφg.const_mul (2 * t)))
        (hg2.const_mul (t ^ 2)), intervalIntegral.integral_sub hφ2 (hφg.const_mul (2 * t)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hrew]; exact intervalIntegral.integral_nonneg hy.1 fun _ _ ↦ sq_nonneg _
  have hBC : B ^ 2 ≤ A * C := by
    rcases eq_or_lt_of_le hC0 with hCeq | hCpos
    · rw [← hCeq, mul_zero]
      have hB0 : B = 0 := by
        by_contra hBne
        have hq := hquad ((A + 1) / (2 * B))
        rw [← hCeq, mul_zero, add_zero] at hq
        have hcancel : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by field_simp [hBne]
        linarith
      simp [hB0]
    · have hmul := mul_le_mul_of_nonneg_left (hquad (B / C)) hCpos.le
      have hsimpl : C * (A - 2 * (B / C) * B + (B / C) ^ 2 * C) = A * C - B ^ 2 := by
        field_simp [hCpos.ne']; ring
      linarith
  exact hBC.trans <| mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_interval le_rfl hy.1 hy.2
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hg2_ab) hA0

/-- **Pointwise first-derivative cantilever bound:** for `u ∈ Wkp.clampedSubmodule hab 2` and
`x ∈ [a, b]`, `(u'(x)) ^ 2 ≤ (x - a) * ∫_a^b (u'') ^ 2`. -/
theorem sq_derivIntervalRepresentativeL_le_of_mem_clampedSubmodule (hab : a < b)
    {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2} (hu : u ∈ Wkp.clampedSubmodule hab 2)
    (x : Icc a b) :
    (Wkp.derivIntervalRepresentativeL hab u x) ^ 2 ≤
      (x.1 - a) * ∫ s in a..b, (W1p.gradient (Wkp.derivW1pL a b 2 u) s) ^ 2 := by
  rw [Wkp.derivIntervalRepresentativeL_eq_integral_of_mem_clampedSubmodule hab hu x]
  simpa only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one] using
    sq_intervalIntegral_mul_le_of_lp_two hab x.2 (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ))
      (W1p.gradient (Wkp.derivW1pL a b 2 u))

/-- **Right-endpoint first-derivative cantilever trace bound:** for
`u ∈ Wkp.clampedSubmodule hab 2`, `(u'(b)) ^ 2 ≤ (b - a) * ∫_a^b (u'') ^ 2`. -/
theorem sq_derivIntervalRepresentativeL_right_le_of_mem_clampedSubmodule (hab : a < b)
    {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2} (hu : u ∈ Wkp.clampedSubmodule hab 2) :
    (Wkp.derivIntervalRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩) ^ 2 ≤
      (b - a) * ∫ s in a..b, (W1p.gradient (Wkp.derivW1pL a b 2 u) s) ^ 2 :=
  Wkp.sq_derivIntervalRepresentativeL_le_of_mem_clampedSubmodule hab hu ⟨b, right_mem_Icc.2 hab.le⟩

/-- **First-derivative cantilever Poincaré inequality:** for `u ∈ Wkp.clampedSubmodule hab 2`,
`∫_a^b (u') ^ 2 ≤ ((b - a) ^ 2 / 2) * ∫_a^b (u'') ^ 2`. -/
theorem integral_sq_gradient_le_of_mem_clampedSubmodule (hab : a < b)
    {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2} (hu : u ∈ Wkp.clampedSubmodule hab 2) :
    ∫ x in a..b, (W1p.gradient (Wkp.lowerOrder 1 u) x) ^ 2 ≤
      (b - a) ^ 2 / 2 * ∫ s in a..b, (W1p.gradient (Wkp.derivW1pL a b 2 u) s) ^ 2 := by
  set I₂ := ∫ s in a..b, (W1p.gradient (Wkp.derivW1pL a b 2 u) s) ^ 2
  set G : ℝ → ℝ := fun x ↦ Wkp.derivIntervalRepresentativeL hab u (projIcc a b hab.le x)
  have hGcont : Continuous G :=
    (Wkp.derivIntervalRepresentativeL hab u).continuous.comp continuous_projIcc
  have hcongr : ∫ x in a..b, (W1p.gradient (Wkp.lowerOrder 1 u) x) ^ 2 = ∫ x in a..b, (G x) ^ 2 :=
    intervalIntegral_congr_ae_Ioo hab.le <|
      (Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hab u).mono fun x hx ↦
        congrArg (· ^ 2) hx
  have hmono : ∫ x in a..b, (G x) ^ 2 ≤ ∫ x in a..b, (x - a) * I₂ :=
    intervalIntegral.integral_mono_on hab.le ((hGcont.pow 2).intervalIntegrable a b)
      ((by fun_prop : Continuous fun x : ℝ ↦ (x - a) * I₂).intervalIntegrable a b) fun x hx ↦ by
      simpa only [G, projIcc_of_mem hab.le hx] using
        Wkp.sq_derivIntervalRepresentativeL_le_of_mem_clampedSubmodule hab hu ⟨x, hx⟩
  have hpoly : ∫ x in a..b, (x - a) * I₂ = (b - a) ^ 2 / 2 * I₂ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x ↦ (x - a) ^ 2 / 2 * I₂) (f' := fun x ↦ (x - a) * I₂)
      (fun x _ ↦ by
        convert (((((hasDerivAt_id' x).sub_const a).pow 2).div_const 2).mul_const I₂) using 1
        ring)
      ((by fun_prop : Continuous fun x : ℝ ↦ (x - a) * I₂).intervalIntegrable a b)]
    ring
  linarith

/-- **Pointwise value cantilever bound:** for `u ∈ Wkp.clampedSubmodule hab 2` and `x ∈ [a, b]`,
`(u(x)) ^ 2 ≤ ((x - a) ^ 3 / 3) * ∫_a^b (u'') ^ 2`. -/
theorem sq_intervalRepresentativeL_le_of_mem_clampedSubmodule (hab : a < b)
    {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2} (hu : u ∈ Wkp.clampedSubmodule hab 2)
    (x : Icc a b) :
    (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) x) ^ 2 ≤
      (x.1 - a) ^ 3 / 3 * ∫ s in a..b, (W1p.gradient (Wkp.derivW1pL a b 2 u) s) ^ 2 := by
  rw [Wkp.intervalRepresentativeL_eq_taylor_integral_of_mem_clampedSubmodule hab hu x]
  have hcs := sq_intervalIntegral_mul_le_of_lp_two hab x.2
    (by fun_prop : Continuous fun s : ℝ ↦ x.1 - s) (W1p.gradient (Wkp.derivW1pL a b 2 u))
  have hpoly : ∫ s in a..x.1, (x.1 - s) ^ 2 = (x.1 - a) ^ 3 / 3 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ -(x.1 - s) ^ 3 / 3) (f' := fun s ↦ (x.1 - s) ^ 2)
      (fun s _ ↦ by
        convert ((((hasDerivAt_id' s).const_sub x.1).pow 3).neg.div_const 3) using 1
        ring)
      ((by fun_prop : Continuous fun s : ℝ ↦ (x.1 - s) ^ 2).intervalIntegrable a x.1)]
    ring
  rwa [hpoly] at hcs

/-- **Right-endpoint value cantilever trace bound:** for `u ∈ Wkp.clampedSubmodule hab 2`,
`(u(b)) ^ 2 ≤ ((b - a) ^ 3 / 3) * ∫_a^b (u'') ^ 2`. -/
theorem sq_intervalRepresentativeL_right_le_of_mem_clampedSubmodule (hab : a < b)
    {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2} (hu : u ∈ Wkp.clampedSubmodule hab 2) :
    (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) ⟨b, right_mem_Icc.2 hab.le⟩) ^ 2 ≤
      (b - a) ^ 3 / 3 * ∫ s in a..b, (W1p.gradient (Wkp.derivW1pL a b 2 u) s) ^ 2 :=
  Wkp.sq_intervalRepresentativeL_le_of_mem_clampedSubmodule hab hu ⟨b, right_mem_Icc.2 hab.le⟩

/-- **Value cantilever Poincaré inequality:** for `u ∈ Wkp.clampedSubmodule hab 2`,
`∫_a^b u ^ 2 ≤ ((b - a) ^ 4 / 12) * ∫_a^b (u'') ^ 2`. -/
theorem integral_sq_value_le_of_mem_clampedSubmodule (hab : a < b)
    {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2} (hu : u ∈ Wkp.clampedSubmodule hab 2) :
    ∫ x in a..b, (Wkp.value 2 u x) ^ 2 ≤
      (b - a) ^ 4 / 12 * ∫ s in a..b, (W1p.gradient (Wkp.derivW1pL a b 2 u) s) ^ 2 := by
  set I₂ := ∫ s in a..b, (W1p.gradient (Wkp.derivW1pL a b 2 u) s) ^ 2
  set F : ℝ → ℝ :=
    fun x ↦ W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) (projIcc a b hab.le x)
  have hFcont : Continuous F :=
    (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u)).continuous.comp continuous_projIcc
  have hcongr : ∫ x in a..b, (Wkp.value 2 u x) ^ 2 = ∫ x in a..b, (F x) ^ 2 := by
    rw [← Wkp.value_lowerOrder_one u]
    exact intervalIntegral_congr_ae_Ioo hab.le <|
      (W1p.value_ae_eq_intervalRepresentativeL hab (Wkp.lowerOrder 1 u)).mono fun _ hx ↦
        congrArg (· ^ 2) hx
  have hmono : ∫ x in a..b, (F x) ^ 2 ≤ ∫ x in a..b, (x - a) ^ 3 / 3 * I₂ :=
    intervalIntegral.integral_mono_on hab.le ((hFcont.pow 2).intervalIntegrable a b)
      ((by fun_prop : Continuous fun x : ℝ ↦ (x - a) ^ 3 / 3 * I₂).intervalIntegrable a b)
      fun x hx ↦ by
      simpa only [F, projIcc_of_mem hab.le hx] using
        Wkp.sq_intervalRepresentativeL_le_of_mem_clampedSubmodule hab hu ⟨x, hx⟩
  have hpoly : ∫ x in a..b, (x - a) ^ 3 / 3 * I₂ = (b - a) ^ 4 / 12 * I₂ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x ↦ (x - a) ^ 4 / 12 * I₂) (f' := fun x ↦ (x - a) ^ 3 / 3 * I₂)
      (fun x _ ↦ by
        convert (((((hasDerivAt_id' x).sub_const a).pow 4).div_const 12).mul_const I₂) using 1
        ring)
      ((by fun_prop : Continuous fun x : ℝ ↦ (x - a) ^ 3 / 3 * I₂).intervalIntegrable a b)]
    ring
  linarith

/-- **Sharpness witness for the clamped cantilever inequality:** the quadratic function
`x ↦ (x - a) ^ 2` defines a nonzero element of `Wkp.clampedSubmodule hab 2` attaining exact
equality `(u'(b)) ^ 2 = (b - a) * ∫_a^b (u'') ^ 2`. -/
theorem exists_mem_clampedSubmodule_sq_sub (hab : a < b) :
    ∃ u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2,
      u ∈ Wkp.clampedSubmodule hab 2 ∧
      u ≠ 0 ∧
      (Wkp.value 2 u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] (fun x ↦ (x - a) ^ 2) ∧
      (Wkp.derivIntervalRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩) ^ 2 =
        (b - a) * ∫ s in a..b, (W1p.gradient (Wkp.derivW1pL a b 2 u) s) ^ 2 := by
  let f : ℝ → ℝ := fun x ↦ (x - a) ^ 2
  have hf : ContDiff ℝ 4 f := (contDiff_id.sub contDiff_const).pow 2
  have hud : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hdf : deriv f = fun x ↦ 2 * (x - a) := by
    ext x
    have hd : HasDerivAt f (2 * (x - a) ^ (2 - 1) * 1) x := ((hasDerivAt_id' x).sub_const a).pow 2
    rw [hd.deriv]; ring
  have hd2f : iteratedDeriv 2 f = fun _ ↦ 2 := by
    ext x; rw [iteratedDeriv_succ, iteratedDeriv_one, hdf]
    rw [((((hasDerivAt_id' x).sub_const a).const_mul 2)).deriv]; ring
  obtain ⟨w, hw0, -, hw2, -, -, hc0, hc1, -, -⟩ :=
    Wkp.exists_four_of_contDiffOn_Icc (p := 2) hab hf.contDiffOn
  set u := Wkp.toW2pL a b 2 w
  have hc1' : ∀ x : Icc a b, Wkp.derivIntervalRepresentativeL hab u x = 2 * (x.1 - a) := fun x ↦ by
    rw [hc1 x, ← iteratedDerivWithin_one,
      iteratedDerivWithin_eq_iteratedDeriv hud (hf.contDiffAt.of_le (by norm_num)) x.2,
      iteratedDeriv_one, hdf]
  have hu_clamp : u ∈ Wkp.clampedSubmodule hab 2 := by
    rw [Wkp.mem_clampedSubmodule_iff, hc0 ⟨a, left_mem_Icc.2 hab.le⟩,
      hc1' ⟨a, left_mem_Icc.2 hab.le⟩]
    simp [f]
  have hub_der := hc1' ⟨b, right_mem_Icc.2 hab.le⟩
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have hzb : Wkp.derivIntervalRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩ = 0 := by
      rw [h0, map_zero, ContinuousMap.zero_apply]
    linarith [hub_der, hzb, hab]
  have hint : ∫ s in a..b, (W1p.gradient (Wkp.derivW1pL a b 2 u) s) ^ 2 = 4 * (b - a) := by
    have hcongr : ∫ s in a..b, (W1p.gradient (Wkp.derivW1pL a b 2 u) s) ^ 2 =
        ∫ _ in a..b, (4 : ℝ) :=
      intervalIntegral_congr_ae_Ioo hab.le <|
        (Wkp.value_secondDerivW2pL w ▸ hd2f ▸ hw2).mono fun s hs ↦ by
          dsimp only [u]; rw [hs]; norm_num
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]; ring
  refine ⟨u, hu_clamp, hu_ne, by rwa [Wkp.value_toW2pL], ?_⟩
  rw [hub_der, hint]; ring

/-- **Non-clamped counterexample:** the constant function `1` defines an element of `W^{2,2}(a, b)`
outside `Wkp.clampedSubmodule hab 2` that violates the clamped cantilever Poincaré inequality. -/
theorem exists_not_mem_clampedSubmodule_violating_poincare (hab : a < b) :
    ∃ u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2,
      u ∉ Wkp.clampedSubmodule hab 2 ∧
      ¬ (∫ x in a..b, (Wkp.value 2 u x) ^ 2 ≤
        (b - a) ^ 4 / 12 * ∫ s in a..b, (W1p.gradient (Wkp.derivW1pL a b 2 u) s) ^ 2) := by
  obtain ⟨w, hw0, -, hw2, -, -, hc0, -, -, -⟩ :=
    Wkp.exists_four_of_contDiffOn_Icc (p := 2) hab
      (contDiffOn_const : ContDiffOn ℝ 4 (fun _ : ℝ ↦ (1 : ℝ)) (Icc a b))
  set u := Wkp.toW2pL a b 2 w
  have hnot : u ∉ Wkp.clampedSubmodule hab 2 := by
    rw [Wkp.mem_clampedSubmodule_iff, hc0 ⟨a, left_mem_Icc.2 hab.le⟩]; norm_num
  have hval_int : ∫ x in a..b, (Wkp.value 2 u x) ^ 2 = b - a := by
    rw [Wkp.value_toW2pL, intervalIntegral_congr_ae_Ioo hab.le (g := fun _ ↦ (1 : ℝ))
      (hw0.mono fun _ hx ↦ by dsimp only; rw [hx]; norm_num),
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hsec_int : ∫ s in a..b, (W1p.gradient (Wkp.derivW1pL a b 2 u) s) ^ 2 = 0 := by
    have hd2 : iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := by
      ext x; simp [iteratedDeriv_succ]
    have hcongr : ∫ s in a..b, (W1p.gradient (Wkp.derivW1pL a b 2 u) s) ^ 2 =
        ∫ _ in a..b, (0 : ℝ) :=
      intervalIntegral_congr_ae_Ioo hab.le <|
        (Wkp.value_secondDerivW2pL w ▸ hd2 ▸ hw2).mono fun _ hs ↦ by
          dsimp only [u]; rw [hs]; norm_num
    rw [hcongr, intervalIntegral.integral_zero]
  refine ⟨u, hnot, ?_⟩
  rw [hval_int, hsec_int, mul_zero]; linarith

end HilbertCantilever

end ClampedCantilever

/-! ### Section 4: Twice-iterated and fourth-order Sobolev integration by parts -/

section FourthOrderIBP

/-- **Twice-iterated Sobolev integration by parts on `(a, b)`.**
For `1 ≤ p, q ≤ ∞`, `m ∈ W^{2,p}(a, b)`, and `v ∈ W^{2,q}(a, b)`,
`∫_a^b m'' v = (m'(b) v(b) - m'(a) v(a)) - (m(b) v'(b) - m(a) v'(a)) + ∫_a^b m v''`. -/
theorem integral_secondDeriv_mul_intervalRepresentativeL_eq
    {a b : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hab : a < b)
    (m : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) (v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ q 2) :
    ∫ x in a..b,
        W1p.gradient (Wkp.derivW1pL a b p m) x *
          W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 v) (projIcc a b hab.le x) =
      (Wkp.derivIntervalRepresentativeL hab m ⟨b, right_mem_Icc.2 hab.le⟩ *
          W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 v) ⟨b, right_mem_Icc.2 hab.le⟩ -
        Wkp.derivIntervalRepresentativeL hab m ⟨a, left_mem_Icc.2 hab.le⟩ *
          W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 v) ⟨a, left_mem_Icc.2 hab.le⟩) -
      (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 m) ⟨b, right_mem_Icc.2 hab.le⟩ *
          Wkp.derivIntervalRepresentativeL hab v ⟨b, right_mem_Icc.2 hab.le⟩ -
        W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 m) ⟨a, left_mem_Icc.2 hab.le⟩ *
          Wkp.derivIntervalRepresentativeL hab v ⟨a, left_mem_Icc.2 hab.le⟩) +
      ∫ x in a..b,
        W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 m) (projIcc a b hab.le x) *
          W1p.gradient (Wkp.derivW1pL a b q v) x := by
  have hgm := Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hab m
  have hgv := Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hab v
  rw [← Wkp.firstOrder_one m] at hgm ⊢
  rw [← Wkp.firstOrder_one v] at hgv ⊢
  have hibp₁ := W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hab (Wkp.firstOrder 1 v)
    (Wkp.derivW1pL a b p m)
  have hibp₂ := W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hab
    (Wkp.derivW1pL a b q v) (Wkp.firstOrder 1 m)
  rw [W1p.intervalTraceL_apply, W1p.intervalTraceL_apply,
    ← Wkp.derivIntervalRepresentativeL_def hab m] at hibp₁
  rw [W1p.intervalTraceL_apply, W1p.intervalTraceL_apply,
    ← Wkp.derivIntervalRepresentativeL_def hab v] at hibp₂
  dsimp only at hibp₁ hibp₂
  have hswapL : ∫ x in a..b,
      W1p.gradient (Wkp.derivW1pL a b p m) x *
        W1p.intervalRepresentativeL hab (Wkp.firstOrder 1 v) (projIcc a b hab.le x) =
      ∫ x in a..b,
        W1p.intervalRepresentativeL hab (Wkp.firstOrder 1 v) (projIcc a b hab.le x) *
          W1p.gradient (Wkp.derivW1pL a b p m) x :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  have hmid : ∫ x in a..b,
      W1p.gradient (Wkp.firstOrder 1 v) x *
        Wkp.derivIntervalRepresentativeL hab m (projIcc a b hab.le x) =
      ∫ x in a..b,
        Wkp.derivIntervalRepresentativeL hab v (projIcc a b hab.le x) *
          W1p.gradient (Wkp.firstOrder 1 m) x :=
    intervalIntegral_congr_ae_Ioo hab.le <|
      (hgm.and hgv).mono fun x ⟨hmx, hvx⟩ ↦ by dsimp only at hmx hvx ⊢; rw [← hmx, hvx]
  have hswapR : ∫ x in a..b,
      W1p.gradient (Wkp.derivW1pL a b q v) x *
        W1p.intervalRepresentativeL hab (Wkp.firstOrder 1 m) (projIcc a b hab.le x) =
      ∫ x in a..b,
        W1p.intervalRepresentativeL hab (Wkp.firstOrder 1 m) (projIcc a b hab.le x) *
          W1p.gradient (Wkp.derivW1pL a b q v) x :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  rw [hswapL, hibp₁, hmid, hibp₂, hswapR]
  ring

/-- **Variable-rigidity fourth-order Sobolev integration by parts on `(a, b)`.**
For `r ∈ W^{2,2}(a, b)`, `w ∈ W^{4,2}(a, b)`, and `v ∈ W^{2,2}(a, b)`, forming the bending-moment
product `m = Wkp.intervalMulTwoBL hab r (Wkp.secondDerivW2pL a b 2 w) ∈ W^{2,2}(a, b)` gives
`∫_a^b (r w'')'' v = [(r w'')' v]_a^b - [r w'' v']_a^b + ∫_a^b r w'' v''`. -/
theorem integral_weightedFourthDeriv_mul_eq {a b : ℝ} (hab : a < b)
    (r : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) (w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 4)
    (v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    ∫ x in a..b,
        W1p.gradient (Wkp.derivW1pL a b 2
          (Wkp.intervalMulTwoBL hab r (Wkp.secondDerivW2pL a b 2 w))) x *
          W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 v) (projIcc a b hab.le x) =
      (Wkp.derivIntervalRepresentativeL hab
          (Wkp.intervalMulTwoBL hab r (Wkp.secondDerivW2pL a b 2 w))
          ⟨b, right_mem_Icc.2 hab.le⟩ *
          W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 v) ⟨b, right_mem_Icc.2 hab.le⟩ -
        Wkp.derivIntervalRepresentativeL hab
          (Wkp.intervalMulTwoBL hab r (Wkp.secondDerivW2pL a b 2 w))
          ⟨a, left_mem_Icc.2 hab.le⟩ *
          W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 v) ⟨a, left_mem_Icc.2 hab.le⟩) -
      (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 r) ⟨b, right_mem_Icc.2 hab.le⟩ *
          W1p.intervalRepresentativeL hab
            (Wkp.lowerOrder 1 (Wkp.secondDerivW2pL a b 2 w)) ⟨b, right_mem_Icc.2 hab.le⟩ *
          Wkp.derivIntervalRepresentativeL hab v ⟨b, right_mem_Icc.2 hab.le⟩ -
        W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 r) ⟨a, left_mem_Icc.2 hab.le⟩ *
          W1p.intervalRepresentativeL hab
            (Wkp.lowerOrder 1 (Wkp.secondDerivW2pL a b 2 w)) ⟨a, left_mem_Icc.2 hab.le⟩ *
          Wkp.derivIntervalRepresentativeL hab v ⟨a, left_mem_Icc.2 hab.le⟩) +
      ∫ x in a..b,
        W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 r) (projIcc a b hab.le x) *
          W1p.gradient (Wkp.derivW1pL a b 2 (Wkp.toW2pL a b 2 w)) x *
          W1p.gradient (Wkp.derivW1pL a b 2 v) x := by
  have hibp := Wkp.integral_secondDeriv_mul_intervalRepresentativeL_eq hab
    (Wkp.intervalMulTwoBL hab r (Wkp.secondDerivW2pL a b 2 w)) v
  have hrep : W1p.intervalRepresentativeL hab
      (Wkp.lowerOrder 1 (Wkp.intervalMulTwoBL hab r (Wkp.secondDerivW2pL a b 2 w))) =
      W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 r) *
        W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 (Wkp.secondDerivW2pL a b 2 w)) := by
    rw [Wkp.lowerOrder_one_intervalMulTwoBL, ← Wkp.firstOrder_one r,
      ← Wkp.firstOrder_one (Wkp.secondDerivW2pL a b 2 w), W1p.intervalRepresentativeL_intervalMulBL]
  have hcongr : ∫ x in a..b,
      W1p.intervalRepresentativeL hab
        (Wkp.lowerOrder 1 (Wkp.intervalMulTwoBL hab r (Wkp.secondDerivW2pL a b 2 w)))
        (projIcc a b hab.le x) * W1p.gradient (Wkp.derivW1pL a b 2 v) x =
      ∫ x in a..b,
        W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 r) (projIcc a b hab.le x) *
          W1p.gradient (Wkp.derivW1pL a b 2 (Wkp.toW2pL a b 2 w)) x *
          W1p.gradient (Wkp.derivW1pL a b 2 v) x := by
    refine intervalIntegral_congr_ae_Ioo hab.le ?_
    have hw := W1p.value_ae_eq_intervalRepresentativeL hab
      (Wkp.firstOrder 1 (Wkp.secondDerivW2pL a b 2 w))
    rw [Wkp.value_firstOrder, Wkp.value_secondDerivW2pL] at hw
    exact hw.mono fun x hx ↦ by
      dsimp only at hx ⊢
      rw [hrep, ← Wkp.firstOrder_one r, ← Wkp.firstOrder_one (Wkp.secondDerivW2pL a b 2 w),
        ContinuousMap.mul_apply, ← hx]
  rw [hibp, hcongr, hrep, ← Wkp.firstOrder_one r,
    ← Wkp.firstOrder_one (Wkp.secondDerivW2pL a b 2 w), ContinuousMap.mul_apply,
    ContinuousMap.mul_apply]

/-- **Clamped variable-rigidity fourth-order Sobolev integration by parts.**
When the test function `v` lies in `Wkp.clampedSubmodule hab 2`, the `x = a` boundary terms vanish
identically, leaving only the free-end boundary terms at `x = b` and the symmetric bending energy
pairing `∫_a^b r w'' v''`. -/
theorem integral_weightedFourthDeriv_mul_eq_of_mem_clampedSubmodule {a b : ℝ} (hab : a < b)
    (r : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) (w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 4)
    {v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2} (hv : v ∈ Wkp.clampedSubmodule hab 2) :
    ∫ x in a..b,
        W1p.gradient (Wkp.derivW1pL a b 2
          (Wkp.intervalMulTwoBL hab r (Wkp.secondDerivW2pL a b 2 w))) x *
          W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 v) (projIcc a b hab.le x) =
      Wkp.derivIntervalRepresentativeL hab
          (Wkp.intervalMulTwoBL hab r (Wkp.secondDerivW2pL a b 2 w))
          ⟨b, right_mem_Icc.2 hab.le⟩ *
          W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 v) ⟨b, right_mem_Icc.2 hab.le⟩ -
      W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 r) ⟨b, right_mem_Icc.2 hab.le⟩ *
          W1p.intervalRepresentativeL hab
            (Wkp.lowerOrder 1 (Wkp.secondDerivW2pL a b 2 w)) ⟨b, right_mem_Icc.2 hab.le⟩ *
          Wkp.derivIntervalRepresentativeL hab v ⟨b, right_mem_Icc.2 hab.le⟩ +
      ∫ x in a..b,
        W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 r) (projIcc a b hab.le x) *
          W1p.gradient (Wkp.derivW1pL a b 2 (Wkp.toW2pL a b 2 w)) x *
          W1p.gradient (Wkp.derivW1pL a b 2 v) x := by
  obtain ⟨hv0, hv1⟩ := Wkp.mem_clampedSubmodule_iff.1 hv
  rw [Wkp.integral_weightedFourthDeriv_mul_eq hab r w v, hv1, mul_zero, sub_zero]
  linarith [congrArg (Wkp.derivIntervalRepresentativeL hab
    (Wkp.intervalMulTwoBL hab r (Wkp.secondDerivW2pL a b 2 w)) ⟨a, left_mem_Icc.2 hab.le⟩ * ·)
    hv0]

end FourthOrderIBP

end TauCeti.Wkp

end
