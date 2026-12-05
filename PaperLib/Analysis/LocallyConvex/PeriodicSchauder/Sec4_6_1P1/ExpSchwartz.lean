/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_2P1.SmoothPeriodic
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_6_1P1.ModulatedGroup
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Exponentially Decaying Schwartz Spaces, Hardy–Sobolev Weights, and Isotypic Components

This module develops the function-space infrastructure on an $\mathbb{R}_{>0}$-modulated locally
compact abelian group $(G, |\cdot|_G)$ needed for Section 4.6.1 (Bases in the presence of
multiplicity):

1. **Hardy–Sobolev weights and weighted $L^2$ spaces**:
   - `ModulatedGroup.hardySobolevWeight α s g`: the sharp weight
     `max (|g|_G ^ (-2*α)) (|g|_G ^ (2*α)) * (1 + (log |g|_G)^2) ^ (s / 2)`.
   - `ModulatedGroup.hardySobolevSmoothWeight α s g`: the equivalent smooth weight
     `(|g|_G ^ (-2*α) + |g|_G ^ (2*α)) * (1 + (log |g|_G)^2) ^ (s / 2)`.
   - Uniform two-sided equivalence `w ≤ w^{sm} ≤ 2 w` (`hardySobolevWeight_le_smooth_le_two_mul`)
     and the weighted Hilbert space `HardySobolevSpace M μ α s = Lp ℂ 2 (hardySobolevMeasure ...)`.
2. **Exponentially decaying smooth space `SE(ℝ)` (`ExpSchwartzReal`)**:
   - Smooth functions `f : ℝ → ℂ` with super-exponential decay in every derivative:
     `∀ k n : ℕ, ∃ C, ∀ x, exp (k * |x|) * ‖iteratedDeriv n f x‖ ≤ C`.
   - Seminorms `ExpSchwartzReal.seminorm k n` and `WithSeminorms` locally convex topology.
   - Integrability of `x ↦ f x * cexp (I * ω * x) * x^m`, shift invariance (`translate`),
     pointwise differentiation, and the concrete nontrivial Gaussian element
     `ExpSchwartzReal.gaussian` (`x ↦ exp (-x^2)`).
3. **Isotypic component `SE(G)(ω)` (`ExpSchwartzIsotypic`)**:
   - Functions on `G` of the form `φ(u · τ(t)) = ω(u) · f(log t)` with `f ∈ ExpSchwartzReal`
     and `ω ∈ Ĝ¹`, canonically identified as a locally convex space with `ExpSchwartzReal`.
   - Exact Haar integral reduction: for any character `ξ ∈ Ĝ` with `ξ|_{G¹} = ω⁻¹` (or matching
     via conjugate) and any `m : ℕ`, the group integral `∫_G φ(g) ξ(g) (log |g|_G)^m dμ(g)`
     reduces to `μ₁(G¹) * ∫_ℝ f(x) exp(i x₀(ξ) x) x^m dx`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal Pointwise

namespace ModulatedGroup

/-! ### 1. Hardy–Sobolev weights and equivalence -/

section HardySobolevWeights

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

/-- Sharp Hardy–Sobolev weight on a modulated LCA group `G`:
`w_{[-α, α], s}(g) = max (|g|_G ^ (-2*α)) (|g|_G ^ (2*α)) * (1 + (log |g|_G)^2) ^ (s / 2)`. -/
def hardySobolevWeight (M : Modulated G) (α s : ℝ) (g : G) : ℝ :=
  max (M.normReal g ^ (-2 * α)) (M.normReal g ^ (2 * α)) *
    (1 + (M.logNorm g) ^ 2) ^ (s / 2)

/-- Smooth Hardy–Sobolev weight on a modulated LCA group `G`:
`w^{sm}_{[-α, α], s}(g) = (|g|_G ^ (-2*α) + |g|_G ^ (2*α)) * (1 + (log |g|_G)^2) ^ (s / 2)`. -/
def hardySobolevSmoothWeight (M : Modulated G) (α s : ℝ) (g : G) : ℝ :=
  (M.normReal g ^ (-2 * α) + M.normReal g ^ (2 * α)) *
    (1 + (M.logNorm g) ^ 2) ^ (s / 2)

theorem hardySobolevWeight_pos (M : Modulated G) (α s : ℝ) (g : G) :
    0 < hardySobolevWeight M α s g := by
  have h1 : 0 < M.normReal g := M.normReal_pos g
  have h2 : 0 < max (M.normReal g ^ (-2 * α)) (M.normReal g ^ (2 * α)) :=
    lt_max_of_lt_left (Real.rpow_pos_of_pos h1 _)
  have h3 : 0 < (1 + (M.logNorm g) ^ 2) ^ (s / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  exact mul_pos h2 h3

theorem hardySobolevSmoothWeight_pos (M : Modulated G) (α s : ℝ) (g : G) :
    0 < hardySobolevSmoothWeight M α s g := by
  have h1 : 0 < M.normReal g := M.normReal_pos g
  have h2 : 0 < M.normReal g ^ (-2 * α) + M.normReal g ^ (2 * α) :=
    add_pos (Real.rpow_pos_of_pos h1 _) (Real.rpow_pos_of_pos h1 _)
  have h3 : 0 < (1 + (M.logNorm g) ^ 2) ^ (s / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  exact mul_pos h2 h3

/-- Two-sided uniform equivalence between the sharp and smooth Hardy–Sobolev weights:
`w_{I, s}(g) ≤ w^{sm}_{I, s}(g) ≤ 2 * w_{I, s}(g)` for all `g ∈ G`. -/
theorem hardySobolevWeight_le_smooth_le_two_mul (M : Modulated G) (α s : ℝ) (g : G) :
    hardySobolevWeight M α s g ≤ hardySobolevSmoothWeight M α s g ∧
      hardySobolevSmoothWeight M α s g ≤ 2 * hardySobolevWeight M α s g := by
  have h1 : 0 < M.normReal g := M.normReal_pos g
  have ha : 0 ≤ M.normReal g ^ (-2 * α) := (Real.rpow_pos_of_pos h1 _).le
  have hb : 0 ≤ M.normReal g ^ (2 * α) := (Real.rpow_pos_of_pos h1 _).le
  have hc : 0 ≤ (1 + (M.logNorm g) ^ 2) ^ (s / 2) := (Real.rpow_pos_of_pos (by positivity) _).le
  constructor
  · unfold hardySobolevWeight hardySobolevSmoothWeight
    gcongr
    exact max_le (le_add_of_nonneg_right hb) (le_add_of_nonneg_left ha)
  · unfold hardySobolevWeight hardySobolevSmoothWeight
    calc
      (M.normReal g ^ (-2 * α) + M.normReal g ^ (2 * α)) * (1 + M.logNorm g ^ 2) ^ (s / 2)
          ≤ (2 * max (M.normReal g ^ (-2 * α)) (M.normReal g ^ (2 * α))) *
              (1 + M.logNorm g ^ 2) ^ (s / 2) := by
            gcongr
            linarith [le_max_left (M.normReal g ^ (-2 * α)) (M.normReal g ^ (2 * α)),
              le_max_right (M.normReal g ^ (-2 * α)) (M.normReal g ^ (2 * α))]
      _ = 2 * (max (M.normReal g ^ (-2 * α)) (M.normReal g ^ (2 * α)) *
            (1 + M.logNorm g ^ 2) ^ (s / 2)) := by ring

theorem continuous_hardySobolevWeight (M : Modulated G) (α s : ℝ) :
    Continuous (hardySobolevWeight M α s) := by
  unfold hardySobolevWeight
  have hpos : ∀ g : G, M.normReal g ≠ 0 := fun g ↦ (M.normReal_pos g).ne'
  have h1 : Continuous fun g : G ↦ M.normReal g ^ (-2 * α) :=
    M.continuous_normReal.rpow continuous_const fun g ↦ Or.inl (hpos g)
  have h2 : Continuous fun g : G ↦ M.normReal g ^ (2 * α) :=
    M.continuous_normReal.rpow continuous_const fun g ↦ Or.inl (hpos g)
  have h3 : Continuous fun g : G ↦ (1 + (M.logNorm g) ^ 2) ^ (s / 2) :=
    (continuous_const.add (M.continuous_logNorm.pow 2)).rpow continuous_const fun g ↦
      Or.inl (by change 1 + (M.logNorm g) ^ 2 ≠ 0; positivity)
  exact (h1.max h2).mul h3

theorem continuous_hardySobolevSmoothWeight (M : Modulated G) (α s : ℝ) :
    Continuous (hardySobolevSmoothWeight M α s) := by
  unfold hardySobolevSmoothWeight
  have hpos : ∀ g : G, M.normReal g ≠ 0 := fun g ↦ (M.normReal_pos g).ne'
  have h1 : Continuous fun g : G ↦ M.normReal g ^ (-2 * α) :=
    M.continuous_normReal.rpow continuous_const fun g ↦ Or.inl (hpos g)
  have h2 : Continuous fun g : G ↦ M.normReal g ^ (2 * α) :=
    M.continuous_normReal.rpow continuous_const fun g ↦ Or.inl (hpos g)
  have h3 : Continuous fun g : G ↦ (1 + (M.logNorm g) ^ 2) ^ (s / 2) :=
    (continuous_const.add (M.continuous_logNorm.pow 2)).rpow continuous_const fun g ↦
      Or.inl (by change 1 + (M.logNorm g) ^ 2 ≠ 0; positivity)
  exact (h1.add h2).mul h3

/-- Weighted measure `w_{[-α, α], s} · μ` on `G` defining the Hardy–Sobolev space
`W_{[-α, α]}^{s, 2}(G) = Lp ℂ 2 (hardySobolevMeasure M μ α s)`. -/
def hardySobolevMeasure [MeasurableSpace G]
    (M : Modulated G) (μ : Measure G) (α s : ℝ) : Measure G :=
  μ.withDensity fun g ↦ ENNReal.ofReal (hardySobolevWeight M α s g)

/-- The Hardy–Sobolev Hilbert space `W_{[-α, α]}^{s, 2}(G)` realized directly as
`MeasureTheory.Lp ℂ 2 (hardySobolevMeasure M μ α s)`. -/
abbrev HardySobolevSpace [MeasurableSpace G]
    (M : Modulated G) (μ : Measure G) (α s : ℝ) : Type _ :=
  Lp ℂ 2 (hardySobolevMeasure M μ α s)

end HardySobolevWeights

/-! ### 2. Exponentially decaying Schwartz space `SE(ℝ)` -/

section ExpSchwartzReal

/-- The space `SE(ℝ)` of smooth functions `f : ℝ → ℂ` with super-exponential decay in every
derivative: for all `k n : ℕ`, `sup_{x ∈ ℝ} exp (k * |x|) * ‖iteratedDeriv n f x‖ < ∞`.
Under the logarithmic change of coordinates `x = log t`, this is the Fréchet space `SE(ℝ>0)`
of exponentially decaying smooth functions on `ℝ>0`.

Unified transparently onto the canonical carrier
`LocallyConvex.PeriodicSchauder.ExpSchwartzReal`. -/
-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
abbrev ExpSchwartzReal : Type :=
  LocallyConvex.PeriodicSchauder.ExpSchwartzReal

namespace ExpSchwartzReal

theorem ext {f g : ExpSchwartzReal} (h : ∀ x : ℝ, f x = g x) : f = g :=
  LocallyConvex.PeriodicSchauder.ExpSchwartzReal.ext_of_forall h

/-- Compatibility projection forwarding to
`LocallyConvex.PeriodicSchauder.ExpSchwartzReal.smooth`. -/
theorem smooth' (f : ExpSchwartzReal) : ContDiff ℝ (⊤ : ℕ∞) f.toFun :=
  f.smooth

/-- Compatibility projection forwarding to
`LocallyConvex.PeriodicSchauder.ExpSchwartzReal.expDecay`. -/
theorem decay' (f : ExpSchwartzReal) :
    ∀ k n : ℕ, ∃ C : ℝ, ∀ x : ℝ,
      Real.exp ((k : ℝ) * |x|) * ‖iteratedDeriv n f.toFun x‖ ≤ C :=
  f.expDecay

theorem contDiff (f : ExpSchwartzReal) : ContDiff ℝ (⊤ : ℕ∞) f :=
  f.smooth

theorem continuous (f : ExpSchwartzReal) : Continuous f :=
  f.smooth.continuous

theorem continuous_iteratedDeriv (f : ExpSchwartzReal) (n : ℕ) :
    Continuous (iteratedDeriv n f) :=
  f.smooth.continuous_iteratedDeriv n (mod_cast le_top)

theorem decay_nonneg (f : ExpSchwartzReal) (k n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, Real.exp ((k : ℝ) * |x|) * ‖iteratedDeriv n f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := f.expDecay k n
  refine ⟨max C 0, le_max_right _ _, fun x ↦ (hC x).trans (le_max_left _ _)⟩

/-- The `(k, n)`-th exponential Schwartz seminorm value
`sup_{x ∈ ℝ} exp (k * |x|) * ‖iteratedDeriv n f x‖`. -/
def seminormFun (k n : ℕ) (f : ExpSchwartzReal) : ℝ :=
  LocallyConvex.PeriodicSchauder.expSeminorm k n f

theorem bddAbove_weightedDeriv (k n : ℕ) (f : ExpSchwartzReal) :
    BddAbove (Set.range fun x : ℝ ↦ Real.exp ((k : ℝ) * |x|) * ‖iteratedDeriv n f x‖) :=
  f.bddAbove_exp_mul_norm_iteratedDeriv k n

theorem seminormFun_nonneg (k n : ℕ) (f : ExpSchwartzReal) : 0 ≤ seminormFun k n f :=
  apply_nonneg (LocallyConvex.PeriodicSchauder.expSeminorm k n) f

theorem le_seminormFun (k n : ℕ) (f : ExpSchwartzReal) (x : ℝ) :
    Real.exp ((k : ℝ) * |x|) * ‖iteratedDeriv n f x‖ ≤ seminormFun k n f :=
  LocallyConvex.PeriodicSchauder.exp_mul_norm_iteratedDeriv_le_expSeminorm f k n x

theorem seminormFun_le_of_forall (k n : ℕ) (f : ExpSchwartzReal) {C : ℝ}
    (h : ∀ x : ℝ, Real.exp ((k : ℝ) * |x|) * ‖iteratedDeriv n f x‖ ≤ C) :
    seminormFun k n f ≤ C :=
  ciSup_le h

theorem coe_zero : ((0 : ExpSchwartzReal) : ℝ → ℂ) = 0 :=
  rfl

theorem zero_apply (x : ℝ) : (0 : ExpSchwartzReal) x = 0 :=
  rfl

theorem add_apply (f g : ExpSchwartzReal) (x : ℝ) : (f + g) x = f x + g x :=
  rfl

theorem neg_apply (f : ExpSchwartzReal) (x : ℝ) : (-f) x = -f x :=
  rfl

theorem sub_apply (f g : ExpSchwartzReal) (x : ℝ) : (f - g) x = f x - g x :=
  rfl

theorem smul_apply (c : ℂ) (f : ExpSchwartzReal) (x : ℝ) : (c • f) x = c * f x :=
  rfl

/-- The `(k, n)`-th exponential Schwartz seminorm on `ExpSchwartzReal`. -/
def seminorm (k n : ℕ) : Seminorm ℂ ExpSchwartzReal :=
  LocallyConvex.PeriodicSchauder.expSeminorm k n

/-- The family of exponential Schwartz seminorms indexed by `ℕ × ℕ`. -/
def seminormFamily : SeminormFamily ℂ ExpSchwartzReal (ℕ × ℕ) :=
  fun kn ↦ seminorm kn.1 kn.2

theorem withSeminorms : WithSeminorms seminormFamily :=
  LocallyConvex.PeriodicSchauder.withSeminorms_expSeminorm

/-- Pointwise exponential decay bound from `seminorm k 0`. -/
theorem norm_apply_le (k : ℕ) (f : ExpSchwartzReal) (x : ℝ) :
    ‖f x‖ ≤ Real.exp (-(k : ℝ) * |x|) * seminorm k 0 f := by
  have h := le_seminormFun k 0 f x
  rw [iteratedDeriv_zero] at h
  have hpos : 0 < Real.exp ((k : ℝ) * |x|) := Real.exp_pos _
  have hle : ‖f x‖ ≤ seminorm k 0 f / Real.exp ((k : ℝ) * |x|) := by
    rw [le_div_iff₀' hpos]
    exact h
  calc
    ‖f x‖ ≤ seminorm k 0 f / Real.exp ((k : ℝ) * |x|) := hle
    _ = Real.exp (-(k : ℝ) * |x|) * seminorm k 0 f := by
      rw [neg_mul, Real.exp_neg, div_eq_inv_mul]

/-- Elementary inequality `|x|^m * exp (-|x|) ≤ m!` for all `x : ℝ` and `m : ℕ`. -/
private theorem abs_pow_mul_exp_neg_abs_le (m : ℕ) (x : ℝ) :
    |x| ^ m * Real.exp (-|x|) ≤ (m.factorial : ℝ) := by
  have hterm : |x| ^ m / (m.factorial : ℝ) ≤ Real.exp |x| :=
    Real.pow_div_factorial_le_exp |x| (abs_nonneg x) m
  have hmul : |x| ^ m ≤ Real.exp |x| * (m.factorial : ℝ) :=
    (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp hterm
  calc
    |x| ^ m * Real.exp (-|x|) ≤ (Real.exp |x| * (m.factorial : ℝ)) * Real.exp (-|x|) := by
      gcongr
    _ = (m.factorial : ℝ) * (Real.exp |x| * Real.exp (-|x|)) := by ring
    _ = (m.factorial : ℝ) := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Integrability of `x ↦ exp (-|x|)` on `ℝ`. -/
theorem integrable_exp_neg_abs : Integrable (fun x : ℝ ↦ Real.exp (-|x|)) volume := by
  have h1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Set.Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0 |> fun h ↦ by
      simpa [neg_one_mul] using h
  have h2 : IntegrableOn (fun x : ℝ ↦ Real.exp x) (Set.Iic 0) volume := by
    have hcomp := (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0)
    have hneg : IntegrableOn (fun x : ℝ ↦ Real.exp (-1 * (-x))) (Set.Iio 0) volume := by
      have hmap := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Set.Ioi 0)
        (f := fun x : ℝ ↦ Real.exp (-1 * x))
      have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by
        ext x; simp
      rw [hpre] at hmap
      exact hmap.mpr hcomp
    have hcongr : IntegrableOn (fun x : ℝ ↦ Real.exp x) (Set.Iio 0) volume := by
      simpa using hneg
    exact hcongr.congr_set_ae Iio_ae_eq_Iic.symm
  have hpos : IntegrableOn (fun x : ℝ ↦ Real.exp (-|x|)) (Set.Ioi 0) volume :=
    h1.congr_fun (fun x hx ↦ by rw [abs_of_pos hx]) measurableSet_Ioi
  have hneg : IntegrableOn (fun x : ℝ ↦ Real.exp (-|x|)) (Set.Iic 0) volume :=
    h2.congr_fun (fun x hx ↦ by rw [abs_of_nonpos hx, neg_neg]) measurableSet_Iic
  have hunion := hneg.union hpos
  rwa [Set.Iic_union_Ioi, integrableOn_univ] at hunion

/-- Every `f ∈ ExpSchwartzReal` multiplied by `cexp (I * ω * x) * x^m` is Lebesgue integrable
on `ℝ`. -/
theorem integrable_mul_exp_mul_pow (f : ExpSchwartzReal) (ω : ℝ) (m : ℕ) :
    Integrable (fun x : ℝ ↦ f x * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * (x : ℂ) ^ m)
      volume := by
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ f x * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * (x : ℂ) ^ m) volume :=
    ((f.continuous.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).mul
      (Complex.continuous_ofReal.pow m)).aestronglyMeasurable
  have hdom : Integrable (fun x : ℝ ↦
      ((m.factorial : ℝ) * seminorm 2 0 f) * Real.exp (-|x|)) volume :=
    integrable_exp_neg_abs.const_mul _
  refine hdom.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  have hnorm_exp : ‖Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))‖ = 1 := by
    have heq : Complex.I * (ω : ℂ) * (x : ℂ) = ((ω * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, norm_mul, hnorm_exp, mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hf := norm_apply_le 2 f x
  have hfac := abs_pow_mul_exp_neg_abs_le m x
  have hsplit : Real.exp (-((2 : ℕ) : ℝ) * |x|) = Real.exp (-|x|) * Real.exp (-|x|) := by
    rw [← Real.exp_add]; congr 1; norm_num; ring
  have hf' : ‖f x‖ ≤ Real.exp (-|x|) * Real.exp (-|x|) * seminorm 2 0 f := by
    rwa [hsplit] at hf
  calc
    ‖f x‖ * |x| ^ m ≤ (Real.exp (-|x|) * Real.exp (-|x|) * seminorm 2 0 f) * |x| ^ m := by
      gcongr
    _ = (|x| ^ m * Real.exp (-|x|)) * seminorm 2 0 f * Real.exp (-|x|) := by ring
    _ ≤ (m.factorial : ℝ) * seminorm 2 0 f * Real.exp (-|x|) := by
      gcongr

/-- Norm bound for the exponential-moment integral of `f ∈ ExpSchwartzReal`. -/
theorem norm_integral_mul_exp_mul_pow_le (f : ExpSchwartzReal) (ω : ℝ) (m : ℕ) :
    ‖∫ x : ℝ, f x * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * (x : ℂ) ^ m‖ ≤
      ((m.factorial : ℝ) * ∫ x : ℝ, Real.exp (-|x|)) * seminorm 2 0 f := by
  have hpt : ∀ x : ℝ,
      ‖f x * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * (x : ℂ) ^ m‖ ≤
        ((m.factorial : ℝ) * seminorm 2 0 f) * Real.exp (-|x|) := fun x ↦ by
    have hnorm_exp : ‖Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))‖ = 1 := by
      have heq : Complex.I * (ω : ℂ) * (x : ℂ) = ((ω * x : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, hnorm_exp, mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hf := norm_apply_le 2 f x
    have hfac := abs_pow_mul_exp_neg_abs_le m x
    have hsplit : Real.exp (-((2 : ℕ) : ℝ) * |x|) = Real.exp (-|x|) * Real.exp (-|x|) := by
      rw [← Real.exp_add]; congr 1; norm_num; ring
    have hf' : ‖f x‖ ≤ Real.exp (-|x|) * Real.exp (-|x|) * seminorm 2 0 f := by
      rwa [hsplit] at hf
    calc
      ‖f x‖ * |x| ^ m ≤ (Real.exp (-|x|) * Real.exp (-|x|) * seminorm 2 0 f) * |x| ^ m := by
        gcongr
      _ = (|x| ^ m * Real.exp (-|x|)) * seminorm 2 0 f * Real.exp (-|x|) := by ring
      _ ≤ (m.factorial : ℝ) * seminorm 2 0 f * Real.exp (-|x|) := by
        gcongr
  calc
    ‖∫ x : ℝ, f x * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * (x : ℂ) ^ m‖
        ≤ ∫ x : ℝ, ‖f x * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * (x : ℂ) ^ m‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, ((m.factorial : ℝ) * seminorm 2 0 f) * Real.exp (-|x|) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_exp_neg_abs.const_mul _) (Eventually.of_forall hpt)
    _ = ((m.factorial : ℝ) * seminorm 2 0 f) * ∫ x : ℝ, Real.exp (-|x|) :=
          integral_const_mul _ _
    _ = ((m.factorial : ℝ) * ∫ x : ℝ, Real.exp (-|x|)) * seminorm 2 0 f := by ring

/-- Continuous linear moment functional on `ExpSchwartzReal`:
`f ↦ ∫_ℝ f(x) exp(i ω x) x^m dx`. -/
def momentCLM (ω : ℝ) (m : ℕ) : StrongDual ℂ ExpSchwartzReal :=
  let L : ExpSchwartzReal →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦
        ∫ x : ℝ, f x * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * (x : ℂ) ^ m
      map_add' := fun f g ↦ by
        have hf := integrable_mul_exp_mul_pow f ω m
        have hg := integrable_mul_exp_mul_pow g ω m
        have hadd : (fun x : ℝ ↦
            (f + g) x * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * (x : ℂ) ^ m) =
            fun x ↦ f x * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * (x : ℂ) ^ m +
              g x * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * (x : ℂ) ^ m := by
          ext x; simp [add_mul]
        rw [hadd, integral_add hf hg]
      map_smul' := fun c f ↦ by
        simp only [smul_apply, RingHom.id_apply, smul_eq_mul]
        have hsmul : (fun x : ℝ ↦
            c * f x * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * (x : ℂ) ^ m) =
            fun x ↦ c * (f x * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * (x : ℂ) ^ m) := by
          ext x; ring
        rw [hsmul, integral_const_mul] }
  let C : ℝ≥0 := ⟨(m.factorial : ℝ) * ∫ x : ℝ, Real.exp (-|x|),
    mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ ↦ (Real.exp_pos _).le)⟩
  ⟨L, WithSeminorms.continuous_of_isBounded withSeminorms (norm_withSeminorms ℂ ℂ) L fun _ ↦
    ⟨{(2, 0)}, C, Seminorm.le_def.2 fun f ↦ by
      change ‖L f‖ ≤ (C : ℝ) * (Finset.sup {(2, 0)} seminormFamily) f
      rw [Finset.sup_singleton]
      exact norm_integral_mul_exp_mul_pow_le f ω m⟩⟩

@[simp]
theorem momentCLM_apply (ω : ℝ) (m : ℕ) (f : ExpSchwartzReal) :
    momentCLM ω m f =
      ∫ x : ℝ, f x * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * (x : ℂ) ^ m :=
  rfl

/-- Translation `f ↦ (x ↦ f (x + a))` on `ExpSchwartzReal`. -/
def translate (a : ℝ) (f : ExpSchwartzReal) : ExpSchwartzReal where
  toFun x := f (x + a)
  smooth := f.smooth.comp (contDiff_id.add contDiff_const)
  expDecay k n := by
    obtain ⟨C, _, hC⟩ := f.decay_nonneg k n
    refine ⟨Real.exp ((k : ℝ) * |a|) * C, fun x ↦ ?_⟩
    have hder : iteratedDeriv n (fun y ↦ f (y + a)) x = iteratedDeriv n f (x + a) :=
      congrFun (iteratedDeriv_comp_add_const n f a) x
    rw [hder]
    have htri : |x| ≤ |x + a| + |a| := by
      have h1 : |x| = |(x + a) - a| := by ring_nf
      rw [h1]
      exact abs_sub (x + a) a
    have hexp : Real.exp ((k : ℝ) * |x|) ≤
        Real.exp ((k : ℝ) * |a|) * Real.exp ((k : ℝ) * |x + a|) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    calc
      Real.exp ((k : ℝ) * |x|) * ‖iteratedDeriv n f (x + a)‖
          ≤ (Real.exp ((k : ℝ) * |a|) * Real.exp ((k : ℝ) * |x + a|)) *
              ‖iteratedDeriv n f (x + a)‖ := by gcongr
      _ = Real.exp ((k : ℝ) * |a|) *
            (Real.exp ((k : ℝ) * |x + a|) * ‖iteratedDeriv n f (x + a)‖) := by ring
      _ ≤ Real.exp ((k : ℝ) * |a|) * C :=
            mul_le_mul_of_nonneg_left (hC (x + a)) (Real.exp_pos _).le

@[simp]
theorem translate_apply (a : ℝ) (f : ExpSchwartzReal) (x : ℝ) :
    translate a f x = f (x + a) :=
  rfl

/-- Translation as a continuous linear operator on `ExpSchwartzReal`. -/
def translateCLM (a : ℝ) : ExpSchwartzReal →L[ℂ] ExpSchwartzReal :=
  let L : ExpSchwartzReal →ₗ[ℂ] ExpSchwartzReal :=
    { toFun := translate a
      map_add' := fun f g ↦ by ext x; simp
      map_smul' := fun c f ↦ by ext x; simp }
  ⟨L, WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms L fun ⟨k, n⟩ ↦ by
    let C : ℝ≥0 := ⟨Real.exp ((k : ℝ) * |a|), (Real.exp_pos _).le⟩
    refine ⟨{(k, n)}, C, Seminorm.le_def.2 fun f ↦ ?_⟩
    change seminormFun k n (translate a f) ≤ (C : ℝ) * (Finset.sup {(k, n)} seminormFamily) f
    rw [Finset.sup_singleton]
    refine seminormFun_le_of_forall k n (translate a f) fun x ↦ ?_
    have hder : iteratedDeriv n (translate a f) x = iteratedDeriv n f (x + a) :=
      congrFun (iteratedDeriv_comp_add_const n f a) x
    rw [hder]
    have htri : |x| ≤ |x + a| + |a| := by
      have h1 : |x| = |(x + a) - a| := by ring_nf
      rw [h1]
      exact abs_sub (x + a) a
    have hexp : Real.exp ((k : ℝ) * |x|) ≤
        Real.exp ((k : ℝ) * |a|) * Real.exp ((k : ℝ) * |x + a|) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    calc
      Real.exp ((k : ℝ) * |x|) * ‖iteratedDeriv n f (x + a)‖
          ≤ (Real.exp ((k : ℝ) * |a|) * Real.exp ((k : ℝ) * |x + a|)) *
              ‖iteratedDeriv n f (x + a)‖ := by gcongr
      _ = Real.exp ((k : ℝ) * |a|) *
            (Real.exp ((k : ℝ) * |x + a|) * ‖iteratedDeriv n f (x + a)‖) := by ring
      _ ≤ (C : ℝ) * seminormFun k n f :=
            mul_le_mul_of_nonneg_left (le_seminormFun k n f (x + a)) (Real.exp_pos _).le⟩

@[simp]
theorem translateCLM_apply (a : ℝ) (f : ExpSchwartzReal) :
    translateCLM a f = translate a f :=
  rfl

/-- Elementary Gaussian domination: `exp (k * |x|) * exp (-x^2 / 2) ≤ exp (k^2 / 2)`. -/
private theorem exp_mul_abs_mul_exp_neg_half_sq_le (k : ℕ) (x : ℝ) :
    Real.exp ((k : ℝ) * |x|) * Real.exp (-x ^ 2 / 2) ≤ Real.exp ((k : ℝ) ^ 2 / 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : 0 ≤ (|x| - (k : ℝ)) ^ 2 := sq_nonneg _
  have habs : |x| ^ 2 = x ^ 2 := sq_abs x
  nlinarith

/-- The Gaussian `x ↦ exp (-x^2)` lies in `ExpSchwartzReal`, witnessing
`Nontrivial ExpSchwartzReal`. -/
def gaussian : ExpSchwartzReal where
  toFun x := Complex.exp (-(x : ℂ) ^ 2)
  smooth :=
    Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.pow 2).neg)
  expDecay k n := by
    have hpoly : ∀ m : ℕ, ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x : ℝ,
        ‖iteratedDeriv m (fun y : ℝ ↦ Complex.exp (-(y : ℂ) ^ 2)) x‖ ≤
          C * (1 + |x|) ^ d * Real.exp (-x ^ 2) := by
      have hrep : ∀ m : ℕ, ∃ (deg : ℕ) (coeff : ℕ → ℂ), ∀ x : ℝ,
          iteratedDeriv m (fun y : ℝ ↦ Complex.exp (-(y : ℂ) ^ 2)) x =
            (∑ j ∈ Finset.range (deg + 1), coeff j * (x : ℂ) ^ j) *
              Complex.exp (-(x : ℂ) ^ 2) := by
        intro m
        induction m with
        | zero =>
          refine ⟨0, fun _ ↦ 1, fun x ↦ by simp⟩
        | succ m ih =>
          obtain ⟨deg, coeff, hp⟩ := ih
          let coeff' : ℕ → ℂ := fun j ↦
            ((j + 1 : ℕ) : ℂ) * (if j + 1 < deg + 1 then coeff (j + 1) else 0) -
              2 * (if 0 < j ∧ j - 1 < deg + 1 then coeff (j - 1) else 0)
          refine ⟨deg + 1, coeff', fun x ↦ ?_⟩
          rw [iteratedDeriv_succ]
          have hfun : iteratedDeriv m (fun y : ℝ ↦ Complex.exp (-(y : ℂ) ^ 2)) =
              fun y : ℝ ↦ (∑ j ∈ Finset.range (deg + 1), coeff j * (y : ℂ) ^ j) *
                Complex.exp (-(y : ℂ) ^ 2) := funext hp
          rw [hfun]
          have hd1 : HasDerivAt
              (fun y : ℝ ↦ ∑ j ∈ Finset.range (deg + 1), coeff j * (y : ℂ) ^ j)
              (∑ j ∈ Finset.range (deg + 1),
                coeff j * ((j : ℂ) * (x : ℂ) ^ (j - 1))) x := by
            have hterm : ∀ j ∈ Finset.range (deg + 1),
                HasDerivAt (fun y : ℝ ↦ coeff j * (y : ℂ) ^ j)
                  (coeff j * ((j : ℂ) * (x : ℂ) ^ (j - 1))) x := fun j _ ↦ by
              have h0 : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
              simpa using (h0.pow j).const_mul (coeff j)
            simpa using HasDerivAt.fun_sum hterm
          have hd2 : HasDerivAt (fun y : ℝ ↦ Complex.exp (-(y : ℂ) ^ 2))
              ((-2 * (x : ℂ)) * Complex.exp (-(x : ℂ) ^ 2)) x := by
            have hsq : HasDerivAt (fun y : ℝ ↦ -((y : ℂ) ^ 2)) (-(2 * (x : ℂ))) x := by
              have h0 : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
              have h1 := (h0.pow 2).neg
              convert h1 using 1
              ring
            have hexp := hsq.cexp
            convert hexp using 1
            ring
          have hprod_deriv : deriv
              (fun y : ℝ ↦ (∑ j ∈ Finset.range (deg + 1), coeff j * (y : ℂ) ^ j) *
                Complex.exp (-(y : ℂ) ^ 2)) x =
              (∑ j ∈ Finset.range (deg + 1), coeff j * ((j : ℂ) * (x : ℂ) ^ (j - 1))) *
                Complex.exp (-(x : ℂ) ^ 2) +
              (∑ j ∈ Finset.range (deg + 1), coeff j * (x : ℂ) ^ j) *
                ((-2 * (x : ℂ)) * Complex.exp (-(x : ℂ) ^ 2)) :=
            (hd1.mul hd2).deriv
          rw [hprod_deriv]
          have hsum_eq :
              (∑ j ∈ Finset.range (deg + 1), coeff j * ((j : ℂ) * (x : ℂ) ^ (j - 1))) +
                (∑ j ∈ Finset.range (deg + 1), coeff j * (x : ℂ) ^ j) * (-2 * (x : ℂ)) =
              ∑ j ∈ Finset.range (deg + 2), coeff' j * (x : ℂ) ^ j := by
            have hsplit : ∑ j ∈ Finset.range (deg + 2), coeff' j * (x : ℂ) ^ j =
                (∑ j ∈ Finset.range (deg + 2),
                  ((j + 1 : ℕ) : ℂ) *
                    (if j + 1 < deg + 1 then coeff (j + 1) else 0) * (x : ℂ) ^ j) -
                (∑ j ∈ Finset.range (deg + 2),
                  2 * (if 0 < j ∧ j - 1 < deg + 1 then coeff (j - 1) else 0) * (x : ℂ) ^ j) := by
              simp only [coeff', sub_mul, Finset.sum_sub_distrib]
            rw [hsplit]
            have hA :
                (∑ j ∈ Finset.range (deg + 2),
                  ((j + 1 : ℕ) : ℂ) *
                    (if j + 1 < deg + 1 then coeff (j + 1) else 0) * (x : ℂ) ^ j) =
                ∑ j ∈ Finset.range (deg + 1), coeff j * ((j : ℂ) * (x : ℂ) ^ (j - 1)) := by
              conv_lhs => rw [Finset.sum_range_succ, Finset.sum_range_succ]
              have hlast1 : ¬(deg + 1 + 1 < deg + 1) := by omega
              have hlast2 : ¬(deg + 1 < deg + 1) := by omega
              rw [ite_eq_right hlast1, ite_eq_right hlast2]
              simp only [mul_zero, zero_mul, add_zero]
              conv_rhs => rw [Finset.sum_range_succ']
              have h0 : coeff 0 * (((0 : ℕ) : ℂ) * (x : ℂ) ^ (0 - 1)) = 0 := by simp
              rw [h0, add_zero]
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hj' : j + 1 < deg + 1 := by
                have := Finset.mem_range.mp hj
                omega
              rw [ite_eq_left hj', Nat.add_sub_cancel]
              ring
            have hB :
                (∑ j ∈ Finset.range (deg + 2),
                  2 * (if 0 < j ∧ j - 1 < deg + 1 then coeff (j - 1) else 0) * (x : ℂ) ^ j) =
                (∑ j ∈ Finset.range (deg + 1), coeff j * (x : ℂ) ^ j) * (2 * (x : ℂ)) := by
              rw [Finset.sum_range_succ', Finset.sum_mul]
              simp only [lt_self_iff_false, false_and, ↓reduceIte, mul_zero, zero_mul, add_zero]
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hj' : 0 < j + 1 ∧ j + 1 - 1 < deg + 1 := by
                have := Finset.mem_range.mp hj
                omega
              rw [ite_eq_left hj', Nat.add_sub_cancel, pow_succ]
              ring
            rw [hA, hB]
            ring
          calc
            (∑ j ∈ Finset.range (deg + 1), coeff j * ((j : ℂ) * (x : ℂ) ^ (j - 1))) *
                Complex.exp (-(x : ℂ) ^ 2) +
              (∑ j ∈ Finset.range (deg + 1), coeff j * (x : ℂ) ^ j) *
                ((-2 * (x : ℂ)) * Complex.exp (-(x : ℂ) ^ 2))
                = ((∑ j ∈ Finset.range (deg + 1), coeff j * ((j : ℂ) * (x : ℂ) ^ (j - 1))) +
                    (∑ j ∈ Finset.range (deg + 1), coeff j * (x : ℂ) ^ j) * (-2 * (x : ℂ))) *
                    Complex.exp (-(x : ℂ) ^ 2) := by ring
            _ = (∑ j ∈ Finset.range (deg + 1 + 1), coeff' j * (x : ℂ) ^ j) *
                  Complex.exp (-(x : ℂ) ^ 2) := by rw [hsum_eq]
      intro m
      obtain ⟨deg, coeff, hp⟩ := hrep m
      refine ⟨deg, ∑ i ∈ Finset.range (deg + 1), ‖coeff i‖,
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun x ↦ ?_⟩
      rw [hp x, norm_mul]
      have hexp : ‖Complex.exp (-(x : ℂ) ^ 2)‖ = Real.exp (-x ^ 2) := by
        rw [Complex.norm_exp]
        congr 1
        simp [← Complex.ofReal_pow]
      rw [hexp]
      have hpeval : ‖∑ i ∈ Finset.range (deg + 1), coeff i * (x : ℂ) ^ i‖ ≤
          (∑ i ∈ Finset.range (deg + 1), ‖coeff i‖) * (1 + |x|) ^ deg := by
        rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        have hi_le : i ≤ deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h1 : |x| ^ i ≤ (1 + |x|) ^ i := pow_le_pow_left₀ (abs_nonneg x) (by linarith) i
        have h2 : (1 + |x|) ^ i ≤ (1 + |x|) ^ deg :=
          pow_le_pow_right₀ (by linarith [abs_nonneg x]) hi_le
        exact mul_le_mul_of_nonneg_left (h1.trans h2) (norm_nonneg _)
      exact mul_le_mul_of_nonneg_right hpeval (Real.exp_pos _).le
    obtain ⟨d, C, _, hC⟩ := hpoly n
    refine ⟨C * (2 : ℝ) ^ d * (1 + (d.factorial : ℝ)) * Real.exp ((1 + (k : ℝ) ^ 2) / 2),
      fun x ↦ ?_⟩
    have hsplit : Real.exp (-x ^ 2) = Real.exp (-x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hhalf1 : Real.exp (-x ^ 2 / 2) ≤ Real.exp (1 / 2) * Real.exp (-|x|) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq : 0 ≤ (|x| - 1) ^ 2 := sq_nonneg _
      have habs : |x| ^ 2 = x ^ 2 := sq_abs x
      nlinarith
    have hpow : (1 + |x|) ^ d ≤ (2 : ℝ) ^ d * (1 + |x| ^ d) := by
      have hmax : 1 + |x| ≤ 2 * max 1 |x| := by
        linarith [le_max_left (1 : ℝ) |x|, le_max_right (1 : ℝ) |x|]
      calc
        (1 + |x|) ^ d ≤ (2 * max 1 |x|) ^ d := pow_le_pow_left₀ (by positivity) hmax d
        _ = (2 : ℝ) ^ d * (max 1 |x|) ^ d := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ d * (1 + |x| ^ d) := by
          gcongr
          rcases le_total (1 : ℝ) |x| with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (abs_nonneg x) d]
    have hfac : (1 + |x| ^ d) * Real.exp (-|x|) ≤ 1 + (d.factorial : ℝ) := by
      rw [add_mul, one_mul]
      have he1 : Real.exp (-|x|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg x))
      linarith [abs_pow_mul_exp_neg_abs_le d x]
    have hstep1 : Real.exp ((k : ℝ) * |x|) *
          ‖iteratedDeriv n (fun y : ℝ ↦ Complex.exp (-(y : ℂ) ^ 2)) x‖ ≤
        C * ((1 + |x|) ^ d * Real.exp (-x ^ 2 / 2)) *
          (Real.exp ((k : ℝ) * |x|) * Real.exp (-x ^ 2 / 2)) := by
      calc
        Real.exp ((k : ℝ) * |x|) *
            ‖iteratedDeriv n (fun y : ℝ ↦ Complex.exp (-(y : ℂ) ^ 2)) x‖
            ≤ Real.exp ((k : ℝ) * |x|) * (C * (1 + |x|) ^ d * Real.exp (-x ^ 2)) := by
              gcongr
              exact hC x
        _ = C * ((1 + |x|) ^ d * Real.exp (-x ^ 2 / 2)) *
              (Real.exp ((k : ℝ) * |x|) * Real.exp (-x ^ 2 / 2)) := by
              rw [hsplit]; ring
    have hstep2 : (1 + |x|) ^ d * Real.exp (-x ^ 2 / 2) ≤
        (2 : ℝ) ^ d * (1 + (d.factorial : ℝ)) * Real.exp (1 / 2) := by
      calc
        (1 + |x|) ^ d * Real.exp (-x ^ 2 / 2)
            ≤ ((2 : ℝ) ^ d * (1 + |x| ^ d)) * (Real.exp (1 / 2) * Real.exp (-|x|)) := by
              gcongr
        _ = (2 : ℝ) ^ d * ((1 + |x| ^ d) * Real.exp (-|x|)) * Real.exp (1 / 2) := by ring
        _ ≤ (2 : ℝ) ^ d * (1 + (d.factorial : ℝ)) * Real.exp (1 / 2) := by gcongr
    have hstep3 := exp_mul_abs_mul_exp_neg_half_sq_le k x
    calc
      Real.exp ((k : ℝ) * |x|) *
          ‖iteratedDeriv n (fun y : ℝ ↦ Complex.exp (-(y : ℂ) ^ 2)) x‖
          ≤ C * ((2 : ℝ) ^ d * (1 + (d.factorial : ℝ)) * Real.exp (1 / 2)) *
              Real.exp ((k : ℝ) ^ 2 / 2) := by
            refine hstep1.trans ?_
            gcongr
      _ = C * (2 : ℝ) ^ d * (1 + (d.factorial : ℝ)) * Real.exp ((1 + (k : ℝ) ^ 2) / 2) := by
            have hexp : Real.exp (1 / 2) * Real.exp ((k : ℝ) ^ 2 / 2) =
                Real.exp ((1 + (k : ℝ) ^ 2) / 2) := by
              rw [← Real.exp_add]; congr 1; ring
            calc
              C * ((2 : ℝ) ^ d * (1 + (d.factorial : ℝ)) * Real.exp (1 / 2)) *
                  Real.exp ((k : ℝ) ^ 2 / 2)
                  = C * (2 : ℝ) ^ d * (1 + (d.factorial : ℝ)) *
                      (Real.exp (1 / 2) * Real.exp ((k : ℝ) ^ 2 / 2)) := by ring
              _ = C * (2 : ℝ) ^ d * (1 + (d.factorial : ℝ)) *
                    Real.exp ((1 + (k : ℝ) ^ 2) / 2) := by rw [hexp]

@[simp]
theorem gaussian_apply (x : ℝ) : gaussian x = Complex.exp (-(x : ℂ) ^ 2) :=
  rfl

theorem gaussian_ne_zero : gaussian ≠ 0 := by
  intro h
  have h0 := congrArg (fun f : ExpSchwartzReal ↦ f 0) h
  simp at h0

instance : Nontrivial ExpSchwartzReal :=
  ⟨⟨gaussian, 0, gaussian_ne_zero⟩⟩

end ExpSchwartzReal

end ExpSchwartzReal

/-! ### 3. Isotypic component `SE(G)(ω)` on a modulated LCA group `G` -/

section ExpSchwartzIsotypic

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

/-- The `ω`-isotypic component `SE(G)(ω)` of exponentially decaying smooth functions on a modulated
LCA group `(G, M)` with respect to a character `ω ∈ Ĝ¹`, consisting of functions
`g ↦ (ω ((M.splitEquiv g).1) : ℂ)⁻¹ * f (M.logNorm g)` with `f ∈ ExpSchwartzReal`.
Here the inverse `ω⁻¹` ensures that `φ(g) · ξ(g)` is `G¹`-invariant whenever `ξ|_{G¹} = ω`. -/
structure ExpSchwartzIsotypic (M : Modulated G) (ω : PontryaginDual M.unitSubgroup) where
  /-- The radial logarithmic profile `f ∈ SE(ℝ)`. -/
  profile : ExpSchwartzReal

namespace ExpSchwartzIsotypic

variable {M : Modulated G} {ω : PontryaginDual M.unitSubgroup}

/-- Evaluation of `φ ∈ SE(G)(ω)` as a function `G → ℂ`:
`φ(u · τ(t)) = ω(u)⁻¹ · f(log t)`. -/
def evalFun (φ : ExpSchwartzIsotypic M ω) (g : G) : ℂ :=
  ((ω (M.splitEquiv g).1)⁻¹ : Circle) * φ.profile (M.logNorm g)

instance : CoeFun (ExpSchwartzIsotypic M ω) (fun _ ↦ G → ℂ) :=
  ⟨evalFun⟩

@[ext]
theorem ext {φ ψ : ExpSchwartzIsotypic M ω} (h : φ.profile = ψ.profile) : φ = ψ := by
  cases φ; cases ψ; congr

theorem apply_eq (φ : ExpSchwartzIsotypic M ω) (g : G) :
    φ g = ((ω (M.splitEquiv g).1)⁻¹ : Circle) * φ.profile (M.logNorm g) :=
  rfl

theorem apply_mul_unit (φ : ExpSchwartzIsotypic M ω) (u : M.unitSubgroup) (g : G) :
    φ ((u : G) * g) = ((ω u)⁻¹ : Circle) * φ g := by
  have hu : M.modNorm u = 1 := u.2
  have hlog : M.logNorm ((u : G) * g) = M.logNorm g := by
    rw [M.logNorm_mul, M.logNorm_unitSubgroup, zero_add]
  have hfst : (M.splitEquiv ((u : G) * g)).1 = u * (M.splitEquiv g).1 := by
    apply Subtype.ext
    simp [map_mul, hu]
  rw [apply_eq, apply_eq, hlog, hfst, map_mul, mul_inv, Circle.coe_mul, mul_assoc]

theorem apply_sectionHom_exp (φ : ExpSchwartzIsotypic M ω) (u : M.unitSubgroup) (x : ℝ) :
    φ ((u : G) * M.sectionHom (posRealExp x)) = ((ω u)⁻¹ : Circle) * φ.profile x := by
  have hu : M.modNorm u = 1 := u.2
  have hfst : (M.splitEquiv ((u : G) * M.sectionHom (posRealExp x))).1 = u := by
    apply Subtype.ext
    simp [hu, M.modNorm_sectionHom]
  have hlog : M.logNorm ((u : G) * M.sectionHom (posRealExp x)) = x := by
    rw [M.logNorm_mul, M.logNorm_unitSubgroup, zero_add,
      M.logNorm_sectionHom, posRealLog_posRealExp]
  rw [apply_eq, hfst, hlog]

theorem continuous (φ : ExpSchwartzIsotypic M ω) : Continuous (φ : G → ℂ) := by
  have h1 : Continuous fun g : G ↦ (((ω (M.splitEquiv g).1)⁻¹ : Circle) : ℂ) :=
    continuous_subtype_val.comp
      ((ω.continuous.comp (continuous_fst.comp M.splitEquiv.continuous)).inv)
  have h2 : Continuous fun g : G ↦ φ.profile (M.logNorm g) :=
    φ.profile.continuous.comp M.continuous_logNorm
  exact h1.mul h2

instance : Zero (ExpSchwartzIsotypic M ω) := ⟨⟨0⟩⟩

instance : Add (ExpSchwartzIsotypic M ω) := ⟨fun φ ψ ↦ ⟨φ.profile + ψ.profile⟩⟩

instance : Neg (ExpSchwartzIsotypic M ω) := ⟨fun φ ↦ ⟨-φ.profile⟩⟩

instance : Sub (ExpSchwartzIsotypic M ω) := ⟨fun φ ψ ↦ ⟨φ.profile - ψ.profile⟩⟩

instance : SMul ℂ (ExpSchwartzIsotypic M ω) := ⟨fun c φ ↦ ⟨c • φ.profile⟩⟩

instance : AddCommGroup (ExpSchwartzIsotypic M ω) where
  add_assoc a b c := ExpSchwartzIsotypic.ext (add_assoc a.profile b.profile c.profile)
  zero_add a := ExpSchwartzIsotypic.ext (zero_add a.profile)
  add_zero a := ExpSchwartzIsotypic.ext (add_zero a.profile)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ExpSchwartzIsotypic.ext (neg_add_cancel a.profile)
  add_comm a b := ExpSchwartzIsotypic.ext (add_comm a.profile b.profile)
  sub_eq_add_neg a b := ExpSchwartzIsotypic.ext (sub_eq_add_neg a.profile b.profile)

instance : Module ℂ (ExpSchwartzIsotypic M ω) where
  one_smul a := ExpSchwartzIsotypic.ext (one_smul ℂ a.profile)
  mul_smul c d a := ExpSchwartzIsotypic.ext (mul_smul c d a.profile)
  smul_zero c := ExpSchwartzIsotypic.ext (smul_zero c)
  smul_add c a b := ExpSchwartzIsotypic.ext (smul_add c a.profile b.profile)
  add_smul c d a := ExpSchwartzIsotypic.ext (add_smul c d a.profile)
  zero_smul a := ExpSchwartzIsotypic.ext (zero_smul ℂ a.profile)

instance : TopologicalSpace (ExpSchwartzIsotypic M ω) :=
  TopologicalSpace.induced ExpSchwartzIsotypic.profile inferInstance

/-- Canonical topological linear isomorphism `SE(G)(ω) ≃L[ℂ] SE(ℝ)`. -/
def profileEquiv : ExpSchwartzIsotypic M ω ≃L[ℂ] ExpSchwartzReal where
  toFun := ExpSchwartzIsotypic.profile
  invFun := ExpSchwartzIsotypic.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance : IsTopologicalAddGroup (ExpSchwartzIsotypic M ω) :=
  profileEquiv.toHomeomorph.isInducing.isTopologicalAddGroup
    (f := profileEquiv.toLinearEquiv.toAddMonoidHom)

instance : ContinuousSMul ℂ (ExpSchwartzIsotypic M ω) where
  continuous_smul := by
    rw [continuous_induced_rng]
    exact continuous_smul.comp
      (continuous_fst.prodMk
        ((continuous_induced_dom (f := ExpSchwartzIsotypic.profile (M := M) (ω := ω))).comp
          continuous_snd))

/-- Left translation by `γ ∈ G` acts on `SE(G)(ω)` as multiplication by `ω(γ_1)⁻¹` and radial
translation by `log |γ|_G`. -/
def translateBy (γ : G) (φ : ExpSchwartzIsotypic M ω) : ExpSchwartzIsotypic M ω :=
  ⟨(((ω (M.splitEquiv γ).1)⁻¹ : Circle) : ℂ) •
    ExpSchwartzReal.translate (M.logNorm γ) φ.profile⟩

@[simp]
theorem translateBy_profile (γ : G) (φ : ExpSchwartzIsotypic M ω) :
    (translateBy γ φ).profile =
      (((ω (M.splitEquiv γ).1)⁻¹ : Circle) : ℂ) •
        ExpSchwartzReal.translate (M.logNorm γ) φ.profile :=
  rfl

theorem translateBy_apply (γ : G) (φ : ExpSchwartzIsotypic M ω) (g : G) :
    translateBy γ φ g = φ (g * γ) := by
  rw [apply_eq, apply_eq, translateBy]
  simp only [ExpSchwartzReal.smul_apply, ExpSchwartzReal.translate_apply, M.logNorm_mul,
    map_mul, Prod.fst_mul, mul_inv, Circle.coe_mul]
  ring

/-- Translation by `γ` as a continuous linear operator on `SE(G)(ω)`. -/
def translateByCLM (γ : G) :
    ExpSchwartzIsotypic M ω →L[ℂ] ExpSchwartzIsotypic M ω :=
  profileEquiv.symm.toContinuousLinearMap.comp <|
    ((((ω (M.splitEquiv γ).1)⁻¹ : Circle) : ℂ) •
      ExpSchwartzReal.translateCLM (M.logNorm γ)).comp
      profileEquiv.toContinuousLinearMap

@[simp]
theorem translateByCLM_apply (γ : G) (φ : ExpSchwartzIsotypic M ω) :
    translateByCLM γ φ = translateBy γ φ :=
  rfl

/-- **Exact Haar integral reduction for moment functionals on `SE(G)(ω)`** (equation (4.6.1.14)):
for any `φ ∈ SE(G)(ω)`, any character `ξ ∈ Ĝ` with `ξ|_{G¹} = ω`, and any `m : ℕ`,
`g ↦ φ(g) * ξ(g) * (log |g|_G)^m` is integrable on `(G, μ)` and
`∫_G φ(g) ξ(g) (log |g|_G)^m dμ(g) = μ₁(G¹) * ∫_ℝ φ.profile(x) exp(i x₀(ξ) x) x^m dx`. -/
theorem integrable_mul_char_mul_logNorm_pow [MeasurableSpace G] [BorelSpace G]
    (μ₁ : Measure M.unitSubgroup) [IsFiniteMeasure μ₁]
    (φ : ExpSchwartzIsotypic M ω) {ξ : PontryaginDual G} (hξ : M.restrictUnit ξ = ω) (m : ℕ) :
    Integrable (fun g : G ↦ φ g * (ξ g : ℂ) * (M.logNorm g : ℂ) ^ m)
      (M.splitHaarMeasure μ₁) := by
  have : BorelSpace ℝ≥0ˣ := borelSpace_posReal
  have : SecondCountableTopology M.unitSubgroup :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have : SecondCountableTopology ℝ≥0ˣ := posRealExpEquiv.toHomeomorph.symm.secondCountableTopology
  have : BorelSpace (M.unitSubgroup × ℝ≥0ˣ) := inferInstance
  have hmeas : MeasurableEmbedding (M.splitEquiv.symm : M.unitSubgroup × ℝ≥0ˣ → G) :=
    M.splitEquiv.symm.toHomeomorph.measurableEmbedding
  rw [Modulated.splitHaarMeasure_def, hmeas.integrable_map_iff]
  have hfun : (fun p : M.unitSubgroup × ℝ≥0ˣ ↦
      φ (M.splitEquiv.symm p) * (ξ (M.splitEquiv.symm p) : ℂ) *
        (M.logNorm (M.splitEquiv.symm p) : ℂ) ^ m) =
      fun p ↦ (1 : ℂ) * (φ.profile (posRealLog p.2) *
        Complex.exp (Complex.I * (M.charLogFreq ξ : ℂ) * (posRealLog p.2 : ℂ)) *
        (posRealLog p.2 : ℂ) ^ m) := by
    ext ⟨u, t⟩
    simp only [Modulated.splitEquiv_symm_apply, one_mul]
    have ht_eq : t = posRealExp (posRealLog t) := (posRealExp_posRealLog t).symm
    have hphi : φ ((u : G) * M.sectionHom t) = ((ω u)⁻¹ : Circle) * φ.profile (posRealLog t) := by
      conv_lhs => rw [ht_eq]
      exact φ.apply_sectionHom_exp u (posRealLog t)
    have hxi : (ξ ((u : G) * M.sectionHom t) : ℂ) =
        (ω u : ℂ) * Complex.exp (Complex.I * (M.charLogFreq ξ : ℂ) * (posRealLog t : ℂ)) := by
      rw [map_mul, Circle.coe_mul]
      have hu : ξ u = ω u := by
        rw [← hξ]; rfl
      have hsec : (ξ (M.sectionHom t) : ℂ) =
          Complex.exp (Complex.I * (M.charLogFreq ξ : ℂ) * (posRealLog t : ℂ)) := by
        rw [M.apply_sectionHom_eq ξ t, Circle.coe_exp]
        congr 1; push_cast; ring
      rw [hu, hsec]
    have hlog : M.logNorm ((u : G) * M.sectionHom t) = posRealLog t := by
      rw [M.logNorm_mul, M.logNorm_unitSubgroup, zero_add, M.logNorm_sectionHom]
    have hinv : (((ω u)⁻¹ : Circle) : ℂ) * (ω u : ℂ) = 1 := by
      rw [← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
    rw [hphi, hxi, hlog]
    calc
      (((ω u)⁻¹ : Circle) : ℂ) * φ.profile (posRealLog t) *
          ((ω u : ℂ) * Complex.exp (Complex.I * (M.charLogFreq ξ : ℂ) * (posRealLog t : ℂ))) *
          (posRealLog t : ℂ) ^ m
          = ((((ω u)⁻¹ : Circle) : ℂ) * (ω u : ℂ)) *
              (φ.profile (posRealLog t) *
                Complex.exp (Complex.I * (M.charLogFreq ξ : ℂ) * (posRealLog t : ℂ)) *
                (posRealLog t : ℂ) ^ m) := by ring
      _ = φ.profile (posRealLog t) *
            Complex.exp (Complex.I * (M.charLogFreq ξ : ℂ) * (posRealLog t : ℂ)) *
            (posRealLog t : ℂ) ^ m := by rw [hinv, one_mul]
  change Integrable (fun p : M.unitSubgroup × ℝ≥0ˣ ↦
      φ (M.splitEquiv.symm p) * (ξ (M.splitEquiv.symm p) : ℂ) *
        (M.logNorm (M.splitEquiv.symm p) : ℂ) ^ m) (μ₁.prod posRealMultHaar)
  rw [hfun]
  have hint_t : Integrable (fun t : ℝ≥0ˣ ↦
      φ.profile (posRealLog t) *
        Complex.exp (Complex.I * (M.charLogFreq ξ : ℂ) * (posRealLog t : ℂ)) *
        (posRealLog t : ℂ) ^ m) posRealMultHaar := by
    rw [integrable_posRealMultHaar_iff]
    simpa only [posRealLog_posRealExp] using
      φ.profile.integrable_mul_exp_mul_pow (M.charLogFreq ξ) m
  exact (integrable_const (1 : ℂ)).mul_prod hint_t

theorem integral_mul_char_mul_logNorm_pow [MeasurableSpace G] [BorelSpace G]
    (μ₁ : Measure M.unitSubgroup) [IsFiniteMeasure μ₁]
    (φ : ExpSchwartzIsotypic M ω) {ξ : PontryaginDual G} (hξ : M.restrictUnit ξ = ω) (m : ℕ) :
    ∫ g : G, φ g * (ξ g : ℂ) * (M.logNorm g : ℂ) ^ m ∂(M.splitHaarMeasure μ₁) =
      (μ₁.real Set.univ : ℂ) *
        ExpSchwartzReal.momentCLM (M.charLogFreq ξ) m φ.profile := by
  have hint := integrable_mul_char_mul_logNorm_pow μ₁ φ hξ m
  rw [M.integral_splitHaarMeasure μ₁ hint]
  have hinner : ∀ u : M.unitSubgroup,
      (∫ x : ℝ, φ ((u : G) * M.sectionHom (posRealExp x)) *
          (ξ ((u : G) * M.sectionHom (posRealExp x)) : ℂ) *
          (M.logNorm ((u : G) * M.sectionHom (posRealExp x)) : ℂ) ^ m) =
        ExpSchwartzReal.momentCLM (M.charLogFreq ξ) m φ.profile := fun u ↦ by
    rw [ExpSchwartzReal.momentCLM_apply]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hphi := φ.apply_sectionHom_exp u x
    have hlog : M.logNorm ((u : G) * M.sectionHom (posRealExp x)) = x := by
      rw [M.logNorm_mul, M.logNorm_unitSubgroup, zero_add,
        M.logNorm_sectionHom, posRealLog_posRealExp]
    have hxi : (ξ ((u : G) * M.sectionHom (posRealExp x)) : ℂ) =
        (ω u : ℂ) * Complex.exp (Complex.I * (M.charLogFreq ξ : ℂ) * (x : ℂ)) := by
      rw [map_mul, Circle.coe_mul]
      have hu : ξ u = ω u := by rw [← hξ]; rfl
      have hsec : (ξ (M.sectionHom (posRealExp x)) : ℂ) =
          Complex.exp (Complex.I * (M.charLogFreq ξ : ℂ) * (x : ℂ)) := by
        rw [M.apply_sectionHom_eq ξ (posRealExp x), posRealLog_posRealExp, Circle.coe_exp]
        congr 1; push_cast; ring
      rw [hu, hsec]
    have hinv : (((ω u)⁻¹ : Circle) : ℂ) * (ω u : ℂ) = 1 := by
      rw [← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
    change φ ((u : G) * M.sectionHom (posRealExp x)) *
        (ξ ((u : G) * M.sectionHom (posRealExp x)) : ℂ) *
        (M.logNorm ((u : G) * M.sectionHom (posRealExp x)) : ℂ) ^ m = _
    rw [hphi, hxi, hlog]
    calc
      (((ω u)⁻¹ : Circle) : ℂ) * φ.profile x *
          ((ω u : ℂ) * Complex.exp (Complex.I * (M.charLogFreq ξ : ℂ) * (x : ℂ))) * (x : ℂ) ^ m
          = ((((ω u)⁻¹ : Circle) : ℂ) * (ω u : ℂ)) *
              (φ.profile x * Complex.exp (Complex.I * (M.charLogFreq ξ : ℂ) * (x : ℂ)) *
                (x : ℂ) ^ m) := by ring
      _ = φ.profile x * Complex.exp (Complex.I * (M.charLogFreq ξ : ℂ) * (x : ℂ)) *
            (x : ℂ) ^ m := by rw [hinv, one_mul]
  simp_rw [hinner]
  rw [integral_const, Complex.real_smul]

/-- The continuous moment functional `D_{ξ, m} : SE(G)(χ|_{G¹}) →L[ℂ] ℂ` from Theorem 4.6.1.5
(equation (4.6.1.14)):
`D_{ξ, m}(φ) = ∫_G φ(g) ξ(g) (log |g|_G)^m dμ(g)`. -/
def momentFunctional [MeasurableSpace G]
    (μ₁ : Measure M.unitSubgroup)
    (ξ : PontryaginDual G) (m : ℕ) :
    StrongDual ℂ (ExpSchwartzIsotypic M (M.restrictUnit ξ)) :=
  ((μ₁.real Set.univ : ℂ) • ExpSchwartzReal.momentCLM (M.charLogFreq ξ) m).comp
    profileEquiv.toContinuousLinearMap

theorem momentFunctional_apply [MeasurableSpace G] [BorelSpace G]
    (μ₁ : Measure M.unitSubgroup) [IsFiniteMeasure μ₁]
    (ξ : PontryaginDual G) (m : ℕ)
    (φ : ExpSchwartzIsotypic M (M.restrictUnit ξ)) :
    momentFunctional μ₁ ξ m φ =
      ∫ g : G, φ g * (ξ g : ℂ) * (M.logNorm g : ℂ) ^ m ∂(M.splitHaarMeasure μ₁) := by
  rw [integral_mul_char_mul_logNorm_pow μ₁ φ rfl m]
  rfl

end ExpSchwartzIsotypic

end ExpSchwartzIsotypic

end ModulatedGroup
