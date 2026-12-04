/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.ArakelovHeight.FaltingsArakelovPair
public import PaperLib.NumberTheory.ShimuraVariety.BhkryThetaLift.BorcherdsGreenPair
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Kudla Zeta-Regularized Archimedean Heights and Laurent Constant Terms

This module develops the Mellin–Gamma analytic continuation, Laurent expansion at `s = 0`,
Borcherds vertical cutoff splitting, and Gillet–Soulé star-product compatibility of Kudla's
archimedean height zeta function, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Mellin–Gamma analytic continuation (`kudlaArchZeta`, `kudlaArchZetaCont`,
   `kudlaArchZetaFirst`)**: Proves integrability of `y ↦ E₁(α y) y^{s - 1}` on `(0, ∞)` for
   `α > 0, s > 0`, exact Mellin evaluation `Z_∞(s, α) = Γ(s + 1) / (s² α^s)` via integration by
   parts, multiplicative `α`-scaling, exact special values at `s = 1, 2`, and exact Borcherds
   vertical cutoff decomposition linking `kudlaArchZeta (4π m) s` to `borcherdsVerticalLimit`.
2. **Laurent expansion at `s = 0` and Euler–Mascheroni identification (`kudlaArchZetaConstTerm`)**:
   Proves the simple-pole residue `1` and exact Laurent constant term `-γ - log α` of
   `kudlaArchZetaFirst α s`, the double-pole expansion of `kudlaArchZetaCont α s`, and the
   unconditional Euler–Mascheroni identity `kudlaLogConst = -Real.eulerMascheroniConstant`.
3. **Kudla–Arakelov Green kernels, divisor zeta pairings, and Gillet–Soulé star products
   (`kudlaZetaGreenKernel`, `kudlaZetaDivPairing`)**: Proves the pointwise comparison between
   `kudlaArakelovGreenKernel` and `kudlaZetaGreenKernel`, regularized diagonal limits, residue
   `deg(D₁) deg(D₂)` and exact Laurent constant term `(kudlaZetaGreenKernel X v).divPairing D₁ D₂`
   for disjoint divisors, `v`-scaling invariance for degree-`0` divisors, Gillet–Soulé
   `starPairing` compatibility, `FiniteBranchedCover` pullback scaling, and `ArakelovPairing`
   compatibility.

## References

* S. S. Kudla, *Central derivatives of Eisenstein series and height pairings*, Ann. of Math. (2)
  **146** (1997), no. 3, 545–646.
* R. E. Borcherds, *Automorphic forms with singularities on Grassmannians*, Invent. Math. **132**
  (1998), no. 3, 491–562.
* J. H. Bruinier and T. Yang, *Faltings heights of CM cycles and derivatives of L-functions*,
  Invent. Math. **177** (2009), no. 3, 631–681.
* H. Gillet and C. Soulé, *Arithmetic intersection theory*, Publ. Math. IHÉS **72** (1990),
  93–174.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.

## Tags

Kudla Green function, zeta regularization, Mellin transform, Euler-Mascheroni constant,
Arakelov Green kernel, Gillet-Soule star product
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open PaperLib.NumberTheory.ShimuraVariety.ArakelovHeight
open PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight
open PaperLib.NumberTheory.ShimuraVariety.BhkryThetaLift
open scoped BigOperators Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.KudlaZetaRegularize

/-! ### 1. Mellin–Gamma Analytic Continuation and Borcherds Cutoff Splitting -/

section MellinAnalyticContinuation

/-- Kudla's archimedean height zeta integral `Z_∞(s, α) = ∫₀^∞ E₁(α y) y^{s - 1} dy`. -/
@[expose]
def kudlaArchZeta (α s : ℝ) : ℝ :=
  ∫ y in Set.Ioi (0 : ℝ), kudlaExpIntegral (α * y) * y ^ (s - 1)

/-- Defining formula for `kudlaArchZeta`. -/
theorem kudlaArchZeta_def (α s : ℝ) :
    kudlaArchZeta α s = ∫ y in Set.Ioi (0 : ℝ), kudlaExpIntegral (α * y) * y ^ (s - 1) :=
  rfl

/-- Meromorphic analytic continuation `Γ(s + 1) / (s² α^s)` of Kudla's archimedean height zeta
function `Z_∞(s, α)`. -/
@[expose]
def kudlaArchZetaCont (α s : ℝ) : ℝ :=
  Real.Gamma (s + 1) / (s ^ 2 * α ^ s)

/-- Defining formula for `kudlaArchZetaCont`. -/
theorem kudlaArchZetaCont_def (α s : ℝ) :
    kudlaArchZetaCont α s = Real.Gamma (s + 1) / (s ^ 2 * α ^ s) :=
  rfl

/-- First-order Kudla height zeta `Z_∞^{(1)}(s, α) = s Z_∞(s, α) = Γ(s + 1) / (s α^s)`, having a
simple pole of residue `1` and Laurent constant term `-γ - log α` at `s = 0`. -/
@[expose]
def kudlaArchZetaFirst (α s : ℝ) : ℝ :=
  Real.Gamma (s + 1) / (s * α ^ s)

/-- Defining formula for `kudlaArchZetaFirst`. -/
theorem kudlaArchZetaFirst_def (α s : ℝ) :
    kudlaArchZetaFirst α s = Real.Gamma (s + 1) / (s * α ^ s) :=
  rfl

/-- Exact Laurent constant term `-γ - log α` of `kudlaArchZetaFirst α s` at `s = 0`. -/
@[expose]
def kudlaArchZetaConstTerm (α : ℝ) : ℝ :=
  -Real.eulerMascheroniConstant - Real.log α

/-- Defining formula for `kudlaArchZetaConstTerm`. -/
theorem kudlaArchZetaConstTerm_def (α : ℝ) :
    kudlaArchZetaConstTerm α = -Real.eulerMascheroniConstant - Real.log α :=
  rfl

/-- Identification of `kudlaExpIntegral` and `expIntegralOne` on `(0, ∞)`. -/
theorem kudlaExpIntegral_eq_expIntegralOne {u : ℝ} (hu : 0 < u) :
    kudlaExpIntegral u = expIntegralOne u := by
  rw [kudlaExpIntegral_eq_integral_Ioi hu, expIntegralOne_eq_integral_Ioi hu]

/-- Algebraic relation `s * kudlaArchZetaCont α s = kudlaArchZetaFirst α s` for `s ≠ 0`. -/
theorem mul_kudlaArchZetaCont_eq_first (α : ℝ) {s : ℝ} (hs : s ≠ 0) :
    s * kudlaArchZetaCont α s = kudlaArchZetaFirst α s := by
  rw [kudlaArchZetaCont_def, kudlaArchZetaFirst_def]
  field_simp [hs]

/-- Multiplicative `α`-scaling of `kudlaArchZetaCont`: `Z_∞(s, c α) = c^{-s} Z_∞(s, α)`. -/
theorem kudlaArchZetaCont_mul {c α : ℝ} (hc : 0 < c) (hα : 0 < α) (s : ℝ) :
    kudlaArchZetaCont (c * α) s = c ^ (-s) * kudlaArchZetaCont α s := by
  rw [kudlaArchZetaCont_def, kudlaArchZetaCont_def, Real.mul_rpow hc.le hα.le, Real.rpow_neg hc.le]
  have hcs : c ^ s ≠ 0 := (Real.rpow_pos_of_pos hc s).ne'
  field_simp [hcs]

/-- Multiplicative `α`-scaling of `kudlaArchZetaFirst`. -/
theorem kudlaArchZetaFirst_mul {c α : ℝ} (hc : 0 < c) (hα : 0 < α) (s : ℝ) :
    kudlaArchZetaFirst (c * α) s = c ^ (-s) * kudlaArchZetaFirst α s := by
  rw [kudlaArchZetaFirst_def, kudlaArchZetaFirst_def, Real.mul_rpow hc.le hα.le,
    Real.rpow_neg hc.le]
  have hcs : c ^ s ≠ 0 := (Real.rpow_pos_of_pos hc s).ne'
  field_simp [hcs]

/-- Logarithmic shift law for `kudlaArchZetaConstTerm (c * α)`. -/
theorem kudlaArchZetaConstTerm_mul {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    kudlaArchZetaConstTerm (c * α) = kudlaArchZetaConstTerm α - Real.log c := by
  rw [kudlaArchZetaConstTerm_def, kudlaArchZetaConstTerm_def, Real.log_mul hc.ne' hα.ne']
  ring

/-- Value of `kudlaArchZetaConstTerm` at `α = 1`: `-γ`. -/
@[simp]
theorem kudlaArchZetaConstTerm_one :
    kudlaArchZetaConstTerm 1 = -Real.eulerMascheroniConstant := by
  rw [kudlaArchZetaConstTerm_def, Real.log_one, sub_zero]

/-- Special value `kudlaArchZetaCont α 1 = 1 / α`. -/
theorem kudlaArchZetaCont_one (α : ℝ) : kudlaArchZetaCont α 1 = 1 / α := by
  rw [kudlaArchZetaCont_def, show (1 : ℝ) + 1 = (1 : ℕ) + 1 by norm_num,
    Real.Gamma_nat_eq_factorial 1, Nat.factorial_one, Nat.cast_one, one_pow, one_mul, Real.rpow_one]

/-- Special value `kudlaArchZetaCont α 2 = 1 / (2 * α ^ 2)`. -/
theorem kudlaArchZetaCont_two (α : ℝ) : kudlaArchZetaCont α 2 = 1 / (2 * α ^ 2) := by
  rw [kudlaArchZetaCont_def, show (2 : ℝ) + 1 = (2 : ℕ) + 1 by norm_num,
    Real.Gamma_nat_eq_factorial 2, Nat.factorial_two, Nat.cast_ofNat, Real.rpow_two]
  ring

private theorem neg_log_le_rpow_neg_half {y s : ℝ} (hy : 0 < y) (hs : 0 < s) :
    -Real.log y ≤ (2 / s) * y ^ (-(s / 2)) := by
  have hpow : 0 < y ^ (-(s / 2)) := Real.rpow_pos_of_pos hy _
  have hlog_le : Real.log (y ^ (-(s / 2))) ≤ y ^ (-(s / 2)) :=
    (Real.log_le_sub_one_of_pos hpow).trans (by linarith)
  rw [Real.log_rpow hy] at hlog_le
  have h1 : (s / 2) * (-Real.log y) ≤ y ^ (-(s / 2)) := by linarith
  have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / s)
  have hcancel : (2 / s) * ((s / 2) * -Real.log y) = -Real.log y := by
    field_simp [hs.ne']
  linarith

private theorem hasDerivAt_kudlaExpIntegral_mul {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ kudlaExpIntegral (α * t)) (-Real.exp (-(α * y)) / y) y := by
  have h1 := (hasDerivAt_kudlaExpIntegral (mul_pos hα hy)).comp y ((hasDerivAt_id y).const_mul α)
  refine h1.congr_deriv ?_
  have hy' : y ≠ 0 := hy.ne'
  have hα' : α ≠ 0 := hα.ne'
  simp only [mul_one]
  field_simp [hα', hy']

private theorem continuousOn_kudlaExpIntegral_mul {α : ℝ} (hα : 0 < α) :
    ContinuousOn (fun y : ℝ ↦ kudlaExpIntegral (α * y)) (Set.Ioi 0) := fun _ hy ↦
  (hasDerivAt_kudlaExpIntegral_mul hα hy).continuousAt.continuousWithinAt

private theorem integrableOn_rpow_mul_exp_neg_mul {α s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    IntegrableOn (fun y : ℝ ↦ y ^ (s - 1) * Real.exp (-(α * y))) (Set.Ioi 0) := by
  have hind : Integrable
      (Set.indicator (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ Real.exp (-x) * x ^ (s - 1))) volume :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioi).mpr
      (Real.GammaIntegral_convergent hs)
  have hcomp_ind : Integrable
      (fun y : ℝ ↦ Set.indicator (Set.Ioi (0 : ℝ))
        (fun x : ℝ ↦ Real.exp (-x) * x ^ (s - 1)) (α * y)) volume :=
    hind.comp_mul_left' hα.ne'
  have hcomp :
      IntegrableOn (fun y : ℝ ↦ Real.exp (-(α * y)) * (α * y) ^ (s - 1)) (Set.Ioi 0) := by
    rw [← MeasureTheory.integrable_indicator_iff measurableSet_Ioi]
    refine hcomp_ind.congr (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : 0 < y
    · have hαy : 0 < α * y := mul_pos hα hy
      simp [Set.indicator_of_mem, hy, hαy]
    · have hαy : ¬ 0 < α * y := fun h ↦ hy (pos_of_mul_pos_right h hα.le)
      simp [Set.indicator_of_notMem, hy, hαy]
  have hsc :
      IntegrableOn (fun y : ℝ ↦ α ^ (1 - s) * (Real.exp (-(α * y)) * (α * y) ^ (s - 1)))
        (Set.Ioi 0) := hcomp.const_mul (α ^ (1 - s))
  refine hsc.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
  dsimp only
  have hy_pos : 0 < y := hy
  rw [Real.mul_rpow hα.le hy_pos.le]
  have hpow : α ^ (1 - s) * α ^ (s - 1) = 1 := by
    rw [← Real.rpow_add hα, show (1 - s) + (s - 1) = 0 by ring, Real.rpow_zero]
  calc
    α ^ (1 - s) * (Real.exp (-(α * y)) * (α ^ (s - 1) * y ^ (s - 1))) =
        (α ^ (1 - s) * α ^ (s - 1)) * (y ^ (s - 1) * Real.exp (-(α * y))) := by ring
    _ = y ^ (s - 1) * Real.exp (-(α * y)) := by rw [hpow, one_mul]

/-- Integrability of the Kudla Mellin integrand `y ↦ E₁(α y) y^{s - 1}` on `(0, ∞)` for all
`α > 0` and `s > 0`. -/
theorem integrableOn_kudlaArchZeta {α s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    IntegrableOn (fun y : ℝ ↦ kudlaExpIntegral (α * y) * y ^ (s - 1)) (Set.Ioi 0) := by
  have hcont : ContinuousOn (fun y : ℝ ↦ kudlaExpIntegral (α * y) * y ^ (s - 1)) (Set.Ioi 0) :=
    (continuousOn_kudlaExpIntegral_mul hα).mul
      (continuousOn_id.rpow_const fun y hy ↦ Or.inl (ne_of_gt hy))
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union]
  constructor
  · set C : ℝ := |kudlaLogConst| + |Real.log α| + α
    have hdom_int :
        IntegrableOn (fun y : ℝ ↦ C * y ^ (s - 1) + (2 / s) * y ^ (s / 2 - 1)) (Set.Ioc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      have h1 : IntervalIntegrable (fun y : ℝ ↦ y ^ (s - 1)) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have h2 : IntervalIntegrable (fun y : ℝ ↦ y ^ (s / 2 - 1)) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      exact (h1.const_mul C).add (h2.const_mul (2 / s))
    refine hdom_int.mono'
      ((hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hy0 : 0 < y := hy.1
    have hy1 : y ≤ 1 := hy.2
    have hE_pos : 0 < kudlaExpIntegral (α * y) := kudlaExpIntegral_pos (mul_pos hα hy0)
    have hE_eq := kudlaExpIntegral_eq_sub_log_add_regular (mul_pos hα hy0)
    have hrem := (kudlaLogRemainder_bounds (mul_pos hα hy0).le).2
    have hlog_mul : Real.log (α * y) = Real.log α + Real.log y := Real.log_mul hα.ne' hy0.ne'
    have hneg_log : -Real.log y ≤ (2 / s) * y ^ (-(s / 2)) := neg_log_le_rpow_neg_half hy0 hs
    have hE_le : kudlaExpIntegral (α * y) ≤ C + (2 / s) * y ^ (-(s / 2)) := by
      have hc1 : kudlaLogConst ≤ |kudlaLogConst| := le_abs_self _
      have hc2 : -Real.log α ≤ |Real.log α| := neg_le_abs _
      have hαy : α * y ≤ α := by nlinarith
      linarith
    rw [Real.norm_of_nonneg (mul_nonneg hE_pos.le (Real.rpow_pos_of_pos hy0 _).le)]
    have hmul := mul_le_mul_of_nonneg_right hE_le (Real.rpow_pos_of_pos hy0 (s - 1)).le
    have hrpow_combine : y ^ (-(s / 2)) * y ^ (s - 1) = y ^ (s / 2 - 1) := by
      rw [← Real.rpow_add hy0]
      congr 1
      ring
    linarith [show (C + 2 / s * y ^ (-(s / 2))) * y ^ (s - 1) =
        C * y ^ (s - 1) + 2 / s * y ^ (s / 2 - 1) by rw [add_mul, mul_assoc, hrpow_combine]]
  · have hdom0 :
        IntegrableOn (fun y : ℝ ↦ α⁻¹ * (y ^ (s - 1) * Real.exp (-(α * y)))) (Set.Ioi 0) :=
      (integrableOn_rpow_mul_exp_neg_mul hα hs).const_mul α⁻¹
    have hdom_int :
        IntegrableOn (fun y : ℝ ↦ α⁻¹ * (y ^ (s - 1) * Real.exp (-(α * y)))) (Set.Ioi 1) :=
      hdom0.mono_set (Set.Ioi_subset_Ioi zero_le_one)
    refine hdom_int.mono'
      ((hcont.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy1 : (1 : ℝ) < y := hy
    have hy0 : 0 < y := zero_lt_one.trans hy1
    have hE_pos : 0 < kudlaExpIntegral (α * y) := kudlaExpIntegral_pos (mul_pos hα hy0)
    have hE_le : kudlaExpIntegral (α * y) ≤ Real.exp (-(α * y)) / α := by
      have h1 := kudlaExpIntegral_le_exp_div (mul_pos hα hy0)
      have h2 : Real.exp (-(α * y)) / (α * y) ≤ Real.exp (-(α * y)) / α :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le hα (by nlinarith)
      exact h1.trans h2
    rw [Real.norm_of_nonneg (mul_nonneg hE_pos.le (Real.rpow_pos_of_pos hy0 _).le)]
    have hmul := mul_le_mul_of_nonneg_right hE_le (Real.rpow_pos_of_pos hy0 (s - 1)).le
    linarith [show Real.exp (-(α * y)) / α * y ^ (s - 1) =
        α⁻¹ * (y ^ (s - 1) * Real.exp (-(α * y))) by ring]

private theorem tendsto_setIntegral_Ioi_nhdsGT_zero {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioi 0)) :
    Tendsto (fun ε : ℝ ↦ ∫ y in Set.Ioi ε, f y) (𝓝[>] 0) (𝓝 (∫ y in Set.Ioi 0, f y)) := by
  have hint_uIcc : IntegrableOn f (Set.uIcc 0 1) volume := by
    rw [Set.uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioc]
    exact hf.mono_set Set.Ioc_subset_Ioi_self
  have hcont : ContinuousOn (fun ε : ℝ ↦ ∫ y in (0 : ℝ)..ε, f y) (Set.Icc 0 1) := by
    simpa [Set.uIcc_of_le zero_le_one] using
      intervalIntegral.continuousOn_primitive_interval hint_uIcc
  have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc 0 1] 0 :=
    nhdsWithin_le_iff.mpr <|
      mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun x hx ↦ ⟨hx.1.le, hx.2.le⟩
  have ht0 : Tendsto (fun ε : ℝ ↦ ∫ y in (0 : ℝ)..ε, f y) (𝓝[>] 0) (𝓝 0) := by
    have hsub : Tendsto (fun ε : ℝ ↦ ∫ y in (0 : ℝ)..ε, f y) (𝓝[Set.Icc 0 1] 0) (𝓝 0) := by
      have hc := hcont 0 ⟨le_rfl, zero_le_one⟩
      rw [ContinuousWithinAt, intervalIntegral.integral_same] at hc
      exact hc
    exact hsub.mono_left hmono
  have heq :
      (fun ε : ℝ ↦ (∫ y in Set.Ioi 0, f y) - ∫ y in (0 : ℝ)..ε, f y) =ᶠ[𝓝[>] 0]
        fun ε : ℝ ↦ ∫ y in Set.Ioi ε, f y := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_pos : 0 < ε := hε
    have hsplit :
        (∫ y in Set.Ioi 0, f y) = (∫ y in Set.Ioc 0 ε, f y) + ∫ y in Set.Ioi ε, f y := by
      rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hf.mono_set Set.Ioc_subset_Ioi_self) (hf.mono_set (Set.Ioi_subset_Ioi hε_pos.le)),
        Set.Ioc_union_Ioi_eq_Ioi hε_pos.le]
    rw [intervalIntegral.integral_of_le hε_pos.le]
    linarith
  have ht_sub :
      Tendsto (fun ε : ℝ ↦ (∫ y in Set.Ioi 0, f y) - ∫ y in (0 : ℝ)..ε, f y) (𝓝[>] 0)
        (𝓝 (∫ y in Set.Ioi 0, f y)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub ht0
  exact ht_sub.congr' heq

private theorem tendsto_rpow_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun ε : ℝ ↦ ε ^ p) (𝓝[>] 0) (𝓝 0) := by
  have hcont : ContinuousAt (fun ε : ℝ ↦ ε ^ p) 0 :=
    (Real.continuous_rpow_const hp.le).continuousAt
  simpa [Real.zero_rpow hp.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- **Exact Mellin–Gamma Evaluation of Kudla's Archimedean Height Zeta Function**
(Kudla 1997; Bruinier–Yang 2009): for all `α > 0` and `s > 0`,
`∫₀^∞ E₁(α y) y^{s - 1} dy = Γ(s + 1) / (s² α^s)`. -/
theorem kudlaArchZeta_eq_cont {α s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    kudlaArchZeta α s = kudlaArchZetaCont α s := by
  let F : ℝ → ℝ := fun y ↦ kudlaExpIntegral (α * y) * (y ^ s / s)
  let f : ℝ → ℝ := fun y ↦ kudlaExpIntegral (α * y) * y ^ (s - 1)
  let g : ℝ → ℝ := fun y ↦ y ^ (s - 1) * Real.exp (-(α * y))
  have hf_int : IntegrableOn f (Set.Ioi 0) := integrableOn_kudlaArchZeta hα hs
  have hg_int : IntegrableOn g (Set.Ioi 0) := integrableOn_rpow_mul_exp_neg_mul hα hs
  have hF_deriv : ∀ y : ℝ, 0 < y → HasDerivAt F (f y - (1 / s) * g y) y := fun y hy ↦ by
    have hd1 := hasDerivAt_kudlaExpIntegral_mul hα hy
    have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ s / s) (y ^ (s - 1)) y := by
      have hpow := (Real.hasDerivAt_rpow_const (Or.inl hy.ne' : y ≠ 0 ∨ 1 ≤ s)).div_const s
      refine hpow.congr_deriv ?_
      field_simp [hs.ne']
    refine (hd1.mul hd2).congr_deriv ?_
    have hpow_div : y ^ s / y = y ^ (s - 1) := by
      rw [Real.rpow_sub_one hy.ne' s, div_eq_mul_inv]
    dsimp [f, g]
    calc
      -Real.exp (-(α * y)) / y * (y ^ s / s) + kudlaExpIntegral (α * y) * y ^ (s - 1) =
          kudlaExpIntegral (α * y) * y ^ (s - 1) - (1 / s) * ((y ^ s / y) * Real.exp (-(α * y))) :=
        by ring
      _ = kudlaExpIntegral (α * y) * y ^ (s - 1) - (1 / s) * (y ^ (s - 1) * Real.exp (-(α * y))) :=
        by rw [hpow_div]
  have hF_atTop : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero' (f := F)
      (g := fun y : ℝ ↦ (α * s)⁻¹ * (y ^ (s - 1) * Real.exp (-α * y))) ?_ ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      exact mul_nonneg (kudlaExpIntegral_pos (mul_pos hα hy)).le
        (div_nonneg (Real.rpow_pos_of_pos hy s).le hs.le)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      have hE_le := kudlaExpIntegral_le_exp_div (mul_pos hα hy)
      have hmul := mul_le_mul_of_nonneg_right hE_le
        (div_nonneg (Real.rpow_pos_of_pos hy s).le hs.le)
      have hpow_div : y ^ s / y = y ^ (s - 1) := by
        rw [Real.rpow_sub_one hy.ne' s, div_eq_mul_inv]
      have hrew :
          Real.exp (-(α * y)) / (α * y) * (y ^ s / s) =
            (α * s)⁻¹ * (y ^ (s - 1) * Real.exp (-α * y)) := by
        rw [show -(α * y) = -α * y by ring]
        calc
          Real.exp (-α * y) / (α * y) * (y ^ s / s) =
              (α * s)⁻¹ * ((y ^ s / y) * Real.exp (-α * y)) := by ring
          _ = (α * s)⁻¹ * (y ^ (s - 1) * Real.exp (-α * y)) := by rw [hpow_div]
      linarith
    · simpa only [mul_zero] using
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s - 1) α hα).const_mul (α * s)⁻¹
  have hIoi_eq : ∀ ε : ℝ, 0 < ε →
      (∫ y in Set.Ioi ε, f y) - (1 / s) * (∫ y in Set.Ioi ε, g y) = -F ε := by
    intro ε hε
    have hf_eps : IntegrableOn f (Set.Ioi ε) := hf_int.mono_set (Set.Ioi_subset_Ioi hε.le)
    have hg_eps : IntegrableOn g (Set.Ioi ε) := hg_int.mono_set (Set.Ioi_subset_Ioi hε.le)
    have hftc : ∀ᶠ Y : ℝ in atTop,
        F Y - F ε = (∫ y in ε..Y, f y) - (1 / s) * (∫ y in ε..Y, g y) := by
      filter_upwards [eventually_ge_atTop ε] with Y hY
      have hf_iv : IntervalIntegrable f volume ε Y := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hY]
        exact hf_eps.mono_set Set.Ioc_subset_Ioi_self
      have hg_iv : IntervalIntegrable g volume ε Y := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hY]
        exact hg_eps.mono_set Set.Ioc_subset_Ioi_self
      have hder : ∀ y ∈ Set.uIcc ε Y, HasDerivAt F (f y - (1 / s) * g y) y := fun y hy ↦ by
        rw [Set.uIcc_of_le hY] at hy
        exact hF_deriv y (lt_of_lt_of_le hε hy.1)
      have hint :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hf_iv.sub (hg_iv.const_mul _))
      rw [intervalIntegral.integral_sub hf_iv (hg_iv.const_mul _),
        intervalIntegral.integral_const_mul] at hint
      exact hint.symm
    have ht_lhs :
        Tendsto (fun Y : ℝ ↦ (∫ y in ε..Y, f y) - (1 / s) * (∫ y in ε..Y, g y)) atTop
          (𝓝 ((∫ y in Set.Ioi ε, f y) - (1 / s) * (∫ y in Set.Ioi ε, g y))) :=
      (intervalIntegral_tendsto_integral_Ioi ε hf_eps tendsto_id).sub
        ((intervalIntegral_tendsto_integral_Ioi ε hg_eps tendsto_id).const_mul (1 / s))
    have ht_rhs : Tendsto (fun Y : ℝ ↦ F Y - F ε) atTop (𝓝 (-F ε)) := by
      simpa only [zero_sub] using hF_atTop.sub tendsto_const_nhds
    exact tendsto_nhds_unique ht_lhs (ht_rhs.congr' hftc)
  have hF_zero : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    set C : ℝ := |kudlaLogConst| + |Real.log α| + α
    refine squeeze_zero' (f := F)
      (g := fun ε : ℝ ↦ (C / s) * ε ^ s + (2 / s ^ 2) * ε ^ (s / 2)) ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_nonneg (kudlaExpIntegral_pos (mul_pos hα hε)).le
        (div_nonneg (Real.rpow_pos_of_pos hε s).le hs.le)
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      have hε0 : 0 < ε := hε.1
      have hε1 : ε < 1 := hε.2
      have hE_eq := kudlaExpIntegral_eq_sub_log_add_regular (mul_pos hα hε0)
      have hrem := (kudlaLogRemainder_bounds (mul_pos hα hε0).le).2
      have hlog_mul : Real.log (α * ε) = Real.log α + Real.log ε := Real.log_mul hα.ne' hε0.ne'
      have hneg_log : -Real.log ε ≤ (2 / s) * ε ^ (-(s / 2)) := neg_log_le_rpow_neg_half hε0 hs
      have hE_le : kudlaExpIntegral (α * ε) ≤ C + (2 / s) * ε ^ (-(s / 2)) := by
        have hc1 : kudlaLogConst ≤ |kudlaLogConst| := le_abs_self _
        have hc2 : -Real.log α ≤ |Real.log α| := neg_le_abs _
        have hαε : α * ε ≤ α := by nlinarith
        linarith
      have hmul := mul_le_mul_of_nonneg_right hE_le
        (div_nonneg (Real.rpow_pos_of_pos hε0 s).le hs.le)
      have hrpow_combine : ε ^ (-(s / 2)) * ε ^ s = ε ^ (s / 2) := by
        rw [← Real.rpow_add hε0]
        congr 1
        ring
      have hrew :
          (C + 2 / s * ε ^ (-(s / 2))) * (ε ^ s / s) =
            (C / s) * ε ^ s + (2 / s ^ 2) * ε ^ (s / 2) := by
        calc
          (C + 2 / s * ε ^ (-(s / 2))) * (ε ^ s / s) =
              (C / s) * ε ^ s + (2 / s ^ 2) * (ε ^ (-(s / 2)) * ε ^ s) := by ring
          _ = (C / s) * ε ^ s + (2 / s ^ 2) * ε ^ (s / 2) := by rw [hrpow_combine]
      linarith
    · simpa only [mul_zero, add_zero] using
        ((tendsto_rpow_nhdsGT_zero hs).const_mul (C / s)).add
          ((tendsto_rpow_nhdsGT_zero (half_pos hs)).const_mul (2 / s ^ 2))
  have ht_lhs0 :
      Tendsto (fun ε : ℝ ↦ (∫ y in Set.Ioi ε, f y) - (1 / s) * (∫ y in Set.Ioi ε, g y)) (𝓝[>] 0)
        (𝓝 ((∫ y in Set.Ioi 0, f y) - (1 / s) * (∫ y in Set.Ioi 0, g y))) :=
    (tendsto_setIntegral_Ioi_nhdsGT_zero hf_int).sub
      ((tendsto_setIntegral_Ioi_nhdsGT_zero hg_int).const_mul (1 / s))
  have ht_rhs0 : Tendsto (fun ε : ℝ ↦ -F ε) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_zero] using hF_zero.neg
  have heq_sub : (∫ y in Set.Ioi 0, f y) - (1 / s) * (∫ y in Set.Ioi 0, g y) = 0 :=
    tendsto_nhds_unique ht_lhs0 (ht_rhs0.congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hIoi_eq ε hε).symm))
  have hzeta_eq : kudlaArchZeta α s = (1 / s) * ∫ y in Set.Ioi 0, g y := by
    rw [kudlaArchZeta_def]; linarith
  rw [hzeta_eq]
  have hgam : (∫ y in Set.Ioi 0, g y) = (1 / α) ^ s * Real.Gamma s :=
    Real.integral_rpow_mul_exp_neg_mul_Ioi hs hα
  rw [hgam, kudlaArchZetaCont_def, Real.Gamma_add_one hs.ne',
    show (1 / α) ^ s = (α ^ s)⁻¹ by rw [one_div, Real.inv_rpow hα.le]]
  have hαs : α ^ s ≠ 0 := (Real.rpow_pos_of_pos hα s).ne'
  field_simp [hs.ne', hαs]

/-- **Borcherds Vertical Cutoff Decomposition** (Borcherds 1998; Bruinier–Yang 2009): for any
mode `m ≥ 1`, cutoff `y₀ > 0`, and `s > 0`, Kudla's height zeta splits into the short-range
cutoff integral on `(0, y₀]` plus the Borcherds regularized vertical pairing on `(y₀, ∞)`. -/
theorem kudlaArchZeta_eq_cutoff_add_borcherdsVerticalLimit {m : ℕ} (hm : 1 ≤ m) {y₀ s : ℝ}
    (hy₀ : 0 < y₀) (hs : 0 < s) :
    kudlaArchZeta (4 * Real.pi * (m : ℝ)) s =
      (∫ y in Set.Ioc (0 : ℝ) y₀,
          kudlaExpIntegral (4 * Real.pi * (m : ℝ) * y) * y ^ (s - 1)) +
        (borcherdsVerticalLimit (fun _ ↦ 1) m (s + 1) y₀).re := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hα : 0 < 4 * Real.pi * (m : ℝ) := mul_pos (mul_pos (by norm_num) Real.pi_pos) hm_pos
  have hint : IntegrableOn (fun y : ℝ ↦ kudlaExpIntegral (4 * Real.pi * (m : ℝ) * y) * y ^ (s - 1))
      (Set.Ioi 0) := integrableOn_kudlaArchZeta hα hs
  rw [kudlaArchZeta_def, ← Set.Ioc_union_Ioi_eq_Ioi hy₀.le,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hy₀.le))]
  congr 1
  have hborch :
      (borcherdsVerticalLimit (fun _ ↦ 1) m (s + 1) y₀).re =
        ∫ y in Set.Ioi y₀, archimedeanGreenTerm m y * y ^ (s + 1 - 2) := by
    change (∫ y in Set.Ioi y₀, (1 : ℂ) *
        ((archimedeanGreenTerm m y * y ^ (s + 1 - 2) : ℝ) : ℂ)).re = _
    simp_rw [one_mul]
    rw [integral_complex_ofReal, Complex.ofReal_re]
  rw [hborch]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  have hy_pos : 0 < y := lt_trans hy₀ hy
  rw [archimedeanGreenTerm_eq, ← kudlaExpIntegral_eq_expIntegralOne (mul_pos hα hy_pos),
    show s + 1 - 2 = s - 1 by ring]

end MellinAnalyticContinuation

/-! ### 2. Laurent Expansion at `s = 0` and Euler–Mascheroni Identification -/

section LaurentExpansion

private theorem hasDerivAt_gamma_mul_rpow_neg {α : ℝ} (hα : 0 < α) :
    HasDerivAt (fun s : ℝ ↦ Real.Gamma (s + 1) * α ^ (-s)) (kudlaArchZetaConstTerm α) 0 := by
  have hG01 : HasDerivAt Real.Gamma (-Real.eulerMascheroniConstant) ((0 : ℝ) + 1) := by
    simpa only [zero_add] using Real.hasDerivAt_Gamma_one
  have hd1 : HasDerivAt (fun s : ℝ ↦ Real.Gamma (s + 1)) (-Real.eulerMascheroniConstant) 0 :=
    hG01.comp_add_const 0 1
  have hd2 : HasDerivAt (fun s : ℝ ↦ α ^ (-s)) (-Real.log α) 0 := by
    have h := (hasDerivAt_neg (0 : ℝ)).const_rpow hα
    refine h.congr_deriv ?_
    simp
  have hmul := hd1.mul hd2
  refine hmul.congr_deriv ?_
  rw [kudlaArchZetaConstTerm_def, zero_add, Real.Gamma_one, neg_zero, Real.rpow_zero]
  ring

/-- **Simple-pole residue at `s = 0`**: `s * Z_∞^{(1)}(s, α) → 1` as `s → 0` (`s ≠ 0`). -/
theorem tendsto_mul_kudlaArchZetaFirst {α : ℝ} (hα : 0 < α) :
    Tendsto (fun s : ℝ ↦ s * kudlaArchZetaFirst α s) (𝓝[≠] 0) (𝓝 1) := by
  have hcont : ContinuousAt (fun s : ℝ ↦ Real.Gamma (s + 1) * α ^ (-s)) 0 :=
    (hasDerivAt_gamma_mul_rpow_neg hα).continuousAt
  have ht : Tendsto (fun s : ℝ ↦ Real.Gamma (s + 1) * α ^ (-s)) (𝓝[≠] 0) (𝓝 1) := by
    simpa [zero_add, Real.Gamma_one, Real.rpow_zero] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ≠ 0 := hs
  rw [kudlaArchZetaFirst_def, Real.rpow_neg hα.le]
  have hαs : α ^ s ≠ 0 := (Real.rpow_pos_of_pos hα s).ne'
  field_simp [hs', hαs]

/-- **Exact Laurent constant term at `s = 0`** of `Z_∞^{(1)}(s, α)`:
`lim_{s → 0} (Z_∞^{(1)}(s, α) - 1 / s) = -γ - log α = kudlaArchZetaConstTerm α`. -/
theorem tendsto_kudlaArchZetaFirst_sub_pole {α : ℝ} (hα : 0 < α) :
    Tendsto (fun s : ℝ ↦ kudlaArchZetaFirst α s - 1 / s) (𝓝[≠] 0)
      (𝓝 (kudlaArchZetaConstTerm α)) := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_gamma_mul_rpow_neg hα)
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ≠ 0 := hs
  simp only [slope_def_field, sub_zero, zero_add, Real.Gamma_one, neg_zero, Real.rpow_zero, mul_one]
  rw [kudlaArchZetaFirst_def, Real.rpow_neg hα.le]
  have hαs : α ^ s ≠ 0 := (Real.rpow_pos_of_pos hα s).ne'
  field_simp [hs', hαs]

/-- **Double-pole leading term at `s = 0`** of `Z_∞(s, α)`: `s² Z_∞(s, α) → 1`. -/
theorem tendsto_sq_mul_kudlaArchZetaCont {α : ℝ} (hα : 0 < α) :
    Tendsto (fun s : ℝ ↦ s ^ 2 * kudlaArchZetaCont α s) (𝓝[≠] 0) (𝓝 1) := by
  refine (tendsto_mul_kudlaArchZetaFirst hα).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [← mul_kudlaArchZetaCont_eq_first α hs]
  ring

/-- **Simple-pole residue of `Z_∞(s, α) - 1 / s²` at `s = 0`**:
`s * (Z_∞(s, α) - 1 / s²) → kudlaArchZetaConstTerm α = -γ - log α`. -/
theorem tendsto_mul_kudlaArchZetaCont_sub_double_pole {α : ℝ} (hα : 0 < α) :
    Tendsto (fun s : ℝ ↦ s * (kudlaArchZetaCont α s - 1 / s ^ 2)) (𝓝[≠] 0)
      (𝓝 (kudlaArchZetaConstTerm α)) := by
  refine (tendsto_kudlaArchZetaFirst_sub_pole hα).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ≠ 0 := hs
  rw [← mul_kudlaArchZetaCont_eq_first α hs']
  field_simp [hs']

private theorem integral_neg_log_mul_rpow_Ioc {s : ℝ} (hs : 0 < s) :
    ∫ y in Set.Ioc (0 : ℝ) 1, (-Real.log y) * y ^ (s - 1) = 1 / s ^ 2 := by
  let G : ℝ → ℝ := fun y ↦ y ^ s * (1 / s ^ 2 - Real.log y / s)
  let h : ℝ → ℝ := fun y ↦ (-Real.log y) * y ^ (s - 1)
  have hh_int : IntegrableOn h (Set.Ioc 0 1) := by
    have hcont : ContinuousOn h (Set.Ioc 0 1) :=
      (Real.continuousOn_log.mono fun y (hy : y ∈ Set.Ioc (0 : ℝ) 1) ↦ ne_of_gt hy.1).neg.mul
        (continuousOn_id.rpow_const fun y hy ↦ Or.inl (ne_of_gt hy.1))
    have hdom : IntegrableOn (fun y : ℝ ↦ (2 / s) * y ^ (s / 2 - 1)) (Set.Ioc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul (2 / s)
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hy0 : 0 < y := hy.1
    have hlog_nn : 0 ≤ -Real.log y := neg_nonneg.mpr (Real.log_nonpos hy0.le hy.2)
    rw [Real.norm_of_nonneg (mul_nonneg hlog_nn (Real.rpow_pos_of_pos hy0 _).le)]
    have hmul := mul_le_mul_of_nonneg_right (neg_log_le_rpow_neg_half hy0 hs)
      (Real.rpow_pos_of_pos hy0 (s - 1)).le
    have hrpow_combine : y ^ (-(s / 2)) * y ^ (s - 1) = y ^ (s / 2 - 1) := by
      rw [← Real.rpow_add hy0]; congr 1; ring
    linarith [show 2 / s * y ^ (-(s / 2)) * y ^ (s - 1) = 2 / s * y ^ (s / 2 - 1) by
      rw [mul_assoc, hrpow_combine]]
  have hG_deriv : ∀ y : ℝ, 0 < y → HasDerivAt G (h y) y := fun y hy ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ s) (s * y ^ (s - 1)) y :=
      Real.hasDerivAt_rpow_const (Or.inl hy.ne')
    have hd2 : HasDerivAt (fun t : ℝ ↦ 1 / s ^ 2 - Real.log t / s) (-(y⁻¹ / s)) y :=
      ((Real.hasDerivAt_log hy.ne').div_const s).const_sub (1 / s ^ 2)
    refine (hd1.mul hd2).congr_deriv ?_
    have hpow : y ^ s * y⁻¹ = y ^ (s - 1) := by
      rw [← div_eq_mul_inv, ← Real.rpow_sub_one hy.ne' s]
    dsimp [h]
    calc
      s * y ^ (s - 1) * (1 / s ^ 2 - Real.log y / s) + y ^ s * -(y⁻¹ / s) =
          (-Real.log y) * y ^ (s - 1) + (1 / s) * (y ^ (s - 1) - y ^ s * y⁻¹) := by
        field_simp [hs.ne']; ring
      _ = (-Real.log y) * y ^ (s - 1) := by rw [hpow, sub_self, mul_zero, add_zero]
  have hG_zero : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' (f := G)
      (g := fun ε : ℝ ↦ (1 / s ^ 2) * ε ^ s + (2 / s ^ 2) * ε ^ (s / 2)) ?_ ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      have hlog_nn : 0 ≤ -Real.log ε := neg_nonneg.mpr (Real.log_nonpos hε.1.le hε.2.le)
      have hrew : 1 / s ^ 2 - Real.log ε / s = 1 / s ^ 2 + (-Real.log ε) / s := by ring
      refine mul_nonneg (Real.rpow_pos_of_pos hε.1 s).le ?_
      rw [hrew]
      exact add_nonneg (by positivity) (div_nonneg hlog_nn hs.le)
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      have hnl := neg_log_le_rpow_neg_half hε.1 hs
      have hpow_pos : 0 < ε ^ s := Real.rpow_pos_of_pos hε.1 s
      have hrpow_combine : ε ^ s * ε ^ (-(s / 2)) = ε ^ (s / 2) := by
        rw [← Real.rpow_add hε.1]; congr 1; ring
      have hsub : 1 / s ^ 2 - Real.log ε / s ≤ 1 / s ^ 2 + (2 / s ^ 2) * ε ^ (-(s / 2)) := by
        have hd := div_le_div_of_nonneg_right hnl hs.le
        have hrew1 : 1 / s ^ 2 - Real.log ε / s = 1 / s ^ 2 + (-Real.log ε) / s := by ring
        have hrew2 : 2 / s * ε ^ (-(s / 2)) / s = 2 / s ^ 2 * ε ^ (-(s / 2)) := by ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsub hpow_pos.le
      calc
        G ε = ε ^ s * (1 / s ^ 2 - Real.log ε / s) := rfl
        _ ≤ ε ^ s * (1 / s ^ 2 + 2 / s ^ 2 * ε ^ (-(s / 2))) := hmul
        _ = 1 / s ^ 2 * ε ^ s + 2 / s ^ 2 * (ε ^ s * ε ^ (-(s / 2))) := by ring
        _ = 1 / s ^ 2 * ε ^ s + 2 / s ^ 2 * ε ^ (s / 2) := by rw [hrpow_combine]
    · simpa only [mul_zero, add_zero] using
        ((tendsto_rpow_nhdsGT_zero hs).const_mul (1 / s ^ 2)).add
          ((tendsto_rpow_nhdsGT_zero (half_pos hs)).const_mul (2 / s ^ 2))
  have hint_01 : IntervalIntegrable h volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hh_int
  have hint_uIcc : IntegrableOn h (Set.uIcc 0 1) volume := by
    rw [Set.uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioc]
    exact hh_int
  have hcont : ContinuousOn (fun ε : ℝ ↦ ∫ y in (0 : ℝ)..ε, h y) (Set.Icc 0 1) := by
    simpa [Set.uIcc_of_le zero_le_one] using
      intervalIntegral.continuousOn_primitive_interval hint_uIcc
  have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc 0 1] 0 :=
    nhdsWithin_le_iff.mpr <|
      mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun x hx ↦ ⟨hx.1.le, hx.2.le⟩
  have ht_eps : Tendsto (fun ε : ℝ ↦ ∫ y in ε..1, h y) (𝓝[>] 0) (𝓝 (∫ y in (0 : ℝ)..1, h y)) := by
    have ht0 : Tendsto (fun ε : ℝ ↦ ∫ y in (0 : ℝ)..ε, h y) (𝓝[>] 0) (𝓝 0) := by
      have hsub : Tendsto (fun ε : ℝ ↦ ∫ y in (0 : ℝ)..ε, h y) (𝓝[Set.Icc 0 1] 0) (𝓝 0) := by
        have hc := hcont 0 ⟨le_rfl, zero_le_one⟩
        rw [ContinuousWithinAt, intervalIntegral.integral_same] at hc
        exact hc
      exact hsub.mono_left hmono
    have ht_sub :
        Tendsto (fun ε : ℝ ↦ (∫ y in (0 : ℝ)..1, h y) - ∫ y in (0 : ℝ)..ε, h y) (𝓝[>] 0)
          (𝓝 (∫ y in (0 : ℝ)..1, h y)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub ht0
    refine ht_sub.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have h0ε : IntervalIntegrable h volume 0 ε :=
      hint_01.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hε.1.le hε.2.le))
    have hε1 : IntervalIntegrable h volume ε 1 :=
      hint_01.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hε.1.le hε.2.le))
    have hadd := intervalIntegral.integral_add_adjacent_intervals h0ε hε1
    linarith
  have ht_ftc : Tendsto (fun ε : ℝ ↦ ∫ y in ε..1, h y) (𝓝[>] 0) (𝓝 (1 / s ^ 2)) := by
    have htG : Tendsto (fun ε : ℝ ↦ G 1 - G ε) (𝓝[>] 0) (𝓝 (1 / s ^ 2)) := by
      have hG1 : G 1 = 1 / s ^ 2 := by simp [G]
      rw [← hG1]
      simpa only [sub_zero] using tendsto_const_nhds.sub hG_zero
    refine htG.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hε1 : IntervalIntegrable h volume ε 1 :=
      hint_01.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hε.1.le hε.2.le))
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy ↦ by
      rw [Set.uIcc_of_le hε.2.le] at hy
      exact hG_deriv y (lt_of_lt_of_le hε.1 hy.1)) hε1).symm
  rw [← intervalIntegral.integral_of_le zero_le_one]
  exact tendsto_nhds_unique ht_eps ht_ftc

/-- **Euler–Mascheroni Identification of the Kudla Logarithmic Constant**:
`kudlaLogConst = -Real.eulerMascheroniConstant`, proved unconditionally by comparing the
cutoff Laurent expansion of `Z_∞(s, 1)` at `s → 0⁺` with `Γ'(1) = -γ`. -/
theorem kudlaLogConst_eq_neg_eulerMascheroniConstant :
    kudlaLogConst = -Real.eulerMascheroniConstant := by
  have ht_gamma :
      Tendsto (fun s : ℝ ↦ s * kudlaArchZeta 1 s - 1 / s) (𝓝[>] 0)
        (𝓝 (-Real.eulerMascheroniConstant)) := by
    have h1 := (tendsto_kudlaArchZetaFirst_sub_pole zero_lt_one).mono_left
      (nhdsWithin_mono (0 : ℝ) (show Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun s hs ↦ ne_of_gt hs))
    rw [kudlaArchZetaConstTerm_one] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs_pos : 0 < s := hs
    rw [kudlaArchZeta_eq_cont zero_lt_one hs_pos, mul_kudlaArchZetaCont_eq_first 1 hs_pos.ne']
  have ht_kudla :
      Tendsto (fun s : ℝ ↦ s * kudlaArchZeta 1 s - 1 / s) (𝓝[>] 0) (𝓝 kudlaLogConst) := by
    let err : ℝ → ℝ := fun s ↦
      (∫ y in Set.Ioc (0 : ℝ) 1, kudlaLogRemainder y * y ^ (s - 1)) +
        ∫ y in Set.Ioi (1 : ℝ), kudlaExpIntegral y * y ^ (s - 1)
    have herr_bound : ∀ s : ℝ, 0 < s → s ≤ 1 → 0 ≤ err s ∧ err s ≤ 2 := by
      intro s hs hs1
      have hrem_int :
          IntegrableOn (fun y : ℝ ↦ kudlaLogRemainder y * y ^ (s - 1)) (Set.Ioc 0 1) := by
        have hcont : ContinuousOn (fun y : ℝ ↦ kudlaLogRemainder y * y ^ (s - 1)) (Set.Ioc 0 1) :=
          continuous_kudlaLogRemainder.continuousOn.mul
            (continuousOn_id.rpow_const fun y hy ↦ Or.inl (ne_of_gt hy.1))
        refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
          (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        have hrb := kudlaLogRemainder_bounds hy.1.le
        have hnn : 0 ≤ kudlaLogRemainder y * y ^ (s - 1) :=
          mul_nonneg hrb.1 (Real.rpow_pos_of_pos hy.1 _).le
        rw [Real.norm_of_nonneg hnn]
        have hmul := mul_le_mul_of_nonneg_right hrb.2 (Real.rpow_pos_of_pos hy.1 (s - 1)).le
        have hy_eq : y * y ^ (s - 1) = y ^ s := by
          rw [← Real.rpow_one_add' hy.1.le (by linarith : 1 + (s - 1) ≠ 0)]
          congr 1; ring
        have hys : y ^ s ≤ 1 := Real.rpow_le_one hy.1.le hy.2 hs.le
        linarith
      have h1_nn : 0 ≤ ∫ y in Set.Ioc (0 : ℝ) 1, kudlaLogRemainder y * y ^ (s - 1) :=
        setIntegral_nonneg measurableSet_Ioc fun y hy ↦
          mul_nonneg (kudlaLogRemainder_bounds hy.1.le).1 (Real.rpow_pos_of_pos hy.1 _).le
      have h1_le : ∫ y in Set.Ioc (0 : ℝ) 1, kudlaLogRemainder y * y ^ (s - 1) ≤ 1 := by
        have hle := setIntegral_mono_on hrem_int
          (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
          fun y hy ↦ by
            have hrb := kudlaLogRemainder_bounds hy.1.le
            have hmul := mul_le_mul_of_nonneg_right hrb.2 (Real.rpow_pos_of_pos hy.1 (s - 1)).le
            have hy_eq : y * y ^ (s - 1) = y ^ s := by
              rw [← Real.rpow_one_add' hy.1.le (by linarith : 1 + (s - 1) ≠ 0)]
              congr 1; ring
            have hys : y ^ s ≤ 1 := Real.rpow_le_one hy.1.le hy.2 hs.le
            linarith
        have hone : (∫ _ in Set.Ioc (0 : ℝ) 1, (1 : ℝ)) = 1 := by simp
        linarith
      have htail_int : IntegrableOn (fun y : ℝ ↦ kudlaExpIntegral y * y ^ (s - 1)) (Set.Ioi 1) := by
        simpa only [one_mul] using
          (integrableOn_kudlaArchZeta zero_lt_one hs).mono_set (Set.Ioi_subset_Ioi zero_le_one)
      have hexp_int : IntegrableOn (fun y : ℝ ↦ Real.exp (-y)) (Set.Ioi 1) :=
        (integrableOn_exp_neg_Ioi 0).mono_set (Set.Ioi_subset_Ioi zero_le_one)
      have h2_nn : 0 ≤ ∫ y in Set.Ioi (1 : ℝ), kudlaExpIntegral y * y ^ (s - 1) :=
        setIntegral_nonneg measurableSet_Ioi fun y hy ↦
          mul_nonneg (kudlaExpIntegral_pos (zero_lt_one.trans hy)).le
            (Real.rpow_pos_of_pos (zero_lt_one.trans hy) _).le
      have h2_le : ∫ y in Set.Ioi (1 : ℝ), kudlaExpIntegral y * y ^ (s - 1) ≤ 1 := by
        have hle1 : ∫ y in Set.Ioi (1 : ℝ), kudlaExpIntegral y * y ^ (s - 1) ≤
            ∫ y in Set.Ioi (1 : ℝ), Real.exp (-y) := by
          refine setIntegral_mono_on htail_int hexp_int measurableSet_Ioi fun y hy ↦ ?_
          have hy1 : (1 : ℝ) < y := hy
          have hy0 : 0 < y := zero_lt_one.trans hy1
          have hE : kudlaExpIntegral y ≤ Real.exp (-y) :=
            (kudlaExpIntegral_le_exp_div hy0).trans (div_le_self (Real.exp_pos _).le hy1.le)
          have hrp : y ^ (s - 1) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hy1.le (by linarith)
          nlinarith [kudlaExpIntegral_pos hy0, Real.exp_pos (-y)]
        have hle2 : ∫ y in Set.Ioi (1 : ℝ), Real.exp (-y) ≤ ∫ y in Set.Ioi (0 : ℝ), Real.exp (-y) :=
          setIntegral_mono_set (integrableOn_exp_neg_Ioi 0)
            (Eventually.of_forall fun y ↦ (Real.exp_pos _).le)
            (Eventually.of_forall fun y hy ↦ zero_lt_one.trans hy)
        rw [integral_exp_neg_Ioi_zero] at hle2
        linarith
      exact ⟨by dsimp [err]; linarith, by dsimp [err]; linarith⟩
    have hsplit_eq : ∀ s : ℝ, 0 < s → s ≤ 1 →
        s * kudlaArchZeta 1 s - 1 / s = kudlaLogConst + s * err s := by
      intro s hs _
      have hint_all : IntegrableOn (fun y : ℝ ↦ kudlaExpIntegral y * y ^ (s - 1)) (Set.Ioi 0) := by
        simpa only [one_mul] using integrableOn_kudlaArchZeta zero_lt_one hs
      have hsplit :
          kudlaArchZeta 1 s =
            (∫ y in Set.Ioc (0 : ℝ) 1, kudlaExpIntegral y * y ^ (s - 1)) +
              ∫ y in Set.Ioi (1 : ℝ), kudlaExpIntegral y * y ^ (s - 1) := by
        rw [kudlaArchZeta_def]
        simp_rw [one_mul]
        rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hint_all.mono_set Set.Ioc_subset_Ioi_self)
          (hint_all.mono_set (Set.Ioi_subset_Ioi zero_le_one)),
          Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
      have hI1 : IntegrableOn (fun y : ℝ ↦ (-Real.log y) * y ^ (s - 1)) (Set.Ioc 0 1) := by
        have hcont : ContinuousOn (fun y : ℝ ↦ (-Real.log y) * y ^ (s - 1)) (Set.Ioc 0 1) :=
          (Real.continuousOn_log.mono fun y (hy : y ∈ Set.Ioc (0 : ℝ) 1) ↦ ne_of_gt hy.1).neg.mul
            (continuousOn_id.rpow_const fun y hy ↦ Or.inl (ne_of_gt hy.1))
        have hdom : IntegrableOn (fun y : ℝ ↦ (2 / s) * y ^ (s / 2 - 1)) (Set.Ioc 0 1) := by
          rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
          exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul (2 / s)
        refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        have hlog_nn : 0 ≤ -Real.log y := neg_nonneg.mpr (Real.log_nonpos hy.1.le hy.2)
        rw [Real.norm_of_nonneg (mul_nonneg hlog_nn (Real.rpow_pos_of_pos hy.1 _).le)]
        have hmul := mul_le_mul_of_nonneg_right (neg_log_le_rpow_neg_half hy.1 hs)
          (Real.rpow_pos_of_pos hy.1 (s - 1)).le
        have hrpow_combine : y ^ (-(s / 2)) * y ^ (s - 1) = y ^ (s / 2 - 1) := by
          rw [← Real.rpow_add hy.1]; congr 1; ring
        linarith [show 2 / s * y ^ (-(s / 2)) * y ^ (s - 1) = 2 / s * y ^ (s / 2 - 1) by
          rw [mul_assoc, hrpow_combine]]
      have hI2 : IntegrableOn (fun y : ℝ ↦ kudlaLogConst * y ^ (s - 1)) (Set.Ioc 0 1) := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul kudlaLogConst
      have hI3 : IntegrableOn (fun y : ℝ ↦ kudlaLogRemainder y * y ^ (s - 1)) (Set.Ioc 0 1) := by
        have hcont : ContinuousOn (fun y : ℝ ↦ kudlaLogRemainder y * y ^ (s - 1)) (Set.Ioc 0 1) :=
          continuous_kudlaLogRemainder.continuousOn.mul
            (continuousOn_id.rpow_const fun y hy ↦ Or.inl (ne_of_gt hy.1))
        refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
          (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        have hrb := kudlaLogRemainder_bounds hy.1.le
        rw [Real.norm_of_nonneg (mul_nonneg hrb.1 (Real.rpow_pos_of_pos hy.1 _).le)]
        have hmul := mul_le_mul_of_nonneg_right hrb.2 (Real.rpow_pos_of_pos hy.1 (s - 1)).le
        have hy_eq : y * y ^ (s - 1) = y ^ s := by
          rw [← Real.rpow_one_add' hy.1.le (by linarith : 1 + (s - 1) ≠ 0)]; congr 1; ring
        have hys : y ^ s ≤ 1 := Real.rpow_le_one hy.1.le hy.2 hs.le
        linarith
      have hI12 :
          IntegrableOn (fun y : ℝ ↦ (-Real.log y) * y ^ (s - 1) + kudlaLogConst * y ^ (s - 1))
            (Set.Ioc 0 1) := hI1.add hI2
      have hIoc_eq :
          (∫ y in Set.Ioc (0 : ℝ) 1, kudlaExpIntegral y * y ^ (s - 1)) =
            1 / s ^ 2 + kudlaLogConst / s +
              ∫ y in Set.Ioc (0 : ℝ) 1, kudlaLogRemainder y * y ^ (s - 1) := by
        have hcongr :
            (∫ y in Set.Ioc (0 : ℝ) 1, kudlaExpIntegral y * y ^ (s - 1)) =
              ∫ y in Set.Ioc (0 : ℝ) 1,
                ((-Real.log y) * y ^ (s - 1) + kudlaLogConst * y ^ (s - 1)) +
                  kudlaLogRemainder y * y ^ (s - 1) :=
          setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ by
            rw [kudlaExpIntegral_eq_sub_log_add_regular hy.1]; ring
        rw [hcongr, integral_add hI12 hI3, integral_add hI1 hI2,
          integral_neg_log_mul_rpow_Ioc hs, integral_const_mul]
        have hrpow_int : (∫ y in Set.Ioc (0 : ℝ) 1, y ^ (s - 1)) = 1 / s := by
          rw [← intervalIntegral.integral_of_le zero_le_one,
            integral_rpow (Or.inl (by linarith : (-1 : ℝ) < s - 1))]
          simp [Real.zero_rpow hs.ne']
        rw [hrpow_int]
        ring
      rw [hsplit, hIoc_eq]
      dsimp [err]
      field_simp [hs.ne']
      ring
    have herr_lim : Tendsto (fun s : ℝ ↦ s * err s) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero' (f := fun s : ℝ ↦ s * err s) (g := fun s : ℝ ↦ 2 * s) ?_ ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
        exact mul_nonneg hs.1.le (herr_bound s hs.1 hs.2.le).1
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
        nlinarith [(herr_bound s hs.1 hs.2.le).2, hs.1]
      · have hid : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) :=
          (tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds
        simpa only [mul_zero] using hid.const_mul (2 : ℝ)
    have ht_add : Tendsto (fun s : ℝ ↦ kudlaLogConst + s * err s) (𝓝[>] 0) (𝓝 kudlaLogConst) := by
      simpa only [add_zero] using tendsto_const_nhds.add herr_lim
    refine ht_add.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    exact (hsplit_eq s hs.1 hs.2.le).symm
  exact tendsto_nhds_unique ht_kudla ht_gamma

/-- Value of `kudlaArchZetaConstTerm 1` equals `kudlaLogConst`. -/
theorem kudlaArchZetaConstTerm_one_eq_kudlaLogConst :
    kudlaArchZetaConstTerm 1 = kudlaLogConst := by
  rw [kudlaArchZetaConstTerm_one, kudlaLogConst_eq_neg_eulerMascheroniConstant]

end LaurentExpansion

/-! ### 3. Kudla Zeta Green Kernels, Divisor Pairings, and Gillet–Soulé Compatibility -/

section GreenKernelsAndStarPairing

/-- Pure zeta-regularized logarithmic Arakelov Green kernel
`K_v^{ζ}(x, y) = -γ - log(2π v d(x, y)²)` associated with Kudla's archimedean height zeta
constant term at scale `v > 0`. -/
@[expose]
def kudlaZetaGreenKernel (X : Type*) [MetricSpace X] (v : ℝ) : ArakelovGreenKernel X where
  singCoeff := 1
  singCoeff_pos := zero_lt_one
  reg (_ _ : X) := kudlaArchZetaConstTerm (2 * Real.pi * v)
  reg_symm (_ _ : X) := rfl
  reg_continuous := continuous_const

/-- Off-diagonal evaluation of `kudlaZetaGreenKernel`:
`(kudlaZetaGreenKernel X v).eval x y = kudlaArchZetaConstTerm (2π v d(x, y)²)`. -/
theorem kudlaZetaGreenKernel_eval_eq {X : Type*} [MetricSpace X] {v : ℝ} (hv : 0 < v)
    {x y : X} (hxy : x ≠ y) :
    (kudlaZetaGreenKernel X v).eval x y =
      kudlaArchZetaConstTerm (2 * Real.pi * v * dist x y ^ 2) := by
  rw [ArakelovGreenKernel.eval_of_ne _ hxy]
  change -2 * 1 * Real.log (dist x y) + kudlaArchZetaConstTerm (2 * Real.pi * v) = _
  have hd : 0 < dist x y := dist_pos.mpr hxy
  have h2pv : 0 < 2 * Real.pi * v := by positivity
  rw [kudlaArchZetaConstTerm_def, kudlaArchZetaConstTerm_def,
    Real.log_mul h2pv.ne' (pow_pos hd 2).ne', Real.log_pow]
  norm_num
  ring

/-- **Pointwise Comparison between Kudla–Arakelov and Zeta Green Kernels**: for `v > 0` and
`x ≠ y`, `(kudlaArakelovGreenKernel X v).eval x y` equals the zeta constant-term kernel plus the
non-negative analytic remainder `kudlaLogRemainder (2π v d(x, y)²)`. -/
theorem kudlaArakelovGreenKernel_eval_eq_zeta_add_rem {X : Type*} [MetricSpace X] {v : ℝ}
    (hv : 0 < v) {x y : X} (hxy : x ≠ y) :
    (kudlaArakelovGreenKernel X v).eval x y =
      (kudlaZetaGreenKernel X v).eval x y + kudlaLogRemainder (2 * Real.pi * v * dist x y ^ 2) := by
  have hd : 0 < dist x y := dist_pos.mpr hxy
  have hu : 0 < 2 * Real.pi * v * dist x y ^ 2 := by positivity
  rw [kudlaArakelovGreenKernel_eval_eq hv hxy, kudlaExpIntegral_eq_sub_log_add_regular hu,
    kudlaLogConst_eq_neg_eulerMascheroniConstant, kudlaZetaGreenKernel_eval_eq hv hxy,
    kudlaArchZetaConstTerm_def]
  ring

/-- Explicit two-sided error bound `0 ≤ g_Kudla(x, y) - g_ζ(x, y) ≤ 2π v d(x, y)²`. -/
theorem kudlaArakelovGreenKernel_eval_sub_zeta_bounds {X : Type*} [MetricSpace X] {v : ℝ}
    (hv : 0 < v) {x y : X} (hxy : x ≠ y) :
    0 ≤ (kudlaArakelovGreenKernel X v).eval x y - (kudlaZetaGreenKernel X v).eval x y ∧
      (kudlaArakelovGreenKernel X v).eval x y - (kudlaZetaGreenKernel X v).eval x y ≤
        2 * Real.pi * v * dist x y ^ 2 := by
  rw [kudlaArakelovGreenKernel_eval_eq_zeta_add_rem hv hxy, add_sub_cancel_left]
  exact kudlaLogRemainder_bounds (by positivity)

/-- Regularized diagonal limit of `kudlaArakelovGreenKernel`:
`lim_{y → x} (g_Kudla(x, y) + 2 log d(x, y)) = kudlaArchZetaConstTerm (2π v) = -γ - log(2π v)`. -/
theorem tendsto_kudlaArakelovGreenKernel_add_two_log_dist {X : Type*} [MetricSpace X] (v : ℝ)
    (x : X) :
    Tendsto (fun y : X ↦ (kudlaArakelovGreenKernel X v).eval x y + 2 * Real.log (dist x y))
      (𝓝[≠] x) (𝓝 (kudlaArchZetaConstTerm (2 * Real.pi * v))) := by
  have ht := (kudlaArakelovGreenKernel X v).tendsto_eval_add_two_mul_singCoeff_log_dist x
  have hreg :
      (kudlaArakelovGreenKernel X v).reg x x = kudlaArchZetaConstTerm (2 * Real.pi * v) := by
    change kudlaLogConst - Real.log (2 * Real.pi * v) +
        kudlaLogRemainder (2 * Real.pi * v * dist x x ^ 2) = _
    rw [dist_self, zero_pow two_ne_zero, mul_zero, kudlaLogConst_eq_neg_eulerMascheroniConstant,
      kudlaArchZetaConstTerm_def]
    have h0 : kudlaLogRemainder 0 = 0 := by
      have hb := kudlaLogRemainder_bounds (le_refl (0 : ℝ))
      linarith
    rw [h0, add_zero]
  have hsing : (kudlaArakelovGreenKernel X v).singCoeff = 1 := rfl
  simpa [hsing, hreg] using ht

/-- Zeta-regularized archimedean divisor pairing at scale `v` and parameter `s`:
`Z_v(D₁, D₂; s) = ∑_{x ≠ y} D₁(x) D₂(y) Z_∞^{(1)}(s, 2π v d(x, y)²)`. -/
@[expose]
def kudlaZetaDivPairing {X : Type*} [MetricSpace X] [DecidableEq X] (v : ℝ) (D₁ D₂ : X →₀ ℤ)
    (s : ℝ) : ℝ :=
  D₁.sum fun x m ↦ D₂.sum fun y n ↦
    if x = y then 0 else (m : ℝ) * (n : ℝ) * kudlaArchZetaFirst (2 * Real.pi * v * dist x y ^ 2) s

/-- Defining formula for `kudlaZetaDivPairing`. -/
theorem kudlaZetaDivPairing_def {X : Type*} [MetricSpace X] [DecidableEq X] (v : ℝ)
    (D₁ D₂ : X →₀ ℤ) (s : ℝ) :
    kudlaZetaDivPairing v D₁ D₂ s =
      D₁.sum fun x m ↦ D₂.sum fun y n ↦
        if x = y then 0
        else (m : ℝ) * (n : ℝ) * kudlaArchZetaFirst (2 * Real.pi * v * dist x y ^ 2) s :=
  rfl

/-- Symmetry of `kudlaZetaDivPairing` in `D₁, D₂`. -/
theorem kudlaZetaDivPairing_comm {X : Type*} [MetricSpace X] [DecidableEq X] (v : ℝ)
    (D₁ D₂ : X →₀ ℤ) (s : ℝ) :
    kudlaZetaDivPairing v D₁ D₂ s = kudlaZetaDivPairing v D₂ D₁ s := by
  rw [kudlaZetaDivPairing_def, kudlaZetaDivPairing_def, Finsupp.sum, Finsupp.sum]
  simp_rw [Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, Ne.symm hxy, ↓reduceIte, dist_comm]; ring

/-- Evaluation of `kudlaZetaDivPairing` on single-point divisors. -/
theorem kudlaZetaDivPairing_single_single {X : Type*} [MetricSpace X] [DecidableEq X] (v : ℝ)
    (x y : X) (m n : ℤ) (s : ℝ) :
    kudlaZetaDivPairing v (Finsupp.single x m) (Finsupp.single y n) s =
      if x = y then 0
      else (m : ℝ) * (n : ℝ) * kudlaArchZetaFirst (2 * Real.pi * v * dist x y ^ 2) s := by
  rw [kudlaZetaDivPairing_def, Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp)]

private theorem divisorDegree_eq_sum {X : Type*} (D : X →₀ ℤ) :
    (divisorDegree D : ℝ) = ∑ x ∈ D.support, (D x : ℝ) := by
  have h : divisorDegree D = ∑ x ∈ D.support, D x := by
    change D.sum (fun _ n ↦ n) = _
    rfl
  rw [h, Int.cast_sum]

private theorem kudlaZetaGreenKernel_divPairing_eq_sum {X : Type*} [MetricSpace X] [DecidableEq X]
    {v : ℝ} (hv : 0 < v) (D₁ D₂ : X →₀ ℤ) :
    (kudlaZetaGreenKernel X v).divPairing D₁ D₂ =
      ∑ x ∈ D₁.support, ∑ y ∈ D₂.support,
        if x = y then 0
        else (D₁ x : ℝ) * (D₂ y : ℝ) *
          kudlaArchZetaConstTerm (2 * Real.pi * v * dist x y ^ 2) := by
  have hbase :
      (kudlaZetaGreenKernel X v).divPairing D₁ D₂ =
        ∑ x ∈ D₁.support, ∑ y ∈ D₂.support,
          (D₁ x : ℝ) * (D₂ y : ℝ) * (kudlaZetaGreenKernel X v).eval x y := by
    induction D₁ using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [ArakelovGreenKernel.divPairing_add_left, ha, hb]
      let S : Finset X := a.support ∪ b.support
      have hSa : ∑ x ∈ a.support, ∑ y ∈ D₂.support,
            (a x : ℝ) * (D₂ y : ℝ) * (kudlaZetaGreenKernel X v).eval x y =
          ∑ x ∈ S, ∑ y ∈ D₂.support,
            (a x : ℝ) * (D₂ y : ℝ) * (kudlaZetaGreenKernel X v).eval x y :=
        Finset.sum_subset Finset.subset_union_left fun x _ hx ↦ by
          simp [Finsupp.notMem_support_iff.mp hx]
      have hSb : ∑ x ∈ b.support, ∑ y ∈ D₂.support,
            (b x : ℝ) * (D₂ y : ℝ) * (kudlaZetaGreenKernel X v).eval x y =
          ∑ x ∈ S, ∑ y ∈ D₂.support,
            (b x : ℝ) * (D₂ y : ℝ) * (kudlaZetaGreenKernel X v).eval x y :=
        Finset.sum_subset Finset.subset_union_right fun x _ hx ↦ by
          simp [Finsupp.notMem_support_iff.mp hx]
      have hSab : ∑ x ∈ (a + b).support, ∑ y ∈ D₂.support,
            ((a + b) x : ℝ) * (D₂ y : ℝ) * (kudlaZetaGreenKernel X v).eval x y =
          ∑ x ∈ S, ∑ y ∈ D₂.support,
            ((a + b) x : ℝ) * (D₂ y : ℝ) * (kudlaZetaGreenKernel X v).eval x y :=
        Finset.sum_subset Finsupp.support_add fun x _ hx ↦ by
          simp [Finsupp.notMem_support_iff.mp hx]
      rw [hSa, hSb, hSab, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [Finsupp.coe_add, Pi.add_apply, Int.cast_add]; ring
    | single x m =>
      induction D₂ using Finsupp.induction_linear with
      | zero => simp
      | add c d hc hd =>
        rw [ArakelovGreenKernel.divPairing_add_right, hc, hd]
        let T : Finset X := c.support ∪ d.support
        have hTc : ∀ x₀,
            ∑ y ∈ c.support,
              ((Finsupp.single x m) x₀ : ℝ) * (c y : ℝ) * (kudlaZetaGreenKernel X v).eval x₀ y =
            ∑ y ∈ T,
              ((Finsupp.single x m) x₀ : ℝ) * (c y : ℝ) * (kudlaZetaGreenKernel X v).eval x₀ y :=
          fun x₀ ↦ Finset.sum_subset Finset.subset_union_left fun y _ hy ↦ by
            simp [Finsupp.notMem_support_iff.mp hy]
        have hTd : ∀ x₀,
            ∑ y ∈ d.support,
              ((Finsupp.single x m) x₀ : ℝ) * (d y : ℝ) * (kudlaZetaGreenKernel X v).eval x₀ y =
            ∑ y ∈ T,
              ((Finsupp.single x m) x₀ : ℝ) * (d y : ℝ) * (kudlaZetaGreenKernel X v).eval x₀ y :=
          fun x₀ ↦ Finset.sum_subset Finset.subset_union_right fun y _ hy ↦ by
            simp [Finsupp.notMem_support_iff.mp hy]
        have hTcd : ∀ x₀,
            ∑ y ∈ (c + d).support,
              ((Finsupp.single x m) x₀ : ℝ) * ((c + d) y : ℝ) *
                (kudlaZetaGreenKernel X v).eval x₀ y =
            ∑ y ∈ T,
              ((Finsupp.single x m) x₀ : ℝ) * ((c + d) y : ℝ) *
                (kudlaZetaGreenKernel X v).eval x₀ y :=
          fun x₀ ↦ Finset.sum_subset Finsupp.support_add fun y _ hy ↦ by
            simp [Finsupp.notMem_support_iff.mp hy]
        simp_rw [hTc, hTd, hTcd]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp only [Finsupp.coe_add, Pi.add_apply, Int.cast_add]; ring
      | single y n =>
        rw [ArakelovGreenKernel.divPairing_single_single]
        by_cases hm : m = 0
        · subst hm; simp
        · by_cases hn : n = 0
          · subst hn; simp
          · simp [hm, hn]
  rw [hbase]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hxy : x = y
  · subst hxy
    simp [ArakelovGreenKernel.eval_self]
  · simp only [hxy, ↓reduceIte, kudlaZetaGreenKernel_eval_eq hv hxy]

private theorem tendsto_finset_sum_real {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Residue Theorem for the Zeta-Regularized Divisor Pairing**: for disjoint divisors `D₁, D₂`
and `v > 0`, `s * Z_v(D₁, D₂; s) → deg(D₁) * deg(D₂)` as `s → 0`. -/
theorem tendsto_mul_kudlaZetaDivPairing {X : Type*} [MetricSpace X] [DecidableEq X] {v : ℝ}
    (hv : 0 < v) {D₁ D₂ : X →₀ ℤ} (hdisj : DisjointSupport D₁ D₂) :
    Tendsto (fun s : ℝ ↦ s * kudlaZetaDivPairing v D₁ D₂ s) (𝓝[≠] 0)
      (𝓝 ((divisorDegree D₁ : ℝ) * (divisorDegree D₂ : ℝ))) := by
  have hsum_deg :
      (divisorDegree D₁ : ℝ) * (divisorDegree D₂ : ℝ) =
        ∑ x ∈ D₁.support, ∑ y ∈ D₂.support, (D₁ x : ℝ) * (D₂ y : ℝ) * 1 := by
    rw [divisorDegree_eq_sum, divisorDegree_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hsum_deg]
  have ht :
      Tendsto (fun s : ℝ ↦ ∑ x ∈ D₁.support, ∑ y ∈ D₂.support,
          (D₁ x : ℝ) * (D₂ y : ℝ) *
            (s * kudlaArchZetaFirst (2 * Real.pi * v * dist x y ^ 2) s))
        (𝓝[≠] 0)
        (𝓝 (∑ x ∈ D₁.support, ∑ y ∈ D₂.support, (D₁ x : ℝ) * (D₂ y : ℝ) * 1)) := by
    refine tendsto_finset_sum_real _ fun x hx ↦ tendsto_finset_sum_real _ fun y hy ↦ ?_
    have hxy : x ≠ y := fun h ↦ by
      subst h
      exact Finset.disjoint_left.mp hdisj hx hy
    have hα : 0 < 2 * Real.pi * v * dist x y ^ 2 := by
      have hd : 0 < dist x y := dist_pos.mpr hxy
      positivity
    exact (tendsto_mul_kudlaArchZetaFirst hα).const_mul ((D₁ x : ℝ) * (D₂ y : ℝ))
  refine ht.congr fun s ↦ ?_
  rw [kudlaZetaDivPairing_def, Finsupp.sum]
  simp_rw [Finsupp.sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hxy : x ≠ y := fun h ↦ by
    subst h
    exact Finset.disjoint_left.mp hdisj hx hy
  simp only [hxy, ↓reduceIte]
  ring

/-- **Exact Laurent Constant-Term Theorem for Disjoint Divisors**: for disjoint divisors `D₁, D₂`
and `v > 0`, the constant term of `Z_v(D₁, D₂; s)` at `s = 0` coincides exactly with the Arakelov
divisor pairing `(kudlaZetaGreenKernel X v).divPairing D₁ D₂`. -/
theorem tendsto_kudlaZetaDivPairing_sub_pole {X : Type*} [MetricSpace X] [DecidableEq X] {v : ℝ}
    (hv : 0 < v) {D₁ D₂ : X →₀ ℤ} (hdisj : DisjointSupport D₁ D₂) :
    Tendsto
      (fun s : ℝ ↦ kudlaZetaDivPairing v D₁ D₂ s -
        ((divisorDegree D₁ : ℝ) * (divisorDegree D₂ : ℝ)) / s)
      (𝓝[≠] 0)
      (𝓝 ((kudlaZetaGreenKernel X v).divPairing D₁ D₂)) := by
  have hlim_eq :
      (kudlaZetaGreenKernel X v).divPairing D₁ D₂ =
        ∑ x ∈ D₁.support, ∑ y ∈ D₂.support,
          (D₁ x : ℝ) * (D₂ y : ℝ) * kudlaArchZetaConstTerm (2 * Real.pi * v * dist x y ^ 2) := by
    rw [kudlaZetaGreenKernel_divPairing_eq_sum hv]
    refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_
    have hxy : x ≠ y := fun h ↦ by
      subst h
      exact Finset.disjoint_left.mp hdisj hx hy
    simp only [hxy, ↓reduceIte]
  rw [hlim_eq]
  have ht :
      Tendsto (fun s : ℝ ↦ ∑ x ∈ D₁.support, ∑ y ∈ D₂.support,
          (D₁ x : ℝ) * (D₂ y : ℝ) *
            (kudlaArchZetaFirst (2 * Real.pi * v * dist x y ^ 2) s - 1 / s))
        (𝓝[≠] 0)
        (𝓝 (∑ x ∈ D₁.support, ∑ y ∈ D₂.support,
          (D₁ x : ℝ) * (D₂ y : ℝ) *
            kudlaArchZetaConstTerm (2 * Real.pi * v * dist x y ^ 2))) := by
    refine tendsto_finset_sum_real _ fun x hx ↦ tendsto_finset_sum_real _ fun y hy ↦ ?_
    have hxy : x ≠ y := fun h ↦ by
      subst h
      exact Finset.disjoint_left.mp hdisj hx hy
    have hα : 0 < 2 * Real.pi * v * dist x y ^ 2 := by
      have hd : 0 < dist x y := dist_pos.mpr hxy
      positivity
    exact (tendsto_kudlaArchZetaFirst_sub_pole hα).const_mul ((D₁ x : ℝ) * (D₂ y : ℝ))
  refine ht.congr fun s ↦ ?_
  rw [kudlaZetaDivPairing_def, Finsupp.sum]
  simp_rw [Finsupp.sum]
  have hdeg_sum :
      ((divisorDegree D₁ : ℝ) * (divisorDegree D₂ : ℝ)) / s =
        ∑ x ∈ D₁.support, ∑ y ∈ D₂.support, (D₁ x : ℝ) * (D₂ y : ℝ) * (1 / s) := by
    rw [divisorDegree_eq_sum, divisorDegree_eq_sum, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hdeg_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hxy : x ≠ y := fun h ↦ by
    subst h
    exact Finset.disjoint_left.mp hdisj hx hy
  simp only [hxy, ↓reduceIte]
  ring

/-- **Scale Transformation Law**: scaling the metric cutoff `v ↦ c * v` (`c > 0`) shifts the
zeta-regularized divisor pairing of disjoint divisors by `-(deg D₁)(deg D₂) log c`. -/
theorem kudlaZetaGreenKernel_divPairing_scale {X : Type*} [MetricSpace X] {c v : ℝ}
    (hc : 0 < c) (hv : 0 < v) {D₁ D₂ : X →₀ ℤ} (hdisj : DisjointSupport D₁ D₂) :
    (kudlaZetaGreenKernel X (c * v)).divPairing D₁ D₂ =
      (kudlaZetaGreenKernel X v).divPairing D₁ D₂ -
        (divisorDegree D₁ : ℝ) * (divisorDegree D₂ : ℝ) * Real.log c := by
  classical
  rw [kudlaZetaGreenKernel_divPairing_eq_sum (mul_pos hc hv),
    kudlaZetaGreenKernel_divPairing_eq_sum hv]
  have hdeg :
      (divisorDegree D₁ : ℝ) * (divisorDegree D₂ : ℝ) * Real.log c =
        ∑ x ∈ D₁.support, ∑ y ∈ D₂.support, (D₁ x : ℝ) * (D₂ y : ℝ) * Real.log c := by
    rw [divisorDegree_eq_sum, divisorDegree_eq_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hdeg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hxy : x ≠ y := fun h ↦ by
    subst h
    exact Finset.disjoint_left.mp hdisj hx hy
  have hd : 0 < dist x y := dist_pos.mpr hxy
  have hα : 0 < 2 * Real.pi * v * dist x y ^ 2 := by positivity
  simp only [hxy, ↓reduceIte]
  rw [show 2 * Real.pi * (c * v) * dist x y ^ 2 = c * (2 * Real.pi * v * dist x y ^ 2) by ring,
    kudlaArchZetaConstTerm_mul hc hα]
  ring

/-- **Scale Invariance for Degree-Zero Divisors**: when `deg(D₁) = 0`, the zeta-regularized
divisor pairing `(kudlaZetaGreenKernel X v).divPairing D₁ D₂` is strictly independent of `v > 0`. -/
theorem kudlaZetaGreenKernel_divPairing_scale_invariant_left {X : Type*} [MetricSpace X] {c v : ℝ}
    (hc : 0 < c) (hv : 0 < v) {D₁ D₂ : X →₀ ℤ} (hdisj : DisjointSupport D₁ D₂)
    (hdeg : divisorDegree D₁ = 0) :
    (kudlaZetaGreenKernel X (c * v)).divPairing D₁ D₂ =
      (kudlaZetaGreenKernel X v).divPairing D₁ D₂ := by
  rw [kudlaZetaGreenKernel_divPairing_scale hc hv hdisj, hdeg]
  simp

/-- **Gillet–Soulé Star-Product Compatibility**: for any probability measure `μ` making
`kudlaZetaGreenKernel X v` admissible, the canonical archimedean pairing coincides with the
Gillet–Soulé `starPairing` of canonical Green currents. -/
theorem kudlaZetaGreenKernel_starPairing_eq_canonicalArchPair {X : Type*} [MetricSpace X]
    [MeasurableSpace X] (v : ℝ) (μ : Measure X) [IsProbabilityMeasure μ]
    (hK : IsAdmissibleKernel (kudlaZetaGreenKernel X v) μ) (a b : CanonicalArchDiv X) :
    starPairing (kudlaZetaGreenKernel X v) μ
        (GreenCurrent.canonicalCurrent (kudlaZetaGreenKernel X v) μ a.1 a.2)
        (GreenCurrent.canonicalCurrent (kudlaZetaGreenKernel X v) μ b.1 b.2) =
      (kudlaZetaGreenKernel X v).canonicalArchPair a b :=
  ((kudlaZetaGreenKernel X v).canonicalArchPair_eq_starPairing μ hK a b).symm

/-- **Finite Branched Cover Pullback Compatibility**: under a finite branched cover `f : Y → X`
pulling back `kudlaZetaGreenKernel X v` to `kudlaZetaGreenKernel Y v'`, the zeta divisor pairing
scales by `f.deg`. -/
theorem kudlaZetaGreenKernel_divPairing_pullback {Y X : Type*} [MetricSpace Y] [MetricSpace X]
    (f : FiniteBranchedCover Y X) {v v' : ℝ}
    (hker : ∀ (x : X) (z : Y), x ≠ f.toFun z →
      ∑ y ∈ f.fiber x, (f.ramIdx y : ℝ) * (kudlaZetaGreenKernel Y v').eval z y =
        (kudlaZetaGreenKernel X v).eval (f.toFun z) x)
    {D₁ D₂ : X →₀ ℤ} (hdisj : DisjointSupport D₁ D₂) :
    (kudlaZetaGreenKernel Y v').divPairing (f.pullback D₁) (f.pullback D₂) =
      (f.deg : ℝ) * (kudlaZetaGreenKernel X v).divPairing D₁ D₂ :=
  f.divPairing_pullback_pullback (kudlaZetaGreenKernel Y v') (kudlaZetaGreenKernel X v)
    hker D₁ D₂ hdisj

/-- **Arakelov Pairing Compatibility**: in an `ArakelovPairing.ofGreenKernel` built from
`kudlaZetaGreenKernel X v`, scaling `v ↦ c * v` shifts the full arithmetic intersection pairing of
disjoint canonical arithmetic divisors by `-(deg D₁)(deg D₂) log c`. -/
theorem kudlaZetaGreenKernel_arakelovPairing_scale {D X : Type*} [AddCommGroup D] [MetricSpace X]
    (finPair : D →+ D →+ ℝ) (hfin : ∀ d₁ d₂, finPair d₁ d₂ = finPair d₂ d₁) (genDeg : D →+ ℝ)
    {c v : ℝ} (hc : 0 < c) (hv : 0 < v)
    (x y : ArithmeticDivisor D (CanonicalArchDiv X))
    (hdisj : DisjointSupport x.archGreen.1 y.archGreen.1) :
    (ArakelovPairing.ofGreenKernel finPair hfin genDeg (kudlaZetaGreenKernel X (c * v))).pair x y =
      (ArakelovPairing.ofGreenKernel finPair hfin genDeg (kudlaZetaGreenKernel X v)).pair x y -
        (divisorDegree x.archGreen.1 : ℝ) * (divisorDegree y.archGreen.1 : ℝ) * Real.log c := by
  change finPair x.finDiv y.finDiv +
      ((kudlaZetaGreenKernel X (c * v)).divPairing x.archGreen.1 y.archGreen.1 +
        (divisorDegree x.archGreen.1 : ℝ) * y.archGreen.2 +
        (divisorDegree y.archGreen.1 : ℝ) * x.archGreen.2) =
    finPair x.finDiv y.finDiv +
      ((kudlaZetaGreenKernel X v).divPairing x.archGreen.1 y.archGreen.1 +
        (divisorDegree x.archGreen.1 : ℝ) * y.archGreen.2 +
        (divisorDegree y.archGreen.1 : ℝ) * x.archGreen.2) -
      (divisorDegree x.archGreen.1 : ℝ) * (divisorDegree y.archGreen.1 : ℝ) * Real.log c
  rw [kudlaZetaGreenKernel_divPairing_scale hc hv hdisj]
  ring

end GreenKernelsAndStarPairing

/-! ### 4. Closed Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

private example :
    kudlaArchZeta (4 * Real.pi) 1 = 1 / (4 * Real.pi) ∧
    kudlaArchZeta (4 * Real.pi) 2 = 1 / (32 * Real.pi ^ 2) ∧
    kudlaLogConst = -Real.eulerMascheroniConstant := by
  have h4pi : 0 < 4 * Real.pi := by positivity
  refine ⟨?_, ?_, kudlaLogConst_eq_neg_eulerMascheroniConstant⟩
  · rw [kudlaArchZeta_eq_cont h4pi zero_lt_one, kudlaArchZetaCont_one]
  · rw [kudlaArchZeta_eq_cont h4pi (by norm_num : (0 : ℝ) < 2), kudlaArchZetaCont_two]
    ring

private example :
    let D₁ : ℝ →₀ ℤ := Finsupp.single (0 : ℝ) 1 - Finsupp.single (2 : ℝ) 1
    let D₂ : ℝ →₀ ℤ := Finsupp.single (1 : ℝ) 1
    DisjointSupport D₁ D₂ ∧
    divisorDegree D₁ = 0 ∧
    (kudlaZetaGreenKernel ℝ 2).divPairing D₁ D₂ =
      (kudlaZetaGreenKernel ℝ 1).divPairing D₁ D₂ ∧
    (kudlaZetaGreenKernel ℝ 1).divPairing D₁ D₂ = 0 := by
  intro D₁ D₂
  have hsupp1 : D₁.support ⊆ {(0 : ℝ), 2} := by
    intro x hx
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have h0 : D₁ x = 0 := by
      dsimp only [D₁]
      rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hnot.1,
        Finsupp.single_eq_of_ne hnot.2, sub_self]
    exact (Finsupp.mem_support_iff.mp hx) h0
  have hsupp2 : D₂.support = {(1 : ℝ)} := by simp [D₂]
  have hdisj : DisjointSupport D₁ D₂ := by
    refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    have h1 := hsupp1 hx1
    rw [hsupp2, Finset.mem_singleton] at hx2
    subst hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with h | h <;> norm_num at h
  have hdeg1 : divisorDegree D₁ = 0 := by
    simp [D₁, divisorDegree_sub, divisorDegree_single]
  have hscale :
      (kudlaZetaGreenKernel ℝ 2).divPairing D₁ D₂ =
        (kudlaZetaGreenKernel ℝ 1).divPairing D₁ D₂ := by
    simpa only [mul_one] using
      kudlaZetaGreenKernel_divPairing_scale_invariant_left (by norm_num : (0 : ℝ) < 2) zero_lt_one
        hdisj hdeg1
  have hval : (kudlaZetaGreenKernel ℝ 1).divPairing D₁ D₂ = 0 := by
    have hsub : D₁ = Finsupp.single (0 : ℝ) 1 + Finsupp.single (2 : ℝ) (-1) := by
      ext x; simp [D₁]; ring
    rw [hsub, ArakelovGreenKernel.divPairing_add_left,
      ArakelovGreenKernel.divPairing_single_single, ArakelovGreenKernel.divPairing_single_single,
      kudlaZetaGreenKernel_eval_eq zero_lt_one (by norm_num : (0 : ℝ) ≠ 1),
      kudlaZetaGreenKernel_eval_eq zero_lt_one (by norm_num : (2 : ℝ) ≠ 1)]
    have hd1 : dist (0 : ℝ) 1 = 1 := by simp [Real.dist_eq]
    have hd2 : dist (2 : ℝ) 1 = 1 := by norm_num [Real.dist_eq]
    rw [hd1, hd2]
    norm_num
  exact ⟨hdisj, hdeg1, hscale, hval⟩

end ConcreteWitnesses

end PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.KudlaZetaRegularize
