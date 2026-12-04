module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_2_2.ModulatedAction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.RepresentationTheory.Compact.Haar

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Hardy–Sobolev Weights and Weighted `L²` Spaces on Modulated LCA Groups

This module defines Hardy–Sobolev weights on a modulated locally compact abelian group `(G, M)`,
the smooth equivalent weight, the weighted Borel measure, the Hardy–Sobolev Hilbert space
`W_I^{s,2}(G) = L²(G, w_{α,s} dμ)`, monotonicity inclusions in `α` and `s`, the left-translation
continuous linear group action, unitary character multiplication, the canonical product Haar measure
`modulatedHaar`, and an explicit `L²` embedding bound for continuous functions of rapid decay.

## Main definitions

* `PaperLib.SchwartzBruhat.hardySobolevWeight`, `PaperLib.SchwartzBruhat.hardySobolevSmoothWeight`,
  `PaperLib.SchwartzBruhat.hardySobolevWeightTranslateBound`: Hardy–Sobolev weights and
  translation-growth bounds on `(G, M)`.
* `PaperLib.SchwartzBruhat.hardySobolevMeasure`,
  `PaperLib.SchwartzBruhat.hardySobolevSmoothMeasure`,
  `PaperLib.SchwartzBruhat.HardySobolevSpace`, `PaperLib.SchwartzBruhat.HardySobolevSmoothSpace`:
  weighted Borel measures and weighted `L²` spaces `W_I^{s,2}(G) = L²(G, w_{α,s} dμ)`.
* `PaperLib.SchwartzBruhat.hardySobolevEquivSmooth`,
  `PaperLib.SchwartzBruhat.hardySobolevInclusionAlpha`,
  `PaperLib.SchwartzBruhat.hardySobolevInclusionS`: canonical `ContinuousLinearEquiv` between max-
  and smooth-weight `L²`, and contractive inclusions in `α` and `s`.
* `PaperLib.SchwartzBruhat.hardySobolevLeftTranslate`,
  `PaperLib.SchwartzBruhat.hardySobolevLeftAction`, `PaperLib.SchwartzBruhat.hardySobolevMulChar`:
  left translation as a continuous linear action and unitary character multiplication.
* `PaperLib.SchwartzBruhat.modulatedHaar`, `PaperLib.SchwartzBruhat.posRealHaarMeasure`,
  `PaperLib.SchwartzBruhat.circleProdPosRealHaar`,
  `PaperLib.SchwartzBruhat.circleProdPosRealEquivSmooth`: canonical product Haar measure along a
  continuous homomorphic section and concrete realization on `Circle × ℝ≥0ˣ`.

## Main results

* `PaperLib.SchwartzBruhat.hardySobolevWeight_inv`,
  `PaperLib.SchwartzBruhat.hardySobolevWeight_mono_left`,
  `PaperLib.SchwartzBruhat.hardySobolevWeight_mono_right`,
  `PaperLib.SchwartzBruhat.hardySobolevWeight_inv_mul_le`,
  `PaperLib.SchwartzBruhat.hardySobolevMeasure_mono_left`,
  `PaperLib.SchwartzBruhat.hardySobolevMeasure_mono_right`: symmetry, `G^1`-invariance,
  monotonicity, Peetre-type translation-growth bounds, and measure regularity.
* `PaperLib.SchwartzBruhat.hardySobolevLeftAction_isUniformlyContinuousOn_of_isCompact`,
  `PaperLib.SchwartzBruhat.hardySobolevLeftAction_isStronglyContinuous`,
  `PaperLib.SchwartzBruhat.hardySobolevLeftAction_continuous_uncurry`,
  `PaperLib.SchwartzBruhat.hardySobolevLeftAction_hardySobolevMulChar`: strong continuity,
  compact equicontinuity, joint continuity, and character intertwining on `HardySobolevSpace`.
* `PaperLib.SchwartzBruhat.isHaarMeasure_modulatedHaar`,
  `PaperLib.SchwartzBruhat.exists_hardySobolev_eLpNorm_bound`: Haar property of the splitting
  pushforward measure and explicit `L²` embedding criterion for functions of rapid decay.

## References

* K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001.
* L. Grafakos, *Classical Fourier Analysis*, Springer New York, 2014.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Springer, 2003.
* V. I. Bogachev, *Measure Theory*, Springer Berlin Heidelberg, 2007.
* G. B. Folland, *A Course in Abstract Harmonic Analysis*, Chapman and Hall/CRC, 2015.
* W. Rudin, *Fourier Analysis on Groups*, Wiley, 1990.
* R. Meyer, *On a representation of the idele class group related to primes and zeros of
  L-functions*, Duke Math. J. (2005), doi:10.1215/s0012-7094-04-12734-4.
* A. Connes, *Trace formula in noncommutative geometry and the zeros of the Riemann zeta
  function*, Selecta Math. (1999), doi:10.1007/s000290050042.

## Tags

hardy-sobolev weight, modulated group, weighted l2 space, haar measure, rapid decay
-/
public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace PaperLib.SchwartzBruhat

open _root_.SchwartzBruhat

/-! ### Section 1: Hardy–Sobolev weights on a modulated group -/

section Weights

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

private lemma moduleHom_coe_pos (M : ModulatedGroup G) (g : G) : (0 : ℝ) < (M.moduleHom g : ℝ) :=
  NNReal.coe_pos.mpr (Units.ne_zero (M.moduleHom g)).bot_lt

private lemma continuous_moduleHom_coe (M : ModulatedGroup G) :
    Continuous (fun g : G ↦ (M.moduleHom g : ℝ)) :=
  NNReal.continuous_coe.comp (Units.continuous_val.comp M.moduleHom.continuous)

private lemma continuous_moduleHom_rpow (M : ModulatedGroup G) (t : ℝ) :
    Continuous (fun g : G ↦ (M.moduleHom g : ℝ) ^ t) :=
  (continuous_moduleHom_coe M).rpow_const fun g ↦ Or.inl (moduleHom_coe_pos M g).ne'

private lemma continuous_sobolevLogFactor (M : ModulatedGroup G) (s : ℝ) :
    Continuous (fun g : G ↦ (1 + (Real.log (M.moduleHom g : ℝ)) ^ 2) ^ (s / 2)) :=
  (continuous_const.add (((continuous_moduleHom_coe M).log fun g ↦
    (moduleHom_coe_pos M g).ne').pow 2)).rpow_const (f := fun g ↦
      1 + (Real.log (M.moduleHom g : ℝ)) ^ 2) fun _ ↦ Or.inl (by positivity)

private lemma moduleHom_inv_rpow (M : ModulatedGroup G) (g : G) (t : ℝ) :
    (M.moduleHom g⁻¹ : ℝ) ^ t = (M.moduleHom g : ℝ) ^ (-t) := by
  have hpos := moduleHom_coe_pos M g
  rw [map_inv, Units.val_inv_eq_inv_val, NNReal.coe_inv, Real.inv_rpow hpos.le,
    ← Real.rpow_neg hpos.le]

private lemma moduleHom_inv_mul_rpow (M : ModulatedGroup G) (g x : G) (t : ℝ) :
    (M.moduleHom (g⁻¹ * x) : ℝ) ^ t = (M.moduleHom g : ℝ) ^ (-t) * (M.moduleHom x : ℝ) ^ t := by
  rw [map_mul, Units.val_mul, NNReal.coe_mul,
    Real.mul_rpow (moduleHom_coe_pos M g⁻¹).le (moduleHom_coe_pos M x).le, moduleHom_inv_rpow]

private lemma peetre_sq_le (u v : ℝ) : 1 + (v - u) ^ 2 ≤ (1 + |u|) ^ 2 * (1 + v ^ 2) := by
  have h1 : |v - u| ≤ |u| + |v| := by
    simpa only [sub_eq_add_neg, abs_neg, add_comm] using abs_add_le v (-u)
  have hvu : (v - u) ^ 2 ≤ (|u| + |v|) ^ 2 := by
    nlinarith [sq_abs (v - u), sq_abs (|u| + |v|), abs_nonneg u, abs_nonneg v, abs_nonneg (v - u)]
  have hdiff : (1 + |u|) ^ 2 * (1 + v ^ 2) - (1 + (|u| + |v|) ^ 2) =
      2 * |u| * ((|v| - 1 / 2) ^ 2 + 3 / 4) + |u| ^ 2 * |v| ^ 2 := by rw [← sq_abs v]; ring
  have hnonneg : 0 ≤ 2 * |u| * ((|v| - 1 / 2) ^ 2 + 3 / 4) + |u| ^ 2 * |v| ^ 2 := by positivity
  linarith

private lemma peetre_rpow_le (u v s : ℝ) :
    (1 + (v - u) ^ 2) ^ (s / 2) ≤ (1 + |u|) ^ |s| * (1 + v ^ 2) ^ (s / 2) := by
  have hpos1 : 0 < 1 + (v - u) ^ 2 := by positivity
  have hpos2 : 0 < 1 + v ^ 2 := by positivity
  have hu : 0 < 1 + |u| := by positivity
  have hsq : ((1 + |u|) ^ 2) ^ (|s| / 2) = (1 + |u|) ^ |s| := by
    rw [← Real.rpow_natCast (1 + |u|) 2, ← Real.rpow_mul hu.le]; ring_nf
  rcases le_or_gt 0 s with hs | hs
  · have hsq' : ((1 + |u|) ^ 2) ^ (s / 2) = (1 + |u|) ^ |s| := by
      rw [abs_of_nonneg hs] at hsq ⊢; exact hsq
    calc (1 + (v - u) ^ 2) ^ (s / 2)
        ≤ ((1 + |u|) ^ 2 * (1 + v ^ 2)) ^ (s / 2) :=
          Real.rpow_le_rpow hpos1.le (peetre_sq_le u v) (by linarith)
      _ = (1 + |u|) ^ |s| * (1 + v ^ 2) ^ (s / 2) := by
          rw [Real.mul_rpow (by positivity) hpos2.le, hsq']
  · have hsw : 1 + v ^ 2 ≤ (1 + |u|) ^ 2 * (1 + (v - u) ^ 2) := by
      simpa [sub_neg_eq_add, sub_add_cancel, abs_neg] using peetre_sq_le (-u) (v - u)
    have hdiv : (1 + (v - u) ^ 2)⁻¹ ≤ (1 + |u|) ^ 2 * (1 + v ^ 2)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hpos1]
      have hmul := mul_le_mul_of_nonneg_right hsw (inv_pos.mpr hpos2).le
      rw [mul_inv_cancel₀ hpos2.ne'] at hmul; linarith
    have hpow := Real.rpow_le_rpow (inv_pos.mpr hpos1).le hdiv (by linarith : 0 ≤ (-s) / 2)
    rw [Real.inv_rpow hpos1.le, ← Real.rpow_neg hpos1.le,
      Real.mul_rpow (by positivity) (inv_pos.mpr hpos2).le,
      Real.inv_rpow hpos2.le, ← Real.rpow_neg hpos2.le] at hpow
    have hsq' : ((1 + |u|) ^ 2) ^ ((-s) / 2) = (1 + |u|) ^ |s| := by
      rw [abs_of_neg hs] at hsq ⊢; exact hsq
    rwa [show -((-s) / 2) = s / 2 by ring, hsq'] at hpow

/-- Hardy–Sobolev weight `max(|g|^{-2α}, |g|^{2α}) · (1 + (log |g|)²)^{s/2}` on `(G, M)`. -/
noncomputable def hardySobolevWeight (M : ModulatedGroup G) (α s : ℝ) (g : G) : ℝ :=
  max ((M.moduleHom g : ℝ) ^ (-2 * α)) ((M.moduleHom g : ℝ) ^ (2 * α)) *
    (1 + (Real.log (M.moduleHom g : ℝ)) ^ 2) ^ (s / 2)

/-- Definitional characterization of `hardySobolevWeight`. -/
theorem hardySobolevWeight_def (M : ModulatedGroup G) (α s : ℝ) (g : G) :
    hardySobolevWeight M α s g =
      max ((M.moduleHom g : ℝ) ^ (-2 * α)) ((M.moduleHom g : ℝ) ^ (2 * α)) *
        (1 + (Real.log (M.moduleHom g : ℝ)) ^ 2) ^ (s / 2) := by rfl

/-- Smooth equivalent weight `(|g|^{-2α} + |g|^{2α}) · (1 + (log |g|)²)^{s/2}` on `(G, M)`. -/
noncomputable def hardySobolevSmoothWeight (M : ModulatedGroup G) (α s : ℝ) (g : G) : ℝ :=
  ((M.moduleHom g : ℝ) ^ (-2 * α) + (M.moduleHom g : ℝ) ^ (2 * α)) *
    (1 + (Real.log (M.moduleHom g : ℝ)) ^ 2) ^ (s / 2)

/-- Definitional characterization of `hardySobolevSmoothWeight`. -/
theorem hardySobolevSmoothWeight_def (M : ModulatedGroup G) (α s : ℝ) (g : G) :
    hardySobolevSmoothWeight M α s g =
      ((M.moduleHom g : ℝ) ^ (-2 * α) + (M.moduleHom g : ℝ) ^ (2 * α)) *
        (1 + (Real.log (M.moduleHom g : ℝ)) ^ 2) ^ (s / 2) := by rfl

/-- Translation-growth bound `max(|g|^{-2α}, |g|^{2α}) · (1 + |log |g||)^{|s|}` on `(G, M)`. -/
noncomputable def hardySobolevWeightTranslateBound (M : ModulatedGroup G) (α s : ℝ) (g : G) :
    ℝ≥0 :=
  ⟨max ((M.moduleHom g : ℝ) ^ (-2 * α)) ((M.moduleHom g : ℝ) ^ (2 * α)) *
      (1 + |Real.log (M.moduleHom g : ℝ)|) ^ |s|,
    mul_nonneg (le_trans (Real.rpow_nonneg (NNReal.coe_pos.mpr
      (Units.ne_zero (M.moduleHom g)).bot_lt).le _) (le_max_left _ _))
      (Real.rpow_nonneg (by positivity) _)⟩

/-- Definitional characterization of `hardySobolevWeightTranslateBound`. -/
theorem hardySobolevWeightTranslateBound_def (M : ModulatedGroup G) (α s : ℝ) (g : G) :
    (hardySobolevWeightTranslateBound M α s g : ℝ) =
      max ((M.moduleHom g : ℝ) ^ (-2 * α)) ((M.moduleHom g : ℝ) ^ (2 * α)) *
        (1 + |Real.log (M.moduleHom g : ℝ)|) ^ |s| := by rfl

/-- The Hardy–Sobolev weight is strictly positive everywhere on `G`. -/
theorem hardySobolevWeight_pos (M : ModulatedGroup G) (α s : ℝ) (g : G) :
    0 < hardySobolevWeight M α s g :=
  mul_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos (moduleHom_coe_pos M g) _) (le_max_left _ _))
    (Real.rpow_pos_of_pos (by positivity) _)

/-- The smooth Hardy–Sobolev weight is strictly positive everywhere on `G`. -/
theorem hardySobolevSmoothWeight_pos (M : ModulatedGroup G) (α s : ℝ) (g : G) :
    0 < hardySobolevSmoothWeight M α s g :=
  mul_pos (add_pos (Real.rpow_pos_of_pos (moduleHom_coe_pos M g) _)
      (Real.rpow_pos_of_pos (moduleHom_coe_pos M g) _))
    (Real.rpow_pos_of_pos (by positivity) _)

/-- The translation-growth bound `C(α, s, g)` is always at least `1`. -/
theorem one_le_hardySobolevWeightTranslateBound (M : ModulatedGroup G) (α s : ℝ) (g : G) :
    1 ≤ hardySobolevWeightTranslateBound M α s g := by
  rw [← NNReal.coe_le_coe, NNReal.coe_one]
  change (1 : ℝ) ≤ max ((M.moduleHom g : ℝ) ^ (-2 * α)) ((M.moduleHom g : ℝ) ^ (2 * α)) *
    (1 + |Real.log (M.moduleHom g : ℝ)|) ^ |s|
  have h1 : 1 ≤ max ((M.moduleHom g : ℝ) ^ (-2 * α)) ((M.moduleHom g : ℝ) ^ (2 * α)) := by
    by_contra hlt; push Not at hlt
    have ha := moduleHom_coe_pos M g
    have hpos : 0 < (M.moduleHom g : ℝ) ^ (-2 * α) := Real.rpow_pos_of_pos ha _
    have hprod : (M.moduleHom g : ℝ) ^ (-2 * α) * (M.moduleHom g : ℝ) ^ (2 * α) = 1 := by
      rw [← Real.rpow_add ha, show -2 * α + 2 * α = 0 by ring, Real.rpow_zero]
    nlinarith [lt_of_le_of_lt (le_max_left _ _) hlt, lt_of_le_of_lt (le_max_right _ _) hlt]
  have h2 : 1 ≤ (1 + |Real.log (M.moduleHom g : ℝ)|) ^ |s| :=
    Real.one_le_rpow (by linarith [abs_nonneg (Real.log (M.moduleHom g : ℝ))]) (abs_nonneg s)
  nlinarith

/-- At the identity `1 ∈ G`, `hardySobolevWeight` equals `1`. -/
@[simp] theorem hardySobolevWeight_one (M : ModulatedGroup G) (α s : ℝ) :
    hardySobolevWeight M α s 1 = 1 := by simp [hardySobolevWeight]

/-- At the identity `1 ∈ G`, `hardySobolevSmoothWeight` equals `2`. -/
@[simp] theorem hardySobolevSmoothWeight_one (M : ModulatedGroup G) (α s : ℝ) :
    hardySobolevSmoothWeight M α s 1 = 2 := by simp [hardySobolevSmoothWeight]; norm_num

/-- `hardySobolevWeight` is invariant under group inversion `g ↦ g⁻¹`. -/
@[simp] theorem hardySobolevWeight_inv (M : ModulatedGroup G) (α s : ℝ) (g : G) :
    hardySobolevWeight M α s g⁻¹ = hardySobolevWeight M α s g := by
  have hlog : Real.log (M.moduleHom g⁻¹ : ℝ) = -Real.log (M.moduleHom g : ℝ) := by
    rw [map_inv, Units.val_inv_eq_inv_val, NNReal.coe_inv, Real.log_inv]
  rw [hardySobolevWeight_def, hardySobolevWeight_def, moduleHom_inv_rpow, moduleHom_inv_rpow,
    show -(-2 * α) = 2 * α by ring, show -(2 * α) = -2 * α by ring, hlog, neg_sq, max_comm]

/-- `hardySobolevSmoothWeight` is invariant under group inversion `g ↦ g⁻¹`. -/
@[simp] theorem hardySobolevSmoothWeight_inv (M : ModulatedGroup G) (α s : ℝ) (g : G) :
    hardySobolevSmoothWeight M α s g⁻¹ = hardySobolevSmoothWeight M α s g := by
  have hlog : Real.log (M.moduleHom g⁻¹ : ℝ) = -Real.log (M.moduleHom g : ℝ) := by
    rw [map_inv, Units.val_inv_eq_inv_val, NNReal.coe_inv, Real.log_inv]
  rw [hardySobolevSmoothWeight_def, hardySobolevSmoothWeight_def, moduleHom_inv_rpow,
    moduleHom_inv_rpow, show -(-2 * α) = 2 * α by ring, show -(2 * α) = -2 * α by ring,
    hlog, neg_sq, add_comm]

/-- Exponential representation of `hardySobolevWeight` in terms of `Real.log (M.moduleHom g)`. -/
theorem hardySobolevWeight_eq_max_exp (M : ModulatedGroup G) (α s : ℝ) (g : G) :
    hardySobolevWeight M α s g =
      max (Real.exp (-2 * α * Real.log (M.moduleHom g : ℝ)))
        (Real.exp (2 * α * Real.log (M.moduleHom g : ℝ))) *
          (1 + (Real.log (M.moduleHom g : ℝ)) ^ 2) ^ (s / 2) := by
  have hexp : Real.exp (Real.log (M.moduleHom g : ℝ)) = (M.moduleHom g : ℝ) :=
    Real.exp_log (moduleHom_coe_pos M g)
  have h1 : (M.moduleHom g : ℝ) ^ (-2 * α) =
      Real.exp (-2 * α * Real.log (M.moduleHom g : ℝ)) := by
    conv_lhs => rw [← hexp]
    rw [← Real.exp_mul, mul_comm]
  have h2 : (M.moduleHom g : ℝ) ^ (2 * α) =
      Real.exp (2 * α * Real.log (M.moduleHom g : ℝ)) := by
    conv_lhs => rw [← hexp]
    rw [← Real.exp_mul, mul_comm]
  rw [hardySobolevWeight_def, h1, h2]

/-- Monotonicity of `hardySobolevWeight` in the exponential weight parameter `α ≥ 0`. -/
theorem hardySobolevWeight_mono_left (M : ModulatedGroup G) {α₁ α₂ : ℝ} (h1 : 0 ≤ α₁)
    (h12 : α₁ ≤ α₂) (s : ℝ) (g : G) :
    hardySobolevWeight M α₁ s g ≤ hardySobolevWeight M α₂ s g := by
  rw [hardySobolevWeight_eq_max_exp, hardySobolevWeight_eq_max_exp]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
  set u : ℝ := Real.log (M.moduleHom g : ℝ)
  have hmax : ∀ α : ℝ, 0 ≤ α →
      max (Real.exp (-2 * α * u)) (Real.exp (2 * α * u)) = Real.exp (2 * α * |u|) := fun α hα ↦ by
    rw [← Real.exp_monotone.map_max]
    congr 1
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu, max_eq_right (by nlinarith)]
    · rw [abs_of_nonpos hu, max_eq_left (by nlinarith)]; ring
  rw [hmax α₁ h1, hmax α₂ (h1.trans h12)]
  exact Real.exp_le_exp.mpr (by nlinarith [abs_nonneg u])

/-- Monotonicity of `hardySobolevWeight` in the Sobolev regularity parameter `s`. -/
theorem hardySobolevWeight_mono_right (M : ModulatedGroup G) (α : ℝ) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (g : G) : hardySobolevWeight M α s₁ g ≤ hardySobolevWeight M α s₂ g := by
  rw [hardySobolevWeight_def, hardySobolevWeight_def]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _)) (by linarith))
    ((Real.rpow_nonneg (moduleHom_coe_pos M g).le _).trans (le_max_left _ _))

/-- The translation-growth bound `C(α, s, g)` is invariant under inversion `g ↦ g⁻¹`. -/
@[simp] theorem hardySobolevWeightTranslateBound_inv (M : ModulatedGroup G) (α s : ℝ) (g : G) :
    hardySobolevWeightTranslateBound M α s g⁻¹ = hardySobolevWeightTranslateBound M α s g := by
  apply NNReal.coe_injective
  have hlog : Real.log (M.moduleHom g⁻¹ : ℝ) = -Real.log (M.moduleHom g : ℝ) := by
    rw [map_inv, Units.val_inv_eq_inv_val, NNReal.coe_inv, Real.log_inv]
  change max ((M.moduleHom g⁻¹ : ℝ) ^ (-2 * α)) ((M.moduleHom g⁻¹ : ℝ) ^ (2 * α)) *
      (1 + |Real.log (M.moduleHom g⁻¹ : ℝ)|) ^ |s| =
    max ((M.moduleHom g : ℝ) ^ (-2 * α)) ((M.moduleHom g : ℝ) ^ (2 * α)) *
      (1 + |Real.log (M.moduleHom g : ℝ)|) ^ |s|
  rw [moduleHom_inv_rpow, moduleHom_inv_rpow, show -(-2 * α) = 2 * α by ring,
    show -(2 * α) = -2 * α by ring, hlog, abs_neg, max_comm]

/-- Lower comparison `hardySobolevWeight ≤ hardySobolevSmoothWeight`. -/
theorem hardySobolevWeight_le_smooth (M : ModulatedGroup G) (α s : ℝ) (g : G) :
    hardySobolevWeight M α s g ≤ hardySobolevSmoothWeight M α s g :=
  mul_le_mul_of_nonneg_right
    (max_le (le_add_of_nonneg_right (Real.rpow_nonneg (moduleHom_coe_pos M g).le _))
      (le_add_of_nonneg_left (Real.rpow_nonneg (moduleHom_coe_pos M g).le _)))
    (Real.rpow_nonneg (by positivity) _)

/-- Upper comparison `hardySobolevSmoothWeight ≤ 2 * hardySobolevWeight`. -/
theorem hardySobolevSmoothWeight_le_two_mul (M : ModulatedGroup G) (α s : ℝ) (g : G) :
    hardySobolevSmoothWeight M α s g ≤ 2 * hardySobolevWeight M α s g := by
  unfold hardySobolevWeight hardySobolevSmoothWeight
  have hc : 0 ≤ (1 + (Real.log (M.moduleHom g : ℝ)) ^ 2) ^ (s / 2) :=
    Real.rpow_nonneg (by positivity) _
  have hsum : (M.moduleHom g : ℝ) ^ (-2 * α) + (M.moduleHom g : ℝ) ^ (2 * α) ≤
      2 * max ((M.moduleHom g : ℝ) ^ (-2 * α)) ((M.moduleHom g : ℝ) ^ (2 * α)) := by
    linarith [le_max_left ((M.moduleHom g : ℝ) ^ (-2 * α)) ((M.moduleHom g : ℝ) ^ (2 * α)),
      le_max_right ((M.moduleHom g : ℝ) ^ (-2 * α)) ((M.moduleHom g : ℝ) ^ (2 * α))]
  nlinarith

/-- Continuity of the Hardy–Sobolev weight on `G`. -/
theorem continuous_hardySobolevWeight (M : ModulatedGroup G) (α s : ℝ) :
    Continuous (hardySobolevWeight M α s) :=
  ((continuous_moduleHom_rpow M (-2 * α)).max (continuous_moduleHom_rpow M (2 * α))).mul
    (continuous_sobolevLogFactor M s)

/-- Continuity of the smooth Hardy–Sobolev weight on `G`. -/
theorem continuous_hardySobolevSmoothWeight (M : ModulatedGroup G) (α s : ℝ) :
    Continuous (hardySobolevSmoothWeight M α s) :=
  ((continuous_moduleHom_rpow M (-2 * α)).add (continuous_moduleHom_rpow M (2 * α))).mul
    (continuous_sobolevLogFactor M s)

/-- Continuity of the translation-growth bound `C(α, s, g)` on `G`. -/
theorem continuous_hardySobolevWeightTranslateBound (M : ModulatedGroup G) (α s : ℝ) :
    Continuous (hardySobolevWeightTranslateBound M α s) := by
  have hlog : Continuous (fun g : G ↦ (1 + |Real.log (M.moduleHom g : ℝ)|) ^ |s|) :=
    (continuous_const.add ((continuous_moduleHom_coe M).log fun g ↦
      (moduleHom_coe_pos M g).ne').abs).rpow_const (f := fun g ↦
        1 + |Real.log (M.moduleHom g : ℝ)|) fun _ ↦ Or.inl (by positivity)
  exact (((continuous_moduleHom_rpow M (-2 * α)).max (continuous_moduleHom_rpow M (2 * α))).mul
    hlog).subtype_mk _

/-- Measurability of the Hardy–Sobolev weight on `G`. -/
theorem measurable_hardySobolevWeight [MeasurableSpace G] [OpensMeasurableSpace G]
    (M : ModulatedGroup G) (α s : ℝ) : Measurable (hardySobolevWeight M α s) :=
  (continuous_hardySobolevWeight M α s).measurable

/-- Measurability of the smooth Hardy–Sobolev weight on `G`. -/
theorem measurable_hardySobolevSmoothWeight [MeasurableSpace G] [OpensMeasurableSpace G]
    (M : ModulatedGroup G) (α s : ℝ) : Measurable (hardySobolevSmoothWeight M α s) :=
  (continuous_hardySobolevSmoothWeight M α s).measurable

/-- Left multiplication by an element of `G^1` leaves the Hardy–Sobolev weight invariant. -/
theorem hardySobolevWeight_mul_left_of_mem_unitSubgroup (M : ModulatedGroup G) (α s : ℝ)
    {g₁ : G} (hg₁ : g₁ ∈ M.unitSubgroup) (g : G) :
    hardySobolevWeight M α s (g₁ * g) = hardySobolevWeight M α s g := by
  unfold hardySobolevWeight; rw [map_mul, M.mem_unitSubgroup_iff.mp hg₁, one_mul]

/-- Right multiplication by an element of `G^1` leaves the Hardy–Sobolev weight invariant. -/
theorem hardySobolevWeight_mul_right_of_mem_unitSubgroup (M : ModulatedGroup G) (α s : ℝ)
    {g₁ : G} (hg₁ : g₁ ∈ M.unitSubgroup) (g : G) :
    hardySobolevWeight M α s (g * g₁) = hardySobolevWeight M α s g := by
  rw [mul_comm]; exact hardySobolevWeight_mul_left_of_mem_unitSubgroup M α s hg₁ g

/-- Left multiplication by an element of `G^1` leaves the smooth Hardy–Sobolev weight invariant. -/
theorem hardySobolevSmoothWeight_mul_left_of_mem_unitSubgroup (M : ModulatedGroup G) (α s : ℝ)
    {g₁ : G} (hg₁ : g₁ ∈ M.unitSubgroup) (g : G) :
    hardySobolevSmoothWeight M α s (g₁ * g) = hardySobolevSmoothWeight M α s g := by
  unfold hardySobolevSmoothWeight; rw [map_mul, M.mem_unitSubgroup_iff.mp hg₁, one_mul]

/-- Right multiplication by an element of `G^1` leaves the smooth weight invariant. -/
theorem hardySobolevSmoothWeight_mul_right_of_mem_unitSubgroup (M : ModulatedGroup G) (α s : ℝ)
    {g₁ : G} (hg₁ : g₁ ∈ M.unitSubgroup) (g : G) :
    hardySobolevSmoothWeight M α s (g * g₁) = hardySobolevSmoothWeight M α s g := by
  rw [mul_comm]; exact hardySobolevSmoothWeight_mul_left_of_mem_unitSubgroup M α s hg₁ g

/-- The translation-growth bound equals `1` on the unit subgroup `G^1`. -/
theorem hardySobolevWeightTranslateBound_eq_one_of_mem_unitSubgroup (M : ModulatedGroup G) (α s : ℝ)
    {g₁ : G} (hg₁ : g₁ ∈ M.unitSubgroup) : hardySobolevWeightTranslateBound M α s g₁ = 1 := by
  apply NNReal.coe_injective
  change max ((M.moduleHom g₁ : ℝ) ^ (-2 * α)) ((M.moduleHom g₁ : ℝ) ^ (2 * α)) *
      (1 + |Real.log (M.moduleHom g₁ : ℝ)|) ^ |s| = 1
  rw [M.mem_unitSubgroup_iff.mp hg₁]; simp

/-- Translation submultiplicativity of the Hardy–Sobolev weight under `x ↦ g⁻¹ * x`. -/
theorem hardySobolevWeight_inv_mul_le (M : ModulatedGroup G) (α s : ℝ) (g x : G) :
    hardySobolevWeight M α s (g⁻¹ * x) ≤
      (hardySobolevWeightTranslateBound M α s g : ℝ) * hardySobolevWeight M α s x := by
  have hg := moduleHom_coe_pos M g
  have hx := moduleHom_coe_pos M x
  have hexp :
      max ((M.moduleHom (g⁻¹ * x) : ℝ) ^ (-2 * α)) ((M.moduleHom (g⁻¹ * x) : ℝ) ^ (2 * α)) ≤
        max ((M.moduleHom g : ℝ) ^ (-2 * α)) ((M.moduleHom g : ℝ) ^ (2 * α)) *
          max ((M.moduleHom x : ℝ) ^ (-2 * α)) ((M.moduleHom x : ℝ) ^ (2 * α)) := by
    rw [moduleHom_inv_mul_rpow, moduleHom_inv_mul_rpow,
      show -(-2 * α) = 2 * α by ring, show -(2 * α) = -2 * α by ring]
    exact max_le
      (mul_le_mul (le_max_right _ _) (le_max_left _ _) (Real.rpow_nonneg hx.le _)
        (le_trans (Real.rpow_nonneg hg.le _) (le_max_left _ _)))
      (mul_le_mul (le_max_left _ _) (le_max_right _ _) (Real.rpow_nonneg hx.le _)
        (le_trans (Real.rpow_nonneg hg.le _) (le_max_left _ _)))
  have hlog : Real.log (M.moduleHom (g⁻¹ * x) : ℝ) =
      Real.log (M.moduleHom x : ℝ) - Real.log (M.moduleHom g : ℝ) := by
    rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, NNReal.coe_mul, NNReal.coe_inv,
      Real.log_mul (inv_ne_zero hg.ne') hx.ne', Real.log_inv]; ring
  have hsob : (1 + (Real.log (M.moduleHom (g⁻¹ * x) : ℝ)) ^ 2) ^ (s / 2) ≤
      (1 + |Real.log (M.moduleHom g : ℝ)|) ^ |s| *
        (1 + (Real.log (M.moduleHom x : ℝ)) ^ 2) ^ (s / 2) := by
    rw [hlog]; exact peetre_rpow_le _ _ s
  have hprod := mul_le_mul hexp hsob (Real.rpow_nonneg (by positivity) _)
    (mul_nonneg (le_trans (Real.rpow_nonneg hg.le _) (le_max_left _ _))
      (le_trans (Real.rpow_nonneg hx.le _) (le_max_left _ _)))
  unfold hardySobolevWeight
  change _ ≤ (max ((M.moduleHom g : ℝ) ^ (-2 * α)) ((M.moduleHom g : ℝ) ^ (2 * α)) *
      (1 + |Real.log (M.moduleHom g : ℝ)|) ^ |s|) * _
  linarith

/-- Translation submultiplicativity of the Hardy–Sobolev weight under `x ↦ g * x`. -/
theorem hardySobolevWeight_mul_le (M : ModulatedGroup G) (α s : ℝ) (g x : G) :
    hardySobolevWeight M α s (g * x) ≤
      (hardySobolevWeightTranslateBound M α s g : ℝ) * hardySobolevWeight M α s x := by
  simpa only [inv_inv, hardySobolevWeightTranslateBound_inv] using
    hardySobolevWeight_inv_mul_le M α s g⁻¹ x

/-- On every compact `K ⊆ G`, the translation-growth bound `C(α, s, g)` is uniformly bounded. -/
theorem exists_bound_hardySobolevWeightTranslateBound_of_isCompact (M : ModulatedGroup G)
    (α s : ℝ) {K : Set G} (hK : IsCompact K) :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ g ∈ K, hardySobolevWeightTranslateBound M α s g ≤ C := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, le_rfl, fun _ h ↦ False.elim h⟩
  · obtain ⟨g₀, -, hmax⟩ :=
      hK.exists_isMaxOn hne (continuous_hardySobolevWeightTranslateBound M α s).continuousOn
    exact ⟨hardySobolevWeightTranslateBound M α s g₀,
      one_le_hardySobolevWeightTranslateBound M α s g₀, fun g hg ↦ hmax hg⟩

end Weights

/-! ### Section 2: Weighted measures and Hardy–Sobolev spaces `W_I^{s,2}(G)` -/

section MeasureAndSpace

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]

/-- The Hardy–Sobolev weighted measure `w_{α,s} dμ` on `(G, M)`. -/
noncomputable def hardySobolevMeasure (M : ModulatedGroup G) (μ : Measure G) (α s : ℝ) :
    Measure G := μ.withDensity (fun g ↦ ENNReal.ofReal (hardySobolevWeight M α s g))

/-- Definitional characterization of `hardySobolevMeasure`. -/
theorem hardySobolevMeasure_def (M : ModulatedGroup G) (μ : Measure G) (α s : ℝ) :
    hardySobolevMeasure M μ α s =
      μ.withDensity (fun g ↦ ENNReal.ofReal (hardySobolevWeight M α s g)) := by rfl

/-- The smooth-weight Hardy–Sobolev measure `w̃_{α,s} dμ` on `(G, M)`. -/
noncomputable def hardySobolevSmoothMeasure (M : ModulatedGroup G) (μ : Measure G) (α s : ℝ) :
    Measure G := μ.withDensity (fun g ↦ ENNReal.ofReal (hardySobolevSmoothWeight M α s g))

/-- Definitional characterization of `hardySobolevSmoothMeasure`. -/
theorem hardySobolevSmoothMeasure_def (M : ModulatedGroup G) (μ : Measure G) (α s : ℝ) :
    hardySobolevSmoothMeasure M μ α s =
      μ.withDensity (fun g ↦ ENNReal.ofReal (hardySobolevSmoothWeight M α s g)) := by rfl

/-- The Hardy–Sobolev Hilbert space `W_I^{s,2}(G) = L²(G, w_{α,s} dμ)`. -/
abbrev HardySobolevSpace (M : ModulatedGroup G) (μ : Measure G) (α s : ℝ) : Type _ :=
  MeasureTheory.Lp ℂ 2 (hardySobolevMeasure M μ α s)

/-- The smooth-weight Hardy–Sobolev Hilbert space `L²(G, w̃_{α,s} dμ)`. -/
abbrev HardySobolevSmoothSpace (M : ModulatedGroup G) (μ : Measure G) (α s : ℝ) : Type _ :=
  MeasureTheory.Lp ℂ 2 (hardySobolevSmoothMeasure M μ α s)

/-- The Hardy–Sobolev measure is bounded above by the smooth-weight measure. -/
theorem hardySobolevMeasure_le_smooth (M : ModulatedGroup G) (μ : Measure G) (α s : ℝ) :
    hardySobolevMeasure M μ α s ≤ hardySobolevSmoothMeasure M μ α s :=
  withDensity_mono (ae_of_all μ fun g ↦
    ENNReal.ofReal_le_ofReal (hardySobolevWeight_le_smooth M α s g))

/-- Monotonicity of `hardySobolevMeasure` in the exponential weight parameter `α ≥ 0`. -/
theorem hardySobolevMeasure_mono_left (M : ModulatedGroup G) (μ : Measure G) {α₁ α₂ : ℝ}
    (h1 : 0 ≤ α₁) (h12 : α₁ ≤ α₂) (s : ℝ) :
    hardySobolevMeasure M μ α₁ s ≤ hardySobolevMeasure M μ α₂ s :=
  withDensity_mono (ae_of_all μ fun g ↦
    ENNReal.ofReal_le_ofReal (hardySobolevWeight_mono_left M h1 h12 s g))

/-- Monotonicity of `hardySobolevMeasure` in the Sobolev regularity parameter `s`. -/
theorem hardySobolevMeasure_mono_right (M : ModulatedGroup G) (μ : Measure G) (α : ℝ)
    {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    hardySobolevMeasure M μ α s₁ ≤ hardySobolevMeasure M μ α s₂ :=
  withDensity_mono (ae_of_all μ fun g ↦
    ENNReal.ofReal_le_ofReal (hardySobolevWeight_mono_right M α hs g))

/-- The smooth-weight measure is bounded above by twice the Hardy–Sobolev measure. -/
theorem hardySobolevSmoothMeasure_le_two_smul (M : ModulatedGroup G) (μ : Measure G) (α s : ℝ) :
    hardySobolevSmoothMeasure M μ α s ≤ (2 : ℝ≥0∞) • hardySobolevMeasure M μ α s := by
  rw [hardySobolevMeasure, ← withDensity_smul' (2 : ℝ≥0∞) _ ENNReal.ofNat_ne_top]
  refine withDensity_mono (ae_of_all μ fun g ↦ ?_)
  change ENNReal.ofReal (hardySobolevSmoothWeight M α s g) ≤
    (2 : ℝ≥0∞) * ENNReal.ofReal (hardySobolevWeight M α s g)
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (hardySobolevSmoothWeight_le_two_mul M α s g)

omit [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] in
private lemma ae_withDensity_ofReal_pos_iff {μ : Measure G} {w : G → ℝ} (hwm : Measurable w)
    (hwp : ∀ g, 0 < w g) {p : G → Prop} :
    (∀ᵐ g ∂μ.withDensity (fun g ↦ ENNReal.ofReal (w g)), p g) ↔ ∀ᵐ g ∂μ, p g := by
  rw [ae_withDensity_iff hwm.ennreal_ofReal]
  exact ⟨fun h ↦ h.mono fun g hg ↦ hg (ENNReal.ofReal_pos.mpr (hwp g)).ne',
    fun h ↦ h.mono fun g hg _ ↦ hg⟩

/-- Almost-everywhere equivalence between `hardySobolevMeasure M μ α s` and `μ`. -/
theorem ae_hardySobolevMeasure_iff [OpensMeasurableSpace G] (M : ModulatedGroup G) (μ : Measure G)
    (α s : ℝ) {p : G → Prop} : (∀ᵐ g ∂hardySobolevMeasure M μ α s, p g) ↔ ∀ᵐ g ∂μ, p g :=
  ae_withDensity_ofReal_pos_iff (measurable_hardySobolevWeight M α s) (hardySobolevWeight_pos M α s)

/-- Almost-everywhere equivalence between `hardySobolevSmoothMeasure M μ α s` and `μ`. -/
theorem ae_hardySobolevSmoothMeasure_iff [OpensMeasurableSpace G] (M : ModulatedGroup G)
    (μ : Measure G) (α s : ℝ) {p : G → Prop} :
    (∀ᵐ g ∂hardySobolevSmoothMeasure M μ α s, p g) ↔ ∀ᵐ g ∂μ, p g :=
  ae_withDensity_ofReal_pos_iff (measurable_hardySobolevSmoothWeight M α s)
    (hardySobolevSmoothWeight_pos M α s)

/-- Regularity of `hardySobolevMeasure` on a locally compact Hausdorff second-countable group. -/
theorem regular_hardySobolevMeasure [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [BorelSpace G] (M : ModulatedGroup G) (μ : Measure G) [IsLocallyFiniteMeasure μ] (α s : ℝ) :
    (hardySobolevMeasure M μ α s).Regular := by
  have _ : IsLocallyFiniteMeasure (hardySobolevMeasure M μ α s) :=
    IsLocallyFiniteMeasure.withDensity_ofReal (continuous_hardySobolevWeight M α s)
  exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _

/-- Pushforward of `hardySobolevMeasure M μ α s` under left multiplication by `g : G`. -/
theorem hardySobolevMeasure_map_mulLeft [BorelSpace G] (M : ModulatedGroup G) (μ : Measure G)
    [μ.IsMulLeftInvariant] (α s : ℝ) (g : G) :
    Measure.map (g * ·) (hardySobolevMeasure M μ α s) =
      μ.withDensity (fun x ↦ ENNReal.ofReal (hardySobolevWeight M α s (g⁻¹ * x))) := by
  ext A hA
  have hmul : Measurable (fun x : G ↦ g * x) := (continuous_const_mul g).measurable
  rw [Measure.map_apply hmul hA, hardySobolevMeasure, withDensity_apply _ (hmul hA),
    withDensity_apply _ hA, ← lintegral_indicator (hmul hA), ← lintegral_indicator hA,
    ← lintegral_mul_left_eq_self (μ := μ)
      (A.indicator fun x ↦ ENNReal.ofReal (hardySobolevWeight M α s (g⁻¹ * x))) g]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : g * x ∈ A <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]

/-- Left multiplication by an element of `G^1` preserves `hardySobolevMeasure M μ α s`. -/
theorem hardySobolevMeasure_map_mulLeft_of_mem_unitSubgroup [BorelSpace G]
    (M : ModulatedGroup G) (μ : Measure G) [μ.IsMulLeftInvariant] (α s : ℝ) {g₁ : G}
    (hg₁ : g₁ ∈ M.unitSubgroup) :
    Measure.map (g₁ * ·) (hardySobolevMeasure M μ α s) = hardySobolevMeasure M μ α s := by
  rw [hardySobolevMeasure_map_mulLeft]
  simp_rw [hardySobolevWeight_mul_left_of_mem_unitSubgroup M α s (Subgroup.inv_mem _ hg₁)]; rfl

/-- Translation domination of `Measure.map (g⁻¹ * ·) (hardySobolevMeasure M μ α s)`. -/
theorem hardySobolevMeasure_map_mulLeft_inv_le [BorelSpace G] (M : ModulatedGroup G) (μ : Measure G)
    [μ.IsMulLeftInvariant] (α s : ℝ) (g : G) :
    Measure.map (g⁻¹ * ·) (hardySobolevMeasure M μ α s) ≤
      (hardySobolevWeightTranslateBound M α s g : ℝ≥0∞) • hardySobolevMeasure M μ α s := by
  rw [hardySobolevMeasure_map_mulLeft, inv_inv, hardySobolevMeasure,
    ← withDensity_smul' _ _ ENNReal.coe_ne_top]
  refine withDensity_mono (ae_of_all μ fun x ↦ ?_)
  change ENNReal.ofReal (hardySobolevWeight M α s (g * x)) ≤
    (hardySobolevWeightTranslateBound M α s g : ℝ≥0∞) *
      ENNReal.ofReal (hardySobolevWeight M α s x)
  rw [← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg (hardySobolevWeightTranslateBound M α s g))]
  exact ENNReal.ofReal_le_ofReal (hardySobolevWeight_mul_le M α s g x)

/-- Left multiplication by `g⁻¹` is quasi-measure-preserving for `hardySobolevMeasure M μ α s`. -/
theorem quasiMeasurePreserving_mulLeft_inv_hardySobolevMeasure [BorelSpace G]
    (M : ModulatedGroup G) (μ : Measure G) [μ.IsMulLeftInvariant] (α s : ℝ) (g : G) :
    QuasiMeasurePreserving (g⁻¹ * ·)
      (hardySobolevMeasure M μ α s) (hardySobolevMeasure M μ α s) :=
  ⟨(continuous_const_mul g⁻¹).measurable.aemeasurable,
    (Measure.absolutelyContinuous_of_le (hardySobolevMeasure_map_mulLeft_inv_le M μ α s g)).trans
      (Measure.AbsolutelyContinuous.smul_left .rfl _)⟩

private lemma eLpNorm_two_le_sqrt_mul {α_ty : Type*} [MeasurableSpace α_ty]
    {μ ν : Measure α_ty} {c : ℝ≥0} (h : ν ≤ (c : ℝ≥0∞) • μ) {f : α_ty → ℂ} :
    eLpNorm f 2 ν ≤ ENNReal.ofReal (Real.sqrt c) * eLpNorm f 2 μ := by
  have hhalf : (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
  have hpow : ((c : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal) = ENNReal.ofReal (Real.sqrt c) := by
    rw [hhalf, ← ENNReal.ofReal_coe_nnreal, Real.sqrt_eq_rpow,
      ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg c) (by norm_num)]
  simpa only [smul_eq_mul, hpow] using eLpNorm_le_of_measure_le_smul (p := 2) (f := f) h

/-- Membership in `HardySobolevSpace` implies `MemLp` for `hardySobolevSmoothMeasure`. -/
theorem memLp_hardySobolevSmoothMeasure_of_memLp (M : ModulatedGroup G) (μ : Measure G) (α s : ℝ)
    (f : HardySobolevSpace M μ α s) : MemLp f 2 (hardySobolevSmoothMeasure M μ α s) :=
  (Lp.memLp f).of_measure_le_smul ENNReal.ofNat_ne_top
    (hardySobolevSmoothMeasure_le_two_smul M μ α s)

/-- Membership in `HardySobolevSmoothSpace` implies `MemLp` for `hardySobolevMeasure`. -/
theorem memLp_hardySobolevMeasure_of_memLp_smooth (M : ModulatedGroup G) (μ : Measure G) (α s : ℝ)
    (f : HardySobolevSmoothSpace M μ α s) : MemLp f 2 (hardySobolevMeasure M μ α s) :=
  (Lp.memLp f).mono_measure (hardySobolevMeasure_le_smooth M μ α s)

/-- Canonical `ContinuousLinearEquiv` between `HardySobolevSpace` and `HardySobolevSmoothSpace`. -/
noncomputable def hardySobolevEquivSmooth [OpensMeasurableSpace G] (M : ModulatedGroup G)
    (μ : Measure G) (α s : ℝ) :
    HardySobolevSpace M μ α s ≃L[ℂ] HardySobolevSmoothSpace M μ α s :=
  let toL : HardySobolevSpace M μ α s →ₗ[ℂ] HardySobolevSmoothSpace M μ α s :=
    { toFun := fun f ↦ (memLp_hardySobolevSmoothMeasure_of_memLp M μ α s f).toLp f
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ ((ae_hardySobolevSmoothMeasure_iff M μ α s).mpr
          ((ae_hardySobolevMeasure_iff M μ α s).mp (Lp.coeFn_add f g)))
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ ((ae_hardySobolevSmoothMeasure_iff M μ α s).mpr
          ((ae_hardySobolevMeasure_iff M μ α s).mp (Lp.coeFn_smul c f))) }
  let invL : HardySobolevSmoothSpace M μ α s →ₗ[ℂ] HardySobolevSpace M μ α s :=
    { toFun := fun f ↦ (memLp_hardySobolevMeasure_of_memLp_smooth M μ α s f).toLp f
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ ((ae_hardySobolevMeasure_iff M μ α s).mpr
          ((ae_hardySobolevSmoothMeasure_iff M μ α s).mp (Lp.coeFn_add f g)))
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ ((ae_hardySobolevMeasure_iff M μ α s).mpr
          ((ae_hardySobolevSmoothMeasure_iff M μ α s).mp (Lp.coeFn_smul c f))) }
  ContinuousLinearEquiv.equivOfInverse
    (LinearMap.mkContinuous toL (Real.sqrt 2) fun f ↦ by
      change ‖(memLp_hardySobolevSmoothMeasure_of_memLp M μ α s f).toLp f‖ ≤ Real.sqrt 2 * ‖f‖
      rw [Lp.norm_toLp, Lp.norm_def]
      have hto := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f))
        (eLpNorm_two_le_sqrt_mul (c := (2 : ℝ≥0))
          (hardySobolevSmoothMeasure_le_two_smul M μ α s) (f := (f : G → ℂ)))
      simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] using hto)
    (LinearMap.mkContinuous invL 1 fun f ↦ by
      change ‖(memLp_hardySobolevMeasure_of_memLp_smooth M μ α s f).toLp f‖ ≤ 1 * ‖f‖
      rw [Lp.norm_toLp, Lp.norm_def, one_mul]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
        (eLpNorm_mono_measure f (hardySobolevMeasure_le_smooth M μ α s)))
    (fun f ↦ by
      apply Lp.ext; rw [EventuallyEq, ae_hardySobolevMeasure_iff]
      filter_upwards [(ae_hardySobolevMeasure_iff M μ α s).mp (MemLp.coeFn_toLp
          (memLp_hardySobolevMeasure_of_memLp_smooth M μ α s (toL f))),
        (ae_hardySobolevSmoothMeasure_iff M μ α s).mp
          (MemLp.coeFn_toLp (memLp_hardySobolevSmoothMeasure_of_memLp M μ α s f))] with x h1 h2
      exact h1.trans h2)
    (fun f ↦ by
      apply Lp.ext; rw [EventuallyEq, ae_hardySobolevSmoothMeasure_iff]
      filter_upwards [(ae_hardySobolevSmoothMeasure_iff M μ α s).mp (MemLp.coeFn_toLp
          (memLp_hardySobolevSmoothMeasure_of_memLp M μ α s (invL f))),
        (ae_hardySobolevMeasure_iff M μ α s).mp
          (MemLp.coeFn_toLp (memLp_hardySobolevMeasure_of_memLp_smooth M μ α s f))] with x h1 h2
      exact h1.trans h2)

/-- Lower and upper norm comparison `‖f‖ ≤ ‖hardySobolevEquivSmooth f‖ ≤ √2 · ‖f‖`. -/
theorem norm_hardySobolevEquivSmooth_bounds [OpensMeasurableSpace G] (M : ModulatedGroup G)
    (μ : Measure G) (α s : ℝ) (f : HardySobolevSpace M μ α s) :
    ‖f‖ ≤ ‖hardySobolevEquivSmooth M μ α s f‖ ∧
      ‖hardySobolevEquivSmooth M μ α s f‖ ≤ Real.sqrt 2 * ‖f‖ := by
  have hae : hardySobolevEquivSmooth M μ α s f =ᵐ[μ] f :=
    (ae_hardySobolevSmoothMeasure_iff M μ α s).mp
      (MemLp.coeFn_toLp (memLp_hardySobolevSmoothMeasure_of_memLp M μ α s f))
  refine ⟨?_, ?_⟩
  · rw [Lp.norm_def, Lp.norm_def, ← eLpNorm_congr_ae ((ae_hardySobolevMeasure_iff M μ α s).mpr hae)]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_mono_measure _ (hardySobolevMeasure_le_smooth M μ α s))
  · rw [Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae ((ae_hardySobolevSmoothMeasure_iff M μ α s).mpr hae)]
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f))
      (eLpNorm_two_le_sqrt_mul (c := (2 : ℝ≥0))
        (hardySobolevSmoothMeasure_le_two_smul M μ α s) (f := (f : G → ℂ)))
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] using hto

/-- Almost-everywhere equality of representatives under `hardySobolevEquivSmooth`. -/
theorem coeFn_hardySobolevEquivSmooth [OpensMeasurableSpace G] (M : ModulatedGroup G)
    (μ : Measure G) (α s : ℝ) (f : HardySobolevSpace M μ α s) :
    (hardySobolevEquivSmooth M μ α s f : G → ℂ) =ᵐ[hardySobolevSmoothMeasure M μ α s]
      (f : G → ℂ) :=
  MemLp.coeFn_toLp (memLp_hardySobolevSmoothMeasure_of_memLp M μ α s f)

/-- Almost-everywhere equality of representatives under `(hardySobolevEquivSmooth M μ α s).symm`. -/
theorem coeFn_hardySobolevEquivSmooth_symm [OpensMeasurableSpace G] (M : ModulatedGroup G)
    (μ : Measure G) (α s : ℝ) (f : HardySobolevSmoothSpace M μ α s) :
    ((hardySobolevEquivSmooth M μ α s).symm f : G → ℂ) =ᵐ[hardySobolevMeasure M μ α s]
      (f : G → ℂ) :=
  MemLp.coeFn_toLp (memLp_hardySobolevMeasure_of_memLp_smooth M μ α s f)

private lemma memLp_of_le_measure {α_ty : Type*} [MeasurableSpace α_ty] {ν₁ ν₂ : Measure α_ty}
    (hν : ν₁ ≤ ν₂) (f : Lp ℂ 2 ν₂) : MemLp (f : α_ty → ℂ) 2 ν₁ :=
  (Lp.memLp f).mono_measure hν

private noncomputable def lpInclCLM {α_ty : Type*} [MeasurableSpace α_ty] {ν₁ ν₂ : Measure α_ty}
    (hν : ν₁ ≤ ν₂) : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₁ :=
  have hac : ν₁ ≪ ν₂ := Measure.absolutelyContinuous_of_le hν
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_of_le_measure hν f).toLp (f : α_ty → ℂ)
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (hac.ae_eq (Lp.coeFn_add f g))
      map_smul' := fun r f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (hac.ae_eq (Lp.coeFn_smul r f)) }
    1 fun f ↦ by
      change ‖(memLp_of_le_measure hν f).toLp (f : α_ty → ℂ)‖ ≤ 1 * ‖f‖
      rw [Lp.norm_toLp, Lp.norm_def, one_mul]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure f hν)

/-- Contractive continuous linear inclusion in the exponential parameter `0 ≤ α₁ ≤ α₂`. -/
noncomputable def hardySobolevInclusionAlpha (M : ModulatedGroup G) (μ : Measure G)
    {α₁ α₂ : ℝ} (h1 : 0 ≤ α₁) (h12 : α₁ ≤ α₂) (s : ℝ) :
    HardySobolevSpace M μ α₂ s →L[ℂ] HardySobolevSpace M μ α₁ s :=
  lpInclCLM (hardySobolevMeasure_mono_left M μ h1 h12 s)

/-- Almost-everywhere equality of representatives under `hardySobolevInclusionAlpha`. -/
theorem coeFn_hardySobolevInclusionAlpha (M : ModulatedGroup G) (μ : Measure G) {α₁ α₂ : ℝ}
    (h1 : 0 ≤ α₁) (h12 : α₁ ≤ α₂) (s : ℝ) (f : HardySobolevSpace M μ α₂ s) :
    (hardySobolevInclusionAlpha M μ h1 h12 s f : G → ℂ) =ᵐ[hardySobolevMeasure M μ α₁ s]
      (f : G → ℂ) :=
  (memLp_of_le_measure (hardySobolevMeasure_mono_left M μ h1 h12 s) f).coeFn_toLp

private lemma norm_lpInclCLM_le {α_ty : Type*} [MeasurableSpace α_ty] {ν₁ ν₂ : Measure α_ty}
    (hν : ν₁ ≤ ν₂) (f : Lp ℂ 2 ν₂) : ‖lpInclCLM hν f‖ ≤ ‖f‖ := by
  change ‖(memLp_of_le_measure hν f).toLp (f : α_ty → ℂ)‖ ≤ ‖f‖
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure f hν)

/-- `hardySobolevInclusionAlpha` is contractive. -/
theorem norm_hardySobolevInclusionAlpha_le (M : ModulatedGroup G) (μ : Measure G) {α₁ α₂ : ℝ}
    (h1 : 0 ≤ α₁) (h12 : α₁ ≤ α₂) (s : ℝ) (f : HardySobolevSpace M μ α₂ s) :
    ‖hardySobolevInclusionAlpha M μ h1 h12 s f‖ ≤ ‖f‖ :=
  norm_lpInclCLM_le (hardySobolevMeasure_mono_left M μ h1 h12 s) f

/-- Contractive continuous linear inclusion in the Sobolev parameter `s₁ ≤ s₂`. -/
noncomputable def hardySobolevInclusionS (M : ModulatedGroup G) (μ : Measure G) (α : ℝ)
    {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    HardySobolevSpace M μ α s₂ →L[ℂ] HardySobolevSpace M μ α s₁ :=
  lpInclCLM (hardySobolevMeasure_mono_right M μ α hs)

/-- Almost-everywhere equality of representatives under `hardySobolevInclusionS`. -/
theorem coeFn_hardySobolevInclusionS (M : ModulatedGroup G) (μ : Measure G) (α : ℝ) {s₁ s₂ : ℝ}
    (hs : s₁ ≤ s₂) (f : HardySobolevSpace M μ α s₂) :
    (hardySobolevInclusionS M μ α hs f : G → ℂ) =ᵐ[hardySobolevMeasure M μ α s₁] (f : G → ℂ) :=
  (memLp_of_le_measure (hardySobolevMeasure_mono_right M μ α hs) f).coeFn_toLp

/-- `hardySobolevInclusionS` is contractive. -/
theorem norm_hardySobolevInclusionS_le (M : ModulatedGroup G) (μ : Measure G) (α : ℝ) {s₁ s₂ : ℝ}
    (hs : s₁ ≤ s₂) (f : HardySobolevSpace M μ α s₂) :
    ‖hardySobolevInclusionS M μ α hs f‖ ≤ ‖f‖ :=
  norm_lpInclCLM_le (hardySobolevMeasure_mono_right M μ α hs) f

end MeasureAndSpace

/-! ### Section 3: Left-translation action on `HardySobolevSpace` -/

section LeftAction

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- Left translation `x ↦ f(g⁻¹ * x)` of an element of `HardySobolevSpace` lies in `L²`. -/
theorem memLp_hardySobolev_comp_mulLeft_inv (M : ModulatedGroup G) (μ : Measure G)
    [μ.IsMulLeftInvariant] (α s : ℝ) (g : G) (f : HardySobolevSpace M μ α s) :
    MemLp (fun x ↦ f (g⁻¹ * x)) 2 (hardySobolevMeasure M μ α s) :=
  (MeasurableEquiv.mulLeft g⁻¹).memLp_map_measure_iff.mp
    ((Lp.memLp f).of_measure_le_smul ENNReal.coe_ne_top
      (hardySobolevMeasure_map_mulLeft_inv_le M μ α s g))

/-- Left translation `(L_g f)(x) = f(g⁻¹ * x)` on `HardySobolevSpace M μ α s`. -/
noncomputable def hardySobolevLeftTranslate (M : ModulatedGroup G) (μ : Measure G)
    [μ.IsMulLeftInvariant] (α s : ℝ) (g : G) :
    HardySobolevSpace M μ α s →L[ℂ] HardySobolevSpace M μ α s :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (memLp_hardySobolev_comp_mulLeft_inv M μ α s g f).toLp (fun x ↦ f (g⁻¹ * x))
      map_add' := fun f₁ f₂ ↦ by
        rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ ?_
        filter_upwards [QuasiMeasurePreserving.ae_eq_comp
          (quasiMeasurePreserving_mulLeft_inv_hardySobolevMeasure M μ α s g)
          (Lp.coeFn_add f₁ f₂)] with x hx; exact hx
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; refine MemLp.toLp_congr _ _ ?_
        filter_upwards [QuasiMeasurePreserving.ae_eq_comp
          (quasiMeasurePreserving_mulLeft_inv_hardySobolevMeasure M μ α s g)
          (Lp.coeFn_smul c f)] with x hx; exact hx }
    (Real.sqrt (hardySobolevWeightTranslateBound M α s g)) fun f ↦ by
      change ‖(memLp_hardySobolev_comp_mulLeft_inv M μ α s g f).toLp (fun x ↦ f (g⁻¹ * x))‖ ≤
        Real.sqrt (hardySobolevWeightTranslateBound M α s g) * ‖f‖
      rw [Lp.norm_toLp, Lp.norm_def]
      have hmap : eLpNorm (fun x ↦ f (g⁻¹ * x)) 2 (hardySobolevMeasure M μ α s) =
          eLpNorm (f : G → ℂ) 2
            ((hardySobolevMeasure M μ α s).map (MeasurableEquiv.mulLeft g⁻¹)) :=
        ((MeasurableEquiv.mulLeft g⁻¹).measurableEmbedding.eLpNorm_map_measure
          (g := (f : G → ℂ)) (p := 2) (μ := hardySobolevMeasure M μ α s)).symm
      rw [hmap]
      have hto := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f))
        (eLpNorm_two_le_sqrt_mul (hardySobolevMeasure_map_mulLeft_inv_le M μ α s g)
          (f := (f : G → ℂ)))
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hto

/-- Pointwise a.e. representative of `hardySobolevLeftTranslate M μ α s g f`. -/
theorem coeFn_hardySobolevLeftTranslate (M : ModulatedGroup G) (μ : Measure G)
    [μ.IsMulLeftInvariant] (α s : ℝ) (g : G) (f : HardySobolevSpace M μ α s) :
    hardySobolevLeftTranslate M μ α s g f =ᵐ[hardySobolevMeasure M μ α s] fun x ↦ f (g⁻¹ * x) :=
  MemLp.coeFn_toLp (memLp_hardySobolev_comp_mulLeft_inv M μ α s g f)

/-- Norm bound `‖L_g f‖ ≤ √(C(α, s, g)) · ‖f‖` for left translation on `HardySobolevSpace`. -/
theorem norm_hardySobolevLeftTranslate_le (M : ModulatedGroup G) (μ : Measure G)
    [μ.IsMulLeftInvariant] (α s : ℝ) (g : G) (f : HardySobolevSpace M μ α s) :
    ‖hardySobolevLeftTranslate M μ α s g f‖ ≤
      Real.sqrt (hardySobolevWeightTranslateBound M α s g) * ‖f‖ :=
  (hardySobolevLeftTranslate M μ α s g).le_of_opNorm_le
    (LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _) f

/-- Left translation as a `ContLinAction` of `G` on `HardySobolevSpace M μ α s`. -/
noncomputable def hardySobolevLeftAction (M : ModulatedGroup G) (μ : Measure G)
    [μ.IsMulLeftInvariant] (α s : ℝ) : ContLinAction G (HardySobolevSpace M μ α s) where
  toMonoidHom :=
    { toFun := hardySobolevLeftTranslate M μ α s
      map_one' := by
        ext1 f; change hardySobolevLeftTranslate M μ α s 1 f = f; apply Lp.ext
        filter_upwards [coeFn_hardySobolevLeftTranslate M μ α s 1 f] with x hx
        simpa only [inv_one, one_mul] using hx
      map_mul' := fun g h ↦ by
        ext1 f
        change hardySobolevLeftTranslate M μ α s (g * h) f =
          hardySobolevLeftTranslate M μ α s g (hardySobolevLeftTranslate M μ α s h f)
        apply Lp.ext
        filter_upwards [coeFn_hardySobolevLeftTranslate M μ α s (g * h) f,
          coeFn_hardySobolevLeftTranslate M μ α s g (hardySobolevLeftTranslate M μ α s h f),
          QuasiMeasurePreserving.ae_eq_comp
            (quasiMeasurePreserving_mulLeft_inv_hardySobolevMeasure M μ α s g)
            (coeFn_hardySobolevLeftTranslate M μ α s h f)] with x hx1 hx2 hx3
        rw [hx1, hx2]; dsimp only [Function.comp_apply] at hx3; rw [hx3, mul_inv_rev, mul_assoc] }

/-- Evaluation of `hardySobolevLeftAction` at `g : G` equals `hardySobolevLeftTranslate`. -/
@[simp] theorem hardySobolevLeftAction_apply (M : ModulatedGroup G) (μ : Measure G)
    [μ.IsMulLeftInvariant] (α s : ℝ) (g : G) :
    hardySobolevLeftAction M μ α s g = hardySobolevLeftTranslate M μ α s g := by rfl

/-- Left translation by an element of `G^1` is an isometry of `HardySobolevSpace M μ α s`. -/
theorem norm_hardySobolevLeftAction_of_mem_unitSubgroup (M : ModulatedGroup G) (μ : Measure G)
    [μ.IsMulLeftInvariant] (α s : ℝ) {g₁ : G} (hg₁ : g₁ ∈ M.unitSubgroup)
    (f : HardySobolevSpace M μ α s) : ‖hardySobolevLeftAction M μ α s g₁ f‖ = ‖f‖ := by
  have h1 : ‖hardySobolevLeftAction M μ α s g₁ f‖ ≤ ‖f‖ := by
    have hb := norm_hardySobolevLeftTranslate_le M μ α s g₁ f
    rwa [hardySobolevWeightTranslateBound_eq_one_of_mem_unitSubgroup M α s hg₁,
      NNReal.coe_one, Real.sqrt_one, one_mul] at hb
  have h2 : ‖f‖ ≤ ‖hardySobolevLeftAction M μ α s g₁ f‖ := by
    have hb := norm_hardySobolevLeftTranslate_le M μ α s g₁⁻¹ (hardySobolevLeftAction M μ α s g₁ f)
    rwa [hardySobolevWeightTranslateBound_eq_one_of_mem_unitSubgroup M α s (Subgroup.inv_mem _ hg₁),
      NNReal.coe_one, Real.sqrt_one, one_mul, ← hardySobolevLeftAction_apply,
      ContLinAction.act_inv_act] at hb
  exact le_antisymm h1 h2

/-- Left translation restricted to `M.unitSubgroup` preserves the norm. -/
theorem norm_hardySobolevLeftAction_unitSubgroup (M : ModulatedGroup G) (μ : Measure G)
    [μ.IsMulLeftInvariant] (α s : ℝ) (g₁ : M.unitSubgroup) (f : HardySobolevSpace M μ α s) :
    ‖hardySobolevLeftAction M μ α s g₁ f‖ = ‖f‖ :=
  norm_hardySobolevLeftAction_of_mem_unitSubgroup M μ α s g₁.2 f

/-- The left-translation action is uniformly continuous on every compact subset `K ⊆ G`. -/
theorem hardySobolevLeftAction_isUniformlyContinuousOn_of_isCompact (M : ModulatedGroup G)
    (μ : Measure G) [μ.IsMulLeftInvariant] (α s : ℝ) {K : Set G} (hK : IsCompact K) :
    (hardySobolevLeftAction M μ α s).IsUniformlyContinuousOn K := by
  obtain ⟨C, hC1, hC⟩ := exists_bound_hardySobolevWeightTranslateBound_of_isCompact M α s hK
  have hBpos : (0 : ℝ) < Real.sqrt C :=
    Real.sqrt_pos.mpr (by exact_mod_cast (lt_of_lt_of_le zero_lt_one hC1))
  intro U hU; obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨Metric.ball 0 (r / Real.sqrt C), Metric.ball_mem_nhds 0 (div_pos hr hBpos),
    fun g hg f hf ↦ hball ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hf ⊢
  calc ‖hardySobolevLeftAction M μ α s g f‖
      ≤ Real.sqrt (hardySobolevWeightTranslateBound M α s g) * ‖f‖ :=
        norm_hardySobolevLeftTranslate_le M μ α s g f
    _ ≤ Real.sqrt C * ‖f‖ :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hC g hg)) (norm_nonneg f)
    _ < Real.sqrt C * (r / Real.sqrt C) := mul_lt_mul_of_pos_left hf hBpos
    _ = r := mul_div_cancel₀ r hBpos.ne'

private lemma tendsto_hardySobolevLeftAction_one_of_hasCompactSupport
    [LocallyCompactSpace G] [T2Space G] (M : ModulatedGroup G) (μ : Measure G)
    [μ.IsMulLeftInvariant] (α s : ℝ) [IsFiniteMeasureOnCompacts (hardySobolevMeasure M μ α s)]
    {φ : G → ℂ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ)
    (hφ_mem : MemLp φ 2 (hardySobolevMeasure M μ α s)) :
    Tendsto (fun g : G ↦ hardySobolevLeftAction M μ α s g (hφ_mem.toLp φ))
      (𝓝 1) (𝓝 (hφ_mem.toLp φ)) := by
  let ν := hardySobolevMeasure M μ α s
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : G)
  let E : Set G := K * tsupport φ ∪ tsupport φ
  have hE_comp : IsCompact E := (hK_comp.mul hφ_supp).union hφ_supp
  have hνE_lt : ν E < ∞ := hE_comp.measure_lt_top
  let M_E : ℝ := (ν E).toReal ^ (1 / 2 : ℝ)
  have hME_nonneg : 0 ≤ M_E := Real.rpow_nonneg ENNReal.toReal_nonneg _
  let δ : ℝ := ε / (1 + M_E)
  have hδ_pos : 0 < δ := div_pos hε (by linarith)
  have hδM_lt : δ * M_E < ε := by
    rw [show δ * M_E = ε * (M_E / (1 + M_E)) by ring]
    have hfrac : M_E / (1 + M_E) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    nlinarith
  let U : Set (G × G) := {p : G × G | ‖φ (p.1⁻¹ * p.2) - φ p.2‖ < δ}
  have hU_open : IsOpen U := isOpen_lt (((hφ_cont.comp (continuous_fst.inv.mul
    continuous_snd)).sub (hφ_cont.comp continuous_snd)).norm) continuous_const
  have hslice : ({(1 : G)} : Set G) ×ˢ E ⊆ U := by
    rintro ⟨g, x⟩ ⟨hg, -⟩; have hg1 : g = 1 := Set.mem_singleton_iff.mp hg
    change ‖φ (g⁻¹ * x) - φ x‖ < δ; simpa [hg1] using hδ_pos
  obtain ⟨W, V, hW_open, -, h1W, hEV, hWV⟩ :=
    generalized_tube_lemma isCompact_singleton hE_comp hU_open hslice
  filter_upwards [Filter.inter_mem (hW_open.mem_nhds (h1W rfl)) hK_nhds] with g ⟨hgW, hgK⟩
  rw [dist_eq_norm]
  have hdiff_ae : ⇑(hardySobolevLeftAction M μ α s g (hφ_mem.toLp φ) - hφ_mem.toLp φ) =ᵐ[ν]
      fun x ↦ φ (g⁻¹ * x) - φ x := by
    filter_upwards [Lp.coeFn_sub (hardySobolevLeftAction M μ α s g (hφ_mem.toLp φ)) (hφ_mem.toLp φ),
      coeFn_hardySobolevLeftTranslate M μ α s g (hφ_mem.toLp φ),
      QuasiMeasurePreserving.ae_eq_comp
        (quasiMeasurePreserving_mulLeft_inv_hardySobolevMeasure M μ α s g)
        (MemLp.coeFn_toLp hφ_mem), MemLp.coeFn_toLp hφ_mem] with x hx1 hx2 hx3 hx4
    dsimp only [Function.comp_apply] at hx3
    rw [hx1, Pi.sub_apply, hardySobolevLeftAction_apply, hx2, hx3, hx4]
  have hpt : ∀ x : G, ‖φ (g⁻¹ * x) - φ x‖ ≤ ‖E.indicator (fun _ ↦ δ) x‖ := by
    intro x; by_cases hxE : x ∈ E
    · have hlt : ‖φ (g⁻¹ * x) - φ x‖ < δ := (hWV ⟨hgW, hEV hxE⟩ : (g, x) ∈ U)
      simp only [Set.indicator_of_mem hxE, Real.norm_eq_abs, abs_of_pos hδ_pos]; exact hlt.le
    · have hxS : x ∉ tsupport φ := fun h ↦ hxE (Or.inr h)
      have hgxS : g⁻¹ * x ∉ tsupport φ := fun h ↦ hxE (Or.inl ⟨g, hgK, g⁻¹ * x, h, by simp⟩)
      rw [image_eq_zero_of_notMem_tsupport hgxS, image_eq_zero_of_notMem_tsupport hxS,
        sub_zero, norm_zero, Set.indicator_of_notMem hxE, norm_zero]
  have hel : eLpNorm (fun x ↦ φ (g⁻¹ * x) - φ x) 2 ν ≤ ENNReal.ofReal δ * (ν E) ^ (1 / 2 : ℝ) :=
      calc eLpNorm (fun x ↦ φ (g⁻¹ * x) - φ x) 2 ν
        ≤ eLpNorm (E.indicator fun _ ↦ δ) 2 ν :=
          eLpNorm_mono
            (((hφ_cont.comp (continuous_const_mul g⁻¹)).sub hφ_cont).aestronglyMeasurable) hpt
      _ = ‖δ‖ₑ * (ν E) ^ (1 / ENNReal.toReal (2 : ℝ≥0∞)) :=
          eLpNorm_indicator_const (p := (2 : ℝ≥0∞)) hE_comp.isClosed.measurableSet.nullMeasurableSet
            (by norm_num) ENNReal.ofNat_ne_top
      _ = ENNReal.ofReal δ * (ν E) ^ (1 / 2 : ℝ) := by
          rw [ENNReal.toReal_ofNat, Real.eNorm_eq_ofReal hδ_pos.le]
  have hnorm_le : ‖hardySobolevLeftAction M μ α s g (hφ_mem.toLp φ) - hφ_mem.toLp φ‖ ≤ δ * M_E := by
    rw [Lp.norm_def, eLpNorm_congr_ae hdiff_ae]
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hνE_lt.ne)) hel
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ_pos.le, ← ENNReal.toReal_rpow] at hto
  exact lt_of_le_of_lt hnorm_le hδM_lt

/-- Strong continuity of `hardySobolevLeftAction` when `hardySobolevMeasure` is regular. -/
theorem hardySobolevLeftAction_isStronglyContinuous_of_regular
    [LocallyCompactSpace G] [T2Space G] [NormalSpace G] (M : ModulatedGroup G) (μ : Measure G)
    [μ.IsMulLeftInvariant] (α s : ℝ) [(hardySobolevMeasure M μ α s).Regular] :
    (hardySobolevLeftAction M μ α s).IsStronglyContinuous := by
  let ν := hardySobolevMeasure M μ α s
  have htendsto_one : ∀ f : HardySobolevSpace M μ α s,
      Tendsto (fun g : G ↦ hardySobolevLeftAction M μ α s g f) (𝓝 1) (𝓝 f) := by
    intro f; rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : G)
    obtain ⟨C, hC1, hC⟩ := exists_bound_hardySobolevWeightTranslateBound_of_isCompact M α s hK_comp
    let B : ℝ := Real.sqrt C
    have hB1 : 1 ≤ B := by
      have h1 : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC1
      simpa [B] using Real.sqrt_le_sqrt h1
    let η : ℝ := ε / (3 * (B + 1))
    have hη_pos : 0 < η := div_pos hε (by linarith)
    obtain ⟨φ, hφ_supp, hφ_close, hφ_cont, hφ_mem⟩ :=
      (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top
        (ENNReal.ofReal_pos.mpr hη_pos).ne'
    have hdist_φ : ‖f - hφ_mem.toLp φ‖ ≤ η := by
      rw [Lp.norm_def]
      have hsub_ae : ⇑(f - hφ_mem.toLp φ) =ᵐ[ν] (f : G → ℂ) - φ := by
        filter_upwards [Lp.coeFn_sub f (hφ_mem.toLp φ), MemLp.coeFn_toLp hφ_mem] with x hx1 hx2
        rw [hx1, Pi.sub_apply, Pi.sub_apply, hx2]
      rw [eLpNorm_congr_ae hsub_ae]
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hφ_close
      rwa [ENNReal.toReal_ofReal hη_pos.le] at hto
    have hφ_ev : ∀ᶠ g in 𝓝 (1 : G),
        ‖hardySobolevLeftAction M μ α s g (hφ_mem.toLp φ) - hφ_mem.toLp φ‖ < ε / 3 := by
      filter_upwards [(Metric.tendsto_nhds.mp
        (tendsto_hardySobolevLeftAction_one_of_hasCompactSupport M μ α s hφ_cont hφ_supp hφ_mem))
        (ε / 3) (by linarith)] with g hg; rwa [dist_eq_norm] at hg
    filter_upwards [hK_nhds, hφ_ev] with g hgK hgφ
    rw [dist_eq_norm]
    have hsplit : hardySobolevLeftAction M μ α s g f - f =
        hardySobolevLeftAction M μ α s g (f - hφ_mem.toLp φ) +
        (hardySobolevLeftAction M μ α s g (hφ_mem.toLp φ) - hφ_mem.toLp φ) +
        (hφ_mem.toLp φ - f) := by rw [map_sub]; abel
    have h1 : ‖hardySobolevLeftAction M μ α s g (f - hφ_mem.toLp φ)‖ ≤ B * η :=
      (norm_hardySobolevLeftTranslate_le M μ α s g _).trans
        ((mul_le_mul_of_nonneg_right
          (Real.sqrt_le_sqrt (by exact_mod_cast hC g hgK)) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hdist_φ (by linarith)))
    have h3 : ‖hφ_mem.toLp φ - f‖ ≤ η := by rwa [norm_sub_rev]
    have hBη : (B + 1) * η = ε / 3 := by dsimp only [η]; field_simp [show B + 1 ≠ 0 by linarith]
    rw [hsplit]
    linarith [norm_add_le
        (hardySobolevLeftAction M μ α s g (f - hφ_mem.toLp φ) +
          (hardySobolevLeftAction M μ α s g (hφ_mem.toLp φ) - hφ_mem.toLp φ))
        (hφ_mem.toLp φ - f),
      norm_add_le (hardySobolevLeftAction M μ α s g (f - hφ_mem.toLp φ))
        (hardySobolevLeftAction M μ α s g (hφ_mem.toLp φ) - hφ_mem.toLp φ)]
  intro f; rw [continuous_iff_continuousAt]; intro g₀
  change Tendsto (fun g : G ↦ hardySobolevLeftAction M μ α s g f)
    (𝓝 g₀) (𝓝 (hardySobolevLeftAction M μ α s g₀ f))
  have hcomp : (fun g : G ↦ hardySobolevLeftAction M μ α s g f) =
      (fun h : G ↦ hardySobolevLeftAction M μ α s g₀ (hardySobolevLeftAction M μ α s h f)) ∘
        (fun g : G ↦ g₀⁻¹ * g) := by
    funext g; simp only [Function.comp_apply, ← ContLinAction.act_mul, mul_inv_cancel_left]
  have hmul : Tendsto (fun g : G ↦ g₀⁻¹ * g) (𝓝 g₀) (𝓝 1) := by
    simpa only [inv_mul_cancel] using ((continuous_const_mul g₀⁻¹).continuousAt (x := g₀)).tendsto
  have hact : Tendsto
      (fun h : G ↦ hardySobolevLeftAction M μ α s g₀ (hardySobolevLeftAction M μ α s h f))
      (𝓝 1) (𝓝 (hardySobolevLeftAction M μ α s g₀ f)) :=
    ((hardySobolevLeftAction M μ α s g₀).continuous.tendsto f).comp (htendsto_one f)
  simpa only [← hcomp] using hact.comp hmul

/-- Strong continuity of `hardySobolevLeftAction` on a second-countable locally compact group. -/
theorem hardySobolevLeftAction_isStronglyContinuous [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] (M : ModulatedGroup G) (μ : Measure G) [μ.IsMulLeftInvariant]
    [IsLocallyFiniteMeasure μ] (α s : ℝ) : (hardySobolevLeftAction M μ α s).IsStronglyContinuous :=
  let _ : (hardySobolevMeasure M μ α s).Regular := regular_hardySobolevMeasure M μ α s
  hardySobolevLeftAction_isStronglyContinuous_of_regular M μ α s

/-- Joint continuity `(g, f) ↦ L_g f` of left translation on `HardySobolevSpace`. -/
theorem hardySobolevLeftAction_continuous_uncurry [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] (M : ModulatedGroup G) (μ : Measure G) [μ.IsMulLeftInvariant]
    [IsLocallyFiniteMeasure μ] (α s : ℝ) :
    Continuous (fun p : G × HardySobolevSpace M μ α s ↦
      hardySobolevLeftAction M μ α s p.1 p.2) :=
  (hardySobolevLeftAction M μ α s).continuous_uncurry_of_isUniformlyContinuousOn_compact
    (hardySobolevLeftAction_isStronglyContinuous M μ α s)
    fun _ hK ↦ hardySobolevLeftAction_isUniformlyContinuousOn_of_isCompact M μ α s hK

end LeftAction

/-! ### Section 4: Character multiplication on `HardySobolevSpace` -/

section CharacterMul

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]

/-- Pointwise multiplication by a continuous unitary character preserves `MemLp`. -/
theorem memLp_hardySobolev_mulChar [OpensMeasurableSpace G] (M : ModulatedGroup G) (μ : Measure G)
    (α s : ℝ) (χ : PontryaginDual G) (f : HardySobolevSpace M μ α s) :
    MemLp (fun x ↦ (χ x : ℂ) * f x) 2 (hardySobolevMeasure M μ α s) := by
  have hmeas : AEStronglyMeasurable (fun x ↦ (χ x : ℂ) * f x) (hardySobolevMeasure M μ α s) :=
    (continuous_subtype_val.comp (map_continuous χ)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f)
  rw [memLp_iff, eLpNorm_congr_norm_ae hmeas (Lp.aestronglyMeasurable f)
    (ae_of_all _ fun x ↦ by simp [Circle.norm_coe])]
  exact Lp.eLpNorm_lt_top f

/-- Pointwise multiplication by `χ : PontryaginDual G` as a linear isometry equivalence. -/
noncomputable def hardySobolevMulChar [OpensMeasurableSpace G] (M : ModulatedGroup G)
    (μ : Measure G) (α s : ℝ) (χ : PontryaginDual G) :
    HardySobolevSpace M μ α s ≃ₗᵢ[ℂ] HardySobolevSpace M μ α s where
  toFun f := (memLp_hardySobolev_mulChar M μ α s χ f).toLp (fun x ↦ (χ x : ℂ) * f x)
  invFun f := (memLp_hardySobolev_mulChar M μ α s χ⁻¹ f).toLp (fun x ↦ (χ⁻¹ x : ℂ) * f x)
  map_add' f₁ f₂ := by
    rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_add f₁ f₂] with x hx; rw [hx, Pi.add_apply, Pi.add_apply, mul_add]
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_smul c f] with x hx
    rw [hx, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
  left_inv f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_hardySobolev_mulChar M μ α s χ⁻¹ _),
      MemLp.coeFn_toLp (memLp_hardySobolev_mulChar M μ α s χ f)] with x hx1 hx2
    have hinv : ((χ⁻¹ x : Circle) : ℂ) = ((χ x : Circle) : ℂ)⁻¹ := Circle.coe_inv (χ x)
    rw [hx1, hx2, ← mul_assoc, hinv, inv_mul_cancel₀ (Circle.coe_ne_zero (χ x)), one_mul]
  right_inv f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_hardySobolev_mulChar M μ α s χ _),
      MemLp.coeFn_toLp (memLp_hardySobolev_mulChar M μ α s χ⁻¹ f)] with x hx1 hx2
    have hinv : ((χ⁻¹ x : Circle) : ℂ) = ((χ x : Circle) : ℂ)⁻¹ := Circle.coe_inv (χ x)
    rw [hx1, hx2, ← mul_assoc, hinv, mul_inv_cancel₀ (Circle.coe_ne_zero (χ x)), one_mul]
  norm_map' f := by
    change ‖(memLp_hardySobolev_mulChar M μ α s χ f).toLp (fun x ↦ (χ x : ℂ) * f x)‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]; congr 1
    exact eLpNorm_congr_norm_ae (memLp_hardySobolev_mulChar M μ α s χ f).aestronglyMeasurable
      (Lp.aestronglyMeasurable f) (ae_of_all _ fun x ↦ by simp [Circle.norm_coe])

/-- Pointwise a.e. representative of `hardySobolevMulChar M μ α s χ f`. -/
theorem coeFn_hardySobolevMulChar [OpensMeasurableSpace G] (M : ModulatedGroup G) (μ : Measure G)
    (α s : ℝ) (χ : PontryaginDual G) (f : HardySobolevSpace M μ α s) :
    hardySobolevMulChar M μ α s χ f =ᵐ[hardySobolevMeasure M μ α s] fun x ↦ (χ x : ℂ) * f x :=
  MemLp.coeFn_toLp (memLp_hardySobolev_mulChar M μ α s χ f)

/-- Multiplication by the trivial character `1` is the identity on `HardySobolevSpace`. -/
@[simp] theorem hardySobolevMulChar_one [OpensMeasurableSpace G] (M : ModulatedGroup G)
    (μ : Measure G) (α s : ℝ) (f : HardySobolevSpace M μ α s) :
    hardySobolevMulChar M μ α s 1 f = f := by
  apply Lp.ext
  filter_upwards [coeFn_hardySobolevMulChar M μ α s 1 f] with x hx; simpa using hx

/-- Character multiplication respects multiplication in `PontryaginDual G`. -/
@[simp] theorem hardySobolevMulChar_mul [OpensMeasurableSpace G] (M : ModulatedGroup G)
    (μ : Measure G) (α s : ℝ) (χ₁ χ₂ : PontryaginDual G) (f : HardySobolevSpace M μ α s) :
    hardySobolevMulChar M μ α s (χ₁ * χ₂) f =
      hardySobolevMulChar M μ α s χ₁ (hardySobolevMulChar M μ α s χ₂ f) := by
  apply Lp.ext
  filter_upwards [coeFn_hardySobolevMulChar M μ α s (χ₁ * χ₂) f,
    coeFn_hardySobolevMulChar M μ α s χ₁ (hardySobolevMulChar M μ α s χ₂ f),
    coeFn_hardySobolevMulChar M μ α s χ₂ f] with x hx12 hx1 hx2
  rw [hx12, hx1, hx2]
  have hmul : (((χ₁ * χ₂) x : Circle) : ℂ) = (χ₁ x : ℂ) * (χ₂ x : ℂ) := Circle.coe_mul (χ₁ x) (χ₂ x)
  rw [hmul, mul_assoc]

/-- The inverse of `hardySobolevMulChar` at `χ` is multiplication by `χ⁻¹`. -/
@[simp] theorem hardySobolevMulChar_symm [OpensMeasurableSpace G] (M : ModulatedGroup G)
    (μ : Measure G) (α s : ℝ) (χ : PontryaginDual G) :
    (hardySobolevMulChar M μ α s χ).symm = hardySobolevMulChar M μ α s χ⁻¹ := by ext f; rfl

/-- Intertwining law `L_g (M_χ f) = (χ g)⁻¹ • M_χ (L_g f)` on `HardySobolevSpace`. -/
theorem hardySobolevLeftAction_hardySobolevMulChar [BorelSpace G] (M : ModulatedGroup G)
    (μ : Measure G) [μ.IsMulLeftInvariant] (α s : ℝ) (g : G) (χ : PontryaginDual G)
    (f : HardySobolevSpace M μ α s) :
    hardySobolevLeftAction M μ α s g (hardySobolevMulChar M μ α s χ f) =
      (((χ g)⁻¹ : Circle) : ℂ) •
        hardySobolevMulChar M μ α s χ (hardySobolevLeftAction M μ α s g f) := by
  apply Lp.ext; rw [hardySobolevLeftAction_apply]
  filter_upwards [coeFn_hardySobolevLeftTranslate M μ α s g (hardySobolevMulChar M μ α s χ f),
    QuasiMeasurePreserving.ae_eq_comp
      (quasiMeasurePreserving_mulLeft_inv_hardySobolevMeasure M μ α s g)
      (coeFn_hardySobolevMulChar M μ α s χ f),
    Lp.coeFn_smul (((χ g)⁻¹ : Circle) : ℂ)
      (hardySobolevMulChar M μ α s χ (hardySobolevLeftTranslate M μ α s g f)),
    coeFn_hardySobolevMulChar M μ α s χ (hardySobolevLeftTranslate M μ α s g f),
    coeFn_hardySobolevLeftTranslate M μ α s g f] with x hx1 hx2 hx3 hx4 hx5
  dsimp only [Function.comp_apply] at hx2
  rw [hx1, hx2, hx3, Pi.smul_apply, hx4, hx5, smul_eq_mul]
  have hχ : (χ (g⁻¹ * x) : ℂ) = ((χ g)⁻¹ : Circle) * (χ x : ℂ) := by
    rw [map_mul, map_inv]; exact Circle.coe_mul (χ g)⁻¹ (χ x)
  rw [hχ, mul_assoc]

end CharacterMul

/-! ### Section 5: Concrete check on `Circle × ℝ≥0ˣ` -/

section ConcreteCircleProdPosReal

/-- `ℝ≥0ˣ` is a Borel space with its canonical subspace measurable structure from `ℝ≥0`. -/
scoped instance instBorelSpaceNNRealUnits : BorelSpace ℝ≥0ˣ := by
  refine ⟨?_⟩
  have hind : IsInducing (Units.val : ℝ≥0ˣ → ℝ≥0) := (Units.isEmbedding_val₀ (G₀ := ℝ≥0)).isInducing
  change MeasurableSpace.comap (Units.val : ℝ≥0ˣ → ℝ≥0) inferInstance = borel ℝ≥0ˣ
  rw [BorelSpace.measurable_eq (α := ℝ≥0), ← borel_comap, hind.eq_induced]

/-- `ℝ≥0ˣ` is second countable. -/
scoped instance instSecondCountableTopologyNNRealUnits : SecondCountableTopology ℝ≥0ˣ :=
  (Units.isEmbedding_val₀ (G₀ := ℝ≥0)).isInducing.secondCountableTopology

open scoped PaperLib.SchwartzBruhat

/-- Exponential homeomorphism `t ↦ exp t` from `ℝ` onto `ℝ≥0ˣ`. -/
@[expose] noncomputable def expNNRealUnitsHomeomorph : ℝ ≃ₜ ℝ≥0ˣ where
  toFun t := Units.mk0 (⟨Real.exp t, (Real.exp_pos t).le⟩ : ℝ≥0)
    (fun h ↦ (Real.exp_pos t).ne' (congrArg NNReal.toReal h))
  invFun u := Real.log (u : ℝ)
  left_inv t := Real.log_exp t
  right_inv u := by
    apply Units.ext; apply NNReal.coe_injective
    exact Real.exp_log (NNReal.coe_pos.mpr (Units.ne_zero u).bot_lt)
  continuous_toFun :=
    (Units.isEmbedding_val₀ (G₀ := ℝ≥0)).continuous_iff.mpr (Real.continuous_exp.subtype_mk _)
  continuous_invFun :=
    (NNReal.continuous_coe.comp Units.continuous_val).log fun u ↦
      (NNReal.coe_pos.mpr (Units.ne_zero u).bot_lt).ne'

/-- Forward evaluation of `expNNRealUnitsHomeomorph`. -/
@[simp] theorem expNNRealUnitsHomeomorph_apply (t : ℝ) :
    ((expNNRealUnitsHomeomorph t : ℝ≥0ˣ) : ℝ) = Real.exp t := rfl

/-- Inverse evaluation of `expNNRealUnitsHomeomorph`. -/
@[simp] theorem expNNRealUnitsHomeomorph_symm_apply (u : ℝ≥0ˣ) :
    expNNRealUnitsHomeomorph.symm u = Real.log (u : ℝ) := rfl

/-- Multiplicative Haar measure on `ℝ≥0ˣ` obtained by pushing forward Lebesgue measure on `ℝ`. -/
noncomputable def posRealHaarMeasure : Measure ℝ≥0ˣ := Measure.map expNNRealUnitsHomeomorph volume

/-- Definitional characterization of `posRealHaarMeasure`. -/
theorem posRealHaarMeasure_def :
    posRealHaarMeasure = Measure.map expNNRealUnitsHomeomorph volume := by rfl

/-- `posRealHaarMeasure` is a Haar measure on `ℝ≥0ˣ`. -/
instance isHaarMeasure_posRealHaarMeasure : posRealHaarMeasure.IsHaarMeasure where
  map_mul_left_eq_self u := by
    unfold posRealHaarMeasure
    rw [Measure.map_map (continuous_const_mul u).measurable
      expNNRealUnitsHomeomorph.continuous.measurable]
    have hcomp : ((u * ·) ∘ expNNRealUnitsHomeomorph) =
        expNNRealUnitsHomeomorph ∘ (Real.log (u : ℝ) + ·) := by
      funext t; apply Units.ext; apply NNReal.coe_injective
      change (u : ℝ) * Real.exp t = Real.exp (Real.log (u : ℝ) + t)
      rw [Real.exp_add, Real.exp_log (NNReal.coe_pos.mpr (Units.ne_zero u).bot_lt)]
    rw [hcomp, ← Measure.map_map expNNRealUnitsHomeomorph.continuous.measurable
      (continuous_const_add _).measurable, map_add_left_eq_self volume (Real.log (u : ℝ))]
  lt_top_of_isCompact K hK := by
    unfold posRealHaarMeasure
    have hmeas := expNNRealUnitsHomeomorph.continuous.measurable.aemeasurable (μ := volume)
    rw [Measure.map_apply_of_aemeasurable hmeas hK.isClosed.measurableSet]
    exact (expNNRealUnitsHomeomorph.isCompact_preimage.mpr hK).measure_lt_top
  open_pos U hU hne := by
    unfold posRealHaarMeasure
    rw [Measure.map_apply expNNRealUnitsHomeomorph.continuous.measurable hU.measurableSet]
    exact (hU.preimage expNNRealUnitsHomeomorph.continuous).measure_ne_zero volume
      (hne.preimage expNNRealUnitsHomeomorph.surjective)

/-- Explicit product Haar measure `(TauCeti.haarProb Circle).prod posRealHaarMeasure`. -/
noncomputable def circleProdPosRealHaar : Measure (Circle × ℝ≥0ˣ) :=
  (TauCeti.haarProb Circle).prod posRealHaarMeasure

/-- Definitional characterization of `circleProdPosRealHaar`. -/
theorem circleProdPosRealHaar_def :
    circleProdPosRealHaar = (TauCeti.haarProb Circle).prod posRealHaarMeasure := by rfl

/-- `circleProdPosRealHaar` is a Haar measure on `Circle × ℝ≥0ˣ`. -/
instance isHaarMeasure_circleProdPosRealHaar : circleProdPosRealHaar.IsHaarMeasure := by
  unfold circleProdPosRealHaar; infer_instance

/-- Smooth-weight equivalence on `Circle × ℝ≥0ˣ` with `ModulatedGroup.ofProdCompact Circle`. -/
noncomputable def circleProdPosRealEquivSmooth (α s : ℝ) :
    HardySobolevSpace (ModulatedGroup.ofProdCompact Circle) circleProdPosRealHaar α s ≃L[ℂ]
      HardySobolevSmoothSpace (ModulatedGroup.ofProdCompact Circle) circleProdPosRealHaar α s :=
  hardySobolevEquivSmooth (ModulatedGroup.ofProdCompact Circle) circleProdPosRealHaar α s

/-- Definitional characterization of `circleProdPosRealEquivSmooth`. -/
theorem circleProdPosRealEquivSmooth_def (α s : ℝ) :
    circleProdPosRealEquivSmooth α s =
      hardySobolevEquivSmooth (ModulatedGroup.ofProdCompact Circle) circleProdPosRealHaar α s := by
  rfl

/-- Strong continuity of left translation on `Circle × ℝ≥0ˣ` with `circleProdPosRealHaar`. -/
theorem circleProdPosRealLeftAction_isStronglyContinuous (α s : ℝ) :
    ContLinAction.IsStronglyContinuous
      (hardySobolevLeftAction (ModulatedGroup.ofProdCompact Circle) circleProdPosRealHaar α s) :=
  hardySobolevLeftAction_isStronglyContinuous
    (ModulatedGroup.ofProdCompact Circle) circleProdPosRealHaar α s

/-- Strong continuity of left translation on `Circle × ℝ≥0ˣ` with Mathlib's `Measure.haar`. -/
theorem circleProdPosRealHaarLeftAction_isStronglyContinuous (α s : ℝ) :
    ContLinAction.IsStronglyContinuous
      (hardySobolevLeftAction (ModulatedGroup.ofProdCompact Circle) Measure.haar α s) :=
  hardySobolevLeftAction_isStronglyContinuous
    (ModulatedGroup.ofProdCompact Circle) Measure.haar α s

/-- Uniform continuity of left translation on compact subsets of `Circle × ℝ≥0ˣ`. -/
theorem circleProdPosRealLeftAction_isUniformlyContinuousOn (α s : ℝ) {K : Set (Circle × ℝ≥0ˣ)}
    (hK : IsCompact K) :
    ContLinAction.IsUniformlyContinuousOn
      (hardySobolevLeftAction (ModulatedGroup.ofProdCompact Circle) circleProdPosRealHaar α s) K :=
  hardySobolevLeftAction_isUniformlyContinuousOn_of_isCompact
    (ModulatedGroup.ofProdCompact Circle) circleProdPosRealHaar α s hK

end ConcreteCircleProdPosReal


/-! ### Section 6: Canonical product Haar measure and rapid-decay `L²` embedding -/

section ModulatedHaar

open scoped PaperLib.SchwartzBruhat

private noncomputable def splittingHomeomorph {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (M : ModulatedGroup G) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ M.moduleHom) : (M.unitSubgroup × ℝ) ≃ₜ G :=
  ((Homeomorph.refl M.unitSubgroup).prodCongr expNNRealUnitsHomeomorph).trans
    (M.splitEquiv τ hτ).toHomeomorph.symm

private lemma splittingHomeomorph_apply {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (M : ModulatedGroup G) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ M.moduleHom) (p : M.unitSubgroup × ℝ) :
    splittingHomeomorph M τ hτ p = (p.1 : G) * τ (expNNRealUnitsHomeomorph p.2) :=
  M.splitEquiv_symm_apply τ hτ (p.1, expNNRealUnitsHomeomorph p.2)

private lemma rapidDecay_pointwise_bound {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (M : ModulatedGroup G) {α s C : ℝ} {m : ℕ} (hm : s / 4 + 1 ≤ (m : ℝ))
    {φ : G → ℂ} (hbound : ∀ g : G, ‖φ g‖ * max ((M.moduleHom g : ℝ) ^ (-α))
      ((M.moduleHom g : ℝ) ^ α) * (1 + (Real.log (M.moduleHom g : ℝ)) ^ 2) ^ m ≤ C) (g : G) :
    ‖φ g‖ ^ 2 * hardySobolevWeight M α s g ≤
      C ^ 2 * (1 + (Real.log (M.moduleHom g : ℝ)) ^ 2)⁻¹ := by
  set r : ℝ := (M.moduleHom g : ℝ)
  set w : ℝ := 1 + (Real.log r) ^ 2
  have hpos : 0 < r := moduleHom_coe_pos M g
  have hw1 : 1 ≤ w := le_add_of_nonneg_right (sq_nonneg _)
  have hwp : 0 < w := by positivity
  have hsq1 : (r ^ (-α)) ^ 2 = r ^ (-2 * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; ring_nf
  have hsq2 : (r ^ α) ^ 2 = r ^ (2 * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; ring_nf
  have hmax_sq : max (r ^ (-2 * α)) (r ^ (2 * α)) = (max (r ^ (-α)) (r ^ α)) ^ 2 := by
    rw [← hsq1, ← hsq2]
    rcases le_total (r ^ (-α)) (r ^ α) with hle | hle
    · rw [max_eq_right hle, max_eq_right (pow_le_pow_left₀ (Real.rpow_nonneg hpos.le _) hle 2)]
    · rw [max_eq_left hle, max_eq_left (pow_le_pow_left₀ (Real.rpow_nonneg hpos.le _) hle 2)]
  have hsq : (‖φ g‖ * max (r ^ (-α)) (r ^ α)) ^ 2 * w ^ (2 * m) ≤ C ^ 2 := by
    calc (‖φ g‖ * max (r ^ (-α)) (r ^ α)) ^ 2 * w ^ (2 * m)
        = (‖φ g‖ * max (r ^ (-α)) (r ^ α) * w ^ m) ^ 2 := by
          rw [mul_pow (‖φ g‖ * max (r ^ (-α)) (r ^ α)) (w ^ m) 2, ← pow_mul, mul_comm m 2]
      _ ≤ C ^ 2 := pow_le_pow_left₀ (by positivity) (hbound g) 2
  have hprod : ‖φ g‖ ^ 2 * max (r ^ (-2 * α)) (r ^ (2 * α)) ≤ C ^ 2 * w ^ (-(2 * (m : ℝ))) := by
    rw [hmax_sq, ← mul_pow]
    refine ((le_div_iff₀ (pow_pos hwp _)).mpr hsq).trans_eq ?_
    rw [div_eq_mul_inv, Real.rpow_neg hwp.le]; norm_cast
  rw [hardySobolevWeight_def]
  calc ‖φ g‖ ^ 2 * (max (r ^ (-2 * α)) (r ^ (2 * α)) * w ^ (s / 2))
      = (‖φ g‖ ^ 2 * max (r ^ (-2 * α)) (r ^ (2 * α))) * w ^ (s / 2) := by ring
    _ ≤ (C ^ 2 * w ^ (-(2 * (m : ℝ)))) * w ^ (s / 2) :=
      mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg hwp.le _)
    _ = C ^ 2 * w ^ (s / 2 - 2 * (m : ℝ)) := by rw [mul_assoc, ← Real.rpow_add hwp]; ring_nf
    _ ≤ C ^ 2 * w ^ (-1 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hw1 (by linarith)) (sq_nonneg C)
    _ = C ^ 2 * w⁻¹ := by rw [Real.rpow_neg_one]

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- The canonical product Haar measure on a modulated group `(G, M)` with continuous homomorphic
section `τ : ℝ≥0ˣ →ₜ* G`, defined as the pushforward of `TauCeti.haarProb M.unitSubgroup × volume`
along `(k, u) ↦ k * τ (expNNRealUnitsHomeomorph u)`. -/
noncomputable def modulatedHaar (M : ModulatedGroup G) (τ : ℝ≥0ˣ →ₜ* G) : Measure G :=
  ((TauCeti.haarProb M.unitSubgroup).prod (MeasureTheory.volume : Measure ℝ)).map
    fun p ↦ (p.1 : G) * τ (expNNRealUnitsHomeomorph p.2)

/-- Definitional characterization of `modulatedHaar`. -/
theorem modulatedHaar_def (M : ModulatedGroup G) (τ : ℝ≥0ˣ →ₜ* G) :
    modulatedHaar M τ =
      ((TauCeti.haarProb M.unitSubgroup).prod (MeasureTheory.volume : Measure ℝ)).map
        fun p ↦ (p.1 : G) * τ (expNNRealUnitsHomeomorph p.2) := by rfl

/-- `modulatedHaar M τ` is a Haar measure on `G` when `τ` is a right inverse of
`M.moduleHom`. -/
theorem isHaarMeasure_modulatedHaar [T2Space G] (M : ModulatedGroup G) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ M.moduleHom) : (modulatedHaar M τ).IsHaarMeasure := by
  let ν : Measure (M.unitSubgroup × ℝ) :=
    (TauCeti.haarProb M.unitSubgroup).prod (MeasureTheory.volume : Measure ℝ)
  let e : (M.unitSubgroup × ℝ) ≃ₜ G := splittingHomeomorph M τ hτ
  have he_fun : (e : M.unitSubgroup × ℝ → G) =
      fun p ↦ (p.1 : G) * τ (expNNRealUnitsHomeomorph p.2) :=
    funext (splittingHomeomorph_apply M τ hτ)
  have he_meas : Measurable e := e.continuous.measurable
  have hmod_eq : modulatedHaar M τ = ν.map e := by rw [modulatedHaar_def, ← he_fun]
  have hmul (g : G) (p : M.unitSubgroup × ℝ) :
      g * e p = e ((M.splitEquiv τ hτ g).1 * p.1, Real.log (M.moduleHom g : ℝ) + p.2) := by
    rw [splittingHomeomorph_apply, splittingHomeomorph_apply, Subgroup.coe_mul,
      M.coe_splitEquiv_fst]
    have hexp_add : expNNRealUnitsHomeomorph (Real.log (M.moduleHom g : ℝ) + p.2) =
        M.moduleHom g * expNNRealUnitsHomeomorph p.2 := by
      apply Units.ext; apply NNReal.coe_injective
      change Real.exp (Real.log (M.moduleHom g : ℝ) + p.2) = (M.moduleHom g : ℝ) * Real.exp p.2
      rw [Real.exp_add, Real.exp_log (moduleHom_coe_pos M g)]
    rw [hexp_add, map_mul]
    symm
    calc g * (τ (M.moduleHom g))⁻¹ * (p.1 : G) *
          (τ (M.moduleHom g) * τ (expNNRealUnitsHomeomorph p.2))
        = (g * (τ (M.moduleHom g))⁻¹ * τ (M.moduleHom g)) *
            ((p.1 : G) * τ (expNNRealUnitsHomeomorph p.2)) := by
          simp only [mul_assoc, mul_left_comm (p.1 : G) (τ (M.moduleHom g))]
      _ = g * ((p.1 : G) * τ (expNNRealUnitsHomeomorph p.2)) := by rw [inv_mul_cancel_right]
  have _ : IsFiniteMeasureOnCompacts (modulatedHaar M τ) := ⟨fun K hK ↦ by
    rw [hmod_eq, Measure.map_apply he_meas hK.measurableSet]
    exact (e.symm.isCompact_image.mpr hK).measure_lt_top.trans_eq' (by
      congr 1; ext p; simp [e.symm_apply_eq])⟩
  have _ : Measure.IsOpenPosMeasure (modulatedHaar M τ) := ⟨fun U hU ⟨g, hg⟩ ↦ by
    rw [hmod_eq, Measure.map_apply he_meas hU.measurableSet]
    exact (hU.preimage e.continuous).measure_ne_zero ν
      ⟨e.symm g, by simpa [e.apply_symm_apply] using hg⟩⟩
  have _ : Measure.IsMulLeftInvariant (modulatedHaar M τ) := ⟨fun g ↦ by
    have hmul_meas : Measurable (fun x : G ↦ g * x) := (continuous_const_mul g).measurable
    rw [hmod_eq, Measure.map_map hmul_meas he_meas]
    let φ : M.unitSubgroup × ℝ → M.unitSubgroup × ℝ :=
      fun p ↦ ((M.splitEquiv τ hτ g).1 * p.1, Real.log (M.moduleHom g : ℝ) + p.2)
    have hφ_meas : Measurable φ :=
      (((continuous_const_mul _).comp continuous_fst).prodMk
        ((continuous_const_add _).comp continuous_snd)).measurable
    rw [show (fun x : G ↦ g * x) ∘ e =
      e ∘ φ from funext (hmul g), ← Measure.map_map he_meas hφ_meas]
    congr 1
    exact ((measurePreserving_mul_left (TauCeti.haarProb M.unitSubgroup)
        (M.splitEquiv τ hτ g).1).prod
      (measurePreserving_add_left (MeasureTheory.volume : Measure ℝ)
        (Real.log (M.moduleHom g : ℝ)))).map_eq⟩
  exact ⟨⟩

/-- Explicit `L²` embedding criterion: for any Haar measure `μ` on `G` and any `m : ℕ` with
`s / 4 + 1 ≤ m`, every continuous function `φ : G → ℂ` with pointwise rapid decay
`‖φ g‖ · max(|g|^{-α}, |g|^{α}) · (1 + (log |g|)^2)^m ≤ C` belongs to
`L²(hardySobolevMeasure M μ α s)` with `eLpNorm` bounded by `K · C` for a constant `K ≥ 0`
independent of `φ` and `C`. -/
theorem exists_hardySobolev_eLpNorm_bound [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] (M : ModulatedGroup G) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ M.moduleHom) (μ : Measure G) [μ.IsHaarMeasure] (α s : ℝ)
    (m : ℕ) (hm : s / 4 + 1 ≤ (m : ℝ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (φ : G → ℂ), Continuous φ → ∀ (C : ℝ), 0 ≤ C →
      (∀ g : G, ‖φ g‖ * max ((M.moduleHom g : ℝ) ^ (-α)) ((M.moduleHom g : ℝ) ^ α) *
        (1 + (Real.log (M.moduleHom g : ℝ)) ^ 2) ^ m ≤ C) →
      MemLp φ 2 (hardySobolevMeasure M μ α s) ∧
        eLpNorm φ 2 (hardySobolevMeasure M μ α s) ≤ ENNReal.ofReal (K * C) := by
  have _ : (modulatedHaar M τ).IsHaarMeasure := isHaarMeasure_modulatedHaar M τ hτ
  let c : ℝ≥0 := Measure.haarScalarFactor μ (modulatedHaar M τ)
  have hμ : μ = (c : ℝ≥0∞) • modulatedHaar M τ :=
    Measure.isMulLeftInvariant_eq_smul μ (modulatedHaar M τ)
  refine ⟨Real.sqrt ((c : ℝ) * Real.pi), Real.sqrt_nonneg _, fun φ hφ C hC hbound ↦ ?_⟩
  have hw_meas : Measurable fun g : G ↦ ENNReal.ofReal (hardySobolevWeight M α s g) :=
    (measurable_hardySobolevWeight M α s).ennreal_ofReal
  have hφ_aesm : AEStronglyMeasurable φ (hardySobolevMeasure M μ α s) := hφ.aestronglyMeasurable
  have hlint : ∫⁻ g, ‖φ g‖ₑ ^ (2 : ℝ) ∂hardySobolevMeasure M μ α s ≤
      ENNReal.ofReal ((c : ℝ) * Real.pi * C ^ 2) := by
    have hfun_meas : Measurable fun g : G ↦ ‖φ g‖ₑ ^ (2 : ℝ) :=
      (hφ.eNorm.measurable).pow_const (2 : ℝ)
    rw [hardySobolevMeasure_def, lintegral_withDensity_eq_lintegral_mul μ hw_meas hfun_meas,
      hμ, lintegral_smul_measure]
    have hmod_le :
        ∫⁻ g, ENNReal.ofReal (hardySobolevWeight M α s g) * ‖φ g‖ₑ ^ (2 : ℝ) ∂modulatedHaar M τ ≤
          ENNReal.ofReal (Real.pi * C ^ 2) := by
      have hmeas_prod :
          Measurable fun g : G ↦
            ENNReal.ofReal (hardySobolevWeight M α s g) * ‖φ g‖ₑ ^ (2 : ℝ) :=
        hw_meas.mul hfun_meas
      have he_meas : Measurable (fun p : M.unitSubgroup × ℝ ↦
          (p.1 : G) * τ (expNNRealUnitsHomeomorph p.2)) :=
        ((continuous_subtype_val.comp continuous_fst).mul
          (τ.continuous.comp (expNNRealUnitsHomeomorph.continuous.comp continuous_snd))).measurable
      rw [modulatedHaar_def, lintegral_map hmeas_prod he_meas]
      have hpoint_enn : ∀ p : M.unitSubgroup × ℝ,
          ENNReal.ofReal (hardySobolevWeight M α s
              ((p.1 : G) * τ (expNNRealUnitsHomeomorph p.2))) *
            ‖φ ((p.1 : G) * τ (expNNRealUnitsHomeomorph p.2))‖ₑ ^ (2 : ℝ) ≤
              ENNReal.ofReal (C ^ 2 * (1 + p.2 ^ 2)⁻¹) := fun p ↦ by
        set g : G := (p.1 : G) * τ (expNNRealUnitsHomeomorph p.2)
        have hmod_g : (M.moduleHom g : ℝ) = Real.exp p.2 := by
          simp [g, map_mul, M.mem_unitSubgroup_iff.mp p.1.2, hτ _]
        have hlog : Real.log (M.moduleHom g : ℝ) = p.2 := by rw [hmod_g, Real.log_exp]
        have hsq_enn : ‖φ g‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖φ g‖ ^ 2) := by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (φ g)) (by norm_num),
            Real.rpow_two]
        rw [hsq_enn, ← ENNReal.ofReal_mul (hardySobolevWeight_pos M α s g).le, mul_comm, ← hlog]
        exact ENNReal.ofReal_le_ofReal (rapidDecay_pointwise_bound M hm hbound g)
      calc
        ∫⁻ p, ENNReal.ofReal (hardySobolevWeight M α s
              ((p.1 : G) * τ (expNNRealUnitsHomeomorph p.2))) *
            ‖φ ((p.1 : G) * τ (expNNRealUnitsHomeomorph p.2))‖ₑ ^ (2 : ℝ)
            ∂(TauCeti.haarProb M.unitSubgroup).prod volume
            ≤ ∫⁻ p, ENNReal.ofReal (C ^ 2 * (1 + p.2 ^ 2)⁻¹)
                ∂(TauCeti.haarProb M.unitSubgroup).prod volume := lintegral_mono hpoint_enn
        _ = ∫⁻ _h : M.unitSubgroup, ∫⁻ u : ℝ, ENNReal.ofReal (C ^ 2 * (1 + u ^ 2)⁻¹) ∂volume
              ∂TauCeti.haarProb M.unitSubgroup :=
          lintegral_prod _ <| (measurable_const.mul
            ((measurable_const.add (measurable_snd.pow_const 2)).inv)).ennreal_ofReal.aemeasurable
        _ = ∫⁻ u : ℝ, ENNReal.ofReal (C ^ 2 * (1 + u ^ 2)⁻¹) ∂volume := by
          rw [lintegral_const, measure_univ, mul_one]
        _ = ENNReal.ofReal (∫ u : ℝ, C ^ 2 * (1 + u ^ 2)⁻¹ ∂volume) :=
          (ofReal_integral_eq_lintegral_ofReal (integrable_inv_one_add_sq.const_mul (C ^ 2))
            (Eventually.of_forall fun _ ↦ by positivity)).symm
        _ = ENNReal.ofReal (Real.pi * C ^ 2) := by
          rw [integral_const_mul, integral_univ_inv_one_add_sq, mul_comm]
    calc
      (c : ℝ≥0∞) * ∫⁻ g, ENNReal.ofReal (hardySobolevWeight M α s g) * ‖φ g‖ₑ ^ (2 : ℝ)
          ∂modulatedHaar M τ ≤ (c : ℝ≥0∞) * ENNReal.ofReal (Real.pi * C ^ 2) :=
        mul_le_mul_right hmod_le (c : ℝ≥0∞)
      _ = ENNReal.ofReal ((c : ℝ) * Real.pi * C ^ 2) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg c), mul_assoc]
  have help_le : eLpNorm φ 2 (hardySobolevMeasure M μ α s) ≤
      ENNReal.ofReal (Real.sqrt ((c : ℝ) * Real.pi) * C) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hφ_aesm,
      ENNReal.toReal_ofNat]
    refine (ENNReal.rpow_le_rpow hlint (by positivity)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hC]
  exact ⟨help_le.trans_lt ENNReal.ofReal_lt_top, help_le⟩

end ModulatedHaar

end PaperLib.SchwartzBruhat
