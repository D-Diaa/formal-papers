/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.RealLineEnergy
public import Mathlib.Analysis.Normed.Lp.ProdLp

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Whole-Line Asymptotic Sobolev Spaces

Building on `PaperLib.Analysis.Sobolev.RealLineEnergy`, this module develops the one-ended and
two-ended asymptotic Sobolev Banach spaces `E₁` (`MeasureTheory.AsymptoticSobolev1`) and `E₂`
(`MeasureTheory.AsymptoticSobolev2`) of real-line finite-energy functions with spatial limits at
`+∞` and `±∞`:

1. **Euclidean parameter spaces and cutoff presentations**: `SobolevAsymp1 = H¹(ℝ) ×ₗ₂ ℝ` and
   `SobolevAsymp2 = H¹(ℝ) ×ₗ₂ (ℝ ×ₗ₂ ℝ)` with `‖x‖² = ‖x.fst‖² + |x.snd.fst|² + |x.snd.snd|²`
   (`SobolevAsymp2.norm_sq_eq`), together with `h1ToEnergy`, `asympMap1`, and `asympMap2`.
2. **Cutoff independence and `L²`-tail characterizations**: boundary limits, injectivity, cutoff
   independence (`range_asympMap1_eq`, `range_asympMap2_eq`), and `L²((0, ∞))` / `L²((-∞, 0])`
   characterizations (`mem_range_asympMap1_iff`, `mem_range_asympMap2_iff`).
3. **Asymptotic Sobolev Banach spaces (`AsymptoticSobolev1`, `AsymptoticSobolev2`)**: Banach space
   structures, isometric equivalences `equivSobolevAsymp1` and `equivSobolevAsymp2`, continuous
   inclusions (`toEnergy`, `toBCF`, `dx`), boundary-limit functionals (`limitAtTop`, `limitAtBot`),
   isometries (`ofH1`, `toAsymptoticSobolev2`), tail constructors (`mkOfTail`), bounded-displacement
   composition constructors (`ofCompBoundedDisp`), and strict-inclusion witnesses.

## Main declarations

* `MeasureTheory.SobolevAsymp1`, `MeasureTheory.SobolevAsymp2`,
  `MeasureTheory.SobolevAsymp1.norm_sq_eq`, `MeasureTheory.SobolevAsymp2.norm_sq_eq`
* `MeasureTheory.h1ToEnergy`, `MeasureTheory.asympMap1`, `MeasureTheory.asympMap2`,
  `MeasureTheory.range_asympMap1_eq`, `MeasureTheory.range_asympMap2_eq`,
  `MeasureTheory.mem_range_asympMap1_iff`, `MeasureTheory.mem_range_asympMap2_iff`
* `MeasureTheory.AsymptoticSobolev1`, `MeasureTheory.AsymptoticSobolev2`,
  `MeasureTheory.toAsymptoticSobolev2`, `MeasureTheory.norm_toAsymptoticSobolev2`,
  `MeasureTheory.AsymptoticSobolev1.ofCompBoundedDisp`,
  `MeasureTheory.AsymptoticSobolev2.ofCompBoundedDisp`
* `MeasureTheory.exists_mem_asymptoticSobolev2_not_h1`,
  `MeasureTheory.exists_mem_realLineEnergySpace_not_asymptoticSobolev2`
-/

public section

noncomputable section

open BoundedContinuousFunction ContinuousLinearMap Filter Metric Set TauCeti
  TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval NNReal Topology
  ZeroAtInfty

namespace MeasureTheory

local instance instFactOneLeTwoAsymptoticSobolev : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

local instance instFactOneLeTopAsymptoticSobolev : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩

/-! ### Section 1: Euclidean parameter spaces and cutoff presentations -/

/-- One-ended asymptotic parameter space `H¹(ℝ) ×ₗ₂ ℝ` equipped with the Euclidean product norm
`‖y‖ ^ 2 = ‖y.fst‖ ^ 2 + |y.snd| ^ 2`. -/
abbrev SobolevAsymp1 := WithLp 2 (W1p (volume : Measure ℝ) ⊤ 2 × ℝ)

/-- Two-ended asymptotic parameter space `H¹(ℝ) ×ₗ₂ ℝ²` equipped with the Euclidean product norm
`‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + |x.snd.fst| ^ 2 + |x.snd.snd| ^ 2`. -/
abbrev SobolevAsymp2 := WithLp 2 (W1p (volume : Measure ℝ) ⊤ 2 × WithLp 2 (ℝ × ℝ))

/-- Squared Euclidean norm formula on `SobolevAsymp1`: `‖y‖ ^ 2 = ‖y.fst‖ ^ 2 + |y.snd| ^ 2`. -/
theorem SobolevAsymp1.norm_sq_eq (y : SobolevAsymp1) :
    ‖y‖ ^ 2 = ‖y.fst‖ ^ 2 + |y.snd| ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs]

/-- Squared Euclidean norm formula on `SobolevAsymp2`:
`‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + |x.snd.fst| ^ 2 + |x.snd.snd| ^ 2`. -/
theorem SobolevAsymp2.norm_sq_eq (x : SobolevAsymp2) :
    ‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + |x.snd.fst| ^ 2 + |x.snd.snd| ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
    Real.norm_eq_abs, Real.norm_eq_abs, add_assoc]

private lemma memLp_deriv_chiPlus (χ : CutoffPair) :
    MemLp (deriv χ.chiPlus) 2 (volume : Measure ℝ) :=
  ((χ.contDiff_chiPlus.of_le (by simp)).continuous_deriv le_rfl).memLp_of_hasCompactSupport
    χ.hasCompactSupport_deriv_chiPlus

private lemma memLp_deriv_chiMinus (χ : CutoffPair) :
    MemLp (deriv χ.chiMinus) 2 (volume : Measure ℝ) :=
  ((χ.contDiff_chiMinus.of_le (by simp)).continuous_deriv le_rfl).memLp_of_hasCompactSupport
    χ.hasCompactSupport_deriv_chiMinus

/-- Continuous linear embedding `H¹(ℝ) →L[ℝ] RealLineEnergySpace` via `h1ContinuousRep`. -/
def h1ToEnergy : W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] RealLineEnergySpace :=
  have htop : (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ) := by
    rw [Opens.coe_top, Measure.restrict_univ]
  let castL2 : Lp ℝ 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) →L[ℝ]
      Lp ℝ 2 (volume : Measure ℝ) :=
    (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) htop).toLinearIsometry.toContinuousLinearMap
  have hw_cast (u : W1p (volume : Measure ℝ) ⊤ 2) :
      HasWeakLineDerivOn (volume : Measure ℝ) ⊤ ((h1ContinuousRep u).toBCF : ℝ → ℝ)
        (castL2 (W1p.gradient u) : ℝ → ℝ) 1 :=
    ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn 1).congr_ae
      (ae_restrict_of_ae (h1ContinuousRep_ae_eq u).symm) |>.congr_ae_deriv
      (Eventually.of_forall fun x ↦ by
        simp only [innerSL_apply_apply, RCLike.inner_apply, conj_trivial, one_mul]
        exact (coeFn_castLpₗᵢ htop (W1p.gradient u) x).symm)
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨(h1ContinuousRep u).toBCF, castL2 (W1p.gradient u), hw_cast u⟩
      map_add' := fun u v ↦ RealLineEnergySpace.ext fun x ↦ by
        change h1ContinuousRep (u + v) x = h1ContinuousRep u x + h1ContinuousRep v x; simp [map_add]
      map_smul' := fun c u ↦ RealLineEnergySpace.ext fun x ↦ by
        change h1ContinuousRep (c • u) x = c * h1ContinuousRep u x; simp [map_smul] }
    (‖h1ContinuousRep‖ + 1) fun u ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, RealLineEnergySpace.norm_def]
      let eu : RealLineEnergySpace :=
        ⟨(h1ContinuousRep u).toBCF, castL2 (W1p.gradient u), hw_cast u⟩
      have htoBCF : eu.toBCF = (h1ContinuousRep u).toBCF :=
        BoundedContinuousFunction.ext fun x ↦ eu.toBCF_apply x
      have hdx : eu.dx = castL2 (W1p.gradient u) :=
        Lp.ext (by simpa only [Opens.coe_top, Measure.restrict_univ] using
          eu.hasWeakLineDerivOn_dx.ae_eq (hw_cast u))
      have h1 : ‖(h1ContinuousRep u).toBCF‖ ≤ ‖h1ContinuousRep‖ * ‖u‖ := by
        rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]; exact h1ContinuousRep.le_opNorm u
      have h2 : ‖castL2 (W1p.gradient u)‖ ≤ ‖u‖ := by
        change ‖(castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) htop) (W1p.gradient u)‖ ≤ ‖u‖
        rw [(castLpₗᵢ (𝕜 := ℝ) htop).norm_map]; exact W1p.norm_gradient_le u
      change ‖eu.toBCF‖ + ‖eu.dx‖ ≤ _
      rw [htoBCF, hdx]; linarith [add_mul ‖h1ContinuousRep‖ 1 ‖u‖]

/-- Coercion of `h1ToEnergy u` to `ℝ → ℝ` equals `h1ContinuousRep u`. -/
@[grind =] theorem coe_h1ToEnergy (u : W1p (volume : Measure ℝ) ⊤ 2) :
    (h1ToEnergy u : ℝ → ℝ) = h1ContinuousRep u := by rw [h1ToEnergy]; rfl

/-- Continuous linear cutoff presentation `(u, a) ↦ J₂ u + a χ⁺` from `SobolevAsymp1` into
`RealLineEnergySpace`. -/
def asympMap1 (χ : CutoffPair) : SobolevAsymp1 →L[ℝ] RealLineEnergySpace :=
  (h1ToEnergy.comp (WithLp.fstL 2 ℝ (W1p (volume : Measure ℝ) ⊤ 2) ℝ)) +
    ((WithLp.sndL 2 ℝ (W1p (volume : Measure ℝ) ⊤ 2) ℝ).smulRight χ.chiPlusEnergy)

/-- Continuous linear cutoff presentation `(u, (a, b)) ↦ J₂ u + a χ⁺ + b χ⁻` from `SobolevAsymp2`
into `RealLineEnergySpace`. -/
def asympMap2 (χ : CutoffPair) : SobolevAsymp2 →L[ℝ] RealLineEnergySpace :=
  let p2 := WithLp.sndL 2 ℝ (W1p (volume : Measure ℝ) ⊤ 2) (WithLp 2 (ℝ × ℝ))
  (h1ToEnergy.comp (WithLp.fstL 2 ℝ (W1p (volume : Measure ℝ) ⊤ 2) (WithLp 2 (ℝ × ℝ)))) +
    (((WithLp.fstL 2 ℝ ℝ ℝ).comp p2).smulRight χ.chiPlusEnergy) +
    (((WithLp.sndL 2 ℝ ℝ ℝ).comp p2).smulRight χ.chiMinusEnergy)

@[simp, grind =] theorem asympMap1_apply (χ : CutoffPair) (y : SobolevAsymp1) (t : ℝ) :
    asympMap1 χ y t = h1ContinuousRep y.fst t + y.snd * χ.chiPlus t := by
  change (h1ToEnergy y.fst : ℝ → ℝ) t + y.snd * χ.chiPlusEnergy t = _
  rw [coe_h1ToEnergy, χ.chiPlusEnergy_apply]

@[simp, grind =] theorem asympMap2_apply (χ : CutoffPair) (x : SobolevAsymp2) (t : ℝ) :
    asympMap2 χ x t =
      h1ContinuousRep x.fst t + x.snd.fst * χ.chiPlus t + x.snd.snd * χ.chiMinus t := by
  change (h1ToEnergy x.fst : ℝ → ℝ) t + x.snd.fst * χ.chiPlusEnergy t +
    x.snd.snd * χ.chiMinusEnergy t = _
  rw [coe_h1ToEnergy, χ.chiPlusEnergy_apply, χ.chiMinusEnergy_apply]

/-! ### Section 2: Cutoff independence and `L²`-tail characterizations -/

/-- As `t → +∞`, `asympMap1 χ y t` converges to `y.snd`. -/
theorem tendsto_atTop_asympMap1 (χ : CutoffPair) (y : SobolevAsymp1) :
    Tendsto (asympMap1 χ y : ℝ → ℝ) atTop (𝓝 y.snd) := by
  have h1 := ((zero_at_infty (h1ContinuousRep y.fst)).mono_left atTop_le_cocompact).add_const y.snd
  rw [zero_add] at h1; refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  change h1ContinuousRep y.fst t + y.snd = asympMap1 χ y t
  rw [asympMap1_apply, χ.chiPlus_eq_one_of_one_le ht, mul_one]

/-- As `t → -∞`, `asympMap1 χ y t` converges to `0`. -/
theorem tendsto_atBot_asympMap1 (χ : CutoffPair) (y : SobolevAsymp1) :
    Tendsto (asympMap1 χ y : ℝ → ℝ) atBot (𝓝 0) := by
  refine ((zero_at_infty (h1ContinuousRep y.fst)).mono_left atBot_le_cocompact).congr' ?_
  filter_upwards [eventually_le_atBot (-1 : ℝ)] with t ht
  change h1ContinuousRep y.fst t = asympMap1 χ y t
  rw [asympMap1_apply, χ.chiPlus_eq_zero_of_le_neg_one ht, mul_zero, add_zero]

/-- As `t → +∞`, `asympMap2 χ x t` converges to `x.snd.fst`. -/
theorem tendsto_atTop_asympMap2 (χ : CutoffPair) (x : SobolevAsymp2) :
    Tendsto (asympMap2 χ x : ℝ → ℝ) atTop (𝓝 x.snd.fst) := by
  have h1 :=
    ((zero_at_infty (h1ContinuousRep x.fst)).mono_left atTop_le_cocompact).add_const x.snd.fst
  rw [zero_add] at h1; refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  change h1ContinuousRep x.fst t + x.snd.fst = asympMap2 χ x t
  rw [asympMap2_apply, χ.chiPlus_eq_one_of_one_le ht, χ.chiMinus_eq_zero_of_one_le ht,
    mul_one, mul_zero, add_zero]

/-- As `t → -∞`, `asympMap2 χ x t` converges to `x.snd.snd`. -/
theorem tendsto_atBot_asympMap2 (χ : CutoffPair) (x : SobolevAsymp2) :
    Tendsto (asympMap2 χ x : ℝ → ℝ) atBot (𝓝 x.snd.snd) := by
  have h1 :=
    ((zero_at_infty (h1ContinuousRep x.fst)).mono_left atBot_le_cocompact).add_const x.snd.snd
  rw [zero_add] at h1; refine h1.congr' ?_
  filter_upwards [eventually_le_atBot (-1 : ℝ)] with t ht
  change h1ContinuousRep x.fst t + x.snd.snd = asympMap2 χ x t
  rw [asympMap2_apply, χ.chiPlus_eq_zero_of_le_neg_one ht, χ.chiMinus_eq_one_of_le_neg_one ht,
    mul_zero, add_zero, mul_one]

/-- For every admissible cutoff pair `χ`, `asympMap2 χ` is injective. -/
theorem injective_asympMap2 (χ : CutoffPair) : Function.Injective (asympMap2 χ) := by
  rw [injective_iff_map_eq_zero]; intro x hx
  have hfn : (asympMap2 χ x : ℝ → ℝ) = 0 := funext fun t ↦ by rw [hx]; rfl
  have ha : x.snd.fst = 0 := tendsto_nhds_unique (tendsto_atTop_asympMap2 χ x)
    (hfn ▸ (tendsto_const_nhds : Tendsto (0 : ℝ → ℝ) atTop (𝓝 0)))
  have hb : x.snd.snd = 0 := tendsto_nhds_unique (tendsto_atBot_asympMap2 χ x)
    (hfn ▸ (tendsto_const_nhds : Tendsto (0 : ℝ → ℝ) atBot (𝓝 0)))
  have hu : x.fst = 0 := h1ContinuousRep_injective <| ZeroAtInftyContinuousMap.ext fun t ↦ by
    simpa [asympMap2_apply, ha, hb] using congrFun hfn t
  exact WithLp.ofLp_injective 2 (Prod.ext hu (WithLp.ofLp_injective 2 (Prod.ext ha hb)))

/-- For every admissible cutoff pair `χ`, `asympMap1 χ` is injective. -/
theorem injective_asympMap1 (χ : CutoffPair) : Function.Injective (asympMap1 χ) := by
  rw [injective_iff_map_eq_zero]; intro y hy
  have hfn : (asympMap1 χ y : ℝ → ℝ) = 0 := funext fun t ↦ by rw [hy]; rfl
  have ha : y.snd = 0 := tendsto_nhds_unique (tendsto_atTop_asympMap1 χ y)
    (hfn ▸ (tendsto_const_nhds : Tendsto (0 : ℝ → ℝ) atTop (𝓝 0)))
  have hu : y.fst = 0 := h1ContinuousRep_injective <| ZeroAtInftyContinuousMap.ext fun t ↦ by
    simpa [asympMap1_apply, ha] using congrFun hfn t
  exact WithLp.ofLp_injective 2 <| Prod.ext hu ha

private def deltaH1 (χ₁ χ₂ : CutoffPair) : W1p (volume : Measure ℝ) ⊤ 2 :=
  let δ : ℝ → ℝ := fun x ↦ χ₁.chiPlus x - χ₂.chiPlus x
  have hδ_smooth : ContDiff ℝ ∞ δ := χ₁.contDiff_chiPlus.sub χ₂.contDiff_chiPlus
  have hδ_supp : HasCompactSupport δ := χ₁.hasCompactSupport_chiPlus_sub χ₂
  h1OfLocallyLipschitz ((hδ_smooth.of_le (by simp)).contDiffOn.locallyLipschitzOn convex_univ)
    (hδ_smooth.continuous.memLp_of_hasCompactSupport hδ_supp)
    (((hδ_smooth.of_le (by simp)).continuous_deriv le_rfl).memLp_of_hasCompactSupport hδ_supp.deriv)

private lemma h1ContinuousRep_deltaH1 (χ₁ χ₂ : CutoffPair) (x : ℝ) :
    h1ContinuousRep (deltaH1 χ₁ χ₂) x = χ₁.chiPlus x - χ₂.chiPlus x := by
  dsimp only [deltaH1]; exact congrFun (h1ContinuousRep_h1OfLocallyLipschitz _ _ _) x

/-- Cutoff independence of `Set.range (asympMap1 χ)`. -/
theorem range_asympMap1_eq (χ₁ χ₂ : CutoffPair) :
    Set.range (asympMap1 χ₁) = Set.range (asympMap1 χ₂) := by
  have hsub : ∀ c₁ c₂ : CutoffPair, Set.range (asympMap1 c₁) ⊆ Set.range (asympMap1 c₂) := by
    rintro c₁ c₂ _ ⟨y, rfl⟩
    refine ⟨WithLp.toLp 2 (y.fst + y.snd • deltaH1 c₁ c₂, y.snd),
      RealLineEnergySpace.ext fun t ↦ ?_⟩
    simp only [asympMap1_apply, WithLp.toLp_fst, WithLp.toLp_snd, map_add, map_smul,
      FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      h1ContinuousRep_deltaH1]; ring
  exact le_antisymm (hsub χ₁ χ₂) (hsub χ₂ χ₁)

/-- Cutoff independence of `Set.range (asympMap2 χ)`. -/
theorem range_asympMap2_eq (χ₁ χ₂ : CutoffPair) :
    Set.range (asympMap2 χ₁) = Set.range (asympMap2 χ₂) := by
  have hsub : ∀ c₁ c₂ : CutoffPair, Set.range (asympMap2 c₁) ⊆ Set.range (asympMap2 c₂) := by
    rintro c₁ c₂ _ ⟨x, rfl⟩
    refine ⟨WithLp.toLp 2 (x.fst + (x.snd.fst - x.snd.snd) • deltaH1 c₁ c₂, x.snd),
      RealLineEnergySpace.ext fun t ↦ ?_⟩
    simp only [asympMap2_apply, WithLp.toLp_fst, WithLp.toLp_snd, map_add, map_smul,
      FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      h1ContinuousRep_deltaH1]
    rw [show c₁.chiMinus t = 1 - c₁.chiPlus t by linarith [c₁.add_eq_one t],
      show c₂.chiMinus t = 1 - c₂.chiPlus t by linarith [c₂.add_eq_one t] ]; ring
  exact le_antisymm (hsub χ₁ χ₂) (hsub χ₂ χ₁)

private lemma memLp_restrict_of_support {g : ℝ → ℝ} {s K : Set ℝ} (hg : Continuous g)
    (hK : volume K < ⊤) (hmK : MeasurableSet K) (hms : MeasurableSet s)
    (hbdd : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (hz : ∀ x ∈ s, x ∉ K → g x = 0) :
    MemLp g 2 (volume.restrict s) := by
  rw [memLp_two_iff_integrable_sq hg.aestronglyMeasurable.restrict]
  have hIK : IntegrableOn (fun x ↦ (g x) ^ 2) K volume :=
    IntegrableOn.of_bound hK (hg.pow 2).aestronglyMeasurable.restrict 1
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one, abs_le]
        exact ⟨by linarith [(hbdd x).1], (hbdd x).2⟩)
  refine (((integrable_indicator_iff hmK).mpr hIK).integrableOn :
      IntegrableOn _ s volume).congr ?_
  filter_upwards [ae_restrict_mem hms] with x hx
  by_cases hxK : x ∈ K
  · exact indicator_of_mem hxK _
  · rw [indicator_of_notMem hxK, hz x hx hxK]; norm_num

private lemma memLp_chiMinus_Ioi (χ : CutoffPair) :
    MemLp χ.chiMinus 2 (volume.restrict (Ioi (0 : ℝ))) :=
  memLp_restrict_of_support χ.contDiff_chiMinus.continuous
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) measurableSet_Ioc measurableSet_Ioi
    (fun x ↦ ⟨χ.nonneg_chiMinus x, χ.chiMinus_le_one x⟩) fun x hx hxK ↦
      χ.chiMinus_eq_zero_of_one_le (le_of_not_ge fun h1 ↦ hxK ⟨hx, h1⟩)

private lemma memLp_chiPlus_Iic (χ : CutoffPair) :
    MemLp χ.chiPlus 2 (volume.restrict (Iic (0 : ℝ))) :=
  memLp_restrict_of_support χ.contDiff_chiPlus.continuous
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) measurableSet_Icc measurableSet_Iic
    (fun x ↦ ⟨χ.nonneg_chiPlus x, χ.chiPlus_le_one x⟩) fun x hx hxK ↦
      χ.chiPlus_eq_zero_of_le_neg_one (le_of_not_ge fun h1 ↦ hxK ⟨h1, hx⟩)

private lemma memLp_wholeLine_of_Iic_Ioi {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hIic : MemLp g 2 (volume.restrict (Iic (0 : ℝ))))
    (hIoi : MemLp g 2 (volume.restrict (Ioi (0 : ℝ)))) : MemLp g 2 (volume : Measure ℝ) := by
  have hi1 := (memLp_two_iff_integrable_sq hg_cont.aestronglyMeasurable.restrict).mp hIic
  have hi2 := (memLp_two_iff_integrable_sq hg_cont.aestronglyMeasurable.restrict).mp hIoi
  exact (memLp_two_iff_integrable_sq hg_cont.aestronglyMeasurable).mpr <| by
    simpa only [IntegrableOn, Iic_union_Ioi, Measure.restrict_univ] using IntegrableOn.union hi1 hi2

private lemma hasWeakLineDerivOn_contDiff1 {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    HasWeakLineDerivOn (volume : Measure ℝ) ⊤ f (deriv f) 1 :=
  (((hf.contDiffOn.locallyLipschitzOn convex_univ).hasWeakFDerivOn_fderiv
    (μ := (volume : Measure ℝ))).hasWeakLineDerivOn 1).congr_ae_deriv
    (Eventually.of_forall fun _ ↦ by simp)

private lemma memLp_h1ContinuousRep_restrict (u : W1p (volume : Measure ℝ) ⊤ 2) (s : Set ℝ) :
    MemLp (h1ContinuousRep u : ℝ → ℝ) 2 (volume.restrict s) :=
  ((by simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.value u) :
    MemLp (W1p.value u : ℝ → ℝ) 2 (volume : Measure ℝ)).ae_eq
    (h1ContinuousRep_ae_eq u).symm).restrict s

private lemma memLp_asympMap2_sub_fst_Ioi (χ : CutoffPair) (x : SobolevAsymp2) :
    MemLp (fun t ↦ asympMap2 χ x t - x.snd.fst) 2 (volume.restrict (Ioi 0)) := by
  refine ((memLp_h1ContinuousRep_restrict x.fst (Ioi 0)).add
    ((memLp_chiMinus_Ioi χ).const_smul (x.snd.snd - x.snd.fst))).ae_eq
    (Eventually.of_forall fun t ↦ ?_)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, asympMap2_apply]
  rw [show χ.chiMinus t = 1 - χ.chiPlus t by linarith [χ.add_eq_one t] ]; ring

private lemma memLp_asympMap2_sub_snd_Iic (χ : CutoffPair) (x : SobolevAsymp2) :
    MemLp (fun t ↦ asympMap2 χ x t - x.snd.snd) 2 (volume.restrict (Iic 0)) := by
  refine ((memLp_h1ContinuousRep_restrict x.fst (Iic 0)).add
    ((memLp_chiPlus_Iic χ).const_smul (x.snd.fst - x.snd.snd))).ae_eq
    (Eventually.of_forall fun t ↦ ?_)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, asympMap2_apply]
  rw [show χ.chiMinus t = 1 - χ.chiPlus t by linarith [χ.add_eq_one t] ]; ring

private lemma eq_of_memLp_sub_infinite {f : ℝ → ℝ} {s : Set ℝ} (hs : volume s = ⊤) {c₁ c₂ : ℝ}
    (h₁ : MemLp (fun x ↦ f x - c₁) 2 (volume.restrict s))
    (h₂ : MemLp (fun x ↦ f x - c₂) 2 (volume.restrict s)) : c₁ = c₂ := by
  by_contra hne
  have hsub : MemLp (fun _ : ℝ ↦ c₂ - c₁) 2 (volume.restrict s) :=
    (h₁.sub h₂).ae_eq (Eventually.of_forall fun t ↦ by simp only [Pi.sub_apply]; ring)
  have hfin := ((memLp_const_iff (by norm_num) (by norm_num)).mp hsub).resolve_left
    (sub_ne_zero.mpr (Ne.symm hne))
  rw [Measure.restrict_apply_univ, hs] at hfin; exact lt_irrefl ⊤ hfin

/-- Intrinsic `L²`-tail characterization of `Set.range (asympMap2 χ)`. -/
theorem mem_range_asympMap2_iff (χ : CutoffPair) (F : RealLineEnergySpace) :
    F ∈ Set.range (asympMap2 χ) ↔
      ∃ a b : ℝ, MemLp (fun x ↦ F x - a) 2 (volume.restrict (Ioi 0)) ∧
        MemLp (fun x ↦ F x - b) 2 (volume.restrict (Iic 0)) := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.snd.fst, x.snd.snd, memLp_asympMap2_sub_fst_Ioi χ x, memLp_asympMap2_sub_snd_Iic χ x⟩
  · rintro ⟨a, b, ha, hb⟩
    let g : ℝ → ℝ := fun t ↦ F t - a * χ.chiPlus t - b * χ.chiMinus t
    let g' : ℝ → ℝ := fun t ↦ F.dx t - a * deriv χ.chiPlus t - b * deriv χ.chiMinus t
    have hg_cont : Continuous g :=
      (F.continuous.sub (continuous_const.mul χ.contDiff_chiPlus.continuous)).sub
        (continuous_const.mul χ.contDiff_chiMinus.continuous)
    have hg_Ioi : MemLp g 2 (volume.restrict (Ioi (0 : ℝ))) :=
      (ha.add ((memLp_chiMinus_Ioi χ).const_smul (a - b))).ae_eq <| Eventually.of_forall fun t ↦ by
        simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [show χ.chiMinus t = 1 - χ.chiPlus t by linarith [χ.add_eq_one t] ]; ring
    have hg_Iic : MemLp g 2 (volume.restrict (Iic (0 : ℝ))) :=
      (hb.add ((memLp_chiPlus_Iic χ).const_smul (b - a))).ae_eq <| Eventually.of_forall fun t ↦ by
        simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [show χ.chiMinus t = 1 - χ.chiPlus t by linarith [χ.add_eq_one t] ]; ring
    have hg_mem := memLp_wholeLine_of_Iic_Ioi hg_cont hg_Iic hg_Ioi
    have hg'_mem : MemLp g' 2 (volume : Measure ℝ) :=
      ((Lp.memLp F.dx).sub ((memLp_deriv_chiPlus χ).const_smul a)).sub
        ((memLp_deriv_chiMinus χ).const_smul b)
    have hweak_g : HasWeakLineDerivOn (volume : Measure ℝ) ⊤ g g' 1 :=
      (F.hasWeakLineDerivOn_dx.sub
        ((hasWeakLineDerivOn_contDiff1 (χ.contDiff_chiPlus.of_le (by simp))).const_smul a)).sub
        ((hasWeakLineDerivOn_contDiff1 (χ.contDiff_chiMinus.of_le (by simp))).const_smul b)
    refine ⟨WithLp.toLp 2 (h1OfWeakDeriv hg_mem hg'_mem hweak_g, WithLp.toLp 2 (a, b)),
      RealLineEnergySpace.ext fun t ↦ ?_⟩
    rw [asympMap2_apply, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.toLp_fst, WithLp.toLp_snd,
      h1ContinuousRep_h1OfWeakDeriv hg_mem hg'_mem hweak_g hg_cont]
    dsimp only [g]; ring

/-- Intrinsic `L²`-tail characterization of `Set.range (asympMap1 χ)`. -/
theorem mem_range_asympMap1_iff (χ : CutoffPair) (F : RealLineEnergySpace) :
    F ∈ Set.range (asympMap1 χ) ↔
      ∃ a : ℝ, MemLp (fun x ↦ F x - a) 2 (volume.restrict (Ioi 0)) ∧
        MemLp (F : ℝ → ℝ) 2 (volume.restrict (Iic 0)) := by
  have h12 : F ∈ Set.range (asympMap1 χ) ↔
      ∃ x : SobolevAsymp2, asympMap2 χ x = F ∧ x.snd.snd = 0 :=
    ⟨fun ⟨y, hy⟩ ↦ ⟨WithLp.toLp 2 (y.fst, WithLp.toLp 2 (y.snd, 0)),
      RealLineEnergySpace.ext fun t ↦ by rw [← hy]; simp, rfl⟩,
     fun ⟨x, hx, hx0⟩ ↦ ⟨WithLp.toLp 2 (x.fst, x.snd.fst),
      RealLineEnergySpace.ext fun t ↦ by rw [← hx]; simp [hx0]⟩⟩
  refine ⟨fun h ↦ ?_, fun ⟨a, ha, hb⟩ ↦ ?_⟩
  · obtain ⟨x, hx, hx0⟩ := h12.mp h
    exact ⟨x.snd.fst, by simpa only [hx] using memLp_asympMap2_sub_fst_Ioi χ x,
      by simpa only [hx, hx0, sub_zero] using memLp_asympMap2_sub_snd_Iic χ x⟩
  · have hb0 : MemLp (fun x ↦ F x - (0 : ℝ)) 2 (volume.restrict (Iic 0)) := by
      simpa only [sub_zero] using hb
    obtain ⟨x, hx⟩ := (mem_range_asympMap2_iff χ F).mpr ⟨a, 0, ha, hb0⟩
    exact h12.mpr ⟨x, hx, eq_of_memLp_sub_infinite (by simp)
      (by simpa only [hx] using memLp_asympMap2_sub_snd_Iic χ x) hb0⟩

/-! ### Section 3: One-ended asymptotic Sobolev space `E₁` (`AsymptoticSobolev1`) -/

/-- One-ended asymptotic Sobolev space `E₁ = {f ∈ E(ℝ) | f - a χ⁺ ∈ H¹(ℝ)}`. -/
structure AsymptoticSobolev1 where
  /-- Underlying element of `RealLineEnergySpace`. -/
  toEnergyFun : RealLineEnergySpace
  /-- Membership of `toEnergyFun` in `Set.range (asympMap1 CutoffPair.canonical)`. -/
  mem_range' : toEnergyFun ∈ Set.range (asympMap1 CutoffPair.canonical)

namespace AsymptoticSobolev1

/-- Coercion from `AsymptoticSobolev1` to functions `ℝ → ℝ`. -/
instance instCoeFun : CoeFun AsymptoticSobolev1 (fun _ ↦ ℝ → ℝ) := ⟨fun f x ↦ f.toEnergyFun x⟩

/-- Two elements of `AsymptoticSobolev1` are equal if and only if they agree pointwise on `ℝ`. -/
@[ext] theorem ext {f g : AsymptoticSobolev1} (h : ∀ x, f x = g x) : f = g := by
  have he : f.toEnergyFun = g.toEnergyFun := RealLineEnergySpace.ext h
  cases f; cases g; simp only [mk.injEq]; exact he

/-- Zero element of `AsymptoticSobolev1`. -/
instance instZero : Zero AsymptoticSobolev1 := ⟨⟨0, ⟨0, map_zero _⟩⟩⟩

/-- Pointwise addition on `AsymptoticSobolev1`. -/
instance instAdd : Add AsymptoticSobolev1 := ⟨fun f g ↦ ⟨f.toEnergyFun + g.toEnergyFun,
  ⟨f.mem_range'.choose + g.mem_range'.choose, by
    rw [map_add, f.mem_range'.choose_spec, g.mem_range'.choose_spec]⟩⟩⟩

/-- Pointwise negation on `AsymptoticSobolev1`. -/
instance instNeg : Neg AsymptoticSobolev1 := ⟨fun f ↦ ⟨-f.toEnergyFun,
  ⟨-f.mem_range'.choose, by rw [map_neg, f.mem_range'.choose_spec]⟩⟩⟩

/-- Pointwise subtraction on `AsymptoticSobolev1`. -/
instance instSub : Sub AsymptoticSobolev1 := ⟨fun f g ↦ ⟨f.toEnergyFun - g.toEnergyFun,
  ⟨f.mem_range'.choose - g.mem_range'.choose, by
    rw [map_sub, f.mem_range'.choose_spec, g.mem_range'.choose_spec]⟩⟩⟩

/-- Natural-number scalar multiplication on `AsymptoticSobolev1`. -/
instance instSMulNat : SMul ℕ AsymptoticSobolev1 := ⟨fun n f ↦ ⟨n • f.toEnergyFun,
  ⟨n • f.mem_range'.choose, by rw [map_nsmul, f.mem_range'.choose_spec]⟩⟩⟩

/-- Integer scalar multiplication on `AsymptoticSobolev1`. -/
instance instSMulInt : SMul ℤ AsymptoticSobolev1 := ⟨fun n f ↦ ⟨n • f.toEnergyFun,
  ⟨n • f.mem_range'.choose, by rw [map_zsmul, f.mem_range'.choose_spec]⟩⟩⟩

/-- Real scalar multiplication on `AsymptoticSobolev1`. -/
instance instSMulReal : SMul ℝ AsymptoticSobolev1 := ⟨fun c f ↦ ⟨c • f.toEnergyFun,
  ⟨c • f.mem_range'.choose, by rw [map_smul, f.mem_range'.choose_spec]⟩⟩⟩

@[simp] theorem zero_apply (x : ℝ) : (0 : AsymptoticSobolev1) x = 0 := rfl

@[simp] theorem add_apply (f g : AsymptoticSobolev1) (x : ℝ) : (f + g) x = f x + g x := rfl

@[simp] theorem neg_apply (f : AsymptoticSobolev1) (x : ℝ) : (-f) x = -f x := rfl

@[simp] theorem sub_apply (f g : AsymptoticSobolev1) (x : ℝ) : (f - g) x = f x - g x := rfl

@[simp] theorem smul_apply (c : ℝ) (f : AsymptoticSobolev1) (x : ℝ) : (c • f) x = c * f x := rfl

/-- Additive commutative group structure on `AsymptoticSobolev1`. -/
instance instAddCommGroup : AddCommGroup AsymptoticSobolev1 :=
  Function.Injective.addCommGroup toEnergyFun
    (fun _ _ h ↦ ext fun x ↦ congrArg (fun e : RealLineEnergySpace ↦ e x) h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `AsymptoticSobolev1`. -/
instance instModule : Module ℝ AsymptoticSobolev1 :=
  Function.Injective.module ℝ
    ({ toFun := toEnergyFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      AsymptoticSobolev1 →+ RealLineEnergySpace)
    (fun _ _ h ↦ ext fun x ↦ congrArg (fun e : RealLineEnergySpace ↦ e x) h) (fun _ _ ↦ rfl)

private lemma choose_eq {f : AsymptoticSobolev1} {y : SobolevAsymp1}
    (hy : asympMap1 CutoffPair.canonical y = f.toEnergyFun) :
    Classical.choose f.mem_range' = y :=
  injective_asympMap1 CutoffPair.canonical ((Classical.choose_spec f.mem_range').trans hy.symm)

/-- Norm on `AsymptoticSobolev1` induced via `asympMap1 CutoffPair.canonical` from
`SobolevAsymp1`. -/
instance instNorm : Norm AsymptoticSobolev1 := ⟨fun f ↦ ‖Classical.choose f.mem_range'‖⟩

/-- Normed additive commutative group structure on `AsymptoticSobolev1`. -/
instance instNormedAddCommGroup : NormedAddCommGroup AsymptoticSobolev1 where
  dist f g := ‖-f + g‖
  dist_self f := by
    change ‖Classical.choose (-f + f).mem_range'‖ = 0
    rw [choose_eq (f := -f + f) (y := 0)
      (by rw [map_zero]; change 0 = -f.toEnergyFun + f.toEnergyFun; abel), norm_zero]
  dist_comm f g := by
    change ‖Classical.choose (-f + g).mem_range'‖ = ‖Classical.choose (-g + f).mem_range'‖
    rw [choose_eq (f := -f + g) (y := -Classical.choose (-g + f).mem_range') (by
      rw [map_neg, Classical.choose_spec (-g + f).mem_range']
      change -(-g.toEnergyFun + f.toEnergyFun) = -f.toEnergyFun + g.toEnergyFun; abel), norm_neg]
  dist_triangle f g h := by
    change ‖Classical.choose (-f + h).mem_range'‖ ≤
      ‖Classical.choose (-f + g).mem_range'‖ + ‖Classical.choose (-g + h).mem_range'‖
    rw [choose_eq (f := -f + h)
      (y := Classical.choose (-f + g).mem_range' + Classical.choose (-g + h).mem_range') (by
        rw [map_add, Classical.choose_spec (-f + g).mem_range',
          Classical.choose_spec (-g + h).mem_range']
        change (-f.toEnergyFun + g.toEnergyFun) + (-g.toEnergyFun + h.toEnergyFun) =
          -f.toEnergyFun + h.toEnergyFun; abel)]
    exact norm_add_le _ _
  eq_of_dist_eq_zero {f g} hfg := by
    have h0 : Classical.choose (-f + g).mem_range' = 0 := norm_eq_zero.mp hfg
    have hspec := Classical.choose_spec (-f + g).mem_range'; rw [h0, map_zero] at hspec
    exact neg_add_eq_zero.mp (ext fun x ↦ congrArg (fun e : RealLineEnergySpace ↦ e x) hspec.symm)
  dist_eq _ _ := rfl

/-- Real normed space structure on `AsymptoticSobolev1`. -/
instance instNormedSpace : NormedSpace ℝ AsymptoticSobolev1 where
  norm_smul_le c f := by
    change ‖Classical.choose (c • f).mem_range'‖ ≤ ‖c‖ * ‖Classical.choose f.mem_range'‖
    rw [choose_eq (f := c • f) (y := c • Classical.choose f.mem_range')
      (by rw [map_smul, Classical.choose_spec f.mem_range']; rfl)]
    exact norm_smul_le c _

/-- Canonical linear isometry equivalence `SobolevAsymp1 ≃ₗᵢ[ℝ] AsymptoticSobolev1` induced by
`CutoffPair.canonical`. -/
def equivSobolevAsymp1 : SobolevAsymp1 ≃ₗᵢ[ℝ] AsymptoticSobolev1 where
  toFun y := ⟨asympMap1 CutoffPair.canonical y, ⟨y, rfl⟩⟩
  invFun f := Classical.choose f.mem_range'
  left_inv _ := choose_eq rfl
  right_inv f := ext fun x ↦
    congrArg (fun e : RealLineEnergySpace ↦ e x) (Classical.choose_spec f.mem_range')
  map_add' y₁ y₂ := ext fun x ↦ by
    change asympMap1 CutoffPair.canonical (y₁ + y₂) x =
      asympMap1 CutoffPair.canonical y₁ x + asympMap1 CutoffPair.canonical y₂ x; rw [map_add]; rfl
  map_smul' c y := ext fun x ↦ by
    change asympMap1 CutoffPair.canonical (c • y) x = c * asympMap1 CutoffPair.canonical y x
    rw [map_smul]; rfl
  norm_map' y := by
    change ‖Classical.choose (⟨asympMap1 CutoffPair.canonical y, ⟨y, rfl⟩⟩ :
      AsymptoticSobolev1).mem_range'‖ = ‖y‖
    rw [choose_eq rfl]

/-- Banach completeness of `AsymptoticSobolev1`. -/
instance instCompleteSpace : CompleteSpace AsymptoticSobolev1 :=
  (completeSpace_iff_isComplete_range
    equivSobolevAsymp1.symm.isometry.isUniformInducing).mpr <| by
    rw [equivSobolevAsymp1.symm.surjective.range_eq]; exact isComplete_univ

/-- Continuous linear inclusion `AsymptoticSobolev1 →L[ℝ] RealLineEnergySpace`. -/
def toEnergy : AsymptoticSobolev1 →L[ℝ] RealLineEnergySpace :=
  LinearMap.mkContinuous
    { toFun := toEnergyFun, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    ‖asympMap1 CutoffPair.canonical‖ fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, ← Classical.choose_spec f.mem_range']
      exact (asympMap1 CutoffPair.canonical).le_opNorm _

@[simp, grind =] theorem toEnergy_apply (f : AsymptoticSobolev1) (x : ℝ) : f.toEnergy x = f x := by
  rw [toEnergy]; rfl

/-- Injectivity of `AsymptoticSobolev1.toEnergy`. -/
theorem toEnergy_injective : Function.Injective toEnergy :=
  fun _ _ h ↦ ext fun x ↦ by simpa only [← toEnergy_apply] using congrArg (fun e ↦ e x) h

/-- Continuous linear weak-derivative map `AsymptoticSobolev1 →L[ℝ] Lp ℝ 2 volume`. -/
def dx : AsymptoticSobolev1 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  RealLineEnergySpace.dx.comp toEnergy

/-- Continuous linear inclusion `AsymptoticSobolev1 →L[ℝ] (ℝ →ᵇ ℝ)`. -/
def toBCF : AsymptoticSobolev1 →L[ℝ] (ℝ →ᵇ ℝ) :=
  RealLineEnergySpace.toBCF.comp toEnergy

@[simp, grind =] theorem toBCF_apply (f : AsymptoticSobolev1) (x : ℝ) : f.toBCF x = f x := by
  simp [toBCF]

/-- Every `f : AsymptoticSobolev1` is continuous on `ℝ`. -/
theorem continuous (f : AsymptoticSobolev1) : Continuous (f : ℝ → ℝ) := f.toEnergy.continuous

/-- Fundamental theorem of calculus for `f : AsymptoticSobolev1` along any interval `a..b`. -/
theorem sub_eq_intervalIntegral_dx (f : AsymptoticSobolev1) (a b : ℝ) :
    f b - f a = ∫ x in a..b, f.dx x := by rw [dx]; exact f.toEnergy.sub_eq_intervalIntegral_dx a b

/-- Continuous linear functional returning the spatial limit `lim_{t → +∞} f(t)`. -/
def limitAtTop : AsymptoticSobolev1 →L[ℝ] ℝ :=
  (WithLp.sndL 2 ℝ (W1p (volume : Measure ℝ) ⊤ 2) ℝ).comp
    equivSobolevAsymp1.symm.toLinearIsometry.toContinuousLinearMap

/-- Continuous linear functional returning the spatial limit `lim_{t → -∞} f(t) = 0` on
`AsymptoticSobolev1`. -/
def limitAtBot : AsymptoticSobolev1 →L[ℝ] ℝ := 0

@[simp, grind =] theorem limitAtBot_eq_zero (f : AsymptoticSobolev1) : f.limitAtBot = 0 := by
  rw [limitAtBot]; rfl

/-- Every `f : AsymptoticSobolev1` converges to `f.limitAtTop` at `+∞`. -/
theorem tendsto_atTop (f : AsymptoticSobolev1) :
    Tendsto (f : ℝ → ℝ) atTop (𝓝 f.limitAtTop) := by
  have heq : (f : ℝ → ℝ) = (asympMap1 CutoffPair.canonical f.mem_range'.choose : ℝ → ℝ) :=
    funext fun t ↦ congrArg (fun e : RealLineEnergySpace ↦ e t) f.mem_range'.choose_spec.symm
  have hlim : f.limitAtTop = f.mem_range'.choose.snd := by rw [limitAtTop, equivSobolevAsymp1]; rfl
  rw [heq, hlim]; exact tendsto_atTop_asympMap1 CutoffPair.canonical f.mem_range'.choose

/-- Every `f : AsymptoticSobolev1` converges to `0` at `-∞`. -/
theorem tendsto_atBot (f : AsymptoticSobolev1) : Tendsto (f : ℝ → ℝ) atBot (𝓝 0) := by
  have heq : (f : ℝ → ℝ) = (asympMap1 CutoffPair.canonical f.mem_range'.choose : ℝ → ℝ) :=
    funext fun t ↦ congrArg (fun e : RealLineEnergySpace ↦ e t) f.mem_range'.choose_spec.symm
  rw [heq]; exact tendsto_atBot_asympMap1 CutoffPair.canonical f.mem_range'.choose

/-- Every `f : AsymptoticSobolev1` belongs to `Set.range (asympMap1 χ)` for any `χ : CutoffPair`. -/
theorem mem_range_asympMap1 (f : AsymptoticSobolev1) (χ : CutoffPair) :
    f.toEnergy ∈ Set.range (asympMap1 χ) := by
  rw [range_asympMap1_eq χ CutoffPair.canonical, toEnergy]; exact f.mem_range'

/-- Right-tail `L²((0, ∞))` integrability of `x ↦ f x - f.limitAtTop` for
`f : AsymptoticSobolev1`. -/
theorem memLp_sub_limitAtTop_Ioi (f : AsymptoticSobolev1) :
    MemLp (fun x ↦ f x - f.limitAtTop) 2 (volume.restrict (Ioi 0)) := by
  let y := Classical.choose f.mem_range'
  have hy : ∀ t, asympMap1 CutoffPair.canonical y t = f t :=
    fun t ↦ congrArg (fun e : RealLineEnergySpace ↦ e t) (Classical.choose_spec f.mem_range')
  have hlim : f.limitAtTop = y.snd := by rw [limitAtTop, equivSobolevAsymp1]; rfl
  refine (memLp_asympMap2_sub_fst_Ioi CutoffPair.canonical
    (WithLp.toLp 2 (y.fst, WithLp.toLp 2 (y.snd, 0)))).ae_eq (Eventually.of_forall fun t ↦ ?_)
  change asympMap2 CutoffPair.canonical (WithLp.toLp 2 (y.fst, WithLp.toLp 2 (y.snd, 0))) t -
      y.snd = f t - f.limitAtTop
  rw [hlim, ← hy t]; simp

/-- Left-tail `L²((-∞, 0])` integrability of `f : AsymptoticSobolev1`. -/
theorem memLp_Iic (f : AsymptoticSobolev1) :
    MemLp (f : ℝ → ℝ) 2 (volume.restrict (Iic 0)) := by
  let y := Classical.choose f.mem_range'
  have hy : ∀ t, asympMap1 CutoffPair.canonical y t = f t :=
    fun t ↦ congrArg (fun e : RealLineEnergySpace ↦ e t) (Classical.choose_spec f.mem_range')
  refine (memLp_asympMap2_sub_snd_Iic CutoffPair.canonical
    (WithLp.toLp 2 (y.fst, WithLp.toLp 2 (y.snd, 0)))).ae_eq (Eventually.of_forall fun t ↦ ?_)
  change asympMap2 CutoffPair.canonical (WithLp.toLp 2 (y.fst, WithLp.toLp 2 (y.snd, 0))) t - 0 =
      f t
  rw [← hy t]; simp

private def inlAsymp1 : W1p (volume : Measure ℝ) ⊤ 2 →ₗᵢ[ℝ] SobolevAsymp1 where
  toFun u := WithLp.toLp 2 (u, 0)
  map_add' _ _ := WithLp.ofLp_injective 2 (Prod.ext rfl (zero_add (0 : ℝ)).symm)
  map_smul' c _ := WithLp.ofLp_injective 2 (Prod.ext rfl (smul_zero c).symm)
  norm_map' u := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by rw [SobolevAsymp1.norm_sq_eq]; simp)

/-- Isometric continuous linear embedding `H¹(ℝ) →L[ℝ] AsymptoticSobolev1`. -/
def ofH1 : W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] AsymptoticSobolev1 :=
  (equivSobolevAsymp1.toLinearIsometry.comp inlAsymp1).toContinuousLinearMap

/-- Coercion of `AsymptoticSobolev1.ofH1 u` to `ℝ → ℝ` equals `h1ContinuousRep u`. -/
@[grind =] theorem coe_ofH1 (u : W1p (volume : Measure ℝ) ⊤ 2) :
    (ofH1 u : ℝ → ℝ) = h1ContinuousRep u := by ext t; simp [ofH1, equivSobolevAsymp1, inlAsymp1]

/-- Right spatial limit of `AsymptoticSobolev1.ofH1 u` vanishes. -/
@[grind =] theorem limitAtTop_ofH1 (u : W1p (volume : Measure ℝ) ⊤ 2) :
    (ofH1 u).limitAtTop = 0 := by
  rw [ofH1, limitAtTop]; change (equivSobolevAsymp1.symm (equivSobolevAsymp1 (inlAsymp1 u))).snd = 0
  rw [equivSobolevAsymp1.symm_apply_apply, inlAsymp1]; rfl

/-- Exact norm preservation of `AsymptoticSobolev1.ofH1`. -/
theorem norm_ofH1 (u : W1p (volume : Measure ℝ) ⊤ 2) : ‖ofH1 u‖ = ‖u‖ :=
  (equivSobolevAsymp1.toLinearIsometry.comp inlAsymp1).norm_map u

section Tail
variable (F : RealLineEnergySpace) (a : ℝ)
  (ha : MemLp (fun x ↦ F x - a) 2 (volume.restrict (Ioi 0)))
  (hb : MemLp (F : ℝ → ℝ) 2 (volume.restrict (Iic 0)))

/-- Construct an element of `AsymptoticSobolev1` from `F : RealLineEnergySpace` and `L²` right/left
tail bounds `F - a ∈ L²((0, ∞))` and `F ∈ L²((-∞, 0])`. -/
def mkOfTail : AsymptoticSobolev1 :=
  ⟨F, (mem_range_asympMap1_iff CutoffPair.canonical F).mpr ⟨a, ha, hb⟩⟩

@[simp, grind =] theorem toEnergy_mkOfTail : (mkOfTail F a ha hb).toEnergy = F := by
  rw [toEnergy, mkOfTail]; rfl

@[simp, grind =] theorem coe_mkOfTail : (mkOfTail F a ha hb : ℝ → ℝ) = F := by rw [mkOfTail]

@[simp, grind =] theorem limitAtTop_mkOfTail : (mkOfTail F a ha hb).limitAtTop = a :=
  eq_of_memLp_sub_infinite (by simp)
    (by simpa only [coe_mkOfTail] using (mkOfTail F a ha hb).memLp_sub_limitAtTop_Ioi) ha
end Tail

section CompBoundedDisp
variable (F : AsymptoticSobolev1) (G : RealLineEnergySpace) {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
  {M : ℝ} (hM : 0 ≤ M) (hφ_disp : ∀ x, |φ x - x| ≤ M) (hGF : ∀ x, G x = F (φ x))

/-- Construct `G ∈ AsymptoticSobolev1` when `G : RealLineEnergySpace` agrees pointwise with
`x ↦ F (φ x)` for `F : AsymptoticSobolev1` and a Borel measurable map `φ : ℝ → ℝ` of bounded
displacement `|φ x - x| ≤ M`. -/
def ofCompBoundedDisp : AsymptoticSobolev1 :=
  have hd := F.toEnergy.memLp_comp_sub_of_bounded_disp hφ_meas hM hφ_disp
  mkOfTail G F.limitAtTop
    (((hd.restrict (Ioi 0)).add F.memLp_sub_limitAtTop_Ioi).ae_eq
      (Eventually.of_forall fun x ↦ by simp only [Pi.add_apply, hGF x, toEnergy_apply]; ring))
    (((hd.restrict (Iic 0)).add F.memLp_Iic).ae_eq
      (Eventually.of_forall fun x ↦ by simp only [Pi.add_apply, hGF x, toEnergy_apply]; ring))

@[simp, grind =] theorem toEnergy_ofCompBoundedDisp :
    (ofCompBoundedDisp F G hφ_meas hM hφ_disp hGF).toEnergy = G := by
  rw [ofCompBoundedDisp, toEnergy_mkOfTail]

@[simp, grind =] theorem coe_ofCompBoundedDisp :
    (ofCompBoundedDisp F G hφ_meas hM hφ_disp hGF : ℝ → ℝ) = G := by
  rw [ofCompBoundedDisp, coe_mkOfTail]

@[simp, grind =] theorem limitAtTop_ofCompBoundedDisp :
    (ofCompBoundedDisp F G hφ_meas hM hφ_disp hGF).limitAtTop = F.limitAtTop := by
  rw [ofCompBoundedDisp, limitAtTop_mkOfTail]
end CompBoundedDisp

end AsymptoticSobolev1

/-! ### Section 4: Two-ended asymptotic Sobolev space `E₂` (`AsymptoticSobolev2`) -/

/-- Two-ended asymptotic Sobolev space `E₂ = {f ∈ E(ℝ) | f - a χ⁺ - b χ⁻ ∈ H¹(ℝ)}`. -/
structure AsymptoticSobolev2 where
  /-- Underlying element of `RealLineEnergySpace`. -/
  toEnergyFun : RealLineEnergySpace
  /-- Membership of `toEnergyFun` in `Set.range (asympMap2 CutoffPair.canonical)`. -/
  mem_range' : toEnergyFun ∈ Set.range (asympMap2 CutoffPair.canonical)

namespace AsymptoticSobolev2

/-- Coercion from `AsymptoticSobolev2` to functions `ℝ → ℝ`. -/
instance instCoeFun : CoeFun AsymptoticSobolev2 (fun _ ↦ ℝ → ℝ) := ⟨fun f x ↦ f.toEnergyFun x⟩

/-- Two elements of `AsymptoticSobolev2` are equal if and only if they agree pointwise on `ℝ`. -/
@[ext] theorem ext {f g : AsymptoticSobolev2} (h : ∀ x, f x = g x) : f = g := by
  have he : f.toEnergyFun = g.toEnergyFun := RealLineEnergySpace.ext h
  cases f; cases g; simp only [mk.injEq]; exact he

/-- Zero element of `AsymptoticSobolev2`. -/
instance instZero : Zero AsymptoticSobolev2 := ⟨⟨0, ⟨0, map_zero _⟩⟩⟩

/-- Pointwise addition on `AsymptoticSobolev2`. -/
instance instAdd : Add AsymptoticSobolev2 := ⟨fun f g ↦ ⟨f.toEnergyFun + g.toEnergyFun,
  ⟨f.mem_range'.choose + g.mem_range'.choose, by
    rw [map_add, f.mem_range'.choose_spec, g.mem_range'.choose_spec]⟩⟩⟩

/-- Pointwise negation on `AsymptoticSobolev2`. -/
instance instNeg : Neg AsymptoticSobolev2 := ⟨fun f ↦ ⟨-f.toEnergyFun,
  ⟨-f.mem_range'.choose, by rw [map_neg, f.mem_range'.choose_spec]⟩⟩⟩

/-- Pointwise subtraction on `AsymptoticSobolev2`. -/
instance instSub : Sub AsymptoticSobolev2 := ⟨fun f g ↦ ⟨f.toEnergyFun - g.toEnergyFun,
  ⟨f.mem_range'.choose - g.mem_range'.choose, by
    rw [map_sub, f.mem_range'.choose_spec, g.mem_range'.choose_spec]⟩⟩⟩

/-- Natural-number scalar multiplication on `AsymptoticSobolev2`. -/
instance instSMulNat : SMul ℕ AsymptoticSobolev2 := ⟨fun n f ↦ ⟨n • f.toEnergyFun,
  ⟨n • f.mem_range'.choose, by rw [map_nsmul, f.mem_range'.choose_spec]⟩⟩⟩

/-- Integer scalar multiplication on `AsymptoticSobolev2`. -/
instance instSMulInt : SMul ℤ AsymptoticSobolev2 := ⟨fun n f ↦ ⟨n • f.toEnergyFun,
  ⟨n • f.mem_range'.choose, by rw [map_zsmul, f.mem_range'.choose_spec]⟩⟩⟩

/-- Real scalar multiplication on `AsymptoticSobolev2`. -/
instance instSMulReal : SMul ℝ AsymptoticSobolev2 := ⟨fun c f ↦ ⟨c • f.toEnergyFun,
  ⟨c • f.mem_range'.choose, by rw [map_smul, f.mem_range'.choose_spec]⟩⟩⟩

@[simp] theorem zero_apply (x : ℝ) : (0 : AsymptoticSobolev2) x = 0 := rfl

@[simp] theorem add_apply (f g : AsymptoticSobolev2) (x : ℝ) : (f + g) x = f x + g x := rfl

@[simp] theorem neg_apply (f : AsymptoticSobolev2) (x : ℝ) : (-f) x = -f x := rfl

@[simp] theorem sub_apply (f g : AsymptoticSobolev2) (x : ℝ) : (f - g) x = f x - g x := rfl

@[simp] theorem smul_apply (c : ℝ) (f : AsymptoticSobolev2) (x : ℝ) : (c • f) x = c * f x := rfl

/-- Additive commutative group structure on `AsymptoticSobolev2`. -/
instance instAddCommGroup : AddCommGroup AsymptoticSobolev2 :=
  Function.Injective.addCommGroup toEnergyFun
    (fun _ _ h ↦ ext fun x ↦ congrArg (fun e : RealLineEnergySpace ↦ e x) h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `AsymptoticSobolev2`. -/
instance instModule : Module ℝ AsymptoticSobolev2 :=
  Function.Injective.module ℝ
    ({ toFun := toEnergyFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      AsymptoticSobolev2 →+ RealLineEnergySpace)
    (fun _ _ h ↦ ext fun x ↦ congrArg (fun e : RealLineEnergySpace ↦ e x) h) (fun _ _ ↦ rfl)

private lemma choose_eq {f : AsymptoticSobolev2} {x : SobolevAsymp2}
    (hx : asympMap2 CutoffPair.canonical x = f.toEnergyFun) :
    Classical.choose f.mem_range' = x :=
  injective_asympMap2 CutoffPair.canonical ((Classical.choose_spec f.mem_range').trans hx.symm)

/-- Euclidean product norm on `AsymptoticSobolev2` induced via `asympMap2 CutoffPair.canonical`
from `SobolevAsymp2`. -/
instance instNorm : Norm AsymptoticSobolev2 := ⟨fun f ↦ ‖Classical.choose f.mem_range'‖⟩

/-- Normed additive commutative group structure on `AsymptoticSobolev2`. -/
instance instNormedAddCommGroup : NormedAddCommGroup AsymptoticSobolev2 where
  dist f g := ‖-f + g‖
  dist_self f := by
    change ‖Classical.choose (-f + f).mem_range'‖ = 0
    rw [choose_eq (f := -f + f) (x := 0)
      (by rw [map_zero]; change 0 = -f.toEnergyFun + f.toEnergyFun; abel), norm_zero]
  dist_comm f g := by
    change ‖Classical.choose (-f + g).mem_range'‖ = ‖Classical.choose (-g + f).mem_range'‖
    rw [choose_eq (f := -f + g) (x := -Classical.choose (-g + f).mem_range') (by
      rw [map_neg, Classical.choose_spec (-g + f).mem_range']
      change -(-g.toEnergyFun + f.toEnergyFun) = -f.toEnergyFun + g.toEnergyFun; abel), norm_neg]
  dist_triangle f g h := by
    change ‖Classical.choose (-f + h).mem_range'‖ ≤
      ‖Classical.choose (-f + g).mem_range'‖ + ‖Classical.choose (-g + h).mem_range'‖
    rw [choose_eq (f := -f + h)
      (x := Classical.choose (-f + g).mem_range' + Classical.choose (-g + h).mem_range') (by
        rw [map_add, Classical.choose_spec (-f + g).mem_range',
          Classical.choose_spec (-g + h).mem_range']
        change (-f.toEnergyFun + g.toEnergyFun) + (-g.toEnergyFun + h.toEnergyFun) =
          -f.toEnergyFun + h.toEnergyFun; abel)]
    exact norm_add_le _ _
  eq_of_dist_eq_zero {f g} hfg := by
    have h0 : Classical.choose (-f + g).mem_range' = 0 := norm_eq_zero.mp hfg
    have hspec := Classical.choose_spec (-f + g).mem_range'; rw [h0, map_zero] at hspec
    exact neg_add_eq_zero.mp (ext fun x ↦ congrArg (fun e : RealLineEnergySpace ↦ e x) hspec.symm)
  dist_eq _ _ := rfl

/-- Real normed space structure on `AsymptoticSobolev2`. -/
instance instNormedSpace : NormedSpace ℝ AsymptoticSobolev2 where
  norm_smul_le c f := by
    change ‖Classical.choose (c • f).mem_range'‖ ≤ ‖c‖ * ‖Classical.choose f.mem_range'‖
    rw [choose_eq (f := c • f) (x := c • Classical.choose f.mem_range')
      (by rw [map_smul, Classical.choose_spec f.mem_range']; rfl)]
    exact norm_smul_le c _

/-- Canonical linear isometry equivalence `SobolevAsymp2 ≃ₗᵢ[ℝ] AsymptoticSobolev2` induced by
`CutoffPair.canonical`. -/
def equivSobolevAsymp2 : SobolevAsymp2 ≃ₗᵢ[ℝ] AsymptoticSobolev2 where
  toFun x := ⟨asympMap2 CutoffPair.canonical x, ⟨x, rfl⟩⟩
  invFun f := Classical.choose f.mem_range'
  left_inv _ := choose_eq rfl
  right_inv f := ext fun x ↦
    congrArg (fun e : RealLineEnergySpace ↦ e x) (Classical.choose_spec f.mem_range')
  map_add' x₁ x₂ := ext fun t ↦ by
    change asympMap2 CutoffPair.canonical (x₁ + x₂) t =
      asympMap2 CutoffPair.canonical x₁ t + asympMap2 CutoffPair.canonical x₂ t; rw [map_add]; rfl
  map_smul' c x := ext fun t ↦ by
    change asympMap2 CutoffPair.canonical (c • x) t = c * asympMap2 CutoffPair.canonical x t
    rw [map_smul]; rfl
  norm_map' x := by
    change ‖Classical.choose (⟨asympMap2 CutoffPair.canonical x, ⟨x, rfl⟩⟩ :
      AsymptoticSobolev2).mem_range'‖ = ‖x‖
    rw [choose_eq rfl]

/-- Banach completeness of `AsymptoticSobolev2`. -/
instance instCompleteSpace : CompleteSpace AsymptoticSobolev2 :=
  (completeSpace_iff_isComplete_range
    equivSobolevAsymp2.symm.isometry.isUniformInducing).mpr <| by
    rw [equivSobolevAsymp2.symm.surjective.range_eq]; exact isComplete_univ

/-- Continuous linear inclusion `AsymptoticSobolev2 →L[ℝ] RealLineEnergySpace`. -/
def toEnergy : AsymptoticSobolev2 →L[ℝ] RealLineEnergySpace :=
  LinearMap.mkContinuous
    { toFun := toEnergyFun, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    ‖asympMap2 CutoffPair.canonical‖ fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, ← Classical.choose_spec f.mem_range']
      exact (asympMap2 CutoffPair.canonical).le_opNorm _

@[simp, grind =] theorem toEnergy_apply (f : AsymptoticSobolev2) (x : ℝ) : f.toEnergy x = f x := by
  rw [toEnergy]; rfl

/-- Injectivity of `AsymptoticSobolev2.toEnergy`. -/
theorem toEnergy_injective : Function.Injective toEnergy :=
  fun _ _ h ↦ ext fun x ↦ by simpa only [← toEnergy_apply] using congrArg (fun e ↦ e x) h

/-- Continuous linear weak-derivative map `AsymptoticSobolev2 →L[ℝ] Lp ℝ 2 volume`. -/
def dx : AsymptoticSobolev2 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  RealLineEnergySpace.dx.comp toEnergy

/-- Continuous linear inclusion `AsymptoticSobolev2 →L[ℝ] (ℝ →ᵇ ℝ)`. -/
def toBCF : AsymptoticSobolev2 →L[ℝ] (ℝ →ᵇ ℝ) :=
  RealLineEnergySpace.toBCF.comp toEnergy

@[simp, grind =] theorem toBCF_apply (f : AsymptoticSobolev2) (x : ℝ) : f.toBCF x = f x := by
  simp [toBCF]

/-- Every `f : AsymptoticSobolev2` is continuous on `ℝ`. -/
theorem continuous (f : AsymptoticSobolev2) : Continuous (f : ℝ → ℝ) := f.toEnergy.continuous

/-- Fundamental theorem of calculus for `f : AsymptoticSobolev2` along any interval `a..b`. -/
theorem sub_eq_intervalIntegral_dx (f : AsymptoticSobolev2) (a b : ℝ) :
    f b - f a = ∫ x in a..b, f.dx x := by rw [dx]; exact f.toEnergy.sub_eq_intervalIntegral_dx a b

/-- Continuous linear functional returning the spatial limit `lim_{t → +∞} f(t)`. -/
def limitAtTop : AsymptoticSobolev2 →L[ℝ] ℝ :=
  (WithLp.fstL 2 ℝ ℝ ℝ).comp
    ((WithLp.sndL 2 ℝ (W1p (volume : Measure ℝ) ⊤ 2) (WithLp 2 (ℝ × ℝ))).comp
      equivSobolevAsymp2.symm.toLinearIsometry.toContinuousLinearMap)

/-- Continuous linear functional returning the spatial limit `lim_{t → -∞} f(t)`. -/
def limitAtBot : AsymptoticSobolev2 →L[ℝ] ℝ :=
  (WithLp.sndL 2 ℝ ℝ ℝ).comp
    ((WithLp.sndL 2 ℝ (W1p (volume : Measure ℝ) ⊤ 2) (WithLp 2 (ℝ × ℝ))).comp
      equivSobolevAsymp2.symm.toLinearIsometry.toContinuousLinearMap)

/-- Every `f : AsymptoticSobolev2` converges to `f.limitAtTop` at `+∞`. -/
theorem tendsto_atTop (f : AsymptoticSobolev2) :
    Tendsto (f : ℝ → ℝ) atTop (𝓝 f.limitAtTop) := by
  have heq : (f : ℝ → ℝ) = (asympMap2 CutoffPair.canonical f.mem_range'.choose : ℝ → ℝ) :=
    funext fun t ↦ congrArg (fun e : RealLineEnergySpace ↦ e t) f.mem_range'.choose_spec.symm
  have hlim : f.limitAtTop = f.mem_range'.choose.snd.fst := by
    rw [limitAtTop, equivSobolevAsymp2]; rfl
  rw [heq, hlim]; exact tendsto_atTop_asympMap2 CutoffPair.canonical f.mem_range'.choose

/-- Every `f : AsymptoticSobolev2` converges to `f.limitAtBot` at `-∞`. -/
theorem tendsto_atBot (f : AsymptoticSobolev2) :
    Tendsto (f : ℝ → ℝ) atBot (𝓝 f.limitAtBot) := by
  have heq : (f : ℝ → ℝ) = (asympMap2 CutoffPair.canonical f.mem_range'.choose : ℝ → ℝ) :=
    funext fun t ↦ congrArg (fun e : RealLineEnergySpace ↦ e t) f.mem_range'.choose_spec.symm
  have hlim : f.limitAtBot = f.mem_range'.choose.snd.snd := by
    rw [limitAtBot, equivSobolevAsymp2]; rfl
  rw [heq, hlim]; exact tendsto_atBot_asympMap2 CutoffPair.canonical f.mem_range'.choose

/-- Every `f : AsymptoticSobolev2` belongs to `Set.range (asympMap2 χ)` for any `χ : CutoffPair`. -/
theorem mem_range_asympMap2 (f : AsymptoticSobolev2) (χ : CutoffPair) :
    f.toEnergy ∈ Set.range (asympMap2 χ) := by
  rw [range_asympMap2_eq χ CutoffPair.canonical, toEnergy]; exact f.mem_range'

/-- Right-tail `L²((0, ∞))` integrability of `x ↦ f x - f.limitAtTop` for
`f : AsymptoticSobolev2`. -/
theorem memLp_sub_limitAtTop_Ioi (f : AsymptoticSobolev2) :
    MemLp (fun x ↦ f x - f.limitAtTop) 2 (volume.restrict (Ioi 0)) := by
  let x := Classical.choose f.mem_range'
  have hx : ∀ t, asympMap2 CutoffPair.canonical x t = f t :=
    fun t ↦ congrArg (fun e : RealLineEnergySpace ↦ e t) (Classical.choose_spec f.mem_range')
  have hlim : f.limitAtTop = x.snd.fst := by rw [limitAtTop, equivSobolevAsymp2]; rfl
  refine (memLp_asympMap2_sub_fst_Ioi CutoffPair.canonical x).ae_eq
    (Eventually.of_forall fun t ↦ ?_)
  change asympMap2 CutoffPair.canonical x t - x.snd.fst = f t - f.limitAtTop; rw [hlim, hx t]

/-- Left-tail `L²((-∞, 0])` integrability of `x ↦ f x - f.limitAtBot` for
`f : AsymptoticSobolev2`. -/
theorem memLp_sub_limitAtBot_Iic (f : AsymptoticSobolev2) :
    MemLp (fun x ↦ f x - f.limitAtBot) 2 (volume.restrict (Iic 0)) := by
  let x := Classical.choose f.mem_range'
  have hx : ∀ t, asympMap2 CutoffPair.canonical x t = f t :=
    fun t ↦ congrArg (fun e : RealLineEnergySpace ↦ e t) (Classical.choose_spec f.mem_range')
  have hlim : f.limitAtBot = x.snd.snd := by rw [limitAtBot, equivSobolevAsymp2]; rfl
  refine (memLp_asympMap2_sub_snd_Iic CutoffPair.canonical x).ae_eq
    (Eventually.of_forall fun t ↦ ?_)
  change asympMap2 CutoffPair.canonical x t - x.snd.snd = f t - f.limitAtBot; rw [hlim, hx t]

private def inlAsymp2 : W1p (volume : Measure ℝ) ⊤ 2 →ₗᵢ[ℝ] SobolevAsymp2 where
  toFun u := WithLp.toLp 2 (u, 0)
  map_add' _ _ := WithLp.ofLp_injective 2 (Prod.ext rfl (zero_add (0 : WithLp 2 (ℝ × ℝ))).symm)
  map_smul' c _ := WithLp.ofLp_injective 2 (Prod.ext rfl (smul_zero c).symm)
  norm_map' u := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by rw [SobolevAsymp2.norm_sq_eq]; simp)

/-- Isometric continuous linear embedding `H¹(ℝ) →L[ℝ] AsymptoticSobolev2`. -/
def ofH1 : W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] AsymptoticSobolev2 :=
  (equivSobolevAsymp2.toLinearIsometry.comp inlAsymp2).toContinuousLinearMap

/-- Coercion of `AsymptoticSobolev2.ofH1 u` to `ℝ → ℝ` equals `h1ContinuousRep u`. -/
@[grind =] theorem coe_ofH1 (u : W1p (volume : Measure ℝ) ⊤ 2) :
    (ofH1 u : ℝ → ℝ) = h1ContinuousRep u := by ext t; simp [ofH1, equivSobolevAsymp2, inlAsymp2]

/-- Right spatial limit of `AsymptoticSobolev2.ofH1 u` vanishes. -/
@[grind =] theorem limitAtTop_ofH1 (u : W1p (volume : Measure ℝ) ⊤ 2) :
    (ofH1 u).limitAtTop = 0 := by
  rw [ofH1, limitAtTop]
  change (equivSobolevAsymp2.symm (equivSobolevAsymp2 (inlAsymp2 u))).snd.fst = 0
  rw [equivSobolevAsymp2.symm_apply_apply, inlAsymp2]; rfl

/-- Left spatial limit of `AsymptoticSobolev2.ofH1 u` vanishes. -/
@[grind =] theorem limitAtBot_ofH1 (u : W1p (volume : Measure ℝ) ⊤ 2) :
    (ofH1 u).limitAtBot = 0 := by
  rw [ofH1, limitAtBot]
  change (equivSobolevAsymp2.symm (equivSobolevAsymp2 (inlAsymp2 u))).snd.snd = 0
  rw [equivSobolevAsymp2.symm_apply_apply, inlAsymp2]; rfl

/-- Exact norm preservation of `AsymptoticSobolev2.ofH1`. -/
theorem norm_ofH1 (u : W1p (volume : Measure ℝ) ⊤ 2) : ‖ofH1 u‖ = ‖u‖ :=
  (equivSobolevAsymp2.toLinearIsometry.comp inlAsymp2).norm_map u

section Tail
variable (F : RealLineEnergySpace) (a b : ℝ)
  (ha : MemLp (fun x ↦ F x - a) 2 (volume.restrict (Ioi 0)))
  (hb : MemLp (fun x ↦ F x - b) 2 (volume.restrict (Iic 0)))

/-- Construct an element of `AsymptoticSobolev2` from `F : RealLineEnergySpace` and `L²` right/left
tail bounds `F - a ∈ L²((0, ∞))` and `F - b ∈ L²((-∞, 0])`. -/
def mkOfTail : AsymptoticSobolev2 :=
  ⟨F, (mem_range_asympMap2_iff CutoffPair.canonical F).mpr ⟨a, b, ha, hb⟩⟩

@[simp, grind =] theorem toEnergy_mkOfTail : (mkOfTail F a b ha hb).toEnergy = F := by
  rw [toEnergy, mkOfTail]; rfl

@[simp, grind =] theorem coe_mkOfTail : (mkOfTail F a b ha hb : ℝ → ℝ) = F := by rw [mkOfTail]

@[simp, grind =] theorem limitAtTop_mkOfTail : (mkOfTail F a b ha hb).limitAtTop = a :=
  eq_of_memLp_sub_infinite (by simp)
    (by simpa only [coe_mkOfTail] using (mkOfTail F a b ha hb).memLp_sub_limitAtTop_Ioi) ha

@[simp, grind =] theorem limitAtBot_mkOfTail : (mkOfTail F a b ha hb).limitAtBot = b :=
  eq_of_memLp_sub_infinite (by simp)
    (by simpa only [coe_mkOfTail] using (mkOfTail F a b ha hb).memLp_sub_limitAtBot_Iic) hb
end Tail

section CompBoundedDisp
variable (F : AsymptoticSobolev2) (G : RealLineEnergySpace) {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
  {M : ℝ} (hM : 0 ≤ M) (hφ_disp : ∀ x, |φ x - x| ≤ M) (hGF : ∀ x, G x = F (φ x))

/-- Construct `G ∈ AsymptoticSobolev2` when `G : RealLineEnergySpace` agrees pointwise with
`x ↦ F (φ x)` for `F : AsymptoticSobolev2` and a Borel measurable map `φ : ℝ → ℝ` of bounded
displacement `|φ x - x| ≤ M`. -/
def ofCompBoundedDisp : AsymptoticSobolev2 :=
  have hd := F.toEnergy.memLp_comp_sub_of_bounded_disp hφ_meas hM hφ_disp
  mkOfTail G F.limitAtTop F.limitAtBot
    (((hd.restrict (Ioi 0)).add F.memLp_sub_limitAtTop_Ioi).ae_eq
      (Eventually.of_forall fun x ↦ by simp only [Pi.add_apply, hGF x, toEnergy_apply]; ring))
    (((hd.restrict (Iic 0)).add F.memLp_sub_limitAtBot_Iic).ae_eq
      (Eventually.of_forall fun x ↦ by simp only [Pi.add_apply, hGF x, toEnergy_apply]; ring))

@[simp, grind =] theorem toEnergy_ofCompBoundedDisp :
    (ofCompBoundedDisp F G hφ_meas hM hφ_disp hGF).toEnergy = G := by
  rw [ofCompBoundedDisp, toEnergy_mkOfTail]

@[simp, grind =] theorem coe_ofCompBoundedDisp :
    (ofCompBoundedDisp F G hφ_meas hM hφ_disp hGF : ℝ → ℝ) = G := by
  rw [ofCompBoundedDisp, coe_mkOfTail]

@[simp, grind =] theorem limitAtTop_ofCompBoundedDisp :
    (ofCompBoundedDisp F G hφ_meas hM hφ_disp hGF).limitAtTop = F.limitAtTop := by
  rw [ofCompBoundedDisp, limitAtTop_mkOfTail]

@[simp, grind =] theorem limitAtBot_ofCompBoundedDisp :
    (ofCompBoundedDisp F G hφ_meas hM hφ_disp hGF).limitAtBot = F.limitAtBot := by
  rw [ofCompBoundedDisp, limitAtBot_mkOfTail]
end CompBoundedDisp

end AsymptoticSobolev2

private def toAsymptoticSobolev2Fun (f : AsymptoticSobolev1) : AsymptoticSobolev2 :=
  ⟨f.toEnergy, by
    obtain ⟨y, hy⟩ := f.mem_range'
    refine ⟨WithLp.toLp 2 (y.fst, WithLp.toLp 2 (y.snd, 0)), RealLineEnergySpace.ext fun t ↦ ?_⟩
    rw [AsymptoticSobolev1.toEnergy_apply,
      ← congrArg (fun e : RealLineEnergySpace ↦ e t) hy]; simp⟩

private def toAsymptoticSobolev2LI : AsymptoticSobolev1 →ₗᵢ[ℝ] AsymptoticSobolev2 where
  toFun := toAsymptoticSobolev2Fun
  map_add' f g := AsymptoticSobolev2.ext fun x ↦ by simp [toAsymptoticSobolev2Fun]
  map_smul' c f := AsymptoticSobolev2.ext fun x ↦ by simp [toAsymptoticSobolev2Fun]
  norm_map' f := by
    let y := Classical.choose f.mem_range'
    have hcoord : Classical.choose (toAsymptoticSobolev2Fun f).mem_range' =
        WithLp.toLp 2 (y.fst, WithLp.toLp 2 (y.snd, (0 : ℝ))) :=
      AsymptoticSobolev2.choose_eq <| RealLineEnergySpace.ext fun t ↦ by
        change asympMap2 CutoffPair.canonical _ t = f.toEnergy t
        rw [AsymptoticSobolev1.toEnergy_apply,
          ← congrArg (fun e : RealLineEnergySpace ↦ e t) (Classical.choose_spec f.mem_range')]
        simp [y]
    change ‖Classical.choose (toAsymptoticSobolev2Fun f).mem_range'‖ = ‖y‖
    rw [hcoord]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by rw [SobolevAsymp2.norm_sq_eq, SobolevAsymp1.norm_sq_eq]; simp)

/-- Isometric continuous linear inclusion `AsymptoticSobolev1 →L[ℝ] AsymptoticSobolev2`. -/
def toAsymptoticSobolev2 : AsymptoticSobolev1 →L[ℝ] AsymptoticSobolev2 :=
  toAsymptoticSobolev2LI.toContinuousLinearMap

@[simp, grind =] theorem coe_toAsymptoticSobolev2 (f : AsymptoticSobolev1) :
    (toAsymptoticSobolev2 f : ℝ → ℝ) = f := by
  ext x; rw [toAsymptoticSobolev2]; dsimp [toAsymptoticSobolev2LI, toAsymptoticSobolev2Fun]
  exact f.toEnergy_apply x

@[simp, grind =] theorem toEnergy_toAsymptoticSobolev2 (f : AsymptoticSobolev1) :
    (toAsymptoticSobolev2 f).toEnergy = f.toEnergy := by ext x; simp

@[simp, grind =] theorem limitAtTop_toAsymptoticSobolev2 (f : AsymptoticSobolev1) :
    (toAsymptoticSobolev2 f).limitAtTop = f.limitAtTop :=
  tendsto_nhds_unique (toAsymptoticSobolev2 f).tendsto_atTop
    (by simpa only [coe_toAsymptoticSobolev2] using f.tendsto_atTop)

@[simp, grind =] theorem limitAtBot_toAsymptoticSobolev2 (f : AsymptoticSobolev1) :
    (toAsymptoticSobolev2 f).limitAtBot = 0 :=
  tendsto_nhds_unique (toAsymptoticSobolev2 f).tendsto_atBot
    (by simpa only [coe_toAsymptoticSobolev2] using f.tendsto_atBot)

/-- Injectivity of `toAsymptoticSobolev2`. -/
theorem injective_toAsymptoticSobolev2 : Function.Injective toAsymptoticSobolev2 :=
  toAsymptoticSobolev2LI.injective

/-- Exact Euclidean norm preservation of `toAsymptoticSobolev2 : AsymptoticSobolev1 →L[ℝ]
AsymptoticSobolev2`. -/
theorem norm_toAsymptoticSobolev2 (f : AsymptoticSobolev1) : ‖toAsymptoticSobolev2 f‖ = ‖f‖ :=
  toAsymptoticSobolev2LI.norm_map f

/-! ### Section 5: Positive and negative separation witnesses -/

/-- Strict inclusion `H¹(ℝ) ⊊ E₂`: there exists `f : AsymptoticSobolev2` not lying in
`Set.range h1ContinuousRep`. -/
theorem exists_mem_asymptoticSobolev2_not_h1 :
    ∃ f : AsymptoticSobolev2, ¬ ∃ u : W1p (volume : Measure ℝ) ⊤ 2,
      (h1ContinuousRep u : ℝ → ℝ) = f := by
  let f := AsymptoticSobolev2.equivSobolevAsymp2 (WithLp.toLp 2 (0, WithLp.toLp 2 (1, 0)))
  refine ⟨f, fun ⟨u, hu⟩ ↦ one_ne_zero (tendsto_nhds_unique ?_
    ((zero_at_infty (h1ContinuousRep u)).mono_left atTop_le_cocompact))⟩
  rw [hu]; simpa [f, AsymptoticSobolev2.equivSobolevAsymp2] using
    tendsto_atTop_asympMap2 CutoffPair.canonical (WithLp.toLp 2 (0, WithLp.toLp 2 (1, 0)))

private def oscillatingLogWave (x : ℝ) : ℝ :=
  CutoffPair.canonical.chiPlus x * Real.sin (Real.log (x + 2))

private lemma oscillatingLogWave_eventually_zero {x : ℝ} (hx : ¬ -1 < x) :
    oscillatingLogWave =ᶠ[𝓝 x] 0 := by
  filter_upwards [Iio_mem_nhds (lt_of_le_of_lt (not_lt.mp hx) (by norm_num : (-1 : ℝ) < -1 / 2))]
    with y hy
  simp only [oscillatingLogWave, CutoffPair.canonical_chiPlus_apply,
    Real.smoothTransition.zero_of_nonpos (by linarith [mem_Iio.mp hy] : y + 1 / 2 ≤ 0),
    zero_mul, Pi.zero_apply]

private lemma contDiff_oscillatingLogWave : ContDiff ℝ ∞ oscillatingLogWave := by
  rw [contDiff_iff_contDiffAt]; intro x
  by_cases hx : -1 < x
  · exact (CutoffPair.canonical.contDiff_chiPlus.contDiffOn.mul
      (Real.contDiff_sin.comp_contDiffOn ((contDiffOn_id.add contDiffOn_const).log
        fun y hy ↦ by dsimp; linarith [mem_Ioi.mp hy]))).contDiffAt (Ioi_mem_nhds hx)
  · exact contDiffAt_const.congr_of_eventuallyEq (oscillatingLogWave_eventually_zero hx)

private lemma deriv_oscillatingLogWave_bound (x : ℝ) :
    ‖deriv oscillatingLogWave x‖ ≤
      ‖deriv CutoffPair.canonical.chiPlus x‖ + if -1 < x then (x + 2)⁻¹ else 0 := by
  split_ifs with hx
  · have hpos : 0 < x + 2 := by linarith
    have hd1 : HasDerivAt CutoffPair.canonical.chiPlus (deriv CutoffPair.canonical.chiPlus x) x :=
      ((CutoffPair.canonical.contDiff_chiPlus.of_le (by simp)).differentiable
        one_ne_zero x).hasDerivAt
    have hd2 : HasDerivAt (fun y : ℝ ↦ Real.sin (Real.log (y + 2)))
        (Real.cos (Real.log (x + 2)) * (x + 2)⁻¹) x := by
      simpa using (((hasDerivAt_id' x).add_const (2 : ℝ)).log hpos.ne').sin
    have hd : HasDerivAt oscillatingLogWave
        (deriv CutoffPair.canonical.chiPlus x * Real.sin (Real.log (x + 2)) +
          CutoffPair.canonical.chiPlus x * (Real.cos (Real.log (x + 2)) * (x + 2)⁻¹)) x :=
      hd1.mul hd2
    rw [hd.deriv, Real.norm_eq_abs]
    have h1 : |deriv CutoffPair.canonical.chiPlus x * Real.sin (Real.log (x + 2))| ≤
        |deriv CutoffPair.canonical.chiPlus x| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    have h2 : |CutoffPair.canonical.chiPlus x * (Real.cos (Real.log (x + 2)) * (x + 2)⁻¹)| ≤
        (x + 2)⁻¹ := by
      rw [abs_mul, abs_mul, abs_of_nonneg (CutoffPair.canonical.nonneg_chiPlus x),
        abs_of_pos (inv_pos.mpr hpos)]
      calc CutoffPair.canonical.chiPlus x * (|Real.cos (Real.log (x + 2))| * (x + 2)⁻¹)
          ≤ 1 * (1 * (x + 2)⁻¹) := mul_le_mul (CutoffPair.canonical.chiPlus_le_one x)
              (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (inv_pos.mpr hpos).le)
              (by positivity) zero_le_one
        _ = (x + 2)⁻¹ := by ring
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · have hd0 : deriv oscillatingLogWave x = 0 := by
      simpa using (oscillatingLogWave_eventually_zero hx).deriv_eq
    rw [hd0, norm_zero, add_zero]; exact norm_nonneg _

private lemma memLp_inv_add_two_Ioi :
    MemLp (fun x : ℝ ↦ if -1 < x then (x + 2)⁻¹ else 0) 2 (volume : Measure ℝ) := by
  have hint_shift : IntegrableOn (fun x : ℝ ↦ (x + 2) ^ (-2 : ℝ)) (Ioi (-1 : ℝ)) volume :=
    integrableOn_add_rpow_Ioi_of_lt (by norm_num) (by norm_num)
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ if -1 < x then (x + 2)⁻¹ else 0)
      (volume : Measure ℝ) := Measurable.aestronglyMeasurable <| Measurable.ite measurableSet_Ioi
    ((measurable_id.add measurable_const).inv) measurable_const
  rw [memLp_two_iff_integrable_sq hmeas]
  refine ((integrable_indicator_iff measurableSet_Ioi).mpr hint_shift).congr
    (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : -1 < x
  · dsimp only; rw [ite_eq_left hx, indicator_of_mem hx,
      show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two, inv_pow]
    ring
  · dsimp only; rw [ite_eq_right hx, indicator_of_notMem hx, sq, mul_zero]

/-- Strict inclusion `E₂ ⊊ E(ℝ)`: there exists `F : RealLineEnergySpace` outside
`Set.range (asympMap2 χ)` for every admissible cutoff pair `χ`. -/
theorem exists_mem_realLineEnergySpace_not_asymptoticSobolev2 :
    ∃ F : RealLineEnergySpace, ∀ χ : CutoffPair, F ∉ Set.range (asympMap2 χ) := by
  have hbdd : ∃ M, ∀ x, |oscillatingLogWave x| ≤ M := ⟨1, fun x ↦ by
    rw [oscillatingLogWave, abs_mul, abs_of_nonneg (CutoffPair.canonical.nonneg_chiPlus x)]
    simpa using mul_le_mul (CutoffPair.canonical.chiPlus_le_one x) (Real.abs_sin_le_one _)
      (abs_nonneg _) zero_le_one⟩
  have hderiv : MemLp (deriv oscillatingLogWave) 2 (volume : Measure ℝ) :=
    ((memLp_deriv_chiPlus CutoffPair.canonical).norm.add memLp_inv_add_two_Ioi).mono'
      ((contDiff_oscillatingLogWave.of_le (by simp)).continuous_deriv le_rfl).aestronglyMeasurable
      (Eventually.of_forall deriv_oscillatingLogWave_bound)
  let F : RealLineEnergySpace := RealLineEnergySpace.ofLocallyLipschitz hbdd
    ((contDiff_oscillatingLogWave.of_le (by simp)).contDiffOn.locallyLipschitzOn convex_univ) hderiv
  refine ⟨F, fun χ hmem ↦ ?_⟩
  obtain ⟨a, _, ha, _⟩ := (mem_range_asympMap2_iff χ F).mp hmem
  have hint_sq : IntegrableOn (fun x : ℝ ↦ (F x - a) ^ 2) (Ioi (0 : ℝ)) volume :=
    (memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mp ha
  let α : ℝ := if a ≤ 0 then Real.pi / 6 else 7 * Real.pi / 6
  let p : ℕ → ℝ := fun k ↦ Real.exp (2 * (k + 1 : ℕ) * Real.pi + α) - 2
  let q : ℕ → ℝ := fun k ↦ Real.exp (2 * (k + 1 : ℕ) * Real.pi + α + 2 * Real.pi / 3) - 2
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hα_ge : Real.pi / 6 ≤ α := by dsimp [α]; split_ifs <;> linarith
  have hα_le : α ≤ 7 * Real.pi / 6 := by dsimp [α]; split_ifs <;> linarith
  have hp_ge (k : ℕ) : 1 ≤ p k := by
    dsimp [p]; have hk : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
    nlinarith [Real.add_one_le_exp (2 * ((k + 1 : ℕ) : ℝ) * Real.pi + α)]
  have hpq (k : ℕ) : p k < q k := by
    dsimp [p, q]; linarith [Real.exp_lt_exp.mpr (by linarith :
      2 * (k + 1 : ℕ) * Real.pi + α < 2 * (k + 1 : ℕ) * Real.pi + α + 2 * Real.pi / 3)]
  have hsub_Ioi (k : ℕ) : Ioc (p k) (q k) ⊆ Ioi (0 : ℝ) := fun x hx ↦
    lt_of_lt_of_le (by linarith [hp_ge k] : (0 : ℝ) < p k) hx.1.le
  have hdisj : Pairwise fun j k ↦ Disjoint (Ioc (p j) (q j)) (Ioc (p k) (q k)) := by
    have hlt {j k : ℕ} (hjk : j < k) : q j < p k := by
      have hjk' : ((j + 1 : ℕ) : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_lt_succ hjk
      have hmul := mul_le_mul_of_nonneg_right hjk' (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      dsimp [p, q]; linarith [Real.exp_lt_exp.mpr (by linarith :
        2 * ((j + 1 : ℕ) : ℝ) * Real.pi + α + 2 * Real.pi / 3 <
          2 * ((k + 1 : ℕ) : ℝ) * Real.pi + α)]
    intro j k hjk; rw [Set.disjoint_iff]; rintro x ⟨hxj, hxk⟩
    rcases lt_trichotomy j k with h | rfl | h
    · exact absurd ((hxj.2.trans_lt (hlt h)).trans hxk.1) (lt_irrefl _)
    · exact absurd rfl hjk
    · exact absurd ((hxk.2.trans_lt (hlt h)).trans hxj.1) (lt_irrefl _)
  have hlen (k : ℕ) : 1 ≤ q k - p k := by
    dsimp [p, q]; have hk : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
    have h1 : 1 ≤ Real.exp (2 * ((k + 1 : ℕ) : ℝ) * Real.pi + α) := by
      nlinarith [Real.add_one_le_exp (2 * ((k + 1 : ℕ) : ℝ) * Real.pi + α)]
    have h2 : 1 ≤ Real.exp (2 * Real.pi / 3) - 1 := by
      linarith [Real.add_one_le_exp (2 * Real.pi / 3)]
    have hmul : Real.exp (2 * (k + 1 : ℕ) * Real.pi + α + 2 * Real.pi / 3) -
        Real.exp (2 * (k + 1 : ℕ) * Real.pi + α) =
        Real.exp (2 * (k + 1 : ℕ) * Real.pi + α) * (Real.exp (2 * Real.pi / 3) - 1) := by
      rw [Real.exp_add]; ring
    nlinarith
  have hval (k : ℕ) {x : ℝ} (hx : x ∈ Ioc (p k) (q k)) : 1 / 4 ≤ (F x - a) ^ 2 := by
    have hx1 : 1 ≤ x := (hp_ge k).trans hx.1.le; have hx2 : 0 < x + 2 := by linarith
    have hFx : F x = Real.sin (Real.log (x + 2)) := by
      have hco : F x = oscillatingLogWave x := by simp [F]
      rw [hco, oscillatingLogWave, CutoffPair.canonical.chiPlus_eq_one_of_one_le hx1, one_mul]
    have hlog_lb : 2 * (k + 1 : ℕ) * Real.pi + α < Real.log (x + 2) := by
      rw [← Real.exp_lt_exp, Real.exp_log hx2]; linarith [hx.1]
    have hlog_ub : Real.log (x + 2) ≤ 2 * (k + 1 : ℕ) * Real.pi + α + 2 * Real.pi / 3 := by
      rw [← Real.exp_le_exp, Real.exp_log hx2]; linarith [hx.2]
    let t : ℝ := Real.log (x + 2) - 2 * (k + 1 : ℕ) * Real.pi
    have hsin_eq : Real.sin (Real.log (x + 2)) = Real.sin t := by
      rw [show Real.log (x + 2) = t + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) by dsimp [t]; ring,
        Real.sin_add_nat_mul_two_pi]
    have hsin_Icc : ∀ s ∈ Icc (Real.pi / 6) (5 * Real.pi / 6), 1 / 2 ≤ Real.sin s := fun s hs ↦ by
      rcases le_total s (Real.pi / 2) with hs1 | hs2
      · rw [← Real.sin_pi_div_six]
        exact Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [hs.1], by linarith⟩ ⟨by linarith [hs.1], hs1⟩ hs.1
      · rw [← Real.sin_pi_sub s, ← Real.sin_pi_div_six]
        exact Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith, by linarith⟩ ⟨by linarith [hs.2], by linarith⟩ (by linarith [hs.2])
    have habs : 1 / 2 ≤ |F x - a| := by
      rw [hFx, hsin_eq]
      by_cases ha0 : a ≤ 0
      · have hα : α = Real.pi / 6 := ite_eq_left ha0
        have hsin := hsin_Icc t ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
        rw [abs_of_nonneg (by linarith)]; linarith
      · have hα : α = 7 * Real.pi / 6 := ite_eq_right ha0
        have hsin := hsin_Icc (t - Real.pi) ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
        have hneg : Real.sin t = -Real.sin (t - Real.pi) := by
          conv_lhs => rw [← sub_add_cancel t Real.pi]; exact Real.sin_add_pi (t - Real.pi)
        rw [abs_of_neg (by linarith [not_le.mp ha0])]; linarith
    calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
      _ ≤ |F x - a| ^ 2 := pow_le_pow_left₀ (by norm_num) habs 2
      _ = (F x - a) ^ 2 := sq_abs _
  have hint_lb (k : ℕ) : 1 / 4 ≤ ∫ x in Ioc (p k) (q k), (F x - a) ^ 2 := by
    have hfin : volume (Ioc (p k) (q k)) ≠ ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    have h1 := setIntegral_mono_on (integrableOn_const hfin)
      (hint_sq.mono_set (hsub_Ioi k)) measurableSet_Ioc (fun x hx ↦ hval k hx)
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_pos.mpr (hpq k)).le] at h1
    linarith [hlen k]
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * ∫ x in Ioi (0 : ℝ), (F x - a) ^ 2)
  have hsum : (N : ℝ) * (1 / 4) ≤ ∫ x in Ioi (0 : ℝ), (F x - a) ^ 2 := by
    calc (N : ℝ) * (1 / 4) = ∑ _ ∈ Finset.range N, (1 / 4 : ℝ) := by simp
      _ ≤ ∑ k ∈ Finset.range N, ∫ x in Ioc (p k) (q k), (F x - a) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ hint_lb k
      _ = ∫ x in (⋃ k ∈ Finset.range N, Ioc (p k) (q k)), (F x - a) ^ 2 :=
          (integral_biUnion_finset (Finset.range N) (fun _ _ ↦ measurableSet_Ioc)
            (hdisj.set_pairwise _) (fun k _ ↦ hint_sq.mono_set (hsub_Ioi k))).symm
      _ ≤ ∫ x in Ioi (0 : ℝ), (F x - a) ^ 2 :=
          setIntegral_mono_set hint_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Eventually.of_forall fun x hx ↦ by
              rcases mem_iUnion₂.mp hx with ⟨k, _, hxk⟩; exact hsub_Ioi k hxk)
  linarith

end MeasureTheory
