/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SectorialCalculus.RealAnalyticSemigroup
public import PaperLib.Analysis.Semigroups.Balakrishnan
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import PaperLib.Analysis.Normed.ComplexificationSpectrum
import TauCeti.Analysis.Semigroups.Complexification
import TauCeti.Analysis.Semigroups.Generator.ComplexLinear

/-!
# Real Negative Fractional Powers and Fractional Power Spaces

This module develops real negative fractional powers $\Lambda^{-r}$ ($r \in \mathbb{R}$) and
fractional power Banach spaces $X^\alpha = D(\Lambda^\alpha)$ for zero-shift real sectorial
operators $\Lambda$ on real Banach spaces $X$ (Henry [1981, §1.4]).

## Main declarations

* `LinearPMap.IsShiftedRealSectorial.complexGenerator_complexify_semigroup`,
  `zero_mem_resolventSet_complexGenerator`, `exists_hasGrowthBound_complexify`:
  complexified generator, zero-resolvent, and growth-bound properties for zero-shift real
  sectorial operators.
* `LinearPMap.IsShiftedRealSectorial.realNegPow`, `realNegPow_def`, `realNegPow_apply`,
  `complexify_realNegPow`, `realNegPow_of_neg`, `realNegPow_zero`,
  `zero_mem_realResolventSet`, `realNegPow_natCast`, `realNegPow_one`,
  `realNegPow_one_eq_neg_resolvent`, `realNegPow_add`, `realNegPow_pow`,
  `realOperator_realNegPow_comm`, `resolvent_realNegPow_comm`, `realNegPow_injective`,
  `isCompactOperator_realNegPow`: real negative fractional powers $\Lambda^{-r}$.
* `LinearPMap.FractionalPowerSpace`, `FractionalPowerSpace.powApply`,
  `FractionalPowerSpace.powCLE`, `FractionalPowerSpace.inclCLM`,
  `FractionalPowerSpace.embedCLM`, `FractionalPowerSpace.isCompactOperator_embedCLM`,
  `FractionalPowerSpace.semigroupOnPow`, `FractionalPowerSpace.norm_semigroupOnPow_le_exp`:
  the fractional power Banach spaces $X^\alpha$, embeddings, and restricted semigroup action.

## Source correspondence

* D. Henry, *Geometric Theory of Semilinear Parabolic Equations*, LNM 840, Springer, 1981, §1.4.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Interval NNReal Real

namespace LinearPMap

open TauCeti TauCeti.Complexification TauCeti.Semigroups

/-! ### 1. Real negative fractional powers `IsShiftedRealSectorial.realNegPow` -/

section RealNegPowHelpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private def conjRealCLM (Y : Type*) [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] :
    Complexification Y →L[ℝ] Complexification Y where
  toFun := conj Y
  map_add' u v := (conj Y).map_add u v
  map_smul' r z := by apply Complexification.ext <;> simp
  cont := by simpa only [coe_conjCLE] using (conjCLE Y).continuous

@[simp]
private lemma conjRealCLM_apply {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (z : Complexification Y) : conjRealCLM Y z = conj Y z := (rfl)

private lemma complexify_neg {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (A : Y →ₗ.[ℝ] Y) :
    (-A).complexify = -A.complexify := by
  refine LinearPMap.ext (by ext z; simp) fun z hz1 hz2 ↦ ?_
  apply Complexification.ext <;> simp

omit [CompleteSpace X] in
private lemma complexify_generator_eq (S : StronglyContinuousSemigroup X) :
    S.generator.complexify = S.complexify.complexGenerator S.isComplexLinear_complexify := by
  refine LinearPMap.eq_of_eq_graph ?_
  ext ⟨z, w⟩
  rw [LinearPMap.mem_graph_complexify_iff, S.mem_complexify_complexGenerator_graph_iff]

/-- For a zero-shift real sectorial operator `Λ`, the complex generator of
`hΛ.semigroup.complexify` is `-Λ.complexify`. -/
theorem IsShiftedRealSectorial.complexGenerator_complexify_semigroup {Λ : X →ₗ.[ℝ] X} {ω : ℝ}
    (hΛ : Λ.IsShiftedRealSectorial 0 ω) :
    hΛ.semigroup.complexify.complexGenerator hΛ.semigroup.isComplexLinear_complexify =
      -Λ.complexify := by
  rw [← complexify_generator_eq hΛ.semigroup, hΛ.generator_semigroup, complexify_neg]

omit [CompleteSpace X] in
private lemma zero_mem_resolventSet_complexify {Λ : X →ₗ.[ℝ] X} {ω : ℝ}
    (hΛ : Λ.IsShiftedRealSectorial 0 ω) :
    (0 : ℂ) ∈ Λ.complexify.resolventSet := by
  simpa only [Complex.ofReal_zero, neg_zero, subScalar_zero] using hΛ.zero_mem_resolventSet

/-- Zero lies in the resolvent set of the complex generator of `hΛ.semigroup.complexify`. -/
theorem IsShiftedRealSectorial.zero_mem_resolventSet_complexGenerator {Λ : X →ₗ.[ℝ] X} {ω : ℝ}
    (hΛ : Λ.IsShiftedRealSectorial 0 ω) :
    (0 : ℂ) ∈ (hΛ.semigroup.complexify.complexGenerator
      hΛ.semigroup.isComplexLinear_complexify).resolventSet := by
  rw [hΛ.complexGenerator_complexify_semigroup, ← neg_zero, LinearPMap.mem_resolventSet_neg_iff]
  exact zero_mem_resolventSet_complexify hΛ

/-- The complexified semigroup `hΛ.semigroup.complexify` admits a growth bound `(0, M)` with
`M ≥ 1`. -/
theorem IsShiftedRealSectorial.exists_hasGrowthBound_complexify {Λ : X →ₗ.[ℝ] X} {ω : ℝ}
    (hΛ : Λ.IsShiftedRealSectorial 0 ω) :
    ∃ M : ℝ, 1 ≤ M ∧ hΛ.semigroup.complexify.HasGrowthBound 0 M := by
  obtain ⟨M, hM1, hb⟩ := hΛ.exists_hasGrowthBound_semigroup
  exact ⟨M, hM1,
    (StronglyContinuousSemigroup.hasGrowthBound_complexify_iff hΛ.semigroup 0 M).mpr hb⟩

private lemma resolvent_complexGenerator_conj {Λ : X →ₗ.[ℝ] X} {ω : ℝ}
    (hΛ : Λ.IsShiftedRealSectorial 0 ω) {z : ℂ}
    (hz : z ∈ (hΛ.semigroup.complexify.complexGenerator
      hΛ.semigroup.isComplexLinear_complexify).resolventSet)
    (w : Complexification X) :
    (hΛ.semigroup.complexify.complexGenerator
      hΛ.semigroup.isComplexLinear_complexify).resolvent (star z) (conj X w) =
      conj X ((hΛ.semigroup.complexify.complexGenerator
        hΛ.semigroup.isComplexLinear_complexify).resolvent z w) := by
  rw [hΛ.complexGenerator_complexify_semigroup] at hz ⊢
  have hz' : -z ∈ Λ.complexify.resolventSet :=
    LinearPMap.mem_resolventSet_neg_iff.mp (by simpa only [neg_neg] using hz)
  have hstar : star (-z) = -(star z) := by simp
  have hzstar : -(star z) ∈ Λ.complexify.resolventSet := by
    rw [← hstar]
    exact LinearPMap.conj_mem_resolventSet_complexify_iff.mpr hz'
  have hL : (-Λ.complexify).resolvent (star z) = -(Λ.complexify.resolvent (-(star z))) := by
    conv_lhs => rw [← neg_neg (star z)]
    exact LinearPMap.resolvent_neg hzstar
  have hR : (-Λ.complexify).resolvent z = -(Λ.complexify.resolvent (-z)) := by
    conv_lhs => rw [← neg_neg z]
    exact LinearPMap.resolvent_neg hz'
  rw [hL, hR, _root_.neg_apply, _root_.neg_apply, ← hstar, (conj X).map_neg,
    LinearPMap.resolvent_complexify_conj hz', conj_conj]

private lemma resolvent_complexGenerator_pow_conj {Λ : X →ₗ.[ℝ] X} {ω : ℝ}
    (hΛ : Λ.IsShiftedRealSectorial 0 ω) (n : ℕ) (w : Complexification X) :
    ((hΛ.semigroup.complexify.complexGenerator
      hΛ.semigroup.isComplexLinear_complexify).resolvent 0 ^ n) (conj X w) =
      conj X (((hΛ.semigroup.complexify.complexGenerator
        hΛ.semigroup.isComplexLinear_complexify).resolvent 0 ^ n) w) := by
  have h0 : ∀ v : Complexification X,
      (hΛ.semigroup.complexify.complexGenerator
        hΛ.semigroup.isComplexLinear_complexify).resolvent 0 (conj X v) =
        conj X ((hΛ.semigroup.complexify.complexGenerator
          hΛ.semigroup.isComplexLinear_complexify).resolvent 0 v) := fun v ↦ by
    simpa only [star_zero] using
      resolvent_complexGenerator_conj hΛ hΛ.zero_mem_resolventSet_complexGenerator v
  induction n generalizing w with
  | zero => simp [ContinuousLinearMap.one_def]
  | succ n ih =>
    rw [_root_.pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, h0, ih]

private lemma balakrishnanInv_conj {Λ : X →ₗ.[ℝ] X} {ω : ℝ}
    (hΛ : Λ.IsShiftedRealSectorial 0 ω) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (w : Complexification X) :
    hΛ.semigroup.complexify.balakrishnanInv hΛ.semigroup.isComplexLinear_complexify θ
        (conj X w) =
      conj X (hΛ.semigroup.complexify.balakrishnanInv
        hΛ.semigroup.isComplexLinear_complexify θ w) := by
  set S_C := hΛ.semigroup.complexify
  set hS_C := hΛ.semigroup.isComplexLinear_complexify
  obtain ⟨M, _, hb⟩ := hΛ.exists_hasGrowthBound_complexify
  have h0 := hΛ.zero_mem_resolventSet_complexGenerator
  rw [S_C.balakrishnanInv_apply hS_C hb h0 hθ0 hθ1 w,
    S_C.balakrishnanInv_apply hS_C hb h0 hθ0 hθ1 (conj X w)]
  have hint : IntegrableOn (fun s : ℝ ↦
      (s ^ (-θ) : ℝ) • (S_C.complexGenerator hS_C).resolvent (s : ℂ) w) (Ioi 0) :=
    ((ContinuousLinearMap.apply ℂ (Complexification X) w).restrictScalars ℝ).integrable_comp
      (S_C.integrableOn_rpow_neg_smul_resolvent hS_C hb h0 hθ0 hθ1)
  have hconj_smul : conj X ((Real.sin (Real.pi * θ) / Real.pi) •
      ∫ s in Ioi (0 : ℝ), (s ^ (-θ) : ℝ) • (S_C.complexGenerator hS_C).resolvent (s : ℂ) w) =
      (Real.sin (Real.pi * θ) / Real.pi) •
        conjRealCLM X (∫ s in Ioi (0 : ℝ),
          (s ^ (-θ) : ℝ) • (S_C.complexGenerator hS_C).resolvent (s : ℂ) w) := by
    change conjRealCLM X ((Real.sin (Real.pi * θ) / Real.pi) • _) = _
    rw [ContinuousLinearMap.map_smul]
  rw [hconj_smul, ← (conjRealCLM X).integral_comp_comm hint]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hs0 : 0 < s := mem_Ioi.mp hs
  have hs_mem := S_C.mem_resolventSet_complexGenerator hS_C hb
    (by simpa using hs0 : (0 : ℝ) < (s : ℂ).re)
  have hres := resolvent_complexGenerator_conj hΛ hs_mem w
  rw [Complex.star_def, Complex.conj_ofReal] at hres
  rw [ContinuousLinearMap.map_smul, conjRealCLM_apply, ← hres]

private lemma negPow_complexify_conj {Λ : X →ₗ.[ℝ] X} {ω : ℝ}
    (hΛ : Λ.IsShiftedRealSectorial 0 ω) (r : ℝ) (w : Complexification X) :
    hΛ.semigroup.complexify.negPow hΛ.semigroup.isComplexLinear_complexify r (conj X w) =
      conj X (hΛ.semigroup.complexify.negPow hΛ.semigroup.isComplexLinear_complexify r w) := by
  set S_C := hΛ.semigroup.complexify
  set hS_C := hΛ.semigroup.isComplexLinear_complexify
  rw [S_C.negPow_def]
  split_ifs with hr hθ
  · simp
  · exact resolvent_complexGenerator_pow_conj hΛ ⌊r⌋₊ w
  · have hr_nn : 0 ≤ r := not_lt.mp hr
    have hθ0 : 0 < r - (⌊r⌋₊ : ℝ) :=
      lt_of_le_of_ne (sub_nonneg.mpr (Nat.floor_le hr_nn)) (Ne.symm hθ)
    have hθ1 : r - (⌊r⌋₊ : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one r)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      balakrishnanInv_conj hΛ hθ0 hθ1 w, resolvent_complexGenerator_pow_conj hΛ ⌊r⌋₊]

private lemma negPow_complexify_ofReal_eq {Λ : X →ₗ.[ℝ] X} {ω : ℝ}
    (hΛ : Λ.IsShiftedRealSectorial 0 ω) (r : ℝ) (x : X) :
    hΛ.semigroup.complexify.negPow hΛ.semigroup.isComplexLinear_complexify r (ofReal x) =
      ofReal ((hΛ.semigroup.complexify.negPow
        hΛ.semigroup.isComplexLinear_complexify r (ofReal x)).re) := by
  have h := negPow_complexify_conj hΛ r (ofReal x)
  rw [conj_ofReal] at h
  have him := congrArg Complexification.im h
  rw [conj_im] at him
  have h2 : (2 : ℝ) •
      (hΛ.semigroup.complexify.negPow
        hΛ.semigroup.isComplexLinear_complexify r (ofReal x)).im = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr him
  have him0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
  exact Complexification.ext (ofReal_re _).symm (him0.trans (ofReal_im _).symm)

private lemma complexify_clm_injective {Y Z : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z] :
    Function.Injective (ContinuousLinearMap.complexify : (Y →L[ℝ] Z) → _) := by
  intro f g h
  ext x
  have hre := congrArg Complexification.re (DFunLike.congr_fun h (ofReal x))
  simpa only [ContinuousLinearMap.complexify_ofReal, ofReal_re] using hre

private lemma integral_mem_closed_submodule {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (W : Submodule ℝ E) (hW : _root_.IsClosed (W : Set E)) {f : α → E}
    (hf_int : Integrable f μ) (hf_mem : ∀ᵐ a ∂μ, f a ∈ W) :
    ∫ a, f a ∂μ ∈ W := by
  by_contra hnot
  obtain ⟨φ, u, hφW, huφ⟩ := geometric_hahn_banach_closed_point W.convex hW hnot
  have hu_pos : 0 < u := by simpa only [ContinuousLinearMap.map_zero] using hφW 0 W.zero_mem
  have hφ_zero : ∀ w ∈ W, φ w = 0 := fun w hw ↦ by
    apply le_antisymm
    · by_contra hw_pos; push Not at hw_pos
      have hc := hφW (((u + 1) / φ w) • w) (W.smul_mem _ hw)
      rw [ContinuousLinearMap.map_smul, smul_eq_mul, div_mul_cancel₀ _ hw_pos.ne'] at hc; linarith
    · by_contra hw_neg; push Not at hw_neg
      have hnw : 0 < φ (-w) := by rw [ContinuousLinearMap.map_neg]; linarith
      have hc := hφW (((u + 1) / φ (-w)) • (-w)) (W.smul_mem _ (W.neg_mem hw))
      rw [ContinuousLinearMap.map_smul, smul_eq_mul, div_mul_cancel₀ _ hnw.ne'] at hc; linarith
  have hφ_int : φ (∫ a, f a ∂μ) = 0 := by
    rw [← φ.integral_comp_comm hf_int]
    exact integral_eq_zero_of_ae (hf_mem.mono fun a ha ↦ hφ_zero (f a) ha)
  linarith

end RealNegPowHelpers

section RealNegPowDef

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {Λ : X →ₗ.[ℝ] X} {ω : ℝ}

/-- The real negative fractional power $\Lambda^{-r} : X \to X$ of a zero-shift real sectorial
operator $\Lambda$, obtained by restricting the Balakrishnan fractional inverse power of the
complexified semigroup `hΛ.semigroup.complexify` to real vectors. -/
def IsShiftedRealSectorial.realNegPow (hΛ : Λ.IsShiftedRealSectorial 0 ω) (r : ℝ) : X →L[ℝ] X :=
  (reCLM X).comp
    (((hΛ.semigroup.complexify.negPow hΛ.semigroup.isComplexLinear_complexify r).restrictScalars
        ℝ).comp
      (ofRealLI X).toContinuousLinearMap)

/-- Definitional unfolding of `IsShiftedRealSectorial.realNegPow`. -/
theorem IsShiftedRealSectorial.realNegPow_def (hΛ : Λ.IsShiftedRealSectorial 0 ω) (r : ℝ) :
    hΛ.realNegPow r = (reCLM X).comp
      (((hΛ.semigroup.complexify.negPow hΛ.semigroup.isComplexLinear_complexify r).restrictScalars
          ℝ).comp
        (ofRealLI X).toContinuousLinearMap) := (rfl)

/-- Pointwise evaluation of `IsShiftedRealSectorial.realNegPow`. -/
theorem IsShiftedRealSectorial.realNegPow_apply (hΛ : Λ.IsShiftedRealSectorial 0 ω) (r : ℝ)
    (x : X) :
    hΛ.realNegPow r x =
      (hΛ.semigroup.complexify.negPow hΛ.semigroup.isComplexLinear_complexify r (ofReal x)).re := by
  simp [realNegPow_def]

/-- Complexifying `hΛ.realNegPow r` recovers the complex `negPow` operator on
`Complexification X`. -/
theorem IsShiftedRealSectorial.complexify_realNegPow (hΛ : Λ.IsShiftedRealSectorial 0 ω)
    (r : ℝ) :
    (hΛ.realNegPow r).complexify =
      hΛ.semigroup.complexify.negPow hΛ.semigroup.isComplexLinear_complexify r := by
  refine ((ContinuousLinearMap.eq_complexify_iff (hΛ.realNegPow r) _).mpr fun x ↦ ?_).symm
  rw [IsShiftedRealSectorial.realNegPow_apply]
  exact negPow_complexify_ofReal_eq hΛ r x

/-- For negative exponents `r < 0`, `hΛ.realNegPow r = 0`. -/
theorem IsShiftedRealSectorial.realNegPow_of_neg (hΛ : Λ.IsShiftedRealSectorial 0 ω)
    {r : ℝ} (hr : r < 0) : hΛ.realNegPow r = 0 := by
  apply complexify_clm_injective
  rw [hΛ.complexify_realNegPow r, ContinuousLinearMap.complexify_zero,
    StronglyContinuousSemigroup.negPow_def, ite_eq_left_iff.mpr (fun h ↦ absurd hr h)]

/-- At `r = 0`, `hΛ.realNegPow 0` is the identity operator on `X`. -/
@[simp, grind =]
theorem IsShiftedRealSectorial.realNegPow_zero (hΛ : Λ.IsShiftedRealSectorial 0 ω) :
    hΛ.realNegPow 0 = ContinuousLinearMap.id ℝ X := by
  apply complexify_clm_injective
  rw [hΛ.complexify_realNegPow 0, StronglyContinuousSemigroup.negPow_zero,
    ContinuousLinearMap.complexify_id]

omit [CompleteSpace X] in
/-- Zero lies in the real resolvent set of `Λ` whenever `Λ.IsShiftedRealSectorial 0 ω`. -/
theorem IsShiftedRealSectorial.zero_mem_realResolventSet (hΛ : Λ.IsShiftedRealSectorial 0 ω) :
    (0 : ℝ) ∈ Λ.resolventSet := by
  simpa only [neg_zero] using hΛ.neg_shift_mem_resolventSet

/-- At natural exponents `n : ℕ`, `hΛ.realNegPow n = ((-Λ).resolvent 0) ^ n`. -/
@[simp, grind =]
theorem IsShiftedRealSectorial.realNegPow_natCast (hΛ : Λ.IsShiftedRealSectorial 0 ω) (n : ℕ) :
    hΛ.realNegPow (n : ℝ) = (-Λ).resolvent 0 ^ n := by
  apply complexify_clm_injective
  have h0 : (0 : ℝ) ∈ (-Λ).resolventSet := by
    rw [← neg_zero, LinearPMap.mem_resolventSet_neg_iff]
    exact hΛ.zero_mem_realResolventSet
  rw [hΛ.complexify_realNegPow (n : ℝ), StronglyContinuousSemigroup.negPow_natCast,
    hΛ.complexGenerator_complexify_semigroup, ContinuousLinearMap.complexify_pow,
    ← LinearPMap.resolvent_complexify_ofReal h0, Complex.ofReal_zero, complexify_neg]

/-- At `r = 1`, `hΛ.realNegPow 1 = (-Λ).resolvent 0`. -/
@[simp, grind =]
theorem IsShiftedRealSectorial.realNegPow_one (hΛ : Λ.IsShiftedRealSectorial 0 ω) :
    hΛ.realNegPow 1 = (-Λ).resolvent 0 := by
  have h := hΛ.realNegPow_natCast 1
  rw [Nat.cast_one, _root_.pow_one] at h
  exact h

/-- Equivalently, `hΛ.realNegPow 1 = -(Λ.resolvent 0)`. -/
theorem IsShiftedRealSectorial.realNegPow_one_eq_neg_resolvent
    (hΛ : Λ.IsShiftedRealSectorial 0 ω) :
    hΛ.realNegPow 1 = -(Λ.resolvent 0) := by
  rw [hΛ.realNegPow_one]
  simpa only [neg_zero] using LinearPMap.resolvent_neg hΛ.zero_mem_realResolventSet

/-- **Semigroup law for `realNegPow`**: for `0 ≤ r₁` and `0 ≤ r₂`,
`hΛ.realNegPow r₁ ∘L hΛ.realNegPow r₂ = hΛ.realNegPow (r₁ + r₂)`. -/
theorem IsShiftedRealSectorial.realNegPow_add (hΛ : Λ.IsShiftedRealSectorial 0 ω)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    hΛ.realNegPow r₁ ∘L hΛ.realNegPow r₂ = hΛ.realNegPow (r₁ + r₂) := by
  apply complexify_clm_injective
  obtain ⟨M, _, hb⟩ := hΛ.exists_hasGrowthBound_complexify
  have h0 := hΛ.zero_mem_resolventSet_complexGenerator
  rw [ContinuousLinearMap.complexify_comp, hΛ.complexify_realNegPow r₁,
    hΛ.complexify_realNegPow r₂, hΛ.complexify_realNegPow (r₁ + r₂),
    StronglyContinuousSemigroup.negPow_add _ hb h0 hr₁ hr₂]

/-- Natural-number power law for `realNegPow`. -/
theorem IsShiftedRealSectorial.realNegPow_pow (hΛ : Λ.IsShiftedRealSectorial 0 ω)
    {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    hΛ.realNegPow r ^ m = hΛ.realNegPow ((m : ℝ) * r) := by
  apply complexify_clm_injective
  obtain ⟨M, _, hb⟩ := hΛ.exists_hasGrowthBound_complexify
  have h0 := hΛ.zero_mem_resolventSet_complexGenerator
  rw [ContinuousLinearMap.complexify_pow, hΛ.complexify_realNegPow r,
    hΛ.complexify_realNegPow ((m : ℝ) * r),
    StronglyContinuousSemigroup.negPow_pow _ hb h0 hr m]

/-- The generated semigroup `hΛ.semigroup.realOperator t` commutes with `hΛ.realNegPow r`. -/
theorem IsShiftedRealSectorial.realOperator_realNegPow_comm (hΛ : Λ.IsShiftedRealSectorial 0 ω)
    (r t : ℝ) (x : X) :
    hΛ.semigroup.realOperator t (hΛ.realNegPow r x) =
      hΛ.realNegPow r (hΛ.semigroup.realOperator t x) := by
  obtain ⟨M, _, hb⟩ := hΛ.exists_hasGrowthBound_complexify
  have h0 := hΛ.zero_mem_resolventSet_complexGenerator
  have hcomm := hΛ.semigroup.complexify.realOperator_negPow_comm
    hΛ.semigroup.isComplexLinear_complexify hb h0 r t (ofReal x)
  rw [hΛ.semigroup.complexify_realOperator t] at hcomm
  have hL : (hΛ.semigroup.realOperator t).complexify.restrictScalars ℝ
      (hΛ.semigroup.complexify.negPow hΛ.semigroup.isComplexLinear_complexify r (ofReal x)) =
      ofReal (hΛ.semigroup.realOperator t (hΛ.realNegPow r x)) := by
    rw [← hΛ.complexify_realNegPow r, ContinuousLinearMap.complexify_ofReal]
    simp [ContinuousLinearMap.coe_restrictScalars']
  have hR : hΛ.semigroup.complexify.negPow hΛ.semigroup.isComplexLinear_complexify r
      ((hΛ.semigroup.realOperator t).complexify.restrictScalars ℝ (ofReal x)) =
      ofReal (hΛ.realNegPow r (hΛ.semigroup.realOperator t x)) := by
    rw [← hΛ.complexify_realNegPow r]
    simp [ContinuousLinearMap.coe_restrictScalars']
  rw [hL, hR] at hcomm
  simpa only [ofReal_re] using congrArg Complexification.re hcomm

/-- Resolvents of `Λ` commute with `hΛ.realNegPow r`. -/
theorem IsShiftedRealSectorial.resolvent_realNegPow_comm (hΛ : Λ.IsShiftedRealSectorial 0 ω)
    {μ : ℝ} (hμ : μ ∈ Λ.resolventSet) (r : ℝ) :
    Λ.resolvent μ ∘L hΛ.realNegPow r = hΛ.realNegPow r ∘L Λ.resolvent μ := by
  apply complexify_clm_injective
  obtain ⟨M, _, hb⟩ := hΛ.exists_hasGrowthBound_complexify
  have h0 := hΛ.zero_mem_resolventSet_complexGenerator
  have hμ' : -μ ∈ (-Λ).resolventSet :=
    LinearPMap.mem_resolventSet_neg_iff.mpr (by simpa only [neg_neg] using hμ)
  have hμC : (-(μ : ℂ)) ∈ (hΛ.semigroup.complexify.complexGenerator
      hΛ.semigroup.isComplexLinear_complexify).resolventSet := by
    rw [hΛ.complexGenerator_complexify_semigroup, LinearPMap.mem_resolventSet_neg_iff]
    exact LinearPMap.ofReal_mem_resolventSet_complexify_iff.mpr hμ
  have hres_neg_μ : (-Λ).resolvent (-μ) = -(Λ.resolvent μ) := LinearPMap.resolvent_neg hμ
  have hres_eq : (Λ.resolvent μ).complexify =
      -((hΛ.semigroup.complexify.complexGenerator
        hΛ.semigroup.isComplexLinear_complexify).resolvent (-(μ : ℂ))) := by
    rw [hΛ.complexGenerator_complexify_semigroup, ← complexify_neg,
      ← Complex.ofReal_neg, LinearPMap.resolvent_complexify_ofReal hμ',
      hres_neg_μ, ContinuousLinearMap.complexify_neg, neg_neg]
  rw [ContinuousLinearMap.complexify_comp, ContinuousLinearMap.complexify_comp,
    hΛ.complexify_realNegPow r, hres_eq, ContinuousLinearMap.neg_comp,
    ContinuousLinearMap.comp_neg,
    hΛ.semigroup.complexify.resolvent_negPow_comm
      hΛ.semigroup.isComplexLinear_complexify hb h0 hμC r]

/-- For `0 ≤ r`, `hΛ.realNegPow r` is injective. -/
theorem IsShiftedRealSectorial.realNegPow_injective (hΛ : Λ.IsShiftedRealSectorial 0 ω)
    {r : ℝ} (hr : 0 ≤ r) : Function.Injective (hΛ.realNegPow r) := by
  obtain ⟨n, hn⟩ := exists_nat_ge r
  have hcomp : hΛ.realNegPow ((n : ℝ) - r) ∘L hΛ.realNegPow r = (-Λ).resolvent 0 ^ n := by
    rw [hΛ.realNegPow_add (sub_nonneg.mpr hn) hr, sub_add_cancel, hΛ.realNegPow_natCast]
  have h0_neg : (0 : ℝ) ∈ (-Λ).resolventSet := by
    rw [← neg_zero, LinearPMap.mem_resolventSet_neg_iff]
    exact hΛ.zero_mem_realResolventSet
  have hinj_res : Function.Injective ((-Λ).resolvent 0) := by
    intro x y hxy
    have hx := LinearPMap.smul_sub_apply_resolvent h0_neg x
    have hy := LinearPMap.smul_sub_apply_resolvent h0_neg y
    simp only [zero_smul, zero_sub] at hx hy
    have hmem : (⟨(-Λ).resolvent 0 x, LinearPMap.resolvent_mem_domain h0_neg x⟩ :
        (-Λ).domain) = ⟨(-Λ).resolvent 0 y, LinearPMap.resolvent_mem_domain h0_neg y⟩ :=
      Subtype.ext hxy
    rw [← hx, ← hy, hmem]
  have hinj_pow : Function.Injective ((-Λ).resolvent 0 ^ n) := by
    clear hn hcomp
    induction n with
    | zero =>
      rw [_root_.pow_zero, ContinuousLinearMap.one_def]
      exact Function.injective_id
    | succ k ih =>
      rw [_root_.pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.coe_comp]
      exact Function.Injective.comp ih hinj_res
  exact Function.Injective.of_comp (f := hΛ.realNegPow ((n : ℝ) - r))
    (by simpa only [← ContinuousLinearMap.coe_comp] using hcomp.symm ▸ hinj_pow)

/-- If `Λ` has compact resolvent and `r > 0`, then `hΛ.realNegPow r` is a compact operator. -/
theorem IsShiftedRealSectorial.isCompactOperator_realNegPow (hΛ : Λ.IsShiftedRealSectorial 0 ω)
    (hres : Λ.HasCompactResolvent) {r : ℝ} (hr : 0 < r) :
    IsCompactOperator (hΛ.realNegPow r : X → X) := by
  have hres_neg : (-Λ).HasCompactResolvent := hasCompactResolvent_neg_iff.mpr hres
  have h0_neg : (0 : ℝ) ∈ (-Λ).resolventSet := by
    rw [← neg_zero, LinearPMap.mem_resolventSet_neg_iff]
    exact hΛ.zero_mem_realResolventSet
  have hR0_comp : IsCompactOperator ((-Λ).resolvent 0 : X → X) :=
    hres_neg.isCompactOperator_resolvent h0_neg
  by_cases hr1 : r < 1
  · set S_C := hΛ.semigroup.complexify
    set hS_C := hΛ.semigroup.isComplexLinear_complexify
    obtain ⟨M, _, hb⟩ := hΛ.exists_hasGrowthBound_complexify
    have h0 := hΛ.zero_mem_resolventSet_complexGenerator
    have hres_C : (S_C.complexGenerator hS_C).HasCompactResolvent := by
      rw [hΛ.complexGenerator_complexify_semigroup, hasCompactResolvent_neg_iff]
      exact hres.complexify
    have hint : IntegrableOn (fun s : ℝ ↦
        (s ^ (-r) : ℝ) • (S_C.complexGenerator hS_C).resolvent (s : ℂ)) (Ioi 0) :=
      S_C.integrableOn_rpow_neg_smul_resolvent hS_C hb h0 hr hr1
    let W : Submodule ℝ (Complexification X →L[ℂ] Complexification X) :=
      (compactOperator (RingHom.id ℂ) (Complexification X) (Complexification X)).restrictScalars ℝ
    have hW_closed : _root_.IsClosed (W : Set (Complexification X →L[ℂ] Complexification X)) :=
      isClosed_setOfPred_isCompactOperator
    have hint_mem : (∫ s in Ioi (0 : ℝ),
        (s ^ (-r) : ℝ) • (S_C.complexGenerator hS_C).resolvent (s : ℂ)) ∈ W := by
      refine integral_mem_closed_submodule W hW_closed hint.integrable ?_
      refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ ?_
      have hs0 : 0 < s := mem_Ioi.mp hs
      have hs_mem := S_C.mem_resolventSet_complexGenerator hS_C hb
        (by simpa using hs0 : (0 : ℝ) < (s : ℂ).re)
      change IsCompactOperator (((s ^ (-r) : ℝ) •
        (S_C.complexGenerator hS_C).resolvent (s : ℂ)) : Complexification X → Complexification X)
      exact (hres_C.isCompactOperator_resolvent hs_mem).smul _
    have hbal_comp : IsCompactOperator
        (S_C.balakrishnanInv hS_C r : Complexification X → Complexification X) := by
      rw [S_C.balakrishnanInv_def]
      exact W.smul_mem (Real.sin (Real.pi * r) / Real.pi) hint_mem
    rw [← ContinuousLinearMap.isCompactOperator_complexify_iff, hΛ.complexify_realNegPow r,
      S_C.negPow_eq_balakrishnanInv hS_C hr hr1]
    exact hbal_comp
  · push Not at hr1
    have hfact : hΛ.realNegPow r = (-Λ).resolvent 0 ∘L hΛ.realNegPow (r - 1) := by
      rw [← hΛ.realNegPow_one, hΛ.realNegPow_add zero_le_one (sub_nonneg.mpr hr1)]
      congr 1; ring
    rw [hfact, ContinuousLinearMap.coe_comp]
    exact hR0_comp.comp_clm _

end RealNegPowDef

/-! ### 2. Fractional power Banach spaces `FractionalPowerSpace hΛ α` -/

/-- The fractional power space $X^\alpha = \mathrm{range}(\Lambda^{-\alpha})$ for a zero-shift real
sectorial operator $\Lambda$ (`hΛ : Λ.IsShiftedRealSectorial 0 ω`) and exponent
$\alpha \in \mathbb{R}$, equipped with the fractional norm $\|u\|_\alpha = \|\Lambda^\alpha u\|$. -/
@[ext]
structure FractionalPowerSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {Λ : X →ₗ.[ℝ] X} {ω : ℝ}
    (hΛ : Λ.IsShiftedRealSectorial 0 ω) (α : ℝ) where
  /-- The underlying vector in `X`. -/
  val : X
  /-- Membership of `val` in the range of `hΛ.realNegPow α`. -/
  mem_range : val ∈ LinearMap.range (hΛ.realNegPow α).toLinearMap

namespace FractionalPowerSpace

section Module

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {Λ : X →ₗ.[ℝ] X} {ω : ℝ} {hΛ : Λ.IsShiftedRealSectorial 0 ω} {α : ℝ}

/-- Zero element of `FractionalPowerSpace hΛ α`. -/
instance instZero : Zero (FractionalPowerSpace hΛ α) :=
  ⟨⟨0, (LinearMap.range (hΛ.realNegPow α).toLinearMap).zero_mem⟩⟩

/-- Addition on `FractionalPowerSpace hΛ α`. -/
instance instAdd : Add (FractionalPowerSpace hΛ α) :=
  ⟨fun u v ↦ ⟨u.val + v.val,
    (LinearMap.range (hΛ.realNegPow α).toLinearMap).add_mem u.mem_range v.mem_range⟩⟩

/-- Negation on `FractionalPowerSpace hΛ α`. -/
instance instNeg : Neg (FractionalPowerSpace hΛ α) :=
  ⟨fun u ↦ ⟨-u.val, (LinearMap.range (hΛ.realNegPow α).toLinearMap).neg_mem u.mem_range⟩⟩

/-- Subtraction on `FractionalPowerSpace hΛ α`. -/
instance instSub : Sub (FractionalPowerSpace hΛ α) :=
  ⟨fun u v ↦ ⟨u.val - v.val,
    (LinearMap.range (hΛ.realNegPow α).toLinearMap).sub_mem u.mem_range v.mem_range⟩⟩

/-- Natural-number scalar multiplication on `FractionalPowerSpace hΛ α`. -/
instance instSMulNat : SMul ℕ (FractionalPowerSpace hΛ α) :=
  ⟨fun n u ↦ ⟨n • u.val,
    (LinearMap.range (hΛ.realNegPow α).toLinearMap).nsmul_mem u.mem_range n⟩⟩

/-- Integer scalar multiplication on `FractionalPowerSpace hΛ α`. -/
instance instSMulInt : SMul ℤ (FractionalPowerSpace hΛ α) :=
  ⟨fun n u ↦ ⟨n • u.val, zsmul_mem u.mem_range n⟩⟩

/-- Real scalar multiplication on `FractionalPowerSpace hΛ α`. -/
instance instSMulReal : SMul ℝ (FractionalPowerSpace hΛ α) :=
  ⟨fun c u ↦ ⟨c • u.val,
    (LinearMap.range (hΛ.realNegPow α).toLinearMap).smul_mem c u.mem_range⟩⟩

@[simp] theorem val_zero : (0 : FractionalPowerSpace hΛ α).val = 0 := (rfl)

@[simp] theorem val_add (u v : FractionalPowerSpace hΛ α) : (u + v).val = u.val + v.val := (rfl)

@[simp] theorem val_neg (u : FractionalPowerSpace hΛ α) : (-u).val = -u.val := (rfl)

@[simp] theorem val_sub (u v : FractionalPowerSpace hΛ α) : (u - v).val = u.val - v.val := (rfl)

@[simp] theorem val_smul (c : ℝ) (u : FractionalPowerSpace hΛ α) : (c • u).val = c • u.val := (rfl)

@[simp] theorem val_nsmul (n : ℕ) (u : FractionalPowerSpace hΛ α) : (n • u).val = n • u.val := (rfl)

@[simp] theorem val_zsmul (n : ℤ) (u : FractionalPowerSpace hΛ α) : (n • u).val = n • u.val := (rfl)

/-- Additive commutative group structure on `FractionalPowerSpace hΛ α`. -/
instance instAddCommGroup : AddCommGroup (FractionalPowerSpace hΛ α) :=
  Function.Injective.addCommGroup FractionalPowerSpace.val
    (fun _ _ h ↦ FractionalPowerSpace.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real module structure on `FractionalPowerSpace hΛ α`. -/
instance instModule : Module ℝ (FractionalPowerSpace hΛ α) where
  one_smul u := FractionalPowerSpace.ext (one_smul ℝ u.val)
  mul_smul c d u := FractionalPowerSpace.ext (mul_smul c d u.val)
  smul_zero c := FractionalPowerSpace.ext (smul_zero c)
  smul_add c u v := FractionalPowerSpace.ext (smul_add c u.val v.val)
  add_smul c d u := FractionalPowerSpace.ext (add_smul c d u.val)
  zero_smul u := FractionalPowerSpace.ext (zero_smul ℝ u.val)

end Module

section PowApplyAndNorm

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {Λ : X →ₗ.[ℝ] X} {ω : ℝ} {hΛ : Λ.IsShiftedRealSectorial 0 ω} {α : ℝ}

/-- The canonical fractional power evaluation $\Lambda^\alpha u$ for `u : FractionalPowerSpace hΛ α`
(the unique preimage under `hΛ.realNegPow α` when `0 ≤ α`, and `u.val` when `α < 0`). -/
def powApply (u : FractionalPowerSpace hΛ α) : X :=
  if 0 ≤ α then Classical.choose u.mem_range else u.val

/-- Definitional unfolding of `FractionalPowerSpace.powApply`. -/
theorem powApply_def (u : FractionalPowerSpace hΛ α) :
    powApply u = if 0 ≤ α then Classical.choose u.mem_range else u.val := (rfl)

/-- For `0 ≤ α`, applying `hΛ.realNegPow α` to `powApply u` recovers `u.val`. -/
@[simp]
theorem realNegPow_powApply (hα : 0 ≤ α) (u : FractionalPowerSpace hΛ α) :
    hΛ.realNegPow α (powApply u) = u.val := by
  simp only [powApply_def, hα, ↓reduceIte]
  exact Classical.choose_spec u.mem_range

/-- For `0 ≤ α`, `powApply` is a left inverse to `hΛ.realNegPow α`. -/
@[simp]
theorem powApply_realNegPow (hα : 0 ≤ α) (y : X) :
    powApply (⟨hΛ.realNegPow α y, y, rfl⟩ : FractionalPowerSpace hΛ α) = y :=
  hΛ.realNegPow_injective hα (realNegPow_powApply hα _)

/-- For `α < 0`, `powApply u = u.val`. -/
theorem powApply_of_neg (hα : α < 0) (u : FractionalPowerSpace hΛ α) :
    powApply u = u.val := by
  simp only [powApply_def, not_le.mpr hα, ↓reduceIte]

private lemma val_eq_zero_of_neg (hα : α < 0) (u : FractionalPowerSpace hΛ α) : u.val = 0 := by
  obtain ⟨y, hy⟩ := u.mem_range
  change hΛ.realNegPow α y = u.val at hy
  rw [hΛ.realNegPow_of_neg hα, _root_.zero_apply] at hy
  exact hy.symm

/-- `powApply` is injective. -/
theorem powApply_injective : Function.Injective (powApply (hΛ := hΛ) (α := α)) := by
  intro u v huv
  apply FractionalPowerSpace.ext
  by_cases hα : 0 ≤ α
  · rw [← realNegPow_powApply hα u, ← realNegPow_powApply hα v, huv]
  · rw [val_eq_zero_of_neg (not_le.mp hα) u, val_eq_zero_of_neg (not_le.mp hα) v]

@[simp]
theorem powApply_zero : powApply (0 : FractionalPowerSpace hΛ α) = 0 := by
  by_cases hα : 0 ≤ α
  · exact hΛ.realNegPow_injective hα
      (by rw [realNegPow_powApply hα, val_zero, ContinuousLinearMap.map_zero])
  · rw [powApply_of_neg (not_le.mp hα), val_zero]

@[simp]
theorem powApply_add (u v : FractionalPowerSpace hΛ α) :
    powApply (u + v) = powApply u + powApply v := by
  by_cases hα : 0 ≤ α
  · exact hΛ.realNegPow_injective hα (by
      rw [realNegPow_powApply hα, val_add, ContinuousLinearMap.map_add,
        realNegPow_powApply hα, realNegPow_powApply hα])
  · rw [powApply_of_neg (not_le.mp hα), powApply_of_neg (not_le.mp hα),
      powApply_of_neg (not_le.mp hα), val_add]

@[simp]
theorem powApply_neg (u : FractionalPowerSpace hΛ α) : powApply (-u) = -powApply u := by
  by_cases hα : 0 ≤ α
  · exact hΛ.realNegPow_injective hα (by
      rw [realNegPow_powApply hα, val_neg, ContinuousLinearMap.map_neg, realNegPow_powApply hα])
  · rw [powApply_of_neg (not_le.mp hα), powApply_of_neg (not_le.mp hα), val_neg]

@[simp]
theorem powApply_sub (u v : FractionalPowerSpace hΛ α) :
    powApply (u - v) = powApply u - powApply v := by
  by_cases hα : 0 ≤ α
  · exact hΛ.realNegPow_injective hα (by
      rw [realNegPow_powApply hα, val_sub, ContinuousLinearMap.map_sub,
        realNegPow_powApply hα, realNegPow_powApply hα])
  · rw [powApply_of_neg (not_le.mp hα), powApply_of_neg (not_le.mp hα),
      powApply_of_neg (not_le.mp hα), val_sub]

@[simp]
theorem powApply_smul (c : ℝ) (u : FractionalPowerSpace hΛ α) :
    powApply (c • u) = c • powApply u := by
  by_cases hα : 0 ≤ α
  · exact hΛ.realNegPow_injective hα (by
      rw [realNegPow_powApply hα, val_smul, ContinuousLinearMap.map_smul, realNegPow_powApply hα])
  · rw [powApply_of_neg (not_le.mp hα), powApply_of_neg (not_le.mp hα), val_smul]

/-- The fractional power norm `‖u‖ = ‖powApply u‖` on `FractionalPowerSpace hΛ α`. -/
instance instNorm : Norm (FractionalPowerSpace hΛ α) := ⟨fun u ↦ ‖powApply u‖⟩

/-- Exact formula for the norm on `FractionalPowerSpace hΛ α`. -/
@[simp] theorem norm_eq (u : FractionalPowerSpace hΛ α) : ‖u‖ = ‖powApply u‖ := (rfl)

/-- The fractional power norm satisfies the `SeminormedSpace.Core` axioms. -/
theorem seminormedSpaceCore : SeminormedSpace.Core ℝ (FractionalPowerSpace hΛ α) where
  norm_nonneg u := norm_nonneg (powApply u)
  norm_smul c u := by change ‖powApply (c • u)‖ = ‖c‖ * ‖powApply u‖; rw [powApply_smul, norm_smul]
  norm_triangle u v := by
    change ‖powApply (u + v)‖ ≤ ‖powApply u‖ + ‖powApply v‖
    rw [powApply_add]; exact norm_add_le _ _

/-- Seminormed additive commutative group structure on `FractionalPowerSpace hΛ α`. -/
instance instSeminormedAddCommGroup : SeminormedAddCommGroup (FractionalPowerSpace hΛ α) :=
  SeminormedAddCommGroup.ofCore seminormedSpaceCore

/-- Normed additive commutative group structure on `FractionalPowerSpace hΛ α`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (FractionalPowerSpace hΛ α) :=
  NormedAddCommGroup.ofSeparation fun u hu ↦ by
    rw [norm_eq, norm_eq_zero] at hu
    exact powApply_injective (hu.trans powApply_zero.symm)

/-- Real normed space structure on `FractionalPowerSpace hΛ α`. -/
instance instNormedSpace : NormedSpace ℝ (FractionalPowerSpace hΛ α) where
  norm_smul_le c u := (seminormedSpaceCore.norm_smul c u).le

end PowApplyAndNorm

section IsometricEquivAndEmbeddings

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {Λ : X →ₗ.[ℝ] X} {ω : ℝ}

/-- Isometric continuous linear equivalence `FractionalPowerSpace hΛ α ≃L[ℝ] X` given by
`u ↦ powApply u`, with explicit inverse `y ↦ ⟨hΛ.realNegPow α y, y, rfl⟩`. -/
def powCLE (hΛ : Λ.IsShiftedRealSectorial 0 ω) {α : ℝ} (hα : 0 ≤ α) :
    FractionalPowerSpace hΛ α ≃L[ℝ] X :=
  LinearEquiv.toContinuousLinearEquivOfBounds
    { toFun := powApply
      invFun := fun y ↦ ⟨hΛ.realNegPow α y, y, rfl⟩
      map_add' := fun u v ↦ powApply_add u v
      map_smul' := fun c u ↦ powApply_smul c u
      left_inv := fun u ↦ FractionalPowerSpace.ext (realNegPow_powApply hα u)
      right_inv := fun y ↦ powApply_realNegPow hα y }
    1 1
    (fun u ↦ by simp only [one_mul, norm_eq]; rfl)
    (fun y ↦ by simp only [one_mul]; change ‖powApply ⟨hΛ.realNegPow α y, y, rfl⟩‖ ≤ ‖y‖; simp [hα])

@[simp]
theorem powCLE_apply (hΛ : Λ.IsShiftedRealSectorial 0 ω) {α : ℝ} (hα : 0 ≤ α)
    (u : FractionalPowerSpace hΛ α) : powCLE hΛ hα u = powApply u := (rfl)

@[simp]
theorem powCLE_symm_apply (hΛ : Λ.IsShiftedRealSectorial 0 ω) {α : ℝ} (hα : 0 ≤ α) (y : X) :
    (powCLE hΛ hα).symm y = ⟨hΛ.realNegPow α y, y, rfl⟩ := (rfl)

theorem powCLE_symm_val (hΛ : Λ.IsShiftedRealSectorial 0 ω) {α : ℝ} (hα : 0 ≤ α) (y : X) :
    ((powCLE hΛ hα).symm y).val = hΛ.realNegPow α y := (rfl)

theorem realNegPow_powCLE (hΛ : Λ.IsShiftedRealSectorial 0 ω) {α : ℝ} (hα : 0 ≤ α)
    (u : FractionalPowerSpace hΛ α) : hΛ.realNegPow α (powCLE hΛ hα u) = u.val :=
  realNegPow_powApply hα u

theorem norm_powCLE_apply (hΛ : Λ.IsShiftedRealSectorial 0 ω) {α : ℝ} (hα : 0 ≤ α)
    (u : FractionalPowerSpace hΛ α) : ‖powCLE hΛ hα u‖ = ‖u‖ := (rfl)

theorem norm_powCLE_symm_apply (hΛ : Λ.IsShiftedRealSectorial 0 ω) {α : ℝ} (hα : 0 ≤ α) (y : X) :
    ‖(powCLE hΛ hα).symm y‖ = ‖y‖ := by
  simp only [powCLE_symm_apply, norm_eq, powApply_realNegPow hα]

/-- `powCLE hΛ hα` is an exact isometry onto `X`. -/
theorem isometry_powCLE (hΛ : Λ.IsShiftedRealSectorial 0 ω) {α : ℝ} (hα : 0 ≤ α) :
    Isometry (powCLE hΛ hα) :=
  AddMonoidHomClass.isometry_of_norm _ fun u ↦ norm_powCLE_apply hΛ hα u

/-- Every fractional power space `FractionalPowerSpace hΛ α` is complete (a Banach space). -/
instance instCompleteSpace (hΛ : Λ.IsShiftedRealSectorial 0 ω) (α : ℝ) :
    CompleteSpace (FractionalPowerSpace hΛ α) := by
  by_cases hα : 0 ≤ α
  · exact ((powCLE hΛ hα).isUniformEmbedding.isUniformInducing.completeSpace_congr
      (powCLE hΛ hα).surjective).2 inferInstance
  · have hsub : Subsingleton (FractionalPowerSpace hΛ α) :=
      ⟨fun u v ↦ FractionalPowerSpace.ext <| by
        rw [val_eq_zero_of_neg (not_le.mp hα) u, val_eq_zero_of_neg (not_le.mp hα) v]⟩
    exact ⟨fun {f} _ ↦ ⟨0, fun U hU ↦
      mem_of_superset univ_mem fun x _ ↦ hsub.elim x (0 : FractionalPowerSpace hΛ α) ▸
        mem_of_mem_nhds hU⟩⟩

/-- The canonical continuous inclusion `FractionalPowerSpace hΛ α →L[ℝ] X` sending `u ↦ u.val`. -/
def inclCLM (hΛ : Λ.IsShiftedRealSectorial 0 ω) (α : ℝ) : FractionalPowerSpace hΛ α →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := FractionalPowerSpace.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ‖hΛ.realNegPow α‖
    fun u ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hα : 0 ≤ α
      · rw [← realNegPow_powApply hα u, norm_eq]
        exact (hΛ.realNegPow α).le_opNorm (powApply u)
      · rw [val_eq_zero_of_neg (not_le.mp hα) u, norm_zero]
        exact mul_nonneg (norm_nonneg _) (norm_nonneg _)

@[simp]
theorem inclCLM_apply (hΛ : Λ.IsShiftedRealSectorial 0 ω) (α : ℝ)
    (u : FractionalPowerSpace hΛ α) : inclCLM hΛ α u = u.val := (rfl)

/-- Operator norm bound `‖inclCLM hΛ α‖ ≤ ‖hΛ.realNegPow α‖`. -/
theorem norm_inclCLM_le (hΛ : Λ.IsShiftedRealSectorial 0 ω) (α : ℝ) :
    ‖inclCLM hΛ α‖ ≤ ‖hΛ.realNegPow α‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

/-- Pointwise norm estimate `‖inclCLM hΛ α u‖ ≤ ‖hΛ.realNegPow α‖ * ‖u‖`. -/
theorem norm_inclCLM_apply_le (hΛ : Λ.IsShiftedRealSectorial 0 ω) (α : ℝ)
    (u : FractionalPowerSpace hΛ α) :
    ‖inclCLM hΛ α u‖ ≤ ‖hΛ.realNegPow α‖ * ‖u‖ :=
  ((inclCLM hΛ α).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (norm_inclCLM_le hΛ α) (norm_nonneg u))

/-- `inclCLM hΛ α` is injective. -/
theorem inclCLM_injective (hΛ : Λ.IsShiftedRealSectorial 0 ω) (α : ℝ) :
    Function.Injective (inclCLM hΛ α) :=
  fun _ _ h ↦ FractionalPowerSpace.ext h

private lemma mem_range_of_le (hΛ : Λ.IsShiftedRealSectorial 0 ω) {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (u : FractionalPowerSpace hΛ β) :
    u.val ∈ LinearMap.range (hΛ.realNegPow α).toLinearMap := by
  have hβ : 0 ≤ β := hα.trans hαβ
  refine ⟨hΛ.realNegPow (β - α) (powApply u), ?_⟩
  change hΛ.realNegPow α (hΛ.realNegPow (β - α) (powApply u)) = u.val
  rw [← ContinuousLinearMap.comp_apply, hΛ.realNegPow_add hα (sub_nonneg.mpr hαβ),
    add_sub_cancel, realNegPow_powApply hβ u]

/-- Continuous embedding `FractionalPowerSpace hΛ β →L[ℝ] FractionalPowerSpace hΛ α` for
`0 ≤ α ≤ β`, acting as the identity on underlying vectors `u.val`. -/
def embedCLM (hΛ : Λ.IsShiftedRealSectorial 0 ω) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) :
    FractionalPowerSpace hΛ β →L[ℝ] FractionalPowerSpace hΛ α :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨u.val, mem_range_of_le hΛ hα hαβ u⟩
      map_add' := fun _ _ ↦ FractionalPowerSpace.ext rfl
      map_smul' := fun _ _ ↦ FractionalPowerSpace.ext rfl }
    ‖hΛ.realNegPow (β - α)‖
    fun u ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_eq]
      have hpow : powApply (⟨u.val, mem_range_of_le hΛ hα hαβ u⟩ : FractionalPowerSpace hΛ α) =
          hΛ.realNegPow (β - α) (powApply u) := by
        apply hΛ.realNegPow_injective hα
        rw [realNegPow_powApply hα, ← ContinuousLinearMap.comp_apply,
          hΛ.realNegPow_add hα (sub_nonneg.mpr hαβ), add_sub_cancel,
          realNegPow_powApply (hα.trans hαβ) u]
      rw [hpow]
      exact (hΛ.realNegPow (β - α)).le_opNorm (powApply u)

@[simp]
theorem val_embedCLM (hΛ : Λ.IsShiftedRealSectorial 0 ω) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β)
    (u : FractionalPowerSpace hΛ β) : (embedCLM hΛ hα hαβ u).val = u.val := (rfl)

theorem powCLE_embedCLM (hΛ : Λ.IsShiftedRealSectorial 0 ω) {α β : ℝ} (hα : 0 ≤ α)
    (hαβ : α ≤ β) (u : FractionalPowerSpace hΛ β) :
    powCLE hΛ hα (embedCLM hΛ hα hαβ u) = hΛ.realNegPow (β - α) (powCLE hΛ (hα.trans hαβ) u) := by
  apply hΛ.realNegPow_injective hα
  rw [realNegPow_powCLE, val_embedCLM, ← ContinuousLinearMap.comp_apply,
    hΛ.realNegPow_add hα (sub_nonneg.mpr hαβ), add_sub_cancel, realNegPow_powCLE]

/-- Factorization of `embedCLM` through `powCLE` and `hΛ.realNegPow (β - α)`. -/
theorem embedCLM_eq_comp (hΛ : Λ.IsShiftedRealSectorial 0 ω) {α β : ℝ} (hα : 0 ≤ α)
    (hαβ : α ≤ β) :
    embedCLM hΛ hα hαβ =
      (powCLE hΛ hα).symm.toContinuousLinearMap ∘L
        (hΛ.realNegPow (β - α) ∘L (powCLE hΛ (hα.trans hαβ)).toContinuousLinearMap) := by
  ext u
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, ← powCLE_embedCLM hΛ hα hαβ u,
    ContinuousLinearEquiv.symm_apply_apply]

/-- Operator norm bound for `embedCLM`. -/
theorem norm_embedCLM_le (hΛ : Λ.IsShiftedRealSectorial 0 ω) {α β : ℝ} (hα : 0 ≤ α)
    (hαβ : α ≤ β) : ‖embedCLM hΛ hα hαβ‖ ≤ ‖hΛ.realNegPow (β - α)‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

/-- Compatibility of `inclCLM` with `embedCLM`. -/
theorem inclCLM_comp_embedCLM (hΛ : Λ.IsShiftedRealSectorial 0 ω) {α β : ℝ} (hα : 0 ≤ α)
    (hαβ : α ≤ β) :
    inclCLM hΛ α ∘L embedCLM hΛ hα hαβ = inclCLM hΛ β := by
  ext u; simp

/-- Compact embedding of fractional power spaces: if `Λ.HasCompactResolvent` and `0 ≤ α < β`,
then `embedCLM hΛ hα hαβ.le` is a compact operator. -/
theorem isCompactOperator_embedCLM (hΛ : Λ.IsShiftedRealSectorial 0 ω)
    (hres : Λ.HasCompactResolvent) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) :
    IsCompactOperator
      (embedCLM hΛ hα hαβ.le : FractionalPowerSpace hΛ β → FractionalPowerSpace hΛ α) := by
  have hfact : (embedCLM hΛ hα hαβ.le : FractionalPowerSpace hΛ β → FractionalPowerSpace hΛ α) =
      (powCLE hΛ hα).symm.toContinuousLinearMap ∘
        ((hΛ.realNegPow (β - α) : X → X) ∘
          (powCLE hΛ (hα.trans hαβ.le)).toContinuousLinearMap) := by
    rw [embedCLM_eq_comp hΛ hα hαβ.le]; rfl
  rw [hfact]
  exact ((hΛ.isCompactOperator_realNegPow hres (sub_pos.mpr hαβ)).comp_clm _).clm_comp _

private lemma semigroup_realOperator_mem_range (hΛ : Λ.IsShiftedRealSectorial 0 ω) {α : ℝ}
    (hα : 0 ≤ α) (t : ℝ) (u : FractionalPowerSpace hΛ α) :
    hΛ.semigroup.realOperator t u.val ∈ LinearMap.range (hΛ.realNegPow α).toLinearMap := by
  refine ⟨hΛ.semigroup.realOperator t (powApply u), ?_⟩
  change hΛ.realNegPow α (hΛ.semigroup.realOperator t (powApply u)) =
    hΛ.semigroup.realOperator t u.val
  rw [← hΛ.realOperator_realNegPow_comm α t (powApply u), realNegPow_powApply hα u]

/-- Action of the semigroup `hΛ.semigroup.realOperator t` as a bounded linear operator on
`FractionalPowerSpace hΛ α` for `0 ≤ α`. -/
def semigroupOnPow (hΛ : Λ.IsShiftedRealSectorial 0 ω) {α : ℝ} (hα : 0 ≤ α) (t : ℝ) :
    FractionalPowerSpace hΛ α →L[ℝ] FractionalPowerSpace hΛ α :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨hΛ.semigroup.realOperator t u.val,
        semigroup_realOperator_mem_range hΛ hα t u⟩
      map_add' := fun u v ↦
        FractionalPowerSpace.ext ((hΛ.semigroup.realOperator t).map_add u.val v.val)
      map_smul' := fun c u ↦
        FractionalPowerSpace.ext ((hΛ.semigroup.realOperator t).map_smul c u.val) }
    ‖hΛ.semigroup.realOperator t‖
    fun u ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_eq]
      have hpow : powApply (⟨hΛ.semigroup.realOperator t u.val,
          semigroup_realOperator_mem_range hΛ hα t u⟩ : FractionalPowerSpace hΛ α) =
          hΛ.semigroup.realOperator t (powApply u) := by
        apply hΛ.realNegPow_injective hα
        rw [realNegPow_powApply hα, ← hΛ.realOperator_realNegPow_comm α t (powApply u),
          realNegPow_powApply hα u]
      rw [hpow]
      exact (hΛ.semigroup.realOperator t).le_opNorm (powApply u)

@[simp]
theorem coe_semigroupOnPow (hΛ : Λ.IsShiftedRealSectorial 0 ω) {α : ℝ} (hα : 0 ≤ α) (t : ℝ)
    (u : FractionalPowerSpace hΛ α) :
    (semigroupOnPow hΛ hα t u).val = hΛ.semigroup.realOperator t u.val := (rfl)

theorem powCLE_semigroupOnPow (hΛ : Λ.IsShiftedRealSectorial 0 ω) {α : ℝ} (hα : 0 ≤ α) (t : ℝ)
    (u : FractionalPowerSpace hΛ α) :
    powCLE hΛ hα (semigroupOnPow hΛ hα t u) = hΛ.semigroup.realOperator t (powCLE hΛ hα u) := by
  apply hΛ.realNegPow_injective hα
  rw [realNegPow_powCLE, coe_semigroupOnPow, ← hΛ.realOperator_realNegPow_comm α t,
    realNegPow_powCLE]

/-- Operator norm of `semigroupOnPow hΛ hα t` is bounded by `‖hΛ.semigroup.realOperator t‖`. -/
theorem norm_semigroupOnPow_le (hΛ : Λ.IsShiftedRealSectorial 0 ω) {α : ℝ} (hα : 0 ≤ α) (t : ℝ) :
    ‖semigroupOnPow hΛ hα t‖ ≤ ‖hΛ.semigroup.realOperator t‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

/-- Exponential decay of `semigroupOnPow` on `FractionalPowerSpace hΛ α`: there exist `M ≥ 1` and
`δ > 0` such that `‖semigroupOnPow hΛ hα t‖ ≤ M * Real.exp (-δ * t)` for all `t ≥ 0`. -/
theorem norm_semigroupOnPow_le_exp (hΛ : Λ.IsShiftedRealSectorial 0 ω) {α : ℝ} (hα : 0 ≤ α) :
    ∃ M ≥ 1, ∃ δ > 0, ∀ t ≥ 0, ‖semigroupOnPow hΛ hα t‖ ≤ M * Real.exp (-δ * t) := by
  obtain ⟨M, hM1, δ, hδ, hb⟩ := hΛ.norm_semigroup_realOperator_le_exp_neg_of_zero
  exact ⟨M, hM1, δ, hδ, fun t ht ↦ (norm_semigroupOnPow_le hΛ hα t).trans (hb t ht)⟩

end IsometricEquivAndEmbeddings

end FractionalPowerSpace

end LinearPMap

end
