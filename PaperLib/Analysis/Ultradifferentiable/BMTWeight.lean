/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Ultradifferentiable.KomatsuAssoc
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Sum

/-!
# Braun–Meise–Taylor Weight Functions and Young Conjugate Calculus

Braun–Meise–Taylor (BMT) weight functions `ω : ℝ → ℝ`, quasianalyticity, subadditivity, the
weight preorder `σ ≼ ω`, the Young conjugate `φ^*(t) = sup_{s ≥ 0} (s t - ω(e^s))` (without
assuming `ω|_{[0,1]} = 0`), Fenchel–Moreau biconjugation on `[0, ∞)`, weight-dilation absorption,
Faà di Bruno bounds for `Complex.exp ∘ g`, and canonical Gevrey and analytic witnesses.

## Main declarations

* `Ultradifferentiable.IsBMTWeight`, `Ultradifferentiable.IsSubadditiveOn`,
  `Ultradifferentiable.IsQuasianalyticBMTWeight`, `Ultradifferentiable.bmtWeightPreceq`:
  BMT weight axioms, subadditivity on `[0, ∞)`, the non-integrability quasianalyticity criterion
  `∫_1^∞ ω(t) / t^2 dt = ∞`, and the asymptotic comparison preorder `ω =O[atTop] σ`.
* `Ultradifferentiable.youngConjugate`: Young conjugate `φ^*(t)` of `φ(s) = ω(exp s)` on
  `[0, ∞)`, with boundedness, monotonicity, convexity, superadditivity, monotonicity of
  `φ^*(t)/t`, superlinear divergence `φ^*(t)/t → ∞`, 1D Fenchel–Moreau biconjugation
  `youngBiconjugate_eq`, polynomial/exponential bridge `rpow_mul_exp_neg_div_le_exp_youngConjugate`,
  scale-absorption `exists_const_mul_exp_youngConjugate_le`, and subadditive product estimate
  `exp_youngConjugate_mul_le_of_isSubadditiveOn`.
* `Ultradifferentiable.posCompositions`, `Ultradifferentiable.iteratedDeriv_cexp_comp`,
  `Ultradifferentiable.norm_iteratedDeriv_cexp_comp_le_bmt`:
  Faà di Bruno composition formula for `Complex.exp ∘ g` and BMT derivative bounds.
* `Ultradifferentiable.gevreyBMTWeight`, `Ultradifferentiable.analyticBMTWeight`:
  canonical non-quasianalytic Gevrey (`1 < s`) and quasianalytic linear BMT weight witnesses.
-/

open Filter MeasureTheory Set Topology

namespace Ultradifferentiable

@[expose] public section

/-! ### BMT weight predicates, subadditivity, quasianalyticity, and preorder -/

/-- A Braun–Meise–Taylor (BMT) weight function `ω : ℝ → ℝ`: continuous, monotone, and nonnegative
on `[0, ∞)`, satisfying the doubling condition `ω(2t) ≤ K(ω(t) + 1)`, linear growth `ω(t) = O(t)`,
superlogarithmic growth `log t = o(ω(t))`, and convexity of `t ↦ ω(exp t)` on `[0, ∞)`. -/
def IsBMTWeight (ω : ℝ → ℝ) : Prop :=
  ContinuousOn ω (Set.Ici 0) ∧
    MonotoneOn ω (Set.Ici 0) ∧
    (∀ t ≥ (0 : ℝ), 0 ≤ ω t) ∧
    (∃ K ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ω (2 * t) ≤ K * (ω t + 1)) ∧
    ω =O[atTop] id ∧
    Real.log =o[atTop] ω ∧
    ConvexOn ℝ (Set.Ici 0) (fun t ↦ ω (Real.exp t))

theorem isBMTWeight_def (ω : ℝ → ℝ) :
    IsBMTWeight ω =
      (ContinuousOn ω (Set.Ici 0) ∧
        MonotoneOn ω (Set.Ici 0) ∧
        (∀ t ≥ (0 : ℝ), 0 ≤ ω t) ∧
        (∃ K ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ω (2 * t) ≤ K * (ω t + 1)) ∧
        ω =O[atTop] id ∧
        Real.log =o[atTop] ω ∧
        ConvexOn ℝ (Set.Ici 0) (fun t ↦ ω (Real.exp t))) :=
  rfl

@[simp, grind =]
theorem isBMTWeight_iff (ω : ℝ → ℝ) :
    IsBMTWeight ω ↔
      ContinuousOn ω (Set.Ici 0) ∧
        MonotoneOn ω (Set.Ici 0) ∧
        (∀ t ≥ (0 : ℝ), 0 ≤ ω t) ∧
        (∃ K ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ω (2 * t) ≤ K * (ω t + 1)) ∧
        ω =O[atTop] id ∧
        Real.log =o[atTop] ω ∧
        ConvexOn ℝ (Set.Ici 0) (fun t ↦ ω (Real.exp t)) :=
  Iff.rfl

/-- Subadditivity of `ω : ℝ → ℝ` on `[0, ∞)`. -/
def IsSubadditiveOn (ω : ℝ → ℝ) : Prop :=
  ∀ s ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ω (s + t) ≤ ω s + ω t

theorem isSubadditiveOn_def (ω : ℝ → ℝ) :
    IsSubadditiveOn ω = (∀ s ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ω (s + t) ≤ ω s + ω t) := rfl

@[simp, grind =]
theorem isSubadditiveOn_iff (ω : ℝ → ℝ) :
    IsSubadditiveOn ω ↔ ∀ s ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ω (s + t) ≤ ω s + ω t := Iff.rfl

/-- Quasianalyticity of a BMT weight `ω`: divergence of `∫_1^∞ ω(t) / t^2 dt`. -/
def IsQuasianalyticBMTWeight (ω : ℝ → ℝ) : Prop :=
  ¬ IntegrableOn (fun t ↦ ω t / t ^ 2) (Set.Ici 1)

theorem isQuasianalyticBMTWeight_def (ω : ℝ → ℝ) :
    IsQuasianalyticBMTWeight ω = ¬ IntegrableOn (fun t ↦ ω t / t ^ 2) (Set.Ici 1) := rfl

@[simp, grind =]
theorem isQuasianalyticBMTWeight_iff (ω : ℝ → ℝ) :
    IsQuasianalyticBMTWeight ω ↔ ¬ IntegrableOn (fun t ↦ ω t / t ^ 2) (Set.Ici 1) := Iff.rfl

/-- Non-quasianalyticity characterization `¬ IsQuasianalyticBMTWeight ω` as integrability of
`ω(t) / t^2` on `[1, ∞)`. -/
theorem not_isQuasianalyticBMTWeight_iff (ω : ℝ → ℝ) :
    ¬ IsQuasianalyticBMTWeight ω ↔ IntegrableOn (fun t ↦ ω t / t ^ 2) (Set.Ici 1) := not_not

/-- BMT weight comparison preorder `σ ≼ ω`, defined as `ω =O[atTop] σ`. -/
def bmtWeightPreceq (σ ω : ℝ → ℝ) : Prop := ω =O[atTop] σ

theorem bmtWeightPreceq_def (σ ω : ℝ → ℝ) : bmtWeightPreceq σ ω = (ω =O[atTop] σ) := rfl

@[simp, grind =]
theorem bmtWeightPreceq_iff (σ ω : ℝ → ℝ) : bmtWeightPreceq σ ω ↔ ω =O[atTop] σ := Iff.rfl

section BasicBMT

variable {ω σ τ : ℝ → ℝ}

/-- Continuity of a BMT weight on `[0, ∞)`. -/
theorem IsBMTWeight.continuousOn (hω : IsBMTWeight ω) : ContinuousOn ω (Set.Ici 0) :=
  hω.1

/-- Monotonicity of a BMT weight on `[0, ∞)`. -/
theorem IsBMTWeight.monotoneOn (hω : IsBMTWeight ω) : MonotoneOn ω (Set.Ici 0) :=
  hω.2.1

/-- Nonnegativity of a BMT weight on `[0, ∞)`. -/
theorem IsBMTWeight.nonneg (hω : IsBMTWeight ω) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ω t :=
  hω.2.2.1 t ht

/-- Doubling estimate `ω(2t) ≤ K(ω(t) + 1)` on `[0, ∞)`. -/
theorem IsBMTWeight.doubling (hω : IsBMTWeight ω) :
    ∃ K ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ω (2 * t) ≤ K * (ω t + 1) :=
  hω.2.2.2.1

/-- Linear growth bound `ω =O[atTop] id` for a BMT weight. -/
theorem IsBMTWeight.isBigO_id (hω : IsBMTWeight ω) : ω =O[atTop] id :=
  hω.2.2.2.2.1

/-- Superlogarithmic growth `Real.log =o[atTop] ω` for a BMT weight. -/
theorem IsBMTWeight.log_isLittleO (hω : IsBMTWeight ω) : Real.log =o[atTop] ω :=
  hω.2.2.2.2.2.1

/-- Convexity of `t ↦ ω (Real.exp t)` on `[0, ∞)`. -/
theorem IsBMTWeight.convexOn_exp (hω : IsBMTWeight ω) :
    ConvexOn ℝ (Set.Ici 0) (fun t ↦ ω (Real.exp t)) :=
  hω.2.2.2.2.2.2

/-- A BMT weight diverges to `+∞` as `t → ∞`. -/
theorem IsBMTWeight.tendsto_atTop (hω : IsBMTWeight ω) : Tendsto ω atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ Real.tendsto_log_atTop
  filter_upwards [hω.log_isLittleO.bound zero_lt_one, eventually_ge_atTop (1 : ℝ)] with t ht h1
  rw [one_mul, Real.norm_of_nonneg (Real.log_nonneg h1),
    Real.norm_of_nonneg (hω.nonneg (zero_le_one.trans h1))] at ht
  exact ht

private lemma IsBMTWeight.exists_two_pow_mul_add_le (hω : IsBMTWeight ω) :
    ∃ K ≥ (1 : ℝ), ∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ),
      ω ((2 : ℝ) ^ m * t) ≤ K ^ m * ω t + C := by
  rcases hω.doubling with ⟨K₀, _, hK₀⟩
  let K : ℝ := max K₀ 1
  have hK1 : 1 ≤ K := le_max_right K₀ 1
  have hK_step : ∀ t ≥ (0 : ℝ), ω (2 * t) ≤ K * ω t + K := fun t ht ↦ by
    calc
      ω (2 * t) ≤ K₀ * (ω t + 1) := hK₀ t ht
      _ ≤ K * (ω t + 1) :=
        mul_le_mul_of_nonneg_right (le_max_left K₀ 1) (add_nonneg (hω.nonneg ht) zero_le_one)
      _ = K * ω t + K := by ring
  refine ⟨K, hK1, fun m ↦ ?_⟩
  induction m with
  | zero => exact ⟨0, le_rfl, fun t _ ↦ by simp⟩
  | succ m ih =>
    rcases ih with ⟨C, hC0, hC⟩
    refine ⟨K * C + K, by positivity, fun t ht ↦ ?_⟩
    calc
      ω ((2 : ℝ) ^ (m + 1) * t) = ω (2 * ((2 : ℝ) ^ m * t)) := by rw [pow_succ', mul_assoc]
      _ ≤ K * ω ((2 : ℝ) ^ m * t) + K := hK_step _ (mul_nonneg (by positivity) ht)
      _ ≤ K * (K ^ m * ω t + C) + K := by gcongr; exact hC t ht
      _ = K ^ (m + 1) * ω t + (K * C + K) := by rw [pow_succ']; ring

/-- Iterated dilation bound for a BMT weight: for every `B > 0`, there exist `K > 1` and `C ≥ 0`
such that `ω(B * t) ≤ K * ω(t) + C` for all `t ≥ 0`. -/
theorem IsBMTWeight.exists_mul_add_le (hω : IsBMTWeight ω) {B : ℝ} (hB : 0 < B) :
    ∃ K > (1 : ℝ), ∃ C ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ω (B * t) ≤ K * ω t + C := by
  rcases hω.exists_two_pow_mul_add_le with ⟨K₀, _, hm_all⟩
  rcases pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 2) with ⟨m, hm⟩
  rcases hm_all m with ⟨C, hC0, hC⟩
  refine ⟨max 2 (K₀ ^ m), lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _),
    C, hC0, fun t ht ↦ ?_⟩
  have hmon : ω (B * t) ≤ ω ((2 : ℝ) ^ m * t) :=
    hω.monotoneOn (mul_nonneg hB.le ht) (mul_nonneg (by positivity) ht)
      (mul_le_mul_of_nonneg_right hm.le ht)
  have hle : K₀ ^ m * ω t ≤ max 2 (K₀ ^ m) * ω t :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (hω.nonneg ht)
  linarith [hC t ht]

/-- Applying `IsSubadditiveOn` on `[0, ∞)`. -/
theorem IsSubadditiveOn.add_le (hsub : IsSubadditiveOn ω) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ω (s + t) ≤ ω s + ω t :=
  hsub s hs t ht

/-- Underlying `IsBigO` relation of `bmtWeightPreceq`. -/
theorem bmtWeightPreceq.isBigO (h : bmtWeightPreceq σ ω) : ω =O[atTop] σ :=
  h

/-- Reflexivity of `bmtWeightPreceq`. -/
theorem bmtWeightPreceq_refl (ω : ℝ → ℝ) : bmtWeightPreceq ω ω :=
  Asymptotics.isBigO_refl ω atTop

/-- Reflexivity of `bmtWeightPreceq` in dot-notation form. -/
theorem bmtWeightPreceq.refl (ω : ℝ → ℝ) : bmtWeightPreceq ω ω :=
  bmtWeightPreceq_refl ω

/-- Transitivity of `bmtWeightPreceq`. -/
theorem bmtWeightPreceq_trans (h1 : bmtWeightPreceq σ ω) (h2 : bmtWeightPreceq ω τ) :
    bmtWeightPreceq σ τ :=
  h2.trans h1

/-- Transitivity of `bmtWeightPreceq` in dot-notation form. -/
theorem bmtWeightPreceq.trans (h1 : bmtWeightPreceq σ ω) (h2 : bmtWeightPreceq ω τ) :
    bmtWeightPreceq σ τ :=
  bmtWeightPreceq_trans h1 h2

end BasicBMT

/-! ### Young conjugate and Fenchel–Moreau calculus -/

/-- Young conjugate `φ^*(t) = sup_{s ≥ 0} (s * t - ω (exp s))` associated with `ω`
(reusing `Ultradifferentiable.bmtYoungConj`). -/
noncomputable abbrev youngConjugate (ω : ℝ → ℝ) (t : ℝ) : ℝ :=
  bmtYoungConj ω t

theorem youngConjugate_eq_bmtYoungConj (ω : ℝ → ℝ) (t : ℝ) :
    youngConjugate ω t = bmtYoungConj ω t :=
  rfl

theorem youngConjugate_def (ω : ℝ → ℝ) (t : ℝ) :
    youngConjugate ω t = sSup {r : ℝ | ∃ s ≥ (0 : ℝ), r = s * t - ω (Real.exp s)} := by
  rw [youngConjugate_eq_bmtYoungConj, bmtYoungConj_def]
  congr 1
  ext r
  exact exists_congr fun s ↦ and_congr_right fun _ ↦ by rw [mul_comm s t]

section YoungConjugate

variable {ω : ℝ → ℝ}

/-- The defining set of `youngConjugate ω t` is nonempty for every `ω` and `t`. -/
theorem youngConjugate_nonempty (ω : ℝ → ℝ) (t : ℝ) :
    {r : ℝ | ∃ s ≥ (0 : ℝ), r = s * t - ω (Real.exp s)}.Nonempty :=
  ⟨0 * t - ω (Real.exp 0), 0, le_rfl, rfl⟩

/-- The defining set of `youngConjugate ω t` is bounded above for any BMT weight `ω` and `t : ℝ`. -/
theorem youngConjugate_bddAbove (hω : IsBMTWeight ω) (t : ℝ) :
    BddAbove {r : ℝ | ∃ s ≥ (0 : ℝ), r = s * t - ω (Real.exp s)} := by
  have hc : 0 < (|t| + 1)⁻¹ := inv_pos.mpr (by positivity)
  rcases eventually_atTop.mp (hω.log_isLittleO.bound hc) with ⟨R₀, hR₀⟩
  let R : ℝ := max R₀ 1
  let S₀ : ℝ := max (Real.log R) 0
  refine ⟨S₀ * |t|, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  by_cases hsS : s ≤ S₀
  · have hmul : s * t ≤ S₀ * |t| :=
      (le_abs_self _).trans (by
        rw [abs_mul, abs_of_nonneg hs]
        exact mul_le_mul_of_nonneg_right hsS (abs_nonneg t))
    linarith [hω.nonneg (Real.exp_pos s).le]
  · push Not at hsS
    have hR1 : 1 ≤ R := le_max_right R₀ 1
    have hexpR : R ≤ Real.exp s := by
      rw [← Real.exp_log (zero_lt_one.trans_le hR1)]
      exact Real.exp_le_exp.mpr ((le_max_left (Real.log R) 0).trans_lt hsS).le
    have hbd := hR₀ (Real.exp s) ((le_max_left R₀ 1).trans hexpR)
    rw [Real.norm_of_nonneg (Real.log_nonneg (hR1.trans hexpR)),
      Real.norm_of_nonneg (hω.nonneg (Real.exp_pos s).le), Real.log_exp] at hbd
    have hω_ge : (|t| + 1) * s ≤ ω (Real.exp s) := by
      rwa [inv_mul_eq_div, le_div_iff₀' (by positivity : (0 : ℝ) < |t| + 1)] at hbd
    have hst : s * t ≤ s * |t| := mul_le_mul_of_nonneg_left (le_abs_self t) hs
    have hneg : s * t - ω (Real.exp s) ≤ 0 := by nlinarith
    exact hneg.trans (mul_nonneg (le_max_right _ _) (abs_nonneg t))

/-- Lower bound `s * t - ω (Real.exp s) ≤ youngConjugate ω t` for `s ≥ 0`. -/
theorem le_youngConjugate (hω : IsBMTWeight ω) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    s * t - ω (Real.exp s) ≤ youngConjugate ω t := by
  rw [youngConjugate_def]
  exact le_csSup (youngConjugate_bddAbove hω t) ⟨s, hs, rfl⟩

/-- Upper bound criterion for `youngConjugate ω t` (without boundedness hypotheses). -/
theorem youngConjugate_le {t a : ℝ} (h : ∀ s ≥ (0 : ℝ), s * t - ω (Real.exp s) ≤ a) :
    youngConjugate ω t ≤ a := by
  rw [youngConjugate_def]
  exact csSup_le (youngConjugate_nonempty ω t) (by rintro _ ⟨s, hs, rfl⟩; exact h s hs)

/-- Characterization `youngConjugate ω t ≤ a ↔ ∀ s ≥ 0, s * t - ω (Real.exp s) ≤ a`. -/
theorem youngConjugate_le_iff (hω : IsBMTWeight ω) (t a : ℝ) :
    youngConjugate ω t ≤ a ↔ ∀ s ≥ (0 : ℝ), s * t - ω (Real.exp s) ≤ a :=
  ⟨fun h _s hs ↦ (le_youngConjugate hω hs t).trans h, youngConjugate_le⟩

/-- For `t ≤ 0`, `youngConjugate ω t = -ω 1`. -/
theorem youngConjugate_of_nonpos (hω : IsBMTWeight ω) {t : ℝ} (ht : t ≤ 0) :
    youngConjugate ω t = -ω 1 := by
  refine le_antisymm (youngConjugate_le fun s hs ↦ ?_) ?_
  · have hmon : ω 1 ≤ ω (Real.exp s) :=
      hω.monotoneOn zero_le_one (Real.exp_pos s).le (Real.one_le_exp hs)
    linarith [mul_nonpos_of_nonneg_of_nonpos hs ht]
  · simpa using le_youngConjugate hω le_rfl t

/-- Value at zero: `youngConjugate ω 0 = -ω 1`. -/
theorem youngConjugate_zero (hω : IsBMTWeight ω) : youngConjugate ω 0 = -ω 1 :=
  youngConjugate_of_nonpos hω le_rfl

/-- Nonpositivity at zero: `youngConjugate ω 0 ≤ 0`. -/
theorem youngConjugate_zero_nonpos (hω : IsBMTWeight ω) : youngConjugate ω 0 ≤ 0 := by
  rw [youngConjugate_zero hω]
  exact neg_nonpos.mpr (hω.nonneg zero_le_one)

/-- Universal lower bound `-ω 1 ≤ youngConjugate ω t`. -/
theorem neg_le_youngConjugate (hω : IsBMTWeight ω) (t : ℝ) : -ω 1 ≤ youngConjugate ω t := by
  simpa using le_youngConjugate hω le_rfl t

/-- Global monotonicity of `youngConjugate ω` on `ℝ`. -/
theorem monotone_youngConjugate (hω : IsBMTWeight ω) : Monotone (youngConjugate ω) :=
  fun _ _ h ↦ youngConjugate_le fun _s hs ↦
    (sub_le_sub_right (mul_le_mul_of_nonneg_left h hs) _).trans (le_youngConjugate hω hs _)

/-- Monotonicity of `youngConjugate ω` on `[0, ∞)`. -/
theorem monotoneOn_youngConjugate (hω : IsBMTWeight ω) :
    MonotoneOn (youngConjugate ω) (Set.Ici 0) :=
  (monotone_youngConjugate hω).monotoneOn _

/-- Global convexity of `youngConjugate ω` on `ℝ`. -/
theorem convexOn_univ_youngConjugate (hω : IsBMTWeight ω) :
    ConvexOn ℝ Set.univ (youngConjugate ω) := by
  refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ youngConjugate_le fun s hs ↦ ?_⟩
  simp only [smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (le_youngConjugate hω hs t₁) ha
  have h2 := mul_le_mul_of_nonneg_left (le_youngConjugate hω hs t₂) hb
  have hid : s * (a * t₁ + b * t₂) - ω (Real.exp s) =
      a * (s * t₁ - ω (Real.exp s)) + b * (s * t₂ - ω (Real.exp s)) := by
    calc
      s * (a * t₁ + b * t₂) - ω (Real.exp s) =
          s * (a * t₁ + b * t₂) - (a + b) * ω (Real.exp s) := by rw [hab, one_mul]
      _ = a * (s * t₁ - ω (Real.exp s)) + b * (s * t₂ - ω (Real.exp s)) := by ring
  linarith

/-- Convexity of `youngConjugate ω` on `[0, ∞)`. -/
theorem convexOn_youngConjugate (hω : IsBMTWeight ω) :
    ConvexOn ℝ (Set.Ici 0) (youngConjugate ω) :=
  (convexOn_univ_youngConjugate hω).subset (Set.subset_univ _) (convex_Ici 0)

/-- Superadditivity of `youngConjugate ω` on `[0, ∞)`. -/
theorem superadditive_youngConjugate (hω : IsBMTWeight ω) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    youngConjugate ω t + youngConjugate ω s ≤ youngConjugate ω (t + s) := by
  rcases eq_or_lt_of_le (add_nonneg ht hs) with h0 | hpos
  · have ht0 : t = 0 := by linarith
    have hs0 : s = 0 := by linarith
    subst ht0 hs0
    simpa [add_zero] using
      add_le_of_nonpos_right (a := youngConjugate ω 0) (youngConjugate_zero_nonpos hω)
  · have ha : 0 ≤ t / (t + s) := div_nonneg ht hpos.le
    have hb : 0 ≤ s / (t + s) := div_nonneg hs hpos.le
    have hab : t / (t + s) + s / (t + s) = 1 := by field_simp [hpos.ne']
    have ht_conv := (convexOn_youngConjugate hω).2 (show t + s ∈ Set.Ici (0 : ℝ) from hpos.le)
      (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ha hb hab
    have hs_conv := (convexOn_youngConjugate hω).2 (show t + s ∈ Set.Ici (0 : ℝ) from hpos.le)
      (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hb ha (by linarith)
    simp only [smul_eq_mul, mul_zero, add_zero] at ht_conv hs_conv
    rw [show t / (t + s) * (t + s) = t by field_simp [hpos.ne']] at ht_conv
    rw [show s / (t + s) * (t + s) = s by field_simp [hpos.ne']] at hs_conv
    have h1 :
        (t / (t + s) + s / (t + s)) * youngConjugate ω (t + s) = youngConjugate ω (t + s) := by
      rw [hab, one_mul]
    have h2 : (s / (t + s) + t / (t + s)) * youngConjugate ω 0 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (add_nonneg hb ha) (youngConjugate_zero_nonpos hω)
    linarith

/-- Monotonicity of `t ↦ youngConjugate ω t / t` on `(0, ∞)`. -/
theorem youngConjugate_div_mono (hω : IsBMTWeight ω) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (h : t₁ ≤ t₂) :
    youngConjugate ω t₁ / t₁ ≤ youngConjugate ω t₂ / t₂ := by
  have ht₂ : 0 < t₂ := lt_of_lt_of_le ht₁ h
  have ha : 0 ≤ t₁ / t₂ := div_nonneg ht₁.le ht₂.le
  have hb : 0 ≤ 1 - t₁ / t₂ := sub_nonneg.mpr ((div_le_one ht₂).mpr h)
  have hconv := (convexOn_youngConjugate hω).2 (show t₂ ∈ Set.Ici (0 : ℝ) from ht₂.le)
    (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ha hb (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero] at hconv
  rw [show t₁ / t₂ * t₂ = t₁ by field_simp [ht₂.ne']] at hconv
  have hzero : (1 - t₁ / t₂) * youngConjugate ω 0 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hb (youngConjugate_zero_nonpos hω)
  have hle : youngConjugate ω t₁ ≤ (t₁ / t₂) * youngConjugate ω t₂ := by linarith
  calc
    youngConjugate ω t₁ / t₁ ≤ ((t₁ / t₂) * youngConjugate ω t₂) / t₁ :=
      div_le_div_of_nonneg_right hle ht₁.le
    _ = youngConjugate ω t₂ / t₂ := by field_simp [ht₁.ne', ht₂.ne']

/-- Superlinear growth: `youngConjugate ω t / t → +∞` as `t → +∞`. -/
theorem tendsto_youngConjugate_div_atTop (hω : IsBMTWeight ω) :
    Tendsto (fun t ↦ youngConjugate ω t / t) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  let s : ℝ := max B 0 + 1
  refine ⟨max 1 (|ω (Real.exp s)| + 1), fun t ht ↦ ?_⟩
  have ht0 : 0 < t := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
  have hdiv : ω (Real.exp s) / t ≤ 1 :=
    (div_le_one ht0).mpr ((le_abs_self _).trans (by linarith [(le_max_right _ _).trans ht]))
  have hle := div_le_div_of_nonneg_right (le_youngConjugate hω (by positivity : 0 ≤ s) t) ht0.le
  rw [sub_div, mul_div_cancel_right₀ _ ht0.ne'] at hle
  linarith [le_max_left B 0]

/-- One-dimensional Fenchel–Moreau theorem on `[0, ∞)`: the biconjugate of `s ↦ ω(exp s)`
recovers `ω(exp s)` for every `s ≥ 0`. -/
theorem youngBiconjugate_eq (hω : IsBMTWeight ω) {s : ℝ} (hs : 0 ≤ s) :
    sSup {r : ℝ | ∃ t ≥ (0 : ℝ), r = s * t - youngConjugate ω t} = ω (Real.exp s) := by
  let f : ℝ → ℝ := fun u ↦ ω (Real.exp u)
  have hmem : ∃ t ≥ (0 : ℝ), s * t - youngConjugate ω t = f s := by
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · exact ⟨0, le_rfl, by simp [f, youngConjugate_zero hω]⟩
    · have hs_int : s ∈ interior (Set.Ici (0 : ℝ)) := by rw [interior_Ici]; exact hs_pos
      let t : ℝ := derivWithin f (Set.Ioi s) s
      have htend : Tendsto (slope f s) (𝓝[>] s) (𝓝 t) :=
        (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
          (hω.convexOn_exp.hasDerivWithinAt_rightDeriv_of_mem_interior hs_int)
      have ht_nonneg : 0 ≤ t := by
        refine ge_of_tendsto htend ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hu_gt : s < u := hu
        rw [slope_def_field]
        exact div_nonneg (sub_nonneg.mpr (hω.monotoneOn (Real.exp_pos s).le
          (Real.exp_pos u).le (Real.exp_le_exp.mpr hu_gt.le))) (sub_pos.mpr hu_gt).le
      have htan : ∀ u ≥ (0 : ℝ), f s + t * (u - s) ≤ f u := fun u hu ↦ by
        rcases lt_trichotomy u s with hus | rfl | hsu
        · have hsl := (hω.convexOn_exp.slope_le_leftDeriv_of_mem_interior hu hs_int hus).trans
            (hω.convexOn_exp.leftDeriv_le_rightDeriv_of_mem_interior hs_int)
          rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hus)] at hsl
          linarith
        · simp
        · have hsl := hω.convexOn_exp.rightDeriv_le_slope_of_mem_interior hs_int hu hsu
          rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hsu)] at hsl
          linarith
      have hconj_eq : youngConjugate ω t = s * t - f s :=
        le_antisymm (youngConjugate_le fun u hu ↦ by linarith [htan u hu])
          (le_youngConjugate hω hs t)
      exact ⟨t, ht_nonneg, by linarith⟩
  rcases hmem with ⟨t₀, ht₀, hval⟩
  refine IsGreatest.csSup_eq ⟨⟨t₀, ht₀, hval.symm⟩, ?_⟩
  rintro _ ⟨t, _, rfl⟩
  linarith [le_youngConjugate hω hs t]

/-- Young conjugate exponential bound: for `r ≥ 1`, `K > 0`, and `k : ℕ`,
`r ^ k * exp (-ω r / K) ≤ exp (K⁻¹ * youngConjugate ω (k * K))`. -/
theorem rpow_mul_exp_neg_div_le_exp_youngConjugate (hω : IsBMTWeight ω) {r K : ℝ} (hr : 1 ≤ r)
    (hK : 0 < K) (k : ℕ) :
    r ^ k * Real.exp (-ω r / K) ≤ Real.exp (K⁻¹ * youngConjugate ω (k * K)) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hconj := le_youngConjugate hω (Real.log_nonneg hr) (k * K)
  rw [Real.exp_log hr_pos] at hconj
  have hmul := mul_le_mul_of_nonneg_left hconj (inv_pos.mpr hK).le
  have harg : K⁻¹ * (Real.log r * (k * K) - ω r) = Real.log (r ^ k) + (-ω r / K) := by
    rw [Real.log_pow]; field_simp [hK.ne']; ring
  rw [harg] at hmul
  have hexp := Real.exp_le_exp.mpr hmul
  rwa [Real.exp_add, Real.exp_log (pow_pos hr_pos k)] at hexp

/-- Dilation absorption for the Young conjugate: for every `B > 0` and `h > 0`, there exist
`C > 0` and `h' > h` such that for all `k : ℕ`,
`B ^ k * exp (h⁻¹ * youngConjugate ω (k * h)) ≤ C * exp (h'⁻¹ * youngConjugate ω (k * h'))`. -/
theorem exists_const_mul_exp_youngConjugate_le (hω : IsBMTWeight ω) {B h : ℝ} (hB : 0 < B)
    (hh : 0 < h) :
    ∃ C > (0 : ℝ), ∃ h' > h, ∀ k : ℕ,
      B ^ k * Real.exp (h⁻¹ * youngConjugate ω (k * h)) ≤
        C * Real.exp (h'⁻¹ * youngConjugate ω (k * h')) := by
  let B₁ : ℝ := max B 1
  have hB₁ : 1 ≤ B₁ := le_max_right B 1
  have hB₁_pos : 0 < B₁ := zero_lt_one.trans_le hB₁
  rcases hω.exists_mul_add_le hB₁_pos with ⟨K, hK1, C₀, hC₀, hω_dil⟩
  let h' : ℝ := K * h
  have hh' : h < h' := lt_mul_of_one_lt_left hh hK1
  have hh'_pos : 0 < h' := hh.trans hh'
  refine ⟨Real.exp (h'⁻¹ * C₀), Real.exp_pos _, h', hh', fun k ↦ ?_⟩
  have hconj_bound :
      (k : ℝ) * Real.log B₁ + h⁻¹ * youngConjugate ω (k * h) ≤
        h'⁻¹ * youngConjugate ω (k * h') + h'⁻¹ * C₀ := by
    have hsup : youngConjugate ω (k * h) ≤
        h * (h'⁻¹ * youngConjugate ω (k * h') + h'⁻¹ * C₀ - (k : ℝ) * Real.log B₁) := by
      refine youngConjugate_le fun s hs ↦ ?_
      let s' : ℝ := s + Real.log B₁
      have hs' : 0 ≤ s' := add_nonneg hs (Real.log_nonneg hB₁)
      have hexp_eq : Real.exp s' = B₁ * Real.exp s := by
        dsimp only [s']; rw [Real.exp_add, Real.exp_log hB₁_pos, mul_comm]
      have hω_le : ω (Real.exp s') ≤ K * ω (Real.exp s) + C₀ := by
        rw [hexp_eq]; exact hω_dil (Real.exp s) (Real.exp_pos s).le
      have hdiv : h'⁻¹ * ω (Real.exp s') ≤ h⁻¹ * ω (Real.exp s) + h'⁻¹ * C₀ := by
        have hmul := mul_le_mul_of_nonneg_left hω_le (inv_pos.mpr hh'_pos).le
        have hK_eq : h'⁻¹ * (K * ω (Real.exp s) + C₀) = h⁻¹ * ω (Real.exp s) + h'⁻¹ * C₀ := by
          dsimp only [h']; field_simp [hh.ne', (zero_lt_one.trans hK1).ne']
        linarith
      have hmain : (k : ℝ) * s' - h⁻¹ * ω (Real.exp s) ≤
          h'⁻¹ * youngConjugate ω (k * h') + h'⁻¹ * C₀ := by
        have hconj := mul_le_mul_of_nonneg_left (le_youngConjugate hω hs' (k * h'))
          (inv_pos.mpr hh'_pos).le
        have hrew : h'⁻¹ * (s' * ((k : ℝ) * h') - ω (Real.exp s')) =
            (k : ℝ) * s' - h'⁻¹ * ω (Real.exp s') := by field_simp [hh'_pos.ne']
        rw [hrew] at hconj
        linarith
      have hmul_h := mul_le_mul_of_nonneg_left hmain hh.le
      have hleft : h * ((k : ℝ) * s' - h⁻¹ * ω (Real.exp s)) =
          s * ((k : ℝ) * h) - ω (Real.exp s) + h * ((k : ℝ) * Real.log B₁) := by
        dsimp only [s']; field_simp [hh.ne']; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsup (inv_pos.mpr hh).le
    rw [← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul] at hmul
    linarith
  have hB₁_pow : B₁ ^ k = Real.exp ((k : ℝ) * Real.log B₁) := by
    rw [← Real.rpow_natCast B₁ k, Real.rpow_def_of_pos hB₁_pos, mul_comm]
  calc
    B ^ k * Real.exp (h⁻¹ * youngConjugate ω (k * h))
        ≤ B₁ ^ k * Real.exp (h⁻¹ * youngConjugate ω (k * h)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB.le (le_max_left B 1) k)
            (Real.exp_pos _).le
    _ = Real.exp ((k : ℝ) * Real.log B₁ + h⁻¹ * youngConjugate ω (k * h)) := by
        rw [hB₁_pow, Real.exp_add]
    _ ≤ Real.exp (h'⁻¹ * youngConjugate ω (k * h') + h'⁻¹ * C₀) :=
        Real.exp_le_exp.mpr hconj_bound
    _ = Real.exp (h'⁻¹ * C₀) * Real.exp (h'⁻¹ * youngConjugate ω (k * h')) := by
        rw [Real.exp_add, mul_comm]

/-- Subadditive Young conjugate product inequality:
if `IsSubadditiveOn ω` and `0 < λ`, then for all `j k : ℕ`,
`exp (λ⁻¹ * φ^*(j λ)) * exp (λ⁻¹ * φ^*(k λ))` is at most
`(j! * k! / (j + k)!) * exp (λ⁻¹ * φ^*((j + k) λ))`. -/
theorem exp_youngConjugate_mul_le_of_isSubadditiveOn (hω : IsBMTWeight ω)
    (hsub : IsSubadditiveOn ω) {lam : ℝ} (hlam : 0 < lam) (j k : ℕ) :
    Real.exp (lam⁻¹ * youngConjugate ω (j * lam)) *
        Real.exp (lam⁻¹ * youngConjugate ω (k * lam)) ≤
      ((j.factorial : ℝ) * (k.factorial : ℝ) / ((j + k).factorial : ℝ)) *
        Real.exp (lam⁻¹ * youngConjugate ω ((j + k) * lam)) := by
  have hchoose_pos : (0 : ℝ) < ((j + k).choose j : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right j k))
  have hstep : ∀ s₁ ≥ (0 : ℝ), ∀ s₂ ≥ (0 : ℝ),
      Real.log ((j + k).choose j : ℝ) +
          (lam⁻¹ * (s₁ * (j * lam) - ω (Real.exp s₁)) +
            lam⁻¹ * (s₂ * (k * lam) - ω (Real.exp s₂))) ≤
        lam⁻¹ * youngConjugate ω (((j + k : ℕ) : ℝ) * lam) := by
    intro s₁ hs₁ s₂ hs₂
    let x : ℝ := Real.exp s₁
    let y : ℝ := Real.exp s₂
    have hx : 0 < x := Real.exp_pos s₁
    have hy : 0 < y := Real.exp_pos s₂
    have hxy1 : 1 ≤ x + y := by linarith [Real.one_le_exp hs₁, hy]
    let s : ℝ := Real.log (x + y)
    have hbinom : ((j + k).choose j : ℝ) * x ^ j * y ^ k ≤ (x + y) ^ (j + k) := by
      have hterm : ((j + k).choose j : ℝ) * x ^ j * y ^ k =
          x ^ j * y ^ (j + k - j) * ((j + k).choose j : ℝ) := by
        rw [Nat.add_sub_cancel_left]; ring
      rw [hterm, add_pow]
      exact Finset.single_le_sum (f := fun i ↦ x ^ i * y ^ (j + k - i) * ((j + k).choose i : ℝ))
        (fun i _ ↦ mul_nonneg (mul_nonneg (pow_nonneg hx.le i) (pow_nonneg hy.le _))
          (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right j k)))
    have hlog_binom : Real.log ((j + k).choose j : ℝ) + (j : ℝ) * s₁ + (k : ℝ) * s₂ ≤
        ((j + k : ℕ) : ℝ) * s := by
      have hlog := Real.log_le_log (mul_pos (mul_pos hchoose_pos (pow_pos hx j)) (pow_pos hy k))
        hbinom
      rw [Real.log_mul (mul_pos hchoose_pos (pow_pos hx j)).ne' (pow_pos hy k).ne',
        Real.log_mul hchoose_pos.ne' (pow_pos hx j).ne', Real.log_pow, Real.log_pow,
        Real.log_pow, Real.log_exp s₁, Real.log_exp s₂] at hlog
      simpa [s, add_assoc] using hlog
    have hω_sub : ω (Real.exp s) ≤ ω (Real.exp s₁) + ω (Real.exp s₂) := by
      rw [Real.exp_log (zero_lt_one.trans_le hxy1)]
      exact hsub.add_le hx.le hy.le
    have hconj := mul_le_mul_of_nonneg_left
      (le_youngConjugate hω (Real.log_nonneg hxy1) (((j + k : ℕ) : ℝ) * lam))
      (inv_pos.mpr hlam).le
    have hlhs :
        Real.log ((j + k).choose j : ℝ) +
            (lam⁻¹ * (s₁ * ((j : ℝ) * lam) - ω (Real.exp s₁)) +
              lam⁻¹ * (s₂ * ((k : ℝ) * lam) - ω (Real.exp s₂))) =
          (Real.log ((j + k).choose j : ℝ) + (j : ℝ) * s₁ + (k : ℝ) * s₂) -
            lam⁻¹ * (ω (Real.exp s₁) + ω (Real.exp s₂)) := by
      field_simp [hlam.ne']; ring
    have hrhs :
        lam⁻¹ * (s * (((j + k : ℕ) : ℝ) * lam) - ω (Real.exp s)) =
          ((j + k : ℕ) : ℝ) * s - lam⁻¹ * ω (Real.exp s) := by
      field_simp [hlam.ne']
    have hω_lam := mul_le_mul_of_nonneg_left hω_sub (inv_pos.mpr hlam).le
    linarith
  have hs₁_bound : ∀ s₁ ≥ (0 : ℝ),
      Real.log ((j + k).choose j : ℝ) +
          (lam⁻¹ * (s₁ * (j * lam) - ω (Real.exp s₁)) + lam⁻¹ * youngConjugate ω (k * lam)) ≤
        lam⁻¹ * youngConjugate ω (((j + k : ℕ) : ℝ) * lam) := fun s₁ hs₁ ↦ by
    have hsup₂ : youngConjugate ω (k * lam) ≤
        lam * (lam⁻¹ * youngConjugate ω (((j + k : ℕ) : ℝ) * lam) -
          Real.log ((j + k).choose j : ℝ) -
          lam⁻¹ * (s₁ * (j * lam) - ω (Real.exp s₁))) := by
      refine youngConjugate_le fun s₂ hs₂ ↦ ?_
      have hmul := mul_le_mul_of_nonneg_left (hstep s₁ hs₁ s₂ hs₂) hlam.le
      field_simp [hlam.ne'] at hmul; field_simp [hlam.ne']; linarith
    have hmul := mul_le_mul_of_nonneg_left hsup₂ (inv_pos.mpr hlam).le
    rw [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul] at hmul; linarith
  have hlog_final :
      Real.log ((j + k).choose j : ℝ) +
          (lam⁻¹ * youngConjugate ω (j * lam) + lam⁻¹ * youngConjugate ω (k * lam)) ≤
        lam⁻¹ * youngConjugate ω (((j + k : ℕ) : ℝ) * lam) := by
    have hsup₁ : youngConjugate ω (j * lam) ≤
        lam * (lam⁻¹ * youngConjugate ω (((j + k : ℕ) : ℝ) * lam) -
          Real.log ((j + k).choose j : ℝ) - lam⁻¹ * youngConjugate ω (k * lam)) := by
      refine youngConjugate_le fun s₁ hs₁ ↦ ?_
      have hmul := mul_le_mul_of_nonneg_left (hs₁_bound s₁ hs₁) hlam.le
      field_simp [hlam.ne'] at hmul; field_simp [hlam.ne']; linarith
    have hmul := mul_le_mul_of_nonneg_left hsup₁ (inv_pos.mpr hlam).le
    rw [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul] at hmul; linarith
  have hexp := Real.exp_le_exp.mpr hlog_final
  rw [Real.exp_add, Real.exp_log hchoose_pos, Real.exp_add] at hexp
  have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hjkf : ((j + k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + k))
  have hchoose_eq : ((j + k).choose j : ℝ) =
      ((j + k).factorial : ℝ) / ((j.factorial : ℝ) * (k.factorial : ℝ)) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j k)
    rw [Nat.add_sub_cancel_left] at hnat
    have hcast : ((j + k).choose j : ℝ) * ((j.factorial : ℝ) * (k.factorial : ℝ)) =
        ((j + k).factorial : ℝ) := by
      simpa [Nat.cast_mul, mul_assoc] using congrArg ((↑) : ℕ → ℝ) hnat
    exact eq_div_of_mul_eq (mul_ne_zero hjf hkf) hcast
  rw [hchoose_eq] at hexp
  have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) * (k.factorial : ℝ) / ((j + k).factorial : ℝ) :=
    by positivity
  have hmul := mul_le_mul_of_nonneg_left hexp hfac_pos.le
  have hinv :
      ((j.factorial : ℝ) * (k.factorial : ℝ) / ((j + k).factorial : ℝ)) *
          (((j + k).factorial : ℝ) / ((j.factorial : ℝ) * (k.factorial : ℝ)) *
            (Real.exp (lam⁻¹ * youngConjugate ω (j * lam)) *
              Real.exp (lam⁻¹ * youngConjugate ω (k * lam)))) =
        Real.exp (lam⁻¹ * youngConjugate ω (j * lam)) *
          Real.exp (lam⁻¹ * youngConjugate ω (k * lam)) := by
    field_simp [hjf, hkf, hjkf]
  rw [hinv] at hmul
  simpa [Nat.cast_add] using hmul

/-- Iterated subadditive Young conjugate product inequality for a nonempty tuple `a : Fin k → ℕ`
with `1 ≤ k`. -/
theorem prod_exp_youngConjugate_le_of_isSubadditiveOn (hω : IsBMTWeight ω)
    (hsub : IsSubadditiveOn ω) {lam : ℝ} (hlam : 0 < lam) {k : ℕ} (hk : 1 ≤ k)
    (a : Fin k → ℕ) :
    (∏ r : Fin k, Real.exp (lam⁻¹ * youngConjugate ω ((a r : ℝ) * lam))) ≤
      ((∏ r : Fin k, ((a r).factorial : ℝ)) / ((∑ r : Fin k, a r).factorial : ℝ)) *
        Real.exp (lam⁻¹ * youngConjugate ω (((∑ r : Fin k, a r : ℕ) : ℝ) * lam)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Fin.prod_univ_one, Fin.prod_univ_one, Fin.sum_univ_one,
      div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a 0))), one_mul]
  | succ k hk ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    set S : ℕ := ∑ r : Fin k, a r.succ
    have hmul_step := exp_youngConjugate_mul_le_of_isSubadditiveOn hω hsub hlam (a 0) S
    have hS_pos : (0 : ℝ) < (S.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos S)
    have hprod_nn : 0 ≤ ∏ r : Fin k, ((a r.succ).factorial : ℝ) :=
      Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hmain := mul_le_mul_of_nonneg_left (ih (fun r ↦ a r.succ))
      (Real.exp_pos (lam⁻¹ * youngConjugate ω ((a 0 : ℝ) * lam))).le
    refine hmain.trans ?_
    rw [show Real.exp (lam⁻¹ * youngConjugate ω ((a 0 : ℝ) * lam)) *
        (((∏ r : Fin k, ((a r.succ).factorial : ℝ)) / (S.factorial : ℝ)) *
          Real.exp (lam⁻¹ * youngConjugate ω ((S : ℝ) * lam))) =
        ((∏ r : Fin k, ((a r.succ).factorial : ℝ)) / (S.factorial : ℝ)) *
          (Real.exp (lam⁻¹ * youngConjugate ω ((a 0 : ℝ) * lam)) *
            Real.exp (lam⁻¹ * youngConjugate ω ((S : ℝ) * lam))) by ring]
    refine (mul_le_mul_of_nonneg_left hmul_step (div_nonneg hprod_nn hS_pos.le)).trans_eq ?_
    have hadd_eq : ((a 0 + S : ℕ) : ℝ) * lam = (a 0 : ℝ) * lam + (S : ℝ) * lam := by
      push_cast; ring
    rw [hadd_eq]
    field_simp [hS_pos.ne']

end YoungConjugate

/-! ### Composition Faà di Bruno formula and BMT estimates for `Complex.exp ∘ g` -/

/-- Finset of positive compositions `a : Fin k → ℕ` of `m` into `k` parts (`∀ r, 1 ≤ a r` and
`∑ r, a r = m`). -/
def posCompositions (m k : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 m).filter (fun a ↦ ∑ r, a r = m)

theorem posCompositions_def (m k : ℕ) :
    posCompositions m k =
      (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 m).filter (fun a ↦ ∑ r, a r = m) :=
  rfl

@[simp, grind =]
theorem mem_posCompositions {m k : ℕ} {a : Fin k → ℕ} :
    a ∈ posCompositions m k ↔ (∀ r, 1 ≤ a r) ∧ ∑ r, a r = m := by
  simp only [posCompositions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun r ↦ (h1 r).1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun r ↦ ⟨h1 r, ?_⟩, h2⟩⟩
  calc
    a r ≤ ∑ j : Fin k, a j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
    _ = m := h2

private lemma posCompositions_zero_left {m : ℕ} (hm : 1 ≤ m) : posCompositions m 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro a ha
  rw [mem_posCompositions] at ha
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at ha
  omega

/-- Number of positive compositions of `m ≥ 1` into `k ≥ 1` parts is `(m - 1).choose (k - 1)`. -/
theorem card_posCompositions {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (posCompositions m k).card = (m - 1).choose (k - 1) := by
  induction m, hm using Nat.le_induction generalizing k with
  | base =>
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
    cases k' with
    | zero =>
      have hsub : posCompositions 1 1 = {fun _ ↦ 1} := by
        ext a
        simp only [mem_posCompositions, Fin.forall_fin_one, Fin.sum_univ_one,
          Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ ↦ funext fun i ↦ by fin_cases i; exact h, fun h ↦ by subst h; simp⟩
      simp [hsub]
    | succ k' =>
      have hempty : posCompositions 1 (k' + 2) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        rw [mem_posCompositions] at ha
        have hle : k' + 2 ≤ ∑ r : Fin (k' + 2), a r := by
          calc
            k' + 2 = ∑ _r : Fin (k' + 2), 1 := by simp
            _ ≤ ∑ r : Fin (k' + 2), a r := Finset.sum_le_sum fun r _ ↦ ha.1 r
        omega
      simp [hempty]
  | succ m hm ih =>
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
    have hsplit : posCompositions (m + 1) (k' + 1) =
        (posCompositions (m + 1) (k' + 1)).filter (fun a ↦ a 0 = 1) ∪
          (posCompositions (m + 1) (k' + 1)).filter (fun a ↦ 2 ≤ a 0) := by
      ext a
      simp only [Finset.mem_union, Finset.mem_filter, mem_posCompositions]
      refine ⟨fun ha ↦ ?_, fun h ↦ by rcases h with ⟨ha, _⟩ | ⟨ha, _⟩ <;> exact ha⟩
      rcases eq_or_lt_of_le (ha.1 0) with h1 | h2
      · exact Or.inl ⟨ha, h1.symm⟩
      · exact Or.inr ⟨ha, h2⟩
    have hdisj :
        Disjoint ((posCompositions (m + 1) (k' + 1)).filter (fun a ↦ a 0 = 1))
          ((posCompositions (m + 1) (k' + 1)).filter (fun a ↦ 2 ≤ a 0)) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      simp only [Finset.mem_filter] at ha1 ha2
      omega
    have hcard1 :
        ((posCompositions (m + 1) (k' + 1)).filter (fun a ↦ a 0 = 1)).card =
          (posCompositions m k').card := by
      refine Finset.card_nbij' (fun a ↦ Fin.tail a) (fun b ↦ Fin.cons 1 b) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_coe, Finset.mem_filter, mem_posCompositions] at ha ⊢
        refine ⟨fun r ↦ ha.1.1 r.succ, ?_⟩
        have hsum := ha.1.2
        rw [Fin.sum_univ_succ, ha.2] at hsum
        simp only [Fin.tail]; omega
      · intro b hb
        simp only [Finset.mem_coe, Finset.mem_filter, mem_posCompositions] at hb ⊢
        refine ⟨⟨Fin.forall_fin_succ.mpr ⟨le_rfl, hb.1⟩, ?_⟩, rfl⟩
        rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]; omega
      · intro a ha
        simp only [Finset.mem_coe, Finset.mem_filter] at ha
        ext i; refine Fin.cases ?_ (fun _ ↦ rfl) i; simpa using ha.2.symm
      · intro b _; ext i; simp [Fin.tail_cons]
    have hcard2 :
        ((posCompositions (m + 1) (k' + 1)).filter (fun a ↦ 2 ≤ a 0)).card =
          (posCompositions m (k' + 1)).card := by
      refine Finset.card_nbij' (fun a ↦ Function.update a 0 (a 0 - 1))
        (fun b ↦ Function.update b 0 (b 0 + 1)) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_coe, Finset.mem_filter, mem_posCompositions] at ha ⊢
        refine ⟨fun r ↦ ?_, ?_⟩
        · by_cases hr : r = 0
          · subst hr; simp; omega
          · simp [hr, ha.1.1 r]
        · have hsum := ha.1.2
          rw [Fin.sum_univ_succ] at hsum ⊢
          simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _)]
          omega
      · intro b hb
        simp only [Finset.mem_coe, Finset.mem_filter, mem_posCompositions] at hb ⊢
        refine ⟨⟨fun r ↦ ?_, ?_⟩, ?_⟩
        · by_cases hr : r = 0
          · subst hr; simp
          · simp [hr, hb.1 r]
        · rw [Fin.sum_univ_succ] at hb ⊢
          simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _)]
          omega
        · simp only [Function.update_self, Nat.reduceLeDiff]; exact hb.1 0
      · intro a ha
        simp only [Finset.mem_coe, Finset.mem_filter] at ha
        ext r; by_cases hr : r = 0
        · subst hr; simp; omega
        · simp [hr]
      · intro b _; ext r; by_cases hr : r = 0 <;> simp [*]
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hcard1, hcard2]
    cases k' with
    | zero => rw [posCompositions_zero_left hm, Finset.card_empty, zero_add, ih (by omega)]; simp
    | succ k' =>
      have hch : (m - 1).choose k' + (m - 1).choose (k' + 1) = m.choose (k' + 1) := by
        simpa [Nat.sub_add_cancel hm] using (Nat.choose_succ_succ (m - 1) k').symm
      rw [ih (by omega), ih (by omega)]
      simpa only [Nat.succ_sub_one, Nat.add_sub_cancel] using hch

private lemma prod_comp_insertNth {α β : Type*} [CommMonoid β] {k : ℕ} (f : α → β)
    (r : Fin (k + 1)) (x : α) (a : Fin k → α) :
    (∏ j : Fin (k + 1), f (Fin.insertNth (α := fun _ ↦ α) r x a j)) =
      f x * ∏ j : Fin k, f (a j) := by
  rw [Fin.prod_univ_succAbove _ r]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

private lemma hasDerivAt_iteratedDeriv_of_contDiffAt {g : ℝ → ℂ} {t : ℝ} {m j : ℕ}
    (hg : ContDiffAt ℝ (m + 1 : ℕ) g t) (hj : j ≤ m) :
    HasDerivAt (iteratedDeriv j g) (iteratedDeriv (j + 1) g t) t := by
  have hdiff : DifferentiableAt ℝ (iteratedDeriv j g) t := by
    have h0 := hg.contDiffWithinAt.differentiableWithinAt_iteratedDerivWithin
      (by exact_mod_cast Nat.lt_succ_of_le hj)
      (by rw [Set.insert_eq_of_mem (Set.mem_univ t)]; exact uniqueDiffOn_univ)
    rw [iteratedDerivWithin_univ, differentiableWithinAt_univ] at h0
    exact h0
  exact hdiff.hasDerivAt.congr_deriv (by rw [← iteratedDeriv_succ])

private noncomputable def cexpCompPoly (g : ℝ → ℂ) (m : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (m + 1), ((k.factorial : ℂ)⁻¹) *
    ∑ a ∈ posCompositions m k,
      ((m.factorial : ℂ) / ∏ r, ((a r).factorial : ℂ)) *
        ∏ r, iteratedDeriv (a r) g t

private lemma sum_posCompositions_update (g : ℝ → ℂ) (t : ℝ) (m k : ℕ) :
    (∑ a ∈ posCompositions m k,
      ((m.factorial : ℂ) / ∏ r, ((a r).factorial : ℂ)) *
        ∑ r : Fin k, ∏ j : Fin k, iteratedDeriv (Function.update a r (a r + 1) j) g t) =
    ∑ b ∈ posCompositions (m + 1) k,
      ((m.factorial : ℂ) / ∏ j, ((b j).factorial : ℂ)) *
        (∑ r : Fin k with 2 ≤ b r, (b r : ℂ)) * ∏ j : Fin k, iteratedDeriv (b j) g t := by
  have hl :
      (∑ a ∈ posCompositions m k,
        ((m.factorial : ℂ) / ∏ r, ((a r).factorial : ℂ)) *
          ∑ r : Fin k, ∏ j : Fin k, iteratedDeriv (Function.update a r (a r + 1) j) g t) =
      ∑ p ∈ posCompositions m k ×ˢ (Finset.univ : Finset (Fin k)),
        ((m.factorial : ℂ) / ∏ j, ((p.1 j).factorial : ℂ)) *
          ∏ j : Fin k, iteratedDeriv (Function.update p.1 p.2 (p.1 p.2 + 1) j) g t := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
  have hr :
      (∑ b ∈ posCompositions (m + 1) k,
        ((m.factorial : ℂ) / ∏ j, ((b j).factorial : ℂ)) *
          (∑ r : Fin k with 2 ≤ b r, (b r : ℂ)) * ∏ j : Fin k, iteratedDeriv (b j) g t) =
      ∑ q ∈ (posCompositions (m + 1) k ×ˢ (Finset.univ : Finset (Fin k))).filter
          (fun q ↦ 2 ≤ q.1 q.2),
        ((m.factorial : ℂ) / ∏ j, ((q.1 j).factorial : ℂ)) * (q.1 q.2 : ℂ) *
          ∏ j : Fin k, iteratedDeriv (q.1 j) g t := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs <;> ring
  rw [hl, hr]
  refine Finset.sum_nbij' (fun p ↦ (Function.update p.1 p.2 (p.1 p.2 + 1), p.2))
    (fun q ↦ (Function.update q.1 q.2 (q.1 q.2 - 1), q.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, r⟩ hp
    simp only [Finset.mem_product, mem_posCompositions, Finset.mem_univ, and_true] at hp
    simp only [Finset.mem_filter, Finset.mem_product, mem_posCompositions, Finset.mem_univ,
      and_true, Function.update_self]
    refine ⟨⟨fun j ↦ ?_, ?_⟩, by have := hp.1 r; omega⟩
    · by_cases hj : j = r
      · subst hj; simp
      · simp [hj, hp.1 j]
    · rw [← Finset.add_sum_erase Finset.univ (Function.update a r (a r + 1)) (Finset.mem_univ r)]
      rw [← Finset.add_sum_erase Finset.univ a (Finset.mem_univ r)] at hp
      have hsum_er :
          ∑ j ∈ Finset.univ.erase r, Function.update a r (a r + 1) j =
            ∑ j ∈ Finset.univ.erase r, a j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [Function.update_self, hsum_er]
      omega
  · rintro ⟨b, r⟩ hq
    simp only [Finset.mem_filter, Finset.mem_product, mem_posCompositions, Finset.mem_univ,
      and_true] at hq
    simp only [Finset.mem_product, mem_posCompositions, Finset.mem_univ, and_true]
    refine ⟨fun j ↦ ?_, ?_⟩
    · by_cases hj : j = r
      · subst hj; simp; omega
      · simp [hj, hq.1.1 j]
    · rw [← Finset.add_sum_erase Finset.univ (Function.update b r (b r - 1)) (Finset.mem_univ r)]
      rw [← Finset.add_sum_erase Finset.univ b (Finset.mem_univ r)] at hq
      have hsum_er :
          ∑ j ∈ Finset.univ.erase r, Function.update b r (b r - 1) j =
            ∑ j ∈ Finset.univ.erase r, b j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [Function.update_self, hsum_er]
      omega
  · rintro ⟨a, r⟩ _
    refine Prod.ext (funext fun j ↦ ?_) rfl
    by_cases hj : j = r <;> simp [hj]
  · rintro ⟨b, r⟩ hq
    simp only [Finset.mem_filter] at hq
    refine Prod.ext (funext fun j ↦ ?_) rfl
    by_cases hj : j = r
    · subst hj; simp; omega
    · simp [hj]
  · rintro ⟨a, r⟩ _
    simp only [Function.update_self]
    have hfac :
        ∏ j : Fin k, ((Function.update a r (a r + 1) j).factorial : ℂ) =
          ((a r + 1 : ℕ) : ℂ) * ∏ j : Fin k, ((a j).factorial : ℂ) := by
      rw [← Finset.mul_prod_erase Finset.univ
          (fun j ↦ ((Function.update a r (a r + 1) j).factorial : ℂ)) (Finset.mem_univ r),
        ← Finset.mul_prod_erase Finset.univ (fun j ↦ ((a j).factorial : ℂ)) (Finset.mem_univ r)]
      have hprod_er :
          ∏ j ∈ Finset.univ.erase r, ((Function.update a r (a r + 1) j).factorial : ℂ) =
            ∏ j ∈ Finset.univ.erase r, ((a j).factorial : ℂ) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [Function.update_self, hprod_er, Nat.factorial_succ]
      push_cast; ring
    have hnz1 : (∏ j : Fin k, ((a j).factorial : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnz2 : ((a r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    rw [hfac]; push_cast; field_simp [hnz1, hnz2]

private lemma sum_posCompositions_insertNth (g : ℝ → ℂ) (t : ℝ) (m k : ℕ) :
    (∑ a ∈ posCompositions m k, ∑ _r : Fin (k + 1),
      ((m.factorial : ℂ) / ∏ j, ((a j).factorial : ℂ)) *
        (deriv g t * ∏ j, iteratedDeriv (a j) g t)) =
    ∑ b ∈ posCompositions (m + 1) (k + 1),
      ((m.factorial : ℂ) / ∏ j, ((b j).factorial : ℂ)) *
        (∑ r : Fin (k + 1) with b r = 1, (b r : ℂ)) *
        ∏ j : Fin (k + 1), iteratedDeriv (b j) g t := by
  have hl :
      (∑ a ∈ posCompositions m k, ∑ _r : Fin (k + 1),
        ((m.factorial : ℂ) / ∏ j, ((a j).factorial : ℂ)) *
          (deriv g t * ∏ j, iteratedDeriv (a j) g t)) =
      ∑ p ∈ posCompositions m k ×ˢ (Finset.univ : Finset (Fin (k + 1))),
        ((m.factorial : ℂ) / ∏ j, ((p.1 j).factorial : ℂ)) *
          (deriv g t * ∏ j, iteratedDeriv (p.1 j) g t) := by
    rw [Finset.sum_product]
  have hr :
      (∑ b ∈ posCompositions (m + 1) (k + 1),
        ((m.factorial : ℂ) / ∏ j, ((b j).factorial : ℂ)) *
          (∑ r : Fin (k + 1) with b r = 1, (b r : ℂ)) *
          ∏ j : Fin (k + 1), iteratedDeriv (b j) g t) =
      ∑ q ∈ (posCompositions (m + 1) (k + 1) ×ˢ (Finset.univ : Finset (Fin (k + 1)))).filter
          (fun q ↦ q.1 q.2 = 1),
        ((m.factorial : ℂ) / ∏ j, ((q.1 j).factorial : ℂ)) * (q.1 q.2 : ℂ) *
          ∏ j : Fin (k + 1), iteratedDeriv (q.1 j) g t := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs <;> ring
  rw [hl, hr]
  refine Finset.sum_nbij' (fun p ↦ (Fin.insertNth p.2 1 p.1, p.2))
    (fun q ↦ (Fin.removeNth q.2 q.1, q.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, r⟩ hp
    simp only [Finset.mem_product, mem_posCompositions, Finset.mem_univ, and_true] at hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
    refine ⟨?_, by simp⟩
    rw [mem_posCompositions]
    refine ⟨fun j ↦ ?_, ?_⟩
    · rcases Fin.eq_self_or_eq_succAbove r j with rfl | ⟨i, rfl⟩ <;> simp [hp.1]
    · rw [Fin.sum_insertNth, hp.2, add_comm]
  · rintro ⟨b, r⟩ hq
    simp only [Finset.mem_filter, Finset.mem_product, mem_posCompositions, Finset.mem_univ,
      and_true] at hq
    simp only [Finset.mem_product, mem_posCompositions, Finset.mem_univ, and_true]
    refine ⟨fun i ↦ by simpa [Fin.removeNth_apply] using hq.1.1 (r.succAbove i), ?_⟩
    have hsum := hq.1.2
    rw [← Fin.add_sum_removeNth r b, hq.2] at hsum
    omega
  · rintro ⟨a, r⟩ _; ext j <;> [simp; rfl]
  · rintro ⟨b, r⟩ hq
    simp only [Finset.mem_filter] at hq
    ext j
    · refine Fin.succAboveCases r ?_ (fun i ↦ ?_) j
      · simpa using hq.2.symm
      · simp [Fin.removeNth_apply]
    · rfl
  · rintro ⟨a, r⟩ _
    rw [prod_comp_insertNth (fun n : ℕ ↦ (n.factorial : ℂ)) r 1 a,
      prod_comp_insertNth (fun n : ℕ ↦ iteratedDeriv n g t) r 1 a]
    simp

private lemma hasDerivAt_cexpCompPoly {g : ℝ → ℂ} {t : ℝ} {m : ℕ}
    (hg : ContDiffAt ℝ (m + 1 : ℕ) g t) :
    HasDerivAt (cexpCompPoly g m)
      (cexpCompPoly g (m + 1) t - deriv g t * cexpCompPoly g m t) t := by
  have hderiv_poly :
      HasDerivAt (cexpCompPoly g m)
        (∑ k ∈ Finset.range (m + 1), ((k.factorial : ℂ)⁻¹) *
          ∑ a ∈ posCompositions m k,
            ((m.factorial : ℂ) / ∏ r, ((a r).factorial : ℂ)) *
              ∑ r : Fin k,
                ∏ j : Fin k, iteratedDeriv (Function.update a r (a r + 1) j) g t) t := by
    refine HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.const_mul _ <|
      HasDerivAt.fun_sum fun a ha ↦ HasDerivAt.const_mul _ ?_
    rw [mem_posCompositions] at ha
    have hprod := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin k)))
      (f := fun r y ↦ iteratedDeriv (a r) g y) fun r _ ↦
        hasDerivAt_iteratedDeriv_of_contDiffAt hg (by
          calc
            a r ≤ ∑ j, a j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
            _ = m := ha.2)
    refine hprod.congr_deriv (Finset.sum_congr rfl fun r _ ↦ ?_)
    rw [smul_eq_mul, ← Finset.prod_erase_mul (Finset.univ : Finset (Fin k))
      (fun j ↦ iteratedDeriv (Function.update a r (a r + 1) j) g t) (Finset.mem_univ r),
      Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hsum_deriv :
      (∑ k ∈ Finset.range (m + 1), ((k.factorial : ℂ)⁻¹) *
        ∑ a ∈ posCompositions m k,
          ((m.factorial : ℂ) / ∏ r, ((a r).factorial : ℂ)) *
            ∑ r : Fin k, ∏ j : Fin k, iteratedDeriv (Function.update a r (a r + 1) j) g t) =
      ∑ k ∈ Finset.range (m + 2), ((k.factorial : ℂ)⁻¹) *
        ∑ b ∈ posCompositions (m + 1) k,
          ((m.factorial : ℂ) / ∏ j, ((b j).factorial : ℂ)) *
            (∑ r : Fin k with 2 ≤ b r, (b r : ℂ)) * ∏ j : Fin k, iteratedDeriv (b j) g t := by
    rw [Finset.sum_range_succ (fun k ↦ ((k.factorial : ℂ)⁻¹) *
      ∑ b ∈ posCompositions (m + 1) k, _)]
    have hextra :
        (((m + 1).factorial : ℂ)⁻¹) *
          ∑ b ∈ posCompositions (m + 1) (m + 1),
            ((m.factorial : ℂ) / ∏ j, ((b j).factorial : ℂ)) *
              (∑ r : Fin (m + 1) with 2 ≤ b r, (b r : ℂ)) *
              ∏ j : Fin (m + 1), iteratedDeriv (b j) g t = 0 := by
      refine mul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun b hb ↦ ?_))
      rw [mem_posCompositions] at hb
      have hzero : (Finset.univ.filter (fun r : Fin (m + 1) ↦ 2 ≤ b r)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        have hsum_ge : m + 2 ≤ ∑ j : Fin (m + 1), b j := by
          rw [← Finset.add_sum_erase Finset.univ b (Finset.mem_univ r)]
          have hle : m ≤ ∑ j ∈ (Finset.univ : Finset (Fin (m + 1))).erase r, b j := by
            calc
              m = ∑ _j ∈ (Finset.univ : Finset (Fin (m + 1))).erase r, 1 := by simp
              _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin (m + 1))).erase r, b j :=
                Finset.sum_le_sum fun j _ ↦ hb.1 j
          omega
        omega
      simp only [hzero, Finset.sum_empty, mul_zero, zero_mul]
    rw [hextra, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [sum_posCompositions_update]
  have hmul_deriv :
      deriv g t * cexpCompPoly g m t =
        ∑ k ∈ Finset.range (m + 2), ((k.factorial : ℂ)⁻¹) *
          ∑ b ∈ posCompositions (m + 1) k,
            ((m.factorial : ℂ) / ∏ j, ((b j).factorial : ℂ)) *
              (∑ r : Fin k with b r = 1, (b r : ℂ)) *
              ∏ j : Fin k, iteratedDeriv (b j) g t := by
    rw [Finset.sum_range_succ' (fun k ↦ ((k.factorial : ℂ)⁻¹) *
      ∑ b ∈ posCompositions (m + 1) k, _), posCompositions_zero_left (Nat.succ_pos m)]
    simp only [Finset.sum_empty, mul_zero, add_zero]
    dsimp only [cexpCompPoly]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hinv_eq : ((k.factorial : ℂ)⁻¹) = (k + 1 : ℂ) * (((k + 1).factorial : ℂ)⁻¹) := by
      have hk1 : (k + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero k
      have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [Nat.factorial_succ]; push_cast; field_simp [hk1, hkf]
    have hrewrite :
        deriv g t * (((k.factorial : ℂ)⁻¹) *
            ∑ a ∈ posCompositions m k,
              ((m.factorial : ℂ) / ∏ r, ((a r).factorial : ℂ)) *
                ∏ r, iteratedDeriv (a r) g t) =
          (((k + 1).factorial : ℂ)⁻¹) *
            ∑ a ∈ posCompositions m k, ∑ _r : Fin (k + 1),
              ((m.factorial : ℂ) / ∏ j, ((a j).factorial : ℂ)) *
                (deriv g t * ∏ j, iteratedDeriv (a j) g t) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Finset.mul_sum]
      rw [hinv_eq]
      refine Finset.sum_congr rfl fun a _ ↦ by push_cast; ring
    rw [hrewrite]
    congr 1
    exact sum_posCompositions_insertNth g t m k
  have hcomb :
      (∑ k ∈ Finset.range (m + 1), ((k.factorial : ℂ)⁻¹) *
        ∑ a ∈ posCompositions m k,
          ((m.factorial : ℂ) / ∏ r, ((a r).factorial : ℂ)) *
            ∑ r : Fin k, ∏ j : Fin k, iteratedDeriv (Function.update a r (a r + 1) j) g t) =
      cexpCompPoly g (m + 1) t - deriv g t * cexpCompPoly g m t := by
    rw [eq_sub_iff_add_eq, hsum_deriv, hmul_deriv, ← Finset.sum_add_distrib]
    dsimp only [cexpCompPoly]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [mem_posCompositions] at hb
    have hpart :
        (∑ r : Fin k with 2 ≤ b r, (b r : ℂ)) + (∑ r : Fin k with b r = 1, (b r : ℂ)) =
          ((m + 1 : ℕ) : ℂ) := by
      have hdisj : Disjoint (Finset.univ.filter (fun r : Fin k ↦ 2 ≤ b r))
          (Finset.univ.filter (fun r : Fin k ↦ b r = 1)) := by
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        simp only [Finset.mem_filter] at hr1 hr2; omega
      have hunion : Finset.univ.filter (fun r : Fin k ↦ 2 ≤ b r) ∪
          Finset.univ.filter (fun r : Fin k ↦ b r = 1) = Finset.univ := by
        ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have := hb.1 r; omega
      rw [← Finset.sum_union hdisj, hunion, ← Nat.cast_sum, hb.2]
    have hsum_eq :
        ((m.factorial : ℂ) / ∏ j, ((b j).factorial : ℂ)) *
            (∑ r : Fin k with 2 ≤ b r, (b r : ℂ)) * ∏ j, iteratedDeriv (b j) g t +
          ((m.factorial : ℂ) / ∏ j, ((b j).factorial : ℂ)) *
            (∑ r : Fin k with b r = 1, (b r : ℂ)) * ∏ j, iteratedDeriv (b j) g t =
        ((m.factorial : ℂ) / ∏ j, ((b j).factorial : ℂ)) *
            ((∑ r : Fin k with 2 ≤ b r, (b r : ℂ)) + (∑ r : Fin k with b r = 1, (b r : ℂ))) *
            ∏ j, iteratedDeriv (b j) g t := by ring
    rw [hsum_eq, hpart, Nat.factorial_succ]; push_cast; ring
  rw [← hcomb]
  exact hderiv_poly

/-- Faà di Bruno composition formula for `Complex.exp ∘ g`: for `g : ℝ → ℂ` of class `C^m` at
`t`, `iteratedDeriv m (Complex.exp ∘ g) t` expands over positive compositions `a : Fin k → ℕ` of
`m` with `a r ≥ 1` and `∑ r, a r = m`. -/
theorem iteratedDeriv_cexp_comp {g : ℝ → ℂ} {t : ℝ} {m : ℕ} (hg : ContDiffAt ℝ m g t) :
    iteratedDeriv m (Complex.exp ∘ g) t =
      Complex.exp (g t) *
        ∑ k ∈ Finset.range (m + 1), ((k.factorial : ℂ)⁻¹) *
          ∑ a ∈ posCompositions m k,
            ((m.factorial : ℂ) / ∏ r, ((a r).factorial : ℂ)) *
              ∏ r, iteratedDeriv (a r) g t := by
  change iteratedDeriv m (Complex.exp ∘ g) t = Complex.exp (g t) * cexpCompPoly g m t
  induction m generalizing t with
  | zero => simp [cexpCompPoly, posCompositions]
  | succ m ih =>
    rcases hg.contDiffOn' le_rfl (by simp) with ⟨U, hU, htU, hgU⟩
    rw [Set.insert_eq_of_mem (Set.mem_univ t), Set.univ_inter] at hgU
    have hev : iteratedDeriv m (Complex.exp ∘ g) =ᶠ[𝓝 t]
        fun y ↦ Complex.exp (g y) * cexpCompPoly g m y := by
      filter_upwards [hU.mem_nhds htU] with y hy
      exact ih (((hgU y hy).contDiffAt (hU.mem_nhds hy)).of_le (by exact_mod_cast Nat.le_succ m))
    have hdiff_g : DifferentiableAt ℝ g t :=
      hg.differentiableAt (by exact_mod_cast Nat.succ_ne_zero m)
    have hmul := (hdiff_g.hasDerivAt.cexp).mul (hasDerivAt_cexpCompPoly hg)
    have hderiv_eq : iteratedDeriv (m + 1) (Complex.exp ∘ g) t =
        deriv (fun y ↦ Complex.exp (g y) * cexpCompPoly g m y) t := by
      rw [iteratedDeriv_succ]; exact hev.deriv_eq
    rw [hderiv_eq]
    change deriv ((fun x ↦ Complex.exp (g x)) * cexpCompPoly g m) t = _
    rw [hmul.deriv]
    ring

private lemma card_posCompositions_le_two_pow {m k : ℕ} (hm : 1 ≤ m) :
    ((posCompositions m k).card : ℝ) ≤ (2 : ℝ) ^ m := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [posCompositions_zero_left hm]
  · rw [card_posCompositions hm hk]
    have hch : (m - 1).choose (k - 1) ≤ 2 ^ (m - 1) := by
      by_cases hk' : k - 1 ≤ m - 1
      · rw [← Nat.sum_range_choose (m - 1)]
        exact Finset.single_le_sum (f := fun i ↦ (m - 1).choose i) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hk'))
      · push Not at hk'
        rw [Nat.choose_eq_zero_of_lt hk']
        exact Nat.zero_le _
    exact_mod_cast hch.trans (Nat.pow_le_pow_right (by omega) (Nat.sub_le m 1))

/-- Sharp BMT composition bound for `Complex.exp ∘ g` when `1 ≤ m`. -/
theorem norm_iteratedDeriv_cexp_comp_le_bmt_of_pos {ω : ℝ → ℝ} (hω : IsBMTWeight ω)
    (hsub : IsSubadditiveOn ω) {g : ℝ → ℂ} {t A B lam : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hg : ContDiffAt ℝ m g t) (hA : 0 ≤ A) (hB : 0 ≤ B) (hlam : 0 < lam)
    (hbdd : ∀ j : ℕ, 1 ≤ j → j ≤ m →
      ‖iteratedDeriv j g t‖ ≤ A * B ^ j * Real.exp (lam⁻¹ * youngConjugate ω (j * lam))) :
    ‖iteratedDeriv m (Complex.exp ∘ g) t‖ ≤
      ‖Complex.exp (g t)‖ * Real.exp A * (2 * B) ^ m *
        Real.exp (lam⁻¹ * youngConjugate ω (m * lam)) := by
  rw [iteratedDeriv_cexp_comp hg, norm_mul]
  have hterm_le : ∀ k ∈ Finset.range (m + 1),
      ‖((k.factorial : ℂ)⁻¹) *
        ∑ a ∈ posCompositions m k,
          ((m.factorial : ℂ) / ∏ r, ((a r).factorial : ℂ)) *
            ∏ r, iteratedDeriv (a r) g t‖ ≤
      ((k.factorial : ℝ)⁻¹) * (2 : ℝ) ^ m *
        A ^ k * B ^ m * Real.exp (lam⁻¹ * youngConjugate ω (m * lam)) := fun k _ ↦ by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Nat.factorial_zero, Nat.cast_one, inv_one, posCompositions_zero_left hm,
        Finset.sum_empty, norm_zero, mul_zero, pow_zero, mul_one]
      positivity
    · have ha_le : ∀ a ∈ posCompositions m k,
          ‖((m.factorial : ℂ) / ∏ r, ((a r).factorial : ℂ)) *
            ∏ r, iteratedDeriv (a r) g t‖ ≤
          A ^ k * B ^ m * Real.exp (lam⁻¹ * youngConjugate ω (m * lam)) := fun a ha ↦ by
        rw [mem_posCompositions] at ha
        rw [norm_mul, norm_div, Complex.norm_natCast, norm_prod, norm_prod]
        have hden_eq : (∏ r : Fin k, ‖((a r).factorial : ℂ)‖) =
            ∏ r : Fin k, ((a r).factorial : ℝ) :=
          Finset.prod_congr rfl fun r _ ↦ Complex.norm_natCast _
        have hprod_le : (∏ r : Fin k, ‖iteratedDeriv (a r) g t‖) ≤
            ∏ r : Fin k,
              (A * B ^ (a r) * Real.exp (lam⁻¹ * youngConjugate ω ((a r : ℝ) * lam))) := by
          gcongr with r _
          refine hbdd (a r) (ha.1 r) ?_
          calc
            a r ≤ ∑ j, a j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
            _ = m := ha.2
        have hprod_split :
            (∏ r : Fin k,
              (A * B ^ (a r) * Real.exp (lam⁻¹ * youngConjugate ω ((a r : ℝ) * lam)))) =
            A ^ k * B ^ m * ∏ r : Fin k, Real.exp (lam⁻¹ * youngConjugate ω ((a r : ℝ) * lam)) := by
          simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
          rw [Finset.prod_pow_eq_pow_sum, ha.2]
        have hprod_exp := prod_exp_youngConjugate_le_of_isSubadditiveOn hω hsub hlam hk a
        rw [ha.2] at hprod_exp
        have hcombine :
            ((m.factorial : ℝ) / ∏ r : Fin k, ((a r).factorial : ℝ)) *
                (∏ r : Fin k, ‖iteratedDeriv (a r) g t‖) ≤
              ((m.factorial : ℝ) / ∏ r : Fin k, ((a r).factorial : ℝ)) *
                (A ^ k * B ^ m *
                  ((∏ r : Fin k, ((a r).factorial : ℝ)) / (m.factorial : ℝ) *
                    Real.exp (lam⁻¹ * youngConjugate ω (m * lam)))) :=
          mul_le_mul_of_nonneg_left (hprod_le.trans_eq hprod_split |>.trans
            (mul_le_mul_of_nonneg_left hprod_exp (by positivity))) (by positivity)
        have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have hden_ne : (∏ r : Fin k, ((a r).factorial : ℝ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun r _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [hden_eq]
        refine hcombine.trans_eq ?_
        field_simp [hm_ne, hden_ne]
      calc
        (k.factorial : ℝ)⁻¹ *
            ‖∑ a ∈ posCompositions m k,
              ((m.factorial : ℂ) / ∏ r, ((a r).factorial : ℂ)) *
                ∏ r, iteratedDeriv (a r) g t‖
            ≤ (k.factorial : ℝ)⁻¹ *
                ((posCompositions m k).card : ℝ) *
                  (A ^ k * B ^ m * Real.exp (lam⁻¹ * youngConjugate ω (m * lam))) := by
              rw [mul_assoc]
              refine mul_le_mul_of_nonneg_left
                ((norm_sum_le _ _).trans (Finset.sum_le_sum ha_le |>.trans_eq ?_)) (by positivity)
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (k.factorial : ℝ)⁻¹ * (2 : ℝ) ^ m *
              A ^ k * B ^ m * Real.exp (lam⁻¹ * youngConjugate ω (m * lam)) := by
            have hcard := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (card_posCompositions_le_two_pow (k := k) hm)
                (by positivity : 0 ≤ (k.factorial : ℝ)⁻¹))
              (by positivity : 0 ≤ A ^ k * B ^ m * Real.exp (lam⁻¹ * youngConjugate ω (m * lam)))
            simpa only [mul_assoc] using hcard
  have hsum_norm :
      ‖∑ k ∈ Finset.range (m + 1), ((k.factorial : ℂ)⁻¹) *
        ∑ a ∈ posCompositions m k,
          ((m.factorial : ℂ) / ∏ r, ((a r).factorial : ℂ)) *
            ∏ r, iteratedDeriv (a r) g t‖ ≤
      Real.exp A * (2 * B) ^ m * Real.exp (lam⁻¹ * youngConjugate ω (m * lam)) := by
    calc
      ‖∑ k ∈ Finset.range (m + 1), _‖
          ≤ ∑ k ∈ Finset.range (m + 1),
              ((k.factorial : ℝ)⁻¹) * (2 : ℝ) ^ m *
                A ^ k * B ^ m * Real.exp (lam⁻¹ * youngConjugate ω (m * lam)) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_le)
      _ = (∑ k ∈ Finset.range (m + 1), A ^ k / (k.factorial : ℝ)) *
            ((2 * B) ^ m * Real.exp (lam⁻¹ * youngConjugate ω (m * lam))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [div_eq_mul_inv, mul_pow]; ring
      _ ≤ Real.exp A * ((2 * B) ^ m * Real.exp (lam⁻¹ * youngConjugate ω (m * lam))) :=
          mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg hA (m + 1)) (by positivity)
      _ = Real.exp A * (2 * B) ^ m * Real.exp (lam⁻¹ * youngConjugate ω (m * lam)) := by ring
  calc
    ‖Complex.exp (g t)‖ * ‖∑ k ∈ Finset.range (m + 1), _‖
        ≤ ‖Complex.exp (g t)‖ *
            (Real.exp A * (2 * B) ^ m * Real.exp (lam⁻¹ * youngConjugate ω (m * lam))) :=
          mul_le_mul_of_nonneg_left hsum_norm (norm_nonneg _)
    _ = ‖Complex.exp (g t)‖ * Real.exp A * (2 * B) ^ m *
          Real.exp (lam⁻¹ * youngConjugate ω (m * lam)) := by ring

/-- BMT composition bound for `Complex.exp ∘ g` valid for all orders `m : ℕ` (including `m = 0`
without assuming `ω 1 = 0`). -/
theorem norm_iteratedDeriv_cexp_comp_le_bmt {ω : ℝ → ℝ} (hω : IsBMTWeight ω)
    (hsub : IsSubadditiveOn ω) {g : ℝ → ℂ} {t A B lam : ℝ} (m : ℕ)
    (hg : ContDiffAt ℝ m g t) (hA : 0 ≤ A) (hB : 0 ≤ B) (hlam : 0 < lam)
    (hbdd : ∀ j : ℕ, 1 ≤ j → j ≤ m →
      ‖iteratedDeriv j g t‖ ≤ A * B ^ j * Real.exp (lam⁻¹ * youngConjugate ω (j * lam))) :
    ‖iteratedDeriv m (Complex.exp ∘ g) t‖ ≤
      ‖Complex.exp (g t)‖ * Real.exp (A + lam⁻¹ * ω 1) * (2 * B) ^ m *
        Real.exp (lam⁻¹ * youngConjugate ω (m * lam)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [iteratedDeriv_zero, Function.comp_apply, Nat.cast_zero, zero_mul,
      youngConjugate_zero hω, pow_zero, mul_one]
    have hcancel : Real.exp (A + lam⁻¹ * ω 1) * Real.exp (lam⁻¹ * -ω 1) = Real.exp A := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      ‖Complex.exp (g t)‖ = ‖Complex.exp (g t)‖ * 1 := (mul_one _).symm
      _ ≤ ‖Complex.exp (g t)‖ * Real.exp A :=
        mul_le_mul_of_nonneg_left (Real.one_le_exp hA) (norm_nonneg _)
      _ = ‖Complex.exp (g t)‖ * Real.exp (A + lam⁻¹ * ω 1) * Real.exp (lam⁻¹ * -ω 1) := by
        rw [mul_assoc, hcancel]
  · have hpos := norm_iteratedDeriv_cexp_comp_le_bmt_of_pos hω hsub hm hg hA hB hlam hbdd
    have hexp_le : Real.exp A ≤ Real.exp (A + lam⁻¹ * ω 1) :=
      Real.exp_le_exp.mpr (le_add_of_nonneg_right (mul_nonneg (inv_pos.mpr hlam).le
        (hω.nonneg zero_le_one)))
    have hnn : 0 ≤ (2 * B) ^ m * Real.exp (lam⁻¹ * youngConjugate ω (m * lam)) := by positivity
    calc
      ‖iteratedDeriv m (Complex.exp ∘ g) t‖
          ≤ ‖Complex.exp (g t)‖ * Real.exp A * (2 * B) ^ m *
              Real.exp (lam⁻¹ * youngConjugate ω (m * lam)) := hpos
      _ ≤ ‖Complex.exp (g t)‖ * Real.exp (A + lam⁻¹ * ω 1) * (2 * B) ^ m *
            Real.exp (lam⁻¹ * youngConjugate ω (m * lam)) := by
          rw [mul_assoc (‖Complex.exp (g t)‖ * Real.exp A),
            mul_assoc (‖Complex.exp (g t)‖ * Real.exp (A + lam⁻¹ * ω 1))]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)) hnn

/-- Scale-absorbed BMT composition bound for `Complex.exp ∘ g` when `g` satisfies BMT bounds
at `t` for all orders `j ≥ 1`. -/
theorem exists_norm_iteratedDeriv_cexp_comp_le_bmt {ω : ℝ → ℝ} (hω : IsBMTWeight ω)
    (hsub : IsSubadditiveOn ω) {g : ℝ → ℂ} {t A B lam : ℝ}
    (hg : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g t) (hA : 0 ≤ A) (hB : 0 ≤ B) (hlam : 0 < lam)
    (hbdd : ∀ j : ℕ, 1 ≤ j →
      ‖iteratedDeriv j g t‖ ≤ A * B ^ j * Real.exp (lam⁻¹ * youngConjugate ω (j * lam))) :
    ∃ C > (0 : ℝ), ∃ lam' > lam, ∀ m : ℕ,
      ‖iteratedDeriv m (Complex.exp ∘ g) t‖ ≤
        ‖Complex.exp (g t)‖ * C * Real.exp (lam'⁻¹ * youngConjugate ω (m * lam')) := by
  let B₁ : ℝ := max B 1
  have hB₁ : 0 < B₁ := zero_lt_one.trans_le (le_max_right B 1)
  rcases exists_const_mul_exp_youngConjugate_le hω (by positivity : 0 < 2 * B₁) hlam with
    ⟨C₀, hC₀, lam', hlam', hscale⟩
  refine ⟨Real.exp (A + lam⁻¹ * ω 1) * C₀, mul_pos (Real.exp_pos _) hC₀, lam', hlam', fun m ↦ ?_⟩
  have hbdd₁ : ∀ j : ℕ, 1 ≤ j → j ≤ m →
      ‖iteratedDeriv j g t‖ ≤ A * B₁ ^ j * Real.exp (lam⁻¹ * youngConjugate ω (j * lam)) :=
    fun j hj _ ↦ (hbdd j hj).trans (by gcongr; exact le_max_left B 1)
  have hcomp := norm_iteratedDeriv_cexp_comp_le_bmt hω hsub m (hg.of_le (by simp))
    hA hB₁.le hlam hbdd₁
  refine hcomp.trans ?_
  rw [mul_assoc (‖Complex.exp (g t)‖ * Real.exp (A + lam⁻¹ * ω 1))]
  exact (mul_le_mul_of_nonneg_left (hscale m) (by positivity)).trans_eq (by ring)

/-! ### Canonical Gevrey and analytic BMT weight witnesses -/

/-- Canonical Gevrey BMT weight `ω_s(t) = (max t 0) ^ (1 / s)` for `s > 1`. -/
noncomputable def gevreyBMTWeight (s : ℝ) : ℝ → ℝ :=
  fun t ↦ (max t 0) ^ (1 / s)

theorem gevreyBMTWeight_def (s : ℝ) : gevreyBMTWeight s = fun t ↦ (max t 0) ^ (1 / s) :=
  rfl

@[simp, grind =]
theorem gevreyBMTWeight_apply (s t : ℝ) : gevreyBMTWeight s t = (max t 0) ^ (1 / s) :=
  rfl

/-- Canonical analytic BMT weight `ω(t) = max t 0`. -/
def analyticBMTWeight : ℝ → ℝ :=
  fun t ↦ max t 0

theorem analyticBMTWeight_def : analyticBMTWeight = fun t ↦ max t 0 :=
  rfl

@[simp, grind =]
theorem analyticBMTWeight_apply (t : ℝ) : analyticBMTWeight t = max t 0 :=
  rfl

/-- For `1 < s`, `gevreyBMTWeight s` is a BMT weight. -/
theorem isBMTWeight_gevreyBMTWeight {s : ℝ} (hs : 1 < s) :
    IsBMTWeight (gevreyBMTWeight s) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hα0 : 0 < 1 / s := div_pos zero_lt_one hs0
  have hα1 : 1 / s < 1 := (div_lt_one hs0).mpr hs
  rw [isBMTWeight_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hα0.le).continuousOn
  · intro x _ y _ hxy
    exact Real.rpow_le_rpow (le_max_right _ _) (max_le_max_right 0 hxy) hα0.le
  · intro t _; exact Real.rpow_nonneg (le_max_right _ _) _
  · refine ⟨(2 : ℝ) ^ (1 / s), Real.rpow_nonneg (by norm_num) _, fun t ht ↦ ?_⟩
    have h2t : 0 ≤ 2 * t := by linarith
    simp only [gevreyBMTWeight_apply, max_eq_left h2t, max_eq_left ht]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ht]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (Real.rpow_nonneg (by norm_num) _)
  · refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    simp only [gevreyBMTWeight_apply, id_eq, max_eq_left ht0, one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg ht0 _), Real.norm_of_nonneg ht0]
    exact (Real.rpow_le_rpow_of_exponent_le ht hα1.le).trans_eq (Real.rpow_one t)
  · refine (isLittleO_log_rpow_atTop hα0).congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp [max_eq_left ht]
  · have heq :
        (fun t : ℝ ↦ gevreyBMTWeight s (Real.exp t)) = fun t : ℝ ↦ Real.exp ((1 / s) * t) := by
      ext t
      simp only [gevreyBMTWeight_apply, max_eq_left (Real.exp_pos t).le,
        Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp]
      ring_nf
    rw [heq]
    have hdiff : Differentiable ℝ (fun t : ℝ ↦ Real.exp ((1 / s) * t)) := fun _ ↦
      (differentiableAt_id.const_mul (1 / s)).exp
    have hmono : Monotone (deriv fun t : ℝ ↦ Real.exp ((1 / s) * t)) := fun t₁ t₂ h ↦ by
      have hd : ∀ t : ℝ, deriv (fun u : ℝ ↦ Real.exp ((1 / s) * u)) t =
          (1 / s) * Real.exp ((1 / s) * t) := fun t ↦ by
        have h1 := ((hasDerivAt_id' t).const_mul (1 / s)).exp
        rw [h1.deriv]
        simp [mul_comm]
      rw [hd t₁, hd t₂]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left h hα0.le)) hα0.le
    exact (hmono.convexOn_univ_of_deriv hdiff).subset (Set.subset_univ _) (convex_Ici 0)

/-- For `1 < s`, `gevreyBMTWeight s` is subadditive on `[0, ∞)`. -/
theorem isSubadditiveOn_gevreyBMTWeight {s : ℝ} (hs : 1 < s) :
    IsSubadditiveOn (gevreyBMTWeight s) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  intro u hu v hv
  simp only [gevreyBMTWeight_apply, max_eq_left (add_nonneg hu hv), max_eq_left hu, max_eq_left hv]
  exact Real.rpow_add_le_add_rpow hu hv (div_pos zero_lt_one hs0).le ((div_lt_one hs0).mpr hs).le

/-- For `1 < s`, `gevreyBMTWeight s` is not quasianalytic. -/
theorem not_isQuasianalyticBMTWeight_gevreyBMTWeight {s : ℝ} (hs : 1 < s) :
    ¬ IsQuasianalyticBMTWeight (gevreyBMTWeight s) := by
  rw [not_isQuasianalyticBMTWeight_iff, integrableOn_Ici_iff_integrableOn_Ioi]
  have hα1 : 1 / s < 1 := (div_lt_one (zero_lt_one.trans hs)).mpr hs
  refine ((integrableOn_Ioi_rpow_iff (s := 1 / s - 2) zero_lt_one).mpr
    (by linarith)).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  have ht0 : 0 < t := zero_lt_one.trans ht
  simp only [gevreyBMTWeight_apply, max_eq_left ht0.le]
  rw [Real.rpow_sub ht0, Real.rpow_two]

/-- `analyticBMTWeight` is a BMT weight. -/
theorem isBMTWeight_analyticBMTWeight : IsBMTWeight analyticBMTWeight := by
  rw [isBMTWeight_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_id.max continuous_const).continuousOn
  · intro x _ y _ hxy; exact max_le_max_right 0 hxy
  · intro t _; exact le_max_right t 0
  · refine ⟨2, by norm_num, fun t ht ↦ ?_⟩
    have h2t : 0 ≤ 2 * t := by linarith
    simp only [analyticBMTWeight_apply, max_eq_left h2t, max_eq_left ht]
    linarith
  · refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp [analyticBMTWeight_apply, max_eq_left ht]
  · refine Real.isLittleO_log_id_atTop.congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp [analyticBMTWeight_apply, max_eq_left ht]
  · refine (convexOn_exp.subset (Set.subset_univ _) (convex_Ici 0)).congr fun t _ ↦ ?_
    simp [analyticBMTWeight_apply, max_eq_left (Real.exp_pos t).le]

/-- `analyticBMTWeight` is subadditive on `[0, ∞)`. -/
theorem isSubadditiveOn_analyticBMTWeight : IsSubadditiveOn analyticBMTWeight := by
  intro s hs t ht
  simp [analyticBMTWeight_apply, max_eq_left (add_nonneg hs ht), max_eq_left hs, max_eq_left ht]

/-- `analyticBMTWeight` is quasianalytic. -/
theorem isQuasianalyticBMTWeight_analyticBMTWeight :
    IsQuasianalyticBMTWeight analyticBMTWeight := by
  rw [isQuasianalyticBMTWeight_iff, integrableOn_Ici_iff_integrableOn_Ioi]
  intro h
  refine not_integrableOn_Ioi_inv (h.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi)
  have ht0 : 0 < t := zero_lt_one.trans ht
  simp only [analyticBMTWeight_apply, max_eq_left ht0.le, sq]
  field_simp [ht0.ne']

end

end Ultradifferentiable
