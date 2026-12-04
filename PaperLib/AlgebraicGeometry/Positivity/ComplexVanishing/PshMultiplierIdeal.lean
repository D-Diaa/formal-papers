/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import
  PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.MaximumPrinciple
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Plurisubharmonic Multiplier Ideals, Skoda Lelong Criteria, and Non-Klt Divisors

Singular plurisubharmonic weights with analytic singularities, the multiplier ideal sheaf
`PshMultiplierIdeal` ($\mathcal{I}(\varphi)$), ideal subsheaf closure, weight monotonicity,
triviality on locally bounded weights, Hadamard's radial upper bound, Skoda Lelong-number
containment criteria, and the non-klt divisor component criterion (Nadel 1990; Demailly 1993).
-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal

namespace PaperLib.AlgebraicGeometry.Positivity.ComplexVanishing

/-! ### 1. Extended-Real Weights, Normalized Lelong Numbers, and `PshMultiplierIdeal` -/

section ExtendedWeightsAndLelong

/-- Extended-real exponential weight `e^{-a} ∈ [0, ∞]`: `⊥ ↦ ⊤`, `⊤ ↦ 0`, `r ↦ exp (-r)`. -/
@[expose] def erealExpNeg (a : EReal) : ℝ≥0∞ :=
  if a = ⊥ then ⊤ else if a = ⊤ then 0 else ENNReal.ofReal (Real.exp (-a.toReal))

/-- Value of `erealExpNeg` on finite real weights: `e^{-(r : EReal)} = ofReal (exp (-r))`. -/
@[simp] theorem erealExpNeg_coe (r : ℝ) :
    erealExpNeg (r : EReal) = ENNReal.ofReal (Real.exp (-r)) := by
  simp [erealExpNeg, EReal.coe_ne_bot, EReal.coe_ne_top]

/-- Value of `erealExpNeg` at `⊥`: `e^{-⊥} = ∞`. -/
@[simp] theorem erealExpNeg_bot : erealExpNeg ⊥ = ⊤ := by simp [erealExpNeg]

private lemma measurable_erealExpNeg : Measurable erealExpNeg := by
  unfold erealExpNeg
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp measurable_ereal_toReal.neg)))

/-- `erealExpNeg` is antitone on `EReal`: `a ≤ b → e^{-b} ≤ e^{-a}`. -/
@[gcongr] theorem erealExpNeg_anti {a b : EReal} (h : a ≤ b) : erealExpNeg b ≤ erealExpNeg a := by
  induction a with
  | bot => simp [erealExpNeg]
  | top => rw [top_le_iff.mp h]
  | coe r =>
    induction b with
    | bot => exact absurd h (not_le_of_gt (EReal.bot_lt_coe r))
    | top => simp [erealExpNeg]
    | coe s =>
      rw [erealExpNeg_coe, erealExpNeg_coe]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg (EReal.coe_le_coe_iff.1 h)))

/-- Additive real constant shift law `e^{-(a + c)} = e^{-c} · e^{-a}`. -/
theorem erealExpNeg_add_coe (a : EReal) (c : ℝ) :
    erealExpNeg (a + (c : EReal)) = ENNReal.ofReal (Real.exp (-c)) * erealExpNeg a := by
  induction a with
  | bot =>
    rw [EReal.bot_add _, show erealExpNeg ⊥ = ⊤ by simp [erealExpNeg],
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos (-c))).ne']
  | top => rw [EReal.top_add_coe, show erealExpNeg ⊤ = 0 by simp [erealExpNeg], mul_zero]
  | coe r =>
    rw [← EReal.coe_add, erealExpNeg_coe, erealExpNeg_coe,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring

private lemma eventually_two_mul_log_norm_sub_neg {V : Type*} [NormedAddCommGroup V] (z₀ : V) :
    ∀ᶠ z in 𝓝[≠] z₀, 2 * Real.log ‖z - z₀‖ < 0 := by
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds z₀ zero_lt_one), self_mem_nhdsWithin]
    with z hz hne
  linarith [Real.log_neg (norm_pos_iff.2 (sub_ne_zero.2 hne))
    (by simpa [mem_ball, dist_eq_norm] using hz)]

/-- Normalized Lelong number `ν(φ, z₀) := liminf_{z → z₀, z ≠ z₀} φ(z) / (2 log ‖z - z₀‖)`. -/
@[expose] def pshLelongNumber {V : Type*} [NormedAddCommGroup V] (φ : V → EReal) (z₀ : V) : EReal :=
  Filter.liminf (fun z ↦ φ z / ((2 * Real.log ‖z - z₀‖ : ℝ) : EReal)) (𝓝[≠] z₀)

/-- Manifold Lelong number `ν_M(φ, x)` computed in `extChartAt 𝓘(ℂ, Fin n → ℂ) x`. -/
@[expose] def manifoldLelongNumber {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M] (φ : M → EReal) (x : M) : EReal :=
  pshLelongNumber (φ ∘ (extChartAt 𝓘(ℂ, Fin n → ℂ) x).symm) (extChartAt 𝓘(ℂ, Fin n → ℂ) x x)

/-- Computing `manifoldLelongNumber φ x` from a punctured-neighborhood limit in `extChartAt`. -/
theorem manifoldLelongNumber_eq_of_tendsto {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M] {φ : M → EReal} {x : M} {z₀ : Fin n → ℂ} {L : EReal}
    (hz : extChartAt 𝓘(ℂ, Fin n → ℂ) x x = z₀) [(𝓝[≠] z₀).NeBot]
    (h : Tendsto (fun w ↦ (φ ∘ (extChartAt 𝓘(ℂ, Fin n → ℂ) x).symm) w /
      ((2 * Real.log ‖w - z₀‖ : ℝ) : EReal)) (𝓝[≠] z₀) (𝓝 L)) :
    manifoldLelongNumber (n := n) φ x = L := by
  rw [manifoldLelongNumber, hz, pshLelongNumber]; exact h.liminf_eq

/-- Antitonicity of `pshLelongNumber` under eventual pointwise inequalities on `𝓝[≠] z₀`. -/
theorem pshLelongNumber_anti_of_eventually_le {V : Type*} [NormedAddCommGroup V]
    {φ₁ φ₂ : V → EReal} {z₀ : V} (h : φ₁ ≤ᶠ[𝓝[≠] z₀] φ₂) :
    pshLelongNumber φ₂ z₀ ≤ pshLelongNumber φ₁ z₀ :=
  Filter.liminf_le_liminf (by
    filter_upwards [h, eventually_two_mul_log_norm_sub_neg z₀] with z hle hlog
    exact EReal.div_le_div_right_of_nonpos (EReal.coe_nonpos.2 hlog.le) hle)

private lemma nhdsWithin_ne_neBot {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [Nontrivial V] (z₀ : V) : (𝓝[≠] z₀).NeBot := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]; intro ε hε
  have ht : 0 < ε / (2 * ‖v‖) := div_pos hε (mul_pos two_pos (norm_pos_iff.2 hv))
  refine ⟨z₀ + ((ε / (2 * ‖v‖) : ℝ) : ℂ) • v, by simp [hε.ne', hv], ?_⟩
  rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg ht.le, show ε / (2 * ‖v‖) * ‖v‖ = ε / 2 by
      field_simp [(norm_pos_iff.2 hv).ne']]
  exact half_lt_self hε

/-- On any nontrivial complex normed space `V`, `ν(c log ‖z - z₀‖², z₀) = c`. -/
theorem pshLelongNumber_const_mul_log_normSq {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [Nontrivial V] (z₀ : V) (c : ℝ) :
    pshLelongNumber (fun z ↦ (c : EReal) * ENNReal.log (ENNReal.ofReal (‖z - z₀‖ ^ 2))) z₀ =
      (c : EReal) := by
  have hnb : (𝓝[≠] z₀).NeBot := nhdsWithin_ne_neBot z₀
  have hev : (fun z ↦ ((c : EReal) * ENNReal.log (ENNReal.ofReal (‖z - z₀‖ ^ 2))) /
      ((2 * Real.log ‖z - z₀‖ : ℝ) : EReal)) =ᶠ[𝓝[≠] z₀] fun _ ↦ (c : EReal) := by
    filter_upwards [eventually_two_mul_log_norm_sub_neg z₀, self_mem_nhdsWithin] with z hlog hne
    rw [ENNReal.log_ofReal_of_pos (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne))),
      Real.log_pow, show ((2 : ℕ) : ℝ) * Real.log ‖z - z₀‖ = 2 * Real.log ‖z - z₀‖ by norm_num,
      ← EReal.coe_mul, ← EReal.coe_div, mul_div_cancel_right₀ c hlog.ne]
  rw [pshLelongNumber, Filter.liminf_congr hev, Filter.liminf_const]

/-- Data-only carrier for a singular weight with analytic singularities (zero `Prop` fields). -/
structure AnalyticWeightCover (n : ℕ) (M : Type*) where
  /-- Underlying extended-real singular weight `φ : M → EReal`. -/
  weight : M → EReal
  /-- Nonnegative singularity exponent `c` multiplying the logarithmic sum-of-squares term. -/
  exponent : ℝ
  /-- Index type parametrizing the open cover of `M`. -/
  coverIndex : Type
  /-- Open covering sets `{U_i}` of the complex manifold `M`. -/
  cover : coverIndex → Set M
  /-- Local continuous real-valued background function `ψ_i` on chart `U_i`. -/
  smoothPart : coverIndex → M → ℝ
  /-- Number of local holomorphic generators on chart `U_i`. -/
  genCount : coverIndex → ℕ
  /-- Local holomorphic generators `f_{i, j} : M → ℂ` on chart `U_i`. -/
  generators : (i : coverIndex) → Fin (genCount i) → M → ℂ

/-- Predicate asserting `W : AnalyticWeightCover n M` represents a singular weight with analytic
singularities `φ = c log (∑ |f_{i, j}|²) + ψ_i` (`c ≥ 0`) on a complex `n`-manifold `M`. -/
@[expose] def HasAnalyticSingularities {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M] (W : AnalyticWeightCover n M) : Prop :=
  0 ≤ W.exponent ∧ (∀ x : M, ∃ i : W.coverIndex, x ∈ W.cover i) ∧
  (∀ i : W.coverIndex, IsOpen (W.cover i)) ∧
  (∀ i : W.coverIndex, ContinuousOn (W.smoothPart i) (W.cover i)) ∧
  (∀ (i : W.coverIndex) (j : Fin (W.genCount i)),
    MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) (W.generators i j) (W.cover i)) ∧
  (∀ (i : W.coverIndex) (x : M), x ∈ W.cover i → W.weight x = (W.exponent : EReal) *
    ENNReal.log (ENNReal.ofReal (∑ j : Fin (W.genCount i), ‖W.generators i j x‖ ^ 2)) +
    (W.smoothPart i x : EReal))

/-- Local two-sided boundedness of an extended-real weight `φ : M → EReal`. -/
@[expose] def IsLocallyBoundedWeight {M : Type*} [TopologicalSpace M] (φ : M → EReal) : Prop :=
  ∀ x : M, ∃ U ∈ 𝓝 x, ∃ C : ℝ, ∀ y ∈ U, (-C : EReal) ≤ φ y ∧ φ y ≤ (C : EReal)

/-- Local weighted `L²` integrability `∫_{B(x, r)} ‖f z‖² e^{-φ(z)} dV < ∞` on `Fin n → ℂ`. -/
@[expose] def IsLocallyWeightedL2At {n : ℕ} (φ : (Fin n → ℂ) → EReal) (x : Fin n → ℂ)
    (f : (Fin n → ℂ) → ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧
    ∫⁻ z in Metric.ball x r, ENNReal.ofReal (‖f z‖ ^ 2) * erealExpNeg (φ z) ∂volume < ⊤

/-- Local weighted `L²` integrability at `x ∈ M` in `extChartAt 𝓘(ℂ, Fin n → ℂ) x`. -/
@[expose] def IsManifoldWeightedL2At {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M] (φ : M → EReal) (x : M) (f : M → ℂ) : Prop :=
  IsLocallyWeightedL2At (φ ∘ (extChartAt 𝓘(ℂ, Fin n → ℂ) x).symm)
    (extChartAt 𝓘(ℂ, Fin n → ℂ) x x) (f ∘ (extChartAt 𝓘(ℂ, Fin n → ℂ) x).symm)

/-- On the Euclidean model space `Fin n → ℂ`, manifold weighted `L²` coincides with local `L²`. -/
@[simp] theorem isManifoldWeightedL2At_model_iff {n : ℕ} (φ : (Fin n → ℂ) → EReal)
    (x : Fin n → ℂ) (f : (Fin n → ℂ) → ℂ) :
    IsManifoldWeightedL2At (n := n) φ x f ↔ IsLocallyWeightedL2At φ x f := by
  simp [IsManifoldWeightedL2At]

/-- Chart characterization of `IsManifoldWeightedL2At` at a chart basepoint `z₀`. -/
theorem isManifoldWeightedL2At_of_chart_eq {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M] {φ : M → EReal} {x : M} {f : M → ℂ} {z₀ : Fin n → ℂ}
    (hz : extChartAt 𝓘(ℂ, Fin n → ℂ) x x = z₀) :
    IsManifoldWeightedL2At (n := n) φ x f ↔
      IsLocallyWeightedL2At (φ ∘ (extChartAt 𝓘(ℂ, Fin n → ℂ) x).symm) z₀
        (f ∘ (extChartAt 𝓘(ℂ, Fin n → ℂ) x).symm) := by
  rw [IsManifoldWeightedL2At, hz]

/-- Data-only carrier for a multiplier ideal sheaf `ℐ(φ)` on `M` (zero `Prop` fields). -/
structure PshMultiplierIdeal (M : Type*) where
  /-- Sections of `ℐ(φ)` over a subset `U ⊆ M`. -/
  sections : Set M → Set (M → ℂ)
  /-- Stalk germs of `ℐ(φ)` at a point `x ∈ M`. -/
  stalk : M → Set (M → ℂ)
  /-- Cosupport (non-klt locus) `V(ℐ(φ)) ⊆ M` where `1 ∉ ℐ(φ)_x`. -/
  cosupport : Set M

/-- The **plurisubharmonic multiplier ideal sheaf** `ℐ(φ)` on a complex `n`-manifold `M`. -/
@[expose] def pshMultiplierIdeal {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M] (φ : M → EReal) : PshMultiplierIdeal M where
  sections U := {f | MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) f U ∧
    ∀ x ∈ U, IsManifoldWeightedL2At (n := n) φ x f}
  stalk x := {f | (∃ U, IsOpen U ∧ x ∈ U ∧ MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) f U) ∧
    IsManifoldWeightedL2At (n := n) φ x f}
  cosupport := {x | ¬ IsManifoldWeightedL2At (n := n) φ x (fun _ ↦ 1)}

private lemma isLocallyWeightedL2At_add {n : ℕ} {φ : (Fin n → ℂ) → EReal} {x : Fin n → ℂ}
    {f g : (Fin n → ℂ) → ℂ} (hφm : Measurable φ) (hfc : ∃ r₀ > 0, ContinuousOn f (ball x r₀))
    (hf : IsLocallyWeightedL2At φ x f) (hg : IsLocallyWeightedL2At φ x g) :
    IsLocallyWeightedL2At φ x (fun z ↦ f z + g z) := by
  obtain ⟨r₀, hr₀, hfc₀⟩ := hfc; obtain ⟨r₁, hr₁, hI₁⟩ := hf; obtain ⟨r₂, hr₂, hI₂⟩ := hg
  refine ⟨min r₀ (min r₁ r₂), lt_min hr₀ (lt_min hr₁ hr₂), ?_⟩
  have hle (z : Fin n → ℂ) : ENNReal.ofReal (‖f z + g z‖ ^ 2) * erealExpNeg (φ z) ≤
      2 * (ENNReal.ofReal (‖f z‖ ^ 2) * erealExpNeg (φ z)) +
        2 * (ENNReal.ofReal (‖g z‖ ^ 2) * erealExpNeg (φ z)) := by
    have hsq : ‖f z + g z‖ ^ 2 ≤ 2 * ‖f z‖ ^ 2 + 2 * ‖g z‖ ^ 2 := by
      nlinarith [norm_add_le (f z) (g z), sq_nonneg (‖f z‖ - ‖g z‖), norm_nonneg (f z + g z),
        norm_nonneg (f z), norm_nonneg (g z)]
    calc _ ≤ ENNReal.ofReal (2 * ‖f z‖ ^ 2 + 2 * ‖g z‖ ^ 2) * erealExpNeg (φ z) := by gcongr
      _ = _ := by rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_ofNat, add_mul, mul_assoc, mul_assoc]
  have hfm : AEMeasurable (fun z ↦ (2 : ℝ≥0∞) * (ENNReal.ofReal (‖f z‖ ^ 2) * erealExpNeg (φ z)))
      (volume.restrict (ball x (min r₀ (min r₁ r₂)))) :=
    (((ENNReal.continuous_ofReal.comp_continuousOn ((hfc₀.mono
      (ball_subset_ball (min_le_left _ _))).norm.pow 2)).aemeasurable measurableSet_ball).mul
      (measurable_erealExpNeg.comp hφm).aemeasurable).const_mul 2
  refine (lintegral_mono hle).trans_lt ?_
  rw [lintegral_add_left' hfm, lintegral_const_mul' _ _ (by simp),
    lintegral_const_mul' _ _ (by simp)]
  exact ENNReal.add_lt_top.2
    ⟨ENNReal.mul_lt_top (by simp) ((lintegral_mono_set
      (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)))).trans_lt hI₁),
     ENNReal.mul_lt_top (by simp) ((lintegral_mono_set
      (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)))).trans_lt hI₂)⟩

private lemma isLocallyWeightedL2At_mul_continuousAt {n : ℕ} {φ : (Fin n → ℂ) → EReal}
    {x : Fin n → ℂ} {g f : (Fin n → ℂ) → ℂ} (hg : ContinuousAt g x)
    (hf : IsLocallyWeightedL2At φ x f) : IsLocallyWeightedL2At φ x (fun z ↦ g z * f z) := by
  obtain ⟨r₁, hr₁, hI₁⟩ := hf; obtain ⟨r₂, hr₂, hgb⟩ := Metric.continuousAt_iff.1 hg 1 zero_lt_one
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  let C : ℝ := ‖g x‖ + 1
  have hle : ∀ z ∈ ball x (min r₁ r₂), ENNReal.ofReal (‖g z * f z‖ ^ 2) * erealExpNeg (φ z) ≤
      ENNReal.ofReal (C ^ 2) * (ENNReal.ofReal (‖f z‖ ^ 2) * erealExpNeg (φ z)) := fun z hz ↦ by
    have hdz := hgb ((mem_ball.1 hz).trans_le (min_le_right _ _)); rw [dist_eq_norm] at hdz
    have hsq : ‖g z * f z‖ ^ 2 ≤ C ^ 2 * ‖f z‖ ^ 2 := by
      rw [norm_mul, mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
        (by linarith [norm_sub_norm_le (g z) (g x)]) 2) (sq_nonneg _)
    calc _ ≤ ENNReal.ofReal (C ^ 2 * ‖f z‖ ^ 2) * erealExpNeg (φ z) := by gcongr
      _ = _ := by rw [ENNReal.ofReal_mul (sq_nonneg C), mul_assoc]
  refine (setLIntegral_mono' measurableSet_ball hle).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((lintegral_mono_set (ball_subset_ball (min_le_left _ _))).trans_lt hI₁)

private lemma continuousOn_ball_comp_extChartAt_symm {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M] {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    {g : M → ℂ} (hg : MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) g U) :
    ∃ r > 0, ContinuousOn (g ∘ (extChartAt 𝓘(ℂ, Fin n → ℂ) x).symm)
      (ball (extChartAt 𝓘(ℂ, Fin n → ℂ) x x) r) := by
  have hpre := (continuousAt_extChartAt_symm (I := 𝓘(ℂ, Fin n → ℂ)) x).preimage_mem_nhds
    (((extChartAt 𝓘(ℂ, Fin n → ℂ) x).left_inv (mem_extChartAt_source x)).symm ▸ hU.mem_nhds hx)
  obtain ⟨r, hr, hbr⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem hpre (extChartAt_target_mem_nhds (I := 𝓘(ℂ, Fin n → ℂ)) x))
  exact ⟨r, hr, hg.continuousOn.comp ((continuousOn_extChartAt_symm (I := 𝓘(ℂ, Fin n → ℂ)) x).mono
    fun _ hz ↦ (hbr hz).2) fun _ hz ↦ (hbr hz).1⟩

/-- **Ideal subsheaf structure of `PshMultiplierIdeal`**: restriction, open gluing, and ideal
closure under `0`, addition (for chart-measurable weights), and holomorphic multiplication. -/
theorem pshMultiplierIdeal_ideal_sheaf_props {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M] (φ : M → EReal)
    (hφm : ∀ x : M, Measurable (φ ∘ (extChartAt 𝓘(ℂ, Fin n → ℂ) x).symm)) :
    (∀ {U V : Set M}, V ⊆ U →
      (pshMultiplierIdeal (n := n) φ).sections U ⊆ (pshMultiplierIdeal (n := n) φ).sections V) ∧
    (∀ {ι : Type*} {U : Set M} {V : ι → Set M}, (∀ i, IsOpen (V i)) → U ⊆ ⋃ i, V i →
      ∀ f : M → ℂ, (∀ i, f ∈ (pshMultiplierIdeal (n := n) φ).sections (U ∩ V i)) →
        f ∈ (pshMultiplierIdeal (n := n) φ).sections U) ∧
    (∀ U : Set M, IsOpen U →
      (fun _ ↦ (0 : ℂ)) ∈ (pshMultiplierIdeal (n := n) φ).sections U ∧
      (∀ f ∈ (pshMultiplierIdeal (n := n) φ).sections U,
        ∀ g ∈ (pshMultiplierIdeal (n := n) φ).sections U,
          (fun x ↦ f x + g x) ∈ (pshMultiplierIdeal (n := n) φ).sections U) ∧
      (∀ g : M → ℂ, MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) g U →
        ∀ f ∈ (pshMultiplierIdeal (n := n) φ).sections U,
          (fun x ↦ g x * f x) ∈ (pshMultiplierIdeal (n := n) φ).sections U)) ∧
    (∀ x : M,
      (fun _ ↦ (0 : ℂ)) ∈ (pshMultiplierIdeal (n := n) φ).stalk x ∧
      (∀ f ∈ (pshMultiplierIdeal (n := n) φ).stalk x,
        ∀ g ∈ (pshMultiplierIdeal (n := n) φ).stalk x,
          (fun y ↦ f y + g y) ∈ (pshMultiplierIdeal (n := n) φ).stalk x) ∧
      (∀ g : M → ℂ, (∃ U, IsOpen U ∧ x ∈ U ∧ MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) g U) →
        ∀ f ∈ (pshMultiplierIdeal (n := n) φ).stalk x,
          (fun y ↦ g y * f y) ∈ (pshMultiplierIdeal (n := n) φ).stalk x)) := by
  have hca (U : Set M) (hU : IsOpen U) (x : M) (hx : x ∈ U) (g : M → ℂ)
      (hg : MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) g U) :
      ContinuousAt (g ∘ (extChartAt 𝓘(ℂ, Fin n → ℂ) x).symm)
        (extChartAt 𝓘(ℂ, Fin n → ℂ) x x) := by
    obtain ⟨r, hr, hc⟩ := continuousOn_ball_comp_extChartAt_symm (n := n) hU hx hg
    exact hc.continuousAt (ball_mem_nhds _ hr)
  refine ⟨fun hVU f hf ↦ ⟨hf.1.mono hVU, fun x hx ↦ hf.2 x (hVU hx)⟩,
    fun hVo hUc f hfi ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩, fun U hU ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨i, hxi⟩ := mem_iUnion.1 (hUc hx)
    exact ((hfi i).1 x ⟨hx, hxi⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds ((hVo i).mem_nhds hxi)))
  · obtain ⟨i, hxi⟩ := mem_iUnion.1 (hUc hx); exact (hfi i).2 x ⟨hx, hxi⟩
  · exact ⟨⟨mdifferentiableOn_const, fun _ _ ↦ ⟨1, zero_lt_one, by simp⟩⟩,
      fun f hf g hg ↦ ⟨MDifferentiableOn.add hf.1 hg.1, fun x hx ↦ isLocallyWeightedL2At_add (hφm x)
        (continuousOn_ball_comp_extChartAt_symm (n := n) hU hx hf.1) (hf.2 x hx) (hg.2 x hx)⟩,
      fun g hg f hf ↦ ⟨MDifferentiableOn.mul hg hf.1, fun x hx ↦
        isLocallyWeightedL2At_mul_continuousAt (hca U hU x hx g hg) (hf.2 x hx)⟩⟩
  · exact ⟨⟨⟨univ, isOpen_univ, mem_univ x, mdifferentiableOn_const⟩, ⟨1, zero_lt_one, by simp⟩⟩,
      fun f ⟨⟨Uf, hUf, hxUf, hfm⟩, hfl⟩ g ⟨⟨Ug, hUg, hxUg, hgm⟩, hgl⟩ ↦
        ⟨⟨Uf ∩ Ug, hUf.inter hUg, ⟨hxUf, hxUg⟩,
            MDifferentiableOn.add (hfm.mono inter_subset_left) (hgm.mono inter_subset_right)⟩,
          isLocallyWeightedL2At_add (hφm x)
            (continuousOn_ball_comp_extChartAt_symm (n := n) hUf hxUf hfm) hfl hgl⟩,
      fun g ⟨Ug, hUg, hxUg, hgm⟩ f ⟨⟨Uf, hUf, hxUf, hfm⟩, hfl⟩ ↦
        ⟨⟨Ug ∩ Uf, hUg.inter hUf, ⟨hxUg, hxUf⟩,
            MDifferentiableOn.mul (hgm.mono inter_subset_left) (hfm.mono inter_subset_right)⟩,
          isLocallyWeightedL2At_mul_continuousAt (hca Ug hUg x hxUg g hgm) hfl⟩⟩

/-- **Monotonicity of `PshMultiplierIdeal` in the weight**: `φ₁ ≤ φ₂ + C` implies
`ℐ(φ₁) ⊆ ℐ(φ₂)` on open sets and stalks, and `V(ℐ(φ₂)) ⊆ V(ℐ(φ₁))`. -/
theorem pshMultiplierIdeal_mono_of_le_add {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M] {φ₁ φ₂ : M → EReal} {C : ℝ}
    (hle : ∀ x : M, φ₁ x ≤ φ₂ x + (C : EReal)) :
    (∀ U : Set M,
      (pshMultiplierIdeal (n := n) φ₁).sections U ⊆ (pshMultiplierIdeal (n := n) φ₂).sections U) ∧
    (∀ x : M,
      (pshMultiplierIdeal (n := n) φ₁).stalk x ⊆ (pshMultiplierIdeal (n := n) φ₂).stalk x) ∧
    (pshMultiplierIdeal (n := n) φ₂).cosupport ⊆ (pshMultiplierIdeal (n := n) φ₁).cosupport := by
  have hmono : ∀ (x : M) (f : M → ℂ),
      IsManifoldWeightedL2At (n := n) φ₁ x f → IsManifoldWeightedL2At (n := n) φ₂ x f := by
    intro x f ⟨r, hr, hI⟩; let e := (extChartAt 𝓘(ℂ, Fin n → ℂ) x).symm
    have hpt (z : Fin n → ℂ) : ENNReal.ofReal (‖(f ∘ e) z‖ ^ 2) * erealExpNeg ((φ₂ ∘ e) z) ≤
        ENNReal.ofReal (Real.exp C) *
          (ENNReal.ofReal (‖(f ∘ e) z‖ ^ 2) * erealExpNeg ((φ₁ ∘ e) z)) := by
      have h1 : ENNReal.ofReal (Real.exp (-C)) * erealExpNeg ((φ₂ ∘ e) z) ≤
          erealExpNeg ((φ₁ ∘ e) z) := by
        simpa only [comp_apply, erealExpNeg_add_coe] using erealExpNeg_anti (hle (e z))
      have hmul : erealExpNeg ((φ₂ ∘ e) z) ≤
          ENNReal.ofReal (Real.exp C) * erealExpNeg ((φ₁ ∘ e) z) :=
        calc erealExpNeg _ = (ENNReal.ofReal (Real.exp C) * ENNReal.ofReal (Real.exp (-C))) *
              erealExpNeg _ := by
              rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
                Real.exp_zero, ENNReal.ofReal_one, one_mul]
          _ = ENNReal.ofReal (Real.exp C) * (ENNReal.ofReal (Real.exp (-C)) * erealExpNeg _) :=
              mul_assoc _ _ _
          _ ≤ ENNReal.ofReal (Real.exp C) * erealExpNeg _ := by gcongr
      calc _ ≤ ENNReal.ofReal (‖(f ∘ e) z‖ ^ 2) *
            (ENNReal.ofReal (Real.exp C) * erealExpNeg ((φ₁ ∘ e) z)) := by gcongr
        _ = _ := by ring
    refine ⟨r, hr, (lintegral_mono hpt).trans_lt ?_⟩
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI
  exact ⟨fun U f hf ↦ ⟨hf.1, fun x hx ↦ hmono x f (hf.2 x hx)⟩,
    fun x f hf ↦ ⟨hf.1, hmono x f hf.2⟩, fun x hx h1 ↦ hx (hmono x _ h1)⟩

private lemma volume_ball_fin_complex {n : ℕ} (x : Fin n → ℂ) {r : ℝ} (hr : 0 < r) :
    (volume : Measure (Fin n → ℂ)) (ball x r) = ENNReal.ofReal (Real.pi ^ n * r ^ (2 * n)) := by
  rw [ball_pi x hr, show (volume : Measure (Fin n → ℂ)) = Measure.pi (fun _ ↦ volume) from rfl,
    Measure.pi_pi]
  simp only [Complex.volume_ball, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi, ← ENNReal.ofReal_pow hr.le,
    ← ENNReal.ofReal_mul (sq_nonneg r), ← ENNReal.ofReal_pow (by positivity), mul_pow, mul_comm,
    ← pow_mul]

/-- **Triviality of `PshMultiplierIdeal` on locally bounded weights**: `ℐ(φ)(U) = 𝒪_M(U)`,
`ℐ(φ)_x = 𝒪_{M, x}`, and `V(ℐ(φ)) = ∅`. -/
theorem pshMultiplierIdeal_eq_top_of_isLocallyBoundedWeight {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M] {φ : M → EReal}
    (hbdd : IsLocallyBoundedWeight φ) :
    (∀ U : Set M, IsOpen U → (pshMultiplierIdeal (n := n) φ).sections U =
      {f : M → ℂ | MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) f U}) ∧
    (∀ x : M, (pshMultiplierIdeal (n := n) φ).stalk x =
      {f : M → ℂ | ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
        MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) f U}) ∧
    (pshMultiplierIdeal (n := n) φ).cosupport = ∅ := by
  have h1 (x : M) : IsManifoldWeightedL2At (n := n) φ x (fun _ ↦ 1) := by
    obtain ⟨U, hUx, C, hC⟩ := hbdd x
    obtain ⟨r, hr, hbr⟩ := Metric.mem_nhds_iff.1
      ((continuousAt_extChartAt_symm (I := 𝓘(ℂ, Fin n → ℂ)) x).preimage_mem_nhds
        (((extChartAt 𝓘(ℂ, Fin n → ℂ) x).left_inv (mem_extChartAt_source x)).symm ▸ hUx))
    refine ⟨r, hr, (setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal (Real.exp C))
        measurableSet_ball fun z hz ↦ ?_).trans_lt ?_⟩
    · simp only [comp_apply, norm_one, one_pow, ENNReal.ofReal_one, one_mul]
      have ha := erealExpNeg_anti (hC _ (hbr hz)).1
      rwa [← EReal.coe_neg, erealExpNeg_coe, neg_neg] at ha
    · rw [setLIntegral_const, volume_ball_fin_complex _ hr]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hof (U : Set M) (hU : IsOpen U) (x : M) (hx : x ∈ U) (f : M → ℂ)
      (hf : MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) f U) :
      IsManifoldWeightedL2At (n := n) φ x f := by
    obtain ⟨r, hr, hc⟩ := continuousOn_ball_comp_extChartAt_symm (n := n) hU hx hf
    simpa only [IsManifoldWeightedL2At, Function.comp_def, mul_one] using
      isLocallyWeightedL2At_mul_continuousAt (hc.continuousAt (ball_mem_nhds _ hr)) (h1 x)
  exact ⟨fun U hU ↦ Set.ext fun f ↦ ⟨fun hf ↦ hf.1, fun hf ↦ ⟨hf, fun x hx ↦ hof U hU x hx f hf⟩⟩,
    fun x ↦ Set.ext fun f ↦
      ⟨fun hf ↦ hf.1, fun ⟨U, hU, hx, hf⟩ ↦ ⟨⟨U, hU, hx, hf⟩, hof U hU x hx f hf⟩⟩,
    Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ hx (h1 x)⟩

end ExtendedWeightsAndLelong

/-! ### 2. Hadamard Radial Upper Bound and Skoda Lelong-Number Criteria -/

section SkodaCriteria

private lemma ereal_le_mul_of_lt_div_of_neg {a : EReal} {b c : ℝ} (hb : b < 0)
    (h : (c : EReal) < a / (b : EReal)) : a ≤ ((c * b : ℝ) : EReal) := by
  induction a with
  | bot => exact bot_le
  | top =>
    have htop : (⊤ : EReal) / (b : EReal) = ⊥ := by
      rw [div_eq_mul_inv, ← EReal.coe_inv]
      exact EReal.top_mul_of_neg (EReal.coe_neg'.2 (inv_lt_zero.2 hb))
    rw [htop] at h; exact absurd h (not_lt_of_ge bot_le)
  | coe r =>
    rw [← EReal.coe_div, EReal.coe_lt_coe_iff, lt_div_iff_of_neg hb] at h
    exact EReal.coe_le_coe_iff.2 h.le

private lemma restrict_diff_singleton_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {x : α} (hx : μ {x} = 0) : μ.restrict (s \ {x}) = μ.restrict s :=
  Measure.restrict_congr_set (ae_eq_set.2 ⟨by simp, measure_mono_null
    (fun _ hy ↦ by simp only [Set.mem_sdiff, not_and, not_not] at hy; exact hy.2 hy.1) hx⟩)

private lemma coe_finset_sum_ereal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, (f i : EReal)) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]

private lemma erealExpNeg_le_of_log_normSq_sub {a : EReal} {t c C : ℝ} (ht : 0 < t)
    (h : (c : EReal) * ENNReal.log (ENNReal.ofReal (t ^ 2)) - (C : EReal) ≤ a) :
    erealExpNeg a ≤ ENNReal.ofReal (Real.exp C) * ENNReal.ofReal (t ^ (-2 * c)) := by
  rw [ENNReal.log_ofReal_of_pos (sq_pos_of_pos ht), Real.log_pow,
    show ((2 : ℕ) : ℝ) * Real.log t = 2 * Real.log t by norm_num, ← EReal.coe_mul,
    ← EReal.coe_sub] at h
  refine ((erealExpNeg_anti h).trans_eq (erealExpNeg_coe _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1; rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.rpow_def_of_pos ht]; congr 2; ring

private lemma isPlurisubharmonicOn_real_mul_log_norm {a b : ℝ} :
    Complex.IsPlurisubharmonicOn (fun ζ : ℂ ↦ ((a * Real.log ‖ζ‖ + b : ℝ) : EReal))
      ({(0 : ℂ)}ᶜ) := by
  have hpos : Complex.IsPlurisubharmonicOn (fun ζ : ℂ ↦ (Real.log ‖ζ‖ : EReal)) ({(0 : ℂ)}ᶜ) :=
    (Complex.isPlurisubharmonicOn_log_ofReal_norm isOpen_compl_singleton differentiableOn_id).congr
      fun ζ hζ ↦ ENNReal.log_ofReal_of_pos (norm_pos_iff.2 hζ)
  have hneg : Complex.IsPlurisubharmonicOn (fun ζ : ℂ ↦ (-Real.log ‖ζ‖ : EReal)) ({(0 : ℂ)}ᶜ) :=
    (Complex.isPlurisubharmonicOn_log_ofReal_norm isOpen_compl_singleton
      (differentiableOn_inv (𝕜 := ℂ))).congr fun ζ hζ ↦ by
      dsimp only; rw [norm_inv, ENNReal.log_ofReal_of_pos (inv_pos.2 (norm_pos_iff.2 hζ)),
        Real.log_inv, EReal.coe_neg]
  have hmul : Complex.IsPlurisubharmonicOn (fun ζ : ℂ ↦ ((a * Real.log ‖ζ‖ : ℝ) : EReal))
      ({(0 : ℂ)}ᶜ) := by
    rcases le_or_gt 0 a with ha | ha
    · exact (hpos.const_mul ha).congr fun _ _ ↦ (EReal.coe_mul a _).symm
    · exact (hneg.const_mul (by linarith : 0 ≤ -a)).congr fun _ _ ↦ by
        dsimp only; rw [← EReal.coe_neg, ← EReal.coe_mul]; congr 1; ring
  exact (hmul.add (Complex.isPlurisubharmonicOn_coe_const b _)).congr fun _ _ ↦
    (EReal.coe_add _ _).symm

/-- **Hadamard radial upper bound**: if `φ` is plurisubharmonic on `ball x₀ R` with
`ν ≤ pshLelongNumber φ x₀`, then for every `r₀ ∈ (0, R)` there exists `C : ℝ` with
`φ z ≤ 2 * ν * log ‖z - x₀‖ + C` for all `z ∈ ball x₀ r₀ \ {x₀}`. -/
theorem psh_upper_bound_of_lelongNumber {n : ℕ} {φ : (Fin n → ℂ) → EReal}
    {x₀ : Fin n → ℂ} {R r₀ ν : ℝ} (hr₀ : 0 < r₀) (hr₀R : r₀ < R)
    (hφ : Complex.IsPlurisubharmonicOn φ (Metric.ball x₀ R))
    (hν : (ν : EReal) ≤ pshLelongNumber φ x₀) :
    ∃ C : ℝ, ∀ z ∈ Metric.ball x₀ r₀ \ {x₀},
      φ z ≤ ((2 * ν * Real.log ‖z - x₀‖ + C : ℝ) : EReal) := by
  have hcb_sub : closedBall x₀ r₀ ⊆ ball x₀ R := closedBall_subset_ball hr₀R
  obtain ⟨z_max, hz_max_mem, hz_max⟩ := (hφ.upperSemicontinuousOn.mono hcb_sub).exists_isMaxOn
    (nonempty_closedBall.2 hr₀.le) (isCompact_closedBall x₀ r₀)
  let M : ℝ := (φ z_max).toReal
  have hM : ∀ z ∈ closedBall x₀ r₀, φ z ≤ (M : EReal) := fun z hz ↦ by
    have hle := isMaxOn_iff.1 hz_max z hz
    rcases eq_or_ne (φ z_max) ⊥ with hbot | hnbot
    · exact hle.trans (hbot.symm ▸ bot_le)
    · simpa only [M, EReal.coe_toReal (hφ.lt_top (hcb_sub hz_max_mem)).ne hnbot] using hle
  refine ⟨M - 2 * ν * Real.log r₀, fun z hz ↦ ?_⟩
  have hz_ball : ‖z - x₀‖ < r₀ := by simpa [mem_ball, dist_eq_norm] using hz.1
  have hz_pos : 0 < ‖z - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hz.2)
  let v : Fin n → ℂ := ((‖z - x₀‖ : ℂ)⁻¹) • (z - x₀)
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hz_pos.le,
      inv_mul_cancel₀ hz_pos.ne']
  have hv_apply : x₀ + (‖z - x₀‖ : ℂ) • v = z := by
    dsimp only [v]
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hz_pos.ne'), one_smul, add_sub_cancel]
  have hslice_psh : Complex.IsPlurisubharmonicOn (fun ζ : ℂ ↦ φ (x₀ + ζ • v)) (ball 0 R) := by
    refine ((hφ.comp_continuousLinearMap_add_const
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v) x₀).mono fun ζ hζ ↦ ?_).congr
      fun ζ _ ↦ by simp [add_comm]
    simpa [add_comm, mem_ball, dist_eq_norm, norm_smul, hv_norm] using hζ
  suffices hε_all : ∀ ε : ℝ, 0 < ε →
      φ z ≤ ((M + 2 * (ν - ε) * (Real.log ‖z - x₀‖ - Real.log r₀) : ℝ) : EReal) by
    have hc : Continuous (fun ε : ℝ ↦
        ((M + 2 * (ν - ε) * (Real.log ‖z - x₀‖ - Real.log r₀) : ℝ) : EReal)) :=
      (EReal.continuous_coe_iff.2 continuous_id).comp (by fun_prop)
    have hlim : Tendsto (fun ε : ℝ ↦ ((M + 2 * (ν - ε) * (Real.log ‖z - x₀‖ - Real.log r₀) : ℝ) :
        EReal)) (𝓝[>] 0)
        (𝓝 ((2 * ν * Real.log ‖z - x₀‖ + (M - 2 * ν * Real.log r₀) : ℝ) : EReal)) := by
      convert hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2; congr 1; ring
    exact ge_of_tendsto hlim (eventually_of_mem self_mem_nhdsWithin hε_all)
  intro ε hε
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (by
    filter_upwards [Filter.eventually_lt_of_lt_liminf
      (lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (sub_lt_self ν hε)) hν),
      eventually_two_mul_log_norm_sub_neg x₀] with w hw hlog
    exact ereal_le_mul_of_lt_div_of_neg hlog hw))
  let F : ℝ → ℝ := fun ρ ↦
    M + ((2 * (ν - ε) * Real.log ρ - M) / (Real.log ρ - Real.log r₀)) *
      (Real.log ‖z - x₀‖ - Real.log r₀)
  have hev_F : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), φ z ≤ (F ρ : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ (lt_min hz_pos hr₀))] with ρ hρ
    have hρδ : ρ < δ := hρ.2.trans_le (min_le_left _ _)
    have hρz : ρ < ‖z - x₀‖ := hρ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hρr₀ : ρ < r₀ := hρ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    let a : ℝ := (2 * (ν - ε) * Real.log ρ - M) / (Real.log ρ - Real.log r₀)
    let b : ℝ := M - a * Real.log r₀
    let K : Set ℂ := closedBall 0 r₀ \ ball 0 ρ
    have hz_mem_K : (‖z - x₀‖ : ℂ) ∈ K :=
      ⟨by simpa [mem_closedBall_zero_iff, abs_of_pos hz_pos] using hz_ball.le,
       by simpa [mem_ball_zero_iff, abs_of_pos hz_pos, not_lt] using hρz.le⟩
    have hK_sub : K ⊆ ball 0 R \ {0} := fun ζ hζ ↦
      ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hζ.1).trans_lt hr₀R), fun h0 ↦ by
        have : ρ ≤ ‖ζ‖ := by simpa [mem_ball_zero_iff, not_lt] using hζ.2
        rw [h0, norm_zero] at this; linarith [hρ.1]⟩
    let u : ℂ → EReal := fun ζ ↦ φ (x₀ + ζ • v) + (((-a) * Real.log ‖ζ‖ + (-b) : ℝ) : EReal)
    have hu_open : Complex.IsPlurisubharmonicOn u (ball 0 R \ {0}) :=
      (hslice_psh.mono Set.sdiff_subset).add
        (isPlurisubharmonicOn_real_mul_log_norm.mono fun _ hζ ↦ hζ.2)
    obtain ⟨ζ₀, hζ₀_fr, hζ₀_max⟩ :=
      (hu_open.mono (interior_subset.trans hK_sub)).exists_mem_frontier_forall_le
        ((isCompact_closedBall 0 r₀).diff isOpen_ball) ⟨_, hz_mem_K⟩
        (hu_open.upperSemicontinuousOn.mono hK_sub)
    have hfr_sub : frontier K ⊆ sphere (0 : ℂ) r₀ ∪ sphere (0 : ℂ) ρ := by
      refine (frontier_inter_subset (closedBall (0 : ℂ) r₀) (ball (0 : ℂ) ρ)ᶜ).trans ?_
      rw [frontier_compl]
      exact union_subset_union (inter_subset_left.trans frontier_closedBall_subset_sphere)
        (inter_subset_right.trans frontier_ball_subset_sphere)
    have hlog_ne : Real.log ρ - Real.log r₀ ≠ 0 := (sub_neg.2 (Real.log_lt_log hρ.1 hρr₀)).ne
    have hζ₀_le : u ζ₀ ≤ 0 := by
      rcases hfr_sub hζ₀_fr with hsp | hsp
      · have hnorm : ‖ζ₀‖ = r₀ := by simpa [mem_sphere_zero_iff_norm] using hsp
        have hval : (-a) * Real.log ‖ζ₀‖ + (-b) = -M := by rw [hnorm]; dsimp only [b]; ring
        calc u ζ₀ = φ (x₀ + ζ₀ • v) + ((-M : ℝ) : EReal) := by simp only [u, hval]
          _ ≤ (M : EReal) + ((-M : ℝ) : EReal) := by
              gcongr; exact hM _ (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left,
                norm_smul, hv_norm, mul_one, hnorm])
          _ = 0 := by rw [← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
      · have hnorm : ‖ζ₀‖ = ρ := by simpa [mem_sphere_zero_iff_norm] using hsp
        have hval : (-a) * Real.log ‖ζ₀‖ + (-b) = -(2 * (ν - ε) * Real.log ρ) := by
          rw [hnorm]; dsimp only [b, a]; field_simp [hlog_ne]; ring
        calc u ζ₀ = φ (x₀ + ζ₀ • v) + ((-(2 * (ν - ε) * Real.log ρ) : ℝ) : EReal) := by
              simp only [u, hval]
          _ ≤ ((2 * (ν - ε) * Real.log ρ : ℝ) : EReal) +
                ((-(2 * (ν - ε) * Real.log ρ) : ℝ) : EReal) := by
              gcongr
              have h1 := hδ_ball (y := x₀ + ζ₀ • v)
                (by rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hv_norm, mul_one, hnorm]
                    exact hρδ)
                (fun h0 ↦ hρ.1.ne' <| by
                  simpa [norm_smul, hv_norm, hnorm] using congrArg (fun w ↦ ‖w - x₀‖) h0)
              refine h1.trans_eq ?_
              rw [add_sub_cancel_left, norm_smul, hv_norm, mul_one, hnorm]; congr 1; ring
          _ = 0 := by rw [← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
    have huz_le : φ z + ((-F ρ : ℝ) : EReal) ≤ 0 := by
      convert (hζ₀_max _ hz_mem_K).trans hζ₀_le using 1
      dsimp only [u, F, b, a]; rw [hv_apply, Complex.norm_real, Real.norm_of_nonneg hz_pos.le]
      congr 2; ring
    have hadd : (φ z + ((-F ρ : ℝ) : EReal)) + (F ρ : EReal) ≤ 0 + (F ρ : EReal) := by gcongr
    rwa [zero_add, add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero] at hadd
  have hF_lim : Tendsto F (𝓝[>] 0) (𝓝 (M + 2 * (ν - ε) * (Real.log ‖z - x₀‖ - Real.log r₀))) := by
    have hinv := tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero
    have hquot : Tendsto (fun ρ ↦ (2 * (ν - ε) * Real.log ρ - M) / (Real.log ρ - Real.log r₀))
        (𝓝[>] 0) (𝓝 (2 * (ν - ε))) := by
      have hnum : Tendsto (fun ρ ↦ 2 * (ν - ε) - M * (Real.log ρ)⁻¹)
          (𝓝[>] 0) (𝓝 (2 * (ν - ε) - M * 0)) :=
        (tendsto_const_nhds (x := 2 * (ν - ε))).sub ((tendsto_const_nhds (x := M)).mul hinv)
      have hden : Tendsto (fun ρ ↦ 1 - Real.log r₀ * (Real.log ρ)⁻¹)
          (𝓝[>] 0) (𝓝 (1 - Real.log r₀ * 0)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := Real.log r₀)).mul hinv)
      refine Tendsto.congr' (f₁ := fun ρ ↦ (2 * (ν - ε) - M * (Real.log ρ)⁻¹) /
          (1 - Real.log r₀ * (Real.log ρ)⁻¹)) ?_ ?_
      · filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually (Iio_mem_atBot 0)] with ρ hρ
        have hne : Real.log ρ ≠ 0 := hρ.ne; field_simp [hne]
      · convert hnum.div hden (by norm_num) using 1
        simp only [mul_zero, sub_zero, div_one]
    exact tendsto_const_nhds.add (hquot.mul tendsto_const_nhds)
  exact ge_of_tendsto ((EReal.continuous_coe_iff.2 continuous_id).continuousAt.tendsto.comp hF_lim)
    hev_F

private lemma setLIntegral_ball_norm_pow_neg_two_n_eq_top {n : ℕ} [NeZero n] (x₀ : Fin n → ℂ)
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ z in Metric.ball x₀ r, ENNReal.ofReal ((‖z - x₀‖ ^ (2 * n))⁻¹) ∂volume = ⊤ := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let A (k : ℕ) : Set (Fin n → ℂ) := ball x₀ (r / 2 ^ k) \ ball x₀ (r / 2 ^ (k + 1))
  have hA_meas (k : ℕ) : MeasurableSet (A k) := measurableSet_ball.diff measurableSet_ball
  have hA_disj : Pairwise (Disjoint on A) := fun i j hij ↦ by
    wlog hlt : i < j generalizing i j
    · exact (this j i hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)).symm
    exact Set.disjoint_left.2 fun _ hzi hzj ↦ hzi.2 (ball_subset_ball
      (div_le_div_of_nonneg_left hr.le (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hlt)) hzj.1)
  let c₀ : ℝ := (1 - (1 / 2 : ℝ) ^ (2 * n)) * Real.pi ^ n
  have hc₀_pos : 0 < c₀ :=
    mul_pos (sub_pos.2 (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))) (pow_pos Real.pi_pos n)
  have hA_int (k : ℕ) : ENNReal.ofReal c₀ ≤
      ∫⁻ z in A k, ENNReal.ofReal ((‖z - x₀‖ ^ (2 * n))⁻¹) ∂volume := by
    have hvol : volume (A k) = ENNReal.ofReal (c₀ * (r / 2 ^ k) ^ (2 * n)) := by
      rw [measure_sdiff (ball_subset_ball (div_le_div_of_nonneg_left hr.le (by positivity)
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ k))))
        measurableSet_ball.nullMeasurableSet
        (by rw [volume_ball_fin_complex x₀ (by positivity)]; exact ENNReal.ofReal_ne_top),
        volume_ball_fin_complex x₀ (by positivity), volume_ball_fin_complex x₀ (by positivity),
        ← ENNReal.ofReal_sub _ (by positivity)]
      congr 1
      have hp : (r / (2 : ℝ) ^ (k + 1)) ^ (2 * n) =
          (1 / 2 : ℝ) ^ (2 * n) * (r / 2 ^ k) ^ (2 * n) := by
        rw [pow_succ, ← div_div, div_eq_mul_inv (r / 2 ^ k), mul_comm _ (2 : ℝ)⁻¹, mul_pow, one_div]
      dsimp only [c₀]; rw [hp]; ring
    calc ENNReal.ofReal c₀ = ENNReal.ofReal (((r / 2 ^ k) ^ (2 * n))⁻¹) * volume (A k) := by
          rw [hvol, ← ENNReal.ofReal_mul (by positivity)]; congr 1
          have hp0 : (r / (2 : ℝ) ^ k) ^ (2 * n) ≠ 0 := by positivity
          field_simp [hp0]
      _ ≤ _ := by
          rw [← setLIntegral_const]; refine setLIntegral_mono' (hA_meas k) fun z hz ↦ ?_
          have hzr : ‖z - x₀‖ < r / 2 ^ k := by simpa [mem_ball, dist_eq_norm] using hz.1
          have hz_pos : 0 < ‖z - x₀‖ :=
            lt_of_lt_of_le (by positivity : 0 < r / 2 ^ (k + 1))
              (by simpa [mem_ball, dist_eq_norm, not_lt] using hz.2)
          exact ENNReal.ofReal_le_ofReal
            (inv_anti₀ (pow_pos hz_pos _) (pow_le_pow_left₀ hz_pos.le hzr.le _))
  refine top_unique ?_
  calc (⊤ : ℝ≥0∞) = ∑' _k : ℕ, ENNReal.ofReal c₀ :=
        (ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.2 hc₀_pos).ne').symm
    _ ≤ ∑' k : ℕ, ∫⁻ z in A k, ENNReal.ofReal ((‖z - x₀‖ ^ (2 * n))⁻¹) ∂volume :=
        tsum_le_tsum hA_int
    _ = ∫⁻ z in ⋃ k : ℕ, A k, ENNReal.ofReal ((‖z - x₀‖ ^ (2 * n))⁻¹) ∂volume :=
        (lintegral_iUnion hA_meas hA_disj _).symm
    _ ≤ _ := lintegral_mono_set (iUnion_subset fun k _ hz ↦
        ball_subset_ball (div_le_self hr.le (one_le_pow₀ (by norm_num))) hz.1)

/-- **Skoda upper-threshold criterion**: for every plurisubharmonic weight `φ` on `ball x₀ R`
(`n ≥ 1`, `0 < R`) with `ν(φ, x₀) ≥ n`, every `f ∈ ℐ(φ)_{x₀}` satisfies `f x₀ = 0` and
`x₀ ∈ V(ℐ(φ))`. -/
theorem skoda_lelong_nonintegrable_mem_maxIdeal {n : ℕ} [NeZero n] {φ : (Fin n → ℂ) → EReal}
    {x₀ : Fin n → ℂ} {R : ℝ} (hR : 0 < R)
    (hφ : Complex.IsPlurisubharmonicOn φ (Metric.ball x₀ R))
    (hν : (n : EReal) ≤ pshLelongNumber φ x₀) :
    (∀ f ∈ (pshMultiplierIdeal (n := n) φ).stalk x₀, f x₀ = 0) ∧
      x₀ ∈ (pshMultiplierIdeal (n := n) φ).cosupport := by
  have hcont_vanish : ∀ f : (Fin n → ℂ) → ℂ, ContinuousAt f x₀ →
      IsLocallyWeightedL2At φ x₀ f → f x₀ = 0 := by
    intro f hf_cont ⟨r, hr, hI⟩; by_contra hf0
    have hfx_pos : 0 < ‖f x₀‖ := norm_pos_iff.2 hf0
    obtain ⟨r₁, hr₁, hfr₁⟩ := Metric.continuousAt_iff.1 hf_cont (‖f x₀‖ / 2) (half_pos hfx_pos)
    let r₀ : ℝ := min (R / 2) (min r r₁)
    have hr₀ : 0 < r₀ := lt_min (half_pos hR) (lt_min hr hr₁)
    obtain ⟨C, hC⟩ := psh_upper_bound_of_lelongNumber hr₀
      ((min_le_left _ _).trans_lt (half_lt_self hR)) hφ hν
    have hvol0 : (volume : Measure (Fin n → ℂ)) ({x₀} : Set (Fin n → ℂ)) = 0 := by
      have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩; exact measure_singleton x₀
    have htop : (⊤ : ℝ≥0∞) ≤
        ∫⁻ z in ball x₀ r, ENNReal.ofReal (‖f z‖ ^ 2) * erealExpNeg (φ z) ∂volume := by
      calc (⊤ : ℝ≥0∞) = ENNReal.ofReal ((‖f x₀‖ / 2) ^ 2 * Real.exp (-C)) *
              ∫⁻ z in ball x₀ r₀, ENNReal.ofReal ((‖z - x₀‖ ^ (2 * n))⁻¹) ∂volume := by
            rw [setLIntegral_ball_norm_pow_neg_two_n_eq_top x₀ hr₀,
              ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
        _ = ∫⁻ z in ball x₀ r₀ \ {x₀}, ENNReal.ofReal ((‖f x₀‖ / 2) ^ 2 * Real.exp (-C)) *
              ENNReal.ofReal ((‖z - x₀‖ ^ (2 * n))⁻¹) ∂volume := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, restrict_diff_singleton_eq hvol0]
        _ ≤ ∫⁻ z in ball x₀ r₀ \ {x₀}, ENNReal.ofReal (‖f z‖ ^ 2) * erealExpNeg (φ z) ∂volume := by
            refine setLIntegral_mono' (measurableSet_ball.diff (measurableSet_singleton x₀))
              fun z ⟨hzb, hzne⟩ ↦ ?_
            have hz_pos : 0 < ‖z - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hzne)
            have hd := hfr₁
              ((mem_ball.1 hzb).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
            rw [dist_eq_norm] at hd
            have htri := norm_sub_norm_le (f x₀) (f z); rw [norm_sub_rev] at htri
            have hexp : ENNReal.ofReal (Real.exp (-C) * (‖z - x₀‖ ^ (2 * n))⁻¹) ≤
                erealExpNeg (φ z) := by
              refine (ENNReal.ofReal_le_ofReal ?_).trans
                ((erealExpNeg_coe _).symm ▸ erealExpNeg_anti (hC z ⟨hzb, hzne⟩))
              rw [neg_add, Real.exp_add, mul_comm (Real.exp (-C)),
                show -(2 * (n : ℝ) * Real.log ‖z - x₀‖) =
                  -(((2 * n : ℕ) : ℝ) * Real.log ‖z - x₀‖) by push_cast; ring,
                Real.exp_neg (((2 * n : ℕ) : ℝ) * _), Real.exp_nat_mul, Real.exp_log hz_pos]
            rw [ENNReal.ofReal_mul (sq_nonneg _), mul_assoc,
              ← ENNReal.ofReal_mul (Real.exp_pos _).le]
            exact mul_le_mul' (ENNReal.ofReal_le_ofReal
              (pow_le_pow_left₀ (half_pos hfx_pos).le (by linarith) 2)) hexp
        _ ≤ _ := lintegral_mono_set (Set.sdiff_subset.trans
            (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))))
    exact (htop.trans_lt hI).false
  exact ⟨fun f ⟨⟨U, hU, hxU, hf_md⟩, hf_l2⟩ ↦
      hcont_vanish f (hf_md.continuousOn.continuousAt (hU.mem_nhds hxU)) hf_l2,
    fun h1 ↦ one_ne_zero (hcont_vanish _ continuousAt_const h1)⟩

private lemma setLIntegral_ball_rpow_lt_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] (x₀ : E) {r α : ℝ} (hdim : 1 ≤ Module.finrank ℝ E)
    (hα : α < Module.finrank ℝ E) :
    ∫⁻ z in ball x₀ r, ENNReal.ofReal (‖z - x₀‖ ^ (-α)) ∂μ < ⊤ := by
  have hint : IntegrableOn (fun w : E ↦ ‖w‖ ^ (-α)) (ball 0 r) μ :=
    integrableOn_ball_of_norm_le_rpow hdim hα (ae_of_all _ fun w ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg w) _), one_mul])
      (continuous_norm.measurable.pow_const (-α)).aestronglyMeasurable
  have hpre : (fun z : E ↦ z - x₀) ⁻¹' ball (0 : E) r = ball x₀ r := by
    ext z; simp [mem_ball, dist_eq_norm]
  rw [← hpre, (measurePreserving_sub_right μ x₀).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.subRight x₀).measurableEmbedding (fun w : E ↦ ENNReal.ofReal (‖w‖ ^ (-α))) _]
  simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] using
    hint.2

private lemma setLIntegral_ball_prod_fin : ∀ {n : ℕ} (x : Fin n → ℂ) {r : ℝ}, 0 < r →
    ∀ (g : Fin n → ℂ → ℝ≥0∞), (∀ i, Measurable (g i)) →
    ∫⁻ z in Metric.ball x r, (∏ i : Fin n, g i (z i)) ∂volume =
      ∏ i : Fin n, ∫⁻ w in Metric.ball (x i) r, g i w ∂volume
  | 0, x, r, hr, _, _ => by
    rw [ball_pi x hr, show (volume : Measure (Fin 0 → ℂ)) = Measure.pi (fun _ ↦ volume) from rfl]
    simp
  | n + 1, x, r, hr, g, hg => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) (0 : Fin (n + 1))
    have hpre : e ⁻¹' (ball (x 0) r ×ˢ ball (Fin.tail x) r) = ball x r := by
      ext z
      simp [e, Set.mem_preimage, mem_prod, mem_ball, dist_pi_lt_iff hr, Fin.forall_fin_succ,
        Fin.tail]
    let G : ℂ × (Fin n → ℂ) → ℝ≥0∞ := fun p ↦ g 0 p.1 * ∏ i : Fin n, g i.succ (p.2 i)
    simp_rw [show ∀ z : Fin (n + 1) → ℂ, (∏ i : Fin (n + 1), g i (z i)) = G (e z) from
      fun z ↦ Fin.prod_univ_succ (fun i ↦ g i (z i))]
    rw [← hpre, (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ)
      0).setLIntegral_comp_preimage_emb e.measurableEmbedding G _,
      show (volume : Measure (ℂ × (Fin n → ℂ))) = volume.prod volume from rfl,
      ← Measure.prod_restrict]
    have hm_tail : Measurable (fun z' : Fin n → ℂ ↦ ∏ i : Fin n, g i.succ (z' i)) :=
      Finset.measurable_prod Finset.univ fun i _ ↦ (hg i.succ).comp (measurable_pi_apply i)
    dsimp only [G]
    rw [lintegral_prod (f := fun b : ℂ × (Fin n → ℂ) ↦ g 0 b.1 * ∏ i : Fin n, g i.succ (b.2 i))
      (((hg 0).comp measurable_fst).mul (hm_tail.comp measurable_snd)).aemeasurable]
    simp_rw [lintegral_const_mul _ hm_tail, lintegral_mul_const _ (hg 0)]
    rw [setLIntegral_ball_prod_fin (Fin.tail x) hr (fun i ↦ g i.succ) (fun i ↦ hg i.succ),
      Fin.prod_univ_succ]; rfl

private lemma setLIntegral_ball_prod_rpow_lt_top {n : ℕ} (x₀ : Fin n → ℂ) (c : Fin n → ℝ)
    {r : ℝ} (hr : 0 < r) (hc : ∀ i, c i < 1) :
    ∫⁻ z in ball x₀ r, (∏ i : Fin n, if z i = x₀ i then (⊤ : ℝ≥0∞) else
        ENNReal.ofReal (‖z i - x₀ i‖ ^ (-2 * c i))) ∂volume < ⊤ := by
  let g : Fin n → ℂ → ℝ≥0∞ := fun i w ↦
    if w = x₀ i then ⊤ else ENNReal.ofReal (‖w - x₀ i‖ ^ (-2 * c i))
  have hgm (i : Fin n) : Measurable (g i) :=
    Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
      (ENNReal.measurable_ofReal.comp (((measurable_id.sub measurable_const).norm).pow_const _))
  rw [setLIntegral_ball_prod_fin x₀ hr g hgm]
  refine ENNReal.prod_lt_top fun i _ ↦ ?_
  have hnull : (volume.restrict (ball (x₀ i) r)) {x₀ i} = 0 :=
    le_antisymm ((Measure.restrict_le_self _).trans_eq (measure_singleton _)) bot_le
  have hae : g i =ᵐ[volume.restrict (ball (x₀ i) r)]
      fun w ↦ ENNReal.ofReal (‖w - x₀ i‖ ^ (-(2 * c i))) := by
    filter_upwards [compl_mem_ae_iff.2 hnull] with w hw
    have hne : w ≠ x₀ i := hw
    simp only [g, hne, ↓reduceIte, neg_mul]
  rw [lintegral_congr_ae hae]
  exact setLIntegral_ball_rpow_lt_top (x₀ i) (by simp [Complex.finrank_real_complex])
    (by rw [Complex.finrank_real_complex]; push_cast; linarith [hc i])

/-- **Skoda lower-threshold triviality criterion** (`ν < 1 ⟹ ℐ(φ)_x = 𝒪_x`): establishes
`ℐ(φ)_{x₀} = 𝒪_{ℂⁿ, x₀}` and `x₀ ∉ V(ℐ(φ))` in three regimes:
(a) radial/logarithmic lower bound `φ(z) ≥ c log ‖z - x₀‖² - C` on `ℂⁿ` (`n ≥ 1`) with `c < n`;
(b) 1D analytic singularity `φ(z) ≥ c log |f(z)|² - C` (`c ≥ 0`, `f` analytic at `x₀` of finite
order `k : ℤ`) with `c * k < 1`;
(c) normal-crossings singularity `φ(z) ≥ ∑_j c_j log |z_j - x_{0,j}|² - C` with `∀ j, c_j < 1`. -/
theorem skoda_lelong_integrable_eq_top {n : ℕ} [NeZero n] :
    (∀ (φ : (Fin n → ℂ) → EReal) (x₀ : Fin n → ℂ) (c C r : ℝ),
      0 < r → c < (n : ℝ) →
      (∀ z ∈ Metric.ball x₀ r,
        (c : EReal) * ENNReal.log (ENNReal.ofReal (‖z - x₀‖ ^ 2)) - (C : EReal) ≤ φ z) →
      (pshMultiplierIdeal (n := n) φ).stalk x₀ =
        {f | ∃ U, IsOpen U ∧ x₀ ∈ U ∧ MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) f U} ∧
        x₀ ∉ (pshMultiplierIdeal (n := n) φ).cosupport) ∧
    (∀ (φ : (Fin 1 → ℂ) → EReal) (f : ℂ → ℂ) (x₀ : ℂ) (k : ℤ) (c C r : ℝ),
      0 ≤ c → 0 < r → AnalyticAt ℂ f x₀ → meromorphicOrderAt f x₀ = (k : WithTop ℤ) →
      (∀ z ∈ Metric.ball (fun _ : Fin 1 ↦ x₀) r,
        (c : EReal) * ENNReal.log (ENNReal.ofReal (‖f (z 0)‖ ^ 2)) - (C : EReal) ≤ φ z) →
      c * (k : ℝ) < 1 →
      (pshMultiplierIdeal (n := 1) φ).stalk (fun _ ↦ x₀) =
        {g | ∃ U, IsOpen U ∧ (fun _ : Fin 1 ↦ x₀) ∈ U ∧
          MDifferentiableOn 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) g U} ∧
        (fun _ : Fin 1 ↦ x₀) ∉ (pshMultiplierIdeal (n := 1) φ).cosupport) ∧
    (∀ (φ : (Fin n → ℂ) → EReal) (x₀ : Fin n → ℂ) (c : Fin n → ℝ) (C r : ℝ),
      0 < r → (∀ j, c j < 1) →
      (∀ z ∈ Metric.ball x₀ r,
        (∑ j : Fin n, (c j : EReal) * ENNReal.log (ENNReal.ofReal (‖z j - x₀ j‖ ^ 2))) -
          (C : EReal) ≤ φ z) →
      (pshMultiplierIdeal (n := n) φ).stalk x₀ =
        {g | ∃ U, IsOpen U ∧ x₀ ∈ U ∧ MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) g U} ∧
        x₀ ∉ (pshMultiplierIdeal (n := n) φ).cosupport) := by
  have hstalk : ∀ {d : ℕ} (φ : (Fin d → ℂ) → EReal) (x : Fin d → ℂ),
      IsLocallyWeightedL2At φ x (fun _ ↦ 1) →
      (pshMultiplierIdeal (n := d) φ).stalk x =
        {g | ∃ U, IsOpen U ∧ x ∈ U ∧ MDifferentiableOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) g U} ∧
        x ∉ (pshMultiplierIdeal (n := d) φ).cosupport := fun {d} φ x h1 ↦
    ⟨Set.ext fun g ↦ ⟨fun hg ↦ hg.1, fun ⟨U, hU, hxU, hg⟩ ↦ ⟨⟨U, hU, hxU, hg⟩, by
      simpa only [IsManifoldWeightedL2At, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
        PartialEquiv.refl_coe, comp_id, id_eq, mul_one] using
        isLocallyWeightedL2At_mul_continuousAt
          (hg.continuousOn.continuousAt (hU.mem_nhds hxU)) h1⟩⟩,
      fun hnot ↦ hnot h1⟩
  have hrad : ∀ {d : ℕ} [NeZero d] (φ : (Fin d → ℂ) → EReal) (x₀ : Fin d → ℂ) (c C r : ℝ),
      0 < r → c < (d : ℝ) →
      (∀ z ∈ Metric.ball x₀ r,
        (c : EReal) * ENNReal.log (ENNReal.ofReal (‖z - x₀‖ ^ 2)) - (C : EReal) ≤ φ z) →
      (pshMultiplierIdeal (n := d) φ).stalk x₀ =
        {f | ∃ U, IsOpen U ∧ x₀ ∈ U ∧ MDifferentiableOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) f U} ∧
        x₀ ∉ (pshMultiplierIdeal (n := d) φ).cosupport := by
    intro d _ φ x₀ c C r hr hc hlow
    refine hstalk φ x₀ ⟨r, hr, ?_⟩
    have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    have hvol0 : (volume : Measure (Fin d → ℂ)) ({x₀} : Set (Fin d → ℂ)) = 0 := by
      have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩; exact measure_singleton x₀
    rw [← restrict_diff_singleton_eq hvol0]
    have hpt : ∀ z ∈ ball x₀ r \ {x₀}, ENNReal.ofReal (‖(1 : ℂ)‖ ^ 2) * erealExpNeg (φ z) ≤
        ENNReal.ofReal (Real.exp C) * ENNReal.ofReal (‖z - x₀‖ ^ (-2 * c)) := fun z ⟨hz, hzne⟩ ↦ by
      simpa only [norm_one, one_pow, ENNReal.ofReal_one, one_mul] using
        erealExpNeg_le_of_log_normSq_sub (norm_pos_iff.2 (sub_ne_zero.2 hzne)) (hlow z hz)
    refine (setLIntegral_mono'
      (measurableSet_ball.diff (measurableSet_singleton x₀)) hpt).trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, restrict_diff_singleton_eq hvol0]
    have hfin : Module.finrank ℝ (Fin d → ℂ) = 2 * d := by
      simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, mul_comm]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    simpa only [neg_mul] using setLIntegral_ball_rpow_lt_top (E := Fin d → ℂ) x₀
      (by omega) (by rw [hfin]; push_cast; linarith)
  refine ⟨hrad, ?_, ?_⟩
  · intro φ f x₀ k c C r hc hr hf hord hlow hck
    obtain ⟨g, hg_an, hg0, hfg⟩ := (meromorphicOrderAt_eq_int_iff hf.meromorphicAt).1 hord
    obtain ⟨r₁, hr₁, hfg_ball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hfg)
    have hg_pos : 0 < ‖g x₀‖ := norm_pos_iff.2 hg0
    obtain ⟨r₂, hr₂, hgr₂⟩ := Metric.continuousAt_iff.1 hg_an.continuousAt (‖g x₀‖ / 2)
      (half_pos hg_pos)
    let r₃ := min r (min r₁ r₂); have hr₃ : 0 < r₃ := lt_min hr (lt_min hr₁ hr₂)
    refine hstalk φ (fun _ ↦ x₀) ⟨r₃, hr₃, ?_⟩
    have hvol0 : (volume : Measure (Fin 1 → ℂ)) ({fun _ : Fin 1 ↦ x₀} : Set (Fin 1 → ℂ)) = 0 :=
      measure_singleton _
    rw [← restrict_diff_singleton_eq hvol0]
    have hpt : ∀ z ∈ ball (fun _ : Fin 1 ↦ x₀) r₃ \ {fun _ ↦ x₀},
        ENNReal.ofReal (‖(1 : ℂ)‖ ^ 2) * erealExpNeg (φ z) ≤
          ENNReal.ofReal (Real.exp C * (‖g x₀‖ / 2) ^ (-2 * c)) *
            ENNReal.ofReal (‖z - fun _ ↦ x₀‖ ^ (-(2 * (c * (k : ℝ))))) := fun z ⟨hzb, hzne⟩ ↦ by
      have hzn_eq : ‖z - fun _ ↦ x₀‖ = ‖z 0 - x₀‖ := le_antisymm
        ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ by rw [Subsingleton.elim i 0]; rfl)
        (norm_le_pi_norm (z - fun _ ↦ x₀) 0)
      have hdist : dist (z 0) x₀ < r₃ := by simpa [dist_eq_norm, hzn_eq] using mem_ball.1 hzb
      have hz0_ne : z 0 ≠ x₀ := fun h0 ↦
        hzne <| funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h0
      have hz0_pos : 0 < ‖z 0 - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hz0_ne)
      have hg_low : ‖g x₀‖ / 2 ≤ ‖g (z 0)‖ := by
        have hd := hgr₂ (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
        rw [dist_eq_norm] at hd
        have htri := norm_sub_norm_le (g x₀) (g (z 0)); rw [norm_sub_rev] at htri; linarith
      have hf_low : (‖g x₀‖ / 2) * ‖z 0 - x₀‖ ^ (k : ℝ) ≤ ‖f (z 0)‖ := by
        rw [hfg_ball (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hz0_ne,
          norm_smul, norm_zpow, ← Real.rpow_intCast, mul_comm]
        exact mul_le_mul_of_nonneg_left hg_low (Real.rpow_pos_of_pos hz0_pos _).le
      have hf_pos : 0 < ‖f (z 0)‖ :=
        lt_of_lt_of_le (mul_pos (half_pos hg_pos) (Real.rpow_pos_of_pos hz0_pos _)) hf_low
      simp only [norm_one, one_pow, ENNReal.ofReal_one, one_mul]
      refine (erealExpNeg_le_of_log_normSq_sub hf_pos
        (hlow z (ball_subset_ball (min_le_left _ _) hzb))).trans ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos C).le, ← ENNReal.ofReal_mul (by positivity), hzn_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos C).le
      exact (Real.rpow_le_rpow_of_nonpos
        (mul_pos (half_pos hg_pos) (Real.rpow_pos_of_pos hz0_pos _)) hf_low
        (by linarith)).trans_eq (by
          rw [Real.mul_rpow (half_pos hg_pos).le (Real.rpow_pos_of_pos hz0_pos _).le,
            ← Real.rpow_mul hz0_pos.le]
          congr 2; ring)
    refine (setLIntegral_mono'
      (measurableSet_ball.diff (measurableSet_singleton _)) hpt).trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, restrict_diff_singleton_eq hvol0]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (setLIntegral_ball_rpow_lt_top (E := Fin 1 → ℂ) _
      (by simp [Module.finrank_pi_fintype, Complex.finrank_real_complex])
      (by simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]; linarith))
  · intro φ x₀ c C r hr hc1 hlow
    refine hstalk φ x₀ ⟨r, hr, ?_⟩
    have hpt : ∀ z ∈ ball x₀ r, ENNReal.ofReal (‖(1 : ℂ)‖ ^ 2) * erealExpNeg (φ z) ≤
        ENNReal.ofReal (Real.exp C) * ∏ j : Fin n, if z j = x₀ j then (⊤ : ℝ≥0∞) else
          ENNReal.ofReal (‖z j - x₀ j‖ ^ (-2 * c j)) := fun z hz ↦ by
      simp only [norm_one, one_pow, ENNReal.ofReal_one, one_mul]
      by_cases h0 : ∃ j : Fin n, z j = x₀ j
      · obtain ⟨j, hj⟩ := h0
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ite_eq_left hj,
          ENNReal.top_mul (Finset.prod_ne_zero_iff.2 fun i _ ↦ by
            split_ifs
            · exact ENNReal.top_ne_zero
            · exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos
                (norm_pos_iff.2 (sub_ne_zero.2 ‹_›)) _)).ne'),
          ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos C)).ne']; exact le_top
      · push Not at h0
        have hpos (j : Fin n) : 0 < ‖z j - x₀ j‖ := norm_pos_iff.2 (sub_ne_zero.2 (h0 j))
        have hle := hlow z hz
        rw [show (∑ j : Fin n, (c j : EReal) * ENNReal.log (ENNReal.ofReal (‖z j - x₀ j‖ ^ 2))) =
            ((∑ j : Fin n, c j * (2 * Real.log ‖z j - x₀ j‖) : ℝ) : EReal) by
          rw [← coe_finset_sum_ereal]; exact Finset.sum_congr rfl fun j _ ↦ by
            rw [ENNReal.log_ofReal_of_pos (sq_pos_of_pos (hpos j)), Real.log_pow,
              show ((2 : ℕ) : ℝ) * Real.log ‖z j - x₀ j‖ = 2 * Real.log ‖z j - x₀ j‖ by norm_num,
              ← EReal.coe_mul], ← EReal.coe_sub] at hle
        refine ((erealExpNeg_anti hle).trans_eq (erealExpNeg_coe _)).trans_eq ?_
        rw [show (∏ j : Fin n, if z j = x₀ j then (⊤ : ℝ≥0∞) else
              ENNReal.ofReal (‖z j - x₀ j‖ ^ (-2 * c j))) =
            ENNReal.ofReal (∏ j : Fin n, ‖z j - x₀ j‖ ^ (-2 * c j)) by
          rw [ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (Real.rpow_pos_of_pos (hpos j) _).le]
          exact Finset.prod_congr rfl fun j _ ↦ by simp [h0 j],
          ← ENNReal.ofReal_mul (Real.exp_pos C).le]
        congr 1; rw [neg_sub, sub_eq_add_neg, Real.exp_add, ← Finset.sum_neg_distrib, Real.exp_sum]
        congr 1; exact Finset.prod_congr rfl fun j _ ↦ by
          rw [Real.rpow_def_of_pos (hpos j)]; congr 1; ring
    refine (setLIntegral_mono' measurableSet_ball hpt).trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (setLIntegral_ball_prod_rpow_lt_top x₀ c hr hc1)

end SkodaCriteria

/-! ### 3. Non-Klt Divisor Component Criterion and Ground Realizations -/

section NonKltDivisorsAndRealizations

private lemma setLIntegral_ball_complex_norm_sq_inv_eq_top (x₀ : ℂ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ z in Metric.ball x₀ r, ENNReal.ofReal ((‖z - x₀‖ ^ 2)⁻¹) ∂volume = ⊤ := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℂ
  have hpre : e ⁻¹' ball x₀ r = ball (fun _ : Fin 1 ↦ x₀) r := by
    ext z; simp [e, mem_ball, dist_pi_lt_iff hr]
  have heq (z : Fin 1 → ℂ) : ‖z 0 - x₀‖ = ‖z - fun _ ↦ x₀‖ :=
    le_antisymm (norm_le_pi_norm (z - fun _ ↦ x₀) 0)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ by rw [Fin.eq_zero i]; rfl)
  rw [← (MeasureTheory.volume_preserving_funUnique (Fin 1) ℂ).setLIntegral_comp_preimage_emb
    e.measurableEmbedding _ _, hpre]
  simp_rw [show ∀ z : Fin 1 → ℂ,
      ENNReal.ofReal ((‖MeasurableEquiv.funUnique (Fin 1) ℂ z - x₀‖ ^ 2)⁻¹) =
        ENNReal.ofReal ((‖z - fun _ ↦ x₀‖ ^ (2 * 1))⁻¹) from fun z ↦ by
    simp only [MeasurableEquiv.funUnique_apply, Fin.default_eq_zero, heq, mul_one]]
  exact setLIntegral_ball_norm_pow_neg_two_n_eq_top (n := 1) (fun _ ↦ x₀) hr

/-- **Non-klt divisor component criterion**: for an snc-type divisor weight
`φ_D(z) = ∑_j c_j log ‖z_j - a_j‖² + ψ(z)` on `ℂⁿ` (`c_j ≥ 0`, `ψ` locally bounded),
a point `x` lies in `V(ℐ(φ_D))` iff some coordinate hyperplane `z_j = a_j` through `x` has
coefficient `c_j ≥ 1`, a hyperplane `{z_j = a_j}` is contained in `V(ℐ(φ_D))` iff `c_j ≥ 1`, and
every germ in `ℐ(φ_D)_x` vanishes at `x` whenever `x_j = a_j` with `c_j ≥ 1`. -/
theorem nonKltDivisorComponent_criterion {n : ℕ} (c : Fin n → ℝ) (hc : ∀ j, 0 ≤ c j)
    (a : Fin n → ℂ) {ψ : (Fin n → ℂ) → ℝ}
    (hψ : IsLocallyBoundedWeight (fun z ↦ (ψ z : EReal))) :
    let φD : (Fin n → ℂ) → EReal := fun z ↦
      (∑ j : Fin n, (c j : EReal) * (ENNReal.log (ENNReal.ofReal (‖z j - a j‖ ^ 2)) : EReal)) +
        (ψ z : EReal)
    (∀ x : Fin n → ℂ, x ∈ (pshMultiplierIdeal (n := n) φD).cosupport ↔
      ∃ j : Fin n, x j = a j ∧ 1 ≤ c j) ∧
    (∀ j : Fin n, {z : Fin n → ℂ | z j = a j} ⊆ (pshMultiplierIdeal (n := n) φD).cosupport ↔
      1 ≤ c j) ∧
    (∀ j : Fin n, 1 ≤ c j → ∀ x : Fin n → ℂ, x j = a j →
      ∀ g ∈ (pshMultiplierIdeal (n := n) φD).stalk x, g x = 0) := by
  intro φD
  have hvan : ∀ j : Fin n, 1 ≤ c j → ∀ x : Fin n → ℂ, x j = a j →
      ∀ g ∈ (pshMultiplierIdeal (n := n) φD).stalk x, g x = 0 := by
    cases n with
    | zero => intro j; exact Fin.elim0 j
    | succ m =>
      intro j hcj x hxj g ⟨⟨Ug, hUg_open, hxUg, hgd⟩, r₁, hr₁, hI⟩
      have hI' : ∫⁻ z in ball x r₁,
          ENNReal.ofReal (‖g z‖ ^ 2) * erealExpNeg (φD z) ∂volume < ⊤ := by
        simpa [extChartAt_model_space_eq_id] using hI
      by_contra hgx0
      obtain ⟨r₂, hr₂, hg2⟩ := Metric.continuousAt_iff.1
        ((hgd.continuousOn.continuousAt (hUg_open.mem_nhds hxUg)).norm) (‖g x‖ / 2)
        (half_pos (norm_pos_iff.2 hgx0))
      obtain ⟨Uψ, hUψ, M, hψ_bd⟩ := hψ x; obtain ⟨r₃, hr₃, hr₃U⟩ := Metric.mem_nhds_iff.1 hUψ
      let r := min (min r₁ r₂) (min r₃ 1)
      have hr : 0 < r := lt_min (lt_min hr₁ hr₂) (lt_min hr₃ zero_lt_one)
      let Ck (k : Fin (m + 1)) : ℝ := c k * Real.log ((‖x k - a k‖ + r + 1) ^ 2)
      let C : ℝ := (∑ k ∈ Finset.univ.erase j, Ck k) + M
      have hφ_ub (z : Fin (m + 1) → ℂ) (hz : z ∈ ball x r) :
          φD z ≤ (ENNReal.log (ENNReal.ofReal (‖z j - x j‖ ^ 2)) : EReal) + (C : EReal) := by
        have hψM :=
          (hψ_bd z (hr₃U (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz))).2
        have hj_le : (c j : EReal) * (ENNReal.log (ENNReal.ofReal (‖z j - a j‖ ^ 2)) : EReal) ≤
            (ENNReal.log (ENNReal.ofReal (‖z j - x j‖ ^ 2)) : EReal) := by
          rw [hxj]
          have hzx : ‖z j - x j‖ < r := by
            simpa [dist_eq_norm] using (dist_pi_lt_iff hr).1 (mem_ball.1 hz) j
          have hzn : ‖z j - a j‖ < 1 :=
            (hxj ▸ hzx).trans_le ((min_le_right _ _).trans (min_le_right _ _))
          by_cases hz0 : z j - a j = 0
          · simp only [hz0, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero, ENNReal.log_zero]
            rw [EReal.coe_mul_bot_of_pos (by linarith)]
          · have hpos : 0 < ‖z j - a j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hz0)
            rw [ENNReal.log_ofReal_of_pos hpos, ← EReal.coe_mul, EReal.coe_le_coe_iff]
            nlinarith [Real.log_nonpos hpos.le
              (by nlinarith [norm_nonneg (z j - a j)] : ‖z j - a j‖ ^ 2 ≤ 1)]
        have hrest_le : (∑ k ∈ Finset.univ.erase j, (c k : EReal) *
            (ENNReal.log (ENNReal.ofReal (‖z k - a k‖ ^ 2)) : EReal)) ≤
            ((∑ k ∈ Finset.univ.erase j, Ck k : ℝ) : EReal) := by
          rw [← coe_finset_sum_ereal]; refine Finset.sum_le_sum fun k _ ↦ ?_
          by_cases hzk0 : z k - a k = 0
          · simp only [hzk0, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero, ENNReal.log_zero]
            by_cases hck0 : c k = 0
            · simp [hck0, Ck]
            · rw [EReal.coe_mul_bot_of_pos (lt_of_le_of_ne (hc k) (Ne.symm hck0))]; exact bot_le
          · have hpos : 0 < ‖z k - a k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hzk0)
            rw [ENNReal.log_ofReal_of_pos hpos, ← EReal.coe_mul, EReal.coe_le_coe_iff]
            have hd : ‖z k - x k‖ < r := by
              simpa [dist_eq_norm] using (dist_pi_lt_iff hr).1 (mem_ball.1 hz) k
            have htri := norm_add_le (z k - x k) (x k - a k); rw [sub_add_sub_cancel] at htri
            exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos
              (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2)) (hc k)
        calc φD z = ((c j : EReal) * (ENNReal.log (ENNReal.ofReal (‖z j - a j‖ ^ 2)) : EReal) +
              ∑ k ∈ Finset.univ.erase j, (c k : EReal) *
                (ENNReal.log (ENNReal.ofReal (‖z k - a k‖ ^ 2)) : EReal)) + (ψ z : EReal) := by
              dsimp only [φD]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          _ ≤ ((ENNReal.log (ENNReal.ofReal (‖z j - x j‖ ^ 2)) : EReal) +
              ((∑ k ∈ Finset.univ.erase j, Ck k : ℝ) : EReal)) + (M : EReal) :=
              add_le_add (add_le_add hj_le hrest_le) hψM
          _ = _ := by rw [add_assoc, ← EReal.coe_add]
      have htop : ∫⁻ z in ball x r, ENNReal.ofReal ((‖z j - x j‖ ^ 2)⁻¹) ∂volume = ⊤ := by
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) j
        have hpre : e.symm ⁻¹' ball x r = ball (x j) r ×ˢ ball (j.removeNth x) r := by
          ext ⟨w, z'⟩
          simp only [Set.mem_preimage, mem_prod, mem_ball, dist_pi_lt_iff hr]
          refine ⟨fun h ↦ ⟨by simpa [e] using h j, fun q ↦ by
            simpa [e, Fin.insertNth_apply_succAbove, Fin.removeNth] using h (j.succAbove q)⟩,
            fun ⟨hw, hz'⟩ i ↦ ?_⟩
          by_cases hi : i = j
          · subst hi; simpa [e] using hw
          · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hi
            simpa [e, Fin.insertNth_apply_succAbove, Fin.removeNth] using hz' q
        rw [← (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ)
          j).symm.setLIntegral_comp_preimage_emb e.symm.measurableEmbedding _ _, hpre]
        simp_rw [show ∀ p : ℂ × (Fin m → ℂ),
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) j).symm p j = p.1 from
          fun p ↦ by simp [MeasurableEquiv.piFinSuccAbove_symm_apply]]
        rw [show (volume : Measure (ℂ × (Fin m → ℂ))) = volume.prod volume from rfl,
          ← Measure.prod_restrict, lintegral_prod _ (by fun_prop)]
        simp_rw [setLIntegral_const]
        rw [lintegral_mul_const _ (by fun_prop),
          setLIntegral_ball_complex_norm_sq_inv_eq_top (x j) hr,
          ENNReal.top_mul (by rw [volume_ball_fin_complex _ hr]
                              exact (ENNReal.ofReal_pos.2 (by positivity)).ne')]
      let c₀ : ℝ := (‖g x‖ / 2) ^ 2 * Real.exp (-C)
      have hge_top : ⊤ ≤ ∫⁻ z in ball x r₁,
          ENNReal.ofReal (‖g z‖ ^ 2) * erealExpNeg (φD z) ∂volume :=
        calc ⊤ = ENNReal.ofReal c₀ * ∫⁻ z in ball x r,
              ENNReal.ofReal ((‖z j - x j‖ ^ 2)⁻¹) ∂volume := by
              rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
          _ = ∫⁻ z in ball x r, ENNReal.ofReal c₀ * ENNReal.ofReal ((‖z j - x j‖ ^ 2)⁻¹) ∂volume :=
              (lintegral_const_mul _ (by fun_prop)).symm
          _ ≤ ∫⁻ z in ball x r, ENNReal.ofReal (‖g z‖ ^ 2) * erealExpNeg (φD z) ∂volume := by
              refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_
              have h1 := erealExpNeg_anti (hφ_ub z hz); rw [erealExpNeg_add_coe] at h1
              have h2 : ENNReal.ofReal (Real.exp (-C)) * ENNReal.ofReal ((‖z j - x j‖ ^ 2)⁻¹) ≤
                  erealExpNeg (φD z) := le_trans (by
                by_cases hz0 : z j - x j = 0
                · simp [hz0]
                · have hpos : 0 < ‖z j - x j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hz0)
                  rw [ENNReal.log_ofReal_of_pos hpos, erealExpNeg_coe,
                    Real.exp_neg (Real.log (‖z j - x j‖ ^ 2)), Real.exp_log hpos, mul_comm]) h1
              have hlt := hg2 (mem_ball.1
                (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hz))
              rw [Real.dist_eq] at hlt
              rw [show ENNReal.ofReal c₀ * ENNReal.ofReal ((‖z j - x j‖ ^ 2)⁻¹) =
                ENNReal.ofReal ((‖g x‖ / 2) ^ 2) *
                  (ENNReal.ofReal (Real.exp (-C)) * ENNReal.ofReal ((‖z j - x j‖ ^ 2)⁻¹)) by
                dsimp only [c₀]; rw [ENNReal.ofReal_mul (by positivity), mul_assoc]]
              exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
                (by linarith [(abs_lt.1 hlt).1]) 2)) h2
          _ ≤ _ := lintegral_mono_set (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)))
      exact (lt_of_le_of_lt hge_top hI').false
  have hcosupp (x : Fin n → ℂ) :
      x ∈ (pshMultiplierIdeal (n := n) φD).cosupport ↔ ∃ j : Fin n, x j = a j ∧ 1 ≤ c j := by
    refine ⟨fun hx ↦ ?_, fun ⟨j, hxj, hcj⟩ h1 ↦ by
      have := hvan j hcj x hxj (fun _ ↦ 1)
        ⟨⟨univ, isOpen_univ, mem_univ x, mdifferentiableOn_const⟩, h1⟩
      norm_num at this⟩
    by_contra hno; push Not at hno
    cases n with
    | zero =>
      have hbd : IsLocallyBoundedWeight φD := fun y ↦ by
        obtain ⟨U, hU, M, hM⟩ := hψ y; exact ⟨U, hU, M, fun z hz ↦ by simpa [φD] using hM z hz⟩
      rw [(pshMultiplierIdeal_eq_top_of_isLocallyBoundedWeight (n := 0) hbd).2.2] at hx; exact hx
    | succ m =>
      let c' (j : Fin (m + 1)) : ℝ := if x j = a j then c j else 0
      obtain ⟨Uψ, hUψ, M, hψ_bd⟩ := hψ x; obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.mem_nhds_iff.1 hUψ
      let δ_j (j : Fin (m + 1)) : ℝ := if x j = a j then 1 else ‖x j - a j‖ / 2
      let r := min r₀ (Finset.univ.inf' Finset.univ_nonempty δ_j)
      have hr : 0 < r := lt_min hr₀ ((Finset.lt_inf'_iff Finset.univ_nonempty).2 fun j _ ↦ by
        dsimp only [δ_j]; split_ifs with h; · exact zero_lt_one
        · exact half_pos (norm_pos_iff.2 (sub_ne_zero.2 h)))
      let Cj (j : Fin (m + 1)) : ℝ :=
        if x j = a j then 0 else -(c j * Real.log ((‖x j - a j‖ / 2) ^ 2))
      let C : ℝ := (∑ j : Fin (m + 1), Cj j) + M
      have hlb (z : Fin (m + 1) → ℂ) (hz : z ∈ ball x r) :
          (∑ j : Fin (m + 1), (c' j : EReal) *
            (ENNReal.log (ENNReal.ofReal (‖z j - x j‖ ^ 2)) : EReal)) - (C : EReal) ≤ φD z := by
        have hsum_le : (∑ j : Fin (m + 1), (c' j : EReal) *
            (ENNReal.log (ENNReal.ofReal (‖z j - x j‖ ^ 2)) : EReal)) ≤
            (∑ j : Fin (m + 1), (c j : EReal) *
              (ENNReal.log (ENNReal.ofReal (‖z j - a j‖ ^ 2)) : EReal)) +
            ((∑ j : Fin (m + 1), Cj j : ℝ) : EReal) := by
          rw [← coe_finset_sum_ereal, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hj : x j = a j
          · simp [c', Cj, hj]
          · have hzx : ‖z j - x j‖ < r := by
              simpa [dist_eq_norm] using (dist_pi_lt_iff hr).1 (mem_ball.1 hz) j
            have hr_le : r ≤ ‖x j - a j‖ / 2 :=
              (min_le_right r₀ _).trans ((Finset.inf'_le δ_j (Finset.mem_univ j)).trans_eq
                (by simp [δ_j, hj]))
            have hdist : ‖z j - x j‖ < ‖x j - a j‖ / 2 := hzx.trans_le hr_le
            have htri := norm_add_le (x j - z j) (z j - a j)
            rw [sub_add_sub_cancel, norm_sub_rev (x j) (z j)] at htri
            have hrad_le : ‖x j - a j‖ / 2 ≤ ‖z j - a j‖ := by linarith
            have hpos1 : 0 < (‖x j - a j‖ / 2) ^ 2 :=
              sq_pos_of_pos (half_pos (norm_pos_iff.2 (sub_ne_zero.2 hj)))
            have hsq_le : (‖x j - a j‖ / 2) ^ 2 ≤ ‖z j - a j‖ ^ 2 :=
              pow_le_pow_left₀ (by positivity) hrad_le 2
            have hpos2 : 0 < ‖z j - a j‖ ^ 2 := lt_of_lt_of_le hpos1 hsq_le
            simp only [c', Cj, hj, ↓reduceIte, EReal.coe_zero, zero_mul,
              ENNReal.log_ofReal_of_pos hpos2, ← EReal.coe_mul, ← EReal.coe_add]
            rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff]
            linarith [mul_le_mul_of_nonneg_left (Real.log_le_log hpos1 hsq_le) (hc j)]
        have hsub : (∑ j : Fin (m + 1), (c' j : EReal) *
            (ENNReal.log (ENNReal.ofReal (‖z j - x j‖ ^ 2)) : EReal)) - (C : EReal) ≤
            (∑ j : Fin (m + 1), (c j : EReal) *
              (ENNReal.log (ENNReal.ofReal (‖z j - a j‖ ^ 2)) : EReal)) + ((-M : ℝ) : EReal) := by
          rw [sub_eq_add_neg, ← EReal.coe_neg]
          calc _ ≤ _ := add_le_add_left hsum_le _
            _ = _ := by rw [add_assoc, ← EReal.coe_add]; congr 2; dsimp only [C]; ring
        exact hsub.trans (add_le_add_right
          (hψ_bd z (hr₀U (ball_subset_ball (min_le_left _ _) hz))).1 _)
      exact ((skoda_lelong_integrable_eq_top (n := m + 1)).2.2 φD x c' C r hr
        (fun j ↦ by dsimp only [c']; split_ifs with h <;> [exact hno j h; exact zero_lt_one])
        hlb).2 hx
  refine ⟨hcosupp, fun j ↦ ⟨fun hsub ↦ ?_, fun hcj z hz ↦ (hcosupp z).2 ⟨j, hz, hcj⟩⟩, hvan⟩
  let x₀ : Fin n → ℂ := Function.update (fun k ↦ a k + 1) j (a j)
  obtain ⟨k, hxk, hck⟩ := (hcosupp x₀).1 (hsub (by simp [x₀]))
  by_cases hkj : k = j
  · exact hkj ▸ hck
  · exfalso; simp [x₀, hkj] at hxk

/-- Plurisubharmonicity of the radial pole `c log ‖z‖²` on `ℂⁿ` for `c ≥ 0`. -/
theorem isPlurisubharmonicOn_const_mul_log_normSq {n : ℕ} [NeZero n] {c : ℝ} (hc : 0 ≤ c)
    (U : Set (Fin n → ℂ)) :
    Complex.IsPlurisubharmonicOn (fun z : Fin n → ℂ ↦
      (c : EReal) * (ENNReal.log (ENNReal.ofReal (‖z‖ ^ 2)) : EReal)) U := by
  have hlog_norm : Complex.IsPlurisubharmonicOn (fun z : Fin n → ℂ ↦
      (ENNReal.log (ENNReal.ofReal ‖z‖) : EReal)) univ := by
    have hsup : Complex.IsPlurisubharmonicOn (Finset.univ.sup' Finset.univ_nonempty
        fun i : Fin n ↦ fun z : Fin n → ℂ ↦ (ENNReal.log (ENNReal.ofReal ‖z i‖) : EReal)) univ :=
      Finset.sup'_induction Finset.univ_nonempty
        (fun i : Fin n ↦ fun z : Fin n → ℂ ↦ (ENNReal.log (ENNReal.ofReal ‖z i‖) : EReal))
        (p := fun u ↦ Complex.IsPlurisubharmonicOn u univ)
        (fun _ hu _ hv ↦ hu.sup hv) fun i _ ↦
        Complex.isPlurisubharmonicOn_log_ofReal_norm isOpen_univ
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i
            ).differentiable.differentiableOn
    refine hsup.congr fun z _ ↦ ?_
    have heval : (Finset.univ.sup' Finset.univ_nonempty
        fun i : Fin n ↦ fun w : Fin n → ℂ ↦ (ENNReal.log (ENNReal.ofReal ‖w i‖) : EReal)) z =
        Finset.univ.sup' Finset.univ_nonempty
          fun i : Fin n ↦ (ENNReal.log (ENNReal.ofReal ‖z i‖) : EReal) := by
      let F : Fin n → (Fin n → ℂ) → EReal := fun i w ↦ (ENNReal.log (ENNReal.ofReal ‖w i‖) : EReal)
      let G : (Fin n → ℂ) → EReal := fun w ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦ F j w
      have h1 : Finset.univ.sup' Finset.univ_nonempty F ≤ G :=
        Finset.sup'_le Finset.univ_nonempty F fun i hi w ↦
          Finset.le_sup' (f := fun j ↦ F j w) hi
      have h2 : G z ≤ (Finset.univ.sup' Finset.univ_nonempty F) z :=
        Finset.sup'_le Finset.univ_nonempty (fun j ↦ F j z) fun i hi ↦
          (Finset.le_sup' (f := F) hi) z
      exact le_antisymm (h1 z) h2
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n ↦ ‖z i‖)
      Finset.univ_nonempty
    have hzj₀ : ‖z‖ = ‖z j₀‖ :=
      le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ hj₀ i (Finset.mem_univ i))
        (norm_le_pi_norm z j₀)
    rw [heval, hzj₀]
    exact le_antisymm
      (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
        ENNReal.log_monotone (ENNReal.ofReal_le_ofReal (hj₀ i (Finset.mem_univ i))))
      (Finset.le_sup' (f := fun j : Fin n ↦ (ENNReal.log (ENNReal.ofReal ‖z j‖) : EReal))
        (Finset.mem_univ j₀))
  refine ((hlog_norm.mono (subset_univ U)).const_mul
    (by positivity : (0 : ℝ) ≤ 2 * c)).congr fun z _ ↦ ?_
  by_cases hz : z = 0
  · simp only [hz, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero, ENNReal.log_zero]
    by_cases hc0 : c = 0
    · simp [hc0]
    · have hcp : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      rw [EReal.coe_mul_bot_of_pos (by positivity), EReal.coe_mul_bot_of_pos hcp]
  · have hp : 0 < ‖z‖ := norm_pos_iff.2 hz; dsimp only
    rw [ENNReal.log_ofReal_of_pos hp, ENNReal.log_ofReal_of_pos (sq_pos_of_pos hp),
      Real.log_pow, ← EReal.coe_mul, ← EReal.coe_mul]; congr 1; push_cast; ring

/-- Closed `0`-binder realization of the exact Skoda thresholds on `ℂ²`:
radial poles `c log ‖z‖²` have exact Lelong number `c`, trivial multiplier ideal for
`c = 1/2` and `c = 3/2` (`1 ≤ 3/2 < 2`, demonstrating sharpness of the `< 1` threshold), and
non-trivial cosupport with vanishing stalk at `0` for `c = 2 = dim ℂ²`. -/
theorem logNormSq_skoda_threshold_realization :
    let φ : ℝ → (Fin 2 → ℂ) → EReal := fun c z ↦
      (c : EReal) * (ENNReal.log (ENNReal.ofReal (‖z‖ ^ 2)) : EReal)
    pshLelongNumber (φ (1 / 2)) 0 = ((1 / 2 : ℝ) : EReal) ∧
    (0 : Fin 2 → ℂ) ∉ (pshMultiplierIdeal (n := 2) (φ (1 / 2))).cosupport ∧
    pshLelongNumber (φ (3 / 2)) 0 = ((3 / 2 : ℝ) : EReal) ∧
    (0 : Fin 2 → ℂ) ∉ (pshMultiplierIdeal (n := 2) (φ (3 / 2))).cosupport ∧
    pshLelongNumber (φ 2) 0 = (2 : EReal) ∧
    (0 : Fin 2 → ℂ) ∈ (pshMultiplierIdeal (n := 2) (φ 2)).cosupport ∧
    (∀ g ∈ (pshMultiplierIdeal (n := 2) (φ 2)).stalk 0, g 0 = 0) := by
  intro φ
  have hlel (c : ℝ) : pshLelongNumber (φ c) 0 = (c : EReal) := by
    simpa [φ] using pshLelongNumber_const_mul_log_normSq (V := Fin 2 → ℂ) (0 : Fin 2 → ℂ) c
  have htriv (c : ℝ) (hc : c < 2) :
      (0 : Fin 2 → ℂ) ∉ (pshMultiplierIdeal (n := 2) (φ c)).cosupport :=
    ((skoda_lelong_integrable_eq_top (n := 2)).1 (φ c) 0 c 0 1 zero_lt_one (by norm_num; exact hc)
      fun z _ ↦ by simp [φ]).2
  have hsk2 := skoda_lelong_nonintegrable_mem_maxIdeal (n := 2) zero_lt_one
    (isPlurisubharmonicOn_const_mul_log_normSq (c := 2) (by norm_num) _)
    (by rw [hlel 2]; exact le_rfl)
  exact ⟨hlel (1 / 2), htriv (1 / 2) (by norm_num), hlel (3 / 2), htriv (3 / 2) (by norm_num),
    hlel 2, hsk2.2, hsk2.1⟩

/-- Closed `0`-binder realization of the non-klt divisor component threshold on `ℂ²`:
for `D = (1/2) [z₀ = 0] + 1 [z₁ = 0]`, the klt component `{z₀ = 0}` is NOT contained in
`V(ℐ(φ_D))`, whereas the log-canonical component `{z₁ = 0}` IS contained in `V(ℐ(φ_D))` with
vanishing stalk along `{z₁ = 0}`. -/
theorem sncDivisor_nonKlt_threshold_realization :
    let c : Fin 2 → ℝ := ![1 / 2, 1]
    let φD : (Fin 2 → ℂ) → EReal := fun z ↦
      (∑ j : Fin 2, (c j : EReal) * (ENNReal.log (ENNReal.ofReal (‖z j - 0‖ ^ 2)) : EReal)) +
        ((0 : ℝ) : EReal)
    ¬ ({z : Fin 2 → ℂ | z 0 = 0} ⊆ (pshMultiplierIdeal (n := 2) φD).cosupport) ∧
    ({z : Fin 2 → ℂ | z 1 = 0} ⊆ (pshMultiplierIdeal (n := 2) φD).cosupport) ∧
    (∀ x : Fin 2 → ℂ, x 1 = 0 → ∀ g ∈ (pshMultiplierIdeal (n := 2) φD).stalk x, g x = 0) := by
  intro c φD
  have hcrit := nonKltDivisorComponent_criterion c
    (fun j ↦ by fin_cases j <;> norm_num [c]) (fun _ ↦ (0 : ℂ)) (ψ := fun _ ↦ 0)
    (fun x ↦ ⟨univ, univ_mem, 0, fun _ _ ↦ ⟨by simp, by simp⟩⟩)
  exact ⟨fun h ↦ by have := (hcrit.2.1 0).1 h; norm_num [c] at this,
    (hcrit.2.1 1).2 (by norm_num [c]), hcrit.2.2 1 (by norm_num [c])⟩

end NonKltDivisorsAndRealizations

end PaperLib.AlgebraicGeometry.Positivity.ComplexVanishing
