/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.GenericChaining.Basic
public import PaperLib.Probability.GenericChaining.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Measure.Real

/-!
# Pointwise Ball-Mass Functionals and Measure-Generated Admissible Chains

Foundational pointwise Fernique–Talagrand ball-mass functional, joint measurability, ambient
measure restriction onto finite subsets via measurable nearest-point projection, and single-metric
measure-generated pointwise admissible chains.

## Main declarations

* **Metric separability**: `SeparableFor`, `separableFor_def`, `separableFor_iff`,
  `SeparableFor.subset`, `separableFor_dist_iff_separableSpace`.
* **Pointwise ball-mass functional**: `pointwiseBallMassFunctional`,
  `pointwiseBallMassFunctional_def`, `pointwiseBallMassFunctional_apply`,
  `pointwiseBallMassFunctional_eq_zero_of_dist_nonpos`,
  `pointwiseBallMassFunctional_eq_zero_of_dist_eq_zero`,
  `IsPseudoQuasiMetric.pointwiseBallMassFunctional_self`,
  `pointwiseBallMassFunctional_mono_measure`, `pointwiseBallMassFunctional_const_mul`.
* **Measurability**: `measurableSet_quasiClosedBall`, `measurable_measure_quasiClosedBall`,
  `measurable_pointwiseBallMassFunctional`.
* **Ambient measure restriction**: `exists_probMeasure_finset_ball_mass_le`.
* **Pointwise measure-generated admissible chains**: `pointwiseChainConst`,
  `pointwiseChainConst_def`, `pointwiseChainConst_pos`, `exists_admissibleSeq_pointwise_le`.
-/

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Separability for General Distance Functions -/

section SeparableFor

/-- A space `T` is separable for a distance function `d : T → T → ℝ` if there exists a countable
subset `D` coming arbitrarily close to every point of `T`. -/
@[expose] public def SeparableFor {T : Type*} (d : T → T → ℝ) : Prop :=
  ∃ D : Set T, D.Countable ∧ ∀ t : T, ∀ ε > 0, ∃ s ∈ D, d t s < ε

public lemma separableFor_def {T : Type*} (d : T → T → ℝ) :
    SeparableFor d = (∃ D : Set T, D.Countable ∧ ∀ t : T, ∀ ε > 0, ∃ s ∈ D, d t s < ε) := rfl

public theorem separableFor_iff {T : Type*} {d : T → T → ℝ} :
    SeparableFor d ↔ ∃ D : Set T, D.Countable ∧ ∀ t : T, ∀ ε > 0, ∃ s ∈ D, d t s < ε := Iff.rfl

/-- Subset hereditary separability for any pseudo-`K`-quasimetric: every `H : Set T` admits a
countable subset `D ⊆ H` that is `d`-dense in `H`. -/
public theorem SeparableFor.subset {T : Type*} {d : T → T → ℝ} {K : ℝ}
    (hsep : SeparableFor d) (hd : IsPseudoQuasiMetric d K) (H : Set T) :
    ∃ D : Set T, D.Countable ∧ D ⊆ H ∧ ∀ t ∈ H, ∀ ε > 0, ∃ s ∈ D, d t s < ε := by
  classical
  rcases H.eq_empty_or_nonempty with rfl | ⟨h₀, hh₀⟩
  · exact ⟨∅, countable_empty, Subset.rfl, fun _ hx ↦ hx.elim⟩
  obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ := hsep
  have : Countable D₀ := hD₀_cnt.to_subtype
  let pick : D₀ × ℕ → T := fun p ↦
    if h : ∃ s ∈ H, d p.1.1 s < 1 / ((p.2 : ℝ) + 1) then h.choose else h₀
  refine ⟨Set.range pick, countable_range pick, fun _ ⟨p, hp⟩ ↦ ?_, fun t ht ε hε ↦ ?_⟩
  · subst hp; dsimp only [pick]; split_ifs with h <;> [exact h.choose_spec.1; exact hh₀]
  · obtain ⟨k, hk⟩ := exists_nat_gt ((2 * K) / ε)
    have hKpos : 0 < K := hd.pos_const
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hδ : 2 * K * (1 / ((k : ℝ) + 1)) < ε := by
      rw [mul_one_div, div_lt_iff₀ hk_pos]
      exact ((div_lt_iff₀ hε).mp (hk.trans (by linarith))).trans_eq (mul_comm _ _)
    obtain ⟨u, hu, htu⟩ := hD₀_dense t (1 / ((k : ℝ) + 1)) (by positivity)
    have hex : ∃ s ∈ H, d u s < 1 / ((k : ℝ) + 1) := ⟨t, ht, by rwa [hd.symm]⟩
    have hus : d u (pick (⟨u, hu⟩, k)) < 1 / ((k : ℝ) + 1) := by
      simpa only [pick, hex, ↓reduceDIte] using hex.choose_spec.2
    exact ⟨pick (⟨u, hu⟩, k), Set.mem_range_self _, (hd.triangle _ _ _).trans_lt <|
      (mul_lt_mul_of_pos_left (add_lt_add htu hus) hKpos).trans (by linarith)⟩

/-- For a pseudometric space, `SeparableFor dist` coincides with
`TopologicalSpace.SeparableSpace`. -/
public theorem separableFor_dist_iff_separableSpace {T : Type*} [PseudoMetricSpace T] :
    SeparableFor (dist : T → T → ℝ) ↔ TopologicalSpace.SeparableSpace T :=
  ⟨fun ⟨D, hD, hd⟩ ↦ ⟨⟨D, hD, Metric.dense_iff.mpr fun t ε hε ↦
      let ⟨s, hs, hts⟩ := hd t ε hε; ⟨s, by simpa [Metric.mem_ball, dist_comm] using hts, hs⟩⟩⟩,
   fun _ ↦ let ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense T
      ⟨D, hD, fun t ε hε ↦ let ⟨s, hb, hs⟩ := Metric.dense_iff.mp hd t ε hε
        ⟨s, hs, by simpa [Metric.mem_ball, dist_comm] using hb⟩⟩⟩

end SeparableFor

/-! ### 2. Pointwise Ball-Mass Functional and Measurability -/

section BallMassFunctional

private lemma setLIntegral_Ioc_mul_left (f : ℝ → ℝ≥0∞) {c : ℝ} (hc : 0 < c) (a : ℝ) :
    (∫⁻ r in Set.Ioc 0 (c * a), f r) = ENNReal.ofReal c * ∫⁻ u in Set.Ioc 0 a, f (c * u) := by
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
  have hvol : ENNReal.ofReal c • Measure.map (MeasurableEquiv.mulLeft₀ c hc.ne') volume =
      volume := by
    simpa [abs_of_pos hc] using Real.smul_map_volume_mul_left hc.ne'
  conv_lhs => rw [← hvol]
  rw [lintegral_smul_measure, lintegral_map_equiv]
  refine congr_arg _ (lintegral_congr fun u ↦ ?_)
  change Set.indicator (Set.Ioc 0 (c * a)) f (c * u) = Set.indicator (Set.Ioc 0 a) (f <| c * ·) u
  have hmem : c * u ∈ Set.Ioc 0 (c * a) ↔ u ∈ Set.Ioc 0 a := by
    simp only [Set.mem_Ioc, mul_pos_iff_of_pos_left hc, mul_le_mul_iff_right₀ hc]
  by_cases hu : u ∈ Set.Ioc 0 a <;>
    simp [Set.indicator_of_mem, Set.indicator_of_notMem, hu, hmem.mpr, mt hmem.mp]

/-- Pointwise Fernique–Talagrand ball-mass functional of order `α` anchored at `t₀` with respect to
measure `μ` and distance `d`. -/
@[expose] public noncomputable def pointwiseBallMassFunctional {T : Type*} [MeasurableSpace T]
    (μ : Measure T) (d : T → T → ℝ) (α : ℝ) (t₀ t : T) : ℝ≥0∞ :=
  ∫⁻ r in Set.Ioc 0 (4 * d t t₀),
    ((ENNReal.log (μ (quasiClosedBall d t r))⁻¹).toENNReal) ^ (1 / α)

public lemma pointwiseBallMassFunctional_def {T : Type*} [MeasurableSpace T]
    (μ : Measure T) (d : T → T → ℝ) (α : ℝ) (t₀ : T) :
    pointwiseBallMassFunctional μ d α t₀ = fun t ↦
      ∫⁻ r in Set.Ioc 0 (4 * d t t₀),
        ((ENNReal.log (μ (quasiClosedBall d t r))⁻¹).toENNReal) ^ (1 / α) := rfl

public lemma pointwiseBallMassFunctional_apply {T : Type*} [MeasurableSpace T]
    (μ : Measure T) (d : T → T → ℝ) (α : ℝ) (t₀ t : T) :
    pointwiseBallMassFunctional μ d α t₀ t =
      ∫⁻ r in Set.Ioc 0 (4 * d t t₀),
        ((ENNReal.log (μ (quasiClosedBall d t r))⁻¹).toENNReal) ^ (1 / α) := rfl

@[simp] public theorem pointwiseBallMassFunctional_eq_zero_of_dist_nonpos
    {T : Type*} [MeasurableSpace T] (μ : Measure T) (d : T → T → ℝ) (α : ℝ) {t₀ t : T}
    (ht : d t t₀ ≤ 0) :
    pointwiseBallMassFunctional μ d α t₀ t = 0 := by
  rw [pointwiseBallMassFunctional_apply, Set.Ioc_eq_empty_of_le (by linarith), setLIntegral_empty]

public theorem pointwiseBallMassFunctional_eq_zero_of_dist_eq_zero
    {T : Type*} [MeasurableSpace T] (μ : Measure T) (d : T → T → ℝ) (α : ℝ) {t₀ t : T}
    (ht : d t t₀ ≤ 0) :
    pointwiseBallMassFunctional μ d α t₀ t = 0 :=
  pointwiseBallMassFunctional_eq_zero_of_dist_nonpos μ d α ht

public theorem IsPseudoQuasiMetric.pointwiseBallMassFunctional_self
    {T : Type*} [MeasurableSpace T] {d : T → T → ℝ} {K : ℝ} (hd : IsPseudoQuasiMetric d K)
    (μ : Measure T) (α : ℝ) (t₀ : T) :
    pointwiseBallMassFunctional μ d α t₀ t₀ = 0 :=
  pointwiseBallMassFunctional_eq_zero_of_dist_nonpos μ d α (hd.self t₀).le

/-- Antitonicity of `pointwiseBallMassFunctional` in the ambient measure (`μ₁ ≤ μ₂` implies smaller
ball-mass functional for `0 ≤ α`). -/
public theorem pointwiseBallMassFunctional_mono_measure {T : Type*} [MeasurableSpace T]
    {μ₁ μ₂ : Measure T} (hμ : μ₁ ≤ μ₂) (d : T → T → ℝ) {α : ℝ} (hα : 0 ≤ α) (t₀ t : T) :
    pointwiseBallMassFunctional μ₂ d α t₀ t ≤ pointwiseBallMassFunctional μ₁ d α t₀ t :=
  setLIntegral_mono' measurableSet_Ioc fun _ _ ↦ ENNReal.rpow_le_rpow
    (EReal.toENNReal_le_toENNReal <| ENNReal.log_le_log <| ENNReal.inv_le_inv.mpr (hμ _))
    (one_div_nonneg.mpr hα)

/-- Positive homogeneity of `pointwiseBallMassFunctional` under positive scaling `c * d`. -/
public theorem pointwiseBallMassFunctional_const_mul {T : Type*} [MeasurableSpace T]
    (μ : Measure T) (d : T → T → ℝ) (α : ℝ) (t₀ t : T) {c : ℝ} (hc : 0 < c) :
    pointwiseBallMassFunctional μ (fun x y ↦ c * d x y) α t₀ t =
      ENNReal.ofReal c * pointwiseBallMassFunctional μ d α t₀ t := by
  rw [pointwiseBallMassFunctional_apply, pointwiseBallMassFunctional_apply,
    show 4 * (c * d t t₀) = c * (4 * d t t₀) by ring, setLIntegral_Ioc_mul_left _ hc]
  refine congr_arg _ (setLIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_)
  have hball : quasiClosedBall (fun x y ↦ c * d x y) t (c * u) = quasiClosedBall d t u := by
    ext y; simp only [mem_quasiClosedBall, mul_le_mul_iff_right₀ hc]
  rw [hball]

/-- Measurability of the closed quasiball `quasiClosedBall d t r` when `d` is jointly
measurable. -/
public theorem measurableSet_quasiClosedBall {T : Type*} [MeasurableSpace T]
    {d : T → T → ℝ} (hd : Measurable (Function.uncurry d)) (t : T) (r : ℝ) :
    MeasurableSet (quasiClosedBall d t r) := by
  have hpre : quasiClosedBall d t r = (fun s ↦ d t s) ⁻¹' Set.Iic r := by
    ext s; simp [mem_quasiClosedBall]
  rw [hpre]
  exact measurableSet_Iic.preimage (hd.comp (measurable_const.prodMk measurable_id))

/-- Joint measurability of `(t, r) ↦ μ (quasiClosedBall d t r)` when `d` is jointly measurable and
`μ` is `SFinite`. -/
public theorem measurable_measure_quasiClosedBall {T : Type*} [MeasurableSpace T]
    {μ : Measure T} [SFinite μ] {d : T → T → ℝ} (hd : Measurable (Function.uncurry d)) :
    Measurable (fun p : T × ℝ ↦ μ (quasiClosedBall d p.1 p.2)) := by
  let E : Set (T × (T × ℝ)) := {q | d q.2.1 q.1 ≤ q.2.2}
  have hE_eq : E = (fun q : T × (T × ℝ) ↦ d q.2.1 q.1 - q.2.2) ⁻¹' Set.Iic 0 := by
    ext q; simp [E]
  have hE : MeasurableSet E := hE_eq ▸ measurableSet_Iic.preimage
    ((hd.comp (measurable_snd.fst.prodMk measurable_fst)).sub measurable_snd.snd)
  have hmeas : Measurable (fun p : T × ℝ ↦ ∫⁻ s : T, E.indicator 1 (s, p) ∂μ) :=
    (Measurable.indicator measurable_const hE).lintegral_prod_left'
  have heq : (fun p : T × ℝ ↦ μ (quasiClosedBall d p.1 p.2)) =
      fun p : T × ℝ ↦ ∫⁻ s : T, E.indicator (fun _ ↦ 1) (s, p) ∂μ := funext fun p ↦ by
    have hind : (fun s : T ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (s, p)) =
        (quasiClosedBall d p.1 p.2).indicator (fun _ ↦ 1) := by
      ext s; by_cases hs : d p.1 s ≤ p.2 <;> simp [E, hs, mem_quasiClosedBall]
    rw [hind, lintegral_indicator (measurableSet_quasiClosedBall hd p.1 p.2), setLIntegral_const,
      one_mul]
  exact heq ▸ hmeas

/-- Measurability of `pointwiseBallMassFunctional μ d α t₀` when `d` is jointly measurable and `μ`
is `SFinite`. -/
public theorem measurable_pointwiseBallMassFunctional {T : Type*} [MeasurableSpace T]
    {μ : Measure T} [SFinite μ] {d : T → T → ℝ} (hd : Measurable (Function.uncurry d))
    (α : ℝ) (t₀ : T) :
    Measurable (pointwiseBallMassFunctional μ d α t₀) := by
  let S : Set (T × ℝ) := {p | 0 < p.2 ∧ p.2 ≤ 4 * d p.1 t₀}
  have hS_eq : S = (Prod.snd ⁻¹' Set.Ioi (0 : ℝ)) ∩
      ((fun p : T × ℝ ↦ 4 * d p.1 t₀ - p.2) ⁻¹' Set.Ici (0 : ℝ)) := by
    ext p; simp [S, sub_nonneg]
  have hS : MeasurableSet S := hS_eq ▸ (measurableSet_Ioi.preimage measurable_snd).inter
    (measurableSet_Ici.preimage
      ((measurable_const.mul (hd.comp (measurable_fst.prodMk measurable_const))).sub
        measurable_snd))
  have hQ : Measurable (fun p : T × ℝ ↦ S.indicator
      (fun p ↦ ((ENNReal.log (μ (quasiClosedBall d p.1 p.2))⁻¹).toENNReal) ^ (1 / α)) p) :=
    (ENNReal.continuous_rpow_const.measurable.comp
      (measurable_measure_quasiClosedBall hd).inv.ennreal_log.ereal_toENNReal).indicator hS
  have heq : pointwiseBallMassFunctional μ d α t₀ = fun t ↦ ∫⁻ r : ℝ,
      S.indicator (fun p ↦ ((ENNReal.log (μ (quasiClosedBall d p.1 p.2))⁻¹).toENNReal) ^ (1 / α))
        (t, r) := funext fun t ↦ by
    rw [pointwiseBallMassFunctional_apply, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun r ↦ ?_
    simp only [S, Set.indicator_apply, Set.mem_Ioc, Set.mem_ofPred_eq]
  exact heq ▸ hQ.lintegral_prod_right' (ν := volume)

end BallMassFunctional

/-! ### 3. Ambient Measure Restriction onto Finite Sets -/

section AmbientRestriction

private lemma rpow_add_le_cr_const (a b : ℝ≥0∞) {p : ℝ} (hp : 0 ≤ p) :
    (a + b) ^ p ≤ ENNReal.ofReal (max 1 ((2 : ℝ) ^ (p - 1))) * (a ^ p + b ^ p) := by
  rcases le_or_gt p 1 with hp1 | hp1
  · rw [max_eq_left (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)),
      ENNReal.ofReal_one, one_mul]
    exact ENNReal.rpow_add_le_add_rpow a b hp hp1
  · rw [max_eq_right (Real.one_le_rpow one_le_two (by linarith)),
      ← ENNReal.ofReal_rpow_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    exact ENNReal.rpow_add_le_mul_rpow_add_rpow a b hp1.le

private lemma eReal_toENNReal_log_two_add (x : ℝ≥0∞) :
    (ENNReal.log 2 + ENNReal.log x⁻¹).toENNReal ≤
      (ENNReal.log x⁻¹).toENNReal + ENNReal.ofReal (Real.log 2) := by
  refine EReal.toENNReal_add_le.trans_eq ?_
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
  rw [h2, ENNReal.log_ofReal_of_pos zero_lt_two, EReal.real_coe_toENNReal, add_comm]

private lemma exists_measurable_nearestPoint_map {T : Type*} [MeasurableSpace T]
    {d : T → T → ℝ} (hd_meas : Measurable (Function.uncurry d)) {K : Finset T} (hK : K.Nonempty) :
    ∃ q : T → T, Measurable q ∧ (∀ s, q s ∈ K) ∧ ∀ s, ∀ t ∈ K, d s (q s) ≤ d s t := by
  classical
  let e : K ≃ Fin K.card := K.equivFin
  let k : Fin K.card → T := fun i ↦ (e.symm i).1
  have h_ex : ∀ s : T, ∃ i : ℕ, ∃ hi : i < K.card,
      ∀ m : Fin K.card, d s (k ⟨i, hi⟩) ≤ d s (k m) := fun s ↦ by
    obtain ⟨m₀, _, hm₀⟩ := Finset.univ.exists_min_image (fun m ↦ d s (k m))
      ⟨⟨0, Finset.card_pos.mpr hK⟩, Finset.mem_univ _⟩
    exact ⟨m₀.1, m₀.2, fun m ↦ hm₀ m (Finset.mem_univ m)⟩
  let imin : T → Fin K.card := fun s ↦ ⟨Nat.find (h_ex s), (Nat.find_spec (h_ex s)).1⟩
  let C : Fin K.card → Set T := fun i ↦
    {s : T | (∀ m < i, d s (k i) < d s (k m)) ∧ ∀ m : Fin K.card, d s (k i) ≤ d s (k m)}
  have hC_meas : ∀ i, MeasurableSet (C i) := fun i ↦ by
    have hm : ∀ m : Fin K.card, Measurable (fun s ↦ d s (k m)) := fun m ↦
      hd_meas.comp (measurable_id.prodMk measurable_const)
    have h1 : MeasurableSet (⋂ m : Fin K.card,
        {s : T | m < i → d s (k i) < d s (k m)}) := MeasurableSet.iInter fun m ↦ by
      by_cases hmi : m < i
      · exact (measurableSet_lt (hm i) (hm m)).congr (by ext s; simp [hmi])
      · exact MeasurableSet.univ.congr (by ext s; simp [hmi])
    have h2 : MeasurableSet (⋂ m : Fin K.card, {s : T | d s (k i) ≤ d s (k m)}) :=
      MeasurableSet.iInter fun m ↦ measurableSet_le (hm i) (hm m)
    exact (h1.inter h2).congr (by ext s; simp [C])
  have hC_mem : ∀ s, s ∈ C (imin s) := fun s ↦ ⟨fun m hm ↦ by
    have hnot := Nat.find_min (h_ex s) (m := m.1) hm; push Not at hnot
    obtain ⟨m', hm'⟩ := hnot m.2; exact ((Nat.find_spec (h_ex s)).2 m').trans_lt hm',
    (Nat.find_spec (h_ex s)).2⟩
  refine ⟨fun s ↦ k (imin s), fun A _ ↦ ?_, fun s ↦ (e.symm (imin s)).2, fun s t ht ↦ ?_⟩
  · have hpre : (fun s ↦ k (imin s)) ⁻¹' A = ⋃ i : Fin K.card, if k i ∈ A then C i else ∅ := by
      ext s; simp only [Set.mem_preimage, Set.mem_iUnion]
      refine ⟨fun hs ↦ ⟨imin s, by simp [hs, hC_mem s]⟩, fun ⟨i, hi⟩ ↦ ?_⟩
      split_ifs at hi with hkA; swap; · exact hi.elim
      have heq : i = imin s := by
        rcases lt_trichotomy i (imin s) with hlt | rfl | hgt
        · exact absurd ((hC_mem s).1 i hlt) (not_lt_of_ge (hi.2 (imin s)))
        · rfl
        · exact absurd (hi.1 (imin s) hgt) (not_lt_of_ge ((hC_mem s).2 i))
      rwa [← heq]
    rw [hpre]
    exact MeasurableSet.iUnion fun i ↦ by split_ifs <;> [exact hC_meas i; exact MeasurableSet.empty]
  · simpa [k] using (Nat.find_spec (h_ex s)).2 (e ⟨t, ht⟩)

/-- **Ambient measure restriction onto finite sets**: transfers any ambient probability measure `μ`
to a probability measure `μ_K` supported on a finite set `K` (`t₀ ∈ K`) with an atom `≥ 1/2` at
`t₀`, preserving ambient ball masses up to radius doubling and controlling the restricted
ball-mass functional. -/
public theorem exists_probMeasure_finset_ball_mass_le {T : Type*} [MeasurableSpace T]
    {μ : Measure T} [IsProbabilityMeasure μ] {d : T → T → ℝ}
    (hd : IsPseudoQuasiMetric d 1) (hd_meas : Measurable (Function.uncurry d))
    {α : ℝ} (hα : 0 < α) {K : Finset T} {t₀ : T} (ht₀ : t₀ ∈ K) :
    ∃ μ_K : Measure T,
      IsProbabilityMeasure μ_K ∧ (1 / 2 : ℝ≥0∞) ≤ μ_K {t₀} ∧
      (∀ A : Set T, MeasurableSet A → μ_K A = μ_K (A ∩ K)) ∧
      (∀ t ∈ K, ∀ r ≥ 0, (1 / 2 : ℝ≥0∞) * μ (quasiClosedBall d t r) ≤
        μ_K (quasiClosedBallOn d (K : Set T) t (2 * r))) ∧
      (∀ t ∈ K, pointwiseBallMassFunctional μ_K d α t₀ t ≤
        ENNReal.ofReal (2 * max 1 ((2 : ℝ) ^ (1 / α - 1))) *
            pointwiseBallMassFunctional μ d α t₀ t +
          ENNReal.ofReal (4 * max 1 ((2 : ℝ) ^ (1 / α - 1)) * (Real.log 2) ^ (1 / α) *
            d t t₀)) := by
  obtain ⟨q, hq_meas, hq_mem, hq_min⟩ := exists_measurable_nearestPoint_map hd_meas ⟨t₀, ht₀⟩
  let μ_K : Measure T := (1 / 2 : ℝ≥0∞) • Measure.dirac t₀ + (1 / 2 : ℝ≥0∞) • μ.map q
  have hprob : IsProbabilityMeasure μ_K := ⟨by
    simp only [μ_K, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      Measure.map_apply hq_meas MeasurableSet.univ, Set.preimage_univ]
    exact ENNReal.add_halves 1⟩
  have hdirac_t0 : (1 / 2 : ℝ≥0∞) ≤ μ_K {t₀} := by
    simp only [μ_K, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_singleton t₀), mul_one]; exact le_self_add
  have hsupp : ∀ A : Set T, MeasurableSet A → μ_K A = μ_K (A ∩ K) := fun A hA ↦ by
    refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
    simp only [μ_K, add_apply, smul_apply, smul_eq_mul]
    refine add_le_add (mul_le_mul_right ?_ _) (mul_le_mul_right ?_ _)
    · by_cases ht₀A : t₀ ∈ A
      · rw [Measure.dirac_apply_of_mem ht₀A, Measure.dirac_apply_of_mem (s := A ∩ K) ⟨ht₀A, ht₀⟩]
      · rw [Measure.dirac_apply' _ hA, Set.indicator_of_notMem ht₀A]; exact bot_le
    · rw [Measure.map_apply hq_meas hA, ← measure_toMeasurable (A ∩ K),
        Measure.map_apply hq_meas (measurableSet_toMeasurable _ _)]
      refine measure_mono fun s (hs : q s ∈ A) ↦ ?_
      have hmem : q s ∈ A ∩ K := ⟨hs, hq_mem s⟩
      exact subset_toMeasurable (μ.map q) (A ∩ K) hmem
  have hball : ∀ t ∈ K, ∀ r ≥ 0, (1 / 2 : ℝ≥0∞) * μ (quasiClosedBall d t r) ≤
      μ_K (quasiClosedBallOn d (K : Set T) t (2 * r)) := fun t ht r _ ↦ by
    have hsub : quasiClosedBall d t r ⊆ q ⁻¹' quasiClosedBallOn d (K : Set T) t (2 * r) :=
      fun s hs ↦ mem_quasiClosedBallOn.mpr ⟨hq_mem s, by
        have hts := mem_quasiClosedBall.mp hs
        have hsq : d s (q s) ≤ r := (hq_min s t ht).trans (hd.symm s t ▸ hts)
        linarith [hd.triangle t s (q s)]⟩
    refine (mul_le_mul_right (measure_mono hsub) _).trans ?_
    refine (mul_le_mul_right (Measure.le_map_apply hq_meas.aemeasurable _) _).trans ?_
    rw [add_apply, smul_apply, smul_eq_mul]; exact le_add_self
  refine ⟨μ_K, hprob, hdirac_t0, hsupp, hball, fun t ht ↦ ?_⟩
  set p : ℝ := 1 / α; have hp_pos : 0 < p := one_div_pos.mpr hα
  set c₀ : ℝ := max 1 ((2 : ℝ) ^ (p - 1))
  have hc₀_pos : 0 < c₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [pointwiseBallMassFunctional_apply, pointwiseBallMassFunctional_apply,
    show 4 * d t t₀ = 2 * (2 * d t t₀) by ring, setLIntegral_Ioc_mul_left _ zero_lt_two,
    ENNReal.ofReal_ofNat]
  have hpt : ∀ u ∈ Set.Ioc 0 (2 * d t t₀),
      ((ENNReal.log (μ_K (quasiClosedBall d t (2 * u)))⁻¹).toENNReal) ^ p ≤
        ENNReal.ofReal c₀ * (((ENNReal.log (μ (quasiClosedBall d t u))⁻¹).toENNReal) ^ p +
          ENNReal.ofReal ((Real.log 2) ^ p)) := fun u hu ↦ by
    have hinv : (μ_K (quasiClosedBall d t (2 * u)))⁻¹ ≤ 2 * (μ (quasiClosedBall d t u))⁻¹ := by
      refine (ENNReal.inv_le_inv.mpr ((hball t ht u hu.1.le).trans
        (measure_mono (quasiClosedBallOn_subset_quasiClosedBall _ _ _ _)))).trans_eq ?_
      rw [ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), one_div, inv_inv]
    have hlog_le : (ENNReal.log (μ_K (quasiClosedBall d t (2 * u)))⁻¹).toENNReal ≤
        (ENNReal.log (μ (quasiClosedBall d t u))⁻¹).toENNReal + ENNReal.ofReal (Real.log 2) := by
      refine (EReal.toENNReal_le_toENNReal (ENNReal.log_le_log hinv)).trans ?_
      rw [ENNReal.log_mul_add]; exact eReal_toENNReal_log_two_add _
    exact (ENNReal.rpow_le_rpow hlog_le hp_pos.le).trans <|
      (rpow_add_le_cr_const _ _ hp_pos.le).trans_eq
        (by rw [ENNReal.ofReal_rpow_of_nonneg hlog2_pos.le hp_pos.le])
  have hint_le : ∫⁻ u in Set.Ioc 0 (2 * d t t₀),
        ((ENNReal.log (μ_K (quasiClosedBall d t (2 * u)))⁻¹).toENNReal) ^ p ≤
      ENNReal.ofReal c₀ * ((∫⁻ u in Set.Ioc 0 (4 * d t t₀),
          ((ENNReal.log (μ (quasiClosedBall d t u))⁻¹).toENNReal) ^ p) +
        ENNReal.ofReal ((Real.log 2) ^ p * (2 * d t t₀))) := by
    refine (setLIntegral_mono' measurableSet_Ioc hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ measurable_const,
      setLIntegral_const]
    refine mul_le_mul_right (add_le_add (lintegral_mono_set
      (Set.Ioc_subset_Ioc_right (by linarith [hd.nonneg t t₀]))) ?_) _
    rw [Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (Real.rpow_nonneg hlog2_pos.le _)]
  refine (mul_le_mul_right hint_le _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity), mul_add,
    ← ENNReal.ofReal_mul (by positivity), show 2 * (2 * d t t₀) = 4 * d t t₀ by ring]
  simp only [p]; congr 2; ring

end AmbientRestriction

/-! ### 4. Pointwise Measure-Generated Admissible Chains -/

section MeasureChain

/-- Explicit constant (depending only on `α > 0`) for the pointwise measure-generated admissible
chain cost bound. -/
noncomputable def pointwiseChainConst (α : ℝ) : ℝ :=
  let c0 : ℝ := max 1 ((2 : ℝ) ^ (1 / α - 1))
  let kappa : ℝ := (2 : ℝ) ^ (1 + 1 / α) /
    ((Real.log 2) ^ (1 / α) * (1 - (2 : ℝ) ^ (-(1 / α))))
  max (2 * kappa * c0) (1 + 4 * kappa * c0 * (Real.log 2) ^ (1 / α))

lemma pointwiseChainConst_def (α : ℝ) :
    pointwiseChainConst α =
      max (2 * ((2 : ℝ) ^ (1 + 1 / α) /
            ((Real.log 2) ^ (1 / α) * (1 - (2 : ℝ) ^ (-(1 / α))))) *
          max 1 ((2 : ℝ) ^ (1 / α - 1)))
        (1 + 4 * ((2 : ℝ) ^ (1 + 1 / α) /
            ((Real.log 2) ^ (1 / α) * (1 - (2 : ℝ) ^ (-(1 / α))))) *
          max 1 ((2 : ℝ) ^ (1 / α - 1)) * (Real.log 2) ^ (1 / α)) := rfl

theorem pointwiseChainConst_pos {α : ℝ} (hα : 0 < α) : 0 < pointwiseChainConst α := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsub : 0 < 1 - (2 : ℝ) ^ (-(1 / α)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
      (neg_lt_zero.mpr (one_div_pos.mpr hα)))
  have hc0 : 0 < max 1 ((2 : ℝ) ^ (1 / α - 1)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [pointwiseChainConst_def]
  exact lt_of_lt_of_le (by positivity) (le_max_left _ _)

private noncomputable def greedyLoop {T : Type*} [DecidableEq T] (d : T → T → ℝ) (rad : T → ℝ) :
    ℕ → Finset T → Finset T
  | 0, _ => ∅
  | k + 1, rem => by
    classical
    exact if hr : rem.Nonempty then
      let s := Classical.choose (rem.exists_min_image rad hr)
      insert s (greedyLoop d rad k (rem.filter fun t ↦ rad t + rad s < d t s))
    else ∅

private lemma greedyLoop_inv {T : Type*} [DecidableEq T] {d : T → T → ℝ}
    (hd : IsPseudoQuasiMetric d 1) (rad : T → ℝ) (hrad : ∀ t, 0 ≤ rad t)
    (k : ℕ) (rem : Finset T) (hcard : rem.card ≤ k) :
    greedyLoop d rad k rem ⊆ rem ∧
    (∀ s₁ ∈ greedyLoop d rad k rem, ∀ s₂ ∈ greedyLoop d rad k rem, s₁ ≠ s₂ →
      rad s₁ + rad s₂ < d s₁ s₂) ∧
    (∀ t ∈ rem, ∃ s ∈ greedyLoop d rad k rem, rad s ≤ rad t ∧ d t s ≤ rad t + rad s) := by
  classical
  induction k generalizing rem with
  | zero =>
    have hE : rem = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst hE; simp [greedyLoop]
  | succ k ih =>
    by_cases hrem : rem.Nonempty
    · set s := Classical.choose (rem.exists_min_image rad hrem)
      have hs_spec : s ∈ rem ∧ ∀ t ∈ rem, rad s ≤ rad t :=
        Classical.choose_spec (rem.exists_min_image rad hrem)
      let rem' := rem.filter fun t ↦ rad t + rad s < d t s
      have hs_not : s ∉ rem' := by
        simp only [rem', Finset.mem_filter, not_and, not_lt]
        intro _; rw [hd.self]; linarith [hrad s]
      have hlt : rem'.card < rem.card := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,
          fun e ↦ hs_not (e ▸ hs_spec.1)⟩)
      obtain ⟨hsub, hsep, hcov⟩ := ih rem' (by omega)
      rw [show greedyLoop d rad (k + 1) rem = insert s (greedyLoop d rad k rem') by
        simp [greedyLoop, hrem, s, rem']]
      refine ⟨Finset.insert_subset_iff.mpr ⟨hs_spec.1, hsub.trans (Finset.filter_subset _ _)⟩,
        fun s₁ hs₁ s₂ hs₂ hne ↦ ?_, fun t ht ↦ ?_⟩
      · rcases Finset.mem_insert.mp hs₁ with rfl | h₁ <;>
          rcases Finset.mem_insert.mp hs₂ with rfl | h₂
        · exact (hne rfl).elim
        · rw [hd.symm, add_comm]; exact (Finset.mem_filter.mp (hsub h₂)).2
        · exact (Finset.mem_filter.mp (hsub h₁)).2
        · exact hsep s₁ h₁ s₂ h₂ hne
      · by_cases hc : rad t + rad s < d t s
        · obtain ⟨u, hu, hru, htu⟩ := hcov t (Finset.mem_filter.mpr ⟨ht, hc⟩)
          exact ⟨u, Finset.mem_insert_of_mem hu, hru, htu⟩
        · exact ⟨s, Finset.mem_insert_self s _, hs_spec.2 t ht, not_lt.mp hc⟩
    · have hE : rem = ∅ := Finset.not_nonempty_iff_eq_empty.mp hrem
      subst hE; simp [greedyLoop, hrem]

private lemma two_mul_pow_two_pow_le (n : ℕ) : 2 ^ (2 ^ n) + 2 ^ (2 ^ n) ≤ 2 ^ (2 ^ (n + 1)) := by
  rw [← two_mul, ← pow_succ']
  refine Nat.pow_le_pow_right (by decide) ?_
  have := Nat.one_le_pow n 2 (by decide); rw [pow_succ, mul_two]; omega

private lemma sbp_finite_ge {q : ℝ} (hq : 1 < q) {r : ℕ → ℝ} (hr_nn : ∀ n, 0 ≤ r n)
    (m : ℕ) (hm : r m = 0) :
    (1 - q⁻¹) * ∑ n ∈ Finset.range m, q ^ n * r n ≤
      ∑ n ∈ Finset.range m, q ^ n * (r n - r (n + 1)) := by
  have hq0 : q ≠ 0 := by linarith
  suffices ∑ n ∈ Finset.range m, q ^ n * (r n - r (n + 1)) =
      (1 - q⁻¹) * (∑ n ∈ Finset.range m, q ^ n * r n) + q⁻¹ * r 0 by
    rw [this]; exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr (by linarith)) (hr_nn 0))
  cases m with
  | zero => simp [hm]
  | succ k =>
    have h1 := Finset.sum_range_succ' (fun n ↦ q ^ n * r n) (k + 1)
    have h2 := Finset.sum_range_succ (fun n ↦ q ^ n * r n) (k + 1)
    rw [hm, mul_zero, add_zero] at h2; rw [pow_zero, one_mul] at h1
    have hshift : ∑ n ∈ Finset.range (k + 1), q ^ n * r (n + 1) =
        q⁻¹ * (∑ n ∈ Finset.range (k + 1), q ^ n * r n - r 0) := by
      rw [show ∑ n ∈ Finset.range (k + 1), q ^ n * r n - r 0 =
          ∑ n ∈ Finset.range (k + 1), q ^ (n + 1) * r (n + 1) by linarith, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [pow_succ']; field_simp [hq0]
    simp_rw [mul_sub, Finset.sum_sub_distrib]; rw [hshift]; ring

private noncomputable def greedyNetAdmissibleSeq {T : Type*} [DecidableEq T]
    (d : T → T → ℝ) (rad : ℕ → T → ℝ) (K : Finset T) (t₀ : T) : ℕ → Finset T :=
  let S₀ : ℕ → Finset T := Nat.rec {t₀} fun n prev ↦ prev ∪ greedyLoop d (rad n) K.card K
  fun k ↦ if k < K.card + 1 then S₀ k else K

private lemma greedyNetAdmissibleSeq_spec {T : Type*} [MeasurableSpace T] [DecidableEq T]
    {μ_K : Measure T} [hprob : IsProbabilityMeasure μ_K] {d : T → T → ℝ}
    (hd : IsPseudoQuasiMetric d 1) (hd_meas : Measurable (Function.uncurry d))
    {rad : ℕ → T → ℝ} (hrad_nn : ∀ n t, 0 ≤ rad n t)
    (hrad_mass : ∀ n t, ((2 : ℝ≥0∞) ^ (2 ^ n))⁻¹ ≤ μ_K (quasiClosedBall d t (rad n t)))
    {K : Finset T} {t₀ : T} (ht₀ : t₀ ∈ K) :
    let S := greedyNetAdmissibleSeq d rad K t₀
    IsAdmissibleSeq (K : Set T) S ∧ S 0 = {t₀} ∧
      (∀ k ≥ K.card + 1, S k = K) ∧
      ∀ t ∈ K, ∀ k ≥ 1,
        (⨅ s ∈ S k, ENNReal.ofReal (d t s)) ≤ ENNReal.ofReal (2 * rad (k - 1) t) := by
  let greedyNet : ℕ → Finset T := fun n ↦ greedyLoop d (rad n) K.card K
  have hnet_card : ∀ n, (greedyNet n).card ≤ 2 ^ (2 ^ n) := fun n ↦ by
    have hsep := (greedyLoop_inv hd (rad n) (hrad_nn n) K.card K le_rfl).2.1
    have hdisj : (greedyNet n : Set T).PairwiseDisjoint (fun s ↦ quasiClosedBall d s (rad n s)) :=
      fun s₁ hs₁ s₂ hs₂ hne ↦ Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
        have h2 : d z s₂ ≤ rad n s₂ := by rw [hd.symm]; exact mem_quasiClosedBall.mp hz₂
        linarith [hd.triangle s₁ z s₂, mem_quasiClosedBall.mp hz₁, hsep s₁ hs₁ s₂ hs₂ hne]
    have hsum_le : ((greedyNet n).card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (2 ^ n))⁻¹ ≤ 1 :=
      (by simp : ((greedyNet n).card : ℝ≥0∞) * _ = ∑ _s ∈ greedyNet n, _).trans_le <|
        (Finset.sum_le_sum fun s _ ↦ hrad_mass n s).trans <|
          (measure_biUnion_finset hdisj fun s _ ↦
            measurableSet_quasiClosedBall hd_meas s _).symm.trans_le
            ((measure_mono (Set.subset_univ _)).trans_eq hprob.measure_univ)
    have hmul : ((greedyNet n).card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (2 ^ n))⁻¹ * (2 : ℝ≥0∞) ^ (2 ^ n) ≤
        1 * (2 : ℝ≥0∞) ^ (2 ^ n) := mul_le_mul_left hsum_le _
    rw [mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), mul_one, one_mul] at hmul
    exact_mod_cast hmul
  let k₀ : ℕ := K.card + 1
  let S₀ : ℕ → Finset T := Nat.rec {t₀} fun n prev ↦ prev ∪ greedyNet n
  have hS₀_sub : ∀ n, S₀ n ⊆ K := fun n ↦ by
    induction n with
    | zero => simp [S₀, ht₀]
    | succ n ih =>
      exact Finset.union_subset ih (greedyLoop_inv hd (rad n) (hrad_nn n) K.card K le_rfl).1
  have hS₀_card : ∀ n, (S₀ n).card ≤ 2 ^ (2 ^ n) := fun n ↦ by
    induction n with
    | zero => simp [S₀]
    | succ n ih =>
      exact (Finset.card_union_le _ _).trans
        ((add_le_add ih (hnet_card n)).trans (two_mul_pow_two_pow_le n))
  have hK_card : K.card ≤ 2 ^ (2 ^ k₀) := Nat.lt_two_pow_self.le.trans <|
    Nat.pow_le_pow_right (by decide)
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
  refine ⟨isAdmissibleSeq_def.mpr ⟨fun k ↦ ?_, fun k ↦ ?_, ?_, fun k ↦ ?_⟩, ?_, fun k hk ↦ ?_,
    fun t ht k hk ↦ ?_⟩
  · dsimp only [greedyNetAdmissibleSeq]; split_ifs <;> [exact_mod_cast hS₀_sub k; exact Subset.rfl]
  · dsimp only [greedyNetAdmissibleSeq]; split_ifs <;>
      first | exact Finset.subset_union_left | exact hS₀_sub k | omega | exact Subset.rfl
  · simp [greedyNetAdmissibleSeq]
  · dsimp only [greedyNetAdmissibleSeq]; split_ifs with hk
    · exact hS₀_card k
    · exact hK_card.trans (Nat.pow_le_pow_right (by decide)
        (Nat.pow_le_pow_right (by decide) (not_lt.mp hk)))
  · simp [greedyNetAdmissibleSeq]
  · exact ite_eq_right (not_lt.mpr hk)
  · by_cases hk0 : k < k₀
    · obtain ⟨s, hs, hrs, hds⟩ :=
        (greedyLoop_inv hd (rad (k - 1)) (hrad_nn (k - 1)) K.card K le_rfl).2.2 t ht
      have hsSk : s ∈ greedyNetAdmissibleSeq d rad K t₀ k := by
        simp only [greedyNetAdmissibleSeq, show k < K.card + 1 from hk0, ↓reduceIte]
        rw [(Nat.sub_add_cancel hk).symm]; exact Finset.mem_union_right _ hs
      exact (iInf₂_le s hsSk).trans (ENNReal.ofReal_le_ofReal (by linarith))
    · simp only [greedyNetAdmissibleSeq, show ¬k < K.card + 1 from hk0, ↓reduceIte]
      exact (iInf₂_le t ht).trans (by simp [hd.self t])

/-- **Pointwise measure-generated admissible chain**: for any ambient probability measure `μ`,
measurable pseudo-1-quasimetric `d`, exponent `α > 0`, and finite set `K` containing `t₀`, there
exists an admissible sequence `S` of subsets of `K` with `S 0 = {t₀}` and `S k = K` eventually,
whose pointwise chaining cost at every `t ∈ K` is bounded by
`pointwiseChainConst α * (pointwiseBallMassFunctional μ d α t₀ t + d t t₀)`. -/
theorem exists_admissibleSeq_pointwise_le {T : Type*} [MeasurableSpace T]
    {μ : Measure T} [IsProbabilityMeasure μ] {d : T → T → ℝ}
    (hd : IsPseudoQuasiMetric d 1) (hd_meas : Measurable (Function.uncurry d))
    {α : ℝ} (hα : 0 < α) {K : Finset T} {t₀ : T} (ht₀ : t₀ ∈ K) :
    ∃ S : ℕ → Finset T, IsAdmissibleSeq (K : Set T) S ∧ S 0 = {t₀} ∧
      (∃ k₀, ∀ k ≥ k₀, S k = K) ∧ ∀ t ∈ K,
        (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / α)) *
            (⨅ s ∈ S k, ENNReal.ofReal (d t s))) ≤
          ENNReal.ofReal (pointwiseChainConst α) *
            (pointwiseBallMassFunctional μ d α t₀ t + ENNReal.ofReal (d t t₀)) := by
  classical
  obtain ⟨μ_K, hprob, hdirac_t0, hsupp, _, hPhi_K⟩ :=
    exists_probMeasure_finset_ball_mass_le (μ := μ) hd hd_meas hα ht₀
  have hball_eq : ∀ t r, μ_K (quasiClosedBall d t r) = μ_K (quasiClosedBall d t r ∩ K) :=
    fun t r ↦ hsupp _ (measurableSet_quasiClosedBall hd_meas t r)
  let D : T → Finset ℝ := fun t ↦ K.image (d t)
  let good : ℕ → T → Finset ℝ := fun n t ↦
    (D t).filter (fun r ↦ ((2 : ℝ≥0∞) ^ (2 ^ n))⁻¹ ≤ μ_K (quasiClosedBall d t r))
  have hgood_ne : ∀ n t, (good n t).Nonempty := fun n t ↦ by
    obtain ⟨M, hMD, hMmax⟩ := (D t).exists_max_image id ⟨d t t₀, Finset.mem_image_of_mem _ ht₀⟩
    have hKsub : (K : Set T) ⊆ quasiClosedBall d t M := fun s hs ↦
      mem_quasiClosedBall.mpr (hMmax (d t s) (Finset.mem_image_of_mem _ hs))
    have hM1 : μ_K (quasiClosedBall d t M) = 1 := by
      rw [hball_eq, Set.inter_eq_right.mpr hKsub, ← Set.univ_inter (K : Set T),
        ← hsupp Set.univ MeasurableSet.univ, hprob.measure_univ]
    exact ⟨M, Finset.mem_filter.mpr ⟨hMD, by
      rw [hM1, ENNReal.inv_le_one]; exact_mod_cast Nat.one_le_two_pow⟩⟩
  let rad : ℕ → T → ℝ := fun n t ↦ (good n t).min' (hgood_ne n t)
  have hrad_mem : ∀ n t, rad n t ∈ good n t := fun n t ↦ Finset.min'_mem _ (hgood_ne n t)
  have hrad_nn : ∀ n t, 0 ≤ rad n t := fun n t ↦ by
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (hrad_mem n t)).1
    exact hs ▸ hd.nonneg t s
  have hrad_mass : ∀ n t, ((2 : ℝ≥0∞) ^ (2 ^ n))⁻¹ ≤ μ_K (quasiClosedBall d t (rad n t)) :=
    fun n t ↦ (Finset.mem_filter.mp (hrad_mem n t)).2
  have hrad_anti_t : ∀ t, Antitone (fun n ↦ rad n t) := fun t ↦ antitone_nat_of_succ_le fun n ↦
    have hpow : (2 : ℝ≥0∞) ^ (2 ^ n) ≤ (2 : ℝ≥0∞) ^ (2 ^ (n + 1)) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide)
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))
    Finset.min'_le _ _ (Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (hrad_mem n t)).1,
        (ENNReal.inv_le_inv.mpr hpow).trans (hrad_mass n t)⟩)
  have hrad0_le : ∀ t, rad 0 t ≤ d t t₀ := fun t ↦ Finset.min'_le _ _ <|
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ ht₀, by
      simpa using hdirac_t0.trans (measure_mono (Set.singleton_subset_iff.mpr
        (mem_quasiClosedBall.mpr le_rfl)))⟩
  have hrad_lt : ∀ n t r, r < rad n t →
      μ_K (quasiClosedBall d t r) < ((2 : ℝ≥0∞) ^ (2 ^ n))⁻¹ := fun n t r hr ↦ by
    by_cases hKr : (K.filter fun s ↦ d t s ≤ r).Nonempty
    · obtain ⟨s₀, hs₀, hs₀_max⟩ := (K.filter fun s ↦ d t s ≤ r).exists_max_image (d t) hKr
      have ⟨hs₀K, hs₀r⟩ := Finset.mem_filter.mp hs₀
      have hinter : quasiClosedBall d t r ∩ K = quasiClosedBall d t (d t s₀) ∩ K := by
        ext z; simp only [Set.mem_inter_iff, mem_quasiClosedBall, Finset.mem_coe]
        exact ⟨fun ⟨hzr, hzK⟩ ↦ ⟨hs₀_max z (Finset.mem_filter.mpr ⟨hzK, hzr⟩), hzK⟩,
          fun ⟨hzs₀, hzK⟩ ↦ ⟨hzs₀.trans hs₀r, hzK⟩⟩
      rw [hball_eq, hinter, ← hball_eq]
      exact lt_of_not_ge fun hge ↦ not_le_of_gt (hs₀r.trans_lt hr) <|
        Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hs₀K, hge⟩)
    · have hinter : quasiClosedBall d t r ∩ K = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        fun z ⟨hzr, hzK⟩ ↦ hKr ⟨z, Finset.mem_filter.mpr ⟨hzK, hzr⟩⟩
      rw [hball_eq, hinter, measure_empty]; exact ENNReal.inv_pos.mpr (by simp)
  let S := greedyNetAdmissibleSeq d rad K t₀
  obtain ⟨hS_adm, hS_zero, hS_ev, hnet_approx⟩ :=
    greedyNetAdmissibleSeq_spec (hprob := hprob) hd hd_meas hrad_nn hrad_mass ht₀
  refine ⟨S, hS_adm, hS_zero, ⟨K.card + 1, hS_ev⟩, fun t ht ↦ ?_⟩
  rcases eq_or_ne (pointwiseBallMassFunctional μ d α t₀ t) ⊤ with htop | hfin_amb
  · rw [htop, top_add, ENNReal.mul_top (ENNReal.ofReal_pos.mpr
      (pointwiseChainConst_pos hα)).ne']; exact le_top
  have hK_lt_top : pointwiseBallMassFunctional μ_K d α t₀ t < ⊤ :=
    (hPhi_K t ht).trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top
      ENNReal.ofReal_lt_top hfin_amb.lt_top, ENNReal.ofReal_lt_top⟩)
  have hB0_pos : 0 < μ_K (quasiClosedBall d t 0) := by
    by_contra h0
    have hB0_zero : μ_K (quasiClosedBall d t 0) = 0 := le_antisymm (not_lt.mp h0) bot_le
    have hrad0_pos : 0 < rad 0 t := lt_of_le_of_ne (hrad_nn 0 t) fun heq ↦ by
      have hge := hrad_mass 0 t; rw [← heq, hB0_zero] at hge; simp at hge
    let posD := (D t).filter (0 < ·)
    have hposD : posD.Nonempty :=
      ⟨rad 0 t, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hrad_mem 0 t)).1, hrad0_pos⟩⟩
    let δ : ℝ := posD.min' hposD
    have hδ_pos : 0 < δ := (Finset.mem_filter.mp (Finset.min'_mem _ hposD)).2
    have hδ_le_4v : δ ≤ 4 * d t t₀ := (Finset.min'_le _ _ (Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (hrad_mem 0 t)).1, hrad0_pos⟩)).trans
      ((hrad0_le t).trans (by linarith [hd.nonneg t t₀]))
    have h_zero_on : ∀ r ∈ Set.Ioo 0 δ, μ_K (quasiClosedBall d t r) = 0 := fun r hr ↦ by
      have hinter : quasiClosedBall d t r ∩ K = quasiClosedBall d t 0 ∩ K := by
        ext z; simp only [Set.mem_inter_iff, mem_quasiClosedBall, Finset.mem_coe]
        refine ⟨fun ⟨hzr, hzK⟩ ↦ ⟨by_contra fun hzpos ↦ ?_, hzK⟩,
          fun ⟨hz0, hzK⟩ ↦ ⟨hz0.trans hr.1.le, hzK⟩⟩
        linarith [hr.2, Finset.min'_le posD (d t z)
          (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hzK, not_le.mp hzpos⟩)]
      rw [hball_eq, hinter, ← hball_eq, hB0_zero]
    refine hK_lt_top.ne <| top_unique <| ?_
    calc ⊤ = ∫⁻ _ in Set.Ioo (0 : ℝ) δ, ⊤ := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero,
            ENNReal.top_mul (ENNReal.ofReal_pos.mpr hδ_pos).ne']
      _ ≤ ∫⁻ r in Set.Ioo (0 : ℝ) δ,
            ((ENNReal.log (μ_K (quasiClosedBall d t r))⁻¹).toENNReal) ^ (1 / α) :=
          setLIntegral_mono' measurableSet_Ioo fun r hr ↦ by
            rw [h_zero_on r hr, ENNReal.inv_zero, ENNReal.log_top, EReal.toENNReal_top,
              ENNReal.top_rpow_of_pos (one_div_pos.mpr hα)]
      _ ≤ pointwiseBallMassFunctional μ_K d α t₀ t :=
          lintegral_mono_set fun r hr ↦ ⟨hr.1, hr.2.le.trans hδ_le_4v⟩
  obtain ⟨m, hm_gt⟩ := exists_nat_gt ((μ_K (quasiClosedBall d t 0))⁻¹).toReal
  have hm_ge : (μ_K (quasiClosedBall d t 0))⁻¹ ≤ (2 : ℝ≥0∞) ^ (2 ^ m) := by
    rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hB0_pos.ne')]
    have hm2 : m ≤ 2 ^ (2 ^ m) :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) Nat.lt_two_pow_self.le)
    exact (by exact_mod_cast ENNReal.ofReal_le_ofReal hm_gt.le : _ ≤ (m : ℝ≥0∞)).trans
      (by exact_mod_cast hm2)
  have hrad_m : rad m t = 0 := le_antisymm (Finset.min'_le _ _ <| Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨t, ht, hd.self t⟩,
      (ENNReal.inv_le_inv.mpr hm_ge).trans_eq (inv_inv _)⟩) (hrad_nn m t)
  have hrad_ge_m : ∀ n ≥ m, rad n t = 0 := fun n hn ↦
    le_antisymm ((hrad_anti_t t hn).trans hrad_m.le) (hrad_nn n t)
  let J : ℕ → Set ℝ := fun n ↦ Set.Ioo (rad (n + 1) t) (rad n t)
  have hJ_disj : (Finset.range m : Set ℕ).PairwiseDisjoint J := fun i _ j _ hij ↦
    have hlt : ∀ {u v : ℕ}, u < v → Disjoint (J u) (J v) := fun {u v} huv ↦
      Set.disjoint_left.mpr fun _ hxu hxv ↦
        by linarith [hxu.1, hxv.2, hrad_anti_t t (Nat.succ_le_of_lt huv)]
    (lt_or_gt_of_ne hij).elim hlt (fun h ↦ (hlt h).symm)
  set p : ℝ := 1 / α; have hp_pos : 0 < p := one_div_pos.mpr hα
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hJ_lb : ∀ n ∈ Finset.range m,
      ENNReal.ofReal ((Real.log 2) ^ p * (2 : ℝ) ^ ((n : ℝ) * p) *
          (rad n t - rad (n + 1) t)) ≤
        ∫⁻ r in J n, ((ENNReal.log (μ_K (quasiClosedBall d t r))⁻¹).toENNReal) ^ p := fun n _ ↦ by
    have hval : (Real.log 2) ^ p * (2 : ℝ) ^ ((n : ℝ) * p) = ((2 : ℝ) ^ n * Real.log 2) ^ p := by
      rw [Real.mul_rpow (by positivity) hlog2_pos.le, ← Real.rpow_natCast,
        ← Real.rpow_mul zero_le_two, mul_comm]
    rw [ENNReal.ofReal_mul (by positivity), hval, ← Real.volume_Ioo,
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le, ← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ENNReal.rpow_le_rpow ?_ hp_pos.le
    have hinv_ge : (2 : ℝ≥0∞) ^ (2 ^ n) ≤ (μ_K (quasiClosedBall d t r))⁻¹ := by
      simpa using ENNReal.inv_le_inv.mpr (hrad_lt n t r hr.2).le
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
    have hpow_log : ENNReal.log ((2 : ℝ≥0∞) ^ (2 ^ n)) = ↑((2 : ℝ) ^ n * Real.log 2) := by
      rw [ENNReal.log_pow, h2, ENNReal.log_ofReal_of_pos zero_lt_two, ← EReal.coe_natCast,
        ← EReal.coe_mul]; norm_cast
    rw [← EReal.real_coe_toENNReal, ← hpow_log]
    exact EReal.toENNReal_le_toENNReal (ENNReal.log_le_log hinv_ge)
  have hsum_Ioc : ENNReal.ofReal ((Real.log 2) ^ p *
        ∑ n ∈ Finset.range m, (2 : ℝ) ^ ((n : ℝ) * p) * (rad n t - rad (n + 1) t)) ≤
      pointwiseBallMassFunctional μ_K d α t₀ t := by
    rw [Finset.mul_sum]
    simp_rw [← mul_assoc]
    rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦
      mul_nonneg (by positivity) (sub_nonneg.mpr (hrad_anti_t t (Nat.le_succ n)))]
    refine (Finset.sum_le_sum hJ_lb).trans <|
      (lintegral_biUnion_finset hJ_disj (fun _ _ ↦ measurableSet_Ioo) _).symm.trans_le <|
      lintegral_mono_set (Set.iUnion₂_subset fun n _ r hr ↦ ⟨lt_of_le_of_lt (hrad_nn _ t) hr.1,
        hr.2.le.trans ((hrad_anti_t t (Nat.zero_le n)).trans
          ((hrad0_le t).trans (by linarith [hd.nonneg t t₀])))⟩)
  have hq_pow : ∀ n : ℕ, ((2 : ℝ) ^ p) ^ n = (2 : ℝ) ^ ((n : ℝ) * p) := fun n ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm]
  have hsbp := sbp_finite_ge (Real.one_lt_rpow one_lt_two hp_pos) (fun n ↦ hrad_nn n t) m hrad_m
  simp only [hq_pow, ← Real.rpow_neg zero_le_two p] at hsbp
  set den : ℝ := (Real.log 2) ^ p * (1 - (2 : ℝ) ^ (-p))
  have hden_pos : 0 < den := mul_pos (Real.rpow_pos_of_pos hlog2_pos _)
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hp_pos)))
  have hrad_sum_le : ENNReal.ofReal (den *
        ∑ n ∈ Finset.range m, (2 : ℝ) ^ ((n : ℝ) * p) * rad n t) ≤
      pointwiseBallMassFunctional μ_K d α t₀ t := by
    have hreal : den * ∑ n ∈ Finset.range m, (2 : ℝ) ^ ((n : ℝ) * p) * rad n t ≤
        (Real.log 2) ^ p *
          ∑ n ∈ Finset.range m, (2 : ℝ) ^ ((n : ℝ) * p) * (rad n t - rad (n + 1) t) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsbp (Real.rpow_nonneg hlog2_pos.le _)
    exact (ENNReal.ofReal_le_ofReal hreal).trans hsum_Ioc
  have hvanish : ∀ k ∉ Finset.range (m + 1),
      ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / α)) * (⨅ s ∈ S k, ENNReal.ofReal (d t s)) = 0 := by
    intro k hk; rw [Finset.mem_range, not_lt] at hk
    have hle := hnet_approx t ht k (by omega)
    rw [hrad_ge_m (k - 1) (by omega), mul_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hle
    rw [hle, mul_zero]
  set kappa : ℝ := (2 : ℝ) ^ (1 + p) / den
  have hkappa_pos : 0 < kappa := div_pos (by positivity) hden_pos
  have htsum_le : (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / α)) *
        (⨅ s ∈ S k, ENNReal.ofReal (d t s))) ≤
      ENNReal.ofReal (d t t₀) +
        ENNReal.ofReal kappa * pointwiseBallMassFunctional μ_K d α t₀ t := by
    rw [tsum_eq_sum hvanish, Finset.sum_range_succ', add_comm]
    have h0 : ENNReal.ofReal ((2 : ℝ) ^ (((0 : ℕ) : ℝ) / α)) *
        (⨅ s ∈ S 0, ENNReal.ofReal (d t s)) = ENNReal.ofReal (d t t₀) := by simp [S, hS_zero]
    rw [h0]; refine add_le_add le_rfl (le_trans ?_ (mul_le_mul_right hrad_sum_le _))
    rw [← ENNReal.ofReal_mul hkappa_pos.le,
      show kappa * (den * ∑ n ∈ Finset.range m, (2 : ℝ) ^ ((n : ℝ) * p) * rad n t) =
        (2 : ℝ) ^ (1 + p) * ∑ n ∈ Finset.range m, (2 : ℝ) ^ ((n : ℝ) * p) * rad n t by
        rw [← mul_assoc]; congr 1; exact div_mul_cancel₀ _ hden_pos.ne',
      Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun n _ ↦ mul_nonneg (by positivity)
        (mul_nonneg (by positivity) (hrad_nn n t))]
    refine Finset.sum_le_sum fun n _ ↦
      (mul_le_mul_right (hnet_approx t ht (n + 1) (Nat.succ_pos n)) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_div, Real.rpow_add zero_lt_two,
      Real.rpow_add zero_lt_two, Real.rpow_one,
      show (n : ℝ) / α = (n : ℝ) * p by dsimp only [p]; ring]
    ring
  set c₀ : ℝ := max 1 ((2 : ℝ) ^ (p - 1))
  have hc₀_pos : 0 < c₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine (htsum_le.trans (add_le_add le_rfl (mul_le_mul_right (hPhi_K t ht) _))).trans ?_
  have hterm2_nn : 0 ≤ kappa * (4 * c₀ * (Real.log 2) ^ p * d t t₀) :=
    mul_nonneg hkappa_pos.le (mul_nonneg (by positivity) (hd.nonneg t t₀))
  rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hkappa_pos.le,
    ← ENNReal.ofReal_mul hkappa_pos.le, add_comm (ENNReal.ofReal (d t t₀)), add_assoc,
    ← ENNReal.ofReal_add hterm2_nn (hd.nonneg t t₀), mul_add]
  refine add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) ?_
  · rw [show kappa * (2 * c₀) = 2 * kappa * c₀ by ring]; exact le_max_left _ _
  · rw [← ENNReal.ofReal_mul (pointwiseChainConst_pos hα).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle : 1 + 4 * kappa * c₀ * (Real.log 2) ^ p ≤ pointwiseChainConst α := le_max_right _ _
    nlinarith [hd.nonneg t t₀]

end MeasureChain

end ProbabilityTheory
