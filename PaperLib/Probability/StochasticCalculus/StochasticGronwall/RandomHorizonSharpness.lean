module

public import PaperLib.Probability.StochasticCalculus.StochasticGronwall.RandomHorizon

import PaperLib.Probability.StochasticProcess.Optional.Hierarchy
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Probability.Process.AccumulatedEnergy

/-!
# Sharpness and Unbounded-Horizon Witnesses for Random-Horizon Stochastic Gronwall

Positive witness on an unbounded geometric stopping-time space and heavy-tailed sharpness
counterexample showing that the exponential moment hypothesis on `cumulativeIntegralAt a τ` in
`PaperLib.ProbabilityTheory.ae_le_condExp_mul_exp_of_memWeightedIntProcess` cannot be omitted.

## Main results

* `PaperLib.ProbabilityTheory.exists_counterexample_randomHorizon_no_exp_moment`: sharpness
  counterexample on `ℕ` with heavy-tailed weights `P({n}) = (n + 1)⁻³ - (n + 2)⁻³`
  (`P(τ ≥ k) = k⁻³`) where `MemWeightedIntProcess`, `MemWeightedStoppingLp`, and the backward
  conditional inequality hold for all `t`, yet
  `∫⁻ ω, EReal.exp (2 * cumulativeIntegralAt a τ ω) ∂P = ⊤` and the Gronwall conclusion fails at
  `t = 0`.

## References

* Ph. Briand, B. Delyon, Y. Hu, E. Pardoux, and L. Stoica, *Lp solutions of backward stochastic
  differential equations*, Stochastic Processes Appl. 108 (2003), no. 1, 109–129.
* S. Yao, *Lp solutions of backward stochastic differential equations with jumps*, Stochastic
  Processes Appl. 127 (2017), no. 11, 3465–3511.
* J. Zhang, *Backward Stochastic Differential Equations*, Springer, 2017.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

section Witnesses

private lemma measurableSet_lt_le_set' (t : ℝ≥0) (u : WithTop ℝ≥0) :
    MeasurableSet {s : ℝ≥0 | (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ u} :=
  (measurableSet_lt measurable_const WithTop.continuous_coe.measurable).inter
    (measurableSet_le WithTop.continuous_coe.measurable measurable_const)

private lemma measurable_setIntegral_lt_le' {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {τ : Ω → WithTop ℝ≥0} (hτ : Measurable τ) (t : ℝ≥0)
    {f : ℝ≥0 → Ω → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun ω ↦ ∫ s in {s : ℝ≥0 | (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧
      (s : WithTop ℝ≥0) ≤ τ ω}, f s ω ∂nnvolume) := by
  have hEq (ω : Ω) : (∫ s in {s : ℝ≥0 | (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧
        (s : WithTop ℝ≥0) ≤ τ ω}, f s ω ∂nnvolume) =
      ∫ s : ℝ≥0, (if (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ ω
        then f s ω else 0) ∂nnvolume := by
    rw [← integral_indicator (measurableSet_lt_le_set' t (τ ω))]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    by_cases hs : (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ ω
    · dsimp only; rw [Set.indicator_of_mem hs, ite_eq_left hs]
    · dsimp only; rw [Set.indicator_of_notMem hs, ite_eq_right hs]
  simp_rw [hEq]
  exact (Measurable.ite ((measurableSet_lt measurable_const (WithTop.continuous_coe.measurable.comp
    measurable_fst)).inter (measurableSet_le (WithTop.continuous_coe.measurable.comp
    measurable_fst) (hτ.comp measurable_snd))) hf
    measurable_const).stronglyMeasurable.integral_prod_left'.measurable

private noncomputable def discreteTailMeasure (w : ℕ → ℝ≥0∞) : Measure ℕ :=
  Measure.sum fun n : ℕ ↦ w n • Measure.dirac n

private lemma discreteTailMeasure_apply (w : ℕ → ℝ≥0∞) (S : Set ℕ) :
    discreteTailMeasure w S = ∑' n : ℕ, S.indicator w n := by
  classical
  rw [discreteTailMeasure, Measure.sum_apply _ MeasurableSet.of_discrete]
  exact tsum_congr fun n ↦ by
    rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul,
      Set.indicator_apply, Set.indicator_apply]; split_ifs <;> simp

private lemma isProbabilityMeasure_discreteTail {w : ℕ → ℝ≥0∞} (hw : ∑' n, w n = 1) :
    IsProbabilityMeasure (discreteTailMeasure w) :=
  ⟨by rw [discreteTailMeasure_apply]; simpa using hw⟩

private lemma discreteTail_ae_iff {w : ℕ → ℝ≥0∞} (hw_pos : ∀ n, 0 < w n) (p : ℕ → Prop) :
    (∀ᵐ n ∂(discreteTailMeasure w), p n) ↔ ∀ n, p n := by
  rw [ae_iff]
  refine ⟨fun h n ↦ ?_, fun h ↦ ?_⟩
  · by_contra hn
    have hle : w n ≤ discreteTailMeasure w {m | ¬ p m} := by
      rw [discreteTailMeasure_apply]
      exact le_trans (le_of_eq (Set.indicator_of_mem (show n ∈ {m | ¬ p m} from hn) w).symm)
        (le_tsum (f := {m | ¬ p m}.indicator w) n)
    rw [h] at hle; exact (hw_pos n).not_ge hle
  · rw [discreteTailMeasure_apply]
    exact (tsum_congr fun m ↦
      Set.indicator_of_notMem (show m ∉ {m | ¬ p m} from not_not.mpr (h m)) w).trans tsum_zero

private noncomputable def discreteTailMap (t : ℝ≥0) (n : ℕ) : Option ℕ :=
  if n + 1 ≤ ⌊(t : ℝ)⌋₊ then some n else none

private lemma discreteTailMap_eq_some_iff (t : ℝ≥0) (n : ℕ) :
    (discreteTailMap t n).isSome ↔ ((n + 1 : ℕ) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) := by
  dsimp only [discreteTailMap]
  change _ ↔ (((n + 1 : ℕ) : ℝ≥0) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)
  rw [WithTop.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_natCast, ← Nat.le_floor_iff t.coe_nonneg]
  by_cases hnt : n + 1 ≤ ⌊(t : ℝ)⌋₊ <;> simp [hnt]

private noncomputable def discreteTailFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace ℕ) where
  seq t := MeasurableSpace.comap (discreteTailMap t) ⊤
  mono' s t hst := by
    let g : Option ℕ → Option ℕ := fun o ↦ match o with
      | none => none
      | some n => if n + 1 ≤ ⌊(s : ℝ)⌋₊ then some n else none
    have hcomp : discreteTailMap s = g ∘ discreteTailMap t := by
      ext n; dsimp only [Function.comp_apply, discreteTailMap]
      have hfl := Nat.floor_mono (NNReal.coe_le_coe.mpr hst)
      by_cases hnt : n + 1 ≤ ⌊(t : ℝ)⌋₊
      · simp [hnt, g]
      · simp [hnt, show ¬ n + 1 ≤ ⌊(s : ℝ)⌋₊ from fun h ↦ hnt (h.trans hfl), g]
    change MeasurableSpace.comap (discreteTailMap s) ⊤ ≤ MeasurableSpace.comap (discreteTailMap t) ⊤
    rw [hcomp, ← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono le_top
  le' _ := le_top

private def discreteTailStoppingTime (n : ℕ) : WithTop ℝ≥0 := ((n + 1 : ℕ) : WithTop ℝ≥0)

private lemma isStoppingTime_discreteTail :
    IsStoppingTime discreteTailFiltration discreteTailStoppingTime := fun t ↦ by
  have hpre : {n : ℕ | discreteTailStoppingTime n ≤ t} =
      discreteTailMap t ⁻¹' {o : Option ℕ | o.isSome} := by
    ext n; dsimp only [discreteTailStoppingTime, Set.mem_ofPred_eq, Set.mem_preimage]
    exact (discreteTailMap_eq_some_iff t n).symm
  rw [hpre]; exact ⟨{o | o.isSome}, trivial, rfl⟩

private lemma discreteTail_unbounded (k : ℕ) :
    ∃ n : ℕ, (k : WithTop ℝ≥0) < discreteTailStoppingTime n :=
  ⟨k, by dsimp only [discreteTailStoppingTime]; norm_cast; omega⟩

private lemma isCadlag_indicator_Iio_nat (k : ℕ) :
    IsCadlag (fun t : ℝ≥0 ↦
      if (t : WithTop ℝ≥0) < ((k + 1 : ℕ) : WithTop ℝ≥0) then (1 : ℝ) else 0) :=
  ⟨fun t ↦ by
    let u : ℝ≥0 := ((k + 1 : ℕ) : ℝ≥0)
    have hlt_eq (s : ℝ≥0) : ((s : WithTop ℝ≥0) < ((k + 1 : ℕ) : WithTop ℝ≥0)) ↔ s < u :=
      WithTop.coe_lt_coe
    by_cases ht : t < u
    · have hev : (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) < ((k + 1 : ℕ) : WithTop ℝ≥0)
          then (1 : ℝ) else 0) =ᶠ[𝓝[>] t] fun _ ↦ 1 := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht)] with s (hs : s < u)
        exact ite_eq_left ((hlt_eq s).mpr hs)
      rw [ContinuousWithinAt, ite_eq_left ((hlt_eq t).mpr ht)]
      exact tendsto_const_nhds.congr' hev.symm
    · push Not at ht
      have hev : (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) < ((k + 1 : ℕ) : WithTop ℝ≥0)
          then (1 : ℝ) else 0) =ᶠ[𝓝[>] t] fun _ ↦ 0 := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
        exact ite_eq_right (mt (hlt_eq s).mp (not_lt_of_ge (ht.trans hs.le)))
      rw [ContinuousWithinAt, ite_eq_right (mt (hlt_eq t).mp (not_lt_of_ge ht))]
      exact tendsto_const_nhds.congr' hev.symm, fun t ↦ by
    let u : ℝ≥0 := ((k + 1 : ℕ) : ℝ≥0)
    have hlt_eq (s : ℝ≥0) : ((s : WithTop ℝ≥0) < ((k + 1 : ℕ) : WithTop ℝ≥0)) ↔ s < u :=
      WithTop.coe_lt_coe
    by_cases ht : u < t
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht)] with s (hs : u < s)
      exact (ite_eq_right (mt (hlt_eq s).mp (not_lt_of_ge hs.le))).symm
    · push Not at ht
      refine ⟨1, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
      exact (ite_eq_left ((hlt_eq s).mpr (hs.trans_le ht))).symm⟩

private lemma adapted_indicator_discreteTail :
    Adapted discreteTailFiltration
      (fun t n ↦ if (t : WithTop ℝ≥0) < discreteTailStoppingTime n then (1 : ℝ) else 0) :=
  fun t s _ ↦ by
    classical
    have hlt (n : ℕ) : (t : WithTop ℝ≥0) < discreteTailStoppingTime n ↔ ¬ n + 1 ≤ ⌊(t : ℝ)⌋₊ := by
      dsimp only [discreteTailStoppingTime]
      rw [← not_le, ← discreteTailMap_eq_some_iff t n]
      dsimp only [discreteTailMap]; by_cases h : n + 1 ≤ ⌊(t : ℝ)⌋₊ <;> simp [h]
    by_cases h0 : (0 : ℝ) ∈ s <;> by_cases h1 : (1 : ℝ) ∈ s
    · refine ⟨Set.univ, trivial, by ext n; simp only [Set.preimage_univ, Set.mem_univ,
        Set.mem_preimage, true_iff]; split_ifs <;> assumption⟩
    · refine ⟨{o | o.isSome}, trivial, ?_⟩; ext n
      have h1_iff : discreteTailMap t n ∈ {o : Option ℕ | o.isSome} ↔ n + 1 ≤ ⌊(t : ℝ)⌋₊ := by
        dsimp only [discreteTailMap]; by_cases hnt : n + 1 ≤ ⌊(t : ℝ)⌋₊ <;> simp [hnt]
      have h2_iff : (if (t : WithTop ℝ≥0) < discreteTailStoppingTime n then (1 : ℝ) else 0) ∈ s ↔
          n + 1 ≤ ⌊(t : ℝ)⌋₊ := by
        by_cases hnt : n + 1 ≤ ⌊(t : ℝ)⌋₊
        · rw [ite_eq_right (c := (t : WithTop ℝ≥0) < discreteTailStoppingTime n)
            (mt (hlt n).mp (not_not.mpr hnt))]; simp [hnt, h0]
        · rw [ite_eq_left (c := (t : WithTop ℝ≥0) < discreteTailStoppingTime n)
            ((hlt n).mpr hnt)]; simp [hnt, h1]
      exact h1_iff.trans h2_iff.symm
    · refine ⟨{none}, trivial, ?_⟩; ext n
      have h1_iff : discreteTailMap t n ∈ ({none} : Set (Option ℕ)) ↔ ¬ n + 1 ≤ ⌊(t : ℝ)⌋₊ := by
        dsimp only [discreteTailMap]; by_cases hnt : n + 1 ≤ ⌊(t : ℝ)⌋₊ <;> simp [hnt]
      have h2_iff : (if (t : WithTop ℝ≥0) < discreteTailStoppingTime n then (1 : ℝ) else 0) ∈ s ↔
          ¬ n + 1 ≤ ⌊(t : ℝ)⌋₊ := by
        by_cases hnt : n + 1 ≤ ⌊(t : ℝ)⌋₊
        · rw [ite_eq_right (c := (t : WithTop ℝ≥0) < discreteTailStoppingTime n)
            (mt (hlt n).mp (not_not.mpr hnt))]; simp [hnt, h0]
        · rw [ite_eq_left (c := (t : WithTop ℝ≥0) < discreteTailStoppingTime n)
            ((hlt n).mpr hnt)]; simp [hnt, h1]
      exact h1_iff.trans h2_iff.symm
    · refine ⟨∅, trivial, by ext n; simp only [Set.preimage_empty, Set.mem_empty_iff_false,
        Set.mem_preimage, false_iff]; split_ifs <;> assumption⟩

private lemma mem_atom_discreteTail_iff (t : ℝ≥0) (n : ℕ) :
    (t : WithTop ℝ≥0) < discreteTailStoppingTime n ↔ ⌊(t : ℝ)⌋₊ ≤ n := by
  dsimp only [discreteTailStoppingTime]
  change (t : WithTop ℝ≥0) < (((n + 1 : ℕ) : ℝ≥0) : WithTop ℝ≥0) ↔ _
  rw [WithTop.coe_lt_coe, ← NNReal.coe_lt_coe, NNReal.coe_natCast]
  exact ⟨fun h ↦ by
      have h1 : (t : ℝ) < ((n + 1 : ℕ) : ℝ) := h
      have h2 := (Nat.floor_lt t.coe_nonneg).mpr (by exact_mod_cast h1); omega,
    fun h ↦ (Nat.lt_floor_add_one (t : ℝ)).trans_le (by exact_mod_cast Nat.add_le_add_right h 1)⟩

private lemma condExp_atom_discreteTail {w : ℕ → ℝ≥0∞} (hw_sum : ∑' n, w n = 1)
    (hw_pos : ∀ n, 0 < w n) (t : ℝ≥0) {Y : ℕ → ℝ}
    (hY_int : Integrable Y (discreteTailMeasure w)) :
    let P := discreteTailMeasure w
    let S : Set ℕ := {n : ℕ | ⌊(t : ℝ)⌋₊ ≤ n}
    ∀ n ∈ S, P[Y | discreteTailFiltration t] n = (∫ m in S, Y m ∂P) / P.real S := by
  intro P S n hn; classical
  have : IsProbabilityMeasure P := isProbabilityMeasure_discreteTail hw_sum
  let m₀ : ℕ := ⌊(t : ℝ)⌋₊
  have hnone (j : ℕ) (hj : j ∈ S) : discreteTailMap t j = none := by
    dsimp only [discreteTailMap]; exact ite_eq_right (by have : m₀ ≤ j := hj; omega)
  have hS_meas : MeasurableSet[discreteTailFiltration t] S := by
    have hpre : S = discreteTailMap t ⁻¹' {none} := by
      ext k; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      by_cases hk : k ∈ S
      · simp [hk, hnone k hk]
      · have hkt : k + 1 ≤ ⌊(t : ℝ)⌋₊ := by have : ¬ m₀ ≤ k := hk; omega
        dsimp only [discreteTailMap]; rw [ite_eq_left hkt]; simp [hk]
    rw [hpre]; exact ⟨{none}, trivial, rfl⟩
  have hconst (k : ℕ) (hk : k ∈ S) :
      P[Y | discreteTailFiltration t] k = P[Y | discreteTailFiltration t] m₀ := by
    let m₁ := discreteTailFiltration t
    have hm_meas : Measurable[m₁] (P[Y | discreteTailFiltration t]) :=
      stronglyMeasurable_condExp.measurable
    rcases hm_meas (measurableSet_singleton (P[Y | discreteTailFiltration t] m₀)) with ⟨U, -, hU⟩
    have hm₀ : m₀ ∈ S := show m₀ ≤ m₀ from le_rfl
    have hU_in : m₀ ∈ discreteTailMap t ⁻¹' U := by rw [hU]; rfl
    rw [Set.mem_preimage, hnone m₀ hm₀] at hU_in
    have hk_in : k ∈ discreteTailMap t ⁻¹' U := by simp [hnone k hk, hU_in]
    rw [hU] at hk_in; exact hk_in
  have hS_pos : 0 < P.real S := ENNReal.toReal_pos ((hw_pos m₀).trans_le (by
    rw [discreteTailMeasure_apply]
    refine le_trans ?_ (le_tsum (f := S.indicator w) m₀)
    have hm₀ : m₀ ∈ S := show m₀ ≤ m₀ from le_rfl; rw [Set.indicator_of_mem hm₀])).ne'
    (measure_ne_top P S)
  have hint_eq : ∫ k in S, P[Y | discreteTailFiltration t] k ∂P =
      P.real S * P[Y | discreteTailFiltration t] m₀ := by
    rw [setIntegral_congr_fun ((discreteTailFiltration.le t) _ hS_meas) hconst,
      setIntegral_const, smul_eq_mul]
  have hce := setIntegral_condExp (discreteTailFiltration.le t) hY_int hS_meas
  rw [hint_eq] at hce; rw [hconst n hn, eq_div_iff hS_pos.ne']; linarith

private lemma integrable_tail_discreteTail {w : ℕ → ℝ≥0∞} {wReal : ℕ → ℝ}
    (hw : ∀ n, w n = ENNReal.ofReal (wReal n)) (hw_nn : ∀ n, 0 ≤ wReal n)
    (hsum : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * wReal n)) {c : ℝ} (hc : 0 ≤ c) (t : ℝ≥0) :
    Integrable (fun ω' : ℕ ↦
      ∫ s in {s : ℝ≥0 | (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧
        (s : WithTop ℝ≥0) ≤ discreteTailStoppingTime ω'},
        c * (if (s : WithTop ℝ≥0) < discreteTailStoppingTime ω' then (1 : ℝ) else 0) ∂nnvolume)
      (discreteTailMeasure w) := by
  let a : ℝ≥0 → ℕ → ℝ := fun _ _ ↦ c
  let x : ℝ≥0 → ℕ → ℝ := fun s n ↦ if (s : WithTop ℝ≥0) < discreteTailStoppingTime n then 1 else 0
  have hx_prog := (adapted_indicator_discreteTail.isOptional_real_of_isCadlag
    isCadlag_indicator_Iio_nat).isProgressive_nnreal
  refine ⟨(measurable_setIntegral_lt_le' isStoppingTime_discreteTail.measurable' t
      (show Measurable (Function.uncurry fun s n ↦ a s n * x s n) from
        (isProgressive_const discreteTailFiltration c).measurable.mul
          hx_prog.measurable)).aestronglyMeasurable, ?_⟩
  have hdom (n : ℕ) : ‖∫ s in {s : ℝ≥0 | (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧
        (s : WithTop ℝ≥0) ≤ discreteTailStoppingTime n}, a s n * x s n ∂nnvolume‖ₑ ≤
      ENNReal.ofReal (c * ((n : ℝ) + 1)) := by
    have hnn : 0 ≤ ∫ s in {s : ℝ≥0 | (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧
        (s : WithTop ℝ≥0) ≤ discreteTailStoppingTime n}, a s n * x s n ∂nnvolume :=
      setIntegral_nonneg (measurableSet_lt_le_set' t (discreteTailStoppingTime n))
        fun s _ ↦ by dsimp only [a, x]; split_ifs <;> positivity
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn]
    refine ENNReal.ofReal_le_ofReal ?_
    let J := {s : ℝ≥0 | (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧
      (s : WithTop ℝ≥0) ≤ discreteTailStoppingTime n}
    have hJ_sub : J ⊆ Set.Iic ((n + 1 : ℕ) : ℝ≥0) := fun s hs ↦ by
      rw [Set.mem_ofPred_eq] at hs
      have hs2 : (s : WithTop ℝ≥0) ≤ (((n + 1 : ℕ) : ℝ≥0) : WithTop ℝ≥0) := hs.2
      rw [WithTop.coe_le_coe] at hs2; exact hs2
    have hJ_lt : nnvolume J < ⊤ := (measure_mono hJ_sub).trans_lt (by simp [nnvolume_Iic])
    have hc_int : IntegrableOn (fun _ : ℝ≥0 ↦ c) J nnvolume :=
      integrableOn_const (C := c) (hs := hJ_lt.ne)
    have h_le_c : ∫ s in J, a s n * x s n ∂nnvolume ≤ ∫ _ in J, c ∂nnvolume :=
      setIntegral_mono_on
        (hc_int.mono' (((isProgressive_const discreteTailFiltration c).measurable.mul
          hx_prog.measurable).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          (Eventually.of_forall fun s ↦ by
            dsimp only [a, x]; rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
            split_ifs <;> linarith)) hc_int (measurableSet_lt_le_set' t _) fun s _ ↦ by
        dsimp only [a, x]; split_ifs <;> linarith
    have h_le_set : ∫ _ in J, c ∂nnvolume ≤ ∫ _ in Set.Iic ((n + 1 : ℕ) : ℝ≥0), c ∂nnvolume :=
      setIntegral_mono_set (integrableOn_const (C := c) (hs := by simp [nnvolume_Iic]))
        (Eventually.of_forall fun _ ↦ hc) (Eventually.of_forall fun _ hs ↦ hJ_sub hs)
    refine (h_le_c.trans h_le_set).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Iic,
      ENNReal.coe_toReal, mul_comm]; push_cast; rfl
  refine (lintegral_mono hdom).trans_lt ?_
  dsimp only [discreteTailMeasure]; rw [lintegral_sum_measure]
  have hsm (n : ℕ) : ∫⁻ a, ENNReal.ofReal (c * ((a : ℝ) + 1)) ∂(w n • Measure.dirac n) =
      ENNReal.ofReal (c * (((n : ℝ) + 1) * wReal n)) := by
    rw [lintegral_smul_measure, lintegral_dirac' _ .of_discrete, hw, smul_eq_mul,
      ← ENNReal.ofReal_mul (hw_nn n)]
    congr 1; ring
  simp_rw [hsm]; exact (hsum.mul_left c).tsum_ofReal_lt_top

/-- **Positive witness on an unbounded geometric stopping-time space**: on `ℕ` with geometric
weights `P({n}) = 2^(-(n + 1))`, the stopping time `τ n = n + 1` is unbounded (`∀ k, ∃ n, k < τ n`),
`a ≡ 1/4`, `l = 1 > 0`, `θ = 0`, `p = q = 2`, `ξ ≡ 1 ≠ 0`, and `x t n = 1_{t < τ n} ≠ 0`
jointly satisfy every hypothesis of `ae_le_condExp_mul_exp_of_memWeightedIntProcess`, as well as
its conclusion. -/
private theorem exists_nontrivial_randomHorizon_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
      (p q l θ : ℝ) (a x : ℝ≥0 → Ω → ℝ) (ξ : Ω → ℝ),
      Nontrivial Ω ∧ 0 < l ∧ (∀ k : ℕ, ∃ ω : Ω, (k : WithTop ℝ≥0) < τ ω) ∧
        p.HolderConjugate q ∧ x ≠ 0 ∧ ξ ≠ 0 ∧
        (∀ t ω, 0 ≤ a t ω) ∧ IsProgressive ℱ a ∧
        (∀ t ω, 0 ≤ x t ω) ∧ MemWeightedIntProcess ℱ P τ a p θ x ∧
        (∀ ω, 0 ≤ ξ ω) ∧ MemWeightedStoppingLp ℱ P hτ a p θ ξ ∧
        (∫⁻ ω, EReal.exp (((q / 2 * max (2 * l - θ) 0 : ℝ) : EReal) *
          (cumulativeIntegralAt a τ ω : EReal)) ∂P < ⊤) ∧
        (∀ t : ℝ≥0, x t ≤ᵐ[P] fun ω ↦ P[fun ω' ↦ ξ ω' + l *
          ∫ s in {s : ℝ≥0 | (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ ω'},
            a s ω' * x s ω' ∂nnvolume | ℱ t] ω) ∧
        (∀ t : ℝ≥0, x t ≤ᵐ[P] fun ω ↦ P[fun ω' ↦ ξ ω' * Real.exp (l *
          ∫ s in {s : ℝ≥0 | (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ ω'},
            a s ω' ∂nnvolume) | ℱ t] ω) := by
  let wReal : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1)
  let w : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (wReal n)
  have hw_sum : ∑' n : ℕ, w n = 1 := by
    have hg := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hhs : HasSum wReal 1 := by
      convert hg.mul_left (1 / 2 : ℝ) using 1
      · ext n; dsimp only [wReal]; ring
      · norm_num
    rw [← ENNReal.ofReal_one, ← hhs.tsum_eq]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hhs.summable).symm
  let P : Measure ℕ := discreteTailMeasure w
  have : IsProbabilityMeasure P := isProbabilityMeasure_discreteTail hw_sum
  let ℱ := discreteTailFiltration; let τ := discreteTailStoppingTime
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_discreteTail
  let a : ℝ≥0 → ℕ → ℝ := fun _ _ ↦ 1 / 4
  let x : ℝ≥0 → ℕ → ℝ := fun t n ↦ if (t : WithTop ℝ≥0) < τ n then 1 else 0
  let ξ : ℕ → ℝ := fun _ ↦ 1
  have hcum_τ (n : ℕ) :
      cumulativeIntegralAt a τ n = ENNReal.ofReal ((1 / 4 : ℝ) * ((n : ℝ) + 1)) := by
    rw [cumulativeIntegralAt_coe a rfl, cumulativeIntegral_apply]
    simp only [a, setLIntegral_const, nnvolume_Ioc, tsub_zero]
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by norm_num)]
    congr 2; push_cast; rfl
  have hexp_ok : ∫⁻ ω, EReal.exp (((2 / 2 * max (2 * (1 : ℝ) - 0) 0 : ℝ) : EReal) *
      (cumulativeIntegralAt a τ ω : EReal)) ∂P < ⊤ := by
    rw [show (2 / 2 * max (2 * (1 : ℝ) - 0) 0 : ℝ) = 2 by norm_num]
    have hterm (n : ℕ) : EReal.exp (((2 : ℝ) : EReal) * (cumulativeIntegralAt a τ n : EReal)) =
        ENNReal.ofReal (Real.exp (1 / 2 * ((n : ℝ) + 1))) := by
      rw [hcum_τ, EReal.coe_ennreal_ofReal, max_eq_left (by positivity), ← EReal.coe_mul,
        EReal.exp_coe]
      congr 2; ring
    simp_rw [hterm]; dsimp only [P, discreteTailMeasure]; rw [lintegral_sum_measure]
    have hsm (n : ℕ) : ∫⁻ a, ENNReal.ofReal (Real.exp (1 / 2 * ((a : ℝ) + 1)))
        ∂(w n • Measure.dirac n) = ENNReal.ofReal ((1 / 2 * Real.exp (1 / 2)) ^ (n + 1)) := by
      rw [lintegral_smul_measure, lintegral_dirac' _ .of_discrete, smul_eq_mul]
      dsimp only [w, wReal]
      rw [← ENNReal.ofReal_mul (by positivity), mul_pow,
        show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; rfl,
        mul_comm (1 / 2 : ℝ), Real.exp_nat_mul]
    simp_rw [hsm]
    refine Summable.tsum_ofReal_lt_top
      ((summable_geometric_of_lt_one (r := 1 / 2 * Real.exp (1 / 2)) (by positivity)
        ?_).comp_injective fun _ _ h ↦ Nat.succ.inj h)
    have hq := Real.add_one_le_exp (-1 / 4 : ℝ)
    rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by ring, Real.exp_neg] at hq
    have hq4 : Real.exp (1 / 4) ≤ 4 / 3 := by
      have h1 : Real.exp (1 / 4) ≤ (3 / 4 : ℝ)⁻¹ :=
        (le_inv_comm₀ (by norm_num) (Real.exp_pos _)).mp (by linarith)
      linarith
    have hsq : Real.exp (1 / 2) = Real.exp (1 / 4) * Real.exp (1 / 4) := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 4)]
  have hx_mem : MemWeightedIntProcess ℱ P τ a 2 0 x := by
    refine ⟨adapted_indicator_discreteTail, fun n ↦ isCadlag_indicator_Iio_nat n, ?_⟩
    have hinner (n : ℕ) : (∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ n},
        ENNReal.ofReal (a t n) * EReal.exp (((0 / 2 : ℝ) : EReal) *
          (cumulativeIntegral a t n : EReal)) * ENNReal.ofReal |x t n| ∂nnvolume) ^ (2 : ℝ) ≤
        EReal.exp (((2 / 2 * max (2 * (1 : ℝ) - 0) 0 : ℝ) : EReal) *
          (cumulativeIntegralAt a τ n : EReal)) := by
      have hle_in : ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ n},
          ENNReal.ofReal (a t n) * EReal.exp (((0 / 2 : ℝ) : EReal) *
            (cumulativeIntegral a t n : EReal)) * ENNReal.ofReal |x t n| ∂nnvolume ≤
          cumulativeIntegralAt a τ n := by
        calc _ ≤ ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ n}, ENNReal.ofReal (a t n) ∂nnvolume := by
              refine setLIntegral_mono' (measurableSet_le WithTop.continuous_coe.measurable
                measurable_const) fun t _ ↦ ?_
              have hax : ENNReal.ofReal |x t n| ≤ 1 := by dsimp only [x]; split_ifs <;> simp
              simp only [zero_div, EReal.coe_zero, zero_mul, EReal.exp_zero, mul_one]
              exact (mul_le_mul_of_nonneg_left hax zero_le).trans (by simp)
          _ = cumulativeIntegralAt a τ n := by rw [cumulativeIntegralAt_eq_lintegral_le]
      refine (ENNReal.rpow_le_rpow hle_in zero_le_two).trans ?_
      rw [hcum_τ, show (2 / 2 * max (2 * (1 : ℝ) - 0) 0 : ℝ) = 2 by norm_num,
        EReal.coe_ennreal_ofReal, max_eq_left (by positivity), ← EReal.coe_mul, EReal.exp_coe,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two, Real.rpow_two]
      refine ENNReal.ofReal_le_ofReal ?_
      set u : ℝ := (1 / 4 : ℝ) * ((n : ℝ) + 1)
      have _hu : 0 ≤ u := by positivity
      have hlin : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      calc u ^ 2 ≤ Real.exp u ^ 2 := by gcongr
        _ = Real.exp (2 * u) := by rw [← Real.exp_nat_mul]; norm_cast
    exact (lintegral_mono hinner).trans_lt hexp_ok
  have hξ_mem : MemWeightedStoppingLp ℱ P hτ a 2 0 ξ := ⟨stronglyMeasurable_const, by simp [ξ]⟩
  have ha_prog : IsProgressive ℱ a := isProgressive_const ℱ (1 / 4)
  have hsum_lin : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * wReal n) := by
    refine ((summable_geometric_of_lt_one (r := 3 / 4) (by norm_num) (by norm_num)).mul_left
      2).of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity) (by positivity)) fun k ↦ ?_
    have h1 : ((k : ℝ) + 1) ≤ (3 / 2 : ℝ) ^ k * 2 := by
      induction k with
      | zero => norm_num
      | succ k ihk =>
        have hpow : (3 / 2 : ℝ) ^ (k + 1) = 3 / 2 * (3 / 2) ^ k := pow_succ' _ _
        have h1p : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        push_cast; nlinarith
    calc ((k : ℝ) + 1) * wReal k ≤ ((3 / 2 : ℝ) ^ k * 2) * ((1 / 2 : ℝ) ^ (k + 1)) := by
          dsimp only [wReal]; gcongr
      _ = ((3 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) * (2 * (1 / 2 : ℝ)) := by rw [pow_succ']; ring
      _ = (3 / 4 : ℝ) ^ k := by rw [← mul_pow]; norm_num
      _ ≤ 2 * (3 / 4 : ℝ) ^ k := by linarith [show (0 : ℝ) ≤ (3 / 4 : ℝ) ^ k by positivity]
  have hle_ok : ∀ t : ℝ≥0, x t ≤ᵐ[P] fun ω ↦ P[fun ω' ↦ ξ ω' + (1 : ℝ) *
      ∫ s in {s : ℝ≥0 | (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ ω'},
        a s ω' * x s ω' ∂nnvolume | ℱ t] ω := fun t ↦ by
    have htail_int := integrable_tail_discreteTail (fun _ ↦ rfl) (fun _ ↦ by positivity)
      hsum_lin (by norm_num : (0 : ℝ) ≤ 1 / 4) t
    have hcm := condExp_mono (m := ℱ t) (integrable_const 1)
      ((integrable_const 1).add (htail_int.const_mul 1)) (Eventually.of_forall fun ω' ↦ by
        have hnn : 0 ≤ ∫ s in {s : ℝ≥0 | (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧
            (s : WithTop ℝ≥0) ≤ τ ω'}, a s ω' * x s ω' ∂nnvolume :=
          setIntegral_nonneg (measurableSet_lt_le_set' t (τ ω')) fun s _ ↦
            mul_nonneg (by norm_num) (by dsimp only [x]; split_ifs <;> norm_num)
        change (1 : ℝ) ≤ 1 + 1 * _; linarith)
    filter_upwards [hcm] with ω hω
    rw [condExp_const (ℱ.le t) (1 : ℝ)] at hω
    change (if (t : WithTop ℝ≥0) < τ ω then (1 : ℝ) else 0) ≤ _
    have hω' : (1 : ℝ) ≤ P[fun ω' ↦ ξ ω' + (1 : ℝ) * ∫ s in {s : ℝ≥0 | (t : WithTop ℝ≥0) <
        (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ ω'}, a s ω' * x s ω' ∂nnvolume | ℱ t] ω := hω
    split_ifs <;> linarith
  have hconc := ae_le_condExp_mul_exp_of_memWeightedIntProcess hτ Real.HolderConjugate.two_two
    zero_le_one ha_prog (fun _ _ ↦ by norm_num) hx_mem
    (fun t n ↦ by dsimp only [x]; split_ifs <;> norm_num)
    (fun _ ↦ zero_le_one) hξ_mem hexp_ok hle_ok
  exact ⟨ℕ, inferInstance, P, inferInstance, ℱ, τ, hτ, 2, 2, 1, 0, a, x, ξ,
    inferInstance, zero_lt_one, discreteTail_unbounded, Real.HolderConjugate.two_two,
    (fun h ↦ by
      have h0 := congrFun (congrFun h 0) 0
      dsimp only [x, τ, discreteTailStoppingTime] at h0; simp at h0),
    (fun h ↦ by have h0 := congrFun h 0; simp [ξ] at h0),
    (fun _ _ ↦ by norm_num), ha_prog, (fun t n ↦ by dsimp only [x]; split_ifs <;> norm_num),
    hx_mem, (fun _ ↦ zero_le_one), hξ_mem, hexp_ok, hle_ok, hconc⟩

private lemma heavyTail_hle (wReal : ℕ → ℝ) (hwReal_pos : ∀ n, 0 < wReal n)
    (hw_sum : ∑' n : ℕ, ENNReal.ofReal (wReal n) = 1)
    (hP_real_ge : ∀ m : ℕ, (discreteTailMeasure (fun n ↦ ENNReal.ofReal (wReal n))).real
      {n : ℕ | m ≤ n} = ((m : ℝ) + 1)⁻¹ ^ 3)
    (hsum_sq : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * wReal n)) :
    let P := discreteTailMeasure (fun n ↦ ENNReal.ofReal (wReal n))
    let a : ℝ≥0 → ℕ → ℝ := fun _ _ ↦ 10
    let x : ℝ≥0 → ℕ → ℝ :=
      fun t n ↦ if (t : WithTop ℝ≥0) < discreteTailStoppingTime n then 1 else 0
    ∀ t : ℝ≥0, x t ≤ᵐ[P] fun ω ↦ P[fun ω' ↦ (0 : ℝ) + (1 : ℝ) *
      ∫ s in {s : ℝ≥0 | (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧
        (s : WithTop ℝ≥0) ≤ discreteTailStoppingTime ω'},
        a s ω' * x s ω' ∂nnvolume | discreteTailFiltration t] ω := by
  intro P a x t
  let w : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (wReal n)
  have hw_pos (n : ℕ) : 0 < w n := ENNReal.ofReal_pos.mpr (hwReal_pos n)
  have : IsProbabilityMeasure P := isProbabilityMeasure_discreteTail hw_sum
  have hsum_lin : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) * wReal k) :=
    hsum_sq.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity) (hwReal_pos k).le)
      fun k ↦ mul_le_mul_of_nonneg_right (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; nlinarith)
        (hwReal_pos k).le
  have htail_int := integrable_tail_discreteTail (fun _ ↦ rfl) (fun k ↦ (hwReal_pos k).le)
    hsum_lin (by norm_num : (0 : ℝ) ≤ 10) t
  let Y : ℕ → ℝ := fun ω' ↦ (0 : ℝ) + (1 : ℝ) * ∫ s in {s : ℝ≥0 | (t : WithTop ℝ≥0) <
    (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ discreteTailStoppingTime ω'}, a s ω' * x s ω' ∂nnvolume
  have hY_int : Integrable Y P := (integrable_const 0).add (htail_int.const_mul 1)
  have hcond_nn : ∀ n, 0 ≤ P[Y | discreteTailFiltration t] n :=
    (discreteTail_ae_iff hw_pos _).mp (condExp_nonneg (Eventually.of_forall fun ω' ↦
      add_nonneg le_rfl (mul_nonneg zero_le_one (setIntegral_nonneg
        (measurableSet_lt_le_set' t (discreteTailStoppingTime ω'))
        fun s _ ↦ by dsimp only [a, x]; split_ifs <;> positivity))))
  change ∀ᵐ n ∂discreteTailMeasure w, x t n ≤ P[Y | discreteTailFiltration t] n
  rw [discreteTail_ae_iff hw_pos]; intro n
  by_cases hn : (t : WithTop ℝ≥0) < discreteTailStoppingTime n
  · let m : ℕ := ⌊(t : ℝ)⌋₊
    have hce := condExp_atom_discreteTail hw_sum hw_pos t hY_int n
      ((mem_atom_discreteTail_iff t n).mp hn)
    have hY_lb (k : ℕ) (hk : m + 1 ≤ k) : 10 * ((k - m : ℕ) : ℝ) ≤ Y k := by
      have ht_lt : (t : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one (t : ℝ)
      have hm1_le_k : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
      have ht_le_k1 : t ≤ ((k + 1 : ℕ) : ℝ≥0) := by
        rw [← NNReal.coe_le_coe]; push_cast; linarith
      have hset_eq : {s : ℝ≥0 | (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧
          (s : WithTop ℝ≥0) ≤ discreteTailStoppingTime k} = Set.Ioc t ((k + 1 : ℕ) : ℝ≥0) := by
        ext s; simp only [Set.mem_ofPred_eq, Set.mem_Ioc]
        change (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧
          (s : WithTop ℝ≥0) ≤ (((k + 1 : ℕ) : ℝ≥0) : WithTop ℝ≥0) ↔ _
        rw [WithTop.coe_lt_coe, WithTop.coe_le_coe]
      have hae_x : ∀ᵐ s ∂nnvolume, s ∈ Set.Ioc t ((k + 1 : ℕ) : ℝ≥0) →
          a s k * x s k = (10 : ℝ) := by
        have hne : ∀ᵐ s ∂nnvolume, s ≠ ((k + 1 : ℕ) : ℝ≥0) := by rw [ae_iff]; simp
        filter_upwards [hne] with s hsne hs
        have hlt : (s : WithTop ℝ≥0) < discreteTailStoppingTime k := by
          dsimp only [discreteTailStoppingTime]
          change (s : WithTop ℝ≥0) < (((k + 1 : ℕ) : ℝ≥0) : WithTop ℝ≥0)
          rw [WithTop.coe_lt_coe]; exact lt_of_le_of_ne hs.2 hsne
        dsimp only [a, x]; rw [ite_eq_left hlt, mul_one]
      have hint_val : ∫ s in Set.Ioc t ((k + 1 : ℕ) : ℝ≥0), a s k * x s k ∂nnvolume =
          10 * (((k + 1 : ℕ) : ℝ) - (t : ℝ)) := by
        rw [setIntegral_congr_ae measurableSet_Ioc hae_x, setIntegral_const, smul_eq_mul,
          Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal,
          NNReal.coe_sub ht_le_k1, mul_comm]; push_cast; rfl
      dsimp only [Y]; rw [zero_add, one_mul, hset_eq, hint_val]
      rw [show ((k - m : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) by exact_mod_cast Nat.cast_sub (by omega),
        show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; rfl]
      nlinarith
    have hpw (k : ℕ) : (∑ j ∈ Finset.Icc 1 (m + 1), if m + j ≤ k then (10 : ℝ) else 0) ≤
        if m ≤ k then Y k else 0 := by
      by_cases hk : m + 1 ≤ k
      · rw [ite_eq_left (by omega : m ≤ k), ← Finset.sum_filter]
        have hsub : (Finset.Icc 1 (m + 1)).filter (fun j ↦ m + j ≤ k) ⊆ Finset.Icc 1 (k - m) :=
          fun j hj ↦ by rw [Finset.mem_filter, Finset.mem_Icc] at hj
                        rw [Finset.mem_Icc]; exact ⟨hj.1.1, by omega⟩
        calc ∑ _j ∈ (Finset.Icc 1 (m + 1)).filter (fun j ↦ m + j ≤ k), (10 : ℝ)
            ≤ ((Finset.Icc 1 (k - m)).card : ℝ) * 10 := by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub))
                (by norm_num)
          _ ≤ Y k := by
              rw [Nat.card_Icc]; simpa using (by linarith [hY_lb k hk] :
                ((k - m : ℕ) : ℝ) * 10 ≤ Y k)
      · rw [Finset.sum_eq_zero fun j hj ↦ ite_eq_right (by rw [Finset.mem_Icc] at hj; omega)]
        split_ifs
        · exact add_nonneg le_rfl (mul_nonneg zero_le_one (setIntegral_nonneg
            (measurableSet_lt_le_set' t (discreteTailStoppingTime k))
            fun s _ ↦ by dsimp only [a, x]; split_ifs <;> positivity))
        · exact le_rfl
    have hterm_int (j : ℕ) : Integrable (fun k : ℕ ↦ if m + j ≤ k then (10 : ℝ) else 0) P :=
      Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 10
        (Eventually.of_forall fun k ↦ by split_ifs <;> norm_num)
    have hsum_int : ∑ j ∈ Finset.Icc 1 (m + 1), ∫ k : ℕ, (if m + j ≤ k then (10 : ℝ) else 0) ∂P ≤
        ∫ k in {k : ℕ | m ≤ k}, Y k ∂P := by
      have hind_Y : (fun k : ℕ ↦ if m ≤ k then Y k else 0) = {k : ℕ | m ≤ k}.indicator Y := by
        ext k; by_cases hk : m ≤ k <;> simp [hk]
      rw [← integral_finsetSum _ fun j _ ↦ hterm_int j,
        ← integral_indicator (s := {k : ℕ | m ≤ k}) .of_discrete, ← hind_Y]
      exact integral_mono (integrable_finsetSum _ fun j _ ↦ hterm_int j)
        (hind_Y.symm ▸ hY_int.indicator .of_discrete) hpw
    have heach (j : ℕ) (hj : j ∈ Finset.Icc 1 (m + 1)) :
        10 * (8 * ((m : ℝ) + 1) ^ 3)⁻¹ ≤ ∫ k : ℕ, (if m + j ≤ k then (10 : ℝ) else 0) ∂P := by
      have hind_j : ∫ k : ℕ, (if m + j ≤ k then (10 : ℝ) else 0) ∂P =
          10 * P.real {k : ℕ | m + j ≤ k} := by
        have heq : (fun k : ℕ ↦ if m + j ≤ k then (10 : ℝ) else 0) =
            {k : ℕ | m + j ≤ k}.indicator (fun _ ↦ (10 : ℝ)) := by
          ext k; by_cases hk : m + j ≤ k <;> simp [hk]
        rw [heq, integral_indicator_const _ .of_discrete, smul_eq_mul, mul_comm]
      rw [hind_j, hP_real_ge (m + j)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [Finset.mem_Icc] at hj; rw [inv_pow]
      have hcub : (((m + j : ℕ) : ℝ) + 1) ^ 3 ≤ 8 * ((m : ℝ) + 1) ^ 3 :=
        calc (((m + j : ℕ) : ℝ) + 1) ^ 3
            ≤ (2 * ((m : ℝ) + 1)) ^ 3 := by
              gcongr; exact_mod_cast (by omega : m + j + 1 ≤ 2 * (m + 1))
          _ = 8 * ((m : ℝ) + 1) ^ 3 := by ring
      exact inv_anti₀ (by positivity) hcub
    have h_lb : 10 * ((m : ℝ) + 1) * (8 * ((m : ℝ) + 1) ^ 3)⁻¹ ≤ ∫ k in {k : ℕ | m ≤ k}, Y k ∂P :=
      calc 10 * ((m : ℝ) + 1) * (8 * ((m : ℝ) + 1) ^ 3)⁻¹
          = ∑ _j ∈ Finset.Icc 1 (m + 1), 10 * (8 * ((m : ℝ) + 1) ^ 3)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]; push_cast; ring
        _ ≤ ∑ j ∈ Finset.Icc 1 (m + 1), ∫ k : ℕ, (if m + j ≤ k then (10 : ℝ) else 0) ∂P :=
            Finset.sum_le_sum heach
        _ ≤ ∫ k in {k : ℕ | m ≤ k}, Y k ∂P := hsum_int
    have h_ge_one : 1 ≤ (∫ k in {k : ℕ | m ≤ k}, Y k ∂P) / P.real {k : ℕ | m ≤ k} := by
      rw [hP_real_ge m, le_div_iff₀ (by positivity)]
      have _hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      calc 1 * ((m : ℝ) + 1)⁻¹ ^ 3 ≤ (10 * ((m : ℝ) + 1) / 8) * (((m : ℝ) + 1) ^ 3)⁻¹ := by
            rw [one_mul, inv_pow]; exact le_mul_of_one_le_left (by positivity) (by linarith)
        _ = 10 * ((m : ℝ) + 1) * (8 * ((m : ℝ) + 1) ^ 3)⁻¹ := by field_simp
        _ ≤ ∫ k in {k : ℕ | m ≤ k}, Y k ∂P := h_lb
    dsimp only [x]; rw [ite_eq_left hn, hce]; exact h_ge_one
  · simp only [x, hn, ↓reduceIte]; exact hcond_nn n

/-- **Sharpness counterexample without exponential moment on `cumulativeIntegralAt`**: on `ℕ` with
heavy-tailed distribution `P({n}) = (n + 1)⁻³ - (n + 2)⁻³` (`P(τ ≥ k) = k⁻³`), the unbounded
stopping time `τ n = n + 1`, `a ≡ 10`, `l = 1`, `θ = 0`, `p = q = 2`, `ξ ≡ 0`, and
`x t n = 1_{t < τ n}` satisfy `MemWeightedStoppingLp`, `MemWeightedIntProcess` (`E[τ²] < ∞`),
and `x t ≤ᵐ[P] P[ξ + ∫_{t < s ≤ τ} 10 x(s) ds | ℱ t]` for every `t`, yet
`∫⁻ ω, EReal.exp (2 * cumulativeIntegralAt a τ ω) ∂P = ⊤` and `x 0 = 1 > 0` violates the conclusion
at `t = 0`. -/
theorem exists_counterexample_randomHorizon_no_exp_moment :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
      (a x : ℝ≥0 → Ω → ℝ) (ξ : Ω → ℝ),
      Nontrivial Ω ∧ (∀ k : ℕ, ∃ ω : Ω, (k : WithTop ℝ≥0) < τ ω) ∧
        (∀ t ω, 0 ≤ a t ω) ∧ IsProgressive ℱ a ∧
        (∀ t ω, 0 ≤ x t ω) ∧ MemWeightedIntProcess ℱ P τ a 2 0 x ∧
        (∀ ω, 0 ≤ ξ ω) ∧ MemWeightedStoppingLp ℱ P hτ a 2 0 ξ ∧
        (∀ t : ℝ≥0, x t ≤ᵐ[P] fun ω ↦ P[fun ω' ↦ ξ ω' + (1 : ℝ) *
          ∫ s in {s : ℝ≥0 | (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ ω'},
            a s ω' * x s ω' ∂nnvolume | ℱ t] ω) ∧
        (∫⁻ ω, EReal.exp (((2 / 2 * max (2 * (1 : ℝ) - 0) 0 : ℝ) : EReal) *
          (cumulativeIntegralAt a τ ω : EReal)) ∂P = ⊤) ∧
        ¬ (x 0 ≤ᵐ[P] fun ω ↦ P[fun ω' ↦ ξ ω' * Real.exp ((1 : ℝ) *
          ∫ s in {s : ℝ≥0 | (0 : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ ω'},
            a s ω' ∂nnvolume) | ℱ 0] ω) := by
  let wReal : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹ ^ 3 - ((n : ℝ) + 2)⁻¹ ^ 3
  have hwReal_pos (n : ℕ) : 0 < wReal n := by
    have hlt : ((n : ℝ) + 2)⁻¹ < ((n : ℝ) + 1)⁻¹ :=
      inv_strictAnti₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1) (by linarith)
    exact sub_pos.mpr (pow_lt_pow_left₀ hlt (by positivity) (by norm_num))
  let w : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (wReal n)
  have hw_pos (n : ℕ) : 0 < w n := ENNReal.ofReal_pos.mpr (hwReal_pos n)
  have hw_tail (m : ℕ) : ∑' k : ℕ, w (m + k) = ENNReal.ofReal (((m : ℝ) + 1)⁻¹ ^ 3) := by
    let f : ℕ → ℝ := fun k ↦ ((m : ℝ) + (k : ℝ) + 1)⁻¹ ^ 3
    have hsum_range (N : ℕ) : ∑ k ∈ Finset.range N, wReal (m + k) = f 0 - f N := by
      have heq (k : ℕ) : wReal (m + k) = f k - f (k + 1) := by
        dsimp only [wReal, f]; push_cast; ring_nf
      simp_rw [heq]; exact Finset.sum_range_sub' f N
    have htend : Tendsto f atTop (𝓝 0) := by
      have h_le (k : ℕ) : f k ≤ (1 / ((k : ℝ) + 1)) ^ 3 := by
        dsimp only [f]; rw [one_div]; gcongr; linarith
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun k ↦ by dsimp only [f]; positivity) h_le
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 3
    have hhs : HasSum (fun k ↦ wReal (m + k)) (f 0) :=
      (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ (hwReal_pos (m + k)).le) (f 0)).mpr (by
        simp_rw [hsum_range]; simpa using tendsto_const_nhds.sub htend)
    dsimp only [w]
    rw [(ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (hwReal_pos (m + k)).le) hhs.summable).symm,
      hhs.tsum_eq]; simp [f]
  have hw_sum : ∑' n : ℕ, w n = 1 := by simpa using hw_tail 0
  let P : Measure ℕ := discreteTailMeasure w
  have : IsProbabilityMeasure P := isProbabilityMeasure_discreteTail hw_sum
  have hP_real_ge (m : ℕ) : P.real {n : ℕ | m ≤ n} = ((m : ℝ) + 1)⁻¹ ^ 3 := by
    have hP_ge : P {n : ℕ | m ≤ n} = ENNReal.ofReal (((m : ℝ) + 1)⁻¹ ^ 3) := by
      rw [discreteTailMeasure_apply, ← hw_tail m, ← tsum_subtype {n : ℕ | m ≤ n} w]
      let e : ℕ ≃ {n : ℕ // m ≤ n} :=
        { toFun := fun k ↦ ⟨m + k, Nat.le_add_right m k⟩
          invFun := fun n ↦ n.1 - m
          left_inv := fun k ↦ by simp
          right_inv := fun n ↦ by ext; exact Nat.add_sub_cancel' n.2 }
      exact (e.tsum_eq (fun n : {n : ℕ // m ≤ n} ↦ w n.1)).symm
    rw [Measure.real_def, hP_ge, ENNReal.toReal_ofReal (by positivity)]
  have hbound_w (n : ℕ) : (((n : ℝ) + 1) ^ 2) * wReal n ≤ 7 * ((n : ℝ) + 1)⁻¹ ^ 2 := by
    let y : ℝ := ((n : ℝ) + 1)
    have hy1 : 1 ≤ y := by dsimp only [y]; linarith
    have hw_eq : wReal n = ((y + 1) ^ 3 - y ^ 3) / (y ^ 3 * (y + 1) ^ 3) := by
      dsimp only [wReal, y]; rw [show (n : ℝ) + 2 = (n : ℝ) + 1 + 1 by ring]; field_simp
    rw [show (n : ℝ) + 1 = y by rfl, hw_eq]
    calc y ^ 2 * (((y + 1) ^ 3 - y ^ 3) / (y ^ 3 * (y + 1) ^ 3))
        = ((y + 1) ^ 3 - y ^ 3) / (y * (y + 1) ^ 3) := by field_simp
      _ ≤ (7 * y ^ 2) / (y * y ^ 3) :=
          div_le_div₀ (by positivity) (by nlinarith) (by positivity) (by gcongr; linarith)
      _ = 7 * y⁻¹ ^ 2 := by field_simp
  have hsum_sq : Summable (fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2) * wReal n) := by
    have hinv2 := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective
      (fun a b h ↦ by dsimp only at h; omega : Function.Injective (fun n : ℕ ↦ n + 1))
    have hinv2' : Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ ^ 2) := by
      simpa [Function.comp_def] using hinv2
    exact (hinv2'.mul_left 7).of_nonneg_of_le
      (fun n ↦ mul_nonneg (by positivity) (hwReal_pos n).le) hbound_w
  let ℱ := discreteTailFiltration; let τ := discreteTailStoppingTime
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_discreteTail
  let a : ℝ≥0 → ℕ → ℝ := fun _ _ ↦ 10
  let x : ℝ≥0 → ℕ → ℝ := fun t n ↦ if (t : WithTop ℝ≥0) < τ n then 1 else 0
  let ξ : ℕ → ℝ := fun _ ↦ 0
  have hx_mem : MemWeightedIntProcess ℱ P τ a 2 0 x := by
    refine ⟨adapted_indicator_discreteTail, fun n ↦ isCadlag_indicator_Iio_nat n, ?_⟩
    have hinner (n : ℕ) : (∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ n},
        ENNReal.ofReal (a t n) * EReal.exp (((0 / 2 : ℝ) : EReal) *
          (cumulativeIntegral a t n : EReal)) * ENNReal.ofReal |x t n| ∂nnvolume) ^ (2 : ℝ) ≤
        ENNReal.ofReal (100 * ((n : ℝ) + 1) ^ 2) := by
      have hle_in : ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ n}, ENNReal.ofReal (a t n) *
          EReal.exp (((0 / 2 : ℝ) : EReal) * (cumulativeIntegral a t n : EReal)) *
          ENNReal.ofReal |x t n| ∂nnvolume ≤ ENNReal.ofReal (10 * ((n : ℝ) + 1)) := by
        calc _ ≤ ∫⁻ _ in Set.Iic ((n + 1 : ℕ) : ℝ≥0), ENNReal.ofReal 10 ∂nnvolume := by
              rw [show {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ τ n} = Set.Iic ((n + 1 : ℕ) : ℝ≥0) by
                ext t; dsimp only [τ, discreteTailStoppingTime]
                change (t : WithTop ℝ≥0) ≤ (((n + 1 : ℕ) : ℝ≥0) : WithTop ℝ≥0) ↔ _
                rw [WithTop.coe_le_coe]; simp]
              refine lintegral_mono fun t ↦ ?_
              have hax : ENNReal.ofReal |x t n| ≤ 1 := by dsimp only [x]; split_ifs <;> simp
              simp only [a, zero_div, EReal.coe_zero, zero_mul, EReal.exp_zero, mul_one]
              exact (mul_le_mul_of_nonneg_left hax zero_le).trans (by simp)
          _ = ENNReal.ofReal (10 * ((n : ℝ) + 1)) := by
              rw [setLIntegral_const, nnvolume_Iic, ENNReal.coe_natCast,
                ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]; push_cast; ring_nf
      refine (ENNReal.rpow_le_rpow hle_in zero_le_two).trans ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two, Real.rpow_two]
      exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
    refine (lintegral_mono hinner).trans_lt ?_
    dsimp only [P, discreteTailMeasure, w]; rw [lintegral_sum_measure]
    have hsm (n : ℕ) : ∫⁻ a, ENNReal.ofReal (100 * ((a : ℝ) + 1) ^ 2)
        ∂(ENNReal.ofReal (wReal n) • Measure.dirac n) =
        ENNReal.ofReal (100 * (((n : ℝ) + 1) ^ 2 * wReal n)) := by
      rw [lintegral_smul_measure, lintegral_dirac' _ .of_discrete, smul_eq_mul,
        ← ENNReal.ofReal_mul (hwReal_pos n).le]
      congr 1; ring
    simp_rw [hsm]; exact (hsum_sq.mul_left 100).tsum_ofReal_lt_top
  have hexp_eq_top : ∫⁻ ω, EReal.exp (((2 / 2 * max (2 * (1 : ℝ) - 0) 0 : ℝ) : EReal) *
      (cumulativeIntegralAt a τ ω : EReal)) ∂P = ⊤ := by
    rw [show (2 / 2 * max (2 * (1 : ℝ) - 0) 0 : ℝ) = 2 by norm_num]
    refine eq_top_iff.mpr (le_of_tendsto_of_tendsto' ENNReal.tendsto_nat_nhds_top
      tendsto_const_nhds fun N ↦ ?_)
    let n : ℕ := 2 ^ 6 * 5040 * N
    have hcum : cumulativeIntegralAt a τ n = ENNReal.ofReal (10 * ((n : ℝ) + 1)) := by
      rw [cumulativeIntegralAt_coe a rfl, cumulativeIntegral_apply]
      simp only [a, setLIntegral_const, nnvolume_Ioc, tsub_zero]
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by norm_num)]
      congr 2; push_cast; rfl
    have hterm_le : w n * EReal.exp (((2 : ℝ) : EReal) * (cumulativeIntegralAt a τ n : EReal)) ≤
        ∫⁻ ω, EReal.exp (((2 : ℝ) : EReal) * (cumulativeIntegralAt a τ ω : EReal)) ∂P := by
      dsimp only [P, discreteTailMeasure]; rw [lintegral_sum_measure]
      exact le_trans (by simp) (le_tsum (f := fun k : ℕ ↦ ∫⁻ ω, EReal.exp (((2 : ℝ) : EReal) *
        (cumulativeIntegralAt a τ ω : EReal)) ∂(w k • Measure.dirac k)) n)
    refine le_trans ?_ hterm_le
    have hw_lb : ((n : ℝ) + 2)⁻¹ ^ 6 ≤ wReal n := by
      let y : ℝ := ((n : ℝ) + 1)
      have hy1 : 1 ≤ y := by dsimp only [y]; linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
      have heq : wReal n = ((y + 1) ^ 3 - y ^ 3) / (y ^ 3 * (y + 1) ^ 3) := by
        dsimp only [wReal, y]; rw [show (n : ℝ) + 2 = (n : ℝ) + 1 + 1 by ring]; field_simp
      have hnum : 1 ≤ (y + 1) ^ 3 - y ^ 3 := by
        have _hy0 : 0 ≤ y := by linarith
        nlinarith [sq_nonneg y]
      have hden : y ^ 3 * (y + 1) ^ 3 ≤ (y + 1) ^ 6 :=
        calc y ^ 3 * (y + 1) ^ 3 ≤ (y + 1) ^ 3 * (y + 1) ^ 3 := by gcongr; linarith
          _ = (y + 1) ^ 6 := by ring
      rw [heq, show (n : ℝ) + 2 = y + 1 by dsimp only [y]; ring, inv_pow, ← one_div]
      exact div_le_div₀ (sub_nonneg.mpr (by gcongr; linarith)) hnum (by positivity) hden
    have hexp_lb : (20 * ((n : ℝ) + 1)) ^ 7 / (Nat.factorial 7 : ℝ) ≤
        Real.exp (2 * (10 * ((n : ℝ) + 1))) := by
      rw [show 2 * (10 * ((n : ℝ) + 1)) = 20 * ((n : ℝ) + 1) by ring]
      exact Real.pow_div_factorial_le_exp (20 * ((n : ℝ) + 1)) (by positivity) 7
    have hprod_lb : (N : ℝ) ≤ wReal n * Real.exp (2 * (10 * ((n : ℝ) + 1))) := by
      have hdiv_lb : ((n : ℝ) + 1) / 2 ^ 6 ≤ ((n : ℝ) + 1) ^ 7 * ((n : ℝ) + 2)⁻¹ ^ 6 := by
        rw [inv_pow, le_mul_inv_iff₀ (by positivity)]
        calc ((n : ℝ) + 1) / 2 ^ 6 * ((n : ℝ) + 2) ^ 6
            ≤ ((n : ℝ) + 1) / 2 ^ 6 * (2 * ((n : ℝ) + 1)) ^ 6 := by gcongr; linarith
          _ = ((n : ℝ) + 1) ^ 7 := by ring
      calc (N : ℝ) ≤ ((n : ℝ) + 1) / (2 ^ 6 * 5040) := by dsimp only [n]; push_cast; linarith
        _ ≤ ((20 : ℝ) ^ 7 / 5040) * (((n : ℝ) + 1) / 2 ^ 6) := by
            have := le_mul_of_one_le_left (by positivity : 0 ≤ ((n : ℝ) + 1) / (2 ^ 6 * 5040))
              (by norm_num : (1 : ℝ) ≤ 20 ^ 7)
            linarith [show 20 ^ 7 * (((n : ℝ) + 1) / (2 ^ 6 * 5040)) =
              ((20 : ℝ) ^ 7 / 5040) * (((n : ℝ) + 1) / 2 ^ 6) by ring]
        _ ≤ ((20 : ℝ) ^ 7 / 5040) * (((n : ℝ) + 1) ^ 7 * ((n : ℝ) + 2)⁻¹ ^ 6) := by gcongr
        _ = ((n : ℝ) + 2)⁻¹ ^ 6 * ((20 * ((n : ℝ) + 1)) ^ 7 / (Nat.factorial 7 : ℝ)) := by
            rw [show (Nat.factorial 7 : ℝ) = 5040 by norm_num [Nat.factorial]]; ring
        _ ≤ wReal n * Real.exp (2 * (10 * ((n : ℝ) + 1))) :=
            mul_le_mul hw_lb hexp_lb (by positivity) (hwReal_pos n).le
    rw [hcum, EReal.coe_ennreal_ofReal, max_eq_left (by positivity), ← EReal.coe_mul, EReal.exp_coe]
    dsimp only [w]
    rw [← ENNReal.ofReal_mul (hwReal_pos n).le, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hprod_lb
  have hconc_fail : ¬ (x 0 ≤ᵐ[P] fun ω ↦ P[fun ω' ↦ ξ ω' * Real.exp ((1 : ℝ) *
      ∫ s in {s : ℝ≥0 | (0 : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ ω'},
        a s ω' ∂nnvolume) | ℱ 0] ω) := by
    intro hle0
    change ∀ᵐ n ∂discreteTailMeasure w, x 0 n ≤ P[fun ω' ↦ ξ ω' * Real.exp ((1 : ℝ) *
      ∫ s in {s : ℝ≥0 | (0 : WithTop ℝ≥0) < (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ ω'},
        a s ω' ∂nnvolume) | ℱ 0] n at hle0
    rw [discreteTail_ae_iff hw_pos] at hle0
    have h0 := hle0 0
    rw [show (fun ω' : ℕ ↦ ξ ω' * Real.exp ((1 : ℝ) * ∫ s in {s : ℝ≥0 | (0 : WithTop ℝ≥0) <
        (s : WithTop ℝ≥0) ∧ (s : WithTop ℝ≥0) ≤ τ ω'}, a s ω' ∂nnvolume)) = 0 by ext; simp [ξ],
      condExp_zero] at h0
    simp only [x, τ, discreteTailStoppingTime, zero_add, Nat.cast_one, WithTop.coe_zero,
      zero_lt_one, ↓reduceIte, Pi.zero_apply] at h0
    norm_num at h0
  exact ⟨ℕ, inferInstance, P, inferInstance, ℱ, τ, hτ, a, x, ξ,
    inferInstance, discreteTail_unbounded, (fun _ _ ↦ by norm_num), isProgressive_const ℱ 10,
    (fun t n ↦ by dsimp only [x]; split_ifs <;> norm_num), hx_mem, (fun _ ↦ le_rfl),
    ⟨stronglyMeasurable_const, by simp [ξ]⟩,
    heavyTail_hle wReal hwReal_pos hw_sum hP_real_ge hsum_sq, hexp_eq_top, hconc_fail⟩

end Witnesses

end PaperLib.ProbabilityTheory
