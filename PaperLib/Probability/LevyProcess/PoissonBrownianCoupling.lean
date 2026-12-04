module

public import PaperLib.Probability.LevyProcess.PoissonUniformSplit
public import Mathlib.Probability.BrownianMotion.Basic

import PaperLib.Probability.BrownianMotion.ReflectionHitting.IncrementTail
import PaperLib.Probability.Concentration.KmtCorollaries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Kurtz Poisson--Brownian Strong Approximation

This module proves Kurtz's (1978) strong approximation lemma realizing a standard unit-rate
Poisson process `N` and a standard real Brownian motion `W` on a common probability space so that
the normalized logarithmic coupling supremum

`kurtzCouplingSup N W ω = ⨆ t : ℝ≥0, |N t ω - t - W t ω| / Real.log (max 2 t)`

is Borel measurable, almost surely finite (the supremum set is `BddAbove` almost surely), has an
exponential tail bound `P {ω | a + x < Z ω} ≤ K * exp (-lam * x)`, has a finite moment
generating function in a neighborhood of `0`, and in particular has finite mean — proved
under standard Lean axioms via `komlos_major_tusnady_poisson`, uniform-split Poisson paths, and
Brownian increment reflection tails.

## Main declarations

- `ProbabilityTheory.IsBrownianReal.exists_continuous_measurable_modification`: constructs an
  everywhere-continuous, coordinatewise Borel-measurable modification of any `IsBrownianReal`
  vanishing identically at `0`.
- `ProbabilityTheory.kurtzCouplingSup`, `ProbabilityTheory.kurtzCouplingSup_def`,
  `ProbabilityTheory.kurtzCouplingSup_nonneg`, `ProbabilityTheory.measurable_kurtzCouplingSup`,
  `ProbabilityTheory.kurtzCoupling_scaled_sub_abs_le`: Kurtz's logarithmic supremum functional,
  measurability for càdlàg/continuous processes, and scaled uniform deviation bound.
- `ProbabilityTheory.kurtz_poisson_brownian_strong_approximation`: existence of a joint coupling
  `(N, W)` satisfying all conclusions of Kurtz's strong approximation lemma under standard Lean
  axioms.
- `ProbabilityTheory.kurtzCouplingSup_drift_eq_zero`,
  `ProbabilityTheory.not_kurtzCouplingSup_bddAbove_doubleDrift`: base-case and sharpness
  witnesses.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section ContinuousMeasurableModification

private noncomputable def nnratApprox (t : ℝ≥0) (n : ℕ) : {q : ℚ // 0 ≤ q} :=
  ⟨(⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℚ) / ((n : ℕ) + 1), by positivity⟩

private lemma nnratApprox_le (t : ℝ≥0) (n : ℕ) : ((nnratApprox t n).1 : ℝ) ≤ (t : ℝ) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  simp only [nnratApprox, Rat.cast_div, Rat.cast_natCast, Rat.cast_add, Rat.cast_one]
  exact (div_le_iff₀ hn).mpr (by
    simpa [mul_comm] using Nat.floor_le (mul_nonneg hn.le t.coe_nonneg))

private lemma sub_nnratApprox_lt (t : ℝ≥0) (n : ℕ) :
    (t : ℝ) - ((nnratApprox t n).1 : ℝ) < 1 / ((n : ℝ) + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlt := Nat.lt_floor_add_one (((n : ℝ) + 1) * (t : ℝ))
  simp only [nnratApprox, Rat.cast_div, Rat.cast_natCast, Rat.cast_add, Rat.cast_one]
  rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hn]
  linarith

private lemma nnratApprox_zero (n : ℕ) : nnratApprox 0 n = ⟨0, le_rfl⟩ := by
  ext; simp [nnratApprox]

/-- Every standard real Brownian motion `W₀` on `(Ω, P)` admits a `P`-modification `W` that is a
standard real Brownian motion with everywhere-continuous paths, identically `0` at `t = 0`, and
strictly Borel-measurable coordinates `W t` for all `t : ℝ≥0`. -/
theorem IsBrownianReal.exists_continuous_measurable_modification
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W₀ : ℝ≥0 → Ω → ℝ}
    (hW₀ : IsBrownianReal W₀ P) :
    ∃ W : ℝ≥0 → Ω → ℝ, (∀ t : ℝ≥0, W₀ t =ᵐ[P] W t) ∧ IsBrownianReal W P ∧
      (∀ ω, Continuous (W · ω)) ∧ (∀ t : ℝ≥0, Measurable (W t)) ∧ (∀ ω, W 0 ω = 0) := by
  classical
  let Qnn := {q : ℚ // 0 ≤ q}
  let toNN (q : Qnn) : ℝ≥0 := ⟨(q.1 : ℝ), Rat.cast_nonneg.mpr q.2⟩
  let V (q : Qnn) : Ω → ℝ := (hW₀.aemeasurable (toNN q)).mk (W₀ (toNN q))
  have hV_meas : ∀ q, Measurable (V q) := fun q ↦ (hW₀.aemeasurable (toNN q)).measurable_mk
  have hV_ae : ∀ q, V q =ᵐ[P] W₀ (toNN q) := fun q ↦
    (hW₀.aemeasurable (toNN q)).ae_eq_mk.symm
  let boxSet (m k K : ℕ) (q₁ q₂ : Qnn) : Set Ω :=
    if (q₁.1 : ℝ) ≤ m ∧ (q₂.1 : ℝ) ≤ m ∧ |(q₁.1 : ℝ) - (q₂.1 : ℝ)| < 1 / ((K : ℝ) + 1)
    then {ω | |V q₁ ω - V q₂ ω| ≤ 1 / ((k : ℝ) + 1)} else univ
  have hbox_meas : ∀ m k K q₁ q₂, MeasurableSet (boxSet m k K q₁ q₂) := by
    intro m k K q₁ q₂
    dsimp only [boxSet]
    split_ifs
    · exact measurableSet_le (continuous_abs.measurable.comp ((hV_meas q₁).sub (hV_meas q₂)))
        measurable_const
    · exact MeasurableSet.univ
  let Good : Set Ω := {ω | V ⟨0, le_rfl⟩ ω = 0} ∩
    ⋂ m : ℕ, ⋂ k : ℕ, ⋃ K : ℕ, ⋂ q₁ : Qnn, ⋂ q₂ : Qnn, boxSet m k K q₁ q₂
  have hGood_meas : MeasurableSet Good :=
    ((hV_meas ⟨0, le_rfl⟩) (measurableSet_singleton 0)).inter
      (MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun k ↦
        MeasurableSet.iUnion fun K ↦ MeasurableSet.iInter fun q₁ ↦
          MeasurableSet.iInter fun q₂ ↦ hbox_meas m k K q₁ q₂)
  have hGood_ae : ∀ᵐ ω ∂P, ω ∈ Good := by
    filter_upwards [hW₀.cont, hW₀.eval_zero_ae_eq_zero, ae_all_iff.mpr hV_ae] with ω hcont h0 hVq
    refine ⟨?_, ?_⟩
    · simp only [mem_ofPred_eq]
      have hto0 : toNN ⟨0, le_rfl⟩ = (0 : ℝ≥0) := Subtype.ext Rat.cast_zero
      rw [hVq ⟨0, le_rfl⟩, hto0]
      exact h0
    · simp only [mem_iInter, mem_iUnion]
      intro m k
      have hu : UniformContinuousOn (W₀ · ω) (Icc (0 : ℝ≥0) (m : ℝ≥0)) :=
        isCompact_Icc.uniformContinuousOn_of_continuous hcont.continuousOn
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hu
        (1 / ((k : ℝ) + 1)) (by positivity)
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt hδ_pos
      refine ⟨K, fun q₁ q₂ ↦ ?_⟩
      dsimp only [boxSet]
      split_ifs with hc
      · simp only [mem_ofPred_eq]
        rw [hVq q₁, hVq q₂]
        have hm₁ : toNN q₁ ∈ Icc (0 : ℝ≥0) (m : ℝ≥0) :=
          ⟨bot_le, Subtype.mk_le_mk.mpr (by exact_mod_cast hc.1)⟩
        have hm₂ : toNN q₂ ∈ Icc (0 : ℝ≥0) (m : ℝ≥0) :=
          ⟨bot_le, Subtype.mk_le_mk.mpr (by exact_mod_cast hc.2.1)⟩
        have hdist : dist (toNN q₁) (toNN q₂) < δ := by
          change |(q₁.1 : ℝ) - (q₂.1 : ℝ)| < δ
          exact hc.2.2.trans (by simpa [one_div] using hK)
        exact (hδ (toNN q₁) hm₁ (toNN q₂) hm₂ hdist).le
      · exact mem_univ _
  let fn (t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ := if ω ∈ Good then V (nnratApprox t n) ω else 0
  have hfn_meas : ∀ t n, Measurable (fn t n) := fun t n ↦
    (hV_meas (nnratApprox t n)).ite hGood_meas measurable_const
  have hGood_unif : ∀ ω ∈ Good, ∀ m k : ℕ, ∃ K : ℕ, ∀ q₁ q₂ : Qnn,
      (q₁.1 : ℝ) ≤ m → (q₂.1 : ℝ) ≤ m → |(q₁.1 : ℝ) - (q₂.1 : ℝ)| < 1 / ((K : ℝ) + 1) →
      |V q₁ ω - V q₂ ω| ≤ 1 / ((k : ℝ) + 1) := by
    intro ω hω m k
    have h2 := hω.2
    simp only [mem_iInter, mem_iUnion] at h2
    obtain ⟨K, hK⟩ := h2 m k
    refine ⟨K, fun q₁ q₂ h1 h2 h12 ↦ ?_⟩
    have hmem := hK q₁ q₂
    dsimp only [boxSet] at hmem
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨h1, h2, h12⟩ hnot] at hmem
    exact hmem
  have hfn_cauchy : ∀ t ω, CauchySeq (fun n ↦ fn t n ω) := by
    intro t ω
    by_cases hω : ω ∈ Good
    · rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      let m : ℕ := ⌈(t : ℝ)⌉₊
      obtain ⟨K, hK⟩ := hGood_unif ω hω m k
      refine ⟨2 * K + 2, fun n hn j hj ↦ ?_⟩
      simp only [fn, ite_eq_left_iff.mpr fun hc ↦ absurd hω hc, Real.dist_eq]
      have hqm1 : ((nnratApprox t n).1 : ℝ) ≤ m := (nnratApprox_le t n).trans (Nat.le_ceil _)
      have hqm2 : ((nnratApprox t j).1 : ℝ) ≤ m := (nnratApprox_le t j).trans (Nat.le_ceil _)
      have hd12 :
          |((nnratApprox t n).1 : ℝ) - ((nnratApprox t j).1 : ℝ)| < 1 / ((K : ℝ) + 1) := by
        have h1 : 0 ≤ (t : ℝ) - ((nnratApprox t n).1 : ℝ) := sub_nonneg.mpr (nnratApprox_le t n)
        have h2 : 0 ≤ (t : ℝ) - ((nnratApprox t j).1 : ℝ) := sub_nonneg.mpr (nnratApprox_le t j)
        have hd_n : (t : ℝ) - ((nnratApprox t n).1 : ℝ) < 1 / (2 * ((K : ℝ) + 1)) := by
          refine (sub_nnratApprox_lt t n).trans ?_
          have : (2 : ℝ) * ((K : ℝ) + 1) < (n : ℝ) + 1 := by
            exact_mod_cast (by omega : 2 * (K + 1) < n + 1)
          exact one_div_lt_one_div_of_lt (by positivity) this
        have hd_j : (t : ℝ) - ((nnratApprox t j).1 : ℝ) < 1 / (2 * ((K : ℝ) + 1)) := by
          refine (sub_nnratApprox_lt t j).trans ?_
          have : (2 : ℝ) * ((K : ℝ) + 1) < (j : ℝ) + 1 := by
            exact_mod_cast (by omega : 2 * (K + 1) < j + 1)
          exact one_div_lt_one_div_of_lt (by positivity) this
        have habs : |((nnratApprox t n).1 : ℝ) - ((nnratApprox t j).1 : ℝ)| ≤
            ((t : ℝ) - ((nnratApprox t n).1 : ℝ)) + ((t : ℝ) - ((nnratApprox t j).1 : ℝ)) :=
          abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
        have hsum : (1 : ℝ) / (2 * ((K : ℝ) + 1)) + 1 / (2 * ((K : ℝ) + 1)) =
            1 / ((K : ℝ) + 1) := by
          have hne : (K : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hne]
          ring
        linarith
      exact (hK _ _ hqm1 hqm2 hd12).trans_lt (by simpa [one_div] using hk)
    · exact ((tendsto_const_nhds (x := (0 : ℝ))).congr fun n ↦ by simp [fn, hω]).cauchySeq
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ limUnder atTop (fun n ↦ fn t n ω)
  have hW_tend : ∀ t ω, Tendsto (fun n ↦ fn t n ω) atTop (𝓝 (W t ω)) := fun t ω ↦
    (hfn_cauchy t ω).tendsto_limUnder
  have hW_meas : ∀ t, Measurable (W t) := fun t ↦
    measurable_of_tendsto_metrizable (hfn_meas t) (tendsto_pi_nhds.mpr fun ω ↦ hW_tend t ω)
  have hW_cont : ∀ ω, Continuous (W · ω) := by
    intro ω
    by_cases hω : ω ∈ Good
    · rw [continuous_iff_continuousAt]
      intro t
      let m : ℕ := ⌈(t : ℝ)⌉₊ + 1
      have htm : t < (m : ℝ≥0) := by
        change (t : ℝ) < (m : ℝ)
        have := Nat.le_ceil (t : ℝ)
        push_cast [m]; linarith
      have hcont_on : ContinuousOn (W · ω) (Icc 0 (m : ℝ≥0)) := by
        rw [Metric.continuousOn_iff]
        intro s hs ε hε
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        obtain ⟨K, hK⟩ := hGood_unif ω hω m k
        refine ⟨1 / (2 * ((K : ℝ) + 1)), by positivity, fun u hu hdu ↦ ?_⟩
        rw [Real.dist_eq]
        have hdiff_ev : ∀ᶠ n : ℕ in atTop, |fn u n ω - fn s n ω| ≤ 1 / ((k : ℝ) + 1) := by
          refine eventually_atTop.mpr ⟨2 * K + 2, fun n hn ↦ ?_⟩
          have hqm1 : ((nnratApprox u n).1 : ℝ) ≤ m :=
            (nnratApprox_le u n).trans (by exact_mod_cast hu.2)
          have hqm2 : ((nnratApprox s n).1 : ℝ) ≤ m :=
            (nnratApprox_le s n).trans (by exact_mod_cast hs.2)
          have hd12 : |((nnratApprox u n).1 : ℝ) - ((nnratApprox s n).1 : ℝ)| <
              1 / ((K : ℝ) + 1) := by
            have hd_u := sub_nnratApprox_lt u n
            have hd_s := sub_nnratApprox_lt s n
            have hnn_u := sub_nonneg.mpr (nnratApprox_le u n)
            have hnn_s := sub_nonneg.mpr (nnratApprox_le s n)
            have hdu_abs : |(u : ℝ) - (s : ℝ)| < 1 / (2 * ((K : ℝ) + 1)) := by
              simpa [NNReal.dist_eq] using hdu
            have hn2 : (2 : ℝ) * ((K : ℝ) + 1) < (n : ℝ) + 1 := by
              exact_mod_cast (by omega : 2 * (K + 1) < n + 1)
            have hn_frac : 1 / ((n : ℝ) + 1) < 1 / (2 * ((K : ℝ) + 1)) :=
              one_div_lt_one_div_of_lt (by positivity) hn2
            have htri : |((nnratApprox u n).1 : ℝ) - ((nnratApprox s n).1 : ℝ)| ≤
                |(u : ℝ) - (s : ℝ)| + 1 / ((n : ℝ) + 1) := by
              rw [abs_sub_le_iff]
              constructor <;> linarith [le_abs_self ((u : ℝ) - (s : ℝ)),
                neg_le_abs ((u : ℝ) - (s : ℝ))]
            have hsum : (1 : ℝ) / (2 * ((K : ℝ) + 1)) + 1 / (2 * ((K : ℝ) + 1)) =
                1 / ((K : ℝ) + 1) := by
              have hne : (K : ℝ) + 1 ≠ 0 := by positivity
              field_simp [hne]
              ring
            linarith
          simpa [fn, hω] using hK _ _ hqm1 hqm2 hd12
        have hlim_abs : Tendsto (fun n ↦ |fn u n ω - fn s n ω|) atTop (𝓝 |W u ω - W s ω|) :=
          ((hW_tend u ω).sub (hW_tend s ω)).abs
        exact (le_of_tendsto hlim_abs hdiff_ev).trans_lt (by simpa [one_div] using hk)
      exact (hcont_on t ⟨bot_le, htm.le⟩).continuousAt
        (mem_of_superset (Iio_mem_nhds htm) fun _ hx ↦ ⟨bot_le, hx.le⟩)
    · have heq : (W · ω) = fun _ ↦ (0 : ℝ) := by
        ext t
        exact tendsto_nhds_unique (hW_tend t ω)
          (tendsto_const_nhds.congr (fun n ↦ by simp [fn, hω]))
      rw [heq]; exact continuous_const
  have hW_zero : ∀ ω, W 0 ω = 0 := by
    intro ω
    refine tendsto_nhds_unique (hW_tend 0 ω) (tendsto_const_nhds.congr fun n ↦ ?_)
    dsimp only [fn]
    split_ifs with hω
    · rw [nnratApprox_zero]; exact hω.1.symm
    · rfl
  have hmod : ∀ t : ℝ≥0, W₀ t =ᵐ[P] W t := by
    intro t
    filter_upwards [hGood_ae, hW₀.cont, ae_all_iff.mpr hV_ae] with ω hω hcont hVq
    have hlim0 : Tendsto (fun n ↦ fn t n ω) atTop (𝓝 (W₀ t ω)) := by
      have hseq : Tendsto (fun n ↦ toNN (nnratApprox t n)) atTop (𝓝 t) := by
        have hlo : Tendsto (fun n : ℕ ↦ (t : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (t : ℝ)) := by
          simpa using (tendsto_const_nhds (x := (t : ℝ))).sub
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have hreal : Tendsto (fun n : ℕ ↦ (toNN (nnratApprox t n) : ℝ)) atTop (𝓝 (t : ℝ)) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
            (fun n ↦ by
              have hlt := sub_nnratApprox_lt t n
              change (t : ℝ) - 1 / ((n : ℝ) + 1) ≤ ((nnratApprox t n).1 : ℝ)
              linarith)
            (fun n ↦ nnratApprox_le t n)
        exact (NNReal.tendsto_coe (m := fun n ↦ toNN (nnratApprox t n)) (x := t)).mp hreal
      refine (hcont.continuousAt.tendsto.comp hseq).congr fun n ↦ ?_
      simp [fn, hω, hVq]
    exact tendsto_nhds_unique hlim0 (hW_tend t ω)
  have hW_br : IsBrownianReal W P :=
    ⟨hW₀.toIsPreBrownianReal.congr hmod, .of_forall hW_cont⟩
  exact ⟨W, hmod, hW_br, hW_cont, hW_meas, hW_zero⟩

end ContinuousMeasurableModification

section KurtzCouplingSup

variable {Ω : Type*}

private noncomputable def kurtzRatio (N : ℝ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (t : ℝ≥0) : ℝ :=
  |N (t : ℝ) ω - (t : ℝ) - W t ω| / Real.log (max (2 : ℝ) (t : ℝ))

private lemma log_max_two_pos (x : ℝ) : 0 < Real.log (max (2 : ℝ) x) :=
  Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_left 2 x))

private lemma log_max_two_ge_log_two (x : ℝ) : Real.log 2 ≤ Real.log (max (2 : ℝ) x) :=
  Real.log_le_log (by norm_num) (le_max_left 2 x)

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have h4 : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
  have hlog : (1 : ℝ) < Real.log 4 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) h4
  have h4_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  linarith

private lemma kurtzRatio_nonneg (N : ℝ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ≥0) :
    0 ≤ kurtzRatio N W ω t :=
  div_nonneg (abs_nonneg _) (log_max_two_pos _).le

/-- Kurtz logarithmic coupling supremum:
`⨆ t : ℝ≥0, |N t ω - t - W t ω| / Real.log (max 2 t)`. -/
noncomputable def kurtzCouplingSup (N : ℝ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  ⨆ t : ℝ≥0, |N (t : ℝ) ω - (t : ℝ) - W t ω| / Real.log (max (2 : ℝ) (t : ℝ))

/-- Definitional unfolding of `ProbabilityTheory.kurtzCouplingSup`. -/
theorem kurtzCouplingSup_def (N : ℝ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    kurtzCouplingSup N W ω =
      ⨆ t : ℝ≥0, |N (t : ℝ) ω - (t : ℝ) - W t ω| / Real.log (max (2 : ℝ) (t : ℝ)) := by
  unfold kurtzCouplingSup; rfl

/-- `kurtzCouplingSup` is nonnegative for every `ω : Ω`. -/
theorem kurtzCouplingSup_nonneg (N : ℝ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    0 ≤ kurtzCouplingSup N W ω :=
  Real.iSup_nonneg fun t ↦ kurtzRatio_nonneg N W ω t

private lemma continuousWithinAt_Ioi_kurtzRatio {N : ℝ → Ω → ℝ} {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hN : IsCadlag (fun t : ℝ≥0 ↦ N (t : ℝ) ω)) (hW : Continuous (W · ω)) (s : ℝ≥0) :
    ContinuousWithinAt (kurtzRatio N W ω) (Ioi s) s := by
  have h1 : ContinuousWithinAt (fun t : ℝ≥0 ↦ N (t : ℝ) ω) (Ioi s) s :=
    hN.isRightContinuous s
  have h2 : ContinuousWithinAt (fun t : ℝ≥0 ↦ (t : ℝ)) (Ioi s) s :=
    NNReal.continuous_coe.continuousAt.continuousWithinAt
  have h3 : ContinuousWithinAt (fun t : ℝ≥0 ↦ W t ω) (Ioi s) s :=
    hW.continuousAt.continuousWithinAt
  have hnum : ContinuousWithinAt (fun t : ℝ≥0 ↦ |N (t : ℝ) ω - (t : ℝ) - W t ω|) (Ioi s) s :=
    ((h1.sub h2).sub h3).abs
  have hc_den : Continuous (fun t : ℝ≥0 ↦ Real.log (max (2 : ℝ) (t : ℝ))) :=
    Continuous.log (continuous_const.max NNReal.continuous_coe) fun t ↦
      (lt_of_lt_of_le (by norm_num) (le_max_left 2 (t : ℝ))).ne'
  have hden : ContinuousWithinAt (fun t : ℝ≥0 ↦ Real.log (max (2 : ℝ) (t : ℝ))) (Ioi s) s :=
    hc_den.continuousAt.continuousWithinAt
  exact hnum.div hden (log_max_two_pos _).ne'

private lemma kurtzRatio_bddAbove_iff_nnrat {N : ℝ → Ω → ℝ} {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hN : IsCadlag (fun t : ℝ≥0 ↦ N (t : ℝ) ω)) (hW : Continuous (W · ω)) :
    BddAbove (Set.range (kurtzRatio N W ω)) ↔
      BddAbove (Set.range fun q : {q : ℚ // 0 ≤ q} ↦
        kurtzRatio N W ω ⟨(q.1 : ℝ), Rat.cast_nonneg.mpr q.2⟩) := by
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨M, fun _ ⟨q, hq⟩ ↦ hq ▸ hM ⟨_, rfl⟩⟩
  · rintro ⟨M, hM⟩
    refine ⟨M, fun _ ⟨t, ht⟩ ↦ ht ▸ ?_⟩
    have hseq : ∀ n : ℕ, ∃ q : ℚ, (t : ℝ) < (q : ℝ) ∧ (q : ℝ) < (t : ℝ) + 1 / ((n : ℝ) + 1) :=
      fun n ↦ exists_rat_btwn (lt_add_of_pos_right (t : ℝ) (by positivity))
    choose q hq1 hq2 using hseq
    have htend_nn : Tendsto (fun n : ℕ ↦
        (⟨(q n : ℝ), le_of_lt (t.coe_nonneg.trans_lt (hq1 n))⟩ : ℝ≥0)) atTop (𝓝[>] t) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun n ↦ NNReal.coe_lt_coe.mp (hq1 n)⟩
      refine (NNReal.tendsto_coe (m := fun n : ℕ ↦
        (⟨(q n : ℝ), le_of_lt (t.coe_nonneg.trans_lt (hq1 n))⟩ : ℝ≥0)) (x := t)).mp ?_
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun n ↦ (hq1 n).le) (fun n ↦ (hq2 n).le)
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hrc := (continuousWithinAt_Ioi_kurtzRatio hN hW t).tendsto.comp htend_nn
    refine le_of_tendsto hrc (.of_forall fun n ↦ ?_)
    exact hM ⟨⟨q n, by exact_mod_cast le_of_lt (t.coe_nonneg.trans_lt (hq1 n))⟩, rfl⟩

/-- Borel measurability of `kurtzCouplingSup N W` whenever every path of `N` is càdlàg on `ℝ≥0`,
every path of `W` is continuous on `ℝ≥0`, and all coordinate maps are measurable. -/
theorem measurable_kurtzCouplingSup [MeasurableSpace Ω] {N : ℝ → Ω → ℝ} {W : ℝ≥0 → Ω → ℝ}
    (hN_meas : ∀ t : ℝ≥0, Measurable (N (t : ℝ)))
    (hN_cad : ∀ ω, IsCadlag (fun t : ℝ≥0 ↦ N (t : ℝ) ω))
    (hW_meas : ∀ t : ℝ≥0, Measurable (W t))
    (hW_cont : ∀ ω, Continuous (W · ω)) :
    Measurable (kurtzCouplingSup N W) := by
  let Qnn := {q : ℚ // 0 ≤ q}
  let toNN (q : Qnn) : ℝ≥0 := ⟨(q.1 : ℝ), Rat.cast_nonneg.mpr q.2⟩
  let ennSup (ω : Ω) : ℝ≥0∞ := ⨆ q : Qnn, ENNReal.ofReal (kurtzRatio N W ω (toNN q))
  have henn_meas : Measurable ennSup := by
    refine Measurable.iSup fun q ↦ ENNReal.measurable_ofReal.comp ?_
    exact (continuous_abs.measurable.comp
      (((hN_meas (toNN q)).sub measurable_const).sub (hW_meas (toNN q)))).div_const _
  have heq : kurtzCouplingSup N W = fun ω ↦ (ennSup ω).toReal := by
    ext ω
    by_cases htop : ennSup ω = ⊤
    · have hnb_q : ¬ BddAbove (Set.range fun q : Qnn ↦ kurtzRatio N W ω (toNN q)) := by
        rintro ⟨M, hM⟩
        have hle : ennSup ω ≤ ENNReal.ofReal M :=
          iSup_le fun q ↦ ENNReal.ofReal_le_ofReal (hM ⟨q, rfl⟩)
        exact absurd (htop ▸ hle) (not_le_of_gt ENNReal.ofReal_lt_top)
      have hnb : ¬ BddAbove (Set.range (kurtzRatio N W ω)) :=
        fun h ↦ hnb_q ((kurtzRatio_bddAbove_iff_nnrat (hN_cad ω) (hW_cont ω)).mp h)
      have hnb_raw : ¬ BddAbove (Set.range fun t : ℝ≥0 ↦
          |N (t : ℝ) ω - (t : ℝ) - W t ω| / Real.log (max (2 : ℝ) (t : ℝ))) := hnb
      rw [htop, ENNReal.toReal_top, kurtzCouplingSup_def, Real.iSup_of_not_bddAbove hnb_raw]
    · have hbdd_q : BddAbove (Set.range fun q : Qnn ↦ kurtzRatio N W ω (toNN q)) := by
        refine ⟨(ennSup ω).toReal, ?_⟩
        rintro _ ⟨q, rfl⟩
        exact (ENNReal.ofReal_le_iff_le_toReal htop).mp (le_iSup (fun q' : Qnn ↦
          ENNReal.ofReal (kurtzRatio N W ω (toNN q'))) q)
      have hbdd : BddAbove (Set.range (kurtzRatio N W ω)) :=
        (kurtzRatio_bddAbove_iff_nnrat (hN_cad ω) (hW_cont ω)).mpr hbdd_q
      have h1 : kurtzCouplingSup N W ω ≤ (ennSup ω).toReal := by
        have hsup_q : ∀ q : Qnn, kurtzRatio N W ω (toNN q) ≤ (ennSup ω).toReal := fun q ↦
          (ENNReal.ofReal_le_iff_le_toReal htop).mp (le_iSup (fun q' : Qnn ↦
            ENNReal.ofReal (kurtzRatio N W ω (toNN q'))) q)
        rw [kurtzCouplingSup_def]
        refine ciSup_le fun t ↦ ?_
        have hseq : ∀ n : ℕ, ∃ q : ℚ,
            (t : ℝ) < (q : ℝ) ∧ (q : ℝ) < (t : ℝ) + 1 / ((n : ℝ) + 1) :=
          fun n ↦ exists_rat_btwn (lt_add_of_pos_right (t : ℝ) (by positivity))
        choose q hq1 hq2 using hseq
        have htend_nn : Tendsto (fun n : ℕ ↦
            (⟨(q n : ℝ), le_of_lt (t.coe_nonneg.trans_lt (hq1 n))⟩ : ℝ≥0)) atTop (𝓝[>] t) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun n ↦ NNReal.coe_lt_coe.mp (hq1 n)⟩
          refine (NNReal.tendsto_coe (m := fun n : ℕ ↦
            (⟨(q n : ℝ), le_of_lt (t.coe_nonneg.trans_lt (hq1 n))⟩ : ℝ≥0)) (x := t)).mp ?_
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
            (fun n ↦ (hq1 n).le) (fun n ↦ (hq2 n).le)
          simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        exact le_of_tendsto
          ((continuousWithinAt_Ioi_kurtzRatio (hN_cad ω) (hW_cont ω) t).tendsto.comp htend_nn)
          (.of_forall fun n ↦
            hsup_q ⟨q n, by exact_mod_cast le_of_lt (t.coe_nonneg.trans_lt (hq1 n))⟩)
      have h2 : (ennSup ω).toReal ≤ kurtzCouplingSup N W ω := by
        have hle_e : ennSup ω ≤ ENNReal.ofReal (kurtzCouplingSup N W ω) :=
          iSup_le fun q ↦ ENNReal.ofReal_le_ofReal (le_ciSup hbdd (toNN q))
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_e).trans_eq
          (ENNReal.toReal_ofReal (kurtzCouplingSup_nonneg N W ω))
      exact le_antisymm h1 h2
  rw [heq]; exact henn_meas.ennreal_toReal

/-- Quantitative scaling bound deduced from `kurtzCouplingSup`: whenever the supremum set over
`t : ℝ≥0` is bounded above at `ω`, for every `T ≥ 0`, `t ∈ [0, T]`, and `η > 0`,
`|(N (η * t) ω - W ((η * t).toNNReal) ω) / η - t| ≤
  kurtzCouplingSup N W ω * Real.log (max 2 (η * T)) / η`. -/
theorem kurtzCoupling_scaled_sub_abs_le {N : ℝ → Ω → ℝ} {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hbdd : BddAbove (Set.range fun t : ℝ≥0 ↦
      |N (t : ℝ) ω - (t : ℝ) - W t ω| / Real.log (max (2 : ℝ) (t : ℝ))))
    {T η t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (hη : 0 < η) :
    |(N (η * t) ω - W (η * t).toNNReal ω) / η - t| ≤
      kurtzCouplingSup N W ω * Real.log (max (2 : ℝ) (η * T)) / η := by
  let u : ℝ≥0 := (η * t).toNNReal
  have hu_coe : (u : ℝ) = η * t := Real.coe_toNNReal _ (mul_nonneg hη.le ht0)
  have hle_sup := le_ciSup hbdd u
  have hlog_pos : 0 < Real.log (max (2 : ℝ) (u : ℝ)) := log_max_two_pos _
  have hlog_mono : Real.log (max (2 : ℝ) (u : ℝ)) ≤ Real.log (max (2 : ℝ) (η * T)) :=
    Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
      (max_le (le_max_left _ _) ((hu_coe ▸ mul_le_mul_of_nonneg_left htT hη.le).trans
        (le_max_right _ _)))
  have hmul : |N (u : ℝ) ω - (u : ℝ) - W u ω| ≤
      kurtzCouplingSup N W ω * Real.log (max (2 : ℝ) (η * T)) :=
    calc
      |N (u : ℝ) ω - (u : ℝ) - W u ω|
          ≤ kurtzCouplingSup N W ω * Real.log (max (2 : ℝ) (u : ℝ)) :=
        (div_le_iff₀ hlog_pos).mp hle_sup
      _ ≤ kurtzCouplingSup N W ω * Real.log (max (2 : ℝ) (η * T)) :=
        mul_le_mul_of_nonneg_left hlog_mono (kurtzCouplingSup_nonneg N W ω)
  have hrew : (N (η * t) ω - W u ω) / η - t = (N (u : ℝ) ω - (u : ℝ) - W u ω) / η := by
    rw [hu_coe]; field_simp [hη.ne']; ring
  rw [hrew, abs_div, abs_of_pos hη]
  exact div_le_div_of_nonneg_right hmul hη.le

end KurtzCouplingSup

section StrongApproximation

private lemma summable_inv_max_two_sq :
    Summable (fun k : ℕ ↦ (max (2 : ℝ) (k : ℝ)) ^ (-(2 : ℝ))) := by
  have hsum : Summable (fun k : ℕ ↦ (4 : ℝ) * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2)) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left 4
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hsum
  have hkm : ((k + 1 : ℕ) : ℝ) ≤ 2 * max (2 : ℝ) (k : ℝ) := by
    cases k with
    | zero => norm_num
    | succ m =>
      have hm : ((m + 1 + 1 : ℕ) : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact hm.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two)
  have hmax_pos : (0 : ℝ) < max (2 : ℝ) (k : ℝ) := lt_of_lt_of_le two_pos (le_max_left _ _)
  rw [Real.rpow_neg hmax_pos.le, Real.rpow_two, one_div]
  have hsq : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * max (2 : ℝ) (k : ℝ) ^ 2 := by nlinarith
  have hinv : (4 * max (2 : ℝ) (k : ℝ) ^ 2)⁻¹ ≤ (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) hsq
  have hmul4 : (max (2 : ℝ) (k : ℝ) ^ 2)⁻¹ = 4 * (4 * max (2 : ℝ) (k : ℝ) ^ 2)⁻¹ := by
    field_simp [hmax_pos.ne']
  rw [hmul4]
  exact mul_le_mul_of_nonneg_left hinv (by norm_num)

private lemma tsum_inv_max_two_sq_pos :
    0 < ∑' k : ℕ, (max (2 : ℝ) (k : ℝ)) ^ (-(2 : ℝ)) := by
  have h0 : (0 : ℝ) < (max (2 : ℝ) ((0 : ℕ) : ℝ)) ^ (-(2 : ℝ)) := by norm_num
  exact h0.trans_le (summable_inv_max_two_sq.le_tsum 0 fun _ _ ↦ by positivity)

private lemma measureReal_iUnion_le_of_summable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} [Countable ι] (A : ι → Set Ω) (b : ι → ℝ)
    (hb_nn : ∀ i, 0 ≤ b i) (hb_sum : Summable b) (hA : ∀ i, P.real (A i) ≤ b i) :
    P.real (⋃ i, A i) ≤ ∑' i, b i := by
  have h1 : P (⋃ i, A i) ≤ ∑' i, ENNReal.ofReal (b i) := by
    refine (measure_iUnion_le A).trans (tsum_le_tsum fun i ↦ ?_)
    rw [← ENNReal.ofReal_toReal (measure_ne_top P (A i)), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal (hA i)
  rw [← ENNReal.ofReal_tsum_of_nonneg hb_nn hb_sum] at h1
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
    (ENNReal.toReal_ofReal (tsum_nonneg hb_nn))

private lemma integrable_exp_mul_and_id_of_exp_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ_meas : Measurable Z) (hZ_nn : ∀ ω, 0 ≤ Z ω)
    {a K lam : ℝ} (hK : 0 ≤ K) (hlam : 0 < lam)
    (htail : ∀ x : ℝ, 0 ≤ x → P.real {ω | a + x < Z ω} ≤ K * Real.exp (-lam * x)) :
    (∀ θ ∈ Ioo (-lam) lam, Integrable (fun ω ↦ Real.exp (θ * Z ω)) P) ∧ Integrable Z P := by
  have hexp_pos : ∀ {θ : ℝ}, 0 < θ → θ < lam →
      Integrable (fun ω ↦ Real.exp (θ * Z ω)) P := by
    intro θ hθ hθlam
    let Y : Ω → ℝ := fun ω ↦ max (Z ω - a) 0
    have hY_nn : ∀ ω, 0 ≤ Y ω := fun ω ↦ le_max_right _ _
    have hY_meas : Measurable Y := (hZ_meas.sub measurable_const).max measurable_const
    let g : ℝ → ℝ := fun t ↦ θ * Real.exp (θ * t)
    have hftc : ∀ ω, ∫ t in (0 : ℝ)..Y ω, g t = Real.exp (θ * Y ω) - 1 := fun ω ↦ by
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) (Y ω),
          HasDerivAt (fun s : ℝ ↦ Real.exp (θ * s)) (g t) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ θ * s) θ t := by
          simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul θ
        simpa only [g, mul_comm] using h1.exp
      simpa only [mul_zero, Real.exp_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
        hderiv ((by fun_prop : Continuous g).intervalIntegrable 0 (Y ω))
    have hset_eq : ∀ t : ℝ, 0 < t → {ω | t < Y ω} = {ω | a + t < Z ω} := fun t ht ↦ by
      ext ω
      simp only [Y, mem_ofPred_eq, lt_max_iff, not_lt.mpr ht.le, or_false, lt_sub_iff_add_lt']
    have hneg : θ - lam < 0 := sub_neg.mpr hθlam
    have hlint_le : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * Y ω) - 1) ∂P ≤
        ENNReal.ofReal (K * θ / (lam - θ)) := by
      have hlayer := lintegral_comp_eq_lintegral_meas_lt_mul P (Eventually.of_forall hY_nn)
        hY_meas.aemeasurable
        (fun t _ ↦ (by fun_prop : Continuous g).intervalIntegrable 0 t)
        (Eventually.of_forall fun t ↦ by dsimp only [g]; positivity)
      simp only [hftc] at hlayer
      have hmono : ∫⁻ t in Ioi (0 : ℝ), P {ω | t < Y ω} * ENNReal.ofReal (g t) ≤
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((K * θ) * Real.exp ((θ - lam) * t)) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
        rw [hset_eq t ht, ← ENNReal.ofReal_toReal (measure_ne_top P _)]
        calc
          ENNReal.ofReal (P {ω | a + t < Z ω}).toReal * ENNReal.ofReal (g t)
              ≤ ENNReal.ofReal (K * Real.exp (-lam * t)) * ENNReal.ofReal (g t) := by
            gcongr; exact htail t ht.le
          _ = ENNReal.ofReal ((K * θ) * Real.exp ((θ - lam) * t)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; dsimp only [g]
            rw [show K * Real.exp (-lam * t) * (θ * Real.exp (θ * t)) =
                (K * θ) * (Real.exp (-lam * t) * Real.exp (θ * t)) by ring, ← Real.exp_add]
            congr 2; ring
      have hval : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((K * θ) * Real.exp ((θ - lam) * t)) =
          ENNReal.ofReal (K * θ / (lam - θ)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal
          ((integrableOn_exp_mul_Ioi hneg 0).const_mul (K * θ))
          (Eventually.of_forall fun _ ↦ by positivity),
          integral_const_mul, integral_exp_mul_Ioi hneg 0]
        congr 1
        have hne : lam - θ ≠ 0 := (sub_pos.mpr hθlam).ne'
        simp only [mul_zero, Real.exp_zero]
        field_simp [hne, hneg.ne]; ring
      exact hlayer.le.trans (hmono.trans_eq hval)
    have hfin : HasFiniteIntegral (fun ω ↦ Real.exp (θ * Y ω) - 1) P := by
      rw [HasFiniteIntegral, show (fun ω ↦ ‖Real.exp (θ * Y ω) - 1‖ₑ) =
          fun ω ↦ ENNReal.ofReal (Real.exp (θ * Y ω) - 1) from funext fun ω ↦
        Real.eNorm_eq_ofReal (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hθ.le (hY_nn ω))))]
      exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
    have hsub_int : Integrable (fun ω ↦ Real.exp (θ * Y ω) - 1) P :=
      ⟨((Real.continuous_exp.measurable.comp
        (measurable_const.mul hY_meas)).sub measurable_const).aestronglyMeasurable, hfin⟩
    have hYexp_int : Integrable (fun ω ↦ Real.exp (θ * Y ω)) P :=
      (hsub_int.add (integrable_const (1 : ℝ))).congr (ae_of_all _ fun ω ↦ by simp)
    refine (hYexp_int.const_mul (Real.exp (θ * a))).mono'
      (Real.continuous_exp.measurable.comp (measurable_const.mul hZ_meas)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add, ← mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by dsimp only [Y]; linarith [le_max_left (Z ω - a) 0]) hθ.le)
  refine ⟨fun θ hθ ↦ ?_, ?_⟩
  · rcases lt_trichotomy θ 0 with hneg | rfl | hpos
    · refine (integrable_const (1 : ℝ)).mono'
        (Real.continuous_exp.measurable.comp (measurable_const.mul hZ_meas)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg hneg.le (hZ_nn ω)
    · simpa only [zero_mul, Real.exp_zero] using integrable_const (1 : ℝ)
    · exact hexp_pos hpos hθ.2
  · have hθ : 0 < lam / 2 := half_pos hlam
    have hexp_half := hexp_pos hθ (half_lt_self hlam)
    refine (hexp_half.const_mul (lam / 2)⁻¹).mono'
      hZ_meas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hZ_nn ω)]
    have hle : (lam / 2) * Z ω ≤ Real.exp ((lam / 2) * Z ω) := by
      linarith [Real.add_one_le_exp ((lam / 2) * Z ω)]
    calc
      Z ω = (lam / 2)⁻¹ * ((lam / 2) * Z ω) := by field_simp [hθ.ne']
      _ ≤ (lam / 2)⁻¹ * Real.exp ((lam / 2) * Z ω) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hθ.le)

private lemma measurable_nat_floor : Measurable (Nat.floor : ℝ → ℕ) := by
  refine measurable_to_countable' fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn
    convert measurableSet_Iio (a := (1 : ℝ))
    ext x
    simp
  · convert measurableSet_Ico (a := (n : ℝ)) (b := (n : ℝ) + 1)
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_Ico]
    constructor
    · intro h
      have hpos : 0 ≤ x := by
        by_contra hx
        rw [Nat.floor_of_nonpos (not_le.mp hx).le] at h
        exact hn h.symm
      exact (Nat.floor_eq_iff hpos).mp h
    · intro h
      exact (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans h.1)).mpr h

private lemma summable_half_pow_scaled (K₀ c : ℝ) :
    Summable (fun m : ℕ ↦ K₀ * (1 / 2 : ℝ) ^ (m + 1) * c) := by
  have hgeom : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine ((hgeom.mul_left (K₀ * (1 / 2 : ℝ))).mul_right c).congr fun m ↦ ?_
  rw [pow_succ']
  ring

private lemma tsum_half_pow_scaled (K₀ c : ℝ) :
    ∑' m : ℕ, K₀ * (1 / 2 : ℝ) ^ (m + 1) * c = K₀ * c := by
  have hpow : (fun m : ℕ ↦ K₀ * (1 / 2 : ℝ) ^ (m + 1) * c) =
      fun m ↦ K₀ * c * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m) := by
    funext m
    rw [pow_succ']
    ring
  rw [hpow, tsum_mul_left, tsum_mul_left, tsum_geometric_two]
  norm_num

/-- **Kurtz's (1978) strong approximation lemma** (proved under standard Lean axioms):
there exist a probability space `(Ω, P)`, a unit-rate Poisson process `N`, and a standard real
Brownian motion `W` with everywhere-continuous sample paths such that
`Z = kurtzCouplingSup N W` is Borel measurable, almost surely finite (`BddAbove` holds a.s.),
satisfies an exponential tail bound `P {ω | a + x < Z ω} ≤ K * exp (-lam * x)`, has a finite
moment generating function on an open neighborhood `(-θ₀, θ₀)` of `0`, and in particular has
finite mean (`Integrable Z P`). -/
theorem kurtz_poisson_brownian_strong_approximation :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (N : ℝ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ),
      IsUnitPoissonProcess P N ∧ IsBrownianReal W P ∧ (∀ ω, Continuous (W · ω)) ∧
      (∀ᵐ ω ∂P, BddAbove (Set.range fun t : ℝ≥0 ↦
        |N (t : ℝ) ω - (t : ℝ) - W t ω| / Real.log (max (2 : ℝ) (t : ℝ)))) ∧
      Measurable (kurtzCouplingSup N W) ∧
      (∃ (a K lam : ℝ), 0 < a ∧ 0 < K ∧ 0 < lam ∧ ∀ x : ℝ, 0 ≤ x →
        P.real {ω | a + x < kurtzCouplingSup N W ω} ≤ K * Real.exp (-lam * x)) ∧
      (∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ ∈ Set.Ioo (-θ₀) θ₀,
        Integrable (fun ω ↦ Real.exp (θ * kurtzCouplingSup N W ω)) P) ∧
      Integrable (kurtzCouplingSup N W) P := by
  classical
  obtain ⟨C₀, K₀, lam₀, hC₀, hK₀, hlam₀, Ω₀, mΩ₀, P₀, hP₀, X₀_raw, W₀,
      hX₀_indep, hX₀_law, hW₀, hkmt⟩ := komlos_major_tusnady_poisson (r := (1 : ℝ≥0)) one_pos
  obtain ⟨W_mod, hW_mod, hW_br, hW_cont, hW_meas, hW_zero⟩ :=
    hW₀.exists_continuous_measurable_modification
  let X₀_m (k : ℕ) : Ω₀ → ℝ := (hX₀_law k).aemeasurable.mk (X₀_raw k)
  let X₀ (k : ℕ) (ω₀ : Ω₀) : ℕ := ⌊X₀_m k ω₀⌋₊
  have hX₀_meas : ∀ k, Measurable (X₀ k) := fun k ↦
    measurable_nat_floor.comp (hX₀_law k).aemeasurable.measurable_mk
  have hX₀_ae : ∀ k, (fun ω₀ ↦ (X₀ k ω₀ : ℝ)) =ᵐ[P₀] X₀_raw k := by
    intro k
    have hm_range : MeasurableSet (Set.range (Nat.cast : ℕ → ℝ)) :=
      (Set.countable_range _).measurableSet
    have hae_range : ∀ᵐ ω₀ ∂P₀, X₀_raw k ω₀ ∈ Set.range (Nat.cast : ℕ → ℝ) := by
      refine (ae_map_iff (hX₀_law k).aemeasurable hm_range).mp ?_
      rw [(hX₀_law k).map_eq,
        ae_map_iff (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable hm_range]
      exact .of_forall fun n ↦ mem_range_self n
    filter_upwards [hae_range, (hX₀_law k).aemeasurable.ae_eq_mk] with ω₀ ⟨n, hn⟩ hmk
    have hxm : X₀_m k ω₀ = (n : ℝ) := hmk.symm.trans hn.symm
    change ((⌊X₀_m k ω₀⌋₊ : ℕ) : ℝ) = X₀_raw k ω₀
    rw [hxm, Nat.floor_natCast, hn]
  have hX₀_nat_ae : ∀ k, X₀ k =ᵐ[P₀] fun ω₀ ↦ ⌊X₀_raw k ω₀⌋₊ := by
    intro k
    filter_upwards [(hX₀_law k).aemeasurable.ae_eq_mk] with ω₀ hmk
    simp [X₀, X₀_m, hmk]
  have hX₀_nat_indep : iIndepFun X₀ P₀ :=
    (hX₀_indep.comp (fun _ ↦ Nat.floor) fun _ ↦ measurable_nat_floor).congr
      (fun k ↦ (hX₀_nat_ae k).symm)
  have hX₀_nat_law : ∀ k, HasLaw (X₀ k) (poissonMeasure 1) P₀ := by
    intro k
    refine ⟨(hX₀_meas k).aemeasurable, ?_⟩
    have hemb : MeasurableEmbedding (Nat.cast : ℕ → ℝ) :=
      ⟨Nat.cast_injective, Measurable.of_discrete, fun s _ ↦
        ((Set.countable_univ.mono (Set.subset_univ s)).image _).measurableSet⟩
    apply hemb.map_injective
    have hmap : Measure.map Nat.cast (Measure.map (X₀ k) P₀) =
        Measure.map (fun ω₀ ↦ (X₀ k ω₀ : ℝ)) P₀ :=
      Measure.map_map hemb.measurable (hX₀_meas k)
    rw [hmap, Measure.map_congr (hX₀_ae k), (hX₀_law k).map_eq]
  let PU : Measure (ℕ × ℕ → ℝ) :=
    Measure.infinitePi (fun _ : ℕ × ℕ ↦ TauCeti.Probability.uniformMeasure 0 1)
  let Ω := Ω₀ × (ℕ × ℕ → ℝ)
  let P : Measure Ω := P₀.prod PU
  have hmp₁ : MeasurePreserving (Prod.fst : Ω → Ω₀) P P₀ := MeasureTheory.measurePreserving_fst
  have hmp₂ : MeasurePreserving (Prod.snd : Ω → (ℕ × ℕ → ℝ)) P PU :=
    MeasureTheory.measurePreserving_snd
  let X (k : ℕ) (ω : Ω) : ℕ := X₀ k ω.1
  let U (k j : ℕ) (ω : Ω) : ℝ := ω.2 (k, j)
  have hX_meas : ∀ k, Measurable (X k) := fun k ↦ (hX₀_meas k).comp measurable_fst
  have hU_meas : ∀ k j, Measurable (U k j) := fun k j ↦
    (measurable_pi_apply (k, j)).comp measurable_snd
  have hX_law : ∀ k, HasLaw (X k) (poissonMeasure 1) P := fun k ↦
    (hX₀_nat_law k).comp hmp₁.hasLaw
  have hX_indep : iIndepFun X P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hX₀_nat_indep ⊢
    intro S sets hsets
    have hpre : (⋂ k ∈ S, X k ⁻¹' sets k) = Prod.fst ⁻¹' (⋂ k ∈ S, X₀ k ⁻¹' sets k) := by
      ext ω; simp [X]
    rw [hpre, hmp₁.measure_preimage
        ((S.measurableSet_biInter fun k hk ↦ (hX₀_meas k) (hsets k hk))).nullMeasurableSet,
      hX₀_nat_indep S hsets]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    exact (hmp₁.measure_preimage (((hX₀_meas k) (hsets k hk)).nullMeasurableSet)).symm
  have hU_indep : iIndepFun (fun p : ℕ × ℕ ↦ U p.1 p.2) P := by
    have hraw := iIndepFun_infinitePi
      (P := fun _ : ℕ × ℕ ↦ TauCeti.Probability.uniformMeasure 0 1)
      (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hraw ⊢
    intro S sets hsets
    have hpre : (⋂ p ∈ S, U p.1 p.2 ⁻¹' sets p) =
        Prod.snd ⁻¹' (⋂ p ∈ S, (fun u : ℕ × ℕ → ℝ ↦ u p) ⁻¹' sets p) := by
      ext ω; simp [U]
    rw [hpre, hmp₂.measure_preimage
        ((S.measurableSet_biInter fun p hp ↦
          (measurable_pi_apply p) (hsets p hp))).nullMeasurableSet,
      hraw S hsets]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    exact (hmp₂.measure_preimage (((measurable_pi_apply p) (hsets p hp)).nullMeasurableSet)).symm
  have hU_law : ∀ k j, HasLaw (U k j) (TauCeti.Probability.uniformMeasure 0 1) P := fun k j ↦
    (measurePreserving_eval_infinitePi
      (fun _ : ℕ × ℕ ↦ TauCeti.Probability.uniformMeasure 0 1) (k, j)).hasLaw.comp hmp₂.hasLaw
  have hXU_indep : IndepFun (fun ω k ↦ X k ω) (fun ω (p : ℕ × ℕ) ↦ U p.1 p.2 ω) P :=
    ProbabilityTheory.indepFun_prod (μ := P₀) (ν := PU)
      (measurable_pi_iff.mpr hX₀_meas) (measurable_pi_iff.mpr fun p ↦ measurable_pi_apply p)
  let N : ℝ → Ω → ℝ := uniformUnitSplitPoissonProcess X U
  have hN_pois : IsUnitPoissonProcess P N :=
    isUnitPoissonProcess_uniformUnitSplitPoissonProcess
      hX_meas hU_meas hX_indep hX_law hU_indep hU_law hXU_indep
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ W_mod t ω.1
  have hW_meas_P : ∀ t : ℝ≥0, Measurable (W t) := fun t ↦ (hW_meas t).comp measurable_fst
  have hW_cont_P : ∀ ω : Ω, Continuous (W · ω) := fun ω ↦ hW_cont ω.1
  have hW_zero_P : ∀ ω : Ω, W 0 ω = 0 := fun ω ↦ hW_zero ω.1
  have hW_br_P : IsBrownianReal W P :=
    { toIsPreBrownianReal := { hasLaw := fun I ↦ (hW_br.hasLaw I).comp hmp₁.hasLaw }
      cont := .of_forall hW_cont_P }
  have hZ_meas : Measurable (kurtzCouplingSup N W) :=
    measurable_kurtzCouplingSup (fun t ↦ measurable_uniformUnitSplitPoissonProcess X U
      hX_meas hU_meas t) hN_pois.isCadlag hW_meas_P hW_cont_P
  have hkmt_P : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
      P.real {ω | C₀ * Real.log (n : ℝ) + x <
        kmtMaxDeviation (fun j ω' ↦ (X j ω' : ℝ) - 1) W n ω} ≤ K₀ * Real.exp (-lam₀ * x) := by
    intro n hn x hx
    have hae_dev : kmtMaxDeviation (fun j ω₀ ↦ (X₀ j ω₀ : ℝ) - 1) W_mod n =ᵐ[P₀]
        kmtMaxDeviation (fun j ω₀ ↦ (X₀_raw j ω₀ - 1) / Real.sqrt 1) W₀ n := by
      have hX_all : ∀ᵐ ω₀ ∂P₀, ∀ j : ℕ, (X₀ j ω₀ : ℝ) = X₀_raw j ω₀ := ae_all_iff.mpr hX₀_ae
      have hW_all : ∀ᵐ ω₀ ∂P₀, ∀ k : ℕ, W_mod (k : ℝ≥0) ω₀ = W₀ (k : ℝ≥0) ω₀ :=
        ae_all_iff.mpr fun k ↦ (hW_mod (k : ℝ≥0)).symm
      filter_upwards [hX_all, hW_all] with ω₀ hXj hWk
      rw [kmtMaxDeviation_def, kmtMaxDeviation_def]
      refine Finset.sup'_congr Finset.nonempty_range_add_one rfl fun k _ ↦ ?_
      rw [kmtPartialSum_def, kmtPartialSum_def, hWk k]
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hXj j, Real.sqrt_one, div_one]
    have hpre : {ω : Ω | C₀ * Real.log (n : ℝ) + x <
          kmtMaxDeviation (fun j ω' ↦ (X j ω' : ℝ) - 1) W n ω} =
        Prod.fst ⁻¹' {ω₀ : Ω₀ | C₀ * Real.log (n : ℝ) + x <
          kmtMaxDeviation (fun j ω₀' ↦ (X₀ j ω₀' : ℝ) - 1) W_mod n ω₀} := by
      ext ω
      simp only [mem_preimage, mem_ofPred_eq, kmtMaxDeviation_def, kmtPartialSum_def]
      rfl
    have hm_set : MeasurableSet {ω₀ : Ω₀ | C₀ * Real.log (n : ℝ) + x <
        kmtMaxDeviation (fun j ω₀' ↦ (X₀ j ω₀' : ℝ) - 1) W_mod n ω₀} :=
      measurableSet_lt measurable_const (measurable_kmtMaxDeviation
        (fun j ↦ ((Measurable.of_discrete (f := Nat.cast)).comp (hX₀_meas j)).sub measurable_const)
        hW_meas n)
    have hset_ae : {ω₀ : Ω₀ | C₀ * Real.log (n : ℝ) + x <
          kmtMaxDeviation (fun j ω₀' ↦ (X₀ j ω₀' : ℝ) - 1) W_mod n ω₀} =ᵐ[P₀]
        {ω₀ : Ω₀ | C₀ * Real.log (n : ℝ) + x <
          kmtMaxDeviation (fun j ω₀' ↦ (X₀_raw j ω₀' - 1) / Real.sqrt 1) W₀ n ω₀} := by
      filter_upwards [hae_dev] with ω₀ hω₀
      rw [hω₀]
    rw [hpre, hmp₁.measureReal_preimage hm_set.nullMeasurableSet, measureReal_congr hset_ae]
    exact hkmt n hn x hx
  let a₁ : ℝ := 2 * C₀ + 2 / lam₀
  let lam₁ : ℝ := lam₀ * Real.log 2 / 2
  have ha₁_pos : 0 < a₁ := by positivity
  have hlam₁_pos : 0 < lam₁ := by positivity [Real.log_pos one_lt_two]
  have hE1 : ∀ y : ℝ, 0 ≤ y →
      P.real {ω | ∃ k : ℕ, a₁ + y <
        |N (k : ℝ) ω - (k : ℝ) - W (k : ℝ≥0) ω| / Real.log (max (2 : ℝ) (k : ℝ))} ≤
        K₀ * Real.exp (-lam₁ * y) := by
    intro y hy
    let shell (m : ℕ) : Set Ω := {ω | C₀ * Real.log ((2 ^ (m + 1) : ℕ) : ℝ) +
      (1 / lam₀ + y / 2) * Real.log ((2 ^ (m + 1) : ℕ) : ℝ) <
      kmtMaxDeviation (fun j ω' ↦ (X j ω' : ℝ) - 1) W (2 ^ (m + 1)) ω}
    have hsub : {ω | ∃ k : ℕ, a₁ + y <
        |N (k : ℝ) ω - (k : ℝ) - W (k : ℝ≥0) ω| / Real.log (max (2 : ℝ) (k : ℝ))} ⊆
        ⋃ m : ℕ, shell m := by
      rintro ω ⟨k, hk⟩
      by_cases hk0 : k = 0
      · subst hk0
        have hzero : |N (0 : ℝ) ω - (0 : ℝ) - W (0 : ℝ≥0) ω| /
            Real.log (max (2 : ℝ) (0 : ℝ)) = 0 := by
          simp [N, hW_zero_P ω]
        simp only [Nat.cast_zero] at hk
        rw [hzero] at hk
        linarith
      · have hm_lo : 2 ^ (Nat.log 2 k) ≤ k := Nat.pow_log_le_self 2 hk0
        have hm_hi : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self one_lt_two k
        let m : ℕ := Nat.log 2 k
        have hlog_half : (1 / 2 : ℝ) * Real.log ((2 ^ (m + 1) : ℕ) : ℝ) ≤
            Real.log (max (2 : ℝ) (k : ℝ)) := by
          have hpow_eq : Real.log ((2 ^ (m + 1) : ℕ) : ℝ) = ((m : ℝ) + 1) * Real.log 2 := by
            rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_add, Nat.cast_one]
          rw [hpow_eq]
          by_cases hm0 : m = 0
          · have hm_real : (m : ℝ) = 0 := by simp [hm0]
            rw [hm_real, zero_add, one_mul]
            have hle := log_max_two_ge_log_two (k : ℝ)
            have hlog2_nn : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
            linarith
          · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
            have hpow_m : (2 : ℝ) ^ m ≤ (k : ℝ) := by exact_mod_cast hm_lo
            have hlog_m : (m : ℝ) * Real.log 2 ≤ Real.log (max (2 : ℝ) (k : ℝ)) := by
              have := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)
                (hpow_m.trans (le_max_right 2 (k : ℝ)))
              rwa [Real.log_pow] at this
            have h2m : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by
              have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
              linarith
            have hlog2_nn : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
            nlinarith
        have hdev_eq : |N (k : ℝ) ω - (k : ℝ) - W (k : ℝ≥0) ω| ≤
            kmtMaxDeviation (fun j ω' ↦ (X j ω' : ℝ) - 1) W (2 ^ (m + 1)) ω := by
          have hN_k : N (k : ℝ) ω = ∑ j ∈ Finset.range k, (X j ω : ℝ) :=
            uniformUnitSplitPoissonProcess_natCast X U k ω
          have hsum_k :
              kmtPartialSum (fun j ω' ↦ (X j ω' : ℝ) - 1) k ω = N (k : ℝ) ω - (k : ℝ) := by
            rw [kmtPartialSum_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul, mul_one, hN_k]
          rw [← hsum_k]
          exact abs_sub_le_kmtMaxDeviation _ _ hm_hi.le ω
        have hmul_k := (lt_div_iff₀ (log_max_two_pos (k : ℝ))).mp hk
        have hmul_2 : (a₁ + y) * ((1 / 2 : ℝ) * Real.log ((2 ^ (m + 1) : ℕ) : ℝ)) <
            kmtMaxDeviation (fun j ω' ↦ (X j ω' : ℝ) - 1) W (2 ^ (m + 1)) ω := by
          have h1 : (a₁ + y) * ((1 / 2 : ℝ) * Real.log ((2 ^ (m + 1) : ℕ) : ℝ)) ≤
              (a₁ + y) * Real.log (max (2 : ℝ) (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_half (by linarith)
          exact h1.trans_lt (hmul_k.trans_le hdev_eq)
        have harith : (a₁ + y) * ((1 / 2 : ℝ) * Real.log ((2 ^ (m + 1) : ℕ) : ℝ)) =
            C₀ * Real.log ((2 ^ (m + 1) : ℕ) : ℝ) +
              (1 / lam₀ + y / 2) * Real.log ((2 ^ (m + 1) : ℕ) : ℝ) := by
          dsimp only [a₁]; ring
        refine mem_iUnion.mpr ⟨m, ?_⟩
        change C₀ * Real.log ((2 ^ (m + 1) : ℕ) : ℝ) +
            (1 / lam₀ + y / 2) * Real.log ((2 ^ (m + 1) : ℕ) : ℝ) <
          kmtMaxDeviation (fun j ω' ↦ (X j ω' : ℝ) - 1) W (2 ^ (m + 1)) ω
        rw [← harith]
        exact hmul_2
    refine (measureReal_mono hsub).trans ?_
    refine (measureReal_iUnion_le_of_summable shell
      (fun m : ℕ ↦ K₀ * (1 / 2 : ℝ) ^ (m + 1) * Real.exp (-lam₁ * y))
      (fun m ↦ by positivity) (summable_half_pow_scaled K₀ (Real.exp (-lam₁ * y)))
      fun m ↦ ?_).trans_eq (tsum_half_pow_scaled K₀ (Real.exp (-lam₁ * y)))
    have hlog_ge : Real.log 2 ≤ Real.log ((2 ^ (m + 1) : ℕ) : ℝ) :=
      Real.log_le_log two_pos (by exact_mod_cast (show 2 ≤ 2 ^ (m + 1) by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right two_pos (Nat.le_add_left 1 m)))
    have hx_nn : 0 ≤ (1 / lam₀ + y / 2) * Real.log ((2 ^ (m + 1) : ℕ) : ℝ) :=
      mul_nonneg (by positivity) ((Real.log_pos one_lt_two).le.trans hlog_ge)
    refine (hkmt_P (2 ^ (m + 1)) Nat.one_le_two_pow _ hx_nn).trans ?_
    have hexp_eq : Real.exp (-lam₀ * ((1 / lam₀ + y / 2) * Real.log ((2 ^ (m + 1) : ℕ) : ℝ))) =
        (1 / 2 : ℝ) ^ (m + 1) *
          Real.exp (-(lam₀ * Real.log ((2 ^ (m + 1) : ℕ) : ℝ) / 2) * y) := by
      have h1 : -lam₀ * ((1 / lam₀ + y / 2) * Real.log ((2 ^ (m + 1) : ℕ) : ℝ)) =
          -(Real.log ((2 ^ (m + 1) : ℕ) : ℝ)) +
            -(lam₀ * Real.log ((2 ^ (m + 1) : ℕ) : ℝ) / 2) * y := by
        field_simp [hlam₀.ne']; ring
      rw [h1, Real.exp_add, Real.exp_neg, Real.exp_log (Nat.cast_pos.mpr Nat.one_le_two_pow)]
      push_cast; simp [one_div, inv_pow]
    rw [hexp_eq, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hK₀.le
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ hy)
    dsimp only [lam₁]
    nlinarith [hlam₀.le, hlog_ge]
  let S_inv : ℝ := ∑' k : ℕ, (max (2 : ℝ) (k : ℝ)) ^ (-(2 : ℝ))
  let K₂ : ℝ := Real.exp (Real.exp 1 - 1) * S_inv
  have hK₂_pos : 0 < K₂ := mul_pos (Real.exp_pos _) tsum_inv_max_two_sq_pos
  have hE2 : ∀ y : ℝ, 0 ≤ y →
      P.real {ω | ∃ k : ℕ, 2 + y < (X k ω : ℝ) / Real.log (max (2 : ℝ) (k : ℝ))} ≤
        K₂ * Real.exp (-Real.log 2 * y) := by
    intro y hy
    let ev (k : ℕ) : Set Ω := {ω | 2 + y < (X k ω : ℝ) / Real.log (max (2 : ℝ) (k : ℝ))}
    rw [show {ω | ∃ k : ℕ, 2 + y < (X k ω : ℝ) / Real.log (max (2 : ℝ) (k : ℝ))} = ⋃ k : ℕ, ev k
      from by ext ω; simp [ev]]
    let b (k : ℕ) : ℝ := Real.exp (Real.exp 1 - 1) * (max (2 : ℝ) (k : ℝ)) ^ (-(2 : ℝ)) *
      Real.exp (-Real.log 2 * y)
    have hb_sum : Summable b :=
      (summable_inv_max_two_sq.mul_left (Real.exp (Real.exp 1 - 1))).mul_right
        (Real.exp (-Real.log 2 * y))
    have hsum_val : ∑' k : ℕ, b k = K₂ * Real.exp (-Real.log 2 * y) := by
      have hpow : (fun k : ℕ ↦ b k) =
          fun k : ℕ ↦ Real.exp (Real.exp 1 - 1) * Real.exp (-Real.log 2 * y) *
            (max (2 : ℝ) (k : ℝ)) ^ (-(2 : ℝ)) := by
        funext k; dsimp only [b]; ring
      rw [hpow, tsum_mul_left, show K₂ * Real.exp (-Real.log 2 * y) =
        Real.exp (Real.exp 1 - 1) * Real.exp (-Real.log 2 * y) * S_inv by dsimp only [K₂]; ring]
    refine (measureReal_iUnion_le_of_summable ev b
      (fun k ↦ by positivity) hb_sum fun k ↦ ?_).trans_eq hsum_val
    let L : ℝ := Real.log (max (2 : ℝ) (k : ℝ))
    have hL_ge : Real.log 2 ≤ L := log_max_two_ge_log_two (k : ℝ)
    let c : ℝ := Real.exp ((2 + y) * L)
    have hc_pos : 0 < c := Real.exp_pos _
    have hX_real_law : HasLaw (fun ω ↦ (X k ω : ℝ))
        ((poissonMeasure 1).map (Nat.cast : ℕ → ℝ)) P :=
      ⟨(Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp (hX_meas k) |>.aemeasurable, by
        change Measure.map (Nat.cast ∘ X k) P = _
        rw [← Measure.map_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))) (hX_meas k),
          (hX_law k).map_eq]⟩
    have hint_exp : Integrable (fun ω ↦ Real.exp (1 * (X k ω : ℝ))) P :=
      hX_real_law.integrable_fun_comp
        (TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure 1 1)
    have hmarkov : c * P.real {ω | c ≤ Real.exp (1 * (X k ω : ℝ))} ≤
        ∫ ω, Real.exp (1 * (X k ω : ℝ)) ∂P :=
      mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hint_exp c
    have hint_val : ∫ ω, Real.exp (1 * (X k ω : ℝ)) ∂P = Real.exp (Real.exp 1 - 1) := by
      have hmgf := TauCeti.Probability.mgf_id_map_cast_poissonMeasure 1
      have h1 := congrFun hmgf 1
      rw [mgf] at h1
      have hsm : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (1 * x))
          ((poissonMeasure 1).map (Nat.cast : ℕ → ℝ)) :=
        (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (1 * x)).aestronglyMeasurable
      change ∫ ω, ((fun x : ℝ ↦ Real.exp (1 * x)) ∘ fun ω ↦ (X k ω : ℝ)) ω ∂P = _
      rw [hX_real_law.integral_comp hsm]
      simpa using h1
    have hsub_ev : ev k ⊆ {ω | c ≤ Real.exp (1 * (X k ω : ℝ))} := by
      intro ω hω
      dsimp only [ev, mem_ofPred_eq] at hω ⊢
      have hmul : (2 + y) * L < (X k ω : ℝ) := (lt_div_iff₀ (log_max_two_pos (k : ℝ))).mp hω
      rw [one_mul]
      exact (Real.exp_le_exp.mpr hmul.le)
    have hle_c : P.real (ev k) ≤ c⁻¹ * Real.exp (Real.exp 1 - 1) := by
      rw [← div_eq_inv_mul, le_div_iff₀' hc_pos]
      exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub_ev) hc_pos.le).trans
        (hmarkov.trans_eq hint_val)
    refine hle_c.trans ?_
    rw [show c⁻¹ = Real.exp (-(2 + y) * L) by
      dsimp only [c]; rw [← Real.exp_neg]; congr 1; ring]
    have hsplit : Real.exp (-(2 + y) * L) = (max (2 : ℝ) (k : ℝ)) ^ (-(2 : ℝ)) *
        Real.exp (-L * y) := by
      have hmax_pos : (0 : ℝ) < max (2 : ℝ) (k : ℝ) := lt_of_lt_of_le two_pos (le_max_left _ _)
      rw [Real.rpow_def_of_pos hmax_pos, ← Real.exp_add]
      congr 1; dsimp only [L]; ring
    rw [hsplit]
    calc
      (max (2 : ℝ) (k : ℝ)) ^ (-(2 : ℝ)) * Real.exp (-L * y) * Real.exp (Real.exp 1 - 1)
          = Real.exp (Real.exp 1 - 1) * (max (2 : ℝ) (k : ℝ)) ^ (-(2 : ℝ)) *
              Real.exp (-L * y) := by ring
      _ ≤ b k := by
        dsimp only [b]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        nlinarith [hL_ge, hy]
  let K₃ : ℝ := 4 * S_inv
  have hK₃_pos : 0 < K₃ := mul_pos (by norm_num) tsum_inv_max_two_sq_pos
  have hE3 : ∀ y : ℝ, 0 ≤ y →
      P.real {ω | ∃ k : ℕ, 4 + y <
        incrementRunningMaxAbs W (k : ℝ≥0) ((k + 1 : ℕ) : ℝ≥0) ω /
          Real.log (max (2 : ℝ) (k : ℝ))} ≤ K₃ * Real.exp (-y) := by
    intro y hy
    let ev (k : ℕ) : Set Ω := {ω | 4 + y <
      incrementRunningMaxAbs W (k : ℝ≥0) ((k + 1 : ℕ) : ℝ≥0) ω / Real.log (max (2 : ℝ) (k : ℝ))}
    rw [show {ω | ∃ k : ℕ, 4 + y <
        incrementRunningMaxAbs W (k : ℝ≥0) ((k + 1 : ℕ) : ℝ≥0) ω /
          Real.log (max (2 : ℝ) (k : ℝ))} = ⋃ k : ℕ, ev k from by ext ω; simp [ev]]
    let b (k : ℕ) : ℝ := 4 * (max (2 : ℝ) (k : ℝ)) ^ (-(2 : ℝ)) * Real.exp (-y)
    have hb_sum : Summable b :=
      (summable_inv_max_two_sq.mul_left 4).mul_right (Real.exp (-y))
    have hsum_val : ∑' k : ℕ, b k = K₃ * Real.exp (-y) := by
      have hpow : (fun k : ℕ ↦ b k) =
          fun k : ℕ ↦ 4 * Real.exp (-y) * (max (2 : ℝ) (k : ℝ)) ^ (-(2 : ℝ)) := by
        funext k; dsimp only [b]; ring
      rw [hpow, tsum_mul_left, show K₃ * Real.exp (-y) = 4 * Real.exp (-y) * S_inv by
        dsimp only [K₃]; ring]
    refine (measureReal_iUnion_le_of_summable ev b
      (fun k ↦ by positivity) hb_sum fun k ↦ ?_).trans_eq hsum_val
    let L : ℝ := Real.log (max (2 : ℝ) (k : ℝ))
    have hL_half : (1 / 2 : ℝ) < L :=
      lt_of_lt_of_le log_two_gt_half (log_max_two_ge_log_two (k : ℝ))
    have hL_pos : 0 < L := by linarith
    have hlt_k : (k : ℝ≥0) < ((k + 1 : ℕ) : ℝ≥0) := by exact_mod_cast Nat.lt_succ_self k
    have htail := hW_br_P.toIsPreBrownianReal.measureReal_lt_incrementRunningMaxAbs_le
      (fun u ↦ (hW_meas_P u).stronglyMeasurable) hW_cont_P hlt_k
      (r := (4 + y) * L) (mul_nonneg (by linarith) hL_pos.le)
    have hev_eq : ev k = {ω | (4 + y) * L <
        incrementRunningMaxAbs W (k : ℝ≥0) ((k + 1 : ℕ) : ℝ≥0) ω} := by
      ext ω; simp [ev, L, lt_div_iff₀ hL_pos]
    rw [hev_eq]
    refine htail.trans ?_
    have hdiff_one : 2 * ((((k + 1 : ℕ) : ℝ≥0) : ℝ) - ((k : ℝ≥0) : ℝ)) = 2 := by
      push_cast; ring
    rw [hdiff_one]
    have hexp_bound : -((4 + y) * L) ^ 2 / 2 ≤ -(2 * L + y) := by
      have hL2 : 4 * L ^ 2 ≥ 1 := by nlinarith
      have h8L : 8 * L ≥ 2 := by linarith
      have hsq : ((4 + y) * L) ^ 2 / 2 = (8 * L) * L + (4 * L ^ 2) * y + (L ^ 2 / 2) * y ^ 2 := by
        ring
      have hy2 : 0 ≤ (L ^ 2 / 2) * y ^ 2 := by positivity
      have h1 : 2 * L ≤ (8 * L) * L := by nlinarith
      have h2 : y ≤ (4 * L ^ 2) * y := by nlinarith
      linarith
    have hpow_eq : Real.exp (-(2 * L + y)) =
        (max (2 : ℝ) (k : ℝ)) ^ (-(2 : ℝ)) * Real.exp (-y) := by
      have hmax_pos : (0 : ℝ) < max (2 : ℝ) (k : ℝ) := lt_of_lt_of_le two_pos (le_max_left _ _)
      rw [neg_add, Real.exp_add, Real.rpow_def_of_pos hmax_pos]
      congr 1; dsimp only [L]; ring
    calc
      4 * Real.exp (-((4 + y) * L) ^ 2 / 2) ≤ 4 * Real.exp (-(2 * L + y)) := by
        gcongr
      _ = b k := by rw [hpow_eq]; dsimp only [b]; ring
  let a : ℝ := a₁ + 2 + 1 / Real.log 2 + 4
  let K : ℝ := K₀ + K₂ + K₃
  let lam : ℝ := min (lam₁ / 3) (min (Real.log 2 / 3) (1 / 3))
  have ha_pos : 0 < a := by positivity [Real.log_pos one_lt_two]
  have hK_pos : 0 < K := by positivity
  have hlam_pos : 0 < lam :=
    lt_min (by positivity) (lt_min (by positivity [Real.log_pos one_lt_two]) (by norm_num))
  have hratio_union : ∀ x : ℝ, 0 ≤ x →
      P.real {ω | ∃ t : ℝ≥0, a + x < kurtzRatio N W ω t} ≤ K * Real.exp (-lam * x) := by
    intro x hx
    let A1 : Set Ω := {ω | ∃ k : ℕ, a₁ + x / 3 <
      |N (k : ℝ) ω - (k : ℝ) - W (k : ℝ≥0) ω| / Real.log (max (2 : ℝ) (k : ℝ))}
    let A2 : Set Ω := {ω | ∃ k : ℕ, 2 + x / 3 < (X k ω : ℝ) / Real.log (max (2 : ℝ) (k : ℝ))}
    let A3 : Set Ω := {ω | ∃ k : ℕ, 4 + x / 3 <
      incrementRunningMaxAbs W (k : ℝ≥0) ((k + 1 : ℕ) : ℝ≥0) ω /
        Real.log (max (2 : ℝ) (k : ℝ))}
    have hsub : {ω | ∃ t : ℝ≥0, a + x < kurtzRatio N W ω t} ⊆ A1 ∪ (A2 ∪ A3) := by
      rintro ω ⟨t, ht⟩
      let k : ℕ := ⌊(t : ℝ)⌋₊
      have hkt : (k : ℝ) ≤ (t : ℝ) := Nat.floor_le t.coe_nonneg
      have htk1 : (t : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one (t : ℝ)
      have hL_pos_k : 0 < Real.log (max (2 : ℝ) (k : ℝ)) := log_max_two_pos (k : ℝ)
      have hL_pos_t : 0 < Real.log (max (2 : ℝ) (t : ℝ)) := log_max_two_pos (t : ℝ)
      have hL_le : Real.log (max (2 : ℝ) (k : ℝ)) ≤ Real.log (max (2 : ℝ) (t : ℝ)) :=
        Real.log_le_log (lt_of_lt_of_le two_pos (le_max_left _ _))
          (max_le (le_max_left _ _) (hkt.trans (le_max_right _ _)))
      have hN_jump : |N (t : ℝ) ω - N (k : ℝ) ω| ≤ (X k ω : ℝ) := by
        have h1 : N (k : ℝ) ω ≤ N (t : ℝ) ω :=
          hN_pois.monotoneOn ω (Nat.cast_nonneg k) t.coe_nonneg hkt
        have h2 : N (t : ℝ) ω ≤ N ((k + 1 : ℕ) : ℝ) ω :=
          hN_pois.monotoneOn ω t.coe_nonneg (Nat.cast_nonneg _) (by push_cast; linarith)
        have hdiff : N ((k + 1 : ℕ) : ℝ) ω - N (k : ℝ) ω = (X k ω : ℝ) := by
          dsimp only [N]
          rw [uniformUnitSplitPoissonProcess_natCast X U (k + 1) ω,
            uniformUnitSplitPoissonProcess_natCast X U k ω, Finset.sum_range_succ,
            add_sub_cancel_left]
        rw [abs_of_nonneg (sub_nonneg.mpr h1)]
        linarith
      have hW_osc : |W t ω - W (k : ℝ≥0) ω| ≤
          incrementRunningMaxAbs W (k : ℝ≥0) ((k + 1 : ℕ) : ℝ≥0) ω :=
        le_incrementRunningMaxAbs_of_mem_Icc (hW_cont_P ω)
          ⟨by exact_mod_cast hkt, by exact_mod_cast htk1.le⟩
      have ht_k : |(t : ℝ) - (k : ℝ)| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr hkt)]; linarith
      have htri : |N (t : ℝ) ω - (t : ℝ) - W t ω| ≤
          |N (k : ℝ) ω - (k : ℝ) - W (k : ℝ≥0) ω| + (X k ω : ℝ) + 1 +
            incrementRunningMaxAbs W (k : ℝ≥0) ((k + 1 : ℕ) : ℝ≥0) ω := by
        have hid : N (t : ℝ) ω - (t : ℝ) - W t ω =
            (N (k : ℝ) ω - (k : ℝ) - W (k : ℝ≥0) ω) + (N (t : ℝ) ω - N (k : ℝ) ω) -
              ((t : ℝ) - (k : ℝ)) - (W t ω - W (k : ℝ≥0) ω) := by ring
        rw [hid]
        have h1 := abs_sub ((N (k : ℝ) ω - (k : ℝ) - W (k : ℝ≥0) ω) +
          (N (t : ℝ) ω - N (k : ℝ) ω) - ((t : ℝ) - (k : ℝ))) (W t ω - W (k : ℝ≥0) ω)
        have h2 := abs_sub ((N (k : ℝ) ω - (k : ℝ) - W (k : ℝ≥0) ω) +
          (N (t : ℝ) ω - N (k : ℝ) ω)) ((t : ℝ) - (k : ℝ))
        have h3 := abs_add_le (N (k : ℝ) ω - (k : ℝ) - W (k : ℝ≥0) ω)
          (N (t : ℝ) ω - N (k : ℝ) ω)
        linarith
      have hdiv_le : kurtzRatio N W ω t ≤
          |N (k : ℝ) ω - (k : ℝ) - W (k : ℝ≥0) ω| / Real.log (max (2 : ℝ) (k : ℝ)) +
            (X k ω : ℝ) / Real.log (max (2 : ℝ) (k : ℝ)) + 1 / Real.log 2 +
            incrementRunningMaxAbs W (k : ℝ≥0) ((k + 1 : ℕ) : ℝ≥0) ω /
              Real.log (max (2 : ℝ) (k : ℝ)) := by
        have hA : |N (k : ℝ) ω - (k : ℝ) - W (k : ℝ≥0) ω| / Real.log (max (2 : ℝ) (t : ℝ)) ≤
            |N (k : ℝ) ω - (k : ℝ) - W (k : ℝ≥0) ω| / Real.log (max (2 : ℝ) (k : ℝ)) :=
          div_le_div_of_nonneg_left (abs_nonneg _) hL_pos_k hL_le
        have hB : (X k ω : ℝ) / Real.log (max (2 : ℝ) (t : ℝ)) ≤
            (X k ω : ℝ) / Real.log (max (2 : ℝ) (k : ℝ)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hL_pos_k hL_le
        have hC : 1 / Real.log (max (2 : ℝ) (t : ℝ)) ≤ 1 / Real.log 2 :=
          div_le_div_of_nonneg_left zero_le_one (Real.log_pos one_lt_two)
            (log_max_two_ge_log_two (t : ℝ))
        have hD : incrementRunningMaxAbs W (k : ℝ≥0) ((k + 1 : ℕ) : ℝ≥0) ω /
              Real.log (max (2 : ℝ) (t : ℝ)) ≤
            incrementRunningMaxAbs W (k : ℝ≥0) ((k + 1 : ℕ) : ℝ≥0) ω /
              Real.log (max (2 : ℝ) (k : ℝ)) :=
          div_le_div_of_nonneg_left (incrementRunningMaxAbs_nonneg (hW_cont_P ω)
            (by exact_mod_cast Nat.le_succ k)) hL_pos_k hL_le
        calc
          kurtzRatio N W ω t
              ≤ (|N (k : ℝ) ω - (k : ℝ) - W (k : ℝ≥0) ω| + (X k ω : ℝ) + 1 +
                  incrementRunningMaxAbs W (k : ℝ≥0) ((k + 1 : ℕ) : ℝ≥0) ω) /
                  Real.log (max (2 : ℝ) (t : ℝ)) :=
            div_le_div_of_nonneg_right htri hL_pos_t.le
          _ = |N (k : ℝ) ω - (k : ℝ) - W (k : ℝ≥0) ω| / Real.log (max (2 : ℝ) (t : ℝ)) +
                (X k ω : ℝ) / Real.log (max (2 : ℝ) (t : ℝ)) +
                1 / Real.log (max (2 : ℝ) (t : ℝ)) +
                incrementRunningMaxAbs W (k : ℝ≥0) ((k + 1 : ℕ) : ℝ≥0) ω /
                  Real.log (max (2 : ℝ) (t : ℝ)) := by ring
          _ ≤ _ := by linarith
      by_contra hnot
      simp only [mem_union, not_or] at hnot
      have h1 : |N (k : ℝ) ω - (k : ℝ) - W (k : ℝ≥0) ω| / Real.log (max (2 : ℝ) (k : ℝ)) ≤
          a₁ + x / 3 := not_lt.mp fun hlt ↦ hnot.1 ⟨k, hlt⟩
      have h2 : (X k ω : ℝ) / Real.log (max (2 : ℝ) (k : ℝ)) ≤ 2 + x / 3 :=
        not_lt.mp fun hlt ↦ hnot.2.1 ⟨k, hlt⟩
      have h3 : incrementRunningMaxAbs W (k : ℝ≥0) ((k + 1 : ℕ) : ℝ≥0) ω /
          Real.log (max (2 : ℝ) (k : ℝ)) ≤ 4 + x / 3 :=
        not_lt.mp fun hlt ↦ hnot.2.2 ⟨k, hlt⟩
      dsimp only [a] at ht
      linarith
    have hbound1 := hE1 (x / 3) (by positivity)
    have hbound2 := hE2 (x / 3) (by positivity)
    have hbound3 := hE3 (x / 3) (by positivity)
    have hu : P.real (A1 ∪ (A2 ∪ A3)) ≤ P.real A1 + (P.real A2 + P.real A3) :=
      (measureReal_union_le A1 (A2 ∪ A3)).trans (add_le_add le_rfl (measureReal_union_le A2 A3))
    have hlam_1 : -lam₁ * (x / 3) ≤ -lam * x := by
      have : lam ≤ lam₁ / 3 := min_le_left _ _
      nlinarith
    have hlam_2 : -Real.log 2 * (x / 3) ≤ -lam * x := by
      have : lam ≤ Real.log 2 / 3 := (min_le_right _ _).trans (min_le_left _ _)
      nlinarith
    have hlam_3 : -(x / 3) ≤ -lam * x := by
      have : lam ≤ 1 / 3 := (min_le_right _ _).trans (min_le_right _ _)
      nlinarith
    calc
      P.real {ω | ∃ t : ℝ≥0, a + x < kurtzRatio N W ω t}
          ≤ P.real (A1 ∪ (A2 ∪ A3)) := measureReal_mono hsub
      _ ≤ P.real A1 + (P.real A2 + P.real A3) := hu
      _ ≤ K₀ * Real.exp (-lam₁ * (x / 3)) +
            (K₂ * Real.exp (-Real.log 2 * (x / 3)) + K₃ * Real.exp (-(x / 3))) :=
          add_le_add hbound1 (add_le_add hbound2 hbound3)
      _ ≤ K₀ * Real.exp (-lam * x) +
            (K₂ * Real.exp (-lam * x) + K₃ * Real.exp (-lam * x)) := by
          gcongr
      _ = K * Real.exp (-lam * x) := by dsimp only [K]; ring
  have hBdd_ae : ∀ᵐ ω ∂P, BddAbove (Set.range (kurtzRatio N W ω)) := by
    let B (n : ℕ) : Set Ω := {ω | ∃ q : {q : ℚ // 0 ≤ q},
      a + (n : ℝ) < kurtzRatio N W ω ⟨(q.1 : ℝ), Rat.cast_nonneg.mpr q.2⟩}
    have hB_enn : ∀ n : ℕ, P (B n) ≤ ENNReal.ofReal (K * Real.exp (-lam * (n : ℝ))) := by
      intro n
      have hsub : B n ⊆ {ω | ∃ t : ℝ≥0, a + (n : ℝ) < kurtzRatio N W ω t} := by
        rintro ω ⟨q, hq⟩; exact ⟨_, hq⟩
      have hreal : P.real (B n) ≤ K * Real.exp (-lam * (n : ℝ)) :=
        (measureReal_mono hsub).trans (hratio_union n (Nat.cast_nonneg n))
      rw [← ENNReal.ofReal_toReal (measure_ne_top P (B n)), ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal hreal
    have hsum_K : Summable (fun n : ℕ ↦ K * Real.exp (-lam * (n : ℝ))) := by
      have hlt : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hlam_pos)
      have hgeom : Summable (fun n : ℕ ↦ Real.exp (-lam) ^ n) :=
        summable_geometric_of_lt_one (Real.exp_pos _).le hlt
      refine (hgeom.mul_left K).congr fun n ↦ ?_
      rw [← Real.exp_nat_mul]
      congr 2
      ring
    have htsum_ne : ∑' n : ℕ, P (B n) ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hB_enn)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_K]
      exact ENNReal.ofReal_ne_top
    have hae_bc : ∀ᵐ ω ∂P, ∃ N0 : ℕ, ω ∉ B N0 := by
      rw [ae_iff]
      refine measure_mono_null (fun ω hω ↦ ?_) (measure_limsup_atTop_eq_zero htsum_ne)
      rw [limsup_eq_iInf_iSup_of_nat]
      simp only [iInf_eq_iInter, iSup_eq_iUnion, mem_iInter, mem_iUnion]
      intro N0
      by_contra hnone
      push Not at hnone
      exact hω ⟨N0, hnone N0 le_rfl⟩
    filter_upwards [hae_bc] with ω ⟨N0, hN0⟩
    rw [kurtzRatio_bddAbove_iff_nnrat (hN_pois.isCadlag ω) (hW_cont_P ω)]
    refine ⟨a + (N0 : ℝ), ?_⟩
    rintro _ ⟨q, rfl⟩
    exact not_lt.mp fun hlt ↦ hN0 ⟨q, hlt⟩
  have htail_Z : ∀ x : ℝ, 0 ≤ x →
      P.real {ω | a + x < kurtzCouplingSup N W ω} ≤ K * Real.exp (-lam * x) := by
    intro x hx
    have hsub : {ω | a + x < kurtzCouplingSup N W ω} ⊆
        {ω | ∃ t : ℝ≥0, a + x < kurtzRatio N W ω t} := by
      intro ω hω
      by_cases hbdd : BddAbove (Set.range (kurtzRatio N W ω))
      · rw [mem_ofPred_eq, kurtzCouplingSup_def] at hω
        obtain ⟨_, ⟨t, rfl⟩, ht⟩ :=
          (lt_csSup_iff hbdd (Set.range_nonempty _)).mp hω
        exact ⟨t, ht⟩
      · have hbdd_raw : ¬ BddAbove (Set.range fun t : ℝ≥0 ↦
            |N (t : ℝ) ω - (t : ℝ) - W t ω| / Real.log (max (2 : ℝ) (t : ℝ))) := hbdd
        have h0 : kurtzCouplingSup N W ω = 0 := by
          rw [kurtzCouplingSup_def, Real.iSup_of_not_bddAbove hbdd_raw]
        rw [mem_ofPred_eq, h0] at hω
        linarith
    exact (measureReal_mono hsub).trans (hratio_union x hx)
  obtain ⟨hMGF, hMean⟩ := integrable_exp_mul_and_id_of_exp_tail hZ_meas
    (kurtzCouplingSup_nonneg N W) hK_pos.le hlam_pos htail_Z
  exact ⟨Ω, inferInstance, P, inferInstance, N, W, hN_pois, hW_br_P, hW_cont_P, hBdd_ae, hZ_meas,
    ⟨a, K, lam, ha_pos, hK_pos, hlam_pos, htail_Z⟩, ⟨lam, hlam_pos, hMGF⟩, hMean⟩

end StrongApproximation

section SharpnessWitnesses

/-- Base case: for the deterministic unit drift `N(t) = max t 0` paired with `W = 0`,
`kurtzCouplingSup N W` vanishes identically. -/
theorem kurtzCouplingSup_drift_eq_zero {Ω : Type*} (ω : Ω) :
    kurtzCouplingSup (fun t _ ↦ max t 0) (fun _ _ ↦ (0 : ℝ)) ω = 0 := by
  rw [kurtzCouplingSup_def]
  have hzero : (fun t : ℝ≥0 ↦
      |max (t : ℝ) 0 - (t : ℝ) - 0| / Real.log (max (2 : ℝ) (t : ℝ))) = fun _ ↦ (0 : ℝ) := by
    funext t
    rw [max_eq_left t.coe_nonneg, sub_self, sub_zero, abs_zero, zero_div]
  rw [hzero]
  exact ciSup_const

/-- Sharpness witness: for the mismatched rate-`2` deterministic drift `N(t) = 2 * max t 0` paired
with `W = 0`, the Kurtz ratio set is not bounded above for any `ω : Ω`. -/
theorem not_kurtzCouplingSup_bddAbove_doubleDrift {Ω : Type*} (_ω : Ω) :
    ¬ BddAbove (Set.range fun t : ℝ≥0 ↦
      |2 * max (t : ℝ) 0 - (t : ℝ) - (0 : ℝ)| / Real.log (max (2 : ℝ) (t : ℝ))) := by
  rintro ⟨M, hM⟩
  have hpos : Tendsto (fun t : ℝ ↦ t / Real.log t) atTop atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_
    have h0 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp h0 (1 / (max b 1)) (by positivity)
    refine ⟨max R 2, fun x hx ↦ ?_⟩
    have hx2 : 2 ≤ x := (le_max_right R 2).trans hx
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hdist0 : dist (Real.log x / x ^ (1 : ℝ)) 0 < 1 / max b 1 :=
      hR x ((le_max_left R 2).trans hx)
    rw [Real.dist_eq, sub_zero, Real.rpow_one] at hdist0
    have hle : Real.log x / x < 1 / max b 1 := (le_abs_self _).trans_lt hdist0
    have hinv : max b 1 < x / Real.log x := by
      rw [lt_div_iff₀ hlog_pos]
      have hx_pos : (0 : ℝ) < x := by linarith
      have hb1_pos : (0 : ℝ) < max b 1 := by positivity
      have h1 : Real.log x < x / max b 1 := by
        simpa [one_div, div_eq_inv_mul] using (div_lt_iff₀ hx_pos).mp hle
      rw [lt_div_iff₀ hb1_pos] at h1
      linarith
    exact (le_max_left b 1).trans hinv.le
  obtain ⟨t, ht⟩ := (Filter.tendsto_atTop.mp hpos (M + 1)).exists_forall_of_atTop
  have hgt : max t 2 ≥ 2 := le_max_right _ _
  have hval : M + 1 ≤ (max t 2) / Real.log (max t 2) := ht (max t 2) (le_max_left _ _)
  let u : ℝ≥0 := ⟨max t 2, by linarith⟩
  have hmem := hM ⟨u, rfl⟩
  have heq : |2 * max (u : ℝ) 0 - (u : ℝ) - 0| / Real.log (max (2 : ℝ) (u : ℝ)) =
      (max t 2) / Real.log (max t 2) := by
    have hu2 : (2 : ℝ) ≤ (u : ℝ) := hgt
    have hu0 : (0 : ℝ) ≤ (u : ℝ) := by linarith
    rw [max_eq_left hu0, max_eq_right hu2, sub_zero, show 2 * (u : ℝ) - (u : ℝ) = (u : ℝ) by ring,
      abs_of_nonneg hu0]
    rfl
  linarith

end SharpnessWitnesses

end ProbabilityTheory
