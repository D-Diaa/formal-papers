module

public import PaperLib.Probability.ExtremeValue.DomainsOfAttraction.Basic
public import PaperLib.Probability.ExtremeValue.VonMises
public import Mathlib.Probability.Distributions.Geometric
public import TauCeti.Probability.Cdf

import PaperLib.Probability.ExtremeValue.GumbelScaling
import PaperLib.Probability.ExtremeValue.TailEquivalence
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Discrete Extreme-Value Tails, Shimura Discretizations, and Anderson's Theorem

Bridges discrete probability laws `μ : Measure ℕ` with real extreme-value theory via floor
(`Nat.floor`) and ceiling (`Nat.ceil`) discretizations, proves Shimura's (2012, Corollary 1)
continuous Gumbel-attracted realization of discrete exponential tail-ratio laws, formalizes
Anderson's (1970, Theorem 2) discrete extreme-value characterization, and establishes an
oscillating-ratio obstruction excluding non-convergent discrete tail ratios from any continuous
Gumbel discretization.

## Main declarations

* `ProbabilityTheory.discreteSurvival`: discrete survival function `μ.real (Set.Ioi k)` on `ℕ`.
* `ProbabilityTheory.eq_of_discreteSurvival_eq`,
  `ProbabilityTheory.discreteSurvival_map_floor`, `ProbabilityTheory.discreteSurvival_map_ceil`,
  `ProbabilityTheory.survivalFun_map_natCast`: exact tail identities and uniqueness for
  floor/ceiling pushforwards and real casts of `ℕ`-valued laws.
* `ProbabilityTheory.exists_noAtoms_map_floor_inMaxDomainOfAttraction_gumbel`,
  `ProbabilityTheory.exists_noAtoms_map_ceil_inMaxDomainOfAttraction_gumbel`: Shimura (2012,
  Corollary 1) continuous Gumbel-attracted discretizations via piecewise log-linear interpolation.
* `ProbabilityTheory.tendsto_discreteSurvival_succ_div_iff`: Anderson's (1970, Theorem 2)
  equivalence between asymptotic geometric tail ratios `s (n + 1) / s n → exp (-θ)` and two-sided
  asymptotic Gumbel bounds for `cdf (μ.map Nat.cast) (b m + x) ^ m`.
* `ProbabilityTheory.eq_of_tendsto_survivalFun_natCast_subseq_gumbel`,
  `ProbabilityTheory.eq_of_tendsto_discreteSurvival_subseq_map_floor_gumbel`,
  `ProbabilityTheory.eq_of_tendsto_discreteSurvival_subseq_map_ceil_gumbel`: oscillating-ratio
  obstructions for Gumbel discretizations.
* `ProbabilityTheory.tendsto_discreteSurvival_geometricMeasure`,
  `ProbabilityTheory.exists_discrete_not_map_floor_gumbel`: geometric-law witness and
  alternating-ratio counterwitness.
-/

public section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Discrete Survival Functions and Floor/Ceiling Discretization Tails -/

section DiscreteSurvival

/-- Discrete survival function `k ↦ μ.real (Set.Ioi k)` of a measure `μ` on `ℕ`. -/
noncomputable def discreteSurvival (μ : Measure ℕ) (k : ℕ) : ℝ :=
  μ.real (Ioi k)

/-- Definitional unfolding of `discreteSurvival`. -/
theorem discreteSurvival_def (μ : Measure ℕ) (k : ℕ) :
    discreteSurvival μ k = μ.real (Ioi k) := (rfl)

/-- `discreteSurvival` is nonnegative. -/
theorem discreteSurvival_nonneg (μ : Measure ℕ) (k : ℕ) : 0 ≤ discreteSurvival μ k :=
  measureReal_nonneg

/-- `discreteSurvival` of a probability measure is bounded above by `1`. -/
theorem discreteSurvival_le_one (μ : Measure ℕ) [IsProbabilityMeasure μ] (k : ℕ) :
    discreteSurvival μ k ≤ 1 := by
  rw [discreteSurvival_def]
  exact measureReal_le_one

/-- `discreteSurvival μ` is antitone on `ℕ`. -/
theorem antitone_discreteSurvival (μ : Measure ℕ) [IsFiniteMeasure μ] :
    Antitone (discreteSurvival μ) := fun a b hab ↦ by
  simp only [discreteSurvival_def]
  exact measureReal_mono (Ioi_subset_Ioi hab)

/-- `discreteSurvival μ k` equals `1 - μ.real (Iic k)` for probability measures on `ℕ`. -/
theorem discreteSurvival_eq_one_sub_Iic (μ : Measure ℕ) [IsProbabilityMeasure μ] (k : ℕ) :
    discreteSurvival μ k = 1 - μ.real (Iic k) := by
  rw [discreteSurvival_def, ← compl_Iic, probReal_compl_eq_one_sub MeasurableSet.of_discrete]

/-- `discreteSurvival μ 0` equals `1 - μ.real {0}` for probability measures on `ℕ`. -/
theorem discreteSurvival_zero_eq_one_sub_singleton (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    discreteSurvival μ 0 = 1 - μ.real {0} := by
  rw [discreteSurvival_eq_one_sub_Iic, show (Iic 0 : Set ℕ) = {0} by ext x; simp]

/-- Singleton mass `μ.real {k + 1}` equals `discreteSurvival μ k - discreteSurvival μ (k + 1)`. -/
theorem measureReal_singleton_succ_eq_sub (μ : Measure ℕ) [IsFiniteMeasure μ] (k : ℕ) :
    μ.real {k + 1} = discreteSurvival μ k - discreteSurvival μ (k + 1) := by
  have hdiff : ({k + 1} : Set ℕ) = Ioi k \ Ioi (k + 1) := by
    ext j; simp only [mem_singleton_iff, Set.mem_sdiff, mem_Ioi]; omega
  rw [hdiff, measureReal_sdiff (Ioi_subset_Ioi (Nat.le_succ k)) MeasurableSet.of_discrete,
    discreteSurvival_def, discreteSurvival_def]

/-- Two Borel probability measures on `ℕ` with identical `discreteSurvival` are equal. -/
theorem eq_of_discreteSurvival_eq {μ₁ μ₂ : Measure ℕ} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] (h : ∀ k : ℕ, discreteSurvival μ₁ k = discreteSurvival μ₂ k) :
    μ₁ = μ₂ := by
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ₁ {k}),
    ← ENNReal.ofReal_toReal (measure_ne_top μ₂ {k})]
  congr 1
  cases k with
  | zero =>
    have hz := h 0
    rw [discreteSurvival_zero_eq_one_sub_singleton,
      discreteSurvival_zero_eq_one_sub_singleton] at hz
    change μ₁.real {0} = μ₂.real {0}
    linarith
  | succ k =>
    change μ₁.real {k + 1} = μ₂.real {k + 1}
    rw [measureReal_singleton_succ_eq_sub, measureReal_singleton_succ_eq_sub, h k, h (k + 1)]

/-- For a probability measure `μ` on `ℕ`, `survivalFun (μ.map Nat.cast) x` equals
`discreteSurvival μ ⌊x⌋₊` when `0 ≤ x`, and `1` when `x < 0`. -/
theorem survivalFun_map_natCast (μ : Measure ℕ) [IsProbabilityMeasure μ] (x : ℝ) :
    survivalFun (μ.map (Nat.cast : ℕ → ℝ)) x =
      if 0 ≤ x then discreteSurvival μ ⌊x⌋₊ else 1 := by
  rw [survivalFun_def]
  split_ifs with hx
  · rw [Measure.cdf_map_natCast μ hx, discreteSurvival_eq_one_sub_Iic]
  · rw [Measure.cdf_map_natCast_of_neg μ (not_le.mp hx), sub_zero]

/-- At natural numbers `k : ℕ`, `survivalFun (μ.map Nat.cast) k = discreteSurvival μ k`. -/
theorem survivalFun_map_natCast_nat (μ : Measure ℕ) [IsProbabilityMeasure μ] (k : ℕ) :
    survivalFun (μ.map (Nat.cast : ℕ → ℝ)) k = discreteSurvival μ k := by
  rw [survivalFun_map_natCast μ k, ite_eq_left (Nat.cast_nonneg k), Nat.floor_natCast]

/-- `discreteSurvival μ k → 0` as `k → ∞` for any probability measure `μ` on `ℕ`. -/
theorem tendsto_discreteSurvival_atTop_zero (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    Tendsto (discreteSurvival μ) atTop (𝓝 0) := by
  have hlim : Tendsto (fun k : ℕ ↦ survivalFun (μ.map (Nat.cast : ℕ → ℝ)) k) atTop (𝓝 0) :=
    (tendsto_survivalFun_atTop _).comp tendsto_natCast_atTop_atTop
  simpa only [survivalFun_map_natCast_nat] using hlim

/-- Preimage identity `Nat.floor ⁻¹' Ioi k = Ici (k + 1)` on `ℝ`. -/
theorem preimage_floor_Ioi (k : ℕ) :
    Nat.floor ⁻¹' Ioi k = Ici ((k + 1 : ℕ) : ℝ) := by
  ext x
  simp only [mem_preimage, mem_Ioi, mem_Ici]
  rcases le_or_gt 0 x with hx | hx
  · rw [← Nat.succ_le_iff, Nat.le_floor_iff hx]
  · rw [Nat.floor_of_nonpos hx.le]
    refine iff_of_false (Nat.not_lt_zero k) fun hle ↦ ?_
    have : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    linarith

/-- Preimage identity `Nat.ceil ⁻¹' Ioi k = Ioi (k : ℝ)` on `ℝ`. -/
theorem preimage_ceil_Ioi (k : ℕ) :
    Nat.ceil ⁻¹' Ioi k = Ioi (k : ℝ) := by
  ext x
  simp only [mem_preimage, mem_Ioi, Nat.lt_ceil]

/-- Tail probability of the floor discretization `ν.map Nat.floor`:
`discreteSurvival (ν.map Nat.floor) k = ν.real (Ici (k + 1))`. -/
theorem discreteSurvival_map_floor (ν : Measure ℝ) (k : ℕ) :
    discreteSurvival (ν.map Nat.floor) k = ν.real (Ici ((k + 1 : ℕ) : ℝ)) := by
  rw [discreteSurvival_def,
    map_measureReal_apply Nat.floor_mono.measurable MeasurableSet.of_discrete,
    preimage_floor_Ioi]

/-- For an atomless probability measure `ν` (or whenever `ν {k + 1} = 0`),
`discreteSurvival (ν.map Nat.floor) k = survivalFun ν (k + 1)`. -/
theorem discreteSurvival_map_floor_eq_survivalFun (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {k : ℕ} (hk : ν {((k + 1 : ℕ) : ℝ)} = 0) :
    discreteSurvival (ν.map Nat.floor) k = survivalFun ν ((k + 1 : ℕ) : ℝ) := by
  rw [discreteSurvival_map_floor, survivalFun_eq_measureReal_Ioi,
    measureReal_congr (Ioi_ae_eq_Ici' hk).symm]

/-- Tail probability of the ceiling discretization `ν.map Nat.ceil`:
`discreteSurvival (ν.map Nat.ceil) k = survivalFun ν k`. -/
theorem discreteSurvival_map_ceil (ν : Measure ℝ) [IsProbabilityMeasure ν] (k : ℕ) :
    discreteSurvival (ν.map Nat.ceil) k = survivalFun ν (k : ℝ) := by
  rw [discreteSurvival_def,
    map_measureReal_apply Nat.ceil_mono.measurable MeasurableSet.of_discrete,
    preimage_ceil_Ioi, survivalFun_eq_measureReal_Ioi]

/-- Positivity propagation for antitone sequences with strictly positive limiting consecutive
ratios: if `s` is antitone, nonnegative, and `s (n + 1) / s n → r` with `0 < r`, then `0 < s k`
for all `k : ℕ`. -/
theorem pos_of_antitone_tendsto_succ_div_pos {s : ℕ → ℝ} (hs_anti : Antitone s)
    (hs_nn : ∀ n, 0 ≤ s n) {r : ℝ} (hr : 0 < r)
    (hlim : Tendsto (fun n ↦ s (n + 1) / s n) atTop (𝓝 r)) (k : ℕ) : 0 < s k := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (Ioi_mem_nhds hr))
  set m := max N k
  have hpos : 0 < s (m + 1) / s m := hN m (le_max_left N k)
  have hsm_ne : s m ≠ 0 := fun h0 ↦ by simp [h0] at hpos
  exact (lt_of_le_of_ne (hs_nn m) (Ne.symm hsm_ne)).trans_le (hs_anti (le_max_right N k))

end DiscreteSurvival

/-! ### 2. Shimura (2012) Continuous Gumbel-Attracted Discretization -/

section ShimuraDiscretization

/-- Piecewise log-linear survival function on `ℝ` interpolating `s : ℕ → ℝ`: equal to `1` on
`(-∞, 0]` and `s n * (s (n + 1) / s n) ^ (x - n)` on `[n, n + 1]`. -/
private noncomputable def logLinearSurvival (s : ℕ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 0 then 1 else s ⌊x⌋₊ * (s (⌊x⌋₊ + 1) / s ⌊x⌋₊) ^ (x - (⌊x⌋₊ : ℝ))

private lemma logLinearSurvival_nat {s : ℕ → ℝ} (hs0 : s 0 = 1) (n : ℕ) :
    logLinearSurvival s (n : ℝ) = s n := by
  rcases n with _ | n
  · simp [logLinearSurvival, hs0]
  · have hfl : ⌊((n + 1 : ℕ) : ℝ)⌋₊ = n + 1 := Nat.floor_natCast (n + 1)
    have hpos : ¬ ((n + 1 : ℕ) : ℝ) ≤ 0 := by
      have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      linarith
    simp only [logLinearSurvival, hpos, ↓reduceIte, hfl, sub_self, rpow_zero, mul_one]

private lemma logLinearSurvival_eq_on_Icc {s : ℕ → ℝ} (hs0 : s 0 = 1)
    (hs_pos : ∀ n, 0 < s n) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (n : ℝ) (n + 1)) :
    logLinearSurvival s x = s n * (s (n + 1) / s n) ^ (x - n) := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · have h1 : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [h1, logLinearSurvival_nat hs0 (n + 1)]
    have hsub : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
    rw [hsub, rpow_one, mul_div_cancel₀ _ (hs_pos n).ne']
  · have hx_nn : 0 ≤ x := (Nat.cast_nonneg n).trans hx.1
    have hfl : ⌊x⌋₊ = n := (Nat.floor_eq_iff hx_nn).mpr ⟨hx.1, hlt⟩
    rcases eq_or_lt_of_le hx_nn with hx0 | hxpos
    · rw [← hx0] at hx ⊢
      have hn0 : n = 0 := by
        by_contra hne
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
        linarith [hx.1]
      subst hn0
      simp [logLinearSurvival, hs0]
    · simp only [logLinearSurvival, not_le.mpr hxpos, ↓reduceIte, hfl]

private lemma continuous_logLinearSurvival {s : ℕ → ℝ} (hs0 : s 0 = 1)
    (hs_pos : ∀ n, 0 < s n) : Continuous (logLinearSurvival s) := by
  have hseg : ∀ n : ℕ, ContinuousOn (logLinearSurvival s) (Icc (n : ℝ) (n + 1)) := fun n ↦ by
    have hcont : ContinuousOn (fun x : ℝ ↦ s n * (s (n + 1) / s n) ^ (x - n))
        (Icc (n : ℝ) (n + 1)) := by
      refine Continuous.continuousOn ?_
      exact continuous_const.mul (Continuous.rpow continuous_const
        (continuous_id.sub continuous_const)
        (fun _ ↦ Or.inl (div_pos (hs_pos (n + 1)) (hs_pos n)).ne'))
    exact hcont.congr (fun x hx ↦ logLinearSurvival_eq_on_Icc hs0 hs_pos n hx)
  have hneg : ContinuousOn (logLinearSurvival s) (Iic (0 : ℝ)) :=
    (continuousOn_const (c := (1 : ℝ))).congr
      (fun x hx ↦ by simp [logLinearSurvival, mem_Iic.mp hx])
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · exact (hneg.continuousWithinAt hx0.le).continuousAt (Iic_mem_nhds hx0)
  · have hglue : Continuous (fun y : ℝ ↦ if y ≤ 0 then (1 : ℝ) else
        s 0 * (s (0 + 1) / s 0) ^ (y - (0 : ℕ))) :=
      Continuous.if_le continuous_const (continuous_const.mul (Continuous.rpow continuous_const
        (continuous_id.sub continuous_const)
        (fun _ ↦ Or.inl (div_pos (hs_pos 1) (hs_pos 0)).ne'))) continuous_id continuous_const
        (fun y hy ↦ by simp [hy, hs0])
    refine (hglue.continuousAt (x := 0)).congr ?_
    filter_upwards [Iio_mem_nhds one_pos] with y hy
    rcases le_or_gt y 0 with hy0 | hy0
    · simp [logLinearSurvival, hy0]
    · rw [ite_eq_right (not_le.mpr hy0)]
      exact (logLinearSurvival_eq_on_Icc hs0 hs_pos 0 ⟨by simpa using hy0.le,
        by simpa using hy.le⟩).symm
  · set n : ℕ := ⌊x⌋₊
    have hn_le : (n : ℝ) ≤ x := Nat.floor_le hx0.le
    have hx_lt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
    rcases eq_or_lt_of_le hn_le with hxn | hnx
    · rcases n with _ | m
      · simp at hxn; linarith
      · have hsucc : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        have hglue : Continuous (fun y : ℝ ↦ if y ≤ (m : ℝ) + 1 then
            s m * (s (m + 1) / s m) ^ (y - m) else
            s (m + 1) * (s (m + 2) / s (m + 1)) ^ (y - ((m + 1 : ℕ) : ℝ))) :=
          Continuous.if_le
            (continuous_const.mul (Continuous.rpow continuous_const
              (continuous_id.sub continuous_const)
              (fun _ ↦ Or.inl (div_pos (hs_pos (m + 1)) (hs_pos m)).ne')))
            (continuous_const.mul (Continuous.rpow continuous_const
              (continuous_id.sub continuous_const)
              (fun _ ↦ Or.inl (div_pos (hs_pos (m + 2)) (hs_pos (m + 1))).ne')))
            continuous_id continuous_const fun y hy ↦ by
              rw [hy, show (m : ℝ) + 1 - (m : ℝ) = 1 by ring, rpow_one,
                mul_div_cancel₀ _ (hs_pos m).ne',
                show (m : ℝ) + 1 - ((m + 1 : ℕ) : ℝ) = 0 by push_cast; ring, rpow_zero, mul_one]
        refine (hglue.continuousAt (x := x)).congr ?_
        filter_upwards [Ioo_mem_nhds (by linarith : (m : ℝ) < x)
          (by linarith : x < ((m + 1 : ℕ) : ℝ) + 1)] with y hy
        rcases le_or_gt y ((m : ℝ) + 1) with hym | hym
        · rw [ite_eq_left hym]
          exact (logLinearSurvival_eq_on_Icc hs0 hs_pos m ⟨hy.1.le, hym⟩).symm
        · rw [ite_eq_right (not_le.mpr hym)]
          exact (logLinearSurvival_eq_on_Icc hs0 hs_pos (m + 1) ⟨by linarith, hy.2.le⟩).symm
    · exact ((hseg n).continuousWithinAt ⟨hnx.le, hx_lt.le⟩).continuousAt
        (Filter.mem_of_superset (Ioo_mem_nhds hnx hx_lt) Ioo_subset_Icc_self)

private lemma antitone_logLinearSurvival {s : ℕ → ℝ} (hs0 : s 0 = 1)
    (hs_anti : Antitone s) (hs_pos : ∀ n, 0 < s n) : Antitone (logLinearSurvival s) := by
  have hseg : ∀ n : ℕ, AntitoneOn (logLinearSurvival s) (Icc (n : ℝ) (n + 1)) :=
    fun n x hx y hy hxy ↦ by
      rw [logLinearSurvival_eq_on_Icc hs0 hs_pos n hx, logLinearSurvival_eq_on_Icc hs0 hs_pos n hy]
      have hrat_pos : 0 < s (n + 1) / s n := div_pos (hs_pos (n + 1)) (hs_pos n)
      have hrat_le : s (n + 1) / s n ≤ 1 :=
        (div_le_one (hs_pos n)).mpr (hs_anti (Nat.le_succ n))
      exact mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_ge hrat_pos hrat_le (by linarith)) (hs_pos n).le
  intro x y hxy
  rcases le_or_gt y 0 with hy0 | hy0
  · simp [logLinearSurvival, hxy.trans hy0, hy0]
  · rcases le_or_gt x 0 with hx0 | hx0
    · have h0 : logLinearSurvival s x = 1 := by simp [logLinearSurvival, hx0]
      rw [h0]
      set m : ℕ := ⌊y⌋₊
      have hm1 : y ∈ Icc (m : ℝ) (m + 1) := ⟨Nat.floor_le hy0.le, (Nat.lt_floor_add_one y).le⟩
      have hm2 : (m : ℝ) ∈ Icc (m : ℝ) (m + 1) := ⟨le_rfl, by linarith⟩
      calc
        logLinearSurvival s y ≤ logLinearSurvival s (m : ℝ) := hseg m hm2 hm1 (Nat.floor_le hy0.le)
        _ = s m := logLinearSurvival_nat hs0 m
        _ ≤ s 0 := hs_anti (Nat.zero_le m)
        _ = 1 := hs0
    · set k : ℕ := ⌊x⌋₊
      set m : ℕ := ⌊y⌋₊
      have hkm : k ≤ m := Nat.floor_mono hxy
      have hkx : x ∈ Icc (k : ℝ) (k + 1) := ⟨Nat.floor_le hx0.le, (Nat.lt_floor_add_one x).le⟩
      have hmy : y ∈ Icc (m : ℝ) (m + 1) := ⟨Nat.floor_le hy0.le, (Nat.lt_floor_add_one y).le⟩
      rcases eq_or_lt_of_le hkm with heq | hlt
      · have hmy' : y ∈ Icc (k : ℝ) (k + 1) := heq ▸ hmy
        exact hseg k hkx hmy' hxy
      · have h1 : logLinearSurvival s y ≤ s m := by
          rw [← logLinearSurvival_nat hs0 m]
          exact hseg m ⟨le_rfl, by linarith⟩ hmy (Nat.floor_le hy0.le)
        have h2 : s m ≤ s (k + 1) := hs_anti hlt
        have h3 : s (k + 1) ≤ logLinearSurvival s x := by
          have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
          rw [← logLinearSurvival_nat hs0 (k + 1), hk1]
          exact hseg k hkx ⟨by linarith, le_rfl⟩ (Nat.lt_floor_add_one x).le
        exact (h1.trans h2).trans h3

private lemma logLinearSurvival_pos {s : ℕ → ℝ} (hs_pos : ∀ n, 0 < s n) (x : ℝ) :
    0 < logLinearSurvival s x := by
  dsimp only [logLinearSurvival]
  split_ifs with hx
  · exact one_pos
  · exact mul_pos (hs_pos _) (rpow_pos_of_pos (div_pos (hs_pos _) (hs_pos _)) _)

private lemma logLinearSurvival_le_one {s : ℕ → ℝ} (hs0 : s 0 = 1)
    (hs_anti : Antitone s) (hs_pos : ∀ n, 0 < s n) (x : ℝ) :
    logLinearSurvival s x ≤ 1 := by
  rcases le_or_gt x 0 with hx | hx
  · simp [logLinearSurvival, hx]
  · have h0 : logLinearSurvival s 0 = 1 := by
      rw [← Nat.cast_zero, logLinearSurvival_nat hs0 0, hs0]
    exact h0 ▸ antitone_logLinearSurvival hs0 hs_anti hs_pos hx.le

private lemma tendsto_logLinearSurvival_atTop {s : ℕ → ℝ} (hs0 : s 0 = 1)
    (hs_anti : Antitone s) (hs_pos : ∀ n, 0 < s n)
    (hs_lim : Tendsto s atTop (𝓝 0)) :
    Tendsto (logLinearSurvival s) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hs_lim.eventually (Iio_mem_nhds hε))
  filter_upwards [eventually_ge_atTop (N : ℝ)] with x hx
  rw [Real.dist_eq, sub_zero, abs_of_pos (logLinearSurvival_pos hs_pos x)]
  calc
    logLinearSurvival s x ≤ logLinearSurvival s (N : ℝ) :=
      antitone_logLinearSurvival hs0 hs_anti hs_pos hx
    _ = s N := logLinearSurvival_nat hs0 N
    _ < ε := hN N le_rfl

private noncomputable def logLinearStieltjes {s : ℕ → ℝ} (hs0 : s 0 = 1)
    (hs_anti : Antitone s) (hs_pos : ∀ n, 0 < s n) : StieltjesFunction ℝ where
  toFun x := 1 - logLinearSurvival s x
  mono' _ _ hxy := sub_le_sub_left (antitone_logLinearSurvival hs0 hs_anti hs_pos hxy) 1
  right_continuous' _ :=
    (continuous_const.sub (continuous_logLinearSurvival hs0 hs_pos)).continuousWithinAt

private lemma log_logLinearSurvival_sub_eq {s : ℕ → ℝ} (hs0 : s 0 = 1)
    (hs_pos : ∀ n, 0 < s n) {t t' : ℝ} (ht : 0 ≤ t) (htt' : t ≤ t') :
    let c : ℕ → ℝ := fun j ↦ Real.log (s (j + 1) / s j)
    Real.log (logLinearSurvival s t') - Real.log (logLinearSurvival s t) =
      (t' - (⌊t'⌋₊ : ℝ)) * c ⌊t'⌋₊ - (t - (⌊t⌋₊ : ℝ)) * c ⌊t⌋₊ +
        ∑ j ∈ Finset.Ico ⌊t⌋₊ ⌊t'⌋₊, c j := by
  intro c
  have hval : ∀ u : ℝ, 0 ≤ u →
      Real.log (logLinearSurvival s u) =
        Real.log (s ⌊u⌋₊) + (u - (⌊u⌋₊ : ℝ)) * c ⌊u⌋₊ := fun u hu ↦ by
    rcases eq_or_lt_of_le hu with rfl | hupos
    · simp [logLinearSurvival, hs0]
    · simp only [logLinearSurvival, not_le.mpr hupos, ↓reduceIte]
      rw [Real.log_mul (hs_pos _).ne' (rpow_pos_of_pos (div_pos (hs_pos _) (hs_pos _)) _).ne',
        Real.log_rpow (div_pos (hs_pos _) (hs_pos _))]
  rw [hval t' (ht.trans htt'), hval t ht]
  have hfl : ⌊t⌋₊ ≤ ⌊t'⌋₊ := Nat.floor_mono htt'
  have hsum : ∑ j ∈ Finset.Ico ⌊t⌋₊ ⌊t'⌋₊, c j = Real.log (s ⌊t'⌋₊) - Real.log (s ⌊t⌋₊) := by
    have hceq : ∀ j : ℕ, c j = Real.log (s (j + 1)) - Real.log (s j) := fun j ↦
      Real.log_div (hs_pos _).ne' (hs_pos _).ne'
    simp_rw [hceq]
    refine Nat.le_induction (by simp) (fun b hb ih ↦ ?_) _ hfl
    rw [Finset.sum_Ico_succ_top hb, ih]
    ring
  rw [hsum]
  ring

private lemma hasDeHaanAuxiliaryTail_logLinear {s : ℕ → ℝ} (hs0 : s 0 = 1)
    (hs_anti : Antitone s) (hs_pos : ∀ n, 0 < s n) (hs_lim : Tendsto s atTop (𝓝 0))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hs_rat : Tendsto (fun n ↦ s (n + 1) / s n) atTop (𝓝 r)) :
    let ν := (logLinearStieltjes hs0 hs_anti hs_pos).measure
    IsProbabilityMeasure ν ∧ NullSingletonClass ν ∧ ν (Iio 0) = 0 ∧
      rightEndpoint ν = ⊤ ∧ (∀ x : ℝ, survivalFun ν x = logLinearSurvival s x) ∧
      HasDeHaanAuxiliaryTail ν (fun _ ↦ (-Real.log r)⁻¹) ∧
      InMaxDomainOfAttraction ν stdGumbelMeasure := by
  let f := logLinearStieltjes hs0 hs_anti hs_pos
  let ν := f.measure
  have hf0 : Tendsto f atBot (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_le_atBot (0 : ℝ) |>.mono fun x hx ↦ by
      simp [f, logLinearStieltjes, logLinearSurvival, hx])
  have hf1 : Tendsto f atTop (𝓝 1) := by
    simpa [f, logLinearStieltjes] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_logLinearSurvival_atTop hs0 hs_anti hs_pos hs_lim)
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [f.measure_univ hf0 hf1, sub_zero, ENNReal.ofReal_one]⟩
  have hcont_f : Continuous f := continuous_const.sub (continuous_logLinearSurvival hs0 hs_pos)
  have hν_noAtoms : NullSingletonClass ν := ⟨fun x ↦ by
    rw [f.measure_singleton x, (hcont_f.continuousAt (x := x)).continuousWithinAt.leftLim_eq,
      sub_self, ENNReal.ofReal_zero]⟩
  have hν_Iio : ν (Iio 0) = 0 := by
    rw [f.measure_Iio hf0 0, (hcont_f.continuousAt (x := 0)).continuousWithinAt.leftLim_eq]
    simp [f, logLinearStieltjes, logLinearSurvival]
  have hcdf_eq : cdf ν = f := cdf_measure_stieltjesFunction f hf0 hf1
  have hsurv_eq (x : ℝ) : survivalFun ν x = logLinearSurvival s x := by
    rw [survivalFun_def, hcdf_eq]; change 1 - (1 - logLinearSurvival s x) = _; ring
  have htop : rightEndpoint ν = ⊤ := (rightEndpoint_eq_top_iff _).mpr fun x ↦ by
    rw [← survivalFun_pos_iff_cdf_lt_one, hsurv_eq]
    exact logLinearSurvival_pos hs_pos x
  have hlogr_neg : Real.log r < 0 := Real.log_neg hr.1 hr.2
  have hh_pos : 0 < (-Real.log r)⁻¹ := inv_pos.mpr (neg_pos.mpr hlogr_neg)
  have hc_lim : Tendsto (fun j : ℕ ↦ Real.log (s (j + 1) / s j)) atTop (𝓝 (Real.log r)) :=
    (Real.continuousAt_log hr.1.ne').tendsto.comp hs_rat
  have hdehaan : HasDeHaanAuxiliaryTail ν (fun _ ↦ (-Real.log r)⁻¹) := by
    rw [hasDeHaanAuxiliaryTail_atTop_iff htop]
    refine ⟨Eventually.of_forall fun _ ↦ hh_pos, fun y ↦ ?_⟩
    set h : ℝ := (-Real.log r)⁻¹
    set Δ : ℝ := y * h
    have hΔr : Δ * Real.log r = -y := by
      dsimp only [Δ, h]; field_simp [hlogr_neg.ne]
    suffices hlog_lim :
        Tendsto (fun t ↦ Real.log (survivalFun ν (t + Δ)) - Real.log (survivalFun ν t))
          atTop (𝓝 (-y)) by
      have hexp := (Real.continuous_exp.tendsto (-y)).comp hlog_lim
      refine hexp.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t _ ↦ ?_)
      have ht_pos : 0 < survivalFun ν t := survivalFun_pos_of_rightEndpoint_eq_top htop t
      have htΔ_pos : 0 < survivalFun ν (t + Δ) :=
        survivalFun_pos_of_rightEndpoint_eq_top htop (t + Δ)
      dsimp only [Function.comp_apply]
      rw [Real.exp_sub, Real.exp_log htΔ_pos, Real.exp_log ht_pos]
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    set δ : ℝ := ε / (2 * (3 + |Δ|))
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hc_lim.eventually (Metric.ball_mem_nhds (Real.log r) hδ_pos))
    filter_upwards [eventually_ge_atTop (max (N : ℝ) ((N : ℝ) - Δ) + 1)] with t ht
    have ht_geN : (N : ℝ) ≤ t := by linarith [le_max_left (N : ℝ) ((N : ℝ) - Δ)]
    have htΔ_geN : (N : ℝ) ≤ t + Δ := by linarith [le_max_right (N : ℝ) ((N : ℝ) - Δ)]
    have hbound : ∀ {a b : ℝ}, (N : ℝ) ≤ a → a ≤ b →
        |Real.log (logLinearSurvival s b) - Real.log (logLinearSurvival s a) -
            (b - a) * Real.log r| ≤ (3 + (b - a)) * δ := fun {a b} ha hab ↦ by
      have ha_nn : 0 ≤ a := (Nat.cast_nonneg N).trans ha
      rw [log_logLinearSurvival_sub_eq hs0 hs_pos ha_nn hab]
      have hna : N ≤ ⌊a⌋₊ := Nat.le_floor ha
      have hnb : N ≤ ⌊b⌋₊ := Nat.le_floor (ha.trans hab)
      have hfl_ab : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
      have hdecomp : b - a = (b - (⌊b⌋₊ : ℝ)) - (a - (⌊a⌋₊ : ℝ)) +
          ∑ _j ∈ Finset.Ico ⌊a⌋₊ ⌊b⌋₊, (1 : ℝ) := by
        simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hfl_ab]
        ring
      set c : ℕ → ℝ := fun j ↦ Real.log (s (j + 1) / s j)
      have hmul_decomp : (b - a) * Real.log r =
          (b - (⌊b⌋₊ : ℝ)) * Real.log r - (a - (⌊a⌋₊ : ℝ)) * Real.log r +
            ∑ _j ∈ Finset.Ico ⌊a⌋₊ ⌊b⌋₊, Real.log r := by
        rw [hdecomp, add_mul, sub_mul, Finset.sum_mul]
        simp only [one_mul]
      have hdiff : (b - (⌊b⌋₊ : ℝ)) * c ⌊b⌋₊ - (a - (⌊a⌋₊ : ℝ)) * c ⌊a⌋₊ +
            ∑ j ∈ Finset.Ico ⌊a⌋₊ ⌊b⌋₊, c j - (b - a) * Real.log r =
          (b - (⌊b⌋₊ : ℝ)) * (c ⌊b⌋₊ - Real.log r) -
            (a - (⌊a⌋₊ : ℝ)) * (c ⌊a⌋₊ - Real.log r) +
            ∑ j ∈ Finset.Ico ⌊a⌋₊ ⌊b⌋₊, (c j - Real.log r) := by
        rw [hmul_decomp, Finset.sum_sub_distrib]
        ring
      rw [hdiff]
      have ha0 : 0 ≤ a - (⌊a⌋₊ : ℝ) := sub_nonneg.mpr (Nat.floor_le ha_nn)
      have ha1 : a - (⌊a⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one a]
      have hb0 : 0 ≤ b - (⌊b⌋₊ : ℝ) := sub_nonneg.mpr (Nat.floor_le (ha_nn.trans hab))
      have hb1 : b - (⌊b⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one b]
      have hca : |c ⌊a⌋₊ - Real.log r| ≤ δ := by
        simpa [Real.dist_eq] using (hN ⌊a⌋₊ hna).le
      have hcb : |c ⌊b⌋₊ - Real.log r| ≤ δ := by
        simpa [Real.dist_eq] using (hN ⌊b⌋₊ hnb).le
      have hcsum : |∑ j ∈ Finset.Ico ⌊a⌋₊ ⌊b⌋₊, (c j - Real.log r)| ≤
          ((⌊b⌋₊ - ⌊a⌋₊ : ℕ) : ℝ) * δ := by
        calc
          |∑ j ∈ Finset.Ico ⌊a⌋₊ ⌊b⌋₊, (c j - Real.log r)|
              ≤ ∑ j ∈ Finset.Ico ⌊a⌋₊ ⌊b⌋₊, |c j - Real.log r| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ Finset.Ico ⌊a⌋₊ ⌊b⌋₊, δ := Finset.sum_le_sum fun j hj ↦
              (hN j (hna.trans (Finset.mem_Ico.mp hj).1)).le
          _ = ((⌊b⌋₊ - ⌊a⌋₊ : ℕ) : ℝ) * δ := by simp
      have hcard_le : ((⌊b⌋₊ - ⌊a⌋₊ : ℕ) : ℝ) ≤ 1 + (b - a) := by
        rw [Nat.cast_sub hfl_ab]
        linarith [Nat.lt_floor_add_one a, Nat.floor_le (ha_nn.trans hab)]
      calc
        |(b - (⌊b⌋₊ : ℝ)) * (c ⌊b⌋₊ - Real.log r) -
            (a - (⌊a⌋₊ : ℝ)) * (c ⌊a⌋₊ - Real.log r) +
            ∑ j ∈ Finset.Ico ⌊a⌋₊ ⌊b⌋₊, (c j - Real.log r)|
            ≤ |(b - (⌊b⌋₊ : ℝ)) * (c ⌊b⌋₊ - Real.log r) -
                (a - (⌊a⌋₊ : ℝ)) * (c ⌊a⌋₊ - Real.log r)| +
              |∑ j ∈ Finset.Ico ⌊a⌋₊ ⌊b⌋₊, (c j - Real.log r)| := abs_add_le _ _
        _ ≤ (|b - (⌊b⌋₊ : ℝ)| * |c ⌊b⌋₊ - Real.log r| +
              |a - (⌊a⌋₊ : ℝ)| * |c ⌊a⌋₊ - Real.log r|) +
              ((⌊b⌋₊ - ⌊a⌋₊ : ℕ) : ℝ) * δ := by
            refine add_le_add ((abs_sub _ _).trans ?_) hcsum
            rw [abs_mul, abs_mul]
        _ ≤ (1 * δ + 1 * δ) + (1 + (b - a)) * δ := by
            refine add_le_add (add_le_add ?_ ?_) (mul_le_mul_of_nonneg_right hcard_le hδ_pos.le)
            · rw [abs_of_nonneg hb0]; exact mul_le_mul hb1 hcb (abs_nonneg _) zero_le_one
            · rw [abs_of_nonneg ha0]; exact mul_le_mul ha1 hca (abs_nonneg _) zero_le_one
        _ = (3 + (b - a)) * δ := by ring
    have hden : 0 < 2 * (3 + |Δ|) := by positivity
    rw [Real.dist_eq, hsurv_eq, hsurv_eq]
    rcases le_or_gt 0 Δ with hΔ | hΔ
    · have hb := @hbound t (t + Δ) ht_geN (le_add_of_nonneg_right hΔ)
      rw [show t + Δ - t = Δ by ring, hΔr] at hb
      refine hb.trans_lt ?_
      dsimp only [δ]
      rw [mul_div_assoc', div_lt_iff₀ hden, abs_of_nonneg hΔ]
      nlinarith [hε]
    · have hb := @hbound (t + Δ) t htΔ_geN (by linarith)
      rw [show t - (t + Δ) = -Δ by ring, neg_mul, hΔr, neg_neg] at hb
      rw [← abs_neg] at hb
      rw [show -(Real.log (logLinearSurvival s t) - Real.log (logLinearSurvival s (t + Δ)) - y) =
          Real.log (logLinearSurvival s (t + Δ)) - Real.log (logLinearSurvival s t) - (-y) by
            ring] at hb
      refine hb.trans_lt ?_
      dsimp only [δ]
      rw [mul_div_assoc', div_lt_iff₀ hden, abs_of_neg hΔ]
      nlinarith [hε]
  have hdoa : InMaxDomainOfAttraction ν stdGumbelMeasure := by
    rw [stdGumbelMeasure_eq_gumbelMeasure]
    exact (inMaxDomainOfAttraction_gumbelMeasure_iff_exists_hasDeHaanAuxiliaryTail ν).mpr
      ⟨_, hdehaan⟩
  exact ⟨hν_prob, hν_noAtoms, hν_Iio, htop, hsurv_eq, hdehaan, hdoa⟩

/-- **Shimura (2012) Corollary 1 (floor discretization)**: if `μ : Measure ℕ` is a probability
measure with `discreteSurvival μ (n + 1) / discreteSurvival μ n → r ∈ (0, 1)`, then there exists
an atomless Borel probability measure `ν` supported on `[0, ∞)` (`ν (Iio 0) = 0`) whose floor
pushforward `ν.map Nat.floor` equals `μ`, which satisfies
`HasDeHaanAuxiliaryTail ν (fun _ ↦ (-log r)⁻¹)`, and which lies in
`InMaxDomainOfAttraction ν stdGumbelMeasure`. -/
theorem exists_noAtoms_map_floor_inMaxDomainOfAttraction_gumbel {μ : Measure ℕ}
    [IsProbabilityMeasure μ] {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hlim : Tendsto (fun n : ℕ ↦ discreteSurvival μ (n + 1) / discreteSurvival μ n) atTop (𝓝 r)) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ NullSingletonClass ν ∧ ν (Iio 0) = 0 ∧
      ν.map Nat.floor = μ ∧ HasDeHaanAuxiliaryTail ν (fun _ ↦ (-Real.log r)⁻¹) ∧
      InMaxDomainOfAttraction ν stdGumbelMeasure := by
  have hs_pos : ∀ n : ℕ, 0 < discreteSurvival μ n :=
    pos_of_antitone_tendsto_succ_div_pos (antitone_discreteSurvival μ)
      (discreteSurvival_nonneg μ) hr.1 hlim
  let s : ℕ → ℝ := fun n ↦ match n with | 0 => 1 | k + 1 => discreteSurvival μ k
  have hs0 : s 0 = 1 := rfl
  have hs_anti : Antitone s := by
    intro a b hab
    cases a with
    | zero =>
      cases b with
      | zero => exact le_rfl
      | succ k => exact discreteSurvival_le_one μ k
    | succ a =>
      cases b with
      | zero => simp at hab
      | succ b => exact antitone_discreteSurvival μ (Nat.succ_le_succ_iff.mp hab)
  have hs_pos' : ∀ n, 0 < s n := by
    intro n
    cases n with
    | zero => exact one_pos
    | succ k => exact hs_pos k
  have hs_lim : Tendsto s atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp ((tendsto_discreteSurvival_atTop_zero μ).congr fun _ ↦ rfl)
  have hs_rat : Tendsto (fun n ↦ s (n + 1) / s n) atTop (𝓝 r) :=
    (tendsto_add_atTop_iff_nat 1).mp (hlim.congr fun _ ↦ rfl)
  obtain ⟨hprob, hnoAtoms, hIio, _, hsurv_eq, hdehaan, hdoa⟩ :=
    hasDeHaanAuxiliaryTail_logLinear hs0 hs_anti hs_pos' hs_lim hr hs_rat
  let ν := (logLinearStieltjes hs0 hs_anti hs_pos').measure
  have hmap_eq : ν.map Nat.floor = μ := by
    let _ := hprob
    refine eq_of_discreteSurvival_eq fun k ↦ ?_
    rw [discreteSurvival_map_floor_eq_survivalFun ν (hnoAtoms.measure_singleton _), hsurv_eq,
      logLinearSurvival_nat hs0 (k + 1)]
  exact ⟨ν, hprob, hnoAtoms, hIio, hmap_eq, hdehaan, hdoa⟩

/-- **Shimura (2012) Corollary 1 (ceiling discretization)**: if `μ : Measure ℕ` is a probability
measure with `μ {0} = 0` and `discreteSurvival μ (n + 1) / discreteSurvival μ n → r ∈ (0, 1)`,
then there exists an atomless Borel probability measure `ν` supported on `[0, ∞)` (`ν (Iio 0) = 0`)
whose ceiling pushforward `ν.map Nat.ceil` equals `μ`, which satisfies
`HasDeHaanAuxiliaryTail ν (fun _ ↦ (-log r)⁻¹)`, and which lies in
`InMaxDomainOfAttraction ν stdGumbelMeasure`. -/
theorem exists_noAtoms_map_ceil_inMaxDomainOfAttraction_gumbel {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (h0 : μ {0} = 0) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hlim : Tendsto (fun n : ℕ ↦ discreteSurvival μ (n + 1) / discreteSurvival μ n) atTop (𝓝 r)) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ NullSingletonClass ν ∧ ν (Iio 0) = 0 ∧
      ν.map Nat.ceil = μ ∧ HasDeHaanAuxiliaryTail ν (fun _ ↦ (-Real.log r)⁻¹) ∧
      InMaxDomainOfAttraction ν stdGumbelMeasure := by
  let s : ℕ → ℝ := discreteSurvival μ
  have hs0 : s 0 = 1 := by
    dsimp only [s]
    rw [discreteSurvival_zero_eq_one_sub_singleton, measureReal_def, h0, ENNReal.toReal_zero,
      sub_zero]
  have hs_anti : Antitone s := antitone_discreteSurvival μ
  have hs_pos : ∀ n, 0 < s n :=
    pos_of_antitone_tendsto_succ_div_pos hs_anti (discreteSurvival_nonneg μ) hr.1 hlim
  have hs_lim : Tendsto s atTop (𝓝 0) := tendsto_discreteSurvival_atTop_zero μ
  obtain ⟨hprob, hnoAtoms, hIio, _, hsurv_eq, hdehaan, hdoa⟩ :=
    hasDeHaanAuxiliaryTail_logLinear hs0 hs_anti hs_pos hs_lim hr hlim
  let ν := (logLinearStieltjes hs0 hs_anti hs_pos).measure
  have hmap_eq : ν.map Nat.ceil = μ := by
    let _ := hprob
    refine eq_of_discreteSurvival_eq fun k ↦ ?_
    rw [discreteSurvival_map_ceil ν k, hsurv_eq, logLinearSurvival_nat hs0 k]
  exact ⟨ν, hprob, hnoAtoms, hIio, hmap_eq, hdehaan, hdoa⟩

end ShimuraDiscretization

/-! ### 3. Anderson (1970) Theorem 2 for Discrete Gumbel-Type Tails -/

section AndersonTheorem

private lemma isBoundedUnder_cdf_pow (μ : Measure ℝ) (b : ℕ → ℝ) (x : ℝ) :
    IsBoundedUnder (· ≤ ·) atTop (fun m : ℕ ↦ cdf μ (b m + x) ^ m) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun m : ℕ ↦ cdf μ (b m + x) ^ m) := by
  refine ⟨⟨1, eventually_atTop.mpr ⟨0, fun m _ ↦ ?_⟩⟩,
    ⟨0, eventually_atTop.mpr ⟨0, fun m _ ↦ ?_⟩⟩⟩
  · exact pow_le_one₀ (cdf_nonneg μ _) (cdf_le_one μ _)
  · exact pow_nonneg (cdf_nonneg μ _) _

private lemma tendsto_liminf_limsup_anderson_bounds_of_succ_div {μ : Measure ℕ}
    [IsProbabilityMeasure μ] {θ : ℝ} (hθ : 0 < θ)
    (hlim : Tendsto (fun n : ℕ ↦ discreteSurvival μ (n + 1) / discreteSurvival μ n)
      atTop (𝓝 (Real.exp (-θ)))) :
    ∃ b : ℕ → ℝ, ∀ x : ℝ,
      Real.exp (-Real.exp (-θ * x)) ≤
        liminf (fun m : ℕ ↦ cdf (μ.map (Nat.cast : ℕ → ℝ)) (b m + x) ^ m) atTop ∧
      limsup (fun m : ℕ ↦ cdf (μ.map (Nat.cast : ℕ → ℝ)) (b m + x) ^ m) atTop ≤
        Real.exp (-Real.exp (-θ * (x + 1))) := by
  have hr : Real.exp (-θ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos hθ)⟩
  obtain ⟨ν, hν_prob, hν_noAtoms, _, hν_map, hdehaan, hdoa⟩ :=
    exists_noAtoms_map_floor_inMaxDomainOfAttraction_gumbel hr hlim
  let _ := hν_prob
  have hlog_eq : (-Real.log (Real.exp (-θ)))⁻¹ = θ⁻¹ := by
    rw [Real.log_exp, neg_neg]
  rw [hlog_eq] at hdehaan
  let b : ℕ → ℝ := fun m ↦ ν.quantile (1 - (m : ℝ)⁻¹)
  have hθinv : 0 < θ⁻¹ := inv_pos.mpr hθ
  obtain ⟨_, hquant⟩ := (inMaxDomainOfAttraction_gumbelMeasure_iff_quantile ν).mp
    (stdGumbelMeasure_eq_gumbelMeasure ▸ hdoa)
  have hscale_lim : ∀ y : ℝ,
      Tendsto (fun m : ℕ ↦ cdf ν (b m + θ⁻¹ * y) ^ m) atTop
        (𝓝 (Real.exp (-Real.exp (-y)))) := fun y ↦ by
    refine ((hquant (fun _ ↦ θ⁻¹) hdehaan).2 y).congr'
      ((eventually_ge_atTop 2).mono fun m hm ↦ ?_)
    simp only [b, hm, hθinv, and_self, ↓reduceIte]
  refine ⟨b, fun x ↦ ?_⟩
  have htop_ν : rightEndpoint ν = ⊤ := (rightEndpoint_eq_top_iff _).mpr fun t ↦ by
    by_contra! hle
    have hcdf1 : cdf ν t = 1 := le_antisymm (cdf_le_one ν t) hle
    have hS0 : survivalFun ν t = 0 := by rw [survivalFun_def, hcdf1, sub_self]
    have hfl : discreteSurvival (ν.map Nat.floor) (⌊max t 0⌋₊ + 1) = 0 := by
      rw [discreteSurvival_map_floor_eq_survivalFun ν (hν_noAtoms.measure_singleton _)]
      have hle' : t ≤ ((⌊max t 0⌋₊ + 1 + 1 : ℕ) : ℝ) := by
        have hlt := Nat.lt_floor_add_one (max t 0)
        push_cast
        linarith [le_max_left t 0]
      exact le_antisymm ((antitone_survivalFun ν hle').trans_eq hS0) (survivalFun_nonneg ν _)
    rw [hν_map] at hfl
    have hpos := pos_of_antitone_tendsto_succ_div_pos (antitone_discreteSurvival μ)
      (discreteSurvival_nonneg μ) hr.1 hlim (⌊max t 0⌋₊ + 1)
    linarith
  have hb_atTop : Tendsto b atTop atTop := by
    have hq := tendsto_quantile_one_sub_inv_rightEndpoint ν
    rw [htop_ν] at hq
    exact EReal.tendsto_coe_nhds_top_iff.mp hq
  have hsand : ∀ᶠ m : ℕ in atTop,
      cdf ν (b m + x) ≤ cdf (μ.map (Nat.cast : ℕ → ℝ)) (b m + x) ∧
      cdf (μ.map (Nat.cast : ℕ → ℝ)) (b m + x) ≤ cdf ν (b m + (x + 1)) := by
    filter_upwards [hb_atTop.eventually (eventually_ge_atTop (-x))] with m hm
    have ht_nn : 0 ≤ b m + x := by linarith
    have hc_eq : cdf (μ.map (Nat.cast : ℕ → ℝ)) (b m + x) =
        1 - discreteSurvival (ν.map Nat.floor) ⌊b m + x⌋₊ := by
      rw [hν_map, Measure.cdf_map_natCast μ ht_nn, discreteSurvival_eq_one_sub_Iic]; ring
    rw [hc_eq, discreteSurvival_map_floor_eq_survivalFun ν (hν_noAtoms.measure_singleton _),
      survivalFun_def, sub_sub_cancel]
    have h1 : b m + x ≤ ((⌊b m + x⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; exact (Nat.lt_floor_add_one (b m + x)).le
    have h2 : ((⌊b m + x⌋₊ + 1 : ℕ) : ℝ) ≤ b m + (x + 1) := by
      push_cast; linarith [Nat.floor_le ht_nn]
    exact ⟨monotone_cdf ν h1, monotone_cdf ν h2⟩
  have hbnd := isBoundedUnder_cdf_pow (μ.map (Nat.cast : ℕ → ℝ)) b x
  have hlo_lim : Tendsto (fun m : ℕ ↦ cdf ν (b m + x) ^ m) atTop
      (𝓝 (Real.exp (-Real.exp (-θ * x)))) := by
    have hlim' := hscale_lim (θ * x)
    rw [show θ⁻¹ * (θ * x) = x by field_simp [hθ.ne']] at hlim'
    simpa only [neg_mul] using hlim'
  have hhi_lim : Tendsto (fun m : ℕ ↦ cdf ν (b m + (x + 1)) ^ m) atTop
      (𝓝 (Real.exp (-Real.exp (-θ * (x + 1))))) := by
    have hlim' := hscale_lim (θ * (x + 1))
    rw [show θ⁻¹ * (θ * (x + 1)) = x + 1 by field_simp [hθ.ne']] at hlim'
    simpa only [neg_mul] using hlim'
  have hlo_le : ∀ᶠ m : ℕ in atTop,
      cdf ν (b m + x) ^ m ≤ cdf (μ.map (Nat.cast : ℕ → ℝ)) (b m + x) ^ m :=
    hsand.mono fun m hm ↦ pow_le_pow_left₀ (cdf_nonneg ν _) hm.1 m
  have hhi_le : ∀ᶠ m : ℕ in atTop,
      cdf (μ.map (Nat.cast : ℕ → ℝ)) (b m + x) ^ m ≤ cdf ν (b m + (x + 1)) ^ m :=
    hsand.mono fun m hm ↦ pow_le_pow_left₀ (cdf_nonneg _ _) hm.2 m
  constructor
  · have h1 := Filter.liminf_le_liminf hlo_le
      (isBoundedUnder_cdf_pow ν b x).2 hbnd.1.isCoboundedUnder_ge
    rwa [hlo_lim.liminf_eq] at h1
  · have h2 := Filter.limsup_le_limsup hhi_le
      hbnd.2.isCoboundedUnder_le (isBoundedUnder_cdf_pow ν b (x + 1)).1
    rwa [hhi_lim.limsup_eq] at h2

private lemma tendsto_atTop_of_anderson_bounds {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {θ : ℝ} {b : ℕ → ℝ}
    (hbounds : ∀ x : ℝ,
      Real.exp (-Real.exp (-θ * x)) ≤
        liminf (fun m : ℕ ↦ cdf (μ.map (Nat.cast : ℕ → ℝ)) (b m + x) ^ m) atTop) :
    Tendsto b atTop atTop := by
  refine tendsto_atTop.mpr fun M ↦ ?_
  have hpos_lim : 0 < Real.exp (-Real.exp (-θ * (-M))) := Real.exp_pos _
  have hlt : 0 < liminf (fun m : ℕ ↦ cdf (μ.map (Nat.cast : ℕ → ℝ)) (b m + (-M)) ^ m) atTop :=
    lt_of_lt_of_le hpos_lim (hbounds (-M))
  have hev : ∀ᶠ m : ℕ in atTop, 0 < cdf (μ.map (Nat.cast : ℕ → ℝ)) (b m + (-M)) ^ m :=
    eventually_lt_of_lt_liminf hlt (isBoundedUnder_cdf_pow _ b (-M)).2
  filter_upwards [hev, eventually_ge_atTop 1] with m hm hm1
  by_contra! hltM
  have hneg : b m + (-M) < 0 := by linarith
  have hcdf0 : cdf (μ.map (Nat.cast : ℕ → ℝ)) (b m + (-M)) = 0 :=
    Measure.cdf_map_natCast_of_neg μ hneg
  rw [hcdf0, zero_pow (Nat.one_le_iff_ne_zero.mp hm1)] at hm
  exact lt_irrefl 0 hm

private lemma discreteSurvival_pos_of_anderson_bounds {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {θ : ℝ} {b : ℕ → ℝ} (hb_atTop : Tendsto b atTop atTop)
    (hupper : ∀ x : ℝ,
      limsup (fun m : ℕ ↦ cdf (μ.map (Nat.cast : ℕ → ℝ)) (b m + x) ^ m) atTop ≤
        Real.exp (-Real.exp (-θ * (x + 1))))
    (k : ℕ) : 0 < discreteSurvival μ k := by
  by_contra! hle
  have hk0 : discreteSurvival μ k = 0 := le_antisymm hle (discreteSurvival_nonneg μ k)
  have hev1 : ∀ᶠ m : ℕ in atTop, cdf (μ.map (Nat.cast : ℕ → ℝ)) (b m + (0 : ℝ)) ^ m = 1 := by
    filter_upwards [hb_atTop.eventually (eventually_ge_atTop (k : ℝ))] with m hm
    have hm0 : 0 ≤ b m + (0 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hfl : k ≤ ⌊b m + (0 : ℝ)⌋₊ := Nat.le_floor (by linarith)
    have hsm : discreteSurvival μ ⌊b m + (0 : ℝ)⌋₊ = 0 :=
      le_antisymm ((antitone_discreteSurvival μ hfl).trans_eq hk0) (discreteSurvival_nonneg μ _)
    have hc1 : cdf (μ.map (Nat.cast : ℕ → ℝ)) (b m + (0 : ℝ)) = 1 := by
      rw [Measure.cdf_map_natCast μ hm0]
      have hd := discreteSurvival_eq_one_sub_Iic μ ⌊b m + (0 : ℝ)⌋₊
      rw [hsm] at hd
      linarith
    rw [hc1, one_pow]
  have hlimsup : limsup (fun m : ℕ ↦ cdf (μ.map (Nat.cast : ℕ → ℝ)) (b m + (0 : ℝ)) ^ m)
      atTop = 1 :=
    (tendsto_const_nhds.congr' (hev1.mono fun _ hm ↦ hm.symm)).limsup_eq
  have hub := hupper 0
  rw [hlimsup] at hub
  have hlt1 : Real.exp (-Real.exp (-θ * (0 + 1))) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Real.exp_pos _))
  linarith

private lemma anderson_mul_bounds_eventually {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {θ : ℝ} {b : ℕ → ℝ} (hb_atTop : Tendsto b atTop atTop)
    (hs_pos : ∀ k : ℕ, 0 < discreteSurvival μ k)
    (hbounds : ∀ x : ℝ,
      Real.exp (-Real.exp (-θ * x)) ≤
        liminf (fun m : ℕ ↦ cdf (μ.map (Nat.cast : ℕ → ℝ)) (b m + x) ^ m) atTop ∧
      limsup (fun m : ℕ ↦ cdf (μ.map (Nat.cast : ℕ → ℝ)) (b m + x) ^ m) atTop ≤
        Real.exp (-Real.exp (-θ * (x + 1))))
    (x : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ m : ℕ in atTop,
      Real.exp (-θ * (x + 1)) * (1 - δ) < (m : ℝ) * discreteSurvival μ ⌊b m + x⌋₊ ∧
        (m : ℝ) * discreteSurvival μ ⌊b m + x⌋₊ < Real.exp (-θ * x) * (1 + δ) := by
  let u : ℕ → ℝ := fun m ↦ discreteSurvival μ ⌊b m + x⌋₊
  have hu_pos (m : ℕ) : 0 < u m := hs_pos _
  have hb_x : Tendsto (fun m ↦ b m + x) atTop atTop := hb_atTop.atTop_add tendsto_const_nhds
  have hfl_atTop : Tendsto (fun m ↦ ⌊b m + x⌋₊) atTop atTop :=
    tendsto_atTop.mpr fun N ↦ (hb_x.eventually (eventually_ge_atTop (N : ℝ))).mono fun m hm ↦
      Nat.le_floor hm
  have hu_lim : Tendsto u atTop (𝓝 0) := (tendsto_discreteSurvival_atTop_zero μ).comp hfl_atTop
  have hcdf_eq : ∀ᶠ m : ℕ in atTop, cdf (μ.map (Nat.cast : ℕ → ℝ)) (b m + x) = 1 - u m := by
    filter_upwards [hb_x.eventually (eventually_ge_atTop (0 : ℝ))] with m hm
    rw [Measure.cdf_map_natCast μ hm]; dsimp only [u]; rw [discreteSurvival_eq_one_sub_Iic]; ring
  have hup_ev : ∀ᶠ m : ℕ in atTop, (m : ℝ) * u m < Real.exp (-θ * x) * (1 + δ) := by
    have hp' : Real.exp (-Real.exp (-θ * x) * (1 + δ)) < Real.exp (-Real.exp (-θ * x)) :=
      Real.exp_lt_exp.mpr (by nlinarith [Real.exp_pos (-θ * x)])
    have hev_lt : ∀ᶠ m : ℕ in atTop,
        Real.exp (-Real.exp (-θ * x) * (1 + δ)) < cdf (μ.map (Nat.cast : ℕ → ℝ)) (b m + x) ^ m :=
      eventually_lt_of_lt_liminf (hp'.trans_le (hbounds x).1) (isBoundedUnder_cdf_pow _ b x).2
    filter_upwards [hcdf_eq, hev_lt, hu_lim.eventually (Iio_mem_nhds one_pos)] with
        m hcm hpow hu1
    rw [hcm] at hpow
    have hle_exp : (1 - u m) ^ m ≤ Real.exp (-((m : ℝ) * u m)) := by
      have h1e : 1 - u m ≤ Real.exp (-u m) := by linarith [Real.add_one_le_exp (-u m)]
      calc (1 - u m) ^ m ≤ (Real.exp (-u m)) ^ m := pow_le_pow_left₀ (sub_nonneg.mpr hu1.le) h1e m
        _ = Real.exp (-((m : ℝ) * u m)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    linarith [Real.exp_lt_exp.mp (hpow.trans_le hle_exp)]
  have hlo_ev : ∀ᶠ m : ℕ in atTop, Real.exp (-θ * (x + 1)) * (1 - δ) < (m : ℝ) * u m := by
    let η : ℝ := 1 - √(1 - δ)
    have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
    have hη_pos : 0 < η := sub_pos.mpr (Real.sqrt_lt' one_pos |>.mpr (by linarith))
    have hη_lt1 : η < 1 := by dsimp [η]; linarith [Real.sqrt_pos.mpr h1δ_pos]
    have h1η_sq : (1 - η) * (1 - η) = 1 - δ := by
      dsimp [η]; rw [show 1 - (1 - √(1 - δ)) = √(1 - δ) by ring]
      exact Real.mul_self_sqrt h1δ_pos.le
    have hq' : Real.exp (-Real.exp (-θ * (x + 1))) <
        Real.exp (-Real.exp (-θ * (x + 1)) * (1 - η)) :=
      Real.exp_lt_exp.mpr (by nlinarith [Real.exp_pos (-θ * (x + 1))])
    have hev_lt : ∀ᶠ m : ℕ in atTop,
        cdf (μ.map (Nat.cast : ℕ → ℝ)) (b m + x) ^ m <
          Real.exp (-Real.exp (-θ * (x + 1)) * (1 - η)) :=
      eventually_lt_of_limsup_lt ((hbounds x).2.trans_lt hq') (isBoundedUnder_cdf_pow _ b x).1
    filter_upwards [hcdf_eq, hev_lt, hu_lim.eventually (Iio_mem_nhds hη_pos)] with m hcm hpow huη
    rw [hcm] at hpow
    have h1u_pos : 0 < 1 - u m := sub_pos.mpr (huη.trans hη_lt1)
    have hinv_le : (1 - u m)⁻¹ ≤ Real.exp (u m / (1 - u m)) := by
      have h1e := Real.add_one_le_exp (u m / (1 - u m))
      rwa [show u m / (1 - u m) + 1 = (1 - u m)⁻¹ by field_simp [h1u_pos.ne']; ring] at h1e
    have hexp_le : Real.exp (-(u m / (1 - u m))) ≤ 1 - u m := by
      rw [Real.exp_neg]
      exact (inv_anti₀ (inv_pos.mpr h1u_pos) hinv_le).trans_eq (inv_inv _)
    have hpow_ge : Real.exp (-((m : ℝ) * u m) / (1 - u m)) ≤ (1 - u m) ^ m := by
      calc Real.exp (-((m : ℝ) * u m) / (1 - u m))
          = Real.exp (-(u m / (1 - u m))) ^ m := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ (1 - u m) ^ m := pow_le_pow_left₀ (Real.exp_pos _).le hexp_le m
    have hexp_lt := Real.exp_lt_exp.mp (hpow_ge.trans_lt hpow)
    have hmul_gt : Real.exp (-θ * (x + 1)) * (1 - η) * (1 - u m) < (m : ℝ) * u m :=
      (lt_div_iff₀ h1u_pos).mp (by
        linarith [show -((m : ℝ) * u m) / (1 - u m) = -(((m : ℝ) * u m) / (1 - u m)) by ring])
    have hprod_ge : 1 - δ ≤ (1 - η) * (1 - u m) := by
      rw [← h1η_sq]; exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hη_lt1.le)
    have hmul_le : Real.exp (-θ * (x + 1)) * (1 - δ) ≤
        Real.exp (-θ * (x + 1)) * (1 - η) * (1 - u m) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod_ge (Real.exp_pos _).le
    exact lt_of_le_of_lt hmul_le hmul_gt
  exact hlo_ev.and hup_ev

private lemma floor_le_of_lt_add_one {a : ℝ} {n : ℕ} (ha : a < (n : ℝ) + 1) : ⌊a⌋₊ ≤ n := by
  rcases le_or_gt a 0 with h0 | h0
  · rw [Nat.floor_of_nonpos h0]; exact Nat.zero_le n
  · exact Nat.lt_succ_iff.mp ((Nat.floor_lt h0.le).mpr (by push_cast; linarith))

private lemma exists_discreteSurvival_mul_tendsto (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hs_pos : ∀ k : ℕ, 0 < discreteSurvival μ k) {C : ℝ} (hC_pos : 0 < C) :
    let mfn : ℕ → ℕ := fun n ↦ ⌊C / discreteSurvival μ n⌋₊
    Tendsto mfn atTop atTop ∧
      Tendsto (fun n ↦ (mfn n : ℝ) * discreteSurvival μ n) atTop (𝓝 C) := by
  intro mfn
  have hs_lim : Tendsto (discreteSurvival μ) atTop (𝓝 0) := tendsto_discreteSurvival_atTop_zero μ
  refine ⟨?_, ?_⟩
  · refine tendsto_atTop.mpr fun K ↦ ?_
    have hinv : Tendsto (fun n ↦ C / discreteSurvival μ n) atTop atTop :=
      tendsto_const_nhds.pos_mul_atTop hC_pos <|
        tendsto_inv_nhdsGT_zero.comp
          (tendsto_nhdsWithin_iff.mpr ⟨hs_lim, Eventually.of_forall hs_pos⟩)
    exact (hinv.eventually (eventually_ge_atTop (K : ℝ))).mono fun n hn ↦ Nat.le_floor hn
  · have hlo : ∀ n, C - discreteSurvival μ n ≤ (mfn n : ℝ) * discreteSurvival μ n := fun n ↦ by
      have h1 := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (C / discreteSurvival μ n)).le
        (hs_pos n).le
      rw [add_mul, one_mul, div_mul_cancel₀ _ (hs_pos n).ne'] at h1; linarith
    have hhi : ∀ n, (mfn n : ℝ) * discreteSurvival μ n ≤ C := fun n ↦ by
      have h1 := mul_le_mul_of_nonneg_right
        (Nat.floor_le (div_pos hC_pos (hs_pos n)).le) (hs_pos n).le
      rwa [div_mul_cancel₀ _ (hs_pos n).ne'] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using tendsto_const_nhds.sub hs_lim) tendsto_const_nhds
      (Eventually.of_forall hlo) (Eventually.of_forall hhi)

private lemma tendsto_discreteSurvival_succ_div_of_anderson_bounds {μ : Measure ℕ}
    [IsProbabilityMeasure μ] {θ : ℝ} (hθ : 0 < θ) {b : ℕ → ℝ}
    (hbounds : ∀ x : ℝ,
      Real.exp (-Real.exp (-θ * x)) ≤
        liminf (fun m : ℕ ↦ cdf (μ.map (Nat.cast : ℕ → ℝ)) (b m + x) ^ m) atTop ∧
      limsup (fun m : ℕ ↦ cdf (μ.map (Nat.cast : ℕ → ℝ)) (b m + x) ^ m) atTop ≤
        Real.exp (-Real.exp (-θ * (x + 1)))) :
    Tendsto (fun n : ℕ ↦ discreteSurvival μ (n + 1) / discreteSurvival μ n)
      atTop (𝓝 (Real.exp (-θ))) := by
  have hb_atTop : Tendsto b atTop atTop :=
    tendsto_atTop_of_anderson_bounds (fun x ↦ (hbounds x).1)
  have hs_pos : ∀ k : ℕ, 0 < discreteSurvival μ k :=
    discreteSurvival_pos_of_anderson_bounds hb_atTop (fun x ↦ (hbounds x).2)
  have hs_anti : Antitone (discreteSurvival μ) := antitone_discreteSurvival μ
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun c hc ↦ ?_⟩
  · have ha_lt : a < Real.exp (-θ) := ha
    obtain ⟨ε, hε, hε14, ha_eps⟩ :
        ∃ ε > (0 : ℝ), ε < 1 / 4 ∧ a < Real.exp (-θ * (1 + 4 * ε)) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ Real.exp (-θ * (1 + 4 * t))) 0 := by fun_prop
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
        (hcont.tendsto.eventually (Ioi_mem_nhds (by simpa using ha_lt)))
      refine ⟨min (r / 2) (1 / 8), lt_min (half_pos hr) (by norm_num),
        (min_le_right _ _).trans_lt (by norm_num), hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hr) (by norm_num))]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
    let C : ℝ := Real.exp (2 * θ * ε)
    have hC_pos : 0 < C := Real.exp_pos _
    have hC_gt1 : 1 < C := Real.one_lt_exp_iff.mpr (by positivity)
    have hratio_gt : C * Real.exp (-θ * (1 + 4 * ε)) < Real.exp (-θ * (ε + 1)) := by
      rw [← Real.exp_add]; exact Real.exp_lt_exp.mpr (by nlinarith [hθ, hε])
    set q : ℝ := C * Real.exp (-θ * (1 + 4 * ε)) / Real.exp (-θ * (ε + 1))
    have hq_lt1 : q < 1 := (div_lt_one (Real.exp_pos _)).mpr hratio_gt
    obtain ⟨δ, hδ, hδ1, hδ_lo, hδ_hi⟩ : ∃ δ > (0 : ℝ), δ < 1 ∧ 1 + δ < C ∧
        q < 1 - δ := by
      let δ₁ : ℝ := (C - 1) / 2
      let δ₂ : ℝ := (1 - q) / 2
      let δ : ℝ := min (1 / 2) (min δ₁ δ₂)
      have hδ₁ : 0 < δ₁ := by dsimp [δ₁]; linarith
      have hδ₂ : 0 < δ₂ := half_pos (sub_pos.mpr hq_lt1)
      refine ⟨δ, lt_min (by norm_num) (lt_min hδ₁ hδ₂), (min_le_left _ _).trans_lt (by norm_num),
        ?_, ?_⟩
      · have hle : δ ≤ (C - 1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
        linarith
      · have hle : δ ≤ (1 - q) / 2 := (min_le_right _ _).trans (min_le_right _ _)
        linarith
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
      ((anderson_mul_bounds_eventually hb_atTop hs_pos hbounds 0 hδ hδ1).and
        (anderson_mul_bounds_eventually hb_atTop hs_pos hbounds ε hδ hδ1))
    let mfn : ℕ → ℕ := fun n ↦ ⌊C / discreteSurvival μ n⌋₊
    obtain ⟨hm_atTop, hm_prod⟩ := exists_discreteSurvival_mul_tendsto μ hs_pos hC_pos
    have hC_hi : C < Real.exp (-θ * (ε + 1)) * (1 - δ) / Real.exp (-θ * (1 + 4 * ε)) := by
      rw [lt_div_iff₀ (Real.exp_pos _)]
      have hq' := (div_lt_iff₀ (Real.exp_pos _)).mp hδ_hi
      linarith
    filter_upwards [hm_atTop.eventually (eventually_ge_atTop M₀),
      hm_prod.eventually (Ioi_mem_nhds hδ_lo),
      hm_prod.eventually (Iio_mem_nhds hC_hi)] with n hmn hprod_lo hprod_hi
    refine ha_eps.trans_le ?_
    by_contra! hlt_rat
    set m : ℕ := mfn n
    obtain ⟨⟨_, hm0_hi⟩, ⟨hmε_lo, _⟩⟩ := hM₀ m hmn
    rcases lt_or_ge (b m) ((n : ℝ) + 1 - ε) with hbm | hbm
    · have hfl : ⌊b m + 0⌋₊ ≤ n := by rw [add_zero]; exact floor_le_of_lt_add_one (by linarith)
      have hmu : (m : ℝ) * discreteSurvival μ n ≤ (m : ℝ) * discreteSurvival μ ⌊b m + 0⌋₊ :=
        mul_le_mul_of_nonneg_left (hs_anti hfl) (Nat.cast_nonneg m)
      have hm0_hi' : (m : ℝ) * discreteSurvival μ ⌊b m + 0⌋₊ < 1 + δ := by
        simpa [Real.exp_zero] using hm0_hi
      linarith
    · have hfl : n + 1 ≤ ⌊b m + ε⌋₊ := Nat.le_floor (by push_cast; linarith)
      have hm_le : (m : ℝ) * discreteSurvival μ ⌊b m + ε⌋₊ ≤
          (m : ℝ) * discreteSurvival μ (n + 1) :=
        mul_le_mul_of_nonneg_left (hs_anti hfl) (Nat.cast_nonneg m)
      have hmpos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
        have h0' : (⌊C / discreteSurvival μ n⌋₊ : ℝ) * discreteSurvival μ n = 0 := by
          change (m : ℝ) * _ = 0; rw [hm0, Nat.cast_zero, zero_mul]
        linarith
      have hlt_prod : (m : ℝ) * discreteSurvival μ (n + 1) <
          Real.exp (-θ * (1 + 4 * ε)) * ((m : ℝ) * discreteSurvival μ n) :=
        (mul_lt_mul_of_pos_left ((div_lt_iff₀ (hs_pos n)).mp hlt_rat)
          (Nat.cast_pos.mpr hmpos)).trans_eq (by ring)
      have hprod_hi' :
          Real.exp (-θ * (1 + 4 * ε)) * ((m : ℝ) * discreteSurvival μ n) <
            Real.exp (-θ * (ε + 1)) * (1 - δ) :=
        ((lt_div_iff₀ (Real.exp_pos _)).mp hprod_hi).trans_eq' (mul_comm _ _)
      linarith
  · have hc_gt : Real.exp (-θ) < c := hc
    obtain ⟨ε, hε, hε14, hε_hc⟩ :
        ∃ ε > (0 : ℝ), ε < 1 / 4 ∧ Real.exp (-θ * (1 - 4 * ε)) < c := by
      have hcont : ContinuousAt (fun t : ℝ ↦ Real.exp (-θ * (1 - 4 * t))) 0 := by fun_prop
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
        (hcont.tendsto.eventually (Iio_mem_nhds (by simpa using hc_gt)))
      refine ⟨min (r / 2) (1 / 8), lt_min (half_pos hr) (by norm_num),
        (min_le_right _ _).trans_lt (by norm_num), hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hr) (by norm_num))]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
    let C : ℝ := Real.exp (-2 * θ * ε)
    have hC_pos : 0 < C := Real.exp_pos _
    have hC_lt : C < Real.exp (-θ * ε) := Real.exp_lt_exp.mpr (by nlinarith [hθ, hε])
    have hratio_gt : Real.exp (-θ * (1 + ε)) < C * Real.exp (-θ * (1 - 4 * ε)) := by
      rw [← Real.exp_add]; exact Real.exp_lt_exp.mpr (by nlinarith [hθ, hε])
    set q₁ : ℝ := C / Real.exp (-θ * ε)
    set q₂ : ℝ := C * Real.exp (-θ * (1 - 4 * ε)) / Real.exp (-θ * (1 + ε))
    have hq₁_lt1 : q₁ < 1 := (div_lt_one (Real.exp_pos _)).mpr hC_lt
    have hq₂_gt1 : 1 < q₂ := (one_lt_div (Real.exp_pos _)).mpr hratio_gt
    obtain ⟨δ, hδ, hδ1, hδ_lo, hδ_hi⟩ : ∃ δ > (0 : ℝ), δ < 1 ∧
        q₁ < 1 - δ ∧ 1 + δ < q₂ := by
      let δ₁ : ℝ := (1 - q₁) / 2
      let δ₂ : ℝ := (q₂ - 1) / 2
      let δ : ℝ := min (1 / 2) (min δ₁ δ₂)
      have hδ₁ : 0 < δ₁ := half_pos (sub_pos.mpr hq₁_lt1)
      have hδ₂ : 0 < δ₂ := half_pos (sub_pos.mpr hq₂_gt1)
      refine ⟨δ, lt_min (by norm_num) (lt_min hδ₁ hδ₂), (min_le_left _ _).trans_lt (by norm_num),
        ?_, ?_⟩
      · have hle : δ ≤ (1 - q₁) / 2 := (min_le_right _ _).trans (min_le_left _ _)
        linarith
      · have hle : δ ≤ (q₂ - 1) / 2 := (min_le_right _ _).trans (min_le_right _ _)
        linarith
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
      ((anderson_mul_bounds_eventually hb_atTop hs_pos hbounds (1 + ε) hδ hδ1).and
        (anderson_mul_bounds_eventually hb_atTop hs_pos hbounds (ε - 1) hδ hδ1))
    let mfn : ℕ → ℕ := fun n ↦ ⌊C / discreteSurvival μ n⌋₊
    obtain ⟨hm_atTop, hm_prod⟩ := exists_discreteSurvival_mul_tendsto μ hs_pos hC_pos
    have hC_lo : Real.exp (-θ * (1 + ε)) * (1 + δ) / Real.exp (-θ * (1 - 4 * ε)) < C := by
      rw [div_lt_iff₀ (Real.exp_pos _)]
      have hq2' := (lt_div_iff₀ (Real.exp_pos _)).mp hδ_hi
      linarith
    have hδ_lo' : C < Real.exp (-θ * ε) * (1 - δ) :=
      (div_lt_iff₀ (Real.exp_pos _)).mp hδ_lo |>.trans_eq (mul_comm _ _)
    filter_upwards [hm_atTop.eventually (eventually_ge_atTop M₀),
      hm_prod.eventually (Iio_mem_nhds hδ_lo'),
      hm_prod.eventually (Ioi_mem_nhds hC_lo)] with n hmn hprod_hi hprod_lo
    refine lt_of_le_of_lt ?_ hε_hc
    by_contra! hgt_rat
    set m : ℕ := mfn n
    obtain ⟨⟨_, hm1_hi⟩, ⟨hm2_lo, _⟩⟩ := hM₀ m hmn
    rcases lt_or_ge (b m) ((n : ℝ) + 1 - ε) with hbm | hbm
    · have hfl : ⌊b m + (1 + ε)⌋₊ ≤ n + 1 := floor_le_of_lt_add_one (by push_cast; linarith)
      have hm_le : (m : ℝ) * discreteSurvival μ (n + 1) ≤
          (m : ℝ) * discreteSurvival μ ⌊b m + (1 + ε)⌋₊ :=
        mul_le_mul_of_nonneg_left (hs_anti hfl) (Nat.cast_nonneg m)
      have hmpos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
        have h0' : (⌊C / discreteSurvival μ n⌋₊ : ℝ) * discreteSurvival μ n = 0 := by
          change (m : ℝ) * _ = 0; rw [hm0, Nat.cast_zero, zero_mul]
        have hpos_rhs : (0 : ℝ) < Real.exp (-θ * (1 + ε)) * (1 + δ) /
            Real.exp (-θ * (1 - 4 * ε)) := by positivity
        linarith
      have hgt_prod : Real.exp (-θ * (1 - 4 * ε)) * ((m : ℝ) * discreteSurvival μ n) <
          (m : ℝ) * discreteSurvival μ (n + 1) :=
        (mul_lt_mul_of_pos_left ((lt_div_iff₀ (hs_pos n)).mp hgt_rat)
          (Nat.cast_pos.mpr hmpos)).trans_eq' (by ring)
      have hprod_lo' : Real.exp (-θ * (1 + ε)) * (1 + δ) <
          Real.exp (-θ * (1 - 4 * ε)) * ((m : ℝ) * discreteSurvival μ n) :=
        ((div_lt_iff₀ (Real.exp_pos _)).mp hprod_lo).trans_eq (mul_comm _ _)
      linarith
    · have hfl : n ≤ ⌊b m + (ε - 1)⌋₊ := Nat.le_floor (by linarith)
      have hm_le : (m : ℝ) * discreteSurvival μ ⌊b m + (ε - 1)⌋₊ ≤
          (m : ℝ) * discreteSurvival μ n :=
        mul_le_mul_of_nonneg_left (hs_anti hfl) (Nat.cast_nonneg m)
      have hm2_lo' :
          Real.exp (-θ * ε) * (1 - δ) < (m : ℝ) * discreteSurvival μ ⌊b m + (ε - 1)⌋₊ := by
        simpa [show ε - 1 + 1 = ε by ring] using hm2_lo
      linarith

/-- **Anderson (1970) Theorem 2**: for a Borel probability measure `μ` on `ℕ` and `θ > 0`,
`discreteSurvival μ (n + 1) / discreteSurvival μ n → exp (-θ)` as `n → ∞` if and only if there
exists a centering sequence `b : ℕ → ℝ` satisfying the two-sided Gumbel `liminf`/`limsup` bounds
for `cdf (μ.map Nat.cast) (b m + x) ^ m` at every `x : ℝ`. -/
theorem tendsto_discreteSurvival_succ_div_iff {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun n : ℕ ↦ discreteSurvival μ (n + 1) / discreteSurvival μ n)
      atTop (𝓝 (Real.exp (-θ))) ↔
      ∃ b : ℕ → ℝ, ∀ x : ℝ,
        Real.exp (-Real.exp (-θ * x)) ≤
          liminf (fun m : ℕ ↦ cdf (μ.map (Nat.cast : ℕ → ℝ)) (b m + x) ^ m) atTop ∧
        limsup (fun m : ℕ ↦ cdf (μ.map (Nat.cast : ℕ → ℝ)) (b m + x) ^ m) atTop ≤
          Real.exp (-Real.exp (-θ * (x + 1))) :=
  ⟨tendsto_liminf_limsup_anderson_bounds_of_succ_div hθ, fun ⟨_, hb⟩ ↦
    tendsto_discreteSurvival_succ_div_of_anderson_bounds hθ hb⟩

end AndersonTheorem

/-! ### 4. Oscillating-Ratio Obstructions and Gumbel Discretization Witnesses -/

section OscillationObstruction

private lemma rightEndpoint_eq_top_of_survivalFun_subseq_pos {ν : Measure ℝ}
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (h1 : Tendsto (fun k : ℕ ↦ survivalFun ν ((φ k + 1 : ℕ) : ℝ) / survivalFun ν (φ k : ℝ))
      atTop (𝓝 r₁)) :
    rightEndpoint ν = ⊤ := by
  refine (rightEndpoint_eq_top_iff ν).mpr fun x ↦ ?_
  rw [← survivalFun_pos_iff_cdf_lt_one]
  obtain ⟨k, hk_x, hk_pos⟩ :=
    ((hφ.eventually (eventually_ge_atTop ⌈max x 0⌉₊)).and (h1.eventually (Ioi_mem_nhds hr₁))).exists
  have hS_ne : survivalFun ν (φ k : ℝ) ≠ 0 := fun h0 ↦ by
    have hgt : 0 < survivalFun ν ((φ k + 1 : ℕ) : ℝ) / survivalFun ν (φ k : ℝ) := hk_pos
    rw [h0, div_zero] at hgt; exact lt_irrefl 0 hgt
  have hS_pos : 0 < survivalFun ν (φ k : ℝ) :=
    lt_of_le_of_ne (survivalFun_nonneg ν _) hS_ne.symm
  have hx_le : x ≤ (φ k : ℝ) :=
    (le_max_left x 0).trans ((Nat.le_ceil (max x 0)).trans (by exact_mod_cast hk_x))
  exact hS_pos.trans_le (antitone_survivalFun ν hx_le)

private lemma tendsto_auxScale_nat_subseq_of_survivalFun_ratio {ν : Measure ℝ}
    (htop : rightEndpoint ν = ⊤) {h : ℝ → ℝ}
    (hh : HasDeHaanAuxiliaryTail ν h) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hlim : Tendsto (fun k : ℕ ↦ survivalFun ν ((φ k + 1 : ℕ) : ℝ) / survivalFun ν (φ k : ℝ))
      atTop (𝓝 r)) :
    Tendsto (fun k : ℕ ↦ h (φ k : ℝ)) atTop (𝓝 ((-Real.log r)⁻¹)) := by
  obtain ⟨hh_pos, haux⟩ := (hasDeHaanAuxiliaryTail_atTop_iff htop).mp hh
  have hh_phi : ∀ᶠ k : ℕ in atTop, 0 < h (φ k : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hφ).eventually hh_pos
  set c : ℝ := (-Real.log r)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (neg_pos.mpr (Real.log_neg hr.1 hr.2))
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  set ε' : ℝ := min ε (c / 2)
  have hcm : 0 < c - ε' := by linarith [min_le_right ε (c / 2)]
  have hcp : 0 < c + ε' := by linarith [lt_min hε (half_pos hc_pos)]
  set yHi : ℝ := (c - ε')⁻¹
  set yLo : ℝ := (c + ε')⁻¹
  have hyHi_gt : -Real.log r < yHi := by
    rw [show -Real.log r = c⁻¹ by simp [c]]
    exact inv_strictAnti₀ hcm (by linarith [lt_min hε (half_pos hc_pos)] : c - ε' < c)
  have hyLo_lt : yLo < -Real.log r := by
    rw [show -Real.log r = c⁻¹ by simp [c]]
    exact inv_strictAnti₀ hc_pos (by linarith [lt_min hε (half_pos hc_pos)] : c < c + ε')
  have hexp_hi : Real.exp (-yHi) < r := by
    rw [← Real.exp_log hr.1]; exact Real.exp_lt_exp.mpr (by linarith)
  have hexp_lo : r < Real.exp (-yLo) := by
    rw [← Real.exp_log hr.1]; exact Real.exp_lt_exp.mpr (by linarith)
  have hS_hi := ((haux yHi).comp (tendsto_natCast_atTop_atTop.comp hφ)).eventually
    (Iio_mem_nhds (by linarith : Real.exp (-yHi) < (Real.exp (-yHi) + r) / 2))
  have hS_lo := ((haux yLo).comp (tendsto_natCast_atTop_atTop.comp hφ)).eventually
    (Ioi_mem_nhds (by linarith : (r + Real.exp (-yLo)) / 2 < Real.exp (-yLo)))
  have hR_hi := hlim.eventually (Ioi_mem_nhds (by linarith : (Real.exp (-yHi) + r) / 2 < r))
  have hR_lo := hlim.eventually (Iio_mem_nhds (by linarith : r < (r + Real.exp (-yLo)) / 2))
  filter_upwards [hh_phi, hS_hi, hS_lo, hR_hi, hR_lo] with k _ hshi hslo hrhi hrlo
  have hSk_pos : 0 < survivalFun ν (φ k : ℝ) :=
    survivalFun_pos_of_rightEndpoint_eq_top htop (φ k : ℝ)
  have h1 : 1 < yHi * h (φ k : ℝ) := by
    by_contra! hle
    have hS_ant := div_le_div_of_nonneg_right
      (antitone_survivalFun ν (by push_cast; linarith :
        (φ k : ℝ) + yHi * h (φ k : ℝ) ≤ ((φ k + 1 : ℕ) : ℝ))) hSk_pos.le
    dsimp only [Function.comp_apply] at hshi; linarith
  have h2 : yLo * h (φ k : ℝ) < 1 := by
    by_contra! hle
    have hS_ant := div_le_div_of_nonneg_right
      (antitone_survivalFun ν (by push_cast; linarith :
        ((φ k + 1 : ℕ) : ℝ) ≤ (φ k : ℝ) + yLo * h (φ k : ℝ))) hSk_pos.le
    dsimp only [Function.comp_apply] at hslo; linarith
  have hlow : c - ε' < h (φ k : ℝ) := by
    have := mul_lt_mul_of_pos_left h1 hcm
    dsimp only [yHi] at this; rwa [← mul_assoc, mul_inv_cancel₀ hcm.ne', one_mul, mul_one] at this
  have hupp : h (φ k : ℝ) < c + ε' := by
    have := mul_lt_mul_of_pos_left h2 hcp
    dsimp only [yLo] at this; rwa [← mul_assoc, mul_inv_cancel₀ hcp.ne', one_mul, mul_one] at this
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [min_le_left ε (c / 2)], by linarith [min_le_left ε (c / 2)]⟩

/-- **Oscillating-ratio obstruction for `survivalFun` under `stdGumbelMeasure`**: if `ν` is in
`InMaxDomainOfAttraction ν stdGumbelMeasure` and along a diverging sequence `φ : ℕ → ℕ` both
`survivalFun ν (φ k + 1) / survivalFun ν (φ k) → r₁` and
`survivalFun ν (φ k + 2) / survivalFun ν (φ k + 1) → r₂` with `r₁, r₂ ∈ (0, 1)`, then `r₁ = r₂`. -/
theorem eq_of_tendsto_survivalFun_natCast_subseq_gumbel {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hdoa : InMaxDomainOfAttraction ν stdGumbelMeasure)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Ioo (0 : ℝ) 1) (hr₂ : r₂ ∈ Ioo (0 : ℝ) 1)
    (h1 : Tendsto (fun k : ℕ ↦ survivalFun ν ((φ k + 1 : ℕ) : ℝ) / survivalFun ν (φ k : ℝ))
      atTop (𝓝 r₁))
    (h2 : Tendsto
      (fun k : ℕ ↦ survivalFun ν ((φ k + 2 : ℕ) : ℝ) / survivalFun ν ((φ k + 1 : ℕ) : ℝ))
      atTop (𝓝 r₂)) :
    r₁ = r₂ := by
  have htop : rightEndpoint ν = ⊤ := rightEndpoint_eq_top_of_survivalFun_subseq_pos hφ hr₁.1 h1
  obtain ⟨h, hh⟩ :=
    (inMaxDomainOfAttraction_gumbelMeasure_iff_exists_hasDeHaanAuxiliaryTail ν).mp
      (stdGumbelMeasure_eq_gumbelMeasure ▸ hdoa)
  have hh_lim1 : Tendsto (fun k : ℕ ↦ h (φ k : ℝ)) atTop (𝓝 ((-Real.log r₁)⁻¹)) :=
    tendsto_auxScale_nat_subseq_of_survivalFun_ratio htop hh hφ hr₁ h1
  have hφ1 : Tendsto (fun k : ℕ ↦ φ k + 1) atTop atTop :=
    tendsto_atTop.mpr fun N ↦ (hφ.eventually (eventually_ge_atTop N)).mono fun k hk ↦ by omega
  have hh_lim2 : Tendsto (fun k : ℕ ↦ h ((φ k + 1 : ℕ) : ℝ)) atTop (𝓝 ((-Real.log r₂)⁻¹)) :=
    tendsto_auxScale_nat_subseq_of_survivalFun_ratio htop hh hφ1 hr₂ h2
  set c₁ : ℝ := (-Real.log r₁)⁻¹
  have hc₁_pos : 0 < c₁ := inv_pos.mpr (neg_pos.mpr (Real.log_neg hr₁.1 hr₁.2))
  have hx_lim : Tendsto (fun k : ℕ ↦ (h (φ k : ℝ))⁻¹) atTop (𝓝 c₁⁻¹) :=
    hh_lim1.inv₀ hc₁_pos.ne'
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_scale_shift_div_one htop hh (by positivity : (0 : ℝ) ≤ 2 * c₁⁻¹))
  have hh_atTop : ∀ᶠ t : ℝ in atTop, 0 < h t :=
    ((hasDeHaanAuxiliaryTail_atTop_iff htop).mp hh).1
  have h0_lt : -(2 * c₁⁻¹) < c₁⁻¹ := by linarith [inv_pos.mpr hc₁_pos]
  have h_lt2 : c₁⁻¹ < 2 * c₁⁻¹ := by linarith [inv_pos.mpr hc₁_pos]
  have hratio_one : Tendsto (fun k : ℕ ↦ h ((φ k + 1 : ℕ) : ℝ) / h (φ k : ℝ)) atTop (𝓝 1) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hφ).eventually (hunif ε hε),
      (tendsto_natCast_atTop_atTop.comp hφ).eventually hh_atTop,
      hx_lim.eventually (Ioo_mem_nhds h0_lt h_lt2)] with k hk_u hk_pos hk_x
    dsimp only [Function.comp_apply] at hk_u hk_pos
    have hk_mem : (h (φ k : ℝ))⁻¹ ∈ Icc (-(2 * c₁⁻¹)) (2 * c₁⁻¹) := ⟨hk_x.1.le, hk_x.2.le⟩
    have harg : (φ k : ℝ) + (h (φ k : ℝ))⁻¹ * h (φ k : ℝ) = ((φ k + 1 : ℕ) : ℝ) := by
      push_cast; rw [inv_mul_cancel₀ hk_pos.ne']
    have hdist := hk_u _ hk_mem
    rw [harg] at hdist
    exact dist_comm (1 : ℝ) _ ▸ hdist
  have hh_lim2' : Tendsto (fun k : ℕ ↦ h ((φ k + 1 : ℕ) : ℝ)) atTop (𝓝 c₁) := by
    have hmul := hratio_one.mul hh_lim1
    rw [one_mul] at hmul
    refine hmul.congr' (((tendsto_natCast_atTop_atTop.comp hφ).eventually hh_atTop).mono
      fun k hk ↦ div_mul_cancel₀ _ hk.ne')
  have heq_inv : c₁ = (-Real.log r₂)⁻¹ := tendsto_nhds_unique hh_lim2' hh_lim2
  have heq_log : Real.log r₁ = Real.log r₂ := by
    have := congrArg Inv.inv heq_inv; simp only [c₁, inv_inv] at this; linarith
  exact Real.log_injOn_pos hr₁.1 hr₂.1 heq_log

/-- **Oscillating-ratio obstruction for floor Gumbel discretizations**: for any real probability
measure `ν` (even with atoms) in `InMaxDomainOfAttraction ν stdGumbelMeasure` whose floor
pushforward `ν.map Nat.floor = μ` satisfies `discreteSurvival μ (φ k + 1) / discreteSurvival μ (φ k)
→ r₁` and `discreteSurvival μ (φ k + 2) / discreteSurvival μ (φ k + 1) → r₂` with `r₁, r₂ ∈ (0, 1)`
along a diverging `φ : ℕ → ℕ`, necessarily `r₁ = r₂`. -/
theorem eq_of_tendsto_discreteSurvival_subseq_map_floor_gumbel {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hdoa : InMaxDomainOfAttraction ν stdGumbelMeasure)
    {μ : Measure ℕ} (hmap : ν.map Nat.floor = μ)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Ioo (0 : ℝ) 1) (hr₂ : r₂ ∈ Ioo (0 : ℝ) 1)
    (h1 : Tendsto (fun k : ℕ ↦ discreteSurvival μ (φ k + 1) / discreteSurvival μ (φ k))
      atTop (𝓝 r₁))
    (h2 : Tendsto (fun k : ℕ ↦ discreteSurvival μ (φ k + 2) / discreteSurvival μ (φ k + 1))
      atTop (𝓝 r₂)) :
    r₁ = r₂ := by
  have htop : rightEndpoint ν = ⊤ := by
    refine (rightEndpoint_eq_top_iff ν).mpr fun x ↦ ?_
    rw [← survivalFun_pos_iff_cdf_lt_one]
    obtain ⟨k, hk_x, hk_pos⟩ := ((hφ.eventually (eventually_ge_atTop ⌈max x 0⌉₊)).and
      (h1.eventually (Ioi_mem_nhds hr₁.1))).exists
    have hd_ne : discreteSurvival μ (φ k) ≠ 0 := fun h0 ↦ by
      have hgt : 0 < discreteSurvival μ (φ k + 1) / discreteSurvival μ (φ k) := hk_pos
      rw [h0, div_zero] at hgt; exact lt_irrefl 0 hgt
    have hd_pos : 0 < discreteSurvival μ (φ k) :=
      lt_of_le_of_ne (discreteSurvival_nonneg μ _) hd_ne.symm
    rw [← hmap, discreteSurvival_map_floor] at hd_pos
    have hx_lt : x < ((φ k + 1 : ℕ) : ℝ) := by
      have h1' : x ≤ max x 0 := le_max_left x 0
      have h2' : max x 0 ≤ (⌈max x 0⌉₊ : ℝ) := Nat.le_ceil _
      have h3' : (⌈max x 0⌉₊ : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hk_x
      push_cast; linarith
    exact hd_pos.trans_le (by
      rw [survivalFun_eq_measureReal_Ioi]; exact measureReal_mono (Ici_subset_Ioi.mpr hx_lt))
  have hOB : IsOBrienRegular (cdf ν) := by
    obtain ⟨a, b, hdoa_ab⟩ := inMaxDomainOfAttraction_iff.mp hdoa
    obtain ⟨_, _, _, hlim⟩ := inMaxDomainOfAttractionAlong_iff.mp hdoa_ab
    have hpow := hlim 0 continuous_cdf_stdGumbelMeasure.continuousAt
    rw [cdf_stdGumbelMeasure, neg_zero, Real.exp_zero] at hpow
    have hmem : Real.exp (-1) ∈ Ioo (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩
    exact (isOBrienRegular_iff_exists_tendsto_pow (isCdf_cdf ν)).mpr
      ⟨Real.exp (-1), hmem, fun n ↦ b n + a n * 0, hpow⟩
  have hleft_lim : Tendsto (fun x ↦ (1 - cdfLeftLim (cdf ν) x) / (1 - cdf ν x)) atTop (𝓝 1) := by
    have hflt := (isOBrienRegular_iff.mp hOB).2.2
    rw [cdfRightEndpointLeftFilter_of_eq_top (by rw [cdfRightEndpoint_cdf, htop])] at hflt
    exact hflt
  let q : ℕ → ℝ := fun n ↦ discreteSurvival μ n / survivalFun ν ((n + 1 : ℕ) : ℝ)
  have hq_lim : Tendsto q atTop (𝓝 1) := by
    have hsucc : Tendsto (fun n : ℕ ↦ n + 1) atTop atTop :=
      tendsto_atTop.mpr fun N ↦ eventually_atTop.mpr ⟨N, fun n hn ↦ by omega⟩
    refine (hleft_lim.comp (tendsto_natCast_atTop_atTop.comp hsucc)).congr fun n ↦ ?_
    dsimp only [Function.comp_apply, q]
    have hd_eq : discreteSurvival μ n = 1 - cdfLeftLim (cdf ν) ((n + 1 : ℕ) : ℝ) := by
      rw [← hmap, discreteSurvival_map_floor, cdfLeftLim_cdf, ← compl_Iio,
        probReal_compl_eq_one_sub measurableSet_Iio]
    rw [hd_eq, survivalFun_def]
  have hφ1 : Tendsto (fun k : ℕ ↦ φ k + 1) atTop atTop :=
    tendsto_atTop.mpr fun N ↦ (hφ.eventually (eventually_ge_atTop N)).mono fun k hk ↦ by omega
  have hφ2 : Tendsto (fun k : ℕ ↦ φ k + 2) atTop atTop :=
    tendsto_atTop.mpr fun N ↦ (hφ.eventually (eventually_ge_atTop N)).mono fun k hk ↦ by omega
  have hq0 : Tendsto (fun k ↦ q (φ k)) atTop (𝓝 1) := hq_lim.comp hφ
  have hq1 : Tendsto (fun k ↦ q (φ k + 1)) atTop (𝓝 1) := hq_lim.comp hφ1
  have hq2 : Tendsto (fun k ↦ q (φ k + 2)) atTop (𝓝 1) := hq_lim.comp hφ2
  have hd0_pos : ∀ᶠ k in atTop, 0 < discreteSurvival μ (φ k) :=
    (h1.eventually (Ioi_mem_nhds hr₁.1)).mono fun k hk ↦ by
      by_contra! hle
      have h0 : discreteSurvival μ (φ k) = 0 := le_antisymm hle (discreteSurvival_nonneg μ _)
      rw [h0, div_zero] at hk; exact lt_irrefl 0 hk
  have hd1_pos : ∀ᶠ k in atTop, 0 < discreteSurvival μ (φ k + 1) :=
    (h2.eventually (Ioi_mem_nhds hr₂.1)).mono fun k hk ↦ by
      by_contra! hle
      have h0 : discreteSurvival μ (φ k + 1) = 0 := le_antisymm hle (discreteSurvival_nonneg μ _)
      rw [h0, div_zero] at hk; exact lt_irrefl 0 hk
  have hd2_pos : ∀ᶠ k in atTop, 0 < discreteSurvival μ (φ k + 2) :=
    (hd1_pos.and (h2.eventually (Ioi_mem_nhds hr₂.1))).mono fun k ⟨hpos, hk⟩ ↦
      (div_pos_iff_of_pos_right hpos).mp hk
  let ψ : ℕ → ℕ := fun k ↦ φ k + 1
  have hS1 : Tendsto
      (fun k : ℕ ↦ survivalFun ν ((ψ k + 1 : ℕ) : ℝ) / survivalFun ν (ψ k : ℝ))
      atTop (𝓝 r₁) := by
    have hprod := h1.mul (hq0.div hq1 one_ne_zero)
    rw [div_one, mul_one] at hprod
    refine hprod.congr' ((hd0_pos.and hd1_pos).mono fun k ⟨h0, h1p⟩ ↦ ?_)
    have hS_a := (survivalFun_pos_of_rightEndpoint_eq_top htop ((φ k + 1 : ℕ) : ℝ)).ne'
    have hS_b := (survivalFun_pos_of_rightEndpoint_eq_top htop ((φ k + 2 : ℕ) : ℝ)).ne'
    dsimp only [q, ψ, Pi.div_apply]
    rw [show φ k + 1 + 1 = φ k + 2 by omega]
    field_simp [h0.ne', h1p.ne', hS_a, hS_b]
  have hS2 : Tendsto
      (fun k : ℕ ↦ survivalFun ν ((ψ k + 2 : ℕ) : ℝ) / survivalFun ν ((ψ k + 1 : ℕ) : ℝ))
      atTop (𝓝 r₂) := by
    have hprod := h2.mul (hq1.div hq2 one_ne_zero)
    rw [div_one, mul_one] at hprod
    refine hprod.congr' ((hd1_pos.and hd2_pos).mono fun k ⟨h1p, h2p⟩ ↦ ?_)
    have hS_b := (survivalFun_pos_of_rightEndpoint_eq_top htop ((φ k + 2 : ℕ) : ℝ)).ne'
    have hS_c := (survivalFun_pos_of_rightEndpoint_eq_top htop ((φ k + 3 : ℕ) : ℝ)).ne'
    dsimp only [q, ψ, Pi.div_apply]
    rw [show φ k + 1 + 1 = φ k + 2 by omega, show φ k + 2 + 1 = φ k + 3 by omega,
      show φ k + 1 + 2 = φ k + 3 by omega]
    field_simp [h1p.ne', h2p.ne', hS_b, hS_c]
  exact eq_of_tendsto_survivalFun_natCast_subseq_gumbel hdoa hφ1 hr₁ hr₂ hS1 hS2

/-- **Oscillating-ratio obstruction for ceiling Gumbel discretizations**: if
`InMaxDomainOfAttraction ν stdGumbelMeasure` and `ν.map Nat.ceil = μ` satisfies
`discreteSurvival μ (φ k + 1) / discreteSurvival μ (φ k) → r₁` and
`discreteSurvival μ (φ k + 2) / discreteSurvival μ (φ k + 1) → r₂` with `r₁, r₂ ∈ (0, 1)`
along `φ → ∞`, then `r₁ = r₂`. -/
theorem eq_of_tendsto_discreteSurvival_subseq_map_ceil_gumbel {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hdoa : InMaxDomainOfAttraction ν stdGumbelMeasure)
    {μ : Measure ℕ} (hmap : ν.map Nat.ceil = μ)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Ioo (0 : ℝ) 1) (hr₂ : r₂ ∈ Ioo (0 : ℝ) 1)
    (h1 : Tendsto (fun k : ℕ ↦ discreteSurvival μ (φ k + 1) / discreteSurvival μ (φ k))
      atTop (𝓝 r₁))
    (h2 : Tendsto (fun k : ℕ ↦ discreteSurvival μ (φ k + 2) / discreteSurvival μ (φ k + 1))
      atTop (𝓝 r₂)) :
    r₁ = r₂ := by
  rw [← hmap] at h1 h2
  simp_rw [discreteSurvival_map_ceil] at h1 h2
  exact eq_of_tendsto_survivalFun_natCast_subseq_gumbel hdoa hφ hr₁ hr₂ h1 h2

/-- Exact discrete survival formula `discreteSurvival (geometricMeasure p) k = (1 - p) ^ (k + 1)`
for nonzero parameter `p ≠ 0`. -/
@[simp]
theorem discreteSurvival_geometricMeasure {p : unitInterval} (hp : p ≠ 0) (k : ℕ) :
    discreteSurvival (geometricMeasure p) k = (1 - (p : ℝ)) ^ (k + 1) := by
  rw [discreteSurvival_def, show (Ioi k : Set ℕ) = {n : ℕ | k + 1 ≤ n} by
    ext n; simp only [mem_Ioi, Set.mem_ofPred_eq]; omega]
  exact geometricMeasure_real_Ici hp (k + 1)

/-- For `0 < (p : ℝ) < 1`, the geometric law `geometricMeasure p` has constant consecutive
survival ratios `discreteSurvival (geometricMeasure p) (n + 1) / discreteSurvival _ n → 1 - p`
with `1 - p ∈ (0, 1)`. -/
theorem tendsto_discreteSurvival_geometricMeasure {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (1 - (p : ℝ)) ∈ Ioo (0 : ℝ) 1 ∧
      Tendsto (fun n : ℕ ↦
        discreteSurvival (geometricMeasure p) (n + 1) / discreteSurvival (geometricMeasure p) n)
        atTop (𝓝 (1 - (p : ℝ))) := by
  have hp_ne : p ≠ 0 := fun h ↦ by have : (p : ℝ) = 0 := congrArg Subtype.val h; linarith
  refine ⟨⟨sub_pos.mpr hp1, by linarith⟩, tendsto_const_nhds.congr fun n ↦ ?_⟩
  rw [discreteSurvival_geometricMeasure hp_ne (n + 1), discreteSurvival_geometricMeasure hp_ne n,
    pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_pos.mpr hp1).ne')]

private noncomputable def alternatingMassReal (n : ℕ) : ℝ :=
  if Even n then (1 / 2 : ℝ) * (1 / 6 : ℝ) ^ (n / 2) else (1 / 3 : ℝ) * (1 / 6 : ℝ) ^ (n / 2)

private lemma alternatingMassReal_nonneg (n : ℕ) : 0 ≤ alternatingMassReal n := by
  dsimp [alternatingMassReal]; split_ifs <;> positivity

private lemma sum_range_two_mul_alternatingMassReal (K : ℕ) :
    ∑ n ∈ Finset.range (2 * K), alternatingMassReal n = 1 - (1 / 6 : ℝ) ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) = (2 * K + 1) + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih]
    have h0 : alternatingMassReal (2 * K) = (1 / 2 : ℝ) * (1 / 6 : ℝ) ^ K := by
      simp [alternatingMassReal, even_two_mul K]
    have h1 : alternatingMassReal (2 * K + 1) = (1 / 3 : ℝ) * (1 / 6 : ℝ) ^ K := by
      have hne : ¬ Even (2 * K + 1) := by intro ⟨k, hk⟩; omega
      have hdiv : (2 * K + 1) / 2 = K := by omega
      simp [alternatingMassReal, hne, hdiv]
    rw [h0, h1, pow_succ]
    ring

private lemma hasSum_alternatingMassReal : HasSum alternatingMassReal 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg alternatingMassReal_nonneg]
  have hlim0 : Tendsto (fun N : ℕ ↦ 1 - (1 / 6 : ℝ) ^ (N / 2)) atTop (𝓝 1) := by
    have hp : Tendsto (fun K : ℕ ↦ (1 / 6 : ℝ) ^ K) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hdiv : Tendsto (fun N : ℕ ↦ N / 2) atTop atTop :=
      tendsto_atTop.mpr fun K ↦ eventually_atTop.mpr ⟨2 * K, fun n hn ↦ by omega⟩
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hp.comp hdiv)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim0 tendsto_const_nhds
    (Eventually.of_forall fun N ↦ ?_) (Eventually.of_forall fun N ↦ ?_)
  · rcases Nat.even_or_odd N with ⟨K, rfl⟩ | ⟨K, rfl⟩
    · rw [← two_mul, sum_range_two_mul_alternatingMassReal, Nat.mul_div_right K two_pos]
    · rw [Finset.sum_range_succ, sum_range_two_mul_alternatingMassReal,
        show (2 * K + 1) / 2 = K by omega]
      linarith [alternatingMassReal_nonneg (2 * K)]
  · rcases Nat.even_or_odd N with ⟨K, rfl⟩ | ⟨K, rfl⟩
    · rw [← two_mul, sum_range_two_mul_alternatingMassReal]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6) K]
    · rw [Finset.sum_range_succ, sum_range_two_mul_alternatingMassReal]
      have h0 : alternatingMassReal (2 * K) = (1 / 2 : ℝ) * (1 / 6 : ℝ) ^ K := by
        simp [alternatingMassReal, even_two_mul K]
      rw [h0]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6) K]

/-- Counterwitness against converse Gumbel discretizations: there exists a Borel probability
measure `μ` on `ℕ` with everywhere positive survival `0 < discreteSurvival μ k` such that no
Borel probability measure `ν` in `InMaxDomainOfAttraction ν stdGumbelMeasure` satisfies
`ν.map Nat.floor = μ`. -/
theorem exists_discrete_not_map_floor_gumbel :
    ∃ μ : Measure ℕ, IsProbabilityMeasure μ ∧ (∀ k : ℕ, 0 < discreteSurvival μ k) ∧
      ∀ ν : Measure ℝ, IsProbabilityMeasure ν → ν.map Nat.floor = μ →
        ¬ InMaxDomainOfAttraction ν stdGumbelMeasure := by
  let w : ℕ → ℝ≥0 := fun n ↦ ⟨alternatingMassReal n, alternatingMassReal_nonneg n⟩
  have hw_nnreal : HasSum w 1 :=
    (NNReal.hasSum_coe (r := (1 : ℝ≥0))).mp hasSum_alternatingMassReal
  have hw_sum : HasSum (fun n ↦ (w n : ℝ≥0∞)) 1 := by
    simpa using ENNReal.hasSum_coe.mpr hw_nnreal
  let p : PMF ℕ := ⟨fun n ↦ (w n : ℝ≥0∞), hw_sum⟩
  let μ : Measure ℕ := p.toMeasure
  let _ : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure p
  have hIic (m : ℕ) : μ.real (Iic m) = ∑ n ∈ Finset.range (m + 1), alternatingMassReal n := by
    rw [measureReal_def, show (Iic m : Set ℕ) = ((Finset.range (m + 1) : Finset ℕ) : Set ℕ) by
      ext n; simp, p.toMeasure_apply_finset]
    change (∑ n ∈ Finset.range (m + 1), (w n : ℝ≥0∞)).toReal = _
    rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.coe_ne_top)]
    rfl
  have hsurv_even (k : ℕ) : discreteSurvival μ (2 * k) = (1 / 2 : ℝ) * (1 / 6 : ℝ) ^ k := by
    rw [discreteSurvival_eq_one_sub_Iic, hIic, show 2 * k + 1 = 2 * k + 1 by rfl,
      Finset.sum_range_succ, sum_range_two_mul_alternatingMassReal]
    have h0 : alternatingMassReal (2 * k) = (1 / 2 : ℝ) * (1 / 6 : ℝ) ^ k := by
      simp [alternatingMassReal, even_two_mul k]
    rw [h0]
    ring
  have hsurv_odd (k : ℕ) : discreteSurvival μ (2 * k + 1) = (1 / 6 : ℝ) ^ (k + 1) := by
    rw [discreteSurvival_eq_one_sub_Iic, hIic, show 2 * k + 1 + 1 = 2 * (k + 1) by ring,
      sum_range_two_mul_alternatingMassReal]
    ring
  have hpos : ∀ m : ℕ, 0 < discreteSurvival μ m := fun m ↦ by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul, hsurv_even]; positivity
    · rw [hsurv_odd]; positivity
  refine ⟨μ, inferInstance, hpos, fun ν _ hmap hdoa ↦ ?_⟩
  have h1 : Tendsto (fun k : ℕ ↦ discreteSurvival μ (2 * k + 1) / discreteSurvival μ (2 * k))
      atTop (𝓝 (1 / 3 : ℝ)) :=
    tendsto_const_nhds.congr fun k ↦ by
      rw [hsurv_even, hsurv_odd, pow_succ]
      have hk_ne : ((1 / 6 : ℝ) ^ k) ≠ 0 := by positivity
      field_simp [hk_ne]; norm_num
  have h2 : Tendsto (fun k : ℕ ↦ discreteSurvival μ (2 * k + 2) / discreteSurvival μ (2 * k + 1))
      atTop (𝓝 (1 / 2 : ℝ)) :=
    tendsto_const_nhds.congr fun k ↦ by
      rw [show 2 * k + 2 = 2 * (k + 1) by ring, hsurv_even, hsurv_odd]
      have hk_ne : ((1 / 6 : ℝ) ^ (k + 1)) ≠ 0 := by positivity
      field_simp [hk_ne]
  have hφ : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    tendsto_atTop.mpr fun N ↦ eventually_atTop.mpr ⟨N, fun k hk ↦ by omega⟩
  have heq := eq_of_tendsto_discreteSurvival_subseq_map_floor_gumbel hdoa hmap hφ
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ h1 h2
  norm_num at heq

end OscillationObstruction

end ProbabilityTheory
