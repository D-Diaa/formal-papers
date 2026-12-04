/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Concentration.LevyConcentration

import PaperLib.MeasureTheory.Integral.BrascampLieb
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Rudelson–Vershynin Small-Ball Inequality via Brascamp–Lieb

This module proves the continuous small-ball inequality of Rudelson–Vershynin (2015, Theorem 1.1)
for linear combinations of independent real random variables with linearly bounded Lévy
concentration, via Keith Ball's rank-one Brascamp–Lieb cube-slicing argument: if
`a : Fin n → Ω → ℝ` are independent measurable real random variables satisfying
`levyConcentration μ (a j) ε ≤ K * ε` for all `j` and `ε > 0`, and `u : Fin n → ℝ` is a unit
vector (`∑ j, u j ^ 2 = 1`), then for every `ε > 0`,
$$\mu\!\left(\left\{\omega : \left|\sum_j a_j(\omega) u_j\right| \le \varepsilon\right\}\right)
  \le e^{1/2} K \varepsilon \le 2 K \varepsilon,$$
and the same bound holds for `levyConcentration μ (fun ω ↦ ∑ j, a j ω * u j) ε`.
Since `Real.exp (1 / 2) ≤ 2`, both bounds also hold unconditionally with constant `2` under standard
Lean axioms via `ProbabilityTheory.measureReal_abs_sum_mul_le_two_of_levyConcentration` and
`ProbabilityTheory.levyConcentration_sum_mul_le_two`.

## Main declarations

* `ProbabilityTheory.measureReal_abs_sum_mul_le_of_levyConcentration`: small-ball bound
  `μ.real {ω | |∑ j, a j ω * u j| ≤ ε} ≤ Real.exp (1 / 2) * K * ε` for independent measurable
  random variables with uniform linear Lévy concentration bound `K`.
* `ProbabilityTheory.levyConcentration_sum_mul_le`: Lévy concentration bound
  `levyConcentration μ (fun ω ↦ ∑ j, a j ω * u j) ε ≤ Real.exp (1 / 2) * K * ε`.
* `ProbabilityTheory.measureReal_abs_sum_mul_le_two_of_levyConcentration`: constant-`2` small-ball
  bound `μ.real {ω | |∑ j, a j ω * u j| ≤ ε} ≤ 2 * K * ε`.
* `ProbabilityTheory.levyConcentration_sum_mul_le_two`: constant-`2` Lévy concentration bound
  `levyConcentration μ (fun ω ↦ ∑ j, a j ω * u j) ε ≤ 2 * K * ε`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory

section RudelsonVershyninSmallBall

/-! ### 1. Elementary Bounds and Bounded Radon–Nikodym Densities -/

/-- Closed-ball bound from a linear Lévy concentration estimate on `ℝ`. -/
private lemma measureReal_abs_sub_le_of_levyConcentration
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hlevy : ∀ δ : ℝ, 0 < δ → levyConcentration μ X δ ≤ K * δ)
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | |X ω - t| ≤ ε} ≤ K * ε := by
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_
  have hr : 0 < η / (K + 1) := div_pos hη (by positivity)
  have h1 : μ.real {ω | |X ω - t| ≤ ε} ≤ μ.real {ω | |X ω - t| < ε + η / (K + 1)} :=
    measureReal_mono fun _ hx ↦ lt_of_le_of_lt hx (lt_add_of_pos_right ε hr)
  have h2 : μ.real {ω | |X ω - t| < ε + η / (K + 1)} ≤
      levyConcentration μ X (ε + η / (K + 1)) :=
    measureReal_norm_sub_lt_le_levyConcentration μ X t (ε + η / (K + 1))
  have h3 : levyConcentration μ X (ε + η / (K + 1)) ≤ K * (ε + η / (K + 1)) :=
    hlevy (ε + η / (K + 1)) (by positivity)
  have hlt : K * (ε + η / (K + 1)) < K * ε + η := by
    have hk : K / (K + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    calc K * (ε + η / (K + 1)) = K * ε + (K / (K + 1)) * η := by ring
      _ < K * ε + 1 * η := by gcongr
      _ = K * ε + η := by rw [one_mul]
  exact (h1.trans (h2.trans h3)).trans_lt hlt

/-- Product of `ℝ≥0∞` real powers with nonnegative exponents equals the power of the sum. -/
private lemma prod_ennreal_rpow_eq_rpow_sum {ι : Type*} (s : Finset ι) (x : ℝ≥0∞)
    {g : ι → ℝ} (hg : ∀ i ∈ s, 0 ≤ g i) :
    ∏ i ∈ s, x ^ (g i) = x ^ (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha : 0 ≤ g a := hg a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, 0 ≤ g i := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hat, Finset.sum_insert hat, ih ht,
      ← ENNReal.rpow_add_of_nonneg (g a) (∑ i ∈ t, g i) ha (Finset.sum_nonneg ht)]

/-- Elementary inequality `∏ j, (1 - u j ^ 2) ^ (-(1 - u j ^ 2) / 2) ≤ exp (1 / 2)` for a unit
vector `u` with `u j ^ 2 < 1` for all `j`. -/
private lemma prod_one_sub_sq_rpow_le_exp_half {n : ℕ} {u : Fin n → ℝ}
    (hu : ∑ j, u j ^ 2 = 1) (hlt : ∀ j, u j ^ 2 < 1) :
    ∏ j : Fin n, (1 - u j ^ 2) ^ (-(1 - u j ^ 2) / 2) ≤ Real.exp (1 / 2) := by
  have hpos : ∀ j, 0 < 1 - u j ^ 2 := fun j ↦ sub_pos.mpr (hlt j)
  have hterm : ∀ j, (1 - u j ^ 2) ^ (-(1 - u j ^ 2) / 2) =
      Real.exp ((-(1 - u j ^ 2) / 2) * Real.log (1 - u j ^ 2)) := fun j ↦ by
    rw [Real.rpow_def_of_pos (hpos j), mul_comm]
  simp_rw [hterm, ← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have hstep : ∀ j, (-(1 - u j ^ 2) / 2) * Real.log (1 - u j ^ 2) ≤ u j ^ 2 / 2 := fun j ↦ by
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr (hpos j))
    rw [Real.log_inv] at hlog
    have hmul : (1 - u j ^ 2) * (-Real.log (1 - u j ^ 2)) ≤
        (1 - u j ^ 2) * ((1 - u j ^ 2)⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left hlog (hpos j).le
    have hcancel : (1 - u j ^ 2) * ((1 - u j ^ 2)⁻¹ - 1) = u j ^ 2 := by
      rw [mul_sub, mul_inv_cancel₀ (hpos j).ne', mul_one]; ring
    linarith
  calc ∑ j : Fin n, (-(1 - u j ^ 2) / 2) * Real.log (1 - u j ^ 2)
      ≤ ∑ j : Fin n, u j ^ 2 / 2 := Finset.sum_le_sum fun j _ ↦ hstep j
    _ = (∑ j : Fin n, u j ^ 2) / 2 := (Finset.sum_div _ _ _).symm
    _ = 1 / 2 := by rw [hu]

/-- Dyadic half-open interval `(k / 2^n, (k + 1) / 2^n]`. -/
private def dyadicIoc (n : ℕ) (k : ℤ) : Set ℝ :=
  Set.Ioc ((k : ℝ) / (2 : ℝ) ^ n) (((k + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n)

private lemma pairwise_disjoint_dyadicIoc (n : ℕ) :
    Pairwise (Function.onFun Disjoint (dyadicIoc n)) := by
  intro k₁ k₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx1 hx2
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hk : ((k₁ + 1 : ℤ) : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    have h1 : x ≤ ((k₁ + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n := hx1.2
    have h2 : (k₂ : ℝ) / (2 : ℝ) ^ n < x := hx2.1
    have hle : ((k₁ + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n ≤ (k₂ : ℝ) / (2 : ℝ) ^ n :=
      div_le_div_of_nonneg_right hk h2pos.le
    linarith
  · have hk : ((k₂ + 1 : ℤ) : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    have h1 : x ≤ ((k₂ + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n := hx2.2
    have h2 : (k₁ : ℝ) / (2 : ℝ) ^ n < x := hx1.1
    have hle : ((k₂ + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n ≤ (k₁ : ℝ) / (2 : ℝ) ^ n :=
      div_le_div_of_nonneg_right hk h2pos.le
    linarith

/-- Any measure `ν` on `ℝ` satisfying `ν (Ioc a b) ≤ ENNReal.ofReal C * volume (Ioc a b)` on
half-open intervals is dominated by `ENNReal.ofReal C • volume`. -/
private lemma measure_le_smul_volume_of_forall_Ioc {ν : Measure ℝ}
    {C : ℝ}
    (hIoc : ∀ a b : ℝ, a ≤ b → ν (Set.Ioc a b) ≤ ENNReal.ofReal C * volume (Set.Ioc a b)) :
    ν ≤ ENNReal.ofReal C • (volume : Measure ℝ) := by
  have hopen : ∀ U : Set ℝ, IsOpen U → ν U ≤ ENNReal.ofReal C * volume U := by
    intro U hU
    let D : ℕ → Set ℤ := fun n ↦ {k : ℤ | dyadicIoc n k ⊆ U}
    let A : ℕ → Set ℝ := fun n ↦ ⋃ k ∈ D n, dyadicIoc n k
    have hA_sub (n : ℕ) : A n ⊆ U := Set.iUnion₂_subset fun _ hk ↦ hk
    have hA_mono : Monotone A := by
      intro m n hmn x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨k, hkD, hxk⟩
      have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      let j : ℤ := ⌈x * (2 : ℝ) ^ n⌉ - 1
      have hj_mem : x ∈ dyadicIoc n j := by
        constructor
        · rw [div_lt_iff₀ h2n]
          have hlt : ((⌈x * (2 : ℝ) ^ n⌉ - 1 : ℤ) : ℝ) < x * (2 : ℝ) ^ n := by
            push_cast; linarith [Int.ceil_lt_add_one (x * (2 : ℝ) ^ n)]
          exact hlt
        · rw [le_div_iff₀ h2n]
          have hle : x * (2 : ℝ) ^ n ≤ ((⌈x * (2 : ℝ) ^ n⌉ : ℤ) : ℝ) := Int.le_ceil _
          have heq : (j + 1 : ℤ) = ⌈x * (2 : ℝ) ^ n⌉ := by simp [j]
          rw [heq]; exact hle
      have hj_sub : dyadicIoc n j ⊆ dyadicIoc m k := by
        let d : ℕ := n - m
        have hnm : n = m + d := (Nat.add_sub_of_le hmn).symm
        have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ m * (2 : ℝ) ^ d := by rw [hnm, pow_add]
        have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
        have hkj_lo : k * (2 : ℤ) ^ d ≤ j := by
          have h1 : (k : ℝ) * (2 : ℝ) ^ d < x * (2 : ℝ) ^ n := by
            have := (div_lt_iff₀ h2m).mp hxk.1
            rw [hpow]; nlinarith
          have h2 : (k * (2 : ℤ) ^ d : ℤ) < ⌈x * (2 : ℝ) ^ n⌉ := by
            have hcast : ((k * (2 : ℤ) ^ d : ℤ) : ℝ) < (⌈x * (2 : ℝ) ^ n⌉ : ℝ) := by
              push_cast
              exact h1.trans_le (Int.le_ceil _)
            exact_mod_cast hcast
          omega
        have hkj_hi : j + 1 ≤ (k + 1) * (2 : ℤ) ^ d := by
          have h1 : x * (2 : ℝ) ^ n ≤ ((k + 1 : ℤ) : ℝ) * (2 : ℝ) ^ d := by
            have := (le_div_iff₀ h2m).mp hxk.2
            rw [hpow]; nlinarith
          have h2 : ⌈x * (2 : ℝ) ^ n⌉ ≤ (k + 1) * (2 : ℤ) ^ d := by
            refine Int.ceil_le.mpr ?_
            push_cast at h1 ⊢; exact h1
          omega
        intro y hy
        constructor
        · have hcast : ((k : ℝ) * (2 : ℝ) ^ d) ≤ (j : ℝ) := by exact_mod_cast hkj_lo
          have hlo : (k : ℝ) / (2 : ℝ) ^ m ≤ (j : ℝ) / (2 : ℝ) ^ n := by
            rw [hpow, div_le_div_iff₀ h2m (mul_pos h2m h2d_pos)]
            nlinarith
          exact hlo.trans_lt hy.1
        · have hcast : ((j + 1 : ℤ) : ℝ) ≤ ((k + 1 : ℤ) : ℝ) * (2 : ℝ) ^ d := by
            exact_mod_cast hkj_hi
          have hhi : ((j + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n ≤ ((k + 1 : ℤ) : ℝ) / (2 : ℝ) ^ m := by
            rw [hpow, div_le_div_iff₀ (mul_pos h2m h2d_pos) h2m]
            nlinarith
          exact hy.2.trans hhi
      exact Set.mem_iUnion₂.mpr ⟨j, hj_sub.trans hkD, hj_mem⟩
    have hU_eq : ⋃ n, A n = U := by
      refine Set.Subset.antisymm (Set.iUnion_subset hA_sub) fun x hx ↦ ?_
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU x hx
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
      have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hinv : (1 : ℝ) / (2 : ℝ) ^ n < δ := by simpa [one_div, inv_pow] using hn
      let k : ℤ := ⌈x * (2 : ℝ) ^ n⌉ - 1
      have hxk : x ∈ dyadicIoc n k := by
        constructor
        · rw [div_lt_iff₀ h2n]
          have hlt : ((⌈x * (2 : ℝ) ^ n⌉ - 1 : ℤ) : ℝ) < x * (2 : ℝ) ^ n := by
            push_cast; linarith [Int.ceil_lt_add_one (x * (2 : ℝ) ^ n)]
          exact hlt
        · rw [le_div_iff₀ h2n]
          have heq : (k + 1 : ℤ) = ⌈x * (2 : ℝ) ^ n⌉ := by simp [k]
          rw [heq]; exact Int.le_ceil _
      have hk_sub : dyadicIoc n k ⊆ U := by
        intro y hy
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hlen : ((k + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n - (k : ℝ) / (2 : ℝ) ^ n =
            1 / (2 : ℝ) ^ n := by
          push_cast; ring
        constructor <;> linarith [hxk.1, hxk.2, hy.1, hy.2, hlen, hinv]
      exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion₂.mpr ⟨k, hk_sub, hxk⟩⟩
    have hAn_le (n : ℕ) : ν (A n) ≤ ENNReal.ofReal C * volume U := by
      have hdisj : Pairwise (Function.onFun Disjoint (fun k : D n ↦ dyadicIoc n k.1)) :=
        fun k₁ k₂ hne ↦ pairwise_disjoint_dyadicIoc n (Subtype.coe_ne_coe.mpr hne)
      have hmeas : ∀ k : D n, MeasurableSet (dyadicIoc n k.1) := fun _ ↦ measurableSet_Ioc
      have hAn_eq : A n = ⋃ k : D n, dyadicIoc n k.1 := by ext y; simp [A]
      rw [hAn_eq, measure_iUnion hdisj hmeas]
      calc ∑' k : D n, ν (dyadicIoc n k.1)
          ≤ ∑' k : D n, ENNReal.ofReal C * volume (dyadicIoc n k.1) := by
            refine tsum_le_tsum fun k ↦ hIoc _ _ ?_
            have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
            exact div_le_div_of_nonneg_right (by push_cast; linarith) h2n.le
        _ = ENNReal.ofReal C * ∑' k : D n, volume (dyadicIoc n k.1) :=
            ENNReal.tsum_mul_left
        _ = ENNReal.ofReal C * volume (A n) := by
            rw [hAn_eq, measure_iUnion hdisj hmeas]
        _ ≤ ENNReal.ofReal C * volume U := by
            gcongr; exact hA_sub n
    calc ν U = ν (⋃ n, A n) := by rw [hU_eq]
      _ = ⨆ n, ν (A n) := hA_mono.measure_iUnion
      _ ≤ ENNReal.ofReal C * volume U := iSup_le hAn_le
  rw [Measure.le_iff]
  intro s hs
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  by_contra hlt
  push Not at hlt
  by_cases hC0 : ENNReal.ofReal C = 0
  · have huniv : ν Set.univ ≤ 0 := by simpa [hC0] using hopen Set.univ isOpen_univ
    have hs0 : ν s = 0 := le_antisymm ((measure_mono (Set.subset_univ s)).trans huniv) bot_le
    rw [hs0] at hlt
    exact not_lt_bot hlt
  · have hdiv : volume s < ν s / ENNReal.ofReal C := by
      rwa [ENNReal.lt_div_iff_mul_lt (Or.inl hC0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    obtain ⟨U, hsU, hU_open, hU_lt⟩ := Measure.OuterRegular.outerRegular hs _ hdiv
    have h1 : ν s ≤ ENNReal.ofReal C * volume U := (measure_mono hsU).trans (hopen U hU_open)
    have h2 : ENNReal.ofReal C * volume U < ν s := by
      calc ENNReal.ofReal C * volume U
          = volume U * ENNReal.ofReal C := mul_comm _ _
        _ < (ν s / ENNReal.ofReal C) * ENNReal.ofReal C :=
            ENNReal.mul_lt_mul_left hC0 ENNReal.ofReal_ne_top hU_lt
        _ = ν s := ENNReal.div_mul_cancel hC0 ENNReal.ofReal_ne_top
    exact (h1.trans_lt h2).false

/-- If `X : Ω → ℝ` is measurable and satisfies `levyConcentration μ X δ ≤ K * δ` for all `δ > 0`,
then `μ.map X` has a measurable density `f : ℝ → ℝ≥0∞` bounded everywhere by
`ENNReal.ofReal (K / 2)` with `volume.withDensity f = μ.map X` and `∫⁻ r, f r ∂volume = 1`. -/
private lemma exists_bounded_density_of_levyConcentration
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) {K : ℝ} (hK : 0 ≤ K)
    (hlevy : ∀ δ : ℝ, 0 < δ → levyConcentration μ X δ ≤ K * δ) :
    ∃ f : ℝ → ℝ≥0∞, Measurable f ∧ (∀ r, f r ≤ ENNReal.ofReal (K / 2)) ∧
      volume.withDensity f = μ.map X ∧ ∫⁻ r, f r ∂volume = 1 := by
  let ν : Measure ℝ := μ.map X
  have : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hle : ν ≤ ENNReal.ofReal (K / 2) • (volume : Measure ℝ) := by
    refine measure_le_smul_volume_of_forall_Ioc fun a b hab ↦ ?_
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    have hreal : ν.real (Set.Ioc a b) ≤ (K / 2) * (b - a) := by
      have hsub : Set.Ioc a b ⊆ {r : ℝ | |r - (a + b) / 2| ≤ (b - a) / 2} := fun r hr ↦ by
        rw [Set.mem_ofPred_eq, abs_le]
        constructor <;> linarith [hr.1, hr.2]
      have h1 : ν.real (Set.Ioc a b) ≤ ν.real {r : ℝ | |r - (a + b) / 2| ≤ (b - a) / 2} :=
        measureReal_mono hsub
      have h2 : ν.real {r : ℝ | |r - (a + b) / 2| ≤ (b - a) / 2} =
          μ.real {ω | |X ω - (a + b) / 2| ≤ (b - a) / 2} := by
        have hm : MeasurableSet {r : ℝ | |r - (a + b) / 2| ≤ (b - a) / 2} :=
          measurableSet_le (continuous_abs.measurable.comp (measurable_id.sub measurable_const))
            measurable_const
        simpa [ν, Measure.real_def, Set.preimage] using
          congrArg ENNReal.toReal (Measure.map_apply hX hm)
      have h3 := measureReal_abs_sub_le_of_levyConcentration hK hlevy ((a + b) / 2)
        (show 0 < (b - a) / 2 by linarith)
      linarith
    rw [Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity)]
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν (Set.Ioc a b))]
    exact ENNReal.ofReal_le_ofReal hreal
  have hKpos : 0 < K := by
    by_contra hle0
    have hK0 : K = 0 := le_antisymm (not_lt.mp hle0) hK
    have h1 : ν Set.univ ≤ 0 := by simpa [hK0] using hle Set.univ
    have hprob : ν Set.univ = 1 := measure_univ
    rw [hprob] at h1
    exact one_ne_zero (le_antisymm h1 bot_le)
  let c : ℝ≥0 := ⟨K / 2, by positivity⟩
  have hCpos : c ≠ 0 := by
    intro h
    have : K / 2 = 0 := congrArg NNReal.toReal h
    linarith
  have hc_ofReal : ENNReal.ofReal (K / 2) = (c : ℝ≥0∞) :=
    ENNReal.ofReal_eq_coe_nnreal (by positivity)
  have hac : ν ≪ volume := by
    intro s hs
    have := hle s
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hs, mul_zero] at this
    exact le_antisymm this bot_le
  have hrn_le : ν.rnDeriv volume ≤ᵐ[volume] fun _ ↦ ENNReal.ofReal (K / 2) := by
    have hsmul_eq : (c • (volume : Measure ℝ)) = (c : ℝ≥0∞) • (volume : Measure ℝ) := rfl
    have hle' : ν ≤ c • (volume : Measure ℝ) := by
      rw [hsmul_eq, ← hc_ofReal]; exact hle
    have h1 : ν.rnDeriv (c • (volume : Measure ℝ)) ≤ᵐ[c • (volume : Measure ℝ)] 1 :=
      Measure.rnDeriv_le_one_of_le hle'
    have h1' : ν.rnDeriv (c • (volume : Measure ℝ)) ≤ᵐ[volume] 1 := by
      rw [Filter.EventuallyLE, ae_iff] at h1 ⊢
      rw [hsmul_eq, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_eq_zero] at h1
      exact h1.resolve_left (ENNReal.coe_ne_zero.mpr hCpos)
    have h2 : ν.rnDeriv (c • (volume : Measure ℝ)) =ᵐ[volume]
        c⁻¹ • ν.rnDeriv volume :=
      Measure.rnDeriv_smul_right ν volume hCpos
    filter_upwards [h1', h2] with r hr1 hr2
    have hmul : (c : ℝ≥0∞) * (c⁻¹ • ν.rnDeriv volume) r ≤ (c : ℝ≥0∞) * 1 :=
      mul_le_mul_of_nonneg_left (hr2 ▸ hr1) bot_le
    simp only [Pi.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one] at hmul
    rw [← mul_assoc, ← ENNReal.coe_mul, mul_inv_cancel₀ hCpos, ENNReal.coe_one, one_mul] at hmul
    rw [hc_ofReal]; exact hmul
  let f : ℝ → ℝ≥0∞ := fun r ↦ min (ν.rnDeriv volume r) (ENNReal.ofReal (K / 2))
  have hf_meas : Measurable f := (Measure.measurable_rnDeriv ν volume).min measurable_const
  have hf_ae : f =ᵐ[volume] ν.rnDeriv volume := hrn_le.mono fun r hr ↦ min_eq_left hr
  have hf_wd : volume.withDensity f = ν := by
    rw [withDensity_congr_ae hf_ae, Measure.withDensity_rnDeriv_eq ν volume hac]
  refine ⟨f, hf_meas, fun r ↦ min_le_right _ _, hf_wd, ?_⟩
  have h1 : (volume.withDensity f) Set.univ = ∫⁻ r, f r ∂volume := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← h1, hf_wd, measure_univ]

/-! ### 2. Orthogonal Slice and Brascamp–Lieb Core Bound -/

/-- Inner-slice Brascamp–Lieb bound for a fixed slice `t : ℝ` when `∀ j, u j ^ 2 < 1`. -/
private lemma lintegral_slice_prod_le {n : ℕ} {u : Fin n → ℝ}
    (hu : ∑ j, u j ^ 2 = 1) (hlt : ∀ j, u j ^ 2 < 1)
    {K : ℝ} {f : Fin n → ℝ → ℝ≥0∞}
    (hf_meas : ∀ j, Measurable (f j))
    (hf_le : ∀ j r, f j r ≤ ENNReal.ofReal (K / 2))
    (hf_int : ∀ j, ∫⁻ r, f j r ∂volume = 1)
    (t : ℝ) :
    let e : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u
    ∫⁻ y : (ℝ ∙ e)ᗮ, ∏ j : Fin n, f j ((y : EuclideanSpace ℝ (Fin n)) j + t * u j) ∂volume ≤
      ENNReal.ofReal (Real.exp (1 / 2) * (K / 2)) := by
  intro e
  have he_norm : ‖e‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp only [e, Real.norm_eq_abs, sq_abs, hu, Real.sqrt_one]
  have he_inner : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
  let c : Fin n → ℝ := fun j ↦ 1 - u j ^ 2
  have hc_pos : ∀ j, 0 < c j := fun j ↦ sub_pos.mpr (hlt j)
  let ej : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦ EuclideanSpace.single j (1 : ℝ)
  have hej_inner (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) : ⟪ej j, x⟫ = x j := by
    simp [ej, EuclideanSpace.inner_single_left]
  have he_ej_inner (j : Fin n) : ⟪e, ej j⟫ = u j := by
    rw [real_inner_comm, hej_inner]
  let p : Fin n → (ℝ ∙ e)ᗮ := fun j ↦
    ⟨ej j - u j • e, by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      rw [inner_sub_right, inner_smul_right, he_ej_inner, he_inner, mul_one, sub_self]⟩
  have hp_norm_sq (j : Fin n) : ‖p j‖ ^ 2 = c j := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪ej j - u j • e, ej j - u j • e⟫ = 1 - u j ^ 2
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, hej_inner, hej_inner, he_ej_inner, he_inner]
    simp only [ej, e, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_eq_same,
      RCLike.conj_to_real]
    ring
  have hp_norm (j : Fin n) : ‖p j‖ = Real.sqrt (c j) := by
    rw [← Real.sqrt_sq (norm_nonneg (p j)), hp_norm_sq]
  let v : Fin n → (ℝ ∙ e)ᗮ := fun j ↦ (Real.sqrt (c j))⁻¹ • p j
  have hv_norm (j : Fin n) : ‖v j‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), hp_norm,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (hc_pos j))]
  have hv_inner (j : Fin n) (y : (ℝ ∙ e)ᗮ) :
      ⟪v j, y⟫ = (Real.sqrt (c j))⁻¹ * (y : EuclideanSpace ℝ (Fin n)) j := by
    rw [inner_smul_left]
    change (Real.sqrt (c j))⁻¹ * ⟪ej j - u j • e, (y : EuclideanSpace ℝ (Fin n))⟫ = _
    have hey : ⟪e, (y : EuclideanSpace ℝ (Fin n))⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2
    rw [inner_sub_left, inner_smul_left, hej_inner, hey]
    simp
  have hdecomp : ∀ y : (ℝ ∙ e)ᗮ, ∑ j : Fin n, (c j * ⟪v j, y⟫) • v j = y := by
    intro y
    apply Subtype.ext
    have hey : ⟪e, (y : EuclideanSpace ℝ (Fin n))⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2
    have hterm : ∀ j : Fin n,
        (((c j * ⟪v j, y⟫) • v j : (ℝ ∙ e)ᗮ) : EuclideanSpace ℝ (Fin n)) =
          ((y : EuclideanSpace ℝ (Fin n)) j) • (ej j - u j • e) := fun j ↦ by
      simp only [Submodule.coe_smul, v, p, smul_smul, hv_inner]
      congr 1
      have hsq : Real.sqrt (c j) ^ 2 = c j := Real.sq_sqrt (hc_pos j).le
      have hne : Real.sqrt (c j) ≠ 0 := Real.sqrt_ne_zero'.mpr (hc_pos j)
      field_simp [hne]
      rw [hsq]
    rw [Submodule.coe_sum]
    simp_rw [hterm, smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul]
    have hsum_ej : ∑ j : Fin n, ((y : EuclideanSpace ℝ (Fin n)) j) • ej j =
        (y : EuclideanSpace ℝ (Fin n)) := by
      ext i
      simp [ej, Pi.single_apply]
    have hsum_u : ∑ j : Fin n, (y : EuclideanSpace ℝ (Fin n)) j * u j = 0 := by
      have : ⟪e, (y : EuclideanSpace ℝ (Fin n))⟫ =
          ∑ j : Fin n, (y : EuclideanSpace ℝ (Fin n)) j * u j := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, e, mul_comm]
      linarith
    rw [hsum_ej, hsum_u, zero_smul, sub_zero]
  let g : Fin n → ℝ → ℝ≥0∞ := fun j s ↦ f j (t * u j + Real.sqrt (c j) * s) ^ (c j)⁻¹
  have hg_meas (j : Fin n) : Measurable (g j) :=
    ((hf_meas j).comp (measurable_const.add (measurable_const.mul measurable_id))).pow_const _
  have hprod_eq (y : (ℝ ∙ e)ᗮ) :
      ∏ j : Fin n, f j ((y : EuclideanSpace ℝ (Fin n)) j + t * u j) =
        ∏ j : Fin n, g j ⟪v j, y⟫ ^ c j := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only [g]
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (hc_pos j).ne', ENNReal.rpow_one, hv_inner,
      ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hc_pos j)), one_mul, add_comm]
  simp_rw [hprod_eq]
  have hbl := lintegral_prod_rpow_comp_inner_le hv_norm hc_pos hdecomp hg_meas
  refine hbl.trans ?_
  have hfactor (j : Fin n) :
      (∫⁻ s : ℝ, g j s ∂volume) ^ c j ≤
        ENNReal.ofReal ((1 - u j ^ 2) ^ (-(1 - u j ^ 2) / 2)) *
          ENNReal.ofReal (K / 2) ^ (u j ^ 2) := by
    have hsqrt_pos : 0 < Real.sqrt (c j) := Real.sqrt_pos.mpr (hc_pos j)
    have hcov : ∫⁻ s : ℝ, g j s ∂volume =
        ENNReal.ofReal (Real.sqrt (c j))⁻¹ * ∫⁻ r : ℝ, f j r ^ (c j)⁻¹ ∂volume := by
      have h1 : ∫⁻ r : ℝ, f j (t * u j + r) ^ (c j)⁻¹
            ∂(volume.map (fun s : ℝ ↦ Real.sqrt (c j) * s)) =
          ∫⁻ s : ℝ, g j s ∂volume :=
        lintegral_map
          (f := fun r : ℝ ↦ f j (t * u j + r) ^ (c j)⁻¹)
          (g := fun s : ℝ ↦ Real.sqrt (c j) * s)
          (((hf_meas j).comp (measurable_const.add measurable_id)).pow_const _)
          (measurable_const.mul measurable_id)
      rw [← h1, Real.map_volume_mul_left hsqrt_pos.ne', lintegral_smul_measure,
        abs_of_pos (inv_pos.mpr hsqrt_pos), smul_eq_mul]
      congr 1
      exact lintegral_add_left_eq_self (fun r ↦ f j r ^ (c j)⁻¹) (t * u j)
    have h1d : ∫⁻ r : ℝ, f j r ^ (c j)⁻¹ ∂volume ≤
        ENNReal.ofReal (K / 2) ^ (u j ^ 2 / c j) := by
      have hsplit : (c j)⁻¹ = 1 + u j ^ 2 / c j := by
        have hne : c j ≠ 0 := (hc_pos j).ne'
        field_simp [hne]; simp [c]
      have hpt : ∀ r : ℝ, f j r ^ (c j)⁻¹ ≤
          ENNReal.ofReal (K / 2) ^ (u j ^ 2 / c j) * f j r := fun r ↦ by
        rw [hsplit, ENNReal.rpow_add_of_nonneg 1 (u j ^ 2 / c j) zero_le_one
            (div_nonneg (sq_nonneg _) (hc_pos j).le),
          ENNReal.rpow_one, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (ENNReal.rpow_le_rpow (hf_le j r) (div_nonneg (sq_nonneg _) (hc_pos j).le)) bot_le
      calc ∫⁻ r : ℝ, f j r ^ (c j)⁻¹ ∂volume
          ≤ ∫⁻ r : ℝ, ENNReal.ofReal (K / 2) ^ (u j ^ 2 / c j) * f j r ∂volume :=
            lintegral_mono hpt
        _ = ENNReal.ofReal (K / 2) ^ (u j ^ 2 / c j) * ∫⁻ r : ℝ, f j r ∂volume :=
            lintegral_const_mul _ (hf_meas j)
        _ = ENNReal.ofReal (K / 2) ^ (u j ^ 2 / c j) := by rw [hf_int j, mul_one]
    have hbase : ∫⁻ s : ℝ, g j s ∂volume ≤
        ENNReal.ofReal (Real.sqrt (c j))⁻¹ * ENNReal.ofReal (K / 2) ^ (u j ^ 2 / c j) := by
      rw [hcov]; gcongr
    calc (∫⁻ s : ℝ, g j s ∂volume) ^ c j
        ≤ (ENNReal.ofReal (Real.sqrt (c j))⁻¹ * ENNReal.ofReal (K / 2) ^ (u j ^ 2 / c j)) ^ c j :=
          ENNReal.rpow_le_rpow hbase (hc_pos j).le
      _ = ENNReal.ofReal (Real.sqrt (c j))⁻¹ ^ c j *
            (ENNReal.ofReal (K / 2) ^ (u j ^ 2 / c j)) ^ c j :=
          ENNReal.mul_rpow_of_nonneg _ _ (hc_pos j).le
      _ = ENNReal.ofReal ((1 - u j ^ 2) ^ (-(1 - u j ^ 2) / 2)) *
            ENNReal.ofReal (K / 2) ^ (u j ^ 2) := by
          congr 1
          · rw [ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hsqrt_pos)]
            congr 1
            rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (hc_pos j).le, ← Real.rpow_mul (hc_pos j).le]
            congr 1; ring
          · rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ (hc_pos j).ne']
  calc ∏ j : Fin n, (∫⁻ s : ℝ, g j s ∂volume) ^ c j
      ≤ ∏ j : Fin n, (ENNReal.ofReal ((1 - u j ^ 2) ^ (-(1 - u j ^ 2) / 2)) *
          ENNReal.ofReal (K / 2) ^ (u j ^ 2)) :=
        Finset.prod_le_prod fun j _ ↦ hfactor j
    _ = (∏ j : Fin n, ENNReal.ofReal ((1 - u j ^ 2) ^ (-(1 - u j ^ 2) / 2))) *
          ∏ j : Fin n, ENNReal.ofReal (K / 2) ^ (u j ^ 2) :=
        Finset.prod_mul_distrib
    _ = ENNReal.ofReal (∏ j : Fin n, (1 - u j ^ 2) ^ (-(1 - u j ^ 2) / 2)) *
          ENNReal.ofReal (K / 2) ^ (∑ j : Fin n, u j ^ 2) := by
        congr 1
        · rw [ENNReal.ofReal_prod_of_nonneg fun j _ ↦ Real.rpow_nonneg (hc_pos j).le _]
        · exact prod_ennreal_rpow_eq_rpow_sum Finset.univ _ fun j _ ↦ sq_nonneg (u j)
    _ = ENNReal.ofReal (∏ j : Fin n, (1 - u j ^ 2) ^ (-(1 - u j ^ 2) / 2)) *
          ENNReal.ofReal (K / 2) := by
        rw [hu, ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal (Real.exp (1 / 2)) * ENNReal.ofReal (K / 2) := by
        gcongr; exact prod_one_sub_sq_rpow_le_exp_half hu hlt
    _ = ENNReal.ofReal (Real.exp (1 / 2) * (K / 2)) := by
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le]

/-! ### 3. Main Rudelson–Vershynin Small-Ball Theorems -/

/-- **Rudelson–Vershynin small-ball inequality (2015, Theorem 1.1) with Ball's constant
`exp (1 / 2)`**: if `a : Fin n → Ω → ℝ` are independent measurable real random variables
satisfying `levyConcentration μ (a j) ε ≤ K * ε` for all `j` and `ε > 0`, and `u : Fin n → ℝ` is a
unit vector (`∑ j, u j ^ 2 = 1`), then for every `ε > 0`,
`μ.real {ω | |∑ j, a j ω * u j| ≤ ε} ≤ Real.exp (1 / 2) * K * ε`. -/
theorem measureReal_abs_sum_mul_le_of_levyConcentration
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Fin n → Ω → ℝ} {K : ℝ}
    (hind : iIndepFun a μ) (hmeas : ∀ j, Measurable (a j))
    (hlevy : ∀ j ε, 0 < ε → levyConcentration μ (a j) ε ≤ K * ε)
    {u : Fin n → ℝ} (hu : ∑ j, u j ^ 2 = 1) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | |∑ j, a j ω * u j| ≤ ε} ≤ Real.exp (1 / 2) * K * ε := by
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    simp at hu
  have hK : 0 ≤ K := by
    have h1 := (levyConcentration_nonneg μ (a ⟨0, hn⟩) 1).trans (hlevy ⟨0, hn⟩ 1 one_pos)
    linarith
  have hexp_ge_one : (1 : ℝ) ≤ Real.exp (1 / 2) := Real.one_le_exp (by positivity)
  by_cases hcoord : ∃ j₀ : Fin n, 1 ≤ u j₀ ^ 2
  · obtain ⟨j₀, hj₀⟩ := hcoord
    have hrest : ∑ j ∈ Finset.univ.erase j₀, u j ^ 2 = 0 := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ u j ^ 2) (Finset.mem_univ j₀)
      have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase j₀, u j ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    have huzero : ∀ j, j ≠ j₀ → u j = 0 := fun j hne ↦ by
      have hsq0 : u j ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hrest j
          (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
      exact sq_eq_zero_iff.mp hsq0
    have huj0_sq : u j₀ ^ 2 = 1 := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ u j ^ 2) (Finset.mem_univ j₀)
      linarith
    have huj0_abs : |u j₀| = 1 := by
      rcases sq_eq_one_iff.mp huj0_sq with h | h <;> simp [h]
    have hset : {ω | |∑ j, a j ω * u j| ≤ ε} = {ω | |a j₀ ω - 0| ≤ ε} := by
      ext ω
      have hsum : ∑ j, a j ω * u j = a j₀ ω * u j₀ :=
        Finset.sum_eq_single j₀ (fun j _ hne ↦ by simp [huzero j hne]) (by simp)
      simp [hsum, abs_mul, huj0_abs]
    rw [hset]
    calc μ.real {ω | |a j₀ ω - 0| ≤ ε}
        ≤ K * ε := measureReal_abs_sub_le_of_levyConcentration hK (hlevy j₀) 0 hε
      _ = 1 * (K * ε) := (one_mul _).symm
      _ ≤ Real.exp (1 / 2) * (K * ε) := by gcongr
      _ = Real.exp (1 / 2) * K * ε := by ring
  push Not at hcoord
  have hd : ∀ j : Fin n, ∃ f : ℝ → ℝ≥0∞, Measurable f ∧ (∀ r, f r ≤ ENNReal.ofReal (K / 2)) ∧
      volume.withDensity f = μ.map (a j) ∧ ∫⁻ r, f r ∂volume = 1 :=
    fun j ↦ exists_bounded_density_of_levyConcentration (hmeas j) hK (hlevy j)
  choose f hf_meas hf_le hf_wd hf_int using hd
  let A : Ω → Fin n → ℝ := fun ω j ↦ a j ω
  have hA_meas : Measurable A := measurable_pi_iff.mpr hmeas
  have hmapA : μ.map A = (volume : Measure (Fin n → ℝ)).withDensity (fun x ↦ ∏ j, f j (x j)) := by
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ (hmeas j).aemeasurable)).mp hind
    have h2 : (fun j ↦ μ.map (a j)) = (fun j ↦ (volume : Measure ℝ).withDensity (f j)) :=
      funext fun j ↦ (hf_wd j).symm
    have : ∀ j, SigmaFinite ((volume : Measure ℝ).withDensity (f j)) := fun j ↦ by
      rw [hf_wd j]
      have : IsProbabilityMeasure (μ.map (a j)) :=
        ⟨by rw [Measure.map_apply (hmeas j) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      infer_instance
    rw [h1, h2, TauCeti.pi_withDensity (fun _ ↦ (volume : Measure ℝ)) hf_meas]
    rfl
  let S : Set (Fin n → ℝ) := {x | |∑ j, x j * u j| ≤ ε}
  have hS_meas : MeasurableSet S := by
    refine measurableSet_le ?_ measurable_const
    exact continuous_abs.measurable.comp
      (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).mul measurable_const)
  let SE : Set (EuclideanSpace ℝ (Fin n)) := {x | |∑ j, x j * u j| ≤ ε}
  have hSE_meas : MeasurableSet SE := by
    refine measurableSet_le ?_ measurable_const
    exact continuous_abs.measurable.comp
      (Finset.measurable_sum _ fun j _ ↦
        (EuclideanSpace.proj j).continuous.measurable.mul measurable_const)
  let e : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u
  have he_norm : ‖e‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp only [e, Real.norm_eq_abs, sq_abs, hu, Real.sqrt_one]
  have hprob_eq : μ {ω | |∑ j, a j ω * u j| ≤ ε} =
      ∫⁻ x : EuclideanSpace ℝ (Fin n),
        SE.indicator (fun x ↦ ∏ j : Fin n, f j (x j)) x ∂volume := by
    have hpre : {ω | |∑ j, a j ω * u j| ≤ ε} = A ⁻¹' S := rfl
    rw [hpre, ← Measure.map_apply hA_meas hS_meas, hmapA, withDensity_apply _ hS_meas]
    rw [← lintegral_indicator hS_meas]
    have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding]
    rfl
  have hF_meas : Measurable (SE.indicator fun x : EuclideanSpace ℝ (Fin n) ↦
      ∏ j : Fin n, f j (x j)) :=
    (Finset.measurable_prod _ fun j _ ↦
      (hf_meas j).comp (EuclideanSpace.proj j).continuous.measurable).indicator hSE_meas
  have hslice_eq : ∫⁻ x : EuclideanSpace ℝ (Fin n),
        SE.indicator (fun x ↦ ∏ j : Fin n, f j (x j)) x ∂volume =
      ∫⁻ t in Set.Icc (-ε) ε,
        ∫⁻ y : (ℝ ∙ e)ᗮ, ∏ j : Fin n, f j ((y : EuclideanSpace ℝ (Fin n)) j + t * u j) ∂volume
          ∂volume := by
    rw [TauCeti.lintegral_eq_lintegral_lintegral_line e he_norm hF_meas.aemeasurable]
    have hmem (y : (ℝ ∙ e)ᗮ) (t : ℝ) :
        ((y : EuclideanSpace ℝ (Fin n)) + t • e) ∈ SE ↔ t ∈ Set.Icc (-ε) ε := by
      have hey : ∑ j : Fin n, (y : EuclideanSpace ℝ (Fin n)) j * u j = 0 := by
        have h1 : ⟪e, (y : EuclideanSpace ℝ (Fin n))⟫ = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2
        have h2 : ⟪e, (y : EuclideanSpace ℝ (Fin n))⟫ =
            ∑ j : Fin n, (y : EuclideanSpace ℝ (Fin n)) j * u j := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, e, mul_comm]
        linarith
      have hsum : ∑ j : Fin n, ((y : EuclideanSpace ℝ (Fin n)) + t • e) j * u j = t := by
        have hadd : ∀ j : Fin n, ((y : EuclideanSpace ℝ (Fin n)) + t • e) j * u j =
            (y : EuclideanSpace ℝ (Fin n)) j * u j + t * u j ^ 2 := fun j ↦ by
          simp [e]; ring
        simp_rw [hadd, Finset.sum_add_distrib, ← Finset.mul_sum, hey, hu, zero_add, mul_one]
      simp only [SE, Set.mem_ofPred_eq, hsum, Set.mem_Icc, abs_le]
    have hcongr (y : (ℝ ∙ e)ᗮ) (t : ℝ) :
        SE.indicator (fun x : EuclideanSpace ℝ (Fin n) ↦ ∏ j, f j (x j))
          ((y : EuclideanSpace ℝ (Fin n)) + t • e) =
        (Set.Icc (-ε) ε).indicator (fun s ↦
          ∏ j : Fin n, f j ((y : EuclideanSpace ℝ (Fin n)) j + s * u j)) t := by
      by_cases ht : t ∈ Set.Icc (-ε) ε
      · rw [Set.indicator_of_mem ((hmem y t).mpr ht), Set.indicator_of_mem ht]
        exact Finset.prod_congr rfl fun j _ ↦ by simp [e]
      · rw [Set.indicator_of_notMem (mt (hmem y t).mp ht), Set.indicator_of_notMem ht]
    simp_rw [hcongr]
    have hprod_meas : Measurable fun p : (ℝ ∙ e)ᗮ × ℝ ↦
        (Set.Icc (-ε) ε).indicator (fun s ↦
          ∏ j : Fin n, f j ((p.1 : EuclideanSpace ℝ (Fin n)) j + s * u j)) p.2 := by
      have h1 : Measurable fun p : (ℝ ∙ e)ᗮ × ℝ ↦
          ∏ j : Fin n, f j ((p.1 : EuclideanSpace ℝ (Fin n)) j + p.2 * u j) :=
        Finset.measurable_prod _ fun j _ ↦ (hf_meas j).comp
          (((EuclideanSpace.proj j).continuous.comp continuous_subtype_val |>.comp
            continuous_fst).measurable.add (measurable_snd.mul measurable_const))
      have hset : MeasurableSet {p : (ℝ ∙ e)ᗮ × ℝ | p.2 ∈ Set.Icc (-ε) ε} :=
        measurableSet_Icc.preimage measurable_snd
      have heq : (fun p : (ℝ ∙ e)ᗮ × ℝ ↦
          (Set.Icc (-ε) ε).indicator (fun s ↦
            ∏ j : Fin n, f j ((p.1 : EuclideanSpace ℝ (Fin n)) j + s * u j)) p.2) =
          {p : (ℝ ∙ e)ᗮ × ℝ | p.2 ∈ Set.Icc (-ε) ε}.indicator (fun p ↦
            ∏ j : Fin n, f j ((p.1 : EuclideanSpace ℝ (Fin n)) j + p.2 * u j)) := by
        ext ⟨y, t⟩
        by_cases ht : t ∈ Set.Icc (-ε) ε
        · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (show (y, t) ∈ _ from ht)]
        · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (show (y, t) ∉ _ from ht)]
      rw [heq]
      exact h1.indicator hset
    rw [lintegral_lintegral_swap hprod_meas.aemeasurable]
    rw [← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ Set.Icc (-ε) ε <;> simp [ht]
  have hle_enn : μ {ω | |∑ j, a j ω * u j| ≤ ε} ≤
      ENNReal.ofReal (Real.exp (1 / 2) * K * ε) := by
    rw [hprob_eq, hslice_eq]
    calc ∫⁻ t in Set.Icc (-ε) ε,
            ∫⁻ y : (ℝ ∙ e)ᗮ, ∏ j : Fin n,
              f j ((y : EuclideanSpace ℝ (Fin n)) j + t * u j) ∂volume ∂volume
        ≤ ∫⁻ _ in Set.Icc (-ε) ε, ENNReal.ofReal (Real.exp (1 / 2) * (K / 2)) ∂volume :=
          setLIntegral_mono' measurableSet_Icc fun t _ ↦
            lintegral_slice_prod_le hu hcoord hf_meas hf_le hf_int t
      _ = ENNReal.ofReal (Real.exp (1 / 2) * (K / 2)) * volume (Set.Icc (-ε) ε) :=
          setLIntegral_const _ _
      _ = ENNReal.ofReal (Real.exp (1 / 2) * (K / 2)) * ENNReal.ofReal (2 * ε) := by
          rw [Real.volume_Icc]; congr 2; ring
      _ = ENNReal.ofReal (Real.exp (1 / 2) * K * ε) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle_enn

/-- **Rudelson–Vershynin Lévy concentration inequality**: for independent measurable real random
variables `a : Fin n → Ω → ℝ` with `levyConcentration μ (a j) ε ≤ K * ε` for all `j` and `ε > 0`,
and any unit vector `u : Fin n → ℝ` (`∑ j, u j ^ 2 = 1`),
`levyConcentration μ (fun ω ↦ ∑ j, a j ω * u j) ε ≤ Real.exp (1 / 2) * K * ε`. -/
theorem levyConcentration_sum_mul_le
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Fin n → Ω → ℝ} {K : ℝ}
    (hind : iIndepFun a μ) (hmeas : ∀ j, Measurable (a j))
    (hlevy : ∀ j ε, 0 < ε → levyConcentration μ (a j) ε ≤ K * ε)
    {u : Fin n → ℝ} (hu : ∑ j, u j ^ 2 = 1) {ε : ℝ} (hε : 0 < ε) :
    levyConcentration μ (fun ω ↦ ∑ j, a j ω * u j) ε ≤ Real.exp (1 / 2) * K * ε := by
  refine ciSup_le fun t ↦ ?_
  let b : Fin n → Ω → ℝ := fun j ω ↦ a j ω - t * u j
  have hbind : iIndepFun b μ :=
    hind.comp (fun j x ↦ x - t * u j) (fun _ ↦ measurable_id.sub measurable_const)
  have hbmeas : ∀ j, Measurable (b j) := fun j ↦ (hmeas j).sub measurable_const
  have hblevy : ∀ j δ, 0 < δ → levyConcentration μ (b j) δ ≤ K * δ := fun j δ hδ ↦ by
    refine (ciSup_le fun s ↦ ?_).trans (hlevy j δ hδ)
    have hset : {ω | ‖b j ω - s‖ < δ} = {ω | ‖a j ω - (s + t * u j)‖ < δ} := by
      ext ω; simp [b, sub_sub, add_comm]
    rw [hset]
    exact measureReal_norm_sub_lt_le_levyConcentration μ (a j) (s + t * u j) δ
  have hsum_eq : ∀ ω, (∑ j, a j ω * u j) - t = ∑ j, b j ω * u j := fun ω ↦ by
    have : ∀ j, b j ω * u j = a j ω * u j - t * u j ^ 2 := fun j ↦ by simp [b]; ring
    simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hu, mul_one]
  have hsub : {ω | ‖(∑ j, a j ω * u j) - t‖ < ε} ⊆ {ω | |∑ j, b j ω * u j| ≤ ε} := fun ω hω ↦ by
    rw [Set.mem_ofPred_eq, Real.norm_eq_abs, hsum_eq ω] at hω
    exact hω.le
  exact (measureReal_mono hsub).trans
    (measureReal_abs_sum_mul_le_of_levyConcentration hbind hbmeas hblevy hu hε)

private lemma nonneg_of_forall_levyConcentration_le_mul
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Fin n → Ω → ℝ} {K : ℝ}
    (hlevy : ∀ j ε, 0 < ε → levyConcentration μ (a j) ε ≤ K * ε)
    {u : Fin n → ℝ} (hu : ∑ j, u j ^ 2 = 1) :
    0 ≤ K := by
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    simp at hu
  have h1 := (levyConcentration_nonneg μ (a ⟨0, hn⟩) 1).trans (hlevy ⟨0, hn⟩ 1 one_pos)
  linarith

private lemma exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have hsq : Real.exp (1 / 2) ^ 2 ≤ 2 ^ 2 := by
    have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    have hfour : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [sq, ← Real.exp_add, hsum, hfour]
    linarith [Real.exp_one_lt_d9]
  nlinarith [Real.exp_pos (1 / 2)]

/-- **Rudelson–Vershynin small-ball inequality with constant `2`**: under the hypotheses of
`ProbabilityTheory.measureReal_abs_sum_mul_le_of_levyConcentration`,
`μ.real {ω | |∑ j, a j ω * u j| ≤ ε} ≤ 2 * K * ε` (since `Real.exp (1 / 2) ≤ 2`). -/
theorem measureReal_abs_sum_mul_le_two_of_levyConcentration
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Fin n → Ω → ℝ} {K : ℝ}
    (hind : iIndepFun a μ) (hmeas : ∀ j, Measurable (a j))
    (hlevy : ∀ j ε, 0 < ε → levyConcentration μ (a j) ε ≤ K * ε)
    {u : Fin n → ℝ} (hu : ∑ j, u j ^ 2 = 1) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | |∑ j, a j ω * u j| ≤ ε} ≤ 2 * K * ε := by
  have hK : 0 ≤ K := nonneg_of_forall_levyConcentration_le_mul hlevy hu
  have h1 := measureReal_abs_sum_mul_le_of_levyConcentration hind hmeas hlevy hu hε
  have hexp : Real.exp (1 / 2) ≤ 2 := exp_half_le_two
  exact h1.trans (by gcongr)

/-- **Rudelson–Vershynin Lévy concentration inequality with constant `2`**: under the hypotheses of
`ProbabilityTheory.levyConcentration_sum_mul_le`,
`levyConcentration μ (fun ω ↦ ∑ j, a j ω * u j) ε ≤ 2 * K * ε`. -/
theorem levyConcentration_sum_mul_le_two
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Fin n → Ω → ℝ} {K : ℝ}
    (hind : iIndepFun a μ) (hmeas : ∀ j, Measurable (a j))
    (hlevy : ∀ j ε, 0 < ε → levyConcentration μ (a j) ε ≤ K * ε)
    {u : Fin n → ℝ} (hu : ∑ j, u j ^ 2 = 1) {ε : ℝ} (hε : 0 < ε) :
    levyConcentration μ (fun ω ↦ ∑ j, a j ω * u j) ε ≤ 2 * K * ε := by
  have hK : 0 ≤ K := nonneg_of_forall_levyConcentration_le_mul hlevy hu
  have h1 := levyConcentration_sum_mul_le hind hmeas hlevy hu hε
  have hexp : Real.exp (1 / 2) ≤ 2 := exp_half_le_two
  exact h1.trans (by gcongr)

end RudelsonVershyninSmallBall

end ProbabilityTheory
