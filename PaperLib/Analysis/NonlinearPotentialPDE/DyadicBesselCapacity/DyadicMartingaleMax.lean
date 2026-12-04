/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.DyadicMuckenhouptWheeden.TruncatedOperators

import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Dyadic Martingale Maximal Operator and Multi-Grid Domination

This module defines the shifted-dyadic martingale maximal operator `dyadicMartingaleMax` on
`EuclideanSpace ℝ (Fin N)` with respect to an arbitrary measure `Λ`, proves its weak-type `(1, 1)`
inequality and sharp Doob $L^{s'}(\Lambda)$ inequality ($s' > 1$) for finite measures `Λ`,
establishes pointwise multi-grid domination of `fracMaxTrunc` by the $3^N$ shifted-dyadic
fractional maximal operators `dyadicFracMax` and Riesz potentials `dyadicRieszPotential`, and
provides an active $L^2(\Lambda)$ non-vacuity witness on `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

* `TauCeti.PDE.dyadicMartingaleMax`: shifted-dyadic martingale maximal operator at scale bound
  `k₀ : ℤ` with respect to a measure `Λ`, together with `dyadicMartingaleMax_def`,
  `dyadicMartingaleMax_zero`, `dyadicMartingaleMax_zero_measure`, `dyadicMartingaleMax_mono`,
  `dyadicMartingaleMax_le_const`, `measurable_dyadicMartingaleMax`, and
  `le_mul_dyadicMartingaleMax`.
* `TauCeti.PDE.dyadicMartingaleMax_weak_type_one`: weak-type `(1, 1)` inequality on superlevel sets
  for any finite measure `Λ`.
* `TauCeti.PDE.dyadicMartingaleMax_lp_le`: Doob's $L^{s'}(\Lambda)$ dyadic martingale maximal
  inequality with sharp constant `(s' / (s' - 1)) ^ s'` (`1 < s'`).
* `TauCeti.PDE.fracMaxTrunc_le_sum_dyadicFracMax`,
  `TauCeti.PDE.dyadicFracMax_le_dyadicRieszPotential`,
  `TauCeti.PDE.fracMaxTrunc_le_sum_dyadicRieszPotential`: multi-grid domination of `fracMaxTrunc`.
* `TauCeti.PDE.dyadicMartingaleMax_witness_fin3`: active $L^2(\Lambda)$ non-vacuity witness on
  `EuclideanSpace ℝ (Fin 3)`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace TauCeti.PDE

/-! ### 1. Dyadic Martingale Maximal Operator and Basic API -/

section MartingaleMaxAPI

/-- Shifted-dyadic martingale maximal operator
$\sup_{k \le k_0} \frac{1}{\Lambda(Q^e_k(x))} \int_{Q^e_k(x)} g\,d\Lambda$
on `EuclideanSpace ℝ (Fin N)`. -/
def dyadicMartingaleMax {N : ℕ} (e : Fin N → Fin 3) (k₀ : ℤ)
    (Λ : Measure (EuclideanSpace ℝ (Fin N))) (g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ≥0∞ :=
  ⨆ (k : ℤ) (_ : k ≤ k₀),
    (∫⁻ y in shiftedDyadicCube e k (shiftedDyadicIndex e k x), g y ∂Λ) /
      Λ (shiftedDyadicCube e k (shiftedDyadicIndex e k x))

/-- Definitional unfolding of `dyadicMartingaleMax`. -/
theorem dyadicMartingaleMax_def {N : ℕ} (e : Fin N → Fin 3) (k₀ : ℤ)
    (Λ : Measure (EuclideanSpace ℝ (Fin N))) (g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin N)) :
    dyadicMartingaleMax e k₀ Λ g x =
      ⨆ (k : ℤ) (_ : k ≤ k₀),
        (∫⁻ y in shiftedDyadicCube e k (shiftedDyadicIndex e k x), g y ∂Λ) /
          Λ (shiftedDyadicCube e k (shiftedDyadicIndex e k x)) :=
  (rfl)

@[simp]
theorem dyadicMartingaleMax_zero {N : ℕ} (e : Fin N → Fin 3) (k₀ : ℤ)
    (Λ : Measure (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) :
    dyadicMartingaleMax e k₀ Λ (0 : EuclideanSpace ℝ (Fin N) → ℝ≥0∞) x = 0 := by
  simp [dyadicMartingaleMax_def]

@[simp]
theorem dyadicMartingaleMax_zero_measure {N : ℕ} (e : Fin N → Fin 3) (k₀ : ℤ)
    (g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin N)) :
    dyadicMartingaleMax e k₀ (0 : Measure (EuclideanSpace ℝ (Fin N))) g x = 0 := by
  simp [dyadicMartingaleMax_def]

/-- Monotonicity of `dyadicMartingaleMax` in the integrand. -/
theorem dyadicMartingaleMax_mono {N : ℕ} (e : Fin N → Fin 3) (k₀ : ℤ)
    (Λ : Measure (EuclideanSpace ℝ (Fin N))) {g₁ g₂ : EuclideanSpace ℝ (Fin N) → ℝ≥0∞}
    (hg : ∀ y, g₁ y ≤ g₂ y) (x : EuclideanSpace ℝ (Fin N)) :
    dyadicMartingaleMax e k₀ Λ g₁ x ≤ dyadicMartingaleMax e k₀ Λ g₂ x := by
  rw [dyadicMartingaleMax_def, dyadicMartingaleMax_def]
  refine iSup₂_le fun k hk ↦ le_iSup₂_of_le k hk ?_
  gcongr
  exact hg _

/-- Pointwise constant upper bound for `dyadicMartingaleMax`: if `g y ≤ c` everywhere, then
`dyadicMartingaleMax e k₀ Λ g x ≤ c`. -/
theorem dyadicMartingaleMax_le_const {N : ℕ} (e : Fin N → Fin 3) (k₀ : ℤ)
    (Λ : Measure (EuclideanSpace ℝ (Fin N))) {g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞}
    {c : ℝ≥0∞} (hg : ∀ y, g y ≤ c) (x : EuclideanSpace ℝ (Fin N)) :
    dyadicMartingaleMax e k₀ Λ g x ≤ c := by
  rw [dyadicMartingaleMax_def]
  refine iSup₂_le fun k _ ↦ ?_
  set Q := shiftedDyadicCube e k (shiftedDyadicIndex e k x)
  rcases eq_or_ne (Λ Q) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.mpr h0]
  · rcases eq_or_ne (Λ Q) ∞ with htop | htop
    · simp [htop]
    · rw [ENNReal.div_le_iff h0 htop]
      calc ∫⁻ y in Q, g y ∂Λ
          ≤ ∫⁻ _y in Q, c ∂Λ :=
            setLIntegral_mono' (measurableSet_shiftedDyadicCube e k _) fun y _ ↦ hg y
        _ = c * Λ Q := setLIntegral_const _ _

private lemma measurable_dyadicMartingaleLevel {N : ℕ} (e : Fin N → Fin 3) (k : ℤ)
    (Λ : Measure (EuclideanSpace ℝ (Fin N))) (g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞) :
    Measurable fun x ↦
      (∫⁻ y in shiftedDyadicCube e k (shiftedDyadicIndex e k x), g y ∂Λ) /
        Λ (shiftedDyadicCube e k (shiftedDyadicIndex e k x)) := by
  have heq :
      (fun x ↦
        (∫⁻ y in shiftedDyadicCube e k (shiftedDyadicIndex e k x), g y ∂Λ) /
          Λ (shiftedDyadicCube e k (shiftedDyadicIndex e k x))) =
        fun x ↦ ∑' m : Fin N → ℤ,
          (shiftedDyadicCube e k m).indicator
            (fun _ ↦
              (∫⁻ y in shiftedDyadicCube e k m, g y ∂Λ) / Λ (shiftedDyadicCube e k m)) x := by
    ext x
    symm
    refine (tsum_eq_single (shiftedDyadicIndex e k x) fun m hm ↦
      indicator_of_notMem (fun hx ↦ hm (mem_shiftedDyadicCube.1 hx).symm) _).trans ?_
    exact indicator_of_mem (mem_shiftedDyadicCube_self e k x) _
  have htsum :
      (fun x ↦ ∑' m : Fin N → ℤ,
        (shiftedDyadicCube e k m).indicator
          (fun _ ↦
            (∫⁻ y in shiftedDyadicCube e k m, g y ∂Λ) / Λ (shiftedDyadicCube e k m)) x) =
        fun x ↦ ⨆ s : Finset (Fin N → ℤ), ∑ m ∈ s,
          (shiftedDyadicCube e k m).indicator
            (fun _ ↦
              (∫⁻ y in shiftedDyadicCube e k m, g y ∂Λ) / Λ (shiftedDyadicCube e k m)) x := by
    ext x
    exact tsum_eq_iSup_sum
  rw [heq, htsum]
  exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun m _ ↦
    measurable_const.indicator (measurableSet_shiftedDyadicCube e k m)

/-- Measurability of `dyadicMartingaleMax e k₀ Λ g` for an arbitrary measure `Λ` and function
`g`. -/
theorem measurable_dyadicMartingaleMax {N : ℕ} (e : Fin N → Fin 3) (k₀ : ℤ)
    (Λ : Measure (EuclideanSpace ℝ (Fin N))) (g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞) :
    Measurable (dyadicMartingaleMax e k₀ Λ g) :=
  Measurable.iSup fun k ↦ Measurable.iSup fun _ ↦ measurable_dyadicMartingaleLevel e k Λ g

/-- Cube integral bound: on any cube `Q^e(k, m)` of finite `Λ`-measure containing `x` at scale
`k ≤ k₀`, `∫⁻ y in Q^e(k, m), g y ∂Λ ≤ Λ (Q^e(k, m)) * dyadicMartingaleMax e k₀ Λ g x`. -/
theorem le_mul_dyadicMartingaleMax {N : ℕ} (e : Fin N → Fin 3) {k₀ k : ℤ} (hk : k ≤ k₀)
    (Λ : Measure (EuclideanSpace ℝ (Fin N))) (g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞)
    {m : Fin N → ℤ} (hΛ : Λ (shiftedDyadicCube e k m) ≠ ⊤)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ shiftedDyadicCube e k m) :
    ∫⁻ y in shiftedDyadicCube e k m, g y ∂Λ ≤
      Λ (shiftedDyadicCube e k m) * dyadicMartingaleMax e k₀ Λ g x := by
  have hm : m = shiftedDyadicIndex e k x := (mem_shiftedDyadicCube.1 hx).symm
  subst hm
  set Q := shiftedDyadicCube e k (shiftedDyadicIndex e k x)
  rcases eq_or_ne (Λ Q) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.mpr h0]
  · have havg : (∫⁻ y in Q, g y ∂Λ) / Λ Q ≤ dyadicMartingaleMax e k₀ Λ g x := by
      rw [dyadicMartingaleMax_def]
      exact le_iSup₂_of_le k hk le_rfl
    calc ∫⁻ y in Q, g y ∂Λ
        = ((∫⁻ y in Q, g y ∂Λ) / Λ Q) * Λ Q := (ENNReal.div_mul_cancel h0 hΛ).symm
      _ = Λ Q * ((∫⁻ y in Q, g y ∂Λ) / Λ Q) := mul_comm _ _
      _ ≤ Λ Q * dyadicMartingaleMax e k₀ Λ g x := mul_le_mul_right havg _

end MartingaleMaxAPI

/-! ### 2. Weak-Type `(1, 1)` and Doob's $L^{s'}(\Lambda)$ Maximal Inequality -/

section DoobInequality

/-- Weak-type `(1, 1)` inequality for `dyadicMartingaleMax` on superlevel sets with respect to any
finite measure `Λ`. -/
theorem dyadicMartingaleMax_weak_type_one {N : ℕ} (e : Fin N → Fin 3) (k₀ : ℤ)
    (Λ : Measure (EuclideanSpace ℝ (Fin N))) [IsFiniteMeasure Λ]
    (g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞) {t : ℝ≥0∞} (ht0 : 0 < t) (ht : t ≠ ⊤) :
    t * Λ {x | t < dyadicMartingaleMax e k₀ Λ g x} ≤
      ∫⁻ x in {x | t < dyadicMartingaleMax e k₀ Λ g x}, g x ∂Λ := by
  let S : Set (EuclideanSpace ℝ (Fin N)) := {x | t < dyadicMartingaleMax e k₀ Λ g x}
  let T : Set (ℤ × (Fin N → ℤ)) :=
    {q | q.1 ≤ k₀ ∧
      t < (∫⁻ y in shiftedDyadicCube e q.1 q.2, g y ∂Λ) / Λ (shiftedDyadicCube e q.1 q.2)}
  have hT_bd : ∀ q ∈ T, q.1 ≤ k₀ := fun _ hq ↦ hq.1
  obtain ⟨T', hT'_sub, hT'_disj, hT'_cov⟩ :=
    exists_subset_pairwiseDisjoint_forall_shiftedDyadicCube_subset (e := e) hT_bd
  have hS_eq : S = ⋃ q ∈ T', shiftedDyadicCube e q.1 q.2 := by
    ext x
    simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · intro hx
      rw [dyadicMartingaleMax_def] at hx
      obtain ⟨k, hk⟩ := lt_iSup_iff.1 hx
      obtain ⟨hk_le, hk_lt⟩ := lt_iSup_iff.1 hk
      have hqT : (k, shiftedDyadicIndex e k x) ∈ T := ⟨hk_le, hk_lt⟩
      obtain ⟨q', hq'T', hsub⟩ := hT'_cov _ hqT
      exact ⟨q', hq'T', hsub (mem_shiftedDyadicCube_self e k x)⟩
    · rintro ⟨q, hqT', hx⟩
      have hqT := hT'_sub hqT'
      rw [dyadicMartingaleMax_def]
      refine hqT.2.trans_le ?_
      rw [← mem_shiftedDyadicCube.1 hx]
      exact le_iSup₂_of_le q.1 hqT.1 le_rfl
  have hq_bound : ∀ q : T',
      Λ (shiftedDyadicCube e q.1.1 q.1.2) ≤
        t⁻¹ * ∫⁻ y in shiftedDyadicCube e q.1.1 q.1.2, g y ∂Λ := by
    rintro ⟨q, hqT'⟩
    have hqT := hT'_sub hqT'
    set Q := shiftedDyadicCube e q.1 q.2
    have hΛ0 : Λ Q ≠ 0 := by
      intro h0
      have hdiv : (∫⁻ y in Q, g y ∂Λ) / Λ Q = 0 := by
        simp [Measure.restrict_eq_zero.mpr h0]
      exact not_lt_zero (hdiv ▸ hqT.2)
    have hmul : t * Λ Q < ∫⁻ y in Q, g y ∂Λ :=
      (ENNReal.lt_div_iff_mul_lt (.inl hΛ0) (.inl (measure_ne_top Λ Q))).1 hqT.2
    calc Λ Q = t⁻¹ * (t * Λ Q) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel ht0.ne' ht, one_mul]
      _ ≤ t⁻¹ * ∫⁻ y in Q, g y ∂Λ := mul_le_mul_right hmul.le _
  have hmeas_S :
      Λ S ≤ t⁻¹ * ∫⁻ x in S, g x ∂Λ := by
    rw [hS_eq, measure_biUnion T'.to_countable hT'_disj
        (fun q _ ↦ measurableSet_shiftedDyadicCube e q.1 q.2),
      lintegral_biUnion T'.to_countable (fun q _ ↦ measurableSet_shiftedDyadicCube e q.1 q.2)
        hT'_disj g,
      ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum hq_bound
  calc t * Λ S
      ≤ t * (t⁻¹ * ∫⁻ x in S, g x ∂Λ) := mul_le_mul_right hmeas_S t
    _ = ∫⁻ x in S, g x ∂Λ := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel ht0.ne' ht, one_mul]

private lemma dyadicMartingaleMax_lp_trunc_le {N : ℕ} (e : Fin N → Fin 3) (k₀ : ℤ)
    (Λ : Measure (EuclideanSpace ℝ (Fin N))) [IsFiniteMeasure Λ] {s' : ℝ} (hs' : 1 < s')
    {g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞} (hg : Measurable g) (n : ℕ) :
    let Mn : EuclideanSpace ℝ (Fin N) → ℝ≥0∞ :=
      fun x ↦ min (dyadicMartingaleMax e k₀ Λ g x) (ENNReal.ofReal ((n : ℝ) + 1))
    ∫⁻ x, Mn x ^ s' ∂Λ ≤ ENNReal.ofReal ((s' / (s' - 1)) ^ s') * ∫⁻ x, g x ^ s' ∂Λ := by
  intro Mn
  have hs0 : 0 < s' := zero_lt_one.trans hs'
  have hs1 : 0 < s' - 1 := sub_pos.mpr hs'
  have hMn_meas : Measurable Mn :=
    (measurable_dyadicMartingaleMax e k₀ Λ g).min measurable_const
  let I : ℝ≥0∞ := ∫⁻ x, Mn x ^ s' ∂Λ
  have hI_fin : I < ∞ := by
    have hpt : ∀ x, Mn x ^ s' ≤ ENNReal.ofReal ((n : ℝ) + 1) ^ s' := fun x ↦
      ENNReal.rpow_le_rpow (min_le_right _ _) hs0.le
    calc I ≤ ∫⁻ _x, ENNReal.ofReal ((n : ℝ) + 1) ^ s' ∂Λ := lintegral_mono hpt
      _ = ENNReal.ofReal ((n : ℝ) + 1) ^ s' * Λ Set.univ := by simp
      _ < ∞ := ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg hs0.le ENNReal.ofReal_ne_top)
          (measure_lt_top Λ Set.univ)
  rcases eq_or_ne I 0 with hI0 | hI0
  · exact hI0.le.trans zero_le
  have hweak_Mn : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal t * Λ {x | ENNReal.ofReal t < Mn x} ≤
        ∫⁻ x in {x | ENNReal.ofReal t < Mn x}, g x ∂Λ := by
    intro t ht
    by_cases htn : t < (n : ℝ) + 1
    · have hset : {x | ENNReal.ofReal t < Mn x} =
          {x | ENNReal.ofReal t < dyadicMartingaleMax e k₀ Λ g x} := by
        ext x
        simp only [Mn, Set.mem_ofPred_eq, lt_min_iff, and_iff_left_iff_imp]
        intro _
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr htn
      rw [hset]
      exact dyadicMartingaleMax_weak_type_one e k₀ Λ g (ENNReal.ofReal_pos.mpr ht)
        ENNReal.ofReal_ne_top
    · have hemp : {x | ENNReal.ofReal t < Mn x} = ∅ := by
        ext x
        simp only [Mn, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact (min_le_right _ _).trans (ENNReal.ofReal_le_ofReal (not_lt.mp htn))
      simp [hemp]
  let S : Set (ℝ × EuclideanSpace ℝ (Fin N)) := {q | ENNReal.ofReal q.1 < Mn q.2}
  have hS_meas : MeasurableSet S :=
    measurableSet_lt measurable_fst.ennreal_ofReal (hMn_meas.comp measurable_snd)
  let F : ℝ × EuclideanSpace ℝ (Fin N) → ℝ≥0∞ :=
    S.indicator fun q ↦ ENNReal.ofReal (q.1 ^ (s' - 2)) * g q.2
  have hF_meas : Measurable F :=
    (((measurable_fst.pow measurable_const).ennreal_ofReal).mul
      (hg.comp measurable_snd)).indicator hS_meas
  have hF_slice : ∀ t : ℝ, ∫⁻ x, F (t, x) ∂Λ =
      ENNReal.ofReal (t ^ (s' - 2)) * ∫⁻ x in {x | ENNReal.ofReal t < Mn x}, g x ∂Λ := by
    intro t
    have hSt : MeasurableSet {x | ENNReal.ofReal t < Mn x} :=
      measurableSet_lt measurable_const hMn_meas
    rw [← lintegral_indicator hSt, ← lintegral_const_mul _ (hg.indicator hSt)]
    refine lintegral_congr fun x ↦ ?_
    simp only [F, S, Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs <;> simp
  have hF_inner : ∀ x, (∫⁻ t in Ioi (0 : ℝ), F (t, x)) =
      ENNReal.ofReal (1 / (s' - 1)) * (g x * Mn x ^ (s' - 1)) := by
    intro x
    have hrpow_meas : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ (s' - 2)) :=
      (measurable_id.pow measurable_const).ennreal_ofReal
    have hcut : MeasurableSet {t : ℝ | ENNReal.ofReal (1 * t) < Mn x} :=
      measurableSet_lt ((measurable_id.const_mul 1).ennreal_ofReal) measurable_const
    have hcongr : ∀ t : ℝ, F (t, x) =
        {t : ℝ | ENNReal.ofReal (1 * t) < Mn x}.indicator
          (fun t ↦ ENNReal.ofReal (t ^ (s' - 2))) t * g x := fun t ↦ by
      simp only [F, S, Set.indicator_apply, Set.mem_ofPred_eq, one_mul]
      split_ifs <;> simp
    have hval := TauCeti.lintegral_indicator_ofReal_rpow_Ioi (s := s' - 2) (by linarith) one_pos
      (Mn x)
    simp only [Real.one_rpow, one_div, show s' - 2 + 1 = s' - 1 by ring] at hval ⊢
    rw [lintegral_congr hcongr, lintegral_mul_const _ (hrpow_meas.indicator hcut), hval]
    ring
  have hI_le_holder :
      I ≤ ENNReal.ofReal (s' / (s' - 1)) * ∫⁻ x, g x * Mn x ^ (s' - 1) ∂Λ := by
    have hlayer : I = ENNReal.ofReal s' *
        ∫⁻ t in Ioi (0 : ℝ), Λ {x | ENNReal.ofReal t < Mn x} * ENNReal.ofReal (t ^ (s' - 1)) :=
      TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul Λ hMn_meas.aemeasurable hs0
    calc I = ENNReal.ofReal s' * ∫⁻ t in Ioi (0 : ℝ),
            Λ {x | ENNReal.ofReal t < Mn x} * ENNReal.ofReal (t ^ (s' - 1)) := hlayer
      _ ≤ ENNReal.ofReal s' * ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, F (t, x) ∂Λ := by
          refine mul_le_mul_right (setLIntegral_mono_ae' measurableSet_Ioi ?_) _
          filter_upwards with t ht
          have ht0 : 0 < t := ht
          have hpow : t ^ (s' - 1) = t * t ^ (s' - 2) := by
            rw [show s' - 1 = 1 + (s' - 2) by ring, Real.rpow_add ht0, Real.rpow_one]
          calc Λ {x | ENNReal.ofReal t < Mn x} * ENNReal.ofReal (t ^ (s' - 1))
              = (ENNReal.ofReal t * Λ {x | ENNReal.ofReal t < Mn x}) *
                  ENNReal.ofReal (t ^ (s' - 2)) := by
                rw [hpow, ENNReal.ofReal_mul ht0.le]; ring
            _ ≤ (∫⁻ x in {x | ENNReal.ofReal t < Mn x}, g x ∂Λ) *
                  ENNReal.ofReal (t ^ (s' - 2)) := mul_le_mul_left (hweak_Mn t ht0) _
            _ = ∫⁻ x, F (t, x) ∂Λ := by rw [hF_slice t, mul_comm]
      _ = ENNReal.ofReal s' * ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), F (t, x)) ∂Λ := by
          rw [lintegral_lintegral_swap (f := fun t x ↦ F (t, x)) hF_meas.aemeasurable]
      _ = ENNReal.ofReal s' *
            ∫⁻ x, ENNReal.ofReal (1 / (s' - 1)) * (g x * Mn x ^ (s' - 1)) ∂Λ := by
          congr 1
          exact lintegral_congr hF_inner
      _ = ENNReal.ofReal (s' / (s' - 1)) * ∫⁻ x, g x * Mn x ^ (s' - 1) ∂Λ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
            ← ENNReal.ofReal_mul hs0.le, show s' * (1 / (s' - 1)) = s' / (s' - 1) by ring]
  let s : ℝ := s' / (s' - 1)
  have hs_conj : s'.HolderConjugate s := by
    rw [Real.holderConjugate_iff]
    refine ⟨hs', ?_⟩
    dsimp only [s]
    field_simp [hs0.ne', hs1.ne']
    ring
  have hholder : ∫⁻ x, g x * Mn x ^ (s' - 1) ∂Λ ≤
      (∫⁻ x, g x ^ s' ∂Λ) ^ (1 / s') * I ^ (1 / s) := by
    have hpow_eq : (fun x ↦ (Mn x ^ (s' - 1)) ^ s) = fun x ↦ Mn x ^ s' := by
      ext x
      rw [← ENNReal.rpow_mul]
      congr 1
      dsimp only [s]
      field_simp [hs1.ne']
    have h0 := ENNReal.lintegral_mul_le_Lp_mul_Lq Λ hs_conj hg.aemeasurable
      (hMn_meas.pow_const (s' - 1)).aemeasurable
    simpa only [Pi.mul_apply, hpow_eq] using h0
  have hI_self : I ≤
      (ENNReal.ofReal s * (∫⁻ x, g x ^ s' ∂Λ) ^ (1 / s')) * I ^ (1 / s) := by
    calc I ≤ ENNReal.ofReal s * ∫⁻ x, g x * Mn x ^ (s' - 1) ∂Λ := hI_le_holder
      _ ≤ ENNReal.ofReal s * ((∫⁻ x, g x ^ s' ∂Λ) ^ (1 / s') * I ^ (1 / s)) :=
          mul_le_mul_right hholder _
      _ = _ := by ring
  have hs_pos : 0 < s := div_pos hs0 hs1
  have hIs_pos : 0 < I ^ (1 / s) := ENNReal.rpow_pos (pos_iff_ne_zero.mpr hI0) hI_fin.ne
  have hIs_top : I ^ (1 / s) ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg (div_nonneg zero_le_one hs_pos.le) hI_fin.ne).ne
  have hI_split : I ^ (1 / s') * I ^ (1 / s) = I := by
    rw [← ENNReal.rpow_add _ _ hI0 hI_fin.ne, one_div, one_div, hs_conj.inv_add_inv_eq_one,
      ENNReal.rpow_one]
  have hI_div : I ^ (1 / s') ≤ ENNReal.ofReal s * (∫⁻ x, g x ^ s' ∂Λ) ^ (1 / s') := by
    calc I ^ (1 / s') = (I ^ (1 / s') * I ^ (1 / s)) * (I ^ (1 / s))⁻¹ := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hIs_pos.ne' hIs_top, mul_one]
      _ = I * (I ^ (1 / s))⁻¹ := by rw [hI_split]
      _ ≤ ((ENNReal.ofReal s * (∫⁻ x, g x ^ s' ∂Λ) ^ (1 / s')) * I ^ (1 / s)) *
            (I ^ (1 / s))⁻¹ := mul_le_mul_left hI_self _
      _ = ENNReal.ofReal s * (∫⁻ x, g x ^ s' ∂Λ) ^ (1 / s') := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hIs_pos.ne' hIs_top, mul_one]
  calc I = (I ^ (1 / s')) ^ s' := by
        rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hs0.ne', ENNReal.rpow_one]
    _ ≤ (ENNReal.ofReal s * (∫⁻ x, g x ^ s' ∂Λ) ^ (1 / s')) ^ s' :=
        ENNReal.rpow_le_rpow hI_div hs0.le
    _ = ENNReal.ofReal (s ^ s') * ∫⁻ x, g x ^ s' ∂Λ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le,
          ENNReal.ofReal_rpow_of_nonneg hs_pos.le hs0.le, ← ENNReal.rpow_mul, one_div,
          inv_mul_cancel₀ hs0.ne', ENNReal.rpow_one]

/-- Doob's $L^{s'}(\Lambda)$ dyadic martingale maximal inequality for `dyadicMartingaleMax`
with sharp constant `(s' / (s' - 1)) ^ s'` (`1 < s'`) and any finite measure `Λ`. -/
theorem dyadicMartingaleMax_lp_le {N : ℕ} (e : Fin N → Fin 3) (k₀ : ℤ)
    (Λ : Measure (EuclideanSpace ℝ (Fin N))) [IsFiniteMeasure Λ] {s' : ℝ} (hs' : 1 < s')
    {g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, dyadicMartingaleMax e k₀ Λ g x ^ s' ∂Λ ≤
      ENNReal.ofReal ((s' / (s' - 1)) ^ s') * ∫⁻ x, g x ^ s' ∂Λ := by
  have hs0 : 0 < s' := zero_lt_one.trans hs'
  let M : EuclideanSpace ℝ (Fin N) → ℝ≥0∞ := dyadicMartingaleMax e k₀ Λ g
  let Mn : ℕ → EuclideanSpace ℝ (Fin N) → ℝ≥0∞ :=
    fun n x ↦ min (M x) (ENNReal.ofReal ((n : ℝ) + 1))
  have hmono : Monotone fun n : ℕ ↦ fun x ↦ Mn n x ^ s' := by
    intro n₁ n₂ hn x
    refine ENNReal.rpow_le_rpow (min_le_min le_rfl (ENNReal.ofReal_le_ofReal ?_)) hs0.le
    exact add_le_add_left (by exact_mod_cast hn) 1
  have hsup : (fun x ↦ M x ^ s') = fun x ↦ ⨆ n : ℕ, Mn n x ^ s' := by
    ext x
    refine le_antisymm ?_ (iSup_le fun n ↦ ENNReal.rpow_le_rpow (min_le_left _ _) hs0.le)
    rcases eq_or_ne (M x) ∞ with htop | htop
    · rw [htop, ENNReal.top_rpow_of_pos hs0, top_le_iff, eq_top_iff]
      refine le_iSup_iff.mpr fun b hb ↦ ?_
      by_contra hlt
      rw [not_le] at hlt
      lift b to ℝ≥0 using hlt.ne
      obtain ⟨n, hn⟩ := exists_nat_gt ((b : ℝ) ^ (1 / s'))
      have hpow : (b : ℝ≥0∞) < Mn n x ^ s' := by
        simp only [Mn, htop, min_eq_right le_top, ← ENNReal.ofReal_coe_nnreal]
        rw [ENNReal.ofReal_rpow_of_pos (by positivity),
          ENNReal.ofReal_lt_ofReal_iff (by positivity)]
        have hb0 : 0 ≤ (b : ℝ) := b.coe_nonneg
        calc (b : ℝ) = ((b : ℝ) ^ (1 / s')) ^ s' := by
              rw [← Real.rpow_mul hb0, one_div, inv_mul_cancel₀ hs0.ne', Real.rpow_one]
          _ < ((n : ℝ) + 1) ^ s' :=
              Real.rpow_lt_rpow (by positivity) (hn.trans (by linarith)) hs0
      exact not_lt_of_ge (hb n) hpow
    · obtain ⟨n, hn⟩ := exists_nat_gt (M x).toReal
      have hMn_eq : Mn n x = M x := by
        refine min_eq_left ?_
        calc M x = ENNReal.ofReal (M x).toReal := (ENNReal.ofReal_toReal htop).symm
          _ ≤ ENNReal.ofReal ((n : ℝ) + 1) := ENNReal.ofReal_le_ofReal (by linarith)
      exact le_iSup_of_le n (by rw [hMn_eq])
  rw [show (fun x ↦ dyadicMartingaleMax e k₀ Λ g x ^ s') = fun x ↦ M x ^ s' from rfl, hsup,
    lintegral_iSup (fun n ↦
      ((measurable_dyadicMartingaleMax e k₀ Λ g).min measurable_const).pow_const s') hmono]
  exact iSup_le fun n ↦ dyadicMartingaleMax_lp_trunc_le e k₀ Λ hs' hg n

end DoobInequality

/-! ### 3. Multi-Grid Domination of `fracMaxTrunc` -/

section MultiGridDomination

/-- Pointwise multi-grid domination of the $R$-truncated continuous fractional maximal operator
`fracMaxTrunc p R ν x` by the $3^N$ shifted-dyadic fractional maximal operators
`dyadicFracMax e p R' ν x`, whenever `p ≤ N` and `6 * R ≤ R'`. -/
theorem fracMaxTrunc_le_sum_dyadicFracMax {N : ℕ} {p R R' : ℝ} (hpN : p ≤ (N : ℝ))
    (hR : 6 * R ≤ R') (ν : Measure (EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) :
    fracMaxTrunc p R ν x ≤
      ENNReal.ofReal ((6 : ℝ) ^ ((N : ℝ) - p)) *
        ∑ e : Fin N → Fin 3, dyadicFracMax e p R' ν x := by
  rw [fracMaxTrunc_def]
  refine iSup₂_le fun t ht ↦ ?_
  obtain ⟨ht0, htR⟩ := ht
  obtain ⟨e, k, m, _, h2k_lt, hball⟩ := exists_shiftedDyadicCube_ball_subset x ht0
  have hm : m = shiftedDyadicIndex e k x :=
    (mem_shiftedDyadicCube.1 (hball (Metric.mem_ball_self ht0))).symm
  rw [hm] at hball
  have hk_le : (2 : ℝ) ^ k ≤ R' :=
    (h2k_lt.le.trans (mul_le_mul_of_nonneg_left htR (by norm_num))).trans hR
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  have hpow_le : t ^ (p - (N : ℝ)) ≤
      (6 : ℝ) ^ ((N : ℝ) - p) * ((2 : ℝ) ^ k) ^ (p - (N : ℝ)) := by
    have h6t : (6 : ℝ)⁻¹ * (2 : ℝ) ^ k ≤ t := by linarith
    calc t ^ (p - (N : ℝ))
        ≤ ((6 : ℝ)⁻¹ * (2 : ℝ) ^ k) ^ (p - (N : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h6t (sub_nonpos.mpr hpN)
      _ = (6 : ℝ) ^ ((N : ℝ) - p) * ((2 : ℝ) ^ k) ^ (p - (N : ℝ)) := by
          rw [Real.mul_rpow (by positivity) h2k_pos.le, Real.inv_rpow (by norm_num),
            ← Real.rpow_neg (by norm_num), neg_sub]
  calc ENNReal.ofReal (t ^ (p - (N : ℝ))) * ν (Metric.ball x t)
      ≤ ENNReal.ofReal ((6 : ℝ) ^ ((N : ℝ) - p) * ((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
          ν (shiftedDyadicCube e k (shiftedDyadicIndex e k x)) := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal hpow_le) (measure_mono hball)
    _ = ENNReal.ofReal ((6 : ℝ) ^ ((N : ℝ) - p)) *
          (ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
            ν (shiftedDyadicCube e k (shiftedDyadicIndex e k x))) := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _), mul_assoc]
    _ ≤ ENNReal.ofReal ((6 : ℝ) ^ ((N : ℝ) - p)) * dyadicFracMax e p R' ν x := by
        gcongr
        rw [dyadicFracMax_def]
        exact le_iSup₂_of_le k hk_le le_rfl
    _ ≤ ENNReal.ofReal ((6 : ℝ) ^ ((N : ℝ) - p)) *
          ∑ e' : Fin N → Fin 3, dyadicFracMax e' p R' ν x := by
        gcongr
        exact Finset.single_le_sum (f := fun e' ↦ dyadicFracMax e' p R' ν x)
          (fun _ _ ↦ zero_le) (Finset.mem_univ e)

/-- Pointwise domination of `dyadicFracMax e p R ν x` by `dyadicRieszPotential e p R ν x` on
any single shifted dyadic grid `e`. -/
theorem dyadicFracMax_le_dyadicRieszPotential {N : ℕ} (e : Fin N → Fin 3) (p R : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) :
    dyadicFracMax e p R ν x ≤ dyadicRieszPotential e p R ν x := by
  rw [dyadicFracMax_def, dyadicRieszPotential_def]
  refine iSup₂_le fun k hk ↦ ?_
  calc ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
        ν (shiftedDyadicCube e k (shiftedDyadicIndex e k x))
      = if (2 : ℝ) ^ k ≤ R then
          ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
            ν (shiftedDyadicCube e k (shiftedDyadicIndex e k x))
        else 0 := (ite_eq_left_iff.mpr fun h ↦ absurd hk h).symm
    _ ≤ ∑' j : ℤ, if (2 : ℝ) ^ j ≤ R then
          ENNReal.ofReal (((2 : ℝ) ^ j) ^ (p - (N : ℝ))) *
            ν (shiftedDyadicCube e j (shiftedDyadicIndex e j x))
        else 0 :=
        le_tsum (fun j ↦ if (2 : ℝ) ^ j ≤ R then
          ENNReal.ofReal (((2 : ℝ) ^ j) ^ (p - (N : ℝ))) *
            ν (shiftedDyadicCube e j (shiftedDyadicIndex e j x))
        else 0) k

/-- Pointwise multi-grid domination of `fracMaxTrunc p R ν x` by the $3^N$ shifted-dyadic
Riesz potentials `dyadicRieszPotential e p R' ν x`, whenever `p ≤ N` and `6 * R ≤ R'`. -/
theorem fracMaxTrunc_le_sum_dyadicRieszPotential {N : ℕ} {p R R' : ℝ} (hpN : p ≤ (N : ℝ))
    (hR : 6 * R ≤ R') (ν : Measure (EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) :
    fracMaxTrunc p R ν x ≤
      ENNReal.ofReal ((6 : ℝ) ^ ((N : ℝ) - p)) *
        ∑ e : Fin N → Fin 3, dyadicRieszPotential e p R' ν x :=
  (fracMaxTrunc_le_sum_dyadicFracMax hpN hR ν x).trans
    (mul_le_mul_right (Finset.sum_le_sum fun e _ ↦
      dyadicFracMax_le_dyadicRieszPotential e p R' ν x) _)

end MultiGridDomination

/-! ### 4. Active Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 3)` -/

section Witness

/-- Active non-vacuity witness on `EuclideanSpace ℝ (Fin 3)` with
`Λ = volume.restrict (Metric.ball 0 1)`, `k₀ = 0`, `s' = 2`, and
`g = (Metric.ball 0 (1 / 2)).indicator 1`: the $L^2(\Lambda)$ integral of
`dyadicMartingaleMax 0 0 Λ g` is strictly positive and finite. -/
theorem dyadicMartingaleMax_witness_fin3 :
    let E3 := EuclideanSpace ℝ (Fin 3)
    let Λ : Measure E3 := volume.restrict (Metric.ball (0 : E3) 1)
    let g : E3 → ℝ≥0∞ := (Metric.ball (0 : E3) (1 / 2)).indicator 1
    0 < ∫⁻ x, dyadicMartingaleMax (0 : Fin 3 → Fin 3) 0 Λ g x ^ (2 : ℝ) ∂Λ ∧
      ∫⁻ x, dyadicMartingaleMax (0 : Fin 3 → Fin 3) 0 Λ g x ^ (2 : ℝ) ∂Λ < ⊤ := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let Λ : Measure E3 := volume.restrict (Metric.ball (0 : E3) 1)
  let g : E3 → ℝ≥0∞ := (Metric.ball (0 : E3) (1 / 2)).indicator 1
  have hΛ_fin : IsFiniteMeasure Λ := ⟨by simpa [Λ] using measure_ball_lt_top⟩
  have hg_meas : Measurable g := measurable_const.indicator measurableSet_ball
  have hpos : 0 < ∫⁻ x, dyadicMartingaleMax (0 : Fin 3 → Fin 3) 0 Λ g x ^ (2 : ℝ) ∂Λ := by
    let r₀ : ℝ := 1 / 2 - Real.sqrt 3 / 4
    have hsqrt3 : Real.sqrt 3 < 2 := by
      rw [← Real.sqrt_sq zero_le_two]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hr₀ : 0 < r₀ := by simp only [r₀]; linarith
    have hcube_sub : ∀ x ∈ Metric.ball (0 : E3) r₀,
        shiftedDyadicCube (0 : Fin 3 → Fin 3) (-2)
          (shiftedDyadicIndex (0 : Fin 3 → Fin 3) (-2) x) ⊆ Metric.ball (0 : E3) (1 / 2) := by
      intro x hx y hy
      have hyx := Metric.mem_closedBall.mp
        (shiftedDyadicCube_subset_closedBall (mem_shiftedDyadicCube_self 0 (-2) x) hy)
      have hx0 := Metric.mem_ball.mp hx
      rw [Metric.mem_ball]
      have h2m2 : Real.sqrt (3 : ℕ) * (2 : ℝ) ^ (-2 : ℤ) = Real.sqrt 3 / 4 := by
        norm_num
        ring
      calc dist y 0 ≤ dist y x + dist x 0 := dist_triangle y x 0
        _ ≤ Real.sqrt (3 : ℕ) * (2 : ℝ) ^ (-2 : ℤ) + dist x 0 := add_le_add hyx le_rfl
        _ < Real.sqrt 3 / 4 + r₀ := by rw [h2m2]; linarith
        _ = 1 / 2 := by simp only [r₀]; ring
    have hpt : ∀ x ∈ Metric.ball (0 : E3) r₀,
        1 ≤ dyadicMartingaleMax (0 : Fin 3 → Fin 3) 0 Λ g x := by
      intro x hx
      set Q := shiftedDyadicCube (0 : Fin 3 → Fin 3) (-2)
        (shiftedDyadicIndex (0 : Fin 3 → Fin 3) (-2) x)
      have hQ_half : Q ⊆ Metric.ball (0 : E3) (1 / 2) := hcube_sub x hx
      have hQ_one : Q ⊆ Metric.ball (0 : E3) 1 :=
        hQ_half.trans (Metric.ball_subset_ball (by norm_num))
      have hΛQ : Λ Q = volume Q := by
        rw [Measure.restrict_apply (measurableSet_shiftedDyadicCube 0 (-2) _),
          Set.inter_eq_left.mpr hQ_one]
      have hQ_pos : 0 < Λ Q := hΛQ ▸ volume_shiftedDyadicCube_pos 0 (-2) _
      have hQ_top : Λ Q ≠ ∞ := hΛQ ▸ volume_shiftedDyadicCube_ne_top 0 (-2) _
      have hint_eq : ∫⁻ y in Q, g y ∂Λ = Λ Q := by
        have hcongr : ∀ y ∈ Q, g y = 1 := fun y hy ↦
          Set.indicator_of_mem (hQ_half hy) _
        rw [setLIntegral_congr_fun (measurableSet_shiftedDyadicCube 0 (-2) _) hcongr,
          setLIntegral_const, one_mul]
      rw [dyadicMartingaleMax_def]
      refine le_iSup₂_of_le (-2 : ℤ) (by norm_num) ?_
      rw [hint_eq, ENNReal.div_self hQ_pos.ne' hQ_top]
    have hr₀_sub : Metric.ball (0 : E3) r₀ ⊆ Metric.ball (0 : E3) 1 :=
      Metric.ball_subset_ball (by simp only [r₀]; linarith [Real.sqrt_nonneg 3])
    have hball_pos : 0 < Λ (Metric.ball (0 : E3) r₀) := by
      rw [Measure.restrict_apply measurableSet_ball, Set.inter_eq_left.mpr hr₀_sub]
      exact measure_ball_pos volume 0 hr₀
    calc 0 < Λ (Metric.ball (0 : E3) r₀) := hball_pos
      _ = ∫⁻ _x in Metric.ball (0 : E3) r₀, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂Λ := by
          simp
      _ ≤ ∫⁻ x in Metric.ball (0 : E3) r₀,
            dyadicMartingaleMax (0 : Fin 3 → Fin 3) 0 Λ g x ^ (2 : ℝ) ∂Λ :=
          setLIntegral_mono' measurableSet_ball fun x hx ↦
            ENNReal.rpow_le_rpow (hpt x hx) zero_le_two
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hfin : ∫⁻ x, dyadicMartingaleMax (0 : Fin 3 → Fin 3) 0 Λ g x ^ (2 : ℝ) ∂Λ < ⊤ := by
    have hlp :=
      dyadicMartingaleMax_lp_le (0 : Fin 3 → Fin 3) 0 Λ (by norm_num : (1 : ℝ) < 2) hg_meas
    have hg_fin : ∫⁻ x, g x ^ (2 : ℝ) ∂Λ < ⊤ := by
      have hg_le : ∀ x, g x ^ (2 : ℝ) ≤ 1 := fun x ↦ by
        have h1 : g x ≤ 1 := Set.indicator_le_self' (fun _ _ ↦ zero_le) x
        simpa using ENNReal.rpow_le_rpow h1 zero_le_two
      calc ∫⁻ x, g x ^ (2 : ℝ) ∂Λ ≤ ∫⁻ _x, (1 : ℝ≥0∞) ∂Λ := lintegral_mono hg_le
        _ = Λ Set.univ := by simp
        _ < ⊤ := measure_lt_top Λ Set.univ
    exact hlp.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg_fin)
  exact ⟨hpos, hfin⟩

end Witness

end TauCeti.PDE
