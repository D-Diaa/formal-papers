/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Dyadic Space-Time Box-Averaging Approximation on `(0, T] × ℝ`

Provides the dyadic space-time grid `(dyadicTime T n, spatialBoxLeft n / spatialBoxRight n)`,
box sets `boxSet T n k j`, elementary spatial box indicators `spatialBoxInd`, and deterministic
backward-time box-averaging approximation `detBoxApprox T n ψ` on `posHalfLineSpaceTimeMeasure`,
including `L²` contractivity (`eLpNorm_detBoxApprox_le`) and `L²` convergence
(`tendsto_eLpNorm_detBoxApprox`) for functions supported on `(0, T] × ℝ`.

## Main declarations

* `ProbabilityTheory.SheCore.dyadicTime`, `ProbabilityTheory.SheCore.spatialBoxInd`,
  `ProbabilityTheory.SheCore.boxSet`, `ProbabilityTheory.SheCore.boxArea`
* `ProbabilityTheory.SheCore.detBoxAvg`, `ProbabilityTheory.SheCore.detBoxApprox`
* `ProbabilityTheory.SheCore.enorm_boxAvg_sq_le`
* `ProbabilityTheory.SheCore.eLpNorm_detBoxApprox_le`
* `ProbabilityTheory.SheCore.tendsto_eLpNorm_detBoxApprox`
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal BigOperators

namespace ProbabilityTheory.SheCore

private lemma ioc_subset_ioi {a b : ℝ} (ha : 0 ≤ a) : Ioc a b ⊆ Ioi 0 :=
  fun _ hz ↦ ha.trans_lt hz.1

lemma posHalfLineSpaceTimeMeasure_eq_restrict :
    posHalfLineSpaceTimeMeasure =
      (volume : Measure (ℝ × ℝ)).restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
  rw [posHalfLineSpaceTimeMeasure_def, Measure.volume_eq_prod ℝ ℝ,
    ← Measure.restrict_prod_eq_prod_univ]

lemma posHalfLineSpaceTimeMeasure_le_volume :
    posHalfLineSpaceTimeMeasure ≤ (volume : Measure (ℝ × ℝ)) := by
  rw [posHalfLineSpaceTimeMeasure_eq_restrict]; exact Measure.restrict_le_self

lemma enorm_boxAvg_sq_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {B : Set α} {f : α → ℝ} (hf : AEMeasurable f (ν.restrict B))
    (hB_pos : 0 < (ν B).toReal) (hB_fin : ν B ≠ ∞) :
    ν B * ‖(ν B).toReal⁻¹ * ∫ z in B, f z ∂ν‖ₑ ^ 2 ≤ ∫⁻ z in B, ‖f z‖ₑ ^ 2 ∂ν := by
  have hB_ne0 : ν B ≠ 0 := fun h0 ↦ by simp [h0] at hB_pos
  have hinv_eq : ENNReal.ofReal (ν B).toReal⁻¹ = (ν B)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hB_pos, ENNReal.ofReal_toReal hB_fin]
  have hstep1 : ‖(ν B).toReal⁻¹ * ∫ z in B, f z ∂ν‖ₑ ≤
      (ν B)⁻¹ * ∫⁻ z in B, ‖f z‖ₑ ∂ν := by
    rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr hB_pos.le),
      ENNReal.ofReal_mul (inv_nonneg.mpr hB_pos.le), hinv_eq]
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    simpa only [← Real.eNorm_eq_ofReal_abs] using
      eNorm_integral_le_lintegral_eNorm (f := f) (μ := ν.restrict B)
  have hcs : (∫⁻ z in B, ‖f z‖ₑ ∂ν) ^ 2 ≤ ν B * ∫⁻ z in B, ‖f z‖ₑ ^ 2 ∂ν := by
    have hho := ENNReal.lintegral_mul_le_Lp_mul_Lq (ν.restrict B)
      (Real.HolderConjugate.conjExponent (by norm_num : (1 : ℝ) < 2))
      (aemeasurable_const (b := (1 : ℝ≥0∞))) hf.eNorm
    have hconj : (2 : ℝ).conjExponent = 2 := by norm_num [Real.conjExponent]
    rw [hconj] at hho
    simp only [Pi.mul_apply, one_mul, lintegral_const, Measure.restrict_apply_univ,
      ENNReal.rpow_two] at hho
    have hpow := ENNReal.rpow_le_rpow hho (by norm_num : (0 : ℝ) ≤ 2)
    rw [ENNReal.rpow_two, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one, ENNReal.rpow_one,
      one_pow, one_mul] at hpow
    exact hpow
  calc ν B * ‖(ν B).toReal⁻¹ * ∫ z in B, f z ∂ν‖ₑ ^ 2
      ≤ ν B * ((ν B)⁻¹ * ∫⁻ z in B, ‖f z‖ₑ ∂ν) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left' hstep1 2) bot_le
    _ = (ν B * (ν B)⁻¹) * (ν B)⁻¹ * (∫⁻ z in B, ‖f z‖ₑ ∂ν) ^ 2 := by ring
    _ = (ν B)⁻¹ * (∫⁻ z in B, ‖f z‖ₑ ∂ν) ^ 2 := by
        rw [ENNReal.mul_inv_cancel hB_ne0 hB_fin, one_mul]
    _ ≤ (ν B)⁻¹ * (ν B * ∫⁻ z in B, ‖f z‖ₑ ^ 2 ∂ν) := mul_le_mul_of_nonneg_left hcs bot_le
    _ = ((ν B)⁻¹ * ν B) * ∫⁻ z in B, ‖f z‖ₑ ^ 2 ∂ν := by ring
    _ = ∫⁻ z in B, ‖f z‖ₑ ^ 2 ∂ν := by
        rw [ENNReal.inv_mul_cancel hB_ne0 hB_fin, one_mul]

/-- Dyadic time-grid node $t_k = k T / 2^n$ on $[0, T]$. -/
noncomputable def dyadicTime (T : ℝ) (n : ℕ) (k : Fin (2 ^ n + 1)) : ℝ :=
  (k : ℝ) * T / (2 ^ n : ℝ)

@[simp] lemma dyadicTime_def (T : ℝ) (n : ℕ) (k : Fin (2 ^ n + 1)) :
    dyadicTime T n k = (k : ℝ) * T / (2 ^ n : ℝ) := rfl

lemma dyadicTime_nonneg {T : ℝ} (hT : 0 ≤ T) (n : ℕ) (k : Fin (2 ^ n + 1)) :
    0 ≤ dyadicTime T n k := by dsimp [dyadicTime]; positivity

lemma dyadicTime_mono {T : ℝ} (hT : 0 ≤ T) (n : ℕ) : Monotone (dyadicTime T n) :=
  fun _ _ hij ↦ div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hT) (by positivity)

lemma dyadicTime_last (T : ℝ) (n : ℕ) : dyadicTime T n (Fin.last (2 ^ n)) = T := by
  simp only [dyadicTime, Fin.val_last, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_div_cancel_left₀ T (by positivity)]

lemma dyadicTime_le {T : ℝ} (hT : 0 ≤ T) (n : ℕ) (k : Fin (2 ^ n + 1)) :
    dyadicTime T n k ≤ T :=
  (dyadicTime_mono hT n (Fin.le_last k)).trans_eq (dyadicTime_last T n)

lemma dyadicTime_sub_succ (T : ℝ) (n : ℕ) (k : Fin (2 ^ n)) :
    dyadicTime T n k.succ - dyadicTime T n k.castSucc = T / (2 ^ n : ℝ) := by
  simp only [dyadicTime, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring

lemma dyadicTime_prev_succ (T : ℝ) (n : ℕ) {k : Fin (2 ^ n)} (hk : 0 < (k : ℕ)) :
    dyadicTime T n (⟨(k : ℕ) - 1, by omega⟩ : Fin (2 ^ n)).succ =
      dyadicTime T n k.castSucc := by
  simp only [dyadicTime, Fin.val_succ, Fin.val_castSucc]
  congr 2; exact_mod_cast Nat.sub_add_cancel hk

/-- Left endpoint $-n + j / 2^n$ of the $j$-th dyadic spatial box in $(-n, n]$. -/
noncomputable def spatialBoxLeft (n : ℕ) (j : Fin (2 * n * 2 ^ n)) : ℝ :=
  -(n : ℝ) + (j : ℝ) / (2 ^ n : ℝ)

@[simp] lemma spatialBoxLeft_def (n : ℕ) (j : Fin (2 * n * 2 ^ n)) :
    spatialBoxLeft n j = -(n : ℝ) + (j : ℝ) / (2 ^ n : ℝ) := rfl

/-- Right endpoint $-n + (j + 1) / 2^n$ of the $j$-th dyadic spatial box in $(-n, n]$. -/
noncomputable def spatialBoxRight (n : ℕ) (j : Fin (2 * n * 2 ^ n)) : ℝ :=
  -(n : ℝ) + ((j : ℝ) + 1) / (2 ^ n : ℝ)

@[simp] lemma spatialBoxRight_def (n : ℕ) (j : Fin (2 * n * 2 ^ n)) :
    spatialBoxRight n j = -(n : ℝ) + ((j : ℝ) + 1) / (2 ^ n : ℝ) := rfl

lemma spatialBox_width (n : ℕ) (j : Fin (2 * n * 2 ^ n)) :
    spatialBoxRight n j - spatialBoxLeft n j = (2 ^ n : ℝ)⁻¹ := by
  simp only [spatialBoxLeft, spatialBoxRight]; ring

/-- Indicator function of the $j$-th dyadic spatial half-open interval. -/
noncomputable def spatialBoxInd (n : ℕ) (j : Fin (2 * n * 2 ^ n)) (x : ℝ) : ℝ :=
  if spatialBoxLeft n j < x ∧ x ≤ spatialBoxRight n j then 1 else 0

lemma spatialBoxInd_of_mem {n : ℕ} {j : Fin (2 * n * 2 ^ n)} {x : ℝ}
    (hx : spatialBoxLeft n j < x ∧ x ≤ spatialBoxRight n j) :
    spatialBoxInd n j x = 1 := ite_eq_left hx

lemma spatialBoxInd_of_notMem {n : ℕ} {j : Fin (2 * n * 2 ^ n)} {x : ℝ}
    (hx : ¬ (spatialBoxLeft n j < x ∧ x ≤ spatialBoxRight n j)) :
    spatialBoxInd n j x = 0 := ite_eq_right hx

lemma memLp_spatialBoxInd (n : ℕ) (j : Fin (2 * n * 2 ^ n)) :
    MemLp (spatialBoxInd n j) 2 (volume : Measure ℝ) := by
  have hsub : spatialBoxInd n j =
      (Ioc (spatialBoxLeft n j) (spatialBoxRight n j)).indicator fun _ ↦ (1 : ℝ) := by
    ext x; by_cases hx : spatialBoxLeft n j < x ∧ x ≤ spatialBoxRight n j
    · rw [spatialBoxInd_of_mem hx, indicator_of_mem (mem_Ioc.mpr hx)]
    · rw [spatialBoxInd_of_notMem hx, indicator_of_notMem (by rwa [mem_Ioc])]
  rw [hsub]
  refine memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet 1 (Or.inr ?_)
  rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne

lemma spatialBoxInd_disj (n : ℕ) {j₁ j₂ : Fin (2 * n * 2 ^ n)} (hne : j₁ ≠ j₂) (x : ℝ) :
    spatialBoxInd n j₁ x * spatialBoxInd n j₂ x = 0 := by
  have h2 : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  by_cases h1 : spatialBoxLeft n j₁ < x ∧ x ≤ spatialBoxRight n j₁
  · have h2' : ¬ (spatialBoxLeft n j₂ < x ∧ x ≤ spatialBoxRight n j₂) := by
      intro h2'; rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hnat : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        have hdiv : ((j₁ : ℝ) + 1) / (2 ^ n : ℝ) ≤ (j₂ : ℝ) / (2 ^ n : ℝ) :=
          div_le_div_of_nonneg_right hnat h2.le
        simp only [spatialBoxRight_def, spatialBoxLeft_def] at h1 h2'; linarith
      · have hnat : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        have hdiv : ((j₂ : ℝ) + 1) / (2 ^ n : ℝ) ≤ (j₁ : ℝ) / (2 ^ n : ℝ) :=
          div_le_div_of_nonneg_right hnat h2.le
        simp only [spatialBoxRight_def, spatialBoxLeft_def] at h1 h2'; linarith
    simp [spatialBoxInd_of_notMem h2']
  · simp [spatialBoxInd_of_notMem h1]

lemma spatialBox_pairwiseDisjoint (n : ℕ) :
    (univ : Set (Fin (2 * n * 2 ^ n))).PairwiseDisjoint
      fun j ↦ Ioc (spatialBoxLeft n j) (spatialBoxRight n j) := by
  intro j₁ _ j₂ _ hne
  change Disjoint _ _; rw [Set.disjoint_left]; intro x h1 h2
  have h0 := spatialBoxInd_disj n hne x
  rw [spatialBoxInd_of_mem h1, spatialBoxInd_of_mem h2, mul_one] at h0
  exact one_ne_zero h0

lemma dyadicTime_pairwiseDisjoint {T : ℝ} (hT : 0 ≤ T) (n : ℕ) :
    (univ : Set (Fin (2 ^ n))).PairwiseDisjoint
      fun k ↦ Ioc (dyadicTime T n k.castSucc) (dyadicTime T n k.succ) := by
  intro k₁ _ k₂ _ hne
  change Disjoint _ _; rw [Set.disjoint_left]; intro s h1 h2
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := dyadicTime_mono hT n (Fin.succ_le_castSucc_iff.mpr hlt); linarith [h1.2, h2.1]
  · have := dyadicTime_mono hT n (Fin.succ_le_castSucc_iff.mpr hlt); linarith [h2.2, h1.1]

lemma iUnion_spatialBox (n : ℕ) :
    ⋃ j : Fin (2 * n * 2 ^ n), Ioc (spatialBoxLeft n j) (spatialBoxRight n j) =
      Ioc (-(n : ℝ)) (n : ℝ) := by
  refine subset_antisymm (iUnion_subset fun j x hx ↦ ?_) ?_
  · refine ⟨lt_of_le_of_lt ?_ hx.1, hx.2.trans ?_⟩
    · simp only [spatialBoxLeft]
      exact le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (by positivity))
    · simp only [spatialBoxRight]
      have hj : ((j : ℝ) + 1) / (2 ^ n : ℝ) ≤ 2 * (n : ℝ) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)]
        have h1 : (j : ℝ) + 1 ≤ 2 * (n : ℝ) * (2 ^ n : ℝ) := by exact_mod_cast j.isLt
        linarith
      linarith
  · intro x ⟨hx1, hx2⟩
    have hpos : 0 < (x + (n : ℝ)) * (2 ^ n : ℝ) := mul_pos (by linarith) (by positivity)
    let m : ℕ := Nat.ceil ((x + (n : ℝ)) * (2 ^ n : ℝ)) - 1
    have hceil_pos : 1 ≤ Nat.ceil ((x + (n : ℝ)) * (2 ^ n : ℝ)) := Nat.ceil_pos.mpr hpos
    have hm_lt : m < 2 * n * 2 ^ n := by
      have hle : (x + (n : ℝ)) * (2 ^ n : ℝ) ≤ (2 * n * 2 ^ n : ℕ) := by
        have : x + (n : ℝ) ≤ 2 * (n : ℝ) := by linarith
        push_cast; nlinarith [show (0 : ℝ) < 2 ^ n by positivity]
      have hceil : Nat.ceil ((x + (n : ℝ)) * (2 ^ n : ℝ)) ≤ 2 * n * 2 ^ n := Nat.ceil_le.mpr hle
      dsimp [m]; omega
    refine mem_iUnion.mpr ⟨⟨m, hm_lt⟩, ?_, ?_⟩
    · have hlt_ceil : (m : ℝ) < (x + (n : ℝ)) * (2 ^ n : ℝ) :=
        Nat.lt_ceil.mp (show m < Nat.ceil ((x + (n : ℝ)) * (2 ^ n : ℝ)) by dsimp [m]; omega)
      have hdiv : (m : ℝ) / (2 ^ n : ℝ) < x + (n : ℝ) := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)]; exact hlt_ceil
      dsimp [spatialBoxLeft]; linarith
    · have hm_cast : (m : ℝ) + 1 = (Nat.ceil ((x + (n : ℝ)) * (2 ^ n : ℝ)) : ℝ) := by
        dsimp [m]; exact_mod_cast Nat.sub_add_cancel hceil_pos
      have hle_ceil : (x + (n : ℝ)) * (2 ^ n : ℝ) ≤ (m : ℝ) + 1 := by
        rw [hm_cast]; exact Nat.le_ceil _
      have hdiv : x + (n : ℝ) ≤ ((m : ℝ) + 1) / (2 ^ n : ℝ) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)]; exact hle_ceil
      dsimp [spatialBoxRight]; linarith

lemma iUnion_dyadicTime_pos {T : ℝ} (hT : 0 < T) (n : ℕ) :
    ⋃ (k : Fin (2 ^ n)) (_ : 0 < (k : ℕ)),
        Ioc (dyadicTime T n k.castSucc) (dyadicTime T n k.succ) =
      Ioc (T / (2 ^ n : ℝ)) T := by
  refine subset_antisymm ?_ ?_
  · refine iUnion₂_subset fun k hk s hs ↦ ⟨?_, hs.2.trans (dyadicTime_le hT.le n k.succ)⟩
    have h1 : T / (2 ^ n : ℝ) ≤ dyadicTime T n k.castSucc := by
      simp only [dyadicTime, Fin.val_castSucc]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    exact h1.trans_lt hs.1
  · intro s ⟨hs1, hs2⟩
    let c : ℕ := Nat.ceil (s * (2 ^ n : ℝ) / T)
    have hc_ge2 : 2 ≤ c := by
      have hgt1 : (1 : ℝ) < s * (2 ^ n : ℝ) / T := by
        rw [one_lt_div hT]; exact (div_lt_iff₀ (by positivity)).mp hs1
      have : 1 < c := Nat.lt_ceil.mpr (by simpa using hgt1)
      omega
    have hc_le : c ≤ 2 ^ n := Nat.ceil_le.mpr (by
      rw [div_le_iff₀ hT]; push_cast; nlinarith [show (0 : ℝ) < 2 ^ n by positivity])
    let m : ℕ := c - 1
    have hm_lt : m < 2 ^ n := by dsimp [m]; omega
    refine mem_iUnion₂.mpr ⟨⟨m, hm_lt⟩, by dsimp [m]; omega, ?_, ?_⟩
    · have hlt : (m : ℝ) < s * (2 ^ n : ℝ) / T :=
        Nat.lt_ceil.mp (show m < c by dsimp [m]; omega)
      simp only [dyadicTime, Fin.val_castSucc]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)]
      have := (lt_div_iff₀ hT).mp hlt; linarith
    · have hm_cast : (m : ℝ) + 1 = (c : ℝ) := by
        dsimp [m]; exact_mod_cast Nat.sub_add_cancel (by omega)
      have hle : s * (2 ^ n : ℝ) / T ≤ (m : ℝ) + 1 := by rw [hm_cast]; exact Nat.le_ceil _
      simp only [dyadicTime, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)]
      have := (div_le_iff₀ hT).mp hle; linarith

/-- Dyadic space-time box $(t_k, t_{k+1}] \times (x_j, x_{j+1}]$. -/
noncomputable def boxSet (T : ℝ) (n : ℕ) (k : Fin (2 ^ n)) (j : Fin (2 * n * 2 ^ n)) :
    Set (ℝ × ℝ) :=
  Ioc (dyadicTime T n k.castSucc) (dyadicTime T n k.succ) ×ˢ
    Ioc (spatialBoxLeft n j) (spatialBoxRight n j)

lemma measurableSet_boxSet (T : ℝ) (n : ℕ) (k : Fin (2 ^ n)) (j : Fin (2 * n * 2 ^ n)) :
    MeasurableSet (boxSet T n k j) :=
  measurableSet_Ioc.prod measurableSet_Ioc

/-- Area $(T / 2^n) \cdot 2^{-n}$ of each dyadic space-time box. -/
noncomputable def boxArea (T : ℝ) (n : ℕ) : ℝ :=
  (T / (2 ^ n : ℝ)) * (2 ^ n : ℝ)⁻¹

@[simp] lemma boxArea_def (T : ℝ) (n : ℕ) :
    boxArea T n = (T / (2 ^ n : ℝ)) * (2 ^ n : ℝ)⁻¹ := rfl

lemma boxArea_pos {T : ℝ} (hT : 0 < T) (n : ℕ) : 0 < boxArea T n := by
  dsimp [boxArea]; positivity

lemma measure_boxSet {T : ℝ} (hT : 0 ≤ T) (n : ℕ) (k : Fin (2 ^ n))
    (j : Fin (2 * n * 2 ^ n)) :
    posHalfLineSpaceTimeMeasure (boxSet T n k j) = ENNReal.ofReal (boxArea T n) := by
  rw [boxSet, posHalfLineSpaceTimeMeasure_def, Measure.prod_prod,
    Measure.restrict_apply measurableSet_Ioc,
    inter_eq_self_of_subset_left (ioc_subset_ioi (dyadicTime_nonneg hT n k.castSucc)),
    Real.volume_Ioc, Real.volume_Ioc, dyadicTime_sub_succ, spatialBox_width,
    ← ENNReal.ofReal_mul (by positivity), boxArea]

lemma boxSet_pairwiseDisjoint {T : ℝ} (hT : 0 ≤ T) (n : ℕ) :
    (univ : Set (Fin (2 ^ n) × Fin (2 * n * 2 ^ n))).PairwiseDisjoint
      fun p ↦ boxSet T n p.1 p.2 := by
  rintro ⟨k₁, j₁⟩ _ ⟨k₂, j₂⟩ _ hne
  change Disjoint (_ ×ˢ _) (_ ×ˢ _); rw [Set.disjoint_prod]
  by_cases hk : k₁ = k₂
  · right; exact spatialBox_pairwiseDisjoint n (mem_univ j₁) (mem_univ j₂)
      (fun hj ↦ hne (Prod.ext hk hj))
  · left; exact dyadicTime_pairwiseDisjoint hT n (mem_univ k₁) (mem_univ k₂) hk

/-- Sums an `ℝ≥0∞`-valued function over shifted dyadic boxes `0 < k` against the sum over all
boxes by shifting the time index backward by one. -/
lemma sum_shift_box_le (n : ℕ) (g : Fin (2 ^ n) × Fin (2 * n * 2 ^ n) → ℝ≥0∞) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin (2 ^ n) × Fin (2 * n * 2 ^ n) ↦ 0 < (p.1 : ℕ)),
        g (⟨(p.1 : ℕ) - 1, by omega⟩, p.2) ≤
      ∑ q : Fin (2 ^ n) × Fin (2 * n * 2 ^ n), g q := by
  let S := Finset.univ.filter (fun p : Fin (2 ^ n) × Fin (2 * n * 2 ^ n) ↦ 0 < (p.1 : ℕ))
  let prevMap : Fin (2 ^ n) × Fin (2 * n * 2 ^ n) → Fin (2 ^ n) × Fin (2 * n * 2 ^ n) :=
    fun p ↦ (⟨(p.1 : ℕ) - 1, by omega⟩, p.2)
  have hinj : Set.InjOn prevMap ↑S := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [S, Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hp₁ hp₂
    have h1 := congrArg (fun q : Fin (2 ^ n) × Fin (2 * n * 2 ^ n) ↦ (q.1 : ℕ)) heq
    have h2 : (prevMap p₁).2 = (prevMap p₂).2 := congrArg Prod.snd heq
    dsimp [prevMap] at h1 h2
    exact Prod.ext (Fin.ext (by omega)) h2
  change ∑ p ∈ S, g (prevMap p) ≤ ∑ q, g q
  rw [← Finset.sum_image hinj]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Average of a space-time function over a dyadic box `boxSet T n k j`. -/
noncomputable def detBoxAvg (T : ℝ) (n : ℕ) (k : Fin (2 ^ n)) (j : Fin (2 * n * 2 ^ n))
    (ψ : ℝ × ℝ → ℝ) : ℝ :=
  (boxArea T n)⁻¹ * ∫ z in boxSet T n k j, ψ z ∂posHalfLineSpaceTimeMeasure

lemma detBoxAvg_def (T : ℝ) (n : ℕ) (k : Fin (2 ^ n)) (j : Fin (2 * n * 2 ^ n))
    (ψ : ℝ × ℝ → ℝ) :
    detBoxAvg T n k j ψ =
      (boxArea T n)⁻¹ * ∫ z in boxSet T n k j, ψ z ∂posHalfLineSpaceTimeMeasure := rfl

/-- Backward-time shifted dyadic box approximation of a deterministic space-time function. -/
noncomputable def detBoxApprox (T : ℝ) (n : ℕ) (ψ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  ∑ p : Fin (2 ^ n) × Fin (2 * n * 2 ^ n),
    if hk : 0 < (p.1 : ℕ) then
      (boxSet T n p.1 p.2).indicator
        (fun _ ↦ detBoxAvg T n ⟨(p.1 : ℕ) - 1, by omega⟩ p.2 ψ) z
    else 0

lemma detBoxApprox_apply_of_mem {T : ℝ} (hT : 0 ≤ T) (n : ℕ) (ψ : ℝ × ℝ → ℝ)
    {k : Fin (2 ^ n)} (hk : 0 < (k : ℕ)) {j : Fin (2 * n * 2 ^ n)} {z : ℝ × ℝ}
    (hz : z ∈ boxSet T n k j) :
    detBoxApprox T n ψ z = detBoxAvg T n ⟨(k : ℕ) - 1, by omega⟩ j ψ := by
  rw [detBoxApprox, Finset.sum_eq_single (k, j)]
  · rw [dite_eq_left hk, indicator_of_mem hz]
  · intro p _ hne
    have hnot : z ∉ boxSet T n p.1 p.2 :=
      Set.disjoint_left.mp (boxSet_pairwiseDisjoint hT n (mem_univ (k, j)) (mem_univ p) hne.symm) hz
    split_ifs with hp
    · exact indicator_of_notMem hnot _
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

lemma detBoxApprox_apply_of_notMem (T : ℝ) (n : ℕ) (ψ : ℝ × ℝ → ℝ) {z : ℝ × ℝ}
    (hz : ∀ (k : Fin (2 ^ n)), 0 < (k : ℕ) → ∀ j : Fin (2 * n * 2 ^ n), z ∉ boxSet T n k j) :
    detBoxApprox T n ψ z = 0 := by
  rw [detBoxApprox]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  split_ifs with hp
  · exact indicator_of_notMem (hz p.1 hp p.2) _
  · rfl

lemma detBoxApprox_sub {T : ℝ} (hT : 0 < T) (n : ℕ) {ψ₁ ψ₂ : ℝ × ℝ → ℝ}
    (h1 : MemLp ψ₁ 2 posHalfLineSpaceTimeMeasure) (h2 : MemLp ψ₂ 2 posHalfLineSpaceTimeMeasure) :
    detBoxApprox T n (ψ₁ - ψ₂) = detBoxApprox T n ψ₁ - detBoxApprox T n ψ₂ := by
  ext z
  have hfin : ∀ k j, IsFiniteMeasure (posHalfLineSpaceTimeMeasure.restrict (boxSet T n k j)) :=
    fun k j ↦ ⟨by
      rw [Measure.restrict_apply_univ, measure_boxSet hT.le]; exact ENNReal.ofReal_lt_top⟩
  simp only [detBoxApprox, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs with hp
  · have : IsFiniteMeasure
        (posHalfLineSpaceTimeMeasure.restrict (boxSet T n ⟨(p.1 : ℕ) - 1, by omega⟩ p.2)) :=
      hfin _ _
    have hi1 : IntegrableOn ψ₁ (boxSet T n ⟨(p.1 : ℕ) - 1, by omega⟩ p.2)
        posHalfLineSpaceTimeMeasure :=
      (h1.mono_measure Measure.restrict_le_self).integrable (by norm_num)
    have hi2 : IntegrableOn ψ₂ (boxSet T n ⟨(p.1 : ℕ) - 1, by omega⟩ p.2)
        posHalfLineSpaceTimeMeasure :=
      (h2.mono_measure Measure.restrict_le_self).integrable (by norm_num)
    by_cases hz : z ∈ boxSet T n p.1 p.2
    · simp only [indicator_of_mem hz, detBoxAvg, Pi.sub_apply]
      rw [integral_sub hi1 hi2, mul_sub]
    · simp [indicator_of_notMem hz]
  · simp

lemma measurable_detBoxApprox (T : ℝ) (n : ℕ) (ψ : ℝ × ℝ → ℝ) :
    Measurable (detBoxApprox T n ψ) := by
  refine Finset.measurable_sum Finset.univ fun p _ ↦ ?_
  split_ifs
  · exact measurable_const.indicator (measurableSet_boxSet T n p.1 p.2)
  · exact measurable_const

lemma eLpNorm_detBoxApprox_le {T : ℝ} (hT : 0 < T) (n : ℕ) {ψ : ℝ × ℝ → ℝ}
    (hψ : AEStronglyMeasurable ψ posHalfLineSpaceTimeMeasure) :
    eLpNorm (detBoxApprox T n ψ) 2 posHalfLineSpaceTimeMeasure ≤
      eLpNorm ψ 2 posHalfLineSpaceTimeMeasure := by
  have hsq_pt : ∀ z : ℝ × ℝ, ‖detBoxApprox T n ψ z‖ₑ ^ (2 : ℝ) =
      ∑ p : Fin (2 ^ n) × Fin (2 * n * 2 ^ n),
        if hk : 0 < (p.1 : ℕ) then
          (boxSet T n p.1 p.2).indicator
            (fun _ ↦ ‖detBoxAvg T n ⟨(p.1 : ℕ) - 1, by omega⟩ p.2 ψ‖ₑ ^ 2) z
        else 0 := fun z ↦ by
    rw [ENNReal.rpow_two]
    by_cases hmem : ∃ p : Fin (2 ^ n) × Fin (2 * n * 2 ^ n),
        0 < (p.1 : ℕ) ∧ z ∈ boxSet T n p.1 p.2
    · rcases hmem with ⟨⟨k, j⟩, hk, hz⟩
      rw [detBoxApprox_apply_of_mem hT.le n ψ hk hz, Finset.sum_eq_single (k, j)]
      · rw [dite_eq_left hk, indicator_of_mem hz]
      · intro p _ hne
        have hnot : z ∉ boxSet T n p.1 p.2 :=
          Set.disjoint_left.mp (boxSet_pairwiseDisjoint hT.le n (mem_univ (k, j)) (mem_univ p)
            hne.symm) hz
        split_ifs
        · exact indicator_of_notMem hnot _
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    · push Not at hmem
      rw [detBoxApprox_apply_of_notMem T n ψ fun k hk j ↦ hmem (k, j) hk]
      symm; simp only [eNorm_zero, zero_pow two_ne_zero]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      split_ifs with hp
      · exact indicator_of_notMem (hmem p hp) _
      · rfl
  have hlin : ∫⁻ z, ‖detBoxApprox T n ψ z‖ₑ ^ (2 : ℝ) ∂posHalfLineSpaceTimeMeasure ≤
      ∫⁻ z, ‖ψ z‖ₑ ^ (2 : ℝ) ∂posHalfLineSpaceTimeMeasure := by
    simp_rw [hsq_pt]
    rw [lintegral_finsetSum' Finset.univ fun p _ ↦ by
      split_ifs
      · exact aemeasurable_const.indicator (measurableSet_boxSet T n p.1 p.2)
      · exact aemeasurable_const]
    let S := Finset.univ.filter (fun p : Fin (2 ^ n) × Fin (2 * n * 2 ^ n) ↦ 0 < (p.1 : ℕ))
    have hsum1 : ∑ p : Fin (2 ^ n) × Fin (2 * n * 2 ^ n),
        ∫⁻ z, (if hk : 0 < (p.1 : ℕ) then (boxSet T n p.1 p.2).indicator
          (fun _ ↦ ‖detBoxAvg T n ⟨(p.1 : ℕ) - 1, by omega⟩ p.2 ψ‖ₑ ^ 2) z else 0)
          ∂posHalfLineSpaceTimeMeasure ≤
        ∑ p ∈ S, ∫⁻ z in boxSet T n (⟨(p.1 : ℕ) - 1, by omega⟩) p.2, ‖ψ z‖ₑ ^ 2
          ∂posHalfLineSpaceTimeMeasure := by
      calc ∑ p : Fin (2 ^ n) × Fin (2 * n * 2 ^ n),
            ∫⁻ z, (if hk : 0 < (p.1 : ℕ) then (boxSet T n p.1 p.2).indicator
              (fun _ ↦ ‖detBoxAvg T n ⟨(p.1 : ℕ) - 1, by omega⟩ p.2 ψ‖ₑ ^ 2) z else 0)
              ∂posHalfLineSpaceTimeMeasure
          = ∑ p ∈ S, posHalfLineSpaceTimeMeasure (boxSet T n p.1 p.2) *
              ‖detBoxAvg T n ⟨(p.1 : ℕ) - 1, by omega⟩ p.2 ψ‖ₑ ^ 2 := by
            rw [← Finset.sum_subset (Finset.subset_univ S)]
            · refine Finset.sum_congr rfl fun p hp ↦ ?_
              have hk : 0 < (p.1 : ℕ) := (Finset.mem_filter.mp hp).2
              simp only [dite_eq_left hk, lintegral_indicator (measurableSet_boxSet T n p.1 p.2),
                setLIntegral_const, mul_comm]
            · intro p _ hp
              have hk : ¬ 0 < (p.1 : ℕ) := fun h ↦ hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩)
              simp_rw [dite_eq_right hk]; exact lintegral_zero
        _ ≤ ∑ p ∈ S, ∫⁻ z in boxSet T n ⟨(p.1 : ℕ) - 1, by omega⟩ p.2, ‖ψ z‖ₑ ^ 2
              ∂posHalfLineSpaceTimeMeasure := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            have harea_eq : posHalfLineSpaceTimeMeasure (boxSet T n p.1 p.2) =
                posHalfLineSpaceTimeMeasure (boxSet T n ⟨(p.1 : ℕ) - 1, by omega⟩ p.2) := by
              rw [measure_boxSet hT.le, measure_boxSet hT.le]
            have htoReal : (posHalfLineSpaceTimeMeasure
                (boxSet T n ⟨(p.1 : ℕ) - 1, by omega⟩ p.2)).toReal = boxArea T n := by
              rw [measure_boxSet hT.le, ENNReal.toReal_ofReal (boxArea_pos hT n).le]
            rw [harea_eq, detBoxAvg, ← htoReal]
            exact enorm_boxAvg_sq_le (hψ.aemeasurable.mono_measure Measure.restrict_le_self)
              (htoReal.symm ▸ boxArea_pos hT n)
              (by rw [measure_boxSet hT.le]; exact ENNReal.ofReal_ne_top)
    refine hsum1.trans ?_
    calc ∑ p ∈ S, ∫⁻ z in boxSet T n ⟨(p.1 : ℕ) - 1, by omega⟩ p.2, ‖ψ z‖ₑ ^ 2
            ∂posHalfLineSpaceTimeMeasure
        ≤ ∑ q : Fin (2 ^ n) × Fin (2 * n * 2 ^ n),
            ∫⁻ z in boxSet T n q.1 q.2, ‖ψ z‖ₑ ^ 2 ∂posHalfLineSpaceTimeMeasure :=
          sum_shift_box_le n fun q ↦
            ∫⁻ z in boxSet T n q.1 q.2, ‖ψ z‖ₑ ^ 2 ∂posHalfLineSpaceTimeMeasure
      _ = ∫⁻ z in ⋃ q ∈ (Finset.univ : Finset (Fin (2 ^ n) × Fin (2 * n * 2 ^ n))),
            boxSet T n q.1 q.2, ‖ψ z‖ₑ ^ 2 ∂posHalfLineSpaceTimeMeasure := by
          rw [lintegral_biUnion_finset
            (fun q₁ _ q₂ _ hne ↦ boxSet_pairwiseDisjoint hT.le n (mem_univ q₁) (mem_univ q₂) hne)
            (fun q _ ↦ measurableSet_boxSet T n q.1 q.2)]
      _ ≤ ∫⁻ z, ‖ψ z‖ₑ ^ (2 : ℝ) ∂posHalfLineSpaceTimeMeasure := by
          refine (setLIntegral_le_lintegral _ _).trans_eq ?_; simp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      (measurable_detBoxApprox T n ψ).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hψ]
  simp only [ENNReal.toReal_ofNat]
  exact ENNReal.rpow_le_rpow hlin (by positivity)

private lemma tendsto_eLpNorm_detBoxApprox_of_compactSupport {T : ℝ} (hT : 0 < T)
    {η : ℝ × ℝ → ℝ} (hη_cont : Continuous η) (hη_supp : HasCompactSupport η) :
    let ηT : ℝ × ℝ → ℝ := fun z ↦ if 0 < z.1 ∧ z.1 ≤ T then η z else 0
    Tendsto (fun n : ℕ ↦ eLpNorm (detBoxApprox T n ηT - ηT) 2 posHalfLineSpaceTimeMeasure)
      atTop (𝓝 0) := by
  intro ηT
  have hηT_meas : AEStronglyMeasurable ηT posHalfLineSpaceTimeMeasure :=
    (hη_cont.aestronglyMeasurable.indicator
      (measurableSet_Ioc.prod MeasurableSet.univ :
        MeasurableSet (Ioc (0 : ℝ) T ×ˢ (univ : Set ℝ)))).congr (.of_forall fun w ↦ by
      by_cases hw : 0 < w.1 ∧ w.1 ≤ T <;> simp [ηT, hw, mem_prod, mem_Ioc])
  obtain ⟨R₀_real, hR₀_sub⟩ := hη_supp.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let R₀ : ℕ := max 1 (Nat.ceil R₀_real)
  have hη_zero_out : ∀ z : ℝ × ℝ, (R₀ : ℝ) < |z.2| → η z = 0 := by
    intro z hz; by_contra hne
    have hball := hR₀_sub (subset_tsupport η (Function.mem_support.mpr hne))
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hball
    have hle : |z.2| ≤ R₀_real := (le_max_right _ _).trans hball
    have hR : R₀_real ≤ (R₀ : ℝ) := (Nat.le_ceil R₀_real).trans (Nat.cast_le.mpr (le_max_right _ _))
    linarith
  obtain ⟨M, hM⟩ := hη_cont.bounded_above_of_compact_support hη_supp
  have hM_nn : 0 ≤ M := (norm_nonneg (η 0)).trans (hM 0)
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) T ×ˢ Icc (-(R₀ + 2 : ℝ)) (R₀ + 2 : ℝ)
  have hK_uc : UniformContinuousOn η K :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hη_cont.continuousOn
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨εr, hεr_pos, hεr_le⟩ : ∃ εr : ℝ, 0 < εr ∧ ENNReal.ofReal εr ≤ ε := by
    rcases ENNReal.lt_iff_exists_real_btwn.mp hε.bot_lt with ⟨r, _, hr_lt1, hr_lt2⟩
    exact ⟨r, ENNReal.ofReal_pos.mp hr_lt1, hr_lt2.le⟩
  let A : ℝ := T * (2 * ((R₀ : ℝ) + 1))
  have hA_pos : 0 < A := by dsimp [A]; positivity
  let δ : ℝ := Real.sqrt (εr ^ 2 / (2 * A))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  rw [Metric.uniformContinuousOn_iff] at hK_uc
  obtain ⟨ρ, hρ_pos, hρ⟩ := hK_uc δ hδ_pos
  have hpow_tend : Tendsto (fun n : ℕ ↦ (2 ^ n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have h1_ev : ∀ᶠ n : ℕ in atTop, 2 * T * (2 ^ n : ℝ)⁻¹ < ρ := by
    have h0 : Tendsto (fun n : ℕ ↦ 2 * T * (2 ^ n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa [mul_zero] using hpow_tend.const_mul (2 * T)
    exact h0.eventually (gt_mem_nhds hρ_pos)
  have h2_ev : ∀ᶠ n : ℕ in atTop, (2 ^ n : ℝ)⁻¹ < ρ :=
    hpow_tend.eventually (gt_mem_nhds hρ_pos)
  have h3_ev : ∀ᶠ n : ℕ in atTop, A * (2 ^ n : ℝ)⁻¹ * M ^ 2 ≤ εr ^ 2 / 2 := by
    have h0 : Tendsto (fun n : ℕ ↦ A * (2 ^ n : ℝ)⁻¹ * M ^ 2) atTop (𝓝 0) := by
      simpa [mul_zero, zero_mul] using ((hpow_tend.const_mul A).mul_const (M ^ 2))
    exact (h0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < εr ^ 2 / 2))).mono
      fun _ h ↦ h.le
  filter_upwards [eventually_ge_atTop (R₀ + 2), h1_ev, h2_ev, h3_ev]
    with n hnR hn1 hn2 hn3
  have hpt : ∀ z : ℝ × ℝ, 0 < z.1 →
      ‖detBoxApprox T n ηT z - ηT z‖ₑ ^ (2 : ℝ) ≤
        ((Ioc (0 : ℝ) (T / (2 ^ n : ℝ)) ×ˢ Icc (-(R₀ + 1 : ℝ)) (R₀ + 1 : ℝ)).indicator
          (fun _ ↦ ENNReal.ofReal (M ^ 2)) z) +
        ((Ioc (0 : ℝ) T ×ˢ Icc (-(R₀ + 1 : ℝ)) (R₀ + 1 : ℝ)).indicator
          (fun _ ↦ ENNReal.ofReal (δ ^ 2)) z) := by
    intro z hzpos
    rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    by_cases hzT : z.1 ≤ T
    · by_cases hzx : |z.2| ≤ (R₀ : ℝ) + 1
      · have hzx_mem : z.2 ∈ Icc (-(R₀ + 1 : ℝ)) (R₀ + 1 : ℝ) := abs_le.mp hzx
        by_cases hz1 : z.1 ≤ T / (2 ^ n : ℝ)
        · have hnot : ∀ (k : Fin (2 ^ n)), 0 < (k : ℕ) → ∀ j : Fin (2 * n * 2 ^ n),
              z ∉ boxSet T n k j := by
            intro k hk j hzmem
            have hge : T / (2 ^ n : ℝ) ≤ dyadicTime T n k.castSucc := by
              simp only [dyadicTime, Fin.val_castSucc]
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
              nlinarith
            linarith [hzmem.1.1]
          rw [detBoxApprox_apply_of_notMem T n ηT hnot, zero_sub, neg_sq]
          have hmem1 : z ∈ Ioc (0 : ℝ) (T / (2 ^ n : ℝ)) ×ˢ Icc (-(R₀ + 1 : ℝ)) (R₀ + 1 : ℝ) :=
            ⟨⟨hzpos, hz1⟩, hzx_mem⟩
          rw [indicator_of_mem hmem1]
          refine le_add_of_le_left (ENNReal.ofReal_le_ofReal ?_)
          have hηz : |ηT z| ≤ M := by
            simp only [ηT, hzpos, hzT, and_self, ↓reduceIte]; exact hM z
          nlinarith [sq_abs (ηT z), abs_nonneg (ηT z)]
        · have hs_in : z.1 ∈ Ioc (T / (2 ^ n : ℝ)) T := ⟨not_le.mp hz1, hzT⟩
          rw [← iUnion_dyadicTime_pos hT n] at hs_in
          rcases mem_iUnion₂.mp hs_in with ⟨k, hk, hsk⟩
          have hx_in : z.2 ∈ Ioc (-(n : ℝ)) (n : ℝ) := by
            have hn_cast : (R₀ : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hnR
            exact ⟨by linarith [hzx_mem.1], by linarith [hzx_mem.2]⟩
          rw [← iUnion_spatialBox n] at hx_in
          rcases mem_iUnion.mp hx_in with ⟨j, hxj⟩
          have hzB : z ∈ boxSet T n k j := ⟨hsk, hxj⟩
          rw [detBoxApprox_apply_of_mem hT.le n ηT hk hzB]
          let kprev : Fin (2 ^ n) := ⟨(k : ℕ) - 1, by omega⟩
          have hdiff_le : |detBoxAvg T n kprev j ηT - ηT z| ≤ δ := by
            have hηTz : ηT z = η z := by simp [ηT, hzpos, hzT]
            have hBprev_meas := measure_boxSet hT.le n kprev j
            have hBprev_sub : ∀ z' ∈ boxSet T n kprev j,
                z' ∈ K ∧ dist z' z < ρ ∧ ηT z' = η z' := by
              intro z' hz'
              have hz'1_pos : 0 < z'.1 :=
                (dyadicTime_nonneg hT.le n kprev.castSucc).trans_lt hz'.1.1
              have hz'1_le : z'.1 ≤ T := hz'.1.2.trans (dyadicTime_le hT.le n kprev.succ)
              have hdx : |z'.2 - z.2| ≤ (2 ^ n : ℝ)⁻¹ := by
                rw [abs_le]; have hw := spatialBox_width n j
                exact ⟨by linarith [hz'.2.1, hxj.2], by linarith [hz'.2.2, hxj.1]⟩
              have hdt : |z'.1 - z.1| ≤ 2 * T * (2 ^ n : ℝ)⁻¹ := by
                have hkprev_succ := dyadicTime_prev_succ T n hk
                have hw1 := dyadicTime_sub_succ T n kprev
                have hw2 := dyadicTime_sub_succ T n k
                rw [abs_le]
                refine ⟨?_, ?_⟩
                · have : z.1 - z'.1 ≤ 2 * (T / (2 ^ n : ℝ)) := by linarith [hz'.1.1, hsk.2]
                  linarith [div_eq_mul_inv T (2 ^ n : ℝ)]
                · have : z'.1 ≤ z.1 := by linarith [hz'.1.2, hsk.1]
                  linarith [show (0 : ℝ) ≤ 2 * T * (2 ^ n : ℝ)⁻¹ by positivity]
              have h2inv_le1 : (2 ^ n : ℝ)⁻¹ ≤ 1 :=
                inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
              have hz'x_abs : |z'.2| ≤ (R₀ : ℝ) + 2 := by
                have := abs_sub_abs_le_abs_sub z'.2 z.2; linarith
              refine ⟨⟨⟨hz'1_pos.le, hz'1_le⟩, abs_le.mp hz'x_abs⟩, ?_,
                by simp [ηT, hz'1_pos, hz'1_le]⟩
              rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
              exact ⟨hdt.trans_lt hn1, hdx.trans_lt hn2⟩
            have hzK : z ∈ K := ⟨⟨hzpos.le, hzT⟩,
              ⟨by linarith [hzx_mem.1], by linarith [hzx_mem.2]⟩⟩
            have hfin : IsFiniteMeasure
                (posHalfLineSpaceTimeMeasure.restrict (boxSet T n kprev j)) :=
              ⟨by rw [Measure.restrict_apply_univ, hBprev_meas]; exact ENNReal.ofReal_lt_top⟩
            have hint_ηT :
                IntegrableOn ηT (boxSet T n kprev j) posHalfLineSpaceTimeMeasure := by
              refine Integrable.mono' (integrable_const M)
                (hηT_meas.mono_measure Measure.restrict_le_self) (.of_forall fun w ↦ ?_)
              by_cases hw : 0 < w.1 ∧ w.1 ≤ T
              · simp only [ηT, hw, and_self, ↓reduceIte]; exact hM w
              · simp [ηT, hw, hM_nn]
            have hconst_int : IntegrableOn (fun _ ↦ η z) (boxSet T n kprev j)
                posHalfLineSpaceTimeMeasure := integrable_const _
            have havg_eq : detBoxAvg T n kprev j ηT - ηT z =
                (boxArea T n)⁻¹ * ∫ z' in boxSet T n kprev j, (ηT z' - η z)
                  ∂posHalfLineSpaceTimeMeasure := by
              rw [detBoxAvg, hηTz, integral_sub hint_ηT hconst_int, setIntegral_const,
                Measure.real_def, hBprev_meas, ENNReal.toReal_ofReal (boxArea_pos hT n).le,
                smul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ (boxArea_pos hT n).ne', one_mul]
            rw [havg_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (boxArea_pos hT n).le)]
            have hbound : |∫ z' in boxSet T n kprev j, (ηT z' - η z) ∂posHalfLineSpaceTimeMeasure| ≤
                boxArea T n * δ := by
              have hle := norm_setIntegral_le_of_norm_le_const (μ := posHalfLineSpaceTimeMeasure)
                (s := boxSet T n kprev j) (f := fun z' ↦ ηT z' - η z) (C := δ)
                (by rw [hBprev_meas]; exact ENNReal.ofReal_lt_top)
                (fun z' hz' ↦ by
                  rcases hBprev_sub z' hz' with ⟨hz'K, hdist, hη'⟩
                  rw [hη', Real.norm_eq_abs, ← Real.dist_eq]
                  exact (hρ z' hz'K z hzK hdist).le)
              rw [Real.norm_eq_abs, Measure.real_def, hBprev_meas,
                ENNReal.toReal_ofReal (boxArea_pos hT n).le, mul_comm] at hle
              exact hle
            calc (boxArea T n)⁻¹ * |∫ z' in boxSet T n kprev j, (ηT z' - η z)
                    ∂posHalfLineSpaceTimeMeasure|
                ≤ (boxArea T n)⁻¹ * (boxArea T n * δ) :=
                  mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (boxArea_pos hT n).le)
              _ = δ := by field_simp [(boxArea_pos hT n).ne']
          have hmem2 : z ∈ Ioc (0 : ℝ) T ×ˢ Icc (-(R₀ + 1 : ℝ)) (R₀ + 1 : ℝ) :=
            ⟨⟨hzpos, hzT⟩, hzx_mem⟩
          rw [indicator_of_mem hmem2]
          refine le_add_of_le_right (ENNReal.ofReal_le_ofReal ?_)
          nlinarith [sq_abs (detBoxAvg T n kprev j ηT - ηT z),
            abs_nonneg (detBoxAvg T n kprev j ηT - ηT z)]
      · have hzx_gt : (R₀ : ℝ) + 1 < |z.2| := not_le.mp hzx
        have hηTz0 : ηT z = 0 := by
          simp only [ηT, hzpos, hzT, and_self, ↓reduceIte]
          exact hη_zero_out z (by linarith)
        have happrox0 : detBoxApprox T n ηT z = 0 := by
          by_cases hmem : ∃ p : Fin (2 ^ n) × Fin (2 * n * 2 ^ n),
              0 < (p.1 : ℕ) ∧ z ∈ boxSet T n p.1 p.2
          · rcases hmem with ⟨⟨k, j⟩, hk, hzB⟩
            rw [detBoxApprox_apply_of_mem hT.le n ηT hk hzB, detBoxAvg]
            have hzero_on : ∀ z' ∈ boxSet T n ⟨(k : ℕ) - 1, by omega⟩ j, ηT z' = 0 := by
              intro z' hz'
              have hw := spatialBox_width n j
              have h2inv_le1 : (2 ^ n : ℝ)⁻¹ ≤ 1 :=
                inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
              have hdx : |z'.2 - z.2| ≤ 1 := by
                rw [abs_le]
                exact ⟨by linarith [hz'.2.1, hzB.2.2], by linarith [hz'.2.2, hzB.2.1]⟩
              have hgt : (R₀ : ℝ) < |z'.2| := by
                have := abs_sub_abs_le_abs_sub z.2 z'.2
                rw [abs_sub_comm] at this; linarith
              by_cases h1 : 0 < z'.1 ∧ z'.1 ≤ T
              · simp only [ηT, h1]; exact hη_zero_out z' hgt
              · simp [ηT, h1]
            rw [setIntegral_eq_zero_of_forall_eq_zero hzero_on, mul_zero]
          · push Not at hmem
            exact detBoxApprox_apply_of_notMem T n ηT fun k hk j ↦ hmem (k, j) hk
        rw [happrox0, hηTz0, sub_self, zero_pow two_ne_zero, ENNReal.ofReal_zero]; exact bot_le
    · have hηTz0 : ηT z = 0 := by simp [ηT, hzT]
      have happrox0 : detBoxApprox T n ηT z = 0 :=
        detBoxApprox_apply_of_notMem T n ηT fun k _ j hzmem ↦
          hzT (hzmem.1.2.trans (dyadicTime_le hT.le n k.succ))
      rw [happrox0, hηTz0, sub_self, zero_pow two_ne_zero, ENNReal.ofReal_zero]; exact bot_le
  have hlin : ∫⁻ z, ‖(detBoxApprox T n ηT - ηT) z‖ₑ ^ (2 : ℝ) ∂posHalfLineSpaceTimeMeasure ≤
      ENNReal.ofReal (εr ^ 2) := by
    have hae : ∀ᵐ z ∂posHalfLineSpaceTimeMeasure,
        ‖(detBoxApprox T n ηT - ηT) z‖ₑ ^ (2 : ℝ) ≤
          ((Ioc (0 : ℝ) (T / (2 ^ n : ℝ)) ×ˢ Icc (-(R₀ + 1 : ℝ)) (R₀ + 1 : ℝ)).indicator
            (fun _ ↦ ENNReal.ofReal (M ^ 2)) z) +
          ((Ioc (0 : ℝ) T ×ˢ Icc (-(R₀ + 1 : ℝ)) (R₀ + 1 : ℝ)).indicator
            (fun _ ↦ ENNReal.ofReal (δ ^ 2)) z) := by
      have hpos_ae : ∀ᵐ z : ℝ × ℝ ∂posHalfLineSpaceTimeMeasure, 0 < z.1 := by
        rw [posHalfLineSpaceTimeMeasure_eq_restrict, ae_restrict_iff'
          (measurableSet_Ioi.prod MeasurableSet.univ)]
        exact .of_forall fun z hz ↦ hz.1
      exact hpos_ae.mono fun z hz ↦ hpt z hz
    have hm1 : MeasurableSet (Ioc (0 : ℝ) (T / (2 ^ n : ℝ)) ×ˢ Icc (-(R₀ + 1 : ℝ)) (R₀ + 1 : ℝ)) :=
      measurableSet_Ioc.prod measurableSet_Icc
    have hm2 : MeasurableSet (Ioc (0 : ℝ) T ×ˢ Icc (-(R₀ + 1 : ℝ)) (R₀ + 1 : ℝ)) :=
      measurableSet_Ioc.prod measurableSet_Icc
    refine (lintegral_mono_ae hae).trans ?_
    rw [lintegral_add_left (measurable_const.indicator hm1),
      lintegral_indicator hm1, lintegral_indicator hm2, setLIntegral_const, setLIntegral_const,
      posHalfLineSpaceTimeMeasure_def, Measure.prod_prod, Measure.prod_prod,
      Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left (ioc_subset_ioi le_rfl),
      inter_eq_self_of_subset_left (ioc_subset_ioi le_rfl),
      Real.volume_Ioc, Real.volume_Ioc, Real.volume_Icc, sub_zero, sub_zero,
      show ((R₀ : ℝ) + 1) - -((R₀ : ℝ) + 1) = 2 * ((R₀ : ℝ) + 1) by ring,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hδsq : δ ^ 2 = εr ^ 2 / (2 * A) := Real.sq_sqrt (by positivity)
    have hterm1 : M ^ 2 * (T / (2 ^ n : ℝ) * (2 * ((R₀ : ℝ) + 1))) =
        A * (2 ^ n : ℝ)⁻¹ * M ^ 2 := by dsimp [A]; ring
    have hterm2 : δ ^ 2 * (T * (2 * ((R₀ : ℝ) + 1))) = εr ^ 2 / 2 := by
      rw [hδsq]; dsimp [A]; field_simp [hA_pos.ne']
    linarith
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
    ((measurable_detBoxApprox T n ηT).aestronglyMeasurable.sub hηT_meas)]
  simp only [ENNReal.toReal_ofNat]
  calc (∫⁻ z, ‖(detBoxApprox T n ηT - ηT) z‖ₑ ^ (2 : ℝ) ∂posHalfLineSpaceTimeMeasure) ^
          (1 / (2 : ℝ))
      ≤ (ENNReal.ofReal (εr ^ 2)) ^ (1 / (2 : ℝ)) := ENNReal.rpow_le_rpow hlin (by positivity)
    _ = ENNReal.ofReal ((εr ^ 2) ^ (1 / (2 : ℝ))) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg εr) (by positivity)]
    _ = ENNReal.ofReal εr := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hεr_pos.le]
    _ ≤ ε := hεr_le

lemma tendsto_eLpNorm_detBoxApprox {T : ℝ} (hT : 0 < T) {ψ : ℝ × ℝ → ℝ}
    (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
    (hsupp : ∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → ψ z = 0) :
    Tendsto (fun n : ℕ ↦ eLpNorm (detBoxApprox T n ψ - ψ) 2 posHalfLineSpaceTimeMeasure)
      atTop (𝓝 0) := by
  have hψ_vol : MemLp ψ 2 (volume : Measure (ℝ × ℝ)) := by
    have hind : ψ = (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)).indicator ψ := by
      ext z; by_cases hz : 0 < z.1
      · simp [hz]
      · simp [hz, hsupp z (fun h ↦ hz h.1)]
    rw [hind, memLp_indicator_iff_restrict
      (measurableSet_Ioi.prod MeasurableSet.univ).nullMeasurableSet,
      ← posHalfLineSpaceTimeMeasure_eq_restrict]
    exact hψ.ae_eq (.of_forall fun z ↦ by rw [hind])
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε4 : ε / 4 ≠ 0 := (ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top).ne'
  obtain ⟨η, hη_supp, hη_close, hη_cont, hη_mem⟩ :=
    hψ_vol.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top hε4
  let ηT : ℝ × ℝ → ℝ := fun z ↦ if 0 < z.1 ∧ z.1 ≤ T then η z else 0
  have hηT_mem : MemLp ηT 2 posHalfLineSpaceTimeMeasure := by
    have h1 : MemLp ((Ioc (0 : ℝ) T ×ˢ (univ : Set ℝ)).indicator η) 2
        posHalfLineSpaceTimeMeasure :=
      (hη_mem.mono_measure posHalfLineSpaceTimeMeasure_le_volume).indicator
        (measurableSet_Ioc.prod MeasurableSet.univ).nullMeasurableSet
    exact h1.ae_eq (.of_forall fun z ↦ by
      by_cases hz : 0 < z.1 ∧ z.1 ≤ T <;> simp [ηT, hz, mem_prod, mem_Ioc])
  have hψ_ηT : eLpNorm (ψ - ηT) 2 posHalfLineSpaceTimeMeasure ≤ ε / 4 := by
    have hmono : eLpNorm (ψ - ηT) 2 posHalfLineSpaceTimeMeasure ≤
        eLpNorm (ψ - η) 2 (volume : Measure (ℝ × ℝ)) := by
      refine (eLpNorm_mono_eNorm (hψ.sub hηT_mem).aestronglyMeasurable fun z ↦ ?_).trans
        (eLpNorm_mono_measure _ posHalfLineSpaceTimeMeasure_le_volume)
      by_cases hz : 0 < z.1 ∧ z.1 ≤ T
      · simp [ηT, hz]
      · simp [ηT, hz, hsupp z hz]
    exact hmono.trans hη_close
  have htend := (ENNReal.tendsto_nhds_zero.mp
    (tendsto_eLpNorm_detBoxApprox_of_compactSupport hT hη_cont hη_supp)) (ε / 2)
    (ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top)
  filter_upwards [htend] with n hn
  have hdecomp : detBoxApprox T n ψ - ψ =
      detBoxApprox T n (ψ - ηT) + (detBoxApprox T n ηT - ηT) + (ηT - ψ) := by
    rw [detBoxApprox_sub hT n hψ hηT_mem]; ext z; simp only [Pi.sub_apply, Pi.add_apply]; ring
  have h1 : eLpNorm (detBoxApprox T n (ψ - ηT)) 2 posHalfLineSpaceTimeMeasure ≤ ε / 4 :=
    (eLpNorm_detBoxApprox_le hT n (hψ.sub hηT_mem).aestronglyMeasurable).trans hψ_ηT
  have h3 : eLpNorm (ηT - ψ) 2 posHalfLineSpaceTimeMeasure ≤ ε / 4 := by
    rw [show ηT - ψ = -(ψ - ηT) by ext z; simp only [Pi.sub_apply, Pi.neg_apply]; ring,
      eLpNorm_neg]
    exact hψ_ηT
  rw [hdecomp]
  have hq : ε / 4 + ε / 4 + ε / 2 = ε := by
    have h42 : ε / 4 + ε / 4 = ε / 2 := by
      have hdiv : (ε / 2) / 2 = ε / 4 := by
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← ENNReal.mul_inv] <;>
          norm_num
      rw [← hdiv, ENNReal.add_halves]
    rw [h42, ENNReal.add_halves]
  have hadd1 := eLpNorm_add_le (μ := posHalfLineSpaceTimeMeasure)
    (f := detBoxApprox T n (ψ - ηT) + (detBoxApprox T n ηT - ηT))
    (g := ηT - ψ) (p := 2) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hadd2 := eLpNorm_add_le (μ := posHalfLineSpaceTimeMeasure)
    (f := detBoxApprox T n (ψ - ηT))
    (g := detBoxApprox T n ηT - ηT) (p := 2) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  calc eLpNorm (detBoxApprox T n (ψ - ηT) + (detBoxApprox T n ηT - ηT) + (ηT - ψ)) 2
          posHalfLineSpaceTimeMeasure
      ≤ eLpNorm (detBoxApprox T n (ψ - ηT)) 2 posHalfLineSpaceTimeMeasure +
          eLpNorm (detBoxApprox T n ηT - ηT) 2 posHalfLineSpaceTimeMeasure +
          eLpNorm (ηT - ψ) 2 posHalfLineSpaceTimeMeasure :=
        hadd1.trans (add_le_add hadd2 le_rfl)
    _ ≤ ε / 4 + ε / 2 + ε / 4 := add_le_add (add_le_add h1 hn) h3
    _ = ε := by rw [add_right_comm]; exact hq

end ProbabilityTheory.SheCore
