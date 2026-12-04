/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LatticeSobolev.ShiftedCritical

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Density of Finitely Supported Functions Modulo Constants in $D^{1,2}(\mathbb{Z}^2)$

This module establishes density of finitely supported functions modulo constants in
$D^{1,2}(\mathbb{Z}^2)$ using a logarithmic radial cutoff and dyadic shell Poincaré chaining.

## Main declarations

* **Logarithmic radial cutoff on $\mathbb{Z}^2$**:
  `DiscreteBox.logCutoff`, `DiscreteBox.logCutoff_nonneg`, `DiscreteBox.logCutoff_le_one`,
  `DiscreteBox.logCutoff_eq_one_of_le`, `DiscreteBox.logCutoff_eq_zero_of_ge`.
* **Density in $D^{1,2}(\mathbb{Z}^2)$**:
  `DiscreteBox.exists_finSupport_tendsto_latticeGradNorm_two`.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal

namespace DiscreteBox

open PaperLib.DiscreteBox

/-! ### Two-dimensional density (`d = 2, p = 2`) via logarithmic cutoff and dyadic shells -/

section DensityTwoD

/-- Logarithmic radial cutoff on `ℤ²` at scale `K`: equals `1` for `2 + ‖x‖_∞ ≤ 2^K` and `0` for
`2 + ‖x‖_∞ ≥ 2^(2K)`. -/
noncomputable def logCutoff (K : ℕ) (x : Fin 2 → ℤ) : ℝ :=
  max 0 (min 1 (2 - Real.log (2 + (Combinatorics.Grid.intLInfNorm x : ℝ)) /
    ((K : ℝ) * Real.log 2)))

lemma logCutoff_nonneg (K : ℕ) (x : Fin 2 → ℤ) : 0 ≤ logCutoff K x := le_max_left _ _

lemma logCutoff_le_one (K : ℕ) (x : Fin 2 → ℤ) : logCutoff K x ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

lemma logCutoff_eq_one_of_le {K : ℕ} (hK : 1 ≤ K) {x : Fin 2 → ℤ}
    (hx : 2 + Combinatorics.Grid.intLInfNorm x ≤ 2 ^ K) : logCutoff K x = 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hKpos : 0 < (K : ℝ) * Real.log 2 := mul_pos (Nat.cast_pos.mpr hK) hlog2
  have hle : Real.log (2 + (Combinatorics.Grid.intLInfNorm x : ℝ)) ≤ (K : ℝ) * Real.log 2 := by
    have h1 : 2 + (Combinatorics.Grid.intLInfNorm x : ℝ) ≤ (2 : ℝ) ^ K := by
      exact_mod_cast hx
    have hpos : (0 : ℝ) < 2 + (Combinatorics.Grid.intLInfNorm x : ℝ) := by positivity
    have h2 := Real.log_le_log hpos h1
    rwa [Real.log_pow] at h2
  have hdiv :
      Real.log (2 + (Combinatorics.Grid.intLInfNorm x : ℝ)) / ((K : ℝ) * Real.log 2) ≤ 1 :=
    (div_le_one hKpos).mpr hle
  have hge1 : 1 ≤ 2 - Real.log (2 + (Combinatorics.Grid.intLInfNorm x : ℝ)) /
      ((K : ℝ) * Real.log 2) := by linarith
  simp [logCutoff, min_eq_left hge1]

lemma logCutoff_eq_zero_of_ge {K : ℕ} (hK : 1 ≤ K) {x : Fin 2 → ℤ}
    (hx : 2 ^ (2 * K) ≤ 2 + Combinatorics.Grid.intLInfNorm x) : logCutoff K x = 0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hKpos : 0 < (K : ℝ) * Real.log 2 := mul_pos (Nat.cast_pos.mpr hK) hlog2
  have hge :
      2 * ((K : ℝ) * Real.log 2) ≤ Real.log (2 + (Combinatorics.Grid.intLInfNorm x : ℝ)) := by
    have h1 : (2 : ℝ) ^ (2 * K) ≤ 2 + (Combinatorics.Grid.intLInfNorm x : ℝ) := by
      exact_mod_cast hx
    have h2 := Real.log_le_log (pow_pos (by norm_num) (2 * K)) h1
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h2
    linarith
  have hdiv :
      2 ≤ Real.log (2 + (Combinatorics.Grid.intLInfNorm x : ℝ)) / ((K : ℝ) * Real.log 2) :=
    (le_div_iff₀ hKpos).mpr hge
  have hle1 : 2 - Real.log (2 + (Combinatorics.Grid.intLInfNorm x : ℝ)) /
      ((K : ℝ) * Real.log 2) ≤ 1 := by linarith
  have hle0 : 2 - Real.log (2 + (Combinatorics.Grid.intLInfNorm x : ℝ)) /
      ((K : ℝ) * Real.log 2) ≤ 0 := by linarith
  simp [logCutoff, min_eq_right hle1, hle0]

private lemma abs_logCutoff_sub_le {K : ℕ} (hK : 1 ≤ K) {x y : Fin 2 → ℤ}
    (hxy : IsLatticeEdge x y) :
    |logCutoff K y - logCutoff K x| ≤
      2 / ((K : ℝ) * Real.log 2 * (2 + (Combinatorics.Grid.intLInfNorm x : ℝ))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hKpos : 0 < (K : ℝ) * Real.log 2 := mul_pos (Nat.cast_pos.mpr hK) hlog2
  have h1 := abs_clamp01_sub_le
    (2 - Real.log (2 + (Combinatorics.Grid.intLInfNorm y : ℝ)) / ((K : ℝ) * Real.log 2))
    (2 - Real.log (2 + (Combinatorics.Grid.intLInfNorm x : ℝ)) / ((K : ℝ) * Real.log 2))
  have hsub :
      |(2 - Real.log (2 + (Combinatorics.Grid.intLInfNorm y : ℝ)) / ((K : ℝ) * Real.log 2)) -
        (2 - Real.log (2 + (Combinatorics.Grid.intLInfNorm x : ℝ)) / ((K : ℝ) * Real.log 2))| =
      |Real.log (2 + (Combinatorics.Grid.intLInfNorm y : ℝ)) -
        Real.log (2 + (Combinatorics.Grid.intLInfNorm x : ℝ))| / ((K : ℝ) * Real.log 2) := by
    rw [show (2 - Real.log (2 + (Combinatorics.Grid.intLInfNorm y : ℝ)) / ((K : ℝ) * Real.log 2)) -
        (2 - Real.log (2 + (Combinatorics.Grid.intLInfNorm x : ℝ)) / ((K : ℝ) * Real.log 2)) =
        -((Real.log (2 + (Combinatorics.Grid.intLInfNorm y : ℝ)) -
          Real.log (2 + (Combinatorics.Grid.intLInfNorm x : ℝ))) / ((K : ℝ) * Real.log 2)) by ring,
      abs_neg, abs_div, abs_of_pos hKpos]
  have hlog_sub := abs_log_add_two_sub_le (Combinatorics.Grid.intLInfNorm x)
    (Combinatorics.Grid.intLInfNorm y) (abs_intLInfNorm_sub_le_one_of_adj hxy)
  calc |logCutoff K y - logCutoff K x|
      ≤ |Real.log (2 + (Combinatorics.Grid.intLInfNorm y : ℝ)) -
          Real.log (2 + (Combinatorics.Grid.intLInfNorm x : ℝ))| / ((K : ℝ) * Real.log 2) :=
        h1.trans_eq hsub
    _ ≤ (2 / (2 + (Combinatorics.Grid.intLInfNorm x : ℝ))) / ((K : ℝ) * Real.log 2) :=
        div_le_div_of_nonneg_right hlog_sub hKpos.le
    _ = 2 / ((K : ℝ) * Real.log 2 * (2 + (Combinatorics.Grid.intLInfNorm x : ℝ))) := by
        rw [div_div]; ring_nf

private lemma logCutoff_sub_eq_zero_outside_annulus {K : ℕ} (hK : 1 ≤ K) {x y : Fin 2 → ℤ}
    (hxy : IsLatticeEdge x y) (hne : logCutoff K y ≠ logCutoff K x) :
    2 ^ K ≤ 2 + Combinatorics.Grid.intLInfNorm x ∧
      2 + Combinatorics.Grid.intLInfNorm x ≤ 2 ^ (2 * K) := by
  have hdiff := abs_intLInfNorm_sub_le_one_of_adj hxy
  constructor
  · by_contra hlt; push Not at hlt
    exact hne ((logCutoff_eq_one_of_le hK (by omega)).trans
      (logCutoff_eq_one_of_le hK (by omega)).symm)
  · by_contra hgt; push Not at hgt
    exact hne ((logCutoff_eq_zero_of_ge hK (by omega)).trans
      (logCutoff_eq_zero_of_ge hK (by omega)).symm)

private def shellAnnulus (R : ℕ) : Finset (Fin 2 → ℤ) :=
  Combinatorics.Grid.intLInfBall 0 (4 * R) \ Combinatorics.Grid.intLInfBall 0 (R - 1)

private lemma mem_shellAnnulus {R : ℕ} (hR : 1 ≤ R) {x : Fin 2 → ℤ} :
    x ∈ shellAnnulus R ↔ R ≤ Combinatorics.Grid.intLInfNorm x ∧
      Combinatorics.Grid.intLInfNorm x ≤ 4 * R := by
  rw [shellAnnulus, Finset.mem_sdiff, Combinatorics.Grid.mem_intLInfBall,
    Combinatorics.Grid.intLInfDist_zero_left, Combinatorics.Grid.mem_intLInfBall,
    Combinatorics.Grid.intLInfDist_zero_left]
  omega

private noncomputable def shellEnergy (v : (Fin 2 → ℤ) → ℝ) (R : ℕ) : ℝ :=
  ∑ x ∈ shellAnnulus R, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |v y - v x| ^ (2 : ℝ)

private lemma shellEnergy_nonneg (v : (Fin 2 → ℤ) → ℝ) (R : ℕ) : 0 ≤ shellEnergy v R :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _

private def shellCoord (R : ℕ) (k : Fin 4) : ℤ :=
  match k with
  | 0 => -4 * (R : ℤ)
  | 1 => -2 * (R : ℤ)
  | 2 => 0
  | 3 => (R : ℤ)

private def shellStripBox (R : ℕ) (s k : Fin 4) : Finset (Fin 2 → ℤ) :=
  match s with
  | 0 => translatedBox 2 (fun i ↦ if i = 0 then (R : ℤ) else shellCoord R k) (3 * R)
  | 1 => translatedBox 2 (fun i ↦ if i = 0 then shellCoord R k else (R : ℤ)) (3 * R)
  | 2 => translatedBox 2 (fun i ↦ if i = 0 then -4 * (R : ℤ) else shellCoord R k) (3 * R)
  | 3 => translatedBox 2 (fun i ↦ if i = 0 then shellCoord R k else -4 * (R : ℤ)) (3 * R)

private def cornerBox (R : ℕ) : Finset (Fin 2 → ℤ) := shellStripBox R 0 3

private lemma shellStripBox_subset_shellAnnulus {R : ℕ} (hR : 1 ≤ R) (s k : Fin 4) :
    shellStripBox R s k ⊆ shellAnnulus R := by
  intro x hx
  rw [mem_shellAnnulus hR]
  have hi01 : ∀ (c : Fin 2 → ℤ), x ∈ translatedBox 2 c (3 * R) →
      (c 0 ≤ x 0 ∧ x 0 ≤ c 0 + 3 * (R : ℤ)) ∧
      (c 1 ≤ x 1 ∧ x 1 ≤ c 1 + 3 * (R : ℤ)) := fun c hc ↦ by
    have h0 := mem_translatedBox.mp hc 0
    have h1 := mem_translatedBox.mp hc 1
    push_cast at h0 h1
    exact ⟨h0, h1⟩
  have hnorm_b : -(4 * (R : ℤ)) ≤ x 0 → x 0 ≤ 4 * (R : ℤ) →
      -(4 * (R : ℤ)) ≤ x 1 → x 1 ≤ 4 * (R : ℤ) →
      Combinatorics.Grid.intLInfNorm x ≤ 4 * R := fun h0l h0u h1l h1u ↦ by
    rw [Combinatorics.Grid.intLInfNorm_le_iff]
    intro i; fin_cases i
    · exact Int.ofNat_le.mp ((Int.natCast_natAbs (x 0)).symm ▸ (abs_le.mpr ⟨h0l, h0u⟩))
    · exact Int.ofNat_le.mp ((Int.natCast_natAbs (x 1)).symm ▸ (abs_le.mpr ⟨h1l, h1u⟩))
  have hge0_pos : (R : ℤ) ≤ x 0 → R ≤ Combinatorics.Grid.intLInfNorm x := fun h ↦
    le_trans (Int.ofNat_le.mp ((Int.natCast_natAbs (x 0)).symm ▸
        (h.trans (le_abs_self (x 0)))))
      (Combinatorics.Grid.natAbs_le_intLInfNorm x 0)
  have hge0_neg : x 0 ≤ -(R : ℤ) → R ≤ Combinatorics.Grid.intLInfNorm x := fun h ↦
    le_trans (Int.ofNat_le.mp ((Int.natCast_natAbs (x 0)).symm ▸
        (le_trans (by omega : (R : ℤ) ≤ -x 0) (neg_le_abs (x 0)))))
      (Combinatorics.Grid.natAbs_le_intLInfNorm x 0)
  have hge1_pos : (R : ℤ) ≤ x 1 → R ≤ Combinatorics.Grid.intLInfNorm x := fun h ↦
    le_trans (Int.ofNat_le.mp ((Int.natCast_natAbs (x 1)).symm ▸
        (h.trans (le_abs_self (x 1)))))
      (Combinatorics.Grid.natAbs_le_intLInfNorm x 1)
  have hge1_neg : x 1 ≤ -(R : ℤ) → R ≤ Combinatorics.Grid.intLInfNorm x := fun h ↦
    le_trans (Int.ofNat_le.mp ((Int.natCast_natAbs (x 1)).symm ▸
        (le_trans (by omega : (R : ℤ) ≤ -x 1) (neg_le_abs (x 1)))))
      (Combinatorics.Grid.natAbs_le_intLInfNorm x 1)
  fin_cases s
  · obtain ⟨h0, h1⟩ := hi01 _ hx
    simp only [Fin.isValue, ↓reduceIte] at h0 h1
    fin_cases k <;> simp only [shellCoord] at h0 h1 <;>
      exact ⟨hge0_pos h0.1, hnorm_b (by omega) (by omega) (by omega) (by omega)⟩
  · obtain ⟨h0, h1⟩ := hi01 _ hx
    simp only [Fin.isValue, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at h0 h1
    fin_cases k <;> simp only [shellCoord] at h0 h1 <;>
      exact ⟨hge1_pos h1.1, hnorm_b (by omega) (by omega) (by omega) (by omega)⟩
  · obtain ⟨h0, h1⟩ := hi01 _ hx
    simp only [Fin.isValue, ↓reduceIte] at h0 h1
    fin_cases k <;> simp only [shellCoord] at h0 h1 <;>
      exact ⟨hge0_neg (by omega), hnorm_b h0.1 (by omega) (by omega) (by omega)⟩
  · obtain ⟨h0, h1⟩ := hi01 _ hx
    simp only [Fin.isValue, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at h0 h1
    fin_cases k <;> simp only [shellCoord] at h0 h1 <;>
      exact ⟨hge1_neg (by omega), hnorm_b (by omega) (by omega) h1.1 (by omega)⟩

private lemma mem_shellStripBox_of_mem_shellAnnulus {R : ℕ} (hR : 1 ≤ R) {x : Fin 2 → ℤ}
    (hx : x ∈ shellAnnulus R) : ∃ s k : Fin 4, x ∈ shellStripBox R s k := by
  rw [mem_shellAnnulus hR] at hx
  have hle : ∀ i : Fin 2, -(4 * (R : ℤ)) ≤ x i ∧ x i ≤ 4 * (R : ℤ) := fun i ↦ by
    have := (Combinatorics.Grid.natAbs_le_intLInfNorm x i).trans hx.2; omega
  have hcoord : ∀ z : ℤ, -(4 * (R : ℤ)) ≤ z → z ≤ 4 * (R : ℤ) →
      ∃ k : Fin 4, shellCoord R k ≤ z ∧ z ≤ shellCoord R k + ((3 * R : ℕ) : ℤ) := fun z hz1 hz2 ↦ by
    by_cases h1 : z ≤ -(R : ℤ)
    · exact ⟨0, by simp [shellCoord]; omega, by simp [shellCoord]; omega⟩
    · by_cases h2 : z ≤ (R : ℤ)
      · exact ⟨1, by simp [shellCoord]; omega, by simp [shellCoord]; omega⟩
      · exact ⟨3, by simp [shellCoord]; omega, by simp [shellCoord]; omega⟩
  obtain ⟨i, hi⟩ := Combinatorics.Grid.exists_natAbs_eq_intLInfNorm (by norm_num : 0 < 2) x
  have hxi : R ≤ (x i).natAbs := hi ▸ hx.1
  fin_cases i
  · change R ≤ (x 0).natAbs at hxi
    obtain ⟨k, hk1, hk2⟩ := hcoord (x 1) (hle 1).1 (hle 1).2
    have h0_lo := (hle 0).1; have h0_hi := (hle 0).2
    rcases le_total 0 (x 0) with hx0 | hx0
    · refine ⟨0, k, mem_translatedBox.mpr fun j ↦ by
        fin_cases j
        · exact ⟨by simp; omega, by simp; omega⟩
        · exact ⟨by simp [hk1], by simp; omega⟩⟩
    · refine ⟨2, k, mem_translatedBox.mpr fun j ↦ by
        fin_cases j
        · exact ⟨by simp; omega, by simp; omega⟩
        · exact ⟨by simp [hk1], by simp; omega⟩⟩
  · change R ≤ (x 1).natAbs at hxi
    obtain ⟨k, hk1, hk2⟩ := hcoord (x 0) (hle 0).1 (hle 0).2
    have h1_lo := (hle 1).1; have h1_hi := (hle 1).2
    rcases le_total 0 (x 1) with hx1 | hx1
    · refine ⟨1, k, mem_translatedBox.mpr fun j ↦ by
        fin_cases j
        · exact ⟨by simp [hk1], by simp; omega⟩
        · exact ⟨by simp; omega, by simp; omega⟩⟩
    · refine ⟨3, k, mem_translatedBox.mpr fun j ↦ by
        fin_cases j
        · exact ⟨by simp [hk1], by simp; omega⟩
        · exact ⟨by simp; omega, by simp; omega⟩⟩

private lemma finLpNorm_shellBox_sub_mean_le {R : ℕ} (_hR : 1 ≤ R) {c : Fin 2 → ℤ} {M : ℕ}
    (hM : 1 ≤ M) (hsub : translatedBox 2 c M ⊆ shellAnnulus R) (v : (Fin 2 → ℤ) → ℝ) :
    finLpNorm (translatedBox 2 c M) 2 (fun x ↦ v x - boxMean (translatedBox 2 c M) v) ≤
      2 * (M : ℝ) * Real.sqrt (shellEnergy v R) := by
  have hpoinc := translatedBox_poincare_mean (d := 2) hM c (p := 2) (by norm_num) v
  dsimp only at hpoinc
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hm := mul_le_mul_of_nonneg_left hpoinc hMpos.le
  have hlhs : (M : ℝ) * ((1 / (M : ℝ)) * finLpNorm (translatedBox 2 c M) 2
      (fun x ↦ v x - boxMean (translatedBox 2 c M) v)) =
      finLpNorm (translatedBox 2 c M) 2 (fun x ↦ v x - boxMean (translatedBox 2 c M) v) := by
    field_simp [hMpos.ne']
  rw [hlhs] at hm
  have hconst : (2 * ((2 : ℕ) : ℝ) ^ ((2 : ℝ) - 1)) ^ ((1 : ℝ) / 2) = 2 := by
    have h4 : 2 * ((2 : ℕ) : ℝ) ^ ((2 : ℝ) - 1) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hedge : finLpNorm (translatedBoxEdges 2 c M) 2 (edgeDiff v) ≤
      Real.sqrt (shellEnergy v R) := by
    rw [finLpNorm_def, Real.sqrt_eq_rpow]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      ?_ (by norm_num)
    have h1 := sum_edgeDiff_finset_le_sum (translatedBox 2 c M) 2 v
    have h2 : ∑ x ∈ translatedBox 2 c M,
          ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |v y - v x| ^ (2 : ℝ) ≤ shellEnergy v R :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    simpa only [Real.norm_eq_abs, translatedBoxEdges_def] using h1.trans h2
  calc finLpNorm (translatedBox 2 c M) 2 (fun x ↦ v x - boxMean (translatedBox 2 c M) v)
      ≤ (M : ℝ) * (2 * finLpNorm (translatedBoxEdges 2 c M) 2 (edgeDiff v)) := by
        rwa [hconst] at hm
    _ ≤ (M : ℝ) * (2 * Real.sqrt (shellEnergy v R)) := by gcongr
    _ = 2 * (M : ℝ) * Real.sqrt (shellEnergy v R) := by ring

private lemma abs_boxMean_sub_of_overlap_shell {R : ℕ} (hR : 1 ≤ R)
    {c₀ c₁ c₂ : Fin 2 → ℤ} {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (hI₁ : translatedBox 2 c₀ R ⊆ translatedBox 2 c₁ M₁)
    (hI₂ : translatedBox 2 c₀ R ⊆ translatedBox 2 c₂ M₂)
    {R₁ R₂ : ℕ} (hsub₁ : translatedBox 2 c₁ M₁ ⊆ shellAnnulus R₁)
    (hsub₂ : translatedBox 2 c₂ M₂ ⊆ shellAnnulus R₂) (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂)
    (v : (Fin 2 → ℤ) → ℝ) :
    |boxMean (translatedBox 2 c₁ M₁) v - boxMean (translatedBox 2 c₂ M₂) v| ≤
      (2 * (M₁ : ℝ) / (R : ℝ)) * Real.sqrt (shellEnergy v R₁) +
        (2 * (M₂ : ℝ) / (R : ℝ)) * Real.sqrt (shellEnergy v R₂) := by
  have hinter := abs_boxMean_sub_boxMean_le_of_inter hI₁ hI₂
    (translatedBox_nonempty 2 c₀ R) (p := 2) (by norm_num) v
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hcard : ((translatedBox 2 c₀ R).card : ℝ) ^ (-(1 : ℝ) / 2) ≤ 1 / (R : ℝ) := by
    rw [card_translatedBox]
    have h1 : (((R + 1 : ℕ) ^ 2 : ℕ) : ℝ) = ((R : ℝ) + 1) ^ (2 : ℝ) := by
      push_cast; rw [Real.rpow_two]
    rw [h1, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (R : ℝ) + 1),
      show (2 : ℝ) * (-1 / 2) = -1 by norm_num, Real.rpow_neg_one, one_div]
    exact inv_anti₀ hRpos (by linarith)
  have hf₁ := finLpNorm_shellBox_sub_mean_le hR₁ hM₁ hsub₁ v
  have hf₂ := finLpNorm_shellBox_sub_mean_le hR₂ hM₂ hsub₂ v
  calc |boxMean (translatedBox 2 c₁ M₁) v - boxMean (translatedBox 2 c₂ M₂) v|
      ≤ (1 / (R : ℝ)) * (2 * (M₁ : ℝ) * Real.sqrt (shellEnergy v R₁) +
          2 * (M₂ : ℝ) * Real.sqrt (shellEnergy v R₂)) :=
        hinter.trans (mul_le_mul hcard (add_le_add hf₁ hf₂)
          (add_nonneg (finLpNorm_nonneg _ _ _) (finLpNorm_nonneg _ _ _)) (by positivity))
    _ = (2 * (M₁ : ℝ) / (R : ℝ)) * Real.sqrt (shellEnergy v R₁) +
          (2 * (M₂ : ℝ) / (R : ℝ)) * Real.sqrt (shellEnergy v R₂) := by ring

private lemma abs_shellStripBox_step {R : ℕ} (hR : 1 ≤ R) (s : Fin 4) (k : Fin 3)
    (v : (Fin 2 → ℤ) → ℝ) :
    |boxMean (shellStripBox R s k.castSucc) v - boxMean (shellStripBox R s k.succ) v| ≤
      12 * Real.sqrt (shellEnergy v R) := by
  let c₀ : Fin 2 → ℤ := fun i ↦
    if s = 0 ∨ s = 2 then (if i = 0 then (if s = 0 then (R : ℤ) else -4 * (R : ℤ))
      else shellCoord R k.succ)
    else (if i = 0 then shellCoord R k.succ else (if s = 1 then (R : ℤ) else -4 * (R : ℤ)))
  have h1 : translatedBox 2 c₀ R ⊆ shellStripBox R s k.castSucc := fun z hz ↦ by
    fin_cases s <;> fin_cases k <;> exact mem_translatedBox.mpr fun i ↦ by
      have := mem_translatedBox.mp hz i; fin_cases i <;> simp [c₀, shellCoord] at * <;> omega
  have h2 : translatedBox 2 c₀ R ⊆ shellStripBox R s k.succ := fun z hz ↦ by
    fin_cases s <;> fin_cases k <;> exact mem_translatedBox.mpr fun i ↦ by
      have := mem_translatedBox.mp hz i; fin_cases i <;> simp [c₀, shellCoord] at * <;> omega
  have hov : ∀ c₁ c₂ : Fin 2 → ℤ,
      shellStripBox R s k.castSucc = translatedBox 2 c₁ (3 * R) →
      shellStripBox R s k.succ = translatedBox 2 c₂ (3 * R) →
      |boxMean (shellStripBox R s k.castSucc) v - boxMean (shellStripBox R s k.succ) v| ≤
        12 * Real.sqrt (shellEnergy v R) := fun c₁ c₂ hc₁ hc₂ ↦ by
    have hsub₁ := hc₁ ▸ shellStripBox_subset_shellAnnulus hR s k.castSucc
    have hsub₂ := hc₂ ▸ shellStripBox_subset_shellAnnulus hR s k.succ
    have ho := abs_boxMean_sub_of_overlap_shell hR (by omega) (by omega)
      (hc₁ ▸ h1) (hc₂ ▸ h2) hsub₁ hsub₂ hR hR v
    have hRne : (R : ℝ) ≠ 0 := (Nat.cast_pos.mpr hR).ne'
    have hdiv : 2 * ((3 * R : ℕ) : ℝ) / (R : ℝ) = 6 := by
      push_cast; field_simp [hRne]; norm_num
    rw [← hc₁, ← hc₂, hdiv] at ho; linarith
  fin_cases s <;> exact hov _ _ rfl rfl

private lemma abs_shellStripBox_sub_cornerMean_le {R : ℕ} (hR : 1 ≤ R) (s k : Fin 4)
    (v : (Fin 2 → ℤ) → ℝ) :
    |boxMean (shellStripBox R s k) v - boxMean (cornerBox R) v| ≤
      72 * Real.sqrt (shellEnergy v R) := by
  have hstrip : ∀ s' k' : Fin 4,
      |boxMean (shellStripBox R s' k') v - boxMean (shellStripBox R s' 3) v| ≤
        36 * Real.sqrt (shellEnergy v R) := fun s' k' ↦ by
    have h0 := abs_shellStripBox_step hR s' 0 v
    have h1 := abs_shellStripBox_step hR s' 1 v
    have h2 := abs_shellStripBox_step hR s' 2 v
    have hnn := Real.sqrt_nonneg (shellEnergy v R)
    fin_cases k'
    · exact (abs_sub_le _ (boxMean (shellStripBox R s' 1) v) _).trans
        (add_le_add h0 ((abs_sub_le _ (boxMean (shellStripBox R s' 2) v) _).trans
          (add_le_add h1 h2)) |>.trans (by linarith))
    · exact (abs_sub_le _ (boxMean (shellStripBox R s' 2) v) _).trans
        ((add_le_add h1 h2).trans (by linarith))
    · exact h2.trans (by linarith)
    · simp
  have h13 : shellStripBox R 1 3 = cornerBox R := by
    ext z; simp [shellStripBox, cornerBox, shellCoord]
  have h23 : shellStripBox R 2 3 = shellStripBox R 1 0 := by ext z; simp [shellStripBox, shellCoord]
  have h33 : shellStripBox R 3 3 = shellStripBox R 0 0 := by ext z; simp [shellStripBox, shellCoord]
  fin_cases s
  · exact (hstrip 0 k).trans (by have := Real.sqrt_nonneg (shellEnergy v R); linarith)
  · rw [← h13]; exact (hstrip 1 k).trans (by have := Real.sqrt_nonneg (shellEnergy v R); linarith)
  · exact (abs_sub_le _ (boxMean (shellStripBox R 1 0) v) _).trans
      (add_le_add (h23 ▸ hstrip 2 k) (h13 ▸ hstrip 1 0) |>.trans_eq (by ring))
  · exact (abs_sub_le _ (boxMean (shellStripBox R 0 0) v) _).trans
      (add_le_add (h33 ▸ hstrip 3 k) (hstrip 0 0) |>.trans_eq (by ring))

private lemma sum_shellAnnulus_sub_cornerMean_sq_le {R : ℕ} (hR : 1 ≤ R) (v : (Fin 2 → ℤ) → ℝ) :
    ∑ x ∈ shellAnnulus R, |v x - boxMean (cornerBox R) v| ^ 2 ≤
      3000000 * (R : ℝ) ^ 2 * shellEnergy v R := by
  have hcov : shellAnnulus R ⊆ Finset.univ.biUnion fun sk : Fin 4 × Fin 4 ↦
      shellStripBox R sk.1 sk.2 := fun x hx ↦ by
    obtain ⟨s, k, hsk⟩ := mem_shellStripBox_of_mem_shellAnnulus hR hx
    exact Finset.mem_biUnion.mpr ⟨(s, k), Finset.mem_univ _, hsk⟩
  have hbox : ∀ s k : Fin 4,
      ∑ x ∈ shellStripBox R s k, |v x - boxMean (cornerBox R) v| ^ 2 ≤
        166000 * (R : ℝ) ^ 2 * shellEnergy v R := fun s k ↦ by
    have hsplit : ∀ x : Fin 2 → ℤ, |v x - boxMean (cornerBox R) v| ^ 2 ≤
        2 * |v x - boxMean (shellStripBox R s k) v| ^ 2 +
          2 * |boxMean (shellStripBox R s k) v - boxMean (cornerBox R) v| ^ 2 := fun x ↦ by
      have : v x - boxMean (cornerBox R) v =
          (v x - boxMean (shellStripBox R s k) v) +
            (boxMean (shellStripBox R s k) v - boxMean (cornerBox R) v) := by ring
      rw [this, sq_abs]
      nlinarith [sq_nonneg ((v x - boxMean (shellStripBox R s k) v) -
        (boxMean (shellStripBox R s k) v - boxMean (cornerBox R) v)),
        sq_abs (v x - boxMean (shellStripBox R s k) v),
        sq_abs (boxMean (shellStripBox R s k) v - boxMean (cornerBox R) v)]
    have h1_box : ∑ x ∈ shellStripBox R s k, |v x - boxMean (shellStripBox R s k) v| ^ 2 ≤
        36 * (R : ℝ) ^ 2 * shellEnergy v R := by
      have hs_eq : ∃ c, shellStripBox R s k = translatedBox 2 c (3 * R) := by
        fin_cases s <;> exact ⟨_, rfl⟩
      rcases hs_eq with ⟨c, hc⟩
      have hfl := finLpNorm_shellBox_sub_mean_le hR (by omega)
        (hc ▸ shellStripBox_subset_shellAnnulus hR s k) v
      have hpow := pow_le_pow_left₀ (finLpNorm_nonneg _ _ _) hfl 2
      rw [← Real.rpow_two, finLpNorm_rpow_eq (by norm_num)] at hpow
      have hsq : (2 * ((3 * R : ℕ) : ℝ) * Real.sqrt (shellEnergy v R)) ^ 2 =
          36 * (R : ℝ) ^ 2 * shellEnergy v R := by
        push_cast; rw [mul_pow, mul_pow, Real.sq_sqrt (shellEnergy_nonneg v R)]; ring
      rw [← hc] at hpow
      simpa only [Real.norm_eq_abs, Real.rpow_two] using hpow.trans_eq hsq
    have hcard : ((shellStripBox R s k).card : ℝ) ≤ 16 * (R : ℝ) ^ 2 := by
      have hs_eq : ∃ c, shellStripBox R s k = translatedBox 2 c (3 * R) := by
        fin_cases s <;> exact ⟨_, rfl⟩
      rcases hs_eq with ⟨c, hc⟩
      rw [hc, card_translatedBox]
      have hnat : (3 * R + 1) ^ 2 ≤ (4 * R) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hreal : (((3 * R + 1) ^ 2 : ℕ) : ℝ) ≤ (((4 * R) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hreal ⊢; linarith
    have h2_box := pow_le_pow_left₀ (abs_nonneg _) (abs_shellStripBox_sub_cornerMean_le hR s k v) 2
    rw [mul_pow, Real.sq_sqrt (shellEnergy_nonneg v R)] at h2_box
    calc ∑ x ∈ shellStripBox R s k, |v x - boxMean (cornerBox R) v| ^ 2
        ≤ ∑ x ∈ shellStripBox R s k,
            (2 * |v x - boxMean (shellStripBox R s k) v| ^ 2 +
              2 * |boxMean (shellStripBox R s k) v - boxMean (cornerBox R) v| ^ 2) :=
          Finset.sum_le_sum fun x _ ↦ hsplit x
      _ = 2 * ∑ x ∈ shellStripBox R s k, |v x - boxMean (shellStripBox R s k) v| ^ 2 +
            2 * ((shellStripBox R s k).card : ℝ) *
              |boxMean (shellStripBox R s k) v - boxMean (cornerBox R) v| ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 2 * (36 * (R : ℝ) ^ 2 * shellEnergy v R) +
            2 * (16 * (R : ℝ) ^ 2) * (72 ^ 2 * shellEnergy v R) := by
          gcongr
      _ ≤ 166000 * (R : ℝ) ^ 2 * shellEnergy v R := by
          have : 0 ≤ (R : ℝ) ^ 2 * shellEnergy v R :=
            mul_nonneg (sq_nonneg _) (shellEnergy_nonneg v R)
          linarith
  have hbiU : ∑ x ∈ (Finset.univ : Finset (Fin 4 × Fin 4)).biUnion
        (fun sk ↦ shellStripBox R sk.1 sk.2), |v x - boxMean (cornerBox R) v| ^ 2 ≤
      ∑ sk : Fin 4 × Fin 4, ∑ x ∈ shellStripBox R sk.1 sk.2,
        |v x - boxMean (cornerBox R) v| ^ 2 := by
    classical
    induction (Finset.univ : Finset (Fin 4 × Fin 4)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have huni := Finset.sum_union_inter (s₁ := shellStripBox R a.1 a.2)
        (s₂ := s.biUnion fun sk ↦ shellStripBox R sk.1 sk.2)
        (f := fun x ↦ |v x - boxMean (cornerBox R) v| ^ 2)
      have hinter : 0 ≤ ∑ x ∈ shellStripBox R a.1 a.2 ∩
          s.biUnion fun sk ↦ shellStripBox R sk.1 sk.2,
          |v x - boxMean (cornerBox R) v| ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
  calc ∑ x ∈ shellAnnulus R, |v x - boxMean (cornerBox R) v| ^ 2
      ≤ ∑ x ∈ (Finset.univ : Finset (Fin 4 × Fin 4)).biUnion
          (fun sk ↦ shellStripBox R sk.1 sk.2), |v x - boxMean (cornerBox R) v| ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ sq_nonneg _
    _ ≤ ∑ sk : Fin 4 × Fin 4, ∑ x ∈ shellStripBox R sk.1 sk.2,
          |v x - boxMean (cornerBox R) v| ^ 2 := hbiU
    _ ≤ ∑ _sk : Fin 4 × Fin 4, 166000 * (R : ℝ) ^ 2 * shellEnergy v R :=
        Finset.sum_le_sum fun sk _ ↦ hbox sk.1 sk.2
    _ ≤ 3000000 * (R : ℝ) ^ 2 * shellEnergy v R := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        norm_num
        have : 0 ≤ (R : ℝ) ^ 2 * shellEnergy v R :=
          mul_nonneg (sq_nonneg _) (shellEnergy_nonneg v R)
        linarith

private lemma abs_cornerMean_sub_double_le {R : ℕ} (hR : 1 ≤ R) (v : (Fin 2 → ℤ) → ℝ) :
    |boxMean (cornerBox R) v - boxMean (cornerBox (2 * R)) v| ≤
      6 * Real.sqrt (shellEnergy v R) + 12 * Real.sqrt (shellEnergy v (2 * R)) := by
  have h1 : translatedBox 2 (fun _ ↦ 2 * (R : ℤ)) R ⊆ cornerBox R := fun z hz ↦
    mem_translatedBox.mpr fun i ↦ by
      have hz0 := mem_translatedBox.mp hz 0; have hz1 := mem_translatedBox.mp hz 1
      fin_cases i
      · exact ⟨by simp; omega, by simp; omega⟩
      · exact ⟨by simp [shellCoord]; omega, by simp [shellCoord]; omega⟩
  have h2 : translatedBox 2 (fun _ ↦ 2 * (R : ℤ)) R ⊆ cornerBox (2 * R) := fun z hz ↦
    mem_translatedBox.mpr fun i ↦ by
      have hz0 := mem_translatedBox.mp hz 0; have hz1 := mem_translatedBox.mp hz 1
      fin_cases i
      · exact ⟨by simp; omega, by simp; omega⟩
      · exact ⟨by simp [shellCoord]; omega, by simp [shellCoord]; omega⟩
  have hov := abs_boxMean_sub_of_overlap_shell hR (by omega) (by omega) h1 h2
    (shellStripBox_subset_shellAnnulus hR 0 3)
    (shellStripBox_subset_shellAnnulus (by omega) 0 3) hR (by omega) v
  have hRne : (R : ℝ) ≠ 0 := (Nat.cast_pos.mpr hR).ne'
  have hd1 : 2 * ((3 * R : ℕ) : ℝ) / (R : ℝ) = 6 := by push_cast; field_simp [hRne]; norm_num
  have hd2 : 2 * ((3 * (2 * R) : ℕ) : ℝ) / (R : ℝ) = 12 := by
    push_cast; field_simp [hRne]; norm_num
  simpa only [cornerBox, shellStripBox, hd1, hd2] using hov

private lemma sq_add_le_two_sq_add_two_sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma sum_shell_log_weight_le {K : ℕ} (_hK : 3 ≤ K) (v : (Fin 2 → ℤ) → ℝ)
    {j : ℕ} (hj : j ∈ Finset.Ico K (2 * K)) :
    let μ : ℝ := boxMean (cornerBox (2 ^ (2 * K - 1))) v
    ∑ x ∈ shellAnnulus (2 ^ (j - 1)),
        |v x - μ| ^ 2 / (2 + (Combinatorics.Grid.intLInfNorm x : ℝ)) ^ 2 ≤
      6200000 * shellEnergy v (2 ^ (j - 1)) +
        210000 * (K : ℝ) * ∑ m ∈ Finset.Icc K (2 * K), shellEnergy v (2 ^ (m - 1)) := by
  intro μ
  rw [Finset.mem_Ico] at hj
  set Rj : ℕ := 2 ^ (j - 1)
  have hRj1 : 1 ≤ Rj := Nat.one_le_two_pow
  have hRj_pos : (0 : ℝ) < (Rj : ℝ) := Nat.cast_pos.mpr hRj1
  have hdiv_le : ∀ x ∈ shellAnnulus Rj,
      |v x - μ| ^ 2 / (2 + (Combinatorics.Grid.intLInfNorm x : ℝ)) ^ 2 ≤
        |v x - μ| ^ 2 / (Rj : ℝ) ^ 2 := fun x hx ↦ by
    rw [mem_shellAnnulus hRj1] at hx
    refine div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hRj_pos) ?_
    have hnat : Rj ≤ Combinatorics.Grid.intLInfNorm x := hx.1
    have hreal : (Rj : ℝ) ≤ (Combinatorics.Grid.intLInfNorm x : ℝ) := by exact_mod_cast hnat
    exact pow_le_pow_left₀ hRj_pos.le (by linarith) 2
  have hmu_chain : ∀ m : ℕ, j ≤ m → m ≤ 2 * K →
      |boxMean (cornerBox (2 ^ (j - 1))) v - boxMean (cornerBox (2 ^ (m - 1))) v| ≤
        18 * ∑ r ∈ Finset.Ico j m,
          (Real.sqrt (shellEnergy v (2 ^ (r - 1))) + Real.sqrt (shellEnergy v (2 ^ r))) := by
    intro m hjm hmK
    obtain ⟨t, rfl⟩ : ∃ t, m = j + t := ⟨m - j, by omega⟩
    induction t with
    | zero => simp
    | succ t ih =>
      have hstep := abs_cornerMean_sub_double_le (R := 2 ^ (j + t - 1)) Nat.one_le_two_pow v
      have h2eq : 2 * 2 ^ (j + t - 1) = 2 ^ (j + t) := by
        rw [← pow_succ', show j + t - 1 + 1 = j + t by omega]
      rw [h2eq] at hstep
      have h1 : |boxMean (cornerBox (2 ^ (j - 1))) v -
          boxMean (cornerBox (2 ^ (j + (t + 1) - 1))) v| ≤
          |boxMean (cornerBox (2 ^ (j - 1))) v - boxMean (cornerBox (2 ^ (j + t - 1))) v| +
          |boxMean (cornerBox (2 ^ (j + t - 1))) v - boxMean (cornerBox (2 ^ (j + t))) v| := by
        rw [show j + (t + 1) - 1 = j + t by omega]; exact abs_sub_le _ _ _
      have hIco : Finset.Ico j (j + (t + 1)) = insert (j + t) (Finset.Ico j (j + t)) := by
        ext z; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp)]
      have hih' := ih (by omega) (by omega)
      set a := Real.sqrt (shellEnergy v (2 ^ (j + t - 1)))
      set b := Real.sqrt (shellEnergy v (2 ^ (j + t)))
      have ha : 0 ≤ a := Real.sqrt_nonneg _
      have hb : 0 ≤ b := Real.sqrt_nonneg _
      have hstep' : |boxMean (cornerBox (2 ^ (j + t - 1))) v -
          boxMean (cornerBox (2 ^ (j + t))) v| ≤ 18 * (a + b) := by
        calc |boxMean (cornerBox (2 ^ (j + t - 1))) v - boxMean (cornerBox (2 ^ (j + t))) v|
            ≤ 6 * a + 12 * b := hstep
          _ ≤ 18 * (a + b) := by linarith
      calc |boxMean (cornerBox (2 ^ (j - 1))) v - boxMean (cornerBox (2 ^ (j + (t + 1) - 1))) v|
          ≤ |boxMean (cornerBox (2 ^ (j - 1))) v - boxMean (cornerBox (2 ^ (j + t - 1))) v| +
              |boxMean (cornerBox (2 ^ (j + t - 1))) v - boxMean (cornerBox (2 ^ (j + t))) v| := h1
        _ ≤ 18 * ∑ r ∈ Finset.Ico j (j + t),
                (Real.sqrt (shellEnergy v (2 ^ (r - 1))) + Real.sqrt (shellEnergy v (2 ^ r))) +
              18 * (a + b) := add_le_add hih' hstep'
        _ = 18 * ((a + b) + ∑ r ∈ Finset.Ico j (j + t),
                (Real.sqrt (shellEnergy v (2 ^ (r - 1))) + Real.sqrt (shellEnergy v (2 ^ r)))) := by
              ring
  set S_tot : ℝ := ∑ m ∈ Finset.Icc K (2 * K), shellEnergy v (2 ^ (m - 1))
  have hS_nn : 0 ≤ S_tot := Finset.sum_nonneg fun _ _ ↦ shellEnergy_nonneg _ _
  have hmu_sq : |boxMean (cornerBox Rj) v - μ| ^ 2 ≤ 1296 * (K : ℝ) * S_tot := by
    have hc := hmu_chain (2 * K) hj.2.le le_rfl
    have hcs := rpow_sum_le_card_mul_sum_rpow (Finset.Ico j (2 * K))
      (f := fun r ↦ Real.sqrt (shellEnergy v (2 ^ (r - 1))) + Real.sqrt (shellEnergy v (2 ^ r)))
      (fun _ _ ↦ add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by norm_num : (1 : ℝ) ≤ 2)
    simp only [Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at hcs
    have hcard : ((Finset.Ico j (2 * K)).card : ℝ) ≤ (K : ℝ) := by
      have : (Finset.Ico j (2 * K)).card ≤ K := by rw [Nat.card_Ico]; omega
      exact_mod_cast this
    have hsum_sq : ∑ r ∈ Finset.Ico j (2 * K),
        (Real.sqrt (shellEnergy v (2 ^ (r - 1))) + Real.sqrt (shellEnergy v (2 ^ r))) ^ 2 ≤
        4 * S_tot := by
      have hpw_r : ∀ r ∈ Finset.Ico j (2 * K),
          (Real.sqrt (shellEnergy v (2 ^ (r - 1))) + Real.sqrt (shellEnergy v (2 ^ r))) ^ 2 ≤
            2 * shellEnergy v (2 ^ (r - 1)) + 2 * shellEnergy v (2 ^ r) := fun r _ ↦ by
        nlinarith [sq_nonneg (Real.sqrt (shellEnergy v (2 ^ (r - 1))) -
          Real.sqrt (shellEnergy v (2 ^ r))),
          Real.sq_sqrt (shellEnergy_nonneg v (2 ^ (r - 1))),
          Real.sq_sqrt (shellEnergy_nonneg v (2 ^ r))]
      have hs1 : ∑ r ∈ Finset.Ico j (2 * K), shellEnergy v (2 ^ (r - 1)) ≤ S_tot :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ by
          rw [Finset.mem_Ico] at hr; rw [Finset.mem_Icc]; omega)
          fun _ _ _ ↦ shellEnergy_nonneg _ _
      have hs2 : ∑ r ∈ Finset.Ico j (2 * K), shellEnergy v (2 ^ r) ≤ S_tot := by
        have hre : ∑ r ∈ Finset.Ico j (2 * K), shellEnergy v (2 ^ r) =
            ∑ m ∈ Finset.Ico (j + 1) (2 * K + 1), shellEnergy v (2 ^ (m - 1)) := by
          refine Finset.sum_bij (fun r _ ↦ r + 1) (fun r hr ↦ ?_) (fun _ _ _ _ h ↦ by omega)
            (fun m hm ↦ ⟨m - 1, Finset.mem_Ico.mpr ⟨by
              rw [Finset.mem_Ico] at hm; omega, by rw [Finset.mem_Ico] at hm; omega⟩, by
              rw [Finset.mem_Ico] at hm; omega⟩)
            fun r _ ↦ rfl
          rw [Finset.mem_Ico] at hr ⊢; omega
        rw [hre]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ by
          rw [Finset.mem_Ico] at hm; rw [Finset.mem_Icc]; omega)
          fun _ _ _ ↦ shellEnergy_nonneg _ _
      calc ∑ r ∈ Finset.Ico j (2 * K),
            (Real.sqrt (shellEnergy v (2 ^ (r - 1))) + Real.sqrt (shellEnergy v (2 ^ r))) ^ 2
          ≤ ∑ r ∈ Finset.Ico j (2 * K),
              (2 * shellEnergy v (2 ^ (r - 1)) + 2 * shellEnergy v (2 ^ r)) :=
            Finset.sum_le_sum hpw_r
        _ = 2 * ∑ r ∈ Finset.Ico j (2 * K), shellEnergy v (2 ^ (r - 1)) +
              2 * ∑ r ∈ Finset.Ico j (2 * K), shellEnergy v (2 ^ r) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 2 * S_tot + 2 * S_tot := add_le_add (mul_le_mul_of_nonneg_left hs1 (by norm_num))
            (mul_le_mul_of_nonneg_left hs2 (by norm_num))
        _ = 4 * S_tot := by ring
    have hpow2 : |boxMean (cornerBox Rj) v - μ| ^ 2 ≤
        18 ^ 2 * (∑ r ∈ Finset.Ico j (2 * K),
          (Real.sqrt (shellEnergy v (2 ^ (r - 1))) + Real.sqrt (shellEnergy v (2 ^ r)))) ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hc 2
    have h1 : (∑ r ∈ Finset.Ico j (2 * K),
          (Real.sqrt (shellEnergy v (2 ^ (r - 1))) + Real.sqrt (shellEnergy v (2 ^ r)))) ^ 2 ≤
        (K : ℝ) * (4 * S_tot) :=
      hcs.trans (mul_le_mul hcard hsum_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Nat.cast_nonneg _))
    calc |boxMean (cornerBox Rj) v - μ| ^ 2
        ≤ 18 ^ 2 * (∑ r ∈ Finset.Ico j (2 * K),
            (Real.sqrt (shellEnergy v (2 ^ (r - 1))) + Real.sqrt (shellEnergy v (2 ^ r)))) ^ 2 :=
          hpow2
      _ ≤ 18 ^ 2 * ((K : ℝ) * (4 * S_tot)) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 1296 * (K : ℝ) * S_tot := by ring
  have hcard_shell : ((shellAnnulus Rj).card : ℝ) ≤ 81 * (Rj : ℝ) ^ 2 := by
    have hc : (shellAnnulus Rj).card ≤
        (Combinatorics.Grid.intLInfBall (0 : Fin 2 → ℤ) (4 * Rj)).card :=
      Finset.card_le_card Finset.sdiff_subset
    rw [intLInfBall_zero_eq_translatedBox, card_translatedBox] at hc
    have hnat : (2 * (4 * Rj) + 1) ^ 2 ≤ (9 * Rj) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hreal : ((shellAnnulus Rj).card : ℝ) ≤ (((9 * Rj) ^ 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (hc.trans hnat)
    simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, mul_pow,
      show (9 : ℝ) ^ 2 = 81 by norm_num] using hreal
  have hsum_ann : ∑ x ∈ shellAnnulus Rj, |v x - μ| ^ 2 ≤
      2 * (3000000 * (Rj : ℝ) ^ 2 * shellEnergy v Rj) +
        2 * (81 * (Rj : ℝ) ^ 2) * (1296 * (K : ℝ) * S_tot) := by
    have hsp : ∀ x : Fin 2 → ℤ, |v x - μ| ^ 2 ≤
        2 * |v x - boxMean (cornerBox Rj) v| ^ 2 + 2 * |boxMean (cornerBox Rj) v - μ| ^ 2 :=
      fun x ↦ by
        rw [show v x - μ = (v x - boxMean (cornerBox Rj) v) +
          (boxMean (cornerBox Rj) v - μ) by ring, sq_abs, sq_abs, sq_abs]
        exact sq_add_le_two_sq_add_two_sq _ _
    have hsa := sum_shellAnnulus_sub_cornerMean_sq_le hRj1 v
    have hterm1 : 2 * ∑ x ∈ shellAnnulus Rj, |v x - boxMean (cornerBox Rj) v| ^ 2 ≤
        2 * (3000000 * (Rj : ℝ) ^ 2 * shellEnergy v Rj) :=
      mul_le_mul_of_nonneg_left hsa (by norm_num)
    have hterm2 : 2 * ((shellAnnulus Rj).card : ℝ) * |boxMean (cornerBox Rj) v - μ| ^ 2 ≤
        2 * (81 * (Rj : ℝ) ^ 2) * (1296 * (K : ℝ) * S_tot) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hcard_shell (by norm_num)) hmu_sq
        (sq_nonneg _) (by positivity)
    calc ∑ x ∈ shellAnnulus Rj, |v x - μ| ^ 2
        ≤ ∑ x ∈ shellAnnulus Rj,
            (2 * |v x - boxMean (cornerBox Rj) v| ^ 2 + 2 * |boxMean (cornerBox Rj) v - μ| ^ 2) :=
          Finset.sum_le_sum fun x _ ↦ hsp x
      _ = 2 * ∑ x ∈ shellAnnulus Rj, |v x - boxMean (cornerBox Rj) v| ^ 2 +
            2 * ((shellAnnulus Rj).card : ℝ) * |boxMean (cornerBox Rj) v - μ| ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 2 * (3000000 * (Rj : ℝ) ^ 2 * shellEnergy v Rj) +
            2 * (81 * (Rj : ℝ) ^ 2) * (1296 * (K : ℝ) * S_tot) := add_le_add hterm1 hterm2
  have hRj2_ne : (Rj : ℝ) ^ 2 ≠ 0 := (sq_pos_of_pos hRj_pos).ne'
  have he1 : 0 ≤ shellEnergy v Rj := shellEnergy_nonneg v Rj
  have he2 : 0 ≤ (K : ℝ) * S_tot := mul_nonneg (Nat.cast_nonneg _) hS_nn
  calc ∑ x ∈ shellAnnulus Rj,
        |v x - μ| ^ 2 / (2 + (Combinatorics.Grid.intLInfNorm x : ℝ)) ^ 2
      ≤ ∑ x ∈ shellAnnulus Rj, |v x - μ| ^ 2 / (Rj : ℝ) ^ 2 := Finset.sum_le_sum hdiv_le
    _ = (∑ x ∈ shellAnnulus Rj, |v x - μ| ^ 2) / (Rj : ℝ) ^ 2 := (Finset.sum_div _ _ _).symm
    _ ≤ (2 * (3000000 * (Rj : ℝ) ^ 2 * shellEnergy v Rj) +
          2 * (81 * (Rj : ℝ) ^ 2) * (1296 * (K : ℝ) * S_tot)) / (Rj : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hsum_ann (sq_nonneg _)
    _ = 6000000 * shellEnergy v Rj + 209952 * ((K : ℝ) * S_tot) := by
        field_simp [hRj2_ne]; ring
    _ ≤ 6200000 * shellEnergy v Rj + 210000 * ((K : ℝ) * S_tot) := by linarith
    _ = 6200000 * shellEnergy v Rj + 210000 * (K : ℝ) * S_tot := by ring

/-- Density of finitely supported functions (modulo constants) in `D^{1,2}(ℤ²)`. -/
theorem exists_finSupport_tendsto_latticeGradNorm_two {v : (Fin 2 → ℤ) → ℝ}
    (hv : Summable fun x : Fin 2 → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |v y - v x| ^ 2) :
    ∀ ε > (0 : ℝ), ∃ (c : ℝ) (w : (Fin 2 → ℤ) → ℝ),
      (Function.support w).Finite ∧ latticeGradNorm 2 (fun x ↦ w x - (v x - c)) < ε := by
  intro ε hε
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfgrad_sum : Summable fun x : Fin 2 → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |v y - v x| ^ (2 : ℝ) :=
    (summable_rpow_two_iff v).mpr hv
  let fgrad : (Fin 2 → ℤ) → ℝ := fun x ↦
    ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |v y - v x| ^ (2 : ℝ)
  have hfgrad_nn : ∀ x, 0 ≤ fgrad x := fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have htail := tendsto_tail_sum_outside_ball (R := fun n : ℕ ↦ 2 ^ (n - 1)) hfgrad_nn hfgrad_sum
    (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by
      have : n - 1 + 1 ≤ 2 ^ (n - 1) := Nat.lt_pow_self (by norm_num : 1 < 2); omega⟩)
  set C_tot : ℝ := 2 + 2 * (16 / (Real.log 2) ^ 2) * (6200000 + 210000) * 3
  have hC_pos : 0 < C_tot := by positivity
  rw [Metric.tendsto_atTop] at htail
  obtain ⟨K₀, hK₀⟩ := htail (ε ^ 2 / C_tot) (div_pos (sq_pos_of_pos hε) hC_pos)
  set K : ℕ := max K₀ 3
  have hK3 : 3 ≤ K := le_max_right _ _
  have hK1 : 1 ≤ K := by omega
  let μ : ℝ := boxMean (cornerBox (2 ^ (2 * K - 1))) v
  let w : (Fin 2 → ℤ) → ℝ := fun x ↦ logCutoff K x * (v x - μ)
  refine ⟨μ, w, ?_, ?_⟩
  · refine (Combinatorics.Grid.intLInfBall (0 : Fin 2 → ℤ) (2 ^ (2 * K))).finite_toSet.subset ?_
    intro x hx
    rw [Finset.mem_coe, Combinatorics.Grid.mem_intLInfBall,
      Combinatorics.Grid.intLInfDist_zero_left]
    by_contra hgt; push Not at hgt
    have hlog0 : logCutoff K x = 0 := logCutoff_eq_zero_of_ge hK1 (by omega)
    exact hx (by simp [w, hlog0])
  · let r : (Fin 2 → ℤ) → ℝ := fun x ↦ w x - (v x - μ)
    have htail_bound : ∑' x : Fin 2 → ℤ,
        (if 2 ^ (K - 1) ≤ Combinatorics.Grid.intLInfNorm x then fgrad x else 0) <
        ε ^ 2 / C_tot := by
      have hk := hK₀ K (le_max_left _ _)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ by
        split_ifs <;> [exact hfgrad_nn _; exact le_rfl])] at hk
    have hsum_shells : ∑ m ∈ Finset.Icc K (2 * K), shellEnergy v (2 ^ (m - 1)) ≤
        3 * ∑' x : Fin 2 → ℤ,
          (if 2 ^ (K - 1) ≤ Combinatorics.Grid.intLInfNorm x then fgrad x else 0) := by
      let B : Finset (Fin 2 → ℤ) := Combinatorics.Grid.intLInfBall 0 (2 ^ (2 * K + 1)) \
        Combinatorics.Grid.intLInfBall 0 (2 ^ (K - 1) - 1)
      have hsub_B : ∀ m ∈ Finset.Icc K (2 * K), shellAnnulus (2 ^ (m - 1)) ⊆ B := by
        intro m hm x hx
        rw [Finset.mem_Icc] at hm; rw [mem_shellAnnulus Nat.one_le_two_pow] at hx
        rw [Finset.mem_sdiff, Combinatorics.Grid.mem_intLInfBall,
          Combinatorics.Grid.intLInfDist_zero_left, Combinatorics.Grid.mem_intLInfBall,
          Combinatorics.Grid.intLInfDist_zero_left]
        have hpow_lo : 2 ^ (K - 1) ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hpow_hi : 4 * 2 ^ (m - 1) ≤ 2 ^ (2 * K + 1) := by
          have h4 : 4 * 2 ^ (m - 1) = 2 ^ (m + 1) := by
            rw [show m + 1 = (m - 1) + 2 by omega, pow_add]; ring
          rw [h4]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2pos : 1 ≤ 2 ^ (K - 1) := Nat.one_le_two_pow
        have hxlo : 2 ^ (K - 1) ≤ Combinatorics.Grid.intLInfNorm x := hpow_lo.trans hx.1
        exact ⟨hx.2.trans hpow_hi, by omega⟩
      have hswap : ∑ m ∈ Finset.Icc K (2 * K), shellEnergy v (2 ^ (m - 1)) ≤
          ∑ x ∈ B, ∑ m ∈ Finset.Icc K (2 * K),
            (if x ∈ shellAnnulus (2 ^ (m - 1)) then fgrad x else 0) := by
        rw [Finset.sum_comm]
        exact le_of_eq (Finset.sum_congr rfl fun m hm ↦ by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext x
          exact ⟨fun hx ↦ Finset.mem_filter.mpr ⟨hsub_B m hm hx, hx⟩,
            fun hx ↦ (Finset.mem_filter.mp hx).2⟩)
      have hmult : ∀ x ∈ B, ∑ m ∈ Finset.Icc K (2 * K),
            (if x ∈ shellAnnulus (2 ^ (m - 1)) then fgrad x else 0) ≤ 3 * fgrad x := by
        intro x _
        have hcnt : ((Finset.Icc K (2 * K)).filter fun m ↦
            x ∈ shellAnnulus (2 ^ (m - 1))).card ≤ 3 := by
          let L : ℕ := Nat.log 2 (Combinatorics.Grid.intLInfNorm x)
          refine (Finset.card_le_card (t := Finset.Icc (L - 1) (L + 1)) fun m hm ↦ ?_).trans
            (by simp only [Nat.card_Icc]; omega)
          rw [Finset.mem_filter, Finset.mem_Icc] at hm
          rw [mem_shellAnnulus Nat.one_le_two_pow] at hm
          have hx_pos : Combinatorics.Grid.intLInfNorm x ≠ 0 := by
            have : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow; omega
          have hL1 : m - 1 ≤ L := Nat.le_log_of_pow_le (by norm_num) hm.2.1
          have h48 : 4 * 2 ^ (m - 1) < 2 ^ (m + 2) := by
            have heq : 2 ^ (m + 2) = 8 * 2 ^ (m - 1) := by
              rw [show m + 2 = (m - 1) + 3 by omega, pow_add]; ring
            have hp : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
            linarith
          have hlt : Combinatorics.Grid.intLInfNorm x < 2 ^ (m + 2) :=
            hm.2.2.trans_lt h48
          have hL2 : L < m + 2 := Nat.log_lt_of_lt_pow hx_pos hlt
          have hmK : K ≤ m := hm.1.1
          rw [Finset.mem_Icc]
          exact ⟨Nat.sub_le_of_le_add (by omega : L ≤ m + 1), by omega⟩
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcnt) (hfgrad_nn x)
      have hB_tail : ∑ x ∈ B, fgrad x ≤ ∑' x : Fin 2 → ℤ,
          (if 2 ^ (K - 1) ≤ Combinatorics.Grid.intLInfNorm x then fgrad x else 0) := by
        have hsum_t : Summable fun x : Fin 2 → ℤ ↦
            if 2 ^ (K - 1) ≤ Combinatorics.Grid.intLInfNorm x then fgrad x else 0 :=
          hfgrad_sum.of_nonneg_of_le (fun _ ↦ by split_ifs <;> [exact hfgrad_nn _; exact le_rfl])
            fun _ ↦ by split_ifs <;> [exact le_rfl; exact hfgrad_nn _]
        calc ∑ x ∈ B, fgrad x
            = ∑ x ∈ B, (if 2 ^ (K - 1) ≤ Combinatorics.Grid.intLInfNorm x then fgrad x else 0) :=
              Finset.sum_congr rfl fun x hx ↦ by
                rw [Finset.mem_sdiff, Combinatorics.Grid.mem_intLInfBall,
                  Combinatorics.Grid.intLInfDist_zero_left, Combinatorics.Grid.mem_intLInfBall,
                  Combinatorics.Grid.intLInfDist_zero_left] at hx
                push Not at hx
                exact (ite_eq_left (by omega : 2 ^ (K - 1) ≤ Combinatorics.Grid.intLInfNorm x)).symm
          _ ≤ ∑' x : Fin 2 → ℤ,
                (if 2 ^ (K - 1) ≤ Combinatorics.Grid.intLInfNorm x then fgrad x else 0) :=
              hsum_t.sum_le_tsum B fun _ _ ↦ by split_ifs <;> [exact hfgrad_nn _; exact le_rfl]
      calc ∑ m ∈ Finset.Icc K (2 * K), shellEnergy v (2 ^ (m - 1))
          ≤ ∑ x ∈ B, 3 * fgrad x := hswap.trans (Finset.sum_le_sum hmult)
        _ = 3 * ∑ x ∈ B, fgrad x := (Finset.mul_sum _ _ _).symm
        _ ≤ 3 * ∑' x : Fin 2 → ℤ,
              (if 2 ^ (K - 1) ≤ Combinatorics.Grid.intLInfNorm x then fgrad x else 0) :=
            mul_le_mul_of_nonneg_left hB_tail (by norm_num)
    let T₁ : (Fin 2 → ℤ) → ℝ := fun x ↦
      if 2 ^ (K - 1) ≤ Combinatorics.Grid.intLInfNorm x then fgrad x else 0
    let A_K : Finset (Fin 2 → ℤ) :=
      Combinatorics.Grid.intLInfBall 0 (2 ^ (2 * K)) \
        Combinatorics.Grid.intLInfBall 0 (2 ^ (K - 1) - 1)
    let T₂ : (Fin 2 → ℤ) → ℝ := fun x ↦
      if x ∈ A_K then ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
        |(logCutoff K y - logCutoff K x) * (v x - μ)| ^ (2 : ℝ) else 0
    have hT₁_sum : Summable T₁ := hfgrad_sum.of_nonneg_of_le
      (fun _ ↦ by dsimp [T₁]; split_ifs <;> [exact hfgrad_nn _; exact le_rfl])
      fun _ ↦ by dsimp [T₁]; split_ifs <;> [exact le_rfl; exact hfgrad_nn _]
    have hT₂_sum : Summable T₂ :=
      summable_of_ne_finset_zero fun x hx ↦ ite_eq_right (fun h ↦ absurd h hx)
    have hpw : ∀ x : Fin 2 → ℤ,
        ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |r y - r x| ^ (2 : ℝ) ≤ 2 * (T₁ x + T₂ x) := by
      intro x
      have hsplit_y : ∀ y ∈ SimpleGraph.intLatticeNeighbors x,
          |r y - r x| ^ (2 : ℝ) ≤ 2 * (|(logCutoff K y - 1) * (v y - v x)| ^ (2 : ℝ) +
            |(logCutoff K y - logCutoff K x) * (v x - μ)| ^ (2 : ℝ)) := fun y _ ↦ by
        rw [show r y - r x = (logCutoff K y - 1) * (v y - v x) +
          (logCutoff K y - logCutoff K x) * (v x - μ) by dsimp [r, w]; ring,
          Real.rpow_two, Real.rpow_two, Real.rpow_two, sq_abs, sq_abs, sq_abs]
        nlinarith [sq_nonneg ((logCutoff K y - 1) * (v y - v x) -
          (logCutoff K y - logCutoff K x) * (v x - μ))]
      have h1 : ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
            |(logCutoff K y - 1) * (v y - v x)| ^ (2 : ℝ) ≤ T₁ x := by
        dsimp [T₁]; split_ifs with hxK
        · refine Finset.sum_le_sum fun y _ ↦ Real.rpow_le_rpow (abs_nonneg _) ?_ (by norm_num)
          rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
            ⟨by linarith [logCutoff_nonneg K y], by linarith [logCutoff_le_one K y]⟩)
        · push Not at hxK
          refine (Finset.sum_eq_zero fun y hy ↦ ?_).le
          have hdiff := abs_intLInfNorm_sub_le_one_of_adj
            (isLatticeEdge_iff_intLatticeGraph_adj.mpr (SimpleGraph.mem_intLatticeNeighbors.mp hy))
          have hpow : 2 ^ (K - 1) + 3 ≤ 2 ^ K := by
            have : 2 ^ K = 2 * 2 ^ (K - 1) := by rw [← pow_succ', show K - 1 + 1 = K by omega]
            have : 4 ≤ 2 ^ (K - 1) := (by norm_num : 4 = 2 ^ 2) ▸
              Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          rw [logCutoff_eq_one_of_le hK1 (by omega), sub_self, zero_mul, abs_zero,
            Real.zero_rpow (by norm_num)]
      have h2 : ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
            |(logCutoff K y - logCutoff K x) * (v x - μ)| ^ (2 : ℝ) ≤ T₂ x := by
        dsimp [T₂]; split_ifs with hxA
        · exact le_rfl
        · refine (Finset.sum_eq_zero fun y hy ↦ ?_).le
          have hxy := isLatticeEdge_iff_intLatticeGraph_adj.mpr
            (SimpleGraph.mem_intLatticeNeighbors.mp hy)
          by_cases hne : logCutoff K y = logCutoff K x
          · rw [hne, sub_self, zero_mul, abs_zero, Real.zero_rpow (by norm_num)]
          · exfalso
            obtain ⟨hl1, hl2⟩ := logCutoff_sub_eq_zero_outside_annulus hK1 hxy hne
            have h2K : 2 ^ K = 2 * 2 ^ (K - 1) := by
              rw [← pow_succ', show K - 1 + 1 = K by omega]
            have h4K : 4 ≤ 2 ^ (K - 1) := (by norm_num : 4 = 2 ^ 2) ▸
              Nat.pow_le_pow_right (by norm_num) (by omega)
            have hpow : 2 ^ (K - 1) + 2 ≤ 2 ^ K := by omega
            have hx_lo : 2 ^ (K - 1) ≤ Combinatorics.Grid.intLInfNorm x := by omega
            have hx_hi : Combinatorics.Grid.intLInfNorm x ≤ 2 ^ (2 * K) := by omega
            apply hxA
            rw [Finset.mem_sdiff, Combinatorics.Grid.mem_intLInfBall,
              Combinatorics.Grid.intLInfDist_zero_left, Combinatorics.Grid.mem_intLInfBall,
              Combinatorics.Grid.intLInfDist_zero_left]
            exact ⟨hx_hi, by omega⟩
      calc ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |r y - r x| ^ (2 : ℝ)
          ≤ ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
              2 * (|(logCutoff K y - 1) * (v y - v x)| ^ (2 : ℝ) +
                |(logCutoff K y - logCutoff K x) * (v x - μ)| ^ (2 : ℝ)) :=
            Finset.sum_le_sum hsplit_y
        _ = 2 * (∑ y ∈ SimpleGraph.intLatticeNeighbors x,
              |(logCutoff K y - 1) * (v y - v x)| ^ (2 : ℝ) +
              ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
                |(logCutoff K y - logCutoff K x) * (v x - μ)| ^ (2 : ℝ)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ 2 * (T₁ x + T₂ x) := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num)
    have hr_sum : Summable fun x : Fin 2 → ℤ ↦
        ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |r y - r x| ^ (2 : ℝ) :=
      ((hT₁_sum.add hT₂_sum).mul_left 2).of_nonneg_of_le
        (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hpw
    have htsum_r := hr_sum.tsum_le_tsum hpw ((hT₁_sum.add hT₂_sum).mul_left 2)
    rw [tsum_mul_left, hT₁_sum.tsum_add hT₂_sum] at htsum_r
    have hT₂_bound : ∑' x : Fin 2 → ℤ, T₂ x ≤
        (16 / (Real.log 2) ^ 2) * (6200000 + 210000) *
          ∑ m ∈ Finset.Icc K (2 * K), shellEnergy v (2 ^ (m - 1)) := by
      have hT₂_fin : ∑' x : Fin 2 → ℤ, T₂ x =
          ∑ x ∈ A_K, ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
            |(logCutoff K y - logCutoff K x) * (v x - μ)| ^ (2 : ℝ) := by
        rw [tsum_eq_sum (s := A_K)]
        · exact Finset.sum_congr rfl fun x hx ↦ ite_eq_left hx
        · intro x hx; exact ite_eq_right (fun h ↦ absurd h hx)
      have hT₂_edge : ∑ x ∈ A_K, ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
            |(logCutoff K y - logCutoff K x) * (v x - μ)| ^ (2 : ℝ) ≤
          (16 / ((K : ℝ) ^ 2 * (Real.log 2) ^ 2)) *
            ∑ x ∈ A_K, |v x - μ| ^ 2 / (2 + (Combinatorics.Grid.intLInfNorm x : ℝ)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ ↦ ?_
        have hinner : ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
              |(logCutoff K y - logCutoff K x) * (v x - μ)| ^ (2 : ℝ) ≤
            ∑ _y ∈ SimpleGraph.intLatticeNeighbors x,
              (4 / ((K : ℝ) ^ 2 * (Real.log 2) ^ 2)) *
                (|v x - μ| ^ 2 / (2 + (Combinatorics.Grid.intLInfNorm x : ℝ)) ^ 2) := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          have hxy := isLatticeEdge_iff_intLatticeGraph_adj.mpr
            (SimpleGraph.mem_intLatticeNeighbors.mp hy)
          rw [abs_mul, Real.rpow_two, mul_pow]
          have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_logCutoff_sub_le hK1 hxy) 2
          calc |logCutoff K y - logCutoff K x| ^ 2 * |v x - μ| ^ 2
              ≤ (2 / ((K : ℝ) * Real.log 2 *
                  (2 + (Combinatorics.Grid.intLInfNorm x : ℝ)))) ^ 2 * |v x - μ| ^ 2 :=
                mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
            _ = (4 / ((K : ℝ) ^ 2 * (Real.log 2) ^ 2)) *
                  (|v x - μ| ^ 2 / (2 + (Combinatorics.Grid.intLInfNorm x : ℝ)) ^ 2) := by
                field_simp; ring
        refine hinner.trans_eq ?_
        rw [Finset.sum_const, SimpleGraph.card_intLatticeNeighbors]
        norm_num [nsmul_eq_mul]; ring
      have hAK_cov : A_K ⊆ (Finset.Ico K (2 * K)).biUnion
          fun j ↦ shellAnnulus (2 ^ (j - 1)) := fun x hx ↦ by
        rw [Finset.mem_sdiff, Combinatorics.Grid.mem_intLInfBall,
          Combinatorics.Grid.intLInfDist_zero_left, Combinatorics.Grid.mem_intLInfBall,
          Combinatorics.Grid.intLInfDist_zero_left] at hx
        push Not at hx
        set t : ℕ := 2 + Combinatorics.Grid.intLInfNorm x
        have hx_lo0 : 2 ^ (K - 1) ≤ Combinatorics.Grid.intLInfNorm x := by
          have : 1 ≤ 2 ^ (K - 1) := Nat.one_le_two_pow; omega
        by_cases htK : t < 2 ^ K
        · refine Finset.mem_biUnion.mpr ⟨K, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, ?_⟩
          rw [mem_shellAnnulus Nat.one_le_two_pow]
          have h4eq : 2 ^ K ≤ 4 * 2 ^ (K - 1) := by
            have h2k : 2 ^ K = 2 * 2 ^ (K - 1) := by
              rw [← pow_succ', show K - 1 + 1 = K by omega]
            omega
          exact ⟨hx_lo0, by dsimp [t] at htK; omega⟩
        · have hlo : 2 ^ K ≤ t := Nat.le_of_not_lt htK
          let j : ℕ := min (Nat.log 2 t) (2 * K - 1)
          have hjIco : j ∈ Finset.Ico K (2 * K) := Finset.mem_Ico.mpr
            ⟨le_min (Nat.le_log_of_pow_le (by norm_num) hlo) (by omega),
              Nat.lt_of_le_of_lt (min_le_right _ _) (by omega)⟩
          refine Finset.mem_biUnion.mpr ⟨j, hjIco, ?_⟩
          rw [mem_shellAnnulus Nat.one_le_two_pow]
          have hjK : K ≤ j := (Finset.mem_Ico.mp hjIco).1
          have h2j_le : 2 ^ (j - 1) + 2 ≤ 2 ^ j := by
            have : 2 ^ j = 2 * 2 ^ (j - 1) := by rw [← pow_succ', show j - 1 + 1 = j by omega]
            have : 2 ≤ 2 ^ (j - 1) := (by norm_num : 2 = 2 ^ 1) ▸
              Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          have h2j_pow : 2 ^ j ≤ t := by
            rcases le_total (Nat.log 2 t) (2 * K - 1) with hl | hl
            · dsimp [j]; rw [min_eq_left hl]; exact Nat.pow_log_le_self 2 (by omega)
            · dsimp [j]; rw [min_eq_right hl]
              exact (Nat.pow_le_pow_right (by norm_num) hl).trans (Nat.pow_log_le_self 2 (by omega))
          have hlo_j : 2 ^ (j - 1) ≤ Combinatorics.Grid.intLInfNorm x := by
            have : 2 ^ (j - 1) + 2 ≤ 2 + Combinatorics.Grid.intLInfNorm x := h2j_le.trans h2j_pow
            omega
          have h4_le : Combinatorics.Grid.intLInfNorm x ≤ 4 * 2 ^ (j - 1) := by
            rcases le_total (2 * K - 1) (Nat.log 2 t) with hl | hl
            · have hj_eq : j = 2 * K - 1 := by dsimp [j]; exact min_eq_right hl
              have h4eq : 4 * 2 ^ (j - 1) = 2 ^ (2 * K) := by
                rw [hj_eq, show 4 * 2 ^ (2 * K - 1 - 1) = 2 ^ 2 * 2 ^ (2 * K - 2) by
                  rw [show 2 * K - 1 - 1 = 2 * K - 2 by omega]; norm_num,
                  ← pow_add, show 2 + (2 * K - 2) = 2 * K by omega]
              omega
            · have hj_eq : j = Nat.log 2 t := by dsimp [j]; exact min_eq_left hl
              have hlt : t < 2 ^ (j + 1) := by
                rw [hj_eq]; exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) t
              have h4eq : 4 * 2 ^ (j - 1) = 2 ^ (j + 1) := by
                rw [show j + 1 = (j - 1) + 2 by omega, pow_add]; ring
              omega
          exact ⟨hlo_j, h4_le⟩
      have hbiU : ∑ x ∈ (Finset.Ico K (2 * K)).biUnion (fun j ↦ shellAnnulus (2 ^ (j - 1))),
            |v x - μ| ^ 2 / (2 + (Combinatorics.Grid.intLInfNorm x : ℝ)) ^ 2 ≤
          ∑ j ∈ Finset.Ico K (2 * K), ∑ x ∈ shellAnnulus (2 ^ (j - 1)),
            |v x - μ| ^ 2 / (2 + (Combinatorics.Grid.intLInfNorm x : ℝ)) ^ 2 := by
        classical
        induction Finset.Ico K (2 * K) using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          have huni := Finset.sum_union_inter (s₁ := shellAnnulus (2 ^ (a - 1)))
            (s₂ := s.biUnion fun j ↦ shellAnnulus (2 ^ (j - 1)))
            (f := fun x ↦ |v x - μ| ^ 2 / (2 + (Combinatorics.Grid.intLInfNorm x : ℝ)) ^ 2)
          have hinter : 0 ≤ ∑ x ∈ shellAnnulus (2 ^ (a - 1)) ∩
              s.biUnion fun j ↦ shellAnnulus (2 ^ (j - 1)),
              |v x - μ| ^ 2 / (2 + (Combinatorics.Grid.intLInfNorm x : ℝ)) ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
          linarith
      have hsum_Ico : ∑ j ∈ Finset.Ico K (2 * K),
            (6200000 * shellEnergy v (2 ^ (j - 1)) +
              210000 * (K : ℝ) * ∑ m ∈ Finset.Icc K (2 * K), shellEnergy v (2 ^ (m - 1))) ≤
          (6200000 + 210000) * (K : ℝ) ^ 2 *
            ∑ m ∈ Finset.Icc K (2 * K), shellEnergy v (2 ^ (m - 1)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, show 2 * K - K = K by omega,
          nsmul_eq_mul, ← Finset.mul_sum]
        have hs_sub : ∑ j ∈ Finset.Ico K (2 * K), shellEnergy v (2 ^ (j - 1)) ≤
            ∑ m ∈ Finset.Icc K (2 * K), shellEnergy v (2 ^ (m - 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by
            rw [Finset.mem_Ico] at hj; rw [Finset.mem_Icc]; omega)
            fun _ _ _ ↦ shellEnergy_nonneg _ _
        have h1_le : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
          nlinarith
        have hs_nn : 0 ≤ ∑ m ∈ Finset.Icc K (2 * K), shellEnergy v (2 ^ (m - 1)) :=
          Finset.sum_nonneg fun _ _ ↦ shellEnergy_nonneg _ _
        calc 6200000 * ∑ j ∈ Finset.Ico K (2 * K), shellEnergy v (2 ^ (j - 1)) +
              (K : ℝ) * (210000 * (K : ℝ) * ∑ m ∈ Finset.Icc K (2 * K), shellEnergy v (2 ^ (m - 1)))
            ≤ 6200000 * (1 * ∑ m ∈ Finset.Icc K (2 * K), shellEnergy v (2 ^ (m - 1))) +
                210000 * (K : ℝ) ^ 2 * ∑ m ∈ Finset.Icc K (2 * K), shellEnergy v (2 ^ (m - 1)) := by
              nlinarith [hs_sub]
          _ ≤ 6200000 * ((K : ℝ) ^ 2 * ∑ m ∈ Finset.Icc K (2 * K), shellEnergy v (2 ^ (m - 1))) +
                210000 * (K : ℝ) ^ 2 * ∑ m ∈ Finset.Icc K (2 * K), shellEnergy v (2 ^ (m - 1)) := by
              nlinarith [mul_le_mul_of_nonneg_right h1_le hs_nn]
          _ = (6200000 + 210000) * (K : ℝ) ^ 2 *
                ∑ m ∈ Finset.Icc K (2 * K), shellEnergy v (2 ^ (m - 1)) := by ring
      have hAK_le : ∑ x ∈ A_K, |v x - μ| ^ 2 / (2 + (Combinatorics.Grid.intLInfNorm x : ℝ)) ^ 2 ≤
          (6200000 + 210000) * (K : ℝ) ^ 2 *
            ∑ m ∈ Finset.Icc K (2 * K), shellEnergy v (2 ^ (m - 1)) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hAK_cov fun _ _ _ ↦
          div_nonneg (sq_nonneg _) (sq_nonneg _)).trans
          (hbiU.trans ((Finset.sum_le_sum fun j hj ↦ sum_shell_log_weight_le hK3 v hj).trans
            hsum_Ico))
      have hK_ne : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK1).ne'
      calc ∑' x : Fin 2 → ℤ, T₂ x
          = ∑ x ∈ A_K, ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
              |(logCutoff K y - logCutoff K x) * (v x - μ)| ^ (2 : ℝ) := hT₂_fin
        _ ≤ (16 / ((K : ℝ) ^ 2 * (Real.log 2) ^ 2)) *
              ∑ x ∈ A_K, |v x - μ| ^ 2 / (2 + (Combinatorics.Grid.intLInfNorm x : ℝ)) ^ 2 :=
            hT₂_edge
        _ ≤ (16 / ((K : ℝ) ^ 2 * (Real.log 2) ^ 2)) *
              ((6200000 + 210000) * (K : ℝ) ^ 2 *
                ∑ m ∈ Finset.Icc K (2 * K), shellEnergy v (2 ^ (m - 1))) :=
            mul_le_mul_of_nonneg_left hAK_le (by positivity)
        _ = (16 / (Real.log 2) ^ 2) * (6200000 + 210000) *
              ∑ m ∈ Finset.Icc K (2 * K), shellEnergy v (2 ^ (m - 1)) := by
            field_simp [hK_ne]
    have hgrad_sq : latticeGradNorm 2 r ^ 2 < ε ^ 2 := by
      rw [← Real.rpow_two, latticeGradNorm_rpow_eq (by norm_num : (0 : ℝ) < 2)]
      have h1 : ∑' x : Fin 2 → ℤ, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |r y - r x| ^ (2 : ℝ) ≤
          C_tot * ∑' x : Fin 2 → ℤ, T₁ x := by
        have h2 := hT₂_bound.trans (mul_le_mul_of_nonneg_left hsum_shells (by positivity))
        calc ∑' x : Fin 2 → ℤ, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |r y - r x| ^ (2 : ℝ)
            ≤ 2 * (∑' x : Fin 2 → ℤ, T₁ x + ∑' x : Fin 2 → ℤ, T₂ x) := htsum_r
          _ ≤ 2 * (∑' x : Fin 2 → ℤ, T₁ x +
                (16 / (Real.log 2) ^ 2) * (6200000 + 210000) * (3 * ∑' x : Fin 2 → ℤ, T₁ x)) := by
              gcongr
          _ = C_tot * ∑' x : Fin 2 → ℤ, T₁ x := by dsimp [C_tot]; ring
      exact h1.trans_lt (by simpa [mul_comm, mul_div_cancel₀ _ hC_pos.ne'] using
        mul_lt_mul_of_pos_left htail_bound hC_pos)
    rw [← Real.sqrt_sq (latticeGradNorm_nonneg 2 r), ← Real.sqrt_sq hε.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hgrad_sq

end DensityTwoD

end DiscreteBox
