/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LatticeSobolev.Logarithmic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Shifted Critical Discrete Sobolev Inequality and $D^{1,p}$ Density for $1 < p < d$

This module develops the shifted critical discrete Sobolev inequality on $\mathbb{Z}^d$ for
$1 < p < d$ (including the $d = 3, p = 2, p^* = 6$ specialization) and the density of finitely
supported functions modulo constants in $D^{1,p}(\mathbb{Z}^d)$ ($1 < p < d$).

## Main declarations

* **Radial cutoffs and shifted critical Sobolev inequality (`1 < p < d`)**:
  `DiscreteBox.boxCutoff`, `DiscreteBox.lattice_sobolev_critical_shift`,
  `DiscreteBox.lattice_sobolev_six_shift`, `DiscreteBox.lattice_sobolev_six_shift_fin`.
* **Density of finite-support functions modulo constants (`1 < p < d`)**:
  `DiscreteBox.tendsto_boxCutoff_latticeGradNorm_of_memℓp`,
  `DiscreteBox.tendsto_cutoff_latticeGradNorm`.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal

namespace DiscreteBox

open PaperLib.DiscreteBox

/-! ### Shifted critical discrete Sobolev inequality (`1 < p < d`) -/

section ShiftedCriticalSobolev

private lemma finLpNorm_intLInfBall_sub_mean_le {d R : ℕ} (hR : 1 ≤ R) {p : ℝ} (hp : 1 ≤ p)
    {v : (Fin d → ℤ) → ℝ}
    (hv : Summable fun x : Fin d → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |v y - v x| ^ p) :
    finLpNorm (Combinatorics.Grid.intLInfBall 0 R) p
        (fun x ↦ v x - boxMean (Combinatorics.Grid.intLInfBall 0 R) v) ≤
      2 * (R : ℝ) * (2 * (d : ℝ) ^ (p - 1)) ^ (1 / p) * latticeGradNorm p v := by
  have h := finLpNorm_translatedBox_sub_mean_le (d := d) (N := 2 * R) (by omega)
    (fun _ ↦ -(R : ℤ)) hp hv
  rw [← intLInfBall_zero_eq_translatedBox] at h
  simpa [Nat.cast_mul, Nat.cast_ofNat] using h

private lemma abs_boxMean_intLInfBall_sub_le {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {v : (Fin d → ℤ) → ℝ}
    (hv : Summable fun x : Fin d → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |v y - v x| ^ p)
    {R₁ R₂ : ℕ} (hR₁ : 1 ≤ R₁) (hR₁₂ : R₁ ≤ R₂) :
    |boxMean (Combinatorics.Grid.intLInfBall 0 R₁) v -
        boxMean (Combinatorics.Grid.intLInfBall 0 R₂) v| ≤
      2 * (2 * (d : ℝ) ^ (p - 1)) ^ (1 / p) * (R₂ : ℝ) * (R₁ : ℝ) ^ (-((d : ℝ) / p)) *
        latticeGradNorm p v := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hR₂ : 1 ≤ R₂ := hR₁.trans hR₁₂
  have hmean := abs_boxMean_sub_le_of_subset (Combinatorics.Grid.intLInfBall_mono 0 hR₁₂)
    ⟨0, Combinatorics.Grid.self_mem_intLInfBall 0 R₁⟩ hp v
  have hR₁_pos : (0 : ℝ) < (R₁ : ℝ) := Nat.cast_pos.mpr hR₁
  have hcard_ge : (R₁ : ℝ) ^ ((d : ℝ) / p) ≤
      ((Combinatorics.Grid.intLInfBall (0 : Fin d → ℤ) R₁).card : ℝ) ^ (1 / p) := by
    have hcard_nat : R₁ ^ d ≤ (2 * R₁ + 1) ^ d := Nat.pow_le_pow_left (by omega) d
    have h1 : (R₁ : ℝ) ^ (d : ℝ) ≤
        ((Combinatorics.Grid.intLInfBall (0 : Fin d → ℤ) R₁).card : ℝ) := by
      rw [intLInfBall_zero_eq_translatedBox, card_translatedBox]
      simpa [Real.rpow_natCast] using (Nat.cast_le (α := ℝ).mpr hcard_nat)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hR₁_pos.le _) h1 (one_div_nonneg.mpr hp0.le)
    rwa [← Real.rpow_mul hR₁_pos.le, mul_one_div] at h2
  have hcard_pow : ((Combinatorics.Grid.intLInfBall (0 : Fin d → ℤ) R₁).card : ℝ) ^ (-1 / p) ≤
      (R₁ : ℝ) ^ (-((d : ℝ) / p)) := by
    have hc_pos : 0 < ((Combinatorics.Grid.intLInfBall (0 : Fin d → ℤ) R₁).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨0, Combinatorics.Grid.self_mem_intLInfBall 0 R₁⟩)
    have hinv := inv_anti₀ (Real.rpow_pos_of_pos hR₁_pos ((d : ℝ) / p)) hcard_ge
    rw [← Real.rpow_neg hc_pos.le, ← Real.rpow_neg hR₁_pos.le] at hinv
    simpa only [neg_div] using hinv
  have hfin_le := finLpNorm_intLInfBall_sub_mean_le hR₂ hp hv
  have hfn_nn : 0 ≤ finLpNorm (Combinatorics.Grid.intLInfBall (0 : Fin d → ℤ) R₂) p
      (fun x ↦ v x - boxMean (Combinatorics.Grid.intLInfBall 0 R₂) v) :=
    finLpNorm_nonneg _ _ _
  calc |boxMean (Combinatorics.Grid.intLInfBall 0 R₁) v -
          boxMean (Combinatorics.Grid.intLInfBall 0 R₂) v|
      ≤ ((Combinatorics.Grid.intLInfBall (0 : Fin d → ℤ) R₁).card : ℝ) ^ (-1 / p) *
          finLpNorm (Combinatorics.Grid.intLInfBall 0 R₂) p
            (fun x ↦ v x - boxMean (Combinatorics.Grid.intLInfBall 0 R₂) v) := hmean
    _ ≤ (R₁ : ℝ) ^ (-((d : ℝ) / p)) *
          (2 * (R₂ : ℝ) * (2 * (d : ℝ) ^ (p - 1)) ^ (1 / p) * latticeGradNorm p v) :=
        mul_le_mul hcard_pow hfin_le hfn_nn (Real.rpow_nonneg hR₁_pos.le _)
    _ = 2 * (2 * (d : ℝ) ^ (p - 1)) ^ (1 / p) * (R₂ : ℝ) * (R₁ : ℝ) ^ (-((d : ℝ) / p)) *
          latticeGradNorm p v := by ring

private lemma exists_tendsto_boxMean_intLInfBall {d : ℕ} {p : ℝ} (hp : 1 < p) (hpd : p < (d : ℝ))
    {v : (Fin d → ℤ) → ℝ}
    (hv : Summable fun x : Fin d → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |v y - v x| ^ p) :
    ∃ vInf : ℝ, Filter.Tendsto
      (fun R : ℕ ↦ boxMean (Combinatorics.Grid.intLInfBall (0 : Fin d → ℤ) R) v)
      Filter.atTop (nhds vInf) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  set C₀ : ℝ := 2 * (2 * (d : ℝ) ^ (p - 1)) ^ (1 / p) * latticeGradNorm p v
  have hC₀_nn : 0 ≤ C₀ := mul_nonneg (by positivity) (latticeGradNorm_nonneg p v)
  set r : ℝ := (2 : ℝ) ^ (1 - (d : ℝ) / p)
  have hexp_neg : 1 - (d : ℝ) / p < 0 := by
    have : 1 < (d : ℝ) / p := (one_lt_div hp0).mpr hpd
    linarith
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hexp_neg
  have hpow_rk : ∀ k : ℕ,
      ((2 ^ (k + 1) : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ (-((d : ℝ) / p)) = 2 * r ^ k := by
    intro k
    have h2k : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ (k : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
    have h2k1 : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ (k : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ', Real.rpow_natCast]
    have hrk : r ^ k = (2 : ℝ) ^ ((k : ℝ) * (1 - (d : ℝ) / p)) := by
      dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
    rw [h2k, h2k1, mul_assoc, hrk, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 2; ring
  have hcauchy : CauchySeq
      (fun k : ℕ ↦ boxMean (Combinatorics.Grid.intLInfBall (0 : Fin d → ℤ) (2 ^ k)) v) := by
    refine cauchySeq_of_le_geometric r (2 * C₀) hr_lt fun k ↦ ?_
    have hle := abs_boxMean_intLInfBall_sub_le hp.le hv (R₁ := 2 ^ k) (R₂ := 2 ^ (k + 1))
      Nat.one_le_two_pow (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))
    rw [Real.dist_eq]
    calc |boxMean (Combinatorics.Grid.intLInfBall 0 (2 ^ k)) v -
            boxMean (Combinatorics.Grid.intLInfBall 0 (2 ^ (k + 1))) v|
        ≤ C₀ * (((2 ^ (k + 1) : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ (-((d : ℝ) / p))) := by
          dsimp [C₀]; linarith [hle]
      _ = (2 * C₀) * r ^ k := by rw [hpow_rk k]; ring
  obtain ⟨vInf, hvInf⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨vInf, ?_⟩
  rw [Metric.tendsto_atTop] at hvInf ⊢
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := hvInf (ε / 2) (half_pos hε)
  have hpow_lim : Filter.Tendsto (fun k : ℕ ↦ (4 * C₀) * r ^ k) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt)
  rw [Metric.tendsto_atTop] at hpow_lim
  obtain ⟨K₂, hK₂⟩ := hpow_lim (ε / 2) (half_pos hε)
  refine ⟨2 ^ (max K₁ K₂), fun R hR ↦ ?_⟩
  set k : ℕ := Nat.log 2 R
  have hk_ge : max K₁ K₂ ≤ k := Nat.le_log_of_pow_le (by norm_num) hR
  have h2k_le : 2 ^ k ≤ R := Nat.pow_log_le_self 2 (by
    have : 0 < 2 ^ (max K₁ K₂) := pow_pos (by norm_num) _
    omega)
  have hR_le : R ≤ 2 ^ (k + 1) := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) R).le
  have hgap := abs_boxMean_intLInfBall_sub_le hp.le hv (R₁ := R) (R₂ := 2 ^ (k + 1))
    (Nat.one_le_two_pow.trans h2k_le) hR_le
  have hR_pow_le : (R : ℝ) ^ (-((d : ℝ) / p)) ≤ ((2 ^ k : ℕ) : ℝ) ^ (-((d : ℝ) / p)) := by
    apply Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr Nat.one_le_two_pow)
    · exact_mod_cast h2k_le
    · have : 0 ≤ (d : ℝ) / p := by positivity
      linarith
  have hmul_le : ((2 ^ (k + 1) : ℕ) : ℝ) * (R : ℝ) ^ (-((d : ℝ) / p)) ≤ 2 * r ^ k :=
    (mul_le_mul_of_nonneg_left hR_pow_le (Nat.cast_nonneg _)).trans_eq (hpow_rk k)
  have hgap2 : |boxMean (Combinatorics.Grid.intLInfBall 0 R) v -
        boxMean (Combinatorics.Grid.intLInfBall 0 (2 ^ (k + 1))) v| < ε / 2 := by
    have hle1 : |boxMean (Combinatorics.Grid.intLInfBall 0 R) v -
          boxMean (Combinatorics.Grid.intLInfBall 0 (2 ^ (k + 1))) v| ≤ (4 * C₀) * r ^ k := by
      calc |boxMean (Combinatorics.Grid.intLInfBall 0 R) v -
              boxMean (Combinatorics.Grid.intLInfBall 0 (2 ^ (k + 1))) v|
          ≤ C₀ * (((2 ^ (k + 1) : ℕ) : ℝ) * (R : ℝ) ^ (-((d : ℝ) / p))) := by
            dsimp [C₀]; linarith [hgap]
        _ ≤ C₀ * (2 * r ^ k) := mul_le_mul_of_nonneg_left hmul_le hC₀_nn
        _ ≤ (4 * C₀) * r ^ k := by
            have : 0 ≤ C₀ * r ^ k := mul_nonneg hC₀_nn (pow_nonneg hr_pos.le k)
            linarith
    have hk2 := hK₂ k ((le_max_right K₁ K₂).trans hk_ge)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (pow_nonneg hr_pos.le k))]
      at hk2
    exact hle1.trans_lt hk2
  have hlim2 := hK₁ (k + 1) ((le_max_left K₁ K₂).trans (hk_ge.trans (Nat.le_succ k)))
  rw [Real.dist_eq] at hlim2 ⊢
  exact (abs_sub_le _ _ _).trans_lt (by linarith)

/-- Piecewise-linear radial cutoff on `ℤ^d`: `1` on `intLInfBall 0 N`, `0` outside
`intLInfBall 0 (2 * N - 1)`. -/
noncomputable def boxCutoff {d : ℕ} (N : ℕ) (x : Fin d → ℤ) : ℝ :=
  max 0 (min 1 (2 - (Combinatorics.Grid.intLInfNorm x : ℝ) / (N : ℝ)))

lemma boxCutoff_nonneg {d : ℕ} (N : ℕ) (x : Fin d → ℤ) : 0 ≤ boxCutoff N x := le_max_left _ _

lemma boxCutoff_le_one {d : ℕ} (N : ℕ) (x : Fin d → ℤ) : boxCutoff N x ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

lemma boxCutoff_eq_one_of_le {d N : ℕ} (hN : 1 ≤ N) {x : Fin d → ℤ}
    (hx : Combinatorics.Grid.intLInfNorm x ≤ N) : boxCutoff N x = 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdiv : (Combinatorics.Grid.intLInfNorm x : ℝ) / (N : ℝ) ≤ 1 :=
    (div_le_one hN_pos).mpr (by exact_mod_cast hx)
  have h1 : 1 ≤ 2 - (Combinatorics.Grid.intLInfNorm x : ℝ) / (N : ℝ) := by linarith
  simp [boxCutoff, min_eq_left h1]

lemma boxCutoff_eq_zero_of_ge {d N : ℕ} (hN : 1 ≤ N) {x : Fin d → ℤ}
    (hx : 2 * N ≤ Combinatorics.Grid.intLInfNorm x) : boxCutoff N x = 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdiv : 2 ≤ (Combinatorics.Grid.intLInfNorm x : ℝ) / (N : ℝ) :=
    (le_div_iff₀ hN_pos).mpr (by exact_mod_cast hx)
  have hle1 : 2 - (Combinatorics.Grid.intLInfNorm x : ℝ) / (N : ℝ) ≤ 1 := by linarith
  have hle0 : 2 - (Combinatorics.Grid.intLInfNorm x : ℝ) / (N : ℝ) ≤ 0 := by linarith
  simp [boxCutoff, min_eq_right hle1, hle0]

lemma abs_clamp01_sub_le (a b : ℝ) :
    |max (0 : ℝ) (min 1 a) - max (0 : ℝ) (min 1 b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this b a (le_of_not_ge hab)
  have hmin : min (1 : ℝ) a ≤ min 1 b := min_le_min le_rfl hab
  have hmax : max (0 : ℝ) (min 1 a) ≤ max 0 (min 1 b) := max_le_max le_rfl hmin
  rw [abs_sub_comm (max 0 (min 1 a)), abs_sub_comm a b,
    abs_of_nonneg (sub_nonneg.mpr hmax), abs_of_nonneg (sub_nonneg.mpr hab)]
  rcases le_total (min (1 : ℝ) b) 0 with hb0 | hb0
  · have ha0 : min (1 : ℝ) a ≤ 0 := hmin.trans hb0
    simp only [max_eq_left ha0, max_eq_left hb0, sub_self]; linarith
  · rcases le_total (min (1 : ℝ) a) 0 with ha0 | ha0
    · rw [max_eq_left ha0, max_eq_right hb0, sub_zero]
      have : a ≤ 0 := by
        rcases le_total a 1 with h | h
        · rwa [min_eq_right h] at ha0
        · linarith [min_eq_left h ▸ ha0]
      exact (min_le_right 1 b).trans (by linarith)
    · rw [max_eq_right ha0, max_eq_right hb0]
      rcases le_total b 1 with hb1 | hb1
      · rw [min_eq_right hb1, min_eq_right (hab.trans hb1)]
      · rw [min_eq_left hb1]
        rcases le_total a 1 with ha1 | ha1
        · rw [min_eq_right ha1]; linarith
        · rw [min_eq_left ha1]; linarith

lemma abs_boxCutoff_sub_le {d N : ℕ} (hN : 1 ≤ N) {x y : Fin d → ℤ} (hxy : IsLatticeEdge x y) :
    |boxCutoff N y - boxCutoff N x| ≤ 1 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1 := abs_clamp01_sub_le
    (2 - (Combinatorics.Grid.intLInfNorm y : ℝ) / (N : ℝ))
    (2 - (Combinatorics.Grid.intLInfNorm x : ℝ) / (N : ℝ))
  have hsub : |(2 - (Combinatorics.Grid.intLInfNorm y : ℝ) / (N : ℝ)) -
      (2 - (Combinatorics.Grid.intLInfNorm x : ℝ) / (N : ℝ))| =
      |(Combinatorics.Grid.intLInfNorm y : ℝ) - (Combinatorics.Grid.intLInfNorm x : ℝ)| /
        (N : ℝ) := by
    rw [show (2 - (Combinatorics.Grid.intLInfNorm y : ℝ) / (N : ℝ)) -
        (2 - (Combinatorics.Grid.intLInfNorm x : ℝ) / (N : ℝ)) =
        -(((Combinatorics.Grid.intLInfNorm y : ℝ) -
          (Combinatorics.Grid.intLInfNorm x : ℝ)) / (N : ℝ)) by ring,
      abs_neg, abs_div, abs_of_pos hN_pos]
  have hnorm : |(Combinatorics.Grid.intLInfNorm y : ℝ) -
      (Combinatorics.Grid.intLInfNorm x : ℝ)| ≤ 1 := by
    have hz := abs_intLInfNorm_sub_le_one_of_adj hxy
    have hnat : |((Combinatorics.Grid.intLInfNorm y : ℤ) -
        (Combinatorics.Grid.intLInfNorm x : ℤ))| ≤ 1 := by
      rw [← Int.natCast_natAbs]; exact_mod_cast hz
    exact_mod_cast hnat
  exact h1.trans (hsub.trans_le (div_le_div_of_nonneg_right hnorm hN_pos.le))

private lemma boxCutoff_sub_eq_zero_outside_annulus {d N : ℕ} (hN : 1 ≤ N) {x y : Fin d → ℤ}
    (hxy : IsLatticeEdge x y) (hne : boxCutoff N y ≠ boxCutoff N x) :
    N ≤ Combinatorics.Grid.intLInfNorm x ∧ Combinatorics.Grid.intLInfNorm x ≤ 2 * N := by
  have hdiff := abs_intLInfNorm_sub_le_one_of_adj hxy
  constructor
  · by_contra hlt; push Not at hlt
    exact hne ((boxCutoff_eq_one_of_le hN (by omega)).trans
      (boxCutoff_eq_one_of_le hN (by omega)).symm)
  · by_contra hgt; push Not at hgt
    exact hne ((boxCutoff_eq_zero_of_ge hN (by omega)).trans
      (boxCutoff_eq_zero_of_ge hN (by omega)).symm)

private lemma rpow_add_le_rpow_sum {p : ℝ} (hp : 1 ≤ p) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by
  have h := rpow_sum_le_card_mul_sum_rpow (Finset.univ : Finset (Fin 2))
    (f := ![a, b]) (fun i _ ↦ by fin_cases i <;> simpa) hp
  simpa [Fin.sum_univ_two] using h

private lemma latticeGradNorm_cutoff_le {d N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 ≤ p)
    {v : (Fin d → ℤ) → ℝ}
    (hv : Summable fun x : Fin d → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |v y - v x| ^ p) :
    let R : ℕ := 2 * N + 1
    let μ : ℝ := boxMean (Combinatorics.Grid.intLInfBall 0 R) v
    let w : (Fin d → ℤ) → ℝ := fun x ↦ boxCutoff N x * (v x - μ)
    latticeGradNorm p w ≤
      (2 : ℝ) ^ ((p - 1) / p) *
        (1 + 6 * (2 * (d : ℝ)) ^ (1 / p) * (2 * (d : ℝ) ^ (p - 1)) ^ (1 / p)) *
          latticeGradNorm p v := by
  intro R μ w
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hg_nn : 0 ≤ latticeGradNorm p v := latticeGradNorm_nonneg p v
  have hR_pos : 1 ≤ R := by dsimp [R]; omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have htsum_eq : ∑' x : Fin d → ℤ, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |w y - w x| ^ p =
      ∑ x ∈ Combinatorics.Grid.intLInfBall (0 : Fin d → ℤ) R,
        ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |w y - w x| ^ p := by
    rw [tsum_eq_sum (s := Combinatorics.Grid.intLInfBall (0 : Fin d → ℤ) R)]
    intro x hx
    rw [Combinatorics.Grid.mem_intLInfBall, Combinatorics.Grid.intLInfDist_zero_left] at hx
    push Not at hx
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hxy : IsLatticeEdge x y :=
      isLatticeEdge_iff_intLatticeGraph_adj.mpr (SimpleGraph.mem_intLatticeNeighbors.mp hy)
    have hdiff := abs_intLInfNorm_sub_le_one_of_adj hxy
    have hx0 : boxCutoff N x = 0 := boxCutoff_eq_zero_of_ge hN (by omega)
    have hy0 : boxCutoff N y = 0 := boxCutoff_eq_zero_of_ge hN (by omega)
    simp [w, hx0, hy0, Real.zero_rpow hp0.ne']
  have hpart1 : ∑ x ∈ Combinatorics.Grid.intLInfBall (0 : Fin d → ℤ) R,
        ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |boxCutoff N y * (v y - v x)| ^ p ≤
      latticeGradNorm p v ^ p := by
    rw [latticeGradNorm_rpow_eq hp0]
    refine (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_).trans
      (hv.sum_le_tsum (Combinatorics.Grid.intLInfBall (0 : Fin d → ℤ) R)
        fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le
    rw [abs_mul, abs_of_nonneg (boxCutoff_nonneg N y)]
    exact mul_le_of_le_one_left (abs_nonneg _) (boxCutoff_le_one N y)
  have hfin_le := finLpNorm_intLInfBall_sub_mean_le hR_pos hp hv
  have hdiv6 : (2 * (R : ℝ)) / (N : ℝ) ≤ 6 := by
    have hnat : 2 * R ≤ 6 * N := by dsimp [R]; omega
    rw [div_le_iff₀ hN_pos]; exact_mod_cast hnat
  have hpart2 : ∑ x ∈ Combinatorics.Grid.intLInfBall (0 : Fin d → ℤ) R,
        ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
          |(boxCutoff N y - boxCutoff N x) * (v x - μ)| ^ p ≤
      (6 * (2 * (d : ℝ)) ^ (1 / p) * (2 * (d : ℝ) ^ (p - 1)) ^ (1 / p) *
        latticeGradNorm p v) ^ p := by
    have hsum_x : ∑ x ∈ Combinatorics.Grid.intLInfBall (0 : Fin d → ℤ) R,
          ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
            |(boxCutoff N y - boxCutoff N x) * (v x - μ)| ^ p ≤
        (2 * (d : ℝ)) * (1 / (N : ℝ)) ^ p *
          ∑ x ∈ Combinatorics.Grid.intLInfBall (0 : Fin d → ℤ) R, |v x - μ| ^ p := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have hinner : ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
            |(boxCutoff N y - boxCutoff N x) * (v x - μ)| ^ p ≤
          ∑ _y ∈ SimpleGraph.intLatticeNeighbors x, (1 / (N : ℝ)) ^ p * |v x - μ| ^ p := by
        refine Finset.sum_le_sum fun y hy ↦ ?_
        have hxy := isLatticeEdge_iff_intLatticeGraph_adj.mpr
          (SimpleGraph.mem_intLatticeNeighbors.mp hy)
        rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (abs_nonneg _) (abs_boxCutoff_sub_le hN hxy) hp0.le)
          (Real.rpow_nonneg (abs_nonneg _) _)
      refine hinner.trans_eq ?_
      rw [Finset.sum_const, SimpleGraph.card_intLatticeNeighbors, nsmul_eq_mul, Nat.cast_mul,
        Nat.cast_ofNat]; ring
    have hfin_pow : ∑ x ∈ Combinatorics.Grid.intLInfBall (0 : Fin d → ℤ) R, |v x - μ| ^ p ≤
        (2 * (R : ℝ) * (2 * (d : ℝ) ^ (p - 1)) ^ (1 / p) * latticeGradNorm p v) ^ p := by
      have hpow := Real.rpow_le_rpow (finLpNorm_nonneg _ _ _) hfin_le hp0.le
      rw [finLpNorm_rpow_eq hp0] at hpow
      simpa only [Real.norm_eq_abs] using hpow
    have hconst_nn : 0 ≤ (2 * (d : ℝ) ^ (p - 1)) ^ (1 / p) := by positivity
    have h2d_pow : 2 * (d : ℝ) = ((2 * (d : ℝ)) ^ (1 / p)) ^ p := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
    calc ∑ x ∈ Combinatorics.Grid.intLInfBall (0 : Fin d → ℤ) R,
          ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
            |(boxCutoff N y - boxCutoff N x) * (v x - μ)| ^ p
        ≤ (2 * (d : ℝ)) * (1 / (N : ℝ)) ^ p *
            (2 * (R : ℝ) * (2 * (d : ℝ) ^ (p - 1)) ^ (1 / p) * latticeGradNorm p v) ^ p :=
          hsum_x.trans (mul_le_mul_of_nonneg_left hfin_pow (by positivity))
      _ = ((2 * (d : ℝ)) ^ (1 / p) * ((1 / (N : ℝ)) *
            (2 * (R : ℝ) * (2 * (d : ℝ) ^ (p - 1)) ^ (1 / p) * latticeGradNorm p v))) ^ p := by
          nth_rw 1 [h2d_pow]
          rw [← Real.mul_rpow (by positivity) (by positivity),
            ← Real.mul_rpow (by positivity) (by positivity)]
          ring_nf
      _ ≤ (6 * (2 * (d : ℝ)) ^ (1 / p) * (2 * (d : ℝ) ^ (p - 1)) ^ (1 / p) *
            latticeGradNorm p v) ^ p := by
          refine Real.rpow_le_rpow (by positivity) ?_ hp0.le
          have h1 : (1 / (N : ℝ)) *
              (2 * (R : ℝ) * (2 * (d : ℝ) ^ (p - 1)) ^ (1 / p) * latticeGradNorm p v) =
              (2 * (R : ℝ) / (N : ℝ)) *
                ((2 * (d : ℝ) ^ (p - 1)) ^ (1 / p) * latticeGradNorm p v) := by ring
          rw [h1]
          have h2 : (2 * (R : ℝ) / (N : ℝ)) *
                ((2 * (d : ℝ) ^ (p - 1)) ^ (1 / p) * latticeGradNorm p v) ≤
              6 * ((2 * (d : ℝ) ^ (p - 1)) ^ (1 / p) * latticeGradNorm p v) :=
            mul_le_mul_of_nonneg_right hdiv6 (mul_nonneg hconst_nn hg_nn)
          have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (2 * (d : ℝ)) ^ (1 / p))
          linarith
  set K : ℝ := 1 + 6 * (2 * (d : ℝ)) ^ (1 / p) * (2 * (d : ℝ) ^ (p - 1)) ^ (1 / p)
  have hK_nn : 0 ≤ K := by positivity
  have hsum_le : ∑' x : Fin d → ℤ, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |w y - w x| ^ p ≤
      (2 : ℝ) ^ (p - 1) * (K * latticeGradNorm p v) ^ p := by
    rw [htsum_eq]
    have h1 : ∑ x ∈ Combinatorics.Grid.intLInfBall (0 : Fin d → ℤ) R,
          ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |w y - w x| ^ p ≤
        (2 : ℝ) ^ (p - 1) *
          (∑ x ∈ Combinatorics.Grid.intLInfBall (0 : Fin d → ℤ) R,
              ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |boxCutoff N y * (v y - v x)| ^ p +
            ∑ x ∈ Combinatorics.Grid.intLInfBall (0 : Fin d → ℤ) R,
              ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
                |(boxCutoff N y - boxCutoff N x) * (v x - μ)| ^ p) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      have hsp : w y - w x =
          boxCutoff N y * (v y - v x) + (boxCutoff N y - boxCutoff N x) * (v x - μ) := by
        dsimp [w]; ring
      rw [hsp]
      exact (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) hp0.le).trans
        (rpow_add_le_rpow_sum hp (abs_nonneg _) (abs_nonneg _))
    have h2 : latticeGradNorm p v ^ p +
          (6 * (2 * (d : ℝ)) ^ (1 / p) * (2 * (d : ℝ) ^ (p - 1)) ^ (1 / p) *
            latticeGradNorm p v) ^ p ≤ (K * latticeGradNorm p v) ^ p := by
      have hsup := Real.add_rpow_le_rpow_add hg_nn
        (by positivity : 0 ≤ 6 * (2 * (d : ℝ)) ^ (1 / p) *
          (2 * (d : ℝ) ^ (p - 1)) ^ (1 / p) * latticeGradNorm p v) hp
      rwa [show latticeGradNorm p v + 6 * (2 * (d : ℝ)) ^ (1 / p) *
        (2 * (d : ℝ) ^ (p - 1)) ^ (1 / p) * latticeGradNorm p v = K * latticeGradNorm p v by
        dsimp [K]; ring] at hsup
    exact h1.trans (mul_le_mul_of_nonneg_left ((add_le_add hpart1 hpart2).trans h2) (by positivity))
  rw [latticeGradNorm_def]
  calc (∑' x : Fin d → ℤ, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |w y - w x| ^ p) ^ (1 / p)
      ≤ ((2 : ℝ) ^ (p - 1) * (K * latticeGradNorm p v) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow
          (tsum_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          hsum_le (one_div_nonneg.mpr hp0.le)
    _ = (2 : ℝ) ^ ((p - 1) / p) * K * latticeGradNorm p v := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (mul_nonneg hK_nn hg_nn) p),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_mul (mul_nonneg hK_nn hg_nn),
          mul_one_div_cancel hp0.ne', Real.rpow_one, mul_one_div]; ring

/-- **Shifted critical discrete Sobolev inequality on $\mathbb{Z}^d$** (`1 < p < d`):
if `v` has finite $D^{1,p}(\mathbb{Z}^d)$ seminorm, then there exists `vInf : ℝ` such that
`v - vInf ∈ ℓ^{p*}(ℤ^d)` (`p* = d * p / (d - p)`) and
`latticeLpNorm p* (fun x ↦ v x - vInf) ≤ C * latticeGradNorm p v`. -/
theorem lattice_sobolev_critical_shift {d : ℕ} {p : ℝ} (hp : 1 < p) (hpd : p < (d : ℝ)) :
    ∃ C > (0 : ℝ), ∀ (v : (Fin d → ℤ) → ℝ),
      Summable (fun x : Fin d → ℤ ↦
        ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |v y - v x| ^ p) →
      ∃ vInf : ℝ,
        Memℓp (fun x ↦ v x - vInf) (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))) ∧
        latticeLpNorm ((d : ℝ) * p / ((d : ℝ) - p)) (fun x ↦ v x - vInf) ≤
          C * latticeGradNorm p v := by
  have hd : 2 ≤ d := by
    have : (1 : ℝ) < (d : ℝ) := hp.trans hpd
    have : 1 < d := by exact_mod_cast this
    omega
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hdp_pos : 0 < (d : ℝ) - p := sub_pos.mpr hpd
  set pstar : ℝ := (d : ℝ) * p / ((d : ℝ) - p)
  have hpstar_pos : 0 < pstar := by positivity
  set C_crit : ℝ := 2 * p * ((d : ℝ) - 1) / ((d : ℝ) - p)
  set C_cut : ℝ := (2 : ℝ) ^ ((p - 1) / p) *
    (1 + 6 * (2 * (d : ℝ)) ^ (1 / p) * (2 * (d : ℝ) ^ (p - 1)) ^ (1 / p))
  set C : ℝ := C_crit * C_cut
  have hC_pos : 0 < C := by
    have hd1 : 0 < (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have h1 : 0 < C_crit := by dsimp [C_crit]; positivity
    have h2 : 0 < C_cut := by dsimp [C_cut]; positivity
    exact mul_pos h1 h2
  refine ⟨C, hC_pos, fun v hv ↦ ?_⟩
  obtain ⟨vInf, hvInf⟩ := exists_tendsto_boxMean_intLInfBall hp hpd hv
  have hfin : ∀ S : Finset (Fin d → ℤ),
      ∑ x ∈ S, |v x - vInf| ^ pstar ≤ (C * latticeGradNorm p v) ^ pstar := by
    intro S
    let M : ℕ := S.sup Combinatorics.Grid.intLInfNorm + 1
    have hbound_N : ∀ N : ℕ, M ≤ N →
        ∑ x ∈ S, |v x - boxMean (Combinatorics.Grid.intLInfBall 0 (2 * N + 1)) v| ^ pstar ≤
          (C * latticeGradNorm p v) ^ pstar := by
      intro N hMN
      have hN : 1 ≤ N := by omega
      let μN : ℝ := boxMean (Combinatorics.Grid.intLInfBall 0 (2 * N + 1)) v
      let wN : (Fin d → ℤ) → ℝ := fun x ↦ boxCutoff N x * (v x - μN)
      have hwN_supp : wN = latticeNullExt (Combinatorics.Grid.intLInfBall 0 (2 * N)) wN := by
        ext x
        by_cases hx : x ∈ Combinatorics.Grid.intLInfBall (0 : Fin d → ℤ) (2 * N)
        · rw [latticeNullExt_mem hx]
        · rw [latticeNullExt_notMem hx]
          rw [Combinatorics.Grid.mem_intLInfBall, Combinatorics.Grid.intLInfDist_zero_left] at hx
          push Not at hx
          simp [wN, boxCutoff_eq_zero_of_ge hN hx.le]
      have hwN_lp : Memℓp wN (ENNReal.ofReal p) := by
        rw [hwN_supp]; exact memℓp_latticeNullExt _ _ _
      have hsob := lattice_sobolev_critical hd hp hpd hwN_lp
      have hgrad := latticeGradNorm_cutoff_le hN hp.le hv
      have hsob_pow : latticeLpNorm pstar wN ^ pstar ≤ (C * latticeGradNorm p v) ^ pstar := by
        have hC_crit_nn : 0 ≤ C_crit := by
          have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          have hnum : 0 ≤ 2 * p * ((d : ℝ) - 1) := by nlinarith
          exact div_nonneg hnum hdp_pos.le
        have hsob' : latticeLpNorm pstar wN ≤ C_crit * latticeGradNorm p wN := by
          simpa only [pstar, C_crit] using hsob
        have hmul : C_crit * latticeGradNorm p wN ≤ C * latticeGradNorm p v := by
          simpa only [C, C_cut, mul_assoc] using mul_le_mul_of_nonneg_left hgrad hC_crit_nn
        exact Real.rpow_le_rpow (latticeLpNorm_nonneg _ _) (hsob'.trans hmul) hpstar_pos.le
      rw [latticeLpNorm_rpow_eq hpstar_pos] at hsob_pow
      have hwN_sum : Summable fun x : Fin d → ℤ ↦ |wN x| ^ pstar := by
        have hmem : Memℓp wN (ENNReal.ofReal pstar) := by
          rw [hwN_supp]; exact memℓp_latticeNullExt _ _ _
        have hs := hmem.summable (by rw [ENNReal.toReal_ofReal hpstar_pos.le]; exact hpstar_pos)
        simpa only [ENNReal.toReal_ofReal hpstar_pos.le, Real.norm_eq_abs] using hs
      calc ∑ x ∈ S, |v x - μN| ^ pstar
          = ∑ x ∈ S, |wN x| ^ pstar := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hxR : Combinatorics.Grid.intLInfNorm x ≤ N :=
              (Finset.le_sup (f := Combinatorics.Grid.intLInfNorm) hx).trans (by omega)
            simp [wN, boxCutoff_eq_one_of_le hN hxR]
        _ ≤ ∑' x : Fin d → ℤ, |wN x| ^ pstar :=
            hwN_sum.sum_le_tsum S fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
        _ ≤ (C * latticeGradNorm p v) ^ pstar := hsob_pow
    have htend_μ : Filter.Tendsto
        (fun N : ℕ ↦ boxMean (Combinatorics.Grid.intLInfBall (0 : Fin d → ℤ) (2 * N + 1)) v)
        Filter.atTop (nhds vInf) :=
      hvInf.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
    have htend_sum : Filter.Tendsto
        (fun N : ℕ ↦
          ∑ x ∈ S, |v x - boxMean (Combinatorics.Grid.intLInfBall 0 (2 * N + 1)) v| ^ pstar)
        Filter.atTop (nhds (∑ x ∈ S, |v x - vInf| ^ pstar)) := by
      have htend_x : ∀ x ∈ S, Filter.Tendsto
          (fun N : ℕ ↦ |v x - boxMean (Combinatorics.Grid.intLInfBall 0 (2 * N + 1)) v| ^ pstar)
          Filter.atTop (nhds (|v x - vInf| ^ pstar)) := fun x _ ↦
        (((continuous_const.sub continuous_id).abs).rpow_const
          fun _ ↦ Or.inr hpstar_pos.le).continuousAt.tendsto.comp htend_μ
      clear hbound_N htend_μ hvInf hv
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (htend_x a (Finset.mem_insert_self a s)).add
          (ih fun x hx ↦ htend_x x (Finset.mem_insert_of_mem hx))
    exact le_of_tendsto htend_sum (Filter.eventually_atTop.mpr ⟨M, hbound_N⟩)
  refine ⟨vInf, ?_, ?_⟩
  · refine memℓp_gen ?_
    rw [ENNReal.toReal_ofReal hpstar_pos.le]
    simpa only [Real.norm_eq_abs] using
      summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hfin
  · have htsum_le := Real.tsum_le_of_sum_le (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hfin
    rw [latticeLpNorm_def]
    calc (∑' x : Fin d → ℤ, |v x - vInf| ^ pstar) ^ (1 / pstar)
        ≤ ((C * latticeGradNorm p v) ^ pstar) ^ (1 / pstar) :=
          Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) htsum_le
            (one_div_nonneg.mpr hpstar_pos.le)
      _ = C * latticeGradNorm p v := by
          rw [← Real.rpow_mul (mul_nonneg hC_pos.le (latticeGradNorm_nonneg p v)),
            mul_one_div_cancel hpstar_pos.ne', Real.rpow_one]

/-- Three-dimensional (`d = 3, p = 2, p* = 6`) shifted critical discrete Sobolev inequality
on `ℤ³`. -/
theorem lattice_sobolev_six_shift :
    ∃ C > (0 : ℝ), ∀ (v : (Fin 3 → ℤ) → ℝ),
      Summable (fun x : Fin 3 → ℤ ↦
        ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |v y - v x| ^ 2) →
      ∃ vInf : ℝ,
        Memℓp (fun x ↦ v x - vInf) (ENNReal.ofReal 6) ∧
        latticeLpNorm 6 (fun x ↦ v x - vInf) ≤ C * latticeGradNorm 2 v := by
  obtain ⟨C, hC, hcrit⟩ := lattice_sobolev_critical_shift (d := 3) (p := 2)
    (by norm_num) (by norm_num)
  have hexp : ((3 : ℕ) : ℝ) * 2 / (((3 : ℕ) : ℝ) - 2) = 6 := by norm_num
  rw [hexp] at hcrit
  exact ⟨C, hC, fun v hv ↦ hcrit v ((summable_rpow_two_iff v).mpr hv)⟩

/-- Vector-valued (`Fin m → ℝ`) three-dimensional (`d = 3, p = 2, p* = 6`) shifted critical
discrete Sobolev inequality on `ℤ³`. -/
theorem lattice_sobolev_six_shift_fin {m : ℕ} :
    ∃ C > (0 : ℝ), ∀ (v : (Fin 3 → ℤ) → Fin m → ℝ),
      (∀ c : Fin m, Summable (fun x : Fin 3 → ℤ ↦
        ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |v y c - v x c| ^ 2)) →
      ∃ vInf : Fin m → ℝ,
        Memℓp (fun x ↦ v x - vInf) (ENNReal.ofReal 6) ∧
        latticeLpNorm 6 (fun x ↦ ‖v x - vInf‖) ≤
          C * Real.sqrt (∑ c : Fin m, latticeGradNorm 2 (fun z ↦ v z c) ^ 2) := by
  obtain ⟨C, hC, hsix⟩ := lattice_sobolev_six_shift
  refine ⟨C, hC, fun v hv ↦ ?_⟩
  choose vInf hvInf_mem hvInf_norm using fun c : Fin m ↦ hsix (fun z ↦ v z c) (hv c)
  have hfin : ∀ S : Finset (Fin 3 → ℤ),
      ∑ x ∈ S, ‖v x - vInf‖ ^ (6 : ℝ) ≤
        (C * Real.sqrt (∑ c : Fin m, latticeGradNorm 2 (fun z ↦ v z c) ^ 2)) ^ (6 : ℝ) := by
    intro S
    have hpoint : ∀ x : Fin 3 → ℤ,
        ‖v x - vInf‖ ^ (6 : ℝ) ≤ (∑ c : Fin m, |v x c - vInf c| ^ 2) ^ (3 : ℝ) := by
      intro x
      have hsq : ‖v x - vInf‖ ^ 2 ≤ ∑ c : Fin m, |v x c - vInf c| ^ 2 := by
        have hle : ‖v x - vInf‖ ≤ Real.sqrt (∑ c : Fin m, |v x c - vInf c| ^ 2) := by
          rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
          intro c
          rw [Real.norm_eq_abs, ← Real.sqrt_sq (abs_nonneg _)]
          exact Real.sqrt_le_sqrt
            (Finset.single_le_sum (f := fun j ↦ |v x j - vInf j| ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ c))
        exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq
          (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have hlhs : ‖v x - vInf‖ ^ (6 : ℝ) = (‖v x - vInf‖ ^ 2) ^ 3 := by
        rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      have hrhs : (∑ c : Fin m, |v x c - vInf c| ^ 2) ^ (3 : ℝ) =
          (∑ c : Fin m, |v x c - vInf c| ^ 2) ^ (3 : ℕ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hlhs, hrhs]; exact pow_le_pow_left₀ (sq_nonneg _) hsq 3
    have hmink := finLpNorm_sum_le S (by norm_num : (1 : ℝ) ≤ 3) Finset.univ
      (fun c x ↦ |v x c - vInf c| ^ 2)
    have hcoord : ∀ c : Fin m,
        finLpNorm S 3 (fun x ↦ |v x c - vInf c| ^ 2) ≤
          C ^ 2 * latticeGradNorm 2 (fun z ↦ v z c) ^ 2 := by
      intro c
      have h6_sum : Summable fun x : Fin 3 → ℤ ↦ |v x c - vInf c| ^ (6 : ℝ) := by
        have h := (hvInf_mem c).summable (by norm_num)
        simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 6), Real.norm_eq_abs] using h
      have hS_le : ∑ x ∈ S, (|v x c - vInf c| ^ 2) ^ (3 : ℝ) ≤
          ∑' x : Fin 3 → ℤ, |v x c - vInf c| ^ (6 : ℝ) := by
        have heq : (fun x : Fin 3 → ℤ ↦ (|v x c - vInf c| ^ 2) ^ (3 : ℝ)) =
            fun x ↦ |v x c - vInf c| ^ (6 : ℝ) := by
          ext x; rw [← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]; norm_num
        rw [heq]; exact h6_sum.sum_le_tsum S fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have h3_le : finLpNorm S 3 (fun x ↦ |v x c - vInf c| ^ 2) ≤
          latticeLpNorm 6 (fun x ↦ v x c - vInf c) ^ 2 := by
        rw [finLpNorm_def, latticeLpNorm_def, ← Real.rpow_two,
          ← Real.rpow_mul (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
          show (1 : ℝ) / 6 * 2 = 1 / 3 by norm_num]
        refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          ?_ (by norm_num : (0 : ℝ) ≤ 1 / 3)
        simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hS_le
      exact h3_le.trans (by
        simpa only [mul_pow] using pow_le_pow_left₀ (latticeLpNorm_nonneg _ _) (hvInf_norm c) 2)
    have hnorm3 : (∑ x ∈ S, ‖v x - vInf‖ ^ (6 : ℝ)) ^ ((1 : ℝ) / 3) ≤
        C ^ 2 * ∑ c : Fin m, latticeGradNorm 2 (fun z ↦ v z c) ^ 2 := by
      have h1 : (∑ x ∈ S, ‖v x - vInf‖ ^ (6 : ℝ)) ^ ((1 : ℝ) / 3) ≤
          finLpNorm S 3 (fun x ↦ ∑ c : Fin m, |v x c - vInf c| ^ 2) := by
        rw [finLpNorm_def]
        refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (Finset.sum_le_sum fun x _ ↦ by
            rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; exact hpoint x)
          (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have h2 : ∑ c : Fin m, finLpNorm S 3 (fun x ↦ |v x c - vInf c| ^ 2) ≤
          C ^ 2 * ∑ c : Fin m, latticeGradNorm 2 (fun z ↦ v z c) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun c _ ↦ hcoord c
      exact h1.trans (hmink.trans h2)
    have hpow3 := Real.rpow_le_rpow
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
      hnorm3 (by norm_num : (0 : ℝ) ≤ 3)
    rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      show ((1 : ℝ) / 3) * 3 = 1 by norm_num, Real.rpow_one] at hpow3
    have hsum_nn : 0 ≤ ∑ c : Fin m, latticeGradNorm 2 (fun z ↦ v z c) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hrhs_eq : (C ^ 2 * ∑ c : Fin m, latticeGradNorm 2 (fun z ↦ v z c) ^ 2) ^ (3 : ℝ) =
        (C * Real.sqrt (∑ c : Fin m, latticeGradNorm 2 (fun z ↦ v z c) ^ 2)) ^ (6 : ℝ) := by
      have h1 : C ^ 2 * ∑ c : Fin m, latticeGradNorm 2 (fun z ↦ v z c) ^ 2 =
          (C * Real.sqrt (∑ c : Fin m, latticeGradNorm 2 (fun z ↦ v z c) ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hsum_nn]
      rw [h1, ← Real.rpow_natCast (C * Real.sqrt _),
        ← Real.rpow_mul (mul_nonneg hC.le (Real.sqrt_nonneg _))]
      norm_num
    rwa [hrhs_eq] at hpow3
  refine ⟨vInf, ?_, ?_⟩
  · refine memℓp_gen ?_
    rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 6)]
    exact summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hfin
  · have htsum := Real.tsum_le_of_sum_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hfin
    rw [latticeLpNorm_def]
    calc (∑' x : Fin 3 → ℤ, |‖v x - vInf‖| ^ (6 : ℝ)) ^ ((1 : ℝ) / 6)
        = (∑' x : Fin 3 → ℤ, ‖v x - vInf‖ ^ (6 : ℝ)) ^ ((1 : ℝ) / 6) := by
          simp_rw [abs_of_nonneg (norm_nonneg _)]
      _ ≤ ((C * Real.sqrt (∑ c : Fin m, latticeGradNorm 2 (fun z ↦ v z c) ^ 2)) ^ (6 : ℝ)) ^
            ((1 : ℝ) / 6) :=
          Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) htsum
            (by norm_num)
      _ = C * Real.sqrt (∑ c : Fin m, latticeGradNorm 2 (fun z ↦ v z c) ^ 2) := by
          rw [← Real.rpow_mul (mul_nonneg hC.le (Real.sqrt_nonneg _)),
            show (6 : ℝ) * (1 / 6) = 1 by norm_num, Real.rpow_one]

end ShiftedCriticalSobolev

/-! ### Density of finite-support functions modulo constants in $D^{1,p}(\mathbb{Z}^d)$ -/

section Density

lemma tendsto_tail_sum_outside_ball {d : ℕ} {f : (Fin d → ℤ) → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf : Summable f) {R : ℕ → ℕ}
    (hR : Filter.Tendsto R Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun N : ℕ ↦ ∑' x : Fin d → ℤ, if R N ≤ Combinatorics.Grid.intLInfNorm x then
      f x else 0) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hmem := (Metric.tendsto_nhds.mp hf.hasSum) (ε / 2) (half_pos hε)
  obtain ⟨F, hF⟩ := Filter.eventually_atTop.mp hmem
  let M : ℕ := F.sup Combinatorics.Grid.intLInfNorm
  obtain ⟨N₀, hN₀⟩ := (Filter.tendsto_atTop.mp hR (M + 1)).exists_forall_of_atTop
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hMN : M + 1 ≤ R N := hN₀ N hN
  let g : (Fin d → ℤ) → ℝ := fun x ↦ if R N ≤ Combinatorics.Grid.intLInfNorm x then f x else 0
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by dsimp [g]; split_ifs <;> [exact hf_nn x; exact le_rfl]
  have hg_sum : Summable g := hf.of_nonneg_of_le hg_nn fun x ↦ by
    dsimp [g]; split_ifs <;> [exact le_rfl; exact hf_nn x]
  have hfg : ∑' x : Fin d → ℤ, g x + ∑ x ∈ F, f x ≤ ∑' x : Fin d → ℤ, f x := by
    have hle : ∀ x : Fin d → ℤ, g x + (if x ∈ F then f x else 0) ≤ f x := fun x ↦ by
      by_cases hxF : x ∈ F
      · have hxM := Finset.le_sup (f := Combinatorics.Grid.intLInfNorm) hxF
        dsimp [g]
        rw [ite_eq_right (by omega), zero_add, ite_eq_left hxF]
      · rw [ite_eq_right (fun h ↦ absurd h hxF), add_zero]
        dsimp [g]; split_ifs <;> [exact le_rfl; exact hf_nn x]
    have hsum_ind : Summable (fun x : Fin d → ℤ ↦ if x ∈ F then f x else 0) :=
      summable_of_ne_finset_zero fun x hx ↦ ite_eq_right (fun h ↦ absurd h hx)
    have hts := (hg_sum.add hsum_ind).tsum_le_tsum hle hf
    have hts_ind : ∑' x : Fin d → ℤ, (if x ∈ F then f x else 0) = ∑ x ∈ F, f x := by
      rw [tsum_eq_sum (s := F)]
      · exact Finset.sum_congr rfl fun x hx ↦ ite_eq_left hx
      · intro x hx; exact ite_eq_right (fun h ↦ absurd h hx)
    rwa [Summable.tsum_add hg_sum hsum_ind, hts_ind] at hts
  have hF_dist := hF F le_rfl
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
    (hf.sum_le_tsum F fun x _ ↦ hf_nn x))] at hF_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg hg_nn)]
  linarith


/-- Explicit cutoff approximation in `D^{1,p}(ℤ^d)` (`1 < p < d`) given `v - vInf ∈ ℓ^{p*}`. -/
theorem tendsto_boxCutoff_latticeGradNorm_of_memℓp {d : ℕ} {p : ℝ} (hp : 1 < p)
    (hpd : p < (d : ℝ)) {v : (Fin d → ℤ) → ℝ}
    (hv : Summable fun x : Fin d → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |v y - v x| ^ p)
    {vInf : ℝ}
    (hvInf : Memℓp (fun x ↦ v x - vInf) (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p)))) :
    Filter.Tendsto
      (fun N : ℕ ↦ latticeGradNorm p (fun x ↦ boxCutoff N x * (v x - vInf) - (v x - vInf)))
      Filter.atTop (nhds 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hd_pos : (0 : ℝ) < (d : ℝ) := hp0.trans hpd
  have hdp_pos : 0 < (d : ℝ) - p := sub_pos.mpr hpd
  set pstar : ℝ := (d : ℝ) * p / ((d : ℝ) - p)
  have hpstar_pos : 0 < pstar := by positivity
  let u : (Fin d → ℤ) → ℝ := fun x ↦ v x - vInf
  have hu_sum : Summable fun x : Fin d → ℤ ↦ |u x| ^ pstar := by
    have h := hvInf.summable (by rw [ENNReal.toReal_ofReal hpstar_pos.le]; exact hpstar_pos)
    simpa only [ENNReal.toReal_ofReal hpstar_pos.le, Real.norm_eq_abs] using h
  let fgrad : (Fin d → ℤ) → ℝ := fun x ↦
    ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |u y - u x| ^ p
  have hfgrad_sum : Summable fgrad := hv.congr fun x ↦ Finset.sum_congr rfl fun y _ ↦ by simp [u]
  have ht1 := tendsto_tail_sum_outside_ball (R := fun n : ℕ ↦ n - 1)
    (fun x ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    hfgrad_sum (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩)
  have ht2 := tendsto_tail_sum_outside_ball (R := id) (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    hu_sum Filter.tendsto_id
  set q₁ : ℝ := (d : ℝ) / ((d : ℝ) - p)
  set q₂ : ℝ := (d : ℝ) / p
  have hconj : Real.HolderConjugate q₁ q₂ :=
    ⟨by dsimp [q₁, q₂]; field_simp [hd_pos.ne']; ring,
     by dsimp [q₁]; positivity, by dsimp [q₂]; positivity⟩
  have ht2_rpow : Filter.Tendsto
      (fun N : ℕ ↦ (∑' x : Fin d → ℤ,
        if N ≤ Combinatorics.Grid.intLInfNorm x then |u x| ^ pstar else 0) ^ (1 / q₁))
      Filter.atTop (nhds 0) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (1 / q₁)) 0 :=
      (Real.continuous_rpow_const (by dsimp [q₁]; positivity)).continuousAt
    have h0 : (0 : ℝ) ^ (1 / q₁) = 0 := Real.zero_rpow (by dsimp [q₁]; positivity)
    exact (h0 ▸ hcont.tendsto).comp ht2
  have hcomb_lim : Filter.Tendsto
      (fun N : ℕ ↦ ((2 : ℝ) ^ (p - 1) *
        ((∑' x : Fin d → ℤ, if N - 1 ≤ Combinatorics.Grid.intLInfNorm x then fgrad x else 0) +
          (2 * (d : ℝ)) * (5 : ℝ) ^ p *
            (∑' x : Fin d → ℤ, if N ≤ Combinatorics.Grid.intLInfNorm x then |u x| ^ pstar else 0) ^
              (1 / q₁))) ^ (1 / p))
      Filter.atTop (nhds 0) := by
    have hinner : Filter.Tendsto
        (fun N : ℕ ↦ (2 : ℝ) ^ (p - 1) *
          ((∑' x : Fin d → ℤ, if N - 1 ≤ Combinatorics.Grid.intLInfNorm x then fgrad x else 0) +
            (2 * (d : ℝ)) * (5 : ℝ) ^ p *
              (∑' x : Fin d → ℤ,
                if N ≤ Combinatorics.Grid.intLInfNorm x then |u x| ^ pstar else 0) ^ (1 / q₁)))
        Filter.atTop (nhds 0) := by
      have hadd := ht1.add ((tendsto_const_nhds (x := (2 * (d : ℝ)) * (5 : ℝ) ^ p)).mul ht2_rpow)
      have hmul := (tendsto_const_nhds (x := (2 : ℝ) ^ (p - 1))).mul hadd
      simpa only [mul_zero, add_zero] using hmul
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (1 / p)) 0 :=
      (Real.continuous_rpow_const (one_div_nonneg.mpr hp0.le)).continuousAt
    have h0 : (0 : ℝ) ^ (1 / p) = 0 := Real.zero_rpow (one_div_pos.mpr hp0).ne'
    exact (h0 ▸ hcont.tendsto).comp hinner
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomb_lim
    (Filter.Eventually.of_forall fun N ↦ latticeGradNorm_nonneg p _) ?_
  rw [Filter.eventually_atTop]
  refine ⟨1, fun N hN ↦ ?_⟩
  let r : (Fin d → ℤ) → ℝ := fun x ↦ (boxCutoff N x - 1) * u x
  have hr_eq : (fun x ↦ boxCutoff N x * (v x - vInf) - (v x - vInf)) = r := by
    ext x; dsimp [r, u]; ring
  rw [hr_eq, latticeGradNorm_def]
  refine Real.rpow_le_rpow
    (tsum_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    ?_ (one_div_nonneg.mpr hp0.le)
  let A_N : Finset (Fin d → ℤ) :=
    Combinatorics.Grid.intLInfBall (0 : Fin d → ℤ) (2 * N) \
      Combinatorics.Grid.intLInfBall (0 : Fin d → ℤ) (N - 1)
  let T₁ : (Fin d → ℤ) → ℝ := fun x ↦
    if N - 1 ≤ Combinatorics.Grid.intLInfNorm x then fgrad x else 0
  let T₂ : (Fin d → ℤ) → ℝ := fun x ↦
    if x ∈ A_N then ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
      |(boxCutoff N y - boxCutoff N x) * u x| ^ p else 0
  have hT₁_nn : ∀ x, 0 ≤ T₁ x := fun x ↦ by
    dsimp [T₁]; split_ifs
    · exact Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    · exact le_rfl
  have hT₂_nn : ∀ x, 0 ≤ T₂ x := fun x ↦ by
    dsimp [T₂]; split_ifs
    · exact Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    · exact le_rfl
  have hT₁_sum : Summable T₁ := hfgrad_sum.of_nonneg_of_le hT₁_nn fun x ↦ by
    dsimp [T₁]; split_ifs
    · exact le_rfl
    · exact Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hT₂_sum : Summable T₂ :=
    summable_of_ne_finset_zero fun x hx ↦ ite_eq_right (fun h ↦ absurd h hx)
  have hpw : ∀ x : Fin d → ℤ,
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |r y - r x| ^ p ≤
        (2 : ℝ) ^ (p - 1) * (T₁ x + T₂ x) := by
    intro x
    have hsplit_y : ∀ y ∈ SimpleGraph.intLatticeNeighbors x,
        |r y - r x| ^ p ≤
          (2 : ℝ) ^ (p - 1) * (|(boxCutoff N y - 1) * (u y - u x)| ^ p +
            |(boxCutoff N y - boxCutoff N x) * u x| ^ p) := fun y _ ↦ by
      rw [show r y - r x = (boxCutoff N y - 1) * (u y - u x) +
        (boxCutoff N y - boxCutoff N x) * u x by dsimp [r]; ring]
      exact (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) hp0.le).trans
        (rpow_add_le_rpow_sum hp.le (abs_nonneg _) (abs_nonneg _))
    have hsum1 : ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
          |(boxCutoff N y - 1) * (u y - u x)| ^ p ≤ T₁ x := by
      dsimp [T₁]; split_ifs with hxN
      · refine Finset.sum_le_sum fun y _ ↦ Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
          ⟨by linarith [boxCutoff_nonneg N y], by linarith [boxCutoff_le_one N y]⟩)
      · push Not at hxN
        refine (Finset.sum_eq_zero fun y hy ↦ ?_).le
        have hdiff := abs_intLInfNorm_sub_le_one_of_adj
          (isLatticeEdge_iff_intLatticeGraph_adj.mpr (SimpleGraph.mem_intLatticeNeighbors.mp hy))
        rw [boxCutoff_eq_one_of_le hN (by omega), sub_self, zero_mul, abs_zero,
          Real.zero_rpow hp0.ne']
    have hsum2 : ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
          |(boxCutoff N y - boxCutoff N x) * u x| ^ p ≤ T₂ x := by
      dsimp [T₂]; split_ifs with hxA
      · exact le_rfl
      · refine (Finset.sum_eq_zero fun y hy ↦ ?_).le
        have hxy := isLatticeEdge_iff_intLatticeGraph_adj.mpr
          (SimpleGraph.mem_intLatticeNeighbors.mp hy)
        by_cases hne : boxCutoff N y = boxCutoff N x
        · rw [hne, sub_self, zero_mul, abs_zero, Real.zero_rpow hp0.ne']
        · exfalso
          obtain ⟨hx1, hx2⟩ := boxCutoff_sub_eq_zero_outside_annulus hN hxy hne
          apply hxA
          rw [Finset.mem_sdiff, Combinatorics.Grid.mem_intLInfBall,
            Combinatorics.Grid.intLInfDist_zero_left, Combinatorics.Grid.mem_intLInfBall,
            Combinatorics.Grid.intLInfDist_zero_left]
          exact ⟨hx2, by omega⟩
    calc ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |r y - r x| ^ p
        ≤ ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
            (2 : ℝ) ^ (p - 1) * (|(boxCutoff N y - 1) * (u y - u x)| ^ p +
              |(boxCutoff N y - boxCutoff N x) * u x| ^ p) := Finset.sum_le_sum hsplit_y
      _ = (2 : ℝ) ^ (p - 1) *
            (∑ y ∈ SimpleGraph.intLatticeNeighbors x, |(boxCutoff N y - 1) * (u y - u x)| ^ p +
              ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
                |(boxCutoff N y - boxCutoff N x) * u x| ^ p) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ (2 : ℝ) ^ (p - 1) * (T₁ x + T₂ x) :=
          mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2) (by positivity)
  have hr_sum : Summable fun x : Fin d → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |r y - r x| ^ p :=
    ((hT₁_sum.add hT₂_sum).mul_left ((2 : ℝ) ^ (p - 1))).of_nonneg_of_le
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hpw
  have htsum_r := hr_sum.tsum_le_tsum hpw ((hT₁_sum.add hT₂_sum).mul_left ((2 : ℝ) ^ (p - 1)))
  rw [tsum_mul_left, hT₁_sum.tsum_add hT₂_sum] at htsum_r
  have hT₂_bound : ∑' x : Fin d → ℤ, T₂ x ≤
      (2 * (d : ℝ)) * (5 : ℝ) ^ p *
        (∑' x : Fin d → ℤ, if N ≤ Combinatorics.Grid.intLInfNorm x then |u x| ^ pstar else 0) ^
          (1 / q₁) := by
    have hT₂_fin : ∑' x : Fin d → ℤ, T₂ x =
        ∑ x ∈ A_N, ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
          |(boxCutoff N y - boxCutoff N x) * u x| ^ p := by
      rw [tsum_eq_sum (s := A_N)]
      · exact Finset.sum_congr rfl fun x hx ↦ ite_eq_left hx
      · intro x hx; exact ite_eq_right (fun h ↦ absurd h hx)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hT₂_1 : ∑ x ∈ A_N, ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
          |(boxCutoff N y - boxCutoff N x) * u x| ^ p ≤
        (2 * (d : ℝ)) * (1 / (N : ℝ)) ^ p * ∑ x ∈ A_N, |u x| ^ p := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have hinner : ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
            |(boxCutoff N y - boxCutoff N x) * u x| ^ p ≤
          ∑ _y ∈ SimpleGraph.intLatticeNeighbors x, (1 / (N : ℝ)) ^ p * |u x| ^ p := by
        refine Finset.sum_le_sum fun y hy ↦ ?_
        have hxy := isLatticeEdge_iff_intLatticeGraph_adj.mpr
          (SimpleGraph.mem_intLatticeNeighbors.mp hy)
        rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (abs_nonneg _) (abs_boxCutoff_sub_le hN hxy) hp0.le)
          (Real.rpow_nonneg (abs_nonneg _) _)
      refine hinner.trans_eq ?_
      rw [Finset.sum_const, SimpleGraph.card_intLatticeNeighbors, nsmul_eq_mul, Nat.cast_mul,
        Nat.cast_ofNat]; ring
    have hHolder := Real.inner_le_Lp_mul_Lq_of_nonneg A_N hconj
      (f := fun x ↦ |u x| ^ p) (g := fun _ ↦ (1 : ℝ))
      (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (fun _ _ ↦ zero_le_one)
    have hpow_pstar : ∀ x : Fin d → ℤ, (|u x| ^ p) ^ q₁ = |u x| ^ pstar := fun x ↦ by
      rw [← Real.rpow_mul (abs_nonneg _)]; congr 1; dsimp [q₁, pstar]; ring
    have hcard_AN : (A_N.card : ℝ) ^ (1 / q₂) ≤ (5 : ℝ) ^ p * (N : ℝ) ^ p := by
      have hcard_le : A_N.card ≤ (4 * N + 1) ^ d := by
        have hc : A_N.card ≤ (Combinatorics.Grid.intLInfBall (0 : Fin d → ℤ) (2 * N)).card :=
          Finset.card_le_card Finset.sdiff_subset
        rw [intLInfBall_zero_eq_translatedBox, card_translatedBox] at hc
        have hmul : (2 * (2 * N) + 1) ^ d = (4 * N + 1) ^ d := by
          congr 1; omega
        exact hc.trans_eq hmul
      have hcard_5N : (A_N.card : ℝ) ≤ (5 * (N : ℝ)) ^ (d : ℝ) := by
        have h1 : A_N.card ≤ (5 * N) ^ d := hcard_le.trans (Nat.pow_le_pow_left (by omega) d)
        simpa [Real.rpow_natCast] using (Nat.cast_le (α := ℝ).mpr h1)
      have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_5N (by positivity : 0 ≤ 1 / q₂)
      have h2 : ((5 * (N : ℝ)) ^ (d : ℝ)) ^ (1 / q₂) = (5 : ℝ) ^ p * (N : ℝ) ^ p := by
        rw [← Real.rpow_mul (by positivity),
          show (d : ℝ) * (1 / q₂) = p by dsimp [q₂]; field_simp [hd_pos.ne'],
          Real.mul_rpow (by norm_num) hN_pos.le]
      exact h1.trans_eq h2
    have hsum_AN_le : ∑ x ∈ A_N, |u x| ^ pstar ≤
        ∑' x : Fin d → ℤ, if N ≤ Combinatorics.Grid.intLInfNorm x then |u x| ^ pstar else 0 := by
      have hsum_tail : Summable fun x : Fin d → ℤ ↦
          if N ≤ Combinatorics.Grid.intLInfNorm x then |u x| ^ pstar else 0 :=
        hu_sum.of_nonneg_of_le (fun _ ↦ by split_ifs <;> [exact Real.rpow_nonneg (abs_nonneg _) _;
            exact le_rfl])
          fun _ ↦ by split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (abs_nonneg _) _]
      calc ∑ x ∈ A_N, |u x| ^ pstar
          ≤ ∑ x ∈ A_N, if N ≤ Combinatorics.Grid.intLInfNorm x then |u x| ^ pstar else 0 := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            rw [Finset.mem_sdiff, Combinatorics.Grid.mem_intLInfBall,
              Combinatorics.Grid.intLInfDist_zero_left, Combinatorics.Grid.mem_intLInfBall,
              Combinatorics.Grid.intLInfDist_zero_left] at hx
            push Not at hx
            rw [ite_eq_left (by omega : N ≤ Combinatorics.Grid.intLInfNorm x)]
        _ ≤ ∑' x : Fin d → ℤ,
              if N ≤ Combinatorics.Grid.intLInfNorm x then |u x| ^ pstar else 0 :=
            hsum_tail.sum_le_tsum A_N fun _ _ ↦ by
              split_ifs <;> [exact Real.rpow_nonneg (abs_nonneg _) _; exact le_rfl]
    have hHolder_clean : ∑ x ∈ A_N, |u x| ^ p ≤
        (∑' x : Fin d → ℤ,
          if N ≤ Combinatorics.Grid.intLInfNorm x then |u x| ^ pstar else 0) ^ (1 / q₁) *
          ((5 : ℝ) ^ p * (N : ℝ) ^ p) := by
      have hL1 : ∑ x ∈ A_N, |u x| ^ p * 1 = ∑ x ∈ A_N, |u x| ^ p := by simp
      have hL2 : (∑ x ∈ A_N, (|u x| ^ p) ^ q₁) ^ (1 / q₁) ≤
          (∑' x : Fin d → ℤ,
            if N ≤ Combinatorics.Grid.intLInfNorm x then |u x| ^ pstar else 0) ^ (1 / q₁) := by
        refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦
          Real.rpow_nonneg (Real.rpow_nonneg (abs_nonneg _) _) _) ?_ (by positivity)
        simpa only [hpow_pstar] using hsum_AN_le
      rw [← hL1]
      exact hHolder.trans (mul_le_mul hL2 (by simpa using hcard_AN)
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _) (by positivity))
    calc ∑' x : Fin d → ℤ, T₂ x
        = ∑ x ∈ A_N, ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
            |(boxCutoff N y - boxCutoff N x) * u x| ^ p := hT₂_fin
      _ ≤ (2 * (d : ℝ)) * (1 / (N : ℝ)) ^ p * ∑ x ∈ A_N, |u x| ^ p := hT₂_1
      _ ≤ (2 * (d : ℝ)) * (1 / (N : ℝ)) ^ p *
            ((∑' x : Fin d → ℤ,
              if N ≤ Combinatorics.Grid.intLInfNorm x then |u x| ^ pstar else 0) ^ (1 / q₁) *
              ((5 : ℝ) ^ p * (N : ℝ) ^ p)) :=
          mul_le_mul_of_nonneg_left hHolder_clean (by positivity)
      _ = (2 * (d : ℝ)) * (5 : ℝ) ^ p *
            (∑' x : Fin d → ℤ,
              if N ≤ Combinatorics.Grid.intLInfNorm x then |u x| ^ pstar else 0) ^ (1 / q₁) := by
          rw [one_div, Real.inv_rpow hN_pos.le]
          have hNp : (N : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos hN_pos p).ne'
          field_simp [hNp]
  exact htsum_r.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hT₂_bound) (by positivity))

/-- Density of finitely supported functions (modulo constants) in `D^{1,p}(ℤ^d)` for `1 < p < d`:
there exists `vInf : ℝ` such that `w_N x = boxCutoff N x * (v x - vInf)` converges to
`v - vInf` in the `D^{1,p}` seminorm. -/
theorem tendsto_cutoff_latticeGradNorm {d : ℕ} {p : ℝ} (hp : 1 < p) (hpd : p < (d : ℝ))
    {v : (Fin d → ℤ) → ℝ}
    (hv : Summable fun x : Fin d → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |v y - v x| ^ p) :
    ∃ vInf : ℝ,
      Memℓp (fun x ↦ v x - vInf) (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))) ∧
      Filter.Tendsto
        (fun N : ℕ ↦ latticeGradNorm p (fun x ↦ boxCutoff N x * (v x - vInf) - (v x - vInf)))
        Filter.atTop (nhds 0) := by
  obtain ⟨_, _, hcrit⟩ := lattice_sobolev_critical_shift hp hpd
  obtain ⟨vInf, hvInf_mem, _⟩ := hcrit v hv
  exact ⟨vInf, hvInf_mem, tendsto_boxCutoff_latticeGradNorm_of_memℓp hp hpd hv hvInf_mem⟩


end Density

end DiscreteBox
