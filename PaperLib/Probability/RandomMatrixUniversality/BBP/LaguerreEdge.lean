module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.LaguerreAiry

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Shifted Laguerre Airy-Edge Asymptotics and LUE Fredholm Determinant Convergence

This module builds on `LaguerreSaddle` to establish uniform exponential decay bounds and
pointwise Airy-edge limits at fixed index shift `N n - j` for:
* `laguerrePhi` (`uniform_exp_bound_scaled_laguerrePhi`, `tendsto_scaled_laguerrePhi`),
* `laguerrePsi` (`uniform_exp_bound_scaled_laguerrePsi`, `tendsto_scaled_laguerrePsi`),
* upper tails `∫_{μ+σu}^∞ laguerrePsi` (`uniform_exp_bound_scaled_laguerrePsi_tail`,
  `tendsto_scaled_laguerrePsi_tail`),
* the rescaled Christoffel--Darboux kernel (`uniform_exp_bound_scaled_laguerreCDKernel`,
  `tendsto_scaled_laguerreCDKernel`),
and proves (under standard Lean axioms) LUE / complex Wishart Tracy--Widom `F₂` Fredholm determinant
convergence
(`tendsto_fredholmDet_scaled_laguerreCDKernel`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Shifted Index `k n = N n - j`, `laguerrePsi`, Tails, and `laguerreCDKernel` -/

private lemma tendsto_ratio_sub_shift {N d : ℕ → ℕ} {γ : ℝ} (j : ℕ)
    (hN : Tendsto N atTop atTop)
    (hratio : Tendsto (fun n ↦ (N n : ℝ) / ((N n + d n : ℕ) : ℝ)) atTop (nhds γ)) :
    Tendsto (fun n ↦ ((N n - j : ℕ) : ℝ) / ((N n - j + d n : ℕ) : ℝ)) atTop (nhds γ) := by
  have hinv : Tendsto (fun n ↦ (((N n + d n : ℕ) : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ by
        obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp hN b
        exact ⟨M, fun n hn ↦ le_trans (hM n hn) (Nat.le_add_right _ _)⟩))
  have hnum : Tendsto (fun n ↦ (N n : ℝ) / ((N n + d n : ℕ) : ℝ) -
      (j : ℝ) * (((N n + d n : ℕ) : ℝ))⁻¹) atTop (nhds γ) := by
    simpa using hratio.sub (hinv.const_mul (j : ℝ))
  have hden : Tendsto (fun n ↦ 1 - (j : ℝ) * (((N n + d n : ℕ) : ℝ))⁻¹) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hinv.const_mul (j : ℝ))
  have hq : Tendsto (fun n ↦ ((N n : ℝ) / ((N n + d n : ℕ) : ℝ) -
      (j : ℝ) * (((N n + d n : ℕ) : ℝ))⁻¹) /
      (1 - (j : ℝ) * (((N n + d n : ℕ) : ℝ))⁻¹)) atTop (nhds γ) := by
    have h := hnum.div hden one_ne_zero
    rw [div_one] at h; exact h
  refine hq.congr' ?_
  filter_upwards [hN.eventually (eventually_ge_atTop (j + 1))] with n hn
  have h1 : ((N n - j : ℕ) : ℝ) = (N n : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
  have h2 : ((N n - j + d n : ℕ) : ℝ) = ((N n + d n : ℕ) : ℝ) - (j : ℝ) := by
    rw [show N n - j + d n = N n + d n - j by omega, Nat.cast_sub (by omega)]
  have hD : ((N n + d n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : N n + d n ≠ 0)
  have hDj : ((N n + d n : ℕ) : ℝ) - (j : ℝ) ≠ 0 := by
    have hle : ((j + 1 : ℕ) : ℝ) ≤ ((N n + d n : ℕ) : ℝ) := by
      exact_mod_cast (by omega : j + 1 ≤ N n + d n)
    rw [Nat.cast_add, Nat.cast_one] at hle; linarith
  rw [h1, h2]; field_simp [hD, hDj]

private lemma edge_shift_asymptotics {N d : ℕ → ℕ} {γ : ℝ} (hγ0 : 0 < γ) (j : ℕ)
    (hN : Tendsto N atTop atTop)
    (hratio : Tendsto (fun n ↦ (N n : ℝ) / ((N n + d n : ℕ) : ℝ)) atTop (nhds γ)) :
    Tendsto (fun n ↦ edgeCenter (N n) (d n) / edgeCenter (N n - j) (d n)) atTop (nhds 1) ∧
    Tendsto (fun n ↦ edgeScale (N n) (d n) / edgeScale (N n - j) (d n)) atTop (nhds 1) ∧
    Tendsto (fun n ↦ (edgeCenter (N n) (d n) - edgeCenter (N n - j) (d n)) /
      edgeScale (N n - j) (d n)) atTop (nhds 0) := by
  have hNj : Tendsto (fun n ↦ N n - j) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ by
      obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp hN (b + j)
      exact ⟨M, fun n hn ↦ by have := hM n hn; omega⟩
  have hinvN : Tendsto (fun n ↦ ((N n : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hinvNd : Tendsto (fun n ↦ (((N n + d n : ℕ) : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ by
        obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp hN b
        exact ⟨M, fun n hn ↦ le_trans (hM n hn) (Nat.le_add_right _ _)⟩))
  -- √((N-j)/N) → 1 and √((N-j+d)/(N+d)) → 1
  have hr1 : Tendsto (fun n ↦ Real.sqrt ((N n - j : ℕ) : ℝ) / Real.sqrt (N n : ℝ))
      atTop (nhds 1) := by
    have h0 : Tendsto (fun n ↦ Real.sqrt (1 - (j : ℝ) * ((N n : ℝ))⁻¹)) atTop (nhds 1) := by
      have ha : Tendsto (fun n ↦ 1 - (j : ℝ) * ((N n : ℝ))⁻¹) atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hinvN.const_mul (j : ℝ))
      have hb := Real.continuous_sqrt.continuousAt.tendsto.comp ha
      rw [Real.sqrt_one] at hb; exact hb
    refine h0.congr' ?_
    filter_upwards [hN.eventually (eventually_ge_atTop (j + 1))] with n hn
    have hN0 : (0 : ℝ) < (N n : ℝ) := by exact_mod_cast (by omega : 0 < N n)
    rw [← Real.sqrt_div (Nat.cast_nonneg _), Nat.cast_sub (by omega)]
    congr 1; field_simp [hN0.ne']
  have hr2 : Tendsto (fun n ↦ Real.sqrt ((N n - j + d n : ℕ) : ℝ) /
      Real.sqrt ((N n + d n : ℕ) : ℝ)) atTop (nhds 1) := by
    have h0 : Tendsto (fun n ↦ Real.sqrt (1 - (j : ℝ) * (((N n + d n : ℕ) : ℝ))⁻¹))
        atTop (nhds 1) := by
      have ha : Tendsto (fun n ↦ 1 - (j : ℝ) * (((N n + d n : ℕ) : ℝ))⁻¹) atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hinvNd.const_mul (j : ℝ))
      have hb := Real.continuous_sqrt.continuousAt.tendsto.comp ha
      rw [Real.sqrt_one] at hb; exact hb
    refine h0.congr' ?_
    filter_upwards [hN.eventually (eventually_ge_atTop (j + 1))] with n hn
    have hD0 : (0 : ℝ) < ((N n + d n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N n + d n)
    rw [← Real.sqrt_div (Nat.cast_nonneg _), show N n - j + d n = N n + d n - j by omega,
      Nat.cast_sub (by omega)]
    congr 1; field_simp [hD0.ne']
  -- Ratio of sums (√(N-j+d)+√(N-j)) / (√(N+d)+√N) → 1
  have hsum_rat : Tendsto (fun n ↦
      (Real.sqrt ((N n - j + d n : ℕ) : ℝ) + Real.sqrt ((N n - j : ℕ) : ℝ)) /
      (Real.sqrt ((N n + d n : ℕ) : ℝ) + Real.sqrt (N n : ℝ))) atTop (nhds 1) := by
    have hlo := hr1.min hr2
    have hhi := hr1.max hr2
    rw [min_self] at hlo; rw [max_self] at hhi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hN.eventually (eventually_ge_atTop (j + 1))] with n hn
      have h1 : 0 < Real.sqrt (N n : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N n))
      have h2 : 0 < Real.sqrt ((N n + d n : ℕ) : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N n + d n))
      set r1 := Real.sqrt ((N n - j : ℕ) : ℝ) / Real.sqrt (N n : ℝ)
      set r2 := Real.sqrt ((N n - j + d n : ℕ) : ℝ) / Real.sqrt ((N n + d n : ℕ) : ℝ)
      rw [le_div_iff₀ (add_pos h2 h1)]
      have hm1 : min r1 r2 * Real.sqrt (N n : ℝ) ≤ Real.sqrt ((N n - j : ℕ) : ℝ) :=
        (mul_le_mul_of_nonneg_right (min_le_left r1 r2) h1.le).trans_eq (div_mul_cancel₀ _ h1.ne')
      have hm2 : min r1 r2 * Real.sqrt ((N n + d n : ℕ) : ℝ) ≤
          Real.sqrt ((N n - j + d n : ℕ) : ℝ) :=
        (mul_le_mul_of_nonneg_right (min_le_right r1 r2) h2.le).trans_eq (div_mul_cancel₀ _ h2.ne')
      linarith
    · filter_upwards [hN.eventually (eventually_ge_atTop (j + 1))] with n hn
      have h1 : 0 < Real.sqrt (N n : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N n))
      have h2 : 0 < Real.sqrt ((N n + d n : ℕ) : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N n + d n))
      set r1 := Real.sqrt ((N n - j : ℕ) : ℝ) / Real.sqrt (N n : ℝ)
      set r2 := Real.sqrt ((N n - j + d n : ℕ) : ℝ) / Real.sqrt ((N n + d n : ℕ) : ℝ)
      rw [div_le_iff₀ (add_pos h2 h1)]
      have hm1 : Real.sqrt ((N n - j : ℕ) : ℝ) ≤ max r1 r2 * Real.sqrt (N n : ℝ) :=
        (div_mul_cancel₀ _ h1.ne').symm.trans_le
          (mul_le_mul_of_nonneg_right (le_max_left r1 r2) h1.le)
      have hm2 : Real.sqrt ((N n - j + d n : ℕ) : ℝ) ≤
          max r1 r2 * Real.sqrt ((N n + d n : ℕ) : ℝ) :=
        (div_mul_cancel₀ _ h2.ne').symm.trans_le
          (mul_le_mul_of_nonneg_right (le_max_right r1 r2) h2.le)
      linarith
  have hmu_rat : Tendsto (fun n ↦ edgeCenter (N n) (d n) / edgeCenter (N n - j) (d n))
      atTop (nhds 1) := by
    have h := (hsum_rat.pow 2).inv₀ (by norm_num : (1 : ℝ) ^ 2 ≠ 0)
    rw [one_pow, inv_one] at h
    refine h.congr' ?_
    filter_upwards [hN.eventually (eventually_ge_atTop (j + 1))] with n _
    rw [edgeCenter_def, edgeCenter_def, div_pow, inv_div]
  have ha_rat : Tendsto (fun n ↦ laguerreRecCoeff (d n) (N n) / laguerreRecCoeff (d n) (N n - j))
      atTop (nhds 1) := by
    have h := (hr1.mul hr2).inv₀ (by norm_num : (1 : ℝ) * 1 ≠ 0)
    rw [mul_one, inv_one] at h
    refine h.congr' ?_
    filter_upwards [hN.eventually (eventually_ge_atTop (j + 1))] with n hn
    rw [laguerreRecCoeff_def, laguerreRecCoeff_def, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_mul (Nat.cast_nonneg _), div_mul_div_comm, inv_div]
  have hsig_rat : Tendsto (fun n ↦ edgeScale (N n) (d n) / edgeScale (N n - j) (d n))
      atTop (nhds 1) := by
    have hcube : Tendsto (fun n ↦ (edgeScale (N n) (d n) / edgeScale (N n - j) (d n)) ^ 3)
        atTop (nhds 1) := by
      have h := (hmu_rat.pow 2).div ha_rat one_ne_zero
      rw [one_pow, div_one] at h
      refine h.congr' ?_
      filter_upwards [hN.eventually (eventually_ge_atTop (j + 1))] with n hn
      have h1 := edgeScale_cube_mul_recCoeff (d := d n) (by omega : 1 ≤ N n)
      have h2 := edgeScale_cube_mul_recCoeff (d := d n) (by omega : 1 ≤ N n - j)
      have ha1 : laguerreRecCoeff (d n) (N n) ≠ 0 := (laguerreRecCoeff_pos (by omega)).ne'
      have ha2 : laguerreRecCoeff (d n) (N n - j) ≠ 0 := (laguerreRecCoeff_pos (by omega)).ne'
      have hs2 : edgeScale (N n - j) (d n) ≠ 0 := (edgeScale_pos (by omega)).ne'
      have hm2 : edgeCenter (N n - j) (d n) ≠ 0 := (edgeCenter_pos (by omega)).ne'
      dsimp only [Pi.div_apply]
      rw [div_pow, div_pow]
      have hs1' : edgeScale (N n) (d n) ^ 3 =
          edgeCenter (N n) (d n) ^ 2 / laguerreRecCoeff (d n) (N n) := by
        field_simp [ha1]; linarith
      have hs2' : edgeScale (N n - j) (d n) ^ 3 =
          edgeCenter (N n - j) (d n) ^ 2 / laguerreRecCoeff (d n) (N n - j) := by
        field_simp [ha2]; linarith
      rw [hs1', hs2']; field_simp [ha1, ha2, hm2]
    have hrp := (Real.continuous_rpow_const
      (by positivity : (0 : ℝ) ≤ 1 / 3)).continuousAt.tendsto.comp hcube
    rw [Real.one_rpow] at hrp
    refine hrp.congr' ?_
    filter_upwards [hN.eventually (eventually_ge_atTop (j + 1))] with n hn
    dsimp only [Function.comp_apply]
    have hpos : 0 < edgeScale (N n) (d n) / edgeScale (N n - j) (d n) :=
      div_pos (edgeScale_pos (by omega)) (edgeScale_pos (by omega))
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hpos.le]; norm_num
  -- Finally (μ_N - μ_{N-j}) / σ_{N-j} → 0
  have hdiff_lim : Tendsto (fun n ↦ (edgeCenter (N n) (d n) - edgeCenter (N n - j) (d n)) /
      edgeScale (N n - j) (d n)) atTop (nhds 0) := by
    have hbound_lim : Tendsto (fun n ↦ (4 * (j : ℝ)) *
        (1 + 1 / Real.sqrt ((N n : ℝ) / ((N n + d n : ℕ) : ℝ))) /
        edgeScale (N n - j) (d n)) atTop (nhds 0) := by
      have hnum : Tendsto (fun n ↦ (4 * (j : ℝ)) *
          (1 + 1 / Real.sqrt ((N n : ℝ) / ((N n + d n : ℕ) : ℝ))))
          atTop (nhds ((4 * (j : ℝ)) * (1 + 1 / Real.sqrt γ))) :=
        ((tendsto_const_nhds.div (Real.continuous_sqrt.continuousAt.tendsto.comp hratio)
          (Real.sqrt_pos.mpr hγ0).ne').const_add 1).const_mul _
      have hden := tendsto_inv_atTop_zero.comp (tendsto_edgeScale_atTop (d := d) hNj)
      simpa [div_eq_mul_inv] using hnum.mul hden
    refine squeeze_zero' ?_ ?_ hbound_lim
    · filter_upwards [hN.eventually (eventually_ge_atTop (j + 1))] with n hn
      have hle : edgeCenter (N n - j) (d n) ≤ edgeCenter (N n) (d n) := by
        rw [edgeCenter_def, edgeCenter_def]
        refine pow_le_pow_left₀ (by positivity) (add_le_add ?_ ?_) 2
        · exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : N n - j + d n ≤ N n + d n))
        · exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le (N n) j)
      exact div_nonneg (sub_nonneg.mpr hle) (edgeScale_pos (by omega)).le
    · filter_upwards [hN.eventually (eventually_ge_atTop (j + 1))] with n hn
      have hsig : 0 < edgeScale (N n - j) (d n) := edgeScale_pos (by omega)
      rw [div_le_div_iff_of_pos_right hsig]
      -- μ_N - μ_{N-j} = (S_N - S_{N-j})(S_N + S_{N-j}) where S_N = √(N+d) + √N
      set a1 := Real.sqrt ((N n + d n : ℕ) : ℝ)
      set b1 := Real.sqrt (N n : ℝ)
      set a2 := Real.sqrt ((N n - j + d n : ℕ) : ℝ)
      set b2 := Real.sqrt ((N n - j : ℕ) : ℝ)
      have hb1 : 0 < b1 := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N n))
      have ha1 : 0 < a1 := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N n + d n))
      have hda : a1 - a2 ≤ (j : ℝ) / a1 := by
        have hsq : (a1 - a2) * (a1 + a2) = (j : ℝ) := by
          have : a1 ^ 2 - a2 ^ 2 = (j : ℝ) := by
            dsimp only [a1, a2]
            rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
              show N n - j + d n = N n + d n - j by omega, Nat.cast_sub (by omega)]; ring
          linarith
        rw [le_div_iff₀ ha1]
        have ha2 : 0 ≤ a2 := Real.sqrt_nonneg _
        have hdiff : 0 ≤ a1 - a2 := sub_nonneg.mpr (Real.sqrt_le_sqrt
          (by exact_mod_cast (by omega : N n - j + d n ≤ N n + d n)))
        nlinarith
      have hdb : b1 - b2 ≤ (j : ℝ) / b1 := by
        have hsq : (b1 - b2) * (b1 + b2) = (j : ℝ) := by
          have : b1 ^ 2 - b2 ^ 2 = (j : ℝ) := by
            dsimp only [b1, b2]
            rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
              Nat.cast_sub (by omega)]; ring
          linarith
        rw [le_div_iff₀ hb1]
        have hb2 : 0 ≤ b2 := Real.sqrt_nonneg _
        have hdiff : 0 ≤ b1 - b2 := sub_nonneg.mpr (Real.sqrt_le_sqrt
          (by exact_mod_cast Nat.sub_le (N n) j))
        nlinarith
      have hab : b1 ≤ a1 := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_add_right (N n) (d n))
      have hS2 : a2 + b2 ≤ a1 + b1 := add_le_add
        (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : N n - j + d n ≤ N n + d n)))
        (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le (N n) j))
      have hmu_diff : edgeCenter (N n) (d n) - edgeCenter (N n - j) (d n) =
          ((a1 - a2) + (b1 - b2)) * ((a1 + b1) + (a2 + b2)) := by
        rw [edgeCenter_def, edgeCenter_def]; ring
      rw [hmu_diff]
      have h1 : (a1 - a2) + (b1 - b2) ≤ 2 * (j : ℝ) / b1 := by
        have hle : (j : ℝ) / a1 ≤ (j : ℝ) / b1 :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg j) hb1 hab
        have h2j : (j : ℝ) / b1 + (j : ℝ) / b1 = 2 * (j : ℝ) / b1 := by ring
        linarith
      have h2 : (a1 + b1) + (a2 + b2) ≤ 2 * (a1 + b1) := by linarith
      have hprod : ((a1 - a2) + (b1 - b2)) * ((a1 + b1) + (a2 + b2)) ≤
          (2 * (j : ℝ) / b1) * (2 * (a1 + b1)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      have hrw : (2 * (j : ℝ) / b1) * (2 * (a1 + b1)) =
          4 * (j : ℝ) * (1 + 1 / Real.sqrt ((N n : ℝ) / ((N n + d n : ℕ) : ℝ))) := by
        rw [Real.sqrt_div (Nat.cast_nonneg _)]
        change (2 * (j : ℝ) / b1) * (2 * (a1 + b1)) = 4 * (j : ℝ) * (1 + 1 / (b1 / a1))
        field_simp [hb1.ne', ha1.ne']; ring
      linarith
  exact ⟨hmu_rat, hsig_rat, hdiff_lim⟩

/-- Uniform exponential bound for `laguerrePhi` at fixed shift `N n - j` around
`(edgeCenter (N n) (d n), edgeScale (N n) (d n))`. -/
theorem uniform_exp_bound_scaled_laguerrePhi {N d : ℕ → ℕ} {γ : ℝ} (hγ0 : 0 < γ) (j : ℕ)
    (hN : Tendsto N atTop atTop)
    (hratio : Tendsto (fun n ↦ (N n : ℝ) / ((N n + d n : ℕ) : ℝ)) atTop (nhds γ))
    (s₀ : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ u ≥ s₀,
      |(edgeCenter (N n) (d n) / edgeScale (N n) (d n)) ^ (1 / 2 : ℝ) *
        laguerrePhi (d n) (N n - j) (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * u)| ≤
      C * Real.exp (-c * u) := by
  have hNj : Tendsto (fun n ↦ N n - j) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ by
      obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp hN (b + j)
      exact ⟨M, fun n hn ↦ by have := hM n hn; omega⟩
  have hrat_j := tendsto_ratio_sub_shift j hN hratio
  obtain ⟨hmu_r, hsig_r, hdiff_r⟩ := edge_shift_asymptotics hγ0 j hN hratio
  let s₀' : ℝ := -2 * |s₀| - 1
  obtain ⟨C₀, hC₀, N₁, hN₁⟩ := uniform_exp_bound_laguerrePhi_self hγ0 hNj hrat_j s₀' (c := 2 * c)
    (by positivity)
  have hev : ∀ᶠ n in atTop,
      N₁ ≤ n ∧ j + 1 ≤ N n ∧
      edgeCenter (N n) (d n) / edgeCenter (N n - j) (d n) ≤ 2 ∧
      1 / 2 ≤ edgeScale (N n) (d n) / edgeScale (N n - j) (d n) ∧
      edgeScale (N n) (d n) / edgeScale (N n - j) (d n) ≤ 2 ∧
      |(edgeCenter (N n) (d n) - edgeCenter (N n - j) (d n)) / edgeScale (N n - j) (d n)| ≤ 1 := by
    refine (eventually_ge_atTop N₁).and <|
      (hN.eventually (eventually_ge_atTop (j + 1))).and <|
      (hmu_r.eventually (eventually_le_nhds (by norm_num : (1 : ℝ) < 2))).and <|
      (hsig_r.eventually (eventually_ge_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and <|
      (hsig_r.eventually (eventually_le_nhds (by norm_num : (1 : ℝ) < 2))).and
      (hdiff_r.eventually (by
        have := Metric.ball_mem_nhds (0 : ℝ) zero_lt_one
        filter_upwards [this] with z hz
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hz; exact hz.le))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨2 * C₀ * Real.exp (2 * c * (2 * |s₀| + 1)), by positivity, N₀, fun n hn u hu ↦ ?_⟩
  obtain ⟨hn1, hnj, hmu_le, hsig_lo, hsig_hi, hdiff_le⟩ := hN₀ n hn
  set μ := edgeCenter (N n) (d n)
  set σ := edgeScale (N n) (d n)
  set μj := edgeCenter (N n - j) (d n)
  set σj := edgeScale (N n - j) (d n)
  have hσj : 0 < σj := edgeScale_pos (by omega)
  have hμj : 0 < μj := edgeCenter_pos (by omega)
  set u' : ℝ := (σ / σj) * u + (μ - μj) / σj
  have hx_eq : μ + σ * u = μj + σj * u' := by
    dsimp only [u']; field_simp [hσj.ne']; ring
  have hu'_ge : (1 / 2 : ℝ) * u - (2 * |s₀| + 1) ≤ u' := by
    dsimp only [u']
    have hd : -1 ≤ (μ - μj) / σj := (abs_le.mp hdiff_le).1
    by_cases hu0 : 0 ≤ u
    · nlinarith [abs_nonneg s₀]
    · have : -|s₀| ≤ u := by linarith [neg_abs_le s₀]
      nlinarith
  have hu'_s0 : s₀' ≤ u' := by
    dsimp only [s₀', u']
    have hd : -1 ≤ (μ - μj) / σj := (abs_le.mp hdiff_le).1
    by_cases hu0 : 0 ≤ u
    · nlinarith [abs_nonneg s₀]
    · have : -|s₀| ≤ u := by linarith [neg_abs_le s₀]
      nlinarith
  have hbase := hN₁ n hn1 u' hu'_s0
  rw [← hx_eq] at hbase
  have hN1 : 1 ≤ N n := by omega
  have hmu_pos : 0 < μ := edgeCenter_pos hN1
  have hsig_pos : 0 < σ := edgeScale_pos hN1
  have hfac_le : (μ / σ) ^ (1 / 2 : ℝ) ≤ 2 * (μj / σj) ^ (1 / 2 : ℝ) := by
    have h1 : μ / σ ≤ 4 * (μj / σj) := by
      have ha : μ / μj ≤ 2 := hmu_le
      have hb : σj / σ ≤ 2 := by
        rw [div_le_iff₀ hsig_pos]; rw [le_div_iff₀ hσj] at hsig_lo; linarith
      have : (μ / μj) * (σj / σ) ≤ 4 := by nlinarith [div_pos hmu_pos hμj]
      have heq : μ / σ = (μ / μj) * (σj / σ) * (μj / σj) := by
        field_simp [hμj.ne', hσj.ne', hsig_pos.ne']
      rw [heq]; nlinarith [div_pos hμj hσj]
    have h2 := Real.rpow_le_rpow (div_nonneg hmu_pos.le hsig_pos.le) h1
      (by positivity : (0 : ℝ) ≤ 1 / 2)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.sqrt_eq_rpow 4,
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]] at h2
    exact h2
  have hexp_le : Real.exp (-(2 * c) * u') ≤
      Real.exp (2 * c * (2 * |s₀| + 1)) * Real.exp (-c * u) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [hc]
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (div_pos hmu_pos hsig_pos) _)]
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (div_pos hμj hσj) _)] at hbase
  calc (μ / σ) ^ (1 / 2 : ℝ) * |laguerrePhi (d n) (N n - j) (μ + σ * u)|
      ≤ (2 * (μj / σj) ^ (1 / 2 : ℝ)) * |laguerrePhi (d n) (N n - j) (μ + σ * u)| :=
        mul_le_mul_of_nonneg_right hfac_le (abs_nonneg _)
    _ = 2 * ((μj / σj) ^ (1 / 2 : ℝ) * |laguerrePhi (d n) (N n - j) (μ + σ * u)|) := by ring
    _ ≤ 2 * (C₀ * Real.exp (-(2 * c) * u')) := mul_le_mul_of_nonneg_left hbase two_pos.le
    _ ≤ 2 * (C₀ * (Real.exp (2 * c * (2 * |s₀| + 1)) * Real.exp (-c * u))) := by gcongr
    _ = _ := by ring

/-- Pointwise Plancherel--Rotach Airy limit for `laguerrePhi` at fixed shift `N n - j`. -/
theorem tendsto_scaled_laguerrePhi {N d : ℕ → ℕ} {γ : ℝ} (hγ0 : 0 < γ) (j : ℕ)
    (hN : Tendsto N atTop atTop)
    (hratio : Tendsto (fun n ↦ (N n : ℝ) / ((N n + d n : ℕ) : ℝ)) atTop (nhds γ))
    {u : ℕ → ℝ} {u₀ : ℝ} (hu : Tendsto u atTop (nhds u₀)) :
    Tendsto (fun n ↦ (-1 : ℝ) ^ (N n - j) *
        (edgeCenter (N n) (d n) / edgeScale (N n) (d n)) ^ (1 / 2 : ℝ) *
        laguerrePhi (d n) (N n - j) (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * u n))
      atTop (nhds (Real.airyAi u₀)) := by
  have hNj : Tendsto (fun n ↦ N n - j) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ by
      obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp hN (b + j)
      exact ⟨M, fun n hn ↦ by have := hM n hn; omega⟩
  have hrat_j := tendsto_ratio_sub_shift j hN hratio
  obtain ⟨hmu_r, hsig_r, hdiff_r⟩ := edge_shift_asymptotics hγ0 j hN hratio
  let u' : ℕ → ℝ := fun n ↦
    (edgeScale (N n) (d n) / edgeScale (N n - j) (d n)) * u n +
    (edgeCenter (N n) (d n) - edgeCenter (N n - j) (d n)) / edgeScale (N n - j) (d n)
  have hu'_lim : Tendsto u' atTop (nhds u₀) := by
    simpa [u'] using (hsig_r.mul hu).add hdiff_r
  have hbase := tendsto_laguerrePhi_self hγ0 hNj hrat_j hu'_lim
  have hfac : Tendsto (fun n ↦
      ((edgeCenter (N n) (d n) / edgeCenter (N n - j) (d n)) /
        (edgeScale (N n) (d n) / edgeScale (N n - j) (d n))) ^ (1 / 2 : ℝ)) atTop (nhds 1) := by
    have hq := hmu_r.div hsig_r one_ne_zero
    rw [div_one] at hq
    have hr := (Real.continuous_rpow_const
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt.tendsto.comp hq
    rw [Real.one_rpow] at hr; exact hr
  have hprod := hfac.mul hbase
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [hN.eventually (eventually_ge_atTop (j + 1))] with n hn
  have hμ : 0 < edgeCenter (N n) (d n) := edgeCenter_pos (by omega)
  have hσ : 0 < edgeScale (N n) (d n) := edgeScale_pos (by omega)
  have hμj : 0 < edgeCenter (N n - j) (d n) := edgeCenter_pos (by omega)
  have hσj : 0 < edgeScale (N n - j) (d n) := edgeScale_pos (by omega)
  have hx : edgeCenter (N n - j) (d n) + edgeScale (N n - j) (d n) * u' n =
      edgeCenter (N n) (d n) + edgeScale (N n) (d n) * u n := by
    dsimp only [u']; field_simp [hσj.ne']; ring
  have hrp : ((edgeCenter (N n) (d n) / edgeCenter (N n - j) (d n)) /
        (edgeScale (N n) (d n) / edgeScale (N n - j) (d n))) ^ (1 / 2 : ℝ) *
      (edgeCenter (N n - j) (d n) / edgeScale (N n - j) (d n)) ^ (1 / 2 : ℝ) =
      (edgeCenter (N n) (d n) / edgeScale (N n) (d n)) ^ (1 / 2 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; field_simp [hμj.ne', hσj.ne', hσ.ne']
  rw [hx]; linear_combination
    ((-1 : ℝ) ^ (N n - j) * laguerrePhi (d n) (N n - j)
      (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * u n)) * hrp

private lemma scaled_laguerrePsi_eq_mul_phi {d N k : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 < x) :
    edgeScale N d * laguerreRecCoeff d N ^ (1 / 2 : ℝ) * laguerrePsi d k x =
      (edgeCenter N d / x) ^ (1 / 2 : ℝ) *
        (edgeCenter N d / edgeScale N d) ^ (1 / 2 : ℝ) * laguerrePhi d k x := by
  have hmu : 0 < edgeCenter N d := edgeCenter_pos hN
  have hsig : 0 < edgeScale N d := edgeScale_pos hN
  have hrec : 0 < laguerreRecCoeff d N := laguerreRecCoeff_pos hN
  have hcube := edgeScale_cube_mul_recCoeff (d := d) hN
  have hpsi : laguerrePsi d k x = x ^ (-(1 / 2 : ℝ)) * laguerrePhi d k x := by
    rw [laguerrePsi_def, laguerrePhi_def]
    have h1 : x ^ (((d : ℝ) - 1) / 2) = x ^ (-(1 / 2 : ℝ)) * x ^ ((d : ℝ) / 2) := by
      rw [← Real.rpow_add hx]; congr 1; ring
    rw [h1]; ring
  have hpref : edgeScale N d * laguerreRecCoeff d N ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) =
      (edgeCenter N d / x) ^ (1 / 2 : ℝ) * (edgeCenter N d / edgeScale N d) ^ (1 / 2 : ℝ) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    have hrp (a : ℝ) (ha : 0 < a) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ha.le]; norm_num
    have hxn : (x ^ (-(1 / 2 : ℝ))) ^ 2 = x⁻¹ := by
      rw [Real.rpow_neg hx.le, inv_pow, hrp x hx]
    rw [mul_pow, mul_pow, mul_pow, hrp _ hrec, hxn, hrp _ (div_pos hmu hx),
      hrp _ (div_pos hmu hsig)]
    field_simp [hx.ne', hsig.ne']
    linear_combination hcube
  rw [hpsi]
  linear_combination laguerrePhi d k x * hpref

/-- Uniform exponential bound for `laguerrePsi` at fixed shift `N n - j`. -/
theorem uniform_exp_bound_scaled_laguerrePsi {N d : ℕ → ℕ} {γ : ℝ} (hγ0 : 0 < γ) (j : ℕ)
    (hN : Tendsto N atTop atTop)
    (hratio : Tendsto (fun n ↦ (N n : ℝ) / ((N n + d n : ℕ) : ℝ)) atTop (nhds γ))
    (s₀ : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ u ≥ s₀,
      |edgeScale (N n) (d n) * laguerreRecCoeff (d n) (N n) ^ (1 / 2 : ℝ) *
        laguerrePsi (d n) (N n - j) (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * u)| ≤
      C * Real.exp (-c * u) := by
  obtain ⟨C₀, hC₀, N₁, hN₁⟩ := uniform_exp_bound_scaled_laguerrePhi hγ0 j hN hratio s₀ hc
  have hs1 := tendsto_edgeScale_div_edgeCenter (d := d) hN
  have hs1s : Tendsto (fun n ↦ edgeScale (N n) (d n) / edgeCenter (N n) (d n) * |s₀|)
      atTop (nhds 0) := by simpa using hs1.mul_const |s₀|
  have hev : ∀ᶠ n in atTop, N₁ ≤ n ∧ 1 ≤ N n ∧
      edgeScale (N n) (d n) / edgeCenter (N n) (d n) * |s₀| ≤ 1 / 2 :=
    (eventually_ge_atTop N₁).and <| (hN.eventually (eventually_ge_atTop 1)).and
      (hs1s.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨Real.sqrt 2 * C₀, by positivity, N₀, fun n hn u hu ↦ ?_⟩
  obtain ⟨hn1, hN1, hs1b⟩ := hN₀ n hn
  have hmu : 0 < edgeCenter (N n) (d n) := edgeCenter_pos hN1
  have hsig : 0 < edgeScale (N n) (d n) := edgeScale_pos hN1
  have hx_ge : edgeCenter (N n) (d n) / 2 ≤ edgeCenter (N n) (d n) + edgeScale (N n) (d n) * u := by
    have h1 : edgeScale (N n) (d n) / edgeCenter (N n) (d n) * (-u) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (by linarith [neg_le_abs s₀]) (by positivity)).trans hs1b
    rw [div_mul_eq_mul_div, div_le_iff₀ hmu] at h1; linarith
  have hx_pos : 0 < edgeCenter (N n) (d n) + edgeScale (N n) (d n) * u := by linarith
  rw [scaled_laguerrePsi_eq_mul_phi hN1 hx_pos, mul_assoc, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (div_pos hmu hx_pos) _)]
  have hrat_le : (edgeCenter (N n) (d n) / (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * u)) ^
      (1 / 2 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    rw [div_le_iff₀ hx_pos]; linarith
  calc _ ≤ Real.sqrt 2 * (C₀ * Real.exp (-c * u)) :=
        mul_le_mul hrat_le (hN₁ n hn1 u hu) (abs_nonneg _) (Real.sqrt_nonneg 2)
    _ = _ := by ring

/-- Pointwise Plancherel--Rotach Airy limit for `laguerrePsi` at fixed shift `N n - j`. -/
theorem tendsto_scaled_laguerrePsi {N d : ℕ → ℕ} {γ : ℝ} (hγ0 : 0 < γ) (j : ℕ)
    (hN : Tendsto N atTop atTop)
    (hratio : Tendsto (fun n ↦ (N n : ℝ) / ((N n + d n : ℕ) : ℝ)) atTop (nhds γ))
    {u : ℕ → ℝ} {u₀ : ℝ} (hu : Tendsto u atTop (nhds u₀)) :
    Tendsto (fun n ↦ (-1 : ℝ) ^ (N n - j) *
        edgeScale (N n) (d n) * laguerreRecCoeff (d n) (N n) ^ (1 / 2 : ℝ) *
        laguerrePsi (d n) (N n - j) (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * u n))
      atTop (nhds (Real.airyAi u₀)) := by
  have hphi := tendsto_scaled_laguerrePhi hγ0 j hN hratio hu
  have hs1 := tendsto_edgeScale_div_edgeCenter (d := d) hN
  have hxu_lim : Tendsto (fun n ↦ edgeScale (N n) (d n) / edgeCenter (N n) (d n) * u n)
      atTop (nhds 0) := by simpa using hs1.mul hu
  have hrat : Tendsto (fun n ↦ (1 + edgeScale (N n) (d n) / edgeCenter (N n) (d n) * u n)⁻¹ ^
      (1 / 2 : ℝ)) atTop (nhds 1) := by
    have h1 : Tendsto (fun n ↦ 1 + edgeScale (N n) (d n) / edgeCenter (N n) (d n) * u n)
        atTop (nhds 1) := by simpa using tendsto_const_nhds.add hxu_lim
    have h2 := (Real.continuous_rpow_const
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt.tendsto.comp (h1.inv₀ one_ne_zero)
    rw [inv_one, Real.one_rpow] at h2; exact h2
  have hprod := hrat.mul hphi
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [hN.eventually (eventually_ge_atTop 1),
    hxu_lim.eventually (Ioi_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0))] with n hn hxu
  have hmu : 0 < edgeCenter (N n) (d n) := edgeCenter_pos hn
  have hx_pos : 0 < edgeCenter (N n) (d n) + edgeScale (N n) (d n) * u n := by
    have : -(1 / 2 : ℝ) < edgeScale (N n) (d n) / edgeCenter (N n) (d n) * u n := hxu
    rw [div_mul_eq_mul_div, lt_div_iff₀ hmu] at this; linarith
  have h1 : (1 + edgeScale (N n) (d n) / edgeCenter (N n) (d n) * u n)⁻¹ =
      edgeCenter (N n) (d n) / (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * u n) := by
    field_simp [hmu.ne', hx_pos.ne']
  rw [h1]
  have heq := scaled_laguerrePsi_eq_mul_phi (d := d n) (k := N n - j) hn hx_pos
  linear_combination -((-1 : ℝ) ^ (N n - j)) * heq

private lemma integral_Ioi_affine_subst (f : ℝ → ℝ) (a : ℝ) {b : ℝ} (hb : 0 < b) (u : ℝ) :
    ∫ x in Set.Ioi (a + b * u), f x = b * ∫ v in Set.Ioi u, f (a + b * v) := by
  have h1 := MeasureTheory.integral_comp_mul_left_Ioi (fun y ↦ f (a + y)) u hb
  rw [smul_eq_mul] at h1
  have h2 : ∫ y in Set.Ioi (b * u), f (a + y) = ∫ x in Set.Ioi (a + b * u), f x := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_add_left_eq_self (Set.indicator (Set.Ioi (a + b * u)) f) a]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ Set.Ioi (b * u)
    · have hy' : a + y ∈ Set.Ioi (a + b * u) := by
        simp only [Set.mem_Ioi] at hy ⊢; linarith
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
    · have hy' : a + y ∉ Set.Ioi (a + b * u) := by
        simp only [Set.mem_Ioi] at hy ⊢; linarith
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
  rw [← h2, h1, ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]

/-- Uniform exponential bound for upper tails of `laguerrePsi` at fixed shift `N n - j`. -/
theorem uniform_exp_bound_scaled_laguerrePsi_tail {N d : ℕ → ℕ} {γ : ℝ} (hγ0 : 0 < γ) (j : ℕ)
    (hN : Tendsto N atTop atTop)
    (hratio : Tendsto (fun n ↦ (N n : ℝ) / ((N n + d n : ℕ) : ℝ)) atTop (nhds γ))
    (s₀ : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ u ≥ s₀,
      |laguerreRecCoeff (d n) (N n) ^ (1 / 2 : ℝ) *
        ∫ x in Set.Ioi (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * u),
          laguerrePsi (d n) (N n - j) x| ≤
      C * Real.exp (-c * u) := by
  obtain ⟨C₀, hC₀, N₁, hN₁⟩ := uniform_exp_bound_scaled_laguerrePsi hγ0 j hN hratio s₀ hc
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hN.eventually (eventually_ge_atTop 1))
  refine ⟨C₀ / c, by positivity, max N₁ N₂, fun n hn u hu ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hN1 : 1 ≤ N n := hN₂ n (le_trans (le_max_right _ _) hn)
  have hsig : 0 < edgeScale (N n) (d n) := edgeScale_pos hN1
  rw [integral_Ioi_affine_subst _ (edgeCenter (N n) (d n)) hsig u,
    ← mul_assoc, mul_comm (laguerreRecCoeff (d n) (N n) ^ (1 / 2 : ℝ)) (edgeScale (N n) (d n)),
    ← integral_const_mul]
  have hint_exp : IntegrableOn (fun v : ℝ ↦ C₀ * Real.exp (-c * v)) (Set.Ioi u) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) u).const_mul C₀
  have hle : |∫ v in Set.Ioi u, edgeScale (N n) (d n) *
        laguerreRecCoeff (d n) (N n) ^ (1 / 2 : ℝ) *
        laguerrePsi (d n) (N n - j) (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * v)| ≤
      ∫ v in Set.Ioi u, C₀ * Real.exp (-c * v) := by
    rw [← Real.norm_eq_abs]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    have hint_norm : IntegrableOn (fun v : ℝ ↦
        ‖edgeScale (N n) (d n) * laguerreRecCoeff (d n) (N n) ^ (1 / 2 : ℝ) *
          laguerrePsi (d n) (N n - j) (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * v)‖)
        (Set.Ioi u) volume := by
      refine Integrable.mono' hint_exp ?_ ?_
      · have hmeas : Measurable (fun v : ℝ ↦
            edgeScale (N n) (d n) * laguerreRecCoeff (d n) (N n) ^ (1 / 2 : ℝ) *
              laguerrePsi (d n) (N n - j)
                (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * v)) := by
          simp only [laguerrePsi_def, laguerrePoly_def]
          fun_prop
        exact hmeas.norm.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs]
        exact hN₁ n hn1 v (le_trans hu (le_of_lt hv))
    refine MeasureTheory.setIntegral_mono_on hint_norm hint_exp measurableSet_Ioi fun v hv ↦ ?_
    rw [Real.norm_eq_abs]
    exact hN₁ n hn1 v (le_trans hu (le_of_lt hv))
  have heval : ∫ v in Set.Ioi u, C₀ * Real.exp (-c * v) = C₀ / c * Real.exp (-c * u) := by
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hc) u]
    field_simp [hc.ne']
  exact hle.trans_eq heval

/-- Pointwise limit of the rescaled tail `∫_{μ+σu}^∞ laguerrePsi` to `∫_u^∞ Real.airyAi`. -/
theorem tendsto_scaled_laguerrePsi_tail {N d : ℕ → ℕ} {γ : ℝ} (hγ0 : 0 < γ) (j : ℕ)
    (hN : Tendsto N atTop atTop)
    (hratio : Tendsto (fun n ↦ (N n : ℝ) / ((N n + d n : ℕ) : ℝ)) atTop (nhds γ))
    (u : ℝ) :
    Tendsto (fun n ↦ (-1 : ℝ) ^ (N n - j) * laguerreRecCoeff (d n) (N n) ^ (1 / 2 : ℝ) *
        ∫ x in Set.Ioi (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * u),
          laguerrePsi (d n) (N n - j) x)
      atTop (nhds (∫ v in Set.Ioi u, Real.airyAi v)) := by
  obtain ⟨C₀, hC₀, N₁, hN₁⟩ :=
    uniform_exp_bound_scaled_laguerrePsi hγ0 j hN hratio u zero_lt_one
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hN.eventually (eventually_ge_atTop 1))
  let N₀ := max N₁ N₂
  suffices hsh : Tendsto (fun m ↦ (-1 : ℝ) ^ (N (m + N₀) - j) *
      laguerreRecCoeff (d (m + N₀)) (N (m + N₀)) ^ (1 / 2 : ℝ) *
      ∫ x in Set.Ioi (edgeCenter (N (m + N₀)) (d (m + N₀)) +
        edgeScale (N (m + N₀)) (d (m + N₀)) * u),
        laguerrePsi (d (m + N₀)) (N (m + N₀) - j) x)
      atTop (nhds (∫ v in Set.Ioi u, Real.airyAi v)) from
    (tendsto_add_atTop_iff_nat N₀).mp hsh
  have hrewrite (m : ℕ) :
      (-1 : ℝ) ^ (N (m + N₀) - j) * laguerreRecCoeff (d (m + N₀)) (N (m + N₀)) ^ (1 / 2 : ℝ) *
        ∫ x in Set.Ioi (edgeCenter (N (m + N₀)) (d (m + N₀)) +
          edgeScale (N (m + N₀)) (d (m + N₀)) * u),
          laguerrePsi (d (m + N₀)) (N (m + N₀) - j) x =
      ∫ v in Set.Ioi u, (-1 : ℝ) ^ (N (m + N₀) - j) *
        edgeScale (N (m + N₀)) (d (m + N₀)) *
        laguerreRecCoeff (d (m + N₀)) (N (m + N₀)) ^ (1 / 2 : ℝ) *
        laguerrePsi (d (m + N₀)) (N (m + N₀) - j)
          (edgeCenter (N (m + N₀)) (d (m + N₀)) + edgeScale (N (m + N₀)) (d (m + N₀)) * v) := by
    have hNm : 1 ≤ N (m + N₀) := hN₂ _ (le_trans (le_max_right _ _) (Nat.le_add_left N₀ m))
    rw [integral_Ioi_affine_subst _ (edgeCenter _ _) (edgeScale_pos hNm) u,
      ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by ring
  simp_rw [hrewrite]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun v ↦ C₀ * Real.exp (-1 * v))
    ?_ ?_ ?_ ?_
  · intro m
    have hmeas : Measurable (fun v : ℝ ↦ (-1 : ℝ) ^ (N (m + N₀) - j) *
        edgeScale (N (m + N₀)) (d (m + N₀)) *
        laguerreRecCoeff (d (m + N₀)) (N (m + N₀)) ^ (1 / 2 : ℝ) *
        laguerrePsi (d (m + N₀)) (N (m + N₀) - j)
          (edgeCenter (N (m + N₀)) (d (m + N₀)) + edgeScale (N (m + N₀)) (d (m + N₀)) * v)) := by
      simp only [laguerrePsi_def, laguerrePoly_def]; fun_prop
    exact hmeas.aestronglyMeasurable
  · exact (integrableOn_exp_mul_Ioi (by norm_num) u).const_mul C₀
  · intro m
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [Real.norm_eq_abs, show (-1 : ℝ) ^ (N (m + N₀) - j) *
        edgeScale (N (m + N₀)) (d (m + N₀)) *
        laguerreRecCoeff (d (m + N₀)) (N (m + N₀)) ^ (1 / 2 : ℝ) *
        laguerrePsi (d (m + N₀)) (N (m + N₀) - j)
          (edgeCenter (N (m + N₀)) (d (m + N₀)) + edgeScale (N (m + N₀)) (d (m + N₀)) * v) =
      (-1 : ℝ) ^ (N (m + N₀) - j) *
        (edgeScale (N (m + N₀)) (d (m + N₀)) *
        laguerreRecCoeff (d (m + N₀)) (N (m + N₀)) ^ (1 / 2 : ℝ) *
        laguerrePsi (d (m + N₀)) (N (m + N₀) - j)
          (edgeCenter (N (m + N₀)) (d (m + N₀)) + edgeScale (N (m + N₀)) (d (m + N₀)) * v)) by ring,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hN₁ (m + N₀) (le_trans (le_max_left _ _) (Nat.le_add_left N₀ m)) v (le_of_lt hv)
  · filter_upwards with v
    exact (tendsto_scaled_laguerrePsi hγ0 j hN hratio (tendsto_const_nhds (x := v))).comp
      (tendsto_add_atTop_nat N₀)

/-- Uniform exponential bound for the rescaled Christoffel--Darboux kernel
`σ n * laguerreCDKernel (d n) (N n - j) (μ n + σ n * u) (μ n + σ n * v)`. -/
theorem uniform_exp_bound_scaled_laguerreCDKernel {N d : ℕ → ℕ} {γ : ℝ} (hγ0 : 0 < γ) (j : ℕ)
    (hN : Tendsto N atTop atTop)
    (hratio : Tendsto (fun n ↦ (N n : ℝ) / ((N n + d n : ℕ) : ℝ)) atTop (nhds γ))
    (s₀ : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ u ≥ s₀, ∀ v ≥ s₀,
      |edgeScale (N n) (d n) * laguerreCDKernel (d n) (N n - j)
          (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * u)
          (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * v)| ≤
      C * Real.exp (-c * (u + v)) := by
  obtain ⟨C₁, hC₁, N₁, hN₁⟩ := uniform_exp_bound_scaled_laguerrePhi hγ0 j hN hratio s₀ hc
  obtain ⟨C₂, hC₂, N₂, hN₂⟩ := uniform_exp_bound_scaled_laguerrePhi hγ0 (j + 1) hN hratio s₀ hc
  have hs1 := tendsto_edgeScale_div_edgeCenter (d := d) hN
  have hs1s : Tendsto (fun n ↦ edgeScale (N n) (d n) / edgeCenter (N n) (d n) * |s₀|)
      atTop (nhds 0) := by simpa using hs1.mul_const |s₀|
  have hev : ∀ᶠ n in atTop,
      N₁ ≤ n ∧ N₂ ≤ n ∧ j + 2 ≤ N n ∧
      edgeScale (N n) (d n) / edgeCenter (N n) (d n) * |s₀| ≤ 1 / 2 :=
    (eventually_ge_atTop N₁).and <| (eventually_ge_atTop N₂).and <|
      (hN.eventually (eventually_ge_atTop (j + 2))).and
      (hs1s.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨C₁ * C₂ / c, by positivity, N₀, fun n hn u hu v hv ↦ ?_⟩
  obtain ⟨hn1, hn2, hNj, hs1b⟩ := hN₀ n hn
  set μ := edgeCenter (N n) (d n)
  set σ := edgeScale (N n) (d n)
  set M := N n - j
  have hN1 : 1 ≤ N n := by omega
  have hM1 : 1 ≤ M := by omega
  have hmu : 0 < μ := edgeCenter_pos hN1
  have hsig : 0 < σ := edgeScale_pos hN1
  have hx_ge : μ / 2 ≤ μ + σ * u := by
    have h1 : σ / μ * (-u) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (by linarith [neg_le_abs s₀]) (by positivity)).trans hs1b
    rw [div_mul_eq_mul_div, div_le_iff₀ hmu] at h1; linarith
  have hy_ge : μ / 2 ≤ μ + σ * v := by
    have h1 : σ / μ * (-v) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (by linarith [neg_le_abs s₀]) (by positivity)).trans hs1b
    rw [div_mul_eq_mul_div, div_le_iff₀ hmu] at h1; linarith
  have hx_pos : 0 < μ + σ * u := by linarith
  have hy_pos : 0 < μ + σ * v := by linarith
  rw [laguerreCDKernel_eq_integral_Ioi (d n) hM1 hx_pos hy_pos]
  -- Substitute t = 1 + (σ / μ) * w on w ∈ (0, ∞)!
  have hsubst := integral_Ioi_affine_subst
    (fun t ↦ laguerrePhi (d n) M (t * (μ + σ * u)) * laguerrePhi (d n) (M - 1) (t * (μ + σ * v)) +
      laguerrePhi (d n) (M - 1) (t * (μ + σ * u)) * laguerrePhi (d n) M (t * (μ + σ * v)))
    1 (div_pos hsig hmu) 0
  rw [mul_zero, add_zero] at hsubst
  rw [hsubst]
  -- Prefactor: a_M ≤ a_N = μ^2 / σ^3, so a_M * σ^2 / (2 μ) ≤ (μ / σ) / 2!
  have haM_le : laguerreRecCoeff (d n) M ≤ laguerreRecCoeff (d n) (N n) := by
    rw [laguerreRecCoeff_def, laguerreRecCoeff_def]
    refine Real.sqrt_le_sqrt (mul_le_mul ?_ ?_ (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    · exact_mod_cast Nat.sub_le (N n) j
    · exact_mod_cast (by omega : N n - j + d n ≤ N n + d n)
  have hpref_le : σ * (laguerreRecCoeff (d n) M / 2) * (σ / μ) ≤ (μ / σ) / 2 := by
    have hcube := edgeScale_cube_mul_recCoeff (d := d n) hN1
    have h1 : σ * (laguerreRecCoeff (d n) M / 2) * (σ / μ) ≤
        σ * (laguerreRecCoeff (d n) (N n) / 2) * (σ / μ) := by gcongr
    have h2 : σ * (laguerreRecCoeff (d n) (N n) / 2) * (σ / μ) = (μ / σ) / 2 := by
      field_simp [hmu.ne', hsig.ne']
      linear_combination hcube
    linarith
  have hMsub : M - 1 = N n - (j + 1) := by dsimp only [M]; omega
  rw [hMsub]
  -- Bound the integral over w ∈ (0, ∞)
  have hint_exp : IntegrableOn (fun w : ℝ ↦ (2 * C₁ * C₂ * Real.exp (-c * (u + v))) *
      Real.exp (-c * w)) (Set.Ioi (0 : ℝ)) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).const_mul _
  have hpt (w : ℝ) (hw : 0 < w) :
      (μ / σ) * |laguerrePhi (d n) M ((1 + σ / μ * w) * (μ + σ * u)) *
          laguerrePhi (d n) (N n - (j + 1)) ((1 + σ / μ * w) * (μ + σ * v)) +
        laguerrePhi (d n) (N n - (j + 1)) ((1 + σ / μ * w) * (μ + σ * u)) *
          laguerrePhi (d n) M ((1 + σ / μ * w) * (μ + σ * v))| ≤
      (2 * C₁ * C₂ * Real.exp (-c * (u + v))) * Real.exp (-c * w) := by
    set uw : ℝ := u + w * (1 + σ / μ * u)
    set vw : ℝ := v + w * (1 + σ / μ * v)
    have hux : (1 + σ / μ * w) * (μ + σ * u) = μ + σ * uw := by
      dsimp only [uw]; field_simp [hmu.ne']; ring
    have hvy : (1 + σ / μ * w) * (μ + σ * v) = μ + σ * vw := by
      dsimp only [vw]; field_simp [hmu.ne']; ring
    have huw_ge : u + w / 2 ≤ uw := by
      dsimp only [uw]
      have h1 : 1 / 2 ≤ 1 + σ / μ * u := by
        have : μ / 2 ≤ μ + σ * u := hx_ge
        rw [show 1 + σ / μ * u = (μ + σ * u) / μ by field_simp [hmu.ne']]
        rw [le_div_iff₀ hmu]; linarith
      nlinarith
    have hvw_ge : v + w / 2 ≤ vw := by
      dsimp only [vw]
      have h1 : 1 / 2 ≤ 1 + σ / μ * v := by
        have : μ / 2 ≤ μ + σ * v := hy_ge
        rw [show 1 + σ / μ * v = (μ + σ * v) / μ by field_simp [hmu.ne']]
        rw [le_div_iff₀ hmu]; linarith
      nlinarith
    have hb1u := hN₁ n hn1 uw (by linarith)
    have hb2v := hN₂ n hn2 vw (by linarith)
    have hb2u := hN₂ n hn2 uw (by linarith)
    have hb1v := hN₁ n hn1 vw (by linarith)
    have hrp_sq : ((μ / σ) ^ (1 / 2 : ℝ)) * ((μ / σ) ^ (1 / 2 : ℝ)) = μ / σ := by
      rw [← Real.rpow_add (div_pos hmu hsig), add_halves, Real.rpow_one]
    have hexp_uv : Real.exp (-c * uw) * Real.exp (-c * vw) ≤
        Real.exp (-c * (u + v)) * Real.exp (-c * w) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr; nlinarith
    rw [hux, hvy]
    have htri : (μ / σ) * |laguerrePhi (d n) M (μ + σ * uw) *
          laguerrePhi (d n) (N n - (j + 1)) (μ + σ * vw) +
        laguerrePhi (d n) (N n - (j + 1)) (μ + σ * uw) * laguerrePhi (d n) M (μ + σ * vw)| ≤
        |((μ / σ) ^ (1 / 2 : ℝ) * laguerrePhi (d n) M (μ + σ * uw))| *
          |((μ / σ) ^ (1 / 2 : ℝ) * laguerrePhi (d n) (N n - (j + 1)) (μ + σ * vw))| +
        |((μ / σ) ^ (1 / 2 : ℝ) * laguerrePhi (d n) (N n - (j + 1)) (μ + σ * uw))| *
          |((μ / σ) ^ (1 / 2 : ℝ) * laguerrePhi (d n) M (μ + σ * vw))| := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos (div_pos hmu hsig) _)]
      have hre : (μ / σ) ^ (1 / 2 : ℝ) * |laguerrePhi (d n) M (μ + σ * uw)| *
            ((μ / σ) ^ (1 / 2 : ℝ) * |laguerrePhi (d n) (N n - (j + 1)) (μ + σ * vw)|) +
          (μ / σ) ^ (1 / 2 : ℝ) * |laguerrePhi (d n) (N n - (j + 1)) (μ + σ * uw)| *
            ((μ / σ) ^ (1 / 2 : ℝ) * |laguerrePhi (d n) M (μ + σ * vw)|) =
          (μ / σ) * (|laguerrePhi (d n) M (μ + σ * uw) *
              laguerrePhi (d n) (N n - (j + 1)) (μ + σ * vw)| +
            |laguerrePhi (d n) (N n - (j + 1)) (μ + σ * uw) *
              laguerrePhi (d n) M (μ + σ * vw)|) := by
        rw [abs_mul, abs_mul]; linear_combination
          (|laguerrePhi (d n) M (μ + σ * uw)| * |laguerrePhi (d n) (N n - (j + 1)) (μ + σ * vw)| +
            |laguerrePhi (d n) (N n - (j + 1)) (μ + σ * uw)| * |laguerrePhi (d n) M (μ + σ * vw)|) *
          hrp_sq
      rw [hre]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    calc _ ≤ (C₁ * Real.exp (-c * uw)) * (C₂ * Real.exp (-c * vw)) +
            (C₂ * Real.exp (-c * uw)) * (C₁ * Real.exp (-c * vw)) :=
          htri.trans (add_le_add (mul_le_mul hb1u hb2v (abs_nonneg _) (by positivity))
            (mul_le_mul hb2u hb1v (abs_nonneg _) (by positivity)))
      _ = 2 * C₁ * C₂ * (Real.exp (-c * uw) * Real.exp (-c * vw)) := by ring
      _ ≤ 2 * C₁ * C₂ * (Real.exp (-c * (u + v)) * Real.exp (-c * w)) :=
          mul_le_mul_of_nonneg_left hexp_uv (by positivity)
      _ = _ := by ring
  have hint_norm : IntegrableOn (fun w : ℝ ↦
      (μ / σ) * ‖laguerrePhi (d n) M ((1 + σ / μ * w) * (μ + σ * u)) *
          laguerrePhi (d n) (N n - (j + 1)) ((1 + σ / μ * w) * (μ + σ * v)) +
        laguerrePhi (d n) (N n - (j + 1)) ((1 + σ / μ * w) * (μ + σ * u)) *
          laguerrePhi (d n) M ((1 + σ / μ * w) * (μ + σ * v))‖) (Set.Ioi (0 : ℝ)) volume := by
    refine Integrable.mono' hint_exp ?_ ?_
    · have hmeas : Measurable (fun w : ℝ ↦
          laguerrePhi (d n) M ((1 + σ / μ * w) * (μ + σ * u)) *
            laguerrePhi (d n) (N n - (j + 1)) ((1 + σ / μ * w) * (μ + σ * v)) +
          laguerrePhi (d n) (N n - (j + 1)) ((1 + σ / μ * w) * (μ + σ * u)) *
            laguerrePhi (d n) M ((1 + σ / μ * w) * (μ + σ * v))) := by
        simp only [laguerrePhi_def, laguerrePoly_def]; fun_prop
      exact (hmeas.norm.const_mul (μ / σ)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos hmu hsig), abs_norm, Real.norm_eq_abs]
      exact hpt w hw
  have hint_bound : (μ / σ) * ‖∫ w in Set.Ioi (0 : ℝ),
      (laguerrePhi (d n) M ((1 + σ / μ * w) * (μ + σ * u)) *
          laguerrePhi (d n) (N n - (j + 1)) ((1 + σ / μ * w) * (μ + σ * v)) +
        laguerrePhi (d n) (N n - (j + 1)) ((1 + σ / μ * w) * (μ + σ * u)) *
          laguerrePhi (d n) M ((1 + σ / μ * w) * (μ + σ * v)))‖ ≤
      2 * C₁ * C₂ / c * Real.exp (-c * (u + v)) := by
    calc (μ / σ) * ‖∫ w in Set.Ioi (0 : ℝ), _‖
        ≤ (μ / σ) * ∫ w in Set.Ioi (0 : ℝ), ‖_‖ :=
          mul_le_mul_of_nonneg_left (MeasureTheory.norm_integral_le_integral_norm _) (by positivity)
      _ = ∫ w in Set.Ioi (0 : ℝ), (μ / σ) * ‖_‖ := (integral_const_mul _ _).symm
      _ ≤ ∫ w in Set.Ioi (0 : ℝ), (2 * C₁ * C₂ * Real.exp (-c * (u + v))) * Real.exp (-c * w) :=
          MeasureTheory.setIntegral_mono_on hint_norm hint_exp measurableSet_Ioi fun w hw ↦ by
            rw [Real.norm_eq_abs]; exact hpt w hw
      _ = 2 * C₁ * C₂ / c * Real.exp (-c * (u + v)) := by
          rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hc) 0, mul_zero,
            Real.exp_zero]
          field_simp [hc.ne']
  rw [show σ * (-(laguerreRecCoeff (d n) M / 2) * (σ / μ * ∫ w in Set.Ioi (0 : ℝ),
        (laguerrePhi (d n) M ((1 + σ / μ * w) * (μ + σ * u)) *
            laguerrePhi (d n) (N n - (j + 1)) ((1 + σ / μ * w) * (μ + σ * v)) +
          laguerrePhi (d n) (N n - (j + 1)) ((1 + σ / μ * w) * (μ + σ * u)) *
            laguerrePhi (d n) M ((1 + σ / μ * w) * (μ + σ * v))))) =
      -(σ * (laguerreRecCoeff (d n) M / 2) * (σ / μ)) * ∫ w in Set.Ioi (0 : ℝ),
        (laguerrePhi (d n) M ((1 + σ / μ * w) * (μ + σ * u)) *
            laguerrePhi (d n) (N n - (j + 1)) ((1 + σ / μ * w) * (μ + σ * v)) +
          laguerrePhi (d n) (N n - (j + 1)) ((1 + σ / μ * w) * (μ + σ * u)) *
            laguerrePhi (d n) M ((1 + σ / μ * w) * (μ + σ * v))) by ring,
    abs_mul, abs_neg, abs_of_pos (mul_pos (mul_pos hsig (half_pos (laguerreRecCoeff_pos hM1)))
      (div_pos hsig hmu))]
  calc σ * (laguerreRecCoeff (d n) M / 2) * (σ / μ) * |∫ w in Set.Ioi (0 : ℝ), _|
      ≤ ((μ / σ) / 2) * |∫ w in Set.Ioi (0 : ℝ), _| :=
        mul_le_mul_of_nonneg_right hpref_le (abs_nonneg _)
    _ = (1 / 2 : ℝ) * ((μ / σ) * ‖∫ w in Set.Ioi (0 : ℝ), _‖) := by rw [Real.norm_eq_abs]; ring
    _ ≤ (1 / 2 : ℝ) * (2 * C₁ * C₂ / c * Real.exp (-c * (u + v))) :=
        mul_le_mul_of_nonneg_left hint_bound (by norm_num)
    _ = C₁ * C₂ / c * Real.exp (-c * (u + v)) := by ring

/-- Pointwise limit of the rescaled Christoffel--Darboux kernel to `(airyKernel u v).re`. -/
theorem tendsto_scaled_laguerreCDKernel {N d : ℕ → ℕ} {γ : ℝ} (hγ0 : 0 < γ) (j : ℕ)
    (hN : Tendsto N atTop atTop)
    (hratio : Tendsto (fun n ↦ (N n : ℝ) / ((N n + d n : ℕ) : ℝ)) atTop (nhds γ))
    (u v : ℝ) :
    Tendsto (fun n ↦ edgeScale (N n) (d n) * laguerreCDKernel (d n) (N n - j)
        (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * u)
        (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * v))
      atTop (nhds ((airyKernel (u : ℂ) (v : ℂ)).re)) := by
  rw [bbp_re_AiK_eq_int_Ioi]
  set s₀ := min u v
  obtain ⟨C₁, hC₁, N₁, hN₁⟩ :=
    uniform_exp_bound_scaled_laguerrePhi hγ0 j hN hratio s₀ zero_lt_one
  obtain ⟨C₂, hC₂, N₂, hN₂⟩ :=
    uniform_exp_bound_scaled_laguerrePhi hγ0 (j + 1) hN hratio s₀ zero_lt_one
  have hs1 := tendsto_edgeScale_div_edgeCenter (d := d) hN
  have hs1s : Tendsto (fun n ↦ edgeScale (N n) (d n) / edgeCenter (N n) (d n) * |s₀|)
      atTop (nhds 0) := by simpa using hs1.mul_const |s₀|
  have hev : ∀ᶠ n in atTop,
      N₁ ≤ n ∧ N₂ ≤ n ∧ j + 2 ≤ N n ∧
      edgeScale (N n) (d n) / edgeCenter (N n) (d n) * |s₀| ≤ 1 / 2 :=
    (eventually_ge_atTop N₁).and <| (eventually_ge_atTop N₂).and <|
      (hN.eventually (eventually_ge_atTop (j + 2))).and
      (hs1s.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  -- Prefactor ratio a_{N-j} / a_N → 1
  have ha_rat : Tendsto (fun n ↦ laguerreRecCoeff (d n) (N n - j) /
      laguerreRecCoeff (d n) (N n)) atTop (nhds 1) := by
    have hinvN : Tendsto (fun n ↦ ((N n : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
    have hinvNd : Tendsto (fun n ↦ (((N n + d n : ℕ) : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
        (Filter.tendsto_atTop_atTop.mpr fun b ↦ by
          obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp hN b
          exact ⟨M, fun n hn ↦ le_trans (hM n hn) (Nat.le_add_right _ _)⟩))
    have h1 : Tendsto (fun n ↦ Real.sqrt ((1 - (j : ℝ) * ((N n : ℝ))⁻¹) *
        (1 - (j : ℝ) * (((N n + d n : ℕ) : ℝ))⁻¹))) atTop (nhds 1) := by
      have ha : Tendsto (fun n ↦ (1 - (j : ℝ) * ((N n : ℝ))⁻¹) *
          (1 - (j : ℝ) * (((N n + d n : ℕ) : ℝ))⁻¹)) atTop (nhds 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hinvN.const_mul (j : ℝ))).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub (hinvNd.const_mul (j : ℝ)))
      have hb := Real.continuous_sqrt.continuousAt.tendsto.comp ha
      rw [Real.sqrt_one] at hb; exact hb
    refine h1.congr' ?_
    filter_upwards [hN.eventually (eventually_ge_atTop (j + 1))] with n hn
    have hN0 : (0 : ℝ) < (N n : ℝ) := by exact_mod_cast (by omega : 0 < N n)
    have hD0 : (0 : ℝ) < ((N n + d n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N n + d n)
    rw [laguerreRecCoeff_def, laguerreRecCoeff_def, ← Real.sqrt_div (by positivity),
      Nat.cast_sub (by omega), show N n - j + d n = N n + d n - j by omega,
      Nat.cast_sub (by omega)]
    congr 1; field_simp [hN0.ne', hD0.ne']
  -- Integrand after scaling by (-1)^{N-j} (-1)^{N-j-1} = -1 and (μ/σ)
  let G : ℕ → ℝ → ℝ := fun n w ↦
    let μ := edgeCenter (N n) (d n)
    let σ := edgeScale (N n) (d n)
    let f1 (z : ℝ) := (-1 : ℝ) ^ (N n - j) * (μ / σ) ^ (1 / 2 : ℝ) *
      laguerrePhi (d n) (N n - j) (μ + σ * z)
    let f2 (z : ℝ) := (-1 : ℝ) ^ (N n - (j + 1)) * (μ / σ) ^ (1 / 2 : ℝ) *
      laguerrePhi (d n) (N n - (j + 1)) (μ + σ * z)
    f1 (u + w * (1 + σ / μ * u)) * f2 (v + w * (1 + σ / μ * v)) +
    f2 (u + w * (1 + σ / μ * u)) * f1 (v + w * (1 + σ / μ * v))
  have hG_lim : Tendsto (fun m ↦ ∫ w in Set.Ioi (0 : ℝ), G (m + N₀) w) atTop
      (nhds (∫ w in Set.Ioi (0 : ℝ), (2 * (Real.airyAi (u + w) * Real.airyAi (v + w))))) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun w ↦ (2 * C₁ * C₂ * Real.exp (-(u + v))) * Real.exp (-w)) ?_ ?_ ?_ ?_
    · intro m
      have hmeas : Measurable (G (m + N₀)) := by
        simp only [G, laguerrePhi_def, laguerrePoly_def]; fun_prop
      exact hmeas.aestronglyMeasurable
    · simpa using (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul
        (2 * C₁ * C₂ * Real.exp (-(u + v)))
    · intro m
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      obtain ⟨hn1, hn2, hNj, hs1b⟩ := hN₀ (m + N₀) (Nat.le_add_left N₀ m)
      set n := m + N₀
      set μ := edgeCenter (N n) (d n)
      set σ := edgeScale (N n) (d n)
      have hN1 : 1 ≤ N n := by omega
      have hmu : 0 < μ := edgeCenter_pos hN1
      have hsig : 0 < σ := edgeScale_pos hN1
      have h1u : 1 / 2 ≤ 1 + σ / μ * u := by
        have h := (mul_le_mul_of_nonneg_left (show -u ≤ |s₀| by
          linarith [min_le_left u v, neg_le_abs s₀]) (by positivity : 0 ≤ σ / μ)).trans hs1b
        linarith
      have h1v : 1 / 2 ≤ 1 + σ / μ * v := by
        have h := (mul_le_mul_of_nonneg_left (show -v ≤ |s₀| by
          linarith [min_le_right u v, neg_le_abs s₀]) (by positivity : 0 ≤ σ / μ)).trans hs1b
        linarith
      set uw := u + w * (1 + σ / μ * u)
      set vw := v + w * (1 + σ / μ * v)
      have huw : u + w / 2 ≤ uw := by dsimp only [uw]; nlinarith [show 0 < w from hw]
      have hvw : v + w / 2 ≤ vw := by dsimp only [vw]; nlinarith [show 0 < w from hw]
      have hb1u := hN₁ n hn1 uw (by linarith [min_le_left u v, show 0 < w from hw])
      have hb2v := hN₂ n hn2 vw (by linarith [min_le_right u v, show 0 < w from hw])
      have hb2u := hN₂ n hn2 uw (by linarith [min_le_left u v, show 0 < w from hw])
      have hb1v := hN₁ n hn1 vw (by linarith [min_le_right u v, show 0 < w from hw])
      have hprod_abs (a b : ℕ) (p q r s : ℝ) :
          |((-1 : ℝ) ^ a * p * q) * ((-1 : ℝ) ^ b * r * s)| = |p * q| * |r * s| := by
        simp [abs_mul]
      rw [Real.norm_eq_abs]
      dsimp only [G]
      refine (abs_add_le _ _).trans ?_
      rw [hprod_abs, hprod_abs]
      have hexp : Real.exp (-1 * uw) * Real.exp (-1 * vw) ≤
          Real.exp (-(u + v)) * Real.exp (-w) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr; linarith
      calc _ ≤ (C₁ * Real.exp (-1 * uw)) * (C₂ * Real.exp (-1 * vw)) +
              (C₂ * Real.exp (-1 * uw)) * (C₁ * Real.exp (-1 * vw)) :=
            add_le_add (mul_le_mul hb1u hb2v (abs_nonneg _) (by positivity))
              (mul_le_mul hb2u hb1v (abs_nonneg _) (by positivity))
        _ = 2 * C₁ * C₂ * (Real.exp (-1 * uw) * Real.exp (-1 * vw)) := by ring
        _ ≤ 2 * C₁ * C₂ * (Real.exp (-(u + v)) * Real.exp (-w)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = _ := by ring
    · filter_upwards with w
      have huw_lim : Tendsto (fun n ↦ u + w * (1 + edgeScale (N n) (d n) /
          edgeCenter (N n) (d n) * u)) atTop (nhds (u + w)) := by
        simpa using tendsto_const_nhds.add
          (((tendsto_const_nhds (x := (1 : ℝ))).add (hs1.mul_const u)).const_mul w)
      have hvw_lim : Tendsto (fun n ↦ v + w * (1 + edgeScale (N n) (d n) /
          edgeCenter (N n) (d n) * v)) atTop (nhds (v + w)) := by
        simpa using tendsto_const_nhds.add
          (((tendsto_const_nhds (x := (1 : ℝ))).add (hs1.mul_const v)).const_mul w)
      have h1u := tendsto_scaled_laguerrePhi hγ0 j hN hratio huw_lim
      have h2v := tendsto_scaled_laguerrePhi hγ0 (j + 1) hN hratio hvw_lim
      have h2u := tendsto_scaled_laguerrePhi hγ0 (j + 1) hN hratio huw_lim
      have h1v := tendsto_scaled_laguerrePhi hγ0 j hN hratio hvw_lim
      have hsum := (h1u.mul h2v).add (h2u.mul h1v)
      rw [show Real.airyAi (u + w) * Real.airyAi (v + w) +
          Real.airyAi (u + w) * Real.airyAi (v + w) =
          2 * (Real.airyAi (u + w) * Real.airyAi (v + w)) by ring] at hsum
      exact hsum.comp (tendsto_add_atTop_nat N₀)
  have hG_lim' : Tendsto (fun n ↦ (laguerreRecCoeff (d n) (N n - j) /
      laguerreRecCoeff (d n) (N n)) * (1 / 2 : ℝ) * ∫ w in Set.Ioi (0 : ℝ), G n w) atTop
      (nhds (∫ w in Set.Ioi (0 : ℝ), Real.airyAi (u + w) * Real.airyAi (v + w))) := by
    have hG_unshifted : Tendsto (fun n ↦ ∫ w in Set.Ioi (0 : ℝ), G n w) atTop
        (nhds (∫ w in Set.Ioi (0 : ℝ), (2 * (Real.airyAi (u + w) * Real.airyAi (v + w))))) :=
      (tendsto_add_atTop_iff_nat N₀).mp hG_lim
    have h1 := (ha_rat.mul_const (1 / 2 : ℝ)).mul hG_unshifted
    rw [integral_const_mul] at h1
    simpa [mul_assoc] using h1
  refine hG_lim'.congr' ?_
  filter_upwards [hev] with n ⟨_, _, hNj, hs1b⟩
  set μ := edgeCenter (N n) (d n)
  set σ := edgeScale (N n) (d n)
  set M := N n - j
  have hN1 : 1 ≤ N n := by omega
  have hM1 : 1 ≤ M := by omega
  have hmu : 0 < μ := edgeCenter_pos hN1
  have hsig : 0 < σ := edgeScale_pos hN1
  have hx_pos : 0 < μ + σ * u := by
    have h := (mul_le_mul_of_nonneg_left (show -u ≤ |s₀| by
      linarith [min_le_left u v, neg_le_abs s₀]) (by positivity : 0 ≤ σ / μ)).trans hs1b
    rw [div_mul_eq_mul_div, div_le_iff₀ hmu] at h; linarith
  have hy_pos : 0 < μ + σ * v := by
    have h := (mul_le_mul_of_nonneg_left (show -v ≤ |s₀| by
      linarith [min_le_right u v, neg_le_abs s₀]) (by positivity : 0 ≤ σ / μ)).trans hs1b
    rw [div_mul_eq_mul_div, div_le_iff₀ hmu] at h; linarith
  rw [laguerreCDKernel_eq_integral_Ioi (d n) hM1 hx_pos hy_pos]
  have hsubst := integral_Ioi_affine_subst
    (fun t ↦ laguerrePhi (d n) M (t * (μ + σ * u)) * laguerrePhi (d n) (M - 1) (t * (μ + σ * v)) +
      laguerrePhi (d n) (M - 1) (t * (μ + σ * u)) * laguerrePhi (d n) M (t * (μ + σ * v)))
    1 (div_pos hsig hmu) 0
  rw [mul_zero, add_zero] at hsubst
  rw [hsubst]
  have hsign : (-1 : ℝ) ^ (N n - j) * (-1 : ℝ) ^ (N n - (j + 1)) = -1 := by
    rw [← pow_add, show N n - j + (N n - (j + 1)) = 2 * (N n - (j + 1)) + 1 by omega,
      pow_succ, pow_mul]; norm_num
  have hrp_sq : (μ / σ) ^ (1 / 2 : ℝ) * (μ / σ) ^ (1 / 2 : ℝ) = μ / σ := by
    rw [← Real.rpow_add (div_pos hmu hsig), add_halves, Real.rpow_one]
  have hMsub : M - 1 = N n - (j + 1) := by dsimp only [M]; omega
  have hG_eq : ∫ w in Set.Ioi (0 : ℝ), G n w =
      (-(μ / σ)) * ∫ w in Set.Ioi (0 : ℝ),
        (laguerrePhi (d n) M ((1 + σ / μ * w) * (μ + σ * u)) *
          laguerrePhi (d n) (M - 1) ((1 + σ / μ * w) * (μ + σ * v)) +
        laguerrePhi (d n) (M - 1) ((1 + σ / μ * w) * (μ + σ * u)) *
          laguerrePhi (d n) M ((1 + σ / μ * w) * (μ + σ * v))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
    have hux : (1 + σ / μ * w) * (μ + σ * u) = μ + σ * (u + w * (1 + σ / μ * u)) := by
      field_simp [hmu.ne']; ring
    have hvy : (1 + σ / μ * w) * (μ + σ * v) = μ + σ * (v + w * (1 + σ / μ * v)) := by
      field_simp [hmu.ne']; ring
    dsimp only [G]
    rw [hMsub, hux, hvy]
    set a1 := laguerrePhi (d n) (N n - j) (μ + σ * (u + w * (1 + σ / μ * u)))
    set b1 := laguerrePhi (d n) (N n - (j + 1)) (μ + σ * (v + w * (1 + σ / μ * v)))
    set a2 := laguerrePhi (d n) (N n - (j + 1)) (μ + σ * (u + w * (1 + σ / μ * u)))
    set b2 := laguerrePhi (d n) (N n - j) (μ + σ * (v + w * (1 + σ / μ * v)))
    have h1 : (-1 : ℝ) ^ (N n - j) * (μ / σ) ^ (1 / 2 : ℝ) * a1 *
        ((-1 : ℝ) ^ (N n - (j + 1)) * (μ / σ) ^ (1 / 2 : ℝ) * b1) =
        -(μ / σ) * (a1 * b1) := by
      calc _ = ((-1 : ℝ) ^ (N n - j) * (-1 : ℝ) ^ (N n - (j + 1))) *
            ((μ / σ) ^ (1 / 2 : ℝ) * (μ / σ) ^ (1 / 2 : ℝ)) * (a1 * b1) := by ring
        _ = -(μ / σ) * (a1 * b1) := by rw [hsign, hrp_sq]; ring
    have h2 : (-1 : ℝ) ^ (N n - (j + 1)) * (μ / σ) ^ (1 / 2 : ℝ) * a2 *
        ((-1 : ℝ) ^ (N n - j) * (μ / σ) ^ (1 / 2 : ℝ) * b2) =
        -(μ / σ) * (a2 * b2) := by
      calc _ = ((-1 : ℝ) ^ (N n - j) * (-1 : ℝ) ^ (N n - (j + 1))) *
            ((μ / σ) ^ (1 / 2 : ℝ) * (μ / σ) ^ (1 / 2 : ℝ)) * (a2 * b2) := by ring
        _ = -(μ / σ) * (a2 * b2) := by rw [hsign, hrp_sq]; ring
    rw [h1, h2]; ring
  rw [hG_eq]
  have hcube := edgeScale_cube_mul_recCoeff (d := d n) hN1
  have haN : laguerreRecCoeff (d n) (N n) ≠ 0 := (laguerreRecCoeff_pos hN1).ne'
  have hcoeff : laguerreRecCoeff (d n) M / laguerreRecCoeff (d n) (N n) * (1 / 2 : ℝ) * -(μ / σ) =
      σ * (-(laguerreRecCoeff (d n) M / 2)) * (σ / μ) := by
    field_simp [haN, hmu.ne', hsig.ne']
    have hμ2 : μ ^ 2 = laguerreRecCoeff (d n) (N n) * σ ^ 3 := hcube.symm
    rw [hμ2]; ring
  calc laguerreRecCoeff (d n) M / laguerreRecCoeff (d n) (N n) * (1 / 2 : ℝ) *
        (-(μ / σ) * ∫ w in Set.Ioi (0 : ℝ), _)
      = (laguerreRecCoeff (d n) M / laguerreRecCoeff (d n) (N n) * (1 / 2 : ℝ) * -(μ / σ)) *
        ∫ w in Set.Ioi (0 : ℝ), _ := by ring
    _ = (σ * (-(laguerreRecCoeff (d n) M / 2)) * (σ / μ)) * ∫ w in Set.Ioi (0 : ℝ), _ := by
        rw [hcoeff]
    _ = _ := by ring

/-- **standard Lean axioms LUE / complex Wishart soft-edge Fredholm determinant convergence**:
for every fixed
shift `j : ℕ` and `s : ℝ`, the Fredholm determinant of the rescaled Laguerre Christoffel--Darboux
kernel on `(s, ∞)` converges to `tracyWidomGUECdf s`. -/
theorem tendsto_fredholmDet_scaled_laguerreCDKernel {N d : ℕ → ℕ} {γ : ℝ} (hγ0 : 0 < γ) (j : ℕ)
    (hN : Tendsto N atTop atTop)
    (hratio : Tendsto (fun n ↦ (N n : ℝ) / ((N n + d n : ℕ) : ℝ)) atTop (nhds γ)) (s : ℝ) :
    Tendsto (fun n ↦ bbpFredDet (fun u v ↦ edgeScale (N n) (d n) *
        laguerreCDKernel (d n) (N n - j)
          (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * u)
          (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * v)) s)
      atTop (nhds (tracyWidomGUECdf s)) := by
  have hgue : tracyWidomGUECdf s = bbpFredDet (fun u v ↦ (airyKernel (u : ℂ) (v : ℂ)).re) s := by
    rw [tracyWidomGUECdf_def, bbpFredDet_def]
    congr 1; ext k; congr 1
    rw [airyFredholmTerm_def, bbp_fhTerm_def]
  rw [hgue]
  obtain ⟨C, hC, N₀, hN₀⟩ :=
    uniform_exp_bound_scaled_laguerreCDKernel hγ0 j hN hratio s zero_lt_one
  refine tendsto_fredholmDet_of_row_exp_bound (c := 1) (A := C * Real.exp (-s)) zero_lt_one
    (by positivity) ?_ ?_ ?_
  · intro n
    have hmeas : Measurable (fun p : ℝ × ℝ ↦ edgeScale (N n) (d n) *
        laguerreCDKernel (d n) (N n - j)
          (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * p.1)
          (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * p.2)) := by
      simp only [laguerreCDKernel_def, laguerrePhi_def, laguerrePoly_def]; fun_prop
    exact hmeas
  · filter_upwards [eventually_ge_atTop N₀] with n hn u hu v hv
    have hb := hN₀ n hn u (le_of_lt hu) v (le_of_lt hv)
    calc _ ≤ C * Real.exp (-1 * (u + v)) := hb
      _ ≤ C * Real.exp (-1 * (u + s)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [show s < v from hv])) hC.le
      _ = C * Real.exp (-s) * Real.exp (-1 * u) := by
          rw [show (-1 : ℝ) * (u + s) = -s + -1 * u by ring, Real.exp_add]; ring
  · intro u _ v _
    exact tendsto_scaled_laguerreCDKernel hγ0 j hN hratio u v

end ProbabilityTheory

