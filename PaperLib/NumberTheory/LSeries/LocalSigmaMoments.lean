/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.LSeries.TruncatedPerronHadamard

import PaperLib.NumberTheory.LSeries.RawPolyAsymptotic
import PaperLib.NumberTheory.LSeries.SelbergZeroDensity
import all PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv

/-!
# Zero-Density Moment Bounds for Selberg's Local Zero-Free Abscissa

This module combines Selberg's unconditional dyadic zero-density theorem
(`exists_selberg_zero_density`) with the local zero-free abscissa characterization
(`selbergLocalSigma_eq_or_exists_zero`) from `TruncatedPerronHadamard` to prove that for every
integer `m ≥ 1` and real `B ≥ 0`, when `η > 0` is sufficiently small relative to `1` and `B`,
$$\int_U^{2U} \bigl(\sigma_1(U, U^\eta, t) - \tfrac{1}{2}\bigr)^m \,
  U^{\eta B (\sigma_1(U, U^\eta, t) - 1/2)}\,dt \le \frac{C\,U}{(\log U)^m}$$
uniformly for all `U ≥ 100`.

## Main results

- `PaperLib.LSeries.exists_selbergLocalSigma_moment_le`: dyadic `[U, 2U]` moment bound with
  exponential `U ^ (η * B * u₁)` weight for `selbergLocalSigma U (U ^ η) t - 1 / 2`.

## References

- A. Selberg, *Contributions to the theory of the Riemann zeta-function*, Arch. Math. Naturv. B
  **48** (1946), no. 5, 89–155, §§6–7 (Lemma 17).
- E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., Oxford University Press,
  1986, §14.23.
-/

public section

open Complex Filter Finset MeasureTheory Metric Real Set Topology
open scoped Interval

namespace PaperLib.LSeries

/-! ### 1. Indicator Integrability and Volume Bounds -/

private lemma ite_abs_sub_le_eq_indicator (c L V : ℝ) :
    (fun t : ℝ ↦ if |t - c| ≤ L then V else 0) =
      (Set.Icc (c - L) (c + L)).indicator (fun _ ↦ V) := by
  ext t
  rw [Set.indicator_apply]
  by_cases h : |t - c| ≤ L
  · have hmem : t ∈ Set.Icc (c - L) (c + L) := by
      have habs := abs_sub_le_iff.mp h
      exact ⟨by linarith [habs.2], by linarith [habs.1]⟩
    simp only [h, ↓reduceIte, hmem]
  · have hnmem : t ∉ Set.Icc (c - L) (c + L) := fun ⟨hlo, hhi⟩ ↦
      h (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
    simp only [h, ↓reduceIte, hnmem]

private lemma intervalIntegrable_abs_sub_le_ite {a b c L V : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ if |t - c| ≤ L then V else 0) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, ite_abs_sub_le_eq_indicator]
  exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Icc

private lemma integral_abs_sub_le_ite_le {a b c L V : ℝ} (hab : a ≤ b) (hL : 0 ≤ L)
    (hV : 0 ≤ V) :
    (∫ t in a..b, (if |t - c| ≤ L then V else 0)) ≤ 2 * L * V := by
  rw [intervalIntegral.integral_of_le hab, ite_abs_sub_le_eq_indicator,
    MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.setIntegral_const, smul_eq_mul]
  have hvol_le : (volume.restrict (Set.Ioc a b)).real (Set.Icc (c - L) (c + L)) ≤ 2 * L := by
    rw [Measure.real_def, Measure.restrict_apply measurableSet_Icc]
    have hm := measure_mono (μ := volume) (Set.inter_subset_left (s := Set.Icc (c - L) (c + L))
      (t := Set.Ioc a b))
    rw [Real.volume_Icc, show (c + L) - (c - L) = 2 * L by ring] at hm
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  exact mul_le_mul_of_nonneg_right hvol_le hV

/-! ### 2. Zero-Shell Counting and Geometric-Polynomial Summation Helpers -/

private lemma zero_shell_order_sum_le {C_zd c_raw c₀ U : ℝ} (hC_zd : 0 < C_zd)
    (hc₀_pos : 0 < c₀) (hc₀_le1 : c₀ ≤ 1) (hc₀_le_raw : c₀ ≤ c_raw)
    (hzd : ∀ T : ℝ, 10 ≤ T → ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 1,
      ((RiemannZeta.zetaZeroCount σ (2 * T) - RiemannZeta.zetaZeroCount σ T : ℕ) : ℝ) ≤
        C_zd * T ^ (1 - c_raw * (σ - 1 / 2)) * Real.log T)
    (hU : 100 ≤ U) (j : ℕ) :
    ∑ ρ ∈ ((RiemannZeta.zetaZerosInBox (1 / 2) (4 * U)).filter
        (fun ρ : ℂ ↦ U / 2 ≤ ρ.im)).filter
        (fun ρ : ℂ ↦ ⌊(ρ.re - 1 / 2) * Real.log U⌋₊ = j),
      (RiemannZeta.zetaZeroOrder ρ : ℝ) ≤
      16 * C_zd * U * Real.log U * Real.exp (-c₀ * (j : ℝ)) := by
  have hU_pos : 0 < U := by linarith
  have hexp1 : Real.exp 1 ≤ 100 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  have hlogU_pos : 0 < Real.log U :=
    lt_of_lt_of_le zero_lt_one
      ((Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) (hexp1.trans hU)))
  set Z_act := (RiemannZeta.zetaZerosInBox (1 / 2) (4 * U)).filter (fun ρ : ℂ ↦ U / 2 ≤ ρ.im)
  set S_j := Z_act.filter (fun ρ : ℂ ↦ ⌊(ρ.re - 1 / 2) * Real.log U⌋₊ = j)
  by_cases hne : S_j.Nonempty
  · obtain ⟨ρ₀, hρ₀⟩ := hne
    obtain ⟨hρ₀_act, hj_eq⟩ := Finset.mem_filter.mp hρ₀
    have hρ₀_box := (Finset.mem_filter.mp hρ₀_act).1
    have hρ₀_re_lo := (RiemannZeta.mem_zetaZerosInBox.mp hρ₀_box).2.1
    have hρ₀_lt1 := (RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox (by norm_num) hρ₀_box).2
    have hj_lt : (j : ℝ) / Real.log U < 1 / 2 := by
      rw [div_lt_iff₀ hlogU_pos, ← hj_eq]
      exact (Nat.floor_le (mul_nonneg (by linarith) hlogU_pos.le)).trans_lt
        ((mul_lt_mul_of_pos_right (by linarith : ρ₀.re - 1 / 2 < 1 / 2) hlogU_pos).trans_eq
          (by ring))
    set σ_j : ℝ := 1 / 2 + (j : ℝ) / Real.log U
    have hσ_mem : σ_j ∈ Set.Icc (1 / 2 : ℝ) 1 :=
      ⟨by dsimp [σ_j]; linarith [div_nonneg (Nat.cast_nonneg j) hlogU_pos.le],
        by dsimp [σ_j]; linarith⟩
    let D_box : ℝ → Finset ℂ := fun H ↦
      RiemannZeta.zetaZerosInBox σ_j (2 * H) \ RiemannZeta.zetaZerosInBox σ_j H
    have hbox_le : ∀ H : ℝ, 10 ≤ H → H ≤ 2 * U →
        ∑ ρ ∈ D_box H, (RiemannZeta.zetaZeroOrder ρ : ℝ) ≤
          4 * C_zd * U * Real.log U * Real.exp (-c₀ * (j : ℝ)) := by
      intro H hH10 hH_hi
      have hsub_H : RiemannZeta.zetaZerosInBox σ_j H ⊆
          RiemannZeta.zetaZerosInBox σ_j (2 * H) := fun z hz ↦ by
        obtain ⟨h1, h2, h3, h4⟩ := RiemannZeta.mem_zetaZerosInBox.mp hz
        exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨h1, h2, h3, h4.trans (by linarith)⟩
      have hsdiff := Finset.sum_sdiff (f := RiemannZeta.zetaZeroOrder) hsub_H
      have hsdiff' : (∑ ρ ∈ D_box H, RiemannZeta.zetaZeroOrder ρ) +
          RiemannZeta.zetaZeroCount σ_j H = RiemannZeta.zetaZeroCount σ_j (2 * H) := hsdiff
      have hnat_eq : ∑ ρ ∈ D_box H, RiemannZeta.zetaZeroOrder ρ =
          RiemannZeta.zetaZeroCount σ_j (2 * H) - RiemannZeta.zetaZeroCount σ_j H :=
        Nat.eq_sub_of_add_eq hsdiff'
      have hzd_H := hzd H hH10 σ_j hσ_mem
      have hexp_mon : 1 - c_raw * (σ_j - 1 / 2) ≤ 1 - c₀ * ((j : ℝ) / Real.log U) := by
        have hd_eq : σ_j - 1 / 2 = (j : ℝ) / Real.log U := by dsimp [σ_j]; ring
        rw [hd_eq]
        exact sub_le_sub_left (mul_le_mul_of_nonneg_right hc₀_le_raw (by positivity)) 1
      have hexp_nn : 0 ≤ 1 - c₀ * ((j : ℝ) / Real.log U) := by
        have hmul_le : c₀ * ((j : ℝ) / Real.log U) ≤ 1 * (1 / 2) :=
          mul_le_mul hc₀_le1 hj_lt.le (by positivity) zero_le_one
        linarith
      have hH_pow : H ^ (1 - c_raw * (σ_j - 1 / 2)) ≤ 2 * U * Real.exp (-c₀ * (j : ℝ)) := by
        calc H ^ (1 - c_raw * (σ_j - 1 / 2))
            ≤ H ^ (1 - c₀ * ((j : ℝ) / Real.log U)) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_mon
          _ ≤ (2 * U) ^ (1 - c₀ * ((j : ℝ) / Real.log U)) :=
              Real.rpow_le_rpow (by linarith) hH_hi hexp_nn
          _ = (2 : ℝ) ^ (1 - c₀ * ((j : ℝ) / Real.log U)) *
                U ^ (1 - c₀ * ((j : ℝ) / Real.log U)) :=
              Real.mul_rpow zero_le_two hU_pos.le
          _ ≤ 2 * (U * U ^ (-(c₀ * ((j : ℝ) / Real.log U)))) := by
              have h2_le : (2 : ℝ) ^ (1 - c₀ * ((j : ℝ) / Real.log U)) ≤ 2 :=
                (Real.rpow_le_rpow_of_exponent_le one_le_two
                  (by linarith [show 0 ≤ c₀ * ((j : ℝ) / Real.log U) by positivity])).trans_eq
                  (Real.rpow_one 2)
              have hU_sp : U ^ (1 - c₀ * ((j : ℝ) / Real.log U)) =
                  U * U ^ (-(c₀ * ((j : ℝ) / Real.log U))) := by
                rw [sub_eq_add_neg, Real.rpow_add hU_pos, Real.rpow_one]
              rw [← hU_sp]
              exact mul_le_mul_of_nonneg_right h2_le (by positivity)
          _ = 2 * U * Real.exp (-c₀ * (j : ℝ)) := by
              have hexp_arg : Real.log U * -(c₀ * ((j : ℝ) / Real.log U)) = -c₀ * (j : ℝ) := by
                calc Real.log U * -(c₀ * ((j : ℝ) / Real.log U))
                    = -c₀ * ((j : ℝ) / Real.log U * Real.log U) := by ring
                  _ = -c₀ * (j : ℝ) := by rw [div_mul_cancel₀ _ hlogU_pos.ne']
              rw [Real.rpow_def_of_pos hU_pos, hexp_arg]
              ring
      have hlogH : Real.log H ≤ 2 * Real.log U := by
        have h2U_sq : H ≤ U ^ 2 := hH_hi.trans (by nlinarith [hU])
        exact (Real.log_le_log (by linarith) h2U_sq).trans_eq
          (by rw [Real.log_pow]; push_cast; ring)
      rw [← Nat.cast_sum, hnat_eq]
      calc ((RiemannZeta.zetaZeroCount σ_j (2 * H) -
            RiemannZeta.zetaZeroCount σ_j H : ℕ) : ℝ)
          ≤ C_zd * H ^ (1 - c_raw * (σ_j - 1 / 2)) * Real.log H := hzd_H
        _ ≤ C_zd * (2 * U * Real.exp (-c₀ * (j : ℝ))) * (2 * Real.log U) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hH_pow hC_zd.le) hlogH
              (Real.log_nonneg (by linarith)) (by positivity)
        _ = 4 * C_zd * U * Real.log U * Real.exp (-c₀ * (j : ℝ)) := by ring
    have hcov4 : S_j ⊆ D_box (U / 4) ∪ (D_box (U / 2) ∪ (D_box U ∪ D_box (2 * U))) := by
      intro ρ hρ
      obtain ⟨hact, hfl⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hbox, him_lo⟩ := Finset.mem_filter.mp hact
      obtain ⟨hζ, hre_half, hre_1, him_4U⟩ := RiemannZeta.mem_zetaZerosInBox.mp hbox
      have hre_σ : σ_j ≤ ρ.re := by
        dsimp [σ_j]
        have : (j : ℝ) ≤ (ρ.re - 1 / 2) * Real.log U :=
          hfl ▸ Nat.floor_le (mul_nonneg (by linarith) hlogU_pos.le)
        have := (div_le_iff₀ hlogU_pos).mpr this
        linarith
      have him_gt_q : U / 4 < |ρ.im| := by
        rw [abs_of_pos (by linarith)]; linarith
      have hmem_sdiff : ∀ H : ℝ, H < |ρ.im| → |ρ.im| ≤ 2 * H → ρ ∈ D_box H :=
        fun H hgt hle ↦ Finset.mem_sdiff.mpr
          ⟨RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hre_σ, hre_1, hle⟩,
            fun hm ↦ not_le_of_gt hgt (RiemannZeta.mem_zetaZerosInBox.mp hm).2.2.2⟩
      simp only [Finset.mem_union]
      by_cases h1 : |ρ.im| ≤ U / 2
      · exact Or.inl (hmem_sdiff (U / 4) him_gt_q (by linarith))
      · push Not at h1
        by_cases h2 : |ρ.im| ≤ U
        · exact Or.inr (Or.inl (hmem_sdiff (U / 2) h1 (by linarith)))
        · push Not at h2
          by_cases h3 : |ρ.im| ≤ 2 * U
          · exact Or.inr (Or.inr (Or.inl (hmem_sdiff U h2 h3)))
          · push Not at h3
            exact Or.inr (Or.inr (Or.inr (hmem_sdiff (2 * U) h3 (by linarith))))
    have hsum_union : ∀ A B : Finset ℂ,
        (∑ ρ ∈ A ∪ B, (RiemannZeta.zetaZeroOrder ρ : ℝ)) ≤
          (∑ ρ ∈ A, (RiemannZeta.zetaZeroOrder ρ : ℝ)) +
            ∑ ρ ∈ B, (RiemannZeta.zetaZeroOrder ρ : ℝ) := fun A B ↦ by
      rw [← Finset.sum_union_inter]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    have hb1 := hbox_le (U / 4) (by linarith) (by linarith)
    have hb2 := hbox_le (U / 2) (by linarith) (by linarith)
    have hb3 := hbox_le U (by linarith) (by linarith)
    have hb4 := hbox_le (2 * U) (by linarith) le_rfl
    calc ∑ ρ ∈ S_j, (RiemannZeta.zetaZeroOrder ρ : ℝ)
        ≤ ∑ ρ ∈ D_box (U / 4) ∪ (D_box (U / 2) ∪ (D_box U ∪ D_box (2 * U))),
            (RiemannZeta.zetaZeroOrder ρ : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov4 fun _ _ _ ↦ Nat.cast_nonneg _
      _ ≤ (∑ ρ ∈ D_box (U / 4), (RiemannZeta.zetaZeroOrder ρ : ℝ)) +
            ((∑ ρ ∈ D_box (U / 2), (RiemannZeta.zetaZeroOrder ρ : ℝ)) +
              ((∑ ρ ∈ D_box U, (RiemannZeta.zetaZeroOrder ρ : ℝ)) +
                ∑ ρ ∈ D_box (2 * U), (RiemannZeta.zetaZeroOrder ρ : ℝ))) :=
          (hsum_union _ _).trans (add_le_add le_rfl
            ((hsum_union _ _).trans (add_le_add le_rfl (hsum_union _ _))))
      _ ≤ 16 * C_zd * U * Real.log U * Real.exp (-c₀ * (j : ℝ)) := by
          linarith [hb1, hb2, hb3, hb4]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    positivity

private lemma geom_poly_shell_sum_le {c₀ : ℝ} (hc₀_pos : 0 < c₀) (m K_top : ℕ) :
    ∑ j ∈ Finset.Icc 0 K_top, ((j : ℝ) + 1) ^ m * Real.exp (-(c₀ / 2) * (j : ℝ)) ≤
      ((m.factorial : ℝ) / (c₀ / 4) ^ m) * Real.exp (c₀ / 4) *
        (1 / (1 - Real.exp (-(c₀ / 4)))) := by
  set r_exp : ℝ := Real.exp (-(c₀ / 4))
  have hr_nn : 0 ≤ r_exp := by dsimp [r_exp]; positivity
  have hr_lt1 : r_exp < 1 := by
    dsimp [r_exp]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have hterm_j : ∀ j : ℕ,
      ((j : ℝ) + 1) ^ m * Real.exp (-(c₀ / 2) * (j : ℝ)) ≤
        ((m.factorial : ℝ) / (c₀ / 4) ^ m) * Real.exp (c₀ / 4) * r_exp ^ j := fun j ↦ by
    have hfac := Real.pow_div_factorial_le_exp ((c₀ / 4) * ((j : ℝ) + 1)) (by positivity) m
    rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr m.factorial_pos)] at hfac
    have hpow_le : ((j : ℝ) + 1) ^ m ≤
        ((m.factorial : ℝ) / (c₀ / 4) ^ m) * Real.exp ((c₀ / 4) * ((j : ℝ) + 1)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    calc ((j : ℝ) + 1) ^ m * Real.exp (-(c₀ / 2) * (j : ℝ))
        ≤ (((m.factorial : ℝ) / (c₀ / 4) ^ m) * Real.exp ((c₀ / 4) * ((j : ℝ) + 1))) *
            Real.exp (-(c₀ / 2) * (j : ℝ)) :=
          mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = ((m.factorial : ℝ) / (c₀ / 4) ^ m) *
            (Real.exp ((c₀ / 4) * ((j : ℝ) + 1) + -(c₀ / 2) * (j : ℝ))) := by
          rw [mul_assoc, ← Real.exp_add]
      _ = ((m.factorial : ℝ) / (c₀ / 4) ^ m) * Real.exp (c₀ / 4) * r_exp ^ j := by
          dsimp [r_exp]
          rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
          congr 2; ring
  have hIcc_range : Finset.Icc 0 K_top = Finset.range (K_top + 1) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  rw [hIcc_range]
  calc ∑ j ∈ Finset.range (K_top + 1),
          ((j : ℝ) + 1) ^ m * Real.exp (-(c₀ / 2) * (j : ℝ))
      ≤ ∑ j ∈ Finset.range (K_top + 1),
          ((m.factorial : ℝ) / (c₀ / 4) ^ m) * Real.exp (c₀ / 4) * r_exp ^ j :=
        Finset.sum_le_sum fun j _ ↦ hterm_j j
    _ = ((m.factorial : ℝ) / (c₀ / 4) ^ m) * Real.exp (c₀ / 4) *
          ∑ j ∈ Finset.range (K_top + 1), r_exp ^ j := (Finset.mul_sum _ _ _).symm
    _ ≤ ((m.factorial : ℝ) / (c₀ / 4) ^ m) * Real.exp (c₀ / 4) * (1 / (1 - r_exp)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [geom_sum_eq hr_lt1.ne (K_top + 1)]
        have hr_pow_nn : 0 ≤ r_exp ^ (K_top + 1) := pow_nonneg hr_nn _
        have h1mr : 0 < 1 - r_exp := by linarith
        have heq : (r_exp ^ (K_top + 1) - 1) / (r_exp - 1) =
            (1 - r_exp ^ (K_top + 1)) / (1 - r_exp) := by
          rw [show r_exp ^ (K_top + 1) - 1 = -(1 - r_exp ^ (K_top + 1)) by ring,
            show r_exp - 1 = -(1 - r_exp) by ring, neg_div_neg_eq]
        rw [heq]
        exact div_le_div_of_nonneg_right (by linarith) h1mr.le

/-! ### 3. Zero-Density Moment Bound for `selbergLocalSigma` -/

/-- **Zero-density moment bound for `selbergLocalSigma`**: for every `m ≥ 1` and `B ≥ 0`, there
exists `η₀ > 0` such that for every `0 < η ≤ η₀`, there exists `C > 0` satisfying
`∫ t in U..(2 * U), (selbergLocalSigma U (U ^ η) t - 1 / 2) ^ m *
  (U ^ η) ^ (B * (selbergLocalSigma U (U ^ η) t - 1 / 2)) ≤ C * U / (Real.log U) ^ m`
for all `100 ≤ U`. -/
theorem exists_selbergLocalSigma_moment_le {m : ℕ} (_hm : 1 ≤ m) {B : ℝ} (hB : 0 ≤ B) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ {η : ℝ}, 0 < η → η ≤ η₀ →
      ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 100 ≤ U →
        (∫ t in U..(2 * U),
          (selbergLocalSigma U (U ^ η) t - 1 / 2) ^ m *
            (U ^ η) ^ (B * (selbergLocalSigma U (U ^ η) t - 1 / 2))) ≤
          C * U / (Real.log U) ^ m := by
  obtain ⟨C_zd, c_raw, hC_zd, hc_raw, hzd⟩ := exists_selberg_zero_density
  set c₀ : ℝ := min c_raw 1
  have hc₀_pos : 0 < c₀ := lt_min hc_raw zero_lt_one
  have hc₀_le1 : c₀ ≤ 1 := min_le_right _ _
  have hc₀_le_raw : c₀ ≤ c_raw := min_le_left _ _
  let η₀ : ℝ := min (1 / 12 : ℝ) (c₀ / (2 * (2 * B + 6)))
  have hη₀_pos : 0 < η₀ := lt_min (by norm_num) (by positivity)
  refine ⟨η₀, hη₀_pos, fun {η} hη0 hη_hi ↦ ?_⟩
  have hη_12 : η ≤ 1 / 12 := hη_hi.trans (min_le_left _ _)
  have hη_B : η * (2 * B + 6) ≤ c₀ / 2 := by
    have h := hη_hi.trans (min_le_right _ _)
    have hden_pos : 0 < 2 * (2 * B + 6) := by positivity
    have hm := (le_div_iff₀ hden_pos).mp h
    linarith
  set r_exp : ℝ := Real.exp (-(c₀ / 4))
  have hr_nn : 0 ≤ r_exp := by dsimp [r_exp]; positivity
  have hr_lt1 : r_exp < 1 := by
    dsimp [r_exp]; exact Real.exp_lt_one_iff.mpr (by linarith)
  let C_geom : ℝ := ((m.factorial : ℝ) / (c₀ / 4) ^ m) * Real.exp (c₀ / 4) * (1 / (1 - r_exp))
  have hC_geom_pos : 0 < C_geom := by
    dsimp [C_geom]
    have : 0 < 1 - r_exp := by linarith
    positivity
  let U_thr : ℝ := max 100 (Real.exp (32 / η))
  let M_u : ℝ := max (8 / η) 1
  have hU_thr_ge100 : 100 ≤ U_thr := le_max_left 100 _
  have hM_u_pos : 0 < M_u := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C_big : ℝ := Real.exp (8 * B) * (8 / η) ^ m +
    ((2 : ℝ) ^ (m + 1) / η) * 16 * C_zd * Real.exp (c₀ / 2) * C_geom + 1
  let C_small : ℝ := M_u ^ m * (U_thr ^ η) ^ (B * M_u) * (Real.log U_thr) ^ m + 1
  let C_fin : ℝ := max C_big C_small + 1
  have hC_fin_pos : 0 < C_fin := by
    have : 0 < C_big := by dsimp [C_big]; positivity
    exact lt_of_lt_of_le this ((le_max_left _ _).trans (by dsimp [C_fin]; linarith))
  refine ⟨C_fin, hC_fin_pos, fun U hU ↦ ?_⟩
  have hU_pos : 0 < U := by linarith
  have hlogU_ge1 : 1 ≤ Real.log U := by
    have hexp1 : Real.exp 1 ≤ 100 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    exact (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) (hexp1.trans hU))
  have hlogU_pos : 0 < Real.log U := by linarith
  set x : ℝ := U ^ η
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hU_pos η
  have hx_ge1 : 1 ≤ x := Real.one_le_rpow (by linarith) hη0.le
  let g : ℝ → ℝ := fun t ↦
    (selbergLocalSigma U x t - 1 / 2) ^ m * x ^ (B * (selbergLocalSigma U x t - 1 / 2))
  have hg_meas : Measurable g := by
    dsimp [g]
    have hm1 : Measurable (fun t : ℝ ↦ selbergLocalSigma U x t - 1 / 2) :=
      (measurable_selbergLocalSigma U x).sub measurable_const
    exact (hm1.pow_const m).mul (measurable_const.pow (hm1.const_mul B))
  by_cases hU_big : U_thr ≤ U
  · have hexp_le_U : Real.exp (32 / η) ≤ U := (le_max_right 100 _).trans hU_big
    have hlogx_eq : Real.log x = η * Real.log U := by
      dsimp [x]; rw [Real.log_rpow hU_pos, mul_comm]
    have hlogx_ge32 : 32 ≤ Real.log x := by
      have h1 := Real.log_le_log (Real.exp_pos _) hexp_le_U
      rw [Real.log_exp, div_le_iff₀ hη0] at h1
      linarith [hlogx_eq]
    have hx_exp16 : Real.exp 16 ≤ x := by
      rw [← Real.exp_log hx_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    have hg_bd : ∀ t : ℝ, 0 ≤ g t ∧ g t ≤ x ^ B := fun t ↦ by
      obtain ⟨hlb, hlt, _⟩ := selbergLocalSigma_bounds (T := U) hx_exp16 t
      have hu_pos : 0 < selbergLocalSigma U x t - 1 / 2 :=
        lt_of_lt_of_le (div_pos (by norm_num : (0 : ℝ) < 8) (by linarith : 0 < Real.log x))
          (by linarith [hlb])
      have hu_lt1 : selbergLocalSigma U x t - 1 / 2 < 1 := by linarith
      dsimp [g]
      refine ⟨mul_nonneg (pow_nonneg hu_pos.le m) (Real.rpow_nonneg hx_pos.le _), ?_⟩
      calc (selbergLocalSigma U x t - 1 / 2) ^ m * x ^ (B * (selbergLocalSigma U x t - 1 / 2))
          ≤ 1 * x ^ (B * 1) :=
            mul_le_mul (pow_le_one₀ hu_pos.le hu_lt1.le)
              (Real.rpow_le_rpow_of_exponent_le hx_ge1 (mul_le_mul_of_nonneg_left hu_lt1.le hB))
              (Real.rpow_nonneg hx_pos.le _) zero_le_one
        _ = x ^ B := by rw [one_mul, mul_one]
    have hg_int : IntervalIntegrable g volume U (2 * U) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      exact (integrableOn_const (C := x ^ B) (hs := measure_Ioc_lt_top.ne)).mono'
        hg_meas.aestronglyMeasurable
        (Eventually.of_forall fun t ↦ by rw [Real.norm_of_nonneg (hg_bd t).1]; exact (hg_bd t).2)
    set Z_act := (RiemannZeta.zetaZerosInBox (1 / 2) (4 * U)).filter (fun ρ : ℂ ↦ U / 2 ≤ ρ.im)
    let L_ρ : ℂ → ℝ := fun ρ ↦ x ^ (6 * (ρ.re - 1 / 2)) / Real.log x
    let V_ρ : ℂ → ℝ := fun ρ ↦ (2 * (ρ.re - 1 / 2)) ^ m * x ^ (2 * B * (ρ.re - 1 / 2))
    let h_zero : ℂ → ℝ → ℝ := fun ρ t ↦
      (RiemannZeta.zetaZeroOrder ρ : ℝ) * (if |t - ρ.im| ≤ L_ρ ρ then V_ρ ρ else 0)
    have hLV_nn : ∀ ρ ∈ Z_act, 0 ≤ L_ρ ρ ∧ 0 ≤ V_ρ ρ := fun ρ hρ ↦ by
      have hre_lo := (RiemannZeta.mem_zetaZerosInBox.mp (Finset.mem_filter.mp hρ).1).2.1
      have hd_nn : 0 ≤ ρ.re - 1 / 2 := by linarith
      exact ⟨by dsimp [L_ρ]; positivity, by dsimp [V_ρ]; positivity⟩
    have hpt_cov : ∀ t ∈ Set.Icc U (2 * U),
        g t ≤ Real.exp (8 * B) * (8 / η) ^ m / (Real.log U) ^ m +
          ∑ ρ ∈ Z_act, h_zero ρ t := by
      intro t ⟨ht_lo, ht_hi⟩
      have hsum_nn : 0 ≤ ∑ ρ ∈ Z_act, h_zero ρ t :=
        Finset.sum_nonneg fun ρ hρ ↦ by
          dsimp [h_zero]
          split_ifs
          · exact mul_nonneg (Nat.cast_nonneg _) (hLV_nn ρ hρ).2
          · rw [mul_zero]
      rcases selbergLocalSigma_eq_or_exists_zero U x t with hbase | ⟨ρ, hρ_box, hdist, hsig⟩
      · have hu_eq : selbergLocalSigma U x t - 1 / 2 = 8 / Real.log x := by linarith
        have hx_pow : x ^ (B * (8 / Real.log x)) = Real.exp (8 * B) := by
          rw [Real.rpow_def_of_pos hx_pos,
            show Real.log x * (B * (8 / Real.log x)) = 8 * B * (Real.log x / Real.log x) by ring,
            div_self (by linarith : (0 : ℝ) < Real.log x).ne', mul_one]
        have hu_pow : (8 / Real.log x) ^ m = (8 / η) ^ m / (Real.log U) ^ m := by
          rw [hlogx_eq, div_mul_eq_div_div, div_pow]
        have hg_eq : g t = Real.exp (8 * B) * (8 / η) ^ m / (Real.log U) ^ m := by
          dsimp [g]; rw [hu_eq, hx_pow, hu_pow]; ring
        linarith
      · have hbase_nn : 0 ≤ Real.exp (8 * B) * (8 / η) ^ m / (Real.log U) ^ m := by positivity
        obtain ⟨hζ, hre_lo, hre_hi, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ_box
        have hlt1 := (RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox (by norm_num) hρ_box).2
        have hL_le : L_ρ ρ ≤ U / 2 := by
          dsimp [L_ρ]
          have hx6 : x ^ (6 * (ρ.re - 1 / 2)) ≤ U ^ (1 / 4 : ℝ) := by
            dsimp [x]
            rw [← Real.rpow_mul hU_pos.le]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith [hη_12, hlt1])
          have hU4 : U ^ (1 / 4 : ℝ) ≤ U / 2 := by
            have h1 : U ^ (1 / 4 : ℝ) ≤ U ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            have h2 : U ^ (1 / 2 : ℝ) ≤ U / 2 := by
              rw [← Real.sqrt_eq_rpow]
              exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
            exact h1.trans h2
          calc x ^ (6 * (ρ.re - 1 / 2)) / Real.log x
              ≤ x ^ (6 * (ρ.re - 1 / 2)) / 1 :=
                div_le_div_of_nonneg_left (by positivity) zero_lt_one (by linarith)
            _ ≤ U / 2 := by rw [div_one]; exact hx6.trans hU4
        have him_bounds : U / 2 ≤ ρ.im ∧ |ρ.im| ≤ 4 * U := by
          have habs := abs_sub_le_iff.mp (hdist.trans hL_le)
          have him_lo : U / 2 ≤ ρ.im := by linarith
          have him_hi : ρ.im ≤ 4 * U := by linarith
          exact ⟨him_lo, by rw [abs_of_pos (by linarith : 0 < ρ.im)]; exact him_hi⟩
        have hρ_mem : ρ ∈ Z_act := Finset.mem_filter.mpr
          ⟨RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hre_lo, hre_hi, him_bounds.2⟩, him_bounds.1⟩
        have hord_ge1 : (1 : ℝ) ≤ (RiemannZeta.zetaZeroOrder ρ : ℝ) := by
          have hne1 : ρ ≠ 1 := fun h ↦ by rw [h, one_im] at him_bounds; linarith
          exact_mod_cast RiemannZeta.zetaZeroOrder_pos_of_eq_zero hζ hne1
        have hg_val : g t = V_ρ ρ := by
          have hu_eq : selbergLocalSigma U x t - 1 / 2 = 2 * (ρ.re - 1 / 2) := by linarith
          dsimp [g, V_ρ]
          rw [hu_eq, show B * (2 * (ρ.re - 1 / 2)) = 2 * B * (ρ.re - 1 / 2) by ring]
        have hsingle : g t ≤ h_zero ρ t := by
          dsimp [h_zero]
          simp only [show |t - ρ.im| ≤ L_ρ ρ from hdist, ↓reduceIte, hg_val]
          exact le_mul_of_one_le_left (hLV_nn ρ hρ_mem).2 hord_ge1
        have hle_sum : h_zero ρ t ≤ ∑ z ∈ Z_act, h_zero z t :=
          Finset.single_le_sum (f := fun z ↦ h_zero z t) (fun z hz ↦ by
            dsimp [h_zero]; split_ifs
            · exact mul_nonneg (Nat.cast_nonneg _) (hLV_nn z hz).2
            · rw [mul_zero]) hρ_mem
        linarith
    have hh_int : ∀ ρ ∈ Z_act, IntervalIntegrable (h_zero ρ) volume U (2 * U) := fun ρ _ ↦
      (intervalIntegrable_abs_sub_le_ite (by linarith : U ≤ 2 * U)).const_mul _
    have hdom_int : (∫ t in U..(2 * U), g t) ≤
        Real.exp (8 * B) * (8 / η) ^ m * U / (Real.log U) ^ m +
          ∑ ρ ∈ Z_act, (RiemannZeta.zetaZeroOrder ρ : ℝ) * (2 * L_ρ ρ * V_ρ ρ) := by
      have hsum_fn : (fun t : ℝ ↦ ∑ ρ ∈ Z_act, h_zero ρ t) = ∑ ρ ∈ Z_act, h_zero ρ := by
        ext t; rw [Finset.sum_apply]
      have hsum_int : IntervalIntegrable (fun t : ℝ ↦ ∑ ρ ∈ Z_act, h_zero ρ t)
          volume U (2 * U) :=
        hsum_fn ▸ IntervalIntegrable.sum Z_act hh_int
      have hrhs_int : IntervalIntegrable
          (fun t : ℝ ↦ Real.exp (8 * B) * (8 / η) ^ m / (Real.log U) ^ m +
            ∑ ρ ∈ Z_act, h_zero ρ t) volume U (2 * U) :=
        intervalIntegrable_const.add hsum_int
      have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : U ≤ 2 * U)
        hg_int hrhs_int fun t ht ↦ hpt_cov t ht
      rw [intervalIntegral.integral_add intervalIntegrable_const hsum_int,
        intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_finsetSum hh_int] at hm
      refine hm.trans (add_le_add (le_of_eq (by ring)) (Finset.sum_le_sum fun ρ hρ ↦ ?_))
      dsimp only [h_zero]
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (integral_abs_sub_le_ite_le (by linarith) (hLV_nn ρ hρ).1 (hLV_nn ρ hρ).2)
        (Nat.cast_nonneg _)
    set K_top : ℕ := ⌊Real.log U⌋₊
    have hmaps : ∀ ρ ∈ Z_act, ⌊(ρ.re - 1 / 2) * Real.log U⌋₊ ∈ Finset.Icc 0 K_top :=
      fun ρ hρ ↦ by
        have hbox := (Finset.mem_filter.mp hρ).1
        have hlt1 := (RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox (by norm_num) hbox).2
        refine Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.floor_mono ?_⟩
        nlinarith [hlogU_pos]
    have hshell_cnt : ∀ j : ℕ,
        ∑ ρ ∈ Z_act.filter (fun ρ : ℂ ↦ ⌊(ρ.re - 1 / 2) * Real.log U⌋₊ = j),
          (RiemannZeta.zetaZeroOrder ρ : ℝ) ≤
          16 * C_zd * U * Real.log U * Real.exp (-c₀ * (j : ℝ)) :=
      zero_shell_order_sum_le hC_zd hc₀_pos hc₀_le1 hc₀_le_raw hzd hU
    have hweight_shell : ∀ (j : ℕ) (ρ : ℂ),
        ρ ∈ Z_act.filter (fun ρ : ℂ ↦ ⌊(ρ.re - 1 / 2) * Real.log U⌋₊ = j) →
        2 * L_ρ ρ * V_ρ ρ ≤
          ((2 : ℝ) ^ (m + 1) / (η * Real.log U)) *
            (((j : ℝ) + 1) ^ m / (Real.log U) ^ m) *
            Real.exp (c₀ / 2) * Real.exp ((c₀ / 2) * (j : ℝ)) := by
      intro j ρ hρ
      obtain ⟨hact, hfl⟩ := Finset.mem_filter.mp hρ
      have hre_lo := (RiemannZeta.mem_zetaZerosInBox.mp (Finset.mem_filter.mp hact).1).2.1
      set d : ℝ := ρ.re - 1 / 2
      have hd_nn : 0 ≤ d := by dsimp [d]; linarith
      have hd_lt : d ≤ ((j : ℝ) + 1) / Real.log U := by
        rw [le_div_iff₀ hlogU_pos]
        exact (Nat.lt_floor_add_one (d * Real.log U)).le.trans_eq (by rw [hfl])
      have hdm : (2 * d) ^ m ≤ (2 : ℝ) ^ m * (((j : ℝ) + 1) ^ m / (Real.log U) ^ m) := by
        rw [mul_pow, ← div_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd_nn hd_lt m) (by positivity)
      have hx_comb : x ^ (6 * d) * x ^ (2 * B * d) ≤
          Real.exp (c₀ / 2) * Real.exp ((c₀ / 2) * (j : ℝ)) := by
        rw [← Real.rpow_add hx_pos, show 6 * d + 2 * B * d = (2 * B + 6) * d by ring]
        dsimp [x]
        rw [← Real.rpow_mul hU_pos.le, Real.rpow_def_of_pos hU_pos, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 : η * ((2 * B + 6) * d) ≤ (c₀ / 2) * (((j : ℝ) + 1) / Real.log U) := by
          calc η * ((2 * B + 6) * d) = (η * (2 * B + 6)) * d := by ring
            _ ≤ (c₀ / 2) * (((j : ℝ) + 1) / Real.log U) :=
                mul_le_mul hη_B hd_lt hd_nn (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1 hlogU_pos.le
        have h3 : Real.log U * ((c₀ / 2) * (((j : ℝ) + 1) / Real.log U)) =
            c₀ / 2 + (c₀ / 2) * (j : ℝ) := by
          calc Real.log U * ((c₀ / 2) * (((j : ℝ) + 1) / Real.log U))
              = (c₀ / 2) * (((j : ℝ) + 1) / Real.log U * Real.log U) := by ring
            _ = (c₀ / 2) * ((j : ℝ) + 1) := by rw [div_mul_cancel₀ _ hlogU_pos.ne']
            _ = c₀ / 2 + (c₀ / 2) * (j : ℝ) := by ring
        rwa [h3] at h2
      dsimp only [L_ρ, V_ρ]
      change 2 * (x ^ (6 * d) / Real.log x) * ((2 * d) ^ m * x ^ (2 * B * d)) ≤ _
      rw [hlogx_eq]
      calc 2 * (x ^ (6 * d) / (η * Real.log U)) * ((2 * d) ^ m * x ^ (2 * B * d))
          = (2 / (η * Real.log U)) * (2 * d) ^ m * (x ^ (6 * d) * x ^ (2 * B * d)) := by ring
        _ ≤ (2 / (η * Real.log U)) *
              ((2 : ℝ) ^ m * (((j : ℝ) + 1) ^ m / (Real.log U) ^ m)) *
              (Real.exp (c₀ / 2) * Real.exp ((c₀ / 2) * (j : ℝ))) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hdm (by positivity))
              hx_comb (by positivity) (by positivity)
        _ = ((2 : ℝ) ^ (m + 1) / (η * Real.log U)) *
              (((j : ℝ) + 1) ^ m / (Real.log U) ^ m) *
              Real.exp (c₀ / 2) * Real.exp ((c₀ / 2) * (j : ℝ)) := by
            rw [pow_succ]; ring
    have hgeom_sum : ∑ j ∈ Finset.Icc 0 K_top,
        ((j : ℝ) + 1) ^ m * Real.exp (-(c₀ / 2) * (j : ℝ)) ≤ C_geom :=
      geom_poly_shell_sum_le hc₀_pos m K_top
    have hZ_sum_le : ∑ ρ ∈ Z_act, (RiemannZeta.zetaZeroOrder ρ : ℝ) * (2 * L_ρ ρ * V_ρ ρ) ≤
        ((2 : ℝ) ^ (m + 1) / η) * 16 * C_zd * Real.exp (c₀ / 2) * C_geom *
          U / (Real.log U) ^ m := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      calc ∑ j ∈ Finset.Icc 0 K_top,
              ∑ ρ ∈ Z_act.filter (fun ρ ↦ ⌊(ρ.re - 1 / 2) * Real.log U⌋₊ = j),
                (RiemannZeta.zetaZeroOrder ρ : ℝ) * (2 * L_ρ ρ * V_ρ ρ)
          ≤ ∑ j ∈ Finset.Icc 0 K_top,
              (((2 : ℝ) ^ (m + 1) / (η * Real.log U)) *
                (((j : ℝ) + 1) ^ m / (Real.log U) ^ m) *
                Real.exp (c₀ / 2) * Real.exp ((c₀ / 2) * (j : ℝ))) *
              (16 * C_zd * U * Real.log U * Real.exp (-c₀ * (j : ℝ))) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            calc ∑ ρ ∈ Z_act.filter (fun ρ ↦ ⌊(ρ.re - 1 / 2) * Real.log U⌋₊ = j), _
                ≤ ∑ ρ ∈ Z_act.filter (fun ρ ↦ ⌊(ρ.re - 1 / 2) * Real.log U⌋₊ = j),
                    (RiemannZeta.zetaZeroOrder ρ : ℝ) *
                      (((2 : ℝ) ^ (m + 1) / (η * Real.log U)) *
                        (((j : ℝ) + 1) ^ m / (Real.log U) ^ m) *
                        Real.exp (c₀ / 2) * Real.exp ((c₀ / 2) * (j : ℝ))) :=
                  Finset.sum_le_sum fun ρ hρ ↦
                    mul_le_mul_of_nonneg_left (hweight_shell j ρ hρ) (Nat.cast_nonneg _)
              _ = (((2 : ℝ) ^ (m + 1) / (η * Real.log U)) *
                    (((j : ℝ) + 1) ^ m / (Real.log U) ^ m) *
                    Real.exp (c₀ / 2) * Real.exp ((c₀ / 2) * (j : ℝ))) *
                  ∑ ρ ∈ Z_act.filter (fun ρ ↦ ⌊(ρ.re - 1 / 2) * Real.log U⌋₊ = j),
                    (RiemannZeta.zetaZeroOrder ρ : ℝ) := by
                  rw [← Finset.sum_mul, mul_comm]
              _ ≤ _ := mul_le_mul_of_nonneg_left (hshell_cnt j) (by positivity)
        _ = (((2 : ℝ) ^ (m + 1) / η) * 16 * C_zd * Real.exp (c₀ / 2) *
              U / (Real.log U) ^ m) *
            ∑ j ∈ Finset.Icc 0 K_top,
              ((j : ℝ) + 1) ^ m * Real.exp (-(c₀ / 2) * (j : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hexp_c : Real.exp ((c₀ / 2) * (j : ℝ)) * Real.exp (-c₀ * (j : ℝ)) =
                Real.exp (-(c₀ / 2) * (j : ℝ)) := by
              rw [← Real.exp_add]; congr 1; ring
            have hcancel_log : ((2 : ℝ) ^ (m + 1) / (η * Real.log U)) *
                (16 * C_zd * U * Real.log U) =
                ((2 : ℝ) ^ (m + 1) / η) * 16 * C_zd * U := by
              rw [div_mul_eq_div_div]
              calc (2 : ℝ) ^ (m + 1) / η / Real.log U * (16 * C_zd * U * Real.log U)
                  = ((2 : ℝ) ^ (m + 1) / η) * 16 * C_zd * U *
                      (Real.log U / Real.log U) := by ring
                _ = ((2 : ℝ) ^ (m + 1) / η) * 16 * C_zd * U := by
                    rw [div_self hlogU_pos.ne', mul_one]
            calc (((2 : ℝ) ^ (m + 1) / (η * Real.log U)) *
                    (((j : ℝ) + 1) ^ m / (Real.log U) ^ m) *
                    Real.exp (c₀ / 2) * Real.exp ((c₀ / 2) * (j : ℝ))) *
                  (16 * C_zd * U * Real.log U * Real.exp (-c₀ * (j : ℝ)))
                = (((2 : ℝ) ^ (m + 1) / (η * Real.log U)) * (16 * C_zd * U * Real.log U)) *
                    (((j : ℝ) + 1) ^ m / (Real.log U) ^ m) * Real.exp (c₀ / 2) *
                    (Real.exp ((c₀ / 2) * (j : ℝ)) * Real.exp (-c₀ * (j : ℝ))) := by ring
              _ = (((2 : ℝ) ^ (m + 1) / η) * 16 * C_zd * Real.exp (c₀ / 2) *
                    U / (Real.log U) ^ m) *
                  (((j : ℝ) + 1) ^ m * Real.exp (-(c₀ / 2) * (j : ℝ))) := by
                  rw [hcancel_log, hexp_c]; ring
        _ ≤ ((2 : ℝ) ^ (m + 1) / η) * 16 * C_zd * Real.exp (c₀ / 2) * C_geom *
              U / (Real.log U) ^ m := by
            have := mul_le_mul_of_nonneg_left hgeom_sum
              (by positivity : 0 ≤ ((2 : ℝ) ^ (m + 1) / η) * 16 * C_zd *
                Real.exp (c₀ / 2) * U / (Real.log U) ^ m)
            calc _ ≤ (((2 : ℝ) ^ (m + 1) / η) * 16 * C_zd * Real.exp (c₀ / 2) *
                    U / (Real.log U) ^ m) * C_geom := this
              _ = _ := by ring
    calc (∫ t in U..(2 * U), g t)
        ≤ Real.exp (8 * B) * (8 / η) ^ m * U / (Real.log U) ^ m +
            ((2 : ℝ) ^ (m + 1) / η) * 16 * C_zd * Real.exp (c₀ / 2) * C_geom *
              U / (Real.log U) ^ m :=
          hdom_int.trans (add_le_add le_rfl hZ_sum_le)
      _ ≤ C_big * U / (Real.log U) ^ m := by
          dsimp [C_big]
          rw [← add_div]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          linarith
      _ ≤ C_fin * U / (Real.log U) ^ m := by
          refine div_le_div_of_nonneg_right ?_ (pow_nonneg hlogU_pos.le m)
          exact mul_le_mul_of_nonneg_right
            ((le_max_left _ _).trans (by dsimp [C_fin]; linarith)) hU_pos.le
  · push Not at hU_big
    have hx_le : x ≤ U_thr ^ η := Real.rpow_le_rpow hU_pos.le hU_big.le hη0.le
    have hlogx_pos : 0 < Real.log x := by
      dsimp [x]; rw [Real.log_rpow hU_pos]; positivity
    have h8_le : 8 / Real.log x ≤ 8 / η := by
      dsimp [x]; rw [Real.log_rpow hU_pos]
      exact div_le_div_of_nonneg_left (by norm_num) hη0
        ((mul_one η).symm.le.trans (mul_le_mul_of_nonneg_left hlogU_ge1 hη0.le))
    have hu_small_bd : ∀ t : ℝ,
        0 ≤ selbergLocalSigma U x t - 1 / 2 ∧
          selbergLocalSigma U x t - 1 / 2 ≤ M_u := fun t ↦ by
      rcases selbergLocalSigma_eq_or_exists_zero U x t with hbase | ⟨ρ, hρ_box, _, hsig⟩
      · exact ⟨by linarith [div_pos (by norm_num : (0 : ℝ) < 8) hlogx_pos],
          by linarith [h8_le.trans (le_max_left (8 / η) 1)]⟩
      · have hre_lo := (RiemannZeta.mem_zetaZerosInBox.mp hρ_box).2.1
        have hre_lt1 := (RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox (by norm_num) hρ_box).2
        exact ⟨by linarith, by linarith [le_max_right (8 / η) 1]⟩
    have hUthr_pos : 0 < U_thr := lt_of_lt_of_le (by norm_num) hU_thr_ge100
    have hUthr_rpow_nn : 0 ≤ (U_thr ^ η) ^ (B * M_u) :=
      Real.rpow_nonneg (Real.rpow_pos_of_pos hUthr_pos η).le _
    have hg_sm : ∀ t : ℝ, 0 ≤ g t ∧ g t ≤ M_u ^ m * (U_thr ^ η) ^ (B * M_u) := fun t ↦ by
      obtain ⟨h0, hu_M⟩ := hu_small_bd t
      dsimp [g]
      refine ⟨mul_nonneg (pow_nonneg h0 m) (Real.rpow_nonneg hx_pos.le _), ?_⟩
      exact mul_le_mul (pow_le_pow_left₀ h0 hu_M m)
        ((Real.rpow_le_rpow_of_exponent_le hx_ge1
          (mul_le_mul_of_nonneg_left hu_M hB)).trans
          (Real.rpow_le_rpow hx_pos.le hx_le (mul_nonneg hB hM_u_pos.le)))
        (Real.rpow_nonneg hx_pos.le _) (pow_nonneg hM_u_pos.le m)
    have hg_int : IntervalIntegrable g volume U (2 * U) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      exact (integrableOn_const (C := M_u ^ m * (U_thr ^ η) ^ (B * M_u))
        (hs := measure_Ioc_lt_top.ne)).mono' hg_meas.aestronglyMeasurable
        (Eventually.of_forall fun t ↦ by rw [Real.norm_of_nonneg (hg_sm t).1]; exact (hg_sm t).2)
    have hlog_pow_le : (Real.log U) ^ m ≤ (Real.log U_thr) ^ m :=
      pow_le_pow_left₀ hlogU_pos.le (Real.log_le_log hU_pos hU_big.le) m
    have hlog_Uthr_pos : 0 < Real.log U_thr := Real.log_pos (by linarith)
    calc (∫ t in U..(2 * U), g t)
        ≤ ∫ _t in U..(2 * U), M_u ^ m * (U_thr ^ η) ^ (B * M_u) :=
          intervalIntegral.integral_mono_on (μ := volume) (by linarith) hg_int
            intervalIntegrable_const fun t _ ↦ (hg_sm t).2
      _ = (M_u ^ m * (U_thr ^ η) ^ (B * M_u)) * U := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ (C_small / (Real.log U_thr) ^ m) * U := by
          refine mul_le_mul_of_nonneg_right ?_ hU_pos.le
          rw [le_div_iff₀ (pow_pos hlog_Uthr_pos m)]
          dsimp [C_small]; linarith
      _ ≤ (C_small / (Real.log U) ^ m) * U := by
          have hCs_nn : 0 ≤ C_small :=
            add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hM_u_pos.le m) hUthr_rpow_nn)
              (pow_nonneg hlog_Uthr_pos.le m)) zero_le_one
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left hCs_nn (pow_pos hlogU_pos m) hlog_pow_le) hU_pos.le
      _ ≤ C_fin * U / (Real.log U) ^ m := by
          rw [div_mul_eq_mul_div]
          refine div_le_div_of_nonneg_right ?_ (pow_nonneg hlogU_pos.le m)
          exact mul_le_mul_of_nonneg_right
            ((le_max_right _ _).trans (by dsimp [C_fin]; linarith)) hU_pos.le

end PaperLib.LSeries
