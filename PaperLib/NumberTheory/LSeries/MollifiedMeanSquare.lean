/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.LSeries.MollifiedPointwise

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.NumberTheory.CriticalLineMoments.MeanSquareZeta.GaussianWindowSums
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Mollified Mean-Square Estimate on Shifted Dyadic Intervals

This module integrates the master pointwise decomposition `exists_mollified_zeta_sq_pointwise_le`
over any shifted dyadic interval `[T₁, T₂]` with `T₁ ∈ [T - 1, T]` and `T₂ ∈ [2 * T, 2 * T + 1]`
at mollifier length `X = T ^ (1 / 32)` across Selberg's near-critical collar
`16 / Real.log T < δ < (9 / 2) * Real.log (Real.log T) / Real.log T`:

1. **Pointwise hyperbolic tail truncation**:
   truncates the off-diagonal series `mollifiedOffDiagTerm` to the finite set `m ≤ ⌊T ^ (5 / 4)⌋₊`,
   using `exists_re_gaussianCutoff_rpow_le` (`u ^ (-14)` decay) to bound the
   complementary tail uniformly by `O(T ^ (-15 / 16))` on `[T / 2, 3 * T]`.
2. **Single oscillatory integration by parts and frequency reindexing**:
   integrates each finite off-diagonal phase `exp (I * ω * t)` by parts once directly on `[T₁, T₂]`
   and bounds the resulting `|Real.log (k₂ / k₁)|⁻¹` sum via injective reindexing into
   `RiemannZeta.exists_coarse_offDiag_sum_bounds`.

## Main results

- `PaperLib.LSeries.exists_mollified_zeta_mean_square_le`: for `T ≥ exp 200`, `δ` in the Selberg
  collar, `T₁ ∈ [T - 1, T]`, and `T₂ ∈ [2 * T, 2 * T + 1]`,
  `∫ t in T₁..T₂, ‖ζ((1/2 + δ) + it) * M_X((1/2 + δ) + it)‖ ^ 2 ≤ (T₂ - T₁) + C * T * X ^ (-2 * δ)`
  with `X = T ^ (1 / 32)`.

## References

- A. Selberg, *Contributions to the theory of the Riemann zeta-function*, Arch. Math. Naturv. B
  **48** (1946), no. 5, 89–155, §4, Lemma 11.
- E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., Oxford University Press,
  1986, §9.22.
-/

public section

open Asymptotics Complex Filter MeasureTheory Real Set Topology
open scoped ComplexConjugate Interval
open PaperLib.NumberTheory.CriticalLineMoments.MeanSquareZeta

namespace PaperLib.LSeries

/-! ### 1. Collar Parameter Estimates and Cardinality of `selbergPrimeSets` -/

private lemma card_selbergPrimeSets_le {X : ℝ} (hX : 0 ≤ X) :
    ((selbergPrimeSets ⌊X⌋₊).card : ℝ) ≤ X := by
  set Q := selbergPrimeSets ⌊X⌋₊
  have hinj : Set.InjOn (fun A : Finset ℕ ↦ ∏ p ∈ A, p) (Q : Set (Finset ℕ)) :=
    fun A₁ hA₁ A₂ hA₂ hEq ↦
      prod_injOn_prime_finset (mem_selbergPrimeSets_iff.mp hA₁).2.1
        (mem_selbergPrimeSets_iff.mp hA₂).2.1 hEq
  have hsub : Q.image (fun A : Finset ℕ ↦ ∏ p ∈ A, p) ⊆ Finset.Icc 1 ⌊X⌋₊ := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨A, hA, rfl⟩
    obtain ⟨_, hAp, hAprod⟩ := mem_selbergPrimeSets_iff.mp hA
    exact Finset.mem_Icc.mpr ⟨prod_pos_of_forall_prime hAp, hAprod⟩
  have hle_nat : Q.card ≤ ⌊X⌋₊ := by
    calc Q.card = (Q.image (fun A : Finset ℕ ↦ ∏ p ∈ A, p)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 ⌊X⌋₊).card := Finset.card_le_card hsub
      _ = ⌊X⌋₊ := by simp
  exact (Nat.cast_le.mpr hle_nat).trans (Nat.floor_le hX)

private lemma collar_param_bounds {T δ : ℝ} (hT : Real.exp 200 ≤ T)
    (hδ : δ ∈ Set.Ioo (16 / Real.log T) ((9 / 2) * Real.log (Real.log T) / Real.log T)) :
    10000 ≤ T ∧ 200 ≤ Real.log T ∧ 4 ≤ T ^ (1 / 32 : ℝ) ∧ 0 < δ ∧ δ ≤ 9 / 64 ∧
      (T ^ (1 / 32 : ℝ)) ^ (-2 * δ) ≤ 1 / 2 ∧
      T ^ (-(1 / 64 : ℝ)) ≤ (T ^ (1 / 32 : ℝ)) ^ (-2 * δ) := by
  have hT_pos : 0 < T := (Real.exp_pos 200).trans_le hT
  have h101 : (101 : ℝ) ≤ Real.exp 100 := by linarith [Real.add_one_le_exp 100]
  have h10000 : 10000 ≤ T := by
    have hsq : (101 : ℝ) ^ 2 ≤ (Real.exp 100) ^ 2 := pow_le_pow_left₀ (by norm_num) h101 2
    rw [sq (Real.exp 100), ← Real.exp_add, show (100 : ℝ) + 100 = 200 by norm_num] at hsq
    linarith [show (10000 : ℝ) ≤ 101 ^ 2 by norm_num]
  have hT_ge1 : 1 ≤ T := by linarith
  have hlogT : 200 ≤ Real.log T := by simpa using Real.log_le_log (Real.exp_pos 200) hT
  have hlogT_pos : 0 < Real.log T := by linarith
  have hX_ge4 : 4 ≤ T ^ (1 / 32 : ℝ) := by
    have h4 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp 3]
    have h6 : (4 : ℝ) ≤ Real.exp 6 := by
      have hsq : (4 : ℝ) ^ 2 ≤ (Real.exp 3) ^ 2 := pow_le_pow_left₀ (by norm_num) h4 2
      rw [sq (Real.exp 3), ← Real.exp_add, show (3 : ℝ) + 3 = 6 by norm_num] at hsq
      linarith [show (4 : ℝ) ≤ 4 ^ 2 by norm_num]
    rw [Real.rpow_def_of_pos hT_pos]
    exact h6.trans (Real.exp_le_exp.mpr (by linarith))
  have hlog200 : Real.log 200 ≤ 6 := by
    have h54 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by linarith [Real.add_one_le_exp (1 / 4)]
    have hp24 : (5 / 4 : ℝ) ^ 24 ≤ (Real.exp (1 / 4)) ^ 24 :=
      pow_le_pow_left₀ (by norm_num) h54 24
    rw [← Real.exp_nat_mul, show ((24 : ℕ) : ℝ) * (1 / 4) = 6 by norm_num] at hp24
    have h200_le : (200 : ℝ) ≤ Real.exp 6 :=
      (by norm_num : (200 : ℝ) ≤ (5 / 4 : ℝ) ^ 24).trans hp24
    simpa using Real.log_le_log (by norm_num) h200_le
  have hloglog : Real.log (Real.log T) ≤ (1 / 32) * Real.log T := by
    set u : ℝ := Real.log T
    have hu_eq : u = 200 * (u / 200) := by ring
    have h1 : Real.log u = Real.log 200 + Real.log (u / 200) := by
      conv_lhs => rw [hu_eq]
      exact Real.log_mul (by norm_num) (by positivity)
    have h2 := Real.log_le_sub_one_of_pos (show 0 < u / 200 by positivity)
    linarith
  have hδ_pos : 0 < δ := lt_trans (div_pos (by norm_num) hlogT_pos) hδ.1
  have hδ_hi : δ ≤ 9 / 64 := by
    have hub : (9 / 2) * Real.log (Real.log T) / Real.log T ≤ 9 / 64 := by
      rw [div_le_iff₀ hlogT_pos]
      linarith
    exact hδ.2.le.trans hub
  have hX_pow_eq : (T ^ (1 / 32 : ℝ)) ^ (-2 * δ) = T ^ (-(δ / 16)) := by
    rw [← Real.rpow_mul hT_pos.le]; congr 1; ring
  have hXδ_half : (T ^ (1 / 32 : ℝ)) ^ (-2 * δ) ≤ 1 / 2 := by
    rw [hX_pow_eq, Real.rpow_def_of_pos hT_pos]
    have hlt1 : Real.log T * -(δ / 16) ≤ -1 := by
      have hmul := (div_lt_iff₀ hlogT_pos).mp hδ.1
      linarith
    have hexp1 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp 1])
    exact (Real.exp_le_exp.mpr hlt1).trans hexp1
  have hXδ_lb : T ^ (-(1 / 64 : ℝ)) ≤ (T ^ (1 / 32 : ℝ)) ^ (-2 * δ) := by
    rw [hX_pow_eq]
    exact Real.rpow_le_rpow_of_exponent_le hT_ge1 (by linarith)
  exact ⟨h10000, hlogT, hX_ge4, hδ_pos, hδ_hi, hXδ_half, hXδ_lb⟩

/-! ### 2. Hyperbolic Truncation Set and Pointwise Tail Bound -/

private noncomputable def truncPairs (T : ℝ) : Finset (ℕ × ℕ) :=
  (Finset.range ⌊T ^ (5 / 4 : ℝ)⌋₊ ×ˢ Finset.range ⌊T ^ (5 / 4 : ℝ)⌋₊).filter
    fun p ↦ (p.1 + 1) * (p.2 + 1) ≤ ⌊T ^ (5 / 4 : ℝ)⌋₊

private lemma gt_rpow_of_notMem_truncPairs {T : ℝ} (hT : 0 ≤ T) {p : ℕ × ℕ}
    (hp : p ∉ truncPairs T) :
    T ^ (5 / 4 : ℝ) < ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) := by
  have hgt_nat : ⌊T ^ (5 / 4 : ℝ)⌋₊ < (p.1 + 1) * (p.2 + 1) := by
    by_contra hle
    push Not at hle
    have hp1 : p.1 < ⌊T ^ (5 / 4 : ℝ)⌋₊ := by
      have : p.1 + 1 ≤ (p.1 + 1) * (p.2 + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      omega
    have hp2 : p.2 < ⌊T ^ (5 / 4 : ℝ)⌋₊ := by
      have : p.2 + 1 ≤ (p.1 + 1) * (p.2 + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      omega
    exact hp (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp1, Finset.mem_range.mpr hp2⟩, hle⟩)
  have hlt_r : T ^ (5 / 4 : ℝ) < (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) :=
    (Nat.floor_lt (Real.rpow_nonneg hT _)).mp hgt_nat
  exact hlt_r.trans_eq (by push_cast; ring)

private lemma exists_offDiag_tail_le :
    ∃ C_tl : ℝ, 0 < C_tl ∧
      ∀ (T δ t : ℝ), Real.exp 200 ≤ T → 0 < δ → δ ≤ 9 / 64 → T / 2 ≤ t → t ≤ 3 * T →
        (∀ q₁ ∈ selbergPrimeSets ⌊T ^ (1 / 32 : ℝ)⌋₊,
          ∀ q₂ ∈ selbergPrimeSets ⌊T ^ (1 / 32 : ℝ)⌋₊,
            Summable fun p : ℕ × ℕ ↦ ‖mollifiedOffDiagTerm (T ^ (1 / 32 : ℝ)) δ t q₁ q₂ p‖) →
        (∑ q₁ ∈ selbergPrimeSets ⌊T ^ (1 / 32 : ℝ)⌋₊,
          ∑ q₂ ∈ selbergPrimeSets ⌊T ^ (1 / 32 : ℝ)⌋₊,
            (∑' p : ℕ × ℕ, mollifiedOffDiagTerm (T ^ (1 / 32 : ℝ)) δ t q₁ q₂ p).re) ≤
          (∑ q₁ ∈ selbergPrimeSets ⌊T ^ (1 / 32 : ℝ)⌋₊,
            ∑ q₂ ∈ selbergPrimeSets ⌊T ^ (1 / 32 : ℝ)⌋₊,
              ∑ p ∈ truncPairs T,
                (mollifiedOffDiagTerm (T ^ (1 / 32 : ℝ)) δ t q₁ q₂ p).re) +
            C_tl * T ^ (-(15 / 16 : ℝ)) := by
  obtain ⟨C₁₄, hC₁₄, hΦ14⟩ := exists_re_gaussianCutoff_rpow_le 14 (by norm_num)
  have hhas2 : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-2 : ℝ)) (riemannZeta 2).re := by
    simpa using TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (s := 2) one_lt_two
  have hsum_p2 : Summable (fun p : ℕ × ℕ ↦
      ((p.1 : ℝ) + 1) ^ (-2 : ℝ) * ((p.2 : ℝ) + 1) ^ (-2 : ℝ)) :=
    hhas2.summable.mul_of_nonneg hhas2.summable (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  let C_tl : ℝ := 2 * C₁₄ * (3 : ℝ) ^ 14 * ((riemannZeta 2).re ^ 2 + 1) + 1
  refine ⟨C_tl, by positivity, fun T δ t hT hδ0 hδ_hi ht_lo ht_hi hsum_all ↦ ?_⟩
  have hT_pos : 0 < T := (Real.exp_pos 200).trans_le hT
  have hT_100 : 201 ≤ T := by linarith [Real.add_one_le_exp 200]
  have ht_pos : 0 < t := by linarith
  set X : ℝ := T ^ (1 / 32 : ℝ)
  have hX_ge1 : 1 ≤ X := Real.one_le_rpow (by linarith) (by norm_num)
  set Q := selbergPrimeSets ⌊X⌋₊
  have hterm_tl : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q,
      (∑' p : ℕ × ℕ, mollifiedOffDiagTerm X δ t q₁ q₂ p).re ≤
        (∑ p ∈ truncPairs T, (mollifiedOffDiagTerm X δ t q₁ q₂ p).re) +
          (2 * C₁₄ * (3 : ℝ) ^ 14 * ((riemannZeta 2).re ^ 2 + 1)) * T ^ (-1 : ℝ) := by
    intro q₁ hq₁ q₂ hq₂
    let g : ℕ × ℕ → ℂ := mollifiedOffDiagTerm X δ t q₁ q₂
    let g_fin : ℕ × ℕ → ℂ := fun p ↦ if p ∈ truncPairs T then g p else 0
    let g_rem : ℕ × ℕ → ℂ := fun p ↦ if p ∈ truncPairs T then 0 else g p
    have hs_g : Summable g := Summable.of_norm (hsum_all q₁ hq₁ q₂ hq₂)
    have hs_fin : Summable g_fin :=
      summable_of_ne_finset_zero (s := truncPairs T) fun p hp ↦ by simp [g_fin, hp]
    have hs_rem_n : Summable (fun p ↦ ‖g_rem p‖) :=
      (hsum_all q₁ hq₁ q₂ hq₂).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ by
        dsimp only [g_rem]
        split_ifs
        · rw [norm_zero]; exact norm_nonneg _
        · exact le_rfl
    have hs_rem : Summable g_rem := Summable.of_norm hs_rem_n
    have hg_eq : g = fun p ↦ g_fin p + g_rem p := by
      ext p; dsimp only [g_fin, g_rem]; split_ifs <;> simp
    have hfin_eq : (∑' p : ℕ × ℕ, g_fin p) = ∑ p ∈ truncPairs T, g p := by
      rw [tsum_eq_sum (s := truncPairs T) (fun p hp ↦ by simp [g_fin, hp])]
      exact Finset.sum_congr rfl fun p hp ↦ by simp [g_fin, hp]
    have hsplit_re : (∑' p : ℕ × ℕ, g p).re ≤
        (∑ p ∈ truncPairs T, (g p).re) + ∑' p : ℕ × ℕ, ‖g_rem p‖ := by
      conv_lhs =>
        rw [hg_eq, (hs_fin.hasSum.add hs_rem.hasSum).tsum_eq, hfin_eq, Complex.add_re,
          Complex.re_sum]
      have hre_le : (∑' p : ℕ × ℕ, g_rem p).re ≤ ∑' p : ℕ × ℕ, ‖g_rem p‖ :=
        (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_tsum_le_tsum_norm hs_rem_n))
      linarith
    refine hsplit_re.trans (add_le_add le_rfl ?_)
    have hpt_rem : ∀ p : ℕ × ℕ, ‖g_rem p‖ ≤
        (2 * C₁₄ * (3 : ℝ) ^ 14 * T ^ (-1 : ℝ)) *
          (((p.1 : ℝ) + 1) ^ (-2 : ℝ) * ((p.2 : ℝ) + 1) ^ (-2 : ℝ)) := by
      intro p
      dsimp only [g_rem, g]
      split_ifs with hp
      · rw [norm_zero]; positivity
      · by_cases hdiag : (p.1 + 1) * (∏ r ∈ q₁, r) = (p.2 + 1) * (∏ r ∈ q₂, r)
        · rw [mollifiedOffDiagTerm_of_diag_eq X δ t q₁ q₂ hdiag, norm_zero]; positivity
        · rw [mollifiedOffDiagTerm_of_ne X δ t q₁ q₂ hdiag]
          set P₁ : ℝ := ((∏ r ∈ q₁, r : ℕ) : ℝ)
          set P₂ : ℝ := ((∏ r ∈ q₂, r : ℕ) : ℝ)
          set m : ℝ := ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)
          have hm_gt : T ^ (5 / 4 : ℝ) < m := gt_rpow_of_notMem_truncPairs hT_pos.le hp
          have hm_ge1 : 1 ≤ m := by
            dsimp only [m]
            have h1 : (1 : ℝ) ≤ (p.1 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p.1]
            have h2 : (1 : ℝ) ≤ (p.2 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p.2]
            nlinarith
          have hm_pos : 0 < m := by linarith
          have hP₁_1 : 1 ≤ P₁ := by
            dsimp [P₁]
            exact_mod_cast prod_pos_of_forall_prime (mem_selbergPrimeSets_iff.mp hq₁).2.1
          have hP₂_1 : 1 ≤ P₂ := by
            dsimp [P₂]
            exact_mod_cast prod_pos_of_forall_prime (mem_selbergPrimeSets_iff.mp hq₂).2.1
          have hphase : ‖(((((p.2 : ℝ) + 1) * P₂) / (((p.1 : ℝ) + 1) * P₁) : ℝ) : ℂ) ^
              ((t : ℂ) * Complex.I)‖ = 1 := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
              show ((t : ℂ) * Complex.I).re = 0 by simp, Real.rpow_zero]
          have hcoef : |selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ *
              (P₁ * P₂) ^ (-(1 / 2 + δ))| ≤ 1 := by
            have hw1 := abs_selbergMollifierWeight_le_one hX_ge1 hδ0.le q₁
            have hw2 := abs_selbergMollifierWeight_le_one hX_ge1 hδ0.le q₂
            have hP_pos : 0 < (P₁ * P₂) ^ (-(1 / 2 + δ)) := by positivity
            have hP_le : (P₁ * P₂) ^ (-(1 / 2 + δ)) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by linarith)
            have hw12 : |selbergMollifierWeight X δ q₁| * |selbergMollifierWeight X δ q₂| ≤ 1 := by
              nlinarith [abs_nonneg (selbergMollifierWeight X δ q₁),
                abs_nonneg (selbergMollifierWeight X δ q₂)]
            rw [abs_mul, abs_mul, abs_of_pos hP_pos]
            nlinarith
          have hwt_bd : ∀ sgn : ℝ, |sgn| = 1 →
              0 ≤ cutoffTimeWeight (2 * Real.pi * m * Real.exp (sgn * (2 * δ))) t ∧
              cutoffTimeWeight (2 * Real.pi * m * Real.exp (sgn * (2 * δ))) t ≤
                C₁₄ * (3 : ℝ) ^ 14 * T ^ (14 : ℝ) * m ^ (-14 : ℝ) := by
            intro sgn hsgn
            set u : ℝ := 2 * Real.pi * m * Real.exp (sgn * (2 * δ)) / t
            have hexp_lo : (2 / 3 : ℝ) ≤ Real.exp (sgn * (2 * δ)) := by
              have hge : -(1 / 3 : ℝ) ≤ sgn * (2 * δ) := by
                have h := neg_le_abs (sgn * (2 * δ))
                rw [abs_mul, hsgn, one_mul, abs_of_pos (by positivity)] at h
                linarith
              calc (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
                    linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
                _ ≤ Real.exp (sgn * (2 * δ)) := Real.exp_le_exp.mpr hge
            have h2pi_exp : 1 ≤ 2 * Real.pi * Real.exp (sgn * (2 * δ)) := by
              have := mul_le_mul_of_nonneg_left hexp_lo (by positivity : 0 ≤ 2 * Real.pi)
              linarith [Real.pi_gt_three]
            have hu_ge : m / (3 * T) ≤ u := by
              dsimp only [u]
              have h1 : m ≤ 2 * Real.pi * m * Real.exp (sgn * (2 * δ)) := by
                calc m = 1 * m := (one_mul m).symm
                  _ ≤ (2 * Real.pi * Real.exp (sgn * (2 * δ))) * m :=
                    mul_le_mul_of_nonneg_right h2pi_exp hm_pos.le
                  _ = 2 * Real.pi * m * Real.exp (sgn * (2 * δ)) := by ring
              exact (div_le_div_of_nonneg_left hm_pos.le ht_pos ht_hi).trans
                (div_le_div_of_nonneg_right h1 ht_pos.le)
            have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_ge
            have hwt : cutoffTimeWeight (2 * Real.pi * m * Real.exp (sgn * (2 * δ))) t =
                (PaperLib.RiemannZeta.gaussianCutoff u).re := rfl
            rw [hwt]
            refine ⟨PaperLib.RiemannZeta.re_gaussianCutoff_nonneg hu_pos, ?_⟩
            have h14 := (hΦ14 u hu_pos).trans
              (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₁₄.le)
            have hrp : u ^ (-14 : ℝ) ≤ (3 : ℝ) ^ 14 * T ^ (14 : ℝ) * m ^ (-14 : ℝ) := by
              refine (Real.rpow_le_rpow_of_nonpos (by positivity) hu_ge (by norm_num)).trans_eq ?_
              rw [div_eq_mul_inv, Real.mul_rpow hm_pos.le (by positivity),
                Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
                Real.mul_rpow (by norm_num) hT_pos.le,
                show (3 : ℝ) ^ (14 : ℝ) = (3 : ℝ) ^ (14 : ℕ) by norm_cast]
              ring
            exact h14.trans ((mul_le_mul_of_nonneg_left hrp hC₁₄.le).trans_eq (by ring))
          obtain ⟨hwp_nn, hwp_ub⟩ := hwt_bd (-1) (by norm_num)
          obtain ⟨hwm_nn, hwm_ub⟩ := hwt_bd 1 (by norm_num)
          simp only [neg_one_mul, one_mul] at hwp_nn hwp_ub hwm_nn hwm_ub
          have hm1 : m ^ (-(1 / 2 + δ)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hm_ge1 (by linarith)
          have hm2 : m ^ (-(1 / 2 - δ)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hm_ge1 (by linarith)
          have ht2p : (t / (2 * Real.pi)) ^ (-2 * δ) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos
              (by rw [one_le_div (by positivity)]; linarith [Real.pi_lt_four]) (by linarith)
          have hw_sum : |m ^ (-(1 / 2 + δ)) *
                cutoffTimeWeight (2 * Real.pi * m * Real.exp (-(2 * δ))) t +
              (t / (2 * Real.pi)) ^ (-2 * δ) * m ^ (-(1 / 2 - δ)) *
                cutoffTimeWeight (2 * Real.pi * m * Real.exp (2 * δ)) t| ≤
              2 * C₁₄ * (3 : ℝ) ^ 14 * T ^ (14 : ℝ) * m ^ (-14 : ℝ) := by
            rw [abs_of_nonneg (by positivity)]
            have hA : m ^ (-(1 / 2 + δ)) *
                cutoffTimeWeight (2 * Real.pi * m * Real.exp (-(2 * δ))) t ≤
                C₁₄ * (3 : ℝ) ^ 14 * T ^ (14 : ℝ) * m ^ (-14 : ℝ) :=
              (mul_le_of_le_one_left hwp_nn hm1).trans hwp_ub
            have hB : (t / (2 * Real.pi)) ^ (-2 * δ) * m ^ (-(1 / 2 - δ)) *
                cutoffTimeWeight (2 * Real.pi * m * Real.exp (2 * δ)) t ≤
                C₁₄ * (3 : ℝ) ^ 14 * T ^ (14 : ℝ) * m ^ (-14 : ℝ) := by
              have hprod1 : (t / (2 * Real.pi)) ^ (-2 * δ) * m ^ (-(1 / 2 - δ)) ≤ 1 := by
                nlinarith [Real.rpow_nonneg (by positivity : 0 ≤ t / (2 * Real.pi)) (-2 * δ),
                  Real.rpow_nonneg hm_pos.le (-(1 / 2 - δ))]
              exact (mul_le_of_le_one_left hwm_nn hprod1).trans hwm_ub
            linarith
          have hm14_le : T ^ (14 : ℝ) * m ^ (-14 : ℝ) ≤
              T ^ (-1 : ℝ) * (((p.1 : ℝ) + 1) ^ (-2 : ℝ) * ((p.2 : ℝ) + 1) ^ (-2 : ℝ)) := by
            have hsplit_m : m ^ (-14 : ℝ) = m ^ (-12 : ℝ) * m ^ (-2 : ℝ) := by
              rw [← Real.rpow_add hm_pos]; norm_num
            have hm12 : m ^ (-12 : ℝ) ≤ T ^ (-15 : ℝ) := by
              refine (Real.rpow_le_rpow_of_nonpos (by positivity) hm_gt.le
                (by norm_num)).trans_eq ?_
              rw [← Real.rpow_mul hT_pos.le]; norm_num
            have hm2_eq : m ^ (-2 : ℝ) =
                ((p.1 : ℝ) + 1) ^ (-2 : ℝ) * ((p.2 : ℝ) + 1) ^ (-2 : ℝ) := by
              dsimp only [m]; exact Real.mul_rpow (by positivity) (by positivity)
            rw [hsplit_m, hm2_eq]
            calc T ^ (14 : ℝ) * (m ^ (-12 : ℝ) *
                  (((p.1 : ℝ) + 1) ^ (-2 : ℝ) * ((p.2 : ℝ) + 1) ^ (-2 : ℝ)))
                ≤ T ^ (14 : ℝ) * (T ^ (-15 : ℝ) *
                    (((p.1 : ℝ) + 1) ^ (-2 : ℝ) * ((p.2 : ℝ) + 1) ^ (-2 : ℝ))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hm12 (by positivity)) (by positivity)
              _ = (T ^ (14 : ℝ) * T ^ (-15 : ℝ)) *
                    (((p.1 : ℝ) + 1) ^ (-2 : ℝ) * ((p.2 : ℝ) + 1) ^ (-2 : ℝ)) := by ring
              _ = T ^ (-1 : ℝ) *
                    (((p.1 : ℝ) + 1) ^ (-2 : ℝ) * ((p.2 : ℝ) + 1) ^ (-2 : ℝ)) := by
                  rw [← Real.rpow_add hT_pos]; norm_num
          rw [show -(2 * δ) = -2 * δ by ring] at hw_sum
          rw [norm_mul, hphase, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          calc |selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ *
                  (P₁ * P₂) ^ (-(1 / 2 + δ))| * _
              ≤ 1 * (2 * C₁₄ * (3 : ℝ) ^ 14 * T ^ (14 : ℝ) * m ^ (-14 : ℝ)) :=
                mul_le_mul hcoef hw_sum (abs_nonneg _) zero_le_one
            _ = (2 * C₁₄ * (3 : ℝ) ^ 14) * (T ^ (14 : ℝ) * m ^ (-14 : ℝ)) := by ring
            _ ≤ (2 * C₁₄ * (3 : ℝ) ^ 14) *
                  (T ^ (-1 : ℝ) *
                    (((p.1 : ℝ) + 1) ^ (-2 : ℝ) * ((p.2 : ℝ) + 1) ^ (-2 : ℝ))) :=
                mul_le_mul_of_nonneg_left hm14_le (by positivity)
            _ = (2 * C₁₄ * (3 : ℝ) ^ 14 * T ^ (-1 : ℝ)) *
                  (((p.1 : ℝ) + 1) ^ (-2 : ℝ) * ((p.2 : ℝ) + 1) ^ (-2 : ℝ)) := by ring
    have htsum_le := hs_rem_n.tsum_le_tsum hpt_rem
      (hsum_p2.mul_left (2 * C₁₄ * (3 : ℝ) ^ 14 * T ^ (-1 : ℝ)))
    have hp2_val : (∑' p : ℕ × ℕ,
        ((p.1 : ℝ) + 1) ^ (-2 : ℝ) * ((p.2 : ℝ) + 1) ^ (-2 : ℝ)) =
        (riemannZeta 2).re ^ 2 := by
      have hs2_norm : Summable (fun n : ℕ ↦ ‖((n : ℝ) + 1) ^ (-2 : ℝ)‖) :=
        hhas2.summable.congr fun n ↦ (Real.norm_of_nonneg (by positivity)).symm
      rw [← tsum_mul_tsum_of_summable_norm hs2_norm hs2_norm, hhas2.tsum_eq, sq]
    rw [tsum_mul_left, hp2_val] at htsum_le
    refine htsum_le.trans ?_
    calc (2 * C₁₄ * (3 : ℝ) ^ 14 * T ^ (-1 : ℝ)) * (riemannZeta 2).re ^ 2
        ≤ (2 * C₁₄ * (3 : ℝ) ^ 14 * T ^ (-1 : ℝ)) * ((riemannZeta 2).re ^ 2 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (2 * C₁₄ * (3 : ℝ) ^ 14 * ((riemannZeta 2).re ^ 2 + 1)) * T ^ (-1 : ℝ) := by ring
  have hsum_q := Finset.sum_le_sum fun q₁ hq₁ ↦
    Finset.sum_le_sum fun q₂ hq₂ ↦ hterm_tl q₁ hq₁ q₂ hq₂
  simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_q
  refine hsum_q.trans (add_le_add le_rfl ?_)
  have hcard : (Q.card : ℝ) ≤ X := card_selbergPrimeSets_le (by positivity)
  have hQ2 : (Q.card : ℝ) * ((Q.card : ℝ) *
      ((2 * C₁₄ * (3 : ℝ) ^ 14 * ((riemannZeta 2).re ^ 2 + 1)) * T ^ (-1 : ℝ))) ≤
      C_tl * (X ^ 2 * T ^ (-1 : ℝ)) := by
    have hX2 : (Q.card : ℝ) * (Q.card : ℝ) ≤ X ^ 2 := by
      rw [sq]; exact mul_le_mul hcard hcard (Nat.cast_nonneg _) (by positivity)
    calc (Q.card : ℝ) * ((Q.card : ℝ) *
            ((2 * C₁₄ * (3 : ℝ) ^ 14 * ((riemannZeta 2).re ^ 2 + 1)) * T ^ (-1 : ℝ)))
        = (2 * C₁₄ * (3 : ℝ) ^ 14 * ((riemannZeta 2).re ^ 2 + 1)) *
            (((Q.card : ℝ) * (Q.card : ℝ)) * T ^ (-1 : ℝ)) := by ring
      _ ≤ C_tl * (X ^ 2 * T ^ (-1 : ℝ)) := by
          refine mul_le_mul (by dsimp [C_tl]; linarith)
            (mul_le_mul_of_nonneg_right hX2 (by positivity)) (by positivity) (by positivity)
  have hX2_T : X ^ 2 * T ^ (-1 : ℝ) = T ^ (-(15 / 16 : ℝ)) := by
    dsimp only [X]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hT_pos.le, ← Real.rpow_add hT_pos]
    norm_num
  rwa [hX2_T] at hQ2

/-! ### 3. Single Integration by Parts and Off-Diagonal Mean-Square Bound -/

private lemma continuous_mollifiedOffDiagTerm_re (X δ : ℝ) (q₁ q₂ : Finset ℕ) (p : ℕ × ℕ) :
    ContinuousOn (fun t : ℝ ↦ (mollifiedOffDiagTerm X δ t q₁ q₂ p).re) (Set.Ioi 0) := by
  by_cases hdiag : (p.1 + 1) * (∏ r ∈ q₁, r) = (p.2 + 1) * (∏ r ∈ q₂, r)
  · have h0 : (fun t : ℝ ↦ (mollifiedOffDiagTerm X δ t q₁ q₂ p).re) = fun _ ↦ 0 := by
      ext t; simp [mollifiedOffDiagTerm_of_diag_eq X δ t q₁ q₂ hdiag]
    rw [h0]; exact continuousOn_const
  · refine Complex.continuous_re.comp_continuousOn ?_
    have heq : Set.EqOn (fun t : ℝ ↦ mollifiedOffDiagTerm X δ t q₁ q₂ p)
        (fun t : ℝ ↦
          let P₁ : ℝ := ((∏ r ∈ q₁, r : ℕ) : ℝ)
          let P₂ : ℝ := ((∏ r ∈ q₂, r : ℕ) : ℝ)
          let m : ℝ := ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)
          let w_plus : ℝ := m ^ (-(1 / 2 + δ)) *
            cutoffTimeWeight (2 * Real.pi * m * Real.exp (-2 * δ)) t
          let w_minus : ℝ := (t / (2 * Real.pi)) ^ (-2 * δ) * m ^ (-(1 / 2 - δ)) *
            cutoffTimeWeight (2 * Real.pi * m * Real.exp (2 * δ)) t
          ((selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ *
              (P₁ * P₂) ^ (-(1 / 2 + δ)) * (w_plus + w_minus) : ℝ) : ℂ) *
            Complex.exp (Complex.I *
              (Real.log ((((p.2 : ℝ) + 1) * P₂) / (((p.1 : ℝ) + 1) * P₁)) : ℂ) * (t : ℂ)))
        (Set.Ioi 0) := by
      intro t _
      dsimp only
      rw [mollifiedOffDiagTerm_of_ne X δ t q₁ q₂ hdiag]
      dsimp only
      by_cases hP0 : (∏ r ∈ q₁, r) = 0 ∨ (∏ r ∈ q₂, r) = 0
      · rcases hP0 with h1 | h2
        · have hne_q1 : q₁ ∉ selbergPrimeSets ⌊X⌋₊ := fun hq ↦
            (prod_pos_of_forall_prime (mem_selbergPrimeSets_iff.mp hq).2.1).ne' h1
          simp [selbergMollifierWeight_eq_zero_of_notMem hne_q1]
        · have hne_q2 : q₂ ∉ selbergPrimeSets ⌊X⌋₊ := fun hq ↦
            (prod_pos_of_forall_prime (mem_selbergPrimeSets_iff.mp hq).2.1).ne' h2
          simp [selbergMollifierWeight_eq_zero_of_notMem hne_q2]
      · push Not at hP0
        have hP₁ : 0 < ((∏ r ∈ q₁, r : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hP0.1)
        have hP₂ : 0 < ((∏ r ∈ q₂, r : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hP0.2)
        congr 1
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)),
          ← Complex.ofReal_log (by positivity)]
        ring_nf
    refine ContinuousOn.congr ?_ heq
    intro t ht
    have ht_pos : 0 < t := ht
    set m : ℝ := ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)
    have hm_pos : 0 < m := by dsimp [m]; positivity
    have hc_wp : ContinuousAt
        (cutoffTimeWeight (2 * Real.pi * m * Real.exp (-2 * δ))) t :=
      (hasDerivAt_cutoffTimeWeight (by positivity) ht_pos).continuousAt
    have hc_wm : ContinuousAt
        (cutoffTimeWeight (2 * Real.pi * m * Real.exp (2 * δ))) t :=
      (hasDerivAt_cutoffTimeWeight (by positivity) ht_pos).continuousAt
    have hc_rpow : ContinuousAt (fun s : ℝ ↦ (s / (2 * Real.pi)) ^ (-2 * δ)) t := by
      have hev : (fun s : ℝ ↦ (s / (2 * Real.pi)) ^ (-2 * δ)) =ᶠ[𝓝 t]
          fun s : ℝ ↦ Real.exp ((Real.log s - Real.log (2 * Real.pi)) * (-2 * δ)) := by
        filter_upwards [Ioi_mem_nhds ht_pos] with s hs
        rw [Real.rpow_def_of_pos (div_pos hs (by positivity)), Real.log_div hs.ne' (by positivity)]
      exact ContinuousAt.congr
        (Real.continuous_exp.continuousAt.comp
          (((Real.continuousAt_log ht_pos.ne').sub continuousAt_const).mul continuousAt_const))
        hev.symm
    have hc_amp : ContinuousAt (fun s : ℝ ↦
        selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ *
          ((((∏ r ∈ q₁, r : ℕ) : ℝ) * ((∏ r ∈ q₂, r : ℕ) : ℝ)) ^ (-(1 / 2 + δ))) *
          (m ^ (-(1 / 2 + δ)) *
              cutoffTimeWeight (2 * Real.pi * m * Real.exp (-2 * δ)) s +
            (s / (2 * Real.pi)) ^ (-2 * δ) * m ^ (-(1 / 2 - δ)) *
              cutoffTimeWeight (2 * Real.pi * m * Real.exp (2 * δ)) s)) t :=
      continuousAt_const.mul ((continuousAt_const.mul hc_wp).add
        ((hc_rpow.mul continuousAt_const).mul hc_wm))
    have hc_exp : Continuous (fun s : ℝ ↦ Complex.exp (Complex.I *
        (Real.log ((((p.2 : ℝ) + 1) * ((∏ r ∈ q₂, r : ℕ) : ℝ)) /
          (((p.1 : ℝ) + 1) * ((∏ r ∈ q₁, r : ℕ) : ℝ))) : ℂ) * (s : ℂ))) := by fun_prop
    exact ((Complex.continuous_ofReal.continuousAt.comp hc_amp).mul
      hc_exp.continuousAt).continuousWithinAt

private lemma hasDerivAt_div_two_pi_rpow {δ t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ (s / (2 * Real.pi)) ^ (-2 * δ))
      ((-2 * δ) * t⁻¹ * (t / (2 * Real.pi)) ^ (-2 * δ)) t := by
  have hev : (fun s : ℝ ↦ (s / (2 * Real.pi)) ^ (-2 * δ)) =ᶠ[𝓝 t]
      fun s : ℝ ↦ Real.exp ((Real.log s - Real.log (2 * Real.pi)) * (-2 * δ)) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [Real.rpow_def_of_pos (div_pos hs (by positivity)), Real.log_div hs.ne' (by positivity)]
  have hd_in : HasDerivAt (fun s : ℝ ↦ (Real.log s - Real.log (2 * Real.pi)) * (-2 * δ))
      ((t⁻¹ - 0) * (-2 * δ)) t :=
    ((Real.hasDerivAt_log ht.ne').sub (hasDerivAt_const t _)).mul_const (-2 * δ)
  refine (hd_in.exp.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [ ← Real.log_div ht.ne' (by positivity), ← Real.rpow_def_of_pos (div_pos ht (by positivity))]
  ring

private lemma oscillatory_ibp_interval {ω a b : ℝ} (hω : ω ≠ 0) (hab : a ≤ b)
    {h h' : ℝ → ℝ} (hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt h (h' t) t)
    (hc_h : ContinuousOn h (Set.uIcc a b)) (hc_h' : ContinuousOn h' (Set.uIcc a b))
    {M₀ M₁ : ℝ} (hM₀ : ∀ t ∈ Set.Icc a b, |h t| ≤ M₀)
    (hM₁ : ∀ t ∈ Set.Icc a b, |h' t| ≤ M₁) :
    ‖∫ t in a..b, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (h t : ℂ)‖ ≤
      (2 * M₀ + (b - a) * M₁) / |ω| := by
  have hIω : Complex.I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  let U : ℝ → ℂ := fun t ↦ (Complex.I * (ω : ℂ))⁻¹ * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
  let U' : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
  have hU_norm : ∀ t : ℝ, ‖U t‖ = |ω|⁻¹ := fun t ↦ by
    dsimp only [U]
    have hexp1 : ‖Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))‖ = 1 := by
      have heq : Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [heq]; exact Complex.norm_exp_ofReal_mul_I (ω * t)
    rw [norm_mul, hexp1, mul_one, norm_inv, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
  have hUV_deriv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s ↦ U s * (h s : ℂ)) (U' t * (h t : ℂ) + U t * (h' t : ℂ)) t := by
    intro t ht
    have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (ω : ℂ) * (s : ℂ))
        (Complex.I * (ω : ℂ)) t := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul (Complex.I * (ω : ℂ))
    have hd_U : HasDerivAt U (U' t) t := by
      refine (hlin.cexp.const_mul (Complex.I * (ω : ℂ))⁻¹).congr_deriv ?_
      dsimp only [U']
      rw [mul_comm (Complex.exp _), ← mul_assoc, inv_mul_cancel₀ hIω, one_mul]
    exact hd_U.mul (hderiv t ht).ofReal_comp
  have hint1 : IntervalIntegrable (fun t ↦ U' t * (h t : ℂ)) volume a b :=
    ContinuousOn.intervalIntegrable
      ((by fun_prop : Continuous U').continuousOn.mul
        (Complex.continuous_ofReal.comp_continuousOn hc_h))
  have hint2 : IntervalIntegrable (fun t ↦ U t * (h' t : ℂ)) volume a b :=
    ContinuousOn.intervalIntegrable
      ((by fun_prop : Continuous U).continuousOn.mul
        (Complex.continuous_ofReal.comp_continuousOn hc_h'))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hUV_deriv (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  have heq_int : (∫ t in a..b, U' t * (h t : ℂ)) =
      U b * (h b : ℂ) - U a * (h a : ℂ) - ∫ t in a..b, U t * (h' t : ℂ) :=
    eq_sub_of_add_eq hftc
  change ‖∫ t in a..b, U' t * (h t : ℂ)‖ ≤ _
  rw [heq_int]
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀ a ha_mem)
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ a ha_mem)
  have hbd_b : ‖U b * (h b : ℂ)‖ ≤ |ω|⁻¹ * M₀ := by
    rw [norm_mul, hU_norm b, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM₀ b hb_mem) (by positivity)
  have hbd_a : ‖U a * (h a : ℂ)‖ ≤ |ω|⁻¹ * M₀ := by
    rw [norm_mul, hU_norm a, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM₀ a ha_mem) (by positivity)
  have hbd_int : ‖∫ t in a..b, U t * (h' t : ℂ)‖ ≤ (b - a) * (|ω|⁻¹ * M₁) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le hab
      (g := fun _ ↦ |ω|⁻¹ * M₁) (Eventually.of_forall fun t ht ↦ ?_)
      (intervalIntegrable_const (μ := volume))).trans ?_
    · rw [norm_mul, hU_norm t, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM₁ t ⟨ht.1.le, ht.2⟩) (by positivity)
    · rw [intervalIntegral.integral_const, smul_eq_mul]
  have htri1 := norm_sub_le (U b * (h b : ℂ) - U a * (h a : ℂ)) (∫ t in a..b, U t * (h' t : ℂ))
  have htri2 := norm_sub_le (U b * (h b : ℂ)) (U a * (h a : ℂ))
  calc ‖U b * (h b : ℂ) - U a * (h a : ℂ) - ∫ t in a..b, U t * (h' t : ℂ)‖
      ≤ |ω|⁻¹ * M₀ + |ω|⁻¹ * M₀ + (b - a) * (|ω|⁻¹ * M₁) := by linarith
    _ = (2 * M₀ + (b - a) * M₁) / |ω| := by rw [div_eq_mul_inv]; ring

private lemma exists_offDiag_fin_integral_le :
    ∃ C_off : ℝ, 0 < C_off ∧
      ∀ (T δ T₁ T₂ : ℝ), Real.exp 200 ≤ T → 0 < δ → δ ≤ 9 / 64 →
        T - 1 ≤ T₁ → T₁ ≤ T → 2 * T ≤ T₂ → T₂ ≤ 2 * T + 1 →
        (∑ q₁ ∈ selbergPrimeSets ⌊T ^ (1 / 32 : ℝ)⌋₊,
          ∑ q₂ ∈ selbergPrimeSets ⌊T ^ (1 / 32 : ℝ)⌋₊,
            ∑ p ∈ truncPairs T,
              ∫ t in T₁..T₂, (mollifiedOffDiagTerm (T ^ (1 / 32 : ℝ)) δ t q₁ q₂ p).re) ≤
          C_off * T ^ (15 / 16 : ℝ) := by
  obtain ⟨C₁₄, hC₁₄, hΦ14⟩ := exists_re_gaussianCutoff_rpow_le 14 (by norm_num)
  obtain ⟨C_d, hC_d, hd_bd⟩ := exists_cutoffTimeDeriv_bounds 2 (by norm_num)
  obtain ⟨C_coarse, hC_coarse, hcoarse⟩ := RiemannZeta.exists_coarse_offDiag_sum_bounds
  let C_ibp : ℝ := 4 * C₁₄ + 2 * (4 * C_d + C₁₄)
  let C_off : ℝ := 2 * C_ibp * C_coarse * (21 / 16) * (256 / 11) + 1
  refine ⟨C_off, by positivity, fun T δ T₁ T₂ hT hδ0 hδ_hi hT₁_lo hT₁_hi hT₂_lo hT₂_hi ↦ ?_⟩
  have hT_pos : 0 < T := (Real.exp_pos 200).trans_le hT
  have hT_200 : 201 ≤ T := by linarith [Real.add_one_le_exp 200]
  have hT_ge1 : 1 ≤ T := by linarith
  have hT₁_ge : T / 2 ≤ T₁ := by linarith
  have hT₁_pos : 0 < T₁ := by linarith
  have hT₁₂ : T₁ ≤ T₂ := by linarith
  have hlen_le : T₂ - T₁ ≤ 2 * T := by linarith
  set X : ℝ := T ^ (1 / 32 : ℝ)
  have hX_ge1 : 1 ≤ X := Real.one_le_rpow hT_ge1 (by norm_num)
  set Q := selbergPrimeSets ⌊X⌋₊
  -- 1. Single `(q₁, q₂, p)` integral bound via 1-stage integration by parts.
  have hsingle : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, ∀ p ∈ truncPairs T,
      (∫ t in T₁..T₂, (mollifiedOffDiagTerm X δ t q₁ q₂ p).re) ≤
        if (p.1 + 1) * (∏ r ∈ q₁, r) = (p.2 + 1) * (∏ r ∈ q₂, r) then 0
        else
          C_ibp * T ^ (45 / 256 : ℝ) *
            ((((p.1 : ℝ) + 1) * ((∏ r ∈ q₁, r : ℕ) : ℝ)) *
              (((p.2 : ℝ) + 1) * ((∏ r ∈ q₂, r : ℕ) : ℝ))) ^ (-(1 / 2 : ℝ)) /
            |Real.log ((((p.2 : ℝ) + 1) * ((∏ r ∈ q₂, r : ℕ) : ℝ)) /
              (((p.1 : ℝ) + 1) * ((∏ r ∈ q₁, r : ℕ) : ℝ)))| := by
    intro q₁ hq₁ q₂ hq₂ p hp
    by_cases hdiag : (p.1 + 1) * (∏ r ∈ q₁, r) = (p.2 + 1) * (∏ r ∈ q₂, r)
    · simp only [hdiag, ↓reduceIte]
      have h0 : ∀ t : ℝ, (mollifiedOffDiagTerm X δ t q₁ q₂ p).re = 0 := fun t ↦ by
        rw [mollifiedOffDiagTerm_of_diag_eq X δ t q₁ q₂ hdiag, Complex.zero_re]
      simp [h0]
    · simp only [hdiag, ↓reduceIte]
      set P₁ : ℝ := ((∏ r ∈ q₁, r : ℕ) : ℝ)
      set P₂ : ℝ := ((∏ r ∈ q₂, r : ℕ) : ℝ)
      have hP₁_pos : 0 < P₁ := by
        dsimp [P₁]; exact_mod_cast prod_pos_of_forall_prime (mem_selbergPrimeSets_iff.mp hq₁).2.1
      have hP₂_pos : 0 < P₂ := by
        dsimp [P₂]; exact_mod_cast prod_pos_of_forall_prime (mem_selbergPrimeSets_iff.mp hq₂).2.1
      have hP₁_1 : 1 ≤ P₁ := by
        dsimp [P₁]; exact_mod_cast prod_pos_of_forall_prime (mem_selbergPrimeSets_iff.mp hq₁).2.1
      have hP₂_1 : 1 ≤ P₂ := by
        dsimp [P₂]; exact_mod_cast prod_pos_of_forall_prime (mem_selbergPrimeSets_iff.mp hq₂).2.1
      set k₁ : ℝ := ((p.1 : ℝ) + 1) * P₁
      set k₂ : ℝ := ((p.2 : ℝ) + 1) * P₂
      have hk₁_pos : 0 < k₁ := by dsimp [k₁]; positivity
      have hk₂_pos : 0 < k₂ := by dsimp [k₂]; positivity
      have hk_ne : k₁ ≠ k₂ := fun hEq ↦ hdiag (by
        have hcast : (((p.1 + 1) * (∏ r ∈ q₁, r) : ℕ) : ℝ) =
            (((p.2 + 1) * (∏ r ∈ q₂, r) : ℕ) : ℝ) := by
          simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          exact hEq
        exact Nat.cast_injective hcast)
      set ω : ℝ := Real.log (k₂ / k₁)
      have hω_ne : ω ≠ 0 := by
        dsimp only [ω]
        rcases lt_or_gt_of_ne hk_ne with hlt | hgt
        · exact (Real.log_pos ((one_lt_div hk₁_pos).mpr hlt)).ne'
        · exact (Real.log_neg (div_pos hk₂_pos hk₁_pos) ((div_lt_one hk₁_pos).mpr hgt)).ne
      set m : ℝ := ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)
      have hm_ge1 : 1 ≤ m := by
        dsimp only [m]
        nlinarith [Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2]
      have hm_pos : 0 < m := by linarith
      have hm_le_T : m ≤ T ^ (5 / 4 : ℝ) := by
        have hle_n := (Finset.mem_filter.mp hp).2
        have hcast : m ≤ (⌊T ^ (5 / 4 : ℝ)⌋₊ : ℝ) := by
          dsimp only [m]
          exact_mod_cast hle_n
        exact hcast.trans (Nat.floor_le (by positivity))
      set K_p : ℝ := 2 * Real.pi * m * Real.exp (-2 * δ)
      set K_m : ℝ := 2 * Real.pi * m * Real.exp (2 * δ)
      have hKp_pos : 0 < K_p := by dsimp [K_p]; positivity
      have hKm_pos : 0 < K_m := by dsimp [K_m]; positivity
      let h_amp : ℝ → ℝ := fun t ↦
        m ^ (-(1 / 2 + δ)) * cutoffTimeWeight K_p t +
          (t / (2 * Real.pi)) ^ (-2 * δ) * m ^ (-(1 / 2 - δ)) *
            cutoffTimeWeight K_m t
      let h_amp' : ℝ → ℝ := fun t ↦
        m ^ (-(1 / 2 + δ)) * cutoffTimeDeriv1 K_p t +
          ((((-2 * δ) * t⁻¹ * (t / (2 * Real.pi)) ^ (-2 * δ)) * m ^ (-(1 / 2 - δ))) *
              cutoffTimeWeight K_m t +
            ((t / (2 * Real.pi)) ^ (-2 * δ) * m ^ (-(1 / 2 - δ))) *
              cutoffTimeDeriv1 K_m t)
      have hderiv_amp : ∀ t ∈ Set.uIcc T₁ T₂, HasDerivAt h_amp (h_amp' t) t := by
        intro t ht
        rw [Set.uIcc_of_le hT₁₂] at ht
        have ht_pos : 0 < t := hT₁_pos.trans_le ht.1
        have hd1 := (hasDerivAt_cutoffTimeWeight hKp_pos ht_pos).const_mul
          (m ^ (-(1 / 2 + δ)))
        have hd2 :=
          ((hasDerivAt_div_two_pi_rpow (δ := δ) ht_pos).mul_const (m ^ (-(1 / 2 - δ)))).mul
            (hasDerivAt_cutoffTimeWeight hKm_pos ht_pos)
        exact hd1.add hd2
      have hc_amp : ContinuousOn h_amp (Set.uIcc T₁ T₂) :=
        fun t ht ↦ (hderiv_amp t ht).continuousAt.continuousWithinAt
      have hc_amp' : ContinuousOn h_amp' (Set.uIcc T₁ T₂) := by
        rw [Set.uIcc_of_le hT₁₂]
        intro t ht
        have ht_pos : 0 < t := hT₁_pos.trans_le ht.1
        have hc_d1p := (hasDerivAt_cutoffTimeDeriv1 hKp_pos ht_pos).continuousAt
        have hc_d1m := (hasDerivAt_cutoffTimeDeriv1 hKm_pos ht_pos).continuousAt
        have hc_wm := (hasDerivAt_cutoffTimeWeight hKm_pos ht_pos).continuousAt
        have hc_rp := (hasDerivAt_div_two_pi_rpow (δ := δ) ht_pos).continuousAt
        have hc_inv := continuousAt_inv₀ ht_pos.ne'
        exact ((continuousAt_const.mul hc_d1p).add
          ((((((continuousAt_const.mul hc_inv).mul hc_rp).mul continuousAt_const).mul hc_wm)).add
            ((hc_rp.mul continuousAt_const).mul hc_d1m))).continuousWithinAt
      set S_m : ℝ := m ^ (-(1 / 2 : ℝ)) * T ^ (45 / 256 : ℝ)
      have hm_plus_le : m ^ (-(1 / 2 + δ)) ≤ S_m := by
        have h1 : m ^ (-(1 / 2 + δ)) ≤ m ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
        have h2 : (1 : ℝ) ≤ T ^ (45 / 256 : ℝ) := Real.one_le_rpow hT_ge1 (by norm_num)
        exact h1.trans ((mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left h2 (by positivity)))
      have hm_minus_le : m ^ (-(1 / 2 - δ)) ≤ S_m := by
        have h1 : m ^ (-(1 / 2 - δ)) = m ^ (-(1 / 2 : ℝ)) * m ^ δ := by
          rw [← Real.rpow_add hm_pos]; congr 1; ring
        have h2 : m ^ δ ≤ T ^ (45 / 256 : ℝ) := by
          calc m ^ δ ≤ (T ^ (5 / 4 : ℝ)) ^ δ := Real.rpow_le_rpow hm_pos.le hm_le_T hδ0.le
            _ = T ^ ((5 / 4 : ℝ) * δ) := (Real.rpow_mul hT_pos.le _ _).symm
            _ ≤ T ^ (45 / 256 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT_ge1 (by linarith)
        rw [h1]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      have hamp_bd0 : ∀ t ∈ Set.Icc T₁ T₂, |h_amp t| ≤ 2 * C₁₄ * S_m := by
        intro t ht
        have ht_ge : T / 2 ≤ t := hT₁_ge.trans ht.1
        have ht_pos : 0 < t := by linarith
        have hwp_def : cutoffTimeWeight K_p t =
            (PaperLib.RiemannZeta.gaussianCutoff (K_p / t)).re := rfl
        have hwm_def : cutoffTimeWeight K_m t =
            (PaperLib.RiemannZeta.gaussianCutoff (K_m / t)).re := rfl
        have hwp_nn : 0 ≤ cutoffTimeWeight K_p t := by
          rw [hwp_def]
          exact PaperLib.RiemannZeta.re_gaussianCutoff_nonneg (div_pos hKp_pos ht_pos)
        have hwm_nn : 0 ≤ cutoffTimeWeight K_m t := by
          rw [hwm_def]
          exact PaperLib.RiemannZeta.re_gaussianCutoff_nonneg (div_pos hKm_pos ht_pos)
        have hwp_ub : cutoffTimeWeight K_p t ≤ C₁₄ := by
          rw [hwp_def]
          exact (hΦ14 _ (div_pos hKp_pos ht_pos)).trans
            (mul_le_of_le_one_right hC₁₄.le (min_le_left _ _))
        have hwm_ub : cutoffTimeWeight K_m t ≤ C₁₄ := by
          rw [hwm_def]
          exact (hΦ14 _ (div_pos hKm_pos ht_pos)).trans
            (mul_le_of_le_one_right hC₁₄.le (min_le_left _ _))
        have hrp1 : (t / (2 * Real.pi)) ^ (-2 * δ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos
            (by rw [one_le_div (by positivity)]; linarith [Real.pi_lt_four]) (by linarith)
        dsimp only [h_amp]
        rw [abs_of_nonneg (by positivity)]
        have hp1 := mul_le_mul hm_plus_le hwp_ub hwp_nn (by positivity)
        have hm1 : (t / (2 * Real.pi)) ^ (-2 * δ) * m ^ (-(1 / 2 - δ)) ≤ S_m :=
          (mul_le_of_le_one_left (by positivity) hrp1).trans hm_minus_le
        have hp2 := mul_le_mul hm1 hwm_ub hwm_nn (by positivity)
        linarith
      have hamp_bd1 : ∀ t ∈ Set.Icc T₁ T₂, |h_amp' t| ≤ ((4 * C_d + C₁₄) / T) * S_m := by
        intro t ht
        have ht_ge : T / 2 ≤ t := hT₁_ge.trans ht.1
        have ht_pos : 0 < t := by linarith
        have ht_inv : t⁻¹ ≤ 2 / T := by
          rw [inv_eq_one_div, div_le_div_iff₀ ht_pos hT_pos]; linarith
        have hdp : |cutoffTimeDeriv1 K_p t| ≤ 2 * C_d / T := by
          have h := (hd_bd K_p t hKp_pos ht_pos).1.trans
            (mul_le_of_le_one_right (by positivity) (min_le_left _ _))
          exact h.trans ((div_le_div_of_nonneg_left hC_d.le (by positivity) ht_ge).trans_eq
            (by field_simp [hT_pos.ne']))
        have hdm : |cutoffTimeDeriv1 K_m t| ≤ 2 * C_d / T := by
          have h := (hd_bd K_m t hKm_pos ht_pos).1.trans
            (mul_le_of_le_one_right (by positivity) (min_le_left _ _))
          exact h.trans ((div_le_div_of_nonneg_left hC_d.le (by positivity) ht_ge).trans_eq
            (by field_simp [hT_pos.ne']))
        have hwm_abs : |cutoffTimeWeight K_m t| ≤ C₁₄ := by
          have hwm_def : cutoffTimeWeight K_m t =
              (PaperLib.RiemannZeta.gaussianCutoff (K_m / t)).re := rfl
          rw [hwm_def,
            abs_of_nonneg (PaperLib.RiemannZeta.re_gaussianCutoff_nonneg (div_pos hKm_pos ht_pos))]
          exact (hΦ14 _ (div_pos hKm_pos ht_pos)).trans
            (mul_le_of_le_one_right hC₁₄.le (min_le_left _ _))
        have hrp1 : (t / (2 * Real.pi)) ^ (-2 * δ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos
            (by rw [one_le_div (by positivity)]; linarith [Real.pi_lt_four]) (by linarith)
        have hdrp : |(-2 * δ) * t⁻¹ * (t / (2 * Real.pi)) ^ (-2 * δ)| ≤ 1 / T := by
          rw [abs_mul, abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num, abs_of_pos hδ0,
            abs_of_pos (inv_pos.mpr ht_pos),
            abs_of_pos (Real.rpow_pos_of_pos (div_pos ht_pos (by positivity)) _)]
          have h2δ : 2 * δ ≤ 1 / 2 := by linarith
          calc (2 * δ) * t⁻¹ * (t / (2 * Real.pi)) ^ (-2 * δ)
              ≤ (1 / 2) * (2 / T) * 1 :=
                mul_le_mul (mul_le_mul h2δ ht_inv (by positivity) (by norm_num))
                  hrp1 (by positivity) (by positivity)
            _ = 1 / T := by ring
        dsimp only [h_amp']
        have htri1 := abs_add_le (m ^ (-(1 / 2 + δ)) * cutoffTimeDeriv1 K_p t)
          (((((-2 * δ) * t⁻¹ * (t / (2 * Real.pi)) ^ (-2 * δ)) * m ^ (-(1 / 2 - δ))) *
              cutoffTimeWeight K_m t +
            ((t / (2 * Real.pi)) ^ (-2 * δ) * m ^ (-(1 / 2 - δ))) *
              cutoffTimeDeriv1 K_m t))
        have htri2 := abs_add_le
          ((((-2 * δ) * t⁻¹ * (t / (2 * Real.pi)) ^ (-2 * δ)) * m ^ (-(1 / 2 - δ))) *
            cutoffTimeWeight K_m t)
          (((t / (2 * Real.pi)) ^ (-2 * δ) * m ^ (-(1 / 2 - δ))) *
            cutoffTimeDeriv1 K_m t)
        have ht_a : |m ^ (-(1 / 2 + δ)) * cutoffTimeDeriv1 K_p t| ≤
            (2 * C_d / T) * S_m := by
          rw [abs_mul, abs_of_pos (by positivity)]
          exact (mul_le_mul hm_plus_le hdp (abs_nonneg _) (by positivity)).trans_eq (by ring)
        have ht_b : |(((-2 * δ) * t⁻¹ * (t / (2 * Real.pi)) ^ (-2 * δ)) * m ^ (-(1 / 2 - δ))) *
            cutoffTimeWeight K_m t| ≤ (C₁₄ / T) * S_m := by
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < m ^ (-(1 / 2 - δ)))]
          exact (mul_le_mul (mul_le_mul hdrp hm_minus_le (by positivity) (by positivity))
            hwm_abs (abs_nonneg _) (by positivity)).trans_eq (by ring)
        have ht_c : |((t / (2 * Real.pi)) ^ (-2 * δ) * m ^ (-(1 / 2 - δ))) *
            cutoffTimeDeriv1 K_m t| ≤ (2 * C_d / T) * S_m := by
          rw [abs_mul, abs_of_pos (by positivity)]
          have hm1 : (t / (2 * Real.pi)) ^ (-2 * δ) * m ^ (-(1 / 2 - δ)) ≤ S_m :=
            (mul_le_of_le_one_left (by positivity) hrp1).trans hm_minus_le
          exact (mul_le_mul hm1 hdm (abs_nonneg _) (by positivity)).trans_eq (by ring)
        calc _ ≤ (2 * C_d / T) * S_m + ((C₁₄ / T) * S_m + (2 * C_d / T) * S_m) := by linarith
          _ = ((4 * C_d + C₁₄) / T) * S_m := by ring
      have hibp := oscillatory_ibp_interval hω_ne hT₁₂ hderiv_amp hc_amp hc_amp' hamp_bd0 hamp_bd1
      set c_wt : ℝ := selbergMollifierWeight X δ q₁ * selbergMollifierWeight X δ q₂ *
        (P₁ * P₂) ^ (-(1 / 2 + δ))
      have hc_wt_le : |c_wt| ≤ (P₁ * P₂) ^ (-(1 / 2 : ℝ)) := by
        dsimp only [c_wt]
        rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (mul_pos hP₁_pos hP₂_pos) _)]
        have hw1 := abs_selbergMollifierWeight_le_one hX_ge1 hδ0.le q₁
        have hw2 := abs_selbergMollifierWeight_le_one hX_ge1 hδ0.le q₂
        have hP_le : (P₁ * P₂) ^ (-(1 / 2 + δ)) ≤ (P₁ * P₂) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith)
        calc |selbergMollifierWeight X δ q₁| * |selbergMollifierWeight X δ q₂| *
              (P₁ * P₂) ^ (-(1 / 2 + δ))
            ≤ 1 * 1 * (P₁ * P₂) ^ (-(1 / 2 : ℝ)) :=
              mul_le_mul (mul_le_mul hw1 hw2 (abs_nonneg _) zero_le_one) hP_le
                (by positivity) (by norm_num)
          _ = (P₁ * P₂) ^ (-(1 / 2 : ℝ)) := by ring
      have hint_eq : (∫ t in T₁..T₂, (mollifiedOffDiagTerm X δ t q₁ q₂ p).re) =
          ((c_wt : ℂ) * ∫ t in T₁..T₂,
            Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (h_amp t : ℂ)).re := by
        have hcongr : ∀ t : ℝ, mollifiedOffDiagTerm X δ t q₁ q₂ p =
            (c_wt : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (h_amp t : ℂ)) := by
          intro t
          rw [mollifiedOffDiagTerm_of_ne X δ t q₁ q₂ hdiag]
          have hcp : ((k₂ / k₁ : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) =
              Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := by
            rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)),
              ← Complex.ofReal_log (by positivity)]
            dsimp only [ω]; ring_nf
          dsimp only [c_wt, h_amp, K_p, K_m, k₁, k₂, m, P₁, P₂] at hcp ⊢
          rw [hcp]
          push_cast; ring
        have hint_c : IntervalIntegrable
            (fun t : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (h_amp t : ℂ))
            volume T₁ T₂ :=
          ContinuousOn.intervalIntegrable
            ((by fun_prop : Continuous _).continuousOn.mul
              (Complex.continuous_ofReal.comp_continuousOn hc_amp))
        have hcongr_int : (∫ t in T₁..T₂, (mollifiedOffDiagTerm X δ t q₁ q₂ p).re) =
            ∫ t in T₁..T₂, ((c_wt : ℂ) *
              (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (h_amp t : ℂ))).re :=
          intervalIntegral.integral_congr fun t _ ↦ congrArg Complex.re (hcongr t)
        have hre_clm := Complex.reCLM.intervalIntegral_comp_comm (hint_c.const_mul (c_wt : ℂ))
        dsimp only [Complex.reCLM_apply] at hre_clm
        rw [hcongr_int, hre_clm, intervalIntegral.integral_const_mul]
      rw [hint_eq]
      have hre_le : ((c_wt : ℂ) * ∫ t in T₁..T₂,
            Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (h_amp t : ℂ)).re ≤
          |c_wt| * ‖∫ t in T₁..T₂,
            Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (h_amp t : ℂ)‖ := by
        have h := (le_abs_self _).trans (Complex.abs_re_le_norm
          ((c_wt : ℂ) * ∫ t in T₁..T₂,
            Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (h_amp t : ℂ)))
        rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h
      have hnum_le : 2 * (2 * C₁₄ * S_m) + (T₂ - T₁) * (((4 * C_d + C₁₄) / T) * S_m) ≤
          C_ibp * S_m := by
        have h1 : (T₂ - T₁) * (((4 * C_d + C₁₄) / T) * S_m) ≤
            (2 * T) * (((4 * C_d + C₁₄) / T) * S_m) :=
          mul_le_mul_of_nonneg_right hlen_le (by positivity)
        have h2 : (2 * T) * (((4 * C_d + C₁₄) / T) * S_m) = 2 * (4 * C_d + C₁₄) * S_m := by
          field_simp [hT_pos.ne']
        rw [h2] at h1
        dsimp only [C_ibp]
        linarith
      have hibp' : ‖∫ t in T₁..T₂,
            Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (h_amp t : ℂ)‖ ≤
          (C_ibp * S_m) / |ω| :=
        hibp.trans (div_le_div_of_nonneg_right hnum_le (abs_nonneg ω))
      have hprod_k : (P₁ * P₂) ^ (-(1 / 2 : ℝ)) * S_m =
          T ^ (45 / 256 : ℝ) * (k₁ * k₂) ^ (-(1 / 2 : ℝ)) := by
        dsimp only [S_m]
        have hmul_eq : (P₁ * P₂) * m = k₁ * k₂ := by dsimp [k₁, k₂, m]; ring
        rw [← mul_assoc, ← Real.mul_rpow (by positivity) hm_pos.le, hmul_eq, mul_comm]
      calc ((c_wt : ℂ) * ∫ t in T₁..T₂,
              Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (h_amp t : ℂ)).re
          ≤ (P₁ * P₂) ^ (-(1 / 2 : ℝ)) * ((C_ibp * S_m) / |ω|) :=
            hre_le.trans (mul_le_mul hc_wt_le hibp' (norm_nonneg _) (by positivity))
        _ = C_ibp * ((P₁ * P₂) ^ (-(1 / 2 : ℝ)) * S_m) / |ω| := by ring
        _ = C_ibp * T ^ (45 / 256 : ℝ) * (k₁ * k₂) ^ (-(1 / 2 : ℝ)) / |ω| := by
            rw [hprod_k]; ring
  -- 2. Reindex over `p ∈ truncPairs T` into `RiemannZeta.exists_coarse_offDiag_sum_bounds`.
  set X_0 : ℝ := T ^ (21 / 16 : ℝ)
  have hX0_ge10 : 10 ≤ X_0 := by
    have h1 : T ^ (1 : ℝ) ≤ X_0 := Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num)
    rw [Real.rpow_one] at h1; linarith
  have hX0_pos : 0 < X_0 := by linarith
  let G_c : ℕ × ℕ → ℝ := fun r ↦
    if r.1 < r.2 then
      (((r.1 : ℝ) + 1) * ((r.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
        min 1 ((X_0 / (((r.1 : ℝ) + 1) * ((r.2 : ℝ) + 1))) ^ 2) /
        Real.log (((r.2 : ℝ) + 1) / ((r.1 : ℝ) + 1))
    else 0
  have hrow_q : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q,
      (∑ p ∈ truncPairs T, ∫ t in T₁..T₂, (mollifiedOffDiagTerm X δ t q₁ q₂ p).re) ≤
        (2 * C_ibp * C_coarse) * T ^ (45 / 256 : ℝ) * (X_0 ^ (1 / 2 : ℝ) * Real.log X_0) := by
    intro q₁ hq₁ q₂ hq₂
    set N₁ : ℕ := ∏ r ∈ q₁, r
    set N₂ : ℕ := ∏ r ∈ q₂, r
    have hN₁_pos : 0 < N₁ := prod_pos_of_forall_prime (mem_selbergPrimeSets_iff.mp hq₁).2.1
    have hN₂_pos : 0 < N₂ := prod_pos_of_forall_prime (mem_selbergPrimeSets_iff.mp hq₂).2.1
    have hN₁_le : (N₁ : ℝ) ≤ X :=
      (Nat.cast_le.mpr (mem_selbergPrimeSets_iff.mp hq₁).2.2).trans (Nat.floor_le (by positivity))
    have hN₂_le : (N₂ : ℝ) ≤ X :=
      (Nat.cast_le.mpr (mem_selbergPrimeSets_iff.mp hq₂).2.2).trans (Nat.floor_le (by positivity))
    let φ₁ : ℕ × ℕ → ℕ × ℕ := fun p ↦ ((p.1 + 1) * N₁ - 1, (p.2 + 1) * N₂ - 1)
    let φ₂ : ℕ × ℕ → ℕ × ℕ := fun p ↦ ((p.2 + 1) * N₂ - 1, (p.1 + 1) * N₁ - 1)
    have hφ₁_inj : Set.InjOn φ₁ (truncPairs T : Set (ℕ × ℕ)) := by
      intro a _ b _ hEq
      have h1 : (a.1 + 1) * N₁ - 1 = (b.1 + 1) * N₁ - 1 := (Prod.mk.inj hEq).1
      have h2 : (a.2 + 1) * N₂ - 1 = (b.2 + 1) * N₂ - 1 := (Prod.mk.inj hEq).2
      have ha1 : 1 ≤ (a.1 + 1) * N₁ := Nat.mul_pos (Nat.succ_pos _) hN₁_pos
      have hb1 : 1 ≤ (b.1 + 1) * N₁ := Nat.mul_pos (Nat.succ_pos _) hN₁_pos
      have ha2 : 1 ≤ (a.2 + 1) * N₂ := Nat.mul_pos (Nat.succ_pos _) hN₂_pos
      have hb2 : 1 ≤ (b.2 + 1) * N₂ := Nat.mul_pos (Nat.succ_pos _) hN₂_pos
      have hm1 := Nat.mul_right_cancel hN₁_pos (by omega : (a.1 + 1) * N₁ = (b.1 + 1) * N₁)
      have hm2 := Nat.mul_right_cancel hN₂_pos (by omega : (a.2 + 1) * N₂ = (b.2 + 1) * N₂)
      exact Prod.ext (by omega) (by omega)
    have hφ₂_inj : Set.InjOn φ₂ (truncPairs T : Set (ℕ × ℕ)) := by
      intro a _ b _ hEq
      have h1 : (a.2 + 1) * N₂ - 1 = (b.2 + 1) * N₂ - 1 := (Prod.mk.inj hEq).1
      have h2 : (a.1 + 1) * N₁ - 1 = (b.1 + 1) * N₁ - 1 := (Prod.mk.inj hEq).2
      have ha1 : 1 ≤ (a.1 + 1) * N₁ := Nat.mul_pos (Nat.succ_pos _) hN₁_pos
      have hb1 : 1 ≤ (b.1 + 1) * N₁ := Nat.mul_pos (Nat.succ_pos _) hN₁_pos
      have ha2 : 1 ≤ (a.2 + 1) * N₂ := Nat.mul_pos (Nat.succ_pos _) hN₂_pos
      have hb2 : 1 ≤ (b.2 + 1) * N₂ := Nat.mul_pos (Nat.succ_pos _) hN₂_pos
      have hm1 := Nat.mul_right_cancel hN₁_pos (by omega : (a.1 + 1) * N₁ = (b.1 + 1) * N₁)
      have hm2 := Nat.mul_right_cancel hN₂_pos (by omega : (a.2 + 1) * N₂ = (b.2 + 1) * N₂)
      exact Prod.ext (by omega) (by omega)
    have hpt_G : ∀ p ∈ truncPairs T,
        (if (p.1 + 1) * N₁ = (p.2 + 1) * N₂ then 0
         else C_ibp * T ^ (45 / 256 : ℝ) *
           ((((p.1 : ℝ) + 1) * (N₁ : ℝ)) * (((p.2 : ℝ) + 1) * (N₂ : ℝ))) ^ (-(1 / 2 : ℝ)) /
           |Real.log ((((p.2 : ℝ) + 1) * (N₂ : ℝ)) / (((p.1 : ℝ) + 1) * (N₁ : ℝ)))|) =
        (C_ibp * T ^ (45 / 256 : ℝ)) * (G_c (φ₁ p) + G_c (φ₂ p)) := by
      intro p hp
      have hc1_pos : 1 ≤ (p.1 + 1) * N₁ := Nat.mul_pos (Nat.succ_pos _) hN₁_pos
      have hc2_pos : 1 ≤ (p.2 + 1) * N₂ := Nat.mul_pos (Nat.succ_pos _) hN₂_pos
      have hv1 : (((p.1 + 1) * N₁ - 1 : ℕ) : ℝ) + 1 = ((p.1 : ℝ) + 1) * (N₁ : ℝ) := by
        have h : (((p.1 + 1) * N₁ - 1 : ℕ) : ℝ) + 1 = (((p.1 + 1) * N₁ - 1 + 1 : ℕ) : ℝ) := by
          push_cast; rfl
        rw [h, Nat.sub_add_cancel hc1_pos]; push_cast; ring
      have hv2 : (((p.2 + 1) * N₂ - 1 : ℕ) : ℝ) + 1 = ((p.2 : ℝ) + 1) * (N₂ : ℝ) := by
        have h : (((p.2 + 1) * N₂ - 1 : ℕ) : ℝ) + 1 = (((p.2 + 1) * N₂ - 1 + 1 : ℕ) : ℝ) := by
          push_cast; rfl
        rw [h, Nat.sub_add_cancel hc2_pos]; push_cast; ring
      set k₁ : ℝ := ((p.1 : ℝ) + 1) * (N₁ : ℝ)
      set k₂ : ℝ := ((p.2 : ℝ) + 1) * (N₂ : ℝ)
      have hk₁_pos : 0 < k₁ := by dsimp [k₁]; exact_mod_cast hc1_pos
      have hk₂_pos : 0 < k₂ := by dsimp [k₂]; exact_mod_cast hc2_pos
      have hk_prod_le : k₁ * k₂ ≤ X_0 := by
        have hm_le : ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ≤ T ^ (5 / 4 : ℝ) := by
          have h1 : (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) ≤ (⌊T ^ (5 / 4 : ℝ)⌋₊ : ℝ) :=
            Nat.cast_le.mpr (Finset.mem_filter.mp hp).2
          exact (by push_cast at h1; exact h1 : _ ≤ _).trans (Nat.floor_le (by positivity))
        have hN_le : (N₁ : ℝ) * (N₂ : ℝ) ≤ T ^ (1 / 16 : ℝ) := by
          calc (N₁ : ℝ) * (N₂ : ℝ) ≤ X * X :=
                mul_le_mul hN₁_le hN₂_le (Nat.cast_nonneg _) (by positivity)
            _ = T ^ (1 / 16 : ℝ) := by
                dsimp only [X]; rw [← Real.rpow_add hT_pos]; norm_num
        calc k₁ * k₂ = (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) * ((N₁ : ℝ) * (N₂ : ℝ)) := by
              dsimp [k₁, k₂]; ring
          _ ≤ T ^ (5 / 4 : ℝ) * T ^ (1 / 16 : ℝ) :=
              mul_le_mul hm_le hN_le (by positivity) (by positivity)
          _ = X_0 := by dsimp only [X_0]; rw [← Real.rpow_add hT_pos]; norm_num
      have hmin1 : min 1 ((X_0 / (k₁ * k₂)) ^ 2) = 1 :=
        min_eq_left (one_le_pow₀ ((one_le_div (mul_pos hk₁_pos hk₂_pos)).mpr hk_prod_le))
      have hmin2 : min 1 ((X_0 / (k₂ * k₁)) ^ 2) = 1 := by rw [mul_comm k₂ k₁]; exact hmin1
      dsimp only [G_c, φ₁, φ₂]
      rw [hv1, hv2]
      rcases lt_trichotomy ((p.1 + 1) * N₁) ((p.2 + 1) * N₂) with hlt | hEq | hgt
      · have hne : (p.1 + 1) * N₁ ≠ (p.2 + 1) * N₂ := hlt.ne
        have hlt1 : (p.1 + 1) * N₁ - 1 < (p.2 + 1) * N₂ - 1 := by omega
        have hnlt2 : ¬ ((p.2 + 1) * N₂ - 1 < (p.1 + 1) * N₁ - 1) := by omega
        have hk_lt : k₁ < k₂ := by dsimp [k₁, k₂]; exact_mod_cast hlt
        have hlog_pos : 0 < Real.log (k₂ / k₁) := Real.log_pos ((one_lt_div hk₁_pos).mpr hk_lt)
        simp only [hne, hlt1, hnlt2, ↓reduceIte]
        rw [hmin1, abs_of_pos hlog_pos]
        ring
      · simp [hEq]
      · have hne : (p.1 + 1) * N₁ ≠ (p.2 + 1) * N₂ := hgt.ne'
        have hnlt1 : ¬ ((p.1 + 1) * N₁ - 1 < (p.2 + 1) * N₂ - 1) := by omega
        have hlt2 : (p.2 + 1) * N₂ - 1 < (p.1 + 1) * N₁ - 1 := by omega
        have hk_lt : k₂ < k₁ := by dsimp [k₁, k₂]; exact_mod_cast hgt
        have hlog_pos : 0 < Real.log (k₁ / k₂) := Real.log_pos ((one_lt_div hk₂_pos).mpr hk_lt)
        have hlog_neg : Real.log (k₂ / k₁) = -Real.log (k₁ / k₂) := by
          rw [Real.log_div hk₂_pos.ne' hk₁_pos.ne', Real.log_div hk₁_pos.ne' hk₂_pos.ne']; ring
        simp only [hne, hnlt1, hlt2, ↓reduceIte]
        rw [hmin2, hlog_neg, abs_neg, abs_of_pos hlog_pos, mul_comm k₂ k₁]
        ring
    have hle1 := Finset.sum_le_sum fun p hp ↦ hsingle q₁ hq₁ q₂ hq₂ p hp
    have heq_G : (∑ p ∈ truncPairs T,
        if (p.1 + 1) * N₁ = (p.2 + 1) * N₂ then 0
        else C_ibp * T ^ (45 / 256 : ℝ) *
          ((((p.1 : ℝ) + 1) * (N₁ : ℝ)) * (((p.2 : ℝ) + 1) * (N₂ : ℝ))) ^ (-(1 / 2 : ℝ)) /
          |Real.log ((((p.2 : ℝ) + 1) * (N₂ : ℝ)) / (((p.1 : ℝ) + 1) * (N₁ : ℝ)))|) =
        (C_ibp * T ^ (45 / 256 : ℝ)) *
          ((∑ p ∈ truncPairs T, G_c (φ₁ p)) + ∑ p ∈ truncPairs T, G_c (φ₂ p)) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [hpt_G p hp, mul_add]
    have himg1 : (∑ r ∈ (truncPairs T).image φ₁, G_c r) = ∑ p ∈ truncPairs T, G_c (φ₁ p) :=
      Finset.sum_image hφ₁_inj
    have himg2 : (∑ r ∈ (truncPairs T).image φ₂, G_c r) = ∑ p ∈ truncPairs T, G_c (φ₂ p) :=
      Finset.sum_image hφ₂_inj
    have hc1 := (hcoarse X_0 hX0_ge10 ((truncPairs T).image φ₁)).1
    have hc2 := (hcoarse X_0 hX0_ge10 ((truncPairs T).image φ₂)).1
    change _ ≤ _ at hc1 hc2
    rw [himg1] at hc1
    rw [himg2] at hc2
    refine hle1.trans ?_
    dsimp only [N₁, N₂] at heq_G
    rw [heq_G]
    calc (C_ibp * T ^ (45 / 256 : ℝ)) *
          ((∑ p ∈ truncPairs T, G_c (φ₁ p)) + ∑ p ∈ truncPairs T, G_c (φ₂ p))
        ≤ (C_ibp * T ^ (45 / 256 : ℝ)) *
            (C_coarse * (X_0 ^ (1 / 2 : ℝ) * Real.log X_0) +
              C_coarse * (X_0 ^ (1 / 2 : ℝ) * Real.log X_0)) :=
          mul_le_mul_of_nonneg_left (add_le_add hc1 hc2) (by positivity)
      _ = (2 * C_ibp * C_coarse) * T ^ (45 / 256 : ℝ) * (X_0 ^ (1 / 2 : ℝ) * Real.log X_0) := by
          ring
  -- 3. Sum over `q₁, q₂ ∈ Q` and simplify powers of `T`.
  have hsum_Q := Finset.sum_le_sum fun q₁ hq₁ ↦
    Finset.sum_le_sum fun q₂ hq₂ ↦ hrow_q q₁ hq₁ q₂ hq₂
  simp_rw [Finset.sum_const, nsmul_eq_mul] at hsum_Q
  have hcard : (Q.card : ℝ) ≤ X := card_selbergPrimeSets_le (by positivity)
  have hQ2 : (Q.card : ℝ) * (Q.card : ℝ) ≤ X ^ 2 := by
    rw [sq]; exact mul_le_mul hcard hcard (Nat.cast_nonneg _) (by positivity)
  have hlog_X0 : Real.log X_0 = (21 / 16) * Real.log T := by
    dsimp only [X_0]; rw [Real.log_rpow hT_pos]
  have hlogT_rpow : Real.log T ≤ (256 / 11) * T ^ (11 / 256 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hT_pos (11 / 256 : ℝ))
    rw [Real.log_rpow hT_pos] at h1
    linarith
  have hT_exp_alg : X ^ 2 * T ^ (45 / 256 : ℝ) * X_0 ^ (1 / 2 : ℝ) * T ^ (11 / 256 : ℝ) =
      T ^ (15 / 16 : ℝ) := by
    dsimp only [X, X_0]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hT_pos.le, ← Real.rpow_mul hT_pos.le,
      ← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]
    norm_num
  refine hsum_Q.trans ?_
  calc (Q.card : ℝ) * ((Q.card : ℝ) *
        ((2 * C_ibp * C_coarse) * T ^ (45 / 256 : ℝ) * (X_0 ^ (1 / 2 : ℝ) * Real.log X_0)))
      = (2 * C_ibp * C_coarse) * (((Q.card : ℝ) * (Q.card : ℝ)) *
          (T ^ (45 / 256 : ℝ) * X_0 ^ (1 / 2 : ℝ) * Real.log X_0)) := by ring
    _ ≤ (2 * C_ibp * C_coarse) * (X ^ 2 *
          (T ^ (45 / 256 : ℝ) * X_0 ^ (1 / 2 : ℝ) *
            ((21 / 16) * ((256 / 11) * T ^ (11 / 256 : ℝ))))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul hQ2 ?_ ?_ (by positivity)) (by positivity)
        · rw [hlog_X0]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlogT_rpow (by norm_num)) (by positivity)
        · rw [hlog_X0]
          exact mul_nonneg (by positivity) (mul_nonneg (by norm_num) (Real.log_nonneg hT_ge1))
    _ = (2 * C_ibp * C_coarse * (21 / 16) * (256 / 11)) *
          (X ^ 2 * T ^ (45 / 256 : ℝ) * X_0 ^ (1 / 2 : ℝ) * T ^ (11 / 256 : ℝ)) := by ring
    _ ≤ C_off * T ^ (15 / 16 : ℝ) := by
        rw [hT_exp_alg]
        exact mul_le_mul_of_nonneg_right (by dsimp [C_off]; linarith) (by positivity)

/-! ### 4. Master Shifted-Line Mollified Mean-Square Theorem -/

/-- **Mollified mean-square upper bound on shifted dyadic intervals**:
for `T ≥ exp 200`, `δ ∈ (16 / log T, (9 / 2) * log (log T) / log T)`, `T₁ ∈ [T - 1, T]`, and
`T₂ ∈ [2 * T, 2 * T + 1]`, setting `X := T ^ (1 / 32)`,
`∫ t in T₁..T₂, ‖ζ((1/2 + δ) + it) * M_X((1/2 + δ) + it)‖ ^ 2 ≤
(T₂ - T₁) + C_ms * T * X ^ (-2 * δ)`. -/
theorem exists_mollified_zeta_mean_square_le :
    ∃ C_ms : ℝ, 0 < C_ms ∧
      ∀ T : ℝ, Real.exp 200 ≤ T →
        ∀ δ ∈ Set.Ioo (16 / Real.log T) ((9 / 2) * Real.log (Real.log T) / Real.log T),
          ∀ T₁ ∈ Set.Icc (T - 1) T, ∀ T₂ ∈ Set.Icc (2 * T) (2 * T + 1),
            (∫ t in T₁..T₂,
              ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
                selbergMollifierPoly (T ^ (1 / 32 : ℝ)) δ
                  (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
              (T₂ - T₁) + C_ms * T * (T ^ (1 / 32 : ℝ)) ^ (-2 * δ) := by
  obtain ⟨C_pt, hC_pt, hpt⟩ := exists_mollified_zeta_sq_pointwise_le
  obtain ⟨C_tl, hC_tl, htl⟩ := exists_offDiag_tail_le
  obtain ⟨C_off, hC_off, hoff⟩ := exists_offDiag_fin_integral_le
  let C_ms : ℝ := 8 + 2 * C_tl + 8 * C_pt + C_off + 1
  refine ⟨C_ms, by positivity, fun T hT δ hδ T₁ hT₁ T₂ hT₂ ↦ ?_⟩
  obtain ⟨hT_10000, _, hX_ge4, hδ0, hδ_hi, hXδ_half, hXδ_lb⟩ := collar_param_bounds hT hδ
  have hT_pos : 0 < T := by linarith
  have hT_ge1 : 1 ≤ T := by linarith
  have hδ_sixth : δ ≤ 1 / 6 := by linarith
  have hT₁_ge : T / 2 ≤ T₁ := by linarith [hT₁.1]
  have hT₁_pos : 0 < T₁ := by linarith
  have hT₁₂ : T₁ ≤ T₂ := by linarith [hT₁.2, hT₂.1]
  have hlen_nn : 0 ≤ T₂ - T₁ := sub_nonneg.mpr hT₁₂
  have hlen_le : T₂ - T₁ ≤ 2 * T := by linarith [hT₁.1, hT₂.2]
  set X : ℝ := T ^ (1 / 32 : ℝ)
  set Q := selbergPrimeSets ⌊X⌋₊
  let E_const : ℝ := 1 + 4 * X ^ (-2 * δ) + C_tl * T ^ (-(15 / 16 : ℝ)) +
    C_pt * (2 * X / T + 2 * X ^ 2 * T ^ (-(3 / 8 : ℝ)))
  let F_lhs : ℝ → ℝ := fun t ↦
    ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
      selbergMollifierPoly X δ (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
  let F_rhs : ℝ → ℝ := fun t ↦
    E_const + ∑ q₁ ∈ Q, ∑ q₂ ∈ Q, ∑ p ∈ truncPairs T,
      (mollifiedOffDiagTerm X δ t q₁ q₂ p).re
  have hpt_on : ∀ t ∈ Set.Icc T₁ T₂, F_lhs t ≤ F_rhs t := by
    intro t ht
    have ht_lo : T / 2 ≤ t := hT₁_ge.trans ht.1
    have ht_hi : t ≤ 3 * T := ht.2.trans (by linarith [hT₂.2])
    have ht_200 : 200 ≤ t := by linarith
    have ht_pos : 0 < t := by linarith
    obtain ⟨hsum_t, hle_t⟩ := hpt X δ t hX_ge4 hδ0 hδ_sixth hXδ_half ht_200
    have htl_t := htl T δ t hT hδ0 hδ_hi ht_lo ht_hi hsum_t
    have herr1 : X / t ≤ 2 * X / T := by
      rw [div_le_div_iff₀ ht_pos hT_pos]
      have : X * T ≤ 2 * X * t := by
        have h := mul_le_mul_of_nonneg_left ht_lo (by positivity : 0 ≤ 2 * X)
        linarith
      linarith
    have herr2 : X ^ 2 * t ^ (-(3 / 8 : ℝ)) ≤ 2 * X ^ 2 * T ^ (-(3 / 8 : ℝ)) := by
      have hrp : t ^ (-(3 / 8 : ℝ)) ≤ 2 * T ^ (-(3 / 8 : ℝ)) := by
        calc t ^ (-(3 / 8 : ℝ))
            ≤ (T / 2) ^ (-(3 / 8 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) ht_lo (by norm_num)
          _ = (2 : ℝ) ^ (3 / 8 : ℝ) * T ^ (-(3 / 8 : ℝ)) := by
              rw [div_eq_mul_inv, Real.mul_rpow hT_pos.le (by norm_num),
                Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
          _ ≤ 2 * T ^ (-(3 / 8 : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq
                (Real.rpow_one 2)
      exact (mul_le_mul_of_nonneg_left hrp (sq_nonneg X)).trans_eq (by ring)
    have herr_c : C_pt * (X / t + X ^ 2 * t ^ (-(3 / 8 : ℝ))) ≤
        C_pt * (2 * X / T + 2 * X ^ 2 * T ^ (-(3 / 8 : ℝ))) :=
      mul_le_mul_of_nonneg_left (add_le_add herr1 herr2) hC_pt.le
    dsimp only [F_lhs, F_rhs, E_const]
    linarith
  have hint_lhs : IntervalIntegrable F_lhs volume T₁ T₂ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hT₁₂]
    intro t ht
    have ht_pos : 0 < t := hT₁_pos.trans_le ht.1
    have hs1 : ((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
    have hc_z : ContinuousAt
        (fun s : ℝ ↦ riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (s : ℂ) * Complex.I)) t :=
      (differentiableAt_riemannZeta hs1).continuousAt.comp
        (f := fun s : ℝ ↦ ((1 / 2 + δ : ℝ) : ℂ) + (s : ℂ) * Complex.I) (by fun_prop)
    have hc_m : ContinuousAt
        (fun s : ℝ ↦ selbergMollifierPoly X δ (((1 / 2 + δ : ℝ) : ℂ) + (s : ℂ) * Complex.I)) t :=
      ((differentiable_selbergMollifierPoly X δ).continuous.continuousAt).comp
        (f := fun s : ℝ ↦ ((1 / 2 + δ : ℝ) : ℂ) + (s : ℂ) * Complex.I) (by fun_prop)
    exact (((hc_z.mul hc_m).norm).pow 2).continuousWithinAt
  have hint_term : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, ∀ p ∈ truncPairs T,
      IntervalIntegrable (fun t : ℝ ↦ (mollifiedOffDiagTerm X δ t q₁ q₂ p).re) volume T₁ T₂ := by
    intro q₁ _ q₂ _ p _
    refine ContinuousOn.intervalIntegrable
      ((continuous_mollifiedOffDiagTerm_re X δ q₁ q₂ p).mono ?_)
    rw [Set.uIcc_of_le hT₁₂]
    exact fun t ht ↦ hT₁_pos.trans_le ht.1
  have hint_q2 : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q,
      IntervalIntegrable
        (fun t : ℝ ↦ ∑ p ∈ truncPairs T, (mollifiedOffDiagTerm X δ t q₁ q₂ p).re)
        volume T₁ T₂ := fun q₁ hq₁ q₂ hq₂ ↦ by
    have heq : (fun t : ℝ ↦ ∑ p ∈ truncPairs T, (mollifiedOffDiagTerm X δ t q₁ q₂ p).re) =
        ∑ p ∈ truncPairs T, fun t : ℝ ↦ (mollifiedOffDiagTerm X δ t q₁ q₂ p).re := by
      ext t; simp only [Finset.sum_apply]
    rw [heq]
    exact IntervalIntegrable.sum (truncPairs T) fun p hp ↦ hint_term q₁ hq₁ q₂ hq₂ p hp
  have hint_q1 : ∀ q₁ ∈ Q,
      IntervalIntegrable
        (fun t : ℝ ↦ ∑ q₂ ∈ Q, ∑ p ∈ truncPairs T, (mollifiedOffDiagTerm X δ t q₁ q₂ p).re)
        volume T₁ T₂ := fun q₁ hq₁ ↦ by
    have heq :
        (fun t : ℝ ↦ ∑ q₂ ∈ Q, ∑ p ∈ truncPairs T, (mollifiedOffDiagTerm X δ t q₁ q₂ p).re) =
          ∑ q₂ ∈ Q, fun t : ℝ ↦ ∑ p ∈ truncPairs T, (mollifiedOffDiagTerm X δ t q₁ q₂ p).re := by
      ext t; simp only [Finset.sum_apply]
    rw [heq]
    exact IntervalIntegrable.sum Q fun q₂ hq₂ ↦ hint_q2 q₁ hq₁ q₂ hq₂
  have hint_sum : IntervalIntegrable
      (fun t : ℝ ↦ ∑ q₁ ∈ Q, ∑ q₂ ∈ Q, ∑ p ∈ truncPairs T,
        (mollifiedOffDiagTerm X δ t q₁ q₂ p).re) volume T₁ T₂ := by
    have heq :
        (fun t : ℝ ↦ ∑ q₁ ∈ Q, ∑ q₂ ∈ Q, ∑ p ∈ truncPairs T,
          (mollifiedOffDiagTerm X δ t q₁ q₂ p).re) =
          ∑ q₁ ∈ Q, fun t : ℝ ↦ ∑ q₂ ∈ Q, ∑ p ∈ truncPairs T,
            (mollifiedOffDiagTerm X δ t q₁ q₂ p).re := by
      ext t; simp only [Finset.sum_apply]
    rw [heq]
    exact IntervalIntegrable.sum Q hint_q1
  have hint_mono := intervalIntegral.integral_mono_on hT₁₂ hint_lhs
    (intervalIntegrable_const.add hint_sum) hpt_on
  rw [intervalIntegral.integral_add intervalIntegrable_const hint_sum,
    intervalIntegral.integral_const, smul_eq_mul] at hint_mono
  have hswap_sum : (∫ t in T₁..T₂, ∑ q₁ ∈ Q, ∑ q₂ ∈ Q, ∑ p ∈ truncPairs T,
        (mollifiedOffDiagTerm X δ t q₁ q₂ p).re) =
      ∑ q₁ ∈ Q, ∑ q₂ ∈ Q, ∑ p ∈ truncPairs T,
        ∫ t in T₁..T₂, (mollifiedOffDiagTerm X δ t q₁ q₂ p).re := by
    rw [intervalIntegral.integral_finsetSum hint_q1]
    refine Finset.sum_congr rfl fun q₁ hq₁ ↦ ?_
    rw [intervalIntegral.integral_finsetSum (hint_q2 q₁ hq₁)]
    exact Finset.sum_congr rfl fun q₂ hq₂ ↦
      intervalIntegral.integral_finsetSum (hint_term q₁ hq₁ q₂ hq₂)
  rw [hswap_sum] at hint_mono
  have hoff_le := hoff T δ T₁ T₂ hT hδ0 hδ_hi hT₁.1 hT₁.2 hT₂.1 hT₂.2
  have hTX_lb : T ^ (15 / 16 : ℝ) ≤ T * X ^ (-2 * δ) := by
    have h1 : T ^ (15 / 16 : ℝ) ≤ T ^ (63 / 64 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num)
    have h2 : T ^ (63 / 64 : ℝ) = T * T ^ (-(1 / 64 : ℝ)) := by
      rw [show (63 / 64 : ℝ) = 1 + (-(1 / 64 : ℝ)) by norm_num,
        Real.rpow_add hT_pos, Real.rpow_one]
    exact h1.trans (h2.trans_le (mul_le_mul_of_nonneg_left hXδ_lb hT_pos.le))
  have hmain_const : (T₂ - T₁) * E_const ≤
      (T₂ - T₁) + (8 + 2 * C_tl + 8 * C_pt) * (T * X ^ (-2 * δ)) := by
    dsimp only [E_const]
    rw [mul_add, mul_add, mul_add, mul_one]
    have hb1 : (T₂ - T₁) * (4 * X ^ (-2 * δ)) ≤ 8 * (T * X ^ (-2 * δ)) := by
      have := mul_le_mul_of_nonneg_right hlen_le (by positivity : 0 ≤ 4 * X ^ (-2 * δ))
      linarith
    have hb2 : (T₂ - T₁) * (C_tl * T ^ (-(15 / 16 : ℝ))) ≤ 2 * C_tl * (T * X ^ (-2 * δ)) := by
      have h1 : (T₂ - T₁) * (C_tl * T ^ (-(15 / 16 : ℝ))) ≤
          2 * C_tl * (T * T ^ (-(15 / 16 : ℝ))) := by
        have := mul_le_mul_of_nonneg_right hlen_le (by positivity : 0 ≤ C_tl * T ^ (-(15 / 16 : ℝ)))
        linarith
      have h2 : T * T ^ (-(15 / 16 : ℝ)) ≤ T ^ (15 / 16 : ℝ) := by
        have heq : T * T ^ (-(15 / 16 : ℝ)) = T ^ (1 / 16 : ℝ) := by
          symm
          rw [show (1 / 16 : ℝ) = 1 + (-(15 / 16 : ℝ)) by norm_num,
            Real.rpow_add hT_pos, Real.rpow_one]
        rw [heq]; exact Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num)
      exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans hTX_lb) (by positivity))
    have hb3 : (T₂ - T₁) * (C_pt * (2 * X / T + 2 * X ^ 2 * T ^ (-(3 / 8 : ℝ)))) ≤
        8 * C_pt * (T * X ^ (-2 * δ)) := by
      have h1 : (T₂ - T₁) * (C_pt * (2 * X / T + 2 * X ^ 2 * T ^ (-(3 / 8 : ℝ)))) ≤
          (2 * T) * (C_pt * (2 * X / T + 2 * X ^ 2 * T ^ (-(3 / 8 : ℝ)))) :=
        mul_le_mul_of_nonneg_right hlen_le (by positivity)
      have h2 : (2 * T) * (C_pt * (2 * X / T + 2 * X ^ 2 * T ^ (-(3 / 8 : ℝ)))) =
          4 * C_pt * X + 4 * C_pt * (X ^ 2 * T * T ^ (-(3 / 8 : ℝ))) := by
        field_simp [hT_pos.ne']; ring
      have hX_le : X ≤ T ^ (15 / 16 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num)
      have hX2_le : X ^ 2 * T * T ^ (-(3 / 8 : ℝ)) ≤ T ^ (15 / 16 : ℝ) := by
        have heq : X ^ 2 * T * T ^ (-(3 / 8 : ℝ)) = T ^ (11 / 16 : ℝ) := by
          dsimp only [X]
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hT_pos.le]
          symm
          rw [show (11 / 16 : ℝ) = (1 / 32 * (2 : ℕ) + 1) + (-(3 / 8 : ℝ)) by push_cast; norm_num,
            Real.rpow_add hT_pos, Real.rpow_add hT_pos, Real.rpow_one]
        rw [heq]; exact Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num)
      rw [h2] at h1
      have ha1 := mul_le_mul_of_nonneg_left (hX_le.trans hTX_lb) (by positivity : 0 ≤ 4 * C_pt)
      have ha2 := mul_le_mul_of_nonneg_left (hX2_le.trans hTX_lb) (by positivity : 0 ≤ 4 * C_pt)
      linarith
    linarith
  have htot : (T₂ - T₁) + (8 + 2 * C_tl + 8 * C_pt) * (T * X ^ (-2 * δ)) +
        C_off * T ^ (15 / 16 : ℝ) ≤
      (T₂ - T₁) + C_ms * T * X ^ (-2 * δ) := by
    have hc_off := mul_le_mul_of_nonneg_left hTX_lb hC_off.le
    have h1 : 0 ≤ T * X ^ (-2 * δ) := by positivity
    dsimp only [C_ms]
    linarith
  dsimp only [F_lhs] at hint_mono
  linarith

end PaperLib.LSeries
