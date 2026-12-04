module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.GaussContFract
public import Mathlib.Analysis.Real.Sqrt

import PaperLib.Algebra.ContinuedFractions.Convergence
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Algebra.ContinuedFractions.Translations
import Mathlib.Algebra.Polynomial.Eval.Defs
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Convergence of Gauss's Continued Fraction on the Worpitzky Domain and Positive Disks

This module establishes the asymptotic growth bound for the alternating contiguous sequence
`Hypergeometric.gaussCFSeq` on the full half-line `z < 1` and proves general convergence theorems
for Gauss's continued fraction `Hypergeometric.gaussRatioGCF`:

1. **Exponential asymptotic bound on `z < 1`**: `Hypergeometric.gaussCFSeq_abs_le_of_lt_one`,
   showing that for every `ε > 0` there exists `C > 0` with
   `|gaussCFSeq a b c z m| ≤ C * (2 * (1 + ε) / (1 + √(1 - z))) ^ m` for all `m : ℕ`.
2. **Worpitzky-domain convergence**: `Hypergeometric.tendsto_gaussRatioGCF_convs`, proving
   convergence of `(gaussRatioGCF a b c z).convs` to
   `Real.hypergeometricAnalytic a (b + 1) (c + 1) z / Real.hypergeometricAnalytic a b c z`
   whenever `z < 1`, `c + k ≠ 0`, `Real.hypergeometricAnalytic a b c z ≠ 0`, and
   `|gaussContFractCoeff a b c j * z| ≤ 1 / 4` for all `j ≥ 1`.
3. **Positive-radius convergence**: `Hypergeometric.exists_radius_tendsto_gaussRatioGCF_convs`,
   establishing convergence on `|z| < r` for some `0 < r ≤ 1` and all non-pole parameters.
4. **General Worpitzky witness**: `Hypergeometric.gaussRatioGCF_general_witness` at
   `(a, b, c, z) = (1, 1, 2, 1 / 2)`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped Nat

namespace Hypergeometric

/-! ### 1. Exponential Asymptotic Bound for `gaussCFSeq` on `z < 1` -/

private lemma tendsto_add_div_natCast (u v : ℝ) :
    Tendsto (fun k : ℕ ↦ (u + v * (k : ℝ)) / (k : ℝ)) atTop (𝓝 v) := by
  have h := ((tendsto_const_nhds (x := u)).div_atTop tendsto_natCast_atTop_atTop).add
    (tendsto_const_nhds (x := v))
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with k hk
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  field_simp [hk']

private lemma gamma_ratio_double_step_tendsto (b c : ℝ) :
    Tendsto (fun m : ℕ ↦
      ((c + m + 1) * (c + m)) / ((b + ((m + 1) / 2 : ℕ)) * (c - b + (m / 2 : ℕ))))
      atTop (𝓝 4) := by
  have hnum1 : Tendsto (fun m : ℕ ↦ (c + m + 1) / (m : ℝ)) atTop (𝓝 1) := by
    simpa [one_mul, add_assoc, add_comm (1 : ℝ)] using tendsto_add_div_natCast (c + 1) 1
  have hnum2 : Tendsto (fun m : ℕ ↦ (c + m) / (m : ℝ)) atTop (𝓝 1) := by
    simpa [one_mul] using tendsto_add_div_natCast c 1
  have hhalf_m : Tendsto (fun m : ℕ ↦ ((m / 2 : ℕ) : ℝ) / (m : ℝ)) atTop (𝓝 (1 / 2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun m : ℕ ↦ (1 / 2 : ℝ) - 1 / (2 * (m : ℝ))) ?_
      (tendsto_const_nhds (x := (1 / 2 : ℝ))) ?_ ?_
    · have h0 := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
      simpa using h0
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hdiv : (m : ℝ) - 1 ≤ 2 * ((m / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : m - 1 ≤ 2 * (m / 2))
      rw [div_sub_div _ _ (by norm_num) (by positivity), div_le_div_iff₀ (by positivity) hm_pos]
      nlinarith
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hdiv : 2 * ((m / 2 : ℕ) : ℝ) ≤ m := by
        exact_mod_cast (by omega : 2 * (m / 2) ≤ m)
      rw [div_le_div_iff₀ hm_pos (by norm_num)]
      linarith
  have hhalf_m1 :
      Tendsto (fun m : ℕ ↦ (((m + 1) / 2 : ℕ) : ℝ) / (m : ℝ)) atTop (𝓝 (1 / 2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds (x := (1 / 2 : ℝ)))
      (h := fun m : ℕ ↦ (1 / 2 : ℝ) + 1 / (2 * (m : ℝ))) ?_ ?_ ?_
    · have h0 := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
      simpa using h0
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hdiv : (m : ℝ) ≤ 2 * (((m + 1) / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : m ≤ 2 * ((m + 1) / 2))
      rw [div_le_div_iff₀ (by norm_num) hm_pos]
      linarith
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hdiv : 2 * (((m + 1) / 2 : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by
        exact_mod_cast (by omega : 2 * ((m + 1) / 2) ≤ m + 1)
      rw [div_add_div _ _ (by norm_num) (by positivity), div_le_div_iff₀ hm_pos (by positivity)]
      nlinarith
  have hden1 : Tendsto (fun m : ℕ ↦ (b + ((m + 1) / 2 : ℕ)) / (m : ℝ)) atTop (𝓝 (1 / 2)) := by
    have h := ((tendsto_const_nhds (x := b)).div_atTop tendsto_natCast_atTop_atTop).add hhalf_m1
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with m hm
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    field_simp [hm']
  have hden2 : Tendsto (fun m : ℕ ↦ (c - b + (m / 2 : ℕ)) / (m : ℝ)) atTop (𝓝 (1 / 2)) := by
    have h := ((tendsto_const_nhds (x := c - b)).div_atTop tendsto_natCast_atTop_atTop).add hhalf_m
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with m hm
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    field_simp [hm']
  have hq := (hnum1.mul hnum2).div (hden1.mul hden2) (by norm_num)
  rw [show (1 * 1) / ((1 / 2 : ℝ) * (1 / 2)) = 4 by norm_num] at hq
  refine hq.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with m hm
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  simp only [Pi.div_apply]
  field_simp [hm']

private lemma gamma_ratio_double_step_bound (b c : ℝ) {M₀ : ℕ}
    (hb_pos : ∀ m ≥ M₀, 0 < b + ((m + 1) / 2 : ℕ))
    (hcb_pos : ∀ m ≥ M₀, 0 < c - b + (m / 2 : ℕ))
    (hc_pos : ∀ m ≥ M₀, 0 < c + m)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ m ≥ M₀,
      Real.Gamma (c + m) / (Real.Gamma (b + ((m + 1) / 2 : ℕ)) *
        Real.Gamma (c - b + (m / 2 : ℕ))) ≤ C * (2 * (1 + ε)) ^ m := by
  let R : ℕ → ℝ := fun m ↦
    Real.Gamma (c + m) / (Real.Gamma (b + ((m + 1) / 2 : ℕ)) * Real.Gamma (c - b + (m / 2 : ℕ)))
  have h4 : 4 < (2 * (1 + ε)) ^ 2 := by nlinarith
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp ((gamma_ratio_double_step_tendsto b c).eventually
    (gt_mem_nhds h4))
  let M : ℕ := max M₀ M₁
  have hR_pos : ∀ m ≥ M₀, 0 < R m := fun m hm ↦
    div_pos (Real.Gamma_pos_of_pos (hc_pos m hm))
      (mul_pos (Real.Gamma_pos_of_pos (hb_pos m hm)) (Real.Gamma_pos_of_pos (hcb_pos m hm)))
  have hR_step : ∀ m ≥ M, R (m + 2) ≤ (2 * (1 + ε)) ^ 2 * R m := fun m hm ↦ by
    have hm₀ : m ≥ M₀ := (le_max_left M₀ M₁).trans hm
    have hm₁ : m ≥ M₁ := (le_max_right M₀ M₁).trans hm
    have hcm_pos : 0 < c + m := hc_pos m hm₀
    have hbm_pos : 0 < b + ((m + 1) / 2 : ℕ) := hb_pos m hm₀
    have hcbm_pos : 0 < c - b + (m / 2 : ℕ) := hcb_pos m hm₀
    have hcm1_pos : 0 < c + m + 1 := by linarith
    have hG_num : Real.Gamma (c + (m + 2 : ℕ)) =
        (c + m + 1) * (c + m) * Real.Gamma (c + m) := by
      rw [show c + ((m + 2 : ℕ) : ℝ) = (c + m + 1) + 1 by push_cast; ring,
        Real.Gamma_add_one hcm1_pos.ne',
        show c + (m : ℝ) + 1 = (c + m) + 1 by ring, Real.Gamma_add_one hcm_pos.ne']
      ring
    have hG_b : Real.Gamma (b + (((m + 2 + 1) / 2 : ℕ) : ℝ)) =
        (b + ((m + 1) / 2 : ℕ)) * Real.Gamma (b + ((m + 1) / 2 : ℕ)) := by
      have hdiv : (m + 2 + 1) / 2 = (m + 1) / 2 + 1 := by omega
      rw [hdiv, show b + ((((m + 1) / 2 + 1 : ℕ) : ℝ)) = (b + ((m + 1) / 2 : ℕ)) + 1 by
        push_cast; ring, Real.Gamma_add_one hbm_pos.ne']
    have hG_cb : Real.Gamma (c - b + (((m + 2) / 2 : ℕ) : ℝ)) =
        (c - b + (m / 2 : ℕ)) * Real.Gamma (c - b + (m / 2 : ℕ)) := by
      have hdiv : (m + 2) / 2 = m / 2 + 1 := by omega
      rw [hdiv, show c - b + (((m / 2 + 1 : ℕ) : ℝ)) = (c - b + (m / 2 : ℕ)) + 1 by
        push_cast; ring, Real.Gamma_add_one hcbm_pos.ne']
    have hRm_pos : 0 < R m := hR_pos m hm₀
    have hratio : R (m + 2) =
        (((c + m + 1) * (c + m)) /
          ((b + ((m + 1) / 2 : ℕ)) * (c - b + (m / 2 : ℕ)))) * R m := by
      dsimp only [R]
      rw [hG_num, hG_b, hG_cb]
      have hGb_ne := (Real.Gamma_pos_of_pos hbm_pos).ne'
      have hGcb_ne := (Real.Gamma_pos_of_pos hcbm_pos).ne'
      field_simp [hbm_pos.ne', hcbm_pos.ne', hGb_ne, hGcb_ne]
    rw [hratio]
    exact mul_le_mul_of_nonneg_right (hM₁ m hm₁).le hRm_pos.le
  let C₁ : ℝ := max (R M / (2 * (1 + ε)) ^ M) (R (M + 1) / (2 * (1 + ε)) ^ (M + 1))
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le
    (div_pos (hR_pos M (le_max_left _ _)) (pow_pos (by positivity) M)) (le_max_left _ _)
  have htail : ∀ k : ℕ, R (M + k) ≤ C₁ * (2 * (1 + ε)) ^ (M + k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | k
      · rw [add_zero]
        exact (div_le_iff₀ (pow_pos (by positivity) M)).mp (le_max_left _ _)
      · exact (div_le_iff₀ (pow_pos (by positivity) (M + 1))).mp (le_max_right _ _)
      · have ihk := ih k (by omega)
        have hstep := hR_step (M + k) (Nat.le_add_right M k)
        rw [show M + (k + 2) = (M + k) + 2 by omega, pow_add]
        calc R (M + k + 2) ≤ (2 * (1 + ε)) ^ 2 * R (M + k) := hstep
          _ ≤ (2 * (1 + ε)) ^ 2 * (C₁ * (2 * (1 + ε)) ^ (M + k)) :=
              mul_le_mul_of_nonneg_left ihk (by positivity)
          _ = C₁ * ((2 * (1 + ε)) ^ (M + k) * (2 * (1 + ε)) ^ 2) := by ring
  let prefixMax : ℝ := (Finset.range (M + 1)).sup' ⟨M₀, Finset.mem_range.mpr (by omega)⟩
    fun m ↦ R m / (2 * (1 + ε)) ^ m
  let C : ℝ := max C₁ prefixMax
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun m hm ↦ ?_⟩
  by_cases hmM : M ≤ m
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmM
    exact (htail k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hm_lt : m ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
    have hle : R m / (2 * (1 + ε)) ^ m ≤ prefixMax :=
      Finset.le_sup' (fun m ↦ R m / (2 * (1 + ε)) ^ m) hm_lt
    exact (div_le_iff₀ (pow_pos (by positivity) m)).mp (hle.trans (le_max_right _ _))

/-- Exponential asymptotic bound on `Hypergeometric.gaussCFSeq a b c z m` valid on the entire
half-line `z < 1`: for any `ε > 0`, there exists `C > 0` such that
`|gaussCFSeq a b c z m| ≤ C * (2 * (1 + ε) / (1 + √(1 - z))) ^ m` for all `m : ℕ`. -/
theorem gaussCFSeq_abs_le_of_lt_one (a b c : ℝ) {z : ℝ} (hz : z < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      |gaussCFSeq a b c z m| ≤ C * (2 * (1 + ε) / (1 + Real.sqrt (1 - z))) ^ m := by
  let s : ℝ := Real.sqrt (1 - z)
  have h1z : 0 < 1 - z := sub_pos.mpr hz
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1z
  have hs_sq : s ^ 2 = 1 - z := Real.sq_sqrt h1z.le
  have h1s_pos : 0 < 1 + s := by linarith
  have h1s_gt1 : 1 < 1 + s := by linarith
  obtain ⟨K, hK⟩ :=
    exists_nat_ge (max (max (a - b + 1) (a + b - c + 1)) ((2 * a - c + 1) / 2))
  have hK1 : max (a - b + 1) (a + b - c + 1) ≤ K := (le_max_left _ _).trans hK
  have hK_ba : 1 ≤ b - a + (K : ℝ) := by linarith [le_max_left (a - b + 1) (a + b - c + 1)]
  have hK_cba : 1 ≤ c - b - a + (K : ℝ) := by
    linarith [le_max_right (a - b + 1) (a + b - c + 1)]
  have hK_c2a : 1 ≤ c - 2 * a + 2 * (K : ℝ) := by
    linarith [le_max_right (max (a - b + 1) (a + b - c + 1)) ((2 * a - c + 1) / 2)]
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max (max ((K : ℝ) - a) (1 - b)) (1 + b - c))
  have hN1 : max ((K : ℝ) - a) (1 - b) ≤ N₀ := (le_max_left _ _).trans hN₀
  let M₀ : ℕ := 2 * N₀
  have ha_ge : ∀ m ≥ M₀, 0 ≤ a + (m / 2 : ℕ) - (K : ℝ) := fun m hm ↦ by
    have h1 : (N₀ : ℝ) ≤ (m / 2 : ℕ) := Nat.cast_le.mpr (by omega)
    linarith [le_max_left ((K : ℝ) - a) (1 - b)]
  have hb_pos : ∀ m ≥ M₀, 0 < b + ((m + 1) / 2 : ℕ) := fun m hm ↦ by
    have h1 : (N₀ : ℝ) ≤ ((m + 1) / 2 : ℕ) := Nat.cast_le.mpr (by omega)
    linarith [le_max_right ((K : ℝ) - a) (1 - b)]
  have hcb_pos : ∀ m ≥ M₀, 0 < c - b + (m / 2 : ℕ) := fun m hm ↦ by
    have h1 : (N₀ : ℝ) ≤ (m / 2 : ℕ) := Nat.cast_le.mpr (by omega)
    linarith [le_max_right (max ((K : ℝ) - a) (1 - b)) (1 + b - c)]
  have hbc_lt : ∀ m ≥ M₀, b + ((m + 1) / 2 : ℕ) < c + m := fun m hm ↦ by
    have hsplit : ((m / 2 : ℕ) : ℝ) + ((m + 1) / 2 : ℕ) = m := by
      exact_mod_cast (by omega : m / 2 + (m + 1) / 2 = m)
    linarith [hcb_pos m hm]
  have hc_pos : ∀ m ≥ M₀, 0 < c + m := fun m hm ↦ (hb_pos m hm).trans (hbc_lt m hm)
  let m₁ : ℝ := min 1 (1 - z)
  have hm₁_pos : 0 < m₁ := lt_min one_pos h1z
  let M_beta : ℝ := max
    (ProbabilityTheory.beta (b - a + K) (c - b - a + K))
    (ProbabilityTheory.beta (b - a + K + 1) (c - b - a + K))
  have hMb_pos : 0 < M_beta := lt_of_lt_of_le
    (ProbabilityTheory.beta_pos (by linarith) (by linarith)) (le_max_left _ _)
  let C_int : ℝ := m₁ ^ (-(K : ℝ)) * (1 + s) ^ (1 - 2 * a + 2 * (K : ℝ)) * M_beta
  have hC_int_pos : 0 < C_int := mul_pos (mul_pos (Real.rpow_pos_of_pos hm₁_pos _)
    (Real.rpow_pos_of_pos h1s_pos _)) hMb_pos
  have hEuler_bd : ∀ m ≥ M₀, 0 ≤ gaussCFSeq a b c z m ∧
      gaussCFSeq a b c z m ≤ C_int * ((1 + s)⁻¹) ^ m *
        (Real.Gamma (c + m) / (Real.Gamma (b + ((m + 1) / 2 : ℕ)) *
          Real.Gamma (c - b + (m / 2 : ℕ)))) := by
    intro m hm
    set am : ℝ := a + (m / 2 : ℕ)
    set bm : ℝ := b + ((m + 1) / 2 : ℕ)
    set cm : ℝ := c + m
    have hbm_pos : 0 < bm := hb_pos m hm
    have hbm_lt : bm < cm := hbc_lt m hm
    have hcm_all : ∀ n : ℕ, cm + n ≠ 0 := fun n ↦ by
      linarith [hc_pos m hm, Nat.cast_nonneg (α := ℝ) n]
    have hsymm : gaussCFSeq a b c z m = Real.hypergeometricAnalytic bm am cm z := by
      rw [gaussCFSeq_def]
      exact Real.hypergeometricAnalytic_symm am bm hcm_all hz
    rw [hsymm, Real.hypergeometricAnalytic_eq_euler_integral am hbm_pos hbm_lt hz]
    have hsplit_nat : (m / 2 : ℕ) + ((m + 1) / 2 : ℕ) = m := by omega
    have hcm_sub : cm - bm = c - b + (m / 2 : ℕ) := by
      have : ((m / 2 : ℕ) : ℝ) + ((m + 1) / 2 : ℕ) = m := by exact_mod_cast hsplit_nat
      dsimp only [bm, cm]; linarith
    have hpref_pos : 0 < Real.Gamma cm / (Real.Gamma bm * Real.Gamma (cm - bm)) :=
      div_pos (Real.Gamma_pos_of_pos (hc_pos m hm))
        (mul_pos (Real.Gamma_pos_of_pos hbm_pos) (Real.Gamma_pos_of_pos (hcm_sub ▸ hcb_pos m hm)))
    have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1,
        t ^ (bm - 1) * (1 - t) ^ (cm - bm - 1) * (1 - z * t) ^ (-am) := by
      refine intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ ?_
      have ht0 : 0 ≤ t := ht.1
      have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have h1zt : 0 ≤ 1 - z * t := by nlinarith [show 1 - z * t = (1 - t) + (1 - z) * t by ring]
      positivity
    refine ⟨mul_nonneg hpref_pos.le hnonneg, ?_⟩
    set a' : ℝ := am - (K : ℝ)
    have ha' : 0 ≤ a' := ha_ge m hm
    set u : ℝ := bm - a'
    set v : ℝ := cm - bm - a'
    have hu_cases : u = b - a + K ∨ u = b - a + K + 1 := by
      have hparity : (m + 1) / 2 = m / 2 ∨ (m + 1) / 2 = m / 2 + 1 := by omega
      rcases hparity with hpar | hpar
      · left
        have : (((m + 1) / 2 : ℕ) : ℝ) = (m / 2 : ℕ) := by exact_mod_cast hpar
        dsimp only [u, a', bm, am]; linarith
      · right
        have : (((m + 1) / 2 : ℕ) : ℝ) = (m / 2 : ℕ) + 1 := by exact_mod_cast hpar
        dsimp only [u, a', bm, am]; linarith
    have hv_eq : v = c - b - a + K := by dsimp only [v, a', am]; rw [hcm_sub]; ring
    have hu_pos : 0 < u := by rcases hu_cases with h | h <;> linarith
    have hv_pos : 0 < v := by rw [hv_eq]; linarith
    have hbeta_le : ProbabilityTheory.beta u v ≤ M_beta := by
      rw [hv_eq]
      rcases hu_cases with h | h <;> rw [h]
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hInt_L : IntervalIntegrable
        (fun t : ℝ ↦ t ^ (bm - 1) * (1 - t) ^ (cm - bm - 1) * (1 - z * t) ^ (-am))
        volume 0 1 :=
      Real.intervalIntegrable_euler_hypergeometricAnalytic am hbm_pos hbm_lt hz
    have hInt_R : IntervalIntegrable
        (fun t : ℝ ↦ (m₁ ^ (-(K : ℝ)) * (1 + s) ^ (-2 * a')) *
          (t ^ (u - 1) * (1 - t) ^ (v - 1))) volume 0 1 :=
      (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hu_pos hv_pos
        ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩).const_mul _
    have hmono : ∫ t in Set.Ioo (0 : ℝ) 1,
          t ^ (bm - 1) * (1 - t) ^ (cm - bm - 1) * (1 - z * t) ^ (-am) ≤
        ∫ t in Set.Ioo (0 : ℝ) 1,
          (m₁ ^ (-(K : ℝ)) * (1 + s) ^ (-2 * a')) * (t ^ (u - 1) * (1 - t) ^ (v - 1)) := by
      refine setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hInt_L)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hInt_R)
        measurableSet_Ioo fun t ht ↦ ?_
      have ht0 : 0 < t := ht.1
      have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
      have h1zt_eq : 1 - z * t = (1 - t) + (1 - z) * t := by ring
      have h1zt_pos : 0 < 1 - z * t := by rw [h1zt_eq]; positivity
      have hm1_le : m₁ ≤ 1 - z * t := by
        rw [h1zt_eq]
        nlinarith [min_le_left (1 : ℝ) (1 - z), min_le_right (1 : ℝ) (1 - z)]
      have hsq_id : (1 - z * t) - (1 + s) ^ 2 * t * (1 - t) = ((1 - t) - s * t) ^ 2 := by
        have hz_eq : z = 1 - s ^ 2 := by linarith
        rw [hz_eq]; ring
      have hquad_le : (1 + s) ^ 2 * t * (1 - t) ≤ 1 - z * t := by
        nlinarith [sq_nonneg ((1 - t) - s * t)]
      have hquad_pos : 0 < (1 + s) ^ 2 * t * (1 - t) :=
        mul_pos (mul_pos (sq_pos_of_pos h1s_pos) ht0) ht1
      have hrpow_split : (1 - z * t) ^ (-am) =
          (1 - z * t) ^ (-(K : ℝ)) * (1 - z * t) ^ (-a') := by
        rw [← Real.rpow_add h1zt_pos, show -(K : ℝ) + -a' = -am by dsimp only [a']; ring]
      have hrpow1 : (1 - z * t) ^ (-(K : ℝ)) ≤ m₁ ^ (-(K : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hm₁_pos hm1_le (neg_nonpos.mpr (Nat.cast_nonneg K))
      have hrpow2 : (1 - z * t) ^ (-a') ≤ ((1 + s) ^ 2 * t * (1 - t)) ^ (-a') :=
        Real.rpow_le_rpow_of_nonpos hquad_pos hquad_le (neg_nonpos.mpr ha')
      have hrpow2_eq : ((1 + s) ^ 2 * t * (1 - t)) ^ (-a') =
          (1 + s) ^ (-2 * a') * t ^ (-a') * (1 - t) ^ (-a') := by
        rw [Real.mul_rpow (by positivity) ht1.le, Real.mul_rpow (by positivity) ht0.le,
          ← Real.rpow_natCast (1 + s) 2, ← Real.rpow_mul h1s_pos.le]
        ring_nf
      have hmul_rpow : (1 - z * t) ^ (-am) ≤
          m₁ ^ (-(K : ℝ)) * (1 + s) ^ (-2 * a') * t ^ (-a') * (1 - t) ^ (-a') := by
        rw [hrpow_split]
        calc (1 - z * t) ^ (-(K : ℝ)) * (1 - z * t) ^ (-a')
            ≤ m₁ ^ (-(K : ℝ)) * (((1 + s) ^ 2 * t * (1 - t)) ^ (-a')) :=
              mul_le_mul hrpow1 hrpow2 (Real.rpow_nonneg h1zt_pos.le _)
                (Real.rpow_nonneg hm₁_pos.le _)
          _ = _ := by rw [hrpow2_eq]; ring
      have hker : 0 ≤ t ^ (bm - 1) * (1 - t) ^ (cm - bm - 1) := by positivity
      have ht_exp : t ^ (bm - 1) * t ^ (-a') = t ^ (u - 1) := by
        rw [← Real.rpow_add ht0, show bm - 1 + -a' = u - 1 by dsimp only [u]; ring]
      have h1t_exp : (1 - t) ^ (cm - bm - 1) * (1 - t) ^ (-a') = (1 - t) ^ (v - 1) := by
        rw [← Real.rpow_add ht1, show cm - bm - 1 + -a' = v - 1 by dsimp only [v]; ring]
      calc t ^ (bm - 1) * (1 - t) ^ (cm - bm - 1) * (1 - z * t) ^ (-am)
          ≤ t ^ (bm - 1) * (1 - t) ^ (cm - bm - 1) *
              (m₁ ^ (-(K : ℝ)) * (1 + s) ^ (-2 * a') * t ^ (-a') * (1 - t) ^ (-a')) :=
            mul_le_mul_of_nonneg_left hmul_rpow hker
        _ = (m₁ ^ (-(K : ℝ)) * (1 + s) ^ (-2 * a')) *
              ((t ^ (bm - 1) * t ^ (-a')) * ((1 - t) ^ (cm - bm - 1) * (1 - t) ^ (-a'))) := by
            ring
        _ = _ := by rw [ht_exp, h1t_exp]
    have hR_eval : ∫ t in (0 : ℝ)..1,
          (m₁ ^ (-(K : ℝ)) * (1 + s) ^ (-2 * a')) * (t ^ (u - 1) * (1 - t) ^ (v - 1)) =
        m₁ ^ (-(K : ℝ)) * (1 + s) ^ (-2 * a') * ProbabilityTheory.beta u v := by
      rw [intervalIntegral.integral_const_mul, TauCeti.integral_rpow_mul_one_sub_rpow hu_pos hv_pos]
    have h1s_exp : (1 + s) ^ (-2 * a') ≤
        (1 + s) ^ (1 - 2 * a + 2 * (K : ℝ)) * ((1 + s)⁻¹) ^ m := by
      have hm_div : (m : ℝ) - 1 ≤ 2 * ((m / 2 : ℕ) : ℝ) := by
        rcases m with _ | n
        · norm_num
        · rw [Nat.cast_succ, add_sub_cancel_right]
          exact_mod_cast (by omega : n ≤ 2 * ((n + 1) / 2))
      have hexp : -2 * a' ≤ (1 - 2 * a + 2 * (K : ℝ)) - m := by
        dsimp only [a', am]; linarith
      calc (1 + s) ^ (-2 * a')
          ≤ (1 + s) ^ ((1 - 2 * a + 2 * (K : ℝ)) - (m : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le h1s_gt1.le hexp
        _ = (1 + s) ^ (1 - 2 * a + 2 * (K : ℝ)) * (1 + s) ^ (-(m : ℝ)) := by
            rw [sub_eq_add_neg, Real.rpow_add h1s_pos]
        _ = (1 + s) ^ (1 - 2 * a + 2 * (K : ℝ)) * ((1 + s)⁻¹) ^ m := by
            rw [Real.rpow_neg h1s_pos.le, Real.rpow_natCast, inv_pow]
    calc Real.Gamma cm / (Real.Gamma bm * Real.Gamma (cm - bm)) *
          ∫ t in (0 : ℝ)..1, t ^ (bm - 1) * (1 - t) ^ (cm - bm - 1) * (1 - z * t) ^ (-am)
        ≤ Real.Gamma cm / (Real.Gamma bm * Real.Gamma (cm - bm)) *
            (m₁ ^ (-(K : ℝ)) * (1 + s) ^ (-2 * a') * ProbabilityTheory.beta u v) := by
          refine mul_le_mul_of_nonneg_left ?_ hpref_pos.le
          rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
            ← hR_eval, intervalIntegral.integral_of_le zero_le_one,
            setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
          exact hmono
      _ ≤ Real.Gamma cm / (Real.Gamma bm * Real.Gamma (cm - bm)) *
            (m₁ ^ (-(K : ℝ)) * ((1 + s) ^ (1 - 2 * a + 2 * (K : ℝ)) * ((1 + s)⁻¹) ^ m) *
              M_beta) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul
            (mul_le_mul_of_nonneg_left h1s_exp (Real.rpow_nonneg hm₁_pos.le _)) hbeta_le
            (ProbabilityTheory.beta_pos hu_pos hv_pos).le (by positivity)) hpref_pos.le
      _ = C_int * ((1 + s)⁻¹) ^ m *
            (Real.Gamma (c + m) / (Real.Gamma (b + ((m + 1) / 2 : ℕ)) *
              Real.Gamma (c - b + (m / 2 : ℕ)))) := by
          dsimp only [C_int]; rw [hcm_sub]; ring
  obtain ⟨C_G, hC_G_pos, hG_bd⟩ := gamma_ratio_double_step_bound b c hb_pos hcb_pos hc_pos hε
  let r : ℝ := 2 * (1 + ε) / (1 + s)
  have hr_pos : 0 < r := by positivity
  let C_tail : ℝ := C_int * C_G
  have hC_tail_pos : 0 < C_tail := mul_pos hC_int_pos hC_G_pos
  let prefixMax : ℝ :=
    (Finset.range (M₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ M₀)⟩
      fun m ↦ |gaussCFSeq a b c z m| / r ^ m
  let C : ℝ := max C_tail prefixMax
  refine ⟨C, lt_of_lt_of_le hC_tail_pos (le_max_left _ _), fun m ↦ ?_⟩
  by_cases hm : M₀ ≤ m
  · obtain ⟨hnn, hle⟩ := hEuler_bd m hm
    rw [abs_of_nonneg hnn]
    calc gaussCFSeq a b c z m
        ≤ C_int * ((1 + s)⁻¹) ^ m *
            (Real.Gamma (c + m) / (Real.Gamma (b + ((m + 1) / 2 : ℕ)) *
              Real.Gamma (c - b + (m / 2 : ℕ)))) := hle
      _ ≤ C_int * ((1 + s)⁻¹) ^ m * (C_G * (2 * (1 + ε)) ^ m) :=
          mul_le_mul_of_nonneg_left (hG_bd m hm) (by positivity)
      _ = C_tail * ((2 * (1 + ε)) ^ m * ((1 + s)⁻¹) ^ m) := by
          dsimp only [C_tail]; ring
      _ = C_tail * r ^ m := by
          dsimp only [r]; rw [div_eq_mul_inv]; simp_rw [mul_pow]
      _ ≤ C * r ^ m := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hm_mem : m ∈ Finset.range (M₀ + 1) := Finset.mem_range.mpr (by omega)
    have hle : |gaussCFSeq a b c z m| / r ^ m ≤ prefixMax :=
      Finset.le_sup' (fun m ↦ |gaussCFSeq a b c z m| / r ^ m) hm_mem
    exact (div_le_iff₀ (pow_pos hr_pos m)).mp (hle.trans (le_max_right _ _))

/-! ### 2. Worpitzky-Domain and Positive-Radius Convergence Theorems -/

private lemma gaussRatioGCF_dens_eq_worpitzky_dens (a b c z : ℝ) (n : ℕ) :
    (gaussRatioGCF a b c z).dens n =
      (⟨0, Stream'.Seq.ofStream fun k ↦
        ⟨if k = 0 then 0 else -gaussContFractCoeff a b c k * z, 1⟩⟩ : GenContFract ℝ).dens n := by
  let g1 := gaussRatioGCF a b c z
  let g2 : GenContFract ℝ := ⟨0, Stream'.Seq.ofStream fun k ↦
    ⟨if k = 0 then 0 else -gaussContFractCoeff a b c k * z, 1⟩⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp [gaussRatioGCF_def]
    · have hs0 : g1.s.get? 0 = some ⟨1, 1⟩ := by simp [g1]
      have h1 := GenContFract.first_den_eq hs0
      have h2 := GenContFract.first_den_eq (g := g2) rfl
      rw [h1, h2]; rfl
    · have hs1 : g1.s.get? (k + 1) =
          some ⟨-gaussContFractCoeff a b c (k + 1) * z, 1⟩ := by
        simp [g1]
      have hs2 : g2.s.get? (k + 1) =
          some ⟨-gaussContFractCoeff a b c (k + 1) * z, 1⟩ := by
        have h : g2.s.get? (k + 1) =
            some ⟨if k + 1 = 0 then 0 else -gaussContFractCoeff a b c (k + 1) * z, 1⟩ := rfl
        simpa only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] using h
      have h1 := GenContFract.dens_recurrence hs1 rfl rfl
      have h2 := GenContFract.dens_recurrence hs2 rfl rfl
      dsimp only at h1 h2
      rw [h1, h2, ih (k + 1) (by omega), ih k (by omega)]

/-- **Worpitzky-domain convergence of Gauss's continued fraction**: if `z < 1`, `c + k ≠ 0` for
all `k : ℕ`, `Real.hypergeometricAnalytic a b c z ≠ 0`, and
`|gaussContFractCoeff a b c j * z| ≤ 1 / 4` for all `j ≥ 1`, then `(gaussRatioGCF a b c z).convs`
converges to
`Real.hypergeometricAnalytic a (b + 1) (c + 1) z / Real.hypergeometricAnalytic a b c z`. -/
theorem tendsto_gaussRatioGCF_convs (a b : ℝ) {c : ℝ} (hc : ∀ k : ℕ, c + k ≠ 0)
    {z : ℝ} (hz : z < 1) (hF0 : Real.hypergeometricAnalytic a b c z ≠ 0)
    (hW : ∀ j : ℕ, 1 ≤ j → |gaussContFractCoeff a b c j * z| ≤ 1 / 4) :
    Tendsto (gaussRatioGCF a b c z).convs atTop
      (𝓝 (Real.hypergeometricAnalytic a (b + 1) (c + 1) z /
        Real.hypergeometricAnalytic a b c z)) := by
  let gW : GenContFract ℝ := ⟨0, Stream'.Seq.ofStream fun k ↦
    ⟨if k = 0 then 0 else -(gaussContFractCoeff a b c k * z), 1⟩⟩
  have hgW : gW.IsWorpitzky := by
    rw [GenContFract.isWorpitzky_iff]
    intro n gp hgp
    have hget : gW.s.get? n = some
        ⟨if n = 0 then 0 else -(gaussContFractCoeff a b c n * z), 1⟩ := rfl
    rw [hget, Option.some.injEq] at hgp
    subst hgp
    refine ⟨rfl, ?_⟩
    rcases n with _ | k
    · norm_num
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Real.norm_eq_abs,
        abs_neg]
      exact hW (k + 1) (by omega)
  have hdens_ne : ∀ n : ℕ, (gaussRatioGCF a b c z).dens n ≠ 0 := fun n ↦ by
    rw [gaussRatioGCF_dens_eq_worpitzky_dens]
    simpa [neg_mul] using hgW.dens_ne_zero n
  have hdens_bd : ∀ n : ℕ, 1 ≤ (2 : ℝ) ^ n * |(gaussRatioGCF a b c z).dens n| := fun n ↦ by
    rw [gaussRatioGCF_dens_eq_worpitzky_dens]
    simpa [Real.norm_eq_abs, neg_mul] using hgW.one_le_two_pow_mul_norm_dens n
  let L : ℝ := Real.hypergeometricAnalytic a (b + 1) (c + 1) z /
    Real.hypergeometricAnalytic a b c z
  have h1z : 0 < 1 - z := sub_pos.mpr hz
  have hs_pos : 0 < Real.sqrt (1 - z) := Real.sqrt_pos.mpr h1z
  let ε : ℝ := Real.sqrt (1 - z) / 2
  have hε : 0 < ε := by positivity
  obtain ⟨C, hC_pos, hCF⟩ := gaussCFSeq_abs_le_of_lt_one a b c hz hε
  let q : ℝ := (1 + ε) / (1 + Real.sqrt (1 - z))
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    rw [div_lt_one (by linarith)]
    dsimp only [ε]
    linarith
  let M : ℝ := C * (2 * q) / |Real.hypergeometricAnalytic a b c z|
  have hF0_pos : 0 < |Real.hypergeometricAnalytic a b c z| := abs_pos.mpr hF0
  have herr_bd : ∀ n : ℕ, |L - (gaussRatioGCF a b c z).convs n| ≤ M * q ^ n := fun n ↦ by
    rw [gaussRatioGCF_sub_convs a b hc hz hF0 n (hdens_ne n), abs_div, abs_mul, abs_mul]
    have hprod : |∏ j ∈ Finset.range n, gaussContFractCoeff a b c (j + 1) * z| ≤
        (1 / 4 : ℝ) ^ n := by
      rw [Finset.abs_prod]
      calc ∏ j ∈ Finset.range n, |gaussContFractCoeff a b c (j + 1) * z|
          ≤ ∏ _j ∈ Finset.range n, (1 / 4 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hW (j + 1) (by omega)
        _ = (1 / 4 : ℝ) ^ n := by simp
    have hden_inv : (|(gaussRatioGCF a b c z).dens n|)⁻¹ ≤ (2 : ℝ) ^ n := by
      have hpos : 0 < |(gaussRatioGCF a b c z).dens n| := abs_pos.mpr (hdens_ne n)
      rw [inv_le_iff_one_le_mul₀' hpos, mul_comm]
      exact hdens_bd n
    have hseq : |gaussCFSeq a b c z (n + 1)| ≤ C * (2 * q) * (2 : ℝ) ^ n * q ^ n := by
      have h := hCF (n + 1)
      have hq_eq : 2 * (1 + ε) / (1 + Real.sqrt (1 - z)) = 2 * q := by dsimp only [q]; ring
      rw [hq_eq, pow_succ, mul_pow] at h
      linarith [h]
    calc (|∏ j ∈ Finset.range n, gaussContFractCoeff a b c (j + 1) * z| *
            |gaussCFSeq a b c z (n + 1)|) /
          (|Real.hypergeometricAnalytic a b c z| * |(gaussRatioGCF a b c z).dens n|)
        = (|∏ j ∈ Finset.range n, gaussContFractCoeff a b c (j + 1) * z| *
            (|(gaussRatioGCF a b c z).dens n|)⁻¹) *
            (|gaussCFSeq a b c z (n + 1)| / |Real.hypergeometricAnalytic a b c z|) := by
          rw [div_eq_mul_inv, mul_inv]; ring
      _ ≤ ((1 / 4 : ℝ) ^ n * (2 : ℝ) ^ n) *
            ((C * (2 * q) * (2 : ℝ) ^ n * q ^ n) / |Real.hypergeometricAnalytic a b c z|) := by
          refine mul_le_mul (mul_le_mul hprod hden_inv (by positivity) (by positivity))
            (div_le_div_of_nonneg_right hseq hF0_pos.le) (by positivity) (by positivity)
      _ = M * q ^ n := by
          dsimp only [M]
          have hpow : (1 / 4 : ℝ) ^ n * (2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by
            rw [← mul_pow, ← mul_pow]; norm_num
          calc ((1 / 4 : ℝ) ^ n * (2 : ℝ) ^ n) *
                ((C * (2 * q) * (2 : ℝ) ^ n * q ^ n) / |Real.hypergeometricAnalytic a b c z|)
              = ((1 / 4 : ℝ) ^ n * (2 : ℝ) ^ n * (2 : ℝ) ^ n) *
                  (C * (2 * q) / |Real.hypergeometricAnalytic a b c z| * q ^ n) := by ring
            _ = _ := by rw [hpow, one_mul]
  have hzero : Tendsto (fun n : ℕ ↦ L - (gaussRatioGCF a b c z).convs n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hq_tend : Tendsto (fun n : ℕ ↦ M * q ^ n) atTop (𝓝 (M * 0)) :=
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
    rw [mul_zero] at hq_tend
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hq_tend
      (fun _ ↦ norm_nonneg _) (fun n ↦ by simpa [Real.norm_eq_abs] using herr_bd n)
  have hconv : Tendsto (fun n : ℕ ↦ L - (L - (gaussRatioGCF a b c z).convs n))
      atTop (𝓝 (L - 0)) := tendsto_const_nhds.sub hzero
  simpa only [sub_sub_cancel, sub_zero] using hconv

private lemma tendsto_gaussContFractCoeff_even (a b c : ℝ) :
    Tendsto (fun k : ℕ ↦ gaussContFractCoeff a b c (2 * k)) atTop (𝓝 (1 / 4)) := by
  have ha1 : Tendsto (fun k : ℕ ↦ (b + k) / (k : ℝ)) atTop (𝓝 1) := by
    simpa [one_mul] using tendsto_add_div_natCast b 1
  have ha2 : Tendsto (fun k : ℕ ↦ (c - a + k) / (k : ℝ)) atTop (𝓝 1) := by
    simpa [one_mul] using tendsto_add_div_natCast (c - a) 1
  have hb1 : Tendsto (fun k : ℕ ↦ (c + 2 * (k : ℝ) - 1) / (k : ℝ)) atTop (𝓝 2) := by
    simpa [sub_add_eq_add_sub] using tendsto_add_div_natCast (c - 1) 2
  have hb2 : Tendsto (fun k : ℕ ↦ (c + 2 * (k : ℝ)) / (k : ℝ)) atTop (𝓝 2) :=
    tendsto_add_div_natCast c 2
  have hq := (ha1.mul ha2).div (hb1.mul hb2) (by norm_num)
  rw [show (1 * 1 : ℝ) / (2 * 2) = 1 / 4 by norm_num] at hq
  refine hq.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with k hk
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [gaussContFractCoeff_two_mul]
  simp only [Pi.div_apply]
  field_simp [hk']

private lemma tendsto_gaussContFractCoeff_odd (a b c : ℝ) :
    Tendsto (fun k : ℕ ↦ gaussContFractCoeff a b c (2 * k + 1)) atTop (𝓝 (1 / 4)) := by
  have ha1 : Tendsto (fun k : ℕ ↦ (a + k) / (k : ℝ)) atTop (𝓝 1) := by
    simpa [one_mul] using tendsto_add_div_natCast a 1
  have ha2 : Tendsto (fun k : ℕ ↦ (c - b + k) / (k : ℝ)) atTop (𝓝 1) := by
    simpa [one_mul] using tendsto_add_div_natCast (c - b) 1
  have hb1 : Tendsto (fun k : ℕ ↦ (c + 2 * (k : ℝ)) / (k : ℝ)) atTop (𝓝 2) :=
    tendsto_add_div_natCast c 2
  have hb2 : Tendsto (fun k : ℕ ↦ (c + 2 * (k : ℝ) + 1) / (k : ℝ)) atTop (𝓝 2) := by
    simpa [add_assoc, add_comm (1 : ℝ)] using tendsto_add_div_natCast (c + 1) 2
  have hq := (ha1.mul ha2).div (hb1.mul hb2) (by norm_num)
  rw [show (1 * 1 : ℝ) / (2 * 2) = 1 / 4 by norm_num] at hq
  refine hq.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with k hk
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [gaussContFractCoeff_two_mul_add_one]
  simp only [Pi.div_apply]
  field_simp [hk']

private lemma exists_bound_gaussContFractCoeff (a b c : ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ j : ℕ, |gaussContFractCoeff a b c j| ≤ M := by
  obtain ⟨Ke, hKe⟩ := eventually_atTop.mp
    ((tendsto_gaussContFractCoeff_even a b c).eventually (Metric.ball_mem_nhds (1 / 4) one_pos))
  obtain ⟨Ko, hKo⟩ := eventually_atTop.mp
    ((tendsto_gaussContFractCoeff_odd a b c).eventually (Metric.ball_mem_nhds (1 / 4) one_pos))
  let N : ℕ := max (2 * Ke) (2 * Ko + 1)
  let M : ℝ := max (5 / 4 : ℝ)
    ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      fun j ↦ |gaussContFractCoeff a b c j|)
  refine ⟨M, le_trans (by norm_num) (le_max_left _ _), fun j ↦ ?_⟩
  by_cases hj : j ≤ N
  · exact (Finset.le_sup' (fun j ↦ |gaussContFractCoeff a b c j|)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_max_right _ _)
  · have hj_gt : N < j := Nat.lt_of_not_le hj
    have hball : |gaussContFractCoeff a b c j - 1 / 4| < 1 := by
      rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
      · simpa [Real.dist_eq] using hKe k (by omega)
      · simpa [Real.dist_eq] using hKo k (by omega)
    have hle : |gaussContFractCoeff a b c j| ≤ 5 / 4 := by
      have := abs_sub_abs_le_abs_sub (gaussContFractCoeff a b c j) (1 / 4)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at this
      linarith
    exact hle.trans (le_max_left _ _)

/-- **Positive-radius convergence of Gauss's continued fraction**: for any `a b : ℝ` and `c : ℝ`
with `c + k ≠ 0` (`∀ k : ℕ`), there exists `0 < r ≤ 1` such that for all `|z| < r` with
`₂F₁ a b c z ≠ 0`, `(gaussRatioGCF a b c z).convs` converges to
`₂F₁ a (b + 1) (c + 1) z / ₂F₁ a b c z`. -/
theorem exists_radius_tendsto_gaussRatioGCF_convs (a b : ℝ) {c : ℝ}
    (hc : ∀ k : ℕ, c + k ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ z : ℝ, |z| < r → ₂F₁ a b c z ≠ 0 →
      Tendsto (gaussRatioGCF a b c z).convs atTop
        (𝓝 (₂F₁ a (b + 1) (c + 1) z / ₂F₁ a b c z)) := by
  obtain ⟨M, hM1, hM⟩ := exists_bound_gaussContFractCoeff a b c
  refine ⟨1 / (4 * M), by positivity, ?_, fun z hz hF0 ↦ ?_⟩
  · rw [div_le_one (by positivity)]; linarith
  · have hz1 : |z| < 1 := hz.trans_le (by rw [div_le_one (by positivity)]; linarith)
    have hz_lt : z < 1 := (abs_lt.mp hz1).2
    have hc1 : ∀ n : ℕ, (c + 1) + n ≠ 0 := fun n ↦ by
      simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℝ)] using hc (n + 1)
    have hF0' : Real.hypergeometricAnalytic a b c z ≠ 0 := by
      rwa [Real.hypergeometricAnalytic_eq_ordinaryHypergeometric a b hc hz1]
    have hW : ∀ j : ℕ, 1 ≤ j → |gaussContFractCoeff a b c j * z| ≤ 1 / 4 := fun j _ ↦ by
      rw [abs_mul]
      calc |gaussContFractCoeff a b c j| * |z|
          ≤ M * (1 / (4 * M)) := mul_le_mul (hM j) hz.le (abs_nonneg z) (by positivity)
        _ = 1 / 4 := by field_simp [show M ≠ 0 by linarith]
    have htend := tendsto_gaussRatioGCF_convs a b hc hz_lt hF0' hW
    rwa [Real.hypergeometricAnalytic_eq_ordinaryHypergeometric a b hc hz1,
      Real.hypergeometricAnalytic_eq_ordinaryHypergeometric a (b + 1) hc1 hz1] at htend

/-! ### 3. General Worpitzky-Domain Witness -/

/-- Concrete general witness for `tendsto_gaussRatioGCF_convs` at `(a, b, c, z) = (1, 1, 2, 1 / 2)`:
all Worpitzky coefficient bounds `|gaussContFractCoeff 1 1 2 j * (1 / 2)| ≤ 1 / 4` (`1 ≤ j`) hold,
`₂F₁ 1 1 2 (1 / 2) ≠ 0`, and `(gaussRatioGCF 1 1 2 (1 / 2)).convs` converges to
`₂F₁ 1 2 3 (1 / 2) / ₂F₁ 1 1 2 (1 / 2)`. -/
theorem gaussRatioGCF_general_witness :
    (∀ j : ℕ, 1 ≤ j → |gaussContFractCoeff 1 1 2 j * (1 / 2)| ≤ 1 / 4) ∧
      ₂F₁ (1 : ℝ) 1 2 (1 / 2 : ℝ) ≠ 0 ∧
      Tendsto (gaussRatioGCF 1 1 2 (1 / 2)).convs atTop
        (𝓝 (₂F₁ (1 : ℝ) 2 3 (1 / 2 : ℝ) / ₂F₁ (1 : ℝ) 1 2 (1 / 2 : ℝ))) := by
  have hc : ∀ k : ℕ, (2 : ℝ) + k ≠ 0 := fun k ↦ by positivity
  have hc1 : ∀ k : ℕ, (3 : ℝ) + k ≠ 0 := fun k ↦ by positivity
  have hW : ∀ j : ℕ, 1 ≤ j → |gaussContFractCoeff 1 1 2 j * (1 / 2)| ≤ 1 / 4 := fun j hj ↦ by
    have hle : |gaussContFractCoeff 1 1 2 j| ≤ 1 / 2 := by
      rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
      · rw [gaussContFractCoeff_two_mul]
        have hk : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        have hnonneg :
            0 ≤ ((1 + (k : ℝ)) * (2 - 1 + k)) / ((2 + 2 * k - 1) * (2 + 2 * k)) := by
          have : (0 : ℝ) ≤ 2 + 2 * (k : ℝ) - 1 := by linarith
          positivity
        rw [abs_of_nonneg hnonneg, div_le_iff₀ (by
          have : (0 : ℝ) < 2 + 2 * (k : ℝ) - 1 := by linarith
          positivity)]
        nlinarith
      · rw [gaussContFractCoeff_two_mul_add_one]
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hnonneg :
            0 ≤ ((1 + (k : ℝ)) * (2 - 1 + k)) / ((2 + 2 * k) * (2 + 2 * k + 1)) := by
          positivity
        rw [abs_of_nonneg hnonneg, div_le_iff₀ (by positivity)]
        nlinarith
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hF0_pos : 1 ≤ ₂F₁ (1 : ℝ) 1 2 (1 / 2 : ℝ) := by
    have hsum := hasSum_ordinaryHypergeometric (1 : ℝ) 1 2 (z := (1 / 2 : ℝ)) (by norm_num)
    have hterm_nn :
        ∀ n : ℕ, 0 ≤ ordinaryHypergeometricCoefficient (1 : ℝ) 1 2 n * (1 / 2 : ℝ) ^ n :=
      fun n ↦ by
        simp only [ordinaryHypergeometricCoefficient]
        have hp1 : 0 ≤ (ascPochhammer ℝ n).eval (1 : ℝ) := (ascPochhammer_pos n 1 zero_lt_one).le
        have hp2 : 0 ≤ (ascPochhammer ℝ n).eval (2 : ℝ) := (ascPochhammer_pos n 2 zero_lt_two).le
        positivity
    have hle := hsum.summable.le_tsum 0 (fun n _ ↦ hterm_nn n)
    rw [hsum.tsum_eq] at hle
    simp only [ordinaryHypergeometricCoefficient, Nat.factorial_zero, Nat.cast_one, inv_one,
      ascPochhammer_zero, Polynomial.eval_one, mul_one, pow_zero] at hle
    linarith
  have hF0 : ₂F₁ (1 : ℝ) 1 2 (1 / 2 : ℝ) ≠ 0 := by linarith
  have hF0' : Real.hypergeometricAnalytic 1 1 2 (1 / 2) ≠ 0 := by
    rwa [Real.hypergeometricAnalytic_eq_ordinaryHypergeometric 1 1 hc (by norm_num)]
  have htend := tendsto_gaussRatioGCF_convs 1 1 hc (by norm_num : (1 / 2 : ℝ) < 1) hF0' hW
  rw [show (1 : ℝ) + 1 = 2 by norm_num, show (2 : ℝ) + 1 = 3 by norm_num,
    Real.hypergeometricAnalytic_eq_ordinaryHypergeometric 1 1 hc (by norm_num),
    Real.hypergeometricAnalytic_eq_ordinaryHypergeometric 1 2 hc1 (by norm_num)] at htend
  exact ⟨hW, hF0, by simpa using htend⟩

end Hypergeometric

end
