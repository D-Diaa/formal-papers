/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.HeckeLogDeriv

/-!
# Zero density, truncated partial fractions, and vertical/horizontal bounds for Hecke L-functions

Building on `HeckeLogDeriv`, this module proves:

* `logConductorHeight ψ T`: `log D_ψ + [K : ℚ] * log (|T| + 4)`.
* `tsum_heckeZeroMult_div_one_add_sq_le` and `sum_heckeZeroMult_le`: the zero-density bound
  `∑' ρ, m_ψ(ρ) / (1 + (T - ρ.im)^2) ≤ 150 * logConductorHeight ψ T` and local zero count.
* `norm_logDeriv_heckeL_sub_local_zeros_le`: truncated partial fraction on `-1/2 ≤ Re s ≤ 3`.
* `norm_logDeriv_heckeL_neg_half`: the left vertical line bound on `Re s = -1/2`.
* `exists_im_mem_Icc_norm_logDeriv_heckeL_le`: zero-avoiding horizontal segments in `[T, T + 1]`.
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain Metric NumberField NumberField.InfinitePlace Set Topology
open scoped ComplexConjugate nonZeroDivisors NumberField

namespace TauCeti.LFunctions

variable {K : Type*} [Field K] [NumberField K]

/-! ### 6. Zero density, local zero count, and truncated partial fraction -/

/-- The conductor-height parameter `log D_ψ + [K : ℚ] * log (|T| + 4)`. -/
def logConductorHeight (ψ : PrimitiveRayClassCharacter K) (T : ℝ) : ℝ :=
  Real.log (analyticConductor ψ) + (Module.finrank ℚ K : ℝ) * Real.log (|T| + 4)

theorem logConductorHeight_def (ψ : PrimitiveRayClassCharacter K) (T : ℝ) :
    logConductorHeight ψ T =
      Real.log (analyticConductor ψ) + (Module.finrank ℚ K : ℝ) * Real.log (|T| + 4) := by rfl

@[simp]
theorem logConductorHeight_inv (ψ : PrimitiveRayClassCharacter K) (T : ℝ) :
    logConductorHeight ψ⁻¹ T = logConductorHeight ψ T := by
  simp [logConductorHeight]

@[simp]
theorem logConductorHeight_neg (ψ : PrimitiveRayClassCharacter K) (T : ℝ) :
    logConductorHeight ψ (-T) = logConductorHeight ψ T := by
  simp [logConductorHeight]

theorem one_lt_logConductorHeight (ψ : PrimitiveRayClassCharacter K) (T : ℝ) :
    1 < logConductorHeight ψ T := by
  have hD : 0 ≤ Real.log (analyticConductor ψ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (analyticConductor_pos ψ))
  have hn : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) :=
    Nat.one_le_cast.mpr (Module.finrank_pos (R := ℚ) (M := K))
  have hlog : 1 < Real.log (|T| + 4) :=
    one_lt_log_four.trans_le (Real.log_le_log (by norm_num) (by linarith [abs_nonneg T]))
  unfold logConductorHeight
  nlinarith

/-- Uniform bound on `‖logDeriv (entireHeckeL ψ) (3 + I * T)‖`. -/
private theorem norm_logDeriv_entireHeckeL_three_add_I_mul_le (ψ : PrimitiveRayClassCharacter K)
    (T : ℝ) :
    ‖logDeriv (entireHeckeL ψ) ((3 : ℂ) + (T : ℂ) * I)‖ ≤ 32 * logConductorHeight ψ T := by
  set s : ℂ := (3 : ℂ) + (T : ℂ) * I
  have hs_re : s.re = 3 := by simp [s]
  have hs_im : s.im = T := by simp [s]
  have hs_ne0 : s ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [s] at this
  have hs_ne1 : s ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp [s] at this
  have hs_nat : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n hn ↦ by
    have hre := congrArg Complex.re hn
    simp only [hs_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hξ_ne : entireHeckeL ψ s ≠ 0 := entireHeckeL_ne_zero_of_one_le_re ψ (by linarith)
  rw [logDeriv_entireHeckeL_eq_logDeriv_heckeL ψ hξ_ne hs_nat (Or.inr hs_ne1)]
  have hL := norm_logDeriv_heckeL_of_three_le_re ψ (by linarith)
  have hΓ := norm_logDeriv_heckeGammaFactor_le ψ (s := s) (by linarith) (by linarith) hs_ne0
  rw [hs_im] at hΓ
  have hs_norm : (3 : ℝ) ≤ ‖s‖ := hs_re ▸ Complex.re_le_norm s
  have hs1_norm : (2 : ℝ) ≤ ‖s - 1‖ := by
    have : (s - 1).re = 2 := by simp [s]; norm_num
    exact this ▸ Complex.re_le_norm (s - 1)
  have hpole : ‖@ite ℂ (ψ = 1) (Classical.propDecidable _) (s⁻¹ + (s - 1)⁻¹) 0‖ ≤ 1 := by
    split_ifs
    · calc ‖s⁻¹ + (s - 1)⁻¹‖ ≤ ‖s‖⁻¹ + ‖s - 1‖⁻¹ := by
            simpa only [norm_inv] using norm_add_le s⁻¹ (s - 1)⁻¹
        _ ≤ 3⁻¹ + 2⁻¹ := by gcongr
        _ ≤ 1 := by norm_num
    · simp
  have hlogD_nn : 0 ≤ Real.log (analyticConductor ψ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (analyticConductor_pos ψ))
  have hlogT : 1 < Real.log (|T| + 4) :=
    one_lt_log_four.trans_le (Real.log_le_log (by norm_num) (by linarith [abs_nonneg T]))
  have hn : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) :=
    Nat.one_le_cast.mpr (Module.finrank_pos (R := ℚ) (M := K))
  have hinv_le : ‖s‖⁻¹ ≤ 1 := (inv_anti₀ (by norm_num) hs_norm).trans (by norm_num)
  have hDterm : ‖(Real.log (analyticConductor ψ) : ℂ) / 2‖ =
      Real.log (analyticConductor ψ) / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogD_nn, Complex.norm_two]
  have htri : ‖logDeriv (heckeL ψ) s +
      (@ite ℂ (ψ = 1) (Classical.propDecidable _) (s⁻¹ + (s - 1)⁻¹) 0) +
      (Real.log (analyticConductor ψ) : ℂ) / 2 + logDeriv (heckeGammaFactor ψ) s‖ ≤
      ‖logDeriv (heckeL ψ) s‖ +
      ‖@ite ℂ (ψ = 1) (Classical.propDecidable _) (s⁻¹ + (s - 1)⁻¹) 0‖ +
      ‖(Real.log (analyticConductor ψ) : ℂ) / 2‖ + ‖logDeriv (heckeGammaFactor ψ) s‖ :=
    (norm_add_le _ _).trans (by
      gcongr; exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _))
  rw [hDterm] at htri
  have hΓ' : ‖logDeriv (heckeGammaFactor ψ) s‖ ≤
      26 * ((Module.finrank ℚ K : ℝ) * Real.log (|T| + 4)) := by
    calc ‖logDeriv (heckeGammaFactor ψ) s‖
        ≤ (Module.finrank ℚ K : ℝ) * (25 * Real.log (|T| + 4) + 1) :=
          hΓ.trans (by gcongr)
      _ ≤ (Module.finrank ℚ K : ℝ) * (26 * Real.log (|T| + 4)) := by gcongr; linarith
      _ = 26 * ((Module.finrank ℚ K : ℝ) * Real.log (|T| + 4)) := by ring
  unfold logConductorHeight
  nlinarith

private theorem heckeZeroMult_div_one_add_sq_le (ψ : PrimitiveRayClassCharacter K) (T : ℝ)
    (ρ : ℂ) :
    (heckeZeroMult ψ ρ : ℝ) / (1 + (T - ρ.im) ^ 2) ≤
      (9 / 2 : ℝ) * ((heckeZeroMult ψ ρ : ℝ) * (((3 : ℂ) + (T : ℂ) * I - ρ)⁻¹).re) := by
  set s : ℂ := (3 : ℂ) + (T : ℂ) * I
  by_cases hm : heckeZeroMult ψ ρ = 0
  · rw [hm]; simp
  · have hre := re_mem_Ioo_of_heckeZeroMult_ne_zero ψ hm
    have hdiff_re : (s - ρ).re = 3 - ρ.re := by simp [s]
    have hdiff_im : (s - ρ).im = T - ρ.im := by simp [s]
    have hnormSq : Complex.normSq (s - ρ) ≤ 9 * (1 + (T - ρ.im) ^ 2) := by
      rw [Complex.normSq_apply, hdiff_re, hdiff_im]
      nlinarith
    have hpos : 0 < Complex.normSq (s - ρ) := by
      rw [Complex.normSq_apply, hdiff_re]; nlinarith
    have hinv_re : 2 / (9 * (1 + (T - ρ.im) ^ 2)) ≤ ((s - ρ)⁻¹).re := by
      rw [Complex.inv_re, hdiff_re]
      calc 2 / (9 * (1 + (T - ρ.im) ^ 2))
          ≤ (3 - ρ.re) / (9 * (1 + (T - ρ.im) ^ 2)) := by gcongr; linarith
        _ ≤ (3 - ρ.re) / Complex.normSq (s - ρ) :=
            div_le_div_of_nonneg_left (by linarith) hpos hnormSq
    have hmul := mul_le_mul_of_nonneg_left hinv_re (Nat.cast_nonneg (α := ℝ) (heckeZeroMult ψ ρ))
    have hmul' := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ 9 / 2 by norm_num)
    have hden_ne : (1 + (T - ρ.im) ^ 2 : ℝ) ≠ 0 := by positivity
    have heq : (heckeZeroMult ψ ρ : ℝ) / (1 + (T - ρ.im) ^ 2) =
        (9 / 2 : ℝ) * ((heckeZeroMult ψ ρ : ℝ) * (2 / (9 * (1 + (T - ρ.im) ^ 2)))) := by
      field_simp [hden_ne]
    exact heq.le.trans hmul'

/-- **Zero-density summability**: `ρ ↦ m_ψ(ρ) / (1 + (T - ρ.im)^2)` is summable. -/
theorem summable_heckeZeroMult_div_one_add_sq (ψ : PrimitiveRayClassCharacter K) (T : ℝ) :
    Summable (fun ρ : ℂ ↦ (heckeZeroMult ψ ρ : ℝ) / (1 + (T - ρ.im) ^ 2)) := by
  set s : ℂ := (3 : ℂ) + (T : ℂ) * I
  have hξ_ne : entireHeckeL ψ s ≠ 0 := entireHeckeL_ne_zero_of_one_le_re ψ (by simp [s])
  have hsum := (summable_heckeZeroMult_mul_re_inv_sub ψ hξ_ne).mul_left ((9 : ℝ) / 2)
  exact hsum.of_nonneg_of_le (fun _ ↦ by positivity) (heckeZeroMult_div_one_add_sq_le ψ T)

/-- **Zero-density bound**: `∑' ρ, m_ψ(ρ) / (1 + (T - ρ.im)^2) ≤ 150 * logConductorHeight ψ T`. -/
theorem tsum_heckeZeroMult_div_one_add_sq_le (ψ : PrimitiveRayClassCharacter K) (T : ℝ) :
    ∑' ρ : ℂ, (heckeZeroMult ψ ρ : ℝ) / (1 + (T - ρ.im) ^ 2) ≤ 150 * logConductorHeight ψ T := by
  set s : ℂ := (3 : ℂ) + (T : ℂ) * I
  have hξ_ne : entireHeckeL ψ s ≠ 0 := entireHeckeL_ne_zero_of_one_le_re ψ (by simp [s])
  have hsum_re := summable_heckeZeroMult_mul_re_inv_sub ψ hξ_ne
  calc ∑' ρ : ℂ, (heckeZeroMult ψ ρ : ℝ) / (1 + (T - ρ.im) ^ 2)
      ≤ ∑' ρ : ℂ, (9 / 2 : ℝ) * ((heckeZeroMult ψ ρ : ℝ) * ((s - ρ)⁻¹).re) :=
        (summable_heckeZeroMult_div_one_add_sq ψ T).tsum_le_tsum
          (heckeZeroMult_div_one_add_sq_le ψ T) (hsum_re.mul_left _)
    _ = (9 / 2 : ℝ) * ∑' ρ : ℂ, (heckeZeroMult ψ ρ : ℝ) * ((s - ρ)⁻¹).re := tsum_mul_left
    _ = (9 / 2 : ℝ) * (logDeriv (entireHeckeL ψ) s).re := by
        rw [re_logDeriv_entireHeckeL_eq_tsum ψ hξ_ne]
    _ ≤ (9 / 2 : ℝ) * ‖logDeriv (entireHeckeL ψ) s‖ := by
        gcongr; exact Complex.re_le_norm _
    _ ≤ (9 / 2 : ℝ) * (32 * logConductorHeight ψ T) := by
        gcongr; exact norm_logDeriv_entireHeckeL_three_add_I_mul_le ψ T
    _ ≤ 150 * logConductorHeight ψ T := by
        have hpos := one_lt_logConductorHeight ψ T
        linarith

/-- **Local zero count**: `∑_{|ρ.im - T| ≤ R} m_ψ(ρ) ≤ 150 * (1 + R^2) * logConductorHeight ψ T`. -/
theorem sum_heckeZeroMult_le (ψ : PrimitiveRayClassCharacter K) (T : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∑ ρ ∈ heckeZeroFinset ψ T R, (heckeZeroMult ψ ρ : ℝ) ≤
      150 * (1 + R ^ 2) * logConductorHeight ψ T := by
  have hpt : ∀ ρ ∈ heckeZeroFinset ψ T R,
      (heckeZeroMult ψ ρ : ℝ) ≤
        (1 + R ^ 2) * ((heckeZeroMult ψ ρ : ℝ) / (1 + (T - ρ.im) ^ 2)) := by
    intro ρ hρ
    have him := ((mem_heckeZeroFinset ψ T R).mp hρ).2
    have hsq : (T - ρ.im) ^ 2 ≤ R ^ 2 := by
      have : |T - ρ.im| ≤ R := by rwa [abs_sub_comm]
      nlinarith [sq_abs (T - ρ.im), abs_nonneg (T - ρ.im)]
    have hden : 1 + (T - ρ.im) ^ 2 ≤ 1 + R ^ 2 := by linarith
    have hdiv : (1 : ℝ) ≤ (1 + R ^ 2) / (1 + (T - ρ.im) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc (heckeZeroMult ψ ρ : ℝ) = (heckeZeroMult ψ ρ : ℝ) * 1 := (mul_one _).symm
      _ ≤ (heckeZeroMult ψ ρ : ℝ) * ((1 + R ^ 2) / (1 + (T - ρ.im) ^ 2)) := by gcongr
      _ = (1 + R ^ 2) * ((heckeZeroMult ψ ρ : ℝ) / (1 + (T - ρ.im) ^ 2)) := by ring
  calc ∑ ρ ∈ heckeZeroFinset ψ T R, (heckeZeroMult ψ ρ : ℝ)
      ≤ ∑ ρ ∈ heckeZeroFinset ψ T R,
          (1 + R ^ 2) * ((heckeZeroMult ψ ρ : ℝ) / (1 + (T - ρ.im) ^ 2)) :=
        Finset.sum_le_sum hpt
    _ = (1 + R ^ 2) * ∑ ρ ∈ heckeZeroFinset ψ T R,
          (heckeZeroMult ψ ρ : ℝ) / (1 + (T - ρ.im) ^ 2) := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 + R ^ 2) * ∑' ρ : ℂ, (heckeZeroMult ψ ρ : ℝ) / (1 + (T - ρ.im) ^ 2) := by
        gcongr
        exact (summable_heckeZeroMult_div_one_add_sq ψ T).sum_le_tsum _ (fun _ _ ↦ by positivity)
    _ ≤ (1 + R ^ 2) * (150 * logConductorHeight ψ T) := by
        gcongr; exact tsum_heckeZeroMult_div_one_add_sq_le ψ T
    _ = 150 * (1 + R ^ 2) * logConductorHeight ψ T := by ring

/-- **Truncated partial fraction for `logDeriv (heckeL ψ) s`** on `-1/2 ≤ Re s ≤ 3`. -/
theorem norm_logDeriv_heckeL_sub_local_zeros_le (ψ : PrimitiveRayClassCharacter K) {s : ℂ}
    (hlo : -(1 / 2 : ℝ) ≤ s.re) (hhi : s.re ≤ 3)
    (hs : entireHeckeL ψ s ≠ 0) (hs0 : s ≠ 0) (hs1 : ψ ≠ 1 ∨ s ≠ 1) :
    ‖logDeriv (heckeL ψ) s +
      (@ite ℂ (ψ = 1) (Classical.propDecidable _) (s⁻¹ + (s - 1)⁻¹) 0) -
      ∑ ρ ∈ heckeZeroFinset ψ s.im 1, (heckeZeroMult ψ ρ : ℂ) * (s - ρ)⁻¹‖ ≤
      1500 * logConductorHeight ψ s.im + (Module.finrank ℚ K : ℝ) * ‖s‖⁻¹ := by
  classical
  have hs_nat : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n hn ↦ by
    cases n with
    | zero => exact hs0 (by simpa using hn)
    | succ k =>
      have hre := congrArg Complex.re hn
      simp only [Complex.neg_re, Complex.natCast_re, Nat.cast_add, Nat.cast_one,
        Complex.add_re, Complex.one_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]
  set s₃ : ℂ := (3 : ℂ) + (s.im : ℂ) * I
  have hs₃_ne : entireHeckeL ψ s₃ ≠ 0 := entireHeckeL_ne_zero_of_one_le_re ψ (by simp [s₃])
  have hsub_ξ : logDeriv (entireHeckeL ψ) s - logDeriv (entireHeckeL ψ) s₃ =
      ∑' ρ : ℂ, (heckeZeroMult ψ ρ : ℂ) * ((s - ρ)⁻¹ - (s₃ - ρ)⁻¹) := by
    rw [logDeriv_entireHeckeL_eq_hadamard ψ hs, logDeriv_entireHeckeL_eq_hadamard ψ hs₃_ne]
    have hdiff := (summable_heckeZeroMult_hadamard_term ψ hs).tsum_sub
      (summable_heckeZeroMult_hadamard_term ψ hs₃_ne)
    rw [add_sub_add_left_eq_sub, ← hdiff]
    refine tsum_congr fun ρ ↦ ?_
    ring
  set S_loc := heckeZeroFinset ψ s.im 1
  have hsum_diff : Summable (fun ρ : ℂ ↦ (heckeZeroMult ψ ρ : ℂ) * ((s - ρ)⁻¹ - (s₃ - ρ)⁻¹)) := by
    have h := (summable_heckeZeroMult_hadamard_term ψ hs).sub
      (summable_heckeZeroMult_hadamard_term ψ hs₃_ne)
    exact h.congr fun ρ ↦ by ring
  have hsplit := hsum_diff.sum_add_tsum_compl (s := S_loc)
  have hS_split : ∑ ρ ∈ S_loc, (heckeZeroMult ψ ρ : ℂ) * ((s - ρ)⁻¹ - (s₃ - ρ)⁻¹) =
      (∑ ρ ∈ S_loc, (heckeZeroMult ψ ρ : ℂ) * (s - ρ)⁻¹) -
        ∑ ρ ∈ S_loc, (heckeZeroMult ψ ρ : ℂ) * (s₃ - ρ)⁻¹ := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  -- Express the LHS via `logDeriv ξ s₃`, `log D`, `logDeriv γ_ψ s`, `S_loc` at `s₃`, and tail.
  have hrel := logDeriv_entireHeckeL_eq_logDeriv_heckeL ψ hs hs_nat hs1
  have hlhs_eq :
      logDeriv (heckeL ψ) s +
        (@ite ℂ (ψ = 1) (Classical.propDecidable _) (s⁻¹ + (s - 1)⁻¹) 0) -
        ∑ ρ ∈ S_loc, (heckeZeroMult ψ ρ : ℂ) * (s - ρ)⁻¹ =
      logDeriv (entireHeckeL ψ) s₃ - (Real.log (analyticConductor ψ) : ℂ) / 2 -
        logDeriv (heckeGammaFactor ψ) s -
        (∑ ρ ∈ S_loc, (heckeZeroMult ψ ρ : ℂ) * (s₃ - ρ)⁻¹) +
        ∑' ρ : ((S_loc : Set ℂ)ᶜ : Set ℂ),
          (heckeZeroMult ψ ρ.1 : ℂ) * ((s - ρ.1)⁻¹ - (s₃ - ρ.1)⁻¹) := by
    linear_combination -hrel + hsub_ξ - hsplit + hS_split
  rw [hlhs_eq]
  -- Bound each of the 5 pieces.
  have h1 := norm_logDeriv_entireHeckeL_three_add_I_mul_le ψ s.im
  have hlogD_nn : 0 ≤ Real.log (analyticConductor ψ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (analyticConductor_pos ψ))
  have h2 : ‖(Real.log (analyticConductor ψ) : ℂ) / 2‖ ≤ logConductorHeight ψ s.im := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogD_nn, Complex.norm_two]
    have : 0 ≤ (Module.finrank ℚ K : ℝ) * Real.log (|s.im| + 4) := by
      have := one_lt_log_four.trans_le
        (Real.log_le_log (by norm_num) (show (4 : ℝ) ≤ |s.im| + 4 by linarith [abs_nonneg s.im]))
      positivity
    unfold logConductorHeight; linarith
  have h3 : ‖logDeriv (heckeGammaFactor ψ) s‖ ≤
      25 * logConductorHeight ψ s.im + (Module.finrank ℚ K : ℝ) * ‖s‖⁻¹ := by
    have hΓ := norm_logDeriv_heckeGammaFactor_le ψ hlo hhi hs0
    unfold logConductorHeight
    linarith
  have h4 : ‖∑ ρ ∈ S_loc, (heckeZeroMult ψ ρ : ℂ) * (s₃ - ρ)⁻¹‖ ≤
      150 * logConductorHeight ψ s.im := by
    calc ‖∑ ρ ∈ S_loc, (heckeZeroMult ψ ρ : ℂ) * (s₃ - ρ)⁻¹‖
        ≤ ∑ ρ ∈ S_loc, ‖(heckeZeroMult ψ ρ : ℂ) * (s₃ - ρ)⁻¹‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ S_loc, (1 / 2 : ℝ) * (heckeZeroMult ψ ρ : ℝ) := by
          refine Finset.sum_le_sum fun ρ hρ ↦ ?_
          have hm := ((mem_heckeZeroFinset ψ s.im 1).mp hρ).1
          have hre := re_mem_Ioo_of_heckeZeroMult_ne_zero ψ hm
          have hnorm : (2 : ℝ) ≤ ‖s₃ - ρ‖ := by
            have : (s₃ - ρ).re = 3 - ρ.re := by simp [s₃]
            linarith [Complex.re_le_norm (s₃ - ρ)]
          rw [norm_mul, Complex.norm_natCast, norm_inv]
          have hinv : ‖s₃ - ρ‖⁻¹ ≤ (1 / 2 : ℝ) := by
            have := inv_anti₀ (by norm_num) hnorm; norm_num at this ⊢; linarith
          calc (heckeZeroMult ψ ρ : ℝ) * ‖s₃ - ρ‖⁻¹
              ≤ (heckeZeroMult ψ ρ : ℝ) * (1 / 2 : ℝ) := by gcongr
            _ = (1 / 2 : ℝ) * (heckeZeroMult ψ ρ : ℝ) := by ring
      _ = (1 / 2 : ℝ) * ∑ ρ ∈ S_loc, (heckeZeroMult ψ ρ : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / 2 : ℝ) * (150 * (1 + (1 : ℝ) ^ 2) * logConductorHeight ψ s.im) := by
          gcongr; exact sum_heckeZeroMult_le ψ s.im zero_le_one
      _ = 150 * logConductorHeight ψ s.im := by ring
  have h5 : ‖∑' ρ : ((S_loc : Set ℂ)ᶜ : Set ℂ),
      (heckeZeroMult ψ ρ.1 : ℂ) * ((s - ρ.1)⁻¹ - (s₃ - ρ.1)⁻¹)‖ ≤
      1050 * logConductorHeight ψ s.im := by
    have hdom : Summable (fun ρ : ((S_loc : Set ℂ)ᶜ : Set ℂ) ↦
        7 * ((heckeZeroMult ψ ρ.1 : ℝ) / (1 + (s.im - ρ.1.im) ^ 2))) :=
      ((summable_heckeZeroMult_div_one_add_sq ψ s.im).comp_injective
        Subtype.val_injective).mul_left 7
    have hpt : ∀ ρ : ((S_loc : Set ℂ)ᶜ : Set ℂ),
        ‖(heckeZeroMult ψ ρ.1 : ℂ) * ((s - ρ.1)⁻¹ - (s₃ - ρ.1)⁻¹)‖ ≤
          7 * ((heckeZeroMult ψ ρ.1 : ℝ) / (1 + (s.im - ρ.1.im) ^ 2)) := by
      intro ρ
      by_cases hm : heckeZeroMult ψ ρ.1 = 0
      · rw [hm]; simp
      · have hgt : 1 < |ρ.1.im - s.im| := by
          by_contra hle; push Not at hle
          exact ρ.2 ((mem_heckeZeroFinset ψ s.im 1).mpr ⟨hm, hle⟩)
        have hgt' : 1 < |s.im - ρ.1.im| := by rwa [abs_sub_comm] at hgt
        have h1_pos : 0 < |s.im - ρ.1.im| := by linarith
        have hns : |s.im - ρ.1.im| ≤ ‖s - ρ.1‖ := by
          have : (s - ρ.1).im = s.im - ρ.1.im := by simp
          rw [← this]; exact Complex.abs_im_le_norm _
        have hns₃ : |s.im - ρ.1.im| ≤ ‖s₃ - ρ.1‖ := by
          have : (s₃ - ρ.1).im = s.im - ρ.1.im := by simp [s₃]
          rw [← this]; exact Complex.abs_im_le_norm _
        have hsρ_ne : s - ρ.1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le h1_pos hns)
        have hs₃ρ_ne : s₃ - ρ.1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le h1_pos hns₃)
        have hdiff_eq : (s - ρ.1)⁻¹ - (s₃ - ρ.1)⁻¹ = (s₃ - s) / ((s - ρ.1) * (s₃ - ρ.1)) := by
          field_simp [hsρ_ne, hs₃ρ_ne]
          ring
        have hs₃s_norm : ‖s₃ - s‖ ≤ 7 / 2 := by
          have heq : s₃ - s = ((3 - s.re : ℝ) : ℂ) := by
            apply Complex.ext <;> simp [s₃]
          rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
          linarith
        have hsq_pos : 0 < (s.im - ρ.1.im) ^ 2 := by
          have := sq_abs (s.im - ρ.1.im); nlinarith
        have hsq_le : 1 + (s.im - ρ.1.im) ^ 2 ≤ 2 * (s.im - ρ.1.im) ^ 2 := by
          have h1 : (1 : ℝ) ≤ (s.im - ρ.1.im) ^ 2 := by
            have := sq_abs (s.im - ρ.1.im); nlinarith
          linarith
        have hprod_ge : (s.im - ρ.1.im) ^ 2 ≤ ‖s - ρ.1‖ * ‖s₃ - ρ.1‖ := by
          calc (s.im - ρ.1.im) ^ 2 = |s.im - ρ.1.im| * |s.im - ρ.1.im| := by
                rw [← sq, sq_abs]
            _ ≤ ‖s - ρ.1‖ * ‖s₃ - ρ.1‖ := mul_le_mul hns hns₃ h1_pos.le (norm_nonneg _)
        rw [hdiff_eq, norm_mul, Complex.norm_natCast, norm_div, norm_mul]
        have hfrac : ‖s₃ - s‖ / (‖s - ρ.1‖ * ‖s₃ - ρ.1‖) ≤ 7 / (1 + (s.im - ρ.1.im) ^ 2) := by
          calc ‖s₃ - s‖ / (‖s - ρ.1‖ * ‖s₃ - ρ.1‖)
              ≤ (7 / 2) / (s.im - ρ.1.im) ^ 2 :=
                div_le_div₀ (by norm_num) hs₃s_norm hsq_pos hprod_ge
            _ = 7 / (2 * (s.im - ρ.1.im) ^ 2) := by field_simp [hsq_pos.ne']
            _ ≤ 7 / (1 + (s.im - ρ.1.im) ^ 2) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq_le
        calc (heckeZeroMult ψ ρ.1 : ℝ) * (‖s₃ - s‖ / (‖s - ρ.1‖ * ‖s₃ - ρ.1‖))
            ≤ (heckeZeroMult ψ ρ.1 : ℝ) * (7 / (1 + (s.im - ρ.1.im) ^ 2)) := by gcongr
          _ = 7 * ((heckeZeroMult ψ ρ.1 : ℝ) / (1 + (s.im - ρ.1.im) ^ 2)) := by ring
    have hsum_compl_norm : Summable (fun ρ : ((S_loc : Set ℂ)ᶜ : Set ℂ) ↦
        ‖(heckeZeroMult ψ ρ.1 : ℂ) * ((s - ρ.1)⁻¹ - (s₃ - ρ.1)⁻¹)‖) :=
      hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt
    calc ‖∑' ρ : ((S_loc : Set ℂ)ᶜ : Set ℂ),
            (heckeZeroMult ψ ρ.1 : ℂ) * ((s - ρ.1)⁻¹ - (s₃ - ρ.1)⁻¹)‖
        ≤ ∑' ρ : ((S_loc : Set ℂ)ᶜ : Set ℂ),
            ‖(heckeZeroMult ψ ρ.1 : ℂ) * ((s - ρ.1)⁻¹ - (s₃ - ρ.1)⁻¹)‖ :=
          norm_tsum_le_tsum_norm hsum_compl_norm
      _ ≤ ∑' ρ : ((S_loc : Set ℂ)ᶜ : Set ℂ),
            7 * ((heckeZeroMult ψ ρ.1 : ℝ) / (1 + (s.im - ρ.1.im) ^ 2)) :=
          hsum_compl_norm.tsum_le_tsum hpt hdom
      _ = 7 * ∑' ρ : ((S_loc : Set ℂ)ᶜ : Set ℂ),
            (heckeZeroMult ψ ρ.1 : ℝ) / (1 + (s.im - ρ.1.im) ^ 2) := tsum_mul_left
      _ ≤ 7 * ∑' ρ : ℂ, (heckeZeroMult ψ ρ : ℝ) / (1 + (s.im - ρ.im) ^ 2) := by
          gcongr
          have hsp := (summable_heckeZeroMult_div_one_add_sq ψ s.im).sum_add_tsum_compl (s := S_loc)
          have hnn : 0 ≤ ∑ ρ ∈ S_loc, (heckeZeroMult ψ ρ : ℝ) / (1 + (s.im - ρ.im) ^ 2) :=
            Finset.sum_nonneg fun _ _ ↦ by positivity
          linarith
      _ ≤ 7 * (150 * logConductorHeight ψ s.im) := by
          gcongr; exact tsum_heckeZeroMult_div_one_add_sq_le ψ s.im
      _ = 1050 * logConductorHeight ψ s.im := by ring
  have htri1 := norm_add_le
    (logDeriv (entireHeckeL ψ) s₃ - (Real.log (analyticConductor ψ) : ℂ) / 2 -
      logDeriv (heckeGammaFactor ψ) s -
      ∑ ρ ∈ S_loc, (heckeZeroMult ψ ρ : ℂ) * (s₃ - ρ)⁻¹)
    (∑' ρ : ((S_loc : Set ℂ)ᶜ : Set ℂ),
      (heckeZeroMult ψ ρ.1 : ℂ) * ((s - ρ.1)⁻¹ - (s₃ - ρ.1)⁻¹))
  have htri2 := norm_sub_le
    (logDeriv (entireHeckeL ψ) s₃ - (Real.log (analyticConductor ψ) : ℂ) / 2 -
      logDeriv (heckeGammaFactor ψ) s)
    (∑ ρ ∈ S_loc, (heckeZeroMult ψ ρ : ℂ) * (s₃ - ρ)⁻¹)
  have htri3 := norm_sub_le
    (logDeriv (entireHeckeL ψ) s₃ - (Real.log (analyticConductor ψ) : ℂ) / 2)
    (logDeriv (heckeGammaFactor ψ) s)
  have htri4 := norm_sub_le
    (logDeriv (entireHeckeL ψ) s₃) ((Real.log (analyticConductor ψ) : ℂ) / 2)
  have hpos := one_lt_logConductorHeight ψ s.im
  linarith

/-! ### 7. Left vertical line (`Re s = -1/2`) and zero-avoiding horizontal segments -/

/-- **Left vertical line bound**:
`‖logDeriv (heckeL ψ) (-1/2 + I * t)‖ ≤ 2200 * logConductorHeight ψ t`. -/
theorem norm_logDeriv_heckeL_neg_half (ψ : PrimitiveRayClassCharacter K) (t : ℝ) :
    ‖logDeriv (heckeL ψ) ((-(1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      2200 * logConductorHeight ψ t := by
  set s : ℂ := (-(1 / 2 : ℝ) : ℂ) + (t : ℂ) * I
  have hs_re : s.re = -(1 / 2 : ℝ) := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hs_ne0 : s ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [s] at this
  have hs_ne1 : s ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; simp [s] at this; norm_num at this
  have hξ_ne : entireHeckeL ψ s ≠ 0 := entireHeckeL_ne_zero_of_re_nonpos ψ (by linarith)
  have htrunc := norm_logDeriv_heckeL_sub_local_zeros_le ψ (s := s) (by linarith) (by linarith)
    hξ_ne hs_ne0 (Or.inr hs_ne1)
  rw [hs_im] at htrunc
  have hs_norm : (1 / 2 : ℝ) ≤ ‖s‖ := by
    have := Complex.abs_re_le_norm s
    rw [hs_re, abs_neg, abs_of_pos (by norm_num)] at this
    exact this
  have hs1_norm : (3 / 2 : ℝ) ≤ ‖s - 1‖ := by
    have := Complex.abs_re_le_norm (s - 1)
    have hre1 : (s - 1).re = -(3 / 2 : ℝ) := by simp [s]; norm_num
    rw [hre1, abs_neg, abs_of_pos (by norm_num)] at this
    exact this
  have hinv_le : ‖s‖⁻¹ ≤ 2 := by
    have := inv_anti₀ (by norm_num) hs_norm; norm_num at this ⊢; linarith
  have hpole : ‖@ite ℂ (ψ = 1) (Classical.propDecidable _) (s⁻¹ + (s - 1)⁻¹) 0‖ ≤ 3 := by
    split_ifs
    · calc ‖s⁻¹ + (s - 1)⁻¹‖ ≤ ‖s‖⁻¹ + ‖s - 1‖⁻¹ := by
            simpa only [norm_inv] using norm_add_le s⁻¹ (s - 1)⁻¹
        _ ≤ 2 + (3 / 2 : ℝ)⁻¹ := by gcongr
        _ ≤ 3 := by norm_num
    · simp
  have hloc : ‖∑ ρ ∈ heckeZeroFinset ψ t 1, (heckeZeroMult ψ ρ : ℂ) * (s - ρ)⁻¹‖ ≤
      600 * logConductorHeight ψ t := by
    calc ‖∑ ρ ∈ heckeZeroFinset ψ t 1, (heckeZeroMult ψ ρ : ℂ) * (s - ρ)⁻¹‖
        ≤ ∑ ρ ∈ heckeZeroFinset ψ t 1, ‖(heckeZeroMult ψ ρ : ℂ) * (s - ρ)⁻¹‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ heckeZeroFinset ψ t 1, 2 * (heckeZeroMult ψ ρ : ℝ) := by
          refine Finset.sum_le_sum fun ρ hρ ↦ ?_
          have hm := ((mem_heckeZeroFinset ψ t 1).mp hρ).1
          have hre := re_mem_Ioo_of_heckeZeroMult_ne_zero ψ hm
          have hnorm : (1 / 2 : ℝ) ≤ ‖s - ρ‖ := by
            have := Complex.abs_re_le_norm (s - ρ)
            have hsub : (s - ρ).re = -(1 / 2 : ℝ) - ρ.re := by simp [s]
            rw [hsub, abs_of_neg (by linarith)] at this
            linarith
          rw [norm_mul, Complex.norm_natCast, norm_inv]
          have hinv : ‖s - ρ‖⁻¹ ≤ 2 := by
            have := inv_anti₀ (by norm_num) hnorm; norm_num at this ⊢; linarith
          calc (heckeZeroMult ψ ρ : ℝ) * ‖s - ρ‖⁻¹
              ≤ (heckeZeroMult ψ ρ : ℝ) * 2 := by gcongr
            _ = 2 * (heckeZeroMult ψ ρ : ℝ) := by ring
      _ = 2 * ∑ ρ ∈ heckeZeroFinset ψ t 1, (heckeZeroMult ψ ρ : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (150 * (1 + (1 : ℝ) ^ 2) * logConductorHeight ψ t) := by
          gcongr; exact sum_heckeZeroMult_le ψ t zero_le_one
      _ = 600 * logConductorHeight ψ t := by ring
  have hn_le : (Module.finrank ℚ K : ℝ) ≤ logConductorHeight ψ t := by
    have hD : 0 ≤ Real.log (analyticConductor ψ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr (analyticConductor_pos ψ))
    have hlog : 1 < Real.log (|t| + 4) :=
      one_lt_log_four.trans_le
        (Real.log_le_log (by norm_num) (show (4 : ℝ) ≤ |t| + 4 by linarith [abs_nonneg t]))
    have hn : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
    unfold logConductorHeight; nlinarith
  have h1 := one_lt_logConductorHeight ψ t
  have hdecomp : logDeriv (heckeL ψ) s =
      (logDeriv (heckeL ψ) s +
        (@ite ℂ (ψ = 1) (Classical.propDecidable _) (s⁻¹ + (s - 1)⁻¹) 0) -
        ∑ ρ ∈ heckeZeroFinset ψ t 1, (heckeZeroMult ψ ρ : ℂ) * (s - ρ)⁻¹) +
      (∑ ρ ∈ heckeZeroFinset ψ t 1, (heckeZeroMult ψ ρ : ℂ) * (s - ρ)⁻¹) -
      (@ite ℂ (ψ = 1) (Classical.propDecidable _) (s⁻¹ + (s - 1)⁻¹) 0) := by ring
  have htri : ‖logDeriv (heckeL ψ) s‖ ≤
      ‖logDeriv (heckeL ψ) s +
        (@ite ℂ (ψ = 1) (Classical.propDecidable _) (s⁻¹ + (s - 1)⁻¹) 0) -
        ∑ ρ ∈ heckeZeroFinset ψ t 1, (heckeZeroMult ψ ρ : ℂ) * (s - ρ)⁻¹‖ +
      ‖∑ ρ ∈ heckeZeroFinset ψ t 1, (heckeZeroMult ψ ρ : ℂ) * (s - ρ)⁻¹‖ +
      ‖@ite ℂ (ψ = 1) (Classical.propDecidable _) (s⁻¹ + (s - 1)⁻¹) 0‖ := by
    calc ‖logDeriv (heckeL ψ) s‖
        = ‖(logDeriv (heckeL ψ) s +
            (@ite ℂ (ψ = 1) (Classical.propDecidable _) (s⁻¹ + (s - 1)⁻¹) 0) -
            ∑ ρ ∈ heckeZeroFinset ψ t 1, (heckeZeroMult ψ ρ : ℂ) * (s - ρ)⁻¹) +
          (∑ ρ ∈ heckeZeroFinset ψ t 1, (heckeZeroMult ψ ρ : ℂ) * (s - ρ)⁻¹) -
          (@ite ℂ (ψ = 1) (Classical.propDecidable _) (s⁻¹ + (s - 1)⁻¹) 0)‖ :=
            congrArg norm hdecomp
      _ ≤ ‖(logDeriv (heckeL ψ) s +
            (@ite ℂ (ψ = 1) (Classical.propDecidable _) (s⁻¹ + (s - 1)⁻¹) 0) -
            ∑ ρ ∈ heckeZeroFinset ψ t 1, (heckeZeroMult ψ ρ : ℂ) * (s - ρ)⁻¹) +
          (∑ ρ ∈ heckeZeroFinset ψ t 1, (heckeZeroMult ψ ρ : ℂ) * (s - ρ)⁻¹)‖ +
          ‖@ite ℂ (ψ = 1) (Classical.propDecidable _) (s⁻¹ + (s - 1)⁻¹) 0‖ := norm_sub_le _ _
      _ ≤ _ := by gcongr; exact norm_add_le _ _
  have hninv : (Module.finrank ℚ K : ℝ) * ‖s‖⁻¹ ≤ 2 * logConductorHeight ψ t := by
    calc (Module.finrank ℚ K : ℝ) * ‖s‖⁻¹ ≤ (Module.finrank ℚ K : ℝ) * 2 := by gcongr
      _ ≤ logConductorHeight ψ t * 2 := by gcongr
      _ = 2 * logConductorHeight ψ t := by ring
  linarith

/-- Pigeonhole on `[T, T + 1]`: given a finite set `F ⊂ ℝ`, there exists `t ∈ [T, T + 1]`
at distance at least `1 / (2 * (F.card + 1))` from every element of `F`. -/
private theorem exists_mem_Icc_avoiding_finset (T : ℝ) (F : Finset ℝ) :
    ∃ t : ℝ, T ≤ t ∧ t ≤ T + 1 ∧ ∀ y ∈ F, 1 / (2 * ((F.card : ℝ) + 1)) ≤ |t - y| := by
  classical
  set N := F.card
  set h : ℝ := 1 / ((N : ℝ) + 1)
  have hh_pos : 0 < h := by positivity
  let c : ℕ → ℝ := fun k ↦ T + ((k : ℝ) + 1 / 2) * h
  have h_exists : ∃ k ∈ Finset.range (N + 1), ∀ y ∈ F, h / 2 ≤ |c k - y| := by
    by_contra hall
    push Not at hall
    have hmap : ∀ k ∈ Finset.range (N + 1), ∃ y ∈ F, |c k - y| < h / 2 := hall
    choose g hgF hgdist using hmap
    let f : ℕ → ℝ := fun k ↦ if hk : k ∈ Finset.range (N + 1) then g k hk else 0
    have hf_maps : Set.MapsTo f (Finset.range (N + 1)) F := fun k hk ↦ by
      have hk' : k ∈ Finset.range (N + 1) := hk
      dsimp only [f]
      rw [dite_eq_left hk']
      exact hgF k hk'
    have hcard : F.card < (Finset.range (N + 1)).card := by simp [N]
    obtain ⟨i, hi, j, hj, hij, hfe⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hf_maps
    have hge : g i hi = g j hj := by
      dsimp only [f] at hfe
      rwa [dite_eq_left hi, dite_eq_left hj] at hfe
    have htri : |c i - c j| < h := by
      have h1 := hgdist i hi
      have h2 := hgdist j hj
      rw [hge] at h1
      calc |c i - c j| = |(c i - g j hj) - (c j - g j hj)| := by ring_nf
        _ ≤ |c i - g j hj| + |c j - g j hj| := abs_sub _ _
        _ < h / 2 + h / 2 := add_lt_add h1 h2
        _ = h := by ring
    have hsep : h ≤ |c i - c j| := by
      have hdiff : c i - c j = ((i : ℝ) - (j : ℝ)) * h := by dsimp [c]; ring
      rw [hdiff, abs_mul, abs_of_pos hh_pos]
      have h1 : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hlt
          rw [abs_of_neg (by linarith), neg_sub]
          have : i + 1 ≤ j := hlt
          have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast this
          linarith
        · have hji' : (j : ℝ) < (i : ℝ) := Nat.cast_lt.mpr hgt
          rw [abs_of_pos (by linarith)]
          have : j + 1 ≤ i := hgt
          have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast this
          linarith
      nlinarith
    linarith
  obtain ⟨k, hk, havoid⟩ := h_exists
  have hk_lt : k < N + 1 := Finset.mem_range.mp hk
  have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ hk_lt
  refine ⟨c k, ?_, ?_, ?_⟩
  · dsimp [c]
    have : 0 ≤ ((k : ℝ) + 1 / 2) * h := by positivity
    linarith
  · dsimp [c]
    have h1 : ((k : ℝ) + 1 / 2) * h ≤ ((N : ℝ) + 1) * h := by gcongr; linarith
    have h2 : ((N : ℝ) + 1) * h = 1 := by
      dsimp [h]; field_simp [show (N : ℝ) + 1 ≠ 0 by positivity]
    linarith
  · intro y hy
    have hhalf : h / 2 = 1 / (2 * ((N : ℝ) + 1)) := by
      dsimp [h]; field_simp [show (N : ℝ) + 1 ≠ 0 by positivity]
    exact hhalf ▸ havoid y hy

/-- **Zero-avoiding horizontal segments**: for any `T : ℝ` with `1 ≤ T` or `T ≤ -2`, there exists
`t ∈ [T, T + 1]` such that on the entire horizontal segment `-1/2 ≤ σ ≤ 3`, `entireHeckeL ψ`
does not vanish and `‖logDeriv (heckeL ψ) (σ + I * t)‖ ≤ 2000000 * (logConductorHeight ψ T) ^ 2`. -/
theorem exists_im_mem_Icc_norm_logDeriv_heckeL_le (ψ : PrimitiveRayClassCharacter K) {T : ℝ}
    (hT : 1 ≤ T ∨ T ≤ -2) :
    ∃ t : ℝ, T ≤ t ∧ t ≤ T + 1 ∧
      ∀ σ : ℝ, -(1 / 2 : ℝ) ≤ σ → σ ≤ 3 →
        entireHeckeL ψ ((σ : ℂ) + (t : ℂ) * I) ≠ 0 ∧
        ‖logDeriv (heckeL ψ) ((σ : ℂ) + (t : ℂ) * I)‖ ≤
          2000000 * (logConductorHeight ψ T) ^ 2 := by
  classical
  set S₂ := heckeZeroFinset ψ T 2
  set F : Finset ℝ := S₂.image Complex.im
  obtain ⟨t, ht_lo, ht_hi, havoid⟩ := exists_mem_Icc_avoiding_finset T F
  have hL_pos := one_lt_logConductorHeight ψ T
  have hS₂_bd : ∑ ρ ∈ S₂, (heckeZeroMult ψ ρ : ℝ) ≤ 750 * logConductorHeight ψ T := by
    have := sum_heckeZeroMult_le ψ T (R := 2) (by norm_num)
    linarith
  have hF_card : (F.card : ℝ) ≤ 750 * logConductorHeight ψ T := by
    have h1 : (F.card : ℝ) ≤ (S₂.card : ℝ) := Nat.cast_le.mpr Finset.card_image_le
    have h2 : (S₂.card : ℝ) ≤ ∑ ρ ∈ S₂, (heckeZeroMult ψ ρ : ℝ) := by
      have : (S₂.card : ℝ) = ∑ _ρ ∈ S₂, (1 : ℝ) := by simp
      rw [this]
      refine Finset.sum_le_sum fun ρ hρ ↦ ?_
      have hm := ((mem_heckeZeroFinset ψ T 2).mp hρ).1
      exact Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hm)
    linarith
  have ht_abs : 1 ≤ |t| := by
    rcases hT with h | h
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
  have hLt_le : logConductorHeight ψ t ≤ 2 * logConductorHeight ψ T := by
    have hD_nn : 0 ≤ Real.log (analyticConductor ψ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr (analyticConductor_pos ψ))
    have habs_le : |t| + 4 ≤ (|T| + 4) ^ 2 := by
      have hdiff : |t| ≤ |T| + 1 := by
        have := abs_sub_abs_le_abs_sub t T
        have h1 : |t - T| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
        linarith
      nlinarith [abs_nonneg T]
    have hlog_le : Real.log (|t| + 4) ≤ 2 * Real.log (|T| + 4) := by
      calc Real.log (|t| + 4) ≤ Real.log ((|T| + 4) ^ 2) := Real.log_le_log (by positivity) habs_le
        _ = 2 * Real.log (|T| + 4) := by rw [Real.log_pow]; norm_num
    unfold logConductorHeight
    have hn_nn : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
    nlinarith
  refine ⟨t, ht_lo, ht_hi, fun σ hσ_lo hσ_hi ↦ ?_⟩
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hs_re : s.re = σ := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hs_norm : 1 ≤ ‖s‖ := by
    have h1 := Complex.abs_im_le_norm s
    rw [hs_im] at h1
    linarith
  have hs_ne0 : s ≠ 0 := norm_pos_iff.mp (by linarith)
  have hs1_norm : 1 ≤ ‖s - 1‖ := by
    have h1 := Complex.abs_im_le_norm (s - 1)
    have h2 : (s - 1).im = t := by simp [s]
    rw [h2] at h1
    linarith
  have hs_ne1 : s ≠ 1 := sub_ne_zero.mp (norm_pos_iff.mp (by linarith))
  have hξ_ne : entireHeckeL ψ s ≠ 0 := by
    intro h0
    have hm : heckeZeroMult ψ s ≠ 0 := (heckeZeroMult_ne_zero_iff ψ s).mpr h0
    have hs_mem : s ∈ S₂ := by
      rw [mem_heckeZeroFinset, hs_im]
      refine ⟨hm, ?_⟩
      rw [abs_of_nonneg (by linarith)]; linarith
    have hd := havoid s.im (Finset.mem_image_of_mem Complex.im hs_mem)
    rw [hs_im, sub_self, abs_zero] at hd
    have hpos : (0 : ℝ) < 1 / (2 * ((F.card : ℝ) + 1)) := by positivity
    linarith
  refine ⟨hξ_ne, ?_⟩
  have htrunc := norm_logDeriv_heckeL_sub_local_zeros_le ψ (s := s) (by linarith) (by linarith)
    hξ_ne hs_ne0 (Or.inr hs_ne1)
  rw [hs_im] at htrunc
  have hsub_S : heckeZeroFinset ψ t 1 ⊆ S₂ := by
    intro ρ hρ
    obtain ⟨hm, him⟩ := (mem_heckeZeroFinset ψ t 1).mp hρ
    refine (mem_heckeZeroFinset ψ T 2).mpr ⟨hm, ?_⟩
    have h1 : |t - T| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    calc |ρ.im - T| = |(ρ.im - t) + (t - T)| := by ring_nf
      _ ≤ |ρ.im - t| + |t - T| := abs_add_le _ _
      _ ≤ 1 + 1 := add_le_add him h1
      _ = 2 := by norm_num
  have hloc : ‖∑ ρ ∈ heckeZeroFinset ψ t 1, (heckeZeroMult ψ ρ : ℂ) * (s - ρ)⁻¹‖ ≤
      1500000 * (logConductorHeight ψ T) ^ 2 := by
    calc ‖∑ ρ ∈ heckeZeroFinset ψ t 1, (heckeZeroMult ψ ρ : ℂ) * (s - ρ)⁻¹‖
        ≤ ∑ ρ ∈ heckeZeroFinset ψ t 1, ‖(heckeZeroMult ψ ρ : ℂ) * (s - ρ)⁻¹‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ heckeZeroFinset ψ t 1,
            (2 * ((F.card : ℝ) + 1)) * (heckeZeroMult ψ ρ : ℝ) := by
          refine Finset.sum_le_sum fun ρ hρ ↦ ?_
          have hρS₂ : ρ ∈ S₂ := hsub_S hρ
          have hd := havoid ρ.im (Finset.mem_image_of_mem Complex.im hρS₂)
          have hnorm : 1 / (2 * ((F.card : ℝ) + 1)) ≤ ‖s - ρ‖ := by
            have : (s - ρ).im = t - ρ.im := by simp [s]
            exact hd.trans (this ▸ Complex.abs_im_le_norm (s - ρ))
          have hinv : ‖s - ρ‖⁻¹ ≤ 2 * ((F.card : ℝ) + 1) := by
            have h1 := inv_anti₀ (by positivity) hnorm
            rwa [one_div, inv_inv] at h1
          rw [norm_mul, Complex.norm_natCast, norm_inv]
          calc (heckeZeroMult ψ ρ : ℝ) * ‖s - ρ‖⁻¹
              ≤ (heckeZeroMult ψ ρ : ℝ) * (2 * ((F.card : ℝ) + 1)) := by gcongr
            _ = (2 * ((F.card : ℝ) + 1)) * (heckeZeroMult ψ ρ : ℝ) := by ring
      _ = (2 * ((F.card : ℝ) + 1)) * ∑ ρ ∈ heckeZeroFinset ψ t 1, (heckeZeroMult ψ ρ : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * (750 * logConductorHeight ψ T + 1)) * (750 * logConductorHeight ψ T) := by
          have hsum_le : ∑ ρ ∈ heckeZeroFinset ψ t 1, (heckeZeroMult ψ ρ : ℝ) ≤
              ∑ ρ ∈ S₂, (heckeZeroMult ψ ρ : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_S fun _ _ _ ↦ Nat.cast_nonneg _
          gcongr
          exact hsum_le.trans hS₂_bd
      _ ≤ 1500000 * (logConductorHeight ψ T) ^ 2 := by nlinarith
  have hpole : ‖@ite ℂ (ψ = 1) (Classical.propDecidable _) (s⁻¹ + (s - 1)⁻¹) 0‖ ≤ 2 := by
    split_ifs
    · calc ‖s⁻¹ + (s - 1)⁻¹‖ ≤ ‖s‖⁻¹ + ‖s - 1‖⁻¹ := by
            simpa only [norm_inv] using norm_add_le s⁻¹ (s - 1)⁻¹
        _ ≤ 1⁻¹ + 1⁻¹ := by gcongr
        _ = 2 := by norm_num
    · simp
  have hn_le : (Module.finrank ℚ K : ℝ) * ‖s‖⁻¹ ≤ logConductorHeight ψ T := by
    have hinv : ‖s‖⁻¹ ≤ 1 := by simpa using inv_anti₀ zero_lt_one hs_norm
    have hD : 0 ≤ Real.log (analyticConductor ψ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr (analyticConductor_pos ψ))
    have hlog : 1 < Real.log (|T| + 4) :=
      one_lt_log_four.trans_le
        (Real.log_le_log (by norm_num) (show (4 : ℝ) ≤ |T| + 4 by linarith [abs_nonneg T]))
    have hn : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
    have h1 : (Module.finrank ℚ K : ℝ) * ‖s‖⁻¹ ≤ (Module.finrank ℚ K : ℝ) * 1 := by gcongr
    unfold logConductorHeight; nlinarith
  have hdecomp : logDeriv (heckeL ψ) s =
      (logDeriv (heckeL ψ) s +
        (@ite ℂ (ψ = 1) (Classical.propDecidable _) (s⁻¹ + (s - 1)⁻¹) 0) -
        ∑ ρ ∈ heckeZeroFinset ψ t 1, (heckeZeroMult ψ ρ : ℂ) * (s - ρ)⁻¹) +
      (∑ ρ ∈ heckeZeroFinset ψ t 1, (heckeZeroMult ψ ρ : ℂ) * (s - ρ)⁻¹) -
      (@ite ℂ (ψ = 1) (Classical.propDecidable _) (s⁻¹ + (s - 1)⁻¹) 0) := by ring
  have htri : ‖logDeriv (heckeL ψ) s‖ ≤
      ‖logDeriv (heckeL ψ) s +
        (@ite ℂ (ψ = 1) (Classical.propDecidable _) (s⁻¹ + (s - 1)⁻¹) 0) -
        ∑ ρ ∈ heckeZeroFinset ψ t 1, (heckeZeroMult ψ ρ : ℂ) * (s - ρ)⁻¹‖ +
      ‖∑ ρ ∈ heckeZeroFinset ψ t 1, (heckeZeroMult ψ ρ : ℂ) * (s - ρ)⁻¹‖ +
      ‖@ite ℂ (ψ = 1) (Classical.propDecidable _) (s⁻¹ + (s - 1)⁻¹) 0‖ := by
    calc ‖logDeriv (heckeL ψ) s‖
        = ‖(logDeriv (heckeL ψ) s +
            (@ite ℂ (ψ = 1) (Classical.propDecidable _) (s⁻¹ + (s - 1)⁻¹) 0) -
            ∑ ρ ∈ heckeZeroFinset ψ t 1, (heckeZeroMult ψ ρ : ℂ) * (s - ρ)⁻¹) +
          (∑ ρ ∈ heckeZeroFinset ψ t 1, (heckeZeroMult ψ ρ : ℂ) * (s - ρ)⁻¹) -
          (@ite ℂ (ψ = 1) (Classical.propDecidable _) (s⁻¹ + (s - 1)⁻¹) 0)‖ :=
            congrArg norm hdecomp
      _ ≤ ‖(logDeriv (heckeL ψ) s +
            (@ite ℂ (ψ = 1) (Classical.propDecidable _) (s⁻¹ + (s - 1)⁻¹) 0) -
            ∑ ρ ∈ heckeZeroFinset ψ t 1, (heckeZeroMult ψ ρ : ℂ) * (s - ρ)⁻¹) +
          (∑ ρ ∈ heckeZeroFinset ψ t 1, (heckeZeroMult ψ ρ : ℂ) * (s - ρ)⁻¹)‖ +
          ‖@ite ℂ (ψ = 1) (Classical.propDecidable _) (s⁻¹ + (s - 1)⁻¹) 0‖ := norm_sub_le _ _
      _ ≤ _ := by gcongr; exact norm_add_le _ _
  nlinarith

end TauCeti.LFunctions
