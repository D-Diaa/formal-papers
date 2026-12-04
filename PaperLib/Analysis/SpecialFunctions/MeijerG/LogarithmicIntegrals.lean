module

public import PaperLib.Analysis.MellinTransform.Plancherel
public import PaperLib.Analysis.SpecialFunctions.MeijerG

import PaperLib.Analysis.MellinTransform.Asymptotics
import PaperLib.Analysis.MellinTransform.Differential
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.MellinTransform

/-!
# Logarithmic Mellin--Parseval Integrals for the Meijer $G$-Function

This module computes the Mellin transform and weighted multiplicative $L^2$ membership of
$t \mapsto \log(1 + t)$ on $-1 < \mathrm{Re}\,s < 0$ and establishes via dual-line Mellin--Parseval
duality the exact $G^{3,2}_{3,3}$ log-rational Beta integral and $G^{3,1}_{2,3}$ log-exponential
Laplace integral in terms of `Real.meijerG`.

## Main declarations

- `MeasureTheory.hasMellin_log_one_add`, `MeasureTheory.mellin_log_one_add`,
  `MeasureTheory.memLp_log_one_add_mellinMeasure`:
  Mellin transform $\frac{\Gamma(s)\Gamma(1 - s)}{s}$ and weighted $L^2$ membership of
  $t \mapsto \log(1 + t)$ on $-1 < \mathrm{Re}\,s < 0$.
- `Complex.integral_Ioi_pow_sub_one_mul_log_one_add_mul_one_add_pow_neg`,
  `Real.integral_Ioi_pow_sub_one_mul_log_one_add_mul_one_add_pow_neg`,
  `Real.meijerG_three_three_three_two_one`:
  Mellin--Parseval log-rational Beta integral ($G^{3,2}_{3,3}$) and exact evaluation at $1$.
- `Complex.integral_Ioi_pow_sub_one_mul_log_one_add_mul_exp_neg`,
  `Real.integral_Ioi_pow_sub_one_mul_log_one_add_mul_exp_neg`:
  Mellin--Parseval log-exponential Laplace integral ($G^{3,1}_{2,3}$).
-/

public section

open Filter MeasureTheory Set Real Complex
open scoped Topology

/-! ### Mellin transform and weighted $L^2$ membership of $t \mapsto \log(1 + t)$ -/

namespace MeasureTheory

private lemma log_one_add_ofReal_eq {t : ℝ} (ht : 0 ≤ t) :
    Complex.log (1 + (t : ℂ)) = (Real.log (1 + t) : ℂ) := by
  have h1t : 0 ≤ 1 + t := by linarith
  simpa using (Complex.ofReal_log h1t).symm

private lemma integrableOn_log_one_add_Ioc {s : ℂ} (hs : -1 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Complex.log (1 + (t : ℂ))) (Ioc 0 1) := by
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ s.re) (Ioc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_rpow' hs
  refine hint.mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    rw [log_one_add_ofReal_eq ht0.le, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
      Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
      Complex.sub_re, Complex.one_re]
    have hlog : Real.log (1 + t) ≤ t := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + t)]
    calc t ^ (s.re - 1) * Real.log (1 + t)
      _ ≤ t ^ (s.re - 1) * t :=
        mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg ht0.le _)
      _ = t ^ s.re := by
        conv_lhs => rhs; rw [← Real.rpow_one t]
        rw [← Real.rpow_add ht0, sub_add_cancel]

private lemma integrableOn_log_one_add_Ioi {s : ℂ} (hs : s.re < 0) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Complex.log (1 + (t : ℂ))) (Ioi 1) := by
  let δ : ℝ := (-s.re) / 2
  have hδ : 0 < δ := half_pos (neg_pos.mpr hs)
  have hsδ : s.re + δ - 1 < -1 := by dsimp only [δ]; linarith
  have hdom : IntegrableOn (fun t : ℝ ↦ Real.log 2 * t ^ (s.re - 1) + δ⁻¹ * t ^ (s.re + δ - 1))
      (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (Real.log 2) |>.add
      ((integrableOn_Ioi_rpow_of_lt hsδ zero_lt_one).const_mul δ⁻¹)
  refine hdom.mono' ?_ ?_
  · exact (Measurable.aestronglyMeasurable (by fun_prop))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [log_one_add_ofReal_eq ht0.le, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
      Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
      Complex.sub_re, Complex.one_re]
    have h1 : Real.log (1 + t) ≤ Real.log (2 * t) :=
      Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log (2 * t) = Real.log 2 + Real.log t :=
      Real.log_mul two_ne_zero ht0.ne'
    have h3 : Real.log t ≤ t ^ δ / δ := by
      have hlogδ : Real.log (t ^ δ) ≤ t ^ δ - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht0 δ)
      rw [Real.log_rpow ht0] at hlogδ
      have h4 : δ * Real.log t ≤ t ^ δ := by linarith
      exact (le_div_iff₀' hδ).mpr h4
    have hlog : Real.log (1 + t) ≤ Real.log 2 + δ⁻¹ * t ^ δ := by
      rw [div_eq_inv_mul] at h3
      linarith
    calc t ^ (s.re - 1) * Real.log (1 + t)
      _ ≤ t ^ (s.re - 1) * (Real.log 2 + δ⁻¹ * t ^ δ) :=
        mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg ht0.le _)
      _ = Real.log 2 * t ^ (s.re - 1) + δ⁻¹ * (t ^ (s.re - 1) * t ^ δ) := by ring
      _ = Real.log 2 * t ^ (s.re - 1) + δ⁻¹ * t ^ (s.re + δ - 1) := by
        rw [← Real.rpow_add ht0, show s.re - 1 + δ = s.re + δ - 1 by ring]

/-- **Mellin transform of $t \mapsto \log(1 + t)$ (`HasMellin` form)**: for every complex
$s$ in the vertical strip $-1 < \mathrm{Re}\,s < 0$,
`HasMellin (fun t : ℝ ↦ Complex.log (1 + (t : ℂ))) s` equals
`Complex.Gamma s * Complex.Gamma (1 - s) / s`. -/
theorem hasMellin_log_one_add {s : ℂ} (hs0 : -1 < s.re) (hs1 : s.re < 0) :
    HasMellin (fun t : ℝ ↦ Complex.log (1 + (t : ℂ))) s
      (Complex.Gamma s * Complex.Gamma (1 - s) / s) := by
  let F : ℝ → ℂ := fun t ↦ Complex.log (1 + (t : ℂ))
  have hconv : MellinConvergent F s := by
    rw [MellinConvergent, ← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact (integrableOn_log_one_add_Ioc hs0).union (integrableOn_log_one_add_Ioi hs1)
  refine ⟨hconv, ?_⟩
  have hderiv_pt : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F ((1 + (t : ℂ))⁻¹) t := fun t ht ↦ by
    have h1t : (1 + (t : ℂ)) ∈ Complex.slitPlane :=
      Or.inl (by exact_mod_cast (by linarith [mem_Ioi.mp ht] : 0 < 1 + t))
    have hlin : HasDerivAt (fun u : ℝ ↦ (1 : ℂ) + (u : ℂ)) 1 t := by
      have hof := Complex.ofRealCLM.hasDerivAt (x := t)
      have hadd := hof.const_add (1 : ℂ)
      exact hadd.congr_deriv (by simp)
    have hcomp := (Complex.hasDerivAt_log h1t).scomp t hlin
    exact hcomp.congr_deriv (by simp)
  have hdiff : DifferentiableOn ℝ F (Ioi 0) :=
    fun t ht ↦ (hderiv_pt t ht).differentiableAt.differentiableWithinAt
  have hs1_re0 : 0 < (s + 1).re := by simp; linarith
  have hs1_re1 : (s + 1).re < 1 := by simp; linarith
  have hinv := hasMellin_one_add_inv hs1_re0 hs1_re1
  have hderiv_eq : Set.EqOn (fun t : ℝ ↦ (t : ℂ) ^ ((s + 1) - 1) • deriv F t)
      (fun t : ℝ ↦ (t : ℂ) ^ ((s + 1) - 1) • (1 + (t : ℂ))⁻¹) (Ioi 0) :=
    fun t ht ↦ congrArg ((t : ℂ) ^ ((s + 1) - 1) • ·) (hderiv_pt t ht).deriv
  have hderiv_conv : MellinConvergent (deriv F) (s + 1) :=
    hinv.1.congr_fun hderiv_eq.symm measurableSet_Ioi
  have hderiv_val : mellin (deriv F) (s + 1) = Real.pi / Complex.sin (Real.pi * (s + 1)) := by
    rw [mellin, setIntegral_congr_fun measurableSet_Ioi hderiv_eq, ← mellin, hinv.2]
  have hop := mellin_deriv_add_one hdiff hconv hderiv_conv
  rw [hderiv_val, smul_eq_mul] at hop
  have hsin : Complex.sin (Real.pi * (s + 1)) = -Complex.sin (Real.pi * s) := by
    rw [mul_add, mul_one, Complex.sin_add_pi]
  rw [hsin, div_neg, ← Complex.Gamma_mul_Gamma_one_sub s] at hop
  have hs_ne : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs1; exact lt_irrefl 0 hs1
  change mellin F s = Complex.Gamma s * Complex.Gamma (1 - s) / s
  refine eq_div_of_mul_eq hs_ne ?_
  calc mellin F s * s = -(-s * mellin F s) := by ring
    _ = Complex.Gamma s * Complex.Gamma (1 - s) := by rw [← hop, neg_neg]

/-- Value of `mellin (fun t : ℝ ↦ Complex.log (1 + (t : ℂ))) s` for `-1 < s.re < 0`. -/
theorem mellin_log_one_add {s : ℂ} (hs0 : -1 < s.re) (hs1 : s.re < 0) :
    mellin (fun t : ℝ ↦ Complex.log (1 + (t : ℂ))) s =
      Complex.Gamma s * Complex.Gamma (1 - s) / s :=
  (hasMellin_log_one_add hs0 hs1).2

/-- Weighted multiplicative $L^2$ membership of $t \mapsto \log(1 + t)$ along the vertical line
$\mathrm{Re}\,s = -\frac{1}{2}$. -/
theorem memLp_log_one_add_mellinMeasure :
    MemLp (fun t : ℝ ↦ Complex.log (1 + (t : ℂ))) 2 (mellinMeasure (-1 / 2)) := by
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ t ^ ((-1 / 2 : ℝ) - 1 / 2) • Complex.log (1 + (t : ℂ)))
      (volume.restrict (Ioi 0)) :=
    ((measurable_id.pow_const _).smul
      (Complex.measurable_log.comp (by fun_prop))).aestronglyMeasurable
  have hint_sq : Integrable
      (fun t : ℝ ↦ ‖t ^ ((-1 / 2 : ℝ) - 1 / 2) • Complex.log (1 + (t : ℂ))‖ ^ 2)
      (volume.restrict (Ioi 0)) := by
    change IntegrableOn
      (fun t : ℝ ↦ ‖t ^ ((-1 / 2 : ℝ) - 1 / 2) • Complex.log (1 + (t : ℂ))‖ ^ 2) (Ioi 0)
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine IntegrableOn.union ?_ ?_
    · refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
        (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 < t := ht.1
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), log_one_add_ofReal_eq ht0.le,
        Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
        show (-1 / 2 : ℝ) - 1 / 2 = -1 by ring, Real.rpow_neg_one]
      have hle : t⁻¹ * Real.log (1 + t) ≤ 1 := by
        rw [inv_mul_le_one₀ ht0]
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + t)]
      nlinarith [mul_nonneg (inv_nonneg.mpr ht0.le) (Real.log_nonneg (by linarith : 1 ≤ 1 + t))]
    · have hdom : IntegrableOn (fun t : ℝ ↦ (Real.log 2 + 4) ^ 2 * t ^ (-3 / 2 : ℝ)) (Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _
      refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
      have ht0 : 0 < t := zero_lt_one.trans ht
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), log_one_add_ofReal_eq ht0.le,
        Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
        show (-1 / 2 : ℝ) - 1 / 2 = -1 by ring, Real.rpow_neg_one]
      have hlog : Real.log (1 + t) ≤ (Real.log 2 + 4) * t ^ (1 / 4 : ℝ) := by
        have h1 : Real.log (1 + t) ≤ Real.log (2 * t) :=
          Real.log_le_log (by linarith) (by linarith)
        have h2 : Real.log (2 * t) = Real.log 2 + Real.log t :=
          Real.log_mul two_ne_zero ht0.ne'
        have h3 : Real.log t ≤ 4 * t ^ (1 / 4 : ℝ) := by
          have h4 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht0 (1 / 4 : ℝ))
          rw [Real.log_rpow ht0] at h4
          linarith
        have ht14 : 1 ≤ t ^ (1 / 4 : ℝ) := Real.one_le_rpow ht.le (by norm_num)
        nlinarith [Real.log_pos one_lt_two]
      have hmul : t⁻¹ * Real.log (1 + t) ≤ (Real.log 2 + 4) * t ^ (-3 / 4 : ℝ) := by
        calc t⁻¹ * Real.log (1 + t)
          _ ≤ t⁻¹ * ((Real.log 2 + 4) * t ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr ht0.le)
          _ = (Real.log 2 + 4) * (t ^ (-1 : ℝ) * t ^ (1 / 4 : ℝ)) := by
            rw [Real.rpow_neg_one]; ring
          _ = (Real.log 2 + 4) * t ^ (-3 / 4 : ℝ) := by
            rw [← Real.rpow_add ht0, show (-1 : ℝ) + 1 / 4 = -3 / 4 by ring]
      have hnonneg1 : 0 ≤ t⁻¹ * Real.log (1 + t) :=
        mul_nonneg (inv_nonneg.mpr ht0.le) (Real.log_nonneg (by linarith : 1 ≤ 1 + t))
      have hnonneg2 : 0 ≤ (Real.log 2 + 4) * t ^ (-3 / 4 : ℝ) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg ht0.le _)
      calc (t⁻¹ * Real.log (1 + t)) ^ 2
        _ ≤ ((Real.log 2 + 4) * t ^ (-3 / 4 : ℝ)) ^ 2 :=
          sq_le_sq' (by linarith) hmul
        _ = (Real.log 2 + 4) ^ 2 * (t ^ (-3 / 4 : ℝ) * t ^ (-3 / 4 : ℝ)) := by ring
        _ = (Real.log 2 + 4) ^ 2 * t ^ (-3 / 2 : ℝ) := by
          rw [← Real.rpow_add ht0, show (-3 / 4 : ℝ) + -3 / 4 = -3 / 2 by ring]
  rw [memLp_two_mellinMeasure_iff_rpow_smul]
  exact (memLp_two_iff_integrable_sq_norm hmeas).mpr hint_sq

end MeasureTheory

/-! ### Mellin--Parseval evaluation of $G^{3,2}_{3,3}$ and $G^{3,1}_{2,3}$ integrals -/

section ParsevalIntegrals

private lemma meijerGSeparated_three_two (M : ℕ) :
    Real.MeijerGSeparated 3 2
      ![-(M : ℝ), -(M : ℝ), 1 - (M : ℝ)] ![0, -(M : ℝ), -(M : ℝ)] := by
  rw [Real.meijerGSeparated_iff]
  refine ⟨le_rfl, by decide, fun j k hj _ ↦ ?_⟩
  fin_cases j <;> fin_cases k <;> simp at hj ⊢ <;>
    linarith [Nat.cast_nonneg (α := ℝ) M]

private lemma meijerGSeparated_three_one (M : ℕ) :
    Real.MeijerGSeparated 3 1
      ![-(M : ℝ), 1 - (M : ℝ)] ![0, -(M : ℝ), -(M : ℝ)] := by
  rw [Real.meijerGSeparated_iff]
  refine ⟨le_rfl, by decide, fun j k hj _ ↦ ?_⟩
  fin_cases j <;> fin_cases k <;> simp at hj ⊢; linarith [Nat.cast_nonneg (α := ℝ) M]

private lemma meijerGAbscissa_three_two (M : ℕ) :
    Real.meijerGAbscissa 3 2
      ![-(M : ℝ), -(M : ℝ), 1 - (M : ℝ)] ![0, -(M : ℝ), -(M : ℝ)] = (M : ℝ) + 1 / 2 := by
  let a : Fin 3 → ℝ := ![-(M : ℝ), -(M : ℝ), 1 - (M : ℝ)]
  let b : Fin 3 → ℝ := ![0, -(M : ℝ), -(M : ℝ)]
  have hsm : (Finset.univ.filter fun k : Fin 3 ↦ k.val < 3).Nonempty := ⟨0, by decide⟩
  have hsn : (Finset.univ.filter fun j : Fin 3 ↦ j.val < 2).Nonempty := ⟨0, by decide⟩
  have hL : (Finset.univ.filter fun k : Fin 3 ↦ k.val < 3).sup' hsm (fun k ↦ -b k) =
      (M : ℝ) := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun k _ ↦ ?_
      fin_cases k <;> simp [b]
    · have hk1 : (1 : Fin 3) ∈ Finset.univ.filter (fun k : Fin 3 ↦ k.val < 3) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ 1, by decide⟩
      calc (M : ℝ) = -b 1 := by simp [b]
        _ ≤ _ := Finset.le_sup' (fun k : Fin 3 ↦ -b k) hk1
  have hR : (Finset.univ.filter fun j : Fin 3 ↦ j.val < 2).inf' hsn (fun j ↦ 1 - a j) =
      (M : ℝ) + 1 := by
    apply le_antisymm
    · have hj0 : (0 : Fin 3) ∈ Finset.univ.filter (fun j : Fin 3 ↦ j.val < 2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by decide⟩
      calc _ ≤ 1 - a 0 := Finset.inf'_le (fun j : Fin 3 ↦ 1 - a j) hj0
        _ = (M : ℝ) + 1 := by simp [a]; ring
    · refine Finset.le_inf' _ _ fun j hj ↦ ?_
      have hj2 : j.val < 2 := (Finset.mem_filter.mp hj).2
      fin_cases j
      · simp [a, add_comm]
      · simp [a, add_comm]
      · exact absurd hj2 (by decide)
  change Real.meijerGAbscissa 3 2 a b = (M : ℝ) + 1 / 2
  rw [Real.meijerGAbscissa_def]
  dsimp only
  split_ifs
  rw [hL, hR]
  ring

private lemma meijerGAbscissa_three_one (M : ℕ) :
    Real.meijerGAbscissa 3 1
      ![-(M : ℝ), 1 - (M : ℝ)] ![0, -(M : ℝ), -(M : ℝ)] = (M : ℝ) + 1 / 2 := by
  let a : Fin 2 → ℝ := ![-(M : ℝ), 1 - (M : ℝ)]
  let b : Fin 3 → ℝ := ![0, -(M : ℝ), -(M : ℝ)]
  have hsm : (Finset.univ.filter fun k : Fin 3 ↦ k.val < 3).Nonempty := ⟨0, by decide⟩
  have hsn : (Finset.univ.filter fun j : Fin 2 ↦ j.val < 1).Nonempty := ⟨0, by decide⟩
  have hL : (Finset.univ.filter fun k : Fin 3 ↦ k.val < 3).sup' hsm (fun k ↦ -b k) =
      (M : ℝ) := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun k _ ↦ ?_
      fin_cases k <;> simp [b]
    · have hk1 : (1 : Fin 3) ∈ Finset.univ.filter (fun k : Fin 3 ↦ k.val < 3) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ 1, by decide⟩
      calc (M : ℝ) = -b 1 := by simp [b]
        _ ≤ _ := Finset.le_sup' (fun k : Fin 3 ↦ -b k) hk1
  have hR : (Finset.univ.filter fun j : Fin 2 ↦ j.val < 1).inf' hsn (fun j ↦ 1 - a j) =
      (M : ℝ) + 1 := by
    apply le_antisymm
    · have hj0 : (0 : Fin 2) ∈ Finset.univ.filter (fun j : Fin 2 ↦ j.val < 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by decide⟩
      calc _ ≤ 1 - a 0 := Finset.inf'_le (fun j : Fin 2 ↦ 1 - a j) hj0
        _ = (M : ℝ) + 1 := by simp [a]; ring
    · refine Finset.le_inf' _ _ fun j hj ↦ ?_
      have hj1 : j.val < 1 := (Finset.mem_filter.mp hj).2
      fin_cases j
      · simp [a, add_comm]
      · exact absurd hj1 (by decide)
  change Real.meijerGAbscissa 3 1 a b = (M : ℝ) + 1 / 2
  rw [Real.meijerGAbscissa_def]
  dsimp only
  split_ifs
  rw [hL, hR]
  ring

private lemma norm_one_add_mul_cpow_neg_of_pos {M : ℕ} {z t : ℝ} (hz : 0 < z) (ht : 0 < t) :
    ‖(1 + (z : ℂ) * (t : ℂ)) ^ (-((M : ℂ) + 1))‖ = (1 + z * t) ^ (-((M : ℝ) + 1)) := by
  have h1zt : 0 < 1 + z * t := by positivity
  have hbase : (1 + (z : ℂ) * (t : ℂ)) = ((1 + z * t : ℝ) : ℂ) := by push_cast; ring
  have hexp : (-((M : ℂ) + 1)) = ((-((M : ℝ) + 1) : ℝ) : ℂ) := by push_cast; ring
  rw [hbase, hexp, ← Complex.ofReal_cpow h1zt.le, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg h1zt.le _)]

private lemma one_add_cpow_neg_mellin_cond {M : ℕ} {z : ℝ} (hz : 0 < z) :
    MellinConvergent (fun t : ℝ ↦ (1 + (z : ℂ) * (t : ℂ)) ^ (-((M : ℂ) + 1))) ((M : ℝ) + 1 / 2) ∧
      MemLp (fun t : ℝ ↦ (1 + (z : ℂ) * (t : ℂ)) ^ (-((M : ℂ) + 1))) 2
        (mellinMeasure ((M : ℝ) + 1 / 2)) := by
  let g : ℝ → ℂ := fun t ↦ (1 + (z : ℂ) * (t : ℂ)) ^ (-((M : ℂ) + 1))
  have hm2 : MellinConvergent g ((M : ℝ) + 1 / 2) := by
    rw [MellinConvergent, ← Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine IntegrableOn.union ?_ ?_
    · have hint : IntegrableOn (fun t : ℝ ↦ t ^ ((M : ℝ) - 1 / 2)) (Ioc 0 1) := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < (M : ℝ) - 1 / 2)
      refine hint.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 < t := ht.1
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
        norm_one_add_mul_cpow_neg_of_pos hz ht0]
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re,
        Complex.one_re, Complex.div_ofNat_re, show (M : ℝ) + 1 / 2 - 1 = (M : ℝ) - 1 / 2 by ring]
      have hle : (1 + z * t) ^ (-((M : ℝ) + 1)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [mul_pos hz ht0])
          (by linarith : -((M : ℝ) + 1) ≤ 0)
      exact mul_le_of_le_one_right (Real.rpow_nonneg ht0.le _) hle
    · have hdom : IntegrableOn (fun t : ℝ ↦ z ^ (-((M : ℝ) + 1)) * t ^ (-3 / 2 : ℝ)) (Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _
      refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
      have ht0 : 0 < t := zero_lt_one.trans ht
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
        norm_one_add_mul_cpow_neg_of_pos hz ht0]
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re,
        Complex.one_re, Complex.div_ofNat_re]
      have hrp : (1 + z * t) ^ (-((M : ℝ) + 1)) ≤ (z * t) ^ (-((M : ℝ) + 1)) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hz ht0) (by linarith)
          (by linarith : -((M : ℝ) + 1) ≤ 0)
      rw [Real.mul_rpow hz.le ht0.le] at hrp
      calc t ^ ((M : ℝ) + 1 / 2 - 1) * (1 + z * t) ^ (-((M : ℝ) + 1))
        _ ≤ t ^ ((M : ℝ) + 1 / 2 - 1) * (z ^ (-((M : ℝ) + 1)) * t ^ (-((M : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hrp (Real.rpow_nonneg ht0.le _)
        _ = z ^ (-((M : ℝ) + 1)) * (t ^ ((M : ℝ) + 1 / 2 - 1) * t ^ (-((M : ℝ) + 1))) := by ring
        _ = z ^ (-((M : ℝ) + 1)) * t ^ (-3 / 2 : ℝ) := by
          rw [← Real.rpow_add ht0]
          congr 2
          ring
  refine ⟨hm2, ?_⟩
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (((M : ℝ) + 1 / 2) - 1 / 2) • g t)
      (volume.restrict (Ioi 0)) :=
    ((measurable_id.pow_const _).smul
      ((by fun_prop : Measurable (fun t : ℝ ↦ 1 + (z : ℂ) * (t : ℂ))).pow_const
        _)).aestronglyMeasurable
  have hnorm : ∀ t : ℝ, 0 < t →
      ‖t ^ (((M : ℝ) + 1 / 2) - 1 / 2) • g t‖ ^ 2 =
        t ^ (2 * M) * (1 + z * t) ^ (-2 * ((M : ℝ) + 1)) := fun t ht0 ↦ by
    have h1zt : 0 < 1 + z * t := by positivity
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _),
      show ((M : ℝ) + 1 / 2) - 1 / 2 = (M : ℝ) by ring, Real.rpow_natCast]
    dsimp only [g]
    rw [norm_one_add_mul_cpow_neg_of_pos hz ht0, mul_pow, ← pow_mul, mul_comm M 2,
      ← Real.rpow_natCast ((1 + z * t) ^ _), ← Real.rpow_mul h1zt.le]
    congr 2
    ring
  have h_int : Integrable (fun t : ℝ ↦ ‖t ^ (((M : ℝ) + 1 / 2) - 1 / 2) • g t‖ ^ 2)
      (volume.restrict (Ioi 0)) := by
    change IntegrableOn (fun t : ℝ ↦ ‖t ^ (((M : ℝ) + 1 / 2) - 1 / 2) • g t‖ ^ 2) (Ioi 0)
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine IntegrableOn.union ?_ ?_
    · refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
        (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 < t := ht.1
      rw [Real.norm_of_nonneg (sq_nonneg _), hnorm t ht0]
      have hp1 : t ^ (2 * M) ≤ 1 := pow_le_one₀ ht0.le ht.2
      have hp2 : (1 + z * t) ^ (-2 * ((M : ℝ) + 1)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [mul_pos hz ht0])
          (by linarith : -2 * ((M : ℝ) + 1) ≤ 0)
      nlinarith [pow_nonneg ht0.le (2 * M)]
    · have hdom : IntegrableOn (fun t : ℝ ↦ z ^ (-2 * ((M : ℝ) + 1)) * t ^ (-2 : ℝ)) (Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _
      refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
      have ht0 : 0 < t := zero_lt_one.trans ht
      rw [Real.norm_of_nonneg (sq_nonneg _), hnorm t ht0]
      have hrp : (1 + z * t) ^ (-2 * ((M : ℝ) + 1)) ≤ (z * t) ^ (-2 * ((M : ℝ) + 1)) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hz ht0) (by linarith)
          (by linarith : -2 * ((M : ℝ) + 1) ≤ 0)
      rw [Real.mul_rpow hz.le ht0.le] at hrp
      calc t ^ (2 * M) * (1 + z * t) ^ (-2 * ((M : ℝ) + 1))
        _ ≤ t ^ (2 * M) * (z ^ (-2 * ((M : ℝ) + 1)) * t ^ (-2 * ((M : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hrp (pow_nonneg ht0.le _)
        _ = z ^ (-2 * ((M : ℝ) + 1)) * (t ^ ((2 * M : ℕ) : ℝ) * t ^ (-2 * ((M : ℝ) + 1))) := by
          rw [Real.rpow_natCast]; ring
        _ = z ^ (-2 * ((M : ℝ) + 1)) * t ^ (-2 : ℝ) := by
          rw [← Real.rpow_add ht0]
          congr 2
          push_cast
          ring
  rw [memLp_two_mellinMeasure_iff_rpow_smul]
  exact (memLp_two_iff_integrable_sq_norm hmeas).mpr h_int

private lemma exp_neg_mul_mellin_cond (M : ℕ) {z : ℝ} (hz : 0 < z) :
    MellinConvergent (fun t : ℝ ↦ (Real.exp (-(z * t)) : ℂ)) ((M : ℝ) + 1 / 2) ∧
      MemLp (fun t : ℝ ↦ (Real.exp (-(z * t)) : ℂ)) 2 (mellinMeasure ((M : ℝ) + 1 / 2)) := by
  have hm1 : MellinConvergent (fun t : ℝ ↦ (Real.exp (-(z * t)) : ℂ)) ((M : ℝ) + 1 / 2) :=
    TauCeti.mellinConvergent_exp_neg_mul hz
      (by simp only [Complex.ofReal_natCast, one_div, Complex.add_re, Complex.natCast_re,
        Complex.inv_re, Complex.re_ofNat, Complex.normSq_ofNat, div_self_mul_self']; positivity)
  refine ⟨hm1, ?_⟩
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ t ^ (((M : ℝ) + 1 / 2) - 1 / 2) • (Real.exp (-(z * t)) : ℂ))
      (volume.restrict (Ioi 0)) :=
    ((measurable_id.pow_const _).smul (by fun_prop)).aestronglyMeasurable
  have hm2 : MellinConvergent (fun t : ℝ ↦ (Real.exp (-((2 * z) * t)) : ℂ))
      ((2 * M + 1 : ℕ) : ℝ) :=
    TauCeti.mellinConvergent_exp_neg_mul (by positivity)
      (by simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Complex.ofReal_add,
        Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast, Complex.ofReal_one,
        Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re, Complex.im_ofNat,
        Complex.natCast_im, mul_zero, sub_zero, Complex.one_re]; positivity)
  have hm2_ioi : IntegrableOn
      (fun a : ℝ ↦ ‖(a : ℂ) ^ (((2 * M + 1 : ℕ) : ℝ) - 1 : ℂ) • (Real.exp (-(2 * z * a)) : ℂ)‖)
      (Ioi 0) :=
    hm2.norm
  have hnorm_eq : ∀ t : ℝ, 0 < t →
      ‖t ^ (((M : ℝ) + 1 / 2) - 1 / 2) • (Real.exp (-(z * t)) : ℂ)‖ ^ 2 =
        ‖(t : ℂ) ^ (((2 * M + 1 : ℕ) : ℝ) - 1 : ℂ) • (Real.exp (-(2 * z * t)) : ℂ)‖ := by
    intro t ht0
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, norm_smul,
      Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.rpow_natCast (t ^ _),
      ← Real.rpow_mul ht0.le, ← Real.exp_nat_mul]
    have hre_pow : ((((2 * M + 1 : ℕ) : ℝ) - 1 : ℂ)).re = 2 * (M : ℝ) := by simp
    have hmul_pow : (((M : ℝ) + 1 / 2 - 1 / 2) * ((2 : ℕ) : ℝ)) = 2 * (M : ℝ) := by simp; ring
    have hexp_mul : ((2 : ℕ) : ℝ) * -(z * t) = -(2 * z * t) := by simp; ring
    rw [hre_pow, hmul_pow, hexp_mul]
  have h_eq : Integrable
      (fun t : ℝ ↦ ‖t ^ (((M : ℝ) + 1 / 2) - 1 / 2) • (Real.exp (-(z * t)) : ℂ)‖ ^ 2)
      (volume.restrict (Ioi 0)) :=
    hm2_ioi.congr_fun (fun t ht0 ↦ (hnorm_eq t ht0).symm) measurableSet_Ioi
  rw [memLp_two_mellinMeasure_iff_rpow_smul]
  exact (memLp_two_iff_integrable_sq_norm hmeas).mpr h_eq

private lemma meijerGKernel_three_two_eq (M : ℕ) (y : ℝ) :
    let u : ℂ := (1 / 2 : ℂ) + (y : ℂ) * Complex.I
    Complex.meijerGKernel 3 2
      (fun j ↦ ((![-(M : ℝ), -(M : ℝ), 1 - (M : ℝ)] j : ℝ) : ℂ))
      (fun k ↦ ((![0, -(M : ℝ), -(M : ℝ)] k : ℝ) : ℂ)) ((M : ℂ) + u) =
      Complex.Gamma ((M : ℂ) + u) * Complex.Gamma u * Complex.Gamma (1 - u) ^ 2 / u := by
  intro u
  have hu : u ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [u] at hre
  have hGu : Complex.Gamma u ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp [u])
  rw [Complex.meijerGKernel_def]
  simp only [Fin.prod_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (0 : ℕ) < 3 by decide, show (1 : ℕ) < 3 by decide, show (2 : ℕ) < 3 by decide,
    show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide, show ¬((2 : ℕ) < 2) by decide,
    ite_true, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_natCast, zero_add]
  rw [show -(M : ℂ) + ((M : ℂ) + u) = u by ring,
    show 1 - -(M : ℂ) - ((M : ℂ) + u) = 1 - u by ring,
    show 1 - (M : ℂ) + ((M : ℂ) + u) = u + 1 by ring,
    Complex.Gamma_add_one u hu]
  field_simp [hu, hGu]

private lemma meijerGKernel_three_one_eq (M : ℕ) (y : ℝ) :
    let u : ℂ := (1 / 2 : ℂ) + (y : ℂ) * Complex.I
    Complex.meijerGKernel 3 1
      (fun j ↦ ((![-(M : ℝ), 1 - (M : ℝ)] j : ℝ) : ℂ))
      (fun k ↦ ((![0, -(M : ℝ), -(M : ℝ)] k : ℝ) : ℂ)) ((M : ℂ) + u) =
      Complex.Gamma ((M : ℂ) + u) * Complex.Gamma u * Complex.Gamma (1 - u) / u := by
  intro u
  have hu : u ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [u] at hre
  have hGu : Complex.Gamma u ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp [u])
  rw [Complex.meijerGKernel_def]
  simp only [Fin.prod_univ_three, Fin.prod_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one,
    Fin.val_two, show (0 : ℕ) < 3 by decide, show (1 : ℕ) < 3 by decide,
    show (2 : ℕ) < 3 by decide, show (0 : ℕ) < 1 by decide, show ¬((1 : ℕ) < 1) by decide,
    ite_true, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_natCast, zero_add]
  rw [show -(M : ℂ) + ((M : ℂ) + u) = u by ring,
    show 1 - -(M : ℂ) - ((M : ℂ) + u) = 1 - u by ring,
    show 1 - (M : ℂ) + ((M : ℂ) + u) = u + 1 by ring,
    Complex.Gamma_add_one u hu]
  field_simp [hu, hGu]

private lemma log_one_add_mellin_neg_u (y : ℝ) :
    let u : ℂ := (1 / 2 : ℂ) + (y : ℂ) * Complex.I
    mellin (fun t : ℝ ↦ Complex.log (1 + (t : ℂ))) (-u) =
      Complex.Gamma (1 - u) * Complex.Gamma u / u := by
  intro u
  have hu : u ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [u] at hre
  have hre0 : -1 < (-u).re := by simp [u]; norm_num
  have hre1 : (-u).re < 0 := by simp [u]
  rw [mellin_log_one_add hre0 hre1]
  have hG1 : Complex.Gamma (1 - u) = (-u) * Complex.Gamma (-u) := by
    simpa [sub_eq_add_neg, add_comm] using Complex.Gamma_add_one (-u) (neg_ne_zero.mpr hu)
  have hG2 : Complex.Gamma (1 - -u) = u * Complex.Gamma u := by
    simpa [sub_neg_eq_add, add_comm] using Complex.Gamma_add_one u hu
  calc Complex.Gamma (-u) * Complex.Gamma (1 - -u) / (-u)
    _ = (-u * Complex.Gamma (-u)) * (Complex.Gamma (1 - -u) / u) / u := by
      field_simp [hu]
    _ = Complex.Gamma (1 - u) * Complex.Gamma u / u := by
      rw [← hG1, hG2, mul_div_cancel_left₀ _ hu]

/-- **Complex Mellin--Parseval log-rational Beta integral ($G^{3,2}_{3,3}$)**:
for every integer $M \ge 1$ and positive reals $A, B > 0$,
$\int_0^\infty x^{M - 1} \log(1 + A x) (1 + B x)^{-(M + 1)}\,\mathrm{d}x =
\frac{A^{-M}}{\Gamma(M + 1)} G^{3,2}_{3,3}(B/A)$. -/
theorem Complex.integral_Ioi_pow_sub_one_mul_log_one_add_mul_one_add_pow_neg
    {M : ℕ} (hM : 1 ≤ M) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ (M - 1) * Complex.log (1 + (A : ℂ) * (x : ℂ)) *
          (1 + (B : ℂ) * (x : ℂ)) ^ (-((M : ℂ) + 1))) =
      ((A : ℂ) ^ (-(M : ℂ)) / Complex.Gamma ((M : ℂ) + 1)) *
        (Real.meijerG 3 2 ![-(M : ℝ), -(M : ℝ), 1 - (M : ℝ)]
          ![0, -(M : ℝ), -(M : ℝ)] (B / A) : ℂ) := by
  let z : ℝ := B / A
  have hz : 0 < z := div_pos hB hA
  have hcov : (∫ x in Set.Ioi (0 : ℝ),
      (x : ℂ) ^ (M - 1) * Complex.log (1 + (A : ℂ) * (x : ℂ)) *
        (1 + (B : ℂ) * (x : ℂ)) ^ (-((M : ℂ) + 1))) =
      (A : ℂ) ^ (-(M : ℂ)) *
        ∫ t in Set.Ioi (0 : ℝ),
          (t : ℂ) ^ ((M : ℂ) - 1) * Complex.log (1 + (t : ℂ)) *
            (1 + (z : ℂ) * (t : ℂ)) ^ (-((M : ℂ) + 1)) := by
    have hcongr : Set.EqOn
        (fun x : ℝ ↦ (x : ℂ) ^ (M - 1) * Complex.log (1 + (A : ℂ) * (x : ℂ)) *
          (1 + (B : ℂ) * (x : ℂ)) ^ (-((M : ℂ) + 1)))
        (fun x : ℝ ↦ (A : ℂ) ^ (-((M - 1 : ℕ) : ℂ)) *
          (((A * x : ℝ) : ℂ) ^ ((M : ℂ) - 1) * Complex.log (1 + ((A * x : ℝ) : ℂ)) *
            (1 + (z : ℂ) * ((A * x : ℝ) : ℂ)) ^ (-((M : ℂ) + 1)))) (Set.Ioi 0) := fun x _ ↦ by
      have hA_ne : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
      have hexp : (M : ℂ) - 1 = ((M - 1 : ℕ) : ℂ) := by
        rw [Nat.cast_sub hM, Nat.cast_one]
      have hpow_x : (x : ℂ) ^ (M - 1) =
          (A : ℂ) ^ (-((M - 1 : ℕ) : ℂ)) * ((A * x : ℝ) : ℂ) ^ ((M : ℂ) - 1) := by
        have h1 : ((A * x : ℝ) : ℂ) ^ ((M : ℂ) - 1) = (A : ℂ) ^ (M - 1) * (x : ℂ) ^ (M - 1) := by
          rw [hexp, Complex.cpow_natCast, Complex.ofReal_mul, mul_pow]
        rw [h1, ← mul_assoc, ← Complex.cpow_natCast (A : ℂ) (M - 1), ← Complex.cpow_add _ _ hA_ne,
          neg_add_cancel, Complex.cpow_zero, one_mul]
      have hAx : (A : ℂ) * (x : ℂ) = ((A * x : ℝ) : ℂ) := (Complex.ofReal_mul A x).symm
      have hBx : (B : ℂ) * (x : ℂ) = (z : ℂ) * ((A * x : ℝ) : ℂ) := by
        dsimp [z]; push_cast; field_simp [hA.ne']
      calc (x : ℂ) ^ (M - 1) * Complex.log (1 + (A : ℂ) * (x : ℂ)) *
            (1 + (B : ℂ) * (x : ℂ)) ^ (-((M : ℂ) + 1))
        _ = ((A : ℂ) ^ (-((M - 1 : ℕ) : ℂ)) * ((A * x : ℝ) : ℂ) ^ ((M : ℂ) - 1)) *
            Complex.log (1 + ((A * x : ℝ) : ℂ)) *
            (1 + (z : ℂ) * ((A * x : ℝ) : ℂ)) ^ (-((M : ℂ) + 1)) := by
          rw [hpow_x, hAx, hBx]
        _ = (A : ℂ) ^ (-((M - 1 : ℕ) : ℂ)) *
            (((A * x : ℝ) : ℂ) ^ ((M : ℂ) - 1) * Complex.log (1 + ((A * x : ℝ) : ℂ)) *
              (1 + (z : ℂ) * ((A * x : ℝ) : ℂ)) ^ (-((M : ℂ) + 1))) := by ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
    have hsub := integral_comp_mul_left_Ioi
      (fun t : ℝ ↦ (t : ℂ) ^ ((M : ℂ) - 1) * Complex.log (1 + (t : ℂ)) *
        (1 + (z : ℂ) * (t : ℂ)) ^ (-((M : ℂ) + 1))) 0 hA
    rw [mul_zero, Complex.real_smul, Complex.ofReal_inv] at hsub
    rw [hsub, ← mul_assoc]
    congr 1
    have hA_ne : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
    rw [← Complex.cpow_neg_one (A : ℂ), ← Complex.cpow_add _ _ hA_ne]
    congr 1
    rw [Nat.cast_sub hM, Nat.cast_one]
    ring
  rw [hcov]
  let f : ℝ → ℂ := fun t ↦ Complex.log (1 + (t : ℂ))
  let g : ℝ → ℂ := fun t ↦ (1 + (z : ℂ) * (t : ℂ)) ^ (-((M : ℂ) + 1))
  have hf1 : MellinConvergent f ((-1 / 2 : ℝ) : ℂ) :=
    (hasMellin_log_one_add (by simp; norm_num) (by simp; norm_num)).1
  have hf2 : MemLp f 2 (mellinMeasure (-1 / 2)) :=
    MeasureTheory.memLp_log_one_add_mellinMeasure
  have hg12 := one_add_cpow_neg_mellin_cond (M := M) hz
  have hg1 : MellinConvergent g ((M : ℂ).re - (-1 / 2 : ℝ)) := by
    convert hg12.1 using 2
    simp only [Complex.natCast_re, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    ring
  have hg2 : MemLp g 2 (mellinMeasure ((M : ℂ).re - (-1 / 2 : ℝ))) := by
    convert hg12.2 using 2
    simp only [Complex.natCast_re]
    ring
  have hp := integral_cpow_mul_eq_mellin_parseval hf1 hf2 hg1 hg2
  change _ = _ * (Real.meijerG 3 2 ![-(M : ℝ), -(M : ℝ), 1 - (M : ℝ)]
    ![0, -(M : ℝ), -(M : ℝ)] z : ℂ)
  rw [hp, Real.ofReal_meijerG_eq_mellinInv hz (meijerGSeparated_three_two M),
    meijerGAbscissa_three_two M, mellinInv, one_div, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  simp_rw [smul_eq_mul]
  have h_eq : (2 * Real.pi : ℂ)⁻¹ *
      ∫ y : ℝ, mellin f (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
        mellin g ((M : ℂ) - (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
      (Complex.Gamma ((M : ℂ) + 1))⁻¹ * ((2 * Real.pi : ℂ)⁻¹ *
        ∫ t : ℝ, (z : ℂ) ^ (-(((M : ℝ) + 1 / 2 : ℝ) + (t : ℂ) * Complex.I)) *
          Complex.meijerGKernel 3 2
            (fun j ↦ ((![-(M : ℝ), -(M : ℝ), 1 - (M : ℝ)] j : ℝ) : ℂ))
            (fun k ↦ ((![0, -(M : ℝ), -(M : ℝ)] k : ℝ) : ℂ))
            (((M : ℝ) + 1 / 2 : ℝ) + (t : ℂ) * Complex.I)) := by
    rw [mul_left_comm]
    congr 1
    rw [← integral_const_mul, ← integral_neg_eq_self]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    let u : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    have h1 : (((-1 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) = -u := by
      dsimp [u]; push_cast; ring
    have h2 : ((M : ℂ) - (((-1 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) = (M : ℂ) + u := by
      dsimp [u]; push_cast; ring
    have h3 : (((M : ℝ) + 1 / 2 : ℝ) + (t : ℂ) * Complex.I) = (M : ℂ) + u := by
      dsimp [u]; push_cast; ring
    rw [h2, h1, h3]
    have hg_mellin : mellin g ((M : ℂ) + u) =
        (z : ℂ) ^ (-((M : ℂ) + u)) *
          (Complex.Gamma ((M : ℂ) + u) * Complex.Gamma (1 - u) /
            Complex.Gamma ((M : ℂ) + 1)) := by
      have hcomp := mellin_comp_mul_left (fun x : ℝ ↦ (1 + (x : ℂ)) ^ (-((M : ℂ) + 1)))
        ((M : ℂ) + u) hz
      have hcongr2 : mellin g ((M : ℂ) + u) =
          (z : ℂ) ^ (-((M : ℂ) + u)) •
            mellin (fun x : ℝ ↦ (1 + (x : ℂ)) ^ (-((M : ℂ) + 1))) ((M : ℂ) + u) := by
        simpa only [g, Complex.ofReal_mul] using hcomp
      have hu_re : u.re = 1 / 2 := by simp [u]
      have hre1 : 0 < ((M : ℂ) + u).re := by
        rw [Complex.add_re, Complex.natCast_re, hu_re]
        positivity
      have hre2 : ((M : ℂ) + u).re < ((M : ℂ) + 1).re := by
        simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, hu_re]
        norm_num
      rw [hcongr2, smul_eq_mul, mellin_one_add_cpow_neg hre1 hre2]
      have hexp_eq : ((M : ℂ) + 1 - ((M : ℂ) + u)) = 1 - u := by ring
      rw [hexp_eq]
    rw [log_one_add_mellin_neg_u t, hg_mellin, meijerGKernel_three_two_eq M t]
    ring
  rw [h_eq]
  ring

/-- **Real Mellin--Parseval log-rational Beta integral ($G^{3,2}_{3,3}$)**:
for every integer $M \ge 1$ and positive reals $A, B > 0$,
$\int_0^\infty x^{M - 1} \log(1 + A x) (1 + B x)^{-(M + 1)}\,\mathrm{d}x =
\frac{A^{-M}}{\Gamma(M + 1)} G^{3,2}_{3,3}(B/A)$. -/
theorem Real.integral_Ioi_pow_sub_one_mul_log_one_add_mul_one_add_pow_neg
    {M : ℕ} (hM : 1 ≤ M) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (∫ x in Set.Ioi (0 : ℝ),
        x ^ (M - 1) * Real.log (1 + A * x) * (1 + B * x) ^ (-((M : ℝ) + 1))) =
      (A ^ (-(M : ℝ)) / Real.Gamma ((M : ℝ) + 1)) *
        Real.meijerG 3 2 ![-(M : ℝ), -(M : ℝ), 1 - (M : ℝ)]
          ![0, -(M : ℝ), -(M : ℝ)] (B / A) := by
  have hC := Complex.integral_Ioi_pow_sub_one_mul_log_one_add_mul_one_add_pow_neg hM hA hB
  rw [← Complex.ofReal_inj]
  have hint_re : ((∫ x in Set.Ioi (0 : ℝ),
      x ^ (M - 1) * Real.log (1 + A * x) * (1 + B * x) ^ (-((M : ℝ) + 1)) : ℝ) : ℂ) =
      ∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ (M - 1) * Complex.log (1 + (A : ℂ) * (x : ℂ)) *
          (1 + (B : ℂ) * (x : ℂ)) ^ (-((M : ℂ) + 1)) := by
    have hof := (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Set.Ioi 0))
      (f := fun x : ℝ ↦ x ^ (M - 1) * Real.log (1 + A * x) *
        (1 + B * x) ^ (-((M : ℝ) + 1)))).symm
    simp only [Complex.coe_algebraMap] at hof
    rw [hof]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := hx
    have h1Ax : 0 < 1 + A * x := by positivity
    have h1Bx : 0 < 1 + B * x := by positivity
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_log h1Ax.le,
      Complex.ofReal_cpow h1Bx.le]
    push_cast
    rfl
  rw [hint_re, hC]
  have hG : (Real.Gamma ((M : ℝ) + 1) : ℂ) = Complex.Gamma ((M : ℂ) + 1) := by
    simpa using (Complex.Gamma_ofReal ((M : ℝ) + 1)).symm
  have hpref : ((A ^ (-(M : ℝ)) / Real.Gamma ((M : ℝ) + 1) : ℝ) : ℂ) =
      (A : ℂ) ^ (-(M : ℂ)) / Complex.Gamma ((M : ℂ) + 1) := by
    rw [Complex.ofReal_div, Complex.ofReal_cpow hA.le, Complex.ofReal_neg,
      Complex.ofReal_natCast, hG]
  rw [Complex.ofReal_mul, hpref]

/-- Explicit non-vacuity benchmark for `Real.meijerG`: $G^{3,2}_{3,3}(1) = 1$. -/
theorem Real.meijerG_three_three_three_two_one :
    Real.meijerG 3 2 ![(-1 : ℝ), -1, 0] ![0, -1, -1] 1 = 1 := by
  have hint : IntegrableOn (fun x : ℝ ↦ Real.log (1 + x) * (1 + x) ^ (-2 : ℝ)) (Ioi 0) := by
    have hdom1 : IntegrableOn (fun _ : ℝ ↦ (2 : ℝ)) (Ioc 0 1) :=
      integrableOn_const (C := (2 : ℝ)) (hs := measure_Ioc_lt_top.ne)
    have hdom2 : IntegrableOn (fun x : ℝ ↦ 2 * x ^ (-3 / 2 : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul 2
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine IntegrableOn.union ?_ ?_
    · refine hdom1.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hx0 : 0 < x := hx.1
      have h1x : 1 < 1 + x := by linarith
      rw [Real.norm_of_nonneg
          (mul_nonneg (Real.log_pos h1x).le (Real.rpow_nonneg (by positivity) _))]
      have hlog : Real.log (1 + x) ≤ x := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + x)]
      have hrp : (1 + x) ^ (-2 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h1x.le (by norm_num)
      have hmul1 : Real.log (1 + x) * (1 + x) ^ (-2 : ℝ) ≤ 1 * 1 :=
        mul_le_mul (hlog.trans hx.2) hrp (Real.rpow_nonneg (by positivity) _) zero_le_one
      linarith
    · refine hdom2.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
      have hx0 : 0 < x := zero_lt_one.trans hx
      have h1x : 1 < 1 + x := by linarith
      rw [Real.norm_of_nonneg
          (mul_nonneg (Real.log_pos h1x).le (Real.rpow_nonneg (by positivity) _))]
      have hlog : Real.log (1 + x) ≤ 2 * (1 + x) ^ (1 / 2 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos
          (Real.rpow_pos_of_pos (by positivity : 0 < 1 + x) (1 / 2 : ℝ))
        rw [Real.log_rpow (by positivity)] at h
        linarith
      have hrp : (1 + x) ^ (-3 / 2 : ℝ) ≤ x ^ (-3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hx0 (by linarith) (by norm_num)
      calc Real.log (1 + x) * (1 + x) ^ (-2 : ℝ)
        _ ≤ 2 * (1 + x) ^ (1 / 2 : ℝ) * (1 + x) ^ (-2 : ℝ) :=
          mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg (by positivity) _)
        _ = 2 * ((1 + x) ^ (1 / 2 : ℝ) * (1 + x) ^ (-2 : ℝ)) := by ring
        _ = 2 * (1 + x) ^ (-3 / 2 : ℝ) := by
          rw [← Real.rpow_add (by positivity), show (1 / 2 : ℝ) + -2 = -3 / 2 by ring]
        _ ≤ 2 * x ^ (-3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hrp zero_le_two
  have hlim1 := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint tendsto_id
  have hlim2 : Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, Real.log (1 + x) * (1 + x) ^ (-2 : ℝ))
      atTop (𝓝 1) := by
    have hlogR : Tendsto (fun R : ℝ ↦ (Real.log (1 + R) + 1) / (1 + R)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ Real.log t / t ^ (1 : ℝ)) atTop (𝓝 0) :=
        (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
      have hadd : Tendsto (fun R : ℝ ↦ 1 + R) atTop atTop :=
        tendsto_atTop_add_const_left atTop 1 tendsto_id
      have h2 : Tendsto (fun R : ℝ ↦ Real.log (1 + R) / (1 + R)) atTop (𝓝 0) := by
        refine (h1.comp hadd).congr fun R ↦ ?_
        simp
      have h3 : Tendsto (fun R : ℝ ↦ (1 : ℝ) / (1 + R)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hadd
      simpa only [add_div, add_zero] using h2.add h3
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hlogR
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) R,
        HasDerivAt (fun t : ℝ ↦ -(Real.log (1 + t) + 1) / (1 + t))
          (Real.log (1 + x) * (1 + x) ^ (-2 : ℝ)) x := by
      intro x hx
      rw [uIcc_of_le hR] at hx
      have h1x : 0 < 1 + x := by linarith [hx.1]
      have hd2 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x :=
        (hasDerivAt_id x).const_add (1 : ℝ)
      have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 + x)⁻¹ x := by
        simpa only [div_one, one_div] using hd2.log h1x.ne'
      have hd1 : HasDerivAt (fun t : ℝ ↦ -(Real.log (1 + t) + 1)) (-(1 + x)⁻¹) x :=
        (hd_log.add_const (1 : ℝ)).neg
      refine (hd1.div hd2 h1x.ne').congr_deriv ?_
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1x.le, Real.rpow_natCast]
      field_simp [h1x.ne']
      ring
    have hint_0R : IntervalIntegrable
        (fun x : ℝ ↦ Real.log (1 + x) * (1 + x) ^ (-2 : ℝ)) volume 0 R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
        (hint.mono_set Ioc_subset_Ioi_self)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_0R
    rw [hftc]
    simp only [add_zero, Real.log_one, zero_add, div_one]
    ring
  have heq : (∫ x in Ioi (0 : ℝ), Real.log (1 + x) * (1 + x) ^ (-2 : ℝ)) = 1 :=
    tendsto_nhds_unique hlim1 hlim2
  have hformula := Real.integral_Ioi_pow_sub_one_mul_log_one_add_mul_one_add_pow_neg
    (M := 1) le_rfl zero_lt_one zero_lt_one
  simp only [Nat.cast_one, sub_self, one_mul, div_one, Real.rpow_neg_one, inv_one,
    show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two] at hformula
  have hpow0 : ∀ x : ℝ, x ^ (0 : ℕ) * Real.log (1 + x) * (1 + x) ^ (-2 : ℝ) =
      Real.log (1 + x) * (1 + x) ^ (-2 : ℝ) := fun x ↦ by simp
  simp_rw [hpow0] at hformula
  rw [← hformula]
  exact heq

/-- **Complex Mellin--Parseval log-exponential Laplace integral ($G^{3,1}_{2,3}$)**:
for every integer $M \ge 1$ and positive reals $A, B > 0$,
$\int_0^\infty x^{M - 1} \log(1 + A x) e^{-B x}\,\mathrm{d}x =
A^{-M} G^{3,1}_{2,3}(B/A)$. -/
theorem Complex.integral_Ioi_pow_sub_one_mul_log_one_add_mul_exp_neg
    {M : ℕ} (hM : 1 ≤ M) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ (M - 1) * Complex.log (1 + (A : ℂ) * (x : ℂ)) *
          Complex.exp (-((B : ℂ) * (x : ℂ)))) =
      (A : ℂ) ^ (-(M : ℂ)) *
        (Real.meijerG 3 1 ![-(M : ℝ), 1 - (M : ℝ)]
          ![0, -(M : ℝ), -(M : ℝ)] (B / A) : ℂ) := by
  let z : ℝ := B / A
  have hz : 0 < z := div_pos hB hA
  have hcov : (∫ x in Set.Ioi (0 : ℝ),
      (x : ℂ) ^ (M - 1) * Complex.log (1 + (A : ℂ) * (x : ℂ)) *
        Complex.exp (-((B : ℂ) * (x : ℂ)))) =
      (A : ℂ) ^ (-(M : ℂ)) *
        ∫ t in Set.Ioi (0 : ℝ),
          (t : ℂ) ^ ((M : ℂ) - 1) * Complex.log (1 + (t : ℂ)) *
            (Real.exp (-(z * t)) : ℂ) := by
    have hcongr : Set.EqOn
        (fun x : ℝ ↦ (x : ℂ) ^ (M - 1) * Complex.log (1 + (A : ℂ) * (x : ℂ)) *
          Complex.exp (-((B : ℂ) * (x : ℂ))))
        (fun x : ℝ ↦ (A : ℂ) ^ (-((M - 1 : ℕ) : ℂ)) *
          (((A * x : ℝ) : ℂ) ^ ((M : ℂ) - 1) * Complex.log (1 + ((A * x : ℝ) : ℂ)) *
            (Real.exp (-(z * (A * x))) : ℂ))) (Set.Ioi 0) := fun x _ ↦ by
      have hA_ne : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
      have hexp : (M : ℂ) - 1 = ((M - 1 : ℕ) : ℂ) := by
        rw [Nat.cast_sub hM, Nat.cast_one]
      have hpow_x : (x : ℂ) ^ (M - 1) =
          (A : ℂ) ^ (-((M - 1 : ℕ) : ℂ)) * ((A * x : ℝ) : ℂ) ^ ((M : ℂ) - 1) := by
        have h1 : ((A * x : ℝ) : ℂ) ^ ((M : ℂ) - 1) = (A : ℂ) ^ (M - 1) * (x : ℂ) ^ (M - 1) := by
          rw [hexp, Complex.cpow_natCast, Complex.ofReal_mul, mul_pow]
        rw [h1, ← mul_assoc, ← Complex.cpow_natCast (A : ℂ) (M - 1), ← Complex.cpow_add _ _ hA_ne,
          neg_add_cancel, Complex.cpow_zero, one_mul]
      have hAx : (A : ℂ) * (x : ℂ) = ((A * x : ℝ) : ℂ) := (Complex.ofReal_mul A x).symm
      have hBz : Complex.exp (-((B : ℂ) * (x : ℂ))) = (Real.exp (-(z * (A * x))) : ℂ) := by
        rw [Complex.ofReal_exp]
        congr 1
        dsimp [z]
        push_cast
        field_simp [hA.ne']
      calc (x : ℂ) ^ (M - 1) * Complex.log (1 + (A : ℂ) * (x : ℂ)) *
            Complex.exp (-((B : ℂ) * (x : ℂ)))
        _ = ((A : ℂ) ^ (-((M - 1 : ℕ) : ℂ)) * ((A * x : ℝ) : ℂ) ^ ((M : ℂ) - 1)) *
            Complex.log (1 + ((A * x : ℝ) : ℂ)) * (Real.exp (-(z * (A * x))) : ℂ) := by
          rw [hpow_x, hAx, hBz]
        _ = (A : ℂ) ^ (-((M - 1 : ℕ) : ℂ)) *
            (((A * x : ℝ) : ℂ) ^ ((M : ℂ) - 1) * Complex.log (1 + ((A * x : ℝ) : ℂ)) *
              (Real.exp (-(z * (A * x))) : ℂ)) := by ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
    have hsub := integral_comp_mul_left_Ioi
      (fun t : ℝ ↦ (t : ℂ) ^ ((M : ℂ) - 1) * Complex.log (1 + (t : ℂ)) *
        (Real.exp (-(z * t)) : ℂ)) 0 hA
    rw [mul_zero, Complex.real_smul, Complex.ofReal_inv] at hsub
    rw [hsub, ← mul_assoc]
    congr 1
    have hA_ne : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
    rw [← Complex.cpow_neg_one (A : ℂ), ← Complex.cpow_add _ _ hA_ne]
    congr 1
    rw [Nat.cast_sub hM, Nat.cast_one]
    ring
  rw [hcov]
  let f : ℝ → ℂ := fun t ↦ Complex.log (1 + (t : ℂ))
  let g : ℝ → ℂ := fun t ↦ (Real.exp (-(z * t)) : ℂ)
  have hf1 : MellinConvergent f ((-1 / 2 : ℝ) : ℂ) :=
    (hasMellin_log_one_add (by simp; norm_num) (by simp; norm_num)).1
  have hf2 : MemLp f 2 (mellinMeasure (-1 / 2)) :=
    MeasureTheory.memLp_log_one_add_mellinMeasure
  have hg12 := exp_neg_mul_mellin_cond M hz
  have hg1 : MellinConvergent g ((M : ℂ).re - (-1 / 2 : ℝ)) := by
    convert hg12.1 using 2
    simp only [Complex.natCast_re, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    ring
  have hg2 : MemLp g 2 (mellinMeasure ((M : ℂ).re - (-1 / 2 : ℝ))) := by
    convert hg12.2 using 2
    simp only [Complex.natCast_re]
    ring
  have hp := integral_cpow_mul_eq_mellin_parseval hf1 hf2 hg1 hg2
  change _ = _ * (Real.meijerG 3 1 ![-(M : ℝ), 1 - (M : ℝ)]
    ![0, -(M : ℝ), -(M : ℝ)] z : ℂ)
  rw [hp, Real.ofReal_meijerG_eq_mellinInv hz (meijerGSeparated_three_one M),
    meijerGAbscissa_three_one M, mellinInv, one_div, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  simp_rw [smul_eq_mul]
  congr 1
  congr 1
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  let u : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  have h1 : (((-1 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) = -u := by
    dsimp [u]; push_cast; ring
  have h2 : ((M : ℂ) - (((-1 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) = (M : ℂ) + u := by
    dsimp [u]; push_cast; ring
  have h3 : (((M : ℝ) + 1 / 2 : ℝ) + (t : ℂ) * Complex.I) = (M : ℂ) + u := by
    dsimp [u]; push_cast; ring
  rw [h2, h1, h3]
  have hg_mellin : mellin g ((M : ℂ) + u) =
      (z : ℂ) ^ (-((M : ℂ) + u)) * Complex.Gamma ((M : ℂ) + u) := by
    have hcomp := mellin_comp_mul_left (fun x : ℝ ↦ (Real.exp (-x) : ℂ)) ((M : ℂ) + u) hz
    have hcongr2 : mellin g ((M : ℂ) + u) =
        (z : ℂ) ^ (-((M : ℂ) + u)) •
          mellin (fun x : ℝ ↦ (Real.exp (-x) : ℂ)) ((M : ℂ) + u) := by
      simpa only [g] using hcomp
    have hu_re : u.re = 1 / 2 := by simp [u]
    have hre : 0 < ((M : ℂ) + u).re := by
      rw [Complex.add_re, Complex.natCast_re, hu_re]
      positivity
    have hG : mellin (fun x : ℝ ↦ (Real.exp (-x) : ℂ)) ((M : ℂ) + u) =
        Complex.Gamma ((M : ℂ) + u) := by
      rw [Complex.Gamma_eq_integral hre, Complex.GammaIntegral, mellin]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [Complex.ofReal_exp, smul_eq_mul, mul_comm]
    rw [hcongr2, hG, smul_eq_mul]
  rw [log_one_add_mellin_neg_u t, hg_mellin, meijerGKernel_three_one_eq M t]
  ring

/-- **Real Mellin--Parseval log-exponential Laplace integral ($G^{3,1}_{2,3}$)**:
for every integer $M \ge 1$ and positive reals $A, B > 0$,
$\int_0^\infty x^{M - 1} \log(1 + A x) e^{-B x}\,\mathrm{d}x =
A^{-M} G^{3,1}_{2,3}(B/A)$. -/
theorem Real.integral_Ioi_pow_sub_one_mul_log_one_add_mul_exp_neg
    {M : ℕ} (hM : 1 ≤ M) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (∫ x in Set.Ioi (0 : ℝ),
        x ^ (M - 1) * Real.log (1 + A * x) * Real.exp (-(B * x))) =
      A ^ (-(M : ℝ)) *
        Real.meijerG 3 1 ![-(M : ℝ), 1 - (M : ℝ)]
          ![0, -(M : ℝ), -(M : ℝ)] (B / A) := by
  have hC := Complex.integral_Ioi_pow_sub_one_mul_log_one_add_mul_exp_neg hM hA hB
  rw [← Complex.ofReal_inj]
  have hint_re : ((∫ x in Set.Ioi (0 : ℝ),
      x ^ (M - 1) * Real.log (1 + A * x) * Real.exp (-(B * x)) : ℝ) : ℂ) =
      ∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ (M - 1) * Complex.log (1 + (A : ℂ) * (x : ℂ)) *
          Complex.exp (-((B : ℂ) * (x : ℂ))) := by
    have hof := (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Set.Ioi 0))
      (f := fun x : ℝ ↦ x ^ (M - 1) * Real.log (1 + A * x) * Real.exp (-(B * x)))).symm
    simp only [Complex.coe_algebraMap] at hof
    rw [hof]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := hx
    have h1Ax : 0 < 1 + A * x := by positivity
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_log h1Ax.le,
      Complex.ofReal_exp]
    push_cast
    rfl
  rw [hint_re, hC]
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hA.le, Complex.ofReal_neg, Complex.ofReal_natCast]

end ParsevalIntegrals
