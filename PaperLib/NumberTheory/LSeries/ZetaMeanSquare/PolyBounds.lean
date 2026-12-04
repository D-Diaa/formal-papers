module

public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaEulerMaclaurin
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Dirichlet Polynomial and Euler–Maclaurin Bounds for Zeta Mean Square

This helper module provides the Dirichlet-polynomial integral estimates, off-diagonal harmonic
bounds, Euler–Maclaurin truncation approximations, pointwise perturbation bounds, and dyadic
decomposition lemmas used by `PaperLib.NumberTheory.LSeries.ZetaMeanSquare.VerticalMeanSquare`.

## Main declarations

- `RiemannZeta.dirPoly`, `RiemannZeta.dirPoly_def`, `RiemannZeta.continuous_dirPoly`
- `RiemannZeta.integral_dirPoly_sq_sub_diag_le`, `RiemannZeta.sum_offDiag_le`
- `RiemannZeta.sum_Ico_rpow_neg_le`, `RiemannZeta.sum_Ico_rpow_neg_one_le`,
  `RiemannZeta.tsum_tail_rpow_neg_le`, `RiemannZeta.sum_Ico_rpow_eq_range`,
  `RiemannZeta.dirPoly_diag_bounds`
- `RiemannZeta.log_le_rpow_div`, `RiemannZeta.ceil_rpow_bounds`,
  `RiemannZeta.dirPoly_block_error_le`
- `RiemannZeta.exists_norm_riemannZeta_sub_dirPoly_le`,
  `RiemannZeta.abs_integral_zeta_block_le`, `RiemannZeta.dyadic_decomposition_bound`,
  `RiemannZeta.tendsto_integral_dirPoly_sq`
-/

@[expose] public section

open Complex Filter MeasureTheory Real Set
open scoped Topology Interval

namespace RiemannZeta

private lemma vertical_ne_one_of_one_le (σ : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    (σ : ℂ) + (t : ℂ) * I ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
    add_zero, zero_add, one_im] at him
  linarith

/-- Truncated Dirichlet polynomial $\sum_{1 \le n < N} n^{-(\sigma + i t)}$ approximating
$\zeta(\sigma + i t)$. -/
noncomputable def dirPoly (N : ℕ) (σ t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))

/-- Definitional equation for `RiemannZeta.dirPoly`. -/
theorem dirPoly_def (N : ℕ) (σ t : ℝ) :
    dirPoly N σ t = ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) :=
  rfl

private lemma nat_cpow_neg_vertical {n : ℕ} (hn : 1 ≤ n) (σ t : ℝ) :
    (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) =
      ((n : ℝ) ^ (-σ) : ℝ) * Complex.exp (-((Real.log n : ℂ) * I) * (t : ℂ)) := by
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega)), ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hpos.le,
    show ((Real.log n : ℝ) : ℂ) * (-((σ : ℂ) + (t : ℂ) * I)) =
      ((Real.log n * (-σ) : ℝ) : ℂ) + (-((Real.log n : ℂ) * I) * (t : ℂ)) by push_cast; ring,
    Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hpos]

/-- Continuity of `RiemannZeta.dirPoly N σ` as a function of the vertical variable `t`. -/
theorem continuous_dirPoly (N : ℕ) (σ : ℝ) : Continuous (dirPoly N σ) := by
  refine continuous_finsetSum _ fun n hn ↦ ?_
  rw [show (fun t : ℝ ↦ (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))) = fun t : ℝ ↦
      ((n : ℝ) ^ (-σ) : ℝ) * Complex.exp (-((Real.log n : ℂ) * I) * (t : ℂ)) from
    funext (nat_cpow_neg_vertical (Finset.mem_Ico.mp hn).1 σ)]
  fun_prop

private lemma nat_cpow_neg_vertical_mul_conj {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (σ t : ℝ) :
    (m : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) *
        starRingEnd ℂ ((n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))) =
      (((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ) : ℝ) : ℂ) *
        Complex.exp ((((Real.log n - Real.log m : ℝ) : ℂ) * I) * (t : ℂ)) := by
  rw [nat_cpow_neg_vertical hm σ t, nat_cpow_neg_vertical hn σ t, map_mul,
    Complex.conj_ofReal, ← Complex.exp_conj, show starRingEnd ℂ (-((Real.log n : ℂ) * I) *
      (t : ℂ)) = ((Real.log n : ℂ) * I) * (t : ℂ) by
    simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring]
  calc
    (((m : ℝ) ^ (-σ) : ℝ) * Complex.exp (-((Real.log m : ℂ) * I) * (t : ℂ))) *
        (((n : ℝ) ^ (-σ) : ℝ) * Complex.exp (((Real.log n : ℂ) * I) * (t : ℂ)))
        = (((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ) : ℝ) : ℂ) *
            (Complex.exp (-((Real.log m : ℂ) * I) * (t : ℂ)) *
              Complex.exp (((Real.log n : ℂ) * I) * (t : ℂ))) := by push_cast; ring
    _ = _ := by rw [← Complex.exp_add]; congr 3; push_cast; ring

private lemma norm_integral_dirPoly_offDiag_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≠ n)
    (σ A B : ℝ) :
    ‖∫ t in A..B, (m : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) *
        starRingEnd ℂ ((n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)))‖ ≤
      2 * ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) / |Real.log n - Real.log m| := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_ne : Real.log n - Real.log m ≠ 0 := fun h ↦
    hmn (Nat.cast_injective (Real.log_injOn_pos hn_pos hm_pos (sub_eq_zero.mp h)).symm)
  let ω : ℂ := ((Real.log n - Real.log m : ℝ) : ℂ) * I
  have hω : ω ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hlog_ne) I_ne_zero
  have hω_norm : ‖ω‖ = |Real.log n - Real.log m| := by
    dsimp only [ω]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I, mul_one]
  simp_rw [nat_cpow_neg_vertical_mul_conj hm hn σ]
  rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hω, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hm_pos.le _)
      (Real.rpow_nonneg hn_pos.le _)), norm_div, hω_norm]
  have hnum : ‖Complex.exp (ω * (B : ℂ)) - Complex.exp (ω * (A : ℂ))‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq <| by
      rw [show ω * (B : ℂ) = (((Real.log n - Real.log m) * B : ℝ) : ℂ) * I by
            dsimp only [ω]; push_cast; ring,
          show ω * (A : ℂ) = (((Real.log n - Real.log m) * A : ℝ) : ℂ) * I by
            dsimp only [ω]; push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum (abs_nonneg _))
    (by positivity)).trans_eq (by ring)

private lemma sum_offDiag_symm_eq {N : ℕ} (g : ℕ → ℕ → ℝ) (hg : ∀ m n, g n m = g m n) :
    (∑ m ∈ Finset.Ico 1 N, ∑ n ∈ Finset.Ico 1 N, if m = n then 0 else g m n) =
      2 * ∑ m ∈ Finset.Ico 1 N, ∑ n ∈ Finset.Ico (m + 1) N, g m n := by
  have hsplit : ∀ m n : ℕ, (if m = n then 0 else g m n) =
      (if m < n then g m n else 0) + (if n < m then g m n else 0) := fun m n ↦ by
    rcases lt_trichotomy m n with h | rfl | h
    · simp [h, Nat.ne_of_lt h, Nat.not_lt.mpr h.le]
    · simp
    · simp [h, (Nat.ne_of_lt h).symm, Nat.not_lt.mpr h.le]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : (∑ m ∈ Finset.Ico 1 N, ∑ n ∈ Finset.Ico 1 N, if n < m then g m n else 0) =
      ∑ m ∈ Finset.Ico 1 N, ∑ n ∈ Finset.Ico 1 N, if m < n then g m n else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by rw [hg m n]
  rw [hswap, ← two_mul]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext n; simp only [Finset.mem_filter, Finset.mem_Ico]; omega)
    fun _ _ ↦ rfl

/-- Mean-square error of a Dirichlet polynomial against its diagonal sum on `[A, B]`. -/
theorem integral_dirPoly_sq_sub_diag_le (N : ℕ) (σ A B : ℝ) :
    |(∫ t in A..B, ‖dirPoly N σ t‖ ^ 2) -
        (B - A) * ∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-2 * σ)| ≤
      4 * ∑ m ∈ Finset.Ico 1 N, ∑ n ∈ Finset.Ico (m + 1) N,
        ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) / (Real.log n - Real.log m) := by
  let term : ℕ → ℝ → ℂ := fun n t ↦ (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))
  have hterm_cont : ∀ n ∈ Finset.Ico 1 N, Continuous (term n) := fun n hn ↦ by
    rw [show term n = fun t : ℝ ↦ ((n : ℝ) ^ (-σ) : ℝ) *
        Complex.exp (-((Real.log n : ℂ) * I) * (t : ℂ)) from
      funext (nat_cpow_neg_vertical (Finset.mem_Ico.mp hn).1 σ)]
    fun_prop
  have hprod_sum : ∀ t : ℝ, ((‖dirPoly N σ t‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ Finset.Ico 1 N, ∑ n ∈ Finset.Ico 1 N, term m t * starRingEnd ℂ (term n t) := fun t ↦ by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, dirPoly, map_sum, Finset.sum_mul_sum]
  have hint2 : ∀ m ∈ Finset.Ico 1 N, ∀ n ∈ Finset.Ico 1 N,
      IntervalIntegrable (fun t : ℝ ↦ term m t * starRingEnd ℂ (term n t)) volume A B :=
    fun m hm n hn ↦
      ((hterm_cont m hm).mul
        (Complex.continuous_conj.comp (hterm_cont n hn))).intervalIntegrable A B
  have hint1 : ∀ m ∈ Finset.Ico 1 N, IntervalIntegrable
      (fun t : ℝ ↦ ∑ n ∈ Finset.Ico 1 N, term m t * starRingEnd ℂ (term n t)) volume A B :=
    fun m hm ↦ (continuous_finsetSum _ fun n hn ↦
      (hterm_cont m hm).mul (Complex.continuous_conj.comp (hterm_cont n hn))).intervalIntegrable A B
  have hint_eq : ((∫ t in A..B, ‖dirPoly N σ t‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ Finset.Ico 1 N, ∑ n ∈ Finset.Ico 1 N,
        ∫ t in A..B, term m t * starRingEnd ℂ (term n t) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hprod_sum]
    rw [intervalIntegral.integral_finsetSum hint1]
    exact Finset.sum_congr rfl fun m hm ↦ intervalIntegral.integral_finsetSum (hint2 m hm)
  have hdiag : ∀ m ∈ Finset.Ico 1 N, ∫ t in A..B, term m t * starRingEnd ℂ (term m t) =
      (((B - A) * (m : ℝ) ^ (-2 * σ) : ℝ) : ℂ) := fun m hm ↦ by
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    have hpt : (fun t : ℝ ↦ term m t * starRingEnd ℂ (term m t)) =
        fun _ : ℝ ↦ (((m : ℝ) ^ (-2 * σ) : ℝ) : ℂ) := funext fun t ↦ by
      rw [nat_cpow_neg_vertical_mul_conj hm1 hm1 σ t, sub_self, Complex.ofReal_zero, zero_mul,
        zero_mul, Complex.exp_zero, mul_one, ← Real.rpow_add (Nat.cast_pos.mpr hm1),
        show -σ + -σ = -2 * σ by ring]
    rw [hpt, intervalIntegral.integral_const, Complex.real_smul]; push_cast; ring
  have hsub_eq :
      (((∫ t in A..B, ‖dirPoly N σ t‖ ^ 2) -
          (B - A) * ∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-2 * σ) : ℝ) : ℂ) =
        ∑ m ∈ Finset.Ico 1 N, ∑ n ∈ Finset.Ico 1 N,
          if m = n then 0 else ∫ t in A..B, term m t * starRingEnd ℂ (term n t) := by
    rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sum, hint_eq, Finset.mul_sum]
    have hdiag_sum :
        (∑ m ∈ Finset.Ico 1 N, ((B - A : ℝ) : ℂ) * (((m : ℝ) ^ (-2 * σ) : ℝ) : ℂ)) =
          ∑ m ∈ Finset.Ico 1 N, ∑ n ∈ Finset.Ico 1 N,
            if m = n then ∫ t in A..B, term m t * starRingEnd ℂ (term n t) else 0 := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      simp only [Finset.sum_ite_eq, hm, ↓reduceIte, hdiag m hm, Complex.ofReal_mul]
    rw [hdiag_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> ring
  let g : ℕ → ℕ → ℝ := fun m n ↦ 2 * ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) / |Real.log n - Real.log m|
  have hg_symm : ∀ m n, g n m = g m n := fun m n ↦ by
    dsimp only [g]; rw [mul_comm ((n : ℝ) ^ (-σ)), abs_sub_comm]
  rw [show |(∫ t in A..B, ‖dirPoly N σ t‖ ^ 2) -
      (B - A) * ∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-2 * σ)| =
      ‖(((∫ t in A..B, ‖dirPoly N σ t‖ ^ 2) -
        (B - A) * ∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-2 * σ) : ℝ) : ℂ)‖ by
    rw [Complex.norm_real, Real.norm_eq_abs], hsub_eq]
  calc
    ‖∑ m ∈ Finset.Ico 1 N, ∑ n ∈ Finset.Ico 1 N,
        if m = n then 0 else ∫ t in A..B, term m t * starRingEnd ℂ (term n t)‖
        ≤ ∑ m ∈ Finset.Ico 1 N, ∑ n ∈ Finset.Ico 1 N, if m = n then 0 else g m n :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun n hn ↦ by
              split_ifs with hmn
              · simp
              · exact norm_integral_dirPoly_offDiag_le (Finset.mem_Ico.mp hm).1
                  (Finset.mem_Ico.mp hn).1 hmn σ A B))
    _ = 2 * ∑ m ∈ Finset.Ico 1 N, ∑ n ∈ Finset.Ico (m + 1) N, g m n :=
        sum_offDiag_symm_eq g hg_symm
    _ = 4 * ∑ m ∈ Finset.Ico 1 N, ∑ n ∈ Finset.Ico (m + 1) N,
          ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) / (Real.log n - Real.log m) := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun n hn ↦ ?_
        have hlog_pos : 0 < Real.log n - Real.log m :=
          sub_pos.mpr (Real.log_lt_log (Nat.cast_pos.mpr (Finset.mem_Ico.mp hm).1)
            (by exact_mod_cast (Finset.mem_Ico.mp hn).1))
        dsimp only [g]; rw [abs_of_pos hlog_pos]; ring

/-- General off-diagonal sum bound splitting into the near range $m < n < 2m$ and far range
$2m \le n$. -/
theorem sum_offDiag_le {σ : ℝ} (hσ : 0 < σ) (N : ℕ) :
    (∑ m ∈ Finset.Ico 1 N, ∑ n ∈ Finset.Ico (m + 1) N,
        ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) / (Real.log n - Real.log m)) ≤
      2 * ∑ m ∈ Finset.Ico 1 N, (m : ℝ) ^ (1 - 2 * σ) * (1 + Real.log m) +
        (Real.log 2)⁻¹ * (∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-σ)) ^ 2 := by
  let f : ℕ → ℕ → ℝ := fun m n ↦ ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) / (Real.log n - Real.log m)
  have hnear : ∀ m ∈ Finset.Ico 1 N, (∑ n ∈ Finset.Ico (m + 1) (min (2 * m) N), f m n) ≤
      2 * ((m : ℝ) ^ (1 - 2 * σ) * (1 + Real.log m)) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hpt : ∀ n ∈ Finset.Ico (m + 1) (min (2 * m) N),
        f m n ≤ 2 * (m : ℝ) ^ (1 - 2 * σ) * ((n - m : ℝ)⁻¹) := fun n hn ↦ by
      rw [Finset.mem_Ico] at hn
      have hn_gt : (m : ℝ) < n := by exact_mod_cast hn.1
      have hn_lt2 : (n : ℝ) < 2 * m := by exact_mod_cast (lt_of_lt_of_le hn.2 (min_le_left _ _))
      have hn_pos : (0 : ℝ) < n := hm_pos.trans hn_gt
      have hlog_ge : ((n : ℝ) - m) / n ≤ Real.log n - Real.log m := by
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hn_pos hm_pos)
        rw [inv_div, Real.log_div hn_pos.ne' hm_pos.ne'] at h1
        have hsub : 1 - (m : ℝ) / n = ((n : ℝ) - m) / n := by field_simp
        linarith
      have hsub_pos : 0 < (n : ℝ) - m := sub_pos.mpr hn_gt
      have hlog_pos : 0 < Real.log n - Real.log m :=
        lt_of_lt_of_le (div_pos hsub_pos hn_pos) hlog_ge
      have hnrpow : (n : ℝ) ^ (-σ) ≤ (m : ℝ) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos hm_pos hn_gt.le (by linarith)
      have hdiv_log : 1 / (Real.log n - Real.log m) ≤ n / (n - m) := by
        rw [div_le_div_iff₀ hlog_pos hsub_pos, one_mul]
        calc
          (n : ℝ) - m = n * (((n : ℝ) - m) / n) := by field_simp
          _ ≤ n * (Real.log n - Real.log m) := by gcongr
      have hmpow : (m : ℝ) ^ (-σ) * (m : ℝ) ^ (-σ) * (m : ℝ) = (m : ℝ) ^ (1 - 2 * σ) := by
        nth_rw 3 [← Real.rpow_one (m : ℝ)]
        rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]; ring_nf
      calc
        f m n = ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) * (1 / (Real.log n - Real.log m)) := by
            dsimp only [f]; ring
        _ ≤ ((m : ℝ) ^ (-σ) * (m : ℝ) ^ (-σ)) * ((n : ℝ) / (n - m)) := by gcongr
        _ ≤ ((m : ℝ) ^ (-σ) * (m : ℝ) ^ (-σ)) * ((2 * m : ℝ) / (n - m)) := by gcongr
        _ = 2 * (m : ℝ) ^ (1 - 2 * σ) * ((n - m : ℝ)⁻¹) := by
            rw [div_eq_mul_inv]; linear_combination hmpow * (2 * ((n : ℝ) - m)⁻¹)
    have hsum_harm : (∑ n ∈ Finset.Ico (m + 1) (min (2 * m) N), ((n - m : ℝ)⁻¹)) ≤
        1 + Real.log m := by
      let M : ℕ := min (2 * m) N - m
      have hreindex : (∑ n ∈ Finset.Ico (m + 1) (min (2 * m) N), ((n - m : ℝ)⁻¹)) =
          ∑ k ∈ Finset.Ico 1 M, ((k : ℝ)⁻¹) := by
        by_cases hle : m + 1 ≤ min (2 * m) N
        · have hM_eq : M + m = min (2 * m) N := by dsimp only [M]; omega
          rw [show m + 1 = 1 + m by omega, ← hM_eq,
            ← Finset.sum_Ico_add' (fun n : ℕ ↦ ((n : ℝ) - m)⁻¹) 1 M m]
          exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring_nf
        · have hM0 : M = 0 := by dsimp only [M]; omega
          rw [Finset.Ico_eq_empty_of_le (by omega), hM0]; simp
      have hsub_harm : (∑ k ∈ Finset.Ico 1 M, ((k : ℝ)⁻¹)) ≤ (harmonic m : ℝ) := by
        rw [harmonic_eq_sum_Icc, Rat.cast_sum]
        simp only [Rat.cast_inv, Rat.cast_natCast]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_Icc.mpr
          ⟨(Finset.mem_Ico.mp hk).1, by
            have := (Finset.mem_Ico.mp hk).2; dsimp only [M] at this; omega⟩)
          (fun _ _ _ ↦ by positivity)
      exact hreindex.le.trans (hsub_harm.trans (harmonic_le_one_add_log m))
    calc
      ∑ n ∈ Finset.Ico (m + 1) (min (2 * m) N), f m n
          ≤ 2 * (m : ℝ) ^ (1 - 2 * σ) * ∑ n ∈ Finset.Ico (m + 1) (min (2 * m) N), ((n - m : ℝ)⁻¹) :=
            (Finset.sum_le_sum hpt).trans_eq (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ((m : ℝ) ^ (1 - 2 * σ) * (1 + Real.log m)) :=
          (mul_le_mul_of_nonneg_left hsum_harm (by positivity)).trans_eq (by ring)
  have hfar : ∀ m ∈ Finset.Ico 1 N, (∑ n ∈ Finset.Ico (2 * m) N, f m n) ≤
      (Real.log 2)⁻¹ * ((m : ℝ) ^ (-σ) * ∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-σ)) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hpt : ∀ n ∈ Finset.Ico (2 * m) N,
        f m n ≤ (Real.log 2)⁻¹ * ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) := fun n hn ↦ by
      rw [Finset.mem_Ico] at hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hlog_ge : Real.log 2 ≤ Real.log n - Real.log m := by
        rw [← Real.log_div hn_pos.ne' hm_pos.ne']
        exact Real.log_le_log zero_lt_two ((le_div_iff₀ hm_pos).mpr (by exact_mod_cast hn.1))
      exact (div_le_div_of_nonneg_left (by positivity) hlog2_pos hlog_ge).trans_eq
        (by rw [div_eq_mul_inv, mul_comm])
    have hsub_far : (∑ n ∈ Finset.Ico (2 * m) N, (n : ℝ) ^ (-σ)) ≤
        ∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-σ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ Finset.mem_Ico.mpr
        ⟨by have := (Finset.mem_Ico.mp hn).1; omega, (Finset.mem_Ico.mp hn).2⟩)
        (fun _ _ _ ↦ by positivity)
    exact ((Finset.sum_le_sum hpt).trans_eq (by rw [← Finset.mul_sum, ← Finset.mul_sum])).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub_far (by positivity))
        (inv_nonneg.mpr hlog2_pos.le))
  have hsplit_inner : ∀ m ∈ Finset.Ico 1 N, (∑ n ∈ Finset.Ico (m + 1) N, f m n) =
      (∑ n ∈ Finset.Ico (m + 1) (min (2 * m) N), f m n) +
        (∑ n ∈ Finset.Ico (2 * m) N, f m n) := fun m hm ↦ by
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    by_cases h2m : 2 * m ≤ N
    · rw [min_eq_left h2m]; exact (Finset.sum_Ico_consecutive (f := f m) (by omega) h2m).symm
    · have hNlt : N < 2 * m := lt_of_not_ge h2m
      rw [min_eq_right hNlt.le, Finset.Ico_eq_empty_of_le hNlt.le, Finset.sum_empty, add_zero]
  calc
    ∑ m ∈ Finset.Ico 1 N, ∑ n ∈ Finset.Ico (m + 1) N, f m n
        = (∑ m ∈ Finset.Ico 1 N, ∑ n ∈ Finset.Ico (m + 1) (min (2 * m) N), f m n) +
            ∑ m ∈ Finset.Ico 1 N, ∑ n ∈ Finset.Ico (2 * m) N, f m n := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl hsplit_inner
    _ ≤ 2 * ∑ m ∈ Finset.Ico 1 N, (m : ℝ) ^ (1 - 2 * σ) * (1 + Real.log m) +
          (Real.log 2)⁻¹ * (∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-σ)) ^ 2 := by
        have h1 := add_le_add (Finset.sum_le_sum hnear) (Finset.sum_le_sum hfar)
        rwa [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← sq] at h1

/-- Integral comparison bound for $\sum_{1 \le n < N} n^{-p}$ when $0 < p < 1$. -/
theorem sum_Ico_rpow_neg_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-p)) ≤ 1 + (N : ℝ) ^ (1 - p) / (1 - p) := by
  rcases eq_or_lt_of_le hN with rfl | hgt
  · simp only [Finset.Ico_self, Finset.sum_empty, Nat.cast_one, Real.one_rpow]; positivity
  · have hIco : Finset.Ico 1 N = insert 1 (Finset.Ico 2 N) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hshift : (∑ n ∈ Finset.Ico 2 N, (n : ℝ) ^ (-p)) =
        ∑ i ∈ Finset.Ico 1 (N - 1), ((i + 1 : ℕ) : ℝ) ^ (-p) := by
      have hN1 : N = (N - 1) + 1 := by omega
      nth_rw 1 [show (2 : ℕ) = 1 + 1 from rfl, hN1]
      rw [← Finset.sum_Ico_add' (fun i : ℕ ↦ (i : ℝ) ^ (-p)) 1 (N - 1) 1]
    have hanti : AntitoneOn (fun x : ℝ ↦ x ^ (-p))
        (Set.Icc ((1 : ℕ) : ℝ) ((N - 1 : ℕ) : ℝ)) := fun x hx y _ hxy ↦
      Real.rpow_le_rpow_of_nonpos (by rw [Nat.cast_one] at hx; linarith [hx.1]) hxy (by linarith)
    have hint_le : (∑ i ∈ Finset.Ico 1 (N - 1), ((i + 1 : ℕ) : ℝ) ^ (-p)) ≤
        ∫ x in (1 : ℝ)..((N - 1 : ℕ) : ℝ), x ^ (-p) := by
      simpa using hanti.sum_le_integral_Ico (show 1 ≤ N - 1 by omega)
    have hint_eval : ∫ x in (1 : ℝ)..((N - 1 : ℕ) : ℝ), x ^ (-p) =
        (((N - 1 : ℕ) : ℝ) ^ (1 - p) - 1) / (1 - p) := by
      rw [integral_rpow (r := -p) (Or.inl (by linarith))]; simp [show -p + 1 = 1 - p by ring]
    have hN_le : ((N - 1 : ℕ) : ℝ) ^ (1 - p) ≤ (N : ℝ) ^ (1 - p) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le N 1) (by linarith)
    rw [hIco, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow, hshift]
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    calc
      1 + ∑ i ∈ Finset.Ico 1 (N - 1), ((i + 1 : ℕ) : ℝ) ^ (-p)
          ≤ 1 + (((N - 1 : ℕ) : ℝ) ^ (1 - p) - 1) / (1 - p) := by linarith
      _ ≤ 1 + (N : ℝ) ^ (1 - p) / (1 - p) := by gcongr; linarith

/-- Harmonic bound for $\sum_{1 \le n < N} n^{-1} \le 1 + \log N$. -/
theorem sum_Ico_rpow_neg_one_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-(1 : ℝ))) ≤ 1 + Real.log N := by
  rcases eq_or_lt_of_le hN with rfl | hgt
  · simp
  · have hIco_eq : Finset.Ico 1 N = Finset.Icc 1 (N - 1) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    have hharm : (∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-(1 : ℝ))) = (harmonic (N - 1) : ℝ) := by
      rw [hIco_eq, harmonic_eq_sum_Icc, Rat.cast_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [Real.rpow_neg_one]; simp
    exact hharm.le.trans ((harmonic_le_one_add_log (N - 1)).trans (add_le_add le_rfl
      (Real.log_le_log (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hgt))
        (by exact_mod_cast Nat.sub_le N 1))))

/-- Integral tail bound for $\sum_{m=0}^\infty (N + m)^{-p}$ when $p > 1$ and $N \ge 1$. -/
theorem tsum_tail_rpow_neg_le {p : ℝ} (hp : 1 < p) {N : ℕ} (hN : 1 ≤ N) :
    (∑' m : ℕ, ((N + m : ℕ) : ℝ) ^ (-p)) ≤ (1 + 1 / (p - 1)) * (N : ℝ) ^ (1 - p) := by
  have hp_pos : 0 < p - 1 := sub_pos.mpr hp
  have hsumm : Summable fun m : ℕ ↦ ((N + m : ℕ) : ℝ) ^ (-p) :=
    (Real.summable_nat_rpow.mpr (by linarith)).comp_injective (fun a b h ↦ by omega)
  refine hsumm.tsum_le_of_sum_le fun s ↦ ?_
  obtain ⟨M, hM⟩ := Finset.exists_nat_subset_range s
  have hsplit : (∑ m ∈ Finset.range (M + 1), ((N + m : ℕ) : ℝ) ^ (-p)) =
      (N : ℝ) ^ (-p) + ∑ i ∈ Finset.Ico N (N + M), ((i + 1 : ℕ) : ℝ) ^ (-p) := by
    rw [Finset.sum_range_succ', add_comm (∑ i ∈ Finset.range M, _), Nat.add_zero]
    congr 1; rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [add_assoc]
  have hanti : AntitoneOn (fun x : ℝ ↦ x ^ (-p)) (Set.Icc (N : ℝ) ((N + M : ℕ) : ℝ)) :=
    fun x hx y _ hxy ↦ Real.rpow_le_rpow_of_nonpos
      ((Nat.cast_pos.mpr hN).trans_le hx.1) hxy (by linarith)
  have hint_le : (∑ i ∈ Finset.Ico N (N + M), ((i + 1 : ℕ) : ℝ) ^ (-p)) ≤
      ∫ x in (N : ℝ)..((N + M : ℕ) : ℝ), x ^ (-p) := by
    simpa using hanti.sum_le_integral_Ico (Nat.le_add_right N M)
  have h0_notin : (0 : ℝ) ∉ [[(N : ℝ), ((N + M : ℕ) : ℝ)]] := by
    rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_add_right N M), Set.mem_Icc]
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    intro h; linarith
  have hint_eval : ∫ x in (N : ℝ)..((N + M : ℕ) : ℝ), x ^ (-p) =
      ((N : ℝ) ^ (1 - p) - ((N + M : ℕ) : ℝ) ^ (1 - p)) / (p - 1) := by
    rw [integral_rpow (r := -p) (Or.inr ⟨by linarith, h0_notin⟩), show -p + 1 = 1 - p by ring,
      ← neg_div_neg_eq]; ring
  have hs_le : (∑ m ∈ s, ((N + m : ℕ) : ℝ) ^ (-p)) ≤
      ∑ m ∈ Finset.range (M + 1), ((N + m : ℕ) : ℝ) ^ (-p) :=
    Finset.sum_le_sum_of_subset_of_nonneg (hM.trans (Finset.range_mono (Nat.le_succ M)))
      (fun _ _ _ ↦ by positivity)
  have hN_pow : (N : ℝ) ^ (-p) ≤ (N : ℝ) ^ (1 - p) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)
  have htail_nn : 0 ≤ ((N + M : ℕ) : ℝ) ^ (1 - p) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc
    ∑ m ∈ s, ((N + m : ℕ) : ℝ) ^ (-p)
        ≤ (N : ℝ) ^ (-p) + ∑ i ∈ Finset.Ico N (N + M), ((i + 1 : ℕ) : ℝ) ^ (-p) :=
          hs_le.trans_eq hsplit
    _ ≤ (N : ℝ) ^ (1 - p) + ((N : ℝ) ^ (1 - p) - ((N + M : ℕ) : ℝ) ^ (1 - p)) / (p - 1) := by
        linarith [hN_pow, hint_le, hint_eval]
    _ ≤ (N : ℝ) ^ (1 - p) + (N : ℝ) ^ (1 - p) / (p - 1) := by gcongr; linarith
    _ = (1 + 1 / (p - 1)) * (N : ℝ) ^ (1 - p) := by ring

/-- Equivalence between `Finset.Ico 1 N` and `Finset.range N` sums of nonzero powers. -/
theorem sum_Ico_rpow_eq_range (p : ℝ) (hp : p ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ p) = ∑ n ∈ Finset.range N, (n : ℝ) ^ p := by
  rcases eq_or_lt_of_le hN with rfl | hgt
  · simp [Real.zero_rpow hp]
  · have h0 : Finset.range N = insert 0 (Finset.Ico 1 N) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [h0, Finset.sum_insert (by simp), Nat.cast_zero, Real.zero_rpow hp, zero_add]

/-- Partial-sum upper bound and tail error bound for $\sum_{1 \le n < N} n^{-2\sigma}$ against
$\mathrm{Re}(\zeta(2\sigma))$. -/
theorem dirPoly_diag_bounds {σ : ℝ} (hσ : 1 / 2 < σ) {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-2 * σ)) ≤ (riemannZeta ((2 * σ : ℝ) : ℂ)).re ∧
      (riemannZeta ((2 * σ : ℝ) : ℂ)).re - ∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-2 * σ) ≤
        (1 + 1 / (2 * σ - 1)) * (N : ℝ) ^ (1 - 2 * σ) := by
  have hhs := TauCeti.hasSum_nat_rpow_neg_riemannZeta_re (s := 2 * σ) (by linarith)
  have hpow : (∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-2 * σ)) =
      ∑ n ∈ Finset.range N, (n : ℝ) ^ (-(2 * σ)) := by
    rw [show -2 * σ = -(2 * σ) by ring]; exact sum_Ico_rpow_eq_range _ (by linarith) hN
  rw [hpow, ← hhs.tsum_eq]
  refine ⟨hhs.summable.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _, ?_⟩
  have hpart := hhs.summable.sum_add_tsum_nat_add N
  rw [← hpart, add_sub_cancel_left]
  simpa [Nat.add_comm] using tsum_tail_rpow_neg_le (p := 2 * σ) (by linarith) hN

/-- Elementary logarithm bound $\log x \le x^\eta / \eta$ for $\eta > 0$ and $x \ge 1$. -/
theorem log_le_rpow_div {η x : ℝ} (hη : 0 < η) (hx : 1 ≤ x) : Real.log x ≤ x ^ η / η := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith) η)
  rw [Real.log_rpow (by linarith)] at h1
  exact (le_div_iff₀ hη).mpr (by linarith)

/-- Bounds on the ceiling truncation length $N = \lceil A^{1+\alpha}\rceil_+$ for $A \ge 2$ and
$\alpha > 0$. -/
theorem ceil_rpow_bounds {A α : ℝ} (hA : 2 ≤ A) (hα : 0 < α) :
    1 ≤ ⌈A ^ (1 + α)⌉₊ ∧ A ^ (1 + α) ≤ (⌈A ^ (1 + α)⌉₊ : ℝ) ∧
      (⌈A ^ (1 + α)⌉₊ : ℝ) ≤ 2 * A ^ (1 + α) := by
  have hA1 : 1 ≤ A := by linarith
  have hApow : 2 ≤ A ^ (1 + α) :=
    (by norm_num : (2 : ℝ) = 2 ^ (1 : ℝ)) ▸ (Real.rpow_le_rpow (by norm_num) hA zero_le_one).trans
      (Real.rpow_le_rpow_of_exponent_le hA1 (by linarith))
  have hN_ge : A ^ (1 + α) ≤ (⌈A ^ (1 + α)⌉₊ : ℝ) := Nat.le_ceil _
  exact ⟨by exact_mod_cast (by linarith : (1 : ℝ) < ⌈A ^ (1 + α)⌉₊).le, hN_ge,
    by linarith [Nat.ceil_lt_add_one (show 0 ≤ A ^ (1 + α) by positivity)]⟩

/-- Combining diagonal tail and off-diagonal bounds into the block error for
`RiemannZeta.dirPoly`. -/
theorem dirPoly_block_error_le {σ M E_diag E_near E_far : ℝ} {N : ℕ} {A B : ℝ}
    (hσ : 0 < σ) (hAB : A ≤ B) (hdiag_nn : ∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-2 * σ) ≤ M)
    (hdiag : (B - A) * (M - ∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-2 * σ)) ≤ E_diag)
    (hnear : ∑ m ∈ Finset.Ico 1 N, (m : ℝ) ^ (1 - 2 * σ) * (1 + Real.log m) ≤ E_near)
    (hfar : (∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-σ)) ^ 2 ≤ E_far) :
    |(∫ t in A..B, ‖dirPoly N σ t‖ ^ 2) - (B - A) * M| ≤
      E_diag + 4 * (2 * E_near + (Real.log 2)⁻¹ * E_far) := by
  have hsplit : (∫ t in A..B, ‖dirPoly N σ t‖ ^ 2) - (B - A) * M =
      ((∫ t in A..B, ‖dirPoly N σ t‖ ^ 2) -
          (B - A) * ∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-2 * σ)) -
        (B - A) * (M - ∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-2 * σ)) := by ring
  have hdiag_abs : |(B - A) * (M - ∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-2 * σ))| =
      (B - A) * (M - ∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-2 * σ)) :=
    abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hAB) (sub_nonneg.mpr hdiag_nn))
  have hlog2 : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_pos one_lt_two).le
  have hoff := (integral_dirPoly_sq_sub_diag_le N σ A B).trans
    (mul_le_mul_of_nonneg_left ((sum_offDiag_le hσ N).trans
      (add_le_add (mul_le_mul_of_nonneg_left hnear zero_le_two)
        (mul_le_mul_of_nonneg_left hfar hlog2))) (by norm_num))
  rw [hsplit]; exact (abs_sub _ _).trans (by linarith [hdiag_abs])

/-- Uniform Euler–Maclaurin approximation bound for $\zeta(\sigma + i t) - D_N(\sigma + i t)$ on
dyadic intervals $[A, 2A]$ when $1/2 < \sigma \le 1$. -/
theorem exists_norm_riemannZeta_sub_dirPoly_le
    {σ γ : ℝ} (hσ₀ : 1 / 2 < σ) (hσ₁ : σ ≤ 1) (hγ₁ : γ ≤ 1) (hγ_lt : σ < 1 → γ ≤ 1 / 2) :
    ∃ C > 0, ∀ A : ℝ, 2 ≤ A → ∀ t ∈ Set.Icc A (2 * A),
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I) -
          dirPoly ⌈A ^ (1 + (σ - 1 / 2) / 2)⌉₊ σ t‖ ≤ C * A ^ (-γ) := by
  let α : ℝ := (σ - 1 / 2) / 2
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  let r : ℕ := ⌈1 / α⌉₊ + 1
  have hr1 : 1 ≤ r := by omega
  have hden_pos : 0 < σ + (2 * r : ℝ) - 1 := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    linarith
  let C_bern : ℝ := ∑ k ∈ Finset.Icc 1 r,
    |(bernoulli (2 * k) : ℝ)| / ((2 * k).factorial : ℝ) * ((2 * r + 3 : ℝ) ^ (2 * k - 1))
  let C_rem : ℝ := |(bernoulli (2 * r) : ℝ)| / ((2 * r).factorial : ℝ) *
    ((2 * r + 3 : ℝ) ^ (2 * r)) / (σ + (2 * r : ℝ) - 1)
  have hC_bern_nn : 0 ≤ C_bern := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hC_rem_nn : 0 ≤ C_rem := div_nonneg (by positivity) hden_pos.le
  refine ⟨2 + 1 / 2 + C_bern + C_rem, by linarith, fun A hA t ht ↦ ?_⟩
  let N : ℕ := ⌈A ^ (1 + α)⌉₊
  let s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hA_pos : 0 < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  obtain ⟨hN1, hN_ge, hN_le⟩ := ceil_rpow_bounds hA hα_pos
  change 1 ≤ N at hN1
  change A ^ (1 + α) ≤ (N : ℝ) at hN_ge
  change (N : ℝ) ≤ 2 * A ^ (1 + α) at hN_le
  have hs_re : 0 < s.re := by simp [s]; linarith
  have hs_ne1 : s ≠ 1 := vertical_ne_one_of_one_le σ (t := t) (by linarith [hA, ht.1])
  have hrem := Complex.norm_riemannZeta_sub_zetaEMMain_le (s := s) hr1 hN1 hs_re hs_ne1
  have hpoch_le : ∀ m : ℕ, m ≤ 2 * r →
      ‖Complex.ascPochhammer s m‖ ≤ ((2 * r + 3 : ℝ) * A) ^ m := fun m hm ↦ by
    rw [Complex.norm_ascPochhammer]
    calc
      ∏ j ∈ Finset.range m, ‖s + (j : ℂ)‖
          ≤ ∏ _j ∈ Finset.range m, ((2 * r + 3 : ℝ) * A) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦ ?_
            have hj_le : (j : ℝ) ≤ 2 * r := by
              exact_mod_cast (Finset.mem_range.mp hj).le.trans hm
            have hadd : s + (j : ℂ) = (((σ + (j : ℝ) : ℝ) : ℂ)) + (t : ℂ) * I := by
              dsimp only [s]; push_cast; ring
            calc
              ‖s + (j : ℂ)‖ ≤ ‖(((σ + (j : ℝ) : ℝ) : ℂ))‖ + ‖(t : ℂ) * I‖ := by
                  rw [hadd]; exact norm_add_le _ _
              _ = |σ + (j : ℝ)| + |t| := by
                  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
                    Real.norm_eq_abs, norm_I, mul_one]
              _ ≤ (1 + 2 * r) + 2 * A := by
                  rw [abs_of_nonneg (by positivity), abs_of_pos (hA_pos.trans_le ht.1)]
                  linarith [ht.2]
              _ ≤ (2 * r + 3 : ℝ) * A := by nlinarith
      _ = ((2 * r + 3 : ℝ) * A) ^ m := by simp
  have hN_rpow_le : ∀ e : ℝ, e ≤ 0 → (N : ℝ) ^ e ≤ A ^ ((1 + α) * e) := fun e he ↦
    (Real.rpow_le_rpow_of_nonpos (by positivity) hN_ge he).trans_eq
      (Real.rpow_mul hA_pos.le _ _).symm
  have hpole : ‖(N : ℂ) ^ (1 - s) / (s - 1)‖ ≤ 2 * A ^ (-γ) := by
    have hden : A ≤ ‖s - 1‖ := by
      have h1 := Complex.abs_im_le_norm (s - 1)
      rw [show (s - 1).im = t by simp [s], abs_of_pos (hA_pos.trans_le ht.1)] at h1
      exact ht.1.trans h1
    have hpole_exp : (1 + α) * (1 - σ) - 1 ≤ -γ := by
      rcases eq_or_lt_of_le hσ₁ with rfl | hlt
      · linarith
      · have := hγ_lt hlt; dsimp only [α]; nlinarith
    have h2le : (2 : ℝ) ^ (1 - σ) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 2)
    have hre1 : (1 - s).re = 1 - σ := by simp [s]
    rw [norm_div, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
      hre1]
    calc
      (N : ℝ) ^ (1 - σ) / ‖s - 1‖ ≤ (2 * A ^ (1 + α)) ^ (1 - σ) / A :=
          div_le_div₀ (by positivity) (Real.rpow_le_rpow (by positivity) hN_le (by linarith))
            hA_pos hden
      _ = 2 ^ (1 - σ) * A ^ ((1 + α) * (1 - σ) - 1) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hA_pos.le,
            Real.rpow_sub hA_pos, Real.rpow_one, mul_div_assoc]
      _ ≤ 2 * A ^ (-γ) :=
          mul_le_mul h2le (Real.rpow_le_rpow_of_exponent_le hA1 hpole_exp)
            (by positivity) (by norm_num)
  have hhalf : ‖(1 / 2 : ℂ) * (N : ℂ) ^ (-s)‖ ≤ (1 / 2 : ℝ) * A ^ (-γ) := by
    have hhalf_exp : -(1 + α) * σ ≤ -γ := by
      rcases eq_or_lt_of_le hσ₁ with rfl | hlt
      · linarith
      · have := hγ_lt hlt; nlinarith
    have hre2 : (-s).re = -σ := by simp [s]
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
      show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, hre2]
    exact mul_le_mul_of_nonneg_left ((hN_rpow_le (-σ) (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le hA1 (by linarith))) (by norm_num)
  have hbern : ‖∑ k ∈ Finset.Icc 1 r, ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
      Complex.ascPochhammer s (2 * k - 1) * (N : ℂ) ^ (-(s + (2 * k - 1 : ℕ)))‖ ≤
      C_bern * A ^ (-γ) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk ↦ ?_).trans_eq
      (Finset.sum_mul _ _ _).symm)
    have hk_le : k ≤ r := (Finset.mem_Icc.mp hk).2
    have hk_ge : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hre : (-(s + ((2 * k - 1 : ℕ) : ℂ))).re = -(σ + ((2 * k - 1 : ℕ) : ℝ)) := by simp [s]
    have hk_exp : ((2 * k - 1 : ℕ) : ℝ) + (1 + α) * (-(σ + ((2 * k - 1 : ℕ) : ℝ))) ≤ -γ := by
      have hk1 : (1 : ℝ) ≤ ((2 * k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k - 1)
      rcases eq_or_lt_of_le hσ₁ with rfl | hlt
      · nlinarith
      · have := hγ_lt hlt; nlinarith
    have hprod_le :
        ‖Complex.ascPochhammer s (2 * k - 1)‖ * (N : ℝ) ^ (-(σ + ((2 * k - 1 : ℕ) : ℝ))) ≤
          (2 * r + 3 : ℝ) ^ (2 * k - 1) * A ^ (-γ) := by
      calc
        ‖Complex.ascPochhammer s (2 * k - 1)‖ * (N : ℝ) ^ (-(σ + ((2 * k - 1 : ℕ) : ℝ)))
            ≤ ((2 * r + 3 : ℝ) * A) ^ (2 * k - 1) *
                A ^ ((1 + α) * (-(σ + ((2 * k - 1 : ℕ) : ℝ)))) :=
              mul_le_mul (hpoch_le (2 * k - 1) (by omega)) (hN_rpow_le _ (by linarith))
                (by positivity) (by positivity)
        _ = (2 * r + 3 : ℝ) ^ (2 * k - 1) *
              A ^ (((2 * k - 1 : ℕ) : ℝ) + (1 + α) * (-(σ + ((2 * k - 1 : ℕ) : ℝ)))) := by
            rw [mul_pow, ← Real.rpow_natCast A (2 * k - 1),
              mul_assoc ((2 * r + 3 : ℝ) ^ (2 * k - 1)), ← Real.rpow_add hA_pos]
        _ ≤ (2 * r + 3 : ℝ) ^ (2 * k - 1) * A ^ (-γ) := by gcongr
    rw [norm_mul, norm_mul, norm_div, Complex.norm_ratCast, Complex.norm_natCast,
      ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hre, mul_assoc]
    have hcoeff : 0 ≤ |(bernoulli (2 * k) : ℝ)| / ((2 * k).factorial : ℝ) := by positivity
    exact (mul_le_mul_of_nonneg_left hprod_le hcoeff).trans_eq (by ring)
  have hrem_le : ‖riemannZeta s - Complex.zetaEMMain r N s‖ ≤ C_rem * A ^ (-γ) := by
    have hsre : s.re = σ := by simp [s]
    rw [hsre] at hrem
    have hrem_exp : (2 * r : ℝ) - (1 + α) * (σ + (2 * r : ℝ) - 1) ≤ -γ := by
      have hα2r : 2 ≤ α * (2 * (r : ℝ) - 1) := by
        have : (1 : ℝ) / α + 1 ≤ (r : ℝ) := by have := Nat.le_ceil (1 / α); push_cast [r]; linarith
        nlinarith [mul_div_cancel₀ (1 : ℝ) hα_pos.ne']
      nlinarith
    have hN_rem := hN_rpow_le (-(σ + (2 * r : ℝ) - 1)) (by linarith)
    calc
      ‖riemannZeta s - Complex.zetaEMMain r N s‖
          ≤ |(bernoulli (2 * r) : ℝ)| / ((2 * r).factorial : ℝ) / (σ + (2 * r : ℝ) - 1) *
              (‖Complex.ascPochhammer s (2 * r)‖ * (N : ℝ) ^ (-(σ + (2 * r : ℝ) - 1))) :=
            hrem.trans_eq (by
              rw [Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv, mul_inv,
                div_eq_mul_inv, div_eq_mul_inv]
              ring)
      _ ≤ |(bernoulli (2 * r) : ℝ)| / ((2 * r).factorial : ℝ) / (σ + (2 * r : ℝ) - 1) *
            (((2 * r + 3 : ℝ) * A) ^ (2 * r) * A ^ ((1 + α) * (-(σ + (2 * r : ℝ) - 1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hpoch_le (2 * r) le_rfl) hN_rem
            (by positivity) (by positivity)) (div_nonneg (by positivity) hden_pos.le)
      _ = C_rem * A ^ ((2 * r : ℝ) - (1 + α) * (σ + (2 * r : ℝ) - 1)) := by
          dsimp only [C_rem]
          rw [mul_pow, ← Real.rpow_natCast A (2 * r), Nat.cast_mul, Nat.cast_ofNat]
          calc
            _ = |(bernoulli (2 * r) : ℝ)| / ((2 * r).factorial : ℝ) *
                  ((2 * r + 3 : ℝ) ^ (2 * r)) / (σ + (2 * r : ℝ) - 1) *
                  (A ^ (2 * r : ℝ) * A ^ ((1 + α) * (-(σ + (2 * r : ℝ) - 1)))) := by ring
            _ = _ := by rw [← Real.rpow_add hA_pos]; congr 2; ring
      _ ≤ C_rem * A ^ (-γ) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hA1 hrem_exp) hC_rem_nn
  have hsplit : riemannZeta s - dirPoly N σ t = (riemannZeta s - Complex.zetaEMMain r N s) +
      (((N : ℂ) ^ (1 - s) / (s - 1) + (1 / 2 : ℂ) * (N : ℂ) ^ (-s)) +
        ∑ k ∈ Finset.Icc 1 r, ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
          Complex.ascPochhammer s (2 * k - 1) * (N : ℂ) ^ (-(s + (2 * k - 1 : ℕ)))) := by
    rw [Complex.zetaEMMain_eq]; dsimp only [dirPoly, s]; ring
  rw [hsplit]
  exact ((norm_add_le _ _).trans (add_le_add hrem_le ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hpole hhalf)) hbern)))).trans_eq (by ring)

/-- Perturbation bound transferring a block estimate from `RiemannZeta.dirPoly` to
$\|\zeta(\sigma + i t)\|^2$ without $L^2$ Cauchy–Schwarz. -/
theorem abs_integral_zeta_block_le {σ β M C_E D_bd D_lin : ℝ} {N : ℕ} {A B : ℝ}
    (hA : 2 ≤ A) (hAB : A ≤ B) (hB : B ≤ 2 * A) (hβ : 0 ≤ β) (hM : 0 ≤ M)
    (hf_int : IntervalIntegrable (fun t : ℝ ↦ ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2)
      volume A B)
    (hD_bd : |(∫ t in A..B, ‖dirPoly N σ t‖ ^ 2) - (B - A) * M| ≤ D_bd)
    (hD_lin : D_bd ≤ D_lin * A)
    (hE : ∀ t ∈ Set.Icc A (2 * A),
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I) - dirPoly N σ t‖ ≤ C_E * A ^ (-β)) :
    |(∫ t in A..B, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) - (B - A) * M| ≤
      (M + D_lin + 2 * C_E ^ 2) * A ^ (1 - β) + D_bd := by
  have hA1 : 1 ≤ A := by linarith
  have hA_pos : 0 < A := by linarith
  have hw_pos : 0 < A ^ β := Real.rpow_pos_of_pos hA_pos β
  have hD_cont : Continuous fun t : ℝ ↦ ‖dirPoly N σ t‖ ^ 2 :=
    (continuous_dirPoly N σ).norm.pow 2
  have hD_int : IntervalIntegrable (fun t : ℝ ↦ ‖dirPoly N σ t‖ ^ 2) volume A B :=
    hD_cont.intervalIntegrable A B
  have hpt : ∀ t ∈ Set.Icc A B, |‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 - ‖dirPoly N σ t‖ ^ 2| ≤
      A ^ (-β) * ‖dirPoly N σ t‖ ^ 2 + (A ^ β + 1) * (C_E * A ^ (-β)) ^ 2 := fun t ht ↦ by
    let D := dirPoly N σ t
    let E := riemannZeta ((σ : ℂ) + (t : ℂ) * I) - D
    have hDE : D + E = riemannZeta ((σ : ℂ) + (t : ℂ) * I) := by dsimp only [E]; ring
    have h2 : 2 * ‖D‖ * ‖E‖ ≤ A ^ (-β) * ‖D‖ ^ 2 + A ^ β * ‖E‖ ^ 2 := by
      have hmul : 2 * A ^ β * ‖D‖ * ‖E‖ ≤ ‖D‖ ^ 2 + (A ^ β) ^ 2 * ‖E‖ ^ 2 := by
        linarith [sq_nonneg (‖D‖ - A ^ β * ‖E‖)]
      rw [Real.rpow_neg hA_pos.le]
      calc
        2 * ‖D‖ * ‖E‖ = (2 * A ^ β * ‖D‖ * ‖E‖) / A ^ β := by field_simp [hw_pos.ne']
        _ ≤ (‖D‖ ^ 2 + (A ^ β) ^ 2 * ‖E‖ ^ 2) / A ^ β := div_le_div_of_nonneg_right hmul hw_pos.le
        _ = (A ^ β)⁻¹ * ‖D‖ ^ 2 + A ^ β * ‖E‖ ^ 2 := by field_simp [hw_pos.ne']
    have h1 : |‖D + E‖ ^ 2 - ‖D‖ ^ 2| ≤ 2 * ‖D‖ * ‖E‖ + ‖E‖ ^ 2 := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
      calc
        |‖D + E‖ - ‖D‖| * (‖D + E‖ + ‖D‖) ≤ ‖E‖ * (2 * ‖D‖ + ‖E‖) :=
              mul_le_mul ((abs_norm_sub_norm_le _ _).trans_eq
                (congrArg norm (add_sub_cancel_left D E)))
                ((add_le_add (norm_add_le D E) le_rfl).trans_eq (by ring))
                (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
        _ = 2 * ‖D‖ * ‖E‖ + ‖E‖ ^ 2 := by ring
    have hE_sq : ‖E‖ ^ 2 ≤ (C_E * A ^ (-β)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hE t ⟨ht.1, ht.2.trans hB⟩) 2
    rw [hDE] at h1
    linarith [mul_le_mul_of_nonneg_left hE_sq (by positivity : 0 ≤ A ^ β + 1)]
  have hpert : |(∫ t in A..B, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) -
        ∫ t in A..B, ‖dirPoly N σ t‖ ^ 2| ≤
      (A ^ (-β) * ∫ t in A..B, ‖dirPoly N σ t‖ ^ 2) +
        (B - A) * ((A ^ β + 1) * (C_E * A ^ (-β)) ^ 2) := by
    let c₀ : ℝ := (A ^ β + 1) * (C_E * A ^ (-β)) ^ 2
    have hrhs_cont : Continuous fun t : ℝ ↦ A ^ (-β) * ‖dirPoly N σ t‖ ^ 2 + c₀ :=
      (continuous_const.mul hD_cont).add continuous_const
    have hint_f : IntervalIntegrable (fun t : ℝ ↦ A ^ (-β) * ‖dirPoly N σ t‖ ^ 2) volume A B :=
      (continuous_const.mul hD_cont).intervalIntegrable A B
    have hint_c : IntervalIntegrable (fun _ : ℝ ↦ c₀) volume A B := intervalIntegrable_const
    have hadd : (∫ t in A..B, (A ^ (-β) * ‖dirPoly N σ t‖ ^ 2 + c₀)) =
        (∫ t in A..B, A ^ (-β) * ‖dirPoly N σ t‖ ^ 2) + ∫ _t in A..B, c₀ :=
      intervalIntegral.integral_add hint_f hint_c
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hadd
    calc
      |(∫ t in A..B, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) - ∫ t in A..B, ‖dirPoly N σ t‖ ^ 2|
          ≤ ∫ t in A..B, |‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 - ‖dirPoly N σ t‖ ^ 2| := by
            rw [← intervalIntegral.integral_sub hf_int hD_int]
            exact intervalIntegral.abs_integral_le_integral_abs hAB
      _ ≤ ∫ t in A..B, (A ^ (-β) * ‖dirPoly N σ t‖ ^ 2 + c₀) :=
          intervalIntegral.integral_mono_on hAB (hf_int.sub hD_int).abs
            (hrhs_cont.intervalIntegrable A B) hpt
      _ = (A ^ (-β) * ∫ t in A..B, ‖dirPoly N σ t‖ ^ 2) + (B - A) * c₀ := hadd
  have hD_int_le : ∫ t in A..B, ‖dirPoly N σ t‖ ^ 2 ≤ (M + D_lin) * A := by
    linarith [(abs_le.mp hD_bd).2, mul_le_mul_of_nonneg_right (by linarith : B - A ≤ A) hM]
  have hterm1 : A ^ (-β) * ∫ t in A..B, ‖dirPoly N σ t‖ ^ 2 ≤ (M + D_lin) * A ^ (1 - β) := by
    have hprod : A ^ (-β) * ((M + D_lin) * A) = (M + D_lin) * A ^ (1 - β) := by
      nth_rw 2 [← Real.rpow_one A]
      rw [← mul_assoc, mul_comm (A ^ (-β)), mul_assoc, ← Real.rpow_add hA_pos]; ring_nf
    exact (mul_le_mul_of_nonneg_left hD_int_le (by positivity)).trans_eq hprod
  have hterm2 : (B - A) * ((A ^ β + 1) * (C_E * A ^ (-β)) ^ 2) ≤ 2 * C_E ^ 2 * A ^ (1 - β) := by
    have h1_le : 1 ≤ A ^ β := Real.one_le_rpow hA1 hβ
    have hpow_eq : A ^ (β + 1) * (A ^ (-β)) ^ 2 = A ^ (1 - β) := by
      rw [← Real.rpow_natCast (A ^ (-β)) 2, ← Real.rpow_mul hA_pos.le, ← Real.rpow_add hA_pos]
      ring_nf
    have hmul : (B - A) * (A ^ β + 1) ≤ 2 * A ^ (β + 1) := by
      calc
        (B - A) * (A ^ β + 1) ≤ A * (A ^ β + A ^ β) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) hA_pos.le
        _ = 2 * (A ^ β * A ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 2 * A ^ (β + 1) := by rw [← Real.rpow_add hA_pos]
    calc
      (B - A) * ((A ^ β + 1) * (C_E * A ^ (-β)) ^ 2)
          = ((B - A) * (A ^ β + 1)) * (C_E ^ 2 * (A ^ (-β)) ^ 2) := by rw [mul_pow]; ring
      _ ≤ (2 * A ^ (β + 1)) * (C_E ^ 2 * (A ^ (-β)) ^ 2) := by gcongr
      _ = 2 * C_E ^ 2 * A ^ (1 - β) := by rw [← hpow_eq]; ring
  have htri : |(∫ t in A..B, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) - (B - A) * M| ≤
      |(∫ t in A..B, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) -
          ∫ t in A..B, ‖dirPoly N σ t‖ ^ 2| +
        |(∫ t in A..B, ‖dirPoly N σ t‖ ^ 2) - (B - A) * M| :=
    abs_sub_le _ _ _
  calc
    |(∫ t in A..B, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) - (B - A) * M|
        ≤ ((M + D_lin) * A ^ (1 - β) + 2 * C_E ^ 2 * A ^ (1 - β)) + D_bd :=
          htri.trans (add_le_add (hpert.trans (add_le_add hterm1 hterm2)) hD_bd)
    _ = (M + D_lin + 2 * C_E ^ 2) * A ^ (1 - β) + D_bd := by ring

private lemma sum_Ico_sub_telesc (a : ℕ → ℝ) (m n : ℕ) (hmn : m ≤ n) :
    ∑ k ∈ Finset.Ico m n, (a (k + 1) - a k) = a n - a m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih => rw [Finset.sum_Ico_succ_top hmn, ih]; ring

/-- Dyadic decomposition of an integral error $|∫_1^T f(t)\,dt - M T|$ over
$[2^k, \min(2^{k+1}, T)]$. -/
theorem dyadic_decomposition_bound {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 1))
    (M : ℝ) {g : ℝ → ℝ}
    (hblock : ∀ A B : ℝ, 2 ≤ A → A ≤ B → B ≤ 2 * A → |(∫ t in A..B, f t) - (B - A) * M| ≤ g A)
    {T : ℝ} (hT : 2 ≤ T) :
    let K : ℕ := Nat.log 2 ⌊T⌋₊
    |(∫ t in (1 : ℝ)..T, f t) - M * T| ≤
      |(∫ t in (1 : ℝ)..2, f t) - 2 * M| + ∑ k ∈ Finset.Ico 1 (K + 1), g ((2 : ℝ) ^ k) := by
  intro K
  let a : ℕ → ℝ := fun k ↦ min ((2 : ℝ) ^ k) T
  have hT_pos : 0 < T := by linarith
  have hn2 : 2 ≤ ⌊T⌋₊ := Nat.le_floor (by exact_mod_cast hT)
  have hK1 : 1 ≤ K := Nat.le_log_of_pow_le one_lt_two (by simpa using hn2)
  have h2K_le : (2 : ℝ) ^ K ≤ T := by
    have h1 : ((2 ^ K : ℕ) : ℝ) ≤ (⌊T⌋₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    push_cast at h1; exact h1.trans (Nat.floor_le hT_pos.le)
  have hT_lt : T < (2 : ℝ) ^ (K + 1) := by
    have h1 : ⌊T⌋₊ < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self one_lt_two ⌊T⌋₊
    have h2 : (⌊T⌋₊ : ℝ) + 1 ≤ ((2 ^ (K + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    exact (Nat.lt_floor_add_one T).trans_le (by simpa using h2)
  have ha1 : a 1 = 2 := by dsimp only [a]; rw [pow_one, min_eq_left hT]
  have haK1 : a (K + 1) = T := by dsimp only [a]; exact min_eq_right hT_lt.le
  have ha_mem : ∀ k : ℕ, 1 ≤ k → 1 ≤ a k := fun k hk ↦
    le_min ((by norm_num : (1 : ℝ) ≤ 2).trans (le_self_pow₀ (by norm_num) (by omega))) (by linarith)
  have hint_a : ∀ k ∈ Finset.Ico 1 (K + 1), IntervalIntegrable f volume (a k) (a (k + 1)) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have h1 := ha_mem k hk.1
    have h2 := ha_mem (k + 1) (by omega)
    refine (hf.mono fun t ht ↦ Set.mem_Ici.mpr ?_).intervalIntegrable
    rcases Set.mem_uIcc.mp ht with ⟨h, _⟩ | ⟨h, _⟩
    · exact h1.trans h
    · exact h2.trans h
  have hsum_int :
      ∑ k ∈ Finset.Ico 1 (K + 1), (∫ t in (a k)..(a (k + 1)), f t) = ∫ t in (2 : ℝ)..T, f t := by
    rw [← ha1, ← haK1]
    exact intervalIntegral.sum_integral_adjacent_intervals_Ico (by omega)
      fun k hk ↦ hint_a k (Finset.mem_Ico.mpr hk)
  have hsum_len :
      ∑ k ∈ Finset.Ico 1 (K + 1), (a (k + 1) - a k) * M = (T - 2) * M := by
    rw [← Finset.sum_mul, sum_Ico_sub_telesc a 1 (K + 1) (by omega), haK1, ha1]
  have hsplit_1T : (∫ t in (1 : ℝ)..T, f t) - M * T =
      ((∫ t in (1 : ℝ)..2, f t) - 2 * M) + ((∫ t in (2 : ℝ)..T, f t) - (T - 2) * M) := by
    have hsub12 : Set.uIcc (1 : ℝ) 2 ⊆ Set.Ici 1 := by
      rw [Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Ici_self
    have hsub2T : Set.uIcc (2 : ℝ) T ⊆ Set.Ici 1 := fun x hx ↦ by
      rw [Set.uIcc_of_le hT, Set.mem_Icc] at hx; exact Set.mem_Ici.mpr (by linarith [hx.1])
    have hint12 : IntervalIntegrable f volume 1 2 := (hf.mono hsub12).intervalIntegrable
    have hint2T : IntervalIntegrable f volume 2 T := (hf.mono hsub2T).intervalIntegrable
    linarith [intervalIntegral.integral_add_adjacent_intervals hint12 hint2T]
  have hblock_sum : |(∫ t in (2 : ℝ)..T, f t) - (T - 2) * M| ≤
      ∑ k ∈ Finset.Ico 1 (K + 1), g ((2 : ℝ) ^ k) := by
    rw [← hsum_int, ← hsum_len, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    rw [Finset.mem_Ico] at hk
    have h2k_le : (2 : ℝ) ^ k ≤ T :=
      (pow_le_pow_right₀ (by norm_num) (show k ≤ K by omega)).trans h2K_le
    have hak : a k = (2 : ℝ) ^ k := min_eq_left h2k_le
    have hA2 : 2 ≤ a k := by
      rw [hak]; exact (by norm_num : (2 : ℝ) ≤ 2).trans (le_self_pow₀ (by norm_num) (by omega))
    have hAB : a k ≤ a (k + 1) := by
      rw [hak]; exact le_min (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)) h2k_le
    have hB2A : a (k + 1) ≤ 2 * a k := by
      rw [hak]; exact (min_le_left _ _).trans_eq (by rw [pow_succ, mul_comm])
    rw [← hak]
    exact hblock (a k) (a (k + 1)) hA2 hAB hB2A
  rw [hsplit_1T]
  exact (abs_add_le _ _).trans (add_le_add le_rfl hblock_sum)

/-- Uniform partial-sum limit for the vertical mean-square of $\zeta(\sigma + i t)$ when
$\sigma > 1$: $\int_1^T \|D_N(\sigma + i t)\|^2\,dt \to \int_1^T \|\zeta(\sigma + i t)\|^2\,dt$
as $N \to \infty$. -/
theorem tendsto_integral_dirPoly_sq {σ T : ℝ} (hσ : 1 < σ) (hT : 1 ≤ T)
    (hf_int : IntervalIntegrable (fun t : ℝ ↦ ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2)
      volume 1 T) :
    Filter.Tendsto (fun N : ℕ ↦ ∫ t in (1 : ℝ)..T, ‖dirPoly N σ t‖ ^ 2) Filter.atTop
      (𝓝 (∫ t in (1 : ℝ)..T, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2)) := by
  let term : ℕ → ℝ → ℂ := fun n t ↦ if n = 0 then 0 else (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))
  have hterm_bd : ∀ (n : ℕ) (t : ℝ), ‖term n t‖ ≤ (n : ℝ) ^ (-σ) := fun n t ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [term, Real.zero_rpow (by linarith : -σ ≠ 0)]
    · dsimp only [term]
      rw [ite_eq_right hn, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]; simp
  have hsumm : Summable fun n : ℕ ↦ (n : ℝ) ^ (-σ) := Real.summable_nat_rpow.mpr (by linarith)
  have htsum_eq : ∀ t : ℝ, riemannZeta ((σ : ℂ) + (t : ℂ) * I) = ∑' n : ℕ, term n t := fun t ↦ by
    have hre : 1 < ((σ : ℂ) + (t : ℂ) * I).re := by simp; linarith
    have hs_ne : (σ : ℂ) + (t : ℂ) * I ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    rw [zeta_eq_tsum_one_div_nat_cpow hre]
    exact tsum_congr fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn <;> simp [term, *, Complex.zero_cpow hs_ne,
        one_div, ← Complex.cpow_neg]
  have hdir_eq : ∀ N : ℕ, 1 ≤ N → ∀ t : ℝ,
      dirPoly N σ t = ∑ n ∈ Finset.range N, term n t := fun N hN t ↦ by
    rcases eq_or_lt_of_le hN with rfl | hgt
    · simp [dirPoly, term]
    · have h0 : Finset.range N = insert 0 (Finset.Ico 1 N) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [h0, Finset.sum_insert (by simp), show term 0 t = 0 from rfl, zero_add]
      exact Finset.sum_congr rfl fun n hn ↦ by
        simp [term, (show n ≠ 0 by linarith [(Finset.mem_Ico.mp hn).1])]
  have hunif : TendstoUniformly (fun (N : ℕ) (t : ℝ) ↦ ∑ n ∈ Finset.range N, term n t)
      (fun t : ℝ ↦ riemannZeta ((σ : ℂ) + (t : ℂ) * I)) atTop := by
    simpa only [← htsum_eq] using tendstoUniformly_tsum_nat hsumm hterm_bd
  let B : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-σ)
  have hB_nn : 0 ≤ B := tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hf_bd : ∀ t : ℝ, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ B := fun t ↦ by
    have hsn : Summable fun n : ℕ ↦ ‖term n t‖ :=
      hsumm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hterm_bd n t)
    rw [htsum_eq t]
    exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum (fun n ↦ hterm_bd n t) hsumm)
  have hS_bd : ∀ N : ℕ, ∀ t : ℝ, ‖∑ n ∈ Finset.range N, term n t‖ ≤ B := fun N t ↦
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ ↦ hterm_bd n t).trans
      (hsumm.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _))
  rw [Metric.tendsto_atTop]
  intro ε hε
  let D : ℝ := (2 * B + 1) * (T - 1) + 1
  have hD_pos : 0 < D := by nlinarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((Metric.tendstoUniformly_iff.mp hunif) (ε / D) (div_pos hε hD_pos))
  refine ⟨max N₁ 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_right N₁ 1).trans hN
  have hD_int : IntervalIntegrable (fun t : ℝ ↦ ‖dirPoly N σ t‖ ^ 2) volume 1 T :=
    ((continuous_dirPoly N σ).norm.pow 2).intervalIntegrable 1 T
  have hpt : ∀ t ∈ Set.Icc (1 : ℝ) T,
      |‖dirPoly N σ t‖ ^ 2 - ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2| ≤
        (2 * B + 1) * (ε / D) := fun t _ ↦ by
    rw [hdir_eq N hN1 t, sq_sub_sq, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
    have hdist : ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I) - ∑ n ∈ Finset.range N, term n t‖ <
        ε / D := by simpa only [dist_eq_norm] using hN₁ N ((le_max_left N₁ 1).trans hN) t
    calc
      |‖∑ n ∈ Finset.range N, term n t‖ - ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖| *
          (‖∑ n ∈ Finset.range N, term n t‖ + ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖)
          ≤ ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I) - ∑ n ∈ Finset.range N, term n t‖ *
              (2 * B + 1) :=
            mul_le_mul ((abs_norm_sub_norm_le _ _).trans_eq (norm_sub_rev _ _))
              (by linarith [hS_bd N t, hf_bd t])
              (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      _ ≤ (2 * B + 1) * (ε / D) :=
          (mul_le_mul_of_nonneg_right hdist.le (by linarith)).trans_eq (mul_comm _ _)
  rw [Real.dist_eq]
  calc
    |(∫ t in (1 : ℝ)..T, ‖dirPoly N σ t‖ ^ 2) -
        ∫ t in (1 : ℝ)..T, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2|
        ≤ ∫ t in (1 : ℝ)..T, |‖dirPoly N σ t‖ ^ 2 -
            ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2| := by
          rw [← intervalIntegral.integral_sub hD_int hf_int]
          exact intervalIntegral.abs_integral_le_integral_abs hT
    _ ≤ ∫ _t in (1 : ℝ)..T, (2 * B + 1) * (ε / D) :=
        intervalIntegral.integral_mono_on hT (hD_int.sub hf_int).abs
          intervalIntegrable_const hpt
    _ = ((T - 1) * (2 * B + 1)) / D * ε := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ < ε := (mul_lt_mul_of_pos_right ((div_lt_one hD_pos).mpr
        (by dsimp only [D]; linarith)) hε).trans_eq (one_mul ε)

end RiemannZeta
