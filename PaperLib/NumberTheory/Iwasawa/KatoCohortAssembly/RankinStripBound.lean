/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.KatoCohortAssembly.RankinThetaUnfold

import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

/-!
# Left-Edge and Phragmén–Lindelöf Strip Bounds for Rankin–Selberg $L$-Functions

Under strictly standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), this module
derives the left-edge and closed vertical-strip polynomial
growth bounds for `rankinSelbergContinuation f` and `entireRankinSelbergReg f` on
$-1/2 \le \mathrm{Re}(s) \le 2$ (Rankin 1939; Selberg 1940; Shimura 1975):

1. **Exact left-edge polynomial bound on $\mathrm{Re}(s) = -1/2$**
   (`exists_norm_rankinSelbergContinuation_neg_half_le`):
   combines the functional equation `P_M.Λ (1 - s) = P_M.Λ s` with exact algebraic Gamma-ratio
   cancellation via `Complex.Gamma_conj` and `Complex.Gamma_add_one` (requiring no Stirling
   asymptotics), yielding $\|R_f(-1/2 + i t)\| \le C (1 + t^2)^2$ for all $k \ge 2$.
2. **Phragmén–Lindelöf strip bound on $-1/2 \le \mathrm{Re}(s) \le 2$**
   (`exists_norm_entireRankinSelbergReg_strip_le`):
   combines uniform strip boundedness of `P_M.Λ₀` with Euler's reflection bound
   $\|\Gamma(z)^{-1}\| \le C e^{\pi |\mathrm{Im}(z)|}$ and applies
   `PhragmenLindelof.vertical_strip` to `entireRankinSelbergReg f s / (s + 2)^5`, yielding
   $\|\mathrm{entireRankinSelbergReg}\; f\; s\| \le B (1 + |\mathrm{Im}(s)|)^5$.

## Main declarations

* `exists_norm_rankinSelbergContinuation_neg_half_le`
* `exists_norm_entireRankinSelbergReg_strip_le`
-/

public section
noncomputable section

open Asymptotics Complex CongruenceSubgroup Filter MeasureTheory Set UpperHalfPlane
open Matrix.SpecialLinearGroup PaperLib.ModularForm ModularForm
open scoped ComplexConjugate MatrixGroups ModularForm NNReal ENNReal Pointwise Real Topology

namespace PaperLib.NumberTheory.Iwasawa.KatoCohortAssembly

/-! ### 1. Exact Left-Edge Bound on $\mathrm{Re}(s) = -1/2$ -/

section LeftEdgeBound

private lemma thetaWeakFEPair_g_eq_f {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) {M : ℕ} (hM : 0 < M) {x : ℝ} (hx : 0 < x) :
    (thetaWeakFEPair f M hM).g x = (thetaWeakFEPair f M hM).f x := by
  let P := thetaWeakFEPair f M hM
  have hfeq := P.h_feq x hx
  simp only [P, thetaWeakFEPair_f, thetaWeakFEPair_k, thetaWeakFEPair_ε, Real.rpow_one, one_mul,
    smul_eq_mul] at hfeq
  have hinv : scaledLatticeThetaIntegral f M (1 / x) =
      (x : ℂ) * scaledLatticeThetaIntegral f M x := by
    have hx_inv : 0 < 1 / x := one_div_pos.mpr hx
    rw [scaledLatticeThetaIntegral_of_pos f hM hx_inv, scaledLatticeThetaIntegral_of_pos f hM hx,
      ← Complex.ofReal_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun ModularGroup.isClosed_fd.measurableSet fun τ _ ↦ ?_
    have hlat := Real.latticeTheta_inv hx (natScaleH M hM ((q.out)⁻¹ • τ))
    change _ = x * _
    rw [one_div, show (⟨(M : ℂ) * (((q.out)⁻¹ • τ : ℍ) : ℂ), _⟩ : ℍ) =
      natScaleH M hM ((q.out)⁻¹ • τ) from rfl, hlat]
    ring
  rw [hinv] at hfeq
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [thetaWeakFEPair_f]
  exact mul_left_cancel₀ hxC hfeq.symm

private lemma thetaWeakFEPair_Lambda_one_sub {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) {M : ℕ} (hM : 0 < M) (s : ℂ) :
    (thetaWeakFEPair f M hM).Λ (1 - s) = (thetaWeakFEPair f M hM).Λ s := by
  let P := thetaWeakFEPair f M hM
  have hΛ0_symm : P.symm.Λ₀ s = P.Λ₀ s := by
    rw [WeakFEPair.Λ₀, WeakFEPair.Λ₀, mellin, mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    congr 1
    simp only [WeakFEPair.f_modif, WeakFEPair.symm, Pi.add_apply, Set.indicator_apply,
      P, thetaWeakFEPair_f₀, thetaWeakFEPair_g₀, thetaWeakFEPair_k, thetaWeakFEPair_ε, inv_one,
      thetaWeakFEPair_g_eq_f f hM ht]
  have hΛ_symm : P.symm.Λ s = P.Λ s := by
    rw [WeakFEPair.Λ, WeakFEPair.Λ, hΛ0_symm]
    simp only [WeakFEPair.symm, P, thetaWeakFEPair_f₀, thetaWeakFEPair_g₀, thetaWeakFEPair_k,
      thetaWeakFEPair_ε, inv_one]
  have hfe := P.functional_equation s
  rw [hΛ_symm] at hfe
  simpa [P, thetaWeakFEPair_k, thetaWeakFEPair_ε] using hfe

private lemma norm_Gamma_add_two_div_eq {z : ℂ} (hz0 : z ≠ 0) (hz1 : z + 1 ≠ 0)
    (hG : Complex.Gamma z ≠ 0) :
    ‖Complex.Gamma (z + 2)‖ / ‖Complex.Gamma z‖ = ‖z‖ * ‖z + 1‖ := by
  have h1 : Complex.Gamma (z + 2) = (z + 1) * (z * Complex.Gamma z) := by
    rw [show z + 2 = (z + 1) + 1 by ring, Complex.Gamma_add_one (z + 1) hz1,
      Complex.Gamma_add_one z hz0]
  rw [h1, norm_mul, norm_mul, ← mul_assoc, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hG),
    mul_comm]

private lemma norm_sq_add_const_I (a t : ℝ) :
    ‖(a : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + t ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq]

/-- **Polynomial left-edge bound on $\mathrm{Re}(s) = -1/2$**: for any cusp form
$f \in S_k(\Gamma_1(N), \chi)$ of weight $k \ge 2$, there exists $C > 0$ such that for all
$t \in \mathbb{R}$, $\|R_f(-1/2 + i t)\| \le C (1 + t^2)^2$. -/
theorem exists_norm_rankinSelbergContinuation_neg_half_le {N : ℕ} [NeZero N] {k : ℕ} (hk : 2 ≤ k)
    {χ : (ZMod N)ˣ →* ℂˣ} (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ))
    (hfχ : f ∈ TauCeti.cuspFormCharSpace (N := N) (k : ℤ) χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖rankinSelbergContinuation f (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * (1 + t ^ 2) ^ 2 := by
  have hk1 : 1 ≤ k := by omega
  have hCd : ∀ d : {x // x ∈ N.divisors}, ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖(thetaWeakFEPair f (N / d.1)
          (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) (Nat.dvd_of_mem_divisors d.2))
            (Nat.pos_of_mem_divisors d.2))).Λ (((3 / 2 : ℝ) : ℂ) - (t : ℂ) * Complex.I)‖ ≤
        C * ‖Complex.Gamma (((3 / 2 : ℝ) : ℂ) - (t : ℂ) * Complex.I)‖ *
          ‖Complex.Gamma (((3 / 2 + (k : ℝ) - 1 : ℝ) : ℂ) - (t : ℂ) * Complex.I)‖ := fun d ↦
    exists_norm_thetaWeakFEPair_Lambda_le hk1 f hfχ
      (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) (Nat.dvd_of_mem_divisors d.2))
        (Nat.pos_of_mem_divisors d.2))
      (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors d.2)) (by norm_num)
  choose Cd hCd_pos hCd_bd using hCd
  let K_arch : ℝ := (2 : ℝ)⁻¹ * (N : ℝ) ^ (1 / 2 : ℝ) * Real.pi ^ (-1 / 2 : ℝ) *
    (4 * Real.pi) ^ ((k : ℝ) - 3 / 2)
  let K_sum : ℝ := ∑ d ∈ N.divisors.attach, (d.1 : ℝ) ^ (1 / 2 : ℝ) * Cd d
  let K_poly : ℝ := max 1 (((k : ℝ) - 1 / 2) ^ 2)
  have hKs_nn : 0 ≤ K_sum := Finset.sum_nonneg fun d _ ↦ mul_nonneg (by positivity) (hCd_pos d).le
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hKa_pos : 0 < K_arch := by positivity
  have hKp_pos : 0 < K_poly := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨K_arch * K_sum * K_poly + 1,
    by linarith [mul_nonneg (mul_nonneg hKa_pos.le hKs_nn) hKp_pos.le], fun t ↦ ?_⟩
  let s : ℂ := ((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hs_re : s.re = -1 / 2 := by simp [s]
  have hneg_s_re : (-s).re = 1 / 2 := by simp only [neg_re, hs_re]; norm_num
  have h1s : 1 - s = ((3 / 2 : ℝ) : ℂ) - (t : ℂ) * Complex.I := by
    simp only [s]; push_cast; ring
  have hs0 : s ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [s] at this
  have hs1 : s + 1 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [s] at this; linarith
  have hsk_re : (s + (k : ℂ) - 1).re = (k : ℝ) - 3 / 2 := by
    simp only [sub_re, add_re, hs_re, natCast_re, one_re]; ring
  have hsk_pos : 0 < (s + (k : ℂ) - 1).re := by
    rw [hsk_re]; linarith [show (2 : ℝ) ≤ (k : ℝ) from mod_cast hk]
  have hsk0 : s + (k : ℂ) - 1 ≠ 0 := fun h ↦ by rw [h, zero_re] at hsk_pos; linarith
  have hsk1 : s + (k : ℂ) - 1 + 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp only [add_re, one_re, zero_re] at this; linarith
  have hGs_ne : Complex.Gamma s ≠ 0 := by
    have h1 := Complex.Gamma_add_one s hs0
    have h2 : Complex.Gamma (s + 1) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp only [add_re, hs_re, one_re]; norm_num)
    intro h0; rw [h0, mul_zero] at h1; exact h2 h1
  have hGsk_ne : Complex.Gamma (s + (k : ℂ) - 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hsk_pos
  have hconj1 : ‖Complex.Gamma (((3 / 2 : ℝ) : ℂ) - (t : ℂ) * Complex.I)‖ =
      ‖Complex.Gamma (s + 2)‖ := by
    have heq : (((3 / 2 : ℝ) : ℂ) - (t : ℂ) * Complex.I) = conj (s + 2) := by
      apply Complex.ext
      · simp only [sub_re, ofReal_re, mul_re, Complex.I_re, mul_zero, ofReal_im, Complex.I_im,
          mul_one, sub_zero, conj_re, add_re, hs_re, re_ofNat]; norm_num
      · simp [s, map_ofNat]
    rw [heq, Complex.Gamma_conj, Complex.norm_conj]
  have hconj2 : ‖Complex.Gamma (((3 / 2 + (k : ℝ) - 1 : ℝ) : ℂ) - (t : ℂ) * Complex.I)‖ =
      ‖Complex.Gamma (s + (k : ℂ) - 1 + 2)‖ := by
    have heq : (((3 / 2 + (k : ℝ) - 1 : ℝ) : ℂ) - (t : ℂ) * Complex.I) =
        conj (s + (k : ℂ) - 1 + 2) := by
      apply Complex.ext
      · simp only [sub_re, ofReal_re, mul_re, Complex.I_re, mul_zero, ofReal_im, Complex.I_im,
          mul_one, sub_zero, conj_re, add_re, hs_re, natCast_re, one_re, re_ofNat]; ring
      · simp [s, map_ofNat]
    rw [heq, Complex.Gamma_conj, Complex.norm_conj]
  have hnum_bd : ‖completedRankinSelberg f s‖ ≤
      ((2 : ℝ)⁻¹ * (N : ℝ) ^ (1 / 2 : ℝ) * K_sum) *
        ‖Complex.Gamma (s + 2)‖ * ‖Complex.Gamma (s + (k : ℂ) - 1 + 2)‖ := by
    rw [completedRankinSelberg_def, norm_mul, norm_mul, norm_inv, Complex.norm_ofNat,
      Complex.norm_natCast_cpow_of_pos (NeZero.pos N), hneg_s_re]
    have hsum_le : ‖∑ d ∈ N.divisors.attach, (ArithmeticFunction.moebius d.1 : ℂ) *
        (d.1 : ℂ) ^ (-s) * (thetaWeakFEPair f (N / d.1)
          (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) (Nat.dvd_of_mem_divisors d.2))
            (Nat.pos_of_mem_divisors d.2))).Λ s‖ ≤
        K_sum * (‖Complex.Gamma (s + 2)‖ * ‖Complex.Gamma (s + (k : ℂ) - 1 + 2)‖) := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun d _ ↦ ?_
      rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_mem_divisors d.2),
        hneg_s_re, ← thetaWeakFEPair_Lambda_one_sub f _ s, h1s]
      have hmob : ‖(ArithmeticFunction.moebius d.1 : ℂ)‖ ≤ 1 := by
        by_cases hsf : Squarefree d.1
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
        · simp [ArithmeticFunction.moebius, hsf]
      have hbd := hCd_bd d t
      rw [hconj1, hconj2] at hbd
      calc ‖(ArithmeticFunction.moebius d.1 : ℂ)‖ * (d.1 : ℝ) ^ (1 / 2 : ℝ) *
            ‖(thetaWeakFEPair f (N / d.1) _).Λ (((3 / 2 : ℝ) : ℂ) - (t : ℂ) * Complex.I)‖
          ≤ 1 * (d.1 : ℝ) ^ (1 / 2 : ℝ) *
            (Cd d * ‖Complex.Gamma (s + 2)‖ * ‖Complex.Gamma (s + (k : ℂ) - 1 + 2)‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hmob (by positivity)) hbd (norm_nonneg _)
              (by positivity)
        _ = (d.1 : ℝ) ^ (1 / 2 : ℝ) * Cd d *
            (‖Complex.Gamma (s + 2)‖ * ‖Complex.Gamma (s + (k : ℂ) - 1 + 2)‖) := by ring
    calc (2 : ℝ)⁻¹ * (N : ℝ) ^ (1 / 2 : ℝ) * ‖∑ d ∈ N.divisors.attach, _‖
        ≤ (2 : ℝ)⁻¹ * (N : ℝ) ^ (1 / 2 : ℝ) *
          (K_sum * (‖Complex.Gamma (s + 2)‖ * ‖Complex.Gamma (s + (k : ℂ) - 1 + 2)‖)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = _ := by ring
  have hden_eq : ‖rankinSelbergArchFactor k s‖ =
      Real.pi ^ (1 / 2 : ℝ) * (4 * Real.pi) ^ (-(k : ℝ) + 3 / 2) *
        ‖Complex.Gamma s‖ * ‖Complex.Gamma (s + (k : ℂ) - 1)‖ := by
    rw [rankinSelbergArchFactor_def, norm_mul, norm_mul, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
      show (4 * Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi),
      hneg_s_re, show (-(s + (k : ℂ) - 1)).re = -(k : ℝ) + 3 / 2 by rw [neg_re, hsk_re]; ring]
    ring
  have hden_pos : 0 < ‖rankinSelbergArchFactor k s‖ := by
    rw [hden_eq]
    exact mul_pos (mul_pos (mul_pos (by positivity) (by positivity)) (norm_pos_iff.mpr hGs_ne))
      (norm_pos_iff.mpr hGsk_ne)
  have hratio_eq :
      ‖rankinSelbergContinuation f s‖ ≤
        K_arch * K_sum * (‖s‖ * ‖s + 1‖ * ‖s + (k : ℂ) - 1‖ * ‖s + (k : ℂ)‖) := by
    rw [rankinSelbergContinuation_def, norm_div]
    calc ‖completedRankinSelberg f s‖ / ‖rankinSelbergArchFactor k s‖
        ≤ ((2 : ℝ)⁻¹ * (N : ℝ) ^ (1 / 2 : ℝ) * K_sum *
            ‖Complex.Gamma (s + 2)‖ * ‖Complex.Gamma (s + (k : ℂ) - 1 + 2)‖) /
            (Real.pi ^ (1 / 2 : ℝ) * (4 * Real.pi) ^ (-(k : ℝ) + 3 / 2) *
              ‖Complex.Gamma s‖ * ‖Complex.Gamma (s + (k : ℂ) - 1)‖) := by
          rw [← hden_eq]
          exact div_le_div_of_nonneg_right hnum_bd hden_pos.le
      _ = ((2 : ℝ)⁻¹ * (N : ℝ) ^ (1 / 2 : ℝ) * (Real.pi ^ (1 / 2 : ℝ))⁻¹ *
            ((4 * Real.pi) ^ (-(k : ℝ) + 3 / 2))⁻¹) * K_sum *
            ((‖Complex.Gamma (s + 2)‖ / ‖Complex.Gamma s‖) *
             (‖Complex.Gamma (s + (k : ℂ) - 1 + 2)‖ / ‖Complex.Gamma (s + (k : ℂ) - 1)‖)) := by
          field_simp [(Real.rpow_pos_of_pos Real.pi_pos _).ne',
            (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi) _).ne',
            norm_ne_zero_iff.mpr hGs_ne, norm_ne_zero_iff.mpr hGsk_ne]
      _ = K_arch * K_sum * (‖s‖ * ‖s + 1‖ * ‖s + (k : ℂ) - 1‖ * ‖s + (k : ℂ)‖) := by
          rw [← Real.rpow_neg Real.pi_pos.le, ← Real.rpow_neg (by positivity),
            show -(1 / 2 : ℝ) = -1 / 2 by ring,
            show -(-(k : ℝ) + 3 / 2) = (k : ℝ) - 3 / 2 by ring,
            norm_Gamma_add_two_div_eq hs0 hs1 hGs_ne,
            norm_Gamma_add_two_div_eq hsk0 hsk1 hGsk_ne,
            show s + (k : ℂ) - 1 + 1 = s + (k : ℂ) by ring]
          dsimp only [K_arch]; ring
  have hpoly1 : ‖s‖ * ‖s + 1‖ ≤ 1 + t ^ 2 := by
    have h1 : ‖s‖ ^ 2 = (1 / 4 : ℝ) + t ^ 2 := by
      have := norm_sq_add_const_I (-1 / 2) t
      simpa [s] using (by linarith :
        ‖((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 = 1 / 4 + t ^ 2)
    have h2 : ‖s + 1‖ ^ 2 = (1 / 4 : ℝ) + t ^ 2 := by
      have hrew : s + 1 = ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
        simp only [s]; push_cast; ring
      rw [hrew, norm_sq_add_const_I]; norm_num
    nlinarith [sq_nonneg (‖s‖ - ‖s + 1‖)]
  have hpoly2 : ‖s + (k : ℂ) - 1‖ * ‖s + (k : ℂ)‖ ≤ K_poly * (1 + t ^ 2) := by
    have _hk2 : (2 : ℝ) ≤ (k : ℝ) := mod_cast hk
    have h1 : ‖s + (k : ℂ) - 1‖ ^ 2 ≤ K_poly * (1 + t ^ 2) := by
      have hrew : s + (k : ℂ) - 1 = (((k : ℝ) - 3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
        simp only [s]; push_cast; ring
      rw [hrew, norm_sq_add_const_I]
      have hle : ((k : ℝ) - 3 / 2) ^ 2 ≤ K_poly :=
        (by nlinarith : ((k : ℝ) - 3 / 2) ^ 2 ≤ ((k : ℝ) - 1 / 2) ^ 2).trans (le_max_right _ _)
      have h1le : (1 : ℝ) ≤ K_poly := le_max_left _ _
      nlinarith [sq_nonneg t]
    have h2 : ‖s + (k : ℂ)‖ ^ 2 ≤ K_poly * (1 + t ^ 2) := by
      have hrew : s + (k : ℂ) = (((k : ℝ) - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
        simp only [s]; push_cast; ring
      rw [hrew, norm_sq_add_const_I]
      have hle : ((k : ℝ) - 1 / 2) ^ 2 ≤ K_poly := le_max_right _ _
      have h1le : (1 : ℝ) ≤ K_poly := le_max_left _ _
      nlinarith [sq_nonneg t]
    nlinarith [sq_nonneg (‖s + (k : ℂ) - 1‖ - ‖s + (k : ℂ)‖)]
  have hprod : ‖s‖ * ‖s + 1‖ * ‖s + (k : ℂ) - 1‖ * ‖s + (k : ℂ)‖ ≤
      K_poly * (1 + t ^ 2) ^ 2 := by
    calc ‖s‖ * ‖s + 1‖ * ‖s + (k : ℂ) - 1‖ * ‖s + (k : ℂ)‖
        = (‖s‖ * ‖s + 1‖) * (‖s + (k : ℂ) - 1‖ * ‖s + (k : ℂ)‖) := by ring
      _ ≤ (1 + t ^ 2) * (K_poly * (1 + t ^ 2)) :=
          mul_le_mul hpoly1 hpoly2 (by positivity) (by positivity)
      _ = K_poly * (1 + t ^ 2) ^ 2 := by ring
  calc ‖rankinSelbergContinuation f s‖
      ≤ K_arch * K_sum * (K_poly * (1 + t ^ 2) ^ 2) :=
        hratio_eq.trans (mul_le_mul_of_nonneg_left hprod (by positivity))
    _ = (K_arch * K_sum * K_poly) * (1 + t ^ 2) ^ 2 := by ring
    _ ≤ (K_arch * K_sum * K_poly + 1) * (1 + t ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end LeftEdgeBound

/-! ### 2. Vertical-Strip Growth and Phragmén–Lindelöf Bound on $[-1/2, 2]$ -/

section StripPhragmenLindelof

private lemma norm_inv_Gamma_strip_le (a b : ℝ) (_hab : a ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖(Complex.Gamma z)⁻¹‖ ≤ C * Real.exp (Real.pi * |z.im|) := by
  have hsin_le : ∀ w : ℂ, ‖Complex.sin ((Real.pi : ℂ) * w)‖ ≤ Real.exp (Real.pi * |w.im|) :=
    fun w ↦ by
      rw [Complex.sin]
      have h1 : ‖Complex.exp (-((Real.pi : ℂ) * w * Complex.I))‖ ≤ Real.exp (Real.pi * |w.im|) := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        have hre : (-((Real.pi : ℂ) * w * Complex.I)).re = Real.pi * w.im := by simp
        rw [hre]
        exact mul_le_mul_of_nonneg_left (le_abs_self w.im) Real.pi_pos.le
      have h2 : ‖Complex.exp ((Real.pi : ℂ) * w * Complex.I)‖ ≤ Real.exp (Real.pi * |w.im|) := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        have hre : ((Real.pi : ℂ) * w * Complex.I).re = -(Real.pi * w.im) := by simp
        rw [hre]
        nlinarith [Real.pi_pos, neg_abs_le w.im]
      rw [show -((Real.pi : ℂ) * w) * Complex.I = -((Real.pi : ℂ) * w * Complex.I) by ring]
      calc ‖(Complex.exp (-((Real.pi : ℂ) * w * Complex.I)) -
              Complex.exp ((Real.pi : ℂ) * w * Complex.I)) * Complex.I / 2‖
          = ‖Complex.exp (-((Real.pi : ℂ) * w * Complex.I)) -
              Complex.exp ((Real.pi : ℂ) * w * Complex.I)‖ / 2 := by
            rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
        _ ≤ (‖Complex.exp (-((Real.pi : ℂ) * w * Complex.I))‖ +
              ‖Complex.exp ((Real.pi : ℂ) * w * Complex.I)‖) / 2 :=
            div_le_div_of_nonneg_right (norm_sub_le _ _) zero_le_two
        _ ≤ (Real.exp (Real.pi * |w.im|) + Real.exp (Real.pi * |w.im|)) / 2 :=
            div_le_div_of_nonneg_right (add_le_add h1 h2) zero_le_two
        _ = Real.exp (Real.pi * |w.im|) := by ring
  let M : ℕ := Nat.ceil (max b 0) + 1
  have hM_ge : b - (M : ℝ) ≤ 1 / 2 := by
    have h1 : max b 0 ≤ (Nat.ceil (max b 0) : ℝ) := Nat.le_ceil _
    have h2 : b ≤ max b 0 := le_max_left _ _
    dsimp only [M]; push_cast; linarith
  have hcont_G : ContinuousOn Real.Gamma (Set.Icc (1 / 2 : ℝ) (1 - (a - (M : ℝ)))) :=
    fun x hx ↦ (Real.differentiableAt_Gamma fun m hm ↦ by
      have : (1 / 2 : ℝ) ≤ x := hx.1
      linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.continuousWithinAt
  obtain ⟨CG, hCG⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_G
  let Kbox : Set ℂ := Set.Icc a b ×ℂ Set.Icc (-1 : ℝ) 1
  have hKbox : IsCompact Kbox := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨CK, hCK⟩ := hKbox.exists_bound_of_continuousOn
    Complex.differentiable_one_div_Gamma.continuous.continuousOn
  let C : ℝ := max (max (max CG 0 / Real.pi) (max CK 0)) 1
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun z hza hzb ↦ ?_⟩
  have hleft_case : ∀ w : ℂ, a - (M : ℝ) ≤ w.re → w.re ≤ 1 / 2 →
      ‖(Complex.Gamma w)⁻¹‖ ≤ (max CG 0 / Real.pi) * Real.exp (Real.pi * |w.im|) := by
    intro w hwa hwb
    have h1w_pos : 0 < (1 - w).re := by simp only [sub_re, one_re]; linarith
    have hG1w : Complex.Gamma (1 - w) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos h1w_pos
    have hinv_eq : (Complex.Gamma w)⁻¹ =
        Complex.Gamma (1 - w) * Complex.sin ((Real.pi : ℂ) * w) / (Real.pi : ℂ) := by
      have href := Complex.Gamma_mul_Gamma_one_sub w
      by_cases hsin : Complex.sin ((Real.pi : ℂ) * w) = 0
      · rw [hsin, div_zero] at href
        have hGw0 : Complex.Gamma w = 0 := (mul_eq_zero.mp href).resolve_right hG1w
        simp [hGw0, hsin]
      · have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hmul : Complex.Gamma w * (Complex.Gamma (1 - w) * Complex.sin ((Real.pi : ℂ) * w) /
            (Real.pi : ℂ)) = 1 := by
          calc Complex.Gamma w * (Complex.Gamma (1 - w) * Complex.sin ((Real.pi : ℂ) * w) /
                (Real.pi : ℂ))
              = (Complex.Gamma w * Complex.Gamma (1 - w)) *
                Complex.sin ((Real.pi : ℂ) * w) / (Real.pi : ℂ) := by ring
            _ = ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * w)) *
                Complex.sin ((Real.pi : ℂ) * w) / (Real.pi : ℂ) := by rw [href]
            _ = 1 := by field_simp [hsin, hpi_ne]
        exact inv_eq_of_mul_eq_one_right hmul
    rw [hinv_eq, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have h1w_mem : (1 - w).re ∈ Set.Icc (1 / 2 : ℝ) (1 - (a - (M : ℝ))) :=
      ⟨by simp only [sub_re, one_re]; linarith, by simp only [sub_re, one_re]; linarith⟩
    have hG1w_le : ‖Complex.Gamma (1 - w)‖ ≤ max CG 0 := by
      refine (Complex.norm_Gamma_le_Gamma_re h1w_pos).trans ?_
      have h := hCG (1 - w).re h1w_mem
      rw [Real.norm_of_nonneg (Real.Gamma_pos_of_pos h1w_pos).le] at h
      exact h.trans (le_max_left _ _)
    calc ‖Complex.Gamma (1 - w)‖ * ‖Complex.sin ((Real.pi : ℂ) * w)‖ / Real.pi
        ≤ max CG 0 * Real.exp (Real.pi * |w.im|) / Real.pi :=
          div_le_div_of_nonneg_right
            (mul_le_mul hG1w_le (hsin_le w) (norm_nonneg _) (le_max_right _ _)) Real.pi_pos.le
      _ = (max CG 0 / Real.pi) * Real.exp (Real.pi * |w.im|) := by ring
  by_cases him : |z.im| ≤ 1
  · have hz_mem : z ∈ Kbox := ⟨⟨hza, hzb⟩, abs_le.mp him⟩
    have h1 : ‖(Complex.Gamma z)⁻¹‖ ≤ max CK 0 := (hCK z hz_mem).trans (le_max_left _ _)
    have hexp : 1 ≤ Real.exp (Real.pi * |z.im|) := Real.one_le_exp (by positivity)
    calc ‖(Complex.Gamma z)⁻¹‖ ≤ max CK 0 := h1
      _ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
      _ ≤ C * Real.exp (Real.pi * |z.im|) :=
          le_mul_of_one_le_right (le_trans zero_le_one (le_max_right _ _)) hexp
  · push Not at him
    have hshift : ∀ n : ℕ, ‖(Complex.Gamma z)⁻¹‖ ≤ ‖(Complex.Gamma (z - (n : ℂ)))⁻¹‖ := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        refine ih.trans ?_
        have hne : z - ((m + 1 : ℕ) : ℂ) ≠ 0 := fun h ↦ by
          have := congrArg Complex.im h
          simp only [sub_im, natCast_im, sub_zero, zero_im] at this
          rw [this, abs_zero] at him; linarith
        have hrec : Complex.Gamma (z - (m : ℂ)) =
            (z - ((m + 1 : ℕ) : ℂ)) * Complex.Gamma (z - ((m + 1 : ℕ) : ℂ)) := by
          rw [show z - (m : ℂ) = (z - ((m + 1 : ℕ) : ℂ)) + 1 by push_cast; ring]
          exact Complex.Gamma_add_one _ hne
        rw [hrec, mul_inv, norm_mul, norm_inv]
        have hge1 : 1 ≤ ‖z - ((m + 1 : ℕ) : ℂ)‖ := by
          have : |z.im| ≤ ‖z - ((m + 1 : ℕ) : ℂ)‖ := by
            simpa using Complex.abs_im_le_norm (z - ((m + 1 : ℕ) : ℂ))
          linarith
        have hinv1 : ‖z - ((m + 1 : ℕ) : ℂ)‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
        calc ‖z - ((m + 1 : ℕ) : ℂ)‖⁻¹ * ‖(Complex.Gamma (z - ((m + 1 : ℕ) : ℂ)))⁻¹‖
            ≤ 1 * ‖(Complex.Gamma (z - ((m + 1 : ℕ) : ℂ)))⁻¹‖ :=
              mul_le_mul_of_nonneg_right hinv1 (norm_nonneg _)
          _ = ‖(Complex.Gamma (z - ((m + 1 : ℕ) : ℂ)))⁻¹‖ := one_mul _
    have hleft := hleft_case (z - (M : ℂ))
      (by simp only [sub_re, natCast_re]; linarith)
      (by simp only [sub_re, natCast_re]; linarith)
    simp only [sub_im, natCast_im, sub_zero] at hleft
    exact (hshift M).trans (hleft.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (Real.exp_pos _).le))

private lemma exists_norm_Lambda0_strip_le {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) {M : ℕ} (hM : 0 < M) :
    ∃ B : ℝ, 0 < B ∧ ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 2 →
      ‖(thetaWeakFEPair f M hM).Λ₀ s‖ ≤ B := by
  let P := thetaWeakFEPair f M hM
  have hmc_hi : MellinConvergent P.f_modif (2 : ℂ) :=
    (P.isStrongFEPair_toStrongFEPair.hasMellin 2).1
  have hmc_lo : MellinConvergent P.f_modif ((-1 / 2 : ℝ) : ℂ) :=
    (P.isStrongFEPair_toStrongFEPair.hasMellin ((-1 / 2 : ℝ) : ℂ)).1
  let B : ℝ := (∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ ((2 : ℂ) - 1) • P.f_modif t‖) +
    (∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) - 1) • P.f_modif t‖) + 1
  refine ⟨B, by
    have h1 : 0 ≤ ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ ((2 : ℂ) - 1) • P.f_modif t‖ :=
      setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _
    have h2 : 0 ≤ ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) - 1) • P.f_modif t‖ :=
      setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _
    exact add_pos_of_nonneg_of_pos (add_nonneg h1 h2) zero_lt_one, fun s hsl hsh ↦ ?_⟩
  rw [WeakFEPair.Λ₀, mellin]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hint_sum : IntegrableOn (fun t : ℝ ↦
      ‖(t : ℂ) ^ ((2 : ℂ) - 1) • P.f_modif t‖ +
      ‖(t : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) - 1) • P.f_modif t‖) (Ioi 0) volume :=
    hmc_hi.norm.add hmc_lo.norm
  have hle : (∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • P.f_modif t‖) ≤
      ∫ t in Ioi (0 : ℝ), (‖(t : ℂ) ^ ((2 : ℂ) - 1) • P.f_modif t‖ +
        ‖(t : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) - 1) • P.f_modif t‖) := by
    refine setIntegral_mono_on (P.isStrongFEPair_toStrongFEPair.hasMellin s).1.norm
      hint_sum measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    simp only [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re, re_ofNat,
      ofReal_re]
    rcases le_or_gt 1 t with ht1 | ht1
    · have h1 : t ^ (s.re - 1) ≤ t ^ ((2 : ℝ) - 1) :=
        Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
        (mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _))
    · have h1 : t ^ (s.re - 1) ≤ t ^ ((-1 / 2 : ℝ) - 1) :=
        Real.rpow_le_rpow_of_exponent_ge ht ht1.le (by linarith)
      exact le_add_of_nonneg_of_le (mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  rw [MeasureTheory.integral_add hmc_hi.norm hmc_lo.norm] at hle
  dsimp only [B]; linarith

/-- **Vertical-strip Phragmén–Lindelöf bound for `entireRankinSelbergReg`**: for any cusp form
$f \in S_k(\Gamma_1(N), \chi)$ of weight $k \ge 2$, there exists $B > 0$ such that for all
$s \in \mathbb{C}$ with $-1/2 \le \mathrm{Re}(s) \le 2$,
$$\|\mathrm{entireRankinSelbergReg}\; f\; s\| \le B (1 + |\mathrm{Im}(s)|)^5.$$ -/
theorem exists_norm_entireRankinSelbergReg_strip_le {N : ℕ} [NeZero N] {k : ℕ} (hk : 2 ≤ k)
    {χ : (ZMod N)ˣ →* ℂˣ} (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ))
    (hfχ : f ∈ TauCeti.cuspFormCharSpace (N := N) (k : ℤ) χ) :
    ∃ B : ℝ, 0 < B ∧ ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 2 →
      ‖entireRankinSelbergReg f s‖ ≤ B * (1 + |s.im|) ^ 5 := by
  have hk1 : 1 ≤ k := by omega
  let G : ℂ → ℂ := fun s ↦ entireRankinSelbergReg f s / (s + 2) ^ 5
  have hden_ne : ∀ s : ℂ, -1 / 2 ≤ s.re → (s + 2) ^ 5 ≠ 0 := fun s hs h0 ↦ by
    have h1 := eq_zero_of_pow_eq_zero h0
    have := congrArg Complex.re h1
    simp only [add_re, re_ofNat, zero_re] at this
    linarith
  have hG_diff : DiffContOnCl ℂ G (Complex.re ⁻¹' Set.Ioo (-1 / 2 : ℝ) 2) := by
    have hcl : closure (Complex.re ⁻¹' Set.Ioo (-1 / 2 : ℝ) 2) ⊆ {s : ℂ | -1 / 2 ≤ s.re} := by
      refine closure_minimal (fun s hs ↦ le_of_lt hs.1)
        (isClosed_le continuous_const Complex.continuous_re)
    have hdiffOn : DifferentiableOn ℂ G {s : ℂ | -1 / 2 ≤ s.re} := fun s hs ↦
      ((differentiable_entireRankinSelbergReg f s).div
        ((differentiableAt_id.add_const 2).pow 5) (hden_ne s hs)).differentiableWithinAt
    exact ⟨hdiffOn.mono fun s hs ↦ le_of_lt hs.1, (hdiffOn.continuousOn).mono hcl⟩
  obtain ⟨CG1, hCG1_pos, hCG1⟩ := norm_inv_Gamma_strip_le (-1 / 2) 2 (by norm_num)
  obtain ⟨CG2, hCG2_pos, hCG2⟩ := norm_inv_Gamma_strip_le (1 / 2) 3 (by norm_num)
  obtain ⟨CGk, hCGk_pos, hCGk⟩ :=
    norm_inv_Gamma_strip_le ((k : ℝ) - 3 / 2) ((k : ℝ) + 1) (by linarith)
  have hBL0 : ∀ d : {x // x ∈ N.divisors}, ∃ B : ℝ, 0 < B ∧ ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 2 →
      ‖(thetaWeakFEPair f (N / d.1)
          (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) (Nat.dvd_of_mem_divisors d.2))
            (Nat.pos_of_mem_divisors d.2))).Λ₀ s‖ ≤ B := fun d ↦
    exists_norm_Lambda0_strip_le f _
  choose BL0 hBL0_pos hBL0_bd using hBL0
  have hG_grow : ∃ c < Real.pi / (2 - (-1 / 2 : ℝ)), ∃ B : ℝ,
      G =O[Filter.comap (abs ∘ Complex.im) Filter.atTop ⊓
        Filter.principal (Complex.re ⁻¹' Set.Ioo (-1 / 2 : ℝ) 2)]
        fun s ↦ Real.exp (B * Real.exp (c * |s.im|)) := by
    have hc_lt : (1 : ℝ) < Real.pi / (2 - (-1 / 2 : ℝ)) := by
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      rw [lt_div_iff₀ (by norm_num)]
      linarith
    let Kpre : ℝ := (2 : ℝ)⁻¹ * (N : ℝ) ^ (1 / 2 : ℝ) * Real.pi ^ (2 : ℝ) *
      (4 * Real.pi) ^ ((k : ℝ) + 1) * CGk
    let Ksum : ℝ := ∑ d ∈ N.divisors.attach, (d.1 : ℝ) ^ (1 / 2 : ℝ) *
      ((3 * BL0 d + ‖gamma0PeterssonSelf f‖) * CG1 + 3 * ‖gamma0PeterssonSelf f‖ * CG2)
    refine ⟨1, hc_lt, 8, Asymptotics.isBigO_iff.mpr ⟨Kpre * Ksum + 1, ?_⟩⟩
    rw [Filter.eventually_inf_principal]
    refine Filter.Eventually.of_forall fun s hs ↦ ?_
    rw [Set.mem_preimage, Set.mem_Ioo] at hs
    have hsl : -1 / 2 ≤ s.re := hs.1.le
    have hsh : s.re ≤ 2 := hs.2.le
    have hden_ge1 : 1 ≤ ‖(s + 2) ^ 5‖ := by
      rw [norm_pow]
      have h1 : (1 : ℝ) ≤ ‖s + 2‖ := by
        have hre : (s + 2).re = s.re + 2 := by simp
        calc (1 : ℝ) ≤ |s.re + 2| := by rw [abs_of_pos (by linarith)]; linarith
          _ = |(s + 2).re| := by rw [hre]
          _ ≤ ‖s + 2‖ := Complex.abs_re_le_norm _
      exact one_le_pow₀ h1
    have hGs_le : ‖G s‖ ≤ ‖entireRankinSelbergReg f s‖ := by
      dsimp only [G]
      rw [norm_div]
      exact (div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hden_ge1).trans_eq (div_one _)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := mod_cast NeZero.pos N
    have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    have h4pi1 : (1 : ℝ) ≤ 4 * Real.pi := by linarith [Real.two_le_pi]
    have hs1_le : ‖s - 1‖ ≤ 3 * Real.exp |s.im| := by
      have hre : |(s - 1).re| ≤ 2 := by
        simp only [sub_re, one_re]; rw [abs_le]; constructor <;> linarith
      have him : |(s - 1).im| = |s.im| := by simp
      have htri : ‖s - 1‖ ≤ |(s - 1).re| + |(s - 1).im| := Complex.norm_le_abs_re_add_abs_im _
      have hexp := Real.add_one_le_exp |s.im|
      linarith [abs_nonneg s.im]
    have hreg_le : ‖entireRankinSelbergReg f s‖ ≤
        Kpre * Ksum * Real.exp ((2 * Real.pi + 1) * |s.im|) := by
      rw [entireRankinSelbergReg_def, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
        norm_inv, Complex.norm_ofNat, Complex.norm_natCast_cpow_of_pos (NeZero.pos N),
        Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
        show (4 * Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi)]
      have h1 : (N : ℝ) ^ (-s).re ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by simp; linarith)
      have h2 : Real.pi ^ s.re ≤ Real.pi ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hpi1 hsh
      have h3 : (4 * Real.pi) ^ (s + (k : ℂ) - 1).re ≤ (4 * Real.pi) ^ ((k : ℝ) + 1) :=
        Real.rpow_le_rpow_of_exponent_le h4pi1 (by simp; linarith)
      have h4 : ‖(Complex.Gamma (s + (k : ℂ) - 1))⁻¹‖ ≤ CGk * Real.exp (Real.pi * |s.im|) := by
        simpa using hCGk (s + (k : ℂ) - 1) (by simp; linarith) (by simp; linarith)
      have hpre_le : (2 : ℝ)⁻¹ * (N : ℝ) ^ (-s).re * Real.pi ^ s.re *
          (4 * Real.pi) ^ (s + (k : ℂ) - 1).re * ‖(Complex.Gamma (s + (k : ℂ) - 1))⁻¹‖ ≤
          Kpre * Real.exp (Real.pi * |s.im|) := by
        dsimp only [Kpre]
        calc (2 : ℝ)⁻¹ * (N : ℝ) ^ (-s).re * Real.pi ^ s.re *
              (4 * Real.pi) ^ (s + (k : ℂ) - 1).re * ‖(Complex.Gamma (s + (k : ℂ) - 1))⁻¹‖
            ≤ (2 : ℝ)⁻¹ * (N : ℝ) ^ (1 / 2 : ℝ) * Real.pi ^ (2 : ℝ) *
              (4 * Real.pi) ^ ((k : ℝ) + 1) * (CGk * Real.exp (Real.pi * |s.im|)) := by gcongr
          _ = _ := by ring
      have hsum_le : ‖∑ d ∈ N.divisors.attach, (ArithmeticFunction.moebius d.1 : ℂ) *
          (d.1 : ℂ) ^ (-s) * (((s - 1) * (thetaWeakFEPair f (N / d.1)
              (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) (Nat.dvd_of_mem_divisors d.2))
                (Nat.pos_of_mem_divisors d.2))).Λ₀ s +
            gamma0PeterssonSelf f) * (Complex.Gamma s)⁻¹ -
            (s - 1) * gamma0PeterssonSelf f * (Complex.Gamma (s + 1))⁻¹)‖ ≤
          Ksum * Real.exp ((Real.pi + 1) * |s.im|) := by
        refine (norm_sum_le _ _).trans ?_
        dsimp only [Ksum]; rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun d _ ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_mem_divisors d.2)]
        have hd1 : (1 : ℝ) ≤ (d.1 : ℝ) := mod_cast Nat.pos_of_mem_divisors d.2
        have hd_pow : (d.1 : ℝ) ^ (-s).re ≤ (d.1 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hd1 (by simp; linarith)
        have hmob : ‖(ArithmeticFunction.moebius d.1 : ℂ)‖ ≤ 1 := by
          by_cases hsf : Squarefree d.1
          · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
          · simp [ArithmeticFunction.moebius, hsf]
        have hexp1 : 1 ≤ Real.exp |s.im| := Real.one_le_exp (abs_nonneg _)
        have hG1 := hCG1 s hsl hsh
        have hG2 : ‖(Complex.Gamma (s + 1))⁻¹‖ ≤ CG2 * Real.exp (Real.pi * |s.im|) := by
          simpa using hCG2 (s + 1) (by simp; linarith) (by simp; linarith)
        have hd_div_pos : 0 < N / d.1 :=
          Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) (Nat.dvd_of_mem_divisors d.2))
            (Nat.pos_of_mem_divisors d.2)
        have hinner : ‖((s - 1) * (thetaWeakFEPair f (N / d.1) hd_div_pos).Λ₀ s +
            gamma0PeterssonSelf f) * (Complex.Gamma s)⁻¹ -
            (s - 1) * gamma0PeterssonSelf f * (Complex.Gamma (s + 1))⁻¹‖ ≤
            ((3 * BL0 d + ‖gamma0PeterssonSelf f‖) * CG1 +
              3 * ‖gamma0PeterssonSelf f‖ * CG2) * Real.exp ((Real.pi + 1) * |s.im|) := by
          have hexp_mul : Real.exp |s.im| * Real.exp (Real.pi * |s.im|) =
              Real.exp ((Real.pi + 1) * |s.im|) := by
            rw [← Real.exp_add]; congr 1; ring
          have ha : ‖((s - 1) * (thetaWeakFEPair f (N / d.1) hd_div_pos).Λ₀ s +
              gamma0PeterssonSelf f) * (Complex.Gamma s)⁻¹‖ ≤
              (3 * BL0 d + ‖gamma0PeterssonSelf f‖) * CG1 * Real.exp ((Real.pi + 1) * |s.im|) := by
            rw [norm_mul]
            have hsum1 : ‖(s - 1) * (thetaWeakFEPair f (N / d.1) hd_div_pos).Λ₀ s +
                gamma0PeterssonSelf f‖ ≤
                (3 * BL0 d + ‖gamma0PeterssonSelf f‖) * Real.exp |s.im| := by
              calc ‖(s - 1) * (thetaWeakFEPair f (N / d.1) hd_div_pos).Λ₀ s +
                      gamma0PeterssonSelf f‖
                  ≤ ‖s - 1‖ * ‖(thetaWeakFEPair f (N / d.1) hd_div_pos).Λ₀ s‖ +
                    ‖gamma0PeterssonSelf f‖ := (norm_add_le _ _).trans (by rw [norm_mul])
                _ ≤ (3 * Real.exp |s.im|) * BL0 d + ‖gamma0PeterssonSelf f‖ * Real.exp |s.im| := by
                    gcongr
                    · exact hBL0_bd d s hsl hsh
                    · exact le_mul_of_one_le_right (norm_nonneg _) hexp1
                _ = _ := by ring
            have hBL0_d : 0 < BL0 d := hBL0_pos d
            calc ‖(s - 1) * (thetaWeakFEPair f (N / d.1) hd_div_pos).Λ₀ s +
                    gamma0PeterssonSelf f‖ *
                  ‖(Complex.Gamma s)⁻¹‖
                ≤ ((3 * BL0 d + ‖gamma0PeterssonSelf f‖) * Real.exp |s.im|) *
                  (CG1 * Real.exp (Real.pi * |s.im|)) :=
                  mul_le_mul hsum1 hG1 (norm_nonneg _) (by positivity)
              _ = (3 * BL0 d + ‖gamma0PeterssonSelf f‖) * CG1 *
                  (Real.exp |s.im| * Real.exp (Real.pi * |s.im|)) := by ring
              _ = _ := by rw [hexp_mul]
          have hb : ‖(s - 1) * gamma0PeterssonSelf f * (Complex.Gamma (s + 1))⁻¹‖ ≤
              3 * ‖gamma0PeterssonSelf f‖ * CG2 * Real.exp ((Real.pi + 1) * |s.im|) := by
            rw [norm_mul, norm_mul]
            calc ‖s - 1‖ * ‖gamma0PeterssonSelf f‖ * ‖(Complex.Gamma (s + 1))⁻¹‖
                ≤ (3 * Real.exp |s.im|) * ‖gamma0PeterssonSelf f‖ *
                  (CG2 * Real.exp (Real.pi * |s.im|)) := by gcongr
              _ = 3 * ‖gamma0PeterssonSelf f‖ * CG2 *
                  (Real.exp |s.im| * Real.exp (Real.pi * |s.im|)) := by ring
              _ = _ := by rw [hexp_mul]
          exact (norm_sub_le _ _).trans (by linarith)
        calc ‖(ArithmeticFunction.moebius d.1 : ℂ)‖ * (d.1 : ℝ) ^ (-s).re * ‖_‖
            ≤ 1 * (d.1 : ℝ) ^ (1 / 2 : ℝ) * (((3 * BL0 d + ‖gamma0PeterssonSelf f‖) * CG1 +
                3 * ‖gamma0PeterssonSelf f‖ * CG2) * Real.exp ((Real.pi + 1) * |s.im|)) :=
              mul_le_mul (mul_le_mul hmob hd_pow (by positivity) zero_le_one) hinner (norm_nonneg _)
                (by positivity)
          _ = _ := by ring
      have _hKpre_nn : 0 ≤ Kpre := by positivity
      calc (2 : ℝ)⁻¹ * (N : ℝ) ^ (-s).re * Real.pi ^ s.re *
            (4 * Real.pi) ^ (s + (k : ℂ) - 1).re * ‖(Complex.Gamma (s + (k : ℂ) - 1))⁻¹‖ * ‖_‖
          ≤ (Kpre * Real.exp (Real.pi * |s.im|)) *
            (Ksum * Real.exp ((Real.pi + 1) * |s.im|)) :=
            mul_le_mul hpre_le hsum_le (norm_nonneg _) (by positivity)
        _ = Kpre * Ksum * (Real.exp (Real.pi * |s.im|) * Real.exp ((Real.pi + 1) * |s.im|)) := by
            ring
        _ = Kpre * Ksum * Real.exp ((2 * Real.pi + 1) * |s.im|) := by
            rw [← Real.exp_add]; congr 2; ring
    have hexp_dom : Real.exp ((2 * Real.pi + 1) * |s.im|) ≤
        Real.exp (8 * Real.exp (1 * |s.im|)) := by
      refine Real.exp_le_exp.mpr ?_
      have hpi4 : Real.pi < 7 / 2 := by linarith [Real.pi_lt_d2]
      have hle : |s.im| ≤ Real.exp |s.im| := by linarith [Real.add_one_le_exp |s.im|]
      rw [one_mul]
      nlinarith [abs_nonneg s.im]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hKsum_nn : 0 ≤ Ksum := Finset.sum_nonneg fun d _ ↦ mul_nonneg (by positivity)
      (add_nonneg (mul_nonneg (by linarith [hBL0_pos d, norm_nonneg (gamma0PeterssonSelf f)])
        hCG1_pos.le) (by positivity))
    calc ‖G s‖ ≤ Kpre * Ksum * Real.exp ((2 * Real.pi + 1) * |s.im|) := hGs_le.trans hreg_le
      _ ≤ (Kpre * Ksum + 1) * Real.exp (8 * Real.exp (1 * |s.im|)) :=
          mul_le_mul (by linarith) hexp_dom (Real.exp_pos _).le (by positivity)
  obtain ⟨CL, hCL_pos, hCL_bd⟩ := exists_norm_rankinSelbergContinuation_neg_half_le hk f hfχ
  let ML : ℝ := 2 * CL
  have hG_left : ∀ s : ℂ, s.re = -1 / 2 → ‖G s‖ ≤ ML := fun s hs ↦ by
    have hs_eq : s = ((-1 / 2 : ℝ) : ℂ) + (s.im : ℂ) * Complex.I :=
      Complex.ext (by simp [hs]) (by simp)
    have hs0 : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hs; norm_num at hs
    have hs1 : s ≠ 1 := fun h ↦ by rw [h, one_re] at hs; norm_num at hs
    dsimp only [G]
    rw [entireRankinSelbergReg_eq_sub_one_mul f hs0 hs1, norm_div, norm_mul, norm_pow]
    have hs1_le : ‖s - 1‖ ≤ 2 * ‖s + 2‖ := by
      have h1 : ‖s - 1‖ ^ 2 = (9 / 4 : ℝ) + s.im ^ 2 := by
        have : s - 1 = ((-3 / 2 : ℝ) : ℂ) + (s.im : ℂ) * Complex.I :=
          Complex.ext (by simp [hs]; norm_num) (by simp)
        rw [this, norm_sq_add_const_I]; norm_num
      have h2 : ‖s + 2‖ ^ 2 = (9 / 4 : ℝ) + s.im ^ 2 := by
        have : s + 2 = ((3 / 2 : ℝ) : ℂ) + (s.im : ℂ) * Complex.I :=
          Complex.ext (by simp [hs]; norm_num) (by simp)
        rw [this, norm_sq_add_const_I]; norm_num
      nlinarith [norm_nonneg (s - 1), norm_nonneg (s + 2)]
    have hsq_le : 1 + s.im ^ 2 ≤ ‖s + 2‖ ^ 2 := by
      have : s + 2 = ((3 / 2 : ℝ) : ℂ) + (s.im : ℂ) * Complex.I :=
        Complex.ext (by simp [hs]; norm_num) (by simp)
      rw [this, norm_sq_add_const_I]; norm_num
    have hR_le : ‖rankinSelbergContinuation f s‖ ≤ CL * (1 + s.im ^ 2) ^ 2 := by
      conv_lhs => rw [hs_eq]
      exact hCL_bd s.im
    have hden_pos : 0 < ‖s + 2‖ ^ 5 := pow_pos (norm_pos_iff.mpr fun h ↦ by
      have := congrArg Complex.re h; simp [hs] at this; norm_num at this) 5
    rw [div_le_iff₀ hden_pos]
    calc ‖s - 1‖ * ‖rankinSelbergContinuation f s‖
        ≤ (2 * ‖s + 2‖) * (CL * (1 + s.im ^ 2) ^ 2) :=
          mul_le_mul hs1_le hR_le (norm_nonneg _) (by positivity)
      _ ≤ (2 * ‖s + 2‖) * (CL * (‖s + 2‖ ^ 2) ^ 2) := by gcongr
      _ = ML * ‖s + 2‖ ^ 5 := by dsimp only [ML]; ring
  let CR : ℝ := (∑' n : ℕ, ‖LSeries.term (fun m : ℕ ↦ (1 : DirichletCharacter ℂ N) m) (4 : ℂ) n‖) *
    (∑' n : ℕ, ‖LSeries.term (fun m : ℕ ↦ ((‖(qExpansion 1 f).coeff m‖ ^ 2 : ℝ) : ℂ))
      ((2 : ℂ) + (k : ℂ) - 1) n‖)
  have hCR_nn : 0 ≤ CR := mul_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)
    (tsum_nonneg fun _ ↦ norm_nonneg _)
  have hG_right : ∀ s : ℂ, s.re = 2 → ‖G s‖ ≤ CR := fun s hs ↦ by
    have hs0 : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hs; norm_num at hs
    have hs1 : s ≠ 1 := fun h ↦ by rw [h, one_re] at hs; norm_num at hs
    have hgt1 : 1 < s.re := by linarith
    dsimp only [G]
    rw [entireRankinSelbergReg_eq_sub_one_mul f hs0 hs1,
      rankinSelbergContinuation_eq_LFunction_mul_normSqCoeffLSeries hk1 f hfχ hgt1,
      DirichletCharacter.LFunction_eq_LSeries _ (by simp [hs]; norm_num), normSqCoeffLSeries_def,
      norm_div, norm_mul, norm_mul, norm_pow]
    have hL_le : ‖LSeries (fun n : ℕ ↦ (1 : DirichletCharacter ℂ N) n) (2 * s)‖ ≤
        ∑' n : ℕ, ‖LSeries.term (fun m : ℕ ↦ (1 : DirichletCharacter ℂ N) m) (4 : ℂ) n‖ := by
      have hsL := ZMod.LSeriesSummable_of_one_lt_re (1 : DirichletCharacter ℂ N) (s := 2 * s)
        (by simp [hs]; norm_num)
      refine (norm_tsum_le_tsum_norm hsL.norm).trans_eq (tsum_congr fun n ↦ ?_)
      rw [LSeries.norm_term_eq, LSeries.norm_term_eq]; simp [hs]; norm_num
    have hN_le : ‖LSeries (fun n : ℕ ↦ ((‖(qExpansion 1 f).coeff n‖ ^ 2 : ℝ) : ℂ))
        (s + (k : ℂ) - 1)‖ ≤
        ∑' n : ℕ, ‖LSeries.term (fun m : ℕ ↦ ((‖(qExpansion 1 f).coeff m‖ ^ 2 : ℝ) : ℂ))
          ((2 : ℂ) + (k : ℂ) - 1) n‖ := by
      have hsN := LSeriesSummable_norm_sq_qExpansion_coeff f (w := s + (k : ℂ) - 1)
        (by simp [hs]; linarith)
      refine (norm_tsum_le_tsum_norm hsN.norm).trans_eq (tsum_congr fun n ↦ ?_)
      rw [LSeries.norm_term_eq, LSeries.norm_term_eq]; simp [hs]
    have hs1_le : ‖s - 1‖ ≤ ‖s + 2‖ := by
      have h1 : ‖s - 1‖ ^ 2 = 1 + s.im ^ 2 := by
        have : s - 1 = ((1 : ℝ) : ℂ) + (s.im : ℂ) * Complex.I :=
          Complex.ext (by simp [hs]; norm_num) (by simp)
        rw [this, norm_sq_add_const_I]; norm_num
      have h2 : ‖s + 2‖ ^ 2 = 16 + s.im ^ 2 := by
        have : s + 2 = ((4 : ℝ) : ℂ) + (s.im : ℂ) * Complex.I :=
          Complex.ext (by simp [hs]; norm_num) (by simp)
        rw [this, norm_sq_add_const_I]; norm_num
      nlinarith [norm_nonneg (s - 1), norm_nonneg (s + 2)]
    have hden_ge : ‖s + 2‖ ≤ ‖s + 2‖ ^ 5 := by
      have hge1 : 1 ≤ ‖s + 2‖ := by
        calc (1 : ℝ) ≤ |(s + 2).re| := by simp [hs]; norm_num
          _ ≤ ‖s + 2‖ := Complex.abs_re_le_norm _
      exact le_self_pow₀ hge1 (by omega)
    have hden_pos : 0 < ‖s + 2‖ ^ 5 := pow_pos (norm_pos_iff.mpr fun h ↦ by
      have := congrArg Complex.re h; simp [hs] at this) 5
    rw [div_le_iff₀ hden_pos]
    calc ‖s - 1‖ * (‖LSeries (fun n : ℕ ↦ (1 : DirichletCharacter ℂ N) n) (2 * s)‖ *
          ‖LSeries (fun n : ℕ ↦ ((‖(qExpansion 1 f).coeff n‖ ^ 2 : ℝ) : ℂ)) (s + (k : ℂ) - 1)‖)
        ≤ ‖s + 2‖ * CR := mul_le_mul hs1_le (mul_le_mul hL_le hN_le (norm_nonneg _)
          (tsum_nonneg fun _ ↦ norm_nonneg _)) (by positivity) (norm_nonneg _)
      _ = CR * ‖s + 2‖ := mul_comm _ _
      _ ≤ CR * ‖s + 2‖ ^ 5 := mul_le_mul_of_nonneg_left hden_ge hCR_nn
  let M : ℝ := max ML CR
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity : 0 < ML) (le_max_left _ _)
  refine ⟨M * 4 ^ 5, by positivity, fun s hsl hsh ↦ ?_⟩
  have hGs : ‖G s‖ ≤ M :=
    PhragmenLindelof.vertical_strip hG_diff hG_grow
      (fun w hw ↦ (hG_left w hw).trans (le_max_left _ _))
      (fun w hw ↦ (hG_right w hw).trans (le_max_right _ _)) hsl hsh
  have hden_pos : 0 < ‖(s + 2) ^ 5‖ := norm_pos_iff.mpr (hden_ne s hsl)
  have hreg : ‖entireRankinSelbergReg f s‖ ≤ M * ‖s + 2‖ ^ 5 := by
    dsimp only [G] at hGs
    rw [norm_div, div_le_iff₀ hden_pos, norm_pow] at hGs
    exact hGs
  have hs2_le : ‖s + 2‖ ≤ 4 * (1 + |s.im|) := by
    have htri : ‖s + 2‖ ≤ |(s + 2).re| + |(s + 2).im| := Complex.norm_le_abs_re_add_abs_im _
    have hre : |(s + 2).re| ≤ 4 := by
      simp only [add_re, re_ofNat]; rw [abs_le]; constructor <;> linarith
    have him : |(s + 2).im| = |s.im| := by simp
    linarith [abs_nonneg s.im]
  calc ‖entireRankinSelbergReg f s‖
      ≤ M * ‖s + 2‖ ^ 5 := hreg
    _ ≤ M * (4 * (1 + |s.im|)) ^ 5 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs2_le 5) hM_pos.le
    _ = M * 4 ^ 5 * (1 + |s.im|) ^ 5 := by ring

end StripPhragmenLindelof

end PaperLib.NumberTheory.Iwasawa.KatoCohortAssembly
