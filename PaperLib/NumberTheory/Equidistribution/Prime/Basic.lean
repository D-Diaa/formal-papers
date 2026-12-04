module

public import PaperLib.NumberTheory.CongruentPrimes.Defs
public import PaperLib.NumberTheory.Equidistribution.Prime.ExponentialSum
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.Dynamics.NilfactorGowers.SiegelWalfisz
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.NumberTheory.PrimeCounting

/-!
# Vinogradov's Prime Equidistribution Theorem

This module completes the proof of I. M. Vinogradov's prime equidistribution theorem: for a real
number $\alpha \in \mathbb{R}$, the linear prime-multiple sequence $n \mapsto \alpha p_n$ (both
$1$-indexed via `Nat.nthPrimeOne` and $0$-indexed via `Nat.nth Nat.Prime`) is equidistributed
modulo $1$ if and only if $\alpha$ is irrational.

Starting from the irrational von Mangoldt exponential-sum limit
`PaperLib.CircleMethod.tendsto_primeExpSum_div_of_irrational`, we strip higher prime powers via
Chebyshev's $\psi - \vartheta$ bound, remove the $\log p$ weight using the Prime Number Theorem,
transfer from primes $p \le N$ to the enumerated $k$-th prime $p_k$, and combine with Weyl's
equidistribution criterion and the rational harmonic obstruction.

## Main declarations

- `PaperLib.CircleMethod.tendsto_sum_primesLE_log_stdExp_div`,
  `PaperLib.CircleMethod.tendsto_log_div_mul_sum_primesLE_stdExp`,
  `PaperLib.CircleMethod.tendsto_avg_nthPrimeOne_stdExp`: prime-power stripping, logarithmic
  de-weighting, and Prime Number Theorem transfer to $k^{-1} \sum_{i = 1}^{k} e(\theta p_i) \to 0$.
- `PaperLib.Real.isEquidistributedModOne_mul_nthPrimeOne_iff`,
  `PaperLib.Real.isEquidistributedModOne_nthPrimeOne_mul_iff`,
  `PaperLib.Real.isEquidistributedModOne_mul_nth_prime_iff`,
  `PaperLib.Real.isEquidistributedModOne_nth_prime_mul_iff`,
  `PaperLib.Real.tfae_isEquidistributedModOne_mul_nthPrimeOne`: Vinogradov's characterization of
  equidistribution modulo $1$ of $(\alpha p_n)$ and $(\alpha q_n)$.
- `PaperLib.Real.isEquidistributedModOne_sqrt_two_mul_nthPrimeOne`,
  `PaperLib.Real.not_isEquidistributedModOne_ratCast_mul_nthPrimeOne`,
  `PaperLib.Real.not_isEquidistributedModOne_ratCast_mul_nth_prime`,
  `PaperLib.Real.not_isWellDistributedModOne_ratCast_mul_nthPrimeOne`,
  `PaperLib.Real.not_isWellDistributedModOne_ratCast_mul_nth_prime`: concrete quadratic witness and
  rational obstructions.
-/

public section

open Finset Filter
open scoped Topology

/-! ### Section 1: Prime-Power Stripping, Logarithmic De-Weighting, and Prime Enumeration -/

namespace PaperLib.CircleMethod

open _root_.CircleMethod

private lemma tendsto_two_mul_sqrt_mul_log_div_atTop :
    Tendsto (fun x : ℝ ↦ 2 * Real.sqrt x * Real.log x / x) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have hmul : Tendsto (fun x : ℝ ↦ 2 * (Real.log x / x ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using hlog.const_mul 2
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.sqrt_eq_rpow]
  have hpos : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx (1 / 2)
  have hx_eq : x = x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hx]; norm_num
  rw [mul_div_assoc', div_eq_div_iff hpos.ne' hx.ne']
  calc 2 * Real.log x * x
      = 2 * Real.log x * (x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) := by rw [← hx_eq]
    _ = 2 * x ^ (1 / 2 : ℝ) * Real.log x * x ^ (1 / 2 : ℝ) := by ring

/-- If $N^{-1} \sum_{n \le N} \Lambda(n)\,e(n\theta) \to 0$, then higher prime powers vanish in
the limit and $N^{-1} \sum_{p \le N} (\log p)\,e(p\theta) \to 0$. -/
theorem tendsto_sum_primesLE_log_stdExp_div {θ : ℝ}
    (h : Tendsto (fun N : ℕ ↦ ((N : ℂ)⁻¹) * primeExpSum (N : ℝ) θ) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ((N : ℂ)⁻¹) *
      ∑ p ∈ N.primesLE, (Real.log (p : ℝ) : ℂ) * stdExp ((p : ℝ) * θ)) atTop (𝓝 0) := by
  have hdiff : Tendsto (fun N : ℕ ↦ ((N : ℂ)⁻¹) * primeExpSum (N : ℝ) θ -
      ((N : ℂ)⁻¹) * ∑ p ∈ N.primesLE, (Real.log (p : ℝ) : ℂ) * stdExp ((p : ℝ) * θ))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun N : ℕ ↦ 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) / (N : ℝ))
        atTop (𝓝 0) :=
      tendsto_two_mul_sqrt_mul_log_div_atTop.comp tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0
    filter_upwards [eventually_ge_atTop 2] with N hN2
    rw [← mul_sub, primeExpSum_def, Nat.floor_natCast]
    have hprimes_eq : N.primesLE = (Icc 1 N).filter Nat.Prime := by
      ext p; simp only [Nat.mem_primesLE, mem_filter, mem_Icc]
      exact ⟨fun ⟨hle, hp⟩ ↦ ⟨⟨hp.one_le, hle⟩, hp⟩, fun ⟨⟨_, hle⟩, hp⟩ ↦ ⟨hle, hp⟩⟩
    have hp_sum : ∑ p ∈ N.primesLE, (Real.log (p : ℝ) : ℂ) * stdExp ((p : ℝ) * θ) =
        ∑ n ∈ (Icc 1 N).filter Nat.Prime,
          (ArithmeticFunction.vonMangoldt n : ℂ) * stdExp ((n : ℝ) * θ) := by
      rw [hprimes_eq]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [mem_filter] at hp
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp.2]
    rw [hp_sum]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Icc 1 N) Nat.Prime
      (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ) * stdExp ((n : ℝ) * θ))).symm
    rw [hsplit, add_sub_cancel_left, norm_mul, norm_inv, Complex.norm_natCast]
    have hpp_le : ‖∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬ n.Prime),
          (ArithmeticFunction.vonMangoldt n : ℂ) * stdExp ((n : ℝ) * θ)‖ ≤
        2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
      have hpsi_sub : ∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬ n.Prime),
            ArithmeticFunction.vonMangoldt n =
          Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ) := by
        rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_primesLE, Nat.floor_natCast,
          hprimes_eq]
        have hIcc0 : ∑ n ∈ Icc 0 N, ArithmeticFunction.vonMangoldt n =
            ∑ n ∈ Icc 1 N, ArithmeticFunction.vonMangoldt n := by
          rw [show Icc 0 N = insert 0 (Icc 1 N) by ext x; simp; omega,
            Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
        have htheta_eq : ∑ p ∈ (Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) =
            ∑ p ∈ (Icc 1 N).filter Nat.Prime, ArithmeticFunction.vonMangoldt p :=
          Finset.sum_congr rfl fun p hp ↦
            (ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2).symm
        rw [hIcc0, htheta_eq,
          ← Finset.sum_filter_add_sum_filter_not (Icc 1 N) Nat.Prime
            (fun n ↦ ArithmeticFunction.vonMangoldt n)]
        ring
      calc _ ≤ ∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬ n.Prime), ArithmeticFunction.vonMangoldt n :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ by
              rw [norm_mul, norm_stdExp, mul_one, Complex.norm_real,
                Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg])
        _ = Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ) := hpsi_sub
        _ ≤ |Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)| := le_abs_self _
        _ ≤ 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) :=
            Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by exact_mod_cast (by omega : 1 ≤ N))
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hpp_le (by positivity)
  simpa using h.sub hdiff

/-- If $N^{-1} \sum_{p \le N} (\log p)\,e(p\theta) \to 0$, then replacing $\log p$ by $\log N$
yields $(\log N / N) \sum_{p \le N} e(p\theta) \to 0$. -/
theorem tendsto_log_div_mul_sum_primesLE_stdExp {θ : ℝ}
    (h : Tendsto (fun N : ℕ ↦ ((N : ℂ)⁻¹) *
      ∑ p ∈ N.primesLE, (Real.log (p : ℝ) : ℂ) * stdExp ((p : ℝ) * θ)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ((Real.log (N : ℝ) / (N : ℝ) : ℝ) : ℂ) *
      ∑ p ∈ N.primesLE, stdExp ((p : ℝ) * θ)) atTop (𝓝 0) := by
  have hdiff : Tendsto (fun N : ℕ ↦
      ((Real.log (N : ℝ) / (N : ℝ) : ℝ) : ℂ) * (∑ p ∈ N.primesLE, stdExp ((p : ℝ) * θ)) -
      ((N : ℂ)⁻¹) * ∑ p ∈ N.primesLE, (Real.log (p : ℝ) : ℂ) * stdExp ((p : ℝ) * θ))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    obtain ⟨C_pnt, _, hPNT⟩ :=
      MeasureTheory.PolynomialSiegelWalfisz.exists_pnt_psi_poly_error 1
    have hlog_atTop : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hev_dom : ∀ᶠ N : ℕ in atTop,
        ‖(Real.log (N : ℝ)) ^ (4 : ℝ)‖ ≤ ‖(N : ℝ) ^ (1 / 2 : ℝ)‖ :=
      tendsto_natCast_atTop_atTop.eventually
        (isLittleO_log_rpow_rpow_atTop 4 (by norm_num : (0 : ℝ) < 1 / 2)).eventuallyLE
    have h0 : Tendsto (fun N : ℕ ↦ 21 * (Real.log (N : ℝ)) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        hlog_atTop).const_mul 21
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0
    filter_upwards [eventually_ge_atTop 55, hev_dom,
      hlog_atTop.eventually (eventually_ge_atTop (max 100 (2 * C_pnt + 2)))] with N hN55 hdom hL_ge
    have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    set L : ℝ := Real.log (N : ℝ)
    have hL100 : 100 ≤ L := (le_max_left _ _).trans hL_ge
    have hL_cpnt : 2 * C_pnt + 2 ≤ L := (le_max_right _ _).trans hL_ge
    have hL_pos : 0 < L := by linarith
    have hL4_le : L ^ (4 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      change ‖L ^ (4 : ℝ)‖ ≤ ‖(N : ℝ) ^ (1 / 2 : ℝ)‖ at hdom
      rwa [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hdom
    have hcomb : ((L / (N : ℝ) : ℝ) : ℂ) * (∑ p ∈ N.primesLE, stdExp ((p : ℝ) * θ)) -
        ((N : ℂ)⁻¹) * ∑ p ∈ N.primesLE, (Real.log (p : ℝ) : ℂ) * stdExp ((p : ℝ) * θ) =
        ((N : ℂ)⁻¹) * ∑ p ∈ N.primesLE,
          ((L - Real.log (p : ℝ) : ℝ) : ℂ) * stdExp ((p : ℝ) * θ) := by
      rw [show ((L / (N : ℝ) : ℝ) : ℂ) = ((N : ℂ)⁻¹) * (L : ℂ) by push_cast; ring,
        mul_assoc, Finset.mul_sum, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun p _ ↦ by push_cast; ring
    rw [hcomb, norm_mul, norm_inv, Complex.norm_natCast]
    let M : ℕ := ⌊(N : ℝ) / L ^ 2⌋₊
    have hNL2_ge2 : 2 ≤ (N : ℝ) / L ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : 2 * L ^ 2 ≤ L ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          show L ^ 4 = L ^ 2 * L ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (by nlinarith : 2 ≤ L ^ 2) (sq_nonneg L)
      have h2 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      linarith
    have hM_pos : 1 ≤ M :=
      Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ (N : ℝ) / L ^ 2))
    have hM_le : (M : ℝ) ≤ (N : ℝ) / L ^ 2 := Nat.floor_le (by positivity)
    have hM_ge : (N : ℝ) / (2 * L ^ 2) ≤ (M : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((N : ℝ) / L ^ 2)
      have hhalf : (N : ℝ) / L ^ 2 - 1 ≥ (N : ℝ) / (2 * L ^ 2) := by
        have : (1 : ℝ) ≤ (N : ℝ) / (2 * L ^ 2) := by
          rw [show (N : ℝ) / (2 * L ^ 2) = ((N : ℝ) / L ^ 2) / 2 by ring]; linarith
        have : (N : ℝ) / L ^ 2 - (N : ℝ) / (2 * L ^ 2) = (N : ℝ) / (2 * L ^ 2) := by ring
        linarith
      linarith
    have hlog_ratio : Real.log ((N : ℝ) / (M : ℝ)) ≤ 5 * L ^ (1 / 2 : ℝ) := by
      have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
      have hdiv_le : (N : ℝ) / (M : ℝ) ≤ 2 * L ^ 2 := by
        rw [div_le_iff₀ hMp]
        have := (div_le_iff₀ (by positivity : 0 < 2 * L ^ 2)).mp hM_ge
        linarith
      have hlogL : Real.log L ≤ 2 * L ^ (1 / 2 : ℝ) := by
        have h1 : Real.log (L ^ (1 / 2 : ℝ)) ≤ L ^ (1 / 2 : ℝ) :=
          (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
        rw [Real.log_rpow hL_pos] at h1; linarith
      calc Real.log ((N : ℝ) / (M : ℝ))
          ≤ Real.log (2 * L ^ 2) := Real.log_le_log (by positivity) hdiv_le
        _ = Real.log 2 + 2 * Real.log L := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; ring
        _ ≤ 1 + 4 * L ^ (1 / 2 : ℝ) := by linarith [Real.log_two_lt_d9]
        _ ≤ 5 * L ^ (1 / 2 : ℝ) := by
            have : (1 : ℝ) ≤ L ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
            linarith
    have hlogM_ge : L / 2 ≤ Real.log (M : ℝ) := by
      have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
      have hsqrtL_ge10 : 10 ≤ L ^ (1 / 2 : ℝ) := by
        have : (100 : ℝ) ^ (1 / 2 : ℝ) ≤ L ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) hL100 (by norm_num)
        have h100 : (100 : ℝ) ^ (1 / 2 : ℝ) = 10 := by
          rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← Real.rpow_natCast 10 2,
            ← Real.rpow_mul (by norm_num)]
          norm_num
        linarith
      have h5_le : 5 * L ^ (1 / 2 : ℝ) ≤ L / 2 := by
        have hLL : L = L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hL_pos]; norm_num
        nlinarith
      have hdiv_log : Real.log ((N : ℝ) / (M : ℝ)) = L - Real.log (M : ℝ) :=
        Real.log_div hNp.ne' hMp.ne'
      linarith
    have htheta_le : Chebyshev.theta (N : ℝ) ≤ 2 * (N : ℝ) := by
      have hpnt := hPNT (N : ℝ) (by exact_mod_cast (by omega : 3 ≤ N))
      rw [Real.rpow_one] at hpnt
      have hpsi_le : Chebyshev.psi (N : ℝ) ≤ (3 / 2 : ℝ) * (N : ℝ) := by
        have hdiv : C_pnt * (N : ℝ) / L ≤ (N : ℝ) / 2 := by
          rw [div_le_div_iff₀ hL_pos two_pos]
          nlinarith
        linarith [(abs_le.mp hpnt).2]
      linarith [Chebyshev.theta_le_psi (N : ℝ)]
    have hsum_le : ∑ p ∈ N.primesLE, (L - Real.log (p : ℝ)) ≤
        21 * (N : ℝ) * L ^ (-(1 / 2 : ℝ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not N.primesLE (· ≤ M)]
      have hlo : ∑ p ∈ N.primesLE.filter (· ≤ M), (L - Real.log (p : ℝ)) ≤ (N : ℝ) / L := by
        have hsub : N.primesLE.filter (· ≤ M) ⊆ Icc 1 M := fun p hp ↦ by
          rw [mem_filter, Nat.mem_primesLE] at hp
          exact mem_Icc.mpr ⟨hp.1.2.one_le, hp.2⟩
        have hcard : (#(N.primesLE.filter (· ≤ M)) : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
        calc _ ≤ ∑ _p ∈ N.primesLE.filter (· ≤ M), L := Finset.sum_le_sum fun p hp ↦ by
                rw [mem_filter, Nat.mem_primesLE] at hp
                linarith [Real.log_natCast_nonneg p]
          _ = (#(N.primesLE.filter (· ≤ M)) : ℝ) * L := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((N : ℝ) / L ^ 2) * L := mul_le_mul_of_nonneg_right (hcard.trans hM_le) hL_pos.le
          _ = (N : ℝ) / L := by field_simp [hL_pos.ne']
      have hhi : ∑ p ∈ N.primesLE.filter (fun p ↦ ¬ p ≤ M), (L - Real.log (p : ℝ)) ≤
          20 * (N : ℝ) * L ^ (-(1 / 2 : ℝ)) := by
        have hcard_hi : (#(N.primesLE.filter (fun p ↦ ¬ p ≤ M)) : ℝ) * (L / 2) ≤
            2 * (N : ℝ) := by
          calc (#(N.primesLE.filter (fun p ↦ ¬ p ≤ M)) : ℝ) * (L / 2)
              = ∑ _p ∈ N.primesLE.filter (fun p ↦ ¬ p ≤ M), (L / 2) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ p ∈ N.primesLE.filter (fun p ↦ ¬ p ≤ M), Real.log (p : ℝ) :=
                Finset.sum_le_sum fun p hp ↦ by
                  rw [mem_filter] at hp
                  exact hlogM_ge.trans (Real.log_le_log (Nat.cast_pos.mpr hM_pos)
                    (Nat.cast_le.mpr (by omega)))
            _ ≤ ∑ p ∈ N.primesLE, Real.log (p : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun p _ _ ↦ Real.log_natCast_nonneg p
            _ = Chebyshev.theta (N : ℝ) := by
                rw [Chebyshev.theta_eq_sum_primesLE, Nat.floor_natCast]
            _ ≤ 2 * (N : ℝ) := htheta_le
        have hcard_bd : (#(N.primesLE.filter (fun p ↦ ¬ p ≤ M)) : ℝ) ≤ 4 * (N : ℝ) / L := by
          rw [le_div_iff₀ hL_pos]; linarith
        calc _ ≤ ∑ _p ∈ N.primesLE.filter (fun p ↦ ¬ p ≤ M), (5 * L ^ (1 / 2 : ℝ)) :=
                Finset.sum_le_sum fun p hp ↦ by
                  rw [mem_filter] at hp
                  have hMp_le : Real.log (M : ℝ) ≤ Real.log (p : ℝ) :=
                    Real.log_le_log (Nat.cast_pos.mpr hM_pos) (Nat.cast_le.mpr (by omega))
                  have hdiv_log : Real.log ((N : ℝ) / (M : ℝ)) = L - Real.log (M : ℝ) :=
                    Real.log_div hNp.ne' (Nat.cast_pos.mpr hM_pos).ne'
                  linarith
          _ = (#(N.primesLE.filter (fun p ↦ ¬ p ≤ M)) : ℝ) * (5 * L ^ (1 / 2 : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (4 * (N : ℝ) / L) * (5 * L ^ (1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_right hcard_bd (by positivity)
          _ = 20 * (N : ℝ) * (L ^ (-1 : ℝ) * L ^ (1 / 2 : ℝ)) := by
                rw [Real.rpow_neg_one]; field_simp [hL_pos.ne']; ring
          _ = 20 * (N : ℝ) * L ^ (-(1 / 2 : ℝ)) := by
                rw [← Real.rpow_add hL_pos]; norm_num
      have hlo' : (N : ℝ) / L ≤ (N : ℝ) * L ^ (-(1 / 2 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) hNp.le
      linarith
    calc (N : ℝ)⁻¹ * ‖∑ p ∈ N.primesLE,
            ((L - Real.log (p : ℝ) : ℝ) : ℂ) * stdExp ((p : ℝ) * θ)‖
        ≤ (N : ℝ)⁻¹ * ∑ p ∈ N.primesLE, (L - Real.log (p : ℝ)) := by
          refine mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)) (by positivity)
          rw [Nat.mem_primesLE] at hp
          have hle : Real.log (p : ℝ) ≤ L :=
            Real.log_le_log (Nat.cast_pos.mpr hp.2.pos) (Nat.cast_le.mpr hp.1)
          rw [norm_mul, norm_stdExp, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (sub_nonneg.mpr hle)]
      _ ≤ (N : ℝ)⁻¹ * (21 * (N : ℝ) * L ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 21 * L ^ (-(1 / 2 : ℝ)) := by field_simp [hNp.ne']
  simpa using hdiff.add h

/-- If $(\log N / N) \sum_{p \le N} e(p\theta) \to 0$, then the unweighted Cesàro average over the
$1$-indexed primes satisfies $k^{-1} \sum_{i = 1}^{k} e(\theta p_i) \to 0$. -/
theorem tendsto_avg_nthPrimeOne_stdExp {θ : ℝ}
    (h : Tendsto (fun N : ℕ ↦ ((Real.log (N : ℝ) / (N : ℝ) : ℝ) : ℂ) *
      ∑ p ∈ N.primesLE, stdExp ((p : ℝ) * θ)) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ ((k : ℂ)⁻¹) *
      ∑ i ∈ Icc 1 k, stdExp ((Nat.nthPrimeOne i : ℝ) * θ)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hp_atTop : Tendsto Nat.nthPrimeOne atTop atTop := by
    rw [tendsto_atTop_atTop]
    exact fun b ↦ ⟨b, fun k hk ↦ hk.trans (Nat.le_nthPrimeOne k)⟩
  have hcomp : Tendsto (fun k : ℕ ↦ 2 * ‖((Real.log (Nat.nthPrimeOne k : ℝ) /
      (Nat.nthPrimeOne k : ℝ) : ℝ) : ℂ) *
      ∑ p ∈ (Nat.nthPrimeOne k).primesLE, stdExp ((p : ℝ) * θ)‖) atTop (𝓝 0) := by
    simpa using ((tendsto_zero_iff_norm_tendsto_zero.mp h).comp hp_atTop).const_mul 2
  obtain ⟨C_pnt, _, hPNT⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_pnt_psi_poly_error 1
  have hev_theta : ∀ᶠ x : ℝ in atTop, x / 2 ≤ Chebyshev.theta x := by
    filter_upwards [eventually_ge_atTop (3 : ℝ),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4 * C_pnt + 1)),
      tendsto_two_mul_sqrt_mul_log_div_atTop.eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with x hx hL hsq
    have hx0 : 0 < x := by linarith
    have hpnt := hPNT x hx
    rw [Real.rpow_one] at hpnt
    have hpsi_ge : (3 / 4 : ℝ) * x ≤ Chebyshev.psi x := by
      have hL_pos : 0 < Real.log x := by linarith
      have hdiv : C_pnt * x / Real.log x ≤ x / 4 := by
        rw [div_le_div_iff₀ hL_pos (by norm_num)]
        nlinarith
      linarith [(abs_le.mp hpnt).1]
    have hdiff_le : Chebyshev.psi x - Chebyshev.theta x ≤ x / 4 := by
      have h1 := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith : 1 ≤ x)
      have h2 := (div_lt_iff₀ hx0).mp hsq
      linarith [(abs_le.mp h1).2]
    linarith
  have hev_pk : ∀ᶠ k : ℕ in atTop,
      (Nat.nthPrimeOne k : ℝ) / 2 ≤ Chebyshev.theta (Nat.nthPrimeOne k : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hp_atTop).eventually hev_theta
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hcomp
  filter_upwards [eventually_ge_atTop 1, hev_pk] with k hk1 hth_pk
  set pk : ℕ := Nat.nthPrimeOne k
  have hpk_eq : pk = Nat.nth Nat.Prime (k - 1) := rfl
  have hpk_pos : (0 : ℝ) < pk := Nat.cast_pos.mpr (Nat.nthPrimeOne_pos k)
  have hlog_pk_pos : 0 < Real.log (pk : ℝ) :=
    Real.log_pos (by exact_mod_cast (lt_of_lt_of_le one_lt_two (Nat.two_le_nthPrimeOne k)))
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hsum_eq : ∑ i ∈ Icc 1 k, stdExp ((Nat.nthPrimeOne i : ℝ) * θ) =
      ∑ p ∈ pk.primesLE, stdExp ((p : ℝ) * θ) := by
    rw [Nat.sum_primesLE_eq_sum_range_nth, hpk_eq, Nat.primeCounting_nth_prime,
      Nat.sub_add_cancel hk1]
    have hbij : Icc 1 k = (range k).image (· + 1) := by
      ext i; simp only [mem_Icc, mem_image, mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨i - 1, by omega, by omega⟩,
        fun ⟨j, hj, hji⟩ ↦ ⟨by omega, by omega⟩⟩
    rw [hbij, Finset.sum_image (fun x _ y _ hxy ↦ by omega)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.nthPrimeOne_succ]
  have htheta_ub : Chebyshev.theta (pk : ℝ) ≤ (k : ℝ) * Real.log (pk : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE, Nat.floor_natCast, Nat.sum_primesLE_eq_sum_range_nth,
      hpk_eq, Nat.primeCounting_nth_prime, Nat.sub_add_cancel hk1]
    calc ∑ i ∈ range k, Real.log (Nat.nth Nat.Prime i : ℝ)
        ≤ ∑ _i ∈ range k, Real.log (pk : ℝ) := Finset.sum_le_sum fun i hi ↦ by
          rw [mem_range] at hi
          refine Real.log_le_log (Nat.cast_pos.mpr (Nat.prime_nth_prime i).pos)
            (Nat.cast_le.mpr ?_)
          rw [hpk_eq]
          exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
      _ = (k : ℝ) * Real.log (pk : ℝ) := by simp
  have hratio_le : (pk : ℝ) / ((k : ℝ) * Real.log (pk : ℝ)) ≤ 2 := by
    rw [div_le_iff₀ (mul_pos hk_pos hlog_pk_pos)]
    linarith
  rw [hsum_eq, norm_mul, norm_inv, Complex.norm_natCast]
  set S_pk : ℝ := ‖∑ p ∈ pk.primesLE, stdExp ((p : ℝ) * θ)‖
  have hS_nn : 0 ≤ S_pk := norm_nonneg _
  have hcomp_norm : ‖((Real.log (pk : ℝ) / (pk : ℝ) : ℝ) : ℂ) *
      ∑ p ∈ pk.primesLE, stdExp ((p : ℝ) * θ)‖ =
      (Real.log (pk : ℝ) / (pk : ℝ)) * S_pk := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hcomp_norm]
  calc (k : ℝ)⁻¹ * S_pk
      = ((pk : ℝ) / ((k : ℝ) * Real.log (pk : ℝ))) *
          ((Real.log (pk : ℝ) / (pk : ℝ)) * S_pk) := by
        field_simp [hk_pos.ne', hpk_pos.ne', hlog_pk_pos.ne']
    _ ≤ 2 * ((Real.log (pk : ℝ) / (pk : ℝ)) * S_pk) :=
        mul_le_mul_of_nonneg_right hratio_le (by positivity)

end PaperLib.CircleMethod

/-! ### Section 2: Vinogradov's Prime Equidistribution Theorem and Witnesses -/

namespace PaperLib.Real

open _root_.Real

/-- **Vinogradov's Prime Equidistribution Theorem ($1$-indexed)**: $(\alpha p_n)_{n \ge 1}$ is
equidistributed modulo $1$ if and only if $\alpha$ is irrational. -/
theorem isEquidistributedModOne_mul_nthPrimeOne_iff {α : ℝ} :
    IsEquidistributedModOne (fun n : ℕ ↦ α * (Nat.nthPrimeOne n : ℝ)) ↔ Irrational α := by
  constructor
  · intro heq
    rw [Irrational]
    rintro ⟨r, rfl⟩
    rw [isEquidistributedModOne_iff_tendsto_stdExp] at heq
    have hden_pos : 1 ≤ r.den := r.pos
    have hlim := heq r.den hden_pos
    have hconst : ∀ᶠ N : ℕ in atTop,
        ((N : ℂ)⁻¹) * ∑ n ∈ Icc 1 N,
          CircleMethod.stdExp ((r.den : ℝ) * ((r : ℝ) * (Nat.nthPrimeOne n : ℝ))) = 1 := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hterm : ∀ n : ℕ,
          CircleMethod.stdExp ((r.den : ℝ) * ((r : ℝ) * (Nat.nthPrimeOne n : ℝ))) = 1 :=
        fun n ↦ by
          have hmul : (r.den : ℝ) * (r : ℝ) = (r.num : ℝ) := by
            rw [Rat.cast_def]
            field_simp [show (r.den : ℝ) ≠ 0 by positivity]
          rw [← mul_assoc, hmul,
            show (r.num : ℝ) * (Nat.nthPrimeOne n : ℝ) =
              ((r.num * (Nat.nthPrimeOne n : ℤ) : ℤ) : ℝ) by push_cast; ring,
            CircleMethod.stdExp_intCast]
      simp_rw [hterm]
      rw [Finset.sum_const, Nat.card_Icc, show N + 1 - 1 = N by omega, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
    have h1 : Tendsto (fun N : ℕ ↦ ((N : ℂ)⁻¹) * ∑ n ∈ Icc 1 N,
        CircleMethod.stdExp ((r.den : ℝ) * ((r : ℝ) * (Nat.nthPrimeOne n : ℝ))))
        atTop (𝓝 1) :=
      (tendsto_const_nhds (x := (1 : ℂ))).congr' (EventuallyEq.symm hconst)
    exact one_ne_zero (tendsto_nhds_unique h1 hlim)
  · intro hα
    rw [isEquidistributedModOne_iff_tendsto_stdExp]
    intro h hh
    have h_irr : Irrational ((h : ℝ) * α) := by
      rintro ⟨q, hq⟩
      refine hα ⟨q / (h : ℚ), ?_⟩
      have hhR : (h : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hhR]; linarith
    have hlim := PaperLib.CircleMethod.tendsto_avg_nthPrimeOne_stdExp
      (PaperLib.CircleMethod.tendsto_log_div_mul_sum_primesLE_stdExp
        (PaperLib.CircleMethod.tendsto_sum_primesLE_log_stdExp_div
          (PaperLib.CircleMethod.tendsto_primeExpSum_div_of_irrational h_irr)))
    refine hlim.congr fun N ↦ ?_
    congr 1
    exact Finset.sum_congr rfl fun n _ ↦ by congr 1; ring

/-- Commuted multiplication form of `PaperLib.Real.isEquidistributedModOne_mul_nthPrimeOne_iff`. -/
theorem isEquidistributedModOne_nthPrimeOne_mul_iff {α : ℝ} :
    IsEquidistributedModOne (fun n : ℕ ↦ (Nat.nthPrimeOne n : ℝ) * α) ↔ Irrational α := by
  simpa only [mul_comm] using isEquidistributedModOne_mul_nthPrimeOne_iff (α := α)

/-- **Vinogradov's Prime Equidistribution Theorem ($0$-indexed)**: $(\alpha q_n)_{n \ge 0}$
($q_n = \mathrm{nth}\;\mathrm{Prime}\;n$) is equidistributed modulo $1$ if and only if $\alpha$ is
irrational. -/
theorem isEquidistributedModOne_mul_nth_prime_iff {α : ℝ} :
    IsEquidistributedModOne (fun n : ℕ ↦ α * (Nat.nth Nat.Prime n : ℝ)) ↔ Irrational α := by
  have hshift : IsEquidistributedModOne (fun n : ℕ ↦ α * (Nat.nth Nat.Prime n : ℝ)) ↔
      IsEquidistributedModOne (fun n : ℕ ↦ α * (Nat.nthPrimeOne n : ℝ)) := by
    simpa only [Nat.nthPrimeOne_succ] using
      isEquidistributedModOne_shift_iff (s := fun n : ℕ ↦ α * (Nat.nthPrimeOne n : ℝ)) 1
  exact hshift.trans isEquidistributedModOne_mul_nthPrimeOne_iff

/-- Commuted multiplication form of `PaperLib.Real.isEquidistributedModOne_mul_nth_prime_iff`. -/
theorem isEquidistributedModOne_nth_prime_mul_iff {α : ℝ} :
    IsEquidistributedModOne (fun n : ℕ ↦ (Nat.nth Nat.Prime n : ℝ) * α) ↔ Irrational α := by
  simpa only [mul_comm] using isEquidistributedModOne_mul_nth_prime_iff (α := α)

/-- **Vinogradov's Prime Equidistribution Theorem (`List.TFAE` form)**: for any real number
$\alpha$, irrationality of $\alpha$, equidistribution modulo $1$ of the $1$-indexed prime multiples
$n \mapsto \alpha p_n$, and equidistribution modulo $1$ of the $0$-indexed prime multiples
$n \mapsto \alpha q_n$ ($q_n = p_{n + 1}$) are pairwise equivalent. -/
theorem tfae_isEquidistributedModOne_mul_nthPrimeOne (α : ℝ) :
    List.TFAE
      [Irrational α,
        IsEquidistributedModOne (fun n : ℕ ↦ α * (Nat.nthPrimeOne n : ℝ)),
        IsEquidistributedModOne (fun n : ℕ ↦ α * (Nat.nth Nat.Prime n : ℝ))] := by
  tfae_have 1 ↔ 2 := isEquidistributedModOne_mul_nthPrimeOne_iff.symm
  tfae_have 1 ↔ 3 := isEquidistributedModOne_mul_nth_prime_iff.symm
  tfae_finish

/-- Concrete positive witness: $(\sqrt{2}\,p_n)_{n \ge 1}$ is equidistributed modulo $1$. -/
theorem isEquidistributedModOne_sqrt_two_mul_nthPrimeOne :
    IsEquidistributedModOne (fun n : ℕ ↦ √2 * (Nat.nthPrimeOne n : ℝ)) :=
  isEquidistributedModOne_mul_nthPrimeOne_iff.mpr irrational_sqrt_two

/-- Rational obstruction ($1$-indexed): for every $r \in \mathbb{Q}$, $(r p_n)_{n \ge 1}$ is not
equidistributed modulo $1$. -/
theorem not_isEquidistributedModOne_ratCast_mul_nthPrimeOne (r : ℚ) :
    ¬ IsEquidistributedModOne (fun n : ℕ ↦ (r : ℝ) * (Nat.nthPrimeOne n : ℝ)) := by
  rw [isEquidistributedModOne_mul_nthPrimeOne_iff]
  exact Rat.not_irrational r

/-- Rational obstruction ($0$-indexed): for every $r \in \mathbb{Q}$, $(r q_n)_{n \ge 0}$ is not
equidistributed modulo $1$. -/
theorem not_isEquidistributedModOne_ratCast_mul_nth_prime (r : ℚ) :
    ¬ IsEquidistributedModOne (fun n : ℕ ↦ (r : ℝ) * (Nat.nth Nat.Prime n : ℝ)) := by
  rw [isEquidistributedModOne_mul_nth_prime_iff]
  exact Rat.not_irrational r

/-- Rational obstruction to well-distribution ($1$-indexed): for every $r \in \mathbb{Q}$,
$(r p_n)_{n \ge 1}$ is not well-distributed modulo $1$. -/
theorem not_isWellDistributedModOne_ratCast_mul_nthPrimeOne (r : ℚ) :
    ¬ IsWellDistributedModOne (fun n : ℕ ↦ (r : ℝ) * (Nat.nthPrimeOne n : ℝ)) := fun hw ↦
  not_isEquidistributedModOne_ratCast_mul_nthPrimeOne r hw.isEquidistributedModOne

/-- Rational obstruction to well-distribution ($0$-indexed): for every $r \in \mathbb{Q}$,
$(r q_n)_{n \ge 0}$ is not well-distributed modulo $1$. -/
theorem not_isWellDistributedModOne_ratCast_mul_nth_prime (r : ℚ) :
    ¬ IsWellDistributedModOne (fun n : ℕ ↦ (r : ℝ) * (Nat.nth Nat.Prime n : ℝ)) := fun hw ↦
  not_isEquidistributedModOne_ratCast_mul_nth_prime r hw.isEquidistributedModOne

end PaperLib.Real

end
