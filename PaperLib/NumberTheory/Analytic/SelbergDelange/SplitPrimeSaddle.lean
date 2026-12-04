module

public import PaperLib.NumberTheory.Analytic.SelbergDelange.SplitPrimeCofactor
public import PaperLib.NumberTheory.Analytic.SelbergDelange.SplitPrimeMertens

import PaperLib.NumberTheory.Analytic.SelbergDelange.MajorantTransfer
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.InvLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.AbelSummation

/-!
# Split-Prime Sathe–Selberg Saddle-Point Asymptotics

This module proves the uniform Sathe–Selberg asymptotic formulas for split-prime squarefree
positive integers (`IsSplitPrimeSquarefree n`) with `ω(n) = k` distinct prime factors, entirely
under standard Lean axioms:

- For `k = 1`, Abel summation applied to `chebyshevThetaModFour` together with the Chebyshev
  upper bound and Siegel–Walfisz error estimate yields
  `N_A(x, 1) / (x / log x) = 1 / 2 + O(1 / log₂ x)`.
- For `k ≥ 2` in the range `2 ≤ k ≤ R * (½ log₂ x)`, Fourier orthogonality on the circle
  `|z| = r = (k - 1) / (½ log₂ x)` combined with `selberg_delange_of_majorant`, Stirling's
  upper bound, Cauchy Taylor remainder bounds on `splitPrimeSelbergProfileComplex`, and a
  Gaussian saddle-point estimate yields
  `N_A(x, k) / ((x / log x) * (½ log₂ x)^{k - 1} / (k - 1)!) = Re G_A(r) + O_R(1 / log₂ x)`.

## Main results

- `PaperLib.AnalyticNumberTheory.splitPrime_satheSelberg_one`: uniform asymptotic for `k = 1`.
- `PaperLib.AnalyticNumberTheory.splitPrime_satheSelberg_two_le`: uniform asymptotic for
  `2 ≤ k ≤ R * (½ log₂ x)`.

## References

- L. G. Sathe, *On a problem of Hardy on the distribution of integers having a given number of
  prime factors, I–IV*, J. Indian Math. Soc. (N.S.) 17 (1953), 63–141; 18 (1954), 27–81.
- A. Selberg, *Note on a paper by L. G. Sathe*, J. Indian Math. Soc. (N.S.) 18 (1954), 83–87.
- G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed., Grad. Stud.
  Math. 163, Amer. Math. Soc., 2015, Ch. II.6, Theorem 6.5, ISBN 978-0-8218-9854-3.
-/

public section

open AnalyticNumberTheory Complex Filter Finset MeasureTheory Metric Set
open scoped ArithmeticFunction Real Topology

namespace PaperLib.AnalyticNumberTheory

/-- Local classical decidability instance for `IsSplitPrimeSquarefree` in `SplitPrimeSaddle`. -/
noncomputable local instance instSplitPrimeSaddleDecidableIsSplitPrimeSquarefree :
    DecidablePred IsSplitPrimeSquarefree :=
  Classical.decPred _

/-! ### Part 1: Case `k = 1` via Chebyshev `θ(x; 4, 1)` and Abel Summation -/

private lemma splitPrimeOmegaOne_filter_eq (x : ℝ) :
    (Finset.Icc 1 ⌊x⌋₊).filter
        (fun n ↦ IsSplitPrimeSquarefree n ∧ ArithmeticFunction.cardDistinctFactors n = 1) =
      (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % 4 = 1) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hn1, hnx⟩, hsp, hω⟩
    rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors] at hω
    rcases Finset.card_eq_one.mp hω with ⟨p, hp_set⟩
    have hp_mem : p ∈ n.primeFactors := by rw [hp_set]; exact Finset.mem_singleton_self p
    have hn_eq : n = p := by
      rw [← Nat.prod_primeFactors_of_squarefree hsp.squarefree, hp_set, Finset.prod_singleton]
    subst hn_eq
    have hp_pr : n.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp4 : n % 4 = 1 := hsp.mod_four hp_pr (Nat.dvd_of_mem_primeFactors hp_mem)
    exact ⟨⟨hn1, hnx⟩, hp_pr, hp4⟩
  · rintro ⟨⟨hp1, hpx⟩, hp_pr, hp4⟩
    refine ⟨⟨hp1, hpx⟩, (isSplitPrimeSquarefree_iff n).mpr
      ⟨hp_pr.pos, hp_pr.squarefree, fun q hq hqn ↦ ?_⟩, ?_⟩
    · rcases (Nat.dvd_prime hp_pr).mp hqn with rfl | rfl
      · exact absurd rfl hq.ne_one
      · exact hp4
    · rw [ArithmeticFunction.cardDistinctFactors_apply_prime hp_pr]

private lemma log_sq_le_sixteen_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ^ 2 ≤ 16 * Real.sqrt x := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have h4 : Real.log x = 4 * Real.log (x ^ (1 / 4 : ℝ)) := by
    rw [Real.log_rpow hx0]; ring
  have hpow_pos : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hlog_le : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) :=
    (Real.log_le_sub_one_of_pos hpow_pos).trans (by linarith)
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hsq : Real.log x ^ 2 ≤ (4 * x ^ (1 / 4 : ℝ)) ^ 2 := by
    rw [h4]; exact pow_le_pow_left₀ (by rw [← h4]; exact hlog_nn) (by linarith) 2
  have hpow2 : (x ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, Real.sqrt_eq_rpow]
    norm_num
  calc Real.log x ^ 2 ≤ 16 * (x ^ (1 / 4 : ℝ)) ^ 2 := by nlinarith [hsq]
    _ = 16 * Real.sqrt x := by rw [hpow2]

private lemma sum_Icc_filter_modFour_eq_local (w : ℕ → ℝ) (x : ℝ) :
    (∑ k ∈ Finset.Icc 0 ⌊x⌋₊, if k.Prime ∧ k % 4 = 1 then w k else 0) =
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % 4 = 1), w p := by
  have hIcc : Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
    ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hIcc, Finset.sum_insert (by simp), ite_eq_right (by simp [Nat.not_prime_zero]), zero_add,
    Finset.sum_filter]

private lemma abel_primeCountModFour {x : ℝ} (hx : 3 ≤ x) :
    (((Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % 4 = 1)).card : ℝ) =
      chebyshevThetaModFour x / Real.log x +
        ∫ t in Set.Ioc 3 x, chebyshevThetaModFour t / (t * Real.log t ^ 2) := by
  let c : ℕ → ℝ := fun k ↦ if k.Prime ∧ k % 4 = 1 then Real.log (k : ℝ) else 0
  let f : ℝ → ℝ := fun t ↦ (Real.log t)⁻¹
  have hf_deriv : ∀ t ∈ Set.Icc (3 : ℝ) x,
      HasDerivAt f (-t⁻¹ / Real.log t ^ 2) t := fun t ht ↦
    Real.hasDerivAt_inv_log (by linarith [ht.1]) (by linarith [ht.1]) (by linarith [ht.1])
  have hg_cont : ContinuousOn (fun t : ℝ ↦ -t⁻¹ / Real.log t ^ 2) (Set.Icc (3 : ℝ) x) := by
    refine (ContinuousOn.neg (continuousOn_inv₀.mono fun _ ht ↦
      (by linarith [ht.1] : _ ≠ (0 : ℝ)))).div ?_ fun _ ht ↦
      pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'
    exact (Real.continuousOn_log.mono fun _ ht ↦
      (by linarith [ht.1] : _ ≠ (0 : ℝ))).pow 2
  have hf_int : IntegrableOn (deriv f) (Set.Icc (3 : ℝ) x) :=
    hg_cont.integrableOn_Icc.congr_fun (fun t ht ↦ (hf_deriv t ht).deriv.symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul c (by norm_num : (0 : ℝ) ≤ 3) hx
    (fun t ht ↦ (hf_deriv t ht).differentiableAt) hf_int
  have h3_zero : ∀ k ∈ Finset.Icc 0 ⌊(3 : ℝ)⌋₊, c k = 0 := by
    intro k hk
    rw [Nat.floor_ofNat, Finset.mem_Icc] at hk
    refine ite_eq_right fun ⟨hp, hp4⟩ ↦ ?_
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
      revert hp hp4 <;> decide
  have hsum_3_c : ∑ k ∈ Finset.Icc 0 ⌊(3 : ℝ)⌋₊, c k = 0 :=
    Finset.sum_eq_zero h3_zero
  have hsum_3_fc : ∑ k ∈ Finset.Icc 0 ⌊(3 : ℝ)⌋₊, f (k : ℝ) * c k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by simp [h3_zero k hk]
  have hS_eq : ∀ t : ℝ, (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) = chebyshevThetaModFour t := fun t ↦ by
    rw [chebyshevThetaModFour_def, ← sum_Icc_filter_modFour_eq_local]
  have hsdiff : Finset.Icc 0 ⌊x⌋₊ \ Finset.Icc 0 ⌊(3 : ℝ)⌋₊ = Finset.Ioc ⌊(3 : ℝ)⌋₊ ⌊x⌋₊ := by
    ext k; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hlhs : ∑ k ∈ Finset.Ioc ⌊(3 : ℝ)⌋₊ ⌊x⌋₊, f (k : ℝ) * c k =
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % 4 = 1)).card : ℝ) := by
    rw [← hsdiff, ← add_zero (∑ k ∈ Finset.Icc 0 ⌊x⌋₊ \ Finset.Icc 0 ⌊(3 : ℝ)⌋₊, f (k : ℝ) * c k),
      ← hsum_3_fc, Finset.sum_sdiff (Finset.Icc_subset_Icc_right (Nat.floor_mono hx))]
    have hcard : (((Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % 4 = 1)).card : ℝ) =
        ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % 4 = 1), (1 : ℝ) := by
      simp
    rw [hcard, ← sum_Icc_filter_modFour_eq_local (fun _ ↦ (1 : ℝ)) x]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [c, f]
    split_ifs with hk
    · have hk5 : 2 ≤ k := hk.1.two_le
      have hlog0 : Real.log (k : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < k))).ne'
      field_simp [hlog0]
    · simp
  have hint_eq : ∫ t in Set.Ioc (3 : ℝ) x, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      -∫ t in Set.Ioc (3 : ℝ) x, chebyshevThetaModFour t / (t * Real.log t ^ 2) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [(hf_deriv t (Set.Ioc_subset_Icc_self ht)).deriv, hS_eq t]
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp [ht0]
  rw [hlhs, hS_eq x, hsum_3_c, mul_zero, sub_zero, hint_eq, sub_neg_eq_add] at habel
  simpa [f, inv_mul_eq_div] using habel

/-- Uniform asymptotic for the count of split-prime squarefree numbers `1 ≤ n ≤ x` with `ω(n) = 1`
(i.e. primes `p ≤ x` with `p ≡ 1 (mod 4)`):
`N_A(x, 1) / (x / log x) = 1 / 2 + O(1 / log₂ x)`. -/
theorem splitPrime_satheSelberg_one :
    ∃ C > 0, ∃ x₀ ≥ Real.exp (Real.exp 1) + 1,
      ∀ x : ℝ, x₀ ≤ x →
        |(((Finset.Icc 1 ⌊x⌋₊).filter
            fun n ↦ IsSplitPrimeSquarefree n ∧
              ArithmeticFunction.cardDistinctFactors n = 1).card : ℝ) /
            (x / Real.log x) - (1 / 2 : ℝ)| ≤
          C / Real.log (Real.log x) := by
  obtain ⟨Cθ, hCθ_pos, hθ_ub⟩ := exists_chebyshevThetaModFour_le
  obtain ⟨Csw, hCsw_pos, hθ_sw⟩ := exists_abs_chebyshevThetaModFour_sub_half_le
  let C : ℝ := Csw + 16 * Cθ / Real.log 3 ^ 2 + 4 * Cθ
  let x₀ : ℝ := Real.exp (Real.exp 2) + 1
  have hx₀_ge : Real.exp (Real.exp 1) + 1 ≤ x₀ := by
    have h1 : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
    linarith [Real.exp_le_exp.mpr h1]
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨C, by positivity, x₀, hx₀_ge, fun x hx ↦ ?_⟩
  have hx_gt : Real.exp (Real.exp 2) < x := by linarith
  have hx_pos : 0 < x := lt_trans (Real.exp_pos _) hx_gt
  have hL_gt : Real.exp 2 < Real.log x := (Real.lt_log_iff_exp_lt hx_pos).mpr hx_gt
  have hexp1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hL_ge7 : 7 < Real.log x := by
    have h2 : (7 : ℝ) < Real.exp 2 := by
      calc (7 : ℝ) < (2.7 : ℝ) ^ 2 := by norm_num
        _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) hexp1 2
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hL_pos : 0 < Real.log x := by linarith
  have hL1 : 1 < Real.log x := by linarith
  have hL₂_gt : 2 < Real.log (Real.log x) := (Real.lt_log_iff_exp_lt hL_pos).mpr hL_gt
  have hL₂_pos : 0 < Real.log (Real.log x) := by linarith
  have hL₂_le_L : Real.log (Real.log x) ≤ Real.log x :=
    (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith)
  have hinvL_le : (Real.log x)⁻¹ ≤ (Real.log (Real.log x))⁻¹ :=
    inv_anti₀ hL₂_pos hL₂_le_L
  have hx_ge9 : 9 ≤ x := by
    have hexp3 : (9 : ℝ) < Real.exp 3 := by
      calc (9 : ℝ) < (2.7 : ℝ) ^ 3 := by norm_num
        _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) hexp1 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    have hexp3_lt : Real.exp 3 < x :=
      (Real.exp_lt_exp.mpr (by linarith)).trans_eq (Real.exp_log hx_pos)
    linarith
  have hs_ge3 : 3 ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx_pos.le]; linarith
  have hs_le_x : Real.sqrt x ≤ x := by
    rw [Real.sqrt_le_iff]; exact ⟨hx_pos.le, by nlinarith⟩
  have hx3 : 3 ≤ x := by linarith
  have habel := abel_primeCountModFour hx3
  rw [splitPrimeOmegaOne_filter_eq]
  have hθ_int_eq :
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p % 4 = 1)).card : ℝ) / (x / Real.log x) -
          (1 / 2 : ℝ) =
        (chebyshevThetaModFour x - x / 2) / x +
          (Real.log x / x) * ∫ t in Set.Ioc 3 x,
            chebyshevThetaModFour t / (t * Real.log t ^ 2) := by
    rw [habel]
    have hx_ne : x ≠ 0 := hx_pos.ne'
    have hL_ne : Real.log x ≠ 0 := hL_pos.ne'
    field_simp [hx_ne, hL_ne]
    ring
  rw [hθ_int_eq]
  have hterm1 : |(chebyshevThetaModFour x - x / 2) / x| ≤ Csw / Real.log (Real.log x) := by
    rw [abs_div, abs_of_pos hx_pos]
    calc |chebyshevThetaModFour x - x / 2| / x
        ≤ (Csw * x / Real.log x ^ 3) / x :=
          div_le_div_of_nonneg_right (hθ_sw x hx3) hx_pos.le
      _ = Csw / Real.log x ^ 3 := by field_simp [hx_pos.ne']
      _ ≤ Csw / Real.log x := by
          gcongr
          calc Real.log x = Real.log x * 1 := (mul_one _).symm
            _ ≤ Real.log x * Real.log x ^ 2 := by gcongr; nlinarith [hL1]
            _ = Real.log x ^ 3 := by ring
      _ ≤ Csw / Real.log (Real.log x) := by
          simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinvL_le hCsw_pos.le
  let g : ℝ → ℝ := fun t ↦ chebyshevThetaModFour t / (t * Real.log t ^ 2)
  have hg_meas : AEStronglyMeasurable g :=
    (chebyshevThetaModFour_mono.measurable.div
      (measurable_id.mul (Real.measurable_log.pow_const 2))).aestronglyMeasurable
  have hg_bound_on : ∀ {a b : ℝ}, 3 ≤ a → a ≤ b →
      ∀ t ∈ Set.Ioc a b, ‖g t‖ ≤ Cθ / Real.log a ^ 2 := by
    intro a b ha _ t ht
    have ht_ge_a : a ≤ t := ht.1.le
    have ht_ge3 : 3 ≤ t := ha.trans ht_ge_a
    have ht_pos : 0 < t := by linarith
    have hloga_pos : 0 < Real.log a := Real.log_pos (by linarith)
    have hlogt_ge : Real.log a ≤ Real.log t := Real.log_le_log (by linarith) ht_ge_a
    have hg_nn : 0 ≤ g t :=
      div_nonneg (chebyshevThetaModFour_nonneg t) (mul_nonneg ht_pos.le (sq_nonneg _))
    rw [Real.norm_of_nonneg hg_nn]
    calc chebyshevThetaModFour t / (t * Real.log t ^ 2)
        ≤ (Cθ * t) / (t * Real.log t ^ 2) :=
          div_le_div_of_nonneg_right (hθ_ub t (by linarith)) (mul_nonneg ht_pos.le (sq_nonneg _))
      _ = Cθ / Real.log t ^ 2 := by field_simp [ht_pos.ne']
      _ ≤ Cθ / Real.log a ^ 2 := by gcongr
  have hg_int_on : ∀ {a b : ℝ}, 3 ≤ a → a ≤ b → IntegrableOn g (Set.Ioc a b) := by
    intro a b ha hab
    have hconst : IntegrableOn (fun _ : ℝ ↦ Cθ / Real.log a ^ 2) (Set.Ioc a b) :=
      integrableOn_const (by simp)
    exact hconst.mono' hg_meas.restrict
      ((ae_restrict_mem measurableSet_Ioc).mono (hg_bound_on ha hab))
  have hg_int_lo := hg_int_on le_rfl hs_ge3
  have hg_int_hi := hg_int_on hs_ge3 hs_le_x
  have hg_union : ∫ t in Set.Ioc 3 x, g t =
      (∫ t in Set.Ioc 3 (Real.sqrt x), g t) + ∫ t in Set.Ioc (Real.sqrt x) x, g t := by
    have hdisj : Disjoint (Set.Ioc (3 : ℝ) (Real.sqrt x)) (Set.Ioc (Real.sqrt x) x) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ absurd (h1.2.trans_lt h2.1) (lt_irrefl _)
    rw [← Set.Ioc_union_Ioc_eq_Ioc hs_ge3 hs_le_x,
      setIntegral_union hdisj measurableSet_Ioc hg_int_lo hg_int_hi]
  have hI_lo : ∫ t in Set.Ioc 3 (Real.sqrt x), g t ≤ (Cθ / Real.log 3 ^ 2) * Real.sqrt x := by
    have h1 : ∫ t in Set.Ioc 3 (Real.sqrt x), g t ≤
        ∫ _t in Set.Ioc 3 (Real.sqrt x), (Cθ / Real.log 3 ^ 2) :=
      setIntegral_mono_on (hg_int_lo) (integrableOn_const (by simp))
        measurableSet_Ioc fun t ht ↦ by
          have := hg_bound_on le_rfl hs_ge3 t ht
          rwa [Real.norm_of_nonneg (div_nonneg (chebyshevThetaModFour_nonneg t)
            (mul_nonneg (by linarith [ht.1]) (sq_nonneg _)))] at this
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hs_ge3] at h1
    refine h1.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hlog_s : Real.log (Real.sqrt x) = (1 / 2 : ℝ) * Real.log x := by
    rw [Real.log_sqrt hx_pos.le]; ring
  have hI_hi : ∫ t in Set.Ioc (Real.sqrt x) x, g t ≤ (4 * Cθ / Real.log x ^ 2) * x := by
    have h1 : ∫ t in Set.Ioc (Real.sqrt x) x, g t ≤
        ∫ _t in Set.Ioc (Real.sqrt x) x, (Cθ / Real.log (Real.sqrt x) ^ 2) :=
      setIntegral_mono_on hg_int_hi (integrableOn_const (by simp))
        measurableSet_Ioc fun t ht ↦ by
          have := hg_bound_on hs_ge3 hs_le_x t ht
          rwa [Real.norm_of_nonneg (div_nonneg (chebyshevThetaModFour_nonneg t)
            (mul_nonneg (by linarith [ht.1]) (sq_nonneg _)))] at this
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hs_le_x, hlog_s] at h1
    have hrew : Cθ / ((1 / 2 : ℝ) * Real.log x) ^ 2 = 4 * Cθ / Real.log x ^ 2 := by ring
    rw [hrew] at h1
    refine h1.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg x]) (by positivity)
  have hI_nn : 0 ≤ ∫ t in Set.Ioc 3 x, g t :=
    setIntegral_nonneg measurableSet_Ioc fun t ht ↦
      div_nonneg (chebyshevThetaModFour_nonneg t) (mul_nonneg (by linarith [ht.1]) (sq_nonneg _))
  have hterm2 : |(Real.log x / x) * ∫ t in Set.Ioc 3 x, g t| ≤
      (16 * Cθ / Real.log 3 ^ 2 + 4 * Cθ) / Real.log (Real.log x) := by
    rw [abs_of_nonneg (mul_nonneg (div_nonneg hL_pos.le hx_pos.le) hI_nn), hg_union, mul_add]
    have hp1 : (Real.log x / x) * ∫ t in Set.Ioc 3 (Real.sqrt x), g t ≤
        (16 * Cθ / Real.log 3 ^ 2) / Real.log (Real.log x) := by
      have hlog_sq := log_sq_le_sixteen_sqrt (by linarith : 1 ≤ x)
      have hratio : (Real.log x / x) * Real.sqrt x ≤ 16 / Real.log x := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hx_pos hL_pos]
        calc Real.log x * Real.sqrt x * Real.log x = Real.log x ^ 2 * Real.sqrt x := by ring
          _ ≤ (16 * Real.sqrt x) * Real.sqrt x := by gcongr
          _ = 16 * (Real.sqrt x * Real.sqrt x) := by ring
          _ = 16 * x := by rw [Real.mul_self_sqrt hx_pos.le]
      calc (Real.log x / x) * ∫ t in Set.Ioc 3 (Real.sqrt x), g t
          ≤ (Real.log x / x) * ((Cθ / Real.log 3 ^ 2) * Real.sqrt x) :=
            mul_le_mul_of_nonneg_left hI_lo (div_nonneg hL_pos.le hx_pos.le)
        _ = (Cθ / Real.log 3 ^ 2) * ((Real.log x / x) * Real.sqrt x) := by ring
        _ ≤ (Cθ / Real.log 3 ^ 2) * (16 / Real.log x) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = (16 * Cθ / Real.log 3 ^ 2) * (Real.log x)⁻¹ := by ring
        _ ≤ (16 * Cθ / Real.log 3 ^ 2) * (Real.log (Real.log x))⁻¹ := by gcongr
        _ = (16 * Cθ / Real.log 3 ^ 2) / Real.log (Real.log x) := by ring
    have hp2 : (Real.log x / x) * ∫ t in Set.Ioc (Real.sqrt x) x, g t ≤
        (4 * Cθ) / Real.log (Real.log x) := by
      calc (Real.log x / x) * ∫ t in Set.Ioc (Real.sqrt x) x, g t
          ≤ (Real.log x / x) * ((4 * Cθ / Real.log x ^ 2) * x) :=
            mul_le_mul_of_nonneg_left hI_hi (div_nonneg hL_pos.le hx_pos.le)
        _ = (4 * Cθ) * (Real.log x)⁻¹ := by field_simp [hx_pos.ne', hL_pos.ne']
        _ ≤ (4 * Cθ) * (Real.log (Real.log x))⁻¹ := by gcongr
        _ = (4 * Cθ) / Real.log (Real.log x) := by ring
    exact (add_le_add hp1 hp2).trans_eq (add_div _ _ _).symm
  exact ((abs_add_le _ _).trans (add_le_add hterm1 hterm2)).trans_eq (by dsimp only [C]; ring)

/-! ### Part 2: Stirling Upper Bound, Cauchy Taylor Estimate, and Saddle Integrals -/

private lemma factorial_le_stirling_upper {m : ℕ} (hm : 1 ≤ m) :
    (m.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m := by
  have hant : Stirling.stirlingSeq m ≤ Stirling.stirlingSeq 1 := by
    have h := Stirling.stirlingSeq'_antitone (Nat.zero_le (m - 1))
    simpa [Nat.sub_add_cancel hm] using h
  rw [Stirling.stirlingSeq_one] at hant
  have hlog_eq := Stirling.log_stirlingSeq_formula m
  have hseq_pos : 0 < Stirling.stirlingSeq m := by
    simpa [Nat.sub_add_cancel hm] using Stirling.stirlingSeq'_pos (m - 1)
  have h2m_pos : 0 < Real.sqrt (2 * (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hbase_pos : 0 < ((m : ℝ) / Real.exp 1) ^ m := by positivity
  have hseq_eq : Stirling.stirlingSeq m =
      (m.factorial : ℝ) / (Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) := by
    rw [← Real.exp_log hseq_pos, hlog_eq, Real.exp_sub, Real.exp_sub,
      Real.exp_log (by exact_mod_cast Nat.factorial_pos m),
      show (1 / 2 : ℝ) * Real.log (2 * (m : ℝ)) = Real.log (Real.sqrt (2 * (m : ℝ))) by
        rw [Real.sqrt_eq_rpow, Real.log_rpow (by positivity), mul_comm],
      Real.exp_log h2m_pos,
      show (m : ℝ) * Real.log ((m : ℝ) / Real.exp 1) =
        Real.log (((m : ℝ) / Real.exp 1) ^ m) by rw [← Real.log_pow],
      Real.exp_log hbase_pos, div_div]
  rw [hseq_eq, div_le_iff₀ (mul_pos h2m_pos hbase_pos)] at hant
  have hsqrt2 : Real.sqrt (2 * (m : ℝ)) / Real.sqrt 2 = Real.sqrt (m : ℝ) := by
    rw [Real.sqrt_mul zero_le_two, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr zero_lt_two).ne']
  calc (m.factorial : ℝ) ≤ Real.exp 1 / Real.sqrt 2 * (Real.sqrt (2 * (m : ℝ)) *
        ((m : ℝ) / Real.exp 1) ^ m) := hant
    _ = Real.exp 1 * (Real.sqrt (2 * (m : ℝ)) / Real.sqrt 2) * ((m : ℝ) / Real.exp 1) ^ m := by
        ring
    _ = Real.exp 1 * Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m := by rw [hsqrt2]

private lemma norm_sub_taylor_two_le {f : ℂ → ℂ} {c : ℂ} {R₀ B : ℝ} (hR₀ : 0 < R₀) (hB0 : 0 ≤ B)
    (hf : DifferentiableOn ℂ f (Metric.closedBall c R₀))
    (hB : ∀ z ∈ Metric.closedBall c R₀, ‖f z‖ ≤ B)
    {z : ℂ} (hz : z ∈ Metric.closedBall c (R₀ / 2)) :
    ‖f z - f c - deriv f c * (z - c)‖ ≤ (2 * B / R₀ ^ 2) * ‖z - c‖ ^ 2 := by
  have hz_norm : ‖z - c‖ ≤ R₀ / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  let g : ℕ → ℂ := fun n ↦ (iteratedDeriv n f c / (n.factorial : ℂ)) * (z - c) ^ n
  have hsum : HasSum g (f z) :=
    (Complex.hasSum_taylorSeries_on_ball (hf.mono Metric.ball_subset_closedBall)
      (by rw [Metric.mem_ball, dist_eq_norm]; linarith)).congr_fun fun n ↦ by
        simp only [g, smul_eq_mul, div_eq_mul_inv]; ring
  have htail := (hasSum_nat_add_iff' 2).mpr hsum
  have h01 : ∑ k ∈ Finset.range 2, g k = f c + deriv f c * (z - c) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [g, iteratedDeriv_zero, iteratedDeriv_one]
  rw [h01, show f z - (f c + deriv f c * (z - c)) = f z - f c - deriv f c * (z - c) by ring]
    at htail
  have hgeom := (hasSum_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).mul_left
    ((B / R₀ ^ 2) * ‖z - c‖ ^ 2)
  have hterm : ∀ n : ℕ, ‖g (n + 2)‖ ≤ ((B / R₀ ^ 2) * ‖z - c‖ ^ 2) * (1 / 2 : ℝ) ^ n := fun n ↦ by
    have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (n + 2) hR₀
      (hf.mono Metric.closure_ball_subset_closedBall).diffContOnCl
      fun w hw ↦ hB w (Metric.sphere_subset_closedBall hw)
    have hcoeff : ‖iteratedDeriv (n + 2) f c / ((n + 2).factorial : ℂ)‖ ≤ B / R₀ ^ (n + 2) := by
      rw [norm_div, Complex.norm_natCast,
        div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (n + 2)))]
      exact h1.trans_eq (by ring)
    have hdiv : ‖z - c‖ / R₀ ≤ 1 / 2 := by rw [div_le_iff₀ hR₀]; linarith
    calc ‖g (n + 2)‖ = ‖iteratedDeriv (n + 2) f c / ((n + 2).factorial : ℂ)‖ * ‖z - c‖ ^ (n + 2) :=
          by simp [g]
      _ ≤ (B / R₀ ^ (n + 2)) * ‖z - c‖ ^ (n + 2) := by gcongr
      _ = ((B / R₀ ^ 2) * ‖z - c‖ ^ 2) * (‖z - c‖ / R₀) ^ n := by
          rw [pow_add, pow_add, div_pow]; field_simp [hR₀.ne']
      _ ≤ ((B / R₀ ^ 2) * ‖z - c‖ ^ 2) * (1 / 2 : ℝ) ^ n := by gcongr
  rw [← htail.tsum_eq]
  exact (tsum_of_norm_bounded hgeom hterm).trans_eq (by norm_num; ring)

private lemma exists_taylor_two_splitPrimeSelbergProfileComplex {R : ℝ} (hR : 0 < R) :
    ∃ C > 0, ∀ (r : ℝ), 0 ≤ r → r ≤ R → ∀ θ : ℝ,
      ‖splitPrimeSelbergProfileComplex ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
          splitPrimeSelbergProfileComplex (r : ℂ) -
          deriv splitPrimeSelbergProfileComplex (r : ℂ) *
            ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - (r : ℂ))‖ ≤
        C * ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - (r : ℂ)‖ ^ 2 := by
  obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (0 : ℂ) (5 * R + 2)).exists_bound_of_continuousOn
    differentiable_splitPrimeSelbergProfileComplex.continuous.continuousOn
  let B : ℝ := max B₀ 1
  let R₀ : ℝ := 4 * R + 2
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hR₀_pos : 0 < R₀ := by positivity
  refine ⟨2 * B / R₀ ^ 2, by positivity, fun r hr0 hrR θ ↦ ?_⟩
  let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hz_norm : ‖z‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  have hz_mem : z ∈ Metric.closedBall (r : ℂ) (R₀ / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖z - (r : ℂ)‖ ≤ ‖z‖ + ‖(r : ℂ)‖ := norm_sub_le z (r : ℂ)
      _ = 2 * r := by rw [hz_norm, Complex.norm_real, Real.norm_of_nonneg hr0]; ring
      _ ≤ 2 * R := by linarith
      _ ≤ R₀ / 2 := by dsimp only [R₀]; linarith
  have hball_sub : Metric.closedBall (r : ℂ) R₀ ⊆ Metric.closedBall (0 : ℂ) (5 * R + 2) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖w‖ = ‖(w - (r : ℂ)) + (r : ℂ)‖ := by ring_nf
      _ ≤ ‖w - (r : ℂ)‖ + ‖(r : ℂ)‖ := norm_add_le _ _
      _ ≤ R₀ + r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0]; exact add_le_add hw le_rfl
      _ ≤ 5 * R + 2 := by dsimp only [R₀]; linarith
  exact norm_sub_taylor_two_le hR₀_pos hB_pos.le
    differentiable_splitPrimeSelbergProfileComplex.differentiableOn
    (fun w hw ↦ (hB₀ w (hball_sub hw)).trans (le_max_left _ _)) hz_mem

private lemma integral_exp_int_mul_I (n : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) =
      if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      sub_neg_eq_add, ↓reduceIte, Complex.real_smul]
    push_cast; ring
  · simp only [hn, ↓reduceIte]
    let c : ℂ := (n : ℂ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hn) Complex.I_ne_zero
    have hfn : (fun θ : ℝ ↦ Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)) =
        fun θ : ℝ ↦ Complex.exp (c * (θ : ℂ)) :=
      funext fun θ ↦ by dsimp only [c]; ring_nf
    rw [hfn, integral_exp_mul_complex hc]
    have hper : Complex.exp (c * (Real.pi : ℂ)) = Complex.exp (c * ((-Real.pi : ℝ) : ℂ)) := by
      have harg : c * (Real.pi : ℂ) =
        c * ((-Real.pi : ℝ) : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [c, Complex.ofReal_neg]; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self, zero_div]

private lemma integral_exp_saddle_coeff (m j : ℕ) :
    (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) -
            (j : ℂ) * (θ : ℂ) * Complex.I) =
      (m : ℂ) ^ j / (j.factorial : ℂ) := by
  let F : ℕ → ℝ → ℂ := fun n θ ↦
    ((m : ℂ) ^ n / (n.factorial : ℂ)) *
      Complex.exp (((n : ℤ) - (j : ℤ) : ℤ) * (θ : ℂ) * Complex.I)
  have hsum_F : ∀ θ : ℝ,
      HasSum (fun n : ℕ ↦ F n θ)
        (Complex.exp ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) -
          (j : ℂ) * (θ : ℂ) * Complex.I)) := fun θ ↦ by
    have hexp := (NormedSpace.expSeries_div_hasSum_exp
      ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).mul_right
      (Complex.exp (-(j : ℂ) * (θ : ℂ) * Complex.I))
    rw [← Complex.exp_eq_exp_ℂ, ← Complex.exp_add,
      show (m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + -(j : ℂ) * (θ : ℂ) * Complex.I =
        (m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - (j : ℂ) * (θ : ℂ) * Complex.I by ring] at hexp
    refine hexp.congr_fun fun n ↦ ?_
    dsimp only [F]
    rw [mul_pow, ← Complex.exp_nat_mul]
    calc ((m : ℂ) ^ n / (n.factorial : ℂ)) *
          Complex.exp (((n : ℤ) - (j : ℤ) : ℤ) * (θ : ℂ) * Complex.I)
        = ((m : ℂ) ^ n / (n.factorial : ℂ)) *
            (Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I)) *
              Complex.exp (-(j : ℂ) * (θ : ℂ) * Complex.I)) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
      _ = (m : ℂ) ^ n * Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I)) / (n.factorial : ℂ) *
            Complex.exp (-(j : ℂ) * (θ : ℂ) * Complex.I) := by ring
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let μ : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := fun n ↦
    (by fun_prop : Continuous (F n)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hF_norm_int : ∀ n : ℕ,
      ∫ θ : ℝ, ‖F n θ‖ ∂μ = (2 * Real.pi) * ((m : ℝ) ^ n / (n.factorial : ℝ)) := fun n ↦ by
    have hnorm : ∀ θ : ℝ, ‖F n θ‖ = (m : ℝ) ^ n / (n.factorial : ℝ) := fun θ ↦ by
      dsimp only [F]
      have harg : (((n : ℤ) - (j : ℤ) : ℤ) * (θ : ℂ) * Complex.I) =
          (((((n : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div, norm_pow,
        Complex.norm_natCast, Complex.norm_natCast]
    simp_rw [hnorm, integral_const, smul_eq_mul,
      show μ.real Set.univ = 2 * Real.pi by
        rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]; ring]
  have hF_sum_norm : Summable fun n : ℕ ↦ ∫ θ : ℝ, ‖F n θ‖ ∂μ := by
    simp_rw [hF_norm_int]
    exact (Real.summable_pow_div_factorial (m : ℝ)).mul_left (2 * Real.pi)
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum_norm
  have h_integrand : (fun θ : ℝ ↦
      Complex.exp ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) -
        (j : ℂ) * (θ : ℂ) * Complex.I)) = fun θ : ℝ ↦ ∑' n : ℕ, F n θ :=
    funext fun θ ↦ (hsum_F θ).tsum_eq.symm
  rw [intervalIntegral.integral_of_le hpi_le, h_integrand, ← hswap]
  have hterm_int : ∀ n : ℕ, ∫ θ : ℝ, F n θ ∂μ =
      if n = j then (2 * Real.pi : ℂ) * ((m : ℂ) ^ j / (j.factorial : ℂ)) else 0 := fun n ↦ by
    dsimp only [F]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hpi_le]
    have hexp_int : ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (((n : ℤ) - (j : ℤ) : ℤ) * (θ : ℂ) * Complex.I) =
        if (n : ℤ) - (j : ℤ) = 0 then (2 * Real.pi : ℂ) else 0 := by
      simpa [Int.cast_sub, Int.cast_natCast] using integral_exp_int_mul_I ((n : ℤ) - (j : ℤ))
    rw [hexp_int]
    by_cases hnj : n = j
    · subst hnj; simp [mul_comm]
    · have hne : (n : ℤ) - (j : ℤ) ≠ 0 := by omega
      simp [hnj, hne]
  simp_rw [hterm_int, tsum_ite_eq]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  field_simp [h2pi]

private lemma integral_saddle_linear_eq_zero (m : ℕ) (hm : 1 ≤ m) (r : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi,
      ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - (r : ℂ)) *
        Complex.exp ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) -
          (m : ℂ) * (θ : ℂ) * Complex.I) = 0 := by
  let f₁ : ℝ → ℂ := fun θ ↦
    (r : ℂ) * Complex.exp ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) -
      ((m - 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I)
  let f₂ : ℝ → ℂ := fun θ ↦
    (r : ℂ) * Complex.exp ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) -
      (m : ℂ) * (θ : ℂ) * Complex.I)
  have hsplit : (fun θ : ℝ ↦ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - (r : ℂ)) *
      Complex.exp ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) -
        (m : ℂ) * (θ : ℂ) * Complex.I)) = fun θ : ℝ ↦ f₁ θ - f₂ θ := by
    ext θ
    dsimp only [f₁, f₂]
    rw [sub_mul, mul_assoc, ← Complex.exp_add]
    have hexp_eq : (θ : ℂ) * Complex.I +
        ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - (m : ℂ) * (θ : ℂ) * Complex.I) =
      (m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) -
        ((m - 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I := by
      rw [Nat.cast_sub hm, Nat.cast_one]; ring
    rw [hexp_eq]
  have hf₁_int : IntervalIntegrable f₁ volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous f₁).intervalIntegrable _ _
  have hf₂_int : IntervalIntegrable f₂ volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous f₂).intervalIntegrable _ _
  rw [hsplit, intervalIntegral.integral_sub hf₁_int hf₂_int]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have heval : ∀ j : ℕ, ∫ θ in (-Real.pi)..Real.pi,
      Complex.exp ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - (j : ℂ) * (θ : ℂ) * Complex.I) =
      (2 * Real.pi : ℂ) * ((m : ℂ) ^ j / (j.factorial : ℂ)) := fun j ↦ by
    have h := integral_exp_saddle_coeff m j
    rw [inv_mul_eq_iff_eq_mul₀ h2pi] at h
    exact h
  rw [show (∫ θ in (-Real.pi)..Real.pi, f₁ θ) =
      (r : ℂ) * ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) -
          ((m - 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) from intervalIntegral.integral_const_mul _ _,
    show (∫ θ in (-Real.pi)..Real.pi, f₂ θ) =
      (r : ℂ) * ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) -
          (m : ℂ) * (θ : ℂ) * Complex.I) from intervalIntegral.integral_const_mul _ _,
    heval (m - 1), heval m]
  have hfac : m.factorial = m * (m - 1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, Nat.factorial_succ, Nat.sub_add_cancel hm]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1_fac : ((m - 1).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
  have hpow : (m : ℂ) ^ m = (m : ℂ) * (m : ℂ) ^ (m - 1) := by
    calc (m : ℂ) ^ m = (m : ℂ) ^ ((m - 1) + 1) := by conv_lhs => arg 2; rw [hm_eq]
      _ = (m : ℂ) * (m : ℂ) ^ (m - 1) := pow_succ' _ _
  rw [hfac, hpow, Nat.cast_mul]
  field_simp [hm0, hm1_fac]
  ring

private lemma one_sub_cos_eq (θ : ℝ) : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
  have h := Real.sin_sq_eq_half_sub (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h
  linarith

private lemma norm_exp_mul_I_sub_one_sq_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ θ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : (Complex.exp ((θ : ℂ) * Complex.I) - 1).re = Real.cos θ - 1 := by
    simp [Complex.exp_ofReal_mul_I_re]
  have him : (Complex.exp ((θ : ℂ) * Complex.I) - 1).im = Real.sin θ := by
    simp [Complex.exp_ofReal_mul_I_im]
  rw [hre, him]
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hid : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ =
      2 * (1 - Real.cos θ) := by
    nlinarith [hsc]
  rw [hid, one_sub_cos_eq]
  have hsin : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := Real.sin_sq_le_sq
  nlinarith

private lemma two_div_pi_sq_mul_sq_le_one_sub_cos {θ : ℝ} (hθ1 : -Real.pi ≤ θ)
    (hθ2 : θ ≤ Real.pi) : (2 / Real.pi ^ 2) * θ ^ 2 ≤ 1 - Real.cos θ := by
  rw [one_sub_cos_eq]
  have habs : |θ / 2| ≤ Real.pi / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsin := Real.mul_abs_le_abs_sin habs
  have hsq : (2 / Real.pi * |θ / 2|) ^ 2 ≤ |Real.sin (θ / 2)| ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsin 2
  rw [mul_pow, sq_abs, sq_abs] at hsq
  have hrew : (2 / Real.pi) ^ 2 * (θ / 2) ^ 2 = θ ^ 2 / Real.pi ^ 2 := by ring
  rw [hrew] at hsq
  calc (2 / Real.pi ^ 2) * θ ^ 2 = 2 * (θ ^ 2 / Real.pi ^ 2) := by ring
    _ ≤ 2 * Real.sin (θ / 2) ^ 2 := by gcongr

private lemma integral_sq_mul_exp_neg_le {b : ℝ} (hb : 0 < b) :
    ∫ θ in (-Real.pi)..Real.pi, θ ^ 2 * Real.exp (-b * θ ^ 2) ≤
      (2 / b) * Real.sqrt (Real.pi / (b / 2)) := by
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hint_lhs : IntervalIntegrable (fun θ : ℝ ↦ θ ^ 2 * Real.exp (-b * θ ^ 2)) volume
      (-Real.pi) Real.pi :=
    (by fun_prop : Continuous fun θ : ℝ ↦ θ ^ 2 * Real.exp (-b * θ ^ 2)).intervalIntegrable _ _
  have hint_rhs : IntervalIntegrable (fun θ : ℝ ↦ (2 / b) * Real.exp (-(b / 2) * θ ^ 2)) volume
      (-Real.pi) Real.pi :=
    (by fun_prop : Continuous fun θ : ℝ ↦ (2 / b) * Real.exp (-(b / 2) * θ ^ 2)).intervalIntegrable
      _ _
  have hpt : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      θ ^ 2 * Real.exp (-b * θ ^ 2) ≤ (2 / b) * Real.exp (-(b / 2) * θ ^ 2) := by
    intro θ _
    have h1 := Real.add_one_le_exp ((b / 2) * θ ^ 2)
    have h2 : (b / 2) * θ ^ 2 ≤ Real.exp ((b / 2) * θ ^ 2) := by linarith
    have h3 : (b / 2) * θ ^ 2 * Real.exp (-b * θ ^ 2) ≤
        Real.exp ((b / 2) * θ ^ 2) * Real.exp (-b * θ ^ 2) :=
      mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    rw [← Real.exp_add,
      show (b / 2) * θ ^ 2 + -b * θ ^ 2 = -(b / 2) * θ ^ 2 by ring] at h3
    calc θ ^ 2 * Real.exp (-b * θ ^ 2)
        = (2 / b) * ((b / 2) * θ ^ 2 * Real.exp (-b * θ ^ 2)) := by field_simp [hb.ne']
      _ ≤ (2 / b) * Real.exp (-(b / 2) * θ ^ 2) := by gcongr
  have hmono := intervalIntegral.integral_mono_on hpi_le hint_lhs hint_rhs hpt
  rw [intervalIntegral.integral_const_mul] at hmono
  have hg_int : Integrable (fun θ : ℝ ↦ Real.exp (-(b / 2) * θ ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  have hset : ∫ θ in (-Real.pi)..Real.pi, Real.exp (-(b / 2) * θ ^ 2) ≤
      Real.sqrt (Real.pi / (b / 2)) := by
    rw [intervalIntegral.integral_of_le hpi_le, ← integral_gaussian (b / 2)]
    exact MeasureTheory.setIntegral_le_integral hg_int
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  exact hmono.trans (mul_le_mul_of_nonneg_left hset (by positivity))

private lemma integral_saddle_quad_bound {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 0 ≤ r) :
    ∫ θ in (-Real.pi)..Real.pi,
      ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - (r : ℂ)‖ ^ 2 *
        ‖Complex.exp ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) -
          (m : ℂ) * (θ : ℂ) * Complex.I)‖ ≤
      r ^ 2 * Real.exp (m : ℝ) *
        (Real.pi ^ 3 * Real.sqrt Real.pi / ((m : ℝ) * Real.sqrt (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let b : ℝ := 2 * (m : ℝ) / Real.pi ^ 2
  have hb_pos : 0 < b := by positivity
  have hint_lhs : IntervalIntegrable (fun θ : ℝ ↦
      ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - (r : ℂ)‖ ^ 2 *
        ‖Complex.exp ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) -
          (m : ℂ) * (θ : ℂ) * Complex.I)‖) volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous fun θ : ℝ ↦
      ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - (r : ℂ)‖ ^ 2 *
        ‖Complex.exp ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) -
          (m : ℂ) * (θ : ℂ) * Complex.I)‖).intervalIntegrable _ _
  have hint_rhs : IntervalIntegrable (fun θ : ℝ ↦
      (r ^ 2 * Real.exp (m : ℝ)) * (θ ^ 2 * Real.exp (-b * θ ^ 2))) volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous fun θ : ℝ ↦
      (r ^ 2 * Real.exp (m : ℝ)) * (θ ^ 2 * Real.exp (-b * θ ^ 2))).intervalIntegrable _ _
  have hpt : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - (r : ℂ)‖ ^ 2 *
        ‖Complex.exp ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) -
          (m : ℂ) * (θ : ℂ) * Complex.I)‖ ≤
      (r ^ 2 * Real.exp (m : ℝ)) * (θ ^ 2 * Real.exp (-b * θ ^ 2)) := by
    intro θ hθ
    rw [Set.mem_Icc] at hθ
    have hfac1 : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - (r : ℂ)‖ ^ 2 ≤ r ^ 2 * θ ^ 2 := by
      have hrew : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - (r : ℂ) =
          (r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) - 1) := by ring
      rw [hrew, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hr]
      exact mul_le_mul_of_nonneg_left (norm_exp_mul_I_sub_one_sq_le θ) (sq_nonneg r)
    have hre : ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) -
        (m : ℂ) * (θ : ℂ) * Complex.I).re = (m : ℝ) * Real.cos θ := by
      simp [Complex.exp_ofReal_mul_I_re]
    have hfac2 : ‖Complex.exp ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) -
        (m : ℂ) * (θ : ℂ) * Complex.I)‖ ≤ Real.exp (m : ℝ) * Real.exp (-b * θ ^ 2) := by
      rw [Complex.norm_exp, hre,
        show (m : ℝ) * Real.cos θ = (m : ℝ) + -((m : ℝ) * (1 - Real.cos θ)) by ring, Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      have hcos := two_div_pi_sq_mul_sq_le_one_sub_cos hθ.1 hθ.2
      have hmul : b * θ ^ 2 ≤ (m : ℝ) * (1 - Real.cos θ) := by
        calc b * θ ^ 2 = (m : ℝ) * ((2 / Real.pi ^ 2) * θ ^ 2) := by dsimp only [b]; ring
          _ ≤ (m : ℝ) * (1 - Real.cos θ) := mul_le_mul_of_nonneg_left hcos hm_pos.le
      linarith
    calc ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - (r : ℂ)‖ ^ 2 *
          ‖Complex.exp ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) -
            (m : ℂ) * (θ : ℂ) * Complex.I)‖
        ≤ (r ^ 2 * θ ^ 2) * (Real.exp (m : ℝ) * Real.exp (-b * θ ^ 2)) :=
          mul_le_mul hfac1 hfac2 (norm_nonneg _) (by positivity)
      _ = (r ^ 2 * Real.exp (m : ℝ)) * (θ ^ 2 * Real.exp (-b * θ ^ 2)) := by ring
  have hmono := intervalIntegral.integral_mono_on hpi_le hint_lhs hint_rhs hpt
  rw [intervalIntegral.integral_const_mul] at hmono
  have hgauss := integral_sq_mul_exp_neg_le hb_pos
  have heval : (2 / b) * Real.sqrt (Real.pi / (b / 2)) =
      Real.pi ^ 3 * Real.sqrt Real.pi / ((m : ℝ) * Real.sqrt (m : ℝ)) := by
    have h2b : 2 / b = Real.pi ^ 2 / (m : ℝ) := by
      dsimp only [b]; field_simp [Real.pi_ne_zero, hm_pos.ne']
    have hsqrt : Real.sqrt (Real.pi / (b / 2)) =
      Real.pi * Real.sqrt Real.pi / Real.sqrt (m : ℝ) := by
      have harg : Real.pi / (b / 2) = Real.pi ^ 2 * (Real.pi / (m : ℝ)) := by
        dsimp only [b]; field_simp [Real.pi_ne_zero, hm_pos.ne']
      rw [harg, Real.sqrt_mul (sq_nonneg Real.pi), Real.sqrt_sq Real.pi_pos.le,
        Real.sqrt_div Real.pi_pos.le (m : ℝ)]
      ring
    rw [h2b, hsqrt]
    ring
  rw [heval] at hgauss
  exact hmono.trans (mul_le_mul_of_nonneg_left hgauss (by positivity))

/-! ### Part 3: Fourier Extraction and Uniform Sathe–Selberg Asymptotic for `k ≥ 2` -/

private lemma continuous_finset_sum' {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun θ ↦ ∑ i ∈ s, f i θ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self _ _)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum' {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun θ ↦ ∑ i ∈ s, f i θ) volume a b ∧
      ∫ θ in a..b, ∑ i ∈ s, f i θ = ∑ i ∈ s, ∫ θ in a..b, f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      obtain ⟨h_int, h_eq⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      have hi_int := hf i (Finset.mem_insert_self _ _)
      refine ⟨?_, ?_⟩
      · simpa only [Finset.sum_insert hi] using hi_int.add h_int
      · simp only [Finset.sum_insert hi]
        rw [intervalIntegral.integral_add hi_int h_int, h_eq]

private lemma sum_splitPrimeOmegaSeq_eq_poly (x : ℝ) (M : ℕ) (hM : ⌊x⌋₊ ≤ M) (z : ℂ) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, splitPrimeOmegaSeq z n) =
      ∑ j ∈ Finset.Icc 0 M,
        (((Finset.Icc 1 ⌊x⌋₊).filter
            fun n ↦ IsSplitPrimeSquarefree n ∧
              ArithmeticFunction.cardDistinctFactors n = j).card : ℂ) *
          z ^ j := by
  have hfilt : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, splitPrimeOmegaSeq z n) =
      ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter IsSplitPrimeSquarefree,
        z ^ ArithmeticFunction.cardDistinctFactors n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hn : IsSplitPrimeSquarefree n
    · rw [splitPrimeOmegaSeq_of_isSplitPrimeSquarefree z hn,
        ite_eq_left_iff.mpr fun h ↦ absurd hn h]
    · rw [splitPrimeOmegaSeq_of_not_isSplitPrimeSquarefree z hn,
        ite_eq_right_iff.mpr fun h ↦ absurd h hn]
  rw [hfilt]
  have hmaps : ∀ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter IsSplitPrimeSquarefree,
      ArithmeticFunction.cardDistinctFactors n ∈ Finset.Icc 0 M := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_Icc, ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
    refine ⟨Nat.zero_le _, ?_⟩
    have hsub : n.primeFactors ⊆ Finset.Icc 1 ⌊x⌋₊ := by
      intro p hp
      rw [Finset.mem_Icc]
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hp_dvd := Nat.dvd_of_mem_primeFactors hp
      exact ⟨hp_pr.pos, (Nat.le_of_dvd hn.1.1 hp_dvd).trans hn.1.2⟩
    exact (Finset.card_le_card hsub).trans (by simp [hM])
  rw [← Finset.sum_fiberwise_of_maps_to hmaps
    (fun n ↦ z ^ ArithmeticFunction.cardDistinctFactors n)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq_set : ((Finset.Icc 1 ⌊x⌋₊).filter IsSplitPrimeSquarefree).filter
      (fun n ↦ ArithmeticFunction.cardDistinctFactors n = j) =
      (Finset.Icc 1 ⌊x⌋₊).filter
        (fun n ↦ IsSplitPrimeSquarefree n ∧ ArithmeticFunction.cardDistinctFactors n = j) := by
    rw [Finset.filter_filter]
  have hcongr : ∑ n ∈ ((Finset.Icc 1 ⌊x⌋₊).filter IsSplitPrimeSquarefree).filter
      (fun n ↦ ArithmeticFunction.cardDistinctFactors n = j),
        z ^ ArithmeticFunction.cardDistinctFactors n =
      ∑ _n ∈ ((Finset.Icc 1 ⌊x⌋₊).filter IsSplitPrimeSquarefree).filter
        (fun n ↦ ArithmeticFunction.cardDistinctFactors n = j), z ^ j :=
    Finset.sum_congr rfl fun n hn ↦ by rw [(Finset.mem_filter.mp hn).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, heq_set]

private lemma count_eq_fourier_integral (x : ℝ) (k : ℕ) {r : ℝ} (hr : r ≠ 0) :
    (((Finset.Icc 1 ⌊x⌋₊).filter
        fun n ↦ IsSplitPrimeSquarefree n ∧ ArithmeticFunction.cardDistinctFactors n = k).card : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ * (r : ℂ) ^ (-(k : ℤ)) *
        ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) *
            ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
              splitPrimeOmegaSeq ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) n := by
  let M : ℕ := max ⌊x⌋₊ k
  let c : ℕ → ℂ := fun j ↦
    (((Finset.Icc 1 ⌊x⌋₊).filter
      fun n ↦ IsSplitPrimeSquarefree n ∧ ArithmeticFunction.cardDistinctFactors n = j).card : ℂ)
  have hpoly : ∀ θ : ℝ,
      Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) *
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            splitPrimeOmegaSeq ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) n) =
        ∑ j ∈ Finset.Icc 0 M,
          (c j * (r : ℂ) ^ j) *
            Complex.exp (((j : ℤ) - (k : ℤ) : ℤ) * (θ : ℂ) * Complex.I) := by
    intro θ
    rw [sum_splitPrimeOmegaSeq_eq_poly x M (le_max_left _ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [c]
    rw [mul_pow, ← Complex.exp_nat_mul]
    calc Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) *
          (c j * ((r : ℂ) ^ j * Complex.exp ((j : ℂ) * ((θ : ℂ) * Complex.I))))
        = (c j * (r : ℂ) ^ j) *
            (Complex.exp ((j : ℂ) * ((θ : ℂ) * Complex.I)) *
              Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I)) := by ring
      _ = (c j * (r : ℂ) ^ j) *
            Complex.exp (((j : ℤ) - (k : ℤ) : ℤ) * (θ : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
  simp_rw [hpoly]
  have hint_term : ∀ j ∈ Finset.Icc 0 M,
      IntervalIntegrable (fun θ : ℝ ↦
        (c j * (r : ℂ) ^ j) * Complex.exp (((j : ℤ) - (k : ℤ) : ℤ) * (θ : ℂ) * Complex.I))
        volume (-Real.pi) Real.pi := fun j _ ↦
    (by fun_prop : Continuous fun θ : ℝ ↦
      (c j * (r : ℂ) ^ j) *
        Complex.exp (((j : ℤ) - (k : ℤ) : ℤ) * (θ : ℂ) * Complex.I)).intervalIntegrable _ _
  rw [(intervalIntegral_finset_sum' _ _ hint_term).2]
  have heval_sum :
      (∑ j ∈ Finset.Icc 0 M, ∫ θ in (-Real.pi)..Real.pi,
        (c j * (r : ℂ) ^ j) * Complex.exp (((j : ℤ) - (k : ℤ) : ℤ) * (θ : ℂ) * Complex.I)) =
      c k * (r : ℂ) ^ k * (2 * Real.pi : ℂ) := by
    have hterm : ∀ j ∈ Finset.Icc 0 M,
        ∫ θ in (-Real.pi)..Real.pi,
          (c j * (r : ℂ) ^ j) * Complex.exp (((j : ℤ) - (k : ℤ) : ℤ) * (θ : ℂ) * Complex.I) =
          if j = k then c k * (r : ℂ) ^ k * (2 * Real.pi : ℂ) else 0 := fun j _ ↦ by
      rw [intervalIntegral.integral_const_mul]
      have hexp : ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (((j : ℤ) - (k : ℤ) : ℤ) * (θ : ℂ) * Complex.I) =
          if (j : ℤ) - (k : ℤ) = 0 then (2 * Real.pi : ℂ) else 0 := by
        simpa [Int.cast_sub, Int.cast_natCast] using integral_exp_int_mul_I ((j : ℤ) - (k : ℤ))
      rw [hexp]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne : (j : ℤ) - (k : ℤ) ≠ 0 := by omega
        simp [hjk, hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [Finset.mem_Icc, M]
  rw [heval_sum]
  dsimp only [c]
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [zpow_neg, zpow_natCast]
  field_simp [hrC, h2pi]

private lemma log_cpow_half_sub_one {x : ℝ} (hx : 1 < x) (z : ℂ) :
    ((Real.log x : ℂ) ^ (z / 2 - 1)) =
      (Real.log x : ℂ)⁻¹ * Complex.exp (z * (((1 / 2 : ℝ) * Real.log (Real.log x) : ℝ) : ℂ)) := by
  have hL_pos : 0 < Real.log x := Real.log_pos hx
  have hLC : (Real.log x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL_pos.ne'
  rw [show z / 2 - 1 = z / 2 + (-1 : ℂ) by ring, Complex.cpow_add _ _ hLC, Complex.cpow_neg_one,
    Complex.cpow_def_of_ne_zero hLC, ← Complex.ofReal_log hL_pos.le]
  rw [mul_comm (Real.log x : ℂ)⁻¹]
  congr 1
  congr 1
  push_cast
  ring

private lemma stirling_exp_ratio_le {m : ℕ} (hm : 1 ≤ m) :
    (m.factorial : ℝ) * Real.exp (m : ℝ) / (m : ℝ) ^ m ≤ Real.exp 1 * Real.sqrt (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hst := factorial_le_stirling_upper hm
  have hexp_m : Real.exp (m : ℝ) ≠ 0 := (Real.exp_pos _).ne'
  have hdiv_pow : ((m : ℝ) / Real.exp 1) ^ m = (m : ℝ) ^ m / Real.exp (m : ℝ) := by
    rw [div_pow, ← Real.exp_nat_mul]; ring_nf
  rw [hdiv_pow] at hst
  rw [div_le_iff₀ (pow_pos hm_pos m)]
  calc (m.factorial : ℝ) * Real.exp (m : ℝ)
      ≤ (Real.exp 1 * Real.sqrt (m : ℝ) * ((m : ℝ) ^ m / Real.exp (m : ℝ))) *
          Real.exp (m : ℝ) := mul_le_mul_of_nonneg_right hst (Real.exp_pos _).le
    _ = Real.exp 1 * Real.sqrt (m : ℝ) * (m : ℝ) ^ m := by field_simp [hexp_m]

private lemma saddle_const_term_eval {x L L₂ r D : ℝ} {k m : ℕ}
    (hm1 : 1 ≤ m) (hmk : m + 1 = k) (hr_pos : 0 < r)
    (hr_eq : r = (m : ℝ) / L₂) (hD : D = x / L * L₂ ^ m / (m.factorial : ℝ)) (G_A : ℂ → ℂ) :
    (2 * Real.pi : ℂ)⁻¹ * (r : ℂ) ^ (-(k : ℤ)) *
        ((x / L : ℂ) * (r : ℂ) *
          (G_A (r : ℂ) * ∫ θ in (-Real.pi)..Real.pi,
            Complex.exp ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) -
              (m : ℂ) * (θ : ℂ) * Complex.I))) =
      (D : ℂ) * G_A (r : ℂ) := by
  have hrC_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsad := integral_exp_saddle_coeff m m
  have hrk : (r : ℂ) ^ (-(k : ℤ)) * (r : ℂ) = ((L₂ : ℂ) / (m : ℂ)) ^ m := by
    rw [show -(k : ℤ) = -(m : ℤ) - 1 by exact_mod_cast (by omega : -(k : ℤ) = -(m : ℤ) - 1),
      sub_eq_add_neg, zpow_add₀ hrC_ne, zpow_neg_one, mul_assoc, inv_mul_cancel₀ hrC_ne,
      mul_one, zpow_neg, zpow_natCast, show (r : ℂ) = (m : ℂ) / (L₂ : ℂ) by push_cast [hr_eq]; rfl,
      ← inv_pow, inv_div]
  have hD_eq : (D : ℂ) = (x / L : ℂ) * ((L₂ : ℂ) ^ m / (m.factorial : ℂ)) := by
    rw [hD]; push_cast; ring
  rw [hD_eq]
  calc (2 * Real.pi : ℂ)⁻¹ * (r : ℂ) ^ (-(k : ℤ)) *
        ((x / L : ℂ) * (r : ℂ) * (G_A (r : ℂ) * ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) -
            (m : ℂ) * (θ : ℂ) * Complex.I)))
      = (x / L : ℂ) * ((r : ℂ) ^ (-(k : ℤ)) * (r : ℂ)) * G_A (r : ℂ) *
          ((2 * Real.pi : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
            Complex.exp ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) -
              (m : ℂ) * (θ : ℂ) * Complex.I)) := by ring
    _ = (x / L : ℂ) * ((L₂ : ℂ) ^ m / (m : ℂ) ^ m) * G_A (r : ℂ) *
          ((m : ℂ) ^ m / (m.factorial : ℂ)) := by rw [hrk, div_pow, hsad]
    _ = (x / L : ℂ) * ((L₂ : ℂ) ^ m / (m.factorial : ℂ)) * G_A (r : ℂ) := by
        have hpow0 : (m : ℂ) ^ m ≠ 0 := pow_ne_zero _ hm_ne
        field_simp [hpow0]

private lemma saddle_lseries_error_div_le {x L L₂ r D K : ℝ} {k m : ℕ}
    (hm1 : 1 ≤ m) (hmk : m + 1 = k) (hx_pos : 0 < x) (hL_pos : 0 < L)
    (hL₂_pos : 0 < L₂) (hr_pos : 0 < r) (hK : 0 ≤ K)
    (hL_eq : L = Real.log x) (hL₂_eq : L₂ = (1 / 2 : ℝ) * Real.log L)
    (hr_eq : r = (m : ℝ) / L₂) (hD_eq : D = x / L * L₂ ^ m / (m.factorial : ℝ))
    (hL₂_sq : L₂ ^ 2 ≤ L) {E_fn : ℝ → ℂ}
    (hE_bound : ∀ θ : ℝ, ‖E_fn θ‖ ≤ K * x * L ^ (r / 2 - 2)) :
    ‖((2 * Real.pi : ℂ)⁻¹ * (r : ℂ) ^ (-(k : ℤ)) *
        ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) * E_fn θ) / (D : ℂ)‖ ≤
      (2 * K * Real.exp 1) / Real.log (Real.log x) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hD_pos : 0 < D := by rw [hD_eq]; positivity
  have hrL₂ : r * L₂ = (m : ℝ) := by rw [hr_eq]; exact div_mul_cancel₀ _ hL₂_pos.ne'
  have hL₂_le_L_div : L₂ / L ≤ 1 / L₂ := by
    rw [one_div, div_le_iff₀ hL_pos]
    calc L₂ = (L₂)⁻¹ * L₂ ^ 2 := by field_simp [hL₂_pos.ne']
      _ ≤ (L₂)⁻¹ * L := by gcongr
  have hL_pow_r2 : L ^ (r / 2 - 2) = Real.exp (m : ℝ) / L ^ 2 := by
    have hr_log : (r / 2) * Real.log L = (m : ℝ) := by
      calc (r / 2) * Real.log L = r * ((1 / 2 : ℝ) * Real.log L) := by ring
        _ = r * L₂ := by rw [hL₂_eq]
        _ = (m : ℝ) := hrL₂
    rw [show r / 2 - 2 = r / 2 + (-2 : ℝ) by ring, Real.rpow_add hL_pos,
      Real.rpow_def_of_pos hL_pos, mul_comm (Real.log L), hr_log,
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL_pos.le,
      Real.rpow_natCast, div_eq_mul_inv]
  have hint_norm :
      ‖∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) * E_fn θ‖ ≤
        (2 * Real.pi) * (K * x * L ^ (r / 2 - 2)) := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := Real.pi)
      (f := fun θ : ℝ ↦ Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) * E_fn θ)
      (C := K * x * L ^ (r / 2 - 2)) fun θ _ ↦ by
        rw [norm_mul, show Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) =
            Complex.exp (((-(k : ℝ) * θ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
        exact hE_bound θ
    simpa [abs_of_nonneg (by linarith [Real.pi_pos] : 0 ≤ Real.pi - -Real.pi),
      show Real.pi - -Real.pi = 2 * Real.pi by ring, mul_comm] using hbd
  have hrz : ‖(r : ℂ) ^ (-(k : ℤ))‖ = r⁻¹ * (L₂ ^ m / (m : ℝ) ^ m) := by
    rw [zpow_neg, zpow_natCast, norm_inv, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr_pos.le, show k = m + 1 by omega, pow_succ', mul_inv,
      hr_eq, div_pow]
    field_simp [hm_pos.ne', hL₂_pos.ne']
  have hrk_D : (r⁻¹ * (L₂ ^ m / (m : ℝ) ^ m)) * (x * (Real.exp (m : ℝ) / L ^ 2)) / D =
      ((m.factorial : ℝ) * Real.exp (m : ℝ) / (m : ℝ) ^ m) * (L₂ / (m : ℝ)) / L := by
    rw [hD_eq, hr_eq]
    have hm_neR : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hL_neR : L ≠ 0 := hL_pos.ne'
    have hL₂_neR : L₂ ≠ 0 := hL₂_pos.ne'
    have hLm_neR : L₂ ^ m ≠ 0 := pow_ne_zero _ hL₂_neR
    have hx_neR : x ≠ 0 := hx_pos.ne'
    field_simp [hm_neR, hL_neR, hL₂_neR, hLm_neR, hx_neR]
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    rw [Real.le_sqrt zero_le_one (by positivity)]; exact_mod_cast hm1
  have hst := stirling_exp_ratio_le hm1
  have hL₂_log : Real.log (Real.log x) = 2 * L₂ := by rw [← hL_eq, hL₂_eq]; ring
  rw [norm_div, norm_mul, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hD_pos.le,
    show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)],
    hrz]
  calc ((2 * Real.pi)⁻¹ * (r⁻¹ * (L₂ ^ m / (m : ℝ) ^ m)) *
          ‖∫ θ in (-Real.pi)..Real.pi,
            Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) * E_fn θ‖) / D
      ≤ ((2 * Real.pi)⁻¹ * (r⁻¹ * (L₂ ^ m / (m : ℝ) ^ m)) *
          ((2 * Real.pi) * (K * x * L ^ (r / 2 - 2)))) / D := by gcongr
    _ = K * ((r⁻¹ * (L₂ ^ m / (m : ℝ) ^ m)) * (x * (Real.exp (m : ℝ) / L ^ 2)) / D) := by
        rw [hL_pow_r2]; field_simp [Real.pi_ne_zero, hD_pos.ne']
    _ = K * (((m.factorial : ℝ) * Real.exp (m : ℝ) / (m : ℝ) ^ m) * (L₂ / (m : ℝ)) / L) := by
        rw [hrk_D]
    _ ≤ K * ((Real.exp 1 * Real.sqrt (m : ℝ)) * (L₂ / (m : ℝ)) / L) := by gcongr
    _ = (K * Real.exp 1) * ((L₂ / L) / Real.sqrt (m : ℝ)) := by
        have hsq : Real.sqrt (m : ℝ) / (m : ℝ) = (Real.sqrt (m : ℝ))⁻¹ := by
          conv_lhs => rhs; rw [← Real.mul_self_sqrt hm_pos.le]
          field_simp [(Real.sqrt_pos.mpr hm_pos).ne']
        calc K * ((Real.exp 1 * Real.sqrt (m : ℝ)) * (L₂ / (m : ℝ)) / L)
            = (K * Real.exp 1) * ((L₂ / L) * (Real.sqrt (m : ℝ) / (m : ℝ))) := by ring
          _ = (K * Real.exp 1) * ((L₂ / L) / Real.sqrt (m : ℝ)) := by rw [hsq]; ring
    _ ≤ (K * Real.exp 1) * ((1 / L₂) / 1) := by gcongr
    _ = (2 * K * Real.exp 1) / Real.log (Real.log x) := by rw [hL₂_log]; ring

private lemma saddle_quad_term_div_le {x R C_T L L₂ r D : ℝ} {k m : ℕ}
    (hm1 : 1 ≤ m) (hmk : m + 1 = k) (hx_pos : 0 < x) (hL_pos : 0 < L)
    (hL₂_pos : 0 < L₂) (hr_pos : 0 < r) (hr_le : r ≤ R) (hCT_pos : 0 < C_T)
    (hL_eq : L = Real.log x) (hL₂_eq : L₂ = (1 / 2 : ℝ) * Real.log L)
    (hr_eq : r = (m : ℝ) / L₂) (hD_eq : D = x / L * L₂ ^ m / (m.factorial : ℝ))
    {quadIntegrand : ℝ → ℂ} (hquad_int : IntervalIntegrable quadIntegrand volume (-Real.pi) Real.pi)
    (hquad_pt : ∀ θ : ℝ, ‖quadIntegrand θ‖ ≤
      C_T * (‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - (r : ℂ)‖ ^ 2 *
        ‖Complex.exp ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) -
          (m : ℂ) * (θ : ℂ) * Complex.I)‖)) :
    ‖((2 * Real.pi : ℂ)⁻¹ * (r : ℂ) ^ (-(k : ℤ)) *
        ((x / L : ℂ) * (r : ℂ) * ∫ θ in (-Real.pi)..Real.pi, quadIntegrand θ)) / (D : ℂ)‖ ≤
      (C_T * Real.exp 1 * Real.pi ^ 2 * Real.sqrt Real.pi * R) / Real.log (Real.log x) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hrC_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hquad_norm :
      ‖∫ θ in (-Real.pi)..Real.pi, quadIntegrand θ‖ ≤
        C_T * (r ^ 2 * Real.exp (m : ℝ) *
          (Real.pi ^ 3 * Real.sqrt Real.pi / ((m : ℝ) * Real.sqrt (m : ℝ)))) := by
    have hnorm_le : ‖∫ θ in (-Real.pi)..Real.pi, quadIntegrand θ‖ ≤
        ∫ θ in (-Real.pi)..Real.pi, ‖quadIntegrand θ‖ :=
      intervalIntegral.norm_integral_le_integral_norm hpi_le
    have hint_rhs : IntervalIntegrable (fun θ : ℝ ↦
        C_T * (‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - (r : ℂ)‖ ^ 2 *
          ‖Complex.exp ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) -
            (m : ℂ) * (θ : ℂ) * Complex.I)‖)) volume (-Real.pi) Real.pi :=
      (by fun_prop : Continuous fun θ : ℝ ↦
        C_T * (‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - (r : ℂ)‖ ^ 2 *
          ‖Complex.exp ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) -
            (m : ℂ) * (θ : ℂ) * Complex.I)‖)).intervalIntegrable _ _
    have hmono := intervalIntegral.integral_mono_on hpi_le hquad_int.norm hint_rhs
      fun θ _ ↦ hquad_pt θ
    rw [intervalIntegral.integral_const_mul] at hmono
    exact hnorm_le.trans (hmono.trans (mul_le_mul_of_nonneg_left
      (integral_saddle_quad_bound hm1 hr_pos.le) hCT_pos.le))
  have hrk_r : (r : ℂ) ^ (-(k : ℤ)) * (r : ℂ) = (r : ℂ) ^ (-(m : ℤ)) := by
    rw [show -(k : ℤ) = -(m : ℤ) - 1 by exact_mod_cast (by omega : -(k : ℤ) = -(m : ℤ) - 1),
      sub_eq_add_neg, zpow_add₀ hrC_ne, zpow_neg_one, mul_assoc, inv_mul_cancel₀ hrC_ne, mul_one]
  have hpref :
      ‖((2 * Real.pi : ℂ)⁻¹ * (r : ℂ) ^ (-(k : ℤ)) * ((x / L : ℂ) * (r : ℂ))) / (D : ℂ)‖ =
        (2 * Real.pi)⁻¹ * ((m.factorial : ℝ) / (m : ℝ) ^ m) := by
    have heq :
        ((2 * Real.pi : ℂ)⁻¹ * (r : ℂ) ^ (-(k : ℤ)) * ((x / L : ℂ) * (r : ℂ))) / (D : ℂ) =
          ((2 * Real.pi)⁻¹ * ((m.factorial : ℝ) / (m : ℝ) ^ m) : ℝ) := by
      calc ((2 * Real.pi : ℂ)⁻¹ * (r : ℂ) ^ (-(k : ℤ)) * ((x / L : ℂ) * (r : ℂ))) / (D : ℂ)
          = (2 * Real.pi : ℂ)⁻¹ * ((r : ℂ) ^ (-(k : ℤ)) * (r : ℂ)) * (x / L : ℂ) / (D : ℂ) := by
            ring
        _ = (2 * Real.pi : ℂ)⁻¹ * (r : ℂ) ^ (-(m : ℤ)) * (x / L : ℂ) / (D : ℂ) := by rw [hrk_r]
        _ = ((2 * Real.pi)⁻¹ * ((m.factorial : ℝ) / (m : ℝ) ^ m) : ℝ) := by
            rw [zpow_neg, zpow_natCast, hD_eq, hr_eq]
            push_cast
            have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
            have hL_neC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL_pos.ne'
            have hm_neC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hL₂_neC : (L₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL₂_pos.ne'
            have hfac_neC : (m.factorial : ℂ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne'
            rw [div_pow]
            field_simp [h2pi_ne, hx_ne, hL_neC, hm_neC, hL₂_neC, hfac_neC]
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hrew_prod :
      ((2 * Real.pi : ℂ)⁻¹ * (r : ℂ) ^ (-(k : ℤ)) *
        ((x / L : ℂ) * (r : ℂ) * ∫ θ in (-Real.pi)..Real.pi, quadIntegrand θ)) / (D : ℂ) =
        (((2 * Real.pi : ℂ)⁻¹ * (r : ℂ) ^ (-(k : ℤ)) * ((x / L : ℂ) * (r : ℂ))) / (D : ℂ)) *
          ∫ θ in (-Real.pi)..Real.pi, quadIntegrand θ := by
    ring
  have hr_sq_div_m : r ^ 2 / (m : ℝ) ≤ R / L₂ := by
    calc r ^ 2 / (m : ℝ) = r * ((m : ℝ) / L₂) / (m : ℝ) := by rw [← hr_eq]; ring
      _ = r / L₂ := by field_simp [hm_pos.ne', hL₂_pos.ne']
      _ ≤ R / L₂ := div_le_div_of_nonneg_right hr_le hL₂_pos.le
  have hst := stirling_exp_ratio_le hm1
  have hL₂_log : Real.log (Real.log x) = 2 * L₂ := by rw [← hL_eq, hL₂_eq]; ring
  rw [hrew_prod, norm_mul, hpref]
  calc (2 * Real.pi)⁻¹ * ((m.factorial : ℝ) / (m : ℝ) ^ m) *
          ‖∫ θ in (-Real.pi)..Real.pi, quadIntegrand θ‖
      ≤ (2 * Real.pi)⁻¹ * ((m.factorial : ℝ) / (m : ℝ) ^ m) *
          (C_T * (r ^ 2 * Real.exp (m : ℝ) *
            (Real.pi ^ 3 * Real.sqrt Real.pi / ((m : ℝ) * Real.sqrt (m : ℝ))))) := by gcongr
    _ = (C_T * Real.pi ^ 2 * Real.sqrt Real.pi / 2) *
          (((m.factorial : ℝ) * Real.exp (m : ℝ) / (m : ℝ) ^ m) / Real.sqrt (m : ℝ)) *
          (r ^ 2 / (m : ℝ)) := by
        field_simp [Real.pi_ne_zero, hm_pos.ne', (Real.sqrt_pos.mpr hm_pos).ne']
    _ ≤ (C_T * Real.pi ^ 2 * Real.sqrt Real.pi / 2) *
          ((Real.exp 1 * Real.sqrt (m : ℝ)) / Real.sqrt (m : ℝ)) * (R / L₂) := by gcongr
    _ = (C_T * Real.exp 1 * Real.pi ^ 2 * Real.sqrt Real.pi / 2) * (R / L₂) := by
        rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hm_pos).ne']; ring
    _ = (C_T * Real.exp 1 * Real.pi ^ 2 * Real.sqrt Real.pi * R) / (2 * L₂) := by ring
    _ = (C_T * Real.exp 1 * Real.pi ^ 2 * Real.sqrt Real.pi * R) / Real.log (Real.log x) := by
        rw [hL₂_log]

private lemma splitPrime_majorant_transfer_pointwise {R c₀ M C_SD x r : ℝ}
    (hR : 0 ≤ R) (hx3 : 3 ≤ x) (hr0 : 0 ≤ r) (hrR : r ≤ R)
    (hP : ∀ z : ℂ, ‖z‖ ≤ R →
      HasPropertyP (splitPrimeOmegaSeq z) (splitPrimeCofactor z) (z / 2) c₀ (1 / 2) M)
    (hSD : ∀ (a : ℕ → ℂ) (b : ℕ → ℝ) (G G_b : ℂ → ℂ) (w : ℂ) (w_b M M_b M_L : ℝ),
      ‖w‖ ≤ R → 0 ≤ w_b → w_b ≤ R → w.re ≤ w_b →
      HasPropertyP a G w c₀ (1 / 2) M →
      HasPropertyP (fun n ↦ (b n : ℂ)) G_b (w_b : ℂ) c₀ (1 / 2) M_b →
      0 ≤ M_L → (∀ n : ℕ, 0 ≤ b n) → (∀ n : ℕ, ‖a n‖ ≤ b n) →
      (∀ c : ℝ, 1 < c → LSeriesSummable a (c : ℂ) ∧
        ∑' n : ℕ, ‖LSeries.term a (c : ℂ) n‖ ≤ M_L * (1 / (c - 1) + 2) ^ ⌈R⌉₊) →
      (∀ c : ℝ, 1 < c → LSeriesSummable (fun n ↦ (b n : ℂ)) (c : ℂ) ∧
        ∑' n : ℕ, ‖LSeries.term (fun n ↦ (b n : ℂ)) (c : ℂ) n‖ ≤
          M_L * (1 / (c - 1) + 2) ^ ⌈R⌉₊) →
      ∀ y : ℝ, 3 ≤ y →
        ‖(∑ n ∈ Finset.Icc 1 ⌊y⌋₊, a n) -
          (y : ℂ) * selbergDelangeMu G w 0 * ((Real.log y : ℂ) ^ (w - 1))‖ ≤
          C_SD * (M + M_b + M_L) * y * (Real.log y) ^ (w_b - 2))
    (θ : ℝ) :
    let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, splitPrimeOmegaSeq z n) -
        (x : ℂ) * (z * splitPrimeSelbergProfileComplex z) * ((Real.log x : ℂ) ^ (z / 2 - 1))‖ ≤
      C_SD * (2 * M + 1) * x * (Real.log x) ^ (r / 2 - 2) := by
  intro z
  have hz_norm : ‖z‖ = r := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz_le : ‖z‖ ≤ R := hz_norm.le.trans hrR
  have hrC_le : ‖(r : ℂ)‖ ≤ R := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hr0] using hrR
  have hw_le : ‖z / 2‖ ≤ R := by
    rw [norm_div, Complex.norm_ofNat, hz_norm]; linarith
  have hwb_re : (z / 2).re ≤ r / 2 := by
    have hz2 : z / 2 = ((r / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      dsimp only [z]; push_cast; ring
    rw [hz2, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    exact mul_le_of_le_one_right (by positivity) (Real.cos_le_one θ)
  have hPb : HasPropertyP (fun n ↦ (splitPrimeOmegaMajorant r n : ℂ))
      (splitPrimeCofactor (r : ℂ)) (((r / 2 : ℝ) : ℂ)) c₀ (1 / 2) M := by
    simpa only [← funext (splitPrimeOmegaSeq_ofReal r),
      show (r : ℂ) / 2 = ((r / 2 : ℝ) : ℂ) by push_cast; ring] using hP (r : ℂ) hrC_le
  have hsd := hSD (splitPrimeOmegaSeq z) (splitPrimeOmegaMajorant r)
    (splitPrimeCofactor z) (splitPrimeCofactor (r : ℂ)) (z / 2) (r / 2) M M 1
    hw_le (by positivity) (by linarith) hwb_re (hP z hz_le) hPb zero_le_one
    (splitPrimeOmegaMajorant_nonneg hr0)
    (fun n ↦ (norm_splitPrimeOmegaSeq_le z n).trans_eq (by rw [hz_norm]))
    (fun c hc ↦ by simpa using lseriesSummable_and_tsum_norm_splitPrimeOmegaSeq_le hR hz_le hc)
    (fun c hc ↦ by
      simpa using lseriesSummable_and_tsum_norm_splitPrimeOmegaMajorant_le hr0 hrR hc)
    x hx3
  rw [selbergDelangeMu_splitPrimeCofactor_zero] at hsd
  calc ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, splitPrimeOmegaSeq z n) -
          (x : ℂ) * (z * splitPrimeSelbergProfileComplex z) * ((Real.log x : ℂ) ^ (z / 2 - 1))‖
      ≤ C_SD * (M + M + 1) * x * (Real.log x) ^ (r / 2 - 2) := by
        simpa [mul_assoc] using hsd
    _ = C_SD * (2 * M + 1) * x * (Real.log x) ^ (r / 2 - 2) := by ring

/-- Uniform Sathe–Selberg asymptotic for the count of split-prime squarefree numbers `1 ≤ n ≤ x`
with `ω(n) = k` distinct prime factors, uniformly for `x ≥ x₀` and `2 ≤ k ≤ R * (½ log₂ x)`:
`N_A(x, k) / ((x / log x) * (½ log₂ x)^{k - 1} / (k - 1)!) = Re G_A((k - 1) / (½ log₂ x)) +
O_R(1 / log₂ x)`. -/
theorem splitPrime_satheSelberg_two_le (R : ℝ) (hR : 0 < R) :
    ∃ C > 0, ∃ x₀ ≥ Real.exp (Real.exp 1) + 1,
      ∀ x : ℝ, x₀ ≤ x → ∀ k : ℕ, 2 ≤ k →
        (k : ℝ) ≤ R * ((1 / 2 : ℝ) * Real.log (Real.log x)) →
          |(((Finset.Icc 1 ⌊x⌋₊).filter
              fun n ↦ IsSplitPrimeSquarefree n ∧
                ArithmeticFunction.cardDistinctFactors n = k).card : ℝ) /
              (x / Real.log x * ((1 / 2 : ℝ) * Real.log (Real.log x)) ^ (k - 1) /
                ((k - 1).factorial : ℝ)) -
            (splitPrimeSelbergProfileComplex
              (((k : ℝ) - 1) / ((1 / 2 : ℝ) * Real.log (Real.log x)))).re| ≤
            C / Real.log (Real.log x) := by
  obtain ⟨c₀, M, hc₀_pos, _, hM_pos, hP⟩ := hasPropertyP_splitPrimeOmegaSeq hR.le
  obtain ⟨C_SD, hCSD_pos, hSD⟩ :=
    selberg_delange_of_majorant (B := R) (δ := 1 / 2) hR.le hc₀_pos (by norm_num)
      (by norm_num) ⌈R⌉₊
  obtain ⟨C_T, hCT_pos, hT⟩ := exists_taylor_two_splitPrimeSelbergProfileComplex hR
  let C₁ : ℝ := 2 * (C_SD * (2 * M + 1)) * Real.exp 1
  let C₂ : ℝ := C_T * Real.exp 1 * Real.pi ^ 2 * Real.sqrt Real.pi * R
  let x₀ : ℝ := Real.exp (Real.exp (max (4 / R) 4)) + 1
  have hx₀_ge : Real.exp (Real.exp 1) + 1 ≤ x₀ := by
    have h1 : (1 : ℝ) ≤ max (4 / R) 4 := by linarith [le_max_right (4 / R) 4]
    exact add_le_add (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr h1)) le_rfl
  refine ⟨C₁ + C₂, by positivity, x₀, hx₀_ge, fun x hx k hk2 hkR ↦ ?_⟩
  have hx_gt : Real.exp (Real.exp (max (4 / R) 4)) < x := by linarith
  have hx_pos : 0 < x := lt_trans (Real.exp_pos _) hx_gt
  have hx1 : 1 < x := lt_trans (Real.one_lt_exp_iff.mpr (Real.exp_pos _)) hx_gt
  have hL_gt : Real.exp (max (4 / R) 4) < Real.log x := (Real.lt_log_iff_exp_lt hx_pos).mpr hx_gt
  let L : ℝ := Real.log x
  have hL_ge16 : 16 ≤ L := by
    have h4 : Real.exp 4 ≤ L := (Real.exp_le_exp.mpr (le_max_right _ _)).trans hL_gt.le
    have hexp1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hexp4 : (16 : ℝ) ≤ Real.exp 4 :=
      (by norm_num : (16 : ℝ) ≤ (2.7 : ℝ) ^ 4).trans
        ((pow_le_pow_left₀ (by norm_num) hexp1 4).trans_eq (by rw [← Real.exp_nat_mul]; norm_num))
    linarith
  have hL_pos : 0 < L := by linarith
  have hx3 : 3 ≤ x := by
    have : L ≤ x := (Real.log_le_sub_one_of_pos hx_pos).trans (by linarith)
    linarith
  let L₂ : ℝ := (1 / 2 : ℝ) * Real.log L
  have hlogL_ge : max (4 / R) 4 ≤ Real.log L := (Real.le_log_iff_exp_le hL_pos).mpr hL_gt.le
  have hL₂_pos : 0 < L₂ := by dsimp only [L₂]; linarith [le_max_right (4 / R) 4]
  have hL₂_sq : L₂ ^ 2 ≤ L := by
    have h1 : L₂ = Real.log (Real.sqrt L) := by rw [Real.log_sqrt hL_pos.le]; dsimp only [L₂]; ring
    have h2 : L₂ ≤ Real.sqrt L := by
      rw [h1]; exact (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL_pos)).trans (by linarith)
    calc L₂ ^ 2 ≤ (Real.sqrt L) ^ 2 := pow_le_pow_left₀ hL₂_pos.le h2 2
      _ = L := Real.sq_sqrt hL_pos.le
  let m : ℕ := k - 1
  have hm1 : 1 ≤ m := by omega
  have hmk : m + 1 = k := by omega
  have hk_sub : (k : ℝ) - 1 = (m : ℝ) := by
    have : (m : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hmk
    linarith
  let r : ℝ := (m : ℝ) / L₂
  have hr_pos : 0 < r := div_pos (by exact_mod_cast hm1) hL₂_pos
  have hr_le : r ≤ R := by
    dsimp only [r]
    rw [div_le_iff₀ hL₂_pos]
    have hL₂_eq : (1 / 2 : ℝ) * Real.log (Real.log x) = L₂ := rfl
    rw [hL₂_eq] at hkR
    linarith
  have hrL₂ : r * L₂ = (m : ℝ) := div_mul_cancel₀ _ hL₂_pos.ne'
  let D : ℝ := x / L * L₂ ^ m / (m.factorial : ℝ)
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hD_ne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_pos.ne'
  let G_A : ℂ → ℂ := splitPrimeSelbergProfileComplex
  let N_k : ℕ := ((Finset.Icc 1 ⌊x⌋₊).filter
    fun n ↦ IsSplitPrimeSquarefree n ∧ ArithmeticFunction.cardDistinctFactors n = k).card
  let z_fn : ℝ → ℂ := fun θ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  let E_fn : ℝ → ℂ := fun θ ↦
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, splitPrimeOmegaSeq (z_fn θ) n) -
      (x : ℂ) * (z_fn θ * G_A (z_fn θ)) * ((L : ℂ) ^ (z_fn θ / 2 - 1))
  let saddleExp : ℝ → ℂ := fun θ ↦
    Complex.exp ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - (m : ℂ) * (θ : ℂ) * Complex.I)
  let mainIntegrand : ℝ → ℂ := fun θ ↦ G_A (z_fn θ) * saddleExp θ
  let quadIntegrand : ℝ → ℂ := fun θ ↦
    (G_A (z_fn θ) - G_A (r : ℂ) - deriv G_A (r : ℂ) * (z_fn θ - (r : ℂ))) * saddleExp θ
  have hS_split : ∀ θ : ℝ,
      Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) *
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, splitPrimeOmegaSeq (z_fn θ) n) =
        ((x / L : ℂ) * (r : ℂ)) * mainIntegrand θ +
          Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) * E_fn θ := fun θ ↦ by
    have hmain_id :
        Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) *
            ((x : ℂ) * (z_fn θ * G_A (z_fn θ)) * ((L : ℂ) ^ (z_fn θ / 2 - 1))) =
          ((x / L : ℂ) * (r : ℂ)) * mainIntegrand θ := by
      rw [log_cpow_half_sub_one hx1 (z_fn θ)]
      have hexp_prod :
          Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) *
              (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (z_fn θ * (L₂ : ℂ))) =
            saddleExp θ := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        dsimp only [z_fn]
        have hzL : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * (L₂ : ℂ) =
            (m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
          calc (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * (L₂ : ℂ)
              = ((r * L₂ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by push_cast; ring
            _ = (m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by rw [hrL₂]; push_cast; rfl
        have hmkC : (k : ℂ) = (m : ℂ) + 1 := by exact_mod_cast hmk.symm
        rw [hzL, hmkC]; ring
      calc Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) *
            ((x : ℂ) * (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * G_A (z_fn θ)) *
              ((L : ℂ)⁻¹ * Complex.exp (z_fn θ * (L₂ : ℂ))))
          = ((x / L : ℂ) * (r : ℂ)) * (G_A (z_fn θ) *
              (Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) *
                (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (z_fn θ * (L₂ : ℂ))))) := by
            rw [div_eq_mul_inv]; ring
        _ = ((x / L : ℂ) * (r : ℂ)) * mainIntegrand θ := by rw [hexp_prod]
    dsimp only [E_fn]; rw [mul_sub, hmain_id]; ring
  have hmain_int : IntervalIntegrable mainIntegrand volume (-Real.pi) Real.pi :=
    ((differentiable_splitPrimeSelbergProfileComplex.continuous.comp (by fun_prop)).mul
      (by fun_prop)).intervalIntegrable _ _
  have hS_cont : Continuous (fun θ : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      splitPrimeOmegaSeq (z_fn θ) n) := by
    refine continuous_finset_sum' (Finset.Icc 1 ⌊x⌋₊) _ fun n _ ↦ ?_
    by_cases hn : IsSplitPrimeSquarefree n
    · have hfn : (fun θ : ℝ ↦ splitPrimeOmegaSeq (z_fn θ) n) =
          fun θ ↦ (z_fn θ) ^ ArithmeticFunction.cardDistinctFactors n :=
        funext fun θ ↦ splitPrimeOmegaSeq_of_isSplitPrimeSquarefree _ hn
      rw [hfn]; fun_prop
    · have hfn : (fun θ : ℝ ↦ splitPrimeOmegaSeq (z_fn θ) n) = fun _ ↦ 0 :=
        funext fun θ ↦ splitPrimeOmegaSeq_of_not_isSplitPrimeSquarefree _ hn
      rw [hfn]; exact continuous_const
  have hE_cont : Continuous E_fn := by
    refine hS_cont.sub ?_
    have hz_cont : Continuous z_fn := by fun_prop
    have hcpow_cont : Continuous (fun θ : ℝ ↦ (L : ℂ) ^ (z_fn θ / 2 - 1)) := by
      have hrew : (fun θ : ℝ ↦ (L : ℂ) ^ (z_fn θ / 2 - 1)) =
          fun θ : ℝ ↦ (L : ℂ)⁻¹ * Complex.exp (z_fn θ * (L₂ : ℂ)) :=
        funext fun θ ↦ log_cpow_half_sub_one hx1 (z_fn θ)
      rw [hrew]; fun_prop
    exact (continuous_const.mul
      (hz_cont.mul (differentiable_splitPrimeSelbergProfileComplex.continuous.comp hz_cont))).mul
      hcpow_cont
  have hE_int : IntervalIntegrable
      (fun θ : ℝ ↦ Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) * E_fn θ)
      volume (-Real.pi) Real.pi :=
    ((by fun_prop : Continuous fun θ : ℝ ↦ Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I)).mul
      hE_cont).intervalIntegrable _ _
  have hfour := count_eq_fourier_integral x k hr_pos.ne'
  change (N_k : ℂ) = (2 * Real.pi : ℂ)⁻¹ * (r : ℂ) ^ (-(k : ℤ)) *
      ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) *
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, splitPrimeOmegaSeq (z_fn θ) n) at hfour
  simp_rw [hS_split] at hfour
  rw [intervalIntegral.integral_add (hmain_int.const_mul _) hE_int,
    intervalIntegral.integral_const_mul] at hfour
  have hquad_cont : Continuous quadIntegrand :=
    (((differentiable_splitPrimeSelbergProfileComplex.continuous.comp (by fun_prop)).sub
      continuous_const).sub (continuous_const.mul ((by fun_prop : Continuous z_fn).sub
      continuous_const))).mul (by fun_prop)
  have hquad_int : IntervalIntegrable quadIntegrand volume (-Real.pi) Real.pi :=
    hquad_cont.intervalIntegrable _ _
  have hsaddle_int : IntervalIntegrable saddleExp volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous saddleExp).intervalIntegrable _ _
  have hlin_int : IntervalIntegrable (fun θ ↦ (z_fn θ - (r : ℂ)) * saddleExp θ)
      volume (-Real.pi) Real.pi :=
    ((by fun_prop : Continuous fun θ : ℝ ↦ z_fn θ - (r : ℂ)).mul
      (by fun_prop : Continuous saddleExp)).intervalIntegrable _ _
  have hmain_split : ∫ θ in (-Real.pi)..Real.pi, mainIntegrand θ =
      (G_A (r : ℂ) * ∫ θ in (-Real.pi)..Real.pi, saddleExp θ) +
        ∫ θ in (-Real.pi)..Real.pi, quadIntegrand θ := by
    have hlin_zero : ∫ θ in (-Real.pi)..Real.pi,
        deriv G_A (r : ℂ) * ((z_fn θ - (r : ℂ)) * saddleExp θ) = 0 := by
      rw [intervalIntegral.integral_const_mul, integral_saddle_linear_eq_zero m hm1 r, mul_zero]
    have heq_fn : mainIntegrand = fun θ ↦
        G_A (r : ℂ) * saddleExp θ + deriv G_A (r : ℂ) * ((z_fn θ - (r : ℂ)) * saddleExp θ) +
          quadIntegrand θ := by
      ext θ; dsimp only [mainIntegrand, saddleExp, quadIntegrand]; ring
    rw [heq_fn, intervalIntegral.integral_add ((hsaddle_int.const_mul _).add
      (hlin_int.const_mul _)) hquad_int, intervalIntegral.integral_add
      (hsaddle_int.const_mul _) (hlin_int.const_mul _), intervalIntegral.integral_const_mul,
      hlin_zero, add_zero]
  have hconst_eval := saddle_const_term_eval (x := x) (L := L) (D := D) hm1 hmk hr_pos rfl rfl G_A
  change (2 * Real.pi : ℂ)⁻¹ * (r : ℂ) ^ (-(k : ℤ)) *
      ((x / L : ℂ) * (r : ℂ) * (G_A (r : ℂ) * ∫ θ in (-Real.pi)..Real.pi, saddleExp θ)) =
    (D : ℂ) * G_A (r : ℂ) at hconst_eval
  have hNk_diff :
      ((N_k : ℝ) / D : ℂ) - G_A (r : ℂ) =
        ((2 * Real.pi : ℂ)⁻¹ * (r : ℂ) ^ (-(k : ℤ)) *
            ((x / L : ℂ) * (r : ℂ) * ∫ θ in (-Real.pi)..Real.pi, quadIntegrand θ)) / (D : ℂ) +
          ((2 * Real.pi : ℂ)⁻¹ * (r : ℂ) ^ (-(k : ℤ)) *
            ∫ θ in (-Real.pi)..Real.pi,
              Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) * E_fn θ) / (D : ℂ) := by
    have hrew : ((N_k : ℝ) / D : ℂ) - G_A (r : ℂ) =
        ((N_k : ℂ) - (D : ℂ) * G_A (r : ℂ)) / (D : ℂ) := by
      push_cast; field_simp [hD_ne]
    have hfour' : (N_k : ℂ) - (D : ℂ) * G_A (r : ℂ) =
        ((2 * Real.pi : ℂ)⁻¹ * (r : ℂ) ^ (-(k : ℤ)) *
            ((x / L : ℂ) * (r : ℂ) * ∫ θ in (-Real.pi)..Real.pi, quadIntegrand θ)) +
          ((2 * Real.pi : ℂ)⁻¹ * (r : ℂ) ^ (-(k : ℤ)) *
            ∫ θ in (-Real.pi)..Real.pi,
              Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) * E_fn θ) := by
      rw [hfour, hmain_split]; linear_combination hconst_eval
    rw [hrew, hfour', add_div]
  have herr1_bd := saddle_lseries_error_div_le hm1 hmk hx_pos hL_pos hL₂_pos hr_pos
    (by positivity : 0 ≤ C_SD * (2 * M + 1)) rfl rfl rfl rfl hL₂_sq
    (splitPrime_majorant_transfer_pointwise hR.le hx3 hr_pos.le hr_le hP hSD)
  have herr2_bd := saddle_quad_term_div_le hm1 hmk hx_pos hL_pos hL₂_pos hr_pos hr_le hCT_pos
    rfl rfl rfl rfl hquad_int fun θ ↦ by
      dsimp only [quadIntegrand, saddleExp, z_fn, G_A]
      rw [norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hT r hr_pos.le hr_le θ) (by positivity)
  have hnorm_tot : ‖((N_k : ℝ) / D : ℂ) - G_A (r : ℂ)‖ ≤
      (C₁ + C₂) / Real.log (Real.log x) := by
    rw [hNk_diff]
    exact (norm_add_le _ _).trans (add_le_add herr2_bd herr1_bd) |>.trans_eq (by
      dsimp only [C₁, C₂]; ring)
  have hre_diff :
      |(N_k : ℝ) / D - (G_A (r : ℂ)).re| = |(((N_k : ℝ) / D : ℂ) - G_A (r : ℂ)).re| := by
    simp
  have htarget_eq :
      (((Finset.Icc 1 ⌊x⌋₊).filter
          fun n ↦ IsSplitPrimeSquarefree n ∧ ArithmeticFunction.cardDistinctFactors n = k).card :
          ℝ) /
          (x / Real.log x * ((1 / 2 : ℝ) * Real.log (Real.log x)) ^ (k - 1) /
            ((k - 1).factorial : ℝ)) -
        (splitPrimeSelbergProfileComplex
          (((k : ℝ) - 1) / ((1 / 2 : ℝ) * Real.log (Real.log x)))).re =
        (N_k : ℝ) / D - (G_A (r : ℂ)).re := by
    dsimp only [N_k, D, G_A, r, m, L₂, L]
    rw [← hk_sub]
    push_cast
    rfl
  rw [htarget_eq, hre_diff]
  exact (Complex.abs_re_le_norm _).trans hnorm_tot

end PaperLib.AnalyticNumberTheory

end
