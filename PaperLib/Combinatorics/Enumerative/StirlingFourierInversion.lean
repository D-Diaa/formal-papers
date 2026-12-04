module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Combinatorics.Enumerative.StirlingSaddlePoint
public import PaperLib.Probability.Distributions.MixedZTPoisson.Basic
public import PaperLib.Probability.Distributions.ZTPoissonTail

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Fourier Inversion and Central-Window Saddle Estimate for Stirling Numbers

This module introduces the zero-truncated Poisson sum acceptance probability
`PaperLib.Combinatorics.ztpSumAcceptProb`, establishes its exact Stirling-number and
Fourier-inversion integral representations
`PaperLib.Combinatorics.ztpSumAcceptProb_eq_stirlingSecond` and
`PaperLib.Combinatorics.ztpSumAcceptProb_eq_fourier_integral`, and proves the local
central-window Gaussian approximation
`PaperLib.Combinatorics.exists_ztpCharFun_centered_pow_window_le` (and its Stirling saddle-point
specialization `PaperLib.Combinatorics.exists_ztpCharFun_saddlePoint_window_le`) for the centered
zero-truncated Poisson characteristic function on `|θ| ≤ σ ^ (-3 / 4)` where
`σ = √(k * ztpVar r)` is the standard deviation of the `k`-fold zero-truncated Poisson sum (at the
Stirling saddle point `σ² = 2 * ω * k * Nat.stirlingSecondH0 ω`).

## Main declarations

- `PaperLib.Combinatorics.ztpSumAcceptProb`, `PaperLib.Combinatorics.ztpSumAcceptProb_def`,
  `PaperLib.Combinatorics.ztpSumAcceptProb_zero_right`,
  `PaperLib.Combinatorics.ztpSumAcceptProb_of_le`, `PaperLib.Combinatorics.ztpSumAcceptProb_of_lt`:
  zero-truncated Poisson sum acceptance probability `ℙ(∑_{i=1}^k X_i = n)` at the saddle-point
  parameter.
- `PaperLib.Combinatorics.ztpSumAcceptProb_eq_stirlingSecond`,
  `PaperLib.Combinatorics.ztpSumAcceptProb_eq_fourier_integral`: exact combinatorial and
  Fourier-inversion integral representations of `PaperLib.Combinatorics.ztpSumAcceptProb`.
- `PaperLib.Combinatorics.exists_ztpCharFun_centered_pow_window_le`: central-window Gaussian
  error bound for `exp (-i k μ θ) * ztpCharFun r θ ^ k` on `|θ| ≤ (σ²) ^ (-3 / 8)`.
- `PaperLib.Combinatorics.exists_ztpCharFun_saddlePoint_window_le`: specialization to
  `exp (-i n θ) * ztpCharFun (ztpMeanInv (n / k)) θ ^ k` at the Stirling saddle point.

## References

- N. M. Temme (1993), *Asymptotic estimates of Stirling numbers*, Stud. Appl. Math. 89(3), 233–243.
- R. Chelluri, L. B. Richmond, and N. M. Temme (2000), *Asymptotic estimates for generalized
  Stirling numbers*, Analysis 20(1), 1–14.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal NNReal

namespace PaperLib.Combinatorics

/-! ### ZTP sum acceptance probability and Fourier-inversion identity -/

/-- Acceptance probability `ℙ(∑ i : Fin k, X_i = n)` for i.i.d. zero-truncated Poisson variables
`X_i ~ ztPoissonMeasure (ztpMeanInv (n / k))` when `1 ≤ k < n`, totalized to `0` otherwise. -/
noncomputable def ztpSumAcceptProb (n k : ℕ) : ℝ :=
  if k = 0 ∨ n ≤ k then 0
  else (Measure.pi (fun _ : Fin k ↦
    ProbabilityTheory.ztPoissonMeasure
      (ProbabilityTheory.ztpMeanInv ((n : ℝ) / (k : ℝ))))).real {x | ∑ i, x i = n}

/-- Definitional unfolding of `PaperLib.Combinatorics.ztpSumAcceptProb`. -/
theorem ztpSumAcceptProb_def (n k : ℕ) :
    ztpSumAcceptProb n k =
      if k = 0 ∨ n ≤ k then 0
      else (Measure.pi (fun _ : Fin k ↦
        ProbabilityTheory.ztPoissonMeasure
          (ProbabilityTheory.ztpMeanInv ((n : ℝ) / (k : ℝ))))).real {x | ∑ i, x i = n} := by
  rfl

/-- Acceptance probability vanishes at `k = 0`. -/
@[simp, grind =]
theorem ztpSumAcceptProb_zero_right (n : ℕ) : ztpSumAcceptProb n 0 = 0 := by
  simp [ztpSumAcceptProb_def]

/-- Acceptance probability vanishes for `n ≤ k`. -/
theorem ztpSumAcceptProb_of_le {n k : ℕ} (h : n ≤ k) : ztpSumAcceptProb n k = 0 := by
  simp [ztpSumAcceptProb_def, h]

/-- On `1 ≤ k < n`, `ztpSumAcceptProb n k` equals the product-measure probability of `{∑ x_i = n}`
at the saddle-point ZTP rate. -/
theorem ztpSumAcceptProb_of_lt {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    ztpSumAcceptProb n k =
      (Measure.pi (fun _ : Fin k ↦
        ProbabilityTheory.ztPoissonMeasure
          (ProbabilityTheory.ztpMeanInv ((n : ℝ) / (k : ℝ))))).real {x | ∑ i, x i = n} := by
  rw [ztpSumAcceptProb_def, ite_eq_right_iff]; rintro (rfl | hle) <;> omega

private lemma ztPoissonMeasure_real_singleton_eq_coeff (r : ℝ≥0) (hr : r ≠ 0) (m : ℕ) :
    (ProbabilityTheory.ztPoissonMeasure r).real {m} =
      ((r : ℝ) ^ m / (Real.exp (r : ℝ) - 1)) * PowerSeries.coeff m (PowerSeries.exp ℝ - 1) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [ProbabilityTheory.ztPoissonMeasure_real_singleton_of_ne_zero hr hm, map_sub,
      PowerSeries.coeff_exp, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hm), sub_zero, map_div₀, map_one, map_natCast]
    have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
    have hden : Real.exp (r : ℝ) - 1 ≠ 0 := by linarith [Real.add_one_lt_exp hr_pos.ne']
    field_simp [(Nat.cast_ne_zero.mpr m.factorial_ne_zero : (m.factorial : ℝ) ≠ 0), hden]

private lemma integral_cexp_intCast_mul_mul_I (m : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      Complex.real_smul, mul_one, ↓reduceIte]
    push_cast; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    have hc : (m : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    have hcongr : (fun θ : ℝ ↦ Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) =
        fun θ : ℝ ↦ Complex.exp (((m : ℂ) * Complex.I) * (θ : ℂ)) := by
      ext θ; ring_nf
    rw [hcongr, integral_exp_mul_complex hc]
    have hper : Complex.exp (((m : ℂ) * Complex.I) * (Real.pi : ℂ)) =
        Complex.exp (((m : ℂ) * Complex.I) * ((-Real.pi : ℝ) : ℂ)) := by
      rw [show ((m : ℂ) * Complex.I) * (Real.pi : ℂ) =
          ((m : ℂ) * Complex.I) * ((-Real.pi : ℝ) : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self, zero_div]

/-- Exact Stirling formula for `ztpSumAcceptProb n k` when `1 ≤ k < n`:
`ztpSumAcceptProb n k = ω ^ n / (exp ω - 1) ^ k * (k! / n!) * S(n, k)`. -/
theorem ztpSumAcceptProb_eq_stirlingSecond {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    ztpSumAcceptProb n k = (Nat.stirlingSecondSaddlePoint n k) ^ n /
      (Real.exp (Nat.stirlingSecondSaddlePoint n k) - 1) ^ k *
      ((k.factorial : ℝ) / (n.factorial : ℝ)) * (n.stirlingSecond k : ℝ) := by
  set r := ProbabilityTheory.ztpMeanInv ((n : ℝ) / (k : ℝ))
  set ω := Nat.stirlingSecondSaddlePoint n k
  have hω_eq : ω = (r : ℝ) := Nat.stirlingSecondSaddlePoint_of_lt hk hkn
  have hr_ne : r ≠ 0 :=
    NNReal.coe_ne_zero.mp (hω_eq ▸ (Nat.stirlingSecondSaddlePoint_pos hk hkn).ne')
  set μ := Measure.pi (fun _ : Fin k ↦ ProbabilityTheory.ztPoissonMeasure r)
  set S := (Finset.univ : Finset (Fin k)).finsuppAntidiag n
  have hset : ({x : Fin k → ℕ | ∑ i, x i = n} : Set (Fin k → ℕ)) =
      ⋃ l ∈ S, ({(l : Fin k → ℕ)} : Set (Fin k → ℕ)) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
    refine ⟨fun hx ↦ ⟨Finsupp.onFinset Finset.univ x (fun _ _ ↦ Finset.mem_univ _),
      Finset.mem_finsuppAntidiag.mpr ⟨by simpa [Finsupp.onFinset_apply] using hx,
        fun _ _ ↦ Finset.mem_univ _⟩, by ext i; simp [Finsupp.onFinset_apply]⟩, ?_⟩
    rintro ⟨l, hl, rfl⟩; simpa using (Finset.mem_finsuppAntidiag.mp hl).1
  have hdisj : Set.Pairwise (S : Set (Fin k →₀ ℕ))
      (fun a b ↦ Disjoint ({(a : Fin k → ℕ)} : Set (Fin k → ℕ)) {(b : Fin k → ℕ)}) := by
    intro a _ b _ hab; rw [Set.disjoint_singleton]; exact fun h ↦ hab (DFunLike.coe_injective h)
  rw [ztpSumAcceptProb_of_lt hk hkn]; change μ.real {x : Fin k → ℕ | ∑ i, x i = n} = _
  rw [hset, MeasureTheory.measureReal_biUnion_finset hdisj
    (fun _ _ ↦ MeasurableSet.singleton _) (fun l _ ↦ measure_ne_top μ _)]
  have hterm : ∀ l ∈ S, μ.real {(l : Fin k → ℕ)} = ω ^ n / (Real.exp ω - 1) ^ k *
      ∏ i : Fin k, PowerSeries.coeff (l i) (PowerSeries.exp ℝ - 1) := fun l hl ↦ by
    have hpi : μ.real {(l : Fin k → ℕ)} =
        ∏ i : Fin k, (ProbabilityTheory.ztPoissonMeasure r).real {l i} := by
      rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]; rfl
    rw [hpi]; simp_rw [ztPoissonMeasure_real_singleton_eq_coeff r hr_ne, ← hω_eq]
    rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
      (Finset.mem_finsuppAntidiag.mp hl).1, Finset.prod_const, Finset.card_fin]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hprod := PowerSeries.coeff_prod
    (fun _ : Fin k ↦ (PowerSeries.exp ℝ - 1)) n (Finset.univ : Finset (Fin k))
  simp only [Finset.prod_const, Finset.card_fin] at hprod
  rw [← hprod, PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow,
    PowerSeries.coeff_smul, PowerSeries.coeff_stirlingSecondPow, smul_eq_mul]
  simp only [map_div₀, map_natCast]; ring

/-- Exact Fourier-inversion integral for `ztpSumAcceptProb n k` when `1 ≤ k < n`. -/
theorem ztpSumAcceptProb_eq_fourier_integral {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    ztpSumAcceptProb n k = (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi,
      (Complex.exp (-((n : ℂ) * θ * Complex.I)) *
        ((Complex.exp ((Nat.stirlingSecondSaddlePoint n k : ℂ) * Complex.exp (θ * Complex.I)) - 1)
          / (Complex.exp (Nat.stirlingSecondSaddlePoint n k : ℂ) - 1)) ^ k).re := by
  set ω := Nat.stirlingSecondSaddlePoint n k
  have hω_pos := Nat.stirlingSecondSaddlePoint_pos hk hkn
  have hden_pos : 0 < Real.exp ω - 1 := by linarith [Real.add_one_lt_exp hω_pos.ne']
  have hden_c : Complex.exp (ω : ℂ) - 1 ≠ 0 := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr hden_pos.ne'
  let F : ℕ → ℝ → ℂ := fun m θ ↦ (((Nat.stirlingSecond m k : ℝ) * ω ^ m /
      (m.factorial : ℝ) : ℝ) : ℂ) * Complex.exp ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * θ * Complex.I)
  have hF_bd : ∀ m : ℕ, ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (-Real.pi) Real.pi →
      ‖F m θ‖ ≤ (Nat.stirlingSecond m k : ℝ) * ω ^ m / (m.factorial : ℝ) := fun m ↦
    ae_of_all _ fun θ _ ↦ by
      dsimp only [F]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        show (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I =
          ((((m : ℤ) - (n : ℤ) : ℤ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
  have hF_sum : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (-Real.pi) Real.pi → HasSum (fun m : ℕ ↦ F m θ)
      (Complex.exp (-((n : ℂ) * θ * Complex.I)) *
        ((Complex.exp ((ω : ℂ) * Complex.exp (θ * Complex.I)) - 1) ^ k / (k.factorial : ℂ))) :=
    ae_of_all _ fun θ _ ↦ by
      refine ((Complex.hasSum_stirlingSecond_div_factorial k
          ((ω : ℂ) * Complex.exp (θ * Complex.I))).mul_left
        (Complex.exp (-((n : ℂ) * θ * Complex.I)))).congr_fun fun m ↦ ?_
      dsimp only [F]; have hmul : Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)) *
          (Complex.exp ((θ : ℂ) * Complex.I)) ^ m =
          Complex.exp ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [mul_pow, ← hmul]; push_cast; ring
  have hhasSum := intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun m _ ↦ (Nat.stirlingSecond m k : ℝ) * ω ^ m / (m.factorial : ℝ))
    (fun m ↦ (by dsimp only [F]; fun_prop : Continuous (F m)).aestronglyMeasurable)
    hF_bd (ae_of_all _ fun _ _ ↦ (Real.hasSum_stirlingSecond_div_factorial k ω).summable)
    intervalIntegrable_const hF_sum
  have hint_term : ∀ m : ℕ, (∫ θ in (-Real.pi)..Real.pi, F m θ) =
      if m = n then (((Nat.stirlingSecond n k : ℝ) * ω ^ n / (n.factorial : ℝ) *
        (2 * Real.pi) : ℝ) : ℂ) else 0 := fun m ↦ by
    dsimp only [F]; rw [intervalIntegral.integral_const_mul,
      integral_cexp_intCast_mul_mul_I ((m : ℤ) - (n : ℤ))]
    by_cases hmn : m = n
    · subst hmn; simp only [sub_self, ite_true]; push_cast; ring
    · have hsub_ne : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
      simp [hmn, hsub_ne]
  have hint_val : (∫ θ in (-Real.pi)..Real.pi, Complex.exp (-((n : ℂ) * θ * Complex.I)) *
        ((Complex.exp ((ω : ℂ) * Complex.exp (θ * Complex.I)) - 1) ^ k / (k.factorial : ℂ))) =
      (((Nat.stirlingSecond n k : ℝ) * ω ^ n / (n.factorial : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
    have hts := hhasSum.tsum_eq.symm; simp_rw [hint_term] at hts; rwa [tsum_ite_eq] at hts
  have hint_re := intervalIntegral.intervalIntegral_re
    ((by fun_prop : Continuous fun θ : ℝ ↦ Complex.exp (-((n : ℂ) * θ * Complex.I)) *
      ((Complex.exp ((ω : ℂ) * Complex.exp (θ * Complex.I)) - 1) /
        (Complex.exp (ω : ℂ) - 1)) ^ k).intervalIntegrable (-Real.pi) Real.pi (μ := volume))
  simp only [RCLike.re_to_complex] at hint_re
  have hfactor : (fun θ : ℝ ↦ Complex.exp (-((n : ℂ) * θ * Complex.I)) *
        ((Complex.exp ((ω : ℂ) * Complex.exp (θ * Complex.I)) - 1) /
          (Complex.exp (ω : ℂ) - 1)) ^ k) =
      (fun θ : ℝ ↦ ((k.factorial : ℂ) / (Complex.exp (ω : ℂ) - 1) ^ k) *
        (Complex.exp (-((n : ℂ) * θ * Complex.I)) *
          ((Complex.exp ((ω : ℂ) * Complex.exp (θ * Complex.I)) - 1) ^ k /
            (k.factorial : ℂ)))) := by
    ext θ; rw [div_pow]; field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero, hden_c]
  rw [ztpSumAcceptProb_eq_stirlingSecond hk hkn, hint_re, hfactor,
    intervalIntegral.integral_const_mul, hint_val]
  have hc_eq : ((k.factorial : ℂ) / (Complex.exp (ω : ℂ) - 1) ^ k) *
      (((Nat.stirlingSecond n k : ℝ) * ω ^ n / (n.factorial : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
      (((ω ^ n / (Real.exp ω - 1) ^ k * ((k.factorial : ℝ) / (n.factorial : ℝ)) *
        (n.stirlingSecond k : ℝ) * (2 * Real.pi) : ℝ)) : ℂ) := by
    push_cast
    have hden' : (Real.exp ω : ℂ) - 1 ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr hden_pos.ne'
    field_simp [hden', Nat.cast_ne_zero.mpr n.factorial_ne_zero]
  rw [hc_eq, Complex.ofReal_re]; dsimp only [ω]; field_simp [Real.pi_pos.ne']

/-! ### Private analytic and ZTP characteristic-function helpers -/

private lemma norm_exp_I_mul_sub_sum_le (u : ℝ) (m : ℕ) :
    ‖Complex.exp ((u : ℂ) * Complex.I) -
        ∑ j ∈ Finset.range m, ((u : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)‖ ≤
      |u| ^ m / (m.factorial : ℝ) := by
  let R : ℕ → ℝ → ℂ := fun n t ↦ Complex.exp ((t : ℂ) * Complex.I) -
    ∑ j ∈ Finset.range n, ((t : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)
  have hnonneg : ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → ‖R n t‖ ≤ t ^ n / (n.factorial : ℝ) := by
    intro n; induction n with
    | zero => intro t _; dsimp only [R]; simp [Complex.norm_exp_ofReal_mul_I]
    | succ n ih =>
      intro t ht
      have h0 : R (n + 1) 0 = 0 := by
        dsimp only [R]; rw [Finset.sum_range_succ']; simp [Complex.ofReal_zero]
      have hd : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ R (n + 1) x) (Complex.I * R n s) s := fun s ↦ by
        have hlin : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * Complex.I) Complex.I s := by
          simpa using ((hasDerivAt_id s).ofReal_comp.mul_const Complex.I)
        have hterm : ∀ j ∈ Finset.range (n + 1), HasDerivAt (fun x : ℝ ↦
            ((x : ℂ) * Complex.I) ^ j / (j.factorial : ℂ))
            (if j = 0 then 0 else Complex.I *
              (((s : ℂ) * Complex.I) ^ (j - 1) / ((j - 1).factorial : ℂ))) s := fun j _ ↦ by
          cases j with
          | zero => simpa using hasDerivAt_const s (1 : ℂ)
          | succ j =>
            simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
            refine ((hlin.pow (j + 1)).div_const _).congr_deriv ?_
            rw [Nat.factorial_succ]; push_cast
            field_simp [(by exact_mod_cast Nat.succ_ne_zero j : ((j : ℂ) + 1) ≠ 0)]
        have hsum : HasDerivAt (fun x : ℝ ↦
            ∑ j ∈ Finset.range (n + 1), ((x : ℂ) * Complex.I) ^ j / (j.factorial : ℂ))
            (Complex.I * ∑ j ∈ Finset.range n,
              ((s : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)) s := by
          refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
          rw [Finset.sum_range_succ']; simp [Finset.mul_sum]
        exact (hlin.cexp.sub hsum).congr_deriv (by dsimp only [R]; ring)
      have hint : ∫ s in (0 : ℝ)..t, Complex.I * R n s = R (n + 1) t := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
          ((by dsimp only [R]; fun_prop : Continuous fun s : ℝ ↦ Complex.I * R n s)
            |>.intervalIntegrable 0 t), h0, sub_zero]
      calc ‖R (n + 1) t‖ = ‖∫ s in (0 : ℝ)..t, Complex.I * R n s‖ := by rw [hint]
        _ ≤ ∫ s in (0 : ℝ)..t, s ^ n / (n.factorial : ℝ) :=
            intervalIntegral.norm_integral_le_of_norm_le ht (ae_of_all _ fun s hs ↦ by
              rw [norm_mul, Complex.norm_I, one_mul]; exact ih s hs.1.le)
              ((by fun_prop : Continuous fun s : ℝ ↦
                s ^ n / (n.factorial : ℝ)).intervalIntegrable 0 t)
        _ = t ^ (n + 1) / ((n + 1).factorial : ℝ) := by
            rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero n),
              sub_zero, Nat.factorial_succ]; push_cast
            field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n),
              Nat.cast_ne_zero.mpr n.factorial_ne_zero]
  rcases le_total 0 u with hu | hu
  · simpa [abs_of_nonneg hu] using hnonneg m u hu
  · have harg : starRingEnd ℂ (((-u : ℝ) : ℂ) * Complex.I) = (u : ℂ) * Complex.I := by simp
    have hconj : R m u = starRingEnd ℂ (R m (-u)) := by
      dsimp only [R]; rw [map_sub, ← Complex.exp_conj, harg, map_sum]
      simp only [map_div₀, map_pow, map_natCast, harg]
    calc ‖R m u‖ = ‖R m (-u)‖ := by rw [hconj, Complex.norm_conj]
      _ ≤ (-u) ^ m / (m.factorial : ℝ) := hnonneg m (-u) (neg_nonneg.mpr hu)
      _ = |u| ^ m / (m.factorial : ℝ) := by rw [abs_of_nonpos hu]

private lemma norm_log_one_add_sub_quad_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 + z) - (z - z ^ 2 / 2)‖ ≤ ‖z‖ ^ 3 := by
  have hz1 : ‖z‖ < 1 := lt_of_le_of_lt hz (by norm_num)
  have h := Complex.norm_log_sub_logTaylor_le 2 hz1
  have hlt : Complex.logTaylor (2 + 1) z = z - z ^ 2 / 2 := by
    simp only [Complex.logTaylor, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, Nat.cast_zero, div_zero, pow_one, Nat.cast_one, div_one, Nat.cast_ofNat]
    ring
  rw [hlt, show (2 + 1 : ℕ) = 3 by rfl] at h
  have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (sub_pos.mpr hz1) two_pos]; linarith
  have hle : ‖z‖ ^ 3 * (1 - ‖z‖)⁻¹ / ((2 : ℝ) + 1) ≤ ‖z‖ ^ 3 := by
    have h3 : 0 ≤ ‖z‖ ^ 3 := pow_nonneg (norm_nonneg z) 3
    have hm := mul_le_mul_of_nonneg_left hinv h3
    linarith
  exact h.trans (by simpa using hle)

private lemma complex_exp_perturbation_bound (a α : ℝ) {E : ℂ} (hE : ‖E‖ ≤ 1) :
    |(Complex.exp (-(a : ℂ) - (α : ℂ) * Complex.I + E)).re - Real.exp (-a)| ≤
      Real.exp (-a) * (α ^ 2 / 2 + 2 * ‖E‖) := by
  have hsplit : Complex.exp (-(a : ℂ) - (α : ℂ) * Complex.I + E) - (Real.exp (-a) : ℂ) =
      (Real.exp (-a) : ℂ) *
        ((Complex.exp (-((α : ℂ) * Complex.I)) - 1) +
          Complex.exp (-((α : ℂ) * Complex.I)) * (Complex.exp E - 1)) := by
    rw [show -(a : ℂ) - (α : ℂ) * Complex.I + E =
        (-(a : ℂ)) + (-((α : ℂ) * Complex.I) + E) by ring,
      Complex.exp_add, Complex.exp_add, Complex.ofReal_exp, Complex.ofReal_neg]; ring
  have hre_sub : (Complex.exp (-(a : ℂ) - (α : ℂ) * Complex.I + E)).re - Real.exp (-a) =
      Real.exp (-a) *
        ((Real.cos α - 1) + (Complex.exp (-((α : ℂ) * Complex.I)) * (Complex.exp E - 1)).re) := by
    have hcos_eq : (Complex.exp (-((α : ℂ) * Complex.I))).re = Real.cos α := by
      rw [show -((α : ℂ) * Complex.I) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have hr := congrArg Complex.re hsplit
    rw [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.add_re, Complex.sub_re, Complex.one_re, hcos_eq] at hr
    exact hr
  have hcos : |Real.cos α - 1| ≤ α ^ 2 / 2 :=
    abs_le.mpr ⟨by linarith [Real.one_sub_sq_div_two_le_cos (x := α)],
      by linarith [Real.cos_le_one α, sq_nonneg α]⟩
  have he : |(Complex.exp (-((α : ℂ) * Complex.I)) * (Complex.exp E - 1)).re| ≤ 2 * ‖E‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, show -((α : ℂ) * Complex.I) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    exact Complex.norm_exp_sub_one_le hE
  have hsum : |(Real.cos α - 1) +
      (Complex.exp (-((α : ℂ) * Complex.I)) * (Complex.exp E - 1)).re| ≤ α ^ 2 / 2 + 2 * ‖E‖ := by
    have htri := abs_add_le (Real.cos α - 1)
      (Complex.exp (-((α : ℂ) * Complex.I)) * (Complex.exp E - 1)).re
    linarith only [htri, hcos, he]
  rw [hre_sub, abs_mul, abs_of_pos (Real.exp_pos (-a))]
  exact mul_le_mul_of_nonneg_left hsum (Real.exp_pos (-a)).le

private lemma ztp_third_abs_moment_le {r : ℝ≥0} (hr : r ≠ 0) :
    let μ := ProbabilityTheory.ztpMean (r : ℝ)
    let v := ProbabilityTheory.ztpVar (r : ℝ)
    ((r : ℝ) ≤ 1 →
      ∫ k : ℕ, |((k : ℝ) - μ)| ^ 3 ∂(ProbabilityTheory.ztPoissonMeasure r) ≤ 322 * v) ∧
    (1 ≤ (r : ℝ) →
      ∫ k : ℕ, |((k : ℝ) - μ)| ^ 3 ∂(ProbabilityTheory.ztPoissonMeasure r) ≤
        1282 * v * Real.sqrt v) := by
  dsimp only; set μ := ProbabilityTheory.ztpMean (r : ℝ); set ω := (r : ℝ)
  set v := ProbabilityTheory.ztpVar ω
  have hω_pos : 0 < ω := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
  have hv_pos : 0 < v := lt_of_lt_of_le (by positivity) (ProbabilityTheory.ztpVar_ge_sixth hω_pos)
  have hv_le := ProbabilityTheory.ztpVar_le_self hω_pos.le
  have hi2 := ProbabilityTheory.integrable_ztPoissonMeasure_sub_mean_pow r 2
  have hi4 := ProbabilityTheory.integrable_ztPoissonMeasure_sub_mean_pow r 4
  have hi3 : Integrable (fun k : ℕ ↦ |(k : ℝ) - μ| ^ 3) (ProbabilityTheory.ztPoissonMeasure r) :=
    (hi2.add hi4).mono' (Measurable.of_discrete).aestronglyMeasurable
      (ae_of_all _ fun k ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        change |(k : ℝ) - μ| ^ 3 ≤ ((k : ℝ) - μ) ^ 2 + ((k : ℝ) - μ) ^ 4
        have hsq : |(k : ℝ) - μ| ^ 4 = ((k : ℝ) - μ) ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
        nlinarith [sq_nonneg (|(k : ℝ) - μ| - 1), sq_abs ((k : ℝ) - μ), hsq])
  obtain ⟨_, hm2, _, _, _⟩ := ProbabilityTheory.ztp_centered_moments_eval hr
  obtain ⟨_, hk4_bd⟩ := ProbabilityTheory.ztp_kappa3_kappa4_bounds hr
  have h4_bd : ∫ k : ℕ, ((k : ℝ) - μ) ^ 4 ∂(ProbabilityTheory.ztPoissonMeasure r) ≤
      3 * v ^ 2 + 640 * v := by linarith [(abs_le.mp hk4_bd).2]
  constructor
  · intro hω1
    have hm := integral_mono (hi3.const_mul 2) (hi2.add hi4) fun k ↦ by
      change 2 * |(k : ℝ) - μ| ^ 3 ≤ ((k : ℝ) - μ) ^ 2 + ((k : ℝ) - μ) ^ 4
      have hsq : |(k : ℝ) - μ| ^ 4 = ((k : ℝ) - μ) ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      nlinarith [sq_nonneg (|(k : ℝ) - μ| - |(k : ℝ) - μ| ^ 2), sq_abs ((k : ℝ) - μ), hsq]
    rw [integral_const_mul, integral_add' hi2 hi4, hm2] at hm
    have hv2 : v ^ 2 ≤ v := by nlinarith [hv_pos, hv_le]
    linarith
  · intro hω1; have _ := ProbabilityTheory.ztpVar_ge_quarter_of_one_le hω1
    have hm := integral_mono (hi3.const_mul (2 * Real.sqrt v))
      ((hi2.const_mul v).add hi4) fun k ↦ by
        change 2 * Real.sqrt v * |(k : ℝ) - μ| ^ 3 ≤ v * ((k : ℝ) - μ) ^ 2 + ((k : ℝ) - μ) ^ 4
        have hsq : |(k : ℝ) - μ| ^ 4 = ((k : ℝ) - μ) ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
        nlinarith [sq_nonneg (Real.sqrt v * |(k : ℝ) - μ| - |(k : ℝ) - μ| ^ 2),
          Real.sq_sqrt hv_pos.le, sq_abs ((k : ℝ) - μ), hsq]
    rw [integral_const_mul, integral_add' (hi2.const_mul v) hi4, integral_const_mul, hm2] at hm
    have hsum_le : v * v + ∫ k : ℕ, ((k : ℝ) - μ) ^ 4 ∂(ProbabilityTheory.ztPoissonMeasure r) ≤
        2564 * v ^ 2 := by nlinarith
    have hsq_pos := Real.sqrt_pos.mpr hv_pos
    calc ∫ k : ℕ, |(k : ℝ) - μ| ^ 3 ∂(ProbabilityTheory.ztPoissonMeasure r)
        ≤ (2564 * v ^ 2) / (2 * Real.sqrt v) := (le_div_iff₀' (by positivity)).mpr (by linarith)
      _ = 1282 * v * Real.sqrt v := by
          have := Real.mul_self_sqrt hv_pos.le; field_simp [hsq_pos.ne']; linarith

private lemma centered_charFun_sub_taylor_le (r : ℝ≥0) (θ : ℝ) (m : ℕ) :
    ‖Complex.exp (-((ProbabilityTheory.ztpMean (r : ℝ) : ℂ) * θ * Complex.I)) *
        ProbabilityTheory.ztpCharFun r θ -
      ∑ j ∈ Finset.range m,
        (((∫ k : ℕ, ((k : ℝ) - ProbabilityTheory.ztpMean (r : ℝ)) ^ j
          ∂(ProbabilityTheory.ztPoissonMeasure r) : ℝ) : ℂ) *
          ((θ : ℂ) * Complex.I) ^ j / (j.factorial : ℂ))‖ ≤
      (∫ k : ℕ, |(k : ℝ) - ProbabilityTheory.ztpMean (r : ℝ)| ^ m
        ∂(ProbabilityTheory.ztPoissonMeasure r)) * |θ| ^ m / (m.factorial : ℝ) := by
  set μ := ProbabilityTheory.ztpMean (r : ℝ)
  have hf_int : Integrable (fun k : ℕ ↦ Complex.exp ((((k : ℝ) - μ) * θ : ℝ) * Complex.I))
      (ProbabilityTheory.ztPoissonMeasure r) :=
    Integrable.of_bound (Measurable.of_discrete).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  let g : ℕ → ℕ → ℂ := fun j k ↦
    ((((k : ℝ) - μ) ^ j : ℝ) : ℂ) * (((θ : ℂ) * Complex.I) ^ j / (j.factorial : ℂ))
  have hg_int : ∀ j ∈ Finset.range m,
      Integrable (g j) (ProbabilityTheory.ztPoissonMeasure r) := fun j _ ↦
    ((ProbabilityTheory.integrable_ztPoissonMeasure_sub_mean_pow r j).ofReal).mul_const _
  have hsum_int : Integrable (fun k : ℕ ↦ ∑ j ∈ Finset.range m, g j k)
      (ProbabilityTheory.ztPoissonMeasure r) := integrable_finsetSum _ hg_int
  have hsum_eval : ∫ k : ℕ, ∑ j ∈ Finset.range m, g j k ∂(ProbabilityTheory.ztPoissonMeasure r) =
      ∑ j ∈ Finset.range m,
        (((∫ k : ℕ, ((k : ℝ) - μ) ^ j ∂(ProbabilityTheory.ztPoissonMeasure r) : ℝ) : ℂ) *
          ((θ : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)) := by
    rw [integral_finsetSum _ hg_int]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [g]
    have hre_int := Complex.ofRealCLM.integral_comp_comm
      (ProbabilityTheory.integrable_ztPoissonMeasure_sub_mean_pow r j)
    simp only [Complex.ofRealCLM_apply] at hre_int
    rw [integral_mul_const, hre_int, mul_div_assoc]
  have hi_abs : Integrable (fun k : ℕ ↦ |(k : ℝ) - μ| ^ m)
      (ProbabilityTheory.ztPoissonMeasure r) := by
    rcases Nat.even_or_odd m with hm | hm
    · exact (ProbabilityTheory.integrable_ztPoissonMeasure_sub_mean_pow r m).congr
        (ae_of_all _ fun k ↦ by
          dsimp only
          obtain ⟨q, hq⟩ := hm
          rw [hq, ← two_mul, pow_mul, pow_mul, sq_abs])
    · refine ((ProbabilityTheory.integrable_ztPoissonMeasure_sub_mean_pow r (m + 1)).add
        (integrable_const 1)).mono' (Measurable.of_discrete).aestronglyMeasurable
        (ae_of_all _ fun k ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      change |(k : ℝ) - μ| ^ m ≤ ((k : ℝ) - μ) ^ (m + 1) + 1
      have h_even : ((k : ℝ) - μ) ^ (m + 1) = |(k : ℝ) - μ| ^ (m + 1) := by
        obtain ⟨q, hq⟩ := hm; rw [show m + 1 = 2 * (q + 1) by omega, pow_mul, pow_mul, sq_abs]
      rw [h_even]
      by_cases h1 : |(k : ℝ) - μ| ≤ 1
      · linarith [pow_le_one₀ (abs_nonneg _) h1 (n := m),
          pow_nonneg (abs_nonneg ((k : ℝ) - μ)) (m + 1)]
      · push Not at h1
        have hp : |(k : ℝ) - μ| ^ m ≤ |(k : ℝ) - μ| ^ (m + 1) := by
          rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) h1.le
        linarith
  rw [ProbabilityTheory.centered_ztpCharFun_eq_integral r θ, ← hsum_eval, ← integral_sub hf_int
    hsum_int]
  calc ‖∫ k : ℕ, _ ∂(ProbabilityTheory.ztPoissonMeasure r)‖
      ≤ ∫ k : ℕ, (|θ| ^ m / (m.factorial : ℝ)) * |(k : ℝ) - μ| ^ m
          ∂(ProbabilityTheory.ztPoissonMeasure r) :=
        norm_integral_le_of_norm_le (hi_abs.const_mul _) (ae_of_all _ fun k ↦ by
          have hpt : ∑ j ∈ Finset.range m, g j k =
              ∑ j ∈ Finset.range m, (((((k : ℝ) - μ) * θ : ℝ) : ℂ) * Complex.I) ^ j /
                (j.factorial : ℂ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp only [g]
            push_cast
            rw [mul_div_assoc', ← mul_pow]
            congr 1; congr 1; ring
          have hrem := norm_exp_I_mul_sub_sum_le (((k : ℝ) - μ) * θ) m
          rw [← hpt] at hrem
          exact hrem.trans_eq (by rw [abs_mul, mul_pow]; ring))
    _ = (∫ k : ℕ, |(k : ℝ) - μ| ^ m ∂(ProbabilityTheory.ztPoissonMeasure r)) *
          |θ| ^ m / (m.factorial : ℝ) := by
        rw [integral_const_mul]; ring

private lemma centered_charFun_taylor2_le {r : ℝ≥0} (hr : r ≠ 0) (θ : ℝ) :
    ‖Complex.exp (-((ProbabilityTheory.ztpMean (r : ℝ) : ℂ) * θ * Complex.I)) *
        ProbabilityTheory.ztpCharFun r θ - 1‖ ≤
      ProbabilityTheory.ztpVar (r : ℝ) * θ ^ 2 / 2 := by
  have h := centered_charFun_sub_taylor_le r θ 2
  obtain ⟨hm1, hm2, _, _, _⟩ := ProbabilityTheory.ztp_centered_moments_eval hr
  have hT : ∑ j ∈ Finset.range 2,
      (((∫ k : ℕ, ((k : ℝ) - ProbabilityTheory.ztpMean (r : ℝ)) ^ j
        ∂(ProbabilityTheory.ztPoissonMeasure r) : ℝ) : ℂ) *
        ((θ : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)) = (1 : ℂ) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [hm1]
  have h2 : ∫ k : ℕ, |(k : ℝ) - ProbabilityTheory.ztpMean (r : ℝ)| ^ 2
      ∂(ProbabilityTheory.ztPoissonMeasure r) = ProbabilityTheory.ztpVar (r : ℝ) := by
    simpa [sq_abs] using hm2
  rw [hT, h2, Nat.factorial_two, Nat.cast_ofNat, sq_abs] at h; exact h

private lemma centered_charFun_taylor3_le {r : ℝ≥0} (hr : r ≠ 0) (θ : ℝ) :
    ‖Complex.exp (-((ProbabilityTheory.ztpMean (r : ℝ) : ℂ) * θ * Complex.I)) *
        ProbabilityTheory.ztpCharFun r θ -
        ((1 : ℂ) - ((ProbabilityTheory.ztpVar (r : ℝ) * θ ^ 2 / 2 : ℝ) : ℂ))‖ ≤
      (∫ k : ℕ, |(k : ℝ) - ProbabilityTheory.ztpMean (r : ℝ)| ^ 3
        ∂(ProbabilityTheory.ztPoissonMeasure r)) * |θ| ^ 3 / 6 := by
  have h := centered_charFun_sub_taylor_le r θ 3
  obtain ⟨hm1, hm2, _, _, _⟩ := ProbabilityTheory.ztp_centered_moments_eval hr
  have hT : ∑ j ∈ Finset.range 3,
      (((∫ k : ℕ, ((k : ℝ) - ProbabilityTheory.ztpMean (r : ℝ)) ^ j
        ∂(ProbabilityTheory.ztPoissonMeasure r) : ℝ) : ℂ) *
        ((θ : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)) =
      (1 : ℂ) - ((ProbabilityTheory.ztpVar (r : ℝ) * θ ^ 2 / 2 : ℝ) : ℂ) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, integral_const, probReal_univ,
      smul_eq_mul, mul_one, Complex.ofReal_one, pow_one, Nat.factorial_one, hm1,
      Complex.ofReal_zero, zero_mul, add_zero, Nat.factorial_two, Nat.cast_ofNat, hm2]
    rw [mul_pow, Complex.I_sq]; push_cast; ring
  rw [hT, show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial]] at h; exact h

private lemma centered_charFun_taylor5_le {r : ℝ≥0} (hr : r ≠ 0) (θ : ℝ) :
    let μ := ProbabilityTheory.ztpMean (r : ℝ)
    let v := ProbabilityTheory.ztpVar (r : ℝ)
    let μ₃ := ∫ k : ℕ, ((k : ℝ) - μ) ^ 3 ∂(ProbabilityTheory.ztPoissonMeasure r)
    let μ₄ := ∫ k : ℕ, ((k : ℝ) - μ) ^ 4 ∂(ProbabilityTheory.ztPoissonMeasure r)
    ‖Complex.exp (-((μ : ℂ) * θ * Complex.I)) * ProbabilityTheory.ztpCharFun r θ -
        (1 - ((v * θ ^ 2 / 2 : ℝ) : ℂ) - ((μ₃ * θ ^ 3 / 6 : ℝ) : ℂ) * Complex.I +
          ((μ₄ * θ ^ 4 / 24 : ℝ) : ℂ))‖ ≤
      (∫ k : ℕ, |(k : ℝ) - μ| ^ 5 ∂(ProbabilityTheory.ztPoissonMeasure r)) * |θ| ^ 5 / 120 := by
  dsimp only; have h := centered_charFun_sub_taylor_le r θ 5
  obtain ⟨hm1, hm2, _, _, _⟩ := ProbabilityTheory.ztp_centered_moments_eval hr
  have hT : ∑ j ∈ Finset.range 5,
      (((∫ k : ℕ, ((k : ℝ) - ProbabilityTheory.ztpMean (r : ℝ)) ^ j
        ∂(ProbabilityTheory.ztPoissonMeasure r) : ℝ) : ℂ) *
        ((θ : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)) =
      1 - ((ProbabilityTheory.ztpVar (r : ℝ) * θ ^ 2 / 2 : ℝ) : ℂ) -
        (((∫ k : ℕ, ((k : ℝ) - ProbabilityTheory.ztpMean (r : ℝ)) ^ 3
          ∂(ProbabilityTheory.ztPoissonMeasure r)) * θ ^ 3 / 6 : ℝ) : ℂ) * Complex.I +
        (((∫ k : ℕ, ((k : ℝ) - ProbabilityTheory.ztpMean (r : ℝ)) ^ 4
          ∂(ProbabilityTheory.ztPoissonMeasure r)) * θ ^ 4 / 24 : ℝ) : ℂ) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, integral_const, probReal_univ,
      smul_eq_mul, mul_one, Complex.ofReal_one, pow_one, Nat.factorial_one, hm1,
      Complex.ofReal_zero, zero_mul, add_zero, Nat.factorial_two, Nat.cast_ofNat, hm2]
    rw [show (Nat.factorial 3 : ℂ) = 6 by norm_num [Nat.factorial],
      show (Nat.factorial 4 : ℂ) = 24 by norm_num [Nat.factorial], mul_pow, mul_pow, mul_pow,
      Complex.I_sq, show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring,
      show Complex.I ^ 4 = 1 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; ring]
    push_cast; ring
  rw [hT, show (Nat.factorial 5 : ℝ) = 120 by norm_num [Nat.factorial]] at h; exact h

/-! ### Central-window saddle-point estimate -/

private lemma mul_sqrt_le_one_add_sq {v : ℝ} (hv : 0 ≤ v) :
    v * Real.sqrt v ≤ 1 + v ^ 2 := by
  nlinarith [sq_nonneg (Real.sqrt v - 1), sq_nonneg (v - 1), Real.sq_sqrt hv]

private lemma ztpCharFun_window_key_form {k : ℕ} {r : ℝ≥0} {σ2 μ θ α : ℝ}
    (hσ2 : 0 ≤ σ2) (E : ℂ) (hα : |α| ≤ 3 * σ2 * |θ| ^ 3) (hE1 : ‖E‖ ≤ 1)
    (hE_bd : ‖E‖ ≤ 42 / σ2 + 10 ^ 8 * σ2 * θ ^ 4 + 10 ^ 8 * σ2 ^ 2 * θ ^ 6)
    (hψ_eq : (Complex.exp (-((μ : ℂ) * θ * Complex.I)) * ProbabilityTheory.ztpCharFun r θ) ^ k =
      Complex.exp (-((σ2 / 2 * θ ^ 2 : ℝ) : ℂ) - (α : ℂ) * Complex.I + E)) :
    |(Complex.exp (-((((k : ℝ) * μ : ℝ) : ℂ) * θ * Complex.I)) *
        (ProbabilityTheory.ztpCharFun r θ) ^ k).re - Real.exp (-(σ2 / 2) * θ ^ 2)| ≤
      Real.exp (-(σ2 / 2) * θ ^ 2) *
        (84 / σ2 + 10 ^ 9 * σ2 * θ ^ 4 + 10 ^ 9 * σ2 ^ 2 * θ ^ 6) := by
  have hψ₀_pow : Complex.exp (-((((k : ℝ) * μ : ℝ) : ℂ) * θ * Complex.I)) *
      (ProbabilityTheory.ztpCharFun r θ) ^ k =
      (Complex.exp (-((μ : ℂ) * θ * Complex.I)) * ProbabilityTheory.ztpCharFun r θ) ^ k := by
    rw [mul_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
  rw [hψ₀_pow, hψ_eq]
  have hpert := complex_exp_perturbation_bound (σ2 / 2 * θ ^ 2) α hE1
  have hθ6 : (|θ| ^ 3) ^ 2 = θ ^ 6 := by
    calc (|θ| ^ 3) ^ 2 = (|θ| ^ 2) ^ 3 := by ring
      _ = (θ ^ 2) ^ 3 := by rw [sq_abs]
      _ = θ ^ 6 := by ring
  have hα2 : α ^ 2 / 2 ≤ 5 * (σ2 ^ 2 * θ ^ 6) := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hα 2
    rw [sq_abs, mul_pow, mul_pow, hθ6] at hsq
    have hnn : 0 ≤ σ2 ^ 2 * θ ^ 6 := by positivity
    linarith only [hsq, hnn]
  have hsum : α ^ 2 / 2 + 2 * ‖E‖ ≤
      84 / σ2 + 10 ^ 9 * σ2 * θ ^ 4 + 10 ^ 9 * σ2 ^ 2 * θ ^ 6 := by
    have h4 : 0 ≤ σ2 * θ ^ 4 := by positivity
    have h6 : 0 ≤ σ2 ^ 2 * θ ^ 6 := by positivity
    have hE2 : ‖E‖ ≤ 42 / σ2 + 10 ^ 8 * (σ2 * θ ^ 4) + 10 ^ 8 * (σ2 ^ 2 * θ ^ 6) := by
      simpa [mul_assoc] using hE_bd
    calc α ^ 2 / 2 + 2 * ‖E‖
        ≤ 5 * (σ2 ^ 2 * θ ^ 6) +
            2 * (42 / σ2 + 10 ^ 8 * (σ2 * θ ^ 4) + 10 ^ 8 * (σ2 ^ 2 * θ ^ 6)) := by
          linarith only [hα2, hE2]
      _ = 84 / σ2 + (2 * 10 ^ 8) * (σ2 * θ ^ 4) + (2 * 10 ^ 8 + 5) * (σ2 ^ 2 * θ ^ 6) := by ring
      _ ≤ 84 / σ2 + 10 ^ 9 * (σ2 * θ ^ 4) + 10 ^ 9 * (σ2 ^ 2 * θ ^ 6) := by gcongr <;> norm_num
      _ = 84 / σ2 + 10 ^ 9 * σ2 * θ ^ 4 + 10 ^ 9 * σ2 ^ 2 * θ ^ 6 := by ring
  rw [show -(σ2 / 2) * θ ^ 2 = -(σ2 / 2 * θ ^ 2) by ring]
  exact hpert.trans (mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le)

private lemma ztpCharFun_window_small_omega {k : ℕ} {r : ℝ≥0} {σ2 v μ ω θ t : ℝ}
    (hk : 1 ≤ k) (hr : r ≠ 0) (hω_eq : ω = (r : ℝ))
    (hv_pos : 0 < v) (hv_le : v ≤ ω) (hv_def : v = ProbabilityTheory.ztpVar (r : ℝ))
    (hμ_def : μ = ProbabilityTheory.ztpMean (r : ℝ))
    (hσ2_ge : (10 : ℝ) ^ 32 ≤ σ2) (hσ2_eq : σ2 = (k : ℝ) * v)
    (ht_ge : (10 : ℝ) ≤ t) (ht3_ge : (10 : ℝ) ^ 4 ≤ t ^ 3) (ht24 : t ^ 24 = σ2)
    (hθ2_le_δ2 : θ ^ 2 ≤ 1 / t ^ 18) (hω_log : ω ≤ 4 * Real.log σ2) :
    |(Complex.exp (-((((k : ℝ) * μ : ℝ) : ℂ) * θ * Complex.I)) *
        (ProbabilityTheory.ztpCharFun r θ) ^ k).re - Real.exp (-(σ2 / 2) * θ ^ 2)| ≤
      Real.exp (-(σ2 / 2) * θ ^ 2) *
        (84 / σ2 + 10 ^ 9 * σ2 * θ ^ 4 + 10 ^ 9 * σ2 ^ 2 * θ ^ 6) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have ht_pos : 0 < t := by linarith only [ht_ge]
  have ht1 : (1 : ℝ) ≤ t := by linarith only [ht_ge]
  have hσ2_pos : 0 < σ2 := by linarith only [hσ2_ge]
  have hlog_le : Real.log σ2 ≤ 12 * t ^ 2 := by
    have hln : Real.log (t ^ 2) ≤ t ^ 2 :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith only)
    have hσ_eq : σ2 = (t ^ 2) ^ 12 := by rw [← pow_mul, ht24]
    rw [hσ_eq, Real.log_pow]; push_cast; linarith only [hln]
  have hv_le_t2 : v ≤ 48 * t ^ 2 := by linarith only [hv_le, hω_log, hlog_le]
  have hv2_bd : v ^ 2 ≤ 2304 * t ^ 4 := by
    have h := pow_le_pow_left₀ hv_pos.le hv_le_t2 2
    linarith only [h, show (48 * t ^ 2) ^ 2 = 2304 * t ^ 4 by ring]
  have ht4_le : t ^ 4 ≤ t ^ 16 := pow_le_pow_right₀ ht1 (by norm_num : 4 ≤ 16)
  have ht12_le : t ^ 12 ≤ t ^ 16 := pow_le_pow_right₀ ht1 (by norm_num : 12 ≤ 16)
  have ht16_le : t ^ 16 ≤ σ2 := ht24 ▸ pow_le_pow_right₀ ht1 (by norm_num : 16 ≤ 24)
  have hθ5_split : |θ| ^ 5 ≤ (1 / 2 : ℝ) * ((1 / t ^ 12) * θ ^ 4 + t ^ 12 * θ ^ 6) := by
    have h1 : 0 ≤ (t ^ 6 * |θ| ^ 3 - (1 / t ^ 6) * θ ^ 2) ^ 2 := sq_nonneg _
    have h2 : (t ^ 6 * |θ| ^ 3) ^ 2 = t ^ 12 * θ ^ 6 := by
      calc (t ^ 6 * |θ| ^ 3) ^ 2 = t ^ 12 * (|θ| ^ 2) ^ 3 := by ring
        _ = t ^ 12 * (θ ^ 2) ^ 3 := by rw [sq_abs]
        _ = t ^ 12 * θ ^ 6 := by ring
    have h3 : ((1 / t ^ 6) * θ ^ 2) ^ 2 = (1 / t ^ 12) * θ ^ 4 := by ring
    have h4 : 2 * (t ^ 6 * |θ| ^ 3) * ((1 / t ^ 6) * θ ^ 2) = 2 * |θ| ^ 5 := by
      have : |θ| ^ 3 * θ ^ 2 = |θ| ^ 5 := by rw [← sq_abs θ]; ring
      field_simp [ht_pos.ne']
      linarith only [this]
    linarith only [h1, h2, h3, h4]
  obtain ⟨h5_lo, h5_hi⟩ := ProbabilityTheory.ztp_fifth_abs_moment_le hr
  obtain ⟨h3_lo, h3_hi⟩ := ztp_third_abs_moment_le hr
  obtain ⟨hk3_bd, hk4_bd⟩ := ProbabilityTheory.ztp_kappa3_kappa4_bounds hr
  rw [← hμ_def, ← hv_def] at h5_lo h5_hi h3_lo h3_hi hk3_bd hk4_bd
  let μ₃ : ℝ := ∫ k : ℕ, ((k : ℝ) - μ) ^ 3 ∂(ProbabilityTheory.ztPoissonMeasure r)
  let μ₄ : ℝ := ∫ k : ℕ, ((k : ℝ) - μ) ^ 4 ∂(ProbabilityTheory.ztPoissonMeasure r)
  let m3abs : ℝ := ∫ k : ℕ, |(k : ℝ) - μ| ^ 3 ∂(ProbabilityTheory.ztPoissonMeasure r)
  let m5abs : ℝ := ∫ k : ℕ, |(k : ℝ) - μ| ^ 5 ∂(ProbabilityTheory.ztPoissonMeasure r)
  let κ₄ : ℝ := μ₄ - 3 * v ^ 2
  let ψ₀ : ℂ := Complex.exp (-((μ : ℂ) * θ * Complex.I)) * ProbabilityTheory.ztpCharFun r θ
  let w : ℂ := ψ₀ - 1
  have hw_bd : ‖w‖ ≤ v * θ ^ 2 / 2 := by
    have h := centered_charFun_taylor2_le hr θ
    rwa [← hμ_def, ← hv_def] at h
  have hw_half : ‖w‖ ≤ 1 / 2 := by
    have hvθ : v * θ ^ 2 ≤ 48 / t ^ 16 :=
      (mul_le_mul hv_le_t2 hθ2_le_δ2 (sq_nonneg _) (by positivity)).trans_eq
        (by field_simp [ht_pos.ne'])
    have h48 : 48 / t ^ 16 ≤ 48 / (10 : ℝ) ^ 16 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (by norm_num) ht_ge 16)
    linarith only [hw_bd, hvθ, h48]
  have h1w_ne : 1 + w ≠ 0 := fun h ↦ by
    have h0 : ‖1 + w‖ = 0 := by rw [h, norm_zero]
    have h1 : 1 - ‖w‖ ≤ ‖(1 : ℂ) + w‖ := by
      simpa [norm_one] using norm_sub_norm_le (1 : ℂ) (-w)
    linarith only [hw_half, h0, h1]
  have hψ_exp : ψ₀ ^ k = Complex.exp ((k : ℂ) * Complex.log (1 + w)) := by
    rw [show ψ₀ = 1 + w by dsimp only [w]; ring, ← Complex.exp_log h1w_ne,
      ← Complex.exp_nat_mul]
    simp [Complex.exp_log h1w_ne]
  let s₃ : ℂ := w + (v * θ ^ 2 / 2 : ℝ)
  have hs3_bd : ‖s₃‖ ≤ m3abs * |θ| ^ 3 / 6 := by
    have h := centered_charFun_taylor3_le hr θ
    rw [← hμ_def, ← hv_def] at h
    rwa [show s₃ = ψ₀ - ((1 : ℂ) - ((v * θ ^ 2 / 2 : ℝ) : ℂ)) by dsimp only [s₃, w]; ring]
  let R₅ : ℂ := ψ₀ - (1 - (v * θ ^ 2 / 2 : ℝ) -
    (μ₃ * θ ^ 3 / 6 : ℝ) * Complex.I + (μ₄ * θ ^ 4 / 24 : ℝ))
  have hR5_bd : ‖R₅‖ ≤ m5abs * |θ| ^ 5 / 120 := by
    have h := centered_charFun_taylor5_le hr θ
    dsimp only at h
    rwa [← hμ_def, ← hv_def] at h
  let α : ℝ := (k : ℝ) * μ₃ * θ ^ 3 / 6
  let E_log : ℂ := Complex.log (1 + w) - (w - w ^ 2 / 2)
  let E : ℂ := (k : ℂ) * E_log + (k : ℂ) * R₅ + (k : ℂ) * ((κ₄ * θ ^ 4 / 24 : ℝ) : ℂ) +
    (k : ℂ) * (((v * θ ^ 2 / 2 : ℝ) : ℂ) * s₃ - s₃ ^ 2 / 2)
  have hlog_eq : (k : ℂ) * Complex.log (1 + w) =
      -((σ2 / 2 * θ ^ 2 : ℝ) : ℂ) - (α : ℂ) * Complex.I + E := by
    have hw_def : w = -(v * θ ^ 2 / 2 : ℝ) - (μ₃ * θ ^ 3 / 6 : ℝ) * Complex.I +
        (((3 * v ^ 2 + κ₄) * θ ^ 4 / 24 : ℝ) : ℂ) + R₅ := by
      dsimp only [R₅, w, κ₄]; push_cast; ring
    have hw_sq : w ^ 2 / 2 = (((v ^ 2 * θ ^ 4 / 8 : ℝ) : ℂ)) -
        (((v * θ ^ 2 / 2 : ℝ) : ℂ) * s₃ - s₃ ^ 2 / 2) := by
      have hs : w = s₃ - (v * θ ^ 2 / 2 : ℝ) := by dsimp only [s₃]; ring
      rw [hs]; push_cast; ring
    have h_id : Complex.log (1 + w) = E_log + (w - w ^ 2 / 2) := by dsimp only [E_log]; ring
    rw [h_id, hw_sq, hw_def]; dsimp only [E, α]; rw [hσ2_eq]; push_cast; ring
  have hE_log_bd : ‖(k : ℂ) * E_log‖ ≤ 288 * σ2 * t ^ 16 * θ ^ 6 := by
    have h2 : ‖E_log‖ ≤ (v * θ ^ 2 / 2) ^ 3 :=
      (norm_log_one_add_sub_quad_le hw_half).trans (pow_le_pow_left₀ (norm_nonneg _) hw_bd 3)
    rw [norm_mul, Complex.norm_natCast]
    calc (k : ℝ) * ‖E_log‖ ≤ (k : ℝ) * (v * θ ^ 2 / 2) ^ 3 := by gcongr
      _ = ((k : ℝ) * v) * v ^ 2 * θ ^ 6 / 8 := by ring
      _ = σ2 * v ^ 2 * θ ^ 6 / 8 := by rw [← hσ2_eq]
      _ ≤ σ2 * (2304 * t ^ 4) * θ ^ 6 / 8 := by gcongr
      _ = 288 * σ2 * t ^ 4 * θ ^ 6 := by ring
      _ ≤ 288 * σ2 * t ^ 16 * θ ^ 6 := by gcongr
  have hE_k4_bd : ‖(k : ℂ) * ((κ₄ * θ ^ 4 / 24 : ℝ) : ℂ)‖ ≤ 27 * σ2 * θ ^ 4 := by
    rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ θ ^ 4), abs_of_pos (by norm_num : (0 : ℝ) < 24)]
    calc (k : ℝ) * (|κ₄| * θ ^ 4 / 24) ≤ (k : ℝ) * ((640 * v) * θ ^ 4 / 24) := by gcongr
      _ = (80 / 3 : ℝ) * ((k : ℝ) * v) * θ ^ 4 := by ring
      _ = (80 / 3 : ℝ) * σ2 * θ ^ 4 := by rw [← hσ2_eq]
      _ ≤ 27 * σ2 * θ ^ 4 := by gcongr; norm_num
  have hE_R5_bd : ‖(k : ℂ) * R₅‖ ≤ 2880000 * σ2 * θ ^ 4 + 2880000 * σ2 * t ^ 16 * θ ^ 6 := by
    rw [norm_mul, Complex.norm_natCast]
    have h1_t : 1 / t ^ 12 ≤ 1 := (div_le_one (pow_pos ht_pos 12)).mpr (one_le_pow₀ ht1)
    have hσ_t12 : σ2 * (1 / t ^ 12) ≤ σ2 := mul_le_of_le_one_right hσ2_pos.le h1_t
    by_cases hω1 : (r : ℝ) ≤ 1
    · calc (k : ℝ) * ‖R₅‖ ≤ (k : ℝ) * (m5abs * |θ| ^ 5 / 120) := by gcongr
        _ ≤ (k : ℝ) * ((1230 * v) * |θ| ^ 5 / 120) := by gcongr; exact h5_lo hω1
        _ = (41 / 4 : ℝ) * ((k : ℝ) * v) * |θ| ^ 5 := by ring
        _ = (41 / 4 : ℝ) * σ2 * |θ| ^ 5 := by rw [← hσ2_eq]
        _ ≤ (41 / 4 : ℝ) * σ2 * ((1 / 2 : ℝ) * ((1 / t ^ 12) * θ ^ 4 + t ^ 12 * θ ^ 6)) :=
            mul_le_mul_of_nonneg_left hθ5_split (by positivity)
        _ = (41 / 8 : ℝ) * (σ2 * (1 / t ^ 12)) * θ ^ 4 +
              (41 / 8 : ℝ) * σ2 * t ^ 12 * θ ^ 6 := by ring
        _ ≤ (41 / 8 : ℝ) * σ2 * θ ^ 4 + (41 / 8 : ℝ) * σ2 * t ^ 16 * θ ^ 6 := by gcongr
        _ ≤ 2880000 * σ2 * θ ^ 4 + 2880000 * σ2 * t ^ 16 * θ ^ 6 := by
            gcongr <;> norm_num
    · push Not at hω1
      have h412 : t ^ 4 / t ^ 12 ≤ 1 :=
        (div_le_one (pow_pos ht_pos 12)).mpr (pow_le_pow_right₀ ht1 (by norm_num : 4 ≤ 12))
      have hσ_412 : σ2 * (t ^ 4 / t ^ 12) ≤ σ2 := mul_le_of_le_one_right hσ2_pos.le h412
      calc (k : ℝ) * ‖R₅‖ ≤ (k : ℝ) * (m5abs * |θ| ^ 5 / 120) := by gcongr
        _ ≤ (k : ℝ) * ((300000 * v ^ 3) * |θ| ^ 5 / 120) := by gcongr; exact h5_hi hω1.le
        _ = 2500 * ((k : ℝ) * v) * v ^ 2 * |θ| ^ 5 := by ring
        _ = 2500 * σ2 * v ^ 2 * |θ| ^ 5 := by rw [← hσ2_eq]
        _ ≤ 2500 * σ2 * (2304 * t ^ 4) *
              ((1 / 2 : ℝ) * ((1 / t ^ 12) * θ ^ 4 + t ^ 12 * θ ^ 6)) := by gcongr
        _ = 2880000 * (σ2 * (t ^ 4 / t ^ 12)) * θ ^ 4 + 2880000 * σ2 * t ^ 16 * θ ^ 6 := by
            field_simp [ht_pos.ne']; ring
        _ ≤ 2880000 * σ2 * θ ^ 4 + 2880000 * σ2 * t ^ 16 * θ ^ 6 := by gcongr
  have hE_cross_bd : ‖(k : ℂ) * (((v * θ ^ 2 / 2 : ℝ) : ℂ) * s₃ - s₃ ^ 2 / 2)‖ ≤
      200000 * σ2 * θ ^ 4 + 60000000 * σ2 * t ^ 16 * θ ^ 6 := by
    have hs3_norm : (k : ℝ) * (v * θ ^ 2 / 2) * ‖s₃‖ + (k : ℝ) * (‖s₃‖ ^ 2 / 2) ≤
        200000 * σ2 * θ ^ 4 + 60000000 * σ2 * t ^ 16 * θ ^ 6 := by
      by_cases hω1 : (r : ℝ) ≤ 1
      · have hv1 : v ≤ 1 := hv_le.trans (hω_eq.symm ▸ hω1)
        have hs3' : ‖s₃‖ ≤ 54 * v * |θ| ^ 3 := by
          calc ‖s₃‖ ≤ m3abs * |θ| ^ 3 / 6 := hs3_bd
            _ ≤ (322 * v) * |θ| ^ 3 / 6 := by gcongr; exact h3_lo hω1
            _ = (161 / 3 : ℝ) * v * |θ| ^ 3 := by ring
            _ ≤ 54 * v * |θ| ^ 3 := by gcongr; norm_num
        have ht_a : (k : ℝ) * (v * θ ^ 2 / 2) * ‖s₃‖ ≤ 27 * σ2 * |θ| ^ 5 := by
          calc _ ≤ (k : ℝ) * (v * θ ^ 2 / 2) * (54 * v * |θ| ^ 3) := by gcongr
            _ = 27 * ((k : ℝ) * v) * v * |θ| ^ 5 := by rw [← sq_abs θ]; ring
            _ = 27 * σ2 * v * |θ| ^ 5 := by rw [← hσ2_eq]
            _ ≤ 27 * σ2 * 1 * |θ| ^ 5 := by gcongr
            _ = 27 * σ2 * |θ| ^ 5 := by ring
        have ht_b : (k : ℝ) * (‖s₃‖ ^ 2 / 2) ≤ 1458 * σ2 * t ^ 16 * θ ^ 6 := by
          have hs3_sq : ‖s₃‖ ^ 2 ≤ 2916 * v ^ 2 * θ ^ 6 := by
            have h1 := pow_le_pow_left₀ (norm_nonneg _) hs3' 2
            refine h1.trans_eq ?_
            rw [mul_pow, mul_pow, ← pow_mul, show 3 * 2 = 2 * 3 by rfl, pow_mul, sq_abs]
            ring
          have ht16_1 : (1 : ℝ) ≤ t ^ 16 := one_le_pow₀ ht1
          calc _ ≤ (k : ℝ) * (2916 * v ^ 2 * θ ^ 6 / 2) := by gcongr
            _ = 1458 * ((k : ℝ) * v) * v * θ ^ 6 := by ring
            _ = 1458 * σ2 * v * θ ^ 6 := by rw [← hσ2_eq]
            _ ≤ 1458 * σ2 * 1 * θ ^ 6 := by gcongr
            _ = 1458 * σ2 * 1 * θ ^ 6 := rfl
            _ ≤ 1458 * σ2 * t ^ 16 * θ ^ 6 := by gcongr
        have h1_t : 1 / t ^ 12 ≤ 1 := (div_le_one (pow_pos ht_pos 12)).mpr (one_le_pow₀ ht1)
        have hσ_t12 : σ2 * (1 / t ^ 12) ≤ σ2 := mul_le_of_le_one_right hσ2_pos.le h1_t
        have h1 : 27 * σ2 * |θ| ^ 5 ≤ 14 * σ2 * θ ^ 4 + 14 * σ2 * t ^ 16 * θ ^ 6 := by
          calc 27 * σ2 * |θ| ^ 5
              ≤ 27 * σ2 * ((1 / 2 : ℝ) * ((1 / t ^ 12) * θ ^ 4 + t ^ 12 * θ ^ 6)) :=
                mul_le_mul_of_nonneg_left hθ5_split (by positivity)
            _ = (27 / 2 : ℝ) * (σ2 * (1 / t ^ 12)) * θ ^ 4 +
                  (27 / 2 : ℝ) * σ2 * t ^ 12 * θ ^ 6 := by ring
            _ ≤ (27 / 2 : ℝ) * σ2 * θ ^ 4 + (27 / 2 : ℝ) * σ2 * t ^ 16 * θ ^ 6 := by gcongr
            _ ≤ 14 * σ2 * θ ^ 4 + 14 * σ2 * t ^ 16 * θ ^ 6 := by gcongr <;> norm_num
        calc (k : ℝ) * (v * θ ^ 2 / 2) * ‖s₃‖ + (k : ℝ) * (‖s₃‖ ^ 2 / 2)
            ≤ (14 * σ2 * θ ^ 4 + 14 * σ2 * t ^ 16 * θ ^ 6) + 1458 * σ2 * t ^ 16 * θ ^ 6 := by
              linarith only [ht_a, ht_b, h1]
          _ = 14 * (σ2 * θ ^ 4) + 1472 * (σ2 * t ^ 16 * θ ^ 6) := by ring
          _ ≤ 200000 * (σ2 * θ ^ 4) + 60000000 * (σ2 * t ^ 16 * θ ^ 6) := by
              gcongr <;> norm_num
          _ = 200000 * σ2 * θ ^ 4 + 60000000 * σ2 * t ^ 16 * θ ^ 6 := by ring
      · push Not at hω1
        have hs3' : ‖s₃‖ ≤ 214 * v * Real.sqrt v * |θ| ^ 3 := by
          calc ‖s₃‖ ≤ m3abs * |θ| ^ 3 / 6 := hs3_bd
            _ ≤ (1282 * v * Real.sqrt v) * |θ| ^ 3 / 6 := by gcongr; exact h3_hi hω1.le
            _ = (641 / 3 : ℝ) * v * Real.sqrt v * |θ| ^ 3 := by ring
            _ ≤ 214 * v * Real.sqrt v * |θ| ^ 3 := by gcongr; norm_num
        have hvs : v * Real.sqrt v ≤ 1 + v ^ 2 := mul_sqrt_le_one_add_sq hv_pos.le
        have ht_a : (k : ℝ) * (v * θ ^ 2 / 2) * ‖s₃‖ ≤
            107 * (1 + 2304 * t ^ 4) * σ2 * |θ| ^ 5 := by
          calc _ ≤ (k : ℝ) * (v * θ ^ 2 / 2) * (214 * v * Real.sqrt v * |θ| ^ 3) := by gcongr
            _ = 107 * (v * Real.sqrt v) * ((k : ℝ) * v) * |θ| ^ 5 := by
                rw [← sq_abs θ]; ring
            _ = 107 * (v * Real.sqrt v) * σ2 * |θ| ^ 5 := by rw [← hσ2_eq]
            _ ≤ 107 * (1 + 2304 * t ^ 4) * σ2 * |θ| ^ 5 := by
                gcongr; linarith only [hvs, hv2_bd]
        have ht_b : (k : ℝ) * (‖s₃‖ ^ 2 / 2) ≤ 53000000 * σ2 * t ^ 16 * θ ^ 6 := by
          have hs3_sq : ‖s₃‖ ^ 2 ≤ 45796 * v ^ 3 * θ ^ 6 := by
            have h1 := pow_le_pow_left₀ (norm_nonneg _) hs3' 2
            have hsqv : (v * Real.sqrt v) ^ 2 = v ^ 3 := by
              rw [mul_pow, Real.sq_sqrt hv_pos.le]; ring
            calc ‖s₃‖ ^ 2 ≤ (214 * (v * Real.sqrt v) * |θ| ^ 3) ^ 2 := by
                  simpa [mul_assoc] using h1
              _ = 45796 * v ^ 3 * θ ^ 6 := by
                  rw [mul_pow, mul_pow, hsqv, ← pow_mul, show 3 * 2 = 2 * 3 by rfl, pow_mul,
                    sq_abs]; ring_nf
          calc _ ≤ (k : ℝ) * (45796 * v ^ 3 * θ ^ 6 / 2) := by gcongr
            _ = 22898 * v ^ 2 * ((k : ℝ) * v) * θ ^ 6 := by ring
            _ = 22898 * v ^ 2 * σ2 * θ ^ 6 := by rw [← hσ2_eq]
            _ ≤ 22898 * (2304 * t ^ 4) * σ2 * θ ^ 6 := by gcongr
            _ = 52756992 * σ2 * t ^ 4 * θ ^ 6 := by ring
            _ ≤ 53000000 * σ2 * t ^ 16 * θ ^ 6 := by gcongr; norm_num
        have h412 : (1 + 2304 * t ^ 4) / t ^ 12 ≤ 2305 := by
          rw [div_le_iff₀ (pow_pos ht_pos 12)]
          have h12 : 1 ≤ t ^ 12 := one_le_pow₀ ht1
          have h412' : t ^ 4 ≤ t ^ 12 := pow_le_pow_right₀ ht1 (by norm_num : 4 ≤ 12)
          nlinarith only [h12, h412']
        have ht16' : (1 + 2304 * t ^ 4) * t ^ 12 ≤ 2305 * t ^ 16 := by
          have h16 : t ^ 4 * t ^ 12 = t ^ 16 := by ring
          nlinarith only [ht12_le, h16]
        have h_a5 : 107 * (1 + 2304 * t ^ 4) * σ2 * |θ| ^ 5 ≤
            200000 * σ2 * θ ^ 4 + 200000 * σ2 * t ^ 16 * θ ^ 6 := by
          calc 107 * (1 + 2304 * t ^ 4) * σ2 * |θ| ^ 5
              ≤ 107 * (1 + 2304 * t ^ 4) * σ2 *
                  ((1 / 2 : ℝ) * ((1 / t ^ 12) * θ ^ 4 + t ^ 12 * θ ^ 6)) :=
                mul_le_mul_of_nonneg_left hθ5_split (by positivity)
            _ = (107 / 2 : ℝ) * ((1 + 2304 * t ^ 4) / t ^ 12) * σ2 * θ ^ 4 +
                  (107 / 2 : ℝ) * ((1 + 2304 * t ^ 4) * t ^ 12) * σ2 * θ ^ 6 := by
                field_simp [ht_pos.ne']
            _ ≤ (107 / 2 : ℝ) * 2305 * σ2 * θ ^ 4 +
                  (107 / 2 : ℝ) * (2305 * t ^ 16) * σ2 * θ ^ 6 := by gcongr
            _ = (107 * 2305 / 2 : ℝ) * (σ2 * θ ^ 4) +
                  (107 * 2305 / 2 : ℝ) * (σ2 * t ^ 16 * θ ^ 6) := by ring
            _ ≤ 200000 * (σ2 * θ ^ 4) + 200000 * (σ2 * t ^ 16 * θ ^ 6) := by
                gcongr <;> norm_num
            _ = 200000 * σ2 * θ ^ 4 + 200000 * σ2 * t ^ 16 * θ ^ 6 := by ring
        have hsum_bd : (k : ℝ) * (v * θ ^ 2 / 2) * ‖s₃‖ + (k : ℝ) * (‖s₃‖ ^ 2 / 2) ≤
            200000 * σ2 * θ ^ 4 + 53200000 * σ2 * t ^ 16 * θ ^ 6 := by
          linarith only [ht_a, h_a5, ht_b]
        linarith only [hsum_bd, show (0 : ℝ) ≤ σ2 * t ^ 16 * θ ^ 6 by positivity]
    calc ‖(k : ℂ) * (((v * θ ^ 2 / 2 : ℝ) : ℂ) * s₃ - s₃ ^ 2 / 2)‖
        = (k : ℝ) * ‖((v * θ ^ 2 / 2 : ℝ) : ℂ) * s₃ - s₃ ^ 2 / 2‖ := by
            rw [norm_mul, Complex.norm_natCast]
      _ ≤ (k : ℝ) * (‖((v * θ ^ 2 / 2 : ℝ) : ℂ) * s₃‖ + ‖s₃ ^ 2 / 2‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) hk_pos.le
      _ = (k : ℝ) * (v * θ ^ 2 / 2) * ‖s₃‖ + (k : ℝ) * (‖s₃‖ ^ 2 / 2) := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
              norm_div, norm_pow, Complex.norm_ofNat]; ring
      _ ≤ _ := hs3_norm
  have hE_tight : ‖E‖ ≤ 10 ^ 8 * σ2 * θ ^ 4 + 10 ^ 8 * σ2 * t ^ 16 * θ ^ 6 := by
    have htri : ‖E‖ ≤ ‖(k : ℂ) * E_log‖ + ‖(k : ℂ) * R₅‖ +
        ‖(k : ℂ) * ((κ₄ * θ ^ 4 / 24 : ℝ) : ℂ)‖ +
        ‖(k : ℂ) * (((v * θ ^ 2 / 2 : ℝ) : ℂ) * s₃ - s₃ ^ 2 / 2)‖ := by
      have ha := norm_add_le
        ((k : ℂ) * E_log + (k : ℂ) * R₅ + (k : ℂ) * ((κ₄ * θ ^ 4 / 24 : ℝ) : ℂ))
        ((k : ℂ) * (((v * θ ^ 2 / 2 : ℝ) : ℂ) * s₃ - s₃ ^ 2 / 2))
      have hb := norm_add_le ((k : ℂ) * E_log + (k : ℂ) * R₅)
        ((k : ℂ) * ((κ₄ * θ ^ 4 / 24 : ℝ) : ℂ))
      have hc := norm_add_le ((k : ℂ) * E_log) ((k : ℂ) * R₅)
      dsimp only [E]; linarith only [ha, hb, hc]
    calc ‖E‖ ≤ 288 * σ2 * t ^ 16 * θ ^ 6 +
          (2880000 * σ2 * θ ^ 4 + 2880000 * σ2 * t ^ 16 * θ ^ 6) +
          27 * σ2 * θ ^ 4 + (200000 * σ2 * θ ^ 4 + 60000000 * σ2 * t ^ 16 * θ ^ 6) := by
          linarith only [htri, hE_log_bd, hE_R5_bd, hE_k4_bd, hE_cross_bd]
      _ = 3080027 * (σ2 * θ ^ 4) + 62880288 * (σ2 * t ^ 16 * θ ^ 6) := by ring
      _ ≤ 10 ^ 8 * (σ2 * θ ^ 4) + 10 ^ 8 * (σ2 * t ^ 16 * θ ^ 6) := by gcongr <;> norm_num
      _ = 10 ^ 8 * σ2 * θ ^ 4 + 10 ^ 8 * σ2 * t ^ 16 * θ ^ 6 := by ring
  have hE1 : ‖E‖ ≤ 1 := by
    have h4_bd : σ2 * θ ^ 4 ≤ 1 / 10 ^ 16 := by
      have h := pow_le_pow_left₀ (sq_nonneg θ) hθ2_le_δ2 2
      rw [← pow_mul, div_pow, one_pow, ← pow_mul] at h
      have h_t12 : 1 / t ^ 12 ≤ 1 / 10 ^ 16 := by
        rw [show t ^ 12 = (t ^ 3) ^ 4 by ring, show (10 : ℝ) ^ 16 = (10 ^ 4) ^ 4 by norm_num]
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) ht3_ge 4)
      calc σ2 * θ ^ 4 ≤ t ^ 24 * (1 / t ^ 36) := by rw [← ht24]; gcongr
        _ = 1 / t ^ 12 := by field_simp [ht_pos.ne']
        _ ≤ 1 / 10 ^ 16 := h_t12
    have h6 : σ2 * t ^ 16 * θ ^ 6 ≤ 1 / 10 ^ 16 := by
      have h := pow_le_pow_left₀ (sq_nonneg θ) hθ2_le_δ2 3
      rw [← pow_mul, div_pow, one_pow, ← pow_mul] at h
      have ht14 : 1 / t ^ 14 ≤ 1 / t ^ 12 := one_div_le_one_div_of_le (pow_pos ht_pos 12)
        (pow_le_pow_right₀ ht1 (by norm_num : 12 ≤ 14))
      have h_t12 : 1 / t ^ 12 ≤ 1 / 10 ^ 16 := by
        rw [show t ^ 12 = (t ^ 3) ^ 4 by ring, show (10 : ℝ) ^ 16 = (10 ^ 4) ^ 4 by norm_num]
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) ht3_ge 4)
      calc σ2 * t ^ 16 * θ ^ 6 ≤ t ^ 24 * t ^ 16 * (1 / t ^ 54) := by rw [← ht24]; gcongr
        _ = 1 / t ^ 14 := by field_simp [ht_pos.ne']
        _ ≤ 1 / 10 ^ 16 := ht14.trans h_t12
    calc ‖E‖ ≤ 10 ^ 8 * (σ2 * θ ^ 4) + 10 ^ 8 * (σ2 * t ^ 16 * θ ^ 6) := by
          linarith only [hE_tight]
      _ ≤ 10 ^ 8 * (1 / 10 ^ 16) + 10 ^ 8 * (1 / 10 ^ 16) := by gcongr
      _ ≤ 1 := by norm_num
  have hE_tot : ‖E‖ ≤ 42 / σ2 + 10 ^ 8 * σ2 * θ ^ 4 + 10 ^ 8 * σ2 ^ 2 * θ ^ 6 := by
    have h1 : 10 ^ 8 * σ2 * t ^ 16 * θ ^ 6 ≤ 10 ^ 8 * σ2 ^ 2 * θ ^ 6 := by
      calc 10 ^ 8 * σ2 * t ^ 16 * θ ^ 6 ≤ 10 ^ 8 * σ2 * σ2 * θ ^ 6 := by gcongr
        _ = 10 ^ 8 * σ2 ^ 2 * θ ^ 6 := by ring
    have h42 : 0 ≤ 42 / σ2 := by positivity
    linarith only [hE_tight, h1, h42]
  have hα_bd : |α| ≤ 3 * σ2 * |θ| ^ 3 := by
    have h1 : |α| = (k : ℝ) * |μ₃| * |θ| ^ 3 / 6 := by
      dsimp only [α]; rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hk_pos.le,
        abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_pow]
    calc |α| ≤ (k : ℝ) * (17 * v) * |θ| ^ 3 / 6 := by rw [h1]; gcongr
      _ = (17 / 6 : ℝ) * ((k : ℝ) * v) * |θ| ^ 3 := by ring
      _ = (17 / 6 : ℝ) * σ2 * |θ| ^ 3 := by rw [← hσ2_eq]
      _ ≤ 3 * σ2 * |θ| ^ 3 := by gcongr; norm_num
  exact ztpCharFun_window_key_form hσ2_pos.le E hα_bd hE1 hE_tot (by rw [hψ_exp, hlog_eq])

private lemma ztpCharFun_window_large_omega {k : ℕ} {r : ℝ≥0} {σ2 v μ ω θ t : ℝ}
    (hk : 1 ≤ k) (hr : r ≠ 0) (hω_pos : 0 < ω) (hω_eq : ω = (r : ℝ))
    (hv_le : v ≤ ω) (hv_def : v = ProbabilityTheory.ztpVar (r : ℝ))
    (hμ_def : μ = ProbabilityTheory.ztpMean (r : ℝ))
    (hσ2_ge : (10 : ℝ) ^ 32 ≤ σ2) (hσ2_eq : σ2 = (k : ℝ) * v)
    (ht3_ge : (10 : ℝ) ^ 4 ≤ t ^ 3) (ht24 : t ^ 24 = σ2)
    (hθ1 : |θ| ≤ 1) (hθ2_le_δ2 : θ ^ 2 ≤ 1 / t ^ 18) (hω_gt : 4 * Real.log σ2 < ω) :
    |(Complex.exp (-((((k : ℝ) * μ : ℝ) : ℂ) * θ * Complex.I)) *
        (ProbabilityTheory.ztpCharFun r θ) ^ k).re - Real.exp (-(σ2 / 2) * θ ^ 2)| ≤
      Real.exp (-(σ2 / 2) * θ ^ 2) *
        (84 / σ2 + 10 ^ 9 * σ2 * θ ^ 4 + 10 ^ 9 * σ2 ^ 2 * θ ^ 6) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have ht_pos : 0 < t := by
    by_contra hle; push Not at hle
    have : t ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hle
    linarith only [ht3_ge, this]
  have hσ2_pos : 0 < σ2 := by linarith only [hσ2_ge]
  have hlog10 : 2 < Real.log 10 := by
    rw [Real.log_ten_eq]; linarith only [Real.log_two_gt_d9, Real.log_five_gt_d9]
  have hlogσ : 64 ≤ Real.log σ2 := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < 10 ^ 32) hσ2_ge
    rw [Real.log_pow] at h; push_cast at h; linarith only [h, hlog10]
  have hω10 : 10 ≤ ω := by linarith only [hω_gt, hlogσ]
  have hv_half : ω / 2 ≤ v := by
    have h := ProbabilityTheory.ztpVar_ge_half_of_ten_le (hω_eq ▸ hω10)
    rwa [← hv_def, ← hω_eq] at h
  have hk_le_σ2 : (k : ℝ) ≤ σ2 := by
    have hv5 : 1 ≤ v := by linarith only [hv_half, hω10]
    calc (k : ℝ) ≤ (k : ℝ) * v := le_mul_of_one_le_right hk_pos.le hv5
      _ = σ2 := hσ2_eq.symm
  have hexp_neg : Real.exp (-ω) ≤ 1 / σ2 ^ 4 := by
    have h1 : σ2 ^ 4 ≤ Real.exp ω := by
      rw [← Real.exp_log hσ2_pos, ← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by push_cast; linarith only [hω_gt])
    rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by positivity) h1
  have hexp_half : Real.exp (-(ω / 2)) ≤ 1 / σ2 ^ 2 := by
    refine (sq_le_sq₀ (Real.exp_pos _).le (by positivity)).mp ?_
    rw [← Real.exp_nat_mul, show (2 : ℕ) * -(ω / 2) = -ω by push_cast; ring, div_pow, one_pow,
      ← pow_mul]
    exact hexp_neg
  have h1e_ge : 1 / 2 ≤ 1 - Real.exp (-ω) := by
    have hσ4 : (2 : ℝ) ≤ σ2 ^ 4 := by
      have h2 : (2 : ℝ) ≤ σ2 := by linarith only [hσ2_ge]
      calc (2 : ℝ) ≤ σ2 := h2
        _ ≤ σ2 ^ 4 := le_self_pow₀ (by linarith only [h2]) (by norm_num)
    have h1 : 1 / σ2 ^ 4 ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hσ4
    linarith only [hexp_neg, h1]
  have hden_pos : 0 < Real.exp ω - 1 := by linarith only [hω_pos, Real.add_one_lt_exp hω_pos.ne']
  have hcos_ge : 1 / 2 ≤ Real.cos θ := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := θ)
    have hθsq : θ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith only [hθ1, abs_nonneg θ]
    linarith only [h1, hθsq]
  let wB : ℂ := (Complex.exp (-(ω : ℂ)) -
      Complex.exp (-((ω : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) /
    (1 - Complex.exp (-(ω : ℂ)))
  have h1e_c : (1 : ℂ) - Complex.exp (-(ω : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (by linarith only [h1e_ge])
  have h1e_norm : 1 / 2 ≤ ‖(1 : ℂ) - Complex.exp (-(ω : ℂ))‖ := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_of_nonneg (by linarith only [h1e_ge])]; exact h1e_ge
  have hwB_bd : ‖wB‖ ≤ 4 / σ2 ^ 2 := by
    have hnum : ‖Complex.exp (-(ω : ℂ)) -
        Complex.exp (-((ω : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖ ≤ 2 / σ2 ^ 2 := by
      have h1 : ‖Complex.exp (-(ω : ℂ))‖ ≤ 1 / σ2 ^ 2 := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        exact hexp_neg.trans (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by linarith only [hσ2_ge]) (by norm_num)))
      have h2 : ‖Complex.exp (-((ω : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖ ≤ 1 / σ2 ^ 2 := by
        rw [Complex.norm_exp, show (-((ω : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re =
            -ω * Real.cos θ by simp [Complex.exp_ofReal_mul_I_re]]
        exact (Real.exp_le_exp.mpr (by nlinarith only [hω_pos, hcos_ge])).trans hexp_half
      have hs := norm_sub_le (Complex.exp (-(ω : ℂ)))
        (Complex.exp (-((ω : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))
      rw [show (2 : ℝ) / σ2 ^ 2 = 1 / σ2 ^ 2 + 1 / σ2 ^ 2 by ring]
      linarith only [hs, h1, h2]
    dsimp only [wB]; rw [norm_div]
    exact (div_le_div₀ (by positivity) hnum (by norm_num) h1e_norm).trans_eq (by ring)
  have hwB_half : ‖wB‖ ≤ 1 / 2 := by
    have hσ2_4 : (8 : ℝ) ≤ σ2 ^ 2 := by nlinarith only [hσ2_ge]
    have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) (by norm_num) hσ2_4
    linarith only [hwB_bd, h]
  have h1wB_ne : 1 + wB ≠ 0 := fun h ↦ by
    have h0 : ‖1 + wB‖ = 0 := by rw [h, norm_zero]
    have h1 : 1 - ‖wB‖ ≤ ‖(1 : ℂ) + wB‖ := by
      simpa [norm_one] using norm_sub_norm_le (1 : ℂ) (-wB)
    linarith only [hwB_half, h0, h1]
  have hz_factor : ProbabilityTheory.ztpCharFun r θ =
      Complex.exp ((ω : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) - 1)) * (1 + wB) := by
    rw [ProbabilityTheory.ztpCharFun_of_ne_zero hr, ← hω_eq]
    have hadd1 : (1 : ℂ) + wB =
        (1 - Complex.exp (-((ω : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) /
          (1 - Complex.exp (-(ω : ℂ))) := by
      dsimp only [wB]; field_simp [h1e_c]; ring
    have hmul_id : Complex.exp ((ω : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) - 1)) *
          (1 - Complex.exp (-((ω : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) =
        Complex.exp (-(ω : ℂ)) *
          (Complex.exp ((ω : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - 1) := by
      calc Complex.exp ((ω : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) - 1)) *
            (1 - Complex.exp (-((ω : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))
          = Complex.exp ((ω : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) - 1)) -
              Complex.exp ((ω : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) - 1) +
                -((ω : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
              rw [mul_sub, mul_one, ← Complex.exp_add]
        _ = Complex.exp ((ω : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - (ω : ℂ)) -
              Complex.exp (-(ω : ℂ)) := by
              congr 1 <;> congr 1 <;> ring
        _ = Complex.exp (-(ω : ℂ)) *
              (Complex.exp ((ω : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - 1) := by
              rw [mul_sub, mul_one, ← Complex.exp_add]; congr 1; congr 1; ring
    have hden_eq : (1 : ℂ) - Complex.exp (-(ω : ℂ)) =
        Complex.exp (-(ω : ℂ)) * (Complex.exp (ω : ℂ) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]; simp
    rw [hadd1, mul_div_assoc', hmul_id, hden_eq, mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
  let R₄ : ℂ := Complex.exp ((θ : ℂ) * Complex.I) -
    (1 + (θ : ℂ) * Complex.I - (θ ^ 2 / 2 : ℝ) - (θ ^ 3 / 6 : ℝ) * Complex.I)
  have hR4_bd : ‖R₄‖ ≤ θ ^ 4 / 24 := by
    have h := norm_exp_I_mul_sub_sum_le θ 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at h
    rw [show (Nat.factorial 3 : ℂ) = 6 by norm_num [Nat.factorial],
      show (Nat.factorial 4 : ℝ) = 24 by norm_num [Nat.factorial]] at h
    have hrew : (1 : ℂ) + (θ : ℂ) * Complex.I + ((θ : ℂ) * Complex.I) ^ 2 / 2 +
        ((θ : ℂ) * Complex.I) ^ 3 / 6 =
        1 + (θ : ℂ) * Complex.I - (((θ ^ 2 / 2 : ℝ) : ℂ)) -
          (((θ ^ 3 / 6 : ℝ) : ℂ)) * Complex.I := by
      push_cast
      simp only [mul_pow, Complex.I_sq,
        show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
      ring
    rw [hrew] at h
    exact h.trans_eq (by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]; ring)
  let α : ℝ := (k : ℝ) * ω * θ ^ 3 / 6
  let E : ℂ := (k : ℂ) * (ω : ℂ) * R₄ -
    (((k : ℝ) * (ω - v) / 2 * θ ^ 2 : ℝ) : ℂ) +
    (((k : ℝ) * (ω - μ) * θ : ℝ) : ℂ) * Complex.I +
    (k : ℂ) * Complex.log (1 + wB)
  have hψ_exp :
      (Complex.exp (-((μ : ℂ) * θ * Complex.I)) * ProbabilityTheory.ztpCharFun r θ) ^ k =
        Complex.exp (-((σ2 / 2 * θ ^ 2 : ℝ) : ℂ) - (α : ℂ) * Complex.I + E) := by
    have h1w : (1 + wB) ^ k = Complex.exp ((k : ℂ) * Complex.log (1 + wB)) := by
      rw [← Complex.exp_log h1wB_ne, ← Complex.exp_nat_mul]; simp [Complex.exp_log h1wB_ne]
    rw [hz_factor, mul_assoc, mul_pow, mul_pow, h1w, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; dsimp only [E, α, R₄]; rw [hσ2_eq]; push_cast; ring
  have hω_v_bd : 0 ≤ ω - v ∧ ω - v ≤ 64 / σ2 ^ 2 := by
    have hveq : ω - v = ω * Real.exp (-ω) * (ω - 1 + Real.exp (-ω)) /
        (1 - Real.exp (-ω)) ^ 2 := by
      rw [hv_def, ← hω_eq, ProbabilityTheory.ztpVar_of_pos hω_pos]
      field_simp [(by linarith only [h1e_ge] : 1 - Real.exp (-ω) ≠ 0)]; ring
    have h_nneg : 0 ≤ ω - 1 + Real.exp (-ω) := by linarith only [hω10, Real.exp_pos (-ω)]
    have hnn : 0 ≤ ω - v := by rw [hveq]; positivity
    have h_lin : ω - 1 + Real.exp (-ω) ≤ ω := by
      linarith only [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hω_pos)]
    have hωe_le : ω ^ 2 * Real.exp (-ω) ≤ 16 / σ2 ^ 2 := by
      have h4 : ω / 4 ≤ Real.exp (ω / 4) :=
        (Real.add_one_le_exp (ω / 4)).trans' (by linarith only)
      have hsq : ω ^ 2 * Real.exp (-(ω / 2)) ≤ 16 := by
        have h1 := pow_le_pow_left₀ (by positivity) h4 2
        rw [← Real.exp_nat_mul, show (2 : ℕ) * (ω / 4) = ω / 2 by push_cast; ring] at h1
        have hm : Real.exp (ω / 2) * Real.exp (-(ω / 2)) = 1 := by rw [← Real.exp_add]; simp
        nlinarith only [h1, hm, Real.exp_pos (-(ω / 2))]
      calc ω ^ 2 * Real.exp (-ω) =
            (ω ^ 2 * Real.exp (-(ω / 2))) * Real.exp (-(ω / 2)) := by
              rw [mul_assoc, ← Real.exp_add, show -(ω / 2) + -(ω / 2) = -ω by ring]
        _ ≤ 16 * (1 / σ2 ^ 2) := mul_le_mul hsq hexp_half (Real.exp_pos _).le (by norm_num)
        _ = 16 / σ2 ^ 2 := by ring
    refine ⟨hnn, ?_⟩; rw [hveq]
    have hnum_le : ω * Real.exp (-ω) * (ω - 1 + Real.exp (-ω)) ≤ ω ^ 2 * Real.exp (-ω) := by
      calc ω * Real.exp (-ω) * (ω - 1 + Real.exp (-ω))
          ≤ ω * Real.exp (-ω) * ω :=
            mul_le_mul_of_nonneg_left h_lin (mul_nonneg hω_pos.le (Real.exp_pos _).le)
        _ = ω ^ 2 * Real.exp (-ω) := by ring
    calc ω * Real.exp (-ω) * (ω - 1 + Real.exp (-ω)) / (1 - Real.exp (-ω)) ^ 2
        ≤ (ω ^ 2 * Real.exp (-ω)) / (1 / 2) ^ 2 :=
          div_le_div₀ (by positivity) hnum_le (by norm_num)
            (pow_le_pow_left₀ (by norm_num) h1e_ge 2)
      _ ≤ (16 / σ2 ^ 2) / (1 / 2) ^ 2 := by gcongr
      _ = 64 / σ2 ^ 2 := by ring
  have hω_μ_bd : |ω - μ| ≤ 4 / σ2 ^ 2 := by
    have hmeq : μ - ω = ω * Real.exp (-ω) / (1 - Real.exp (-ω)) := by
      rw [hμ_def, ← hω_eq, ProbabilityTheory.ztpMean_of_pos hω_pos]
      field_simp [(by linarith only [h1e_ge] : 1 - Real.exp (-ω) ≠ 0)]; ring
    have h2e : ω * Real.exp (-ω) ≤ 2 / σ2 ^ 2 := by
      have h2 : ω / 2 ≤ Real.exp (ω / 2) := (Real.add_one_le_exp (ω / 2)).trans' (by linarith only)
      have hm : Real.exp (ω / 2) * Real.exp (-(ω / 2)) = 1 := by rw [← Real.exp_add]; simp
      have h1 : ω * Real.exp (-(ω / 2)) ≤ 2 := by
        nlinarith only [h2, hm, Real.exp_pos (-(ω / 2))]
      calc ω * Real.exp (-ω) = (ω * Real.exp (-(ω / 2))) * Real.exp (-(ω / 2)) := by
            rw [mul_assoc, ← Real.exp_add, show -(ω / 2) + -(ω / 2) = -ω by ring]
        _ ≤ 2 * (1 / σ2 ^ 2) := mul_le_mul h1 hexp_half (Real.exp_pos _).le (by norm_num)
        _ = 2 / σ2 ^ 2 := by ring
    have hle_m : ω ≤ μ := by
      rw [hμ_def, ← hω_eq]
      exact ProbabilityTheory.self_le_ztpMean hω_pos.le
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_m), hmeq]
    exact (div_le_div₀ (by positivity) h2e (by norm_num) h1e_ge).trans_eq (by ring)
  have hE_bd : ‖E‖ ≤ 42 / σ2 + σ2 * θ ^ 4 := by
    have hv_pos : 0 < v := by linarith only [hv_half, hω_pos]
    have h1 : ‖(k : ℂ) * (ω : ℂ) * R₄‖ ≤ σ2 * θ ^ 4 := by
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg hω_pos.le]
      calc (k : ℝ) * ω * ‖R₄‖ ≤ (k : ℝ) * (2 * v) * (θ ^ 4 / 24) := by
            gcongr; linarith only [hv_half]
        _ = ((k : ℝ) * v) * θ ^ 4 / 12 := by ring
        _ = σ2 * θ ^ 4 / 12 := by rw [← hσ2_eq]
        _ ≤ σ2 * θ ^ 4 := by
            have h4nn : 0 ≤ σ2 * θ ^ 4 := by positivity
            linarith only [h4nn]
    have h2 : ‖(((k : ℝ) * (ω - v) / 2 * θ ^ 2 : ℝ) : ℂ)‖ ≤ 32 / σ2 := by
      have hωv_nn : 0 ≤ ω - v := hω_v_bd.1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hθ2_1 : θ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith only [hθ1, abs_nonneg θ]
      calc (k : ℝ) * (ω - v) / 2 * θ ^ 2 ≤ σ2 * (64 / σ2 ^ 2) / 2 * 1 := by
            gcongr; exact hω_v_bd.2
        _ = 32 / σ2 := by field_simp [hσ2_pos.ne']; ring
    have h3 : ‖(((k : ℝ) * (ω - μ) * θ : ℝ) : ℂ) * Complex.I‖ ≤ 4 / σ2 := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg hk_pos.le]
      calc (k : ℝ) * |ω - μ| * |θ| ≤ σ2 * (4 / σ2 ^ 2) * 1 := by gcongr
        _ = 4 / σ2 := by field_simp [hσ2_pos.ne']
    have h4 : ‖(k : ℂ) * Complex.log (1 + wB)‖ ≤ 6 / σ2 := by
      rw [norm_mul, Complex.norm_natCast]
      calc (k : ℝ) * ‖Complex.log (1 + wB)‖ ≤ σ2 * ((3 / 2) * ‖wB‖) :=
            mul_le_mul hk_le_σ2 (Complex.norm_log_one_add_half_le_self hwB_half)
              (norm_nonneg _) hσ2_pos.le
        _ ≤ σ2 * ((3 / 2) * (4 / σ2 ^ 2)) := by gcongr
        _ = 6 / σ2 := by field_simp [hσ2_pos.ne']; ring
    have htri : ‖E‖ ≤ ‖(k : ℂ) * (ω : ℂ) * R₄‖ +
        ‖(((k : ℝ) * (ω - v) / 2 * θ ^ 2 : ℝ) : ℂ)‖ +
        ‖(((k : ℝ) * (ω - μ) * θ : ℝ) : ℂ) * Complex.I‖ +
        ‖(k : ℂ) * Complex.log (1 + wB)‖ := by
      have ha := norm_add_le
        ((k : ℂ) * (ω : ℂ) * R₄ - (((k : ℝ) * (ω - v) / 2 * θ ^ 2 : ℝ) : ℂ) +
          (((k : ℝ) * (ω - μ) * θ : ℝ) : ℂ) * Complex.I)
        ((k : ℂ) * Complex.log (1 + wB))
      have hb := norm_add_le
        ((k : ℂ) * (ω : ℂ) * R₄ - (((k : ℝ) * (ω - v) / 2 * θ ^ 2 : ℝ) : ℂ))
        ((((k : ℝ) * (ω - μ) * θ : ℝ) : ℂ) * Complex.I)
      have hc := norm_sub_le ((k : ℂ) * (ω : ℂ) * R₄)
        (((k : ℝ) * (ω - v) / 2 * θ ^ 2 : ℝ) : ℂ)
      dsimp only [E]; linarith only [ha, hb, hc]
    rw [show (42 : ℝ) / σ2 = 32 / σ2 + 4 / σ2 + 6 / σ2 by ring]
    linarith only [htri, h1, h2, h3, h4]
  have hE1 : ‖E‖ ≤ 1 := by
    have h42 : 42 / σ2 ≤ 42 / 10 ^ 32 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hσ2_ge
    have h4_bd : σ2 * θ ^ 4 ≤ 1 / 10 ^ 16 := by
      have h := pow_le_pow_left₀ (sq_nonneg θ) hθ2_le_δ2 2
      rw [← pow_mul, div_pow, one_pow, ← pow_mul] at h
      have h_t12 : 1 / t ^ 12 ≤ 1 / 10 ^ 16 := by
        rw [show t ^ 12 = (t ^ 3) ^ 4 by ring, show (10 : ℝ) ^ 16 = (10 ^ 4) ^ 4 by norm_num]
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) ht3_ge 4)
      calc σ2 * θ ^ 4 ≤ t ^ 24 * (1 / t ^ 36) := by rw [← ht24]; gcongr
        _ = 1 / t ^ 12 := by field_simp [ht_pos.ne']
        _ ≤ 1 / 10 ^ 16 := h_t12
    linarith only [hE_bd, h42, h4_bd]
  have hE_tot : ‖E‖ ≤ 42 / σ2 + 10 ^ 8 * σ2 * θ ^ 4 + 10 ^ 8 * σ2 ^ 2 * θ ^ 6 := by
    have h4_nn : 0 ≤ σ2 * θ ^ 4 := by positivity
    have h6_nn : 0 ≤ σ2 ^ 2 * θ ^ 6 := by positivity
    calc ‖E‖ ≤ 42 / σ2 + σ2 * θ ^ 4 := hE_bd
      _ ≤ 42 / σ2 + 10 ^ 8 * (σ2 * θ ^ 4) + 10 ^ 8 * (σ2 ^ 2 * θ ^ 6) := by
          nlinarith only [h4_nn, h6_nn]
      _ = 42 / σ2 + 10 ^ 8 * σ2 * θ ^ 4 + 10 ^ 8 * σ2 ^ 2 * θ ^ 6 := by ring
  have hα_bd : |α| ≤ 3 * σ2 * |θ| ^ 3 := by
    have h1 : |α| = (k : ℝ) * ω * |θ| ^ 3 / 6 := by
      dsimp only [α]; rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hk_pos.le,
        abs_of_nonneg hω_pos.le, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_pow]
    calc |α| ≤ (k : ℝ) * (2 * v) * |θ| ^ 3 / 6 := by
          rw [h1]; gcongr; linarith only [hv_half]
      _ = (1 / 3 : ℝ) * ((k : ℝ) * v) * |θ| ^ 3 := by ring
      _ = (1 / 3 : ℝ) * σ2 * |θ| ^ 3 := by rw [← hσ2_eq]
      _ ≤ 3 * σ2 * |θ| ^ 3 := by gcongr; norm_num
  exact ztpCharFun_window_key_form hσ2_pos.le E hα_bd hE1 hE_tot hψ_exp

private lemma norm_ztpCharFun_le_one (r : ℝ≥0) (θ : ℝ) :
    ‖ProbabilityTheory.ztpCharFun r θ‖ ≤ 1 := by
  rw [ProbabilityTheory.ztpCharFun_eq_integral]
  calc ‖∫ k : ℕ, Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) ∂
          (ProbabilityTheory.ztPoissonMeasure r)‖
      ≤ ∫ k : ℕ, ‖Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)‖ ∂
          (ProbabilityTheory.ztPoissonMeasure r) :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ = ∫ _k : ℕ, (1 : ℝ) ∂(ProbabilityTheory.ztPoissonMeasure r) := by
        refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
        dsimp only
        rw [show (k : ℂ) * (θ : ℂ) * Complex.I = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by
            push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
    _ = 1 := by simp

/-- Central-window Gaussian approximation for the `k`-fold centered zero-truncated Poisson
characteristic function: there exists an absolute constant `C > 0` such that for all `1 ≤ k`,
nonzero rates `r : ℝ≥0`, and `θ : ℝ` with `|θ| ≤ (σ²) ^ (-3 / 8)` (where `μ = ztpMean r` and
`σ² = k * ztpVar r`),
`|(exp (-i k μ θ) * ztpCharFun r θ ^ k).re - exp (-(σ² / 2) θ²)| ≤`
`C * exp (-(σ² / 2) θ²) * (1 / σ² + σ² θ⁴ + (σ²)² θ⁶)`. -/
theorem exists_ztpCharFun_centered_pow_window_le :
    ∃ C > (0 : ℝ), ∀ {k : ℕ} {r : ℝ≥0} {θ : ℝ}, 1 ≤ k → r ≠ 0 →
      let μ := ProbabilityTheory.ztpMean (r : ℝ)
      let σ2 := (k : ℝ) * ProbabilityTheory.ztpVar (r : ℝ)
      |θ| ≤ σ2 ^ (-(3 : ℝ) / 8) →
      |(Complex.exp (-((((k : ℝ) * μ : ℝ) : ℂ) * (θ : ℂ) * Complex.I)) *
          (ProbabilityTheory.ztpCharFun r θ) ^ k).re -
          Real.exp (-(σ2 / 2) * θ ^ 2)| ≤
        C * Real.exp (-(σ2 / 2) * θ ^ 2) * (1 / σ2 + σ2 * θ ^ 4 + σ2 ^ 2 * θ ^ 6) := by
  let C : ℝ := max ((10 : ℝ) ^ 9) (2 * (10 : ℝ) ^ 32 * Real.exp ((10 : ℝ) ^ 8 / 2))
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun {k r θ} hk hr hθ ↦ ?_⟩
  let ω : ℝ := (r : ℝ)
  let μ : ℝ := ProbabilityTheory.ztpMean ω
  let v : ℝ := ProbabilityTheory.ztpVar ω
  let σ2 : ℝ := (k : ℝ) * v
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hω_pos : 0 < ω := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
  have hv_pos : 0 < v :=
    lt_of_lt_of_le (by positivity) (ProbabilityTheory.ztpVar_ge_sixth hω_pos)
  have hv_le : v ≤ ω := ProbabilityTheory.ztpVar_le_self hω_pos.le
  have hσ2_pos : 0 < σ2 := mul_pos hk_pos hv_pos
  by_cases hσ2_ge : (10 : ℝ) ^ 32 ≤ σ2
  · let t : ℝ := σ2 ^ ((1 : ℝ) / 24)
    let δ : ℝ := 1 / t ^ 9
    have ht_ge : (10 : ℝ) ≤ t := by
      have hp := Real.rpow_le_rpow (by positivity)
        (by linarith only [hσ2_ge] : (10 : ℝ) ^ 24 ≤ σ2) (by norm_num : (0 : ℝ) ≤ 1 / 24)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show ((24 : ℕ) : ℝ) * (1 / 24) = 1 by norm_num, Real.rpow_one] at hp
    have ht3_ge : (10 : ℝ) ^ 4 ≤ t ^ 3 := by
      have hp := Real.rpow_le_rpow (by positivity) hσ2_ge (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rw [show (10 : ℝ) ^ 32 = ((10 : ℝ) ^ 4) ^ (8 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), show ((8 : ℕ) : ℝ) * (1 / 8) = 1 by norm_num,
        Real.rpow_one] at hp
      have ht3 : t ^ 3 = σ2 ^ ((1 : ℝ) / 8) := by
        dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hσ2_pos.le]; norm_num
      exact hp.trans_eq ht3.symm
    have ht24 : t ^ 24 = σ2 := by
      dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hσ2_pos.le]; norm_num
    have hδ_eq : δ = σ2 ^ (-(3 : ℝ) / 8) := by
      dsimp only [δ, t]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hσ2_pos.le, one_div, ← Real.rpow_neg hσ2_pos.le]
      norm_num
    have hθ_le_δ : |θ| ≤ δ := hθ.trans_eq hδ_eq.symm
    have hδ_le : δ ≤ 1 / 10 ^ 12 := by
      dsimp only [δ]; rw [show t ^ 9 = (t ^ 3) ^ 3 by ring]
      exact one_div_le_one_div_of_le (by positivity)
        ((by norm_num : (10 : ℝ) ^ 12 = (10 ^ 4) ^ 3) ▸ pow_le_pow_left₀ (by positivity) ht3_ge 3)
    have hθ2_le_δ2 : θ ^ 2 ≤ 1 / t ^ 18 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hθ_le_δ 2; rw [sq_abs] at h1
      exact h1.trans_eq (by dsimp only [δ]; ring)
    have hθ1 : |θ| ≤ 1 := hθ_le_δ.trans (hδ_le.trans (by norm_num))
    have hwin :
        |(Complex.exp (-((((k : ℝ) * μ : ℝ) : ℂ) * (θ : ℂ) * Complex.I)) *
            (ProbabilityTheory.ztpCharFun r θ) ^ k).re -
            Real.exp (-(σ2 / 2) * θ ^ 2)| ≤
          Real.exp (-(σ2 / 2) * θ ^ 2) *
            (84 / σ2 + 10 ^ 9 * σ2 * θ ^ 4 + 10 ^ 9 * σ2 ^ 2 * θ ^ 6) := by
      by_cases hω_log : ω ≤ 4 * Real.log σ2
      · exact ztpCharFun_window_small_omega hk hr rfl hv_pos hv_le rfl rfl hσ2_ge rfl
          ht_ge ht3_ge ht24 hθ2_le_δ2 hω_log
      · push Not at hω_log
        exact ztpCharFun_window_large_omega hk hr hω_pos rfl hv_le rfl rfl hσ2_ge rfl
          ht3_ge ht24 hθ1 hθ2_le_δ2 hω_log
    have hbound :
        Real.exp (-(σ2 / 2) * θ ^ 2) *
            (84 / σ2 + 10 ^ 9 * σ2 * θ ^ 4 + 10 ^ 9 * σ2 ^ 2 * θ ^ 6) ≤
          C * Real.exp (-(σ2 / 2) * θ ^ 2) * (1 / σ2 + σ2 * θ ^ 4 + σ2 ^ 2 * θ ^ 6) := by
      have hC1 : (10 : ℝ) ^ 9 ≤ C := le_max_left _ _
      have hsum_le : 84 / σ2 + 10 ^ 9 * σ2 * θ ^ 4 + 10 ^ 9 * σ2 ^ 2 * θ ^ 6 ≤
          C * (1 / σ2 + σ2 * θ ^ 4 + σ2 ^ 2 * θ ^ 6) := by
        have h1 : 84 / σ2 ≤ C * (1 / σ2) := by
          rw [show 84 / σ2 = 84 * (1 / σ2) by ring]
          gcongr
          linarith only [hC1]
        have h2 : 10 ^ 9 * σ2 * θ ^ 4 ≤ C * (σ2 * θ ^ 4) := by
          rw [mul_assoc]; gcongr
        have h3 : 10 ^ 9 * σ2 ^ 2 * θ ^ 6 ≤ C * (σ2 ^ 2 * θ ^ 6) := by
          rw [mul_assoc]; gcongr
        linarith only [h1, h2, h3]
      calc Real.exp (-(σ2 / 2) * θ ^ 2) *
              (84 / σ2 + 10 ^ 9 * σ2 * θ ^ 4 + 10 ^ 9 * σ2 ^ 2 * θ ^ 6)
          ≤ Real.exp (-(σ2 / 2) * θ ^ 2) *
              (C * (1 / σ2 + σ2 * θ ^ 4 + σ2 ^ 2 * θ ^ 6)) :=
            mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le
        _ = C * Real.exp (-(σ2 / 2) * θ ^ 2) *
              (1 / σ2 + σ2 * θ ^ 4 + σ2 ^ 2 * θ ^ 6) := by ring
    exact hwin.trans hbound
  · push Not at hσ2_ge
    have hre_le :
        |(Complex.exp (-((((k : ℝ) * μ : ℝ) : ℂ) * (θ : ℂ) * Complex.I)) *
            (ProbabilityTheory.ztpCharFun r θ) ^ k).re| ≤ 1 := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul,
        show -((((k : ℝ) * μ : ℝ) : ℂ) * (θ : ℂ) * Complex.I) =
            (((-((k : ℝ) * μ * θ) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (norm_ztpCharFun_le_one r θ)
    have hexp_le : Real.exp (-(σ2 / 2) * θ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hσ2_pos, sq_nonneg θ])
    have hdiff_le :
        |(Complex.exp (-((((k : ℝ) * μ : ℝ) : ℂ) * (θ : ℂ) * Complex.I)) *
            (ProbabilityTheory.ztpCharFun r θ) ^ k).re -
            Real.exp (-(σ2 / 2) * θ ^ 2)| ≤ 2 := by
      have htri := abs_sub
        (Complex.exp (-((((k : ℝ) * μ : ℝ) : ℂ) * (θ : ℂ) * Complex.I)) *
          (ProbabilityTheory.ztpCharFun r θ) ^ k).re
        (Real.exp (-(σ2 / 2) * θ ^ 2))
      rw [abs_of_pos (Real.exp_pos _)] at htri
      linarith only [htri, hre_le, hexp_le]
    have hθ2_le : θ ^ 2 ≤ σ2 ^ (-(3 : ℝ) / 4) := by
      have h1 : θ ^ 2 ≤ (σ2 ^ (-(3 : ℝ) / 8)) ^ (2 : ℕ) := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hθ 2
      rw [← Real.rpow_natCast (σ2 ^ (-(3 : ℝ) / 8)) 2, ← Real.rpow_mul hσ2_pos.le] at h1
      exact h1.trans_eq (by congr 1; norm_num)
    have hσθ2_le : σ2 * θ ^ 2 ≤ (10 : ℝ) ^ 8 := by
      calc σ2 * θ ^ 2 ≤ σ2 * σ2 ^ (-(3 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left hθ2_le hσ2_pos.le
        _ = σ2 ^ (1 : ℝ) * σ2 ^ (-(3 : ℝ) / 4) := by rw [Real.rpow_one]
        _ = σ2 ^ ((1 : ℝ) + -(3 : ℝ) / 4) := (Real.rpow_add hσ2_pos _ _).symm
        _ = σ2 ^ ((1 : ℝ) / 4) := by norm_num
        _ ≤ ((10 : ℝ) ^ 32) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow hσ2_pos.le hσ2_ge.le (by norm_num)
        _ = (10 : ℝ) ^ 8 := by
            rw [show (10 : ℝ) ^ 32 = ((10 : ℝ) ^ 8) ^ (4 : ℕ) by norm_num,
              ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
    have hexp_ge : Real.exp (-((10 : ℝ) ^ 8 / 2)) ≤ Real.exp (-(σ2 / 2) * θ ^ 2) := by
      apply Real.exp_le_exp.mpr
      linarith only [hσθ2_le]
    have hinv_ge : 1 / (10 : ℝ) ^ 32 ≤ 1 / σ2 :=
      one_div_le_one_div_of_le hσ2_pos hσ2_ge.le
    have hprod_ge : Real.exp (-((10 : ℝ) ^ 8 / 2)) * (1 / (10 : ℝ) ^ 32) ≤
        Real.exp (-(σ2 / 2) * θ ^ 2) * (1 / σ2 + σ2 * θ ^ 4 + σ2 ^ 2 * θ ^ 6) := by
      have hsum_ge : 1 / (10 : ℝ) ^ 32 ≤ 1 / σ2 + σ2 * θ ^ 4 + σ2 ^ 2 * θ ^ 6 := by
        have h4 : 0 ≤ σ2 * θ ^ 4 := by positivity
        have h6 : 0 ≤ σ2 ^ 2 * θ ^ 6 := by positivity
        linarith only [hinv_ge, h4, h6]
      exact mul_le_mul hexp_ge hsum_ge (by positivity) (Real.exp_pos _).le
    have hC2 : 2 * (10 : ℝ) ^ 32 * Real.exp ((10 : ℝ) ^ 8 / 2) ≤ C := le_max_right _ _
    have h2_eq : (2 : ℝ) = (2 * (10 : ℝ) ^ 32 * Real.exp ((10 : ℝ) ^ 8 / 2)) *
        (Real.exp (-((10 : ℝ) ^ 8 / 2)) * (1 / (10 : ℝ) ^ 32)) := by
      have hm : Real.exp ((10 : ℝ) ^ 8 / 2) * Real.exp (-((10 : ℝ) ^ 8 / 2)) = 1 := by
        rw [← Real.exp_add]; simp
      calc (2 : ℝ) = 2 * (Real.exp ((10 : ℝ) ^ 8 / 2) * Real.exp (-((10 : ℝ) ^ 8 / 2))) *
              ((10 : ℝ) ^ 32 * (1 / (10 : ℝ) ^ 32)) := by
            rw [hm]; norm_num
        _ = (2 * (10 : ℝ) ^ 32 * Real.exp ((10 : ℝ) ^ 8 / 2)) *
              (Real.exp (-((10 : ℝ) ^ 8 / 2)) * (1 / (10 : ℝ) ^ 32)) := by ring
    calc |(Complex.exp (-((((k : ℝ) * μ : ℝ) : ℂ) * (θ : ℂ) * Complex.I)) *
              (ProbabilityTheory.ztpCharFun r θ) ^ k).re -
              Real.exp (-(σ2 / 2) * θ ^ 2)|
        ≤ 2 := hdiff_le
      _ = (2 * (10 : ℝ) ^ 32 * Real.exp ((10 : ℝ) ^ 8 / 2)) *
            (Real.exp (-((10 : ℝ) ^ 8 / 2)) * (1 / (10 : ℝ) ^ 32)) := h2_eq
      _ ≤ C * (Real.exp (-(σ2 / 2) * θ ^ 2) * (1 / σ2 + σ2 * θ ^ 4 + σ2 ^ 2 * θ ^ 6)) :=
            mul_le_mul hC2 hprod_ge (by positivity) hC_pos.le
      _ = C * Real.exp (-(σ2 / 2) * θ ^ 2) * (1 / σ2 + σ2 * θ ^ 4 + σ2 ^ 2 * θ ^ 6) := by
            ring

/-- Local central-window saddle-point estimate at the Stirling saddle point: there exists an
absolute constant `C > 0` such that for all `1 ≤ k < n` and `θ : ℝ` with
`|θ| ≤ (σ²) ^ (-3 / 8)` where `ω = Nat.stirlingSecondSaddlePoint n k`,
`σ² = 2 * ω * k * Nat.stirlingSecondH0 ω`, and `r = ProbabilityTheory.ztpMeanInv (n / k)`,
`|(exp (-i n θ) * ztpCharFun r θ ^ k).re - exp (-(σ² / 2) θ²)| ≤`
`C * exp (-(σ² / 2) θ²) * (1 / σ² + σ² θ⁴ + (σ²)² θ⁶)`. -/
theorem exists_ztpCharFun_saddlePoint_window_le :
    ∃ C > (0 : ℝ), ∀ {n k : ℕ} {θ : ℝ}, 1 ≤ k → k < n →
      let ω := Nat.stirlingSecondSaddlePoint n k
      let σ2 := 2 * ω * (k : ℝ) * Nat.stirlingSecondH0 ω
      let r := ProbabilityTheory.ztpMeanInv ((n : ℝ) / (k : ℝ))
      |θ| ≤ σ2 ^ (-(3 : ℝ) / 8) →
      |(Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)) *
          (ProbabilityTheory.ztpCharFun r θ) ^ k).re -
          Real.exp (-(σ2 / 2) * θ ^ 2)| ≤
        C * Real.exp (-(σ2 / 2) * θ ^ 2) * (1 / σ2 + σ2 * θ ^ 4 + σ2 ^ 2 * θ ^ 6) := by
  obtain ⟨C, hC_pos, h_win⟩ := exists_ztpCharFun_centered_pow_window_le
  refine ⟨C, hC_pos, fun {n k θ} hk hkn hθ ↦ ?_⟩
  let ω : ℝ := Nat.stirlingSecondSaddlePoint n k
  let σ2 : ℝ := 2 * ω * (k : ℝ) * Nat.stirlingSecondH0 ω
  let r : ℝ≥0 := ProbabilityTheory.ztpMeanInv ((n : ℝ) / (k : ℝ))
  have hω_pos : 0 < ω := Nat.stirlingSecondSaddlePoint_pos hk hkn
  have hω_eq : ω = (r : ℝ) := Nat.stirlingSecondSaddlePoint_of_lt hk hkn
  have hr : r ≠ 0 := NNReal.coe_ne_zero.mp (hω_eq ▸ hω_pos.ne')
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkμ : (k : ℝ) * ProbabilityTheory.ztpMean (r : ℝ) = (n : ℝ) := by
    rw [ProbabilityTheory.ztpMeanInv_spec ((one_lt_div hk_pos).mpr (by exact_mod_cast hkn)).le,
      mul_div_cancel₀ _ hk_pos.ne']
  have hσ2_eq : σ2 = (k : ℝ) * ProbabilityTheory.ztpVar (r : ℝ) := by
    obtain ⟨hvar_id, _, _⟩ := Nat.stirlingSecondSaddleVar_bounds hk hkn
    have heq := Nat.stirlingSecondSaddlePoint_eq hk hkn
    have hden : Real.exp ω - 1 ≠ 0 := by linarith [Real.add_one_lt_exp hω_pos.ne']
    change 2 * ω * (k : ℝ) * Nat.stirlingSecondH0 ω = (n : ℝ) * (1 - ω / (Real.exp ω - 1))
      at hvar_id
    change (k : ℝ) * (ω * Real.exp ω / (Real.exp ω - 1)) = (n : ℝ) at heq
    dsimp only [σ2]; rw [← hω_eq, hvar_id, ProbabilityTheory.ztpVar_of_pos hω_pos, ← heq,
      Real.exp_neg]
    field_simp [hden, (Real.exp_pos ω).ne']; ring
  have hspec := h_win (k := k) (r := r) (θ := θ) hk hr (hσ2_eq ▸ hθ)
  rwa [hkμ, ← hσ2_eq] at hspec

end PaperLib.Combinatorics
