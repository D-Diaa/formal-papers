/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ZetaZeroCorrelation.ZeroCounting
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import PaperLib.NumberTheory.RiemannZeta.LandauGonek.PrimePowerHarmonic
import PaperLib.NumberTheory.RiemannZeta.LandauGonek.StripContourBounds
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# The Landau–Gonek Explicit Formula for Sums Over Zeta Zeros

This module formalizes the uniform Landau–Gonek explicit formula for multiplicity-weighted sums
`∑_{0 < γ ≤ T} x^ρ` over critical-strip zeros `ρ = β + i γ` of the Riemann zeta function,
originally proved for fixed `x` by Landau (1911) and established uniformly in `(x, T)` by Gonek
(1985, 1993), unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.RiemannZeta.PairCorrelation.vonMangoldtReal`: real-variable extension `Λ(x)` of the
  von Mangoldt function (`Λ(n)` when `x = n ∈ ℕ` and `0` otherwise).
* `PaperLib.RiemannZeta.PairCorrelation.nearestPrimePowerDist`: distance `⟨x⟩` from `x` to the
  nearest prime power `q ≠ x`.

## Main results

* `PaperLib.RiemannZeta.PairCorrelation.vonMangoldtReal_def`,
  `PaperLib.RiemannZeta.PairCorrelation.vonMangoldtReal_natCast`,
  `PaperLib.RiemannZeta.PairCorrelation.vonMangoldtReal_nonneg`,
  `PaperLib.RiemannZeta.PairCorrelation.vonMangoldtReal_of_lt_two`,
  `PaperLib.RiemannZeta.PairCorrelation.vonMangoldtReal_le_log`: basic properties of
  `vonMangoldtReal`.
* `PaperLib.RiemannZeta.PairCorrelation.nearestPrimePowerDist_def`,
  `PaperLib.RiemannZeta.PairCorrelation.nearestPrimePowerDist_pos`,
  `PaperLib.RiemannZeta.PairCorrelation.nearestPrimePowerDist_le`,
  `PaperLib.RiemannZeta.PairCorrelation.one_le_nearestPrimePowerDist_natCast`,
  `PaperLib.RiemannZeta.PairCorrelation.nearestPrimePowerDist_two`,
  `PaperLib.RiemannZeta.PairCorrelation.nearestPrimePowerDist_half`: positivity, integer lower bound
  `1 ≤ ⟨m⟩`, and benchmark evaluations of `nearestPrimePowerDist`.
* `PaperLib.RiemannZeta.PairCorrelation.sum_zetaZerosIoc_cpow_neg_eq`: unconditional critical-strip
  reflection identity `∑ m_ρ x^{-ρ} = x⁻¹ conj(∑ m_ρ x^ρ)`.
* `PaperLib.RiemannZeta.PairCorrelation.exists_gonek_explicit_formula_of_le`: unconditional
  bounded-height base case `1 < T ≤ T₀` under standard Lean axioms.
* `PaperLib.RiemannZeta.PairCorrelation.not_gonek_explicit_formula_without_log_inv_term`,
  `PaperLib.RiemannZeta.PairCorrelation.not_gonek_explicit_formula_of_zero_lt_x`,
  `PaperLib.RiemannZeta.PairCorrelation.not_gonek_explicit_formula_of_zero_lt_T`: unconditional
  sharpness counterexamples under standard Lean axioms showing necessity of the
  `log(2T) min(T, 1 / log x)` error term and the lower bounds `1 < x` and `1 < T`.
* `PaperLib.RiemannZeta.PairCorrelation.gonek_zetaZero_cpow_sum_explicit_formula`: Gonek's (1993,
  Theorem 1) uniform explicit formula, proved unconditionally under standard Lean axioms.
* `PaperLib.RiemannZeta.PairCorrelation.exists_norm_sum_zetaZerosIoc_cpow_neg_sub_le`: integer-base
  reciprocal-power corollary
  `∑_{0 < γ ≤ T} m^{-ρ} = -(T / (2 π)) (Λ(m) / m) + O(log(2 m T) log log(3 m))`.

## References

* E. Landau, *Über die Nullstellen der Zetafunktion*, Math. Ann. **71** (1911), 548–564.
* S. M. Gonek, *An explicit formula of Landau and its applications to the theory of the
  zeta-function*, in *A Tribute to Emil Grosswald: Number Theory and Related Analysis*, Contemp.
  Math. **143**, Amer. Math. Soc., Providence, RI, 1993, pp. 395–413.
-/

public section

open Complex Real Filter Topology Asymptotics
open scoped ArithmeticFunction
open RiemannZeta.PairCorrelation

namespace PaperLib.RiemannZeta.PairCorrelation

/-! ## Elementary Logarithmic Helpers -/

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (2 : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  have hexp_lt : Real.exp (1 / 2 : ℝ) < 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rw [← Real.log_exp (1 / 2 : ℝ)]
  exact Real.log_lt_log (Real.exp_pos _) hexp_lt

private lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [← Real.log_exp 1]
  exact Real.log_lt_log zero_lt_two (by linarith [Real.add_one_lt_exp one_ne_zero])

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  linarith [Real.exp_one_lt_d9]

private lemma one_lt_log_three_mul {x : ℝ} (hx : 1 ≤ x) : 1 < Real.log (3 * x) := by
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) (by linarith [exp_one_lt_three])

private lemma log_log_three_mul_pos {x : ℝ} (hx : 1 ≤ x) :
    0 < Real.log (Real.log (3 * x)) :=
  Real.log_pos (one_lt_log_three_mul hx)

private lemma one_fourth_lt_log_log_six : (1 / 4 : ℝ) < Real.log (Real.log 6) := by
  have hexp3_lt : Real.exp (3 / 2 : ℝ) < 6 := by
    have hsq : (Real.exp (3 / 2 : ℝ)) ^ 2 < (6 : ℝ) ^ 2 := by
      have h3 : (Real.exp (3 / 2 : ℝ)) ^ 2 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        norm_num
      rw [h3]
      have hpos : 0 < Real.exp 1 := Real.exp_pos 1
      have hlt : Real.exp 1 < 3 := exp_one_lt_three
      nlinarith [sq_nonneg (Real.exp 1)]
    nlinarith [Real.exp_pos (3 / 2 : ℝ)]
  have hlog6_gt : (3 / 2 : ℝ) < Real.log 6 := by
    rw [← Real.log_exp (3 / 2 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) hexp3_lt
  have hexp_quarter_lt : Real.exp (1 / 4 : ℝ) < 3 / 2 := by
    have hpow4 : (Real.exp (1 / 4 : ℝ)) ^ 4 < (3 / 2 : ℝ) ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
      linarith [Real.exp_one_lt_d9]
    exact lt_of_pow_lt_pow_left₀ 4 (by positivity) hpow4
  rw [← Real.log_exp (1 / 4 : ℝ)]
  exact Real.log_lt_log (Real.exp_pos _) (hexp_quarter_lt.trans hlog6_gt)

private lemma one_fourth_le_log_log_three_mul {x : ℝ} (hx : 2 ≤ x) :
    (1 / 4 : ℝ) ≤ Real.log (Real.log (3 * x)) := by
  have h1 : Real.log 6 ≤ Real.log (3 * x) := Real.log_le_log (by norm_num) (by linarith)
  have hlog6_pos : 0 < Real.log 6 := Real.log_pos (by norm_num)
  exact one_fourth_lt_log_log_six.le.trans (Real.log_le_log hlog6_pos h1)

/-! ## Real-Variable Von Mangoldt Function and Nearest Prime-Power Distance -/

/-- Extension of the von Mangoldt function `Λ` to real arguments `x : ℝ`: equals `(Λ n : ℝ)`
when `x = (n : ℝ)` for a natural number `n`, and `0` otherwise. -/
noncomputable def vonMangoldtReal (x : ℝ) : ℝ :=
  if (⌊x⌋₊ : ℝ) = x then (Λ ⌊x⌋₊ : ℝ) else 0

/-- Definitional unfolding of `vonMangoldtReal`. -/
theorem vonMangoldtReal_def (x : ℝ) :
    vonMangoldtReal x = if (⌊x⌋₊ : ℝ) = x then (Λ ⌊x⌋₊ : ℝ) else 0 := by
  rfl

/-- At natural-number inputs, `vonMangoldtReal (n : ℝ)` agrees with `(Λ n : ℝ)`. -/
@[simp, grind =]
theorem vonMangoldtReal_natCast (n : ℕ) : vonMangoldtReal (n : ℝ) = (Λ n : ℝ) := by
  simp [vonMangoldtReal_def, Nat.floor_natCast]

/-- `vonMangoldtReal x` is nonnegative for every `x : ℝ`. -/
theorem vonMangoldtReal_nonneg (x : ℝ) : 0 ≤ vonMangoldtReal x := by
  rw [vonMangoldtReal_def]
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

/-- For `x < 2`, `vonMangoldtReal x = 0` because every prime power is at least `2`. -/
theorem vonMangoldtReal_of_lt_two {x : ℝ} (hx : x < 2) : vonMangoldtReal x = 0 := by
  rw [vonMangoldtReal_def]
  split_ifs
  · have hlt2 : ⌊x⌋₊ < 2 := (Nat.floor_lt' (by norm_num)).mpr hx
    have hnot : ¬ IsPrimePow ⌊x⌋₊ := fun hp ↦ by linarith [hp.two_le]
    simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot]
  · rfl

/-- Upper bound `vonMangoldtReal x ≤ Real.log x` for all `x ≥ 1`. -/
theorem vonMangoldtReal_le_log {x : ℝ} (hx : 1 ≤ x) : vonMangoldtReal x ≤ Real.log x := by
  rw [vonMangoldtReal_def]
  split_ifs with h
  · calc (Λ ⌊x⌋₊ : ℝ) ≤ Real.log (⌊x⌋₊ : ℝ) := ArithmeticFunction.vonMangoldt_le_log
      _ = Real.log x := by rw [h]
  · exact Real.log_nonneg hx

private def primePowerDistSet (x : ℝ) : Set ℝ :=
  {d : ℝ | ∃ q : ℕ, IsPrimePow q ∧ (q : ℝ) ≠ x ∧ d = |x - (q : ℝ)|}

private lemma primePowerDistSet_nonempty (x : ℝ) : (primePowerDistSet x).Nonempty := by
  by_cases h2 : (2 : ℝ) = x
  · refine ⟨|x - (3 : ℝ)|, 3, Nat.Prime.isPrimePow (by decide), ?_, rfl⟩
    norm_num [← h2]
  · exact ⟨|x - (2 : ℝ)|, 2, Nat.Prime.isPrimePow (by decide), h2, rfl⟩

private lemma primePowerDistSet_bddBelow (x : ℝ) : BddBelow (primePowerDistSet x) :=
  ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact abs_nonneg _⟩

/-- Distance `⟨x⟩` from `x : ℝ` to the nearest prime power `q : ℕ` with `(q : ℝ) ≠ x`. -/
noncomputable def nearestPrimePowerDist (x : ℝ) : ℝ :=
  sInf {d : ℝ | ∃ q : ℕ, IsPrimePow q ∧ (q : ℝ) ≠ x ∧ d = |x - (q : ℝ)|}

/-- Definitional unfolding of `nearestPrimePowerDist`. -/
theorem nearestPrimePowerDist_def (x : ℝ) :
    nearestPrimePowerDist x =
      sInf {d : ℝ | ∃ q : ℕ, IsPrimePow q ∧ (q : ℝ) ≠ x ∧ d = |x - (q : ℝ)|} := by
  rfl

/-- For every `x : ℝ`, `nearestPrimePowerDist x` is strictly positive because prime powers form a
discrete nonempty subset of `ℝ` and `q = x` is excluded. -/
theorem nearestPrimePowerDist_pos (x : ℝ) : 0 < nearestPrimePowerDist x := by
  classical
  have h23 : ∃ q₀ : ℕ, IsPrimePow q₀ ∧ (q₀ : ℝ) ≠ x := by
    by_cases h2 : (2 : ℝ) = x
    · exact ⟨3, Nat.Prime.isPrimePow (by decide), fun h ↦ by norm_num [← h2] at h⟩
    · exact ⟨2, Nat.Prime.isPrimePow (by decide), h2⟩
  obtain ⟨q₀, hq₀_pp, hq₀_ne⟩ := h23
  set d₀ : ℝ := |x - (q₀ : ℝ)|
  set N : ℕ := ⌊|x| + d₀⌋₊ + 1
  set F : Finset ℕ := (Finset.Icc 2 N).filter (fun q : ℕ ↦ IsPrimePow q ∧ (q : ℝ) ≠ x)
  have hq₀_mem : q₀ ∈ F := by
    simp only [F, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hq₀_pp.two_le, ?_⟩, hq₀_pp, hq₀_ne⟩
    have hq₀_le : (q₀ : ℝ) ≤ |x| + d₀ := by
      have h1 : (q₀ : ℝ) ≤ |x - (x - (q₀ : ℝ))| := by
        rw [sub_sub_cancel]
        exact le_abs_self _
      calc (q₀ : ℝ) ≤ |x - (x - (q₀ : ℝ))| := h1
        _ ≤ |x| + |x - (q₀ : ℝ)| := abs_sub _ _
    exact (Nat.le_floor hq₀_le).trans (Nat.le_succ _)
  set D : Finset ℝ := F.image (fun q : ℕ ↦ |x - (q : ℝ)|)
  have hD_ne : D.Nonempty := ⟨|x - (q₀ : ℝ)|, Finset.mem_image.mpr ⟨q₀, hq₀_mem, rfl⟩⟩
  set m : ℝ := D.min' hD_ne
  obtain ⟨q₁, hq₁_mem, hq₁_eq⟩ := Finset.mem_image.mp (D.min'_mem hD_ne)
  have hq₁_ne : (q₁ : ℝ) ≠ x := (Finset.mem_filter.mp hq₁_mem).2.2
  have hm_pos : 0 < m := by
    dsimp only [m]
    rw [← hq₁_eq]
    exact abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hq₁_ne))
  have hm_le : m ≤ nearestPrimePowerDist x := by
    rw [nearestPrimePowerDist_def]
    refine le_csInf (primePowerDistSet_nonempty x) ?_
    rintro d ⟨q, hq_pp, hq_ne, rfl⟩
    by_cases hle : |x - (q : ℝ)| ≤ d₀
    · have hq_mem : q ∈ F := by
        simp only [F, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨hq_pp.two_le, ?_⟩, hq_pp, hq_ne⟩
        have hq_le : (q : ℝ) ≤ |x| + d₀ := by
          have h1 : (q : ℝ) ≤ |x - (x - (q : ℝ))| := by
            rw [sub_sub_cancel]
            exact le_abs_self _
          calc (q : ℝ) ≤ |x - (x - (q : ℝ))| := h1
            _ ≤ |x| + |x - (q : ℝ)| := abs_sub _ _
            _ ≤ |x| + d₀ := add_le_add le_rfl hle
        exact (Nat.le_floor hq_le).trans (Nat.le_succ _)
      exact D.min'_le _ (Finset.mem_image.mpr ⟨q, hq_mem, rfl⟩)
    · push Not at hle
      have hm_le_d₀ : m ≤ d₀ := D.min'_le d₀ (Finset.mem_image.mpr ⟨q₀, hq₀_mem, rfl⟩)
      exact hm_le_d₀.trans hle.le
  exact hm_pos.trans_le hm_le

/-- `nearestPrimePowerDist x ≤ |x - q|` for every prime power `q ≠ x`. -/
theorem nearestPrimePowerDist_le {x : ℝ} {q : ℕ} (hq : IsPrimePow q) (hne : (q : ℝ) ≠ x) :
    nearestPrimePowerDist x ≤ |x - (q : ℝ)| :=
  csInf_le (primePowerDistSet_bddBelow x) ⟨q, hq, hne, rfl⟩

/-- For every natural number `m`, `1 ≤ nearestPrimePowerDist (m : ℝ)`. -/
theorem one_le_nearestPrimePowerDist_natCast (m : ℕ) :
    1 ≤ nearestPrimePowerDist (m : ℝ) := by
  rw [nearestPrimePowerDist_def]
  refine le_csInf (primePowerDistSet_nonempty (m : ℝ)) ?_
  rintro d ⟨q, _, hq_ne, rfl⟩
  have hqm : q ≠ m := fun h ↦ hq_ne (by simp [h])
  rcases Nat.lt_or_gt_of_ne hqm with hlt | hgt
  · have hlt' : (q : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
    exact le_trans (by linarith) (le_abs_self _)
  · have hgt' : (m : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hgt
    exact le_trans (by linarith) (neg_le_abs _)

/-- Benchmark value: `nearestPrimePowerDist 2 = 1` (nearest prime power distinct from `2` is
`3`). -/
theorem nearestPrimePowerDist_two : nearestPrimePowerDist 2 = 1 := by
  have hle : nearestPrimePowerDist 2 ≤ 1 := by
    have h := nearestPrimePowerDist_le (x := 2) (q := 3) (Nat.Prime.isPrimePow (by decide))
      (by norm_num)
    norm_num at h
    exact h
  have hge : 1 ≤ nearestPrimePowerDist 2 := by
    simpa using one_le_nearestPrimePowerDist_natCast 2
  exact le_antisymm hle hge

/-- Benchmark value: `nearestPrimePowerDist (1 / 2) = 3 / 2` (nearest prime power to `1 / 2` is
`2`). -/
theorem nearestPrimePowerDist_half : nearestPrimePowerDist (1 / 2) = 3 / 2 := by
  have hle : nearestPrimePowerDist (1 / 2) ≤ 3 / 2 := by
    have h := nearestPrimePowerDist_le (x := 1 / 2) (q := 2) (Nat.Prime.isPrimePow (by decide))
      (by norm_num)
    norm_num at h
    exact h
  have hge : 3 / 2 ≤ nearestPrimePowerDist (1 / 2) := by
    rw [nearestPrimePowerDist_def]
    refine le_csInf (primePowerDistSet_nonempty (1 / 2)) ?_
    rintro d ⟨q, hq, _, rfl⟩
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
    calc (3 / 2 : ℝ) = (2 : ℝ) - 1 / 2 := by norm_num
      _ ≤ (q : ℝ) - 1 / 2 := by linarith
      _ ≤ |(q : ℝ) - 1 / 2| := le_abs_self _
      _ = |1 / 2 - (q : ℝ)| := abs_sub_comm _ _
  exact le_antisymm hle hge

/-! ## Unconditional Critical-Strip Reflection Symmetry for `∑ x^{-ρ}` -/

/-- Unconditional functional-equation reflection identity for `0 < x`:
`∑_{0 < γ ≤ T} m_ρ x^{-ρ} = x⁻¹ * conj (∑_{0 < γ ≤ T} m_ρ x^ρ)`. -/
theorem sum_zetaZerosIoc_cpow_neg_eq {x : ℝ} (hx : 0 < x) (T : ℝ) :
    (∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ (-ρ)) =
      (x : ℂ)⁻¹ * starRingEnd ℂ
        (∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hbij :
      (∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ (-ρ)) =
        ∑ ρ ∈ zetaZerosIoc T,
          (zeroMultiplicity (1 - starRingEnd ℂ ρ) : ℂ) *
            (x : ℂ) ^ (-(1 - starRingEnd ℂ ρ)) := by
    symm
    refine Finset.sum_bij (fun ρ _ ↦ 1 - starRingEnd ℂ ρ)
      (fun _ hρ ↦ one_sub_conj_mem_zetaZerosIoc hρ)
      (fun a _ b _ hab ↦ by
        have h := congrArg (fun z : ℂ ↦ 1 - starRingEnd ℂ z) hab
        simpa [sub_sub_cancel] using h)
      (fun b hb ↦ ⟨1 - starRingEnd ℂ b, one_sub_conj_mem_zetaZerosIoc hb,
        by simp [sub_sub_cancel]⟩)
      (fun _ _ ↦ rfl)
  rw [hbij, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
  rw [zeroMultiplicity_one_sub_conj hρ]
  have hcpow : (x : ℂ) ^ (-(1 - starRingEnd ℂ ρ)) =
      (x : ℂ)⁻¹ * starRingEnd ℂ ((x : ℂ) ^ ρ) := by
    rw [show -(1 - starRingEnd ℂ ρ) = (-1 : ℂ) + starRingEnd ℂ ρ by ring,
      Complex.cpow_add _ _ hx0, Complex.cpow_neg_one, TauCeti.ofReal_cpow_conj hx.le]
  rw [hcpow, map_mul, Complex.conj_natCast]
  ring

/-! ## Unconditional Bounded-Height Base Case and Sharpness Counterexamples -/

private lemma gonek_error_terms_nonneg {x T : ℝ} (hx : 1 < x) (hT : 1 < T) :
    0 ≤ x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) ∧
      0 ≤ Real.log x * min T (x / nearestPrimePowerDist x) ∧
      0 ≤ Real.log (2 * T) * min T (1 / Real.log x) := by
  have : 0 < x := by linarith
  have : 0 < T := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hlog2xT : 0 ≤ Real.log (2 * x * T) := Real.log_nonneg (by nlinarith)
  have hll3x : 0 ≤ Real.log (Real.log (3 * x)) := (log_log_three_mul_pos hx.le).le
  have hdist : 0 < nearestPrimePowerDist x := nearestPrimePowerDist_pos x
  have hlog2T : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  exact ⟨by positivity, by positivity, by positivity⟩

/-- Unconditional bounded-height base case for Gonek's explicit formula (standard Lean axioms
only): for every height cutoff `T₀ : ℝ`, there exists `C > 0` such that Gonek's inequality holds
for all `x > 1` and all `1 < T ≤ T₀`. -/
theorem exists_gonek_explicit_formula_of_le (T₀ : ℝ) :
    ∃ C > 0, ∀ x : ℝ, 1 < x → ∀ T : ℝ, 1 < T → T ≤ T₀ →
      ‖(∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) +
          ((T / (2 * Real.pi) * vonMangoldtReal x : ℝ) : ℂ)‖ ≤
        C * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) +
          Real.log x * min T (x / nearestPrimePowerDist x) +
          Real.log (2 * T) * min T (1 / Real.log x)) := by
  set M : ℝ := max T₀ 2
  have hM2 : 2 ≤ M := le_max_right _ _
  have : 0 < M := by linarith
  set C : ℝ := max (4 * zeroCount M + 1) (4 * (zeroCount M + M) + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le (by linarith [zeroCount_nonneg M]) (le_max_left _ _)
  refine ⟨C, hC_pos, fun x hx T hT hT_le ↦ ?_⟩
  have hTM : T ≤ M := hT_le.trans (le_max_left _ _)
  have hx0 : 0 < x := by linarith
  have hsum_le :
      ‖∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ‖ ≤
        zeroCount M * x := by
    calc ‖∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ‖
        ≤ ∑ ρ ∈ zetaZerosIoc T, ‖(zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ‖ :=
            norm_sum_le _ _
      _ ≤ ∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℝ) * x := by
            refine Finset.sum_le_sum fun ρ hρ ↦ ?_
            rw [norm_mul, Complex.norm_natCast,
              Complex.norm_cpow_eq_rpow_re_of_pos hx0]
            have hre1 : ρ.re ≤ 1 := (re_lt_one_of_mem_zetaZerosIoc hρ).le
            have hxr : x ^ ρ.re ≤ x := by
              simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx.le hre1
            exact mul_le_mul_of_nonneg_left hxr (Nat.cast_nonneg _)
      _ = zeroCount T * x := by rw [zeroCount_def, Finset.sum_mul]
      _ ≤ zeroCount M * x :=
            mul_le_mul_of_nonneg_right (zeroCount_mono hTM) hx0.le
  obtain ⟨ht1_nn, ht2_nn, ht3_nn⟩ := gonek_error_terms_nonneg hx hT
  by_cases hx2 : x < 2
  · have hv0 : vonMangoldtReal x = 0 := vonMangoldtReal_of_lt_two hx2
    have hlhs :
        ‖(∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) +
            ((T / (2 * Real.pi) * vonMangoldtReal x : ℝ) : ℂ)‖ ≤
          2 * zeroCount M := by
      rw [hv0, mul_zero, Complex.ofReal_zero, add_zero]
      exact hsum_le.trans (mul_le_mul_of_nonneg_left hx2.le (zeroCount_nonneg M) |>.trans_eq
        (mul_comm _ _))
    have hlogx_pos : 0 < Real.log x := Real.log_pos hx
    have hlogx_lt1 : Real.log x < 1 :=
      (Real.log_lt_log hx0 hx2).trans log_two_lt_one
    have hmin_ge1 : 1 ≤ min T (1 / Real.log x) :=
      le_min hT.le (one_le_one_div hlogx_pos hlogx_lt1.le)
    have hlog2T_ge : 1 / 2 ≤ Real.log (2 * T) :=
      half_lt_log_two.le.trans (Real.log_le_log zero_lt_two (by linarith))
    have hrhs_ge : 1 / 2 ≤
        x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) +
          Real.log x * min T (x / nearestPrimePowerDist x) +
          Real.log (2 * T) * min T (1 / Real.log x) := by
      have hterm3 : 1 / 2 ≤ Real.log (2 * T) * min T (1 / Real.log x) := by
        simpa using mul_le_mul hlog2T_ge hmin_ge1 zero_le_one
          (le_trans (by norm_num) hlog2T_ge)
      linarith
    have hC_ge : 4 * zeroCount M ≤ C := by
      have h1 : 4 * zeroCount M ≤ 4 * zeroCount M + 1 := by linarith
      exact h1.trans (le_max_left _ _)
    calc ‖(∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) +
            ((T / (2 * Real.pi) * vonMangoldtReal x : ℝ) : ℂ)‖
        ≤ 2 * zeroCount M := hlhs
      _ = (4 * zeroCount M) * (1 / 2) := by ring
      _ ≤ C * (1 / 2) := mul_le_mul_of_nonneg_right hC_ge (by norm_num)
      _ ≤ C * _ := mul_le_mul_of_nonneg_left hrhs_ge hC_pos.le
  · push Not at hx2
    have hvm_le : |T / (2 * Real.pi) * vonMangoldtReal x| ≤ M * x := by
      have hvm_nn : 0 ≤ vonMangoldtReal x := vonMangoldtReal_nonneg x
      have hvm_x : vonMangoldtReal x ≤ x :=
        (vonMangoldtReal_le_log hx.le).trans ((Real.log_le_sub_one_of_pos hx0).trans
          (by linarith))
      rw [abs_of_nonneg (by positivity)]
      have hpi_ge1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      calc T / (2 * Real.pi) * vonMangoldtReal x
          ≤ M / 1 * x := by gcongr
        _ = M * x := by simp
    have hlhs :
        ‖(∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) +
            ((T / (2 * Real.pi) * vonMangoldtReal x : ℝ) : ℂ)‖ ≤
          (zeroCount M + M) * x := by
      calc ‖(∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) +
              ((T / (2 * Real.pi) * vonMangoldtReal x : ℝ) : ℂ)‖
          ≤ ‖∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ‖ +
              ‖((T / (2 * Real.pi) * vonMangoldtReal x : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = ‖∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ‖ +
              |T / (2 * Real.pi) * vonMangoldtReal x| := by
            rw [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ zeroCount M * x + M * x := add_le_add hsum_le hvm_le
        _ = (zeroCount M + M) * x := by ring
    have hlog4_ge : 1 ≤ Real.log (2 * x * T) := by
      have h1 : 1 ≤ Real.log 4 := by
        have : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
          norm_num
        linarith [half_lt_log_two]
      exact h1.trans (Real.log_le_log (by norm_num) (by nlinarith))
    have hll_ge : 1 / 4 ≤ Real.log (Real.log (3 * x)) :=
      one_fourth_le_log_log_three_mul hx2
    have hterm1 : x / 4 ≤ x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) := by
      calc x / 4 = x * 1 * (1 / 4) := by ring
        _ ≤ x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) := by
            gcongr
    have hrhs_ge : x / 4 ≤
        x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) +
          Real.log x * min T (x / nearestPrimePowerDist x) +
          Real.log (2 * T) * min T (1 / Real.log x) := by linarith
    have hC_ge : 4 * (zeroCount M + M) ≤ C := by
      have h1 : 4 * (zeroCount M + M) ≤ 4 * (zeroCount M + M) + 1 := by linarith
      exact h1.trans (le_max_right _ _)
    calc ‖(∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) +
            ((T / (2 * Real.pi) * vonMangoldtReal x : ℝ) : ℂ)‖
        ≤ (zeroCount M + M) * x := hlhs
      _ = (4 * (zeroCount M + M)) * (x / 4) := by ring
      _ ≤ C * (x / 4) := mul_le_mul_of_nonneg_right hC_ge (by linarith)
      _ ≤ C * _ := mul_le_mul_of_nonneg_left hrhs_ge hC_pos.le

/-- Unconditional sharpness counterexample (standard Lean axioms only): the third error term
`log(2T) * min(T, 1 / log x)` cannot be omitted from Gonek's explicit formula on `1 < x, 1 < T`,
as tested along `x(T) = exp(1 / T)` as `T → +∞`. -/
theorem not_gonek_explicit_formula_without_log_inv_term :
    ¬ ∃ C > 0, ∀ x : ℝ, 1 < x → ∀ T : ℝ, 1 < T →
      ‖(∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) +
          ((T / (2 * Real.pi) * vonMangoldtReal x : ℝ) : ℂ)‖ ≤
        C * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) +
          Real.log x * min T (x / nearestPrimePowerDist x)) := by
  rintro ⟨C, hC_pos, hbound⟩
  have hTL_pos_ev : ∀ᶠ T : ℝ in atTop, 0 < T * logScale T :=
    (eventually_ge_atTop (2 : ℝ)).mono fun T hT ↦
      mul_pos (by linarith) (logScale_pos (by linarith))
  have hratio : Tendsto (fun T : ℝ ↦ zeroCount T / (T * logScale T)) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (hTL_pos_ev.mono fun _ h ↦ h.ne')).mp
      zeroCount_isEquivalent_mul_logScale
  have hN_lower_ev : ∀ᶠ T : ℝ in atTop, (1 / 2 : ℝ) * (T * logScale T) ≤ zeroCount T := by
    filter_upwards [hTL_pos_ev, hratio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with T hTL hq
    exact ((lt_div_iff₀ hTL).mp hq).le
  have hlarge : ∀ᶠ T : ℝ in atTop, 8 * Real.pi * C * (2 * Real.log 4 + 3) < T :=
    tendsto_id.eventually_gt_atTop _
  obtain ⟨T, hT2, hN_lower, hT_large⟩ :=
    ((eventually_ge_atTop (3 : ℝ)).and (hN_lower_ev.and hlarge)).exists
  have hT_pos : 0 < T := by linarith
  have h1T : 1 < T := by linarith
  set x : ℝ := Real.exp (1 / T)
  have hx_gt1 : 1 < x := Real.one_lt_exp_iff.mpr (by positivity)
  have hx_lt2 : x < 2 := by
    have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (2 : ℝ) ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h1T_le : 1 / T ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact (Real.exp_le_exp.mpr h1T_le).trans_lt hexp_half
  have hv0 : vonMangoldtReal x = 0 := vonMangoldtReal_of_lt_two hx_lt2
  have hre_lower : (1 / 2 : ℝ) * zeroCount T ≤
      ‖(∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) +
          ((T / (2 * Real.pi) * vonMangoldtReal x : ℝ) : ℂ)‖ := by
    rw [hv0, mul_zero, Complex.ofReal_zero, add_zero]
    have hre_sum : (1 / 2 : ℝ) * zeroCount T ≤
        (∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ).re := by
      rw [zeroCount_def, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_le_sum fun ρ hρ ↦ ?_
      have hxρ_re : (1 / 2 : ℝ) ≤ ((x : ℂ) ^ ρ).re := by
        have hcp : (x : ℂ) ^ ρ = Complex.exp (((1 / T : ℝ) : ℂ) * ρ) := by
          dsimp only [x]
          exact TauCeti.ofReal_exp_cpow (1 / T) ρ
        rw [hcp, Complex.exp_re]
        have hre_nn : 0 ≤ (((1 / T : ℝ) : ℂ) * ρ).re := by
          have h0 : 0 < ρ.re := re_pos_of_mem_zetaZerosIoc hρ
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          positivity
        have hexp_ge1 : 1 ≤ Real.exp (((1 / T : ℝ) : ℂ) * ρ).re := Real.one_le_exp hre_nn
        have him_ge0 : 0 ≤ (((1 / T : ℝ) : ℂ) * ρ).im := by
          have h0 : 0 < ρ.im := (mem_zetaZerosIoc.mp hρ).2.1
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
          positivity
        have him_le : (((1 / T : ℝ) : ℂ) * ρ).im ≤ 1 := by
          have hleT : ρ.im ≤ T := (mem_zetaZerosIoc.mp hρ).2.2
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
          calc (1 / T) * ρ.im ≤ (1 / T) * T := mul_le_mul_of_nonneg_left hleT (by positivity)
            _ = 1 := one_div_mul_cancel hT_pos.ne'
        have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (((1 / T : ℝ) : ℂ) * ρ).im := by
          have hcos1 : (1 / 2 : ℝ) ≤ Real.cos 1 := by
            have h := Real.one_sub_sq_div_two_le_cos (x := 1)
            norm_num at h
            exact h
          have h1_le_pi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
          exact hcos1.trans (Real.cos_le_cos_of_nonneg_of_le_pi him_ge0 h1_le_pi him_le)
        simpa using mul_le_mul hexp_ge1 hcos_ge (by norm_num) (Real.exp_pos _).le
      have hmult_re : ((zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ).re =
          (zeroMultiplicity ρ : ℝ) * ((x : ℂ) ^ ρ).re := by simp
      rw [hmult_re, mul_comm (1 / 2 : ℝ)]
      exact mul_le_mul_of_nonneg_left hxρ_re (Nat.cast_nonneg _)
    exact hre_sum.trans (Complex.re_le_norm _)
  have hlog6_lt2 : Real.log 6 < 2 := by
    have hsq : (6 : ℝ) < Real.exp 2 := by
      have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [h2]
      have hlt : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      nlinarith
    rw [← Real.log_exp 2]
    exact Real.log_lt_log (by norm_num) hsq
  have hrhs_upper :
      x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) +
        Real.log x * min T (x / nearestPrimePowerDist x) ≤
      (2 * Real.log 4 + 3) * Real.log T := by
    have hlogT_ge1 : 1 ≤ Real.log T := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith [exp_one_lt_three])
    have hll_le1 : Real.log (Real.log (3 * x)) ≤ 1 := by
      have h1 : Real.log (3 * x) ≤ Real.exp 1 := by
        have hlog3x : Real.log (3 * x) ≤ Real.log 6 :=
          Real.log_le_log (by linarith) (by linarith)
        have h2_le_exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
        linarith
      have hpos : 0 < Real.log (3 * x) := lt_trans zero_lt_one (one_lt_log_three_mul hx_gt1.le)
      calc Real.log (Real.log (3 * x)) ≤ Real.log (Real.exp 1) := Real.log_le_log hpos h1
        _ = 1 := Real.log_exp 1
    have hll_nn : 0 ≤ Real.log (Real.log (3 * x)) := (log_log_three_mul_pos hx_gt1.le).le
    have hlog2xT_le : Real.log (2 * x * T) ≤ Real.log 4 + Real.log T := by
      calc Real.log (2 * x * T) ≤ Real.log (4 * T) := Real.log_le_log (by positivity) (by nlinarith)
        _ = Real.log 4 + Real.log T := Real.log_mul (by norm_num) hT_pos.ne'
    have hterm1 : x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) ≤
        2 * (Real.log 4 + Real.log T) := by
      have hlog2xT_nn : 0 ≤ Real.log (2 * x * T) := Real.log_nonneg (by nlinarith)
      calc x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))
          ≤ 2 * (Real.log 4 + Real.log T) * 1 := by gcongr
        _ = 2 * (Real.log 4 + Real.log T) := mul_one _
    have hterm2 : Real.log x * min T (x / nearestPrimePowerDist x) ≤ 1 := by
      have hlogx_eq : Real.log x = 1 / T := by simp [x]
      have hmin_le : min T (x / nearestPrimePowerDist x) ≤ T := min_le_left _ _
      rw [hlogx_eq]
      calc (1 / T) * min T (x / nearestPrimePowerDist x) ≤ (1 / T) * T :=
            mul_le_mul_of_nonneg_left hmin_le (by positivity)
        _ = 1 := one_div_mul_cancel hT_pos.ne'
    calc x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) +
          Real.log x * min T (x / nearestPrimePowerDist x)
        ≤ 2 * (Real.log 4 + Real.log T) + 1 := add_le_add hterm1 hterm2
      _ = 2 * Real.log 4 + 2 * Real.log T + 1 := by ring
      _ ≤ 2 * Real.log 4 * Real.log T + 2 * Real.log T + 1 * Real.log T := by
          have h4_nn : 0 ≤ 2 * Real.log 4 := by positivity
          exact add_le_add
            (add_le_add (le_mul_of_one_le_right h4_nn hlogT_ge1) le_rfl)
            (le_mul_of_one_le_right zero_le_one hlogT_ge1)
      _ = (2 * Real.log 4 + 3) * Real.log T := by ring
  have hmain := hbound x hx_gt1 T h1T
  have hstep1 : T / (8 * Real.pi) * Real.log T ≤ (1 / 2 : ℝ) * zeroCount T := by
    calc T / (8 * Real.pi) * Real.log T
        = (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (T * logScale T)) := by rw [logScale_def]; ring
      _ ≤ (1 / 2 : ℝ) * zeroCount T := mul_le_mul_of_nonneg_left hN_lower (by norm_num)
  have hstep2 : T / (8 * Real.pi) * Real.log T ≤ C * ((2 * Real.log 4 + 3) * Real.log T) :=
    hstep1.trans (hre_lower.trans (hmain.trans (mul_le_mul_of_nonneg_left hrhs_upper hC_pos.le)))
  have hlogT_pos : 0 < Real.log T := Real.log_pos h1T
  have hstep3 : T / (8 * Real.pi) ≤ C * (2 * Real.log 4 + 3) := by
    exact le_of_mul_le_mul_right (hstep2.trans_eq (by ring)) hlogT_pos
  have hstep4 : T ≤ 8 * Real.pi * C * (2 * Real.log 4 + 3) := by
    rw [div_le_iff₀ (by positivity)] at hstep3
    linarith
  linarith

/-- Boundary sharpness for `1 < x`: Gonek's explicit formula fails if `1 < x` is relaxed to
`0 < x`, as witnessed at `x = 1 / 2, T = 2` where every error term on the right-hand side is
strictly negative. -/
theorem not_gonek_explicit_formula_of_zero_lt_x :
    ¬ ∃ C > 0, ∀ x : ℝ, 0 < x → ∀ T : ℝ, 1 < T →
      ‖(∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) +
          ((T / (2 * Real.pi) * vonMangoldtReal x : ℝ) : ℂ)‖ ≤
        C * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) +
          Real.log x * min T (x / nearestPrimePowerDist x) +
          Real.log (2 * T) * min T (1 / Real.log x)) := by
  rintro ⟨C, hC_pos, hbound⟩
  have hinst := hbound (1 / 2) (by norm_num) 2 (by norm_num)
  have hnorm_nn : 0 ≤
      ‖(∑ ρ ∈ zetaZerosIoc 2, (zeroMultiplicity ρ : ℂ) * ((1 / 2 : ℝ) : ℂ) ^ ρ) +
          ((2 / (2 * Real.pi) * vonMangoldtReal (1 / 2) : ℝ) : ℂ)‖ := norm_nonneg _
  have hlog_half_neg : Real.log (1 / 2 : ℝ) < 0 :=
    Real.log_neg (by norm_num) (by norm_num)
  have hterm1_neg :
      (1 / 2 : ℝ) * Real.log (2 * (1 / 2 : ℝ) * 2) * Real.log (Real.log (3 * (1 / 2 : ℝ))) < 0 := by
    have hlog2 : 0 < Real.log (2 * (1 / 2 : ℝ) * 2) := by
      norm_num
      exact Real.log_pos one_lt_two
    have hlog32 : 0 < Real.log (3 * (1 / 2 : ℝ)) := by
      norm_num
      exact Real.log_pos (by norm_num)
    have hlog32_lt1 : Real.log (3 * (1 / 2 : ℝ)) < 1 := by
      norm_num
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (by norm_num) (by linarith [Real.add_one_lt_exp one_ne_zero])
    have hll_neg : Real.log (Real.log (3 * (1 / 2 : ℝ))) < 0 :=
      Real.log_neg hlog32 hlog32_lt1
    exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) hlog2) hll_neg
  have hterm2_neg :
      Real.log (1 / 2 : ℝ) * min 2 ((1 / 2 : ℝ) / nearestPrimePowerDist (1 / 2)) < 0 := by
    have hdist : 0 < nearestPrimePowerDist (1 / 2) := nearestPrimePowerDist_pos _
    have hmin : 0 < min (2 : ℝ) ((1 / 2 : ℝ) / nearestPrimePowerDist (1 / 2)) :=
      lt_min (by norm_num) (by positivity)
    exact mul_neg_of_neg_of_pos hlog_half_neg hmin
  have hterm3_neg :
      Real.log (2 * 2 : ℝ) * min 2 (1 / Real.log (1 / 2 : ℝ)) < 0 := by
    have hlog4 : 0 < Real.log (2 * 2 : ℝ) := Real.log_pos (by norm_num)
    have hinv_neg : 1 / Real.log (1 / 2 : ℝ) < 0 := one_div_neg.mpr hlog_half_neg
    have hmin_neg : min 2 (1 / Real.log (1 / 2 : ℝ)) < 0 :=
      lt_of_le_of_lt (min_le_right _ _) hinv_neg
    exact mul_neg_of_pos_of_neg hlog4 hmin_neg
  linarith [mul_neg_of_pos_of_neg hC_pos (by linarith :
    (1 / 2 : ℝ) * Real.log (2 * (1 / 2 : ℝ) * 2) * Real.log (Real.log (3 * (1 / 2 : ℝ))) +
      Real.log (1 / 2 : ℝ) * min 2 ((1 / 2 : ℝ) / nearestPrimePowerDist (1 / 2)) +
      Real.log (2 * 2 : ℝ) * min 2 (1 / Real.log (1 / 2 : ℝ)) < 0)]

/-- Boundary sharpness for `1 < T`: Gonek's explicit formula fails if `1 < T` is relaxed to
`0 < T`, as witnessed at `x = 2, T = 1 / 100` where the right-hand side is strictly negative. -/
theorem not_gonek_explicit_formula_of_zero_lt_T :
    ¬ ∃ C > 0, ∀ x : ℝ, 1 < x → ∀ T : ℝ, 0 < T →
      ‖(∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) +
          ((T / (2 * Real.pi) * vonMangoldtReal x : ℝ) : ℂ)‖ ≤
        C * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) +
          Real.log x * min T (x / nearestPrimePowerDist x) +
          Real.log (2 * T) * min T (1 / Real.log x)) := by
  rintro ⟨C, hC_pos, hbound⟩
  have hinst := hbound 2 (by norm_num) (1 / 100) (by norm_num)
  have hterm1_lt :
      2 * Real.log (2 * 2 * (1 / 100 : ℝ)) * Real.log (Real.log (3 * 2)) < -1 := by
    have hlog_lt : Real.log (2 * 2 * (1 / 100 : ℝ)) < -2 := by
      have hexp2_lt : Real.exp 2 < 25 := by
        have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
          rw [← Real.exp_nat_mul]
          norm_num
        rw [h2]
        nlinarith [exp_one_lt_three, Real.exp_pos 1]
      have h2_lt_log25 : 2 < Real.log 25 := by
        rw [← Real.log_exp 2]
        exact Real.log_lt_log (Real.exp_pos 2) hexp2_lt
      have heq : 2 * 2 * (1 / 100 : ℝ) = (25 : ℝ)⁻¹ := by norm_num
      rw [heq, Real.log_inv]
      linarith
    have hll_gt : (1 / 4 : ℝ) < Real.log (Real.log (3 * 2)) := by
      norm_num
      exact one_fourth_lt_log_log_six
    nlinarith
  have hterm2_lt :
      Real.log 2 * min (1 / 100 : ℝ) (2 / nearestPrimePowerDist 2) < 1 / 100 := by
    have hmin_le : min (1 / 100 : ℝ) (2 / nearestPrimePowerDist 2) ≤ 1 / 100 := min_le_left _ _
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    calc Real.log 2 * min (1 / 100 : ℝ) (2 / nearestPrimePowerDist 2)
        ≤ Real.log 2 * (1 / 100) := mul_le_mul_of_nonneg_left hmin_le hlog2_pos.le
      _ < 1 * (1 / 100) := mul_lt_mul_of_pos_right log_two_lt_one (by norm_num)
      _ = 1 / 100 := one_mul _
  have hterm3_neg :
      Real.log (2 * (1 / 100 : ℝ)) * min (1 / 100) (1 / Real.log 2) < 0 := by
    have hlog_neg : Real.log (2 * (1 / 100 : ℝ)) < 0 :=
      Real.log_neg (by norm_num) (by norm_num)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hmin_pos : 0 < min (1 / 100 : ℝ) (1 / Real.log 2) :=
      lt_min (by norm_num) (one_div_pos.mpr hlog2_pos)
    exact mul_neg_of_neg_of_pos hlog_neg hmin_pos
  have hsum_neg :
      2 * Real.log (2 * 2 * (1 / 100 : ℝ)) * Real.log (Real.log (3 * 2)) +
        Real.log 2 * min (1 / 100 : ℝ) (2 / nearestPrimePowerDist 2) +
        Real.log (2 * (1 / 100 : ℝ)) * min (1 / 100) (1 / Real.log 2) < 0 := by
    linarith
  have hrhs_nn :
      0 ≤ C * (2 * Real.log (2 * 2 * (1 / 100 : ℝ)) * Real.log (Real.log (3 * 2)) +
        Real.log 2 * min (1 / 100 : ℝ) (2 / nearestPrimePowerDist 2) +
        Real.log (2 * (1 / 100 : ℝ)) * min (1 / 100) (1 / Real.log 2)) :=
    (norm_nonneg _).trans hinst
  have hrhs_neg := mul_neg_of_pos_of_neg hC_pos hsum_neg
  exact not_lt_of_ge hrhs_nn hrhs_neg

/-! ## Gonek's Uniform Explicit Formula and Inverse-Power Corollary -/

private lemma one_twentieth_le_log_log_three_mul {x : ℝ} (hx : 1 < x) :
    (1 / 20 : ℝ) ≤ Real.log (Real.log (3 * x)) := by
  have hexp12 : Real.exp (1 / 12 : ℝ) < 12 / 11 := by
    have h := Real.add_one_lt_exp (by norm_num : -(1 / 12 : ℝ) ≠ 0)
    rw [Real.exp_neg] at h
    have hpos : 0 < Real.exp (1 / 12 : ℝ) := Real.exp_pos _
    have h1 : (11 / 12 : ℝ) < (Real.exp (1 / 12 : ℝ))⁻¹ := by linarith
    rw [lt_inv_comm₀ (by norm_num) hpos] at h1
    linarith
  have hexp13 : Real.exp (13 / 12 : ℝ) < 3 := by
    rw [show (13 / 12 : ℝ) = 1 + 1 / 12 by norm_num, Real.exp_add]
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos 1, Real.exp_pos (1 / 12 : ℝ)]
  have hlog3 : (13 / 12 : ℝ) < Real.log 3 := by
    rw [← Real.log_exp (13 / 12 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) hexp13
  have hlog3x : (13 / 12 : ℝ) < Real.log (3 * x) :=
    hlog3.trans (Real.log_lt_log (by norm_num) (by linarith))
  have hexp20 : Real.exp (1 / 20 : ℝ) < 20 / 19 := by
    have h := Real.add_one_lt_exp (by norm_num : -(1 / 20 : ℝ) ≠ 0)
    rw [Real.exp_neg] at h
    have hpos : 0 < Real.exp (1 / 20 : ℝ) := Real.exp_pos _
    have h1 : (19 / 20 : ℝ) < (Real.exp (1 / 20 : ℝ))⁻¹ := by linarith
    rw [lt_inv_comm₀ (by norm_num) hpos] at h1
    linarith
  have hexp20_lt : Real.exp (1 / 20 : ℝ) < 13 / 12 := lt_trans hexp20 (by norm_num)
  have hll : (1 / 20 : ℝ) < Real.log (Real.log (3 * x)) := by
    rw [← Real.log_exp (1 / 20 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) (hexp20_lt.trans hlog3x)
  exact hll.le

private lemma norm_sum_zetaZerosIoc_sdiff_le {x T₁ T₂ : ℝ} (hx : 1 < x) (hT : T₁ ≤ T₂) :
    ‖∑ ρ ∈ zetaZerosIoc T₂ \ zetaZerosIoc T₁, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ‖ ≤
      (zeroCount T₂ - zeroCount T₁) * x := by
  have hx0 : 0 < x := by linarith
  have hsub : zetaZerosIoc T₁ ⊆ zetaZerosIoc T₂ := zetaZerosIoc_mono hT
  calc ‖∑ ρ ∈ zetaZerosIoc T₂ \ zetaZerosIoc T₁, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ‖
      ≤ ∑ ρ ∈ zetaZerosIoc T₂ \ zetaZerosIoc T₁,
          ‖(zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ‖ := norm_sum_le _ _
    _ ≤ ∑ ρ ∈ zetaZerosIoc T₂ \ zetaZerosIoc T₁, (zeroMultiplicity ρ : ℝ) * x := by
          refine Finset.sum_le_sum fun ρ hρ ↦ ?_
          have hρ2 : ρ ∈ zetaZerosIoc T₂ := (Finset.mem_sdiff.mp hρ).1
          rw [norm_mul, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
          have hre1 : ρ.re ≤ 1 := (re_lt_one_of_mem_zetaZerosIoc hρ2).le
          have hxr : x ^ ρ.re ≤ x := by
            simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx.le hre1
          exact mul_le_mul_of_nonneg_left hxr (Nat.cast_nonneg _)
    _ = (∑ ρ ∈ zetaZerosIoc T₂ \ zetaZerosIoc T₁, (zeroMultiplicity ρ : ℝ)) * x := by
          rw [Finset.sum_mul]
    _ = (zeroCount T₂ - zeroCount T₁) * x := by
          rw [zeroCount_def, zeroCount_def, Finset.sum_sdiff_eq_sub hsub]

private lemma gonek_combine_six {A B C D E F cr cl ct cb cz cu T1 T2 T3 : ℝ}
    (hcr : 0 ≤ cr) (hcl : 0 ≤ cl) (hct : 0 ≤ ct) (hcb : 0 ≤ cb) (hcz : 0 ≤ cz) (hcu : 0 ≤ cu)
    (hT2 : 0 ≤ T2) (hT3 : 0 ≤ T3)
    (hA : A ≤ cr * (T1 + T2)) (hB : B ≤ 4 * cl * (T1 + T3))
    (hC : C ≤ 2 * ct * T1) (hD : D ≤ 20 * cb * T1)
    (hE : E ≤ 20 * cz * T1) (hF : F ≤ 20 * cu * T1) :
    A + B + C + D + E + F ≤ (cr + 4 * cl + 2 * ct + 20 * (cb + cz + cu)) * (T1 + T2 + T3) := by
  have hp1 : cr * (T1 + T2) ≤ cr * (T1 + T2 + T3) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hT3) hcr
  have hp2 : 4 * cl * (T1 + T3) ≤ 4 * cl * (T1 + T2 + T3) :=
    mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right hT2).trans_eq (by rw [add_assoc, add_comm T3 T2, ← add_assoc]))
      (by positivity)
  have hp3 : (2 * ct + 20 * cb + 20 * cz + 20 * cu) * T1 ≤
      (2 * ct + 20 * cb + 20 * cz + 20 * cu) * (T1 + T2 + T3) :=
    mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (add_nonneg hT2 hT3)).trans_eq (add_assoc _ _ _).symm)
      (by positivity)
  calc A + B + C + D + E + F
      ≤ cr * (T1 + T2) + 4 * cl * (T1 + T3) + 2 * ct * T1 + 20 * cb * T1 + 20 * cz * T1 +
          20 * cu * T1 := by linarith
    _ = cr * (T1 + T2) + 4 * cl * (T1 + T3) +
          (2 * ct + 20 * cb + 20 * cz + 20 * cu) * T1 := by ring
    _ ≤ cr * (T1 + T2 + T3) + 4 * cl * (T1 + T2 + T3) +
          (2 * ct + 20 * cb + 20 * cz + 20 * cu) * (T1 + T2 + T3) :=
        add_le_add (add_le_add hp1 hp2) hp3
    _ = (cr + 4 * cl + 2 * ct + 20 * (cb + cz + cu)) * (T1 + T2 + T3) := by ring

private lemma norm_sum_zetaZerosIoc_le {x T : ℝ} (hx : 1 < x) :
    ‖∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ‖ ≤ zeroCount T * x := by
  have hx0 : 0 < x := by linarith
  calc ‖∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ‖
      ≤ ∑ ρ ∈ zetaZerosIoc T, ‖(zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ‖ := norm_sum_le _ _
    _ ≤ ∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℝ) * x := by
          refine Finset.sum_le_sum fun ρ hρ ↦ ?_
          rw [norm_mul, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
          have hre1 : ρ.re ≤ 1 := (re_lt_one_of_mem_zetaZerosIoc hρ).le
          have hxr : x ^ ρ.re ≤ x := by
            simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx.le hre1
          exact mul_le_mul_of_nonneg_left hxr (Nat.cast_nonneg _)
    _ = zeroCount T * x := by rw [zeroCount_def, Finset.sum_mul]

/-- **Gonek's Uniform Explicit Formula for Zeta Zero Sums** (Gonek 1993, Theorem 1).
There exists an absolute constant `C > 0` such that for all real `x > 1` and `T > 1`,
`‖∑_{0 < γ ≤ T} m_ρ x^ρ + (T / (2 π)) Λ(x)‖` is bounded by
`C * (x log(2 x T) log log(3 x) + log x · min(T, x / ⟨x⟩) + log(2 T) · min(T, 1 / log x))`,
where `Λ(x)` is `vonMangoldtReal x` and `⟨x⟩ = nearestPrimePowerDist x` is the distance from `x`
to the nearest prime power `q ≠ x`.
Proved unconditionally under standard Lean axioms by shifting `(-ζ'/ζ)(s) x^s` across the
rectangle `[1 - c, c] × [t₀, T']` with `c = 1 + 1 / log(3 x)`. -/
theorem gonek_zetaZero_cpow_sum_explicit_formula :
    ∃ C > 0, ∀ x : ℝ, 1 < x → ∀ T : ℝ, 1 < T →
      ‖(∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) +
          ((T / (2 * Real.pi) * vonMangoldtReal x : ℝ) : ℂ)‖ ≤
        C * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) +
          Real.log x * min T (x / nearestPrimePowerDist x) +
          Real.log (2 * T) * min T (1 / Real.log x)) := by
  obtain ⟨C_low, hC_low_pos, hlow⟩ := exists_gonek_explicit_formula_of_le 20
  obtain ⟨_, _, hgood⟩ := _root_.RiemannZeta.exists_good_height_and_logDeriv_bound
  obtain ⟨t₀, ht₀_lo, ht₀_hi', hno₀, _⟩ := hgood 2 le_rfl
  have ht₀_hi : t₀ ≤ 3 := by linarith
  obtain ⟨C_right, hC_right_pos, hright⟩ :=
    PaperLib.RiemannZeta.LandauGonek.exists_right_line_gonek_integral_sub_le
  obtain ⟨C_bot, hC_bot_pos, hbot⟩ :=
    PaperLib.RiemannZeta.LandauGonek.exists_bottom_horiz_gonek_integral_le ht₀_lo hno₀
  obtain ⟨C_top, hC_top_pos, htop⟩ :=
    PaperLib.RiemannZeta.LandauGonek.exists_top_horiz_gonek_integral_le
  obtain ⟨C_left, hC_left_pos, hleft⟩ :=
    PaperLib.RiemannZeta.LandauGonek.exists_left_line_gonek_integral_le
  obtain ⟨C_unit, hC_unit_pos, hunit⟩ := exists_zeroCount_unit_diff_le_log
  set C_hi : ℝ :=
    C_right + 4 * C_left + 2 * C_top + 20 * (C_bot + zeroCount 3 + C_unit)
  refine ⟨max C_low C_hi, lt_of_lt_of_le hC_low_pos (le_max_left _ _), fun x hx T hT ↦ ?_⟩
  obtain ⟨ht1_nn, ht2_nn, ht3_nn⟩ := gonek_error_terms_nonneg hx hT
  have hE_nn : 0 ≤ x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) +
      Real.log x * min T (x / nearestPrimePowerDist x) +
      Real.log (2 * T) * min T (1 / Real.log x) := by linarith
  by_cases hT20 : T ≤ 20
  · exact (hlow x hx T hT hT20).trans
      (mul_le_mul_of_nonneg_right (le_max_left C_low C_hi) hE_nn)
  · push Not at hT20
    have hT20_le : 20 ≤ T := hT20.le
    obtain ⟨T', hT'_lo, hT'_hi, hno', _⟩ := hgood T (by linarith)
    have hT'20 : 20 ≤ T' := hT20_le.trans hT'_lo
    have hT'_le_2T : T' ≤ 2 * T := by linarith
    set c : ℝ := 1 + 1 / Real.log (3 * x)
    set a : ℝ := 1 - c
    have hsub₁ : zetaZerosIoc t₀ ⊆ zetaZerosIoc T := zetaZerosIoc_mono (by linarith)
    have hsub₂ : zetaZerosIoc T ⊆ zetaZerosIoc T' := zetaZerosIoc_mono hT'_lo
    have hsub₀ : zetaZerosIoc t₀ ⊆ zetaZerosIoc T' := hsub₁.trans hsub₂
    have hsum_decomp :
        (∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) =
          (∑ ρ ∈ zetaZerosIoc T' \ zetaZerosIoc t₀, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) +
            (∑ ρ ∈ zetaZerosIoc t₀, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) -
            (∑ ρ ∈ zetaZerosIoc T' \ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) := by
      have h1 :
          (∑ ρ ∈ zetaZerosIoc T' \ zetaZerosIoc t₀, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) +
            (∑ ρ ∈ zetaZerosIoc t₀, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) =
            ∑ ρ ∈ zetaZerosIoc T', (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ :=
        Finset.sum_sdiff hsub₀
      have h2 :
          (∑ ρ ∈ zetaZerosIoc T' \ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) +
            (∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) =
            ∑ ρ ∈ zetaZerosIoc T', (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ :=
        Finset.sum_sdiff hsub₂
      exact eq_sub_of_add_eq' (h2.trans h1.symm)
    have hcont := PaperLib.RiemannZeta.LandauGonek.gonek_contour_identity hx ht₀_lo ht₀_hi
      hT'20 hno₀ hno'
    dsimp only at hcont
    set mainTerm : ℝ := if (⌊x⌋₊ : ℝ) = x then (T / (2 * Real.pi)) * (Λ ⌊x⌋₊ : ℝ) else 0
    have hmain_eq : T / (2 * Real.pi) * vonMangoldtReal x = mainTerm := by
      dsimp only [mainTerm]
      rw [vonMangoldtReal_def]
      split_ifs <;> ring
    set I_right : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ t in t₀..T', (-logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I)) *
        (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I))
    set I_left : ℂ := ∫ t in t₀..T', (-logDeriv riemannZeta ((a : ℂ) + (t : ℂ) * I)) *
      (x : ℂ) ^ ((a : ℂ) + (t : ℂ) * I)
    set I_top : ℂ := ∫ σ in a..c, (-logDeriv riemannZeta ((σ : ℂ) + (T' : ℂ) * I)) *
      (x : ℂ) ^ ((σ : ℂ) + (T' : ℂ) * I)
    set I_bot : ℂ := ∫ σ in a..c, (-logDeriv riemannZeta ((σ : ℂ) + (t₀ : ℂ) * I)) *
      (x : ℂ) ^ ((σ : ℂ) + (t₀ : ℂ) * I)
    have hsplit :
        (∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) +
            ((T / (2 * Real.pi) * vonMangoldtReal x : ℝ) : ℂ) =
          -(I_right - (mainTerm : ℂ)) +
            ((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_left +
            (2 * (Real.pi : ℂ) * I)⁻¹ * I_top -
            (2 * (Real.pi : ℂ) * I)⁻¹ * I_bot +
            (∑ ρ ∈ zetaZerosIoc t₀, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) -
            (∑ ρ ∈ zetaZerosIoc T' \ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) := by
      rw [hsum_decomp, hcont, hmain_eq]
      dsimp only [I_right, I_left, I_top, I_bot, c, a]
      ring
    have hpi_inv_le : (2 * Real.pi : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
    have hnorm_2pi_inv : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ ≤ 1 := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact hpi_inv_le
    have hnorm_2piI_inv : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ ≤ 1 := by
      rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
      exact hpi_inv_le
    have hbd_right :
        ‖-(I_right - (mainTerm : ℂ))‖ ≤
          C_right * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) +
            Real.log x * min T (x / nearestPrimePowerDist x)) := by
      rw [norm_neg]
      exact hright x hx t₀ T T' ht₀_lo ht₀_hi hT20_le hT'_lo hT'_hi
        (nearestPrimePowerDist x) (nearestPrimePowerDist_pos x)
        (fun q hq hne ↦ nearestPrimePowerDist_le hq hne)
    have hlog2T'_le : Real.log (2 * T') ≤ 2 * Real.log (2 * T) := by
      have h1 : 2 * T' ≤ (2 * T) ^ 2 := by nlinarith
      calc Real.log (2 * T') ≤ Real.log ((2 * T) ^ 2) := Real.log_le_log (by positivity) h1
        _ = 2 * Real.log (2 * T) := by rw [Real.log_pow]; norm_num
    have hlog2xT'_le : Real.log (2 * x * T') ≤ 2 * Real.log (2 * x * T) := by
      have h1 : 2 * x * T' ≤ (2 * x * T) ^ 2 := by
        calc 2 * x * T' ≤ 2 * x * (2 * T) := by gcongr
          _ = (2 * x * T) * 2 := by ring
          _ ≤ (2 * x * T) * (2 * x * T) := by gcongr; nlinarith
          _ = (2 * x * T) ^ 2 := by ring
      calc Real.log (2 * x * T') ≤ Real.log ((2 * x * T) ^ 2) :=
            Real.log_le_log (by positivity) h1
        _ = 2 * Real.log (2 * x * T) := by rw [Real.log_pow]; norm_num
    have hlogx_pos : 0 < Real.log x := Real.log_pos hx
    have hmin_T'_le : min T' (1 / Real.log x) ≤ 2 * min T (1 / Real.log x) := by
      have h1 : min T' (1 / Real.log x) ≤ 2 * T := (min_le_left _ _).trans hT'_le_2T
      have h2 : min T' (1 / Real.log x) ≤ 2 * (1 / Real.log x) :=
        (min_le_right _ _).trans (by linarith [one_div_pos.mpr hlogx_pos])
      rcases le_total T (1 / Real.log x) with h | h
      · rw [min_eq_left h]; exact h1
      · rw [min_eq_right h]; exact h2
    have hll_ge : (1 / 20 : ℝ) ≤ Real.log (Real.log (3 * x)) :=
      one_twentieth_le_log_log_three_mul hx
    have hlog2xT_ge1 : 1 ≤ Real.log (2 * x * T) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by nlinarith [exp_one_lt_three])
    have hlogT_le : Real.log T ≤ Real.log (2 * x * T) :=
      Real.log_le_log (by linarith) (by nlinarith)
    have hlog2T_le : Real.log (2 * T) ≤ Real.log (2 * x * T) :=
      Real.log_le_log (by linarith) (by nlinarith)
    have hx_le_term1 : x ≤ 20 * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) := by
      have h1 : x * 1 * (1 / 20) ≤
          x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) := by gcongr
      linarith
    have hxlogT_le_term1 :
        x * Real.log T ≤ 20 * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) := by
      have h1 : x * Real.log T * (1 / 20) ≤
          x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) := by
        have : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
        gcongr
      linarith
    have hbd_left :
        ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_left‖ ≤
          4 * C_left * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) +
            Real.log (2 * T) * min T (1 / Real.log x)) := by
      rw [norm_mul]
      have h1 := hleft x hx t₀ T' ht₀_lo ht₀_hi hT'20
      have h2 : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ * ‖I_left‖ ≤ ‖I_left‖ := by
        simpa using mul_le_mul_of_nonneg_right hnorm_2pi_inv (norm_nonneg I_left)
      have : 0 ≤ Real.log (Real.log (3 * x)) := by linarith
      have hlog2T'_nn : 0 ≤ Real.log (2 * T') := Real.log_nonneg (by linarith)
      have : 0 ≤ min T (1 / Real.log x) :=
        le_min (by linarith) (div_nonneg zero_le_one hlogx_pos.le)
      have hterm_a : x * Real.log (2 * x * T') * Real.log (Real.log (3 * x)) ≤
          4 * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) := by
        have hmul : x * Real.log (2 * x * T') * Real.log (Real.log (3 * x)) ≤
            x * (2 * Real.log (2 * x * T)) * Real.log (Real.log (3 * x)) := by gcongr
        linarith
      have hterm_b : Real.log (2 * T') * min T' (1 / Real.log x) ≤
          4 * (Real.log (2 * T) * min T (1 / Real.log x)) := by
        have hmul : Real.log (2 * T') * min T' (1 / Real.log x) ≤
            (2 * Real.log (2 * T)) * (2 * min T (1 / Real.log x)) :=
          mul_le_mul hlog2T'_le hmin_T'_le
            (le_min (by linarith) (div_nonneg zero_le_one hlogx_pos.le))
            (by linarith [Real.log_nonneg (by linarith : 1 ≤ 2 * T)])
        linarith
      calc ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ * ‖I_left‖
          ≤ ‖I_left‖ := h2
        _ ≤ C_left * (x * Real.log (2 * x * T') * Real.log (Real.log (3 * x)) +
              Real.log (2 * T') * min T' (1 / Real.log x)) := h1
        _ ≤ C_left * (4 * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) +
              4 * (Real.log (2 * T) * min T (1 / Real.log x))) := by gcongr
        _ = 4 * C_left * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) +
              Real.log (2 * T) * min T (1 / Real.log x)) := by ring
    have hbd_top :
        ‖(2 * (Real.pi : ℂ) * I)⁻¹ * I_top‖ ≤
          2 * C_top * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) := by
      rw [norm_mul]
      have h1 := htop x hx T' hT'20 hno'
      have h2 : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ * ‖I_top‖ ≤ ‖I_top‖ := by
        simpa using mul_le_mul_of_nonneg_right hnorm_2piI_inv (norm_nonneg I_top)
      have : 0 ≤ Real.log (Real.log (3 * x)) := by linarith
      calc ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ * ‖I_top‖
          ≤ ‖I_top‖ := h2
        _ ≤ C_top * x * Real.log (2 * T') * Real.log (Real.log (3 * x)) := h1
        _ ≤ C_top * x * (2 * Real.log (2 * x * T)) * Real.log (Real.log (3 * x)) := by
              have hle : Real.log (2 * T') ≤ 2 * Real.log (2 * x * T) := by linarith
              gcongr
        _ = 2 * C_top * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) := by ring
    have hbd_bot :
        ‖(2 * (Real.pi : ℂ) * I)⁻¹ * I_bot‖ ≤
          20 * C_bot * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) := by
      rw [norm_mul]
      have h1 := hbot x hx
      have h2 : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ * ‖I_bot‖ ≤ ‖I_bot‖ := by
        simpa using mul_le_mul_of_nonneg_right hnorm_2piI_inv (norm_nonneg I_bot)
      calc ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ * ‖I_bot‖
          ≤ ‖I_bot‖ := h2
        _ ≤ C_bot * x := h1
        _ ≤ C_bot * (20 * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)))) := by gcongr
        _ = 20 * C_bot * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) := by ring
    have hbd_low_zeros :
        ‖∑ ρ ∈ zetaZerosIoc t₀, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ‖ ≤
          20 * zeroCount 3 * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) := by
      have h1 : ‖∑ ρ ∈ zetaZerosIoc t₀, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ‖ ≤
          zeroCount 3 * x :=
        (norm_sum_zetaZerosIoc_le hx).trans
          (mul_le_mul_of_nonneg_right (zeroCount_mono ht₀_hi) (by linarith))
      have hzc : 0 ≤ zeroCount 3 := zeroCount_nonneg 3
      calc ‖∑ ρ ∈ zetaZerosIoc t₀, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ‖
          ≤ zeroCount 3 * x := h1
        _ ≤ zeroCount 3 * (20 * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)))) := by
              gcongr
        _ = 20 * zeroCount 3 * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) := by ring
    have hbd_top_zeros :
        ‖∑ ρ ∈ zetaZerosIoc T' \ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ‖ ≤
          20 * C_unit * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) := by
      have hdiff : zeroCount T' - zeroCount T ≤ C_unit * Real.log T :=
        (sub_le_sub_right (zeroCount_mono hT'_hi) _).trans (hunit T (by linarith))
      have h1 : ‖∑ ρ ∈ zetaZerosIoc T' \ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ‖ ≤
          C_unit * (x * Real.log T) := by
        calc ‖∑ ρ ∈ zetaZerosIoc T' \ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ‖
            ≤ (zeroCount T' - zeroCount T) * x := norm_sum_zetaZerosIoc_sdiff_le hx hT'_lo
          _ ≤ (C_unit * Real.log T) * x := mul_le_mul_of_nonneg_right hdiff (by linarith)
          _ = C_unit * (x * Real.log T) := by ring
      calc ‖∑ ρ ∈ zetaZerosIoc T' \ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ‖
          ≤ C_unit * (x * Real.log T) := h1
        _ ≤ C_unit * (20 * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)))) := by gcongr
        _ = 20 * C_unit * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) := by ring
    have htri :
        ‖(∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ) +
            ((T / (2 * Real.pi) * vonMangoldtReal x : ℝ) : ℂ)‖ ≤
          ‖-(I_right - (mainTerm : ℂ))‖ +
            ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_left‖ +
            ‖(2 * (Real.pi : ℂ) * I)⁻¹ * I_top‖ +
            ‖(2 * (Real.pi : ℂ) * I)⁻¹ * I_bot‖ +
            ‖∑ ρ ∈ zetaZerosIoc t₀, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ‖ +
            ‖∑ ρ ∈ zetaZerosIoc T' \ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ‖ := by
      rw [hsplit]
      have h1 := norm_sub_le
        (-(I_right - (mainTerm : ℂ)) + ((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_left +
          (2 * (Real.pi : ℂ) * I)⁻¹ * I_top - (2 * (Real.pi : ℂ) * I)⁻¹ * I_bot +
          (∑ ρ ∈ zetaZerosIoc t₀, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ))
        (∑ ρ ∈ zetaZerosIoc T' \ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ)
      have h2 := norm_add_le
        (-(I_right - (mainTerm : ℂ)) + ((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_left +
          (2 * (Real.pi : ℂ) * I)⁻¹ * I_top - (2 * (Real.pi : ℂ) * I)⁻¹ * I_bot)
        (∑ ρ ∈ zetaZerosIoc t₀, (zeroMultiplicity ρ : ℂ) * (x : ℂ) ^ ρ)
      have h3 := norm_sub_le
        (-(I_right - (mainTerm : ℂ)) + ((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_left +
          (2 * (Real.pi : ℂ) * I)⁻¹ * I_top)
        ((2 * (Real.pi : ℂ) * I)⁻¹ * I_bot)
      have h4 := norm_add_le
        (-(I_right - (mainTerm : ℂ)) + ((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_left)
        ((2 * (Real.pi : ℂ) * I)⁻¹ * I_top)
      have h5 := norm_add_le (-(I_right - (mainTerm : ℂ))) (((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_left)
      linarith
    have hcomb := gonek_combine_six hC_right_pos.le hC_left_pos.le hC_top_pos.le hC_bot_pos.le
      (zeroCount_nonneg 3) hC_unit_pos.le ht2_nn ht3_nn
      hbd_right hbd_left hbd_top hbd_bot hbd_low_zeros hbd_top_zeros
    exact (htri.trans hcomb).trans
      (mul_le_mul_of_nonneg_right (le_max_right C_low C_hi) hE_nn)

/-- Unconditional integer-base reciprocal-power explicit formula (deduced from
`gonek_zetaZero_cpow_sum_explicit_formula` via functional-equation reflection `ρ ↦ 1 - conj ρ`):
there exists `C > 0` such that for all real `T > 1` and integers `m ≥ 2`,
`‖∑_{0 < γ ≤ T} m_ρ m^{-ρ} + (T / (2 π)) (Λ(m) / m)‖ ≤ C log(2 m T) log log(3 m)`. -/
theorem exists_norm_sum_zetaZerosIoc_cpow_neg_sub_le :
    ∃ C > 0, ∀ T : ℝ, 1 < T → ∀ m : ℕ, 2 ≤ m →
      ‖(∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (m : ℂ) ^ (-ρ)) +
          ((T / (2 * Real.pi) * ((Λ m : ℝ) / (m : ℝ)) : ℝ) : ℂ)‖ ≤
        C * Real.log (2 * (m : ℝ) * T) * Real.log (Real.log (3 * (m : ℝ))) := by
  obtain ⟨C₀, hC₀_pos, hGonek⟩ := gonek_zetaZero_cpow_sum_explicit_formula
  refine ⟨9 * C₀, by positivity, fun T hT m hm ↦ ?_⟩
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1 : (1 : ℝ) < (m : ℝ) := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hrefl := sum_zetaZerosIoc_cpow_neg_eq hm_pos T
  simp only [Complex.ofReal_natCast] at hrefl
  have hsymm :
      (∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (m : ℂ) ^ (-ρ)) +
          ((T / (2 * Real.pi) * ((Λ m : ℝ) / (m : ℝ)) : ℝ) : ℂ) =
        (m : ℂ)⁻¹ * starRingEnd ℂ
          ((∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (m : ℂ) ^ ρ) +
            ((T / (2 * Real.pi) * vonMangoldtReal (m : ℝ) : ℝ) : ℂ)) := by
    rw [hrefl, vonMangoldtReal_natCast, map_add, Complex.conj_ofReal, mul_add]
    congr 1
    push_cast
    ring
  have hnorm_eq :
      ‖(∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (m : ℂ) ^ (-ρ)) +
          ((T / (2 * Real.pi) * ((Λ m : ℝ) / (m : ℝ)) : ℝ) : ℂ)‖ =
        (m : ℝ)⁻¹ *
          ‖(∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (m : ℂ) ^ ρ) +
            ((T / (2 * Real.pi) * vonMangoldtReal (m : ℝ) : ℝ) : ℂ)‖ := by
    rw [hsymm, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_conj]
  have hG := hGonek (m : ℝ) hm1 T hT
  simp only [Complex.ofReal_natCast] at hG
  have hll_ge : (1 / 4 : ℝ) ≤ Real.log (Real.log (3 * (m : ℝ))) :=
    one_fourth_le_log_log_three_mul hm2
  have hlog2mT_ge : Real.log (m : ℝ) ≤ Real.log (2 * (m : ℝ) * T) :=
    Real.log_le_log hm_pos (by nlinarith)
  have hlog2T_le : Real.log (2 * T) ≤ Real.log (2 * (m : ℝ) * T) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have hlog2T_nn : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  have hlog2mT_nn : 0 ≤ Real.log (2 * (m : ℝ) * T) := hlog2T_nn.trans hlog2T_le
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm1
  have hterm1 : (m : ℝ)⁻¹ * ((m : ℝ) * Real.log (2 * (m : ℝ) * T) *
      Real.log (Real.log (3 * (m : ℝ)))) =
      Real.log (2 * (m : ℝ) * T) * Real.log (Real.log (3 * (m : ℝ))) := by
    field_simp [hm_pos.ne']
  have hterm2 : (m : ℝ)⁻¹ * (Real.log (m : ℝ) *
      min T ((m : ℝ) / nearestPrimePowerDist (m : ℝ))) ≤
      4 * Real.log (2 * (m : ℝ) * T) * Real.log (Real.log (3 * (m : ℝ))) := by
    have hdist_ge1 : 1 ≤ nearestPrimePowerDist (m : ℝ) :=
      one_le_nearestPrimePowerDist_natCast m
    have hmin_le_m : min T ((m : ℝ) / nearestPrimePowerDist (m : ℝ)) ≤ (m : ℝ) :=
      (min_le_right _ _).trans (div_le_self hm_pos.le hdist_ge1)
    have h1 : (m : ℝ)⁻¹ * (Real.log (m : ℝ) *
        min T ((m : ℝ) / nearestPrimePowerDist (m : ℝ))) ≤ Real.log (m : ℝ) := by
      calc (m : ℝ)⁻¹ * (Real.log (m : ℝ) *
              min T ((m : ℝ) / nearestPrimePowerDist (m : ℝ)))
          ≤ (m : ℝ)⁻¹ * (Real.log (m : ℝ) * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hmin_le_m hlogm_pos.le) (by positivity)
        _ = Real.log (m : ℝ) := by field_simp [hm_pos.ne']
    have h2 : Real.log (m : ℝ) ≤
        4 * Real.log (2 * (m : ℝ) * T) * Real.log (Real.log (3 * (m : ℝ))) := by
      calc Real.log (m : ℝ) = Real.log (m : ℝ) * (4 * (1 / 4 : ℝ)) := by ring
        _ ≤ Real.log (2 * (m : ℝ) * T) * (4 * Real.log (Real.log (3 * (m : ℝ)))) :=
            mul_le_mul hlog2mT_ge (mul_le_mul_of_nonneg_left hll_ge (by norm_num))
              (by norm_num) hlog2mT_nn
        _ = 4 * Real.log (2 * (m : ℝ) * T) * Real.log (Real.log (3 * (m : ℝ))) := by ring
    exact h1.trans h2
  have hterm3 : (m : ℝ)⁻¹ * (Real.log (2 * T) * min T (1 / Real.log (m : ℝ))) ≤
      4 * Real.log (2 * (m : ℝ) * T) * Real.log (Real.log (3 * (m : ℝ))) := by
    have hlog2_le : Real.log 2 ≤ Real.log (m : ℝ) := Real.log_le_log (by norm_num) hm2
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hmin_le : min T (1 / Real.log (m : ℝ)) ≤ 1 / Real.log 2 :=
      (min_le_right _ _).trans (one_div_le_one_div_of_le hlog2_pos hlog2_le)
    have hm_inv_le : (m : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) hm2
    have h1 : (m : ℝ)⁻¹ * (Real.log (2 * T) * min T (1 / Real.log (m : ℝ))) ≤
        Real.log (2 * T) := by
      have hmin_nn : 0 ≤ min T (1 / Real.log (m : ℝ)) := le_min (by linarith) (by positivity)
      calc (m : ℝ)⁻¹ * (Real.log (2 * T) * min T (1 / Real.log (m : ℝ)))
          ≤ (1 / 2 : ℝ) * (Real.log (2 * T) * (1 / Real.log 2)) :=
            mul_le_mul hm_inv_le (mul_le_mul_of_nonneg_left hmin_le hlog2T_nn)
              (mul_nonneg hlog2T_nn hmin_nn) (by norm_num)
        _ = ((1 / 2 : ℝ) / Real.log 2) * Real.log (2 * T) := by ring
        _ ≤ 1 * Real.log (2 * T) := by
            have hdiv_le : (1 / 2 : ℝ) / Real.log 2 ≤ 1 :=
              (div_le_one hlog2_pos).mpr half_lt_log_two.le
            exact mul_le_mul_of_nonneg_right hdiv_le hlog2T_nn
        _ = Real.log (2 * T) := one_mul _
    have h2 : Real.log (2 * T) ≤
        4 * Real.log (2 * (m : ℝ) * T) * Real.log (Real.log (3 * (m : ℝ))) := by
      calc Real.log (2 * T) = Real.log (2 * T) * (4 * (1 / 4 : ℝ)) := by ring
        _ ≤ Real.log (2 * (m : ℝ) * T) * (4 * Real.log (Real.log (3 * (m : ℝ)))) :=
            mul_le_mul hlog2T_le (mul_le_mul_of_nonneg_left hll_ge (by norm_num))
              (by norm_num) hlog2mT_nn
        _ = 4 * Real.log (2 * (m : ℝ) * T) * Real.log (Real.log (3 * (m : ℝ))) := by ring
    exact h1.trans h2
  calc ‖(∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (m : ℂ) ^ (-ρ)) +
          ((T / (2 * Real.pi) * ((Λ m : ℝ) / (m : ℝ)) : ℝ) : ℂ)‖
      = (m : ℝ)⁻¹ *
          ‖(∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℂ) * (m : ℂ) ^ ρ) +
            ((T / (2 * Real.pi) * vonMangoldtReal (m : ℝ) : ℝ) : ℂ)‖ := hnorm_eq
    _ ≤ (m : ℝ)⁻¹ * (C₀ * ((m : ℝ) * Real.log (2 * (m : ℝ) * T) *
            Real.log (Real.log (3 * (m : ℝ))) +
          Real.log (m : ℝ) * min T ((m : ℝ) / nearestPrimePowerDist (m : ℝ)) +
          Real.log (2 * T) * min T (1 / Real.log (m : ℝ)))) :=
        mul_le_mul_of_nonneg_left hG (by positivity)
    _ = C₀ * ((m : ℝ)⁻¹ * ((m : ℝ) * Real.log (2 * (m : ℝ) * T) *
            Real.log (Real.log (3 * (m : ℝ)))) +
          (m : ℝ)⁻¹ * (Real.log (m : ℝ) * min T ((m : ℝ) / nearestPrimePowerDist (m : ℝ))) +
          (m : ℝ)⁻¹ * (Real.log (2 * T) * min T (1 / Real.log (m : ℝ)))) := by ring
    _ ≤ C₀ * (Real.log (2 * (m : ℝ) * T) * Real.log (Real.log (3 * (m : ℝ))) +
          4 * Real.log (2 * (m : ℝ) * T) * Real.log (Real.log (3 * (m : ℝ))) +
          4 * Real.log (2 * (m : ℝ) * T) * Real.log (Real.log (3 * (m : ℝ)))) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hterm1.le hterm2) hterm3) hC₀_pos.le
    _ = 9 * C₀ * Real.log (2 * (m : ℝ) * T) * Real.log (Real.log (3 * (m : ℝ))) := by ring

end PaperLib.RiemannZeta.PairCorrelation
