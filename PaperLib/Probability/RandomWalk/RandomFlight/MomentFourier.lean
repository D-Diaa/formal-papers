module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import PaperLib.Analysis.Fourier.CosineSeries
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Sym.Card
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Normed.Ring.InfiniteSum

/-!
# Composition Moments, Generating Functions, and Fourier Cosine Decay for Random Flights

This module develops the combinatorial, analytic, and $L^2$ Fourier tools underlying the
even-moment and cosine-series expansions of three-dimensional isotropic random flights:

1. **Odd-reciprocal composition coefficients** (`PaperLib.ProbabilityTheory.oddRecipComp`): sums of
   products `∏ k : Fin (c + 1), 1 / (2 * i k + 1)` over tuples `i` summing to `m`, together with
   base-case evaluations, strict positivity, and the one-step convolution recurrence
   `PaperLib.ProbabilityTheory.oddRecipComp_succ_left`.
2. **Truncated polynomial derivative and generating function**: the truncated odd-reciprocal
   polynomial `PaperLib.ProbabilityTheory.truncOddRecipPoly`, its power-coefficient formula
   `PaperLib.ProbabilityTheory.coeff_truncOddRecipPoly_pow`, its iterated-derivative formula
   `PaperLib.ProbabilityTheory.oddRecipComp_eq_iteratedDeriv`, and the power-series identity
   `PaperLib.ProbabilityTheory.hasSum_oddRecipComp` summing to
   `((1 / (2 * √x)) * log ((1 + √x) / (1 - √x))) ^ (c + 1)` on `(0, 1)`.
3. **Two-sided binomial bounds**: upper and weighted AM–GM lower bounds
   (`PaperLib.ProbabilityTheory.oddRecipComp_le` and `PaperLib.ProbabilityTheory.le_oddRecipComp`)
   in terms of `Nat.choose (m + c) m`.
4. **Beta simplex integral and projected even moments**: the Beta integral identity
   `PaperLib.ProbabilityTheory.integral_pow_mul_sub_pow`, the closed-form projected `2m`-th
   random-flight moment `PaperLib.ProbabilityTheory.simplexEvenMoment`, its `(2 * m + 1)`
   factorial relation `PaperLib.ProbabilityTheory.two_mul_add_one_mul_simplexEvenMoment`, and
   its inductive integral recurrence `PaperLib.ProbabilityTheory.simplexEvenMoment_succ_left`.
5. **Cosine mode API and Bessel / Riemann–Lebesgue $L^2$ decay**: symmetric cosine modes
   `PaperLib.ProbabilityTheory.fourierCosMode` on `[-L, L]`, Bessel's inequality
   `PaperLib.ProbabilityTheory.bessel_fourierCosMode` for positive-frequency modes, and $L^2$
   coefficient decay `PaperLib.ProbabilityTheory.tendsto_integral_mul_fourierCosMode`.

## Main definitions

* `PaperLib.ProbabilityTheory.oddRecipComp`: `(c + 1)`-fold odd-reciprocal composition coefficient
  of total degree `m`.
* `PaperLib.ProbabilityTheory.truncOddRecipPoly`: degree-`m` truncation of the odd-reciprocal power
  series.
* `PaperLib.ProbabilityTheory.simplexEvenMoment`: closed-form algebraic expression for the
  `2m`-th projected moment of a 3D `c`-collision isotropic random flight at speed `v`, time `t`.
* `PaperLib.ProbabilityTheory.fourierCosMode`: symmetric Fourier cosine mode
  `x ↦ cos (π * h * x / L)` on `[-L, L]`.

## Main results

* `PaperLib.ProbabilityTheory.oddRecipComp_pos`,
  `PaperLib.ProbabilityTheory.oddRecipComp_succ_left`,
  `PaperLib.ProbabilityTheory.coeff_truncOddRecipPoly_pow`,
  `PaperLib.ProbabilityTheory.oddRecipComp_eq_iteratedDeriv`,
  `PaperLib.ProbabilityTheory.hasSum_oddRecipComp`: positivity, convolution recurrence,
  polynomial coefficient and Taylor derivative formulas, and generating function identity for
  odd-reciprocal composition coefficients.
* `PaperLib.ProbabilityTheory.oddRecipComp_le`, `PaperLib.ProbabilityTheory.le_oddRecipComp`:
  two-sided binomial envelopes for `PaperLib.ProbabilityTheory.oddRecipComp`.
* `PaperLib.ProbabilityTheory.integral_pow_mul_sub_pow`,
  `PaperLib.ProbabilityTheory.two_mul_add_one_mul_simplexEvenMoment`,
  `PaperLib.ProbabilityTheory.simplexEvenMoment_succ_left`: Beta simplex integral and inductive
  projected even-moment recurrence.
* `PaperLib.ProbabilityTheory.bessel_fourierCosMode`,
  `PaperLib.ProbabilityTheory.tendsto_integral_mul_fourierCosMode`: Bessel's inequality and $L^2$
  Riemann–Lebesgue decay for Fourier cosine modes.

## References

* Barry D. Hughes, *Random Walks and Random Environments*, Oxford University Press, 1995,
  DOI `10.1093/oso/9780198537885.001.0001`.
* George E. Andrews, Richard Askey, and Ranjan Roy, *Special Functions*, Cambridge University
  Press, 1999, DOI `10.1017/cbo9781107325937`.
* Ricardo García-Pelayo, *Exact solutions for isotropic random flights in odd dimensions*,
  Journal of Mathematical Physics, 2012, DOI `10.1063/1.4750223`.
* Enzo Orsingher and Alessandro De Gregorio, *Random Flights in Higher Spaces*, Journal of
  Theoretical Probability, 2007, DOI `10.1007/s10959-007-0093-y`.
* Alexander D. Kolesnik, *Random Motions at Finite Speed in Higher Dimensions*, Journal of
  Statistical Physics, 2008, DOI `10.1007/s10955-008-9532-0`.
* Richard Barakat, *Isotropic random flights*, Journal of Physics A: Mathematical, Nuclear and
  General, 1973, DOI `10.1088/0305-4470/6/6/008`.
-/

public section

noncomputable section

namespace PaperLib.ProbabilityTheory

/-! ### 1. Odd-reciprocal composition coefficients -/

/-- The `(c + 1)`-fold composition coefficient of odd reciprocals of total degree `m`:
`∑ i ∈ Finset.Nat.antidiagonalTuple (c + 1) m, ∏ k : Fin (c + 1), 1 / (2 * i k + 1)`. -/
def oddRecipComp (c m : ℕ) : ℝ :=
  ∑ i ∈ Finset.Nat.antidiagonalTuple (c + 1) m,
    ∏ k : Fin (c + 1), (1 : ℝ) / (2 * (i k : ℝ) + 1)

theorem oddRecipComp_def (c m : ℕ) :
    oddRecipComp c m =
      ∑ i ∈ Finset.Nat.antidiagonalTuple (c + 1) m,
        ∏ k : Fin (c + 1), (1 : ℝ) / (2 * (i k : ℝ) + 1) := by
  rw [oddRecipComp]

@[simp]
theorem oddRecipComp_zero_left (m : ℕ) :
    oddRecipComp 0 m = 1 / (2 * (m : ℝ) + 1) := by
  simp [oddRecipComp]

@[simp]
theorem oddRecipComp_zero_right (c : ℕ) :
    oddRecipComp c 0 = 1 := by
  simp [oddRecipComp, Finset.Nat.antidiagonalTuple_zero_right]

/-- Splitting a tuple product over `Finset.Nat.antidiagonalTuple (c + 2) m` by the sum `j` of
its initial `c + 1` coordinates. -/
private lemma sum_prod_antidiagonalTuple_succ (f : ℕ → ℝ) (c m : ℕ) :
    ∑ x ∈ Finset.Nat.antidiagonalTuple (c + 2) m, ∏ k : Fin (c + 2), f (x k) =
      ∑ j ∈ Finset.range (m + 1),
        (∑ y ∈ Finset.Nat.antidiagonalTuple (c + 1) j, ∏ k : Fin (c + 1), f (y k)) *
          f (m - j) := by
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_sigma
    (f := fun p : Σ _ : ℕ, Fin (c + 1) → ℕ ↦ (∏ k : Fin (c + 1), f (p.2 k)) * f (m - p.1))]
  refine (Finset.sum_bij (fun p _ ↦ Fin.snoc p.2 (m - p.1)) ?_ ?_ ?_ ?_).symm
  · rintro ⟨j, y⟩ hp
    rw [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff,
      Finset.Nat.mem_antidiagonalTuple] at hp
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_castSucc]
    simp [hp.2, Nat.add_sub_cancel' hp.1]
  · rintro ⟨j₁, y₁⟩ hp₁ ⟨j₂, y₂⟩ hp₂ h
    rw [Finset.mem_sigma, Finset.Nat.mem_antidiagonalTuple] at hp₁ hp₂
    have hy : y₁ = y₂ := by
      simpa using congrArg Fin.init h
    subst hy
    have hj : j₁ = j₂ := hp₁.2.symm.trans hp₂.2
    subst hj
    rfl
  · intro x hx
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_castSucc] at hx
    refine ⟨⟨∑ k : Fin (c + 1), x k.castSucc, Fin.init x⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff,
        Finset.Nat.mem_antidiagonalTuple]
      exact ⟨Nat.le.intro hx, rfl⟩
    · have hlast : m - ∑ k : Fin (c + 1), x k.castSucc = x (Fin.last (c + 1)) :=
        Nat.sub_eq_of_eq_add' hx.symm
      rw [hlast]
      exact Fin.snoc_init_self x
  · rintro ⟨j, y⟩ _
    rw [Fin.prod_univ_castSucc (n := c + 1)]
    simp

/-- Strict positivity of every odd-reciprocal composition coefficient `oddRecipComp c m`. -/
theorem oddRecipComp_pos (c m : ℕ) : 0 < oddRecipComp c m := by
  let x₀ : Fin (c + 1) → ℕ := fun k ↦ if k = 0 then m else 0
  have hx₀ : x₀ ∈ Finset.Nat.antidiagonalTuple (c + 1) m :=
    Finset.Nat.mem_antidiagonalTuple.mpr (by simp [x₀])
  have hpos : 0 < ∏ k : Fin (c + 1), (1 : ℝ) / (2 * (x₀ k : ℝ) + 1) :=
    Finset.prod_pos fun k _ ↦ by positivity
  have hle : ∏ k : Fin (c + 1), (1 : ℝ) / (2 * (x₀ k : ℝ) + 1) ≤ oddRecipComp c m :=
    Finset.single_le_sum
      (f := fun i : Fin (c + 1) → ℕ ↦ ∏ k : Fin (c + 1), (1 : ℝ) / (2 * (i k : ℝ) + 1))
      (fun i _ ↦ Finset.prod_nonneg fun k _ ↦ by positivity) hx₀
  exact lt_of_lt_of_le hpos hle

/-- Convolution recurrence for `oddRecipComp (c + 1) m` in terms of `oddRecipComp c j`. -/
theorem oddRecipComp_succ_left (c m : ℕ) :
    oddRecipComp (c + 1) m =
      ∑ j ∈ Finset.range (m + 1), oddRecipComp c j / (2 * ((m - j : ℕ) : ℝ) + 1) := by
  rw [oddRecipComp_def,
    sum_prod_antidiagonalTuple_succ (fun n : ℕ ↦ (1 : ℝ) / (2 * (n : ℝ) + 1)) c m]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← oddRecipComp_def, mul_one_div]

@[simp]
theorem oddRecipComp_one_right (c : ℕ) :
    oddRecipComp c 1 = ((c : ℝ) + 1) / 3 := by
  induction c with
  | zero => norm_num
  | succ c ih =>
    rw [oddRecipComp_succ_left, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, Nat.cast_zero, Nat.cast_one,
      oddRecipComp_zero_right, ih, Nat.cast_add]
    ring

/-! ### 2. Truncated polynomial derivative & generating function -/

/-- The degree-`m` truncation of the odd-reciprocal power series
`∑ i ∈ Finset.range (m + 1), (1 / (2 * i + 1)) * X ^ i`. -/
def truncOddRecipPoly (m : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (m + 1),
    Polynomial.C ((1 : ℝ) / (2 * (i : ℝ) + 1)) * Polynomial.X ^ i

theorem truncOddRecipPoly_def (m : ℕ) :
    truncOddRecipPoly m =
      ∑ i ∈ Finset.range (m + 1),
        Polynomial.C ((1 : ℝ) / (2 * (i : ℝ) + 1)) * Polynomial.X ^ i := by
  rw [truncOddRecipPoly]

@[simp]
theorem truncOddRecipPoly_eval (m : ℕ) (x : ℝ) :
    Polynomial.eval x (truncOddRecipPoly m) =
      ∑ i ∈ Finset.range (m + 1), x ^ i / (2 * (i : ℝ) + 1) := by
  rw [truncOddRecipPoly, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma coeff_truncOddRecipPoly (m j : ℕ) :
    (truncOddRecipPoly m).coeff j =
      if j ≤ m then (1 : ℝ) / (2 * (j : ℝ) + 1) else 0 := by
  rw [truncOddRecipPoly_def, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

private lemma coeff_pow_eq_sum_antidiagonalTuple (p : Polynomial ℝ) (c m : ℕ) :
    (p ^ (c + 1)).coeff m =
      ∑ x ∈ Finset.Nat.antidiagonalTuple (c + 1) m, ∏ k : Fin (c + 1), p.coeff (x k) := by
  induction c generalizing m with
  | zero => simp
  | succ c ih =>
    rw [pow_succ, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ (p ^ (c + 1)).coeff a * p.coeff b) m,
      sum_prod_antidiagonalTuple_succ (fun n ↦ p.coeff n)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ih j]

/-- For any truncation degree `N ≥ m`, the `m`-th coefficient of
`(truncOddRecipPoly N) ^ (c + 1)` equals `oddRecipComp c m`. -/
theorem coeff_truncOddRecipPoly_pow (c : ℕ) {m N : ℕ} (h : m ≤ N) :
    ((truncOddRecipPoly N) ^ (c + 1)).coeff m = oddRecipComp c m := by
  rw [coeff_pow_eq_sum_antidiagonalTuple, oddRecipComp_def]
  refine Finset.sum_congr rfl fun x hx ↦ Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : x k ≤ N := by
    have hxm : x k ≤ m := by
      rw [← Finset.Nat.mem_antidiagonalTuple.mp hx]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
    exact Nat.le_trans hxm h
  rw [coeff_truncOddRecipPoly, ite_eq_left hk]

/-- Representation of `oddRecipComp c m` as the `m`-th Taylor coefficient at `0` of
`(Polynomial.eval x (truncOddRecipPoly m)) ^ (c + 1)`. -/
theorem oddRecipComp_eq_iteratedDeriv (c m : ℕ) :
    oddRecipComp c m =
      (m.factorial : ℝ)⁻¹ *
        iteratedDeriv m
          (fun x : ℝ ↦ (Polynomial.eval x (truncOddRecipPoly m)) ^ (c + 1)) 0 := by
  have hev : (fun x : ℝ ↦ (Polynomial.eval x (truncOddRecipPoly m)) ^ (c + 1)) =
      fun x : ℝ ↦ Polynomial.eval x ((truncOddRecipPoly m) ^ (c + 1)) := by
    ext x
    simp only [Polynomial.eval_pow]
  rw [hev, Polynomial.iteratedDeriv_eval_zero,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr m.factorial_ne_zero),
    coeff_truncOddRecipPoly_pow c (Nat.le_refl m)]

/-- Generating function identity for `oddRecipComp c m`: for `x ∈ (0, 1)`, the power series
`∑ m, oddRecipComp c m * x ^ m` converges to
`((1 / (2 * √x)) * Real.log ((1 + √x) / (1 - √x))) ^ (c + 1)`. -/
theorem hasSum_oddRecipComp (c : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun m : ℕ ↦ oddRecipComp c m * x ^ m)
      ((1 / (2 * Real.sqrt x) *
        Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x))) ^ (c + 1)) := by
  set u : ℝ := Real.sqrt x
  have hu0 : 0 < u := Real.sqrt_pos.mpr hx.1
  have hu1 : u < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hx.2)
  have hu_abs : |u| < 1 := abs_lt.mpr ⟨by linarith, hu1⟩
  have husq : u ^ 2 = x := Real.sq_sqrt hx.1.le
  let f : ℕ → ℝ := fun k ↦ (1 : ℝ) / (2 * (k : ℝ) + 1) * x ^ k
  let L : ℝ := 1 / (2 * u) * Real.log ((1 + u) / (1 - u))
  have hf_sum : HasSum f L := by
    have hlog := (Real.hasSum_log_sub_log_of_abs_lt_one hu_abs).mul_left (1 / (2 * u))
    have hterm : (fun k : ℕ ↦ 1 / (2 * u) * ((2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) *
        u ^ (2 * k + 1))) = f := by
      ext k
      have hpow : u ^ (2 * k + 1) = x ^ k * u := by
        rw [pow_succ, pow_mul, husq]
      dsimp only [f]
      rw [hpow]
      field_simp [hu0.ne']
    have hsum_eq : 1 / (2 * u) * (Real.log (1 + u) - Real.log (1 - u)) = L := by
      rw [← Real.log_div (by positivity) (by linarith)]
    rwa [hterm, hsum_eq] at hlog
  have hf_norm : Summable fun k : ℕ ↦ ‖f k‖ := by
    have hnonneg : (fun k : ℕ ↦ ‖f k‖) = f := by
      ext k
      exact Real.norm_of_nonneg (mul_nonneg (by positivity) (pow_nonneg hx.1.le k))
    rw [hnonneg]
    exact hf_sum.summable
  have hprod : HasSum (fun tuple : Fin (c + 1) → ℕ ↦ ∏ k : Fin (c + 1), f (tuple k))
      (L ^ (c + 1)) := by
    have hp := TauCeti.hasSum_prod_of_summable_norm
      (fun (_ : Fin (c + 1)) ↦ hf_sum) (fun (_ : Fin (c + 1)) ↦ hf_norm)
    simpa only [Finset.prod_const, Finset.card_fin] using hp
  have hsigma : HasSum (fun p : Σ m : ℕ, Finset.Nat.antidiagonalTuple (c + 1) m ↦
      (∏ k : Fin (c + 1), (1 : ℝ) / (2 * ((p.2 : Fin (c + 1) → ℕ) k : ℝ) + 1)) * x ^ p.1)
      (L ^ (c + 1)) := by
    have hs := (Finset.Nat.sigmaAntidiagonalTupleEquivTuple (c + 1)).hasSum_iff.mpr hprod
    refine hs.congr_fun ?_
    rintro ⟨m, y, hy⟩
    simp only [Function.comp_def, Finset.Nat.sigmaAntidiagonalTupleEquivTuple_apply, f,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.Nat.mem_antidiagonalTuple.mp hy]
  refine hsigma.sigma fun m ↦ ?_
  have hfin := hasSum_fintype fun y : Finset.Nat.antidiagonalTuple (c + 1) m ↦
    (∏ k : Fin (c + 1), (1 : ℝ) / (2 * ((y : Fin (c + 1) → ℕ) k : ℝ) + 1)) * x ^ m
  have hsum_eq : ∑ y : Finset.Nat.antidiagonalTuple (c + 1) m,
      (∏ k : Fin (c + 1), (1 : ℝ) / (2 * ((y : Fin (c + 1) → ℕ) k : ℝ) + 1)) * x ^ m =
      oddRecipComp c m * x ^ m := by
    rw [Finset.univ_eq_attach, Finset.sum_attach
      (Finset.Nat.antidiagonalTuple (c + 1) m) (fun y ↦
        (∏ k : Fin (c + 1), (1 : ℝ) / (2 * (y k : ℝ) + 1)) * x ^ m),
      ← Finset.sum_mul, oddRecipComp_def]
  rwa [hsum_eq] at hfin

/-! ### 3. Two-sided binomial bounds -/

private lemma card_antidiagonalTuple (c m : ℕ) :
    (Finset.Nat.antidiagonalTuple (c + 1) m).card = (m + c).choose m := by
  rw [← Finset.piAntidiag_univ_fin_eq_antidiagonalTuple, ← Finset.map_sym_eq_piAntidiag,
    Finset.card_map, Finset.sym_univ, Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_fin,
    show c + 1 + m - 1 = m + c by omega]

private lemma two_mul_sum_add_one_le_prod {n : ℕ} (f : Fin n → ℝ) (hf : ∀ k, 0 ≤ f k) :
    2 * (∑ k, f k) + 1 ≤ ∏ k, (2 * f k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
    have hih := ih (fun k ↦ f k.succ) (fun k ↦ hf k.succ)
    have hs : 0 ≤ ∑ k : Fin n, f k.succ := Finset.sum_nonneg fun k _ ↦ hf k.succ
    have h0 : 0 ≤ f 0 := hf 0
    nlinarith

/-- Binomial upper bound on `oddRecipComp c m`. -/
theorem oddRecipComp_le (c m : ℕ) :
    oddRecipComp c m ≤ ((m + c).choose m : ℝ) / (2 * (m : ℝ) + 1) := by
  rw [oddRecipComp_def]
  have hterm : ∀ i ∈ Finset.Nat.antidiagonalTuple (c + 1) m,
      ∏ k : Fin (c + 1), (1 : ℝ) / (2 * (i k : ℝ) + 1) ≤ 1 / (2 * (m : ℝ) + 1) := by
    intro i hi
    have hsum : (∑ k : Fin (c + 1), (i k : ℝ)) = (m : ℝ) := by
      exact_mod_cast Finset.Nat.mem_antidiagonalTuple.mp hi
    have hprod : 2 * (m : ℝ) + 1 ≤ ∏ k : Fin (c + 1), (2 * (i k : ℝ) + 1) := by
      rw [← hsum]
      exact two_mul_sum_add_one_le_prod (fun k ↦ (i k : ℝ)) (fun k ↦ Nat.cast_nonneg _)
    simp only [one_div, Finset.prod_inv_distrib]
    exact inv_anti₀ (by positivity) hprod
  calc ∑ i ∈ Finset.Nat.antidiagonalTuple (c + 1) m,
        ∏ k : Fin (c + 1), (1 : ℝ) / (2 * (i k : ℝ) + 1)
      ≤ ∑ _i ∈ Finset.Nat.antidiagonalTuple (c + 1) m, (1 : ℝ) / (2 * (m : ℝ) + 1) :=
        Finset.sum_le_sum hterm
    _ = ((m + c).choose m : ℝ) / (2 * (m : ℝ) + 1) := by
        rw [Finset.sum_const, card_antidiagonalTuple, nsmul_eq_mul, mul_one_div]

/-- Weighted AM–GM binomial lower bound on `oddRecipComp c m`. -/
theorem le_oddRecipComp (c m : ℕ) :
    ((m + c).choose m : ℝ) * (1 / (2 * ((m : ℝ) / ((c : ℝ) + 1)) + 1)) ^ (c + 1) ≤
      oddRecipComp c m := by
  rw [oddRecipComp_def]
  have hterm : ∀ i ∈ Finset.Nat.antidiagonalTuple (c + 1) m,
      (1 / (2 * ((m : ℝ) / ((c : ℝ) + 1)) + 1)) ^ (c + 1) ≤
        ∏ k : Fin (c + 1), (1 : ℝ) / (2 * (i k : ℝ) + 1) := by
    intro i hi
    have hsum : (∑ k : Fin (c + 1), (i k : ℝ)) = (m : ℝ) := by
      exact_mod_cast Finset.Nat.mem_antidiagonalTuple.mp hi
    let w : Fin (c + 1) → ℝ := fun _ ↦ 1 / ((c : ℝ) + 1)
    let z : Fin (c + 1) → ℝ := fun k ↦ 2 * (i k : ℝ) + 1
    have hw : ∀ k ∈ (Finset.univ : Finset (Fin (c + 1))), 0 ≤ w k := fun _ _ ↦ by positivity
    have hw' : ∑ k ∈ (Finset.univ : Finset (Fin (c + 1))), w k = 1 := by
      simp [w, div_eq_mul_inv, mul_inv_cancel₀ (by positivity : (c : ℝ) + 1 ≠ 0)]
    have hz : ∀ k ∈ (Finset.univ : Finset (Fin (c + 1))), 0 ≤ z k := fun _ _ ↦ by positivity
    have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w z hw hw' hz
    have harith : ∑ k ∈ (Finset.univ : Finset (Fin (c + 1))), w k * z k =
        2 * ((m : ℝ) / ((c : ℝ) + 1)) + 1 := by
      simp only [w, z, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, hsum, Nat.cast_add, Nat.cast_one]
      field_simp
    rw [harith] at hamgm
    have hpow := pow_le_pow_left₀
      (Finset.prod_nonneg fun k _ ↦ Real.rpow_nonneg (hz k (Finset.mem_univ k)) _)
      hamgm (c + 1)
    have hgeom : (∏ k ∈ (Finset.univ : Finset (Fin (c + 1))), z k ^ w k) ^ (c + 1) =
        ∏ k : Fin (c + 1), (2 * (i k : ℝ) + 1) := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hz k (Finset.mem_univ k))]
      have hone : w k * ((c + 1 : ℕ) : ℝ) = 1 := by
        simp only [w, Nat.cast_add, Nat.cast_one]
        field_simp
      rw [hone, Real.rpow_one]
    rw [hgeom] at hpow
    simp only [one_div, inv_pow, Finset.prod_inv_distrib]
    exact inv_anti₀ (Finset.prod_pos fun k _ ↦ by positivity) hpow
  calc ((m + c).choose m : ℝ) * (1 / (2 * ((m : ℝ) / ((c : ℝ) + 1)) + 1)) ^ (c + 1)
      = ∑ _i ∈ Finset.Nat.antidiagonalTuple (c + 1) m,
          (1 / (2 * ((m : ℝ) / ((c : ℝ) + 1)) + 1)) ^ (c + 1) := by
        rw [Finset.sum_const, card_antidiagonalTuple, nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.Nat.antidiagonalTuple (c + 1) m,
          ∏ k : Fin (c + 1), (1 : ℝ) / (2 * (i k : ℝ) + 1) :=
        Finset.sum_le_sum hterm

/-! ### 4. Beta simplex integral & inductive even-moment identity -/

/-- Exact Beta-type simplex integral `∫ s in 0..t, s ^ p * (t - s) ^ q` for `0 ≤ t`. -/
theorem integral_pow_mul_sub_pow (p q : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, s ^ p * (t - s) ^ q =
      ((p.factorial * q.factorial : ℕ) : ℝ) / ((p + q + 1).factorial : ℝ) *
        t ^ (p + q + 1) := by
  induction q generalizing p with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, zero_pow (Nat.succ_ne_zero p), sub_zero,
      Nat.factorial_zero, mul_one, add_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    have hp : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.factorial_ne_zero
    field_simp [hp]
  | succ q ih =>
    let u : ℝ → ℝ := fun s ↦ (t - s) ^ (q + 1)
    let u' : ℝ → ℝ := fun s ↦ -((q : ℝ) + 1) * (t - s) ^ q
    let v : ℝ → ℝ := fun s ↦ s ^ (p + 1) / ((p : ℝ) + 1)
    let v' : ℝ → ℝ := fun s ↦ s ^ p
    have hu : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt u (u' s) s := by
      intro s _
      have hsub : HasDerivAt (fun x : ℝ ↦ t - x) (-1) s := (hasDerivAt_id s).const_sub t
      convert (hasDerivAt_pow (q + 1) (t - s)).comp s hsub using 1
      · rfl
      · simp only [u', Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        ring
    have hv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt v (v' s) s := by
      intro s _
      convert (hasDerivAt_pow (p + 1) s).div_const ((p : ℝ) + 1) using 1
      have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
      simp only [v', Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_div_cancel_left₀ _ hp1]
    have hu' : IntervalIntegrable u' MeasureTheory.volume 0 t :=
      ((continuous_const.sub continuous_id).pow q |>.const_mul
        (-((q : ℝ) + 1))).intervalIntegrable 0 t
    have hv' : IntervalIntegrable v' MeasureTheory.volume 0 t :=
      (continuous_pow p).intervalIntegrable 0 t
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (fun s hs ↦ (hu s (Set.uIcc_of_le ht ▸ hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hv s (Set.uIcc_of_le ht ▸ hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ hu s (Set.mem_Icc_of_Ioo (by simpa [min_eq_left ht, max_eq_right ht] using hs)))
      (fun s hs ↦ hv s (Set.mem_Icc_of_Ioo (by simpa [min_eq_left ht, max_eq_right ht] using hs)))
      hu' hv'
    have hcomm : (∫ s in (0 : ℝ)..t, s ^ p * (t - s) ^ (q + 1)) =
        ∫ s in (0 : ℝ)..t, u s * v' s :=
      intervalIntegral.integral_congr fun s _ ↦ mul_comm _ _
    have hbdry : u t * v t - u 0 * v 0 = 0 := by
      simp [u, v, zero_pow (Nat.succ_ne_zero q), zero_pow (Nat.succ_ne_zero p)]
    have hrhs : (∫ s in (0 : ℝ)..t, u' s * v s) =
        -((q : ℝ) + 1) / ((p : ℝ) + 1) * ∫ s in (0 : ℝ)..t, s ^ (p + 1) * (t - s) ^ q := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [u', v]
      ring
    rw [hcomm, hibp, hbdry, hrhs, ih (p + 1)]
    have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
    rw [show p + 1 + q + 1 = p + (q + 1) + 1 by omega]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hp1]
    ring

/-- Closed-form algebraic expression for the `2m`-th projected moment of a 3D `c`-collision
isotropic random flight at speed `v` and time `t`:
`(v * t) ^ (2 * m) * ((c ! * (2 * m)! : ℕ) : ℝ) / ((2 * m + c)! : ℝ) * oddRecipComp c m`. -/
def simplexEvenMoment (c m : ℕ) (v t : ℝ) : ℝ :=
  (v * t) ^ (2 * m) * ((c.factorial * (2 * m).factorial : ℕ) : ℝ) /
    ((2 * m + c).factorial : ℝ) * oddRecipComp c m

theorem simplexEvenMoment_def (c m : ℕ) (v t : ℝ) :
    simplexEvenMoment c m v t =
      (v * t) ^ (2 * m) * ((c.factorial * (2 * m).factorial : ℕ) : ℝ) /
        ((2 * m + c).factorial : ℝ) * oddRecipComp c m := by
  rw [simplexEvenMoment]

@[simp]
theorem simplexEvenMoment_zero_m (c : ℕ) (v t : ℝ) :
    simplexEvenMoment c 0 v t = 1 := by
  have hc : (c.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr c.factorial_ne_zero
  simp [simplexEvenMoment, div_self hc]

@[simp]
theorem simplexEvenMoment_zero_c (m : ℕ) (v t : ℝ) :
    simplexEvenMoment 0 m v t = (v * t) ^ (2 * m) / (2 * (m : ℝ) + 1) := by
  have hm : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * m).factorial_ne_zero
  simp only [simplexEvenMoment, Nat.factorial_zero, one_mul, add_zero,
    oddRecipComp_zero_left, mul_div_cancel_right₀ _ hm, mul_one_div]

/-- Factorial factor identity relating `(2 * m + 1) * simplexEvenMoment c m v t` to
`(2 * m + 1)!`. -/
theorem two_mul_add_one_mul_simplexEvenMoment (c m : ℕ) (v t : ℝ) :
    (2 * (m : ℝ) + 1) * simplexEvenMoment c m v t =
      (v * t) ^ (2 * m) * ((c.factorial * (2 * m + 1).factorial : ℕ) : ℝ) /
        ((2 * m + c).factorial : ℝ) * oddRecipComp c m := by
  simp only [simplexEvenMoment_def, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

/-- Inductive integral recurrence connecting `simplexEvenMoment (c + 1) m v t` to the beta-simplex
integrals of `simplexEvenMoment c j v s` for `0 < t`. -/
theorem simplexEvenMoment_succ_left (c m : ℕ) (v : ℝ) {t : ℝ} (ht : 0 < t) :
    ((c + 1 : ℕ) : ℝ) / t ^ (c + 1) *
        ∑ j ∈ Finset.range (m + 1),
          ((2 * m).choose (2 * j) : ℝ) *
            (∫ s in (0 : ℝ)..t,
              s ^ c * simplexEvenMoment c j v s * (v * (t - s)) ^ (2 * (m - j)) /
                (2 * ((m - j : ℕ) : ℝ) + 1)) =
      simplexEvenMoment (c + 1) m v t := by
  have hterm : ∀ j ∈ Finset.range (m + 1),
      ((2 * m).choose (2 * j) : ℝ) *
          (∫ s in (0 : ℝ)..t,
            s ^ c * simplexEvenMoment c j v s * (v * (t - s)) ^ (2 * (m - j)) /
              (2 * ((m - j : ℕ) : ℝ) + 1)) =
        t ^ (c + 1) / ((c + 1 : ℕ) : ℝ) *
          ((v * t) ^ (2 * m) * (((c + 1).factorial * (2 * m).factorial : ℕ) : ℝ) /
            ((2 * m + (c + 1)).factorial : ℝ) *
            (oddRecipComp c j / (2 * ((m - j : ℕ) : ℝ) + 1))) := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h2jm : 2 * j ≤ 2 * m := Nat.mul_le_mul_left 2 hjm
    set C : ℝ := v ^ (2 * m) * ((c.factorial * (2 * j).factorial : ℕ) : ℝ) /
      ((2 * j + c).factorial : ℝ) * oddRecipComp c j / (2 * ((m - j : ℕ) : ℝ) + 1)
    have hint_eq : (∫ s in (0 : ℝ)..t,
        s ^ c * simplexEvenMoment c j v s * (v * (t - s)) ^ (2 * (m - j)) /
          (2 * ((m - j : ℕ) : ℝ) + 1)) =
        C * ∫ s in (0 : ℝ)..t, s ^ (2 * j + c) * (t - s) ^ (2 * (m - j)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [simplexEvenMoment_def, C]
      have hv_pow : v ^ (2 * j) * v ^ (2 * (m - j)) = v ^ (2 * m) := by
        rw [← pow_add, ← Nat.mul_add, Nat.add_sub_cancel' hjm]
      have hs_pow : s ^ c * s ^ (2 * j) = s ^ (2 * j + c) := by
        rw [← pow_add, add_comm]
      rw [mul_pow, mul_pow]
      calc s ^ c * (v ^ (2 * j) * s ^ (2 * j) * ((c.factorial * (2 * j).factorial : ℕ) : ℝ) /
            ((2 * j + c).factorial : ℝ) * oddRecipComp c j) *
            (v ^ (2 * (m - j)) * (t - s) ^ (2 * (m - j))) / (2 * ((m - j : ℕ) : ℝ) + 1)
          = (v ^ (2 * j) * v ^ (2 * (m - j))) * ((c.factorial * (2 * j).factorial : ℕ) : ℝ) /
              ((2 * j + c).factorial : ℝ) * oddRecipComp c j /
              (2 * ((m - j : ℕ) : ℝ) + 1) * ((s ^ c * s ^ (2 * j)) * (t - s) ^ (2 * (m - j))) := by
            ring
        _ = C * (s ^ (2 * j + c) * (t - s) ^ (2 * (m - j))) := by
            rw [hv_pow, hs_pow]
    rw [hint_eq, integral_pow_mul_sub_pow (2 * j + c) (2 * (m - j)) ht.le]
    have hexp : 2 * j + c + 2 * (m - j) + 1 = 2 * m + (c + 1) := by omega
    rw [hexp]
    have hchoose : ((2 * m).choose (2 * j) : ℝ) *
        ((2 * j).factorial : ℝ) * ((2 * (m - j)).factorial : ℝ) =
        ((2 * m).factorial : ℝ) := by
      have hnat : (2 * m).choose (2 * j) * (2 * j).factorial * (2 * (m - j)).factorial =
          (2 * m).factorial := by
        rw [show 2 * (m - j) = 2 * m - 2 * j by omega]
        exact Nat.choose_mul_factorial_mul_factorial h2jm
      exact_mod_cast hnat
    have hjc_ne : ((2 * j + c).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (2 * j + c).factorial_ne_zero
    have hc1_ne : ((c + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hcfac : (((c + 1).factorial : ℕ) : ℝ) = ((c + 1 : ℕ) : ℝ) * (c.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have htpow : t ^ (2 * m + (c + 1)) = t ^ (c + 1) * t ^ (2 * m) := by
      rw [pow_add, mul_comm]
    simp only [C, Nat.cast_mul]
    rw [htpow, mul_pow, hcfac, ← hchoose]
    field_simp [hjc_ne, hc1_ne]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum,
    ← oddRecipComp_succ_left c m]
  have hc1_ne : ((c + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have ht_ne : t ^ (c + 1) ≠ 0 := pow_ne_zero (c + 1) ht.ne'
  rw [← mul_assoc, div_mul_div_cancel₀ ht_ne, div_self hc1_ne, one_mul, simplexEvenMoment_def]

/-! ### 5. Cosine mode API & Bessel / $L^2$ Riemann–Lebesgue decay -/

/-- Symmetric Fourier cosine mode `x ↦ cos (π * h * x / L)` on `[-L, L]`. -/
def fourierCosMode (L : ℝ) (h : ℕ) (x : ℝ) : ℝ :=
  Real.cos (Real.pi * (h : ℝ) * x / L)

theorem fourierCosMode_def (L : ℝ) (h : ℕ) (x : ℝ) :
    fourierCosMode L h x = Real.cos (Real.pi * (h : ℝ) * x / L) := by
  rw [fourierCosMode]

@[simp]
theorem fourierCosMode_zero (L x : ℝ) :
    fourierCosMode L 0 x = 1 := by
  simp [fourierCosMode]

theorem fourierCosMode_even (L : ℝ) (h : ℕ) (x : ℝ) :
    fourierCosMode L h (-x) = fourierCosMode L h x := by
  simp only [fourierCosMode, mul_neg, neg_div, Real.cos_neg]

private lemma cos_add_nat_mul_pi (θ : ℝ) (h : ℕ) :
    Real.cos (θ + (h : ℝ) * Real.pi) = (-1 : ℝ) ^ h * Real.cos θ := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, Real.cos_add_pi, ih, pow_succ]
    ring

private lemma fourierCosMode_eq_negOnePow_mul_cos {L : ℝ} (hL : L ≠ 0) (h : ℕ) (x : ℝ) :
    fourierCosMode L h x =
      (-1 : ℝ) ^ h * Real.cos (((2 * h : ℕ) : ℝ) * Real.pi * (x - -L) / (L - -L)) := by
  have hang : ((2 * h : ℕ) : ℝ) * Real.pi * (x - -L) / (L - -L) =
      Real.pi * (h : ℝ) * x / L + (h : ℝ) * Real.pi := by
    push_cast
    field_simp [hL]
    ring
  rw [hang, cos_add_nat_mul_pi, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul,
    fourierCosMode_def]

private lemma integral_fourierCosMode_mul_eq_zero {L : ℝ} (hL : L ≠ 0) {h₁ h₂ : ℕ}
    (hne : h₁ ≠ h₂) :
    ∫ x in (-L)..L, fourierCosMode L h₁ x * fourierCosMode L h₂ x = 0 := by
  have heq : (fun x : ℝ ↦ fourierCosMode L h₁ x * fourierCosMode L h₂ x) =
      fun x : ℝ ↦ ((-1 : ℝ) ^ h₁ * (-1 : ℝ) ^ h₂) *
        (Real.cos (((2 * h₁ : ℕ) : ℝ) * Real.pi * (x - -L) / (L - -L)) *
          Real.cos (((2 * h₂ : ℕ) : ℝ) * Real.pi * (x - -L) / (L - -L))) := by
    ext x
    rw [fourierCosMode_eq_negOnePow_mul_cos hL h₁ x, fourierCosMode_eq_negOnePow_mul_cos hL h₂ x]
    ring
  rw [heq, intervalIntegral.integral_const_mul,
    TauCeti.integral_cos_mul_cos_eq_zero (a := -L) (b := L) (by omega), mul_zero]

private lemma integral_fourierCosMode_sq {L : ℝ} (hL : L ≠ 0) {h : ℕ} (hh : 1 ≤ h) :
    ∫ x in (-L)..L, fourierCosMode L h x * fourierCosMode L h x = L := by
  have heq : (fun x : ℝ ↦ fourierCosMode L h x * fourierCosMode L h x) =
      fun x : ℝ ↦ Real.cos (((2 * h : ℕ) : ℝ) * Real.pi * (x - -L) / (L - -L)) ^ 2 := by
    ext x
    rw [fourierCosMode_eq_negOnePow_mul_cos hL h x]
    calc ((-1 : ℝ) ^ h * Real.cos (((2 * h : ℕ) : ℝ) * Real.pi * (x - -L) / (L - -L))) *
          ((-1 : ℝ) ^ h * Real.cos (((2 * h : ℕ) : ℝ) * Real.pi * (x - -L) / (L - -L)))
        = ((-1 : ℝ) ^ h * (-1 : ℝ) ^ h) *
            Real.cos (((2 * h : ℕ) : ℝ) * Real.pi * (x - -L) / (L - -L)) ^ 2 := by ring
      _ = Real.cos (((2 * h : ℕ) : ℝ) * Real.pi * (x - -L) / (L - -L)) ^ 2 := by
          rw [← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
  rw [heq, TauCeti.integral_cos_sq_pos (a := -L) (b := L) (by omega)]
  ring

/-- **Bessel's inequality for positive-frequency cosine modes on `[-L, L]`.** For `0 < L`,
`f ∈ L²([-L, L])`, and any finite set `s` of positive mode indices `h ≥ 1`, the sum of squared
Fourier cosine integrals over `s` is bounded by `L * ∫ x in (-L)..L, f x ^ 2`. -/
theorem bessel_fourierCosMode {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc (-L) L)))
    {s : Finset ℕ} (hs : ∀ h ∈ s, 1 ≤ h) :
    ∑ h ∈ s, (∫ x in (-L)..L, f x * fourierCosMode L h x) ^ 2 ≤
      L * ∫ x in (-L)..L, f x ^ 2 := by
  have hle : -L ≤ L := by linarith
  let c : ℕ → ℝ := fun h ↦ ∫ x in (-L)..L, f x * fourierCosMode L h x
  let φ : ℝ → ℝ := fun x ↦ ∑ h ∈ s, (c h / L) * fourierCosMode L h x
  have hφ_cont : Continuous φ :=
    continuous_finsetSum s fun h _ ↦ continuous_const.mul
      (Real.continuous_cos.comp (by fun_prop))
  have hf_int : IntervalIntegrable f MeasureTheory.volume (-L) L :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr (hf.integrable (by norm_num))
  have hf_sq : IntervalIntegrable (fun x ↦ f x ^ 2) MeasureTheory.volume (-L) L :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr hf.integrable_sq
  have hf_mode : ∀ h, IntervalIntegrable (fun x ↦ f x * fourierCosMode L h x)
      MeasureTheory.volume (-L) L := fun h ↦
    hf_int.mul_continuousOn (Real.continuous_cos.comp (by fun_prop)).continuousOn
  have hf_phi : IntervalIntegrable (fun x ↦ f x * φ x) MeasureTheory.volume (-L) L :=
    hf_int.mul_continuousOn hφ_cont.continuousOn
  have hphi_sq : IntervalIntegrable (fun x ↦ φ x ^ 2) MeasureTheory.volume (-L) L :=
    (hφ_cont.pow 2).intervalIntegrable (-L) L
  have hnonneg : 0 ≤ ∫ x in (-L)..L, (f x - φ x) ^ 2 :=
    intervalIntegral.integral_nonneg hle fun x _ ↦ sq_nonneg _
  have hexpand : (∫ x in (-L)..L, (f x - φ x) ^ 2) =
      (∫ x in (-L)..L, f x ^ 2) - 2 * (∫ x in (-L)..L, f x * φ x) +
        (∫ x in (-L)..L, φ x ^ 2) := by
    have hsub : (fun x ↦ (f x - φ x) ^ 2) =
        fun x ↦ f x ^ 2 - 2 * (f x * φ x) + φ x ^ 2 := by
      ext x
      ring
    rw [hsub, intervalIntegral.integral_add (hf_sq.sub (hf_phi.const_mul 2)) hphi_sq,
      intervalIntegral.integral_sub hf_sq (hf_phi.const_mul 2),
      intervalIntegral.integral_const_mul]
  have hint_fphi : (∫ x in (-L)..L, f x * φ x) = (1 / L) * ∑ h ∈ s, c h ^ 2 := by
    have h1 : (fun x ↦ f x * φ x) = fun x ↦ ∑ h ∈ s, (c h / L) * (f x * fourierCosMode L h x) := by
      ext x
      simp only [φ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      ring
    rw [h1, intervalIntegral.integral_finsetSum fun h _ ↦ (hf_mode h).const_mul (c h / L),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    change (c h / L) * c h = (1 / L) * c h ^ 2
    ring
  have hint_phisq : (∫ x in (-L)..L, φ x ^ 2) = (1 / L) * ∑ h ∈ s, c h ^ 2 := by
    have h1 : (fun x ↦ φ x ^ 2) = fun x ↦ ∑ h₁ ∈ s, ∑ h₂ ∈ s,
        (c h₁ / L) * (c h₂ / L) * (fourierCosMode L h₁ x * fourierCosMode L h₂ x) := by
      ext x
      simp only [φ, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h₁ _ ↦ Finset.sum_congr rfl fun h₂ _ ↦ ?_
      ring
    have hint_prod : ∀ h₁ h₂, IntervalIntegrable
        (fun x ↦ (c h₁ / L) * (c h₂ / L) * (fourierCosMode L h₁ x * fourierCosMode L h₂ x))
        MeasureTheory.volume (-L) L := fun h₁ h₂ ↦
      ((Real.continuous_cos.comp (by fun_prop)).mul
        (Real.continuous_cos.comp (by fun_prop)) |>.const_mul
        ((c h₁ / L) * (c h₂ / L))).intervalIntegrable (-L) L
    have hint_row : ∀ h₁, IntervalIntegrable
        (fun x ↦ ∑ h₂ ∈ s, (c h₁ / L) * (c h₂ / L) *
          (fourierCosMode L h₁ x * fourierCosMode L h₂ x))
        MeasureTheory.volume (-L) L := fun h₁ ↦
      (continuous_finsetSum s fun h₂ _ ↦
        ((Real.continuous_cos.comp (by fun_prop)).mul
          (Real.continuous_cos.comp (by fun_prop))).const_mul
          ((c h₁ / L) * (c h₂ / L))).intervalIntegrable (-L) L
    rw [h1, intervalIntegral.integral_finsetSum fun h₁ _ ↦ hint_row h₁]
    simp_rw [intervalIntegral.integral_finsetSum fun h₂ _ ↦ hint_prod _ h₂]
    have hinner : ∀ h₁ ∈ s, (∑ h₂ ∈ s, ∫ x in (-L)..L,
        (c h₁ / L) * (c h₂ / L) * (fourierCosMode L h₁ x * fourierCosMode L h₂ x)) =
        (1 / L) * c h₁ ^ 2 := by
      intro h₁ hh₁
      rw [Finset.sum_eq_single h₁]
      · rw [intervalIntegral.integral_const_mul,
          integral_fourierCosMode_sq hL.ne' (hs h₁ hh₁)]
        field_simp [hL.ne']
      · intro h₂ _ hne
        rw [intervalIntegral.integral_const_mul,
          integral_fourierCosMode_mul_eq_zero hL.ne' hne.symm, mul_zero]
      · intro hnot
        exact absurd hh₁ hnot
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  rw [hexpand, hint_fphi, hint_phisq] at hnonneg
  have hdiv : (1 / L) * ∑ h ∈ s, c h ^ 2 ≤ ∫ x in (-L)..L, f x ^ 2 := by linarith
  calc ∑ h ∈ s, c h ^ 2
      = L * ((1 / L) * ∑ h ∈ s, c h ^ 2) := by field_simp [hL.ne']
    _ ≤ L * ∫ x in (-L)..L, f x ^ 2 := mul_le_mul_of_nonneg_left hdiv hL.le

/-- **Riemann–Lebesgue / Bessel $L^2$ decay for cosine modes on `[-L, L]`.** For `0 < L` and
`f ∈ L²([-L, L])`, the Fourier cosine integrals `∫ x in (-L)..L, f x * fourierCosMode L h x`
converge to `0` as `h → ∞`. -/
theorem tendsto_integral_mul_fourierCosMode {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc (-L) L))) :
    Filter.Tendsto (fun h : ℕ ↦ ∫ x in (-L)..L, f x * fourierCosMode L h x)
      Filter.atTop (nhds 0) := by
  let g : ℕ → ℝ := fun h ↦
    if 1 ≤ h then (∫ x in (-L)..L, f x * fourierCosMode L h x) ^ 2 else 0
  have hg_sum : Summable g := by
    refine summable_of_sum_le (c := L * ∫ x in (-L)..L, f x ^ 2)
      (fun h ↦ by dsimp [g]; split_ifs <;> positivity) fun s ↦ ?_
    have hfilt : ∑ h ∈ s, g h =
        ∑ h ∈ s.filter (1 ≤ ·), (∫ x in (-L)..L, f x * fourierCosMode L h x) ^ 2 := by
      rw [← Finset.sum_filter]
    rw [hfilt]
    exact bessel_fourierCosMode hL hf fun h hh ↦ (Finset.mem_filter.mp hh).2
  have hg_tend : Filter.Tendsto g Filter.atTop (nhds 0) := hg_sum.tendsto_atTop_zero
  have hsq_tend : Filter.Tendsto
      (fun h : ℕ ↦ (∫ x in (-L)..L, f x * fourierCosMode L h x) ^ 2) Filter.atTop (nhds 0) := by
    refine hg_tend.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with h hh
    simp [g, hh]
  have habs_tend : Filter.Tendsto
      (fun h : ℕ ↦ ‖∫ x in (-L)..L, f x * fourierCosMode L h x‖) Filter.atTop (nhds 0) := by
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero, ← Real.norm_eq_abs]
      using hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr habs_tend

end PaperLib.ProbabilityTheory
