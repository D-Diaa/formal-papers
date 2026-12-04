module

public import PaperLib.Analysis.SpecialFunctions.ComplexBinomial.GammaChoose
public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import PaperLib.NumberTheory.Harmonic.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import PaperLib.Analysis.SpecialFunctions.ComplexGammaBinomial

/-!
# Complex Harmonic Numbers, Odd Harmonic Numbers, and Binomial Derivatives

This module defines complex harmonic numbers `Complex.harmonic`, complex odd harmonic numbers
`Complex.oddHarmonic`, and complex second-order odd harmonic numbers `Complex.oddHarmonicTwo` via
the digamma and trigamma functions, establishes their integer compatibility, negative-integer
reflection symmetries, half-integer bridge $H_{n + 1/2} = 2 O_{n + 1} - 2 \ln 2$, and computes the
complex derivatives of `Complex.gammaChoose` and `Ring.choose`, following.

## Main declarations

- `Complex.harmonic`, `Complex.oddHarmonic`, `Complex.oddHarmonicTwo`: definitions and unfolding
  equations for $H_z$, $O_z$, and $O_z^{(2)}$
- `Complex.harmonic_zero`, `Complex.harmonic_natCast`, `Complex.harmonic_add_one`,
  `Complex.harmonic_add_nat`, `Complex.harmonic_sub_harmonic_eq_sum`: recurrence and `ℕ`-cast
  compatibility for $H_z$
- `Complex.oddHarmonic_zero`, `Complex.oddHarmonic_one_half`, `Complex.oddHarmonic_natCast`,
  `Complex.oddHarmonic_neg_int`, `Complex.oddHarmonic_neg_natCast`,
  `Complex.harmonic_add_half`, `Complex.harmonic_sub_half`,
  `Complex.two_mul_oddHarmonic_eq_harmonic`: half-integer links, digamma duplication link, and
  reflection symmetry $O_{-n} = O_n$
- `Complex.oddHarmonicTwo_zero`, `Complex.oddHarmonicTwo_natCast`,
  `Complex.oddHarmonicTwo_neg_int`, `Complex.oddHarmonicTwo_neg_natCast`,
  `Complex.digamma_sub_digamma_nat`, `Complex.polygamma_one_sub_polygamma_one_nat`: second-order
  odd harmonic reflection symmetry $O_{-n}^{(2)} = -O_n^{(2)}$ and digamma/trigamma differences
- `Complex.hasDerivAt_harmonic`, `Complex.hasDerivAt_gammaChoose_add_left`,
  `Complex.hasDerivAt_gammaChoose_add_right`, `Complex.hasDerivAt_inv_gammaChoose_add_left`,
  `Complex.hasDerivAt_inv_gammaChoose_add_right`, `Complex.hasDerivAt_ringChoose_sum_erase`,
  `Complex.hasDerivAt_ringChoose_zero`, `Complex.hasDerivAt_ringChoose_succ_at_nat`,
  `Complex.hasDerivAt_ringChoose`, `Complex.hasDerivAt_ringChoose_eq_harmonic`:
  differentiation formulas for complex Gamma-binomial coefficients and polynomial binomials
-/

@[expose] public section

open Finset
open scoped Nat

namespace Complex

/-! ### Complex Harmonic and Odd Harmonic Numbers -/

/-- The complex harmonic number $H_z = \psi(z + 1) + \gamma$, extending `_root_.harmonic n` to
`ℂ \ {-1, -2, ...}`. -/
noncomputable def harmonic (z : ℂ) : ℂ :=
  digamma (z + 1) + Real.eulerMascheroniConstant

/-- Definitional expansion of `Complex.harmonic`. -/
theorem harmonic_def (z : ℂ) :
    harmonic z = digamma (z + 1) + Real.eulerMascheroniConstant :=
  rfl

/-- At `z = 0`, `Complex.harmonic 0 = 0`. -/
@[simp, grind =]
theorem harmonic_zero : harmonic 0 = 0 := by
  rw [harmonic_def, zero_add, digamma_one]
  ring

/-- Compatibility with rational `harmonic`: for every `n : ℕ`,
`Complex.harmonic (n : ℂ) = (_root_.harmonic n : ℂ)`. -/
@[simp, grind =]
theorem harmonic_natCast (n : ℕ) : harmonic (n : ℂ) = (_root_.harmonic n : ℂ) := by
  rw [harmonic_def, digamma_nat_add_one]
  ring

/-- Shift recurrence for `Complex.harmonic`: $H_{z + 1} = H_z + (z + 1)^{-1}$ whenever
`z + 1 ∉ -ℕ`. -/
theorem harmonic_add_one {z : ℂ} (hz : ∀ m : ℕ, z + 1 ≠ -(m : ℂ)) :
    harmonic (z + 1) = harmonic z + (z + 1)⁻¹ := by
  rw [harmonic_def, harmonic_def, show z + 1 + 1 = (z + 1) + 1 by ring,
    digamma_apply_add_one (z + 1) hz]
  ring

/-- Iterated shift recurrence for `Complex.harmonic`:
$H_{z + n} = H_z + \sum_{k=0}^{n-1} (z + 1 + k)^{-1}$ whenever `z + 1 ∉ -ℕ`. -/
theorem harmonic_add_nat {z : ℂ} (hz : ∀ m : ℕ, z + 1 ≠ -(m : ℂ)) (n : ℕ) :
    harmonic (z + n) = harmonic z + ∑ k ∈ range n, (z + 1 + k)⁻¹ := by
  rw [harmonic_def, harmonic_def, show z + n + 1 = (z + 1) + n by ring,
    digamma_apply_add_nat hz n]
  ring

/-- Shifted harmonic difference for `n : ℕ`:
$H_z - H_{z - n} = \sum_{j=0}^{n-1} (z - j)^{-1}$ whenever `z + 1 - n ∉ -ℕ`. -/
theorem harmonic_sub_harmonic_eq_sum {z : ℂ} (n : ℕ) (hz : ∀ m : ℕ, z + 1 - n ≠ -(m : ℂ)) :
    harmonic z - harmonic (z - n) = ∑ j ∈ range n, (z - j)⁻¹ := by
  have h := harmonic_add_nat (z := z - n) (by simpa [sub_add_eq_add_sub] using hz) n
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_left, ← sum_range_reflect (fun j ↦ (z - j)⁻¹) n]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < n := mem_range.mp hj
  have hsub : n - 1 - j < n := by omega
  have hcast : z - ((n - 1 - j : ℕ) : ℂ) = z - n + 1 + j := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hcast]

/-- The complex odd harmonic number $O_z = \frac{1}{2}(H_{z - 1/2} + 2 \ln 2)$, extending
`Harmonic.oddHarmonic n 1` to `ℂ` and satisfying $O_{-n} = O_n$ for all `n : ℤ`. -/
noncomputable def oddHarmonic (z : ℂ) : ℂ :=
  (harmonic (z - 1 / 2) + 2 * log 2) / 2

/-- Definitional expansion of `Complex.oddHarmonic`. -/
theorem oddHarmonic_def (z : ℂ) :
    oddHarmonic z = (harmonic (z - 1 / 2) + 2 * log 2) / 2 :=
  rfl

/-- Half-integer harmonic link for arbitrary `z : ℂ`:
$H_{z + 1/2} = 2 O_{z + 1} - 2 \ln 2$. -/
theorem harmonic_add_half (z : ℂ) :
    harmonic (z + 1 / 2) = 2 * oddHarmonic (z + 1) - 2 * log 2 := by
  rw [oddHarmonic_def, show z + 1 - 1 / 2 = z + 1 / 2 by ring]
  ring

/-- Half-integer harmonic link at `z - 1/2`:
$H_{z - 1/2} = 2 O_z - 2 \ln 2$. -/
theorem harmonic_sub_half (z : ℂ) :
    harmonic (z - 1 / 2) = 2 * oddHarmonic z - 2 * log 2 := by
  rw [oddHarmonic_def]
  ring

/-- Duplication relation connecting `Complex.oddHarmonic` and `Complex.harmonic`:
$2\,O_z = 2\,H_{2z - 1} - H_{z - 1}$ whenever `2 * z ∉ -ℕ`. -/
theorem two_mul_oddHarmonic_eq_harmonic {z : ℂ} (hz : ∀ m : ℕ, 2 * z ≠ -(m : ℂ)) :
    2 * oddHarmonic z = 2 * harmonic (2 * z - 1) - harmonic (z - 1) := by
  have hdup := digamma_two_mul hz
  rw [oddHarmonic_def, harmonic_def, harmonic_def, harmonic_def,
    show z - 1 / 2 + 1 = z + 1 / 2 by ring,
    show 2 * z - 1 + 1 = 2 * z by ring,
    show z - 1 + 1 = z by ring, hdup]
  ring

/-- At `z = 0`, `Complex.oddHarmonic 0 = 0`. -/
@[simp, grind =]
theorem oddHarmonic_zero : oddHarmonic 0 = 0 := by
  rw [oddHarmonic_def, harmonic_def, show (0 : ℂ) - 1 / 2 + 1 = 1 / 2 by norm_num,
    digamma_one_half]
  ring

/-- At `z = 2⁻¹`, `Complex.oddHarmonic 2⁻¹ = Complex.log 2`. -/
@[simp, grind =]
theorem oddHarmonic_inv_two : oddHarmonic 2⁻¹ = log 2 := by
  rw [oddHarmonic_def, show (2⁻¹ : ℂ) - 1 / 2 = 0 by norm_num, harmonic_zero, zero_add]
  ring

/-- At `z = 1 / 2`, `Complex.oddHarmonic (1 / 2) = Complex.log 2`. -/
theorem oddHarmonic_one_half : oddHarmonic (1 / 2) = log 2 := by
  rw [one_div, oddHarmonic_inv_two]

/-- Compatibility with real odd harmonic numbers: for every `n : ℕ`,
`Complex.oddHarmonic (n : ℂ) = (Harmonic.oddHarmonic n 1 : ℂ)`. -/
@[simp, grind =]
theorem oddHarmonic_natCast (n : ℕ) :
    oddHarmonic (n : ℂ) = (Harmonic.oddHarmonic n 1 : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hneq : ∀ m : ℕ, (n : ℂ) - 1 / 2 + 1 ≠ -(m : ℂ) := fun m hm ↦ by
      have hre := congrArg Complex.re hm
      norm_num at hre
      linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
    rw [Nat.cast_succ, oddHarmonic_def,
      show (n : ℂ) + 1 - 1 / 2 = ((n : ℂ) - 1 / 2) + 1 by ring, harmonic_add_one hneq,
      show ((n : ℂ) - 1 / 2).harmonic + ((n : ℂ) - 1 / 2 + 1)⁻¹ + 2 * log 2 =
        (((n : ℂ) - 1 / 2).harmonic + 2 * log 2) + ((n : ℂ) - 1 / 2 + 1)⁻¹ by ring,
      add_div, ← oddHarmonic_def, ih, Harmonic.oddHarmonic_succ, Real.rpow_neg_one, ofReal_add,
      ofReal_inv]
    congr 1
    have hinv : ((n : ℂ) - 1 / 2 + 1)⁻¹ / 2 = (2 * (n : ℂ) + 1)⁻¹ := by
      have hhalf : (n : ℂ) - 1 / 2 + 1 = (2 * (n : ℂ) + 1) / 2 := by ring
      rw [hhalf, inv_div, div_div, mul_comm (2 * (n : ℂ) + 1) 2, ← div_div,
        div_self two_ne_zero, one_div]
    rw [hinv]
    push_cast
    rfl

/-- Reflection symmetry at integers: `Complex.oddHarmonic (-n : ℂ) = Complex.oddHarmonic (n : ℂ)`
for all `n : ℤ`. -/
theorem oddHarmonic_neg_int (n : ℤ) : oddHarmonic (-n : ℂ) = oddHarmonic (n : ℂ) := by
  rw [oddHarmonic_def, oddHarmonic_def, harmonic_def, harmonic_def]
  have hs : ∀ k : ℤ, ((n : ℂ) + 1 / 2) ≠ k := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    norm_num at hre
    have : 2 * n + 1 = 2 * k := by exact_mod_cast (by linarith : 2 * (n : ℝ) + 1 = 2 * (k : ℝ))
    omega
  have href := digamma_one_sub hs
  have hcot : cot ((Real.pi : ℂ) * ((n : ℂ) + 1 / 2)) = 0 := by
    rw [cot_eq_cos_div_sin, mul_add, mul_one_div, cos_add_pi_div_two, sin_add_pi_div_two]
    have hsin : sin ((Real.pi : ℂ) * (n : ℂ)) = 0 := by
      rw [← ofReal_intCast, ← ofReal_mul, ← ofReal_sin,
        show Real.pi * (n : ℝ) = (n : ℝ) * Real.pi by ring, Real.sin_int_mul_pi, ofReal_zero]
    rw [hsin, neg_zero, zero_div]
  rw [hcot, mul_zero, add_zero] at href
  rw [show (-n : ℂ) - 1 / 2 + 1 = 1 - ((n : ℂ) + 1 / 2) by ring, href,
    show (n : ℂ) - 1 / 2 + 1 = (n : ℂ) + 1 / 2 by ring]

/-- Negative-integer odd harmonic evaluation via `Harmonic.oddHarmonic`:
`oddHarmonic (-(n : ℂ)) = (Harmonic.oddHarmonic n 1 : ℂ)` for `n : ℕ`. -/
@[simp]
theorem oddHarmonic_neg_natCast (n : ℕ) :
    oddHarmonic (-(n : ℂ)) = (Harmonic.oddHarmonic n 1 : ℂ) := by
  simpa only [Int.cast_natCast, neg_neg] using
    (oddHarmonic_neg_int (n : ℤ)).trans (oddHarmonic_natCast n)

/-- The complex second-order odd harmonic number
$O_z^{(2)} = \frac{1}{4}(\frac{\pi^2}{2} - \psi'(z + \frac{1}{2}))$, extending
`Harmonic.oddHarmonic n 2` to `ℂ` and satisfying $O_{-n}^{(2)} = -O_n^{(2)}$ for `n : ℤ`. -/
noncomputable def oddHarmonicTwo (z : ℂ) : ℂ :=
  ((Real.pi : ℂ) ^ 2 / 2 - polygamma 1 (z + 1 / 2)) / 4

/-- Definitional expansion of `Complex.oddHarmonicTwo`. -/
theorem oddHarmonicTwo_def (z : ℂ) :
    oddHarmonicTwo z = ((Real.pi : ℂ) ^ 2 / 2 - polygamma 1 (z + 1 / 2)) / 4 :=
  rfl

/-- At `z = 0`, `Complex.oddHarmonicTwo 0 = 0`. -/
@[simp, grind =]
theorem oddHarmonicTwo_zero : oddHarmonicTwo 0 = 0 := by
  rw [oddHarmonicTwo_def, zero_add, polygamma_one_one_half]
  ring

/-- Compatibility with second-order real odd harmonic numbers: for every `n : ℕ`,
`Complex.oddHarmonicTwo (n : ℂ) = (Harmonic.oddHarmonic n 2 : ℂ)`. -/
@[simp, grind =]
theorem oddHarmonicTwo_natCast (n : ℕ) :
    oddHarmonicTwo (n : ℂ) = (Harmonic.oddHarmonic n 2 : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hneq : ∀ m : ℕ, (n : ℂ) + 1 / 2 + m ≠ 0 := fun m hm ↦ by
      have hre := congrArg Complex.re hm
      norm_num at hre
      linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
    rw [Nat.cast_succ, oddHarmonicTwo_def,
      show (n : ℂ) + 1 + 1 / 2 = ((n : ℂ) + 1 / 2) + 1 by ring,
      polygamma_add_one le_rfl hneq]
    have hhalf_ne : (n : ℂ) + 1 / 2 ≠ 0 := by simpa using hneq 0
    have hstep :
        ((Real.pi : ℂ) ^ 2 / 2 -
            (polygamma 1 ((n : ℂ) + 1 / 2) + (-1 : ℂ) ^ 1 * (Nat.factorial 1 : ℂ) /
              ((n : ℂ) + 1 / 2) ^ 2)) / 4 =
          oddHarmonicTwo (n : ℂ) + 1 / (2 * (n : ℂ) + 1) ^ 2 := by
      rw [oddHarmonicTwo_def]
      have h2n : 2 * (n : ℂ) + 1 = 2 * ((n : ℂ) + 1 / 2) := by ring
      rw [h2n]
      field_simp [hhalf_ne]
      norm_num
      ring
    rw [hstep, ih, Harmonic.oddHarmonic_succ, ofReal_add]
    congr 1
    have hpos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
    have hrpow : (2 * (n : ℝ) + 1) ^ (-2 : ℝ) = 1 / (2 * (n : ℝ) + 1) ^ (2 : ℕ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le,
        Real.rpow_natCast, one_div]
    rw [hrpow, ofReal_div, ofReal_one, ofReal_pow]
    push_cast
    rfl

/-- Odd reflection symmetry at integers:
`Complex.oddHarmonicTwo (-n : ℂ) = -Complex.oddHarmonicTwo (n : ℂ)` for all `n : ℤ`. -/
theorem oddHarmonicTwo_neg_int (n : ℤ) : oddHarmonicTwo (-n : ℂ) = -oddHarmonicTwo (n : ℂ) := by
  rw [oddHarmonicTwo_def, oddHarmonicTwo_def]
  have hs : ∀ k : ℤ, ((n : ℂ) + 1 / 2) ≠ k := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    norm_num at hre
    have : 2 * n + 1 = 2 * k := by exact_mod_cast (by linarith : 2 * (n : ℝ) + 1 = 2 * (k : ℝ))
    omega
  have href := polygamma_one_one_sub_add hs
  have hsin : sin ((Real.pi : ℂ) * ((n : ℂ) + 1 / 2)) ^ 2 = 1 := by
    rw [mul_add, mul_one_div, sin_add_pi_div_two]
    have hsin0 : sin ((Real.pi : ℂ) * (n : ℂ)) = 0 := by
      rw [← ofReal_intCast, ← ofReal_mul, ← ofReal_sin,
        show Real.pi * (n : ℝ) = (n : ℝ) * Real.pi by ring, Real.sin_int_mul_pi, ofReal_zero]
    linear_combination
      cos_sq_add_sin_sq ((Real.pi : ℂ) * (n : ℂ)) - sin ((Real.pi : ℂ) * (n : ℂ)) * hsin0
  rw [div_pow, hsin, div_one] at href
  have hsub : (-n : ℂ) + 1 / 2 = 1 - ((n : ℂ) + 1 / 2) := by ring
  rw [hsub]
  linear_combination -href / 4

/-- Negative-integer evaluation of `Complex.oddHarmonicTwo` for `n : ℕ`:
`oddHarmonicTwo (-(n : ℂ)) = -(Harmonic.oddHarmonic n 2 : ℂ)`. -/
@[simp]
theorem oddHarmonicTwo_neg_natCast (n : ℕ) :
    oddHarmonicTwo (-(n : ℂ)) = -(Harmonic.oddHarmonic n 2 : ℂ) := by
  simpa only [Int.cast_natCast] using
    (oddHarmonicTwo_neg_int (n : ℤ)).trans (congrArg Neg.neg (oddHarmonicTwo_natCast n))

/-- Digamma shift difference expressed via `Complex.oddHarmonic`:
$\psi(x) - \psi(x - n) = 2\bigl(O_{x - 1/2} - O_{x - n - 1/2}\bigr)$ for all `x : ℂ` and `n : ℕ`. -/
theorem digamma_sub_digamma_nat (x : ℂ) (n : ℕ) :
    digamma x - digamma (x - n) =
      2 * (oddHarmonic (x - 1 / 2) - oddHarmonic (x - n - 1 / 2)) := by
  rw [oddHarmonic_def, oddHarmonic_def, harmonic_def, harmonic_def]
  have h1 : x - 1 / 2 - 1 / 2 + 1 = x := by ring
  have h2 : x - n - 1 / 2 - 1 / 2 + 1 = x - n := by ring
  rw [h1, h2]
  ring

/-- Trigamma shift difference expressed via `Complex.oddHarmonicTwo`:
$\psi'(x) - \psi'(x - n) = 4\bigl(O_{x - n - 1/2}^{(2)} - O_{x - 1/2}^{(2)}\bigr)$
for all `x : ℂ` and `n : ℕ`. -/
theorem polygamma_one_sub_polygamma_one_nat (x : ℂ) (n : ℕ) :
    polygamma 1 x - polygamma 1 (x - n) =
      4 * (oddHarmonicTwo (x - n - 1 / 2) - oddHarmonicTwo (x - 1 / 2)) := by
  rw [oddHarmonicTwo_def, oddHarmonicTwo_def]
  have h1 : x - 1 / 2 + 1 / 2 = x := by ring
  have h2 : x - n - 1 / 2 + 1 / 2 = x - n := by ring
  rw [h1, h2]
  ring

/-! ### Derivatives of Complex Gamma-Binomial Coefficients -/

/-- `Complex.harmonic` is complex differentiable at every `z` with `z + 1 ∉ -ℕ`, with derivative
`polygamma 1 (z + 1)`. -/
theorem hasDerivAt_harmonic {z : ℂ} (hz : ∀ m : ℕ, z + 1 + m ≠ 0) :
    HasDerivAt harmonic (polygamma 1 (z + 1)) z := by
  have hd : HasDerivAt (fun w : ℂ ↦ polygamma 0 (w + 1) + Real.eulerMascheroniConstant)
      (polygamma 1 (z + 1)) z := by
    have h0 := (differentiableAt_polygamma 0 hz).hasDerivAt.comp z
      ((hasDerivAt_id' z).add_const 1)
    rw [← polygamma_succ, mul_one] at h0
    exact h0.add_const _
  refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
  simp [harmonic_def]

private lemma hasDerivAt_Gamma_add_const (c z : ℂ) (hzc : ∀ m : ℕ, z + c ≠ -(m : ℂ)) :
    HasDerivAt (fun w : ℂ ↦ Gamma (w + c)) (Gamma (z + c) * digamma (z + c)) z := by
  have hdiff : DifferentiableAt ℂ (fun w : ℂ ↦ Gamma (w + c)) z :=
    (differentiableAt_Gamma _ hzc).comp z ((hasDerivAt_id' z).add_const c).differentiableAt
  have hlog : logDeriv (fun w : ℂ ↦ Gamma (w + c)) z = 1 * digamma (z + c) :=
    ((hasDerivAt_id' z).add_const c).logDeriv_Gamma hzc
  rw [logDeriv_apply, one_mul] at hlog
  have hG : Gamma (z + c) ≠ 0 := Gamma_ne_zero hzc
  have hderiv : deriv (fun w : ℂ ↦ Gamma (w + c)) z = Gamma (z + c) * digamma (z + c) := by
    rw [div_eq_iff hG] at hlog
    linear_combination hlog
  exact hderiv ▸ hdiff.hasDerivAt

private lemma hasDerivAt_inv_Gamma_add_const (c z : ℂ) (hzc : ∀ m : ℕ, z + c ≠ -(m : ℂ)) :
    HasDerivAt (fun w : ℂ ↦ (Gamma (w + c))⁻¹)
      (-(Gamma (z + c))⁻¹ * digamma (z + c)) z := by
  have hG : Gamma (z + c) ≠ 0 := Gamma_ne_zero hzc
  have hinv := (hasDerivAt_Gamma_add_const c z hzc).inv hG
  refine hinv.congr_deriv ?_
  field_simp [hG]

/-- Derivative of `w ↦ Complex.gammaChoose (w + a) b` with respect to `w` away from poles:
$$\frac{d}{dw} \binom{w + a}{b}_\Gamma = \binom{w + a}{b}_\Gamma (H_{w + a} - H_{w + a - b}).$$ -/
theorem hasDerivAt_gammaChoose_add_left (a b x : ℂ)
    (hxa : ∀ m : ℕ, x + a + 1 ≠ -(m : ℂ))
    (hxab : ∀ m : ℕ, x + a - b + 1 ≠ -(m : ℂ)) :
    HasDerivAt (fun w : ℂ ↦ gammaChoose (w + a) b)
      (gammaChoose (x + a) b * (harmonic (x + a) - harmonic (x + a - b))) x := by
  have h1 := hasDerivAt_Gamma_add_const (a + 1) x (fun m h ↦ hxa m (by linear_combination h))
  have h2 := hasDerivAt_inv_Gamma_add_const (a - b + 1) x
    (fun m h ↦ hxab m (by linear_combination h))
  have hmul := (h1.mul_const (Gamma (b + 1))⁻¹).mul h2
  refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
  · dsimp only [Pi.mul_def]
    rw [gammaChoose_def, div_eq_mul_inv, mul_inv,
      show w + (a + 1) = w + a + 1 by ring,
      show w + (a - b + 1) = w + a - b + 1 by ring]
    ring
  · rw [gammaChoose_def, harmonic_def, harmonic_def, div_eq_mul_inv, mul_inv,
      show x + (a + 1) = x + a + 1 by ring,
      show x + (a - b + 1) = x + a - b + 1 by ring]
    ring

/-- Derivative of `w ↦ (Complex.gammaChoose (w + a) b)⁻¹` with respect to `w`:
$$\frac{d}{dw} \binom{w + a}{b}_\Gamma^{-1} =
  \binom{w + a}{b}_\Gamma^{-1} (H_{w + a - b} - H_{w + a}).$$ -/
theorem hasDerivAt_inv_gammaChoose_add_left (a b x : ℂ)
    (hb : Gamma (b + 1) ≠ 0)
    (hxa : ∀ m : ℕ, x + a + 1 ≠ -(m : ℂ))
    (hxab : ∀ m : ℕ, x + a - b + 1 ≠ -(m : ℂ)) :
    HasDerivAt (fun w : ℂ ↦ (gammaChoose (w + a) b)⁻¹)
      ((gammaChoose (x + a) b)⁻¹ * (harmonic (x + a - b) - harmonic (x + a))) x := by
  have hne : gammaChoose (x + a) b ≠ 0 :=
    (gammaChoose_ne_zero_iff (x + a) b).2 ⟨Gamma_ne_zero hxa, hb, Gamma_ne_zero hxab⟩
  refine ((hasDerivAt_gammaChoose_add_left a b x hxa hxab).inv hne).congr_deriv ?_
  field_simp [hne]
  ring

/-- Derivative of `w ↦ Complex.gammaChoose a (w + b)` with respect to `w` away from poles:
$$\frac{d}{dw} \binom{a}{w + b}_\Gamma =
  \binom{a}{w + b}_\Gamma (H_{a - (w + b)} - H_{w + b}).$$ -/
theorem hasDerivAt_gammaChoose_add_right (a b x : ℂ)
    (hxb : ∀ m : ℕ, x + b + 1 ≠ -(m : ℂ))
    (haxb : ∀ m : ℕ, a - (x + b) + 1 ≠ -(m : ℂ)) :
    HasDerivAt (fun w : ℂ ↦ gammaChoose a (w + b))
      (gammaChoose a (x + b) * (harmonic (a - (x + b)) - harmonic (x + b))) x := by
  have h1 := hasDerivAt_inv_Gamma_add_const (b + 1) x (fun m h ↦ hxb m (by linear_combination h))
  have h2 := (hasDerivAt_inv_Gamma_add_const (a - b + 1) (-x)
    (fun m h ↦ haxb m (by linear_combination h))).comp x (hasDerivAt_neg' x)
  have hmul := (h1.mul h2).const_mul (Gamma (a + 1))
  refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
  · dsimp only [Pi.mul_def, Function.comp_apply]
    rw [gammaChoose_def, div_eq_mul_inv, mul_inv,
      show w + (b + 1) = w + b + 1 by ring,
      show -w + (a - b + 1) = a - (w + b) + 1 by ring]
  · dsimp only [Pi.mul_def, Function.comp_apply]
    rw [gammaChoose_def, harmonic_def, harmonic_def, div_eq_mul_inv, mul_inv,
      show x + (b + 1) = x + b + 1 by ring,
      show -x + (a - b + 1) = a - (x + b) + 1 by ring]
    ring

/-- Derivative of `w ↦ (Complex.gammaChoose a (w + b))⁻¹` with respect to `w`:
$$\frac{d}{dw} \binom{a}{w + b}_\Gamma^{-1} =
  \binom{a}{w + b}_\Gamma^{-1} (H_{w + b} - H_{a - (w + b)}).$$ -/
theorem hasDerivAt_inv_gammaChoose_add_right (a b x : ℂ)
    (ha : Gamma (a + 1) ≠ 0)
    (hxb : ∀ m : ℕ, x + b + 1 ≠ -(m : ℂ))
    (haxb : ∀ m : ℕ, a - (x + b) + 1 ≠ -(m : ℂ)) :
    HasDerivAt (fun w : ℂ ↦ (gammaChoose a (w + b))⁻¹)
      ((gammaChoose a (x + b))⁻¹ * (harmonic (x + b) - harmonic (a - (x + b)))) x := by
  have hne : gammaChoose a (x + b) ≠ 0 :=
    (gammaChoose_ne_zero_iff a (x + b)).2 ⟨ha, Gamma_ne_zero hxb, Gamma_ne_zero haxb⟩
  refine ((hasDerivAt_gammaChoose_add_right a b x hxb haxb).inv hne).congr_deriv ?_
  field_simp [hne]
  ring

private lemma prod_range_sub_eq_descPochhammer (r : ℂ) : ∀ k : ℕ,
    ∏ j ∈ range k, (r - (j : ℂ)) = (descPochhammer ℤ k).smeval r
  | 0 => by simp
  | k + 1 => by
    rw [prod_range_succ, prod_range_sub_eq_descPochhammer r k, descPochhammer_succ_right,
      Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_one]

private lemma ringChoose_eq_inv_factorial_mul_prod (k : ℕ) (w : ℂ) :
    Ring.choose w k = (k ! : ℂ)⁻¹ * ∏ j ∈ range k, (w - (j : ℂ)) := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose w k
  rw [nsmul_eq_mul] at h
  have hfact : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [prod_range_sub_eq_descPochhammer, h, ← mul_assoc, inv_mul_cancel₀ hfact, one_mul]

private lemma hasDerivAt_prod_range_sub (k : ℕ) (x : ℂ) :
    HasDerivAt (fun w : ℂ ↦ ∏ j ∈ range k, (w - (j : ℂ)))
      (∑ j ∈ range k, ∏ i ∈ (range k).erase j, (x - (i : ℂ))) x := by
  induction k with
  | zero => simp [hasDerivAt_const]
  | succ k ih =>
    have hmul := ih.mul ((hasDerivAt_id' x).sub_const (k : ℂ))
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
    · dsimp only [Pi.mul_def]
      rw [prod_range_succ]
    · rw [sum_range_succ, Finset.range_add_one, Finset.erase_insert (notMem_range_self)]
      have hsub : ∑ j ∈ range k, ∏ i ∈ (insert k (range k)).erase j, (x - (i : ℂ)) =
          (∑ j ∈ range k, ∏ i ∈ (range k).erase j, (x - (i : ℂ))) * (x - (k : ℂ)) := by
        rw [sum_mul]
        refine sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≠ k := (mem_range.mp hj).ne
        rw [Finset.erase_insert_of_ne hjk.symm, Finset.prod_insert (by simp), mul_comm]
      rw [hsub, mul_one]

/-- Unconditional derivative of `w ↦ Ring.choose w k` for every `k : ℕ` and every `x : ℂ`. -/
theorem hasDerivAt_ringChoose_sum_erase (k : ℕ) (x : ℂ) :
    HasDerivAt (fun w : ℂ ↦ Ring.choose w k)
      ((k ! : ℂ)⁻¹ * ∑ j ∈ range k, ∏ i ∈ (range k).erase j, (x - (i : ℂ))) x := by
  have hc := (hasDerivAt_prod_range_sub k x).const_mul (k ! : ℂ)⁻¹
  exact hc.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ ringChoose_eq_inv_factorial_mul_prod k w)

/-- Derivative of `w ↦ Ring.choose w k` at `w = 0` for `1 ≤ k`:
`(d/dw)|_{w=0} \binom{w}{k} = (-1)^{k-1} / k`. -/
theorem hasDerivAt_ringChoose_zero {k : ℕ} (hk : 1 ≤ k) :
    HasDerivAt (fun w : ℂ ↦ Ring.choose w k) ((-1 : ℂ) ^ (k - 1) / (k : ℂ)) 0 := by
  refine (hasDerivAt_ringChoose_sum_erase k 0).congr_deriv ?_
  have hsum : ∑ j ∈ range k, ∏ i ∈ (range k).erase j, ((0 : ℂ) - (i : ℂ)) =
      (-1 : ℂ) ^ (k - 1) * ((k - 1)! : ℂ) := by
    rw [Finset.sum_eq_single 0]
    · simp only [zero_sub]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      clear hk
      simp only [add_tsub_cancel_right]
      induction m with
      | zero => simp
      | succ m ih =>
        have hmem : m + 1 ∉ (range (m + 1)).erase 0 := by simp
        have hset : (range (m + 1 + 1)).erase 0 = insert (m + 1) ((range (m + 1)).erase 0) := by
          rw [Finset.range_add_one, Finset.erase_insert_of_ne (Nat.succ_ne_zero m)]
        rw [hset, Finset.prod_insert hmem, ih, Nat.factorial_succ, pow_succ]
        push_cast
        ring
    · intro j hj hj0
      refine Finset.prod_eq_zero (i := 0) ?_ (by simp)
      exact Finset.mem_erase.mpr ⟨hj0.symm, mem_range.mpr hk⟩
    · intro h0; exact False.elim (h0 (mem_range.mpr hk))
  rw [hsum]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.factorial_succ]
  have hm_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  push_cast
  field_simp [hm_ne, hm1_ne]

/-- Derivative of `w ↦ Ring.choose w (n + 1)` at `w = n`:
`(d/dw)|_{w=n} \binom{w}{n + 1} = (n + 1)⁻¹`. -/
theorem hasDerivAt_ringChoose_succ_at_nat (n : ℕ) :
    HasDerivAt (fun w : ℂ ↦ Ring.choose w (n + 1)) (((n : ℂ) + 1)⁻¹) (n : ℂ) := by
  refine (hasDerivAt_ringChoose_sum_erase (n + 1) n).congr_deriv ?_
  have hsum : ∑ j ∈ range (n + 1), ∏ i ∈ (range (n + 1)).erase j, ((n : ℂ) - (i : ℂ)) =
      (n ! : ℂ) := by
    rw [Finset.sum_eq_single n]
    · rw [Finset.range_add_one, Finset.erase_insert (notMem_range_self),
        prod_range_sub_eq_descPochhammer]
      have hp := Ring.descPochhammer_eq_factorial_smul_choose (n : ℂ) n
      rw [nsmul_eq_mul, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, mul_one] at hp
      exact hp
    · intro j hj hjn
      refine Finset.prod_eq_zero (i := n) ?_ (sub_self (n : ℂ))
      exact Finset.mem_erase.mpr ⟨hjn.symm, mem_range.mpr (Nat.lt_succ_self n)⟩
    · intro hn; exact False.elim (hn (mem_range.mpr (Nat.lt_succ_self n)))
  rw [hsum, Nat.factorial_succ]
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1_ne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  push_cast
  field_simp [hn_ne, hn1_ne]

/-- Derivative of `w ↦ Ring.choose w k` for `k : ℕ`:
for every `x : ℂ` avoiding `{0, ..., k - 1}`,
`HasDerivAt (fun w : ℂ ↦ Ring.choose w k) (Ring.choose x k * ∑ j ∈ range k, (x - j)⁻¹) x`. -/
theorem hasDerivAt_ringChoose (k : ℕ) (x : ℂ) (hx : ∀ j : ℕ, j < k → x - j ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ Ring.choose w k)
      (Ring.choose x k * ∑ j ∈ range k, (x - j)⁻¹) x := by
  refine (hasDerivAt_ringChoose_sum_erase k x).congr_deriv ?_
  rw [ringChoose_eq_inv_factorial_mul_prod, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hxj : x - (j : ℂ) ≠ 0 := hx j (mem_range.mp hj)
  rw [← Finset.mul_prod_erase (range k) (fun i ↦ x - (i : ℂ)) hj]
  field_simp [hxj]

/-- Derivative of `w ↦ Ring.choose w k` expressed via `Complex.harmonic`:
for every `x : ℂ` with `x + 1 - k ∉ -ℕ`,
`HasDerivAt (fun w ↦ Ring.choose w k) (Ring.choose x k * (harmonic x - harmonic (x - k))) x`. -/
theorem hasDerivAt_ringChoose_eq_harmonic (k : ℕ) (x : ℂ)
    (hx : ∀ m : ℕ, x + 1 - k ≠ -(m : ℂ)) :
    HasDerivAt (fun w : ℂ ↦ Ring.choose w k)
      (Ring.choose x k * (harmonic x - harmonic (x - k))) x := by
  have hx_lt : ∀ j : ℕ, j < k → x - j ≠ 0 := fun j hj h0 ↦ by
    refine hx (k - 1 - j) ?_
    have hcast : ((k - 1 - j : ℕ) : ℂ) = (k : ℂ) - 1 - (j : ℂ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]
    linear_combination h0
  rw [harmonic_sub_harmonic_eq_sum k hx]
  exact hasDerivAt_ringChoose k x hx_lt

end Complex
