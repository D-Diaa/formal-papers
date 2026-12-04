module

public import PaperLib.Analysis.LaplaceTransform.BromwichRieszKernel
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.SrivastavaDaoust
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.SpecialFunctions.Gamma.MellinBarnes

/-!
# Pochhammer Symbols and Vertical Gamma Integrals

This module develops integer-indexed Pochhammer identities built on
`Hypergeometric.complexPochhammer`, recurrence and duplication formulas for `Complex.Gammaℝ` and
`Complex.Gammaℂ`, the half-normalized vertical contour integral `Complex.verticalLineIntegralHalf`
built on `_root_.verticalLineIntegral`, and unconditional vertical integrability, Barnes' first
lemma (for both `Complex.Gamma` and `Complex.Gammaℝ`), and boundary-sharpness theorems under
standard Lean axioms.

The open-strip vertical integrability theorem and Barnes' first lemma are proved via
Fourier--Mellin Plancherel duality on `L¹(ℝ) ∩ L²(ℝ)` using `TauCeti`'s
`Gamma.MellinBarnes` (`Complex.hasMellin_one_add_cpow_neg`) and `Fourier.LpSpace`
(`MeasureTheory.Integrable.coeFn_fourier_toLp`), together with `mellin_eq_fourier` and
`MeasureTheory.Lp.inner_fourier_eq`. (Note: `PaperLib.Analysis.SpecialFunctions.BarnesIntegral`
is not imported here because its upstream `TauCeti` split-module imports fail on the current pin.)

## Main declarations

* Integer-indexed Pochhammer symbol and archimedean Gamma factors (standard Lean axioms):
  `Complex.pochhammerInt`, `Complex.pochhammerInt_def`, `Complex.pochhammerInt_zero`,
  `Complex.pochhammerInt_one`, `Complex.pochhammerInt_succ`, `Complex.pochhammerInt_pred`,
  `Complex.pochhammerInt_add`, `Complex.pochhammerInt_add_nat`,
  `Complex.pochhammerInt_natCast`, `Complex.pochhammerInt_neg_eq_inv`,
  `Complex.pochhammerInt_neg`, `Complex.Gammaℝ_add_two_eq`, `Complex.Gammaℂ_add_one_eq`,
  `Complex.Gammaℝ_mul_Gammaℝ_add_one_eq`, `Complex.Gammaℝ_div_Gammaℝ_eq_pochhammerInt`,
  `Complex.Gammaℝ_div_Gammaℝ_eq_pochhammerInt_of_ne_zero`, `Complex.Gammaℝ_add_two_mul_nat`,
  `Complex.Gammaℝ_div_Gammaℝ_add_two_eq`, `Complex.Gammaℂ_div_Gammaℂ_eq_pochhammerInt`,
  `Complex.Gammaℂ_add_nat`.
* Half-normalized vertical contour integral (standard Lean axioms):
  `Complex.verticalLineIntegralHalf`, `Complex.verticalLineIntegralHalf_def`,
  `Complex.verticalLineIntegralHalf_eq_integral`, linearity lemmas,
  `Complex.verticalLineIntegralHalf_gammaℝ_eq_verticalLineIntegral`, and
  `Complex.verticalLineIntegralHalf_eq_verticalLineIntegral_two_mul`.
* Vertical integrability, Barnes' first lemma, and boundary sharpness (standard Lean axioms):
  `Complex.verticalIntegrable_barnesFirst`, `Complex.verticalIntegrable_barnesFirst_of_lt`,
  `Complex.verticalIntegrable_barnesFirst_gammaℝ`, `Complex.barnes_first_lemma`,
  `Complex.barnes_first_lemma_gammaℝ`, `Complex.barnes_first_lemma_half`,
  `Complex.barnes_first_lemma_half_gammaℝ`,
  `Complex.not_verticalIntegrable_barnesFirst_at_boundary`, and
  `Complex.not_barnes_first_lemma_at_boundary`.
-/

public section

noncomputable section

open Real Filter MeasureTheory Set
open scoped FourierTransform Topology

namespace Complex

/-! ### 1. Integer-indexed Pochhammer symbol and archimedean Gamma factors -/

/-- The integer-indexed Pochhammer symbol `(a)_i := Γ(a + i) / Γ(a)` for `a : ℂ` and `i : ℤ`,
abbreviating `Hypergeometric.complexPochhammer a i`. -/
abbrev pochhammerInt (a : ℂ) (i : ℤ) : ℂ :=
  Hypergeometric.complexPochhammer a i

/-- Definitional unfolding of `Complex.pochhammerInt`. -/
theorem pochhammerInt_def (a : ℂ) (i : ℤ) :
    pochhammerInt a i = Gamma (a + i) / Gamma a :=
  Hypergeometric.complexPochhammer_def a i

@[simp]
theorem pochhammerInt_zero {a : ℂ} (ha : Gamma a ≠ 0) :
    pochhammerInt a 0 = 1 := by
  simpa only [pochhammerInt, Int.cast_zero] using Hypergeometric.complexPochhammer_zero ha

/-- At index `1`, `(a)_1 = a` whenever `Γ(a) ≠ 0`. -/
theorem pochhammerInt_one {a : ℂ} (ha : Gamma a ≠ 0) :
    pochhammerInt a 1 = a := by
  have ha0 : a ≠ 0 := fun h ↦ ha (by rw [h, Gamma_zero])
  rw [pochhammerInt_def, Int.cast_one, Gamma_add_one a ha0, mul_div_cancel_right₀ a ha]

/-- Upward recurrence `(a)_{k + 1} = (a + k) * (a)_k` whenever `a + k ≠ 0`. -/
theorem pochhammerInt_succ {a : ℂ} {k : ℤ} (hk : a + k ≠ 0) :
    pochhammerInt a (k + 1) = (a + k) * pochhammerInt a k := by
  rw [pochhammerInt_def, pochhammerInt_def, Int.cast_add, Int.cast_one, ← add_assoc,
    Gamma_add_one (a + k) hk, mul_div_assoc]

/-- Downward recurrence `(a)_{k - 1} = (a)_k / (a + k - 1)` whenever `a + k - 1 ≠ 0`. -/
theorem pochhammerInt_pred {a : ℂ} {k : ℤ} (hk : a + k - 1 ≠ 0) :
    pochhammerInt a (k - 1) = pochhammerInt a k / (a + k - 1) := by
  have hk' : a + (k - 1 : ℤ) ≠ 0 := by
    push_cast
    simpa only [← add_sub_assoc] using hk
  have hsucc := pochhammerInt_succ (a := a) (k := k - 1) hk'
  rw [sub_add_cancel] at hsucc
  have hpush : a + ((k - 1 : ℤ) : ℂ) = a + k - 1 := by push_cast; ring
  rw [hpush] at hsucc
  rw [hsucc, mul_div_cancel_left₀ _ hk]

/-- Cocycle identity `(a)_{i + j} = (a)_i * (a + i)_j` whenever `Γ(a + i) ≠ 0`. -/
theorem pochhammerInt_add {a : ℂ} {i j : ℤ} (hi : Gamma (a + i) ≠ 0) :
    pochhammerInt a (i + j) = pochhammerInt a i * pochhammerInt (a + i) j := by
  rw [pochhammerInt_def, pochhammerInt_def, pochhammerInt_def, Int.cast_add, ← add_assoc]
  rw [mul_comm (Gamma (a + i) / Gamma a), div_mul_div_cancel₀ hi]

/-- Upward shift by a natural number: `(a)_{k + n} = (a)_k * ∏ j < n, (a + k + j)` whenever
none of the factors `a + k + j` vanish. -/
theorem pochhammerInt_add_nat {a : ℂ} {k : ℤ} (n : ℕ)
    (hk : ∀ j : ℕ, j < n → a + k + j ≠ 0) :
    pochhammerInt a (k + n) = pochhammerInt a k * ∏ j ∈ Finset.range n, (a + k + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hk_lt : ∀ j : ℕ, j < n → a + k + j ≠ 0 := fun j hj ↦ hk j (Nat.lt_succ_of_lt hj)
    have hkn : a + (k + n : ℤ) ≠ 0 := by
      have h := hk n (Nat.lt_succ_self n)
      push_cast
      simpa only [← add_assoc] using h
    have hpush : (k + ((n + 1 : ℕ) : ℤ) : ℤ) = (k + n) + 1 := by omega
    rw [hpush, pochhammerInt_succ hkn, ih hk_lt, Finset.prod_range_succ]
    push_cast
    ring

private theorem ascPochhammer_eval_eq_prod (a : ℂ) (n : ℕ) :
    (ascPochhammer ℂ n).eval a = ∏ j ∈ Finset.range n, (a + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

/-- Evaluation at a natural-number index: `(a)_n = ∏ j < n, (a + j)` when `Γ(a) ≠ 0`, derived
from `Hypergeometric.complexPochhammer_natCast`. -/
theorem pochhammerInt_natCast {a : ℂ} (n : ℕ) (ha : Gamma a ≠ 0) :
    pochhammerInt a n = ∏ j ∈ Finset.range n, (a + j) := by
  have ha' : ∀ m : ℕ, a ≠ -(m : ℂ) := by
    intro m hm
    apply ha
    rw [Gamma_eq_zero_iff]
    exact ⟨m, hm⟩
  have h := Hypergeometric.complexPochhammer_natCast ha' n
  rw [pochhammerInt, Int.cast_natCast, h, ascPochhammer_eval_eq_prod]

/-- Reflection of the integer index away from poles of `Gamma`:
`(a)_{-i} = ((a - i)_i)⁻¹` whenever `Γ(a) ≠ 0` and `Γ(a - i) ≠ 0`. -/
theorem pochhammerInt_neg_eq_inv {a : ℂ} {i : ℤ} (_ha : Gamma a ≠ 0) (_hai : Gamma (a - i) ≠ 0) :
    pochhammerInt a (-i) = (pochhammerInt (a - i) i)⁻¹ := by
  rw [pochhammerInt_def, pochhammerInt_def, Int.cast_neg, ← sub_eq_add_neg, sub_add_cancel,
    inv_div]

/-- Evaluation at a negative integer index: `(a)_{-n} = (∏ j < n, (a - n + j))⁻¹` when
`Γ(a - n) ≠ 0`. -/
theorem pochhammerInt_neg {a : ℂ} {n : ℕ} (han : Gamma (a - n) ≠ 0) :
    pochhammerInt a (-n) = (∏ j ∈ Finset.range n, (a - n + j))⁻¹ := by
  have ha : Gamma a ≠ 0 := by
    intro h0
    rw [Gamma_eq_zero_iff] at h0
    obtain ⟨m, hm⟩ := h0
    apply han
    rw [Gamma_eq_zero_iff]
    refine ⟨m + n, ?_⟩
    push_cast
    rw [hm]
    ring
  have han' : Gamma (a - ((n : ℤ) : ℂ)) ≠ 0 := by simpa using han
  rw [pochhammerInt_neg_eq_inv ha han']
  have h := pochhammerInt_natCast (a := a - n) n han
  push_cast at h ⊢
  rw [h]

/-- Shift relation for Deligne's real Gamma factor:
`Gammaℝ (s + 2) = (2 * π)⁻¹ * s * Gammaℝ s` for `s ≠ 0`. -/
theorem Gammaℝ_add_two_eq {s : ℂ} (hs : s ≠ 0) :
    Gammaℝ (s + 2) = (2 * (π : ℂ))⁻¹ * s * Gammaℝ s := by
  rw [Gammaℝ_add_two hs]
  ring

/-- Shift relation for Deligne's complex Gamma factor:
`Gammaℂ (s + 1) = (2 * π)⁻¹ * s * Gammaℂ s` for `s ≠ 0`. -/
theorem Gammaℂ_add_one_eq {s : ℂ} (hs : s ≠ 0) :
    Gammaℂ (s + 1) = (2 * (π : ℂ))⁻¹ * s * Gammaℂ s := by
  rw [Gammaℂ_add_one hs]
  ring

/-- Duplication formula for `Gammaℝ` expressed directly in terms of `Complex.Gamma`. -/
theorem Gammaℝ_mul_Gammaℝ_add_one_eq (s : ℂ) :
    Gammaℝ s * Gammaℝ (s + 1) = 2 * (2 * (π : ℂ)) ^ (-s) * Gamma s := by
  rw [Gammaℝ_mul_Gammaℝ_add_one, Gammaℂ_def]

/-- Exact quotient formula relating `Gammaℝ (s + 2 * k) / Gammaℝ s` to `pochhammerInt (s / 2) k`
for every `s : ℂ` and `k : ℤ`. Note that at poles `Gammaℝ s = 0` (i.e., `s ∈ -2ℕ`), this identity
relies on Lean's totalized division convention `x / 0 = 0`, under which both sides evaluate to `0`;
see `Complex.Gammaℝ_div_Gammaℝ_eq_pochhammerInt_of_ne_zero` for the pole-free statement. -/
theorem Gammaℝ_div_Gammaℝ_eq_pochhammerInt (s : ℂ) (k : ℤ) :
    Gammaℝ (s + 2 * k) / Gammaℝ s = (π : ℂ) ^ (-k : ℂ) * pochhammerInt (s / 2) k := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [Gammaℝ_def, Gammaℝ_def, pochhammerInt_def]
  have harg : (s + 2 * (k : ℂ)) / 2 = s / 2 + k := by ring
  have hexp : -(s + 2 * (k : ℂ)) / 2 = -s / 2 + (-k : ℂ) := by ring
  rw [harg, hexp, cpow_add _ _ hpi]
  have hpow : (π : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h ↦ hpi h.1
  calc
    ((π : ℂ) ^ (-s / 2) * (π : ℂ) ^ (-k : ℂ) * Gamma (s / 2 + k)) /
        ((π : ℂ) ^ (-s / 2) * Gamma (s / 2))
      = (π : ℂ) ^ (-k : ℂ) *
          (((π : ℂ) ^ (-s / 2) * Gamma (s / 2 + k)) /
            ((π : ℂ) ^ (-s / 2) * Gamma (s / 2))) := by ring
    _ = (π : ℂ) ^ (-k : ℂ) * (Gamma (s / 2 + k) / Gamma (s / 2)) := by
        rw [mul_div_mul_left _ _ hpow]

/-- Pole-free quotient formula relating `Gammaℝ (s + 2 * k) / Gammaℝ s` to
`pochhammerInt (s / 2) k` whenever `Gammaℝ s ≠ 0` and `Gammaℝ (s + 2 * k) ≠ 0`. -/
theorem Gammaℝ_div_Gammaℝ_eq_pochhammerInt_of_ne_zero {s : ℂ} {k : ℤ}
    (_hs : Gammaℝ s ≠ 0) (_hsk : Gammaℝ (s + 2 * k) ≠ 0) :
    Gammaℝ (s + 2 * k) / Gammaℝ s = (π : ℂ) ^ (-k : ℂ) * pochhammerInt (s / 2) k :=
  Gammaℝ_div_Gammaℝ_eq_pochhammerInt s k

/-- Repeated `2`-shift of `Gammaℝ`:
`Gammaℝ (s + 2 * k) = (2 * π)⁻¹ ^ k * (∏ j < k, (s + 2 * j)) * Gammaℝ s`. -/
theorem Gammaℝ_add_two_mul_nat {s : ℂ} (k : ℕ)
    (hs : ∀ j : ℕ, j < k → s + 2 * j ≠ 0) :
    Gammaℝ (s + 2 * k) =
      ((2 * (π : ℂ))⁻¹ ^ k) * (∏ j ∈ Finset.range k, (s + 2 * j)) * Gammaℝ s := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs_lt : ∀ j : ℕ, j < k → s + 2 * j ≠ 0 := fun j hj ↦ hs j (Nat.lt_succ_of_lt hj)
    have hsk : s + 2 * k ≠ 0 := hs k (Nat.lt_succ_self k)
    have hadd : s + 2 * ((k + 1 : ℕ) : ℂ) = (s + 2 * k) + 2 := by push_cast; ring
    rw [hadd, Gammaℝ_add_two_eq hsk, ih hs_lt, Finset.prod_range_succ, pow_succ]
    ring

/-- Ratio formula `Gammaℝ (s + 2 * k) / Gammaℝ s` over a natural shift `2 * k` when
`Gammaℝ s ≠ 0`. -/
theorem Gammaℝ_div_Gammaℝ_add_two_eq {s : ℂ} (k : ℕ) (hs : Gammaℝ s ≠ 0) :
    Gammaℝ (s + 2 * k) / Gammaℝ s =
      ((2 * (π : ℂ))⁻¹ ^ k) * ∏ j ∈ Finset.range k, (s + 2 * j) := by
  have hne : ∀ j : ℕ, j < k → s + 2 * j ≠ 0 := by
    intro j _ hj
    apply hs
    rw [Gammaℝ_eq_zero_iff]
    refine ⟨j, ?_⟩
    exact eq_neg_of_add_eq_zero_left hj
  rw [Gammaℝ_add_two_mul_nat k hne, mul_div_cancel_right₀ _ hs]

/-- Exact quotient formula relating `Gammaℂ (s + k) / Gammaℂ s` to `pochhammerInt s k` away from
poles of `Gammaℂ` (`Gammaℂ s ≠ 0` and `Gammaℂ (s + k) ≠ 0`). -/
theorem Gammaℂ_div_Gammaℂ_eq_pochhammerInt {s : ℂ} {k : ℤ}
    (_hs : Gammaℂ s ≠ 0) (_hsk : Gammaℂ (s + k) ≠ 0) :
    Gammaℂ (s + k) / Gammaℂ s = (2 * (π : ℂ)) ^ (-k : ℂ) * pochhammerInt s k := by
  have h2pi : (2 * (π : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [Gammaℂ_def, Gammaℂ_def, pochhammerInt_def]
  have hexp : -(s + (k : ℂ)) = -s + (-k : ℂ) := by ring
  rw [hexp, cpow_add _ _ h2pi]
  have hpow : 2 * (2 * (π : ℂ)) ^ (-s) ≠ 0 := by
    refine mul_ne_zero two_ne_zero ?_
    rw [Ne, cpow_eq_zero_iff]
    exact fun h ↦ h2pi h.1
  calc
    (2 * ((2 * (π : ℂ)) ^ (-s) * (2 * (π : ℂ)) ^ (-k : ℂ)) * Gamma (s + k)) /
        (2 * (2 * (π : ℂ)) ^ (-s) * Gamma s)
      = (2 * (π : ℂ)) ^ (-k : ℂ) *
          ((2 * (2 * (π : ℂ)) ^ (-s) * Gamma (s + k)) /
            (2 * (2 * (π : ℂ)) ^ (-s) * Gamma s)) := by ring
    _ = (2 * (π : ℂ)) ^ (-k : ℂ) * (Gamma (s + k) / Gamma s) := by
        rw [mul_div_mul_left _ _ hpow]

/-- Repeated `1`-shift of `Gammaℂ`:
`Gammaℂ (s + k) = (2 * π)⁻¹ ^ k * (∏ j < k, (s + j)) * Gammaℂ s`. -/
theorem Gammaℂ_add_nat {s : ℂ} (k : ℕ) (hs : ∀ j : ℕ, j < k → s + j ≠ 0) :
    Gammaℂ (s + k) =
      ((2 * (π : ℂ))⁻¹ ^ k) * (∏ j ∈ Finset.range k, (s + j)) * Gammaℂ s := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs_lt : ∀ j : ℕ, j < k → s + j ≠ 0 := fun j hj ↦ hs j (Nat.lt_succ_of_lt hj)
    have hsk : s + k ≠ 0 := hs k (Nat.lt_succ_self k)
    have hadd : s + ((k + 1 : ℕ) : ℂ) = (s + k) + 1 := by push_cast; ring
    rw [hadd, Gammaℂ_add_one_eq hsk, ih hs_lt, Finset.prod_range_succ, pow_succ]
    ring

/-! ### 2. Half-normalized vertical contour integral -/

/-- Half-normalized vertical contour integral `(4πi)⁻¹ ∫_{Re(z) = σ} f(z) dz` defined via the
canonical Bromwich contour integral `_root_.verticalLineIntegral` as
`(2 : ℂ)⁻¹ * _root_.verticalLineIntegral σ f`, suited for `Complex.Gammaℝ` Mellin--Barnes
integrals. -/
def verticalLineIntegralHalf (σ : ℝ) (f : ℂ → ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * _root_.verticalLineIntegral σ f

/-- Definitional unfolding of `Complex.verticalLineIntegralHalf`. -/
theorem verticalLineIntegralHalf_def (σ : ℝ) (f : ℂ → ℂ) :
    verticalLineIntegralHalf σ f = (2 : ℂ)⁻¹ * _root_.verticalLineIntegral σ f := by
  rw [verticalLineIntegralHalf]

/-- Real-parameter integral form `(4π)⁻¹ ∫ t : ℝ, f (σ + t * I)` of
`Complex.verticalLineIntegralHalf`. -/
theorem verticalLineIntegralHalf_eq_integral (σ : ℝ) (f : ℂ → ℂ) :
    verticalLineIntegralHalf σ f = (4 * (π : ℂ))⁻¹ * ∫ t : ℝ, f (σ + t * I) := by
  rw [verticalLineIntegralHalf_def, _root_.verticalLineIntegral_def]
  ring

@[simp]
theorem verticalLineIntegralHalf_zero (σ : ℝ) :
    verticalLineIntegralHalf σ (fun _ ↦ 0) = 0 := by
  rw [verticalLineIntegralHalf_def, _root_.verticalLineIntegral_zero, mul_zero]

/-- Scaling by a complex scalar pulls out of `Complex.verticalLineIntegralHalf`. -/
theorem verticalLineIntegralHalf_smul (σ : ℝ) (c : ℂ) (f : ℂ → ℂ) :
    verticalLineIntegralHalf σ (fun s ↦ c • f s) = c • verticalLineIntegralHalf σ f := by
  simp only [verticalLineIntegralHalf_def, smul_eq_mul, _root_.verticalLineIntegral_const_mul]
  ring

/-- Left multiplication by a complex constant pulls out of `Complex.verticalLineIntegralHalf`. -/
theorem verticalLineIntegralHalf_const_mul (σ : ℝ) (c : ℂ) (f : ℂ → ℂ) :
    verticalLineIntegralHalf σ (fun s ↦ c * f s) = c * verticalLineIntegralHalf σ f :=
  verticalLineIntegralHalf_smul σ c f

/-- Negation pulls out of `Complex.verticalLineIntegralHalf`. -/
theorem verticalLineIntegralHalf_neg (σ : ℝ) (f : ℂ → ℂ) :
    verticalLineIntegralHalf σ (fun s ↦ -f s) = -verticalLineIntegralHalf σ f := by
  rw [verticalLineIntegralHalf_def, verticalLineIntegralHalf_def,
    _root_.verticalLineIntegral_neg, mul_neg]

/-- Additivity of `Complex.verticalLineIntegralHalf` for vertically integrable functions. -/
theorem verticalLineIntegralHalf_add {σ : ℝ} {f g : ℂ → ℂ}
    (hf : VerticalIntegrable f σ) (hg : VerticalIntegrable g σ) :
    verticalLineIntegralHalf σ (fun s ↦ f s + g s) =
      verticalLineIntegralHalf σ f + verticalLineIntegralHalf σ g := by
  rw [verticalLineIntegralHalf_def, verticalLineIntegralHalf_def, verticalLineIntegralHalf_def,
    _root_.verticalLineIntegral_add hf hg, mul_add]

/-- Subtraction formula for `Complex.verticalLineIntegralHalf` for vertically integrable
functions. -/
theorem verticalLineIntegralHalf_sub {σ : ℝ} {f g : ℂ → ℂ}
    (hf : VerticalIntegrable f σ) (hg : VerticalIntegrable g σ) :
    verticalLineIntegralHalf σ (fun s ↦ f s - g s) =
      verticalLineIntegralHalf σ f - verticalLineIntegralHalf σ g := by
  rw [verticalLineIntegralHalf_def, verticalLineIntegralHalf_def, verticalLineIntegralHalf_def,
    _root_.verticalLineIntegral_sub hf hg, mul_sub]

/-- Congruence of `Complex.verticalLineIntegralHalf` along the vertical line `Re(s) = σ`. -/
theorem verticalLineIntegralHalf_congr {σ : ℝ} {f g : ℂ → ℂ}
    (h : ∀ t : ℝ, f (σ + t * I) = g (σ + t * I)) :
    verticalLineIntegralHalf σ f = verticalLineIntegralHalf σ g := by
  rw [verticalLineIntegralHalf_def, verticalLineIntegralHalf_def,
    _root_.verticalLineIntegral_congr h]

/-- Change of variables `w = z / 2` relating the half-normalized contour integral
`(4πi)⁻¹ ∫_{Re(z) = σ} f(z / 2) dz` to `_root_.verticalLineIntegral (σ / 2) f`, derived
directly from `_root_.verticalLineIntegral_scale`. -/
theorem verticalLineIntegralHalf_gammaℝ_eq_verticalLineIntegral (σ : ℝ) (f : ℂ → ℂ) :
    verticalLineIntegralHalf σ (fun z ↦ f (z / 2)) = _root_.verticalLineIntegral (σ / 2) f := by
  have hfun : (fun z : ℂ ↦ f (z / 2)) = fun z : ℂ ↦ f (((2⁻¹ : ℝ) : ℂ) * z) := by
    funext z
    congr 1
    push_cast
    ring
  have hscale := _root_.verticalLineIntegral_scale (a := σ) (N := (2 : ℝ)⁻¹) (by positivity) f
  have harg : (2 : ℝ)⁻¹ * σ = σ / 2 := by ring
  rw [verticalLineIntegralHalf_def, hfun, hscale, harg]
  push_cast
  ring

/-- Equivalent forward `z = 2 * w` change of variables
`verticalLineIntegralHalf σ f = _root_.verticalLineIntegral (σ / 2) (fun w ↦ f (2 * w))`, derived
directly from `_root_.verticalLineIntegral_scale`. -/
theorem verticalLineIntegralHalf_eq_verticalLineIntegral_two_mul (σ : ℝ) (f : ℂ → ℂ) :
    verticalLineIntegralHalf σ f = _root_.verticalLineIntegral (σ / 2) (fun w ↦ f (2 * w)) := by
  have hscale := _root_.verticalLineIntegral_scale (a := σ / 2) (N := 2) two_pos f
  have harg : (2 : ℝ) * (σ / 2) = σ := by ring
  have hfun : (fun z : ℂ ↦ f (((2 : ℝ) : ℂ) * z)) = fun w : ℂ ↦ f (2 * w) := by
    funext w
    push_cast
    rfl
  rw [harg, hfun] at hscale
  rw [verticalLineIntegralHalf_def, hscale]
  push_cast
  rfl

/-! ### 3. Integrability, Barnes' First Lemma via Fourier--Mellin Plancherel, and Sharpness -/

private theorem gamma_shift_continuous_vertical (a : ℂ) (σ : ℝ)
    (ha : ∀ n : ℕ, a.re + σ ≠ -n) :
    Continuous (fun t : ℝ ↦ Gamma (a + (σ + t * I))) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hdiff : DifferentiableAt ℂ Gamma (a + (σ + t * I)) := by
    refine differentiableAt_Gamma _ fun m hm ↦ ha m ?_
    have hre := congrArg re hm
    simpa [add_re, ofReal_re, mul_re, I_re, I_im] using hre
  have hc : ContinuousAt (fun u : ℝ ↦ a + (σ + u * I)) t := by fun_prop
  exact ContinuousAt.comp (g := Gamma) (f := fun u : ℝ ↦ a + (σ + u * I)) hdiff.continuousAt hc

private theorem gamma_sub_continuous_vertical (b : ℂ) (σ : ℝ)
    (hb : ∀ n : ℕ, b.re - σ ≠ -n) :
    Continuous (fun t : ℝ ↦ Gamma (b - (σ + t * I))) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hdiff : DifferentiableAt ℂ Gamma (b - (σ + t * I)) := by
    refine differentiableAt_Gamma _ fun m hm ↦ hb m ?_
    have hre := congrArg re hm
    simpa [sub_re, add_re, ofReal_re, mul_re, I_re, I_im] using hre
  have hc : ContinuousAt (fun u : ℝ ↦ b - (σ + u * I)) t := by fun_prop
  exact ContinuousAt.comp (g := Gamma) (f := fun u : ℝ ↦ b - (σ + u * I)) hdiff.continuousAt hc

private theorem exists_norm_gamma_add_le_inv (a : ℂ) (σ : ℝ)
    (ha : ∀ n : ℕ, a.re + σ ≠ -n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖Gamma (a + (σ + t * I))‖ ≤ C * (1 + (a.im + t) ^ 2)⁻¹ := by
  obtain ⟨C, hC⟩ := exists_norm_Gamma_le_mul_inv_one_add_sq_pow ha 1
  have hC0 : 0 ≤ C := by
    have h0 := hC 0
    have h1 : (0 : ℝ) ≤ ‖Gamma ((a.re + σ : ℝ) + (0 : ℝ) * I)‖ := norm_nonneg _
    simpa using h1.trans h0
  refine ⟨C, hC0, fun t ↦ ?_⟩
  have harg : a + (σ + t * I) = ((a.re + σ : ℝ) : ℂ) + ((a.im + t : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [harg]
  simpa using hC (a.im + t)

private theorem exists_norm_gamma_sub_le (b : ℂ) (σ : ℝ)
    (hb : ∀ n : ℕ, b.re - σ ≠ -n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖Gamma (b - (σ + t * I))‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_norm_Gamma_le_mul_inv_one_add_sq_pow hb 1
  have hC0 : 0 ≤ C := by
    have h0 := hC 0
    have h1 : (0 : ℝ) ≤ ‖Gamma ((b.re - σ : ℝ) + (0 : ℝ) * I)‖ := norm_nonneg _
    simpa using h1.trans h0
  refine ⟨C, hC0, fun t ↦ ?_⟩
  have harg : b - (σ + t * I) = ((b.re - σ : ℝ) : ℂ) + ((b.im - t : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [harg]
  have hbd := hC (b.im - t)
  simp only [pow_one] at hbd
  have hinv : (1 + (b.im - t) ^ 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [sq_nonneg (b.im - t)])
  exact hbd.trans (mul_le_of_le_one_right hC0 hinv)

/-- Vertical integrability of the Barnes first-lemma integrand
`s ↦ Γ(a₁ + s) Γ(a₂ + s) Γ(b₁ - s) Γ(b₂ - s)` along `Re(s) = σ` whenever `σ` avoids all
poles of the four Gamma factors. -/
theorem verticalIntegrable_barnesFirst {a₁ a₂ b₁ b₂ : ℂ} {σ : ℝ}
    (ha₁ : ∀ n : ℕ, a₁.re + σ ≠ -n) (ha₂ : ∀ n : ℕ, a₂.re + σ ≠ -n)
    (hb₁ : ∀ n : ℕ, b₁.re - σ ≠ -n) (hb₂ : ∀ n : ℕ, b₂.re - σ ≠ -n) :
    VerticalIntegrable
      (fun s ↦ Gamma (a₁ + s) * Gamma (a₂ + s) * Gamma (b₁ - s) * Gamma (b₂ - s)) σ := by
  obtain ⟨C₁, _, hC₁⟩ := exists_norm_gamma_add_le_inv a₁ σ ha₁
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_norm_gamma_add_le_inv a₂ σ ha₂
  obtain ⟨C₃, _, hC₃⟩ := exists_norm_gamma_sub_le b₁ σ hb₁
  obtain ⟨C₄, _, hC₄⟩ := exists_norm_gamma_sub_le b₂ σ hb₂
  have hcont :
      Continuous (fun t : ℝ ↦
        Gamma (a₁ + (σ + t * I)) * Gamma (a₂ + (σ + t * I)) *
          Gamma (b₁ - (σ + t * I)) * Gamma (b₂ - (σ + t * I))) :=
    (((gamma_shift_continuous_vertical a₁ σ ha₁).mul
      (gamma_shift_continuous_vertical a₂ σ ha₂)).mul
      (gamma_sub_continuous_vertical b₁ σ hb₁)).mul
      (gamma_sub_continuous_vertical b₂ σ hb₂)
  have hint_dom : Integrable (fun t : ℝ ↦ (C₁ * C₂ * C₃ * C₄) * (1 + (a₁.im + t) ^ 2)⁻¹) := by
    have hshift : Integrable (fun t : ℝ ↦ (1 + (a₁.im + t) ^ 2)⁻¹) := by
      simpa [add_comm] using integrable_inv_one_add_sq.comp_add_left a₁.im
    exact hshift.const_mul (C₁ * C₂ * C₃ * C₄)
  refine hint_dom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
  have h2le : ‖Gamma (a₂ + (σ + t * I))‖ ≤ C₂ := by
    have hinv : (1 + (a₂.im + t) ^ 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [sq_nonneg (a₂.im + t)])
    exact (hC₂ t).trans (mul_le_of_le_one_right hC₂0 hinv)
  calc
    ‖Gamma (a₁ + (σ + t * I)) * Gamma (a₂ + (σ + t * I)) *
        Gamma (b₁ - (σ + t * I)) * Gamma (b₂ - (σ + t * I))‖
      = ‖Gamma (a₁ + (σ + t * I))‖ * ‖Gamma (a₂ + (σ + t * I))‖ *
          ‖Gamma (b₁ - (σ + t * I))‖ * ‖Gamma (b₂ - (σ + t * I))‖ := by
          simp only [norm_mul]
    _ ≤ (C₁ * (1 + (a₁.im + t) ^ 2)⁻¹) * C₂ * C₃ * C₄ := by
        gcongr
        · exact hC₁ t
        · exact hC₃ t
        · exact hC₄ t
    _ = C₁ * C₂ * C₃ * C₄ * (1 + (a₁.im + t) ^ 2)⁻¹ := by ring

private noncomputable def barnesKernel (p q : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ p * (1 + (t : ℂ)) ^ (-(p + q))

private noncomputable def barnesPullback (p q : ℂ) (u : ℝ) : ℂ :=
  barnesKernel p q (Real.exp (-u))

private theorem continuous_barnesPullback (p q : ℂ) :
    Continuous (barnesPullback p q) := by
  refine Continuous.mul ?_ ?_
  · rw [continuous_iff_continuousAt]
    intro u
    have hc1 : ContinuousAt (fun x : ℝ ↦ Real.exp (-x)) u :=
      Real.continuous_exp.continuousAt.comp continuous_neg.continuousAt
    have hc2 : ContinuousAt (fun y : ℝ ↦ (y : ℂ) ^ p) (Real.exp (-u)) :=
      continuousAt_ofReal_cpow_const _ _ (Or.inr (Real.exp_pos (-u)).ne')
    exact ContinuousAt.comp (g := fun y : ℝ ↦ (y : ℂ) ^ p) (f := fun x : ℝ ↦ Real.exp (-x))
      hc2 hc1
  · rw [continuous_iff_continuousAt]
    intro u
    have hc1 : ContinuousAt (fun x : ℝ ↦ (1 + (Real.exp (-x) : ℂ))) u := by fun_prop
    have hre : 0 < (1 + (Real.exp (-u) : ℂ)).re := by
      rw [add_re, one_re, ofReal_re]
      linarith [Real.exp_pos (-u)]
    have hc2 : ContinuousAt (fun z : ℂ ↦ z ^ (-(p + q))) (1 + (Real.exp (-u) : ℂ)) :=
      continuousAt_cpow_const (Or.inl hre)
    exact ContinuousAt.comp (g := fun z : ℂ ↦ z ^ (-(p + q)))
      (f := fun x : ℝ ↦ (1 + (Real.exp (-x) : ℂ))) hc2 hc1

private theorem norm_barnesPullback_le (p q : ℂ) (hp : 0 < p.re) (hq : 0 < q.re) (u : ℝ) :
    ‖barnesPullback p q u‖ ≤
      Set.indicator (Set.Iic 0) (fun x : ℝ ↦ Real.exp (q.re * x)) u +
        Set.indicator (Set.Ioi 0) (fun x : ℝ ↦ Real.exp (-p.re * x)) u := by
  have hexp_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
  have h1exp_pos : 0 < 1 + Real.exp (-u) := by linarith
  have hnorm :
      ‖barnesPullback p q u‖ =
        Real.exp (-u) ^ p.re * (1 + Real.exp (-u)) ^ (-(p.re + q.re)) := by
    simp only [barnesPullback, barnesKernel, norm_mul,
      norm_cpow_eq_rpow_re_of_pos hexp_pos,
      show 1 + ((Real.exp (-u) : ℝ) : ℂ) = ((1 + Real.exp (-u) : ℝ) : ℂ) by push_cast; rfl,
      norm_cpow_eq_rpow_re_of_pos h1exp_pos, neg_re, add_re]
  have hpq_nonpos : -(p.re + q.re) ≤ 0 := by linarith
  rw [hnorm]
  rcases le_or_gt u 0 with hu | hu
  · have hmem : u ∈ Set.Iic (0 : ℝ) := hu
    have hnmem : u ∉ Set.Ioi (0 : ℝ) := not_lt_of_ge hu
    rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnmem, add_zero]
    have hle : (1 + Real.exp (-u)) ^ (-(p.re + q.re)) ≤ Real.exp (-u) ^ (-(p.re + q.re)) :=
      Real.rpow_le_rpow_of_nonpos hexp_pos (by linarith) hpq_nonpos
    calc
      Real.exp (-u) ^ p.re * (1 + Real.exp (-u)) ^ (-(p.re + q.re))
        ≤ Real.exp (-u) ^ p.re * Real.exp (-u) ^ (-(p.re + q.re)) := by gcongr
      _ = Real.exp (-u) ^ (p.re + -(p.re + q.re)) := (Real.rpow_add hexp_pos _ _).symm
      _ = Real.exp (-u) ^ (-q.re) := by ring_nf
      _ = Real.exp (q.re * u) := by
          rw [Real.rpow_def_of_pos hexp_pos, Real.log_exp]
          ring_nf
  · have hmem : u ∈ Set.Ioi (0 : ℝ) := hu
    have hnmem : u ∉ Set.Iic (0 : ℝ) := not_le_of_gt hu
    rw [Set.indicator_of_notMem hnmem, Set.indicator_of_mem hmem, zero_add]
    have hle : (1 + Real.exp (-u)) ^ (-(p.re + q.re)) ≤ (1 : ℝ) ^ (-(p.re + q.re)) :=
      Real.rpow_le_rpow_of_nonpos one_pos (by linarith) hpq_nonpos
    rw [Real.one_rpow] at hle
    calc
      Real.exp (-u) ^ p.re * (1 + Real.exp (-u)) ^ (-(p.re + q.re))
        ≤ Real.exp (-u) ^ p.re * 1 := by gcongr
      _ = Real.exp (-p.re * u) := by
          rw [mul_one, Real.rpow_def_of_pos hexp_pos, Real.log_exp]
          ring_nf

private theorem integrable_piecewise_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun u : ℝ ↦
      Set.indicator (Set.Iic 0) (fun x : ℝ ↦ Real.exp (b * x)) u +
        Set.indicator (Set.Ioi 0) (fun x : ℝ ↦ Real.exp (-a * x)) u) :=
  ((integrableOn_exp_mul_Iic hb 0).integrable_indicator measurableSet_Iic).add
    ((integrableOn_exp_mul_Ioi (by linarith : -a < 0) 0).integrable_indicator measurableSet_Ioi)

private theorem integrable_barnesPullback {p q : ℂ} (hp : 0 < p.re) (hq : 0 < q.re) :
    Integrable (barnesPullback p q) :=
  (integrable_piecewise_exp hp hq).mono' (continuous_barnesPullback p q).aestronglyMeasurable
    (.of_forall fun u ↦ norm_barnesPullback_le p q hp hq u)

private theorem memLp_two_barnesPullback {p q : ℂ} (hp : 0 < p.re) (hq : 0 < q.re) :
    MemLp (barnesPullback p q) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (continuous_barnesPullback p q).aestronglyMeasurable]
  refine (integrable_piecewise_exp (by linarith : 0 < 2 * p.re)
    (by linarith : 0 < 2 * q.re)).mono'
    ((continuous_barnesPullback p q).norm.pow 2).aestronglyMeasurable (.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 := norm_barnesPullback_le p q hp hq u
  rcases le_or_gt u 0 with hu | hu
  · rw [Set.indicator_of_mem (hu : u ∈ Set.Iic 0),
      Set.indicator_of_notMem (not_lt_of_ge hu : u ∉ Set.Ioi 0), add_zero] at h1 ⊢
    calc
      ‖barnesPullback p q u‖ ^ 2 ≤ (Real.exp (q.re * u)) ^ 2 := by gcongr
      _ = Real.exp (2 * q.re * u) := by rw [← Real.exp_nat_mul]; ring_nf
  · rw [Set.indicator_of_notMem (not_le_of_gt hu : u ∉ Set.Iic 0),
      Set.indicator_of_mem (hu : u ∈ Set.Ioi 0), zero_add] at h1 ⊢
    calc
      ‖barnesPullback p q u‖ ^ 2 ≤ (Real.exp (-p.re * u)) ^ 2 := by gcongr
      _ = Real.exp (-(2 * p.re) * u) := by rw [← Real.exp_nat_mul]; ring_nf

private theorem fourier_barnesPullback {p q : ℂ} (hp : 0 < p.re) (hq : 0 < q.re) (ξ : ℝ) :
    𝓕 (barnesPullback p q) ξ =
      Gamma (p + ((2 * π * ξ : ℝ) : ℂ) * I) *
        Gamma (q - ((2 * π * ξ : ℝ) : ℂ) * I) / Gamma (p + q) := by
  let s : ℂ := ((2 * π * ξ : ℝ) : ℂ) * I
  have hs_re : s.re = 0 := by simp [s]
  have hs_im : s.im / (2 * π) = ξ := by
    simp only [s, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, add_zero, mul_one]
    have h2pi : (2 * π : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    field_simp [h2pi]
  have hmel := mellin_eq_fourier (barnesKernel p q) (s := s)
  rw [hs_re, hs_im] at hmel
  have hfun :
      (fun u : ℝ ↦ Real.exp (-(0 : ℝ) * u) • barnesKernel p q (Real.exp (-u))) =
        barnesPullback p q := by
    funext u
    simp [barnesPullback]
  rw [hfun] at hmel
  rw [← hmel]
  have hm_eq :
      mellin (barnesKernel p q) s =
        mellin (fun t : ℝ ↦ (1 + (t : ℂ)) ^ (-(p + q))) (p + s) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt ht)
    rw [barnesKernel, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← cpow_add _ _ ht0]
    congr 2
    ring
  have hhas := Complex.hasMellin_one_add_cpow_neg (s := p + s) (a := p + q)
    (by simp [hs_re, hp]) (by simp [hs_re, hq])
  rw [hm_eq, hhas.2, show (p + q) - (p + s) = q - s by ring]

private theorem integral_barnesPullback {p q : ℂ} (hp : 0 < p.re) (hq : 0 < q.re) :
    ∫ u : ℝ, barnesPullback p q u = Gamma p * Gamma q / Gamma (p + q) := by
  have hneg : ∫ u : ℝ, barnesPullback p q u = ∫ x : ℝ, barnesKernel p q (Real.exp x) := by
    rw [← integral_neg_eq_self (fun x : ℝ ↦ barnesKernel p q (Real.exp x)) volume]
    rfl
  have hexp :
      (∫ x : ℝ, barnesKernel p q (Real.exp x)) =
        ∫ x : ℝ, Real.exp x •
          ((Real.exp x : ℂ) ^ (p - 1) * (1 + (Real.exp x : ℂ)) ^ (-(p + q))) := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have hex : (Real.exp x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_pos x).ne'
    dsimp only [barnesKernel]
    rw [real_smul]
    calc
      (Real.exp x : ℂ) ^ p * (1 + (Real.exp x : ℂ)) ^ (-(p + q))
        = ((Real.exp x : ℂ) ^ (1 : ℂ) * (Real.exp x : ℂ) ^ (p - 1)) *
            (1 + (Real.exp x : ℂ)) ^ (-(p + q)) := by
            rw [← cpow_add _ _ hex, add_sub_cancel]
      _ = (Real.exp x : ℂ) *
            ((Real.exp x : ℂ) ^ (p - 1) * (1 + (Real.exp x : ℂ)) ^ (-(p + q))) := by
            rw [cpow_one]
            ring
  have hcomp :=
    MeasureTheory.integral_comp_exp (fun t : ℝ ↦ (t : ℂ) ^ (p - 1) * (1 + (t : ℂ)) ^ (-(p + q)))
  have hhas := Complex.hasMellin_one_add_cpow_neg (s := p) (a := p + q) hp (by simp [hq])
  rw [hneg, hexp, hcomp]
  simpa [mellin, smul_eq_mul, add_sub_cancel_left] using hhas.2

private theorem conj_barnesPullback (p q : ℂ) (u : ℝ) :
    starRingEnd ℂ (barnesPullback (starRingEnd ℂ p) (starRingEnd ℂ q) u) =
      barnesPullback p q u := by
  have ht0 : 0 < Real.exp (-u) := Real.exp_pos (-u)
  have h1t0 : 0 < 1 + Real.exp (-u) := by linarith
  have harg1 : ((Real.exp (-u) : ℝ) : ℂ).arg ≠ π := by
    rw [arg_ofReal_of_nonneg ht0.le]
    exact Real.pi_ne_zero.symm
  have h1eq : (1 + ((Real.exp (-u) : ℝ) : ℂ)) = ((1 + Real.exp (-u) : ℝ) : ℂ) := by
    push_cast; rfl
  have harg2 : (1 + ((Real.exp (-u) : ℝ) : ℂ)).arg ≠ π := by
    rw [h1eq, arg_ofReal_of_nonneg h1t0.le]
    exact Real.pi_ne_zero.symm
  have hexp : -((starRingEnd ℂ) p + (starRingEnd ℂ) q) = starRingEnd ℂ (-(p + q)) := by
    simp [map_add, map_neg]
  have hconj_t : starRingEnd ℂ ((Real.exp (-u) : ℝ) : ℂ) = ((Real.exp (-u) : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  simp only [barnesPullback, barnesKernel, map_mul]
  rw [hexp, ← Complex.conj_cpow _ p harg1, ← Complex.conj_cpow _ (-(p + q)) harg2,
    map_add, map_one, hconj_t]

private theorem barnes_first_lemma_zero {a b c d : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hd : 0 < d.re) :
    _root_.verticalLineIntegral 0
      (fun s ↦ Gamma (a + s) * Gamma (b + s) * Gamma (c - s) * Gamma (d - s)) =
      Gamma (a + c) * Gamma (a + d) * Gamma (b + c) * Gamma (b + d) /
        Gamma (a + b + c + d) := by
  let Φ₁ : ℝ → ℂ := barnesPullback a c
  let Φ₂ : ℝ → ℂ := barnesPullback (starRingEnd ℂ d) (starRingEnd ℂ b)
  have hΦ₁_int : Integrable Φ₁ := integrable_barnesPullback ha hc
  have hΦ₁_lp : MemLp Φ₁ 2 volume := memLp_two_barnesPullback ha hc
  have hd' : 0 < (starRingEnd ℂ d).re := by simpa using hd
  have hb' : 0 < (starRingEnd ℂ b).re := by simpa using hb
  have hΦ₂_int : Integrable Φ₂ := integrable_barnesPullback hd' hb'
  have hΦ₂_lp : MemLp Φ₂ 2 volume := memLp_two_barnesPullback hd' hb'
  have htime_eq : ∀ u : ℝ, inner ℂ (Φ₂ u) (Φ₁ u) = barnesPullback (a + d) (b + c) u := by
    intro u
    rw [RCLike.inner_apply, conj_barnesPullback d b u]
    have ht0 : ((Real.exp (-u) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_pos (-u)).ne'
    have h1t0 : (1 + ((Real.exp (-u) : ℝ) : ℂ)) ≠ 0 := by
      rw [show (1 + ((Real.exp (-u) : ℝ) : ℂ)) = ((1 + Real.exp (-u) : ℝ) : ℂ) by push_cast; rfl]
      exact ofReal_ne_zero.mpr (by positivity)
    simp only [barnesPullback, barnesKernel]
    calc
      ((Real.exp (-u) : ℂ) ^ a * (1 + (Real.exp (-u) : ℂ)) ^ (-(a + c))) *
          ((Real.exp (-u) : ℂ) ^ d * (1 + (Real.exp (-u) : ℂ)) ^ (-(d + b)))
        = ((Real.exp (-u) : ℂ) ^ a * (Real.exp (-u) : ℂ) ^ d) *
            ((1 + (Real.exp (-u) : ℂ)) ^ (-(a + c)) *
              (1 + (Real.exp (-u) : ℂ)) ^ (-(d + b))) := by ring
      _ = (Real.exp (-u) : ℂ) ^ (a + d) *
            (1 + (Real.exp (-u) : ℂ)) ^ (-((a + d) + (b + c))) := by
          rw [← cpow_add _ _ ht0, ← cpow_add _ _ h1t0]
          congr 2
          ring
  have htime_int :
      ∫ u : ℝ, inner ℂ (Φ₂ u) (Φ₁ u) =
        Gamma (a + d) * Gamma (b + c) / Gamma (a + b + c + d) := by
    have hcongr : (∫ u : ℝ, inner ℂ (Φ₂ u) (Φ₁ u)) = ∫ u : ℝ, barnesPullback (a + d) (b + c) u :=
      integral_congr_ae (.of_forall htime_eq)
    rw [hcongr, integral_barnesPullback (by simp; linarith) (by simp; linarith),
      show (a + d) + (b + c) = a + b + c + d by ring]
  have hfourier_eq : ∀ ξ : ℝ,
      inner ℂ (𝓕 Φ₂ ξ) (𝓕 Φ₁ ξ) =
        Gamma (a + ((2 * π * ξ : ℝ) : ℂ) * I) * Gamma (b + ((2 * π * ξ : ℝ) : ℂ) * I) *
          Gamma (c - ((2 * π * ξ : ℝ) : ℂ) * I) * Gamma (d - ((2 * π * ξ : ℝ) : ℂ) * I) /
          (Gamma (a + c) * Gamma (b + d)) := by
    intro ξ
    rw [RCLike.inner_apply, fourier_barnesPullback ha hc ξ, fourier_barnesPullback hd' hb' ξ,
      map_div₀, map_mul, ← Complex.Gamma_conj, ← Complex.Gamma_conj, ← Complex.Gamma_conj]
    have hconj_r : starRingEnd ℂ ((2 * π * ξ : ℝ) : ℂ) = ((2 * π * ξ : ℝ) : ℂ) :=
      Complex.conj_ofReal _
    have harg1 :
        starRingEnd ℂ (starRingEnd ℂ d + ((2 * π * ξ : ℝ) : ℂ) * I) =
          d - ((2 * π * ξ : ℝ) : ℂ) * I := by
      rw [map_add, map_mul, starRingEnd_self_apply, hconj_r, Complex.conj_I, mul_neg,
        sub_eq_add_neg]
    have harg2 :
        starRingEnd ℂ (starRingEnd ℂ b - ((2 * π * ξ : ℝ) : ℂ) * I) =
          b + ((2 * π * ξ : ℝ) : ℂ) * I := by
      rw [map_sub, map_mul, starRingEnd_self_apply, hconj_r, Complex.conj_I, mul_neg,
        sub_neg_eq_add]
    have harg3 : starRingEnd ℂ (starRingEnd ℂ d + starRingEnd ℂ b) = b + d := by
      simp [add_comm]
    rw [harg1, harg2, harg3]
    ring
  have hplanch := Lp.inner_fourier_eq (hΦ₂_lp.toLp Φ₂) (hΦ₁_lp.toLp Φ₁)
  have hlhs_eq :
      inner ℂ (𝓕 (hΦ₂_lp.toLp Φ₂)) (𝓕 (hΦ₁_lp.toLp Φ₁)) =
        ∫ ξ : ℝ, inner ℂ (𝓕 Φ₂ ξ) (𝓕 Φ₁ ξ) := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hΦ₂_int.coeFn_fourier_toLp hΦ₂_lp,
      hΦ₁_int.coeFn_fourier_toLp hΦ₁_lp] with ξ h2 h1
    rw [h2, h1]
  have hrhs_eq :
      inner ℂ (hΦ₂_lp.toLp Φ₂) (hΦ₁_lp.toLp Φ₁) = ∫ u : ℝ, inner ℂ (Φ₂ u) (Φ₁ u) := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hΦ₂_lp.coeFn_toLp, hΦ₁_lp.coeFn_toLp] with u h2 h1
    rw [h2, h1]
  rw [hlhs_eq, hrhs_eq, htime_int] at hplanch
  have hcongr_f :
      (∫ ξ : ℝ, inner ℂ (𝓕 Φ₂ ξ) (𝓕 Φ₁ ξ)) =
        (Gamma (a + c) * Gamma (b + d))⁻¹ *
          ∫ ξ : ℝ,
            Gamma (a + ((2 * π * ξ : ℝ) : ℂ) * I) * Gamma (b + ((2 * π * ξ : ℝ) : ℂ) * I) *
              Gamma (c - ((2 * π * ξ : ℝ) : ℂ) * I) * Gamma (d - ((2 * π * ξ : ℝ) : ℂ) * I) := by
    rw [integral_congr_ae (.of_forall hfourier_eq), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    ring
  have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
  have hcomp :
      (∫ ξ : ℝ,
        Gamma (a + ((2 * π * ξ : ℝ) : ℂ) * I) * Gamma (b + ((2 * π * ξ : ℝ) : ℂ) * I) *
          Gamma (c - ((2 * π * ξ : ℝ) : ℂ) * I) * Gamma (d - ((2 * π * ξ : ℝ) : ℂ) * I)) =
        (2 * (π : ℂ))⁻¹ *
          ∫ x : ℝ,
            Gamma (a + ((0 : ℝ) + (x : ℂ) * I)) * Gamma (b + ((0 : ℝ) + (x : ℂ) * I)) *
              Gamma (c - ((0 : ℝ) + (x : ℂ) * I)) * Gamma (d - ((0 : ℝ) + (x : ℂ) * I)) := by
    have h := MeasureTheory.Measure.integral_comp_mul_left
      (fun x : ℝ ↦
        Gamma (a + (x : ℂ) * I) * Gamma (b + (x : ℂ) * I) *
          Gamma (c - (x : ℂ) * I) * Gamma (d - (x : ℂ) * I)) (2 * π)
    rw [abs_of_pos (inv_pos.mpr h2pi_pos), real_smul] at h
    simpa [ofReal_zero, zero_add, ofReal_inv, ofReal_mul, ofReal_ofNat] using h
  have hΓac : Gamma (a + c) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hΓbd : Gamma (b + d) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hΓtot : Gamma (a + b + c + d) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  rw [hcongr_f, hcomp] at hplanch
  have hmul := congrArg ((Gamma (a + c) * Gamma (b + d)) * ·) hplanch
  rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hΓac hΓbd), one_mul] at hmul
  rw [_root_.verticalLineIntegral_def, one_div, hmul]
  field_simp [hΓtot]

/-- Vertical integrability of the Barnes first-lemma integrand under the open-strip condition
`-Re(a₁), -Re(a₂) < σ < Re(b₁), Re(b₂)`. -/
theorem verticalIntegrable_barnesFirst_of_lt {a₁ a₂ b₁ b₂ : ℂ} {σ : ℝ}
    (ha₁ : -a₁.re < σ) (ha₂ : -a₂.re < σ) (hb₁ : σ < b₁.re) (hb₂ : σ < b₂.re) :
    VerticalIntegrable
      (fun s ↦ Gamma (a₁ + s) * Gamma (a₂ + s) * Gamma (b₁ - s) * Gamma (b₂ - s)) σ := by
  refine verticalIntegrable_barnesFirst ?_ ?_ ?_ ?_ <;> intro n h <;>
    linarith [show (0 : ℝ) ≤ n from n.cast_nonneg]

private theorem barnes_gammaℝ_integrand_eq (a₁ a₂ b₁ b₂ z : ℂ) :
    Gammaℝ (z + a₁) * Gammaℝ (z + a₂) * Gammaℝ (-z + b₁) * Gammaℝ (-z + b₂) =
      (π : ℂ) ^ (-(a₁ + a₂ + b₁ + b₂) / 2) *
        (Gamma (a₁ / 2 + z / 2) * Gamma (a₂ / 2 + z / 2) *
          Gamma (b₁ / 2 - z / 2) * Gamma (b₂ / 2 - z / 2)) := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [Gammaℝ_def]
  have ha1 : (z + a₁) / 2 = a₁ / 2 + z / 2 := by ring
  have ha2 : (z + a₂) / 2 = a₂ / 2 + z / 2 := by ring
  have hb1 : (-z + b₁) / 2 = b₁ / 2 - z / 2 := by ring
  have hb2 : (-z + b₂) / 2 = b₂ / 2 - z / 2 := by ring
  have hpow :
      (π : ℂ) ^ (-(z + a₁) / 2) * (π : ℂ) ^ (-(z + a₂) / 2) *
          (π : ℂ) ^ (-(-z + b₁) / 2) * (π : ℂ) ^ (-(-z + b₂) / 2) =
        (π : ℂ) ^ (-(a₁ + a₂ + b₁ + b₂) / 2) := by
    rw [← cpow_add _ _ hpi, ← cpow_add _ _ hpi, ← cpow_add _ _ hpi]
    congr 1
    ring
  rw [ha1, ha2, hb1, hb2]
  calc
    (π : ℂ) ^ (-(z + a₁) / 2) * Gamma (a₁ / 2 + z / 2) *
        ((π : ℂ) ^ (-(z + a₂) / 2) * Gamma (a₂ / 2 + z / 2)) *
        ((π : ℂ) ^ (-(-z + b₁) / 2) * Gamma (b₁ / 2 - z / 2)) *
        ((π : ℂ) ^ (-(-z + b₂) / 2) * Gamma (b₂ / 2 - z / 2))
      = ((π : ℂ) ^ (-(z + a₁) / 2) * (π : ℂ) ^ (-(z + a₂) / 2) *
            (π : ℂ) ^ (-(-z + b₁) / 2) * (π : ℂ) ^ (-(-z + b₂) / 2)) *
          (Gamma (a₁ / 2 + z / 2) * Gamma (a₂ / 2 + z / 2) *
            Gamma (b₁ / 2 - z / 2) * Gamma (b₂ / 2 - z / 2)) := by ring
    _ = _ := by rw [hpow]

/-- Vertical integrability of the `Gammaℝ` Barnes first-lemma integrand under the open-strip
condition `-Re(a₁), -Re(a₂) < σ < Re(b₁), Re(b₂)`. -/
theorem verticalIntegrable_barnesFirst_gammaℝ {a₁ a₂ b₁ b₂ : ℂ} {σ : ℝ}
    (ha₁ : -a₁.re < σ) (ha₂ : -a₂.re < σ) (hb₁ : σ < b₁.re) (hb₂ : σ < b₂.re) :
    VerticalIntegrable
      (fun z ↦ Gammaℝ (z + a₁) * Gammaℝ (z + a₂) * Gammaℝ (-z + b₁) * Gammaℝ (-z + b₂)) σ := by
  have hint := verticalIntegrable_barnesFirst_of_lt
    (a₁ := a₁ / 2) (a₂ := a₂ / 2) (b₁ := b₁ / 2) (b₂ := b₂ / 2) (σ := σ / 2)
    (by simp [Complex.div_ofNat_re]; linarith)
    (by simp [Complex.div_ofNat_re]; linarith)
    (by simp [Complex.div_ofNat_re]; linarith)
    (by simp [Complex.div_ofNat_re]; linarith)
  have hscale : VerticalIntegrable
      (fun z ↦ Gamma (a₁ / 2 + z / 2) * Gamma (a₂ / 2 + z / 2) *
        Gamma (b₁ / 2 - z / 2) * Gamma (b₂ / 2 - z / 2)) σ := by
    have hiff := _root_.verticalIntegrable_scale (a := σ) (N := (2 : ℝ)⁻¹) (by positivity)
      (fun w ↦ Gamma (a₁ / 2 + w) * Gamma (a₂ / 2 + w) *
        Gamma (b₁ / 2 - w) * Gamma (b₂ / 2 - w))
    have hfun :
        (fun z : ℂ ↦ Gamma (a₁ / 2 + ((2⁻¹ : ℝ) : ℂ) * z) * Gamma (a₂ / 2 + ((2⁻¹ : ℝ) : ℂ) * z) *
          Gamma (b₁ / 2 - ((2⁻¹ : ℝ) : ℂ) * z) * Gamma (b₂ / 2 - ((2⁻¹ : ℝ) : ℂ) * z)) =
        fun z : ℂ ↦ Gamma (a₁ / 2 + z / 2) * Gamma (a₂ / 2 + z / 2) *
          Gamma (b₁ / 2 - z / 2) * Gamma (b₂ / 2 - z / 2) := by
      funext z
      push_cast
      ring_nf
    have harg : (2 : ℝ)⁻¹ * σ = σ / 2 := by ring
    rw [hfun, harg] at hiff
    exact hiff.mpr hint
  exact (hscale.const_mul ((π : ℂ) ^ (-(a₁ + a₂ + b₁ + b₂) / 2))).congr
    (.of_forall fun t ↦ (barnes_gammaℝ_integrand_eq a₁ a₂ b₁ b₂ (σ + t * I)).symm)

/-- **Barnes' first lemma**: for `a₁, a₂, b₁, b₂ : ℂ` and `σ : ℝ` satisfying
`-Re(a₁), -Re(a₂) < σ < Re(b₁), Re(b₂)`,
`_root_.verticalLineIntegral σ (fun s ↦ Γ(a₁ + s) Γ(a₂ + s) Γ(b₁ - s) Γ(b₂ - s)) =
  Γ(a₁ + b₁) Γ(a₁ + b₂) Γ(a₂ + b₁) Γ(a₂ + b₂) / Γ(a₁ + a₂ + b₁ + b₂)`,
proved unconditionally under standard Lean axioms via Fourier--Mellin Plancherel duality. -/
theorem barnes_first_lemma {a₁ a₂ b₁ b₂ : ℂ} {σ : ℝ}
    (ha₁ : -a₁.re < σ) (ha₂ : -a₂.re < σ) (hb₁ : σ < b₁.re) (hb₂ : σ < b₂.re) :
    _root_.verticalLineIntegral σ
      (fun s ↦ Gamma (a₁ + s) * Gamma (a₂ + s) * Gamma (b₁ - s) * Gamma (b₂ - s)) =
      Gamma (a₁ + b₁) * Gamma (a₁ + b₂) * Gamma (a₂ + b₁) * Gamma (a₂ + b₂) /
        Gamma (a₁ + a₂ + b₁ + b₂) := by
  have hzero := barnes_first_lemma_zero
    (a := a₁ + σ) (b := a₂ + σ) (c := b₁ - σ) (d := b₂ - σ)
    (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
  have heq :
      _root_.verticalLineIntegral σ
        (fun s ↦ Gamma (a₁ + s) * Gamma (a₂ + s) * Gamma (b₁ - s) * Gamma (b₂ - s)) =
      _root_.verticalLineIntegral 0
        (fun s ↦ Gamma ((a₁ + σ) + s) * Gamma ((a₂ + σ) + s) *
          Gamma ((b₁ - σ) - s) * Gamma ((b₂ - σ) - s)) := by
    rw [_root_.verticalLineIntegral_def, _root_.verticalLineIntegral_def]
    congr 1
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [ofReal_zero, zero_add, add_assoc, sub_add_eq_sub_sub]
  rw [heq, hzero]
  have hs1 : (a₁ + σ) + (b₁ - σ) = a₁ + b₁ := by ring
  have hs2 : (a₁ + σ) + (b₂ - σ) = a₁ + b₂ := by ring
  have hs3 : (a₂ + σ) + (b₁ - σ) = a₂ + b₁ := by ring
  have hs4 : (a₂ + σ) + (b₂ - σ) = a₂ + b₂ := by ring
  have hsum : (a₁ + σ) + (a₂ + σ) + (b₁ - σ) + (b₂ - σ) = a₁ + a₂ + b₁ + b₂ := by ring
  rw [hs1, hs2, hs3, hs4, hsum]

/-- **`Gammaℝ` version of Barnes' first lemma**: for `a₁, a₂, b₁, b₂ : ℂ` and `σ : ℝ` satisfying
`-Re(a₁), -Re(a₂) < σ < Re(b₁), Re(b₂)`,
`verticalLineIntegralHalf σ (fun z ↦ Γ_ℝ(z + a₁) Γ_ℝ(z + a₂) Γ_ℝ(-z + b₁) Γ_ℝ(-z + b₂)) =
  Γ_ℝ(a₁ + b₁) Γ_ℝ(a₁ + b₂) Γ_ℝ(a₂ + b₁) Γ_ℝ(a₂ + b₂) / Γ_ℝ(a₁ + a₂ + b₁ + b₂)`,
proved unconditionally under standard Lean axioms from `Complex.barnes_first_lemma` and
`Complex.verticalLineIntegralHalf_gammaℝ_eq_verticalLineIntegral`. -/
theorem barnes_first_lemma_gammaℝ {a₁ a₂ b₁ b₂ : ℂ} {σ : ℝ}
    (ha₁ : -a₁.re < σ) (ha₂ : -a₂.re < σ) (hb₁ : σ < b₁.re) (hb₂ : σ < b₂.re) :
    verticalLineIntegralHalf σ
      (fun z ↦ Gammaℝ (z + a₁) * Gammaℝ (z + a₂) * Gammaℝ (-z + b₁) * Gammaℝ (-z + b₂)) =
      Gammaℝ (a₁ + b₁) * Gammaℝ (a₁ + b₂) * Gammaℝ (a₂ + b₁) * Gammaℝ (a₂ + b₂) /
        Gammaℝ (a₁ + a₂ + b₁ + b₂) := by
  have hcongr :
      verticalLineIntegralHalf σ
        (fun z ↦ Gammaℝ (z + a₁) * Gammaℝ (z + a₂) * Gammaℝ (-z + b₁) * Gammaℝ (-z + b₂)) =
      verticalLineIntegralHalf σ
        (fun z ↦ (π : ℂ) ^ (-(a₁ + a₂ + b₁ + b₂) / 2) *
          (Gamma (a₁ / 2 + z / 2) * Gamma (a₂ / 2 + z / 2) *
            Gamma (b₁ / 2 - z / 2) * Gamma (b₂ / 2 - z / 2))) :=
    verticalLineIntegralHalf_congr fun t ↦ barnes_gammaℝ_integrand_eq a₁ a₂ b₁ b₂ (σ + t * I)
  have hbarnes := barnes_first_lemma
    (a₁ := a₁ / 2) (a₂ := a₂ / 2) (b₁ := b₁ / 2) (b₂ := b₂ / 2) (σ := σ / 2)
    (by simp [Complex.div_ofNat_re]; linarith)
    (by simp [Complex.div_ofNat_re]; linarith)
    (by simp [Complex.div_ofNat_re]; linarith)
    (by simp [Complex.div_ofNat_re]; linarith)
  rw [hcongr, verticalLineIntegralHalf_const_mul,
    verticalLineIntegralHalf_gammaℝ_eq_verticalLineIntegral σ
      (fun w ↦ Gamma (a₁ / 2 + w) * Gamma (a₂ / 2 + w) * Gamma (b₁ / 2 - w) * Gamma (b₂ / 2 - w)),
    hbarnes]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [Gammaℝ_def]
  have h1 : (a₁ + b₁) / 2 = a₁ / 2 + b₁ / 2 := by ring
  have h2 : (a₁ + b₂) / 2 = a₁ / 2 + b₂ / 2 := by ring
  have h3 : (a₂ + b₁) / 2 = a₂ / 2 + b₁ / 2 := by ring
  have h4 : (a₂ + b₂) / 2 = a₂ / 2 + b₂ / 2 := by ring
  have h5 : (a₁ + a₂ + b₁ + b₂) / 2 = a₁ / 2 + a₂ / 2 + b₁ / 2 + b₂ / 2 := by ring
  rw [h1, h2, h3, h4, h5]
  have hnum_pow :
      (π : ℂ) ^ (-(a₁ + b₁) / 2) * (π : ℂ) ^ (-(a₁ + b₂) / 2) *
          (π : ℂ) ^ (-(a₂ + b₁) / 2) * (π : ℂ) ^ (-(a₂ + b₂) / 2) =
        (π : ℂ) ^ (-(a₁ + a₂ + b₁ + b₂)) := by
    rw [← cpow_add _ _ hpi, ← cpow_add _ _ hpi, ← cpow_add _ _ hpi]
    congr 1
    ring
  have hpow_quot :
      (π : ℂ) ^ (-(a₁ + a₂ + b₁ + b₂)) / (π : ℂ) ^ (-(a₁ + a₂ + b₁ + b₂) / 2) =
        (π : ℂ) ^ (-(a₁ + a₂ + b₁ + b₂) / 2) := by
    rw [div_eq_mul_inv, ← cpow_neg, ← cpow_add _ _ hpi]
    congr 1
    ring
  have hrhs_pi :
      ((π : ℂ) ^ (-(a₁ + b₁) / 2) * Gamma (a₁ / 2 + b₁ / 2) *
          ((π : ℂ) ^ (-(a₁ + b₂) / 2) * Gamma (a₁ / 2 + b₂ / 2)) *
          ((π : ℂ) ^ (-(a₂ + b₁) / 2) * Gamma (a₂ / 2 + b₁ / 2)) *
          ((π : ℂ) ^ (-(a₂ + b₂) / 2) * Gamma (a₂ / 2 + b₂ / 2))) /
          ((π : ℂ) ^ (-(a₁ + a₂ + b₁ + b₂) / 2) *
            Gamma (a₁ / 2 + a₂ / 2 + b₁ / 2 + b₂ / 2)) =
        (π : ℂ) ^ (-(a₁ + a₂ + b₁ + b₂) / 2) *
          (Gamma (a₁ / 2 + b₁ / 2) * Gamma (a₁ / 2 + b₂ / 2) *
            Gamma (a₂ / 2 + b₁ / 2) * Gamma (a₂ / 2 + b₂ / 2) /
            Gamma (a₁ / 2 + a₂ / 2 + b₁ / 2 + b₂ / 2)) := by
    calc
      ((π : ℂ) ^ (-(a₁ + b₁) / 2) * Gamma (a₁ / 2 + b₁ / 2) *
          ((π : ℂ) ^ (-(a₁ + b₂) / 2) * Gamma (a₁ / 2 + b₂ / 2)) *
          ((π : ℂ) ^ (-(a₂ + b₁) / 2) * Gamma (a₂ / 2 + b₁ / 2)) *
          ((π : ℂ) ^ (-(a₂ + b₂) / 2) * Gamma (a₂ / 2 + b₂ / 2))) /
          ((π : ℂ) ^ (-(a₁ + a₂ + b₁ + b₂) / 2) *
            Gamma (a₁ / 2 + a₂ / 2 + b₁ / 2 + b₂ / 2))
        = ((π : ℂ) ^ (-(a₁ + a₂ + b₁ + b₂)) / (π : ℂ) ^ (-(a₁ + a₂ + b₁ + b₂) / 2)) *
            (Gamma (a₁ / 2 + b₁ / 2) * Gamma (a₁ / 2 + b₂ / 2) *
              Gamma (a₂ / 2 + b₁ / 2) * Gamma (a₂ / 2 + b₂ / 2) /
              Gamma (a₁ / 2 + a₂ / 2 + b₁ / 2 + b₂ / 2)) := by
          rw [← hnum_pow]
          ring
      _ = _ := by rw [hpow_quot]
  exact hrhs_pi.symm

/-- Base-case specialization of Barnes' first lemma at `a₁ = a₂ = b₁ = b₂ = 1 / 2` and `σ = 0`,
derived directly from `Complex.barnes_first_lemma`. -/
theorem barnes_first_lemma_half :
    _root_.verticalLineIntegral 0
      (fun s ↦ Gamma (1 / 2 + s) * Gamma (1 / 2 + s) *
        Gamma (1 / 2 - s) * Gamma (1 / 2 - s)) = 1 := by
  have h := barnes_first_lemma (a₁ := 1 / 2) (a₂ := 1 / 2) (b₁ := 1 / 2) (b₂ := 1 / 2)
    (σ := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hG2 : Gamma 2 = 1 := by simp
  rw [h]
  norm_num [Gamma_one, hG2]

/-- Half-normalized `Gammaℝ` counterpart of `Complex.barnes_first_lemma_half` at
`a₁ = a₂ = b₁ = b₂ = 1` and `σ = 0`, derived directly from `Complex.barnes_first_lemma_gammaℝ`. -/
theorem barnes_first_lemma_half_gammaℝ :
    verticalLineIntegralHalf 0
      (fun z ↦ Gammaℝ (z + 1) * Gammaℝ (z + 1) * Gammaℝ (-z + 1) * Gammaℝ (-z + 1)) =
      (π : ℂ) ^ (-2 : ℂ) := by
  have h := barnes_first_lemma_gammaℝ (a₁ := 1) (a₂ := 1) (b₁ := 1) (b₂ := 1)
    (σ := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hG2 : Gammaℝ 2 = (π : ℂ) ^ (-1 : ℂ) := by
    rw [Gammaℝ_def]
    norm_num
  have hG4 : Gammaℝ 4 = (π : ℂ) ^ (-2 : ℂ) := by
    rw [Gammaℝ_def]
    norm_num
  norm_num [hG2, hG4]
  rw [← cpow_add _ _ hpi, ← cpow_add _ _ hpi, ← cpow_add _ _ hpi,
    div_eq_mul_inv, ← cpow_neg, ← cpow_add _ _ hpi]
  congr 1
  norm_num

/-- Direct boundary non-integrability witness for Barnes' first lemma: at `a₁ = a₂ = b₁ = b₂ = 1`
and `σ = 1` (violating `σ < b₁.re, b₂.re`), the integrand has a non-integrable double pole at
`t = 0` and fails to be vertically integrable along `Re(s) = 1`. -/
theorem not_verticalIntegrable_barnesFirst_at_boundary :
    ¬ VerticalIntegrable
      (fun s ↦ Gamma (1 + s) * Gamma (1 + s) * Gamma (1 - s) * Gamma (1 - s)) 1 := by
  intro hint
  let f : ℝ → ℂ := fun t ↦
    Gamma (1 + ((1 : ℝ) + t * I)) * Gamma (1 + ((1 : ℝ) + t * I)) *
      Gamma (1 - ((1 : ℝ) + t * I)) * Gamma (1 - ((1 : ℝ) + t * I))
  have hlim_G2 : Filter.Tendsto (fun t : ℝ ↦ Gamma (2 + t * I)) (𝓝 0) (𝓝 (Gamma 2)) := by
    have hd : DifferentiableAt ℂ Gamma 2 := by
      refine differentiableAt_Gamma 2 fun m hm ↦ ?_
      have hre := congrArg re hm
      norm_num at hre
      linarith [show (0 : ℝ) ≤ m from m.cast_nonneg]
    have hc : Filter.Tendsto (fun t : ℝ ↦ (2 : ℂ) + t * I) (𝓝 0) (𝓝 2) := by
      simpa using (by fun_prop : ContinuousAt (fun t : ℝ ↦ (2 : ℂ) + t * I) 0).tendsto
    exact hd.continuousAt.tendsto.comp hc
  have hlim_G2_norm :
      Filter.Tendsto (fun t : ℝ ↦ ‖Gamma (2 + t * I)‖) (𝓝[≠] 0) (𝓝 1) := by
    have h := hlim_G2.norm.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    have hG2 : Gamma 2 = 1 := by simp
    simpa [hG2] using h
  have hlim_prod :
      Filter.Tendsto (fun t : ℝ ↦ (-t * I : ℂ) * Gamma (-t * I)) (𝓝[≠] 0) (𝓝 1) := by
    refine tendsto_self_mul_Gamma_nhds_zero.comp ?_
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hc : ContinuousAt (fun t : ℝ ↦ (-t * I : ℂ)) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
      simp [ht, I_ne_zero]
  have hlim_norm :
      Filter.Tendsto
        (fun t : ℝ ↦ ‖Gamma (2 + t * I)‖ ^ 2 * ‖(-t * I : ℂ) * Gamma (-t * I)‖ ^ 2)
        (𝓝[≠] 0) (𝓝 1) := by
    simpa using (hlim_G2_norm.pow 2).mul (hlim_prod.norm.pow 2)
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hlim_norm (1 / 2) (by norm_num)
  let δ₀ : ℝ := min (δ / 2) 1
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hδ_pos) one_pos
  have hδ₀_le_one : δ₀ ≤ 1 := min_le_right _ _
  have hint_Ioc : Integrable f (volume.restrict (Set.Ioc 0 δ₀)) := hint.integrableOn
  have hinv_Ioc : IntegrableOn (fun t : ℝ ↦ (2 : ℝ)⁻¹ * t⁻¹) (Set.Ioc 0 δ₀) := by
    refine hint_Ioc.mono (by fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht ↦ ?_)
    have ht0 : 0 < t := ht.1
    have htd : t ≤ δ₀ := ht.2
    have ht_ne : t ≠ 0 := ht0.ne'
    have hdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
      exact htd.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos))
    have hball := hδ ht_ne hdist
    rw [Real.dist_eq] at hball
    have hge_half : (1 / 2 : ℝ) ≤
        ‖Gamma (2 + t * I)‖ ^ 2 * ‖(-t * I : ℂ) * Gamma (-t * I)‖ ^ 2 := by
      linarith [(abs_lt.mp hball).1]
    have hf_eq : ‖f t‖ = ‖Gamma (2 + t * I)‖ ^ 2 * ‖Gamma (-t * I)‖ ^ 2 := by
      have h1 : (1 : ℂ) + ((1 : ℝ) + t * I) = 2 + t * I := by push_cast; ring
      have h2 : (1 : ℂ) - ((1 : ℝ) + t * I) = -t * I := by push_cast; ring
      simp only [f, h1, h2, norm_mul, sq]
      ring
    have hmul_eq :
        t ^ 2 * ‖f t‖ =
          ‖Gamma (2 + t * I)‖ ^ 2 * ‖(-t * I : ℂ) * Gamma (-t * I)‖ ^ 2 := by
      have hnt : ‖(-t * I : ℂ)‖ = t := by
        rw [show (-t * I : ℂ) = ((-t : ℝ) : ℂ) * I by push_cast; ring, norm_mul,
          Complex.norm_real, norm_I, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos ht0]
      rw [hf_eq, norm_mul, mul_pow, hnt]
      ring
    have htsq_pos : 0 < t ^ 2 := sq_pos_of_pos ht0
    have hf_ge : (2 : ℝ)⁻¹ * (t ^ 2)⁻¹ ≤ ‖f t‖ := by
      rw [one_div, ← hmul_eq] at hge_half
      calc
        (2 : ℝ)⁻¹ * (t ^ 2)⁻¹
          ≤ (t ^ 2 * ‖f t‖) * (t ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right hge_half (inv_nonneg.mpr htsq_pos.le)
        _ = ‖f t‖ := by field_simp [htsq_pos.ne']
    have htle1 : t ≤ 1 := htd.trans hδ₀_le_one
    have ht_le : t ^ 2 ≤ t := by nlinarith
    have hinv_le : t⁻¹ ≤ (t ^ 2)⁻¹ := (inv_le_inv₀ ht0 htsq_pos).mpr ht_le
    have hnorm_eq : ‖(2 : ℝ)⁻¹ * t⁻¹‖ = (2 : ℝ)⁻¹ * t⁻¹ :=
      Real.norm_of_nonneg (by positivity)
    rw [hnorm_eq]
    exact (mul_le_mul_of_nonneg_left hinv_le (by norm_num)).trans hf_ge
  have hinv_Ioc' : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Set.Ioc 0 δ₀) := by
    refine IntegrableOn.congr_fun (hinv_Ioc.const_mul (2 : ℝ)) (fun t _ ↦ ?_) measurableSet_Ioc
    ring
  have hinterval : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 0 δ₀ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ₀_pos.le).mpr hinv_Ioc'
  rw [intervalIntegrable_inv_iff] at hinterval
  rcases hinterval with h0 | hmem
  · exact hδ₀_pos.ne h0
  · exact hmem Set.left_mem_uIcc

/-- Boundary-sharpness counterexample to Barnes' first lemma: at `a₁ = a₂ = b₁ = b₂ = 1` and
`σ = 1` (violating `σ < b₁.re, b₂.re`), the integrand is not vertically integrable
(`Complex.not_verticalIntegrable_barnesFirst_at_boundary`), so the Bochner vertical integral takes
the default value `0`, whereas the closed-form Gamma ratio equals `1 / 6`. -/
theorem not_barnes_first_lemma_at_boundary :
    _root_.verticalLineIntegral 1
      (fun s ↦ Gamma (1 + s) * Gamma (1 + s) * Gamma (1 - s) * Gamma (1 - s)) ≠
      Gamma 2 * Gamma 2 * Gamma 2 * Gamma 2 / Gamma 4 := by
  have hrhs : Gamma 2 * Gamma 2 * Gamma 2 * Gamma 2 / Gamma 4 = (1 / 6 : ℂ) := by
    have hG2 : Gamma 2 = 1 := by simp
    have hG4 : Gamma 4 = 6 := by
      rw [show (4 : ℂ) = ((3 : ℕ) : ℂ) + 1 by norm_num, Gamma_nat_eq_factorial]
      norm_num
    rw [hG2, hG4]
    norm_num
  have hlhs :
      _root_.verticalLineIntegral 1
        (fun s ↦ Gamma (1 + s) * Gamma (1 + s) * Gamma (1 - s) * Gamma (1 - s)) = 0 := by
    rw [_root_.verticalLineIntegral_def,
      integral_undef not_verticalIntegrable_barnesFirst_at_boundary, mul_zero]
  rw [hlhs, hrhs]
  norm_num

end Complex
