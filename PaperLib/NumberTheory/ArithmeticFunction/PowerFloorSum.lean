/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Floor Function Sums Supported on Powers

Arithmetic functions supported on positive $r$th powers, the
Bordellès--Dai--Heyman--Pan--Shparlinski floor function sum
$S_f(x) = \sum_{1 \le n \le x} f(\lfloor x / n \rfloor)$, the associated
asymptotic main-term constant $C_f = \sum_{n = 1}^{\infty} f(n) / (n (n + 1))$ with absolute
summability criteria, and the open power-supported floor-sum conjecture (`PowerFloorSumConjecture`).

## Main definitions

- `PaperLib.NumberTheory.ArithmeticFunction.powerSupported`: arithmetic function supported on
  positive $r$th powers with $f(d^r) = h(d)$ for $d \ge 1$ and $f(n) = 0$ otherwise.
- `PaperLib.NumberTheory.ArithmeticFunction.floorSum`: the floor function sum
  $S_f(x) = \sum_{1 \le n \le x} f(\lfloor x / n \rfloor)$.
- `PaperLib.NumberTheory.ArithmeticFunction.floorMainConst`: the asymptotic main-term constant
  $C_f = \sum_{n = 1}^{\infty} \frac{f(n)}{n (n + 1)}$.
- `PaperLib.NumberTheory.ArithmeticFunction.PowerFloorSumConjectureAt`: fixed-exponent form of the
  power-supported floor-sum conjecture at exponent $r$.
- `PaperLib.NumberTheory.ArithmeticFunction.PowerFloorSumConjecture`: universal power-supported
  floor-sum conjecture for all integers $r \ge 2$.

## Main results

- `PaperLib.NumberTheory.ArithmeticFunction.powerSupported_pow` and
  `PaperLib.NumberTheory.ArithmeticFunction.powerSupported_eq_zero_of_not_exists`: evaluation of
  `powerSupported r h` on and off positive $r$th powers.
- `PaperLib.NumberTheory.ArithmeticFunction.norm_powerSupported_le`: pointwise norm bound for
  `powerSupported r h` from a power growth bound on $h$.
- `PaperLib.NumberTheory.ArithmeticFunction.summable_floorMainConst_of_rpow`: absolute summability
  of $C_f$ for $\|f(n)\| \le C n^\beta$ with $\beta < 1$.
- `PaperLib.NumberTheory.ArithmeticFunction.floorMainConst_powerSupported` and
  `PaperLib.NumberTheory.ArithmeticFunction.summable_floorMainConst_powerSupported`: reindexing and
  absolute summability of $C_f$ for $r$th-power-supported functions throughout $\alpha < 2r - 1$.

## References

* O. Bordellès, L. Dai, R. Heyman, H. Pan, and I. E. Shparlinski, *On a sum involving the Euler
  function* (2019), J. Number Theory 202, 278--297.
* J. Wu, *On a sum involving the Euler totient function* (2019), Indag. Math. (N.S.) 30(4),
  536--541.
* W. Zhai, *On a sum involving the Euler function* (2020), J. Number Theory 211, 199--219.
* J. Stucky, *Certain floor function sums over powers* (2022), Conjecture 1.2.

## Tags

floor function sum, arithmetic function, power-supported function, analytic number theory,
open conjecture
-/

public section

namespace PaperLib.NumberTheory.ArithmeticFunction

open scoped Asymptotics

/-- Arithmetic function supported on positive $r$th powers via $f(d^r) = h(d)$ for $d \ge 1$ and
$f(n) = 0$ otherwise. -/
@[expose] def powerSupported (r : ℕ) (h : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 n, if d ^ r = n then h d else 0

/-- At $n = 0$, `powerSupported r h 0 = 0`. -/
@[simp, grind =] lemma powerSupported_zero (r : ℕ) (h : ℕ → ℂ) : powerSupported r h 0 = 0 := by
  simp [powerSupported]

/-- For $1 \le r$ and $1 \le d$, evaluating `powerSupported r h` at $d^r$ recovers $h(d)$. -/
lemma powerSupported_pow {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) (h : ℕ → ℂ) :
    powerSupported r h (d ^ r) = h d := by
  have hmem : d ∈ Finset.Icc 1 (d ^ r) := Finset.mem_Icc.mpr ⟨hd, Nat.le_self_pow (by omega) d⟩
  rw [powerSupported, Finset.sum_eq_single d]
  · simp
  · exact fun b _ hb ↦ ite_eq_right_iff.mpr fun heq ↦
      absurd ((Nat.pow_left_strictMono (by omega)).injective heq) hb
  · exact fun hnot ↦ absurd hmem hnot

/-- If $n$ is not a positive $r$th power, `powerSupported r h n = 0`. -/
lemma powerSupported_eq_zero_of_not_exists (r : ℕ) (h : ℕ → ℂ) {n : ℕ}
    (hn : ¬ ∃ d : ℕ, 1 ≤ d ∧ d ^ r = n) : powerSupported r h n = 0 :=
  Finset.sum_eq_zero fun d hd ↦
    ite_eq_right_iff.mpr fun heq ↦ absurd ⟨d, (Finset.mem_Icc.mp hd).1, heq⟩ hn

private lemma nonneg_const_of_rpow_bound {f : ℕ → ℂ} {C α : ℝ}
    (hf : ∀ d : ℕ, 1 ≤ d → ‖f d‖ ≤ C * (d : ℝ) ^ α) : 0 ≤ C := by
  have h1 := hf 1 le_rfl
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at h1
  exact (norm_nonneg (f 1)).trans h1

/-- Pointwise norm bound for `powerSupported r h` from a growth bound on $h$. -/
lemma norm_powerSupported_le {r : ℕ} (hr : 1 ≤ r) {C α : ℝ} (h : ℕ → ℂ)
    (hh : ∀ d : ℕ, 1 ≤ d → ‖h d‖ ≤ C * (d : ℝ) ^ α) (n : ℕ) :
    ‖powerSupported r h n‖ ≤ C * (n : ℝ) ^ (α / (r : ℝ)) := by
  by_cases hex : ∃ d : ℕ, 1 ≤ d ∧ d ^ r = n
  · obtain ⟨d, hd1, rfl⟩ := hex
    rw [powerSupported_pow hr hd1]
    have hrpow : ((d ^ r : ℕ) : ℝ) ^ (α / (r : ℝ)) = (d : ℝ) ^ α := by
      push_cast
      rw [← Real.rpow_natCast (d : ℝ) r, ← Real.rpow_mul (Nat.cast_nonneg d),
        mul_div_cancel₀ _ (by exact_mod_cast (by omega : r ≠ 0))]
    exact hrpow ▸ hh d hd1
  · rw [powerSupported_eq_zero_of_not_exists r h hex, norm_zero]
    exact mul_nonneg (nonneg_const_of_rpow_bound hh) (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- The full floor function sum $S_f(x) = \sum_{1 \le n \le x} f(\lfloor x / n \rfloor)$. -/
@[expose] noncomputable def floorSum (f : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f ⌊x / (n : ℝ)⌋₊

/-- The floor sum of the zero arithmetic function vanishes identically. -/
@[simp] lemma floorSum_zero (x : ℝ) : floorSum (fun _ ↦ 0) x = 0 := by
  simp [floorSum]

/-- For $x < 1$, the floor sum is empty and therefore equals $0$. -/
lemma floorSum_eq_zero_of_lt_one (f : ℕ → ℂ) {x : ℝ} (hx : x < 1) : floorSum f x = 0 := by
  have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx
  simp [floorSum, hfl]

/-- The asymptotic main-term constant $C_f = \sum_{n=1}^\infty \frac{f(n)}{n(n+1)}$. -/
@[expose] noncomputable def floorMainConst (f : ℕ → ℂ) : ℂ :=
  ∑' n : ℕ, f (n + 1) / (((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ))

/-- The main-term constant of the zero arithmetic function is $0$. -/
@[simp] lemma floorMainConst_zero : floorMainConst (fun _ ↦ 0) = 0 := by
  simp [floorMainConst]

private lemma summable_nat_add_one_rpow_mul (C : ℝ) {p : ℝ} (hp : 1 < p) :
    Summable fun n : ℕ ↦ C * ((n + 1 : ℕ) : ℝ) ^ (-p) := by
  have hs := (Real.summable_nat_rpow_inv.mpr hp).comp_injective
    (fun a b (h : a + 1 = b + 1) ↦ by omega)
  rw [show (fun n : ℕ ↦ C * ((n + 1 : ℕ) : ℝ) ^ (-p)) =
      fun n : ℕ ↦ C * (((n + 1 : ℕ) : ℝ) ^ p)⁻¹
    from funext fun n ↦ by rw [Real.rpow_neg (Nat.cast_nonneg _)]]
  exact hs.mul_left C

/-- Absolute summability of the series defining `floorMainConst f` when
$\|f(n)\| \le C n^\beta$ for $\beta < 1$. -/
theorem summable_floorMainConst_of_rpow {f : ℕ → ℂ} {C β : ℝ} (hβ : β < 1)
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ C * (n : ℝ) ^ β) :
    Summable fun n : ℕ ↦ f (n + 1) / (((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ)) := by
  have hC := nonneg_const_of_rpow_bound hf
  refine (summable_nat_add_one_rpow_mul C (by linarith : 1 < 2 - β)).of_norm_bounded fun n ↦ ?_
  rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hden : ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) := by
    have : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ n + 2)
    gcongr
  calc ‖f (n + 1)‖ / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ))
      ≤ (C * ((n + 1 : ℕ) : ℝ) ^ β) / (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) :=
        div_le_div₀ (by positivity) (hf (n + 1) (by omega)) (by positivity) hden
    _ = C * ((n + 1 : ℕ) : ℝ) ^ (-(2 - β)) := by
        rw [show ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) ^ (2 : ℝ)
          by rw [Real.rpow_two, sq], mul_div_assoc, ← Real.rpow_sub hn1,
          show β - 2 = -(2 - β) by ring]

private lemma powerShift_inj {r : ℕ} (hr : 1 ≤ r) :
    Function.Injective (fun d : ℕ ↦ (d + 1) ^ r - 1) := fun d₁ d₂ heq ↦ by
  dsimp only at heq
  have hp1 : 1 ≤ (d₁ + 1) ^ r := Nat.one_le_pow _ _ (by omega)
  have hp2 : 1 ≤ (d₂ + 1) ^ r := Nat.one_le_pow _ _ (by omega)
  have hpow : (d₁ + 1) ^ r = (d₂ + 1) ^ r := by omega
  have := (Nat.pow_left_strictMono (by omega : r ≠ 0)).injective hpow
  omega

private lemma powerShift_zero_of_notMem {r : ℕ} (h : ℕ → ℂ) :
    ∀ n ∉ Set.range (fun d : ℕ ↦ (d + 1) ^ r - 1),
      powerSupported r h (n + 1) / (((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ)) = 0 := fun n hnot ↦ by
  rw [powerSupported_eq_zero_of_not_exists r h (fun ⟨d, hd1, hdr⟩ ↦ hnot ⟨d - 1, by
    dsimp only; rw [show d - 1 + 1 = d by omega, hdr]; omega⟩), zero_div]

private lemma powerShift_support {r : ℕ} (h : ℕ → ℂ) :
    Function.support (fun n : ℕ ↦
        powerSupported r h (n + 1) / (((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ))) ⊆
      Set.range (fun d : ℕ ↦ (d + 1) ^ r - 1) := fun n hn ↦
  by_contra fun hnot ↦ (Function.mem_support.mp hn) (powerShift_zero_of_notMem h n hnot)

/-- Reindexing of `floorMainConst` for $r$th-power-supported functions ($r \ge 1$). -/
theorem floorMainConst_powerSupported {r : ℕ} (hr : 1 ≤ r) (h : ℕ → ℂ) :
    floorMainConst (powerSupported r h) =
      ∑' d : ℕ, h (d + 1) /
        ((((d + 1 : ℕ) ^ r : ℕ) : ℂ) * ((((d + 1 : ℕ) ^ r + 1 : ℕ) : ℂ))) := by
  rw [floorMainConst, ← (powerShift_inj hr).tsum_eq (powerShift_support h)]
  refine tsum_congr fun d ↦ ?_
  have hpow : 1 ≤ (d + 1) ^ r := Nat.one_le_pow _ _ (by omega)
  rw [show (d + 1) ^ r - 1 + 1 = (d + 1) ^ r by omega,
    show (d + 1) ^ r - 1 + 2 = (d + 1) ^ r + 1 by omega, powerSupported_pow hr (by omega)]

/-- Summability of `floorMainConst (powerSupported r h)` throughout $\alpha < 2r - 1$. -/
theorem summable_floorMainConst_powerSupported {r : ℕ} (hr : 1 ≤ r) {α C : ℝ}
    (hα : α < 2 * (r : ℝ) - 1) (h : ℕ → ℂ)
    (hh : ∀ d : ℕ, 1 ≤ d → ‖h d‖ ≤ C * (d : ℝ) ^ α) :
    Summable fun n : ℕ ↦
      powerSupported r h (n + 1) / (((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ)) := by
  have hC := nonneg_const_of_rpow_bound hh
  rw [← (powerShift_inj hr).summable_iff (powerShift_zero_of_notMem h)]
  refine (summable_nat_add_one_rpow_mul C (by linarith : 1 < 2 * (r : ℝ) - α)).of_norm_bounded
    fun d ↦ ?_
  have hpow1 : 1 ≤ (d + 1) ^ r := Nat.one_le_pow _ _ (by omega)
  change ‖powerSupported r h ((d + 1) ^ r - 1 + 1) /
      ((((d + 1) ^ r - 1 + 1 : ℕ) : ℂ) * (((d + 1) ^ r - 1 + 2 : ℕ) : ℂ))‖ ≤
    C * ((d + 1 : ℕ) : ℝ) ^ (-(2 * (r : ℝ) - α))
  rw [show (d + 1) ^ r - 1 + 1 = (d + 1) ^ r by omega,
    show (d + 1) ^ r - 1 + 2 = (d + 1) ^ r + 1 by omega, powerSupported_pow hr (by omega),
    norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hden : (((d + 1 : ℕ) : ℝ) ^ r) * (((d + 1 : ℕ) : ℝ) ^ r) ≤
      (((d + 1 : ℕ) ^ r : ℕ) : ℝ) * ((((d + 1 : ℕ) ^ r + 1 : ℕ) : ℝ)) := by
    push_cast; gcongr; linarith
  have hmul : (((d + 1 : ℕ) : ℝ) ^ r) * (((d + 1 : ℕ) : ℝ) ^ r) =
      ((d + 1 : ℕ) : ℝ) ^ (2 * (r : ℝ)) := by
    rw [← Real.rpow_natCast ((d + 1 : ℕ) : ℝ) r, ← Real.rpow_add hd_pos]; ring_nf
  calc ‖h (d + 1)‖ / ((((d + 1 : ℕ) ^ r : ℕ) : ℝ) * ((((d + 1 : ℕ) ^ r + 1 : ℕ) : ℝ)))
      ≤ (C * ((d + 1 : ℕ) : ℝ) ^ α) / ((((d + 1 : ℕ) : ℝ) ^ r) * (((d + 1 : ℕ) : ℝ) ^ r)) :=
        div_le_div₀ (by positivity) (hh (d + 1) (by omega)) (by positivity) hden
    _ = C * ((d + 1 : ℕ) : ℝ) ^ (-(2 * (r : ℝ) - α)) := by
        rw [hmul, mul_div_assoc, ← Real.rpow_sub hd_pos, show α - 2 * (r : ℝ) = -(2 * (r : ℝ) - α)
          by ring]

/-- Fixed-exponent form of the power-supported floor-sum conjecture at exponent $r$ (intended for
$r \ge 2$, where $1 / (2r - 1) < 2r - 1$ ensures absolute summability of `floorMainConst`): for
every $\alpha \in [0, 1 / (2r - 1)]$ and every arithmetic function $h : \mathbb{N} \to \mathbb{C}$
with $h(d) = O(d^\alpha)$, $S_f(x) = C_f x + O(x^{(1 + \alpha) / (2r)})$ for $f$ supported on
$r$th powers via $h$. -/
@[expose] def PowerFloorSumConjectureAt (r : ℕ) : Prop :=
  ∀ (α : ℝ), 0 ≤ α → α ≤ 1 / (2 * (r : ℝ) - 1) →
    ∀ (h : ℕ → ℂ), h =O[Filter.atTop] (fun d : ℕ ↦ (d : ℝ) ^ α) →
      (fun x : ℝ ↦
        floorSum (powerSupported r h) x - floorMainConst (powerSupported r h) * (x : ℂ))
        =O[Filter.atTop] (fun x : ℝ ↦ x ^ ((1 + α) / (2 * (r : ℝ))))

/-- Full power-supported floor-sum conjecture (Stucky, 2022): `PowerFloorSumConjectureAt r` holds
for every integer $r \ge 2$. -/
@[expose] def PowerFloorSumConjecture : Prop :=
  ∀ r : ℕ, 2 ≤ r → PowerFloorSumConjectureAt r

/-- Projection of `PowerFloorSumConjecture` to any specific exponent $r \ge 2$. -/
theorem powerFloorSumConjectureAt_of_powerFloorSumConjecture
    (hconj : PowerFloorSumConjecture) {r : ℕ} (hr : 2 ≤ r) :
    PowerFloorSumConjectureAt r :=
  hconj r hr

/-! ### Sanity checks -/

example : powerSupported 2 (fun d ↦ (d : ℂ)) 4 = 2 := by
  simpa using powerSupported_pow (r := 2) (d := 2) (by decide) (by decide) (fun d ↦ (d : ℂ))

example : powerSupported 2 (fun _ ↦ (1 : ℂ)) 3 = 0 := by
  refine powerSupported_eq_zero_of_not_exists 2 (fun _ ↦ (1 : ℂ)) ?_
  rintro ⟨d, hd1, hd2⟩
  have hle : d ≤ 2 := by nlinarith
  have hd_cases : d = 1 ∨ d = 2 := by omega
  rcases hd_cases with rfl | rfl <;> norm_num at hd2

end PaperLib.NumberTheory.ArithmeticFunction

end
