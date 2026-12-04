module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Shifted Pochhammer Symbols, Chu-Style Quotients, and Wilf–Zeilberger Series Acceleration

This module develops reusable special-function and series-acceleration infrastructure for
generalized hypergeometric and Chu-style rising-factorial series with real-shifted Pochhammer
indices:

1. **Shifted real Pochhammer symbol** (`PaperLib.Real.shiftedPochhammer`): the Gamma-quotient
   extension `(a)_x = Γ(a + x) / Γ(a)` for `a, x : ℝ`, agreeing with `(ascPochhammer ℝ k).eval a`
   at natural shifts `x = k` away from poles of `Γ(a)`, together with the addition formula
   `(a)_{x + y} = (a)_x * (a + x)_y` and the index-shift factorization
   `(a)_{k + x} = (a)_x * (ascPochhammer ℝ k).eval (a + x)`.
2. **Chu-style Pochhammer quotients** (`PaperLib.Hypergeometric.pochhammerQuotient`): finite-list
   rising factorial quotients `(∏ α ∈ upper, (α)_k) / (∏ β ∈ lower, (β)_k)` over arbitrary fields,
   step recurrences, parameter cancellation, permutation invariance, ring-homomorphism transport,
   and bridge to `ordinaryHypergeometricCoefficient`.
3. **Uniform rising-factorial bounds, Gamma-ratio asymptotics, and summability**: elementary
   triangle-inequality, step-down, step-up, and negative-parameter telescoping bounds on
   `ascPochhammer` quotients; Euler–Gamma asymptotic equivalence for balanced `pochhammerQuotient`s;
   and absolute summability and boundary-term vanishing inside the open unit disk (`|z| < 1`), for
   strictly lower-heavy lists (`upper.length < lower.length`), and on the unit circle (`|z| ≤ 1`)
   under parameter excess.
4. **Wilf–Zeilberger inhomogeneous recurrence and iterated acceleration**: finite and infinite
   telescoping for first-order inhomogeneous recurrences `p₁ * F₁ k + p₂ * F₀ k = G (k + 1) - G k`,
   finite and infinite iteration of two-term recurrences `calF j = g₁ j + g₂ j * calF (j + 1)`,
   geometric-polynomial remainder summability and vanishing, gauge-normalized acceleration, and
   concrete rational benchmarks together with hypothesis-sharpness witnesses.

## Main definitions

* `PaperLib.Real.shiftedPochhammer`: Gamma-quotient extension `(a)_x = Γ(a + x) / Γ(a)`.
* `PaperLib.Hypergeometric.pochhammerQuotient`: Chu-style rising-factorial quotient over a field.

## Main results

* `PaperLib.Real.shiftedPochhammer_def`, `PaperLib.Real.shiftedPochhammer_one_left`,
  `PaperLib.Real.shiftedPochhammer_zero`, `PaperLib.Real.shiftedPochhammer_zero_of_pos`,
  `PaperLib.Real.shiftedPochhammer_natCast`, `PaperLib.Real.shiftedPochhammer_pos`,
  `PaperLib.Real.shiftedPochhammer_ne_zero`, `PaperLib.Real.shiftedPochhammer_add`,
  `PaperLib.Real.shiftedPochhammer_add_nat`, `PaperLib.Real.shiftedPochhammer_add_nat_right`,
  `PaperLib.Real.shiftedPochhammer_add_one_right`, `PaperLib.Real.shiftedPochhammer_add_one_left`,
  `PaperLib.Real.shiftedPochhammer_add_nat_left`.
* `PaperLib.Hypergeometric.pochhammerQuotient_def`,
  `PaperLib.Hypergeometric.pochhammerQuotient_zero`,
  `PaperLib.Hypergeometric.pochhammerQuotient_nil_nil`,
  `PaperLib.Hypergeometric.pochhammerQuotient_one`,
  `PaperLib.Hypergeometric.pochhammerQuotient_cons_left`,
  `PaperLib.Hypergeometric.pochhammerQuotient_cons_right`,
  `PaperLib.Hypergeometric.pochhammerQuotient_append`,
  `PaperLib.Hypergeometric.pochhammerQuotient_perm`,
  `PaperLib.Hypergeometric.pochhammerQuotient_map`,
  `PaperLib.Hypergeometric.pochhammerQuotient_succ`,
  `PaperLib.Hypergeometric.mul_pochhammerQuotient_succ`,
  `PaperLib.Hypergeometric.pochhammerQuotient_ne_zero`,
  `PaperLib.Hypergeometric.pochhammerQuotient_pos`,
  `PaperLib.Hypergeometric.pochhammerQuotient_cons_cancel`,
  `PaperLib.Hypergeometric.pochhammerQuotient_eq_ordinaryHypergeometricCoefficient`,
  `PaperLib.Hypergeometric.pochhammerQuotient_eq_ordinaryHypergeometricCoefficient'`.
* `PaperLib.Hypergeometric.ascPochhammer_eval_add_nat_comm`,
  `PaperLib.Hypergeometric.abs_ascPochhammer_eval_le`,
  `PaperLib.Hypergeometric.ascPochhammer_eval_le_of_le`,
  `PaperLib.Hypergeometric.abs_ascPochhammer_div_le_one_of_le`,
  `PaperLib.Hypergeometric.abs_ascPochhammer_div_le_one_of_abs_le`,
  `PaperLib.Hypergeometric.ascPochhammer_div_le_pow_div`,
  `PaperLib.Hypergeometric.abs_ascPochhammer_div_le_pow_mul`,
  `PaperLib.Hypergeometric.abs_pochhammerQuotient_le_one_of_forall₂`,
  `PaperLib.Hypergeometric.abs_pochhammerQuotient_le_of_lower_le`,
  `PaperLib.Hypergeometric.abs_tsum_pochhammerQuotient_le_of_lower_le`,
  `PaperLib.Hypergeometric.abs_tsum_mul_pochhammerQuotient_le_of_lower_le`,
  `PaperLib.Hypergeometric.abs_ascPochhammer_neg_div_le`,
  `PaperLib.Hypergeometric.summable_abs_pow_mul_ascPochhammer_neg_div`,
  `PaperLib.Hypergeometric.summable_abs_ascPochhammer_neg_div`,
  `PaperLib.Hypergeometric.summable_abs_linear_mul_ascPochhammer_neg_div`,
  `PaperLib.Hypergeometric.abs_tsum_pow_mul_ascPochhammer_neg_div_le_poly`,
  `PaperLib.Hypergeometric.abs_tsum_ascPochhammer_neg_div_le_poly`,
  `PaperLib.Hypergeometric.abs_tsum_linear_mul_ascPochhammer_neg_div_le_poly`.
* `PaperLib.Hypergeometric.isEquivalent_pochhammerQuotient`,
  `PaperLib.Hypergeometric.summable_abs_mul_pochhammerQuotient_of_abs_lt_one`,
  `PaperLib.Hypergeometric.summable_mul_pochhammerQuotient_of_abs_lt_one`,
  `PaperLib.Hypergeometric.summable_abs_mul_pochhammerQuotient_of_length_lt`,
  `PaperLib.Hypergeometric.summable_abs_mul_pochhammerQuotient_of_abs_le_one`,
  `PaperLib.Hypergeometric.summable_abs_pochhammerQuotient`,
  `PaperLib.Hypergeometric.summable_pochhammerQuotient`,
  `PaperLib.Hypergeometric.tendsto_mul_pochhammerQuotient_zero_of_abs_le_one`,
  `PaperLib.Hypergeometric.exists_tendsto_sum_range_neg_one_pow_mul_pochhammerQuotient`.
* `PaperLib.Hypergeometric.wz_inhomogeneous_sum_range`,
  `PaperLib.Hypergeometric.wz_inhomogeneous_step_of_tendsto_sum_range`,
  `PaperLib.Hypergeometric.wz_inhomogeneous_div_of_tendsto_sum_range`,
  `PaperLib.Hypergeometric.wz_inhomogeneous_step`, `PaperLib.Hypergeometric.wz_inhomogeneous_div`,
  `PaperLib.Hypergeometric.wz_iterated_sum_range`,
  `PaperLib.Hypergeometric.tendsto_sum_range_wz_acceleration`,
  `PaperLib.Hypergeometric.hasSum_wz_acceleration`,
  `PaperLib.Hypergeometric.wz_acceleration_tsum`,
  `PaperLib.Hypergeometric.hasSum_wz_acceleration_of_summable_rem`,
  `PaperLib.Hypergeometric.summable_abs_prod_mul_of_eventually_ratio_lt_one`,
  `PaperLib.Hypergeometric.tendsto_prod_mul_zero_of_eventually_ratio_lt_one`,
  `PaperLib.Hypergeometric.hasSum_wz_acceleration_of_gauge_ratio_lt_one`,
  `PaperLib.Hypergeometric.wz_acceleration_tsum_of_gauge_ratio_lt_one`,
  `PaperLib.Hypergeometric.hasSum_inv_natCast_add_one_mul_add_two`,
  `PaperLib.Hypergeometric.hasSum_pochhammerQuotient_one_one_one_three`,
  `PaperLib.Hypergeometric.not_summable_pochhammerQuotient_one_two`,
  `PaperLib.Hypergeometric.exists_wz_inhomogeneous_step_counterexample`.

## References

* G. E. Andrews, R. Askey, and R. Roy, *Special Functions*, Cambridge Univ. Press, 1999.
* H. S. Wilf and D. Zeilberger, *Rational functions certify combinatorial identities*, J. Amer.
  Math. Soc. **3** (1990), 147–158.
* W. Chu and W. Zhang, *Accelerating Dougall's ₅F₄-sum and infinite series involving π*, Math.
  Comp. **83** (2014), 475–512.
-/

public section

noncomputable section

open Filter Finset Polynomial
open scoped Asymptotics Nat Topology

/-! ### 1. Shifted real Pochhammer symbol -/

namespace PaperLib.Real

open _root_.Real

/-- The real-shifted Pochhammer symbol `(a)_x = Γ(a + x) / Γ(a)` for `a, x : ℝ`. -/
def shiftedPochhammer (a x : ℝ) : ℝ :=
  Gamma (a + x) / Gamma a

/-- Definitional unfolding of `PaperLib.Real.shiftedPochhammer`. -/
theorem shiftedPochhammer_def (a x : ℝ) :
    shiftedPochhammer a x = Gamma (a + x) / Gamma a := by rfl

@[simp, grind =]
theorem shiftedPochhammer_one_left (x : ℝ) :
    shiftedPochhammer 1 x = Gamma (1 + x) := by
  rw [shiftedPochhammer_def, Gamma_one, div_one]

/-- At shift `0`, `PaperLib.Real.shiftedPochhammer a 0 = 1` away from poles of `Γ(a)`. -/
@[simp, grind =]
theorem shiftedPochhammer_zero {a : ℝ} (ha : ∀ m : ℕ, a + m ≠ 0) :
    shiftedPochhammer a 0 = 1 := by
  rw [shiftedPochhammer_def, add_zero,
    div_self (Gamma_ne_zero fun m hm ↦ ha m (by linear_combination hm))]

/-- Positive-base specialization `(a)_0 = 1` for `0 < a`. -/
theorem shiftedPochhammer_zero_of_pos {a : ℝ} (ha : 0 < a) :
    shiftedPochhammer a 0 = 1 :=
  shiftedPochhammer_zero fun m ↦ by positivity

/-- At natural shifts, `PaperLib.Real.shiftedPochhammer a k = (ascPochhammer ℝ k).eval a` away from
poles. -/
theorem shiftedPochhammer_natCast {a : ℝ} (ha : ∀ m : ℕ, a + m ≠ 0) (k : ℕ) :
    shiftedPochhammer a (k : ℝ) = (ascPochhammer ℝ k).eval a := by
  rw [shiftedPochhammer_def,
    Gamma_add_nat_div_Gamma_eq a fun m hm ↦ ha m (by linear_combination hm)]

/-- Positivity of `PaperLib.Real.shiftedPochhammer a x` when `0 < a` and `0 < a + x`. -/
theorem shiftedPochhammer_pos {a x : ℝ} (ha : 0 < a) (hax : 0 < a + x) :
    0 < shiftedPochhammer a x :=
  div_pos (Gamma_pos_of_pos hax) (Gamma_pos_of_pos ha)

/-- Nonvanishing of `PaperLib.Real.shiftedPochhammer a x` when `a` and `a + x` avoid nonpositive
integers. -/
theorem shiftedPochhammer_ne_zero {a x : ℝ} (ha : ∀ m : ℕ, a + m ≠ 0)
    (hax : ∀ m : ℕ, a + x + m ≠ 0) :
    shiftedPochhammer a x ≠ 0 :=
  div_ne_zero (Gamma_ne_zero fun m hm ↦ hax m (by linear_combination hm))
    (Gamma_ne_zero fun m hm ↦ ha m (by linear_combination hm))

/-- Addition formula `(a)_{x + y} = (a)_x * (a + x)_y` when `a + x` avoids nonpositive integers. -/
theorem shiftedPochhammer_add {a x y : ℝ} (hax : ∀ m : ℕ, a + x + m ≠ 0) :
    shiftedPochhammer a (x + y) = shiftedPochhammer a x * shiftedPochhammer (a + x) y := by
  have hG : Gamma (a + x) ≠ 0 := Gamma_ne_zero fun m hm ↦ hax m (by linear_combination hm)
  rw [shiftedPochhammer_def, shiftedPochhammer_def, shiftedPochhammer_def, ← add_assoc,
    ← mul_div_mul_right (Gamma (a + x + y)) (Gamma a) hG, div_mul_div_comm,
    mul_comm (Gamma (a + x))]

/-- Index-shift factorization `(a)_{k + x} = (a)_x * (a + x)_k`. -/
theorem shiftedPochhammer_add_nat {a x : ℝ} (k : ℕ) (hax : ∀ m : ℕ, a + x + m ≠ 0) :
    shiftedPochhammer a ((k : ℝ) + x) =
      shiftedPochhammer a x * (ascPochhammer ℝ k).eval (a + x) := by
  rw [add_comm (k : ℝ) x, shiftedPochhammer_add hax, shiftedPochhammer_natCast hax]

/-- Right-hand natural shift variant `(a)_{x + k} = (a)_x * (a + x)_k`. -/
theorem shiftedPochhammer_add_nat_right {a x : ℝ} (k : ℕ) (hax : ∀ m : ℕ, a + x + m ≠ 0) :
    shiftedPochhammer a (x + (k : ℝ)) =
      shiftedPochhammer a x * (ascPochhammer ℝ k).eval (a + x) := by
  rw [shiftedPochhammer_add hax, shiftedPochhammer_natCast hax]

/-- Unit-step recurrence in the shift variable: `(a)_{x + 1} = (a + x) * (a)_x` for `a + x ≠ 0`. -/
theorem shiftedPochhammer_add_one_right {a x : ℝ} (hax : a + x ≠ 0) :
    shiftedPochhammer a (x + 1) = (a + x) * shiftedPochhammer a x := by
  rw [shiftedPochhammer_def, shiftedPochhammer_def, ← add_assoc, Gamma_add_one hax, mul_div_assoc]

/-- Unit-step recurrence in the base parameter: `(a + 1)_x = ((a + x) / a) * (a)_x`. -/
theorem shiftedPochhammer_add_one_left {a x : ℝ} (ha : a ≠ 0) (hax : a + x ≠ 0) :
    shiftedPochhammer (a + 1) x = ((a + x) / a) * shiftedPochhammer a x := by
  rw [shiftedPochhammer_def, shiftedPochhammer_def, show a + 1 + x = (a + x) + 1 by ring,
    Gamma_add_one hax, Gamma_add_one ha, div_mul_div_comm]

/-- Integer base-shift identity `(a + m)_x = ((a + x)_m / (a)_m) * (a)_x` away from zeros. -/
theorem shiftedPochhammer_add_nat_left {a x : ℝ} {m : ℕ} (ha : ∀ j < m, a + j ≠ 0)
    (hax : ∀ j < m, a + x + j ≠ 0) :
    shiftedPochhammer (a + m) x =
      ((ascPochhammer ℝ m).eval (a + x) / (ascPochhammer ℝ m).eval a) * shiftedPochhammer a x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ham : a + (m : ℝ) ≠ 0 := ha m (Nat.lt_succ_self m)
    have haxm : a + (m : ℝ) + x ≠ 0 := fun h ↦
      hax m (Nat.lt_succ_self m) (by linear_combination h)
    rw [Nat.cast_succ, ← add_assoc, shiftedPochhammer_add_one_left ham haxm,
      ih (fun j hj ↦ ha j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hax j (Nat.lt_succ_of_lt hj)),
      ← mul_assoc, div_mul_div_comm, show a + (m : ℝ) + x = a + x + (m : ℝ) by ring,
      mul_comm (a + x + (m : ℝ)), mul_comm (a + (m : ℝ)),
      ← ascPochhammer_succ_eval, ← ascPochhammer_succ_eval]

end PaperLib.Real

/-! ### 2. Chu-style Pochhammer quotients -/

namespace PaperLib.Hypergeometric

private lemma list_map_prod_ne_zero {α M : Type*} [MonoidWithZero M] [NoZeroDivisors M]
    [Nontrivial M] {l : List α} {f : α → M} (hf : ∀ x ∈ l, f x ≠ 0) :
    (l.map f).prod ≠ 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    exact mul_ne_zero (hf x List.mem_cons_self) (ih fun y hy ↦ hf y (List.mem_cons_of_mem x hy))

private lemma list_map_prod_eq_zero {α M : Type*} [CommMonoidWithZero M] {l : List α} {f : α → M}
    {x : α} (hx : x ∈ l) (hfx : f x = 0) : (l.map f).prod = 0 := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · simp [hfx]
    · simp [ih hmem]

section Field

variable {K : Type*} [Field K]

private lemma list_prod_ascPochhammer_zero (l : List K) :
    (l.map fun x ↦ (ascPochhammer K 0).eval x).prod = 1 := by
  induction l <;> simp [*]

private lemma list_prod_ascPochhammer_one (l : List K) :
    (l.map fun x ↦ (ascPochhammer K 1).eval x).prod = l.prod := by
  induction l <;> simp [*]

private lemma list_prod_ascPochhammer_succ (l : List K) (k : ℕ) :
    (l.map fun x ↦ (ascPochhammer K (k + 1)).eval x).prod =
      (l.map fun x ↦ (ascPochhammer K k).eval x).prod * (l.map (· + (k : K))).prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [ascPochhammer_succ_eval, ih]
    ring

private lemma ascPochhammer_eval_ne_zero_of_forall {c : K} {k : ℕ}
    (hc : ∀ j < k, c + (j : K) ≠ 0) : (ascPochhammer K k).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨j, hj, hjc⟩
  exact hc j hj (by linear_combination hjc)

/-- The Chu-style rising-factorial quotient `(∏ α ∈ upper, (α)_k) / (∏ β ∈ lower, (β)_k)`. -/
def pochhammerQuotient (upper lower : List K) (k : ℕ) : K :=
  (upper.map fun α ↦ (ascPochhammer K k).eval α).prod /
    (lower.map fun β ↦ (ascPochhammer K k).eval β).prod

/-- Definitional unfolding of `PaperLib.Hypergeometric.pochhammerQuotient`. -/
theorem pochhammerQuotient_def (upper lower : List K) (k : ℕ) :
    pochhammerQuotient upper lower k =
      (upper.map fun α ↦ (ascPochhammer K k).eval α).prod /
        (lower.map fun β ↦ (ascPochhammer K k).eval β).prod := by rfl

@[simp, grind =]
theorem pochhammerQuotient_zero (upper lower : List K) :
    pochhammerQuotient upper lower 0 = 1 := by
  rw [pochhammerQuotient_def, list_prod_ascPochhammer_zero, list_prod_ascPochhammer_zero, div_one]

@[simp, grind =]
theorem pochhammerQuotient_nil_nil (k : ℕ) :
    pochhammerQuotient ([] : List K) [] k = 1 := by
  simp [pochhammerQuotient_def]

/-- At index `1`, `pochhammerQuotient upper lower 1 = upper.prod / lower.prod`. -/
theorem pochhammerQuotient_one (upper lower : List K) :
    pochhammerQuotient upper lower 1 = upper.prod / lower.prod := by
  rw [pochhammerQuotient_def, list_prod_ascPochhammer_one, list_prod_ascPochhammer_one]

/-- Prepending an upper parameter multiplies `pochhammerQuotient` by `(α)_k`. -/
theorem pochhammerQuotient_cons_left (α : K) (upper lower : List K) (k : ℕ) :
    pochhammerQuotient (α :: upper) lower k =
      (ascPochhammer K k).eval α * pochhammerQuotient upper lower k := by
  simp only [pochhammerQuotient_def, List.map_cons, List.prod_cons, mul_div_assoc]

/-- Prepending a lower parameter divides `pochhammerQuotient` by `(β)_k`. -/
theorem pochhammerQuotient_cons_right (upper : List K) (β : K) (lower : List K) (k : ℕ) :
    pochhammerQuotient upper (β :: lower) k =
      pochhammerQuotient upper lower k / (ascPochhammer K k).eval β := by
  simp only [pochhammerQuotient_def, List.map_cons, List.prod_cons, div_div, mul_comm]

/-- Concatenating parameter lists multiplies the corresponding Pochhammer quotients. -/
theorem pochhammerQuotient_append (u₁ u₂ l₁ l₂ : List K) (k : ℕ) :
    pochhammerQuotient (u₁ ++ u₂) (l₁ ++ l₂) k =
      pochhammerQuotient u₁ l₁ k * pochhammerQuotient u₂ l₂ k := by
  simp only [pochhammerQuotient_def, List.map_append, List.prod_append, div_mul_div_comm]

/-- `pochhammerQuotient` is invariant under permutations of `upper` and `lower`. -/
theorem pochhammerQuotient_perm {u₁ u₂ l₁ l₂ : List K} (hu : u₁.Perm u₂) (hl : l₁.Perm l₂)
    (k : ℕ) :
    pochhammerQuotient u₁ l₁ k = pochhammerQuotient u₂ l₂ k := by
  rw [pochhammerQuotient_def, pochhammerQuotient_def,
    (hu.map fun α ↦ (ascPochhammer K k).eval α).prod_eq,
    (hl.map fun β ↦ (ascPochhammer K k).eval β).prod_eq]

/-- Field homomorphisms commute with `pochhammerQuotient`. -/
theorem pochhammerQuotient_map {L : Type*} [Field L] (f : K →+* L) (upper lower : List K)
    (k : ℕ) :
    f (pochhammerQuotient upper lower k) =
      pochhammerQuotient (upper.map f) (lower.map f) k := by
  have hmap : ∀ l : List K,
      f (l.map fun x ↦ (ascPochhammer K k).eval x).prod =
        ((l.map f).map fun y ↦ (ascPochhammer L k).eval y).prod := fun l ↦ by
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, ih, ← eval_map_apply, ascPochhammer_map]
  rw [pochhammerQuotient_def, pochhammerQuotient_def, map_div₀, hmap, hmap]

/-- Multiplicative step recurrence for `pochhammerQuotient upper lower (k + 1)`. -/
@[grind =]
theorem pochhammerQuotient_succ (upper lower : List K) (k : ℕ) :
    pochhammerQuotient upper lower (k + 1) =
      pochhammerQuotient upper lower k *
        ((upper.map (· + (k : K))).prod / (lower.map (· + (k : K))).prod) := by
  rw [pochhammerQuotient_def, pochhammerQuotient_def, list_prod_ascPochhammer_succ,
    list_prod_ascPochhammer_succ, div_mul_div_comm]

/-- Cleared-denominator step recurrence when no lower parameter vanishes at shift `k`. -/
theorem mul_pochhammerQuotient_succ (upper lower : List K) (k : ℕ)
    (hl : ∀ β ∈ lower, β + (k : K) ≠ 0) :
    (lower.map (· + (k : K))).prod * pochhammerQuotient upper lower (k + 1) =
      (upper.map (· + (k : K))).prod * pochhammerQuotient upper lower k := by
  have hden : (lower.map (· + (k : K))).prod ≠ 0 := list_map_prod_ne_zero hl
  rw [pochhammerQuotient_succ, ← mul_assoc, mul_comm _ (pochhammerQuotient upper lower k),
    mul_assoc, mul_div_cancel₀ _ hden, mul_comm]

/-- Nonvanishing of `pochhammerQuotient upper lower k` when no parameter hits a zero in `< k`. -/
theorem pochhammerQuotient_ne_zero {upper lower : List K} {k : ℕ}
    (hu : ∀ α ∈ upper, ∀ j < k, α + (j : K) ≠ 0)
    (hl : ∀ β ∈ lower, ∀ j < k, β + (j : K) ≠ 0) :
    pochhammerQuotient upper lower k ≠ 0 :=
  div_ne_zero (list_map_prod_ne_zero fun α hα ↦ ascPochhammer_eval_ne_zero_of_forall (hu α hα))
    (list_map_prod_ne_zero fun β hβ ↦ ascPochhammer_eval_ne_zero_of_forall (hl β hβ))

/-- Cancelling a common head parameter `c` from `upper` and `lower` when `(c)_k ≠ 0`. -/
theorem pochhammerQuotient_cons_cancel {c : K} (upper lower : List K) {k : ℕ}
    (hc : ∀ j < k, c + (j : K) ≠ 0) :
    pochhammerQuotient (c :: upper) (c :: lower) k = pochhammerQuotient upper lower k := by
  simp only [pochhammerQuotient_def, List.map_cons, List.prod_cons]
  exact mul_div_mul_left _ _ (ascPochhammer_eval_ne_zero_of_forall hc)

/-- Bridge from `pochhammerQuotient [a, b] [1, c]` to `ordinaryHypergeometricCoefficient a b c`. -/
@[simp, grind =]
theorem pochhammerQuotient_eq_ordinaryHypergeometricCoefficient (a b c : K) (k : ℕ) :
    pochhammerQuotient [a, b] [1, c] k = ordinaryHypergeometricCoefficient a b c k := by
  simp only [pochhammerQuotient_def, ordinaryHypergeometricCoefficient, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, ascPochhammer_eval_one, div_eq_mul_inv, mul_inv]
  ring

/-- Symmetric `[c, 1]` denominator ordering for `ordinaryHypergeometricCoefficient`. -/
@[simp, grind =]
theorem pochhammerQuotient_eq_ordinaryHypergeometricCoefficient' (a b c : K) (k : ℕ) :
    pochhammerQuotient [a, b] [c, 1] k = ordinaryHypergeometricCoefficient a b c k := by
  simp only [pochhammerQuotient_def, ordinaryHypergeometricCoefficient, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, ascPochhammer_eval_one, div_eq_mul_inv, mul_inv]
  ring

end Field

/-- Positivity of `pochhammerQuotient upper lower k` over `ℝ` when all parameters are positive. -/
theorem pochhammerQuotient_pos {upper lower : List ℝ}
    (hu : ∀ α ∈ upper, 0 < α) (hl : ∀ β ∈ lower, 0 < β) (k : ℕ) :
    0 < pochhammerQuotient upper lower k := by
  have hprod : ∀ l : List ℝ, (∀ x ∈ l, 0 < x) →
      0 < (l.map fun x ↦ (ascPochhammer ℝ k).eval x).prod := fun l hpos ↦ by
    induction l with
    | nil => simp
    | cons x xs ih =>
      exact mul_pos (ascPochhammer_pos k x (hpos x List.mem_cons_self))
        (ih fun y hy ↦ hpos y (List.mem_cons_of_mem x hy))
  exact div_pos (hprod upper hu) (hprod lower hl)

/-! ### 3. Rising-factorial inequalities and uniform Pochhammer quotient bounds -/

private lemma ascPochhammer_eval_add {R : Type*} [CommSemiring R] (u : R) (n m : ℕ) :
    (ascPochhammer R (n + m)).eval u =
      (ascPochhammer R n).eval u * (ascPochhammer R m).eval (u + n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, ascPochhammer_succ_eval, ih, ascPochhammer_succ_eval]
    push_cast; ring

/-- Commutation of natural shifts inside rising factorials:
`(u)_d * (u + d)_k = (u)_k * (u + k)_d`. -/
theorem ascPochhammer_eval_add_nat_comm {R : Type*} [CommSemiring R] (u : R) (d k : ℕ) :
    (ascPochhammer R d).eval u * (ascPochhammer R k).eval (u + d) =
      (ascPochhammer R k).eval u * (ascPochhammer R d).eval (u + k) := by
  rw [← ascPochhammer_eval_add, add_comm d k, ascPochhammer_eval_add]

private lemma ascPochhammer_eval_nonneg {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    0 ≤ (ascPochhammer ℝ k).eval a := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_nonneg ih (by positivity)

/-- Triangle-inequality bound `|(a)_k| ≤ (|a|)_k` for all `a : ℝ` and `k : ℕ`. -/
theorem abs_ascPochhammer_eval_le (a : ℝ) (k : ℕ) :
    |(ascPochhammer ℝ k).eval a| ≤ (ascPochhammer ℝ k).eval |a| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, abs_mul]
    have htri : |a + (k : ℝ)| ≤ |a| + (k : ℝ) := by
      simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)] using abs_add_le a (k : ℝ)
    exact mul_le_mul ih htri (abs_nonneg _) (ascPochhammer_eval_nonneg (abs_nonneg a) k)

/-- Monotonicity `(a)_k ≤ (b)_k` on `[0, ∞)`. -/
theorem ascPochhammer_eval_le_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (k : ℕ) :
    (ascPochhammer ℝ k).eval a ≤ (ascPochhammer ℝ k).eval b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    exact mul_le_mul ih (by linarith) (by positivity) (ascPochhammer_eval_nonneg (by linarith) k)

/-- Factorwise contraction `|(u)_k / (l)_k| ≤ 1` when `0 < l` and `|u + j| ≤ l + j` for `j < k`. -/
theorem abs_ascPochhammer_div_le_one_of_le {u l : ℝ} {k : ℕ} (hl : 0 < l)
    (hul : ∀ j < k, |u + (j : ℝ)| ≤ l + (j : ℝ)) :
    |(ascPochhammer ℝ k).eval u / (ascPochhammer ℝ k).eval l| ≤ 1 := by
  have hle : |(ascPochhammer ℝ k).eval u| ≤ (ascPochhammer ℝ k).eval l := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, abs_mul]
      exact mul_le_mul (ih fun j hj ↦ hul j (Nat.lt_succ_of_lt hj))
        (hul k (Nat.lt_succ_self k)) (abs_nonneg _) (ascPochhammer_pos k l hl).le
  rw [abs_div, abs_of_pos (ascPochhammer_pos k l hl)]
  exact (div_le_one (ascPochhammer_pos k l hl)).mpr hle

/-- Uniform contraction `|(u)_k / (l)_k| ≤ 1` whenever `0 < l` and `|u| ≤ l`. -/
theorem abs_ascPochhammer_div_le_one_of_abs_le {u l : ℝ} (hl : 0 < l) (hul : |u| ≤ l) (k : ℕ) :
    |(ascPochhammer ℝ k).eval u / (ascPochhammer ℝ k).eval l| ≤ 1 :=
  abs_ascPochhammer_div_le_one_of_le hl fun j _ ↦ by
    have h : |u + (j : ℝ)| ≤ |u| + (j : ℝ) := by
      simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j)] using abs_add_le u (j : ℝ)
    linarith

private lemma ascPochhammer_eval_le_add_pow {u : ℝ} (hu : 0 ≤ u) (d : ℕ) :
    (ascPochhammer ℝ d).eval u ≤ (u + d) ^ d := by
  suffices h : ∀ j ≤ d, (ascPochhammer ℝ j).eval u ≤ (u + d) ^ j from h d le_rfl
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_eval, pow_succ]
    exact mul_le_mul (ih (Nat.le_of_succ_le hj))
      (add_le_add_right (Nat.cast_le.mpr (Nat.le_of_succ_le hj)) u) (by positivity) (by positivity)

private lemma pow_le_ascPochhammer_eval_add {u : ℝ} (hu : 1 ≤ u) (k d : ℕ) :
    ((k : ℝ) + 1) ^ d ≤ (ascPochhammer ℝ d).eval (u + k) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, ascPochhammer_succ_eval]
    exact mul_le_mul ih (by linarith [Nat.cast_nonneg (α := ℝ) d]) (by positivity)
      (ascPochhammer_eval_nonneg (by positivity) d)

/-- Step-down polynomial decay `(u)_k / (l)_k ≤ (u + d)^d / (k + 1)^d` when `1 ≤ u` and
`u + d ≤ l`. -/
theorem ascPochhammer_div_le_pow_div {u l : ℝ} (d k : ℕ) (hu : 1 ≤ u) (hul : u + (d : ℝ) ≤ l) :
    (ascPochhammer ℝ k).eval u / (ascPochhammer ℝ k).eval l ≤
      (u + d) ^ d / ((k : ℝ) + 1) ^ d := by
  have hu0 : 0 < u := by linarith
  have hud0 : 0 < u + (d : ℝ) := by positivity
  have h1 : (ascPochhammer ℝ k).eval u / (ascPochhammer ℝ k).eval l ≤
      (ascPochhammer ℝ k).eval u / (ascPochhammer ℝ k).eval (u + d) :=
    div_le_div_of_nonneg_left (ascPochhammer_pos k u hu0).le (ascPochhammer_pos k (u + d) hud0)
      (ascPochhammer_eval_le_of_le hud0.le hul k)
  have hcomm : (ascPochhammer ℝ k).eval u / (ascPochhammer ℝ k).eval (u + d) =
      (ascPochhammer ℝ d).eval u / (ascPochhammer ℝ d).eval (u + k) := by
    rw [div_eq_div_iff (ascPochhammer_pos k (u + d) hud0).ne'
      (ascPochhammer_pos d (u + k) (by positivity)).ne']
    exact (ascPochhammer_eval_add_nat_comm u d k).symm
  exact h1.trans (hcomm.le.trans (div_le_div₀ (by positivity)
    (ascPochhammer_eval_le_add_pow hu0.le d) (by positivity)
    (pow_le_ascPochhammer_eval_add hu k d)))

/-- Step-up polynomial growth `|(u)_k / (l)_k| ≤ (l + N)^N * (k + 1)^N` when `1 ≤ l` and
`|u| ≤ l + N`. -/
theorem abs_ascPochhammer_div_le_pow_mul {u l : ℝ} (N k : ℕ) (hl : 1 ≤ l)
    (hul : |u| ≤ l + (N : ℝ)) :
    |(ascPochhammer ℝ k).eval u / (ascPochhammer ℝ k).eval l| ≤
      (l + N) ^ N * ((k : ℝ) + 1) ^ N := by
  have hl0 : 0 < l := by linarith
  rw [abs_div, abs_of_pos (ascPochhammer_pos k l hl0)]
  have h1 : |(ascPochhammer ℝ k).eval u| / (ascPochhammer ℝ k).eval l ≤
      (ascPochhammer ℝ k).eval (l + N) / (ascPochhammer ℝ k).eval l :=
    div_le_div_of_nonneg_right
      ((abs_ascPochhammer_eval_le u k).trans (ascPochhammer_eval_le_of_le (abs_nonneg u) hul k))
      (ascPochhammer_pos k l hl0).le
  have hcomm : (ascPochhammer ℝ k).eval (l + N) / (ascPochhammer ℝ k).eval l =
      (ascPochhammer ℝ N).eval (l + k) / (ascPochhammer ℝ N).eval l := by
    rw [div_eq_div_iff (ascPochhammer_pos k l hl0).ne' (ascPochhammer_pos N l hl0).ne',
      mul_comm ((ascPochhammer ℝ k).eval (l + N)), ascPochhammer_eval_add_nat_comm, mul_comm]
  have hden : 1 ≤ (ascPochhammer ℝ N).eval l := by simpa using pow_le_ascPochhammer_eval_add hl 0 N
  have hnum : (ascPochhammer ℝ N).eval (l + k) ≤ (l + N) ^ N * ((k : ℝ) + 1) ^ N := by
    refine (ascPochhammer_eval_le_add_pow (by positivity) N).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      (by nlinarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) k]) N
  exact h1.trans (hcomm.le.trans ((div_le_self (ascPochhammer_eval_nonneg (by positivity) N)
    hden).trans hnum))

/-- Pairwise contraction `|pochhammerQuotient upper lower k| ≤ 1` under
`List.Forall₂ (fun u l ↦ 0 < l ∧ |u| ≤ l)`. -/
theorem abs_pochhammerQuotient_le_one_of_forall₂ {upper lower : List ℝ}
    (h : List.Forall₂ (fun u l ↦ 0 < l ∧ |u| ≤ l) upper lower) (k : ℕ) :
    |pochhammerQuotient upper lower k| ≤ 1 := by
  induction h with
  | nil => simp
  | @cons u l us ls hul _ ih =>
    rw [pochhammerQuotient_cons_left, pochhammerQuotient_cons_right, mul_div_left_comm, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ih).trans
      (abs_ascPochhammer_div_le_one_of_abs_le hul.1 hul.2 k)

/-- Coordinatewise monotonicity in positive lower parameters for `pochhammerQuotient`. -/
theorem abs_pochhammerQuotient_le_of_lower_le (upper : List ℝ) {lower₁ lower₂ : List ℝ}
    (hl : List.Forall₂ (fun b₁ b₂ ↦ 0 < b₁ ∧ b₁ ≤ b₂) lower₁ lower₂) (k : ℕ) :
    |pochhammerQuotient upper lower₂ k| ≤ pochhammerQuotient (upper.map abs) lower₁ k := by
  have hnum : |(upper.map fun α ↦ (ascPochhammer ℝ k).eval α).prod| ≤
      ((upper.map abs).map fun α ↦ (ascPochhammer ℝ k).eval α).prod := by
    induction upper with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.prod_cons, abs_mul]
      exact mul_le_mul (abs_ascPochhammer_eval_le a k) ih (abs_nonneg _)
        (ascPochhammer_eval_nonneg (abs_nonneg a) k)
  have hden : 0 < (lower₁.map fun β ↦ (ascPochhammer ℝ k).eval β).prod ∧
      (lower₁.map fun β ↦ (ascPochhammer ℝ k).eval β).prod ≤
        (lower₂.map fun β ↦ (ascPochhammer ℝ k).eval β).prod := by
    induction hl with
    | nil => simp
    | @cons b₁ b₂ bs₁ bs₂ hb _ ih =>
      simp only [List.map_cons, List.prod_cons]
      exact ⟨mul_pos (ascPochhammer_pos k b₁ hb.1) ih.1,
        mul_le_mul (ascPochhammer_eval_le_of_le hb.1.le hb.2 k) ih.2 ih.1.le
          (ascPochhammer_pos k b₂ (hb.1.trans_le hb.2)).le⟩
  rw [pochhammerQuotient_def, pochhammerQuotient_def, abs_div,
    abs_of_pos (hden.1.trans_le hden.2)]
  exact div_le_div₀ ((abs_nonneg _).trans hnum) hnum hden.1 hden.2

/-- Uniform `tsum` bound for weighted `pochhammerQuotient` series when lower parameters increase. -/
theorem abs_tsum_mul_pochhammerQuotient_le_of_lower_le (upper : List ℝ) {lower₁ lower₂ : List ℝ}
    (z : ℝ) (f : ℕ → ℝ)
    (hl : List.Forall₂ (fun b₁ b₂ ↦ 0 < b₁ ∧ b₁ ≤ b₂) lower₁ lower₂)
    (hsum : Summable fun k : ℕ ↦
      |z| ^ k * pochhammerQuotient (upper.map abs) lower₁ k * |f k|) :
    |∑' k : ℕ, z ^ k * pochhammerQuotient upper lower₂ k * f k| ≤
      ∑' k : ℕ, |z| ^ k * pochhammerQuotient (upper.map abs) lower₁ k * |f k| := by
  have hle : ∀ k : ℕ, ‖z ^ k * pochhammerQuotient upper lower₂ k * f k‖ ≤
      |z| ^ k * pochhammerQuotient (upper.map abs) lower₁ k * |f k| := fun k ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_pochhammerQuotient_le_of_lower_le upper hl k)
        (pow_nonneg (abs_nonneg z) k)) (abs_nonneg (f k))
  exact (norm_tsum_le_tsum_norm (Summable.of_norm_bounded hsum hle).norm).trans
    ((Summable.of_norm_bounded hsum hle).norm.tsum_le_tsum hle hsum)

/-- Unweighted specialization of `abs_tsum_mul_pochhammerQuotient_le_of_lower_le`. -/
theorem abs_tsum_pochhammerQuotient_le_of_lower_le (upper : List ℝ) {lower₁ lower₂ : List ℝ}
    (z : ℝ) (hl : List.Forall₂ (fun b₁ b₂ ↦ 0 < b₁ ∧ b₁ ≤ b₂) lower₁ lower₂)
    (hsum : Summable fun k : ℕ ↦ |z| ^ k * pochhammerQuotient (upper.map abs) lower₁ k) :
    |∑' k : ℕ, z ^ k * pochhammerQuotient upper lower₂ k| ≤
      ∑' k : ℕ, |z| ^ k * pochhammerQuotient (upper.map abs) lower₁ k := by
  simpa using abs_tsum_mul_pochhammerQuotient_le_of_lower_le upper z (fun _ ↦ 1) hl (by simpa)

/-- Telescoping polynomial decay for `(-m)_k / (L)_k`: whenever `0 ≤ m ≤ L` and `d + 1 ≤ L + m`,
`|(-m)_k / (L)_k| ≤ d! * (m + 2)^d / (k + 1)^d`. -/
theorem abs_ascPochhammer_neg_div_le {m L : ℝ} (d k : ℕ) (hm : 0 ≤ m) (hmL : m ≤ L)
    (hd : (d : ℝ) + 1 ≤ L + m) :
    |(ascPochhammer ℝ k).eval (-m) / (ascPochhammer ℝ k).eval L| ≤
      (d.factorial : ℝ) * (m + 2) ^ d / ((k : ℝ) + 1) ^ d := by
  have hL0 : 0 < L := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hd_pos : (1 : ℝ) ≤ (d.factorial : ℝ) := Nat.one_le_cast.mpr d.factorial_pos
  let K : ℕ := ⌈m⌉₊
  have hmK : m ≤ (K : ℝ) := Nat.le_ceil m
  have hKm : (K : ℝ) < m + 1 := Nat.ceil_lt_add_one hm
  by_cases hk : k ≤ K
  · have h1 := abs_ascPochhammer_div_le_one_of_abs_le hL0
      (by rw [abs_neg, abs_of_nonneg hm]; exact hmL) k
    have hk_le : (k : ℝ) + 1 ≤ m + 2 := by linarith [Nat.cast_le (α := ℝ).mpr hk]
    have hpow : 1 ≤ (m + 2) ^ d / ((k : ℝ) + 1) ^ d :=
      (one_le_div (by positivity)).mpr (pow_le_pow_left₀ (by positivity) hk_le d)
    exact h1.trans (hpow.trans (by
      rw [mul_div_assoc]
      exact le_mul_of_one_le_left (by positivity) hd_pos))
  · push Not at hk
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk.le
    rw [ascPochhammer_eval_add (-m) K r, ascPochhammer_eval_add L K r,
      ← div_mul_div_comm, abs_mul]
    have hhead := abs_ascPochhammer_div_le_one_of_abs_le hL0
      (by rw [abs_neg, abs_of_nonneg hm]; exact hmL) K
    have hu0 : 0 ≤ -m + (K : ℝ) := by linarith
    have htail1 : |(ascPochhammer ℝ r).eval (-m + (K : ℝ)) /
        (ascPochhammer ℝ r).eval (L + (K : ℝ))| ≤
        (ascPochhammer ℝ r).eval (1 : ℝ) / (ascPochhammer ℝ r).eval (1 + (d : ℝ)) := by
      rw [abs_div, abs_of_nonneg (ascPochhammer_eval_nonneg hu0 r),
        abs_of_pos (ascPochhammer_pos r (L + (K : ℝ)) (by linarith))]
      exact div_le_div₀ (ascPochhammer_pos r (1 : ℝ) zero_lt_one).le
        (ascPochhammer_eval_le_of_le hu0 (by linarith) r)
        (ascPochhammer_pos r (1 + (d : ℝ)) (by positivity))
        (ascPochhammer_eval_le_of_le (by positivity) (by linarith) r)
    have hcomm : (ascPochhammer ℝ r).eval (1 : ℝ) / (ascPochhammer ℝ r).eval (1 + (d : ℝ)) =
        (d.factorial : ℝ) / (ascPochhammer ℝ d).eval ((1 : ℝ) + (r : ℝ)) := by
      rw [div_eq_div_iff (ascPochhammer_pos r (1 + (d : ℝ)) (by positivity)).ne'
        (ascPochhammer_pos d ((1 : ℝ) + (r : ℝ)) (by positivity)).ne',
        ← ascPochhammer_eval_one ℝ d]
      exact (ascPochhammer_eval_add_nat_comm (1 : ℝ) d r).symm
    have htail2 : (d.factorial : ℝ) / (ascPochhammer ℝ d).eval ((1 : ℝ) + (r : ℝ)) ≤
        (d.factorial : ℝ) / ((r : ℝ) + 1) ^ d :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_ascPochhammer_eval_add le_rfl r d)
    have hrk : (((K + r : ℕ) : ℝ) + 1) ^ d ≤ (m + 2) ^ d * ((r : ℝ) + 1) ^ d := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity)
        (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) r]) d
    have hscale : (d.factorial : ℝ) / ((r : ℝ) + 1) ^ d ≤
        (d.factorial : ℝ) * (m + 2) ^ d / (((K + r : ℕ) : ℝ) + 1) ^ d := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hrk (Nat.cast_nonneg (α := ℝ) d.factorial)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hhead).trans
      (htail1.trans (hcomm.le.trans (htail2.trans hscale)))

private lemma hasSum_inv_natCast_add_one_mul_add_two_aux :
    HasSum (fun k : ℕ ↦ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) 1 := by
  have hpart : ∀ N : ℕ,
      (∑ k ∈ range N, (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)))) = 1 - 1 / ((N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, ih]
      have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
      have h2 : ((N + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      rw [show (N : ℝ) + 2 = ((N + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
      field_simp [h1, h2]; push_cast; ring
  have hlim : Tendsto (fun N : ℕ ↦ 1 - 1 / ((N : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by positivity) 1).mpr
    (hlim.congr fun N ↦ (hpart N).symm)

private lemma summable_inv_natCast_add_one_sq :
    Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) ∧
      (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2) ≤ 2 := by
  have htail_le : ∀ j : ℕ,
      1 / (((j + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := fun j ↦
    one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j])
  have htail_sum := Summable.of_nonneg_of_le (fun j ↦ by positivity) htail_le
    hasSum_inv_natCast_add_one_mul_add_two_aux.summable
  have hsum : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) :=
    (summable_nat_add_iff 1).mp htail_sum
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_eq_zero_add]
  have hle1 : (∑' j : ℕ, 1 / (((j + 1 : ℕ) : ℝ) + 1) ^ 2) ≤ 1 :=
    (htail_sum.tsum_le_tsum htail_le
      hasSum_inv_natCast_add_one_mul_add_two_aux.summable).trans_eq
      hasSum_inv_natCast_add_one_mul_add_two_aux.tsum_eq
  norm_num at hle1 ⊢; linarith

private lemma pow_mul_ascPochhammer_neg_div_term_le {m L : ℝ} (p k : ℕ) (hm : 0 ≤ m)
    (hmL : m ≤ L) (hp : (p : ℝ) + 3 ≤ L + m) :
    |((k : ℝ) + 1) ^ p * (ascPochhammer ℝ k).eval (-m) / (ascPochhammer ℝ k).eval L| ≤
      ((p + 2).factorial : ℝ) * (m + 2) ^ (p + 2) * (1 / ((k : ℝ) + 1) ^ 2) := by
  have hd : ((p + 2 : ℕ) : ℝ) + 1 ≤ L + m := by push_cast; linarith
  have hb := abs_ascPochhammer_neg_div_le (p + 2) k hm hmL hd
  have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [mul_div_assoc, abs_mul, abs_of_pos (pow_pos hk0 p)]
  refine (mul_le_mul_of_nonneg_left hb (pow_nonneg hk0.le p)).trans_eq ?_
  rw [pow_add ((k : ℝ) + 1) p 2]; field_simp [hk0.ne']

/-- Absolute summability of `(k + 1)^p * (-m)_k / (L)_k` when `0 ≤ m ≤ L` and `p + 3 ≤ L + m`. -/
theorem summable_abs_pow_mul_ascPochhammer_neg_div {m L : ℝ} (p : ℕ) (hm : 0 ≤ m)
    (hmL : m ≤ L) (hp : (p : ℝ) + 3 ≤ L + m) :
    Summable fun k : ℕ ↦
      |((k : ℝ) + 1) ^ p * (ascPochhammer ℝ k).eval (-m) / (ascPochhammer ℝ k).eval L| :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun k ↦ pow_mul_ascPochhammer_neg_div_term_le p k hm hmL hp)
    (summable_inv_natCast_add_one_sq.1.mul_left (((p + 2).factorial : ℝ) * (m + 2) ^ (p + 2)))

/-- Explicit polynomial `tsum` bound
`∑' k, |(k + 1)^p * (-m)_k / (L)_k| ≤ 2 * (p + 2)! * (m + 2)^(p + 2)`. -/
theorem abs_tsum_pow_mul_ascPochhammer_neg_div_le_poly {m L : ℝ} (p : ℕ) (hm : 0 ≤ m)
    (hmL : m ≤ L) (hp : (p : ℝ) + 3 ≤ L + m) :
    (∑' k : ℕ,
      |((k : ℝ) + 1) ^ p * (ascPochhammer ℝ k).eval (-m) / (ascPochhammer ℝ k).eval L|) ≤
      2 * ((p + 2).factorial : ℝ) * (m + 2) ^ (p + 2) := by
  have hs := summable_abs_pow_mul_ascPochhammer_neg_div p hm hmL hp
  have hmaj := summable_inv_natCast_add_one_sq.1.mul_left
    (((p + 2).factorial : ℝ) * (m + 2) ^ (p + 2))
  refine (hs.tsum_le_tsum (fun k ↦ pow_mul_ascPochhammer_neg_div_term_le p k hm hmL hp)
    hmaj).trans ?_
  rw [tsum_mul_left]
  nlinarith [summable_inv_natCast_add_one_sq.2,
    show 0 ≤ ((p + 2).factorial : ℝ) * (m + 2) ^ (p + 2) by positivity]

/-- Absolute summability of `(-m)_k / (L)_k` when `0 ≤ m ≤ L` and `3 ≤ L + m`. -/
theorem summable_abs_ascPochhammer_neg_div {m L : ℝ} (hm : 0 ≤ m) (hmL : m ≤ L)
    (hLm : 3 ≤ L + m) :
    Summable fun k : ℕ ↦ |(ascPochhammer ℝ k).eval (-m) / (ascPochhammer ℝ k).eval L| := by
  simpa using summable_abs_pow_mul_ascPochhammer_neg_div 0 hm hmL (by push_cast; linarith)

/-- Absolute summability of `(k + 1) * (-m)_k / (L)_k` when `0 ≤ m ≤ L` and `4 ≤ L + m`. -/
theorem summable_abs_linear_mul_ascPochhammer_neg_div {m L : ℝ} (hm : 0 ≤ m) (hmL : m ≤ L)
    (hLm : 4 ≤ L + m) :
    Summable fun k : ℕ ↦
      |((k : ℝ) + 1) * (ascPochhammer ℝ k).eval (-m) / (ascPochhammer ℝ k).eval L| := by
  simpa using summable_abs_pow_mul_ascPochhammer_neg_div 1 hm hmL (by push_cast; linarith)

/-- Quadratic bound `∑' k, |(-m)_k / (L)_k| ≤ 4 * (m + 2)^2` when `0 ≤ m ≤ L` and `3 ≤ L + m`. -/
theorem abs_tsum_ascPochhammer_neg_div_le_poly {m L : ℝ} (hm : 0 ≤ m) (hmL : m ≤ L)
    (hLm : 3 ≤ L + m) :
    (∑' k : ℕ, |(ascPochhammer ℝ k).eval (-m) / (ascPochhammer ℝ k).eval L|) ≤
      4 * (m + 2) ^ 2 := by
  have h := abs_tsum_pow_mul_ascPochhammer_neg_div_le_poly 0 hm hmL (by push_cast; linarith)
  norm_num [Nat.factorial] at h ⊢; linarith

/-- Cubic bound `∑' k, |(k + 1) * (-m)_k / (L)_k| ≤ 12 * (m + 2)^3` when `0 ≤ m ≤ L` and
`4 ≤ L + m`. -/
theorem abs_tsum_linear_mul_ascPochhammer_neg_div_le_poly {m L : ℝ} (hm : 0 ≤ m) (hmL : m ≤ L)
    (hLm : 4 ≤ L + m) :
    (∑' k : ℕ,
      |((k : ℝ) + 1) * (ascPochhammer ℝ k).eval (-m) / (ascPochhammer ℝ k).eval L|) ≤
      12 * (m + 2) ^ 3 := by
  have h := abs_tsum_pow_mul_ascPochhammer_neg_div_le_poly 1 hm hmL (by push_cast; linarith)
  norm_num [Nat.factorial] at h ⊢; linarith

/-! ### 4. Gamma-ratio asymptotics, summability, and boundary vanishing -/

private lemma isEquivalent_list_prod_ascPochhammer {L : List ℝ}
    (hL : ∀ x ∈ L, ∀ m : ℕ, x + (m : ℝ) ≠ 0) :
    (fun k : ℕ ↦ (L.map fun x ↦ (ascPochhammer ℝ k).eval x).prod) ~[atTop]
      fun k : ℕ ↦ ((L.map Real.Gamma).prod)⁻¹ *
        ((k : ℝ) ^ (L.sum - (L.length : ℝ)) * (k ! : ℝ) ^ L.length) := by
  induction L with
  | nil =>
    exact Asymptotics.IsEquivalent.refl.congr_right (Eventually.of_forall fun k ↦ by simp)
  | cons a xs ih =>
    have ha : ∀ m : ℕ, a ≠ -(m : ℝ) := fun m hm ↦
      hL a List.mem_cons_self m (by linear_combination hm)
    have hhead : (fun k : ℕ ↦ (ascPochhammer ℝ k).eval a) ~[atTop]
        fun k : ℕ ↦ (Real.Gamma a)⁻¹ * ((k : ℝ) ^ (a - 1) * (k ! : ℝ)) :=
      ((Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦ (Real.Gamma a)⁻¹)).mul
        (Real.isEquivalent_Gamma_natCast_add_one_add (a - 1))).congr_left
        (Eventually.of_forall fun k ↦ by
          simp only [Pi.mul_apply, ← Real.Gamma_add_nat_div_Gamma_eq a ha,
            show (k : ℝ) + 1 + (a - 1) = a + k by ring, div_eq_inv_mul])
    have hxs := ih fun x hx ↦ hL x (List.mem_cons_of_mem a hx)
    refine ((hhead.mul hxs).congr_left (Eventually.of_forall fun k ↦ by simp)).congr_right ?_
    filter_upwards [eventually_ne_atTop 0] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    simp only [Pi.mul_apply, List.map_cons, List.prod_cons, List.sum_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one, mul_inv, pow_succ]
    calc (Real.Gamma a)⁻¹ * ((k : ℝ) ^ (a - 1) * (k ! : ℝ)) *
          (((xs.map Real.Gamma).prod)⁻¹ *
            ((k : ℝ) ^ (xs.sum - (xs.length : ℝ)) * (k ! : ℝ) ^ xs.length))
        = (Real.Gamma a)⁻¹ * ((xs.map Real.Gamma).prod)⁻¹ *
            (((k : ℝ) ^ (a - 1) * (k : ℝ) ^ (xs.sum - (xs.length : ℝ))) *
              ((k ! : ℝ) ^ xs.length * (k ! : ℝ))) := by ring
      _ = (Real.Gamma a)⁻¹ * ((xs.map Real.Gamma).prod)⁻¹ *
            ((k : ℝ) ^ (a + xs.sum - ((xs.length : ℝ) + 1)) *
              ((k ! : ℝ) ^ xs.length * (k ! : ℝ))) := by
          rw [← Real.rpow_add hk_pos,
            show a - 1 + (xs.sum - (xs.length : ℝ)) = a + xs.sum - ((xs.length : ℝ) + 1) by ring]

/-- Euler–Gamma asymptotic equivalence for balanced `pochhammerQuotient`s away from `-ℕ`. -/
theorem isEquivalent_pochhammerQuotient {upper lower : List ℝ} (hlen : upper.length = lower.length)
    (hu : ∀ α ∈ upper, ∀ m : ℕ, α + (m : ℝ) ≠ 0)
    (hl : ∀ β ∈ lower, ∀ m : ℕ, β + (m : ℝ) ≠ 0) :
    (fun k : ℕ ↦ pochhammerQuotient upper lower k) ~[atTop]
      fun k : ℕ ↦ ((lower.map Real.Gamma).prod / (upper.map Real.Gamma).prod) *
        (k : ℝ) ^ (upper.sum - lower.sum) := by
  have heq := (isEquivalent_list_prod_ascPochhammer hu).div
    (isEquivalent_list_prod_ascPochhammer hl)
  have hGu : (upper.map Real.Gamma).prod ≠ 0 := list_map_prod_ne_zero fun α hα ↦
    Real.Gamma_ne_zero fun m hm ↦ hu α hα m (by linear_combination hm)
  have hGl : (lower.map Real.Gamma).prod ≠ 0 := list_map_prod_ne_zero fun β hβ ↦
    Real.Gamma_ne_zero fun m hm ↦ hl β hβ m (by linear_combination hm)
  refine (heq.congr_left (Eventually.of_forall fun _ ↦ rfl)).congr_right ?_
  filter_upwards [eventually_ne_atTop 0] with k hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hfac : ((k ! : ℝ) ^ lower.length) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
  simp only [Pi.div_apply, hlen]
  have hrpow : (k : ℝ) ^ (upper.sum - (lower.length : ℝ)) /
      (k : ℝ) ^ (lower.sum - (lower.length : ℝ)) = (k : ℝ) ^ (upper.sum - lower.sum) := by
    rw [← Real.rpow_sub hk_pos]; congr 1; ring
  calc ((upper.map Real.Gamma).prod)⁻¹ *
        ((k : ℝ) ^ (upper.sum - (lower.length : ℝ)) * (k ! : ℝ) ^ lower.length) /
        (((lower.map Real.Gamma).prod)⁻¹ *
          ((k : ℝ) ^ (lower.sum - (lower.length : ℝ)) * (k ! : ℝ) ^ lower.length))
      = ((lower.map Real.Gamma).prod / (upper.map Real.Gamma).prod) *
          ((k : ℝ) ^ (upper.sum - (lower.length : ℝ)) /
            (k : ℝ) ^ (lower.sum - (lower.length : ℝ))) := by field_simp [hGu, hGl, hfac]
    _ = ((lower.map Real.Gamma).prod / (upper.map Real.Gamma).prod) *
          (k : ℝ) ^ (upper.sum - lower.sum) := by rw [hrpow]

private lemma eventually_zero_pochhammerQuotient_of_neg_nat {upper : List ℝ} (lower : List ℝ)
    (h : ∃ α ∈ upper, ∃ m : ℕ, α = -(m : ℝ)) :
    ∃ K : ℕ, ∀ k, K < k → pochhammerQuotient upper lower k = 0 := by
  rcases h with ⟨α, hα, m, rfl⟩
  refine ⟨m, fun k hmk ↦ ?_⟩
  rw [pochhammerQuotient_def,
    list_map_prod_eq_zero hα (ascPochhammer_eval_neg_natCast_of_lt hmk), zero_div]

private lemma tendsto_list_prod_one_add_div (L : List ℝ) :
    Tendsto (fun k : ℕ ↦ (L.map fun x ↦ 1 + x / (k : ℝ)).prod) atTop (𝓝 1) := by
  induction L with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.prod_cons]
    have ha : Tendsto (fun k : ℕ ↦ 1 + a / (k : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := a)).div_atTop tendsto_natCast_atTop_atTop)
    simpa using ha.mul ih

private lemma list_prod_add_natCast_eq (L : List ℝ) {k : ℕ} (hk : k ≠ 0) :
    (L.map (· + (k : ℝ))).prod = (k : ℝ) ^ L.length * (L.map fun x ↦ 1 + x / (k : ℝ)).prod := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  induction L with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    rw [show a + (k : ℝ) = (k : ℝ) * (1 + a / (k : ℝ)) by field_simp [hk0]; ring, ih]; ring

private lemma summable_pow_add_const_mul_geometric {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (N d : ℕ) :
    Summable fun k : ℕ ↦ (((N + k : ℕ) : ℝ) + 1) ^ d * q ^ k := by
  let q₁ : ℝ := (2 * q + 1) / 3
  let r : ℝ := (q + 2) / 3
  have hq₁0 : 0 < q₁ := by positivity
  have hr0 : 0 < r := by positivity
  have hqr : q₁ / r < 1 := (div_lt_one hr0).mpr (by dsimp [q₁, r]; linarith)
  have hlim := tendsto_pow_const_mul_const_pow_of_lt_one d (div_nonneg hq₁0.le hr0.le) hqr
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually (ge_mem_nhds zero_lt_one))
  suffices htail : Summable fun k : ℕ ↦ (((N + (k + M) : ℕ) : ℝ) + 1) ^ d * q ^ (k + M) from
    (summable_nat_add_iff M).mp htail
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one hr0.le (by dsimp [r]; linarith)).mul_left
      ((r / q₁) ^ (N + 1) * r ^ M))
  have hqk : q ^ (k + M) ≤ q₁ ^ (k + M) := pow_le_pow_left₀ hq0 (by dsimp [q₁]; linarith) (k + M)
  have hbound : ((N + (k + M) + 1 : ℕ) : ℝ) ^ d * (q₁ / r) ^ (N + (k + M) + 1) ≤ 1 :=
    hM (N + (k + M) + 1) (by omega)
  calc (((N + (k + M) : ℕ) : ℝ) + 1) ^ d * q ^ (k + M)
      ≤ ((N + (k + M) + 1 : ℕ) : ℝ) ^ d * q₁ ^ (k + M) := by
        rw [show ((N + (k + M) : ℕ) : ℝ) + 1 = ((N + (k + M) + 1 : ℕ) : ℝ) by push_cast; ring]
        exact mul_le_mul_of_nonneg_left hqk (by positivity)
    _ = ((r / q₁) ^ (N + 1) * (((N + (k + M) + 1 : ℕ) : ℝ) ^ d *
          (q₁ / r) ^ (N + (k + M) + 1))) * (r ^ M * r ^ k) := by
        rw [div_pow r q₁, div_pow q₁ r, show N + (k + M) + 1 = (N + 1) + (k + M) by omega,
          pow_add q₁ (N + 1) (k + M), pow_add r (N + 1) (k + M), ← pow_add r M k,
          show M + k = k + M by omega]
        have hq₁p : q₁ ^ (N + 1) ≠ 0 := pow_ne_zero _ hq₁0.ne'
        have hrp1 : r ^ (N + 1) ≠ 0 := pow_ne_zero _ hr0.ne'
        have hrpk : r ^ (k + M) ≠ 0 := pow_ne_zero _ hr0.ne'
        field_simp [hq₁p, hrp1, hrpk]
    _ ≤ ((r / q₁) ^ (N + 1) * r ^ M) * r ^ k := by
        have h1 := mul_le_of_le_one_right (pow_nonneg (div_nonneg hr0.le hq₁0.le) (N + 1)) hbound
        exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by ring)

private lemma summable_abs_of_eventually_step_ratio_lt {c : ℕ → ℝ} {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q < 1) (hstep : ∀ᶠ k in atTop, |c (k + 1)| ≤ q * |c k|)
    {f : ℕ → ℝ} (hf : ∃ C : ℝ, ∃ d : ℕ, ∀ k : ℕ, |f k| ≤ C * ((k : ℝ) + 1) ^ d) :
    Summable fun k : ℕ ↦ |c k * f k| := by
  rcases hf with ⟨C, d, hfC⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp hstep
  have hc_bound : ∀ m : ℕ, |c (K + m)| ≤ |c K| * q ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      calc |c (K + (m + 1))| = |c (K + m + 1)| := by rw [add_assoc]
        _ ≤ q * |c (K + m)| := hK (K + m) (Nat.le_add_right K m)
        _ ≤ q * (|c K| * q ^ m) := mul_le_mul_of_nonneg_left ih hq0
        _ = |c K| * q ^ (m + 1) := by rw [pow_succ]; ring
  suffices htail : Summable fun m : ℕ ↦ |c (K + m) * f (K + m)| from
    (summable_nat_add_iff K).mp (by simpa [add_comm K] using htail)
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun m ↦ ?_)
    ((summable_pow_add_const_mul_geometric hq0 hq1 K d).mul_left (|c K| * C))
  rw [abs_mul]
  calc |c (K + m)| * |f (K + m)|
      ≤ (|c K| * q ^ m) * (C * (((K + m : ℕ) : ℝ) + 1) ^ d) :=
        mul_le_mul (hc_bound m) (hfC (K + m)) (abs_nonneg _) (by positivity)
    _ = (|c K| * C) * ((((K + m : ℕ) : ℝ) + 1) ^ d * q ^ m) := by ring

private lemma abs_pow_mul_pochhammerQuotient_succ_le {upper lower : List ℝ} {z q : ℝ} {k : ℕ}
    (hlk : ∀ β ∈ lower, β + (k : ℝ) ≠ 0)
    (hk : |z| * |(upper.map (· + (k : ℝ))).prod / (lower.map (· + (k : ℝ))).prod| ≤ q) :
    |z ^ (k + 1) * pochhammerQuotient upper lower (k + 1)| ≤
      q * |z ^ k * pochhammerQuotient upper lower k| := by
  have hden : (lower.map (· + (k : ℝ))).prod ≠ 0 := list_map_prod_ne_zero hlk
  have hmul := mul_pochhammerQuotient_succ upper lower k hlk
  have hrec : pochhammerQuotient upper lower (k + 1) =
      pochhammerQuotient upper lower k *
        ((upper.map (· + (k : ℝ))).prod / (lower.map (· + (k : ℝ))).prod) := by
    rw [← mul_div_assoc, eq_div_iff hden, mul_comm, hmul, mul_comm]
  rw [pow_succ, hrec]
  calc |z ^ k * z * (pochhammerQuotient upper lower k *
          ((upper.map (· + (k : ℝ))).prod / (lower.map (· + (k : ℝ))).prod))|
      = (|z| * |(upper.map (· + (k : ℝ))).prod / (lower.map (· + (k : ℝ))).prod|) *
          |z ^ k * pochhammerQuotient upper lower k| := by simp only [abs_mul]; ring
    _ ≤ q * |z ^ k * pochhammerQuotient upper lower k| :=
        mul_le_mul_of_nonneg_right hk (abs_nonneg _)

/-- Inside the open unit disk `|z| < 1`, any balanced `pochhammerQuotient` series weighted by a
polynomially bounded factor `f` is absolutely summable when no lower parameter hits a pole. -/
theorem summable_abs_mul_pochhammerQuotient_of_abs_lt_one {upper lower : List ℝ}
    (hlen : upper.length = lower.length) (hl : ∀ β ∈ lower, ∀ j : ℕ, β + (j : ℝ) ≠ 0)
    {z : ℝ} (hz : |z| < 1) {f : ℕ → ℝ}
    (hf : ∃ C : ℝ, ∃ d : ℕ, ∀ k : ℕ, |f k| ≤ C * ((k : ℝ) + 1) ^ d) :
    Summable fun k : ℕ ↦ |z ^ k * pochhammerQuotient upper lower k * f k| := by
  have hrat : Tendsto (fun k : ℕ ↦
      |z| * |(upper.map (· + (k : ℝ))).prod / (lower.map (· + (k : ℝ))).prod|)
      atTop (𝓝 |z|) := by
    have h1 : Tendsto (fun k : ℕ ↦
        (upper.map (· + (k : ℝ))).prod / (lower.map (· + (k : ℝ))).prod) atTop (𝓝 1) := by
      have hq := (tendsto_list_prod_one_add_div upper).div
        (tendsto_list_prod_one_add_div lower) one_ne_zero
      rw [div_one] at hq
      refine hq.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with k hk
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
      simp only [Pi.div_apply]
      rw [list_prod_add_natCast_eq upper hk, list_prod_add_natCast_eq lower hk, hlen,
        mul_div_mul_left _ _ (pow_ne_zero _ hk0)]
    simpa using (tendsto_const_nhds (x := |z|)).mul h1.abs
  have hstep : ∀ᶠ k in atTop,
      |z ^ (k + 1) * pochhammerQuotient upper lower (k + 1)| ≤
        ((|z| + 1) / 2) * |z ^ k * pochhammerQuotient upper lower k| := by
    filter_upwards [hrat.eventually (ge_mem_nhds (by linarith : |z| < (|z| + 1) / 2))] with k hk
    exact abs_pow_mul_pochhammerQuotient_succ_le (fun β hβ ↦ hl β hβ k) hk
  exact summable_abs_of_eventually_step_ratio_lt (by positivity) (by linarith) hstep hf

/-- Summability without outer `|·|` inside the open unit disk `|z| < 1`. -/
theorem summable_mul_pochhammerQuotient_of_abs_lt_one {upper lower : List ℝ}
    (hlen : upper.length = lower.length) (hl : ∀ β ∈ lower, ∀ j : ℕ, β + (j : ℝ) ≠ 0)
    {z : ℝ} (hz : |z| < 1) {f : ℕ → ℝ}
    (hf : ∃ C : ℝ, ∃ d : ℕ, ∀ k : ℕ, |f k| ≤ C * ((k : ℝ) + 1) ^ d) :
    Summable fun k : ℕ ↦ z ^ k * pochhammerQuotient upper lower k * f k :=
  (summable_abs_mul_pochhammerQuotient_of_abs_lt_one hlen hl hz hf).of_abs

/-- When `upper.length < lower.length` and no lower parameter hits a pole, any polynomially
weighted `pochhammerQuotient` series is absolutely summable at every `z : ℝ`. -/
theorem summable_abs_mul_pochhammerQuotient_of_length_lt {upper lower : List ℝ}
    (hlen : upper.length < lower.length) (hl : ∀ β ∈ lower, ∀ j : ℕ, β + (j : ℝ) ≠ 0)
    (z : ℝ) {f : ℕ → ℝ}
    (hf : ∃ C : ℝ, ∃ d : ℕ, ∀ k : ℕ, |f k| ≤ C * ((k : ℝ) + 1) ^ d) :
    Summable fun k : ℕ ↦ |z ^ k * pochhammerQuotient upper lower k * f k| := by
  obtain ⟨r, hlen_eq⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlen)
  have hrat : Tendsto (fun k : ℕ ↦
      |z| * |(upper.map (· + (k : ℝ))).prod / (lower.map (· + (k : ℝ))).prod|)
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦
        (upper.map (· + (k : ℝ))).prod / (lower.map (· + (k : ℝ))).prod) atTop (𝓝 0) := by
      have hq := (tendsto_list_prod_one_add_div upper).div
        (tendsto_list_prod_one_add_div lower) one_ne_zero
      have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ (r + 1))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          ((tendsto_pow_atTop (Nat.succ_ne_zero r)).comp tendsto_natCast_atTop_atTop)
      have hprod := hinv.mul hq
      rw [zero_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with k hk
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
      simp only [Pi.div_apply]
      rw [list_prod_add_natCast_eq upper hk, list_prod_add_natCast_eq lower hk, hlen_eq,
        show upper.length + 1 + r = upper.length + (r + 1) by omega,
        pow_add (k : ℝ) upper.length (r + 1)]
      field_simp [hk0]
    simpa using (tendsto_const_nhds (x := |z|)).mul h0.abs
  have hstep : ∀ᶠ k in atTop,
      |z ^ (k + 1) * pochhammerQuotient upper lower (k + 1)| ≤
        (1 / 2 : ℝ) * |z ^ k * pochhammerQuotient upper lower k| := by
    filter_upwards [hrat.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
    exact abs_pow_mul_pochhammerQuotient_succ_le (fun β hβ ↦ hl β hβ k) hk
  exact summable_abs_of_eventually_step_ratio_lt (by norm_num) (by norm_num) hstep hf

private lemma isEquivalent_pochhammerQuotient_mul_pow {upper lower : List ℝ} (d : ℕ)
    (hlen : upper.length = lower.length) (hu : ∀ α ∈ upper, ∀ m : ℕ, α + (m : ℝ) ≠ 0)
    (hl : ∀ β ∈ lower, ∀ m : ℕ, β + (m : ℝ) ≠ 0) :
    (fun k : ℕ ↦ pochhammerQuotient upper lower k * ((k : ℝ) + 1) ^ d) ~[atTop]
      fun k : ℕ ↦ ((lower.map Real.Gamma).prod / (upper.map Real.Gamma).prod) *
        (k : ℝ) ^ (upper.sum - lower.sum + (d : ℝ)) := by
  have h1 : (fun k : ℕ ↦ (k : ℝ) + 1) ~[atTop] fun k : ℕ ↦ (k : ℝ) :=
    Asymptotics.IsEquivalent.refl.add_isLittleO
      ((Asymptotics.isLittleO_const_id_atTop (1 : ℝ)).comp_tendsto tendsto_natCast_atTop_atTop)
  have hp : (fun k : ℕ ↦ ((k : ℝ) + 1) ^ d) ~[atTop] fun k : ℕ ↦ (k : ℝ) ^ (d : ℝ) :=
    (h1.pow d).congr_right (Eventually.of_forall fun k ↦ (Real.rpow_natCast (k : ℝ) d).symm)
  refine ((isEquivalent_pochhammerQuotient hlen hu hl).mul hp).congr_right ?_
  filter_upwards [eventually_ne_atTop 0] with k hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  simp only [Pi.mul_apply, mul_assoc, ← Real.rpow_add hk_pos]

private lemma abs_pow_mul_pochhammerQuotient_mul_le {upper lower : List ℝ} {z C : ℝ} {d k : ℕ}
    {f : ℕ → ℝ} (hz : |z| ≤ 1) (hf : |f k| ≤ C * ((k : ℝ) + 1) ^ d) :
    |z ^ k * pochhammerQuotient upper lower k * f k| ≤
      C * |pochhammerQuotient upper lower k * ((k : ℝ) + 1) ^ d| := by
  rw [abs_mul, abs_mul, abs_pow]
  calc |z| ^ k * |pochhammerQuotient upper lower k| * |f k|
      ≤ 1 * |pochhammerQuotient upper lower k| * (C * ((k : ℝ) + 1) ^ d) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg z) hz) (abs_nonneg _))
          hf (abs_nonneg _) (mul_nonneg zero_le_one (abs_nonneg _))
    _ = C * |pochhammerQuotient upper lower k * ((k : ℝ) + 1) ^ d| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 1) ^ d)]; ring

/-- On `|z| ≤ 1`, a balanced `pochhammerQuotient` series weighted by `|f k| ≤ C * (k + 1)^d` is
absolutely summable when `d + 1 < lower.sum - upper.sum` and no lower parameter hits a pole. -/
theorem summable_abs_mul_pochhammerQuotient_of_abs_le_one {upper lower : List ℝ}
    (hlen : upper.length = lower.length) (hl : ∀ β ∈ lower, ∀ j : ℕ, β + (j : ℝ) ≠ 0)
    {z : ℝ} (hz : |z| ≤ 1) {f : ℕ → ℝ} {C : ℝ} {d : ℕ}
    (hf : ∀ k : ℕ, |f k| ≤ C * ((k : ℝ) + 1) ^ d)
    (hexcess : (d : ℝ) + 1 < lower.sum - upper.sum) :
    Summable fun k : ℕ ↦ |z ^ k * pochhammerQuotient upper lower k * f k| := by
  by_cases hu_neg : ∃ α ∈ upper, ∃ m : ℕ, α = -(m : ℝ)
  · obtain ⟨K, hK⟩ := eventually_zero_pochhammerQuotient_of_neg_nat lower hu_neg
    refine summable_of_ne_finset_zero (s := range (K + 1)) fun k hk ↦ ?_
    rw [hK k (by rw [mem_range, not_lt] at hk; omega), mul_zero, zero_mul, abs_zero]
  push Not at hu_neg
  have hu : ∀ α ∈ upper, ∀ m : ℕ, α + (m : ℝ) ≠ 0 := fun α hα m h0 ↦
    hu_neg α hα m (by linear_combination h0)
  set Γc : ℝ := (lower.map Real.Gamma).prod / (upper.map Real.Gamma).prod
  have hrpow_sum : Summable fun k : ℕ ↦ |Γc| * (k : ℝ) ^ (upper.sum - lower.sum + (d : ℝ)) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left |Γc|
  have hmaj : Summable fun k : ℕ ↦ C * |pochhammerQuotient upper lower k * ((k : ℝ) + 1) ^ d| := by
    refine (summable_of_isBigO_nat hrpow_sum ?_).mul_left C
    refine (isEquivalent_pochhammerQuotient_mul_pow d hlen hu hl).isBigO.norm_left.trans
      (Asymptotics.isBigO_of_le atTop fun k ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _),
      abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg k) _))]
  exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun k ↦ abs_pow_mul_pochhammerQuotient_mul_le hz (hf k)) hmaj

/-- At unit argument `z = 1`, a balanced `pochhammerQuotient` series is absolutely summable when no
lower parameter hits a pole and `1 < lower.sum - upper.sum`. -/
theorem summable_abs_pochhammerQuotient {upper lower : List ℝ} (hlen : upper.length = lower.length)
    (hl : ∀ β ∈ lower, ∀ j : ℕ, β + (j : ℝ) ≠ 0) (hexcess : 1 < lower.sum - upper.sum) :
    Summable fun k : ℕ ↦ |pochhammerQuotient upper lower k| := by
  simpa using summable_abs_mul_pochhammerQuotient_of_abs_le_one hlen hl
    (z := 1) (by norm_num) (f := fun _ ↦ 1) (C := 1) (d := 0) (fun _ ↦ by simp)
    (by simpa using hexcess)

/-- Summability without outer `|·|` at `z = 1` when `1 < lower.sum - upper.sum`. -/
theorem summable_pochhammerQuotient {upper lower : List ℝ} (hlen : upper.length = lower.length)
    (hl : ∀ β ∈ lower, ∀ j : ℕ, β + (j : ℝ) ≠ 0) (hexcess : 1 < lower.sum - upper.sum) :
    Summable (pochhammerQuotient upper lower) :=
  (summable_abs_pochhammerQuotient hlen hl hexcess).of_abs

/-- Boundary vanishing on `|z| ≤ 1`: if `upper.length = lower.length`, no lower parameter hits a
pole, `|f k| ≤ C * (k + 1)^d`, and `d < lower.sum - upper.sum`, then
`z^k * pochhammerQuotient upper lower k * f k → 0` as `k → ∞`. -/
theorem tendsto_mul_pochhammerQuotient_zero_of_abs_le_one {upper lower : List ℝ}
    (hlen : upper.length = lower.length) (hl : ∀ β ∈ lower, ∀ j : ℕ, β + (j : ℝ) ≠ 0)
    {z : ℝ} (hz : |z| ≤ 1) {f : ℕ → ℝ} {C : ℝ} {d : ℕ}
    (hf : ∀ k : ℕ, |f k| ≤ C * ((k : ℝ) + 1) ^ d)
    (hexcess : (d : ℝ) < lower.sum - upper.sum) :
    Tendsto (fun k : ℕ ↦ z ^ k * pochhammerQuotient upper lower k * f k) atTop (𝓝 0) := by
  by_cases hu_neg : ∃ α ∈ upper, ∃ m : ℕ, α = -(m : ℝ)
  · obtain ⟨K, hK⟩ := eventually_zero_pochhammerQuotient_of_neg_nat lower hu_neg
    refine tendsto_atTop_of_eventually_const (i₀ := K + 1) fun k hk ↦ ?_
    rw [hK k (by omega), mul_zero, zero_mul]
  push Not at hu_neg
  have hu : ∀ α ∈ upper, ∀ m : ℕ, α + (m : ℝ) ≠ 0 := fun α hα m h0 ↦
    hu_neg α hα m (by linear_combination h0)
  set Γc : ℝ := (lower.map Real.Gamma).prod / (upper.map Real.Gamma).prod
  have hlim_base : Tendsto (fun k : ℕ ↦ pochhammerQuotient upper lower k * ((k : ℝ) + 1) ^ d)
      atTop (𝓝 0) := by
    have hgap : 0 < lower.sum - upper.sum - (d : ℝ) := by linarith
    have hr : Tendsto (fun k : ℕ ↦ Γc * (k : ℝ) ^ (-(lower.sum - upper.sum - (d : ℝ))))
        atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hgap).comp tendsto_natCast_atTop_atTop).const_mul Γc
    refine (isEquivalent_pochhammerQuotient_mul_pow d hlen hu hl).symm.tendsto_nhds
      (hr.congr fun _ ↦ ?_)
    simp only [Γc]; congr 2; ring
  have hlim0 := hlim_base.abs.const_mul C
  rw [abs_zero, mul_zero] at hlim0
  exact squeeze_zero_norm (fun k ↦ by
    rw [Real.norm_eq_abs]; exact abs_pow_mul_pochhammerQuotient_mul_le hz (hf k)) hlim0

private lemma tendsto_natCast_mul_list_prod_sub_one (L : List ℝ) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * ((L.map fun x ↦ 1 + x / (k : ℝ)).prod - 1))
      atTop (𝓝 L.sum) := by
  induction L with
  | nil => simp
  | cons a xs ih =>
    have hlin := ((tendsto_list_prod_one_add_div xs).const_mul a).add ih
    rw [mul_one, ← List.sum_cons] at hlin
    refine hlin.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    simp only [List.map_cons, List.prod_cons]
    field_simp [hk0]; ring

/-- Conditional convergence along ordered partial sums `Finset.range K` for alternating balanced
`pochhammerQuotient` series whenever no lower parameter hits a pole and
`0 < lower.sum - upper.sum`. -/
theorem exists_tendsto_sum_range_neg_one_pow_mul_pochhammerQuotient {upper lower : List ℝ}
    (hlen : upper.length = lower.length) (hl : ∀ β ∈ lower, ∀ j : ℕ, β + (j : ℝ) ≠ 0)
    (hexcess : 0 < lower.sum - upper.sum) :
    ∃ S : ℝ, Tendsto (fun K : ℕ ↦ ∑ k ∈ range K, (-1) ^ k * pochhammerQuotient upper lower k)
      atTop (𝓝 S) := by
  by_cases hu_neg : ∃ α ∈ upper, ∃ m : ℕ, α = -(m : ℝ)
  · obtain ⟨K, hK⟩ := eventually_zero_pochhammerQuotient_of_neg_nat lower hu_neg
    refine ⟨∑ k ∈ range (K + 1), (-1) ^ k * pochhammerQuotient upper lower k,
      tendsto_atTop_of_eventually_const (i₀ := K + 1) fun M hM ↦ ?_⟩
    exact (sum_subset (range_mono hM) fun k _ hkK ↦ by
      rw [hK k (by rw [mem_range, not_lt] at hkK; omega), mul_zero]).symm
  have hc0 : Tendsto (pochhammerQuotient upper lower) atTop (𝓝 0) := by
    simpa using tendsto_mul_pochhammerQuotient_zero_of_abs_le_one hlen hl
      (z := 1) (by norm_num) (f := fun _ ↦ 1) (C := 1) (d := 0) (fun _ ↦ by simp)
      (by simpa using hexcess)
  have hdiff : Tendsto (fun k : ℕ ↦
      (k : ℝ) * ((lower.map fun x ↦ 1 + x / (k : ℝ)).prod -
        (upper.map fun x ↦ 1 + x / (k : ℝ)).prod)) atTop (𝓝 (lower.sum - upper.sum)) :=
    ((tendsto_natCast_mul_list_prod_sub_one lower).sub
      (tendsto_natCast_mul_list_prod_sub_one upper)).congr fun _ ↦ by ring
  have hR : ∀ᶠ k : ℕ in atTop,
      0 ≤ (upper.map (· + (k : ℝ))).prod / (lower.map (· + (k : ℝ))).prod ∧
        (upper.map (· + (k : ℝ))).prod / (lower.map (· + (k : ℝ))).prod ≤ 1 := by
    filter_upwards [eventually_ne_atTop 0,
      (tendsto_list_prod_one_add_div upper).eventually (lt_mem_nhds zero_lt_one),
      (tendsto_list_prod_one_add_div lower).eventually (lt_mem_nhds zero_lt_one),
      hdiff.eventually (lt_mem_nhds hexcess)] with k hk hPu hPl hd
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    rw [list_prod_add_natCast_eq upper hk, list_prod_add_natCast_eq lower hk, hlen,
      mul_div_mul_left _ _ (pow_ne_zero _ hk_pos.ne')]
    exact ⟨div_nonneg hPu.le hPl.le, (div_le_one hPl).mpr (by nlinarith)⟩
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hR
  have htail_zero : Tendsto (fun m : ℕ ↦ pochhammerQuotient upper lower (K₀ + m)) atTop (𝓝 0) :=
    (hc0.comp (tendsto_add_atTop_nat K₀)).congr fun m ↦ by dsimp; rw [add_comm]
  have htail_conv : ∃ L : ℝ, Tendsto (fun M : ℕ ↦
      ∑ m ∈ range M, (-1) ^ m * pochhammerQuotient upper lower (K₀ + m)) atTop (𝓝 L) := by
    rcases le_or_gt 0 (pochhammerQuotient upper lower K₀) with hpos | hneg
    · have hnn : ∀ m : ℕ, 0 ≤ pochhammerQuotient upper lower (K₀ + m) := fun m ↦ by
        induction m with
        | zero => simpa using hpos
        | succ m ih =>
          rw [← add_assoc, pochhammerQuotient_succ]
          exact mul_nonneg ih (hK₀ (K₀ + m) (Nat.le_add_right K₀ m)).1
      exact (antitone_nat_of_succ_le fun m ↦ by
        rw [← add_assoc, pochhammerQuotient_succ]
        exact mul_le_of_le_one_right (hnn m) (hK₀ (K₀ + m) (Nat.le_add_right K₀ m)).2
        ).tendsto_alternating_series_of_tendsto_zero htail_zero
    · have hnp : ∀ m : ℕ, pochhammerQuotient upper lower (K₀ + m) ≤ 0 := fun m ↦ by
        induction m with
        | zero => simpa using hneg.le
        | succ m ih =>
          rw [← add_assoc, pochhammerQuotient_succ]
          exact mul_nonpos_of_nonpos_of_nonneg ih (hK₀ (K₀ + m) (Nat.le_add_right K₀ m)).1
      exact (monotone_nat_of_le_succ fun m ↦ by
        rw [← add_assoc, pochhammerQuotient_succ]
        nlinarith [hnp m, (hK₀ (K₀ + m) (Nat.le_add_right K₀ m)).2]
        ).tendsto_alternating_series_of_tendsto_zero htail_zero
  rcases htail_conv with ⟨L, hL⟩
  refine ⟨(∑ k ∈ range K₀, (-1) ^ k * pochhammerQuotient upper lower k) + (-1) ^ K₀ * L,
    (tendsto_add_atTop_iff_nat K₀).mp ?_⟩
  refine (tendsto_const_nhds.add (hL.const_mul ((-1 : ℝ) ^ K₀))).congr fun M ↦ ?_
  rw [add_comm M K₀, sum_range_add, mul_sum]
  congr 1; refine sum_congr rfl fun m _ ↦ ?_
  rw [pow_add]; ring

/-! ### 5. Wilf–Zeilberger inhomogeneous recurrence and iterated acceleration -/

/-- Finite telescoping sum for a first-order inhomogeneous WZ recurrence over any `CommRing`. -/
theorem wz_inhomogeneous_sum_range {R : Type*} [CommRing R] (p₁ p₂ : R) (F₀ F₁ G : ℕ → R) (N : ℕ)
    (hrec : ∀ k < N, p₁ * F₁ k + p₂ * F₀ k = G (k + 1) - G k) :
    p₁ * (∑ k ∈ range N, F₁ k) + p₂ * (∑ k ∈ range N, F₀ k) = G N - G 0 := by
  rw [mul_sum, mul_sum, ← sum_add_distrib,
    sum_congr rfl fun k hk ↦ hrec k (mem_range.mp hk), sum_range_sub]

/-- **Wilf–Zeilberger single-step inhomogeneous recurrence (ordered partial-sum form)**: applies
both to absolutely summable and to conditionally convergent series along `Finset.range K`. -/
theorem wz_inhomogeneous_step_of_tendsto_sum_range {p₁ p₂ S₀ S₁ : ℝ} {F₀ F₁ G : ℕ → ℝ}
    (hrec : ∀ k : ℕ, p₁ * F₁ k + p₂ * F₀ k = G (k + 1) - G k)
    (hF₀ : Tendsto (fun N : ℕ ↦ ∑ k ∈ range N, F₀ k) atTop (𝓝 S₀))
    (hF₁ : Tendsto (fun N : ℕ ↦ ∑ k ∈ range N, F₁ k) atTop (𝓝 S₁))
    (hG : Tendsto G atTop (𝓝 0)) :
    p₁ * S₁ + p₂ * S₀ = -G 0 := by
  have hpart : Tendsto (fun N : ℕ ↦ p₁ * (∑ k ∈ range N, F₁ k) + p₂ * (∑ k ∈ range N, F₀ k))
      atTop (𝓝 (p₁ * S₁ + p₂ * S₀)) := (hF₁.const_mul p₁).add (hF₀.const_mul p₂)
  have htele : Tendsto (fun N : ℕ ↦ G N - G 0) atTop (𝓝 (-G 0)) := by
    simpa using hG.sub_const (G 0)
  exact tendsto_nhds_unique hpart
    (htele.congr fun N ↦ (wz_inhomogeneous_sum_range p₁ p₂ F₀ F₁ G N fun k _ ↦ hrec k).symm)

/-- Solved-for-`S₀` form of `wz_inhomogeneous_step_of_tendsto_sum_range` when `p₂ ≠ 0`. -/
theorem wz_inhomogeneous_div_of_tendsto_sum_range {p₁ p₂ S₀ S₁ : ℝ} {F₀ F₁ G : ℕ → ℝ}
    (hrec : ∀ k : ℕ, p₁ * F₁ k + p₂ * F₀ k = G (k + 1) - G k)
    (hF₀ : Tendsto (fun N : ℕ ↦ ∑ k ∈ range N, F₀ k) atTop (𝓝 S₀))
    (hF₁ : Tendsto (fun N : ℕ ↦ ∑ k ∈ range N, F₁ k) atTop (𝓝 S₁))
    (hG : Tendsto G atTop (𝓝 0)) (hp₂ : p₂ ≠ 0) :
    S₀ = -G 0 / p₂ + (-p₁ / p₂) * S₁ := by
  have hstep := wz_inhomogeneous_step_of_tendsto_sum_range hrec hF₀ hF₁ hG
  field_simp [hp₂]; linarith

/-- **Wilf–Zeilberger single-step inhomogeneous recurrence (`tsum` form)**: if
`p₁ * F₁ k + p₂ * F₀ k = G (k + 1) - G k` for all `k : ℕ`, both `F₀` and `F₁` are summable, and
`G k → 0` as `k → ∞`, then `p₁ * ∑' k, F₁ k + p₂ * ∑' k, F₀ k = -G 0`. -/
theorem wz_inhomogeneous_step {p₁ p₂ : ℝ} {F₀ F₁ G : ℕ → ℝ}
    (hrec : ∀ k : ℕ, p₁ * F₁ k + p₂ * F₀ k = G (k + 1) - G k)
    (hF₀ : Summable F₀) (hF₁ : Summable F₁) (hG : Tendsto G atTop (𝓝 0)) :
    p₁ * (∑' k, F₁ k) + p₂ * (∑' k, F₀ k) = -G 0 :=
  wz_inhomogeneous_step_of_tendsto_sum_range hrec hF₀.hasSum.tendsto_sum_nat
    hF₁.hasSum.tendsto_sum_nat hG

/-- Solved-for-`F₀` form of `wz_inhomogeneous_step` when `p₂ ≠ 0`. -/
theorem wz_inhomogeneous_div {p₁ p₂ : ℝ} {F₀ F₁ G : ℕ → ℝ}
    (hrec : ∀ k : ℕ, p₁ * F₁ k + p₂ * F₀ k = G (k + 1) - G k)
    (hF₀ : Summable F₀) (hF₁ : Summable F₁) (hG : Tendsto G atTop (𝓝 0)) (hp₂ : p₂ ≠ 0) :
    (∑' k, F₀ k) = -G 0 / p₂ + (-p₁ / p₂) * (∑' k, F₁ k) :=
  wz_inhomogeneous_div_of_tendsto_sum_range hrec hF₀.hasSum.tendsto_sum_nat
    hF₁.hasSum.tendsto_sum_nat hG hp₂

/-- Finite `M`-step expansion of a two-term recurrence `calF j = g₁ j + g₂ j * calF (j + 1)`. -/
theorem wz_iterated_sum_range {R : Type*} [CommRing R] (calF g₁ g₂ : ℕ → R) (M : ℕ)
    (hrec : ∀ j < M, calF j = g₁ j + g₂ j * calF (j + 1)) :
    calF 0 = (∑ j ∈ range M, (∏ i ∈ range j, g₂ i) * g₁ j) +
      (∏ i ∈ range M, g₂ i) * calF M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [ih fun j hj ↦ hrec j (Nat.lt_succ_of_lt hj), hrec M (Nat.lt_succ_self M),
      sum_range_succ, prod_range_succ]
    ring

/-- Partial sums of `(∏ i ∈ range j, g₂ i) * g₁ j` converge to `calF 0` when the remainder
`(∏ i ∈ range M, g₂ i) * calF M` tends to `0`. -/
theorem tendsto_sum_range_wz_acceleration {calF g₁ g₂ : ℕ → ℝ}
    (hrec : ∀ j : ℕ, calF j = g₁ j + g₂ j * calF (j + 1))
    (hrem : Tendsto (fun M : ℕ ↦ (∏ i ∈ range M, g₂ i) * calF M) atTop (𝓝 0)) :
    Tendsto (fun M : ℕ ↦ ∑ j ∈ range M, (∏ i ∈ range j, g₂ i) * g₁ j) atTop (𝓝 (calF 0)) := by
  have hlim : Tendsto (fun M : ℕ ↦ calF 0 - (∏ i ∈ range M, g₂ i) * calF M) atTop (𝓝 (calF 0)) := by
    simpa using tendsto_const_nhds.sub hrem
  refine hlim.congr fun M ↦ ?_
  have hM := wz_iterated_sum_range calF g₁ g₂ M fun j _ ↦ hrec j
  linarith

/-- **Wilf–Zeilberger iterated series acceleration (`HasSum` form)**. -/
theorem hasSum_wz_acceleration {calF g₁ g₂ : ℕ → ℝ}
    (hrec : ∀ j : ℕ, calF j = g₁ j + g₂ j * calF (j + 1))
    (hrem : Tendsto (fun M : ℕ ↦ (∏ i ∈ range M, g₂ i) * calF M) atTop (𝓝 0))
    (hsum : Summable fun j : ℕ ↦ (∏ i ∈ range j, g₂ i) * g₁ j) :
    HasSum (fun j : ℕ ↦ (∏ i ∈ range j, g₂ i) * g₁ j) (calF 0) :=
  hsum.hasSum_iff_tendsto_nat.mpr (tendsto_sum_range_wz_acceleration hrec hrem)

/-- `tsum` corollary of `hasSum_wz_acceleration`. -/
theorem wz_acceleration_tsum {calF g₁ g₂ : ℕ → ℝ}
    (hrec : ∀ j : ℕ, calF j = g₁ j + g₂ j * calF (j + 1))
    (hrem : Tendsto (fun M : ℕ ↦ (∏ i ∈ range M, g₂ i) * calF M) atTop (𝓝 0))
    (hsum : Summable fun j : ℕ ↦ (∏ i ∈ range j, g₂ i) * g₁ j) :
    (∑' j : ℕ, (∏ i ∈ range j, g₂ i) * g₁ j) = calF 0 :=
  (hasSum_wz_acceleration hrec hrem hsum).tsum_eq

/-- If the WZ remainder sequence is summable, both remainder vanishing and summability of the
accelerated series follow automatically. -/
theorem hasSum_wz_acceleration_of_summable_rem {calF g₁ g₂ : ℕ → ℝ}
    (hrec : ∀ j : ℕ, calF j = g₁ j + g₂ j * calF (j + 1))
    (hrem : Summable fun M : ℕ ↦ (∏ i ∈ range M, g₂ i) * calF M) :
    HasSum (fun j : ℕ ↦ (∏ i ∈ range j, g₂ i) * g₁ j) (calF 0) := by
  have hshift : Summable fun M : ℕ ↦ (∏ i ∈ range (M + 1), g₂ i) * calF (M + 1) :=
    (summable_nat_add_iff 1).mpr hrem
  have hsum : Summable fun j : ℕ ↦ (∏ i ∈ range j, g₂ i) * g₁ j := by
    refine (hrem.sub hshift).congr fun j ↦ ?_
    change (∏ i ∈ range j, g₂ i) * calF j - (∏ i ∈ range (j + 1), g₂ i) * calF (j + 1) = _
    rw [prod_range_succ, hrec j]; ring
  exact hasSum_wz_acceleration hrec hrem.tendsto_atTop_zero hsum

/-- Geometric-polynomial summability of `(∏ i ∈ range M, a i) * normF M` when `|a i| ≤ q < 1`
eventually and `normF M` is eventually polynomially bounded. -/
theorem summable_abs_prod_mul_of_eventually_ratio_lt_one {a normF : ℕ → ℝ}
    (ha : ∃ q < (1 : ℝ), 0 ≤ q ∧ ∀ᶠ i in atTop, |a i| ≤ q)
    (hF : ∃ C : ℝ, ∃ d : ℕ, ∀ᶠ M in atTop, |normF M| ≤ C * ((M : ℝ) + 1) ^ d) :
    Summable fun M : ℕ ↦ |(∏ i ∈ range M, a i) * normF M| := by
  rcases ha with ⟨q, hq1, hq0, ha'⟩
  rcases hF with ⟨C, d, hF'⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ha'.and hF')
  have hprod_le : ∀ k : ℕ, |∏ j ∈ range k, a (N + j)| ≤ q ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [prod_range_succ, abs_mul, pow_succ]
      exact mul_le_mul ih (hN (N + k) (Nat.le_add_right N k)).1 (abs_nonneg _) (pow_nonneg hq0 k)
  suffices htail : Summable fun k : ℕ ↦ |(∏ i ∈ range (N + k), a i) * normF (N + k)| from
    (summable_nat_add_iff N).mp (by simpa [add_comm N] using htail)
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
    ((summable_pow_add_const_mul_geometric hq0 hq1 N d).mul_left (|∏ i ∈ range N, a i| * C))
  rw [prod_range_add, abs_mul, abs_mul]
  calc |∏ i ∈ range N, a i| * |∏ j ∈ range k, a (N + j)| * |normF (N + k)|
      ≤ |∏ i ∈ range N, a i| * q ^ k * (C * (((N + k : ℕ) : ℝ) + 1) ^ d) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hprod_le k) (abs_nonneg _))
          (hN (N + k) (Nat.le_add_right N k)).2 (abs_nonneg _) (by positivity)
    _ = (|∏ i ∈ range N, a i| * C) * ((((N + k : ℕ) : ℝ) + 1) ^ d * q ^ k) := by ring

/-- Geometric-polynomial remainder vanishing: if `|a i| ≤ q < 1` eventually and `normF M` grows at
most polynomially, then `(∏ i ∈ range M, a i) * normF M → 0` as `M → ∞`. -/
theorem tendsto_prod_mul_zero_of_eventually_ratio_lt_one {a normF : ℕ → ℝ}
    (ha : ∃ q < (1 : ℝ), 0 ≤ q ∧ ∀ᶠ i in atTop, |a i| ≤ q)
    (hF : ∃ C : ℝ, ∃ d : ℕ, ∀ᶠ M in atTop, |normF M| ≤ C * ((M : ℝ) + 1) ^ d) :
    Tendsto (fun M : ℕ ↦ (∏ i ∈ range M, a i) * normF M) atTop (𝓝 0) :=
  (summable_abs_prod_mul_of_eventually_ratio_lt_one ha hF).of_abs.tendsto_atTop_zero

/-- **Gauge-normalized WZ acceleration (`HasSum` form)** via an eventually nonzero normalizing
sequence `F₀ : ℕ → ℝ`. -/
theorem hasSum_wz_acceleration_of_gauge_ratio_lt_one {calF g₁ g₂ F₀ : ℕ → ℝ}
    (hrec : ∀ j : ℕ, calF j = g₁ j + g₂ j * calF (j + 1))
    (hF₀ : ∀ᶠ i in atTop, F₀ i ≠ 0)
    (hratio : ∃ q < (1 : ℝ), 0 ≤ q ∧ ∀ᶠ i in atTop, |g₂ i * (F₀ (i + 1) / F₀ i)| ≤ q)
    (hbound : ∃ C : ℝ, ∃ d : ℕ, ∀ᶠ M in atTop, |calF M / F₀ M| ≤ C * ((M : ℝ) + 1) ^ d) :
    HasSum (fun j : ℕ ↦ (∏ i ∈ range j, g₂ i) * g₁ j) (calF 0) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hF₀
  set a : ℕ → ℝ := fun k ↦ g₂ (N₀ + k) * (F₀ (N₀ + k + 1) / F₀ (N₀ + k))
  set normF : ℕ → ℝ := fun k ↦ calF (N₀ + k) / F₀ (N₀ + k)
  have ha : ∃ q < (1 : ℝ), 0 ≤ q ∧ ∀ᶠ k in atTop, |a k| ≤ q := by
    rcases hratio with ⟨q, hq1, hq0, hq⟩
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hq
    exact ⟨q, hq1, hq0, eventually_atTop.mpr ⟨N₁, fun k hk ↦ hN₁ (N₀ + k) (by omega)⟩⟩
  have hF : ∃ C : ℝ, ∃ d : ℕ, ∀ᶠ k in atTop, |normF k| ≤ C * ((k : ℝ) + 1) ^ d := by
    rcases hbound with ⟨C, d, hC⟩
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hC
    have hC0 : 0 ≤ C :=
      nonneg_of_mul_nonneg_left ((abs_nonneg (calF N₂ / F₀ N₂)).trans (hN₂ N₂ le_rfl))
        (by positivity : (0 : ℝ) < ((N₂ : ℝ) + 1) ^ d)
    refine ⟨C * ((N₀ : ℝ) + 1) ^ d, d, eventually_atTop.mpr ⟨N₂, fun k hk ↦ ?_⟩⟩
    refine (hN₂ (N₀ + k) (by omega)).trans ?_
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity)
        (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) N₀, Nat.cast_nonneg (α := ℝ) k]) d) hC0
  have htele : ∀ k : ℕ, (∏ i ∈ range (N₀ + k), g₂ i) * F₀ (N₀ + k) =
      ((∏ i ∈ range N₀, g₂ i) * F₀ N₀) * ∏ j ∈ range k, a j := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hne : F₀ (N₀ + k) ≠ 0 := hN₀ (N₀ + k) (Nat.le_add_right N₀ k)
      have hstep : g₂ (N₀ + k) * F₀ (N₀ + k + 1) = F₀ (N₀ + k) * a k := by
        simp only [a]; field_simp [hne]
      rw [← add_assoc, prod_range_succ, prod_range_succ, mul_assoc, hstep, ← mul_assoc, ih,
        mul_assoc]
  have hrem_tail : Summable fun k : ℕ ↦ (∏ i ∈ range (N₀ + k), g₂ i) * calF (N₀ + k) := by
    refine (((summable_abs_prod_mul_of_eventually_ratio_lt_one ha hF).of_abs).mul_left
      ((∏ i ∈ range N₀, g₂ i) * F₀ N₀)).congr fun k ↦ ?_
    have hne : F₀ (N₀ + k) ≠ 0 := hN₀ (N₀ + k) (Nat.le_add_right N₀ k)
    calc ((∏ i ∈ range N₀, g₂ i) * F₀ N₀) * ((∏ j ∈ range k, a j) * normF k)
        = ((∏ i ∈ range (N₀ + k), g₂ i) * F₀ (N₀ + k)) * (calF (N₀ + k) / F₀ (N₀ + k)) := by
            rw [← mul_assoc, ← htele k]
      _ = (∏ i ∈ range (N₀ + k), g₂ i) * calF (N₀ + k) := by
            rw [mul_assoc, mul_div_cancel₀ _ hne]
  exact hasSum_wz_acceleration_of_summable_rem hrec
    ((summable_nat_add_iff N₀).mp (by simpa [add_comm N₀] using hrem_tail))

/-- `tsum` corollary of `hasSum_wz_acceleration_of_gauge_ratio_lt_one`. -/
theorem wz_acceleration_tsum_of_gauge_ratio_lt_one {calF g₁ g₂ F₀ : ℕ → ℝ}
    (hrec : ∀ j : ℕ, calF j = g₁ j + g₂ j * calF (j + 1))
    (hF₀ : ∀ᶠ i in atTop, F₀ i ≠ 0)
    (hratio : ∃ q < (1 : ℝ), 0 ≤ q ∧ ∀ᶠ i in atTop, |g₂ i * (F₀ (i + 1) / F₀ i)| ≤ q)
    (hbound : ∃ C : ℝ, ∃ d : ℕ, ∀ᶠ M in atTop, |calF M / F₀ M| ≤ C * ((M : ℝ) + 1) ^ d) :
    (∑' j : ℕ, (∏ i ∈ range j, g₂ i) * g₁ j) = calF 0 :=
  (hasSum_wz_acceleration_of_gauge_ratio_lt_one hrec hF₀ hratio hbound).tsum_eq

/-! ### 6. Concrete benchmarks and hypothesis-sharpness witnesses -/

/-- Classic rational telescoping series `∑_{k ≥ 0} 1 / ((k + 1)(k + 2)) = 1`. -/
theorem hasSum_inv_natCast_add_one_mul_add_two :
    HasSum (fun k : ℕ ↦ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) 1 :=
  hasSum_inv_natCast_add_one_mul_add_two_aux

/-- Chu-style benchmark `∑_{k ≥ 0} [1, 1; 1, 3]_k = 2` proved via `wz_inhomogeneous_step`. -/
theorem hasSum_pochhammerQuotient_one_one_one_three :
    HasSum (pochhammerQuotient [(1 : ℝ), 1] [1, 3]) 2 := by
  have hterm : ∀ k : ℕ, pochhammerQuotient [(1 : ℝ), 1] [1, 3] k =
      2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := fun k ↦ by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pochhammerQuotient_succ, ih]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      have hk3 : (3 : ℝ) + (k : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hk1, hk2, hk3]; ring
  have hsum : Summable (pochhammerQuotient [(1 : ℝ), 1] [1, 3]) :=
    summable_pochhammerQuotient rfl
      (by
        intro β hβ j
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hβ
        rcases hβ with rfl | rfl <;> positivity)
      (by norm_num)
  have hG : Tendsto (fun k : ℕ ↦ -2 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (-2)
    rw [mul_zero] at h0
    exact h0.congr fun k ↦ by ring
  have htsum := wz_inhomogeneous_step (p₁ := 0) (p₂ := 1)
    (F₁ := fun _ ↦ 0) (F₀ := pochhammerQuotient [(1 : ℝ), 1] [1, 3])
    (G := fun k : ℕ ↦ -2 / ((k : ℝ) + 1))
    (fun k ↦ by
      rw [zero_mul, zero_add, one_mul, hterm k]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hk2 : ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk1, hk2]; push_cast; ring)
    hsum summable_zero hG
  simp only [zero_mul, zero_add, one_mul, Nat.cast_zero, div_one, neg_neg] at htsum
  exact htsum ▸ hsum.hasSum

/-- Sharpness of `1 < lower.sum - upper.sum` in `summable_abs_pochhammerQuotient`: at `upper = [1]`
and `lower = [2]`, `lower.sum - upper.sum = 1` and `pochhammerQuotient [1] [2]` diverges. -/
theorem not_summable_pochhammerQuotient_one_two :
    ¬ Summable (pochhammerQuotient [(1 : ℝ)] [2]) := by
  have hterm : pochhammerQuotient [(1 : ℝ)] [2] = fun k : ℕ ↦ 1 / ((k : ℝ) + 1) := by
    ext k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pochhammerQuotient_succ, ih]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hk2 : (2 : ℝ) + (k : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hk1, hk2]; ring
  rw [hterm]
  intro hs
  exact Real.not_summable_natCast_inv
    ((summable_nat_add_iff 1).mp (hs.congr fun k ↦ by push_cast; simp [one_div]))

/-- Hypothesis-sharpness witness for `wz_inhomogeneous_step` when `Tendsto G atTop (𝓝 0)` is
omitted. -/
theorem exists_wz_inhomogeneous_step_counterexample :
    ∃ (p₁ p₂ : ℝ) (F₀ F₁ G : ℕ → ℝ),
      (∀ k : ℕ, p₁ * F₁ k + p₂ * F₀ k = G (k + 1) - G k) ∧
      Summable F₀ ∧ Summable F₁ ∧
      p₁ * (∑' k, F₁ k) + p₂ * (∑' k, F₀ k) ≠ -G 0 :=
  ⟨1, 1, 0, 0, fun _ ↦ 1, fun _ ↦ by simp, summable_zero, summable_zero, by simp⟩

end PaperLib.Hypergeometric
