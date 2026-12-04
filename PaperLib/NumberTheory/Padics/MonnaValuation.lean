module

public import Mathlib.Algebra.Order.AddGroupWithTop
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Padics.PadicVal.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.NumberTheory.Padics.Complex.Basic
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Complex $p$-adic Valuation and Monna Weight

This module develops the real-valued $p$-adic valuation on $\mathbb{C}_p$ and the rational
Monna weight function on $\mathbb{N}$ under standard Lean axioms:

1. **Complex $p$-adic valuation (`Padic.complexVal`)**: the additive valuation
   $v_p : \mathbb{C}_p \to \mathbb{R} \cup \{\infty\}$ normalized by $v_p(p) = 1$,
   $v_p(0) = \infty$, and $v_p(z) = -\log \|z\| / \log p$ for $z \ne 0$, together with
   sublevel characterizations, multiplicativity, finite-product additivity, strong ultrametric
   inequalities, and nonnegativity on $\mathcal{O}_{\mathbb{C}_p}$.
2. **Quadratic period parameter and Monna weight (`Padic.quadPeriodParam`,
   `Padic.monnaWeight`)**: the rational parameter $u_p = p / (p^2 - 1)$ and the Monna weight
   $w_p(n) = u_p \sum_{i \ge 0} n_i p^{-i}$ for $n = \sum_{i \ge 0} n_i p^i$ ($0 \le n_i < p$),
   with base-$p$ scaling laws, digit expansion formulas, strict upper bounds, predecessor
   jump identity, and subadditivity.

## Main declarations

* `Padic.complexVal`, `Padic.complexVal_def`, `Padic.complexVal_zero`,
  `Padic.complexVal_of_ne_zero`, `Padic.complexVal_eq_top_iff`, `Padic.complexVal_ne_top_iff`,
  `Padic.complexVal_one`, `Padic.complexVal_natCast_self`, `Padic.coe_le_complexVal_iff`,
  `Padic.coe_lt_complexVal_iff`, `Padic.complexVal_eq_coe_iff`, `Padic.complexVal_mul`,
  `Padic.complexVal_div`, `Padic.complexVal_pow`, `Padic.complexVal_zpow`,
  `Padic.complexVal_natCast`, `Padic.complexVal_prod`, `Padic.min_le_complexVal_add`,
  `Padic.le_complexVal_sum`, `Padic.complexVal_add_eq_left_of_lt`,
  `Padic.complexVal_add_eq_right_of_lt`, `Padic.complexVal_sum_eq_of_lt`,
  `Padic.zero_le_complexVal_of_mem_int`: real-valued $p$-adic valuation on $\mathbb{C}_p$.
* `Padic.quadPeriodParam`, `Padic.quadPeriodParam_def`, `Padic.quadPeriodParam_pos`,
  `Padic.quadPeriodParam_lt_one`, `Padic.mul_sq_sub_one_quadPeriodParam`: quadratic period
  parameter $u_p = p / (p^2 - 1)$.
* `Padic.monnaWeight`, `Padic.monnaWeight_zero`, `Padic.monnaWeight_of_pos`,
  `Padic.monnaWeight_one`, `Padic.monnaWeight_mul_prime`, `Padic.monnaWeight_mul_prime_right`,
  `Padic.monnaWeight_mul_pow_add`, `Padic.monnaWeight_mul_sq_pow`, `Padic.monnaWeight_of_lt_sq`,
  `Padic.monnaWeight_eq_sum_digits`, `Padic.monnaWeight_nonneg`, `Padic.monnaWeight_pos_iff`,
  `Padic.monnaWeight_lt_sq_div_sq_sub_one`, `Padic.monnaWeight_lt_sq`,
  `Padic.monnaWeight_sub_one_sub`, `Padic.monnaWeight_add_le`, `Padic.monnaWeight_sum_le`:
  Monna weight function on $\mathbb{N}$ and its algebraic and metric properties.
-/

public section

namespace Padic

/-! ### 1. Complex `p`-adic valuation -/

section ComplexVal

variable (p : ℕ) [Fact p.Prime]

/-- The real-valued `p`-adic valuation `v_p : ℂ_[p] → WithTop ℝ` normalized by `v_p(p) = 1`. -/
@[expose] noncomputable def complexVal (z : ℂ_[p]) : WithTop ℝ :=
  let _ := Classical.propDecidable (z = 0)
  if z = 0 then ⊤ else ((-(Real.log ‖z‖ / Real.log p) : ℝ) : WithTop ℝ)

/-- Definitional unfolding of `Padic.complexVal`. -/
theorem complexVal_def (z : ℂ_[p]) :
    complexVal p z =
      let _ := Classical.propDecidable (z = 0)
      if z = 0 then ⊤ else ((-(Real.log ‖z‖ / Real.log p) : ℝ) : WithTop ℝ) := rfl

private lemma log_prime_pos : 0 < Real.log (p : ℝ) :=
  Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)

private lemma prime_pos_real : (0 : ℝ) < (p : ℝ) := by
  exact_mod_cast (Fact.out : p.Prime).pos

/-- The valuation of `0` in `ℂ_[p]` is `⊤`. -/
@[simp, grind =]
theorem complexVal_zero : complexVal p (0 : ℂ_[p]) = ⊤ := by
  classical
  rw [complexVal_def]; exact ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)

/-- For `z ≠ 0`, `complexVal p z = -(Real.log ‖z‖ / Real.log p)`. -/
theorem complexVal_of_ne_zero {z : ℂ_[p]} (hz : z ≠ 0) :
    complexVal p z = ((-(Real.log ‖z‖ / Real.log p) : ℝ) : WithTop ℝ) := by
  classical
  rw [complexVal_def]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hz h)

/-- `complexVal p z = ⊤ ↔ z = 0`. -/
@[simp]
theorem complexVal_eq_top_iff (z : ℂ_[p]) : complexVal p z = ⊤ ↔ z = 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [complexVal_of_ne_zero p hz]; simp [hz, WithTop.coe_ne_top]

/-- `complexVal p z ≠ ⊤ ↔ z ≠ 0`. -/
theorem complexVal_ne_top_iff (z : ℂ_[p]) : complexVal p z ≠ ⊤ ↔ z ≠ 0 :=
  (complexVal_eq_top_iff p z).not

/-- The valuation of `1` in `ℂ_[p]` is `0`. -/
@[simp, grind =]
theorem complexVal_one : complexVal p (1 : ℂ_[p]) = 0 := by
  rw [complexVal_of_ne_zero p (one_ne_zero : (1 : ℂ_[p]) ≠ 0), norm_one, Real.log_one,
    zero_div, neg_zero, WithTop.coe_zero]

/-- Normalization: `complexVal p (p : ℂ_[p]) = 1`. -/
@[simp, grind =]
theorem complexVal_natCast_self : complexVal p (p : ℂ_[p]) = 1 := by
  have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [complexVal_of_ne_zero p hp_ne, PadicComplex.norm_p, Real.log_inv, neg_div,
    neg_neg, div_self (log_prime_pos p).ne', WithTop.coe_one]

/-- `(r : WithTop ℝ) ≤ complexVal p z ↔ ‖z‖ ≤ (p : ℝ) ^ (-r)`. -/
theorem coe_le_complexVal_iff (z : ℂ_[p]) (r : ℝ) :
    (r : WithTop ℝ) ≤ complexVal p z ↔ ‖z‖ ≤ (p : ℝ) ^ (-r) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [(Real.rpow_pos_of_pos (prime_pos_real p) (-r)).le]
  · rw [complexVal_of_ne_zero p hz, WithTop.coe_le_coe,
      Real.rpow_def_of_pos (prime_pos_real p), ← Real.log_le_iff_le_exp (norm_pos_iff.2 hz),
      le_neg, div_le_iff₀ (log_prime_pos p), mul_comm]

/-- `(r : WithTop ℝ) < complexVal p z ↔ ‖z‖ < (p : ℝ) ^ (-r)`. -/
theorem coe_lt_complexVal_iff (z : ℂ_[p]) (r : ℝ) :
    (r : WithTop ℝ) < complexVal p z ↔ ‖z‖ < (p : ℝ) ^ (-r) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [Real.rpow_pos_of_pos (prime_pos_real p) (-r)]
  · rw [complexVal_of_ne_zero p hz, WithTop.coe_lt_coe,
      Real.rpow_def_of_pos (prime_pos_real p), ← Real.log_lt_iff_lt_exp (norm_pos_iff.2 hz),
      lt_neg, div_lt_iff₀ (log_prime_pos p), mul_comm]

/-- `complexVal p z = (r : WithTop ℝ) ↔ ‖z‖ = (p : ℝ) ^ (-r)`. -/
theorem complexVal_eq_coe_iff (z : ℂ_[p]) (r : ℝ) :
    complexVal p z = (r : WithTop ℝ) ↔ ‖z‖ = (p : ℝ) ^ (-r) := by
  rw [le_antisymm_iff, coe_le_complexVal_iff, ← not_lt, coe_lt_complexVal_iff, not_lt,
    le_antisymm_iff, and_comm]

/-- Additivity under multiplication: `v_p(x * y) = v_p(x) + v_p(y)`. -/
theorem complexVal_mul (x y : ℂ_[p]) :
    complexVal p (x * y) = complexVal p x + complexVal p y := by
  rcases eq_or_ne x 0 with rfl | hx; · simp
  rcases eq_or_ne y 0 with rfl | hy; · simp
  rw [complexVal_of_ne_zero p (mul_ne_zero hx hy), complexVal_of_ne_zero p hx,
    complexVal_of_ne_zero p hy, ← WithTop.coe_add]
  refine congrArg ((↑) : ℝ → WithTop ℝ) ?_
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 hx) (norm_ne_zero_iff.2 hy)]; ring

/-- Subtraction under division: `v_p(x / y) = v_p(x) - v_p(y)`. -/
theorem complexVal_div (x y : ℂ_[p]) :
    complexVal p (x / y) = complexVal p x - complexVal p y := by
  rcases eq_or_ne y 0 with rfl | hy; · simp
  rcases eq_or_ne x 0 with rfl | hx; · simp
  rw [complexVal_of_ne_zero p (div_ne_zero hx hy), complexVal_of_ne_zero p hx,
    complexVal_of_ne_zero p hy]
  refine congrArg ((↑) : ℝ → WithTop ℝ) ?_
  rw [norm_div, Real.log_div (norm_ne_zero_iff.2 hx) (norm_ne_zero_iff.2 hy)]; ring

/-- Natural-power scaling: `v_p(x ^ n) = n * v_p(x)`. -/
@[simp]
theorem complexVal_pow (x : ℂ_[p]) (n : ℕ) :
    complexVal p (x ^ n) = (n : WithTop ℝ) * complexVal p x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [zero_pow hn, complexVal_zero, WithTop.mul_top (Nat.cast_ne_zero.2 hn)]
  · rw [complexVal_of_ne_zero p (pow_ne_zero n hx), complexVal_of_ne_zero p hx]
    norm_cast; rw [norm_pow, Real.log_pow]; ring

/-- Integer-power scaling: `v_p(x ^ z) = z * v_p(x)`. -/
@[simp]
theorem complexVal_zpow (x : ℂ_[p]) (z : ℤ) :
    complexVal p (x ^ z) = ((z : ℝ) : WithTop ℝ) * complexVal p x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rcases eq_or_ne z 0 with rfl | hz
    · simp
    · rw [zero_zpow z hz, complexVal_zero, WithTop.mul_top]; exact_mod_cast hz
  · rw [complexVal_of_ne_zero p (zpow_ne_zero z hx), complexVal_of_ne_zero p hx]
    norm_cast; rw [norm_zpow, Real.log_zpow]; ring

/-- Compatibility with `padicValNat`: for `n ≠ 0`, `v_p((n : ℂ_[p])) = padicValNat p n`. -/
@[simp]
theorem complexVal_natCast {n : ℕ} (hn : n ≠ 0) :
    complexVal p (n : ℂ_[p]) = ((padicValNat p n : ℝ) : WithTop ℝ) := by
  rw [complexVal_eq_coe_iff, TauCeti.norm_natCast_eq_norm_padic (p := p) (K := ℂ_[p]) n,
    Padic.norm_natCast_eq_zpow hn, ← Real.rpow_intCast]; simp

/-- Finite-product additivity: `v_p(∏ i ∈ s, f i) = ∑ i ∈ s, v_p(f i)`. -/
theorem complexVal_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ_[p]) :
    complexVal p (∏ i ∈ s, f i) = ∑ i ∈ s, complexVal p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, complexVal_mul, ih]

/-- Ultrametric inequality: `min (v_p(x)) (v_p(y)) ≤ v_p(x + y)`. -/
theorem min_le_complexVal_add (x y : ℂ_[p]) :
    min (complexVal p x) (complexVal p y) ≤ complexVal p (x + y) := by
  rcases eq_or_ne x 0 with rfl | hx; · simp
  rcases eq_or_ne y 0 with rfl | hy; · simp
  obtain ⟨vx, hvx⟩ : ∃ vx : ℝ, complexVal p x = vx := ⟨_, complexVal_of_ne_zero p hx⟩
  obtain ⟨vy, hvy⟩ : ∃ vy : ℝ, complexVal p y = vy := ⟨_, complexVal_of_ne_zero p hy⟩
  rw [hvx, hvy, ← WithTop.coe_min, coe_le_complexVal_iff]
  have hnx : ‖x‖ = (p : ℝ) ^ (-vx) := (complexVal_eq_coe_iff p x vx).1 hvx
  have hny : ‖y‖ = (p : ℝ) ^ (-vy) := (complexVal_eq_coe_iff p y vy).1 hvy
  refine (PadicComplex.isNonarchimedean p x y).trans ?_; rw [hnx, hny, max_le_iff]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  exact ⟨Real.rpow_le_rpow_of_exponent_le hp1 (neg_le_neg (min_le_left _ _)),
    Real.rpow_le_rpow_of_exponent_le hp1 (neg_le_neg (min_le_right _ _))⟩

/-- Lower bound for finite sums: if `r ≤ v_p(f i)` for all `i ∈ s`, then `r ≤ v_p(∑ i ∈ s, f i)`. -/
theorem le_complexVal_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ_[p]) (r : WithTop ℝ)
    (h : ∀ i ∈ s, r ≤ complexVal p (f i)) :
    r ≤ complexVal p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.sum_insert ha]
    exact (le_min (h a (Finset.mem_insert_self a s'))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))).trans (min_le_complexVal_add p _ _)

/-- Strict ultrametric equality on the left: if `v_p(x) < v_p(y)`, then `v_p(x + y) = v_p(x)`. -/
theorem complexVal_add_eq_left_of_lt {x y : ℂ_[p]}
    (h : complexVal p x < complexVal p y) :
    complexVal p (x + y) = complexVal p x := by
  have hx : x ≠ 0 := by rintro rfl; rw [complexVal_zero] at h; exact not_top_lt h
  obtain ⟨vx, hvx⟩ : ∃ vx : ℝ, complexVal p x = vx := ⟨_, complexVal_of_ne_zero p hx⟩
  rw [hvx] at h ⊢; rw [coe_lt_complexVal_iff] at h
  have hnx : ‖x‖ = (p : ℝ) ^ (-vx) := (complexVal_eq_coe_iff p x vx).1 hvx
  have hny_lt : ‖y‖ < ‖x‖ := h.trans_eq hnx.symm
  have hnorm_eq : ‖x + y‖ = ‖x‖ := by
    refine le_antisymm ((PadicComplex.isNonarchimedean p x y).trans (max_le le_rfl hny_lt.le)) ?_
    have hle := PadicComplex.isNonarchimedean p (x + y) (-y)
    rw [add_neg_cancel_right, norm_neg] at hle
    exact (le_max_iff.1 hle).resolve_right (fun h2 ↦ absurd (h2.trans_lt hny_lt) (lt_irrefl _))
  exact (complexVal_eq_coe_iff p (x + y) vx).2 (hnorm_eq.trans hnx)

/-- Strict ultrametric equality on the right: if `v_p(y) < v_p(x)`, then `v_p(x + y) = v_p(y)`. -/
theorem complexVal_add_eq_right_of_lt {x y : ℂ_[p]}
    (h : complexVal p y < complexVal p x) :
    complexVal p (x + y) = complexVal p y := by
  rw [add_comm]; exact complexVal_add_eq_left_of_lt p h

/-- Valuation of a finite sum with a unique minimum-valuation term. -/
theorem complexVal_sum_eq_of_lt {ι : Type*} (s : Finset ι) (f : ι → ℂ_[p])
    (i₀ : ι) (hi₀ : i₀ ∈ s)
    (h : ∀ i ∈ s, i ≠ i₀ → complexVal p (f i₀) < complexVal p (f i)) :
    complexVal p (∑ i ∈ s, f i) = complexVal p (f i₀) := by
  classical
  rw [← Finset.add_sum_erase s f hi₀]
  rcases eq_or_ne (f i₀) 0 with h0 | hne
  · have herase : s.erase i₀ = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun i hi ↦ by
      have hlt := h i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
      rw [h0, complexVal_zero] at hlt; exact not_top_lt hlt
    simp [herase]
  · obtain ⟨v₀, hv₀⟩ : ∃ v₀ : ℝ, complexVal p (f i₀) = v₀ :=
      ⟨_, complexVal_of_ne_zero p hne⟩
    refine complexVal_add_eq_left_of_lt p ?_; rw [hv₀, coe_lt_complexVal_iff]
    have hpos : 0 < (p : ℝ) ^ (-v₀) := Real.rpow_pos_of_pos (prime_pos_real p) (-v₀)
    have hsum_lt : ∀ t : Finset ι, (∀ i ∈ t, ‖f i‖ < (p : ℝ) ^ (-v₀)) →
        ‖∑ i ∈ t, f i‖ < (p : ℝ) ^ (-v₀) := by
      intro t ht; induction t using Finset.induction_on with
      | empty => simpa using hpos
      | insert a t' ha ih =>
        rw [Finset.sum_insert ha]
        exact (PadicComplex.isNonarchimedean p (f a) (∑ i ∈ t', f i)).trans_lt
          (max_lt (ht a (Finset.mem_insert_self a t'))
            (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)))
    refine hsum_lt (s.erase i₀) fun i hi ↦ ?_
    have hlt := h i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
    rwa [hv₀, coe_lt_complexVal_iff] at hlt

/-- Elements of the valuation ring `𝓞_ℂ_[p]` have nonnegative valuation. -/
theorem zero_le_complexVal_of_mem_int {z : ℂ_[p]} (hz : z ∈ 𝓞_ℂ_[p]) :
    (0 : WithTop ℝ) ≤ complexVal p z := by
  rw [← WithTop.coe_zero, coe_le_complexVal_iff, neg_zero, Real.rpow_zero,
    ← PadicComplex.valuation_coe]
  exact_mod_cast (Valuation.mem_valuationSubring_iff _ z).1 hz

end ComplexVal

/-! ### 2. Quadratic period parameter and Monna weight -/

section MonnaWeight

/-- The rational quadratic period parameter `u_p = p / (p ^ 2 - 1)` associated with `p`. -/
@[expose] def quadPeriodParam (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) ^ 2 - 1)

/-- Definitional unfolding of `Padic.quadPeriodParam`. -/
theorem quadPeriodParam_def (p : ℕ) : quadPeriodParam p = (p : ℚ) / ((p : ℚ) ^ 2 - 1) := rfl

/-- For a prime `p`, `0 < quadPeriodParam p`. -/
theorem quadPeriodParam_pos (p : ℕ) [Fact p.Prime] : 0 < quadPeriodParam p := by
  have hp : (2 : ℚ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  rw [quadPeriodParam_def]; exact div_pos (by linarith) (by nlinarith)

/-- For a prime `p`, `quadPeriodParam p < 1`. -/
theorem quadPeriodParam_lt_one (p : ℕ) [Fact p.Prime] : quadPeriodParam p < 1 := by
  have hp : (2 : ℚ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  rw [quadPeriodParam_def, div_lt_one (by nlinarith)]; nlinarith

/-- Clearing denominators: `((p : ℚ) ^ 2 - 1) * quadPeriodParam p = p`. -/
theorem mul_sq_sub_one_quadPeriodParam (p : ℕ) [Fact p.Prime] :
    ((p : ℚ) ^ 2 - 1) * quadPeriodParam p = p := by
  have hp : (2 : ℚ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hne : (p : ℚ) ^ 2 - 1 ≠ 0 := by nlinarith
  rw [quadPeriodParam_def, mul_div_cancel₀ _ hne]

/-- The Monna weight `w_p(n) = (p / (p ^ 2 - 1)) * ∑_{i ≥ 0} n_i p ^ (-i)` for
`n = ∑_{i ≥ 0} n_i p ^ i` (`0 ≤ n_i < p`). -/
def monnaWeight (p n : ℕ) : ℚ :=
  if 1 < p ∧ 0 < n then
    quadPeriodParam p * ((n % p : ℕ) : ℚ) + (p : ℚ)⁻¹ * monnaWeight p (n / p)
  else 0
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

/-- `monnaWeight p 0 = 0`. -/
@[simp, grind =]
theorem monnaWeight_zero (p : ℕ) : monnaWeight p 0 = 0 := by
  rw [monnaWeight]; exact ite_eq_right_iff.mpr fun h ↦ by omega

/-- Recursive unfolding of `monnaWeight p n` when `1 < p` and `0 < n`. -/
theorem monnaWeight_of_pos {p n : ℕ} (hp : 1 < p) (hn : 0 < n) :
    monnaWeight p n =
      quadPeriodParam p * ((n % p : ℕ) : ℚ) + (p : ℚ)⁻¹ * monnaWeight p (n / p) := by
  rw [monnaWeight]; exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hp, hn⟩)

private lemma monnaWeight_of_lt_prime {p d : ℕ} (hp : 1 < p) (hd : d < p) :
    monnaWeight p d = quadPeriodParam p * (d : ℚ) := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · rw [monnaWeight_of_pos hp (Nat.pos_of_ne_zero hd0), Nat.mod_eq_of_lt hd,
      Nat.div_eq_of_lt hd, monnaWeight_zero, mul_zero, add_zero]

/-- For a prime `p`, `monnaWeight p 1 = quadPeriodParam p`. -/
@[simp]
theorem monnaWeight_one (p : ℕ) [Fact p.Prime] : monnaWeight p 1 = quadPeriodParam p := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  rw [monnaWeight_of_lt_prime hp hp, Nat.cast_one, mul_one]

/-- Left multiplication by `p` scales the Monna weight by `p⁻¹`. -/
theorem monnaWeight_mul_prime (p : ℕ) [Fact p.Prime] (r : ℕ) :
    monnaWeight p (p * r) = (p : ℚ)⁻¹ * monnaWeight p r := by
  rcases eq_or_ne r 0 with rfl | hr; · simp
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  rw [monnaWeight_of_pos hp (mul_pos hp.pos (Nat.pos_of_ne_zero hr)),
    Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp.pos]; simp

/-- Right multiplication by `p` scales the Monna weight by `p⁻¹`. -/
theorem monnaWeight_mul_prime_right (p : ℕ) [Fact p.Prime] (r : ℕ) :
    monnaWeight p (r * p) = (p : ℚ)⁻¹ * monnaWeight p r := by
  rw [mul_comm, monnaWeight_mul_prime]

/-- Base-`p` block decomposition: for `r < p ^ m`,
`w_p(a * p ^ m + r) = p ^ (-m) * w_p(a) + w_p(r)`. -/
theorem monnaWeight_mul_pow_add (p : ℕ) [Fact p.Prime] (a m : ℕ) {r : ℕ} (hr : r < p ^ m) :
    monnaWeight p (a * p ^ m + r) =
      (p : ℚ) ^ (-(m : ℤ)) * monnaWeight p a + monnaWeight p r := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction m generalizing r with
  | zero =>
    obtain rfl : r = 0 := by simpa using hr
    simp
  | succ m ih =>
    have hr_div : r / p < p ^ m := Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hr)
    have hsplit : a * p ^ (m + 1) + r = p * (a * p ^ m + r / p) + r % p := by
      have hdiv_mod := Nat.div_add_mod r p
      calc
        a * p ^ (m + 1) + r = a * (p * p ^ m) + (p * (r / p) + r % p) := by
          rw [pow_succ', hdiv_mod]
        _ = p * (a * p ^ m + r / p) + r % p := by ring
    have hstep_r :
        quadPeriodParam p * ((r % p : ℕ) : ℚ) + (p : ℚ)⁻¹ * monnaWeight p (r / p) =
          monnaWeight p r := by
      rcases eq_or_ne r 0 with rfl | hr0
      · simp
      · exact (monnaWeight_of_pos hp (Nat.pos_of_ne_zero hr0)).symm
    rcases eq_or_ne (a * p ^ m + r / p) 0 with hq0 | hq_ne
    · have ha_mul0 : a * p ^ m = 0 := (Nat.add_eq_zero_iff.1 hq0).1
      have hrd0 : r / p = 0 := (Nat.add_eq_zero_iff.1 hq0).2
      have ha0 : a = 0 :=
        (mul_eq_zero.1 ha_mul0).resolve_right (pow_ne_zero m (Fact.out : p.Prime).ne_zero)
      have hr_eq : r = r % p := by rw [← Nat.div_add_mod r p, hrd0]; simp
      rw [hsplit, hq0, mul_zero, zero_add, ← hr_eq, ha0, monnaWeight_zero, mul_zero, zero_add]
    · have hq_pos : 0 < a * p ^ m + r / p := Nat.pos_of_ne_zero hq_ne
      have hpos : 0 < a * p ^ (m + 1) + r := by
        rw [hsplit]
        exact Nat.add_pos_left (mul_pos hp.pos hq_pos) _
      have hmod_eq : (a * p ^ (m + 1) + r) % p = r % p := by
        rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt r hp.pos)]
      have hdiv_eq : (a * p ^ (m + 1) + r) / p = a * p ^ m + r / p := by
        rw [hsplit, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (Nat.mod_lt r hp.pos), add_zero]
      rw [monnaWeight_of_pos hp hpos, hmod_eq, hdiv_eq, ih hr_div, Nat.cast_add, Nat.cast_one,
        neg_add, zpow_add₀ hp_ne, zpow_neg_one]
      calc
        quadPeriodParam p * ((r % p : ℕ) : ℚ) +
            (p : ℚ)⁻¹ * ((p : ℚ) ^ (-(m : ℤ)) * monnaWeight p a + monnaWeight p (r / p)) =
          (p : ℚ) ^ (-(m : ℤ)) * (p : ℚ)⁻¹ * monnaWeight p a +
            (quadPeriodParam p * ((r % p : ℕ) : ℚ) + (p : ℚ)⁻¹ * monnaWeight p (r / p)) := by
          ring
        _ = (p : ℚ) ^ (-(m : ℤ)) * (p : ℚ)⁻¹ * monnaWeight p a + monnaWeight p r := by
          rw [hstep_r]

/-- Scaling by `(p ^ 2) ^ j` scales the Monna weight by `(p ^ 2) ^ (-j)`. -/
theorem monnaWeight_mul_sq_pow (p : ℕ) [Fact p.Prime] (r j : ℕ) :
    monnaWeight p (r * (p ^ 2) ^ j) = ((p : ℚ) ^ 2) ^ (-(j : ℤ)) * monnaWeight p r := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hmul : r * (p ^ 2) ^ (j + 1) = p * (p * (r * (p ^ 2) ^ j)) := by ring
    rw [hmul, monnaWeight_mul_prime, monnaWeight_mul_prime, ih]
    have hp_ne : ((p : ℚ) ^ 2) ≠ 0 :=
      pow_ne_zero 2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ hp_ne]; simp only [zpow_neg, zpow_one]; ring

/-- Two-digit evaluation for `r < p ^ 2`. -/
theorem monnaWeight_of_lt_sq (p : ℕ) [Fact p.Prime] {r : ℕ} (hr : r < p ^ 2) :
    monnaWeight p r =
      quadPeriodParam p * (((r % p : ℕ) : ℚ) + ((r / p : ℕ) : ℚ) * (p : ℚ)⁻¹) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · have hdiv_lt : r / p < p := Nat.div_lt_of_lt_mul (by rwa [sq] at hr)
    rw [monnaWeight_of_pos hp (Nat.pos_of_ne_zero hr0), monnaWeight_of_lt_prime hp hdiv_lt]
    ring

private lemma sum_digits_lt_pow (p h : ℕ) (d : ℕ → ℕ) (hd : ∀ i ≤ h, d i < p) :
    ∑ i ∈ Finset.range (h + 1), d i * p ^ i < p ^ (h + 1) := by
  induction h with
  | zero =>
    simpa using hd 0 le_rfl
  | succ h ih =>
    rw [Finset.sum_range_succ]
    have ih' := ih fun i hi ↦ hd i (Nat.le_succ_of_le hi)
    have htop : d (h + 1) + 1 ≤ p := Nat.succ_le_of_lt (hd (h + 1) le_rfl)
    calc
      ∑ i ∈ Finset.range (h + 1), d i * p ^ i + d (h + 1) * p ^ (h + 1) <
        p ^ (h + 1) + d (h + 1) * p ^ (h + 1) := by omega
      _ = (d (h + 1) + 1) * p ^ (h + 1) := by ring
      _ ≤ p * p ^ (h + 1) := Nat.mul_le_mul_right _ htop
      _ = p ^ (h + 2) := (pow_succ' p (h + 1)).symm

/-- Evaluation of `monnaWeight` on an explicit base-`p` digit expansion. -/
theorem monnaWeight_eq_sum_digits (p : ℕ) [Fact p.Prime] (h : ℕ) (d : ℕ → ℕ)
    (hd : ∀ i ≤ h, d i < p) :
    monnaWeight p (∑ i ∈ Finset.range (h + 1), d i * p ^ i) =
      quadPeriodParam p * ∑ i ∈ Finset.range (h + 1), (d i : ℚ) * (p : ℚ) ^ (-(i : ℤ)) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  induction h with
  | zero =>
    simp [monnaWeight_of_lt_prime hp (hd 0 le_rfl)]
  | succ h ih =>
    have hlt := sum_digits_lt_pow p h d fun i hi ↦ hd i (Nat.le_succ_of_le hi)
    conv_lhs => rw [Finset.sum_range_succ, add_comm]
    conv_rhs => rw [Finset.sum_range_succ]
    rw [monnaWeight_mul_pow_add p (d (h + 1)) (h + 1) hlt,
      monnaWeight_of_lt_prime hp (hd (h + 1) le_rfl),
      ih fun i hi ↦ hd i (Nat.le_succ_of_le hi)]
    ring

/-- The Monna weight is nonnegative. -/
theorem monnaWeight_nonneg (p n : ℕ) : 0 ≤ monnaWeight p n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : 1 < p ∧ 0 < n
    · rw [monnaWeight_of_pos h.1 h.2]
      have hp : (1 : ℚ) < p := by exact_mod_cast h.1
      have hu : 0 ≤ quadPeriodParam p := div_nonneg (by linarith) (by nlinarith)
      exact add_nonneg (mul_nonneg hu (Nat.cast_nonneg (n % p)))
        (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg p)) (ih (n / p) (Nat.div_lt_self h.2 h.1)))
    · rw [monnaWeight, ite_eq_right_iff.mpr fun h' ↦ False.elim (h h')]

/-- For a prime `p`, `0 < monnaWeight p n ↔ 0 < n`. -/
theorem monnaWeight_pos_iff (p : ℕ) [Fact p.Prime] {n : ℕ} :
    0 < monnaWeight p n ↔ 0 < n := by
  constructor
  · intro h; by_contra hn; obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn; simp at h
  · intro hn; induction n using Nat.strong_induction_on with
    | _ n ih =>
      have hp : 1 < p := (Fact.out : p.Prime).one_lt; rw [monnaWeight_of_pos hp hn]
      by_cases hmod : n % p = 0
      · obtain ⟨k, hk_eq⟩ := Nat.dvd_of_mod_eq_zero hmod; subst hk_eq
        rw [Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp.pos]
        simp only [CharP.cast_eq_zero, mul_zero, zero_add]
        exact mul_pos (inv_pos.2 (by exact_mod_cast hp.pos))
          (ih k (by nlinarith) (Nat.pos_of_mul_pos_left hn))
      · have h1 : 0 < quadPeriodParam p * ((n % p : ℕ) : ℚ) :=
          mul_pos (quadPeriodParam_pos p) (Nat.cast_pos.2 (Nat.pos_of_ne_zero hmod))
        have h2 : 0 ≤ (p : ℚ)⁻¹ * monnaWeight p (n / p) :=
          mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg p)) (monnaWeight_nonneg p (n / p))
        linarith

/-- Sharp upper bound: `monnaWeight p n < (p : ℚ) ^ 2 / ((p : ℚ) ^ 2 - 1)` for all `n : ℕ`. -/
theorem monnaWeight_lt_sq_div_sq_sub_one (p : ℕ) [Fact p.Prime] (n : ℕ) :
    monnaWeight p n < (p : ℚ) ^ 2 / ((p : ℚ) ^ 2 - 1) := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hden : (0 : ℚ) < (p : ℚ) ^ 2 - 1 := by nlinarith
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · rw [monnaWeight_zero]; positivity
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn; rw [monnaWeight_of_pos hp1 hn_pos]
      have hmod : ((n % p : ℕ) : ℚ) ≤ (p : ℚ) - 1 := by
        have h1 : ((n % p + 1 : ℕ) : ℚ) ≤ p := Nat.cast_le.2 (Nat.mod_lt n hp1.pos)
        push_cast at h1; linarith
      have h1 : quadPeriodParam p * ((n % p : ℕ) : ℚ) ≤ quadPeriodParam p * ((p : ℚ) - 1) :=
        mul_le_mul_of_nonneg_left hmod (quadPeriodParam_pos p).le
      have h2 : (p : ℚ)⁻¹ * monnaWeight p (n / p) <
          (p : ℚ)⁻¹ * ((p : ℚ) ^ 2 / ((p : ℚ) ^ 2 - 1)) :=
        mul_lt_mul_of_pos_left (ih (n / p) (Nat.div_lt_self hn_pos hp1)) (inv_pos.2 (by linarith))
      have hid : quadPeriodParam p * ((p : ℚ) - 1) +
          (p : ℚ)⁻¹ * ((p : ℚ) ^ 2 / ((p : ℚ) ^ 2 - 1)) =
          (p : ℚ) ^ 2 / ((p : ℚ) ^ 2 - 1) := by rw [quadPeriodParam_def]; field_simp; ring
      linarith

/-- Strict upper bound: `monnaWeight p n < (p : ℚ) ^ 2` for every prime `p` and `n : ℕ`. -/
theorem monnaWeight_lt_sq (p : ℕ) [Fact p.Prime] (n : ℕ) :
    monnaWeight p n < (p : ℚ) ^ 2 := by
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hsq : (4 : ℚ) ≤ (p : ℚ) ^ 2 := by nlinarith
  refine (monnaWeight_lt_sq_div_sq_sub_one p n).trans_le ?_
  rw [div_le_iff₀ (by linarith)]
  have h1 : (p : ℚ) ^ 2 ≤ (p : ℚ) ^ 2 * ((p : ℚ) ^ 2 - 1) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  linarith

/-- Predecessor difference formula `w_p(a - 1) - w_p(a) = u_p * (p - (p + 1) * p ^ (-v_p(a)))`
for `0 < a`. -/
theorem monnaWeight_sub_one_sub (p : ℕ) [Fact p.Prime] {a : ℕ} (ha : 0 < a) :
    monnaWeight p (a - 1) - monnaWeight p a =
      quadPeriodParam p * ((p : ℚ) - ((p : ℚ) + 1) * (p : ℚ) ^ (-(padicValNat p a : ℤ))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [Nat.succ_sub_one, Nat.succ_eq_add_one]
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp_prime : p.Prime := Fact.out
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp_prime.ne_zero
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hdvd : p ∣ n + 1
    · obtain ⟨k, hk⟩ := hdvd; rcases k with _ | m; · simp at hk
      have hn_eq : n = p * m + (p - 1) := by
        have hmul : p * (m + 1) = p * m + p := by ring
        omega
      have hmod_n : n % p = p - 1 := by
        rw [hn_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.sub_lt hp1.pos zero_lt_one)]
      have hdiv_n : n / p = m := by
        rw [hn_eq, Nat.mul_add_div hp1.pos, Nat.div_eq_of_lt (Nat.sub_lt hp1.pos zero_lt_one),
          add_zero]
      have hsub_p : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
        rw [Nat.cast_sub hp1.le, Nat.cast_one]
      have hwn : monnaWeight p n =
          quadPeriodParam p * ((p : ℚ) - 1) + (p : ℚ)⁻¹ * monnaWeight p m := by
        rcases eq_or_ne n 0 with rfl | hn0
        · exfalso; omega
        · rw [monnaWeight_of_pos hp1 (Nat.pos_of_ne_zero hn0), hmod_n, hdiv_n, hsub_p]
      have hwn1 : monnaWeight p (n + 1) = (p : ℚ)⁻¹ * monnaWeight p (m + 1) := by
        rw [hk, monnaWeight_mul_prime]
      have hval : padicValNat p (n + 1) = padicValNat p (m + 1) + 1 := by
        rw [hk, Nat.padicValNat_def, Nat.padicValNat_def,
          ← Nat.factorization_def (p * (m + 1)) hp_prime,
          ← Nat.factorization_def (m + 1) hp_prime,
          Nat.factorization_mul hp_prime.ne_zero (Nat.succ_ne_zero m), Finsupp.coe_add,
          Pi.add_apply, hp_prime.factorization_self, add_comm]
      rw [hwn, hwn1, hval]
      have hdiff : quadPeriodParam p * ((p : ℚ) - 1) + (p : ℚ)⁻¹ * monnaWeight p m -
          (p : ℚ)⁻¹ * monnaWeight p (m + 1) =
          quadPeriodParam p * ((p : ℚ) - 1) +
            (p : ℚ)⁻¹ * (monnaWeight p m - monnaWeight p (m + 1)) := by
        ring
      rw [hdiff, ih m (by nlinarith) (Nat.succ_pos m), Nat.cast_add, Nat.cast_one, neg_add,
        zpow_add₀ hp_ne, zpow_neg_one, zpow_neg, zpow_natCast]
      field_simp; ring
    · have hval : padicValNat p (n + 1) = 0 := by
        rw [Nat.padicValNat_def]; exact multiplicity_eq_zero_of_not_dvd hdvd
      obtain ⟨q, r, hdiv_eq, hlt_r⟩ : ∃ q r, n = p * q + r ∧ r < p :=
        ⟨n / p, n % p, (Nat.div_add_mod n p).symm, Nat.mod_lt n hp1.pos⟩
      have hlt_mod : r + 1 < p := by
        have hne : r ≠ p - 1 := fun heq ↦ hdvd ⟨q + 1, by
          have hmul : p * (q + 1) = p * q + p := by ring
          omega⟩
        omega
      have heq1 : n + 1 = p * q + (r + 1) := by omega
      have hmod1 : (n + 1) % p = r + 1 := by rw [heq1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_mod]
      have hdiv1 : (n + 1) / p = q := by
        rw [heq1, Nat.mul_add_div hp1.pos, Nat.div_eq_of_lt hlt_mod, add_zero]
      have hwn1 : monnaWeight p (n + 1) =
          quadPeriodParam p * ((r : ℚ) + 1) + (p : ℚ)⁻¹ * monnaWeight p q := by
        rw [monnaWeight_of_pos hp1 (Nat.succ_pos n), hmod1, hdiv1, Nat.cast_add, Nat.cast_one]
      have hwn : monnaWeight p n = quadPeriodParam p * (r : ℚ) + (p : ℚ)⁻¹ * monnaWeight p q := by
        rcases eq_or_ne n 0 with rfl | hn0
        · obtain rfl : q = 0 := by nlinarith
          obtain rfl : r = 0 := by omega
          simp
        · rw [monnaWeight_of_pos hp1 (Nat.pos_of_ne_zero hn0),
            show n % p = r from by rw [hdiv_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_r],
            show n / p = q from by
              rw [hdiv_eq, Nat.mul_add_div hp1.pos, Nat.div_eq_of_lt hlt_r, add_zero]]
      rw [hwn, hwn1, hval, Nat.cast_zero, neg_zero, zpow_zero]; ring

private lemma monnaWeight_succ_le (p : ℕ) [Fact p.Prime] (x : ℕ) :
    monnaWeight p (x + 1) ≤ monnaWeight p x + quadPeriodParam p := by
  have hu := quadPeriodParam_pos p
  have hp : (2 : ℚ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hsub := monnaWeight_sub_one_sub p (Nat.succ_pos x); rw [Nat.succ_sub_one] at hsub
  have hz : (p : ℚ) ^ (-(padicValNat p (x + 1) : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have h1 : ((p : ℚ) + 1) * (p : ℚ) ^ (-(padicValNat p (x + 1) : ℤ)) ≤ (p : ℚ) + 1 :=
    mul_le_of_le_one_right (by linarith) hz
  have h2 : quadPeriodParam p * (-1) ≤
      quadPeriodParam p * ((p : ℚ) - ((p : ℚ) + 1) * (p : ℚ) ^ (-(padicValNat p (x + 1) : ℤ))) :=
    mul_le_mul_of_nonneg_left (by linarith) hu.le
  linarith

/-- Subadditivity of the Monna weight: `w_p(a + b) ≤ w_p(a) + w_p(b)`. -/
theorem monnaWeight_add_le (p : ℕ) [Fact p.Prime] (a b : ℕ) :
    monnaWeight p (a + b) ≤ monnaWeight p a + monnaWeight p b := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hu := quadPeriodParam_pos p
  induction hsum : a + b using Nat.strong_induction_on generalizing a b with
  | _ s ih =>
    subst hsum; rcases eq_or_ne a 0 with rfl | ha; · simp
    rcases eq_or_ne b 0 with rfl | hb; · simp
    have ha_pos : 0 < a := Nat.pos_of_ne_zero ha; have hb_pos : 0 < b := Nat.pos_of_ne_zero hb
    obtain ⟨qa, ra, ha_eq, hra⟩ : ∃ q r, a = p * q + r ∧ r < p :=
      ⟨a / p, a % p, (Nat.div_add_mod a p).symm, Nat.mod_lt a hp1.pos⟩
    obtain ⟨qb, rb, hb_eq, hrb⟩ : ∃ q r, b = p * q + r ∧ r < p :=
      ⟨b / p, b % p, (Nat.div_add_mod b p).symm, Nat.mod_lt b hp1.pos⟩
    have ih_div := ih (qa + qb) (by nlinarith) qa qb rfl
    have hpinv : (0 : ℚ) ≤ (p : ℚ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg p)
    have hmul_add : p * (qa + qb) = p * qa + p * qb := by ring
    rw [monnaWeight_of_pos hp1 ha_pos, monnaWeight_of_pos hp1 hb_pos,
      monnaWeight_of_pos hp1 (Nat.add_pos_left ha_pos b),
      show a % p = ra from by rw [ha_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hra],
      show a / p = qa from by
        rw [ha_eq, Nat.mul_add_div hp1.pos, Nat.div_eq_of_lt hra, add_zero],
      show b % p = rb from by rw [hb_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrb],
      show b / p = qb from by
        rw [hb_eq, Nat.mul_add_div hp1.pos, Nat.div_eq_of_lt hrb, add_zero]]
    by_cases hlt : ra + rb < p
    · have heq : a + b = p * (qa + qb) + (ra + rb) := by omega
      rw [show (a + b) % p = ra + rb from by rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt],
        show (a + b) / p = qa + qb from by
          rw [heq, Nat.mul_add_div hp1.pos, Nat.div_eq_of_lt hlt, add_zero],
        Nat.cast_add]
      nlinarith
    · have hge : p ≤ ra + rb := Nat.le_of_not_lt hlt; have hrem_lt : ra + rb - p < p := by omega
      have hmul_succ : p * (qa + qb + 1) = p * qa + p * qb + p := by ring
      have heq : a + b = p * (qa + qb + 1) + (ra + rb - p) := by omega
      have hsucc := monnaWeight_succ_le p (qa + qb)
      rw [show (a + b) % p = ra + rb - p from by
          rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt],
        show (a + b) / p = qa + qb + 1 from by
          rw [heq, Nat.mul_add_div hp1.pos, Nat.div_eq_of_lt hrem_lt, add_zero],
        Nat.cast_sub hge, Nat.cast_add]
      have hcarry : (p : ℚ)⁻¹ * quadPeriodParam p ≤ quadPeriodParam p * (p : ℚ) := by
        rw [mul_comm ((p : ℚ)⁻¹) (quadPeriodParam p)]
        exact mul_le_mul_of_nonneg_left
          ((inv_le_one_of_one_le₀ (by linarith)).trans (by linarith)) hu.le
      nlinarith

/-- Finite-sum subadditivity of the Monna weight: `w_p(∑ i ∈ s, f i) ≤ ∑ i ∈ s, w_p(f i)`. -/
theorem monnaWeight_sum_le (p : ℕ) [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    monnaWeight p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, monnaWeight p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (monnaWeight_add_le p _ _).trans (by gcongr)

end MonnaWeight

end Padic
