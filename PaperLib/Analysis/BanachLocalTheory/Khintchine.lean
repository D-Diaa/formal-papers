module

public import TauCeti.Analysis.Normed.Module.RademacherSum.TypeCotype

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Rademacher `p`-th Moments and Scalar Even-Moment Khintchine Inequalities

This module introduces Rademacher `p`-th moments on finite sign cubes `ι → ℤˣ` and establishes
their structural calculus, power-mean monotonicity `R_p(y) ≤ R_q(y)` (`0 < p ≤ q`), the exact
scalar fourth-moment identity `𝔼_ε (∑ i, ε_i a_i)^4 = 3 (∑ i, a_i^2)^2 - 2 ∑ i, a_i^4`, and the
sharp Gaussian odd-double-factorial bound for scalar `2m`-th Rademacher moments.

Vector-valued Bonami--Gross hypercontractivity, Latała--Oleszkiewicz `L^1`--`L^2` moment bounds,
and universal two-sided `L^p` Khintchine equivalences over `ℝ` or `ℂ` are developed in
`PaperLib.Analysis.BanachLocalTheory.Kahane`.

## Main declarations

- `TauCeti.univ_units_int`, `TauCeti.expect_fin_cons`, `TauCeti.expect_fin_succ_units`,
  `TauCeti.add_pow_two_mul_add_sub_pow_two_mul`: finite sign-cube expectation splitting and
  symmetric even-binomial expansion identities.
- `TauCeti.rademacherMomentKhintchine`: the Rademacher `p`-th moment
  `R_p(y) = (𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ^ p) ^ p⁻¹`, with reindexing invariance, positive
  homogeneity, bounded additive transport, and power-mean monotonicity `rademacherMoment_mono`.
- `TauCeti.oddDoubleFactorial`: the odd double factorial
  `M_m = ∏_{j=0}^{m-1} (2j + 1) = (2m)! / (2^m m!)`.
- `TauCeti.expect_sum_units_smul_pow_four`, `TauCeti.expect_sum_units_smul_pow_four_le`: exact
  scalar fourth Rademacher moment identity and `3 ‖a‖_2^4` upper bound.
- `TauCeti.expect_abs_sum_units_smul_pow_two_mul_le`: sharp Gaussian even-moment scalar Khintchine
  inequality `𝔼_ε |∑ i, ε_i a_i|^(2m) ≤ oddDoubleFactorial m * ‖a‖_2^(2m)`.
-/

public section

noncomputable section

open Finset
open scoped BigOperators ENNReal NNReal

namespace TauCeti

/-! ### Finite expectation and sign-cube decomposition helpers -/

/-- The finite group `ℤˣ` of integer units consists of `1` and `-1`. -/
theorem univ_units_int : (univ : Finset ℤˣ) = {1, -1} :=
  UnitsInt.univ

private lemma expect_units_int (f : ℤˣ → ℝ) :
    (𝔼 δ : ℤˣ, f δ) = (f 1 + f (-1)) / 2 := by
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  rw [Fintype.expect_eq_sum_div_card, Fintype.card, univ_units_int, sum_pair hne, card_pair hne]
  norm_num

/-- Conditioning the uniform expectation over `Fin (n + 1) → ℤˣ` on the head sign `ω 0 ∈ {1, -1}`.
-/
theorem expect_fin_cons {n : ℕ} (φ : (Fin (n + 1) → ℤˣ) → ℝ) :
    (𝔼 ω : Fin (n + 1) → ℤˣ, φ ω) =
      𝔼 ε : Fin n → ℤˣ, (φ (Fin.cons 1 ε) + φ (Fin.cons (-1) ε)) / 2 := by
  let e : ℤˣ × (Fin n → ℤˣ) ≃ (Fin (n + 1) → ℤˣ) := Fin.consEquiv fun _ ↦ ℤˣ
  rw [← Fintype.expect_equiv e (fun p ↦ φ (e p)) φ fun _ ↦ rfl,
    ← univ_product_univ, expect_product, expect_comm]
  exact expect_congr rfl fun ε _ ↦ expect_units_int fun δ ↦ φ (Fin.cons δ ε)

/-- Splitting off the `0`-th coordinate in a uniform Rademacher expectation over `Fin (n + 1)`. -/
theorem expect_fin_succ_units {M : Type*} [AddCommGroup M] {n : ℕ}
    (y : Fin (n + 1) → M) (Φ : M → ℝ) :
    (𝔼 ω : Fin (n + 1) → ℤˣ, Φ (∑ i, ω i • y i)) =
      𝔼 ε : Fin n → ℤˣ,
        (Φ (∑ i, ε i • y i.succ + y 0) + Φ (∑ i, ε i • y i.succ - y 0)) / 2 := by
  rw [expect_fin_cons]
  refine expect_congr rfl fun ε _ ↦ ?_
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; simp [sub_eq_add_neg, add_comm]

private lemma rpow_expect_le_expect_rpow {α : Type*} [Fintype α] [Nonempty α]
    (z : α → ℝ) (hz : ∀ a, 0 ≤ z a) {r : ℝ} (hr : 1 ≤ r) :
    (𝔼 a, z a) ^ r ≤ 𝔼 a, z a ^ r := by
  have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  set w : α → ℝ := fun _ ↦ (Fintype.card α : ℝ)⁻¹
  have hw0 : ∀ a ∈ (univ : Finset α), 0 ≤ w a := fun _ _ ↦ inv_nonneg.2 hcard_pos.le
  have hw1 : ∑ a : α, w a = 1 := by simp [w]
  have hmean := Real.rpow_arith_mean_le_arith_mean_rpow univ w z hw0 hw1 (fun a _ ↦ hz a) hr
  have hlhs : ∑ a : α, w a * z a = 𝔼 a, z a := by
    rw [← mul_sum, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  have hrhs : ∑ a : α, w a * z a ^ r = 𝔼 a, z a ^ r := by
    rw [← mul_sum, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  rwa [hlhs, hrhs] at hmean

/-! ### Section 1: Rademacher `p`-th moments (`def:blt-rademacher-moment`) -/

section RademacherMoment

variable {ι κ 𝕜 E : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [SeminormedAddCommGroup E]

/-- The Rademacher `p`-th moment `R_p(y) = (𝔼_ε ‖∑ i, ε_i y_i‖ ^ p) ^ (1 / p)` of a finite family
`y` in a seminormed additive commutative group, averaged uniformly over the sign cube `ι → ℤˣ`. -/
def rademacherMomentKhintchine (p : ℝ) (y : ι → E) : ℝ :=
  (𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ^ p) ^ p⁻¹

/-- The defining formula of the Rademacher `p`-th moment. -/
theorem rademacherMoment_def_khintchine (p : ℝ) (y : ι → E) :
    rademacherMomentKhintchine p y = (𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ^ p) ^ p⁻¹ :=
  (rfl)

/-- Rademacher `p`-th moments are nonnegative for every real parameter `p`. -/
theorem rademacherMoment_nonneg_khintchine (p : ℝ) (y : ι →
    E) : 0 ≤ rademacherMomentKhintchine p y :=
  Real.rpow_nonneg (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- Raising `rademacherMomentKhintchine p y` to a nonzero power `p` recovers the `p`-th moment
average. -/
theorem rademacherMoment_rpow_khintchine {p : ℝ} (hp : p ≠ 0) (y : ι → E) :
    rademacherMomentKhintchine p y ^ p = 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ^ p := by
  rw [rademacherMoment_def_khintchine,
    ← Real.rpow_mul (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    inv_mul_cancel₀ hp, Real.rpow_one]

/-- At `p = 2`, the Rademacher `p`-th moment coincides with `rademacherSecondMoment`. -/
@[simp, grind =]
theorem rademacherMoment_two_eq_rademacherSecondMoment (y : ι → E) :
    rademacherMomentKhintchine 2 y = rademacherSecondMoment y := by
  rw [rademacherMoment_def_khintchine, rademacherSecondMoment_def, Real.sqrt_eq_rpow, one_div]
  simp_rw [Real.rpow_two]

/-- The zero family has Rademacher `p`-th moment `0` for every `0 < p`. -/
@[simp]
theorem rademacherMoment_zero_khintchine {p : ℝ} (hp : 0 < p) :
    rademacherMomentKhintchine p (0 : ι → E) = 0 := by
  rw [rademacherMoment_def_khintchine]; simp [Real.zero_rpow hp.ne',
    Real.zero_rpow (inv_ne_zero hp.ne')]

/-- Every family indexed by an empty type has Rademacher `p`-th moment `0` for every `0 < p`. -/
@[simp]
theorem rademacherMoment_of_isEmpty_khintchine [IsEmpty ι] {p : ℝ} (hp : 0 < p) (y : ι → E) :
    rademacherMomentKhintchine p y = 0 := by
  rw [rademacherMoment_def_khintchine]; simp [Real.zero_rpow hp.ne',
    Real.zero_rpow (inv_ne_zero hp.ne')]

/-- Reindexing a finite family along an equivalence preserves its Rademacher `p`-th moment. -/
theorem rademacherMoment_comp_equiv_khintchine (p : ℝ) (e : κ ≃ ι) (y : ι → E) :
    rademacherMomentKhintchine p (y ∘ e) = rademacherMomentKhintchine p y := by
  rw [rademacherMoment_def_khintchine, rademacherMoment_def_khintchine]
  congr 1
  refine Fintype.expect_equiv (e.arrowCongr (Equiv.refl ℤˣ)) _ _ fun δ ↦ ?_
  rw [← e.sum_comp]; simp

/-- Scaling a family by a scalar `c` scales its Rademacher `p`-th moment (`0 < p`) by `‖c‖`. -/
theorem rademacherMoment_smul_khintchine [NormedField 𝕜] [NormedSpace 𝕜 E] {p : ℝ} (hp : 0 < p)
    (c : 𝕜)
    (y : ι → E) : rademacherMomentKhintchine p (fun i ↦ c • y i) =
      ‖c‖ * rademacherMomentKhintchine p y := by
  have hs (ε : ι → ℤˣ) : ∑ i, ε i • c • y i = c • ∑ i, ε i • y i := by
    rw [smul_sum]; exact sum_congr rfl fun i _ ↦ smul_comm _ _ _
  rw [rademacherMoment_def_khintchine, rademacherMoment_def_khintchine]
  simp_rw [hs, norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), ← mul_expect]
  rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _)
      (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hp.ne', Real.rpow_one]

/-- The Rademacher `p`-th moment (`0 < p`) of scalar multiples of a single vector factors as the
scalar Rademacher `p`-th moment times the norm of the vector. -/
theorem rademacherMoment_smul_const_khintchine [NormedField 𝕜] [NormedSpace 𝕜 E] {p : ℝ}
    (hp : 0 < p)
    (a : ι → 𝕜) (y : E) : rademacherMomentKhintchine p (fun i ↦ a i • y) =
      rademacherMomentKhintchine p a * ‖y‖ := by
  have hs (ε : ι → ℤˣ) : ∑ i, ε i • a i • y = (∑ i, ε i • a i) • y := by
    rw [sum_smul]; exact sum_congr rfl fun i _ ↦ (smul_assoc _ _ _).symm
  rw [rademacherMoment_def_khintchine, rademacherMoment_def_khintchine]
  simp_rw [hs, norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), ← expect_mul]
  rw [Real.mul_rpow (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hp.ne', Real.rpow_one]

/-- Pointwise domination of signed sums by `K` bounds `rademacherMomentKhintchine p` (`0 < p`) by
`K`. -/
theorem rademacherMoment_le_mul_khintchine {F : Type*} [SeminormedAddCommGroup F] {p : ℝ}
    (hp : 0 < p)
    {y : ι → E} {z : ι → F} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ≤ K * ‖∑ i, ε i • z i‖) :
    rademacherMomentKhintchine p y ≤ K * rademacherMomentKhintchine p z := by
  refine (Real.rpow_le_rpow_iff (rademacherMoment_nonneg_khintchine p y)
    (mul_nonneg hK (rademacherMoment_nonneg_khintchine p z)) hp).1 ?_
  rw [Real.mul_rpow hK (rademacherMoment_nonneg_khintchine p z),
    rademacherMoment_rpow_khintchine hp.ne',
    rademacherMoment_rpow_khintchine hp.ne', mul_expect]
  refine expect_le_expect fun ε _ ↦ ?_
  rw [← Real.mul_rpow hK (norm_nonneg _)]
  exact Real.rpow_le_rpow (norm_nonneg _) (h ε) hp.le

/-- An additive homomorphism satisfying `‖f x‖ ≤ M ‖x‖` multiplies `rademacherMomentKhintchine p`
(`0 < p`) by at most `M`. -/
theorem rademacherMoment_map_le_khintchine {F 𝓕 : Type*} [SeminormedAddCommGroup F] [FunLike 𝓕 E F]
    [AddMonoidHomClass 𝓕 E F] {p : ℝ} (hp : 0 < p) (f : 𝓕) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ x, ‖f x‖ ≤ M * ‖x‖) (y : ι → E) :
    rademacherMomentKhintchine p (fun i ↦ f (y i)) ≤ M * rademacherMomentKhintchine p y :=
  rademacherMoment_le_mul_khintchine hp hM₀ fun ε ↦ by
    simpa [map_sum, Units.smul_def, map_zsmul] using hM (∑ i, ε i • y i)

/-- **Monotonicity of Rademacher moments.** For `0 < p ≤ q`, `R_p(y) ≤ R_q(y)` for every finite
family `y` in a seminormed group. -/
theorem rademacherMoment_mono {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (y : ι → E) :
    rademacherMomentKhintchine p y ≤ rademacherMomentKhintchine q y := by
  have hq : 0 < q := hp.trans_le hpq
  set z : (ι → ℤˣ) → ℝ := fun ε ↦ ‖∑ i, ε i • y i‖ ^ p
  have hz : ∀ ε, 0 ≤ z ε := fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hj := rpow_expect_le_expect_rpow z hz ((one_le_div hp).2 hpq)
  have hzpow (ε : ι → ℤˣ) : z ε ^ (q / p) = ‖∑ i, ε i • y i‖ ^ q := by
    rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp.ne']
  simp_rw [hzpow] at hj
  refine (Real.rpow_le_rpow_iff (rademacherMoment_nonneg_khintchine p y)
    (rademacherMoment_nonneg_khintchine q y) hq).1 ?_
  rw [rademacherMoment_rpow_khintchine hq.ne', rademacherMoment_def_khintchine,
    ← Real.rpow_mul (expect_nonneg fun ε _ ↦ hz ε), inv_mul_eq_div]
  exact hj

/-- The first Rademacher moment is at most the Rademacher second moment. -/
theorem rademacherMoment_one_le_rademacherSecondMoment (y : ι → E) :
    rademacherMomentKhintchine 1 y ≤ rademacherSecondMoment y := by
  simpa using rademacherMoment_mono zero_lt_one one_le_two y

end RademacherMoment

/-! ### Section 2: Scalar even-moment identities and odd double factorials -/

private lemma sum_range_two_mul_add_one_of_odd_eq_zero {M : Type*} [AddCommMonoid M]
    (g : ℕ → M) (hg : ∀ k, g (2 * k + 1) = 0) :
    ∀ m : ℕ, ∑ j ∈ range (2 * m + 1), g j = ∑ k ∈ range (m + 1), g (2 * k)
  | 0 => by simp
  | m + 1 => by
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega, sum_range_succ, sum_range_succ,
      hg m, add_zero, sum_range_two_mul_add_one_of_odd_eq_zero g hg m,
      sum_range_succ (fun k ↦ g (2 * k)) (m + 1), show 2 * m + 2 = 2 * (m + 1) by omega]

/-- Symmetric even-power binomial identity averaging `(a + b)^(2m)` and `(a - b)^(2m)`. -/
theorem add_pow_two_mul_add_sub_pow_two_mul (a b : ℝ) (m : ℕ) :
    ((a + b) ^ (2 * m) + (a - b) ^ (2 * m)) / 2 =
      ∑ k ∈ range (m + 1), ((2 * m).choose (2 * k) : ℝ) * a ^ (2 * (m - k)) * b ^ (2 * k) := by
  have hexp : (a + b) ^ (2 * m) + (a - b) ^ (2 * m) =
      ∑ j ∈ range (2 * m + 1),
        ((2 * m).choose j : ℝ) * a ^ (2 * m - j) * (b ^ j + (-b) ^ j) := by
    rw [add_comm a b, sub_eq_add_neg, add_comm a (-b), add_pow b a (2 * m),
      add_pow (-b) a (2 * m), ← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by ring
  have hodd (k : ℕ) :
      ((2 * m).choose (2 * k + 1) : ℝ) * a ^ (2 * m - (2 * k + 1)) *
        (b ^ (2 * k + 1) + (-b) ^ (2 * k + 1)) = 0 := by
    have hneg : (-b) ^ (2 * k + 1) = -(b ^ (2 * k + 1)) := by
      rw [pow_succ, pow_mul, neg_sq, mul_neg, ← pow_mul, ← pow_succ]
    rw [hneg, add_neg_cancel, mul_zero]
  rw [hexp, sum_range_two_mul_add_one_of_odd_eq_zero _ hodd m, sum_div]
  refine sum_congr rfl fun k _ ↦ ?_
  have heven : (-b) ^ (2 * k) = b ^ (2 * k) := by rw [pow_mul, neg_sq, ← pow_mul]
  rw [show 2 * m - 2 * k = 2 * (m - k) by omega, heven]; ring

/-- The odd double factorial `M_m = ∏_{j=0}^{m-1} (2j + 1) = (2m)! / (2^m m!)`, equal to the `2m`-th
moment of a standard real Gaussian random variable. -/
def oddDoubleFactorial (m : ℕ) : ℝ :=
  ∏ j ∈ range m, (2 * (j : ℝ) + 1)

/-- The defining product formula for `oddDoubleFactorial`. -/
theorem oddDoubleFactorial_def (m : ℕ) :
    oddDoubleFactorial m = ∏ j ∈ range m, (2 * (j : ℝ) + 1) :=
  (rfl)

/-- The `0`-th odd double factorial equals `1`. -/
@[simp, grind =]
theorem oddDoubleFactorial_zero : oddDoubleFactorial 0 = 1 := by simp [oddDoubleFactorial_def]

/-- Recurrence `oddDoubleFactorial (m + 1) = oddDoubleFactorial m * (2 * m + 1)`. -/
@[simp, grind =]
theorem oddDoubleFactorial_succ (m : ℕ) :
    oddDoubleFactorial (m + 1) = oddDoubleFactorial m * (2 * (m : ℝ) + 1) := by
  rw [oddDoubleFactorial_def, prod_range_succ, ← oddDoubleFactorial_def]

/-- Every odd double factorial is strictly positive. -/
theorem oddDoubleFactorial_pos (m : ℕ) : 0 < oddDoubleFactorial m := by
  rw [oddDoubleFactorial_def]; exact prod_pos fun j _ ↦ by positivity

/-- Ratio representation `oddDoubleFactorial m = (2m)! / (2^m m!)`. -/
theorem oddDoubleFactorial_eq_factorial_div (m : ℕ) :
    oddDoubleFactorial m = (Nat.factorial (2 * m) : ℝ) / (2 ^ m * Nat.factorial m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [oddDoubleFactorial_succ, ih, show 2 * (m + 1) = 2 * m + 2 by ring,
      Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m), Nat.factorial_succ m, pow_succ]
    push_cast
    have hne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
    field_simp [hne]; ring

private lemma choose_two_mul_mul_oddDoubleFactorial_le {m k : ℕ} (hkm : k ≤ m) :
    ((2 * m).choose (2 * k) : ℝ) * oddDoubleFactorial (m - k) ≤
      oddDoubleFactorial m * (m.choose k : ℝ) := by
  have hch1 : ((2 * m).choose (2 * k) : ℝ) * (Nat.factorial (2 * k) : ℝ) *
      (Nat.factorial (2 * (m - k)) : ℝ) = (Nat.factorial (2 * m) : ℝ) := by
    rw [← show 2 * m - 2 * k = 2 * (m - k) by omega]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : 2 * k ≤ 2 * m)
  have hch2 : (m.choose k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (m - k) : ℝ) =
      (Nat.factorial m : ℝ) := mod_cast Nat.choose_mul_factorial_mul_factorial hkm
  have hfact (r : ℕ) : (Nat.factorial (2 * r) : ℝ) =
      oddDoubleFactorial r * (2 ^ r * (Nat.factorial r : ℝ)) := by
    rw [oddDoubleFactorial_eq_factorial_div, div_mul_cancel₀ _ (by positivity)]
  have hdf : (2 : ℝ) ^ k * (Nat.factorial k : ℝ) ≤ (Nat.factorial (2 * k) : ℝ) := by
    exact_mod_cast (Nat.doubleFactorial_two_mul k ▸ Nat.doubleFactorial_le_factorial (2 * k))
  have hpos : (0 : ℝ) < (Nat.factorial (2 * k) : ℝ) *
      (2 ^ (m - k) * (Nat.factorial (m - k) : ℝ)) := by
    have := Nat.factorial_pos (2 * k); have := Nat.factorial_pos (m - k); positivity
  refine le_of_mul_le_mul_right ?_ hpos
  have hpow : (2 : ℝ) ^ m = 2 ^ k * 2 ^ (m - k) := by rw [← pow_add, Nat.add_sub_of_le hkm]
  calc (((2 * m).choose (2 * k) : ℝ) * oddDoubleFactorial (m - k)) *
        ((Nat.factorial (2 * k) : ℝ) * (2 ^ (m - k) * (Nat.factorial (m - k) : ℝ)))
      = ((2 * m).choose (2 * k) : ℝ) * (Nat.factorial (2 * k) : ℝ) *
          (oddDoubleFactorial (m - k) * (2 ^ (m - k) * (Nat.factorial (m - k) : ℝ))) := by ring
    _ = oddDoubleFactorial m * (m.choose k : ℝ) *
          ((2 ^ k * (Nat.factorial k : ℝ)) * (2 ^ (m - k) * (Nat.factorial (m - k) : ℝ))) := by
        rw [← hfact (m - k), hch1, hfact m, ← hch2, hpow]; ring
    _ ≤ (oddDoubleFactorial m * (m.choose k : ℝ)) *
          ((Nat.factorial (2 * k) : ℝ) * (2 ^ (m - k) * (Nat.factorial (m - k) : ℝ))) := by
        gcongr
        exact mul_nonneg (oddDoubleFactorial_pos m).le (Nat.cast_nonneg _)

section ScalarMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Exact scalar fourth Rademacher moment identity.** For every finite real family `a : ι → ℝ`,
`𝔼_ε (∑ i, ε_i a_i)^4 = 3 (∑ i, a_i^2)^2 - 2 ∑ i, a_i^4`. -/
theorem expect_sum_units_smul_pow_four (a : ι → ℝ) :
    (𝔼 ε : ι → ℤˣ, (∑ i, (ε i : ℝ) * a i) ^ 4) =
      3 * (∑ i, a i ^ 2) ^ 2 - 2 * ∑ i, a i ^ 4 := by
  have hfin : ∀ (n : ℕ) (b : Fin n → ℝ),
      (𝔼 ε : Fin n → ℤˣ, (∑ i, (ε i : ℝ) * b i) ^ 4) =
        3 * (∑ i, b i ^ 2) ^ 2 - 2 * ∑ i, b i ^ 4 := by
    intro n
    induction n with
    | zero => intro b; norm_num [Fin.sum_univ_zero]
    | succ n ih =>
      intro b
      have hsmul (ω : Fin (n + 1) → ℤˣ) : ∑ i, (ω i : ℝ) * b i = ∑ i, ω i • b i :=
        sum_congr rfl fun i _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
      simp_rw [hsmul]
      rw [expect_fin_succ_units b fun s : ℝ ↦ s ^ 4]
      set b' : Fin n → ℝ := fun i ↦ b i.succ
      have hstep (ε : Fin n → ℤˣ) :
          ((∑ i, ε i • b i.succ + b 0) ^ 4 + (∑ i, ε i • b i.succ - b 0) ^ 4) / 2 =
            (∑ i, (ε i : ℝ) * b' i) ^ 4 + 6 * b 0 ^ 2 * (∑ i, (ε i : ℝ) * b' i) ^ 2 +
              b 0 ^ 4 := by
        have hs : ∑ i, ε i • b i.succ = ∑ i, (ε i : ℝ) * b' i :=
          sum_congr rfl fun i _ ↦ by simp [b', Units.smul_def, zsmul_eq_mul]
        rw [hs]; ring
      rw [expect_congr rfl fun ε _ ↦ hstep ε, expect_add_distrib, expect_add_distrib,
        expect_const univ_nonempty, ← mul_expect, ih b']
      have hsq : (𝔼 ε : Fin n → ℤˣ, (∑ i, (ε i : ℝ) * b' i) ^ 2) = ∑ i, b' i ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs, Units.smul_def, zsmul_eq_mul] using
          expect_norm_sum_units_smul_sq ℝ b'
      rw [hsq, Fin.sum_univ_succ (fun i ↦ b i ^ 2), Fin.sum_univ_succ (fun i ↦ b i ^ 4)]
      dsimp [b']; ring
  let e := Fintype.equivFin ι
  have h := hfin (Fintype.card ι) (a ∘ e.symm)
  have hlhs : (𝔼 ε : Fin (Fintype.card ι) → ℤˣ, (∑ i, (ε i : ℝ) * (a ∘ e.symm) i) ^ 4) =
      𝔼 ε : ι → ℤˣ, (∑ i, (ε i : ℝ) * a i) ^ 4 := by
    refine Fintype.expect_equiv (e.symm.arrowCongr (Equiv.refl ℤˣ)) _ _ fun δ ↦ ?_
    rw [← e.symm.sum_comp]; simp
  have h2_comp : ∑ i, (a ∘ e.symm) i ^ 2 = ∑ i, a i ^ 2 := e.symm.sum_comp (fun x ↦ a x ^ 2)
  have h4_comp : ∑ i, (a ∘ e.symm) i ^ 4 = ∑ i, a i ^ 4 := e.symm.sum_comp (fun x ↦ a x ^ 4)
  rwa [hlhs, h2_comp, h4_comp] at h

/-- **Scalar fourth-moment upper bound.** For every finite real family `a : ι → ℝ`,
`𝔼_ε (∑ i, ε_i a_i)^4 ≤ 3 ‖a‖_2^4`. -/
theorem expect_sum_units_smul_pow_four_le (a : ι → ℝ) :
    (𝔼 ε : ι → ℤˣ, (∑ i, (ε i : ℝ) * a i) ^ 4) ≤ 3 * ‖WithLp.toLp 2 a‖ ^ 4 := by
  rw [expect_sum_units_smul_pow_four]
  have h2 : ‖WithLp.toLp 2 a‖ ^ 2 = ∑ i, a i ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using PiLp.norm_sq_eq_of_L2 (fun _ : ι ↦ ℝ) (WithLp.toLp 2 a)
  have h4 : ‖WithLp.toLp 2 a‖ ^ 4 = (∑ i, a i ^ 2) ^ 2 := by rw [← h2]; ring
  have hpos : 0 ≤ ∑ i, a i ^ 4 := sum_nonneg fun _ _ ↦ by positivity
  linarith

/-- **Sharp Gaussian even-moment scalar Khintchine inequality.** For every `m : ℕ` and every
finite real family `a : ι → ℝ`,
`𝔼_ε |∑ i, ε_i a_i|^(2m) ≤ oddDoubleFactorial m * ‖a‖_2^(2m)`. -/
theorem expect_abs_sum_units_smul_pow_two_mul_le (m : ℕ) (a : ι → ℝ) :
    (𝔼 ε : ι → ℤˣ, |∑ i, ε i • a i| ^ (2 * m)) ≤
      oddDoubleFactorial m * ‖WithLp.toLp 2 a‖ ^ (2 * m) := by
  have hfin : ∀ (n k : ℕ) (b : Fin n → ℝ),
      (𝔼 ε : Fin n → ℤˣ, (∑ i, ε i • b i) ^ (2 * k)) ≤
        oddDoubleFactorial k * (∑ i, b i ^ 2) ^ k := by
    intro n
    induction n with
    | zero =>
      intro k b
      cases k <;> simp [zero_pow (by omega : 2 * (_ + 1) ≠ 0)]
    | succ n ih =>
      intro k b
      rw [expect_fin_succ_units b fun s : ℝ ↦ s ^ (2 * k)]
      set b' : Fin n → ℝ := fun i ↦ b i.succ
      set A : ℝ := ∑ i : Fin n, b' i ^ 2
      have hA : 0 ≤ A := sum_nonneg fun _ _ ↦ sq_nonneg _
      simp_rw [add_pow_two_mul_add_sub_pow_two_mul _ _ k, expect_sum_comm]
      calc ∑ j ∈ range (k + 1),
            𝔼 ε : Fin n → ℤˣ,
              ((2 * k).choose (2 * j) : ℝ) * (∑ i, ε i • b' i) ^ (2 * (k - j)) * b 0 ^ (2 * j)
          ≤ ∑ j ∈ range (k + 1),
              ((2 * k).choose (2 * j) : ℝ) * b 0 ^ (2 * j) *
                (oddDoubleFactorial (k - j) * A ^ (k - j)) := by
            refine sum_le_sum fun j _ ↦ ?_
            have heq : (𝔼 ε : Fin n → ℤˣ,
                ((2 * k).choose (2 * j) : ℝ) * (∑ i, ε i • b' i) ^ (2 * (k - j)) * b 0 ^ (2 * j)) =
                ((2 * k).choose (2 * j) : ℝ) * b 0 ^ (2 * j) *
                  𝔼 ε : Fin n → ℤˣ, (∑ i, ε i • b' i) ^ (2 * (k - j)) := by
              rw [mul_expect]; exact expect_congr rfl fun _ _ ↦ by ring
            rw [heq]
            exact mul_le_mul_of_nonneg_left (ih (k - j) b') (by rw [pow_mul]; positivity)
        _ ≤ ∑ j ∈ range (k + 1),
              oddDoubleFactorial k * ((b 0 ^ 2) ^ j * A ^ (k - j) * (k.choose j : ℝ)) := by
            refine sum_le_sum fun j hj ↦ ?_
            have hch := choose_two_mul_mul_oddDoubleFactorial_le
              (Nat.lt_succ_iff.1 (mem_range.1 hj))
            calc ((2 * k).choose (2 * j) : ℝ) * b 0 ^ (2 * j) *
                  (oddDoubleFactorial (k - j) * A ^ (k - j))
                = (((2 * k).choose (2 * j) : ℝ) * oddDoubleFactorial (k - j)) *
                    ((b 0 ^ 2) ^ j * A ^ (k - j)) := by rw [pow_mul]; ring
              _ ≤ (oddDoubleFactorial k * (k.choose j : ℝ)) * ((b 0 ^ 2) ^ j * A ^ (k - j)) :=
                  mul_le_mul_of_nonneg_right hch (by positivity)
              _ = oddDoubleFactorial k * ((b 0 ^ 2) ^ j * A ^ (k - j) * (k.choose j : ℝ)) := by ring
        _ = oddDoubleFactorial k * (∑ i : Fin (n + 1), b i ^ 2) ^ k := by
            rw [← mul_sum, ← add_pow (b 0 ^ 2) A k, Fin.sum_univ_succ (fun i ↦ b i ^ 2)]
  let e := Fintype.equivFin ι
  have h := hfin (Fintype.card ι) m (a ∘ e.symm)
  have hlhs : (𝔼 ε : Fin (Fintype.card ι) → ℤˣ, (∑ i, ε i • (a ∘ e.symm) i) ^ (2 * m)) =
      𝔼 ε : ι → ℤˣ, |∑ i, ε i • a i| ^ (2 * m) := by
    refine Fintype.expect_equiv (e.symm.arrowCongr (Equiv.refl ℤˣ)) _ _ fun δ ↦ ?_
    rw [pow_mul, ← sq_abs, ← pow_mul, ← e.symm.sum_comp]; simp
  have h2 : ‖WithLp.toLp 2 a‖ ^ 2 = ∑ i : ι, a i ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using PiLp.norm_sq_eq_of_L2 (fun _ : ι ↦ ℝ) (WithLp.toLp 2 a)
  have h2_comp : ∑ i, (a ∘ e.symm) i ^ 2 = ∑ i, a i ^ 2 := e.symm.sum_comp (fun x ↦ a x ^ 2)
  rwa [hlhs, h2_comp, ← h2, ← pow_mul] at h

end ScalarMoments

end TauCeti

end
