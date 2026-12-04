module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Additive Characters and Complete Quadratic Gauss Sums

Elementary infrastructure (under standard Lean axioms) for standard additive characters modulo
$q \ge 1$ and complete linear-plus-quadratic Gauss sums
$$G(q, b, h) = \sum_{r=0}^{q-1} e\!\left(\frac{b r^2 + h r}{q}\right):$$

1. **Standard additive characters** (`addCharZMod`): homomorphism properties, periodicity, unit
   norm, scaling, and finite orthogonality modulo $q \ge 1$.
2. **Complete quadratic Gauss sums** (`quadGaussSum`): shift and unit-scaling identities, general
   squaring bound $\|G(q, b, h)\| \le \sqrt{2 q \gcd(q, |b|)}$, exact odd-coprime norm
   $\|G(q, b, h)\|^2 = q$, Chinese Remainder Theorem factorization, and exact prime-power
   evaluations for $h = 0$.

## Main definitions

- `PaperLib.NumberTheory.RomanoffSumset.addCharZMod`: standard additive character $e(n / q)$.
- `PaperLib.NumberTheory.RomanoffSumset.quadGaussSum`: complete Gauss sum $G(q, b, h)$.

## Main results

- `PaperLib.NumberTheory.RomanoffSumset.sum_addCharZMod_range`: finite orthogonality modulo $q$.
- `PaperLib.NumberTheory.RomanoffSumset.norm_quadGaussSum_le`: general squaring bound for
  `quadGaussSum`.
- `PaperLib.NumberTheory.RomanoffSumset.norm_sq_quadGaussSum_of_odd_coprime`: exact norm for odd
  $q$ coprime to $b$.
- `PaperLib.NumberTheory.RomanoffSumset.quadGaussSum_mul_of_coprime`: CRT factorization of
  `quadGaussSum`.
- `PaperLib.NumberTheory.RomanoffSumset.quadGaussSum_prime_pow_add_two`,
  `PaperLib.NumberTheory.RomanoffSumset.norm_sq_quadGaussSum_two_pow`,
  `PaperLib.NumberTheory.RomanoffSumset.quadGaussSum_two_pow_add_two`: prime-power evaluations at
  $h = 0$.

## References

- H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53, 2004.
-/

public section

namespace PaperLib.NumberTheory.RomanoffSumset

open Finset

/-! ### 1. Standard Additive Character Modulo `q` -/

/-- Standard additive character `e(n / q) = exp (2 π i n / q)`. -/
noncomputable def addCharZMod (q : ℕ) (n : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (q : ℂ))

/-- Definitional equality for `addCharZMod`. -/
theorem addCharZMod_def (q : ℕ) (n : ℤ) :
    addCharZMod q n = Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (q : ℂ)) := by rfl

/-- The standard additive character evaluates to `1` at `0`. -/
@[simp] theorem addCharZMod_zero (q : ℕ) : addCharZMod q 0 = 1 := by simp [addCharZMod]

/-- Additivity of `addCharZMod`. -/
theorem addCharZMod_add (q : ℕ) (m n : ℤ) :
    addCharZMod q (m + n) = addCharZMod q m * addCharZMod q n := by
  rw [addCharZMod, addCharZMod, addCharZMod, ← Complex.exp_add]; congr 1; push_cast; ring

/-- Negation property of `addCharZMod`. -/
theorem addCharZMod_neg (q : ℕ) (n : ℤ) :
    addCharZMod q (-n) = (addCharZMod q n)⁻¹ := by
  rw [addCharZMod, addCharZMod, ← Complex.exp_neg]; congr 1; push_cast; ring

/-- Complex conjugation of `addCharZMod` negates the argument. -/
theorem star_addCharZMod (q : ℕ) (n : ℤ) : star (addCharZMod q n) = addCharZMod q (-n) := by
  rw [addCharZMod, addCharZMod, Complex.star_def, ← Complex.exp_conj]
  congr 1; simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]

/-- `addCharZMod` has unit norm. -/
@[simp] theorem norm_addCharZMod (q : ℕ) (n : ℤ) : ‖addCharZMod q n‖ = 1 := by
  rw [addCharZMod]
  have h : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / (q : ℂ) =
      ((2 * Real.pi * (n : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp, Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero]

/-- `addCharZMod q` vanishes on integer multiples of `q`. -/
theorem addCharZMod_mul_self (q : ℕ) (k : ℤ) : addCharZMod q ((q : ℤ) * k) = 1 := by
  by_cases hq : q = 0
  · subst hq; simp [addCharZMod]
  · have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    rw [addCharZMod]
    have h : 2 * (Real.pi : ℂ) * Complex.I * ((q : ℤ) * k : ℤ) / (q : ℂ) =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hqC]
    rw [h]; exact Complex.exp_int_mul_two_pi_mul_I k

/-- `addCharZMod q` depends only on the residue class modulo `q`. -/
theorem addCharZMod_eq_of_dvd_sub {q : ℕ} {m n : ℤ} (h : (q : ℤ) ∣ m - n) :
    addCharZMod q m = addCharZMod q n := by
  rcases h with ⟨k, hk⟩
  rw [show m = n + (q : ℤ) * k by omega, addCharZMod_add, addCharZMod_mul_self, mul_one]

/-- Scaling both modulus and numerator by a nonzero factor preserves `addCharZMod`. -/
theorem addCharZMod_mul_left {d : ℕ} (hd : d ≠ 0) (q : ℕ) (n : ℤ) :
    addCharZMod (d * q) ((d : ℤ) * n) = addCharZMod q n := by
  rw [addCharZMod, addCharZMod]; congr 1
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  push_cast; field_simp [hdC]

/-- For `1 ≤ q`, `addCharZMod q n = 1` if and only if `(q : ℤ) ∣ n`. -/
theorem addCharZMod_eq_one_iff {q : ℕ} (hq : 1 ≤ q) (n : ℤ) :
    addCharZMod q n = 1 ↔ (q : ℤ) ∣ n := by
  constructor
  · intro h
    rw [addCharZMod, Complex.exp_eq_one_iff] at h
    rcases h with ⟨k, hk⟩
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : ((n : ℂ) / (q : ℂ)) * (2 * Real.pi * Complex.I) =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [← hk]; ring
    have h3 : (n : ℂ) = (q : ℂ) * (k : ℂ) := by
      rw [← mul_right_cancel₀ hpi h1, mul_div_cancel₀ _ hqC]
    exact ⟨k, by exact_mod_cast h3⟩
  · rintro ⟨k, rfl⟩; exact addCharZMod_mul_self q k

/-- Finite orthogonality of `addCharZMod q` over `Finset.range q`. -/
theorem sum_addCharZMod_range {q : ℕ} (hq : 1 ≤ q) (k : ℤ) :
    ∑ r ∈ Finset.range q, addCharZMod q (k * (r : ℤ)) =
      if (q : ℤ) ∣ k then (q : ℂ) else 0 := by
  have hpow : ∀ r : ℕ, addCharZMod q (k * (r : ℤ)) = (addCharZMod q k) ^ r := by
    intro r; induction r with
    | zero => simp
    | succ r ih =>
      rw [show k * ((r + 1 : ℕ) : ℤ) = k * (r : ℤ) + k by push_cast; ring,
        addCharZMod_add, ih, pow_succ]
  simp_rw [hpow]
  by_cases hdiv : (q : ℤ) ∣ k
  · simp [hdiv, (addCharZMod_eq_one_iff hq k).mpr hdiv]
  · simp only [hdiv, ↓reduceIte]
    have hne : addCharZMod q k ≠ 1 := mt (addCharZMod_eq_one_iff hq k).mp hdiv
    have hgeom := geom_sum_mul (addCharZMod q k) q
    rw [show (addCharZMod q k) ^ q = 1 by rw [← hpow q, mul_comm]; exact addCharZMod_mul_self q k,
      sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne)

/-! ### 1a. Internal `ZMod` Bridges and Sum Helpers -/

private noncomputable def eMod (q : ℕ) (x : ZMod q) : ℂ := addCharZMod q (ZMod.val x : ℤ)

private theorem addCharZMod_eq_of_zmod_eq {q : ℕ} {m n : ℤ} (h : (m : ZMod q) = (n : ZMod q)) :
    addCharZMod q m = addCharZMod q n :=
  addCharZMod_eq_of_dvd_sub ((ZMod.intCast_eq_intCast_iff_dvd_sub n m q).mp h.symm)

private theorem eMod_intCast {q : ℕ} [NeZero q] (n : ℤ) :
    eMod q (n : ZMod q) = addCharZMod q n := addCharZMod_eq_of_zmod_eq (by simp)

private theorem eMod_natCast {q : ℕ} [NeZero q] (n : ℕ) :
    eMod q (n : ZMod q) = addCharZMod q (n : ℤ) := by simpa using eMod_intCast (q := q) (n : ℤ)

private theorem eMod_add {q : ℕ} [NeZero q] (x y : ZMod q) :
    eMod q (x + y) = eMod q x * eMod q y := by
  rw [eMod, eMod, eMod, ← addCharZMod_add]; exact addCharZMod_eq_of_zmod_eq (by simp)

private theorem sum_range_eq_sum_zmod {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    ∑ r ∈ Finset.range q, f (r : ZMod q) = ∑ x : ZMod q, f x := by
  refine Finset.sum_bij (fun r _ ↦ (r : ZMod q)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
  · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_range] at hr₁ hr₂
    simpa [ZMod.val_natCast_of_lt hr₁, ZMod.val_natCast_of_lt hr₂] using congrArg ZMod.val h
  · intro x _; exact ⟨ZMod.val x, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩

private theorem sum_range_mul {m n : ℕ} (hm : 0 < m) (f : ℕ → ℂ) :
    ∑ x ∈ Finset.range (m * n), f x =
      ∑ x₀ ∈ Finset.range m, ∑ y ∈ Finset.range n, f (x₀ + m * y) := by
  rw [← Finset.sum_product']; symm
  refine Finset.sum_bij (fun p _ ↦ p.1 + m * p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp; rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [Finset.mem_range]; nlinarith
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
    have h1 : p₁.1 = p₂.1 := by
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp₁.1, Nat.mod_eq_of_lt hp₂.1] using
        congrArg (· % m) heq
    exact Prod.ext h1 (mul_left_cancel₀ (ne_of_gt hm) (by omega))
  · intro x hx; rw [Finset.mem_range] at hx
    refine ⟨(x % m, x / m), ?_, by rw [add_comm, Nat.div_add_mod]⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨Nat.mod_lt _ hm, (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [mul_comm] using hx)⟩

private theorem sum_filter_dvd_mul {d n : ℕ} (hd : 0 < d) (f : ℕ → ℂ) :
    ∑ x ∈ (Finset.range (d * n)).filter (fun x ↦ d ∣ x), f x =
      ∑ z ∈ Finset.range n, f (d * z) := by
  symm
  refine Finset.sum_bij (fun z _ ↦ d * z) ?_ (fun _ _ _ _ h ↦ mul_left_cancel₀ (ne_of_gt hd) h)
    ?_ (fun _ _ ↦ rfl)
  · intro z hz; rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hz) hd, dvd_mul_right d z⟩
  · intro x hx; rw [Finset.mem_filter, Finset.mem_range] at hx
    rcases hx.2 with ⟨z, rfl⟩
    exact ⟨z, Finset.mem_range.mpr (Nat.lt_of_mul_lt_mul_left hx.1), rfl⟩

private theorem chineseRemainder_fst {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (hcop : Nat.Coprime q₁ q₂)
    (x : ZMod (q₁ * q₂)) : (ZMod.chineseRemainder hcop x).1 = ZMod.cast x := by
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.cast_natCast (dvd_mul_right q₁ q₂)]; rfl

private theorem chineseRemainder_snd {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (hcop : Nat.Coprime q₁ q₂)
    (x : ZMod (q₁ * q₂)) : (ZMod.chineseRemainder hcop x).2 = ZMod.cast x := by
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.cast_natCast (dvd_mul_left q₂ q₁)]; rfl

private theorem eMod_mul_of_coprime {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (hcop : Nat.Coprime q₁ q₂)
    (x : ZMod (q₁ * q₂)) :
    eMod (q₁ * q₂) x =
      eMod q₁ ((q₂ : ZMod q₁)⁻¹ * ZMod.cast x) * eMod q₂ ((q₁ : ZMod q₂)⁻¹ * ZMod.cast x) := by
  have : NeZero (q₁ * q₂) := ⟨Nat.mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  set y₁ : ZMod q₁ := (q₂ : ZMod q₁)⁻¹ * ZMod.cast x
  set y₂ : ZMod q₂ := (q₁ : ZMod q₂)⁻¹ * ZMod.cast x
  have hcrt : x = ((q₂ * ZMod.val y₁ + q₁ * ZMod.val y₂ : ℕ) : ZMod (q₁ * q₂)) := by
    apply (ZMod.chineseRemainder hcop).injective
    have hu1 : IsUnit (q₂ : ZMod q₁) := (ZMod.isUnit_iff_coprime q₂ q₁).mpr hcop.symm
    have hu2 : IsUnit (q₁ : ZMod q₂) := (ZMod.isUnit_iff_coprime q₁ q₂).mpr hcop
    apply Prod.ext
    · rw [chineseRemainder_fst, map_natCast]
      change ZMod.cast x = ((q₂ * ZMod.val y₁ + q₁ * ZMod.val y₂ : ℕ) : ZMod q₁)
      push_cast; rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
      simp only [y₁, ← mul_assoc, ZMod.mul_inv_of_unit _ hu1, one_mul]
    · rw [chineseRemainder_snd, map_natCast]
      change ZMod.cast x = ((q₂ * ZMod.val y₁ + q₁ * ZMod.val y₂ : ℕ) : ZMod q₂)
      push_cast; rw [ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]
      simp only [y₂, ← mul_assoc, ZMod.mul_inv_of_unit _ hu2, one_mul]
  rw [hcrt, eMod_natCast]; push_cast
  rw [addCharZMod_add, mul_comm q₁ q₂, addCharZMod_mul_left (NeZero.ne q₂) q₁,
    mul_comm q₂ q₁, addCharZMod_mul_left (NeZero.ne q₁) q₂]; rfl

/-! ### 2. Complete Quadratic Gauss Sums -/

/-- Complete linear-plus-quadratic Gauss sum `G(q, b, h) = ∑_{r < q} e((b r^2 + h r) / q)`. -/
noncomputable def quadGaussSum (q : ℕ) (b h : ℤ) : ℂ :=
  ∑ r ∈ Finset.range q, addCharZMod q (b * (r : ℤ) ^ 2 + h * (r : ℤ))

/-- Definitional equality for `quadGaussSum`. -/
theorem quadGaussSum_def (q : ℕ) (b h : ℤ) :
    quadGaussSum q b h = ∑ r ∈ Finset.range q, addCharZMod q (b * (r : ℤ) ^ 2 + h * (r : ℤ)) := by
  rfl

/-- At modulus `1`, `quadGaussSum` equals `1`. -/
@[simp] theorem quadGaussSum_one (b h : ℤ) : quadGaussSum 1 b h = 1 := by simp [quadGaussSum]

private theorem quadGaussSum_eq_sum_zmod {q : ℕ} [NeZero q] (b h : ℤ) :
    quadGaussSum q b h = ∑ x : ZMod q, eMod q ((b : ZMod q) * x ^ 2 + (h : ZMod q) * x) := by
  rw [quadGaussSum, ← sum_range_eq_sum_zmod]
  refine Finset.sum_congr rfl fun r _ ↦ by rw [← eMod_intCast]; congr 1; push_cast; ring

/-- `quadGaussSum q b h` depends only on `b` and `h` modulo `q`. -/
theorem quadGaussSum_congr_mod {q : ℕ} {b₁ b₂ h₁ h₂ : ℤ}
    (hb : (q : ℤ) ∣ b₁ - b₂) (hh : (q : ℤ) ∣ h₁ - h₂) :
    quadGaussSum q b₁ h₁ = quadGaussSum q b₂ h₂ := by
  refine Finset.sum_congr rfl fun r _ ↦ addCharZMod_eq_of_dvd_sub ?_
  rw [show b₁ * (r : ℤ) ^ 2 + h₁ * (r : ℤ) - (b₂ * (r : ℤ) ^ 2 + h₂ * (r : ℤ)) =
      (b₁ - b₂) * (r : ℤ) ^ 2 + (h₁ - h₂) * (r : ℤ) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hb _) (dvd_mul_of_dvd_left hh _)

/-- Shifting the summation variable by `s` in `quadGaussSum`. -/
theorem quadGaussSum_shift {q : ℕ} [NeZero q] (b h s : ℤ) :
    quadGaussSum q b h =
      addCharZMod q (b * s ^ 2 + h * s) * quadGaussSum q b (2 * b * s + h) := by
  rw [quadGaussSum_eq_sum_zmod, quadGaussSum_eq_sum_zmod, Finset.mul_sum, ← eMod_intCast,
    ← Equiv.sum_comp (Equiv.addRight (s : ZMod q))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← eMod_add]; congr 1; simp only [Equiv.coe_addRight]; push_cast; ring

/-- Scaling the summation variable by a unit `c` coprime to `q` preserves `quadGaussSum`. -/
theorem quadGaussSum_mul_sq_of_coprime {q c : ℕ} [NeZero q] (hcop : Nat.Coprime c q)
    (b h : ℤ) : quadGaussSum q (b * (c : ℤ) ^ 2) (h * (c : ℤ)) = quadGaussSum q b h := by
  rw [quadGaussSum_eq_sum_zmod, quadGaussSum_eq_sum_zmod]; symm
  rw [← Equiv.sum_comp (Units.mulLeft (ZMod.unitOfCoprime c hcop))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1; simp only [Units.mulLeft_apply, ZMod.coe_unitOfCoprime]; push_cast; ring

private theorem quadGaussSum_mul_star {q : ℕ} (hq : 1 ≤ q) (b h : ℤ) :
    quadGaussSum q b h * star (quadGaussSum q b h) =
      ∑ t ∈ Finset.range q, addCharZMod q (b * (t : ℤ) ^ 2 + h * (t : ℤ)) *
        (if (q : ℤ) ∣ 2 * b * (t : ℤ) then (q : ℂ) else 0) := by
  have : NeZero q := ⟨by omega⟩
  have h1 : star (quadGaussSum q b h) =
      ∑ s ∈ Finset.range q, addCharZMod q (-(b * (s : ℤ) ^ 2 + h * (s : ℤ))) := by
    rw [quadGaussSum, star_sum]; exact Finset.sum_congr rfl fun s _ ↦ star_addCharZMod q _
  rw [h1, Finset.mul_sum]
  trans (∑ s ∈ Finset.range q, ∑ t ∈ Finset.range q,
      addCharZMod q (b * (t : ℤ) ^ 2 + h * (t : ℤ)) *
        addCharZMod q (2 * b * (t : ℤ) * (s : ℤ)))
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [quadGaussSum_shift b h (s : ℤ), mul_assoc, mul_comm (quadGaussSum q b _), ← mul_assoc,
      ← addCharZMod_add, add_neg_cancel, addCharZMod_zero, one_mul, quadGaussSum]
    refine Finset.sum_congr rfl fun t _ ↦ by rw [← addCharZMod_add]; congr 1; ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ by
      rw [← Finset.mul_sum, sum_addCharZMod_range hq (2 * b * (t : ℤ))]

private theorem card_filter_dvd_mul_range {q : ℕ} (hq : 1 ≤ q) (c : ℤ) :
    ((Finset.range q).filter (fun t : ℕ ↦ (q : ℤ) ∣ c * (t : ℤ))).card = Nat.gcd q c.natAbs := by
  set g := Nat.gcd q c.natAbs
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  set q' := q / g
  have hqq' : q' * g = q := Nat.div_mul_cancel (Nat.gcd_dvd_left q c.natAbs)
  have hq'_pos : 0 < q' := by nlinarith
  have hcop : Nat.Coprime q' (c.natAbs / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hiff : ∀ t : ℕ, (q : ℤ) ∣ c * (t : ℤ) ↔ q' ∣ t := fun t ↦ by
    have hnat : (q : ℤ) ∣ c * (t : ℤ) ↔ q ∣ c.natAbs * t := by
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    rw [hnat, ← hqq', show c.natAbs * t = ((c.natAbs / g) * t) * g by
      have := Nat.div_mul_cancel (Nat.gcd_dvd_right q c.natAbs); nlinarith,
      mul_dvd_mul_iff_right (ne_of_gt hg_pos)]
    exact hcop.dvd_mul_left
  have hset : (Finset.range q).filter (fun t : ℕ ↦ (q : ℤ) ∣ c * (t : ℤ)) =
      (Finset.range g).image (fun k ↦ q' * k) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, hiff]
    exact ⟨fun ⟨ht, k, h⟩ ↦ ⟨k, by nlinarith, h.symm⟩, fun ⟨k, hk, h⟩ ↦ ⟨by nlinarith, k, h.symm⟩⟩
  rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦ mul_left_cancel₀ (ne_of_gt hq'_pos) h),
    Finset.card_range]

/-- General squaring bound for complete quadratic Gauss sums:
`‖quadGaussSum q b h‖ ≤ Real.sqrt (2 * q * gcd(q, |b|))`. -/
theorem norm_quadGaussSum_le {q : ℕ} (hq : 1 ≤ q) (b h : ℤ) :
    ‖quadGaussSum q b h‖ ≤ Real.sqrt (2 * (q : ℝ) * (Nat.gcd q b.natAbs : ℝ)) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [show ‖quadGaussSum q b h‖ ^ 2 = ‖quadGaussSum q b h * star (quadGaussSum q b h)‖ by
      rw [norm_mul, norm_star, sq], quadGaussSum_mul_star hq b h]
  calc ‖∑ t ∈ Finset.range q, addCharZMod q (b * (t : ℤ) ^ 2 + h * (t : ℤ)) *
          (if (q : ℤ) ∣ 2 * b * (t : ℤ) then (q : ℂ) else 0)‖
      ≤ ∑ t ∈ Finset.range q, ‖addCharZMod q (b * (t : ℤ) ^ 2 + h * (t : ℤ)) *
          (if (q : ℤ) ∣ 2 * b * (t : ℤ) then (q : ℂ) else 0)‖ := norm_sum_le _ _
    _ = (Nat.gcd q (2 * b).natAbs : ℝ) * (q : ℝ) := by
        rw [← card_filter_dvd_mul_range hq (2 * b), ← nsmul_eq_mul, ← Finset.sum_const,
          Finset.sum_filter]
        refine Finset.sum_congr rfl fun t _ ↦ by
          rw [norm_mul, norm_addCharZMod, one_mul]; split_ifs <;> simp
    _ ≤ (2 * Nat.gcd q b.natAbs : ℝ) * (q : ℝ) := by
        have hdvd : Nat.gcd q (2 * b).natAbs ∣ 2 * Nat.gcd q b.natAbs := by
          rw [show (2 * b).natAbs = 2 * b.natAbs by simp [Int.natAbs_mul], ← Nat.gcd_mul_left]
          exact Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2) (Nat.gcd_dvd_right _ _)
        have hle : (Nat.gcd q (2 * b).natAbs : ℝ) ≤ (2 * Nat.gcd q b.natAbs : ℝ) := by
          exact_mod_cast Nat.le_of_dvd
            (Nat.mul_pos (by decide) (Nat.gcd_pos_of_pos_left _ (by omega))) hdvd
        gcongr
    _ = 2 * (q : ℝ) * (Nat.gcd q b.natAbs : ℝ) := by ring

/-- For odd `q ≥ 1` coprime to `b`, the complete Gauss sum has exact squared norm `q`. -/
theorem norm_sq_quadGaussSum_of_odd_coprime {q : ℕ} (hq : 1 ≤ q) (hodd : Odd q)
    {b : ℤ} (hcop : Nat.Coprime q b.natAbs) (h : ℤ) :
    ‖quadGaussSum q b h‖ ^ 2 = (q : ℝ) := by
  rw [show ‖quadGaussSum q b h‖ ^ 2 = ‖quadGaussSum q b h * star (quadGaussSum q b h)‖ by
      rw [norm_mul, norm_star, sq], quadGaussSum_mul_star hq b h]
  have hcop2 : Nat.Coprime q (2 * b).natAbs := by
    rw [Int.natAbs_mul]; exact (Nat.coprime_two_right.mpr hodd).mul_right hcop
  have hsingle : ∑ t ∈ Finset.range q, addCharZMod q (b * (t : ℤ) ^ 2 + h * (t : ℤ)) *
      (if (q : ℤ) ∣ 2 * b * (t : ℤ) then (q : ℂ) else 0) = (q : ℂ) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro t ht ht0
      have hndvd : ¬ ((q : ℤ) ∣ 2 * b * (t : ℤ)) := fun hd ↦ by
        have hdnat : q ∣ (2 * b).natAbs * t := by
          simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hd
        exact ht0 (Nat.eq_zero_of_dvd_of_lt
          (hcop2.dvd_of_dvd_mul_left hdnat) (Finset.mem_range.mp ht))
      simp [hndvd]
    · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
  rw [hsingle, Complex.norm_natCast]

/-- Chinese Remainder Theorem factorization of `quadGaussSum`. -/
theorem quadGaussSum_mul_of_coprime {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hcop : Nat.Coprime q₁ q₂) (b h : ℤ) :
    quadGaussSum (q₁ * q₂) b h =
      quadGaussSum q₁ (b * (q₂ : ℤ)) h * quadGaussSum q₂ (b * (q₁ : ℤ)) h := by
  have : NeZero q₁ := ⟨by omega⟩; have : NeZero q₂ := ⟨by omega⟩
  have : NeZero (q₁ * q₂) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  rw [quadGaussSum_eq_sum_zmod, quadGaussSum_eq_sum_zmod, quadGaussSum_eq_sum_zmod]
  let e := ZMod.chineseRemainder hcop
  rw [← Equiv.sum_comp e.symm.toEquiv, Fintype.sum_prod_type]
  have hterm : ∀ x₁ : ZMod q₁, ∀ x₂ : ZMod q₂,
      eMod (q₁ * q₂) ((b : ZMod (q₁ * q₂)) * (e.symm (x₁, x₂)) ^ 2 +
        (h : ZMod (q₁ * q₂)) * e.symm (x₁, x₂)) =
      eMod q₁ ((q₂ : ZMod q₁)⁻¹ * ((b : ZMod q₁) * x₁ ^ 2 + (h : ZMod q₁) * x₁)) *
      eMod q₂ ((q₁ : ZMod q₂)⁻¹ * ((b : ZMod q₂) * x₂ ^ 2 + (h : ZMod q₂) * x₂)) := fun x₁ x₂ ↦ by
    rw [eMod_mul_of_coprime hcop]
    have hc1 : ZMod.cast (e.symm (x₁, x₂)) = x₁ := by
      rw [← chineseRemainder_fst hcop]; exact congrArg Prod.fst (e.apply_symm_apply (x₁, x₂))
    have hc2 : ZMod.cast (e.symm (x₁, x₂)) = x₂ := by
      rw [← chineseRemainder_snd hcop]; exact congrArg Prod.snd (e.apply_symm_apply (x₁, x₂))
    congr 1
    · congr 2
      change ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) _ = _
      simp only [map_add, map_mul, map_pow, map_intCast, ZMod.castHom_apply, hc1]
    · congr 2
      change ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) _ = _
      simp only [map_add, map_mul, map_pow, map_intCast, ZMod.castHom_apply, hc2]
  trans (∑ x₁ : ZMod q₁, ∑ x₂ : ZMod q₂,
      eMod q₁ ((q₂ : ZMod q₁)⁻¹ * ((b : ZMod q₁) * x₁ ^ 2 + (h : ZMod q₁) * x₁)) *
      eMod q₂ ((q₁ : ZMod q₂)⁻¹ * ((b : ZMod q₂) * x₂ ^ 2 + (h : ZMod q₂) * x₂)))
  · exact Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ hterm x₁ x₂
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hfac : ∀ {m n : ℕ} [NeZero m] (hc : Nat.Coprime n m),
      ∑ x : ZMod m, eMod m ((n : ZMod m)⁻¹ * ((b : ZMod m) * x ^ 2 + (h : ZMod m) * x)) =
      ∑ x : ZMod m, eMod m (((b * (n : ℤ) : ℤ) : ZMod m) * x ^ 2 + (h : ZMod m) * x) := by
    intro m n _ hc
    rw [← Equiv.sum_comp (Units.mulLeft (ZMod.unitOfCoprime n hc))]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    congr 1; simp only [Units.mulLeft_apply, ZMod.coe_unitOfCoprime, Int.cast_mul, Int.cast_natCast]
    have h1 : (n : ZMod m)⁻¹ * (n : ZMod m) = 1 := by
      rw [mul_comm, ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime n m).mpr hc)]
    linear_combination ((b : ZMod m) * (n : ZMod m) * y ^ 2 + (h : ZMod m) * y) * h1
  rw [hfac hcop.symm, hfac hcop]

/-! ### 2a. Exact Prime-Power Evaluations of `quadGaussSum` for `h = 0` -/

/-- For an odd prime `p` not dividing `b`, `G(p^(r+2), b, 0) = p * G(p^r, b, 0)`. -/
theorem quadGaussSum_prime_pow_add_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {b : ℤ}
    (hb : ¬ (p : ℤ) ∣ b) (r : ℕ) :
    quadGaussSum (p ^ (r + 2)) b 0 = (p : ℂ) * quadGaussSum (p ^ r) b 0 := by
  have hpr1_pos : 0 < p ^ (r + 1) := pow_pos hp.pos _
  rw [quadGaussSum, show p ^ (r + 2) = p ^ (r + 1) * p from pow_succ p (r + 1),
    sum_range_mul hpr1_pos]
  have hinner : ∀ x₀ ∈ Finset.range (p ^ (r + 1)),
      ∑ y ∈ Finset.range p, addCharZMod (p ^ (r + 1) * p)
        (b * ((x₀ + p ^ (r + 1) * y : ℕ) : ℤ) ^ 2 + 0 * ((x₀ + p ^ (r + 1) * y : ℕ) : ℤ)) =
      if p ∣ x₀ then (p : ℂ) * addCharZMod (p ^ (r + 2)) (b * (x₀ : ℤ) ^ 2) else 0 := by
    intro x₀ _
    have hterm : ∀ y : ℕ, addCharZMod (p ^ (r + 1) * p)
        (b * ((x₀ + p ^ (r + 1) * y : ℕ) : ℤ) ^ 2 + 0 * ((x₀ + p ^ (r + 1) * y : ℕ) : ℤ)) =
        addCharZMod (p ^ (r + 2)) (b * (x₀ : ℤ) ^ 2) *
          addCharZMod p (2 * b * (x₀ : ℤ) * (y : ℤ)) := fun y ↦ by
      rw [zero_mul, add_zero, show b * ((x₀ + p ^ (r + 1) * y : ℕ) : ℤ) ^ 2 =
        b * (x₀ : ℤ) ^ 2 + ((p ^ (r + 1) : ℕ) : ℤ) * (2 * b * (x₀ : ℤ) * (y : ℤ)) +
        ((p ^ (r + 1) * p : ℕ) : ℤ) * (b * ((p ^ r : ℕ) : ℤ) * (y : ℤ) ^ 2) by push_cast; ring,
        addCharZMod_add, addCharZMod_mul_self, mul_one, addCharZMod_add,
        addCharZMod_mul_left (ne_of_gt hpr1_pos) p, ← pow_succ]
    simp_rw [hterm, ← Finset.mul_sum, sum_addCharZMod_range hp.one_le]
    have hdiv : (p : ℤ) ∣ 2 * b * (x₀ : ℤ) ↔ p ∣ x₀ := by
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      refine ⟨fun h ↦ ?_, fun hx ↦ dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hx) _⟩
      have h2 : ¬ (p : ℤ) ∣ 2 := fun h2 ↦ by
        have hle : p ≤ 2 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp h2)
        have hge : 2 ≤ p := hp.two_le; omega
      rcases hpZ.dvd_or_dvd h with h2b | hx
      · rcases hpZ.dvd_or_dvd h2b with h2' | hb'
        · exact absurd h2' h2
        · exact absurd hb' hb
      · exact Int.ofNat_dvd.mp hx
    simp only [hdiv]; split_ifs <;> ring
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, show p ^ (r + 1) = p * p ^ r by
    rw [pow_succ'], sum_filter_dvd_mul hp.pos, quadGaussSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  congr 1; simp only [zero_mul, add_zero]
  rw [show b * (((p * z : ℕ) : ℤ) ^ 2) = ((p ^ 2 : ℕ) : ℤ) * (b * (z : ℤ) ^ 2) by push_cast; ring,
    show p ^ (r + 2) = p ^ 2 * p ^ r by rw [← pow_add, add_comm],
    addCharZMod_mul_left (pow_ne_zero 2 hp.ne_zero) (p ^ r)]

/-- For an odd prime `p` not dividing `b`, `G(p^2, b, 0) = p`. -/
theorem quadGaussSum_prime_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {b : ℤ} (hb : ¬ (p : ℤ) ∣ b) :
    quadGaussSum (p ^ 2) b 0 = (p : ℂ) := by
  simpa using quadGaussSum_prime_pow_add_two hp hp2 hb 0

/-- For an odd prime `p` and `p ∤ b`, `‖G(p^r, b, 0)‖ ^ 2 = p ^ r`. -/
theorem quadGaussSum_zero_linear_prime_pow {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {b : ℤ} (hb : ¬ (p : ℤ) ∣ b) :
    ‖quadGaussSum (p ^ r) b 0‖ ^ 2 = ((p ^ r : ℕ) : ℝ) :=
  norm_sq_quadGaussSum_of_odd_coprime (Nat.one_le_pow r p hp.pos) (hp.odd_of_ne_two hp2).pow
    (Nat.Coprime.pow_left r (hp.coprime_iff_not_dvd.mpr fun hd ↦ hb (Int.natCast_dvd.mpr hd))) 0

/-- For odd `b`, `G(2, b, 0) = 0`. -/
theorem quadGaussSum_two_zero {b : ℤ} (hb : ¬ (2 : ℤ) ∣ b) : quadGaussSum 2 b 0 = 0 := by
  rw [quadGaussSum, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero, addCharZMod_zero, Nat.cast_one, one_pow, mul_one]
  rcases Int.emod_two_eq_zero_or_one b with h0 | h1
  · exact absurd (Int.dvd_of_emod_eq_zero h0) hb
  · have hb_eq : b = 1 + ((2 : ℕ) : ℤ) * (b / 2) := by omega
    rw [hb_eq, addCharZMod_add, addCharZMod_mul_self, mul_one, addCharZMod,
      show 2 * (Real.pi : ℂ) * Complex.I * (1 : ℤ) / (2 : ℕ) = Real.pi * Complex.I by
        push_cast; ring, Complex.exp_pi_mul_I]
    ring

/-- For odd `b` and `r ≥ 2`, `‖G(2^r, b, 0)‖ ^ 2 = 2 * 2^r`. -/
theorem norm_sq_quadGaussSum_two_pow {r : ℕ} (hr : 2 ≤ r) {b : ℤ} (hb : ¬ (2 : ℤ) ∣ b) :
    ‖quadGaussSum (2 ^ r) b 0‖ ^ 2 = 2 * ((2 ^ r : ℕ) : ℝ) := by
  have hq : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
  rw [show ‖quadGaussSum (2 ^ r) b 0‖ ^ 2 =
      ‖quadGaussSum (2 ^ r) b 0 * star (quadGaussSum (2 ^ r) b 0)‖ by
      rw [norm_mul, norm_star, sq], quadGaussSum_mul_star hq b 0]
  have hcop : Nat.Coprime (2 ^ (r - 1)) b.natAbs :=
    (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by
      have : ¬ 2 ∣ b.natAbs := fun h ↦ hb (Int.natCast_dvd.mpr h); omega))).pow_left _
  have hdiv : ∀ t : ℕ, ((2 ^ r : ℕ) : ℤ) ∣ 2 * b * (t : ℤ) ↔ 2 ^ (r - 1) ∣ t := fun t ↦ by
    have hnat : ((2 ^ r : ℕ) : ℤ) ∣ 2 * b * (t : ℤ) ↔ 2 ^ r ∣ 2 * b.natAbs * t := by
      simpa [Int.natAbs_mul] using (Int.natAbs_dvd_natAbs (a := ((2 ^ r : ℕ) : ℤ))
        (b := 2 * b * (t : ℤ))).symm
    rw [hnat, show 2 ^ r = 2 * 2 ^ (r - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)],
      mul_assoc, mul_dvd_mul_iff_left (by decide)]
    exact hcop.dvd_mul_left
  have hfilt : (Finset.range (2 ^ r)).filter (fun t : ℕ ↦ ((2 ^ r : ℕ) : ℤ) ∣ 2 * b * (t : ℤ)) =
      {0, 2 ^ (r - 1)} := by
    ext t; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    rw [Finset.mem_range, hdiv]
    refine ⟨fun ⟨ht, k, hk⟩ ↦ ?_, ?_⟩
    · have : 2 ^ (r - 1) * k < 2 ^ (r - 1) * 2 := by
        rw [← hk, ← pow_succ, Nat.sub_add_cancel (by omega)]; exact ht
      have hlt := lt_of_mul_lt_mul_left this (Nat.zero_le _)
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp [hk]
    · rintro (rfl | rfl)
      · exact ⟨Nat.pow_pos (by decide), dvd_zero _⟩
      · exact ⟨Nat.pow_lt_pow_right (by decide) (by omega), dvd_refl _⟩
  have hmid : addCharZMod (2 ^ r) (b * ((2 ^ (r - 1) : ℕ) : ℤ) ^ 2) = 1 := by
    rw [addCharZMod_eq_one_iff hq]
    refine ⟨b * ((2 ^ (r - 2) : ℕ) : ℤ), ?_⟩
    have hpowZ : ((2 ^ r : ℕ) : ℤ) * ((2 ^ (r - 2) : ℕ) : ℤ) =
        ((2 ^ (r - 1) : ℕ) : ℤ) ^ 2 := by
      exact_mod_cast (show 2 ^ r * 2 ^ (r - 2) = (2 ^ (r - 1)) ^ 2 by
        rw [← pow_add, ← pow_mul]; congr 1; omega)
    rw [← hpowZ]; ring
  have hval : ∑ t ∈ Finset.range (2 ^ r), addCharZMod (2 ^ r) (b * (t : ℤ) ^ 2 + 0 * (t : ℤ)) *
      (if ((2 ^ r : ℕ) : ℤ) ∣ 2 * b * (t : ℤ) then ((2 ^ r : ℕ) : ℂ) else 0) =
      ((2 * 2 ^ r : ℕ) : ℂ) := by
    trans (∑ t ∈ (Finset.range (2 ^ r)).filter (fun t : ℕ ↦ ((2 ^ r : ℕ) : ℤ) ∣ 2 * b * (t : ℤ)),
        addCharZMod (2 ^ r) (b * (t : ℤ) ^ 2) * ((2 ^ r : ℕ) : ℂ))
    · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> simp
    · rw [hfilt, Finset.sum_pair (Nat.ne_of_lt (pow_pos (by decide : 0 < 2) (r - 1))), hmid]
      simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        addCharZMod_zero, one_mul, Nat.cast_mul, Nat.cast_ofNat]; ring
  rw [hval, Complex.norm_natCast]; push_cast; ring

/-- For odd `b`, `‖G(4, b, 0)‖ ^ 2 = 8`. -/
theorem norm_sq_quadGaussSum_four_zero {b : ℤ} (hb : ¬ (2 : ℤ) ∣ b) :
    ‖quadGaussSum 4 b 0‖ ^ 2 = 8 := by
  have := norm_sq_quadGaussSum_two_pow (r := 2) (le_refl 2) hb; norm_num at this; exact this

/-- For odd `b` and `r ≥ 2`, `G(2^(r+2), b, 0) = 2 * G(2^r, b, 0)`. -/
theorem quadGaussSum_two_pow_add_two {r : ℕ} (hr : 2 ≤ r) {b : ℤ} (hb : ¬ (2 : ℤ) ∣ b) :
    quadGaussSum (2 ^ (r + 2)) b 0 = 2 * quadGaussSum (2 ^ r) b 0 := by
  have h2r_pos : 0 < 2 ^ r := pow_pos (by decide) r
  rw [quadGaussSum, show 2 ^ (r + 2) = 2 ^ r * 4 by rw [pow_add]; norm_num, sum_range_mul h2r_pos]
  have hinner : ∀ x₀ ∈ Finset.range (2 ^ r),
      ∑ y ∈ Finset.range 4, addCharZMod (2 ^ r * 4)
        (b * ((x₀ + 2 ^ r * y : ℕ) : ℤ) ^ 2 + 0 * ((x₀ + 2 ^ r * y : ℕ) : ℤ)) =
      if 2 ∣ x₀ then (4 : ℂ) * addCharZMod (2 ^ (r + 2)) (b * (x₀ : ℤ) ^ 2) else 0 := by
    intro x₀ _
    have hterm : ∀ y : ℕ, addCharZMod (2 ^ r * 4)
        (b * ((x₀ + 2 ^ r * y : ℕ) : ℤ) ^ 2 + 0 * ((x₀ + 2 ^ r * y : ℕ) : ℤ)) =
        addCharZMod (2 ^ (r + 2)) (b * (x₀ : ℤ) ^ 2) *
          addCharZMod 4 ((2 * b * (x₀ : ℤ)) * (y : ℤ)) := fun y ↦ by
      rw [zero_mul, add_zero]
      rcases Nat.pow_dvd_pow 2 (show r + 2 ≤ 2 * r by omega) with ⟨m, hm⟩
      have hmZ : ((2 ^ r : ℕ) : ℤ) ^ 2 = ((2 ^ r * 4 : ℕ) : ℤ) * (m : ℤ) := by
        rw [show 2 ^ r * 4 = 2 ^ (r + 2) by rw [pow_add]; norm_num]
        exact_mod_cast ((by rw [← pow_mul, mul_comm] : (2 ^ r) ^ 2 = 2 ^ (2 * r)).trans hm)
      have hexp : b * ((x₀ + 2 ^ r * y : ℕ) : ℤ) ^ 2 =
          b * (x₀ : ℤ) ^ 2 + ((2 ^ r : ℕ) : ℤ) * ((2 * b * (x₀ : ℤ)) * (y : ℤ)) +
          ((2 ^ r * 4 : ℕ) : ℤ) * (b * (m : ℤ) * (y : ℤ) ^ 2) := by
        calc b * ((x₀ + 2 ^ r * y : ℕ) : ℤ) ^ 2
            = b * (x₀ : ℤ) ^ 2 + ((2 ^ r : ℕ) : ℤ) * ((2 * b * (x₀ : ℤ)) * (y : ℤ)) +
              b * ((2 ^ r : ℕ) : ℤ) ^ 2 * (y : ℤ) ^ 2 := by push_cast; ring
          _ = _ := by rw [hmZ]; ring
      rw [hexp, addCharZMod_add, addCharZMod_mul_self, mul_one, addCharZMod_add,
        addCharZMod_mul_left (ne_of_gt h2r_pos) 4,
        show 2 ^ r * 4 = 2 ^ (r + 2) by rw [pow_add]; norm_num]
    simp_rw [hterm, ← Finset.mul_sum, sum_addCharZMod_range (q := 4) (by decide)]
    have hdiv : (4 : ℤ) ∣ 2 * b * (x₀ : ℤ) ↔ 2 ∣ x₀ := by
      refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨b * (k : ℤ), by rw [hk]; push_cast; ring⟩⟩
      rcases (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_or_dvd
        (⟨k, by linarith⟩ : (2 : ℤ) ∣ b * (x₀ : ℤ)) with hb' | hx
      · exact absurd hb' hb
      · exact Int.ofNat_dvd.mp hx
    simp only [Nat.cast_ofNat, hdiv]; split_ifs <;> ring
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter,
    show 2 ^ r = 2 * 2 ^ (r - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)],
    sum_filter_dvd_mul (by decide), ← Finset.mul_sum]
  have hred : ∑ z ∈ Finset.range (2 ^ (r - 1)),
      addCharZMod (2 ^ (r + 2)) (b * ((2 * z : ℕ) : ℤ) ^ 2) =
      ∑ z ∈ Finset.range (2 ^ (r - 1)), addCharZMod (2 ^ r) (b * (z : ℤ) ^ 2) :=
    Finset.sum_congr rfl fun z _ ↦ by
      rw [show b * (((2 * z : ℕ) : ℤ) ^ 2) = ((4 : ℕ) : ℤ) * (b * (z : ℤ) ^ 2) by push_cast; ring,
        show 2 ^ (r + 2) = 4 * 2 ^ r by rw [pow_add, mul_comm]; norm_num,
        addCharZMod_mul_left (by decide) (2 ^ r)]
  rw [hred]
  have hhalf : quadGaussSum (2 ^ r) b 0 =
      2 * ∑ z ∈ Finset.range (2 ^ (r - 1)), addCharZMod (2 ^ r) (b * (z : ℤ) ^ 2) := by
    rw [quadGaussSum,
      show 2 ^ r = 2 ^ (r - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel (by omega)],
      sum_range_mul (pow_pos (by decide) _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h2r_eq : 2 ^ (r - 1) * 2 = 2 ^ r := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [h2r_eq]
    have hshift : addCharZMod (2 ^ r)
        (b * ((z + 2 ^ (r - 1) * 1 : ℕ) : ℤ) ^ 2 + 0 * ((z + 2 ^ (r - 1) * 1 : ℕ) : ℤ)) =
        addCharZMod (2 ^ r) (b * (z : ℤ) ^ 2) := by
      apply addCharZMod_eq_of_dvd_sub
      rcases (show 2 ^ r ∣ (2 ^ (r - 1)) ^ 2 by
        rw [← pow_mul]; exact Nat.pow_dvd_pow 2 (by omega)) with ⟨m, hm⟩
      refine ⟨b * (m : ℤ) + b * (z : ℤ), ?_⟩
      have hmZ : ((2 ^ (r - 1) : ℕ) : ℤ) ^ 2 = ((2 ^ r : ℕ) : ℤ) * (m : ℤ) := by exact_mod_cast hm
      have h2rZ : 2 * ((2 ^ (r - 1) : ℕ) : ℤ) = ((2 ^ r : ℕ) : ℤ) := by
        exact_mod_cast (show 2 * 2 ^ (r - 1) = 2 ^ r by omega)
      calc b * ((z + 2 ^ (r - 1) * 1 : ℕ) : ℤ) ^ 2 + 0 * ((z + 2 ^ (r - 1) * 1 : ℕ) : ℤ) -
            b * (z : ℤ) ^ 2
          = b * ((2 ^ (r - 1) : ℕ) : ℤ) ^ 2 +
            (2 * ((2 ^ (r - 1) : ℕ) : ℤ)) * (b * (z : ℤ)) := by push_cast; ring
        _ = _ := by rw [hmZ, h2rZ]; ring
    rw [hshift]; simp only [mul_zero, zero_mul, add_zero]; ring
  rw [show 2 * 2 ^ (r - 1) = 2 ^ r by rw [← pow_succ', Nat.sub_add_cancel (by omega)], hhalf]; ring

/-- Scaling out `p ^ 2` from the quadratic coefficient in `quadGaussSum (p ^ (r + 2))`. -/
theorem quadGaussSum_prime_pow_add_two_mul_sq {p : ℕ} (hp : 1 ≤ p) (r : ℕ) (b' : ℤ) :
    quadGaussSum (p ^ (r + 2)) (b' * (p : ℤ) ^ 2) 0 =
      (p : ℂ) ^ 2 * quadGaussSum (p ^ r) b' 0 := by
  have hpr_pos : 0 < p ^ r := pow_pos (by omega) r
  rw [quadGaussSum, show p ^ (r + 2) = p ^ r * p ^ 2 by rw [pow_add], sum_range_mul hpr_pos,
    quadGaussSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
  have hterm : ∀ y ∈ Finset.range (p ^ 2), addCharZMod (p ^ r * p ^ 2)
      (b' * (p : ℤ) ^ 2 * ((x₀ + p ^ r * y : ℕ) : ℤ) ^ 2 + 0 * ((x₀ + p ^ r * y : ℕ) : ℤ)) =
      addCharZMod (p ^ r) (b' * (x₀ : ℤ) ^ 2 + 0 * (x₀ : ℤ)) := fun y _ ↦ by
    simp only [zero_mul, add_zero]
    rw [show b' * (p : ℤ) ^ 2 * ((x₀ + p ^ r * y : ℕ) : ℤ) ^ 2 =
        ((p ^ 2 : ℕ) : ℤ) * (b' * ((x₀ : ℤ) + ((p ^ r : ℕ) : ℤ) * (y : ℤ)) ^ 2) by
          push_cast; ring,
      mul_comm (p ^ r) (p ^ 2), addCharZMod_mul_left (pow_ne_zero 2 (by omega)) (p ^ r)]
    exact addCharZMod_eq_of_dvd_sub
      ⟨b' * (2 * (x₀ : ℤ) * (y : ℤ) + ((p ^ r : ℕ) : ℤ) * (y : ℤ) ^ 2), by ring⟩
  rw [Finset.sum_congr rfl hterm]; simp [Finset.sum_const, nsmul_eq_mul]

/-- At modulus `p`, `quadGaussSum p (b' * p ^ 2) 0 = p`. -/
theorem quadGaussSum_prime_mul_sq {p : ℕ} (hp : 1 ≤ p) (b' : ℤ) :
    quadGaussSum p (b' * (p : ℤ) ^ 2) 0 = (p : ℂ) := by
  rw [quadGaussSum]
  have hterm : ∀ r ∈ Finset.range p,
      addCharZMod p (b' * (p : ℤ) ^ 2 * (r : ℤ) ^ 2 + 0 * (r : ℤ)) = 1 := fun r _ ↦
    (addCharZMod_eq_one_iff hp _).mpr ⟨b' * (p : ℤ) * (r : ℤ) ^ 2, by ring⟩
  rw [Finset.sum_congr rfl hterm]; simp

/-! ### 2b. Quadratic Character Formula and Completing the Square -/

private theorem sum_eMod_mul {q : ℕ} [NeZero q] (k : ZMod q) :
    ∑ x : ZMod q, eMod q (k * x) = if k = 0 then (q : ℂ) else 0 := by
  rw [← sum_range_eq_sum_zmod]
  have h1 : ∀ r : ℕ, eMod q (k * (r : ZMod q)) = addCharZMod q ((ZMod.val k : ℤ) * (r : ℤ)) :=
    fun r ↦ by rw [← eMod_intCast]; congr 1; simp
  simp_rw [h1]; rw [sum_addCharZMod_range (Nat.pos_of_ne_zero (NeZero.ne q))]
  have hiff : (q : ℤ) ∣ (ZMod.val k : ℤ) ↔ k = 0 := by
    rw [Int.natCast_dvd_natCast, ← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]
  simp only [hiff]

private theorem gcd_mul_right_of_coprime {a b c : ℕ} (h : Nat.Coprime a c) :
    Nat.gcd a (b * c) = Nat.gcd a b := by
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) c))
  refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
  have hcop : Nat.Coprime (Nat.gcd a (b * c)) c :=
    h.coprime_dvd_left (Nat.gcd_dvd_left _ _)
  exact hcop.dvd_of_dvd_mul_right (Nat.gcd_dvd_right _ _)

/-- For an odd prime `p` not dividing `b`, `G(p, b, 0)` equals the quadratic character Gauss sum. -/
theorem quadGaussSum_prime_eq_sum_quadChar {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (b : ℤ)
    (hb : ¬ (p : ℤ) ∣ b) :
    quadGaussSum p b 0 =
      ∑ a : (ZMod p)ˣ,
        (quadraticChar (ZMod p) (a : ZMod p) : ℂ) *
          addCharZMod p (b * (ZMod.val (a : ZMod p) : ℤ)) := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hb0 : (b : ZMod p) ≠ 0 := fun h ↦ hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h)
  rw [quadGaussSum_eq_sum_zmod]; simp only [Int.cast_zero, zero_mul, add_zero]
  have hfib : ∑ x : ZMod p, eMod p ((b : ZMod p) * x ^ 2) =
      ∑ y : ZMod p, ((Finset.univ.filter (fun x : ZMod p ↦ x ^ 2 = y)).card : ℂ) *
        eMod p ((b : ZMod p) * y) := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (ZMod p)) (fun x : ZMod p ↦ x ^ 2)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    trans (∑ _x ∈ Finset.univ.filter (fun x : ZMod p ↦ x ^ 2 = y), eMod p ((b : ZMod p) * y))
    · exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
    · simp [Finset.sum_const, nsmul_eq_mul]
  rw [hfib]
  have hcard : ∀ y : ZMod p, ((Finset.univ.filter (fun x : ZMod p ↦ x ^ 2 = y)).card : ℂ) =
      (quadraticChar (ZMod p) y : ℂ) + 1 := fun y ↦ by
    have h2 : (Finset.univ.filter (fun x : ZMod p ↦ x ^ 2 = y)).card =
        ({x : ZMod p | x ^ 2 = y}.toFinset).card := by congr 1; ext x; simp
    rw [h2]; exact_mod_cast quadraticChar_card_sqrts (F := ZMod p) hchar y
  simp_rw [hcard, add_mul, one_mul, Finset.sum_add_distrib, sum_eMod_mul]
  simp only [hb0, ↓reduceIte, add_zero]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), quadraticChar_zero, Int.cast_zero,
    zero_mul, zero_add]; symm
  refine Finset.sum_bij (fun a _ ↦ (a : ZMod p))
    (fun a _ ↦ Finset.mem_erase.mpr ⟨Units.ne_zero a, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Units.ext h)
    (fun y hy ↦ ⟨Units.mk0 y (Finset.mem_erase.mp hy).1, Finset.mem_univ _, rfl⟩)
    (fun a _ ↦ by congr 1; rw [← eMod_intCast]; congr 1; push_cast; simp)

/-- For an odd prime `p` not dividing `b`, `G(p, b, 0) = (b / p) * G(p, 1, 0)`. -/
theorem quadGaussSum_prime_mul_quadChar {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (b : ℤ)
    (hb : ¬ (p : ℤ) ∣ b) :
    quadGaussSum p b 0 = (quadraticChar (ZMod p) (b : ZMod p) : ℂ) * quadGaussSum p 1 0 := by
  have hb0 : (b : ZMod p) ≠ 0 := fun h ↦ hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h)
  have h1 : ¬ (p : ℤ) ∣ 1 := fun h ↦ by
    have hle : p ≤ 1 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp h)
    have hgt : 1 < p := (Fact.out : p.Prime).one_lt; omega
  rw [quadGaussSum_prime_eq_sum_quadChar hp2 b hb, quadGaussSum_prime_eq_sum_quadChar hp2 1 h1,
    Finset.mul_sum]
  let ub : (ZMod p)ˣ := Units.mk0 (b : ZMod p) hb0
  rw [← Equiv.sum_comp (Equiv.mulLeft ub⁻¹)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hχ_inv : quadraticChar (ZMod p) ((ub⁻¹ : (ZMod p)ˣ) : ZMod p) =
      quadraticChar (ZMod p) (b : ZMod p) := by
    have hmul : quadraticChar (ZMod p) (b : ZMod p) *
        quadraticChar (ZMod p) ((ub⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
      rw [← map_mul]; change quadraticChar (ZMod p) ((ub * ub⁻¹ : (ZMod p)ˣ) : ZMod p) = 1; simp
    rcases quadraticChar_dichotomy hb0 with h | h <;> nlinarith
  have hmul : (b : ZMod p) * ((ub⁻¹ * a : (ZMod p)ˣ) : ZMod p) = (a : ZMod p) := by
    change (ub : ZMod p) * ((ub⁻¹ : (ZMod p)ˣ) * (a : ZMod p)) = _
    rw [← mul_assoc, Units.mul_inv, one_mul]
  simp only [Equiv.coe_mulLeft]
  have he : addCharZMod p (b * (ZMod.val ((ub⁻¹ * a : (ZMod p)ˣ) : ZMod p) : ℤ)) =
      addCharZMod p (1 * (ZMod.val (a : ZMod p) : ℤ)) := by
    rw [← eMod_intCast, ← eMod_intCast]; congr 1
    simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, one_mul]
    exact hmul
  rw [he, Units.val_mul, map_mul, hχ_inv, Int.cast_mul]; ring

/-- Scaling out `p ^ 2` from the quadratic coefficient in `quadGaussSum (p ^ (r + 2))` with an
arbitrary linear term `h`. -/
theorem quadGaussSum_prime_pow_add_two_mul_sq_gen {p : ℕ} (hp : 1 ≤ p) (r : ℕ)
    (b' h : ℤ) :
    quadGaussSum (p ^ (r + 2)) (b' * (p : ℤ) ^ 2) h =
      if ((p ^ 2 : ℕ) : ℤ) ∣ h then
        (p : ℂ) ^ 2 * quadGaussSum (p ^ r) b' (h / ((p ^ 2 : ℕ) : ℤ))
      else 0 := by
  have hpr_pos : 0 < p ^ r := pow_pos (by omega) r
  have hp2_pos : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p (by omega)
  rw [quadGaussSum_def, show p ^ (r + 2) = p ^ r * p ^ 2 by rw [pow_add], sum_range_mul hpr_pos]
  have hinner : ∀ x₀ ∈ Finset.range (p ^ r),
      ∑ y ∈ Finset.range (p ^ 2), addCharZMod (p ^ r * p ^ 2)
        (b' * (p : ℤ) ^ 2 * ((x₀ + p ^ r * y : ℕ) : ℤ) ^ 2 + h * ((x₀ + p ^ r * y : ℕ) : ℤ)) =
      addCharZMod (p ^ r * p ^ 2) (b' * (p : ℤ) ^ 2 * (x₀ : ℤ) ^ 2 + h * (x₀ : ℤ)) *
        (if ((p ^ 2 : ℕ) : ℤ) ∣ h then ((p ^ 2 : ℕ) : ℂ) else 0) := fun x₀ _ ↦ by
    have hterm : ∀ y : ℕ, addCharZMod (p ^ r * p ^ 2)
        (b' * (p : ℤ) ^ 2 * ((x₀ + p ^ r * y : ℕ) : ℤ) ^ 2 + h * ((x₀ + p ^ r * y : ℕ) : ℤ)) =
        addCharZMod (p ^ r * p ^ 2) (b' * (p : ℤ) ^ 2 * (x₀ : ℤ) ^ 2 + h * (x₀ : ℤ)) *
          addCharZMod (p ^ 2) (h * (y : ℤ)) := fun y ↦ by
      rw [show b' * (p : ℤ) ^ 2 * ((x₀ + p ^ r * y : ℕ) : ℤ) ^ 2 + h * ((x₀ + p ^ r * y : ℕ) : ℤ) =
          (b' * (p : ℤ) ^ 2 * (x₀ : ℤ) ^ 2 + h * (x₀ : ℤ)) +
          ((p ^ r : ℕ) : ℤ) * (h * (y : ℤ)) +
          ((p ^ r * p ^ 2 : ℕ) : ℤ) *
            (b' * (2 * (x₀ : ℤ) * (y : ℤ) + ((p ^ r : ℕ) : ℤ) * (y : ℤ) ^ 2)) by push_cast; ring,
        addCharZMod_add, addCharZMod_mul_self, mul_one, addCharZMod_add,
        addCharZMod_mul_left (ne_of_gt hpr_pos) (p ^ 2)]
    simp_rw [hterm, ← Finset.mul_sum, sum_addCharZMod_range hp2_pos]
  rw [Finset.sum_congr rfl hinner]
  split_ifs with hd
  · rw [← Finset.sum_mul, mul_comm, quadGaussSum_def, Nat.cast_pow]; congr 1
    refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
    have hh : h = ((p ^ 2 : ℕ) : ℤ) * (h / ((p ^ 2 : ℕ) : ℤ)) := (Int.mul_ediv_cancel' hd).symm
    conv_lhs => rw [hh]
    rw [show b' * (p : ℤ) ^ 2 * (x₀ : ℤ) ^ 2 +
          ((p ^ 2 : ℕ) : ℤ) * (h / ((p ^ 2 : ℕ) : ℤ)) * (x₀ : ℤ) =
        ((p ^ 2 : ℕ) : ℤ) * (b' * (x₀ : ℤ) ^ 2 + (h / ((p ^ 2 : ℕ) : ℤ)) * (x₀ : ℤ)) by
          push_cast; ring,
      mul_comm (p ^ r) (p ^ 2), addCharZMod_mul_left (pow_ne_zero 2 (by omega)) (p ^ r)]
  · simp

private theorem quadGaussSum_odd_prime_pow_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (r : ℕ) {b : ℤ} (hb : ¬ (p : ℤ) ∣ b) :
    quadGaussSum (p ^ r) b 0 =
      (p : ℂ) ^ (r / 2) *
        (if r % 2 = 0 then 1
          else (quadraticChar (ZMod p) (b : ZMod p) : ℂ) * quadGaussSum p 1 0) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    match r with
    | 0 => simp
    | 1 =>
      simp only [pow_one, show 1 / 2 = 0 by decide, pow_zero, one_mul, show 1 % 2 = 0 ↔ False by
        decide, ↓reduceIte]
      exact quadGaussSum_prime_mul_quadChar hp2 b hb
    | r + 2 =>
      rw [quadGaussSum_prime_pow_add_two Fact.out hp2 hb r, ih r (by omega)]
      have hd : (r + 2) / 2 = r / 2 + 1 := by omega
      have hm : (r + 2) % 2 = r % 2 := by omega
      rw [hd, hm, pow_succ]; ring

private theorem quadGaussSum_two_pow_zero_reduce {r : ℕ} (hr : 2 ≤ r) {b : ℤ}
    (hb : ¬ (2 : ℤ) ∣ b) :
    quadGaussSum (2 ^ r) b 0 =
      (2 : ℂ) ^ ((r - 2) / 2) * quadGaussSum (2 ^ (2 + (r - 2) % 2)) b 0 := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases h4 : r < 4
    · have : r = 2 ∨ r = 3 := by omega
      rcases this with rfl | rfl <;> simp
    · obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
      have hk2 : 2 ≤ k := by omega
      rw [quadGaussSum_two_pow_add_two hk2 hb, ih k (by omega) hk2]
      have hd : (k + 2 - 2) / 2 = (k - 2) / 2 + 1 := by omega
      have hm : (k + 2 - 2) % 2 = (k - 2) % 2 := by omega
      rw [hd, hm, pow_succ]; ring

/-- Completing the square for `quadGaussSum (p ^ r)` at an odd prime `p` and squarefree `d`:
either the sum vanishes identically on `(ZMod (p ^ r))ˣ`, or it factors into a constant `C`,
a power of the quadratic character mod `p`, and a pure additive phase in `a⁻¹`. -/
theorem quadGaussSum_prime_pow_complete_sq_odd {p r : ℕ} [Fact p.Prime]
    [NeZero (p ^ r)] (hp2 : p ≠ 2) (hr : 1 ≤ r) {ε : ℤ} (hε : ε ^ 2 = 1)
    {d : ℕ} (hd : Squarefree d) (h : ℤ) :
    (∀ a : (ZMod (p ^ r))ˣ,
      quadGaussSum (p ^ r) (ε * (ZMod.val (a : ZMod (p ^ r)) : ℤ) * (d : ℤ) ^ 2) h = 0) ∨
    ∃ (C : ℂ) (w : ℤ) (e : ℕ),
      ‖C‖ ≤ ((p ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
        ((Nat.gcd (p ^ r) (d ^ 2) : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ∧
      ∀ a : (ZMod (p ^ r))ˣ,
        quadGaussSum (p ^ r) (ε * (ZMod.val (a : ZMod (p ^ r)) : ℤ) * (d : ℤ) ^ 2) h =
          C * ((quadraticChar (ZMod p) (ZMod.cast (a : ZMod (p ^ r)) : ZMod p) : ℂ) ^ e) *
            addCharZMod (p ^ r) (w * (ZMod.val ((a⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) : ℤ)) := by
  have hp : p.Prime := Fact.out
  have hε_abs : ε.natAbs = 1 := by rcases sq_eq_one_iff.mp hε with rfl | rfl <;> rfl
  have hcop_case : ∀ {r' : ℕ} [NeZero (p ^ r')] (hr' : 1 ≤ r') {d' : ℕ} (hd' : ¬ p ∣ d')
      (h' : ℤ), ∃ (C : ℂ) (w : ℤ) (e : ℕ),
      ‖C‖ ≤ ((p ^ r' : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ∧
      ∀ a : (ZMod (p ^ r'))ˣ,
        quadGaussSum (p ^ r') (ε * (ZMod.val (a : ZMod (p ^ r')) : ℤ) * (d' : ℤ) ^ 2) h' =
          C * ((quadraticChar (ZMod p) (ZMod.cast (a : ZMod (p ^ r')) : ZMod p) : ℂ) ^ e) *
            addCharZMod (p ^ r')
              (w * (ZMod.val ((a⁻¹ : (ZMod (p ^ r'))ˣ) : ZMod (p ^ r')) : ℤ)) := by
    intro r' _ hr' d' hd' h'
    have h2cop : Nat.Coprime 2 (p ^ r') :=
      (Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2)).pow_right r'
    have hcoeff_cop : Nat.Coprime (2 * ε * (d' : ℤ) ^ 2).natAbs (p ^ r') := by
      rw [Int.natAbs_mul, Int.natAbs_mul, hε_abs, mul_one, Int.natAbs_pow, Int.natAbs_natCast]
      exact h2cop.mul_left (((hp.coprime_iff_not_dvd.mpr hd').symm.pow_left 2).pow_right r')
    have hu_coeff : IsUnit ((2 * ε * (d' : ℤ) ^ 2 : ℤ) : ZMod (p ^ r')) := by
      have h1 : IsUnit ((2 * ε * (d' : ℤ) ^ 2).natAbs : ZMod (p ^ r')) :=
        (ZMod.isUnit_iff_coprime _ _).mpr hcoeff_cop
      rcases Int.natAbs_eq (2 * ε * (d' : ℤ) ^ 2) with heq | heq
      · rwa [heq, Int.cast_natCast]
      · rw [heq, Int.cast_neg, Int.cast_natCast]; exact h1.neg
    have hu2 : IsUnit ((2 : ℕ) : ZMod (p ^ r')) := (ZMod.isUnit_iff_coprime 2 (p ^ r')).mpr h2cop
    let c : ZMod (p ^ r') := ((hu_coeff.unit⁻¹ : (ZMod (p ^ r'))ˣ) : ZMod (p ^ r'))
    let i2 : ZMod (p ^ r') := ((hu2.unit⁻¹ : (ZMod (p ^ r'))ˣ) : ZMod (p ^ r'))
    have hc_mul : ((2 * ε * (d' : ℤ) ^ 2 : ℤ) : ZMod (p ^ r')) * c = 1 :=
      Units.mul_inv hu_coeff.unit
    have hi2_mul : (2 : ZMod (p ^ r')) * i2 = 1 := by
      have h := Units.mul_inv hu2.unit; exact_mod_cast h
    let wZ : ZMod (p ^ r') := -((h' : ZMod (p ^ r')) ^ 2) * c * i2
    let C : ℂ := (p : ℂ) ^ (r' / 2) *
      (if r' % 2 = 0 then 1
        else (quadraticChar (ZMod p) ((ε * (d' : ℤ) ^ 2 : ℤ) : ZMod p) : ℂ) * quadGaussSum p 1 0)
    refine ⟨C, (ZMod.val wZ : ℤ), r' % 2, ?_, ?_⟩
    · have hnorm_C : ‖C‖ = ((p ^ r' : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
        dsimp only [C]; rw [norm_mul, norm_pow, Complex.norm_natCast]
        have hG1 : ‖quadGaussSum p 1 0‖ = Real.sqrt (p : ℝ) := by
          have h1 : ¬ (p : ℤ) ∣ 1 := fun h ↦ by
            have hle : p ≤ 1 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp h)
            have hgt : 1 < p := hp.one_lt; omega
          have hsq := quadGaussSum_zero_linear_prime_pow hp hp2 h1 (r := 1)
          rw [pow_one] at hsq
          exact ((Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).mpr hsq.symm).symm
        have hεd0 : ((ε * (d' : ℤ) ^ 2 : ℤ) : ZMod p) ≠ 0 := fun h0 ↦ by
          have hdvd : (p : ℤ) ∣ ε * (d' : ℤ) ^ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
          have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
          rcases hpZ.dvd_or_dvd hdvd with hε' | hd''
          · have hle : p ≤ 1 := Nat.le_of_dvd (by decide)
              (by simpa [hε_abs] using Int.natAbs_dvd_natAbs.mpr hε')
            have hgt : 1 < p := hp.one_lt; omega
          · exact hd' (Int.ofNat_dvd.mp (hpZ.dvd_of_dvd_pow hd''))
        have hqnorm : ‖(quadraticChar (ZMod p) ((ε * (d' : ℤ) ^ 2 : ℤ) : ZMod p) : ℂ)‖ = 1 := by
          rcases quadraticChar_dichotomy hεd0 with hq | hq
          · rw [hq]; simp
          · rw [hq]; simp
        split_ifs with hm
        · rw [norm_one, mul_one, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
            ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ p)]
          congr 1; have h2q : 2 * (r' / 2) = r' := by omega
          have h2qR : (2 : ℝ) * ((r' / 2 : ℕ) : ℝ) = (r' : ℝ) := by exact_mod_cast h2q
          linarith
        · rw [norm_mul, hqnorm, one_mul, hG1, Real.sqrt_eq_rpow, Nat.cast_pow, ← Real.rpow_natCast,
            ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ p),
            ← Real.rpow_add (by exact_mod_cast hp.pos : (0 : ℝ) < p)]
          congr 1; have h2q : 2 * (r' / 2) + 1 = r' := by omega
          have h2qR : (2 : ℝ) * ((r' / 2 : ℕ) : ℝ) + 1 = (r' : ℝ) := by exact_mod_cast h2q
          linarith
      exact le_of_eq hnorm_C
    · intro a
      set b : ℤ := ε * (ZMod.val (a : ZMod (p ^ r')) : ℤ) * (d' : ℤ) ^ 2
      set sZ : ZMod (p ^ r') :=
        -(h' : ZMod (p ^ r')) * c * ((a⁻¹ : (ZMod (p ^ r'))ˣ) : ZMod (p ^ r'))
      set s : ℤ := (ZMod.val sZ : ℤ)
      rw [quadGaussSum_shift b h' s]
      have ha1 : (a : ZMod (p ^ r')) * ((a⁻¹ : (ZMod (p ^ r'))ˣ) : ZMod (p ^ r')) = 1 :=
        Units.mul_inv a
      have h2bZ : (2 : ZMod (p ^ r')) * (b : ZMod (p ^ r')) =
          ((2 * ε * (d' : ℤ) ^ 2 : ℤ) : ZMod (p ^ r')) * (a : ZMod (p ^ r')) := by
        simp only [b]; push_cast; rw [ZMod.natCast_zmod_val]; ring
      have hsZ : (s : ZMod (p ^ r')) = sZ := by simp [s]
      have h2bs : ((2 * b * s + h' : ℤ) : ZMod (p ^ r')) = 0 := by
        push_cast; rw [h2bZ, hsZ]; dsimp only [sZ]
        linear_combination -(h' : ZMod (p ^ r')) *
          ((a : ZMod (p ^ r')) * ((a⁻¹ : (ZMod (p ^ r'))ˣ) : ZMod (p ^ r'))) * hc_mul -
          (h' : ZMod (p ^ r')) * ha1
      have hphase : ((b * s ^ 2 + h' * s : ℤ) : ZMod (p ^ r')) =
          (((ZMod.val wZ : ℤ) *
            (ZMod.val ((a⁻¹ : (ZMod (p ^ r'))ˣ) : ZMod (p ^ r')) : ℤ) : ℤ) : ZMod (p ^ r')) := by
        have h2mul : (2 : ZMod (p ^ r')) * ((b * s ^ 2 + h' * s : ℤ) : ZMod (p ^ r')) =
            (2 : ZMod (p ^ r')) * (wZ * ((a⁻¹ : (ZMod (p ^ r'))ˣ) : ZMod (p ^ r'))) := by
          push_cast; rw [hsZ]; dsimp only [sZ, wZ]
          have h1 : (2 : ZMod (p ^ r')) * ((b : ZMod (p ^ r')) *
              (-(h' : ZMod (p ^ r')) * c * ((a⁻¹ : (ZMod (p ^ r'))ˣ) : ZMod (p ^ r'))) ^ 2) =
              (h' : ZMod (p ^ r')) ^ 2 * c * ((a⁻¹ : (ZMod (p ^ r'))ˣ) : ZMod (p ^ r')) := by
            linear_combination ((h' : ZMod (p ^ r')) ^ 2 * c ^ 2 *
              ((a⁻¹ : (ZMod (p ^ r'))ˣ) : ZMod (p ^ r')) ^ 2) * h2bZ +
              ((h' : ZMod (p ^ r')) ^ 2 * c * (a : ZMod (p ^ r')) *
              ((a⁻¹ : (ZMod (p ^ r'))ˣ) : ZMod (p ^ r')) ^ 2) * hc_mul +
              ((h' : ZMod (p ^ r')) ^ 2 * c * ((a⁻¹ : (ZMod (p ^ r'))ˣ) : ZMod (p ^ r'))) * ha1
          linear_combination h1 + ((h' : ZMod (p ^ r')) ^ 2 * c *
            ((a⁻¹ : (ZMod (p ^ r'))ˣ) : ZMod (p ^ r'))) * hi2_mul
        have h2u : IsUnit (2 : ZMod (p ^ r')) := by simpa using hu2
        have hres := h2u.mul_left_cancel h2mul
        rw [hres]; push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      have hG0 : quadGaussSum (p ^ r') b (2 * b * s + h') = quadGaussSum (p ^ r') b 0 :=
        quadGaussSum_congr_mod (by rw [sub_self]; exact dvd_zero _) (by
          rw [sub_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; exact h2bs)
      have hb_ndvd : ¬ (p : ℤ) ∣ b := fun hpb ↦ by
        have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        rcases hpZ.dvd_or_dvd hpb with hεa | hd''
        · rcases hpZ.dvd_or_dvd hεa with hε' | ha'
          · have hle : p ≤ 1 := Nat.le_of_dvd (by decide)
              (by simpa [hε_abs] using Int.natAbs_dvd_natAbs.mpr hε')
            have hgt : 1 < p := hp.one_lt; omega
          · have hca : Nat.Coprime (ZMod.val (a : ZMod (p ^ r'))) p :=
              (Nat.coprime_pow_right_iff (by omega : 0 < r') _ p).mp
                ((ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val]; exact a.isUnit))
            exact (hp.coprime_iff_not_dvd.mp hca.symm) (Int.ofNat_dvd.mp ha')
        · exact hd' (Int.ofNat_dvd.mp (hpZ.dvd_of_dvd_pow hd''))
      rw [hG0, quadGaussSum_odd_prime_pow_zero hp2 r' hb_ndvd, addCharZMod_eq_of_zmod_eq hphase]
      have hb_mod : (b : ZMod p) =
          ((ε * (d' : ℤ) ^ 2 : ℤ) : ZMod p) * (ZMod.cast (a : ZMod (p ^ r')) : ZMod p) := by
        simp only [b]; push_cast
        have hva : ((ZMod.val (a : ZMod (p ^ r')) : ℕ) : ZMod p) =
            (ZMod.cast (a : ZMod (p ^ r')) : ZMod p) := by
          rw [← ZMod.cast_natCast (dvd_pow_self p (by omega : r' ≠ 0)), ZMod.natCast_zmod_val]
        rw [hva]; ring
      rw [hb_mod, map_mul, Int.cast_mul]; dsimp only [C]
      rcases Nat.mod_two_eq_zero_or_one r' with hm | hm <;> simp [hm] <;> ring
  by_cases hpd : p ∣ d
  · rcases hpd with ⟨d', rfl⟩
    have hd' : ¬ p ∣ d' := fun h ↦ hp.not_isUnit (hd p (mul_dvd_mul_left p h))
    have hcop_d' : Nat.Coprime (p ^ r) (d' ^ 2) :=
      ((hp.coprime_iff_not_dvd.mpr hd').pow_left r).pow_right 2
    by_cases hr2 : r ≤ 2
    · right
      have hgcd_eq : Nat.gcd (p ^ r) ((p * d') ^ 2) = p ^ r := by
        rw [mul_pow, gcd_mul_right_of_coprime hcop_d']
        exact Nat.gcd_eq_left (Nat.pow_dvd_pow p hr2)
      refine ⟨if ((p ^ r : ℕ) : ℤ) ∣ h then ((p ^ r : ℕ) : ℂ) else 0, 0, 0, ?_, ?_⟩
      · rw [hgcd_eq, ← Real.rpow_add (by exact_mod_cast pow_pos hp.pos r : (0 : ℝ) < (p ^ r : ℕ))]
        norm_num; split_ifs <;> simp
      · intro a
        have hdiv_b : ((p ^ r : ℕ) : ℤ) ∣
            ε * (ZMod.val (a : ZMod (p ^ r)) : ℤ) * ((p * d' : ℕ) : ℤ) ^ 2 := by
          refine dvd_mul_of_dvd_right ?_ _
          rw [Nat.cast_mul, mul_pow]
          exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hr2)) _
        rw [quadGaussSum_congr_mod (by simpa using hdiv_b : ((p ^ r : ℕ) : ℤ) ∣ _ - 0)
          (by rw [sub_self]; exact dvd_zero _)]
        simp only [quadGaussSum_def, zero_mul, zero_add,
          sum_addCharZMod_range (Nat.one_le_pow r p hp.pos), pow_zero, mul_one, addCharZMod_zero]
    · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
      have hr' : 1 ≤ r' := by omega
      have : NeZero (p ^ r') := ⟨pow_ne_zero r' hp.ne_zero⟩
      by_cases hh2 : ((p ^ 2 : ℕ) : ℤ) ∣ h
      · right
        obtain ⟨C', w', e', hC', hG'⟩ := hcop_case hr' hd' (h / ((p ^ 2 : ℕ) : ℤ))
        have hgcd_eq : Nat.gcd (p ^ (r' + 2)) ((p * d') ^ 2) = p ^ 2 := by
          rw [mul_pow, gcd_mul_right_of_coprime hcop_d']
          exact Nat.gcd_eq_right (Nat.pow_dvd_pow p (by omega))
        refine ⟨(p : ℂ) ^ 2 * C', ((p ^ 2 : ℕ) : ℤ) * w', e', ?_, ?_⟩
        · rw [norm_mul, norm_pow, Complex.norm_natCast, hgcd_eq]
          calc (p : ℝ) ^ 2 * ‖C'‖ ≤ (p : ℝ) ^ 2 * ((p ^ r' : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by gcongr
            _ = ((p ^ (r' + 2) : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
                  ((p ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
                rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast,
                  ← Real.rpow_natCast (p : ℝ) r', ← Real.rpow_natCast (p : ℝ) (r' + 2),
                  ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ p),
                  ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ p),
                  ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ p),
                  ← Real.rpow_add (by exact_mod_cast hp.pos : (0 : ℝ) < p),
                  ← Real.rpow_add (by exact_mod_cast hp.pos : (0 : ℝ) < p)]
                congr 1; push_cast; ring
        · intro a
          let π : ZMod (p ^ (r' + 2)) →+* ZMod (p ^ r') :=
            ZMod.castHom (Nat.pow_dvd_pow p (by omega : r' ≤ r' + 2)) (ZMod (p ^ r'))
          let a' : (ZMod (p ^ r'))ˣ := Units.map π.toMonoidHom a
          have hred := quadGaussSum_prime_pow_add_two_mul_sq_gen hp.one_le r'
            (ε * (ZMod.val (a : ZMod (p ^ (r' + 2))) : ℤ) * (d' : ℤ) ^ 2) h
          rw [show ε * (ZMod.val (a : ZMod (p ^ (r' + 2))) : ℤ) * ((p * d' : ℕ) : ℤ) ^ 2 =
              ε * (ZMod.val (a : ZMod (p ^ (r' + 2))) : ℤ) * (d' : ℤ) ^ 2 * (p : ℤ) ^ 2 by
                push_cast; ring, hred, ite_eq_left_iff.mpr fun hc ↦ absurd hh2 hc]
          have ha_mod : ((p ^ r' : ℕ) : ℤ) ∣
              (ZMod.val (a : ZMod (p ^ (r' + 2))) : ℤ) - (ZMod.val (a' : ZMod (p ^ r')) : ℤ) := by
            rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; push_cast
            rw [ZMod.natCast_zmod_val]
            change π (a : ZMod (p ^ (r' + 2))) =
              ((ZMod.val (a : ZMod (p ^ (r' + 2))) : ℕ) : ZMod (p ^ r'))
            conv_lhs => rw [← ZMod.natCast_zmod_val (a : ZMod (p ^ (r' + 2)))]
            rw [map_natCast]
          have hcong : quadGaussSum (p ^ r')
              (ε * (ZMod.val (a : ZMod (p ^ (r' + 2))) : ℤ) * (d' : ℤ) ^ 2)
              (h / ((p ^ 2 : ℕ) : ℤ)) =
              quadGaussSum (p ^ r')
                (ε * (ZMod.val (a' : ZMod (p ^ r')) : ℤ) * (d' : ℤ) ^ 2)
                (h / ((p ^ 2 : ℕ) : ℤ)) :=
            quadGaussSum_congr_mod (by
              rw [show ε * (ZMod.val (a : ZMod (p ^ (r' + 2))) : ℤ) * (d' : ℤ) ^ 2 -
                  ε * (ZMod.val (a' : ZMod (p ^ r')) : ℤ) * (d' : ℤ) ^ 2 =
                  ε * (d' : ℤ) ^ 2 * ((ZMod.val (a : ZMod (p ^ (r' + 2))) : ℤ) -
                    (ZMod.val (a' : ZMod (p ^ r')) : ℤ)) by ring]
              exact dvd_mul_of_dvd_right ha_mod _) (by rw [sub_self]; exact dvd_zero _)
          rw [hcong, hG' a']
          have hcast_p : (ZMod.cast (a' : ZMod (p ^ r')) : ZMod p) =
              (ZMod.cast (a : ZMod (p ^ (r' + 2))) : ZMod p) := by
            change ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
              (π (a : ZMod (p ^ (r' + 2)))) =
              ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (a : ZMod (p ^ (r' + 2)))
            rw [← RingHom.comp_apply, ZMod.castHom_comp]
          have he_eq : addCharZMod (p ^ r')
              (w' * (ZMod.val ((a'⁻¹ : (ZMod (p ^ r'))ˣ) : ZMod (p ^ r')) : ℤ)) =
              addCharZMod (p ^ (r' + 2))
                (((p ^ 2 : ℕ) : ℤ) * w' *
                  (ZMod.val ((a⁻¹ : (ZMod (p ^ (r' + 2)))ˣ) : ZMod (p ^ (r' + 2))) : ℤ)) := by
            set y := ZMod.val ((a⁻¹ : (ZMod (p ^ (r' + 2)))ˣ) : ZMod (p ^ (r' + 2)))
            have hy : (ZMod.val ((a'⁻¹ : (ZMod (p ^ r'))ˣ) : ZMod (p ^ r')) : ZMod (p ^ r')) =
                (y : ZMod (p ^ r')) := by
              rw [ZMod.natCast_zmod_val]
              change π ((a⁻¹ : (ZMod (p ^ (r' + 2)))ˣ) : ZMod (p ^ (r' + 2))) = (y : ZMod (p ^ r'))
              rw [← ZMod.natCast_zmod_val ((a⁻¹ : (ZMod (p ^ (r' + 2)))ˣ) : ZMod (p ^ (r' + 2))),
                map_natCast]
            have h1 : addCharZMod (p ^ r')
                (w' * (ZMod.val ((a'⁻¹ : (ZMod (p ^ r'))ˣ) : ZMod (p ^ r')) : ℤ)) =
                addCharZMod (p ^ r') (w' * (y : ℤ)) :=
              addCharZMod_eq_of_zmod_eq (by push_cast; rw [hy])
            rw [h1, mul_assoc, show p ^ (r' + 2) = p ^ 2 * p ^ r' by rw [← pow_add, add_comm],
              addCharZMod_mul_left (pow_ne_zero 2 hp.ne_zero)]
          rw [hcast_p, he_eq]; ring
      · left; intro a
        have hred := quadGaussSum_prime_pow_add_two_mul_sq_gen hp.one_le r'
          (ε * (ZMod.val (a : ZMod (p ^ (r' + 2))) : ℤ) * (d' : ℤ) ^ 2) h
        rw [show ε * (ZMod.val (a : ZMod (p ^ (r' + 2))) : ℤ) * ((p * d' : ℕ) : ℤ) ^ 2 =
            ε * (ZMod.val (a : ZMod (p ^ (r' + 2))) : ℤ) * (d' : ℤ) ^ 2 * (p : ℤ) ^ 2 by
              push_cast; ring, hred, ite_eq_right_iff.mpr fun hc ↦ absurd hc hh2]
  · right
    obtain ⟨C, w, e, hC, hG⟩ := hcop_case hr hpd h
    have hgcd1 : Nat.gcd (p ^ r) (d ^ 2) = 1 :=
      ((hp.coprime_iff_not_dvd.mpr hpd).pow_left r).pow_right 2
    refine ⟨C, w, e, ?_, hG⟩
    simpa [hgcd1] using hC

/-- Completing the square for `quadGaussSum (2 ^ r)` (`r ≥ 9`) and squarefree `d`:
the Gauss sum factors into a function depending only on `a mod 8`, bounded by
`√2 * (2 ^ r)^(1/2) * gcd(2 ^ r, d^2)^(1/2)`, times a pure additive phase in `a⁻¹`. -/
theorem quadGaussSum_two_pow_complete_sq {r : ℕ} [NeZero (2 ^ r)] (hr : 9 ≤ r)
    {ε : ℤ} (hε : ε ^ 2 = 1) {d : ℕ} (hd : Squarefree d) (h : ℤ) :
    ∃ (f : ZMod 8 → ℂ) (w : ℤ),
      (∀ u : ZMod 8, ‖f u‖ ≤ Real.sqrt 2 * ((2 ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
        ((Nat.gcd (2 ^ r) (d ^ 2) : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) ∧
      ∀ a : (ZMod (2 ^ r))ˣ,
        quadGaussSum (2 ^ r) (ε * (ZMod.val (a : ZMod (2 ^ r)) : ℤ) * (d : ℤ) ^ 2) h =
          f (ZMod.cast (a : ZMod (2 ^ r))) *
            addCharZMod (2 ^ r) (w * (ZMod.val ((a⁻¹ : (ZMod (2 ^ r))ˣ) : ZMod (2 ^ r)) : ℤ)) := by
  have hε_abs : ε.natAbs = 1 := by rcases sq_eq_one_iff.mp hε with rfl | rfl <;> rfl
  have hodd_case : ∀ {r' : ℕ} [NeZero (2 ^ r')] (hr' : 3 ≤ r') {d' : ℕ} (hd' : ¬ 2 ∣ d')
      (h' : ℤ), ∃ (f : ZMod 8 → ℂ) (w : ℤ),
      (∀ u : ZMod 8, ‖f u‖ ≤ Real.sqrt 2 * ((2 ^ r' : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) ∧
      ∀ a : (ZMod (2 ^ r'))ˣ,
        quadGaussSum (2 ^ r') (ε * (ZMod.val (a : ZMod (2 ^ r')) : ℤ) * (d' : ℤ) ^ 2) h' =
          f (ZMod.cast (a : ZMod (2 ^ r'))) *
            addCharZMod (2 ^ r')
              (w * (ZMod.val ((a⁻¹ : (ZMod (2 ^ r'))ˣ) : ZMod (2 ^ r')) : ℤ)) := by
    intro r' _ hr' d' hd' h'
    by_cases hh2 : (2 : ℤ) ∣ h'
    · rcases hh2 with ⟨h₀, rfl⟩
      have hcoeff_cop : Nat.Coprime (ε * (d' : ℤ) ^ 2).natAbs (2 ^ r') := by
        rw [Int.natAbs_mul, hε_abs, one_mul, Int.natAbs_pow, Int.natAbs_natCast]
        exact ((Nat.prime_two.coprime_iff_not_dvd.mpr hd').symm.pow_left 2).pow_right r'
      have hu_coeff : IsUnit ((ε * (d' : ℤ) ^ 2 : ℤ) : ZMod (2 ^ r')) := by
        have h1 : IsUnit ((ε * (d' : ℤ) ^ 2).natAbs : ZMod (2 ^ r')) :=
          (ZMod.isUnit_iff_coprime _ _).mpr hcoeff_cop
        rcases Int.natAbs_eq (ε * (d' : ℤ) ^ 2) with heq | heq
        · rwa [heq, Int.cast_natCast]
        · rw [heq, Int.cast_neg, Int.cast_natCast]; exact h1.neg
      let c : ZMod (2 ^ r') := ((hu_coeff.unit⁻¹ : (ZMod (2 ^ r'))ˣ) : ZMod (2 ^ r'))
      have hc_mul : ((ε * (d' : ℤ) ^ 2 : ℤ) : ZMod (2 ^ r')) * c = 1 :=
        Units.mul_inv hu_coeff.unit
      let wZ : ZMod (2 ^ r') := -((h₀ : ZMod (2 ^ r')) ^ 2) * c
      set e2 : ℕ := 2 + (r' - 2) % 2
      have he2_ge : 2 ≤ e2 := by omega
      have he2_le3 : e2 ≤ 3 := by omega
      let f : ZMod 8 → ℂ := fun u ↦
        if Odd (ZMod.val u) then
          (2 : ℂ) ^ ((r' - 2) / 2) *
            quadGaussSum (2 ^ e2) (ε * (ZMod.val u : ℤ) * (d' : ℤ) ^ 2) 0
        else 0
      refine ⟨f, (ZMod.val wZ : ℤ), ?_, ?_⟩
      · intro u; dsimp only [f]; split_ifs with hu
        · rw [norm_mul, norm_pow, Complex.norm_ofNat]
          have hnd2 : ¬ (2 : ℤ) ∣ ε * (ZMod.val u : ℤ) * (d' : ℤ) ^ 2 := fun hdvd ↦ by
            have h2Z : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
            rcases h2Z.dvd_or_dvd hdvd with hεu | hd''
            · rcases h2Z.dvd_or_dvd hεu with hε' | hu'
              · have := Int.natAbs_dvd_natAbs.mpr hε'; rw [hε_abs] at this
                exact absurd (Nat.le_of_dvd (by decide) this) (by decide)
              · have hm1 : ZMod.val u % 2 = 1 := Nat.odd_iff.mp hu
                have hm0 : ZMod.val u % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (Int.ofNat_dvd.mp hu')
                omega
            · exact hd' (Int.ofNat_dvd.mp (h2Z.dvd_of_dvd_pow hd''))
          have hG := norm_sq_quadGaussSum_two_pow he2_ge hnd2
          have hGn : ‖quadGaussSum (2 ^ e2) (ε * (ZMod.val u : ℤ) * (d' : ℤ) ^ 2) 0‖ =
              Real.sqrt (2 * ((2 ^ e2 : ℕ) : ℝ)) :=
            ((Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).mpr hG.symm).symm
          rw [hGn, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((2 ^ e2 : ℕ) : ℝ),
            Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
            ← Real.rpow_natCast (2 : ℝ) ((r' - 2) / 2),
            ← Real.rpow_natCast (2 : ℝ) e2, ← Real.rpow_natCast (2 : ℝ) r',
            ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
            ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
            mul_left_comm, ← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
          refine le_of_eq (congrArg (Real.sqrt 2 * ·) (congrArg ((2 : ℝ) ^ ·) ?_))
          have hexp : 2 * ((r' - 2) / 2) + e2 = r' := by omega
          have hexpR : (2 : ℝ) * (((r' - 2) / 2 : ℕ) : ℝ) + (e2 : ℝ) = (r' : ℝ) := by
            exact_mod_cast hexp
          linarith
        · rw [norm_zero]; positivity
      · intro a
        set b : ℤ := ε * (ZMod.val (a : ZMod (2 ^ r')) : ℤ) * (d' : ℤ) ^ 2
        set sZ : ZMod (2 ^ r') :=
          -(h₀ : ZMod (2 ^ r')) * c * ((a⁻¹ : (ZMod (2 ^ r'))ˣ) : ZMod (2 ^ r'))
        set s : ℤ := (ZMod.val sZ : ℤ)
        rw [quadGaussSum_shift b (2 * h₀) s]
        have ha1 : (a : ZMod (2 ^ r')) * ((a⁻¹ : (ZMod (2 ^ r'))ˣ) : ZMod (2 ^ r')) = 1 :=
          Units.mul_inv a
        have hbZ : (b : ZMod (2 ^ r')) =
            ((ε * (d' : ℤ) ^ 2 : ℤ) : ZMod (2 ^ r')) * (a : ZMod (2 ^ r')) := by
          simp only [b]; push_cast; rw [ZMod.natCast_zmod_val]; ring
        have hsZ : (s : ZMod (2 ^ r')) = sZ := by simp [s]
        have h2bs : ((2 * b * s + 2 * h₀ : ℤ) : ZMod (2 ^ r')) = 0 := by
          push_cast; rw [hbZ, hsZ]; dsimp only [sZ]
          linear_combination -2 * (h₀ : ZMod (2 ^ r')) *
            ((a : ZMod (2 ^ r')) * ((a⁻¹ : (ZMod (2 ^ r'))ˣ) : ZMod (2 ^ r'))) * hc_mul -
            2 * (h₀ : ZMod (2 ^ r')) * ha1
        have hphase : ((b * s ^ 2 + 2 * h₀ * s : ℤ) : ZMod (2 ^ r')) =
            (((ZMod.val wZ : ℤ) *
              (ZMod.val ((a⁻¹ : (ZMod (2 ^ r'))ˣ) : ZMod (2 ^ r')) : ℤ) : ℤ) : ZMod (2 ^ r')) := by
          push_cast; rw [hbZ, hsZ, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          dsimp only [sZ, wZ]
          linear_combination ((h₀ : ZMod (2 ^ r')) ^ 2 * c * (a : ZMod (2 ^ r')) *
            ((a⁻¹ : (ZMod (2 ^ r'))ˣ) : ZMod (2 ^ r')) ^ 2) * hc_mul +
            ((h₀ : ZMod (2 ^ r')) ^ 2 * c * ((a⁻¹ : (ZMod (2 ^ r'))ˣ) : ZMod (2 ^ r'))) * ha1
        have hG0 : quadGaussSum (2 ^ r') b (2 * b * s + 2 * h₀) = quadGaussSum (2 ^ r') b 0 :=
          quadGaussSum_congr_mod (by rw [sub_self]; exact dvd_zero _) (by
            rw [sub_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; exact h2bs)
        have hb_ndvd : ¬ (2 : ℤ) ∣ b := fun h2b ↦ by
          have h2Z : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
          rcases h2Z.dvd_or_dvd h2b with hεa | hd''
          · rcases h2Z.dvd_or_dvd hεa with hε' | ha'
            · have := Int.natAbs_dvd_natAbs.mpr hε'; rw [hε_abs] at this
              exact absurd (Nat.le_of_dvd (by decide) this) (by decide)
            · have hca : Nat.Coprime (ZMod.val (a : ZMod (2 ^ r'))) 2 :=
                (Nat.coprime_pow_right_iff (by omega : 0 < r') _ 2).mp
                  ((ZMod.isUnit_iff_coprime _ _).mp
                    (by rw [ZMod.natCast_zmod_val]; exact a.isUnit))
              exact (Nat.prime_two.coprime_iff_not_dvd.mp hca.symm) (Int.ofNat_dvd.mp ha')
          · exact hd' (Int.ofNat_dvd.mp (h2Z.dvd_of_dvd_pow hd''))
        have hu8 : Odd (ZMod.val (ZMod.cast (a : ZMod (2 ^ r')) : ZMod 8)) := by
          have hunit8 : IsUnit (ZMod.cast (a : ZMod (2 ^ r')) : ZMod 8) :=
            a.isUnit.map (ZMod.castHom (show 8 ∣ 2 ^ r' from Nat.pow_dvd_pow 2 hr') (ZMod 8))
          have hcop8 : Nat.Coprime (ZMod.val (ZMod.cast (a : ZMod (2 ^ r')) : ZMod 8)) 2 :=
            (Nat.coprime_pow_right_iff (by decide : 0 < 3) _ 2).mp
              ((ZMod.isUnit_iff_coprime _ 8).mp (by rw [ZMod.natCast_zmod_val]; exact hunit8))
          exact Nat.coprime_two_right.mp hcop8
        have hcong_e2 : quadGaussSum (2 ^ e2) b 0 =
            quadGaussSum (2 ^ e2)
              (ε * (ZMod.val (ZMod.cast (a : ZMod (2 ^ r')) : ZMod 8) : ℤ) * (d' : ℤ) ^ 2) 0 := by
          apply quadGaussSum_congr_mod _ (by rw [sub_self]; exact dvd_zero _)
          have hmod8 : ((2 ^ e2 : ℕ) : ℤ) ∣
              (ZMod.val (a : ZMod (2 ^ r')) : ℤ) -
                (ZMod.val (ZMod.cast (a : ZMod (2 ^ r')) : ZMod 8) : ℤ) := by
            have h8 : ((8 : ℕ) : ℤ) ∣ (ZMod.val (a : ZMod (2 ^ r')) : ℤ) -
                (ZMod.val (ZMod.cast (a : ZMod (2 ^ r')) : ZMod 8) : ℤ) := by
              rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; push_cast
              rw [ZMod.natCast_zmod_val,
                ← ZMod.cast_natCast (show 8 ∣ 2 ^ r' from Nat.pow_dvd_pow 2 hr'),
                ZMod.natCast_zmod_val]
            exact (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 he2_le3)).trans h8
          rw [show b - ε * (ZMod.val (ZMod.cast (a : ZMod (2 ^ r')) : ZMod 8) : ℤ) * (d' : ℤ) ^ 2 =
              ε * (d' : ℤ) ^ 2 * ((ZMod.val (a : ZMod (2 ^ r')) : ℤ) -
                (ZMod.val (ZMod.cast (a : ZMod (2 ^ r')) : ZMod 8) : ℤ)) by simp only [b]; ring]
          exact dvd_mul_of_dvd_right hmod8 _
        rw [hG0, quadGaussSum_two_pow_zero_reduce (by omega) hb_ndvd, hcong_e2,
          addCharZMod_eq_of_zmod_eq hphase]
        dsimp only [f]; rw [ite_eq_left_iff.mpr fun hc ↦ absurd hu8 hc]; ring
    · refine ⟨fun _ ↦ 0, 0, fun _ ↦ by rw [norm_zero]; positivity, fun a ↦ ?_⟩
      simp only [zero_mul]
      set b : ℤ := ε * (ZMod.val (a : ZMod (2 ^ r')) : ℤ) * (d' : ℤ) ^ 2
      have hsh := quadGaussSum_shift (q := 2 ^ r') b h' ((2 ^ (r' - 1) : ℕ) : ℤ)
      have hlin : quadGaussSum (2 ^ r') b (2 * b * ((2 ^ (r' - 1) : ℕ) : ℤ) + h') =
          quadGaussSum (2 ^ r') b h' :=
        quadGaussSum_congr_mod (by rw [sub_self]; exact dvd_zero _) (by
          refine ⟨b, ?_⟩
          have h2r : (2 : ℤ) * ((2 ^ (r' - 1) : ℕ) : ℤ) = ((2 ^ r' : ℕ) : ℤ) := by
            exact_mod_cast (show 2 * 2 ^ (r' - 1) = 2 ^ r' by
              rw [← pow_succ', Nat.sub_add_cancel (by omega)])
          linear_combination b * h2r)
      have hph : addCharZMod (2 ^ r')
          (b * ((2 ^ (r' - 1) : ℕ) : ℤ) ^ 2 + h' * ((2 ^ (r' - 1) : ℕ) : ℤ)) = -1 := by
        have hsq : ((2 ^ r' : ℕ) : ℤ) ∣ b * ((2 ^ (r' - 1) : ℕ) : ℤ) ^ 2 :=
          dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (by
            rw [← pow_mul]; exact Nat.pow_dvd_pow 2 (by omega))) b
        have hodd : h' % 2 = 1 := by
          rcases Int.emod_two_eq_zero_or_one h' with h0 | h1
          · exact absurd (Int.dvd_of_emod_eq_zero h0) hh2
          · exact h1
        have hsub : ((2 ^ r' : ℕ) : ℤ) ∣
            (b * ((2 ^ (r' - 1) : ℕ) : ℤ) ^ 2 + h' * ((2 ^ (r' - 1) : ℕ) : ℤ)) -
              ((2 ^ (r' - 1) : ℕ) : ℤ) := by
          rcases hsq with ⟨k, hk⟩
          refine ⟨k + h' / 2, ?_⟩
          have h2r : (2 : ℤ) * ((2 ^ (r' - 1) : ℕ) : ℤ) = ((2 ^ r' : ℕ) : ℤ) := by
            exact_mod_cast (show 2 * 2 ^ (r' - 1) = 2 ^ r' by
              rw [← pow_succ', Nat.sub_add_cancel (by omega)])
          have hh' : h' = 2 * (h' / 2) + 1 := by omega
          linear_combination hk + (h' / 2) * h2r + ((2 ^ (r' - 1) : ℕ) : ℤ) * hh'
        rw [addCharZMod_eq_of_dvd_sub hsub,
          show 2 ^ r' = 2 ^ (r' - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel (by omega)],
          show ((2 ^ (r' - 1) : ℕ) : ℤ) = ((2 ^ (r' - 1) : ℕ) : ℤ) * 1 by ring,
          addCharZMod_mul_left (pow_ne_zero _ (by decide)) 2, addCharZMod_def,
          show 2 * (Real.pi : ℂ) * Complex.I * (1 : ℤ) / (2 : ℕ) = Real.pi * Complex.I by
            push_cast; ring, Complex.exp_pi_mul_I]
      rw [hlin, hph] at hsh
      have h2G : (2 : ℂ) * quadGaussSum (2 ^ r') b h' = 0 := by linear_combination hsh
      exact (mul_eq_zero.mp h2G).resolve_left (by norm_num)
  by_cases h2d : 2 ∣ d
  · rcases h2d with ⟨d', rfl⟩
    have hd' : ¬ 2 ∣ d' := fun h ↦ Nat.prime_two.not_isUnit (hd 2 (mul_dvd_mul_left 2 h))
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
    have hr' : 3 ≤ r' := by omega
    have : NeZero (2 ^ r') := ⟨pow_ne_zero r' (by decide)⟩
    have hcop_d' : Nat.Coprime (2 ^ (r' + 2)) (d' ^ 2) :=
      ((Nat.prime_two.coprime_iff_not_dvd.mpr hd').pow_left _).pow_right 2
    by_cases hh4 : ((2 ^ 2 : ℕ) : ℤ) ∣ h
    · obtain ⟨f', w', hf', hG'⟩ := hodd_case hr' hd' (h / ((2 ^ 2 : ℕ) : ℤ))
      have hgcd_eq : Nat.gcd (2 ^ (r' + 2)) ((2 * d') ^ 2) = 2 ^ 2 := by
        rw [mul_pow, gcd_mul_right_of_coprime hcop_d']
        exact Nat.gcd_eq_right (Nat.pow_dvd_pow 2 (by omega))
      refine ⟨fun u ↦ (4 : ℂ) * f' u, 4 * w', ?_, ?_⟩
      · intro u; rw [norm_mul, Complex.norm_ofNat, hgcd_eq]
        calc (4 : ℝ) * ‖f' u‖ ≤ 4 * (Real.sqrt 2 * ((2 ^ r' : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) := by
              gcongr; exact hf' u
          _ = Real.sqrt 2 * ((2 ^ (r' + 2) : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
                ((2 ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Nat.cast_pow, Nat.cast_pow,
                Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) 2,
                ← Real.rpow_natCast (2 : ℝ) r', ← Real.rpow_natCast (2 : ℝ) (r' + 2),
                ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
                ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
                ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
                mul_left_comm, ← Real.rpow_add (by positivity : (0 : ℝ) < 2),
                mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
              congr 2; push_cast; ring
      · intro a
        let π : ZMod (2 ^ (r' + 2)) →+* ZMod (2 ^ r') :=
          ZMod.castHom (Nat.pow_dvd_pow 2 (by omega : r' ≤ r' + 2)) (ZMod (2 ^ r'))
        let a' : (ZMod (2 ^ r'))ˣ := Units.map π.toMonoidHom a
        have hred := quadGaussSum_prime_pow_add_two_mul_sq_gen (by decide : 1 ≤ 2) r'
          (ε * (ZMod.val (a : ZMod (2 ^ (r' + 2))) : ℤ) * (d' : ℤ) ^ 2) h
        rw [show ε * (ZMod.val (a : ZMod (2 ^ (r' + 2))) : ℤ) * ((2 * d' : ℕ) : ℤ) ^ 2 =
            ε * (ZMod.val (a : ZMod (2 ^ (r' + 2))) : ℤ) * (d' : ℤ) ^ 2 * ((2 : ℕ) : ℤ) ^ 2 by
              push_cast; ring, hred, ite_eq_left_iff.mpr fun hc ↦ absurd hh4 hc]
        have ha_mod : ((2 ^ r' : ℕ) : ℤ) ∣
            (ZMod.val (a : ZMod (2 ^ (r' + 2))) : ℤ) - (ZMod.val (a' : ZMod (2 ^ r')) : ℤ) := by
          rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; push_cast
          rw [ZMod.natCast_zmod_val]
          change π (a : ZMod (2 ^ (r' + 2))) =
            ((ZMod.val (a : ZMod (2 ^ (r' + 2))) : ℕ) : ZMod (2 ^ r'))
          conv_lhs => rw [← ZMod.natCast_zmod_val (a : ZMod (2 ^ (r' + 2)))]
          rw [map_natCast]
        have hcong : quadGaussSum (2 ^ r')
            (ε * (ZMod.val (a : ZMod (2 ^ (r' + 2))) : ℤ) * (d' : ℤ) ^ 2)
            (h / ((2 ^ 2 : ℕ) : ℤ)) =
            quadGaussSum (2 ^ r')
              (ε * (ZMod.val (a' : ZMod (2 ^ r')) : ℤ) * (d' : ℤ) ^ 2)
              (h / ((2 ^ 2 : ℕ) : ℤ)) :=
          quadGaussSum_congr_mod (by
            rw [show ε * (ZMod.val (a : ZMod (2 ^ (r' + 2))) : ℤ) * (d' : ℤ) ^ 2 -
                ε * (ZMod.val (a' : ZMod (2 ^ r')) : ℤ) * (d' : ℤ) ^ 2 =
                ε * (d' : ℤ) ^ 2 * ((ZMod.val (a : ZMod (2 ^ (r' + 2))) : ℤ) -
                  (ZMod.val (a' : ZMod (2 ^ r')) : ℤ)) by ring]
            exact dvd_mul_of_dvd_right ha_mod _) (by rw [sub_self]; exact dvd_zero _)
        rw [hcong, hG' a']
        have hcast8 : (ZMod.cast (a' : ZMod (2 ^ r')) : ZMod 8) =
            (ZMod.cast (a : ZMod (2 ^ (r' + 2))) : ZMod 8) := by
          change ZMod.castHom (show 8 ∣ 2 ^ r' from Nat.pow_dvd_pow 2 hr') (ZMod 8)
            (π (a : ZMod (2 ^ (r' + 2)))) =
            ZMod.castHom (show 8 ∣ 2 ^ (r' + 2) from Nat.pow_dvd_pow 2 (show 3 ≤ r' + 2 by omega))
              (ZMod 8) (a : ZMod (2 ^ (r' + 2)))
          rw [← RingHom.comp_apply, ZMod.castHom_comp]
        have he_eq : addCharZMod (2 ^ r')
            (w' * (ZMod.val ((a'⁻¹ : (ZMod (2 ^ r'))ˣ) : ZMod (2 ^ r')) : ℤ)) =
            addCharZMod (2 ^ (r' + 2))
              (4 * w' * (ZMod.val ((a⁻¹ : (ZMod (2 ^ (r' + 2)))ˣ) : ZMod (2 ^ (r' + 2))) : ℤ)) := by
          set y := ZMod.val ((a⁻¹ : (ZMod (2 ^ (r' + 2)))ˣ) : ZMod (2 ^ (r' + 2)))
          have hy : (ZMod.val ((a'⁻¹ : (ZMod (2 ^ r'))ˣ) : ZMod (2 ^ r')) : ZMod (2 ^ r')) =
              (y : ZMod (2 ^ r')) := by
            rw [ZMod.natCast_zmod_val]
            change π ((a⁻¹ : (ZMod (2 ^ (r' + 2)))ˣ) : ZMod (2 ^ (r' + 2))) = (y : ZMod (2 ^ r'))
            rw [← ZMod.natCast_zmod_val ((a⁻¹ : (ZMod (2 ^ (r' + 2)))ˣ) : ZMod (2 ^ (r' + 2))),
              map_natCast]
          have h1 : addCharZMod (2 ^ r')
              (w' * (ZMod.val ((a'⁻¹ : (ZMod (2 ^ r'))ˣ) : ZMod (2 ^ r')) : ℤ)) =
              addCharZMod (2 ^ r') (w' * (y : ℤ)) :=
            addCharZMod_eq_of_zmod_eq (by push_cast; rw [hy])
          rw [h1, show (4 : ℤ) * w' * (y : ℤ) = ((4 : ℕ) : ℤ) * (w' * (y : ℤ)) by push_cast; ring,
            show 2 ^ (r' + 2) = 4 * 2 ^ r' by rw [pow_add, mul_comm]; norm_num,
            addCharZMod_mul_left (by decide)]
        rw [hcast8, he_eq]; norm_num; ring
    · refine ⟨fun _ ↦ 0, 0, fun _ ↦ by rw [norm_zero]; positivity, fun a ↦ ?_⟩
      simp only [zero_mul]
      have hred := quadGaussSum_prime_pow_add_two_mul_sq_gen (by decide : 1 ≤ 2) r'
        (ε * (ZMod.val (a : ZMod (2 ^ (r' + 2))) : ℤ) * (d' : ℤ) ^ 2) h
      rw [show ε * (ZMod.val (a : ZMod (2 ^ (r' + 2))) : ℤ) * ((2 * d' : ℕ) : ℤ) ^ 2 =
          ε * (ZMod.val (a : ZMod (2 ^ (r' + 2))) : ℤ) * (d' : ℤ) ^ 2 * ((2 : ℕ) : ℤ) ^ 2 by
            push_cast; ring, hred, ite_eq_right_iff.mpr fun hc ↦ absurd hc hh4]
  · obtain ⟨f, w, hf, hG⟩ := hodd_case (r' := r) (by omega) h2d h
    have hgcd1 : Nat.gcd (2 ^ r) (d ^ 2) = 1 :=
      ((Nat.prime_two.coprime_iff_not_dvd.mpr h2d).pow_left r).pow_right 2
    refine ⟨f, w, fun u ↦ by simpa [hgcd1] using hf u, hG⟩

end PaperLib.NumberTheory.RomanoffSumset
