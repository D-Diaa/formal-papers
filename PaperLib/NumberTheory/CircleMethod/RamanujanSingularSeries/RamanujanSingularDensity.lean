/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Analytic.WeylSum.Basic
public import PaperLib.NumberTheory.CircleMethod.WaringGoldbach.VinogradovSingularSeries

import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.EulerProduct.Basic
import PaperLib.NumberTheory.Prime.Goldbach.SingularSeries

/-!
# Ramanujan Sums, Waring–Goldbach Singular Series, and Hensel Local Solution Density

This module develops the circle-method singular-series infrastructure connecting classical
Ramanujan trigonometric sums, multiplicative Euler-product factorizations for Waring and
Vinogradov's ternary Goldbach singular series, finite additive-character orthogonality for
congruence counts, and Hensel lifting stabilization of $p$-adic local solution densities.

The Waring singular-series terms, local factors, global series, and congruence counts
(`waringSingularTerm`, `waringLocalFactor`, `waringSingularSeries`, `waringCongruenceCount`,
and `waringNonsingularCount`) are built directly on `CircleMethod.completeModSum` and
`CircleMethod.stdExp` for all $k \ge 1$ and $s \ge 1$, without depending on the heavier
`PerelmuterSum`/`ZetaSeries` chain. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.NumberTheory.CircleMethod.ramanujanTrigSum`: transparent complex-valued alias for the
  canonical integer Ramanujan sum `(ZMod.intRamanujanSum q n : ℂ)`.
* `PaperLib.NumberTheory.CircleMethod.waringSingularTerm`,
  `PaperLib.NumberTheory.CircleMethod.waringLocalFactor`, and
  `PaperLib.NumberTheory.CircleMethod.waringSingularSeries`: the $q$-th term $A(q; k, s, N)$ built
  from `CircleMethod.completeModSum` and `CircleMethod.stdExp`, the local $p$-adic Euler factor
  $\chi_p(k, s, N) = \sum_{\nu = 0}^{\infty} A(p^\nu; k, s, N)$, and the Waring singular series
  $\mathfrak{S}(k, s, N) = \sum_{q = 1}^{\infty} A(q; k, s, N)$.
* `PaperLib.NumberTheory.CircleMethod.waringCongruenceCount` and
  `PaperLib.NumberTheory.CircleMethod.waringNonsingularCount`: the counts of all solutions and
  nonsingular solutions (having at least one unit coordinate) to
  $x_1^k + \cdots + x_s^k \equiv N \pmod{q}$.

## Main results

* `PaperLib.NumberTheory.CircleMethod.ramanujanTrigSum_eq_sum_exp`: trigonometric-sum evaluation
  $c_q(n) = \sum_{1 \le a \le q,\, \gcd(a, q) = 1} \exp(2 \pi i a n / q)$.
* `PaperLib.NumberTheory.CircleMethod.ramanujanSum_kluyverMobius_multiplicative`: Kluyver's exact
  Möbius–totient formula (with exact totient divisibility) and coprime multiplicativity of
  `ramanujanTrigSum`.
* `PaperLib.NumberTheory.CircleMethod.completeModSum_mul_of_coprime`: twisted coprime
  multiplicativity of `CircleMethod.completeModSum` for all $k \ge 1$ and $q_1, q_2 \in \mathbb{N}$
  with $\gcd(q_1, q_2) = 1$.
* `PaperLib.NumberTheory.CircleMethod.waringGoldbach_singularSeries_eulerFactor`: Euler-product
  factorizations for both Waring singular series (under absolute convergence) and
  `PaperLib.CircleMethod.vinogradovSingularSeries` (unconditionally), together with the uniform
  lower bound $1/2 < \mathrm{Re}(\mathfrak{S}_3(N))$ for all odd $N$.
* `PaperLib.NumberTheory.CircleMethod.waringCongruenceCount_div_eq_sum_divisors`: finite
  orthogonality identity $M_q(k, s; N) / q^{s - 1} = \sum_{d \mid q} A(d; k, s, N)$.
* `PaperLib.NumberTheory.CircleMethod.singularFactor_eq_henselLocalSolutionDensity`: identification
  of the local Euler factor $\chi_p(k, s, N)$ as the limit of congruence densities
  $M_{p^\nu}(k, s; N) / (p^\nu)^{s - 1}$, constant nonsingular density when $p \nmid k$,
  and general Hensel lifting lower bound yielding $\mathrm{Re}(\chi_p(k, s, N)) > 0$ from a
  nonsingular solution modulo $p^{2 v_p(k) + 1}$.

## References

* G. H. Hardy and J. E. Littlewood, *Some problems of 'Partitio Numerorum': IV. The singular
  series in Waring's Problem and the value of the number $G(k)$*, Math. Z. **12** (1922),
  161--188, doi:10.1007/bf01482074.
* E. Cohen, *An extension of Ramanujan's sum*, Duke Math. J. **16** (1949), 85--90,
  doi:10.1215/s0012-7094-49-01607-5.
* T. M. Apostol, *Arithmetical properties of generalized Ramanujan sums*, Pacific J. Math.
  **41** (1972), 281--293, doi:10.2140/pjm.1972.41.281.
* R. C. Vaughan, *The Hardy--Littlewood Method*, 2nd ed., Cambridge Tracts in Mathematics
  **125**, Cambridge University Press, 1997, doi:10.1017/cbo9780511470929.
* H. Davenport, *Analytic Methods for Diophantine Equations and Diophantine Inequalities*,
  2nd ed., Cambridge University Press, 2005, doi:10.1017/cbo9780511542893.
-/

public section

namespace PaperLib.NumberTheory.CircleMethod

open scoped BigOperators Topology

/-! ### Section 1: Classical Ramanujan Trigonometric Sums -/

/-- The classical complex-valued Ramanujan sum `c_q(n)`, defined transparently as the complex
cast of the canonical integer Ramanujan sum `ZMod.intRamanujanSum q n`. -/
noncomputable abbrev ramanujanTrigSum (q : ℕ) (n : ℤ) : ℂ :=
  (ZMod.intRamanujanSum q n : ℂ)

private theorem filter_Icc_coprime_eq_range {q : ℕ} (hq : 2 ≤ q) :
    (Finset.Icc 1 q).filter (Nat.Coprime · q) = (Finset.range q).filter (Nat.Coprime · q) := by
  ext a; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  refine ⟨fun ⟨⟨_, hle⟩, hcop⟩ ↦ ⟨lt_of_le_of_ne hle fun h ↦ by
      rw [h, Nat.coprime_self] at hcop; omega, hcop⟩,
    fun ⟨hlt, hcop⟩ ↦ ⟨⟨Nat.pos_of_ne_zero fun h ↦ by
      rw [h, Nat.coprime_zero_left] at hcop; omega, le_of_lt hlt⟩, hcop⟩⟩

/-- Trigonometric-sum evaluation of the classical Ramanujan sum:
`c_q(n) = ∑_{1 ≤ a ≤ q, gcd(a, q) = 1} exp(2 π i a n / q)`. -/
theorem ramanujanTrigSum_eq_sum_exp (q : ℕ) (n : ℤ) :
    ramanujanTrigSum q n =
      ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * n / q)) := by
  symm
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [ramanujanTrigSum, ZMod.intRamanujanSum_zero_left]
  rcases eq_or_ne q 1 with rfl | hq1
  · rw [ramanujanTrigSum, ZMod.intRamanujanSum_one_left,
      show (Finset.Icc 1 1).filter (Nat.Coprime · 1) = {1} by decide, Finset.sum_singleton,
      show Complex.exp (2 * Real.pi * Complex.I * (((1 : ℕ) : ℂ) * (n : ℂ) / ((1 : ℕ) : ℂ))) =
        CircleMethod.stdExp (n : ℝ) by rw [CircleMethod.stdExp_def]; push_cast; ring_nf,
      CircleMethod.stdExp_intCast]; simp
  have : NeZero q := ⟨hq0⟩
  rw [filter_Icc_coprime_eq_range (by omega), ramanujanTrigSum,
    ← ZMod.ramanujanSum_intCast_eq_intRamanujanSum, ZMod.ramanujanSum_eq_sum_coprime]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [show Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (n : ℂ) / (q : ℂ))) =
      CircleMethod.stdExp ((((a : ℤ) * n : ℤ) : ℝ) / (q : ℝ)) by
      rw [CircleMethod.stdExp_def]; push_cast; ring_nf,
    CircleMethod.stdExp_div_eq_stdAddChar]; push_cast; rw [mul_comm]

/-- Kluyver's exact Möbius–totient formula for `ramanujanTrigSum`, accompanied by the exact
totient divisibility `(q / gcd(n, q)).totient ∣ q.totient`. -/
theorem ramanujanTrigSum_kluyver {q : ℕ} (hq : 1 ≤ q) (n : ℤ) :
    (q / Int.gcd n q).totient ∣ q.totient ∧
      ramanujanTrigSum q n =
        (ArithmeticFunction.moebius (q / Int.gcd n q) : ℂ) *
          ((q.totient / (q / Int.gcd n q).totient : ℕ) : ℂ) := by
  have : NeZero q := ⟨by omega⟩
  have hgcd_dvd : Int.gcd n q ∣ q := by simpa [Int.gcd] using Nat.gcd_dvd_right n.natAbs q
  refine ⟨Nat.totient_dvd_of_dvd (Nat.div_dvd_of_dvd hgcd_dvd), ?_⟩
  rw [ramanujanTrigSum, ZMod.intRamanujanSum_eq_holder]; push_cast; rfl

/-- Kluyver's exact Möbius–totient formula written with complex division. -/
theorem ramanujanTrigSum_kluyver_div {q : ℕ} (hq : 1 ≤ q) (n : ℤ) :
    ramanujanTrigSum q n =
      (ArithmeticFunction.moebius (q / Int.gcd n q) : ℂ) *
        ((q.totient : ℂ) / ((q / Int.gcd n q).totient : ℂ)) := by
  obtain ⟨hdvd, hkl⟩ := ramanujanTrigSum_kluyver hq n
  have hgcd_dvd : Int.gcd n q ∣ q := by simpa [Int.gcd] using Nat.gcd_dvd_right n.natAbs q
  have hdiv_pos : 0 < q / Int.gcd n q :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hgcd_dvd) (Nat.pos_of_dvd_of_pos hgcd_dvd (by omega))
  rw [hkl, Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hdiv_pos).ne')]

/-- Combined statement of Kluyver's exact Möbius–totient evaluation and coprime multiplicativity
for classical Ramanujan trigonometric sums. -/
theorem ramanujanSum_kluyverMobius_multiplicative :
    (∀ (q : ℕ) (n : ℤ), 1 ≤ q →
      (q / Int.gcd n q).totient ∣ q.totient ∧
        ramanujanTrigSum q n =
          (ArithmeticFunction.moebius (q / Int.gcd n q) : ℂ) *
            ((q.totient / (q / Int.gcd n q).totient : ℕ) : ℂ)) ∧
    (∀ (q₁ q₂ : ℕ) (n : ℤ), q₁.Coprime q₂ →
      ramanujanTrigSum (q₁ * q₂) n = ramanujanTrigSum q₁ n * ramanujanTrigSum q₂ n) :=
  ⟨fun _ n hq ↦ ramanujanTrigSum_kluyver hq n,
    fun _ _ n hcop ↦ by simp [ramanujanTrigSum, ZMod.intRamanujanSum_mul_of_coprime hcop]⟩

/-! ### Section 2: Complete Gauss–Waring Exponential Sums and Waring Singular Series -/

private theorem im_tsum_eq_zero {α : Type*} {f : α → ℂ} (h : ∀ x, (f x).im = 0) :
    (∑' x, f x).im = 0 := by
  by_cases hs : Summable f
  · rw [Complex.im_tsum hs]; simp [h]
  · simp [tsum_eq_zero_of_not_summable hs]

private def posRep {q : ℕ} (r : ZMod q) : ℕ :=
  if r.val = 0 then q else r.val

private lemma posRep_mem_Icc {q : ℕ} [NeZero q] (r : ZMod q) :
    posRep r ∈ Finset.Icc 1 q := by
  have := NeZero.pos q; have := ZMod.val_lt r
  simp only [posRep, Finset.mem_Icc]; split_ifs <;> omega

private lemma natCast_posRep {q : ℕ} [NeZero q] (r : ZMod q) : (posRep r : ZMod q) = r := by
  simp only [posRep]; split_ifs with h0
  · simpa [h0] using ZMod.natCast_zmod_val r
  · exact ZMod.natCast_zmod_val r

private lemma natCast_zmod_injOn_Icc {q : ℕ} {r₁ r₂ : ℕ}
    (hr₁ : r₁ ∈ Finset.Icc 1 q) (hr₂ : r₂ ∈ Finset.Icc 1 q)
    (h : (r₁ : ZMod q) = (r₂ : ZMod q)) : r₁ = r₂ := by
  simp only [Finset.mem_Icc] at hr₁ hr₂
  have hm := congrArg ZMod.val h; simp only [ZMod.val_natCast] at hm
  by_cases h1 : r₁ = q <;> by_cases h2 : r₂ = q
  · omega
  · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hm; omega
  · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hm; omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm; exact hm

private theorem sum_Icc_eq_sum_zmod {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    ∑ r ∈ Finset.Icc 1 q, f (r : ZMod q) = ∑ r : ZMod q, f r :=
  Finset.sum_bij (fun r _ ↦ (r : ZMod q)) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ hr₁ _ hr₂ h ↦ natCast_zmod_injOn_Icc hr₁ hr₂ h)
    (fun r _ ↦ ⟨posRep r, posRep_mem_Icc r, natCast_posRep r⟩) (fun _ _ ↦ rfl)

private theorem sum_Icc_mul_zmod {d : ℕ} (g : ℕ) (f : ZMod d → ℂ) :
    ∑ r ∈ Finset.Icc 1 (g * d), f (r : ZMod d) =
      (g : ℂ) * ∑ r ∈ Finset.Icc 1 d, f (r : ZMod d) := by
  induction g with
  | zero => simp
  | succ g ih =>
    have hdisj : Disjoint (Finset.Icc 1 (g * d)) (Finset.Icc (g * d + 1) ((g + 1) * d)) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
    have hunion : Finset.Icc 1 ((g + 1) * d) =
        Finset.Icc 1 (g * d) ∪ Finset.Icc (g * d + 1) ((g + 1) * d) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_union, Nat.succ_mul]; omega
    have hshift : ∑ r ∈ Finset.Icc (g * d + 1) ((g + 1) * d), f (r : ZMod d) =
        ∑ r ∈ Finset.Icc 1 d, f (r : ZMod d) :=
      (Finset.sum_bij (fun r _ ↦ g * d + r)
        (fun r hr ↦ by simp only [Finset.mem_Icc, Nat.succ_mul] at hr ⊢; omega)
        (fun _ _ _ _ h ↦ Nat.add_left_cancel h)
        (fun r hr ↦ by
          simp only [Finset.mem_Icc, Nat.succ_mul] at hr
          exact ⟨r - g * d, Finset.mem_Icc.mpr (by omega), by omega⟩)
        (fun _ _ ↦ by simp [Nat.cast_add, Nat.cast_mul])).symm
    rw [hunion, Finset.sum_union hdisj, ih, hshift, Nat.cast_succ, add_mul, one_mul]

private lemma zmod_pow_eq_mul_pred {m k : ℕ} (hk : 1 ≤ k) (x : ZMod m) :
    x ^ k = x * x ^ (k - 1) := by
  rw [← pow_succ', Nat.sub_add_cancel hk]

private lemma add_pow_of_mul_eq_zero {R : Type*} [CommRing R] {x y : R} (hxy : x * y = 0)
    {k : ℕ} (hk : 1 ≤ k) : (x + y) ^ k = x ^ k + y ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show 1 + (d + 1) = (1 + d) + 1 by omega, pow_succ, ih (by omega), pow_succ, pow_succ]
    have h1 : x ^ (1 + d) * y = 0 := by rw [add_comm 1 d, pow_succ, mul_assoc, hxy, mul_zero]
    have h2 : y ^ (1 + d) * x = 0 := by
      rw [add_comm 1 d, pow_succ, mul_assoc, mul_comm y x, hxy, mul_zero]
    linear_combination h1 + h2

private lemma stdAddChar_mul_right_mod {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (m : ℤ) :
    (ZMod.stdAddChar (((q₂ : ℤ) * m : ℤ) : ZMod (q₁ * q₂)) : ℂ) =
      ZMod.stdAddChar (m : ZMod q₁) := by
  have hq₂ : (q₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q₂)
  rw [← CircleMethod.stdExp_div_eq_stdAddChar, ← CircleMethod.stdExp_div_eq_stdAddChar]
  congr 1; push_cast; field_simp [hq₂]

private lemma stdAddChar_mul_left_mod {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (m : ℤ) :
    (ZMod.stdAddChar (((q₁ : ℤ) * m : ℤ) : ZMod (q₁ * q₂)) : ℂ) =
      ZMod.stdAddChar (m : ZMod q₂) := by
  have hq₁ : (q₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q₁)
  rw [← CircleMethod.stdExp_div_eq_stdAddChar, ← CircleMethod.stdExp_div_eq_stdAddChar]
  congr 1; push_cast; field_simp [hq₁]

private lemma star_stdAddChar {q : ℕ} [NeZero q] (z : ZMod q) :
    starRingEnd ℂ (ZMod.stdAddChar z : ℂ) = ZMod.stdAddChar (-z) := by
  have hz : (ZMod.stdAddChar z : ℂ) = CircleMethod.stdExp (((z.val : ℤ) : ℝ) / q) := by
    rw [CircleMethod.stdExp_div_eq_stdAddChar]; simp
  rw [hz, show starRingEnd ℂ (CircleMethod.stdExp _) = star (CircleMethod.stdExp _) from rfl,
    CircleMethod.star_stdExp,
    show -(((z.val : ℤ) : ℝ) / (q : ℝ)) = (((-(z.val : ℤ) : ℤ) : ℝ) / (q : ℝ)) by
      push_cast; ring, CircleMethod.stdExp_div_eq_stdAddChar]; simp

private lemma sum_stdAddChar_mul_unit_pow {k q : ℕ} [NeZero q] (a : ZMod q) (v : (ZMod q)ˣ) :
    ∑ r : ZMod q, (ZMod.stdAddChar (a * (v : ZMod q) ^ k * r ^ k) : ℂ) =
      ∑ r : ZMod q, (ZMod.stdAddChar (a * r ^ k) : ℂ) := by
  let e : ZMod q ≃ ZMod q :=
    { toFun := ((v : ZMod q) * ·), invFun := ((v⁻¹ : (ZMod q)ˣ) * ·),
      left_inv := fun r ↦ by simp [← mul_assoc], right_inv := fun r ↦ by simp [← mul_assoc] }
  refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans (Equiv.sum_comp e _)
  change ZMod.stdAddChar (a * (v : ZMod q) ^ k * r ^ k) =
    ZMod.stdAddChar (a * ((v : ZMod q) * r) ^ k)
  rw [mul_pow, mul_assoc]

private theorem completeModSum_one_mod (k : ℕ) (a : ℤ) :
    CircleMethod.completeModSum k 1 a = 1 := by
  rw [CircleMethod.completeModSum_def]
  simp [CircleMethod.stdExp_intCast]

private lemma stdExp_mul_pow_div_eq_stdAddChar {k d : ℕ} [NeZero d] (b : ℤ) (r : ℕ) :
    CircleMethod.stdExp ((b : ℝ) * (r : ℝ) ^ k / (d : ℝ)) =
      ZMod.stdAddChar ((b : ZMod d) * (r : ZMod d) ^ k) := by
  rw [show (b : ℝ) * (r : ℝ) ^ k / (d : ℝ) = (((b * (r : ℤ) ^ k : ℤ) : ℝ) / (d : ℝ)) by
    push_cast; rfl, CircleMethod.stdExp_div_eq_stdAddChar]; push_cast; rfl

private theorem completeModSum_eq_sum_zmod (k q : ℕ) [NeZero q] (a : ℤ) :
    CircleMethod.completeModSum k q a =
      ∑ r : ZMod q, (ZMod.stdAddChar ((a : ZMod q) * r ^ k) : ℂ) := by
  rw [CircleMethod.completeModSum_def]
  simp_rw [stdExp_mul_pow_div_eq_stdAddChar]
  exact sum_Icc_eq_sum_zmod fun r ↦ (ZMod.stdAddChar ((a : ZMod q) * r ^ k) : ℂ)

private theorem completeModSum_mul_cancel {k g d : ℕ} (hg : 1 ≤ g) (hd : 1 ≤ d) (b : ℤ) :
    CircleMethod.completeModSum k (g * d) ((g : ℤ) * b) =
      (g : ℂ) * CircleMethod.completeModSum k d b := by
  have : NeZero d := ⟨by omega⟩
  have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [CircleMethod.completeModSum_def]
  have hterm : ∀ r : ℕ,
      CircleMethod.stdExp ((((g : ℤ) * b : ℤ) : ℝ) * (r : ℝ) ^ k / ((g * d : ℕ) : ℝ)) =
        ZMod.stdAddChar ((b : ZMod d) * (r : ZMod d) ^ k) := fun r ↦ by
    rw [show (((g : ℤ) * b : ℤ) : ℝ) * (r : ℝ) ^ k / ((g * d : ℕ) : ℝ) =
      (b : ℝ) * (r : ℝ) ^ k / (d : ℝ) by push_cast; field_simp [hgR],
      stdExp_mul_pow_div_eq_stdAddChar]
  simp_rw [hterm, stdExp_mul_pow_div_eq_stdAddChar]
  exact sum_Icc_mul_zmod g fun x ↦ (ZMod.stdAddChar ((b : ZMod d) * x ^ k) : ℂ)

/-- Twisted multiplicativity of `CircleMethod.completeModSum` in coprime moduli for `1 ≤ k`. -/
theorem completeModSum_mul_of_coprime {k q₁ q₂ : ℕ} (hk : 1 ≤ k) (hcop : q₁.Coprime q₂)
    (a : ℤ) :
    CircleMethod.completeModSum k (q₁ * q₂) a =
      CircleMethod.completeModSum k q₁ (a * (q₂ : ℤ) ^ (k - 1)) *
        CircleMethod.completeModSum k q₂ (a * (q₁ : ℤ) ^ (k - 1)) := by
  rcases eq_or_ne q₁ 0 with rfl | hq₁
  · simp [CircleMethod.completeModSum_zero_mod]
  rcases eq_or_ne q₂ 0 with rfl | hq₂
  · simp [CircleMethod.completeModSum_zero_mod]
  have : NeZero q₁ := ⟨hq₁⟩; have : NeZero q₂ := ⟨hq₂⟩
  have : NeZero (q₁ * q₂) := ⟨Nat.mul_ne_zero hq₁ hq₂⟩
  simp_rw [completeModSum_eq_sum_zmod]; rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  let φ : ZMod q₁ × ZMod q₂ → ZMod (q₁ * q₂) := fun p ↦
    (q₂ : ZMod (q₁ * q₂)) * (p.1.val : ZMod (q₁ * q₂)) +
      (q₁ : ZMod (q₁ * q₂)) * (p.2.val : ZMod (q₁ * q₂))
  have hφ_inj : Function.Injective φ := fun ⟨r₁, r₂⟩ ⟨s₁, s₂⟩ h ↦ by
    have h1 := congrArg (ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁)) h
    have h2 := congrArg (ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂)) h
    simp only [φ, map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero, zero_add,
      ZMod.natCast_zmod_val] at h1 h2
    exact Prod.ext (((ZMod.isUnit_iff_coprime q₂ q₁).mpr hcop.symm).mul_left_cancel h1)
      (((ZMod.isUnit_iff_coprime q₁ q₂).mpr hcop).mul_left_cancel h2)
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by simp [ZMod.card]⟩
  refine (Finset.sum_bij (fun p _ ↦ φ p) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ hφ_inj h) (fun r _ ↦ let ⟨p, hp⟩ := hφ_bij.2 r; ⟨p, Finset.mem_univ _, hp⟩)
    (fun p _ ↦ ?_)).symm
  have hxy : ((q₂ : ZMod (q₁ * q₂)) * (p.1.val : ZMod (q₁ * q₂))) *
      ((q₁ : ZMod (q₁ * q₂)) * (p.2.val : ZMod (q₁ * q₂))) = 0 := by
    have h0 : (q₁ : ZMod (q₁ * q₂)) * (q₂ : ZMod (q₁ * q₂)) = 0 := by
      rw [← Nat.cast_mul, ZMod.natCast_self]
    linear_combination ((p.1.val : ZMod (q₁ * q₂)) * (p.2.val : ZMod (q₁ * q₂))) * h0
  rw [show φ p ^ k = ((q₂ : ZMod (q₁ * q₂)) * (p.1.val : ZMod (q₁ * q₂))) ^ k +
      ((q₁ : ZMod (q₁ * q₂)) * (p.2.val : ZMod (q₁ * q₂))) ^ k from
    add_pow_of_mul_eq_zero hxy hk, mul_add, AddChar.map_add_eq_mul]
  have ht1 : (ZMod.stdAddChar ((a : ZMod (q₁ * q₂)) *
      ((q₂ : ZMod (q₁ * q₂)) * (p.1.val : ZMod (q₁ * q₂))) ^ k) : ℂ) =
      ZMod.stdAddChar ((((a * (q₂ : ℤ) ^ (k - 1) : ℤ) : ZMod q₁)) * p.1 ^ k) := by
    rw [show (a : ZMod (q₁ * q₂)) * ((q₂ : ZMod (q₁ * q₂)) * (p.1.val : ZMod (q₁ * q₂))) ^ k =
        (((q₂ : ℤ) * (a * (q₂ : ℤ) ^ (k - 1) * (p.1.val : ℤ) ^ k) : ℤ) : ZMod (q₁ * q₂)) by
      rw [mul_pow]; push_cast; rw [zmod_pow_eq_mul_pred hk]; ring,
      stdAddChar_mul_right_mod]; push_cast; simp
  have ht2 : (ZMod.stdAddChar ((a : ZMod (q₁ * q₂)) *
      ((q₁ : ZMod (q₁ * q₂)) * (p.2.val : ZMod (q₁ * q₂))) ^ k) : ℂ) =
      ZMod.stdAddChar ((((a * (q₁ : ℤ) ^ (k - 1) : ℤ) : ZMod q₂)) * p.2 ^ k) := by
    rw [show (a : ZMod (q₁ * q₂)) * ((q₁ : ZMod (q₁ * q₂)) * (p.2.val : ZMod (q₁ * q₂))) ^ k =
        (((q₁ : ℤ) * (a * (q₁ : ℤ) ^ (k - 1) * (p.2.val : ℤ) ^ k) : ℤ) : ZMod (q₁ * q₂)) by
      rw [mul_pow]; push_cast; rw [zmod_pow_eq_mul_pred hk]; ring,
      stdAddChar_mul_left_mod]; push_cast; simp
  exact congrArg₂ (· * ·) ht1.symm ht2.symm

/-- The `q`-th term `A(q; k, s, N)` of the Waring singular series, built directly on
`CircleMethod.completeModSum` and `CircleMethod.stdExp`. -/
noncomputable def waringSingularTerm (k s q N : ℕ) : ℂ :=
  ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
    ((q : ℂ)⁻¹ * CircleMethod.completeModSum k q (a : ℤ)) ^ s *
      CircleMethod.stdExp (-((a : ℝ) * (N : ℝ) / (q : ℝ)))

/-- Definitional unfolding of `waringSingularTerm`. -/
theorem waringSingularTerm_def (k s q N : ℕ) :
    waringSingularTerm k s q N =
      ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        ((q : ℂ)⁻¹ * CircleMethod.completeModSum k q (a : ℤ)) ^ s *
          CircleMethod.stdExp (-((a : ℝ) * (N : ℝ) / (q : ℝ))) := by rfl

private theorem waringSingularTerm_eq_sum_units (k s q N : ℕ) [NeZero q] :
    waringSingularTerm k s q N =
      ∑ u : (ZMod q)ˣ,
        ((q : ℂ)⁻¹ * ∑ r : ZMod q, (ZMod.stdAddChar ((u : ZMod q) * r ^ k) : ℂ)) ^ s *
          (ZMod.stdAddChar (-((u : ZMod q) * (N : ZMod q))) : ℂ) := by
  rw [waringSingularTerm_def]
  refine Finset.sum_bij (fun a ha ↦ ZMod.unitOfCoprime a (Finset.mem_filter.mp ha).2)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ ha₁ _ ha₂ h ↦ natCast_zmod_injOn_Icc (Finset.mem_filter.mp ha₁).1
      (Finset.mem_filter.mp ha₂).1 (by simpa [ZMod.coe_unitOfCoprime] using congrArg Units.val h))
    (fun u _ ↦ ⟨posRep (u : ZMod q),
      Finset.mem_filter.mpr ⟨posRep_mem_Icc _,
        (ZMod.isUnit_iff_coprime (posRep (u : ZMod q)) q).mp
          (by rw [natCast_posRep]; exact u.isUnit)⟩,
      Units.ext (by simpa [ZMod.coe_unitOfCoprime] using natCast_posRep (u : ZMod q))⟩)
    (fun a _ ↦ ?_)
  rw [completeModSum_eq_sum_zmod, ZMod.coe_unitOfCoprime,
    show -((a : ℝ) * (N : ℝ) / (q : ℝ)) = (((-((a : ℤ) * (N : ℤ)) : ℤ) : ℝ) / (q : ℝ)) by
      push_cast; ring,
    CircleMethod.stdExp_div_eq_stdAddChar]; push_cast; rfl

/-- At modulus `0`, the Waring singular series term vanishes. -/
@[simp] theorem waringSingularTerm_zero_mod (k s N : ℕ) : waringSingularTerm k s 0 N = 0 := by
  simp [waringSingularTerm_def]

/-- At modulus `1`, the Waring singular series term equals `1`. -/
@[simp] theorem waringSingularTerm_one_mod (k s N : ℕ) : waringSingularTerm k s 1 N = 1 := by
  rw [waringSingularTerm_def, show (Finset.Icc 1 1).filter (Nat.Coprime · 1) = {1} by decide,
    Finset.sum_singleton, Nat.cast_one, inv_one, one_mul, completeModSum_one_mod,
    one_pow, one_mul,
    show -(((1 : ℕ) : ℝ) * (N : ℝ) / ((1 : ℕ) : ℝ)) = ((-(N : ℤ) : ℤ) : ℝ) by push_cast; ring,
    CircleMethod.stdExp_intCast]

/-- Every Waring singular series term is purely real. -/
theorem waringSingularTerm_im_eq_zero (k s q N : ℕ) : (waringSingularTerm k s q N).im = 0 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  have : NeZero q := ⟨hq0⟩
  rw [← Complex.conj_eq_iff_im, waringSingularTerm_eq_sum_units, map_sum]
  refine (Equiv.sum_comp (Equiv.mulLeft (-1 : (ZMod q)ˣ)) _).symm.trans ?_
  refine Finset.sum_congr rfl fun u _ ↦ ?_; simp [star_stdAddChar]

/-- Multiplicativity of the Waring singular series term in coprime moduli for `1 ≤ k`. -/
theorem waringSingularTerm_mul_of_coprime {k q₁ q₂ : ℕ} (hk : 1 ≤ k) (hcop : q₁.Coprime q₂)
    (s N : ℕ) :
    waringSingularTerm k s (q₁ * q₂) N =
      waringSingularTerm k s q₁ N * waringSingularTerm k s q₂ N := by
  rcases eq_or_ne q₁ 0 with rfl | hq₁
  · simp
  rcases eq_or_ne q₂ 0 with rfl | hq₂
  · simp
  have : NeZero q₁ := ⟨hq₁⟩; have : NeZero q₂ := ⟨hq₂⟩
  have : NeZero (q₁ * q₂) := ⟨Nat.mul_ne_zero hq₁ hq₂⟩
  simp_rw [waringSingularTerm_eq_sum_units]; rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  let uq₂ : (ZMod q₁)ˣ := ZMod.unitOfCoprime q₂ hcop.symm
  let uq₁ : (ZMod q₂)ˣ := ZMod.unitOfCoprime q₁ hcop
  let e : (ZMod q₁)ˣ × (ZMod q₂)ˣ ≃ (ZMod (q₁ * q₂))ˣ :=
    (Equiv.prodCongr (Equiv.mulLeft uq₂) (Equiv.mulLeft uq₁)).trans
      (MulEquiv.prodUnits.symm.trans
        (Units.mapEquiv (ZMod.chineseRemainder hcop).symm.toMulEquiv)).toEquiv
  refine (Equiv.sum_comp e _).symm.trans (Finset.sum_congr rfl fun ⟨u₁, u₂⟩ _ ↦ ?_)
  let a : ℤ := (q₂ : ℤ) * ((u₁ : ZMod q₁).val : ℤ) + (q₁ : ℤ) * ((u₂ : ZMod q₂).val : ℤ)
  have he_val : (e (u₁, u₂) : ZMod (q₁ * q₂)) = (a : ZMod (q₁ * q₂)) := by
    apply (ZMod.chineseRemainder hcop).injective
    have hlhs : ZMod.chineseRemainder hcop (e (u₁, u₂) : ZMod (q₁ * q₂)) =
        ((q₂ : ZMod q₁) * (u₁ : ZMod q₁), (q₁ : ZMod q₂) * (u₂ : ZMod q₂)) := by
      change ZMod.chineseRemainder hcop ((ZMod.chineseRemainder hcop).symm
        (((uq₂ * u₁ : (ZMod q₁)ˣ) : ZMod q₁), ((uq₁ * u₂ : (ZMod q₂)ˣ) : ZMod q₂))) = _
      rw [RingEquiv.apply_symm_apply]; simp [uq₂, uq₁, ZMod.coe_unitOfCoprime]
    rw [hlhs, map_intCast]; exact Prod.ext (by simp [a]) (by simp [a])
  have hS : ∑ r : ZMod (q₁ * q₂), (ZMod.stdAddChar ((e (u₁, u₂) : ZMod (q₁ * q₂)) * r ^ k) : ℂ) =
      (∑ r : ZMod q₁, (ZMod.stdAddChar ((u₁ : ZMod q₁) * r ^ k) : ℂ)) *
        (∑ r : ZMod q₂, (ZMod.stdAddChar ((u₂ : ZMod q₂) * r ^ k) : ℂ)) := by
    rw [he_val, ← completeModSum_eq_sum_zmod, completeModSum_mul_of_coprime hk hcop a,
      completeModSum_eq_sum_zmod, completeModSum_eq_sum_zmod]
    congr 1
    · rw [← sum_stdAddChar_mul_unit_pow (u₁ : ZMod q₁) uq₂]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 2; push_cast [a, uq₂, ZMod.coe_unitOfCoprime]
      rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val,
        zmod_pow_eq_mul_pred hk]; ring
    · rw [← sum_stdAddChar_mul_unit_pow (u₂ : ZMod q₂) uq₁]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 2; push_cast [a, uq₁, ZMod.coe_unitOfCoprime]
      rw [ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val,
        zmod_pow_eq_mul_pred hk]; ring
  have hE : (ZMod.stdAddChar (-((e (u₁, u₂) : ZMod (q₁ * q₂)) * (N : ZMod (q₁ * q₂)))) : ℂ) =
      (ZMod.stdAddChar (-((u₁ : ZMod q₁) * (N : ZMod q₁))) : ℂ) *
        (ZMod.stdAddChar (-((u₂ : ZMod q₂) * (N : ZMod q₂))) : ℂ) := by
    rw [he_val, show -((a : ZMod (q₁ * q₂)) * (N : ZMod (q₁ * q₂))) =
        (((q₂ : ℤ) * (-((u₁ : ZMod q₁).val * (N : ℤ))) : ℤ) : ZMod (q₁ * q₂)) +
          (((q₁ : ℤ) * (-((u₂ : ZMod q₂).val * (N : ℤ))) : ℤ) : ZMod (q₁ * q₂)) by
      push_cast [a]; ring,
      AddChar.map_add_eq_mul, stdAddChar_mul_right_mod, stdAddChar_mul_left_mod]
    push_cast; simp
  rw [hS, hE, Nat.cast_mul, mul_inv]; ring

/-- The local `p`-adic Euler factor `χ_p(k, s, N) = ∑' ν, A(p^ν; k, s, N)`. -/
noncomputable def waringLocalFactor (k s p N : ℕ) : ℂ :=
  ∑' ν : ℕ, waringSingularTerm k s (p ^ ν) N

/-- Definitional unfolding of `waringLocalFactor`. -/
theorem waringLocalFactor_def (k s p N : ℕ) :
    waringLocalFactor k s p N = ∑' ν : ℕ, waringSingularTerm k s (p ^ ν) N := by rfl

/-- The local `p`-adic Euler factor is purely real. -/
theorem waringLocalFactor_im_eq_zero (k s p N : ℕ) : (waringLocalFactor k s p N).im = 0 := by
  rw [waringLocalFactor_def]
  exact im_tsum_eq_zero fun ν ↦ waringSingularTerm_im_eq_zero k s (p ^ ν) N

/-- The Waring singular series `𝔖(k, s, N) = ∑' q, A(q; k, s, N)`. -/
noncomputable def waringSingularSeries (k s N : ℕ) : ℂ :=
  ∑' q : ℕ, waringSingularTerm k s q N

/-- Definitional unfolding of `waringSingularSeries`. -/
theorem waringSingularSeries_def (k s N : ℕ) :
    waringSingularSeries k s N = ∑' q : ℕ, waringSingularTerm k s q N := by rfl

/-- The Waring singular series is purely real. -/
theorem waringSingularSeries_im_eq_zero (k s N : ℕ) : (waringSingularSeries k s N).im = 0 := by
  rw [waringSingularSeries_def]
  exact im_tsum_eq_zero fun q ↦ waringSingularTerm_im_eq_zero k s q N

/-- Euler-product factorization (`HasProd` form) for the Waring singular series under absolute
convergence. -/
theorem waringSingularSeries_hasProd {k : ℕ} (hk : 1 ≤ k) (s N : ℕ)
    (hsum : Summable (fun q : ℕ ↦ ‖waringSingularTerm k s q N‖)) :
    HasProd (fun p : Nat.Primes ↦ waringLocalFactor k s (p : ℕ) N)
      (waringSingularSeries k s N) := by
  simpa only [waringLocalFactor_def, waringSingularSeries_def] using
    EulerProduct.eulerProduct_hasProd (f := fun q ↦ waringSingularTerm k s q N)
      (waringSingularTerm_one_mod k s N) (fun hcop ↦ waringSingularTerm_mul_of_coprime hk hcop s N)
      hsum (waringSingularTerm_zero_mod k s N)

/-- Euler-product factorization (`∏'` form) for the Waring singular series under absolute
convergence. -/
theorem waringSingularSeries_tprod {k : ℕ} (hk : 1 ≤ k) (s N : ℕ)
    (hsum : Summable (fun q : ℕ ↦ ‖waringSingularTerm k s q N‖)) :
    ∏' p : Nat.Primes, waringLocalFactor k s (p : ℕ) N = waringSingularSeries k s N :=
  (waringSingularSeries_hasProd hk s N hsum).tprod_eq

/-! ### Section 3: Euler Product for Vinogradov's Ternary Goldbach Singular Series -/

private theorem vinogradovSingularTerm_eq_realCast (q N : ℕ) :
    PaperLib.CircleMethod.vinogradovSingularTerm q N =
      (PaperLib.Goldbach.ternarySingularTerm N q : ℂ) := by
  rw [PaperLib.CircleMethod.vinogradovSingularTerm_def, PaperLib.Goldbach.ternarySingularTerm_def]
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  simp only [hq0, ↓reduceIte]
  have hμ3 : (ArithmeticFunction.moebius q : ℂ) ^ 3 = (ArithmeticFunction.moebius q : ℂ) := by
    by_cases hsq : Squarefree q
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
  rw [hμ3]; push_cast; ring

/-- Coprime multiplicativity of `PaperLib.CircleMethod.vinogradovSingularTerm`. -/
theorem vinogradovSingularTerm_mul_of_coprime {q₁ q₂ : ℕ} (hcop : q₁.Coprime q₂) (N : ℕ) :
    PaperLib.CircleMethod.vinogradovSingularTerm (q₁ * q₂) N =
      PaperLib.CircleMethod.vinogradovSingularTerm q₁ N *
        PaperLib.CircleMethod.vinogradovSingularTerm q₂ N := by
  simp_rw [vinogradovSingularTerm_eq_realCast,
    PaperLib.Goldbach.ternarySingularTerm_mul_of_coprime hcop]
  push_cast; rfl

/-- Absolute summability of `PaperLib.CircleMethod.vinogradovSingularTerm`. -/
theorem summable_norm_vinogradovSingularTerm (N : ℕ) :
    Summable (fun q : ℕ ↦ ‖PaperLib.CircleMethod.vinogradovSingularTerm q N‖) := by
  have hbase : Summable (fun q : ℕ ↦ 4 * ((q : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 4
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) hbase
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [PaperLib.CircleMethod.vinogradovSingularTerm_zero_mod]
  simpa [div_eq_mul_inv] using
    PaperLib.CircleMethod.norm_vinogradovSingularTerm_le (Nat.pos_of_ne_zero hq0) N

private theorem tsum_vinogradovSingularTerm_prime_pow {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∑' e : ℕ, PaperLib.CircleMethod.vinogradovSingularTerm (p ^ e) N =
      1 + PaperLib.CircleMethod.vinogradovSingularTerm p N := by
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · simp [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1),
      PaperLib.CircleMethod.vinogradovSingularTerm_one]
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
    have hnsq : ¬ Squarefree (p ^ e) := fun hsq ↦
      hp.not_isUnit (hsq p (pow_two p ▸ pow_dvd_pow p (by omega)))
    rw [vinogradovSingularTerm_eq_realCast,
      PaperLib.Goldbach.ternarySingularTerm_eq_zero_of_not_squarefree hnsq]; simp

/-- Unconditional Euler-product factorization (`HasProd` form) for
`PaperLib.CircleMethod.vinogradovSingularSeries`. -/
theorem vinogradovSingularSeries_hasProd (N : ℕ) :
    HasProd (fun p : Nat.Primes ↦ 1 + PaperLib.CircleMethod.vinogradovSingularTerm (p : ℕ) N)
      (PaperLib.CircleMethod.vinogradovSingularSeries N) := by
  have h := EulerProduct.eulerProduct_hasProd
    (f := fun q ↦ PaperLib.CircleMethod.vinogradovSingularTerm q N)
    (PaperLib.CircleMethod.vinogradovSingularTerm_one N)
    (fun hcop ↦ vinogradovSingularTerm_mul_of_coprime hcop N)
    (summable_norm_vinogradovSingularTerm N)
    (PaperLib.CircleMethod.vinogradovSingularTerm_zero_mod N)
  have hfun :
      (fun p : Nat.Primes ↦
        ∑' e : ℕ, PaperLib.CircleMethod.vinogradovSingularTerm ((p : ℕ) ^ e) N) =
      (fun p : Nat.Primes ↦ 1 + PaperLib.CircleMethod.vinogradovSingularTerm (p : ℕ) N) :=
    funext fun p ↦ tsum_vinogradovSingularTerm_prime_pow p.prop N
  simpa only [hfun, PaperLib.CircleMethod.vinogradovSingularSeries_def] using h

/-- Unconditional Euler-product factorization (`∏'` form) for
`PaperLib.CircleMethod.vinogradovSingularSeries`. -/
theorem vinogradovSingularSeries_tprod (N : ℕ) :
    ∏' p : Nat.Primes, (1 + PaperLib.CircleMethod.vinogradovSingularTerm (p : ℕ) N) =
      PaperLib.CircleMethod.vinogradovSingularSeries N :=
  (vinogradovSingularSeries_hasProd N).tprod_eq

/-- Unified Euler-product factorization theorem for Waring singular series (under absolute
convergence) and `PaperLib.CircleMethod.vinogradovSingularSeries` (unconditionally), together with
uniform positivity for all odd integers. -/
theorem waringGoldbach_singularSeries_eulerFactor :
    (∀ (k s N : ℕ), 1 ≤ k → Summable (fun q : ℕ ↦ ‖waringSingularTerm k s q N‖) →
      HasProd (fun p : Nat.Primes ↦ waringLocalFactor k s (p : ℕ) N)
        (waringSingularSeries k s N) ∧
      ∏' p : Nat.Primes, waringLocalFactor k s (p : ℕ) N = waringSingularSeries k s N) ∧
    (∀ N : ℕ,
      HasProd (fun p : Nat.Primes ↦ 1 + PaperLib.CircleMethod.vinogradovSingularTerm (p : ℕ) N)
        (PaperLib.CircleMethod.vinogradovSingularSeries N) ∧
      ∏' p : Nat.Primes, (1 + PaperLib.CircleMethod.vinogradovSingularTerm (p : ℕ) N) =
        PaperLib.CircleMethod.vinogradovSingularSeries N) ∧
    (∀ N : ℕ, Odd N → (1 / 2 : ℝ) < (PaperLib.CircleMethod.vinogradovSingularSeries N).re) :=
  ⟨fun _ s N hk hsum ↦
      ⟨waringSingularSeries_hasProd hk s N hsum, waringSingularSeries_tprod hk s N hsum⟩,
    fun N ↦
      ⟨vinogradovSingularSeries_hasProd N, vinogradovSingularSeries_tprod N⟩,
    fun _ hN ↦ PaperLib.CircleMethod.half_lt_vinogradovSingularSeries_of_odd hN⟩

/-! ### Section 4: Congruence Solution Counts and Exact Finite Orthogonality -/

/-- Number of solutions `x : Fin s → ZMod q` to `∑ i, (x i) ^ k = N` in `ZMod q`
(defined to be `0` when `q = 0`). -/
noncomputable def waringCongruenceCount (k s q N : ℕ) : ℕ :=
  if q = 0 then 0 else Nat.card {x : Fin s → ZMod q // ∑ i, (x i) ^ k = (N : ZMod q)}

/-- Definitional unfolding of `waringCongruenceCount`. -/
theorem waringCongruenceCount_def (k s q N : ℕ) :
    waringCongruenceCount k s q N =
      if q = 0 then 0 else Nat.card {x : Fin s → ZMod q // ∑ i, (x i) ^ k = (N : ZMod q)} := by
  rfl

/-- At modulus `0`, `waringCongruenceCount` vanishes. -/
@[simp] theorem waringCongruenceCount_zero_mod (k s N : ℕ) :
    waringCongruenceCount k s 0 N = 0 := by simp [waringCongruenceCount_def]

/-- Number of nonsingular solutions `x : Fin s → ZMod q` to `∑ i, (x i) ^ k = N` in `ZMod q`,
meaning solutions having at least one unit coordinate `IsUnit (x i)`. -/
noncomputable def waringNonsingularCount (k s q N : ℕ) : ℕ :=
  if q = 0 then 0 else
    Nat.card {x : Fin s → ZMod q // (∑ i, (x i) ^ k = (N : ZMod q)) ∧ ∃ i, IsUnit (x i)}

/-- Definitional unfolding of `waringNonsingularCount`. -/
theorem waringNonsingularCount_def (k s q N : ℕ) :
    waringNonsingularCount k s q N =
      if q = 0 then 0 else
        Nat.card {x : Fin s → ZMod q // (∑ i, (x i) ^ k = (N : ZMod q)) ∧ ∃ i, IsUnit (x i)} := by
  rfl

/-- Nonsingular solutions form a subset of all congruence solutions. -/
theorem waringNonsingularCount_le_waringCongruenceCount (k s q N : ℕ) :
    waringNonsingularCount k s q N ≤ waringCongruenceCount k s q N := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [waringNonsingularCount_def, waringCongruenceCount_def]
  have : NeZero q := ⟨hq0⟩
  simp only [waringNonsingularCount_def, waringCongruenceCount_def, hq0, ↓reduceIte,
    Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective (fun x ↦ ⟨x.1, x.2.1⟩) fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simpa using h

private theorem stdAddChar_sum {q : ℕ} [NeZero q] {ι : Type*} (s : Finset ι) (g : ι → ZMod q) :
    (ZMod.stdAddChar (∑ i ∈ s, g i) : ℂ) = ∏ i ∈ s, (ZMod.stdAddChar (g i) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

private theorem sum_stdAddChar_mul_eq_ite {q : ℕ} [NeZero q] (y : ZMod q) :
    ∑ a : ZMod q, (ZMod.stdAddChar (a * y) : ℂ) = if y = 0 then (q : ℂ) else 0 := by
  by_cases hy : y = 0
  · subst hy; simp [ZMod.card]
  · simp only [hy, ↓reduceIte]
    have hshift : (ZMod.stdAddChar y : ℂ) * ∑ a : ZMod q, (ZMod.stdAddChar (a * y) : ℂ) =
        ∑ a : ZMod q, (ZMod.stdAddChar (a * y) : ℂ) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans
        (Finset.sum_bij (fun a _ ↦ a + 1) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ add_right_cancel h)
          (fun b _ ↦ ⟨b - 1, Finset.mem_univ _, sub_add_cancel b 1⟩) (fun _ _ ↦ rfl))
      rw [add_mul, one_mul, AddChar.map_add_eq_mul, mul_comm]
    have hne : (ZMod.stdAddChar y : ℂ) ≠ 1 := fun h1 ↦ by
      have hy0 : y.val ≠ 0 := fun h0 ↦ hy (by
        have h := ZMod.natCast_zmod_val y; rw [h0, Nat.cast_zero] at h; exact h.symm)
      have hstd : (ZMod.stdAddChar y : ℂ) = CircleMethod.stdExp ((y.val : ℝ) / q) := by
        simpa using (CircleMethod.stdExp_div_eq_stdAddChar (q := q) (y.val : ℤ)).symm
      rw [hstd, CircleMethod.stdExp_def, Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1; push_cast at hm
      have hreal : (y.val : ℝ) / (q : ℝ) = (m : ℝ) := by
        exact_mod_cast (mul_left_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero] :
          (2 * Real.pi * Complex.I : ℂ) ≠ 0) (by push_cast; linear_combination hm) :
          ((y.val : ℝ) / (q : ℝ) : ℂ) = (m : ℂ))
      have h0lt : (0 : ℤ) < m := by
        exact_mod_cast hreal ▸ div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hy0))
          (Nat.cast_pos.mpr (NeZero.pos q))
      have hlt1 : m < 1 := by
        exact_mod_cast hreal ▸ (div_lt_one (Nat.cast_pos.mpr (NeZero.pos q))).mpr
          (Nat.cast_lt.mpr (ZMod.val_lt y))
      omega
    exact (mul_eq_zero.mp (by rw [sub_mul, one_mul, hshift, sub_self])).resolve_left
      (sub_ne_zero.mpr hne)

private theorem sum_Icc_eq_sum_divisors_coprime {q : ℕ} (hq : 1 ≤ q) (f : ℕ → ℕ → ℂ)
    (hcancel : ∀ g d b : ℕ, 1 ≤ g → 1 ≤ d → f (g * d) (g * b) = f d b) :
    ∑ a ∈ Finset.Icc 1 q, f q a =
      ∑ d ∈ q.divisors, ∑ b ∈ (Finset.Icc 1 d).filter (Nat.Coprime · d), f d b := by
  rw [Finset.sum_sigma' _ _ (fun d b ↦ f d b)]
  refine (Finset.sum_bij (fun p _ ↦ (q / p.1) * p.2) ?_ ?_ ?_ ?_).symm
  · intro p hp
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc] at hp
    have hg1 : 1 ≤ q / p.1 :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hp.1.1) (Nat.pos_of_dvd_of_pos hp.1.1 (by omega))
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hg1 (by omega),
      (Nat.mul_le_mul_left _ hp.2.1.2).trans_eq (Nat.div_mul_cancel hp.1.1)⟩
  · intro ⟨d₁, b₁⟩ hp₁ ⟨d₂, b₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc] at hp₁ hp₂
    have hgcd : ∀ {d b : ℕ}, d ∣ q → b.Coprime d → Nat.gcd ((q / d) * b) q = q / d :=
      fun hd hc ↦ by
        conv_lhs => rhs; rw [← Nat.div_mul_cancel hd]
        rw [Nat.gcd_mul_left, hc.gcd_eq_one, mul_one]
    have hqdiv : q / d₁ = q / d₂ := by
      rw [← hgcd hp₁.1.1 hp₁.2.2, heq, hgcd hp₂.1.1 hp₂.2.2]
    have hgpos : 0 < q / d₁ :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hp₁.1.1) (Nat.pos_of_dvd_of_pos hp₁.1.1 (by omega))
    have hd_eq : d₁ = d₂ := Nat.eq_of_mul_eq_mul_left (hqdiv ▸ hgpos)
      ((hqdiv ▸ Nat.div_mul_cancel hp₁.1.1).trans (Nat.div_mul_cancel hp₂.1.1).symm)
    subst hd_eq; exact congrArg (Sigma.mk d₁) (Nat.eq_of_mul_eq_mul_left hgpos heq)
  · intro a ha; rw [Finset.mem_Icc] at ha
    let g := Nat.gcd a q; have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a (by omega)
    have hg_q : g ∣ q := Nat.gcd_dvd_right a q; have hg_a : g ∣ a := Nat.gcd_dvd_left a q
    refine ⟨⟨q / g, a / g⟩, ?_, by simp [Nat.div_div_self hg_q (by omega),
      Nat.mul_div_cancel' hg_a]⟩
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.div_dvd_of_dvd hg_q, by omega⟩,
      ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hg_a) hg_pos, Nat.div_le_div_right ha.2⟩,
      Nat.coprime_div_gcd_div_gcd hg_pos⟩
  · intro p hp
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc] at hp
    have hd1 : 1 ≤ p.1 := Nat.pos_of_dvd_of_pos hp.1.1 (by omega)
    have hg1 : 1 ≤ q / p.1 := Nat.div_pos (Nat.le_of_dvd (by omega) hp.1.1) hd1
    rw [← hcancel (q / p.1) p.1 p.2 hg1 hd1, Nat.div_mul_cancel hp.1.1]

/-- Exact finite orthogonality identity expressing the normalized congruence count
`M_q(k, s; N) / q^(s - 1)` as the divisor sum `∑_{d ∣ q} A(d; k, s, N)`. -/
theorem waringCongruenceCount_div_eq_sum_divisors {k s q : ℕ} (hq : 1 ≤ q) (hs : 1 ≤ s) (N : ℕ) :
    (waringCongruenceCount k s q N : ℂ) / (q : ℂ) ^ (s - 1) =
      ∑ d ∈ q.divisors, waringSingularTerm k s d N := by
  have hq0 : q ≠ 0 := by omega
  have : NeZero q := ⟨hq0⟩
  have hcount : (waringCongruenceCount k s q N : ℂ) =
      (q : ℂ)⁻¹ * ∑ a : ZMod q, (∑ r : ZMod q, (ZMod.stdAddChar (a * r ^ k) : ℂ)) ^ s *
        (ZMod.stdAddChar (-(a * (N : ZMod q))) : ℂ) := by
    simp only [waringCongruenceCount_def, hq0, ↓reduceIte, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    have hstep :
        ((Finset.univ.filter fun x : Fin s → ZMod q ↦ ∑ i, (x i) ^ k = (N : ZMod q)).card : ℂ) =
          ∑ x : Fin s → ZMod q, (q : ℂ)⁻¹ * ∑ a : ZMod q,
            (ZMod.stdAddChar (a * ((∑ i, (x i) ^ k) - (N : ZMod q))) : ℂ) := by
      simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [sum_stdAddChar_mul_eq_ite]; split_ifs with h1 h2 <;> simp_all [sub_eq_zero]
    rw [hstep, ← Finset.mul_sum, Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun a _ ↦ ?_)
    have hfactor :
        ∑ x : Fin s → ZMod q, (ZMod.stdAddChar (a * ((∑ i, (x i) ^ k) - (N : ZMod q))) : ℂ) =
          (∑ x : Fin s → ZMod q, ∏ i : Fin s, (ZMod.stdAddChar (a * (x i) ^ k) : ℂ)) *
            (ZMod.stdAddChar (-(a * (N : ZMod q))) : ℂ) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, Finset.mul_sum, stdAddChar_sum]
    rw [hfactor, ← Fintype.prod_sum (fun (_ : Fin s) (r : ZMod q) ↦
        (ZMod.stdAddChar (a * r ^ k) : ℂ)), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpow : (q : ℂ)⁻¹ * ((q : ℂ) ^ (s - 1))⁻¹ = ((q : ℂ)⁻¹) ^ s := by
    rw [← inv_pow, ← pow_succ', Nat.sub_add_cancel hs]
  rw [hcount, div_eq_mul_inv, mul_assoc, mul_comm (∑ _ : ZMod q, _), ← mul_assoc, hpow,
    ← sum_Icc_eq_sum_zmod, Finset.mul_sum]
  have hIcc : ∑ a ∈ Finset.Icc 1 q, ((q : ℂ)⁻¹) ^ s *
        ((∑ r : ZMod q, (ZMod.stdAddChar ((a : ZMod q) * r ^ k) : ℂ)) ^ s *
          (ZMod.stdAddChar (-((a : ZMod q) * (N : ZMod q))) : ℂ)) =
      ∑ a ∈ Finset.Icc 1 q, ((q : ℂ)⁻¹ * CircleMethod.completeModSum k q (a : ℤ)) ^ s *
        CircleMethod.stdExp (-((a : ℝ) * (N : ℝ) / (q : ℝ))) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← mul_assoc, ← mul_pow, completeModSum_eq_sum_zmod,
      show -((a : ℝ) * (N : ℝ) / (q : ℝ)) = (((-((a : ℤ) * (N : ℤ)) : ℤ) : ℝ) / (q : ℝ)) by
        push_cast; ring,
      CircleMethod.stdExp_div_eq_stdAddChar]; push_cast; rfl
  rw [hIcc, sum_Icc_eq_sum_divisors_coprime hq
    (fun d b ↦ ((d : ℂ)⁻¹ * CircleMethod.completeModSum k d (b : ℤ)) ^ s *
      CircleMethod.stdExp (-((b : ℝ) * (N : ℝ) / (d : ℝ))))]
  · exact Finset.sum_congr rfl fun d _ ↦ (waringSingularTerm_def k s d N).symm
  · intro g d b hg hd
    have hgC : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (((g * d : ℕ) : ℂ)⁻¹ * CircleMethod.completeModSum k (g * d) ((g * b : ℕ) : ℤ)) =
        (d : ℂ)⁻¹ * CircleMethod.completeModSum k d (b : ℤ) by
      rw [Nat.cast_mul, Nat.cast_mul, completeModSum_mul_cancel hg hd (b : ℤ), mul_inv]
      field_simp [hgC],
      show (((g * b : ℕ) : ℝ) * (N : ℝ) / ((g * d : ℕ) : ℝ)) =
        ((b : ℝ) * (N : ℝ) / (d : ℝ)) by push_cast; field_simp [hgR]]

/-- Prime-power specialization of the finite orthogonality identity. -/
theorem waringCongruenceCount_prime_pow_div_eq_sum {k s p : ℕ} (hp : p.Prime) (hs : 1 ≤ s)
    (ν N : ℕ) :
    (waringCongruenceCount k s (p ^ ν) N : ℂ) / ((p ^ ν : ℕ) : ℂ) ^ (s - 1) =
      ∑ m ∈ Finset.range (ν + 1), waringSingularTerm k s (p ^ m) N := by
  rw [waringCongruenceCount_div_eq_sum_divisors (Nat.one_le_pow ν p hp.pos) hs N,
    Nat.divisors_prime_pow hp, Finset.sum_map]; rfl

/-- Exact limit identification: the local `p`-adic Euler factor `χ_p(k, s, N)` is the limit of
the normalized congruence counts `M_{p^ν}(k, s; N) / (p^ν)^(s - 1)` as `ν → ∞`. -/
theorem tendsto_waringCongruenceDensity_waringLocalFactor {k s p : ℕ} (hp : p.Prime) (hs : 1 ≤ s)
    (N : ℕ) (hsum : Summable (fun m : ℕ ↦ waringSingularTerm k s (p ^ m) N)) :
    Filter.Tendsto
      (fun ν : ℕ ↦ (waringCongruenceCount k s (p ^ ν) N : ℂ) / ((p ^ ν : ℕ) : ℂ) ^ (s - 1))
      Filter.atTop (nhds (waringLocalFactor k s p N)) :=
  (hsum.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)).congr fun ν ↦
    (waringCongruenceCount_prime_pow_div_eq_sum hp hs ν N).symm

/-! ### Section 5: Hensel Lifting Stabilization and Local Solution Density -/

private lemma sum_univ_split_ne {α β : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid β]
    (i₀ : α) (f : α → β) :
    ∑ i : α, f i = f i₀ + ∑ j : {j : α // j ≠ i₀}, f j.1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  exact congrArg (f i₀ + ·) (Finset.sum_subtype (Finset.univ.erase i₀) (fun _ ↦ by simp) f)

private lemma castHom_eq_natCast_val {m n : ℕ} [NeZero n] (h : m ∣ n) (x : ZMod n) :
    ZMod.castHom h (ZMod m) x = (x.val : ZMod m) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]; exact map_natCast _ x.val

private lemma prime_not_dvd_val_of_isUnit {p ν : ℕ} (hp : p.Prime) (hν : 1 ≤ ν)
    {x : ZMod (p ^ ν)} (hx : IsUnit x) : ¬ p ∣ x.val := fun hdvd ↦ by
  have : NeZero (p ^ ν) := ⟨(pow_pos hp.pos ν).ne'⟩
  rw [← ZMod.natCast_zmod_val x] at hx
  exact hp.not_dvd_one (((ZMod.isUnit_iff_coprime _ _).mp hx).gcd_eq_one ▸
    Nat.dvd_gcd hdvd (dvd_pow_self p (by omega)))

private lemma pow_add_mul_pow_sub_dvd {p k m τ : ℕ} (hk : 1 ≤ k) (hm : 2 * τ + 1 ≤ m)
    (z t : ℤ) :
    ((p : ℤ) ^ (m + 1)) ∣
      ((z + t * (p : ℤ) ^ (m - τ)) ^ k -
        (z ^ k + (k : ℤ) * z ^ (k - 1) * t * (p : ℤ) ^ (m - τ))) := by
  rcases eq_or_lt_of_le hk with rfl | _
  · simp
  let F : ℕ → ℤ := fun j ↦ (t * (p : ℤ) ^ (m - τ)) ^ j * z ^ (k - j) * (k.choose j : ℤ)
  have hpeel : ∑ j ∈ Finset.range (k + 1), F j =
      (∑ j ∈ Finset.range (k - 1), F (j + 2)) + F 1 + F 0 := by
    rw [Finset.sum_range_succ']; congr 1
    rw [← Nat.sub_add_cancel hk, Finset.sum_range_succ']; rfl
  have hsub : (z + t * (p : ℤ) ^ (m - τ)) ^ k -
      (z ^ k + (k : ℤ) * z ^ (k - 1) * t * (p : ℤ) ^ (m - τ)) =
      ∑ j ∈ Finset.range (k - 1), F (j + 2) := by
    rw [add_comm z, add_pow]; change ∑ j ∈ Finset.range (k + 1), F j - _ = _
    rw [hpeel]; simp only [F, Nat.choose_zero_right, Nat.choose_one_right, pow_zero, pow_one,
      Nat.sub_zero, Nat.cast_one, one_mul, mul_one]; ring
  rw [hsub]; refine Finset.dvd_sum fun j _ ↦ ?_; simp only [F, mul_pow, ← pow_mul]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ)
    ((by omega : m + 1 ≤ (m - τ) * 2).trans (Nat.mul_le_mul_left (m - τ) (by omega)))) _) _) _

private lemma hensel_pow_step {p k m : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hm : 2 * padicValNat p k + 1 ≤ m) {M z : ℤ}
    (hdiv : ((p : ℤ) ^ m) ∣ (z ^ k - M)) (hz : ¬ (p : ℤ) ∣ z) :
    ∃ z' : ℤ, ((p : ℤ) ^ (m + 1)) ∣ (z' ^ k - M) ∧ ¬ (p : ℤ) ∣ z' := by
  have : Fact p.Prime := ⟨hp⟩
  let τ := padicValNat p k
  have hfac : k.factorization p = τ := by simp [τ, Nat.factorization_def k hp, Nat.padicValNat_def]
  obtain ⟨k', hk'⟩ : p ^ τ ∣ k := hfac ▸ Nat.ordProj_dvd k p
  have hpk' : ¬ p ∣ k' := fun ⟨r, hr⟩ ↦ by
    have hsucc : p ^ (τ + 1) ∣ k := ⟨r, by rw [hk', hr, pow_succ]; ring⟩
    have := (hp.pow_dvd_iff_le_factorization (by omega : k ≠ 0)).mp hsucc
    omega
  obtain ⟨c, hc⟩ := hdiv
  let u : ZMod p := (((k' : ℤ) * z ^ (k - 1) : ℤ) : ZMod p)
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h0 with h1 | h2
    · exact hpk' (Int.natCast_dvd_natCast.mp h1)
    · exact hz ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h2)
  let t0 : ZMod p := -((c : ZMod p) * u⁻¹); let t : ℤ := (t0.val : ℤ)
  obtain ⟨q0, hq0⟩ : (p : ℤ) ∣ (c + (k' : ℤ) * z ^ (k - 1) * t) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h1 : ((c + (k' : ℤ) * z ^ (k - 1) * t : ℤ) : ZMod p) = (c : ZMod p) + u * t0 := by
      simp only [u, t, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [h1, show u * t0 = -(c : ZMod p) by
      simp only [t0]; rw [mul_neg, mul_left_comm, mul_inv_cancel₀ hu_ne, mul_one], add_neg_cancel]
  refine ⟨z + t * (p : ℤ) ^ (m - τ), ?_, fun hdz' ↦ hz (by
    simpa using dvd_sub hdz' (dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (n :=
      m - τ) (by omega)) t))⟩
  have hlin_pow : (k : ℤ) * z ^ (k - 1) * t * (p : ℤ) ^ (m - τ) =
      (k' : ℤ) * z ^ (k - 1) * t * (p : ℤ) ^ m := by
    have hk_cast : (k : ℤ) = (p : ℤ) ^ τ * (k' : ℤ) := by exact_mod_cast hk'
    have hpa : (p : ℤ) ^ τ * (p : ℤ) ^ (m - τ) = (p : ℤ) ^ m := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hk_cast]; linear_combination (k' : ℤ) * z ^ (k - 1) * t * hpa
  have hsplit : (z + t * (p : ℤ) ^ (m - τ)) ^ k - M =
      ((z + t * (p : ℤ) ^ (m - τ)) ^ k -
        (z ^ k + (k : ℤ) * z ^ (k - 1) * t * (p : ℤ) ^ (m - τ))) +
        (c + (k' : ℤ) * z ^ (k - 1) * t) * (p : ℤ) ^ m := by rw [hlin_pow]; linarith [hc]
  rw [hsplit]
  exact dvd_add (pow_add_mul_pow_sub_dvd (p := p) (τ :=
    τ) hk hm z t) ⟨q0, by rw [hq0, pow_succ]; ring⟩

private lemma hensel_pow_lift {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) {ν : ℕ}
    (hν : 2 * padicValNat p k + 1 ≤ ν) {M z₀ : ℤ}
    (hdiv : ((p : ℤ) ^ (2 * padicValNat p k + 1)) ∣ (z₀ ^ k - M)) (hz : ¬ (p : ℤ) ∣ z₀) :
    ∃ z : ℤ, ((p : ℤ) ^ ν) ∣ (z ^ k - M) := by
  let γ := 2 * padicValNat p k + 1
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hν
  suffices h : ∀ d : ℕ, ∃ z : ℤ, ((p : ℤ) ^ (γ + d)) ∣ (z ^ k - M) ∧ ¬ (p : ℤ) ∣ z from
    let ⟨z, hz1, _⟩ := h d; ⟨z, hz1⟩
  intro d; induction d with
  | zero => exact ⟨z₀, hdiv, hz⟩
  | succ d ih =>
    obtain ⟨z, hz1, hz2⟩ := ih; rw [← Nat.add_assoc]; exact hensel_pow_step hp hk (by omega) hz1 hz2

private def zmodPowFiberEquiv {p γ ν : ℕ} (hp : p.Prime) (hγν : γ ≤ ν) (a : ZMod (p ^ γ)) :
    Fin (p ^ (ν - γ)) ≃
      {u : ZMod (p ^ ν) // ZMod.castHom (pow_dvd_pow p hγν) (ZMod (p ^ γ)) u = a} := by
  have : NeZero (p ^ γ) := ⟨(pow_pos hp.pos γ).ne'⟩
  have : NeZero (p ^ ν) := ⟨(pow_pos hp.pos ν).ne'⟩
  have hmul : p ^ γ * p ^ (ν - γ) = p ^ ν := by rw [← pow_add, Nat.add_sub_of_le hγν]
  exact
    { toFun := fun t ↦ ⟨((a.val + t.val * p ^ γ : ℕ) : ZMod (p ^ ν)), by
        rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero,
          ZMod.natCast_zmod_val]⟩
      invFun := fun u ↦ ⟨u.1.val / p ^ γ, Nat.div_lt_of_lt_mul (hmul.symm ▸ ZMod.val_lt u.1)⟩
      left_inv := fun t ↦ Fin.ext <| by
        have hlt : a.val + t.val * p ^ γ < p ^ ν :=
          (Nat.add_lt_add_right (ZMod.val_lt a) _).trans_le <| by
            rw [show p ^ γ + t.val * p ^ γ = (t.val + 1) * p ^ γ by ring]
            exact (Nat.mul_le_mul_right _ t.isLt).trans_eq (by rw [mul_comm, hmul])
        simp only [ZMod.val_natCast_of_lt hlt]
        rw [Nat.add_mul_div_right _ _ (pow_pos hp.pos γ),
          Nat.div_eq_of_lt (ZMod.val_lt a), zero_add]
      right_inv := fun u ↦ Subtype.ext <| by
        have hmod : u.1.val % p ^ γ = a.val := by
          have hv := congrArg ZMod.val (castHom_eq_natCast_val (pow_dvd_pow p hγν) u.1 ▸ u.2)
          rwa [ZMod.val_natCast] at hv
        simp only [show a.val + (u.1.val / p ^ γ) * p ^ γ = u.1.val by
          rw [← hmod, mul_comm, Nat.mod_add_div], ZMod.natCast_zmod_val] }

/-- General Hensel lifting lower bound: if there exists a nonsingular solution modulo
`p ^ (2 * padicValNat p k + 1)`, then for every `ν ≥ 2 * padicValNat p k + 1` the normalized
congruence count is bounded below by `(p ^ ((2 * padicValNat p k + 1) * (s - 1)))⁻¹`. -/
theorem waringCongruenceDensity_ge_of_nonsingular_solution {k s p : ℕ} (hk : 1 ≤ k)
    (hp : p.Prime) (N : ℕ)
    (hsol : ∃ x : Fin s → ZMod (p ^ (2 * padicValNat p k + 1)),
      (∑ i, (x i) ^ k = (N : ZMod (p ^ (2 * padicValNat p k + 1)))) ∧ ∃ i, IsUnit (x i)) :
    ∀ ν : ℕ, 2 * padicValNat p k + 1 ≤ ν →
      ((p : ℝ) ^ ((2 * padicValNat p k + 1) * (s - 1)))⁻¹ ≤
        (waringCongruenceCount k s (p ^ ν) N : ℝ) / ((p ^ ν : ℕ) : ℝ) ^ (s - 1) := by
  let γ := 2 * padicValNat p k + 1
  obtain ⟨x₀, hx₀_eq, i₀, hi₀_unit⟩ := hsol
  have : NeZero (p ^ γ) := ⟨(pow_pos hp.pos γ).ne'⟩
  have hunit_not_dvd : ¬ (p : ℤ) ∣ ((x₀ i₀).val : ℤ) := fun h ↦
    prime_not_dvd_val_of_isUnit hp (by omega) hi₀_unit (Int.natCast_dvd_natCast.mp h)
  intro ν hν; have hpν0 : p ^ ν ≠ 0 := (pow_pos hp.pos ν).ne'; have : NeZero (p ^ ν) := ⟨hpν0⟩
  let FiberType := ∀ j : {j : Fin s // j ≠ i₀},
    {u : ZMod (p ^ ν) // ZMod.castHom (pow_dvd_pow p hν) (ZMod (p ^ γ)) u = x₀ j.1}
  have hlift_exists : ∀ y' : FiberType, ∃ z : ℤ, ((p : ℤ) ^ ν) ∣
      (z ^ k - ((N : ℤ) - ∑ j : {j : Fin s // j ≠ i₀}, ((y' j).1.val : ℤ) ^ k)) := fun y' ↦ by
    apply hensel_pow_lift hp hk hν _ hunit_not_dvd
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    have hsum_cast : (∑ j : {j : Fin s // j ≠ i₀}, ((y' j).1.val : ZMod (p ^ γ)) ^ k) =
        ∑ j : {j : Fin s // j ≠ i₀}, (x₀ j.1) ^ k := Finset.sum_congr rfl fun j _ ↦ by
      rw [← castHom_eq_natCast_val (pow_dvd_pow p hν), (y' j).2]
    rw [hsum_cast, ZMod.natCast_zmod_val, ← hx₀_eq, sum_univ_split_ne i₀ (fun i ↦ (x₀ i) ^ k)]; ring
  choose liftZ hliftZ using hlift_exists
  let mkSol : FiberType → {x : Fin s → ZMod (p ^ ν) // ∑ i, (x i) ^ k = (N : ZMod (p ^ ν))} :=
    fun y' ↦ ⟨fun i ↦ if h : i = i₀ then (liftZ y' : ZMod (p ^ ν)) else (y' ⟨i, h⟩).1, by
      have hdiv : (((liftZ y') ^ k -
          ((N : ℤ) - ∑ j : {j : Fin s // j ≠ i₀}, ((y' j).1.val : ℤ) ^ k) : ℤ) :
            ZMod (p ^ ν)) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]; exact hliftZ y'
      push_cast at hdiv; simp only [ZMod.natCast_zmod_val] at hdiv
      rw [sum_univ_split_ne i₀]; simp only [↓reduceDIte]
      rw [show (∑ j : {j : Fin s // j ≠ i₀},
          (if h : j.1 = i₀ then (liftZ y' : ZMod (p ^ ν)) else (y' ⟨j.1, h⟩).1) ^ k) =
          ∑ j : {j : Fin s // j ≠ i₀}, ((y' j).1) ^ k from
        Finset.sum_congr rfl fun j _ ↦ by simp [j.2]]
      exact eq_of_sub_eq_zero (by linear_combination hdiv)⟩
  have hcard_le : p ^ ((ν - γ) * (s - 1)) ≤ waringCongruenceCount k s (p ^ ν) N := by
    have heq1 : FiberType ≃ ({j : Fin s // j ≠ i₀} → Fin (p ^ (ν - γ))) :=
      Equiv.piCongrRight fun j ↦ (zmodPowFiberEquiv hp hν (x₀ j.1)).symm
    have hcard_fiber : Fintype.card FiberType = p ^ ((ν - γ) * (s - 1)) := by
      rw [Fintype.card_congr heq1, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique, ← pow_mul]
    rw [← hcard_fiber]; simp only [waringCongruenceCount_def, hpν0, ↓reduceIte,
      Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective mkSol fun y₁ y₂ heq ↦ funext fun j ↦
      Subtype.ext (by simpa [mkSol, j.2] using congrArg (fun u ↦ u.1 j.1) heq)
  have hpR_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((p ^ ν : ℕ) : ℝ) ^ (s - 1))]
  calc ((p : ℝ) ^ (γ * (s - 1)))⁻¹ * ((p ^ ν : ℕ) : ℝ) ^ (s - 1)
      = (p : ℝ) ^ ((ν - γ) * (s - 1)) := by
        push_cast; rw [← pow_mul, show ν * (s - 1) = γ * (s - 1) + (ν - γ) * (s - 1) by
          rw [← add_mul, Nat.add_sub_of_le hν], pow_add,
            inv_mul_cancel_left₀ (pow_pos hpR_pos _).ne']
    _ ≤ (waringCongruenceCount k s (p ^ ν) N : ℝ) := by exact_mod_cast hcard_le

/-- Positivity of the local `p`-adic Euler factor `χ_p(k, s, N)` from a nonsingular solution
modulo `p ^ (2 * padicValNat p k + 1)`. -/
theorem waringLocalFactor_re_pos_of_nonsingular_solution {k s p : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s)
    (hp : p.Prime) (N : ℕ)
    (hsum : Summable (fun m : ℕ ↦ waringSingularTerm k s (p ^ m) N))
    (hsol : ∃ x : Fin s → ZMod (p ^ (2 * padicValNat p k + 1)),
      (∑ i, (x i) ^ k = (N : ZMod (p ^ (2 * padicValNat p k + 1)))) ∧ ∃ i, IsUnit (x i)) :
    ((p : ℝ) ^ ((2 * padicValNat p k + 1) * (s - 1)))⁻¹ ≤ (waringLocalFactor k s p N).re ∧
      0 < (waringLocalFactor k s p N).re := by
  have htend_re : Filter.Tendsto
      (fun ν : ℕ ↦ (waringCongruenceCount k s (p ^ ν) N : ℝ) / ((p ^ ν : ℕ) : ℝ) ^ (s - 1))
      Filter.atTop (nhds (waringLocalFactor k s p N).re) :=
    ((Complex.continuous_re.tendsto _).comp
      (tendsto_waringCongruenceDensity_waringLocalFactor hp hs N hsum)).congr fun ν ↦ by
        simp only [Function.comp_apply,
          show (waringCongruenceCount k s (p ^ ν) N : ℂ) / ((p ^ ν : ℕ) : ℂ) ^ (s - 1) =
            (((waringCongruenceCount k s (p ^ ν) N : ℝ) / ((p ^ ν : ℕ) : ℝ) ^ (s - 1) : ℝ) : ℂ) by
              push_cast; rfl, Complex.ofReal_re]
  have hlb : ((p : ℝ) ^ ((2 * padicValNat p k + 1) * (s - 1)))⁻¹ ≤ (waringLocalFactor k s p N).re :=
    ge_of_tendsto htend_re (Filter.eventually_atTop.mpr ⟨2 * padicValNat p k + 1,
      waringCongruenceDensity_ge_of_nonsingular_solution hk hp N hsol⟩)
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  exact ⟨hlb, lt_of_lt_of_le (by positivity) hlb⟩

/-- Exact unramified Hensel lifting count: when `p ∤ k`, every nonsingular solution modulo
`p ^ ν` (`ν ≥ 1`) lifts to exactly `p ^ (s - 1)` nonsingular solutions modulo `p ^ (ν + 1)`. -/
theorem waringNonsingularCount_prime_pow_succ {k s p : ℕ} (hk : 1 ≤ k) (hp : p.Prime)
    (hpk : ¬ p ∣ k) {ν : ℕ} (hν : 1 ≤ ν) (N : ℕ) :
    waringNonsingularCount k s (p ^ (ν + 1)) N =
      p ^ (s - 1) * waringNonsingularCount k s (p ^ ν) N := by
  have : Fact p.Prime := ⟨hp⟩
  have hpν0 : p ^ ν ≠ 0 := (pow_pos hp.pos ν).ne'
  have hpν10 : p ^ (ν + 1) ≠ 0 := (pow_pos hp.pos (ν + 1)).ne'
  have : NeZero (p ^ ν) := ⟨hpν0⟩; have : NeZero (p ^ (ν + 1)) := ⟨hpν10⟩
  simp only [waringNonsingularCount_def, hpν0, hpν10, ↓reduceIte, Nat.card_eq_fintype_card]
  let Solν := {x : Fin s →
    ZMod (p ^ ν) // (∑ i, (x i) ^ k = (N : ZMod (p ^ ν))) ∧ ∃ i, IsUnit (x i)}
  let Solν1 := {y : Fin s → ZMod (p ^ (ν + 1)) //
    (∑ i, (y i) ^ k = (N : ZMod (p ^ (ν + 1)))) ∧ ∃ i, IsUnit (y i)}
  let proj : ZMod (p ^ (ν + 1)) →+* ZMod (p ^ ν) :=
    ZMod.castHom (pow_dvd_pow p (Nat.le_succ ν)) (ZMod (p ^ ν))
  let red : Solν1 → Solν := fun y ↦ ⟨fun i ↦ proj (y.1 i),
    ⟨by simpa [map_sum, map_pow, map_natCast] using congrArg proj y.2.1,
     let ⟨i, hi⟩ := y.2.2; ⟨i, hi.map proj⟩⟩⟩
  have hfiber_card : ∀ x : Solν, Fintype.card {y : Solν1 // red y = x} = p ^ (s - 1) := by
    intro x; obtain ⟨i₀, hi₀⟩ := x.2.2
    obtain ⟨c, hc⟩ : ((p : ℤ) ^ ν) ∣ ((N : ℤ) - ∑ i : Fin s, ((x.1 i).val : ℤ) ^ k) := by
      rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; simp only [ZMod.natCast_zmod_val, x.2.1, sub_self]
    have hnot_dvd_x : ¬ p ∣ (x.1 i₀).val := prime_not_dvd_val_of_isUnit hp hν hi₀
    let coeff : Fin s → ZMod p := fun i ↦ (k : ZMod p) * ((x.1 i).val : ZMod p) ^ (k - 1)
    let u₀ : ZMod p := coeff i₀
    have hcoeff_ne : u₀ ≠ 0 :=
      mul_ne_zero (fun h0 ↦ hpk ((ZMod.natCast_eq_zero_iff k p).mp h0))
        (pow_ne_zero _ (fun h0 ↦ hnot_dvd_x ((ZMod.natCast_eq_zero_iff _ p).mp h0)))
    have hlift_iff : ∀ t : Fin s → ZMod p,
        (∑ i : Fin s, (((x.1 i).val + (t i).val * p ^ ν : ℕ) : ZMod (p ^ (ν + 1))) ^ k =
          (N : ZMod (p ^ (ν + 1)))) ↔ ∑ i : Fin s, coeff i * t i = (c : ZMod p) := fun t ↦ by
      let S : ℤ := ∑ i : Fin s, (((x.1 i).val : ℤ) + ((t i).val : ℤ) * (p : ℤ) ^ ν) ^ k
      let L : ℤ := ∑ i : Fin s, (((x.1 i).val : ℤ) ^ k +
        (k : ℤ) * ((x.1 i).val : ℤ) ^ (k - 1) * ((t i).val : ℤ) * (p : ℤ) ^ ν)
      have hcast : (∑ i : Fin s, (((x.1 i).val + (t i).val * p ^ ν : ℕ) :
          ZMod (p ^ (ν + 1))) ^ k = (N : ZMod (p ^ (ν + 1)))) ↔
            ((p : ℤ) ^ (ν + 1)) ∣ (S - (N : ℤ)) := by
        rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast [S]; rw [sub_eq_zero]
      have hrem : ((p : ℤ) ^ (ν + 1)) ∣ (S - L) := by
        rw [show S - L = ∑ i : Fin s, ((((x.1 i).val : ℤ) + ((t i).val : ℤ) * (p : ℤ) ^ ν) ^ k -
            (((x.1 i).val : ℤ) ^ k +
              (k : ℤ) * ((x.1 i).val : ℤ) ^ (k - 1) * ((t i).val : ℤ) * (p : ℤ) ^ ν)) by
          rw [← Finset.sum_sub_distrib]]
        exact Finset.dvd_sum fun i _ ↦ by
          simpa [Nat.sub_zero] using pow_add_mul_pow_sub_dvd (p := p) (τ := 0) hk
            (by omega : 2 * 0 + 1 ≤ ν) ((x.1 i).val : ℤ) ((t i).val : ℤ)
      have hdec : S - (N : ℤ) = (S - L) +
          ((∑ i : Fin s, (k : ℤ) * ((x.1 i).val : ℤ) ^ (k - 1) * ((t i).val : ℤ)) - c) *
            (p : ℤ) ^ ν := by dsimp only [L]; rw [Finset.sum_add_distrib,
              ← Finset.sum_mul]; linarith [hc]
      rw [hcast, hdec, dvd_add_right hrem, pow_succ',
        mul_dvd_mul_iff_right (pow_ne_zero ν (Int.natCast_ne_zero.mpr hp.ne_zero)),
        ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; simp only [ZMod.natCast_zmod_val, sub_eq_zero]; rfl
    have hunit_lift : ∀ t : Fin s → ZMod p,
        IsUnit (((x.1 i₀).val + (t i₀).val * p ^ ν : ℕ) : ZMod (p ^ (ν + 1))) := fun t ↦ by
      rw [ZMod.isUnit_iff_coprime]
      have hndvd : ¬ p ∣ ((x.1 i₀).val + (t i₀).val * p ^ ν) := fun hd ↦ hnot_dvd_x
        ((Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _)).mp hd)
      exact (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right (ν + 1)
    let equivParam : ({j : Fin s // j ≠ i₀} → ZMod p) ≃ {y : Solν1 // red y = x} :=
      { toFun := fun t' ↦
          let t0val := u₀⁻¹ * ((c : ZMod p) - ∑ j : {j : Fin s // j ≠ i₀}, coeff j.1 * t' j)
          let t : Fin s → ZMod p := fun i ↦ if h : i = i₀ then t0val else t' ⟨i, h⟩
          have ht_eq : ∑ i : Fin s, coeff i * t i = (c : ZMod p) := by
            rw [sum_univ_split_ne i₀]; simp only [t, ↓reduceDIte]
            rw [show (∑ j : {j : Fin s // j ≠ i₀},
                coeff j.1 * (if h : j.1 = i₀ then t0val else t' ⟨j.1, h⟩)) =
                ∑ j : {j : Fin s // j ≠ i₀}, coeff j.1 * t' j from
              Finset.sum_congr rfl fun j _ ↦ by simp [j.2]]
            change u₀ * (u₀⁻¹ * ((c : ZMod p) - ∑ j, coeff j.1 * t' j)) +
              ∑ j, coeff j.1 * t' j = (c : ZMod p)
            rw [← mul_assoc, mul_inv_cancel₀ hcoeff_ne, one_mul, sub_add_cancel]
          ⟨⟨fun i ↦ ((x.1 i).val + (t i).val * p ^ ν : ℕ),
            ⟨(hlift_iff t).mpr ht_eq, ⟨i₀, hunit_lift t⟩⟩⟩, Subtype.ext <| funext fun i ↦ by
            change proj (((x.1 i).val + (t i).val * p ^ ν : ℕ) : ZMod (p ^ (ν + 1))) = x.1 i
            rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero,
              ZMod.natCast_zmod_val]⟩
        invFun := fun y j ↦ (((y.1.1 j.1).val / p ^ ν : ℕ) : ZMod p)
        left_inv := fun t' ↦ funext fun j ↦ by
          have hlt : (x.1 j.1).val + (t' j).val * p ^ ν < p ^ (ν + 1) :=
            (Nat.add_lt_add_right (ZMod.val_lt (x.1 j.1)) _).trans_le <| by
              rw [show p ^ ν + (t' j).val * p ^ ν = ((t' j).val + 1) * p ^ ν by ring]
              exact (Nat.mul_le_mul_right _ (ZMod.val_lt (t' j))).trans_eq (pow_succ' p ν).symm
          simp only [j.2, ↓reduceDIte]
          rw [ZMod.val_natCast_of_lt hlt, Nat.add_mul_div_right _ _ (pow_pos hp.pos ν),
            Nat.div_eq_of_lt (ZMod.val_lt (x.1 j.1)), zero_add, ZMod.natCast_zmod_val]
        right_inv := fun y ↦ Subtype.ext <| Subtype.ext <| by
          let ty : Fin s → ZMod p := fun i ↦ (((y.1.1 i).val / p ^ ν : ℕ) : ZMod p)
          have hy_repr : ∀ i : Fin s,
              y.1.1 i = (((x.1 i).val + (ty i).val * p ^ ν : ℕ) : ZMod (p ^ (ν + 1))) := fun i ↦ by
            have hty_val : (ty i).val = (y.1.1 i).val / p ^ ν := ZMod.val_natCast_of_lt
              (Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact ZMod.val_lt (y.1.1 i)))
            have hmod : (y.1.1 i).val % p ^ ν = (x.1 i).val := by
              have hi : proj (y.1.1 i) = x.1 i := congrArg (fun u ↦ u.1 i) y.2
              rw [castHom_eq_natCast_val] at hi
              have hv := congrArg ZMod.val hi; rwa [ZMod.val_natCast] at hv
            rw [hty_val, ← hmod, mul_comm, Nat.mod_add_div, ZMod.natCast_zmod_val]
          have hty_eq : ∑ i : Fin s, coeff i * ty i = (c : ZMod p) := by
            rw [← hlift_iff ty]; simpa only [← hy_repr] using y.1.2.1
          have hty_i₀ :
              ty i₀ = u₀⁻¹ * ((c : ZMod p) - ∑ j : {j : Fin s // j ≠ i₀}, coeff j.1 * ty j.1) := by
            rw [sum_univ_split_ne i₀] at hty_eq
            rw [← eq_sub_of_add_eq hty_eq, ← mul_assoc, inv_mul_cancel₀ hcoeff_ne, one_mul]
          funext i; by_cases hi : i = i₀
          · subst hi; simp only [↓reduceDIte]
            rw [hy_repr i, congrArg (fun m ↦ (((x.1 i).val + m * p ^ ν : ℕ) : ZMod (p ^ (ν + 1))))
              (congrArg ZMod.val hty_i₀.symm)]
          · simp only [hi, ↓reduceDIte]; exact (hy_repr i).symm }
    rw [← Fintype.card_congr equivParam, Fintype.card_fun, ZMod.card,
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  change (Finset.univ : Finset Solν1).card = p ^ (s - 1) * (Finset.univ : Finset Solν).card
  rw [Finset.card_eq_sum_card_fiberwise (f := red) (fun _ _ ↦ Finset.mem_univ _),
    show ∑ x : Solν, (Finset.univ.filter fun y : Solν1 ↦ red y = x).card =
      ∑ _x : Solν, p ^ (s - 1) from
      Finset.sum_congr rfl fun x _ ↦ by rw [← Fintype.card_subtype]; exact hfiber_card x,
    Finset.sum_const, smul_eq_mul, mul_comm]

/-- Stabilization of the unramified nonsingular solution density: when `p ∤ k`, the ratio
`waringNonsingularCount k s (p ^ ν) N / (p ^ ν) ^ (s - 1)` is constant for all `ν ≥ 1`. -/
theorem waringNonsingularDensity_const {k s p : ℕ} (hk : 1 ≤ k) (hp : p.Prime)
    (hpk : ¬ p ∣ k) {ν : ℕ} (hν : 1 ≤ ν) (N : ℕ) :
    (waringNonsingularCount k s (p ^ ν) N : ℝ) / ((p ^ ν : ℕ) : ℝ) ^ (s - 1) =
      (waringNonsingularCount k s p N : ℝ) / (p : ℝ) ^ (s - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hν
  clear hν
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show 1 + (d + 1) = (1 + d) + 1 by omega,
      waringNonsingularCount_prime_pow_succ hk hp hpk (s := s) (ν := 1 + d) (by omega) N]
    push_cast
    rw [show ((p : ℝ) ^ (1 + d + 1)) ^ (s - 1) = (p : ℝ) ^ (s - 1) * ((p : ℝ) ^ (1 + d)) ^ (s - 1)
        by rw [pow_succ', mul_pow],
      mul_div_mul_left _ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))]
    simpa [Nat.cast_pow] using ih

/-- Main theorem identifying the local Euler factor `χ_p(k, s, N)` with the Hensel local solution
density:
1. Under summability of the prime-power terms, the normalized congruence counts
   `M_{p^ν}(k, s; N) / (p^ν)^(s - 1)` converge to `waringLocalFactor k s p N`.
2. If there exists a nonsingular solution modulo `p ^ (2 * padicValNat p k + 1)`, then the
   normalized congruence count is uniformly bounded below by
   `(p ^ ((2 * padicValNat p k + 1) * (s - 1)))⁻¹` for all `ν ≥ 2 * padicValNat p k + 1`,
   and the local factor satisfies `0 < (waringLocalFactor k s p N).re`.
3. When `p ∤ k`, the nonsingular solution density is constant for all `ν ≥ 1`. -/
theorem singularFactor_eq_henselLocalSolutionDensity {k s p : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s)
    (hp : p.Prime) (N : ℕ)
    (hsum : Summable (fun m : ℕ ↦ waringSingularTerm k s (p ^ m) N)) :
    Filter.Tendsto
        (fun ν : ℕ ↦ (waringCongruenceCount k s (p ^ ν) N : ℂ) / ((p ^ ν : ℕ) : ℂ) ^ (s - 1))
        Filter.atTop (nhds (waringLocalFactor k s p N)) ∧
      ((∃ x : Fin s → ZMod (p ^ (2 * padicValNat p k + 1)),
          (∑ i, (x i) ^ k = (N : ZMod (p ^ (2 * padicValNat p k + 1)))) ∧ ∃ i, IsUnit (x i)) →
        (∀ ν : ℕ, 2 * padicValNat p k + 1 ≤ ν →
          ((p : ℝ) ^ ((2 * padicValNat p k + 1) * (s - 1)))⁻¹ ≤
            (waringCongruenceCount k s (p ^ ν) N : ℝ) / ((p ^ ν : ℕ) : ℝ) ^ (s - 1)) ∧
        0 < (waringLocalFactor k s p N).re) ∧
      (¬ p ∣ k → ∀ ν : ℕ, 1 ≤ ν →
        (waringNonsingularCount k s (p ^ ν) N : ℝ) / ((p ^ ν : ℕ) : ℝ) ^ (s - 1) =
          (waringNonsingularCount k s p N : ℝ) / (p : ℝ) ^ (s - 1)) :=
  ⟨tendsto_waringCongruenceDensity_waringLocalFactor hp hs N hsum,
    fun hsol ↦
      ⟨waringCongruenceDensity_ge_of_nonsingular_solution hk hp N hsol,
       (waringLocalFactor_re_pos_of_nonsingular_solution hk hs hp N hsum hsol).2⟩,
    fun hpk _ hν ↦ waringNonsingularDensity_const hk hp hpk hν N⟩

/-! ### Section 6: Concrete Non-Vacuity Witnesses -/

/-- Concrete evaluation: `c_12(2) = 2`. -/
theorem ramanujanTrigSum_twelve_two : ramanujanTrigSum 12 2 = 2 := by
  rw [ramanujanTrigSum, ← ZMod.ramanujanSum_intCast_eq_intRamanujanSum]
  simpa using ZMod.ramanujanSum_twelve_two

/-- Concrete evaluation: `c_12(1) = 0`. -/
theorem ramanujanTrigSum_twelve_one : ramanujanTrigSum 12 1 = 0 := by
  rw [ramanujanTrigSum, ← ZMod.ramanujanSum_intCast_eq_intRamanujanSum]
  simpa using ZMod.ramanujanSum_twelve_one

/-- Concrete congruence solution count: there are `24` solutions to
`x_0^2 + x_1^2 + x_2^2 + x_3^2 ≡ 1 (mod 3)`. -/
theorem waringCongruenceCount_two_four_three_one : waringCongruenceCount 2 4 3 1 = 24 := by
  simp only [waringCongruenceCount_def, OfNat.ofNat_ne_zero, ↓reduceIte,
    Nat.card_eq_fintype_card]; decide

/-- Concrete nonsingular solution count: all `24` solutions to
`x_0^2 + x_1^2 + x_2^2 + x_3^2 ≡ 1 (mod 3)` are nonsingular. -/
theorem waringNonsingularCount_two_four_three_one : waringNonsingularCount 2 4 3 1 = 24 := by
  simp only [waringNonsingularCount_def, OfNat.ofNat_ne_zero, ↓reduceIte,
    Nat.card_eq_fintype_card]; decide

/-- Concrete Hensel lifting witness: there are `648 = 3^3 * 24` nonsingular solutions to
`x_0^2 + x_1^2 + x_2^2 + x_3^2 ≡ 1 (mod 9)`. -/
theorem waringNonsingularCount_two_four_nine_one : waringNonsingularCount 2 4 9 1 = 648 := by
  have h := waringNonsingularCount_prime_pow_succ (k := 2) (s := 4) (p := 3) (ν := 1)
    (by decide) (by decide) (by decide) (by decide) 1
  simpa [waringNonsingularCount_two_four_three_one] using h

/-- Concrete positivity witness for `PaperLib.CircleMethod.vinogradovSingularSeries` at `N = 7`. -/
theorem vinogradovSingularSeries_seven_gt_half :
    (1 / 2 : ℝ) < (PaperLib.CircleMethod.vinogradovSingularSeries 7).re :=
  PaperLib.CircleMethod.half_lt_vinogradovSingularSeries_of_odd ⟨3, rfl⟩

/-- Concrete vanishing witness for `PaperLib.CircleMethod.vinogradovSingularSeries` at `N = 8`. -/
theorem vinogradovSingularSeries_eight_eq_zero :
    PaperLib.CircleMethod.vinogradovSingularSeries 8 = 0 :=
  PaperLib.CircleMethod.vinogradovSingularSeries_eq_zero_of_even ⟨4, rfl⟩

end PaperLib.NumberTheory.CircleMethod
