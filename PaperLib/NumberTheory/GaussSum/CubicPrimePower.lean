/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaussSum.Basic
public import PaperLib.NumberTheory.MulChar.MultiJacobi

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.DiagonalWeil
import PaperLib.NumberTheory.GaussSum.TraceExponentialSum
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Data.ZMod.Count

/-!
# Univariate Cubic Exponential Sums Modulo Primes and Prime Powers

This module defines the univariate cubic exponential sum `PaperLib.GaussSum.cubicExpSum`
($S(u; q) = \sum_{x=0}^{q-1} e_q(u x^3)$) and develops its prime-power reduction theory,
archimedean Weil bounds, and ternary cubic finite-field point-count bounds (under standard Lean
axioms):

1. **Definition and elementary API**: `PaperLib.GaussSum.cubicExpSum`, boundary values at $q = 0$,
   $q = 1$, and $u = 0$, representation over `ZMod q`, congruence invariance modulo $q$, and the
   trivial triangle bound $\|S(u; q)\| \le q$.
2. **Prime-modulus Weil bound ($l = 1$)**: expanding fiber counts $\{x \in \mathbb{F}_p \mid x^3 =
   t\}$ via cubic multiplicative characters (`MulChar.one_add_sum_nontrivialPowEqOneFinset`) and
   bounding the resulting Gauss sums against `FiniteField.traceAddChar` yields
   $\|S(u; p)\| \le 2\sqrt{p}$ whenever $p \nmid u$.
3. **Prime-square evaluation and bound ($l = 2$)**: splitting $x = x_0 + p x_1$ gives the exact
   evaluation $S(u; p^2) = p$ for every prime $p \ne 3$ with $p \nmid u$, and the uniform bound
   $\|S(u; p^2)\| \le 3 p$ across all primes $p$ (including $p = 3$).
4. **General prime-power recurrence ($l \ge 3$) and $p^{2l/3}$ bound**: for every prime $p$ and
   $l \ge 3$ with $p \nmid u$, $S(u; p^l) = p^2 S(u; p^{l - 3})$ (treating $p \ne 3$ via step
   $p^{l-1}$ and $p = 3$ via step $3^{l-2}$), yielding $\|S(u; p^l)\| \le 3 p^{2l/3}$ for all
   $l \in \mathbb{N}$.
5. **Exact Weil norm for ternary cubic point counts**: resonant ternary Jacobi sum norm
   `PaperLib.MulChar.norm_multiJacobiSum_three_of_prod_eq_one` ($\|J(\chi_0, \chi_1, \chi_2)\| =
   \sqrt{|F|}$ when $\chi_i \ne 1$ and $\chi_0 \chi_1 \chi_2 = 1$), yielding the refined bound
   $|\#\{y \in F^3 \mid y_0^3 + y_1^3 + y_2^3 = a\} - |F|^2| \le 6 |F| + 2 \sqrt{|F|}$ for
   $a \ne 0$ and its specialization to `ZMod p`.
6. **Sharpness and concrete evaluations**: exact evaluation of
   $S(1; 3^2) = 3 + 6\cos(2\pi/9) \ne 3$, $S(1; 5^2) = 5$, $S(1; 27) = 9$, and concrete
   `ZMod 5` / `ZMod 7` evaluations.

## Main definitions

- `PaperLib.GaussSum.cubicExpSum`: the univariate cubic exponential sum
  $S(u; q) = \sum_{x=0}^{q-1} e_q(u x^3)$.

## Main results

- `PaperLib.GaussSum.cubicExpSum_def`, `PaperLib.GaussSum.cubicExpSum_zero`,
  `PaperLib.GaussSum.cubicExpSum_one`, `PaperLib.GaussSum.cubicExpSum_zero_left`,
  `PaperLib.GaussSum.cubicExpSum_eq_sum_zmod`, `PaperLib.GaussSum.cubicExpSum_congr`,
  `PaperLib.GaussSum.norm_cubicExpSum_le`: elementary properties and trivial triangle bound.
- `PaperLib.GaussSum.norm_cubicExpSum_prime_le`: Weil bound $\|S(u; p)\| \le 2\sqrt{p}$ for primes
  $p \nmid u$.
- `PaperLib.GaussSum.cubicExpSum_prime_sq_of_ne_three`,
  `PaperLib.GaussSum.norm_cubicExpSum_prime_sq_le`: exact evaluation $S(u; p^2) = p$ for primes
  $p \ne 3$ with $p \nmid u$ and uniform bound $\|S(u; p^2)\| \le 3 p$.
- `PaperLib.GaussSum.cubicExpSum_prime_pow_recurrence`,
  `PaperLib.GaussSum.norm_cubicExpSum_prime_pow_le`: recurrence $S(u; p^l) = p^2 S(u; p^{l-3})$
  ($l \ge 3$) and bound $\|S(u; p^l)\| \le 3 p^{2l/3}$ for all primes $p$, $l \in \mathbb{N}$, and
  $p \nmid u$.
- `PaperLib.MulChar.norm_multiJacobiSum_three_of_prod_eq_one`,
  `PaperLib.GaussSum.norm_card_cubic_three_eq_const_sub_sq_le`,
  `PaperLib.GaussSum.abs_card_zmod_cubic_three_eq_const_sub_sq_le`: resonant ternary Jacobi sum norm
  and refined $6 |F| + 2\sqrt{|F|}$ error bound for $y_0^3 + y_1^3 + y_2^3 = a$ ($a \ne 0$).
- `PaperLib.GaussSum.cubicExpSum_one_three_sq`,
  `PaperLib.GaussSum.cubicExpSum_one_three_sq_ne_three`,
  `PaperLib.GaussSum.cubicExpSum_one_five_sq`, `PaperLib.GaussSum.cubicExpSum_one_twentyseven`,
  `PaperLib.GaussSum.not_norm_cubicExpSum_prime_le_of_dvd`,
  `PaperLib.GaussSum.exists_norm_multiJacobiSum_three_zmod_seven`,
  `PaperLib.GaussSum.abs_card_zmod_seven_cubic_three_eq_one_sub_sq_le`: concrete sharpness and
  explicit evaluations.

## References

- B. C. Berndt, R. J. Evans, and K. S. Williams, *Gauss and Jacobi Sums*, Canadian Mathematical
  Society Series of Monographs and Advanced Texts, John Wiley & Sons, New York, 1998.
- R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and Its
  Applications, vol. 20, Cambridge University Press, Cambridge, 1996,
  `doi:10.1017/cbo9780511525926`.
- H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*, Cambridge
  Studies in Advanced Mathematics, vol. 97, Cambridge University Press, Cambridge, 2006,
  `doi:10.1017/cbo9780511618314`.

## Tags

cubic exponential sum, Weil bound, Jacobi sum, Waring's problem, prime power
-/

public section

open Complex Finset MulChar GaussSum
open scoped Real

namespace PaperLib

/-- Exact Weil archimedean norm of a resonant ternary Jacobi sum over a finite field $F$: if
$\chi_0, \chi_1, \chi_2 \neq 1$ and $\chi_0 \chi_1 \chi_2 = 1$, then
$\|J(\chi_0, \chi_1, \chi_2)\| = \sqrt{|F|}$. -/
theorem MulChar.norm_multiJacobiSum_three_of_prod_eq_one {F : Type*} [Field F] [Fintype F]
    {χ : Fin 3 → MulChar F ℂ} (hχ : ∀ i, χ i ≠ 1) (hprod : ∏ i, χ i = 1) :
    ‖multiJacobiSum χ‖ = Real.sqrt (Fintype.card F) := by
  simpa using norm_multiJacobiSum_of_prod_eq_one_sqrt (n := 1) hχ hprod

namespace GaussSum

/-! ### Definition and elementary API for univariate cubic exponential sums -/

section Definitions

/-- Univariate cubic exponential sum modulo $q \in \mathbb{N}$:
$S(u; q) := \sum_{x = 0}^{q - 1} e_q(u x^3) = \sum_{x = 0}^{q - 1} \exp(2\pi i u x^3 / q)$. -/
@[expose] noncomputable def cubicExpSum (u : ℤ) (q : ℕ) : ℂ :=
  ∑ x ∈ range q, modAddExp (q : ℤ) (u * (x : ℤ) ^ 3)

/-- Defining finite sum formula for `PaperLib.GaussSum.cubicExpSum`. -/
theorem cubicExpSum_def (u : ℤ) (q : ℕ) :
    cubicExpSum u q = ∑ x ∈ range q, modAddExp (q : ℤ) (u * (x : ℤ) ^ 3) := rfl

/-- At modulus $q = 0$, $S(u; 0) = 0$. -/
@[simp, grind =]
theorem cubicExpSum_zero (u : ℤ) : cubicExpSum u 0 = 0 := by
  simp [cubicExpSum]

/-- At modulus $q = 1$, $S(u; 1) = 1$. -/
@[simp, grind =]
theorem cubicExpSum_one (u : ℤ) : cubicExpSum u 1 = 1 := by
  simp [cubicExpSum]

/-- At numerator $u = 0$, $S(0; q) = q$ for every $q \in \mathbb{N}$ (including $q = 0$). -/
@[simp, grind =]
theorem cubicExpSum_zero_left (q : ℕ) : cubicExpSum 0 q = q := by
  simp [cubicExpSum]

/-- Representation of `PaperLib.GaussSum.cubicExpSum` over `ZMod q` via `ZMod.stdAddChar` when
`[NeZero q]`. -/
theorem cubicExpSum_eq_sum_zmod (u : ℤ) (q : ℕ) [NeZero q] :
    cubicExpSum u q = ∑ x : ZMod q, ZMod.stdAddChar ((u : ZMod q) * x ^ 3) := by
  rw [cubicExpSum_def, ← ZMod.sum_val_eq_sum_range (fun n ↦ modAddExp (q : ℤ) (u * (n : ℤ) ^ 3))]
  refine Fintype.sum_congr _ _ fun x ↦ ?_
  rw [modAddExp_natCast_eq_stdAddChar]
  congr 1
  simp

/-- Congruence invariance of `PaperLib.GaussSum.cubicExpSum` in the numerator coefficient modulo
$q$. -/
theorem cubicExpSum_congr {u₁ u₂ : ℤ} {q : ℕ} (hu : u₁ ≡ u₂ [ZMOD q]) :
    cubicExpSum u₁ q = cubicExpSum u₂ q := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  rw [cubicExpSum_def, cubicExpSum_def]
  refine sum_congr rfl fun x _ ↦ ?_
  exact modAddExp_congr (Int.natCast_ne_zero.mpr hq) (hu.mul_right ((x : ℤ) ^ 3))

/-- Trivial triangle bound $\|S(u; q)\| \le q$ for all $u \in \mathbb{Z}$ and $q \in \mathbb{N}$. -/
theorem norm_cubicExpSum_le (u : ℤ) (q : ℕ) : ‖cubicExpSum u q‖ ≤ q :=
  (norm_sum_le _ _).trans <| by simp [norm_modAddExp]

end Definitions

/-! ### Prime-modulus Weil bound and prime-power reduction -/

section PrimeAndPrimePower

private lemma modAddExp_mul_left {c : ℤ} (hc : c ≠ 0) (m x : ℤ) :
    modAddExp (c * m) (c * x) = modAddExp m x := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rw [modAddExp_def, modAddExp_def]
  have hc0 : (c : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hm0 : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
  congr 1
  push_cast
  field_simp

private lemma sum_range_modAddExp_mul (p : ℕ) [NeZero p] (a : ℤ) :
    ∑ x ∈ range p, modAddExp (p : ℤ) (a * (x : ℤ)) = if (p : ℤ) ∣ a then (p : ℂ) else 0 := by
  rw [← ZMod.sum_val_eq_sum_range (fun x ↦ modAddExp (p : ℤ) (a * (x : ℤ)))]
  have hterm : ∀ x : ZMod p, modAddExp (p : ℤ) (a * (x.val : ℤ)) =
      ZMod.stdAddChar (x * (a : ZMod p)) := fun x ↦ by
    rw [modAddExp_natCast_eq_stdAddChar]
    congr 1
    simp [mul_comm]
  simp_rw [hterm]
  rw [AddChar.sum_mulShift (a : ZMod p) (ZMod.isPrimitive_stdAddChar p), ZMod.card]
  by_cases h0 : (a : ZMod p) = 0
  · rw [ite_eq_left h0, ite_eq_left ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0)]
  · rw [ite_eq_right h0, ite_eq_right (mt (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr h0),
      Nat.cast_zero]

private lemma prime_dvd_three_mul_sq_iff {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    {u : ℤ} (hu : ¬ (p : ℤ) ∣ u) (x : ℕ) :
    (p : ℤ) ∣ 3 * u * (x : ℤ) ^ 2 ↔ p ∣ x := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_not_3 : ¬ (p : ℤ) ∣ 3 := by
    intro h
    have hnat : p ∣ 3 := Int.natCast_dvd_natCast.mp h
    exact hp3 ((Nat.dvd_prime Nat.prime_three).mp hnat |>.resolve_left hp.ne_one)
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · have hx2 : (p : ℤ) ∣ (x : ℤ) ^ 2 :=
      ((hpZ.dvd_or_dvd h).resolve_left fun h3u ↦
        (hpZ.dvd_or_dvd h3u).elim hp_not_3 hu)
    exact Int.natCast_dvd_natCast.mp (hpZ.dvd_of_dvd_pow hx2)
  · refine ⟨3 * u * (p : ℤ) * (k : ℤ) ^ 2, ?_⟩
    rw [hk]
    push_cast
    ring

private lemma three_dvd_mul_sq_iff {u : ℤ} (hu : ¬ (3 : ℤ) ∣ u) (x : ℕ) :
    (3 : ℤ) ∣ u * (x : ℤ) ^ 2 ↔ 3 ∣ x := by
  have h3Z : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · have hx2 : (3 : ℤ) ∣ (x : ℤ) ^ 2 := (h3Z.dvd_or_dvd h).resolve_left hu
    exact Int.natCast_dvd_natCast.mp (h3Z.dvd_of_dvd_pow hx2)
  · refine ⟨u * 3 * (k : ℤ) ^ 2, ?_⟩
    rw [hk]
    push_cast
    ring

private lemma sum_range_mul_ite_dvd {p : ℕ} (hp : 0 < p) (M : ℕ) (f : ℕ → ℂ) :
    ∑ x ∈ range (p * M), (if p ∣ x then f x else 0) = ∑ y ∈ range M, f (p * y) := by
  rw [Finset.sum_range_mul_eq_sum_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_eq_single 0]
  · simp
  · intro r hr hr0
    rw [mem_range] at hr
    rw [ite_eq_right]
    intro hdvd
    have hr_dvd : p ∣ r := (Nat.dvd_add_right (dvd_mul_right p y)).mp hdvd
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) hr_dvd) (not_le.mpr hr)
  · intro h0
    exact absurd (mem_range.mpr hp) h0

private lemma traceAddChar_zmod_eq_stdAddChar {p : ℕ} [Fact p.Prime] (y : ZMod p) :
    FiniteField.traceAddChar p (ZMod p) y = ZMod.stdAddChar y := by
  rw [FiniteField.traceAddChar_apply]
  congr 1
  have htr := FiniteField.algebraMap_trace_zmod_eq_sum_pow p (Fq := ZMod p) y
  have hmap : ∀ z : ZMod p,
      @algebraMap (ZMod p) (ZMod p) _ _ (ZMod.algebra _ _) z = z := fun z ↦ by
    rw [← ZMod.natCast_zmod_val z, map_natCast]
  have hfr : @Module.finrank (ZMod p) (ZMod p) _ _ (ZMod.algebra _ _).toModule = 1 := by
    have hpow := @FiniteField.pow_finrank_eq_card p _ (ZMod p) _ _ (ZMod.algebra _ _).toModule
    rw [ZMod.card p] at hpow
    exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt (hpow.trans (pow_one p).symm)
  rw [hmap, hfr, range_one, sum_singleton, pow_zero, pow_one] at htr
  exact htr

/-- **Weil bound for univariate cubic exponential sums modulo a prime**: for every prime $p$ and
every $u \in \mathbb{Z}$ with $p \nmid u$, $\|S(u; p)\| \le 2\sqrt{p}$. -/
theorem norm_cubicExpSum_prime_le {p : ℕ} (hp : p.Prime) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u) :
    ‖cubicExpSum u p‖ ≤ 2 * Real.sqrt (p : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hu0 : (u : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp hu
  let u₀ : (ZMod p)ˣ := Units.mk0 (u : ZMod p) hu0
  let ψ : AddChar (ZMod p) ℂ := FiniteField.traceAddChar p (ZMod p)
  have hψ : ψ.IsPrimitive := FiniteField.isPrimitive_traceAddChar p (ZMod p)
  let S : Finset (MulChar (ZMod p) ℂ) := MulChar.nontrivialPowEqOneFinset (ZMod p) 3
  -- Step 1: Rewrite S(u; p) via the trace additive character and group by cubic fibers t = x^3.
  have hsum_eq : cubicExpSum u p = ∑ x : ZMod p, ψ ((u : ZMod p) * x ^ 3) := by
    rw [cubicExpSum_eq_sum_zmod]
    exact Fintype.sum_congr _ _ fun x ↦ (traceAddChar_zmod_eq_stdAddChar _).symm
  have hfib : cubicExpSum u p =
      ∑ t : ZMod p, (Fintype.card {x : ZMod p // x ^ 3 = t} : ℂ) * ψ ((u : ZMod p) * t) := by
    rw [hsum_eq, ← Finset.sum_fiberwise (univ : Finset (ZMod p)) (fun x : ZMod p ↦ x ^ 3)
      (fun x ↦ ψ ((u : ZMod p) * x ^ 3))]
    refine sum_congr rfl fun t _ ↦ ?_
    have hconst : ∑ x ∈ univ with x ^ 3 = t, ψ ((u : ZMod p) * x ^ 3) =
        ∑ _x ∈ univ with _x ^ 3 = t, ψ ((u : ZMod p) * t) :=
      sum_congr rfl fun y hy ↦ by rw [(mem_filter.mp hy).2]
    rw [hconst, sum_const, nsmul_eq_mul, Fintype.card_subtype]
  -- Step 2: Expand fiber counts into 1 + ∑_{χ³ = 1, χ ≠ 1} χ(t) to isolate cubic Gauss sums.
  have hexp : cubicExpSum u p =
      (∑ t : ZMod p, ψ ((u : ZMod p) * t)) +
        ∑ χ ∈ S, χ⁻¹ (u : ZMod p) * gaussSum χ ψ := by
    rw [hfib]
    simp_rw [one_add_sum_nontrivialPowEqOneFinset (by decide : 0 < 3), add_mul, one_mul,
      sum_add_distrib, sum_mul]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun χ _ ↦ ?_
    have hmul : ∑ t : ZMod p, χ t * ψ ((u : ZMod p) * t) =
        gaussSum χ (ψ.mulShift (u₀ : ZMod p)) := by
      rw [gaussSum]
      refine sum_congr rfl fun t _ ↦ ?_
      rw [AddChar.mulShift_apply]
      simp [u₀]
    rw [hmul, gaussSum_mulShift_eq χ ψ u₀]
    rfl
  -- Step 3: Vanishing of the trivial term and Weil bound on each of the ≤ 2 nontrivial cubic sums.
  have htriv : ∑ t : ZMod p, ψ ((u : ZMod p) * t) = 0 := by
    rw [FiniteField.sum_traceAddChar_mul p (u : ZMod p), ite_eq_right hu0]
  rw [hexp, htriv, zero_add]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ χ ∈ S, ‖χ⁻¹ (u : ZMod p) * gaussSum χ ψ‖ = Real.sqrt (p : ℝ) := fun χ hχ ↦ by
    have hχ_ne : χ ≠ 1 := (mem_nontrivialPowEqOneFinset_iff.mp hχ).2
    have hnorm_u : ‖χ⁻¹ (u : ZMod p)‖ = 1 :=
      norm_apply_unit (χ⁻¹) u₀
    rw [norm_mul, hnorm_u, one_mul, TauCeti.norm_gaussSum hχ_ne hψ, ZMod.card p]
  rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
  have hcard : S.card ≤ 2 :=
    (card_nontrivialPowEqOneFinset_le (ZMod p) (by decide : 0 < 3)).trans (by decide)
  have hcard_real : (S.card : ℝ) ≤ 2 := by exact_mod_cast hcard
  exact mul_le_mul_of_nonneg_right hcard_real (Real.sqrt_nonneg _)

/-- Exact evaluation of `PaperLib.GaussSum.cubicExpSum` modulo $p^2$ for every prime $p \ne 3$ and
every $u \in \mathbb{Z}$ with $p \nmid u$: $S(u; p^2) = p$. -/
theorem cubicExpSum_prime_sq_of_ne_three {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) {u : ℤ}
    (hu : ¬ (p : ℤ) ∣ u) :
    cubicExpSum u (p ^ 2) = p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2_ne : ((p * p : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero hp.ne_zero hp.ne_zero)
  have hp_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  rw [cubicExpSum_def, sq, Finset.sum_range_mul_eq_sum_sum, sum_comm]
  have hinner : ∀ x₀ ∈ range p,
      (∑ x₁ ∈ range p, modAddExp ((p * p : ℕ) : ℤ) (u * ((p * x₁ + x₀ : ℕ) : ℤ) ^ 3)) =
        if p ∣ x₀ then (p : ℂ) else 0 := fun x₀ hx₀ ↦ by
    have hcongr : ∀ x₁ ∈ range p,
        modAddExp ((p * p : ℕ) : ℤ) (u * ((p * x₁ + x₀ : ℕ) : ℤ) ^ 3) =
          modAddExp ((p * p : ℕ) : ℤ) (u * (x₀ : ℤ) ^ 3) *
            modAddExp (p : ℤ) ((3 * u * (x₀ : ℤ) ^ 2) * (x₁ : ℤ)) := fun x₁ _ ↦ by
      have hmod : u * ((p * x₁ + x₀ : ℕ) : ℤ) ^ 3 ≡
          u * (x₀ : ℤ) ^ 3 + (p : ℤ) * ((3 * u * (x₀ : ℤ) ^ 2) * (x₁ : ℤ))
            [ZMOD ((p * p : ℕ) : ℤ)] := by
        refine Int.modEq_iff_dvd.mpr ⟨-(u * (3 * (x₀ : ℤ) * (x₁ : ℤ) ^ 2 +
          (p : ℤ) * (x₁ : ℤ) ^ 3)), ?_⟩
        push_cast
        ring
      rw [modAddExp_congr hp2_ne hmod, modAddExp_add,
        show ((p * p : ℕ) : ℤ) = (p : ℤ) * p by push_cast; rfl, modAddExp_mul_left hp_ne]
    rw [sum_congr rfl hcongr, ← mul_sum, sum_range_modAddExp_mul p (3 * u * (x₀ : ℤ) ^ 2)]
    by_cases hdvd : (p : ℤ) ∣ 3 * u * (x₀ : ℤ) ^ 2
    · have hnat : p ∣ x₀ := (prime_dvd_three_mul_sq_iff hp hp3 hu x₀).mp hdvd
      have hx0 : x₀ = 0 := Nat.eq_zero_of_dvd_of_lt hnat (mem_range.mp hx₀)
      rw [ite_eq_left hdvd, ite_eq_left hnat, hx0]
      simp
    · have hnat : ¬ p ∣ x₀ := mt (prime_dvd_three_mul_sq_iff hp hp3 hu x₀).mpr hdvd
      rw [ite_eq_right hdvd, ite_eq_right hnat, mul_zero]
  rw [sum_congr rfl hinner, sum_eq_single 0]
  · simp
  · intro x₀ hx₀ hx0_ne
    rw [mem_range] at hx₀
    rw [ite_eq_right]
    intro hdvd
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hx0_ne) hdvd) (not_le.mpr hx₀)
  · intro h0
    exact absurd (mem_range.mpr hp.pos) h0

/-- Uniform prime-square cubic exponential sum bound: for every prime $p$ (including $p = 3$) and
every $u \in \mathbb{Z}$ with $p \nmid u$, $\|S(u; p^2)\| \le 3 p$. -/
theorem norm_cubicExpSum_prime_sq_le {p : ℕ} (hp : p.Prime) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u) :
    ‖cubicExpSum u (p ^ 2)‖ ≤ 3 * (p : ℝ) := by
  by_cases hp3 : p = 3
  · subst hp3
    exact (norm_cubicExpSum_le u (3 ^ 2)).trans (by norm_num)
  · rw [cubicExpSum_prime_sq_of_ne_three hp hp3 hu, Complex.norm_natCast]
    linarith [(Nat.cast_nonneg (α := ℝ) p)]

private lemma cubicExpSum_prime_pow_recurrence_ne_three {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (k : ℕ) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u) :
    cubicExpSum u (p ^ (k + 3)) = (p : ℂ) ^ 2 * cubicExpSum u (p ^ k) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpk3_ne : ((p ^ (k + 2) * p : ℕ) : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hp.ne_zero)
  have hpk2_ne : ((p ^ (k + 2) : ℕ) : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
  have hp3_ne : ((p ^ 3 : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
  have hpk_ne : ((p ^ k : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
  -- Step 1: Split x = x₀ + p^(k+2) x₁ and evaluate the inner linear exponential sum over x₁.
  rw [cubicExpSum_def, show p ^ (k + 3) = p ^ (k + 2) * p by ring,
    Finset.sum_range_mul_eq_sum_sum, sum_comm]
  have hinner : ∀ x₀ ∈ range (p ^ (k + 2)),
      (∑ x₁ ∈ range p, modAddExp ((p ^ (k + 2) * p : ℕ) : ℤ)
          (u * ((p ^ (k + 2) * x₁ + x₀ : ℕ) : ℤ) ^ 3)) =
        if p ∣ x₀ then (p : ℂ) * modAddExp ((p ^ (k + 3) : ℕ) : ℤ) (u * (x₀ : ℤ) ^ 3)
        else 0 := fun x₀ _ ↦ by
    have hcongr : ∀ x₁ ∈ range p,
        modAddExp ((p ^ (k + 2) * p : ℕ) : ℤ) (u * ((p ^ (k + 2) * x₁ + x₀ : ℕ) : ℤ) ^ 3) =
          modAddExp ((p ^ (k + 3) : ℕ) : ℤ) (u * (x₀ : ℤ) ^ 3) *
            modAddExp (p : ℤ) ((3 * u * (x₀ : ℤ) ^ 2) * (x₁ : ℤ)) := fun x₁ _ ↦ by
      have hmod : u * ((p ^ (k + 2) * x₁ + x₀ : ℕ) : ℤ) ^ 3 ≡
          u * (x₀ : ℤ) ^ 3 + ((p ^ (k + 2) : ℕ) : ℤ) * ((3 * u * (x₀ : ℤ) ^ 2) * (x₁ : ℤ))
            [ZMOD ((p ^ (k + 2) * p : ℕ) : ℤ)] := by
        refine Int.modEq_iff_dvd.mpr ⟨-(u * (3 * (p ^ (k + 1) : ℤ) * (x₀ : ℤ) * (x₁ : ℤ) ^ 2 +
          (p ^ (2 * k + 3) : ℤ) * (x₁ : ℤ) ^ 3)), ?_⟩
        push_cast
        ring
      rw [modAddExp_congr hpk3_ne hmod, modAddExp_add,
        show ((p ^ (k + 2) * p : ℕ) : ℤ) = ((p ^ (k + 2) : ℕ) : ℤ) * p by push_cast; rfl,
        modAddExp_mul_left hpk2_ne,
        show ((p ^ (k + 2) : ℕ) : ℤ) * (p : ℤ) = ((p ^ (k + 3) : ℕ) : ℤ) by push_cast; ring]
    rw [sum_congr rfl hcongr, ← mul_sum, sum_range_modAddExp_mul p (3 * u * (x₀ : ℤ) ^ 2)]
    by_cases hdvd : (p : ℤ) ∣ 3 * u * (x₀ : ℤ) ^ 2
    · have hnat : p ∣ x₀ := (prime_dvd_three_mul_sq_iff hp hp3 hu x₀).mp hdvd
      rw [ite_eq_left hdvd, ite_eq_left hnat, mul_comm]
    · have hnat : ¬ p ∣ x₀ := mt (prime_dvd_three_mul_sq_iff hp hp3 hu x₀).mpr hdvd
      rw [ite_eq_right hdvd, ite_eq_right hnat, mul_zero]
  -- Step 2: Filter to x₀ = p y, rescale modulus by p³, and sum p copies over Z/p^k Z.
  rw [sum_congr rfl hinner, show p ^ (k + 2) = p * p ^ (k + 1) by ring,
    sum_range_mul_ite_dvd hp.pos (p ^ (k + 1))]
  have hshift : ∀ y ∈ range (p ^ (k + 1)),
      (p : ℂ) * modAddExp ((p ^ (k + 3) : ℕ) : ℤ) (u * ((p * y : ℕ) : ℤ) ^ 3) =
        (p : ℂ) * modAddExp ((p ^ k : ℕ) : ℤ) (u * (y : ℤ) ^ 3) := fun y _ ↦ by
    congr 1
    rw [show ((p ^ (k + 3) : ℕ) : ℤ) = ((p ^ 3 : ℕ) : ℤ) * ((p ^ k : ℕ) : ℤ) by push_cast; ring,
      show u * ((p * y : ℕ) : ℤ) ^ 3 = ((p ^ 3 : ℕ) : ℤ) * (u * (y : ℤ) ^ 3) by push_cast; ring,
      modAddExp_mul_left hp3_ne]
  rw [sum_congr rfl hshift, ← mul_sum, show p ^ (k + 1) = p ^ k * p by ring,
    Finset.sum_range_mul_eq_sum_sum]
  have hper : ∀ j ∈ range p,
      (∑ z ∈ range (p ^ k),
        modAddExp ((p ^ k : ℕ) : ℤ) (u * ((p ^ k * j + z : ℕ) : ℤ) ^ 3)) =
        cubicExpSum u (p ^ k) := fun j _ ↦ by
    rw [cubicExpSum_def]
    refine sum_congr rfl fun z _ ↦ modAddExp_congr hpk_ne ?_
    refine Int.modEq_iff_dvd.mpr ⟨-(u * (3 * (z : ℤ) ^ 2 * (j : ℤ) +
      3 * (p ^ k : ℤ) * (z : ℤ) * (j : ℤ) ^ 2 +
      (p ^ k : ℤ) ^ 2 * (j : ℤ) ^ 3)), ?_⟩
    push_cast
    ring
  rw [sum_congr rfl hper, sum_const, card_range, nsmul_eq_mul]
  ring

private lemma cubicExpSum_prime_pow_recurrence_three (k : ℕ) {u : ℤ} (hu : ¬ (3 : ℤ) ∣ u) :
    cubicExpSum u (3 ^ (k + 3)) = (3 : ℂ) ^ 2 * cubicExpSum u (3 ^ k) := by
  have : NeZero 3 := ⟨by decide⟩
  have h3k3_ne : ((3 ^ (k + 1) * 9 : ℕ) : ℤ) ≠ 0 := by positivity
  have h3k2_ne : ((3 ^ (k + 2) : ℕ) : ℤ) ≠ 0 := by positivity
  have h27_ne : ((3 ^ 3 : ℕ) : ℤ) ≠ 0 := by decide
  -- Step 1: Split x = x₀ + 3^(k+1) x₁ and sum e₃(u x₀² x₁) over 0 ≤ x₁ < 9.
  rw [cubicExpSum_def, show 3 ^ (k + 3) = 3 ^ (k + 1) * 9 by ring,
    Finset.sum_range_mul_eq_sum_sum, sum_comm]
  have hinner : ∀ x₀ ∈ range (3 ^ (k + 1)),
      (∑ x₁ ∈ range 9, modAddExp ((3 ^ (k + 1) * 9 : ℕ) : ℤ)
          (u * ((3 ^ (k + 1) * x₁ + x₀ : ℕ) : ℤ) ^ 3)) =
        if 3 ∣ x₀ then (9 : ℂ) * modAddExp ((3 ^ (k + 3) : ℕ) : ℤ) (u * (x₀ : ℤ) ^ 3)
        else 0 := fun x₀ _ ↦ by
    have hcongr : ∀ x₁ ∈ range 9,
        modAddExp ((3 ^ (k + 1) * 9 : ℕ) : ℤ) (u * ((3 ^ (k + 1) * x₁ + x₀ : ℕ) : ℤ) ^ 3) =
          modAddExp ((3 ^ (k + 3) : ℕ) : ℤ) (u * (x₀ : ℤ) ^ 3) *
            modAddExp 3 ((u * (x₀ : ℤ) ^ 2) * (x₁ : ℤ)) := fun x₁ _ ↦ by
      have hmod : u * ((3 ^ (k + 1) * x₁ + x₀ : ℕ) : ℤ) ^ 3 ≡
          u * (x₀ : ℤ) ^ 3 + ((3 ^ (k + 2) : ℕ) : ℤ) * ((u * (x₀ : ℤ) ^ 2) * (x₁ : ℤ))
            [ZMOD ((3 ^ (k + 1) * 9 : ℕ) : ℤ)] := by
        refine Int.modEq_iff_dvd.mpr ⟨-(u * ((3 ^ k : ℤ) * (x₀ : ℤ) * (x₁ : ℤ) ^ 2 +
          (3 ^ (2 * k) : ℤ) * (x₁ : ℤ) ^ 3)), ?_⟩
        push_cast
        ring
      rw [modAddExp_congr h3k3_ne hmod, modAddExp_add,
        show ((3 ^ (k + 1) * 9 : ℕ) : ℤ) = ((3 ^ (k + 2) : ℕ) : ℤ) * 3 by push_cast; ring,
        modAddExp_mul_left h3k2_ne,
        show ((3 ^ (k + 2) : ℕ) : ℤ) * 3 = ((3 ^ (k + 3) : ℕ) : ℤ) by push_cast; ring]
    rw [sum_congr rfl hcongr, ← mul_sum, show (9 : ℕ) = 3 * 3 by decide,
      Finset.sum_range_mul_eq_sum_sum]
    have hper : ∀ j ∈ range 3,
        (∑ r ∈ range 3, modAddExp 3 ((u * (x₀ : ℤ) ^ 2) * ((3 * j + r : ℕ) : ℤ))) =
          if (3 : ℤ) ∣ u * (x₀ : ℤ) ^ 2 then ((3 : ℕ) : ℂ) else 0 := fun j _ ↦ by
      rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, ← sum_range_modAddExp_mul 3 (u * (x₀ : ℤ) ^ 2)]
      refine sum_congr rfl fun r _ ↦ modAddExp_congr (by decide) ?_
      refine Int.modEq_iff_dvd.mpr ⟨-(u * (x₀ : ℤ) ^ 2 * (j : ℤ)), ?_⟩
      push_cast
      ring
    rw [sum_congr rfl hper, sum_const, card_range, nsmul_eq_mul]
    by_cases hdvd : (3 : ℤ) ∣ u * (x₀ : ℤ) ^ 2
    · have hnat : 3 ∣ x₀ := (three_dvd_mul_sq_iff hu x₀).mp hdvd
      rw [ite_eq_left hdvd, ite_eq_left hnat]
      norm_num
      ring
    · have hnat : ¬ 3 ∣ x₀ := mt (three_dvd_mul_sq_iff hu x₀).mpr hdvd
      rw [ite_eq_right hdvd, ite_eq_right hnat, mul_zero, mul_zero]
  -- Step 2: Filter to x₀ = 3 y and rescale modulus by 27 = 3³.
  rw [sum_congr rfl hinner, show 3 ^ (k + 1) = 3 * 3 ^ k by ring,
    sum_range_mul_ite_dvd (by decide : 0 < 3) (3 ^ k)]
  have hshift : ∀ y ∈ range (3 ^ k),
      (9 : ℂ) * modAddExp ((3 ^ (k + 3) : ℕ) : ℤ) (u * ((3 * y : ℕ) : ℤ) ^ 3) =
        (3 : ℂ) ^ 2 * modAddExp ((3 ^ k : ℕ) : ℤ) (u * (y : ℤ) ^ 3) := fun y _ ↦ by
    rw [show (9 : ℂ) = (3 : ℂ) ^ 2 by norm_num]
    congr 1
    rw [show ((3 ^ (k + 3) : ℕ) : ℤ) = ((3 ^ 3 : ℕ) : ℤ) * ((3 ^ k : ℕ) : ℤ) by push_cast; ring,
      show u * ((3 * y : ℕ) : ℤ) ^ 3 = ((3 ^ 3 : ℕ) : ℤ) * (u * (y : ℤ) ^ 3) by push_cast; ring,
      modAddExp_mul_left h27_ne]
  rw [sum_congr rfl hshift, ← mul_sum, cubicExpSum_def]

/-- **Prime-power cubic exponential sum recurrence**: for every prime $p$, every integer $l \ge 3$,
and every $u \in \mathbb{Z}$ with $p \nmid u$, $S(u; p^l) = p^2\,S(u; p^{l - 3})$. -/
theorem cubicExpSum_prime_pow_recurrence {p : ℕ} (hp : p.Prime) {l : ℕ} (hl : 3 ≤ l) {u : ℤ}
    (hu : ¬ (p : ℤ) ∣ u) :
    cubicExpSum u (p ^ l) = (p : ℂ) ^ 2 * cubicExpSum u (p ^ (l - 3)) := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 3 := ⟨l - 3, by omega⟩
  rw [Nat.add_sub_cancel]
  by_cases hp3 : p = 3
  · subst hp3
    exact cubicExpSum_prime_pow_recurrence_three k hu
  · exact cubicExpSum_prime_pow_recurrence_ne_three hp hp3 k hu

/-- **General prime-power cubic exponential sum bound**: for every prime $p$, every $l \in
\mathbb{N}$, and every $u \in \mathbb{Z}$ with $p \nmid u$,
$\|S(u; p^l)\| \le 3 p^{2 l / 3}$. -/
theorem norm_cubicExpSum_prime_pow_le {p : ℕ} (hp : p.Prime) (l : ℕ) {u : ℤ}
    (hu : ¬ (p : ℤ) ∣ u) :
    ‖cubicExpSum u (p ^ l)‖ ≤ 3 * (p : ℝ) ^ ((2 : ℝ) * (l : ℝ) / 3) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp_one_le : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    rcases l with _ | _ | _ | k
    · simp
    · rw [show (0 + 1 : ℕ) = 1 from rfl, Nat.cast_one]
      calc ‖cubicExpSum u (p ^ 1)‖
          = ‖cubicExpSum u p‖ := by rw [pow_one]
        _ ≤ 2 * Real.sqrt (p : ℝ) := norm_cubicExpSum_prime_le hp hu
        _ = 2 * (p : ℝ) ^ ((1 : ℝ) / 2) := by rw [Real.sqrt_eq_rpow]
        _ ≤ 2 * (p : ℝ) ^ ((2 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hp_one_le (by norm_num)) (by norm_num)
        _ ≤ 3 * (p : ℝ) ^ ((2 : ℝ) * 1 / 3) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    · rw [show (0 + 1 + 1 : ℕ) = 2 from rfl, Nat.cast_ofNat]
      calc ‖cubicExpSum u (p ^ 2)‖
          ≤ 3 * (p : ℝ) := norm_cubicExpSum_prime_sq_le hp hu
        _ = 3 * (p : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ ≤ 3 * (p : ℝ) ^ ((2 : ℝ) * 2 / 3) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hp_one_le (by norm_num)) (by norm_num)
    · rw [show k + 1 + 1 + 1 = k + 3 from rfl,
        cubicExpSum_prime_pow_recurrence hp (by omega) hu, Nat.add_sub_cancel, norm_mul,
        norm_pow, Complex.norm_natCast]
      have hk := ih k (by omega)
      calc (p : ℝ) ^ 2 * ‖cubicExpSum u (p ^ k)‖
          ≤ (p : ℝ) ^ 2 * (3 * (p : ℝ) ^ ((2 : ℝ) * (k : ℝ) / 3)) := by
              gcongr
        _ = 3 * ((p : ℝ) ^ (2 : ℝ) * (p : ℝ) ^ ((2 : ℝ) * (k : ℝ) / 3)) := by
              rw [Real.rpow_two]; ring
        _ = 3 * (p : ℝ) ^ (2 + (2 : ℝ) * (k : ℝ) / 3) := by
              rw [← Real.rpow_add hp_pos]
        _ = 3 * (p : ℝ) ^ ((2 : ℝ) * ((k + 3 : ℕ) : ℝ) / 3) := by
              congr 2; push_cast; ring

end PrimeAndPrimePower

/-! ### Refined Weil bound for ternary diagonal cubic equations -/

section TernaryCubicPointCount

/-- **Refined Weil bound for ternary diagonal cubic equations**: over any finite field $F$ and
any nonzero $a \in F^\times$,
$|\#\{y \in F^3 \mid y_0^3 + y_1^3 + y_2^3 = a\} - |F|^2| \le 6 |F| + 2 \sqrt{|F|}$. -/
theorem norm_card_cubic_three_eq_const_sub_sq_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {a : F} (ha : a ≠ 0) :
    |(Fintype.card {y : Fin 3 → F // y 0 ^ 3 + y 1 ^ 3 + y 2 ^ 3 = a} : ℝ) -
        (Fintype.card F : ℝ) ^ 2| ≤
      6 * (Fintype.card F : ℝ) + 2 * Real.sqrt (Fintype.card F) := by
  classical
  -- Step 1: Identify the point count with `diagonalPoly` and split characters into D and P \ D.
  let c : Fin 3 → F := fun _ ↦ 1
  let d : Fin 3 → ℕ := fun _ ↦ 3
  have hc : ∀ i, c i ≠ 0 := fun _ ↦ one_ne_zero
  have hd : ∀ i, 0 < d i := fun _ ↦ by decide
  have hcard_eq : Fintype.card {y : Fin 3 → F // y 0 ^ 3 + y 1 ^ 3 + y 2 ^ 3 = a} =
      Fintype.card {x : Fin 3 → F // MvPolynomial.eval x (MvPolynomial.diagonalPoly c d) = a} :=
    Fintype.card_congr <| Equiv.subtypeEquivRight fun y ↦ by
      simp [c, d, MvPolynomial.eval_diagonalPoly, Fin.sum_univ_three, add_assoc]
  rw [hcard_eq]
  let P : Finset (Fin 3 → MulChar F ℂ) :=
    Fintype.piFinset (fun _ : Fin 3 ↦ nontrivialPowEqOneFinset F 3)
  let D : Finset (Fin 3 → MulChar F ℂ) := diagonalCharTuples F d
  have hD_sub : D ⊆ P := fun χ hχ ↦
    Fintype.mem_piFinset.mpr (mem_diagonalCharTuples_iff.mp hχ).1
  have hform := card_diagonal_eq_const_ne_zero (by decide : 1 ≤ 3) hc hd ha
  have hdiff : (((Fintype.card {x : Fin 3 → F //
        MvPolynomial.eval x (MvPolynomial.diagonalPoly c d) = a} : ℝ) -
      (Fintype.card F : ℝ) ^ 2 : ℝ) : ℂ) =
      (∑ χ ∈ D, (∏ i, χ i (a * (c i)⁻¹)) * multiJacobiSum χ) +
        (∑ χ ∈ P \ D, (∏ i, χ i (a * (c i)⁻¹)) * multiJacobiSum χ) := by
    have hsplit : ∑ χ ∈ P, (∏ i, χ i (a * (c i)⁻¹)) * multiJacobiSum χ =
        (∑ χ ∈ D, (∏ i, χ i (a * (c i)⁻¹)) * multiJacobiSum χ) +
          (∑ χ ∈ P \ D, (∏ i, χ i (a * (c i)⁻¹)) * multiJacobiSum χ) := by
      rw [← sum_sdiff hD_sub, add_comm]
    rw [← hsplit]
    push_cast
    linear_combination hform
  have hnorm_lhs := congrArg norm hdiff
  rw [Complex.norm_real, Real.norm_eq_abs] at hnorm_lhs
  rw [hnorm_lhs]
  -- Step 2: Bound resonant triples in D by √|F| and non-resonant triples in P \ D by |F|.
  have hprod_unit : ∀ χ : Fin 3 → MulChar F ℂ,
      ‖∏ i, χ i (a * (c i)⁻¹)‖ = 1 := fun χ ↦ by
    rw [norm_prod]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hua : a * (c i)⁻¹ = ((Units.mk0 a ha : Fˣ) : F) := by simp [c]
    rw [hua]
    exact norm_apply_unit (χ i) (Units.mk0 a ha)
  have hD_le : ∑ χ ∈ D, ‖(∏ i, χ i (a * (c i)⁻¹)) * multiJacobiSum χ‖ =
      (D.card : ℝ) * Real.sqrt (Fintype.card F) := by
    have hterm : ∀ χ ∈ D, ‖(∏ i, χ i (a * (c i)⁻¹)) * multiJacobiSum χ‖ =
        Real.sqrt (Fintype.card F) := fun χ hχ ↦ by
      have hmem := mem_diagonalCharTuples_iff.mp hχ
      rw [norm_mul, hprod_unit, one_mul]
      exact PaperLib.MulChar.norm_multiJacobiSum_three_of_prod_eq_one
        (fun i ↦ (mem_nontrivialPowEqOneFinset_iff.mp (hmem.1 i)).2) hmem.2
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
  have hPD_le : ∑ χ ∈ P \ D, ‖(∏ i, χ i (a * (c i)⁻¹)) * multiJacobiSum χ‖ =
      ((P \ D).card : ℝ) * (Fintype.card F : ℝ) := by
    have hterm : ∀ χ ∈ P \ D, ‖(∏ i, χ i (a * (c i)⁻¹)) * multiJacobiSum χ‖ =
        (Fintype.card F : ℝ) := fun χ hχ ↦ by
      rw [mem_sdiff] at hχ
      have hP := Fintype.mem_piFinset.mp hχ.1
      have hne : ∏ i, χ i ≠ 1 := fun hprod ↦
        hχ.2 (mem_diagonalCharTuples_iff.mpr ⟨hP, hprod⟩)
      rw [norm_mul, hprod_unit, one_mul,
        norm_multiJacobiSum (by decide : 1 ≤ 3)
          (fun i ↦ (mem_nontrivialPowEqOneFinset_iff.mp (hP i)).2) hne,
        show 3 - 1 = 2 from rfl, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
  -- Step 3: Bound #D ≤ 2 and #(P \ D) ≤ 6 via gcd(3, |F| - 1) ∈ {1, 3}.
  have hD_card : D.card =
      (Nat.gcd 3 (Fintype.card F - 1) - 1) * (Nat.gcd 3 (Fintype.card F - 1) - 2) :=
    card_diagonalCharTuples_three_const F (by decide : 1 ≤ 3)
  have hP_card : P.card = (Nat.gcd 3 (Fintype.card F - 1) - 1) ^ 3 := by
    rw [Fintype.card_piFinset, prod_const, card_fin, card_nontrivialPowEqOneFinset]
  have hPD_card : (P \ D).card = P.card - D.card := card_sdiff_of_subset hD_sub
  have hcard_bounds : D.card ≤ 2 ∧ (P \ D).card ≤ 6 := by
    rw [hPD_card, hP_card, hD_card]
    rcases (Nat.dvd_prime Nat.prime_three).mp (Nat.gcd_dvd_left 3 (Fintype.card F - 1)) with
      he | he <;> rw [he] <;> norm_num
  have hD_real : (D.card : ℝ) ≤ 2 := by exact_mod_cast hcard_bounds.1
  have hPD_real : ((P \ D).card : ℝ) ≤ 6 := by exact_mod_cast hcard_bounds.2
  calc ‖(∑ χ ∈ D, (∏ i, χ i (a * (c i)⁻¹)) * multiJacobiSum χ) +
          (∑ χ ∈ P \ D, (∏ i, χ i (a * (c i)⁻¹)) * multiJacobiSum χ)‖
      ≤ ‖∑ χ ∈ D, (∏ i, χ i (a * (c i)⁻¹)) * multiJacobiSum χ‖ +
          ‖∑ χ ∈ P \ D, (∏ i, χ i (a * (c i)⁻¹)) * multiJacobiSum χ‖ :=
        norm_add_le _ _
    _ ≤ (∑ χ ∈ D, ‖(∏ i, χ i (a * (c i)⁻¹)) * multiJacobiSum χ‖) +
          (∑ χ ∈ P \ D, ‖(∏ i, χ i (a * (c i)⁻¹)) * multiJacobiSum χ‖) :=
        add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
    _ = (D.card : ℝ) * Real.sqrt (Fintype.card F) + ((P \ D).card : ℝ) * (Fintype.card F : ℝ) := by
        rw [hD_le, hPD_le]
    _ ≤ 2 * Real.sqrt (Fintype.card F) + 6 * (Fintype.card F : ℝ) := by
        gcongr
    _ = 6 * (Fintype.card F : ℝ) + 2 * Real.sqrt (Fintype.card F) := by ring

/-- **Refined Weil bound for ternary diagonal cubic congruences modulo a prime $p$**: for every
prime $p$ and every $a \in \mathbb{Z}$ with $p \nmid a$,
$|\#\{y \in (\mathbb{Z}/p\mathbb{Z})^3 \mid y_0^3 + y_1^3 + y_2^3 = a\} - p^2| \le
6 p + 2\sqrt{p}$. -/
theorem abs_card_zmod_cubic_three_eq_const_sub_sq_le {p : ℕ} (hp : p.Prime)
    {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    |(Nat.card {y : Fin 3 → ZMod p // y 0 ^ 3 + y 1 ^ 3 + y 2 ^ 3 = (a : ZMod p)} : ℝ) -
        (p : ℝ) ^ 2| ≤
      6 * (p : ℝ) + 2 * Real.sqrt (p : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hle := norm_card_cubic_three_eq_const_sub_sq_le (F := ZMod p) ha
  rw [ZMod.card p, ← Nat.card_eq_fintype_card] at hle
  exact hle

end TernaryCubicPointCount

/-! ### Concrete sharpness and explicit evaluations -/

section Witnesses

/-- Exact evaluation at $p = 3$, $l = 2$: $S(1; 3^2) = 3 + 6\cos(2\pi/9)$, showing that
$S(1; 3^2) \ne 3$ and hence the hypothesis $p \ne 3$ in `cubicExpSum_prime_sq_of_ne_three` is
sharp. -/
theorem cubicExpSum_one_three_sq :
    cubicExpSum 1 (3 ^ 2) = (3 + 6 * Real.cos (2 * Real.pi / 9) : ℝ) := by
  rw [cubicExpSum_def]
  have hcos : modAddExp 9 1 + modAddExp 9 (-1) = (2 * Real.cos (2 * Real.pi / 9) : ℝ) := by
    rw [modAddExp_def, modAddExp_def]
    have h1 : 2 * ↑π * I * ((1 : ℤ) : ℂ) / ((9 : ℤ) : ℂ) =
        ((2 * π / 9 : ℝ) : ℂ) * I := by push_cast; ring
    have h2 : 2 * ↑π * I * ((-1 : ℤ) : ℂ) / ((9 : ℤ) : ℂ) =
        ((-(2 * π / 9) : ℝ) : ℂ) * I := by push_cast; ring
    rw [h1, h2, exp_mul_I, exp_mul_I, ← ofReal_cos, ← ofReal_sin, ← ofReal_cos, ← ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hcub : ∀ x ∈ range (3 ^ 2),
      ((1 * (x : ℤ) ^ 3 : ℤ)) ≡
        (if x % 3 = 0 then 0 else if x % 3 = 1 then 1 else -1 : ℤ) [ZMOD 9] := by
    intro x hx
    rw [mem_range] at hx
    interval_cases x <;> decide
  have hstep : ∀ x ∈ range (3 ^ 2),
      modAddExp ((3 ^ 2 : ℕ) : ℤ) (1 * (x : ℤ) ^ 3) =
        if x % 3 = 0 then 1
        else if x % 3 = 1 then modAddExp 9 1 else modAddExp 9 (-1) := fun x hx ↦ by
    rw [show ((3 ^ 2 : ℕ) : ℤ) = 9 from rfl, modAddExp_congr (by decide) (hcub x hx)]
    split_ifs <;> simp
  rw [sum_congr rfl hstep]
  simp only [show 3 ^ 2 = 9 from rfl, sum_range_succ, sum_range_zero, zero_add]
  rw [show (3 + 6 * Real.cos (2 * Real.pi / 9) : ℝ) =
      3 + 3 * (2 * Real.cos (2 * Real.pi / 9)) by ring,
    ofReal_add, ofReal_ofNat, ofReal_mul, ofReal_ofNat, ← hcos]
  norm_num
  ring

/-- Sharpness evaluation for `cubicExpSum_prime_sq_of_ne_three`: $S(1; 3^2) \ne 3$. -/
theorem cubicExpSum_one_three_sq_ne_three : cubicExpSum 1 (3 ^ 2) ≠ 3 := by
  rw [cubicExpSum_one_three_sq]
  intro h
  have hreal : (3 + 6 * Real.cos (2 * Real.pi / 9) : ℝ) = 3 := by
    exact_mod_cast h
  have hcos_gt : Real.cos (Real.pi / 3) < Real.cos (2 * Real.pi / 9) := by
    refine Real.strictAntiOn_cos ?_ ?_ (by linarith [Real.pi_pos])
    · exact ⟨by positivity, by linarith [Real.pi_pos]⟩
    · exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [Real.cos_pi_div_three] at hcos_gt
  linarith

/-- Concrete evaluation at $p = 5$, $l = 2$: $S(1; 5^2) = 5$. -/
theorem cubicExpSum_one_five_sq : cubicExpSum 1 (5 ^ 2) = 5 :=
  cubicExpSum_prime_sq_of_ne_three (by decide) (by decide) (by decide)

/-- Concrete evaluation at $p = 3$, $l = 3$: $S(1; 27) = 9$, verifying the recurrence
$S(1; 3^3) = 3^2 S(1; 1)$. -/
theorem cubicExpSum_one_twentyseven : cubicExpSum 1 27 = 9 := by
  have h := cubicExpSum_prime_pow_recurrence (p := 3) (by decide) (l := 3) (by decide) (u := 1)
    (by decide)
  rw [show 3 ^ 3 = 27 from rfl, Nat.sub_self, pow_zero, cubicExpSum_one, mul_one] at h
  norm_num at h
  exact h

/-- Sharpness of $p \nmid u$ in `norm_cubicExpSum_prime_le`: at $p = 5$ and $u = 5$,
$\|S(5; 5)\| = 5 > 2\sqrt{5}$. -/
theorem not_norm_cubicExpSum_prime_le_of_dvd :
    ¬ (‖cubicExpSum 5 5‖ ≤ 2 * Real.sqrt (5 : ℝ)) := by
  rw [cubicExpSum_congr (u₂ := 0) (by decide), cubicExpSum_zero_left, Complex.norm_natCast]
  intro h
  have hsq : ((5 : ℝ) ^ 2) ≤ (2 * Real.sqrt 5) ^ 2 := pow_le_pow_left₀ (by norm_num) h 2
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Explicit evaluation for `PaperLib.MulChar.norm_multiJacobiSum_three_of_prod_eq_one` over
`ZMod 7`: there exists a cubic character $\chi$ of order $3$ such that
$\|J(\chi, \chi, \chi)\| = \sqrt{7}$. -/
theorem exists_norm_multiJacobiSum_three_zmod_seven :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∃ χ : MulChar (ZMod 7) ℂ, χ ≠ 1 ∧ χ ^ 3 = 1 ∧
      ‖multiJacobiSum ![χ, χ, χ]‖ = Real.sqrt 7 := by
  intro _
  obtain ⟨χ, hord⟩ := exists_mulChar_orderOf (ZMod 7) (by rw [ZMod.card 7]; decide)
    (Complex.isPrimitiveRoot_exp 3 (by decide))
  have hne : χ ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hord; omega
  have h3 : χ ^ 3 = 1 := hord ▸ pow_orderOf_eq_one χ
  refine ⟨χ, hne, h3, ?_⟩
  have hprod : ∏ i : Fin 3, (![χ, χ, χ] i) = 1 := by
    rw [Fin.prod_univ_three, mul_assoc]
    simpa [pow_three] using h3
  have hw := PaperLib.MulChar.norm_multiJacobiSum_three_of_prod_eq_one
    (fun i ↦ by fin_cases i <;> exact hne) hprod
  simpa [ZMod.card 7] using hw

/-- Concrete bound for `abs_card_zmod_cubic_three_eq_const_sub_sq_le` over `ZMod 7` at
$a = 1$. -/
theorem abs_card_zmod_seven_cubic_three_eq_one_sub_sq_le :
    |(Nat.card {y : Fin 3 → ZMod 7 // y 0 ^ 3 + y 1 ^ 3 + y 2 ^ 3 = (1 : ZMod 7)} : ℝ) -
        49| ≤
      42 + 2 * Real.sqrt 7 := by
  have hb := abs_card_zmod_cubic_three_eq_const_sub_sq_le (p := 7) (by decide) (a := 1)
    (by decide)
  norm_num at hb ⊢
  exact hb

end Witnesses

end GaussSum

end PaperLib
