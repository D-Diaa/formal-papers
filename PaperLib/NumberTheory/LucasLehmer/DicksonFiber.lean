module

public import PaperLib.Algebra.LinearRecurrence.Lucas

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Vieta--Lucas Polynomials over Prime Fields and Legendre Fibers

This module develops the mapping, periodicity, and permutation theory of the Vieta--Lucas
polynomials $V_n(X, 1) = D_1(n, 1) = C_n$ over prime fields $\mathbb{F}_p = \mathbb{Z}/p\mathbb{Z}$
for odd primes $p$:

1. **Legendre fibers**: `PaperLib.LucasSequence.legendreFiber p ε` partitions
   $\mathbb{F}_p \setminus \{2, -2\}$ into $\mathcal{F}_1(p)$ and $\mathcal{F}_{-1}(p)$ according to
   the quadratic character $\chi_p(x^2 - 4) = \varepsilon \in \{1, -1\}$.
2. **Degenerate values and periodicity**: closed forms $V_n(2, 1) = 2$ and
   $V_n(-2, 1) = 2 (-1)^n$ over arbitrary commutative rings, prime-index evaluations over
   $\mathbb{F}_p$, and $(p - \chi_p(x^2 - 4))$-periodicity of $n \mapsto V_n(x, 1)$ whenever
   $x^2 - 4 \ne 0$ in $\mathbb{F}_p$.
3. **Fiber invariance and bijection**: when $\varepsilon \in \{1, -1\}$ and
   $\gcd(h, p - \varepsilon) = 1$, every $x \in \mathcal{F}_\varepsilon(p)$ satisfies
   $U_h(x, 1) \ne 0$ and $V_h(x, 1) \in \mathcal{F}_\varepsilon(p)$, and $x \mapsto V_h(x, 1)$
   (equivalently $x \mapsto D_1(h, 1)(x)$) restricts to a bijection on $\mathcal{F}_\varepsilon(p)$.
4. **Nöbauer's permutation theorem**: $x \mapsto V_h(x, 1)$ (and $x \mapsto D_1(h, 1)(x)$) is a
   bijection on $\mathbb{F}_p$ if and only if $\gcd(h, p^2 - 1) = 1$.
5. **Greatest-common-divisor degree reduction**: for $C \in \mathbb{F}_p$ with $C^2 - 4 \ne 0$
   (or $C \in \mathbb{Z}$ with $p \nmid C^2 - 4$), the equation $V_n(x, 1) = C$ in $\mathbb{F}_p$
   is solvable if and only if $V_{\gcd(n, p - \chi_p(C^2 - 4))}(x, 1) = C$ is solvable.

## Main declarations

* `PaperLib.LucasSequence.legendreFiber`, `PaperLib.LucasSequence.legendreFiber_def`,
  `PaperLib.LucasSequence.mem_legendreFiber_iff`.
* `PaperLib.LucasSequence.lucasV_two_one`, `PaperLib.LucasSequence.lucasV_neg_two_one`,
  `PaperLib.LucasSequence.lucasV_one_periodic_sub_quadraticChar`,
  `PaperLib.LucasSequence.lucasV_one_eq_of_modEq`.
* `PaperLib.LucasSequence.lucasU_one_ne_zero_of_mem_legendreFiber`,
  `PaperLib.LucasSequence.lucasV_one_mem_legendreFiber`,
  `PaperLib.LucasSequence.lucasV_one_bijOn_legendreFiber`,
  `PaperLib.LucasSequence.dickson_one_one_bijOn_legendreFiber`.
* `PaperLib.LucasSequence.lucasV_one_bijective_iff_coprime`,
  `PaperLib.LucasSequence.dickson_one_one_bijective_iff_coprime`.
* `PaperLib.LucasSequence.exists_lucasV_one_eq_iff_gcd`,
  `PaperLib.LucasSequence.exists_dickson_one_one_eq_iff_gcd`,
  `PaperLib.LucasSequence.exists_int_dickson_one_one_zmod_eq_iff_gcd`.
* `PaperLib.LucasSequence.not_bijective_dickson_one_one_five_three`,
  `PaperLib.LucasSequence.lucasV_neg_two_one_five_ne`.
-/

public section

namespace PaperLib.LucasSequence

open LinearRecurrence
open scoped Polynomial

section LegendreFibers

/-- The $\varepsilon$-Legendre fiber in $\mathbb{Z}/p\mathbb{Z}$ for a prime $p$, consisting of all
$x \in \mathbb{Z}/p\mathbb{Z}$ with $\chi_p(x^2 - 4) = \varepsilon$. -/
@[expose] def legendreFiber (p : ℕ) [Fact p.Prime] (ε : ℤ) : Set (ZMod p) :=
  {x : ZMod p | quadraticChar (ZMod p) (x ^ 2 - 4) = ε}

/-- Definitional unfolding of `PaperLib.LucasSequence.legendreFiber`. -/
lemma legendreFiber_def (p : ℕ) [Fact p.Prime] (ε : ℤ) :
    legendreFiber p ε = {x : ZMod p | quadraticChar (ZMod p) (x ^ 2 - 4) = ε} := rfl

/-- Membership characterization for `PaperLib.LucasSequence.legendreFiber`. -/
@[simp, grind =]
theorem mem_legendreFiber_iff {p : ℕ} [Fact p.Prime] {ε : ℤ} {x : ZMod p} :
    x ∈ legendreFiber p ε ↔ quadraticChar (ZMod p) (x ^ 2 - 4) = ε :=
  Iff.rfl

end LegendreFibers

section DegenerateValues

variable {R : Type*} [CommRing R]

/-- Repeated-root evaluation $V_n(2, 1) = 2$ over any commutative ring. -/
theorem lucasV_two_one (n : ℕ) : lucasV (2 : R) 1 n = 2 := by
  simpa using lucasV_eq_of_repeated_root (1 : R) n

/-- Repeated-root evaluation $V_n(-2, 1) = 2 (-1)^n$ over any commutative ring. -/
theorem lucasV_neg_two_one (n : ℕ) : lucasV (-2 : R) 1 n = 2 * (-1) ^ n := by
  simpa using lucasV_eq_of_repeated_root (-1 : R) n

end DegenerateValues

section Periodicity

private lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2) : (2 : ZMod p) ≠ 0 :=
  Ring.two_ne_zero ((ZMod.ringChar_zmod_n p).substr hp_odd)

private lemma natAbs_sub_ge_two {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) : 2 ≤ ((p : ℤ) - ε).natAbs := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hp3 : 3 ≤ p := by omega
  rcases hε with rfl | rfl <;> omega

private lemma lucasV_one_prime_eq {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    lucasV x 1 p = x := by
  rw [lucasV_eq_dickson, Polynomial.dickson_one_one_zmod_p, Polynomial.eval_pow,
    Polynomial.eval_X, ZMod.pow_card]

private lemma lucasU_one_prime_eq_quadraticChar {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2)
    (x : ZMod p) :
    lucasU x 1 p = (quadraticChar (ZMod p) (x ^ 2 - 4) : ZMod p) := by
  let Ω := AlgebraicClosure (ZMod p)
  let f : ZMod p →+* Ω := algebraMap (ZMod p) Ω
  have hf_inj : Function.Injective f := RingHom.injective f
  let g : Ω[X] := Polynomial.X ^ 2 - Polynomial.C (f x) * Polynomial.X + 1
  have hg_deg : g.degree ≠ 0 := by
    have hnat : g.natDegree = 2 := by
      dsimp [g]
      compute_degree!
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
    omega
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root g hg_deg
  have hα_eq : α ^ 2 - f x * α + 1 = 0 := by
    simpa [g] using hα
  have hα0 : α ≠ 0 := by
    rintro rfl
    simp at hα_eq
  let β : Ω := α⁻¹
  have hmul : α * β = 1 := mul_inv_cancel₀ hα0
  have hadd : α + β = f x := by
    apply mul_left_cancel₀ hα0
    calc α * (α + β) = α ^ 2 + α * α⁻¹ := by ring
      _ = α ^ 2 + 1 := by rw [hmul]
      _ = α * f x := by linear_combination hα_eq
  have hdiff_sq : (α - β) ^ 2 = f (x ^ 2 - 4) := by
    calc (α - β) ^ 2 = (α + β) ^ 2 - 4 * (α * β) := by ring
      _ = f x ^ 2 - 4 * 1 := by rw [hadd, hmul]
      _ = f (x ^ 2 - 4) := by simp [map_sub, map_pow, map_ofNat]
  apply hf_inj
  have hU_map : f (lucasU x 1 p) = lucasU (α + β) (α * β) p := by
    rw [map_lucasU, map_one, hadd, hmul]
  by_cases hαβ : α = β
  · have hdisc0 : x ^ 2 - 4 = 0 := hf_inj (by
      rw [← hdiff_sq, hαβ, sub_self, zero_pow two_ne_zero, map_zero])
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    have hrep : lucasU (2 * α) (α ^ 2) p = (p : Ω) * α ^ (p - 1) :=
      lucasU_eq_of_repeated_root α hp1
    rw [hdisc0, quadraticChar_zero, Int.cast_zero, map_zero, hU_map]
    rw [show α + β = 2 * α by rw [hαβ, two_mul], show α * β = α ^ 2 by rw [hαβ, sq], hrep,
      CharP.cast_eq_zero Ω p, zero_mul]
  · have hsub_ne : α - β ≠ 0 := sub_ne_zero.mpr hαβ
    have hp_prime : p.Prime := Fact.out
    have hodd_p : Odd p := hp_prime.odd_of_ne_two hp_odd
    have hbinet : (α - β) * lucasU (α + β) (α * β) p = α ^ p - β ^ p :=
      sub_mul_lucasU_eq_sub_pow α β p
    have hsub_pow : (α - β) ^ p = α ^ p - β ^ p := by
      rw [sub_eq_add_neg, add_pow_char, hodd_p.neg_pow, sub_eq_add_neg]
    have hpow_pred : (α - β) * (α - β) ^ (p - 1) = (α - β) ^ p := by
      rw [← pow_succ', Nat.sub_add_cancel hp_prime.one_lt.le]
    have hU_eq : lucasU (α + β) (α * β) p = (α - β) ^ (p - 1) := by
      apply mul_left_cancel₀ hsub_ne
      rw [hbinet, ← hsub_pow, hpow_pred]
    have hp_div : p - 1 = 2 * (p / 2) := by
      obtain ⟨k, hk⟩ := hodd_p
      omega
    have hchar_eq : (quadraticChar (ZMod p) (x ^ 2 - 4) : ZMod p) = (x ^ 2 - 4) ^ (p / 2) := by
      have hrc : ringChar (ZMod p) ≠ 2 := (ZMod.ringChar_zmod_n p).substr hp_odd
      simpa [ZMod.card p] using quadraticChar_eq_pow_of_char_ne_two' hrc (x ^ 2 - 4)
    rw [hU_map, hU_eq, hp_div, pow_mul, hdiff_sq, ← map_pow, ← hchar_eq, map_intCast]

private lemma lucasU_and_lucasV_one_period_base {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2)
    {x : ZMod p} (hx : x ^ 2 - 4 ≠ 0) :
    lucasU x 1 ((p : ℤ) - quadraticChar (ZMod p) (x ^ 2 - 4)).natAbs = 0 ∧
      lucasU x 1 (((p : ℤ) - quadraticChar (ZMod p) (x ^ 2 - 4)).natAbs + 1) = 1 ∧
      lucasV x 1 ((p : ℤ) - quadraticChar (ZMod p) (x ^ 2 - 4)).natAbs = 2 ∧
      lucasV x 1 (((p : ℤ) - quadraticChar (ZMod p) (x ^ 2 - 4)).natAbs + 1) = x := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hp3 : 3 ≤ p := by omega
  have h2_ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp_odd
  have hUp : lucasU x 1 p = (quadraticChar (ZMod p) (x ^ 2 - 4) : ZMod p) :=
    lucasU_one_prime_eq_quadraticChar hp_odd x
  have hVp : lucasV x 1 p = x := lucasV_one_prime_eq x
  rcases quadraticChar_dichotomy hx with hε | hε
  · have hM : ((p : ℤ) - quadraticChar (ZMod p) (x ^ 2 - 4)).natAbs = p - 1 := by
      rw [hε]; omega
    have hM1 : p - 1 + 1 = p := Nat.sub_add_cancel hp_prime.one_lt.le
    rw [hε, Int.cast_one] at hUp
    have hcomp1 := lucasV_succ_eq x 1 (p - 1)
    rw [hM1, hVp, hUp, mul_one, mul_one] at hcomp1
    have hU_M : lucasU x 1 (p - 1) = 0 := by
      have hmul2 : (2 : ZMod p) * lucasU x 1 (p - 1) = 0 := by linear_combination hcomp1
      exact (mul_eq_zero.mp hmul2).resolve_left h2_ne
    have hcomp2 := lucasV_eq_two_mul_lucasU_succ_sub x 1 (p - 1)
    rw [hM1, hUp, hU_M, mul_one, mul_zero, sub_zero] at hcomp2
    rw [hM, hM1]
    exact ⟨hU_M, hUp, hcomp2, hVp⟩
  · have hM : ((p : ℤ) - quadraticChar (ZMod p) (x ^ 2 - 4)).natAbs = p + 1 := by
      rw [hε]; omega
    rw [hε, Int.cast_neg, Int.cast_one] at hUp
    have hcomp2 := lucasV_eq_two_mul_lucasU_succ_sub x 1 p
    rw [hVp, hUp, mul_neg, mul_one, sub_neg_eq_add] at hcomp2
    have hU_M : lucasU x 1 (p + 1) = 0 := by
      have hmul2 : (2 : ZMod p) * lucasU x 1 (p + 1) = 0 := by linear_combination -hcomp2
      exact (mul_eq_zero.mp hmul2).resolve_left h2_ne
    have hcomp1 := lucasV_succ_eq x 1 p
    rw [hU_M, hUp, mul_zero, zero_sub, mul_one, mul_neg, mul_one, neg_neg] at hcomp1
    have hV_M1 : lucasV x 1 (p + 1 + 1) = x := by
      rw [lucasV_add_two, hcomp1, hVp]
      ring
    have hU_M1 : lucasU x 1 (p + 1 + 1) = 1 := by
      rw [lucasU_add_two, hU_M, hUp]
      ring
    rw [hM]
    exact ⟨hU_M, hU_M1, hcomp1, hV_M1⟩

private lemma orderTwo_periodic_of_base {R : Type*} [CommRing R] {x : R} {w : ℕ → R} {M : ℕ}
    (hw : ∀ k, w (k + 2) = x * w (k + 1) - 1 * w k) (hw0 : w M = w 0) (hw1 : w (M + 1) = w 1)
    (n : ℕ) : w (n + M) = w n := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using hw0
  | one => simpa [Nat.add_comm] using hw1
  | more n ih0 ih1 =>
    rw [show n + 2 + M = (n + M) + 2 by omega, hw,
      show n + M + 1 = (n + 1) + M by omega, ih1, ih0, hw]

private lemma lucasU_one_periodic_sub_quadraticChar {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2)
    {x : ZMod p} (hx : x ^ 2 - 4 ≠ 0) (n : ℕ) :
    lucasU x 1 (n + ((p : ℤ) - quadraticChar (ZMod p) (x ^ 2 - 4)).natAbs) = lucasU x 1 n := by
  obtain ⟨hU0, hU1, _, _⟩ := lucasU_and_lucasV_one_period_base hp_odd hx
  exact orderTwo_periodic_of_base (lucasU_add_two x 1) hU0 hU1 n

/-- Periodicity of $n \mapsto V_n(x, 1)$ over $\mathbb{Z}/p\mathbb{Z}$ for an odd prime $p$ when
$x^2 - 4 \ne 0$: $V_{n + (p - \chi_p(x^2 - 4))}(x, 1) = V_n(x, 1)$ for all $n \in \mathbb{N}$. -/
theorem lucasV_one_periodic_sub_quadraticChar {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2)
    {x : ZMod p} (hx : x ^ 2 - 4 ≠ 0) (n : ℕ) :
    lucasV x 1 (n + ((p : ℤ) - quadraticChar (ZMod p) (x ^ 2 - 4)).natAbs) = lucasV x 1 n := by
  obtain ⟨_, _, hV0, hV1⟩ := lucasU_and_lucasV_one_period_base hp_odd hx
  exact orderTwo_periodic_of_base (lucasV_add_two x 1) hV0 hV1 n

private lemma periodic_add_mul_eq {α : Type*} {f : ℕ → α} {M : ℕ}
    (hf : ∀ k, f (k + M) = f k) (r k : ℕ) : f (r + k * M) = f r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, hf, ih]

private lemma periodic_eq_of_modEq {α : Type*} {f : ℕ → α} {M : ℕ}
    (hf : ∀ k, f (k + M) = f k) {n m : ℕ} (hnm : n ≡ m [MOD M]) : f n = f m := by
  have hn : n % M + (n / M) * M = n := by
    rw [Nat.mul_comm, Nat.add_comm]
    exact Nat.div_add_mod n M
  have hm : m % M + (m / M) * M = m := by
    rw [Nat.mul_comm, Nat.add_comm]
    exact Nat.div_add_mod m M
  rw [← hn, ← hm, periodic_add_mul_eq hf, periodic_add_mul_eq hf]
  exact congrArg f hnm

private lemma lucasU_one_eq_of_modEq {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2) {x : ZMod p}
    (hx : x ^ 2 - 4 ≠ 0) {n m : ℕ}
    (hnm : n ≡ m [MOD ((p : ℤ) - quadraticChar (ZMod p) (x ^ 2 - 4)).natAbs]) :
    lucasU x 1 n = lucasU x 1 m :=
  periodic_eq_of_modEq (lucasU_one_periodic_sub_quadraticChar hp_odd hx) hnm

/-- Modular congruence invariance for $V_n(x, 1)$ over $\mathbb{Z}/p\mathbb{Z}$ for an odd prime
$p$ when $x^2 - 4 \ne 0$: if $n \equiv m \pmod{p - \chi_p(x^2 - 4)}$, then
$V_n(x, 1) = V_m(x, 1)$. -/
theorem lucasV_one_eq_of_modEq {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2) {x : ZMod p}
    (hx : x ^ 2 - 4 ≠ 0) {n m : ℕ}
    (hnm : n ≡ m [MOD ((p : ℤ) - quadraticChar (ZMod p) (x ^ 2 - 4)).natAbs]) :
    lucasV x 1 n = lucasV x 1 m :=
  periodic_eq_of_modEq (lucasV_one_periodic_sub_quadraticChar hp_odd hx) hnm

end Periodicity

section FiberBijection

private lemma sq_sub_four_ne_zero_of_mem_legendreFiber {p : ℕ} [Fact p.Prime]
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {x : ZMod p} (hx : x ∈ legendreFiber p ε) :
    x ^ 2 - 4 ≠ 0 := by
  intro h0
  have hq := mem_legendreFiber_iff.mp hx
  rw [h0, quadraticChar_zero] at hq
  rcases hε with rfl | rfl <;> omega

private lemma exists_mul_modEq_one_of_coprime {h M : ℕ} (hM : 2 ≤ M) (hcop : Nat.Coprime h M) :
    ∃ k : ℕ, Nat.Coprime k M ∧ k * h ≡ 1 [MOD M] := by
  have : NeZero M := ⟨by omega⟩
  let u : (ZMod M)ˣ := ZMod.unitOfCoprime h hcop
  let k : ℕ := (u⁻¹ : (ZMod M)ˣ).val.val
  have hk_cast : (k : ZMod M) = ((u⁻¹ : (ZMod M)ˣ) : ZMod M) := ZMod.natCast_zmod_val _
  have hcop_k : Nat.Coprime k M := (ZMod.isUnit_iff_coprime k M).mp (hk_cast ▸ Units.isUnit _)
  have hkh_zmod : ((k * h : ℕ) : ZMod M) = (1 : ZMod M) := by
    rw [Nat.cast_mul, hk_cast]
    have hu_cast : (h : ZMod M) = (u : ZMod M) := (ZMod.coe_unitOfCoprime h hcop).symm
    rw [hu_cast, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  exact ⟨k, hcop_k, (ZMod.natCast_eq_natCast_iff (k * h) 1 M).mp (by simpa using hkh_zmod)⟩

private lemma lucasV_one_comp_eq_of_modEq {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {n a b : ℕ} (hnab : n ≡ a * b [MOD ((p : ℤ) - ε).natAbs])
    {x : ZMod p} (hx : x ∈ legendreFiber p ε) :
    lucasV x 1 n = lucasV (lucasV x 1 b) 1 a := by
  have hx_ne : x ^ 2 - 4 ≠ 0 := sq_sub_four_ne_zero_of_mem_legendreFiber hε hx
  have hchar : quadraticChar (ZMod p) (x ^ 2 - 4) = ε := mem_legendreFiber_iff.mp hx
  have hnab' : n ≡ a * b [MOD ((p : ℤ) - quadraticChar (ZMod p) (x ^ 2 - 4)).natAbs] := by
    simpa [hchar] using hnab
  calc lucasV x 1 n = lucasV x 1 (a * b) := lucasV_one_eq_of_modEq hp_odd hx_ne hnab'
    _ = lucasV (lucasV x 1 b) (1 ^ b) a := lucasV_mul x 1 a b
    _ = lucasV (lucasV x 1 b) 1 a := by rw [one_pow]

/-- Non-vanishing of $U_h(x, 1)$ on the $\varepsilon$-Legendre fiber for an odd prime $p$ when
$\varepsilon \in \{1, -1\}$ and $\gcd(h, p - \varepsilon) = 1$. -/
theorem lucasU_one_ne_zero_of_mem_legendreFiber {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {h : ℕ} (hcop : Nat.Coprime h ((p : ℤ) - ε).natAbs)
    {x : ZMod p} (hx : x ∈ legendreFiber p ε) :
    lucasU x 1 h ≠ 0 := by
  have hx_ne : x ^ 2 - 4 ≠ 0 := sq_sub_four_ne_zero_of_mem_legendreFiber hε hx
  have hchar : quadraticChar (ZMod p) (x ^ 2 - 4) = ε := mem_legendreFiber_iff.mp hx
  obtain ⟨k, _, hkh⟩ := exists_mul_modEq_one_of_coprime (natAbs_sub_ge_two hp_odd hε) hcop
  have hkh' : k * h ≡ 1 [MOD ((p : ℤ) - quadraticChar (ZMod p) (x ^ 2 - 4)).natAbs] := by
    simpa [hchar] using hkh
  intro hU0
  have hdvd : lucasU x 1 h ∣ lucasU x 1 (k * h) :=
    lucasU_dvd_of_dvd x 1 ⟨k, mul_comm k h⟩
  rw [hU0, zero_dvd_iff] at hdvd
  have h1 : lucasU x 1 (k * h) = lucasU x 1 1 := lucasU_one_eq_of_modEq hp_odd hx_ne hkh'
  rw [hdvd, lucasU_one] at h1
  exact zero_ne_one h1

/-- Fiber invariance of `PaperLib.LucasSequence.legendreFiber` for an odd prime $p$: when
$\varepsilon \in \{1, -1\}$ and $\gcd(h, p - \varepsilon) = 1$, $x \in \mathcal{F}_\varepsilon(p)$
implies $V_h(x, 1) \in \mathcal{F}_\varepsilon(p)$. -/
theorem lucasV_one_mem_legendreFiber {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {h : ℕ} (hcop : Nat.Coprime h ((p : ℤ) - ε).natAbs)
    {x : ZMod p} (hx : x ∈ legendreFiber p ε) :
    lucasV x 1 h ∈ legendreFiber p ε := by
  have hU_ne : lucasU x 1 h ≠ 0 := lucasU_one_ne_zero_of_mem_legendreFiber hp_odd hε hcop hx
  have hdisc := lucasV_sq_sub_discriminant_mul_lucasU_sq x 1 h
  have hsub : lucasV x 1 h ^ 2 - 4 = (x ^ 2 - 4) * lucasU x 1 h ^ 2 := by
    linear_combination hdisc
  rw [mem_legendreFiber_iff, hsub, map_mul, mem_legendreFiber_iff.mp hx,
    quadraticChar_sq_one' hU_ne, mul_one]

/-- Fiber bijection theorem for an odd prime $p$: when $\varepsilon \in \{1, -1\}$ and
$\gcd(h, p - \varepsilon) = 1$, $x \mapsto V_h(x, 1)$ restricts to a bijection
$\mathcal{F}_\varepsilon(p) \to \mathcal{F}_\varepsilon(p)$. -/
theorem lucasV_one_bijOn_legendreFiber {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {h : ℕ} (hcop : Nat.Coprime h ((p : ℤ) - ε).natAbs) :
    Set.BijOn (fun x : ZMod p ↦ lucasV x 1 h) (legendreFiber p ε) (legendreFiber p ε) := by
  obtain ⟨k, hcop_k, hkh⟩ := exists_mul_modEq_one_of_coprime (natAbs_sub_ge_two hp_odd hε) hcop
  have hhk : h * k ≡ 1 [MOD ((p : ℤ) - ε).natAbs] := by rwa [mul_comm]
  have hleft : ∀ x ∈ legendreFiber p ε, lucasV (lucasV x 1 h) 1 k = x := fun x hx ↦ by
    rw [← lucasV_one_comp_eq_of_modEq hp_odd hε hkh.symm hx, lucasV_one]
  have hright : ∀ y ∈ legendreFiber p ε, lucasV (lucasV y 1 k) 1 h = y := fun y hy ↦ by
    rw [← lucasV_one_comp_eq_of_modEq hp_odd hε hhk.symm hy, lucasV_one]
  refine ⟨fun x hx ↦ lucasV_one_mem_legendreFiber hp_odd hε hcop hx, ?_, ?_⟩
  · intro x hx y hy hxy
    dsimp only at hxy
    calc x = lucasV (lucasV x 1 h) 1 k := (hleft x hx).symm
      _ = lucasV (lucasV y 1 h) 1 k := by rw [hxy]
      _ = y := hleft y hy
  · intro y hy
    exact ⟨lucasV y 1 k, lucasV_one_mem_legendreFiber hp_odd hε hcop_k hy, hright y hy⟩

/-- Dickson polynomial fiber bijection for an odd prime $p$: when $\varepsilon \in \{1, -1\}$ and
$\gcd(h, p - \varepsilon) = 1$, $x \mapsto D_1(h, 1)(x)$ restricts to a bijection
$\mathcal{F}_\varepsilon(p) \to \mathcal{F}_\varepsilon(p)$. -/
theorem dickson_one_one_bijOn_legendreFiber {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {h : ℕ} (hcop : Nat.Coprime h ((p : ℤ) - ε).natAbs) :
    Set.BijOn (fun x : ZMod p ↦ (Polynomial.dickson 1 (1 : ZMod p) h).eval x)
      (legendreFiber p ε) (legendreFiber p ε) := by
  have hfun : (fun x : ZMod p ↦ (Polynomial.dickson 1 (1 : ZMod p) h).eval x) =
      fun x : ZMod p ↦ lucasV x 1 h := by
    funext x
    exact (lucasV_eq_dickson x 1 h).symm
  rw [hfun]
  exact lucasV_one_bijOn_legendreFiber hp_odd hε hcop

end FiberBijection

section PermutationTheorem

/-- Nöbauer's permutation theorem for $V_h(\cdot, 1)$: for an odd prime $p$ and $h \in \mathbb{N}$,
$x \mapsto V_h(x, 1)$ is bijective on $\mathbb{Z}/p\mathbb{Z}$ if and only if
$\gcd(h, p^2 - 1) = 1$. -/
theorem lucasV_one_bijective_iff_coprime {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2) (h : ℕ) :
    Function.Bijective (fun x : ZMod p ↦ lucasV x 1 h) ↔ Nat.Coprime h (p ^ 2 - 1) := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hp3 : 3 ≤ p := by omega
  have hp2_sub : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    zify [show 1 ≤ p ^ 2 by nlinarith, show 1 ≤ p by omega]
    ring
  constructor
  · intro hbij
    by_contra hncop
    set d := Nat.gcd h (p ^ 2 - 1)
    have hd_ne1 : d ≠ 1 := fun h1 ↦ hncop h1
    let q := d.minFac
    have hq_prime : q.Prime := Nat.minFac_prime hd_ne1
    have hq_dvd_d : q ∣ d := Nat.minFac_dvd d
    have hqh : q ∣ h := dvd_trans hq_dvd_d (Nat.gcd_dvd_left h (p ^ 2 - 1))
    have hqp2 : q ∣ p ^ 2 - 1 := dvd_trans hq_dvd_d (Nat.gcd_dvd_right h (p ^ 2 - 1))
    obtain ⟨m, hm_eq⟩ := hqh
    have h_not_inj : ∃ x : ZMod p, x ≠ 2 ∧ lucasV x 1 q = lucasV 2 1 q := by
      by_cases hq2 : q = 2
      · rw [hq2]
        refine ⟨(-2 : ZMod p), ?_, ?_⟩
        · intro heq
          have h4 : ((4 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -heq
          have hp4 : p ∣ 2 ^ 2 := (ZMod.natCast_eq_zero_iff 4 p).mp h4
          have hp2 : p ∣ 2 := hp_prime.dvd_of_dvd_pow hp4
          exact hp_odd ((Nat.dvd_prime Nat.prime_two).mp hp2 |>.resolve_left hp_prime.ne_one)
        · rw [lucasV_neg_two_one, lucasV_two_one]
          norm_num
      · have hq2le : 2 ≤ q := hq_prime.two_le
        have hq3 : 3 ≤ q := by omega
        have hqp_ne : q ≠ p := by
          intro hqp_eq
          have hqp2' : q ∣ q ^ 2 - 1 := hqp_eq ▸ hqp2
          have hp_sq : q ∣ q ^ 2 := dvd_pow_self q two_ne_zero
          have h1 : q ∣ q ^ 2 - (q ^ 2 - 1) := Nat.dvd_sub hp_sq hqp2'
          have hq2ge : 9 ≤ q ^ 2 := by nlinarith
          rw [Nat.sub_sub_self (by omega)] at h1
          exact hq_prime.not_dvd_one h1
        have hndvd_pq : ¬ p ∣ q := fun hpq ↦ hqp_ne ((Nat.dvd_prime hq_prime).mp hpq |>.resolve_left
          hp_prime.ne_one).symm
        let Ω := AlgebraicClosure (ZMod p)
        let f : ZMod p →+* Ω := algebraMap (ZMod p) Ω
        have hq_ne0_Ω : (q : Ω) ≠ 0 := by
          intro hq0
          exact hndvd_pq ((CharP.cast_eq_zero_iff Ω p q).mp hq0)
        let g : Ω[X] := ∑ i ∈ Finset.range q, Polynomial.X ^ i
        have hg_coeff1 : g.coeff 1 = 1 := by
          simp [g, Polynomial.coeff_X_pow, show 1 < q by omega]
        have hg_deg : g.degree ≠ 0 := by
          intro h0
          have hnat : g.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
          have hcoeff := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < 1)
          rw [hg_coeff1] at hcoeff
          exact one_ne_zero hcoeff
        have hg_eval : ∀ z : Ω, g.eval z = ∑ i ∈ Finset.range q, z ^ i := fun z ↦ by
          dsimp [g]
          simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X] using
            map_sum (Polynomial.evalRingHom z) (fun i ↦ Polynomial.X ^ i) (Finset.range q)
        obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root g hg_deg
        have hζ_ne1 : ζ ≠ 1 := by
          rintro rfl
          have heval1 : g.eval 1 = (q : Ω) := by
            rw [hg_eval]
            simp
          rw [Polynomial.IsRoot, heval1] at hζ
          exact hq_ne0_Ω hζ
        have hζ_pow_q : ζ ^ q = 1 := by
          have hgeom : (ζ - 1) * g.eval ζ = ζ ^ q - 1 := by
            rw [hg_eval, mul_comm, geom_sum_mul]
          rw [Polynomial.IsRoot.def.mp hζ, mul_zero, eq_comm, sub_eq_zero] at hgeom
          exact hgeom
        have hζ0 : ζ ≠ 0 := by
          rintro rfl
          rw [zero_pow (by omega)] at hζ_pow_q
          exact zero_ne_one hζ_pow_q
        let y : Ω := ζ + ζ⁻¹
        have hy_pow : y ^ p = y := by
          have hpow_add : y ^ p = ζ ^ p + (ζ⁻¹) ^ p := add_pow_char ζ ζ⁻¹ p
          rw [hp2_sub] at hqp2
          rcases hq_prime.dvd_mul.mp hqp2 with hq_sub | hq_add
          · obtain ⟨c, hc⟩ := hq_sub
            have hζp1 : ζ ^ (p - 1) = 1 := by rw [hc, pow_mul, hζ_pow_q, one_pow]
            have hζp : ζ ^ p = ζ := by
              calc ζ ^ p = ζ ^ ((p - 1) + 1) := by congr 1; omega
                _ = ζ ^ (p - 1) * ζ := pow_succ ζ (p - 1)
                _ = ζ := by rw [hζp1, one_mul]
            rw [hpow_add, inv_pow, hζp]
          · obtain ⟨c, hc⟩ := hq_add
            have hζp1 : ζ ^ (p + 1) = 1 := by rw [hc, pow_mul, hζ_pow_q, one_pow]
            have hζp : ζ ^ p = ζ⁻¹ := by
              apply mul_right_cancel₀ hζ0
              rw [← pow_succ, hζp1, inv_mul_cancel₀ hζ0]
            rw [hpow_add, inv_pow, hζp, inv_inv, add_comm]
        have hy_bot : y ∈ (⊥ : Subfield Ω) := (Subfield.mem_bot_iff_pow_eq_self Ω p).mpr hy_pow
        obtain ⟨n, hn⟩ := (mem_bot_iff_intCast p Ω).mp hy_bot
        let x : ZMod p := (n : ZMod p)
        have hfx : f x = y := by
          simp [x, f, map_intCast, hn]
        refine ⟨x, ?_, ?_⟩
        · intro hx2
          have hy2 : y = 2 := by
            rw [← hfx, hx2, map_ofNat]
          have hsq0 : (ζ - 1) ^ 2 = 0 := by
            calc (ζ - 1) ^ 2 = ζ * (ζ + ζ⁻¹ - 2) := by
                  field_simp [hζ0]
                  ring
              _ = ζ * (y - 2) := rfl
              _ = 0 := by rw [hy2, sub_self, mul_zero]
          exact hζ_ne1 (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
        · apply RingHom.injective f
          rw [map_lucasV, map_one, hfx, lucasV_two_one, map_ofNat]
          calc lucasV y 1 q = lucasV (ζ + ζ⁻¹) (ζ * ζ⁻¹) q := by
                rw [mul_inv_cancel₀ hζ0]
            _ = ζ ^ q + (ζ⁻¹) ^ q := lucasV_eq_add_pow ζ ζ⁻¹ q
            _ = 1 + 1 := by rw [inv_pow, hζ_pow_q, inv_one]
            _ = 2 := by norm_num
    obtain ⟨x, hx_ne, hx_eq⟩ := h_not_inj
    have hcomp : lucasV x 1 h = lucasV 2 1 h := by
      calc lucasV x 1 h = lucasV x 1 (m * q) := by rw [hm_eq, mul_comm]
        _ = lucasV (lucasV x 1 q) (1 ^ q) m := lucasV_mul x 1 m q
        _ = lucasV (lucasV 2 1 q) (1 ^ q) m := by rw [hx_eq]
        _ = lucasV 2 1 (m * q) := (lucasV_mul 2 1 m q).symm
        _ = lucasV 2 1 h := by rw [hm_eq, mul_comm]
    exact hx_ne (hbij.injective hcomp)
  · intro hcop
    rw [hp2_sub] at hcop
    have hcop_sub : Nat.Coprime h ((p : ℤ) - 1).natAbs := by
      have h1 : ((p : ℤ) - 1).natAbs = p - 1 := by omega
      rw [h1]
      exact hcop.coprime_dvd_right (dvd_mul_right _ _)
    have hcop_add : Nat.Coprime h ((p : ℤ) - (-1)).natAbs := by
      have h1 : ((p : ℤ) - (-1)).natAbs = p + 1 := by omega
      rw [h1]
      exact hcop.coprime_dvd_right (dvd_mul_left _ _)
    have hodd_h : Odd h := by
      have h2dvd : 2 ∣ p - 1 := even_iff_two_dvd.mp (Nat.Prime.even_sub_one hp_prime hp_odd)
      have hcop2 : Nat.Coprime h 2 :=
        hcop.coprime_dvd_right (dvd_trans h2dvd (dvd_mul_right _ _))
      exact Nat.odd_iff.mpr (Nat.Coprime.symm hcop2 |> fun hc ↦ by
        by_contra hev
        have h2h : 2 ∣ h := by omega
        exact Nat.Prime.not_dvd_one Nat.prime_two (hc.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h2h))
    refine Finite.surjective_iff_bijective.mp fun y ↦ ?_
    rcases eq_or_ne (y ^ 2 - 4) 0 with hy0 | hy_ne
    · have hfac : (y - 2) * (y + 2) = 0 := by linear_combination hy0
      rcases mul_eq_zero.mp hfac with hy2 | hy2
      · refine ⟨2, ?_⟩
        rw [lucasV_two_one]
        exact (sub_eq_zero.mp hy2).symm
      · refine ⟨-2, ?_⟩
        rw [lucasV_neg_two_one, hodd_h.neg_one_pow]
        linear_combination -hy2
    · rcases quadraticChar_dichotomy hy_ne with h1 | hm1
      · have hy_mem : y ∈ legendreFiber p 1 := mem_legendreFiber_iff.mpr h1
        obtain ⟨x, _, hx_eq⟩ :=
          (lucasV_one_bijOn_legendreFiber hp_odd (Or.inl rfl) hcop_sub).surjOn hy_mem
        exact ⟨x, hx_eq⟩
      · have hy_mem : y ∈ legendreFiber p (-1) := mem_legendreFiber_iff.mpr hm1
        obtain ⟨x, _, hx_eq⟩ :=
          (lucasV_one_bijOn_legendreFiber hp_odd (Or.inr rfl) hcop_add).surjOn hy_mem
        exact ⟨x, hx_eq⟩

/-- Nöbauer's permutation theorem for $D_1(h, 1)$: for an odd prime $p$ and $h \in \mathbb{N}$,
$x \mapsto D_1(h, 1)(x)$ is bijective on $\mathbb{Z}/p\mathbb{Z}$ if and only if
$\gcd(h, p^2 - 1) = 1$. -/
theorem dickson_one_one_bijective_iff_coprime {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2) (h : ℕ) :
    Function.Bijective (fun x : ZMod p ↦ (Polynomial.dickson 1 (1 : ZMod p) h).eval x) ↔
      Nat.Coprime h (p ^ 2 - 1) := by
  have hfun : (fun x : ZMod p ↦ (Polynomial.dickson 1 (1 : ZMod p) h).eval x) =
      fun x : ZMod p ↦ lucasV x 1 h := by
    funext x
    exact (lucasV_eq_dickson x 1 h).symm
  rw [hfun]
  exact lucasV_one_bijective_iff_coprime hp_odd h

end PermutationTheorem

section GcdReduction

private lemma mem_legendreFiber_of_lucasV_one_eq {p : ℕ} [Fact p.Prime]
    {C : ZMod p} (hC : C ^ 2 - 4 ≠ 0) {k : ℕ} {x : ZMod p} (hx : lucasV x 1 k = C) :
    x ∈ legendreFiber p (quadraticChar (ZMod p) (C ^ 2 - 4)) := by
  have hdisc := lucasV_sq_sub_discriminant_mul_lucasU_sq x 1 k
  rw [hx] at hdisc
  have hsub : C ^ 2 - 4 = (x ^ 2 - 4) * lucasU x 1 k ^ 2 := by
    linear_combination hdisc
  have hU_ne : lucasU x 1 k ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, mul_zero] at hsub
    exact hC hsub
  rw [mem_legendreFiber_iff, hsub, map_mul, quadraticChar_sq_one' hU_ne, mul_one]

/-- Greatest-common-divisor degree reduction for $V_n(\cdot, 1)$ over $\mathbb{Z}/p\mathbb{Z}$:
for an odd prime $p$ and $C \in \mathbb{Z}/p\mathbb{Z}$ with $C^2 - 4 \ne 0$, $V_n(x, 1) = C$ has
a solution in $\mathbb{Z}/p\mathbb{Z}$ if and only if
$V_{\gcd(n, p - \chi_p(C^2 - 4))}(x, 1) = C$ has a solution in $\mathbb{Z}/p\mathbb{Z}$. -/
theorem exists_lucasV_one_eq_iff_gcd {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2)
    {C : ZMod p} (hC : C ^ 2 - 4 ≠ 0) (n : ℕ) :
    (∃ x : ZMod p, lucasV x 1 n = C) ↔
      (∃ x : ZMod p,
        lucasV x 1 (Nat.gcd n ((p : ℤ) - quadraticChar (ZMod p) (C ^ 2 - 4)).natAbs) = C) := by
  set ε := quadraticChar (ZMod p) (C ^ 2 - 4)
  have hε : ε = 1 ∨ ε = -1 := quadraticChar_dichotomy hC
  set M := ((p : ℤ) - ε).natAbs
  have hM2 : 2 ≤ M := natAbs_sub_ge_two hp_odd hε
  set d := Nat.gcd n M
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left n M
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_right n M
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right n (by omega)
  have hb_ne0 : b ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hb
    omega
  have hcop_ab : Nat.Coprime a b := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    have hd_dvd : d * Nat.gcd a b ∣ d := by
      apply Nat.dvd_gcd
      · rw [ha]
        exact mul_dvd_mul_left d (Nat.gcd_dvd_left a b)
      · rw [hb]
        exact mul_dvd_mul_left d (Nat.gcd_dvd_right a b)
    have hle : d * Nat.gcd a b ≤ d := Nat.le_of_dvd hd_pos hd_dvd
    have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_right a (Nat.pos_of_ne_zero hb_ne0)
    nlinarith
  let t : ℕ := ∏ q ∈ M.primeFactors.filter (fun q ↦ ¬ q ∣ a), q
  let h : ℕ := a + b * t
  have hdh_mod : d * h ≡ n [MOD M] := by
    have hdh_eq : d * h = n + M * t := by
      dsimp [h]
      calc d * (a + b * t) = d * a + d * b * t := by ring
        _ = n + M * t := by rw [← ha, ← hb]
    rw [hdh_eq, Nat.ModEq, Nat.add_mul_mod_self_left]
  have hcop_h : Nat.Coprime h M := by
    by_contra hncop
    set g := Nat.gcd h M
    have hg_ne1 : g ≠ 1 := fun h1 ↦ hncop h1
    let q := g.minFac
    have hq_prime : q.Prime := Nat.minFac_prime hg_ne1
    have hq_dvd_g : q ∣ g := Nat.minFac_dvd g
    have hqh : q ∣ h := dvd_trans hq_dvd_g (Nat.gcd_dvd_left h M)
    have hqM : q ∣ M := dvd_trans hq_dvd_g (Nat.gcd_dvd_right h M)
    have hq_pf : q ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hqM, by omega⟩
    by_cases hqb : q ∣ b
    · have hna : ¬ q ∣ a := fun hqa ↦
        hq_prime.not_dvd_one (hcop_ab.gcd_eq_one ▸ Nat.dvd_gcd hqa hqb)
      have hq_bt : q ∣ b * t := dvd_mul_of_dvd_left hqb t
      have hqa : q ∣ a := (Nat.dvd_add_left hq_bt).mp hqh
      exact hna hqa
    · by_cases hqa : q ∣ a
      · have hq_bt : q ∣ b * t := (Nat.dvd_add_right hqa).mp hqh
        have hqt : q ∣ t := (hq_prime.dvd_mul.mp hq_bt).resolve_left hqb
        obtain ⟨r, hr_mem, hqr⟩ :=
          (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hq_prime) (fun r : ℕ ↦ r)).mp hqt
        have hr_filt := Finset.mem_filter.mp hr_mem
        have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_filt.1
        have hqr_eq : q = r := (Nat.dvd_prime hr_prime).mp hqr |>.resolve_left hq_prime.ne_one
        exact hr_filt.2 (hqr_eq ▸ hqa)
      · have hq_filt : q ∈ M.primeFactors.filter (fun q ↦ ¬ q ∣ a) :=
          Finset.mem_filter.mpr ⟨hq_pf, hqa⟩
        have hqt : q ∣ t := Finset.dvd_prod_of_mem (fun r : ℕ ↦ r) hq_filt
        have hq_bt : q ∣ b * t := dvd_mul_of_dvd_right hqt b
        have hqa' : q ∣ a := (Nat.dvd_add_left hq_bt).mp hqh
        exact hqa hqa'
  have hcomp : ∀ x ∈ legendreFiber p ε, lucasV x 1 n = lucasV (lucasV x 1 h) 1 d :=
    fun x hx ↦ lucasV_one_comp_eq_of_modEq hp_odd hε hdh_mod.symm hx
  constructor
  · rintro ⟨x, hx⟩
    have hx_mem : x ∈ legendreFiber p ε := mem_legendreFiber_of_lucasV_one_eq hC hx
    refine ⟨lucasV x 1 h, ?_⟩
    rw [← hcomp x hx_mem, hx]
  · rintro ⟨y, hy⟩
    have hy_mem : y ∈ legendreFiber p ε := mem_legendreFiber_of_lucasV_one_eq hC hy
    obtain ⟨x, hx_mem, hxy⟩ :=
      (lucasV_one_bijOn_legendreFiber hp_odd hε hcop_h).surjOn hy_mem
    dsimp only at hxy
    refine ⟨x, ?_⟩
    rw [hcomp x hx_mem, hxy, hy]

/-- Greatest-common-divisor degree reduction for $D_1(n, 1)$ over $\mathbb{Z}/p\mathbb{Z}$:
for an odd prime $p$ and $C \in \mathbb{Z}/p\mathbb{Z}$ with $C^2 - 4 \ne 0$, $D_1(n, 1)(x) = C$
has a solution in $\mathbb{Z}/p\mathbb{Z}$ if and only if
$D_1(\gcd(n, p - \chi_p(C^2 - 4)), 1)(x) = C$ has a solution in $\mathbb{Z}/p\mathbb{Z}$. -/
theorem exists_dickson_one_one_eq_iff_gcd {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2)
    {C : ZMod p} (hC : C ^ 2 - 4 ≠ 0) (n : ℕ) :
    (∃ x : ZMod p, (Polynomial.dickson 1 (1 : ZMod p) n).eval x = C) ↔
      (∃ x : ZMod p, (Polynomial.dickson 1 (1 : ZMod p)
        (Nat.gcd n ((p : ℤ) - quadraticChar (ZMod p) (C ^ 2 - 4)).natAbs)).eval x = C) := by
  simpa only [← lucasV_eq_dickson] using exists_lucasV_one_eq_iff_gcd hp_odd hC n

/-- Integer congruence version of greatest-common-divisor degree reduction: for an odd prime $p$
and $C \in \mathbb{Z}$ with $p \nmid C^2 - 4$, $D_1(n, 1)(x) \equiv C \pmod{p}$ is solvable in
$x \in \mathbb{Z}$ if and only if $D_1(\gcd(n, p - \chi_p(C^2 - 4)), 1)(x) \equiv C \pmod{p}$ is
solvable in $x \in \mathbb{Z}$. -/
theorem exists_int_dickson_one_one_zmod_eq_iff_gcd {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2)
    {C : ℤ} (hC : ¬ (p : ℤ) ∣ C ^ 2 - 4) (n : ℕ) :
    (∃ x : ℤ, (((Polynomial.dickson 1 (1 : ℤ) n).eval x : ℤ) : ZMod p) = (C : ZMod p)) ↔
      (∃ x : ℤ, (((Polynomial.dickson 1 (1 : ℤ)
        (Nat.gcd n ((p : ℤ) - quadraticChar (ZMod p) ((C : ZMod p) ^ 2 - 4)).natAbs)).eval
          x : ℤ) : ZMod p) = (C : ZMod p)) := by
  have hC_zmod : (C : ZMod p) ^ 2 - 4 ≠ 0 := by
    intro h0
    apply hC
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact h0
  have hcast : ∀ k : ℕ,
      (∃ x : ℤ, (((Polynomial.dickson 1 (1 : ℤ) k).eval x : ℤ) : ZMod p) = (C : ZMod p)) ↔
        (∃ x : ZMod p, (Polynomial.dickson 1 (1 : ZMod p) k).eval x = (C : ZMod p)) := by
    intro k
    have heval : ∀ x : ℤ,
        (((Polynomial.dickson 1 (1 : ℤ) k).eval x : ℤ) : ZMod p) =
          (Polynomial.dickson 1 (1 : ZMod p) k).eval (x : ZMod p) := by
      intro x
      rw [← lucasV_eq_dickson]
      change (Int.castRingHom (ZMod p)) (lucasV x 1 k) = _
      rw [map_lucasV, map_one, lucasV_eq_dickson]
      rfl
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨(x : ZMod p), heval x ▸ hx⟩
    · rintro ⟨x, hx⟩
      obtain ⟨y, rfl⟩ := ZMod.intCast_surjective x
      exact ⟨y, (heval y).symm ▸ hx⟩
  rw [hcast n, hcast _]
  exact exists_dickson_one_one_eq_iff_gcd hp_odd hC_zmod n

end GcdReduction

section Witnesses

/-- Sharpness witness for `PaperLib.LucasSequence.dickson_one_one_bijective_iff_coprime`: at
$p = 5$ and $h = 3$, $\gcd(3, 5 - 1) = 1$ holds, yet $x \mapsto D_1(3, 1)(x)$ is not a bijection
on $\mathbb{Z}/5\mathbb{Z}$. -/
theorem not_bijective_dickson_one_one_five_three :
    ¬ Function.Bijective (fun x : ZMod 5 ↦ (Polynomial.dickson 1 (1 : ZMod 5) 3).eval x) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact mt (dickson_one_one_bijective_iff_coprime (p := 5) (by decide) 3).mp (by decide)

/-- Sharpness witness for $x^2 - 4 \ne 0$ in
`PaperLib.LucasSequence.lucasV_one_periodic_sub_quadraticChar`: at $p = 5$ and $x = -2$ (where
$\chi_5(x^2 - 4) = 0$), $V_5(-2, 1) \ne V_0(-2, 1)$ in $\mathbb{Z}/5\mathbb{Z}$. -/
theorem lucasV_neg_two_one_five_ne :
    lucasV (-2 : ZMod 5) 1 5 ≠ lucasV (-2 : ZMod 5) 1 0 := by
  rw [lucasV_neg_two_one, lucasV_neg_two_one]
  decide

end Witnesses

end PaperLib.LucasSequence
