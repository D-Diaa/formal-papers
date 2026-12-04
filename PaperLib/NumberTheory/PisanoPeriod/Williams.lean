module

public import PaperLib.NumberTheory.PisanoPeriod.PrimePower
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Williams' Prime Classification, Dyadic $K$-Periods, Carmichael's $\Lambda$, and the $6 m$ Bound

This module develops Williams' prime classification and congruences for Horadam and $K$-Fibonacci
sequences, explicit dyadic period formulas and universal evenness for `m ≥ 3`, Carmichael's
universal period-multiple function `carmichaelLambda`, and the sharp linear period bound
`pisanoPeriod K 1 m ≤ 6 * m`:

1. **Prime `p = 2`**: exact formulas for `pisanoRank a b 2` and `pisanoPeriod a b 2` according to
   the parity of `a` whenever `Nat.Coprime b.natAbs 2`.
2. **Williams' prime classification at odd primes `p ≠ 2`**: using `QuadraticAlgebra (ZMod p) Δ 0`,
   proves the universal congruence `(horadam 0 1 a b p : ZMod p) = (legendreSym p Δ : ZMod p)` for
   `Δ = a ^ 2 + 4 * b`, together with exact divisibility and matrix-power laws in all three
   Legendre cases (`legendreSym p Δ = 1`, `-1`, `0`) and specialization to `Nat.fib` and `kFib`.
3. **Dyadic $K$-Fibonacci periods and universal evenness**: exact evaluations of
   `pisanoPeriod K 1 4`, `pisanoRank K 1 4`, and `pisanoOrder K 1 4` by `v₂(K)`, dyadic
   divisibility `pisanoPeriod K 1 (2 ^ e) ∣ 2 ^ e` (`Even K`) and `∣ 3 * 2 ^ (e - 1)` (`Odd K`),
   and universal evenness `3 ≤ m → Even (pisanoPeriod K 1 m)`.
4. **Carmichael's universal period multiple `carmichaelLambda`**: explicit prime-power and LCM
   upper multiples dividing zero-free periods (`pisanoPeriod a b m ∣ carmichaelLambda a b m`).
5. **Sharp linear bound `pisanoPeriod K 1 m ≤ 6 * m`**: proved for all `K : ℤ` and `m : ℕ`, with
   sharpness equality realized at `K = 1` and `m = 2 * 5 ^ e` (`e ≥ 1`).

## Main declarations

* `LinearRecurrence.pisanoRank_two_of_even`, `LinearRecurrence.pisanoPeriod_two_of_even`,
  `LinearRecurrence.pisanoRank_two_of_odd`, `LinearRecurrence.pisanoPeriod_two_of_odd`:
  classification at `p = 2`.
* `LinearRecurrence.horadam_prime_eq_legendreSym`,
  `LinearRecurrence.abFibMatrix_pow_sub_one_of_legendreSym_eq_one`,
  `LinearRecurrence.pisanoPeriod_dvd_sub_one_of_legendreSym_eq_one`,
  `LinearRecurrence.pisanoRank_dvd_sub_one_of_legendreSym_eq_one`,
  `LinearRecurrence.abFibMatrix_pow_add_one_of_legendreSym_eq_neg_one`,
  `LinearRecurrence.pisanoRank_dvd_add_one_of_legendreSym_eq_neg_one`,
  `LinearRecurrence.pisanoPeriod_dvd_orderOf_mul_add_one_of_legendreSym_eq_neg_one`,
  `LinearRecurrence.pisanoPeriod_dvd_sq_sub_one_of_legendreSym_eq_neg_one`,
  `LinearRecurrence.pisanoPeriod_kFib_dvd_two_mul_add_one_of_legendreSym_eq_neg_one`,
  `LinearRecurrence.horadam_zmod_eq_mul_div_two_of_dvd_disc`,
  `LinearRecurrence.pisanoRank_eq_self_of_dvd_disc`,
  `LinearRecurrence.pisanoPeriod_eq_mul_orderOf_of_dvd_disc`,
  `LinearRecurrence.pisanoPeriod_dvd_mul_sub_one_of_dvd_disc`,
  `LinearRecurrence.pisanoPeriod_kFib_eq_four_mul_of_dvd_disc`,
  `LinearRecurrence.fib_prime_eq_legendreSym`,
  `LinearRecurrence.pisanoRank_fib_dvd_sub_legendreSym`: Williams' odd-prime theory.
* `LinearRecurrence.pisanoPeriod_kFib_four_of_four_dvd`,
  `LinearRecurrence.pisanoPeriod_kFib_four_of_two_dvd_not_four_dvd`,
  `LinearRecurrence.pisanoPeriod_kFib_four_of_not_two_dvd`,
  `LinearRecurrence.pisanoPeriod_kFib_two_pow_dvd_of_even`,
  `LinearRecurrence.pisanoPeriod_kFib_two_pow_dvd_of_odd`,
  `LinearRecurrence.even_pisanoPeriod_kFib_odd_prime`,
  `LinearRecurrence.even_pisanoPeriod_kFib`: dyadic periods and universal evenness.
* `LinearRecurrence.carmichaelPrimePow`, `LinearRecurrence.carmichaelLambda`,
  `LinearRecurrence.pisanoPeriod_dvd_carmichaelPrimePow`,
  `LinearRecurrence.pisanoPeriod_dvd_carmichaelLambda`: Carmichael's universal period multiple.
* `LinearRecurrence.pisanoPeriod_kFib_le_six_mul`,
  `LinearRecurrence.pisanoPeriod_kFib_one_five_pow`,
  `LinearRecurrence.pisanoPeriod_kFib_one_two_mul_five_pow`: the sharp `6 * m` linear bound.
* `LinearRecurrence.pisano_williams_witnesses`,
  `LinearRecurrence.pisano_kFib_dyadic_evenness_witnesses`,
  `LinearRecurrence.pisano_kFib_six_mul_sharpness_witness`: concrete examples and sharpness cases.
-/

public section

namespace LinearRecurrence
open PaperLib.LinearRecurrence

private lemma intCast_horadam_eq (a b : ℤ) (m n : ℕ) :
    ((horadam (0 : ℤ) 1 a b n : ℤ) : ZMod m) = (horadam (0 : ℤ) 1 a b n : ZMod m) := by
  simpa using horadam_map (Int.castRingHom (ZMod m)) (0 : ℤ) 1 a b n

private lemma horadam_zmod_eq_of_eq {a₁ b₁ a₂ b₂ : ℤ} {m : ℕ}
    (ha : (a₁ : ZMod m) = (a₂ : ZMod m)) (hb : (b₁ : ZMod m) = (b₂ : ZMod m)) (n : ℕ) :
    ((horadam (0 : ℤ) 1 a₁ b₁ n : ℤ) : ZMod m) =
      ((horadam (0 : ℤ) 1 a₂ b₂ n : ℤ) : ZMod m) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [horadam_add_two, horadam_add_two]
    push_cast
    rw [ha, hb, ih0, ih1]

private lemma horadam_zmod_eq_of_eq' {a₁ b₁ a₂ b₂ : ℤ} {m : ℕ}
    (ha : (a₁ : ZMod m) = (a₂ : ZMod m)) (hb : (b₁ : ZMod m) = (b₂ : ZMod m)) (n : ℕ) :
    (horadam (0 : ℤ) 1 a₁ b₁ n : ZMod m) = (horadam (0 : ℤ) 1 a₂ b₂ n : ZMod m) := by
  rw [← intCast_horadam_eq, ← intCast_horadam_eq]
  exact horadam_zmod_eq_of_eq ha hb n

private lemma abFibMatrix_zmod_eq_of_eq {a₁ b₁ a₂ b₂ : ℤ} {m : ℕ}
    (ha : (a₁ : ZMod m) = (a₂ : ZMod m)) (hb : (b₁ : ZMod m) = (b₂ : ZMod m)) :
    abFibMatrix (a₁ : ZMod m) (b₁ : ZMod m) = abFibMatrix (a₂ : ZMod m) (b₂ : ZMod m) := by
  rw [ha, hb]

/-! ### Prime `p = 2` classification -/

section PrimeTwo

private lemma intCast_zmod_two_of_coprime {b : ℤ} (hb : Nat.Coprime b.natAbs 2) :
    (b : ZMod 2) = ((1 : ℤ) : ZMod 2) := by
  have hb_odd : ¬ 2 ∣ b.natAbs := fun h ↦
    (by decide : ¬ (2 : ℕ) ∣ 1) (hb ▸ Nat.dvd_gcd h dvd_rfl)
  have hne0 : (b : ZMod 2) ≠ 0 := fun h ↦ hb_odd <| by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    exact Int.natCast_dvd.mp h
  have hlt : (b : ZMod 2).val < 2 := ZMod.val_lt _
  rcases (by omega : (b : ZMod 2).val = 0 ∨ (b : ZMod 2).val = 1) with hv | hv
  · exact absurd (by rw [← ZMod.natCast_zmod_val (b : ZMod 2), hv, Nat.cast_zero]) hne0
  · rw [← ZMod.natCast_zmod_val (b : ZMod 2), hv]; rfl

private lemma intCast_zmod_two_of_even {a : ℤ} (ha : Even a) :
    (a : ZMod 2) = ((0 : ℤ) : ZMod 2) := by
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mpr (even_iff_two_dvd.mp ha)

private lemma intCast_zmod_two_of_odd {a : ℤ} (ha : Odd a) :
    (a : ZMod 2) = ((1 : ℤ) : ZMod 2) := by
  obtain ⟨k, rfl⟩ := ha
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul, zero_add]

/-- At `p = 2` with `Nat.Coprime b.natAbs 2` and `Even a`, `pisanoRank a b 2 = 2`. -/
theorem pisanoRank_two_of_even {a b : ℤ} (hb : Nat.Coprime b.natAbs 2) (ha : Even a) :
    pisanoRank a b 2 = 2 := by
  have ha0 := intCast_zmod_two_of_even ha
  have hb1 := intCast_zmod_two_of_coprime hb
  have h1 : (horadam (0 : ℤ) 1 a b 1 : ZMod 2) ≠ 0 := by
    rw [← intCast_horadam_eq, horadam_one]; decide
  have h2 : (horadam (0 : ℤ) 1 a b 2 : ZMod 2) = 0 := by
    rw [horadam_zmod_eq_of_eq' ha0 hb1]; decide
  have hle := pisanoRank_le_of_eq_zero (by decide) hb (by decide) h2
  have hpos := pisanoRank_pos (a := a) (by decide : 1 ≤ 2) hb
  have hr := horadam_pisanoRank_zmod (a := a) (b := b) (by decide) hb
  rcases (by omega : pisanoRank a b 2 = 1 ∨ pisanoRank a b 2 = 2) with h | h
  · rw [h] at hr; exact absurd hr h1
  · exact h

/-- At `p = 2` with `Nat.Coprime b.natAbs 2` and `Even a`, `pisanoPeriod a b 2 = 2`. -/
theorem pisanoPeriod_two_of_even {a b : ℤ} (hb : Nat.Coprime b.natAbs 2) (ha : Even a) :
    pisanoPeriod a b 2 = 2 := by
  have ha0 := intCast_zmod_two_of_even ha
  have hb1 := intCast_zmod_two_of_coprime hb
  have hmat2 : abFibMatrix (a : ZMod 2) (b : ZMod 2) ^ 2 = 1 := by
    rw [abFibMatrix_zmod_eq_of_eq ha0 hb1]; decide
  have hmat1 : abFibMatrix (a : ZMod 2) (b : ZMod 2) ^ 1 ≠ 1 := by
    rw [abFibMatrix_zmod_eq_of_eq ha0 hb1]; decide
  have hdvd := (abFibMatrix_pow_eq_one_iff (by decide : 1 ≤ 2) hb 2).mp hmat2
  have hpos := pisanoPeriod_pos (a := a) (by decide : 1 ≤ 2) hb
  have hle := Nat.le_of_dvd (by decide) hdvd
  have hp := abFibMatrix_pow_pisanoPeriod a b 2
  rcases (by omega : pisanoPeriod a b 2 = 1 ∨ pisanoPeriod a b 2 = 2) with h | h
  · rw [h] at hp; exact absurd hp hmat1
  · exact h

/-- At `p = 2` with `Nat.Coprime b.natAbs 2` and `Odd a`, `pisanoRank a b 2 = 3`. -/
theorem pisanoRank_two_of_odd {a b : ℤ} (hb : Nat.Coprime b.natAbs 2) (ha : Odd a) :
    pisanoRank a b 2 = 3 := by
  have ha1 := intCast_zmod_two_of_odd ha
  have hb1 := intCast_zmod_two_of_coprime hb
  have h1 : (horadam (0 : ℤ) 1 a b 1 : ZMod 2) ≠ 0 := by rw [horadam_zmod_eq_of_eq' ha1 hb1]; decide
  have h2 : (horadam (0 : ℤ) 1 a b 2 : ZMod 2) ≠ 0 := by rw [horadam_zmod_eq_of_eq' ha1 hb1]; decide
  have h3 : (horadam (0 : ℤ) 1 a b 3 : ZMod 2) = 0 := by rw [horadam_zmod_eq_of_eq' ha1 hb1]; decide
  have hle := pisanoRank_le_of_eq_zero (by decide) hb (by decide) h3
  have hpos := pisanoRank_pos (a := a) (by decide : 1 ≤ 2) hb
  have hr := horadam_pisanoRank_zmod (a := a) (b := b) (by decide) hb
  rcases (by omega : pisanoRank a b 2 = 1 ∨ pisanoRank a b 2 = 2 ∨ pisanoRank a b 2 = 3) with
    h | h | h
  · rw [h] at hr; exact absurd hr h1
  · rw [h] at hr; exact absurd hr h2
  · exact h

/-- At `p = 2` with `Nat.Coprime b.natAbs 2` and `Odd a`, `pisanoPeriod a b 2 = 3`. -/
theorem pisanoPeriod_two_of_odd {a b : ℤ} (hb : Nat.Coprime b.natAbs 2) (ha : Odd a) :
    pisanoPeriod a b 2 = 3 := by
  have ha1 := intCast_zmod_two_of_odd ha
  have hb1 := intCast_zmod_two_of_coprime hb
  have hmat3 : abFibMatrix (a : ZMod 2) (b : ZMod 2) ^ 3 = 1 := by
    rw [abFibMatrix_zmod_eq_of_eq ha1 hb1]; decide
  have hmat1 : abFibMatrix (a : ZMod 2) (b : ZMod 2) ^ 1 ≠ 1 := by
    rw [abFibMatrix_zmod_eq_of_eq ha1 hb1]; decide
  have hdvd := (abFibMatrix_pow_eq_one_iff (by decide : 1 ≤ 2) hb 3).mp hmat3
  have hp := abFibMatrix_pow_pisanoPeriod a b 2
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd with h | h
  · rw [h] at hp; exact absurd hp hmat1
  · exact h

end PrimeTwo

/-! ### Williams' odd-prime classification and congruences -/

section OddPrimeWilliams

private abbrev QuadMod (p : ℕ) (Δ : ℤ) := QuadraticAlgebra (ZMod p) (Δ : ZMod p) 0

private lemma quadMod_charP_add_pow {p : ℕ} [Fact p.Prime] {Δ : ℤ} (x y : QuadMod p Δ) :
    (x + y) ^ p = x ^ p + y ^ p := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq (Fact.out : p.Prime) x y
  have hp0 : (p : QuadMod p Δ) = 0 := by ext <;> simp
  rw [hr, hp0, zero_mul, zero_mul, zero_mul, add_zero]

private lemma quadMod_charP_sub_pow {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {Δ : ℤ}
    (x y : QuadMod p Δ) : (x - y) ^ p = x ^ p - y ^ p := by
  have hodd : Odd p := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2 |> Nat.odd_iff.mpr
  rw [sub_eq_add_neg, quadMod_charP_add_pow, hodd.neg_pow, ← sub_eq_add_neg]

private lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := by
    simpa using Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by
      simpa using h))
  exact hp2 (((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left (Fact.out : p.Prime).ne_one)

private lemma two_mul_inv_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 :=
  mul_inv_cancel₀ (two_ne_zero_zmod hp2)

private lemma quadMod_re_pow {p : ℕ} {Δ : ℤ} (r : ZMod p) (k : ℕ) :
    (⟨r, 0⟩ : QuadMod p Δ) ^ k = ⟨r ^ k, 0⟩ := by
  induction k with
  | zero =>
    ext
    · rw [pow_zero, pow_zero, QuadraticAlgebra.re_one]
    · rw [pow_zero, QuadraticAlgebra.im_one]
  | succ k ih =>
    rw [pow_succ, ih]
    ext
    · rw [QuadraticAlgebra.re_mul, pow_succ]; ring
    · rw [QuadraticAlgebra.im_mul]; ring

private lemma quadMod_omega_pow_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (Δ : ℤ) :
    (QuadraticAlgebra.omega : QuadMod p Δ) ^ p = ⟨0, (legendreSym p Δ : ZMod p)⟩ := by
  have hp_odd : p = 2 * (p / 2) + 1 := by
    have := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2; omega
  have hsq : (QuadraticAlgebra.omega : QuadMod p Δ) ^ 2 = ⟨(Δ : ZMod p), 0⟩ := by
    ext <;> simp [sq]
  have hpow_split : (QuadraticAlgebra.omega : QuadMod p Δ) ^ p =
      ((QuadraticAlgebra.omega : QuadMod p Δ) ^ 2) ^ (p / 2) * QuadraticAlgebra.omega := by
    calc (QuadraticAlgebra.omega : QuadMod p Δ) ^ p
        = (QuadraticAlgebra.omega : QuadMod p Δ) ^ (2 * (p / 2) + 1) :=
            congrArg (fun k ↦ (QuadraticAlgebra.omega : QuadMod p Δ) ^ k) hp_odd
      _ = ((QuadraticAlgebra.omega : QuadMod p Δ) ^ 2) ^ (p / 2) * QuadraticAlgebra.omega := by
            rw [pow_add, pow_mul, pow_one]
  rw [hpow_split, hsq, quadMod_re_pow]
  ext
  · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]; ring
  · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega,
      legendreSym.eq_pow]; ring

private lemma horadam_eq_quadMod_im {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a b : ℤ) (n : ℕ) :
    let t : ZMod p := (2 : ZMod p)⁻¹
    let φ : QuadMod p (a ^ 2 + 4 * b) := ⟨(a : ZMod p) * t, t⟩
    let ψ : QuadMod p (a ^ 2 + 4 * b) := ⟨(a : ZMod p) * t, -t⟩
    (φ ^ n - ψ ^ n).im = ((horadam (0 : ℤ) 1 a b n : ℤ) : ZMod p) := by
  intro t φ ψ
  have ht2 : (2 : ZMod p) * t = 1 := two_mul_inv_zmod hp2
  have hadd : φ + ψ = ⟨(a : ZMod p), 0⟩ := by
    ext
    · simp only [QuadraticAlgebra.re_add]
      dsimp only [φ, ψ]
      have h2 : (a : ZMod p) * t + (a : ZMod p) * t = (a : ZMod p) * ((2 : ZMod p) * t) := by ring
      rw [h2, ht2, mul_one]
    · simp only [QuadraticAlgebra.im_add]
      dsimp only [φ, ψ]
      ring
  have hmul : -(φ * ψ) = ⟨(b : ZMod p), 0⟩ := by
    ext
    · simp only [QuadraticAlgebra.re_neg, QuadraticAlgebra.re_mul, φ, ψ]
      have hsub : -((a : ZMod p) * t * ((a : ZMod p) * t) +
          ((a ^ 2 + 4 * b : ℤ) : ZMod p) * t * -t) =
          (b : ZMod p) * ((2 : ZMod p) * t) ^ 2 := by push_cast; ring
      rw [hsub, ht2, one_pow, mul_one]
    · simp only [QuadraticAlgebra.im_neg, QuadraticAlgebra.im_mul, zero_mul, add_zero, φ, ψ]; ring
  have hsub : φ - ψ = (QuadraticAlgebra.omega : QuadMod p (a ^ 2 + 4 * b)) := by
    ext
    · simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_omega]
      dsimp only [φ, ψ]
      ring
    · simp only [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_omega]
      dsimp only [φ, ψ]
      have h2 : t - -t = (2 : ZMod p) * t := by ring
      rw [h2, ht2]
  have hbin := sub_mul_horadam_eq (0 : QuadMod p (a ^ 2 + 4 * b)) 1 φ ψ n
  simp only [zero_mul, sub_zero, one_mul] at hbin
  have hhor : ∀ k : ℕ, horadam (0 : QuadMod p (a ^ 2 + 4 * b)) 1
      ⟨(a : ZMod p), 0⟩ ⟨(b : ZMod p), 0⟩ k = ⟨((horadam (0 : ℤ) 1 a b k : ℤ) : ZMod p), 0⟩ := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more k ih0 ih1 =>
      rw [horadam_add_two, horadam_add_two, ih0, ih1]
      ext <;> simp
  rw [hsub, hadd, hmul, hhor] at hbin
  have him := congrArg QuadraticAlgebra.im hbin
  simpa using him.symm

/-- **Williams' odd-prime congruence for `horadam 0 1 a b`.** For every odd prime `p ≠ 2` and
all `a, b : ℤ`, `((horadam 0 1 a b p : ℤ) : ZMod p) = (legendreSym p (a ^ 2 + 4 * b) : ZMod p)`.
-/
theorem horadam_prime_eq_legendreSym (a b : ℤ) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ((horadam (0 : ℤ) 1 a b p : ℤ) : ZMod p) = (legendreSym p (a ^ 2 + 4 * b) : ZMod p) := by
  set t : ZMod p := (2 : ZMod p)⁻¹
  set φ : QuadMod p (a ^ 2 + 4 * b) := ⟨(a : ZMod p) * t, t⟩
  set ψ : QuadMod p (a ^ 2 + 4 * b) := ⟨(a : ZMod p) * t, -t⟩
  have hsplit_φ : φ = ⟨(a : ZMod p) * t, 0⟩ + t • QuadraticAlgebra.omega := by ext <;> simp [φ]
  have hsplit_ψ : ψ = ⟨(a : ZMod p) * t, 0⟩ - t • QuadraticAlgebra.omega := by ext <;> simp [ψ]
  have htp : (t • (QuadraticAlgebra.omega : QuadMod p (a ^ 2 + 4 * b))) ^ p =
      ⟨0, t * (legendreSym p (a ^ 2 + 4 * b) : ZMod p)⟩ := by
    rw [smul_pow, quadMod_omega_pow_prime hp2, ZMod.pow_card]
    ext <;> simp
  have hpow_φ : φ ^ p = ⟨(a : ZMod p) * t, 0⟩ ^ p +
      ⟨0, t * (legendreSym p (a ^ 2 + 4 * b) : ZMod p)⟩ := by
    rw [hsplit_φ, quadMod_charP_add_pow, htp]
  have hpow_ψ : ψ ^ p = ⟨(a : ZMod p) * t, 0⟩ ^ p -
      ⟨0, t * (legendreSym p (a ^ 2 + 4 * b) : ZMod p)⟩ := by
    rw [hsplit_ψ, quadMod_charP_sub_pow hp2, htp]
  have hdiff : φ ^ p - ψ ^ p =
      ⟨0, (2 : ZMod p) * t * (legendreSym p (a ^ 2 + 4 * b) : ZMod p)⟩ := by
    rw [hpow_φ, hpow_ψ]
    ext
    · simp
    · simp; ring
  rw [← horadam_eq_quadMod_im hp2 a b p, hdiff]
  change (2 : ZMod p) * t * (legendreSym p (a ^ 2 + 4 * b) : ZMod p) =
    (legendreSym p (a ^ 2 + 4 * b) : ZMod p)
  rw [two_mul_inv_zmod hp2, one_mul]

/-- Matrix power `M(a, b) ^ (p - 1) = 1` over `ZMod p` when `p ≠ 2`, `Nat.Coprime b.natAbs p`,
and `legendreSym p (a ^ 2 + 4 * b) = 1`. -/
theorem abFibMatrix_pow_sub_one_of_legendreSym_eq_one {a b : ℤ} {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hb : Nat.Coprime b.natAbs p) (hleg : legendreSym p (a ^ 2 + 4 * b) = 1) :
    abFibMatrix (a : ZMod p) (b : ZMod p) ^ (p - 1) = 1 := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  set t : ZMod p := (2 : ZMod p)⁻¹
  set φ : QuadMod p (a ^ 2 + 4 * b) := ⟨(a : ZMod p) * t, t⟩
  set ψ : QuadMod p (a ^ 2 + 4 * b) := ⟨(a : ZMod p) * t, -t⟩
  have hre_p : ∀ r : ZMod p, (⟨r, 0⟩ : QuadMod p (a ^ 2 + 4 * b)) ^ p = ⟨r, 0⟩ := fun r ↦ by
    rw [quadMod_re_pow, ZMod.pow_card]
  have htp : (t • (QuadraticAlgebra.omega : QuadMod p (a ^ 2 + 4 * b))) ^ p = ⟨0, t⟩ := by
    rw [smul_pow, quadMod_omega_pow_prime hp2, ZMod.pow_card, hleg]; ext <;> simp
  have hφ_p : φ ^ p = φ := by
    have hsplit : φ = ⟨(a : ZMod p) * t, 0⟩ + t • QuadraticAlgebra.omega := by ext <;> simp [φ]
    rw [hsplit, quadMod_charP_add_pow, hre_p, htp]; ext <;> simp
  have hψ_p : ψ ^ p = ψ := by
    have hsplit : ψ = ⟨(a : ZMod p) * t, 0⟩ - t • QuadraticAlgebra.omega := by ext <;> simp [ψ]
    rw [hsplit, quadMod_charP_sub_pow hp2, hre_p, htp]; ext <;> simp
  have hu_b : IsUnit (b : ZMod p) := by
    obtain ⟨k, rfl | rfl⟩ := b.eq_nat_or_neg
    · simpa using (ZMod.isUnit_iff_coprime k p).mpr (by simpa using hb)
    · simpa [IsUnit.neg_iff] using (ZMod.isUnit_iff_coprime k p).mpr (by simpa using hb)
  have hu_negb : IsUnit (-((b : ZMod p)) • (1 : QuadMod p (a ^ 2 + 4 * b))) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact RingHom.isUnit_map (algebraMap (ZMod p) (QuadMod p (a ^ 2 + 4 * b))) hu_b.neg
  have hφψ : φ * ψ = (-b : ZMod p) • (1 : QuadMod p (a ^ 2 + 4 * b)) := by
    have ht2 := two_mul_inv_zmod hp2
    ext
    · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_smul, QuadraticAlgebra.re_one,
        smul_eq_mul, mul_one, φ, ψ]
      have hsub : (a : ZMod p) * t * ((a : ZMod p) * t) +
          ((a ^ 2 + 4 * b : ℤ) : ZMod p) * t * -t = -(b : ZMod p) * ((2 : ZMod p) * t) ^ 2 := by
        push_cast; ring
      rw [hsub, ht2, one_pow, mul_one]
    · simp [QuadraticAlgebra.im_one, φ, ψ]; ring
  rw [← hφψ] at hu_negb
  have hφ_sub : φ ^ (p - 1) = 1 :=
    (isUnit_of_mul_isUnit_left hu_negb).mul_right_cancel
      (by rw [← pow_succ, Nat.sub_add_cancel hp.pos, one_mul, hφ_p])
  have hψ_sub : ψ ^ (p - 1) = 1 :=
    (isUnit_of_mul_isUnit_right hu_negb).mul_right_cancel
      (by rw [← pow_succ, Nat.sub_add_cancel hp.pos, one_mul, hψ_p])
  have h0 : ((horadam (0 : ℤ) 1 a b (p - 1) : ℤ) : ZMod p) = 0 := by
    rw [← horadam_eq_quadMod_im hp2 a b (p - 1), hφ_sub, hψ_sub, sub_self,
      QuadraticAlgebra.im_zero]
  have h1 : ((horadam (0 : ℤ) 1 a b p : ℤ) : ZMod p) = 1 := by
    rw [horadam_prime_eq_legendreSym a b hp2, hleg, Int.cast_one]
  rw [← periodic_horadam_zmod_iff_abFibMatrix_pow (by omega : 1 ≤ p - 1),
    periodic_horadam_zmod_iff, ← intCast_horadam_eq, ← intCast_horadam_eq,
    Nat.sub_add_cancel hp.pos]
  exact ⟨h0, h1⟩

/-- If `p ≠ 2`, `Nat.Coprime b.natAbs p`, and `legendreSym p (a ^ 2 + 4 * b) = 1`, then
`pisanoPeriod a b p ∣ p - 1`. -/
theorem pisanoPeriod_dvd_sub_one_of_legendreSym_eq_one {a b : ℤ} {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hb : Nat.Coprime b.natAbs p) (hleg : legendreSym p (a ^ 2 + 4 * b) = 1) :
    pisanoPeriod a b p ∣ p - 1 :=
  (abFibMatrix_pow_eq_one_iff (Fact.out : p.Prime).one_lt.le hb (p - 1)).mp
    (abFibMatrix_pow_sub_one_of_legendreSym_eq_one hp2 hb hleg)

/-- If `p ≠ 2`, `Nat.Coprime b.natAbs p`, and `legendreSym p (a ^ 2 + 4 * b) = 1`, then
`pisanoRank a b p ∣ p - 1`. -/
theorem pisanoRank_dvd_sub_one_of_legendreSym_eq_one {a b : ℤ} {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hb : Nat.Coprime b.natAbs p) (hleg : legendreSym p (a ^ 2 + 4 * b) = 1) :
    pisanoRank a b p ∣ p - 1 :=
  (pisanoRank_dvd_pisanoPeriod a b p).trans
    (pisanoPeriod_dvd_sub_one_of_legendreSym_eq_one hp2 hb hleg)

/-- Matrix power `M(a, b) ^ (p + 1) = (-b : ZMod p) • 1` when `p ≠ 2` and
`legendreSym p (a ^ 2 + 4 * b) = -1`. -/
theorem abFibMatrix_pow_add_one_of_legendreSym_eq_neg_one {a b : ℤ} {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hleg : legendreSym p (a ^ 2 + 4 * b) = -1) :
    abFibMatrix (a : ZMod p) (b : ZMod p) ^ (p + 1) = (-b : ZMod p) • 1 := by
  set t : ZMod p := (2 : ZMod p)⁻¹
  set φ : QuadMod p (a ^ 2 + 4 * b) := ⟨(a : ZMod p) * t, t⟩
  set ψ : QuadMod p (a ^ 2 + 4 * b) := ⟨(a : ZMod p) * t, -t⟩
  have hre_p : ∀ r : ZMod p, (⟨r, 0⟩ : QuadMod p (a ^ 2 + 4 * b)) ^ p = ⟨r, 0⟩ := fun r ↦ by
    rw [quadMod_re_pow, ZMod.pow_card]
  have htp : (t • (QuadraticAlgebra.omega : QuadMod p (a ^ 2 + 4 * b))) ^ p = ⟨0, -t⟩ := by
    rw [smul_pow, quadMod_omega_pow_prime hp2, ZMod.pow_card, hleg]; ext <;> simp
  have hφ_p : φ ^ p = ψ := by
    have hsplit : φ = ⟨(a : ZMod p) * t, 0⟩ + t • QuadraticAlgebra.omega := by ext <;> simp [φ]
    rw [hsplit, quadMod_charP_add_pow, hre_p, htp]; ext <;> simp [ψ]
  have hψ_p : ψ ^ p = φ := by
    have hsplit : ψ = ⟨(a : ZMod p) * t, 0⟩ - t • QuadraticAlgebra.omega := by ext <;> simp [ψ]
    rw [hsplit, quadMod_charP_sub_pow hp2, hre_p, htp]; ext <;> simp [φ]
  have hpow_eq : φ ^ (p + 1) = ψ ^ (p + 1) :=
    calc φ ^ (p + 1) = φ ^ p * φ := pow_succ φ p
      _ = ψ * φ := congrArg (· * φ) hφ_p
      _ = φ * ψ := mul_comm ψ φ
      _ = ψ ^ p * ψ := congrArg (· * ψ) hψ_p.symm
      _ = ψ ^ (p + 1) := (pow_succ ψ p).symm
  have hU_p1 : ((horadam (0 : ℤ) 1 a b (p + 1) : ℤ) : ZMod p) = 0 := by
    rw [← horadam_eq_quadMod_im hp2 a b (p + 1), hpow_eq, sub_self, QuadraticAlgebra.im_zero]
  have hU_p : ((horadam (0 : ℤ) 1 a b p : ℤ) : ZMod p) = -1 := by
    rw [horadam_prime_eq_legendreSym a b hp2, hleg, Int.cast_neg, Int.cast_one]
  have hU_p2 : ((horadam (0 : ℤ) 1 a b (p + 2) : ℤ) : ZMod p) = -(b : ZMod p) := by
    rw [horadam_add_two]; push_cast; rw [hU_p1, hU_p]; ring
  have hmap : abFibMatrix (a : ZMod p) (b : ZMod p) ^ (p + 1) =
      (abFibMatrix a b ^ (p + 1)).map (Int.castRingHom (ZMod p)) := by
    rw [Matrix.map_pow (f := Int.castRingHom (ZMod p)), map_abFibMatrix]; rfl
  rw [hmap, abFibMatrix_pow_eq a b (by omega : 1 ≤ p + 1)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [show p + 1 + 1 = p + 2 by omega, hU_p1, hU_p]

/-- If `p ≠ 2`, `Nat.Coprime b.natAbs p`, and `legendreSym p (a ^ 2 + 4 * b) = -1`, then
`pisanoRank a b p ∣ p + 1`. -/
theorem pisanoRank_dvd_add_one_of_legendreSym_eq_neg_one {a b : ℤ} {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hb : Nat.Coprime b.natAbs p) (hleg : legendreSym p (a ^ 2 + 4 * b) = -1) :
    pisanoRank a b p ∣ p + 1 := by
  have hp : p.Prime := Fact.out
  rw [← dvd_horadam_iff_pisanoRank_dvd hp.one_lt.le hb, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hM := abFibMatrix_pow_add_one_of_legendreSym_eq_neg_one (a := a) (b := b) hp2 hleg
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) ↦ M 1 0) hM
  have hcast : ((horadam (0 : ℤ) 1 a b (p + 1) : ℤ) : ZMod p) =
      (abFibMatrix (a : ZMod p) (b : ZMod p) ^ (p + 1)) 1 0 := by
    rw [abFibMatrix_pow_one_zero]
    simpa using horadam_map (Int.castRingHom (ZMod p)) (0 : ℤ) 1 a b (p + 1)
  rw [hcast, h10]
  simp

/-- If `p ≠ 2`, `Nat.Coprime b.natAbs p`, and `legendreSym p (a ^ 2 + 4 * b) = -1`, then
`pisanoPeriod a b p ∣ orderOf (-b : ZMod p) * (p + 1)`. -/
theorem pisanoPeriod_dvd_orderOf_mul_add_one_of_legendreSym_eq_neg_one {a b : ℤ} {p : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) (hb : Nat.Coprime b.natAbs p)
    (hleg : legendreSym p (a ^ 2 + 4 * b) = -1) :
    pisanoPeriod a b p ∣ orderOf (-b : ZMod p) * (p + 1) := by
  have hp : p.Prime := Fact.out
  rw [← abFibMatrix_pow_eq_one_iff hp.one_lt.le hb, mul_comm, pow_mul,
    abFibMatrix_pow_add_one_of_legendreSym_eq_neg_one hp2 hleg]
  have hpow : ∀ c : ZMod p, ∀ q : ℕ,
      (c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) ^ q = c ^ q • 1 := by
    intro c q; induction q with
    | zero => simp
    | succ q ih => rw [pow_succ, ih, Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul,
        pow_succ, mul_comm]
  rw [hpow, pow_orderOf_eq_one, one_smul]

/-- If `p ≠ 2`, `Nat.Coprime b.natAbs p`, and `legendreSym p (a ^ 2 + 4 * b) = -1`, then
`pisanoPeriod a b p ∣ p ^ 2 - 1`. -/
theorem pisanoPeriod_dvd_sq_sub_one_of_legendreSym_eq_neg_one {a b : ℤ} {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hb : Nat.Coprime b.natAbs p) (hleg : legendreSym p (a ^ 2 + 4 * b) = -1) :
    pisanoPeriod a b p ∣ p ^ 2 - 1 := by
  have hp : p.Prime := Fact.out
  have hne : (-b : ZMod p) ≠ 0 := by
    intro h0
    have h0' : (b : ZMod p) = 0 := by simpa using neg_eq_zero.mp h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0'
    exact absurd (hb ▸ Nat.dvd_gcd (Int.natCast_dvd.mp h0') dvd_rfl) hp.not_dvd_one
  have hord_dvd : orderOf (-b : ZMod p) ∣ p - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne)
  have hmul : (p - 1) * (p + 1) = p ^ 2 - 1 := by
    have hp1 : 1 ≤ p := hp.one_le
    zify [hp1, show 1 ≤ p ^ 2 from Nat.one_le_pow _ _ hp.pos]
    ring
  rw [← hmul]
  exact (pisanoPeriod_dvd_orderOf_mul_add_one_of_legendreSym_eq_neg_one hp2 hb hleg).trans
    (Nat.mul_dvd_mul_right hord_dvd (p + 1))

/-- $K$-Fibonacci specialization for `legendreSym p (K ^ 2 + 4) = -1`:
`pisanoPeriod K 1 p ∣ 2 * (p + 1)` and `¬ pisanoPeriod K 1 p ∣ p + 1`. -/
theorem pisanoPeriod_kFib_dvd_two_mul_add_one_of_legendreSym_eq_neg_one {K : ℤ} {p : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) (hleg : legendreSym p (K ^ 2 + 4) = -1) :
    pisanoPeriod K 1 p ∣ 2 * (p + 1) ∧ ¬ pisanoPeriod K 1 p ∣ p + 1 := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hM := abFibMatrix_pow_add_one_of_legendreSym_eq_neg_one (a := K) (b := 1) hp2 hleg
  have hord2 : orderOf (-((1 : ℤ) : ZMod p)) = 2 := by
    refine (orderOf_eq_iff (by decide : 0 < 2)).mpr ⟨by norm_num, fun k hk hkpos ↦ ?_⟩
    have hk1 : k = 1 := by omega
    subst hk1
    intro hneg
    have h12 := ZMod.neg_one_eq_one_iff.mp (by simpa using hneg)
    omega
  refine ⟨?_, ?_⟩
  · have hdvd := pisanoPeriod_dvd_orderOf_mul_add_one_of_legendreSym_eq_neg_one
      (a := K) (b := 1) hp2 (by simp) hleg
    rw [hord2] at hdvd
    exact hdvd
  · intro hdvd
    have h1 := (abFibMatrix_pow_eq_one_iff hp.one_lt.le (by simp) (p + 1)).mpr hdvd
    rw [hM] at h1
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) ↦ M 0 0) h1
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Int.cast_one] at h00
    have h12 := ZMod.neg_one_eq_one_iff.mp h00
    omega

/-- In the parabolic prime case `p ≠ 2`, `Nat.Coprime b.natAbs p`, and `(p : ℤ) ∣ a ^ 2 + 4 * b`,
`¬ (p : ℤ) ∣ a`. -/
theorem not_prime_dvd_of_dvd_disc {a b : ℤ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hb : Nat.Coprime b.natAbs p) (hΔ : (p : ℤ) ∣ a ^ 2 + 4 * b) : ¬ (p : ℤ) ∣ a := by
  intro ha
  have hp4b : (p : ℤ) ∣ 4 * b := (dvd_add_right (dvd_pow ha (by decide))).mp hΔ
  have h4b : p ∣ 4 * b.natAbs := by
    have h := Int.natCast_dvd.mp hp4b
    simpa [Int.natAbs_mul] using h
  have hp4 : p ∣ 4 := hb.symm.dvd_of_dvd_mul_right h4b
  have hp2' : p ∣ 2 :=
    hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using hp4)
  exact hp2 (((Nat.dvd_prime Nat.prime_two).mp hp2').resolve_left hp.ne_one)

/-- Closed form modulo `p` in the parabolic prime case `(a ^ 2 + 4 * b : ZMod p) = 0`:
for every `1 ≤ n`,
`((horadam 0 1 a b n : ℤ) : ZMod p) = n * ((a : ZMod p) * (2 : ZMod p)⁻¹) ^ (n - 1)`. -/
theorem horadam_zmod_eq_mul_div_two_of_dvd_disc {a b : ℤ} {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hΔ : ((a ^ 2 + 4 * b : ℤ) : ZMod p) = 0) {n : ℕ} (hn : 1 ≤ n) :
    ((horadam (0 : ℤ) 1 a b n : ℤ) : ZMod p) =
      (n : ZMod p) * ((a : ZMod p) * (2 : ZMod p)⁻¹) ^ (n - 1) := by
  set ρ : ZMod p := (a : ZMod p) * (2 : ZMod p)⁻¹
  have ht2 := two_mul_inv_zmod hp2
  have ha_eq : (2 : ZMod p) * ρ = (a : ZMod p) := by
    calc (2 : ZMod p) * ρ = (a : ZMod p) * ((2 : ZMod p) * (2 : ZMod p)⁻¹) := by ring
      _ = (a : ZMod p) := by rw [ht2, mul_one]
  have hb_eq : -(ρ ^ 2) = (b : ZMod p) := by
    have hΔ' : (a : ZMod p) ^ 2 = -(4 * (b : ZMod p)) := by
      push_cast at hΔ; exact eq_neg_of_add_eq_zero_left hΔ
    calc -(ρ ^ 2) = -((a : ZMod p) ^ 2 * ((2 : ZMod p)⁻¹) ^ 2) := by simp only [ρ]; ring
      _ = (b : ZMod p) * ((2 : ZMod p) * (2 : ZMod p)⁻¹) ^ 2 := by rw [hΔ']; ring
      _ = (b : ZMod p) := by rw [ht2, one_pow, mul_one]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hcast : ((horadam (0 : ℤ) 1 a b (m + 1) : ℤ) : ZMod p) =
      horadam (0 : ZMod p) 1 (a : ZMod p) (b : ZMod p) (m + 1) := by
    simpa using horadam_map (Int.castRingHom (ZMod p)) (0 : ℤ) 1 a b (m + 1)
  rw [hcast, ← ha_eq, ← hb_eq]
  simpa [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using
    horadam_parabolic_zero_one_succ ρ m

/-- In the parabolic prime case `p ≠ 2`, `Nat.Coprime b.natAbs p`, and `(p : ℤ) ∣ a ^ 2 + 4 * b`,
`pisanoRank a b p = p`. -/
theorem pisanoRank_eq_self_of_dvd_disc {a b : ℤ} {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hb : Nat.Coprime b.natAbs p) (hΔ : (p : ℤ) ∣ a ^ 2 + 4 * b) :
    pisanoRank a b p = p := by
  have hp : p.Prime := Fact.out
  have hΔz : ((a ^ 2 + 4 * b : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hΔ
  have hna : (a : ZMod p) ≠ 0 := fun h ↦
    not_prime_dvd_of_dvd_disc hp hp2 hb hΔ ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
  have hρ_ne : (a : ZMod p) * (2 : ZMod p)⁻¹ ≠ 0 :=
    mul_ne_zero hna (inv_ne_zero (two_ne_zero_zmod hp2))
  have h0 : (horadam (0 : ℤ) 1 a b p : ZMod p) = 0 := by
    rw [← intCast_horadam_eq, horadam_zmod_eq_mul_div_two_of_dvd_disc hp2 hΔz hp.pos,
      ZMod.natCast_self, zero_mul]
  refine le_antisymm (pisanoRank_le_of_eq_zero hp.one_lt.le hb hp.pos h0) ?_
  by_contra! hlt
  have hpos := pisanoRank_pos (a := a) hp.one_lt.le hb
  have hval := (horadam_zmod_eq_mul_div_two_of_dvd_disc (a := a) (b := b) hp2 hΔz hpos).symm
  rw [intCast_horadam_eq, horadam_pisanoRank_zmod hp.one_lt.le hb, mul_eq_zero,
    or_iff_left (pow_ne_zero _ hρ_ne), ZMod.natCast_eq_zero_iff] at hval
  exact absurd (Nat.le_of_dvd hpos hval) (not_le_of_gt hlt)

/-- In the parabolic prime case, `pisanoPeriod a b p = p * orderOf ((a : ZMod p) * (2 : ZMod p)⁻¹)`.
-/
theorem pisanoPeriod_eq_mul_orderOf_of_dvd_disc {a b : ℤ} {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hb : Nat.Coprime b.natAbs p) (hΔ : (p : ℤ) ∣ a ^ 2 + 4 * b) :
    pisanoPeriod a b p = p * orderOf ((a : ZMod p) * (2 : ZMod p)⁻¹) := by
  have hp : p.Prime := Fact.out
  have hΔz : ((a ^ 2 + 4 * b : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hΔ
  have hrank := pisanoRank_eq_self_of_dvd_disc (a := a) (b := b) hp2 hb hΔ
  have hres : pisanoResidue a b p = (a : ZMod p) * (2 : ZMod p)⁻¹ := by
    rw [pisanoResidue_def, hrank, ← intCast_horadam_eq,
      horadam_zmod_eq_mul_div_two_of_dvd_disc hp2 hΔz (by omega), Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one, ZMod.natCast_self, zero_add, one_mul, ZMod.pow_card]
  rw [pisanoPeriod_eq_pisanoRank_mul_pisanoOrder, hrank,
    pisanoOrder_eq_orderOf_pisanoResidue hp.one_lt.le hb, hres]

/-- In the parabolic prime case, `pisanoPeriod a b p ∣ p * (p - 1)`. -/
theorem pisanoPeriod_dvd_mul_sub_one_of_dvd_disc {a b : ℤ} {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hb : Nat.Coprime b.natAbs p) (hΔ : (p : ℤ) ∣ a ^ 2 + 4 * b) :
    pisanoPeriod a b p ∣ p * (p - 1) := by
  have hp : p.Prime := Fact.out
  have hna : (a : ZMod p) ≠ 0 := fun h ↦
    not_prime_dvd_of_dvd_disc hp hp2 hb hΔ ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
  have hρ_ne : (a : ZMod p) * (2 : ZMod p)⁻¹ ≠ 0 :=
    mul_ne_zero hna (inv_ne_zero (two_ne_zero_zmod hp2))
  rw [pisanoPeriod_eq_mul_orderOf_of_dvd_disc hp2 hb hΔ]
  exact Nat.mul_dvd_mul_left p (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hρ_ne))

private lemma zmod3_sq_add_four_ne_zero (x : ZMod 3) : x ^ 2 + 4 ≠ 0 := by
  revert x; decide

/-- $K$-Fibonacci parabolic prime specialization: if `p` is an odd prime dividing `K ^ 2 + 4`, then
`pisanoPeriod K 1 p = 4 * p` and `5 ≤ p`. -/
theorem pisanoPeriod_kFib_eq_four_mul_of_dvd_disc {K : ℤ} {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hΔ : (p : ℤ) ∣ K ^ 2 + 4) :
    pisanoPeriod K 1 p = 4 * p ∧ 5 ≤ p := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp3_ne : p ≠ 3 := by
    rintro rfl
    have hmod : ((K ^ 2 + 4 : ℤ) : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hΔ
    push_cast at hmod
    exact zmod3_sq_add_four_ne_zero (K : ZMod 3) hmod
  have hp4_ne : p ≠ 4 := fun h ↦ absurd (h ▸ hp) (by decide)
  have hp5 : 5 ≤ p := by omega
  have hΔz : ((K ^ 2 + 4 * (1 : ℤ) : ℤ) : ZMod p) = 0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hΔ
  set ρ : ZMod p := (K : ZMod p) * (2 : ZMod p)⁻¹
  have hρ_sq : ρ ^ 2 = -1 := by
    have ht2 := two_mul_inv_zmod hp2
    have hK2 : (K : ZMod p) ^ 2 = -4 := by
      push_cast at hΔz; exact eq_neg_of_add_eq_zero_left (by simpa using hΔz)
    calc ρ ^ 2 = (K : ZMod p) ^ 2 * ((2 : ZMod p)⁻¹) ^ 2 := by simp only [ρ]; ring
      _ = -((2 : ZMod p) * (2 : ZMod p)⁻¹) ^ 2 := by rw [hK2]; ring
      _ = -1 := by rw [ht2, one_pow]
  have hρ_4 : ρ ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hρ_sq]; norm_num
  have hρ_ne0 : ρ ≠ 0 := by
    intro h0; rw [h0] at hρ_sq
    have h10 : (1 : ZMod p) = 0 := by simpa using congrArg Neg.neg hρ_sq.symm
    exact one_ne_zero h10
  have hρ_ne1 : ρ ≠ 1 := fun h1 ↦ by
    have h := hρ_sq; rw [h1, one_pow] at h
    have := ZMod.neg_one_eq_one_iff.mp h.symm; omega
  have hρ_ne2 : ρ ^ 2 ≠ 1 := by
    rw [hρ_sq]; intro h; have := ZMod.neg_one_eq_one_iff.mp h; omega
  have hord4 : orderOf ρ = 4 := by
    refine (orderOf_eq_iff (by decide : 0 < 4)).mpr ⟨hρ_4, fun k hk hkpos ↦ ?_⟩
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
    · simpa using hρ_ne1
    · exact hρ_ne2
    · intro h3
      have h1 : ρ = 1 := by
        calc ρ = ρ ^ 4 * (ρ ^ 3)⁻¹ := by
              rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ', mul_assoc,
                mul_inv_cancel₀ (pow_ne_zero 3 hρ_ne0), mul_one]
          _ = 1 := by rw [h3, hρ_4, inv_one, mul_one]
      exact hρ_ne1 h1
  have hper := pisanoPeriod_eq_mul_orderOf_of_dvd_disc (a := K) (b := 1) hp2 (by simp)
    (by simpa using hΔ)
  rw [hord4, mul_comm] at hper
  exact ⟨hper, hp5⟩

/-- Williams' Fibonacci congruence: `(Nat.fib p : ZMod p) = (legendreSym p 5 : ZMod p)` for every
odd prime `p ≠ 2`. -/
theorem fib_prime_eq_legendreSym {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (Nat.fib p : ZMod p) = (legendreSym p 5 : ZMod p) := by
  have h := horadam_prime_eq_legendreSym 1 1 hp2
  rw [← kFib_eq_horadam, kFib_one_eq_fib] at h
  simpa using h

/-- Rank divisibility form of Williams' theorem for `Nat.fib`: for every odd prime `p ≠ 2`,
`pisanoRank 1 1 p ∣ (p - legendreSym p 5).toNat`. -/
theorem pisanoRank_fib_dvd_sub_legendreSym {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    pisanoRank 1 1 p ∣ (p - legendreSym p 5).toNat := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  by_cases h5 : ((5 : ℤ) : ZMod p) = 0
  · have hleg := (legendreSym.eq_zero_iff p 5).mpr h5
    rw [hleg, sub_zero, Int.toNat_natCast]
    exact (pisanoRank_eq_self_of_dvd_disc (a := 1) (b := 1) hp2 (by simp)
      (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd 5 p).mp h5)).dvd
  · rcases legendreSym.eq_one_or_neg_one p h5 with hleg | hleg
    · have hto : (p - legendreSym p 5).toNat = p - 1 := by rw [hleg]; omega
      rw [hto]
      exact pisanoRank_dvd_sub_one_of_legendreSym_eq_one hp2 (by simp) (by simpa using hleg)
    · have hto : (p - legendreSym p 5).toNat = p + 1 := by rw [hleg]; omega
      rw [hto]
      exact pisanoRank_dvd_add_one_of_legendreSym_eq_neg_one hp2 (by simp) (by simpa using hleg)

end OddPrimeWilliams

/-! ### Dyadic $K$-Fibonacci periods and universal evenness -/

section DyadicAndEvenness

private lemma pisano_kFib_four_of_mod_eq {K₁ K₂ : ℤ} (hK : (K₁ : ZMod 4) = (K₂ : ZMod 4)) :
    pisanoPeriod K₁ 1 4 = pisanoPeriod K₂ 1 4 ∧
      pisanoRank K₁ 1 4 = pisanoRank K₂ 1 4 ∧
      pisanoOrder K₁ 1 4 = pisanoOrder K₂ 1 4 := by
  have hpi : pisanoPeriod K₁ 1 4 = pisanoPeriod K₂ 1 4 := by
    simp only [pisanoPeriod_def, hK]
  have hrk : pisanoRank K₁ 1 4 = pisanoRank K₂ 1 4 := by
    simp only [pisanoRank_def, hK]
  have hord : pisanoOrder K₁ 1 4 = pisanoOrder K₂ 1 4 := by
    rw [pisanoOrder_eq_div (by decide) (by simp), pisanoOrder_eq_div (by decide) (by simp),
      hpi, hrk]
  exact ⟨hpi, hrk, hord⟩

private lemma kFib_four_zero :
    pisanoPeriod 0 1 4 = 2 ∧ pisanoRank 0 1 4 = 2 ∧ pisanoOrder 0 1 4 = 1 := by
  have hpi : pisanoPeriod 0 1 4 = 2 := by
    have hc := pisanoPeriod_four_cases (a := 0) (b := 1) (by decide)
    have h2 : pisanoPeriod 0 1 2 = 2 :=
      pisanoPeriod_two_of_even (by decide) (by decide : Even (0 : ℤ))
    have hdvd : ∀ i j : Fin 2,
        (4 : ℤ) ∣ ((abFibMatrix (0 : ℤ) 1 ^ 2 - 1 : Matrix (Fin 2) (Fin 2) ℤ)) i j := by
      intro i j; fin_cases i <;> fin_cases j <;> decide
    exact (hc.2.mpr (by simpa [h2] using hdvd)).trans h2
  have hrk : pisanoRank 0 1 4 = 2 := by
    have h2 : (horadam (0 : ℤ) 1 0 1 2 : ZMod 4) = 0 := by decide
    have h1 : (horadam (0 : ℤ) 1 0 1 1 : ZMod 4) ≠ 0 := by decide
    have hle := pisanoRank_le_of_eq_zero (a := 0) (b := 1) (m := 4) (by decide) (by decide)
      (by decide) h2
    have hpos := pisanoRank_pos (a := 0) (b := 1) (m := 4) (by decide) (by decide)
    have hr := horadam_pisanoRank_zmod (a := 0) (b := 1) (m := 4) (by decide) (by decide)
    rcases (by omega : pisanoRank 0 1 4 = 1 ∨ pisanoRank 0 1 4 = 2) with h | h
    · rw [h] at hr; exact absurd hr h1
    · exact h
  exact ⟨hpi, hrk, by rw [pisanoOrder_eq_div (by decide) (by decide), hpi, hrk]⟩

private lemma kFib_four_two :
    pisanoPeriod 2 1 4 = 4 ∧ pisanoRank 2 1 4 = 4 ∧ pisanoOrder 2 1 4 = 1 := by
  have hpi2 : pisanoPeriod 2 1 2 = 2 := pisanoPeriod_two_of_even (by decide) ⟨1, rfl⟩
  have hpi : pisanoPeriod 2 1 4 = 4 := by
    have hc := pisanoPeriod_four_cases (a := 2) (b := 1) (by decide)
    have hndvd : ¬ ∀ i j : Fin 2,
        (4 : ℤ) ∣ ((abFibMatrix (2 : ℤ) 1 ^ 2 - 1 : Matrix (Fin 2) (Fin 2) ℤ)) i j := by
      intro h; have h01 := h 0 1; revert h01; decide
    rcases hc.1 with heq | hmul
    · exact absurd (hc.2.mp heq) (by simpa [hpi2] using hndvd)
    · rw [hmul, hpi2]
  have hrk : pisanoRank 2 1 4 = 4 := by
    have h4 : (horadam (0 : ℤ) 1 2 1 4 : ZMod 4) = 0 := by decide
    have h1 : (horadam (0 : ℤ) 1 2 1 1 : ZMod 4) ≠ 0 := by decide
    have h2 : (horadam (0 : ℤ) 1 2 1 2 : ZMod 4) ≠ 0 := by decide
    have h3 : (horadam (0 : ℤ) 1 2 1 3 : ZMod 4) ≠ 0 := by decide
    have hle := pisanoRank_le_of_eq_zero (a := 2) (b := 1) (m := 4) (by decide) (by decide)
      (by decide) h4
    have hpos := pisanoRank_pos (a := 2) (b := 1) (m := 4) (by decide) (by decide)
    have hr := horadam_pisanoRank_zmod (a := 2) (b := 1) (m := 4) (by decide) (by decide)
    rcases (by omega : pisanoRank 2 1 4 = 1 ∨ pisanoRank 2 1 4 = 2 ∨
        pisanoRank 2 1 4 = 3 ∨ pisanoRank 2 1 4 = 4) with h | h | h | h
    · rw [h] at hr; exact absurd hr h1
    · rw [h] at hr; exact absurd hr h2
    · rw [h] at hr; exact absurd hr h3
    · exact h
  exact ⟨hpi, hrk, by rw [pisanoOrder_eq_div (by decide) (by decide), hpi, hrk]⟩

private lemma kFib_four_odd {K : ℤ} (hK : ¬ (2 : ℤ) ∣ K) :
    pisanoPeriod K 1 4 = 6 ∧ pisanoRank K 1 4 = 6 ∧ pisanoOrder K 1 4 = 1 := by
  have hmod1 : (K : ZMod 4) = ((1 : ℤ) : ZMod 4) ∨ (K : ZMod 4) = ((3 : ℤ) : ZMod 4) := by
    have hlt := ZMod.val_lt (K : ZMod 4)
    have hndvd0 : (K : ZMod 4).val ≠ 0 := by
      intro hv
      have hz : (K : ZMod 4) = 0 := by rw [← ZMod.natCast_zmod_val (K : ZMod 4), hv, Nat.cast_zero]
      have h4 : (4 : ℤ) ∣ K := (ZMod.intCast_zmod_eq_zero_iff_dvd K 4).mp hz
      exact hK (dvd_trans (by decide : (2 : ℤ) ∣ 4) h4)
    have hndvd2 : (K : ZMod 4).val ≠ 2 := by
      intro hv
      have hsub : ((K - 2 : ℤ) : ZMod 4) = 0 := by
        push_cast
        rw [← ZMod.natCast_zmod_val (K : ZMod 4), hv]
        decide
      have h4 : (4 : ℤ) ∣ K - 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (K - 2) 4).mp hsub
      obtain ⟨t, ht⟩ := h4
      exact hK ⟨2 * t + 1, by linarith⟩
    rcases (by omega : (K : ZMod 4).val = 1 ∨ (K : ZMod 4).val = 3) with hv | hv
    · left; rw [← ZMod.natCast_zmod_val (K : ZMod 4), hv]; rfl
    · right; rw [← ZMod.natCast_zmod_val (K : ZMod 4), hv]; rfl
  have h1 := pisano_fib_dyadic_witness
  have h3 : pisanoPeriod 3 1 4 = 6 ∧ pisanoRank 3 1 4 = 6 ∧ pisanoOrder 3 1 4 = 1 := by
    have hpi2 : pisanoPeriod 3 1 2 = 3 := pisanoPeriod_two_of_odd (by decide) ⟨1, by norm_num⟩
    have hc := pisanoPeriod_four_cases (a := 3) (b := 1) (by decide)
    have hndvd : ¬ ∀ i j : Fin 2,
        (4 : ℤ) ∣ ((abFibMatrix (3 : ℤ) 1 ^ 3 - 1 : Matrix (Fin 2) (Fin 2) ℤ)) i j := by
      intro h; have h10 := h 1 0; revert h10; decide
    have hpi : pisanoPeriod 3 1 4 = 6 := by
      rcases hc.1 with heq | hmul
      · exact absurd (hc.2.mp heq) (by simpa [hpi2] using hndvd)
      · rw [hmul, hpi2]
    have hrk : pisanoRank 3 1 4 = 6 := by
      have h6 : (horadam (0 : ℤ) 1 3 1 6 : ZMod 4) = 0 := by decide
      have h1' : (horadam (0 : ℤ) 1 3 1 1 : ZMod 4) ≠ 0 := by decide
      have h2' : (horadam (0 : ℤ) 1 3 1 2 : ZMod 4) ≠ 0 := by decide
      have h3' : (horadam (0 : ℤ) 1 3 1 3 : ZMod 4) ≠ 0 := by decide
      have h4' : (horadam (0 : ℤ) 1 3 1 4 : ZMod 4) ≠ 0 := by decide
      have h5' : (horadam (0 : ℤ) 1 3 1 5 : ZMod 4) ≠ 0 := by decide
      have hle := pisanoRank_le_of_eq_zero (a := 3) (b := 1) (m := 4) (by decide) (by decide)
        (by decide) h6
      have hpos := pisanoRank_pos (a := 3) (b := 1) (m := 4) (by decide) (by decide)
      have hr := horadam_pisanoRank_zmod (a := 3) (b := 1) (m := 4) (by decide) (by decide)
      rcases (by omega : pisanoRank 3 1 4 = 1 ∨ pisanoRank 3 1 4 = 2 ∨
          pisanoRank 3 1 4 = 3 ∨ pisanoRank 3 1 4 = 4 ∨ pisanoRank 3 1 4 = 5 ∨
          pisanoRank 3 1 4 = 6) with h | h | h | h | h | h
      · rw [h] at hr; exact absurd hr h1'
      · rw [h] at hr; exact absurd hr h2'
      · rw [h] at hr; exact absurd hr h3'
      · rw [h] at hr; exact absurd hr h4'
      · rw [h] at hr; exact absurd hr h5'
      · exact h
    exact ⟨hpi, hrk, by rw [pisanoOrder_eq_div (by decide) (by decide), hpi, hrk]⟩
  rcases hmod1 with h | h
  · have hm := pisano_kFib_four_of_mod_eq h
    exact ⟨hm.1.trans h1.2.2.2.1, hm.2.1.trans h1.2.2.2.2.1, hm.2.2.trans h1.2.2.2.2.2.1⟩
  · have hm := pisano_kFib_four_of_mod_eq h
    exact ⟨hm.1.trans h3.1, hm.2.1.trans h3.2.1, hm.2.2.trans h3.2.2⟩

/-- When `4 ∣ K`, `pisanoPeriod K 1 4 = 2` (and `pisanoRank K 1 4 = 2`, `pisanoOrder K 1 4 = 1`). -/
theorem pisanoPeriod_kFib_four_of_four_dvd {K : ℤ} (hK : (4 : ℤ) ∣ K) :
    pisanoPeriod K 1 4 = 2 ∧ pisanoRank K 1 4 = 2 ∧ pisanoOrder K 1 4 = 1 := by
  have hmod0 : (K : ZMod 4) = ((0 : ℤ) : ZMod 4) := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd K 4).mpr hK
  have hm := pisano_kFib_four_of_mod_eq hmod0
  exact ⟨hm.1.trans kFib_four_zero.1, hm.2.1.trans kFib_four_zero.2.1,
    hm.2.2.trans kFib_four_zero.2.2⟩

/-- When `2 ∣ K` and `¬ 4 ∣ K`, `pisanoPeriod K 1 4 = 4` (and `pisanoRank K 1 4 = 4`,
`pisanoOrder K 1 4 = 1`). -/
theorem pisanoPeriod_kFib_four_of_two_dvd_not_four_dvd {K : ℤ} (hK2 : (2 : ℤ) ∣ K)
    (hK4 : ¬ (4 : ℤ) ∣ K) :
    pisanoPeriod K 1 4 = 4 ∧ pisanoRank K 1 4 = 4 ∧ pisanoOrder K 1 4 = 1 := by
  obtain ⟨q, rfl⟩ := hK2
  have hq : ¬ (2 : ℤ) ∣ q := fun h ↦ hK4 (by obtain ⟨t, rfl⟩ := h; exact ⟨t, by ring⟩)
  have hmod2 : ((2 * q : ℤ) : ZMod 4) = ((2 : ℤ) : ZMod 4) := by
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    obtain ⟨t, ht⟩ : ∃ t : ℤ, q = 2 * t + 1 := by
      rcases Int.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact absurd ⟨k, by omega⟩ hq
      · exact ⟨k, hk⟩
    exact ⟨t, by rw [ht]; ring⟩
  have hm := pisano_kFib_four_of_mod_eq hmod2
  exact ⟨hm.1.trans kFib_four_two.1, hm.2.1.trans kFib_four_two.2.1, hm.2.2.trans kFib_four_two.2.2⟩

/-- When `¬ 2 ∣ K`, `pisanoPeriod K 1 4 = 6` (and `pisanoRank K 1 4 = 6`,
`pisanoOrder K 1 4 = 1`). -/
theorem pisanoPeriod_kFib_four_of_not_two_dvd {K : ℤ} (hK : ¬ (2 : ℤ) ∣ K) :
    pisanoPeriod K 1 4 = 6 ∧ pisanoRank K 1 4 = 6 ∧ pisanoOrder K 1 4 = 1 :=
  kFib_four_odd hK

/-- For even `K` and `1 ≤ e`, `pisanoPeriod K 1 (2 ^ e) ∣ 2 ^ e`. -/
theorem pisanoPeriod_kFib_two_pow_dvd_of_even {K : ℤ} (hK : Even K) {e : ℕ} (he : 1 ≤ e) :
    pisanoPeriod K 1 (2 ^ e) ∣ 2 ^ e := by
  induction e, he using Nat.le_induction with
  | base => rw [pow_one, pisanoPeriod_two_of_even (by decide) hK]
  | succ e he ih =>
    rcases pisanoPeriod_prime_pow_succ_cases (a := K) (b := 1) Nat.prime_two (by decide) he with
      hmul | heq
    · rw [hmul, pow_succ']; exact Nat.mul_dvd_mul_left 2 ih
    · rw [heq]; exact dvd_trans ih (Nat.pow_dvd_pow 2 (Nat.le_succ e))

/-- For odd `K` and `1 ≤ e`, `pisanoPeriod K 1 (2 ^ e) ∣ 3 * 2 ^ (e - 1)`. -/
theorem pisanoPeriod_kFib_two_pow_dvd_of_odd {K : ℤ} (hK : Odd K) {e : ℕ} (he : 1 ≤ e) :
    pisanoPeriod K 1 (2 ^ e) ∣ 3 * 2 ^ (e - 1) := by
  induction e, he using Nat.le_induction with
  | base =>
    rw [pow_one, Nat.sub_self, pow_zero, mul_one, pisanoPeriod_two_of_odd (by decide) hK]
  | succ e he ih =>
    rcases pisanoPeriod_prime_pow_succ_cases (a := K) (b := 1) Nat.prime_two (by decide) he with
      hmul | heq
    · rw [hmul, show e + 1 - 1 = (e - 1) + 1 by omega, pow_succ', mul_left_comm 3 2]
      exact Nat.mul_dvd_mul_left 2 ih
    · rw [heq]
      exact dvd_trans ih (Nat.mul_dvd_mul_left 3 (Nat.pow_dvd_pow 2 (by omega)))

/-- For every odd prime `p ≠ 2` and every `K : ℤ`, `pisanoPeriod K 1 p` is even. -/
theorem even_pisanoPeriod_kFib_odd_prime (K : ℤ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Even (pisanoPeriod K 1 p) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  rcases Nat.even_or_odd (pisanoRank K 1 p) with hev | hodd
  · exact hev.mul_right (pisanoOrder K 1 p) |> fun h ↦ by
      rwa [← pisanoPeriod_eq_pisanoRank_mul_pisanoOrder] at h
  · rw [pisanoPeriod_kFib_of_odd_pisanoRank hp3 hodd]
    exact ⟨2 * pisanoRank K 1 p, by ring⟩

/-- **Universal evenness of $K$-Fibonacci Pisano periods.** For every `K : ℤ` and `3 ≤ m`,
`Even (pisanoPeriod K 1 m)`. -/
theorem even_pisanoPeriod_kFib (K : ℤ) {m : ℕ} (hm : 3 ≤ m) :
    Even (pisanoPeriod K 1 m) := by
  by_cases h4 : 4 ∣ m
  · have hdvd := pisanoPeriod_dvd_of_dvd (a := K) (b := 1) (by decide : 1 ≤ 4) h4 (by simp)
    have h4even : Even (pisanoPeriod K 1 4) := by
      by_cases hK2 : (2 : ℤ) ∣ K
      · by_cases hK4 : (4 : ℤ) ∣ K
        · rw [(pisanoPeriod_kFib_four_of_four_dvd hK4).1]; exact ⟨1, rfl⟩
        · rw [(pisanoPeriod_kFib_four_of_two_dvd_not_four_dvd hK2 hK4).1]; exact ⟨2, rfl⟩
      · rw [(pisanoPeriod_kFib_four_of_not_two_dvd hK2).1]; exact ⟨3, rfl⟩
    exact even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp h4even) hdvd)
  · have hex_odd : ∃ p ∈ m.primeFactors, p ≠ 2 := by
      by_contra! hall
      have hord1 : ordCompl[2] m = 1 := by
        by_contra hne1
        have hpos : 0 < ordCompl[2] m := Nat.ordCompl_pos 2 (by omega)
        set q := (ordCompl[2] m).minFac
        have hq : q.Prime := Nat.minFac_prime hne1
        have hqd : q ∣ ordCompl[2] m := Nat.minFac_dvd _
        have hqm : q ∣ m := hqd.trans (Nat.ordCompl_dvd m 2)
        have hq2 := hall q (Nat.mem_primeFactors.mpr ⟨hq, hqm, by omega⟩)
        exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : m ≠ 0) (hq2 ▸ hqd)
      have hm_pow : m = 2 ^ m.factorization 2 := by
        have hprod := Nat.ordProj_mul_ordCompl_eq_self m 2
        rw [hord1, mul_one] at hprod
        exact hprod.symm
      have hle1 : m.factorization 2 ≤ 1 := by
        by_contra! hge2
        exact h4 (hm_pow ▸ dvd_trans (by decide : 4 ∣ 2 ^ 2) (Nat.pow_dvd_pow 2 hge2))
      have hm_le : m ≤ 2 := by rw [hm_pow]; exact Nat.pow_le_pow_right (by decide) hle1
      omega
    obtain ⟨p, hpm, hp2⟩ := hex_odd
    have hp := Nat.prime_of_mem_primeFactors hpm
    have hpdvd := Nat.dvd_of_mem_primeFactors hpm
    exact even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp (even_pisanoPeriod_kFib_odd_prime
      K hp hp2)) (pisanoPeriod_dvd_of_dvd (a := K) (b := 1) hp.one_lt.le hpdvd (by simp)))

end DyadicAndEvenness

/-! ### Carmichael's universal period multiple -/

section CarmichaelLambda

/-- Carmichael's prime-power period multiple $\Lambda_{a,b}(p^e)$. -/
@[expose] noncomputable def carmichaelPrimePow (a b : ℤ) (p e : ℕ) : ℕ :=
  if e = 0 then 1
  else if hp : p.Prime then
    if p = 2 then 3 * 2 ^ e
    else if @legendreSym p ⟨hp⟩ (a ^ 2 + 4 * b) = 1 then p ^ (e - 1) * (p - 1)
    else if @legendreSym p ⟨hp⟩ (a ^ 2 + 4 * b) = -1 then p ^ (e - 1) * (p ^ 2 - 1)
    else p ^ e * (p - 1)
  else 1

/-- Definitional formula for `LinearRecurrence.carmichaelPrimePow`. -/
theorem carmichaelPrimePow_def (a b : ℤ) (p e : ℕ) :
    carmichaelPrimePow a b p e =
      if e = 0 then 1
      else if hp : p.Prime then
        if p = 2 then 3 * 2 ^ e
        else if @legendreSym p ⟨hp⟩ (a ^ 2 + 4 * b) = 1 then p ^ (e - 1) * (p - 1)
        else if @legendreSym p ⟨hp⟩ (a ^ 2 + 4 * b) = -1 then p ^ (e - 1) * (p ^ 2 - 1)
        else p ^ e * (p - 1)
      else 1 :=
  rfl

@[simp, grind =]
theorem carmichaelPrimePow_zero (a b : ℤ) (p : ℕ) : carmichaelPrimePow a b p 0 = 1 := by
  simp [carmichaelPrimePow_def]

/-- Carmichael's universal period multiple $\Lambda_{a,b}(m)$, defined as the LCM of
`carmichaelPrimePow a b p (m.factorization p)` across `p ∈ m.primeFactors` (and `0` at `m = 0`). -/
@[expose] noncomputable def carmichaelLambda (a b : ℤ) (m : ℕ) : ℕ :=
  if m = 0 then 0 else m.primeFactors.lcm fun p ↦ carmichaelPrimePow a b p (m.factorization p)

/-- Definitional formula for `LinearRecurrence.carmichaelLambda`. -/
theorem carmichaelLambda_def (a b : ℤ) (m : ℕ) :
    carmichaelLambda a b m =
      if m = 0 then 0
      else m.primeFactors.lcm fun p ↦ carmichaelPrimePow a b p (m.factorization p) :=
  rfl

@[simp, grind =]
theorem carmichaelLambda_zero (a b : ℤ) : carmichaelLambda a b 0 = 0 := by
  simp [carmichaelLambda_def]

@[simp, grind =]
theorem carmichaelLambda_one (a b : ℤ) : carmichaelLambda a b 1 = 1 := by
  simp [carmichaelLambda_def]

/-- Positivity of `carmichaelPrimePow a b p e` for every prime `p`. -/
theorem carmichaelPrimePow_pos (a b : ℤ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    0 < carmichaelPrimePow a b p e := by
  rw [carmichaelPrimePow_def]
  have hp2 : 2 ≤ p := hp.two_le
  split_ifs with he hp_pr hp2' hleg1
  · exact Nat.one_pos
  · positivity
  · exact Nat.mul_pos (pow_pos hp.pos _) (by omega)
  · have : 4 ≤ p ^ 2 := by nlinarith
    exact Nat.mul_pos (pow_pos hp.pos _) (by omega)
  · exact Nat.mul_pos (pow_pos hp.pos _) (by omega)

/-- Divisibility `pisanoPeriod a b (p ^ e) ∣ carmichaelPrimePow a b p e` for every prime `p`
with `Nat.Coprime b.natAbs p`. -/
theorem pisanoPeriod_dvd_carmichaelPrimePow {a b : ℤ} {p e : ℕ} (hp : p.Prime)
    (hb : Nat.Coprime b.natAbs p) :
    pisanoPeriod a b (p ^ e) ∣ carmichaelPrimePow a b p e := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨c, hc_le, hc_eq⟩ := pisanoPeriod_prime_pow_eq_pow_mul (a := a) hp hb he
    have hpow_dvd : pisanoPeriod a b (p ^ e) ∣ p ^ (e - 1) * pisanoPeriod a b p := by
      rw [hc_eq]
      exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow p hc_le) _
    rw [carmichaelPrimePow_def]
    simp only [Nat.ne_of_gt he, ↓reduceIte, hp, ↓reduceDIte]
    by_cases hp2 : p = 2
    · subst hp2
      simp only [↓reduceIte]
      have hp2_val : pisanoPeriod a b 2 ∣ 6 := by
        rcases Int.even_or_odd a with ha | ha
        · rw [pisanoPeriod_two_of_even hb ha]; decide
        · rw [pisanoPeriod_two_of_odd hb ha]; decide
      have h1 : 2 ^ (e - 1) * pisanoPeriod a b 2 ∣ 2 ^ (e - 1) * 6 :=
        Nat.mul_dvd_mul_left _ hp2_val
      have h2 : 2 ^ (e - 1) * 6 = 3 * 2 ^ e := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he
        rw [Nat.add_sub_cancel, pow_succ]; ring
      exact hpow_dvd.trans (h2 ▸ h1)
    · simp only [hp2, ↓reduceIte]
      by_cases hleg1 : @legendreSym p ⟨hp⟩ (a ^ 2 + 4 * b) = 1
      · simp only [hleg1, ↓reduceIte]
        exact hpow_dvd.trans
          (Nat.mul_dvd_mul_left _ (pisanoPeriod_dvd_sub_one_of_legendreSym_eq_one hp2 hb hleg1))
      · simp only [hleg1, ↓reduceIte]
        by_cases hleg2 : @legendreSym p ⟨hp⟩ (a ^ 2 + 4 * b) = -1
        · simp only [hleg2, ↓reduceIte]
          exact hpow_dvd.trans (Nat.mul_dvd_mul_left _
            (pisanoPeriod_dvd_sq_sub_one_of_legendreSym_eq_neg_one hp2 hb hleg2))
        · simp only [hleg2, ↓reduceIte]
          have h0 : @legendreSym p ⟨hp⟩ (a ^ 2 + 4 * b) = 0 := by
            by_contra hnz
            rcases @legendreSym.eq_one_or_neg_one p ⟨hp⟩ (a ^ 2 + 4 * b)
              (mt (@legendreSym.eq_zero_iff p ⟨hp⟩ (a ^ 2 + 4 * b)).mpr hnz) with h1 | h2
            · exact hleg1 h1
            · exact hleg2 h2
          have hΔ : (p : ℤ) ∣ a ^ 2 + 4 * b :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
              ((@legendreSym.eq_zero_iff p ⟨hp⟩ (a ^ 2 + 4 * b)).mp h0)
          have hdiv := pisanoPeriod_dvd_mul_sub_one_of_dvd_disc (a := a) (b := b) hp2 hb hΔ
          have hmul : p ^ (e - 1) * (p * (p - 1)) = p ^ e * (p - 1) := by
            obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he
            rw [Nat.add_sub_cancel, pow_succ', mul_assoc]; ring
          exact hpow_dvd.trans (hmul ▸ Nat.mul_dvd_mul_left _ hdiv)

/-- **Carmichael's universal period-multiple theorem.** For every `1 ≤ m` with
`Nat.Coprime b.natAbs m`, `pisanoPeriod a b m ∣ carmichaelLambda a b m`. -/
theorem pisanoPeriod_dvd_carmichaelLambda {a b : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hb : Nat.Coprime b.natAbs m) :
    pisanoPeriod a b m ∣ carmichaelLambda a b m := by
  have hm0 : m ≠ 0 := by omega
  rw [carmichaelLambda_def]
  simp only [hm0, ↓reduceIte, pisanoPeriod_eq_lcm_primeFactors hm hb]
  refine Finset.lcm_dvd fun p hpm ↦ ?_
  have hp := Nat.prime_of_mem_primeFactors hpm
  have hbp : Nat.Coprime b.natAbs p := hb.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hpm)
  exact (pisanoPeriod_dvd_carmichaelPrimePow hp hbp).trans (Finset.dvd_lcm hpm)

end CarmichaelLambda

/-! ### Sharp linear bound `pisanoPeriod K 1 m ≤ 6 * m` -/

section LinearBound

private lemma kFib_prime_pow_bound (K : ℤ) {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    let π := pisanoPeriod K 1 (p ^ e)
    (p = 2 → 2 * π ≤ 3 * 2 ^ e ∧ 2 * ordCompl[2] π ≤ 3 * 2 ^ e) ∧
      (p ≠ 2 → π ≤ 4 * p ^ e ∧ ordCompl[2] π ≤ p ^ e) := by
  intro π
  constructor
  · rintro rfl
    have hle1 : ordCompl[2] π ≤ π := Nat.ordCompl_le π 2
    rcases Int.even_or_odd K with hK | hK
    · have hdvd := pisanoPeriod_kFib_two_pow_dvd_of_even hK he
      have hle : π ≤ 2 ^ e := Nat.le_of_dvd (by positivity) hdvd
      exact ⟨by omega, by omega⟩
    · have hdvd := pisanoPeriod_kFib_two_pow_dvd_of_odd hK he
      have hle : π ≤ 3 * 2 ^ (e - 1) := Nat.le_of_dvd (by positivity) hdvd
      have h2eq : 2 * (3 * 2 ^ (e - 1)) = 3 * 2 ^ e := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he
        rw [Nat.add_sub_cancel, pow_succ]; ring
      exact ⟨by omega, by omega⟩
  · intro hp2
    have : Fact p.Prime := ⟨hp⟩
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    obtain ⟨c, hc_le, hc_eq⟩ := pisanoPeriod_prime_pow_eq_pow_mul (a := K) (b := 1) hp (by simp) he
    have hπ_dvd : π ∣ p ^ (e - 1) * pisanoPeriod K 1 p := by
      dsimp only [π]
      rw [hc_eq]
      exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow p hc_le) _
    have hπ_pos : π ≠ 0 := (pisanoPeriod_pos (Nat.one_le_pow _ _ hp.pos) (by simp)).ne'
    have hq_le_π : ordCompl[2] π ≤ π := Nat.ordCompl_le π 2
    have hpe_eq : p ^ (e - 1) * p = p ^ e := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he
      rw [Nat.add_sub_cancel, pow_succ]
    have hnot_dvd_two_pow : ∀ k : ℕ, ¬ 2 ∣ p ^ k := fun k h2p ↦
      hp2 (((Nat.dvd_prime hp).mp (Nat.prime_two.dvd_of_dvd_pow h2p)).resolve_left
        (by decide)).symm
    by_cases hΔ : ((K ^ 2 + 4 * (1 : ℤ) : ℤ) : ZMod p) = 0
    · have hΔz : (p : ℤ) ∣ K ^ 2 + 4 := by
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hΔ
      have hper := (pisanoPeriod_kFib_eq_four_mul_of_dvd_disc hp2 hΔz).1
      have hdvd4 : π ∣ 4 * p ^ e := by
        rw [hper] at hπ_dvd; rwa [mul_left_comm, hpe_eq] at hπ_dvd
      have hq_dvd := Nat.ordCompl_dvd_ordCompl_of_dvd hdvd4 2
      have hord_eq : ordCompl[2] (4 * p ^ e) = p ^ e := by
        rw [Nat.ordCompl_mul, show (4 : ℕ) = 2 ^ 2 by rfl, Nat.ordCompl_self_pow Nat.prime_two,
          one_mul, (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr
            (Or.inr (hnot_dvd_two_pow e))]
      rw [hord_eq] at hq_dvd
      exact ⟨Nat.le_of_dvd (by positivity) hdvd4, Nat.le_of_dvd (by positivity) hq_dvd⟩
    · rcases legendreSym.eq_one_or_neg_one p hΔ with hleg | hleg
      · have hdiv := pisanoPeriod_dvd_sub_one_of_legendreSym_eq_one hp2 (by simp) hleg
        have hdvd_pe : π ∣ p ^ (e - 1) * (p - 1) := hπ_dvd.trans (Nat.mul_dvd_mul_left _ hdiv)
        have hlt : p ^ (e - 1) * (p - 1) ≤ p ^ e := by
          rw [← hpe_eq]; exact Nat.mul_le_mul_left _ (by omega)
        have hle := (Nat.le_of_dvd (Nat.mul_pos (pow_pos hp.pos _) (by omega)) hdvd_pe).trans hlt
        exact ⟨le_trans hle (by omega), le_trans hq_le_π hle⟩
      · have hdiv := (pisanoPeriod_kFib_dvd_two_mul_add_one_of_legendreSym_eq_neg_one
          hp2 (by simpa using hleg)).1
        have hdvd_pe : π ∣ p ^ (e - 1) * (2 * (p + 1)) :=
          hπ_dvd.trans (Nat.mul_dvd_mul_left _ hdiv)
        have hle1 : π ≤ 4 * p ^ e := by
          calc π ≤ p ^ (e - 1) * (2 * (p + 1)) := Nat.le_of_dvd (by positivity) hdvd_pe
            _ ≤ p ^ (e - 1) * (4 * p) := Nat.mul_le_mul_left _ (by omega)
            _ = 4 * p ^ e := by rw [mul_left_comm, hpe_eq]
        have hq_dvd := Nat.ordCompl_dvd_ordCompl_of_dvd hdvd_pe 2
        have hord_pe : ordCompl[2] (p ^ (e - 1)) = p ^ (e - 1) :=
          (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr
            (Or.inr (hnot_dvd_two_pow (e - 1)))
        have h2_dvd_succ : 2 ∣ p + 1 := by
          have := hp.eq_two_or_odd.resolve_left hp2; omega
        have hord_succ_le : ordCompl[2] (p + 1) ≤ p := by
          have hfac_pos : 1 ≤ (p + 1).factorization 2 :=
            Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega) h2_dvd_succ
          have hprod : 2 ^ (p + 1).factorization 2 * ordCompl[2] (p + 1) = p + 1 :=
            Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
          have h2le : 2 ≤ 2 ^ (p + 1).factorization 2 := Nat.le_self_pow (by omega) 2
          have h2mul : 2 * ordCompl[2] (p + 1) ≤ p + 1 := by
            calc 2 * ordCompl[2] (p + 1)
                ≤ 2 ^ (p + 1).factorization 2 * ordCompl[2] (p + 1) :=
                  Nat.mul_le_mul_right _ h2le
              _ = p + 1 := hprod
          omega
        have hord2_one : ordCompl[2] 2 = 1 := by
          simpa using Nat.ordCompl_self_pow (k := 1) Nat.prime_two
        have hord_prod :
            ordCompl[2] (p ^ (e - 1) * (2 * (p + 1))) = p ^ (e - 1) * ordCompl[2] (p + 1) := by
          rw [Nat.ordCompl_mul, hord_pe, Nat.ordCompl_mul, hord2_one, one_mul]
        rw [hord_prod] at hq_dvd
        have hle2 : ordCompl[2] π ≤ p ^ e := by
          calc ordCompl[2] π ≤ p ^ (e - 1) * ordCompl[2] (p + 1) :=
                Nat.le_of_dvd
                  (Nat.mul_pos (pow_pos hp.pos _) (Nat.ordCompl_pos 2 (by omega))) hq_dvd
            _ ≤ p ^ (e - 1) * p := Nat.mul_le_mul_left _ hord_succ_le
            _ = p ^ e := hpe_eq
        exact ⟨hle1, hle2⟩

/-- **Sharp linear bound for $K$-Fibonacci Pisano periods.** For every `K : ℤ` and `m : ℕ`,
`pisanoPeriod K 1 m ≤ 6 * m`. -/
theorem pisanoPeriod_kFib_le_six_mul (K : ℤ) (m : ℕ) :
    pisanoPeriod K 1 m ≤ 6 * m := by
  rcases (by omega : m = 0 ∨ m = 1 ∨ 2 ≤ m) with rfl | rfl | hm2
  · simp
  · simp
  · have hm_pos : 1 ≤ m := by omega
    have hm_ne : m ≠ 0 := by omega
    have hpf_ne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    obtain ⟨p₀, hp₀, hp₀_sup⟩ := Finset.exists_mem_eq_sup m.primeFactors hpf_ne
      (fun p ↦ (pisanoPeriod K 1 (p ^ m.factorization p)).factorization 2)
    set v₀ := (pisanoPeriod K 1 (p₀ ^ m.factorization p₀)).factorization 2
    set Q : ℕ := ∏ p ∈ m.primeFactors, ordCompl[2] (pisanoPeriod K 1 (p ^ m.factorization p))
    have hπ_dvd_bound : pisanoPeriod K 1 m ∣ 2 ^ v₀ * Q := by
      rw [pisanoPeriod_eq_lcm_primeFactors hm_pos (by simp)]
      refine Finset.lcm_dvd fun p hp ↦ ?_
      set π_p := pisanoPeriod K 1 (p ^ m.factorization p)
      have hdecomp : 2 ^ π_p.factorization 2 * ordCompl[2] π_p = π_p :=
        Nat.ordProj_mul_ordCompl_eq_self π_p 2
      have hv_le : π_p.factorization 2 ≤ v₀ := by
        rw [← hp₀_sup]
        exact Finset.le_sup
          (f := fun p ↦ (pisanoPeriod K 1 (p ^ m.factorization p)).factorization 2) hp
      rw [← hdecomp]
      exact mul_dvd_mul (Nat.pow_dvd_pow 2 hv_le) (Finset.dvd_prod_of_mem _ hp)
    have hQ_pos : 0 < Q := Finset.prod_pos fun p hp ↦
      Nat.ordCompl_pos 2 (pisanoPeriod_pos
        (Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos) (by simp)).ne'
    have hπ_le : pisanoPeriod K 1 m ≤ 2 ^ v₀ * Q :=
      Nat.le_of_dvd (Nat.mul_pos (pow_pos (by decide) _) hQ_pos) hπ_dvd_bound
    have hdecomp₀ : pisanoPeriod K 1 (p₀ ^ m.factorization p₀) =
        2 ^ v₀ * ordCompl[2] (pisanoPeriod K 1 (p₀ ^ m.factorization p₀)) :=
      (Nat.ordProj_mul_ordCompl_eq_self (pisanoPeriod K 1 (p₀ ^ m.factorization p₀)) 2).symm
    have hQ_split :
        2 ^ v₀ * Q =
          pisanoPeriod K 1 (p₀ ^ m.factorization p₀) *
            ∏ p ∈ m.primeFactors.erase p₀,
              ordCompl[2] (pisanoPeriod K 1 (p ^ m.factorization p)) := by
      rw [show Q = ordCompl[2] (pisanoPeriod K 1 (p₀ ^ m.factorization p₀)) *
          ∏ p ∈ m.primeFactors.erase p₀,
            ordCompl[2] (pisanoPeriod K 1 (p ^ m.factorization p)) from
        (Finset.mul_prod_erase m.primeFactors _ hp₀).symm, ← mul_assoc, ← hdecomp₀]
    have hm_prod : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
      rw [← Nat.prod_factorization_eq_prod_primeFactors, Nat.prod_factorization_pow_eq_self hm_ne]
    have hm_erase : m = p₀ ^ m.factorization p₀ *
        ∏ p ∈ m.primeFactors.erase p₀, p ^ m.factorization p := by
      conv_lhs => rw [hm_prod, ← Finset.mul_prod_erase m.primeFactors _ hp₀]
    have hbound_p := fun p (hpm : p ∈ m.primeFactors) ↦
      kFib_prime_pow_bound K (Nat.prime_of_mem_primeFactors hpm)
        (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hpm) hm_ne
          (Nat.dvd_of_mem_primeFactors hpm))
    by_cases hp₀2 : p₀ = 2
    · have h2pi := ((hbound_p p₀ hp₀).1 hp₀2).1
      have hprod_le : ∏ p ∈ m.primeFactors.erase p₀,
            ordCompl[2] (pisanoPeriod K 1 (p ^ m.factorization p)) ≤
          ∏ p ∈ m.primeFactors.erase p₀, p ^ m.factorization p := by
        refine Finset.prod_le_prod fun p hp ↦ ?_
        have hpm := Finset.mem_of_mem_erase hp
        have hp_ne2 : p ≠ 2 := fun h ↦ (Finset.ne_of_mem_erase hp) (h.trans hp₀2.symm)
        exact ((hbound_p p hpm).2 hp_ne2).2
      have hmul2 : 2 * pisanoPeriod K 1 m ≤ 3 * m := by
        calc 2 * pisanoPeriod K 1 m
            ≤ 2 * (pisanoPeriod K 1 (p₀ ^ m.factorization p₀) *
                ∏ p ∈ m.primeFactors.erase p₀,
                  ordCompl[2] (pisanoPeriod K 1 (p ^ m.factorization p))) := by
              rw [← hQ_split]; exact Nat.mul_le_mul_left 2 hπ_le
          _ = (2 * pisanoPeriod K 1 (p₀ ^ m.factorization p₀)) *
                ∏ p ∈ m.primeFactors.erase p₀,
                  ordCompl[2] (pisanoPeriod K 1 (p ^ m.factorization p)) := by ring
          _ ≤ (3 * 2 ^ m.factorization p₀) *
                ∏ p ∈ m.primeFactors.erase p₀, p ^ m.factorization p :=
              Nat.mul_le_mul h2pi hprod_le
          _ = 3 * m := by rw [← hp₀2, mul_assoc, ← hm_erase]
      omega
    · have h4pi := ((hbound_p p₀ hp₀).2 hp₀2).1
      by_cases h2mem : 2 ∈ m.primeFactors.erase p₀
      · have h2q := ((hbound_p 2 (Finset.mem_of_mem_erase h2mem)).1 rfl).2
        have hprod_le : ∏ p ∈ (m.primeFactors.erase p₀).erase 2,
              ordCompl[2] (pisanoPeriod K 1 (p ^ m.factorization p)) ≤
            ∏ p ∈ (m.primeFactors.erase p₀).erase 2, p ^ m.factorization p := by
          refine Finset.prod_le_prod fun p hp ↦ ?_
          have hpm := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
          exact ((hbound_p p hpm).2 (Finset.ne_of_mem_erase hp)).2
        have hQ_er : ∏ p ∈ m.primeFactors.erase p₀,
              ordCompl[2] (pisanoPeriod K 1 (p ^ m.factorization p)) =
            ordCompl[2] (pisanoPeriod K 1 (2 ^ m.factorization 2)) *
              ∏ p ∈ (m.primeFactors.erase p₀).erase 2,
                ordCompl[2] (pisanoPeriod K 1 (p ^ m.factorization p)) :=
          (Finset.mul_prod_erase (m.primeFactors.erase p₀) _ h2mem).symm
        have hm_er2 : ∏ p ∈ m.primeFactors.erase p₀, p ^ m.factorization p =
            2 ^ m.factorization 2 *
              ∏ p ∈ (m.primeFactors.erase p₀).erase 2, p ^ m.factorization p :=
          (Finset.mul_prod_erase (m.primeFactors.erase p₀) _ h2mem).symm
        have hmul2 : 2 * pisanoPeriod K 1 m ≤ 12 * m := by
          calc 2 * pisanoPeriod K 1 m
              ≤ 2 * (pisanoPeriod K 1 (p₀ ^ m.factorization p₀) *
                  (ordCompl[2] (pisanoPeriod K 1 (2 ^ m.factorization 2)) *
                    ∏ p ∈ (m.primeFactors.erase p₀).erase 2,
                      ordCompl[2] (pisanoPeriod K 1 (p ^ m.factorization p)))) := by
                rw [← hQ_er, ← hQ_split]; exact Nat.mul_le_mul_left 2 hπ_le
            _ = pisanoPeriod K 1 (p₀ ^ m.factorization p₀) *
                  (2 * ordCompl[2] (pisanoPeriod K 1 (2 ^ m.factorization 2))) *
                  ∏ p ∈ (m.primeFactors.erase p₀).erase 2,
                    ordCompl[2] (pisanoPeriod K 1 (p ^ m.factorization p)) := by ring
            _ ≤ (4 * p₀ ^ m.factorization p₀) * (3 * 2 ^ m.factorization 2) *
                  ∏ p ∈ (m.primeFactors.erase p₀).erase 2, p ^ m.factorization p :=
                Nat.mul_le_mul (Nat.mul_le_mul h4pi h2q) hprod_le
            _ = 12 * (p₀ ^ m.factorization p₀ * (2 ^ m.factorization 2 *
                  ∏ p ∈ (m.primeFactors.erase p₀).erase 2, p ^ m.factorization p)) := by ring
            _ = 12 * m := by rw [← hm_er2, ← hm_erase]
        omega
      · have hprod_le : ∏ p ∈ m.primeFactors.erase p₀,
              ordCompl[2] (pisanoPeriod K 1 (p ^ m.factorization p)) ≤
            ∏ p ∈ m.primeFactors.erase p₀, p ^ m.factorization p := by
          refine Finset.prod_le_prod fun p hp ↦ ?_
          have hpm := Finset.mem_of_mem_erase hp
          have hp2 : p ≠ 2 := fun h ↦ h2mem (h ▸ hp)
          exact ((hbound_p p hpm).2 hp2).2
        calc pisanoPeriod K 1 m
            ≤ pisanoPeriod K 1 (p₀ ^ m.factorization p₀) *
                ∏ p ∈ m.primeFactors.erase p₀,
                  ordCompl[2] (pisanoPeriod K 1 (p ^ m.factorization p)) := by
              rw [← hQ_split]; exact hπ_le
          _ ≤ (4 * p₀ ^ m.factorization p₀) *
                ∏ p ∈ m.primeFactors.erase p₀, p ^ m.factorization p :=
              Nat.mul_le_mul h4pi hprod_le
          _ = 4 * m := by rw [mul_assoc, ← hm_erase]
          _ ≤ 6 * m := by omega

private lemma pisanoPeriod_one_one_five : pisanoPeriod 1 1 5 = 20 := by
  have hrk : pisanoRank 1 1 5 = 5 := by
    refine le_antisymm
      (pisanoRank_le_of_eq_zero (by decide) (by decide) (by decide) (by decide)) ?_
    by_contra! hlt
    have hpos := pisanoRank_pos (a := 1) (b := 1) (m := 5) (by decide) (by decide)
    have h0 := horadam_pisanoRank_zmod (a := 1) (b := 1) (m := 5) (by decide) (by decide)
    have hneq : ∀ j : Fin 5, 1 ≤ j.1 → (horadam (0 : ℤ) 1 1 1 j.1 : ZMod 5) ≠ 0 := by decide
    exact hneq ⟨pisanoRank 1 1 5, hlt⟩ hpos h0
  have hord : pisanoOrder 1 1 5 = 4 := by
    rw [pisanoOrder_kFib_odd_prime_eq_four_iff (by decide) (by decide), hrk]
    decide
  rw [pisanoPeriod_eq_pisanoRank_mul_pisanoOrder, hrk, hord]

/-- Exact period `pisanoPeriod 1 1 (5 ^ e) = 4 * 5 ^ e` for all `1 ≤ e`. -/
theorem pisanoPeriod_kFib_one_five_pow {e : ℕ} (he : 1 ≤ e) :
    pisanoPeriod 1 1 (5 ^ e) = 4 * 5 ^ e := by
  have hpi5 : pisanoPeriod 1 1 5 = 20 := pisanoPeriod_one_one_five
  have hdvd5 : ∀ i j : Fin 2,
      (5 : ℤ) ^ 1 ∣ (abFibMatrix (1 : ℤ) 1 ^ pisanoPeriod 1 1 5 - 1) i j := by
    rw [hpi5]; intro i j; fin_cases i <;> fin_cases j <;> decide
  have hndvd25 : ∃ i j : Fin 2,
      ¬ (5 : ℤ) ^ (1 + 1) ∣ (abFibMatrix (1 : ℤ) 1 ^ pisanoPeriod 1 1 5 - 1) i j :=
    ⟨1, 0, by rw [hpi5]; decide⟩
  have hlift := pisanoPeriod_odd_prime_pow_eq (a := 1) (b := 1) (p := 5) (e₀ := 1) (e := e)
    (by decide) (by decide) (by decide) le_rfl hdvd5 hndvd25 he
  rw [hlift, hpi5]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he
  rw [Nat.add_sub_cancel, pow_succ]
  ring

/-- Sharpness family for the `6 * m` bound: `pisanoPeriod 1 1 (2 * 5 ^ e) = 6 * (2 * 5 ^ e)` for
all `1 ≤ e`. -/
theorem pisanoPeriod_kFib_one_two_mul_five_pow {e : ℕ} (he : 1 ≤ e) :
    pisanoPeriod 1 1 (2 * 5 ^ e) = 6 * (2 * 5 ^ e) := by
  obtain ⟨hpi2, _, _, _⟩ := pisano_fib_two_witness
  have hpi5e := pisanoPeriod_kFib_one_five_pow he
  have hcop : Nat.Coprime 2 (5 ^ e) := (by decide : Nat.Coprime 2 5).pow_right e
  have hlcm := pisanoPeriod_lcm (a := 1) (b := 1) (m₁ := 2) (m₂ := 5 ^ e)
    (by decide) (Nat.one_le_pow _ _ (by decide)) (by simp) (by simp)
  rw [hcop.lcm_eq_mul, hpi2, hpi5e] at hlcm
  have hcop3 : Nat.Coprime 3 (4 * 5 ^ e) :=
    (by decide : Nat.Coprime 3 4).mul_right ((by decide : Nat.Coprime 3 5).pow_right e)
  rw [hlcm, hcop3.lcm_eq_mul]
  ring

end LinearBound

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete Williams witnesses at `p = 2, 5, 7, 11` for `K = 1` (classical Fibonacci) and
`(a, b) = (1, 2)`: exercises the three Legendre regimes `0, -1, 1` and `p = 2`. -/
theorem pisano_williams_witnesses :
    pisanoPeriod 1 1 2 = 3 ∧ pisanoRank 1 1 2 = 3 ∧
      pisanoPeriod 1 2 3 = 6 ∧ pisanoRank 1 2 3 = 3 ∧
      pisanoPeriod 1 1 5 = 20 ∧
      pisanoPeriod 1 1 7 ∣ 16 ∧ ¬ pisanoPeriod 1 1 7 ∣ 8 ∧
      pisanoPeriod 1 1 11 ∣ 10 := by
  have h1 := pisano_fib_two_witness
  have h2 := pisano_one_two_three_witness
  have hleg7 : @legendreSym 7 ⟨by decide⟩ (1 ^ 2 + 4 * 1) = -1 := by
    have hnsq : ¬ ∃ x : ZMod 7, (5 : ZMod 7) = x * x := by decide
    exact (@legendreSym.eq_neg_one_iff 7 ⟨by decide⟩ 5).mpr fun ⟨x, hx⟩ ↦
      hnsq ⟨x, by simpa [sq] using hx⟩
  have h7 := @pisanoPeriod_kFib_dvd_two_mul_add_one_of_legendreSym_eq_neg_one 1 7 ⟨by decide⟩
    (by decide) hleg7
  have hleg11 : @legendreSym 11 ⟨by decide⟩ (1 ^ 2 + 4 * 1) = 1 :=
    (@legendreSym.eq_one_iff 11 ⟨by decide⟩ 5 (by decide)).mpr ⟨4, by decide⟩
  have h11 := @pisanoPeriod_dvd_sub_one_of_legendreSym_eq_one 1 1 11 ⟨by decide⟩
    (by decide) (by decide) hleg11
  exact ⟨h1.1, h1.2.1, h2.1, h2.2.1, pisanoPeriod_one_one_five, h7.1, h7.2, h11⟩

/-- Concrete dyadic $K$-Fibonacci witnesses at `K = 4, 2, 3` (`m = 4, 8`) and universal evenness. -/
theorem pisano_kFib_dyadic_evenness_witnesses :
    pisanoPeriod 4 1 4 = 2 ∧ pisanoPeriod 2 1 4 = 4 ∧ pisanoPeriod 3 1 4 = 6 ∧
      pisanoPeriod 2 1 8 ∣ 8 ∧ Even (pisanoPeriod 3 1 10) :=
  ⟨(pisanoPeriod_kFib_four_of_four_dvd (by decide)).1,
    (pisanoPeriod_kFib_four_of_two_dvd_not_four_dvd (by decide) (by decide)).1,
    (pisanoPeriod_kFib_four_of_not_two_dvd (by decide)).1,
    by simpa using pisanoPeriod_kFib_two_pow_dvd_of_even (K := 2) ⟨1, rfl⟩ (e := 3) (by decide),
    even_pisanoPeriod_kFib 3 (by decide)⟩

/-- Sharpness witness for the `6 * m` bound at `m = 10 = 2 * 5 ^ 1`:
`pisanoPeriod 1 1 10 = 60 = 6 * 10`. -/
theorem pisano_kFib_six_mul_sharpness_witness :
    pisanoPeriod 1 1 10 = 60 ∧ pisanoPeriod 1 1 10 = 6 * 10 := by
  have h := pisanoPeriod_kFib_one_two_mul_five_pow (e := 1) le_rfl
  norm_num at h
  exact ⟨h, by omega⟩

end Witnesses

end LinearRecurrence
