module

public import PaperLib.NumberTheory.Prime.LucasPrattCertificate
public import PaperLib.NumberTheory.Pseudoprime.StrongLucas
public import Mathlib.Algebra.QuadraticAlgebra.Basic

import PaperLib.NumberTheory.ExplicitPrimeBounds.Proth
import PaperLib.NumberTheory.Pseudoprime.Pocklington
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.Ring

/-!
# Proth, BLS–Williams, and Quadratic Frobenius Primality Theory

Deterministic primality certificates and quadratic Frobenius torus foundations under standard Lean
axioms, bridging Proth's test, Pocklington–Lehmer and Brillhart–Lehmer–Selfridge–Williams
$(N - 1, N + 1)$ certificates, Grantham's quadratic Frobenius probable-prime invariants, and the
norm-one Lucas torus liar sets in `QuadraticAlgebra`.

## Main definitions

* `PaperLib.NumberTheory.Pseudoprime.IsQuadraticFrobeniusProbablePrime`: Grantham's quadratic
  Frobenius probable-prime predicate for parameters `(P, Q)` and modulus `N`.
* `PaperLib.NumberTheory.Pseudoprime.quadFrobeniusRing`: quadratic Frobenius ring
  $R_D(N) = (\mathbb{Z}/N\mathbb{Z})[x]/(x^2 - D)$ realized via `QuadraticAlgebra`.
* `PaperLib.NumberTheory.Pseudoprime.quadFrobeniusConjHom`: conjugation automorphism on
  `(quadFrobeniusRing N D)ˣ`.
* `PaperLib.NumberTheory.Pseudoprime.lucasNormOneSubgroup`: norm-1 Lucas torus subgroup
  `{ γ ∈ R_D(N)ˣ | norm(γ) = 1 }`.
* `PaperLib.NumberTheory.Pseudoprime.strongLucasLiarSet`: strong-Lucas liar subset of
  `(quadFrobeniusRing N D)ˣ`.
* `PaperLib.NumberTheory.Pseudoprime.quadraticFrobeniusLiarSet`: quadratic Frobenius liar subset
  `{ α ∈ R_D(N)ˣ | α ^ N = star α }`.
* `PaperLib.NumberTheory.Pseudoprime.strongQuadFrobeniusLiarSet`: strong quadratic Frobenius liar
  subset.
* `PaperLib.NumberTheory.Pseudoprime.lucasQuadRingEquivQuadFrobeniusRing`: explicit ring
  isomorphism `LucasQuadraticRing N P Q ≃+* quadFrobeniusRing N (P ^ 2 - 4 * Q)` for odd `N`.

## Main results

1. **Proth's theorem**:
   - `PaperLib.NumberTheory.Pseudoprime.prothTheorem_kTwoPowN_primality_iff`,
     `PaperLib.NumberTheory.Pseudoprime.prothTheorem_jacobiSym_primality_iff`: bidirectional
     primality criteria for $k \cdot 2^n + 1$, with concrete prime witnesses
     `prothTheorem_prime_13`, `prothTheorem_prime_41`, and sharpness witness
     `prothTheorem_sharp_85`.
2. **Pocklington–Lehmer and combined BLS–Williams $N^{1/3}$ certificates**:
   - `PaperLib.NumberTheory.Pseudoprime.pocklingtonLehmer_partialFactor_prime`,
     `PaperLib.NumberTheory.Pseudoprime.blsWilliams_primeFactor_dvd`,
     `PaperLib.NumberTheory.Pseudoprime.blsWilliams_combined_partialFactor_prime`, and
     witness `PaperLib.NumberTheory.Pseudoprime.blsWilliams_prime_101`.
3. **Grantham's quadratic Frobenius ring invariants**:
   - `PaperLib.NumberTheory.Pseudoprime.Prime.isQuadraticFrobeniusProbablePrime`,
     `PaperLib.NumberTheory.Pseudoprime.lucasQuadRoot_pow_eq_conj_lucasU`,
     `PaperLib.NumberTheory.Pseudoprime.lucasQuadRoot_pow_eq_conj_lucasV`,
     `PaperLib.NumberTheory.Pseudoprime.lucasQuadRoot_pow_eq_conj_Q_pow_sub_one`,
     `PaperLib.NumberTheory.Pseudoprime.IsQuadraticFrobeniusProbablePrime.isLucasProbablePrime`,
     `PaperLib.NumberTheory.Pseudoprime.IsQuadraticFrobeniusProbablePrime.lucasV_add_one`,
     `PaperLib.NumberTheory.Pseudoprime.IsQuadraticFrobeniusProbablePrime.Q_pow_sub_one`,
     and `PaperLib.NumberTheory.Pseudoprime.isQuadraticFrobeniusProbablePrime_7_fib`.
4. **Norm-1 Lucas torus and liar-set bridges**:
   - `PaperLib.NumberTheory.Pseudoprime.finite_quadFrobeniusRing`,
     `PaperLib.NumberTheory.Pseudoprime.exists_unit_half_lucasQuad_of_odd`,
     `PaperLib.NumberTheory.Pseudoprime.isStrongLucasCongruent_iff_mem_strongLucasLiarSet`,
`PaperLib.NumberTheory.Pseudoprime.IsQuadraticFrobeniusProbablePrime.mem_quadraticFrobeniusLiarSet`
     and membership lemmas for `lucasNormOneSubgroup`, `strongLucasLiarSet`,
     `quadraticFrobeniusLiarSet`, and `strongQuadFrobeniusLiarSet`.

## References

* R. Baillie and S. S. Wagstaff, Jr., *Lucas pseudoprimes*, Mathematics of Computation **35**
  (1980), no. 152, 1391–1417, DOI:10.1090/s0025-5718-1980-0583518-6.
* C. Pomerance, J. L. Selfridge, and S. S. Wagstaff, Jr., *The pseudoprimes to $25 \cdot 10^9$*,
  Mathematics of Computation **35** (1980), no. 151, 1003–1026,
  DOI:10.1090/s0025-5718-1980-0572872-7.
* H. C. Williams, *A class of primality tests for trinomials which includes the Lucas-Lehmer
  test*, Pacific Journal of Mathematics **98** (1982), no. 2, 477–494,
  DOI:10.2140/pjm.1982.98.477.
* J. Brillhart, D. H. Lehmer, and J. L. Selfridge, *New primality criteria and factorizations of
  $2^m \pm 1$*, Mathematics of Computation **29** (1975), no. 130, 620–647,
  DOI:10.1090/s0025-5718-1975-0384673-1.
* R. Crandall and C. Pomerance, *Prime Numbers: A Computational Perspective*, Springer, 2001,
  DOI:10.1007/978-1-4684-9316-0.
* H. Riesel, *Prime Numbers and Computer Methods for Factorization*, Birkhäuser, 1985,
  DOI:10.1007/978-1-4757-1089-2.

## Tags

proth theorem, pocklington-lehmer, williams primality, quadratic frobenius test, lucas torus
-/

public section

namespace PaperLib.NumberTheory.Pseudoprime

open PaperLib.NumberTheory.Prime.LucasPratt

/-! ### 0. Internal Bridge Lemmas -/

private lemma cast_nz_jacobi {D : ℤ} {N p : ℕ} (hN : N ≠ 0) (hp : p.Prime)
    (hpN : p ∣ N) (hjac : jacobiSym D N ≠ 0) : (D : ZMod p) ≠ 0 := fun hD0 ↦ by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, rfl⟩ := hpN; have : NeZero m := ⟨fun h ↦ hN (h ▸ mul_zero p)⟩
  have h0 : jacobiSym D p = 0 := by
    rwa [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_zero_iff]
  rw [jacobiSym.mul_right, h0, zero_mul] at hjac; exact hjac rfl

private lemma jacobi_pm_one {D : ℤ} {p : ℕ} [Fact p.Prime] (hD : (D : ZMod p) ≠ 0) :
    jacobiSym D p = 1 ∨ jacobiSym D p = -1 := by
  rw [← jacobiSym.legendreSym.to_jacobiSym]; exact legendreSym.eq_one_or_neg_one p hD

private lemma isUnit_intCast {N : ℕ} {a : ℤ} (hc : Nat.Coprime N a.natAbs) :
    IsUnit (a : ZMod N) := by
  obtain ⟨u, v, huv⟩ :=
    (Int.isCoprime_iff_nat_coprime (a := (N : ℤ)) (b := a)).mpr (by simpa using hc)
  refine IsUnit.of_mul_eq_one (v : ZMod N) ?_
  have h := congrArg (Int.castRingHom (ZMod N)) huv
  have h0 : ((N : ℤ) : ZMod N) = 0 := by simp
  simp only [map_add, map_mul, map_one, eq_intCast, h0, mul_zero, zero_add] at h
  rwa [mul_comm]

private lemma isUnit_two {N : ℕ} (hodd : Odd N) : IsUnit (2 : ZMod N) := by
  simpa using isUnit_intCast (a := 2) (by simpa [Nat.coprime_two_right] using hodd)

private lemma not_sq_jacobi {N : ℕ} {D : ℤ} (hjac : jacobiSym D N = -1) : ¬ IsSquare N := by
  rintro ⟨m, hm⟩; have : NeZero m := ⟨fun h ↦ by rw [h, mul_zero] at hm; simp [hm] at hjac⟩
  rw [hm, jacobiSym.mul_right, ← sq] at hjac; linarith [sq_nonneg (jacobiSym D m)]

/-! ### 1. Proth's Primality Theorem -/

section ProthTheorem

private lemma proth_half {k n : ℕ} (hn : 1 ≤ n) : (k * 2 ^ n + 1) / 2 = k * 2 ^ (n - 1) := by
  rw [show k * 2 ^ n + 1 = 2 * (k * 2 ^ (n - 1)) + 1 by
    nth_rw 1 [← Nat.sub_add_cancel hn]; rw [pow_succ']; ring, Nat.mul_add_div (by decide)]; rfl

/-- **Proth's primality theorem (1878)**: for odd `k`, `1 ≤ n`, `k < 2 ^ n`, `k * 2 ^ n + 1` is
prime iff `∃ a : ZMod (k * 2 ^ n + 1), a ^ (k * 2 ^ (n - 1)) = -1`. -/
theorem prothTheorem_kTwoPowN_primality_iff {k n : ℕ} (hk : Odd k) (hn : 1 ≤ n)
    (hbound : k < 2 ^ n) :
    (k * 2 ^ n + 1).Prime ↔ ∃ a : ZMod (k * 2 ^ n + 1), a ^ (k * 2 ^ (n - 1)) = -1 := by
  refine ⟨fun hp ↦ ?_, fun ⟨a, ha⟩ ↦ Nat.prime_of_proth hk.pos hn hbound a ha⟩
  have : Fact (k * 2 ^ n + 1).Prime := ⟨hp⟩
  have hodd : Odd (k * 2 ^ n + 1) := by
    obtain ⟨t, ht⟩ : 2 ∣ 2 ^ n := by rw [← Nat.sub_add_cancel hn, pow_succ]; exact dvd_mul_left 2 _
    exact ⟨k * t, by rw [ht]; ring⟩
  have hchar : ringChar (ZMod (k * 2 ^ n + 1)) ≠ 2 := fun h ↦
    absurd (by rwa [ZMod.ringChar_zmod_n] at h ▸ hodd) (by decide : ¬ Odd 2)
  obtain ⟨u, hu⟩ := FiniteField.exists_nonsquare (F := ZMod (k * 2 ^ n + 1)) hchar
  have hleg : legendreSym (k * 2 ^ n + 1) (u.val : ℤ) = -1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
    simpa [ZMod.natCast_zmod_val] using hu
  have he := legendreSym.eq_pow (k * 2 ^ n + 1) (u.val : ℤ)
  rw [hleg, Int.cast_neg, Int.cast_one, Int.cast_natCast, ZMod.natCast_zmod_val,
    proth_half hn] at he
  exact ⟨u, he.symm⟩

/-- **Proth's theorem (Jacobi-symbol specialization)** when `jacobiSym a (k * 2 ^ n + 1) = -1`. -/
theorem prothTheorem_jacobiSym_primality_iff {k n : ℕ} (hk : Odd k) (hn : 1 ≤ n)
    (hbound : k < 2 ^ n) (a : ℤ) (hjac : jacobiSym a (k * 2 ^ n + 1) = -1) :
    (k * 2 ^ n + 1).Prime ↔ (a : ZMod (k * 2 ^ n + 1)) ^ (k * 2 ^ (n - 1)) = -1 := by
  refine ⟨fun hp ↦ ?_, fun ha ↦ (prothTheorem_kTwoPowN_primality_iff hk hn hbound).mpr ⟨_, ha⟩⟩
  have : Fact (k * 2 ^ n + 1).Prime := ⟨hp⟩
  have he := legendreSym.eq_pow (k * 2 ^ n + 1) a
  rw [jacobiSym.legendreSym.to_jacobiSym, hjac, Int.cast_neg, Int.cast_one, proth_half hn] at he
  exact he.symm

/-- Positive Proth witness: $3 \cdot 2^2 + 1 = 13$ is prime via $a = 2$. -/
theorem prothTheorem_prime_13 : (3 * 2 ^ 2 + 1).Prime :=
  (prothTheorem_kTwoPowN_primality_iff (k := 3) (n := 2) ⟨1, rfl⟩
    (by decide) (by decide)).mpr ⟨(2 : ZMod 13), by decide⟩

/-- Positive Proth witness: $5 \cdot 2^3 + 1 = 41$ is prime via $a = 3$ with $(3 / 41) = -1$. -/
theorem prothTheorem_prime_41 : (5 * 2 ^ 3 + 1).Prime :=
  (prothTheorem_jacobiSym_primality_iff (k := 5) (n := 3) ⟨2, rfl⟩
    (by decide) (by decide) 3 (by norm_num)).mpr (by decide)

/-- Sharpness counterexample for `k < 2 ^ n`: at `(k, n) = (21, 2)`, `N = 85 = 5 * 17` is
composite while `13 ^ 42 = -1 (mod 85)`. -/
theorem prothTheorem_sharp_85 :
    Odd (21 : ℕ) ∧ 1 ≤ (2 : ℕ) ∧ ¬ ((21 : ℕ) < 2 ^ 2) ∧
      (13 : ZMod (21 * 2 ^ 2 + 1)) ^ (21 * 2 ^ (2 - 1)) = -1 ∧ ¬ (21 * 2 ^ 2 + 1).Prime :=
  ⟨⟨10, rfl⟩, by decide, by decide, by decide, by
    rw [show (21 * 2 ^ 2 + 1 : ℕ) = 5 * 17 by norm_num]
    exact Nat.not_prime_mul (by norm_num) (by norm_num)⟩

end ProthTheorem

/-! ### 2. Pocklington–Lehmer, Williams, and Combined BLS–Williams Certificates -/

section PartialFactorCertificates

/-- **Pocklington–Lehmer partial $(N - 1)$-factorization primality theorem**. -/
theorem pocklingtonLehmer_partialFactor_prime {N F : ℕ}
    (hN : 1 < N) (hdvd : F ∣ N - 1) (hlt : N < (F + 1) ^ 2)
    (hwit : ∀ q : ℕ, q.Prime → q ∣ F →
      ∃ a : ZMod N, a ^ (N - 1) = 1 ∧ IsUnit (a ^ ((N - 1) / q) - 1)) : N.Prime :=
  pocklingtonLehmer_partialFactorNMinus1_isPrime_succ_sq hN hdvd hlt hwit

/-- **Combined BLS–Williams prime-factor congruences** for any prime `p ∣ N`. -/
theorem blsWilliams_primeFactor_dvd {N F₁ F₂ p : ℕ} (hN : 1 < N) (hodd : Odd N)
    (hF₁ : F₁ ∣ N - 1) (hwit₁ : ∀ q : ℕ, q.Prime → q ∣ F₁ →
      ∃ a : ZMod N, a ^ (N - 1) = 1 ∧ IsUnit (a ^ ((N - 1) / q) - 1))
    (hF₂ : F₂ ∣ N + 1) (P Q : ℤ) (hjac : jacobiSym (P ^ 2 - 4 * Q) N = -1)
    (hU : LinearRecurrence.lucasU (P : ZMod N) (Q : ZMod N) (N + 1) = 0)
    (hwit₂ : ∀ q : ℕ, q.Prime → q ∣ F₂ →
      IsUnit (LinearRecurrence.lucasU (P : ZMod N) (Q : ZMod N) ((N + 1) / q)))
    (hp : p.Prime) (hpN : p ∣ N) :
    F₁ ∣ p - 1 ∧ ((F₂ : ℤ) ∣ (p : ℤ) - jacobiSym (P ^ 2 - 4 * Q) p) ∧
      max (F₁ + 1) (F₂ - 1) ≤ p ∧ (jacobiSym (P ^ 2 - 4 * Q) p = 1 →
        Nat.lcm F₁ F₂ ∣ p - 1 ∧ Nat.lcm F₁ F₂ + 1 ≤ p) := by
  have hp2 := hp.two_le; have : Fact p.Prime := ⟨hp⟩
  have h1 := Nat.prime_dvd_sub_one_of_pocklington hN hF₁ hp hpN hwit₁
  have hDp := cast_nz_jacobi (by omega) hp hpN (by rw [hjac]; decide)
  have h2 := lucasNPlus1_primeFactor_dvd hodd hF₂ hp hpN hDp hU hwit₂
  have h2z : (F₂ : ℤ) ∣ (p : ℤ) - jacobiSym (P ^ 2 - 4 * Q) p := by
    rcases jacobi_pm_one hDp with hpos | hneg
    · simp only [hpos, ↓reduceIte] at h2
      have hc := Int.natCast_dvd_natCast.mpr h2
      rw [Nat.cast_sub (by omega), Nat.cast_one] at hc; simpa [hpos] using hc
    · simp only [show jacobiSym (P ^ 2 - 4 * Q) p ≠ 1 by omega, ↓reduceIte] at h2
      simpa [hneg, sub_neg_eq_add] using Int.natCast_dvd_natCast.mpr h2
  have hle1 : F₁ + 1 ≤ p := by have := Nat.le_of_dvd (by omega) h1; omega
  have hle2 : F₂ - 1 ≤ p := by split_ifs at h2 <;> have := Nat.le_of_dvd (by omega) h2 <;> omega
  refine ⟨h1, h2z, max_le hle1 hle2, fun hpos ↦ ?_⟩
  simp only [hpos, ↓reduceIte] at h2
  exact ⟨Nat.lcm_dvd h1 h2, by have := Nat.le_of_dvd (by omega) (Nat.lcm_dvd h1 h2); omega⟩

/-- **Combined Brillhart–Lehmer–Selfridge–Williams $(N - 1, N + 1)$ primality theorem**
($N^{1/3}$ criterion). -/
theorem blsWilliams_combined_partialFactor_prime {N F₁ F₂ : ℕ}
    (hN : 1 < N) (hodd : Odd N) (hF₁ : F₁ ∣ N - 1)
    (hwit₁ : ∀ q : ℕ, q.Prime → q ∣ F₁ →
      ∃ a : ZMod N, a ^ (N - 1) = 1 ∧ IsUnit (a ^ ((N - 1) / q) - 1))
    (hF₂ : F₂ ∣ N + 1) (P Q : ℤ) (hjac : jacobiSym (P ^ 2 - 4 * Q) N = -1)
    (hU : LinearRecurrence.lucasU (P : ZMod N) (Q : ZMod N) (N + 1) = 0)
    (hwit₂ : ∀ q : ℕ, q.Prime → q ∣ F₂ →
      IsUnit (LinearRecurrence.lucasU (P : ZMod N) (Q : ZMod N) ((N + 1) / q)))
    (hcube : N < (max (F₁ + 1) (F₂ - 1)) ^ 3)
    (hlcm : N < max (F₁ + 1) (F₂ - 1) * (Nat.lcm F₁ F₂ + 1)) : N.Prime := by
  let M := max (F₁ + 1) (F₂ - 1); let L := Nat.lcm F₁ F₂
  have hf {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) :
      M ≤ p ∧ (jacobiSym (P ^ 2 - 4 * Q) p = 1 → L + 1 ≤ p) :=
    let h := blsWilliams_primeFactor_dvd hN hodd hF₁ hwit₁ hF₂ P Q hjac hU hwit₂ hp hpN
    ⟨h.2.2.1, fun hp1 ↦ (h.2.2.2 hp1).2⟩
  by_contra hnp
  let p₁ := N.minFac
  have hp₁ : p₁.Prime := Nat.minFac_prime (by omega)
  obtain ⟨m, hmN⟩ := Nat.minFac_dvd N
  have hm1 : 1 < m := by
    rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hm
    · rw [Nat.lt_one_iff.mp hm0, mul_zero] at hmN; omega
    · rw [mul_one] at hmN; exact absurd (hmN ▸ hp₁) hnp
    · exact hm
  let p₂ := m.minFac
  have hp₂ : p₂.Prime := Nat.minFac_prime (by omega)
  obtain ⟨r, hrm⟩ := Nat.minFac_dvd m
  have hN3 : p₁ * p₂ * r = N := by rw [mul_assoc, ← hrm, ← hmN]
  have hp₁N := Nat.minFac_dvd N
  have hp₂N : p₂ ∣ N := dvd_trans (Nat.minFac_dvd m) ⟨p₁, by rw [mul_comm, ← hmN]⟩
  have hr0 : 1 ≤ r := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hN3; omega
  by_cases hr1 : 1 < r
  · let p₃ := r.minFac
    have hp₃ : p₃.Prime := Nat.minFac_prime (by omega)
    have hp₃r := Nat.minFac_dvd r
    have hM3 : M ^ 3 ≤ p₁ * p₂ * r := by
      rw [show M ^ 3 = M * M * M by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul (hf hp₁ hp₁N).1 (hf hp₂ hp₂N).1)
        ((hf hp₃ (dvd_trans hp₃r ⟨p₁ * p₂, by rw [mul_comm, hN3]⟩)).1.trans
          (Nat.le_of_dvd (by omega) hp₃r))
    exact absurd (hN3 ▸ hM3) (not_le.mpr (by simpa [M] using hcube))
  · have hN2 : p₁ * p₂ = N := by simpa [show r = 1 by omega] using hN3
    have hDp₁ := cast_nz_jacobi (zero_lt_one.trans hN).ne' hp₁ hp₁N (by rw [hjac]; decide)
    have hDp₂ := cast_nz_jacobi (zero_lt_one.trans hN).ne' hp₂ hp₂N (by rw [hjac]; decide)
    have : Fact p₁.Prime := ⟨hp₁⟩; have : Fact p₂.Prime := ⟨hp₂⟩
    have : NeZero p₁ := ⟨hp₁.ne_zero⟩; have : NeZero p₂ := ⟨hp₂.ne_zero⟩
    have hmul : jacobiSym (P ^ 2 - 4 * Q) N =
        jacobiSym (P ^ 2 - 4 * Q) p₁ * jacobiSym (P ^ 2 - 4 * Q) p₂ := by
      rw [← hN2, jacobiSym.mul_right]
    rcases jacobi_pm_one hDp₁ with h1 | hm1
    · have hle := Nat.mul_le_mul (hf hp₂ hp₂N).1 ((hf hp₁ hp₁N).2 h1)
      rw [mul_comm p₂ p₁, hN2] at hle
      exact absurd hle (not_le.mpr (by simpa [M, L] using hlcm))
    · have h2 : jacobiSym (P ^ 2 - 4 * Q) p₂ = 1 := by
        rcases jacobi_pm_one hDp₂ with h21 | h2m1 <;>
          [exact h21; (rw [hjac, hm1, h2m1] at hmul; omega)]
      have hle := Nat.mul_le_mul (hf hp₁ hp₁N).1 ((hf hp₂ hp₂N).2 h2)
      rw [hN2] at hle
      exact absurd hle (not_le.mpr (by simpa [M, L] using hlcm))

/-- Concrete $N^{1/3}$ BLS–Williams witness at $N = 101$ (`F₁ = 5, F₂ = 6 < √101`). -/
theorem blsWilliams_prime_101 :
    (101 : ℕ).Prime ∧ (5 : ℝ) < Real.sqrt (101 : ℝ) ∧ (6 : ℝ) < Real.sqrt (101 : ℝ) ∧
      101 < max (5 + 1) (6 - 1) ^ 3 ∧ 101 < max (5 + 1) (6 - 1) * (Nat.lcm 5 6 + 1) := by
  have hU (n : ℕ) : LinearRecurrence.lucasU ((1 : ℤ) : ZMod 101) ((3 : ℤ) : ZMod 101) n =
      ((Nat.lucasModPair 1 3 101 n).1 : ZMod 101) := by
    rw [← Nat.natCast_lucasModPair_fst (1 : ℤ) (3 : ℤ) 101 n]
  have hp : (101 : ℕ).Prime := blsWilliams_combined_partialFactor_prime (N := 101) (F₁ := 5)
    (F₂ := 6) (by decide) ⟨50, rfl⟩ (by decide) (fun q hq hq5 ↦ by
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hq5
      exact ⟨(2 : ZMod 101), by decide, by
        rw [show (2 : ZMod 101) ^ ((101 - 1) / 5) - 1 = 94 by decide]
        exact (ZMod.isUnit_iff_coprime 94 101).mpr (by decide)⟩)
    (by decide) (P := 1) (Q := 3) (by norm_num)
    (by rw [show (101 + 1 : ℕ) = 102 by decide, hU 102]; decide) (fun q hq hq6 ↦ by
      rcases hq.dvd_mul.mp (show q ∣ 2 * 3 by simpa using hq6) with h2 | h3
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2
        rw [show (101 + 1) / 2 = 51 by decide, hU 51,
          show (Nat.lucasModPair 1 3 101 51).1 = 85 by decide]
        exact (ZMod.isUnit_iff_coprime 85 101).mpr (by decide)
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3
        rw [show (101 + 1) / 3 = 34 by decide, hU 34,
          show (Nat.lucasModPair 1 3 101 34).1 = 2 by decide]
        exact (ZMod.isUnit_iff_coprime 2 101).mpr (by decide))
    (by decide) (by decide)
  exact ⟨hp, Real.lt_sqrt (by norm_num) |>.mpr (by norm_num),
    Real.lt_sqrt (by norm_num) |>.mpr (by norm_num), by decide, by decide⟩

end PartialFactorCertificates

/-! ### 3. Grantham's Quadratic Frobenius Ring-Structure Invariants -/

section QuadraticFrobeniusInvariants

/-- Grantham's **Quadratic Frobenius probable prime** predicate for `(P, Q)` and `N`. -/
@[expose] def IsQuadraticFrobeniusProbablePrime (P Q : ℤ) (N : ℕ) : Prop :=
  1 < N ∧ Odd N ∧ Nat.Coprime N (2 * Q * (P ^ 2 - 4 * Q)).natAbs ∧
    jacobiSym (P ^ 2 - 4 * Q) N = -1 ∧
    lucasQuadRoot N (P : ZMod N) (Q : ZMod N) ^ N = lucasQuadConj N (P : ZMod N) (Q : ZMod N)

/-- Definitional equality for `IsQuadraticFrobeniusProbablePrime`. -/
theorem isQuadraticFrobeniusProbablePrime_def (P Q : ℤ) (N : ℕ) :
    IsQuadraticFrobeniusProbablePrime P Q N = (1 < N ∧ Odd N ∧
      Nat.Coprime N (2 * Q * (P ^ 2 - 4 * Q)).natAbs ∧ jacobiSym (P ^ 2 - 4 * Q) N = -1 ∧
      lucasQuadRoot N (P : ZMod N) (Q : ZMod N) ^ N =
        lucasQuadConj N (P : ZMod N) (Q : ZMod N)) := rfl

/-- Unfolding equivalence for `IsQuadraticFrobeniusProbablePrime`. -/
@[grind =]
theorem isQuadraticFrobeniusProbablePrime_iff {P Q : ℤ} {N : ℕ} :
    IsQuadraticFrobeniusProbablePrime P Q N ↔ 1 < N ∧ Odd N ∧
      Nat.Coprime N (2 * Q * (P ^ 2 - 4 * Q)).natAbs ∧ jacobiSym (P ^ 2 - 4 * Q) N = -1 ∧
      lucasQuadRoot N (P : ZMod N) (Q : ZMod N) ^ N =
        lucasQuadConj N (P : ZMod N) (Q : ZMod N) := Iff.rfl

/-- `0` is not a quadratic Frobenius probable prime for any parameters `(P, Q)`. -/
theorem not_isQuadraticFrobeniusProbablePrime_zero (P Q : ℤ) :
    ¬ IsQuadraticFrobeniusProbablePrime P Q 0 := fun h ↦ absurd h.1 (by decide)

/-- `1` is not a quadratic Frobenius probable prime for any parameters `(P, Q)`. -/
theorem not_isQuadraticFrobeniusProbablePrime_one (P Q : ℤ) :
    ¬ IsQuadraticFrobeniusProbablePrime P Q 1 := fun h ↦ absurd h.1 (by decide)

/-- `2` is not a quadratic Frobenius probable prime for any parameters `(P, Q)`. -/
theorem not_isQuadraticFrobeniusProbablePrime_two (P Q : ℤ) :
    ¬ IsQuadraticFrobeniusProbablePrime P Q 2 := fun h ↦ absurd h.2.1 (by decide)

/-- **Prime soundness of QFT**: odd primes `p` with `¬ (p : ℤ) ∣ Q` and
`jacobiSym (P ^ 2 - 4 * Q) p = -1` satisfy `IsQuadraticFrobeniusProbablePrime P Q p`. -/
theorem Prime.isQuadraticFrobeniusProbablePrime {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {P Q : ℤ} (hpQ : ¬ (p : ℤ) ∣ Q) (hjac : jacobiSym (P ^ 2 - 4 * Q) p = -1) :
    IsQuadraticFrobeniusProbablePrime P Q p := by
  have : Fact p.Prime := ⟨hp⟩; have hpD :=
    cast_nz_jacobi hp.ne_zero hp dvd_rfl (by rw [hjac]; decide)
  have hcop : Nat.Coprime p (2 * Q * (P ^ 2 - 4 * Q)).natAbs :=
    hp.coprime_iff_not_dvd.mpr fun hd ↦ by
    have hpz := Nat.prime_iff_prime_int.mp hp
    rcases hpz.dvd_or_dvd (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd)) with h2q | hD
    · rcases hpz.dvd_or_dvd h2q with h2 | hQ
      · exact hodd.not_two_dvd_nat ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          (Int.natCast_dvd_natCast.mp h2) ▸ dvd_rfl)
      · exact hpQ hQ
    · exact hpD ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hD)
  refine ⟨hp.one_lt, hodd, hcop, hjac, ?_⟩
  let Pp : ZMod p := P; let Qp : ZMod p := Q
  let α := lucasQuadRoot p Pp Qp; let β := lucasQuadConj p Pp Qp
  have : CharP (LucasQuadraticRing p Pp Qp) p :=
    charP_of_injective_ringHom (lucasQuadMap_injective p Pp Qp) p
  have hsum : α ^ p + β ^ p = α + β := by
    rw [← add_pow_char, lucasQuadRoot_add_conj, ← map_pow, ZMod.pow_card]
  have hsub : α ^ p - β ^ p = -(α - β) := by
    have heuler : ((P ^ 2 - 4 * Q : ℤ) : ZMod p) ^ (p / 2) = -1 := by
      rw [← legendreSym.eq_pow, jacobiSym.legendreSym.to_jacobiSym, hjac]; simp
    have hD : Pp ^ 2 - 4 * Qp = ((P ^ 2 - 4 * Q : ℤ) : ZMod p) := by
      simp only [Pp, Qp]; push_cast; rfl
    rw [← sub_pow_char, congrArg ((α - β) ^ ·) (Nat.two_mul_div_two_add_one_of_odd hodd).symm,
      pow_succ, pow_mul, lucasQuad_sub_sq, hD, ← map_pow, heuler, map_neg, map_one]; ring
  have h2u : IsUnit (2 : LucasQuadraticRing p Pp Qp) := by
    simpa [map_ofNat] using (isUnit_two hodd).map (lucasQuadMap p Pp Qp)
  exact h2u.mul_left_cancel (by linear_combination hsum + hsub)

private lemma lq_indep (N : ℕ) (P Q c₀ c₁ : ZMod N)
    (h : lucasQuadMap N P Q c₀ + lucasQuadMap N P Q c₁ * lucasQuadRoot N P Q = 0) :
    c₀ = 0 ∧ c₁ = 0 := by
  by_cases hN1 : N = 1
  · subst hN1; exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr hN1
    let g : Polynomial (ZMod N) := Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X
    have hg0 : g ∈ Ideal.span {lucasCharPoly P Q} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]; simpa [g, lucasQuadMap_def, lucasQuadRoot_def] using h
    have hg_zero : g = 0 := by
      by_contra hgne; obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hg0
      have hmul : (lucasCharPoly P Q).leadingCoeff * q.leadingCoeff ≠ 0 := by
        rw [(lucasCharPoly_monic P Q).leadingCoeff, one_mul]
        exact Polynomial.leadingCoeff_ne_zero.mpr fun hq0 ↦ hgne (by simp [hq, hq0])
      have hle : (lucasCharPoly P Q).natDegree ≤ g.natDegree := by
        rw [hq, Polynomial.natDegree_mul' hmul]; omega
      have hdeg : g.natDegree ≤ 1 := le_trans (Polynomial.natDegree_add_le _ _)
        (max_le (by rw [Polynomial.natDegree_C]; omega)
          (le_trans (Polynomial.natDegree_C_mul_le _ _) (by rw [Polynomial.natDegree_X])))
      rw [lucasCharPoly_natDegree] at hle; omega
    exact ⟨by simpa [g] using congrArg (fun p : Polynomial (ZMod N) ↦ p.coeff 0) hg_zero,
      by simpa [g] using congrArg (fun p : Polynomial (ZMod N) ↦ p.coeff 1) hg_zero⟩

private lemma lq_inj (N : ℕ) (P Q : ZMod N) : Function.Injective (lucasQuadMap N P Q) :=
  (injective_iff_map_eq_zero _).mpr fun c hc ↦ (lq_indep N P Q c 0 (by simpa using hc)).1

private lemma lq_pow_U (N : ℕ) (P Q : ZMod N) : ∀ k : ℕ, 1 ≤ k →
    lucasQuadRoot N P Q ^ k =
      lucasQuadMap N P Q (LinearRecurrence.lucasU P Q k) * lucasQuadRoot N P Q -
      lucasQuadMap N P Q (Q * LinearRecurrence.lucasU P Q (k - 1))
  | 0, hk => absurd hk (by omega)
  | 1, _ => by simp
  | 2, _ => by
    have hm := lucasQuadRoot_mul_conj N P Q
    rw [eq_sub_of_add_eq' (lucasQuadRoot_add_conj N P Q)] at hm
    simpa [LinearRecurrence.lucasU_two, LinearRecurrence.lucasU_one] using
      (by linear_combination -hm :
        lucasQuadRoot N P Q ^ 2 =
          lucasQuadMap N P Q P * lucasQuadRoot N P Q - lucasQuadMap N P Q Q)
  | k + 3, _ => by
    have ih := lq_pow_U N P Q (k + 2) (by omega); have h2 := lq_pow_U N P Q 2 (by omega)
    rw [show k + 2 - 1 = k + 1 by omega] at ih
    simp only [LinearRecurrence.lucasU_two, LinearRecurrence.lucasU_one, mul_one,
      Nat.reduceSub] at h2
    rw [show lucasQuadRoot N P Q ^ (k + 3) = lucasQuadRoot N P Q * lucasQuadRoot N P Q ^ (k + 2)
      by ring, ih, mul_sub, mul_left_comm, ← sq, h2, show k + 3 - 1 = k + 2 by omega,
      LinearRecurrence.lucasU_add_two P Q (k + 1)]
    simp only [map_sub, map_mul]; ring

private lemma cast_lucasU {R : Type*} [CommRing R] (P Q : ℤ) (n : ℕ) :
    ((LinearRecurrence.lucasU P Q n : ℤ) : R) = LinearRecurrence.lucasU (P : R) (Q : R) n :=
  LinearRecurrence.intCast_lucasU P Q n

private lemma cast_lucasV {R : Type*} [CommRing R] (P Q : ℤ) (n : ℕ) :
    ((LinearRecurrence.lucasV P Q n : ℤ) : R) = LinearRecurrence.lucasV (P : R) (Q : R) n :=
  LinearRecurrence.intCast_lucasV P Q n

private noncomputable def lq_conjEndo (N : ℕ) (P Q : ZMod N) :
    LucasQuadraticRing N P Q →+* LucasQuadraticRing N P Q :=
  Ideal.Quotient.lift (Ideal.span {lucasCharPoly P Q})
    (Polynomial.eval₂RingHom (lucasQuadMap N P Q) (lucasQuadConj N P Q)) fun f hf ↦ by
      obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf
      rw [map_mul, show Polynomial.eval₂RingHom (lucasQuadMap N P Q) (lucasQuadConj N P Q)
          (lucasCharPoly P Q) = 0 by
        simp only [Polynomial.coe_eval₂RingHom, lucasCharPoly_def, Polynomial.eval₂_add,
          Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_mul,
          Polynomial.eval₂_C]
        rw [← lucasQuadRoot_add_conj N P Q, ← lucasQuadRoot_mul_conj N P Q]; ring, zero_mul]

private lemma lq_conj_pow {N : ℕ} {P Q : ZMod N}
    (hpow : lucasQuadRoot N P Q ^ N = lucasQuadConj N P Q) :
    lucasQuadConj N P Q ^ N = lucasQuadRoot N P Q := by
  have h := congrArg (lq_conjEndo N P Q) hpow
  have hr : lq_conjEndo N P Q (lucasQuadRoot N P Q) = lucasQuadConj N P Q := by
    simp [lq_conjEndo, lucasQuadRoot_def]
  have hc : lq_conjEndo N P Q (lucasQuadConj N P Q) = lucasQuadRoot N P Q := by
    rw [eq_sub_of_add_eq' (lucasQuadRoot_add_conj N P Q), map_sub,
      show lq_conjEndo N P Q (lucasQuadMap N P Q P) = lucasQuadMap N P Q P by
        simp [lq_conjEndo, lucasQuadMap_def], hr]
    exact (eq_sub_of_add_eq (lucasQuadRoot_add_conj N P Q)).symm
  rwa [map_pow, hr, hc] at h

/-- **Lucas $U_{N+1}$ invariant**: `lucasQuadRoot N P Q ^ N = lucasQuadConj N P Q` implies
`U_{N+1}(P, Q) ≡ 0 (mod N)`. -/
theorem lucasQuadRoot_pow_eq_conj_lucasU {N : ℕ} {P Q : ℤ}
    (hpow : lucasQuadRoot N (P : ZMod N) (Q : ZMod N) ^ N =
      lucasQuadConj N (P : ZMod N) (Q : ZMod N)) :
    ((LinearRecurrence.lucasU P Q (N + 1) : ℤ) : ZMod N) = 0 := by
  have hlin := lq_pow_U N (P : ZMod N) (Q : ZMod N) (N + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hlin
  rw [show lucasQuadRoot N (P : ZMod N) (Q : ZMod N) ^ (N + 1) =
      lucasQuadMap N (P : ZMod N) (Q : ZMod N) (Q : ZMod N) by
    rw [pow_succ, hpow, mul_comm, lucasQuadRoot_mul_conj]] at hlin
  have hzero : lucasQuadMap N (P : ZMod N) (Q : ZMod N)
      (-((Q : ZMod N) * LinearRecurrence.lucasU (P : ZMod N) (Q : ZMod N) N) - (Q : ZMod N)) +
      lucasQuadMap N (P : ZMod N) (Q : ZMod N)
        (LinearRecurrence.lucasU (P : ZMod N) (Q : ZMod N) (N + 1)) *
        lucasQuadRoot N (P : ZMod N) (Q : ZMod N) = 0 := by
    simp only [map_sub, map_neg]; linear_combination -hlin
  rw [cast_lucasU]; exact (lq_indep N (P : ZMod N) (Q : ZMod N) _ _ hzero).2

/-- **Lucas $V_{N+1}$ invariant**: `lucasQuadRoot N P Q ^ N = lucasQuadConj N P Q` implies
`V_{N+1}(P, Q) ≡ 2 * Q (mod N)`. -/
theorem lucasQuadRoot_pow_eq_conj_lucasV {N : ℕ} {P Q : ℤ}
    (hpow : lucasQuadRoot N (P : ZMod N) (Q : ZMod N) ^ N =
      lucasQuadConj N (P : ZMod N) (Q : ZMod N)) :
    ((LinearRecurrence.lucasV P Q (N + 1) : ℤ) : ZMod N) = 2 * (Q : ZMod N) := by
  have hV := lucasQuad_lucasV N (P : ZMod N) (Q : ZMod N) (N + 1)
  rw [show lucasQuadRoot N (P : ZMod N) (Q : ZMod N) ^ (N + 1) +
      lucasQuadConj N (P : ZMod N) (Q : ZMod N) ^ (N + 1) =
      lucasQuadMap N (P : ZMod N) (Q : ZMod N) (2 * (Q : ZMod N)) by
    rw [pow_succ, pow_succ, hpow, lq_conj_pow hpow, mul_comm (lucasQuadConj _ _ _),
      lucasQuadRoot_mul_conj, map_mul, map_ofNat]; ring] at hV
  rw [cast_lucasV]; exact lq_inj N (P : ZMod N) (Q : ZMod N) hV

/-- **Euler–Fermat norm invariant**: `(Q : ZMod N) ^ (N - 1) = 1` when `1 ≤ N`, `Coprime N Q`,
and `lucasQuadRoot N P Q ^ N = lucasQuadConj N P Q`. -/
theorem lucasQuadRoot_pow_eq_conj_Q_pow_sub_one {N : ℕ} (hN : 1 ≤ N) {P Q : ℤ}
    (hcop : Nat.Coprime N Q.natAbs)
    (hpow : lucasQuadRoot N (P : ZMod N) (Q : ZMod N) ^ N =
      lucasQuadConj N (P : ZMod N) (Q : ZMod N)) :
    (Q : ZMod N) ^ (N - 1) = 1 := by
  have hQN : lucasQuadMap N (P : ZMod N) (Q : ZMod N) ((Q : ZMod N) ^ N) =
      lucasQuadMap N (P : ZMod N) (Q : ZMod N) (Q : ZMod N) := by
    rw [map_pow, ← lucasQuadRoot_mul_conj N (P : ZMod N) (Q : ZMod N), mul_pow, hpow,
      lq_conj_pow hpow, mul_comm]
  apply (isUnit_intCast hcop).mul_right_cancel
  rw [← pow_succ, Nat.sub_add_cancel hN, lq_inj N (P : ZMod N) (Q : ZMod N) hQN, one_mul]

/-- Every quadratic Frobenius probable prime is a standard Lucas probable prime. -/
theorem IsQuadraticFrobeniusProbablePrime.isLucasProbablePrime {P Q : ℤ} {N : ℕ}
    (h : IsQuadraticFrobeniusProbablePrime P Q N) : Nat.IsLucasProbablePrime P Q N :=
  ⟨h.1, h.2.1, h.2.2.2.1, lucasQuadRoot_pow_eq_conj_lucasU h.2.2.2.2⟩

/-- The Lucas-$V_{N+1}$ invariant for `IsQuadraticFrobeniusProbablePrime P Q N`. -/
theorem IsQuadraticFrobeniusProbablePrime.lucasV_add_one {P Q : ℤ} {N : ℕ}
    (h : IsQuadraticFrobeniusProbablePrime P Q N) :
    ((LinearRecurrence.lucasV P Q (N + 1) : ℤ) : ZMod N) = 2 * (Q : ZMod N) :=
  lucasQuadRoot_pow_eq_conj_lucasV h.2.2.2.2

/-- The Euler–Fermat norm invariant `(Q : ZMod N) ^ (N - 1) = 1`. -/
theorem IsQuadraticFrobeniusProbablePrime.Q_pow_sub_one {P Q : ℤ} {N : ℕ}
    (h : IsQuadraticFrobeniusProbablePrime P Q N) : (Q : ZMod N) ^ (N - 1) = 1 :=
  lucasQuadRoot_pow_eq_conj_Q_pow_sub_one (Nat.le_of_lt h.1) (h.2.2.1.coprime_dvd_right
    (by rw [Int.natAbs_mul,
      Int.natAbs_mul]; exact dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _)))
    h.2.2.2.2

/-- Positive quadratic Frobenius witness at Fibonacci parameters `(1, -1)` and prime `p = 7`. -/
theorem isQuadraticFrobeniusProbablePrime_7_fib : IsQuadraticFrobeniusProbablePrime 1 (-1) 7 :=
  Prime.isQuadraticFrobeniusProbablePrime (by decide) ⟨3, rfl⟩ (by decide) (by norm_num)

end QuadraticFrobeniusInvariants

/-! ### 4. Norm-1 Lucas Torus, Strong-Lucas / QFT Liar Bounds, and Baillie–PSW -/

section LiarBoundsAndBailliePSW

/-- Quadratic Frobenius ring `R_D(N) = (ℤ/Nℤ)[x]/(x^2 - D)` via `QuadraticAlgebra`. -/
abbrev quadFrobeniusRing (N : ℕ) (D : ℤ) : Type := QuadraticAlgebra (ZMod N) (D : ZMod N) 0

/-- For `N ≠ 0`, the quadratic Frobenius ring `quadFrobeniusRing N D` is finite. -/
theorem finite_quadFrobeniusRing (N : ℕ) [NeZero N] (D : ℤ) : Finite (quadFrobeniusRing N D) :=
  Finite.of_injective (fun z : quadFrobeniusRing N D ↦ (z.re, z.im)) fun _ _ h ↦
    QuadraticAlgebra.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Conjugation automorphism `α ↦ star α` on `(quadFrobeniusRing N D)ˣ`. -/
@[expose] def quadFrobeniusConjHom (N : ℕ) (D : ℤ) :
    (quadFrobeniusRing N D)ˣ →* (quadFrobeniusRing N D)ˣ :=
  Units.map (QuadraticAlgebra.starAlgEquiv :
    quadFrobeniusRing N D ≃ₐ[ZMod N] quadFrobeniusRing N D).toMonoidHom

/-- Definitional equality for `quadFrobeniusConjHom`. -/
theorem quadFrobeniusConjHom_def (N : ℕ) (D : ℤ) : quadFrobeniusConjHom N D =
    Units.map (QuadraticAlgebra.starAlgEquiv :
      quadFrobeniusRing N D ≃ₐ[ZMod N] quadFrobeniusRing N D).toMonoidHom := rfl

/-- Underlying value of `quadFrobeniusConjHom N D α` is `star (α : quadFrobeniusRing N D)`. -/
@[simp] theorem quadFrobeniusConjHom_val {N : ℕ} {D : ℤ} (α : (quadFrobeniusRing N D)ˣ) :
    ((quadFrobeniusConjHom N D α : (quadFrobeniusRing N D)ˣ) : quadFrobeniusRing N D) =
      star (α : quadFrobeniusRing N D) := rfl

/-- Conjugation on `(quadFrobeniusRing N D)ˣ` is an involution. -/
@[simp] theorem quadFrobeniusConjHom_involutive {N : ℕ} {D : ℤ} (α : (quadFrobeniusRing N D)ˣ) :
    quadFrobeniusConjHom N D (quadFrobeniusConjHom N D α) = α := Units.ext (by simp)

/-- The norm-1 Lucas torus subgroup `{ γ ∈ R_D(N)ˣ | norm(γ) = 1 }`. -/
@[expose] def lucasNormOneSubgroup (N : ℕ) (D : ℤ) : Subgroup (quadFrobeniusRing N D)ˣ :=
  (Units.map (QuadraticAlgebra.norm (R := ZMod N) (a := (D : ZMod N)) (b := 0))).ker

/-- Definitional equality for `lucasNormOneSubgroup`. -/
theorem lucasNormOneSubgroup_def (N : ℕ) (D : ℤ) : lucasNormOneSubgroup N D =
    (Units.map (QuadraticAlgebra.norm (R := ZMod N) (a := (D : ZMod N)) (b := 0))).ker := rfl

/-- Membership in `lucasNormOneSubgroup N D` iff `(γ : quadFrobeniusRing N D).norm = 1`. -/
@[simp] theorem mem_lucasNormOneSubgroup_iff {N : ℕ} {D : ℤ} {γ : (quadFrobeniusRing N D)ˣ} :
    γ ∈ lucasNormOneSubgroup N D ↔ (γ : quadFrobeniusRing N D).norm = 1 := by
  rw [lucasNormOneSubgroup_def, MonoidHom.mem_ker, Units.ext_iff]; rfl

/-- Membership in `lucasNormOneSubgroup` expressed via `γ * star γ = 1`. -/
theorem mem_lucasNormOneSubgroup_iff_mul_star {N : ℕ} {D : ℤ} {γ : (quadFrobeniusRing N D)ˣ} :
    γ ∈ lucasNormOneSubgroup N D ↔
      (γ : quadFrobeniusRing N D) * star (γ : quadFrobeniusRing N D) = 1 := by
  rw [mem_lucasNormOneSubgroup_iff, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  exact ⟨fun h ↦ by rw [h, map_one],
    fun h ↦ QuadraticAlgebra.algebraMap_injective (by simpa using h)⟩

/-- `1` belongs to `lucasNormOneSubgroup N D`. -/
@[simp high]
theorem one_mem_lucasNormOneSubgroup (N : ℕ) (D : ℤ) :
    (1 : (quadFrobeniusRing N D)ˣ) ∈ lucasNormOneSubgroup N D :=
  (lucasNormOneSubgroup N D).one_mem

/-- `-1` belongs to `lucasNormOneSubgroup N D`. -/
@[simp high]
theorem neg_one_mem_lucasNormOneSubgroup (N : ℕ) (D : ℤ) :
    (-1 : (quadFrobeniusRing N D)ˣ) ∈ lucasNormOneSubgroup N D := by
  rw [mem_lucasNormOneSubgroup_iff]
  simp [QuadraticAlgebra.norm_def, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- Strong Lucas liar set in `(quadFrobeniusRing N D)ˣ`. -/
@[expose] def strongLucasLiarSet (N : ℕ) (D : ℤ) : Set (quadFrobeniusRing N D)ˣ :=
  {γ : (quadFrobeniusRing N D)ˣ | γ ∈ lucasNormOneSubgroup N D ∧ (γ ^ ordCompl[2] (N + 1) = 1 ∨
    ∃ r < (N + 1).factorization 2, γ ^ (2 ^ r * ordCompl[2] (N + 1)) = -1)}

/-- Definitional equality for `strongLucasLiarSet`. -/
theorem strongLucasLiarSet_def (N : ℕ) (D : ℤ) : strongLucasLiarSet N D =
    {γ : (quadFrobeniusRing N D)ˣ | γ ∈ lucasNormOneSubgroup N D ∧ (γ ^ ordCompl[2] (N + 1) = 1 ∨
      ∃ r < (N + 1).factorization 2, γ ^ (2 ^ r * ordCompl[2] (N + 1)) = -1)} := rfl

/-- Membership characterization for `strongLucasLiarSet`. -/
@[grind =]
theorem mem_strongLucasLiarSet_iff {N : ℕ} {D : ℤ} {γ : (quadFrobeniusRing N D)ˣ} :
    γ ∈ strongLucasLiarSet N D ↔ γ ∈ lucasNormOneSubgroup N D ∧ (γ ^ ordCompl[2] (N + 1) = 1 ∨
      ∃ r < (N + 1).factorization 2, γ ^ (2 ^ r * ordCompl[2] (N + 1)) = -1) := Iff.rfl

/-- `1` belongs to `strongLucasLiarSet N D`. -/
@[simp high]
theorem one_mem_strongLucasLiarSet (N : ℕ) (D : ℤ) :
    (1 : (quadFrobeniusRing N D)ˣ) ∈ strongLucasLiarSet N D :=
  ⟨one_mem_lucasNormOneSubgroup N D, Or.inl (one_pow _)⟩

/-- For odd `N`, `-1` belongs to `strongLucasLiarSet N D`. -/
@[simp high]
theorem neg_one_mem_strongLucasLiarSet {N : ℕ} (hodd : Odd N) (D : ℤ) :
    (-1 : (quadFrobeniusRing N D)ˣ) ∈ strongLucasLiarSet N D := by
  refine ⟨neg_one_mem_lucasNormOneSubgroup N D, Or.inr ⟨0, ?_, ?_⟩⟩
  · exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (Nat.succ_ne_zero N)).mp
      (even_iff_two_dvd.mp (hodd.add_odd odd_one))
  · have hndvd : ¬ 2 ∣ ordCompl[2] (N + 1) :=
      Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero N)
    have hd_odd : Odd (ordCompl[2] (N + 1)) := Nat.odd_iff.mpr (by omega)
    rw [pow_zero, one_mul, hd_odd.neg_one_pow]

/-- Quadratic Frobenius liar set: units `α` satisfying `α ^ N = star α`. -/
@[expose] def quadraticFrobeniusLiarSet (N : ℕ) (D : ℤ) : Set (quadFrobeniusRing N D)ˣ :=
  {α : (quadFrobeniusRing N D)ˣ |
    (α : quadFrobeniusRing N D) ^ N = star (α : quadFrobeniusRing N D)}

/-- Definitional equality for `quadraticFrobeniusLiarSet`. -/
theorem quadraticFrobeniusLiarSet_def (N : ℕ) (D : ℤ) : quadraticFrobeniusLiarSet N D =
    {α : (quadFrobeniusRing N D)ˣ |
      (α : quadFrobeniusRing N D) ^ N = star (α : quadFrobeniusRing N D)} := rfl

/-- Membership characterization for `quadraticFrobeniusLiarSet`. -/
@[simp, grind =]
theorem mem_quadraticFrobeniusLiarSet_iff {N : ℕ} {D : ℤ} {α : (quadFrobeniusRing N D)ˣ} :
    α ∈ quadraticFrobeniusLiarSet N D ↔
      (α : quadFrobeniusRing N D) ^ N = star (α : quadFrobeniusRing N D) := Iff.rfl

/-- `1` belongs to `quadraticFrobeniusLiarSet N D`. -/
@[simp high]
theorem one_mem_quadraticFrobeniusLiarSet (N : ℕ) (D : ℤ) :
    (1 : (quadFrobeniusRing N D)ˣ) ∈ quadraticFrobeniusLiarSet N D := by
  simp

/-- Strong Quadratic Frobenius liar set: `α ∈ quadraticFrobeniusLiarSet N D` with
`α / conj α ∈ strongLucasLiarSet N D`. -/
@[expose] def strongQuadFrobeniusLiarSet (N : ℕ) (D : ℤ) : Set (quadFrobeniusRing N D)ˣ :=
  {α : (quadFrobeniusRing N D)ˣ | α ∈ quadraticFrobeniusLiarSet N D ∧
    α / quadFrobeniusConjHom N D α ∈ strongLucasLiarSet N D}

/-- Definitional equality for `strongQuadFrobeniusLiarSet`. -/
theorem strongQuadFrobeniusLiarSet_def (N : ℕ) (D : ℤ) : strongQuadFrobeniusLiarSet N D =
    {α : (quadFrobeniusRing N D)ˣ | α ∈ quadraticFrobeniusLiarSet N D ∧
      α / quadFrobeniusConjHom N D α ∈ strongLucasLiarSet N D} := rfl

/-- Membership characterization for `strongQuadFrobeniusLiarSet`. -/
@[simp, grind =]
theorem mem_strongQuadFrobeniusLiarSet_iff {N : ℕ} {D : ℤ} {α : (quadFrobeniusRing N D)ˣ} :
    α ∈ strongQuadFrobeniusLiarSet N D ↔ α ∈ quadraticFrobeniusLiarSet N D ∧
      α / quadFrobeniusConjHom N D α ∈ strongLucasLiarSet N D := Iff.rfl

/-- `1` belongs to `strongQuadFrobeniusLiarSet N D`. -/
@[simp high]
theorem one_mem_strongQuadFrobeniusLiarSet (N : ℕ) (D : ℤ) :
    (1 : (quadFrobeniusRing N D)ˣ) ∈ strongQuadFrobeniusLiarSet N D := by
  simp

private abbrev QF := quadFrobeniusRing

private abbrev L1 := lucasNormOneSubgroup

private abbrev QFC := quadFrobeniusConjHom

private abbrev SLL := strongLucasLiarSet

private abbrev SQFL := strongQuadFrobeniusLiarSet


private lemma two_mul_inv_zmod_of_odd {N : ℕ} (hodd : Odd N) :
    (2 : ZMod N) * (2 : ZMod N)⁻¹ = 1 := by
  by_cases hN1 : N = 1
  · subst hN1; exact Subsingleton.elim _ _
  · have h3 : 2 < N := by obtain ⟨k, rfl⟩ := hodd; omega
    have h2v : (2 : ZMod N).val = 2 := by simpa using ZMod.val_natCast_of_lt (n := N) h3
    rw [ZMod.mul_inv_eq_gcd, h2v,
      (Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat).gcd_eq_one, Nat.cast_one]

private noncomputable def lucasQuadToQuadFrobeniusHom (N : ℕ) (hodd : Odd N) (P Q : ℤ) :
    LucasQuadraticRing N (P : ZMod N) (Q : ZMod N) →+* QF N (P ^ 2 - 4 * Q) :=
  Ideal.Quotient.lift (Ideal.span {lucasCharPoly (P : ZMod N) (Q : ZMod N)})
    (Polynomial.eval₂RingHom (algebraMap (ZMod N) (QF N (P ^ 2 - 4 * Q)))
      ⟨(2 : ZMod N)⁻¹ * (P : ZMod N), (2 : ZMod N)⁻¹⟩) fun f hf ↦ by
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf
    rw [map_mul, show Polynomial.eval₂RingHom
        (algebraMap (ZMod N) (QF N (P ^ 2 - 4 * Q)))
        ⟨(2 : ZMod N)⁻¹ * (P : ZMod N), (2 : ZMod N)⁻¹⟩
        (lucasCharPoly (P : ZMod N) (Q : ZMod N)) = 0 by
      have h2 := two_mul_inv_zmod_of_odd hodd
      have h4 : (2 * (2 : ZMod N)⁻¹) ^ 2 = 1 := by rw [h2, one_pow]
      simp only [Polynomial.coe_eval₂RingHom, lucasCharPoly_def, Polynomial.eval₂_add,
        Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_mul,
        Polynomial.eval₂_C]
      ext
      · simp only [sq, QuadraticAlgebra.re_add, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul,
          QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.re_zero,
          Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
        linear_combination ((P : ZMod N) ^ 2 * (2 : ZMod N)⁻¹) * h2 - (Q : ZMod N) * h4
      · simp only [sq, QuadraticAlgebra.im_add, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul,
          QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, zero_mul, add_zero,
          QuadraticAlgebra.im_zero]
        linear_combination ((P : ZMod N) * (2 : ZMod N)⁻¹) * h2, zero_mul]

private noncomputable def quadFrobeniusToLucasQuadHom (N : ℕ) (P Q : ℤ) :
    QF N (P ^ 2 - 4 * Q) →+* LucasQuadraticRing N (P : ZMod N) (Q : ZMod N) where
  toFun z := lucasQuadMap N (P : ZMod N) (Q : ZMod N) z.re +
    lucasQuadMap N (P : ZMod N) (Q : ZMod N) z.im *
      (lucasQuadRoot N (P : ZMod N) (Q : ZMod N) - lucasQuadConj N (P : ZMod N) (Q : ZMod N))
  map_one' := by
    rw [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, map_one, map_zero, zero_mul, add_zero]
  map_zero' := by
    rw [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, map_zero, zero_mul, add_zero]
  map_add' z w := by simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]; ring
  map_mul' z w := by
    have hsq := lucasQuad_sub_sq N (P : ZMod N) (Q : ZMod N)
    rw [show (P : ZMod N) ^ 2 - 4 * (Q : ZMod N) = ((P ^ 2 - 4 * Q : ℤ) : ZMod N) by
      push_cast; rfl] at hsq
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero,
      map_add, map_mul]
    rw [← hsq]
    ring

/-- Explicit ring isomorphism `LucasQuadraticRing N P Q ≃+* quadFrobeniusRing N (P ^ 2 - 4 * Q)`
for odd `N`, sending `lucasQuadRoot N P Q` to `⟨(2 : ZMod N)⁻¹ * P, (2 : ZMod N)⁻¹⟩`. -/
noncomputable def lucasQuadRingEquivQuadFrobeniusRing (N : ℕ) (hodd : Odd N) (P Q : ℤ) :
    LucasQuadraticRing N (P : ZMod N) (Q : ZMod N) ≃+*
      quadFrobeniusRing N (P ^ 2 - 4 * Q) where
  toFun := lucasQuadToQuadFrobeniusHom N hodd P Q
  invFun := quadFrobeniusToLucasQuadHom N P Q
  left_inv x := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    change ((quadFrobeniusToLucasQuadHom N P Q).comp (lucasQuadToQuadFrobeniusHom N hodd P Q)
        |>.comp (Ideal.Quotient.mk (Ideal.span {lucasCharPoly (P : ZMod N) (Q : ZMod N)}))) f =
      Ideal.Quotient.mk _ f
    refine congrFun (congrArg DFunLike.coe ?_) f
    apply Polynomial.ringHom_ext'
    · rw [RingHom.ext_iff]
      intro c
      simp only [RingHom.comp_apply]
      rw [← RingHom.comp_apply (Ideal.Quotient.mk _) Polynomial.C c, ← lucasQuadMap_def]
      have hm : lucasQuadToQuadFrobeniusHom N hodd P Q
          (lucasQuadMap N (P : ZMod N) (Q : ZMod N) c) =
          algebraMap (ZMod N) (QF N (P ^ 2 - 4 * Q)) c := by
        simp [lucasQuadToQuadFrobeniusHom, lucasQuadMap_def]
      rw [hm]
      dsimp [quadFrobeniusToLucasQuadHom]
      rw [map_zero, zero_mul, add_zero]
    · have h2 := two_mul_inv_zmod_of_odd hodd
      have hr : lucasQuadToQuadFrobeniusHom N hodd P Q
          (lucasQuadRoot N (P : ZMod N) (Q : ZMod N)) =
          ⟨(2 : ZMod N)⁻¹ * (P : ZMod N), (2 : ZMod N)⁻¹⟩ := by
        simp [lucasQuadToQuadFrobeniusHom, lucasQuadRoot_def]
      simp only [RingHom.comp_apply]
      rw [← lucasQuadRoot_def, hr]
      dsimp [quadFrobeniusToLucasQuadHom]
      have hc : lucasQuadConj N (P : ZMod N) (Q : ZMod N) =
          lucasQuadMap N (P : ZMod N) (Q : ZMod N) (P : ZMod N) -
            lucasQuadRoot N (P : ZMod N) (Q : ZMod N) :=
        eq_sub_of_add_eq' (lucasQuadRoot_add_conj N _ _)
      rw [hc, show lucasQuadMap N (P : ZMod N) (Q : ZMod N) ((2 : ZMod N)⁻¹ * (P : ZMod N)) +
          lucasQuadMap N (P : ZMod N) (Q : ZMod N) (2 : ZMod N)⁻¹ *
            (lucasQuadRoot N (P : ZMod N) (Q : ZMod N) -
              (lucasQuadMap N (P : ZMod N) (Q : ZMod N) (P : ZMod N) -
                lucasQuadRoot N (P : ZMod N) (Q : ZMod N))) =
          lucasQuadMap N (P : ZMod N) (Q : ZMod N) (2 * (2 : ZMod N)⁻¹) *
            lucasQuadRoot N (P : ZMod N) (Q : ZMod N) by
        simp only [map_mul, map_ofNat]; ring, h2, map_one, one_mul]
  right_inv z := by
    have h2 := two_mul_inv_zmod_of_odd hodd
    have hm (c : ZMod N) : lucasQuadToQuadFrobeniusHom N hodd P Q
        (lucasQuadMap N (P : ZMod N) (Q : ZMod N) c) =
        algebraMap (ZMod N) (QF N (P ^ 2 - 4 * Q)) c := by
      simp [lucasQuadToQuadFrobeniusHom, lucasQuadMap_def]
    have hr : lucasQuadToQuadFrobeniusHom N hodd P Q
        (lucasQuadRoot N (P : ZMod N) (Q : ZMod N)) =
        ⟨(2 : ZMod N)⁻¹ * (P : ZMod N), (2 : ZMod N)⁻¹⟩ := by
      simp [lucasQuadToQuadFrobeniusHom, lucasQuadRoot_def]
    have hc : lucasQuadToQuadFrobeniusHom N hodd P Q
        (lucasQuadConj N (P : ZMod N) (Q : ZMod N)) =
        ⟨(2 : ZMod N)⁻¹ * (P : ZMod N), -(2 : ZMod N)⁻¹⟩ := by
      rw [eq_sub_of_add_eq' (lucasQuadRoot_add_conj N _ _), map_sub, hm, hr]
      ext <;> [simp; simp]
      linear_combination -(P : ZMod N) * h2
    dsimp [quadFrobeniusToLucasQuadHom]
    rw [map_add, map_mul, map_sub, hm, hm, hr, hc]
    ext
    · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_sub,
        QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, zero_mul, add_zero,
        sub_self, mul_zero]
    · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_sub,
        QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, zero_mul, add_zero,
        sub_neg_eq_add]
      linear_combination z.im * h2
  map_mul' := (lucasQuadToQuadFrobeniusHom N hodd P Q).map_mul
  map_add' := (lucasQuadToQuadFrobeniusHom N hodd P Q).map_add

/-- Image of `lucasQuadMap N P Q c` under `lucasQuadRingEquivQuadFrobeniusRing`. -/
@[simp]
theorem lucasQuadRingEquivQuadFrobeniusRing_apply_lucasQuadMap (N : ℕ) (hodd : Odd N)
    (P Q : ℤ) (c : ZMod N) :
    lucasQuadRingEquivQuadFrobeniusRing N hodd P Q
        (lucasQuadMap N (P : ZMod N) (Q : ZMod N) c) =
      algebraMap (ZMod N) (quadFrobeniusRing N (P ^ 2 - 4 * Q)) c := by
  change lucasQuadToQuadFrobeniusHom N hodd P Q _ = _
  simp [lucasQuadToQuadFrobeniusHom, lucasQuadMap_def]

/-- Image of `lucasQuadRoot N P Q` under `lucasQuadRingEquivQuadFrobeniusRing`. -/
@[simp]
theorem lucasQuadRingEquivQuadFrobeniusRing_apply_lucasQuadRoot (N : ℕ) (hodd : Odd N)
    (P Q : ℤ) :
    lucasQuadRingEquivQuadFrobeniusRing N hodd P Q
        (lucasQuadRoot N (P : ZMod N) (Q : ZMod N)) =
      ⟨(2 : ZMod N)⁻¹ * (P : ZMod N), (2 : ZMod N)⁻¹⟩ := by
  change lucasQuadToQuadFrobeniusHom N hodd P Q _ = _
  simp [lucasQuadToQuadFrobeniusHom, lucasQuadRoot_def]

/-- Image of `lucasQuadConj N P Q` under `lucasQuadRingEquivQuadFrobeniusRing`. -/
@[simp]
theorem lucasQuadRingEquivQuadFrobeniusRing_apply_lucasQuadConj (N : ℕ) (hodd : Odd N)
    (P Q : ℤ) :
    lucasQuadRingEquivQuadFrobeniusRing N hodd P Q
        (lucasQuadConj N (P : ZMod N) (Q : ZMod N)) =
      star ⟨(2 : ZMod N)⁻¹ * (P : ZMod N), (2 : ZMod N)⁻¹⟩ := by
  have h2 := two_mul_inv_zmod_of_odd hodd
  rw [eq_sub_of_add_eq' (lucasQuadRoot_add_conj N _ _), map_sub,
    lucasQuadRingEquivQuadFrobeniusRing_apply_lucasQuadMap,
    lucasQuadRingEquivQuadFrobeniusRing_apply_lucasQuadRoot]
  ext <;> [simp; simp]
  linear_combination -(P : ZMod N) * h2

/-- Under `Odd N` and `Nat.Coprime N Q.natAbs`, the distinguished quadratic element
`⟨(2 : ZMod N)⁻¹ * P, (2 : ZMod N)⁻¹⟩` is a unit in `quadFrobeniusRing N (P ^ 2 - 4 * Q)`. -/
theorem exists_unit_half_lucasQuad_of_odd {N : ℕ} (hodd : Odd N) {P Q : ℤ}
    (hcop : Nat.Coprime N Q.natAbs) :
    ∃ uα : (quadFrobeniusRing N (P ^ 2 - 4 * Q))ˣ,
      (uα : quadFrobeniusRing N (P ^ 2 - 4 * Q)) =
        ⟨(2 : ZMod N)⁻¹ * (P : ZMod N), (2 : ZMod N)⁻¹⟩ := by
  let α : QF N (P ^ 2 - 4 * Q) := ⟨(2 : ZMod N)⁻¹ * (P : ZMod N), (2 : ZMod N)⁻¹⟩
  have h2 := two_mul_inv_zmod_of_odd hodd
  have h4 : (2 * (2 : ZMod N)⁻¹) ^ 2 = 1 := by rw [h2, one_pow]
  have hnorm : α.norm = (Q : ZMod N) := by
    dsimp [α]; simp only [QuadraticAlgebra.norm_def, zero_mul, add_zero, Int.cast_sub,
      Int.cast_pow, Int.cast_mul, Int.cast_ofNat]
    linear_combination (Q : ZMod N) * h4
  have hu : IsUnit α := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (hnorm ▸ isUnit_intCast hcop)
  exact ⟨hu.unit, rfl⟩

/-- Every `IsQuadraticFrobeniusProbablePrime P Q N` places the unit representative
`uα` of `⟨(2 : ZMod N)⁻¹ * P, (2 : ZMod N)⁻¹⟩` into `quadraticFrobeniusLiarSet N (P ^ 2 -
  4 * Q)`. -/
theorem IsQuadraticFrobeniusProbablePrime.mem_quadraticFrobeniusLiarSet {P Q : ℤ} {N : ℕ}
    (h : IsQuadraticFrobeniusProbablePrime P Q N)
    (uα : (quadFrobeniusRing N (P ^ 2 - 4 * Q))ˣ)
    (huα : (uα : quadFrobeniusRing N (P ^ 2 - 4 * Q)) =
      ⟨(2 : ZMod N)⁻¹ * (P : ZMod N), (2 : ZMod N)⁻¹⟩) :
    uα ∈ quadraticFrobeniusLiarSet N (P ^ 2 - 4 * Q) := by
  have heq := congrArg (lucasQuadRingEquivQuadFrobeniusRing N h.2.1 P Q) h.2.2.2.2
  rw [map_pow, lucasQuadRingEquivQuadFrobeniusRing_apply_lucasQuadRoot,
    lucasQuadRingEquivQuadFrobeniusRing_apply_lucasQuadConj] at heq
  rw [mem_quadraticFrobeniusLiarSet_iff, huα]
  exact heq

private lemma div_conj_mem_lucasNormOneSubgroup {N : ℕ} {D : ℤ} (α : (QF N D)ˣ) :
    α / QFC N D α ∈ L1 N D := by
  dsimp only [L1]; rw [lucasNormOneSubgroup_def, MonoidHom.mem_ker, map_div, div_eq_one,
    Units.ext_iff]
  change (α : QF N D).norm = (star (α : QF N D)).norm; simp [QuadraticAlgebra.norm_def]

/-- Bridge linking `Nat.IsStrongLucasCongruent P Q N` to `uα / conj uα ∈ strongLucasLiarSet`. -/
theorem isStrongLucasCongruent_iff_mem_strongLucasLiarSet {N : ℕ} (hodd : Odd N)
    {P Q : ℤ} (uα : (quadFrobeniusRing N (P ^ 2 - 4 * Q))ˣ)
    (huα : (uα : quadFrobeniusRing N (P ^ 2 - 4 * Q)) =
      ⟨(2 : ZMod N)⁻¹ * (P : ZMod N), (2 : ZMod N)⁻¹⟩) :
    Nat.IsStrongLucasCongruent P Q N ↔
      uα / quadFrobeniusConjHom N (P ^ 2 - 4 * Q) uα ∈ strongLucasLiarSet N (P ^ 2 - 4 * Q) := by
  let D := P ^ 2 - 4 * Q; let inv2 : ZMod N := (2 : ZMod N)⁻¹
  let α : QF N D := uα; let β : QF N D := star α; let γ := uα / QFC N D uα
  have h2 := two_mul_inv_zmod_of_odd hodd
  have hsum : α + β = algebraMap (ZMod N) (QF N D) (P : ZMod N) := by
    ext <;> [simp only [β, α, huα, QuadraticAlgebra.re_add, QuadraticAlgebra.re_star,
      QuadraticAlgebra.algebraMap_re]; simp [β, α, huα]]
    linear_combination (P : ZMod N) * h2
  have hprod : α * β = algebraMap (ZMod N) (QF N D) (Q : ZMod N) := by
    have h4 : (2 * inv2) ^ 2 = 1 := by rw [h2, one_pow]
    have hD : (D : ZMod N) = (P : ZMod N) ^ 2 - 4 * (Q : ZMod N) := by simp only [D]; push_cast; rfl
    ext
    · simp only [β, α, huα, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star,
        QuadraticAlgebra.im_star, QuadraticAlgebra.algebraMap_re, zero_mul, add_zero]
      linear_combination (Q : ZMod N) * h4 - inv2 ^ 2 * hD
    · simp [β, α, huα]; ring
  have hdiff : α - β = QuadraticAlgebra.omega := by
    ext <;> [simp [β, α, huα]; simp only [β, α, huα, QuadraticAlgebra.im_sub,
      QuadraticAlgebra.im_star, QuadraticAlgebra.im_omega]]
    linear_combination h2
  have hpow_U (k : ℕ) : γ ^ k = 1 ↔ LinearRecurrence.lucasU (P : ZMod N) (Q : ZMod N) k = 0 := by
    have hb := LinearRecurrence.sub_mul_lucasU_eq_sub_pow α β k
    rw [hdiff, hsum, hprod, ← LinearRecurrence.map_lucasU (algebraMap (ZMod N) _)] at hb
    rw [show γ ^ k = 1 ↔ α ^ k - β ^ k = 0 by
      rw [div_pow, div_eq_one, Units.ext_iff, sub_eq_zero]; rfl, ← hb]
    exact ⟨fun hz ↦ by
        simpa [-LinearRecurrence.map_lucasU] using congrArg QuadraticAlgebra.im hz,
      fun hz ↦ by rw [hz, map_zero, mul_zero]⟩
  have hpow_V (k : ℕ) : γ ^ k = -1 ↔ LinearRecurrence.lucasV (P : ZMod N) (Q : ZMod N) k = 0 := by
    have hb := LinearRecurrence.lucasV_eq_add_pow α β k
    rw [hsum, hprod, ← LinearRecurrence.map_lucasV (algebraMap (ZMod N) _)] at hb
    rw [show γ ^ k = -1 ↔ α ^ k + β ^ k = 0 by
      rw [div_pow, div_eq_iff_eq_mul, neg_one_mul, Units.ext_iff, Units.val_neg,
        Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
      change α ^ k = -(β ^ k) ↔ α ^ k + β ^ k = 0
      exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩, ← hb]
    exact ⟨fun hz ↦ QuadraticAlgebra.algebraMap_injective (by simpa using hz),
      fun hz ↦ by rw [hz, map_zero]⟩
  rw [Nat.isStrongLucasCongruent_def, mem_strongLucasLiarSet_iff,
    and_iff_right (div_conj_mem_lucasNormOneSubgroup uα)]
  refine or_congr (hpow_U _).symm (exists_congr fun r ↦ and_congr_right fun _ ↦ ?_)
  rw [mul_comm (2 ^ r)]; exact (hpow_V _).symm

/-- Concrete witness for `isStrongLucasCongruent_iff_mem_strongLucasLiarSet` at `N = 5459`
(`P = 1`, `Q = 2`, `D = -7`). -/
private theorem strongLucasLiarSet_5459_witness :
    Nat.IsStrongLucasPseudoprime 1 2 5459 ∧
      ∃ uα : (quadFrobeniusRing 5459 ((1 : ℤ) ^ 2 - 4 * 2))ˣ,
        (uα : quadFrobeniusRing 5459 ((1 : ℤ) ^ 2 - 4 * 2)) =
          ⟨(2 : ZMod 5459)⁻¹ * (1 : ZMod 5459), (2 : ZMod 5459)⁻¹⟩ ∧
        uα / quadFrobeniusConjHom 5459 ((1 : ℤ) ^ 2 - 4 * 2) uα ∈
          strongLucasLiarSet 5459 ((1 : ℤ) ^ 2 - 4 * 2) := by
  have hps := Nat.isStrongLucasPseudoprime_5459.1
  obtain ⟨uα, huα⟩ := exists_unit_half_lucasQuad_of_odd (P := 1) (Q := 2) hps.2.2.1 (by decide)
  refine ⟨hps, uα, huα, ?_⟩
  exact (isStrongLucasCongruent_iff_mem_strongLucasLiarSet hps.2.2.1 uα huα).mp hps.2.2.2.2

end LiarBoundsAndBailliePSW

end PaperLib.NumberTheory.Pseudoprime
