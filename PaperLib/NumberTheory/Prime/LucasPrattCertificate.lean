module

public import PaperLib.NumberTheory.Prime.PrimalityTests
public import PaperLib.Algebra.LinearRecurrence.Lucas
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

import PaperLib.NumberTheory.Pseudoprime.Pocklington
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Fermat
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pocklington–Lehmer, Morrison–Brillhart Lucas, Pepin, and Pratt Primality Foundations

This module formalizes classical deterministic and certificate-based primality criteria under
standard Lean axioms, developing quadratic ring quotients for Lucas sequences, the
Morrison–Brillhart–Lehmer–Selfridge $(N + 1)$-primality criteria, Pocklington–Lehmer
$(N - 1)$-primality and Pepin's test, and logarithmic depth bounds for Vaughan Pratt's
recursive primality certificates.

## Main definitions

* `PaperLib.NumberTheory.Prime.LucasPratt.lucasCharPoly`: characteristic quadratic polynomial
  $x^2 - P x + Q$ over a commutative ring.
* `PaperLib.NumberTheory.Prime.LucasPratt.LucasQuadraticRing`: quotient ring
  $(\mathbb{Z}/N\mathbb{Z})[x] / (x^2 - P x + Q)$.
* `PaperLib.NumberTheory.Prime.LucasPratt.lucasQuadMap`: canonical ring homomorphism
  $\mathbb{Z}/N\mathbb{Z} \to \mathrm{LucasQuadraticRing}\,N\,P\,Q$.
* `PaperLib.NumberTheory.Prime.LucasPratt.lucasQuadRoot`,
  `PaperLib.NumberTheory.Prime.LucasPratt.lucasQuadConj`: distinguished conjugate roots
  $\alpha = \overline{x}$ and $\beta = \overline{P - x}$ in `LucasQuadraticRing N P Q`.
* `PaperLib.NumberTheory.Prime.LucasPratt.prattTreeDepth`: recursive nesting depth of a
  `PaperLib.NumberTheory.Prime.PrattCertificate` tree.

## Main results

1. **Quadratic ring quotients and Lucas rank of apparition**:
  - `PaperLib.NumberTheory.Prime.LucasPratt.lucasCharPoly_monic`,
    `PaperLib.NumberTheory.Prime.LucasPratt.lucasCharPoly_natDegree`: monicity and degree $2$
    over nontrivial rings.
  - `PaperLib.NumberTheory.Prime.LucasPratt.lucasQuadRoot_add_conj`,
    `PaperLib.NumberTheory.Prime.LucasPratt.lucasQuadRoot_mul_conj`,
    `PaperLib.NumberTheory.Prime.LucasPratt.lucasQuad_sub_sq`,
    `PaperLib.NumberTheory.Prime.LucasPratt.lucasQuad_sub_mul_lucasU`,
    `PaperLib.NumberTheory.Prime.LucasPratt.lucasQuad_lucasV`,
    `PaperLib.NumberTheory.Prime.LucasPratt.lucasQuadMap_injective`: Vieta identities, Binet
    formulas, and scalar injectivity modulo primes.
  - `PaperLib.NumberTheory.Prime.LucasPratt.lucasNPlus1_primeFactor_dvd`: Lucas $(N + 1)$
    prime-factor divisibility congruence $F_1 \mid p - (D / p)$.
2. **Morrison–Brillhart–Lehmer–Selfridge $(N + 1)$-primality criteria**:
  - `PaperLib.NumberTheory.Prime.LucasPratt.morrisonBrillhart_lucasSequenceNPlus1_isPrime_sq`,
    `PaperLib.NumberTheory.Prime.LucasPratt.morrisonBrillhart_lucasSequenceNPlus1_isPrime`:
    Morrison's sharp criterion ($\sqrt{N} < F_1$ with $F_1 \mid N + 1$ and Jacobi symbol
    $(D / N) = -1$).
  - `PaperLib.NumberTheory.Prime.LucasPratt.bls_lucasSequenceNPlus1_isPrime_of_sub_one_sq`:
    fixed-discriminant Brillhart–Lehmer–Selfridge varying-parameter variant under
    $N < (F_1 - 1)^2$.
  - `PaperLib.NumberTheory.Prime.LucasPratt.morrisonBrillhart_prime_31`,
    `PaperLib.NumberTheory.Prime.LucasPratt.morrisonBrillhart_sqrt_sharp_27`: positive and
    sharpness witnesses.
3. **Pocklington–Lehmer $(N - 1)$-primality and Pepin's test**:
  - `PaperLib.NumberTheory.Prime.LucasPratt.pocklingtonLehmer_primeFactor_dvd`,
    `PaperLib.NumberTheory.Prime.LucasPratt.pocklingtonLehmer_partialFactorNMinus1_isPrime`,
    `PaperLib.NumberTheory.Prime.LucasPratt.pocklingtonLehmer_partialFactorNMinus1_isPrime_succ_sq`:
    prime-factor divisibility and partial $(N - 1)$-factorization criteria, with witnesses
    `pocklingtonLehmer_prime_73` and `pocklingtonLehmer_sharp_fifteen`.
  - `PaperLib.NumberTheory.Prime.LucasPratt.pepin_fermatNumber_prime_iff`: Pepin's bidirectional
    characterization of Fermat primes $2^{2^n} + 1$ for $n \ge 1$, with concrete witnesses
    `pepin_fermatNumber_one_prime`, `pepin_fermatNumber_two_prime`,
    `pepin_fermatNumber_three_prime`, and sharpness witness `pepin_fermatNumber_zero_sharp`.
4. **Vaughan Pratt's recursive certificate trees**:
  - `PaperLib.NumberTheory.Prime.LucasPratt.prattTreeDepth_le_natLog_of_verify`: logarithmic depth
    bound $\mathrm{depth}(c) \le \lfloor \log_2 c.\mathrm{target} \rfloor$.
  - `PaperLib.NumberTheory.Prime.LucasPratt.prattCertificateTree_soundComplete_logDepth`: soundness,
    completeness, succinct node count, and logarithmic tree depth, with witnesses
    `prattCertificate_127_valid_depth`, `prattCertificate_257_valid_depth`,
    `prattCertificate_composite_nine_invalid`, and `prattCertificate_duplicate_factor_invalid`.

## References

* V. R. Pratt, *Every Prime Has a Succinct Certificate*,
  SIAM J. Comput. (1975), `doi:10.1137/0204018`.
* J. Brillhart, D. H. Lehmer, and J. L. Selfridge, *New primality criteria and
  factorizations of $2^m \pm 1$*, Math. Comp. (1975), `doi:10.1090/s0025-5718-1975-0384673-1`.
* H. Williams, *A class of primality tests for trinomials which includes the Lucas-Lehmer
  test*, Pacific J. Math. (1982), `doi:10.2140/pjm.1982.98.477`.
* R. Crandall and C. Pomerance, *Prime Numbers*,
  Springer (2001), `doi:10.1007/978-1-4684-9316-0`.
* H. Riesel, *Prime Numbers and Computer Methods for Factorization*,
  Birkhäuser (1985), `doi:10.1007/978-1-4757-1089-2`.

## Tags

primality test, Pocklington-Lehmer, Morrison-Brillhart, Lucas sequence, Pepin, Pratt certificate
-/

public section

namespace PaperLib.NumberTheory.Prime.LucasPratt

open PaperLib.NumberTheory.Prime

/-! ### Part 1: Quadratic Ring Quotients and Lucas Rank of Apparition -/

/-- The characteristic quadratic polynomial $x^2 - P x + Q$ associated with Lucas parameters
$(P, Q)$ over a commutative ring. -/
noncomputable def lucasCharPoly {R : Type*} [CommRing R] (P Q : R) : Polynomial R :=
  Polynomial.X ^ 2 - Polynomial.C P * Polynomial.X + Polynomial.C Q

theorem lucasCharPoly_def {R : Type*} [CommRing R] (P Q : R) :
    lucasCharPoly P Q = Polynomial.X ^ 2 - Polynomial.C P * Polynomial.X + Polynomial.C Q := by
  simp only [lucasCharPoly]

/-- The Lucas characteristic polynomial $x^2 - P x + Q$ is monic over any commutative ring. -/
theorem lucasCharPoly_monic {R : Type*} [CommRing R] (P Q : R) :
    (lucasCharPoly P Q).Monic := by
  nontriviality R
  rw [lucasCharPoly_def, sub_eq_add_neg, add_assoc]
  have hdeg : (-(Polynomial.C P * Polynomial.X) + Polynomial.C Q).degree <
      (Polynomial.X ^ 2 : Polynomial R).degree := by
    have hX2 : (Polynomial.X ^ 2 : Polynomial R).degree = (2 : WithBot ℕ) := by
      rw [Polynomial.degree_X_pow]
      rfl
    rw [hX2]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · rw [Polynomial.degree_neg]
      calc
        (Polynomial.C P * Polynomial.X).degree
            ≤ (Polynomial.C P).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + 1 := by
          gcongr
          · exact Polynomial.degree_C_le
          · exact Polynomial.degree_X_le
        _ < (2 : WithBot ℕ) := by decide
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide : (0 : WithBot ℕ) < 2)
  exact (Polynomial.monic_X_pow 2).add_of_left hdeg

/-- Over a nontrivial commutative ring, the Lucas characteristic polynomial has degree $2$. -/
theorem lucasCharPoly_natDegree {R : Type*} [CommRing R] [Nontrivial R] (P Q : R) :
    (lucasCharPoly P Q).natDegree = 2 := by
  rw [lucasCharPoly_def, sub_eq_add_neg, add_assoc]
  have hlt : (-(Polynomial.C P * Polynomial.X) + Polynomial.C Q).natDegree <
      (Polynomial.X ^ 2 : Polynomial R).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
    · rw [Polynomial.natDegree_neg]
      calc
        (Polynomial.C P * Polynomial.X).natDegree
            ≤ (Polynomial.C P).natDegree + Polynomial.X.natDegree :=
              Polynomial.natDegree_mul_le
        _ ≤ 0 + 1 := by
          rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
        _ < 2 := by omega
    · rw [Polynomial.natDegree_C]
      omega
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

/-- The quadratic quotient ring $(\mathbb{Z}/N\mathbb{Z})[x] / (x^2 - P x + Q)$. -/
abbrev LucasQuadraticRing (N : ℕ) (P Q : ZMod N) : Type :=
  Polynomial (ZMod N) ⧸ Ideal.span {lucasCharPoly P Q}

/-- The canonical ring homomorphism from $\mathbb{Z}/N\mathbb{Z}$ into
`LucasQuadraticRing N P Q`. -/
noncomputable def lucasQuadMap (N : ℕ) (P Q : ZMod N) : ZMod N →+* LucasQuadraticRing N P Q :=
  (Ideal.Quotient.mk (Ideal.span {lucasCharPoly P Q})).comp Polynomial.C

theorem lucasQuadMap_def (N : ℕ) (P Q : ZMod N) :
    lucasQuadMap N P Q =
      (Ideal.Quotient.mk (Ideal.span {lucasCharPoly P Q})).comp Polynomial.C := by
  simp only [lucasQuadMap]

/-- The distinguished root $\alpha = \overline{x}$ in `LucasQuadraticRing N P Q`. -/
noncomputable def lucasQuadRoot (N : ℕ) (P Q : ZMod N) : LucasQuadraticRing N P Q :=
  Ideal.Quotient.mk (Ideal.span {lucasCharPoly P Q}) Polynomial.X

theorem lucasQuadRoot_def (N : ℕ) (P Q : ZMod N) :
    lucasQuadRoot N P Q = Ideal.Quotient.mk (Ideal.span {lucasCharPoly P Q}) Polynomial.X := by
  simp only [lucasQuadRoot]

/-- The conjugate root $\beta = \overline{P - x}$ in `LucasQuadraticRing N P Q`. -/
noncomputable def lucasQuadConj (N : ℕ) (P Q : ZMod N) : LucasQuadraticRing N P Q :=
  Ideal.Quotient.mk (Ideal.span {lucasCharPoly P Q}) (Polynomial.C P - Polynomial.X)

theorem lucasQuadConj_def (N : ℕ) (P Q : ZMod N) :
    lucasQuadConj N P Q =
      Ideal.Quotient.mk (Ideal.span {lucasCharPoly P Q}) (Polynomial.C P - Polynomial.X) := by
  simp only [lucasQuadConj]

/-- The sum of the two conjugate roots in `LucasQuadraticRing N P Q` equals $P$. -/
@[simp]
theorem lucasQuadRoot_add_conj (N : ℕ) (P Q : ZMod N) :
    lucasQuadRoot N P Q + lucasQuadConj N P Q = lucasQuadMap N P Q P := by
  rw [lucasQuadRoot_def, lucasQuadConj_def, lucasQuadMap_def, RingHom.comp_apply, ← map_add]
  congr 1
  ring

/-- The product of the two conjugate roots in `LucasQuadraticRing N P Q` equals $Q$. -/
@[simp]
theorem lucasQuadRoot_mul_conj (N : ℕ) (P Q : ZMod N) :
    lucasQuadRoot N P Q * lucasQuadConj N P Q = lucasQuadMap N P Q Q := by
  rw [lucasQuadRoot_def, lucasQuadConj_def, lucasQuadMap_def, RingHom.comp_apply, ← map_mul]
  rw [Ideal.Quotient.eq]
  rw [Ideal.mem_span_singleton]
  refine ⟨-1, ?_⟩
  rw [lucasCharPoly_def]
  ring

/-- The square of the root difference $(\alpha - \beta)^2$ equals the discriminant $P^2 - 4 Q$. -/
theorem lucasQuad_sub_sq (N : ℕ) (P Q : ZMod N) :
    (lucasQuadRoot N P Q - lucasQuadConj N P Q) ^ 2 = lucasQuadMap N P Q (P ^ 2 - 4 * Q) := by
  have h1 : (lucasQuadRoot N P Q - lucasQuadConj N P Q) ^ 2 =
      (lucasQuadRoot N P Q + lucasQuadConj N P Q) ^ 2 -
        4 * (lucasQuadRoot N P Q * lucasQuadConj N P Q) := by ring
  rw [h1, lucasQuadRoot_add_conj, lucasQuadRoot_mul_conj]
  simp only [map_sub, map_pow, map_mul, map_ofNat]

/-- **Binet formula for $U_k$** inside `LucasQuadraticRing N P Q`. -/
theorem lucasQuad_sub_mul_lucasU (N : ℕ) (P Q : ZMod N) (k : ℕ) :
    (lucasQuadRoot N P Q - lucasQuadConj N P Q) *
        lucasQuadMap N P Q (LinearRecurrence.lucasU P Q k) =
      lucasQuadRoot N P Q ^ k - lucasQuadConj N P Q ^ k := by
  rw [LinearRecurrence.map_lucasU, ← lucasQuadRoot_add_conj N P Q, ← lucasQuadRoot_mul_conj N P Q]
  exact LinearRecurrence.sub_mul_lucasU_eq_sub_pow (lucasQuadRoot N P Q) (lucasQuadConj N P Q) k

/-- **Binet formula for $V_k$** inside `LucasQuadraticRing N P Q`. -/
theorem lucasQuad_lucasV (N : ℕ) (P Q : ZMod N) (k : ℕ) :
    lucasQuadMap N P Q (LinearRecurrence.lucasV P Q k) =
      lucasQuadRoot N P Q ^ k + lucasQuadConj N P Q ^ k := by
  rw [LinearRecurrence.map_lucasV, ← lucasQuadRoot_add_conj N P Q, ← lucasQuadRoot_mul_conj N P Q]
  exact LinearRecurrence.lucasV_eq_add_pow (lucasQuadRoot N P Q) (lucasQuadConj N P Q) k

/-- For a prime modulus $p$, the canonical homomorphism
$\mathbb{Z}/p\mathbb{Z} \to \mathrm{LucasQuadraticRing}\,p\,P\,Q$ is injective. -/
theorem lucasQuadMap_injective (p : ℕ) [Fact p.Prime] (P Q : ZMod p) :
    Function.Injective (lucasQuadMap p P Q) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  by_contra hc0
  rw [lucasQuadMap_def, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton] at hc
  have hCc : Polynomial.C c ≠ 0 := Polynomial.C_ne_zero.mpr hc0
  have hle : (lucasCharPoly P Q).natDegree ≤ (Polynomial.C c).natDegree :=
    Polynomial.natDegree_le_of_dvd hc hCc
  rw [lucasCharPoly_natDegree, Polynomial.natDegree_C] at hle
  omega

private lemma lucasU_zero_Q {R : Type*} [CommRing R] (P : R) :
    ∀ k : ℕ, 1 ≤ k → LinearRecurrence.lucasU P 0 k = P ^ (k - 1)
  | 0, hk => by omega
  | 1, _ => by simp only [LinearRecurrence.lucasU_one, Nat.sub_self, pow_zero]
  | 2, _ => by simp only [LinearRecurrence.lucasU_two, Nat.reduceSub, pow_one]
  | k + 2, _ => by
    rw [LinearRecurrence.lucasU_add_two, zero_mul, sub_zero, lucasU_zero_Q P (k + 1) (by omega)]
    simp [pow_succ']

private lemma int_cast_zmod_ne_zero_of_jacobi_ne_zero {D : ℤ} {N p : ℕ}
    (hN : N ≠ 0) (hp : p.Prime) (hpN : p ∣ N) (hjac : jacobiSym D N ≠ 0) :
    (D : ZMod p) ≠ 0 := by
  intro hD0
  have : Fact p.Prime := ⟨hp⟩
  have hjp : jacobiSym D p = 0 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    exact (legendreSym.eq_zero_iff p D).mpr hD0
  obtain ⟨m, rfl⟩ := hpN
  have : NeZero m := ⟨by intro hm0; subst hm0; exact hN (mul_zero p)⟩
  rw [jacobiSym.mul_right, hjp, zero_mul] at hjac
  exact hjac rfl

private lemma int_cast_zmod_ne_zero_of_coprime {D : ℤ} {N p : ℕ}
    (hp : p.Prime) (hpN : p ∣ N) (hcop : Nat.Coprime D.natAbs N) :
    (D : ZMod p) ≠ 0 := by
  intro hD0
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpdvd : (p : ℤ) ∣ D := (ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp hD0
  have hpabs : p ∣ D.natAbs := Int.natCast_dvd.mp hpdvd
  have h1 : p ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd hpabs hpN
  exact hp.ne_one (Nat.dvd_one.mp h1)

private lemma jacobiSym_eq_one_or_neg_one_of_prime {D : ℤ} {p : ℕ} [Fact p.Prime]
    (hD : (D : ZMod p) ≠ 0) :
    jacobiSym D p = 1 ∨ jacobiSym D p = -1 := by
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  exact legendreSym.eq_one_or_neg_one p hD

private lemma lucasQuad_frobenius_rank {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (P Q : ℤ) (hD : ((P ^ 2 - 4 * Q : ℤ) : ZMod p) ≠ 0) (hQ : (Q : ZMod p) ≠ 0) :
    ∃ γ : (LucasQuadraticRing p (P : ZMod p) (Q : ZMod p))ˣ,
      (∀ k : ℕ, LinearRecurrence.lucasU (P : ZMod p) (Q : ZMod p) k = 0 ↔ orderOf γ ∣ k) ∧
      orderOf γ ∣ (if jacobiSym (P ^ 2 - 4 * Q) p = 1 then p - 1 else p + 1) := by
  set Pp : ZMod p := (P : ZMod p)
  set Qp : ZMod p := (Q : ZMod p)
  set D : ℤ := P ^ 2 - 4 * Q
  set Dp : ZMod p := (D : ZMod p)
  set α : LucasQuadraticRing p Pp Qp := lucasQuadRoot p Pp Qp
  set β : LucasQuadraticRing p Pp Qp := lucasQuadConj p Pp Qp
  set φ : ZMod p →+* LucasQuadraticRing p Pp Qp := lucasQuadMap p Pp Qp
  have hφ_inj : Function.Injective φ := lucasQuadMap_injective p Pp Qp
  have : Nontrivial (LucasQuadraticRing p Pp Qp) := hφ_inj.nontrivial
  have : CharP (LucasQuadraticRing p Pp Qp) p := charP_of_injective_ringHom hφ_inj p
  have hDp_eq : Dp = Pp ^ 2 - 4 * Qp := by
    simp only [Dp, D, Pp, Qp]
    push_cast
    rfl
  have hQ_unit : IsUnit (φ Qp) := (Ne.isUnit hQ).map φ
  have hαβ : α * β = φ Qp := lucasQuadRoot_mul_conj p Pp Qp
  have hα_unit : IsUnit α := isUnit_of_mul_isUnit_left (hαβ.symm ▸ hQ_unit)
  have hβ_unit : IsUnit β := isUnit_of_mul_isUnit_right (hαβ.symm ▸ hQ_unit)
  have hD_unit : IsUnit (φ Dp) := (Ne.isUnit hD).map φ
  have hsub_sq : (α - β) ^ 2 = φ Dp := by
    rw [hDp_eq]
    exact lucasQuad_sub_sq p Pp Qp
  have hsub_unit : IsUnit (α - β) := by
    have hsq_u : IsUnit ((α - β) ^ 2) := hsub_sq.symm ▸ hD_unit
    have hmul_u : IsUnit ((α - β) * (α - β)) := by simpa [sq] using hsq_u
    exact isUnit_of_mul_isUnit_left hmul_u
  set uα : (LucasQuadraticRing p Pp Qp)ˣ := hα_unit.unit
  set uβ : (LucasQuadraticRing p Pp Qp)ˣ := hβ_unit.unit
  set γ : (LucasQuadraticRing p Pp Qp)ˣ := uα * uβ⁻¹ with hγ_def
  have hγ_pow : ∀ n : ℕ, γ ^ n * uβ ^ n = uα ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        γ ^ (n + 1) * uβ ^ (n + 1) = (γ ^ n * γ) * (uβ ^ n * uβ) := by rw [pow_succ, pow_succ]
        _ = (γ ^ n * uβ ^ n) * (γ * uβ) := by
          ext; simp only [Units.val_mul]; ring
        _ = uα ^ n * uα := by
          rw [ih, hγ_def, mul_assoc, inv_mul_cancel, mul_one]
        _ = uα ^ (n + 1) := (pow_succ uα n).symm
  have hγ_iff : ∀ k : ℕ, LinearRecurrence.lucasU Pp Qp k = 0 ↔ orderOf γ ∣ k := by
    intro k
    rw [orderOf_dvd_iff_pow_eq_one]
    have hbinet : (α - β) * φ (LinearRecurrence.lucasU Pp Qp k) = α ^ k - β ^ k :=
      lucasQuad_sub_mul_lucasU p Pp Qp k
    constructor
    · intro hUk
      have h0 : α ^ k - β ^ k = 0 := by
        rw [← hbinet, hUk, map_zero, mul_zero]
      have heq : α ^ k = β ^ k := sub_eq_zero.mp h0
      have hueq : uα ^ k = uβ ^ k := by
        ext
        simpa [uα, uβ] using heq
      rw [← mul_left_inj (uβ ^ k), hγ_pow k, one_mul, hueq]
    · intro hγk
      have hueq : uα ^ k = uβ ^ k := by
        rw [← hγ_pow k, hγk, one_mul]
      have heq : α ^ k = β ^ k := by
        have h := congrArg Units.val hueq
        simpa [uα, uβ] using h
      have h0 : (α - β) * φ (LinearRecurrence.lucasU Pp Qp k) = 0 := by
        rw [hbinet, heq, sub_self]
      have hφ0 : φ (LinearRecurrence.lucasU Pp Qp k) = 0 := hsub_unit.mul_right_eq_zero.mp h0
      exact hφ_inj (by simpa using hφ0)
  refine ⟨γ, hγ_iff, ?_⟩
  have hp_prime : p.Prime := Fact.out
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
  have hsum_frob : α ^ p + β ^ p = α + β := by
    rw [← add_pow_char, lucasQuadRoot_add_conj, ← map_pow, ZMod.pow_card]
  have hsub_frob : α ^ p - β ^ p = φ (jacobiSym D p : ZMod p) * (α - β) := by
    have hsubp : (α - β) ^ p = α ^ p - β ^ p := sub_pow_char α β
    rw [← hsubp]
    have hp_decomp : p = 2 * (p / 2) + 1 := by
      obtain ⟨m, rfl⟩ := hp_odd
      omega
    have hpow_eq : (α - β) ^ p = (α - β) ^ (2 * (p / 2) + 1) := congrArg ((α - β) ^ ·) hp_decomp
    rw [hpow_eq, pow_succ, pow_mul, hsub_sq, ← map_pow]
    have heuler : (jacobiSym D p : ZMod p) = Dp ^ (p / 2) := by
      rw [← jacobiSym.legendreSym.to_jacobiSym]
      exact legendreSym.eq_pow p D
    rw [← heuler]
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h20
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hge : 2 ≤ p := hp_prime.two_le
    exact hp2 (le_antisymm hle hge)
  have h2_unit : IsUnit (2 : LucasQuadraticRing p Pp Qp) := by
    simpa [map_ofNat] using (Ne.isUnit h2_ne).map φ
  have hjac_cases : jacobiSym D p = 1 ∨ jacobiSym D p = -1 :=
    jacobiSym_eq_one_or_neg_one_of_prime hD
  rcases hjac_cases with hjac1 | hjacm1
  · simp only [hjac1, ↓reduceIte]
    rw [orderOf_dvd_iff_pow_eq_one]
    rw [hjac1, Int.cast_one, map_one, one_mul] at hsub_frob
    have h2α : (2 : LucasQuadraticRing p Pp Qp) * α ^ p = 2 * α := by
      calc
        2 * α ^ p = (α ^ p + β ^ p) + (α ^ p - β ^ p) := by ring
        _ = (α + β) + (α - β) := by rw [hsum_frob, hsub_frob]
        _ = 2 * α := by ring
    have h2β : (2 : LucasQuadraticRing p Pp Qp) * β ^ p = 2 * β := by
      calc
        2 * β ^ p = (α ^ p + β ^ p) - (α ^ p - β ^ p) := by ring
        _ = (α + β) - (α - β) := by rw [hsum_frob, hsub_frob]
        _ = 2 * β := by ring
    have hαp : α ^ p = α := h2_unit.mul_left_cancel h2α
    have hβp : β ^ p = β := h2_unit.mul_left_cancel h2β
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp_prime.pos
    have hα_pm1 : α ^ (p - 1) = 1 := by
      apply hα_unit.mul_right_cancel
      rw [← pow_succ, hp1, hαp, one_mul]
    have hβ_pm1 : β ^ (p - 1) = 1 := by
      apply hβ_unit.mul_right_cancel
      rw [← pow_succ, hp1, hβp, one_mul]
    have huα : uα ^ (p - 1) = 1 := by
      ext
      simpa [uα] using hα_pm1
    have huβ : uβ ^ (p - 1) = 1 := by
      ext
      simpa [uβ] using hβ_pm1
    rw [← mul_left_inj (uβ ^ (p - 1)), hγ_pow (p - 1), one_mul, huα, huβ]
  · have hne1 : jacobiSym D p ≠ 1 := by omega
    simp only [hne1, ↓reduceIte]
    rw [orderOf_dvd_iff_pow_eq_one]
    simp only [hjacm1, Int.cast_neg, Int.cast_one, map_neg, map_one] at hsub_frob
    have hsub_frob' : α ^ p - β ^ p = -(α - β) := by linear_combination hsub_frob
    have h2α : (2 : LucasQuadraticRing p Pp Qp) * α ^ p = 2 * β := by
      calc
        2 * α ^ p = (α ^ p + β ^ p) + (α ^ p - β ^ p) := by ring
        _ = (α + β) + -(α - β) := by rw [hsum_frob, hsub_frob']
        _ = 2 * β := by ring
    have h2β : (2 : LucasQuadraticRing p Pp Qp) * β ^ p = 2 * α := by
      calc
        2 * β ^ p = (α ^ p + β ^ p) - (α ^ p - β ^ p) := by ring
        _ = (α + β) - -(α - β) := by rw [hsum_frob, hsub_frob']
        _ = 2 * α := by ring
    have hαp : α ^ p = β := h2_unit.mul_left_cancel h2α
    have hβp : β ^ p = α := h2_unit.mul_left_cancel h2β
    have heq : α ^ (p + 1) = β ^ (p + 1) := by
      rw [pow_succ, pow_succ, hαp, hβp, mul_comm]
    have hueq : uα ^ (p + 1) = uβ ^ (p + 1) := by
      ext
      simpa [uα, uβ] using heq
    rw [← mul_left_inj (uβ ^ (p + 1)), hγ_pow (p + 1), one_mul, hueq]

private lemma prime_pow_factorization_dvd_of_not_dvd_div {M d q : ℕ} (hM : M ≠ 0) (hq : q.Prime)
    (hqM : q ∣ M) (hdM : d ∣ M) (hndvd : ¬ d ∣ M / q) :
    q ^ M.factorization q ∣ d := by
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hM hdM
  have hle : M.factorization q ≤ d.factorization q := by
    by_contra hlt
    push Not at hlt
    apply hndvd
    have hMq0 : M / q ≠ 0 := (Nat.div_ne_zero_iff_of_dvd hqM).mpr ⟨hM, hq.ne_zero⟩
    rw [← Nat.factorization_le_iff_dvd hd0 hMq0]
    intro r
    rw [Nat.factorization_div hqM, Finsupp.tsub_apply, hq.factorization, Finsupp.single_apply]
    by_cases hrq : q = r
    · subst hrq
      simp only [↓reduceIte]
      omega
    · simp only [hrq, ↓reduceIte, Nat.sub_zero]
      exact (Nat.factorization_le_iff_dvd hd0 hM).mpr hdM r
  exact dvd_trans (pow_dvd_pow q hle) (Nat.ordProj_dvd d q)

private lemma dvd_of_prime_pow_dvd {F d : ℕ} (hF : F ≠ 0) (hd : d ≠ 0)
    (h : ∀ q : ℕ, q.Prime → q ∣ F → q ^ F.factorization q ∣ d) :
    F ∣ d := by
  rw [← Nat.factorization_le_iff_dvd hF hd]
  intro q
  by_cases hq : q.Prime ∧ q ∣ F
  · have hqdvd := h q hq.1 hq.2
    have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hq.1.ne_zero) hd).mpr hqdvd q
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hq.1.factorization,
      Finsupp.single_eq_same, mul_one] at hle
    exact hle
  · have h0 : F.factorization q = 0 := by
      by_cases hqp : q.Prime
      · exact Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦ hq ⟨hqp, hdvd⟩
      · exact Nat.factorization_eq_zero_of_not_prime F hqp
    omega

private lemma lucasU_primeFactor_Q_ne_zero {N p : ℕ} [Fact p.Prime] (hpN : p ∣ N)
    {P Q : ℤ} (hD : ((P ^ 2 - 4 * Q : ℤ) : ZMod p) ≠ 0)
    (hU : LinearRecurrence.lucasU (P : ZMod N) (Q : ZMod N) (N + 1) = 0) :
    (Q : ZMod p) ≠ 0 := by
  intro hQ0
  have hUp : LinearRecurrence.lucasU (P : ZMod p) (Q : ZMod p) (N + 1) = 0 := by
    have h := congrArg (ZMod.castHom hpN (ZMod p)) hU
    simpa [LinearRecurrence.map_lucasU] using h
  rw [hQ0, lucasU_zero_Q (P : ZMod p) (N + 1) (by omega), Nat.add_sub_cancel] at hUp
  have hP0 : (P : ZMod p) = 0 := eq_zero_of_pow_eq_zero hUp
  apply hD
  push_cast
  rw [hP0, hQ0]
  ring

private lemma lucasNPlus1_primeFactor_primePow_dvd {N F₁ p q : ℕ}
    (hodd : Odd N) (hdvd : F₁ ∣ N + 1) (hp : p.Prime) (hpN : p ∣ N)
    (hq : q.Prime) (hqF : q ∣ F₁)
    {P Q : ℤ} (hD : ((P ^ 2 - 4 * Q : ℤ) : ZMod p) ≠ 0)
    (hU : LinearRecurrence.lucasU (P : ZMod N) (Q : ZMod N) (N + 1) = 0)
    (hunit : IsUnit (LinearRecurrence.lucasU (P : ZMod N) (Q : ZMod N) ((N + 1) / q))) :
    q ^ F₁.factorization q ∣
      (if jacobiSym (P ^ 2 - 4 * Q) p = 1 then p - 1 else p + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    intro h2
    subst h2
    obtain ⟨k, hk⟩ := hodd
    obtain ⟨m, hm⟩ := hpN
    omega
  have hQ0 : (Q : ZMod p) ≠ 0 := lucasU_primeFactor_Q_ne_zero hpN hD hU
  obtain ⟨γ, hγ_iff, hγ_dvd⟩ := lucasQuad_frobenius_rank hp2 P Q hD hQ0
  have hUp : LinearRecurrence.lucasU (P : ZMod p) (Q : ZMod p) (N + 1) = 0 := by
    have h := congrArg (ZMod.castHom hpN (ZMod p)) hU
    simpa [LinearRecurrence.map_lucasU] using h
  have hdvd_N1 : orderOf γ ∣ N + 1 := (hγ_iff (N + 1)).mp hUp
  have hUp_q_ne : LinearRecurrence.lucasU (P : ZMod p) (Q : ZMod p) ((N + 1) / q) ≠ 0 := by
    have hu : IsUnit (LinearRecurrence.lucasU (P : ZMod p) (Q : ZMod p) ((N + 1) / q)) := by
      simpa [LinearRecurrence.map_lucasU] using hunit.map (ZMod.castHom hpN (ZMod p))
    exact hu.ne_zero
  have hndvd_q : ¬ orderOf γ ∣ (N + 1) / q := by
    intro hd
    exact hUp_q_ne ((hγ_iff ((N + 1) / q)).mpr hd)
  have hqN1 : q ∣ N + 1 := dvd_trans hqF hdvd
  have hpow_dvd : q ^ (N + 1).factorization q ∣ orderOf γ :=
    prime_pow_factorization_dvd_of_not_dvd_div (Nat.succ_ne_zero N) hq hqN1 hdvd_N1 hndvd_q
  have hF_ne : F₁ ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.succ_ne_zero N) hdvd
  have hle_fac : F₁.factorization q ≤ (N + 1).factorization q :=
    (Nat.factorization_le_iff_dvd hF_ne (Nat.succ_ne_zero N)).mpr hdvd q
  exact dvd_trans (pow_dvd_pow q hle_fac) (dvd_trans hpow_dvd hγ_dvd)

/-- **Lucas $(N + 1)$ prime-factor congruence**: if $N$ is odd, $F_1 \mid N + 1$, $p \mid N$ is
prime with $(P^2 - 4 Q \bmod p) \ne 0$, $U_{N+1}(P, Q) \equiv 0 \pmod{N}$, and
$U_{(N+1)/q}(P, Q)$ is a unit modulo $N$ for every prime $q \mid F_1$, then
$F_1 \mid p - \left(\frac{P^2 - 4 Q}{p}\right)$. -/
theorem lucasNPlus1_primeFactor_dvd {N F₁ p : ℕ}
    (hodd : Odd N) (hdvd : F₁ ∣ N + 1) (hp : p.Prime) (hpN : p ∣ N)
    {P Q : ℤ} (hD : ((P ^ 2 - 4 * Q : ℤ) : ZMod p) ≠ 0)
    (hU : LinearRecurrence.lucasU (P : ZMod N) (Q : ZMod N) (N + 1) = 0)
    (hunit : ∀ q : ℕ, q.Prime → q ∣ F₁ →
      IsUnit (LinearRecurrence.lucasU (P : ZMod N) (Q : ZMod N) ((N + 1) / q))) :
    F₁ ∣ (if jacobiSym (P ^ 2 - 4 * Q) p = 1 then p - 1 else p + 1) := by
  have hF_ne : F₁ ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.succ_ne_zero N) hdvd
  have htarget_ne : (if jacobiSym (P ^ 2 - 4 * Q) p = 1 then p - 1 else p + 1) ≠ 0 := by
    have hp2 : 2 ≤ p := hp.two_le
    split_ifs <;> omega
  refine dvd_of_prime_pow_dvd hF_ne htarget_ne fun q hq hqF ↦ ?_
  exact lucasNPlus1_primeFactor_primePow_dvd hodd hdvd hp hpN hq hqF hD hU (hunit q hq hqF)

/-! ### Part 2: Morrison–Brillhart–Lehmer–Selfridge $(N + 1)$-Primality Theorems -/

/-- **Morrison's sharp $(N + 1)$-primality theorem (squared form)**: if $N > 1$ is odd,
$F_1 \mid N + 1$, $N < F_1^2$, $(D / N) = -1$ where $D = P^2 - 4 Q$, $U_{N+1}(P, Q) = 0$ in
$\mathbb{Z}/N\mathbb{Z}$, and $U_{(N+1)/q}(P, Q)$ is a unit in $\mathbb{Z}/N\mathbb{Z}$ for every
prime $q \mid F_1$, then $N$ is prime. -/
theorem morrisonBrillhart_lucasSequenceNPlus1_isPrime_sq {N F₁ : ℕ}
    (hN : 1 < N) (hodd : Odd N) (hdvd : F₁ ∣ N + 1) (hsq : N < F₁ ^ 2)
    (P Q : ℤ) (hjac : jacobiSym (P ^ 2 - 4 * Q) N = -1)
    (hU : LinearRecurrence.lucasU (P : ZMod N) (Q : ZMod N) (N + 1) = 0)
    (hunit : ∀ q : ℕ, q.Prime → q ∣ F₁ →
      IsUnit (LinearRecurrence.lucasU (P : ZMod N) (Q : ZMod N) ((N + 1) / q))) :
    N.Prime := by
  by_cases hF3 : F₁ ≤ 3
  · have hN9 : N < 9 := lt_of_lt_of_le hsq (by nlinarith)
    obtain ⟨k, rfl⟩ := hodd
    have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk with rfl | rfl | rfl <;> norm_num
  have _hF4 : 4 ≤ F₁ := by omega
  have hjac_ne : jacobiSym (P ^ 2 - 4 * Q) N ≠ 0 := by omega
  have hprime_dvd : ∀ p : ℕ, p.Prime → p ∣ N →
      F₁ ∣ (if jacobiSym (P ^ 2 - 4 * Q) p = 1 then p - 1 else p + 1) := by
    intro p hp hpN
    have hDp : ((P ^ 2 - 4 * Q : ℤ) : ZMod p) ≠ 0 :=
      int_cast_zmod_ne_zero_of_jacobi_ne_zero (by omega) hp hpN hjac_ne
    exact lucasNPlus1_primeFactor_dvd hodd hdvd hp hpN hDp hU hunit
  have hprime_lb : ∀ p : ℕ, p.Prime → p ∣ N → F₁ - 1 ≤ p := by
    intro p hp hpN
    have h := hprime_dvd p hp hpN
    split_ifs at h
    · have hle : F₁ ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) h
      omega
    · have hle : F₁ ≤ p + 1 := Nat.le_of_dvd (by omega) h
      omega
  by_contra hnotp
  set p₁ : ℕ := N.minFac
  have hp₁ : p₁.Prime := Nat.minFac_prime (by omega)
  have hp₁N : p₁ ∣ N := Nat.minFac_dvd N
  obtain ⟨m, hm_eqN⟩ := Nat.minFac_dvd N
  have hN_eq : p₁ * m = N := hm_eqN.symm
  have hm_gt1 : 1 < m := by
    by_contra hm1
    have hm0 : m ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hN_eq
      omega
    have hmeq : m = 1 := by omega
    rw [hmeq, mul_one] at hN_eq
    exact hnotp (hN_eq ▸ hp₁)
  set p₂ : ℕ := m.minFac
  have hp₂ : p₂.Prime := Nat.minFac_prime (by omega)
  have hp₂m : p₂ ∣ m := Nat.minFac_dvd m
  have hp₂N : p₂ ∣ N := dvd_trans hp₂m ⟨p₁, by rw [mul_comm, hN_eq]⟩
  obtain ⟨r, hr_eqm⟩ := Nat.minFac_dvd m
  have hm_eq : p₂ * r = m := hr_eqm.symm
  have hN_eq3 : p₁ * p₂ * r = N := by
    calc
      p₁ * p₂ * r = p₁ * (p₂ * r) := mul_assoc p₁ p₂ r
      _ = p₁ * m := by rw [hm_eq]
      _ = N := hN_eq
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have : r = 0 := by omega
    rw [this, mul_zero] at hN_eq3
    omega
  by_cases hr1 : 1 < r
  · set p₃ : ℕ := r.minFac
    have hp₃ : p₃.Prime := Nat.minFac_prime (by omega)
    have hp₃r : p₃ ∣ r := Nat.minFac_dvd r
    have hp₃N : p₃ ∣ N := dvd_trans hp₃r ⟨p₁ * p₂, by rw [mul_comm, hN_eq3]⟩
    have hlb₁ : F₁ - 1 ≤ p₁ := hprime_lb p₁ hp₁ hp₁N
    have hlb₂ : F₁ - 1 ≤ p₂ := hprime_lb p₂ hp₂ hp₂N
    have hlb₃ : F₁ - 1 ≤ p₃ := hprime_lb p₃ hp₃ hp₃N
    have hp₃_le : p₃ ≤ r := Nat.le_of_dvd (by omega) hp₃r
    have hprod : (F₁ - 1) ^ 3 ≤ N := by
      calc
        (F₁ - 1) ^ 3 = (F₁ - 1) * (F₁ - 1) * (F₁ - 1) := by ring
        _ ≤ p₁ * p₂ * r := Nat.mul_le_mul (Nat.mul_le_mul hlb₁ hlb₂) (le_trans hlb₃ hp₃_le)
        _ = N := hN_eq3
    have hF_cube : F₁ ^ 2 ≤ (F₁ - 1) ^ 3 := by
      zify [show 1 ≤ F₁ by omega]
      nlinarith
    omega
  · have hreq : r = 1 := by omega
    have hN2 : p₁ * p₂ = N := by simpa [hreq] using hN_eq3
    have hp₁_le_p₂ : p₁ ≤ p₂ := Nat.minFac_le_of_dvd hp₂.two_le hp₂N
    have hp₁_lt : p₁ < F₁ := by
      by_contra hge
      have h1 : F₁ ≤ p₁ := by omega
      have _h2 : F₁ ≤ p₂ := le_trans h1 hp₁_le_p₂
      have : F₁ ^ 2 ≤ p₁ * p₂ := by nlinarith
      omega
    have hp₁_eq : p₁ = F₁ - 1 := by
      have hlb₁ := hprime_lb p₁ hp₁ hp₁N
      omega
    have hDp₁ : ((P ^ 2 - 4 * Q : ℤ) : ZMod p₁) ≠ 0 :=
      int_cast_zmod_ne_zero_of_jacobi_ne_zero (by omega) hp₁ hp₁N hjac_ne
    have hjac₁ : jacobiSym (P ^ 2 - 4 * Q) p₁ = -1 := by
      have : Fact p₁.Prime := ⟨hp₁⟩
      rcases jacobiSym_eq_one_or_neg_one_of_prime hDp₁ with h1 | hm1
      · have hd := hprime_dvd p₁ hp₁ hp₁N
        simp only [h1, ↓reduceIte] at hd
        have hle : F₁ ≤ p₁ - 1 := Nat.le_of_dvd (by have := hp₁.two_le; omega) hd
        omega
      · exact hm1
    have hjac₂ : jacobiSym (P ^ 2 - 4 * Q) p₂ = 1 := by
      have : NeZero p₁ := ⟨hp₁.ne_zero⟩
      have : NeZero p₂ := ⟨hp₂.ne_zero⟩
      have hmul : jacobiSym (P ^ 2 - 4 * Q) N =
          jacobiSym (P ^ 2 - 4 * Q) p₁ * jacobiSym (P ^ 2 - 4 * Q) p₂ := by
        rw [← hN2, jacobiSym.mul_right]
      rw [hjac, hjac₁] at hmul
      omega
    have hp₂_dvd : F₁ ∣ p₂ - 1 := by
      have hd := hprime_dvd p₂ hp₂ hp₂N
      simpa only [hjac₂, ↓reduceIte] using hd
    obtain ⟨k, hk⟩ := hp₂_dvd
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have : k = 0 := by omega
      rw [this, mul_zero] at hk
      have := hp₂.two_le
      omega
    have hk_eq1 : k = 1 := by
      by_contra hk2
      have hge2 : 2 ≤ k := by omega
      have hp₂_ge : 2 * F₁ + 1 ≤ p₂ := by
        have hp2_1 : 1 ≤ p₂ := hp₂.pos
        zify [hp2_1] at hk ⊢
        nlinarith
      have hprod : F₁ ^ 2 ≤ p₁ * p₂ := by
        zify [show 1 ≤ F₁ by omega] at hp₁_eq hp₂_ge ⊢
        nlinarith
      omega
    have hp₂_eq : p₂ = F₁ + 1 := by
      rw [hk_eq1, mul_one] at hk
      have := hp₂.pos
      omega
    have hN1_eq : N + 1 = F₁ ^ 2 := by
      have hNval : N = (F₁ - 1) * (F₁ + 1) := by rw [← hN2, hp₁_eq, hp₂_eq]
      zify [show 1 ≤ F₁ by omega] at hNval ⊢
      linarith
    set q : ℕ := F₁.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hqF : q ∣ F₁ := Nat.minFac_dvd F₁
    have hF_dvd_div : F₁ ∣ (N + 1) / q := by
      obtain ⟨s, hs⟩ := hqF
      refine ⟨s, ?_⟩
      have hN1q : N + 1 = q * (F₁ * s) := by
        rw [hN1_eq, sq]
        conv_lhs => rhs; rw [hs]
        ring
      rw [hN1q, Nat.mul_div_cancel_left _ hq.pos]
    have : Fact p₁.Prime := ⟨hp₁⟩
    have hp₁_ne2 : p₁ ≠ 2 := by
      intro h2
      obtain ⟨_, _⟩ := hodd
      obtain ⟨_, _⟩ := hp₁N
      omega
    have hQ0 : (Q : ZMod p₁) ≠ 0 := lucasU_primeFactor_Q_ne_zero hp₁N hDp₁ hU
    obtain ⟨γ, hγ_iff, hγ_dvd⟩ := lucasQuad_frobenius_rank hp₁_ne2 P Q hDp₁ hQ0
    have hne1 : jacobiSym (P ^ 2 - 4 * Q) p₁ ≠ 1 := by omega
    simp only [hne1, ↓reduceIte] at hγ_dvd
    have hp₁_succ : p₁ + 1 = F₁ := by omega
    rw [hp₁_succ] at hγ_dvd
    have hγ_dvd_div : orderOf γ ∣ (N + 1) / q := dvd_trans hγ_dvd hF_dvd_div
    have hUp_zero : LinearRecurrence.lucasU (P : ZMod p₁) (Q : ZMod p₁) ((N + 1) / q) = 0 :=
      (hγ_iff ((N + 1) / q)).mpr hγ_dvd_div
    have hUp_unit :
        IsUnit (LinearRecurrence.lucasU (P : ZMod p₁) (Q : ZMod p₁) ((N + 1) / q)) := by
      simpa [LinearRecurrence.map_lucasU] using
        (hunit q hq hqF).map (ZMod.castHom hp₁N (ZMod p₁))
    exact hUp_unit.ne_zero hUp_zero

/-- **Morrison–Brillhart–Lehmer–Selfridge $(N + 1)$-primality theorem**: if $N > 1$ is odd,
$F_1 \mid N + 1$, $\sqrt{N} < F_1$, $(D / N) = -1$ where $D = P^2 - 4 Q$,
$U_{N+1}(P, Q) \equiv 0 \pmod{N}$, and $U_{(N+1)/q}(P, Q)$ is a unit modulo $N$ for every prime
$q \mid F_1$, then $N$ is prime. -/
theorem morrisonBrillhart_lucasSequenceNPlus1_isPrime {N F₁ : ℕ}
    (hN : 1 < N) (hodd : Odd N) (hdvd : F₁ ∣ N + 1) (hsqrt : Real.sqrt (N : ℝ) < (F₁ : ℝ))
    (P Q : ℤ) (hjac : jacobiSym (P ^ 2 - 4 * Q) N = -1)
    (hU : LinearRecurrence.lucasU (P : ZMod N) (Q : ZMod N) (N + 1) = 0)
    (hunit : ∀ q : ℕ, q.Prime → q ∣ F₁ →
      IsUnit (LinearRecurrence.lucasU (P : ZMod N) (Q : ZMod N) ((N + 1) / q))) :
    N.Prime := by
  have hsq_real : (N : ℝ) < (F₁ : ℝ) ^ 2 := by
    have hsq := mul_self_lt_mul_self (Real.sqrt_nonneg (N : ℝ)) hsqrt
    rwa [Real.mul_self_sqrt (Nat.cast_nonneg N), ← sq] at hsq
  have hsq : N < F₁ ^ 2 := by exact_mod_cast hsq_real
  exact morrisonBrillhart_lucasSequenceNPlus1_isPrime_sq hN hodd hdvd hsq P Q hjac hU hunit

/-- **Brillhart–Lehmer–Selfridge varying-parameter $(N + 1)$-primality theorem**: for a fixed
discriminant $D$ coprime to $N$, if $N > 1$ is odd, $F_1 \mid N + 1$, $N < (F_1 - 1)^2$, and
for every prime $q \mid F_1$ there exist $(P, Q)$ with $P^2 - 4 Q = D$,
$U_{N+1}(P, Q) = 0$ in $\mathbb{Z}/N\mathbb{Z}$, and $U_{(N+1)/q}(P, Q)$ a unit in
$\mathbb{Z}/N\mathbb{Z}$, then $N$ is prime. -/
theorem bls_lucasSequenceNPlus1_isPrime_of_sub_one_sq {N F₁ : ℕ}
    (hN : 1 < N) (hodd : Odd N) (hdvd : F₁ ∣ N + 1) (hsq : N < (F₁ - 1) ^ 2)
    (D : ℤ) (hcop : Nat.Coprime D.natAbs N)
    (hwit : ∀ q : ℕ, q.Prime → q ∣ F₁ →
      ∃ P Q : ℤ, P ^ 2 - 4 * Q = D ∧
        LinearRecurrence.lucasU (P : ZMod N) (Q : ZMod N) (N + 1) = 0 ∧
        IsUnit (LinearRecurrence.lucasU (P : ZMod N) (Q : ZMod N) ((N + 1) / q))) :
    N.Prime := by
  have hF_ne : F₁ ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.succ_ne_zero N) hdvd
  have hprime_lb : ∀ p : ℕ, p.Prime → p ∣ N → F₁ - 1 ≤ p := by
    intro p hp hpN
    have hDp : (D : ZMod p) ≠ 0 := int_cast_zmod_ne_zero_of_coprime hp hpN hcop
    have htarget_ne : (if jacobiSym D p = 1 then p - 1 else p + 1) ≠ 0 := by
      have := hp.two_le
      split_ifs <;> omega
    have hF_dvd : F₁ ∣ (if jacobiSym D p = 1 then p - 1 else p + 1) := by
      refine dvd_of_prime_pow_dvd hF_ne htarget_ne fun q hq hqF ↦ ?_
      obtain ⟨P, Q, hPQ, hU, hunit⟩ := hwit q hq hqF
      have hDp' : ((P ^ 2 - 4 * Q : ℤ) : ZMod p) ≠ 0 := hPQ.symm ▸ hDp
      have h := lucasNPlus1_primeFactor_primePow_dvd hodd hdvd hp hpN hq hqF hDp' hU hunit
      rwa [hPQ] at h
    split_ifs at hF_dvd
    · have hle : F₁ ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) hF_dvd
      omega
    · have hle : F₁ ≤ p + 1 := Nat.le_of_dvd (by omega) hF_dvd
      omega
  by_contra hnotp
  set p₁ : ℕ := N.minFac
  have hp₁ : p₁.Prime := Nat.minFac_prime (by omega)
  have hp₁N : p₁ ∣ N := Nat.minFac_dvd N
  obtain ⟨m, hm_eqN⟩ := Nat.minFac_dvd N
  have hN_eq : p₁ * m = N := hm_eqN.symm
  have hm_gt1 : 1 < m := by
    by_contra hm1
    have hm0 : m ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hN_eq
      omega
    have : m = 1 := by omega
    rw [this, mul_one] at hN_eq
    exact hnotp (hN_eq ▸ hp₁)
  set p₂ : ℕ := m.minFac
  have hp₂ : p₂.Prime := Nat.minFac_prime (by omega)
  have hp₂m : p₂ ∣ m := Nat.minFac_dvd m
  have hp₂N : p₂ ∣ N := dvd_trans hp₂m ⟨p₁, by rw [mul_comm, hN_eq]⟩
  have hp₂_le : p₂ ≤ m := Nat.le_of_dvd (by omega) hp₂m
  have hlb₁ : F₁ - 1 ≤ p₁ := hprime_lb p₁ hp₁ hp₁N
  have hlb₂ : F₁ - 1 ≤ p₂ := hprime_lb p₂ hp₂ hp₂N
  have hprod : (F₁ - 1) ^ 2 ≤ N := by
    calc
      (F₁ - 1) ^ 2 = (F₁ - 1) * (F₁ - 1) := by ring
      _ ≤ p₁ * m := Nat.mul_le_mul hlb₁ (le_trans hlb₂ hp₂_le)
      _ = N := hN_eq
  omega

/-- Concrete positive witness for Morrison's $(N + 1)$-primality theorem at $N = 31$ with
$F_1 = 8 \mid 32$ and Lucas parameters $(P, Q) = (3, -1)$ ($D = 13$, $(13 / 31) = -1$). -/
theorem morrisonBrillhart_prime_31 : (31 : ℕ).Prime := by
  refine morrisonBrillhart_lucasSequenceNPlus1_isPrime_sq (F₁ := 8) (P := 3) (Q := -1)
    (by decide) ⟨15, by decide⟩ (by decide) (by decide) ?_ ?_ ?_
  · norm_num
  · decide
  · intro q hq hq8
    have hq2 : q = 2 := by
      have hd : q ∣ 2 ^ 3 := by simpa using hq8
      exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd)
    subst hq2
    change IsUnit (LinearRecurrence.lucasU (3 : ZMod 31) (-1 : ZMod 31) 16)
    have hval : LinearRecurrence.lucasU (3 : ZMod 31) (-1 : ZMod 31) 16 = 18 := by decide
    rw [hval]
    exact (ZMod.isUnit_iff_coprime 18 31).mpr (by decide)

/-- Sharpness witness for Morrison's $(N + 1)$-primality theorem at the odd composite $N = 27$
with $F_1 = 4 \mid 28$ and $(P, Q) = (2, 2)$ ($D = -4$): all hypotheses except $\sqrt{N} < F_1$
hold, and $27$ is not prime. -/
theorem morrisonBrillhart_sqrt_sharp_27 :
    1 < (27 : ℕ) ∧ Odd (27 : ℕ) ∧ 4 ∣ 27 + 1 ∧
      jacobiSym ((2 : ℤ) ^ 2 - 4 * 2) 27 = -1 ∧
      LinearRecurrence.lucasU ((2 : ℤ) : ZMod 27) ((2 : ℤ) : ZMod 27) (27 + 1) = 0 ∧
      (∀ q : ℕ, q.Prime → q ∣ 4 →
        IsUnit (LinearRecurrence.lucasU ((2 : ℤ) : ZMod 27) ((2 : ℤ) : ZMod 27)
          ((27 + 1) / q))) ∧
      ¬ (Real.sqrt (27 : ℝ) < (4 : ℝ)) ∧ ¬ (27 : ℕ).Prime := by
  refine ⟨by decide, ⟨13, by decide⟩, by decide, ?_, by decide, ?_, ?_, by decide⟩
  · norm_num
  · intro q hq hq4
    have hq2 : q = 2 := by
      have hd : q ∣ 2 ^ 2 := by simpa using hq4
      exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd)
    subst hq2
    have hval : LinearRecurrence.lucasU ((2 : ℤ) : ZMod 27) ((2 : ℤ) : ZMod 27) 14 = 7 := by
      decide
    rw [show (27 + 1) / 2 = 14 by decide, hval]
    exact (ZMod.isUnit_iff_coprime 7 27).mpr (by decide)
  · intro hlt
    have hsq := mul_self_lt_mul_self (Real.sqrt_nonneg (27 : ℝ)) hlt
    rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 27)] at hsq
    norm_num at hsq

/-! ### Part 3: Pocklington–Lehmer $(N - 1)$-Primality and Pepin's Test -/

/-- **Pocklington–Lehmer prime-factor congruence**: if $N > 1$, $F \mid N - 1$, and every prime
$q \mid F$ admits a base $a \in \mathbb{Z}/N\mathbb{Z}$ with $a^{N-1} = 1$ and
$a^{(N-1)/q} - 1 \in (\mathbb{Z}/N\mathbb{Z})^\times$, then $F \mid p - 1$ for every prime
$p \mid N$. -/
theorem pocklingtonLehmer_primeFactor_dvd {N F p : ℕ} (hN : 1 < N) (hdvd : F ∣ N - 1)
    (hp : p.Prime) (hpN : p ∣ N)
    (hwit : ∀ q : ℕ, q.Prime → q ∣ F →
      ∃ a : ZMod N, a ^ (N - 1) = 1 ∧ IsUnit (a ^ ((N - 1) / q) - 1)) :
    F ∣ p - 1 :=
  Nat.prime_dvd_sub_one_of_pocklington hN hdvd hp hpN hwit

/-- **Sharp Pocklington–Lehmer $(N - 1)$-primality theorem**: if $N > 1$, $F \mid N - 1$,
$N < (F + 1)^2$, and every prime $q \mid F$ admits a Pocklington witness modulo $N$, then $N$ is
prime. -/
theorem pocklingtonLehmer_partialFactorNMinus1_isPrime_succ_sq {N F : ℕ}
    (hN : 1 < N) (hdvd : F ∣ N - 1) (hlt : N < (F + 1) ^ 2)
    (hwit : ∀ q : ℕ, q.Prime → q ∣ F →
      ∃ a : ZMod N, a ^ (N - 1) = 1 ∧ IsUnit (a ^ ((N - 1) / q) - 1)) :
    N.Prime :=
  Nat.prime_of_pocklington hN hdvd hlt hwit

/-- **Pocklington–Lehmer partial $(N - 1)$-factorization primality theorem**: if $N > 1$,
$F \mid N - 1$, $\sqrt{N} < F$, and every prime $q \mid F$ admits a base
$a \in \mathbb{Z}/N\mathbb{Z}$ with $a^{N-1} = 1$ and
$a^{(N-1)/q} - 1 \in (\mathbb{Z}/N\mathbb{Z})^\times$, then $N$ is prime. -/
theorem pocklingtonLehmer_partialFactorNMinus1_isPrime {N F : ℕ}
    (hN : 1 < N) (hdvd : F ∣ N - 1) (hsqrt : Real.sqrt (N : ℝ) < (F : ℝ))
    (hwit : ∀ q : ℕ, q.Prime → q ∣ F →
      ∃ a : ZMod N, a ^ (N - 1) = 1 ∧ IsUnit (a ^ ((N - 1) / q) - 1)) :
    N.Prime :=
  pocklington_partialFactor_prime hN hdvd hsqrt hwit

/-- Concrete positive witness for Pocklington–Lehmer at $N = 73$ with $F = 9 \mid 72$ and base
$a = 5$. -/
theorem pocklingtonLehmer_prime_73 : (73 : ℕ).Prime := by
  refine pocklingtonLehmer_partialFactorNMinus1_isPrime (F := 9) (by decide) (by decide) ?_ ?_
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  · intro q hq hq9
    have hq3 : q = 3 := by
      have hd : q ∣ 3 ^ 2 := by simpa using hq9
      exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow hd)
    subst hq3
    refine ⟨5, by decide, ?_⟩
    have hval : (5 : ZMod 73) ^ ((73 - 1) / 3) - 1 = 7 := by decide
    rw [hval]
    exact (ZMod.isUnit_iff_coprime 7 73).mpr (by decide)

/-- Sharpness witness for Pocklington–Lehmer at $N = 15, F = 2$: every hypothesis except
$\sqrt{N} < F$ holds, and $15$ is composite. -/
theorem pocklingtonLehmer_sharp_fifteen :
    1 < (15 : ℕ) ∧ 2 ∣ 15 - 1 ∧
      (∀ q : ℕ, q.Prime → q ∣ 2 →
        ∃ a : ZMod 15, a ^ (15 - 1) = 1 ∧ IsUnit (a ^ ((15 - 1) / q) - 1)) ∧
      ¬ (Real.sqrt (15 : ℝ) < (2 : ℝ)) ∧ ¬ (15 : ℕ).Prime :=
  pocklington_sqrt_sharp_fifteen

/-- **Pepin's bidirectional primality test for Fermat numbers**: for every $n \ge 1$, the Fermat
number $F_n = 2^{2^n} + 1$ is prime if and only if $3^{2^{2^n - 1}} \equiv -1 \pmod{F_n}$. -/
theorem pepin_fermatNumber_prime_iff {n : ℕ} (hn : 1 ≤ n) :
    (2 ^ (2 ^ n) + 1).Prime ↔
      (3 : ZMod (2 ^ (2 ^ n) + 1)) ^ ((2 ^ (2 ^ n)) / 2) = -1 := by
  have h := pepin_fermatPrime_iff hn
  change (2 ^ (2 ^ n) + 1).Prime ↔
    (3 : ZMod (2 ^ (2 ^ n) + 1)) ^ ((2 ^ (2 ^ n) + 1 - 1) / 2) = -1 at h
  rwa [Nat.add_sub_cancel] at h

/-- Positive Pepin witness at $n = 1$: $F_1 = 5$ is prime. -/
theorem pepin_fermatNumber_one_prime : (2 ^ (2 ^ 1) + 1).Prime :=
  (pepin_fermatNumber_prime_iff (by decide)).mpr (by decide)

/-- Positive Pepin witness at $n = 2$: $F_2 = 17$ is prime. -/
theorem pepin_fermatNumber_two_prime : (2 ^ (2 ^ 2) + 1).Prime :=
  (pepin_fermatNumber_prime_iff (by decide)).mpr (by decide)

/-- Positive Pepin witness at $n = 3$: $F_3 = 257$ is prime. -/
theorem pepin_fermatNumber_three_prime : (2 ^ (2 ^ 3) + 1).Prime :=
  (pepin_fermatNumber_prime_iff (by decide)).mpr (by decide)

/-- Sharpness witness for Pepin's test at $n = 0$: $F_0 = 3$ is prime, yet
$3^{(F_0 - 1)/2} = 3^1 = 0 \not\equiv -1 \pmod{3}$, showing the hypothesis $1 \le n$ is sharp. -/
theorem pepin_fermatNumber_zero_sharp :
    (2 ^ (2 ^ 0) + 1).Prime ∧
      (3 : ZMod (2 ^ (2 ^ 0) + 1)) ^ ((2 ^ (2 ^ 0)) / 2) ≠ -1 :=
  ⟨by norm_num, by decide⟩

/-! ### Part 4: Vaughan Pratt's Recursive `NP` Primality Certificate Trees -/

mutual
  /-- Recursive depth of a `PrattCertificate` tree: `0` at the base leaf `primeTwo`, and
  `1 + max_i depth(sub_i)` at an `oddPrime` node. -/
  def prattTreeDepth : PrattCertificate → ℕ
    | .primeTwo => 0
    | .oddPrime _ _ factors => 1 + prattTreeDepthList factors

  /-- Maximum recursive depth across a list of factor subcertificates (`0` for empty). -/
  private def prattTreeDepthList : List (ℕ × ℕ × PrattCertificate) → ℕ
    | [] => 0
    | (_, _, sub) :: rest => max (prattTreeDepth sub) (prattTreeDepthList rest)
end

private lemma prattTreeDepthList_eq_foldr :
    ∀ factors : List (ℕ × ℕ × PrattCertificate),
      prattTreeDepthList factors =
        (factors.map fun (_, _, sub) ↦ prattTreeDepth sub).foldr max 0
  | [] => rfl
  | (_, _, sub) :: rest => by
    simp only [prattTreeDepthList, List.map_cons, List.foldr_cons,
      prattTreeDepthList_eq_foldr rest]

/-- The base leaf `PrattCertificate.primeTwo` has tree depth `0`. -/
@[simp]
theorem prattTreeDepth_primeTwo : prattTreeDepth .primeTwo = 0 := by
  simp only [prattTreeDepth]

/-- The tree depth of an `oddPrime` Pratt certificate node is `1` plus the maximum depth of its
child subcertificates. -/
@[simp]
theorem prattTreeDepth_oddPrime (p a : ℕ) (factors : List (ℕ × ℕ × PrattCertificate)) :
    prattTreeDepth (.oddPrime p a factors) =
      1 + (factors.map fun (_, _, sub) ↦ prattTreeDepth sub).foldr max 0 := by
  simp only [prattTreeDepth, prattTreeDepthList_eq_foldr]

private lemma prattTreeDepthList_le_iff (k : ℕ) :
    ∀ factors : List (ℕ × ℕ × PrattCertificate),
      prattTreeDepthList factors ≤ k ↔ ∀ entry ∈ factors, prattTreeDepth entry.2.2 ≤ k
  | [] => by simp [prattTreeDepthList]
  | (q, e, sub) :: rest => by
    simp only [prattTreeDepthList, max_le_iff, List.mem_cons, forall_eq_or_imp,
      prattTreeDepthList_le_iff k rest]

private lemma prattTreeDepth_eq_zero_of_target_two {c : PrattCertificate}
    (ht : c.target = 2) (hv : c.verify = true) : prattTreeDepth c = 0 := by
  cases c with
  | primeTwo => simp only [prattTreeDepth_primeTwo]
  | oddPrime p a factors =>
    simp only [PrattCertificate.target_oddPrime] at ht
    subst ht
    rw [PrattCertificate.verify_oddPrime_eq_true_iff] at hv
    omega

private lemma dvd_prod_of_mem_factors {q e : ℕ} {sub : PrattCertificate}
    {factors : List (ℕ × ℕ × PrattCertificate)}
    (hmem : (q, e, sub) ∈ factors) (he : 1 ≤ e) :
    q ∣ (factors.map fun (r, k, _) ↦ r ^ k).prod := by
  have hpow : q ^ e ∣ (factors.map fun (r, k, _) ↦ r ^ k).prod :=
    List.dvd_prod (List.mem_map.mpr ⟨(q, e, sub), hmem, rfl⟩)
  exact dvd_trans (dvd_pow_self q (by omega)) hpow

private lemma prattTreeDepth_le_natLog_aux (c : PrattCertificate) (hv : c.verify = true) :
    prattTreeDepth c ≤ Nat.log 2 c.target := by
  match c with
  | .primeTwo => simp
  | .oddPrime p a factors =>
    have hp : p.Prime := prattCertificate_sound hv
    have hv' := (PrattCertificate.verify_oddPrime_eq_true_iff p a factors).mp hv
    obtain ⟨hp2, _, hprod, _, hall⟩ := hv'
    have hlog_pos : 1 ≤ Nat.log 2 p :=
      Nat.le_log_of_pow_le one_lt_two (by omega : 2 ^ 1 ≤ p)
    have hlist : prattTreeDepthList factors ≤ Nat.log 2 p - 1 := by
      rw [prattTreeDepthList_le_iff]
      intro ⟨q, e, sub⟩ hmem
      dsimp only
      have hentry := hall (q, e, sub) hmem
      dsimp only at hentry
      obtain ⟨he, hsub_t, hsub_v, _⟩ := hentry
      by_cases hq2 : q = 2
      · have h0 : prattTreeDepth sub = 0 :=
          prattTreeDepth_eq_zero_of_target_two (hsub_t.trans hq2) hsub_v
        omega
      · have hih : prattTreeDepth sub ≤ Nat.log 2 q := by
          simpa [hsub_t] using prattTreeDepth_le_natLog_aux sub hsub_v
        have hq : q.Prime := hsub_t ▸ prattCertificate_sound hsub_v
        have hq_odd : Odd q := hq.odd_of_ne_two hq2
        have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
        have h2_dvd : 2 ∣ p - 1 := by
          obtain ⟨k, hk⟩ := hp_odd
          exact ⟨k, by omega⟩
        have hq_dvd : q ∣ p - 1 := by
          rw [hprod]
          exact dvd_prod_of_mem_factors hmem he
        have hcop : Nat.Coprime 2 q := by
          rw [Nat.coprime_two_left]
          exact hq_odd
        have h2q_dvd : 2 * q ∣ p - 1 := hcop.mul_dvd_of_dvd_of_dvd h2_dvd hq_dvd
        have h2q_le : 2 * q ≤ p := le_trans (Nat.le_of_dvd (by omega) h2q_dvd) (Nat.sub_le p 1)
        have hlog_step : Nat.log 2 q + 1 ≤ Nat.log 2 p := by
          refine Nat.le_log_of_pow_le one_lt_two ?_
          calc
            2 ^ (Nat.log 2 q + 1) = 2 * 2 ^ Nat.log 2 q := by rw [pow_succ']
            _ ≤ 2 * q := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hq.ne_zero)
            _ ≤ p := h2q_le
        omega
    change 1 + prattTreeDepthList factors ≤ Nat.log 2 p
    omega
termination_by sizeOf c
decreasing_by
  have h1 : sizeOf sub < sizeOf (q, e, sub) := by
    simp only [Prod.mk.sizeOf_spec]
    omega
  have h2 : sizeOf (q, e, sub) < sizeOf factors := List.sizeOf_lt_of_mem hmem
  simp only [PrattCertificate.oddPrime.sizeOf_spec]
  omega

/-- **Logarithmic depth bound for verified Pratt certificates**: every verified `PrattCertificate`
has recursive tree depth at most $\lfloor \log_2(c.\mathrm{target}) \rfloor$. -/
theorem prattTreeDepth_le_natLog_of_verify {c : PrattCertificate} (h : c.verify = true) :
    prattTreeDepth c ≤ Nat.log 2 c.target :=
  prattTreeDepth_le_natLog_aux c h

/-- **Vaughan Pratt's recursive `NP` primality certificate theorem**:
1. *Soundness*: every verified `PrattCertificate` certifies a prime target.
2. *Completeness, succinctness, and logarithmic depth*: every prime $p$ admits a verified
   `PrattCertificate` with target $p$, node count at most $2 \lfloor \log_2 p \rfloor$ and at
   most $(2 / \log 2) \log p - 1$, and tree depth at most $\lfloor \log_2 p \rfloor$. -/
theorem prattCertificateTree_soundComplete_logDepth :
    (∀ c : PrattCertificate, c.verify = true → c.target.Prime) ∧
    (∀ p : ℕ, p.Prime →
      ∃ c : PrattCertificate,
        c.target = p ∧
        c.verify = true ∧
        c.nodeCount ≤ 2 * Nat.log 2 p ∧
        (c.nodeCount : ℝ) ≤ (2 / Real.log 2) * Real.log p - 1 ∧
        prattTreeDepth c ≤ Nat.log 2 p) := by
  refine ⟨fun c h ↦ prattCertificate_sound h, fun p hp ↦ ?_⟩
  obtain ⟨c, htarget, hverify, hpow⟩ := prattCertificate_complete_succinct hp
  refine ⟨c, htarget, hverify, ?_, ?_, ?_⟩
  · have hp2_ne : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
    have hle_log : c.nodeCount + 1 ≤ Nat.log 2 (p ^ 2) :=
      Nat.le_log_of_pow_le one_lt_two hpow
    have hlog_lt : Nat.log 2 (p ^ 2) < 2 * Nat.log 2 p + 2 := by
      refine Nat.log_lt_of_lt_pow hp2_ne ?_
      have hlt_p : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self one_lt_two p
      calc
        p ^ 2 < (2 ^ (Nat.log 2 p + 1)) ^ 2 := Nat.pow_lt_pow_left hlt_p (by decide)
        _ = 2 ^ (2 * Nat.log 2 p + 2) := by rw [← pow_mul]; ring_nf
    omega
  · have _hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hpow_real : ((2 : ℝ) ^ (c.nodeCount + 1)) ≤ (p : ℝ) ^ 2 := by exact_mod_cast hpow
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hlog_le : Real.log ((2 : ℝ) ^ (c.nodeCount + 1)) ≤ Real.log ((p : ℝ) ^ 2) :=
      Real.log_le_log (by positivity) hpow_real
    rw [Real.log_pow, Real.log_pow] at hlog_le
    push_cast at hlog_le
    have hdiv : ((c.nodeCount : ℝ) + 1) ≤ (2 * Real.log (p : ℝ)) / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).mpr (by linarith)
    linarith [show (2 * Real.log (p : ℝ)) / Real.log 2 = (2 / Real.log 2) * Real.log (p : ℝ) by
      ring]
  · simpa [htarget] using prattTreeDepth_le_natLog_of_verify hverify

/-- Concrete verified Pratt certificate for the Mersenne prime $127$ together with its tree depth
$3 \le \lfloor \log_2 127 \rfloor = 6$. -/
theorem prattCertificate_127_valid_depth :
    let cert2 : PrattCertificate := .primeTwo
    let cert3 : PrattCertificate := .oddPrime 3 2 [(2, 1, cert2)]
    let cert7 : PrattCertificate := .oddPrime 7 3 [(2, 1, cert2), (3, 1, cert3)]
    let cert127 : PrattCertificate := .oddPrime 127 3 [(2, 1, cert2), (3, 2, cert3), (7, 1, cert7)]
    cert127.target = 127 ∧ cert127.verify = true ∧ prattTreeDepth cert127 = 3 ∧
      (127 : ℕ).Prime := by
  intro cert2 cert3 cert7 cert127
  obtain ⟨ht, hv, hp⟩ := prattCertificate_127_valid
  refine ⟨ht, hv, ?_, hp⟩
  simp [cert127, cert7, cert3, cert2]

/-- Concrete verified Pratt certificate for the Fermat prime $257$ together with its tree depth
$1 \le \lfloor \log_2 257 \rfloor = 8$. -/
theorem prattCertificate_257_valid_depth :
    let cert257 : PrattCertificate := .oddPrime 257 3 [(2, 8, .primeTwo)]
    cert257.target = 257 ∧ cert257.verify = true ∧ prattTreeDepth cert257 = 1 ∧
      (257 : ℕ).Prime := by
  intro cert257
  obtain ⟨ht, hv, hp⟩ := prattCertificate_257_valid
  refine ⟨ht, hv, ?_, hp⟩
  simp [cert257]

/-- Negative witness: the composite candidate $9$ is rejected by the Pratt verifier. -/
theorem prattCertificate_composite_nine_invalid :
    (PrattCertificate.oddPrime 9 2 [(2, 3, .primeTwo)]).verify = false :=
  PaperLib.NumberTheory.Prime.prattCertificate_composite_nine_invalid

/-- Negative witness: a certificate for $5$ listing duplicate prime factor entries is rejected. -/
theorem prattCertificate_duplicate_factor_invalid :
    (PrattCertificate.oddPrime 5 2 [(2, 1, .primeTwo), (2, 1, .primeTwo)]).verify = false :=
  PaperLib.NumberTheory.Prime.prattCertificate_duplicate_factor_invalid

end PaperLib.NumberTheory.Prime.LucasPratt
