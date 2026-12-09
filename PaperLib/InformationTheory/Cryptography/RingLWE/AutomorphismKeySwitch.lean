module

public import CslibFrontier.Crypto.Computational.SIS.Polynomial
public import CslibFrontier.Foundations.Algebra.Negacyclic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Galois Automorphisms and Base-`2^b` RLWE Key-Switching over `Negacyclic (ZMod q) d`

Formalizes the algebraic and noise-control foundation shared by RLWE-based homomorphic encryption
(BGV, BFV, CKKS, TFHE) and ring-packing single-server PIR (InspiRING / ReInsPIRe):

1. **Coefficient Ring Maps & Negacyclic Monomials** (`mapPoly`, `castPoly`, `negacyclicMonomial`,
   `negacyclicX`): computable polynomial-ring homomorphisms induced by coefficient maps and
   negacyclic powers `X^e mod (X^d + 1)` for arbitrary `d ≠ 0` and commutative rings `R`.
2. **Galois Automorphisms (`galoisAutomorph`)**: for any `d ≠ 0` and odd `k : ℕ`, the ring
   endomorphism `τ_k : Negacyclic R d →+* Negacyclic R d` sending `X ↦ X^k`, matching
   `AdjoinRoot.lift` along `Cslib.Crypto.negacyclicEquiv` (`negacyclicEquiv_galoisAutomorph`),
   satisfying multiplicativity (`galoisAutomorph_mul`), composition (`galoisAutomorph_comp`),
   and—whenever `Nat.Coprime k d`—the exact signed-permutation coefficient formula
   (`coeffs_galoisAutomorph`) and `ℓ_∞` isometry (`abs_galoisAutomorph_le`).
3. **Power-of-Two Unit Group & Galois Trace**: for `d = 2 ^ m` (`m ≥ 2`), unique decomposition
   `(ZMod (2 * d))ˣ ≃ Fin (d / 2) × Fin 2` via `⟨5⟩ × ⟨-1⟩` (`zmod_twoMulPow_units_gen`),
   single-step half-trace cancellation (`halfTrace_cancel`), and the full Galois trace identity
   `∑_{k odd < 2d} τ_k(p) = (d : R) • algebraMap R _ (p.coeffs 0)` (`sum_galoisAutomorph_eq_const`)
   holding over arbitrary commutative rings `R` (including arbitrary `[NeZero q]` moduli `ZMod q`).
4. **Base-`2^b` Gadget Decomposition (`polyDecomp`)**: least-significant-first base-`2^b` digit
   decomposition over arbitrary `[NeZero q]` satisfying `q ≤ 2 ^ (ℓ * b)` with exact recomposition
   (`polyDecomp_recompose`) and `ℓ_∞` bound `≤ 2 ^ b` (`abs_polyDecomp_le`).
5. **RLWE Key-Switching & Automorphism Key-Switching** (`RLWECt`, `rlwePhase`, `RLWEKeySwitchKey`,
   `rlweKeySwitch`, `rlweAutomorphKS`): exact phase identities (`rlweKeySwitch_phase`,
   `rlweAutomorphKS_phase_eq`) and explicit `ℓ_∞` noise bound `‖e_ks‖_∞ ≤ ℓ * d * B_u * B_ksk`
   (`abs_ksNoise_le`, `rlweAutomorphKS_phase`) parameterized over arbitrary `[NeZero q]`.
6. **Non-Vacuity Witness**: `witness_d4_q17` on `d = 4` (`m = 2`), odd modulus `q = 17`, `b = 2`,
   `ℓ = 3` (`17 ≤ 64`).

## References
* Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*, ITCS 2012 (doi:10.1145/2090236.2090262) / ACM TOCT 2014
  (doi:10.1145/2633600).
* C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog Overhead*,
  EUROCRYPT 2012, LNCS 7237, pp. 465–482 (doi:10.1007/978-3-642-29011-4_28).
* C. Gentry, S. Halevi, and N. P. Smart, *Homomorphic Evaluation of the AES Circuit*, CRYPTO 2012,
  LNCS 7417, pp. 850–867 (doi:10.1007/978-3-642-32009-5_49).
* H. Chen, W. Dai, M. Kim, and Y. Song, *Efficient Homomorphic Conversion Between (Ring) LWE
  Ciphertexts*, ACNS 2021, LNCS 12726, pp. 460–479 (doi:10.1007/978-3-030-78372-3_18).
* V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*, EUROCRYPT 2010, LNCS 6110, pp. 1–23 (doi:10.1007/978-3-642-13190-5_1).
-/

public section

namespace PaperLib.InformationTheory.Cryptography.RingLWE

open Cslib

/-! ## Section 1: Coefficient Ring Maps and Negacyclic Monomials -/

/-- Lift a coefficient ring homomorphism `f : R →+* S` coefficientwise to a ring homomorphism
`Negacyclic R d →+* Negacyclic S d`. -/
@[expose] def mapPoly {R S : Type*} [CommRing R] [CommRing S] {d : ℕ} (f : R →+* S) :
    Negacyclic R d →+* Negacyclic S d where
  toFun p := Negacyclic.ofCoeffs (f ∘ p.coeffs)
  map_one' := by
    ext i
    simp only [Function.comp_apply, Negacyclic.coeffs_one]
    split_ifs <;> simp
  map_mul' p q := by
    ext i
    simpa only [Negacyclic.coeffs_ofCoeffs, Negacyclic.coeffs_mul] using
      congrFun (map_negacyclicMul f p.coeffs q.coeffs) i
  map_zero' := by
    ext i
    simp
  map_add' p q := by
    ext i
    simp

@[simp] theorem coeffs_mapPoly {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (f : R →+* S) (p : Negacyclic R d) (i : Fin d) :
    (mapPoly f p).coeffs i = f (p.coeffs i) := rfl

/-- Coefficientwise reduction of an integer negacyclic polynomial modulo `q`. -/
@[expose] def castPoly {d q : ℕ} : Negacyclic ℤ d →+* Negacyclic (ZMod q) d :=
  mapPoly (Int.castRingHom (ZMod q))

@[simp] theorem coeffs_castPoly {d q : ℕ} (p : Negacyclic ℤ d) (i : Fin d) :
    (castPoly (q := q) p).coeffs i = (p.coeffs i : ZMod q) := rfl

theorem mapPoly_smul {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (f : R →+* S) (r : R) (p : Negacyclic R d) :
    mapPoly f (r • p) = f r • mapPoly f p := by
  ext i
  simp

/-- The monomial `X^e mod (X^d + 1)` in `Negacyclic R d` for `d ≠ 0`: coefficient `(-1)^(e / d)`
at degree `e % d` and `0` elsewhere. -/
@[expose] def negacyclicMonomial {R : Type*} [CommRing R] {d : ℕ} (_hd : d ≠ 0) (e : ℕ) :
    Negacyclic R d :=
  Negacyclic.ofCoeffs fun i => if e % d = i.val then (-1 : R) ^ (e / d) else 0

@[simp] theorem coeffs_negacyclicMonomial {R : Type*} [CommRing R] {d : ℕ}
    (hd : d ≠ 0) (e : ℕ) (i : Fin d) :
    (negacyclicMonomial (R := R) hd e).coeffs i =
      if e % d = i.val then (-1 : R) ^ (e / d) else 0 := rfl

/-- The indeterminate `X mod (X^d + 1)` in `Negacyclic R d` for `d ≠ 0`. -/
@[expose] def negacyclicX {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0) : Negacyclic R d :=
  negacyclicMonomial hd 1

@[simp] theorem negacyclicMonomial_zero {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0) :
    negacyclicMonomial (R := R) hd 0 = 1 := by
  ext i
  simp only [coeffs_negacyclicMonomial, Nat.zero_mod, Nat.zero_div, pow_zero,
    Negacyclic.coeffs_one]
  by_cases hi : i.val = 0 <;> simp [hi, eq_comm]

theorem negacyclicMonomial_add {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0) (e₁ e₂ : ℕ) :
    negacyclicMonomial (R := R) hd (e₁ + e₂) =
      negacyclicMonomial hd e₁ * negacyclicMonomial hd e₂ := by
  have hpos : 0 < d := Nat.pos_of_ne_zero hd
  ext i
  simp only [Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct]
  let j₀ : Fin d := ⟨e₂ % d, Nat.mod_lt e₂ hpos⟩
  rw [Finset.sum_eq_single j₀]
  · simp only [coeffs_negacyclicMonomial, j₀, ↓reduceIte, rotMatrix, Matrix.of_apply]
    by_cases hji : e₂ % d ≤ i.val
    · rw [dite_eq_left hji]
      by_cases h1 : e₁ % d = i.val - e₂ % d
      · have hlt : e₁ % d + e₂ % d < d := by omega
        have hmod : (e₁ + e₂) % d = i.val := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt hlt]; omega
        have hdiv : (e₁ + e₂) / d = e₁ / d + e₂ / d := by
          have h1d := Nat.div_add_mod e₁ d
          have h2d := Nat.div_add_mod e₂ d
          have hsum : e₁ + e₂ = d * (e₁ / d + e₂ / d) + (e₁ % d + e₂ % d) := by linarith
          rw [hsum, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, add_zero]
        rw [ite_eq_left hmod, ite_eq_left h1, hdiv, pow_add]
      · have hne : (e₁ + e₂) % d ≠ i.val := by
          rw [Nat.add_mod]
          have hm1 := Nat.mod_lt e₁ hpos
          have hm2 := Nat.mod_lt e₂ hpos
          by_cases hlt : e₁ % d + e₂ % d < d
          · rw [Nat.mod_eq_of_lt hlt]; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [ite_eq_right hne, ite_eq_right h1, zero_mul]
    · rw [dite_eq_right hji]
      by_cases h1 : e₁ % d = d + i.val - e₂ % d
      · have hm1 := Nat.mod_lt e₁ hpos
        have hm2 := Nat.mod_lt e₂ hpos
        have hge : d ≤ e₁ % d + e₂ % d := by omega
        have hlt : e₁ % d + e₂ % d - d < d := by omega
        have hmod : (e₁ + e₂) % d = i.val := by
          rw [Nat.add_mod, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]; omega
        have hdiv : (e₁ + e₂) / d = e₁ / d + e₂ / d + 1 := by
          have h1d := Nat.div_add_mod e₁ d
          have h2d := Nat.div_add_mod e₂ d
          have hsum : e₁ + e₂ = d * (e₁ / d + e₂ / d + 1) + (e₁ % d + e₂ % d - d) := by
            have hmul : d * (e₁ / d + e₂ / d + 1) = d * (e₁ / d) + d * (e₂ / d) + d := by ring
            omega
          rw [hsum, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, add_zero]
        rw [ite_eq_left hmod, ite_eq_left h1, hdiv, pow_succ, pow_add]
        ring
      · have hne : (e₁ + e₂) % d ≠ i.val := by
          rw [Nat.add_mod]
          have hm1 := Nat.mod_lt e₁ hpos
          have hm2 := Nat.mod_lt e₂ hpos
          by_cases hlt : e₁ % d + e₂ % d < d
          · rw [Nat.mod_eq_of_lt hlt]; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [ite_eq_right hne, ite_eq_right h1, neg_zero, zero_mul]
  · intro j _ hj
    have hne : e₂ % d ≠ j.val := fun h => hj (Fin.ext h.symm)
    simp [coeffs_negacyclicMonomial, hne]
  · intro hj; exact absurd (Finset.mem_univ j₀) hj

theorem negacyclicMonomial_eq_pow {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0) (e : ℕ) :
    negacyclicMonomial (R := R) hd e = negacyclicX hd ^ e := by
  induction e with
  | zero => simp [negacyclicMonomial_zero]
  | succ e ih =>
    rw [pow_succ, ← ih, negacyclicX, ← negacyclicMonomial_add]

theorem negacyclicX_pow_d {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0) :
    negacyclicX (R := R) hd ^ d = -1 := by
  rw [← negacyclicMonomial_eq_pow]
  ext i
  simp only [coeffs_negacyclicMonomial, Nat.mod_self, Nat.div_self (Nat.pos_of_ne_zero hd),
    pow_one, Negacyclic.coeffs_neg, Pi.neg_apply, Negacyclic.coeffs_one]
  by_cases hi : i.val = 0 <;> simp [hi, eq_comm]

theorem negacyclicX_pow_two_mul_d {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0) :
    negacyclicX (R := R) hd ^ (2 * d) = 1 := by
  rw [mul_comm, pow_mul, negacyclicX_pow_d]
  ring

theorem negacyclicMonomial_add_d {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0) (e : ℕ) :
    negacyclicMonomial (R := R) hd (e + d) = -negacyclicMonomial hd e := by
  rw [negacyclicMonomial_add, negacyclicMonomial_eq_pow hd d, negacyclicX_pow_d, mul_neg_one]

theorem negacyclicMonomial_mod_two_mul {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0) (e : ℕ) :
    negacyclicMonomial (R := R) hd (e % (2 * d)) = negacyclicMonomial hd e := by
  conv_rhs => rw [← Nat.div_add_mod e (2 * d)]
  rw [negacyclicMonomial_eq_pow, negacyclicMonomial_eq_pow, pow_add, pow_mul,
    negacyclicX_pow_two_mul_d, one_pow, one_mul]

theorem mapPoly_negacyclicMonomial {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (f : R →+* S) (hd : d ≠ 0) (e : ℕ) :
    mapPoly f (negacyclicMonomial hd e) = negacyclicMonomial hd e := by
  ext i
  simp only [coeffs_mapPoly, coeffs_negacyclicMonomial]
  split_ifs <;> simp

theorem eq_sum_coeffs_smul_negacyclicMonomial {R : Type*} [CommRing R] {d : ℕ}
    (hd : d ≠ 0) (p : Negacyclic R d) :
    p = ∑ j : Fin d, p.coeffs j • negacyclicMonomial hd j.val := by
  ext i
  simp only [Negacyclic.coeffs_sum, Finset.sum_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
    coeffs_negacyclicMonomial, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp [Nat.mod_eq_of_lt i.isLt, Nat.div_eq_of_lt i.isLt]
  · intro j _ hji
    have hne : j.val % d ≠ i.val := by
      rw [Nat.mod_eq_of_lt j.isLt]
      exact fun h => hji (Fin.ext h)
    simp [hne]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Multiplication by any negacyclic monomial `X^e` is an `ℓ_∞` isometry over `ℤ`. -/
theorem abs_negacyclicMonomial_mul_le {d : ℕ} (hd : d ≠ 0) (e : ℕ)
    {p : Negacyclic ℤ d} {B : ℤ} (hp : ∀ j, |p.coeffs j| ≤ B) (i : Fin d) :
    |(negacyclicMonomial hd e * p).coeffs i| ≤ B := by
  have hpos : 0 < d := Nat.pos_of_ne_zero hd
  rw [mul_comm, Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct]
  let j₀ : Fin d := ⟨e % d, Nat.mod_lt e hpos⟩
  rw [Finset.sum_eq_single j₀]
  · simp only [coeffs_negacyclicMonomial, j₀, ↓reduceIte, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, mul_one, rotMatrix, Matrix.of_apply]
    split_ifs
    · exact hp _
    · simpa only [abs_neg] using hp _
  · intro j _ hj
    have hne : e % d ≠ j.val := fun h => hj (Fin.ext h.symm)
    simp [coeffs_negacyclicMonomial, hne]
  · intro hj; exact absurd (Finset.mem_univ j₀) hj

/-! ## Section 2: Galois Automorphisms on `Negacyclic R d` -/

/-- For `d ≠ 0` and odd `k : ℕ`, the Galois ring endomorphism `τ_k : Negacyclic R d →+*
Negacyclic R d` induced by `X ↦ X^k` on `R[X] / (X^d + 1)`. When `Nat.Coprime k d` (in
particular whenever `d = 2^m`), `τ_k` is a ring automorphism and an `ℓ_∞` isometry on `ℤ`. -/
@[expose] def galoisAutomorph {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0)
    (k : ℕ) (hk : Odd k) : Negacyclic R d →+* Negacyclic R d where
  toFun p := Negacyclic.ofCoeffs fun i =>
    ∑ j : Fin d, p.coeffs j * (negacyclicMonomial hd (j.val * k)).coeffs i
  map_one' := by
    have hpos : 0 < d := Nat.pos_of_ne_zero hd
    ext i
    rw [Negacyclic.coeffs_ofCoeffs, Finset.sum_eq_single ⟨0, hpos⟩]
    · simp [Negacyclic.coeffs_one]
    · intro j _ hj
      have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [Negacyclic.coeffs_one, hne]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  map_mul' p q := by
    let F : Negacyclic R d → Negacyclic R d := fun a =>
      Negacyclic.ofCoeffs fun i =>
        ∑ j : Fin d, a.coeffs j * (negacyclicMonomial hd (j.val * k)).coeffs i
    have hzero : F 0 = 0 := by
      ext i; simp [F]
    have hadd : ∀ a b : Negacyclic R d, F (a + b) = F a + F b := fun a b => by
      ext i
      simp only [F, Negacyclic.coeffs_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    have hsmul : ∀ (r : R) (a : Negacyclic R d), F (r • a) = r • F a := fun r a => by
      ext i
      simp only [F, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
    have hsum : ∀ {ι : Type} (s : Finset ι) (f : ι → Negacyclic R d),
        F (∑ i ∈ s, f i) = ∑ i ∈ s, F (f i) := by
      intro ι s f
      classical
      induction s using Finset.induction_on with
      | empty => simp [hzero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, hadd, ih, Finset.sum_insert ha]
    have hmon : ∀ e : ℕ, F (negacyclicMonomial (R := R) hd e) = negacyclicMonomial hd (e * k) := by
      intro e
      have hpos : 0 < d := Nat.pos_of_ne_zero hd
      let j₀ : Fin d := ⟨e % d, Nat.mod_lt e hpos⟩
      have he : e * k = d * (k * (e / d)) + e % d * k := by
        calc e * k = (d * (e / d) + e % d) * k := by rw [Nat.div_add_mod]
          _ = d * (k * (e / d)) + e % d * k := by ring
      have hneg : ((-1 : R) ^ (e / d)) • (1 : Negacyclic R d) =
          (-1 : Negacyclic R d) ^ (e / d) := by
        induction (e / d) with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', pow_succ', mul_smul, ih, neg_smul, one_smul, neg_one_mul]
      have hpow : (-1 : R) ^ (e / d) • negacyclicMonomial (R := R) hd (e % d * k) =
          negacyclicMonomial (R := R) hd (e * k) := by
        rw [he, negacyclicMonomial_eq_pow, negacyclicMonomial_eq_pow, pow_add,
          pow_mul (negacyclicX hd) d, negacyclicX_pow_d, pow_mul (-1 : Negacyclic R d) k,
          hk.neg_one_pow, ← hneg, smul_mul_assoc, one_mul]
      rw [← hpow]
      ext i
      simp only [F, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j₀]
      · simp [coeffs_negacyclicMonomial, j₀]
      · intro j _ hj
        have hne : e % d ≠ j.val := fun h => hj (Fin.ext h.symm)
        simp [coeffs_negacyclicMonomial, hne]
      · intro hj; exact absurd (Finset.mem_univ j₀) hj
    have hF : ∀ a : Negacyclic R d,
        F a = ∑ j : Fin d, a.coeffs j • negacyclicMonomial hd (j.val * k) := fun a => by
      conv_lhs => rw [eq_sum_coeffs_smul_negacyclicMonomial hd a]
      rw [hsum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsmul, hmon]
    change F (p * q) = F p * F q
    calc F (p * q)
        = F (∑ j : Fin d, q.coeffs j • ∑ i : Fin d,
            p.coeffs i • negacyclicMonomial hd (i.val + j.val)) := by
          congr 1
          conv_lhs =>
            rw [eq_sum_coeffs_smul_negacyclicMonomial hd p,
              eq_sum_coeffs_smul_negacyclicMonomial hd q]
          simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
            ← negacyclicMonomial_add]
      _ = ∑ j : Fin d, q.coeffs j • ∑ i : Fin d,
            p.coeffs i • (negacyclicMonomial hd (i.val * k) *
              negacyclicMonomial hd (j.val * k)) := by
          rw [hsum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hsmul, hsum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hsmul, hmon, add_mul, negacyclicMonomial_add]
      _ = F p * F q := by
          rw [hF p, hF q]
          simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  map_zero' := by
    ext i; simp
  map_add' p q := by
    ext i
    simp only [Negacyclic.coeffs_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem galoisAutomorph_apply {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0)
    (k : ℕ) (hk : Odd k) (p : Negacyclic R d) :
    galoisAutomorph hd k hk p = ∑ j : Fin d, p.coeffs j • negacyclicMonomial hd (j.val * k) := by
  ext i
  simp [galoisAutomorph]

/-- `galoisAutomorph` preserves multiplication of negacyclic polynomials. -/
theorem galoisAutomorph_mul {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0)
    (k : ℕ) (hk : Odd k) (p q : Negacyclic R d) :
    galoisAutomorph hd k hk (p * q) =
      galoisAutomorph hd k hk p * galoisAutomorph hd k hk q :=
  map_mul (galoisAutomorph hd k hk) p q

@[simp] theorem galoisAutomorph_monomial {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0)
    (k : ℕ) (hk : Odd k) (e : ℕ) :
    galoisAutomorph (R := R) hd k hk (negacyclicMonomial hd e) =
      negacyclicMonomial hd (e * k) := by
  have hpos : 0 < d := Nat.pos_of_ne_zero hd
  let j₀ : Fin d := ⟨e % d, Nat.mod_lt e hpos⟩
  rw [galoisAutomorph_apply, Finset.sum_eq_single j₀]
  · simp only [coeffs_negacyclicMonomial, j₀, ↓reduceIte]
    have he : e * k = d * (k * (e / d)) + e % d * k := by
      calc e * k = (d * (e / d) + e % d) * k := by rw [Nat.div_add_mod]
        _ = d * (k * (e / d)) + e % d * k := by ring
    have hneg : ((-1 : R) ^ (e / d)) • (1 : Negacyclic R d) =
        (-1 : Negacyclic R d) ^ (e / d) := by
      rw [← Algebra.algebraMap_eq_smul_one, map_pow, map_neg, map_one]
    rw [he, negacyclicMonomial_eq_pow, negacyclicMonomial_eq_pow, pow_add,
      pow_mul (negacyclicX hd) d, negacyclicX_pow_d, pow_mul (-1 : Negacyclic R d) k,
      hk.neg_one_pow, ← hneg, smul_mul_assoc, one_mul]
  · intro j _ hj
    have hne : e % d ≠ j.val := fun h => hj (Fin.ext h.symm)
    simp [coeffs_negacyclicMonomial, hne]
  · intro hj; exact absurd (Finset.mem_univ j₀) hj

@[simp] theorem galoisAutomorph_X {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0)
    (k : ℕ) (hk : Odd k) :
    galoisAutomorph (R := R) hd k hk (negacyclicX hd) = negacyclicX hd ^ k := by
  conv_lhs => rw [negacyclicX]
  rw [galoisAutomorph_monomial, one_mul, negacyclicMonomial_eq_pow]

theorem galoisAutomorph_smul {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0)
    (k : ℕ) (hk : Odd k) (r : R) (p : Negacyclic R d) :
    galoisAutomorph hd k hk (r • p) = r • galoisAutomorph hd k hk p := by
  simp only [galoisAutomorph_apply, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul,
    Finset.smul_sum, smul_smul]

@[simp] theorem galoisAutomorph_algebraMap {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0)
    (k : ℕ) (hk : Odd k) (r : R) :
    galoisAutomorph hd k hk (algebraMap R (Negacyclic R d) r) =
      algebraMap R (Negacyclic R d) r := by
  rw [Algebra.algebraMap_eq_smul_one, galoisAutomorph_smul, map_one]

/-- Composition of Galois automorphisms: `τ_{k₁} (τ_{k₂} p) = τ_{k₁ * k₂} p`. -/
theorem galoisAutomorph_comp {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0)
    {k₁ k₂ : ℕ} (hk₁ : Odd k₁) (hk₂ : Odd k₂) (p : Negacyclic R d) :
    galoisAutomorph hd k₁ hk₁ (galoisAutomorph hd k₂ hk₂ p) =
      galoisAutomorph hd (k₁ * k₂) (hk₁.mul hk₂) p := by
  rw [galoisAutomorph_apply hd k₂ hk₂, map_sum, galoisAutomorph_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [galoisAutomorph_smul, galoisAutomorph_monomial, mul_assoc, mul_comm k₂ k₁]

/-- `galoisAutomorph` depends on `k` only modulo `2 * d`. -/
theorem galoisAutomorph_congr {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0)
    {k₁ k₂ : ℕ} (hk₁ : Odd k₁) (hk₂ : Odd k₂) (hmod : k₁ % (2 * d) = k₂ % (2 * d))
    (p : Negacyclic R d) :
    galoisAutomorph hd k₁ hk₁ p = galoisAutomorph hd k₂ hk₂ p := by
  rw [galoisAutomorph_apply, galoisAutomorph_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [← negacyclicMonomial_mod_two_mul hd (j.val * k₁),
    ← negacyclicMonomial_mod_two_mul hd (j.val * k₂), Nat.mul_mod, Nat.mul_mod j.val k₂, hmod]

@[simp] theorem galoisAutomorph_one_eq_id {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0)
    (p : Negacyclic R d) :
    galoisAutomorph hd 1 odd_one p = p := by
  conv_rhs => rw [eq_sum_coeffs_smul_negacyclicMonomial hd p]
  simp [galoisAutomorph_apply]

/-- Coefficient ring maps commute with `galoisAutomorph`. -/
theorem mapPoly_galoisAutomorph {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (f : R →+* S) (hd : d ≠ 0) (k : ℕ) (hk : Odd k) (p : Negacyclic R d) :
    mapPoly f (galoisAutomorph hd k hk p) = galoisAutomorph hd k hk (mapPoly f p) := by
  rw [galoisAutomorph_apply, map_sum, galoisAutomorph_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mapPoly_smul, mapPoly_negacyclicMonomial, coeffs_mapPoly]

theorem castPoly_galoisAutomorph {d q : ℕ} (hd : d ≠ 0) (k : ℕ) (hk : Odd k)
    (p : Negacyclic ℤ d) :
    castPoly (q := q) (galoisAutomorph hd k hk p) =
      galoisAutomorph hd k hk (castPoly (q := q) p) :=
  mapPoly_galoisAutomorph (Int.castRingHom (ZMod q)) hd k hk p

/-- Under `Cslib.Crypto.negacyclicEquiv`, `negacyclicMonomial hd e` is `root(X^d + 1)^e`. -/
theorem negacyclicEquiv_negacyclicMonomial {R : Type*} [CommRing R] [Nontrivial R] {d : ℕ}
    (hd : d ≠ 0) (e : ℕ) :
    Cslib.Crypto.negacyclicEquiv hd (negacyclicMonomial (R := R) hd e) =
      AdjoinRoot.root ((Polynomial.X : Polynomial R) ^ d + 1) ^ e := by
  have hroot : AdjoinRoot.root ((Polynomial.X : Polynomial R) ^ d + 1) ^ d = -1 := by
    have h := AdjoinRoot.eval₂_root ((Polynomial.X : Polynomial R) ^ d + 1)
    simpa only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_one, add_eq_zero_iff_eq_neg] using h
  have hpos : 0 < d := Nat.pos_of_ne_zero hd
  rw [Cslib.Crypto.negacyclicEquiv_apply]
  let j₀ : Fin d := ⟨e % d, Nat.mod_lt e hpos⟩
  rw [Finset.sum_eq_single j₀]
  · simp only [coeffs_negacyclicMonomial, j₀, ↓reduceIte, map_pow, map_neg, map_one]
    conv_rhs => rw [← Nat.div_add_mod e d, pow_add, pow_mul, hroot]
  · intro j _ hj
    have hne : e % d ≠ j.val := fun h => hj (Fin.ext h.symm)
    simp [coeffs_negacyclicMonomial, hne]
  · intro hj; exact absurd (Finset.mem_univ j₀) hj

/-- Bridge to Mathlib's `AdjoinRoot.lift`: across `Cslib.Crypto.negacyclicEquiv`,
`galoisAutomorph hd k hk` is the canonical quotient endomorphism `X ↦ X^k`. -/
theorem negacyclicEquiv_galoisAutomorph {R : Type*} [CommRing R] [Nontrivial R] {d : ℕ}
    (hd : d ≠ 0) (k : ℕ) (hk : Odd k) (p : Negacyclic R d) :
    Cslib.Crypto.negacyclicEquiv hd (galoisAutomorph hd k hk p) =
      AdjoinRoot.lift (algebraMap R (AdjoinRoot ((Polynomial.X : Polynomial R) ^ d + 1)))
        (AdjoinRoot.root ((Polynomial.X : Polynomial R) ^ d + 1) ^ k)
        (by
          have hroot : AdjoinRoot.root ((Polynomial.X : Polynomial R) ^ d + 1) ^ d = -1 := by
            have h := AdjoinRoot.eval₂_root ((Polynomial.X : Polynomial R) ^ d + 1)
            simpa only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
              Polynomial.eval₂_one, add_eq_zero_iff_eq_neg] using h
          simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
            Polynomial.eval₂_one]
          rw [← pow_mul, mul_comm, pow_mul, hroot, hk.neg_one_pow, neg_add_cancel])
        (Cslib.Crypto.negacyclicEquiv hd p) := by
  rw [galoisAutomorph_apply, map_sum, Cslib.Crypto.negacyclicEquiv_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, negacyclicEquiv_negacyclicMonomial, Algebra.smul_def, map_mul, map_pow,
    AdjoinRoot.lift_root, ← pow_mul, mul_comm k j.val]
  congr 1
  exact (AdjoinRoot.lift_of _).symm

/-- General coefficient formula for `galoisAutomorph` as a sum over preimages mod `d`. -/
theorem coeffs_galoisAutomorph_eq_sum {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0)
    (k : ℕ) (hk : Odd k) (p : Negacyclic R d) (i : Fin d) :
    (galoisAutomorph hd k hk p).coeffs i =
      ∑ j : Fin d,
        if (j.val * k) % d = i.val then (-1 : R) ^ (j.val * k / d) * p.coeffs j else 0 := by
  rw [galoisAutomorph_apply, Negacyclic.coeffs_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Negacyclic.coeffs_smul, Pi.smul_apply, coeffs_negacyclicMonomial, smul_eq_mul]
  split_ifs <;> ring

private theorem mod_mul_injective {d k : ℕ} (hd : d ≠ 0) (hcop : Nat.Coprime k d) :
    Function.Injective (fun j : Fin d =>
      (⟨(j.val * k) % d, Nat.mod_lt _ (Nat.pos_of_ne_zero hd)⟩ : Fin d)) := by
  intro j₁ j₂ h
  have hmod : j₁.val * k ≡ j₂.val * k [MOD d] := Fin.mk.inj h
  have hj : j₁.val ≡ j₂.val [MOD d] := Nat.ModEq.cancel_right_of_coprime hcop.symm hmod
  exact Fin.ext (by rwa [Nat.ModEq, Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at hj)

/-- **Signed-permutation coefficient formula**: when `Nat.Coprime k d`, `τ_k` moves coefficient `j`
to index `(j * k) % d` with sign `(-1)^(j * k / d)`. -/
theorem coeffs_galoisAutomorph {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0)
    {k : ℕ} (hk : Odd k) (hcop : Nat.Coprime k d) (p : Negacyclic R d) (j : Fin d) :
    (galoisAutomorph hd k hk p).coeffs
        ⟨(j.val * k) % d, Nat.mod_lt _ (Nat.pos_of_ne_zero hd)⟩ =
      (-1 : R) ^ (j.val * k / d) * p.coeffs j := by
  rw [coeffs_galoisAutomorph_eq_sum, Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    have hne : (j'.val * k) % d ≠ (j.val * k) % d := fun heq =>
      hj' (mod_mul_injective hd hcop (Fin.ext heq))
    simp [hne]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Every output coefficient of `τ_k p` (for `Nat.Coprime k d`) equals a signed input coefficient
`(-1)^(j * k / d) * p.coeffs j` for a unique `j : Fin d`. -/
theorem exists_coeffs_galoisAutomorph {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0)
    {k : ℕ} (hk : Odd k) (hcop : Nat.Coprime k d) (p : Negacyclic R d) (i : Fin d) :
    ∃ j : Fin d, (j.val * k) % d = i.val ∧
      (galoisAutomorph hd k hk p).coeffs i = (-1 : R) ^ (j.val * k / d) * p.coeffs j := by
  have hbij := (Finite.injective_iff_bijective.mp (mod_mul_injective hd hcop)).2
  obtain ⟨j, hj⟩ := hbij i
  refine ⟨j, congrArg Fin.val hj, ?_⟩
  rw [← hj]
  exact coeffs_galoisAutomorph hd hk hcop p j

/-- `galoisAutomorph` fixes the constant coefficient whenever `Nat.Coprime k d`. -/
theorem coeffs_zero_galoisAutomorph {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0)
    {k : ℕ} (hk : Odd k) (hcop : Nat.Coprime k d) (p : Negacyclic R d) :
    (galoisAutomorph hd k hk p).coeffs ⟨0, Nat.pos_of_ne_zero hd⟩ =
      p.coeffs ⟨0, Nat.pos_of_ne_zero hd⟩ := by
  have h := coeffs_galoisAutomorph hd hk hcop p ⟨0, Nat.pos_of_ne_zero hd⟩
  simpa using h

/-- **`ℓ_∞` isometry of Galois automorphisms**: over `ℤ`, when `Nat.Coprime k d`, every
coefficient of `τ_k p` has absolute value bounded by the `ℓ_∞` bound of `p`. -/
theorem abs_galoisAutomorph_le {d : ℕ} (hd : d ≠ 0) {k : ℕ} (hk : Odd k)
    (hcop : Nat.Coprime k d) {p : Negacyclic ℤ d} {B : ℤ}
    (hp : ∀ j, |p.coeffs j| ≤ B) (i : Fin d) :
    |(galoisAutomorph hd k hk p).coeffs i| ≤ B := by
  obtain ⟨j, _, hj⟩ := exists_coeffs_galoisAutomorph hd hk hcop p i
  rw [hj, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact hp j

/-- Every odd natural number is coprime to `2 ^ m`. -/
theorem odd_coprime_two_pow {m k : ℕ} (hk : Odd k) : Nat.Coprime k (2 ^ m) :=
  (Nat.coprime_two_right.mpr hk).pow_right m

/-- `2 ^ m ≠ 0`. -/
theorem two_pow_ne_zero (m : ℕ) : (2 : ℕ) ^ m ≠ 0 :=
  pow_ne_zero m (by decide)

/-! ## Section 3: `(ZMod (2 * 2^m))ˣ` Decomposition, Half-Trace, and Full Trace -/

private lemma two_mul_two_pow_eq (m : ℕ) : 2 * 2 ^ m = 2 ^ (m + 1) := by
  rw [pow_succ']

private lemma two_pow_div_two_eq {m : ℕ} (hm : 2 ≤ m) : 2 ^ m / 2 = 2 ^ (m - 1) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [pow_succ', Nat.mul_div_right _ (by decide), Nat.add_sub_cancel]

private theorem unitFive_pow_mul_neg_one_inj {m : ℕ} (hm : 2 ≤ m) :
    Function.Injective (fun p : Fin (2 ^ m / 2) × Fin 2 =>
      (ZMod.unitFive (n := m + 1)) ^ p.1.val * (-1 : (ZMod (2 ^ (m + 1)))ˣ) ^ p.2.val) := by
  intro ⟨e₁, s₁⟩ ⟨e₂, s₂⟩ h
  dsimp only at h
  have hord5 : orderOf (ZMod.unitFive (n := m + 1)) = 2 ^ m / 2 := by
    rw [ZMod.orderOf_unitFive, two_pow_div_two_eq hm, show m + 1 - 2 = m - 1 by omega]
  have hne : (-1 : (ZMod (2 ^ (m + 1)))ˣ) ≠ 1 := by
    intro h1
    have hval := congrArg Units.val h1
    simp only [Units.val_neg, Units.val_one] at hval
    have htwo : (2 : ZMod (2 ^ (m + 1))) = 0 := by
      calc (2 : ZMod (2 ^ (m + 1))) = 1 + 1 := by norm_num
        _ = 1 + (-1) := congrArg (1 + ·) hval.symm
        _ = 0 := add_neg_cancel 1
    have hdvd : 2 ^ (m + 1) ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (2 ^ (m + 1))).mp htwo
    have hle : 2 ^ (m + 1) ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hge : 8 ≤ 2 ^ (m + 1) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hordNeg : orderOf (-1 : (ZMod (2 ^ (m + 1)))ˣ) = 2 := by
    refine orderOf_eq_prime (by simp) hne
  have heq : (ZMod.unitFive (n := m + 1)) ^ ((e₁.val : ℤ) - (e₂.val : ℤ)) =
      (-1 : (ZMod (2 ^ (m + 1)))ˣ) ^ ((s₂.val : ℤ) - (s₁.val : ℤ)) := by
    rw [zpow_sub, zpow_sub, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast]
    calc
      ZMod.unitFive ^ e₁.val * (ZMod.unitFive ^ e₂.val)⁻¹
          = (ZMod.unitFive ^ e₁.val * (-1) ^ s₁.val) *
              ((-1) ^ s₁.val)⁻¹ * (ZMod.unitFive ^ e₂.val)⁻¹ := by
              rw [mul_inv_cancel_right]
      _ = (ZMod.unitFive ^ e₂.val * (-1) ^ s₂.val) *
              ((-1) ^ s₁.val)⁻¹ * (ZMod.unitFive ^ e₂.val)⁻¹ := by rw [h]
      _ = (-1) ^ s₂.val * ((-1) ^ s₁.val)⁻¹ := by
          rw [mul_right_comm (ZMod.unitFive ^ e₂.val * (-1) ^ s₂.val),
            mul_comm (ZMod.unitFive ^ e₂.val), mul_inv_cancel_right]
  have hmem5 : ZMod.unitFive ^ ((e₁.val : ℤ) - (e₂.val : ℤ)) ∈
      Subgroup.zpowers (ZMod.unitFive (n := m + 1)) := ⟨(e₁.val : ℤ) - (e₂.val : ℤ), rfl⟩
  have hmemNeg : ZMod.unitFive ^ ((e₁.val : ℤ) - (e₂.val : ℤ)) ∈
      Subgroup.zpowers (-1 : (ZMod (2 ^ (m + 1)))ˣ) := ⟨(s₂.val : ℤ) - (s₁.val : ℤ), heq.symm⟩
  have hone5 : ZMod.unitFive ^ ((e₁.val : ℤ) - (e₂.val : ℤ)) = 1 :=
    Subgroup.disjoint_def.mp (ZMod.disjoint_zpowers_unitFive_neg_one (m + 1)) hmem5 hmemNeg
  have honeNeg : (-1 : (ZMod (2 ^ (m + 1)))ˣ) ^ ((s₂.val : ℤ) - (s₁.val : ℤ)) = 1 :=
    heq.symm.trans hone5
  have hdvd5 : ((2 ^ m / 2 : ℕ) : ℤ) ∣ (e₁.val : ℤ) - (e₂.val : ℤ) := by
    have h := orderOf_dvd_iff_zpow_eq_one.mpr hone5
    rwa [hord5] at h
  have hdvdNeg : (2 : ℤ) ∣ (s₂.val : ℤ) - (s₁.val : ℤ) := by
    have h := orderOf_dvd_iff_zpow_eq_one.mpr honeNeg
    rwa [hordNeg] at h
  have he : e₁ = e₂ := by
    obtain ⟨c, hc⟩ := hdvd5
    have hlt1 : (e₁.val : ℤ) < (2 ^ m / 2 : ℕ) := Int.ofNat_lt.mpr e₁.isLt
    have hlt2 : (e₂.val : ℤ) < (2 ^ m / 2 : ℕ) := Int.ofNat_lt.mpr e₂.isLt
    have hzero : c = 0 := by nlinarith
    rw [hzero, mul_zero] at hc
    exact Fin.ext (by omega)
  have hs : s₁ = s₂ := by
    obtain ⟨c, hc⟩ := hdvdNeg
    have hlt1 : (s₁.val : ℤ) < 2 := Int.ofNat_lt.mpr s₁.isLt
    have hlt2 : (s₂.val : ℤ) < 2 := Int.ofNat_lt.mpr s₂.isLt
    have hzero : c = 0 := by omega
    rw [hzero, mul_zero] at hc
    exact Fin.ext (by omega)
  exact Prod.ext he hs

private theorem unitFive_pow_mul_neg_one_bij {m : ℕ} (hm : 2 ≤ m) :
    Function.Bijective (fun p : Fin (2 ^ m / 2) × Fin 2 =>
      (ZMod.unitFive (n := m + 1)) ^ p.1.val * (-1 : (ZMod (2 ^ (m + 1)))ˣ) ^ p.2.val) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨unitFive_pow_mul_neg_one_inj hm, ?_⟩
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow_succ Nat.prime_two, two_pow_div_two_eq hm]
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp [pow_succ]

/-- Explicit bijection `Fin (2^m / 2) × Fin 2 ≃ (ZMod (2 * 2^m))ˣ` sending `(e, s)` to
`5^e * (-1)^s` for `m ≥ 2`. -/
noncomputable def zmodTwoMulPowUnitsEquiv {m : ℕ} (hm : 2 ≤ m) :
    Fin (2 ^ m / 2) × Fin 2 ≃ (ZMod (2 * 2 ^ m))ˣ :=
  (Equiv.ofBijective _ (unitFive_pow_mul_neg_one_bij hm)).trans
    (Units.mapEquiv (ZMod.ringEquivCongr (two_mul_two_pow_eq m).symm).toMulEquiv).toEquiv

theorem coe_zmodTwoMulPowUnitsEquiv {m : ℕ} (hm : 2 ≤ m)
    (p : Fin (2 ^ m / 2) × Fin 2) :
    ((zmodTwoMulPowUnitsEquiv hm p : (ZMod (2 * 2 ^ m))ˣ) : ZMod (2 * 2 ^ m)) =
      (5 : ZMod (2 * 2 ^ m)) ^ p.1.val * (-1 : ZMod (2 * 2 ^ m)) ^ p.2.val := by
  simp [zmodTwoMulPowUnitsEquiv, map_ofNat]

/-- **Generators of `(ZMod (2 * d))ˣ` for `d = 2^m` (`m ≥ 2`)**: every odd `k` decomposes uniquely
modulo `2 * d` as `5^e * (-1)^s` with `e : Fin (d / 2)` and `s : Fin 2`. -/
theorem zmod_twoMulPow_units_gen {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : Odd k) :
    ∃! p : Fin (2 ^ m / 2) × Fin 2,
      (k : ZMod (2 * 2 ^ m)) =
        (5 : ZMod (2 * 2 ^ m)) ^ p.1.val * (-1 : ZMod (2 * 2 ^ m)) ^ p.2.val := by
  have hcop : Nat.Coprime k (2 * 2 ^ m) := by
    rw [two_mul_two_pow_eq]; exact odd_coprime_two_pow hk
  let u : (ZMod (2 * 2 ^ m))ˣ := ZMod.unitOfCoprime k hcop
  refine ⟨(zmodTwoMulPowUnitsEquiv hm).symm u, ?_, ?_⟩
  · have h := coe_zmodTwoMulPowUnitsEquiv hm ((zmodTwoMulPowUnitsEquiv hm).symm u)
    rw [Equiv.apply_symm_apply] at h
    simpa only [u, ZMod.coe_unitOfCoprime] using h
  · intro p hp
    have hu : zmodTwoMulPowUnitsEquiv hm p = u := by
      apply Units.ext
      rw [coe_zmodTwoMulPowUnitsEquiv]
      simpa only [u, ZMod.coe_unitOfCoprime] using hp.symm
    exact (zmodTwoMulPowUnitsEquiv hm).eq_symm_apply.mpr hu

/-- `2^m / 2^r + 1` is odd whenever `r < m`. -/
theorem odd_two_pow_div_add_one {m r : ℕ} (hr : r < m) : Odd (2 ^ m / 2 ^ r + 1) := by
  have hdiv : 2 ^ m / 2 ^ r = 2 ^ (m - r) := Nat.pow_div hr.le (by decide)
  rw [hdiv]
  obtain ⟨t, ht⟩ : ∃ t, m - r = t + 1 := ⟨m - r - 1, by omega⟩
  rw [ht, pow_succ']
  exact ⟨2 ^ t, rfl⟩

/-- **Half-trace cancellation**: for `d = 2^m` and `r < m`, adding `τ_{d / 2^r + 1}(p)` to `p`
doubles every coefficient at index `i` with `2^(r+1) ∣ i` and annihilates every coefficient with
`2^r ∣ i` and `2^(r+1) ∤ i`. -/
theorem halfTrace_cancel {R : Type*} [CommRing R] {m r : ℕ} (hr : r < m)
    (p : Negacyclic R (2 ^ m)) (i : Fin (2 ^ m)) (hi : 2 ^ r ∣ i.val) :
    (p + galoisAutomorph (two_pow_ne_zero m) (2 ^ m / 2 ^ r + 1)
        (odd_two_pow_div_add_one hr) p).coeffs i =
      if 2 ^ (r + 1) ∣ i.val then 2 * p.coeffs i else 0 := by
  obtain ⟨t, ht⟩ := hi
  have hdvd : 2 ^ r ∣ 2 ^ m := Nat.pow_dvd_pow 2 hr.le
  have hprod : i.val * (2 ^ m / 2 ^ r + 1) = t * 2 ^ m + i.val := by
    calc i.val * (2 ^ m / 2 ^ r + 1)
        = (2 ^ r * t) * (2 ^ m / 2 ^ r) + i.val := by rw [mul_add, mul_one, ht]
      _ = t * (2 ^ r * (2 ^ m / 2 ^ r)) + i.val := by ring
      _ = t * 2 ^ m + i.val := by rw [Nat.mul_div_cancel' hdvd]
  have hmod : (i.val * (2 ^ m / 2 ^ r + 1)) % 2 ^ m = i.val := by
    rw [hprod, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  have hdiv : (i.val * (2 ^ m / 2 ^ r + 1)) / 2 ^ m = t := by
    have hpos : 0 < 2 ^ m := Nat.pos_of_ne_zero (two_pow_ne_zero m)
    rw [hprod, mul_comm t (2 ^ m), Nat.mul_add_div hpos, Nat.div_eq_of_lt i.isLt, add_zero]
  have htau := coeffs_galoisAutomorph (two_pow_ne_zero m) (odd_two_pow_div_add_one hr)
    (odd_coprime_two_pow (odd_two_pow_div_add_one hr)) p i
  have hidx : (⟨(i.val * (2 ^ m / 2 ^ r + 1)) % 2 ^ m,
      Nat.mod_lt _ (Nat.pos_of_ne_zero (two_pow_ne_zero m))⟩ : Fin (2 ^ m)) = i :=
    Fin.ext hmod
  rw [hidx, hdiv] at htau
  rw [Negacyclic.coeffs_add, Pi.add_apply, htau]
  have heven_iff : 2 ^ (r + 1) ∣ i.val ↔ Even t := by
    rw [ht, pow_succ, mul_dvd_mul_iff_left (two_pow_ne_zero r), even_iff_two_dvd]
  split_ifs with h2
  · rw [(heven_iff.mp h2).neg_one_pow, one_mul, two_mul]
  · have hodd : Odd t := Nat.not_even_iff_odd.mp (fun hev => h2 (heven_iff.mpr hev))
    rw [hodd.neg_one_pow]
    ring

/-- If all coefficients of `p` at indices not divisible by `2^r` already vanish, then
`p + τ_{2^m / 2^r + 1}(p)` doubles indices divisible by `2^(r+1)` and zeroes all others. -/
theorem halfTrace_cancel_of_support {R : Type*} [CommRing R] {m r : ℕ} (hr : r < m)
    (p : Negacyclic R (2 ^ m))
    (hsupp : ∀ j : Fin (2 ^ m), ¬ 2 ^ r ∣ j.val → p.coeffs j = 0)
    (i : Fin (2 ^ m)) :
    (p + galoisAutomorph (two_pow_ne_zero m) (2 ^ m / 2 ^ r + 1)
        (odd_two_pow_div_add_one hr) p).coeffs i =
      if 2 ^ (r + 1) ∣ i.val then 2 * p.coeffs i else 0 := by
  by_cases hi : 2 ^ r ∣ i.val
  · exact halfTrace_cancel hr p i hi
  · have hnot : ¬ 2 ^ (r + 1) ∣ i.val := fun h =>
      hi (dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ r)) h)
    rw [ite_eq_right hnot, Negacyclic.coeffs_add, Pi.add_apply, hsupp i hi, zero_add]
    obtain ⟨j, hjmod, hjcoeff⟩ := exists_coeffs_galoisAutomorph (two_pow_ne_zero m)
      (odd_two_pow_div_add_one hr) (odd_coprime_two_pow (odd_two_pow_div_add_one hr)) p i
    have hjnot : ¬ 2 ^ r ∣ j.val := by
      intro hjdvd
      apply hi
      have hdvd_m : 2 ^ r ∣ 2 ^ m := Nat.pow_dvd_pow 2 hr.le
      have h1 : 2 ^ r ∣ j.val * (2 ^ m / 2 ^ r + 1) := dvd_mul_of_dvd_left hjdvd _
      have h2 := (Nat.dvd_mod_iff hdvd_m).mpr h1
      rwa [hjmod] at h2
    rw [hjcoeff, hsupp j hjnot, mul_zero]

private lemma exists_two_pow_dvd_not_succ {m n : ℕ} (hn0 : n ≠ 0) (hnm : n < 2 ^ m) :
    ∃ r < m, 2 ^ r ∣ n ∧ ¬ 2 ^ (r + 1) ∣ n := by
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
    by_cases h2 : 2 ∣ n
    · obtain ⟨k, rfl⟩ := h2
      have hk0 : k ≠ 0 := by omega
      have hkm : k < 2 ^ m := by rw [pow_succ'] at hnm; omega
      obtain ⟨r, hrm, hdvd, hndvd⟩ := ih hk0 hkm
      refine ⟨r + 1, by omega, ?_, ?_⟩
      · rw [pow_succ']; exact mul_dvd_mul_left 2 hdvd
      · intro h
        rw [pow_succ'] at h
        exact hndvd ((mul_dvd_mul_iff_left (by decide : (2 : ℕ) ≠ 0)).mp h)
    · refine ⟨0, Nat.succ_pos m, by simp, by simpa using h2⟩

private lemma sum_negacyclicMonomial_odd_int {m : ℕ} {i : Fin (2 ^ m)} (hi : i.val ≠ 0) :
    (∑ j : Fin (2 ^ m),
      negacyclicMonomial (R := ℤ) (two_pow_ne_zero m) (i.val * (2 * j.val + 1))) = 0 := by
  obtain ⟨r, hrm, hdvd, hndvd⟩ := exists_two_pow_dvd_not_succ hi i.isLt
  obtain ⟨t, ht⟩ := hdvd
  have htodd : Odd t := by
    refine Nat.not_even_iff_odd.mp fun hev => hndvd ?_
    obtain ⟨u, rfl⟩ := even_iff_two_dvd.mp hev
    rw [ht, pow_succ]
    exact ⟨u, by ring⟩
  let d := 2 ^ m
  have hpos : 0 < d := Nat.pos_of_ne_zero (two_pow_ne_zero m)
  have hδlt : 2 ^ (m - r - 1) < d := Nat.pow_lt_pow_right (by decide) (by omega)
  let δ : Fin d := ⟨2 ^ (m - r - 1), hδlt⟩
  let : NeZero d := ⟨two_pow_ne_zero m⟩
  let S : Negacyclic ℤ d :=
    ∑ j : Fin d, negacyclicMonomial (two_pow_ne_zero m) (i.val * (2 * j.val + 1))
  have hS : S = -S := by
    calc S = ∑ j : Fin d,
            negacyclicMonomial (two_pow_ne_zero m) (i.val * (2 * (j + δ).val + 1)) :=
          (Equiv.sum_comp (Equiv.addRight δ) _).symm
      _ = ∑ j : Fin d,
            -negacyclicMonomial (two_pow_ne_zero m) (i.val * (2 * j.val + 1)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← negacyclicMonomial_add_d, ← negacyclicMonomial_mod_two_mul,
            ← negacyclicMonomial_mod_two_mul (two_pow_ne_zero m) (i.val * (2 * j.val + 1) + d)]
          congr 1
          have h2δ : 2 * δ.val = 2 ^ (m - r) := by
            change 2 * 2 ^ (m - r - 1) = 2 ^ (m - r)
            rw [← pow_succ', show m - r - 1 + 1 = m - r by omega]
          have hid : i.val * (2 * δ.val) = t * d := by
            rw [ht, h2δ, mul_assoc, mul_comm t, ← mul_assoc, ← pow_add,
              show r + (m - r) = m by omega, mul_comm]
          obtain ⟨u, hu⟩ := htodd
          have hmod_t : (t * d) % (2 * d) = d := by
            rw [hu, add_mul, one_mul, mul_assoc, mul_comm u d, ← mul_assoc,
              Nat.mul_add_mod]
            exact Nat.mod_eq_of_lt (by omega)
          have hval : 2 * (j + δ).val + 1 ≡ 2 * j.val + 1 + 2 * δ.val [MOD 2 * d] := by
            by_cases hlt : j.val + δ.val < d
            · have hv : (j + δ).val = j.val + δ.val := by
                simp only [Fin.val_add_eq_ite, ite_eq_right (not_le.mpr hlt)]
              rw [hv, show 2 * (j.val + δ.val) + 1 = 2 * j.val + 1 + 2 * δ.val by ring]
            · have hge : d ≤ j.val + δ.val := not_lt.mp hlt
              have hv : (j + δ).val = j.val + δ.val - d := by
                simp only [Fin.val_add_eq_ite, ite_eq_left hge]
              rw [hv]
              have hsub : 2 * (j.val + δ.val - d) + 1 + 2 * d =
                  2 * j.val + 1 + 2 * δ.val := by omega
              change (2 * (j.val + δ.val - d) + 1) % (2 * d) = _
              rw [← hsub, Nat.add_mod_right]
          have hmul : i.val * (2 * (j + δ).val + 1) ≡
              i.val * (2 * j.val + 1) + t * d [MOD 2 * d] := by
            simpa only [mul_add, hid] using hval.mul_left i.val
          change (i.val * (2 * (j + δ).val + 1)) % (2 * d) =
            (i.val * (2 * j.val + 1) + d) % (2 * d)
          rw [hmul, Nat.add_mod, hmod_t, Nat.add_mod (i.val * (2 * j.val + 1)) d,
            Nat.mod_eq_of_lt (show d < 2 * d by omega)]
      _ = -S := by rw [Finset.sum_neg_distrib]
  ext k
  have hk := congrArg (fun p : Negacyclic ℤ d => p.coeffs k) hS
  simp only [Negacyclic.coeffs_neg, Pi.neg_apply] at hk
  change S.coeffs k = 0
  omega

/-- Every number `2 * n + 1` is odd. -/
theorem odd_two_mul_add_one (n : ℕ) : Odd (2 * n + 1) := ⟨n, rfl⟩

/-- **Full Galois trace identity**: for `d = 2^m` over any commutative ring `R`, summing `τ_k(p)`
over all odd `k < 2 * d` annihilates all non-constant terms and scales the constant coefficient by
`d`. -/
theorem sum_galoisAutomorph_eq_const {R : Type*} [CommRing R] (m : ℕ)
    (p : Negacyclic R (2 ^ m)) :
    (∑ j : Fin (2 ^ m),
        galoisAutomorph (two_pow_ne_zero m) (2 * j.val + 1) (odd_two_mul_add_one j.val) p) =
      (2 ^ m : R) •
        algebraMap R (Negacyclic R (2 ^ m))
          (p.coeffs ⟨0, Nat.pos_of_ne_zero (two_pow_ne_zero m)⟩) := by
  have hd := two_pow_ne_zero m
  have hpos : 0 < 2 ^ m := Nat.pos_of_ne_zero hd
  have hmon : ∀ i : Fin (2 ^ m), i.val ≠ 0 →
      (∑ j : Fin (2 ^ m), negacyclicMonomial (R := R) hd (i.val * (2 * j.val + 1))) = 0 := by
    intro i hi
    have hint := congrArg (mapPoly (Int.castRingHom R)) (sum_negacyclicMonomial_odd_int hi)
    simpa only [map_sum, map_zero, mapPoly_negacyclicMonomial] using hint
  calc
    (∑ j : Fin (2 ^ m),
        galoisAutomorph hd (2 * j.val + 1) (odd_two_mul_add_one j.val) p)
        = ∑ j : Fin (2 ^ m), ∑ i : Fin (2 ^ m),
            p.coeffs i • negacyclicMonomial hd (i.val * (2 * j.val + 1)) := by
          refine Finset.sum_congr rfl fun j _ => galoisAutomorph_apply hd _ _ p
    _ = ∑ i : Fin (2 ^ m), ∑ j : Fin (2 ^ m),
            p.coeffs i • negacyclicMonomial hd (i.val * (2 * j.val + 1)) := Finset.sum_comm
    _ = ∑ i : Fin (2 ^ m),
            p.coeffs i • ∑ j : Fin (2 ^ m), negacyclicMonomial hd (i.val * (2 * j.val + 1)) := by
          simp only [Finset.smul_sum]
    _ = p.coeffs ⟨0, hpos⟩ •
          ∑ j : Fin (2 ^ m), negacyclicMonomial hd (0 * (2 * j.val + 1)) := by
          rw [Finset.sum_eq_single ⟨0, hpos⟩]
          · intro i _ hi
            rw [hmon i (fun h => hi (Fin.ext h)), smul_zero]
          · intro h0; exact absurd (Finset.mem_univ _) h0
    _ = (2 ^ m : R) • algebraMap R (Negacyclic R (2 ^ m)) (p.coeffs ⟨0, hpos⟩) := by
          simp only [zero_mul, negacyclicMonomial_zero, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, Algebra.algebraMap_eq_smul_one]
          rw [← Nat.cast_smul_eq_nsmul R, smul_comm, Nat.cast_pow, Nat.cast_ofNat]

/-- Every product `5^e * (2 * 2^m - 1)^s` is odd. -/
theorem odd_five_pow_mul_neg_pow (m e s : ℕ) : Odd (5 ^ e * (2 * 2 ^ m - 1) ^ s) := by
  have h5 : Odd (5 ^ e) := Odd.pow ⟨2, rfl⟩
  have hneg : Odd (2 * 2 ^ m - 1) := by
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    exact ⟨2 ^ m - 1, by omega⟩
  exact h5.mul (Odd.pow hneg)

/-- Factored InspiRING trace identity for `d = 2^m` (`m ≥ 2`): summing `τ_{5^e * (2d - 1)^s}` over
`(e, s) ∈ Fin (d / 2) × Fin 2` equals the full Galois trace `(d : R) • p_0`. -/
theorem sum_galoisAutomorph_five_neg_eq_const {R : Type*} [CommRing R] {m : ℕ} (hm : 2 ≤ m)
    (p : Negacyclic R (2 ^ m)) :
    (∑ s : Fin 2, ∑ e : Fin (2 ^ m / 2),
        galoisAutomorph (two_pow_ne_zero m) (5 ^ e.val * (2 * 2 ^ m - 1) ^ s.val)
          (odd_five_pow_mul_neg_pow m e.val s.val) p) =
      (2 ^ m : R) •
        algebraMap R (Negacyclic R (2 ^ m))
          (p.coeffs ⟨0, Nat.pos_of_ne_zero (two_pow_ne_zero m)⟩) := by
  have hd := two_pow_ne_zero m
  have h2d : 0 < 2 * 2 ^ m := by positivity
  let : NeZero (2 * 2 ^ m) := ⟨by omega⟩
  let toUnit : Fin (2 ^ m) → (ZMod (2 * 2 ^ m))ˣ := fun j =>
    ZMod.unitOfCoprime (2 * j.val + 1) (by
      rw [two_mul_two_pow_eq]; exact odd_coprime_two_pow ⟨j.val, rfl⟩)
  have htoUnit_bij : Function.Bijective toUnit := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · intro j₁ j₂ h
      have hval := congrArg (fun u : (ZMod (2 * 2 ^ m))ˣ => (u : ZMod (2 * 2 ^ m)).val) h
      simp only [toUnit, ZMod.coe_unitOfCoprime, ZMod.val_natCast,
        Nat.mod_eq_of_lt (show 2 * j₁.val + 1 < 2 * 2 ^ m by omega),
        Nat.mod_eq_of_lt (show 2 * j₂.val + 1 < 2 * 2 ^ m by omega)] at hval
      exact Fin.ext (by omega)
    · rw [Fintype.card_fin, ZMod.card_units_eq_totient, two_mul_two_pow_eq,
        Nat.totient_prime_pow_succ Nat.prime_two]
      simp
  let eOdd : Fin (2 ^ m / 2) × Fin 2 ≃ Fin (2 ^ m) :=
    (zmodTwoMulPowUnitsEquiv hm).trans (Equiv.ofBijective toUnit htoUnit_bij).symm
  rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← sum_galoisAutomorph_eq_const m p,
    ← eOdd.sum_comp]
  refine Finset.sum_congr rfl fun ⟨e, s⟩ _ => ?_
  apply galoisAutomorph_congr hd
  have hunit : toUnit (eOdd (e, s)) = zmodTwoMulPowUnitsEquiv hm (e, s) :=
    Equiv.apply_symm_apply (Equiv.ofBijective toUnit htoUnit_bij) _
  have hcoe := congrArg (fun u : (ZMod (2 * 2 ^ m))ˣ => (u : ZMod (2 * 2 ^ m))) hunit
  rw [coe_zmodTwoMulPowUnitsEquiv] at hcoe
  have hneg : ((2 * 2 ^ m - 1 : ℕ) : ZMod (2 * 2 ^ m)) = -1 := by
    have h1 : (2 * 2 ^ m - 1 : ℕ) + 1 = 2 * 2 ^ m := by omega
    have hcast : (((2 * 2 ^ m - 1 : ℕ) : ZMod (2 * 2 ^ m)) + 1) = 0 := by
      exact_mod_cast (by rw [h1]; exact ZMod.natCast_self (2 * 2 ^ m))
    exact eq_neg_of_add_eq_zero_left hcast
  have hmod_eq : ((5 ^ e.val * (2 * 2 ^ m - 1) ^ s.val : ℕ) : ZMod (2 * 2 ^ m)) =
      ((2 * (eOdd (e, s)).val + 1 : ℕ) : ZMod (2 * 2 ^ m)) := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hneg]
    simpa only [toUnit, ZMod.coe_unitOfCoprime] using hcoe.symm
  have hval := congrArg ZMod.val hmod_eq
  simpa only [ZMod.val_natCast] using hval

/-! ## Section 4: Base-`2^b` Polynomial Gadget Decomposition -/

/-- Least-significant-first base-`2^b` digit decomposition of `a : Negacyclic (ZMod q) d` into `ℓ`
integer negacyclic polynomials. Recomposition is exact whenever `q ≤ 2 ^ (ℓ * b)`. -/
@[expose] def polyDecomp {d q : ℕ} (b ℓ : ℕ) (a : Negacyclic (ZMod q) d) :
    Fin ℓ → Negacyclic ℤ d :=
  fun j => Negacyclic.ofCoeffs fun i => ↑(((a.coeffs i).val / 2 ^ (j.val * b)) % 2 ^ b)

@[simp] theorem coeffs_polyDecomp {d q : ℕ} (b ℓ : ℕ) (a : Negacyclic (ZMod q) d)
    (j : Fin ℓ) (i : Fin d) :
    (polyDecomp b ℓ a j).coeffs i = ↑(((a.coeffs i).val / 2 ^ (j.val * b)) % 2 ^ b) := rfl

theorem polyDecomp_nonneg {d q : ℕ} (b ℓ : ℕ) (a : Negacyclic (ZMod q) d)
    (j : Fin ℓ) (i : Fin d) :
    0 ≤ (polyDecomp b ℓ a j).coeffs i :=
  Int.natCast_nonneg _

theorem abs_polyDecomp_lt {d q : ℕ} (b ℓ : ℕ) (a : Negacyclic (ZMod q) d)
    (j : Fin ℓ) (i : Fin d) :
    |(polyDecomp b ℓ a j).coeffs i| < (2 ^ b : ℕ) := by
  rw [coeffs_polyDecomp, abs_of_nonneg (Int.natCast_nonneg _)]
  exact Int.ofNat_lt.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero (two_pow_ne_zero b)))

/-- Every coefficient of every base-`2^b` digit polynomial has absolute value at most `2 ^ b`. -/
theorem abs_polyDecomp_le {d q : ℕ} (b ℓ : ℕ) (a : Negacyclic (ZMod q) d)
    (j : Fin ℓ) (i : Fin d) :
    |(polyDecomp b ℓ a j).coeffs i| ≤ (2 ^ b : ℕ) :=
  (abs_polyDecomp_lt b ℓ a j i).le

private lemma sum_base_digits (B ℓ n : ℕ) (hn : n < B ^ ℓ) :
    (∑ j : Fin ℓ, ((n / B ^ j.val) % B) * B ^ j.val) = n := by
  induction ℓ generalizing n with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hn
    subst hn
    simp
  | succ ℓ ih =>
    have hdiv : n / B < B ^ ℓ := Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hn)
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ, pow_succ',
      ← Nat.div_div_eq_div_mul]
    have hmul : (∑ x : Fin ℓ, ((n / B / B ^ x.val) % B) * (B * B ^ x.val)) =
        B * ∑ x : Fin ℓ, ((n / B / B ^ x.val) % B) * B ^ x.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hmul, ih (n / B) hdiv, Nat.mod_add_div]

/-- **Exact base-`2^b` recomposition**: for arbitrary `[NeZero q]` with `q ≤ 2 ^ (ℓ * b)`,
weighting `polyDecomp b ℓ a` by powers `2 ^ (j * b)` recovers `a`. -/
theorem polyDecomp_recompose {d q : ℕ} [NeZero q] (b ℓ : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (a : Negacyclic (ZMod q) d) :
    (∑ j : Fin ℓ, (2 ^ (j.val * b) : ZMod q) • castPoly (polyDecomp b ℓ a j)) = a := by
  ext i
  simp only [Negacyclic.coeffs_sum, Finset.sum_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
    coeffs_castPoly, coeffs_polyDecomp, smul_eq_mul, Int.cast_natCast]
  have hlt : (a.coeffs i).val < (2 ^ b) ^ ℓ := by
    rw [← pow_mul, mul_comm b ℓ]
    exact lt_of_lt_of_le (ZMod.val_lt (a.coeffs i)) hq
  have hnat := sum_base_digits (2 ^ b) ℓ (a.coeffs i).val hlt
  have hcast := congrArg (fun n : ℕ => (n : ZMod q)) hnat
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    ZMod.natCast_zmod_val, ← pow_mul] at hcast
  conv_rhs => rw [← hcast]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm b j.val, mul_comm]

/-! ## Section 5: RLWE Ciphertexts, Phase, Key-Switching, and Automorphism Key-Switching -/

/-- An RLWE ciphertext `(a, b)` over `Negacyclic (ZMod q) d` encrypting `m` under secret `s` when
`b - a * s = m + e`. -/
abbrev RLWECt (d q : ℕ) : Type :=
  Negacyclic (ZMod q) d × Negacyclic (ZMod q) d

/-- The decryption phase `b - a * s` of an RLWE ciphertext `ct = (a, b)` under secret `s`. -/
@[expose] def rlwePhase {d q : ℕ} (s : Negacyclic (ZMod q) d) (ct : RLWECt d q) :
    Negacyclic (ZMod q) d :=
  ct.2 - ct.1 * s

@[simp] theorem rlwePhase_zero {d q : ℕ} (s : Negacyclic (ZMod q) d) :
    rlwePhase s (0 : RLWECt d q) = 0 := by
  simp [rlwePhase]

theorem rlwePhase_add {d q : ℕ} (s : Negacyclic (ZMod q) d) (ct₁ ct₂ : RLWECt d q) :
    rlwePhase s (ct₁ + ct₂) = rlwePhase s ct₁ + rlwePhase s ct₂ := by
  simp only [rlwePhase, Prod.fst_add, Prod.snd_add]
  ring

theorem rlwePhase_sub {d q : ℕ} (s : Negacyclic (ZMod q) d) (ct₁ ct₂ : RLWECt d q) :
    rlwePhase s (ct₁ - ct₂) = rlwePhase s ct₁ - rlwePhase s ct₂ := by
  simp only [rlwePhase, Prod.fst_sub, Prod.snd_sub]
  ring

theorem rlwePhase_neg {d q : ℕ} (s : Negacyclic (ZMod q) d) (ct : RLWECt d q) :
    rlwePhase s (-ct) = -rlwePhase s ct := by
  simp only [rlwePhase, Prod.fst_neg, Prod.snd_neg]
  ring

theorem rlwePhase_smul {d q : ℕ} (s : Negacyclic (ZMod q) d) (c : ZMod q) (ct : RLWECt d q) :
    rlwePhase s (c • ct) = c • rlwePhase s ct := by
  simp only [rlwePhase, Prod.smul_fst, Prod.smul_snd, smul_sub, smul_mul_assoc]

theorem rlwePhase_mul_const {d q : ℕ} (s c : Negacyclic (ZMod q) d) (ct : RLWECt d q) :
    rlwePhase s (c * ct.1, c * ct.2) = c * rlwePhase s ct := by
  simp only [rlwePhase]
  ring

/-- A base-`2^b` RLWE key-switching key of length `ℓ`, storing `ℓ` RLWE ciphertexts encrypting
`2^(j * b) • s_in` under target secret `s`. -/
abbrev RLWEKeySwitchKey (d q ℓ : ℕ) : Type :=
  Fin ℓ → RLWECt d q

/-- Base-`2^b` RLWE key-switching of `ct = (a, b_ct)` using key-switching key `ksk`. -/
@[expose] def rlweKeySwitch {d q : ℕ} (b ℓ : ℕ) (ksk : RLWEKeySwitchKey d q ℓ)
    (ct : RLWECt d q) : RLWECt d q :=
  let u := polyDecomp b ℓ ct.1
  (-∑ j : Fin ℓ, castPoly (u j) * (ksk j).1,
    ct.2 - ∑ j : Fin ℓ, castPoly (u j) * (ksk j).2)

/-- Apply Galois automorphism `τ_k` componentwise to an RLWE ciphertext and key-switch from
`τ_k(s)` back to `s` via `ksk`. -/
@[expose] def rlweAutomorphKS {d q : ℕ} (hd : d ≠ 0) (b ℓ : ℕ)
    (k : ℕ) (hk : Odd k) (ksk : RLWEKeySwitchKey d q ℓ) (ct : RLWECt d q) : RLWECt d q :=
  rlweKeySwitch b ℓ ksk (galoisAutomorph hd k hk ct.1, galoisAutomorph hd k hk ct.2)

/-- Integer key-switching noise polynomial `∑ j, u j * e j` over `Negacyclic ℤ d`. -/
@[expose] def ksNoise {d ℓ : ℕ} (u e : Fin ℓ → Negacyclic ℤ d) : Negacyclic ℤ d :=
  ∑ j : Fin ℓ, u j * e j

/-- **`ℓ_∞` noise bound for base-`2^b` key-switching**: if `‖u j‖_∞ ≤ B_u` and `‖e j‖_∞ ≤ B_ksk`,
then `‖∑ j, u j * e j‖_∞ ≤ ℓ * d * B_u * B_ksk`. -/
theorem abs_ksNoise_le {d ℓ B_u B_ksk : ℕ} {u e : Fin ℓ → Negacyclic ℤ d}
    (hu : ∀ j i, |(u j).coeffs i| ≤ B_u) (he : ∀ j i, |(e j).coeffs i| ≤ B_ksk) (i : Fin d) :
    |(ksNoise u e).coeffs i| ≤ ℓ * d * B_u * B_ksk := by
  have hcoeff : (ksNoise u e).coeffs i =
      innerPoly (fun j => (u j).coeffs) (fun j => (e j).coeffs) i := by
    simp [ksNoise, innerPoly]
  rw [hcoeff]
  exact abs_innerPoly_le hu he i

/-- **Exact RLWE key-switching phase identity** over arbitrary `[NeZero q]` with `q ≤ 2 ^ (ℓ * b)`:
holds for arbitrary modular KSK error polynomials `e j` (supporting both standard and `t`-scaled
BGV key-switching keys). -/
theorem rlweKeySwitch_phase {d q : ℕ} [NeZero q] (b ℓ : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (s s_in : Negacyclic (ZMod q) d) (ksk : RLWEKeySwitchKey d q ℓ)
    (e : Fin ℓ → Negacyclic (ZMod q) d)
    (hksk : ∀ j : Fin ℓ, rlwePhase s (ksk j) = (2 ^ (j.val * b) : ZMod q) • s_in + e j)
    (ct : RLWECt d q) :
    rlwePhase s (rlweKeySwitch b ℓ ksk ct) =
      (ct.2 - ct.1 * s_in) - ∑ j : Fin ℓ, castPoly (polyDecomp b ℓ ct.1 j) * e j := by
  let u := polyDecomp b ℓ ct.1
  have hsum :
      (∑ j : Fin ℓ, castPoly (q := q) (u j) * (ksk j).2) -
        (∑ j : Fin ℓ, castPoly (q := q) (u j) * (ksk j).1) * s =
      ct.1 * s_in + ∑ j : Fin ℓ, castPoly (q := q) (u j) * e j := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    calc
      (∑ j : Fin ℓ, (castPoly (q := q) (u j) * (ksk j).2 -
          castPoly (q := q) (u j) * (ksk j).1 * s))
          = ∑ j : Fin ℓ, castPoly (q := q) (u j) * rlwePhase s (ksk j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [rlwePhase]; ring
      _ = ∑ j : Fin ℓ,
            (castPoly (q := q) (u j) * ((2 ^ (j.val * b) : ZMod q) • s_in) +
              castPoly (q := q) (u j) * e j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hksk j, mul_add]
      _ = (∑ j : Fin ℓ, (2 ^ (j.val * b) : ZMod q) • castPoly (q := q) (u j)) * s_in +
            ∑ j : Fin ℓ, castPoly (q := q) (u j) * e j := by
            rw [Finset.sum_add_distrib, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [mul_smul_comm, smul_mul_assoc]
      _ = ct.1 * s_in + ∑ j : Fin ℓ, castPoly (q := q) (u j) * e j := by
            rw [polyDecomp_recompose b ℓ hq ct.1]
  simp only [rlwePhase, rlweKeySwitch, neg_mul, sub_neg_eq_add]
  linear_combination -hsum

/-- **Integer-lifted RLWE key-switching phase and `ℓ_∞` noise bound** (`≤ ℓ * d * B_u * B_ksk`). -/
theorem rlweKeySwitch_phase_noise_le {d q : ℕ} [NeZero q] (b ℓ B_u B_ksk : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b)) (hBu : 2 ^ b ≤ B_u)
    (s s_in : Negacyclic (ZMod q) d) (ksk : RLWEKeySwitchKey d q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ d)
    (hksk : ∀ j : Fin ℓ,
      rlwePhase s (ksk j) = (2 ^ (j.val * b) : ZMod q) • s_in + castPoly (e_int j))
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) (ct : RLWECt d q) :
    let e_ks := ksNoise (polyDecomp b ℓ ct.1) e_int
    rlwePhase s (rlweKeySwitch b ℓ ksk ct) = (ct.2 - ct.1 * s_in) - castPoly e_ks ∧
      ∀ i : Fin d, |e_ks.coeffs i| ≤ ℓ * d * B_u * B_ksk := by
  refine ⟨?_, ?_⟩
  · rw [rlweKeySwitch_phase b ℓ hq s s_in ksk (fun j => castPoly (e_int j)) hksk ct]
    simp only [ksNoise, map_sum, map_mul]
  · intro i
    refine abs_ksNoise_le (fun j r => ?_) he i
    exact (abs_polyDecomp_le b ℓ ct.1 j r).trans (Int.ofNat_le.mpr hBu)

/-- Modular phase identity for `rlweAutomorphKS` with arbitrary KSK errors `e j`. -/
theorem rlweAutomorphKS_phase_eq {d q : ℕ} [NeZero q] (hd : d ≠ 0) (b ℓ : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b)) (k : ℕ) (hk : Odd k)
    (s : Negacyclic (ZMod q) d) (ksk : RLWEKeySwitchKey d q ℓ)
    (e : Fin ℓ → Negacyclic (ZMod q) d)
    (hksk : ∀ j : Fin ℓ,
      rlwePhase s (ksk j) =
        (2 ^ (j.val * b) : ZMod q) • galoisAutomorph hd k hk s + e j)
    (ct : RLWECt d q) :
    rlwePhase s (rlweAutomorphKS hd b ℓ k hk ksk ct) =
      galoisAutomorph hd k hk (rlwePhase s ct) -
        ∑ j : Fin ℓ, castPoly (polyDecomp b ℓ (galoisAutomorph hd k hk ct.1) j) * e j := by
  rw [rlweAutomorphKS, rlweKeySwitch_phase b ℓ hq s (galoisAutomorph hd k hk s) ksk e hksk]
  simp only [rlwePhase, map_sub, map_mul]

/-- **RLWE automorphism key-switching phase and explicit `ℓ_∞` noise bound**:
applying `rlweAutomorphKS` yields phase `τ_k (rlwePhase s ct) - castPoly e_ks` with
`‖e_ks‖_∞ ≤ ℓ * d * B_u * B_ksk`. -/
theorem rlweAutomorphKS_phase {d q : ℕ} [NeZero q] (hd : d ≠ 0) (b ℓ B_u B_ksk : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b)) (hBu : 2 ^ b ≤ B_u) (k : ℕ) (hk : Odd k)
    (s : Negacyclic (ZMod q) d) (ksk : RLWEKeySwitchKey d q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ d)
    (hksk : ∀ j : Fin ℓ,
      rlwePhase s (ksk j) =
        (2 ^ (j.val * b) : ZMod q) • galoisAutomorph hd k hk s + castPoly (e_int j))
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) (ct : RLWECt d q) :
    let e_ks := ksNoise (polyDecomp b ℓ (galoisAutomorph hd k hk ct.1)) e_int
    rlwePhase s (rlweAutomorphKS hd b ℓ k hk ksk ct) =
      galoisAutomorph hd k hk (rlwePhase s ct) - castPoly e_ks ∧
      ∀ i : Fin d, |e_ks.coeffs i| ≤ ℓ * d * B_u * B_ksk := by
  refine ⟨?_, ?_⟩
  · rw [rlweAutomorphKS_phase_eq hd b ℓ hq k hk s ksk (fun j => castPoly (e_int j)) hksk ct]
    simp only [ksNoise, map_sum, map_mul]
  · intro i
    refine abs_ksNoise_le (fun j r => ?_) he i
    exact (abs_polyDecomp_le b ℓ (galoisAutomorph hd k hk ct.1) j r).trans (Int.ofNat_le.mpr hBu)

/-! ## Section 6: Concrete Non-Vacuity Witness (`d = 4, m = 2, q = 17, b = 2, ℓ = 3`) -/

/-- Concrete non-vacuity witness at `d = 4 = 2^2`, odd NTT prime `q = 17`, base `2^2 = 4`,
length `ℓ = 3` (`17 ≤ 64`), exercising:
1. `zmod_twoMulPow_units_gen` (`⟨5, -1⟩ = {1, 3, 5, 7}` in `(ZMod 8)ˣ`),
2. `halfTrace_cancel` at `r = 0` (`k = 5`),
3. `sum_galoisAutomorph_eq_const`,
4. `polyDecomp_recompose` and `abs_polyDecomp_le`, and
5. `rlweAutomorphKS_phase` with explicit non-zero error bound `‖e_ks‖_∞ ≤ 3 * 4 * 4 * 1 = 48`. -/
theorem witness_d4_q17 :
    let d : ℕ := 2 ^ 2
    let hd : d ≠ 0 := two_pow_ne_zero 2
    let s : Negacyclic (ZMod 17) d := Negacyclic.ofCoeffs ![1, 0, -1, 1]
    let a : Negacyclic (ZMod 17) d := Negacyclic.ofCoeffs ![3, 14, 5, 11]
    let msg : Negacyclic (ZMod 17) d := Negacyclic.ofCoeffs ![2, 5, 1, 3]
    let ct : RLWECt d 17 := (a, a * s + msg)
    let e_int : Fin 3 → Negacyclic ℤ d :=
      ![Negacyclic.ofCoeffs ![1, 0, -1, 0],
        Negacyclic.ofCoeffs ![0, -1, 0, 1],
        Negacyclic.ofCoeffs ![1, -1, 1, 0]]
    let kskA : Fin 3 → Negacyclic (ZMod 17) d :=
      ![Negacyclic.ofCoeffs ![2, 3, 5, 7],
        Negacyclic.ofCoeffs ![11, 1, 4, 6],
        Negacyclic.ofCoeffs ![8, 9, 2, 13]]
    let ksk : RLWEKeySwitchKey d 17 3 := fun j =>
      (kskA j, kskA j * s + (2 ^ (j.val * 2) : ZMod 17) •
        galoisAutomorph hd 5 ⟨2, rfl⟩ s + castPoly (e_int j))
    let e_ks := ksNoise (polyDecomp 2 3 (galoisAutomorph hd 5 ⟨2, rfl⟩ ct.1)) e_int
    ((1 : ZMod (2 * 2 ^ 2)) = 5 ^ 0 * (-1) ^ 0 ∧
      (3 : ZMod (2 * 2 ^ 2)) = 5 ^ 1 * (-1) ^ 1 ∧
      (5 : ZMod (2 * 2 ^ 2)) = 5 ^ 1 * (-1) ^ 0 ∧
      (7 : ZMod (2 * 2 ^ 2)) = 5 ^ 0 * (-1) ^ 1 ∧
      ∀ k : ℕ, Odd k → ∃! p : Fin (2 ^ 2 / 2) × Fin 2,
        (k : ZMod (2 * 2 ^ 2)) =
          (5 : ZMod (2 * 2 ^ 2)) ^ p.1.val * (-1 : ZMod (2 * 2 ^ 2)) ^ p.2.val) ∧
    ((msg + galoisAutomorph hd (2 ^ 2 / 2 ^ 0 + 1) (odd_two_pow_div_add_one (by omega)) msg).coeffs
        ⟨1, by omega⟩ = 0 ∧
      (msg + galoisAutomorph hd (2 ^ 2 / 2 ^ 0 + 1) (odd_two_pow_div_add_one (by omega)) msg).coeffs
        ⟨2, by omega⟩ = 2 * msg.coeffs ⟨2, by omega⟩) ∧
    ((∑ j : Fin (2 ^ 2),
        galoisAutomorph hd (2 * j.val + 1) (odd_two_mul_add_one j.val) msg) =
      (2 ^ 2 : ZMod 17) • algebraMap (ZMod 17) (Negacyclic (ZMod 17) d)
        (msg.coeffs ⟨0, by omega⟩)) ∧
    ((∑ j : Fin 3, (2 ^ (j.val * 2) : ZMod 17) • castPoly (polyDecomp 2 3 a j)) = a ∧
      ∀ j i, |(polyDecomp 2 3 a j).coeffs i| ≤ (4 : ℕ)) ∧
    (rlwePhase s (rlweAutomorphKS hd 2 3 5 ⟨2, rfl⟩ ksk ct) =
        galoisAutomorph hd 5 ⟨2, rfl⟩ msg - castPoly e_ks ∧
      ∀ i : Fin d, |e_ks.coeffs i| ≤ 48) := by
  dsimp only
  refine ⟨⟨by decide, by decide, by decide, by decide,
      fun k hk => zmod_twoMulPow_units_gen (m := 2) le_rfl hk⟩, ?_, ?_, ?_, ?_⟩
  · constructor
    · simpa using halfTrace_cancel (m := 2) (r := 0) (by omega)
        (Negacyclic.ofCoeffs ![2, 5, 1, 3] : Negacyclic (ZMod 17) (2 ^ 2)) ⟨1, by omega⟩ (by simp)
    · simpa using halfTrace_cancel (m := 2) (r := 0) (by omega)
        (Negacyclic.ofCoeffs ![2, 5, 1, 3] : Negacyclic (ZMod 17) (2 ^ 2)) ⟨2, by omega⟩ (by simp)
  · exact sum_galoisAutomorph_eq_const 2 _
  · exact ⟨polyDecomp_recompose 2 3 (by decide) _, abs_polyDecomp_le 2 3 _⟩
  · have hksk : ∀ j : Fin 3,
        rlwePhase (Negacyclic.ofCoeffs ![1, 0, -1, 1] : Negacyclic (ZMod 17) (2 ^ 2))
          ((![Negacyclic.ofCoeffs ![2, 3, 5, 7], Negacyclic.ofCoeffs ![11, 1, 4, 6],
              Negacyclic.ofCoeffs ![8, 9, 2, 13]] : Fin 3 → Negacyclic (ZMod 17) (2 ^ 2)) j,
            (![Negacyclic.ofCoeffs ![2, 3, 5, 7], Negacyclic.ofCoeffs ![11, 1, 4, 6],
              Negacyclic.ofCoeffs ![8, 9, 2, 13]] : Fin 3 → Negacyclic (ZMod 17) (2 ^ 2)) j *
              Negacyclic.ofCoeffs ![1, 0, -1, 1] +
              (2 ^ (j.val * 2) : ZMod 17) •
                galoisAutomorph (two_pow_ne_zero 2) 5 ⟨2, rfl⟩
                  (Negacyclic.ofCoeffs ![1, 0, -1, 1]) +
              castPoly ((![Negacyclic.ofCoeffs ![1, 0, -1, 0],
                Negacyclic.ofCoeffs ![0, -1, 0, 1],
                Negacyclic.ofCoeffs ![1, -1, 1, 0]] : Fin 3 → Negacyclic ℤ (2 ^ 2)) j)) =
        (2 ^ (j.val * 2) : ZMod 17) •
          galoisAutomorph (two_pow_ne_zero 2) 5 ⟨2, rfl⟩
            (Negacyclic.ofCoeffs ![1, 0, -1, 1]) +
          castPoly ((![Negacyclic.ofCoeffs ![1, 0, -1, 0],
            Negacyclic.ofCoeffs ![0, -1, 0, 1],
            Negacyclic.ofCoeffs ![1, -1, 1, 0]] : Fin 3 → Negacyclic ℤ (2 ^ 2)) j) := by
      intro j
      simp only [rlwePhase]
      ring
    have he : ∀ (j : Fin 3) (i : Fin (2 ^ 2)),
        |((![Negacyclic.ofCoeffs ![1, 0, -1, 0], Negacyclic.ofCoeffs ![0, -1, 0, 1],
            Negacyclic.ofCoeffs ![1, -1, 1, 0]] : Fin 3 → Negacyclic ℤ (2 ^ 2)) j).coeffs i| ≤
          (1 : ℕ) := by
      intro j i
      fin_cases j <;> fin_cases i <;> decide
    have hres := rlweAutomorphKS_phase (two_pow_ne_zero 2) 2 3 4 1 (by decide) (by decide) 5
      ⟨2, rfl⟩ _ _ _ hksk he
      (Negacyclic.ofCoeffs ![3, 14, 5, 11],
        Negacyclic.ofCoeffs ![3, 14, 5, 11] * Negacyclic.ofCoeffs ![1, 0, -1, 1] +
          Negacyclic.ofCoeffs ![2, 5, 1, 3])
    have hphase_ct :
        rlwePhase (Negacyclic.ofCoeffs ![1, 0, -1, 1] : Negacyclic (ZMod 17) (2 ^ 2))
          (Negacyclic.ofCoeffs ![3, 14, 5, 11],
            Negacyclic.ofCoeffs ![3, 14, 5, 11] * Negacyclic.ofCoeffs ![1, 0, -1, 1] +
              Negacyclic.ofCoeffs ![2, 5, 1, 3]) =
          Negacyclic.ofCoeffs ![2, 5, 1, 3] := by
      simp only [rlwePhase]
      ring
    refine ⟨?_, ?_⟩
    · simpa only [hphase_ct] using hres.1
    · intro i
      simpa using hres.2 i

end PaperLib.InformationTheory.Cryptography.RingLWE
