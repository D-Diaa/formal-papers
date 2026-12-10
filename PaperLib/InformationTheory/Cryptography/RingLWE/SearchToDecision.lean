module

public import CslibFrontier.Crypto.Computational.LWE.Module
public import CslibFrontier.Crypto.Computational.LWE.SearchToDecision
public import CslibFrontier.Foundations.Algebra.DFT
public import CslibFrontier.Foundations.Algebra.Negacyclic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.ZMod.Basic
public import PaperLib.InformationTheory.Cryptography.RingLWE.AutomorphismKeySwitch

import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product.Reindex
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power-of-Two Ring-LWE Search-to-Decision Reduction (LPR '10 / '13)

Formalizes the algebraic and probabilistic search-to-decision reduction for power-of-two
cyclotomic Ring-LWE over `R_q = Negacyclic (ZMod q) (2 ^ m)` with prime splitting modulus
`q ≡ 1 (mod 2 * 2 ^ m)` (Lyubashevsky–Peikert–Regev, EUROCRYPT 2010 / JACM 2013):

1. **Negacyclic CRT / Twisted-NTT Ring Isomorphism** (`exists_negacyclic_root`, `negacyclicEval`,
   `negacyclicInvEval`, `negacyclicCRTEquiv`): for `d = 2 ^ m`, prime `q`, and a primitive
   `2 * d`-th root `ζ : ZMod q` (`ζ ^ d = -1`, existing whenever `2 * d ∣ q - 1`), the evaluation
   homomorphism `a ↦ (j ↦ ∑ i, a.coeffs i * (ζ ^ (2 * j + 1)) ^ i)` matches the twisted DFT
   `Cslib.dft (ζ ^ 2)` (`negacyclicEval_eq_dft`) and is a ring isomorphism
   `Negacyclic (ZMod q) (2 ^ m) ≃+* (Fin (2 ^ m) → ZMod q)`.
2. **Transitive Galois Action & Noise Invariance** (`slotPerm`, `galoisAutomorph_crt_permute`,
   `galois_transitive_on_slots`, `IsGaloisInvariant`, `isGaloisInvariant_of_iid_symm`):
   Galois automorphisms `τ_k : X ↦ X^k` (for odd `k`) act transitively by permutations on the
   `d` CRT slots, and every i.i.d. sign-symmetric coordinatewise error distribution on
   `Negacyclic (ZMod q) (2 ^ m)` is Galois-invariant.
3. **LPR '10 Hybrid Chain & Single-Slot Shift** (`rlweSampleLaw`, `rlweHybridLaw`,
   `rlweHybridLaw_zero`, `rlweHybridLaw_last`, `rlweSlotShift`, `slot_shift_real_and_hybrid`):
   hybrid `rlweHybridLaw ζ hprim s χ i` replaces CRT slots `j < i` of `b = a * s + e` by uniform
   `ZMod q`; shifting `(a, b) ↦ (a + r_i, b + g • r_i + u_{<i})` maps `RLWE(s)` to exact hybrid
   `i` when `g = (negacyclicCRTEquiv ζ hprim s) i` and exact hybrid `i + 1` otherwise.
4. **Module-LWE Bridge & Main Search-to-Decision Theorem** (`rlweDecisionAdvantage_eq_moduleLWE`,
   `exists_rlweHybrid_gap`, `rlwe_searchToDecision`, `rlwe_searchToDecision_uniform`):
   any `n_samp`-sample RLWE distinguisher `D` with advantage `ε > 0` for a Galois-invariant noise
   law `χ` yields a search solver using `d * q * N * n_samp` samples from the exact same `RLWE(s)`
   distribution that recovers every secret `s ∈ Negacyclic (ZMod q) d` with failure probability at
   most `2 * d * q * Real.exp (-N * (ε / (2 * d)) ^ 2 / 2)`.
5. **Concrete Non-Vacuity Witness** (`witness_rlwe_s2d_d4_q17`): `d = 4` (`m = 2`), `q = 17`,
   `ζ = 2` with CRT roots `![2, 8, 15, 9]`, transitive Galois action on `Fin 4`, non-degenerate
   ternary noise `{-1, 0, 1}` satisfying `IsGaloisInvariant`, and a concrete distinguisher
   instantiating `rlwe_searchToDecision` with explicit `N` achieving failure bound `< 1`.

## References
* V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*, EUROCRYPT 2010, LNCS 6110, pp. 1–23 (doi:10.1007/978-3-642-13190-5_1).
* V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*, Journal of the ACM 60(6), Article 43, pp. 1–35, 2013 (doi:10.1145/2535925).
-/

public section

namespace PaperLib.InformationTheory.Cryptography.RingLWE

open Cslib Cslib.Probability
open scoped NNReal ENNReal

/-! ## Section 1: Primitive `2d`-th Roots and Negacyclic CRT / Twisted-NTT Isomorphism -/

/-- A primitive `2 * 2^m`-th root of unity in `ZMod q` (for prime `q`) satisfies `ζ ^ (2^m) = -1`.
-/
theorem negacyclicCRT_pow_eq_neg_one {m q : ℕ} [Fact q.Prime] {ζ : ZMod q}
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) : ζ ^ (2 ^ m) = -1 := by
  have hprim' : IsPrimitiveRoot ζ (2 ^ (m + 1)) := by rwa [pow_succ']
  exact hprim'.pow_two_pow_eq_neg_one

/-- For prime `q ≠ 2`, any `ζ : ZMod q` with `ζ ^ (2^m) = -1` is a primitive `2 * 2^m`-th root of
unity. -/
theorem negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one {m q : ℕ} [Fact q.Prime]
    (hq2 : q ≠ 2) {ζ : ZMod q} (hζ : ζ ^ (2 ^ m) = -1) : IsPrimitiveRoot ζ (2 * 2 ^ m) := by
  have hprinc : IsPrincipalRoot ζ (2 ^ (m + 1)) := IsPrincipalRoot.of_pow_two_pow_eq_neg_one hζ
  have hne : ((2 ^ (m + 1) : ℕ) : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ 2 ^ (m + 1) := (ZMod.natCast_eq_zero_iff _ q).mp h0
    have hq_dvd_two : q ∣ 2 := (Fact.out : q.Prime).dvd_of_dvd_pow hdvd
    exact hq2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) Nat.prime_two).mp hq_dvd_two)
  rw [← pow_succ']
  exact hprinc.isPrimitiveRoot hne

/-- Existence of a primitive `2 * 2^m`-th root `ζ : ZMod q` with `ζ ^ (2^m) = -1` whenever `q` is
prime and `2 * 2^m ∣ q - 1`. -/
theorem exists_negacyclic_root {m q : ℕ} [Fact q.Prime] (hdvd : 2 * 2 ^ m ∣ q - 1) :
    ∃ ζ : ZMod q, IsPrimitiveRoot ζ (2 * 2 ^ m) ∧ ζ ^ (2 ^ m) = -1 := by
  obtain ⟨t, ht⟩ := hdvd
  have hcard : Nat.card (ZMod q)ˣ = q - 1 := by rw [Nat.card_eq_fintype_card, ZMod.card_units]
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod q)ˣ)
  have hord_g : orderOf g = 2 * 2 ^ m * t := by rw [hg, hcard, ht]
  have ht_pos : 0 < t := by
    have hq_pos : 0 < q - 1 := Nat.sub_pos_of_lt (Fact.out : q.Prime).one_lt
    by_contra ht0
    have : t = 0 := by omega
    rw [this, mul_zero] at ht; omega
  have hord_pow : orderOf (g ^ t) = 2 * 2 ^ m := by
    rw [orderOf_pow' g ht_pos.ne', hord_g, Nat.gcd_eq_right (dvd_mul_left t _),
      Nat.mul_div_cancel _ ht_pos]
  refine ⟨((g ^ t : (ZMod q)ˣ) : ZMod q), ?_, ?_⟩
  · rw [IsPrimitiveRoot.iff_orderOf, orderOf_units, hord_pow]
  · exact negacyclicCRT_pow_eq_neg_one (by rwa [IsPrimitiveRoot.iff_orderOf, orderOf_units])

private theorem sum_coeffs_negacyclicMonomial_pow {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0)
    (r : R) (hr : r ^ d = -1) (e : ℕ) :
    ∑ i : Fin d, (negacyclicMonomial (R := R) hd e).coeffs i * r ^ i.val = r ^ e := by
  let j₀ : Fin d := ⟨e % d, Nat.mod_lt e (Nat.pos_of_ne_zero hd)⟩
  rw [Finset.sum_eq_single j₀]
  · simp only [coeffs_negacyclicMonomial, j₀, ↓reduceIte]
    conv_rhs => rw [← Nat.div_add_mod e d, pow_add, pow_mul, hr]
  · intro i _ hi
    have hne : e % d ≠ i.val := fun h => hi (Fin.ext h.symm)
    simp [coeffs_negacyclicMonomial, hne]
  · intro hj; exact absurd (Finset.mem_univ j₀) hj

/-- Single-point evaluation `a ↦ ∑ i, a.coeffs i * r ^ i` as a ring homomorphism from
`Negacyclic R d` to `R` whenever `r ^ d = -1`. -/
@[expose] def negacyclicEvalAt {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0)
    (r : R) (hr : r ^ d = -1) : Negacyclic R d →+* R where
  toFun a := ∑ i : Fin d, a.coeffs i * r ^ i.val
  map_one' := by
    rw [Finset.sum_eq_single ⟨0, Nat.pos_of_ne_zero hd⟩]
    · simp [Negacyclic.coeffs_one]
    · intro i _ hi
      have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [Negacyclic.coeffs_one, hne]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  map_mul' a b := by
    let F : Negacyclic R d →+ R :=
      ⟨⟨fun x => ∑ i : Fin d, x.coeffs i * r ^ i.val, by simp⟩,
       fun x y => by simp only [Negacyclic.coeffs_add, Pi.add_apply, add_mul,
         Finset.sum_add_distrib]⟩
    have hsmul : ∀ (c : R) (x : Negacyclic R d), F (c • x) = c * F x := fun c x => by
      simp only [F, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Negacyclic.coeffs_smul, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum, mul_assoc]
    change F (a * b) = F a * F b
    conv_lhs =>
      rw [eq_sum_coeffs_smul_negacyclicMonomial hd a, eq_sum_coeffs_smul_negacyclicMonomial hd b]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      ← negacyclicMonomial_add, map_sum, hsmul, F, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      sum_coeffs_negacyclicMonomial_pow hd r hr, pow_add]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  map_zero' := by simp
  map_add' a b := by
    simp only [Negacyclic.coeffs_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- The negacyclic CRT / NTT evaluation ring homomorphism `Negacyclic R d →+* (Fin d → R)` sending
`a` to `j ↦ ∑ i, a.coeffs i * (ζ ^ (2 * j + 1)) ^ i` whenever `ζ ^ d = -1`. -/
@[expose] def negacyclicEval {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0)
    (ζ : R) (hζ : ζ ^ d = -1) : Negacyclic R d →+* (Fin d → R) :=
  RingHom.pi fun j => negacyclicEvalAt hd (ζ ^ (2 * j.val + 1)) (by
    rw [← pow_mul, mul_comm, pow_mul, hζ, (odd_two_mul_add_one j.val).neg_one_pow])

@[simp] theorem negacyclicEval_apply {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0)
    (ζ : R) (hζ : ζ ^ d = -1) (a : Negacyclic R d) (j : Fin d) :
    negacyclicEval hd ζ hζ a j = ∑ i : Fin d, a.coeffs i * (ζ ^ (2 * j.val + 1)) ^ i.val := rfl

theorem negacyclicEval_smul {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0)
    (ζ : R) (hζ : ζ ^ d = -1) (c : R) (a : Negacyclic R d) :
    negacyclicEval hd ζ hζ (c • a) = c • negacyclicEval hd ζ hζ a := by
  ext j
  simp only [negacyclicEval_apply, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

theorem negacyclicEval_monomial {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0)
    (ζ : R) (hζ : ζ ^ d = -1) (e : ℕ) (j : Fin d) :
    negacyclicEval hd ζ hζ (negacyclicMonomial hd e) j = (ζ ^ (2 * j.val + 1)) ^ e :=
  sum_coeffs_negacyclicMonomial_pow hd (ζ ^ (2 * j.val + 1)) (by
    rw [← pow_mul, mul_comm, pow_mul, hζ, (odd_two_mul_add_one j.val).neg_one_pow]) e

/-- Twisted-NTT representation: `negacyclicEval ζ a` is the discrete Fourier transform
`Cslib.dft (ζ ^ 2)` of the twisted coefficient vector `i ↦ a.coeffs i * ζ ^ i`. -/
theorem negacyclicEval_eq_dft {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0)
    (ζ : R) (hζ : ζ ^ d = -1) (a : Negacyclic R d) :
    negacyclicEval hd ζ hζ a = Cslib.dft (ζ ^ 2) (fun i => a.coeffs i * ζ ^ i.val) := by
  ext j
  simp only [negacyclicEval_apply, Cslib.dft]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, ← pow_mul, ← pow_mul, ← pow_add]; congr 2; ring

/-- Vandermonde matrix form of `negacyclicEval`. -/
theorem negacyclicEval_eq_vandermonde {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0)
    (ζ : R) (hζ : ζ ^ d = -1) (a : Negacyclic R d) :
    negacyclicEval hd ζ hζ a =
      (Matrix.vandermonde fun j : Fin d => ζ ^ (2 * j.val + 1)).mulVec a.coeffs := by
  ext j
  simp only [negacyclicEval_apply, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem isPrincipalRoot_sq_two_pow {R : Type*} [CommRing R] {m : ℕ} {ζ : R}
    (hζ : ζ ^ (2 ^ m) = -1) : IsPrincipalRoot (ζ ^ 2) (2 ^ m) := by
  cases m with
  | zero =>
    refine ⟨?_, fun l hl hlt => by omega⟩
    simp only [pow_zero, pow_one] at hζ ⊢
    rw [sq, hζ, neg_one_mul, neg_neg]
  | succ m' =>
    have hsq : (ζ ^ 2) ^ (2 ^ m') = -1 := by rw [← pow_mul, ← pow_succ']; exact hζ
    exact IsPrincipalRoot.of_pow_two_pow_eq_neg_one hsq

private theorem negacyclicCRT_two_pow_ne_zero {m q : ℕ} [Fact q.Prime] {ζ : ZMod q}
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) : ((2 ^ m : ℕ) : ZMod q) ≠ 0 := by
  have hneg : ζ ^ (2 ^ m) = -1 := negacyclicCRT_pow_eq_neg_one hprim
  have hne1 : ζ ^ (2 ^ m) ≠ 1 :=
    hprim.pow_ne_one_of_pos_of_lt (two_pow_ne_zero m) (by
      have := Nat.pos_of_ne_zero (two_pow_ne_zero m); omega)
  have htwo_ne : (2 : ZMod q) ≠ 0 := fun h2 =>
    hne1 (by rw [hneg]; exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; linear_combination -h2))
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using pow_ne_zero m htwo_ne

private theorem negacyclicCRT_root_ne_zero {m q : ℕ} [Fact q.Prime] {ζ : ZMod q}
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) : ζ ≠ 0 := fun h0 => by
  have hneg := negacyclicCRT_pow_eq_neg_one hprim
  rw [h0, zero_pow (two_pow_ne_zero m)] at hneg
  exact neg_ne_zero.mpr one_ne_zero hneg.symm

/-- Explicit twisted inverse NTT recovering a polynomial in `Negacyclic (ZMod q) (2 ^ m)` from its
CRT slot evaluations using `Cslib.dft (ζ ^ 2)`. -/
@[expose] def negacyclicInvEval {m q : ℕ} (ζ : ZMod q)
    (y : Fin (2 ^ m) → ZMod q) : Negacyclic (ZMod q) (2 ^ m) :=
  let : NeZero (2 ^ m) := ⟨two_pow_ne_zero m⟩
  Negacyclic.ofCoeffs fun i => ((2 ^ m : ZMod q)⁻¹ * (ζ⁻¹) ^ i.val) * Cslib.dft (ζ ^ 2) y (-i)

theorem negacyclicInvEval_negacyclicEval {m q : ℕ} [Fact q.Prime] {ζ : ZMod q}
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (a : Negacyclic (ZMod q) (2 ^ m)) :
    negacyclicInvEval ζ
        (negacyclicEval (two_pow_ne_zero m) ζ (negacyclicCRT_pow_eq_neg_one hprim) a) = a := by
  let : NeZero (2 ^ m) := ⟨two_pow_ne_zero m⟩
  have hprinc := isPrincipalRoot_sq_two_pow (negacyclicCRT_pow_eq_neg_one hprim)
  have hd_ne : (2 ^ m : ZMod q) ≠ 0 := by simpa using negacyclicCRT_two_pow_ne_zero hprim
  have hζ_ne := negacyclicCRT_root_ne_zero hprim
  ext i
  simp only [negacyclicInvEval, Negacyclic.coeffs_ofCoeffs, negacyclicEval_eq_dft,
    Cslib.dft_dft_neg hprinc, Nat.cast_pow, Nat.cast_ofNat]
  have hpow_ne : ζ ^ i.val ≠ 0 := pow_ne_zero i.val hζ_ne
  rw [inv_pow]; field_simp [hd_ne, hpow_ne]

theorem negacyclicEval_negacyclicInvEval {m q : ℕ} [Fact q.Prime] {ζ : ZMod q}
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (y : Fin (2 ^ m) → ZMod q) :
    negacyclicEval (two_pow_ne_zero m) ζ (negacyclicCRT_pow_eq_neg_one hprim)
        (negacyclicInvEval ζ y) = y := by
  have hinj := Function.LeftInverse.injective (negacyclicInvEval_negacyclicEval hprim)
  have hcard : Fintype.card (Negacyclic (ZMod q) (2 ^ m)) = Fintype.card (Fin (2 ^ m) → ZMod q) :=
    Fintype.card_congr Negacyclic.coeffsEquiv
  obtain ⟨a, rfl⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩).2 y
  rw [negacyclicInvEval_negacyclicEval hprim a]

/-- **Negacyclic CRT / NTT ring isomorphism**: for prime `q` and a primitive `2 * 2^m`-th root
`ζ : ZMod q`, evaluation at `{ζ ^ (2 * j + 1) | j < 2^m}` is a computable ring isomorphism
`Negacyclic (ZMod q) (2 ^ m) ≃+* (Fin (2 ^ m) → ZMod q)`. -/
@[expose] def negacyclicCRTEquiv {m q : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) :
    Negacyclic (ZMod q) (2 ^ m) ≃+* (Fin (2 ^ m) → ZMod q) :=
  { toFun := negacyclicEval (two_pow_ne_zero m) ζ (negacyclicCRT_pow_eq_neg_one hprim)
    invFun := negacyclicInvEval ζ
    left_inv := negacyclicInvEval_negacyclicEval hprim
    right_inv := negacyclicEval_negacyclicInvEval hprim
    map_mul' := map_mul _
    map_add' := map_add _ }

@[simp] theorem negacyclicCRTEquiv_apply {m q : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (a : Negacyclic (ZMod q) (2 ^ m)) (j : Fin (2 ^ m)) :
    negacyclicCRTEquiv ζ hprim a j =
      negacyclicEval (two_pow_ne_zero m) ζ (negacyclicCRT_pow_eq_neg_one hprim) a j := rfl

theorem negacyclicCRTEquiv_smul {m q : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (c : ZMod q) (a : Negacyclic (ZMod q) (2 ^ m)) :
    negacyclicCRTEquiv ζ hprim (c • a) = c • negacyclicCRTEquiv ζ hprim a :=
  negacyclicEval_smul (two_pow_ne_zero m) ζ (negacyclicCRT_pow_eq_neg_one hprim) c a

/-! ## Section 2: Transitive Galois Action on CRT Slots and Noise Invariance -/

/-- The CRT slot index `j' : Fin d` such that `2 * j' + 1 ≡ (2 * j + 1) * k (mod 2 * d)` for
odd `k`. -/
@[expose] def slotPerm (d : ℕ) (k : ℕ) (_hk : Odd k) (j : Fin d) : Fin d :=
  ⟨(((2 * j.val + 1) * k) % (2 * d)) / 2, by
    have hlt : ((2 * j.val + 1) * k) % (2 * d) < 2 * d :=
      Nat.mod_lt _ (by have := j.isLt; omega)
    omega⟩

theorem two_mul_slotPerm_add_one (d k : ℕ) (hk : Odd k) (j : Fin d) :
    2 * (slotPerm d k hk j).val + 1 = ((2 * j.val + 1) * k) % (2 * d) := by
  have hodd : Odd ((2 * j.val + 1) * k) := (odd_two_mul_add_one j.val).mul hk
  have hmod2 : (((2 * j.val + 1) * k) % (2 * d)) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 d)]
    exact Nat.odd_iff.mp hodd
  have hdiv := Nat.div_add_mod (((2 * j.val + 1) * k) % (2 * d)) 2
  change 2 * ((((2 * j.val + 1) * k) % (2 * d)) / 2) + 1 = _
  omega

/-- **Galois CRT slot permutation**: evaluating `τ_k(a)` at CRT slot `j` equals evaluating `a` at
slot `slotPerm d k hk j`. -/
theorem galoisAutomorph_crt_permute {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0)
    (ζ : R) (hζ : ζ ^ d = -1) (k : ℕ) (hk : Odd k) (a : Negacyclic R d) (j : Fin d) :
    negacyclicEval hd ζ hζ (galoisAutomorph hd k hk a) j =
      negacyclicEval hd ζ hζ a (slotPerm d k hk j) := by
  have h2d : ζ ^ (2 * d) = 1 := by rw [mul_comm, pow_mul, hζ]; ring
  have hroot : (ζ ^ (2 * j.val + 1)) ^ k = ζ ^ (2 * (slotPerm d k hk j).val + 1) := by
    rw [← pow_mul, two_mul_slotPerm_add_one d k hk j]
    conv_lhs => rw [← Nat.div_add_mod ((2 * j.val + 1) * k) (2 * d), pow_add, pow_mul, h2d,
      one_pow, one_mul]
  rw [galoisAutomorph_apply, map_sum, Finset.sum_apply, negacyclicEval_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [negacyclicEval_smul, Pi.smul_apply, smul_eq_mul, negacyclicEval_monomial, mul_comm i.val k,
    pow_mul, hroot]

theorem negacyclicCRTEquiv_galoisAutomorph {m q : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (k : ℕ) (hk : Odd k) (a : Negacyclic (ZMod q) (2 ^ m)) (j : Fin (2 ^ m)) :
    negacyclicCRTEquiv ζ hprim (galoisAutomorph (two_pow_ne_zero m) k hk a) j =
      negacyclicCRTEquiv ζ hprim a (slotPerm (2 ^ m) k hk j) :=
  galoisAutomorph_crt_permute (two_pow_ne_zero m) ζ (negacyclicCRT_pow_eq_neg_one hprim) k hk a j

/-- **Transitivity of Galois action on CRT slots**: for `d = 2 ^ m`, any slot `i` can be mapped to
any slot `j` by `slotPerm d k hk` for some odd `k < 2 * d`. -/
theorem galois_transitive_on_slots (m : ℕ) :
    ∀ i j : Fin (2 ^ m), ∃ (k : ℕ) (hk : Odd k), k < 2 * 2 ^ m ∧ slotPerm (2 ^ m) k hk i = j := by
  intro i j
  let : NeZero (2 * 2 ^ m) := ⟨by have := two_pow_ne_zero m; omega⟩
  have h2m : 2 * 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ']
  have hcop_i : Nat.Coprime (2 * i.val + 1) (2 * 2 ^ m) := by
    rw [h2m]; exact odd_coprime_two_pow (odd_two_mul_add_one i.val)
  have hcop_j : Nat.Coprime (2 * j.val + 1) (2 * 2 ^ m) := by
    rw [h2m]; exact odd_coprime_two_pow (odd_two_mul_add_one j.val)
  let ui : (ZMod (2 * 2 ^ m))ˣ := ZMod.unitOfCoprime (2 * i.val + 1) hcop_i
  let uj : (ZMod (2 * 2 ^ m))ˣ := ZMod.unitOfCoprime (2 * j.val + 1) hcop_j
  let u : (ZMod (2 * 2 ^ m))ˣ := ui⁻¹ * uj
  let k : ℕ := (u : ZMod (2 * 2 ^ m)).val
  have hk_odd : Odd k := Nat.coprime_two_right.mp
    (Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 _) (ZMod.val_coe_unit_coprime u))
  refine ⟨k, hk_odd, ZMod.val_lt _, ?_⟩
  have hprod_zmod :
      (((2 * i.val + 1) * k : ℕ) : ZMod (2 * 2 ^ m)) = ((2 * j.val + 1 : ℕ) : ZMod _) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime (2 * i.val + 1) hcop_i,
      ← Units.val_mul]
    have hmul : ui * u = uj := by simp [u]
    change Units.val (ui * u) = _
    rw [hmul]
    exact ZMod.coe_unitOfCoprime (2 * j.val + 1) hcop_j
  have hval := congrArg ZMod.val hprod_zmod
  have hjlt : 2 * j.val + 1 < 2 * 2 ^ m := by have := j.isLt; omega
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hjlt] at hval
  ext
  change (((2 * i.val + 1) * k) % (2 * 2 ^ m)) / 2 = j.val
  rw [hval]; omega

private def galoisInvExp (m k : ℕ) (hk : Odd k) : ℕ :=
  let : NeZero (2 * 2 ^ m) := ⟨by have := two_pow_ne_zero m; omega⟩
  have hcop : Nat.Coprime k (2 * 2 ^ m) := by rw [← pow_succ']; exact odd_coprime_two_pow hk
  (((ZMod.unitOfCoprime k hcop)⁻¹ : (ZMod (2 * 2 ^ m))ˣ) : ZMod (2 * 2 ^ m)).val

private theorem galoisInvExp_odd (m k : ℕ) (hk : Odd k) : Odd (galoisInvExp m k hk) := by
  let : NeZero (2 * 2 ^ m) := ⟨by have := two_pow_ne_zero m; omega⟩
  have hcop : Nat.Coprime k (2 * 2 ^ m) := by rw [← pow_succ']; exact odd_coprime_two_pow hk
  exact Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 _)
    (ZMod.val_coe_unit_coprime (ZMod.unitOfCoprime k hcop)⁻¹))

private theorem galoisInvExp_mul_mod (m k : ℕ) (hk : Odd k) :
    (galoisInvExp m k hk * k) % (2 * 2 ^ m) = 1 % (2 * 2 ^ m) := by
  let : NeZero (2 * 2 ^ m) := ⟨by have := two_pow_ne_zero m; omega⟩
  have hcop : Nat.Coprime k (2 * 2 ^ m) := by rw [← pow_succ']; exact odd_coprime_two_pow hk
  have h1 : ((galoisInvExp m k hk * k : ℕ) : ZMod (2 * 2 ^ m)) = ((1 : ℕ) : ZMod (2 * 2 ^ m)) := by
    rw [Nat.cast_mul, galoisInvExp, ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime k hcop,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Nat.cast_one]
  simpa only [ZMod.val_natCast] using congrArg ZMod.val h1

/-- For `d = 2 ^ m` and odd `k`, `galoisAutomorph` is a ring equivalence on `Negacyclic R (2 ^ m)`.
-/
def galoisRingEquiv {R : Type*} [CommRing R] (m : ℕ) (k : ℕ) (hk : Odd k) :
    Negacyclic R (2 ^ m) ≃+* Negacyclic R (2 ^ m) where
  toFun := galoisAutomorph (two_pow_ne_zero m) k hk
  invFun := galoisAutomorph (two_pow_ne_zero m) (galoisInvExp m k hk) (galoisInvExp_odd m k hk)
  left_inv p := by
    rw [galoisAutomorph_comp,
      galoisAutomorph_congr (two_pow_ne_zero m) _ odd_one (galoisInvExp_mul_mod m k hk),
      galoisAutomorph_one_eq_id]
  right_inv p := by
    have hcomm : (k * galoisInvExp m k hk) % (2 * 2 ^ m) = 1 % (2 * 2 ^ m) := by
      rw [mul_comm]; exact galoisInvExp_mul_mod m k hk
    rw [galoisAutomorph_comp,
      galoisAutomorph_congr (two_pow_ne_zero m) _ odd_one hcomm,
      galoisAutomorph_one_eq_id]
  map_mul' := map_mul _
  map_add' := map_add _

@[simp] theorem galoisRingEquiv_apply {R : Type*} [CommRing R] (m : ℕ) (k : ℕ) (hk : Odd k)
    (p : Negacyclic R (2 ^ m)) :
    galoisRingEquiv m k hk p = galoisAutomorph (two_pow_ne_zero m) k hk p := by
  unfold galoisRingEquiv; rfl

theorem galoisAutomorph_bijective {R : Type*} [CommRing R] (m : ℕ) (k : ℕ) (hk : Odd k) :
    Function.Bijective (galoisAutomorph (R := R) (two_pow_ne_zero m) k hk) := by
  simpa only [← funext (galoisRingEquiv_apply m k hk)] using
    (galoisRingEquiv (R := R) m k hk).bijective

/-- A noise distribution `χ` on `Negacyclic (ZMod q) (2 ^ m)` is **Galois-invariant** if it is
preserved under every odd Galois automorphism `τ_k`. -/
@[expose] def IsGaloisInvariant {m q : ℕ} (χ : PMF (Negacyclic (ZMod q) (2 ^ m))) : Prop :=
  ∀ k (hk : Odd k), χ.map (galoisAutomorph (two_pow_ne_zero m) k hk) = χ

/-- The i.i.d. coordinatewise polynomial distribution on `Negacyclic (ZMod q) (2 ^ m)` drawing each
coefficient independently from `μ : PMF (ZMod q)`. -/
@[expose] noncomputable def iidPolyLaw (m : ℕ) {q : ℕ} [NeZero q] (μ : PMF (ZMod q)) :
    PMF (Negacyclic (ZMod q) (2 ^ m)) :=
  (PMF.pi fun _ : Fin (2 ^ m) => μ).map Negacyclic.ofCoeffs

private theorem pmf_map_sign_eq_self {q : ℕ} (μ : PMF (ZMod q))
    (hμ : ∀ x : ZMod q, μ (-x) = μ x) (n : ℕ) :
    μ.map (fun x : ZMod q => (-1 : ZMod q) ^ n * x) = μ := by
  rcases Nat.even_or_odd n with he | ho
  · have hid : (fun x : ZMod q => (-1 : ZMod q) ^ n * x) = id := by
      funext x; simp [he.neg_one_pow]
    rw [hid, PMF.map_id]
  · have hneg : (fun x : ZMod q => (-1 : ZMod q) ^ n * x) = (Equiv.neg (ZMod q)) := by
      funext x; simp [ho.neg_one_pow]
    rw [hneg]; ext x; rw [PMF.map_equiv_apply]; exact hμ x

private noncomputable def coordMulPerm (m k : ℕ) (hk : Odd k) : Fin (2 ^ m) ≃ Fin (2 ^ m) :=
  let hpos : 0 < 2 ^ m := Nat.pos_of_ne_zero (two_pow_ne_zero m)
  let hcop : Nat.Coprime k (2 ^ m) := odd_coprime_two_pow hk
  let f : Fin (2 ^ m) → Fin (2 ^ m) := fun j => ⟨(j.val * k) % (2 ^ m), Nat.mod_lt _ hpos⟩
  have hinj : Function.Injective f := fun j₁ j₂ h => by
    have hj := Nat.ModEq.cancel_right_of_coprime hcop.symm (Fin.mk.inj h)
    exact Fin.ext (by rwa [Nat.ModEq, Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at hj)
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)

/-- **Galois invariance of i.i.d. sign-symmetric noise**: any i.i.d. coordinatewise error
distribution with `μ (-x) = μ x` satisfies `IsGaloisInvariant`, directly from
`coeffs_galoisAutomorph` being a signed coordinate permutation. -/
theorem isGaloisInvariant_of_iid_symm {m q : ℕ} [NeZero q] (μ : PMF (ZMod q))
    (hμ : ∀ x : ZMod q, μ (-x) = μ x) : IsGaloisInvariant (iidPolyLaw m μ) := by
  intro k hk
  let hd := two_pow_ne_zero m
  let hcop : Nat.Coprime k (2 ^ m) := odd_coprime_two_pow hk
  let π : Fin (2 ^ m) ≃ Fin (2 ^ m) := coordMulPerm m k hk
  let signFn : (Fin (2 ^ m) → ZMod q) → (Fin (2 ^ m) → ZMod q) :=
    fun v j => (-1 : ZMod q) ^ (j.val * k / 2 ^ m) * v j
  let permFn : (Fin (2 ^ m) → ZMod q) → (Fin (2 ^ m) → ZMod q) := fun w i => w (π.symm i)
  have hcomp : (galoisAutomorph (R := ZMod q) hd k hk ∘ Negacyclic.ofCoeffs) =
      Negacyclic.ofCoeffs ∘ permFn ∘ signFn := by
    funext v; ext i
    simp only [Function.comp_apply, Negacyclic.coeffs_ofCoeffs, permFn, signFn]
    have hcoeff := coeffs_galoisAutomorph hd hk hcop (Negacyclic.ofCoeffs v) (π.symm i)
    have hmk : (⟨((π.symm i).val * k) % (2 ^ m),
        Nat.mod_lt _ (Nat.pos_of_ne_zero hd)⟩ : Fin (2 ^ m)) = i := π.apply_symm_apply i
    simpa only [hmk, Negacyclic.coeffs_ofCoeffs] using hcoeff
  have hsign : (PMF.pi fun _ : Fin (2 ^ m) => μ).map signFn = PMF.pi fun _ : Fin (2 ^ m) => μ := by
    rw [← PMF.pi_map]; congr 1; funext j; exact pmf_map_sign_eq_self μ hμ _
  have hperm : (PMF.pi fun _ : Fin (2 ^ m) => μ).map permFn = PMF.pi fun _ : Fin (2 ^ m) => μ :=
    PMF.pi_map_comp_equiv μ π.symm
  rw [iidPolyLaw, PMF.map_comp, hcomp, ← PMF.map_comp, ← PMF.map_comp, hsign, hperm]

/-! ## Section 3: RLWE Sample Law, Hybrid Chain, and Single-Slot Shift -/

/-- Single RLWE sample law for secret `s` and noise distribution `χ`: draw uniform `a` and noise
`e ← χ`, and output `(a, a * s + e)`. -/
@[expose] noncomputable def rlweSampleLaw {d q : ℕ} [NeZero q]
    (χ : PMF (Negacyclic (ZMod q) d)) (s : Negacyclic (ZMod q) d) : PMF (RLWECt d q) := do
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
  let e ← χ
  return (a, a * s + e)

/-- Zero out CRT slots `≥ i`, keeping slots `< i` of `u`. -/
@[expose] def maskSlotsLT {d q : ℕ} (i : Fin (d + 1)) (u : Fin d → ZMod q) : Fin d → ZMod q :=
  fun j => if j.val < i.val then u j else 0

/-- Replace CRT slots `< i` of `v` by those of `u`, keeping slots `≥ i` of `v`. -/
@[expose] def replaceSlotsLT {d q : ℕ} (i : Fin (d + 1)) (v u : Fin d → ZMod q) :
    Fin d → ZMod q :=
  fun j => if j.val < i.val then u j else v j

/-- **LPR '10 Hybrid RLWE distribution** `rlweHybridLaw ζ hprim s χ i` (`i : Fin (2^m + 1)`):
draws `(a, e)` from `Uniform × χ` and replaces CRT slots `j < i` of `b = a * s + e` with
independent uniform `ZMod q` values. -/
@[expose] noncomputable def rlweHybridLaw {m q : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (s : Negacyclic (ZMod q) (2 ^ m)) (χ : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (i : Fin (2 ^ m + 1)) : PMF (RLWECt (2 ^ m) q) := do
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
  let e ← χ
  let u ← PMF.uniformOfFintype (Fin (2 ^ m) → ZMod q)
  let Φ := negacyclicCRTEquiv ζ hprim
  return (a, Φ.symm (replaceSlotsLT i (Φ (a * s + e)) u))

/-- Hybrid `0` is the exact real RLWE sample distribution `rlweSampleLaw χ s`. -/
theorem rlweHybridLaw_zero {m q : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (s : Negacyclic (ZMod q) (2 ^ m)) (χ : PMF (Negacyclic (ZMod q) (2 ^ m))) :
    rlweHybridLaw ζ hprim s χ 0 = rlweSampleLaw χ s := by
  have hrep : ∀ v u : Fin (2 ^ m) → ZMod q, replaceSlotsLT 0 v u = v := fun v u => by
    funext j; simp [replaceSlotsLT]
  simp only [rlweHybridLaw, rlweSampleLaw, hrep, RingEquiv.symm_apply_apply,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_const]

/-- Hybrid `d = 2 ^ m` is the exact uniform distribution on `RLWECt (2 ^ m) q`. -/
theorem rlweHybridLaw_last {m q : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (s : Negacyclic (ZMod q) (2 ^ m)) (χ : PMF (Negacyclic (ZMod q) (2 ^ m))) :
    rlweHybridLaw ζ hprim s χ (Fin.last (2 ^ m)) = PMF.uniformOfFintype (RLWECt (2 ^ m) q) := by
  have hrep : ∀ v u : Fin (2 ^ m) → ZMod q, replaceSlotsLT (Fin.last (2 ^ m)) v u = u := by
    intro v u; funext j; simp [replaceSlotsLT, j.isLt]
  simp only [rlweHybridLaw, hrep, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_const]
  rw [← PMF.uniformOfFintype_prod]
  refine congrArg _ (funext fun a => ?_)
  have hmap := PMF.uniformOfFintype_bind_bijective (negacyclicCRTEquiv ζ hprim).symm.bijective
    (k := fun b => PMF.pure (a, b))
    (k' := fun u => PMF.pure (a, (negacyclicCRTEquiv ζ hprim).symm u)) (fun _ => rfl)
  simpa only [PMF.map, Function.comp_def] using hmap

/-- Additive mask form of `rlweHybridLaw`: replacing slots `< i` by uniform values has the exact
same law as adding an independent uniform mask supported on slots `< i`. -/
theorem rlweHybridLaw_eq_add_mask {m q : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (s : Negacyclic (ZMod q) (2 ^ m)) (χ : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (i : Fin (2 ^ m + 1)) :
    rlweHybridLaw ζ hprim s χ i =
      (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
        χ.bind fun e =>
          (PMF.uniformOfFintype (Fin (2 ^ m) → ZMod q)).bind fun u =>
            PMF.pure (a, a * s + e + (negacyclicCRTEquiv ζ hprim).symm (maskSlotsLT i u)) := by
  simp only [rlweHybridLaw, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine congrArg _ (funext fun a => congrArg _ (funext fun e => ?_))
  let v := negacyclicCRTEquiv ζ hprim (a * s + e)
  let shiftU : (Fin (2 ^ m) → ZMod q) ≃ (Fin (2 ^ m) → ZMod q) :=
    { toFun := fun u j => if j.val < i.val then v j + u j else u j
      invFun := fun w j => if j.val < i.val then w j - v j else w j
      left_inv := fun u => by funext j; dsimp; split_ifs <;> ring
      right_inv := fun w => by funext j; dsimp; split_ifs <;> ring }
  rw [← PMF.uniformOfFintype_bind_equiv shiftU]
  refine congrArg _ (funext fun u => congrArg (fun b => PMF.pure (a, b)) ?_)
  apply (negacyclicCRTEquiv ζ hprim).injective
  rw [RingEquiv.apply_symm_apply]
  conv_rhs => rw [map_add, RingEquiv.apply_symm_apply]
  funext j
  simp only [replaceSlotsLT, shiftU, Equiv.coe_fn_mk, Pi.add_apply, maskSlotsLT, v]
  split_ifs <;> ring

/-- Deterministic LPR '10 single-slot shift `(a, b) ↦ (a + r_i, b + g • r_i + u_{<i})`, where
`r_i` is `r` on CRT slot `i` and `0` elsewhere, and `u_{<i}` is supported on CRT slots `< i`. -/
@[expose] def rlweSlotShiftDet {m q : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (i : Fin (2 ^ m)) (g : ZMod q) (r : ZMod q) (u : Fin (2 ^ m) → ZMod q)
    (ct : RLWECt (2 ^ m) q) : RLWECt (2 ^ m) q :=
  let Φ := negacyclicCRTEquiv ζ hprim
  let r_i := Φ.symm (Pi.single i r)
  (ct.1 + r_i, ct.2 + g • r_i + Φ.symm (maskSlotsLT i.castSucc u))

/-- Randomized LPR '10 single-slot shift sampling fresh uniform `r : ZMod q` and `u`. -/
@[expose] noncomputable def rlweSlotShift {m q : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (i : Fin (2 ^ m)) (g : ZMod q) (ct : RLWECt (2 ^ m) q) : ProbComp (RLWECt (2 ^ m) q) := do
  let r ← ProbComp.uniform (ZMod q)
  let u ← ProbComp.uniform (Fin (2 ^ m) → ZMod q)
  return rlweSlotShiftDet ζ hprim i g r u ct

private theorem rlweSlotShiftDet_phase {m q : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (s a e : Negacyclic (ZMod q) (2 ^ m)) (i : Fin (2 ^ m))
    (g r : ZMod q) (u : Fin (2 ^ m) → ZMod q) :
    let Φ := negacyclicCRTEquiv ζ hprim
    let r_i := Φ.symm (Pi.single i r)
    (rlweSlotShiftDet ζ hprim i g r u (a, a * s + e)).2 =
      (a + r_i) * s + e + Φ.symm (Pi.single i ((g - Φ s i) * r) + maskSlotsLT i.castSucc u) := by
  intro Φ r_i
  simp only [rlweSlotShiftDet, map_add]
  have hdiff : g • r_i - r_i * s = Φ.symm (Pi.single i ((g - Φ s i) * r)) := by
    apply Φ.injective
    rw [map_sub, negacyclicCRTEquiv_smul, map_mul, RingEquiv.apply_symm_apply,
      RingEquiv.apply_symm_apply]
    funext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.single_apply]
    split_ifs with hj
    · subst hj; ring
    · ring
  linear_combination hdiff

private theorem single_add_maskSlotsLT_eq_update {d q : ℕ} (i : Fin d) (c : ZMod q)
    (u : Fin d → ZMod q) :
    Pi.single i c + maskSlotsLT i.castSucc u = maskSlotsLT i.succ (Function.update u i c) := by
  funext j
  simp only [Pi.add_apply, Pi.single_apply, maskSlotsLT, Fin.val_castSucc, Fin.val_succ,
    Function.update_apply]
  by_cases hji : j = i
  · subst hji; simp
  · have hval_ne : j.val ≠ i.val := fun h => hji (Fin.ext h)
    by_cases hlt : j.val < i.val
    · have hlt' : j.val < i.val + 1 := by omega
      simp [hji, hlt, hlt']
    · have hnot : ¬ j.val < i.val + 1 := by omega
      simp [hji, hlt, hnot]

private theorem rlweSampleLaw_bind_shift_gen {d q : ℕ} [NeZero q]
    (χ : PMF (Negacyclic (ZMod q) d)) (s : Negacyclic (ZMod q) d)
    (f : RLWECt d q → ZMod q → (Fin d → ZMod q) → RLWECt d q)
    (r_poly : ZMod q → Negacyclic (ZMod q) d)
    (err_poly : ZMod q → (Fin d → ZMod q) → Negacyclic (ZMod q) d)
    (hf : ∀ a e r u, f (a, a * s + e) r u =
      (a + r_poly r, (a + r_poly r) * s + e + err_poly r u)) :
    ((rlweSampleLaw χ s).bind fun ct =>
      (PMF.uniformOfFintype (ZMod q)).bind fun r =>
        (PMF.uniformOfFintype (Fin d → ZMod q)).bind fun u => PMF.pure (f ct r u)) =
    (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
      χ.bind fun e => (PMF.uniformOfFintype (ZMod q)).bind fun r =>
        (PMF.uniformOfFintype (Fin d → ZMod q)).bind fun u =>
          PMF.pure (a, a * s + e + err_poly r u) := by
  let k (r : ZMod q) (a : Negacyclic (ZMod q) d) :=
    χ.bind fun e => (PMF.uniformOfFintype (Fin d → ZMod q)).bind fun u =>
      PMF.pure (a, a * s + e + err_poly r u)
  simp only [rlweSampleLaw, pmf_norm]
  have h1 (a : Negacyclic (ZMod q) d) :
      (χ.bind fun e => (PMF.uniformOfFintype (ZMod q)).bind fun r =>
        (PMF.uniformOfFintype (Fin d → ZMod q)).bind fun u => PMF.pure (f (a, a * s + e) r u)) =
      (PMF.uniformOfFintype (ZMod q)).bind fun r => k r (a + r_poly r) := by
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun r => congrArg _ (funext fun e => congrArg _ (funext fun u => ?_)))
    rw [hf]
  simp_rw [h1]
  rw [PMF.bind_comm]
  have hreparam (r : ZMod q) :
      ((PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a => k r (a + r_poly r)) =
      (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind (k r) :=
    PMF.uniformOfFintype_bind_equiv (Equiv.addRight (r_poly r)) (k r)
  simp_rw [hreparam]
  rw [PMF.bind_comm]
  exact congrArg _ (funext fun _ => PMF.bind_comm _ _ _)

private theorem slot_shift_reparam {m q : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (s : Negacyclic (ZMod q) (2 ^ m)) (χ : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (i : Fin (2 ^ m)) (g : ZMod q) :
    (rlweSampleLaw χ s).bind (fun ct => ProbComp.eval (rlweSlotShift ζ hprim i g ct)) =
      (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
        χ.bind fun e => (PMF.uniformOfFintype (ZMod q)).bind fun r =>
          (PMF.uniformOfFintype (Fin (2 ^ m) → ZMod q)).bind fun u =>
            PMF.pure (a, a * s + e + (negacyclicCRTEquiv ζ hprim).symm
              (Pi.single i ((g - negacyclicCRTEquiv ζ hprim s i) * r) +
                maskSlotsLT i.castSucc u)) := by
  have heval (ct : RLWECt (2 ^ m) q) :
      ProbComp.eval (rlweSlotShift ζ hprim i g ct) =
        (PMF.uniformOfFintype (ZMod q)).bind fun r =>
          (PMF.uniformOfFintype (Fin (2 ^ m) → ZMod q)).bind fun u =>
            PMF.pure (rlweSlotShiftDet ζ hprim i g r u ct) := by
    simp only [rlweSlotShift, ProbComp.eval_uniform, pmf_norm]
  simp_rw [heval]
  set r_poly := fun r : ZMod q => (negacyclicCRTEquiv ζ hprim).symm (Pi.single i r)
  set err_poly := fun (r : ZMod q) (u : Fin (2 ^ m) → ZMod q) =>
    (negacyclicCRTEquiv ζ hprim).symm
      (Pi.single i ((g - negacyclicCRTEquiv ζ hprim s i) * r) + maskSlotsLT i.castSucc u)
  exact rlweSampleLaw_bind_shift_gen χ s (fun ct r u => rlweSlotShiftDet ζ hprim i g r u ct)
    r_poly err_poly (fun a e r u => Prod.ext rfl (rlweSlotShiftDet_phase ζ hprim s a e i g r u))

/-- **LPR '10 single-slot shift identity**: shifting an `RLWE(s)` sample by
`(r_i, g • r_i + u_{<i})` yields **exact** hybrid `i` when `g = (negacyclicCRTEquiv ζ hprim s) i`
and **exact** hybrid `i + 1` when `g ≠ (negacyclicCRTEquiv ζ hprim s) i`. -/
theorem slot_shift_real_and_hybrid {m q : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (s : Negacyclic (ZMod q) (2 ^ m)) (χ : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (i : Fin (2 ^ m)) (g : ZMod q) :
    (rlweSampleLaw χ s).bind (fun ct => ProbComp.eval (rlweSlotShift ζ hprim i g ct)) =
      if g = negacyclicCRTEquiv ζ hprim s i then rlweHybridLaw ζ hprim s χ i.castSucc
      else rlweHybridLaw ζ hprim s χ i.succ := by
  rw [slot_shift_reparam ζ hprim s χ i g]
  split_ifs with hg
  · rw [rlweHybridLaw_eq_add_mask]
    simp only [hg, sub_self, zero_mul, Pi.single_zero, zero_add, PMF.bind_const]
  · rw [rlweHybridLaw_eq_add_mask]
    refine congrArg _ (funext fun a => congrArg _ (funext fun e => ?_))
    have hc : g - negacyclicCRTEquiv ζ hprim s i ≠ 0 := sub_ne_zero.mpr hg
    let mulC : ZMod q ≃ ZMod q :=
      { toFun := fun r => (g - negacyclicCRTEquiv ζ hprim s i) * r
        invFun := fun r => (g - negacyclicCRTEquiv ζ hprim s i)⁻¹ * r
        left_inv := fun r => by field_simp [hc]
        right_inv := fun r => by field_simp [hc] }
    let body (c : ZMod q) := (PMF.uniformOfFintype (Fin (2 ^ m) → ZMod q)).bind fun u =>
      PMF.pure (a, a * s + e +
        (negacyclicCRTEquiv ζ hprim).symm (maskSlotsLT i.succ (Function.update u i c)))
    simp_rw [single_add_maskSlotsLT_eq_update]
    change (PMF.uniformOfFintype (ZMod q)).bind (fun r => body (mulC r)) = _
    rw [PMF.uniformOfFintype_bind_equiv mulC body]
    exact (PMF.bind_uniformOfFintype_update i fun u =>
      PMF.pure (a, a * s + e + (negacyclicCRTEquiv ζ hprim).symm (maskSlotsLT i.succ u))).symm

/-- Apply Galois automorphism `τ_k` componentwise to an RLWE sample `(a, b)`. -/
@[expose] def rlweGaloisMap (m : ℕ) {q : ℕ} (k : ℕ) (hk : Odd k) (ct : RLWECt (2 ^ m) q) :
    RLWECt (2 ^ m) q :=
  (galoisAutomorph (two_pow_ne_zero m) k hk ct.1, galoisAutomorph (two_pow_ne_zero m) k hk ct.2)

/-- Applying `τ_k` to an RLWE sample with Galois-invariant noise maps secret `s` to `τ_k(s)`. -/
theorem rlweSampleLaw_map_galois {m q : ℕ} [NeZero q]
    {χ : PMF (Negacyclic (ZMod q) (2 ^ m))} (hχ : IsGaloisInvariant χ)
    (k : ℕ) (hk : Odd k) (s : Negacyclic (ZMod q) (2 ^ m)) :
    (rlweSampleLaw χ s).map (rlweGaloisMap m k hk) =
      rlweSampleLaw χ (galoisAutomorph (two_pow_ne_zero m) k hk s) := by
  let τ := galoisAutomorph (R := ZMod q) (two_pow_ne_zero m) k hk
  simp only [rlweSampleLaw, rlweGaloisMap, map_add, map_mul, pmf_norm]
  rw [PMF.uniformOfFintype_bind_bijective (galoisAutomorph_bijective m k hk)
    (k := fun a => χ.bind fun e => PMF.pure (a, a * τ s + τ e)) (fun _ => rfl)]
  refine congrArg _ (funext fun a => ?_)
  have he : χ.bind (fun e => PMF.pure (a, a * τ s + τ e)) =
      (χ.map τ).bind (fun e => PMF.pure (a, a * τ s + e)) := by simp only [pmf_norm]
  rw [he, hχ k hk]

/-- Re-randomize an RLWE sample's secret from `s` to `s + s'` via `(a, b) ↦ (a, b + a * s')`. -/
@[expose] def rlweRerandomize {d q : ℕ} (s' : Negacyclic (ZMod q) d) (ct : RLWECt d q) :
    RLWECt d q :=
  (ct.1, ct.2 + ct.1 * s')

/-- Secret re-randomization maps `RLWE(s)` to `RLWE(s + s')`. -/
theorem rlweSampleLaw_map_rerandomize {d q : ℕ} [NeZero q]
    (χ : PMF (Negacyclic (ZMod q) d)) (s s' : Negacyclic (ZMod q) d) :
    (rlweSampleLaw χ s).map (rlweRerandomize s') = rlweSampleLaw χ (s + s') := by
  simp only [rlweSampleLaw, rlweRerandomize, pmf_norm]
  refine congrArg _ (funext fun a => congrArg _ (funext fun e => ?_))
  congr 1; congr 1; ring

/-! ## Section 4: `m`-Sample RLWE Games, Module-LWE Bridge, Hybrid Gap, and Single-Trial Law -/

/-- `n_samp` independent RLWE samples for fixed secret `s` and noise law `χ`. -/
@[expose] noncomputable def rlweBatchLaw {d q : ℕ} [NeZero q] (n_samp : ℕ)
    (χ : PMF (Negacyclic (ZMod q) d)) (s : Negacyclic (ZMod q) d) :
    PMF (Fin n_samp → RLWECt d q) :=
  PMF.pi fun _ : Fin n_samp => rlweSampleLaw χ s

/-- Real decision-RLWE batch law: draw uniform secret `s` and `n_samp` independent RLWE samples. -/
@[expose] noncomputable def rlweRealBatchLaw {d q : ℕ} [NeZero q] (n_samp : ℕ)
    (χ : PMF (Negacyclic (ZMod q) d)) : PMF (Fin n_samp → RLWECt d q) :=
  (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind (rlweBatchLaw n_samp χ)

/-- Uniform decision-RLWE batch law: `n_samp` independent uniform pairs in `RLWECt d q`. -/
@[expose] noncomputable def rlweUniformBatchLaw {d q : ℕ} [NeZero q] (n_samp : ℕ) :
    PMF (Fin n_samp → RLWECt d q) :=
  PMF.uniformOfFintype (Fin n_samp → RLWECt d q)

/-- `n_samp`-sample hybrid batch law `H_i` (`i : Fin (2^m + 1)`) averaged over uniform `s`. -/
@[expose] noncomputable def rlweHybridBatchLaw {m q : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (χ : PMF (Negacyclic (ZMod q) (2 ^ m))) (n_samp : ℕ)
    (i : Fin (2 ^ m + 1)) : PMF (Fin n_samp → RLWECt (2 ^ m) q) :=
  (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun s =>
    PMF.pi fun _ : Fin n_samp => rlweHybridLaw ζ hprim s χ i

theorem rlweHybridBatchLaw_zero {m q : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (χ : PMF (Negacyclic (ZMod q) (2 ^ m))) (n_samp : ℕ) :
    rlweHybridBatchLaw ζ hprim χ n_samp 0 = rlweRealBatchLaw n_samp χ := by
  simp only [rlweHybridBatchLaw, rlweRealBatchLaw, rlweHybridLaw_zero]; rfl

theorem rlweHybridBatchLaw_last {m q : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (χ : PMF (Negacyclic (ZMod q) (2 ^ m))) (n_samp : ℕ) :
    rlweHybridBatchLaw ζ hprim χ n_samp (Fin.last (2 ^ m)) = rlweUniformBatchLaw n_samp := by
  simp only [rlweHybridBatchLaw, rlweUniformBatchLaw, rlweHybridLaw_last, PMF.pi_uniformOfFintype,
    PMF.bind_const]

/-- Decision-RLWE distinguishing advantage of `D` on `n_samp` samples with noise law `χ`. -/
@[expose] noncomputable def rlweDecisionAdvantage {d q : ℕ} [NeZero q] (n_samp : ℕ)
    (χ : PMF (Negacyclic (ZMod q) d)) (D : (Fin n_samp → RLWECt d q) → ProbComp Bool) : ℝ≥0 :=
  Cslib.Crypto.Game.advantage
    ((rlweRealBatchLaw n_samp χ).bind fun B => ProbComp.eval (D B))
    ((rlweUniformBatchLaw n_samp).bind fun B => ProbComp.eval (D B))

/-- Canonical equivalence between rank-1 Module-LWE pairs `(A, b)` and `n_samp`-sample RLWE
batches over `Negacyclic (ZMod q) d`. -/
@[expose] def rlweBatchEquivModuleLWE {d q n_samp : ℕ} :
    (Matrix (Fin n_samp) (Fin 1) (Fin d → ZMod q) × (Fin n_samp → Fin d → ZMod q)) ≃
      (Fin n_samp → RLWECt d q) where
  toFun p t := (Negacyclic.ofCoeffs (p.1 t 0), Negacyclic.ofCoeffs (p.2 t))
  invFun B := (fun t _ => (B t).1.coeffs, fun t => (B t).2.coeffs)
  left_inv p := by rcases p with ⟨A, b⟩; refine Prod.ext ?_ rfl; funext t c; fin_cases c; rfl
  right_inv _ := by funext t; rfl

private theorem rlweBatchLaw_eq_bind {d q n_samp : ℕ} [NeZero q]
    (χ : PMF (Negacyclic (ZMod q) d)) (s : Negacyclic (ZMod q) d) :
    rlweBatchLaw n_samp χ s =
      (PMF.uniformOfFintype (Fin n_samp → Negacyclic (ZMod q) d)).bind fun a =>
        (PMF.pi fun _ : Fin n_samp => χ).bind fun e => PMF.pure fun t => (a t, a t * s + e t) := by
  simp only [rlweBatchLaw, rlweSampleLaw, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.pi_bind, PMF.pi_uniformOfFintype]
  refine congrArg _ (funext fun a => congrArg _ (funext fun e => ?_))
  ext B
  simp only [PMF.pi_apply, PMF.pure_apply]
  by_cases hB : B = fun t => (a t, a t * s + e t)
  · subst hB; simp
  · obtain ⟨t, ht⟩ : ∃ t, B t ≠ (a t, a t * s + e t) := by simpa [funext_iff] using hB
    rw [ite_eq_right hB]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)

/-- **Rank-1 Module-LWE bridge**: `rlweDecisionAdvantage` coincides identically with
`Cslib.Crypto.ModuleLWE.advantage` at module rank `1`, uniform secret, and i.i.d. error law
`χ.map Negacyclic.coeffs`. -/
theorem rlweDecisionAdvantage_eq_moduleLWE {d q n_samp : ℕ} [NeZero q]
    (χ : PMF (Negacyclic (ZMod q) d)) (D : (Fin n_samp → RLWECt d q) → ProbComp Bool) :
    rlweDecisionAdvantage n_samp χ D =
      Cslib.Crypto.ModuleLWE.advantage (PMF.uniformOfFintype (Fin 1 → Fin d → ZMod q))
        (PMF.pi fun _ : Fin n_samp => χ.map Negacyclic.coeffs)
        (fun A b => D (rlweBatchEquivModuleLWE (A, b))) := by
  let eS : Negacyclic (ZMod q) d ≃ (Fin 1 → Fin d → ZMod q) :=
    Negacyclic.coeffsEquiv.trans (Equiv.funUnique (Fin 1) (Fin d → ZMod q)).symm
  let eA : (Fin n_samp → Negacyclic (ZMod q) d) ≃
      Matrix (Fin n_samp) (Fin 1) (Fin d → ZMod q) :=
    (Equiv.piCongrRight fun _ => Negacyclic.coeffsEquiv).trans
      (Equiv.piCongrRight fun _ => (Equiv.funUnique (Fin 1) (Fin d → ZMod q)).symm)
  have hreal : (rlweRealBatchLaw n_samp χ).bind (fun B => ProbComp.eval (D B)) =
      Cslib.Crypto.ModuleLWE.realGame (PMF.uniformOfFintype (Fin 1 → Fin d → ZMod q))
        (PMF.pi fun _ : Fin n_samp => χ.map Negacyclic.coeffs)
        (fun A b => D (rlweBatchEquivModuleLWE (A, b))) := by
    rw [Cslib.Crypto.ModuleLWE.realGame, rlweRealBatchLaw, PMF.bind_bind]
    simp_rw [rlweBatchLaw_eq_bind, Cslib.Crypto.ModuleLWE.eval_realExperiment,
      PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.pure_bind]
    refine PMF.uniformOfFintype_bind_bijective eS.bijective fun s => ?_
    rw [PMF.pi_map, PMF.bind_map, PMF.bind_comm]
    refine congrArg _ (funext fun e => PMF.uniformOfFintype_bind_bijective eA.bijective fun a => ?_)
    congr 1; congr 1; funext t; refine Prod.ext rfl ?_
    have hmod := congrFun (Cslib.Crypto.ModuleLWE.ofCoeffs_comp_sample (eA a) (eS s)
      (fun l => (e l).coeffs)) t
    have ha_t : eA a t 0 = (a t).coeffs := rfl
    have hs_0 : eS s 0 = s.coeffs := rfl
    simpa only [Function.comp_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.map_apply,
      ha_t, hs_0, Negacyclic.ofCoeffs_coeffs, Pi.add_apply, rlweBatchEquivModuleLWE,
      Equiv.coe_fn_mk] using hmod.symm
  have hunif : (rlweUniformBatchLaw n_samp).bind (fun B => ProbComp.eval (D B)) =
      Cslib.Crypto.ModuleLWE.randomGame (fun A b => D (rlweBatchEquivModuleLWE (A, b))) := by
    rw [Cslib.Crypto.ModuleLWE.randomGame_eq, rlweUniformBatchLaw]
    exact (PMF.uniformOfFintype_bind_bijective rlweBatchEquivModuleLWE.bijective fun _ => rfl).symm
  rw [rlweDecisionAdvantage, Cslib.Crypto.ModuleLWE.advantage, hreal, hunif]

/-- Optionally negate a Boolean-output distinguisher `D` according to `flip : Bool`. -/
@[expose] def orientDistinguisher {α : Type} (flip : Bool) (D : α → ProbComp Bool) :
    α → ProbComp Bool :=
  if flip then fun x => (!·) <$> D x else D

private theorem toReal_orientDistinguisher {α : Type} (μ : PMF α) (flip : Bool)
    (D : α → ProbComp Bool) :
    ((μ.bind fun x => ProbComp.eval (orientDistinguisher flip D x)) true).toReal =
      if flip then 1 - ((μ.bind fun x => ProbComp.eval (D x)) true).toReal
      else ((μ.bind fun x => ProbComp.eval (D x)) true).toReal := by
  cases flip with
  | false => rfl
  | true =>
    have hmap : (μ.bind fun x => ProbComp.eval ((!·) <$> D x)) =
        (μ.bind fun x => ProbComp.eval (D x)).map (!·) := by simp only [pmf_norm]
    have hfalse : ((μ.bind fun x => ProbComp.eval (D x)).map (!·)) true =
        (μ.bind fun x => ProbComp.eval (D x)) false := by rw [PMF.map_apply, tsum_bool]; simp
    simp only [orientDistinguisher, ↓reduceIte, hmap, hfalse, PMF.toReal_false_eq_one_sub]

private theorem exists_ge_div_of_le_sum {d : ℕ} (hd : 0 < d) (f : Fin d → ℝ) {ε : ℝ}
    (hsum : ε ≤ ∑ i : Fin d, f i) : ∃ i₀ : Fin d, ε / (d : ℝ) ≤ f i₀ := by
  by_contra hall
  push Not at hall
  have hlt : (∑ i : Fin d, f i) < ∑ _i : Fin d, ε / (d : ℝ) :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun i _ => hall i)
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  have hcard : (∑ _i : Fin d, ε / (d : ℝ)) = ε := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hd_ne]
  linarith

/-- **Hybrid gap lemma**: any `n_samp`-sample distinguisher `D` with advantage `≥ ε` has an adjacent
hybrid index `i₀ : Fin (2 ^ m)` and orientation `flip : Bool` such that `orientDistinguisher flip D`
has signed acceptance gap at least `ε / 2 ^ m` between `H_{i₀}` and `H_{i₀ + 1}`. -/
theorem exists_rlweHybrid_gap {m q n_samp : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (χ : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (D : (Fin n_samp → RLWECt (2 ^ m) q) → ProbComp Bool)
    {ε : ℝ} (hε : ε ≤ (rlweDecisionAdvantage n_samp χ D : ℝ)) :
    ∃ (i₀ : Fin (2 ^ m)) (flip : Bool),
      let D' := orientDistinguisher flip D
      ε / (2 ^ m : ℝ) ≤
        ((rlweHybridBatchLaw ζ hprim χ n_samp i₀.castSucc).bind
            (fun B => ProbComp.eval (D' B)) true).toReal -
          ((rlweHybridBatchLaw ζ hprim χ n_samp i₀.succ).bind
            (fun B => ProbComp.eval (D' B)) true).toReal := by
  let H : ℕ → Cslib.Crypto.Game := fun k =>
    if h : k ≤ 2 ^ m then
      (rlweHybridBatchLaw ζ hprim χ n_samp ⟨k, by omega⟩).bind fun B => ProbComp.eval (D B)
    else PMF.pure false
  have hH0 : H 0 = (rlweRealBatchLaw n_samp χ).bind fun B => ProbComp.eval (D B) := by
    simp only [H, Nat.zero_le, ↓reduceDIte]
    change (rlweHybridBatchLaw ζ hprim χ n_samp 0).bind _ = _; rw [rlweHybridBatchLaw_zero]
  have hHd : H (2 ^ m) = (rlweUniformBatchLaw n_samp).bind fun B => ProbComp.eval (D B) := by
    simp only [H, le_refl, ↓reduceDIte]
    change (rlweHybridBatchLaw ζ hprim χ n_samp (Fin.last (2 ^ m))).bind _ = _
    rw [rlweHybridBatchLaw_last]
  have hsum : ε ≤ ∑ i : Fin (2 ^ m),
      (Cslib.Crypto.Game.advantage (H i.val) (H (i.val + 1)) : ℝ) := by
    have htri := Cslib.Crypto.Game.advantage_hybrid_le_sum H (2 ^ m)
    rw [hH0, hHd] at htri
    have htriR : (rlweDecisionAdvantage n_samp χ D : ℝ) ≤
        ∑ i ∈ Finset.range (2 ^ m), (Cslib.Crypto.Game.advantage (H i) (H (i + 1)) : ℝ) := by
      exact_mod_cast htri
    rw [← Fin.sum_univ_eq_sum_range] at htriR
    exact hε.trans htriR
  obtain ⟨i₀, hi₀⟩ := exists_ge_div_of_le_sum (Nat.pos_of_ne_zero (two_pow_ne_zero m)) _ hsum
  have hHi₀ : H i₀.val = (rlweHybridBatchLaw ζ hprim χ n_samp i₀.castSucc).bind
      fun B => ProbComp.eval (D B) := by simp only [H, i₀.isLt.le, ↓reduceDIte]; rfl
  have hHi₀' : H (i₀.val + 1) = (rlweHybridBatchLaw ζ hprim χ n_samp i₀.succ).bind
      fun B => ProbComp.eval (D B) := by simp only [H, Nat.succ_le_of_lt i₀.isLt, ↓reduceDIte]; rfl
  rw [hHi₀, hHi₀', Cslib.Crypto.Game.coe_advantage, Cslib.Crypto.Game.coe_succProbability,
    Cslib.Crypto.Game.coe_succProbability, Nat.cast_pow, Nat.cast_ofNat] at hi₀
  set p0 := ((rlweHybridBatchLaw ζ hprim χ n_samp i₀.castSucc).bind
    (fun B => ProbComp.eval (D B)) true).toReal
  set p1 := ((rlweHybridBatchLaw ζ hprim χ n_samp i₀.succ).bind
    (fun B => ProbComp.eval (D B)) true).toReal
  by_cases hdir : p1 ≤ p0
  · refine ⟨i₀, false, ?_⟩
    simpa only [toReal_orientDistinguisher, Bool.false_eq_true, ↓reduceIte,
      abs_of_nonneg (sub_nonneg.mpr hdir)] using hi₀
  · refine ⟨i₀, true, ?_⟩
    simp only [toReal_orientDistinguisher, ↓reduceIte]
    rw [abs_of_neg (sub_neg.mpr (not_le.mp hdir))] at hi₀; linarith

/-- One LPR '10 trial testing guess `g` for CRT slot `j` via Galois transport `τ_k` to slot `i₀`,
secret re-randomization `s'`, and per-sample hybrid slot shift. -/
@[expose] noncomputable def rlweS2DTrial {m q n_samp : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (D' : (Fin n_samp → RLWECt (2 ^ m) q) → ProbComp Bool)
    (i₀ : Fin (2 ^ m)) (k : ℕ) (hk : Odd k) (g : ZMod q)
    (B : Fin n_samp → RLWECt (2 ^ m) q) : ProbComp Bool := do
  let s' ← ProbComp.uniform (Negacyclic (ZMod q) (2 ^ m))
  let g' := g + negacyclicCRTEquiv ζ hprim s' i₀
  let B' ← ProbComp.sampleEach fun t : Fin n_samp =>
    rlweSlotShift ζ hprim i₀ g' (rlweRerandomize s' (rlweGaloisMap m k hk (B t)))
  D' B'

private theorem rlweSampleLaw_bind_trial_single {m q : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    {χ : PMF (Negacyclic (ZMod q) (2 ^ m))} (hχ : IsGaloisInvariant χ)
    (i₀ j : Fin (2 ^ m)) (k : ℕ) (hk : Odd k) (hperm : slotPerm (2 ^ m) k hk i₀ = j)
    (s s' : Negacyclic (ZMod q) (2 ^ m)) (g : ZMod q) :
    (rlweSampleLaw χ s).bind
        (fun ct => ProbComp.eval (rlweSlotShift ζ hprim i₀
          (g + negacyclicCRTEquiv ζ hprim s' i₀)
          (rlweRerandomize s' (rlweGaloisMap m k hk ct)))) =
      if g = negacyclicCRTEquiv ζ hprim s j then
        rlweHybridLaw ζ hprim (galoisAutomorph (two_pow_ne_zero m) k hk s + s') χ i₀.castSucc
      else
        rlweHybridLaw ζ hprim (galoisAutomorph (two_pow_ne_zero m) k hk s + s') χ i₀.succ := by
  let τs := galoisAutomorph (two_pow_ne_zero m) k hk s
  have hslot : (g + negacyclicCRTEquiv ζ hprim s' i₀ = negacyclicCRTEquiv ζ hprim (τs + s') i₀) ↔
      (g = negacyclicCRTEquiv ζ hprim s j) := by
    have hτs : negacyclicCRTEquiv ζ hprim τs i₀ = negacyclicCRTEquiv ζ hprim s j := by
      rw [← hperm]; exact negacyclicCRTEquiv_galoisAutomorph ζ hprim k hk s i₀
    rw [map_add, Pi.add_apply, hτs]; exact add_right_cancel_iff
  have hmap : (rlweSampleLaw χ s).map (rlweRerandomize s' ∘ rlweGaloisMap m k hk) =
      rlweSampleLaw χ (τs + s') := by
    rw [← PMF.map_comp, rlweSampleLaw_map_galois hχ k hk s, rlweSampleLaw_map_rerandomize]
  change (rlweSampleLaw χ s).bind
      ((fun ct => ProbComp.eval (rlweSlotShift ζ hprim i₀
        (g + negacyclicCRTEquiv ζ hprim s' i₀) ct)) ∘
        (rlweRerandomize s' ∘ rlweGaloisMap m k hk)) = _
  rw [← PMF.bind_map, hmap,
    slot_shift_real_and_hybrid ζ hprim (τs + s') χ i₀ (g + negacyclicCRTEquiv ζ hprim s' i₀)]
  simp only [hslot]; rfl

/-- Exact trial law: when `χ` is Galois-invariant and `slotPerm (2 ^ m) k hk i₀ = j`, running
`rlweS2DTrial` on a fresh `n_samp`-sample batch from `RLWE(s)` yields `D'` on hybrid `i₀` if
`g = (negacyclicCRTEquiv ζ hprim s) j` and on hybrid `i₀ + 1` otherwise. -/
theorem rlweBatchLaw_bind_trial {m q n_samp : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    {χ : PMF (Negacyclic (ZMod q) (2 ^ m))} (hχ : IsGaloisInvariant χ)
    (D' : (Fin n_samp → RLWECt (2 ^ m) q) → ProbComp Bool)
    (i₀ j : Fin (2 ^ m)) (k : ℕ) (hk : Odd k) (hperm : slotPerm (2 ^ m) k hk i₀ = j)
    (s : Negacyclic (ZMod q) (2 ^ m)) (g : ZMod q) :
    (rlweBatchLaw n_samp χ s).bind
        (fun B => ProbComp.eval (rlweS2DTrial ζ hprim D' i₀ k hk g B)) =
      if g = negacyclicCRTEquiv ζ hprim s j then
        (rlweHybridBatchLaw ζ hprim χ n_samp i₀.castSucc).bind (fun B => ProbComp.eval (D' B))
      else
        (rlweHybridBatchLaw ζ hprim χ n_samp i₀.succ).bind (fun B => ProbComp.eval (D' B)) := by
  let τs := galoisAutomorph (two_pow_ne_zero m) k hk s
  let step (s' : Negacyclic (ZMod q) (2 ^ m)) (ct : RLWECt (2 ^ m) q) :=
    ProbComp.eval (rlweSlotShift ζ hprim i₀ (g + negacyclicCRTEquiv ζ hprim s' i₀)
      (rlweRerandomize s' (rlweGaloisMap m k hk ct)))
  have hswap :
      (rlweBatchLaw n_samp χ s).bind
          (fun B => ProbComp.eval (rlweS2DTrial ζ hprim D' i₀ k hk g B)) =
      (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun s' =>
        ((rlweBatchLaw n_samp χ s).bind fun B => PMF.pi fun t : Fin n_samp => step s' (B t)).bind
          fun B' => ProbComp.eval (D' B') := by
    simp only [rlweS2DTrial, ProbComp.eval_sampleEach, ProbComp.eval_uniform, pmf_norm, step]
    rw [PMF.bind_comm]
  have hpi (s' : Negacyclic (ZMod q) (2 ^ m)) :
      (rlweBatchLaw n_samp χ s).bind (fun B => PMF.pi fun t : Fin n_samp => step s' (B t)) =
      PMF.pi fun _ : Fin n_samp =>
        if g = negacyclicCRTEquiv ζ hprim s j then rlweHybridLaw ζ hprim (τs + s') χ i₀.castSucc
        else rlweHybridLaw ζ hprim (τs + s') χ i₀.succ := by
    simpa only [rlweBatchLaw, step,
      rlweSampleLaw_bind_trial_single ζ hprim hχ i₀ j k hk hperm s s' g] using
      (PMF.pi_bind (fun _ : Fin n_samp => rlweSampleLaw χ s) (fun _ ct => step s' ct)).symm
  rw [hswap]
  simp_rw [hpi]
  split_ifs with hg
  · rw [rlweHybridBatchLaw, PMF.bind_bind]
    exact PMF.uniformOfFintype_bind_equiv (Equiv.addLeft τs)
      (fun s0 => (PMF.pi fun _ : Fin n_samp => rlweHybridLaw ζ hprim s0 χ i₀.castSucc).bind
        fun B' => ProbComp.eval (D' B'))
  · rw [rlweHybridBatchLaw, PMF.bind_bind]
    exact PMF.uniformOfFintype_bind_equiv (Equiv.addLeft τs)
      (fun s0 => (PMF.pi fun _ : Fin n_samp => rlweHybridLaw ζ hprim s0 χ i₀.succ).bind
        fun B' => ProbComp.eval (D' B'))

/-! ## Section 5: Multi-Trial Solver and Main Search-to-Decision Theorem -/

/-- Total number of RLWE samples used by `rlweS2DSolver`: `N` blocks of `n_samp` samples for each
of the `d * q` slot-guess estimators `(j, g) : Fin d × ZMod q`. -/
@[expose] def rlweS2DSamples (d q N n_samp : ℕ) : ℕ := d * q * N * n_samp

/-- Number of `true` outcomes among `N` Boolean trials. -/
@[expose] def rlweS2DTrueCount {N : ℕ} (x : Fin N → Bool) : ℕ :=
  (Finset.univ.filter fun t => x t = true).card

/-- Canonical indexing of the `d * q * N * n_samp` samples into disjoint `n_samp`-sample blocks. -/
noncomputable def rlweS2DBlockIdx (m q N n_samp : ℕ) [Fact q.Prime] :
    ((Fin (2 ^ m) × ZMod q) × Fin N) × Fin n_samp ≃
      Fin (rlweS2DSamples (2 ^ m) q N n_samp) :=
  Fintype.equivFinOfCardEq (by simp [rlweS2DSamples, ZMod.card])

/-- Extract trial block `t` for slot-guess pair `jg` from the full sample vector `P`. -/
noncomputable def rlweS2DBlock {m q N n_samp : ℕ} [Fact q.Prime]
    (P : Fin (rlweS2DSamples (2 ^ m) q N n_samp) → RLWECt (2 ^ m) q)
    (jg : Fin (2 ^ m) × ZMod q) (t : Fin N) : Fin n_samp → RLWECt (2 ^ m) q :=
  fun l => P (rlweS2DBlockIdx m q N n_samp ((jg, t), l))

private theorem rlweBatchLaw_map_block {m q N n_samp : ℕ} [Fact q.Prime]
    (χ : PMF (Negacyclic (ZMod q) (2 ^ m))) (s : Negacyclic (ZMod q) (2 ^ m)) :
    (rlweBatchLaw (rlweS2DSamples (2 ^ m) q N n_samp) χ s).map rlweS2DBlock =
      PMF.pi fun _ : Fin (2 ^ m) × ZMod q => PMF.pi fun _ : Fin N => rlweBatchLaw n_samp χ s := by
  change (PMF.pi fun _ : Fin (rlweS2DSamples (2 ^ m) q N n_samp) => rlweSampleLaw χ s).map
      (Function.curry ∘ Function.curry ∘ fun b k => b (rlweS2DBlockIdx m q N n_samp k)) = _
  rw [← PMF.map_comp, ← PMF.map_comp, PMF.pi_map_comp_equiv, PMF.pi_map_curry, PMF.pi_map_curry]
  rfl

private noncomputable def rlweS2DTransportExp (m : ℕ) (i₀ j : Fin (2 ^ m)) : ℕ :=
  Classical.choose (galois_transitive_on_slots m i₀ j)

private theorem rlweS2DTransportExp_odd (m : ℕ) (i₀ j : Fin (2 ^ m)) :
    Odd (rlweS2DTransportExp m i₀ j) :=
  Classical.choose (Classical.choose_spec (galois_transitive_on_slots m i₀ j))

private theorem slotPerm_rlweS2DTransportExp (m : ℕ) (i₀ j : Fin (2 ^ m)) :
    slotPerm (2 ^ m) (rlweS2DTransportExp m i₀ j) (rlweS2DTransportExp_odd m i₀ j) i₀ = j :=
  (Classical.choose_spec (Classical.choose_spec (galois_transitive_on_slots m i₀ j))).2

/-- Estimator output distribution for slot-guess pair `(j, g)` under secret `s`. -/
@[expose] noncomputable def rlweS2DEstimatorLaw {m q n_samp : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (χ : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (D' : (Fin n_samp → RLWECt (2 ^ m) q) → ProbComp Bool)
    (i₀ : Fin (2 ^ m)) (s : Negacyclic (ZMod q) (2 ^ m))
    (jg : Fin (2 ^ m) × ZMod q) : PMF Bool :=
  if jg.2 = negacyclicCRTEquiv ζ hprim s jg.1 then
    (rlweHybridBatchLaw ζ hprim χ n_samp i₀.castSucc).bind fun B => ProbComp.eval (D' B)
  else
    (rlweHybridBatchLaw ζ hprim χ n_samp i₀.succ).bind fun B => ProbComp.eval (D' B)

/-- Run all `d * q * N` independent trials on disjoint blocks of `P`. -/
noncomputable def rlweS2DRunTrials {m q n_samp N : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (D' : (Fin n_samp → RLWECt (2 ^ m) q) → ProbComp Bool) (i₀ : Fin (2 ^ m))
    (P : Fin (rlweS2DSamples (2 ^ m) q N n_samp) → RLWECt (2 ^ m) q) :
    ProbComp ((Fin (2 ^ m) × ZMod q) → Fin N → Bool) :=
  ProbComp.sampleEach fun jg => ProbComp.sampleEach fun t =>
    rlweS2DTrial ζ hprim D' i₀ (rlweS2DTransportExp m i₀ jg.1)
      (rlweS2DTransportExp_odd m i₀ jg.1) jg.2 (rlweS2DBlock P jg t)

theorem rlweBatchLaw_bind_runTrials {m q n_samp N : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    {χ : PMF (Negacyclic (ZMod q) (2 ^ m))} (hχ : IsGaloisInvariant χ)
    (D' : (Fin n_samp → RLWECt (2 ^ m) q) → ProbComp Bool)
    (i₀ : Fin (2 ^ m)) (s : Negacyclic (ZMod q) (2 ^ m)) :
    (rlweBatchLaw (rlweS2DSamples (2 ^ m) q N n_samp) χ s).bind
        (fun P => ProbComp.eval (rlweS2DRunTrials (N := N) ζ hprim D' i₀ P)) =
      PMF.pi fun jg => PMF.pi fun _ : Fin N => rlweS2DEstimatorLaw ζ hprim χ D' i₀ s jg := by
  let tr (jg : Fin (2 ^ m) × ZMod q) := rlweS2DTrial ζ hprim D' i₀
    (rlweS2DTransportExp m i₀ jg.1) (rlweS2DTransportExp_odd m i₀ jg.1) jg.2
  have htrial (jg : Fin (2 ^ m) × ZMod q) :
      (rlweBatchLaw n_samp χ s).bind (fun B => ProbComp.eval (tr jg B)) =
        rlweS2DEstimatorLaw ζ hprim χ D' i₀ s jg :=
    rlweBatchLaw_bind_trial ζ hprim hχ D' i₀ jg.1 (rlweS2DTransportExp m i₀ jg.1)
      (rlweS2DTransportExp_odd m i₀ jg.1) (slotPerm_rlweS2DTransportExp m i₀ jg.1) s jg.2
  have hinner (jg : Fin (2 ^ m) × ZMod q) :
      (PMF.pi fun _ : Fin N => rlweBatchLaw n_samp χ s).bind
          (fun B => PMF.pi fun t : Fin N => ProbComp.eval (tr jg (B t))) =
        PMF.pi fun _ : Fin N => rlweS2DEstimatorLaw ζ hprim χ D' i₀ s jg := by
    simpa only [htrial jg] using (PMF.pi_bind (fun _ : Fin N => rlweBatchLaw n_samp χ s)
      (fun _ B => ProbComp.eval (tr jg B))).symm
  have houter := PMF.pi_bind
    (fun _ : Fin (2 ^ m) × ZMod q => PMF.pi fun _ : Fin N => rlweBatchLaw n_samp χ s)
    (fun jg B => PMF.pi fun t : Fin N => ProbComp.eval (tr jg (B t)))
  simp only [hinner] at houter
  simp only [rlweS2DRunTrials, ProbComp.eval_sampleEach]
  rw [houter, ← rlweBatchLaw_map_block, PMF.bind_map]; rfl

/-- Choose for CRT slot `j` a guess `g : ZMod q` maximizing `rlweS2DTrueCount`. -/
noncomputable def rlweS2DGuessSlot {d q N : ℕ} [Fact q.Prime]
    (X : (Fin d × ZMod q) → Fin N → Bool) (j : Fin d) : ZMod q :=
  Classical.choose (Finset.exists_max_image Finset.univ
    (fun g : ZMod q => rlweS2DTrueCount (X (j, g))) Finset.univ_nonempty)

theorem le_trueCount_rlweS2DGuessSlot {d q N : ℕ} [Fact q.Prime]
    (X : (Fin d × ZMod q) → Fin N → Bool) (j : Fin d) (g : ZMod q) :
    (rlweS2DTrueCount (X (j, g)) : ℝ) ≤ (rlweS2DTrueCount (X (j, rlweS2DGuessSlot X j)) : ℝ) := by
  rw [rlweS2DGuessSlot]
  exact_mod_cast (Classical.choose_spec (Finset.exists_max_image Finset.univ
    (fun g : ZMod q => rlweS2DTrueCount (X (j, g))) Finset.univ_nonempty)).2 g (Finset.mem_univ g)

/-- Invert `negacyclicCRTEquiv` on the guessed CRT slots to recover the polynomial secret. -/
noncomputable def rlweS2DRecoverSecret {m q N : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (X : (Fin (2 ^ m) × ZMod q) → Fin N → Bool) : Negacyclic (ZMod q) (2 ^ m) :=
  (negacyclicCRTEquiv ζ hprim).symm (rlweS2DGuessSlot X)

/-- Full LPR '10 RLWE search solver from an oriented distinguisher `D'` and hybrid index `i₀`. -/
noncomputable def rlweS2DSolver {m q n_samp N : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (D' : (Fin n_samp → RLWECt (2 ^ m) q) → ProbComp Bool) (i₀ : Fin (2 ^ m))
    (P : Fin (rlweS2DSamples (2 ^ m) q N n_samp) → RLWECt (2 ^ m) q) :
    ProbComp (Negacyclic (ZMod q) (2 ^ m)) := do
  let X ← rlweS2DRunTrials (N := N) ζ hprim D' i₀ P
  return rlweS2DRecoverSecret ζ hprim X

theorem rlweS2DRecoverSecret_eq_of_close {m q N : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (X : (Fin (2 ^ m) × ZMod q) → Fin N → Bool) (s : Negacyclic (ZMod q) (2 ^ m)) {p0 p1 : ℝ}
    (hclose : ∀ (j : Fin (2 ^ m)) (g : ZMod q),
      |(rlweS2DTrueCount (X (j, g)) : ℝ) -
        N * (if g = negacyclicCRTEquiv ζ hprim s j then p0 else p1)| < N * ((p0 - p1) / 2)) :
    rlweS2DRecoverSecret ζ hprim X = s := by
  apply (negacyclicCRTEquiv ζ hprim).injective
  rw [rlweS2DRecoverSecret, RingEquiv.apply_symm_apply]
  funext j
  by_contra hne
  have hc := by simpa only [↓reduceIte] using hclose j (negacyclicCRTEquiv ζ hprim s j)
  have hw := by simpa only [hne, ↓reduceIte] using hclose j (rlweS2DGuessSlot X j)
  have hmax := le_trueCount_rlweS2DGuessSlot X j (negacyclicCRTEquiv ζ hprim s j)
  linarith [(abs_lt.mp hc).1, (abs_lt.mp hw).2]

private theorem pi_trueCount_dev_le {N : ℕ} (μ : PMF Bool) {γ : ℝ} (hγ : 0 ≤ γ) :
    ((PMF.pi fun _ : Fin N => μ).toOuterMeasure
      {x | N * γ ≤ |(rlweS2DTrueCount x : ℝ) - N * (μ true).toReal|}).toReal ≤
        2 * Real.exp (-2 * N * γ ^ 2) := by
  have hsum (x : Fin N → Bool) :
      ∑ i, (if x i then (1 : ℝ) else 0) = rlweS2DTrueCount x := by
    simp [rlweS2DTrueCount, Finset.sum_boole]
  have hmean : ∑ _i : Fin N, ∑ a : Bool, (μ a).toReal * (if a then (1 : ℝ) else 0) =
      N * (μ true).toReal := by simp
  simpa only [hsum, hmean, Fintype.card_fin] using
    PMF.pi_sum_abs_sub_mean_ge_card_mul (fun _ : Fin N => μ) (fun _ b => if b then (1 : ℝ) else 0)
      (fun _ b _ => by cases b <;> simp) hγ

/-- Hoeffding + union bound over the `2^m * q` slot-guess estimators. -/
theorem pi_rlweS2D_recover_ne_le {m q n_samp : ℕ} [Fact q.Prime] (N : ℕ)
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (χ : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (D' : (Fin n_samp → RLWECt (2 ^ m) q) → ProbComp Bool)
    (i₀ : Fin (2 ^ m)) (s : Negacyclic (ZMod q) (2 ^ m)) {δ : ℝ} (hδ_nonneg : 0 ≤ δ)
    (hgap : δ ≤ ((rlweHybridBatchLaw ζ hprim χ n_samp i₀.castSucc).bind
        (fun B => ProbComp.eval (D' B)) true).toReal -
      ((rlweHybridBatchLaw ζ hprim χ n_samp i₀.succ).bind
        (fun B => ProbComp.eval (D' B)) true).toReal) :
    ((PMF.pi fun jg => PMF.pi fun _ : Fin N =>
        rlweS2DEstimatorLaw ζ hprim χ D' i₀ s jg).toOuterMeasure
      {X | rlweS2DRecoverSecret ζ hprim X ≠ s}).toReal ≤
      2 * (2 ^ m : ℝ) * q * Real.exp (-N * (δ / 2) ^ 2 / 2) := by
  set p0 := ((rlweHybridBatchLaw ζ hprim χ n_samp i₀.castSucc).bind
    (fun B => ProbComp.eval (D' B)) true).toReal
  set p1 := ((rlweHybridBatchLaw ζ hprim χ n_samp i₀.succ).bind
    (fun B => ProbComp.eval (D' B)) true).toReal
  set μ := PMF.pi fun jg => PMF.pi fun _ : Fin N => rlweS2DEstimatorLaw ζ hprim χ D' i₀ s jg
  let E (jg : Fin (2 ^ m) × ZMod q) : Set ((Fin (2 ^ m) × ZMod q) → Fin N → Bool) :=
    {X | N * ((p0 - p1) / 2) ≤ |(rlweS2DTrueCount (X jg) : ℝ) -
      N * (rlweS2DEstimatorLaw ζ hprim χ D' i₀ s jg true).toReal|}
  have hsub : {X | rlweS2DRecoverSecret ζ hprim X ≠ s} ⊆ ⋃ jg ∈ Finset.univ, E jg := by
    intro X hX; by_contra hnot
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_const, not_exists, Set.mem_ofPred_eq,
      not_le, E] at hnot
    refine hX (rlweS2DRecoverSecret_eq_of_close ζ hprim X s (p0 := p0) (p1 := p1) fun j g => ?_)
    by_cases hg : g = negacyclicCRTEquiv ζ hprim s j <;>
      simpa only [rlweS2DEstimatorLaw, hg, ↓reduceIte] using hnot (j, g)
  have hE (jg : Fin (2 ^ m) × ZMod q) :
      (μ.toOuterMeasure (E jg)).toReal ≤ 2 * Real.exp (-2 * N * ((p0 - p1) / 2) ^ 2) := by
    have h := pi_trueCount_dev_le (N := N) (rlweS2DEstimatorLaw ζ hprim χ D' i₀ s jg)
      (γ := (p0 - p1) / 2) (by linarith)
    rw [← PMF.pi_map_eval (fun jg => PMF.pi fun _ : Fin N =>
        rlweS2DEstimatorLaw ζ hprim χ D' i₀ s jg) jg, PMF.toOuterMeasure_map_apply] at h
    exact h
  have hexp : Real.exp (-2 * N * ((p0 - p1) / 2) ^ 2) ≤ Real.exp (-N * (δ / 2) ^ 2 / 2) := by
    refine Real.exp_le_exp.mpr ?_
    have hsq : (δ / 2) ^ 2 ≤ ((p0 - p1) / 2) ^ 2 := by nlinarith
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith
  calc (μ.toOuterMeasure {X | rlweS2DRecoverSecret ζ hprim X ≠ s}).toReal
      ≤ (μ.toOuterMeasure (⋃ jg ∈ Finset.univ, E jg)).toReal :=
        ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hsub)
    _ ≤ ∑ jg, (μ.toOuterMeasure (E jg)).toReal :=
        PMF.toOuterMeasure_toReal_biUnion_finset_le μ Finset.univ E
    _ ≤ ∑ _jg : Fin (2 ^ m) × ZMod q, 2 * Real.exp (-N * (δ / 2) ^ 2 / 2) :=
        Finset.sum_le_sum fun jg _ => (hE jg).trans (mul_le_mul_of_nonneg_left hexp (by norm_num))
    _ = 2 * (2 ^ m : ℝ) * q * Real.exp (-N * (δ / 2) ^ 2 / 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          ZMod.card, nsmul_eq_mul]; push_cast; ring

/-- **Main Power-of-Two RLWE Search-to-Decision Theorem (LPR '10 / '13)**:
given any `n_samp`-sample RLWE distinguisher `D` with advantage `ε > 0` for a Galois-invariant
error distribution `χ` over `Negacyclic (ZMod q) (2 ^ m)` (with prime `q` and primitive
`2 * 2^m`-th root `ζ`), there exists a single solver using `rlweS2DSamples (2 ^ m) q N n_samp`
samples from the exact same `RLWE(s)` distribution that recovers **every** secret
`s ∈ Negacyclic (ZMod q) (2 ^ m)` with failure probability at most
`2 * d * q * Real.exp (-N * (ε / (2 * d)) ^ 2 / 2)`. -/
theorem rlwe_searchToDecision {m q n_samp : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (χ : PMF (Negacyclic (ZMod q) (2 ^ m))) (hχ : IsGaloisInvariant χ)
    (D : (Fin n_samp → RLWECt (2 ^ m) q) → ProbComp Bool)
    {ε : ℝ} (hε_pos : 0 < ε) (hε : ε ≤ (rlweDecisionAdvantage n_samp χ D : ℝ)) (N : ℕ) :
    ∃ solver : (Fin (rlweS2DSamples (2 ^ m) q N n_samp) → RLWECt (2 ^ m) q) →
        ProbComp (Negacyclic (ZMod q) (2 ^ m)),
      ∀ s : Negacyclic (ZMod q) (2 ^ m),
        (((rlweBatchLaw (rlweS2DSamples (2 ^ m) q N n_samp) χ s).bind
            fun P => ProbComp.eval (solver P)).toOuterMeasure {s' | s' ≠ s}).toReal ≤
          2 * (2 ^ m : ℝ) * q * Real.exp (-N * (ε / (2 * (2 ^ m : ℝ))) ^ 2 / 2) := by
  obtain ⟨i₀, flip, hgap⟩ := exists_rlweHybrid_gap ζ hprim χ D hε
  let D' := orientDistinguisher flip D
  refine ⟨rlweS2DSolver (N := N) ζ hprim D' i₀, fun s => ?_⟩
  have hlaw :
      (rlweBatchLaw (rlweS2DSamples (2 ^ m) q N n_samp) χ s).bind
          (fun P => ProbComp.eval (rlweS2DSolver (N := N) ζ hprim D' i₀ P)) =
        (PMF.pi fun jg => PMF.pi fun _ : Fin N =>
          rlweS2DEstimatorLaw ζ hprim χ D' i₀ s jg).map (rlweS2DRecoverSecret ζ hprim) := by
    rw [← rlweBatchLaw_bind_runTrials (N := N) ζ hprim hχ D' i₀ s]
    simp only [rlweS2DSolver, pmf_norm, PMF.map]
  rw [hlaw, PMF.toOuterMeasure_map_apply]
  have hdiv : ε / (2 ^ m : ℝ) / 2 = ε / (2 * (2 ^ m : ℝ)) := by ring
  simpa only [Set.preimage, Set.mem_ofPred_eq, hdiv] using
    pi_rlweS2D_recover_ne_le N ζ hprim χ D' i₀ s (δ := ε / (2 ^ m : ℝ)) (by positivity) hgap

/-- Uniform-secret search success probability corollary of `rlwe_searchToDecision`. -/
theorem rlwe_searchToDecision_uniform {m q n_samp : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (χ : PMF (Negacyclic (ZMod q) (2 ^ m))) (hχ : IsGaloisInvariant χ)
    (D : (Fin n_samp → RLWECt (2 ^ m) q) → ProbComp Bool)
    {ε : ℝ} (hε_pos : 0 < ε) (hε : ε ≤ (rlweDecisionAdvantage n_samp χ D : ℝ)) (N : ℕ) :
    ∃ solver : (Fin (rlweS2DSamples (2 ^ m) q N n_samp) → RLWECt (2 ^ m) q) →
        ProbComp (Negacyclic (ZMod q) (2 ^ m)),
      1 - 2 * (2 ^ m : ℝ) * q * Real.exp (-N * (ε / (2 * (2 ^ m : ℝ))) ^ 2 / 2) ≤
        Cslib.Crypto.Game.succProbability
          ((PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun s =>
            (rlweBatchLaw (rlweS2DSamples (2 ^ m) q N n_samp) χ s).bind fun P =>
              (ProbComp.eval (solver P)).map fun s' => decide (s' = s)) := by
  obtain ⟨solver, hsolver⟩ := rlwe_searchToDecision ζ hprim χ hχ D hε_pos hε N
  refine ⟨solver, ?_⟩
  set B := 2 * (2 ^ m : ℝ) * q * Real.exp (-N * (ε / (2 * (2 ^ m : ℝ))) ^ 2 / 2)
  have hB : 0 ≤ B := by positivity
  set game : Cslib.Crypto.Game :=
    (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun s =>
      (rlweBatchLaw (rlweS2DSamples (2 ^ m) q N n_samp) χ s).bind fun P =>
        (ProbComp.eval (solver P)).map fun s' => decide (s' = s)
  have hfalse : game false ≤ ENNReal.ofReal B := by
    refine PMF.bind_apply_le_on_support _ fun s _ => ?_
    have hmap : ((rlweBatchLaw (rlweS2DSamples (2 ^ m) q N n_samp) χ s).bind fun P =>
        (ProbComp.eval (solver P)).map fun s' => decide (s' = s)) =
      ((rlweBatchLaw (rlweS2DSamples (2 ^ m) q N n_samp) χ s).bind fun P =>
        ProbComp.eval (solver P)).map fun s' => decide (s' = s) := by simp only [PMF.map_bind]
    rw [hmap, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
      ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) hB]
    simpa only [Set.preimage, Set.mem_singleton_iff, decide_eq_false_iff_not] using hsolver s
  rw [Cslib.Crypto.Game.coe_succProbability]
  linarith [PMF.toReal_false_eq_one_sub game, ENNReal.toReal_le_of_le_ofReal hB hfalse]

/-! ## Section 6: Concrete Non-Vacuity Witness (`d = 4, q = 17, ζ = 2`) -/

/-- Support `{-1, 0, 1}` of the concrete ternary noise distribution over `ZMod 17`. -/
@[expose] def rlweS2DWitnessTernarySet : Finset (ZMod 17) := {-1, 0, 1}

/-- Concrete sign-symmetric ternary noise distribution on `ZMod 17`. -/
@[expose] noncomputable def rlweS2DWitnessTernaryPMF : PMF (ZMod 17) :=
  PMF.uniformOfFinset rlweS2DWitnessTernarySet (by decide)

private theorem rlweS2DWitnessTernaryPMF_symm (x : ZMod 17) :
    rlweS2DWitnessTernaryPMF (-x) = rlweS2DWitnessTernaryPMF x := by
  have hmem : (-x ∈ rlweS2DWitnessTernarySet) ↔ (x ∈ rlweS2DWitnessTernarySet) := by
    simp only [rlweS2DWitnessTernarySet, Finset.mem_insert, Finset.mem_singleton,
      neg_eq_iff_eq_neg, neg_neg, neg_zero]
    tauto
  rw [rlweS2DWitnessTernaryPMF, PMF.uniformOfFinset_apply, PMF.uniformOfFinset_apply]
  by_cases hx : x ∈ rlweS2DWitnessTernarySet <;> simp [hmem, hx]

private def witnessDistPred (ct : RLWECt (2 ^ 2) 17) : Bool :=
  decide (ct.1 = 0 ∧ ct.2.coeffs 0 ∈ rlweS2DWitnessTernarySet)

private def witnessDist (B : Fin 1 → RLWECt (2 ^ 2) 17) : ProbComp Bool :=
  pure (witnessDistPred (B 0))

private theorem witnessDist_real_prob :
    (((rlweRealBatchLaw 1 (iidPolyLaw 2 rlweS2DWitnessTernaryPMF)).bind
        fun B => ProbComp.eval (witnessDist B)) true).toReal = 1 / (17 : ℝ) ^ 4 := by
  have h1 : (rlweRealBatchLaw 1 (iidPolyLaw 2 rlweS2DWitnessTernaryPMF)).bind
        (fun B => ProbComp.eval (witnessDist B)) =
      (PMF.uniformOfFintype (Negacyclic (ZMod 17) (2 ^ 2))).bind fun s =>
        (rlweSampleLaw (iidPolyLaw 2 rlweS2DWitnessTernaryPMF) s).map witnessDistPred := by
    simp only [rlweRealBatchLaw, witnessDist, ProbComp.eval_pure, PMF.bind_bind]
    refine congrArg _ (funext fun s => ?_)
    have heval := PMF.pi_map_eval (fun _ : Fin 1 =>
      rlweSampleLaw (iidPolyLaw 2 rlweS2DWitnessTernaryPMF) s) 0
    conv_rhs => rw [← heval]
    rw [rlweBatchLaw, PMF.map_comp]; rfl
  have hsample (s : Negacyclic (ZMod 17) (2 ^ 2)) :
      (rlweSampleLaw (iidPolyLaw 2 rlweS2DWitnessTernaryPMF) s).map witnessDistPred =
        (PMF.uniformOfFintype (Negacyclic (ZMod 17) (2 ^ 2))).map fun a => decide (a = 0) := by
    simp only [rlweSampleLaw, pmf_norm]
    refine congrArg _ (funext fun a => ?_)
    have hsupp : ∀ e ∈ (iidPolyLaw 2 rlweS2DWitnessTernaryPMF).support,
        PMF.pure (witnessDistPred (a, a * s + e)) = PMF.pure (decide (a = 0)) := by
      intro e he
      obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
      have hv0 : v 0 ∈ rlweS2DWitnessTernarySet := by
        simpa only [rlweS2DWitnessTernaryPMF, PMF.mem_support_uniformOfFinset_iff] using
          (PMF.mem_support_pi_iff _ v).mp hv 0
      congr 1; by_cases ha : a = 0
      · subst ha; simp [witnessDistPred, hv0]
      · simp [witnessDistPred, ha]
    rw [PMF.bind_congr_on_support _ _ _ hsupp, PMF.bind_const]; rfl
  rw [h1]; simp_rw [hsample]
  rw [PMF.bind_const, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  have heq : (fun a : Negacyclic (ZMod 17) (2 ^ 2) => decide (a = 0)) ⁻¹' {true} =
      {(0 : Negacyclic (ZMod 17) (2 ^ 2))} := by ext a; simp
  rw [heq, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply,
    Fintype.card_congr Negacyclic.coeffsEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]; norm_num

private theorem witnessDist_unif_prob :
    (((rlweUniformBatchLaw 1).bind fun B => ProbComp.eval (witnessDist B)) true).toReal =
      3 / (17 : ℝ) ^ 5 := by
  let R := Negacyclic (ZMod 17) (2 ^ 2)
  let T := rlweS2DWitnessTernarySet
  have h1 : (rlweUniformBatchLaw 1).bind (fun B => ProbComp.eval (witnessDist B)) =
      (PMF.uniformOfFintype (RLWECt (2 ^ 2) 17)).map witnessDistPred := by
    have heval := PMF.pi_map_eval (fun _ : Fin 1 => PMF.uniformOfFintype (RLWECt (2 ^ 2) 17)) 0
    conv_rhs => rw [← heval]
    rw [rlweUniformBatchLaw, ← PMF.pi_uniformOfFintype, PMF.map_comp]
    simp only [witnessDist, ProbComp.eval_pure, PMF.map]; rfl
  have hce : (PMF.uniformOfFintype R).map (fun b => b.coeffs 0) =
      PMF.uniformOfFintype (ZMod 17) := by
    calc (PMF.uniformOfFintype R).map (fun b => b.coeffs 0)
        = ((PMF.uniformOfFintype R).map Negacyclic.coeffsEquiv).map (fun v => v 0) := by
            rw [PMF.map_comp]; rfl
      _ = (PMF.pi fun _ : Fin (2 ^ 2) => PMF.uniformOfFintype (ZMod 17)).map (fun v => v 0) := by
          rw [PMF.uniformOfFintype_map_equiv, PMF.pi_uniformOfFintype]
      _ = PMF.uniformOfFintype (ZMod 17) := PMF.pi_map_eval _ 0
  have hprod : ((PMF.uniformOfFintype (RLWECt (2 ^ 2) 17)).map witnessDistPred) true =
      ((PMF.uniformOfFintype R) 0) *
        ((PMF.uniformOfFintype (ZMod 17)).map (fun x => decide (x ∈ T))) true := by
    rw [← PMF.uniformOfFintype_prod, PMF.map_bind, PMF.bind_apply, tsum_eq_single (0 : R)]
    · rw [PMF.map_comp, ← hce, PMF.map_comp]; rfl
    · intro a ha
      have hzero :
          ((PMF.uniformOfFintype R).map (fun b => (a, b))).map witnessDistPred true = 0 := by
        rw [PMF.map_comp, PMF.map_apply]
        exact tsum_eq_zero_iff.mpr fun b => by simp [witnessDistPred, ha]
      rw [hzero, mul_zero]
  rw [h1, hprod, ENNReal.toReal_mul, PMF.uniformOfFintype_apply,
    Fintype.card_congr Negacyclic.coeffsEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply]
  classical
  rw [PMF.toOuterMeasure_uniformOfFintype_toReal, ZMod.card]
  have heq : (Finset.univ.filter fun x : ZMod 17 =>
      x ∈ (fun x => decide (x ∈ T)) ⁻¹' {true}) = T := by ext x; simp
  have hcard : T.card = 3 := by decide
  rw [heq, hcard]; norm_num

private theorem witnessDist_advantage_ge :
    (1 / 120000 : ℝ) ≤
      (rlweDecisionAdvantage 1 (iidPolyLaw 2 rlweS2DWitnessTernaryPMF) witnessDist : ℝ) := by
  rw [rlweDecisionAdvantage, Cslib.Crypto.Game.coe_advantage,
    Cslib.Crypto.Game.coe_succProbability, Cslib.Crypto.Game.coe_succProbability,
    witnessDist_real_prob, witnessDist_unif_prob]
  norm_num

/-- Concrete negacyclic root identity `2 ^ 4 = -1` in `ZMod 17`. -/
theorem rlweS2DWitness_two_pow_eq_neg_one : (2 : ZMod 17) ^ (2 ^ 2) = -1 := by decide

/-- Concrete non-vacuity witness at `d = 4` (`m = 2`), prime splitting modulus `q = 17`, and
primitive `8`-th root `ζ = 2` (roots `![2, 8, 15, 9]`):
1. Verifies `2 * 4 ∣ 17 - 1`, `IsPrimitiveRoot (2 : ZMod 17) 8`, `2 ^ 4 = -1`, and the CRT root
   vector `![2, 8, 15, 9]`;
2. Verifies `negacyclicCRTEquiv` multiplicativity and exact inversion on concrete polynomials;
3. Verifies transitivity of `slotPerm` on `Fin 4` (including the explicit orbit `0 ↦ 0, 1, 2, 3`);
4. Verifies `isGaloisInvariant_of_iid_symm` for non-degenerate ternary noise `{-1, 0, 1}`;
5. Instantiates `rlwe_searchToDecision` on the concrete distinguisher `witnessDist` at
   `N = 10 ^ 16`, obtaining an explicit failure bound strictly less than `1`. -/
theorem witness_rlwe_s2d_d4_q17 :
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide)
        rlweS2DWitness_two_pow_eq_neg_one
    let Φ := negacyclicCRTEquiv (2 : ZMod 17) hprim
    let a : Negacyclic (ZMod 17) (2 ^ 2) := Negacyclic.ofCoeffs ![1, 2, 3, 4]
    let b : Negacyclic (ZMod 17) (2 ^ 2) := Negacyclic.ofCoeffs ![5, 0, 1, 2]
    ((2 * 4 ∣ 17 - 1) ∧ (2 : ZMod 17) ^ (2 ^ 2) = -1 ∧
      (fun j : Fin 4 => (2 : ZMod 17) ^ (2 * j.val + 1)) = ![2, 8, 15, 9]) ∧
    (Φ (a * b) = Φ a * Φ b ∧ Φ.symm (Φ a) = a) ∧
    ((∀ i j : Fin 4, ∃ (k : ℕ) (hk : Odd k), k < 2 * 4 ∧ slotPerm 4 k hk i = j) ∧
      slotPerm 4 1 odd_one 0 = 0 ∧ slotPerm 4 3 ⟨1, rfl⟩ 0 = 1 ∧
      slotPerm 4 5 ⟨2, rfl⟩ 0 = 2 ∧ slotPerm 4 7 ⟨3, rfl⟩ 0 = 3) ∧
    IsGaloisInvariant (iidPolyLaw 2 rlweS2DWitnessTernaryPMF) ∧
    (∃ solver : (Fin (rlweS2DSamples (2 ^ 2) 17 (10 ^ 16) 1) → RLWECt (2 ^ 2) 17) →
        ProbComp (Negacyclic (ZMod 17) (2 ^ 2)),
      2 * (2 ^ 2 : ℝ) * 17 *
          Real.exp (-(10 ^ 16 : ℝ) * ((1 / 120000 : ℝ) / (2 * (2 ^ 2 : ℝ))) ^ 2 / 2) < 1 ∧
      ∀ s : Negacyclic (ZMod 17) (2 ^ 2),
        (((rlweBatchLaw (rlweS2DSamples (2 ^ 2) 17 (10 ^ 16) 1)
            (iidPolyLaw 2 rlweS2DWitnessTernaryPMF) s).bind
            fun P => ProbComp.eval (solver P)).toOuterMeasure {s' | s' ≠ s}).toReal ≤
          2 * (2 ^ 2 : ℝ) * 17 *
            Real.exp (-((10 ^ 16 : ℕ) : ℝ) *
              ((1 / 120000 : ℝ) / (2 * (2 ^ 2 : ℝ))) ^ 2 / 2)) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  let hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) :=
    negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) rlweS2DWitness_two_pow_eq_neg_one
  have hχ : IsGaloisInvariant (iidPolyLaw 2 rlweS2DWitnessTernaryPMF) :=
    isGaloisInvariant_of_iid_symm rlweS2DWitnessTernaryPMF rlweS2DWitnessTernaryPMF_symm
  refine ⟨⟨by decide, rlweS2DWitness_two_pow_eq_neg_one, ?_⟩,
    ⟨map_mul _ _ _, RingEquiv.symm_apply_apply _ _⟩,
    ⟨galois_transitive_on_slots 2, by decide, by decide, by decide, by decide⟩, hχ, ?_⟩
  · funext j; fin_cases j <;> decide
  · obtain ⟨solver, hsolver⟩ := rlwe_searchToDecision (2 : ZMod 17) hprim
      (iidPolyLaw 2 rlweS2DWitnessTernaryPMF) hχ witnessDist (ε := 1 / 120000) (by norm_num)
      witnessDist_advantage_ge (10 ^ 16)
    refine ⟨solver, ?_, hsolver⟩
    have hexp_arg :
        -(10 ^ 16 : ℝ) * ((1 / 120000 : ℝ) / (2 * (2 ^ 2 : ℝ))) ^ 2 / 2 ≤ -(5000 : ℝ) := by
      norm_num
    have hexp : Real.exp (-(10 ^ 16 : ℝ) * ((1 / 120000 : ℝ) / (2 * (2 ^ 2 : ℝ))) ^ 2 / 2) ≤
        1 / 5001 := by
      calc Real.exp (-(10 ^ 16 : ℝ) * ((1 / 120000 : ℝ) / (2 * (2 ^ 2 : ℝ))) ^ 2 / 2)
          ≤ Real.exp (-(5000 : ℝ)) := Real.exp_le_exp.mpr hexp_arg
        _ = (Real.exp 5000)⁻¹ := Real.exp_neg 5000
        _ ≤ (5001 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (5000 : ℝ)])
        _ = 1 / 5001 := (one_div _).symm
    nlinarith

end PaperLib.InformationTheory.Cryptography.RingLWE
