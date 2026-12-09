module

public import CslibFrontier.Crypto.Computational.LWE.Module
public import CslibFrontier.Foundations.Algebra.Negacyclic
public import PaperLib.InformationTheory.Cryptography.RingLWE.AutomorphismKeySwitch

import CslibFrontier.Computability.Interactive.Security.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# InspiRING 2-KSK LWE→RLWE Ring Packing (CRS Preprocessing & NTT-Free Online Pack)

Formalizes the InspiRING 2-key-switching-key ring-packing algorithm from InsPIRe over the
negacyclic ring `R_q = ℤ_q[X] / (X^d + 1)` (`d = 2^m`, `2 ≤ m`, odd modulus `q`), built on top of
`PaperLib.InformationTheory.Cryptography.RingLWE.AutomorphismKeySwitch`:

1. **Negacyclic Reversal (`negacyclicRev`, `negacyclicRevInv`, `negacyclicRevEquiv`,
   `coeffs_zero_negacyclicRev_mul`)**: maps a vector `a : Fin d → R` to the polynomial with
   `coeffs 0 = a 0` and `coeffs j = - a (d - j)` for `1 ≤ j < d`, realizing the LWE inner product
   `(negacyclicRev a * s).coeffs 0 = a ⬝ᵥ s.coeffs` and matching row `0` of `rotMatrix`.
2. **2-KSK Key Bundle & Galois Trace Chain (`InspiRINGKeyBundle`, `IsInspiRINGKeyBundle`,
   `fiveChainSteps`, `traceChain2KSK`, `traceChain2KSK_phase`, `abs_traceChain2KSKNoise_le`)**:
   uses only TWO automorphism key-switching keys `(ksk5, kskNeg)` for `τ_5` and `τ_{2d - 1}`
   generating `(ZMod (2 * d))ˣ` for `d = 2^m`, `2 ≤ m`. Horner accumulation along `⟨5⟩` followed by
   one `τ_{2d - 1}` step evaluates the full Galois trace `(2^m : ZMod q) • p_0` with linear-in-`d`
   key-switching noise `(d - 1) * ℓ * d * B_u * B_ksk` (using `ℓ_∞` isometry of `τ_5, τ_{2d - 1}`).
3. **Offline CRS Preprocessing & NTT-Free Online Packing (`preprocessPack`, `inspiringPack`,
   `inspiringPack_phase`, `abs_inspiringPack_noise_le`)**:
   - `preprocessPack` depends ONLY on CRS LWE masks `a : Fin d → Fin d → ZMod q` and the 2-KSK key
     bundle `kb` (never on online LWE bodies `b`), running `traceChain2KSK` on
     `(d⁻¹ • negacyclicRev (a i), 0)`, multiplying slot `i` by `X^i`, and summing into
     `(A_pack, B_mask)`.
   - `inspiringPack (A_pack, B_mask) b := (A_pack, ofCoeffs b + B_mask)` executes a single
     polynomial addition online (zero NTTs, zero multiplications, zero key-switches), achieving the
     exact packed-phase identity
     `rlwePhase s (inspiringPack (preprocessPack b_dec a kb) b) =
        ofCoeffs (fun i => b i - a i ⬝ᵥ s.coeffs) + castPoly e_pack`
     with `‖e_pack‖_∞ ≤ d * (d - 1) * ℓ * d * B_u * B_ksk`.
4. **Security (`RLWEAutomorphCircularSecure`, `inspiring_keyBundle_and_queries_advantage_le`,
   `inspiring_keyBundle_and_queries_indistinguishable`, `inspiring_queries_indistinguishable`)**:
   under explicit automorphism circular security `RLWEAutomorphCircularSecure` (decoupling
   `(ksk5, kskNeg)` from `s` given real rank-1 Module-LWE samples) AND rank-1 `DecisionModuleLWE`
   (or `DecisionModuleLWEWith`), the client's 2-KSK key bundle together with encrypted LWE queries
   is computationally indistinguishable from uniform for arbitrary odd binary moduli `q κ` (via
   approximate modular sampling `sampleModNat` with statistical error `4 * ℓ * d / 2^κ`).
5. **Non-Vacuity Witness (`witness_inspiring_d4_q17`)**: concrete witness at `d = 4` (`m = 2`),
   odd prime `q = 17` (`4⁻¹ = 13 mod 17`), `b = 2`, `ℓ = 3` (`17 ≤ 64`), exercising CRS reuse across
   two distinct online body vectors with exact 4-slot plaintext recovery plus noisy `B_ksk = 1`
   phase and `≤ 576` noise verification.

## References
* R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *InsPIRe: Communication-Efficient PIR with
  Server-Side Preprocessing*, IEEE Symposium on Security and Privacy (S&P 2026), pp. 1463–1482
  (doi:10.1109/SP63933.2026.00061, ePrint 2025/1352).
* H. Chen, W. Dai, M. Kim, and Y. Song, *Efficient Homomorphic Conversion Between (Ring) LWE
  Ciphertexts*, ACNS 2021, LNCS 12726, pp. 460–479 (doi:10.1007/978-3-030-78372-3_18).
* V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*, EUROCRYPT 2010, LNCS 6110, pp. 1–23 (doi:10.1007/978-3-642-13190-5_1).
* D. Boneh, S. Halevi, M. Hamburg, and R. Ostrovsky, *Circular-Secure Encryption from Decision
  Diffie-Hellman*, CRYPTO 2008, LNCS 5157, pp. 108–125 (doi:10.1007/978-3-540-85174-5_7).
-/

public section

namespace PaperLib.InformationTheory.Cryptography.RingLWE

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped Matrix ENNReal NNReal

/-! ## Section 1: Negacyclic Reversal and LWE Inner-Product Embedding -/

/-- Negacyclic reversal of a coefficient vector `a : Fin d → R` into `Negacyclic R d`:
`coeffs 0 = a 0` and `coeffs j = - a (d - j)` for `1 ≤ j < d`. -/
@[expose] def negacyclicRev {R : Type*} [Ring R] {d : ℕ} (a : Fin d → R) : Negacyclic R d :=
  Negacyclic.ofCoeffs fun j =>
    if h : j.val = 0 then a j else -a ⟨d - j.val, by omega⟩

@[simp] theorem coeffs_negacyclicRev {R : Type*} [Ring R] {d : ℕ} (a : Fin d → R) (j : Fin d) :
    (negacyclicRev a).coeffs j =
      if h : j.val = 0 then a j else -a ⟨d - j.val, by omega⟩ := rfl

/-- Inverse reversal on coefficient vectors `Fin d → R`: sends `p` to `0 ↦ p 0` and
`j ↦ - p (d - j)` for `1 ≤ j < d`. This is an involution matching row `0` of `rotMatrix p`. -/
@[expose] def negacyclicRevInv {R : Type*} [Ring R] {d : ℕ} (p : Fin d → R) : Fin d → R :=
  fun j => if h : j.val = 0 then p j else -p ⟨d - j.val, by omega⟩

@[simp] theorem negacyclicRevInv_coeffs_negacyclicRev {R : Type*} [Ring R] {d : ℕ}
    (a : Fin d → R) :
    negacyclicRevInv (negacyclicRev a).coeffs = a := by
  funext j; simp only [negacyclicRevInv, coeffs_negacyclicRev]
  by_cases h0 : j.val = 0
  · simp [h0]
  · have hsub : d - j.val ≠ 0 := by omega
    simp only [dite_eq_right h0, dite_eq_right hsub, neg_neg]
    exact congrArg a (Fin.ext (by dsimp; omega))

@[simp] theorem negacyclicRev_negacyclicRevInv {R : Type*} [Ring R] {d : ℕ}
    (p : Negacyclic R d) :
    negacyclicRev (negacyclicRevInv p.coeffs) = p := by
  ext j; simp only [coeffs_negacyclicRev, negacyclicRevInv]
  by_cases h0 : j.val = 0
  · simp [h0]
  · have hsub : d - j.val ≠ 0 := by omega
    simp only [dite_eq_right h0, dite_eq_right hsub, neg_neg]
    exact congrArg p.coeffs (Fin.ext (by dsimp; omega))

/-- Equivalence `(Fin d → R) ≃ Negacyclic R d` given by negacyclic reversal. -/
@[expose] def negacyclicRevEquiv (R : Type*) [Ring R] (d : ℕ) :
    (Fin d → R) ≃ Negacyclic R d where
  toFun := negacyclicRev
  invFun p := negacyclicRevInv p.coeffs
  left_inv := negacyclicRevInv_coeffs_negacyclicRev
  right_inv := negacyclicRev_negacyclicRevInv

@[simp] theorem negacyclicRev_zero {R : Type*} [Ring R] {d : ℕ} :
    negacyclicRev (0 : Fin d → R) = 0 := by ext j; simp [negacyclicRev]

theorem negacyclicRev_add {R : Type*} [Ring R] {d : ℕ} (a b : Fin d → R) :
    negacyclicRev (a + b) = negacyclicRev a + negacyclicRev b := by
  ext j; simp only [coeffs_negacyclicRev, Negacyclic.coeffs_add, Pi.add_apply]; split_ifs <;> abel

theorem negacyclicRev_neg {R : Type*} [Ring R] {d : ℕ} (a : Fin d → R) :
    negacyclicRev (-a) = -negacyclicRev a := by
  ext j; simp only [coeffs_negacyclicRev, Negacyclic.coeffs_neg, Pi.neg_apply]; split_ifs <;> abel

theorem negacyclicRev_smul {R : Type*} [CommRing R] {d : ℕ} (c : R) (a : Fin d → R) :
    negacyclicRev (c • a) = c • negacyclicRev a := by
  ext j
  simp only [coeffs_negacyclicRev, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Row `0` of `rotMatrix p` is literally `negacyclicRevInv p`. -/
theorem rotMatrix_zero_eq_negacyclicRevInv {R : Type*} [Ring R] {d : ℕ} (hd : d ≠ 0)
    (p : Fin d → R) (j : Fin d) :
    rotMatrix p ⟨0, Nat.pos_of_ne_zero hd⟩ j = negacyclicRevInv p j := by
  simp only [rotMatrix, Matrix.of_apply, negacyclicRevInv]
  by_cases h0 : j.val = 0
  · rw [dite_eq_left (by omega : j.val ≤ 0), dite_eq_left h0]
    exact congrArg p (Fin.ext (by simp [h0]))
  · rw [dite_eq_right (by omega : ¬ j.val ≤ 0), dite_eq_right h0]
    exact congrArg (fun x => -p x) (Fin.ext (by simp))

/-- **Negacyclic inner-product embedding**: the constant coefficient of `negacyclicRev a * s`
equals the LWE dot product `a ⬝ᵥ s.coeffs`. -/
theorem coeffs_zero_negacyclicRev_mul {R : Type*} [Ring R] {d : ℕ} (hd : d ≠ 0)
    (a : Fin d → R) (s : Negacyclic R d) :
    (negacyclicRev a * s).coeffs ⟨0, Nat.pos_of_ne_zero hd⟩ = a ⬝ᵥ s.coeffs := by
  rw [Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rotMatrix_zero_eq_negacyclicRevInv hd (negacyclicRev a).coeffs j,
    negacyclicRevInv_coeffs_negacyclicRev]

/-- Corollary of `coeffs_zero_negacyclicRev_mul` for a raw secret vector `s : Fin d → R`. -/
theorem coeffs_zero_negacyclicRev_mul_ofCoeffs {R : Type*} [Ring R] {d : ℕ} (hd : d ≠ 0)
    (a s : Fin d → R) :
    (negacyclicRev a * Negacyclic.ofCoeffs s).coeffs ⟨0, Nat.pos_of_ne_zero hd⟩ = a ⬝ᵥ s :=
  coeffs_zero_negacyclicRev_mul hd a (Negacyclic.ofCoeffs s)

/-! ## Section 2: 2-KSK InspiRING Key Bundle and Galois Trace Chain -/

/-- `5` is odd. -/
theorem odd_five : Odd (5 : ℕ) := ⟨2, rfl⟩

/-- `2 * 2^m - 1` is odd for every `m : ℕ`. -/
theorem odd_two_mul_two_pow_sub_one (m : ℕ) : Odd (2 * 2 ^ m - 1) :=
  ⟨2 ^ m - 1, by have h : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega⟩

/-- For any odd modulus `q`, `2 ^ m` is a unit in `ZMod q`. -/
theorem isUnit_two_pow_of_odd {m q : ℕ} (hq : Odd q) : IsUnit (2 ^ m : ZMod q) := by
  have hcop : Nat.Coprime (2 ^ m) q := (Nat.coprime_two_left.mpr hq).pow_left m
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using (ZMod.isUnit_iff_coprime (2 ^ m) q).mpr hcop

/-- For any odd modulus `q`, `(2 ^ m : ZMod q) * (2 ^ m : ZMod q)⁻¹ = 1`. -/
theorem two_pow_mul_inv_eq_one_of_odd {m q : ℕ} (hq : Odd q) :
    (2 ^ m : ZMod q) * (2 ^ m : ZMod q)⁻¹ = 1 :=
  ZMod.mul_inv_of_unit (2 ^ m : ZMod q) (isUnit_two_pow_of_odd hq)

/-- **InspiRING 2-KSK key bundle**: stores only TWO RLWE automorphism key-switching keys —
`ksk5` for `τ_5` and `kskNeg` for `τ_{2d - 1}` — which together generate the full Galois group
`(ZMod (2 * d))ˣ` for `d = 2^m` (`2 ≤ m`). -/
@[ext]
structure InspiRINGKeyBundle (d q ℓ : ℕ) where
  /-- Key-switching key from `τ_5(s)` back to `s`. -/
  ksk5 : RLWEKeySwitchKey d q ℓ
  /-- Key-switching key from `τ_{2d - 1}(s)` back to `s`. -/
  kskNeg : RLWEKeySwitchKey d q ℓ

/-- Equivalence between `InspiRINGKeyBundle d q ℓ` and a pair of `RLWEKeySwitchKey d q ℓ`. -/
@[expose] def InspiRINGKeyBundle.toProdEquiv (d q ℓ : ℕ) :
    InspiRINGKeyBundle d q ℓ ≃ RLWEKeySwitchKey d q ℓ × RLWEKeySwitchKey d q ℓ where
  toFun kb := (kb.ksk5, kb.kskNeg)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {d q ℓ : ℕ} [NeZero q] : Fintype (InspiRINGKeyBundle d q ℓ) :=
  Fintype.ofEquiv _ (InspiRINGKeyBundle.toProdEquiv d q ℓ).symm

instance {d q ℓ : ℕ} : Nonempty (InspiRINGKeyBundle d q ℓ) :=
  ⟨⟨fun _ => 0, fun _ => 0⟩⟩

instance {d q ℓ : ℕ} : DecidableEq (InspiRINGKeyBundle d q ℓ) := fun a b =>
  decidable_of_iff (a.ksk5 = b.ksk5 ∧ a.kskNeg = b.kskNeg)
    ⟨fun ⟨h1, h2⟩ => InspiRINGKeyBundle.ext h1 h2, fun h => by subst h; exact ⟨rfl, rfl⟩⟩

/-- Predicate stating that `kb` is a valid base-`2^b` InspiRING 2-KSK key bundle for secret `s`
with integer KSK error polynomials `(e5, eNeg)`. -/
@[expose] def IsInspiRINGKeyBundle {m q ℓ : ℕ} (b_dec : ℕ)
    (s : Negacyclic (ZMod q) (2 ^ m)) (kb : InspiRINGKeyBundle (2 ^ m) q ℓ)
    (e5 eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m)) : Prop :=
  (∀ j : Fin ℓ,
    rlwePhase s (kb.ksk5 j) =
      (2 ^ (j.val * b_dec) : ZMod q) • galoisAutomorph (two_pow_ne_zero m) 5 odd_five s +
        castPoly (e5 j)) ∧
  (∀ j : Fin ℓ,
    rlwePhase s (kb.kskNeg j) =
      (2 ^ (j.val * b_dec) : ZMod q) •
        galoisAutomorph (two_pow_ne_zero m) (2 * 2 ^ m - 1)
          (odd_two_mul_two_pow_sub_one m) s +
        castPoly (eNeg j))

/-- Horner `⟨5⟩`-automorphism accumulation chain of depth `steps`: applies `rlweAutomorphKS` for
`τ_5` sequentially `steps` times, accumulating `∑_{e=0}^{steps} τ_{5^e}(ct)` with only `steps`
total key-switching noise terms. -/
@[expose] def fiveChainSteps {d q : ℕ} (hd : d ≠ 0) (b_dec ℓ : ℕ)
    (ksk5 : RLWEKeySwitchKey d q ℓ) (ct : RLWECt d q) : ℕ → RLWECt d q
  | 0 => ct
  | n + 1 =>
      ct + rlweAutomorphKS hd b_dec ℓ 5 odd_five ksk5 (fiveChainSteps hd b_dec ℓ ksk5 ct n)

/-- Exact integer key-switching noise accumulated by `fiveChainSteps` over `ℤ`. -/
@[expose] def fiveChainNoise {d q : ℕ} (hd : d ≠ 0) (b_dec ℓ : ℕ)
    (ksk5 : RLWEKeySwitchKey d q ℓ) (e5 : Fin ℓ → Negacyclic ℤ d) (ct : RLWECt d q) :
    ℕ → Negacyclic ℤ d
  | 0 => 0
  | n + 1 =>
      let prevCt := fiveChainSteps hd b_dec ℓ ksk5 ct n
      let prevErr := fiveChainNoise hd b_dec ℓ ksk5 e5 ct n
      galoisAutomorph hd 5 odd_five prevErr +
        ksNoise (polyDecomp b_dec ℓ (galoisAutomorph hd 5 odd_five prevCt.1)) e5

/-- Exact decryption phase of `fiveChainSteps` after `steps` iterations. -/
theorem fiveChainSteps_phase {m q ℓ : ℕ} [NeZero q] (b_dec : ℕ) (hq : q ≤ 2 ^ (ℓ * b_dec))
    (s : Negacyclic (ZMod q) (2 ^ m)) (ksk5 : RLWEKeySwitchKey (2 ^ m) q ℓ)
    (e5 : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hksk5 : ∀ j : Fin ℓ,
      rlwePhase s (ksk5 j) =
        (2 ^ (j.val * b_dec) : ZMod q) • galoisAutomorph (two_pow_ne_zero m) 5 odd_five s +
          castPoly (e5 j))
    (ct : RLWECt (2 ^ m) q) (steps : ℕ) :
    rlwePhase s (fiveChainSteps (two_pow_ne_zero m) b_dec ℓ ksk5 ct steps) =
      (∑ e : Fin (steps + 1),
        galoisAutomorph (two_pow_ne_zero m) (5 ^ e.val) (odd_five.pow) (rlwePhase s ct)) -
        castPoly (fiveChainNoise (two_pow_ne_zero m) b_dec ℓ ksk5 e5 ct steps) := by
  have hd := two_pow_ne_zero m
  induction steps with
  | zero =>
    simp [fiveChainSteps, fiveChainNoise]
  | succ n ih =>
    simp only [fiveChainSteps, fiveChainNoise, rlwePhase_add]
    have hks_eq :
        rlwePhase s (rlweAutomorphKS hd b_dec ℓ 5 odd_five ksk5
          (fiveChainSteps hd b_dec ℓ ksk5 ct n)) =
        galoisAutomorph hd 5 odd_five
          (rlwePhase s (fiveChainSteps hd b_dec ℓ ksk5 ct n)) -
          castPoly (ksNoise (polyDecomp b_dec ℓ
            (galoisAutomorph hd 5 odd_five (fiveChainSteps hd b_dec ℓ ksk5 ct n).1)) e5) := by
      rw [rlweAutomorphKS_phase_eq hd b_dec ℓ hq 5 odd_five s ksk5
        (fun j => castPoly (e5 j)) hksk5]
      simp only [ksNoise, map_sum, map_mul]
    rw [hks_eq, ih, map_sub, map_sum, ← castPoly_galoisAutomorph, map_add]
    have hsum :
        (∑ e : Fin (n + 2),
          galoisAutomorph hd (5 ^ e.val) odd_five.pow (rlwePhase s ct)) =
        rlwePhase s ct +
          ∑ e : Fin (n + 1),
            galoisAutomorph hd 5 odd_five
              (galoisAutomorph hd (5 ^ e.val) odd_five.pow (rlwePhase s ct)) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, galoisAutomorph_one_eq_id, Fin.val_succ]
      congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [galoisAutomorph_comp]
      exact galoisAutomorph_congr hd _ _ (by rw [pow_succ']) _
    rw [hsum]
    ring

/-- Linear-in-`steps` `ℓ_∞` noise bound for `fiveChainNoise` using the `ℓ_∞` isometry of `τ_5`. -/
theorem abs_fiveChainNoise_le {m q ℓ B_u B_ksk : ℕ} (b_dec : ℕ) (hBu : 2 ^ b_dec ≤ B_u)
    (ksk5 : RLWEKeySwitchKey (2 ^ m) q ℓ) (e5 : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (he5 : ∀ j i, |(e5 j).coeffs i| ≤ B_ksk) (ct : RLWECt (2 ^ m) q) (steps : ℕ)
    (i : Fin (2 ^ m)) :
    |(fiveChainNoise (two_pow_ne_zero m) b_dec ℓ ksk5 e5 ct steps).coeffs i| ≤
      steps * (ℓ * 2 ^ m * B_u * B_ksk) := by
  have hd := two_pow_ne_zero m
  induction steps generalizing i with
  | zero =>
    simp [fiveChainNoise]
  | succ n ih =>
    simp only [fiveChainNoise, Negacyclic.coeffs_add, Pi.add_apply]
    have hrot :
        |(galoisAutomorph hd 5 odd_five
          (fiveChainNoise hd b_dec ℓ ksk5 e5 ct n)).coeffs i| ≤
        (n : ℤ) * (ℓ * 2 ^ m * B_u * B_ksk) :=
      abs_galoisAutomorph_le hd odd_five (odd_coprime_two_pow odd_five) ih i
    have hks :
        |(ksNoise (polyDecomp b_dec ℓ
          (galoisAutomorph hd 5 odd_five (fiveChainSteps hd b_dec ℓ ksk5 ct n).1)) e5).coeffs i| ≤
        ℓ * 2 ^ m * B_u * B_ksk :=
      abs_ksNoise_le
        (fun j r => (abs_polyDecomp_le b_dec ℓ _ j r).trans (Int.ofNat_le.mpr hBu)) he5 i
    calc
      |(galoisAutomorph hd 5 odd_five
            (fiveChainNoise hd b_dec ℓ ksk5 e5 ct n)).coeffs i +
          (ksNoise (polyDecomp b_dec ℓ
            (galoisAutomorph hd 5 odd_five (fiveChainSteps hd b_dec ℓ ksk5 ct n).1)) e5).coeffs i|
          ≤ |(galoisAutomorph hd 5 odd_five
                (fiveChainNoise hd b_dec ℓ ksk5 e5 ct n)).coeffs i| +
            |(ksNoise (polyDecomp b_dec ℓ
                (galoisAutomorph hd 5 odd_five (fiveChainSteps hd b_dec ℓ ksk5 ct n).1)) e5).coeffs
                i| := abs_add_le _ _
      _ ≤ (n : ℤ) * (ℓ * 2 ^ m * B_u * B_ksk) + ℓ * 2 ^ m * B_u * B_ksk := add_le_add hrot hks
      _ = ((n + 1 : ℕ) : ℤ) * (ℓ * 2 ^ m * B_u * B_ksk) := by push_cast; ring

/-- **2-KSK Galois Trace Chain (`traceChain2KSK`)**: applies `rlweAutomorphKS` for `τ_5`
`(d / 2 - 1)` times sequentially to form the `⟨5⟩`-sum, then adds `rlweAutomorphKS` for
`τ_{2d - 1}` to form the full `(ZMod (2 * d))ˣ`-trace using ONLY `kb.ksk5` and `kb.kskNeg`. -/
@[expose] def traceChain2KSK {m q ℓ : ℕ} (b_dec : ℕ)
    (kb : InspiRINGKeyBundle (2 ^ m) q ℓ) (ct : RLWECt (2 ^ m) q) : RLWECt (2 ^ m) q :=
  let sum5 := fiveChainSteps (two_pow_ne_zero m) b_dec ℓ kb.ksk5 ct (2 ^ m / 2 - 1)
  sum5 + rlweAutomorphKS (two_pow_ne_zero m) b_dec ℓ (2 * 2 ^ m - 1)
    (odd_two_mul_two_pow_sub_one m) kb.kskNeg sum5

/-- Exact integer key-switching noise polynomial accumulated by `traceChain2KSK`. -/
@[expose] def traceChain2KSKNoise {m q ℓ : ℕ} (b_dec : ℕ)
    (kb : InspiRINGKeyBundle (2 ^ m) q ℓ) (e5 eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (ct : RLWECt (2 ^ m) q) : Negacyclic ℤ (2 ^ m) :=
  let hd := two_pow_ne_zero m
  let sum5 := fiveChainSteps hd b_dec ℓ kb.ksk5 ct (2 ^ m / 2 - 1)
  let err5 := fiveChainNoise hd b_dec ℓ kb.ksk5 e5 ct (2 ^ m / 2 - 1)
  let hneg := odd_two_mul_two_pow_sub_one m
  err5 + galoisAutomorph hd (2 * 2 ^ m - 1) hneg err5 +
    ksNoise (polyDecomp b_dec ℓ (galoisAutomorph hd (2 * 2 ^ m - 1) hneg sum5.1)) eNeg

private lemma two_pow_div_two_sub_one_add_one {m : ℕ} (hm : 2 ≤ m) :
    2 ^ m / 2 - 1 + 1 = 2 ^ m / 2 := by
  have hge : 4 ≤ 2 ^ m := le_trans (by norm_num) (Nat.pow_le_pow_right (by decide) hm)
  omega

private lemma two_mul_two_pow_div_two_sub_one_add_one {m : ℕ} (hm : 2 ≤ m) :
    (2 ^ m / 2 - 1) + (2 ^ m / 2 - 1) + 1 = 2 ^ m - 1 := by
  have hge : 4 ≤ 2 ^ m := le_trans (by norm_num) (Nat.pow_le_pow_right (by decide) hm)
  have heven : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
  omega

/-- **Exact phase identity for `traceChain2KSK`**: for `d = 2^m` (`2 ≤ m`) and `q ≤ 2^(ℓ * b)`,
`traceChain2KSK` evaluates the full Galois trace `(2^m : ZMod q) • (rlwePhase s ct)_0` minus
`castPoly (traceChain2KSKNoise ...)`. -/
theorem traceChain2KSK_phase {m q ℓ : ℕ} [NeZero q] (hm : 2 ≤ m) (b_dec : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b_dec)) (s : Negacyclic (ZMod q) (2 ^ m))
    (kb : InspiRINGKeyBundle (2 ^ m) q ℓ) (e5 eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hkb : IsInspiRINGKeyBundle b_dec s kb e5 eNeg) (ct : RLWECt (2 ^ m) q) :
    rlwePhase s (traceChain2KSK b_dec kb ct) =
      (2 ^ m : ZMod q) • algebraMap (ZMod q) (Negacyclic (ZMod q) (2 ^ m))
          ((rlwePhase s ct).coeffs ⟨0, Nat.pos_of_ne_zero (two_pow_ne_zero m)⟩) -
        castPoly (traceChain2KSKNoise b_dec kb e5 eNeg ct) := by
  have hd := two_pow_ne_zero m
  have hneg := odd_two_mul_two_pow_sub_one m
  have hstep : 2 ^ m / 2 - 1 + 1 = 2 ^ m / 2 := two_pow_div_two_sub_one_add_one hm
  let sum5 := fiveChainSteps hd b_dec ℓ kb.ksk5 ct (2 ^ m / 2 - 1)
  let err5 := fiveChainNoise hd b_dec ℓ kb.ksk5 e5 ct (2 ^ m / 2 - 1)
  have hsum5_phase :
      rlwePhase s sum5 =
        (∑ e : Fin (2 ^ m / 2),
          galoisAutomorph hd (5 ^ e.val) odd_five.pow (rlwePhase s ct)) - castPoly err5 := by
    have h := fiveChainSteps_phase b_dec hq s kb.ksk5 e5 hkb.1 ct (2 ^ m / 2 - 1)
    rw [h]
    congr 1
    exact Fin.sum_congr'
      (fun e : Fin (2 ^ m / 2) => galoisAutomorph hd (5 ^ e.val) odd_five.pow (rlwePhase s ct))
      hstep
  have hks_neg :
      rlwePhase s (rlweAutomorphKS hd b_dec ℓ (2 * 2 ^ m - 1) hneg kb.kskNeg sum5) =
        galoisAutomorph hd (2 * 2 ^ m - 1) hneg (rlwePhase s sum5) -
          castPoly (ksNoise (polyDecomp b_dec ℓ
            (galoisAutomorph hd (2 * 2 ^ m - 1) hneg sum5.1)) eNeg) := by
    rw [rlweAutomorphKS_phase_eq hd b_dec ℓ hq (2 * 2 ^ m - 1) hneg s kb.kskNeg
      (fun j => castPoly (eNeg j)) hkb.2 sum5]
    simp only [ksNoise, map_sum, map_mul]
  have htrace_eq :
      (∑ e : Fin (2 ^ m / 2),
          galoisAutomorph hd (5 ^ e.val) odd_five.pow (rlwePhase s ct)) +
        galoisAutomorph hd (2 * 2 ^ m - 1) hneg
          (∑ e : Fin (2 ^ m / 2),
            galoisAutomorph hd (5 ^ e.val) odd_five.pow (rlwePhase s ct)) =
      (2 ^ m : ZMod q) • algebraMap (ZMod q) (Negacyclic (ZMod q) (2 ^ m))
          ((rlwePhase s ct).coeffs ⟨0, Nat.pos_of_ne_zero hd⟩) := by
    rw [← sum_galoisAutomorph_five_neg_eq_const hm (rlwePhase s ct), Fin.sum_univ_two, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun e _ => ?_
      exact galoisAutomorph_congr hd _ _ (by simp) _
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [galoisAutomorph_comp]
      exact galoisAutomorph_congr hd _ _ (by simp [mul_comm]) _
  simp only [traceChain2KSK, traceChain2KSKNoise, rlwePhase_add]
  change rlwePhase s sum5 +
      rlwePhase s (rlweAutomorphKS hd b_dec ℓ (2 * 2 ^ m - 1) hneg kb.kskNeg sum5) = _
  rw [hks_neg, hsum5_phase, map_sub, ← castPoly_galoisAutomorph, map_add, map_add]
  rw [← htrace_eq]
  ring

/-- **Linear-in-`d` `ℓ_∞` noise bound for `traceChain2KSK`**:
`‖traceChain2KSKNoise‖_∞ ≤ (2^m - 1) * ℓ * 2^m * B_u * B_ksk` for `2 ≤ m`. -/
theorem abs_traceChain2KSKNoise_le {m q ℓ B_u B_ksk : ℕ} (hm : 2 ≤ m) (b_dec : ℕ)
    (hBu : 2 ^ b_dec ≤ B_u) (kb : InspiRINGKeyBundle (2 ^ m) q ℓ)
    (e5 eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (he5 : ∀ j i, |(e5 j).coeffs i| ≤ B_ksk) (heNeg : ∀ j i, |(eNeg j).coeffs i| ≤ B_ksk)
    (ct : RLWECt (2 ^ m) q) (i : Fin (2 ^ m)) :
    |(traceChain2KSKNoise b_dec kb e5 eNeg ct).coeffs i| ≤
      (2 ^ m - 1 : ℕ) * (ℓ * 2 ^ m * B_u * B_ksk) := by
  have hd := two_pow_ne_zero m
  have hneg := odd_two_mul_two_pow_sub_one m
  let Bks : ℤ := ℓ * 2 ^ m * B_u * B_ksk
  let err5 := fiveChainNoise hd b_dec ℓ kb.ksk5 e5 ct (2 ^ m / 2 - 1)
  let sum5 := fiveChainSteps hd b_dec ℓ kb.ksk5 ct (2 ^ m / 2 - 1)
  let errNeg := ksNoise (polyDecomp b_dec ℓ (galoisAutomorph hd (2 * 2 ^ m - 1) hneg sum5.1)) eNeg
  have herr5 : ∀ r : Fin (2 ^ m), |err5.coeffs r| ≤ ((2 ^ m / 2 - 1 : ℕ) : ℤ) * Bks :=
    fun r => abs_fiveChainNoise_le b_dec hBu kb.ksk5 e5 he5 ct (2 ^ m / 2 - 1) r
  have hrot : |(galoisAutomorph hd (2 * 2 ^ m - 1) hneg err5).coeffs i| ≤
      ((2 ^ m / 2 - 1 : ℕ) : ℤ) * Bks :=
    abs_galoisAutomorph_le hd hneg (odd_coprime_two_pow hneg) herr5 i
  have hks : |errNeg.coeffs i| ≤ Bks :=
    abs_ksNoise_le
      (fun j r => (abs_polyDecomp_le b_dec ℓ _ j r).trans (Int.ofNat_le.mpr hBu)) heNeg i
  have hcount :
      (((2 ^ m / 2 - 1 : ℕ) + (2 ^ m / 2 - 1 : ℕ) + 1 : ℕ) : ℤ) = ((2 ^ m - 1 : ℕ) : ℤ) :=
    congrArg Nat.cast (two_mul_two_pow_div_two_sub_one_add_one hm)
  have hsum_le :
      ((2 ^ m / 2 - 1 : ℕ) : ℤ) * Bks + ((2 ^ m / 2 - 1 : ℕ) : ℤ) * Bks + Bks =
        ((2 ^ m - 1 : ℕ) : ℤ) * Bks := by rw [← hcount]; push_cast; ring
  change |(err5 + galoisAutomorph hd (2 * 2 ^ m - 1) hneg err5 + errNeg).coeffs i| ≤ _
  simp only [Negacyclic.coeffs_add, Pi.add_apply]
  linarith [abs_add_le (err5.coeffs i + (galoisAutomorph hd (2 * 2 ^ m - 1) hneg err5).coeffs i)
      (errNeg.coeffs i),
    abs_add_le (err5.coeffs i) ((galoisAutomorph hd (2 * 2 ^ m - 1) hneg err5).coeffs i), herr5 i]

/-! ## Section 3: Offline CRS Preprocessing and NTT-Free Online Packing -/

private theorem rlwePhase_sum {d q : ℕ} {ι : Type*} (S : Finset ι)
    (s : Negacyclic (ZMod q) d) (f : ι → RLWECt d q) :
    rlwePhase s (∑ i ∈ S, f i) = ∑ i ∈ S, rlwePhase s (f i) :=
  map_sum (⟨⟨rlwePhase s, rlwePhase_zero s⟩, rlwePhase_add s⟩ :
    RLWECt d q →+ Negacyclic (ZMod q) d) f S

/-- **Offline CRS preprocessing (`preprocessPack`)**: depends ONLY on the CRS LWE masks
`a : Fin (2^m) → Fin (2^m) → ZMod q` and the 2-KSK key bundle `kb` — NEVER on online LWE bodies
`b`. Runs `traceChain2KSK` on `((2^m)⁻¹ • negacyclicRev (a i), 0)`, multiplies slot `i` by `X^i`,
and sums into the preprocessed `(A_pack, B_mask)`. -/
@[expose] def preprocessPack {m q ℓ : ℕ} (b_dec : ℕ)
    (a : Fin (2 ^ m) → Fin (2 ^ m) → ZMod q)
    (kb : InspiRINGKeyBundle (2 ^ m) q ℓ) : RLWECt (2 ^ m) q :=
  ∑ i : Fin (2 ^ m),
    let ct0 : RLWECt (2 ^ m) q := ((2 ^ m : ZMod q)⁻¹ • negacyclicRev (a i), 0)
    let ct_tr := traceChain2KSK b_dec kb ct0
    (negacyclicMonomial (two_pow_ne_zero m) i.val * ct_tr.1,
      negacyclicMonomial (two_pow_ne_zero m) i.val * ct_tr.2)

/-- **NTT-free online InspiRING packing (`inspiringPack`)**: combines offline preprocessed
`(A_pack, B_mask)` with online LWE bodies `b : Fin d → ZMod q` using a single polynomial addition
— zero NTTs, zero polynomial multiplications, and zero key-switches online. -/
@[expose] def inspiringPack {d q : ℕ} (pre : RLWECt d q) (b : Fin d → ZMod q) : RLWECt d q :=
  (pre.1, Negacyclic.ofCoeffs b + pre.2)

@[simp] theorem inspiringPack_fst {d q : ℕ} (pre : RLWECt d q) (b : Fin d → ZMod q) :
    (inspiringPack pre b).1 = pre.1 := rfl

@[simp] theorem inspiringPack_snd {d q : ℕ} (pre : RLWECt d q) (b : Fin d → ZMod q) :
    (inspiringPack pre b).2 = Negacyclic.ofCoeffs b + pre.2 := rfl

theorem rlwePhase_inspiringPack {d q : ℕ} (s : Negacyclic (ZMod q) d)
    (pre : RLWECt d q) (b : Fin d → ZMod q) :
    rlwePhase s (inspiringPack pre b) = Negacyclic.ofCoeffs b + rlwePhase s pre := by
  simp only [inspiringPack, rlwePhase]
  ring

/-- Exact integer packing noise polynomial over `Negacyclic ℤ (2^m)` induced by `preprocessPack`
(independent of the online bodies `b`). -/
@[expose] def inspiringPackNoise {m q ℓ : ℕ} (b_dec : ℕ)
    (a : Fin (2 ^ m) → Fin (2 ^ m) → ZMod q)
    (kb : InspiRINGKeyBundle (2 ^ m) q ℓ)
    (e5 eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m)) : Negacyclic ℤ (2 ^ m) :=
  -∑ i : Fin (2 ^ m),
    negacyclicMonomial (two_pow_ne_zero m) i.val *
      traceChain2KSKNoise b_dec kb e5 eNeg ((2 ^ m : ZMod q)⁻¹ • negacyclicRev (a i), 0)

/-- Closed-form `ℓ_∞` packing noise bound `d * (d - 1) * ℓ * d * B_u * B_ksk` for `d = 2^m`. -/
@[expose] def inspiringPackNoiseBound (m ℓ B_u B_ksk : ℕ) : ℕ :=
  2 ^ m * (2 ^ m - 1) * ℓ * 2 ^ m * B_u * B_ksk

/-- **Exact InspiRING packed-phase identity**: for `d = 2^m` (`2 ≤ m`), odd modulus `q`, and
`q ≤ 2^(ℓ * b)`, packing `(a, b)` via `preprocessPack` + `inspiringPack` yields decryption phase
`ofCoeffs (fun i => b i - a i ⬝ᵥ s.coeffs) + castPoly (inspiringPackNoise ...)`. -/
theorem inspiringPack_phase {m q ℓ : ℕ} [NeZero q] (hm : 2 ≤ m) (hq_odd : Odd q)
    (b_dec : ℕ) (hq_decomp : q ≤ 2 ^ (ℓ * b_dec))
    (s : Negacyclic (ZMod q) (2 ^ m)) (kb : InspiRINGKeyBundle (2 ^ m) q ℓ)
    (e5 eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hkb : IsInspiRINGKeyBundle b_dec s kb e5 eNeg)
    (a : Fin (2 ^ m) → Fin (2 ^ m) → ZMod q) (b : Fin (2 ^ m) → ZMod q) :
    rlwePhase s (inspiringPack (preprocessPack b_dec a kb) b) =
      Negacyclic.ofCoeffs (fun i => b i - a i ⬝ᵥ s.coeffs) +
        castPoly (inspiringPackNoise b_dec a kb e5 eNeg) := by
  have hd := two_pow_ne_zero m
  have hinv : (2 ^ m : ZMod q) * (2 ^ m : ZMod q)⁻¹ = 1 := two_pow_mul_inv_eq_one_of_odd hq_odd
  have hpre :
      rlwePhase s (preprocessPack b_dec a kb) =
        Negacyclic.ofCoeffs (fun i => -(a i ⬝ᵥ s.coeffs)) +
          castPoly (inspiringPackNoise b_dec a kb e5 eNeg) := by
    rw [preprocessPack, rlwePhase_sum]
    have hterm : ∀ i : Fin (2 ^ m),
        rlwePhase s
          (negacyclicMonomial hd i.val *
              (traceChain2KSK b_dec kb ((2 ^ m : ZMod q)⁻¹ • negacyclicRev (a i), 0)).1,
            negacyclicMonomial hd i.val *
              (traceChain2KSK b_dec kb ((2 ^ m : ZMod q)⁻¹ • negacyclicRev (a i), 0)).2) =
        (-(a i ⬝ᵥ s.coeffs)) • negacyclicMonomial hd i.val -
          castPoly (negacyclicMonomial hd i.val *
            traceChain2KSKNoise b_dec kb e5 eNeg
              ((2 ^ m : ZMod q)⁻¹ • negacyclicRev (a i), 0)) := by
      intro i
      rw [rlwePhase_mul_const, traceChain2KSK_phase hm b_dec hq_decomp s kb e5 eNeg hkb]
      have hct0 :
          (rlwePhase s ((2 ^ m : ZMod q)⁻¹ • negacyclicRev (a i), 0)).coeffs
              ⟨0, Nat.pos_of_ne_zero hd⟩ =
            -((2 ^ m : ZMod q)⁻¹ * (a i ⬝ᵥ s.coeffs)) := by
        simp only [rlwePhase, zero_sub, smul_mul_assoc, Negacyclic.coeffs_neg,
          Negacyclic.coeffs_smul, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
          coeffs_zero_negacyclicRev_mul hd]
      have hcast_mon :
          castPoly (q := q) (negacyclicMonomial hd i.val) = negacyclicMonomial hd i.val :=
        mapPoly_negacyclicMonomial (Int.castRingHom (ZMod q)) hd i.val
      rw [hct0, mul_sub, map_mul, hcast_mon]
      congr 1
      rw [Algebra.algebraMap_eq_smul_one, smul_smul, mul_neg, ← mul_assoc, hinv, one_mul,
        mul_smul_comm, mul_one]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, inspiringPackNoise, map_neg, map_sum, sub_eq_add_neg]
    congr 1
    simpa only [Negacyclic.coeffs_ofCoeffs] using
      (eq_sum_coeffs_smul_negacyclicMonomial hd
        (Negacyclic.ofCoeffs (fun i : Fin (2 ^ m) => -(a i ⬝ᵥ s.coeffs)))).symm
  rw [rlwePhase_inspiringPack, hpre, ← add_assoc]
  congr 1
  ext i
  simp [sub_eq_add_neg]

/-- **Explicit `ℓ_∞` noise growth bound for InspiRING packing**:
`‖inspiringPackNoise‖_∞ ≤ 2^m * (2^m - 1) * ℓ * 2^m * B_u * B_ksk` whenever `2^b ≤ B_u` and
both KSK error vectors are bounded by `B_ksk`. -/
theorem abs_inspiringPack_noise_le {m q ℓ B_u B_ksk : ℕ} (hm : 2 ≤ m) (b_dec : ℕ)
    (hBu : 2 ^ b_dec ≤ B_u) (a : Fin (2 ^ m) → Fin (2 ^ m) → ZMod q)
    (kb : InspiRINGKeyBundle (2 ^ m) q ℓ) (e5 eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (he5 : ∀ j i, |(e5 j).coeffs i| ≤ B_ksk) (heNeg : ∀ j i, |(eNeg j).coeffs i| ≤ B_ksk)
    (i : Fin (2 ^ m)) :
    |(inspiringPackNoise b_dec a kb e5 eNeg).coeffs i| ≤
      inspiringPackNoiseBound m ℓ B_u B_ksk := by
  have hd := two_pow_ne_zero m
  simp only [inspiringPackNoise, Negacyclic.coeffs_neg, Pi.neg_apply, abs_neg,
    Negacyclic.coeffs_sum, Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ =>
    abs_negacyclicMonomial_mul_le hd j.val
      (abs_traceChain2KSKNoise_le hm b_dec hBu kb e5 eNeg he5 heNeg _) i).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inspiringPackNoiseBound]
  push_cast
  exact le_of_eq (by ring)

/-- Combined phase and `ℓ_∞` noise bound theorem for downstream callers (`ReInsPIRe`). -/
theorem inspiringPack_phase_and_noise_le {m q ℓ B_u B_ksk : ℕ} [NeZero q] (hm : 2 ≤ m)
    (hq_odd : Odd q) (b_dec : ℕ) (hq_decomp : q ≤ 2 ^ (ℓ * b_dec)) (hBu : 2 ^ b_dec ≤ B_u)
    (s : Negacyclic (ZMod q) (2 ^ m)) (kb : InspiRINGKeyBundle (2 ^ m) q ℓ)
    (e5 eNeg : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hkb : IsInspiRINGKeyBundle b_dec s kb e5 eNeg)
    (he5 : ∀ j i, |(e5 j).coeffs i| ≤ B_ksk) (heNeg : ∀ j i, |(eNeg j).coeffs i| ≤ B_ksk)
    (a : Fin (2 ^ m) → Fin (2 ^ m) → ZMod q) (b : Fin (2 ^ m) → ZMod q) :
    let e_pack := inspiringPackNoise b_dec a kb e5 eNeg
    rlwePhase s (inspiringPack (preprocessPack b_dec a kb) b) =
      Negacyclic.ofCoeffs (fun i => b i - a i ⬝ᵥ s.coeffs) + castPoly e_pack ∧
    ∀ i : Fin (2 ^ m), |e_pack.coeffs i| ≤ inspiringPackNoiseBound m ℓ B_u B_ksk :=
  ⟨inspiringPack_phase hm hq_odd b_dec hq_decomp s kb e5 eNeg hkb a b,
    abs_inspiringPack_noise_le hm b_dec hBu a kb e5 eNeg he5 heNeg⟩

/-! ## Section 4: Security — Automorphism Circular Security & Query Indistinguishability -/

/-- Extract `Q` scalar LWE query ciphertexts `(a_r, b_r)` from a rank-1 `Q × 1` Module-LWE pair
`(A, B)` by applying `negacyclicRevInv` to each mask polynomial `A r 0`, taking the constant
coefficient `B r 0`, and shifting by query plaintext vector `msg : Fin Q → ZMod q`. -/
@[expose] def extractLWEQueries {d Q q : ℕ} (hd : d ≠ 0) (msg : Fin Q → ZMod q)
    (p : Matrix (Fin Q) (Fin 1) (Fin d → ZMod q) × (Fin Q → Fin d → ZMod q)) :
    (Fin Q → Fin d → ZMod q) × (Fin Q → ZMod q) :=
  (fun r => negacyclicRevInv (p.1 r 0),
    fun r => p.2 r ⟨0, Nat.pos_of_ne_zero hd⟩ + msg r)

private def maskMatrixEquiv (Q d q : ℕ) :
    Matrix (Fin Q) (Fin 1) (Fin d → ZMod q) ≃ (Fin Q → Fin d → ZMod q) where
  toFun A r := negacyclicRevInv (A r 0)
  invFun a := Matrix.of fun r _ => (negacyclicRev (a r)).coeffs
  left_inv A := by
    ext r j i
    rw [Fin.eq_zero j]
    simpa only [Matrix.of_apply, Negacyclic.coeffs_ofCoeffs] using
      congrArg (fun p : Negacyclic (ZMod q) d => p.coeffs i)
        (negacyclicRev_negacyclicRevInv (Negacyclic.ofCoeffs (A r 0)))
  right_inv a := by
    funext r i
    simpa only [Matrix.of_apply] using congrFun (negacyclicRevInv_coeffs_negacyclicRev (a r)) i

private theorem uniform_map_eval_zero_add {d Q q : ℕ} [NeZero q] (hd : d ≠ 0)
    (msg : Fin Q → ZMod q) :
    (PMF.uniformOfFintype (Fin Q → Fin d → ZMod q)).map
        (fun u r => u r ⟨0, Nat.pos_of_ne_zero hd⟩ + msg r) =
      PMF.uniformOfFintype (Fin Q → ZMod q) := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  let splitVec : (Fin Q → Fin (d' + 1) → ZMod q) ≃
      (Fin Q → ZMod q) × (Fin Q → Fin d' → ZMod q) :=
    { toFun := fun u => (fun r => u r 0, fun r j => u r j.succ)
      invFun := fun p r => Fin.cons (p.1 r) (p.2 r)
      left_inv := fun u => funext fun r => funext fun i =>
        Fin.cases rfl (fun _ => rfl) i
      right_inv := fun ⟨_, _⟩ =>
        Prod.ext (funext fun _ => rfl) (funext fun _ => funext fun _ => rfl) }
  have h1 : (PMF.uniformOfFintype (Fin Q → Fin (d' + 1) → ZMod q)).map splitVec =
      PMF.uniformOfFintype ((Fin Q → ZMod q) × (Fin Q → Fin d' → ZMod q)) :=
    PMF.uniformOfFintype_map_equiv splitVec
  have h2 :
      (PMF.uniformOfFintype ((Fin Q → ZMod q) × (Fin Q → Fin d' → ZMod q))).map
          (fun p => p.1 + msg) =
        PMF.uniformOfFintype (Fin Q → ZMod q) := by
    rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
    have hinner :
        ((PMF.uniformOfFintype (Fin Q → ZMod q)).bind fun v =>
          ((PMF.uniformOfFintype (Fin Q → Fin d' → ZMod q)).map (fun w => (v, w))).map
            (fun p => p.1 + msg)) =
        (PMF.uniformOfFintype (Fin Q → ZMod q)).bind fun v => PMF.pure (v + msg) := by
      refine congrArg (PMF.bind _) (funext fun v => ?_)
      rw [PMF.map_comp]
      exact PMF.map_const (PMF.uniformOfFintype _) (v + msg)
    rw [hinner]
    exact PMF.uniformOfFintype_map_equiv (Equiv.addRight msg)
  rw [← h2, ← h1, PMF.map_comp]; rfl

/-- Pushing forward uniform rank-1 `(A, B)` under `extractLWEQueries hd msg` produces the exact
uniform distribution on LWE queries `(a, b)`, completely independent of `msg`. -/
theorem extractLWEQueries_uniform_eq {d Q q : ℕ} [NeZero q] (hd : d ≠ 0) (msg : Fin Q → ZMod q) :
    (PMF.uniformOfFintype
        (Matrix (Fin Q) (Fin 1) (Fin d → ZMod q) × (Fin Q → Fin d → ZMod q))).map
        (extractLWEQueries hd msg) =
      PMF.uniformOfFintype ((Fin Q → Fin d → ZMod q) × (Fin Q → ZMod q)) := by
  rw [← PMF.uniformOfFintype_prod, ← PMF.uniformOfFintype_prod]
  have hA :
      (PMF.uniformOfFintype (Matrix (Fin Q) (Fin 1) (Fin d → ZMod q))).map
          (maskMatrixEquiv Q d q) =
        PMF.uniformOfFintype (Fin Q → Fin d → ZMod q) :=
    PMF.uniformOfFintype_map_equiv (maskMatrixEquiv Q d q)
  have hB := uniform_map_eval_zero_add (Q := Q) (q := q) hd msg
  conv_rhs => rw [← hA, ← hB]
  simp only [pmf_norm, extractLWEQueries, maskMatrixEquiv, Equiv.coe_fn_mk]

/-- Distribution of a single RLWE key-switching key encrypting `2^(j * b) • s_in` under `s`. -/
@[expose] noncomputable def inspiringKskLaw {d q : ℕ} [NeZero q] (b_dec ℓ : ℕ)
    (kskErrorLaw : PMF (Negacyclic (ZMod q) d))
    (s s_in : Negacyclic (ZMod q) d) : PMF (RLWEKeySwitchKey d q ℓ) :=
  PMF.pi fun j : Fin ℓ => do
    let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
    let e ← kskErrorLaw
    return (a, a * s + (2 ^ (j.val * b_dec) : ZMod q) • s_in + e)

/-- Distribution of an InspiRING 2-KSK key bundle `(ksk5, kskNeg)` for secret `s`. -/
@[expose] noncomputable def inspiringKeyBundleLaw {m q : ℕ} [NeZero q] (b_dec ℓ : ℕ)
    (kskErrorLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (s : Negacyclic (ZMod q) (2 ^ m)) : PMF (InspiRINGKeyBundle (2 ^ m) q ℓ) := do
  let ksk5 ← inspiringKskLaw b_dec ℓ kskErrorLaw s
    (galoisAutomorph (two_pow_ne_zero m) 5 odd_five s)
  let kskNeg ← inspiringKskLaw b_dec ℓ kskErrorLaw s
    (galoisAutomorph (two_pow_ne_zero m) (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s)
  return ⟨ksk5, kskNeg⟩

/-- Real joint distribution of `(kb(s), (A, A · s + e))` sharing secret `s`. -/
@[expose] noncomputable def inspiringRealBaseLaw {m Q q : ℕ} [NeZero q] (b_dec ℓ : ℕ)
    (secretLaw : PMF (Fin 1 → Fin (2 ^ m) → ZMod q))
    (kskErrorLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (queryErrorLaw : PMF (Fin Q → Fin (2 ^ m) → ZMod q)) :
    PMF (InspiRINGKeyBundle (2 ^ m) q ℓ ×
      (Matrix (Fin Q) (Fin 1) (Fin (2 ^ m) → ZMod q) × (Fin Q → Fin (2 ^ m) → ZMod q))) := do
  let s ← secretLaw
  let kb ← inspiringKeyBundleLaw b_dec ℓ kskErrorLaw (Negacyclic.ofCoeffs (s 0))
  let A ← PMF.uniformOfFintype (Matrix (Fin Q) (Fin 1) (Fin (2 ^ m) → ZMod q))
  let e ← queryErrorLaw
  return (kb, (A, ModuleLWE.sample A s e))

/-- Hybrid base distribution replacing `kb(s)` with an independent uniform key bundle while keeping
the rank-1 Module-LWE samples `(A, A · s + e)` real. -/
@[expose] noncomputable def inspiringHybridBaseLaw {m Q q : ℕ} [NeZero q] (ℓ : ℕ)
    (secretLaw : PMF (Fin 1 → Fin (2 ^ m) → ZMod q))
    (queryErrorLaw : PMF (Fin Q → Fin (2 ^ m) → ZMod q)) :
    PMF (InspiRINGKeyBundle (2 ^ m) q ℓ ×
      (Matrix (Fin Q) (Fin 1) (Fin (2 ^ m) → ZMod q) × (Fin Q → Fin (2 ^ m) → ZMod q))) := do
  let kb ← PMF.uniformOfFintype (InspiRINGKeyBundle (2 ^ m) q ℓ)
  let p ← ModuleLWE.sampleLaw secretLaw queryErrorLaw
  return (kb, p)

/-- Real client view: the 2-KSK key bundle `kb(s)` paired with `Q` encrypted LWE queries
`(a_r, a_r ⬝ᵥ s + e_r + msg_r)` under the SAME secret `s`. -/
@[expose] noncomputable def inspiringClientViewLaw {m Q q : ℕ} [NeZero q] (b_dec ℓ : ℕ)
    (secretLaw : PMF (Fin 1 → Fin (2 ^ m) → ZMod q))
    (kskErrorLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (queryErrorLaw : PMF (Fin Q → Fin (2 ^ m) → ZMod q))
    (msg : Fin Q → ZMod q) :
    PMF (InspiRINGKeyBundle (2 ^ m) q ℓ ×
      ((Fin Q → Fin (2 ^ m) → ZMod q) × (Fin Q → ZMod q))) := do
  let s ← secretLaw
  let sPoly := Negacyclic.ofCoeffs (s 0)
  let kb ← inspiringKeyBundleLaw b_dec ℓ kskErrorLaw sPoly
  let a ← PMF.uniformOfFintype (Fin Q → Fin (2 ^ m) → ZMod q)
  let e ← queryErrorLaw
  return (kb, (a, fun r =>
    a r ⬝ᵥ sPoly.coeffs + e r ⟨0, Nat.pos_of_ne_zero (two_pow_ne_zero m)⟩ + msg r))

/-- Ideal uniform view: independent uniform 2-KSK key bundle and uniform LWE query pairs. -/
@[expose] noncomputable def inspiringUniformViewLaw (m Q q ℓ : ℕ) [NeZero q] :
    PMF (InspiRINGKeyBundle (2 ^ m) q ℓ ×
      ((Fin Q → Fin (2 ^ m) → ZMod q) × (Fin Q → ZMod q))) :=
  PMF.uniformOfFintype _

private theorem sample_const_coeff_eq_dotProduct {d Q q : ℕ} (hd : d ≠ 0)
    (a : Fin Q → Fin d → ZMod q) (s : Fin 1 → Fin d → ZMod q) (e : Fin Q → Fin d → ZMod q)
    (r : Fin Q) :
    ModuleLWE.sample ((maskMatrixEquiv Q d q).symm a) s e r ⟨0, Nat.pos_of_ne_zero hd⟩ =
      a r ⬝ᵥ s 0 + e r ⟨0, Nat.pos_of_ne_zero hd⟩ := by
  have h1 : ModuleLWE.sample ((maskMatrixEquiv Q d q).symm a) s e r =
      negacyclicMul (negacyclicRev (a r)).coeffs (s 0) + e r := by
    simp [ModuleLWE.sample, moduleSISMap, maskMatrixEquiv]
  rw [h1, Pi.add_apply]
  congr 1
  exact coeffs_zero_negacyclicRev_mul_ofCoeffs hd (a r) (s 0)

/-- Pushing forward `inspiringRealBaseLaw` by `extractLWEQueries` yields `inspiringClientViewLaw`
identically. -/
theorem inspiringClientViewLaw_eq_map {m Q q : ℕ} [NeZero q] (b_dec ℓ : ℕ)
    (secretLaw : PMF (Fin 1 → Fin (2 ^ m) → ZMod q))
    (kskErrorLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (queryErrorLaw : PMF (Fin Q → Fin (2 ^ m) → ZMod q))
    (msg : Fin Q → ZMod q) :
    inspiringClientViewLaw b_dec ℓ secretLaw kskErrorLaw queryErrorLaw msg =
      (inspiringRealBaseLaw b_dec ℓ secretLaw kskErrorLaw queryErrorLaw).map
        (Prod.map id (extractLWEQueries (two_pow_ne_zero m) msg)) := by
  have hd := two_pow_ne_zero m
  unfold inspiringClientViewLaw inspiringRealBaseLaw
  simp only [pmf_norm]
  refine congrArg (PMF.bind _) (funext fun s => congrArg (PMF.bind _) (funext fun kb => ?_))
  have hA :
      PMF.uniformOfFintype (Matrix (Fin Q) (Fin 1) (Fin (2 ^ m) → ZMod q)) =
        (PMF.uniformOfFintype (Fin Q → Fin (2 ^ m) → ZMod q)).map
          (maskMatrixEquiv Q (2 ^ m) q).symm :=
    (PMF.uniformOfFintype_map_equiv (maskMatrixEquiv Q (2 ^ m) q).symm).symm
  rw [hA, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun e => ?_))
  refine congrArg PMF.pure (Prod.ext rfl (Prod.ext ?_ ?_))
  · exact ((maskMatrixEquiv Q (2 ^ m) q).apply_symm_apply a).symm
  · funext r
    simp only [Prod.map_apply, extractLWEQueries, sample_const_coeff_eq_dotProduct hd]

/-- **Concrete two-hop advantage bound**: for any distinguisher `D`, the distinguishing advantage
between `inspiringClientViewLaw` (2-KSK key bundle + encrypted LWE queries) and
`inspiringUniformViewLaw` is bounded by the sum of:
1. the circular-security decoupling advantage (`inspiringRealBaseLaw` vs `inspiringHybridBaseLaw`),
2. the rank-1 `Q × 1` `ModuleLWE.advantage`. -/
theorem inspiring_keyBundle_and_queries_advantage_le {m Q q ℓ : ℕ} [NeZero q] (b_dec : ℕ)
    (secretLaw : PMF (Fin 1 → Fin (2 ^ m) → ZMod q))
    (kskErrorLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (queryErrorLaw : PMF (Fin Q → Fin (2 ^ m) → ZMod q))
    (msg : Fin Q → ZMod q)
    (D : InspiRINGKeyBundle (2 ^ m) q ℓ ×
        ((Fin Q → Fin (2 ^ m) → ZMod q) × (Fin Q → ZMod q)) → ProbComp Bool) :
    let hd := two_pow_ne_zero m
    Game.advantage
        ((inspiringClientViewLaw b_dec ℓ secretLaw kskErrorLaw queryErrorLaw msg).bind fun v =>
          ProbComp.eval (D v))
        ((inspiringUniformViewLaw m Q q ℓ).bind fun v => ProbComp.eval (D v)) ≤
      Game.advantage
        ((inspiringRealBaseLaw b_dec ℓ secretLaw kskErrorLaw queryErrorLaw).bind fun x =>
          ProbComp.eval (D (x.1, extractLWEQueries hd msg x.2)))
        ((inspiringHybridBaseLaw ℓ secretLaw queryErrorLaw).bind fun x =>
          ProbComp.eval (D (x.1, extractLWEQueries hd msg x.2))) +
      ModuleLWE.advantage secretLaw queryErrorLaw (fun A b => do
        let kb ← ProbComp.uniform (InspiRINGKeyBundle (2 ^ m) q ℓ)
        D (kb, extractLWEQueries hd msg (A, b))) := by
  dsimp only
  have hd := two_pow_ne_zero m
  have hreal :
      (inspiringClientViewLaw b_dec ℓ secretLaw kskErrorLaw queryErrorLaw msg).bind
          (fun v => ProbComp.eval (D v)) =
        (inspiringRealBaseLaw b_dec ℓ secretLaw kskErrorLaw queryErrorLaw).bind fun x =>
          ProbComp.eval (D (x.1, extractLWEQueries hd msg x.2)) := by
    rw [inspiringClientViewLaw_eq_map, PMF.bind_map]; rfl
  have hhyb :
      (inspiringHybridBaseLaw ℓ secretLaw queryErrorLaw).bind
          (fun x => ProbComp.eval (D (x.1, extractLWEQueries hd msg x.2))) =
        ModuleLWE.realGame secretLaw queryErrorLaw (fun A b => do
          let kb ← ProbComp.uniform (InspiRINGKeyBundle (2 ^ m) q ℓ)
          D (kb, extractLWEQueries hd msg (A, b))) := by
    unfold inspiringHybridBaseLaw ModuleLWE.sampleLaw ModuleLWE.realGame
    simp only [ModuleLWE.eval_realExperiment, pmf_norm, ProbComp.eval_uniform]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun s => ?_)
    rw [PMF.bind_comm (PMF.uniformOfFintype (InspiRINGKeyBundle (2 ^ m) q ℓ))]
    conv_lhs =>
      arg 2; ext A; rw [PMF.bind_comm (PMF.uniformOfFintype (InspiRINGKeyBundle (2 ^ m) q ℓ))]
    rw [PMF.bind_comm]
  have hunif :
      (inspiringUniformViewLaw m Q q ℓ).bind (fun v => ProbComp.eval (D v)) =
        ModuleLWE.randomGame (fun A b => do
          let kb ← ProbComp.uniform (InspiRINGKeyBundle (2 ^ m) q ℓ)
          D (kb, extractLWEQueries hd msg (A, b))) := by
    rw [ModuleLWE.randomGame_eq, inspiringUniformViewLaw, ← PMF.uniformOfFintype_prod,
      ← extractLWEQueries_uniform_eq (Q := Q) (q := q) hd msg]
    simp only [pmf_norm, ProbComp.eval_uniform]
    rw [PMF.bind_comm]
  rw [hreal, hunif]
  refine (Game.advantage_triangle _
    ((inspiringHybridBaseLaw ℓ secretLaw queryErrorLaw).bind fun x =>
      ProbComp.eval (D (x.1, extractLWEQueries hd msg x.2))) _).trans ?_
  exact add_le_add le_rfl (le_of_eq (congrArg (Game.advantage · _) hhyb))

/-- Concrete two-query privacy bound: distinguishing any two query vectors `msg₀, msg₁` is bounded
by the sum of their distances to the message-independent `inspiringUniformViewLaw`. -/
theorem inspiring_queries_advantage_le {m Q q ℓ : ℕ} [NeZero q] (b_dec : ℕ)
    (secretLaw : PMF (Fin 1 → Fin (2 ^ m) → ZMod q))
    (kskErrorLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (queryErrorLaw : PMF (Fin Q → Fin (2 ^ m) → ZMod q))
    (msg₀ msg₁ : Fin Q → ZMod q)
    (D : InspiRINGKeyBundle (2 ^ m) q ℓ ×
        ((Fin Q → Fin (2 ^ m) → ZMod q) × (Fin Q → ZMod q)) → ProbComp Bool) :
    let evalD p := p.bind fun v => ProbComp.eval (D v)
    Game.advantage (evalD (inspiringClientViewLaw b_dec ℓ secretLaw kskErrorLaw queryErrorLaw msg₀))
        (evalD (inspiringClientViewLaw b_dec ℓ secretLaw kskErrorLaw queryErrorLaw msg₁)) ≤
      Game.advantage
        (evalD (inspiringClientViewLaw b_dec ℓ secretLaw kskErrorLaw queryErrorLaw msg₀))
        (evalD (inspiringUniformViewLaw m Q q ℓ)) +
      Game.advantage
        (evalD (inspiringClientViewLaw b_dec ℓ secretLaw kskErrorLaw queryErrorLaw msg₁))
        (evalD (inspiringUniformViewLaw m Q q ℓ)) := by
  dsimp only
  simpa only [Game.advantage_comm ((inspiringUniformViewLaw m Q q ℓ).bind _)] using
    Game.advantage_triangle _ ((inspiringUniformViewLaw m Q q ℓ).bind fun v =>
      ProbComp.eval (D v)) _

/-! ### Asymptotic PPT Indistinguishability (`RLWEAutomorphCircularSecure` + `DecisionModuleLWE`) -/

/-- View an `InspiRINGKeyBundle d q ℓ` as a `2 × ℓ × 2 × d` array of `ZMod q` coefficients. -/
@[expose] def keyBundleArray {d q ℓ : ℕ} (kb : InspiRINGKeyBundle d q ℓ) :
    Fin 2 → Fin ℓ → Fin 2 → Fin d → ZMod q :=
  fun k j c i =>
    let ct := if k.val = 0 then kb.ksk5 j else kb.kskNeg j
    if c.val = 0 then ct.1.coeffs i else ct.2.coeffs i

private def keyBundleArrayEquiv (d q ℓ : ℕ) :
    InspiRINGKeyBundle d q ℓ ≃ (Fin 2 → Fin ℓ → Fin 2 → Fin d → ZMod q) where
  toFun := keyBundleArray
  invFun arr :=
    ⟨fun j => (Negacyclic.ofCoeffs (arr 0 j 0), Negacyclic.ofCoeffs (arr 0 j 1)),
     fun j => (Negacyclic.ofCoeffs (arr 1 j 0), Negacyclic.ofCoeffs (arr 1 j 1))⟩
  left_inv kb := by
    apply InspiRINGKeyBundle.ext <;> funext j <;> apply Prod.ext <;> ext i <;> rfl
  right_inv arr := by
    funext k j c i
    fin_cases k <;> fin_cases c <;> rfl

/-- Canonical prefix-free encoding of `InspiRINGKeyBundle d q ℓ`. -/
@[expose] def encodeInspiRINGKeyBundle {d q ℓ : ℕ} (kb : InspiRINGKeyBundle d q ℓ) : List Bool :=
  encList (encList (encList (encList encNat)))
    (List.ofFn fun k : Fin 2 => List.ofFn fun j : Fin ℓ =>
      List.ofFn fun c : Fin 2 => List.ofFn fun i : Fin d => (keyBundleArray kb k j c i).val)

/-- `encodeInspiRINGKeyBundle` is injective for `[NeZero q]`. -/
theorem encodeInspiRINGKeyBundle_injective {d q ℓ : ℕ} [NeZero q] :
    Function.Injective (encodeInspiRINGKeyBundle (d := d) (q := q) (ℓ := ℓ)) := by
  intro kb₁ kb₂ h
  have h1 := List.ofFn_injective ((encList _).injective h)
  apply (keyBundleArrayEquiv d q ℓ).injective
  funext k j c i
  exact ZMod.val_injective q (congrFun (List.ofFn_injective (congrFun
    (List.ofFn_injective (congrFun (List.ofFn_injective (congrFun h1 k)) j)) c)) i)

/-- Canonical prefix-free encoding of `Q` scalar LWE queries `(a, b)`. -/
@[expose] def encodeLWEQueries {Q d q : ℕ}
    (queries : (Fin Q → Fin d → ZMod q) × (Fin Q → ZMod q)) : List Bool :=
  encPair (encList (encList encNat)) (encList encNat)
    (List.ofFn fun r : Fin Q => List.ofFn fun j : Fin d => (queries.1 r j).val,
     List.ofFn fun r : Fin Q => (queries.2 r).val)

/-- `encodeLWEQueries` is injective for `[NeZero q]`. -/
theorem encodeLWEQueries_injective {Q d q : ℕ} [NeZero q] :
    Function.Injective (encodeLWEQueries (Q := Q) (d := d) (q := q)) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  simp only [encodeLWEQueries, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  obtain ⟨ha, hb⟩ := h
  refine Prod.ext (funext fun r => funext fun j => ?_) (funext fun r => ?_)
  · exact ZMod.val_injective q
      (congrFun (List.ofFn_injective (congrFun (List.ofFn_injective ha) r)) j)
  · exact ZMod.val_injective q (congrFun (List.ofFn_injective hb) r)

/-- Canonical encoding of the joint client view `(kb, queries)`. -/
@[expose] def encodeInspiRINGClientView {d Q q ℓ : ℕ}
    (v : InspiRINGKeyBundle d q ℓ × ((Fin Q → Fin d → ZMod q) × (Fin Q → ZMod q))) : List Bool :=
  encPair encBits encBits (encodeInspiRINGKeyBundle v.1, encodeLWEQueries v.2)

/-- Canonical encoding of a base pair `(kb, sampleWord)` for the circular-security experiment. -/
@[expose] def encodeInspiRINGBase {d Q q ℓ : ℕ}
    (x : InspiRINGKeyBundle d q ℓ ×
      (Matrix (Fin Q) (Fin 1) (Fin d → ZMod q) × (Fin Q → Fin d → ZMod q))) : List Bool :=
  encPair encBits encBits (encodeInspiRINGKeyBundle x.1, ModuleLWE.encodeSample x.2)

/-- Real circular-security ensemble: encoded `(kb(s), (A, A · s + e))` sharing secret `s`. -/
@[expose] noncomputable def inspiringCircularRealEnsemble (m Q q b_dec ℓ : ℕ → ℕ)
    [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ)))
    (kskError : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (2 ^ m κ)))
    (queryError : (κ : ℕ) → PMF (Fin (Q κ) → Fin (2 ^ m κ) → ZMod (q κ))) (κ : ℕ) :
    PMF (List Bool) :=
  (inspiringRealBaseLaw (b_dec κ) (ℓ κ) (secret κ) (kskError κ) (queryError κ)).map
    encodeInspiRINGBase

/-- Hybrid circular-security ensemble: encoded `(kb_unif, (A, A · s + e))` with uniform `kb`. -/
@[expose] noncomputable def inspiringCircularHybridEnsemble (m Q q ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ)))
    (queryError : (κ : ℕ) → PMF (Fin (Q κ) → Fin (2 ^ m κ) → ZMod (q κ))) (κ : ℕ) :
    PMF (List Bool) :=
  (inspiringHybridBaseLaw (ℓ κ) (secret κ) (queryError κ)).map encodeInspiRINGBase

/-- **Explicit RLWE Automorphism Circular-Security Assumption (`RLWEAutomorphCircularSecure`)**:
mirrors `Cslib.Crypto.Encryption.CircularSecure` (`GSW/FullyHomomorphic.lean`), stating that the
InspiRING 2-KSK key bundle `(ksk5, kskNeg)` encrypting `(τ_5(s), τ_{2d - 1}(s))` under `s` is
computationally indistinguishable from an independent uniform key bundle in the presence of real
rank-1 Module-LWE samples `(A, A · s + e)` under the same secret `s`. Because the Module-LWE
samples remain real in both worlds, this hypothesis does not subsume `DecisionModuleLWE`. -/
@[expose] def RLWEAutomorphCircularSecure (m Q q b_dec ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ)))
    (kskError : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (2 ^ m κ)))
    (queryError : (κ : ℕ) → PMF (Fin (Q κ) → Fin (2 ^ m κ) → ZMod (q κ))) : Prop :=
  ComputationallyIndistinguishable
    (inspiringCircularRealEnsemble m Q q b_dec ℓ secret kskError queryError)
    (inspiringCircularHybridEnsemble m Q q ℓ secret queryError)

/-- Encoded real client view ensemble `(kb(s), encrypted LWE queries for msg κ)`. -/
@[expose] noncomputable def inspiringClientViewEnsemble (m Q q b_dec ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ)))
    (kskError : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (2 ^ m κ)))
    (queryError : (κ : ℕ) → PMF (Fin (Q κ) → Fin (2 ^ m κ) → ZMod (q κ)))
    (msg : (κ : ℕ) → Fin (Q κ) → ZMod (q κ)) (κ : ℕ) : PMF (List Bool) :=
  (inspiringClientViewLaw (b_dec κ) (ℓ κ) (secret κ) (kskError κ) (queryError κ) (msg κ)).map
    encodeInspiRINGClientView

/-- Encoded uniform view ensemble `(kb_unif, uniform LWE queries)`. -/
@[expose] noncomputable def inspiringUniformViewEnsemble (m Q q ℓ : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] (κ : ℕ) : PMF (List Bool) :=
  (inspiringUniformViewLaw (m κ) (Q κ) (q κ) (ℓ κ)).map encodeInspiRINGClientView

/-- Canonical residue list of a query plaintext vector `msg : Fin Q → ZMod q`. -/
@[expose] def inspiringMsgCoeffs {Q q : ℕ} (msg : Fin Q → ZMod q) : List ℕ :=
  List.ofFn fun r : Fin Q => (msg r).val

private def extractLWEQueriesWord (Q d q : ℕ) (msgCoeffs : List ℕ) (word : List Bool) :
    List Bool :=
  let p := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode word
  let mat := (Decoder.list (Decoder.list Decoder.nat)).decode p.1
  let aRows := (List.range Q).map fun r => mat.getD (r * d) []
  let bEntries := (List.range Q).map fun r =>
    (p.2.getD (r * d) 0 + msgCoeffs.getD r 0) % q
  encPair (encList (encList encNat)) (encList encNat) (aRows, bEntries)

private theorem extractLWEQueriesWord_encodeSample {d Q q : ℕ} [NeZero q] (hd : d ≠ 0)
    (msg : Fin Q → ZMod q)
    (p : Matrix (Fin Q) (Fin 1) (Fin d → ZMod q) × (Fin Q → Fin d → ZMod q)) :
    extractLWEQueriesWord Q d q (inspiringMsgCoeffs msg) (ModuleLWE.encodeSample p) =
      encodeLWEQueries (extractLWEQueries hd msg p) := by
  rcases p with ⟨A, B⟩
  have hpos : 0 < d := Nat.pos_of_ne_zero hd
  unfold extractLWEQueriesWord ModuleLWE.encodeSample encodeLWEQueries ModuleSIS.encodeMatrix
    SIS.encodeMatrix
  simp only [Decoder.decode_enc]
  refine congrArg (encPair (encList (encList encNat)) (encList encNat)) (Prod.ext ?_ ?_)
  · refine List.ext_getElem (by simp) fun r hr _ => ?_
    have hrQ : r < Q := by simpa using hr
    have hidx : r * d < Q * d := Nat.mul_lt_mul_of_pos_right hrQ hpos
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hidx, Option.getD_some]
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    have hjd : j < d := by simpa using hj
    simp only [List.getElem_ofFn]
    have hp : (⟨r * d, hidx⟩ : Fin (Q * d)) = finProdFinEquiv (⟨r, hrQ⟩, ⟨0, hpos⟩) := by
      ext; simp [finProdFinEquiv, Nat.mul_comm]
    have hc : (⟨j, by omega⟩ : Fin (1 * d)) = finProdFinEquiv (0, ⟨j, hjd⟩) := by
      ext; simp [finProdFinEquiv]
    have hmat :
        expandModuleMatrix A ⟨r * d, hidx⟩ ⟨j, by omega⟩ =
          rotMatrix (A ⟨r, hrQ⟩ 0) ⟨0, hpos⟩ ⟨j, hjd⟩ := by
      rw [hp, hc, expandModuleMatrix_apply]
    change (expandModuleMatrix A ⟨r * d, hidx⟩ ⟨j, by omega⟩).val = _
    rw [hmat, rotMatrix_zero_eq_negacyclicRevInv hd]
    rfl
  · refine List.ext_getElem (by simp) fun r hr _ => ?_
    have hrQ : r < Q := by simpa using hr
    have hidx : r * d < Q * d := Nat.mul_lt_mul_of_pos_right hrQ hpos
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, inspiringMsgCoeffs,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hidx, dite_eq_left hrQ,
      Option.getD_some]
    have hp : (⟨r * d, hidx⟩ : Fin (Q * d)) = finProdFinEquiv (⟨r, hrQ⟩, ⟨0, hpos⟩) := by
      ext; simp [finProdFinEquiv, Nat.mul_comm]
    rw [hp, flattenPolyVec_apply]
    simpa only [extractLWEQueries, ZMod.val_natCast] using congrArg ZMod.val
      (show (((B ⟨r, hrQ⟩ ⟨0, hpos⟩).val + (msg ⟨r, hrQ⟩).val : ℕ) : ZMod q) =
          B ⟨r, hrQ⟩ ⟨0, hpos⟩ + msg ⟨r, hrQ⟩ by simp [Nat.cast_add])

private theorem computableInPolyTime_extractLWEQueriesWord {Q d q : ℕ → ℕ}
    {msgCoeffs : ℕ → List ℕ}
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hmsg : ComputableInPolyTime msgCoeffs encUnary (encList encNat)) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => extractLWEQueriesWord (Q p.1) (d p.1) (q p.1) (msgCoeffs p.1) p.2)
      (encPair encUnary encBits) encBits := by
  open ComputableInPolyTime in
  unfold extractLWEQueriesWord
  let encIn := encPair encUnary encBits
  let decPair := Decoder.pair Decoder.bits (Decoder.list Decoder.nat)
  let decMat := Decoder.list (Decoder.list Decoder.nat)
  have hdec := decPair.computableInPolyTime.comp (snd encUnary encBits)
  have hmat := decMat.computableInPolyTime.comp ((fst encBits (encList encNat)).comp hdec)
  have hbList := (snd encBits (encList encNat)).comp hdec
  have hQ_in := hQ.comp (fst encUnary encBits)
  have hd_in := hd.comp (fst encUnary encBits)
  have hq_in := hq.comp (fst encUnary encBits)
  have hmsg_in := hmsg.comp (fst encUnary encBits)
  have hrMulD : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ => p.2 * d p.1.1)
      (encPair encIn encUnary) encUnary :=
    unary_mul' (snd encIn encUnary) (hd_in.comp (fst encIn encUnary))
  have haRowEntry : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ℕ =>
        (decMat.decode (decPair.decode p.1.2).1).getD (p.2 * d p.1.1) [])
      (encPair encIn encUnary) (encList encNat) :=
    listGetDWithInput (hmat.comp (fst encIn encUnary)) hrMulD []
  have haRows : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        (List.range (Q p.1)).map fun r =>
          (decMat.decode (decPair.decode p.2).1).getD (r * d p.1) [])
      encIn (encList (encList encNat)) :=
    mapWithInput (range.comp hQ_in) haRowEntry
  have hbEntry : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ℕ =>
        ((decPair.decode p.1.2).2.getD (p.2 * d p.1.1) 0 + (msgCoeffs p.1.1).getD p.2 0) % q p.1.1)
      (encPair encIn encUnary) encNat :=
    binary_mod' (binary_add'
      (listGetDWithInput (hbList.comp (fst encIn encUnary)) hrMulD 0)
      (listGetDWithInput (hmsg_in.comp (fst encIn encUnary)) (snd encIn encUnary) 0))
      (hq_in.comp (fst encIn encUnary))
  have hbEntries : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        (List.range (Q p.1)).map fun r =>
          ((decPair.decode p.2).2.getD (r * d p.1) 0 + (msgCoeffs p.1).getD r 0) % q p.1)
      encIn (encList encNat) :=
    mapWithInput (range.comp hQ_in) hbEntry
  exact (haRows.prod hbEntries).of_enc_eq fun _ => rfl

private theorem polynomiallyBounded_of_unary_polyTime {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encUnary encUnary) : PolynomiallyBounded f := by
  obtain ⟨P, hP⟩ := hf.polyBounded_length.exists_polynomial
  obtain ⟨k, hk⟩ := PolynomiallyBounded.polynomial_eval P
  refine ⟨k, hk.mono fun n hn => le_trans ?_ hn⟩
  have hn' : (List.replicate (f n) true).length ≤ P.eval (List.replicate n true).length := hP n
  simpa only [List.length_replicate] using hn'

private theorem eval_modNat_residue_eq (width q : ℕ) :
    ProbComp.eval (ProbComp.sampleModNat width q) =
      (ProbComp.eval ((Nat.cast : ℕ → ZMod q) <$> ProbComp.sampleModNat width q)).map ZMod.val := by
  rw [ProbComp.eval_map, ProbComp.eval_sampleModNat, PMF.map_comp, PMF.map_comp]
  congr 1 with i : 1
  simp only [Function.comp_apply, ZMod.val_natCast, Nat.mod_mod]

private noncomputable def sampleApproxKeyBundleWord (d ℓ q prec : ℕ) : ProbComp (List Bool) :=
  encList (encList (encList (encList encNat))) <$>
    OracleComp.replicate 2 (OracleComp.replicate ℓ
      (OracleComp.replicate 2 (OracleComp.replicate d (ProbComp.sampleModNat (q.size + prec) q))))

private theorem closeTo_exact_approxKeyBundleWord (d ℓ q prec : ℕ) [NeZero q] :
    CloseTo
      ((PMF.uniformOfFintype (InspiRINGKeyBundle d q ℓ)).map encodeInspiRINGKeyBundle)
      (ProbComp.eval (sampleApproxKeyBundleWord d ℓ q prec))
      ((((4 * ℓ * d : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ prec : ℝ≥0) : ℝ≥0∞) := by
  let coeffLaw : PMF (ZMod q) :=
    (ProbComp.eval (ProbComp.sampleModNat (q.size + prec) q)).map (Nat.cast : ℕ → ZMod q)
  have hcoeff : CloseTo (PMF.uniformOfFintype (ZMod q)) coeffLaw ((1 : ℝ≥0∞) / 2 ^ prec) := by
    refine (closeTo_uniform_sampleModNat (q.size + prec) q).mono ?_
    have hqle : (q : ℝ≥0∞) ≤ 2 ^ q.size := by exact_mod_cast (Nat.lt_size_self q).le
    calc
      (q : ℝ≥0∞) / 2 ^ (q.size + prec) ≤ 2 ^ q.size / 2 ^ (q.size + prec) := by gcongr
      _ = 1 * 2 ^ q.size / (2 ^ prec * 2 ^ q.size) := by rw [one_mul, pow_add, mul_comm]
      _ = 1 / 2 ^ prec := ENNReal.mul_div_mul_right _ _ (by positivity) (by finiteness)
  have hpi :
      CloseTo (PMF.uniformOfFintype (Fin 2 → Fin ℓ → Fin 2 → Fin d → ZMod q))
        (PMF.pi fun _ : Fin 2 => PMF.pi fun _ : Fin ℓ => PMF.pi fun _ : Fin 2 =>
          PMF.pi fun _ : Fin d => coeffLaw)
        ((2 : ℝ≥0∞) * ((ℓ : ℝ≥0∞) * ((2 : ℝ≥0∞) * ((d : ℝ≥0∞) * (1 / 2 ^ prec))))) := by
    have h := (((hcoeff.iid d).iid 2).iid ℓ).iid 2
    simpa only [PMF.iid_eq_pi, PMF.pi_uniformOfFintype, Nat.cast_ofNat] using h
  have hlaw :
      ProbComp.eval (sampleApproxKeyBundleWord d ℓ q prec) =
        (PMF.pi fun _ : Fin 2 => PMF.pi fun _ : Fin ℓ => PMF.pi fun _ : Fin 2 =>
          PMF.pi fun _ : Fin d => coeffLaw).map
          (fun arr => encList (encList (encList (encList encNat)))
            (List.ofFn fun k => List.ofFn fun j => List.ofFn fun c =>
              List.ofFn fun i => (arr k j c i).val)) := by
    unfold sampleApproxKeyBundleWord
    rw [ProbComp.eval_map]
    have hrep := ProbComp.eval_replicateFin_map
      (ProbComp.eval_replicateFin_map
        (ProbComp.eval_replicateFin_map
          (ProbComp.eval_replicateFin_map (eval_modNat_residue_eq (q.size + prec) q) d) 2) ℓ) 2
    simpa only [ProbComp.eval_replicateFin, ProbComp.eval_map, coeffLaw, PMF.map_comp,
      Function.comp_def] using
      congrArg (PMF.map (encList (encList (encList (encList encNat))))) hrep
  have hunif :
      (PMF.uniformOfFintype (InspiRINGKeyBundle d q ℓ)).map encodeInspiRINGKeyBundle =
        (PMF.uniformOfFintype (Fin 2 → Fin ℓ → Fin 2 → Fin d → ZMod q)).map
          (fun arr => encList (encList (encList (encList encNat)))
            (List.ofFn fun k => List.ofFn fun j => List.ofFn fun c =>
              List.ofFn fun i => (arr k j c i).val)) := by
    rw [← PMF.uniformOfFintype_map_equiv (keyBundleArrayEquiv d q ℓ), PMF.map_comp]
    rfl
  rw [hunif, hlaw]
  refine (hpi.map _).mono ?_
  rw [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_natCast, ENNReal.coe_pow,
    ENNReal.coe_ofNat]
  push_cast
  simp only [← mul_assoc, div_eq_mul_inv, mul_one]
  have h4 : (2 : ℝ≥0∞) * ℓ * 2 * d = 4 * ℓ * d := by ring
  rw [h4]

private theorem isPPTOn_sampleApproxKeyBundleWord {d ℓ q : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat) :
    IsPPTOn encUnary encBits (fun κ => sampleApproxKeyBundleWord (d κ) (ℓ κ) (q κ) κ) := by
  unfold sampleApproxKeyBundleWord
  have hwidth : ComputableInPolyTime (fun κ => (q κ).size + κ) encUnary encUnary := by fun_prop
  have hbase : IsPPTOn encUnary encNat
      (fun κ => ProbComp.sampleModNat ((q κ).size + κ) (q κ)) :=
    isPPTOn_sampleModNat hwidth hq
  have hconst2 : ComputableInPolyTime (fun _ : ℕ => (2 : ℕ)) encUnary encUnary :=
    ComputableInPolyTime.const 2
  have hrep := (((hbase.replicate hd).replicate hconst2).replicate hℓ).replicate hconst2
  exact hrep.map ((ComputableInPolyTime.id'
    (encIn := encList (encList (encList (encList encNat))))).of_enc_eq fun _ => rfl)

private theorem compIndist_of_closeTo {X Y : ℕ → PMF (List Bool)} {ε : ℕ → ℝ≥0}
    (hclose : ∀ κ, CloseTo (X κ) (Y κ) (ε κ)) (hε : Negligible ε) :
    ComputationallyIndistinguishable X Y :=
  fun _ _ => negligible_of_le hε fun κ => Game.advantage_bind_le_of_closeTo (hclose κ) _

/-- **Asymptotic client view indistinguishability (`DecisionModuleLWEWith` +
`RLWEAutomorphCircularSecure`)**: for any odd binary modulus family `q κ` and polynomially sized
`(d κ = 2^(m κ), Q κ, ℓ κ)` with poly-time computable query plaintext vector `msg κ`, the client's
2-KSK key bundle paired with encrypted LWE queries is computationally indistinguishable from
uniform. Uses a 4-hop hybrid (`G₀ → G₁` via `RLWEAutomorphCircularSecure`, `G₁ → G₂` and `G₃ → G₄`
via statistical closeness `4 * ℓ * d / 2^κ` of `sampleModNat`, and `G₂ → G₃` via rank-1
`DecisionModuleLWEWith`). -/
theorem inspiring_keyBundle_and_queries_indistinguishable (m Q q b_dec ℓ : ℕ → ℕ)
    [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ)))
    (kskError : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (2 ^ m κ)))
    (queryError : (κ : ℕ) → PMF (Fin (Q κ) → Fin (2 ^ m κ) → ZMod (q κ)))
    (msg : (κ : ℕ) → Fin (Q κ) → ZMod (q κ))
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hmsg : ComputableInPolyTime (fun κ => inspiringMsgCoeffs (msg κ)) encUnary (encList encNat))
    (hcirc : RLWEAutomorphCircularSecure m Q q b_dec ℓ secret kskError queryError)
    (hlwe : DecisionModuleLWEWith Q (fun _ => 1) (fun κ => 2 ^ m κ) q secret queryError) :
    ComputationallyIndistinguishable
      (inspiringClientViewEnsemble m Q q b_dec ℓ secret kskError queryError msg)
      (inspiringUniformViewEnsemble m Q q ℓ) := by
  have hextW : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        extractLWEQueriesWord (Q p.1) (2 ^ m p.1) (q p.1) (inspiringMsgCoeffs (msg p.1)) p.2)
      (encPair encUnary encBits) encBits :=
    @computableInPolyTime_extractLWEQueriesWord Q (fun κ => 2 ^ m κ) q
      (fun κ => inspiringMsgCoeffs (msg κ)) hQ hd hq hmsg
  let extW : ℕ → List Bool → List Bool := fun κ word =>
    extractLWEQueriesWord (Q κ) (2 ^ m κ) (q κ) (inspiringMsgCoeffs (msg κ)) word
  let postBase : ℕ → List Bool → List Bool := fun κ word =>
    let pair := (Decoder.pair Decoder.bits Decoder.bits).decode word
    encPair encBits encBits (pair.1, extW κ pair.2)
  have hpostBase : ComputableInPolyTime (fun p : ℕ × List Bool => postBase p.1 p.2)
      (encPair encUnary encBits) encBits := by
    open ComputableInPolyTime in
    have hdec := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime.comp
      (snd encUnary encBits)
    exact (((fst encBits encBits).comp hdec).prod
      (hextW.comp ((fst encUnary encBits).prod ((snd encBits encBits).comp hdec)))).of_enc_eq
      fun _ => rfl
  have hpostBase_apply : ∀ (κ : ℕ) (kb : InspiRINGKeyBundle (2 ^ m κ) (q κ) (ℓ κ))
      (p : Matrix (Fin (Q κ)) (Fin 1) (Fin (2 ^ m κ) → ZMod (q κ)) ×
        (Fin (Q κ) → Fin (2 ^ m κ) → ZMod (q κ))),
      postBase κ (encodeInspiRINGBase (kb, p)) =
        encodeInspiRINGClientView (kb, extractLWEQueries (two_pow_ne_zero (m κ)) (msg κ) p) := by
    intro κ kb p
    simp only [postBase, encodeInspiRINGBase, encodeInspiRINGClientView, extW, Decoder.decode_enc,
      extractLWEQueriesWord_encodeSample (two_pow_ne_zero (m κ))]
  let G₁ : ℕ → PMF (List Bool) := fun κ =>
    ((PMF.uniformOfFintype (InspiRINGKeyBundle (2 ^ m κ) (q κ) (ℓ κ))).map
      encodeInspiRINGKeyBundle).bind fun kbW =>
      (ModuleLWE.realEnsemble Q (fun _ => 1) (fun κ => 2 ^ m κ) q secret queryError κ).map
        fun sw => encPair encBits encBits (kbW, extW κ sw)
  let G₂ : ℕ → PMF (List Bool) := fun κ =>
    (ProbComp.eval (sampleApproxKeyBundleWord (2 ^ m κ) (ℓ κ) (q κ) κ)).bind fun kbW =>
      (ModuleLWE.realEnsemble Q (fun _ => 1) (fun κ => 2 ^ m κ) q secret queryError κ).map
        fun sw => encPair encBits encBits (kbW, extW κ sw)
  let G₃ : ℕ → PMF (List Bool) := fun κ =>
    (ProbComp.eval (sampleApproxKeyBundleWord (2 ^ m κ) (ℓ κ) (q κ) κ)).bind fun kbW =>
      (ModuleLWE.uniformEnsemble Q (fun _ => 1) (fun κ => 2 ^ m κ) q κ).map
        fun sw => encPair encBits encBits (kbW, extW κ sw)
  have hHop1 : ComputationallyIndistinguishable
      (inspiringClientViewEnsemble m Q q b_dec ℓ secret kskError queryError msg) G₁ := by
    have hmap := hcirc.map (f := postBase) hpostBase
    have hL : (fun κ =>
        (inspiringCircularRealEnsemble m Q q b_dec ℓ secret kskError queryError κ).map
          (postBase κ)) =
        inspiringClientViewEnsemble m Q q b_dec ℓ secret kskError queryError msg := by
      funext κ
      rw [inspiringClientViewEnsemble, inspiringClientViewLaw_eq_map,
        inspiringCircularRealEnsemble, PMF.map_comp, PMF.map_comp]
      exact congrArg (PMF.map · _) (funext fun x => hpostBase_apply κ x.1 x.2)
    have hR : (fun κ =>
        (inspiringCircularHybridEnsemble m Q q ℓ secret queryError κ).map (postBase κ)) = G₁ := by
      funext κ
      simp only [inspiringCircularHybridEnsemble, inspiringHybridBaseLaw, G₁,
        ModuleLWE.realEnsemble, pmf_norm]
      refine congrArg (PMF.bind _) (funext fun kb => congrArg (PMF.bind _) (funext fun p => ?_))
      simp only [hpostBase_apply, encodeInspiRINGClientView, extW,
        extractLWEQueriesWord_encodeSample (two_pow_ne_zero (m κ)), Function.comp_apply]
    rwa [hL, hR] at hmap
  -- Negligible statistical error for sampleApproxKeyBundleWord
  have hε_neg : Negligible (fun κ => (((4 * ℓ κ * 2 ^ m κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ)) := by
    have hpoly : PolynomiallyBounded (fun κ => 4 * ℓ κ * 2 ^ m κ) :=
      ((PolynomiallyBounded.const 4).mul (polynomiallyBounded_of_unary_polyTime hℓ)).mul
        (polynomiallyBounded_of_unary_polyTime hd)
    exact Negligible.polynomiallyBounded_div hpoly negligible_inv_two_pow
  -- Hop 2: G₁ ≈ G₂ statistically (4 * ℓ * d / 2^κ)
  have hHop2 : ComputationallyIndistinguishable G₁ G₂ :=
    compIndist_of_closeTo (fun κ =>
      (closeTo_exact_approxKeyBundleWord (2 ^ m κ) (ℓ κ) (q κ) κ).bind_left _) hε_neg
  -- Hop 3: G₂ ≈ G₃ via DecisionModuleLWEWith + PPT randomized postprocessing
  have hHop3 : ComputationallyIndistinguishable G₂ G₃ := by
    let proc : ℕ → List Bool → ProbComp (List Bool) := fun κ sw =>
      (fun kbW => encPair encBits encBits (kbW, extW κ sw)) <$>
        sampleApproxKeyBundleWord (2 ^ m κ) (ℓ κ) (q κ) κ
    have hproc_sample : IsPPTOn (encPair encUnary encBits) encBits
        (fun p : ℕ × List Bool => sampleApproxKeyBundleWord (2 ^ m p.1) (ℓ p.1) (q p.1) p.1) :=
      (isPPTOn_sampleApproxKeyBundleWord hd hℓ hq).preprocess (ComputableInPolyTime.fst _ _)
    have hproc_comb : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × List Bool => encPair encBits encBits (q.2, extW q.1.1 q.1.2))
        (encPair (encPair encUnary encBits) encBits) encBits := by
      open ComputableInPolyTime in
      exact ((snd (encPair encUnary encBits) encBits).prod
        (hextW.comp (fst (encPair encUnary encBits) encBits))).of_enc_eq fun _ => rfl
    have hproc : IsPPT encBits proc := hproc_sample.map_with hproc_comb
    have hbind := hlwe.encoded.bind hproc
    have hL : (fun κ =>
        (ModuleLWE.realEnsemble Q (fun _ => 1) (fun κ => 2 ^ m κ) q secret queryError κ).bind
          (fun sw => ProbComp.eval (proc κ sw))) = G₂ := by
      funext κ; simp only [proc, G₂, ProbComp.eval_map, PMF.map, Function.comp_def]
      rw [PMF.bind_comm]
    have hR : (fun κ =>
        (ModuleLWE.uniformEnsemble Q (fun _ => 1) (fun κ => 2 ^ m κ) q κ).bind
          (fun sw => ProbComp.eval (proc κ sw))) = G₃ := by
      funext κ; simp only [proc, G₃, ProbComp.eval_map, PMF.map, Function.comp_def]
      rw [PMF.bind_comm]
    rwa [hL, hR] at hbind
  -- Hop 4: G₃ ≈ G₄ statistically (4 * ℓ * d / 2^κ)
  have hHop4 : ComputationallyIndistinguishable G₃ (inspiringUniformViewEnsemble m Q q ℓ) := by
    have hG4 : inspiringUniformViewEnsemble m Q q ℓ = fun κ =>
        ((PMF.uniformOfFintype (InspiRINGKeyBundle (2 ^ m κ) (q κ) (ℓ κ))).map
          encodeInspiRINGKeyBundle).bind fun kbW =>
          (ModuleLWE.uniformEnsemble Q (fun _ => 1) (fun κ => 2 ^ m κ) q κ).map
            fun sw => encPair encBits encBits (kbW, extW κ sw) := by
      funext κ
      rw [inspiringUniformViewEnsemble, inspiringUniformViewLaw, ← PMF.uniformOfFintype_prod,
        ← extractLWEQueries_uniform_eq (Q := Q κ) (q := q κ) (two_pow_ne_zero (m κ)) (msg κ)]
      simp only [ModuleLWE.uniformEnsemble, encodeInspiRINGClientView, pmf_norm, extW,
        extractLWEQueriesWord_encodeSample (two_pow_ne_zero (m κ))]
    rw [hG4]
    exact compIndist_of_closeTo (fun κ =>
      (closeTo_exact_approxKeyBundleWord (2 ^ m κ) (ℓ κ) (q κ) κ).symm.bind_left _) hε_neg
  exact ((hHop1.trans hHop2).trans hHop3).trans hHop4

/-- Specialization of `inspiring_keyBundle_and_queries_indistinguishable` to standard rank-1
`DecisionModuleLWE` (uniform secret and i.i.d. polynomial error law `noise`). -/
theorem inspiring_keyBundle_and_queries_indistinguishable_of_decisionModuleLWE
    (m Q q b_dec ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (kskError : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (2 ^ m κ)))
    (noise : (κ : ℕ) → PMF (Fin (2 ^ m κ) → ZMod (q κ)))
    (msg : (κ : ℕ) → Fin (Q κ) → ZMod (q κ))
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hmsg : ComputableInPolyTime (fun κ => inspiringMsgCoeffs (msg κ)) encUnary (encList encNat))
    (hcirc : RLWEAutomorphCircularSecure m Q q b_dec ℓ
      (fun κ => PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ)))
      kskError (fun κ => PMF.pi fun _ : Fin (Q κ) => noise κ))
    (hlwe : DecisionModuleLWE Q (fun _ => 1) (fun κ => 2 ^ m κ) q noise) :
    ComputationallyIndistinguishable
      (inspiringClientViewEnsemble m Q q b_dec ℓ
        (fun κ => PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ)))
        kskError (fun κ => PMF.pi fun _ : Fin (Q κ) => noise κ) msg)
      (inspiringUniformViewEnsemble m Q q ℓ) :=
  inspiring_keyBundle_and_queries_indistinguishable m Q q b_dec ℓ _ kskError _ msg
    hd hQ hℓ hq hmsg hcirc ((decisionModuleLWE_iff_decisionModuleLWEWith _ _ _ _ _).mp hlwe)

/-- Two-query asymptotic privacy corollary for downstream PIR protocols (`ReInsPIRe`): any two
poly-time computable query plaintext vectors `msg₀, msg₁` induce computationally indistinguishable
`(kb, queries)` views under `RLWEAutomorphCircularSecure` + rank-1 `DecisionModuleLWEWith`. -/
theorem inspiring_queries_indistinguishable (m Q q b_dec ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ)))
    (kskError : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (2 ^ m κ)))
    (queryError : (κ : ℕ) → PMF (Fin (Q κ) → Fin (2 ^ m κ) → ZMod (q κ)))
    (msg₀ msg₁ : (κ : ℕ) → Fin (Q κ) → ZMod (q κ))
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hmsg₀ : ComputableInPolyTime (fun κ => inspiringMsgCoeffs (msg₀ κ)) encUnary (encList encNat))
    (hmsg₁ : ComputableInPolyTime (fun κ => inspiringMsgCoeffs (msg₁ κ)) encUnary (encList encNat))
    (hcirc : RLWEAutomorphCircularSecure m Q q b_dec ℓ secret kskError queryError)
    (hlwe : DecisionModuleLWEWith Q (fun _ => 1) (fun κ => 2 ^ m κ) q secret queryError) :
    ComputationallyIndistinguishable
      (inspiringClientViewEnsemble m Q q b_dec ℓ secret kskError queryError msg₀)
      (inspiringClientViewEnsemble m Q q b_dec ℓ secret kskError queryError msg₁) :=
  (inspiring_keyBundle_and_queries_indistinguishable m Q q b_dec ℓ secret kskError queryError
      msg₀ hd hQ hℓ hq hmsg₀ hcirc hlwe).trans
    (inspiring_keyBundle_and_queries_indistinguishable m Q q b_dec ℓ secret kskError queryError
      msg₁ hd hQ hℓ hq hmsg₁ hcirc hlwe).symm

/-! ## Section 5: Concrete Non-Vacuity Witness (`d = 4, q = 17, b = 2, ℓ = 3`) -/

/-- Concrete ternary secret `s ∈ R_{17}` (`d = 4 = 2^2`). -/
@[expose] def inspiringWitnessS : Negacyclic (ZMod 17) (2 ^ 2) :=
  Negacyclic.ofCoeffs ![1, 0, -1, 1]
/-- Four concrete CRS LWE mask vectors over `(ZMod 17)^4`. -/
@[expose] def inspiringWitnessA : Fin (2 ^ 2) → Fin (2 ^ 2) → ZMod 17 :=
  ![![3, 14, 5, 11], ![7, 2, 9, 1], ![4, 13, 6, 8], ![10, 15, 12, 3]]
/-- First concrete 4-slot plaintext vector over `ZMod 17`. -/
@[expose] def inspiringWitnessMsg₁ : Fin (2 ^ 2) → ZMod 17 := ![2, 5, 11, 14]
/-- Second concrete 4-slot plaintext vector over `ZMod 17` (testing CRS preprocessing reuse). -/
@[expose] def inspiringWitnessMsg₂ : Fin (2 ^ 2) → ZMod 17 := ![9, 1, 16, 4]
/-- Concrete KSK masks for `τ_5`. -/
@[expose] def inspiringWitnessKsk5A : Fin 3 → Negacyclic (ZMod 17) (2 ^ 2) :=
  ![Negacyclic.ofCoeffs ![2, 3, 5, 7], Negacyclic.ofCoeffs ![11, 1, 4, 6],
    Negacyclic.ofCoeffs ![8, 9, 2, 13]]
/-- Concrete KSK masks for `τ_7` (`2 * 4 - 1 = 7`). -/
@[expose] def inspiringWitnessKskNegA : Fin 3 → Negacyclic (ZMod 17) (2 ^ 2) :=
  ![Negacyclic.ofCoeffs ![6, 12, 1, 4], Negacyclic.ofCoeffs ![3, 8, 15, 2],
    Negacyclic.ofCoeffs ![14, 5, 7, 10]]
/-- Concrete non-zero KSK error polynomials for `τ_5` with `‖·‖_∞ ≤ 1`. -/
@[expose] def inspiringWitnessE5 : Fin 3 → Negacyclic ℤ (2 ^ 2) :=
  ![Negacyclic.ofCoeffs ![1, 0, -1, 0], Negacyclic.ofCoeffs ![0, -1, 0, 1],
    Negacyclic.ofCoeffs ![1, -1, 1, 0]]
/-- Concrete non-zero KSK error polynomials for `τ_7` with `‖·‖_∞ ≤ 1`. -/
@[expose] def inspiringWitnessENeg : Fin 3 → Negacyclic ℤ (2 ^ 2) :=
  ![Negacyclic.ofCoeffs ![0, 1, 0, -1], Negacyclic.ofCoeffs ![-1, 0, 1, 0],
    Negacyclic.ofCoeffs ![0, 1, -1, 1]]

/-- Build a concrete 2-KSK key bundle at `d = 4, q = 17, b = 2, ℓ = 3` with integer KSK errors
`(e5, eNeg)`. -/
@[expose] def inspiringWitnessKeyBundle
    (e5 eNeg : Fin 3 → Negacyclic ℤ (2 ^ 2)) : InspiRINGKeyBundle (2 ^ 2) 17 3 where
  ksk5 j := (inspiringWitnessKsk5A j, inspiringWitnessKsk5A j * inspiringWitnessS +
    (2 ^ (j.val * 2) : ZMod 17) •
      galoisAutomorph (two_pow_ne_zero 2) 5 odd_five inspiringWitnessS + castPoly (e5 j))
  kskNeg j := (inspiringWitnessKskNegA j, inspiringWitnessKskNegA j * inspiringWitnessS +
    (2 ^ (j.val * 2) : ZMod 17) • galoisAutomorph (two_pow_ne_zero 2) (2 * 2 ^ 2 - 1)
      (odd_two_mul_two_pow_sub_one 2) inspiringWitnessS + castPoly (eNeg j))

/-- **Concrete non-vacuity witness** at `d = 4 = 2^2`, odd prime `q = 17` (`4⁻¹ = 13 mod 17`),
`b = 2`, `ℓ = 3` (`17 ≤ 64`):
1. Verifies `(4 : ZMod 17)⁻¹ = 13` and `coeffs_zero_negacyclicRev_mul` on all 4 CRS masks.
2. Computes ONE offline `pre₀ := preprocessPack 2 inspiringWitnessA kb₀` (zero KSK noise) and
   reuses it in `inspiringPack` on TWO distinct online LWE body vectors `b₁, b₂`, recovering ALL 4
   exact plaintexts `inspiringWitnessMsg₁` and `inspiringWitnessMsg₂` with zero NTTs online.
3. Exercises noisy KSK packing (`B_ksk = 1`), verifying `inspiringPack_phase` and the explicit
   `ℓ_∞` bound `‖e_pack‖_∞ ≤ 4 * 3 * 3 * 4 * 4 * 1 = 576`. -/
theorem witness_inspiring_d4_q17 :
    let kb₀ := inspiringWitnessKeyBundle (fun _ => 0) (fun _ => 0)
    let kb₁ := inspiringWitnessKeyBundle inspiringWitnessE5 inspiringWitnessENeg
    let pre₀ := preprocessPack 2 inspiringWitnessA kb₀
    let pre₁ := preprocessPack 2 inspiringWitnessA kb₁
    let b₁ : Fin (2 ^ 2) → ZMod 17 := fun i =>
      inspiringWitnessA i ⬝ᵥ inspiringWitnessS.coeffs + inspiringWitnessMsg₁ i
    let b₂ : Fin (2 ^ 2) → ZMod 17 := fun i =>
      inspiringWitnessA i ⬝ᵥ inspiringWitnessS.coeffs + inspiringWitnessMsg₂ i
    let e_pack := inspiringPackNoise 2 inspiringWitnessA kb₁ inspiringWitnessE5 inspiringWitnessENeg
    ((2 ^ 2 : ZMod 17)⁻¹ = 13 ∧
      ∀ i : Fin (2 ^ 2),
        (negacyclicRev (inspiringWitnessA i) * inspiringWitnessS).coeffs ⟨0, by decide⟩ =
          inspiringWitnessA i ⬝ᵥ inspiringWitnessS.coeffs) ∧
    (rlwePhase inspiringWitnessS (inspiringPack pre₀ b₁) =
        Negacyclic.ofCoeffs inspiringWitnessMsg₁ ∧
      rlwePhase inspiringWitnessS (inspiringPack pre₀ b₂) =
        Negacyclic.ofCoeffs inspiringWitnessMsg₂) ∧
    (rlwePhase inspiringWitnessS (inspiringPack pre₁ b₁) =
        Negacyclic.ofCoeffs inspiringWitnessMsg₁ + castPoly e_pack ∧
      ∀ i : Fin (2 ^ 2), |e_pack.coeffs i| ≤ 576) := by
  dsimp only
  have hkb_ok : ∀ e5 eNeg : Fin 3 → Negacyclic ℤ (2 ^ 2),
      IsInspiRINGKeyBundle 2 inspiringWitnessS (inspiringWitnessKeyBundle e5 eNeg) e5 eNeg := by
    intro e5 eNeg
    refine ⟨fun j => ?_, fun j => ?_⟩ <;> simp only [inspiringWitnessKeyBundle, rlwePhase] <;> ring
  have hsub (msg : Fin (2 ^ 2) → ZMod 17) :
      (fun i : Fin (2 ^ 2) =>
        (inspiringWitnessA i ⬝ᵥ inspiringWitnessS.coeffs + msg i) -
          inspiringWitnessA i ⬝ᵥ inspiringWitnessS.coeffs) = msg :=
    funext fun i => add_sub_cancel_left _ _
  have hinv4 : (2 ^ 2 : ZMod 17)⁻¹ = 13 := by
    have hmul : (2 ^ 2 : ZMod 17) * 13 = 1 := by decide
    calc (2 ^ 2 : ZMod 17)⁻¹ = (2 ^ 2 : ZMod 17)⁻¹ * ((2 ^ 2 : ZMod 17) * 13) := by
          rw [hmul, mul_one]
      _ = ((2 ^ 2 : ZMod 17) * (2 ^ 2 : ZMod 17)⁻¹) * 13 := by ring
      _ = 13 := by rw [two_pow_mul_inv_eq_one_of_odd ⟨8, rfl⟩, one_mul]
  refine ⟨⟨hinv4, fun i => coeffs_zero_negacyclicRev_mul (two_pow_ne_zero 2) _ _⟩, ?_, ?_⟩
  · have hzero :
        inspiringPackNoise 2 inspiringWitnessA
          (inspiringWitnessKeyBundle (fun _ => 0) (fun _ => 0)) (fun _ => 0) (fun _ => 0) = 0 := by
      have hbd := abs_inspiringPack_noise_le (m := 2) (q := 17) (ℓ := 3) (B_u := 4) (B_ksk := 0)
        le_rfl 2 le_rfl inspiringWitnessA (inspiringWitnessKeyBundle (fun _ => 0) (fun _ => 0))
        (fun _ => 0) (fun _ => 0) (fun _ _ => by simp) (fun _ _ => by simp)
      ext i
      simpa only [inspiringPackNoiseBound, mul_zero, Nat.cast_zero, abs_nonpos_iff,
        Negacyclic.coeffs_zero, Pi.zero_apply] using hbd i
    have hph (msg : Fin (2 ^ 2) → ZMod 17) :
        rlwePhase inspiringWitnessS (inspiringPack
          (preprocessPack 2 inspiringWitnessA (inspiringWitnessKeyBundle (fun _ => 0) (fun _ => 0)))
          (fun i => inspiringWitnessA i ⬝ᵥ inspiringWitnessS.coeffs + msg i)) =
        Negacyclic.ofCoeffs msg := by
      have h := inspiringPack_phase (m := 2) (q := 17) (ℓ := 3) le_rfl ⟨8, rfl⟩ 2 (by decide)
        inspiringWitnessS (inspiringWitnessKeyBundle (fun _ => 0) (fun _ => 0))
        (fun _ => 0) (fun _ => 0) (hkb_ok (fun _ => 0) (fun _ => 0)) inspiringWitnessA
        (fun i => inspiringWitnessA i ⬝ᵥ inspiringWitnessS.coeffs + msg i)
      rwa [hsub, hzero, map_zero, add_zero] at h
    exact ⟨hph inspiringWitnessMsg₁, hph inspiringWitnessMsg₂⟩
  · have he5 : ∀ (j : Fin 3) (i : Fin (2 ^ 2)), |(inspiringWitnessE5 j).coeffs i| ≤ (1 : ℕ) :=
      fun j i => by fin_cases j <;> fin_cases i <;> decide
    have heNeg : ∀ (j : Fin 3) (i : Fin (2 ^ 2)),
        |(inspiringWitnessENeg j).coeffs i| ≤ (1 : ℕ) :=
      fun j i => by fin_cases j <;> fin_cases i <;> decide
    have hres := inspiringPack_phase_and_noise_le (m := 2) (q := 17) (ℓ := 3) (B_u := 4)
      (B_ksk := 1) le_rfl ⟨8, rfl⟩ 2 (by decide) le_rfl inspiringWitnessS _ _ _
      (hkb_ok _ _) he5 heNeg inspiringWitnessA
      (fun i => inspiringWitnessA i ⬝ᵥ inspiringWitnessS.coeffs + inspiringWitnessMsg₁ i)
    refine ⟨by simpa only [hsub] using hres.1, fun i =>
      (hres.2 i).trans (by norm_num [inspiringPackNoiseBound])⟩

end PaperLib.InformationTheory.Cryptography.RingLWE
