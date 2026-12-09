module

public import CslibFrontier.Crypto.Computational.LWE.Module
public import CslibFrontier.Foundations.Algebra.Negacyclic
public import Mathlib.Basic.Real.Basic
public import PaperLib.InformationTheory.Cryptography.RingLWE.AutomorphismKeySwitch

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BGV '12 Leveled RLWE Fully Homomorphic Encryption

Formalizes the Ring-LWE Brakerski–Gentry–Vaikuntanathan (BGV '12) leveled FHE scheme over
`R_q = ℤ_q[X] / (X^d + 1)` built on `AutomorphismKeySwitch`:

1. **Centered Lift, LSB Encryption, Decryption** (`centerLiftPoly`, `bgvEncrypt`, `bgvDecrypt`,
   `bgvDecrypt_correct`, `bgvDecrypt_bgvEncrypt`): recovers `m ∈ R_t` when `2 * ‖v‖_∞ < q`.
2. **Homomorphic Ops & `t`-Scaled KSK** (`IsBGVKSK`, `bgvAdd`, `bgvAdd_correct`, `bgvTensorMul`,
   `bgvRelin`, `bgvMul`, `bgvMul_phase_and_noise_le`, `bgvMul_correct`, `bgvAutomorphKS`,
   `bgvAutomorphKS_correct`).
3. **BGV Modulus Switching** (`bgvRoundCongruent` with pure-`ℤ` bound `2 * |q * x' - q' * x| ≤ q*t`,
   `bgvModSwitch`, `bgvModSwitch_phase_and_noise_le`): preserves `v' ≡ v [ZMOD t]` under
   `q' ≡ q [MOD t]` with `‖v'‖_∞ ≤ (q'/q) * ‖v‖_∞ + t * (1 + d * B_s)`.
4. **Leveled Circuit Evaluation** (`BGVLeveledParams`, `BGVCircuit`, `bgv_leveled_correct`).
5. **IND-CPA from Rank-1 `DecisionModuleLWE` & Circular Security** (`bgv_indcpa_advantage_le`,
   `bgv_indcpa_of_moduleLWEWith`, `bgv_indcpa_of_moduleLWE`, `BGVCircularSecure`,
   `bgv_evalKey_indcpa_advantage_le`, `bgv_evalKey_indcpa_of_circularSecure`).
6. **Non-Vacuity Witness** (`witness_bgv_d4_t2_q1021_q127`): `d = 4, t = 2, q₁ = 1021, q₀ = 127`.

## References
* Z. Brakerski, C. Gentry, V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*, ITCS 2012 (doi:10.1145/2090236.2090262) / ACM TOCT 2014 (doi:10.1145/2633600).
* C. Gentry, S. Halevi, N. P. Smart, *Fully Homomorphic Encryption with Polylog Overhead*,
  EUROCRYPT 2012, LNCS 7237, pp. 465–482 (doi:10.1007/978-3-642-29011-4_28).
* V. Lyubashevsky, C. Peikert, O. Regev, *On Ideal Lattices and Learning with Errors over Rings*,
  EUROCRYPT 2010, LNCS 6110, pp. 1–23 (doi:10.1007/978-3-642-13190-5_1).
-/

public section

namespace PaperLib.InformationTheory.Cryptography.RingLWE

open Cslib Cslib.Crypto Probability
open scoped NNReal

/-! ## Section 1: Centered Lift, BGV Encryption, and Bounded-Noise Decryption -/

/-- Coefficientwise centered integer lift `(-q/2, q/2]` of a polynomial in `Negacyclic (ZMod q) d`
via `ZMod.valMinAbs`. -/
@[expose] def centerLiftPoly {d q : ℕ} (p : Negacyclic (ZMod q) d) : Negacyclic ℤ d :=
  Negacyclic.ofCoeffs fun i => (p.coeffs i).valMinAbs

@[simp] theorem coeffs_centerLiftPoly {d q : ℕ} (p : Negacyclic (ZMod q) d) (i : Fin d) :
    (centerLiftPoly p).coeffs i = (p.coeffs i).valMinAbs := rfl

/-- Reducing `centerLiftPoly p` modulo `q` recovers `p`. -/
@[simp] theorem castPoly_centerLiftPoly {d q : ℕ} (p : Negacyclic (ZMod q) d) :
    castPoly (q := q) (centerLiftPoly p) = p := by ext i; simp [castPoly, centerLiftPoly]

/-- Every coefficient of `centerLiftPoly p` has magnitude at most `q / 2`. -/
theorem abs_centerLiftPoly_le {d q : ℕ} [NeZero q] (p : Negacyclic (ZMod q) d) (i : Fin d) :
    |(centerLiftPoly p).coeffs i| ≤ (q / 2 : ℕ) := by
  rw [coeffs_centerLiftPoly, ← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr (ZMod.natAbs_valMinAbs_le (p.coeffs i))

/-- If every coefficient of `v : Negacyclic ℤ d` satisfies `2 * |v.coeffs i| < q`, then
`centerLiftPoly (castPoly v) = v`. -/
theorem centerLiftPoly_castPoly_eq {d q : ℕ} [NeZero q] {v : Negacyclic ℤ d}
    (hv : ∀ i : Fin d, 2 * |v.coeffs i| < q) :
    centerLiftPoly (castPoly (q := q) v) = v := by
  ext i; rw [coeffs_centerLiftPoly, coeffs_castPoly]; have hi := hv i
  refine (ZMod.valMinAbs_spec (v.coeffs i : ZMod q) (v.coeffs i)).mpr ⟨rfl, ?_, ?_⟩ <;>
    (rcases le_or_gt 0 (v.coeffs i) with h0 | h0
     · rw [abs_of_nonneg h0] at hi; omega
     · rw [abs_of_neg h0] at hi; omega)

/-- `castPoly` intertwines integer scalar multiplication with modular scalar multiplication. -/
theorem castPoly_smul_int {d q : ℕ} (c : ℤ) (p : Negacyclic ℤ d) :
    castPoly (q := q) (c • p) = (c : ZMod q) • castPoly (q := q) p := by
  ext i
  simp only [coeffs_castPoly, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, Int.cast_mul]

/-- `castPoly` intertwines `((c : ℕ) : ℤ) • _` with `(c : ZMod q) • _`. -/
theorem castPoly_smul_nat {d q : ℕ} (c : ℕ) (p : Negacyclic ℤ d) :
    castPoly (q := q) ((c : ℤ) • p) = (c : ZMod q) • castPoly (q := q) p := by
  simpa only [Int.cast_natCast] using castPoly_smul_int (q := q) (c : ℤ) p

/-- Any integer multiple of `t` vanishes under `castPoly (q := t)`. -/
theorem castPoly_smul_mod_self {d t : ℕ} (e : Negacyclic ℤ d) :
    castPoly (q := t) ((t : ℤ) • e) = 0 := by rw [castPoly_smul_nat, ZMod.natCast_self, zero_smul]

/-- Coefficientwise congruence modulo `t` is equivalent to equality under `castPoly (q := t)`. -/
theorem modEq_iff_castPoly_eq {d t : ℕ} (p₁ p₂ : Negacyclic ℤ d) :
    (∀ i : Fin d, p₁.coeffs i ≡ p₂.coeffs i [ZMOD t]) ↔
      castPoly (q := t) p₁ = castPoly (q := t) p₂ :=
  ⟨fun h => by
     ext i; simpa only [coeffs_castPoly] using (ZMod.intCast_eq_intCast_iff _ _ t).mpr (h i),
   fun h i => by
     simpa only [coeffs_castPoly] using (ZMod.intCast_eq_intCast_iff _ _ t).mp
       (congrArg (fun p : Negacyclic (ZMod t) d => p.coeffs i) h)⟩

/-- Symmetric BGV RLWE encryption of `m : Negacyclic (ZMod t) d` under secret `s`, mask `a`, and
integer error `e`: produces `(a, a * s + centerLiftPoly m + t • e)` over `Negacyclic (ZMod q) d`. -/
@[expose] def bgvEncrypt (t : ℕ) {d q : ℕ} (s a : Negacyclic (ZMod q) d)
    (e : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d) : RLWECt d q :=
  (a, a * s + castPoly (centerLiftPoly m + (t : ℤ) • e))

/-- BGV decryption: centered lift of `rlwePhase s ct = b - a * s` into `(-q/2, q/2]` reduced
modulo `t`. -/
@[expose] def bgvDecrypt (t : ℕ) {d q : ℕ} (s : Negacyclic (ZMod q) d)
    (ct : RLWECt d q) : Negacyclic (ZMod t) d :=
  castPoly (q := t) (centerLiftPoly (rlwePhase s ct))

/-- Decryption phase of a fresh BGV ciphertext is `castPoly (centerLiftPoly m + t • e)`. -/
@[simp] theorem rlwePhase_bgvEncrypt (t : ℕ) {d q : ℕ} (s a : Negacyclic (ZMod q) d)
    (e : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d) :
    rlwePhase s (bgvEncrypt t s a e m) = castPoly (centerLiftPoly m + (t : ℤ) • e) := by
  simp only [rlwePhase, bgvEncrypt]; ring

/-- General BGV decryption correctness: any ciphertext with phase `castPoly v` where `v` reduces
to `m` modulo `t` and satisfies `2 * ‖v‖_∞ < q` decrypts to `m`. -/
theorem bgvDecrypt_of_phase {d t q : ℕ} [NeZero q] (s : Negacyclic (ZMod q) d) (ct : RLWECt d q)
    (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d) (hphase : rlwePhase s ct = castPoly v)
    (hmod : castPoly (q := t) v = m) (hnoise : ∀ i : Fin d, 2 * |v.coeffs i| < q) :
    bgvDecrypt t s ct = m := by
  rw [bgvDecrypt, hphase, centerLiftPoly_castPoly_eq hnoise, hmod]

/-- **BGV decryption correctness**: if `rlwePhase s ct = castPoly (m_ℤ + t • e)` and
`2 * ‖m_ℤ + t • e‖_∞ < q`, then `bgvDecrypt t s ct = castPoly (q := t) m_ℤ`. -/
theorem bgvDecrypt_correct {d t q : ℕ} [NeZero q]
    (s : Negacyclic (ZMod q) d) (ct : RLWECt d q) (m_int e : Negacyclic ℤ d)
    (hphase : rlwePhase s ct = castPoly (m_int + (t : ℤ) • e))
    (hnoise : ∀ i : Fin d, 2 * |(m_int + (t : ℤ) • e).coeffs i| < q) :
    bgvDecrypt t s ct = castPoly (q := t) m_int :=
  bgvDecrypt_of_phase s ct (m_int + (t : ℤ) • e) (castPoly (q := t) m_int) hphase
    (by rw [map_add, castPoly_smul_mod_self, add_zero]) hnoise

private theorem two_mul_abs_lt_of_le {a : ℤ} {B q : ℕ} (ha : |a| ≤ B) (hq : 2 * B < q) :
    2 * |a| < q := by
  have hq' : (2 : ℤ) * (B : ℤ) < (q : ℤ) := by exact_mod_cast hq
  linarith

/-- Fresh BGV encryption decrypts to `m` whenever `‖e‖_∞ ≤ B_e` and `2 * (t / 2 + t * B_e) < q`. -/
theorem bgvDecrypt_bgvEncrypt {d t q B_e : ℕ} [NeZero t] [NeZero q]
    (s a : Negacyclic (ZMod q) d) (e : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (he : ∀ i : Fin d, |e.coeffs i| ≤ B_e) (hq : 2 * (t / 2 + t * B_e) < q) :
    bgvDecrypt t s (bgvEncrypt t s a e m) = m := by
  have hv : ∀ i : Fin d, 2 * |(centerLiftPoly m + (t : ℤ) • e).coeffs i| < q := fun i => by
    refine two_mul_abs_lt_of_le (B := t / 2 + t * B_e) ?_ hq
    have hm := abs_centerLiftPoly_le m i
    have htri : |(centerLiftPoly m + (t : ℤ) • e).coeffs i| ≤
        |(centerLiftPoly m).coeffs i| + (t : ℤ) * |e.coeffs i| := by
      simpa only [Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
        smul_eq_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg t)] using
        abs_add_le ((centerLiftPoly m).coeffs i) ((t : ℤ) * e.coeffs i)
    have hmul := mul_le_mul_of_nonneg_left (he i) (Int.natCast_nonneg t)
    rw [Nat.cast_add, Nat.cast_mul]; linarith
  simpa only [castPoly_centerLiftPoly] using
    bgvDecrypt_correct (t := t) s (bgvEncrypt t s a e m) (centerLiftPoly m) e
      (rlwePhase_bgvEncrypt t s a e m) hv

/-! ## Section 2: Homomorphic Addition, Multiplication + Relinearization, and Automorphisms -/

/-- **Critical BGV KSK guard**: a BGV key-switching key from `s_in` to `s` scales every KSK error
by `t`: `rlwePhase s (ksk j) = 2^(j * b) • s_in + t • castPoly (e_int j)`, ensuring key-switching
noise is `≡ 0 (mod t)` and never corrupts LSB plaintexts. -/
@[expose] def IsBGVKSK {d t q ℓ : ℕ} (b : ℕ) (s s_in : Negacyclic (ZMod q) d)
    (ksk : RLWEKeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d) : Prop :=
  ∀ j : Fin ℓ,
    rlwePhase s (ksk j) =
      (2 ^ (j.val * b) : ZMod q) • s_in + (t : ZMod q) • castPoly (e_int j)

/-- Homomorphic addition of two BGV ciphertexts at the same modulus `q`. -/
@[expose] def bgvAdd {d q : ℕ} (ct₁ ct₂ : RLWECt d q) : RLWECt d q := ct₁ + ct₂

/-- Exact phase and `ℓ_∞` noise bound for `bgvAdd`: noise adds to at most `B₁ + B₂`. -/
theorem bgvAdd_phase_and_noise_le {d t q B₁ B₂ : ℕ} (s : Negacyclic (ZMod q) d)
    (ct₁ ct₂ : RLWECt d q) (v₁ v₂ : Negacyclic ℤ d) (m₁ m₂ : Negacyclic (ZMod t) d)
    (hph₁ : rlwePhase s ct₁ = castPoly v₁) (hph₂ : rlwePhase s ct₂ = castPoly v₂)
    (hm₁ : castPoly (q := t) v₁ = m₁) (hm₂ : castPoly (q := t) v₂ = m₂)
    (hv₁ : ∀ i : Fin d, |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin d, |v₂.coeffs i| ≤ B₂) :
    let v_add := v₁ + v₂
    rlwePhase s (bgvAdd ct₁ ct₂) = castPoly v_add ∧ castPoly (q := t) v_add = m₁ + m₂ ∧
      ∀ i : Fin d, |v_add.coeffs i| ≤ (B₁ + B₂ : ℕ) := by
  refine ⟨by rw [bgvAdd, rlwePhase_add, hph₁, hph₂, map_add],
    by rw [map_add, hm₁, hm₂], fun i => ?_⟩
  rw [Negacyclic.coeffs_add, Pi.add_apply]
  have := abs_add_le (v₁.coeffs i) (v₂.coeffs i); have := hv₁ i; have := hv₂ i; push_cast; linarith

/-- **BGV homomorphic addition correctness**: if `2 * (B₁ + B₂) < q`, then `bgvAdd ct₁ ct₂`
decrypts to `m₁ + m₂`. -/
theorem bgvAdd_correct {d t q B₁ B₂ : ℕ} [NeZero q] (s : Negacyclic (ZMod q) d)
    (ct₁ ct₂ : RLWECt d q) (v₁ v₂ : Negacyclic ℤ d) (m₁ m₂ : Negacyclic (ZMod t) d)
    (hph₁ : rlwePhase s ct₁ = castPoly v₁) (hph₂ : rlwePhase s ct₂ = castPoly v₂)
    (hm₁ : castPoly (q := t) v₁ = m₁) (hm₂ : castPoly (q := t) v₂ = m₂)
    (hv₁ : ∀ i : Fin d, |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin d, |v₂.coeffs i| ≤ B₂)
    (hq : 2 * (B₁ + B₂) < q) : bgvDecrypt t s (bgvAdd ct₁ ct₂) = m₁ + m₂ := by
  obtain ⟨hph, hmod, hbd⟩ :=
    bgvAdd_phase_and_noise_le s ct₁ ct₂ v₁ v₂ m₁ m₂ hph₁ hph₂ hm₁ hm₂ hv₁ hv₂
  exact bgvDecrypt_of_phase s (bgvAdd ct₁ ct₂) (v₁ + v₂) (m₁ + m₂) hph hmod
    fun i => two_mul_abs_lt_of_le (hbd i) hq

/-- A 3-component BGV tensor-product ciphertext `(c₀, c₁, c₂)` with quadratic phase
`c₀ + c₁ * s + c₂ * s^2`. -/
abbrev BGVQuadCt (d q : ℕ) : Type :=
  Negacyclic (ZMod q) d × Negacyclic (ZMod q) d × Negacyclic (ZMod q) d

/-- Quadratic decryption phase `c₀ + c₁ * s + c₂ * s^2` of a 3-component BGV ciphertext. -/
@[expose] def bgvQuadPhase {d q : ℕ} (s : Negacyclic (ZMod q) d) (qct : BGVQuadCt d q) :
    Negacyclic (ZMod q) d := qct.1 + qct.2.1 * s + qct.2.2 * s ^ 2

/-- BGV tensor product `(b₁ * b₂, -(a₁ * b₂ + a₂ * b₁), a₁ * a₂)` of two RLWE ciphertexts. -/
@[expose] def bgvTensorMul {d q : ℕ} (ct₁ ct₂ : RLWECt d q) : BGVQuadCt d q :=
  (ct₁.2 * ct₂.2, -(ct₁.1 * ct₂.2 + ct₂.1 * ct₁.2), ct₁.1 * ct₂.1)

/-- The quadratic phase of `bgvTensorMul ct₁ ct₂` equals `rlwePhase s ct₁ * rlwePhase s ct₂`. -/
theorem bgvQuadPhase_bgvTensorMul {d q : ℕ} (s : Negacyclic (ZMod q) d) (ct₁ ct₂ : RLWECt d q) :
    bgvQuadPhase s (bgvTensorMul ct₁ ct₂) = rlwePhase s ct₁ * rlwePhase s ct₂ := by
  simp only [bgvQuadPhase, bgvTensorMul, rlwePhase]; ring

/-- BGV relinearization mapping `(c₀, c₁, c₂)` back to `RLWECt d q` via `rlweKeySwitch` with a
`t`-scaled relinearization key `rlk` for `s^2 → s`. -/
@[expose] def bgvRelin {d q : ℕ} (b ℓ : ℕ) (rlk : RLWEKeySwitchKey d q ℓ) (qct : BGVQuadCt d q) :
    RLWECt d q := (-qct.2.1, qct.1) - rlweKeySwitch b ℓ rlk (qct.2.2, 0)

/-- Full BGV homomorphic multiplication: `bgvTensorMul` followed by `bgvRelin`. -/
@[expose] def bgvMul {d q : ℕ} (b ℓ : ℕ) (rlk : RLWEKeySwitchKey d q ℓ) (ct₁ ct₂ : RLWECt d q) :
    RLWECt d q := bgvRelin b ℓ rlk (bgvTensorMul ct₁ ct₂)

private theorem castPoly_t_ksNoise_sum {d t q ℓ : ℕ} (u e_int : Fin ℓ → Negacyclic ℤ d) :
    (∑ j : Fin ℓ, castPoly (q := q) (u j) * ((t : ZMod q) • castPoly (e_int j))) =
      castPoly ((t : ℤ) • ksNoise u e_int) := by
  rw [castPoly_smul_nat, ksNoise, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_smul_comm]

private theorem abs_t_ksNoise_le {d t q ℓ B_u B_ksk : ℕ} (b : ℕ) (hBu : 2 ^ b ≤ B_u)
    (a : Negacyclic (ZMod q) d) {e_int : Fin ℓ → Negacyclic ℤ d}
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) (i : Fin d) :
    |((t : ℤ) • ksNoise (polyDecomp b ℓ a) e_int).coeffs i| ≤ (t * ℓ * d * B_u * B_ksk : ℕ) := by
  have hbd := abs_ksNoise_le (fun j r =>
    (abs_polyDecomp_le b ℓ a j r).trans (Int.ofNat_le.mpr hBu)) he i
  rw [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg (Int.natCast_nonneg t)]
  have hmul := mul_le_mul_of_nonneg_left hbd (Int.natCast_nonneg t)
  push_cast at hmul ⊢; linarith

/-- Exact phase identity and `ℓ_∞` noise bound for `bgvRelin` with a `t`-scaled relinearization key
`rlk` for `s^2 → s`. -/
theorem bgvRelin_phase_and_noise_le {d t q : ℕ} [NeZero q] (b ℓ B_u B_ksk : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b)) (hBu : 2 ^ b ≤ B_u)
    (s : Negacyclic (ZMod q) d) (rlk : RLWEKeySwitchKey d q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ d)
    (hrlk : IsBGVKSK (t := t) b s (s ^ 2) rlk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) (qct : BGVQuadCt d q) :
    let e_ks := ksNoise (polyDecomp b ℓ qct.2.2) e_int
    rlwePhase s (bgvRelin b ℓ rlk qct) = bgvQuadPhase s qct + castPoly ((t : ℤ) • e_ks) ∧
      ∀ i : Fin d, |((t : ℤ) • e_ks).coeffs i| ≤ (t * ℓ * d * B_u * B_ksk : ℕ) := by
  have hks := rlweKeySwitch_phase b ℓ hq s (s ^ 2) rlk
    (fun j => (t : ZMod q) • castPoly (e_int j)) hrlk (qct.2.2, 0)
  refine ⟨?_, abs_t_ksNoise_le b hBu qct.2.2 he⟩
  rw [bgvRelin, rlwePhase_sub, hks, castPoly_t_ksNoise_sum]
  simp only [rlwePhase, bgvQuadPhase]; ring

/-- **BGV multiplication + relinearization phase and noise bound**:
under a `t`-scaled relinearization key for `s^2 → s`, `bgvMul b ℓ rlk ct₁ ct₂` has integer phase
`v_mul = v₁ * v₂ + t • e_ks` with `v_mul ≡ m₁ * m₂ (mod t)` and
`‖v_mul‖_∞ ≤ d * B₁ * B₂ + t * ℓ * d * B_u * B_ksk`. -/
theorem bgvMul_phase_and_noise_le {d t q : ℕ} [NeZero q] (b ℓ B_u B_ksk B₁ B₂ : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b)) (hBu : 2 ^ b ≤ B_u)
    (s : Negacyclic (ZMod q) d) (rlk : RLWEKeySwitchKey d q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ d)
    (hrlk : IsBGVKSK (t := t) b s (s ^ 2) rlk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) (ct₁ ct₂ : RLWECt d q)
    (v₁ v₂ : Negacyclic ℤ d) (m₁ m₂ : Negacyclic (ZMod t) d)
    (hph₁ : rlwePhase s ct₁ = castPoly v₁) (hph₂ : rlwePhase s ct₂ = castPoly v₂)
    (hm₁ : castPoly (q := t) v₁ = m₁) (hm₂ : castPoly (q := t) v₂ = m₂)
    (hv₁ : ∀ i : Fin d, |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin d, |v₂.coeffs i| ≤ B₂) :
    let e_ks := ksNoise (polyDecomp b ℓ (ct₁.1 * ct₂.1)) e_int
    let v_mul := v₁ * v₂ + (t : ℤ) • e_ks
    rlwePhase s (bgvMul b ℓ rlk ct₁ ct₂) = castPoly v_mul ∧
      castPoly (q := t) v_mul = m₁ * m₂ ∧
      ∀ i : Fin d, |v_mul.coeffs i| ≤ (d * B₁ * B₂ + t * ℓ * d * B_u * B_ksk : ℕ) := by
  obtain ⟨hrelin_ph, hrelin_bd⟩ :=
    bgvRelin_phase_and_noise_le b ℓ B_u B_ksk hq hBu s rlk e_int hrlk he (bgvTensorMul ct₁ ct₂)
  refine ⟨?_, by rw [map_add, map_mul, hm₁, hm₂, castPoly_smul_mod_self, add_zero], fun i => ?_⟩
  · rw [bgvMul, hrelin_ph, bgvQuadPhase_bgvTensorMul, hph₁, hph₂, ← map_mul, ← map_add]; rfl
  · rw [Negacyclic.coeffs_add, Pi.add_apply]
    have hprod : |(v₁ * v₂).coeffs i| ≤ (d * B₁ * B₂ : ℕ) := by
      simpa only [Negacyclic.coeffs_mul, Nat.cast_mul] using abs_negacyclicMul_le hv₁ hv₂ i
    have hks : |((t : ℤ) • ksNoise (polyDecomp b ℓ (ct₁.1 * ct₂.1)) e_int).coeffs i| ≤
        (t * ℓ * d * B_u * B_ksk : ℕ) := hrelin_bd i
    have htri := abs_add_le ((v₁ * v₂).coeffs i)
      (((t : ℤ) • ksNoise (polyDecomp b ℓ (ct₁.1 * ct₂.1)) e_int).coeffs i)
    push_cast at hprod hks ⊢; linarith

/-- **BGV homomorphic multiplication correctness**: whenever
`2 * (d * B₁ * B₂ + t * ℓ * d * B_u * B_ksk) < q`, `bgvMul b ℓ rlk ct₁ ct₂` decrypts to
`m₁ * m₂`. -/
theorem bgvMul_correct {d t q : ℕ} [NeZero q] (b ℓ B_u B_ksk B₁ B₂ : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b)) (hBu : 2 ^ b ≤ B_u) (s : Negacyclic (ZMod q) d)
    (rlk : RLWEKeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (hrlk : IsBGVKSK (t := t) b s (s ^ 2) rlk e_int) (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct₁ ct₂ : RLWECt d q) (v₁ v₂ : Negacyclic ℤ d) (m₁ m₂ : Negacyclic (ZMod t) d)
    (hph₁ : rlwePhase s ct₁ = castPoly v₁) (hph₂ : rlwePhase s ct₂ = castPoly v₂)
    (hm₁ : castPoly (q := t) v₁ = m₁) (hm₂ : castPoly (q := t) v₂ = m₂)
    (hv₁ : ∀ i : Fin d, |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin d, |v₂.coeffs i| ≤ B₂)
    (hdec : 2 * (d * B₁ * B₂ + t * ℓ * d * B_u * B_ksk) < q) :
    bgvDecrypt t s (bgvMul b ℓ rlk ct₁ ct₂) = m₁ * m₂ := by
  obtain ⟨hph, hmod, hbd⟩ := bgvMul_phase_and_noise_le b ℓ B_u B_ksk B₁ B₂ hq hBu s rlk e_int
    hrlk he ct₁ ct₂ v₁ v₂ m₁ m₂ hph₁ hph₂ hm₁ hm₂ hv₁ hv₂
  exact bgvDecrypt_of_phase s (bgvMul b ℓ rlk ct₁ ct₂) _ (m₁ * m₂) hph hmod
    fun i => two_mul_abs_lt_of_le (hbd i) hdec

/-- BGV Galois automorphism `τ_k` followed by key-switching from `τ_k(s)` back to `s` using a
`t`-scaled automorphism key-switching key `autk`. -/
@[expose] def bgvAutomorphKS {d q : ℕ} (hd : d ≠ 0) (b ℓ : ℕ)
    (k : ℕ) (hk : Odd k) (autk : RLWEKeySwitchKey d q ℓ) (ct : RLWECt d q) : RLWECt d q :=
  rlweAutomorphKS hd b ℓ k hk autk ct

/-- Exact phase and noise bound for `bgvAutomorphKS` under a `t`-scaled automorphism KSK. -/
theorem bgvAutomorphKS_phase_and_noise_le {d t q : ℕ} [NeZero q] (hd : d ≠ 0)
    (b ℓ B_u B_ksk B : ℕ) (hq : q ≤ 2 ^ (ℓ * b)) (hBu : 2 ^ b ≤ B_u)
    (k : ℕ) (hk : Odd k) (hcop : Nat.Coprime k d) (s : Negacyclic (ZMod q) d)
    (autk : RLWEKeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (haut : IsBGVKSK (t := t) b s (galoisAutomorph hd k hk s) autk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) (ct : RLWECt d q)
    (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (hph : rlwePhase s ct = castPoly v) (hm : castPoly (q := t) v = m)
    (hv : ∀ i : Fin d, |v.coeffs i| ≤ B) :
    let e_ks := ksNoise (polyDecomp b ℓ (galoisAutomorph hd k hk ct.1)) e_int
    let v_aut := galoisAutomorph hd k hk v - (t : ℤ) • e_ks
    rlwePhase s (bgvAutomorphKS hd b ℓ k hk autk ct) = castPoly v_aut ∧
      castPoly (q := t) v_aut = galoisAutomorph hd k hk m ∧
      ∀ i : Fin d, |v_aut.coeffs i| ≤ (B + t * ℓ * d * B_u * B_ksk : ℕ) := by
  have hks := rlweAutomorphKS_phase_eq hd b ℓ hq k hk s autk
    (fun j => (t : ZMod q) • castPoly (e_int j)) haut ct
  refine ⟨by rw [bgvAutomorphKS, hks, hph, ← castPoly_galoisAutomorph, castPoly_t_ksNoise_sum,
      ← map_sub],
    by rw [map_sub, castPoly_galoisAutomorph, hm, castPoly_smul_mod_self, sub_zero], fun i => ?_⟩
  rw [Negacyclic.coeffs_sub, Pi.sub_apply]
  have htau := abs_galoisAutomorph_le hd hk hcop hv i
  have hsc := abs_t_ksNoise_le (t := t) b hBu (galoisAutomorph hd k hk ct.1) he i
  have htri := abs_sub ((galoisAutomorph hd k hk v).coeffs i)
    (((t : ℤ) • ksNoise (polyDecomp b ℓ (galoisAutomorph hd k hk ct.1)) e_int).coeffs i)
  push_cast at hsc ⊢; linarith

/-- **BGV Galois automorphism key-switching correctness**: whenever
`2 * (B + t * ℓ * d * B_u * B_ksk) < q`, `bgvAutomorphKS` decrypts to `τ_k(m)`. -/
theorem bgvAutomorphKS_correct {d t q : ℕ} [NeZero q] (hd : d ≠ 0) (b ℓ B_u B_ksk B : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b)) (hBu : 2 ^ b ≤ B_u) (k : ℕ) (hk : Odd k) (hcop : Nat.Coprime k d)
    (s : Negacyclic (ZMod q) d) (autk : RLWEKeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (haut : IsBGVKSK (t := t) b s (galoisAutomorph hd k hk s) autk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) (ct : RLWECt d q) (v : Negacyclic ℤ d)
    (m : Negacyclic (ZMod t) d) (hph : rlwePhase s ct = castPoly v)
    (hm : castPoly (q := t) v = m) (hv : ∀ i : Fin d, |v.coeffs i| ≤ B)
    (hdec : 2 * (B + t * ℓ * d * B_u * B_ksk) < q) :
    bgvDecrypt t s (bgvAutomorphKS hd b ℓ k hk autk ct) = galoisAutomorph hd k hk m := by
  obtain ⟨hph', hmod', hbd'⟩ := bgvAutomorphKS_phase_and_noise_le hd b ℓ B_u B_ksk B hq hBu
    k hk hcop s autk e_int haut he ct v m hph hm hv
  exact bgvDecrypt_of_phase s (bgvAutomorphKS hd b ℓ k hk autk ct) _ _ hph' hmod'
    fun i => two_mul_abs_lt_of_le (hbd' i) hdec

/-! ## Section 3: BGV Modulus Switching (`bgvRoundCongruent` and `bgvModSwitch`) -/

/-- Closest integer to `(q' / q) * x` congruent to `x` modulo `t`, computed in pure integer
arithmetic via Euclidean division `x + t * ((2 * (q' - q) * x + q * t) / (2 * q * t))`. -/
@[expose] def bgvRoundCongruent (t q q' : ℕ) (x : ℤ) : ℤ :=
  if t = 0 ∨ q = 0 then x
  else
    let D : ℤ := (q : ℤ) * (t : ℤ); let N : ℤ := ((q' : ℤ) - (q : ℤ)) * x
    x + (t : ℤ) * ((2 * N + D) / (2 * D))

/-- `bgvRoundCongruent t q q' x` is always congruent to `x` modulo `t`. -/
theorem bgvRoundCongruent_modEq (t q q' : ℕ) (x : ℤ) :
    bgvRoundCongruent t q q' x ≡ x [ZMOD t] := by
  unfold bgvRoundCongruent; split_ifs <;> first | rfl | exact Int.modEq_add_fac_self

/-- Tight pure-integer rounding bound: `2 * |q * x' - q' * x| ≤ q * t` for `0 < t`, `0 < q`. -/
theorem two_mul_abs_bgvRoundCongruent_error_le {t q : ℕ} (ht : 0 < t) (hq : 0 < q)
    (q' : ℕ) (x : ℤ) :
    2 * |(q : ℤ) * bgvRoundCongruent t q q' x - (q' : ℤ) * x| ≤ (q : ℤ) * (t : ℤ) := by
  unfold bgvRoundCongruent
  rw [ite_eq_right (by omega : ¬ (t = 0 ∨ q = 0))]; dsimp only
  set D : ℤ := (q : ℤ) * (t : ℤ); set N : ℤ := ((q' : ℤ) - (q : ℤ)) * x
  have hD : 0 < D := mul_pos (Int.natCast_pos.mpr hq) (Int.natCast_pos.mpr ht)
  have h2D : 0 < 2 * D := by linarith
  have hdiv := Int.mul_ediv_add_emod (2 * N + D) (2 * D)
  have hr0 := Int.emod_nonneg (2 * N + D) h2D.ne'
  have hrlt := Int.emod_lt_of_pos (2 * N + D) h2D
  have herr : 2 * ((q : ℤ) * (x + (t : ℤ) * ((2 * N + D) / (2 * D))) - (q' : ℤ) * x) =
      D - (2 * N + D) % (2 * D) := by
    have : (q : ℤ) * (x + (t : ℤ) * ((2 * N + D) / (2 * D))) - (q' : ℤ) * x =
        D * ((2 * N + D) / (2 * D)) - N := by simp only [D, N]; ring
    linarith
  have habs : |2 * ((q : ℤ) * (x + (t : ℤ) * ((2 * N + D) / (2 * D))) - (q' : ℤ) * x)| ≤ D := by
    rw [herr, abs_le]; constructor <;> linarith
  simpa only [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ 2 by decide)] using habs

/-- Pure-integer rounding bound: `|q * x' - q' * x| ≤ q * t` for `0 < t`, `0 < q`. -/
theorem abs_bgvRoundCongruent_error_le {t q : ℕ} (ht : 0 < t) (hq : 0 < q)
    (q' : ℕ) (x : ℤ) :
    |(q : ℤ) * bgvRoundCongruent t q q' x - (q' : ℤ) * x| ≤ (q : ℤ) * (t : ℤ) := by
  have h2 := two_mul_abs_bgvRoundCongruent_error_le ht hq q' x
  linarith [abs_nonneg ((q : ℤ) * bgvRoundCongruent t q q' x - (q' : ℤ) * x)]

/-- Apply `bgvRoundCongruent t q q'` coefficientwise to an integer negacyclic polynomial. -/
@[expose] def bgvRoundCongruentPoly {d : ℕ} (t q q' : ℕ) (p : Negacyclic ℤ d) :
    Negacyclic ℤ d :=
  Negacyclic.ofCoeffs fun i => bgvRoundCongruent t q q' (p.coeffs i)

@[simp] theorem coeffs_bgvRoundCongruentPoly {d : ℕ} (t q q' : ℕ) (p : Negacyclic ℤ d)
    (i : Fin d) :
    (bgvRoundCongruentPoly t q q' p).coeffs i = bgvRoundCongruent t q q' (p.coeffs i) := rfl

/-- `bgvRoundCongruentPoly` preserves polynomials modulo `t`. -/
theorem castPoly_bgvRoundCongruentPoly_mod {d : ℕ} (t q q' : ℕ) (p : Negacyclic ℤ d) :
    castPoly (q := t) (bgvRoundCongruentPoly t q q' p) = castPoly (q := t) p :=
  (modEq_iff_castPoly_eq _ _).mp fun i => bgvRoundCongruent_modEq t q q' (p.coeffs i)

/-- **BGV modulus switching**: lifts `ct : RLWECt d q` via `centerLiftPoly`, rounds each
coefficient to the nearest integer congruent modulo `t` to `(q' / q) * x`, and reduces mod `q'`. -/
@[expose] def bgvModSwitch {d : ℕ} (t q q' : ℕ) (ct : RLWECt d q) : RLWECt d q' :=
  (castPoly (q := q') (bgvRoundCongruentPoly t q q' (centerLiftPoly ct.1)),
    castPoly (q := q') (bgvRoundCongruentPoly t q q' (centerLiftPoly ct.2)))

/-- Pure-integer BGV modulus-switching phase identity, mod-`t` plaintext preservation, and
scaled integer noise bound `q * |v'.coeffs i| ≤ q' * |v.coeffs i| + q * t * (1 + d * B_s)`. -/
theorem bgvModSwitch_phase_and_noise_int {d t q q' B_s : ℕ}
    (ht : 0 < t) (hq' : 1 < q') (hq : q' ≤ q) (hmod : q' ≡ q [MOD t])
    (s_int : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s_int.coeffs i| ≤ B_s)
    (ct : RLWECt d q) (v : Negacyclic ℤ d)
    (hphase : rlwePhase (castPoly (q := q) s_int) ct = castPoly (q := q) v) :
    ∃ v' : Negacyclic ℤ d,
      rlwePhase (castPoly (q := q') s_int) (bgvModSwitch t q q' ct) = castPoly (q := q') v' ∧
      (∀ i : Fin d, v'.coeffs i ≡ v.coeffs i [ZMOD t]) ∧
      castPoly (q := t) v' = castPoly (q := t) v ∧
      ∀ i : Fin d,
        (q : ℤ) * |v'.coeffs i| ≤
          (q' : ℤ) * |v.coeffs i| + (q : ℤ) * (t : ℤ) * (1 + (d : ℤ) * (B_s : ℤ)) := by
  have hq_pos : 0 < q := by omega
  let a_int := centerLiftPoly ct.1; let b_int := centerLiftPoly ct.2
  let a'_int := bgvRoundCongruentPoly t q q' a_int
  let b'_int := bgvRoundCongruentPoly t q q' b_int
  have hdvd : ∀ i : Fin d, (q : ℤ) ∣ (b_int - a_int * s_int - v).coeffs i := fun i => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hdiff : castPoly (q := q) (b_int - a_int * s_int - v) = 0 := by
      rw [map_sub, map_sub, map_mul, castPoly_centerLiftPoly, castPoly_centerLiftPoly]
      change rlwePhase (castPoly (q := q) s_int) ct - castPoly (q := q) v = 0
      rw [hphase, sub_self]
    simpa only [coeffs_castPoly, Negacyclic.coeffs_zero, Pi.zero_apply] using
      congrArg (fun p : Negacyclic (ZMod q) d => p.coeffs i) hdiff
  let k : Negacyclic ℤ d := Negacyclic.ofCoeffs fun i => (b_int - a_int * s_int - v).coeffs i / q
  have hk_eq : (q : ℤ) • k = b_int - a_int * s_int - v := by
    ext i; exact Int.mul_ediv_cancel' (hdvd i)
  let v' : Negacyclic ℤ d := b'_int - a'_int * s_int - (q' : ℤ) • k
  have hcast : castPoly (q := t) v' = castPoly (q := t) v := by
    have hq_mod : (q' : ZMod t) = (q : ZMod t) := (ZMod.natCast_eq_natCast_iff q' q t).mpr hmod
    have hsub : b_int - a_int * s_int - (q : ℤ) • k = v := by rw [hk_eq]; abel
    simp only [v', a'_int, b'_int, map_sub, map_mul, castPoly_smul_nat,
      castPoly_bgvRoundCongruentPoly_mod, hq_mod]
    rw [← hsub]; simp only [map_sub, map_mul, castPoly_smul_nat]
  refine ⟨v', by simp only [v', map_sub, map_mul, castPoly_smul_mod_self, sub_zero]; rfl,
    (modEq_iff_castPoly_eq v' v).mpr hcast, hcast, fun i => ?_⟩
  let δ_b := (q : ℤ) • b'_int - (q' : ℤ) • b_int; let δ_a := (q : ℤ) • a'_int - (q' : ℤ) • a_int
  have hqv' : (q : ℤ) • v' = (q' : ℤ) • v + δ_b - δ_a * s_int := by
    have hcomm : (q : ℤ) • ((q' : ℤ) • k) = (q' : ℤ) • ((q : ℤ) • k) := by
      rw [smul_smul, smul_smul, mul_comm]
    have h1 : (q : ℤ) • v' = (q : ℤ) • b'_int - ((q : ℤ) • a'_int) * s_int -
        (q' : ℤ) • (b_int - a_int * s_int - v) := by
      simp only [v', smul_sub, smul_mul_assoc, hcomm, hk_eq]
    rw [h1]; simp only [δ_b, δ_a, smul_sub, smul_mul_assoc, sub_mul]; abel
  have hδ (p : Negacyclic ℤ d) (j : Fin d) :
      |((q : ℤ) • bgvRoundCongruentPoly t q q' p - (q' : ℤ) • p).coeffs j| ≤ (q * t : ℕ) := by
    simpa only [Negacyclic.coeffs_sub, Pi.sub_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
      smul_eq_mul, coeffs_bgvRoundCongruentPoly, Nat.cast_mul] using
      abs_bgvRoundCongruent_error_le ht hq_pos q' (p.coeffs j)
  have hmul : |(δ_a * s_int).coeffs i| ≤ (d : ℤ) * ((q : ℤ) * (t : ℤ)) * (B_s : ℤ) := by
    simpa only [Negacyclic.coeffs_mul, Nat.cast_mul] using abs_negacyclicMul_le (hδ a_int) hs i
  have hi_eq := congrArg (fun p : Negacyclic ℤ d => p.coeffs i) hqv'
  simp only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, Negacyclic.coeffs_sub,
    Pi.sub_apply, Negacyclic.coeffs_add, Pi.add_apply] at hi_eq
  have habs_lhs : |(q : ℤ) * v'.coeffs i| = (q : ℤ) * |v'.coeffs i| := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg q)]
  have hq'_abs : |(q' : ℤ) * v.coeffs i| = (q' : ℤ) * |v.coeffs i| := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg q')]
  have htri1 := abs_sub ((q' : ℤ) * v.coeffs i + δ_b.coeffs i) ((δ_a * s_int).coeffs i)
  have htri2 := abs_add_le ((q' : ℤ) * v.coeffs i) (δ_b.coeffs i)
  have hδb_i : |δ_b.coeffs i| ≤ (q : ℤ) * (t : ℤ) := by simpa only [Nat.cast_mul] using hδ b_int i
  rw [← habs_lhs, hi_eq]; nlinarith

/-- **BGV modulus-switching phase preservation and noise shrinkage**:
under `0 < t`, `1 < q' ≤ q`, and the critical congruence `q' ≡ q [MOD t]`, switching `ct` from
`q` to `q'` yields integer phase `v'` satisfying `v' ≡ v [ZMOD t]` and
`|(v'.coeffs i : ℝ)| ≤ (q' / q : ℝ) * |(v.coeffs i : ℝ)| + t * (1 + d * B_s)`. -/
theorem bgvModSwitch_phase_and_noise_le {d t q q' B_s : ℕ}
    (ht : 0 < t) (hq' : 1 < q') (hq : q' ≤ q) (hmod : q' ≡ q [MOD t])
    (s_int : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s_int.coeffs i| ≤ B_s)
    (ct : RLWECt d q) (v : Negacyclic ℤ d)
    (hphase : rlwePhase (castPoly (q := q) s_int) ct = castPoly (q := q) v) :
    ∃ v' : Negacyclic ℤ d,
      rlwePhase (castPoly (q := q') s_int) (bgvModSwitch t q q' ct) = castPoly (q := q') v' ∧
      (∀ i : Fin d, v'.coeffs i ≡ v.coeffs i [ZMOD t]) ∧
      castPoly (q := t) v' = castPoly (q := t) v ∧
      ∀ i : Fin d,
        |(v'.coeffs i : ℝ)| ≤
          ((q' : ℝ) / (q : ℝ)) * |(v.coeffs i : ℝ)| +
            (t : ℝ) * (1 + (d : ℝ) * (B_s : ℝ)) := by
  obtain ⟨v', hph', hmod', hcast', hint⟩ :=
    bgvModSwitch_phase_and_noise_int ht hq' hq hmod s_int hs ct v hphase
  refine ⟨v', hph', hmod', hcast', fun i => ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hreal : (q : ℝ) * |(v'.coeffs i : ℝ)| ≤
      (q' : ℝ) * |(v.coeffs i : ℝ)| + (q : ℝ) * (t : ℝ) * (1 + (d : ℝ) * (B_s : ℝ)) := by
    exact_mod_cast hint i
  have hdiv := div_le_div_of_nonneg_right hreal hq_pos.le
  rw [mul_div_cancel_left₀ _ hq_pos.ne'] at hdiv
  refine hdiv.trans_eq ?_; field_simp [hq_pos.ne']

/-- Decryption correctness after `bgvModSwitch` whenever
`2 * ((q' / q) * B_v + t * (1 + d * B_s)) < q'`. -/
theorem bgvModSwitch_correct {d t q q' B_s : ℕ} [NeZero q']
    (ht : 0 < t) (hq' : 1 < q') (hq : q' ≤ q) (hmod : q' ≡ q [MOD t])
    (s_int : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s_int.coeffs i| ≤ B_s)
    (ct : RLWECt d q) (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (hphase : rlwePhase (castPoly (q := q) s_int) ct = castPoly (q := q) v)
    (hm : castPoly (q := t) v = m) {B_v : ℝ} (hv : ∀ i : Fin d, |(v.coeffs i : ℝ)| ≤ B_v)
    (hdec : 2 * (((q' : ℝ) / (q : ℝ)) * B_v + (t : ℝ) * (1 + (d : ℝ) * (B_s : ℝ))) < q') :
    bgvDecrypt t (castPoly (q := q') s_int) (bgvModSwitch t q q' ct) = m := by
  obtain ⟨v', hph', _, hcast', hbd⟩ :=
    bgvModSwitch_phase_and_noise_le ht hq' hq hmod s_int hs ct v hphase
  refine bgvDecrypt_of_phase (castPoly (q := q') s_int) (bgvModSwitch t q q' ct) v' m
    hph' (hcast'.trans hm) fun i => ?_
  have h1 := hbd i
  have h2 := mul_le_mul_of_nonneg_left (hv i) (show (0 : ℝ) ≤ (q' : ℝ) / (q : ℝ) by positivity)
  have hlt : (2 : ℝ) * |(v'.coeffs i : ℝ)| < (q' : ℝ) := by linarith
  exact_mod_cast hlt

/-! ## Section 4: `L`-Level BGV Circuit Evaluation (`bgv_leveled_correct`) -/

/-- Parameter chain for `L`-level BGV evaluation over `Negacyclic (ZMod t) d`: level `L` is the
fresh level and level `0` is the bottom output level, enforcing `2 ≤ t`, `Nat.Coprime t (q ℓ)`,
and `q ℓ ≡ q (ℓ + 1) [MOD t]`. -/
structure BGVLeveledParams (d t L : ℕ) where
  /-- Level moduli `q 0 ≤ q 1 ≤ ... ≤ q L`. -/
  q : ℕ → ℕ
  /-- Base-`2^(b ℓ)` gadget bit-width at level `ℓ`. -/
  b : ℕ → ℕ
  /-- Gadget decomposition length at level `ℓ`. -/
  ksLen : ℕ → ℕ
  /-- Digit `ℓ_∞` bound at level `ℓ` (`2 ^ b ℓ ≤ digitBd ℓ`). -/
  digitBd : ℕ → ℕ
  /-- `ℓ_∞` noise bound for fresh encryptions at level `L`. -/
  freshBd : ℕ
  /-- `ℓ_∞` bound on KSK error polynomials across all levels. -/
  kskBd : ℕ
  /-- `ℓ_∞` bound on the integer secret key `s_int`. -/
  secretBd : ℕ
  /-- Plaintext modulus satisfies `2 ≤ t`. -/
  ht : 2 ≤ t
  /-- Every level modulus `q ℓ` (`ℓ ≤ L`) is coprime to `t`. -/
  hcop : ∀ ℓ ≤ L, Nat.Coprime t (q ℓ)
  /-- Every level modulus exceeds `1`. -/
  hq_gt_one : ∀ ℓ ≤ L, 1 < q ℓ
  /-- Level moduli are nondecreasing from bottom (`0`) to top (`L`). -/
  hq_mono : ∀ ℓ < L, q ℓ ≤ q (ℓ + 1)
  /-- Critical BGV modulus-switching congruence: `q ℓ ≡ q (ℓ + 1) [MOD t]`. -/
  hq_mod : ∀ ℓ < L, q ℓ ≡ q (ℓ + 1) [MOD t]
  /-- Base-`2^(b ℓ)` decomposition covers `q ℓ`. -/
  hq_decomp : ∀ ℓ ≤ L, q ℓ ≤ 2 ^ (ksLen ℓ * b ℓ)
  /-- Digit bound dominates `2 ^ b ℓ`. -/
  hBu : ∀ ℓ ≤ L, 2 ^ b ℓ ≤ digitBd ℓ

/-- Every level modulus `q ℓ` (`ℓ ≤ L`) in `BGVLeveledParams` is nonzero. -/
theorem BGVLeveledParams.q_ne_zero {d t L : ℕ} (P : BGVLeveledParams d t L)
    {ℓ : ℕ} (hℓ : ℓ ≤ L) : P.q ℓ ≠ 0 := by
  have := P.hq_gt_one ℓ hℓ; omega

/-- A leveled arithmetic circuit of depth `L` over `Negacyclic (ZMod t) d`, indexed by its output
level `ℓ ≤ L`. -/
inductive BGVCircuit (d t L : ℕ) : ℕ → Type
  | input (idx : ℕ) : BGVCircuit d t L L
  | add {ℓ : ℕ} (c₁ c₂ : BGVCircuit d t L ℓ) : BGVCircuit d t L ℓ
  | mulModSwitch {ℓ : ℕ} (hℓ : ℓ < L) (c₁ c₂ : BGVCircuit d t L (ℓ + 1)) : BGVCircuit d t L ℓ
  | modSwitch {ℓ : ℕ} (hℓ : ℓ < L) (c : BGVCircuit d t L (ℓ + 1)) : BGVCircuit d t L ℓ

/-- Plaintext semantics of a leveled BGV circuit over `Negacyclic (ZMod t) d`. -/
@[expose] def BGVCircuit.evalPlain {d t L : ℕ} (inputs : ℕ → Negacyclic (ZMod t) d) :
    {ℓ : ℕ} → BGVCircuit d t L ℓ → Negacyclic (ZMod t) d
  | _, .input idx => inputs idx
  | _, .add c₁ c₂ => c₁.evalPlain inputs + c₂.evalPlain inputs
  | _, .mulModSwitch _ c₁ c₂ => c₁.evalPlain inputs * c₂.evalPlain inputs
  | _, .modSwitch _ c => c.evalPlain inputs

/-- Homomorphic ciphertext evaluation of a leveled BGV circuit. -/
@[expose] def BGVCircuit.evalCt {d t L : ℕ} (P : BGVLeveledParams d t L)
    (rlk : ∀ ℓ, RLWEKeySwitchKey d (P.q ℓ) (P.ksLen ℓ)) (cts : ℕ → RLWECt d (P.q L)) :
    {ℓ : ℕ} → BGVCircuit d t L ℓ → RLWECt d (P.q ℓ)
  | _, .input idx => cts idx
  | _, .add c₁ c₂ => bgvAdd (c₁.evalCt P rlk cts) (c₂.evalCt P rlk cts)
  | ℓ, .mulModSwitch _ c₁ c₂ =>
      bgvModSwitch t (P.q (ℓ + 1)) (P.q ℓ)
        (bgvMul (P.b (ℓ + 1)) (P.ksLen (ℓ + 1)) (rlk (ℓ + 1))
          (c₁.evalCt P rlk cts) (c₂.evalCt P rlk cts))
  | ℓ, .modSwitch _ c => bgvModSwitch t (P.q (ℓ + 1)) (P.q ℓ) (c.evalCt P rlk cts)

/-- Real-valued worst-case `ℓ_∞` phase-noise bound tracked recursively across a BGV circuit. -/
@[expose] noncomputable def BGVCircuit.noiseBound {d t L : ℕ} (P : BGVLeveledParams d t L) :
    {ℓ : ℕ} → BGVCircuit d t L ℓ → ℝ
  | _, .input _ => (P.freshBd : ℝ)
  | _, .add c₁ c₂ => c₁.noiseBound P + c₂.noiseBound P
  | ℓ, .mulModSwitch _ c₁ c₂ =>
      ((P.q ℓ : ℝ) / (P.q (ℓ + 1) : ℝ)) *
          ((d : ℝ) * c₁.noiseBound P * c₂.noiseBound P +
            (t : ℝ) * (P.ksLen (ℓ + 1) : ℝ) * (d : ℝ) * (P.digitBd (ℓ + 1) : ℝ) * (P.kskBd : ℝ)) +
        (t : ℝ) * (1 + (d : ℝ) * (P.secretBd : ℝ))
  | ℓ, .modSwitch _ c =>
      ((P.q ℓ : ℝ) / (P.q (ℓ + 1) : ℝ)) * c.noiseBound P +
        (t : ℝ) * (1 + (d : ℝ) * (P.secretBd : ℝ))

/-- Every circuit noise bound is nonnegative. -/
theorem BGVCircuit.noiseBound_nonneg {d t L ℓ : ℕ} (P : BGVLeveledParams d t L)
    (c : BGVCircuit d t L ℓ) : 0 ≤ c.noiseBound P := by
  induction c with
  | input _ => exact Nat.cast_nonneg _
  | add _ _ ih₁ ih₂ => exact add_nonneg ih₁ ih₂
  | mulModSwitch _ _ _ ih₁ ih₂ => simp only [BGVCircuit.noiseBound]; positivity
  | modSwitch _ _ ih => simp only [BGVCircuit.noiseBound]; positivity

/-- Additive fan-in at the output level of a circuit since the last modulus switch or input. -/
@[expose] def BGVCircuit.addFactor {d t L : ℕ} : {ℓ : ℕ} → BGVCircuit d t L ℓ → ℕ
  | _, .input _ => 1
  | _, .add c₁ c₂ => c₁.addFactor + c₂.addFactor
  | _, .mulModSwitch _ _ _ => 1
  | _, .modSwitch _ _ => 1

/-- Maximum per-level additive fan-in occurring anywhere inside a leveled BGV circuit. -/
@[expose] def BGVCircuit.maxAddFactor {d t L : ℕ} : {ℓ : ℕ} → BGVCircuit d t L ℓ → ℕ
  | _, .input _ => 1
  | _, .add c₁ c₂ => max (c₁.addFactor + c₂.addFactor) (max c₁.maxAddFactor c₂.maxAddFactor)
  | _, .mulModSwitch _ c₁ c₂ => max 1 (max c₁.maxAddFactor c₂.maxAddFactor)
  | _, .modSwitch _ c => max 1 c.maxAddFactor

/-- `c.addFactor ≤ c.maxAddFactor` for every circuit `c`. -/
theorem BGVCircuit.addFactor_le_maxAddFactor {d t L ℓ : ℕ} (c : BGVCircuit d t L ℓ) :
    c.addFactor ≤ c.maxAddFactor := by
  cases c <;> simp [BGVCircuit.addFactor, BGVCircuit.maxAddFactor]

private theorem abs_negacyclicMul_le_real {d : ℕ} {a b : Negacyclic ℤ d} {B₁ B₂ : ℝ}
    (hB₁ : 0 ≤ B₁) (ha : ∀ i : Fin d, |(a.coeffs i : ℝ)| ≤ B₁)
    (hb : ∀ j : Fin d, |(b.coeffs j : ℝ)| ≤ B₂) (i : Fin d) :
    |((a * b).coeffs i : ℝ)| ≤ (d : ℝ) * B₁ * B₂ := by
  have hrot : ∀ j : Fin d, |((rotMatrix a.coeffs i j : ℤ) : ℝ)| ≤ B₁ := fun j => by
    unfold rotMatrix; simp only [Matrix.of_apply]; split_ifs
    · exact ha _
    · simpa only [Int.cast_neg, abs_neg] using ha _
  have hcoeff : ((a * b).coeffs i : ℝ) =
      ∑ j : Fin d, ((rotMatrix a.coeffs i j : ℤ) : ℝ) * (b.coeffs j : ℝ) := by
    simp only [Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct,
      Int.cast_sum, Int.cast_mul]
  rw [hcoeff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun _ => B₁ * B₂) fun j _ => ?_).trans_eq ?_)
  · rw [abs_mul]; exact mul_le_mul (hrot j) (hb j) (abs_nonneg _) hB₁
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Per-level relinearization keys and `kskBd`-bounded `t`-scaled KSK errors for levels `≤ L`. -/
@[expose] def BGVLeveledParams.ValidRelinKeys {d t L : ℕ} (P : BGVLeveledParams d t L)
    (s_int : Negacyclic ℤ d) (rlk : ∀ j, RLWEKeySwitchKey d (P.q j) (P.ksLen j))
    (e_rlk : ∀ j, Fin (P.ksLen j) → Negacyclic ℤ d) : Prop :=
  (∀ j ≤ L, IsBGVKSK (t := t) (P.b j) (castPoly (q := P.q j) s_int)
    ((castPoly (q := P.q j) s_int) ^ 2) (rlk j) (e_rlk j)) ∧
  (∀ j ≤ L, ∀ r i, |(e_rlk j r).coeffs i| ≤ P.kskBd)

/-- Fresh level-`L` ciphertexts validly encrypting `inputs` with `ℓ_∞` noise at most `P.freshBd`. -/
@[expose] def BGVLeveledParams.ValidFreshInputs {d t L : ℕ} (P : BGVLeveledParams d t L)
    (s_int : Negacyclic ℤ d) (inputs : ℕ → Negacyclic (ZMod t) d)
    (cts : ℕ → RLWECt d (P.q L)) : Prop :=
  ∀ idx, ∃ v : Negacyclic ℤ d,
    rlwePhase (castPoly (q := P.q L) s_int) (cts idx) = castPoly v ∧
    castPoly (q := t) v = inputs idx ∧ ∀ i : Fin d, |v.coeffs i| ≤ P.freshBd

/-- Explicit BGV level-modulus chain inequality maintaining noise invariant `B` across all `L`
levels for additive fan-in bound `A`. -/
@[expose] def BGVLeveledParams.SatisfiesChain {d t L : ℕ} (P : BGVLeveledParams d t L)
    (A : ℕ) (B : ℝ) : Prop :=
  0 ≤ B ∧ (P.freshBd : ℝ) ≤ B ∧
  (∀ j < L,
    ((P.q j : ℝ) / (P.q (j + 1) : ℝ)) *
        ((d : ℝ) * ((A : ℝ) * B) * ((A : ℝ) * B) +
          (t : ℝ) * (P.ksLen (j + 1) : ℝ) * (d : ℝ) * (P.digitBd (j + 1) : ℝ) * (P.kskBd : ℝ)) +
      (t : ℝ) * (1 + (d : ℝ) * (P.secretBd : ℝ)) ≤ B) ∧
  (∀ j < L,
    ((P.q j : ℝ) / (P.q (j + 1) : ℝ)) * ((A : ℝ) * B) +
      (t : ℝ) * (1 + (d : ℝ) * (P.secretBd : ℝ)) ≤ B)

/-- **Inductive phase and noise invariant for leveled BGV circuits**. -/
theorem bgv_circuit_eval_phase_and_noise_le {d t L ℓ : ℕ}
    (P : BGVLeveledParams d t L) (s_int : Negacyclic ℤ d)
    (hs : ∀ i : Fin d, |s_int.coeffs i| ≤ P.secretBd)
    (rlk : ∀ j, RLWEKeySwitchKey d (P.q j) (P.ksLen j))
    (e_rlk : ∀ j, Fin (P.ksLen j) → Negacyclic ℤ d)
    (hrlk : P.ValidRelinKeys s_int rlk e_rlk)
    (inputs : ℕ → Negacyclic (ZMod t) d) (cts : ℕ → RLWECt d (P.q L))
    (hfresh : P.ValidFreshInputs s_int inputs cts)
    (c : BGVCircuit d t L ℓ) :
    ∃ v : Negacyclic ℤ d,
      rlwePhase (castPoly (q := P.q ℓ) s_int) (c.evalCt P rlk cts) = castPoly v ∧
      castPoly (q := t) v = c.evalPlain inputs ∧
      ∀ i : Fin d, |(v.coeffs i : ℝ)| ≤ c.noiseBound P := by
  have ht_pos : 0 < t := by have := P.ht; omega
  induction c with
  | input idx =>
      obtain ⟨v, hph, hmod, hv⟩ := hfresh idx
      refine ⟨v, hph, hmod, fun i => ?_⟩
      simp only [BGVCircuit.noiseBound]; exact_mod_cast hv i
  | add c₁ c₂ ih₁ ih₂ =>
      obtain ⟨v₁, hph₁, hmod₁, hv₁⟩ := ih₁
      obtain ⟨v₂, hph₂, hmod₂, hv₂⟩ := ih₂
      refine ⟨v₁ + v₂, by rw [BGVCircuit.evalCt, bgvAdd, rlwePhase_add, hph₁, hph₂, map_add],
        by rw [BGVCircuit.evalPlain, map_add, hmod₁, hmod₂], fun i => ?_⟩
      have htri : |((v₁ + v₂).coeffs i : ℝ)| ≤ |(v₁.coeffs i : ℝ)| + |(v₂.coeffs i : ℝ)| := by
        simpa only [Negacyclic.coeffs_add, Pi.add_apply, Int.cast_add] using
          abs_add_le (v₁.coeffs i : ℝ) (v₂.coeffs i : ℝ)
      have h1 := hv₁ i; have h2 := hv₂ i; simp only [BGVCircuit.noiseBound]; linarith
  | @mulModSwitch ℓ hℓ c₁ c₂ ih₁ ih₂ =>
      obtain ⟨v₁, hph₁, hmod₁, hv₁⟩ := ih₁; obtain ⟨v₂, hph₂, hmod₂, hv₂⟩ := ih₂
      have hℓ1 : ℓ + 1 ≤ L := hℓ; let : NeZero (P.q (ℓ + 1)) := ⟨P.q_ne_zero hℓ1⟩
      obtain ⟨hrelin_ph, hrelin_bd⟩ := bgvRelin_phase_and_noise_le (t := t) (P.b (ℓ + 1))
        (P.ksLen (ℓ + 1)) (P.digitBd (ℓ + 1)) P.kskBd (P.hq_decomp (ℓ + 1) hℓ1)
        (P.hBu (ℓ + 1) hℓ1) (castPoly (q := P.q (ℓ + 1)) s_int) (rlk (ℓ + 1)) (e_rlk (ℓ + 1))
        (hrlk.1 (ℓ + 1) hℓ1) (hrlk.2 (ℓ + 1) hℓ1)
        (bgvTensorMul (c₁.evalCt P rlk cts) (c₂.evalCt P rlk cts))
      let e_ks := ksNoise (polyDecomp (P.b (ℓ + 1)) (P.ksLen (ℓ + 1))
        ((c₁.evalCt P rlk cts).1 * (c₂.evalCt P rlk cts).1)) (e_rlk (ℓ + 1))
      let v_mul := v₁ * v₂ + (t : ℤ) • e_ks
      have hmul_ph : rlwePhase (castPoly (q := P.q (ℓ + 1)) s_int)
          (bgvMul (P.b (ℓ + 1)) (P.ksLen (ℓ + 1)) (rlk (ℓ + 1))
            (c₁.evalCt P rlk cts) (c₂.evalCt P rlk cts)) = castPoly v_mul := by
        rw [bgvMul, hrelin_ph, bgvQuadPhase_bgvTensorMul, hph₁, hph₂, ← map_mul, ← map_add]; rfl
      have hmul_mod : castPoly (q := t) v_mul = c₁.evalPlain inputs * c₂.evalPlain inputs := by
        rw [map_add, map_mul, hmod₁, hmod₂, castPoly_smul_mod_self, add_zero]
      let K : ℝ :=
        (t : ℝ) * (P.ksLen (ℓ + 1) : ℝ) * (d : ℝ) * (P.digitBd (ℓ + 1) : ℝ) * (P.kskBd : ℝ)
      have hmul_bd (i : Fin d) :
          |(v_mul.coeffs i : ℝ)| ≤ (d : ℝ) * c₁.noiseBound P * c₂.noiseBound P + K := by
        have hprod := abs_negacyclicMul_le_real (c₁.noiseBound_nonneg P) hv₁ hv₂ i
        have hks : |(((t : ℤ) • e_ks).coeffs i : ℝ)| ≤ K := by
          dsimp only [K]; exact_mod_cast hrelin_bd i
        have htri : |(v_mul.coeffs i : ℝ)| ≤
            |((v₁ * v₂).coeffs i : ℝ)| + |(((t : ℤ) • e_ks).coeffs i : ℝ)| := by
          simpa only [v_mul, Negacyclic.coeffs_add, Pi.add_apply, Int.cast_add] using
            abs_add_le ((v₁ * v₂).coeffs i : ℝ) (((t : ℤ) • e_ks).coeffs i : ℝ)
        linarith
      obtain ⟨v', hsw_ph, _, hsw_cast, hsw_bd⟩ := bgvModSwitch_phase_and_noise_le ht_pos
        (P.hq_gt_one ℓ hℓ.le) (P.hq_mono ℓ hℓ) (P.hq_mod ℓ hℓ) s_int hs _ v_mul hmul_ph
      refine ⟨v', hsw_ph, hsw_cast.trans hmul_mod, fun i => ?_⟩
      have h1 := hsw_bd i
      have h2 := mul_le_mul_of_nonneg_left (hmul_bd i)
        (show (0 : ℝ) ≤ (P.q ℓ : ℝ) / (P.q (ℓ + 1) : ℝ) by positivity)
      simp only [BGVCircuit.noiseBound]; linarith
  | @modSwitch ℓ hℓ c ih =>
      obtain ⟨v, hph, hmod, hv⟩ := ih
      obtain ⟨v', hsw_ph, _, hsw_cast, hsw_bd⟩ := bgvModSwitch_phase_and_noise_le ht_pos
        (P.hq_gt_one ℓ hℓ.le) (P.hq_mono ℓ hℓ) (P.hq_mod ℓ hℓ) s_int hs _ v hph
      refine ⟨v', hsw_ph, hsw_cast.trans hmod, fun i => ?_⟩
      have h1 := hsw_bd i
      have h2 := mul_le_mul_of_nonneg_left (hv i)
        (show (0 : ℝ) ≤ (P.q ℓ : ℝ) / (P.q (ℓ + 1) : ℝ) by positivity)
      simp only [BGVCircuit.noiseBound]; linarith

/-- Under `P.SatisfiesChain A B`, every circuit `c` with `c.maxAddFactor ≤ A` satisfies
`c.noiseBound P ≤ c.addFactor * B`. -/
theorem BGVCircuit.noiseBound_le_of_chain {d t L ℓ A : ℕ}
    (P : BGVLeveledParams d t L) {B : ℝ} (hchain : P.SatisfiesChain A B)
    (c : BGVCircuit d t L ℓ) (hA : c.maxAddFactor ≤ A) :
    c.noiseBound P ≤ (c.addFactor : ℝ) * B := by
  obtain ⟨hB, hfresh_le, hchain_mul, hchain_sw⟩ := hchain
  have hlift {k : ℕ} {x : BGVCircuit d t L k} (hx : x.noiseBound P ≤ (x.addFactor : ℝ) * B)
      (hAx : x.maxAddFactor ≤ A) : x.noiseBound P ≤ (A : ℝ) * B :=
    hx.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (x.addFactor_le_maxAddFactor.trans hAx))
      hB)
  induction c with
  | input _ => simpa only [BGVCircuit.noiseBound, BGVCircuit.addFactor, Nat.cast_one, one_mul]
  | add c₁ c₂ ih₁ ih₂ =>
      have h1 := ih₁ (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hA)
      have h2 := ih₂ (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hA)
      simp only [BGVCircuit.noiseBound, BGVCircuit.addFactor, Nat.cast_add]; linarith
  | @mulModSwitch ℓ hℓ c₁ c₂ ih₁ ih₂ =>
      have hA₁ : c₁.maxAddFactor ≤ A := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hA
      have hA₂ : c₂.maxAddFactor ≤ A := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hA
      have h1 := hlift (ih₁ hA₁) hA₁; have h2 := hlift (ih₂ hA₂) hA₂
      have hmul : (d : ℝ) * c₁.noiseBound P * c₂.noiseBound P ≤
          (d : ℝ) * ((A : ℝ) * B) * ((A : ℝ) * B) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d))
          (c₂.noiseBound_nonneg P)).trans
          (mul_le_mul_of_nonneg_left h2 (mul_nonneg (Nat.cast_nonneg d)
            (mul_nonneg (Nat.cast_nonneg A) hB)))
      set K : ℝ :=
        (t : ℝ) * (P.ksLen (ℓ + 1) : ℝ) * (d : ℝ) * (P.digitBd (ℓ + 1) : ℝ) * (P.kskBd : ℝ)
      have hstep := mul_le_mul_of_nonneg_left (add_le_add_right hmul K)
        (show (0 : ℝ) ≤ (P.q ℓ : ℝ) / (P.q (ℓ + 1) : ℝ) by positivity)
      have hch := hchain_mul ℓ hℓ
      simp only [BGVCircuit.noiseBound, BGVCircuit.addFactor, Nat.cast_one, one_mul]; linarith
  | @modSwitch ℓ hℓ c ih =>
      have hAc : c.maxAddFactor ≤ A := le_trans (le_max_right _ _) hA
      have hstep := mul_le_mul_of_nonneg_left (hlift (ih hAc) hAc)
        (show (0 : ℝ) ≤ (P.q ℓ : ℝ) / (P.q (ℓ + 1) : ℝ) by positivity)
      have hch := hchain_sw ℓ hℓ
      simp only [BGVCircuit.noiseBound, BGVCircuit.addFactor, Nat.cast_one, one_mul]; linarith

/-- **`bgv_leveled_correct`**: `L`-level BGV circuit evaluation correctness under the explicit
level-modulus chain inequality `P.SatisfiesChain A B` and bottom-level guard `2 * A * B < q 0`. -/
theorem bgv_leveled_correct {d t L A : ℕ}
    (P : BGVLeveledParams d t L) {B : ℝ} (s_int : Negacyclic ℤ d)
    (hs : ∀ i : Fin d, |s_int.coeffs i| ≤ P.secretBd)
    (rlk : ∀ j, RLWEKeySwitchKey d (P.q j) (P.ksLen j))
    (e_rlk : ∀ j, Fin (P.ksLen j) → Negacyclic ℤ d)
    (hrlk : P.ValidRelinKeys s_int rlk e_rlk)
    (inputs : ℕ → Negacyclic (ZMod t) d) (cts : ℕ → RLWECt d (P.q L))
    (hfresh : P.ValidFreshInputs s_int inputs cts)
    (hchain : P.SatisfiesChain A B) (hdec : 2 * ((A : ℝ) * B) < (P.q 0 : ℝ))
    (c : BGVCircuit d t L 0) (hA : c.maxAddFactor ≤ A) :
    bgvDecrypt t (castPoly (q := P.q 0) s_int) (c.evalCt P rlk cts) = c.evalPlain inputs := by
  let : NeZero (P.q 0) := ⟨P.q_ne_zero (Nat.zero_le L)⟩
  obtain ⟨v, hph, hmod, hv⟩ :=
    bgv_circuit_eval_phase_and_noise_le P s_int hs rlk e_rlk hrlk inputs cts hfresh c
  have hnb : c.noiseBound P ≤ (A : ℝ) * B :=
    (c.noiseBound_le_of_chain P hchain hA).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (c.addFactor_le_maxAddFactor.trans hA)) hchain.1)
  refine bgvDecrypt_of_phase (castPoly (q := P.q 0) s_int) (c.evalCt P rlk cts) v
    (c.evalPlain inputs) hph hmod fun i => ?_
  have hi := hv i
  have hlt : (2 : ℝ) * |(v.coeffs i : ℝ)| < (P.q 0 : ℝ) := by linarith
  exact_mod_cast hlt

/-! ## Section 5: IND-CPA Security from Rank-1 `DecisionModuleLWE` and Circular Security -/

/-- Multiplication by `(t : ZMod q)` is a bijection on `ZMod q` whenever `Nat.Coprime t q`. -/
@[expose] def mulUnitEquiv {q : ℕ} (t : ℕ) (hcop : Nat.Coprime t q) : ZMod q ≃ ZMod q where
  toFun x := (t : ZMod q) * x
  invFun x := (((ZMod.unitOfCoprime t hcop)⁻¹ : (ZMod q)ˣ) : ZMod q) * x
  left_inv x := by
    change (((ZMod.unitOfCoprime t hcop)⁻¹ : (ZMod q)ˣ) : ZMod q) *
        (((ZMod.unitOfCoprime t hcop : (ZMod q)ˣ) : ZMod q) * x) = x
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  right_inv x := by
    change (((ZMod.unitOfCoprime t hcop : (ZMod q)ˣ) : ZMod q)) *
        ((((ZMod.unitOfCoprime t hcop)⁻¹ : (ZMod q)ˣ) : ZMod q) * x) = x
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

/-- Scalar multiplication by `(t : ZMod q)` is a bijection on `Negacyclic (ZMod q) d` when
`Nat.Coprime t q`. -/
@[expose] def smulPolyUnitEquiv {d q : ℕ} (t : ℕ) (hcop : Nat.Coprime t q) :
    Negacyclic (ZMod q) d ≃ Negacyclic (ZMod q) d where
  toFun p := (t : ZMod q) • p
  invFun p := (((ZMod.unitOfCoprime t hcop)⁻¹ : (ZMod q)ˣ) : ZMod q) • p
  left_inv p := by ext i; exact (mulUnitEquiv t hcop).left_inv (p.coeffs i)
  right_inv p := by ext i; exact (mulUnitEquiv t hcop).right_inv (p.coeffs i)

/-- Identification of rank-1, single-sample `(1 × 1)` Module-LWE pairs with `RLWECt d q`. -/
@[expose] def bgvPairToCtEquiv (d q : ℕ) :
    (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) ≃ RLWECt d q where
  toFun p := (Negacyclic.ofCoeffs (p.1 0 0), Negacyclic.ofCoeffs (p.2 0))
  invFun ct := (Matrix.of fun _ _ => ct.1.coeffs, fun _ => ct.2.coeffs)
  left_inv p := by
    rcases p with ⟨A, b⟩
    refine Prod.ext (Matrix.ext fun i j => ?_) (funext fun i => ?_)
    · fin_cases i; fin_cases j; rfl
    · fin_cases i; rfl
  right_inv _ := rfl

@[simp] theorem bgvPairToCtEquiv_apply (d q : ℕ)
    (p : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) :
    bgvPairToCtEquiv d q p = (Negacyclic.ofCoeffs (p.1 0 0), Negacyclic.ofCoeffs (p.2 0)) := rfl

/-- Scale an RLWE pair `(a, b)` by `t` and add `m_q`: `(a, b) ↦ (t • a, t • b + m_q)`. -/
@[expose] def bgvScaleShiftCt {d q : ℕ} (t : ℕ) (m_q : Negacyclic (ZMod q) d)
    (ct : RLWECt d q) : RLWECt d q :=
  ((t : ZMod q) • ct.1, (t : ZMod q) • ct.2 + m_q)

/-- `bgvScaleShiftCt t m_q` is a bijection on `RLWECt d q` whenever `Nat.Coprime t q`. -/
@[expose] def bgvScaleShiftCtEquiv {d q : ℕ} (t : ℕ) (hcop : Nat.Coprime t q)
    (m_q : Negacyclic (ZMod q) d) : RLWECt d q ≃ RLWECt d q :=
  (smulPolyUnitEquiv t hcop).prodCongr ((smulPolyUnitEquiv t hcop).trans (Equiv.addRight m_q))

/-- Scale-and-shift on rank-1 `(1 × 1)` Module-LWE pairs. -/
@[expose] def bgvScaleShiftSample {d q : ℕ} (t : ℕ) (m_q : Negacyclic (ZMod q) d)
    (p : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) :
    Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q) :=
  (bgvPairToCtEquiv d q).symm (bgvScaleShiftCt t m_q (bgvPairToCtEquiv d q p))

/-- Lift a rank-1 `ModuleLWE` vector law to `Negacyclic (ZMod q) d`. -/
noncomputable abbrev bgvPolyLaw {d q : ℕ} (L : PMF (Fin 1 → Fin d → ZMod q)) :
    PMF (Negacyclic (ZMod q) d) :=
  L.map fun v => Negacyclic.ofCoeffs (v 0)

private theorem uniform_map_smul_mat {d q t : ℕ} [NeZero q] (hcop : Nat.Coprime t q) :
    (PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q))).map
        (fun A => (t : ZMod q) • Negacyclic.ofCoeffs (A 0 0)) =
      PMF.uniformOfFintype (Negacyclic (ZMod q) d) := by
  let eMat : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) ≃ Negacyclic (ZMod q) d :=
    { toFun := fun A => Negacyclic.ofCoeffs (A 0 0)
      invFun := fun a => Matrix.of fun _ _ => a.coeffs
      left_inv := fun A => Matrix.ext fun i j => by fin_cases i; fin_cases j; rfl
      right_inv := fun _ => rfl }
  exact PMF.uniformOfFintype_map_equiv (eMat.trans (smulPolyUnitEquiv t hcop))

private theorem ofCoeffs_sample_one {d q : ℕ}
    (A : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q)) (s e : Fin 1 → Fin d → ZMod q) :
    Negacyclic.ofCoeffs (ModuleLWE.sample A s e 0) =
      Negacyclic.ofCoeffs (A 0 0) * Negacyclic.ofCoeffs (s 0) + Negacyclic.ofCoeffs (e 0) := by
  ext i; simp [ModuleLWE.sample, moduleSISMap]

private theorem uniform_map_bgvScaleShiftSample {d q t : ℕ} [NeZero q] (hcop : Nat.Coprime t q)
    (m_q : Negacyclic (ZMod q) d) :
    (PMF.uniformOfFintype
        (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q))).map
        (bgvScaleShiftSample t m_q) =
      PMF.uniformOfFintype
        (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) :=
  PMF.uniformOfFintype_map_equiv
    (((bgvPairToCtEquiv d q).trans (bgvScaleShiftCtEquiv t hcop m_q)).trans
      (bgvPairToCtEquiv d q).symm)

/-- Distribution of a BGV ciphertext `(a, a * s + t • e + m_ℤ)` encrypting `m`. -/
noncomputable def bgvCiphertextLaw {d q t : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d))
    (m : Negacyclic (ZMod t) d) : PMF (RLWECt d q) := do
  let s ← secretLaw
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
  let e ← errorLaw
  return (a, a * s + (t : ZMod q) • e + castPoly (centerLiftPoly m))

/-- **Key BGV `t`-scaling reduction lemma**: when `Nat.Coprime t q`, pushing forward rank-1
`ModuleLWE.sampleLaw` through `(a, b) ↦ (t • a, t • b + m_ℤ)` yields `bgvCiphertextLaw`. -/
theorem bgvCiphertextLaw_eq_moduleLWE_map {d q t : ℕ} [NeZero q] (hcop : Nat.Coprime t q)
    (secretLaw errorLaw : PMF (Fin 1 → Fin d → ZMod q)) (m : Negacyclic (ZMod t) d) :
    bgvCiphertextLaw (bgvPolyLaw secretLaw) (bgvPolyLaw errorLaw) m =
      (ModuleLWE.sampleLaw secretLaw errorLaw).map
        (fun p => bgvScaleShiftCt t (castPoly (centerLiftPoly m)) (bgvPairToCtEquiv d q p)) := by
  unfold bgvCiphertextLaw ModuleLWE.sampleLaw
  simp only [pmf_norm]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  rw [← uniform_map_smul_mat hcop, PMF.bind_map]
  dsimp only [Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun A =>
    congrArg (PMF.bind _) (funext fun e => congrArg PMF.pure ?_))
  simp only [bgvScaleShiftCt, bgvPairToCtEquiv_apply, ofCoeffs_sample_one, smul_add,
    smul_mul_assoc]

/-- Pushing forward a uniform rank-1 pair under `bgvScaleShiftCt t m_q` yields uniform `RLWECt`. -/
theorem uniform_map_bgvScaleShiftCt {d q t : ℕ} [NeZero q] (hcop : Nat.Coprime t q)
    (m_q : Negacyclic (ZMod q) d) :
    (PMF.uniformOfFintype
        (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q))).map
        (fun p => bgvScaleShiftCt t m_q (bgvPairToCtEquiv d q p)) =
      PMF.uniformOfFintype (RLWECt d q) :=
  PMF.uniformOfFintype_map_equiv ((bgvPairToCtEquiv d q).trans (bgvScaleShiftCtEquiv t hcop m_q))

/-- **Concrete two-message IND-CPA advantage bound from rank-1 `ModuleLWE`**. -/
theorem bgv_indcpa_advantage_le {d q t : ℕ} [NeZero q] (hcop : Nat.Coprime t q)
    (secretLaw errorLaw : PMF (Fin 1 → Fin d → ZMod q)) (m₀ m₁ : Negacyclic (ZMod t) d)
    (D : RLWECt d q → ProbComp Bool) :
    Game.advantage
        ((bgvCiphertextLaw (bgvPolyLaw secretLaw) (bgvPolyLaw errorLaw) m₀).bind fun ct =>
          ProbComp.eval (D ct))
        ((bgvCiphertextLaw (bgvPolyLaw secretLaw) (bgvPolyLaw errorLaw) m₁).bind fun ct =>
          ProbComp.eval (D ct)) ≤
      ModuleLWE.advantage secretLaw errorLaw (fun A b =>
        D (bgvScaleShiftCt t (castPoly (centerLiftPoly m₀)) (bgvPairToCtEquiv d q (A, b)))) +
      ModuleLWE.advantage secretLaw errorLaw (fun A b =>
        D (bgvScaleShiftCt t (castPoly (centerLiftPoly m₁)) (bgvPairToCtEquiv d q (A, b)))) := by
  have hgame (m : Negacyclic (ZMod t) d) :
      (bgvCiphertextLaw (bgvPolyLaw secretLaw) (bgvPolyLaw errorLaw) m).bind
          (fun ct => ProbComp.eval (D ct)) =
        ModuleLWE.realGame secretLaw errorLaw (fun A b =>
          D (bgvScaleShiftCt t (castPoly (centerLiftPoly m)) (bgvPairToCtEquiv d q (A, b)))) := by
    rw [bgvCiphertextLaw_eq_moduleLWE_map hcop]
    simp only [ModuleLWE.realGame, ModuleLWE.eval_realExperiment, ModuleLWE.sampleLaw, pmf_norm]
    congr 1 with s : 1; rw [PMF.bind_comm]
  have hrand (m : Negacyclic (ZMod t) d) :
      (PMF.uniformOfFintype (RLWECt d q)).bind (fun ct => ProbComp.eval (D ct)) =
        ModuleLWE.randomGame (fun A b =>
          D (bgvScaleShiftCt t (castPoly (centerLiftPoly m)) (bgvPairToCtEquiv d q (A, b)))) := by
    rw [← uniform_map_bgvScaleShiftCt hcop (castPoly (centerLiftPoly m)), PMF.bind_map,
      ModuleLWE.randomGame_eq]; rfl
  rw [hgame m₀, hgame m₁]
  refine (Game.advantage_triangle _
    ((PMF.uniformOfFintype (RLWECt d q)).bind fun ct => ProbComp.eval (D ct)) _).trans ?_
  nth_rw 1 [hrand m₀]; rw [hrand m₁, Game.advantage_comm (ModuleLWE.randomGame _)]; rfl

section AsymptoticINDCPA

open Turing.MultiTapeTM

/-- Canonical residue list of `castPoly (q := q) (centerLiftPoly m)` for rank-1 `flattenPolyVec`. -/
@[expose] def bgvMsgCoeffs {d t : ℕ} (q : ℕ) (m : Negacyclic (ZMod t) d) : List ℕ :=
  List.ofFn fun c : Fin (1 * d) =>
    (flattenPolyVec (fun _ : Fin 1 => (castPoly (q := q) (centerLiftPoly m)).coeffs) c).val

/-- Word-level realization of `bgvScaleShiftSample` on `ModuleLWE.encodeSample (A, b)`. -/
@[expose] def bgvScaleShiftWord (q t : ℕ) (mCoeffs : List ℕ) (word : List Bool) : List Bool :=
  let p := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode word
  let rows := (Decoder.list (Decoder.list Decoder.nat)).decode p.1
  let scaledRows := rows.map fun row => row.map fun x => (t * x) % q
  let shiftedB := (List.range p.2.length).map fun idx =>
    (t * p.2.getD idx 0 + mCoeffs.getD idx 0) % q
  encPair encBits (encList encNat) (encList (encList encNat) scaledRows, shiftedB)

private theorem bgvScaleShiftWord_encodeSample {d q t : ℕ} [NeZero q]
    (m : Negacyclic (ZMod t) d)
    (p : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) :
    bgvScaleShiftWord q t (bgvMsgCoeffs q m) (ModuleLWE.encodeSample p) =
      ModuleLWE.encodeSample (bgvScaleShiftSample t (castPoly (centerLiftPoly m)) p) := by
  rcases p with ⟨A, b⟩; let m_q : Negacyclic (ZMod q) d := castPoly (centerLiftPoly m)
  unfold bgvScaleShiftWord ModuleLWE.encodeSample
  rw [Decoder.decode_enc]; dsimp only
  rw [ModuleSIS.encodeMatrix, SIS.encodeMatrix, Decoder.decode_enc]
  refine congrArg (encPair encBits (encList encNat)) (Prod.ext ?_ ?_)
  · rw [ModuleSIS.encodeMatrix, SIS.encodeMatrix]
    refine congrArg (encList (encList encNat)) (List.ext_getElem (by simp) fun i hi _ => ?_)
    have hi' : i < 1 * d := by simpa using hi
    simp only [List.getElem_map, List.getElem_ofFn]
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    have hj' : j < 1 * d := by simpa using hj
    simp only [List.getElem_map, List.getElem_ofFn]
    have hA : expandModuleMatrix (bgvScaleShiftSample t m_q (A, b)).1 ⟨i, hi'⟩ ⟨j, hj'⟩ =
        (t : ZMod q) * expandModuleMatrix A ⟨i, hi'⟩ ⟨j, hj'⟩ := by
      simp only [expandModuleMatrix, Matrix.of_apply, bgvScaleShiftSample, bgvScaleShiftCt,
        bgvPairToCtEquiv]
      rw [Fin.eq_zero (finProdFinEquiv.symm ⟨i, hi'⟩).1,
        Fin.eq_zero (finProdFinEquiv.symm ⟨j, hj'⟩).1]
      exact congrFun (congrFun (rotMatrix_smul (t : ZMod q) (A 0 0)) _) _
    rw [hA]
    simpa only [ZMod.val_natCast] using congrArg ZMod.val
      (show ((t * (expandModuleMatrix A ⟨i, hi'⟩ ⟨j, hj'⟩).val : ℕ) : ZMod q) =
          (t : ZMod q) * expandModuleMatrix A ⟨i, hi'⟩ ⟨j, hj'⟩ by simp [Nat.cast_mul])
  · refine List.ext_getElem (by simp) fun c hc _ => ?_
    have hc' : c < 1 * d := by simpa using hc
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, bgvMsgCoeffs,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hc', Option.getD_some]
    have hb : flattenPolyVec (bgvScaleShiftSample t m_q (A, b)).2 ⟨c, hc'⟩ =
        (t : ZMod q) * flattenPolyVec b ⟨c, hc'⟩ +
          flattenPolyVec (fun _ : Fin 1 => m_q.coeffs) ⟨c, hc'⟩ := by
      simp only [flattenPolyVec, Function.comp_apply, Function.uncurry, bgvScaleShiftSample,
        bgvScaleShiftCt, bgvPairToCtEquiv]
      rw [Fin.eq_zero (finProdFinEquiv.symm ⟨c, hc'⟩).1]; rfl
    rw [hb]
    simpa only [ZMod.val_natCast] using congrArg ZMod.val
      (show ((t * (flattenPolyVec b ⟨c, hc'⟩).val +
          (flattenPolyVec (fun _ : Fin 1 => m_q.coeffs) ⟨c, hc'⟩).val : ℕ) : ZMod q) =
          (t : ZMod q) * flattenPolyVec b ⟨c, hc'⟩ +
            flattenPolyVec (fun _ : Fin 1 => m_q.coeffs) ⟨c, hc'⟩ by
        simp [Nat.cast_add, Nat.cast_mul])

private theorem computableInPolyTime_bgvScaleShiftWord
    {q t : ℕ → ℕ} {mCoeffs : ℕ → List ℕ}
    (hq : ComputableInPolyTime q encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hm : ComputableInPolyTime mCoeffs encUnary (encList encNat)) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => bgvScaleShiftWord (q p.1) (t p.1) (mCoeffs p.1) p.2)
      (encPair encUnary encBits) encBits := by
  open ComputableInPolyTime in
  unfold bgvScaleShiftWord
  let encIn := encPair encUnary encBits
  let encRow := encPair encIn (encList encNat)
  have hdec1 := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).computableInPolyTime.comp
    (snd encUnary encBits)
  have hrows := (Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime.comp
    ((fst encBits (encList encNat)).comp hdec1)
  have hbList := (snd encBits (encList encNat)).comp hdec1
  have hq_in := hq.comp (fst encUnary encBits); have ht_in := ht.comp (fst encUnary encBits)
  have hm_in := hm.comp (fst encUnary encBits)
  have hscaleEntry : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List ℕ) × ℕ => (t p.1.1.1 * p.2) % q p.1.1.1)
      (encPair encRow encNat) encNat :=
    binary_mod' (binary_mul' (ht_in.comp ((fst encIn (encList encNat)).comp (fst encRow encNat)))
      (snd encRow encNat)) (hq_in.comp ((fst encIn (encList encNat)).comp (fst encRow encNat)))
  have hscaleRow : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List ℕ => p.2.map fun x => (t p.1.1 * x) % q p.1.1)
      encRow (encList encNat) :=
    mapWithInput (snd encIn (encList encNat)) hscaleEntry
  have hscaledBits : ComputableInPolyTime
      (fun p : ℕ × List Bool => encList (encList encNat)
        (((Decoder.list (Decoder.list Decoder.nat)).decode
          ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode p.2).1).map
          fun row => row.map fun x => (t p.1 * x) % q p.1)) encIn encBits :=
    (mapWithInput hrows hscaleRow).of_enc_eq fun _ => rfl
  have hshiftEntry : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ℕ =>
        (t p.1.1 * ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode p.1.2).2.getD
          p.2 0 + (mCoeffs p.1.1).getD p.2 0) % q p.1.1)
      (encPair encIn encUnary) encNat :=
    binary_mod' (binary_add'
      (binary_mul' (ht_in.comp (fst encIn encUnary))
        (listGetDWithInput (hbList.comp (fst encIn encUnary)) (snd encIn encUnary) 0))
      (listGetDWithInput (hm_in.comp (fst encIn encUnary)) (snd encIn encUnary) 0))
      (hq_in.comp (fst encIn encUnary))
  have hshiftedB : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        (List.range
          ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode p.2).2.length).map
          fun idx =>
            (t p.1 * ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode p.2).2.getD
              idx 0 + (mCoeffs p.1).getD idx 0) % q p.1)
      encIn (encList encNat) :=
    mapWithInput (range.comp ((length_list encNat).comp hbList)) hshiftEntry
  exact (hscaledBits.prod hshiftedB).of_enc_eq fun _ => rfl

/-- Canonical word-level encoding of a BGV ciphertext via `ModuleLWE.encodeSample`. -/
@[expose] def encodeBGVCt {d q : ℕ} (ct : RLWECt d q) : List Bool :=
  ModuleLWE.encodeSample ((bgvPairToCtEquiv d q).symm ct)

/-- Encoded BGV ciphertext ensemble encrypting plaintext family `m κ` at security parameter `κ`. -/
noncomputable def bgvEncodedEnsemble (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (κ : ℕ) : PMF (List Bool) :=
  (bgvCiphertextLaw (secret κ) (error κ) (m κ)).map encodeBGVCt

private theorem bgvScaleShiftWord_comp_encodeSample {d q t : ℕ} [NeZero q]
    (m : Negacyclic (ZMod t) d) :
    (bgvScaleShiftWord q t (bgvMsgCoeffs q m) ∘ ModuleLWE.encodeSample) =
      (encodeBGVCt ∘ fun p => bgvScaleShiftCt t (castPoly (centerLiftPoly m))
        (bgvPairToCtEquiv d q p)) := funext (bgvScaleShiftWord_encodeSample m)

/-- **Asymptotic IND-CPA security of BGV from rank-1 `DecisionModuleLWEWith`**: using
`Nat.Coprime (t κ) (q κ)` to scale `(a, a * s + e) ↦ (t • a, (t • a) * s + t • e + m)` in
polynomial time, BGV encryptions of any two poly-time computable plaintext families `m₀, m₁` are
`ComputationallyIndistinguishable`. -/
theorem bgv_indcpa_of_moduleLWEWith (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hcop : ∀ κ, Nat.Coprime (t κ) (q κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hm₀ : ComputableInPolyTime (fun κ => bgvMsgCoeffs (q κ) (m₀ κ)) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime (fun κ => bgvMsgCoeffs (q κ) (m₁ κ)) encUnary (encList encNat))
    (hlwe : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) d q secret error) :
    ComputationallyIndistinguishable
      (bgvEncodedEnsemble d q t (fun κ => bgvPolyLaw (secret κ))
        (fun κ => bgvPolyLaw (error κ)) m₀)
      (bgvEncodedEnsemble d q t (fun κ => bgvPolyLaw (secret κ))
        (fun κ => bgvPolyLaw (error κ)) m₁) := by
  have h_unif (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
      (hm : ComputableInPolyTime (fun κ => bgvMsgCoeffs (q κ) (m κ)) encUnary (encList encNat)) :
      ComputationallyIndistinguishable
        (bgvEncodedEnsemble d q t (fun κ => bgvPolyLaw (secret κ))
          (fun κ => bgvPolyLaw (error κ)) m)
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q) := by
    have hstep := @computableInPolyTime_bgvScaleShiftWord q t
      (fun κ => bgvMsgCoeffs (q κ) (m κ)) hq ht hm
    have hmap := (DecisionModuleLWEWith.encoded hlwe).map
      (f := fun κ word => bgvScaleShiftWord (q κ) (t κ) (bgvMsgCoeffs (q κ) (m κ)) word) hstep
    have hL : (fun κ => (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret error κ).map
          (bgvScaleShiftWord (q κ) (t κ) (bgvMsgCoeffs (q κ) (m κ)))) =
        bgvEncodedEnsemble d q t (fun κ => bgvPolyLaw (secret κ))
          (fun κ => bgvPolyLaw (error κ)) m := by
      funext κ
      rw [ModuleLWE.realEnsemble, bgvEncodedEnsemble, bgvCiphertextLaw_eq_moduleLWE_map (hcop κ),
        PMF.map_comp, PMF.map_comp]
      exact congrArg (PMF.map · _) (bgvScaleShiftWord_comp_encodeSample (m κ))
    have hR : (fun κ => (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ).map
          (bgvScaleShiftWord (q κ) (t κ) (bgvMsgCoeffs (q κ) (m κ)))) =
        ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q := by
      funext κ
      rw [ModuleLWE.uniformEnsemble, PMF.map_comp]
      have hfn :
          (bgvScaleShiftWord (q κ) (t κ) (bgvMsgCoeffs (q κ) (m κ)) ∘ ModuleLWE.encodeSample) =
            (ModuleLWE.encodeSample ∘
              bgvScaleShiftSample (t κ) (castPoly (centerLiftPoly (m κ)))) :=
        funext fun p => bgvScaleShiftWord_encodeSample (m κ) p
      rw [hfn, ← PMF.map_comp,
        uniform_map_bgvScaleShiftSample (hcop κ) (castPoly (centerLiftPoly (m κ)))]
    rwa [hL, hR] at hmap
  exact (h_unif m₀ hm₀).trans (h_unif m₁ hm₁).symm

/-- **Asymptotic IND-CPA security of BGV from rank-1 `DecisionModuleLWE`** (uniform secret and
independent polynomial errors). -/
theorem bgv_indcpa_of_moduleLWE (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (noise : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (hcop : ∀ κ, Nat.Coprime (t κ) (q κ))
    (hq : ComputableInPolyTime q encUnary encNat) (ht : ComputableInPolyTime t encUnary encNat)
    (hm₀ : ComputableInPolyTime (fun κ => bgvMsgCoeffs (q κ) (m₀ κ)) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime (fun κ => bgvMsgCoeffs (q κ) (m₁ κ)) encUnary (encList encNat))
    (hlwe : DecisionModuleLWE (fun _ => 1) (fun _ => 1) d q noise) :
    ComputationallyIndistinguishable
      (bgvEncodedEnsemble d q t
        (fun κ => bgvPolyLaw (PMF.uniformOfFintype (Fin 1 → Fin (d κ) → ZMod (q κ))))
        (fun κ => bgvPolyLaw (PMF.pi fun _ : Fin 1 => noise κ)) m₀)
      (bgvEncodedEnsemble d q t
        (fun κ => bgvPolyLaw (PMF.uniformOfFintype (Fin 1 → Fin (d κ) → ZMod (q κ))))
        (fun κ => bgvPolyLaw (PMF.pi fun _ : Fin 1 => noise κ)) m₁) :=
  bgv_indcpa_of_moduleLWEWith d q t _ _ m₀ m₁ hcop hq ht hm₀ hm₁
    ((decisionModuleLWE_iff_decisionModuleLWEWith _ _ _ _ _).mp hlwe)

/-! ### Explicit BGV Relinearization & Automorphism Circular Security -/

/-- Pair `(rlk, autk)` of BGV relinearization and automorphism key-switching keys. -/
abbrev BGVEvalKeyPair (d q ℓ : ℕ) : Type := RLWEKeySwitchKey d q ℓ × RLWEKeySwitchKey d q ℓ

/-- Distribution of a `t`-scaled BGV KSK encrypting `2^(j * b) • s_in` under secret `s`. -/
noncomputable def bgvKSKLaw {d q t : ℕ} (ℓ : ℕ) [NeZero q] (b : ℕ)
    (errorLaw : PMF (Negacyclic (ZMod q) d))
    (s s_in : Negacyclic (ZMod q) d) : PMF (RLWEKeySwitchKey d q ℓ) :=
  PMF.pi fun j : Fin ℓ => do
    let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
    let e ← errorLaw
    return (a, a * s + (2 ^ (j.val * b) : ZMod q) • s_in + (t : ZMod q) • e)

/-- Joint distribution of BGV relinearization (`s^2 → s`) and Galois automorphism (`τ_k(s) → s`)
evaluation keys paired with a BGV encryption of `m` under the same secret `s`. -/
noncomputable def bgvWithEvalKeysLaw {d q t : ℕ} (ℓ : ℕ) [NeZero q] (hd : d ≠ 0) (b k : ℕ)
    (hk : Odd k) (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d))
    (m : Negacyclic (ZMod t) d) : PMF (BGVEvalKeyPair d q ℓ × RLWECt d q) := do
  let s ← secretLaw
  let rlk ← bgvKSKLaw (t := t) ℓ b errorLaw s (s ^ 2)
  let autk ← bgvKSKLaw (t := t) ℓ b errorLaw s (galoisAutomorph hd k hk s)
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
  let e ← errorLaw
  return ((rlk, autk), (a, a * s + (t : ZMod q) • e + castPoly (centerLiftPoly m)))

/-- Hybrid joint distribution where `(rlk, autk)` are independent uniform evaluation keys. -/
noncomputable def bgvWithUniformEvalKeysLaw {d q t : ℕ} (ℓ : ℕ) [NeZero q]
    (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d)) (m : Negacyclic (ZMod t) d) :
    PMF (BGVEvalKeyPair d q ℓ × RLWECt d q) := do
  let evk ← PMF.uniformOfFintype (BGVEvalKeyPair d q ℓ)
  let ct ← bgvCiphertextLaw secretLaw errorLaw m
  return (evk, ct)

/-- **Four-hop concrete BGV IND-CPA bound with relinearization & automorphism evaluation keys**:
separates circular-security advantage (decoupling `(rlk(s), autk(s))` from `s`) from rank-1
`ModuleLWE` advantage (hiding `m` via `Nat.Coprime t q`). -/
theorem bgv_evalKey_indcpa_advantage_le {d q t ℓ : ℕ} [NeZero q] (hd : d ≠ 0)
    (hcop : Nat.Coprime t q) (b k : ℕ) (hk : Odd k)
    (secretLaw errorLaw : PMF (Fin 1 → Fin d → ZMod q)) (m₀ m₁ : Negacyclic (ZMod t) d)
    (D : BGVEvalKeyPair d q ℓ × RLWECt d q → ProbComp Bool) :
    let evalD (p : PMF (BGVEvalKeyPair d q ℓ × RLWECt d q)) : Game :=
      p.bind fun x => ProbComp.eval (D x)
    let realG m := evalD (bgvWithEvalKeysLaw ℓ hd b k hk
      (bgvPolyLaw secretLaw) (bgvPolyLaw errorLaw) m)
    let unifG m := evalD (bgvWithUniformEvalKeysLaw ℓ
      (bgvPolyLaw secretLaw) (bgvPolyLaw errorLaw) m)
    let D_lwe m A b_vec := do
      let evk ← ProbComp.uniform (BGVEvalKeyPair d q ℓ)
      D (evk, bgvScaleShiftCt t (castPoly (centerLiftPoly m)) (bgvPairToCtEquiv d q (A, b_vec)))
    Game.advantage (realG m₀) (realG m₁) ≤
      Game.advantage (realG m₀) (unifG m₀) + Game.advantage (realG m₁) (unifG m₁) +
      (ModuleLWE.advantage secretLaw errorLaw (D_lwe m₀) +
       ModuleLWE.advantage secretLaw errorLaw (D_lwe m₁)) := by
  dsimp only
  let secP := bgvPolyLaw secretLaw; let errP := bgvPolyLaw errorLaw
  let evalD (p : PMF (BGVEvalKeyPair d q ℓ × RLWECt d q)) : Game :=
    p.bind fun x => ProbComp.eval (D x)
  let D_unif (ct : RLWECt d q) : ProbComp Bool := do
    let evk ← ProbComp.uniform (BGVEvalKeyPair d q ℓ); D (evk, ct)
  have hhyb_eq (m : Negacyclic (ZMod t) d) :
      evalD (bgvWithUniformEvalKeysLaw ℓ secP errP m) =
        (bgvCiphertextLaw secP errP m).bind fun ct => ProbComp.eval (D_unif ct) := by
    simp only [evalD, bgvWithUniformEvalKeysLaw, D_unif, pmf_norm, ProbComp.eval_uniform]
    rw [PMF.bind_comm]
  have hmid := bgv_indcpa_advantage_le hcop secretLaw errorLaw m₀ m₁ D_unif
  rw [← hhyb_eq m₀, ← hhyb_eq m₁] at hmid
  have h1 := Game.advantage_triangle (evalD (bgvWithEvalKeysLaw ℓ hd b k hk secP errP m₀))
    (evalD (bgvWithUniformEvalKeysLaw ℓ secP errP m₀))
    (evalD (bgvWithEvalKeysLaw ℓ hd b k hk secP errP m₁))
  have h2 := Game.advantage_triangle (evalD (bgvWithUniformEvalKeysLaw ℓ secP errP m₀))
    (evalD (bgvWithUniformEvalKeysLaw ℓ secP errP m₁))
    (evalD (bgvWithEvalKeysLaw ℓ hd b k hk secP errP m₁))
  rw [Game.advantage_comm (evalD (bgvWithUniformEvalKeysLaw ℓ secP errP m₁))] at h2
  have hre : ∀ a b c d : ℝ≥0, a + (c + d + b) = a + b + (c + d) := fun _ _ _ _ => by ac_rfl
  simpa only [hre] using h1.trans (add_le_add le_rfl (h2.trans (add_le_add hmid le_rfl)))

/-- Canonical encoding of a BGV key-switching key `ksk : RLWEKeySwitchKey d q ℓ`. -/
@[expose] def encodeBGVKsk {d q ℓ : ℕ} (ksk : RLWEKeySwitchKey d q ℓ) : List Bool :=
  encList encBits (List.ofFn fun j : Fin ℓ => encodeBGVCt (ksk j))

/-- Canonical encoding of `((rlk, autk), sampleWord)`. -/
@[expose] def encodeBGVEvalAndSample {d q ℓ : ℕ} (evk : BGVEvalKeyPair d q ℓ)
    (sampleWord : List Bool) : List Bool :=
  encPair (encPair encBits encBits) encBits ((encodeBGVKsk evk.1, encodeBGVKsk evk.2), sampleWord)

/-- Real circular-security ensemble: `(rlk(s), autk(s))` paired with `(a, a * s + e)`. -/
noncomputable def bgvCircularRealEnsemble (d q t b ℓ k : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hd : ∀ κ, d κ ≠ 0) (hk : ∀ κ, Odd (k κ))
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))) (κ : ℕ) : PMF (List Bool) := do
  let s ← secret κ; let sP := Negacyclic.ofCoeffs (s 0)
  let rlk ← bgvKSKLaw (t := t κ) (ℓ κ) (b κ) (bgvPolyLaw (error κ)) sP (sP ^ 2)
  let autk ← bgvKSKLaw (t := t κ) (ℓ κ) (b κ) (bgvPolyLaw (error κ)) sP
    (galoisAutomorph (hd κ) (k κ) (hk κ) sP)
  let A ← PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin (d κ) → ZMod (q κ)))
  let e ← error κ
  return encodeBGVEvalAndSample (rlk, autk) (ModuleLWE.encodeSample (A, ModuleLWE.sample A s e))

/-- Ideal circular-security ensemble: uniform `(rlk, autk)` paired with uniform `(a, u)`. -/
noncomputable def bgvCircularIdealEnsemble (d q ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)] (κ : ℕ) :
    PMF (List Bool) := do
  let evk ← PMF.uniformOfFintype (BGVEvalKeyPair (d κ) (q κ) (ℓ κ))
  let p ← PMF.uniformOfFintype
    (Matrix (Fin 1) (Fin 1) (Fin (d κ) → ZMod (q κ)) × (Fin 1 → Fin (d κ) → ZMod (q κ)))
  return encodeBGVEvalAndSample evk (ModuleLWE.encodeSample p)

/-- **Explicit BGV circular-security assumption** for single-key relinearization (`s^2 → s`) and
Galois automorphism (`τ_k(s) → s`) evaluation keys. -/
def BGVCircularSecure (d q t b ℓ k : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hd : ∀ κ, d κ ≠ 0) (hk : ∀ κ, Odd (k κ))
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))) : Prop :=
  ComputationallyIndistinguishable (bgvCircularRealEnsemble d q t b ℓ k hd hk secret error)
    (bgvCircularIdealEnsemble d q ℓ)

/-- Encoded joint ensemble of BGV evaluation keys `(rlk, autk)` and encryption of `m`. -/
noncomputable def bgvEvalKeyEncodedEnsemble (d q t b ℓ k : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hd : ∀ κ, d κ ≠ 0) (hk : ∀ κ, Odd (k κ))
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (κ : ℕ) : PMF (List Bool) :=
  (bgvWithEvalKeysLaw (ℓ κ) (hd κ) (b κ) (k κ) (hk κ) (bgvPolyLaw (secret κ))
    (bgvPolyLaw (error κ)) (m κ)).map fun x => encodeBGVEvalAndSample x.1 (encodeBGVCt x.2)

/-- **Asymptotic IND-CPA security with BGV relinearization and automorphism keys**:
under `BGVCircularSecure` and `Nat.Coprime (t κ) (q κ)`, the joint encoded distributions of
`(rlk, autk, ct(m₀))` and `(rlk, autk, ct(m₁))` are `ComputationallyIndistinguishable`. -/
theorem bgv_evalKey_indcpa_of_circularSecure (d q t b ℓ k : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hd : ∀ κ, d κ ≠ 0) (hk : ∀ κ, Odd (k κ))
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (hcop : ∀ κ, Nat.Coprime (t κ) (q κ))
    (hq : ComputableInPolyTime q encUnary encNat) (ht : ComputableInPolyTime t encUnary encNat)
    (hm₀ : ComputableInPolyTime (fun κ => bgvMsgCoeffs (q κ) (m₀ κ)) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime (fun κ => bgvMsgCoeffs (q κ) (m₁ κ)) encUnary (encList encNat))
    (hcirc : BGVCircularSecure d q t b ℓ k hd hk secret error) :
    ComputationallyIndistinguishable (bgvEvalKeyEncodedEnsemble d q t b ℓ k hd hk secret error m₀)
      (bgvEvalKeyEncodedEnsemble d q t b ℓ k hd hk secret error m₁) := by
  have h_unif (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
      (hm : ComputableInPolyTime (fun κ => bgvMsgCoeffs (q κ) (m κ)) encUnary (encList encNat)) :
      ComputationallyIndistinguishable (bgvEvalKeyEncodedEnsemble d q t b ℓ k hd hk secret error m)
        (bgvCircularIdealEnsemble d q ℓ) := by
    let post : ℕ → List Bool → List Bool := fun κ word =>
      let pair := (Decoder.pair (Decoder.pair Decoder.bits Decoder.bits) Decoder.bits).decode word
      encPair (encPair encBits encBits) encBits
        (pair.1, bgvScaleShiftWord (q κ) (t κ) (bgvMsgCoeffs (q κ) (m κ)) pair.2)
    have hpost : ComputableInPolyTime (fun p : ℕ × List Bool => post p.1 p.2)
        (encPair encUnary encBits) encBits := by
      open ComputableInPolyTime in
      have hdec := (Decoder.pair (Decoder.pair Decoder.bits Decoder.bits)
        Decoder.bits).computableInPolyTime.comp (snd encUnary encBits)
      exact (((fst _ _).comp hdec).prod ((computableInPolyTime_bgvScaleShiftWord hq ht hm).comp
        ((fst encUnary encBits).prod ((snd _ _).comp hdec)))).of_enc_eq fun _ => rfl
    have hpost_apply (κ : ℕ) (evk : BGVEvalKeyPair (d κ) (q κ) (ℓ κ))
        (p : Matrix (Fin 1) (Fin 1) (Fin (d κ) → ZMod (q κ)) × (Fin 1 → Fin (d κ) → ZMod (q κ))) :
        post κ (encodeBGVEvalAndSample evk (ModuleLWE.encodeSample p)) =
          encodeBGVEvalAndSample evk (ModuleLWE.encodeSample
            (bgvScaleShiftSample (t κ) (castPoly (centerLiftPoly (m κ))) p)) := by
      simp only [post, encodeBGVEvalAndSample, Decoder.decode_enc,
        bgvScaleShiftWord_encodeSample (m κ)]
    have hmap := hcirc.map (f := post) hpost
    have hL : (fun κ => (bgvCircularRealEnsemble d q t b ℓ k hd hk secret error κ).map (post κ)) =
        bgvEvalKeyEncodedEnsemble d q t b ℓ k hd hk secret error m := by
      funext κ; unfold bgvCircularRealEnsemble bgvEvalKeyEncodedEnsemble bgvWithEvalKeysLaw
      simp only [pmf_norm]
      refine congrArg (PMF.bind _) (funext fun s => congrArg (PMF.bind _) (funext fun rlk =>
        congrArg (PMF.bind _) (funext fun autk => ?_)))
      rw [← uniform_map_smul_mat (hcop κ), PMF.bind_map]; dsimp only [Function.comp_def]
      refine congrArg (PMF.bind _) (funext fun A =>
        congrArg (PMF.bind _) (funext fun e => congrArg PMF.pure ?_))
      rw [hpost_apply]
      refine congrArg (encodeBGVEvalAndSample (rlk, autk))
        (congrArg ModuleLWE.encodeSample (congrArg (bgvPairToCtEquiv (d κ) (q κ)).symm ?_))
      simp only [bgvScaleShiftCt, bgvPairToCtEquiv_apply, ofCoeffs_sample_one, smul_add,
        smul_mul_assoc]
    have hR : (fun κ => (bgvCircularIdealEnsemble d q ℓ κ).map (post κ)) =
        bgvCircularIdealEnsemble d q ℓ := by
      funext κ; unfold bgvCircularIdealEnsemble; simp only [pmf_norm]
      refine congrArg (PMF.bind _) (funext fun evk => ?_)
      conv_rhs =>
        rw [← uniform_map_bgvScaleShiftSample (hcop κ) (castPoly (centerLiftPoly (m κ))),
          PMF.bind_map]
      dsimp only [Function.comp_def]
      exact congrArg (PMF.bind _) (funext fun p => congrArg PMF.pure (hpost_apply κ evk p))
    rwa [hL, hR] at hmap
  exact (h_unif m₀ hm₀).trans (h_unif m₁ hm₁).symm

end AsymptoticINDCPA

/-! ## Section 6: Concrete Non-Vacuity Witness (`d = 4, t = 2, q₁ = 1021, q₀ = 127`) -/

/-- Concrete witness secret, plaintexts, masks, errors, and relinearization key at
`d = 4, t = 2, q₁ = 1021, q₀ = 127`. -/
@[expose] def bgvWitnessS : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
/-- First concrete plaintext `m₁ ∈ Negacyclic (ZMod 2) 4`. -/
@[expose] def bgvWitnessM₁ : Negacyclic (ZMod 2) 4 := Negacyclic.ofCoeffs ![1, 1, 0, 1]
/-- Second concrete plaintext `m₂ ∈ Negacyclic (ZMod 2) 4`. -/
@[expose] def bgvWitnessM₂ : Negacyclic (ZMod 2) 4 := Negacyclic.ofCoeffs ![1, 0, 1, 1]
/-- First concrete ciphertext mask at `q₁ = 1021`. -/
@[expose] def bgvWitnessA₁ : Negacyclic (ZMod 1021) 4 := Negacyclic.ofCoeffs ![31, 145, 509, 887]
/-- Second concrete ciphertext mask at `q₁ = 1021`. -/
@[expose] def bgvWitnessA₂ : Negacyclic (ZMod 1021) 4 := Negacyclic.ofCoeffs ![73, 412, 19, 603]
/-- First concrete encryption error polynomial (`‖e₁‖_∞ ≤ 1`). -/
@[expose] def bgvWitnessE₁ : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 0]
/-- Second concrete encryption error polynomial (`‖e₂‖_∞ ≤ 1`). -/
@[expose] def bgvWitnessE₂ : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![0, -1, 1, 0]
/-- Concrete base-`2^2` relinearization masks for `witness_bgv_d4_t2_q1021_q127`. -/
@[expose] def bgvWitnessRlkA : Fin 5 → Negacyclic (ZMod 1021) 4 :=
  ![Negacyclic.ofCoeffs ![11, 23, 37, 53], Negacyclic.ofCoeffs ![71, 89, 101, 131],
    Negacyclic.ofCoeffs ![157, 193, 211, 241], Negacyclic.ofCoeffs ![277, 307, 331, 359],
    Negacyclic.ofCoeffs ![401, 439, 463, 503]]
/-- Concrete nonzero KSK error polynomials (`‖e‖_∞ ≤ 1`) for `witness_bgv_d4_t2_q1021_q127`. -/
@[expose] def bgvWitnessERlk : Fin 5 → Negacyclic ℤ 4 :=
  ![Negacyclic.ofCoeffs ![1, 0, -1, 0], Negacyclic.ofCoeffs ![0, 1, 0, -1],
    Negacyclic.ofCoeffs ![-1, 0, 1, 0], Negacyclic.ofCoeffs ![0, -1, 1, 0],
    Negacyclic.ofCoeffs ![1, -1, 0, 1]]
/-- Concrete relinearization key (`s₁² → s₁`) at `d = 4, t = 2, q₁ = 1021, b = 2, ℓ = 5`. -/
@[expose] def bgvWitnessRlk : RLWEKeySwitchKey 4 1021 5 := fun j =>
  let s₁ : Negacyclic (ZMod 1021) 4 := castPoly bgvWitnessS
  (bgvWitnessRlkA j, bgvWitnessRlkA j * s₁ + (2 ^ (j.val * 2) : ZMod 1021) • (s₁ ^ 2) +
    (2 : ZMod 1021) • castPoly (bgvWitnessERlk j))

/-- Concrete non-vacuity witness at `d = 4`, `t = 2`, `q₁ = 1021`, `q₀ = 127` (both odd,
`127 ≡ 1021 [MOD 2]`, `1021 ≤ 2^(5 * 2)`), verifying fresh decrypt, homomorphic add + mul + relin
(`‖v_mul‖_∞ ≤ 196`), and `bgvModSwitch` preserving `m₁ * m₂ mod 2` with strictly smaller noise
(`‖v'‖_∞ < 35 < 196`). -/
theorem witness_bgv_d4_t2_q1021_q127 :
    let s₁ : Negacyclic (ZMod 1021) 4 := castPoly bgvWitnessS
    let s₀ : Negacyclic (ZMod 127) 4 := castPoly bgvWitnessS
    let ct₁ := bgvEncrypt 2 s₁ bgvWitnessA₁ bgvWitnessE₁ bgvWitnessM₁
    let ct₂ := bgvEncrypt 2 s₁ bgvWitnessA₂ bgvWitnessE₂ bgvWitnessM₂
    let ct_mul := bgvMul 2 5 bgvWitnessRlk ct₁ ct₂
    let ct_sw := bgvModSwitch 2 1021 127 ct_mul
    (Nat.Coprime 2 1021 ∧ Nat.Coprime 2 127 ∧ 127 ≡ 1021 [MOD 2] ∧ 1 < 127 ∧ 127 ≤ 1021) ∧
    (bgvDecrypt 2 s₁ ct₁ = bgvWitnessM₁ ∧ bgvDecrypt 2 s₁ ct₂ = bgvWitnessM₂) ∧
    bgvDecrypt 2 s₁ (bgvAdd ct₁ ct₂) = bgvWitnessM₁ + bgvWitnessM₂ ∧
    (bgvDecrypt 2 s₁ ct_mul = bgvWitnessM₁ * bgvWitnessM₂ ∧
      ∃ v_mul : Negacyclic ℤ 4, rlwePhase s₁ ct_mul = castPoly v_mul ∧
        castPoly (q := 2) v_mul = bgvWitnessM₁ * bgvWitnessM₂ ∧
        ∀ i : Fin 4, |v_mul.coeffs i| ≤ 196) ∧
    (bgvDecrypt 2 s₀ ct_sw = bgvWitnessM₁ * bgvWitnessM₂ ∧
      ∃ v' : Negacyclic ℤ 4, rlwePhase s₀ ct_sw = castPoly v' ∧
        castPoly (q := 2) v' = bgvWitnessM₁ * bgvWitnessM₂ ∧
        ∀ i : Fin 4, |(v'.coeffs i : ℝ)| < 35) := by
  dsimp only
  set s₁ : Negacyclic (ZMod 1021) 4 := castPoly bgvWitnessS
  set s₀ : Negacyclic (ZMod 127) 4 := castPoly bgvWitnessS
  set ct₁ := bgvEncrypt 2 s₁ bgvWitnessA₁ bgvWitnessE₁ bgvWitnessM₁
  set ct₂ := bgvEncrypt 2 s₁ bgvWitnessA₂ bgvWitnessE₂ bgvWitnessM₂
  set ct_mul := bgvMul 2 5 bgvWitnessRlk ct₁ ct₂; set ct_sw := bgvModSwitch 2 1021 127 ct_mul
  have hs_bd : ∀ i : Fin 4, |bgvWitnessS.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have he₁_bd : ∀ i : Fin 4, |bgvWitnessE₁.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have he₂_bd : ∀ i : Fin 4, |bgvWitnessE₂.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have herlk_bd : ∀ (j : Fin 5) (i : Fin 4), |(bgvWitnessERlk j).coeffs i| ≤ (1 : ℕ) :=
    fun j i => by fin_cases j <;> fin_cases i <;> decide
  have hrlk : IsBGVKSK (t := 2) 2 s₁ (s₁ ^ 2) bgvWitnessRlk bgvWitnessERlk := fun j => by
    simp only [rlwePhase, bgvWitnessRlk, s₁, Nat.cast_ofNat]; abel
  let v₁ : Negacyclic ℤ 4 := centerLiftPoly bgvWitnessM₁ + ((2 : ℕ) : ℤ) • bgvWitnessE₁
  let v₂ : Negacyclic ℤ 4 := centerLiftPoly bgvWitnessM₂ + ((2 : ℕ) : ℤ) • bgvWitnessE₂
  have hv₁_bd : ∀ i : Fin 4, |v₁.coeffs i| ≤ (3 : ℕ) := fun i => by fin_cases i <;> decide
  have hv₂_bd : ∀ i : Fin 4, |v₂.coeffs i| ≤ (3 : ℕ) := fun i => by fin_cases i <;> decide
  have hph₁ : rlwePhase s₁ ct₁ = castPoly v₁ := rlwePhase_bgvEncrypt 2 s₁ _ _ _
  have hph₂ : rlwePhase s₁ ct₂ = castPoly v₂ := rlwePhase_bgvEncrypt 2 s₁ _ _ _
  have hm₁_mod : castPoly (q := 2) v₁ = bgvWitnessM₁ := by
    rw [map_add, castPoly_centerLiftPoly, castPoly_smul_mod_self, add_zero]
  have hm₂_mod : castPoly (q := 2) v₂ = bgvWitnessM₂ := by
    rw [map_add, castPoly_centerLiftPoly, castPoly_smul_mod_self, add_zero]
  obtain ⟨hmul_ph, hmul_mod, hmul_bd⟩ := bgvMul_phase_and_noise_le (t := 2) 2 5 4 1 3 3
    (by decide) (by decide) s₁ bgvWitnessRlk bgvWitnessERlk hrlk herlk_bd ct₁ ct₂ v₁ v₂ _ _
    hph₁ hph₂ hm₁_mod hm₂_mod hv₁_bd hv₂_bd
  let v_mul : Negacyclic ℤ 4 :=
    v₁ * v₂ + ((2 : ℕ) : ℤ) • ksNoise (polyDecomp 2 5 (ct₁.1 * ct₂.1)) bgvWitnessERlk
  have hv_mul_bd : ∀ i : Fin 4, |v_mul.coeffs i| ≤ 196 := fun i =>
    (hmul_bd i).trans (by decide : ((4 * 3 * 3 + 2 * 5 * 4 * 4 * 1 : ℕ) : ℤ) ≤ 196)
  obtain ⟨v', hsw_ph, _, hsw_cast, hsw_bd⟩ := bgvModSwitch_phase_and_noise_le (t := 2)
    (q := 1021) (q' := 127) (B_s := 1) (by decide) (by decide) (by decide) (by decide)
    bgvWitnessS hs_bd ct_mul v_mul hmul_ph
  have hv'_lt : ∀ i : Fin 4, |(v'.coeffs i : ℝ)| < 35 := fun i => by
    have h1 := hsw_bd i; have h2 : |(v_mul.coeffs i : ℝ)| ≤ 196 := by exact_mod_cast hv_mul_bd i
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (127 : ℝ) / 1021 by positivity)
    linarith
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩,
    ⟨bgvDecrypt_bgvEncrypt s₁ _ _ _ he₁_bd (by decide),
      bgvDecrypt_bgvEncrypt s₁ _ _ _ he₂_bd (by decide)⟩,
    bgvAdd_correct s₁ ct₁ ct₂ v₁ v₂ _ _ hph₁ hph₂ hm₁_mod hm₂_mod hv₁_bd hv₂_bd (by decide),
    ⟨bgvMul_correct 2 5 4 1 3 3 (by decide) (by decide) s₁ bgvWitnessRlk bgvWitnessERlk hrlk
        herlk_bd ct₁ ct₂ v₁ v₂ _ _ hph₁ hph₂ hm₁_mod hm₂_mod hv₁_bd hv₂_bd (by decide),
      ⟨v_mul, hmul_ph, hmul_mod, hv_mul_bd⟩⟩,
    ⟨bgvDecrypt_of_phase s₀ ct_sw v' (bgvWitnessM₁ * bgvWitnessM₂) hsw_ph
        (hsw_cast.trans hmul_mod) fun i => by
          have hi := hv'_lt i; have hlt : (2 : ℝ) * |(v'.coeffs i : ℝ)| < 127 := by linarith
          exact_mod_cast hlt,
      ⟨v', hsw_ph, hsw_cast.trans hmul_mod, hv'_lt⟩⟩⟩

end PaperLib.InformationTheory.Cryptography.RingLWE
