module

public import CslibFrontier.Crypto.Computational.LWE.Module
public import CslibFrontier.Foundations.Algebra.Negacyclic
public import PaperLib.InformationTheory.Cryptography.RingLWE.AutomorphismKeySwitch
public import PaperLib.InformationTheory.Cryptography.RingLWE.BFV

import CslibFrontier.Computability.Interactive.Security.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.SIS.Module.ApproximateSampling
import CslibFrontier.Crypto.Computational.SIS.Module.MatrixSampling
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.PPT
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `[ACLS18]` Coefficient Expansion over `Negacyclic (ZMod Q) (2 ^ m')`

Formalizes the Angel–Chen–Laine–Setty (ACLS18 / SealPIR) oblivious coefficient expansion
algorithm over `R_Q = ℤ_Q[X] / (X^{2^{m'}} + 1)` built on `AutomorphismKeySwitch` and `BFV`:

1. **Expansion Keys & Monomial Multiplication** (`ACLSExpandKey`, `IsACLSExpandKey`,
   `aclsMonomialMul`): bundles the `m` unscaled BFV Galois key-switching keys for the
   automorphisms `τ_{2^{m'} / 2^r + 1}` (`r : Fin m`) together with negacyclic monomial
   multiplication `X^e * ct` on `RLWECt d' Q`.
2. **Single-Level Butterfly Step (`aclsExpandStep`)**: computes
   `ct_even := ct + τ_{k_r}(ct)` and `ct_odd := X^{-2^r} * (ct - τ_{k_r}(ct))`, preserving
   support congruence `i ≡ 0 (mod 2^{r+1})`, doubling surviving coefficients, and bounding output
   noise by `2 * B_in + ℓ * 2^{m'} * B_u * B_ksk` (`aclsExpandStep_phase_and_noise_le`).
3. **Full `m`-Level Binary Expansion Tree (`ACLSExpandTree`, `aclsExpand`)**: unpacks a
   compressed query ciphertext with phase `((2^m : ZMod Q)⁻¹ * Δ_q) • s + e_0` (`s` supported on
   indices `< 2^m`) into `2^m` constant-term BFV ciphertexts with exact phase
   `Δ_q • algebraMap (s.coeffs j) + ϵ_j` and noise bound
   `‖ϵ_j‖_∞ ≤ 2^m * B_0 + (2^m - 1) * (ℓ * 2^{m'} * B_u * B_ksk)`
   (`aclsExpand_phase_and_noise_le`), using exact `2^m - 1` `rlweAutomorphKS` calls
   (`aclsExpand_keySwitch_count_eq`).
4. **Indistinguishability from Rank-1 `DecisionModuleLWE` and Circular Security**: exposes key and
   ciphertext probability laws (`aclsExpandKSKLaw`, `aclsExpandWithKeyLaw`,
   `aclsExpandWithUniformKeyLaw`), proves the concrete hybrid advantage bound
   (`aclsExpand_keys_advantage_le`), and establishes asymptotic indistinguishability from uniform
   under rank-1 `DecisionModuleLWE` and `ACLSExpandCircularSecure`
   (`aclsExpand_keys_indistinguishable`).
5. **Non-Vacuity Witness**: `witness_aclsExpand_m2_m3_Q257` at `m = 2` (`d = 4`), `m' = 3`
   (`d' = 8`), `Q = 257` (`257 ≡ 1 mod 16`), `q = 16`, `b = 3, ℓ = 3`.

## References
* S. Angel, H. Chen, K. Laine, and S. Setty, *PIR with Compressed Queries and Amortized Query
  Processing*, IEEE S&P 2018, pp. 962–979 (doi:10.1109/SP.2018.00062).
* J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic Encryption*,
  IACR Cryptology ePrint Archive, Report 2012/144 (https://eprint.iacr.org/2012/144).
-/

public section

namespace PaperLib.InformationTheory.Cryptography.RingLWE

open Cslib Cslib.Crypto Probability
open scoped NNReal Cslib.Probability.PMF

/-! ## Section 1: ACLS18 Expansion Keys, Monomial Multiplication, and Algebraic Lemmas -/

/-- `m` RLWE automorphism key-switching keys for ACLS18 coefficient expansion from `d = 2^m`
packed coefficients inside ring degree `d' = 2^{m'}`. -/
abbrev ACLSExpandKey (m m' Q ℓ : ℕ) : Type :=
  Fin m → RLWEKeySwitchKey (2 ^ m') Q ℓ

/-- Validity predicate for an ACLS18 expansion key `ksks` under secret `z`: for each level
`r : Fin m`, `ksks r` is an unscaled BFV key-switching key for
`τ_{2^{m'} / 2^r + 1}(z) → z` with integer noise bounded by `B_ksk` in `ℓ_∞` norm. -/
@[expose] def IsACLSExpandKey {m m' Q ℓ : ℕ} (hm : m ≤ m') (b : ℕ)
    (z : Negacyclic (ZMod Q) (2 ^ m')) (ksks : ACLSExpandKey m m' Q ℓ)
    (B_ksk : ℕ) : Prop :=
  ∀ r : Fin m, ∃ e_int : Fin ℓ → Negacyclic ℤ (2 ^ m'),
    IsBFVKSK b z (galoisAutomorph (two_pow_ne_zero m') (2 ^ m' / 2 ^ r.val + 1)
      (odd_two_pow_div_add_one (Nat.lt_of_lt_of_le r.isLt hm)) z) (ksks r) e_int ∧
    ∀ (j : Fin ℓ) (i : Fin (2 ^ m')), |(e_int j).coeffs i| ≤ B_ksk

/-- Componentwise multiplication of an RLWE ciphertext by the negacyclic monomial `X^e`. -/
@[expose] def aclsMonomialMul {d Q : ℕ} (hd : d ≠ 0) (e : ℕ) (ct : RLWECt d Q) :
    RLWECt d Q :=
  (negacyclicMonomial hd e * ct.1, negacyclicMonomial hd e * ct.2)

/-- Multiplying an RLWE ciphertext by `X^e` multiplies its decryption phase by `X^e`. -/
theorem rlwePhase_aclsMonomialMul {d Q : ℕ} (hd : d ≠ 0) (e : ℕ)
    (z : Negacyclic (ZMod Q) d) (ct : RLWECt d Q) :
    rlwePhase z (aclsMonomialMul hd e ct) = negacyclicMonomial hd e * rlwePhase z ct :=
  rlwePhase_mul_const z (negacyclicMonomial hd e) ct

/-- Scaling factor `((2^m : ZMod Q)⁻¹ * Δ_q)` used to pre-compensate the `2^m` blowup of ACLS18
coefficient expansion. -/
@[expose] def aclsQueryScale (q Q m : ℕ) : ZMod Q :=
  (2 ^ m : ZMod Q)⁻¹ * (bfvDelta Q q : ZMod Q)

/-- In `ZMod Q` with `Odd Q`, `2^m * (2^m)⁻¹ = 1`. -/
theorem aclsTwoPow_mul_inv_eq_one_of_odd {Q : ℕ} (hQ : Odd Q) (m : ℕ) :
    (2 ^ m : ZMod Q) * (2 ^ m : ZMod Q)⁻¹ = 1 := by
  have hcop : Nat.Coprime (2 ^ m) Q := (odd_coprime_two_pow hQ).symm
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.coe_mul_inv_eq_one (2 ^ m) hcop

private theorem odd_two_pow_mul_inv_delta {q Q m : ℕ} (hQ : Odd Q) :
    (2 ^ m : ZMod Q) * aclsQueryScale q Q m = (bfvDelta Q q : ZMod Q) := by
  unfold aclsQueryScale
  rw [← mul_assoc, aclsTwoPow_mul_inv_eq_one_of_odd hQ m, one_mul]

/-- Half-trace difference cancellation when `p` is supported on multiples of `2^r`:
`p - τ_{2^m / 2^r + 1}(p)` doubles coefficients with `2^r ∣ i` and `2^{r+1} ∤ i`, and
annihilates all others. -/
theorem halfTrace_sub_cancel_of_support {R : Type*} [CommRing R] {m r : ℕ} (hr : r < m)
    (p : Negacyclic R (2 ^ m))
    (hsupp : ∀ j : Fin (2 ^ m), ¬ 2 ^ r ∣ j.val → p.coeffs j = 0)
    (i : Fin (2 ^ m)) :
    (p - galoisAutomorph (two_pow_ne_zero m) (2 ^ m / 2 ^ r + 1)
        (odd_two_pow_div_add_one hr) p).coeffs i =
      if 2 ^ r ∣ i.val ∧ ¬ 2 ^ (r + 1) ∣ i.val then 2 * p.coeffs i else 0 := by
  have hadd := halfTrace_cancel_of_support hr p hsupp i
  have hsub : (p - galoisAutomorph (two_pow_ne_zero m) (2 ^ m / 2 ^ r + 1)
        (odd_two_pow_div_add_one hr) p).coeffs i =
      2 * p.coeffs i - (p + galoisAutomorph (two_pow_ne_zero m) (2 ^ m / 2 ^ r + 1)
        (odd_two_pow_div_add_one hr) p).coeffs i := by
    simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Pi.sub_apply, Pi.add_apply]
    ring
  rw [hsub, hadd]
  by_cases hr1 : 2 ^ r ∣ i.val
  · by_cases hr2 : 2 ^ (r + 1) ∣ i.val
    · simp [hr1, hr2]
    · simp [hr1, hr2]
  · have hnot : ¬ 2 ^ (r + 1) ∣ i.val := fun h =>
      hr1 (dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ r)) h)
    simp [hr1, hnot, hsupp i hr1]

/-- Shifted half-trace difference: multiplying `p - τ_{2^{m'}/2^r + 1}(p)` by `X^{2 * 2^{m'} - 2^r}`
moves surviving coefficients from `i + 2^r` down to `i` (with `2^{r+1} ∣ i`) without sign
flip. -/
theorem coeffs_monomialMul_halfTrace_sub {R : Type*} [CommRing R] {m' r : ℕ} (hr : r < m')
    (p : Negacyclic R (2 ^ m'))
    (hsupp : ∀ j : Fin (2 ^ m'), ¬ 2 ^ r ∣ j.val → p.coeffs j = 0)
    (i : Fin (2 ^ m')) :
    (negacyclicMonomial (two_pow_ne_zero m') (2 * 2 ^ m' - 2 ^ r) *
        (p - galoisAutomorph (two_pow_ne_zero m') (2 ^ m' / 2 ^ r + 1)
          (odd_two_pow_div_add_one hr) p)).coeffs i =
      if h : 2 ^ (r + 1) ∣ i.val ∧ i.val + 2 ^ r < 2 ^ m' then
        2 * p.coeffs ⟨i.val + 2 ^ r, h.2⟩
      else 0 := by
  have hd' := two_pow_ne_zero m'
  let q := p - galoisAutomorph hd' (2 ^ m' / 2 ^ r + 1) (odd_two_pow_div_add_one hr) p
  have h2r_lt : 2 ^ r < 2 ^ m' := Nat.pow_lt_pow_right (by decide) hr
  have hmul : negacyclicMonomial (R := R) hd' (2 * 2 ^ m' - 2 ^ r) * q =
      ∑ j : Fin (2 ^ m'), q.coeffs j •
        negacyclicMonomial hd' (2 * 2 ^ m' - 2 ^ r + j.val) := by
    conv_lhs => rw [eq_sum_coeffs_smul_negacyclicMonomial hd' q]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, ← negacyclicMonomial_add]
  change (negacyclicMonomial (R := R) hd' (2 * 2 ^ m' - 2 ^ r) * q).coeffs i = _
  rw [hmul, Negacyclic.coeffs_sum, Finset.sum_apply]
  have hterm : ∀ j : Fin (2 ^ m'),
      (q.coeffs j • negacyclicMonomial (R := R) hd' (2 * 2 ^ m' - 2 ^ r + j.val)).coeffs i =
        if j.val = i.val + 2 ^ r ∧ 2 ^ (r + 1) ∣ i.val then
          2 * p.coeffs j
        else 0 := fun j => by
    have hq_j : q.coeffs j =
        if 2 ^ r ∣ j.val ∧ ¬ 2 ^ (r + 1) ∣ j.val then 2 * p.coeffs j else 0 :=
      halfTrace_sub_cancel_of_support hr p hsupp j
    by_cases hcond : 2 ^ r ∣ j.val ∧ ¬ 2 ^ (r + 1) ∣ j.val
    · have hj_ge : 2 ^ r ≤ j.val := by
        rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
        · exfalso; apply hcond.2; rw [hj0]; exact dvd_zero _
        · exact Nat.le_of_dvd hjpos hcond.1
      have hj_sub_lt : j.val - 2 ^ r < 2 ^ m' := by omega
      have hexp : 2 * 2 ^ m' - 2 ^ r + j.val = 2 * 2 ^ m' + (j.val - 2 ^ r) := by omega
      have hmon : negacyclicMonomial (R := R) hd' (2 * 2 ^ m' - 2 ^ r + j.val) =
          negacyclicMonomial (R := R) hd' (j.val - 2 ^ r) := by
        rw [hexp, negacyclicMonomial_add, negacyclicMonomial_eq_pow hd' (2 * 2 ^ m'),
          negacyclicX_pow_two_mul_d, one_mul]
      have hdvd_sub : 2 ^ (r + 1) ∣ j.val - 2 ^ r := by
        obtain ⟨t, ht⟩ := hcond.1
        have ht_odd : Odd t := by
          refine Nat.not_even_iff_odd.mp fun hev => hcond.2 ?_
          obtain ⟨u, rfl⟩ := even_iff_two_dvd.mp hev
          rw [ht, pow_succ]; exact ⟨u, by ring⟩
        obtain ⟨u, hu⟩ := ht_odd
        have hsub : j.val - 2 ^ r = 2 ^ (r + 1) * u := by
          calc j.val - 2 ^ r = 2 ^ r * (2 * u + 1) - 2 ^ r := by rw [ht, hu]
            _ = 2 ^ r * 2 * u + 2 ^ r - 2 ^ r := by ring_nf
            _ = 2 ^ r * 2 * u := Nat.add_sub_cancel _ _
            _ = 2 ^ (r + 1) * u := by rw [pow_succ]
        exact ⟨u, hsub⟩
      rw [hmon, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, coeffs_negacyclicMonomial,
        Nat.mod_eq_of_lt hj_sub_lt, Nat.div_eq_of_lt hj_sub_lt, pow_zero, hq_j,
        ite_eq_left hcond]
      by_cases hji : j.val - 2 ^ r = i.val
      · have hpair : j.val = i.val + 2 ^ r ∧ 2 ^ (r + 1) ∣ i.val := by
          refine ⟨by omega, ?_⟩
          rw [← hji]; exact hdvd_sub
        rw [ite_eq_left hji, mul_one, ite_eq_left hpair]
      · have hnot : ¬ (j.val = i.val + 2 ^ r ∧ 2 ^ (r + 1) ∣ i.val) := by omega
        rw [ite_eq_right hji, mul_zero, ite_eq_right hnot]
    · rw [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, hq_j, ite_eq_right hcond, zero_mul]
      by_cases hpair : j.val = i.val + 2 ^ r ∧ 2 ^ (r + 1) ∣ i.val
      · exfalso; apply hcond
        refine ⟨?_, ?_⟩
        · rw [hpair.1]
          exact dvd_add (dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ r)) hpair.2) dvd_rfl
        · intro h2
          have h1 : 2 ^ (r + 1) ∣ 2 ^ r := by
            have := Nat.dvd_sub h2 hpair.2
            rwa [hpair.1, Nat.add_sub_cancel_left] at this
          have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (two_pow_ne_zero r)) h1
          have hlt : 2 ^ r < 2 ^ (r + 1) := by rw [pow_succ]; omega
          omega
      · rw [ite_eq_right hpair]
  simp_rw [hterm]
  by_cases h : 2 ^ (r + 1) ∣ i.val ∧ i.val + 2 ^ r < 2 ^ m'
  · rw [dite_eq_left h]
    let j₀ : Fin (2 ^ m') := ⟨i.val + 2 ^ r, h.2⟩
    rw [Finset.sum_eq_single j₀]
    · simp [j₀, h.1]
    · intro j _ hj
      have hne : ¬ (j.val = i.val + 2 ^ r ∧ 2 ^ (r + 1) ∣ i.val) := fun hp =>
        hj (Fin.ext hp.1)
      simp [hne]
    · intro hj0; exact absurd (Finset.mem_univ j₀) hj0
  · rw [dite_eq_right h]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hnot : ¬ (j.val = i.val + 2 ^ r ∧ 2 ^ (r + 1) ∣ i.val) := fun hp =>
      h ⟨hp.2, hp.1 ▸ j.isLt⟩
    simp [hnot]

/-! ## Section 2: Single-Level Butterfly Step `aclsExpandStep` -/

/-- Single ACLS18 expansion step at level `r : Fin m`: performs one automorphism key switch
`ct_rot := τ_{2^{m'}/2^r + 1}(ct)` and returns `(ct + ct_rot, X^{-2^r} * (ct - ct_rot))`. -/
@[expose] def aclsExpandStep {m m' Q ℓ : ℕ} (hm : m ≤ m') (b : ℕ) (r : Fin m)
    (ksk_r : RLWEKeySwitchKey (2 ^ m') Q ℓ) (ct : RLWECt (2 ^ m') Q) :
    RLWECt (2 ^ m') Q × RLWECt (2 ^ m') Q :=
  let hd' := two_pow_ne_zero m'
  let hk := odd_two_pow_div_add_one (Nat.lt_of_lt_of_le r.isLt hm)
  let ct_rot := rlweAutomorphKS hd' b ℓ (2 ^ m' / 2 ^ r.val + 1) hk ksk_r ct
  (ct + ct_rot, aclsMonomialMul hd' (2 * 2 ^ m' - 2 ^ r.val) (ct - ct_rot))

/-- **`aclsExpandStep` phase and `ℓ_∞` noise bound**: if `ct` has phase `p + castPoly e_in` with
`‖e_in‖_∞ ≤ B_in` and `p` supported on multiples of `2^r`, then both outputs `(ct_even, ct_odd)`
have phases `p_even + castPoly e_even` and `p_odd + castPoly e_odd` supported on multiples of
`2^{r+1}`, doubling the surviving coefficients, with output noise bounded by
`2 * B_in + ℓ * 2^{m'} * B_u * B_ksk`. -/
theorem aclsExpandStep_phase_and_noise_le {m m' Q ℓ B_u B_ksk B_in : ℕ}
    (hm : m ≤ m') [NeZero Q] (b : ℕ) (hQ : Q ≤ 2 ^ (ℓ * b)) (hBu : 2 ^ b ≤ B_u)
    (r : Fin m) (z : Negacyclic (ZMod Q) (2 ^ m'))
    (ksk_r : RLWEKeySwitchKey (2 ^ m') Q ℓ)
    (e_ksk : Fin ℓ → Negacyclic ℤ (2 ^ m'))
    (hksk : IsBFVKSK b z (galoisAutomorph (two_pow_ne_zero m') (2 ^ m' / 2 ^ r.val + 1)
      (odd_two_pow_div_add_one (Nat.lt_of_lt_of_le r.isLt hm)) z) ksk_r e_ksk)
    (he_ksk : ∀ j i, |(e_ksk j).coeffs i| ≤ B_ksk)
    (ct : RLWECt (2 ^ m') Q) (p : Negacyclic (ZMod Q) (2 ^ m')) (e_in : Negacyclic ℤ (2 ^ m'))
    (hph : rlwePhase z ct = p + castPoly e_in)
    (hsupp : ∀ j : Fin (2 ^ m'), ¬ 2 ^ r.val ∣ j.val → p.coeffs j = 0)
    (he_in : ∀ i : Fin (2 ^ m'), |e_in.coeffs i| ≤ B_in) :
    let hd' := two_pow_ne_zero m'
    let hk := odd_two_pow_div_add_one (Nat.lt_of_lt_of_le r.isLt hm)
    let k_r := 2 ^ m' / 2 ^ r.val + 1
    let step := aclsExpandStep hm b r ksk_r ct
    let p_even := p + galoisAutomorph hd' k_r hk p
    let p_odd := negacyclicMonomial hd' (2 * 2 ^ m' - 2 ^ r.val) *
      (p - galoisAutomorph hd' k_r hk p)
    ∃ e_even e_odd : Negacyclic ℤ (2 ^ m'),
      rlwePhase z step.1 = p_even + castPoly e_even ∧
      rlwePhase z step.2 = p_odd + castPoly e_odd ∧
      (∀ i : Fin (2 ^ m'), ¬ 2 ^ (r.val + 1) ∣ i.val →
        p_even.coeffs i = 0 ∧ p_odd.coeffs i = 0) ∧
      (∀ i : Fin (2 ^ m'),
        p_even.coeffs i = if 2 ^ (r.val + 1) ∣ i.val then 2 * p.coeffs i else 0) ∧
      (∀ i : Fin (2 ^ m'),
        p_odd.coeffs i =
          if h : 2 ^ (r.val + 1) ∣ i.val ∧ i.val + 2 ^ r.val < 2 ^ m' then
            2 * p.coeffs ⟨i.val + 2 ^ r.val, h.2⟩
          else 0) ∧
      (∀ i : Fin (2 ^ m'), |e_even.coeffs i| ≤ 2 * B_in + ℓ * 2 ^ m' * B_u * B_ksk) ∧
      (∀ i : Fin (2 ^ m'), |e_odd.coeffs i| ≤ 2 * B_in + ℓ * 2 ^ m' * B_u * B_ksk) := by
  dsimp only
  have hd' := two_pow_ne_zero m'
  have hrm' : r.val < m' := Nat.lt_of_lt_of_le r.isLt hm
  let k_r := 2 ^ m' / 2 ^ r.val + 1
  have hk : Odd k_r := odd_two_pow_div_add_one hrm'
  have hcop : Nat.Coprime k_r (2 ^ m') := odd_coprime_two_pow hk
  let ct_rot := rlweAutomorphKS hd' b ℓ k_r hk ksk_r ct
  obtain ⟨hks_ph, hks_bd⟩ := rlweAutomorphKS_phase hd' b ℓ B_u B_ksk hQ hBu k_r hk z ksk_r
    e_ksk hksk he_ksk ct
  let e_ks := ksNoise (polyDecomp b ℓ (galoisAutomorph hd' k_r hk ct.1)) e_ksk
  let e_even := e_in + galoisAutomorph hd' k_r hk e_in - e_ks
  let e_odd := negacyclicMonomial hd' (2 * 2 ^ m' - 2 ^ r.val) *
    (e_in - galoisAutomorph hd' k_r hk e_in + e_ks)
  refine ⟨e_even, e_odd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [aclsExpandStep, rlwePhase_add]
    change rlwePhase z ct + rlwePhase z ct_rot = _
    rw [hks_ph, hph, map_add, ← castPoly_galoisAutomorph]
    simp only [e_even, map_sub, map_add]
    ring
  · rw [aclsExpandStep, rlwePhase_aclsMonomialMul, rlwePhase_sub]
    change negacyclicMonomial hd' (2 * 2 ^ m' - 2 ^ r.val) *
      (rlwePhase z ct - rlwePhase z ct_rot) = _
    have hmon : negacyclicMonomial (R := ZMod Q) hd' (2 * 2 ^ m' - 2 ^ r.val) =
        castPoly (negacyclicMonomial (R := ℤ) hd' (2 * 2 ^ m' - 2 ^ r.val)) :=
      (mapPoly_negacyclicMonomial (Int.castRingHom (ZMod Q)) hd' _).symm
    rw [hks_ph, hph, map_add, ← castPoly_galoisAutomorph]
    simp only [e_odd, map_mul, map_add, map_sub]
    rw [← hmon]
    ring
  · intro i hi
    constructor
    · rw [halfTrace_cancel_of_support hrm' p hsupp i, ite_eq_right hi]
    · rw [coeffs_monomialMul_halfTrace_sub hrm' p hsupp i,
        dite_eq_right (fun h => hi h.1)]
  · intro i
    exact halfTrace_cancel_of_support hrm' p hsupp i
  · intro i
    exact coeffs_monomialMul_halfTrace_sub hrm' p hsupp i
  · intro i
    have htri1 := abs_sub (e_in.coeffs i + (galoisAutomorph hd' k_r hk e_in).coeffs i)
      (e_ks.coeffs i)
    have htri2 := abs_add_le (e_in.coeffs i) ((galoisAutomorph hd' k_r hk e_in).coeffs i)
    have htau := abs_galoisAutomorph_le hd' hk hcop he_in i
    have h1 := he_in i
    have h2 := hks_bd i
    simp only [e_even, Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Pi.sub_apply, Pi.add_apply]
    push_cast at h1 htau h2 ⊢
    linarith
  · intro i
    refine abs_negacyclicMonomial_mul_le hd' (2 * 2 ^ m' - 2 ^ r.val) (fun j => ?_) i
    have htri1 := abs_add_le (e_in.coeffs j - (galoisAutomorph hd' k_r hk e_in).coeffs j)
      (e_ks.coeffs j)
    have htri2 := abs_sub (e_in.coeffs j) ((galoisAutomorph hd' k_r hk e_in).coeffs j)
    have htau := abs_galoisAutomorph_le hd' hk hcop he_in j
    have h1 := he_in j
    have h2 := hks_bd j
    simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_sub, Pi.add_apply, Pi.sub_apply]
    push_cast at h1 htau h2 ⊢
    linarith

/-! ## Section 3: Full `m`-Level Binary Tree `aclsExpand` and Exact Noise & Count Theorems -/

/-- Binary tree of depth `k` storing the `2^k` ciphertexts produced by `k` levels of
`aclsExpandStep`, sharing each internal `rlweAutomorphKS` call across both child subtrees. -/
inductive ACLSExpandTree (d' Q : ℕ) : ℕ → Type where
  | leaf (ct : RLWECt d' Q) : ACLSExpandTree d' Q 0
  | node {k : ℕ} (left right : ACLSExpandTree d' Q k) : ACLSExpandTree d' Q (k + 1)

/-- Evaluate a leaf ciphertext at index `j : Fin (2 ^ k)` by traversing `k` LSB-first bits. -/
@[expose] def ACLSExpandTree.eval {d' Q : ℕ} :
    {k : ℕ} → ACLSExpandTree d' Q k → Fin (2 ^ k) → RLWECt d' Q
  | 0, .leaf ct, _ => ct
  | k + 1, .node left right, j =>
    let j' : Fin (2 ^ k) := ⟨j.val / 2, Nat.div_lt_of_lt_mul (by
      rw [← pow_succ']; exact j.isLt)⟩
    if j.val % 2 = 0 then left.eval j' else right.eval j'

/-- Number of internal nodes (hence `rlweAutomorphKS` calls) in an `ACLSExpandTree`. -/
@[expose] def ACLSExpandTree.internalNodes {d' Q : ℕ} :
    {k : ℕ} → ACLSExpandTree d' Q k → ℕ
  | 0, .leaf _ => 0
  | _ + 1, .node left right => 1 + left.internalNodes + right.internalNodes

/-- Build the `k`-level ACLS18 expansion tree from ciphertext `ct`, performing level `r = m - k`
down to `m - 1`. -/
@[expose] def aclsExpandBuild {m m' Q ℓ : ℕ} (hm : m ≤ m') (b : ℕ)
    (ksks : ACLSExpandKey m m' Q ℓ) :
    (k : ℕ) → (hk : k ≤ m) → RLWECt (2 ^ m') Q → ACLSExpandTree (2 ^ m') Q k
  | 0, _, ct => .leaf ct
  | k + 1, hk, ct =>
    let r : Fin m := ⟨m - (k + 1), by omega⟩
    let step := aclsExpandStep hm b r (ksks r) ct
    .node
      (aclsExpandBuild hm b ksks k (by omega) step.1)
      (aclsExpandBuild hm b ksks k (by omega) step.2)

/-- Instrumented ACLS18 expansion returning both the `m`-level expansion tree and the exact count
of `rlweAutomorphKS` calls executed during construction. -/
@[expose] def aclsExpandWithCount {m m' Q ℓ : ℕ} (hm : m ≤ m') (b : ℕ)
    (ksks : ACLSExpandKey m m' Q ℓ) :
    (k : ℕ) → (hk : k ≤ m) → RLWECt (2 ^ m') Q → ACLSExpandTree (2 ^ m') Q k × ℕ
  | 0, _, ct => (.leaf ct, 0)
  | k + 1, hk, ct =>
    let r : Fin m := ⟨m - (k + 1), by omega⟩
    let step := aclsExpandStep hm b r (ksks r) ct
    let resL := aclsExpandWithCount hm b ksks k (by omega) step.1
    let resR := aclsExpandWithCount hm b ksks k (by omega) step.2
    (.node resL.1 resR.1, 1 + resL.2 + resR.2)

/-- **ACLS18 Coefficient Expansion**: recursively expands a single packed ciphertext
`ct : RLWECt (2 ^ m') Q` into `2 ^ m` constant-term ciphertexts `Fin (2 ^ m) → RLWECt (2 ^ m') Q`
using `2 ^ m - 1` automorphism key switches. -/
@[expose] def aclsExpand {m m' Q ℓ : ℕ} (hm : m ≤ m') (b : ℕ)
    (ksks : ACLSExpandKey m m' Q ℓ) (ct : RLWECt (2 ^ m') Q) :
    Fin (2 ^ m) → RLWECt (2 ^ m') Q :=
  (aclsExpandBuild hm b ksks m le_rfl ct).eval

private theorem aclsExpandWithCount_fst_eq {m m' Q ℓ : ℕ} (hm : m ≤ m') (b : ℕ)
    (ksks : ACLSExpandKey m m' Q ℓ) (k : ℕ) (hk : k ≤ m) (ct : RLWECt (2 ^ m') Q) :
    (aclsExpandWithCount hm b ksks k hk ct).1 = aclsExpandBuild hm b ksks k hk ct := by
  induction k generalizing ct with
  | zero => rfl
  | succ k ih =>
    simp only [aclsExpandWithCount, aclsExpandBuild]
    congr 1 <;> exact ih _ _

private theorem aclsExpandBuild_internalNodes {m m' Q ℓ : ℕ} (hm : m ≤ m') (b : ℕ)
    (ksks : ACLSExpandKey m m' Q ℓ) (k : ℕ) (hk : k ≤ m) (ct : RLWECt (2 ^ m') Q) :
    (aclsExpandBuild hm b ksks k hk ct).internalNodes = 2 ^ k - 1 := by
  induction k generalizing ct with
  | zero => rfl
  | succ k ih =>
    simp only [aclsExpandBuild, ACLSExpandTree.internalNodes]
    rw [ih (by omega), ih (by omega)]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ']
    omega

/-- **Exact key-switch count**: `aclsExpand` performs exact `2 ^ m - 1` `rlweAutomorphKS` calls
across the full `m`-level binary expansion tree. -/
theorem aclsExpand_keySwitch_count_eq {m m' Q ℓ : ℕ} (hm : m ≤ m') (b : ℕ)
    (ksks : ACLSExpandKey m m' Q ℓ) (ct : RLWECt (2 ^ m') Q) :
    (aclsExpandWithCount hm b ksks m le_rfl ct).2 = 2 ^ m - 1 ∧
      (aclsExpandBuild hm b ksks m le_rfl ct).internalNodes = 2 ^ m - 1 := by
  have hcnt : ∀ (k : ℕ) (hk : k ≤ m) (ct' : RLWECt (2 ^ m') Q),
      (aclsExpandWithCount hm b ksks k hk ct').2 = 2 ^ k - 1 := by
    intro k
    induction k with
    | zero => intros; rfl
    | succ k ih =>
      intro hk ct'
      simp only [aclsExpandWithCount]
      rw [ih (by omega), ih (by omega)]
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ']
      omega
  exact ⟨hcnt m le_rfl ct, aclsExpandBuild_internalNodes hm b ksks m le_rfl ct⟩

private theorem aclsExpandBuild_phase_aux {m m' Q ℓ B_u B_ksk : ℕ}
    (hm : m ≤ m') [NeZero Q] (b : ℕ) (hQ : Q ≤ 2 ^ (ℓ * b)) (hBu : 2 ^ b ≤ B_u)
    (z : Negacyclic (ZMod Q) (2 ^ m')) (ksks : ACLSExpandKey m m' Q ℓ)
    (hksk : IsACLSExpandKey hm b z ksks B_ksk) :
    ∀ (k : ℕ) (hk : k ≤ m) (B_in : ℕ) (ct : RLWECt (2 ^ m') Q)
      (p : Negacyclic (ZMod Q) (2 ^ m')) (e_in : Negacyclic ℤ (2 ^ m')),
      rlwePhase z ct = p + castPoly e_in →
      (∀ i : Fin (2 ^ m'), ¬ 2 ^ (m - k) ∣ i.val → p.coeffs i = 0) →
      (∀ i : Fin (2 ^ m'), 2 ^ m ≤ i.val → p.coeffs i = 0) →
      (∀ i : Fin (2 ^ m'), |e_in.coeffs i| ≤ B_in) →
      ∀ j : Fin (2 ^ k),
        ∃ ϵ : Negacyclic ℤ (2 ^ m'),
          rlwePhase z ((aclsExpandBuild hm b ksks k hk ct).eval j) =
            (2 ^ k : ZMod Q) • algebraMap (ZMod Q) (Negacyclic (ZMod Q) (2 ^ m'))
              (p.coeffs ⟨j.val * 2 ^ (m - k), by
                have hmul : j.val * 2 ^ (m - k) < 2 ^ k * 2 ^ (m - k) :=
                  Nat.mul_lt_mul_of_pos_right j.isLt (Nat.pos_of_ne_zero (two_pow_ne_zero _))
                rw [← pow_add, show k + (m - k) = m by omega] at hmul
                exact lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by decide) hm)⟩) +
              castPoly ϵ ∧
          ∀ i : Fin (2 ^ m'),
            |ϵ.coeffs i| ≤ 2 ^ k * B_in + (2 ^ k - 1) * (ℓ * 2 ^ m' * B_u * B_ksk) := by
  intro k
  induction k with
  | zero =>
    intro hk B_in ct p e_in hph hsupp hhi he_in j
    have hj0 : j.val = 0 := by have := j.isLt; omega
    have hp_const : p = algebraMap (ZMod Q) (Negacyclic (ZMod Q) (2 ^ m'))
        (p.coeffs ⟨0, Nat.pos_of_ne_zero (two_pow_ne_zero m')⟩) := by
      ext i
      rw [Algebra.algebraMap_eq_smul_one, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul,
        Negacyclic.coeffs_one]
      by_cases hi0 : i.val = 0
      · have hi_eq : i = ⟨0, Nat.pos_of_ne_zero (two_pow_ne_zero m')⟩ := Fin.ext hi0
        subst hi_eq; simp
      · rw [ite_eq_right hi0, mul_zero]
        by_cases him : 2 ^ m ≤ i.val
        · exact hhi i him
        · refine hsupp i ?_
          intro hdvd
          rw [Nat.sub_zero] at hdvd
          have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) hdvd
          omega
    refine ⟨e_in, ?_, fun i => ?_⟩
    · simp only [aclsExpandBuild, ACLSExpandTree.eval, pow_zero, one_smul, hj0, zero_mul, hph]
      exact congrArg (· + castPoly e_in) hp_const
    · simpa using he_in i
  | succ k ih =>
    intro hk B_in ct p e_in hph hsupp hhi he_in j
    let r : Fin m := ⟨m - (k + 1), by omega⟩
    obtain ⟨e_ksk, he_ksk_valid, he_ksk_bd⟩ := hksk r
    have hrmk : m - (k + 1) + 1 = m - k := by omega
    have hsupp' : ∀ j0 : Fin (2 ^ m'), ¬ 2 ^ r.val ∣ j0.val → p.coeffs j0 = 0 := hsupp
    obtain ⟨e_even, e_odd, hph_even, hph_odd, hsupp_out, hcoeff_even, hcoeff_odd, hbd_even,
      hbd_odd⟩ := aclsExpandStep_phase_and_noise_le hm b hQ hBu r z (ksks r) e_ksk he_ksk_valid
        he_ksk_bd ct p e_in hph hsupp' he_in
    let j' : Fin (2 ^ k) := ⟨j.val / 2, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact j.isLt)⟩
    have hpow_mk : 2 ^ (m - k) = 2 * 2 ^ (m - (k + 1)) := by rw [← hrmk, pow_succ']
    have hlt_j : j.val * 2 ^ (m - (k + 1)) < 2 ^ m' := by
      have hmul : j.val * 2 ^ (m - (k + 1)) < 2 ^ (k + 1) * 2 ^ (m - (k + 1)) :=
        Nat.mul_lt_mul_of_pos_right j.isLt (Nat.pos_of_ne_zero (two_pow_ne_zero _))
      rw [← pow_add, show k + 1 + (m - (k + 1)) = m by omega] at hmul
      exact lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by decide) hm)
    have hnoise_rec_z :
        (2 ^ k : ℤ) * ↑(2 * B_in + ℓ * 2 ^ m' * B_u * B_ksk) +
          ((2 ^ k : ℤ) - 1) * (↑ℓ * 2 ^ m' * ↑B_u * ↑B_ksk) =
          (2 ^ (k + 1) : ℤ) * ↑B_in + ((2 ^ (k + 1) : ℤ) - 1) * (↑ℓ * 2 ^ m' * ↑B_u * ↑B_ksk) := by
      push_cast; rw [pow_succ' (2 : ℤ) k]; ring
    have hhi_even : ∀ i : Fin (2 ^ m'), 2 ^ m ≤ i.val →
        (p + galoisAutomorph (two_pow_ne_zero m') (2 ^ m' / 2 ^ r.val + 1)
          (odd_two_pow_div_add_one (Nat.lt_of_lt_of_le r.isLt hm)) p).coeffs i = 0 := by
      intro i him; rw [hcoeff_even i]; split_ifs with hcond
      · rw [hhi i him, mul_zero]
      · rfl
    have hhi_odd : ∀ i : Fin (2 ^ m'), 2 ^ m ≤ i.val →
        (negacyclicMonomial (two_pow_ne_zero m') (2 * 2 ^ m' - 2 ^ r.val) *
          (p - galoisAutomorph (two_pow_ne_zero m') (2 ^ m' / 2 ^ r.val + 1)
            (odd_two_pow_div_add_one (Nat.lt_of_lt_of_le r.isLt hm)) p)).coeffs i = 0 := by
      intro i him; rw [hcoeff_odd i]; split_ifs with hcond
      · rw [hhi ⟨i.val + 2 ^ r.val, hcond.2⟩ (by dsimp; omega), mul_zero]
      · rfl
    have hsupp_even : ∀ i : Fin (2 ^ m'), ¬ 2 ^ (m - k) ∣ i.val →
        (p + galoisAutomorph (two_pow_ne_zero m') (2 ^ m' / 2 ^ r.val + 1)
          (odd_two_pow_div_add_one (Nat.lt_of_lt_of_le r.isLt hm)) p).coeffs i = 0 := by
      intro i hi; rw [← hrmk] at hi; exact (hsupp_out i hi).1
    have hsupp_odd : ∀ i : Fin (2 ^ m'), ¬ 2 ^ (m - k) ∣ i.val →
        (negacyclicMonomial (two_pow_ne_zero m') (2 * 2 ^ m' - 2 ^ r.val) *
          (p - galoisAutomorph (two_pow_ne_zero m') (2 ^ m' / 2 ^ r.val + 1)
            (odd_two_pow_div_add_one (Nat.lt_of_lt_of_le r.isLt hm)) p)).coeffs i = 0 := by
      intro i hi; rw [← hrmk] at hi; exact (hsupp_out i hi).2
    simp only [aclsExpandBuild, ACLSExpandTree.eval]
    by_cases heven : j.val % 2 = 0
    · rw [ite_eq_left heven]
      obtain ⟨ϵ, hϵ_ph, hϵ_bd⟩ := ih (by omega) (2 * B_in + ℓ * 2 ^ m' * B_u * B_ksk) _ _ e_even
        hph_even hsupp_even hhi_even hbd_even j'
      refine ⟨ϵ, ?_, fun i => (hϵ_bd i).trans_eq hnoise_rec_z⟩
      rw [hϵ_ph]
      have hj_eq : j'.val * 2 ^ (m - k) = j.val * 2 ^ (m - (k + 1)) := by
        dsimp only [j']
        rw [hpow_mk, ← mul_assoc, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero heven)]
      have hidx : (⟨j'.val * 2 ^ (m - k), by rw [hj_eq]; exact hlt_j⟩ : Fin (2 ^ m')) =
          ⟨j.val * 2 ^ (m - (k + 1)), hlt_j⟩ := Fin.ext hj_eq
      have hdvd_r1 : 2 ^ (r.val + 1) ∣ j'.val * 2 ^ (m - k) := by
        rw [hrmk]; exact dvd_mul_left _ _
      rw [hcoeff_even, ite_eq_left hdvd_r1, hidx, map_mul, Algebra.smul_def, Algebra.smul_def,
        ← mul_assoc]
      congr 2; rw [← map_mul]; congr 1; rw [pow_succ]
    · rw [ite_eq_right heven]
      obtain ⟨ϵ, hϵ_ph, hϵ_bd⟩ := ih (by omega) (2 * B_in + ℓ * 2 ^ m' * B_u * B_ksk) _ _ e_odd
        hph_odd hsupp_odd hhi_odd hbd_odd j'
      refine ⟨ϵ, ?_, fun i => (hϵ_bd i).trans_eq hnoise_rec_z⟩
      rw [hϵ_ph]
      have hj_eq : j'.val * 2 ^ (m - k) + 2 ^ r.val = j.val * 2 ^ (m - (k + 1)) := by
        dsimp only [j', r]
        have hdiv : 2 * (j.val / 2) + 1 = j.val := by omega
        rw [hpow_mk, ← mul_assoc, mul_comm (j.val / 2) 2]
        calc 2 * (j.val / 2) * 2 ^ (m - (k + 1)) + 2 ^ (m - (k + 1))
            = (2 * (j.val / 2) + 1) * 2 ^ (m - (k + 1)) := by ring
          _ = j.val * 2 ^ (m - (k + 1)) := by rw [hdiv]
      have hlt_m' : j'.val * 2 ^ (m - k) + 2 ^ r.val < 2 ^ m' := by rw [hj_eq]; exact hlt_j
      have hcond : 2 ^ (r.val + 1) ∣ j'.val * 2 ^ (m - k) ∧
          j'.val * 2 ^ (m - k) + 2 ^ r.val < 2 ^ m' :=
        ⟨by rw [hrmk]; exact dvd_mul_left _ _, hlt_m'⟩
      have hidx : (⟨j'.val * 2 ^ (m - k) + 2 ^ r.val, hlt_m'⟩ : Fin (2 ^ m')) =
          ⟨j.val * 2 ^ (m - (k + 1)), hlt_j⟩ := Fin.ext hj_eq
      rw [hcoeff_odd, dite_eq_left hcond, hidx, map_mul, Algebra.smul_def, Algebra.smul_def,
        ← mul_assoc]
      congr 2; rw [← map_mul]; congr 1; rw [pow_succ]

/-- **`[ACLS18]` Coefficient Expansion Phase and Noise Theorem**:
for `m ≤ m'`, odd modulus `Q ≤ 2 ^ (ℓ * b)`, and a packed plaintext polynomial
`s : Negacyclic (ZMod Q) (2 ^ m')` supported on indices `< 2 ^ m`, if `ct_s` has phase
`((2^m : ZMod Q)⁻¹ * Δ_q) • s + e_0` with `‖e_0‖_∞ ≤ B_0`, then every output ciphertext
`aclsExpand hm b ksks ct_s j` (`j : Fin (2 ^ m)`) has exact BFV constant-slot phase
`Δ_q • algebraMap (s.coeffs j) + castPoly ϵ_j` with
`‖ϵ_j‖_∞ ≤ 2 ^ m * B_0 + (2 ^ m - 1) * (ℓ * 2 ^ m' * B_u * B_ksk)`. -/
theorem aclsExpand_phase_and_noise_le {m m' q Q ℓ B_u B_ksk B_0 : ℕ}
    (hm : m ≤ m') [NeZero Q] (hQodd : Odd Q) (b : ℕ) (hQ : Q ≤ 2 ^ (ℓ * b)) (hBu : 2 ^ b ≤ B_u)
    (z : Negacyclic (ZMod Q) (2 ^ m')) (ksks : ACLSExpandKey m m' Q ℓ)
    (hksk : IsACLSExpandKey hm b z ksks B_ksk)
    (ct_s : RLWECt (2 ^ m') Q) (s : Negacyclic (ZMod Q) (2 ^ m')) (e_0 : Negacyclic ℤ (2 ^ m'))
    (hs_supp : ∀ i : Fin (2 ^ m'), 2 ^ m ≤ i.val → s.coeffs i = 0)
    (hph : rlwePhase z ct_s = aclsQueryScale q Q m • s + castPoly e_0)
    (he_0 : ∀ i : Fin (2 ^ m'), |e_0.coeffs i| ≤ B_0)
    (j : Fin (2 ^ m)) :
    ∃ ϵ : Negacyclic ℤ (2 ^ m'),
      rlwePhase z (aclsExpand hm b ksks ct_s j) =
        (bfvDelta Q q : ZMod Q) • algebraMap (ZMod Q) (Negacyclic (ZMod Q) (2 ^ m'))
          (s.coeffs (Fin.castLE (Nat.pow_le_pow_right (by decide) hm) j)) +
          castPoly ϵ ∧
      ∀ i : Fin (2 ^ m'),
        |ϵ.coeffs i| ≤ 2 ^ m * B_0 + (2 ^ m - 1) * (ℓ * 2 ^ m' * B_u * B_ksk) := by
  let p := aclsQueryScale q Q m • s
  have hp_supp : ∀ i : Fin (2 ^ m'), ¬ 2 ^ (m - m) ∣ i.val → p.coeffs i = 0 := by
    intro i hi; simp only [Nat.sub_self, pow_zero, one_dvd, not_true_eq_false] at hi
  have hp_hi : ∀ i : Fin (2 ^ m'), 2 ^ m ≤ i.val → p.coeffs i = 0 := by
    intro i hi
    simp only [p, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, hs_supp i hi, mul_zero]
  obtain ⟨ϵ, hϵ_ph, hϵ_bd⟩ := aclsExpandBuild_phase_aux hm b hQ hBu z ksks hksk m le_rfl B_0
    ct_s p e_0 hph hp_supp hp_hi he_0 j
  refine ⟨ϵ, ?_, hϵ_bd⟩
  rw [aclsExpand, hϵ_ph]
  congr 1
  simp only [p, Nat.sub_self, pow_zero, mul_one, Negacyclic.coeffs_smul, Pi.smul_apply,
    smul_eq_mul, Algebra.algebraMap_eq_smul_one, smul_smul]
  congr 1
  calc (2 ^ m : ZMod Q) * (aclsQueryScale q Q m * s.coeffs (Fin.castLE _ j))
      = ((2 ^ m : ZMod Q) * aclsQueryScale q Q m) * s.coeffs (Fin.castLE _ j) := by ring
    _ = (bfvDelta Q q : ZMod Q) * s.coeffs (Fin.castLE _ j) := by
        rw [odd_two_pow_mul_inv_delta hQodd]

/-- **BFV Decryption Corollary for `aclsExpand`**: when `s_plain : Negacyclic (ZMod q) (2 ^ m')`
is supported on `< 2^m`, `ct_s` encrypts `((2^m : ZMod Q)⁻¹ * Δ_q) • castPoly (bfvPlainLift s)`,
and the expanded noise satisfies the BFV decryption threshold, every output ciphertext
`aclsExpand hm b ksks ct_s j` decrypts under `bfvDecrypt q z` to the constant plaintext
`algebraMap (ZMod q) (Negacyclic (ZMod q) (2 ^ m')) (s_plain.coeffs j)`. -/
theorem aclsExpand_bfv_decrypt_eq {m m' q Q ℓ B_u B_ksk B_0 : ℕ}
    (hm : m ≤ m') [NeZero q] [NeZero Q] (hQodd : Odd Q) (b : ℕ)
    (hQ : Q ≤ 2 ^ (ℓ * b)) (hBu : 2 ^ b ≤ B_u)
    (z : Negacyclic (ZMod Q) (2 ^ m')) (ksks : ACLSExpandKey m m' Q ℓ)
    (hksk : IsACLSExpandKey hm b z ksks B_ksk)
    (ct_s : RLWECt (2 ^ m') Q) (s_plain : Negacyclic (ZMod q) (2 ^ m'))
    (e_0 : Negacyclic ℤ (2 ^ m'))
    (hs_supp : ∀ i : Fin (2 ^ m'), 2 ^ m ≤ i.val → s_plain.coeffs i = 0)
    (hph : rlwePhase z ct_s =
      aclsQueryScale q Q m • castPoly (bfvPlainLift s_plain) + castPoly e_0)
    (he_0 : ∀ i : Fin (2 ^ m'), |e_0.coeffs i| ≤ B_0)
    (hdec : 2 * (q * (2 ^ m * B_0 + (2 ^ m - 1) * (ℓ * 2 ^ m' * B_u * B_ksk)) +
      bfvRem Q q * (q - 1)) < Q)
    (j : Fin (2 ^ m)) :
    ∃ ϵ : Negacyclic ℤ (2 ^ m'),
      rlwePhase z (aclsExpand hm b ksks ct_s j) =
        castPoly ((bfvDelta Q q : ℤ) • bfvPlainLift
          (algebraMap (ZMod q) (Negacyclic (ZMod q) (2 ^ m'))
            (s_plain.coeffs (Fin.castLE (Nat.pow_le_pow_right (by decide) hm) j))) + ϵ) ∧
      (∀ i : Fin (2 ^ m'),
        |ϵ.coeffs i| ≤ 2 ^ m * B_0 + (2 ^ m - 1) * (ℓ * 2 ^ m' * B_u * B_ksk)) ∧
      bfvDecrypt q z (aclsExpand hm b ksks ct_s j) =
        algebraMap (ZMod q) (Negacyclic (ZMod q) (2 ^ m'))
          (s_plain.coeffs (Fin.castLE (Nat.pow_le_pow_right (by decide) hm) j)) := by
  have hs_cast_supp : ∀ i : Fin (2 ^ m'), 2 ^ m ≤ i.val →
      (castPoly (q := Q) (bfvPlainLift s_plain)).coeffs i = 0 := by
    intro i hi
    simp only [coeffs_castPoly, coeffs_bfvPlainLift, hs_supp i hi, ZMod.val_zero,
      Nat.cast_zero, Int.cast_zero]
  obtain ⟨ϵ, hϵ_ph, hϵ_bd⟩ := aclsExpand_phase_and_noise_le hm hQodd b hQ hBu z ksks hksk
    ct_s (castPoly (bfvPlainLift s_plain)) e_0 hs_cast_supp hph he_0 j
  let mj : Negacyclic (ZMod q) (2 ^ m') :=
    algebraMap (ZMod q) (Negacyclic (ZMod q) (2 ^ m'))
      (s_plain.coeffs (Fin.castLE (Nat.pow_le_pow_right (by decide) hm) j))
  have hcast_mj :
      (bfvDelta Q q : ZMod Q) • algebraMap (ZMod Q) (Negacyclic (ZMod Q) (2 ^ m'))
        ((castPoly (q := Q) (bfvPlainLift s_plain)).coeffs
          (Fin.castLE (Nat.pow_le_pow_right (by decide) hm) j)) =
        castPoly (q := Q) ((bfvDelta Q q : ℤ) • bfvPlainLift mj) := by
    ext i
    simp only [mj, Algebra.algebraMap_eq_smul_one, Negacyclic.coeffs_smul, Pi.smul_apply,
      smul_eq_mul, Negacyclic.coeffs_one, coeffs_castPoly, coeffs_bfvPlainLift]
    by_cases hi0 : i.val = 0 <;> simp [hi0]
  have hph_mj : rlwePhase z (aclsExpand hm b ksks ct_s j) =
      castPoly ((bfvDelta Q q : ℤ) • bfvPlainLift mj + ϵ) := by
    rw [hϵ_ph, map_add, hcast_mj]
  refine ⟨ϵ, hph_mj, hϵ_bd, ?_⟩
  refine bfvDecrypt_correct z _ mj ϵ hph_mj fun i => ?_
  have h1 := hϵ_bd i
  have h2 : (2 : ℤ) * ((q : ℤ) * ((2 ^ m * B_0 + (2 ^ m - 1) * (ℓ * 2 ^ m' * B_u * B_ksk) : ℕ) :
      ℤ) + (bfvRem Q q : ℤ) * (q - 1 : ℕ)) < (Q : ℤ) := by
    exact_mod_cast hdec
  have hq0 : (0 : ℤ) ≤ q := Int.natCast_nonneg q
  have hmul := mul_le_mul_of_nonneg_left h1 hq0
  have hsub_z : ((2 ^ m - 1 : ℕ) : ℤ) = (2 ^ m : ℤ) - 1 := by
    zify [Nat.one_le_two_pow (n := m)]
  have hcast_bd : ((2 ^ m * B_0 + (2 ^ m - 1) * (ℓ * 2 ^ m' * B_u * B_ksk) : ℕ) : ℤ) =
      2 ^ m * (B_0 : ℤ) + (2 ^ m - 1) * ((ℓ : ℤ) * 2 ^ m' * B_u * B_ksk) := by
    push_cast; rw [hsub_z]
  rw [hcast_bd] at h2
  linarith

/-! ## Section 4: Key & Ciphertext Laws and Indistinguishability -/

/-- Probability law of an ACLS18 expansion key `ksks : ACLSExpandKey m m' Q ℓ`: independent
unscaled BFV key-switching keys for `τ_{2^{m'}/2^r + 1}(z) → z` across `r : Fin m`. -/
@[expose] noncomputable def aclsExpandKSKLaw {m m' Q : ℕ} (hm : m ≤ m') (ℓ b : ℕ) [NeZero Q]
    (errorLaw : PMF (Negacyclic (ZMod Q) (2 ^ m')))
    (z : Negacyclic (ZMod Q) (2 ^ m')) : PMF (ACLSExpandKey m m' Q ℓ) :=
  PMF.pi fun r : Fin m =>
    bfvKSKLaw ℓ b errorLaw z
      (galoisAutomorph (two_pow_ne_zero m') (2 ^ m' / 2 ^ r.val + 1)
        (odd_two_pow_div_add_one (Nat.lt_of_lt_of_le r.isLt hm)) z)

/-- Joint law `(ct_s, ksks)` of an ACLS18 compressed query ciphertext `(a, a * z + e + m_scaled)`
paired with the `m` Galois expansion keys under the same secret `z`. -/
@[expose] noncomputable def aclsExpandWithKeyLaw {m m' Q : ℕ} (hm : m ≤ m') (ℓ b : ℕ) [NeZero Q]
    (secretLaw errorLaw : PMF (Negacyclic (ZMod Q) (2 ^ m')))
    (m_scaled : Negacyclic (ZMod Q) (2 ^ m')) :
    PMF (RLWECt (2 ^ m') Q × ACLSExpandKey m m' Q ℓ) := do
  let z ← secretLaw
  let ksks ← aclsExpandKSKLaw hm ℓ b errorLaw z
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod Q) (2 ^ m'))
  let e ← errorLaw
  return ((a, a * z + e + m_scaled), ksks)

/-- Hybrid joint law `(ct_s, ksks_unif)` with a real ciphertext and an independent uniform
`ACLSExpandKey`. -/
@[expose] noncomputable def aclsExpandWithUniformKeyLaw (m m' Q ℓ : ℕ) [NeZero Q]
    (secretLaw errorLaw : PMF (Negacyclic (ZMod Q) (2 ^ m')))
    (m_scaled : Negacyclic (ZMod Q) (2 ^ m')) :
    PMF (RLWECt (2 ^ m') Q × ACLSExpandKey m m' Q ℓ) := do
  let ksks ← PMF.uniformOfFintype (ACLSExpandKey m m' Q ℓ)
  let ct ← (do
    let z ← secretLaw
    let a ← PMF.uniformOfFintype (Negacyclic (ZMod Q) (2 ^ m'))
    let e ← errorLaw
    return (a, a * z + e + m_scaled))
  return (ct, ksks)

/-- Ideal uniform joint law `(ct_unif, ksks_unif)` on `RLWECt (2 ^ m') Q × ACLSExpandKey`. -/
@[expose] noncomputable def aclsExpandUniformLaw (m m' Q ℓ : ℕ) [NeZero Q] :
    PMF (RLWECt (2 ^ m') Q × ACLSExpandKey m m' Q ℓ) :=
  PMF.uniformOfFintype (RLWECt (2 ^ m') Q × ACLSExpandKey m m' Q ℓ)

private def aclsMatPolyEquiv (d' Q : ℕ) :
    Matrix (Fin 1) (Fin 1) (Fin d' → ZMod Q) ≃ Negacyclic (ZMod Q) d' where
  toFun A := Negacyclic.ofCoeffs (A 0 0)
  invFun a := Matrix.of fun _ _ => a.coeffs
  left_inv A := Matrix.ext fun i j => by fin_cases i; fin_cases j; rfl
  right_inv _ := rfl

@[simp] private theorem aclsMatPolyEquiv_apply {d' Q : ℕ}
    (A : Matrix (Fin 1) (Fin 1) (Fin d' → ZMod Q)) :
    aclsMatPolyEquiv d' Q A = Negacyclic.ofCoeffs (A 0 0) := rfl

private theorem aclsModuleLWE_sample_eq {d' Q : ℕ}
    (A : Matrix (Fin 1) (Fin 1) (Fin d' → ZMod Q))
    (z e : Fin 1 → Fin d' → ZMod Q) :
    Negacyclic.ofCoeffs (ModuleLWE.sample A z e 0) =
      Negacyclic.ofCoeffs (A 0 0) * Negacyclic.ofCoeffs (z 0) + Negacyclic.ofCoeffs (e 0) := by
  ext i; simp [ModuleLWE.sample, moduleSISMap]

private theorem aclsExpandWithUniformKeyLaw_eq_moduleLWE_bind {m m' Q ℓ : ℕ} [NeZero Q]
    (secretLaw errorLaw : PMF (Fin 1 → Fin (2 ^ m') → ZMod Q))
    (m_scaled : Negacyclic (ZMod Q) (2 ^ m')) :
    aclsExpandWithUniformKeyLaw m m' Q ℓ (bfvPolyLaw secretLaw) (bfvPolyLaw errorLaw)
        m_scaled =
      (PMF.uniformOfFintype (ACLSExpandKey m m' Q ℓ)).bind fun ksks =>
        (ModuleLWE.sampleLaw secretLaw errorLaw).map fun p =>
          (bfvShiftCt m_scaled (bfvPairToCtEquiv (2 ^ m') Q p), ksks) := by
  unfold aclsExpandWithUniformKeyLaw ModuleLWE.sampleLaw
  simp only [pmf_norm]
  refine congrArg (PMF.bind _) (funext fun ksks => congrArg (PMF.bind _) (funext fun z => ?_))
  rw [← PMF.uniformOfFintype_map_equiv (aclsMatPolyEquiv (2 ^ m') Q), PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun A =>
    congrArg (PMF.bind _) (funext fun e => congrArg PMF.pure ?_))
  simp only [aclsMatPolyEquiv_apply, bfvShiftCt, bfvPairToCtEquiv_apply, aclsModuleLWE_sample_eq]

/-- **Concrete hybrid advantage bound for `(ct_s, ksks)` vs uniform**: decomposes the
distinguishing advantage into the circular-security advantage of the `m` Galois keys
`{2^{m'}/2^r + 1}` and a single rank-1 `ModuleLWE.advantage`. -/
theorem aclsExpand_keys_advantage_le {m m' Q ℓ : ℕ} (hm : m ≤ m') [NeZero Q] (b : ℕ)
    (secretLaw errorLaw : PMF (Fin 1 → Fin (2 ^ m') → ZMod Q))
    (m_scaled : Negacyclic (ZMod Q) (2 ^ m'))
    (D : RLWECt (2 ^ m') Q × ACLSExpandKey m m' Q ℓ → ProbComp Bool) :
    let evalD (p : PMF (RLWECt (2 ^ m') Q × ACLSExpandKey m m' Q ℓ)) : Game :=
      p.bind fun x => ProbComp.eval (D x)
    let realG := evalD (aclsExpandWithKeyLaw hm ℓ b
      (bfvPolyLaw secretLaw) (bfvPolyLaw errorLaw) m_scaled)
    let unifKeyG := evalD (aclsExpandWithUniformKeyLaw m m' Q ℓ
      (bfvPolyLaw secretLaw) (bfvPolyLaw errorLaw) m_scaled)
    let unifG := evalD (aclsExpandUniformLaw m m' Q ℓ)
    let D_lwe A b_vec := do
      let ksks ← ProbComp.uniform (ACLSExpandKey m m' Q ℓ)
      D (bfvShiftCt m_scaled (bfvPairToCtEquiv (2 ^ m') Q (A, b_vec)), ksks)
    Game.advantage realG unifG ≤
      Game.advantage realG unifKeyG + ModuleLWE.advantage secretLaw errorLaw D_lwe := by
  dsimp only
  let evalD (p : PMF (RLWECt (2 ^ m') Q × ACLSExpandKey m m' Q ℓ)) : Game :=
    p.bind fun x => ProbComp.eval (D x)
  let D_lwe : Matrix (Fin 1) (Fin 1) (Fin (2 ^ m') → ZMod Q) →
      (Fin 1 → Fin (2 ^ m') → ZMod Q) → ProbComp Bool := fun A b_vec => do
    let ksks ← ProbComp.uniform (ACLSExpandKey m m' Q ℓ)
    D (bfvShiftCt m_scaled (bfvPairToCtEquiv (2 ^ m') Q (A, b_vec)), ksks)
  have hmid : evalD (aclsExpandWithUniformKeyLaw m m' Q ℓ
        (bfvPolyLaw secretLaw) (bfvPolyLaw errorLaw) m_scaled) =
      ModuleLWE.realGame secretLaw errorLaw D_lwe := by
    simp only [evalD, aclsExpandWithUniformKeyLaw_eq_moduleLWE_bind,
      ModuleLWE.realGame, ModuleLWE.eval_realExperiment, ModuleLWE.sampleLaw, D_lwe,
      ProbComp.eval_uniform, pmf_norm]
    have hswap : ∀ ksks z,
        ((PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin (2 ^ m') → ZMod Q))).bind fun A =>
          errorLaw.bind fun e =>
            (D (bfvShiftCt m_scaled (bfvPairToCtEquiv (2 ^ m') Q (A, ModuleLWE.sample A z e)),
              ksks)).eval) =
        errorLaw.bind fun e =>
          (PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin (2 ^ m') → ZMod Q))).bind fun A =>
            (D (bfvShiftCt m_scaled (bfvPairToCtEquiv (2 ^ m') Q (A, ModuleLWE.sample A z e)),
              ksks)).eval := fun _ _ => PMF.bind_comm _ _ _
    simp_rw [hswap]; rw [PMF.bind_comm]; refine congrArg (PMF.bind _) (funext fun z => ?_)
    rw [PMF.bind_comm]; refine congrArg (PMF.bind _) (funext fun e => PMF.bind_comm _ _ _)
  have hrand : evalD (aclsExpandUniformLaw m m' Q ℓ) = ModuleLWE.randomGame D_lwe := by
    have hprod :
        (PMF.uniformOfFintype (ACLSExpandKey m m' Q ℓ)).bind (fun ksks =>
          (PMF.uniformOfFintype
            (Matrix (Fin 1) (Fin 1) (Fin (2 ^ m') → ZMod Q) ×
              (Fin 1 → Fin (2 ^ m') → ZMod Q))).map
            (fun p => (bfvShiftCt m_scaled (bfvPairToCtEquiv (2 ^ m') Q p), ksks))) =
          aclsExpandUniformLaw m m' Q ℓ := by
      have hct := uniform_map_bfvShiftCt (d := 2 ^ m') (q := Q) m_scaled
      have hpair : ∀ ksks : ACLSExpandKey m m' Q ℓ,
          (PMF.uniformOfFintype
            (Matrix (Fin 1) (Fin 1) (Fin (2 ^ m') → ZMod Q) ×
              (Fin 1 → Fin (2 ^ m') → ZMod Q))).map
            (fun p => (bfvShiftCt m_scaled (bfvPairToCtEquiv (2 ^ m') Q p), ksks)) =
          (PMF.uniformOfFintype (RLWECt (2 ^ m') Q)).map (fun ct => (ct, ksks)) := fun ksks => by
        rw [← hct, PMF.map_comp]; rfl
      simp_rw [hpair]
      have hp := Cslib.Probability.PMF.uniformOfFintype_prod
        (RLWECt (2 ^ m') Q) (ACLSExpandKey m m' Q ℓ)
      unfold aclsExpandUniformLaw
      rw [← hp]
      simp only [PMF.map, Function.comp_def]
      exact PMF.bind_comm _ _ _
    rw [ModuleLWE.randomGame_eq, ← hprod]
    simp only [evalD, D_lwe, pmf_norm, ProbComp.eval_uniform]
    exact PMF.bind_comm _ _ _
  have hadv : Game.advantage
      (evalD (aclsExpandWithUniformKeyLaw m m' Q ℓ
        (bfvPolyLaw secretLaw) (bfvPolyLaw errorLaw) m_scaled))
      (evalD (aclsExpandUniformLaw m m' Q ℓ)) =
      ModuleLWE.advantage secretLaw errorLaw D_lwe := by
    rw [hmid, hrand]; rfl
  exact (Game.advantage_triangle _ _ _).trans (add_le_add le_rfl hadv.le)

/-- **Two-message concrete advantage bound for `(ct_s, ksks)`**: distinguishes two compressed
plaintexts `m₀, m₁` with advantage bounded by the circular-security gaps plus two rank-1
`ModuleLWE` advantages. -/
theorem aclsExpand_keys_indcpa_advantage_le {m m' Q ℓ : ℕ} (hm : m ≤ m') [NeZero Q] (b : ℕ)
    (secretLaw errorLaw : PMF (Fin 1 → Fin (2 ^ m') → ZMod Q))
    (m₀ m₁ : Negacyclic (ZMod Q) (2 ^ m'))
    (D : RLWECt (2 ^ m') Q × ACLSExpandKey m m' Q ℓ → ProbComp Bool) :
    let evalD (p : PMF (RLWECt (2 ^ m') Q × ACLSExpandKey m m' Q ℓ)) : Game :=
      p.bind fun x => ProbComp.eval (D x)
    let realG ms := evalD (aclsExpandWithKeyLaw hm ℓ b
      (bfvPolyLaw secretLaw) (bfvPolyLaw errorLaw) ms)
    let unifKeyG ms := evalD (aclsExpandWithUniformKeyLaw m m' Q ℓ
      (bfvPolyLaw secretLaw) (bfvPolyLaw errorLaw) ms)
    let D_lwe ms A b_vec := do
      let ksks ← ProbComp.uniform (ACLSExpandKey m m' Q ℓ)
      D (bfvShiftCt ms (bfvPairToCtEquiv (2 ^ m') Q (A, b_vec)), ksks)
    Game.advantage (realG m₀) (realG m₁) ≤
      Game.advantage (realG m₀) (unifKeyG m₀) + Game.advantage (realG m₁) (unifKeyG m₁) +
      (ModuleLWE.advantage secretLaw errorLaw (D_lwe m₀) +
       ModuleLWE.advantage secretLaw errorLaw (D_lwe m₁)) := by
  dsimp only
  let evalD (p : PMF (RLWECt (2 ^ m') Q × ACLSExpandKey m m' Q ℓ)) : Game :=
    p.bind fun x => ProbComp.eval (D x)
  let unifG := evalD (aclsExpandUniformLaw m m' Q ℓ)
  have htri := Game.advantage_triangle
    (evalD (aclsExpandWithKeyLaw hm ℓ b (bfvPolyLaw secretLaw) (bfvPolyLaw errorLaw) m₀))
    unifG
    (evalD (aclsExpandWithKeyLaw hm ℓ b (bfvPolyLaw secretLaw) (bfvPolyLaw errorLaw) m₁))
  have h0 := aclsExpand_keys_advantage_le hm b secretLaw errorLaw m₀ D
  have h1 := aclsExpand_keys_advantage_le hm b secretLaw errorLaw m₁ D
  rw [Game.advantage_comm unifG] at htri
  exact htri.trans ((add_le_add h0 h1).trans_eq (by ac_rfl))

section ACLSAsymptoticSecurity

open Turing.MultiTapeTM
open scoped ENNReal

/-- Canonical word encoding of an `ACLSExpandKey m m' Q ℓ`. -/
@[expose] def encodeACLSExpandKey {m m' Q ℓ : ℕ} (ksks : ACLSExpandKey m m' Q ℓ) : List Bool :=
  encList encBits (List.ofFn fun r : Fin m => encodeBFVKsk (ksks r))

/-- Canonical word encoding of `(ksks, sampleWord)` pairing expansion keys with a Module-LWE
sample word. -/
@[expose] def encodeACLSExpandAndSample {m m' Q ℓ : ℕ} (ksks : ACLSExpandKey m m' Q ℓ)
    (sampleWord : List Bool) : List Bool :=
  encPair encBits encBits (sampleWord, encodeACLSExpandKey ksks)

/-- Canonical word encoding of `(ct, ksks)`. -/
@[expose] def encodeACLSExpandPair {m m' Q ℓ : ℕ} (ct : RLWECt (2 ^ m') Q)
    (ksks : ACLSExpandKey m m' Q ℓ) : List Bool :=
  encodeACLSExpandAndSample ksks (encodeBFVCt ct)

/-- Real circular-security ensemble for ACLS18 expansion: a fresh rank-1 Module-LWE sample
`(A, A*z + e)` paired with the `m` Galois keys `{2^{m'}/2^r + 1}` under `z`. -/
@[expose] noncomputable def aclsExpandCircularRealEnsemble (m m' Q b ℓ : ℕ → ℕ)
    (hm : ∀ κ, m κ ≤ m' κ) [∀ κ, NeZero (Q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m' κ) → ZMod (Q κ)))
    (κ : ℕ) : PMF (List Bool) := do
  let z ← secret κ
  let ksks ← aclsExpandKSKLaw (hm κ) (ℓ κ) (b κ) (bfvPolyLaw (error κ))
    (Negacyclic.ofCoeffs (z 0))
  let A ← PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin (2 ^ m' κ) → ZMod (Q κ)))
  let e ← error κ
  return encodeACLSExpandAndSample ksks (ModuleLWE.encodeSample (A, ModuleLWE.sample A z e))

/-- Decoupled circular-security hybrid ensemble: the same rank-1 Module-LWE sample `(A, A*z + e)`
paired with an independent uniform `ACLSExpandKey`. -/
@[expose] noncomputable def aclsExpandCircularIdealEnsemble (m m' Q ℓ : ℕ → ℕ) [∀ κ, NeZero (Q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m' κ) → ZMod (Q κ)))
    (κ : ℕ) : PMF (List Bool) := do
  let ksks ← PMF.uniformOfFintype (ACLSExpandKey (m κ) (m' κ) (Q κ) (ℓ κ))
  let z ← secret κ
  let A ← PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin (2 ^ m' κ) → ZMod (Q κ)))
  let e ← error κ
  return encodeACLSExpandAndSample ksks (ModuleLWE.encodeSample (A, ModuleLWE.sample A z e))

/-- **Explicit circular-security assumption for ACLS18 coefficient expansion**: the `m` Galois
automorphism keys `{2^{m'}/2^r + 1}` paired with a fresh rank-1 Module-LWE sample `(A, A*z+e)`
are computationally indistinguishable from uniform keys paired with `(A, A*z+e)`. -/
@[expose] def ACLSExpandCircularSecure (m m' Q b ℓ : ℕ → ℕ) (hm : ∀ κ, m κ ≤ m' κ)
    [∀ κ, NeZero (Q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m' κ) → ZMod (Q κ))) : Prop :=
  ComputationallyIndistinguishable
    (aclsExpandCircularRealEnsemble m m' Q b ℓ hm secret error)
    (aclsExpandCircularIdealEnsemble m m' Q ℓ secret error)

/-- Encoded real distribution of `(ct_s, ksks)` encrypting `m_scaled κ`. -/
@[expose] noncomputable def aclsExpandRealEnsemble (m m' Q b ℓ : ℕ → ℕ) (hm : ∀ κ, m κ ≤ m' κ)
    [∀ κ, NeZero (Q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m' κ) → ZMod (Q κ)))
    (m_scaled : (κ : ℕ) → Negacyclic (ZMod (Q κ)) (2 ^ m' κ))
    (κ : ℕ) : PMF (List Bool) :=
  (aclsExpandWithKeyLaw (hm κ) (ℓ κ) (b κ) (bfvPolyLaw (secret κ)) (bfvPolyLaw (error κ))
    (m_scaled κ)).map fun x => encodeACLSExpandPair x.1 x.2

/-- Encoded uniform comparison ensemble `(ct_unif, ksks_unif)`. -/
@[expose] noncomputable def aclsExpandUniformEnsemble (m m' Q ℓ : ℕ → ℕ) [∀ κ, NeZero (Q κ)]
    (κ : ℕ) : PMF (List Bool) :=
  (aclsExpandUniformLaw (m κ) (m' κ) (Q κ) (ℓ κ)).map fun x => encodeACLSExpandPair x.1 x.2

/-- Canonical residue list of `m_scaled κ` for `bfvShiftWord`. -/
@[expose] def aclsScaledCoeffs {d' Q : ℕ} (m_scaled : Negacyclic (ZMod Q) d') : List ℕ :=
  List.ofFn fun c : Fin (1 * d') =>
    (flattenPolyVec (fun _ : Fin 1 => m_scaled.coeffs) c).val

private theorem bfvShiftWord_aclsScaledCoeffs {d' Q : ℕ} [NeZero Q]
    (m_scaled : Negacyclic (ZMod Q) d')
    (p : Matrix (Fin 1) (Fin 1) (Fin d' → ZMod Q) × (Fin 1 → Fin d' → ZMod Q)) :
    bfvShiftWord Q (aclsScaledCoeffs m_scaled) (ModuleLWE.encodeSample p) =
      ModuleLWE.encodeSample (bfvShiftSample m_scaled p) := by
  rcases p with ⟨A, b⟩
  unfold bfvShiftWord ModuleLWE.encodeSample
  rw [Decoder.decode_enc]
  refine congrArg (encPair encBits (encList encNat)) (Prod.ext ?_ ?_)
  · refine congrArg ModuleSIS.encodeMatrix (Matrix.ext fun i j => ?_)
    fin_cases i; fin_cases j; rfl
  · refine List.ext_getElem (by simp) fun c hc _ => ?_
    have hc' : c < 1 * d' := by simpa using hc
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, aclsScaledCoeffs,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hc', Option.getD_some]
    have hb : flattenPolyVec (bfvShiftSample m_scaled (A, b)).2 ⟨c, hc'⟩ =
        flattenPolyVec b ⟨c, hc'⟩ + flattenPolyVec (fun _ : Fin 1 => m_scaled.coeffs) ⟨c, hc'⟩ := by
      simp only [flattenPolyVec, Function.comp_apply, Function.uncurry, bfvShiftSample,
        bfvShiftCt, bfvPairToCtEquiv]
      rw [Fin.eq_zero (finProdFinEquiv.symm ⟨c, hc'⟩).1]; rfl
    rw [hb]
    simpa only [ZMod.val_natCast] using congrArg ZMod.val
      (show (((flattenPolyVec b ⟨c, hc'⟩).val +
          (flattenPolyVec (fun _ : Fin 1 => m_scaled.coeffs) ⟨c, hc'⟩).val : ℕ) : ZMod Q) =
          flattenPolyVec b ⟨c, hc'⟩ +
            flattenPolyVec (fun _ : Fin 1 => m_scaled.coeffs) ⟨c, hc'⟩ by simp [Nat.cast_add])

private theorem computationallyIndistinguishable_of_closeTo_inv_two_pow
    {X Y : ℕ → PMF (List Bool)}
    (h : ∀ κ, CloseTo (X κ) (Y κ) ((1 / 2 : ℝ≥0) ^ κ : ℝ≥0∞)) :
    ComputationallyIndistinguishable X Y := by
  intro adversary _ degree
  have hneg : Negligible (fun κ => ((1 / 2 : ℝ≥0) ^ κ)) :=
    negligible_geometric (by norm_num : (1 / 2 : ℝ≥0) < 1)
  have hbound : ∀ κ, Game.advantage (distinguishingGame (X κ) (adversary κ))
      (distinguishingGame (Y κ) (adversary κ)) ≤ (1 / 2 : ℝ≥0) ^ κ := fun κ => by
    have hbind : CloseTo ((X κ).bind fun w => ProbComp.eval (adversary κ w))
        ((Y κ).bind fun w => ProbComp.eval (adversary κ w)) ((1 / 2 : ℝ≥0) ^ κ : ℝ≥0∞) :=
      (h κ).bind_left _
    simp only [← PMF.monad_bind_eq_bind, ← distinguishingGame_eq_bind] at hbind
    rw [← NNReal.coe_le_coe, Game.advantage_eq_nndist, coe_nndist]
    exact closeTo_coe_iff_dist_le.mp hbind
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hneg degree)
    (Filter.Eventually.of_forall fun _ => zero_le)
    (Filter.Eventually.of_forall fun κ => mul_le_mul_of_nonneg_left (hbound κ) (by positivity))

private theorem aclsEncodeCtList_eq {d' Q : ℕ} (hq : 0 < Q)
    (expand : ((((ℕ × ℕ) × ℕ) × ℕ) × List (List (List ℕ))) → List Bool)
    (hexpand : ∀ (d k n q : ℕ) (_hq : 0 < q) (A : Matrix (Fin d) (Fin k) (Fin n → ZMod q)),
      expand ((((d, k), n), q),
        List.ofFn fun i => List.ofFn fun j => List.ofFn fun l => (A i j l).val) =
        ModuleSIS.encodeMatrix A)
    (ct : RLWECt d' Q) :
    encPair encBits (encList encNat)
      (expand ((((1, 1), d'), Q), [[List.ofFn fun i : Fin d' => (ct.1.coeffs i).val]]),
       List.ofFn fun i : Fin d' => (ct.2.coeffs i).val) =
      encodeBFVCt ct := by
  let A : Matrix (Fin 1) (Fin 1) (Fin d' → ZMod Q) := Matrix.of fun _ _ => ct.1.coeffs
  have hlist : (List.ofFn fun (_ : Fin 1) => List.ofFn fun (_ : Fin 1) =>
      List.ofFn fun l : Fin d' => (A 0 0 l).val) =
      [[List.ofFn fun i : Fin d' => (ct.1.coeffs i).val]] := by simp [A]
  have hexp := hexpand 1 1 d' Q hq A
  dsimp only [A] at hexp
  rw [show (List.ofFn fun i : Fin 1 => List.ofFn fun j : Fin 1 =>
      List.ofFn fun l : Fin d' => (Matrix.of (fun _ _ => ct.1.coeffs) i j l).val) =
      [[List.ofFn fun i : Fin d' => (ct.1.coeffs i).val]] from hlist] at hexp
  have hb_list : (List.ofFn fun i : Fin d' => (ct.2.coeffs i).val) =
      List.ofFn fun c : Fin (1 * d') =>
        (flattenPolyVec (fun _ : Fin 1 => ct.2.coeffs) c).val := by
    refine List.ext_getElem (by simp) fun c hc _ => ?_
    have hc' : c < d' := by simpa using hc
    have hidx : (⟨c, by simpa using hc'⟩ : Fin (1 * d')) = finProdFinEquiv (0, ⟨c, hc'⟩) := by
      ext; simp [finProdFinEquiv]
    simp only [List.getElem_ofFn, hidx, flattenPolyVec_apply]
  rw [hexp, hb_list]; rfl

private noncomputable def aclsApproxKeySample (m d' Q ℓ : ℕ → ℕ)
    (expand : ((((ℕ × ℕ) × ℕ) × ℕ) × List (List (List ℕ))) → List Bool)
    (κ : ℕ) : ProbComp (List Bool) :=
  let w := (Q κ).size + (κ + 1 + m κ + ℓ κ + d' κ)
  (fun raw : List (List (List (List ℕ))) =>
    encList encBits (raw.map fun kskList =>
      encList encBits (kskList.map fun pairList =>
        encPair encBits (encList encNat)
          (expand ((((1, 1), d' κ), Q κ), [[pairList.getD 0 []]]), pairList.getD 1 [])))) <$>
    OracleComp.replicate (m κ) (OracleComp.replicate (ℓ κ)
      (OracleComp.replicate 2 (OracleComp.replicate (d' κ) (ProbComp.sampleModNat w (Q κ)))))

private theorem aclsApproxKeySample_ppt (m d' Q ℓ : ℕ → ℕ)
    (expand : ((((ℕ × ℕ) × ℕ) × ℕ) × List (List (List ℕ))) → List Bool)
    (hexp_pt : ComputableInPolyTime expand
      (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encNat)
        (encList (encList (encList encNat)))) encBits)
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (hd'_pt : ComputableInPolyTime d' encUnary encUnary)
    (hℓ_pt : ComputableInPolyTime ℓ encUnary encUnary)
    (hQ_pt : ComputableInPolyTime Q encUnary encNat) :
    IsPPTOn encUnary encBits (aclsApproxKeySample m d' Q ℓ expand) := by
  open ComputableInPolyTime in
  have hwidth_pt : ComputableInPolyTime (fun κ => (Q κ).size + (κ + 1 + m κ + ℓ κ + d' κ))
      encUnary encUnary := by fun_prop
  have hraw_ppt : IsPPTOn encUnary (encList (encList (encList (encList encNat))))
      (fun κ => OracleComp.replicate (m κ) (OracleComp.replicate (ℓ κ)
        (OracleComp.replicate 2 (OracleComp.replicate (d' κ)
          (ProbComp.sampleModNat ((Q κ).size + (κ + 1 + m κ + ℓ κ + d' κ)) (Q κ)))))) :=
    (((isPPTOn_sampleModNat hwidth_pt hQ_pt).replicate hd'_pt).replicate
      (by fun_prop)).replicate hℓ_pt |>.replicate hm_pt
  let encPairL := encList (encList encNat)
  let encKsk := encList encPairL
  have hexp_pair : ComputableInPolyTime
      (fun p : ℕ × List (List ℕ) => encPair encBits (encList encNat)
        (expand ((((1, 1), d' p.1), Q p.1), [[p.2.getD 0 []]]), p.2.getD 1 []))
      (encPair encUnary encPairL) encBits :=
    ((hexp_pt.comp (by fun_prop)).prod (by fun_prop)).of_enc_eq fun _ => rfl
  have henc_ksk : ComputableInPolyTime
      (fun p : (ℕ × List (List (List (List ℕ)))) × List (List (List ℕ)) =>
        encList encBits (p.2.map fun pairList => encPair encBits (encList encNat)
          (expand ((((1, 1), d' p.1.1), Q p.1.1), [[pairList.getD 0 []]]),
            pairList.getD 1 [])))
      (encPair (encPair encUnary (encList encKsk)) encKsk) encBits := by
    have hproj : ComputableInPolyTime
        (fun p : ((ℕ × List (List (List (List ℕ)))) × List (List (List ℕ))) × List (List ℕ) =>
          (p.1.1.1, p.2))
        (encPair (encPair (encPair encUnary (encList encKsk)) encKsk) encPairL)
        (encPair encUnary encPairL) := by fun_prop
    exact (mapWithInput (snd (encPair encUnary (encList encKsk)) encKsk)
      (hexp_pair.comp hproj)).of_enc_eq fun _ => rfl
  exact hraw_ppt.map_with
    ((mapWithInput (snd encUnary (encList encKsk)) henc_ksk).of_enc_eq fun _ => rfl)

private theorem aclsApproxKeySample_closeTo (m m' Q ℓ : ℕ → ℕ) [∀ κ, NeZero (Q κ)]
    (expand : ((((ℕ × ℕ) × ℕ) × ℕ) × List (List (List ℕ))) → List Bool)
    (hexp_eq : ∀ (d k n q : ℕ) (_hq : 0 < q) (A : Matrix (Fin d) (Fin k) (Fin n → ZMod q)),
      expand ((((d, k), n), q),
        List.ofFn fun i => List.ofFn fun j => List.ofFn fun l => (A i j l).val) =
        ModuleSIS.encodeMatrix A) (κ : ℕ) :
    CloseTo
      ((PMF.uniformOfFintype (ACLSExpandKey (m κ) (m' κ) (Q κ) (ℓ κ))).map encodeACLSExpandKey)
      (ProbComp.eval (aclsApproxKeySample m (fun κ => 2 ^ m' κ) Q ℓ expand κ))
      ((1 / 2 : ℝ≥0) ^ κ : ℝ≥0∞) := by
  have hq_pos : 0 < Q κ := NeZero.pos (Q κ)
  let w := (Q κ).size + (κ + 1 + m κ + ℓ κ + 2 ^ m' κ)
  let rawLaw : PMF (Fin (m κ) → Fin (ℓ κ) → Fin 2 → Fin (2 ^ m' κ) → ZMod (Q κ)) :=
    PMF.pi fun _ => PMF.pi fun _ => PMF.pi fun _ => PMF.pi fun _ =>
      (ProbComp.eval (ProbComp.sampleModNat w (Q κ))).map (Nat.cast : ℕ → ZMod (Q κ))
  let rawToKey : (Fin (m κ) → Fin (ℓ κ) → Fin 2 → Fin (2 ^ m' κ) → ZMod (Q κ)) ≃
      ACLSExpandKey (m κ) (m' κ) (Q κ) (ℓ κ) :=
    { toFun := fun f r j => (Negacyclic.ofCoeffs (f r j 0), Negacyclic.ofCoeffs (f r j 1))
      invFun := fun ksks r j c i => if c = 0 then (ksks r j).1.coeffs i else (ksks r j).2.coeffs i
      left_inv := fun f => by funext r j c i; fin_cases c <;> rfl
      right_inv := fun ksks => by funext r j; ext i <;> rfl }
  have hclose_pi : CloseTo
      (PMF.uniformOfFintype (Fin (m κ) → Fin (ℓ κ) → Fin 2 → Fin (2 ^ m' κ) → ZMod (Q κ)))
      rawLaw
      ((m κ : ℝ≥0∞) * (ℓ κ : ℝ≥0∞) * 2 * (2 ^ m' κ : ℝ≥0∞) * (Q κ : ℝ≥0∞) / 2 ^ w) := by
    have h := ((((closeTo_uniform_sampleModNat w (Q κ)).iid (2 ^ m' κ)).iid 2).iid (ℓ κ)).iid (m κ)
    simp only [PMF.iid_eq_pi, PMF.pi_uniformOfFintype] at h
    simpa only [mul_div_assoc, mul_assoc, Nat.cast_ofNat, Nat.cast_pow] using h
  have heval_raw : ProbComp.eval (aclsApproxKeySample m (fun κ => 2 ^ m' κ) Q ℓ expand κ) =
      rawLaw.map (encodeACLSExpandKey ∘ rawToKey) := by
    have hmod_res : ProbComp.eval (ProbComp.sampleModNat w (Q κ)) =
        (ProbComp.eval ((Nat.cast : ℕ → ZMod (Q κ)) <$>
          ProbComp.sampleModNat w (Q κ))).map ZMod.val := by
      rw [ProbComp.eval_map, ProbComp.eval_sampleModNat, PMF.map_comp, PMF.map_comp]
      congr 1 with i : 1; simp only [Function.comp_apply, ZMod.val_natCast, Nat.mod_mod]
    have hrep := ProbComp.eval_replicateFin_map (ProbComp.eval_replicateFin_map
      (ProbComp.eval_replicateFin_map (ProbComp.eval_replicateFin_map hmod_res (2 ^ m' κ)) 2)
      (ℓ κ)) (m κ)
    simp only [ProbComp.eval_replicateFin, ProbComp.eval_map] at hrep
    rw [aclsApproxKeySample, ProbComp.eval_map, hrep, PMF.map_comp]
    congr 1 with f : 1
    dsimp only [Function.comp_def, encodeACLSExpandKey, encodeBFVKsk]
    congr 1; simp only [List.map_ofFn]
    refine congrArg List.ofFn (funext fun r => congrArg (encList encBits) ?_)
    rw [List.map_ofFn]
    refine congrArg List.ofFn (funext fun j => ?_)
    simp only [Function.comp_def, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide, ↓reduceDIte, Option.getD_some]
    exact aclsEncodeCtList_eq hq_pos expand hexp_eq (rawToKey f r j)
  have hclose_enc : CloseTo
      ((PMF.uniformOfFintype (ACLSExpandKey (m κ) (m' κ) (Q κ) (ℓ κ))).map encodeACLSExpandKey)
      (ProbComp.eval (aclsApproxKeySample m (fun κ => 2 ^ m' κ) Q ℓ expand κ))
      ((m κ : ℝ≥0∞) * (ℓ κ : ℝ≥0∞) * 2 * (2 ^ m' κ : ℝ≥0∞) * (Q κ : ℝ≥0∞) / 2 ^ w) := by
    have h1 := hclose_pi.map (encodeACLSExpandKey ∘ rawToKey)
    rw [← PMF.map_comp, PMF.uniformOfFintype_map_equiv rawToKey] at h1
    rwa [heval_raw]
  refine hclose_enc.mono ?_
  have hnat_le : m κ * ℓ κ * 2 * 2 ^ m' κ * Q κ ≤
      2 ^ (1 + m κ + ℓ κ + 2 ^ m' κ) * 2 ^ (Q κ).size := by
    have hm_le := (Nat.lt_pow_self (by norm_num : 1 < 2) (n := m κ)).le
    have hl_le := (Nat.lt_pow_self (by norm_num : 1 < 2) (n := ℓ κ)).le
    have hd_le := (Nat.lt_pow_self (by norm_num : 1 < 2) (n := 2 ^ m' κ)).le
    have hq_le := (Nat.lt_size_self (Q κ)).le
    calc m κ * ℓ κ * 2 * 2 ^ m' κ * Q κ = 2 ^ 1 * (m κ * ℓ κ * 2 ^ m' κ) * Q κ := by ring
      _ ≤ 2 ^ 1 * (2 ^ m κ * 2 ^ ℓ κ * 2 ^ (2 ^ m' κ)) * 2 ^ (Q κ).size := by gcongr
      _ = 2 ^ (1 + m κ + ℓ κ + 2 ^ m' κ) * 2 ^ (Q κ).size := by
          rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
  have hnum_le : (m κ : ℝ≥0∞) * (ℓ κ : ℝ≥0∞) * 2 * (2 ^ m' κ : ℝ≥0∞) * (Q κ : ℝ≥0∞) ≤
      2 ^ (1 + m κ + ℓ κ + 2 ^ m' κ) * 2 ^ (Q κ).size := by exact_mod_cast hnat_le
  calc (m κ : ℝ≥0∞) * (ℓ κ : ℝ≥0∞) * 2 * (2 ^ m' κ : ℝ≥0∞) * (Q κ : ℝ≥0∞) / 2 ^ w
      ≤ (2 ^ (1 + m κ + ℓ κ + 2 ^ m' κ) * 2 ^ (Q κ).size) /
          (2 ^ (1 + m κ + ℓ κ + 2 ^ m' κ) * 2 ^ (Q κ).size * 2 ^ κ) :=
        ENNReal.div_le_div hnum_le
          (le_of_eq (by dsimp only [w]; rw [← pow_add, ← pow_add]; ring_nf))
    _ = ((2 ^ (1 + m κ + ℓ κ + 2 ^ m' κ) * 2 ^ (Q κ).size) * 1) /
          ((2 ^ (1 + m κ + ℓ κ + 2 ^ m' κ) * 2 ^ (Q κ).size) * 2 ^ κ) := by rw [mul_one, mul_assoc]
    _ = ((1 / 2 : ℝ≥0) ^ κ : ℝ≥0∞) := by
        rw [ENNReal.mul_div_mul_left _ _ (by positivity) (by finiteness)]
        simp [one_div, ENNReal.inv_pow]

private theorem aclsUniformEncode_eq {m m' Q ℓ : ℕ} [NeZero Q]
    (m_scaled : Negacyclic (ZMod Q) (2 ^ m')) (ksks : ACLSExpandKey m m' Q ℓ) :
    (PMF.uniformOfFintype (RLWECt (2 ^ m') Q)).map (fun ct => encodeACLSExpandPair ct ksks) =
      PMF.map (fun w => encPair encBits encBits
          (bfvShiftWord Q (aclsScaledCoeffs m_scaled) w, encodeACLSExpandKey ksks))
        (PMF.map ModuleLWE.encodeSample (PMF.uniformOfFintype
          (Matrix (Fin 1) (Fin 1) (Fin (2 ^ m') → ZMod Q) ×
            (Fin 1 → Fin (2 ^ m') → ZMod Q)))) := by
  rw [← uniform_map_bfvShiftCt m_scaled, PMF.map_comp, PMF.map_comp]
  congr 1 with p : 1
  dsimp only [Function.comp_def, encodeACLSExpandPair, encodeACLSExpandAndSample]
  rw [bfvShiftWord_aclsScaledCoeffs]; rfl

/-- **Asymptotic indistinguishability of `(ct_s, ksks)` from uniform** under rank-1
`DecisionModuleLWEWith` and `ACLSExpandCircularSecure` (for the `m` Galois keys
`{2^{m'}/2^r + 1}`). -/
theorem aclsExpand_keys_indistinguishable_of_lweWith
    (m m' Q b ℓ : ℕ → ℕ) (hm : ∀ κ, m κ ≤ m' κ) [∀ κ, NeZero (Q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m' κ) → ZMod (Q κ)))
    (m_scaled : (κ : ℕ) → Negacyclic (ZMod (Q κ)) (2 ^ m' κ))
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (hd'_pt : ComputableInPolyTime (fun κ => 2 ^ m' κ) encUnary encUnary)
    (hℓ_pt : ComputableInPolyTime ℓ encUnary encUnary)
    (hQ_pt : ComputableInPolyTime Q encUnary encNat)
    (hms_pt : ComputableInPolyTime (fun κ => aclsScaledCoeffs (m_scaled κ))
      encUnary (encList encNat))
    (hlwe : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) (fun κ => 2 ^ m' κ) Q secret error)
    (hcirc : ACLSExpandCircularSecure m m' Q b ℓ hm secret error) :
    ComputationallyIndistinguishable
      (aclsExpandRealEnsemble m m' Q b ℓ hm secret error m_scaled)
      (aclsExpandUniformEnsemble m m' Q ℓ) := by
  let midSampleEnsemble : ℕ → PMF (List Bool) := fun κ =>
    (PMF.uniformOfFintype (ACLSExpandKey (m κ) (m' κ) (Q κ) (ℓ κ))).bind fun ksks =>
      ((ModuleLWE.sampleLaw (secret κ) (error κ)).map fun p =>
        encodeACLSExpandAndSample ksks (ModuleLWE.encodeSample (bfvShiftSample (m_scaled κ) p)))
  have hshift_word : ComputableInPolyTime
      (fun p : ℕ × List Bool => bfvShiftWord (Q p.1) (aclsScaledCoeffs (m_scaled p.1)) p.2)
      (encPair encUnary encBits) encBits := by
    open ComputableInPolyTime in
    unfold bfvShiftWord
    let encIn := encPair encUnary encBits
    let dec := Decoder.pair Decoder.bits (Decoder.list Decoder.nat)
    have hdec := dec.computableInPolyTime.comp (snd encUnary encBits)
    have hshiftEntry : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × ℕ =>
          ((dec.decode p.1.2).2.getD p.2 0 + (aclsScaledCoeffs (m_scaled p.1.1)).getD p.2 0) %
            Q p.1.1) (encPair encIn encUnary) encNat :=
      binary_mod' (binary_add'
        (listGetDWithInput (((snd encBits (encList encNat)).comp hdec).comp (fst encIn encUnary))
          (snd encIn encUnary) 0)
        (listGetDWithInput ((hms_pt.comp (fst encUnary encBits)).comp (fst encIn encUnary))
          (snd encIn encUnary) 0))
        ((hQ_pt.comp (fst encUnary encBits)).comp (fst encIn encUnary))
    exact (((fst encBits (encList encNat)).comp hdec).prod
      (mapWithInput (range.comp ((length_list encNat).comp
        ((snd encBits (encList encNat)).comp hdec))) hshiftEntry)).of_enc_eq fun _ => rfl
  let postShift : ℕ → List Bool → List Bool := fun κ word =>
    let pair := (Decoder.pair Decoder.bits Decoder.bits).decode word
    encPair encBits encBits
      (bfvShiftWord (Q κ) (aclsScaledCoeffs (m_scaled κ)) pair.1, pair.2)
  have hpostShift : ComputableInPolyTime (fun p : ℕ × List Bool => postShift p.1 p.2)
      (encPair encUnary encBits) encBits := by
    open ComputableInPolyTime in
    have hdec := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime.comp
      (snd encUnary encBits)
    exact ((hshift_word.comp ((fst encUnary encBits).prod ((fst _ _).comp hdec))).prod
      ((snd _ _).comp hdec)).of_enc_eq fun _ => rfl
  have hhop1 : ComputationallyIndistinguishable
      (aclsExpandRealEnsemble m m' Q b ℓ hm secret error m_scaled) midSampleEnsemble := by
    have hmap := hcirc.map (f := postShift) hpostShift
    have hL : (fun κ => (aclsExpandCircularRealEnsemble m m' Q b ℓ hm secret error κ).map
          (postShift κ)) =
        aclsExpandRealEnsemble m m' Q b ℓ hm secret error m_scaled := funext fun κ => by
      unfold aclsExpandCircularRealEnsemble aclsExpandRealEnsemble aclsExpandWithKeyLaw
      simp only [pmf_norm]
      refine congrArg (PMF.bind _) (funext fun z => congrArg (PMF.bind _) (funext fun ksks => ?_))
      rw [← PMF.uniformOfFintype_map_equiv (aclsMatPolyEquiv (2 ^ m' κ) (Q κ)), PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun A =>
        congrArg (PMF.bind _) (funext fun e => congrArg PMF.pure ?_))
      simp only [postShift, encodeACLSExpandAndSample, encodeACLSExpandPair, Decoder.decode_enc,
        bfvShiftWord_aclsScaledCoeffs]
      refine congrArg (encPair encBits encBits) (Prod.ext ?_ rfl)
      refine congrArg ModuleLWE.encodeSample (congrArg (bfvPairToCtEquiv _ _).symm ?_)
      simp only [aclsMatPolyEquiv_apply, bfvShiftCt, bfvPairToCtEquiv_apply,
        aclsModuleLWE_sample_eq]
    have hR : (fun κ => (aclsExpandCircularIdealEnsemble m m' Q ℓ secret error κ).map
          (postShift κ)) = midSampleEnsemble := funext fun κ => by
      unfold aclsExpandCircularIdealEnsemble midSampleEnsemble ModuleLWE.sampleLaw
      simp only [pmf_norm]
      refine congrArg (PMF.bind _) (funext fun ksks =>
        congrArg (PMF.bind _) (funext fun z =>
          congrArg (PMF.bind _) (funext fun A =>
            congrArg (PMF.bind _) (funext fun e => congrArg PMF.pure ?_))))
      simp only [postShift, encodeACLSExpandAndSample, Decoder.decode_enc,
        bfvShiftWord_aclsScaledCoeffs]
    rwa [hL, hR] at hmap
  obtain ⟨expand, hexp_pt, hexp_eq⟩ := exists_computableInPolyTime_encodeModuleMatrix
  let approxSampleKey := aclsApproxKeySample m (fun κ => 2 ^ m' κ) Q ℓ expand
  have happrox_ppt := aclsApproxKeySample_ppt m (fun κ => 2 ^ m' κ) Q ℓ expand hexp_pt
    hm_pt hd'_pt hℓ_pt hQ_pt
  have happrox_close := aclsApproxKeySample_closeTo m m' Q ℓ expand hexp_eq
  let procPair : ℕ → List Bool → ProbComp (List Bool) := fun κ word =>
    (fun kskWord => encPair encBits encBits
      (bfvShiftWord (Q κ) (aclsScaledCoeffs (m_scaled κ)) word, kskWord)) <$> approxSampleKey κ
  have hprocPair_ppt : IsPPT encBits procPair := by
    have h_pre := happrox_ppt.preprocess (ComputableInPolyTime.fst encUnary encBits)
    have h_map : ComputableInPolyTime
        (fun pair : (ℕ × List Bool) × List Bool => encPair encBits encBits
          (bfvShiftWord (Q pair.1.1) (aclsScaledCoeffs (m_scaled pair.1.1)) pair.1.2, pair.2))
        (encPair (encPair encUnary encBits) encBits) encBits :=
      ((hshift_word.comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _)).of_enc_eq fun _ => rfl
    exact h_pre.map_with h_map
  have hproc_bind : ∀ (κ : ℕ) (E : PMF (List Bool)),
      (E.bind fun w => ProbComp.eval (procPair κ w)) =
        (ProbComp.eval (approxSampleKey κ)).bind fun kskWord =>
          E.map fun w => encPair encBits encBits
            (bfvShiftWord (Q κ) (aclsScaledCoeffs (m_scaled κ)) w, kskWord) := fun κ E => by
    simp only [procPair, ProbComp.eval_map, PMF.map]
    rw [PMF.bind_comm]; rfl
  have hclose_mid : ∀ κ, CloseTo (midSampleEnsemble κ)
      ((ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) (fun κ => 2 ^ m' κ) Q secret error κ).bind
        fun w => ProbComp.eval (procPair κ w)) ((1 / 2 : ℝ≥0) ^ κ : ℝ≥0∞) := fun κ => by
    have hL : midSampleEnsemble κ =
        ((PMF.uniformOfFintype (ACLSExpandKey (m κ) (m' κ) (Q κ) (ℓ κ))).map
            encodeACLSExpandKey).bind fun kskWord =>
          (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) (fun κ => 2 ^ m' κ) Q
            secret error κ).map fun w =>
              encPair encBits encBits
                (bfvShiftWord (Q κ) (aclsScaledCoeffs (m_scaled κ)) w, kskWord) := by
      unfold midSampleEnsemble ModuleLWE.realEnsemble
      rw [PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun ksks => ?_)
      dsimp only [Function.comp_def]
      rw [PMF.map_comp]; congr 1 with p : 1
      dsimp only [Function.comp_def, encodeACLSExpandAndSample]
      rw [bfvShiftWord_aclsScaledCoeffs]
    rw [hL, hproc_bind]; exact (happrox_close κ).bind_left _
  have hclose_unif : ∀ κ, CloseTo
      ((ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) (fun κ => 2 ^ m' κ) Q κ).bind
        fun w => ProbComp.eval (procPair κ w))
      (aclsExpandUniformEnsemble m m' Q ℓ κ) ((1 / 2 : ℝ≥0) ^ κ : ℝ≥0∞) := fun κ => by
    have hR : aclsExpandUniformEnsemble m m' Q ℓ κ =
        ((PMF.uniformOfFintype (ACLSExpandKey (m κ) (m' κ) (Q κ) (ℓ κ))).map
            encodeACLSExpandKey).bind fun kskWord =>
          (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) (fun κ => 2 ^ m' κ) Q κ).map
            fun w => encPair encBits encBits
              (bfvShiftWord (Q κ) (aclsScaledCoeffs (m_scaled κ)) w, kskWord) := by
      unfold aclsExpandUniformEnsemble aclsExpandUniformLaw ModuleLWE.uniformEnsemble
      dsimp only
      have hswap : ((PMF.uniformOfFintype (RLWECt (2 ^ m' κ) (Q κ) ×
            ACLSExpandKey (m κ) (m' κ) (Q κ) (ℓ κ))).map
            fun x => encodeACLSExpandPair x.1 x.2) =
          (PMF.uniformOfFintype (ACLSExpandKey (m κ) (m' κ) (Q κ) (ℓ κ))).bind fun ksks =>
            (PMF.uniformOfFintype (RLWECt (2 ^ m' κ) (Q κ))).map
              (fun ct => encodeACLSExpandPair ct ksks) := by
        rw [← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
        simp only [PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind]
        exact PMF.bind_comm _ _ _
      rw [hswap, PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun ksks => ?_)
      exact aclsUniformEncode_eq (m_scaled κ) ksks
    rw [hproc_bind, hR]; exact (happrox_close κ).symm.bind_left _
  exact hhop1.trans ((computationallyIndistinguishable_of_closeTo_inv_two_pow hclose_mid).trans
    (((DecisionModuleLWEWith.encoded hlwe).bind hprocPair_ppt).trans
      (computationallyIndistinguishable_of_closeTo_inv_two_pow hclose_unif)))

/-- **Asymptotic indistinguishability of `(ct_s, ksks)` from uniform** under rank-1
`DecisionModuleLWE` (uniform secret and independent polynomial errors) and
`ACLSExpandCircularSecure`. -/
theorem aclsExpand_keys_indistinguishable
    (m m' Q b ℓ : ℕ → ℕ) (hm : ∀ κ, m κ ≤ m' κ) [∀ κ, NeZero (Q κ)]
    (noise : (κ : ℕ) → PMF (Fin (2 ^ m' κ) → ZMod (Q κ)))
    (m_scaled : (κ : ℕ) → Negacyclic (ZMod (Q κ)) (2 ^ m' κ))
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (hd'_pt : ComputableInPolyTime (fun κ => 2 ^ m' κ) encUnary encUnary)
    (hℓ_pt : ComputableInPolyTime ℓ encUnary encUnary)
    (hQ_pt : ComputableInPolyTime Q encUnary encNat)
    (hms_pt : ComputableInPolyTime (fun κ => aclsScaledCoeffs (m_scaled κ))
      encUnary (encList encNat))
    (hlwe : DecisionModuleLWE (fun _ => 1) (fun _ => 1) (fun κ => 2 ^ m' κ) Q noise)
    (hcirc : ACLSExpandCircularSecure m m' Q b ℓ hm
      (fun κ => PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m' κ) → ZMod (Q κ)))
      (fun κ => PMF.pi fun _ : Fin 1 => noise κ)) :
    ComputationallyIndistinguishable
      (aclsExpandRealEnsemble m m' Q b ℓ hm
        (fun κ => PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m' κ) → ZMod (Q κ)))
        (fun κ => PMF.pi fun _ : Fin 1 => noise κ) m_scaled)
      (aclsExpandUniformEnsemble m m' Q ℓ) :=
  aclsExpand_keys_indistinguishable_of_lweWith m m' Q b ℓ hm _ _ m_scaled
    hm_pt hd'_pt hℓ_pt hQ_pt hms_pt
    ((decisionModuleLWE_iff_decisionModuleLWEWith _ _ _ _ _).mp hlwe) hcirc

end ACLSAsymptoticSecurity

/-! ## Section 5: Concrete Non-Vacuity Witness (`m = 2, m' = 3, Q = 257, q = 16`) -/

/-- Concrete secret key `z ∈ Negacyclic (ZMod 257) 8` for the `m = 2 < m' = 3` witness. -/
@[expose] def aclsWitnessZ : Negacyclic (ZMod 257) 8 :=
  Negacyclic.ofCoeffs ![1, 0, -1, 1, 0, 1, 0, -1]

/-- Concrete packed plaintext `s = ![1, 3, 5, 7, 0, 0, 0, 0] ∈ Negacyclic (ZMod 16) 8`
(`d = 4 < d' = 8`, supported on `< 4`). -/
@[expose] def aclsWitnessS : Negacyclic (ZMod 16) 8 :=
  Negacyclic.ofCoeffs ![1, 3, 5, 7, 0, 0, 0, 0]

/-- Concrete ciphertext mask `a_s ∈ Negacyclic (ZMod 257) 8`. -/
@[expose] def aclsWitnessMask : Negacyclic (ZMod 257) 8 :=
  Negacyclic.ofCoeffs ![17, 43, 91, 128, 5, 77, 199, 211]

/-- Concrete initial encryption noise `e_0 ∈ Negacyclic ℤ 8` (`‖e_0‖_∞ ≤ 1`). -/
@[expose] def aclsWitnessE0 : Negacyclic ℤ 8 :=
  Negacyclic.ofCoeffs ![1, 0, -1, 0, 1, 0, -1, 0]

/-- Concrete base-`2^3` KSK masks for `r = 0, 1` (`ℓ = 3`, `257 ≤ 2^9 = 512`). -/
@[expose] def aclsWitnessKskA : Fin 2 → Fin 3 → Negacyclic (ZMod 257) 8 :=
  ![![Negacyclic.ofCoeffs ![3, 11, 19, 27, 35, 43, 51, 59],
      Negacyclic.ofCoeffs ![7, 15, 23, 31, 39, 47, 55, 63],
      Negacyclic.ofCoeffs ![13, 21, 29, 37, 45, 53, 61, 69]],
    ![Negacyclic.ofCoeffs ![2, 10, 18, 26, 34, 42, 50, 58],
      Negacyclic.ofCoeffs ![6, 14, 22, 30, 38, 46, 54, 62],
      Negacyclic.ofCoeffs ![12, 20, 28, 36, 44, 52, 60, 68]]]

/-- Concrete nonzero KSK error polynomials (`‖e_ksk‖_∞ ≤ 1`) for the noisy KSK witness. -/
@[expose] def aclsWitnessEKsk : Fin 2 → Fin 3 → Negacyclic ℤ 8 :=
  ![![Negacyclic.ofCoeffs ![1, 0, 0, -1, 0, 1, 0, 0],
      Negacyclic.ofCoeffs ![0, -1, 0, 0, 1, 0, -1, 0],
      Negacyclic.ofCoeffs ![0, 0, 1, 0, 0, -1, 0, 1]],
    ![Negacyclic.ofCoeffs ![-1, 0, 1, 0, 0, 0, -1, 0],
      Negacyclic.ofCoeffs ![0, 1, 0, -1, 0, 1, 0, 0],
      Negacyclic.ofCoeffs ![1, 0, 0, 0, -1, 0, 0, 1]]]

/-- Concrete `ACLSExpandKey 2 3 257 3` with zero KSK noise (for exact `bfvDecrypt` bound
check at `Q = 257, q = 16`). -/
@[expose] def aclsWitnessKskClean : ACLSExpandKey 2 3 257 3 := fun r j =>
  let hk : Odd (2 ^ 3 / 2 ^ r.val + 1) :=
    odd_two_pow_div_add_one (Nat.lt_of_lt_of_le r.isLt (by decide))
  (aclsWitnessKskA r j, aclsWitnessKskA r j * aclsWitnessZ +
    (2 ^ (j.val * 3) : ZMod 257) • galoisAutomorph (two_pow_ne_zero 3) _ hk aclsWitnessZ)

/-- Concrete `ACLSExpandKey 2 3 257 3` with nonzero KSK noise `‖e_ksk‖_∞ ≤ 1`. -/
@[expose] def aclsWitnessKskNoisy : ACLSExpandKey 2 3 257 3 := fun r j =>
  ((aclsWitnessKskClean r j).1, (aclsWitnessKskClean r j).2 + castPoly (aclsWitnessEKsk r j))

/-- Concrete packed query ciphertext `ct_s` for the `m = 2, m' = 3, Q = 257` witness. -/
@[expose] def aclsWitnessCt : RLWECt 8 257 :=
  (aclsWitnessMask,
    aclsWitnessMask * aclsWitnessZ +
      aclsQueryScale 16 257 2 • castPoly (bfvPlainLift aclsWitnessS) +
      castPoly aclsWitnessE0)

/-- **Non-vacuity witness** at `m = 2` (`d = 4`), `m' = 3` (`d' = 8`, exercising `d < d'`),
`Q = 257` (`Odd 257`, `257 ≡ 1 [MOD 16]`), `q = 16`, `b = 3, ℓ = 3` (`257 ≤ 2^9`):
1. Unpacks `s = ![1, 3, 5, 7, 0, 0, 0, 0]` into `4` BFV constant ciphertexts decrypting to
   `1, 3, 5, 7` (with nonzero `e_0` bounded by `B_0 = 1`, expanded noise `‖ϵ_j‖_∞ ≤ 4`).
2. Verifies `aclsExpand_phase_and_noise_le` with nonzero KSK error (`B_ksk = 1`, bound `580`).
3. Verifies exact `rlweAutomorphKS` call count `2^2 - 1 = 3`. -/
theorem witness_aclsExpand_m2_m3_Q257 :
    let hm : (2 : ℕ) ≤ 3 := by decide
    (2 < 3 ∧ 2 ^ 2 < 2 ^ 3 ∧ Odd 257 ∧ 257 ≡ 1 [MOD 16] ∧ 257 ≤ 2 ^ (3 * 3)) ∧
    ((aclsExpandWithCount hm 3 aclsWitnessKskClean 2 le_rfl aclsWitnessCt).2 = 3 ∧
      (aclsExpandBuild hm 3 aclsWitnessKskClean 2 le_rfl aclsWitnessCt).internalNodes = 3) ∧
    (bfvDecrypt 16 aclsWitnessZ (aclsExpand hm 3 aclsWitnessKskClean aclsWitnessCt 0) =
        algebraMap (ZMod 16) (Negacyclic (ZMod 16) 8) 1 ∧
      bfvDecrypt 16 aclsWitnessZ (aclsExpand hm 3 aclsWitnessKskClean aclsWitnessCt 1) =
        algebraMap (ZMod 16) (Negacyclic (ZMod 16) 8) 3 ∧
      bfvDecrypt 16 aclsWitnessZ (aclsExpand hm 3 aclsWitnessKskClean aclsWitnessCt 2) =
        algebraMap (ZMod 16) (Negacyclic (ZMod 16) 8) 5 ∧
      bfvDecrypt 16 aclsWitnessZ (aclsExpand hm 3 aclsWitnessKskClean aclsWitnessCt 3) =
        algebraMap (ZMod 16) (Negacyclic (ZMod 16) 8) 7) ∧
    (∀ j : Fin 4, ∃ ϵ : Negacyclic ℤ 8,
      rlwePhase aclsWitnessZ (aclsExpand hm 3 aclsWitnessKskNoisy aclsWitnessCt j) =
        (bfvDelta 257 16 : ZMod 257) •
          algebraMap (ZMod 257) (Negacyclic (ZMod 257) 8)
            ((castPoly (q := 257) (bfvPlainLift aclsWitnessS)).coeffs
              (Fin.castLE (by decide) j)) + castPoly ϵ ∧
      ∀ i : Fin 8, |ϵ.coeffs i| ≤ 580) := by
  dsimp only
  let hm : (2 : ℕ) ≤ 3 := by decide
  have hs_supp : ∀ i : Fin 8, 2 ^ 2 ≤ i.val → aclsWitnessS.coeffs i = 0 := fun i hi => by
    fin_cases i <;> first | exact absurd hi (by decide) | decide
  have he0 : ∀ i : Fin 8, |aclsWitnessE0.coeffs i| ≤ (1 : ℕ) := fun i => by
    fin_cases i <;> decide
  have hph : rlwePhase aclsWitnessZ aclsWitnessCt =
      aclsQueryScale 16 257 2 • castPoly (bfvPlainLift aclsWitnessS) + castPoly aclsWitnessE0 := by
    simp only [aclsWitnessCt, rlwePhase]; ring
  have hksk_clean : IsACLSExpandKey hm 3 aclsWitnessZ aclsWitnessKskClean 0 := fun r => by
    refine ⟨fun _ => 0, fun j => ?_, fun _ i => by simp⟩
    simp only [aclsWitnessKskClean, rlwePhase, map_zero, add_zero]; ring
  have hksk_noisy : IsACLSExpandKey hm 3 aclsWitnessZ aclsWitnessKskNoisy 1 := fun r => by
    refine ⟨aclsWitnessEKsk r, fun j => ?_, fun j i => ?_⟩
    · simp only [aclsWitnessKskNoisy, aclsWitnessKskClean, rlwePhase]; ring
    · fin_cases r <;> fin_cases j <;> fin_cases i <;> decide
  have hdec := fun j => aclsExpand_bfv_decrypt_eq (m := 2) (m' := 3) (q := 16) (Q := 257)
    (ℓ := 3) (B_u := 8) (B_ksk := 0) (B_0 := 1) hm (by decide) 3 (by decide) (by decide)
    aclsWitnessZ aclsWitnessKskClean hksk_clean aclsWitnessCt aclsWitnessS aclsWitnessE0 hs_supp
    hph he0 (by decide) j
  obtain ⟨_, _, _, hd0⟩ := hdec 0; obtain ⟨_, _, _, hd1⟩ := hdec 1
  obtain ⟨_, _, _, hd2⟩ := hdec 2; obtain ⟨_, _, _, hd3⟩ := hdec 3
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩,
    aclsExpand_keySwitch_count_eq hm 3 aclsWitnessKskClean aclsWitnessCt,
    ⟨by simpa [aclsWitnessS] using hd0, by simpa [aclsWitnessS] using hd1,
      by simpa [aclsWitnessS] using hd2, by simpa [aclsWitnessS] using hd3⟩, fun j => ?_⟩
  · have hs_cast_supp : ∀ i : Fin 8, 2 ^ 2 ≤ i.val →
        (castPoly (q := 257) (bfvPlainLift aclsWitnessS)).coeffs i = 0 := fun i hi => by
      simp [coeffs_castPoly, coeffs_bfvPlainLift, hs_supp i hi]
    obtain ⟨ϵ, hϵ_ph, hϵ_bd⟩ := aclsExpand_phase_and_noise_le (m := 2) (m' := 3) (q := 16)
      (Q := 257) (ℓ := 3) (B_u := 8) (B_ksk := 1) (B_0 := 1) hm (by decide) 3 (by decide)
      (by decide) aclsWitnessZ aclsWitnessKskNoisy hksk_noisy aclsWitnessCt
      (castPoly (bfvPlainLift aclsWitnessS)) aclsWitnessE0 hs_cast_supp hph he0 j
    exact ⟨ϵ, hϵ_ph, fun i => (hϵ_bd i).trans (by decide)⟩

end PaperLib.InformationTheory.Cryptography.RingLWE
