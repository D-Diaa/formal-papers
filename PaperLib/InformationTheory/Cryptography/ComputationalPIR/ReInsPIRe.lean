/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Crypto.Computational.LWE.Module
public import CslibFrontier.Crypto.Computational.SIS.ModulusSwitch
public import CslibFrontier.Foundations.Algebra.Negacyclic
public import Mathlib.Data.Nat.Log
public import PaperLib.InformationTheory.Cryptography.ComputationalPIR.Basic
public import PaperLib.InformationTheory.Cryptography.ComputationalPIR.Partitioned
public import PaperLib.InformationTheory.Cryptography.ComputationalPIR.PartitionedSecurity
public import PaperLib.InformationTheory.Cryptography.RingLWE.AutomorphismKeySwitch
public import PaperLib.InformationTheory.Cryptography.RingLWE.InspiRING

import CslibFrontier.Computability.Interactive.Security.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Probabilistic.CenteredBinomial
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.SIS.Native
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ReInsPIRe (`t = 1`) Partitioned-DB Single-Server cPIR (Palette Backend)

1D (`t = 1`) multi-table ReInsPIRe single-server cPIR over `Negacyclic (ZMod q) (2 ^ m)` using
InspiRING 2-KSK packing (`RingLWE.InspiRING`), asymmetric `(q_a, q_b)` modulus switching, and
color-partitioned batch cPIR / two-hop adaptive Palette² (`Partitioned`, `PartitionedSecurity`):

1. **Modulus Switching & `Δ`-Rounding** (`ReInsPIReParams`, `reinspireRoundDecode`, `asymModSwitch`,
   `asymModSwitch_phase_error_le`): `B_ms = err(q, q_b) + d * err(q, q_a) * B_s`.
2. **Multi-Table Protocol** (`reinspireLinearQuery`, `reinspireQuery`, `reinspireAnswer`,
   `reinspireDecode`, `reinspire_correct{,_of_dvd}`): shared 2-KSK across `P` tables `N : Fin P → ℕ`
   of width `W`; exact recovery under `2 * p * (N_max * (p - 1) * B_e + B_pack + B_ms) + q % p < q`.
3. **Wire Communication** (`ReInsPIReUploadWire`, `reinspire_communication_bits_eq`): exact upload
   `2*ℓ*2*d*clog 2 q + (∑ c, N c)*clog 2 q_req` and download `⌈P*W/d⌉*d*(clog 2 q_a + clog 2 q_b)`.
4. **`PartitionedCPIR` & Palette / Palette²** (`reinspirePartitionedCPIR`,
   `reinspire_isPartitionedCPIR`, `reinspire_palette_and_palette2_private{,_with}`): strict-PPT
   zero-error 1-scan privacy from rank-1 `DecisionModuleLWE{,With}` + `RLWEAutomorphCircularSecure`.
5. **Non-Vacuity Witness** (`witness_reinspire_d4_p2`): `d=4, P=2, N=![2,3], W=2, p=2, q=65537`,
   `b_dec=6, ℓ=3, q_a=4096, q_b=1024, B_e=B_ksk=B_s=1` (`901` upload / `88` download bits).

## Scope and modeling boundaries

* For odd `q` and `p = 2`, `2 * p * B < q` permits `2 * B = Δ` (colliding at `q = 17, B = 4`); the
  sharp guard is `2 * B_tot < q / p ↔ 2 * p * B_tot + q % p < q` (`2 * p * B_tot < q` if `p ∣ q`).
* `reinspire_communication_bits_eq` measures the CRS online wire (omitting offline masks `a`);
  `reinspireSingleServerCPIR` carries fresh masks `a` to instantiate stateless `PartitionedCPIR`.

## References
* R. Akhavan Mahdavi et al., *InsPIRe*, IEEE S&P 2026, doi:10.1109/SP63933.2026.00061.
* H. Chen et al., *Homomorphic Conversion*, ACNS 2021, doi:10.1007/978-3-030-78372-3_18.
* S. Angel et al., *SealPIR*, IEEE S&P 2018, doi:10.1109/SP.2018.00062.
* Y. Ishai et al., *Batch Codes*, STOC 2004, doi:10.1145/1007352.1007396.
* V. Lyubashevsky et al., *Ring-LWE*, EUROCRYPT 2010, doi:10.1007/978-3-642-13190-5_1.
* Z. Brakerski et al., *BGV*, ACM TOCT 2014, doi:10.1145/2633600.
-/

public section
namespace PaperLib.InformationTheory.Cryptography.ComputationalPIR
open PaperLib.InformationTheory.Cryptography.RingLWE
open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal Matrix

/-! ## Section 1: Parameters, `Δ`-Rounding Decoder & Asymmetric Modulus Switching -/

/-- Parameter bundle for `t = 1` multi-table ReInsPIRe over `Negacyclic (ZMod q) (2 ^ m)`. -/
structure ReInsPIReParams where
  /-- Ring degree exponent `m` (`d = 2 ^ m`, `2 ≤ m`). -/
  m : ℕ
  /-- Odd ciphertext modulus `q`. -/
  q : ℕ
  /-- Plaintext modulus `p` (`2 ≤ p < q`). -/
  p : ℕ
  /-- Base-`2^b_dec` gadget bit-width for InspiRING key-switching. -/
  bDec : ℕ
  /-- Gadget length `ℓ` (`q ≤ 2 ^ (ℓ * b_dec)`). -/
  ℓ : ℕ
  /-- Response modulus-switch modulus `q_a` for `A` (`1 < q_a ≤ q`). -/
  qA : ℕ
  /-- Response modulus-switch modulus `q_b` for `B` (`1 < q_b ≤ q`). -/
  qB : ℕ
  /-- Query wire modulus `q_req` for online upload accounting. -/
  qReq : ℕ
  /-- Number of color partitions `P`. -/
  P : ℕ
  /-- Per-partition table height `N c` (`c : Fin P`). -/
  N : Fin P → ℕ
  /-- Number of `ZMod p` symbols per record. -/
  W : ℕ
namespace ReInsPIReParams
/-- Negacyclic ring degree `d = 2 ^ m`. -/
abbrev d (prm : ReInsPIReParams) : ℕ := 2 ^ prm.m
/-- Plaintext scaling factor `Δ = ⌊q / p⌋`. -/
@[expose] def delta (prm : ReInsPIReParams) : ℕ := prm.q / prm.p
/-- Number of packed RLWE response ciphertexts `⌈(P * W) / d⌉ = (P * W + d - 1) / d`. -/
@[expose] def numBlocks (prm : ReInsPIReParams) : ℕ := (prm.P * prm.W + prm.d - 1) / prm.d
/-- Total rows `∑ c, N c` across all `P` color partitions (exact 1-scan DB work). -/
@[expose] def totalRows (prm : ReInsPIReParams) : ℕ := ∑ c : Fin prm.P, prm.N c
/-- Maximum partition height `max_c N c`. -/
@[expose] def maxHeight (prm : ReInsPIReParams) : ℕ := Finset.univ.sup prm.N
/-- Well-formedness side conditions for `ReInsPIReParams`. -/
@[expose] def Valid (prm : ReInsPIReParams) : Prop :=
  2 ≤ prm.m ∧ Odd prm.q ∧ 2 ≤ prm.p ∧ prm.p < prm.q ∧ prm.q ≤ 2 ^ (prm.ℓ * prm.bDec) ∧
    1 < prm.qA ∧ prm.qA ≤ prm.q ∧ 1 < prm.qB ∧ prm.qB ≤ prm.q
theorem Valid.neZero_q {prm : ReInsPIReParams} (h : prm.Valid) : NeZero prm.q :=
  ⟨by rcases h with ⟨_, ⟨k, hk⟩, _⟩; omega⟩
theorem Valid.neZero_p {prm : ReInsPIReParams} (h : prm.Valid) : NeZero prm.p :=
  ⟨by rcases h with ⟨_, _, hp, _⟩; omega⟩
theorem Valid.qAPos {prm : ReInsPIReParams} (h : prm.Valid) : 0 < prm.qA := by
  rcases h with ⟨_, _, _, _, _, hqa, _⟩; omega
theorem Valid.qBPos {prm : ReInsPIReParams} (h : prm.Valid) : 0 < prm.qB := by
  rcases h with ⟨_, _, _, _, _, _, _, hqb, _⟩; omega
theorem height_le_maxHeight (prm : ReInsPIReParams) (c : Fin prm.P) : prm.N c ≤ prm.maxHeight :=
  Finset.le_sup (f := prm.N) (Finset.mem_univ c)
end ReInsPIReParams
/-- Sharp nearest-multiple-of-`Δ` decoder from `ZMod q` to `ZMod p` for `Δ = q / p`. -/
@[expose] def reinspireRoundDecode (q p : ℕ) (x : ZMod q) : ZMod p :=
  let Δ := q / p; let y := x.val
  if 2 * (q - y) < Δ then 0 else ((((2 * y + Δ) / (2 * Δ)) % p : ℕ) : ZMod p)
/-- Equivalence `2 * B < q / p ↔ 2 * p * B + q % p < q` for `0 < p`. -/
theorem two_mul_lt_div_iff {q p B : ℕ} (hp : 0 < p) : 2 * B < q / p ↔ 2 * p * B + q % p < q := by
  have hdiv := Nat.div_add_mod q p; have hcomm : 2 * p * B = p * (2 * B) := by ring
  exact ⟨fun h => by have := Nat.mul_lt_mul_of_pos_left h hp; omega,
    fun h => Nat.lt_of_mul_lt_mul_left (by omega : p * (2 * B) < p * (q / p))⟩
/-- **Exact `Δ`-rounding recovery**: recovers `m : ZMod p` from `m.val * (q / p) + e (mod q)`
whenever `2 * p * e.natAbs + q % p < q` (equivalently `2 * |e| < q / p`). -/
theorem reinspireRoundDecode_eq {q p : ℕ} [NeZero q] [NeZero p] (hp : 2 ≤ p)
    (m : ZMod p) (e : ℤ) (he : 2 * p * e.natAbs + q % p < q) :
    reinspireRoundDecode q p (((m.val : ℤ) * (q / p : ℕ) + e : ℤ) : ZMod q) = m := by
  set Δ : ℕ := q / p; have hdiv : p * Δ + q % p = q := Nat.div_add_mod q p
  have he_lt : 2 * e.natAbs < Δ := (two_mul_lt_div_iff (by omega)).mpr he
  have he_z : 2 * |e| < (Δ : ℤ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Int.natCast_natAbs] using Int.ofNat_lt.mpr he_lt
  have hlo_e : -(Δ : ℤ) < 2 * e := by linarith [neg_abs_le e]
  have hhi_e : 2 * e < (Δ : ℤ) := by linarith [le_abs_self e]
  have hq_ge : 2 * Δ ≤ q := by have := Nat.mul_le_mul_right Δ hp; omega
  have hm_lt : m.val < p := ZMod.val_lt m
  have hval_of (z : ℤ) (h0 : 0 ≤ z) (hq : z < (q : ℕ)) : (((z : ZMod q).val : ℕ) : ℤ) = z := by
    rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 hq]
  set x : ℤ := (m.val : ℤ) * (Δ : ℤ) + e
  unfold reinspireRoundDecode; dsimp only
  change (if 2 * (q - (x : ZMod q).val) < Δ then 0
    else ((((2 * (x : ZMod q).val + Δ) / (2 * Δ)) % p : ℕ) : ZMod p)) = m
  by_cases hneg0 : m.val = 0 ∧ e < 0
  · rcases hneg0 with ⟨hm0, he0⟩
    have hval : (((x : ZMod q).val : ℕ) : ℤ) = e + (q : ℤ) := by
      have h := hval_of (e + (q : ℤ)) (by omega) (by omega)
      rw [ZMod.val_intCast, Int.add_emod_right, ← ZMod.val_intCast] at h; simpa [x, hm0] using h
    rw [ite_eq_left (by omega)]; exact ((ZMod.val_eq_zero m).mp hm0).symm
  · have hx0 : 0 ≤ x := by
      by_cases hm0 : m.val = 0
      · have : 0 ≤ e := not_lt.mp fun h => hneg0 ⟨hm0, h⟩; simp [x, hm0, this]
      · have : (1 : ℤ) ≤ m.val := Int.ofNat_le.mpr (Nat.pos_of_ne_zero hm0); nlinarith
    have hqx : (Δ : ℤ) < 2 * ((q : ℤ) - x) := by
      have hprod : ((m.val + 1 : ℕ) : ℤ) * Δ ≤ (p : ℤ) * Δ := by
        exact_mod_cast Nat.mul_le_mul_right Δ hm_lt
      have hdiv_z : (p : ℤ) * Δ + (q % p : ℕ) = q := by exact_mod_cast hdiv
      push_cast at hprod; linarith [Int.natCast_nonneg (q % p)]
    have hval : (((x : ZMod q).val : ℕ) : ℤ) = x := hval_of x hx0 (by omega)
    rw [ite_eq_right (by omega)]; have h2Δ : 0 < 2 * Δ := by omega
    have hlo : m.val * (2 * Δ) ≤ 2 * (x : ZMod q).val + Δ := by zify; linarith
    have hhi : 2 * (x : ZMod q).val + Δ < (m.val + 1) * (2 * Δ) := by zify; linarith
    rw [le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul h2Δ).mpr hhi))
      ((Nat.le_div_iff_mul_le h2Δ).mpr hlo), Nat.mod_eq_of_lt hm_lt, ZMod.natCast_zmod_val]

/-- Asymmetrically modulus-switched RLWE ciphertext `(A', B') ∈ R_{q_a} × R_{q_b}`. -/
abbrev AsymRLWECt (d q_a q_b : ℕ) : Type := Negacyclic (ZMod q_a) d × Negacyclic (ZMod q_b) d
/-- Coefficientwise nearest-integer modulus switch on `Negacyclic`. -/
@[expose] def polyModSwitch {d q : ℕ} (q' : ℕ) (p : Negacyclic (ZMod q) d) :
    Negacyclic (ZMod q') d := Negacyclic.ofCoeffs fun i => ZMod.modulusSwitch q' (p.coeffs i)
/-- **Asymmetric RLWE modulus switch (`asymModSwitch q_a q_b`)**. -/
@[expose] def asymModSwitch {d q : ℕ} (q_a q_b : ℕ) (ct : RLWECt d q) : AsymRLWECt d q_a q_b :=
  (polyModSwitch q_a ct.1, polyModSwitch q_b ct.2)
/-- Rescale an `AsymRLWECt d q_a q_b` back to `RLWECt d q` via `ZMod.modulusSwitch q`. -/
@[expose] def asymModRescale {d q_a q_b : ℕ} (q : ℕ) (ct : AsymRLWECt d q_a q_b) : RLWECt d q :=
  (polyModSwitch q ct.1, polyModSwitch q ct.2)
/-- Symmetric specialization: `asymModSwitch q' q'` agrees with rank-1 `moduleLWEModulusSwitch`. -/
theorem asymModSwitch_eq_moduleLWEModulusSwitch {d q : ℕ} (q' : ℕ) (ct : RLWECt d q) :
    let mct : ModuleLWECiphertext 1 d q := (fun _ => ct.1.coeffs, ct.2.coeffs)
    (asymModSwitch q' q' ct).1.coeffs = (moduleLWEModulusSwitch q' mct).1 0 ∧
      (asymModSwitch q' q' ct).2.coeffs = (moduleLWEModulusSwitch q' mct).2 := ⟨rfl, rfl⟩
/-- Per-coefficient integer rounding error bound of `ZMod q → ZMod q' → ZMod q`. -/
@[expose] def asymModSwitchCoordErr (q q' : ℕ) : ℕ := if q' = q then 0 else (q + q') / (2 * q')
/-- Explicit `ℓ_∞` phase error bound `B_ms = err(q, q_b) + d * err(q, q_a) * B_s`. -/
@[expose] def asymModSwitchNoiseBound (q q_a q_b d B_s : ℕ) : ℕ :=
  asymModSwitchCoordErr q q_b + d * asymModSwitchCoordErr q q_a * B_s
@[simp] theorem asymModSwitchNoiseBound_self (q d B_s : ℕ) :
    asymModSwitchNoiseBound q q q d B_s = 0 := by
  simp [asymModSwitchNoiseBound, asymModSwitchCoordErr]
private theorem round_trip_modulusSwitch_err {q q' : ℕ} (hq : 0 < q) (hq' : 0 < q') (x : ZMod q) :
    let u : ℤ := x.valMinAbs
    let uHat : ℤ := round ((q : ℚ) / q' * (round ((q' : ℚ) / q * u) : ℤ))
    ZMod.modulusSwitch q (ZMod.modulusSwitch q' x) = (uHat : ZMod q) ∧
      |(uHat : ℚ) - (u : ℚ)| ≤ (q + q' : ℚ) / (2 * q') ∧
      |uHat - u| ≤ (asymModSwitchCoordErr q q' : ℤ) := by
  dsimp only; have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hq'0 : (q' : ℚ) ≠ 0 := by exact_mod_cast hq'.ne'
  set u : ℤ := x.valMinAbs; set u' : ℤ := round ((q' : ℚ) / q * u)
  set uHat : ℤ := round ((q : ℚ) / q' * u')
  have hrat : |(uHat : ℚ) - (u : ℚ)| ≤ (q + q' : ℚ) / (2 * q') := by
    have h1 : |(uHat : ℚ) - (q : ℚ) / q' * u'| ≤ 1 / 2 :=
      abs_sub_comm ((q : ℚ) / q' * u') (uHat : ℚ) ▸ abs_sub_round ((q : ℚ) / q' * u')
    have h2 : |(u' : ℚ) - (q' : ℚ) / q * u| ≤ 1 / 2 :=
      abs_sub_comm ((q' : ℚ) / q * u) (u' : ℚ) ▸ abs_sub_round ((q' : ℚ) / q * u)
    have hrnn : (0 : ℚ) ≤ (q : ℚ) / q' := by positivity
    calc |(uHat : ℚ) - (u : ℚ)|
        = |((uHat : ℚ) - (q : ℚ) / q' * u') + (q : ℚ) / q' * ((u' : ℚ) - (q' : ℚ) / q * u)| := by
          congr 1; field_simp; ring
      _ ≤ |(uHat : ℚ) - (q : ℚ) / q' * u'| + (q : ℚ) / q' * |(u' : ℚ) - (q' : ℚ) / q * u| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hrnn])
      _ ≤ 1 / 2 + (q : ℚ) / q' * (1 / 2) := add_le_add h1 (mul_le_mul_of_nonneg_left h2 hrnn)
      _ = (q + q' : ℚ) / (2 * q') := by field_simp; ring
  refine ⟨ZMod.modulusSwitch_intCast hq'.ne' u', hrat, ?_⟩
  unfold asymModSwitchCoordErr; split_ifs with heq
  · have hu' : u' = u := by dsimp [u']; rw [heq, div_self hq0, one_mul, round_intCast]
    have huH : uHat = u := by dsimp [uHat]; rw [heq, div_self hq0, one_mul, hu', round_intCast]
    simp [huH]
  · have hnat : ((uHat - u).natAbs : ℚ) ≤ ((q + q' : ℕ) : ℚ) / ((2 * q' : ℕ) : ℚ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub]
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hrat
    have hmul : (uHat - u).natAbs * (2 * q') ≤ q + q' := by
      exact_mod_cast (le_div_iff₀ (show (0 : ℚ) < ((2 * q' : ℕ) : ℚ) by positivity)).mp hnat
    simpa only [Int.natCast_natAbs] using
      Int.ofNat_le.mpr ((Nat.le_div_iff_mul_le (by omega)).mpr hmul)
/-- Exact integer phase-error polynomial `e_ms` from asymmetric `(q_a, q_b)` switch + rescale. -/
@[expose] def asymModSwitchPhaseError {d q : ℕ} (q_a q_b : ℕ)
    (s_int : Negacyclic ℤ d) (ct : RLWECt d q) : Negacyclic ℤ d :=
  let δ (q' : ℕ) (p : Negacyclic (ZMod q) d) : Negacyclic ℤ d := Negacyclic.ofCoeffs fun i =>
    round ((q : ℚ) / q' * (round ((q' : ℚ) / q * (p.coeffs i).valMinAbs) : ℤ)) -
      (p.coeffs i).valMinAbs
  δ q_b ct.2 - δ q_a ct.1 * s_int
/-- **Asymmetric `(q_a, q_b)` modulus-switch phase identity & `ℓ_∞` rounding error bound
(`asymModSwitch_phase_error_le`)**: gives both `asymModSwitchNoiseBound` and the rational bound
`(q + q_b)/(2 q_b) + d * B_s * (q + q_a)/(2 q_a)`. -/
theorem asymModSwitch_phase_error_le {d q q_a q_b B_s : ℕ}
    (hq : 0 < q) (hqa : 0 < q_a) (hqb : 0 < q_b)
    (s_int : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s_int.coeffs i| ≤ B_s) (ct : RLWECt d q) :
    let e_ms := asymModSwitchPhaseError q_a q_b s_int ct
    rlwePhase (castPoly (q := q) s_int) (asymModRescale q (asymModSwitch q_a q_b ct)) =
      rlwePhase (castPoly (q := q) s_int) ct + castPoly e_ms ∧
    (∀ i : Fin d, |e_ms.coeffs i| ≤ asymModSwitchNoiseBound q q_a q_b d B_s) ∧
    (∀ i : Fin d, |(e_ms.coeffs i : ℚ)| ≤
      (q + q_b : ℚ) / (2 * q_b) + (d * B_s : ℚ) * ((q + q_a : ℚ) / (2 * q_a))) := by
  dsimp only
  let δ (q' : ℕ) (p : Negacyclic (ZMod q) d) : Negacyclic ℤ d := Negacyclic.ofCoeffs fun i =>
    round ((q : ℚ) / q' * (round ((q' : ℚ) / q * (p.coeffs i).valMinAbs) : ℤ)) -
      (p.coeffs i).valMinAbs
  have hpoly (q' : ℕ) (hq' : 0 < q') (p : Negacyclic (ZMod q) d) :
      polyModSwitch q (polyModSwitch q' p) = p + castPoly (δ q' p) := by
    ext i; simp only [polyModSwitch, Negacyclic.coeffs_ofCoeffs, Negacyclic.coeffs_add,
      Pi.add_apply, coeffs_castPoly, δ, Int.cast_sub, ZMod.coe_valMinAbs, add_sub_cancel]
    exact (round_trip_modulusSwitch_err hq hq' (p.coeffs i)).1
  have hδ_int (q' : ℕ) (hq' : 0 < q') (p : Negacyclic (ZMod q) d) (i) :
      |(δ q' p).coeffs i| ≤ (asymModSwitchCoordErr q q' : ℤ) :=
    (round_trip_modulusSwitch_err hq hq' (p.coeffs i)).2.2
  have hδ_rat (q' : ℕ) (hq' : 0 < q') (p : Negacyclic (ZMod q) d) (i) :
      |((δ q' p).coeffs i : ℚ)| ≤ (q + q' : ℚ) / (2 * q') := by
    simpa only [δ, Negacyclic.coeffs_ofCoeffs, Int.cast_sub] using
      (round_trip_modulusSwitch_err hq hq' (p.coeffs i)).2.1
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · change polyModSwitch q (polyModSwitch q_b ct.2) -
        polyModSwitch q (polyModSwitch q_a ct.1) * castPoly s_int =
      (ct.2 - ct.1 * castPoly s_int) + castPoly (δ q_b ct.2 - δ q_a ct.1 * s_int)
    rw [hpoly q_a hqa ct.1, hpoly q_b hqb ct.2, map_sub, map_mul]; ring
  · change |(δ q_b ct.2 - δ q_a ct.1 * s_int).coeffs i| ≤ _
    rw [Negacyclic.coeffs_sub, Pi.sub_apply, Negacyclic.coeffs_mul]
    simpa only [asymModSwitchNoiseBound, Nat.cast_add, Nat.cast_mul] using (abs_sub _ _).trans
      (add_le_add (hδ_int q_b hqb ct.2 i) (abs_negacyclicMul_le (hδ_int q_a hqa ct.1) hs i))
  · change |((δ q_b ct.2 - δ q_a ct.1 * s_int).coeffs i : ℚ)| ≤ _
    rw [Negacyclic.coeffs_sub, Pi.sub_apply, Negacyclic.coeffs_mul, Int.cast_sub]
    have hcast : ((negacyclicMul (δ q_a ct.1).coeffs s_int.coeffs i : ℤ) : ℚ) =
        negacyclicMul (fun l => ((δ q_a ct.1).coeffs l : ℚ)) (fun l => (s_int.coeffs l : ℚ)) i :=
      congrFun (map_negacyclicMul (Int.castRingHom ℚ) (δ q_a ct.1).coeffs s_int.coeffs) i
    refine (abs_sub _ _).trans (add_le_add (hδ_rat q_b hqb ct.2 i) ?_); rw [hcast]
    let f : Fin d → ℚ := fun l => ((δ q_a ct.1).coeffs l : ℚ)
    calc |∑ j : Fin d, rotMatrix f i j * (s_int.coeffs j : ℚ)|
        ≤ ∑ j : Fin d, |rotMatrix f i j * (s_int.coeffs j : ℚ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin d, ((q + q_a : ℚ) / (2 * q_a) * (B_s : ℚ)) := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]; refine mul_le_mul ?_ (by exact_mod_cast hs j) (abs_nonneg _) (by positivity)
          simp only [rotMatrix, Matrix.of_apply]; split_ifs
          · exact hδ_rat q_a hqa ct.1 _
          · simpa only [abs_neg] using hδ_rat q_a hqa ct.1 _
      _ = (d * B_s : ℚ) * ((q + q_a : ℚ) / (2 * q_a)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-! ## Section 2: Multi-Table ReInsPIRe (`t = 1`) Protocol & Exact Correctness -/

/-- `P`-partition database: color `c : Fin P` holds an `N c × W` table over `ZMod p`. -/
abbrev ReInsPIReDB (prm : ReInsPIReParams) : Type :=
  PartitionedDB prm.P (fun c => Fin (prm.N c)) (Fin prm.W → ZMod prm.p)
/-- Online ReInsPIRe (`t = 1`) query: 1 shared InspiRING 2-KSK bundle plus per-partition bodies. -/
structure ReInsPIReQuery (prm : ReInsPIReParams) where
  /-- Shared 2-KSK InspiRING key bundle `(ksk5, kskNeg)` for packing all `P` tables. -/
  kb : InspiRINGKeyBundle prm.d prm.q prm.ℓ
  /-- Per-partition encrypted selector bodies `b_c : Fin (N c) → ZMod q`. -/
  bodies : (c : Fin prm.P) → Fin (prm.N c) → ZMod prm.q
/-- Linear-vector ReInsPIRe query encrypting arbitrary `v : (c : Fin P) → Fin (N c) → ZMod p`. -/
@[expose] def reinspireLinearQuery (prm : ReInsPIReParams)
    (s : Negacyclic (ZMod prm.q) prm.d) (kb : InspiRINGKeyBundle prm.d prm.q prm.ℓ)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (e : (c : Fin prm.P) → Fin (prm.N c) → ℤ)
    (v : (c : Fin prm.P) → Fin (prm.N c) → ZMod prm.p) : ReInsPIReQuery prm where
  kb := kb
  bodies c r := a c r ⬝ᵥ s.coeffs + (e c r : ZMod prm.q) + ((v c r).val * prm.delta : ZMod prm.q)
/-- One-hot ReInsPIRe (`t = 1`) query for batch index `idx : (c : Fin P) → Fin (N c)`. -/
@[expose] def reinspireQuery (prm : ReInsPIReParams)
    (s : Negacyclic (ZMod prm.q) prm.d) (kb : InspiRINGKeyBundle prm.d prm.q prm.ℓ)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (e : (c : Fin prm.P) → Fin (prm.N c) → ℤ)
    (idx : (c : Fin prm.P) → Fin (prm.N c)) : ReInsPIReQuery prm where
  kb := kb
  bodies c r :=
    a c r ⬝ᵥ s.coeffs + (e c r : ZMod prm.q) + if r = idx c then (prm.delta : ZMod prm.q) else 0
/-- Offline DB-dependent LWE mask `∑_r (D c r w).val • a c r` (query-independent). -/
@[expose] def reinspireHintMask (prm : ReInsPIReParams) (D : ReInsPIReDB prm)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (c : Fin prm.P) (w : Fin prm.W) : Fin prm.d → ZMod prm.q :=
  fun j => ∑ r : Fin (prm.N c), ((D c r w).val : ZMod prm.q) * a c r j
/-- Online 1-scan per-table inner product `∑_r (D c r w).val * b_c r`. -/
@[expose] def reinspireRowInner (prm : ReInsPIReParams) (D : ReInsPIReDB prm)
    (bodies : (c : Fin prm.P) → Fin (prm.N c) → ZMod prm.q)
    (c : Fin prm.P) (w : Fin prm.W) : ZMod prm.q :=
  ∑ r : Fin (prm.N c), ((D c r w).val : ZMod prm.q) * bodies c r
/-- Cross-table packed offline hint masks for block `blk : Fin numBlocks` and slot `j : Fin d`. -/
@[expose] def reinspireBlockMasks (prm : ReInsPIReParams) (D : ReInsPIReDB prm)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (blk : Fin prm.numBlocks) (j : Fin prm.d) : Fin prm.d → ZMod prm.q :=
  if h : blk.val * prm.d + j.val < prm.P * prm.W then
    have hW : 0 < prm.W := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at h
    reinspireHintMask prm D a
      ⟨(blk.val * prm.d + j.val) / prm.W, Nat.div_lt_of_lt_mul (by rw [mul_comm prm.W]; exact h)⟩
      ⟨(blk.val * prm.d + j.val) % prm.W, Nat.mod_lt _ hW⟩
  else 0
/-- Cross-table packed online inner-product bodies for block `blk` and slot `j`. -/
@[expose] def reinspireBlockBodies (prm : ReInsPIReParams) (D : ReInsPIReDB prm)
    (bodies : (c : Fin prm.P) → Fin (prm.N c) → ZMod prm.q)
    (blk : Fin prm.numBlocks) (j : Fin prm.d) : ZMod prm.q :=
  if h : blk.val * prm.d + j.val < prm.P * prm.W then
    have hW : 0 < prm.W := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at h
    reinspireRowInner prm D bodies
      ⟨(blk.val * prm.d + j.val) / prm.W, Nat.div_lt_of_lt_mul (by rw [mul_comm prm.W]; exact h)⟩
      ⟨(blk.val * prm.d + j.val) % prm.W, Nat.mod_lt _ hW⟩
  else 0
/-- **ReInsPIRe (`t = 1`) server answer**: 1-scan inner products + InspiRING packing +
`asymModSwitch q_a q_b`. -/
@[expose] def reinspireAnswer (prm : ReInsPIReParams) (D : ReInsPIReDB prm)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (qry : ReInsPIReQuery prm) : Fin prm.numBlocks → AsymRLWECt prm.d prm.qA prm.qB :=
  fun blk => asymModSwitch prm.qA prm.qB
    (inspiringPack (preprocessPack prm.bDec (reinspireBlockMasks prm D a blk) qry.kb)
      (reinspireBlockBodies prm D qry.bodies blk))
/-- Linear slot `c * W + w` always maps to a valid block `< numBlocks`. -/
theorem linearSlot_div_d_lt_numBlocks (prm : ReInsPIReParams) (c : Fin prm.P) (w : Fin prm.W) :
    (c.val * prm.W + w.val) / prm.d < prm.numBlocks := by
  have hd : 0 < prm.d := Nat.pos_of_ne_zero (two_pow_ne_zero prm.m)
  have hlin : c.val * prm.W + w.val < prm.P * prm.W := by
    have := Nat.mul_le_mul_right prm.W c.isLt; rw [Nat.succ_mul] at this; omega
  rw [ReInsPIReParams.numBlocks, Nat.div_lt_iff_lt_mul hd]
  have hmod := Nat.div_add_mod (prm.P * prm.W + prm.d - 1) prm.d
  have hrm := Nat.mod_lt (prm.P * prm.W + prm.d - 1) hd; rw [mul_comm] at hmod; omega
/-- **ReInsPIRe (`t = 1`) client decode**: rescales back to `ZMod q`, evaluates `rlwePhase s`,
unpacks `(c, w)`, and rounds by `Δ = q / p` to `ZMod p`. -/
@[expose] def reinspireDecode (prm : ReInsPIReParams) (s : Negacyclic (ZMod prm.q) prm.d)
    (ans : Fin prm.numBlocks → AsymRLWECt prm.d prm.qA prm.qB) :
    (c : Fin prm.P) → Fin prm.W → ZMod prm.p := fun c w =>
  let lin := c.val * prm.W + w.val
  let blk : Fin prm.numBlocks := ⟨lin / prm.d, linearSlot_div_d_lt_numBlocks prm c w⟩
  let j : Fin prm.d := ⟨lin % prm.d, Nat.mod_lt lin (Nat.pos_of_ne_zero (two_pow_ne_zero prm.m))⟩
  reinspireRoundDecode prm.q prm.p ((rlwePhase s (asymModRescale prm.q (ans blk))).coeffs j)
private theorem rowInner_sub_hintMask_dot (prm : ReInsPIReParams) (D : ReInsPIReDB prm)
    (s : Negacyclic (ZMod prm.q) prm.d) (kb : InspiRINGKeyBundle prm.d prm.q prm.ℓ)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (e : (c : Fin prm.P) → Fin (prm.N c) → ℤ) (idx : (c : Fin prm.P) → Fin (prm.N c))
    (c : Fin prm.P) (w : Fin prm.W) :
    reinspireRowInner prm D (reinspireQuery prm s kb a e idx).bodies c w -
        reinspireHintMask prm D a c w ⬝ᵥ s.coeffs =
      (((D c (idx c) w).val : ℤ) * (prm.delta : ℕ) +
        ∑ r : Fin (prm.N c), ((D c r w).val : ℤ) * e c r : ℤ) := by
  simp only [reinspireRowInner, reinspireQuery]
  have hmask : reinspireHintMask prm D a c w ⬝ᵥ s.coeffs =
      ∑ r : Fin (prm.N c), ((D c r w).val : ZMod prm.q) * (a c r ⬝ᵥ s.coeffs) := by
    simp only [reinspireHintMask, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [hmask, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun r _ => (by split_ifs <;> ring :
    ((D c r w).val : ZMod prm.q) * (a c r ⬝ᵥ s.coeffs + (e c r : ZMod prm.q) +
      if r = idx c then (prm.delta : ZMod prm.q) else 0) -
      ((D c r w).val : ZMod prm.q) * (a c r ⬝ᵥ s.coeffs) =
    ((D c r w).val : ZMod prm.q) * (e c r : ZMod prm.q) +
      if r = idx c then ((D c r w).val : ZMod prm.q) * (prm.delta : ZMod prm.q) else 0),
    Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (idx c)]
  simp only [Finset.mem_univ, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    Int.cast_sum, add_comm]
private theorem abs_rowError_le (prm : ReInsPIReParams) [NeZero prm.p] (D : ReInsPIReDB prm)
    (e : (c : Fin prm.P) → Fin (prm.N c) → ℤ) {B_e : ℕ} (he : ∀ c r, |e c r| ≤ B_e)
    (c : Fin prm.P) (w : Fin prm.W) :
    |∑ r : Fin (prm.N c), ((D c r w).val : ℤ) * e c r| ≤
      (prm.maxHeight * (prm.p - 1) * B_e : ℕ) := by
  have h1 : |∑ r : Fin (prm.N c), ((D c r w).val : ℤ) * e c r| ≤
      (prm.N c * (prm.p - 1) * B_e : ℕ) :=
    calc |∑ r : Fin (prm.N c), ((D c r w).val : ℤ) * e c r|
        ≤ ∑ r : Fin (prm.N c), |((D c r w).val : ℤ) * e c r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : Fin (prm.N c), (((prm.p - 1 : ℕ) : ℤ) * (B_e : ℤ)) :=
          Finset.sum_le_sum fun r _ => by
            rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
            exact mul_le_mul (Int.ofNat_le.mpr (Nat.le_sub_one_of_lt (ZMod.val_lt _))) (he c r)
              (abs_nonneg _) (Int.natCast_nonneg _)
      _ = (prm.N c * (prm.p - 1) * B_e : ℕ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  exact h1.trans (Int.ofNat_le.mpr
    (Nat.mul_le_mul_right B_e (Nat.mul_le_mul_right (prm.p - 1) (prm.height_le_maxHeight c))))
/-- **Exact multi-table ReInsPIRe (`t = 1`) correctness (`reinspire_correct`)**: under valid
parameters and sharp threshold `2 * p * (N_max * (p - 1) * B_e + B_pack + B_ms) + q % p < q`,
`reinspireDecode` returns the exact row `D c (idx c)` for every color partition `c : Fin P`. -/
theorem reinspire_correct (prm : ReInsPIReParams) (hval : prm.Valid) (B_s B_ksk B_e : ℕ)
    (s_int : Negacyclic ℤ prm.d) (hs : ∀ i : Fin prm.d, |s_int.coeffs i| ≤ B_s)
    (kb : InspiRINGKeyBundle prm.d prm.q prm.ℓ) (e5 eNeg : Fin prm.ℓ → Negacyclic ℤ prm.d)
    (hkb : IsInspiRINGKeyBundle prm.bDec (castPoly (q := prm.q) s_int) kb e5 eNeg)
    (he5 : ∀ j i, |(e5 j).coeffs i| ≤ B_ksk) (heNeg : ∀ j i, |(eNeg j).coeffs i| ≤ B_ksk)
    (D : ReInsPIReDB prm) (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (e : (c : Fin prm.P) → Fin (prm.N c) → ℤ) (he : ∀ c r, |e c r| ≤ B_e)
    (idx : (c : Fin prm.P) → Fin (prm.N c))
    (hnoise :
      let B_pack := inspiringPackNoiseBound prm.m prm.ℓ (2 ^ prm.bDec) B_ksk
      let B_ms := asymModSwitchNoiseBound prm.q prm.qA prm.qB prm.d B_s
      2 * prm.p * (prm.maxHeight * (prm.p - 1) * B_e + B_pack + B_ms) + prm.q % prm.p < prm.q) :
    let s := castPoly (q := prm.q) s_int
    reinspireDecode prm s (reinspireAnswer prm D a (reinspireQuery prm s kb a e idx)) =
      fun c => D c (idx c) := by
  let : NeZero prm.q := hval.neZero_q; let : NeZero prm.p := hval.neZero_p
  rcases hval with ⟨hm, hq_odd, hp2, _, hq_dec, hqa1, _, hqb1, _⟩
  let s := castPoly (q := prm.q) s_int; let qry := reinspireQuery prm s kb a e idx
  funext c w; dsimp only [reinspireDecode, reinspireAnswer]
  set lin := c.val * prm.W + w.val
  set blk : Fin prm.numBlocks := ⟨lin / prm.d, linearSlot_div_d_lt_numBlocks prm c w⟩
  set j : Fin prm.d := ⟨lin % prm.d, Nat.mod_lt lin (Nat.pos_of_ne_zero (two_pow_ne_zero prm.m))⟩
  have hslot : blk.val * prm.d + j.val = lin := by dsimp [blk, j]; rw [mul_comm, Nat.div_add_mod]
  have hlin_lt : lin < prm.P * prm.W := by
    have := Nat.mul_le_mul_right prm.W c.isLt; rw [Nat.succ_mul] at this; omega
  have hlin_eq : lin = w.val + prm.W * c.val := by dsimp [lin]; ring
  have hc_div : lin / prm.W = c.val := by
    rw [hlin_eq, Nat.add_mul_div_left _ _ (by have := w.isLt; omega), Nat.div_eq_of_lt w.isLt,
      zero_add]
  have hw_mod : lin % prm.W = w.val := by
    rw [hlin_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt w.isLt]
  let packed := inspiringPack (preprocessPack prm.bDec (reinspireBlockMasks prm D a blk) kb)
    (reinspireBlockBodies prm D qry.bodies blk)
  obtain ⟨hpack_ph, hpack_bd⟩ := inspiringPack_phase_and_noise_le hm hq_odd prm.bDec hq_dec le_rfl
    s kb e5 eNeg hkb he5 heNeg (reinspireBlockMasks prm D a blk)
    (reinspireBlockBodies prm D qry.bodies blk)
  obtain ⟨hms_ph, hms_bd, _⟩ := asymModSwitch_phase_error_le (q_a := prm.qA) (q_b := prm.qB)
    (NeZero.pos prm.q) (by omega) (by omega) s_int hs packed
  set e_pack := inspiringPackNoise prm.bDec (reinspireBlockMasks prm D a blk) kb e5 eNeg
  set e_ms := asymModSwitchPhaseError prm.qA prm.qB s_int packed
  set e_row : ℤ := ∑ r : Fin (prm.N c), ((D c r w).val : ℤ) * e c r
  have hbm : reinspireBlockMasks prm D a blk j = reinspireHintMask prm D a c w := by
    simp only [reinspireBlockMasks, hslot, hlin_lt, ↓reduceDIte]
    exact congr (congrArg _ (Fin.ext hc_div)) (Fin.ext hw_mod)
  have hbb : reinspireBlockBodies prm D qry.bodies blk j = reinspireRowInner prm D qry.bodies c w :=
    by simp only [reinspireBlockBodies, hslot, hlin_lt, ↓reduceDIte]
       exact congr (congrArg _ (Fin.ext hc_div)) (Fin.ext hw_mod)
  change reinspireRoundDecode prm.q prm.p
    ((rlwePhase s (asymModRescale prm.q (asymModSwitch prm.qA prm.qB packed))).coeffs j) = _
  rw [hms_ph, hpack_ph]; simp only [Negacyclic.coeffs_add, Pi.add_apply, coeffs_castPoly, hbm, hbb]
  rw [rowInner_sub_hintMask_dot prm D s kb a e idx c w,
    show (((D c (idx c) w).val : ℤ) * (prm.delta : ℕ) + e_row : ℤ) +
      (e_pack.coeffs j : ZMod prm.q) + (e_ms.coeffs j : ZMod prm.q) =
      (((D c (idx c) w).val : ℤ) * (prm.delta : ℕ) +
        (e_row + e_pack.coeffs j + e_ms.coeffs j) : ℤ) by push_cast; ring]
  have hnatAbs : (e_row + e_pack.coeffs j + e_ms.coeffs j).natAbs ≤
      prm.maxHeight * (prm.p - 1) * B_e +
        inspiringPackNoiseBound prm.m prm.ℓ (2 ^ prm.bDec) B_ksk +
        asymModSwitchNoiseBound prm.q prm.qA prm.qB prm.d B_s := by
    apply Int.ofNat_le.mp; rw [Int.natCast_natAbs]
    simpa only [Nat.cast_add] using ((abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)).trans
      (add_le_add (add_le_add (abs_rowError_le prm D e he c w) (hpack_bd j)) (hms_bd j))
  dsimp only at hnoise
  exact reinspireRoundDecode_eq hp2 (D c (idx c) w) _
    (by have := Nat.mul_le_mul_left (2 * prm.p) hnatAbs; omega)
/-- Divisible-modulus corollary (`p ∣ q`): exact recovery under `2 * p * B_tot < q`. -/
theorem reinspire_correct_of_dvd (prm : ReInsPIReParams) (hval : prm.Valid) (hdvd : prm.p ∣ prm.q)
    (B_s B_ksk B_e : ℕ) (s_int : Negacyclic ℤ prm.d) (hs : ∀ i : Fin prm.d, |s_int.coeffs i| ≤ B_s)
    (kb : InspiRINGKeyBundle prm.d prm.q prm.ℓ) (e5 eNeg : Fin prm.ℓ → Negacyclic ℤ prm.d)
    (hkb : IsInspiRINGKeyBundle prm.bDec (castPoly (q := prm.q) s_int) kb e5 eNeg)
    (he5 : ∀ j i, |(e5 j).coeffs i| ≤ B_ksk) (heNeg : ∀ j i, |(eNeg j).coeffs i| ≤ B_ksk)
    (D : ReInsPIReDB prm) (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (e : (c : Fin prm.P) → Fin (prm.N c) → ℤ) (he : ∀ c r, |e c r| ≤ B_e)
    (idx : (c : Fin prm.P) → Fin (prm.N c))
    (hnoise : 2 * prm.p * (prm.maxHeight * (prm.p - 1) * B_e +
      inspiringPackNoiseBound prm.m prm.ℓ (2 ^ prm.bDec) B_ksk +
      asymModSwitchNoiseBound prm.q prm.qA prm.qB prm.d B_s) < prm.q) :
    let s := castPoly (q := prm.q) s_int
    reinspireDecode prm s (reinspireAnswer prm D a (reinspireQuery prm s kb a e idx)) =
      fun c => D c (idx c) :=
  reinspire_correct prm hval B_s B_ksk B_e s_int hs kb e5 eNeg hkb he5 heNeg D a e he idx
    (by dsimp only; rwa [Nat.mod_eq_zero_of_dvd hdvd, add_zero])

/-! ## Section 3: Fixed-Width Wire Serialization & Exact Communication Accounting -/

/-- Fixed-width `L`-bit little-endian serialization of `x : ℕ`. -/
@[expose] def encodeFixedNat (L x : ℕ) : List Bool := List.ofFn (natToBits L x)
/-- Fixed-width `L`-bit little-endian deserialization of `bits : List Bool`. -/
@[expose] def decodeFixedNat (L : ℕ) (bits : List Bool) : ℕ :=
  bitsToNat L fun i => bits.getD i.val false
@[simp] theorem length_encodeFixedNat (L x : ℕ) : (encodeFixedNat L x).length = L := by
  simp [encodeFixedNat]
/-- Exact round-trip decoding of `encodeFixedNat L x ++ rest` for every `x < 2 ^ L`. -/
theorem decodeFixedNat_encodeFixedNat_append {L x : ℕ} (hx : x < 2 ^ L) (rest : List Bool) :
    decodeFixedNat L (encodeFixedNat L x ++ rest) = x := by
  rw [decodeFixedNat, show (fun i : Fin L => (encodeFixedNat L x ++ rest).getD i.val false) =
    natToBits L x from funext fun i => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [i.isLt])]
      simp [encodeFixedNat, i.isLt], bitsToNat_natToBits hx]
/-- Fixed-width serialization of `Fin n → ZMod M` at `Nat.clog 2 M` bits per entry. -/
@[expose] def encodeFixedZModVec {n M : ℕ} (v : Fin n → ZMod M) : List Bool :=
  (List.finRange n).flatMap fun i => encodeFixedNat (Nat.clog 2 M) (v i).val
/-- Fixed-width deserialization of `Fin n → ZMod M`. -/
@[expose] def decodeFixedZModVec (n M : ℕ) (bits : List Bool) : Fin n → ZMod M :=
  let w := Nat.clog 2 M; fun i => (decodeFixedNat w (bits.drop (i.val * w)) : ZMod M)
@[simp] theorem length_encodeFixedZModVec {n M : ℕ} (v : Fin n → ZMod M) :
    (encodeFixedZModVec v).length = n * Nat.clog 2 M := by
  simp [encodeFixedZModVec, List.length_flatMap]
private theorem drop_flatMap_fixed {n w : ℕ} (f : Fin n → List Bool)
    (hf : ∀ i, (f i).length = w) (i : Fin n) :
    ((List.finRange n).flatMap f).drop (i.val * w) =
      f i ++ ((List.finRange n).drop (i.val + 1)).flatMap f := by
  have h1 := (List.take_append_drop i.val (List.finRange n)).symm
  rw [List.drop_eq_getElem_cons (by simp [i.isLt])] at h1
  conv_lhs => rw [h1]
  simp only [List.flatMap_append, List.flatMap_cons, List.getElem_finRange, Fin.cast_mk, Fin.eta]
  have hlen : (((List.finRange n).take i.val).flatMap f).length = i.val * w := by
    rw [List.length_flatMap, List.map_congr_left (fun x _ => hf x), List.map_const',
      List.sum_replicate, List.length_take, List.length_finRange, Nat.min_eq_left i.isLt.le,
      smul_eq_mul]
  rw [← hlen, List.drop_left]
/-- Exact round-trip decoding for `encodeFixedZModVec`. -/
theorem decodeFixedZModVec_encodeFixedZModVec {n M : ℕ} [NeZero M] (v : Fin n → ZMod M)
    (rest : List Bool) : decodeFixedZModVec n M (encodeFixedZModVec v ++ rest) = v := by
  funext i; dsimp only [decodeFixedZModVec]
  have hle : i.val * Nat.clog 2 M ≤ (encodeFixedZModVec v).length := by
    rw [length_encodeFixedZModVec]; exact Nat.mul_le_mul_right _ i.isLt.le
  rw [List.drop_append_of_le_length hle, encodeFixedZModVec,
    drop_flatMap_fixed _ (fun _ => length_encodeFixedNat _ _) i, List.append_assoc,
    decodeFixedNat_encodeFixedNat_append
      (lt_of_lt_of_le (ZMod.val_lt (v i)) (Nat.le_pow_clog (by decide) M)), ZMod.natCast_zmod_val]
/-- Online CRS-model upload payload: 1 shared 2-KSK bundle + `(∑ c, N c)` bodies over `ZMod q_req`.
-/
structure ReInsPIReUploadWire (prm : ReInsPIReParams) where
  /-- Shared 2-KSK key bundle over `ZMod q`. -/
  kb : InspiRINGKeyBundle prm.d prm.q prm.ℓ
  /-- Per-partition online query bodies over `ZMod q_req`. -/
  bodies : (c : Fin prm.P) → Fin (prm.N c) → ZMod prm.qReq
/-- Fixed-width serialization of `InspiRINGKeyBundle d q ℓ` (`2*ℓ*2*d*Nat.clog 2 q` bits). -/
@[expose] def encodeFixedKeyBundle {d q ℓ : ℕ} (kb : InspiRINGKeyBundle d q ℓ) : List Bool :=
  (List.finRange 2).flatMap fun k => (List.finRange ℓ).flatMap fun j =>
    (List.finRange 2).flatMap fun c => encodeFixedZModVec (keyBundleArray kb k j c)
/-- Fixed-width serialization of a `ReInsPIReUploadWire`. -/
@[expose] def encodeReInsPIReUpload (prm : ReInsPIReParams) (u : ReInsPIReUploadWire prm) :
    List Bool :=
  encodeFixedKeyBundle u.kb ++
    (List.finRange prm.P).flatMap fun c => encodeFixedZModVec (u.bodies c)
/-- Fixed-width serialization of a single `AsymRLWECt d q_a q_b`. -/
@[expose] def encodeAsymRLWECt {d q_a q_b : ℕ} (ct : AsymRLWECt d q_a q_b) : List Bool :=
  encodeFixedZModVec ct.1.coeffs ++ encodeFixedZModVec ct.2.coeffs
/-- Fixed-width deserialization of a single `AsymRLWECt d q_a q_b`. -/
@[expose] def decodeAsymRLWECt (d q_a q_b : ℕ) (bits : List Bool) : AsymRLWECt d q_a q_b :=
  (Negacyclic.ofCoeffs (decodeFixedZModVec d q_a bits),
    Negacyclic.ofCoeffs (decodeFixedZModVec d q_b (bits.drop (d * Nat.clog 2 q_a))))
@[simp] theorem length_encodeAsymRLWECt {d q_a q_b : ℕ} (ct : AsymRLWECt d q_a q_b) :
    (encodeAsymRLWECt ct).length = d * (Nat.clog 2 q_a + Nat.clog 2 q_b) := by
  simp only [encodeAsymRLWECt, List.length_append, length_encodeFixedZModVec]; ring
/-- Fixed-width serialization of a ReInsPIRe server response (`numBlocks` asymmetric RLWE cts). -/
@[expose] def encodeReInsPIReDownload (prm : ReInsPIReParams)
    (ans : Fin prm.numBlocks → AsymRLWECt prm.d prm.qA prm.qB) : List Bool :=
  (List.finRange prm.numBlocks).flatMap fun blk => encodeAsymRLWECt (ans blk)
/-- Fixed-width deserialization of a ReInsPIRe server response. -/
@[expose] def decodeReInsPIReDownload (prm : ReInsPIReParams) (bits : List Bool) :
    Fin prm.numBlocks → AsymRLWECt prm.d prm.qA prm.qB :=
  let blkBits := prm.d * (Nat.clog 2 prm.qA + Nat.clog 2 prm.qB)
  fun blk => decodeAsymRLWECt prm.d prm.qA prm.qB (bits.drop (blk.val * blkBits))
/-- Exact round-trip decoding for `encodeReInsPIReDownload`. -/
theorem decodeReInsPIReDownload_encode (prm : ReInsPIReParams) [NeZero prm.qA] [NeZero prm.qB]
    (ans : Fin prm.numBlocks → AsymRLWECt prm.d prm.qA prm.qB) :
    decodeReInsPIReDownload prm (encodeReInsPIReDownload prm ans) = ans := by
  funext blk; simp only [decodeReInsPIReDownload, encodeReInsPIReDownload]
  rw [drop_flatMap_fixed (fun b => encodeAsymRLWECt (ans b)) (fun _ => length_encodeAsymRLWECt _)
    blk]
  refine Prod.ext (by simp only [decodeAsymRLWECt, encodeAsymRLWECt, List.append_assoc,
    decodeFixedZModVec_encodeFixedZModVec, Negacyclic.ofCoeffs_coeffs]) ?_
  simp only [decodeAsymRLWECt, encodeAsymRLWECt, List.append_assoc]
  rw [← length_encodeFixedZModVec (ans blk).1.coeffs, List.drop_left,
    decodeFixedZModVec_encodeFixedZModVec, Negacyclic.ofCoeffs_coeffs]
/-- **Exact ReInsPIRe wire-bit accounting (`reinspire_communication_bits_eq`)**:
upload `2*ℓ*2*d*clog 2 q + (∑ c, N c)*clog 2 q_req` & download `⌈P*W/d⌉*d*(clog q_a+clog q_b)`. -/
theorem reinspire_communication_bits_eq (prm : ReInsPIReParams) (u : ReInsPIReUploadWire prm)
    (ans : Fin prm.numBlocks → AsymRLWECt prm.d prm.qA prm.qB) :
    (encodeReInsPIReUpload prm u).length =
      2 * prm.ℓ * 2 * prm.d * Nat.clog 2 prm.q +
        (∑ c : Fin prm.P, prm.N c) * Nat.clog 2 prm.qReq ∧
    (encodeReInsPIReDownload prm ans).length =
      ((prm.P * prm.W + prm.d - 1) / prm.d) * prm.d *
        (Nat.clog 2 prm.qA + Nat.clog 2 prm.qB) := by
  refine ⟨?_, by simp only [encodeReInsPIReDownload, List.length_flatMap, length_encodeAsymRLWECt,
    List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul,
    ReInsPIReParams.numBlocks]; ring⟩
  simp only [encodeReInsPIReUpload, encodeFixedKeyBundle, List.length_append, List.length_flatMap,
    length_encodeFixedZModVec, List.map_const', List.sum_replicate, List.length_finRange,
    smul_eq_mul]; rw [Finset.sum_mul, ← List.ofFn_eq_map, List.sum_ofFn]; ring

/-! ## Section 4: `PartitionedCPIR` Instantiation & Palette / Palette² Privacy -/

/-- Asymptotic ReInsPIRe (`t = 1`) family supporting uniform secrets (`η_s = none`, literal
`DecisionModuleLWE`) and short `CBD` secrets (`η_s = some η`, `DecisionModuleLWEWith`). -/
structure ReInsPIReFamily where
  /-- Ring degree exponent `m κ` (`d κ = 2 ^ m κ`). -/
  m : ℕ → ℕ
  /-- Odd ciphertext modulus `q κ`. -/
  q : ℕ → ℕ
  /-- Fixed plaintext modulus `p` (`2 ≤ p`). -/
  p : ℕ
  /-- Gadget bit-width `b_dec κ`. -/
  bDec : ℕ → ℕ
  /-- Gadget length `ℓ κ`. -/
  ℓ : ℕ → ℕ
  /-- Response modulus `q_a κ`. -/
  qA : ℕ → ℕ
  /-- Response modulus `q_b κ`. -/
  qB : ℕ → ℕ
  /-- Secret-key distribution (`none` = uniform mod `q`, `some η` = `CBD_{η κ}`). -/
  ηS : Option (ℕ → ℕ)
  /-- KSK centered-binomial noise parameter `η_ksk κ`. -/
  ηKsk : ℕ → ℕ
  /-- Query centered-binomial noise parameter `η_e κ`. -/
  ηE : ℕ → ℕ
namespace ReInsPIReFamily
/-- Negacyclic ring degree `d κ = 2 ^ m κ`. -/
abbrev d (F : ReInsPIReFamily) (κ : ℕ) : ℕ := 2 ^ F.m κ
/-- Single-table (`P = 1`, height `N`, width `W`) `ReInsPIReParams` at security parameter `κ`. -/
@[expose] def singleParams (F : ReInsPIReFamily) (N W κ : ℕ) : ReInsPIReParams where
  m := F.m κ; q := F.q κ; p := F.p; bDec := F.bDec κ; ℓ := F.ℓ κ
  qA := F.qA κ; qB := F.qB κ; qReq := F.q κ; P := 1; N := fun _ => N; W := W
/-- Deterministic `ℓ_∞` secret-key bound `B_s`. -/
@[expose] def secretBound (F : ReInsPIReFamily) (κ : ℕ) : ℕ :=
  match F.ηS with | none => F.q κ / 2 | some η => η κ
/-- Centered-binomial distribution reduced modulo `q`. -/
@[expose] noncomputable def cbdZModLaw (q η : ℕ) : PMF (ZMod q) :=
  (ProbComp.eval (ProbComp.sampleCenteredBinomial η)).map (Int.cast : ℤ → ZMod q)
/-- Exact rank-1 secret distribution (`PMF.uniformOfFintype` or i.i.d. `CBD_{η κ}`). -/
@[expose] noncomputable def secretLaw (F : ReInsPIReFamily) (κ : ℕ) [NeZero (F.q κ)] :
    PMF (Fin 1 → Fin (2 ^ F.m κ) → ZMod (F.q κ)) :=
  match F.ηS with
  | none => PMF.uniformOfFintype (Fin 1 → Fin (2 ^ F.m κ) → ZMod (F.q κ))
  | some η => PMF.pi fun _ => PMF.pi fun _ => cbdZModLaw (F.q κ) (η κ)
/-- InspiRING KSK error polynomial distribution (`CBD_{η_ksk κ}^d`). -/
@[expose] noncomputable def kskErrorLaw (F : ReInsPIReFamily) (κ : ℕ) [NeZero (F.q κ)] :
    PMF (Negacyclic (ZMod (F.q κ)) (2 ^ F.m κ)) :=
  (PMF.pi fun _ : Fin (2 ^ F.m κ) => cbdZModLaw (F.q κ) (F.ηKsk κ)).map Negacyclic.ofCoeffs
/-- Per-sample polynomial noise distribution (`CBD_{η_e κ}^d`). -/
@[expose] noncomputable def queryNoiseLaw (F : ReInsPIReFamily) (κ : ℕ) [NeZero (F.q κ)] :
    PMF (Fin (2 ^ F.m κ) → ZMod (F.q κ)) :=
  PMF.pi fun _ : Fin (2 ^ F.m κ) => cbdZModLaw (F.q κ) (F.ηE κ)
/-- Joint `Q`-sample polynomial query error distribution. -/
@[expose] noncomputable def queryErrorLaw (F : ReInsPIReFamily) (Q κ : ℕ) [NeZero (F.q κ)] :
    PMF (Fin Q → Fin (2 ^ F.m κ) → ZMod (F.q κ)) := PMF.pi fun _ : Fin Q => F.queryNoiseLaw κ
/-- Polynomial-time computability of the family parameters from unary `κ`. -/
@[expose] def IsPolyTime (F : ReInsPIReFamily) : Prop :=
  ComputableInPolyTime (fun κ => 2 ^ F.m κ) encUnary encUnary ∧
    ComputableInPolyTime F.q encUnary encNat ∧ ComputableInPolyTime F.bDec encUnary encUnary ∧
    ComputableInPolyTime F.ℓ encUnary encUnary ∧ ComputableInPolyTime F.ηKsk encUnary encUnary ∧
    ComputableInPolyTime F.ηE encUnary encUnary ∧
    ∀ η, F.ηS = some η → ComputableInPolyTime η encUnary encUnary
/-- Validity and deterministic noise-margin certificate for a table of height `N`, width `W`. -/
@[expose] def ValidMargin (F : ReInsPIReFamily) (N W : ℕ) : Prop :=
  ∀ κ, (F.singleParams N W κ).Valid ∧
    let B_pack := inspiringPackNoiseBound (F.m κ) (F.ℓ κ) (2 ^ F.bDec κ) (F.ηKsk κ)
    let B_ms := asymModSwitchNoiseBound (F.q κ) (F.qA κ) (F.qB κ) (F.d κ) (F.secretBound κ)
    2 * F.p * (N * (F.p - 1) * F.ηE κ + B_pack + B_ms) + F.q κ % F.p < F.q κ
end ReInsPIReFamily
/-! ### Native Residue Arithmetic & Modular Fair-Coin Strict-PPT Query Sampler -/
private lemma toNat_emod_eq_val {q : ℕ} [NeZero q] (z : ℤ) :
    (z % (q : ℤ)).toNat = (z : ZMod q).val := by
  zify; rw [Int.toNat_of_nonneg (Int.emod_nonneg z (by exact_mod_cast NeZero.ne q)),
    ZMod.val_intCast]
private def galoisResidues (d q k : ℕ) (s : List ℕ) : List ℕ :=
  (List.range d).map fun i => ((List.range d).map fun j =>
    if (j * k) % d = i then
      if (j * k / d) % 2 = 0 then s.getD j 0 % q else (q - s.getD j 0 % q) % q
    else 0).sum % q
private theorem galoisResidues_polyResidues {d q k : ℕ} [NeZero q] (hd : d ≠ 0) (hk : Odd k)
    (p : Negacyclic (ZMod q) d) :
    galoisResidues d q k (polyResidues p.coeffs) =
      polyResidues (galoisAutomorph hd k hk p).coeffs := by
  apply List.ext_getElem (by simp [galoisResidues, polyResidues]) fun i _ _ => ?_
  simp only [galoisResidues, polyResidues, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    coeffs_galoisAutomorph_eq_sum]
  have hsum (f : ℕ → ℕ) : ((List.range d).map f).sum = ∑ j : Fin d, f j.val := by
    rw [← List.sum_ofFn]; congr 1; exact List.ext_getElem (by simp) fun _ _ _ => by simp
  rw [← ZMod.val_natCast, hsum, Nat.cast_sum]; congr 1; refine Finset.sum_congr rfl fun j _ => ?_
  have hget : (List.ofFn fun l : Fin d => (p.coeffs l).val).getD j.val 0 = (p.coeffs j).val := by
    simp [List.getD_eq_getElem?_getD, j.isLt]
  have hlt := ZMod.val_lt (p.coeffs j)
  split_ifs with _ heven
  · rw [hget, Nat.mod_eq_of_lt hlt, ZMod.natCast_zmod_val, (Nat.even_iff.mpr heven).neg_one_pow,
      one_mul]
  · rw [hget, Nat.mod_eq_of_lt hlt, ZMod.natCast_mod, Nat.cast_sub hlt.le, ZMod.natCast_self,
      ZMod.natCast_zmod_val, zero_sub, (Nat.odd_iff.mpr (by omega)).neg_one_pow, neg_one_mul]
  · simp
private def buildKskResidues (d q b_dec ℓ k : ℕ) (s : List ℕ) (kskA e : List (List ℕ)) :
    List (List (List ℕ)) :=
  let gs := galoisResidues d q k s
  (List.range ℓ).map fun j =>
    let aj := kskA.getD j []; let c := 2 ^ (j * b_dec) % q
    [aj, addResidues q (addResidues q (negacyclicMulResidues d q aj s)
      (gs.map fun x => (c * x) % q)) (e.getD j [])]
private def buildKeyBundleWord (d q b_dec ℓ : ℕ) (s : List ℕ) (kskA2 e2 : List (List (List ℕ))) :
    List Bool :=
  encList (encList (encList (encList encNat)))
    [buildKskResidues d q b_dec ℓ 5 s (kskA2.getD 0 []) (e2.getD 0 []),
     buildKskResidues d q b_dec ℓ (2 * d - 1) s (kskA2.getD 1 []) (e2.getD 1 [])]
private def buildQueriesWord (q Q : ℕ) (s : List ℕ) (aRows : List (List ℕ))
    (eL msgCoeffs : List ℕ) : List Bool :=
  let bL := (List.range Q).map fun r =>
    ((((aRows.getD r []).zip s).map fun x => (x.1 * x.2) % q).sum % q +
      eL.getD r 0 + msgCoeffs.getD r 0) % q
  encPair (encList (encList encNat)) (encList encNat) (aRows, bL)
private lemma buildKskResidues_eq {d q b_dec ℓ k : ℕ} [NeZero q] (hd : d ≠ 0) (hk : Odd k)
    (s : Negacyclic (ZMod q) d) (kskA e : Fin ℓ → Negacyclic (ZMod q) d) :
    buildKskResidues d q b_dec ℓ k (polyResidues s.coeffs)
        (List.ofFn fun j => polyResidues (kskA j).coeffs)
        (List.ofFn fun j => polyResidues (e j).coeffs) =
      List.ofFn fun j : Fin ℓ =>
        let ct : RLWECt d q := (kskA j, kskA j * s +
          (2 ^ (j.val * b_dec) : ZMod q) • galoisAutomorph hd k hk s + e j)
        List.ofFn fun c : Fin 2 =>
          polyResidues (if c.val = 0 then ct.1.coeffs else ct.2.coeffs) := by
  have hgs := galoisResidues_polyResidues hd hk s
  apply List.ext_getElem (by simp [buildKskResidues]) fun j hj _ => ?_
  have hjℓ : j < ℓ := by simpa [buildKskResidues] using hj
  set jf : Fin ℓ := ⟨j, hjℓ⟩
  simp only [buildKskResidues, hgs, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hjℓ, Option.getD_some]
  have hsc : (polyResidues (galoisAutomorph hd k hk s).coeffs).map
        (fun x => (2 ^ (j * b_dec) % q * x) % q) =
      polyResidues (((2 ^ (j * b_dec) : ZMod q) • galoisAutomorph hd k hk s).coeffs) :=
    List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by
      simp only [polyResidues, List.getElem_map, List.getElem_ofFn, Negacyclic.coeffs_smul,
        Pi.smul_apply, smul_eq_mul, ← ZMod.val_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        ZMod.natCast_zmod_val]
  have hmul : negacyclicMulResidues d q (polyResidues (kskA jf).coeffs) (polyResidues s.coeffs) =
      polyResidues (kskA jf * s).coeffs :=
    negacyclicMulResidues_ofFn (NeZero.pos q) (kskA jf).coeffs s.coeffs
  rw [hsc, hmul, addResidues_polyResidues, addResidues_polyResidues]
  apply List.ext_getElem (by simp) fun c hc _ => ?_
  have hc2 : c < 2 := by simpa using hc
  interval_cases c <;> simp [jf, Negacyclic.coeffs_add]
private lemma buildKeyBundleWord_eq {m q b_dec ℓ : ℕ} [NeZero q]
    (s : Negacyclic (ZMod q) (2 ^ m)) (kskA2 e2 : Fin 2 → Fin ℓ → Negacyclic (ZMod q) (2 ^ m)) :
    let kb : InspiRINGKeyBundle (2 ^ m) q ℓ :=
      { ksk5 := fun j => (kskA2 0 j, kskA2 0 j * s + (2 ^ (j.val * b_dec) : ZMod q) •
          galoisAutomorph (two_pow_ne_zero m) 5 odd_five s + e2 0 j)
        kskNeg := fun j => (kskA2 1 j, kskA2 1 j * s + (2 ^ (j.val * b_dec) : ZMod q) •
          galoisAutomorph (two_pow_ne_zero m) (2 * 2 ^ m - 1)
            (odd_two_mul_two_pow_sub_one m) s + e2 1 j) }
    buildKeyBundleWord (2 ^ m) q b_dec ℓ (polyResidues s.coeffs)
        (List.ofFn fun k => List.ofFn fun j => polyResidues (kskA2 k j).coeffs)
        (List.ofFn fun k => List.ofFn fun j => polyResidues (e2 k j).coeffs) =
      encodeInspiRINGKeyBundle kb := by
  dsimp only [buildKeyBundleWord, encodeInspiRINGKeyBundle]; congr 1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, show 0 < 2 by decide,
    show 1 < 2 by decide, ↓reduceDIte, Option.getD_some,
    buildKskResidues_eq (two_pow_ne_zero m) odd_five,
    buildKskResidues_eq (two_pow_ne_zero m) (odd_two_mul_two_pow_sub_one m)]
  apply List.ext_getElem (by simp) fun k hk _ => ?_
  have hk2 : k < 2 := by simpa using hk
  interval_cases k <;>
    (refine List.ext_getElem (by simp) fun j _ _ => List.ext_getElem (by simp) fun c hc _ => ?_
     have hc2 : c < 2 := by simpa using hc
     interval_cases c <;> simp [keyBundleArray, polyResidues])
private lemma buildQueriesWord_eq {d Q q : ℕ} [NeZero q]
    (s : Negacyclic (ZMod q) d) (a : Fin Q → Fin d → ZMod q) (e msg : Fin Q → ZMod q) :
    buildQueriesWord q Q (polyResidues s.coeffs) (List.ofFn fun r => polyResidues (a r))
        (List.ofFn fun r => (e r).val) (inspiringMsgCoeffs msg) =
      encodeLWEQueries (a, fun r => a r ⬝ᵥ s.coeffs + e r + msg r) := by
  dsimp only [buildQueriesWord, encodeLWEQueries]; congr 1; refine Prod.ext rfl ?_
  apply List.ext_getElem (by simp) fun r hr _ => ?_
  have hrQ : r < Q := by simpa using hr
  simp only [inspiringMsgCoeffs, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hrQ, Option.getD_some]
  rw [← ZMod.val_natCast, Nat.cast_add, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  congr 1; congr 1; congr 1
  have hzip : ((polyResidues (a ⟨r, hrQ⟩)).zip (polyResidues s.coeffs)).map
      (fun x => (x.1 * x.2) % q) =
      List.ofFn fun i : Fin d => ((a ⟨r, hrQ⟩ i).val * (s.coeffs i).val) % q :=
    List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by simp [polyResidues]
  rw [hzip, List.sum_ofFn, ZMod.natCast_mod, Nat.cast_sum, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => by simp
private theorem computableInPolyTime_galoisResidues {α : Type} {enc : α ↪ List Bool}
    {d q k : α → ℕ} {s : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hk : ComputableInPolyTime k enc encUnary) (hs : ComputableInPolyTime s enc (encList encNat)) :
    ComputableInPolyTime (fun x => galoisResidues (d x) (q x) (k x) (s x))
      enc (encList encNat) := by
  open ComputableInPolyTime in
  unfold galoisResidues; apply mapWithInput (range.comp hd)
  let E1 := encPair enc encUnary; have hx1 := fst enc encUnary; have hi1 := snd enc encUnary
  refine binary_mod' (binary_sum.comp ?_) (hq.comp hx1)
  apply mapWithInput (range.comp (hd.comp hx1))
  have hx2 := hx1.comp (fst E1 encUnary); have hi2 := hi1.comp (fst E1 encUnary)
  have hj2 := snd E1 encUnary; have hd2 := unary_to_binary.comp (hd.comp hx2)
  have hjk := binary_mul' (unary_to_binary.comp hj2) (unary_to_binary.comp (hk.comp hx2))
  have hv := binary_mod' (listGetDWithInput (hs.comp hx2) hj2 0) (hq.comp hx2)
  convert ComputableInPolyTime.ite (decide_eq' (binary_mod' hjk hd2) (unary_to_binary.comp hi2))
    (ComputableInPolyTime.ite (decide_eq' (binary_mod' (binary_div' hjk hd2) (const 2)) (const 0))
      hv (binary_mod' (binary_sub' (hq.comp hx2) hv) (hq.comp hx2))) (const 0) using 1
  funext _; simp
private theorem computableInPolyTime_buildKskResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_dec ℓ k : α → ℕ} {s : α → List ℕ} {kskA e : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b_dec enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (hs : ComputableInPolyTime s enc (encList encNat))
    (hA : ComputableInPolyTime kskA enc (encList (encList encNat)))
    (he : ComputableInPolyTime e enc (encList (encList encNat))) :
    ComputableInPolyTime
      (fun x => buildKskResidues (d x) (q x) (b_dec x) (ℓ x) (k x) (s x) (kskA x) (e x))
      enc (encList (encList (encList encNat))) := by
  open ComputableInPolyTime in
  have hgs := computableInPolyTime_galoisResidues hd hq hk hs
  unfold buildKskResidues; apply mapWithInput (range.comp hℓ)
  have hx1 := fst enc encUnary; have hj1 := snd enc encUnary
  have haj := listGetDWithInput (hA.comp hx1) hj1 []
  have hej := listGetDWithInput (he.comp hx1) hj1 []
  have hc := binary_mod' (binary_pow' (const 2) (unary_mul' hj1 (hb.comp hx1))) (hq.comp hx1)
  have hscStep : ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ => (2 ^ (p.1.2 * b_dec p.1.1) % q p.1.1 * p.2) % q p.1.1)
      (encPair (encPair enc encUnary) encNat) encNat :=
    binary_mod' (binary_mul' (hc.comp (fst (encPair enc encUnary) encNat))
      (snd (encPair enc encUnary) encNat)) ((hq.comp hx1).comp (fst (encPair enc encUnary) encNat))
  have hsc := mapWithInput (f := fun p x => (2 ^ (p.2 * b_dec p.1) % q p.1 * x) % q p.1)
    (hgs.comp hx1) hscStep
  have hmul := computableInPolyTime_negacyclicMulResidues.comp
    (((hd.comp hx1).prod (hq.comp hx1)).prod (haj.prod (hs.comp hx1)))
  have hbj := addResidues (hq.comp hx1) (addResidues (hq.comp hx1) hmul hsc) hej
  exact (ComputableInPolyTime.cons (encList encNat)).comp
    (haj.prod ((ComputableInPolyTime.cons (encList encNat)).comp (hbj.prod (const []))))
private theorem poly_intModToNat :
    ComputableInPolyTime (fun p : ℕ × ℤ => (p.2 % (p.1 : ℤ)).toNat)
      (encPair encNat encIntBin) encNat := by fun_prop
private noncomputable def sampleCbdResidue (q η : ℕ) : ProbComp ℕ :=
  (fun z : ℤ => (z % (q : ℤ)).toNat) <$> ProbComp.sampleCenteredBinomial η
private noncomputable def sampleSecretResidues (d q prec : ℕ) : Option ℕ → ProbComp (List ℕ)
  | none => OracleComp.replicate d (ProbComp.sampleModNat (q.size + prec) q)
  | some η => OracleComp.replicate d (sampleCbdResidue q η)
private noncomputable def sampleKeyBundleWord (F : ReInsPIReFamily) (κ : ℕ) (sL : List ℕ) :
    ProbComp (List Bool) :=
  OracleComp.replicate 2 (OracleComp.replicate (F.ℓ κ)
    (OracleComp.replicate (F.d κ) (ProbComp.sampleModNat ((F.q κ).size + κ) (F.q κ)))) >>=
  fun kskA2 => (fun e2 => buildKeyBundleWord (F.d κ) (F.q κ) (F.bDec κ) (F.ℓ κ) sL kskA2 e2) <$>
    OracleComp.replicate 2 (OracleComp.replicate (F.ℓ κ)
      (OracleComp.replicate (F.d κ) (sampleCbdResidue (F.q κ) (F.ηKsk κ))))
private noncomputable def sampleQueriesWord (F : ReInsPIReFamily) (Q : ℕ)
    (msg : (κ : ℕ) → Fin Q → ZMod (F.q κ)) (κ : ℕ) (sL : List ℕ) : ProbComp (List Bool) :=
  OracleComp.replicate Q (OracleComp.replicate (F.d κ)
    (ProbComp.sampleModNat ((F.q κ).size + κ) (F.q κ))) >>=
  fun aL => (fun eL => buildQueriesWord (F.q κ) Q sL aL eL (inspiringMsgCoeffs (msg κ))) <$>
    OracleComp.replicate Q (sampleCbdResidue (F.q κ) (F.ηE κ))
/-- Executable fair-coin strict-PPT `(stateWord, queryWord)` sampler for ReInsPIRe (`t = 1`). -/
noncomputable def reinspireQuerySamp (F : ReInsPIReFamily) (Q : ℕ)
    (msg : (κ : ℕ) → Fin Q → ZMod (F.q κ)) (κ : ℕ) : ProbComp (List Bool × List Bool) := do
  let sL ← sampleSecretResidues (F.d κ) (F.q κ) κ (F.ηS.map (· κ))
  let kbW ← sampleKeyBundleWord F κ sL; let qW ← sampleQueriesWord F Q msg κ sL
  return (encList encNat sL, encPair encBits encBits (kbW, qW))
private theorem isPPTOn_reinspireServerQuerySamp (F : ReInsPIReFamily) (Q : ℕ)
    (msg : (κ : ℕ) → Fin Q → ZMod (F.q κ)) (hF : F.IsPolyTime)
    (hmsg : ComputableInPolyTime (fun κ => inspiringMsgCoeffs (msg κ)) encUnary (encList encNat)) :
    IsPPTOn encUnary encBits (fun κ => Prod.snd <$> reinspireQuerySamp F Q msg κ) := by
  rcases hF with ⟨hd, hq, hb, hℓ, hηksk, hηe, hηs⟩
  have hmod := isPPTOn_sampleModNat (width := fun κ => (F.q κ).size + κ) (by fun_prop) hq
  have hcbdRes {η : ℕ → ℕ} (hη : ComputableInPolyTime η encUnary encUnary) :
      IsPPTOn encUnary encNat (fun κ => sampleCbdResidue (F.q κ) (η κ)) :=
    (isPPTOn_sampleCenteredBinomial.preprocess hη).map_with
      (poly_intModToNat.comp ((hq.comp (.fst encUnary encIntBin)).prod (.snd encUnary encIntBin)))
  have hs : IsPPTOn encUnary (encList encNat)
      (fun κ => sampleSecretResidues (F.d κ) (F.q κ) κ (F.ηS.map (· κ))) := by
    cases hopt : F.ηS with
    | none => simpa only [Option.map_none, sampleSecretResidues] using hmod.replicate hd
    | some η => simpa only [Option.map_some, sampleSecretResidues] using
        (hcbdRes (hηs η hopt)).replicate hd
  let E0 := encPair encUnary (encList encNat)
  have hf := ComputableInPolyTime.fst encUnary (encList encNat)
  have hkb : IsPPTOn E0 encBits (fun p => sampleKeyBundleWord F p.1 p.2) := by
    let EA := encList (encList (encList encNat))
    have hA2 := (((hmod.replicate hd).replicate hℓ).replicate (.const 2)).preprocess hf
    have he2 := ((((hcbdRes hηksk).replicate hd).replicate hℓ).replicate (.const 2)).preprocess hf
    refine hA2.bind_with ((he2.preprocess (.fst E0 EA)).map_with ?_)
    open ComputableInPolyTime in
    have hp := id' (encIn := encPair (encPair E0 EA) EA)
    have hκ := hp.fst'.fst'.fst'; have hsL := hp.fst'.fst'.snd'
    have hA := hp.fst'.snd'; have he := hp.snd'
    have hk5 := computableInPolyTime_buildKskResidues (hd.comp hκ) (hq.comp hκ) (hb.comp hκ)
      (hℓ.comp hκ) (const 5) hsL (listGetDWithInput hA (const 0) [])
      (listGetDWithInput he (const 0) [])
    have hkn := computableInPolyTime_buildKskResidues (hd.comp hκ) (hq.comp hκ) (hb.comp hκ)
      (hℓ.comp hκ) (unary_sub' (unary_mul' (const 2) (hd.comp hκ)) (const 1)) hsL
      (listGetDWithInput hA (const 1) []) (listGetDWithInput he (const 1) [])
    exact ComputableInPolyTime.encoding_comp ((ComputableInPolyTime.cons EA).comp
      (hk5.prod ((ComputableInPolyTime.cons EA).comp (hkn.prod (const [])))))
  have hqw : IsPPTOn E0 encBits (fun p => sampleQueriesWord F Q msg p.1 p.2) := by
    let Ea := encList (encList encNat)
    have haL := ((hmod.replicate hd).replicate (.const Q)).preprocess hf
    have heL := ((hcbdRes hηe).replicate (.const Q)).preprocess hf
    refine haL.bind_with ((heL.preprocess (.fst E0 Ea)).map_with ?_)
    open ComputableInPolyTime in
    let E := encPair (encPair E0 Ea) (encList encNat); have hp := id' (encIn := E)
    have hκ := hp.fst'.fst'.fst'; have hsL := hp.fst'.fst'.snd'
    have ha := hp.fst'.snd'; have he := hp.snd'
    refine ComputableInPolyTime.encoding_comp (ha.prod ?_)
    apply mapWithInput (range.comp (const Q))
    have hx1 := fst E encUnary; have hr1 := snd E encUnary; have hq1 := (hq.comp hκ).comp hx1
    have hzip := (zip encNat encNat).comp
      ((listGetDWithInput (ha.comp hx1) hr1 []).prod (hsL.comp hx1))
    let Ep := encPair (encPair E encUnary) (encPair encNat encNat)
    have hprStep : ComputableInPolyTime (fun p : _ × (ℕ × ℕ) => (p.2.1 * p.2.2) % F.q p.1.1.1.1.1)
        Ep encNat :=
      binary_mod' (binary_mul' ((fst encNat encNat).comp (snd _ _))
        ((snd encNat encNat).comp (snd _ _))) (hq1.comp (fst _ _))
    have hpr := mapWithInput (f := fun p x => (x.1 * x.2) % F.q p.1.1.1.1) hzip hprStep
    exact binary_mod' (binary_add' (binary_add' (binary_mod' (binary_sum.comp hpr) hq1)
      (listGetDWithInput (he.comp hx1) hr1 0))
      (listGetDWithInput ((hmsg.comp hκ).comp hx1) hr1 0)) hq1
  have hmain : IsPPTOn encUnary encBits (fun κ =>
      sampleSecretResidues (F.d κ) (F.q κ) κ (F.ηS.map (· κ)) >>= fun sL =>
        sampleKeyBundleWord F κ sL >>= fun kbW =>
          (fun qW => encPair encBits encBits (kbW, qW)) <$> sampleQueriesWord F Q msg κ sL) :=
    hs.bind_with (hkb.bind_with ((hqw.preprocess (.fst E0 encBits)).map_with
      (ComputableInPolyTime.encoding_comp
        (((ComputableInPolyTime.fst (encPair E0 encBits) encBits).snd').prod
          (.snd (encPair E0 encBits) encBits)))))
  exact hmain.congr fun κ => by
    simp only [reinspireQuerySamp, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
private lemma closeTo_sampleModNat_prec (q prec : ℕ) [NeZero q] :
    CloseTo (PMF.uniformOfFintype (ZMod q))
      ((ProbComp.eval (ProbComp.sampleModNat (q.size + prec) q)).map (Nat.cast : ℕ → ZMod q))
      ((1 : ℝ≥0∞) / 2 ^ prec) := by
  refine (closeTo_uniform_sampleModNat (q.size + prec) q).mono ?_
  have hqle : (q : ℝ≥0∞) ≤ 2 ^ q.size := by exact_mod_cast (Nat.lt_size_self q).le
  calc (q : ℝ≥0∞) / 2 ^ (q.size + prec) ≤ 2 ^ q.size / 2 ^ (q.size + prec) := by gcongr
    _ = 1 * 2 ^ q.size / (2 ^ prec * 2 ^ q.size) := by rw [one_mul, pow_add, mul_comm]
    _ = 1 / 2 ^ prec := ENNReal.mul_div_mul_right _ _ (by positivity) (by finiteness)
private lemma eval_replicate_pmf_map {α β : Type} [Finite α] {p : ProbComp β} {μ : PMF α}
    {f : α → β} (h : ProbComp.eval p = μ.map f) (n : ℕ) :
    ProbComp.eval (OracleComp.replicate n p) =
      (PMF.pi fun _ : Fin n => μ).map (fun g => List.ofFn fun i => f (g i)) := by
  induction n with
  | zero =>
    simp only [OracleComp.replicate_zero, ProbComp.eval_pure, List.ofFn_zero]
    ext l; simp [PMF.map_apply]
  | succ n ih =>
    rw [OracleComp.replicate_succ, ProbComp.eval_bind, h, PMF.pi_fin_succ]
    simp only [ProbComp.eval_map, ih, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
      List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
private lemma eval_sampleModNat_val (width q : ℕ) :
    ProbComp.eval (ProbComp.sampleModNat width q) =
      ((ProbComp.eval (ProbComp.sampleModNat width q)).map
        (Nat.cast : ℕ → ZMod q)).map ZMod.val := by
  rw [ProbComp.eval_sampleModNat, PMF.map_comp, PMF.map_comp]
  congr 1 with i : 1; simp only [Function.comp_apply, ZMod.val_natCast, Nat.mod_mod]
private lemma eval_sampleCbdResidue (q η : ℕ) [NeZero q] :
    ProbComp.eval (sampleCbdResidue q η) = (ReInsPIReFamily.cbdZModLaw q η).map ZMod.val := by
  simp only [sampleCbdResidue, ReInsPIReFamily.cbdZModLaw, ProbComp.eval_map, PMF.map_comp]
  congr 1 with z : 1; exact toNat_emod_eq_val z
private lemma pmf_pi_fin2 {α : Type*} [Finite α] (μ : PMF α) :
    (PMF.pi fun _ : Fin 2 => μ) =
      μ.bind fun x0 => μ.map fun x1 => Fin.cons x0 (Fin.cons x1 Fin.elim0) := by
  have h0 : (PMF.pi fun _ : Fin 0 => μ) = PMF.pure Fin.elim0 := by
    ext f; simp [Subsingleton.elim f Fin.elim0]
  rw [PMF.pi_fin_succ, PMF.pi_fin_succ, h0]
  simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
private lemma closeTo_reinspireServerQuerySamp_inspiringClientView (F : ReInsPIReFamily)
    [∀ κ, NeZero (F.q κ)] (Q : ℕ) (msg : (κ : ℕ) → Fin Q → ZMod (F.q κ)) (κ : ℕ) :
    CloseTo
      (inspiringClientViewEnsemble F.m (fun _ => Q) F.q F.bDec F.ℓ
        (fun k => F.secretLaw k) (fun k => F.kskErrorLaw k) (fun k => F.queryErrorLaw Q k) msg κ)
      (ProbComp.eval (Prod.snd <$> reinspireQuerySamp F Q msg κ))
      ((((2 * F.ℓ κ + Q + 1) * F.d κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ : ℝ≥0) := by
  let R := Negacyclic (ZMod (F.q κ)) (F.d κ); let ε : ℝ≥0∞ := 1 / 2 ^ κ
  let coeffMod := (ProbComp.eval (ProbComp.sampleModNat ((F.q κ).size + κ) (F.q κ))).map
    (Nat.cast : ℕ → ZMod (F.q κ))
  have hcMod := closeTo_sampleModNat_prec (F.q κ) κ
  let polyMod := (PMF.pi fun _ : Fin (F.d κ) => coeffMod).map Negacyclic.ofCoeffs
  have hpolyMod : CloseTo (PMF.uniformOfFintype R) polyMod ((F.d κ : ℝ≥0∞) * ε) := by
    have hu : (PMF.uniformOfFintype (Fin (F.d κ) → ZMod (F.q κ))).map Negacyclic.ofCoeffs =
        PMF.uniformOfFintype R :=
      PMF.uniformOfFintype_map_equiv (Negacyclic.coeffsEquiv (R := ZMod (F.q κ)) (n := F.d κ)).symm
    simpa only [PMF.iid_eq_pi, PMF.pi_uniformOfFintype, hu] using
      (hcMod.iid (F.d κ)).map Negacyclic.ofCoeffs
  let sApprox : PMF R := match F.ηS with
    | none => polyMod
    | some η => (PMF.pi fun _ : Fin (F.d κ) => ReInsPIReFamily.cbdZModLaw (F.q κ) (η κ)).map
        Negacyclic.ofCoeffs
  let sExact : PMF R := (F.secretLaw κ).map fun s => Negacyclic.ofCoeffs (s 0)
  have hsClose : CloseTo sExact sApprox ((F.d κ : ℝ≥0∞) * ε) := by
    cases hopt : F.ηS with
    | none =>
      have hsE : sExact = PMF.uniformOfFintype R := by
        simp only [sExact, ReInsPIReFamily.secretLaw, hopt]
        exact PMF.uniformOfFintype_map_equiv
          ((Equiv.funUnique (Fin 1) (Fin (F.d κ) → ZMod (F.q κ))).trans Negacyclic.coeffsEquiv.symm)
      simpa only [sApprox, hopt, hsE] using hpolyMod
    | some η =>
      have hsE : sExact = sApprox := by
        simp only [sExact, sApprox, ReInsPIReFamily.secretLaw, hopt]
        change (PMF.pi fun _ : Fin 1 => PMF.pi fun _ : Fin (F.d κ) =>
          ReInsPIReFamily.cbdZModLaw (F.q κ) (η κ)).map (Negacyclic.ofCoeffs ∘ fun s => s 0) = _
        rw [← PMF.map_comp, PMF.pi_map_eval]
      rw [hsE]; exact (CloseTo.refl _).mono (by positivity)
  let kbReal (s : R) : PMF (List Bool) :=
    (inspiringKeyBundleLaw (F.bDec κ) (F.ℓ κ) (F.kskErrorLaw κ) s).map encodeInspiRINGKeyBundle
  let qReal (s : R) : PMF (List Bool) :=
    (PMF.uniformOfFintype (Fin Q → Fin (F.d κ) → ZMod (F.q κ))).bind fun a =>
      (F.queryErrorLaw Q κ).map fun e => encodeLWEQueries (a, fun r =>
        a r ⬝ᵥ s.coeffs + e r ⟨0, Nat.pos_of_ne_zero (two_pow_ne_zero (F.m κ))⟩ + msg κ r)
  have hkbClose (s : R) : CloseTo (kbReal s)
      (ProbComp.eval (sampleKeyBundleWord F κ (polyResidues s.coeffs)))
      ((2 : ℝ≥0∞) * ((F.ℓ κ : ℝ≥0∞) * ((F.d κ : ℝ≥0∞) * ε))) := by
    let kskA2Mod := PMF.pi fun _ : Fin 2 => PMF.pi fun _ : Fin (F.ℓ κ) => polyMod
    let e2Law := PMF.pi fun _ : Fin 2 => PMF.pi fun _ : Fin (F.ℓ κ) => F.kskErrorLaw κ
    have hA2 : CloseTo (PMF.uniformOfFintype (Fin 2 → Fin (F.ℓ κ) → R)) kskA2Mod
        ((2 : ℝ≥0∞) * ((F.ℓ κ : ℝ≥0∞) * ((F.d κ : ℝ≥0∞) * ε))) := by
      simpa only [PMF.iid_eq_pi, PMF.pi_uniformOfFintype, Nat.cast_ofNat] using
        (hpolyMod.iid (F.ℓ κ)).iid 2
    let mkKB (kskA2 e2 : Fin 2 → Fin (F.ℓ κ) → R) : List Bool := encodeInspiRINGKeyBundle
      ⟨fun j => (kskA2 0 j, kskA2 0 j * s + (2 ^ (j.val * F.bDec κ) : ZMod (F.q κ)) •
          galoisAutomorph (two_pow_ne_zero (F.m κ)) 5 odd_five s + e2 0 j),
       fun j => (kskA2 1 j, kskA2 1 j * s + (2 ^ (j.val * F.bDec κ) : ZMod (F.q κ)) •
          galoisAutomorph (two_pow_ne_zero (F.m κ)) (2 * 2 ^ F.m κ - 1)
            (odd_two_mul_two_pow_sub_one (F.m κ)) s + e2 1 j)⟩
    have hL : kbReal s = (PMF.uniformOfFintype (Fin 2 → Fin (F.ℓ κ) → R)).bind
        fun kskA2 => e2Law.map fun e2 => mkKB kskA2 e2 := by
      have hsplit (s_in : R) : inspiringKskLaw (F.bDec κ) (F.ℓ κ) (F.kskErrorLaw κ) s s_in =
          (PMF.uniformOfFintype (Fin (F.ℓ κ) → R)).bind fun kskA =>
            (PMF.pi fun _ : Fin (F.ℓ κ) => F.kskErrorLaw κ).map fun e j =>
              (kskA j, kskA j * s + (2 ^ (j.val * F.bDec κ) : ZMod (F.q κ)) • s_in + e j) := by
        change (PMF.pi fun j : Fin (F.ℓ κ) => (PMF.uniformOfFintype _).bind fun a =>
          (F.kskErrorLaw κ).map fun e =>
            (a, a * s + (2 ^ (j.val * F.bDec κ) : ZMod (F.q κ)) • s_in + e)) = _
        rw [PMF.pi_bind, PMF.pi_uniformOfFintype]
        exact congrArg (PMF.bind _) (funext fun _ => PMF.pi_map _ _)
      dsimp only [kbReal, e2Law]; unfold inspiringKeyBundleLaw
      rw [hsplit, hsplit, ← PMF.pi_uniformOfFintype (ι := Fin 2), pmf_pi_fin2, pmf_pi_fin2]
      simp only [PMF.map, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
        PMF.pure_bind, Function.comp_def]
      refine congrArg (PMF.bind _) (funext fun a0 => ?_)
      rw [PMF.bind_comm (PMF.pi fun _ : Fin (F.ℓ κ) => F.kskErrorLaw κ)]
      exact congrArg (PMF.bind _) (funext fun a1 => congrArg (PMF.bind _) (funext fun e0 =>
        congrArg (PMF.bind _) (funext fun e1 => by simp [mkKB])))
    have hR : ProbComp.eval (sampleKeyBundleWord F κ (polyResidues s.coeffs)) =
        kskA2Mod.bind fun kskA2 => e2Law.map fun e2 => mkKB kskA2 e2 := by
      have hA1 : ProbComp.eval (OracleComp.replicate (F.d κ) (ProbComp.sampleModNat
            ((F.q κ).size + κ) (F.q κ))) = polyMod.map (fun p => polyResidues p.coeffs) := by
        rw [eval_replicate_pmf_map (eval_sampleModNat_val _ _) (F.d κ), PMF.map_comp]; rfl
      have he1 : ProbComp.eval (OracleComp.replicate (F.d κ)
            (sampleCbdResidue (F.q κ) (F.ηKsk κ))) =
          (F.kskErrorLaw κ).map (fun p => polyResidues p.coeffs) := by
        rw [eval_replicate_pmf_map (eval_sampleCbdResidue _ _) (F.d κ),
          ReInsPIReFamily.kskErrorLaw, PMF.map_comp]; rfl
      simp only [sampleKeyBundleWord, ProbComp.eval_bind, ProbComp.eval_map,
        eval_replicate_pmf_map (eval_replicate_pmf_map hA1 (F.ℓ κ)) 2,
        eval_replicate_pmf_map (eval_replicate_pmf_map he1 (F.ℓ κ)) 2,
        PMF.bind_map, PMF.map_comp, Function.comp_def, kskA2Mod, e2Law]
      exact congrArg (PMF.bind _) (funext fun A => congrArg (PMF.map · _) (funext fun E =>
        buildKeyBundleWord_eq s A E))
    rw [hL, hR]; exact hA2.bind_left _
  have hqClose (s : R) : CloseTo (qReal s)
      (ProbComp.eval (sampleQueriesWord F Q msg κ (polyResidues s.coeffs)))
      ((Q : ℝ≥0∞) * ((F.d κ : ℝ≥0∞) * ε)) := by
    let aMod := PMF.pi fun _ : Fin Q => PMF.pi fun _ : Fin (F.d κ) => coeffMod
    let eQLaw := PMF.pi fun _ : Fin Q => ReInsPIReFamily.cbdZModLaw (F.q κ) (F.ηE κ)
    have ha : CloseTo (PMF.uniformOfFintype (Fin Q → Fin (F.d κ) → ZMod (F.q κ))) aMod
        ((Q : ℝ≥0∞) * ((F.d κ : ℝ≥0∞) * ε)) := by
      simpa only [PMF.iid_eq_pi, PMF.pi_uniformOfFintype] using (hcMod.iid (F.d κ)).iid Q
    have hqE : (F.queryErrorLaw Q κ).map (fun e r =>
        e r ⟨0, Nat.pos_of_ne_zero (two_pow_ne_zero (F.m κ))⟩) = eQLaw := by
      rw [ReInsPIReFamily.queryErrorLaw, ← PMF.pi_map (p := fun _ : Fin Q => F.queryNoiseLaw κ)
        (f := fun _ e => e ⟨0, Nat.pos_of_ne_zero (two_pow_ne_zero (F.m κ))⟩)]
      exact congrArg PMF.pi (funext fun _ => PMF.pi_map_eval _ _)
    have hL : qReal s = (PMF.uniformOfFintype (Fin Q → Fin (F.d κ) → ZMod (F.q κ))).bind fun a =>
        eQLaw.map fun e => encodeLWEQueries (a, fun r => a r ⬝ᵥ s.coeffs + e r + msg κ r) :=
      congrArg (PMF.bind _) (funext fun a => by rw [← hqE, PMF.map_comp]; rfl)
    have hR : ProbComp.eval (sampleQueriesWord F Q msg κ (polyResidues s.coeffs)) =
        aMod.bind fun a => eQLaw.map fun e =>
          encodeLWEQueries (a, fun r => a r ⬝ᵥ s.coeffs + e r + msg κ r) := by
      simp only [sampleQueriesWord, ProbComp.eval_bind, ProbComp.eval_map,
        eval_replicate_pmf_map (eval_replicate_pmf_map (eval_sampleModNat_val _ _) (F.d κ)) Q,
        eval_replicate_pmf_map (eval_sampleCbdResidue _ _) Q,
        PMF.bind_map, PMF.map_comp, Function.comp_def, aMod, eQLaw]
      exact congrArg (PMF.bind _) (funext fun a => congrArg (PMF.map · _) (funext fun e =>
        buildQueriesWord_eq s a e (msg κ)))
    rw [hL, hR]; exact ha.bind_left _
  have hExact : inspiringClientViewEnsemble F.m (fun _ => Q) F.q F.bDec F.ℓ
      (fun k => F.secretLaw k) (fun k => F.kskErrorLaw k) (fun k => F.queryErrorLaw Q k) msg κ =
      sExact.bind fun s => (kbReal s).bind fun kbW =>
        (qReal s).map fun qW => encPair encBits encBits (kbW, qW) := by
    simp only [inspiringClientViewEnsemble, inspiringClientViewLaw, encodeInspiRINGClientView,
      sExact, kbReal, qReal, PMF.map, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
      PMF.pure_bind, Function.comp_def]
  have hApprox : ProbComp.eval (Prod.snd <$> reinspireQuerySamp F Q msg κ) = sApprox.bind fun s =>
      (ProbComp.eval (sampleKeyBundleWord F κ (polyResidues s.coeffs))).bind fun kbW =>
        (ProbComp.eval (sampleQueriesWord F Q msg κ (polyResidues s.coeffs))).map
          fun qW => encPair encBits encBits (kbW, qW) := by
    have hsRep : ProbComp.eval (sampleSecretResidues (F.d κ) (F.q κ) κ (F.ηS.map (· κ))) =
        sApprox.map (fun s => polyResidues s.coeffs) := by
      cases hopt : F.ηS with
      | none => simp only [Option.map_none, sampleSecretResidues, sApprox, polyMod, hopt]; rw [
          eval_replicate_pmf_map (eval_sampleModNat_val _ _) (F.d κ), PMF.map_comp]; rfl
      | some η => simp only [Option.map_some, sampleSecretResidues, sApprox, hopt]; rw [
          eval_replicate_pmf_map (eval_sampleCbdResidue _ _) (F.d κ), PMF.map_comp]; rfl
    simp only [reinspireQuerySamp, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, hsRep,
      PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  rw [hExact, hApprox]
  refine (hsClose.bind fun s _ => (hkbClose s).bind fun kbW _ =>
    (hqClose s).map fun qW => encPair encBits encBits (kbW, qW)).mono ?_
  rw [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_natCast, ENNReal.coe_pow,
    ENNReal.coe_ofNat]; push_cast; simp only [ε, div_eq_mul_inv, one_mul]; exact le_of_eq (by ring)
private theorem reinspireServerQuerySamp_indistinguishable (F : ReInsPIReFamily)
    [∀ κ, NeZero (F.q κ)] (Q : ℕ) (msg₀ msg₁ : (κ : ℕ) → Fin Q → ZMod (F.q κ)) (hF : F.IsPolyTime)
    (hmsg₀ : ComputableInPolyTime (fun κ => inspiringMsgCoeffs (msg₀ κ)) encUnary (encList encNat))
    (hmsg₁ : ComputableInPolyTime (fun κ => inspiringMsgCoeffs (msg₁ κ)) encUnary (encList encNat))
    (hcirc : RLWEAutomorphCircularSecure F.m (fun _ => Q) F.q F.bDec F.ℓ
      (fun κ => F.secretLaw κ) (fun κ => F.kskErrorLaw κ) (fun κ => F.queryErrorLaw Q κ))
    (hlwe : DecisionModuleLWEWith (fun _ => Q) (fun _ => 1) (fun κ => 2 ^ F.m κ) F.q
      (fun κ => F.secretLaw κ) (fun κ => F.queryErrorLaw Q κ)) :
    ComputationallyIndistinguishable
      (fun κ => ProbComp.eval (Prod.snd <$> reinspireQuerySamp F Q msg₀ κ))
      (fun κ => ProbComp.eval (Prod.snd <$> reinspireQuerySamp F Q msg₁ κ)) := by
  rcases hF with ⟨hd, hq, _, hℓ, _, _, _⟩
  have hpb {f : ℕ → ℕ} (hf : ComputableInPolyTime f encUnary encUnary) : PolynomiallyBounded f := by
    obtain ⟨P, hP⟩ := hf.polyBounded_length.exists_polynomial
    obtain ⟨k, hk⟩ := PolynomiallyBounded.polynomial_eval P
    exact ⟨k, hk.mono fun n hn => by
      have h := hP n; simp only [encUnary_apply, List.length_replicate] at h; exact h.trans hn⟩
  have hε : Negligible (fun κ => (((2 * F.ℓ κ + Q + 1) * F.d κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ) :=
    Negligible.polynomiallyBounded_div (((((PolynomiallyBounded.const 2).mul (hpb hℓ)).add
      (.const Q)).add (.const 1)).mul (hpb hd)) negligible_inv_two_pow
  have hc {X Y : ℕ → PMF (List Bool)} {ε : ℕ → ℝ≥0} (h : ∀ κ, CloseTo (X κ) (Y κ) (ε κ))
      (he : Negligible ε) : ComputationallyIndistinguishable X Y :=
    fun _ _ => negligible_of_le he fun κ => Game.advantage_bind_le_of_closeTo (h κ) _
  exact ((hc (fun κ => (closeTo_reinspireServerQuerySamp_inspiringClientView F Q msg₀ κ).symm)
    hε).trans (inspiring_queries_indistinguishable F.m (fun _ => Q) F.q F.bDec F.ℓ
      (fun κ => F.secretLaw κ) (fun κ => F.kskErrorLaw κ) (fun κ => F.queryErrorLaw Q κ) msg₀ msg₁
      hd (.const Q) hℓ hq hmsg₀ hmsg₁ hcirc hlwe)).trans
    (hc (fun κ => closeTo_reinspireServerQuerySamp_inspiringClientView F Q msg₁ κ) hε)
/-! ### `SingleServerCPIR` & `PartitionedCPIR` Wrappers, Palette & Palette² Theorems -/
/-- Total decoding of a residue list into `Negacyclic (ZMod q) d`. -/
@[expose] def decodePolyResidues (d q : ℕ) (l : List ℕ) : Negacyclic (ZMod q) d :=
  Negacyclic.ofCoeffs fun i => (l.getD i.val 0 : ZMod q)
/-- Total decoding of `encodeInspiRINGClientView` into `(kb, (a, b))`. -/
@[expose] def decodeInspiRINGClientView (d Q q ℓ : ℕ) (w : List Bool) :
    InspiRINGKeyBundle d q ℓ × ((Fin Q → Fin d → ZMod q) × (Fin Q → ZMod q)) :=
  let pair := (Decoder.pair Decoder.bits Decoder.bits).decode w
  let kbL := (Decoder.list (Decoder.list (Decoder.list (Decoder.list Decoder.nat)))).decode pair.1
  let qPair := (Decoder.pair (Decoder.list (Decoder.list Decoder.nat))
    (Decoder.list Decoder.nat)).decode pair.2
  let getCt (k : ℕ) (j : Fin ℓ) : RLWECt d q :=
    let ctL := (kbL.getD k []).getD j.val []
    (decodePolyResidues d q (ctL.getD 0 []), decodePolyResidues d q (ctL.getD 1 []))
  (⟨getCt 0, getCt 1⟩, (fun r i => ((qPair.1.getD r.val []).getD i.val 0 : ZMod q),
    fun r => (qPair.2.getD r.val 0 : ZMod q)))
private theorem decodePolyResidues_polyResidues {d q : ℕ} [NeZero q] (p : Negacyclic (ZMod q) d) :
    decodePolyResidues d q (polyResidues p.coeffs) = p := by
  ext i; simp [decodePolyResidues, polyResidues, List.getD_eq_getElem?_getD]
private theorem decodeInspiRINGClientView_encode {d Q q ℓ : ℕ} [NeZero q]
    (v : InspiRINGKeyBundle d q ℓ × ((Fin Q → Fin d → ZMod q) × (Fin Q → ZMod q))) :
    decodeInspiRINGClientView d Q q ℓ (encodeInspiRINGClientView v) = v := by
  rcases v with ⟨kb, a, b⟩
  unfold decodeInspiRINGClientView encodeInspiRINGClientView encodeInspiRINGKeyBundle
    encodeLWEQueries
  simp only [Decoder.decode_enc]
  refine Prod.ext (by apply InspiRINGKeyBundle.ext <;> funext j <;> apply Prod.ext <;> ext i <;>
      simp [decodePolyResidues, keyBundleArray, List.getD_eq_getElem?_getD, j.isLt])
    (Prod.ext (funext fun r => funext fun i => by simp [List.getD_eq_getElem?_getD, r.isLt, i.isLt])
      (funext fun r => by simp [List.getD_eq_getElem?_getD, r.isLt]))
/-- Single-table ReInsPIRe (`t = 1`) as a stateless `SingleServerCPIR (Fin N) (Fin W → ZMod F.p)`.
-/
@[expose] noncomputable def reinspireSingleServerCPIR (F : ReInsPIReFamily) (N W : ℕ) :
    SingleServerCPIR (Fin N) (Fin W → ZMod F.p) where
  query κ idx :=
    reinspireQuerySamp F N (fun k r => if r = idx then ((F.q k / F.p : ℕ) : ZMod (F.q k)) else 0) κ
  answer κ D qWord :=
    let prm := F.singleParams N W κ
    let view := decodeInspiRINGClientView prm.d N prm.q prm.ℓ qWord
    encodeReInsPIReDownload prm
      (reinspireAnswer prm (fun _ => D) (fun _ => view.2.1) ⟨view.1, fun _ => view.2.2⟩)
  reconstruct κ _ sWord aWord :=
    let prm := F.singleParams N W κ
    let s := decodePolyResidues prm.d prm.q ((Decoder.list Decoder.nat).decode sWord)
    reinspireDecode prm s (decodeReInsPIReDownload prm aWord) ⟨0, Nat.zero_lt_one⟩
/-- **`PartitionedCPIR` instantiation of ReInsPIRe (`reinspirePartitionedCPIR`)**. -/
@[expose] noncomputable def reinspirePartitionedCPIR (F : ReInsPIReFamily) {P : ℕ}
    (N : Fin P → ℕ) (W : ℕ) : PartitionedCPIR P (fun c => Fin (N c)) (Fin W → ZMod F.p) where
  proto c := reinspireSingleServerCPIR F (N c) W
private theorem computableInPolyTime_oneHotMsg (F : ReInsPIReFamily) (N : ℕ)
    (hq : ComputableInPolyTime F.q encUnary encNat) (idx : Fin N) :
    ComputableInPolyTime (fun κ => inspiringMsgCoeffs
        (fun r : Fin N => if r = idx then ((F.q κ / F.p : ℕ) : ZMod (F.q κ)) else 0))
      encUnary (encList encNat) := by
  have heq : (fun κ => inspiringMsgCoeffs
      (fun r : Fin N => if r = idx then ((F.q κ / F.p : ℕ) : ZMod (F.q κ)) else 0)) =
      fun κ => (List.range N).map fun r => if r = idx.val then (F.q κ / F.p) % F.q κ else 0 := by
    funext κ; apply List.ext_getElem (by simp [inspiringMsgCoeffs]) fun r _ _ => ?_
    simp only [inspiringMsgCoeffs, List.getElem_ofFn, List.getElem_map, List.getElem_range]
    by_cases hri : r = idx.val
    · simp [hri, ZMod.val_natCast]
    · simp [Fin.ext_iff, hri]
  rw [heq]; open ComputableInPolyTime in refine mapWithInput (range.comp (const N)) ?_
  have hq1 := hq.comp (.fst encUnary encUnary)
  open ComputableInPolyTime in
  convert ite (decide_eq' (unary_to_binary.comp (.snd encUnary encUnary)) (const idx.val))
    (binary_mod' (binary_div' hq1 (const F.p)) hq1) (const 0) using 1
  funext _; simp
private theorem support_replicate_choose {α β : Type} {p : ProbComp α} {n : ℕ}
    {P : β → Prop} {g : β → α} {l : List α}
    (h1 : ∀ x ∈ (ProbComp.eval p).support, ∃ y, P y ∧ g y = x)
    (hl : l ∈ (ProbComp.eval (OracleComp.replicate n p)).support) :
    ∃ f : Fin n → β, (∀ i, P (f i)) ∧ (List.ofFn fun i => g (f i)) = l := by
  obtain ⟨hlen, hall⟩ := (ProbComp.mem_support_replicate_iff n p l).mp hl
  choose f hf hgf using fun i : Fin n => h1 (l[i.val]'(by omega)) (hall _ (List.getElem_mem _))
  exact ⟨f, hf, List.ext_getElem (by simp [hlen]) fun i hi _ => by simp [hgf ⟨i, by omega⟩]⟩
private theorem isCorrect_reinspireSingleServerCPIR (F : ReInsPIReFamily) (N W : ℕ)
    (hmargin : F.ValidMargin N W) : (reinspireSingleServerCPIR F N W).IsCorrect := by
  rw [SingleServerCPIR.isCorrect_iff_forall_mem_support]
  intro κ D idx out hout; rcases hmargin κ with ⟨hval, hnoise⟩
  let prm := F.singleParams N W κ; let : NeZero prm.q := hval.neZero_q
  let : NeZero prm.qA := ⟨hval.qAPos.ne'⟩; let : NeZero prm.qB := ⟨hval.qBPos.ne'⟩
  simp only [SingleServerCPIR.run, reinspireSingleServerCPIR, reinspireQuerySamp,
    sampleKeyBundleWord, sampleQueriesWord, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
    PMF.mem_support_bind_iff] at hout
  obtain ⟨sL, hsL, kskA2L, hkskA2, e2L, he2L, aL, haL, eL, heL, hout⟩ := hout
  have hout_eq : out = _ := (PMF.mem_support_pure_iff _ _).mp hout; subst hout_eq
  have hmod1 : ∀ x ∈ (ProbComp.eval (ProbComp.sampleModNat (prm.q.size + κ) prm.q)).support,
      ∃ z : ZMod prm.q, True ∧ z.val = x := fun x hx => by
    rw [ProbComp.eval_sampleModNat, PMF.mem_support_map_iff] at hx
    obtain ⟨_, _, rfl⟩ := hx
    exact ⟨_, trivial, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (NeZero.pos prm.q))]⟩
  have hcbd1 (η : ℕ) : ∀ x ∈ (ProbComp.eval (sampleCbdResidue prm.q η)).support,
      ∃ z : ℤ, |z| ≤ η ∧ (z : ZMod prm.q).val = x := fun x hx => by
    rw [sampleCbdResidue, ProbComp.eval_map, PMF.mem_support_map_iff] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    have hbd := Int.ofNat_le.mpr ((ProbComp.mem_support_sampleCenteredBinomial_iff η z).mp hz)
    exact ⟨z, by simpa only [← Int.natCast_natAbs] using hbd, (toNat_emod_eq_val z).symm⟩
  obtain ⟨s_int, hs_bd, hsL_eq⟩ : ∃ s_int : Negacyclic ℤ prm.d,
      (∀ i : Fin prm.d, |s_int.coeffs i| ≤ F.secretBound κ) ∧
      polyResidues (castPoly (q := prm.q) s_int).coeffs = sL := by
    cases hopt : F.ηS with
    | none =>
      simp only [Option.map_none, sampleSecretResidues, hopt] at hsL
      obtain ⟨sf, _, rfl⟩ := support_replicate_choose hmod1 hsL
      exact ⟨Negacyclic.ofCoeffs fun i => (sf i).valMinAbs, fun i => by
        simpa only [prm, ReInsPIReFamily.singleParams, ReInsPIReFamily.secretBound, hopt,
          Negacyclic.coeffs_ofCoeffs, ← Int.natCast_natAbs] using Int.ofNat_le.mpr
            (ZMod.natAbs_valMinAbs_le (sf i)),
        by simp [polyResidues, coeffs_castPoly]; rfl⟩
    | some η =>
      simp only [Option.map_some, sampleSecretResidues, hopt] at hsL
      obtain ⟨zf, hzb, rfl⟩ := support_replicate_choose (hcbd1 (η κ)) hsL
      exact ⟨Negacyclic.ofCoeffs zf, fun i => by
        simpa [ReInsPIReFamily.secretBound, hopt] using hzb i,
        by simp [polyResidues, coeffs_castPoly]; rfl⟩
  let s := castPoly (q := prm.q) s_int
  have hpoly1 : ∀ L ∈ (ProbComp.eval (OracleComp.replicate prm.d (ProbComp.sampleModNat
        (prm.q.size + κ) prm.q))).support,
      ∃ p : Negacyclic (ZMod prm.q) prm.d, True ∧ polyResidues p.coeffs = L := fun _ hL => by
    obtain ⟨f, _, rfl⟩ := support_replicate_choose hmod1 hL
    exact ⟨Negacyclic.ofCoeffs f, trivial, rfl⟩
  have hcbdP (η : ℕ) : ∀ L ∈ (ProbComp.eval (OracleComp.replicate prm.d
        (sampleCbdResidue prm.q η))).support, ∃ p : Negacyclic ℤ prm.d,
      (∀ i, |p.coeffs i| ≤ η) ∧ polyResidues (castPoly (q := prm.q) p).coeffs = L := fun _ hL => by
    obtain ⟨f, hf, rfl⟩ := support_replicate_choose (hcbd1 η) hL
    exact ⟨Negacyclic.ofCoeffs f, hf, by simp [polyResidues, coeffs_castPoly]⟩
  obtain ⟨kskA2, _, hkskA2_eq⟩ := support_replicate_choose
    (fun _ hL => support_replicate_choose hpoly1 hL) hkskA2
  obtain ⟨e2, he2_bd, he2_eq⟩ := support_replicate_choose
    (fun _ hL => support_replicate_choose (hcbdP (F.ηKsk κ)) hL) he2L
  obtain ⟨afP, _, ha_eq⟩ := support_replicate_choose hpoly1 haL
  obtain ⟨ef, hef_bd, heL_eq⟩ := support_replicate_choose (hcbd1 (F.ηE κ)) heL
  have hkb_w := buildKeyBundleWord_eq (b_dec := prm.bDec) s kskA2 (fun k j => castPoly (e2 k j))
  rw [hsL_eq, hkskA2_eq, he2_eq] at hkb_w
  change buildKeyBundleWord (F.d κ) (F.q κ) (F.bDec κ) (F.ℓ κ) sL kskA2L e2L = _ at hkb_w
  have hq_w := buildQueriesWord_eq s (fun r => (afP r).coeffs) (fun r => (ef r : ZMod prm.q))
    (fun r => if r = idx then (prm.delta : ZMod prm.q) else 0)
  rw [hsL_eq, ha_eq, heL_eq] at hq_w
  change buildQueriesWord (F.q κ) N sL aL eL
    (inspiringMsgCoeffs fun r => if r = idx then ((F.q κ / F.p : ℕ) : ZMod (F.q κ)) else 0) = _
    at hq_w
  have hdec (kb : InspiRINGKeyBundle prm.d prm.q (F.ℓ κ))
      (q : (Fin N → Fin prm.d → ZMod prm.q) × (Fin N → ZMod prm.q)) :
      decodeInspiRINGClientView prm.d N prm.q prm.ℓ
        (encPair encBits encBits (encodeInspiRINGKeyBundle kb, encodeLWEQueries q)) =
        (kb, q) := decodeInspiRINGClientView_encode (kb, q)
  rw [hkb_w, hq_w, ← hsL_eq, Decoder.decode_enc, decodePolyResidues_polyResidues, hdec,
    decodeReInsPIReDownload_encode]
  have hmax : prm.maxHeight = N :=
    Finset.sup_const (s := (Finset.univ : Finset (Fin 1))) Finset.univ_nonempty N
  exact congrFun (reinspire_correct prm hval (F.secretBound κ) (F.ηKsk κ) (F.ηE κ) s_int hs_bd
    _ (e2 0) (e2 1)
    ⟨fun _ => by simp only [rlwePhase]; rw [add_assoc, add_sub_cancel_left],
     fun _ => by simp only [rlwePhase]; rw [add_assoc, add_sub_cancel_left]⟩
    (he2_bd 0) (he2_bd 1) (fun _ => D) (fun _ r => (afP r).coeffs) (fun _ => ef)
    (fun _ => hef_bd) (fun _ => idx) (by rw [hmax]; exact hnoise)) ⟨0, Nat.zero_lt_one⟩
/-- **`reinspire_isPartitionedCPIR`**: `reinspirePartitionedCPIR F N W` is a zero-error, exact
1-scan, uniform strict-PPT `PartitionedCPIR` instantiation under rank-1 `DecisionModuleLWEWith`
and `InspiRING.RLWEAutomorphCircularSecure`. -/
theorem reinspire_isPartitionedCPIR (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)]
    {P : ℕ} (N : Fin P → ℕ) (W : ℕ) (hF : F.IsPolyTime)
    (hmargin : ∀ c : Fin P, F.ValidMargin (N c) W)
    (hcirc : ∀ c : Fin P, RLWEAutomorphCircularSecure F.m (fun _ => N c) F.q F.bDec F.ℓ
      (fun κ => F.secretLaw κ) (fun κ => F.kskErrorLaw κ) (fun κ => F.queryErrorLaw (N c) κ))
    (hlwe : ∀ c : Fin P, DecisionModuleLWEWith (fun _ => N c) (fun _ => 1) (fun κ => 2 ^ F.m κ) F.q
      (fun κ => F.secretLaw κ) (fun κ => F.queryErrorLaw (N c) κ)) :
    let S := reinspirePartitionedCPIR F N W
    (∀ κ (D : PartitionedDB P (fun c => Fin (N c)) (Fin W → ZMod F.p)) idx,
      ProbComp.eval (batchRun S κ D idx) = PMF.pure (fun c => D c (idx c))) ∧
    (∀ κ (D : PartitionedDB P (fun c => Fin (N c)) (Fin W → ZMod F.p)) idx,
      batchFailureProb S κ D idx = 0) ∧
    (∀ c : Fin P, (S.proto c).IsCompPrivate) ∧
    (∀ c i, IsPPTOn encUnary encBits (fun κ => (S.proto c).serverQuery κ i)) :=
  ⟨isCorrect_partitionedCPIR _ fun c => isCorrect_reinspireSingleServerCPIR F (N c) W (hmargin c),
   fun κ D idx => batchFailureProb_eq_zero_of_isCorrect _
     (fun c => isCorrect_reinspireSingleServerCPIR F (N c) W (hmargin c)) κ D idx,
   fun c i₀ i₁ => reinspireServerQuerySamp_indistinguishable F (N c) _ _ hF
     (computableInPolyTime_oneHotMsg F (N c) hF.2.1 i₀)
     (computableInPolyTime_oneHotMsg F (N c) hF.2.1 i₁) (hcirc c) (hlwe c),
   fun c i => isPPTOn_reinspireServerQuerySamp F (N c) _ hF
     (computableInPolyTime_oneHotMsg F (N c) hF.2.1 i)⟩
/-- **1-round Palette & 2-round adaptive Palette² privacy (`DecisionModuleLWEWith` +
`RLWEAutomorphCircularSecure`)**, supporting short CBD secrets with lossy `(q_a, q_b)` switch. -/
theorem reinspire_palette_and_palette2_private_with (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)]
    {P₁ P₂ : ℕ} (N₁ : Fin P₁ → ℕ) (N₂ : Fin P₂ → ℕ) (W₁ W₂ : ℕ)
    (nextIdx : (Fin P₁ → Fin W₁ → ZMod F.p) → (c : Fin P₂) → Fin (N₂ c)) (hF : F.IsPolyTime)
    (hmargin₁ : ∀ c : Fin P₁, F.ValidMargin (N₁ c) W₁)
    (hmargin₂ : ∀ c : Fin P₂, F.ValidMargin (N₂ c) W₂)
    (hcirc₁ : ∀ c : Fin P₁, RLWEAutomorphCircularSecure F.m (fun _ => N₁ c) F.q F.bDec F.ℓ
      (fun κ => F.secretLaw κ) (fun κ => F.kskErrorLaw κ) (fun κ => F.queryErrorLaw (N₁ c) κ))
    (hcirc₂ : ∀ c : Fin P₂, RLWEAutomorphCircularSecure F.m (fun _ => N₂ c) F.q F.bDec F.ℓ
      (fun κ => F.secretLaw κ) (fun κ => F.kskErrorLaw κ) (fun κ => F.queryErrorLaw (N₂ c) κ))
    (hlwe₁ : ∀ c : Fin P₁, DecisionModuleLWEWith (fun _ => N₁ c) (fun _ => 1)
      (fun κ => 2 ^ F.m κ) F.q (fun κ => F.secretLaw κ) (fun κ => F.queryErrorLaw (N₁ c) κ))
    (hlwe₂ : ∀ c : Fin P₂, DecisionModuleLWEWith (fun _ => N₂ c) (fun _ => 1)
      (fun κ => 2 ^ F.m κ) F.q (fun κ => F.secretLaw κ) (fun κ => F.queryErrorLaw (N₂ c) κ)) :
    let S₁ := reinspirePartitionedCPIR F N₁ W₁; let S₂ := reinspirePartitionedCPIR F N₂ W₂
    S₁.toSingleServerCPIR.IsCompPrivate ∧
    (∀ κ (D₁ : PartitionedDB P₁ (fun c => Fin (N₁ c)) (Fin W₁ → ZMod F.p))
      (D₂ : PartitionedDB P₂ (fun c => Fin (N₂ c)) (Fin W₂ → ZMod F.p)) i₁,
      ProbComp.eval (twoHopRun S₁.toSingleServerCPIR S₂.toSingleServerCPIR nextIdx κ
          D₁.toBatchFn D₂.toBatchFn i₁) =
        PMF.pure (fun c => D₂ c (nextIdx (fun c₁ => D₁ c₁ (i₁ c₁)) c))) ∧
    (∀ (D₁ : PartitionedDB P₁ (fun c => Fin (N₁ c)) (Fin W₁ → ZMod F.p)) i₁ i₁',
      ComputationallyIndistinguishable
        (fun κ => (ProbComp.eval (twoHopServerView S₁.toSingleServerCPIR S₂.toSingleServerCPIR
          nextIdx κ D₁.toBatchFn i₁)).map (encPair encBits encBits))
        (fun κ => (ProbComp.eval (twoHopServerView S₁.toSingleServerCPIR S₂.toSingleServerCPIR
          nextIdx κ D₁.toBatchFn i₁')).map (encPair encBits encBits))) := by
  have h1 := reinspire_isPartitionedCPIR F N₁ W₁ hF hmargin₁ hcirc₁ hlwe₁
  have h2 := reinspire_isPartitionedCPIR F N₂ W₂ hF hmargin₂ hcirc₂ hlwe₂
  have hc1 := fun c => isCorrect_reinspireSingleServerCPIR F (N₁ c) W₁ (hmargin₁ c)
  exact ⟨isCompPrivate_toSingleServerCPIR _ h1.2.2.1 h1.2.2.2,
    fun κ D₁ D₂ i₁ => palette2_partitioned_twoHopRun_correct _ _ nextIdx hc1
      (fun c => isCorrect_reinspireSingleServerCPIR F (N₂ c) W₂ (hmargin₂ c)) κ D₁ D₂ i₁,
    fun D₁ i₁ i₁' => palette2_partitioned_adaptivePrivate _ _ nextIdx hc1
      h1.2.2.1 h2.2.2.1 h1.2.2.2 h2.2.2.2 D₁ i₁ i₁'⟩
/-- **1-round Palette & 2-round adaptive Palette² privacy from standard rank-1 `DecisionModuleLWE`
+ `RLWEAutomorphCircularSecure`** (`reinspire_palette_and_palette2_private`). -/
theorem reinspire_palette_and_palette2_private (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)]
    (hunif : F.ηS = none) {P₁ P₂ : ℕ} (N₁ : Fin P₁ → ℕ) (N₂ : Fin P₂ → ℕ) (W₁ W₂ : ℕ)
    (nextIdx : (Fin P₁ → Fin W₁ → ZMod F.p) → (c : Fin P₂) → Fin (N₂ c)) (hF : F.IsPolyTime)
    (hmargin₁ : ∀ c : Fin P₁, F.ValidMargin (N₁ c) W₁)
    (hmargin₂ : ∀ c : Fin P₂, F.ValidMargin (N₂ c) W₂)
    (hcirc₁ : ∀ c : Fin P₁, RLWEAutomorphCircularSecure F.m (fun _ => N₁ c) F.q F.bDec F.ℓ
      (fun κ => PMF.uniformOfFintype (Fin 1 → Fin (2 ^ F.m κ) → ZMod (F.q κ)))
      (fun κ => F.kskErrorLaw κ) (fun κ => F.queryErrorLaw (N₁ c) κ))
    (hcirc₂ : ∀ c : Fin P₂, RLWEAutomorphCircularSecure F.m (fun _ => N₂ c) F.q F.bDec F.ℓ
      (fun κ => PMF.uniformOfFintype (Fin 1 → Fin (2 ^ F.m κ) → ZMod (F.q κ)))
      (fun κ => F.kskErrorLaw κ) (fun κ => F.queryErrorLaw (N₂ c) κ))
    (hlwe₁ : ∀ c : Fin P₁, DecisionModuleLWE (fun _ => N₁ c) (fun _ => 1)
      (fun κ => 2 ^ F.m κ) F.q (fun κ => F.queryNoiseLaw κ))
    (hlwe₂ : ∀ c : Fin P₂, DecisionModuleLWE (fun _ => N₂ c) (fun _ => 1)
      (fun κ => 2 ^ F.m κ) F.q (fun κ => F.queryNoiseLaw κ)) :
    let S₁ := reinspirePartitionedCPIR F N₁ W₁; let S₂ := reinspirePartitionedCPIR F N₂ W₂
    S₁.toSingleServerCPIR.IsCompPrivate ∧
    (∀ κ (D₁ : PartitionedDB P₁ (fun c => Fin (N₁ c)) (Fin W₁ → ZMod F.p))
      (D₂ : PartitionedDB P₂ (fun c => Fin (N₂ c)) (Fin W₂ → ZMod F.p)) i₁,
      ProbComp.eval (twoHopRun S₁.toSingleServerCPIR S₂.toSingleServerCPIR nextIdx κ
          D₁.toBatchFn D₂.toBatchFn i₁) =
        PMF.pure (fun c => D₂ c (nextIdx (fun c₁ => D₁ c₁ (i₁ c₁)) c))) ∧
    (∀ (D₁ : PartitionedDB P₁ (fun c => Fin (N₁ c)) (Fin W₁ → ZMod F.p)) i₁ i₁',
      ComputationallyIndistinguishable
        (fun κ => (ProbComp.eval (twoHopServerView S₁.toSingleServerCPIR S₂.toSingleServerCPIR
          nextIdx κ D₁.toBatchFn i₁)).map (encPair encBits encBits))
        (fun κ => (ProbComp.eval (twoHopServerView S₁.toSingleServerCPIR S₂.toSingleServerCPIR
          nextIdx κ D₁.toBatchFn i₁')).map (encPair encBits encBits))) := by
  have hsec : (fun κ => F.secretLaw κ) =
      fun κ => PMF.uniformOfFintype (Fin 1 → Fin (2 ^ F.m κ) → ZMod (F.q κ)) :=
    funext fun κ => by simp [ReInsPIReFamily.secretLaw, hunif]
  exact reinspire_palette_and_palette2_private_with F N₁ N₂ W₁ W₂ nextIdx hF hmargin₁ hmargin₂
    (fun c => by simpa only [hsec] using hcirc₁ c) (fun c => by simpa only [hsec] using hcirc₂ c)
    (fun c => by simpa only [hsec, ReInsPIReFamily.queryErrorLaw] using
      (decisionModuleLWE_iff_decisionModuleLWEWith _ _ _ _ _).mp (hlwe₁ c))
    (fun c => by simpa only [hsec, ReInsPIReFamily.queryErrorLaw] using
      (decisionModuleLWE_iff_decisionModuleLWEWith _ _ _ _ _).mp (hlwe₂ c))

/-! ## Section 5: Concrete Non-Vacuity Witness (`d = 4, P = 2, N = ![2, 3], W = 2, p = 2`) -/

/-- Concrete ReInsPIRe (`t = 1`) witness parameters (`d=4, P=2, N=![2,3], W=2, p=2, q=65537`). -/
@[expose] def reinspireWitnessParams : ReInsPIReParams where
  m := 2; q := 65537; p := 2; bDec := 6; ℓ := 3
  qA := 4096; qB := 1024; qReq := 65537; P := 2; N := ![2, 3]; W := 2
/-- **Concrete non-vacuity witness (`witness_reinspire_d4_p2`)**: verifies exact multi-table
retrieval with `B_e = B_ksk = B_s = 1`, asymmetric `(4096, 1024)` switch (`B_ms = 64`),
`B_pack = 9216`, `4 * 9283 + 1 = 37133 < 65537`, and wire counts (`901` upload, `88` download). -/
theorem witness_reinspire_d4_p2
    (D : ReInsPIReDB reinspireWitnessParams)
    (a : (c : Fin 2) → Fin ((![2, 3] : Fin 2 → ℕ) c) → Fin 4 → ZMod 65537)
    (ksk5A kskNegA : Fin 3 → Negacyclic (ZMod 65537) 4)
    (idx : (c : Fin 2) → Fin ((![2, 3] : Fin 2 → ℕ) c)) :
    let prm := reinspireWitnessParams
    let s_int : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
    let s : Negacyclic (ZMod 65537) 4 := castPoly s_int
    let e5 : Fin 3 → Negacyclic ℤ 4 := fun _ => Negacyclic.ofCoeffs ![1, 0, -1, 0]
    let eNeg : Fin 3 → Negacyclic ℤ 4 := fun _ => Negacyclic.ofCoeffs ![0, 1, 0, -1]
    let kb : InspiRINGKeyBundle 4 65537 3 :=
      { ksk5 := fun j => (ksk5A j, ksk5A j * s + (2 ^ (j.val * 6) : ZMod 65537) •
          galoisAutomorph (two_pow_ne_zero 2) 5 odd_five s + castPoly (e5 j))
        kskNeg := fun j => (kskNegA j, kskNegA j * s + (2 ^ (j.val * 6) : ZMod 65537) •
          galoisAutomorph (two_pow_ne_zero 2) (2 * 2 ^ 2 - 1)
            (odd_two_mul_two_pow_sub_one 2) s + castPoly (eNeg j)) }
    let qry := reinspireQuery prm s kb a (fun _ _ => 1) idx
    let ans := reinspireAnswer prm D a qry
    let u : ReInsPIReUploadWire prm := ⟨kb, qry.bodies⟩
    (prm.numBlocks = 1 ∧ prm.totalRows = 5 ∧ prm.maxHeight = 3 ∧
      asymModSwitchNoiseBound 65537 4096 1024 4 1 = 64 ∧
      inspiringPackNoiseBound 2 3 (2 ^ 6) 1 = 9216) ∧
    (reinspireDecode prm s ans = fun c => D c (idx c)) ∧
    ((encodeReInsPIReUpload prm u).length = 901 ∧
      (encodeReInsPIReDownload prm ans).length = 88) := by
  extract_lets prm s_int s e5 eNeg kb qry ans u
  have hval : prm.Valid := ⟨by decide, ⟨32768, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩
  have hmax : prm.maxHeight = 3 := by change Finset.univ.sup (![2, 3] : Fin 2 → ℕ) = 3; decide
  have htot : prm.totalRows = 5 := by change ∑ c : Fin 2, (![2, 3] : Fin 2 → ℕ) c = 5; decide
  have hclog_q : Nat.clog 2 65537 = 17 := le_antisymm (Nat.clog_le_of_le_pow (by decide)) (by
    by_contra hlt; have h16 : Nat.clog 2 65537 ≤ 16 := by omega
    have := (Nat.le_pow_clog (by decide) 65537).trans (Nat.pow_le_pow_right (by decide) h16); omega)
  have hclog_a : Nat.clog 2 4096 = 12 := Nat.clog_pow 2 12 (by decide)
  have hclog_b : Nat.clog 2 1024 = 10 := Nat.clog_pow 2 10 (by decide)
  have hms : asymModSwitchNoiseBound 65537 4096 1024 4 1 = 64 := by decide
  have hpk : inspiringPackNoiseBound 2 3 (2 ^ 6) 1 = 9216 := by decide
  have hkb : IsInspiRINGKeyBundle (m := 2) (q := 65537) (ℓ := 3) 6 s kb e5 eNeg := by
    constructor <;> (intro _; simp only [kb, rlwePhase]; rw [add_assoc, add_sub_cancel_left])
  refine ⟨⟨by decide, htot, hmax, hms, hpk⟩, ?_, ?_⟩
  · refine reinspire_correct prm hval 1 1 1 s_int (fun i => by fin_cases i <;> decide) kb e5 eNeg
      hkb (fun _ i => by fin_cases i <;> decide) (fun _ i => by fin_cases i <;> decide)
      D a (fun _ _ => 1) (fun _ _ => by decide) idx ?_
    rw [hmax]; change 2 * 2 * (3 * (2 - 1) * 1 + inspiringPackNoiseBound 2 3 (2 ^ 6) 1 +
      asymModSwitchNoiseBound 65537 4096 1024 4 1) + 65537 % 2 < 65537; rw [hms, hpk]; decide
  · obtain ⟨hu, hd⟩ := reinspire_communication_bits_eq prm u ans
    rw [hu, hd]; dsimp only [prm, reinspireWitnessParams, ReInsPIReParams.d]
    rw [hclog_q, hclog_a, hclog_b]; decide
end PaperLib.InformationTheory.Cryptography.ComputationalPIR
