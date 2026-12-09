/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Computational.LWE.Module
public import CslibFrontier.Foundations.Algebra.Negacyclic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import PaperLib.InformationTheory.Cryptography.ComputationalPIR.Basic
public import PaperLib.InformationTheory.Cryptography.ComputationalPIR.Partitioned
public import PaperLib.InformationTheory.Cryptography.ComputationalPIR.PartitionedSecurity
public import PaperLib.InformationTheory.Cryptography.ComputationalPIR.ReInsPIRe
public import PaperLib.InformationTheory.Cryptography.RingLWE.AutomorphismKeySwitch
public import PaperLib.InformationTheory.Cryptography.RingLWE.InspiRING

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full ReInsPIRe (`t > 1` RGSW + Monomial Folding) & `vReinsPIRe` Verifiable PIR
1. RGSW & External Product (`RGSWCt`, `rgswExternalProduct`, `rgswCMux`)
2. CMux Tree & Monomial Folding (`cmuxTree`, `monomialFold`, `reinspire2D_cmuxTree_correct`)
3. `vReinsPIRe` Verifiable PIR (`vReinsPIReVerify`, `vReinsPIRe_statistical_soundness_le`)
4. Non-Vacuity Witnesses (`witness_2dim_d4_t2`, `witness_vreinspire_p7_k2`)
Refs: Mahdavi et al. IEEE S&P 2026; Gentry et al. CRYPTO 2013; Chillotti et al. ASIACRYPT 2016;
de Castro & Lee USENIX Security 2024; Damgård et al. CRYPTO 2012.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ComputationalPIR

open PaperLib.InformationTheory.Cryptography.RingLWE
open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal Matrix

/-! ## Section 1: RGSW Ciphertexts, External Product, and CMux -/

/-- RGSW ciphertext over `Negacyclic (ZMod q) d` of gadget length `ℓ`: a pair `(C₀, C₁)` of
`ℓ`-tuples of RLWE ciphertexts encrypting `g_j • (-m * s)` and `g_j • m` respectively. -/
abbrev RGSWCt (d q ℓ : ℕ) : Type :=
  (Fin ℓ → RLWECt d q) × (Fin ℓ → RLWECt d q)

/-- Phase predicate stating that `C : RGSWCt d q ℓ` is a valid base-`2^b` RGSW encryption of
`m` under secret `s` with integer error polynomials `(e0, e1)`. -/
@[expose] def IsRGSWCt {d q ℓ : ℕ} (b : ℕ) (s m : Negacyclic (ZMod q) d)
    (C : RGSWCt d q ℓ) (e0 e1 : Fin ℓ → Negacyclic ℤ d) : Prop :=
  (∀ j : Fin ℓ,
    rlwePhase s (C.1 j) = (2 ^ (j.val * b) : ZMod q) • (-m * s) + castPoly (e0 j)) ∧
  (∀ j : Fin ℓ,
    rlwePhase s (C.2 j) = (2 ^ (j.val * b) : ZMod q) • m + castPoly (e1 j))

/-- Construct an RGSW ciphertext encrypting `m` under `s` with masks `(a0, a1)` and errors
`(e0, e1)`. -/
@[expose] def rgswEncrypt {d q ℓ : ℕ} (b : ℕ) (s m : Negacyclic (ZMod q) d)
    (a0 a1 : Fin ℓ → Negacyclic (ZMod q) d) (e0 e1 : Fin ℓ → Negacyclic ℤ d) : RGSWCt d q ℓ :=
  (fun j => (a0 j, a0 j * s + (2 ^ (j.val * b) : ZMod q) • (-m * s) + castPoly (e0 j)),
   fun j => (a1 j, a1 j * s + (2 ^ (j.val * b) : ZMod q) • m + castPoly (e1 j)))

/-- `rgswEncrypt` satisfies `IsRGSWCt` unconditionally. -/
theorem isRGSWCt_rgswEncrypt {d q ℓ : ℕ} (b : ℕ) (s m : Negacyclic (ZMod q) d)
    (a0 a1 : Fin ℓ → Negacyclic (ZMod q) d) (e0 e1 : Fin ℓ → Negacyclic ℤ d) :
    IsRGSWCt b s m (rgswEncrypt b s m a0 a1 e0 e1) e0 e1 := by
  constructor <;> (intro j; simp only [rgswEncrypt, rlwePhase]; ring)

/-- Base-`2^b` RGSW external product `C ⊡ ct`: decomposes `ct.1` and `ct.2` with `polyDecomp b ℓ`
and takes the polynomial inner product against `(C.1, C.2)`. -/
@[expose] def rgswExternalProduct {d q : ℕ} (b ℓ : ℕ) (C : RGSWCt d q ℓ)
    (ct : RLWECt d q) : RLWECt d q :=
  let u0 := polyDecomp b ℓ ct.1
  let u1 := polyDecomp b ℓ ct.2
  (∑ j : Fin ℓ, castPoly (u0 j) * (C.1 j).1 + ∑ j : Fin ℓ, castPoly (u1 j) * (C.2 j).1,
   ∑ j : Fin ℓ, castPoly (u0 j) * (C.1 j).2 + ∑ j : Fin ℓ, castPoly (u1 j) * (C.2 j).2)

/-- Exact integer external-product noise polynomial over `Negacyclic ℤ d`. -/
@[expose] def rgswExtNoise {d q : ℕ} (b ℓ : ℕ) (ct : RLWECt d q)
    (e0 e1 : Fin ℓ → Negacyclic ℤ d) : Negacyclic ℤ d :=
  ksNoise (polyDecomp b ℓ ct.1) e0 + ksNoise (polyDecomp b ℓ ct.2) e1

/-- **Exact RGSW external-product phase identity**: under `q ≤ 2 ^ (ℓ * b)`,
`rlwePhase s (rgswExternalProduct b ℓ C ct) = m * rlwePhase s ct + castPoly (rgswExtNoise ...)`. -/
theorem rgswExternalProduct_phase {d q : ℕ} [NeZero q] (b ℓ : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (s m : Negacyclic (ZMod q) d) (C : RGSWCt d q ℓ) (e0 e1 : Fin ℓ → Negacyclic ℤ d)
    (hC : IsRGSWCt b s m C e0 e1) (ct : RLWECt d q) :
    rlwePhase s (rgswExternalProduct b ℓ C ct) =
      m * rlwePhase s ct + castPoly (rgswExtNoise b ℓ ct e0 e1) := by
  let u0 := polyDecomp b ℓ ct.1; let u1 := polyDecomp b ℓ ct.2
  have hhalf (u : Fin ℓ → Negacyclic ℤ d) (K : Fin ℓ → RLWECt d q) (a : Negacyclic (ZMod q) d)
      (ha : (∑ j : Fin ℓ, (2 ^ (j.val * b) : ZMod q) • castPoly (u j)) = a)
      (msg : Negacyclic (ZMod q) d) (e : Fin ℓ → Negacyclic ℤ d)
      (hK : ∀ j : Fin ℓ, rlwePhase s (K j) = (2 ^ (j.val * b) : ZMod q) • msg + castPoly (e j)) :
      (∑ j : Fin ℓ, castPoly (q := q) (u j) * (K j).2) -
        (∑ j : Fin ℓ, castPoly (q := q) (u j) * (K j).1) * s =
          a * msg + castPoly (ksNoise u e) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    calc (∑ j : Fin ℓ, (castPoly (q := q) (u j) * (K j).2 - castPoly (q := q) (u j) * (K j).1 * s))
        = ∑ j : Fin ℓ, castPoly (q := q) (u j) * rlwePhase s (K j) :=
          Finset.sum_congr rfl fun j _ => by simp only [rlwePhase]; ring
      _ = ∑ j : Fin ℓ, (castPoly (q := q) (u j) * ((2 ^ (j.val * b) : ZMod q) • msg) +
            castPoly (q := q) (u j) * castPoly (e j)) :=
          Finset.sum_congr rfl fun j _ => by rw [hK j, mul_add]
      _ = (∑ j : Fin ℓ, (2 ^ (j.val * b) : ZMod q) • castPoly (q := q) (u j)) * msg +
            castPoly (ksNoise u e) := by
          rw [Finset.sum_add_distrib, Finset.sum_mul, ksNoise, map_sum]
          exact congrArg₂ (· + ·)
            (Finset.sum_congr rfl fun _ _ => by rw [mul_smul_comm, smul_mul_assoc])
            (Finset.sum_congr rfl fun _ _ => by rw [map_mul])
      _ = a * msg + castPoly (ksNoise u e) := by rw [ha]
  have h1 := hhalf u0 C.1 ct.1 (polyDecomp_recompose b ℓ hq ct.1) (-m * s) e0 hC.1
  have h2 := hhalf u1 C.2 ct.2 (polyDecomp_recompose b ℓ hq ct.2) m e1 hC.2
  simp only [rgswExternalProduct, rgswExtNoise, rlwePhase, map_add]
  change (∑ j, castPoly (q := q) (u0 j) * (C.1 j).2 + ∑ j, castPoly (q := q) (u1 j) * (C.2 j).2) -
    (∑ j, castPoly (q := q) (u0 j) * (C.1 j).1 + ∑ j, castPoly (q := q) (u1 j) * (C.2 j).1) * s = _
  rw [add_mul]; linear_combination h1 + h2

/-- **`ℓ_∞` noise bound for RGSW external product**: whenever `2 ^ b ≤ B_u` and
`‖e0 j‖_∞, ‖e1 j‖_∞ ≤ B_rgsw`, every coefficient of `rgswExtNoise` has absolute value at most
`2 * ℓ * d * B_u * B_rgsw`. -/
theorem abs_rgswExternalProduct_noise_le {d q : ℕ} (b ℓ B_u B_rgsw : ℕ) (hBu : 2 ^ b ≤ B_u)
    (ct : RLWECt d q) (e0 e1 : Fin ℓ → Negacyclic ℤ d)
    (he0 : ∀ j i, |(e0 j).coeffs i| ≤ B_rgsw) (he1 : ∀ j i, |(e1 j).coeffs i| ≤ B_rgsw)
    (i : Fin d) : |(rgswExtNoise b ℓ ct e0 e1).coeffs i| ≤ 2 * ℓ * d * B_u * B_rgsw := by
  have hb0 := abs_ksNoise_le
    (fun j r => (abs_polyDecomp_le b ℓ ct.1 j r).trans (Int.ofNat_le.mpr hBu)) he0 i
  have hb1 := abs_ksNoise_le
    (fun j r => (abs_polyDecomp_le b ℓ ct.2 j r).trans (Int.ofNat_le.mpr hBu)) he1 i
  simp only [rgswExtNoise, Negacyclic.coeffs_add, Pi.add_apply]
  calc |_| ≤ |(ksNoise (polyDecomp b ℓ ct.1) e0).coeffs i| +
        |(ksNoise (polyDecomp b ℓ ct.2) e1).coeffs i| := abs_add_le _ _
    _ ≤ (ℓ * d * B_u * B_rgsw : ℕ) + (ℓ * d * B_u * B_rgsw : ℕ) := add_le_add hb0 hb1
    _ = ((2 * ℓ * d * B_u * B_rgsw : ℕ) : ℤ) := by push_cast; ring

/-- Homomorphic CMux gate: `CMux(C, ct₀, ct₁) := ct₀ + C ⊡ (ct₁ - ct₀)`. -/
@[expose] def rgswCMux {d q : ℕ} (b ℓ : ℕ) (C : RGSWCt d q ℓ)
    (ct0 ct1 : RLWECt d q) : RLWECt d q := ct0 + rgswExternalProduct b ℓ C (ct1 - ct0)

/-- **General RGSW CMux phase identity**:
`rlwePhase s (rgswCMux b ℓ C ct0 ct1) = (1 - m) * rlwePhase s ct0 + m * rlwePhase s ct1 + e_ext`.
-/
theorem rgswCMux_phase {d q : ℕ} [NeZero q] (b ℓ : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (s m : Negacyclic (ZMod q) d) (C : RGSWCt d q ℓ) (e0 e1 : Fin ℓ → Negacyclic ℤ d)
    (hC : IsRGSWCt b s m C e0 e1) (ct0 ct1 : RLWECt d q) :
    rlwePhase s (rgswCMux b ℓ C ct0 ct1) = (1 - m) * rlwePhase s ct0 + m * rlwePhase s ct1 +
      castPoly (rgswExtNoise b ℓ (ct1 - ct0) e0 e1) := by
  rw [rgswCMux, rlwePhase_add, rgswExternalProduct_phase b ℓ hq s m C e0 e1 hC (ct1 - ct0),
    rlwePhase_sub]; ring

/-- Boolean CMux phase and noise bound: when `C` encrypts `if bit then 1 else 0`,
`rgswCMux` selects `ct1` (if `bit`) or `ct0` (if `!bit`) with additive external-product noise
at most `2 * ℓ * d * B_u * B_rgsw`. -/
theorem rgswCMux_phase_bool {d q : ℕ} [NeZero q] (b ℓ B_u B_rgsw : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b)) (hBu : 2 ^ b ≤ B_u)
    (s : Negacyclic (ZMod q) d) (bit : Bool) (C : RGSWCt d q ℓ)
    (e0 e1 : Fin ℓ → Negacyclic ℤ d)
    (hC : IsRGSWCt b s (if bit then 1 else 0) C e0 e1) (he0 : ∀ j i, |(e0 j).coeffs i| ≤ B_rgsw)
    (he1 : ∀ j i, |(e1 j).coeffs i| ≤ B_rgsw) (ct0 ct1 : RLWECt d q) :
    let e_ext := rgswExtNoise b ℓ (ct1 - ct0) e0 e1
    rlwePhase s (rgswCMux b ℓ C ct0 ct1) =
      rlwePhase s (if bit then ct1 else ct0) + castPoly e_ext ∧
    ∀ i : Fin d, |e_ext.coeffs i| ≤ 2 * ℓ * d * B_u * B_rgsw :=
  ⟨by rw [rgswCMux_phase b ℓ hq s (if bit then 1 else 0) C e0 e1 hC ct0 ct1]
      cases bit <;> simp,
   abs_rgswExternalProduct_noise_le b ℓ B_u B_rgsw hBu (ct1 - ct0) e0 e1 he0 he1⟩

/-! ## Section 2: Binary CMux Tree, Monomial Folding, and `t > 1` ReInsPIRe -/

/-- Reconstruct a `Fin (2 ^ k)` index from its `k` LSB-first Boolean selector bits. -/
@[expose] def cmuxIdx : ∀ k : ℕ, (Fin k → Bool) → Fin (2 ^ k)
  | 0, _ => ⟨0, Nat.zero_lt_one⟩
  | k + 1, bits => ⟨2 * (cmuxIdx k fun lvl => bits lvl.succ).val + if bits 0 then 1 else 0, by
      have hr := (cmuxIdx k fun lvl => bits lvl.succ).isLt; rw [pow_succ']; split_ifs <;> omega⟩

/-- Testing the LSB-first `Nat.testBit` sequence of `r : Fin (2 ^ k)` recovers `r`. -/
theorem cmuxIdx_testBit :
    ∀ {k : ℕ} (r : Fin (2 ^ k)), cmuxIdx k (fun i => r.val.testBit i.val) = r
  | 0, r => Fin.ext (by have := r.isLt; simp only [pow_zero] at this; omega)
  | k + 1, r => by
      have ih := cmuxIdx_testBit (⟨r.val / 2, by
        have hr : r.val < 2 * 2 ^ k := by simpa [pow_succ'] using r.isLt
        omega⟩ : Fin (2 ^ k))
      ext; simp only [cmuxIdx]
      rw [show (fun lvl : Fin k => r.val.testBit lvl.succ.val) =
          fun lvl : Fin k => (r.val / 2).testBit lvl.val from
        funext fun lvl => by rw [Fin.val_succ, Nat.testBit_succ], ih]
      change 2 * (r.val / 2) + (if r.val.testBit 0 then 1 else 0) = r.val
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one r.val with h | h <;> simp [h] <;> omega

/-- Binary CMux tree of depth `k` (`t = 2 ^ k`) folding `2 ^ k` RLWE ciphertexts into `1` RLWE
ciphertext using `k` RGSW selector ciphertexts (reducing download by `t×`). -/
@[expose] def cmuxTree {d q : ℕ} (b ℓ : ℕ) :
    ∀ k : ℕ, (Fin k → RGSWCt d q ℓ) → (Fin (2 ^ k) → RLWECt d q) → RLWECt d q
  | 0, _, cts => cts ⟨0, Nat.zero_lt_one⟩
  | k + 1, sel, cts => cmuxTree b ℓ k (fun lvl => sel lvl.succ) fun j => rgswCMux b ℓ (sel 0)
      (cts ⟨2 * j.val, by rw [pow_succ']; have := j.isLt; omega⟩)
      (cts ⟨2 * j.val + 1, by rw [pow_succ']; have := j.isLt; omega⟩)

private theorem cmuxTree_phase_aux {d q : ℕ} [NeZero q] (b ℓ B_u B_rgsw : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b)) (hBu : 2 ^ b ≤ B_u) (s : Negacyclic (ZMod q) d) :
    ∀ (k B_in : ℕ) (bits : Fin k → Bool) (sel : Fin k → RGSWCt d q ℓ)
      (e0 e1 : Fin k → Fin ℓ → Negacyclic ℤ d)
      (_hsel : ∀ lvl, IsRGSWCt b s (if bits lvl then 1 else 0) (sel lvl) (e0 lvl) (e1 lvl))
      (_he0 : ∀ lvl j i, |(e0 lvl j).coeffs i| ≤ B_rgsw)
      (_he1 : ∀ lvl j i, |(e1 lvl j).coeffs i| ≤ B_rgsw)
      (cts : Fin (2 ^ k) → RLWECt d q) (μ : Fin (2 ^ k) → Negacyclic (ZMod q) d)
      (e_in : Fin (2 ^ k) → Negacyclic ℤ d)
      (_hcts : ∀ j, rlwePhase s (cts j) = μ j + castPoly (e_in j))
      (_hein : ∀ j i, |(e_in j).coeffs i| ≤ B_in),
      ∃ e_out : Negacyclic ℤ d,
        rlwePhase s (cmuxTree b ℓ k sel cts) = μ (cmuxIdx k bits) + castPoly e_out ∧
        ∀ i : Fin d, |e_out.coeffs i| ≤ B_in + k * (2 * ℓ * d * B_u * B_rgsw)
  | 0, B_in, bits, _, _, _, _, _, _, cts, μ, e_in, hcts, hein => by
      refine ⟨e_in ⟨0, Nat.zero_lt_one⟩, ?_, fun i => (hein _ i).trans (by omega)⟩
      simpa [cmuxTree, cmuxIdx] using hcts ⟨0, Nat.zero_lt_one⟩
  | k + 1, B_in, bits, sel, e0, e1, hsel, he0, he1, cts, μ, e_in, hcts, hein => by
      have h2j (j : Fin (2 ^ k)) : 2 * j.val < 2 ^ (k + 1) := by
        rw [pow_succ']; have := j.isLt; omega
      have h2j1 (j : Fin (2 ^ k)) : 2 * j.val + 1 < 2 ^ (k + 1) := by
        rw [pow_succ']; have := j.isLt; omega
      let nextCts : Fin (2 ^ k) → RLWECt d q := fun j =>
        rgswCMux b ℓ (sel 0) (cts ⟨2 * j.val, h2j j⟩) (cts ⟨2 * j.val + 1, h2j1 j⟩)
      let nextMu : Fin (2 ^ k) → Negacyclic (ZMod q) d := fun j =>
        μ ⟨2 * j.val + if bits 0 then 1 else 0, by
          rw [pow_succ']; have := j.isLt; split_ifs <;> omega⟩
      let nextE : Fin (2 ^ k) → Negacyclic ℤ d := fun j =>
        (if bits 0 then e_in ⟨2 * j.val + 1, h2j1 j⟩ else e_in ⟨2 * j.val, h2j j⟩) +
          rgswExtNoise b ℓ (cts ⟨2 * j.val + 1, h2j1 j⟩ - cts ⟨2 * j.val, h2j j⟩) (e0 0) (e1 0)
      have hnextCts : ∀ j : Fin (2 ^ k), rlwePhase s (nextCts j) = nextMu j + castPoly (nextE j) :=
        fun j => by
          obtain ⟨hph, _⟩ := rgswCMux_phase_bool b ℓ B_u B_rgsw hq hBu s (bits 0) (sel 0)
            (e0 0) (e1 0) (hsel 0) (he0 0) (he1 0)
            (cts ⟨2 * j.val, h2j j⟩) (cts ⟨2 * j.val + 1, h2j1 j⟩)
          dsimp only [nextCts, nextMu, nextE]; rw [hph]
          cases hbit : bits 0 <;>
            simp only [Bool.false_eq_true, ↓reduceIte, add_zero, hcts, map_add, add_assoc]
      have hnextE : ∀ (j : Fin (2 ^ k)) (i : Fin d),
          |(nextE j).coeffs i| ≤ B_in + 2 * ℓ * d * B_u * B_rgsw := fun j i => by
        have hext := abs_rgswExternalProduct_noise_le b ℓ B_u B_rgsw hBu
          (cts ⟨2 * j.val + 1, h2j1 j⟩ - cts ⟨2 * j.val, h2j j⟩) (e0 0) (e1 0) (he0 0) (he1 0) i
        have hbase : |(if bits 0 then e_in ⟨2 * j.val + 1, h2j1 j⟩
            else e_in ⟨2 * j.val, h2j j⟩).coeffs i| ≤ (B_in : ℤ) := by
          cases bits 0 <;> simp [hein]
        dsimp only [nextE]; rw [Negacyclic.coeffs_add, Pi.add_apply]
        simpa only [Nat.cast_add] using (abs_add_le _ _).trans (add_le_add hbase hext)
      obtain ⟨e_out, hout_ph, hout_bd⟩ := cmuxTree_phase_aux b ℓ B_u B_rgsw hq hBu s
        k (B_in + 2 * ℓ * d * B_u * B_rgsw) (fun lvl => bits lvl.succ) (fun lvl => sel lvl.succ)
        (fun lvl => e0 lvl.succ) (fun lvl => e1 lvl.succ) (fun lvl => hsel lvl.succ)
        (fun lvl => he0 lvl.succ) (fun lvl => he1 lvl.succ) nextCts nextMu nextE hnextCts hnextE
      exact ⟨e_out, by simpa only [cmuxTree, cmuxIdx, nextCts, nextMu] using hout_ph,
        fun i => (hout_bd i).trans_eq (by push_cast; ring)⟩

/-- **CMux Tree correctness & linear-in-`k` noise bound (`cmuxTree_correct_and_noise_le`)**:
folding `t = 2 ^ k` RLWE ciphertexts along `k = log₂ t` RGSW bit-selectors recovers the exact
selected plaintext `μ r₂*` with additive noise bounded by `B_in + k * (2 * ℓ * d * B_u * B_rgsw)`.
-/
theorem cmuxTree_correct_and_noise_le {d q : ℕ} [NeZero q] (b ℓ B_u B_rgsw B_in k : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b)) (hBu : 2 ^ b ≤ B_u)
    (s : Negacyclic (ZMod q) d) (r2Star : Fin (2 ^ k)) (sel : Fin k → RGSWCt d q ℓ)
    (e0 e1 : Fin k → Fin ℓ → Negacyclic ℤ d)
    (hsel : ∀ lvl : Fin k,
      IsRGSWCt b s (if r2Star.val.testBit lvl.val then 1 else 0) (sel lvl) (e0 lvl) (e1 lvl))
    (he0 : ∀ lvl j i, |(e0 lvl j).coeffs i| ≤ B_rgsw)
    (he1 : ∀ lvl j i, |(e1 lvl j).coeffs i| ≤ B_rgsw)
    (cts : Fin (2 ^ k) → RLWECt d q) (μ : Fin (2 ^ k) → Negacyclic (ZMod q) d)
    (e_in : Fin (2 ^ k) → Negacyclic ℤ d)
    (hcts : ∀ j, rlwePhase s (cts j) = μ j + castPoly (e_in j))
    (hein : ∀ j i, |(e_in j).coeffs i| ≤ B_in) :
    ∃ e_out : Negacyclic ℤ d,
      rlwePhase s (cmuxTree b ℓ k sel cts) = μ r2Star + castPoly e_out ∧
      ∀ i : Fin d, |e_out.coeffs i| ≤ B_in + k * (2 * ℓ * d * B_u * B_rgsw) := by
  obtain ⟨e_out, hph, hbd⟩ := cmuxTree_phase_aux b ℓ B_u B_rgsw hq hBu s k B_in
    (fun lvl => r2Star.val.testBit lvl.val) sel e0 e1 hsel he0 he1 cts μ e_in hcts hein
  rw [cmuxIdx_testBit] at hph; exact ⟨e_out, hph, hbd⟩

/-- **Download reduction via `cmuxTree`**: folding `t = 2 ^ k` RLWE ciphertexts into 1 before
asymmetric modulus switching reduces download wire size from `t * d * (clog q_a + clog q_b)` bits
to `d * (clog q_a + clog q_b)` bits (exact `t×` factor). -/
theorem cmuxTree_download_bits_eq {d q qA qB : ℕ} (b ℓ k : ℕ)
    (sel : Fin k → RGSWCt d q ℓ) (cts : Fin (2 ^ k) → RLWECt d q) :
    let folded := asymModSwitch qA qB (cmuxTree b ℓ k sel cts)
    let unfolded := fun j : Fin (2 ^ k) => asymModSwitch qA qB (cts j)
    (encodeAsymRLWECt folded).length = d * (Nat.clog 2 qA + Nat.clog 2 qB) ∧
    ((List.finRange (2 ^ k)).flatMap fun j => encodeAsymRLWECt (unfolded j)).length =
      2 ^ k * (encodeAsymRLWECt folded).length := by
  dsimp only; simp only [length_encodeAsymRLWECt, List.length_flatMap, List.map_const',
    List.sum_replicate, List.length_finRange, smul_eq_mul, and_self]

/-- **2nd-Dimension Monomial Folding (`monomialFold`)**: multiplies a `t`-strided packed RLWE
ciphertext `ct` by an RGSW encryption `C_mono` of `X^{- r₂* * (d / t)}` via a single RGSW
external product. -/
@[expose] def monomialFold {d q : ℕ} (b ℓ : ℕ) (C_mono : RGSWCt d q ℓ)
    (ct : RLWECt d q) : RLWECt d q :=
  rgswExternalProduct b ℓ C_mono ct

private theorem coeffs_negacyclicMonomial_shift_inv {R : Type*} [CommRing R] {d t : ℕ}
    (hd : d ≠ 0) (_ht : t ≠ 0) (hdvd : t ∣ d) (r2 r2Star : Fin t) (w i : Fin (d / t)) :
    let i_d : Fin d := ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.div_le_self d t)⟩
    (negacyclicMonomial (R := R) hd (r2.val * (d / t) + w.val) *
      negacyclicMonomial hd (2 * d - r2Star.val * (d / t))).coeffs i_d =
      if r2 = r2Star ∧ w = i then 1 else 0 := by
  dsimp only
  have hts : t * (d / t) = d := by rw [mul_comm, Nat.div_mul_cancel hdvd]
  have hw_lt_d : w.val < d := Nat.lt_of_lt_of_le w.isLt (Nat.div_le_self d t)
  have hlt_r2 : r2.val * (d / t) + w.val < d := by
    have hr := Nat.mul_le_mul_right (d / t) (Nat.le_sub_one_of_lt r2.isLt)
    rw [Nat.sub_one_mul, hts] at hr; have hw := w.isLt; omega
  have hle_e : r2Star.val * (d / t) ≤ d :=
    (Nat.mul_le_mul_right (d / t) r2Star.isLt.le).trans hts.le
  rw [← negacyclicMonomial_add, ← negacyclicMonomial_mod_two_mul, coeffs_negacyclicMonomial]
  by_cases heq : r2 = r2Star
  · subst heq
    have hsum : r2.val * (d / t) + w.val + (2 * d - r2.val * (d / t)) = 2 * d + w.val := by omega
    have hmod2 : (2 * d + w.val) % (2 * d) = w.val := by
      rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hsum, hmod2, Nat.mod_eq_of_lt hw_lt_d, Nat.div_eq_of_lt hw_lt_d, pow_zero]
    by_cases hwi : w = i
    · subst hwi; simp
    · simp [hwi, show w.val ≠ i.val from fun h => hwi (Fin.ext h)]
  · simp only [show ¬(r2 = r2Star ∧ w = i) from fun h => heq h.1, ↓reduceIte]
    have hne_val : r2.val ≠ r2Star.val := fun h => heq (Fin.ext h)
    by_cases hgt : r2Star.val < r2.val
    · set k := (r2.val - r2Star.val) * (d / t) + w.val
      have hk_ge : d / t ≤ k := by
        have h1 := Nat.mul_le_mul_right (d / t) (show 1 ≤ r2.val - r2Star.val by omega)
        rw [one_mul] at h1; omega
      have hk_lt : k < d := by
        have h2 := Nat.mul_le_mul_right (d / t)
          (show r2.val - r2Star.val ≤ t - 1 by have := r2.isLt; omega)
        rw [Nat.sub_one_mul, hts] at h2; have hw := w.isLt; omega
      have hsum : r2.val * (d / t) + w.val + (2 * d - r2Star.val * (d / t)) = 2 * d + k := by
        have : r2.val * (d / t) = r2Star.val * (d / t) + (r2.val - r2Star.val) * (d / t) := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hgt.le]
        omega
      have hmod2 : (2 * d + k) % (2 * d) = k := by
        rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      simp [hsum, hmod2, Nat.mod_eq_of_lt hk_lt, show k ≠ i.val by have := i.isLt; omega]
    · set k := d - (r2Star.val - r2.val) * (d / t) + w.val
      have hsub_le : (r2Star.val - r2.val) * (d / t) ≤ d - d / t := by
        have h2 := Nat.mul_le_mul_right (d / t)
          (show r2Star.val - r2.val ≤ t - 1 by have := r2Star.isLt; omega)
        rwa [Nat.sub_one_mul, hts] at h2
      have hsub_ge : d / t ≤ (r2Star.val - r2.val) * (d / t) := by
        simpa using Nat.mul_le_mul_right (d / t) (show 1 ≤ r2Star.val - r2.val by omega)
      have hk_ge : d / t ≤ k := by omega
      have hk_lt : k < d := by have := w.isLt; omega
      have hsum : r2.val * (d / t) + w.val + (2 * d - r2Star.val * (d / t)) = d + k := by
        have : r2Star.val * (d / t) = r2.val * (d / t) + (r2Star.val - r2.val) * (d / t) := by
          rw [← Nat.add_mul, Nat.add_sub_of_le (by omega : r2.val ≤ r2Star.val)]
        omega
      have hmod2 : (d + k) % (2 * d) = d + k := Nat.mod_eq_of_lt (by omega)
      have hmod_d : (d + k) % d = k := by
        rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hk_lt]
      simp [hsum, hmod2, hmod_d, show k ≠ i.val by have := i.isLt; omega]

/-- **Monomial Folding correctness (`monomialFold_correct`)**: a single RGSW external product
with `C_mono` encrypting `X^{-r₂* (d / t)}` extracts slot `r₂*` from a `t`-strided packed RLWE
ciphertext into coefficients `0 .. (d / t - 1)` with `ℓ_∞` noise
`≤ B_in + 2 * ℓ * d * B_u * B_rgsw`. -/
theorem monomialFold_correct {d q t : ℕ} [NeZero q] (hd : d ≠ 0) (ht : t ≠ 0) (hdvd : t ∣ d)
    (b ℓ B_u B_rgsw B_in : ℕ) (hq : q ≤ 2 ^ (ℓ * b)) (hBu : 2 ^ b ≤ B_u)
    (s : Negacyclic (ZMod q) d) (r2Star : Fin t) (C_mono : RGSWCt d q ℓ)
    (e0 e1 : Fin ℓ → Negacyclic ℤ d)
    (hC : IsRGSWCt b s (negacyclicMonomial hd (2 * d - r2Star.val * (d / t))) C_mono e0 e1)
    (he0 : ∀ j i, |(e0 j).coeffs i| ≤ B_rgsw) (he1 : ∀ j i, |(e1 j).coeffs i| ≤ B_rgsw)
    (ct : RLWECt d q) (f : Fin t → Fin (d / t) → ZMod q) (e_in : Negacyclic ℤ d)
    (hct : rlwePhase s ct =
      (∑ r2 : Fin t, ∑ w : Fin (d / t),
        f r2 w • negacyclicMonomial hd (r2.val * (d / t) + w.val)) + castPoly e_in)
    (hein : ∀ i : Fin d, |e_in.coeffs i| ≤ B_in) :
    let mono := negacyclicMonomial (R := ℤ) hd (2 * d - r2Star.val * (d / t))
    let e_out := mono * e_in + rgswExtNoise b ℓ ct e0 e1
    (∀ i : Fin (d / t),
      (rlwePhase s (monomialFold b ℓ C_mono ct)).coeffs
          ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.div_le_self d t)⟩ =
        f r2Star i + (castPoly (q := q) e_out).coeffs
          ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.div_le_self d t)⟩) ∧
    (∀ i : Fin d, |e_out.coeffs i| ≤ B_in + 2 * ℓ * d * B_u * B_rgsw) := by
  dsimp only
  set monoZ := negacyclicMonomial (R := ℤ) hd (2 * d - r2Star.val * (d / t))
  set monoQ := negacyclicMonomial (R := ZMod q) hd (2 * d - r2Star.val * (d / t))
  have hcast_mono : castPoly (q := q) monoZ = monoQ :=
    mapPoly_negacyclicMonomial (Int.castRingHom (ZMod q)) hd _
  have hph := rgswExternalProduct_phase b ℓ hq s monoQ C_mono e0 e1 hC ct
  rw [show monomialFold b ℓ C_mono ct = rgswExternalProduct b ℓ C_mono ct from rfl, hph, hct,
    mul_add, Finset.mul_sum, map_add, map_mul, hcast_mono]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · simp only [Negacyclic.coeffs_add, Pi.add_apply, add_assoc]
    congr 1; rw [Negacyclic.coeffs_sum, Finset.sum_apply, Finset.sum_eq_single r2Star]
    · simp only [Finset.mul_sum, Negacyclic.coeffs_sum, Finset.sum_apply, mul_smul_comm,
        Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · have h1 := coeffs_negacyclicMonomial_shift_inv (R := ZMod q) hd ht hdvd r2Star r2Star i i
        simp only [↓reduceIte, and_self] at h1
        rw [show monoQ * negacyclicMonomial hd (r2Star.val * (d / t) + i.val) =
            negacyclicMonomial hd (r2Star.val * (d / t) + i.val) * monoQ from mul_comm _ _,
          h1, mul_one]
      · intro w _ hwi
        have h0 := coeffs_negacyclicMonomial_shift_inv (R := ZMod q) hd ht hdvd r2Star r2Star w i
        simp only [hwi, and_false, ↓reduceIte] at h0
        rw [show monoQ * negacyclicMonomial hd (r2Star.val * (d / t) + w.val) =
            negacyclicMonomial hd (r2Star.val * (d / t) + w.val) * monoQ from mul_comm _ _,
          h0, mul_zero]
      · exact fun hi => absurd (Finset.mem_univ i) hi
    · intro r2 _ hr2
      simp only [Finset.mul_sum, Negacyclic.coeffs_sum, Finset.sum_apply, mul_smul_comm,
        Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun w _ => ?_
      have h0 := coeffs_negacyclicMonomial_shift_inv (R := ZMod q) hd ht hdvd r2 r2Star w i
      simp only [hr2, false_and, ↓reduceIte] at h0
      rw [show monoQ * negacyclicMonomial hd (r2.val * (d / t) + w.val) =
          negacyclicMonomial hd (r2.val * (d / t) + w.val) * monoQ from mul_comm _ _, h0, mul_zero]
    · exact fun hr2 => absurd (Finset.mem_univ r2Star) hr2
  · rw [Negacyclic.coeffs_add, Pi.add_apply]
    simpa only [Nat.cast_add] using (abs_add_le _ _).trans (add_le_add
      (abs_negacyclicMonomial_mul_le hd (2 * d - r2Star.val * (d / t)) hein i)
      (abs_rgswExternalProduct_noise_le b ℓ B_u B_rgsw hBu ct e0 e1 he0 he1 i))

private theorem abs_rowError_le_maxHeight (prm : ReInsPIReParams) [NeZero prm.p]
    (D : ReInsPIReDB prm) (e : (c : Fin prm.P) → Fin (prm.N c) → ℤ) {B_e : ℕ}
    (he : ∀ c r, |e c r| ≤ B_e) (c : Fin prm.P) (w : Fin prm.W) :
    |∑ r : Fin (prm.N c), ((D c r w).val : ℤ) * e c r| ≤
      (prm.maxHeight * (prm.p - 1) * B_e : ℕ) := by
  have h1 : |∑ r : Fin (prm.N c), ((D c r w).val : ℤ) * e c r| ≤
      (prm.N c * (prm.p - 1) * B_e : ℕ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ r : Fin (prm.N c), |((D c r w).val : ℤ) * e c r|
        ≤ ∑ _r : Fin (prm.N c), ((prm.p - 1 : ℕ) : ℤ) * (B_e : ℤ) :=
          Finset.sum_le_sum fun r _ => by
            rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
            exact mul_le_mul (Int.ofNat_le.mpr (Nat.le_sub_one_of_lt (ZMod.val_lt _))) (he c r)
              (abs_nonneg _) (Int.natCast_nonneg _)
      _ = (prm.N c * (prm.p - 1) * B_e : ℕ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  exact h1.trans (Int.ofNat_le.mpr
    (Nat.mul_le_mul_right B_e (Nat.mul_le_mul_right (prm.p - 1) (prm.height_le_maxHeight c))))

private theorem rowInner_sub_hintMask_dot_oneHot (prm : ReInsPIReParams) (D : ReInsPIReDB prm)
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
      ((D c r w).val : ZMod prm.q) * (a c r ⬝ᵥ s.coeffs) = ((D c r w).val : ZMod prm.q) *
      (e c r : ZMod prm.q) + if r = idx c then ((D c r w).val : ZMod prm.q) *
      (prm.delta : ZMod prm.q) else 0),
    Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (idx c)]
  simp only [Finset.mem_univ, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    Int.cast_sum, add_comm]

private lemma reinspireBlock_masks_and_bodies_eq (prm : ReInsPIReParams) (D : ReInsPIReDB prm)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (bodies : (c : Fin prm.P) → Fin (prm.N c) → ZMod prm.q) (c : Fin prm.P) (w : Fin prm.W) :
    let lin := c.val * prm.W + w.val
    let blk : Fin prm.numBlocks := ⟨lin / prm.d, linearSlot_div_d_lt_numBlocks prm c w⟩
    let j : Fin prm.d := ⟨lin % prm.d, Nat.mod_lt lin (Nat.pos_of_ne_zero (two_pow_ne_zero prm.m))⟩
    reinspireBlockMasks prm D a blk j = reinspireHintMask prm D a c w ∧
    reinspireBlockBodies prm D bodies blk j = reinspireRowInner prm D bodies c w := by
  dsimp only; set lin := c.val * prm.W + w.val
  set blk : Fin prm.numBlocks := ⟨lin / prm.d, linearSlot_div_d_lt_numBlocks prm c w⟩
  set j : Fin prm.d := ⟨lin % prm.d, Nat.mod_lt lin (Nat.pos_of_ne_zero (two_pow_ne_zero prm.m))⟩
  have hslot : blk.val * prm.d + j.val = lin := by dsimp [blk, j]; rw [mul_comm, Nat.div_add_mod]
  have hlin_lt : lin < prm.P * prm.W := by
    have := Nat.mul_le_mul_right prm.W c.isLt; rw [Nat.succ_mul] at this; omega
  have hlin_eq : lin = w.val + prm.W * c.val := by dsimp [lin]; ring
  have hc_div : lin / prm.W = c.val := by
    rw [hlin_eq, Nat.add_mul_div_left _ _ (by have := w.isLt; omega),
      Nat.div_eq_of_lt w.isLt, zero_add]
  have hw_mod : lin % prm.W = w.val := by
    rw [hlin_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt w.isLt]
  refine ⟨?_, ?_⟩ <;> exact (by
    simp only [reinspireBlockMasks, reinspireBlockBodies, hslot, hlin_lt, ↓reduceDIte]
    exact congr (congrArg _ (Fin.ext hc_div)) (Fin.ext hw_mod))

/-- **2D (`t = 2 ^ k > 1`) ReInsPIRe with `cmuxTree` correctness**: runs `t` independent
1st-dimension ReInsPIRe packings across `r₂ : Fin (2 ^ k)`, folds the `t` RLWE ciphertexts into 1
via `cmuxTree`, applies `asymModSwitch qA qB`, and decodes row `D₂ r₂* c (idx c)` exactly. -/
theorem reinspire2D_cmuxTree_correct (prm : ReInsPIReParams) (hval : prm.Valid)
    (k B_s B_ksk B_e B_rgsw : ℕ) (s_int : Negacyclic ℤ prm.d)
    (hs : ∀ i : Fin prm.d, |s_int.coeffs i| ≤ B_s)
    (kb : InspiRINGKeyBundle prm.d prm.q prm.ℓ) (e5 eNeg : Fin prm.ℓ → Negacyclic ℤ prm.d)
    (hkb : IsInspiRINGKeyBundle prm.bDec (castPoly (q := prm.q) s_int) kb e5 eNeg)
    (he5 : ∀ j i, |(e5 j).coeffs i| ≤ B_ksk) (heNeg : ∀ j i, |(eNeg j).coeffs i| ≤ B_ksk)
    (D2 : Fin (2 ^ k) → ReInsPIReDB prm)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (e : (c : Fin prm.P) → Fin (prm.N c) → ℤ) (he : ∀ c r, |e c r| ≤ B_e)
    (idx : (c : Fin prm.P) → Fin (prm.N c)) (r2Star : Fin (2 ^ k))
    (sel : Fin k → RGSWCt prm.d prm.q prm.ℓ) (e0 e1 : Fin k → Fin prm.ℓ → Negacyclic ℤ prm.d)
    (hsel : ∀ lvl : Fin k, IsRGSWCt prm.bDec (castPoly (q := prm.q) s_int)
      (if r2Star.val.testBit lvl.val then 1 else 0) (sel lvl) (e0 lvl) (e1 lvl))
    (he0 : ∀ lvl j i, |(e0 lvl j).coeffs i| ≤ B_rgsw)
    (he1 : ∀ lvl j i, |(e1 lvl j).coeffs i| ≤ B_rgsw)
    (hnoise :
      let B_pack := inspiringPackNoiseBound prm.m prm.ℓ (2 ^ prm.bDec) B_ksk
      let B_cmux := k * (2 * prm.ℓ * prm.d * (2 ^ prm.bDec) * B_rgsw)
      let B_ms := asymModSwitchNoiseBound prm.q prm.qA prm.qB prm.d B_s
      2 * prm.p * (prm.maxHeight * (prm.p - 1) * B_e + B_pack + B_cmux + B_ms) +
        prm.q % prm.p < prm.q) :
    let s := castPoly (q := prm.q) s_int
    let qry := reinspireQuery prm s kb a e idx
    let blockAns : Fin prm.numBlocks → AsymRLWECt prm.d prm.qA prm.qB := fun blk =>
      asymModSwitch prm.qA prm.qB (cmuxTree prm.bDec prm.ℓ k sel fun r2 =>
        inspiringPack (preprocessPack prm.bDec (reinspireBlockMasks prm (D2 r2) a blk) kb)
          (reinspireBlockBodies prm (D2 r2) qry.bodies blk))
    reinspireDecode prm s blockAns = fun c => D2 r2Star c (idx c) := by
  let : NeZero prm.q := hval.neZero_q; let : NeZero prm.p := hval.neZero_p
  rcases hval with ⟨hm, hq_odd, hp2, _, hq_dec, hqa1, _, hqb1, _⟩
  let s := castPoly (q := prm.q) s_int; let qry := reinspireQuery prm s kb a e idx
  funext c w; dsimp only [reinspireDecode]
  set lin := c.val * prm.W + w.val
  set blk : Fin prm.numBlocks := ⟨lin / prm.d, linearSlot_div_d_lt_numBlocks prm c w⟩
  set j : Fin prm.d := ⟨lin % prm.d, Nat.mod_lt lin (Nat.pos_of_ne_zero (two_pow_ne_zero prm.m))⟩
  let cts : Fin (2 ^ k) → RLWECt prm.d prm.q := fun r2 =>
    inspiringPack (preprocessPack prm.bDec (reinspireBlockMasks prm (D2 r2) a blk) kb)
      (reinspireBlockBodies prm (D2 r2) qry.bodies blk)
  let μ : Fin (2 ^ k) → Negacyclic (ZMod prm.q) prm.d := fun r2 =>
    Negacyclic.ofCoeffs fun i => reinspireBlockBodies prm (D2 r2) qry.bodies blk i -
      reinspireBlockMasks prm (D2 r2) a blk i ⬝ᵥ s.coeffs
  let e_pack : Fin (2 ^ k) → Negacyclic ℤ prm.d := fun r2 =>
    inspiringPackNoise prm.bDec (reinspireBlockMasks prm (D2 r2) a blk) kb e5 eNeg
  obtain ⟨e_cmux, hcmux_ph, hcmux_bd⟩ := cmuxTree_correct_and_noise_le prm.bDec prm.ℓ
    (2 ^ prm.bDec) B_rgsw (inspiringPackNoiseBound prm.m prm.ℓ (2 ^ prm.bDec) B_ksk) k
    hq_dec le_rfl s r2Star sel e0 e1 hsel he0 he1 cts μ e_pack
    (fun r2 => inspiringPack_phase hm hq_odd prm.bDec hq_dec s kb e5 eNeg hkb
      (reinspireBlockMasks prm (D2 r2) a blk) (reinspireBlockBodies prm (D2 r2) qry.bodies blk))
    (fun r2 i => abs_inspiringPack_noise_le hm prm.bDec le_rfl _ kb e5 eNeg he5 heNeg i)
  let folded := cmuxTree prm.bDec prm.ℓ k sel cts
  obtain ⟨hms_ph, hms_bd, _⟩ := asymModSwitch_phase_error_le (q_a := prm.qA) (q_b := prm.qB)
    (NeZero.pos prm.q) (by omega) (by omega) s_int hs folded
  set e_ms := asymModSwitchPhaseError prm.qA prm.qB s_int folded
  obtain ⟨hbm, hbb⟩ := reinspireBlock_masks_and_bodies_eq prm (D2 r2Star) a qry.bodies c w
  set e_row : ℤ := ∑ r : Fin (prm.N c), ((D2 r2Star c r w).val : ℤ) * e c r
  change reinspireRoundDecode prm.q prm.p
    ((rlwePhase s (asymModRescale prm.q (asymModSwitch prm.qA prm.qB folded))).coeffs j) = _
  rw [hms_ph, hcmux_ph]; simp only [Negacyclic.coeffs_add, Pi.add_apply, coeffs_castPoly, μ]
  rw [show reinspireBlockMasks prm (D2 r2Star) a blk j = _ from hbm,
    show reinspireBlockBodies prm (D2 r2Star) qry.bodies blk j = _ from hbb,
    rowInner_sub_hintMask_dot_oneHot prm (D2 r2Star) s kb a e idx c w,
    show (((D2 r2Star c (idx c) w).val : ℤ) * (prm.delta : ℕ) + e_row : ℤ) +
      (e_cmux.coeffs j : ZMod prm.q) + (e_ms.coeffs j : ZMod prm.q) =
      (((D2 r2Star c (idx c) w).val : ℤ) * (prm.delta : ℕ) +
        (e_row + e_cmux.coeffs j + e_ms.coeffs j) : ℤ) by push_cast; ring]
  have hnatAbs : (e_row + e_cmux.coeffs j + e_ms.coeffs j).natAbs ≤ prm.maxHeight * (prm.p - 1) *
      B_e + inspiringPackNoiseBound prm.m prm.ℓ (2 ^ prm.bDec) B_ksk +
      k * (2 * prm.ℓ * prm.d * (2 ^ prm.bDec) * B_rgsw) +
      asymModSwitchNoiseBound prm.q prm.qA prm.qB prm.d B_s := by
    apply Int.ofNat_le.mp; rw [Int.natCast_natAbs]
    have htri1 := abs_add_le (e_row + e_cmux.coeffs j) (e_ms.coeffs j)
    have htri2 := abs_add_le e_row (e_cmux.coeffs j)
    have hr := abs_rowError_le_maxHeight prm (D2 r2Star) e he c w
    have hc := hcmux_bd j; have hm := hms_bd j; push_cast at hr hc hm ⊢; linarith
  dsimp only at hnoise; exact reinspireRoundDecode_eq hp2 (D2 r2Star c (idx c) w) _
    (by have := Nat.mul_le_mul_left (2 * prm.p) hnatAbs; omega)

/-- **2D (`t ∣ d`) ReInsPIRe with `monomialFold` correctness**: packs `t` partitions
(`prm.P = t`, `prm.W = prm.d / t`) into 1 `ReInsPIRe` RLWE ciphertext, rotates via a single
`monomialFold` with `C_mono` encrypting `X^{- r₂* (d / t)}`, applies `asymModSwitch`, and
decodes slot `(r₂*, w)` directly from coefficient `w : Fin (d / t)`. -/
theorem reinspire2D_monomialFold_correct (prm : ReInsPIReParams) (hval : prm.Valid)
    {t : ℕ} (ht : t ≠ 0) (hdvd : t ∣ prm.d) (hP : prm.P = t) (hW : prm.W = prm.d / t)
    (B_s B_ksk B_e B_rgsw : ℕ) (s_int : Negacyclic ℤ prm.d)
    (hs : ∀ i : Fin prm.d, |s_int.coeffs i| ≤ B_s)
    (kb : InspiRINGKeyBundle prm.d prm.q prm.ℓ) (e5 eNeg : Fin prm.ℓ → Negacyclic ℤ prm.d)
    (hkb : IsInspiRINGKeyBundle prm.bDec (castPoly (q := prm.q) s_int) kb e5 eNeg)
    (he5 : ∀ j i, |(e5 j).coeffs i| ≤ B_ksk) (heNeg : ∀ j i, |(eNeg j).coeffs i| ≤ B_ksk)
    (D : ReInsPIReDB prm) (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (e : (c : Fin prm.P) → Fin (prm.N c) → ℤ) (he : ∀ c r, |e c r| ≤ B_e)
    (idx : (c : Fin prm.P) → Fin (prm.N c)) (r2Star : Fin t)
    (C_mono : RGSWCt prm.d prm.q prm.ℓ) (e0 e1 : Fin prm.ℓ → Negacyclic ℤ prm.d)
    (hC : IsRGSWCt prm.bDec (castPoly (q := prm.q) s_int)
      (negacyclicMonomial (two_pow_ne_zero prm.m) (2 * prm.d - r2Star.val * (prm.d / t)))
      C_mono e0 e1)
    (he0 : ∀ j i, |(e0 j).coeffs i| ≤ B_rgsw) (he1 : ∀ j i, |(e1 j).coeffs i| ≤ B_rgsw)
    (hnoise :
      let B_pack := inspiringPackNoiseBound prm.m prm.ℓ (2 ^ prm.bDec) B_ksk
      let B_mono := 2 * prm.ℓ * prm.d * (2 ^ prm.bDec) * B_rgsw
      let B_ms := asymModSwitchNoiseBound prm.q prm.qA prm.qB prm.d B_s
      2 * prm.p * (prm.maxHeight * (prm.p - 1) * B_e + B_pack + B_mono + B_ms) +
        prm.q % prm.p < prm.q) :
    let s := castPoly (q := prm.q) s_int
    let qry := reinspireQuery prm s kb a e idx
    let blk0 : Fin prm.numBlocks := ⟨0, by
      rw [ReInsPIReParams.numBlocks, hP, hW, Nat.mul_div_cancel' hdvd]
      have hdpos := Nat.pos_of_ne_zero (two_pow_ne_zero prm.m)
      exact Nat.div_pos (by omega) hdpos⟩
    let packed := inspiringPack (preprocessPack prm.bDec (reinspireBlockMasks prm D a blk0) kb)
      (reinspireBlockBodies prm D qry.bodies blk0)
    let ans := asymModSwitch prm.qA prm.qB (monomialFold prm.bDec prm.ℓ C_mono packed)
    let cStar : Fin prm.P := ⟨r2Star.val, by rw [hP]; exact r2Star.isLt⟩
    ∀ w : Fin prm.W,
      reinspireRoundDecode prm.q prm.p
        ((rlwePhase s (asymModRescale prm.q ans)).coeffs
          ⟨w.val, Nat.lt_of_lt_of_le w.isLt (by rw [hW]; exact Nat.div_le_self prm.d t)⟩) =
        D cStar (idx cStar) w := by
  let : NeZero prm.q := hval.neZero_q; let : NeZero prm.p := hval.neZero_p
  rcases hval with ⟨hm, hq_odd, hp2, _, hq_dec, hqa1, _, hqb1, _⟩
  have hd := two_pow_ne_zero prm.m; have hdpos := Nat.pos_of_ne_zero hd
  dsimp only; let s := castPoly (q := prm.q) s_int; let qry := reinspireQuery prm s kb a e idx
  let blk0 : Fin prm.numBlocks := ⟨0, by
    rw [ReInsPIReParams.numBlocks, hP, hW, Nat.mul_div_cancel' hdvd]
    exact Nat.div_pos (by omega) hdpos⟩
  let packed := inspiringPack (preprocessPack prm.bDec (reinspireBlockMasks prm D a blk0) kb)
    (reinspireBlockBodies prm D qry.bodies blk0)
  have hPW : prm.P * prm.W = prm.d := by rw [hP, hW, Nat.mul_div_cancel' hdvd]
  have hpack_ph := inspiringPack_phase hm hq_odd prm.bDec hq_dec s kb e5 eNeg hkb
    (reinspireBlockMasks prm D a blk0) (reinspireBlockBodies prm D qry.bodies blk0)
  have hslot_eq :
      Negacyclic.ofCoeffs (fun i => reinspireBlockBodies prm D qry.bodies blk0 i -
        reinspireBlockMasks prm D a blk0 i ⬝ᵥ s.coeffs) =
      ∑ r2 : Fin t, ∑ w : Fin (prm.d / t),
        (reinspireRowInner prm D qry.bodies ⟨r2.val, by rw [hP]; exact r2.isLt⟩
            ⟨w.val, by rw [hW]; exact w.isLt⟩ -
          reinspireHintMask prm D a ⟨r2.val, by rw [hP]; exact r2.isLt⟩
            ⟨w.val, by rw [hW]; exact w.isLt⟩ ⬝ᵥ s.coeffs) •
          negacyclicMonomial hd (r2.val * (prm.d / t) + w.val) := by
    have hstride : prm.d / t * t = prm.d := Nat.div_mul_cancel hdvd
    ext i; rw [Negacyclic.coeffs_ofCoeffs, Negacyclic.coeffs_sum, Finset.sum_apply]
    have hlt_i : i.val < prm.P * prm.W := hPW.symm ▸ i.isLt
    have hw_pos : 0 < prm.d / t := by
      by_contra h0; have : prm.d / t = 0 := by omega
      rw [this, zero_mul] at hstride; exact hd hstride.symm
    let r2_i : Fin t := ⟨i.val / (prm.d / t), Nat.div_lt_of_lt_mul (by rw [hstride]; exact i.isLt)⟩
    let w_i : Fin (prm.d / t) := ⟨i.val % (prm.d / t), Nat.mod_lt _ hw_pos⟩
    have hi_decomp : r2_i.val * (prm.d / t) + w_i.val = i.val := by
      dsimp [r2_i, w_i]; rw [mul_comm, Nat.div_add_mod]
    have hne_slot (r2 : Fin t) (w' : Fin (prm.d / t)) (hne : r2 ≠ r2_i ∨ w' ≠ w_i) :
        (r2.val * (prm.d / t) + w'.val) % prm.d ≠ i.val := by
      have hw_lt := w'.isLt
      have hlt_d : r2.val * (prm.d / t) + w'.val < prm.d := calc
        _ < r2.val * (prm.d / t) + (prm.d / t) := Nat.add_lt_add_left hw_lt _
        _ = (r2.val + 1) * (prm.d / t) := by ring
        _ ≤ t * (prm.d / t) := Nat.mul_le_mul_right _ r2.isLt
        _ = prm.d := by rw [mul_comm, hstride]
      rw [Nat.mod_eq_of_lt hlt_d]; intro heq
      rcases hne with hr2 | hw'
      · apply hr2; ext
        rw [show r2.val = (r2.val * (prm.d / t) + w'.val) / (prm.d / t) from by
          rw [mul_comm, Nat.mul_add_div hw_pos, Nat.div_eq_of_lt hw_lt, add_zero], heq]
      · apply hw'; ext
        rw [show w'.val = (r2.val * (prm.d / t) + w'.val) % (prm.d / t) from by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hw_lt], heq]
    rw [Finset.sum_eq_single r2_i]
    · rw [Negacyclic.coeffs_sum, Finset.sum_apply, Finset.sum_eq_single w_i]
      · simp only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, coeffs_negacyclicMonomial,
          hi_decomp, Nat.mod_eq_of_lt i.isLt, Nat.div_eq_of_lt i.isLt, pow_zero, ↓reduceIte,
          mul_one, reinspireBlockBodies, reinspireBlockMasks, blk0, zero_mul, zero_add, hlt_i,
          ↓reduceDIte]
        rw [show (⟨r2_i.val, by rw [hP]; exact r2_i.isLt⟩ : Fin prm.P) =
            ⟨i.val / prm.W, by rw [hP, hW]; exact r2_i.isLt⟩ from Fin.ext (by
              dsimp [r2_i]; rw [hW]),
          show (⟨w_i.val, by rw [hW]; exact w_i.isLt⟩ : Fin prm.W) =
            ⟨i.val % prm.W, Nat.mod_lt _ (by rw [hW]; exact hw_pos)⟩ from
            Fin.ext (by dsimp [w_i]; rw [hW])]
      · exact fun w' _ hw' => by simp [coeffs_negacyclicMonomial, hne_slot r2_i w' (Or.inr hw')]
      · exact fun hw => absurd (Finset.mem_univ w_i) hw
    · exact fun r2' _ hr2' => by
        rw [Negacyclic.coeffs_sum, Finset.sum_apply]
        exact Finset.sum_eq_zero fun w' _ => by
          simp [coeffs_negacyclicMonomial, hne_slot r2' w' (Or.inl hr2')]
    · exact fun hr2 => absurd (Finset.mem_univ r2_i) hr2
  rw [hslot_eq] at hpack_ph
  obtain ⟨hmono_ph, hmono_bd⟩ := monomialFold_correct hd ht hdvd prm.bDec prm.ℓ (2 ^ prm.bDec)
    B_rgsw (inspiringPackNoiseBound prm.m prm.ℓ (2 ^ prm.bDec) B_ksk) hq_dec le_rfl s r2Star
    C_mono e0 e1 hC he0 he1 packed _ _ hpack_ph
    (abs_inspiringPack_noise_le hm prm.bDec le_rfl _ kb e5 eNeg he5 heNeg)
  let folded := monomialFold prm.bDec prm.ℓ C_mono packed
  obtain ⟨hms_ph, hms_bd, _⟩ := asymModSwitch_phase_error_le (q_a := prm.qA) (q_b := prm.qB)
    (NeZero.pos prm.q) (by omega) (by omega) s_int hs folded
  intro w
  let w_d : Fin prm.d :=
    ⟨w.val, Nat.lt_of_lt_of_le w.isLt (by rw [hW]; exact Nat.div_le_self prm.d t)⟩
  let cStar : Fin prm.P := ⟨r2Star.val, by rw [hP]; exact r2Star.isLt⟩
  have hms_rw := congrArg (fun p : Negacyclic (ZMod prm.q) prm.d => p.coeffs w_d) hms_ph
  simp only [Negacyclic.coeffs_add, Pi.add_apply, coeffs_castPoly] at hms_rw
  rw [hms_rw, hmono_ph ⟨w.val, by rw [← hW]; exact w.isLt⟩]
  set e_row : ℤ := ∑ r : Fin (prm.N cStar), ((D cStar r w).val : ℤ) * e cStar r
  set e_mono := negacyclicMonomial (R := ℤ) hd (2 * prm.d - r2Star.val * (prm.d / t)) *
    inspiringPackNoise prm.bDec (reinspireBlockMasks prm D a blk0) kb e5 eNeg +
    rgswExtNoise prm.bDec prm.ℓ packed e0 e1
  set e_ms := asymModSwitchPhaseError prm.qA prm.qB s_int folded
  change reinspireRoundDecode prm.q prm.p (reinspireRowInner prm D qry.bodies cStar w -
    reinspireHintMask prm D a cStar w ⬝ᵥ s.coeffs +
    (castPoly (q := prm.q) e_mono).coeffs w_d + (e_ms.coeffs w_d : ZMod prm.q)) = _
  rw [rowInner_sub_hintMask_dot_oneHot prm D s kb a e idx cStar w, coeffs_castPoly,
    show (((D cStar (idx cStar) w).val : ℤ) * (prm.delta : ℕ) + e_row : ℤ) +
      (e_mono.coeffs w_d : ZMod prm.q) + (e_ms.coeffs w_d : ZMod prm.q) =
      (((D cStar (idx cStar) w).val : ℤ) * (prm.delta : ℕ) +
        (e_row + e_mono.coeffs w_d + e_ms.coeffs w_d) : ℤ) by push_cast; ring]
  have hnatAbs : (e_row + e_mono.coeffs w_d + e_ms.coeffs w_d).natAbs ≤
      prm.maxHeight * (prm.p - 1) * B_e + inspiringPackNoiseBound prm.m prm.ℓ (2 ^ prm.bDec) B_ksk +
      2 * prm.ℓ * prm.d * (2 ^ prm.bDec) * B_rgsw +
      asymModSwitchNoiseBound prm.q prm.qA prm.qB prm.d B_s := by
    apply Int.ofNat_le.mp; rw [Int.natCast_natAbs]
    have := abs_add_le (e_row + e_mono.coeffs w_d) (e_ms.coeffs w_d)
    have := abs_add_le e_row (e_mono.coeffs w_d)
    have hr := abs_rowError_le_maxHeight prm D e he cStar w
    have hm := hmono_bd w_d; have hms := hms_bd w_d; push_cast at hr hm hms ⊢; linarith
  dsimp only at hnoise; exact reinspireRoundDecode_eq hp2 (D cStar (idx cStar) w) _
    (by have := Nat.mul_le_mul_left (2 * prm.p) hnatAbs; omega)

/-! ## Section 3: `vReinsPIRe` Linear-MAC Verifiable PIR -/

/-- Sublinear linear-MAC digest `H := M * D : Matrix (Fin κ) (Fin W) (ZMod p)` (size `κ × W`,
independent of `N`). -/
@[expose] def vReinsPIReDigest {p κ N W : ℕ} (M : Matrix (Fin κ) (Fin N) (ZMod p))
    (D : Matrix (Fin N) (Fin W) (ZMod p)) : Matrix (Fin κ) (Fin W) (ZMod p) := M * D

/-- `vReinsPIRe` verification predicate: checks `z c = H c + γ c • y` for every `c : Fin κ`. -/
@[expose] def vReinsPIReVerify {p κ W : ℕ} (H : Matrix (Fin κ) (Fin W) (ZMod p))
    (γ : Fin κ → ZMod p) (y : Fin W → ZMod p) (z : Fin κ → Fin W → ZMod p) : Bool :=
  decide (∀ c : Fin κ, z c = H c + γ c • y)

/-- Plaintext query matrix `(e_{i*}, M 0 + γ 0 • e_{i*}, ..., M (κ-1) + γ (κ-1) • e_{i*})` of
shape `Fin (1 + κ) → Fin N → ZMod p`. -/
@[expose] def vReinsPIRePlainVec {p κ N : ℕ} (M : Matrix (Fin κ) (Fin N) (ZMod p))
    (γ : Fin κ → ZMod p) (iStar : Fin N) : Fin (1 + κ) → Fin N → ZMod p := fun c r =>
  if hc : c.val = 0 then if r = iStar then 1 else 0 else
    M ⟨c.val - 1, by have := c.isLt; omega⟩ r +
      γ ⟨c.val - 1, by have := c.isLt; omega⟩ * if r = iStar then 1 else 0

/-- Online `vReinsPIRe` query encrypting `vReinsPIRePlainVec M γ iStar` under ReInsPIRe. -/
@[expose] def vReinsPIReQuery (prm : ReInsPIReParams) {κ N : ℕ} (hP : prm.P = 1 + κ)
    (hN : ∀ c : Fin prm.P, prm.N c = N) (s : Negacyclic (ZMod prm.q) prm.d)
    (kb : InspiRINGKeyBundle prm.d prm.q prm.ℓ)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (e : (c : Fin prm.P) → Fin (prm.N c) → ℤ)
    (M : Matrix (Fin κ) (Fin N) (ZMod prm.p)) (γ : Fin κ → ZMod prm.p) (iStar : Fin N) :
    ReInsPIReQuery prm := reinspireLinearQuery prm s kb a e fun c r =>
  vReinsPIRePlainVec M γ iStar ⟨c.val, by rw [← hP]; exact c.isLt⟩
    ⟨r.val, by rw [← hN c]; exact r.isLt⟩

/-- Online `vReinsPIRe` server answer on database `D : Matrix (Fin N) (Fin W) (ZMod p)`. -/
@[expose] def vReinsPIReAnswer (prm : ReInsPIReParams) {N W : ℕ}
    (hN : ∀ c : Fin prm.P, prm.N c = N) (hW : prm.W = W)
    (D : Matrix (Fin N) (Fin W) (ZMod prm.p))
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (qry : ReInsPIReQuery prm) : Fin prm.numBlocks → AsymRLWECt prm.d prm.qA prm.qB :=
  reinspireAnswer prm (fun c r w =>
    D ⟨r.val, by rw [← hN c]; exact r.isLt⟩ ⟨w.val, by rw [← hW]; exact w.isLt⟩) a qry

/-- Online `vReinsPIRe` client decode returning `(y, z)`. -/
@[expose] def vReinsPIReDecode (prm : ReInsPIReParams) {κ W : ℕ} (hP : prm.P = 1 + κ)
    (hW : prm.W = W) (s : Negacyclic (ZMod prm.q) prm.d)
    (ans : Fin prm.numBlocks → AsymRLWECt prm.d prm.qA prm.qB) :
    (Fin W → ZMod prm.p) × (Fin κ → Fin W → ZMod prm.p) :=
  let out := reinspireDecode prm s ans
  (fun w => out ⟨0, by omega⟩ ⟨w.val, by rw [hW]; exact w.isLt⟩,
   fun c w => out ⟨c.val + 1, by omega⟩ ⟨w.val, by rw [hW]; exact w.isLt⟩)

private theorem reinspireLinearQuery_rowInner_sub (prm : ReInsPIReParams) [NeZero prm.p]
    (D : ReInsPIReDB prm) (s : Negacyclic (ZMod prm.q) prm.d)
    (kb : InspiRINGKeyBundle prm.d prm.q prm.ℓ)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (e : (c : Fin prm.P) → Fin (prm.N c) → ℤ)
    (v : (c : Fin prm.P) → Fin (prm.N c) → ZMod prm.p) (c : Fin prm.P) (w : Fin prm.W) :
    let S : ℕ := ∑ r : Fin (prm.N c), (D c r w).val * (v c r).val
    let m : ZMod prm.p := ∑ r : Fin (prm.N c), D c r w * v c r
    reinspireRowInner prm D (reinspireLinearQuery prm s kb a e v).bodies c w -
        reinspireHintMask prm D a c w ⬝ᵥ s.coeffs =
      (((m.val : ℤ) * (prm.delta : ℕ) +
        (∑ r : Fin (prm.N c), ((D c r w).val : ℤ) * e c r -
          ((S / prm.p : ℕ) : ℤ) * ((prm.q % prm.p : ℕ) : ℤ)) : ℤ) : ZMod prm.q) := by
  dsimp only; simp only [reinspireRowInner, reinspireLinearQuery]
  have hmask : reinspireHintMask prm D a c w ⬝ᵥ s.coeffs =
      ∑ r : Fin (prm.N c), ((D c r w).val : ZMod prm.q) * (a c r ⬝ᵥ s.coeffs) := by
    simp only [reinspireHintMask, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [hmask, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun r _ => (by push_cast; ring :
    ((D c r w).val : ZMod prm.q) * (a c r ⬝ᵥ s.coeffs + (e c r : ZMod prm.q) +
      ((v c r).val * prm.delta : ZMod prm.q)) - ((D c r w).val : ZMod prm.q) *
      (a c r ⬝ᵥ s.coeffs) = ((D c r w).val : ZMod prm.q) * (e c r : ZMod prm.q) +
      ((D c r w).val * (v c r).val : ℕ) * (prm.delta : ZMod prm.q)),
    Finset.sum_add_distrib, ← Finset.sum_mul]
  set S : ℕ := ∑ r : Fin (prm.N c), (D c r w).val * (v c r).val
  have hS_mod : S % prm.p = (∑ r : Fin (prm.N c), D c r w * v c r).val := by
    rw [← ZMod.val_natCast (n := prm.p) S]
    congr 1; simp only [S, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]
  have hS_eq : S = prm.p * (S / prm.p) + (∑ r : Fin (prm.N c), D c r w * v c r).val := by
    rw [← hS_mod]; exact (Nat.div_add_mod S prm.p).symm
  have hpdelta : (prm.p : ZMod prm.q) * (prm.delta : ZMod prm.q) =
      -((prm.q % prm.p : ℕ) : ZMod prm.q) := by
    have hq0 : ((prm.p * prm.delta + prm.q % prm.p : ℕ) : ZMod prm.q) = 0 := by
      rw [ReInsPIReParams.delta, Nat.div_add_mod prm.q prm.p, ZMod.natCast_self]
    push_cast at hq0; exact eq_neg_of_add_eq_zero_left hq0
  have hcast_S : ((S : ℕ) : ZMod prm.q) = ((prm.p : ZMod prm.q) * ((S / prm.p : ℕ) : ZMod prm.q)) +
      (((∑ r : Fin (prm.N c), D c r w * v c r).val : ℕ) : ZMod prm.q) := by
    conv_lhs => rw [hS_eq]
    push_cast; rfl
  rw [show (∑ x : Fin (prm.N c), (((D c x w).val * (v c x).val : ℕ) : ZMod prm.q)) =
      ((S : ℕ) : ZMod prm.q) by simp [S], show ((S : ℕ) : ZMod prm.q) * (prm.delta : ZMod prm.q) =
      (((∑ r : Fin (prm.N c), D c r w * v c r).val : ℕ) : ZMod prm.q) * (prm.delta : ZMod prm.q) -
        ((S / prm.p : ℕ) : ZMod prm.q) * ((prm.q % prm.p : ℕ) : ZMod prm.q) by
    rw [hcast_S, add_mul, mul_right_comm, hpdelta]; ring]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_sum]; ring

/-- **Exact `reinspireLinearQuery` correctness**: recovers `∑ r, D c r w * v c r` for arbitrary
linear query vectors `v : (c : Fin prm.P) → Fin (prm.N c) → ZMod prm.p`. When `prm.p ∣ prm.q`,
the modular remainder term vanishes (`q % p = 0`). -/
theorem reinspireLinearQuery_correct (prm : ReInsPIReParams) (hval : prm.Valid)
    (B_s B_ksk B_e : ℕ) (s_int : Negacyclic ℤ prm.d)
    (hs : ∀ i : Fin prm.d, |s_int.coeffs i| ≤ B_s)
    (kb : InspiRINGKeyBundle prm.d prm.q prm.ℓ) (e5 eNeg : Fin prm.ℓ → Negacyclic ℤ prm.d)
    (hkb : IsInspiRINGKeyBundle prm.bDec (castPoly (q := prm.q) s_int) kb e5 eNeg)
    (he5 : ∀ j i, |(e5 j).coeffs i| ≤ B_ksk) (heNeg : ∀ j i, |(eNeg j).coeffs i| ≤ B_ksk)
    (D : ReInsPIReDB prm) (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (e : (c : Fin prm.P) → Fin (prm.N c) → ℤ) (he : ∀ c r, |e c r| ≤ B_e)
    (v : (c : Fin prm.P) → Fin (prm.N c) → ZMod prm.p)
    (hnoise :
      let B_pack := inspiringPackNoiseBound prm.m prm.ℓ (2 ^ prm.bDec) B_ksk
      let B_ms := asymModSwitchNoiseBound prm.q prm.qA prm.qB prm.d B_s
      let B_rem := (prm.maxHeight * (prm.p - 1) ^ 2 / prm.p) * (prm.q % prm.p)
      2 * prm.p * (prm.maxHeight * (prm.p - 1) * B_e + B_pack + B_ms + B_rem) +
        prm.q % prm.p < prm.q) :
    let s := castPoly (q := prm.q) s_int
    reinspireDecode prm s (reinspireAnswer prm D a (reinspireLinearQuery prm s kb a e v)) =
      fun c w => ∑ r : Fin (prm.N c), D c r w * v c r := by
  let : NeZero prm.q := hval.neZero_q; let : NeZero prm.p := hval.neZero_p
  rcases hval with ⟨hm, hq_odd, hp2, _, hq_dec, hqa1, _, hqb1, _⟩
  let s := castPoly (q := prm.q) s_int; let qry := reinspireLinearQuery prm s kb a e v
  funext c w; dsimp only [reinspireDecode, reinspireAnswer]
  set lin := c.val * prm.W + w.val
  set blk : Fin prm.numBlocks := ⟨lin / prm.d, linearSlot_div_d_lt_numBlocks prm c w⟩
  set j : Fin prm.d := ⟨lin % prm.d, Nat.mod_lt lin (Nat.pos_of_ne_zero (two_pow_ne_zero prm.m))⟩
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
  set S : ℕ := ∑ r : Fin (prm.N c), (D c r w).val * (v c r).val
  obtain ⟨hbm, hbb⟩ := reinspireBlock_masks_and_bodies_eq prm D a qry.bodies c w
  have hS_le : S ≤ prm.maxHeight * (prm.p - 1) ^ 2 :=
    (Finset.sum_le_sum fun r _ => Nat.mul_le_mul (Nat.le_sub_one_of_lt (ZMod.val_lt _))
      (Nat.le_sub_one_of_lt (ZMod.val_lt _))).trans ((by simp [sq] :
      (∑ _r : Fin (prm.N c), (prm.p - 1) * (prm.p - 1)) = prm.N c * (prm.p - 1) ^ 2).trans_le
      (Nat.mul_le_mul_right _ (prm.height_le_maxHeight c)))
  have hrem_bd : |((S / prm.p : ℕ) : ℤ) * ((prm.q % prm.p : ℕ) : ℤ)| ≤
      ((prm.maxHeight * (prm.p - 1) ^ 2 / prm.p) * (prm.q % prm.p) : ℕ) := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast Nat.mul_le_mul_right (prm.q % prm.p) (Nat.div_le_div_right hS_le)
  change reinspireRoundDecode prm.q prm.p
    ((rlwePhase s (asymModRescale prm.q (asymModSwitch prm.qA prm.qB packed))).coeffs j) = _
  rw [hms_ph, hpack_ph]; simp only [Negacyclic.coeffs_add, Pi.add_apply, coeffs_castPoly]
  rw [show reinspireBlockMasks prm D a blk j = _ from hbm,
    show reinspireBlockBodies prm D qry.bodies blk j = _ from hbb,
    reinspireLinearQuery_rowInner_sub prm D s kb a e v c w]
  have hcast_eq : (((∑ r : Fin (prm.N c), D c r w * v c r).val : ℤ) * (prm.delta : ℕ) +
        (e_row - ((S / prm.p : ℕ) : ℤ) * ((prm.q % prm.p : ℕ) : ℤ)) : ℤ) +
      (e_pack.coeffs j : ZMod prm.q) + (e_ms.coeffs j : ZMod prm.q) =
      ((((∑ r : Fin (prm.N c), D c r w * v c r).val : ℤ) * (prm.delta : ℕ) +
        (e_row - ((S / prm.p : ℕ) : ℤ) * ((prm.q % prm.p : ℕ) : ℤ) +
          e_pack.coeffs j + e_ms.coeffs j) : ℤ) : ZMod prm.q) := by push_cast; ring
  rw [hcast_eq]
  have hnatAbs : (e_row - ((S / prm.p : ℕ) : ℤ) * ((prm.q % prm.p : ℕ) : ℤ) +
      e_pack.coeffs j + e_ms.coeffs j).natAbs ≤
      prm.maxHeight * (prm.p - 1) * B_e + inspiringPackNoiseBound prm.m prm.ℓ (2 ^ prm.bDec) B_ksk +
        asymModSwitchNoiseBound prm.q prm.qA prm.qB prm.d B_s +
        (prm.maxHeight * (prm.p - 1) ^ 2 / prm.p) * (prm.q % prm.p) := by
    apply Int.ofNat_le.mp; rw [Int.natCast_natAbs]
    have := abs_add_le (e_row - ((S / prm.p : ℕ) : ℤ) * ((prm.q % prm.p : ℕ) : ℤ) +
      e_pack.coeffs j) (e_ms.coeffs j)
    have := abs_add_le (e_row - ((S / prm.p : ℕ) : ℤ) * ((prm.q % prm.p : ℕ) : ℤ))
      (e_pack.coeffs j)
    have := abs_sub e_row (((S / prm.p : ℕ) : ℤ) * ((prm.q % prm.p : ℕ) : ℤ))
    have hr : |e_row| ≤ _ := abs_rowError_le_maxHeight prm D e he c w
    have hp := hpack_bd j; have hm := hms_bd j; simp only [Nat.cast_add] at *; linarith
  dsimp only at hnoise; exact reinspireRoundDecode_eq hp2 _ _ (by
    have := Nat.mul_le_mul_left (2 * prm.p) hnatAbs; omega)

/-- **`vReinsPIRe` completeness (`vReinsPIRe_complete`)**: an honest server executing
`vReinsPIReAnswer` on `vReinsPIReQuery` produces `y = D iStar` and `z c = H c + γ c • D iStar`,
passing `vReinsPIReVerify H γ y z = true` deterministically (with probability `1`). -/
theorem vReinsPIRe_complete (prm : ReInsPIReParams) (hval : prm.Valid)
    {κ N W : ℕ} (hP : prm.P = 1 + κ) (hN : ∀ c : Fin prm.P, prm.N c = N) (hW : prm.W = W)
    (B_s B_ksk B_e : ℕ) (s_int : Negacyclic ℤ prm.d)
    (hs : ∀ i : Fin prm.d, |s_int.coeffs i| ≤ B_s)
    (kb : InspiRINGKeyBundle prm.d prm.q prm.ℓ) (e5 eNeg : Fin prm.ℓ → Negacyclic ℤ prm.d)
    (hkb : IsInspiRINGKeyBundle prm.bDec (castPoly (q := prm.q) s_int) kb e5 eNeg)
    (he5 : ∀ j i, |(e5 j).coeffs i| ≤ B_ksk) (heNeg : ∀ j i, |(eNeg j).coeffs i| ≤ B_ksk)
    (D : Matrix (Fin N) (Fin W) (ZMod prm.p))
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (e : (c : Fin prm.P) → Fin (prm.N c) → ℤ) (he : ∀ c r, |e c r| ≤ B_e)
    (M : Matrix (Fin κ) (Fin N) (ZMod prm.p)) (γ : Fin κ → ZMod prm.p) (iStar : Fin N)
    (hnoise :
      let B_pack := inspiringPackNoiseBound prm.m prm.ℓ (2 ^ prm.bDec) B_ksk
      let B_ms := asymModSwitchNoiseBound prm.q prm.qA prm.qB prm.d B_s
      let B_rem := (prm.maxHeight * (prm.p - 1) ^ 2 / prm.p) * (prm.q % prm.p)
      2 * prm.p * (prm.maxHeight * (prm.p - 1) * B_e + B_pack + B_ms + B_rem) +
        prm.q % prm.p < prm.q) :
    let s := castPoly (q := prm.q) s_int
    let H := vReinsPIReDigest M D
    let qry := vReinsPIReQuery prm hP hN s kb a e M γ iStar
    let ans := vReinsPIReAnswer prm hN hW D a qry
    let yz := vReinsPIReDecode prm hP hW s ans
    yz.1 = D iStar ∧ (∀ c : Fin κ, yz.2 c = H c + γ c • D iStar) ∧
      vReinsPIReVerify H γ yz.1 yz.2 = true := by
  dsimp only; set s := castPoly (q := prm.q) s_int
  let D_db : ReInsPIReDB prm := fun c r w =>
    D ⟨r.val, by rw [← hN c]; exact r.isLt⟩ ⟨w.val, by rw [← hW]; exact w.isLt⟩
  let v_db : (c : Fin prm.P) → Fin (prm.N c) → ZMod prm.p := fun c r =>
    vReinsPIRePlainVec M γ iStar ⟨c.val, by rw [← hP]; exact c.isLt⟩
      ⟨r.val, by rw [← hN c]; exact r.isLt⟩
  have hdec := reinspireLinearQuery_correct prm hval B_s B_ksk B_e s_int hs kb e5 eNeg hkb
    he5 heNeg D_db a e he v_db hnoise
  have hrow (c : Fin prm.P) (w : Fin W) : reinspireDecode prm s (vReinsPIReAnswer prm hN hW D a
      (vReinsPIReQuery prm hP hN s kb a e M γ iStar)) c ⟨w.val, by rw [hW]; exact w.isLt⟩ =
      ∑ r : Fin N, D r w * vReinsPIRePlainVec M γ iStar ⟨c.val, by rw [← hP]; exact c.isLt⟩ r := by
    have hc := congrFun (congrFun hdec c) ⟨w.val, by rw [hW]; exact w.isLt⟩
    dsimp only [D_db, v_db] at hc; erw [hc]
    exact (Fin.castOrderIso (hN c)).toEquiv.sum_comp fun r =>
      D r w * vReinsPIRePlainVec M γ iStar ⟨c.val, by rw [← hP]; exact c.isLt⟩ r
  have hy : (vReinsPIReDecode prm hP hW s (vReinsPIReAnswer prm hN hW D a
      (vReinsPIReQuery prm hP hN s kb a e M γ iStar))).1 = D iStar := by
    funext w; dsimp only [vReinsPIReDecode]; rw [hrow ⟨0, by omega⟩ w]; simp [vReinsPIRePlainVec]
  have hz c : (vReinsPIReDecode prm hP hW s (vReinsPIReAnswer prm hN hW D a
      (vReinsPIReQuery prm hP hN s kb a e M γ iStar))).2 c =
      vReinsPIReDigest M D c + γ c • D iStar := by
    funext w; dsimp only [vReinsPIReDecode]; rw [hrow ⟨c.val + 1, by omega⟩ w]
    simp only [vReinsPIRePlainVec, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
      Nat.add_sub_cancel, Fin.eta, mul_add, Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, vReinsPIReDigest, Matrix.mul_apply]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _) (by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        mul_comm])
  exact ⟨hy, hz, by rw [vReinsPIReVerify, decide_eq_true_eq]; exact fun c => by rw [hy, hz c]⟩

/-! ### Statistical Soundness over Prime Field `ZMod p` (`[Fact p.Prime]`) -/

private lemma card_filter_vReinsPIReVerify_eq_zero_le {p κ N W : ℕ} [Fact p.Prime]
    (D : Matrix (Fin N) (Fin W) (ZMod p)) (iStar : Fin N) (z' : Fin κ → Fin W → ZMod p)
    (hDne : D iStar ≠ 0) :
    (Finset.univ.filter fun mg : Matrix (Fin κ) (Fin N) (ZMod p) × (Fin κ → ZMod p) =>
        vReinsPIReVerify (vReinsPIReDigest mg.1 D) mg.2 0 z' = true).card ≤
      p ^ (κ * (N - 1)) * p ^ κ := by
  have ⟨w0, hw0⟩ : ∃ w0 : Fin W, D iStar w0 ≠ 0 := not_forall.mp fun h => hDne (funext h)
  let dropCol : Matrix (Fin κ) (Fin N) (ZMod p) × (Fin κ → ZMod p) →
      (Fin κ → {r : Fin N // r ≠ iStar} → ZMod p) × (Fin κ → ZMod p) :=
    fun mg => (fun c r => mg.1 c r.1, mg.2)
  let S := Finset.univ.filter fun mg : Matrix (Fin κ) (Fin N) (ZMod p) × (Fin κ → ZMod p) =>
    vReinsPIReVerify (vReinsPIReDigest mg.1 D) mg.2 0 z' = true
  have hinj : Set.InjOn dropCol (S : Set _) := by
    intro ⟨M1, γ1⟩ h1 ⟨M2, γ2⟩ h2 heq
    have hMrest : ∀ c r, r ≠ iStar → M1 c r = M2 c r :=
      fun c r hr => congrFun (congrFun (congrArg Prod.fst heq) c) ⟨r, hr⟩
    have hv (M : Matrix (Fin κ) (Fin N) (ZMod p)) (γ : Fin κ → ZMod p) (hm : (M, γ) ∈ S) c :
        (M * D) c w0 = z' c w0 := by
      simpa [vReinsPIReDigest] using
        (congrFun (of_decide_eq_true (Finset.mem_filter.mp hm).2 c) w0).symm
    refine Prod.ext (Matrix.ext fun c r => ?_) (congrArg Prod.snd heq : γ1 = γ2)
    by_cases hr : r = iStar
    · subst hr
      have hsum : (∑ x : Fin N, M1 c x * D x w0) = ∑ x : Fin N, M2 c x * D x w0 := by
        simpa only [Matrix.mul_apply] using (hv M1 γ1 h1 c).trans (hv M2 γ2 h2 c).symm
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
          Finset.sum_congr rfl fun x hx => by rw [hMrest c x (Finset.ne_of_mem_erase hx)]] at hsum
      exact mul_right_cancel₀ hw0 (add_right_cancel hsum)
    · exact hMrest c r hr
  have hcard_le := Finset.card_le_card_of_injOn dropCol (fun _ _ => Finset.mem_univ _) hinj
  have hcard_sub : Fintype.card {r : Fin N // r ≠ iStar} = N - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
    Fintype.card_fin, ZMod.card, hcard_sub, ← pow_mul, mul_comm (N - 1) κ] at hcard_le
  exact hcard_le

private lemma card_filter_vReinsPIReVerify_ne_zero_le {p κ N W : ℕ} [Fact p.Prime]
    (D : Matrix (Fin N) (Fin W) (ZMod p)) (y' : Fin W → ZMod p) (z' : Fin κ → Fin W → ZMod p)
    (hy0 : y' ≠ 0) :
    (Finset.univ.filter fun mg : Matrix (Fin κ) (Fin N) (ZMod p) × (Fin κ → ZMod p) =>
        vReinsPIReVerify (vReinsPIReDigest mg.1 D) mg.2 y' z' = true).card ≤ p ^ (κ * N) := by
  have ⟨w0, hw0⟩ : ∃ w0 : Fin W, y' w0 ≠ 0 := not_forall.mp fun h => hy0 (funext h)
  let S := Finset.univ.filter fun mg : Matrix (Fin κ) (Fin N) (ZMod p) × (Fin κ → ZMod p) =>
    vReinsPIReVerify (vReinsPIReDigest mg.1 D) mg.2 y' z' = true
  have hinj : Set.InjOn
      (Prod.fst : Matrix (Fin κ) (Fin N) (ZMod p) × (Fin κ → ZMod p) → _) (S : Set _) := by
    intro ⟨M1, γ1⟩ h1 ⟨M2, γ2⟩ h2 (hM : M1 = M2)
    subst hM; refine Prod.ext rfl (funext fun c => ?_)
    have hc1 := congrFun (of_decide_eq_true (Finset.mem_filter.mp h1).2 c) w0
    have hc2 := congrFun (of_decide_eq_true (Finset.mem_filter.mp h2).2 c) w0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc1 hc2
    exact mul_right_cancel₀ hw0 (add_left_cancel (hc1.symm.trans hc2))
  have hcard_le := Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _) hinj
  dsimp only [S] at hcard_le; rw [Finset.card_univ, Fintype.card_congr Matrix.of.symm] at hcard_le
  simpa [Fintype.card_fun, ZMod.card, ← pow_mul, mul_comm] using hcard_le

/-- **Statistical soundness (`vReinsPIRe_statistical_soundness_le`)**: over prime field
`ZMod p` (`[Fact p.Prime]`), for ANY malicious `(y', z')` with `y' ≠ D iStar` independent of
uniform `(M, γ)`, the probability that `vReinsPIReVerify (M * D) γ y' z' = true` is at most
`(1 / (p : ℝ)) ^ κ`. -/
theorem vReinsPIRe_statistical_soundness_le {p κ N W : ℕ} [Fact p.Prime]
    (D : Matrix (Fin N) (Fin W) (ZMod p)) (iStar : Fin N)
    (y' : Fin W → ZMod p) (z' : Fin κ → Fin W → ZMod p) (hne : y' ≠ D iStar) :
    ((PMF.uniformOfFintype (Matrix (Fin κ) (Fin N) (ZMod p) × (Fin κ → ZMod p))).toOuterMeasure
        {mg | vReinsPIReVerify (vReinsPIReDigest mg.1 D) mg.2 y' z' = true}).toReal ≤
      (1 / (p : ℝ)) ^ κ := by
  classical
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
  rw [PMF.toOuterMeasure_uniformOfFintype_toReal, one_div, inv_pow]
  have hcard_tot : (Fintype.card (Matrix (Fin κ) (Fin N) (ZMod p) × (Fin κ → ZMod p)) : ℝ) =
      (p : ℝ) ^ (κ * N) * (p : ℝ) ^ κ := by
    rw [Fintype.card_prod, Fintype.card_congr Matrix.of.symm]
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul, mul_comm N κ]
    push_cast; rfl
  rw [hcard_tot, div_le_iff₀ (by positivity)]
  have hfilter_le : ((Finset.univ.filter fun mg : Matrix (Fin κ) (Fin N) (ZMod p) ×
      (Fin κ → ZMod p) =>
      vReinsPIReVerify (vReinsPIReDigest mg.1 D) mg.2 y' z' = true).card : ℝ) ≤
      (p : ℝ) ^ (κ * N) := by
    by_cases hy0 : y' = 0
    · subst hy0
      have hle := card_filter_vReinsPIReVerify_eq_zero_le D iStar z' hne.symm
      have hkN : κ * (N - 1) + κ = κ * N := by
        calc κ * (N - 1) + κ = κ * (N - 1 + 1) := by ring
          _ = κ * N := by rw [Nat.sub_add_cancel (Fin.pos iStar)]
      calc _ ≤ ((p ^ (κ * (N - 1)) * p ^ κ : ℕ) : ℝ) := by exact_mod_cast hle
        _ = (p : ℝ) ^ (κ * N) := by push_cast; rw [← pow_add, hkN]
    · exact_mod_cast card_filter_vReinsPIReVerify_ne_zero_le D y' z' hy0
  calc _ ≤ (p : ℝ) ^ (κ * N) := hfilter_le
    _ = ((p : ℝ) ^ κ)⁻¹ * ((p : ℝ) ^ (κ * N) * (p : ℝ) ^ κ) := by field_simp

/-- **Masked statistical soundness (exact `Δ_y w ≠ 0` unique-root lemma)**: for any fixed query
vectors `v : Fin κ → Fin N → ZMod p` with `M γ c := v c - γ c • e_{iStar}`, for ANY `(y', z')`
with `y' ≠ D iStar` independent of uniform `γ`,
`Pr_γ[vReinsPIReVerify (M γ * D) γ y' z' = true] ≤ (1 / p) ^ κ`. -/
theorem vReinsPIRe_statistical_soundness_masked_le {p κ N W : ℕ} [Fact p.Prime]
    (D : Matrix (Fin N) (Fin W) (ZMod p)) (iStar : Fin N)
    (v : Fin κ → Fin N → ZMod p) (y' : Fin W → ZMod p) (z' : Fin κ → Fin W → ZMod p)
    (hne : y' ≠ D iStar) :
    let e_i : Fin N → ZMod p := fun r => if r = iStar then 1 else 0
    let M_of : (Fin κ → ZMod p) → Matrix (Fin κ) (Fin N) (ZMod p) :=
      fun γ => Matrix.of fun c => v c - γ c • e_i
    ((PMF.uniformOfFintype (Fin κ → ZMod p)).toOuterMeasure
        {γ | vReinsPIReVerify (vReinsPIReDigest (M_of γ) D) γ y' z' = true}).toReal ≤
      (1 / (p : ℝ)) ^ κ := by
  classical
  dsimp only
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
  have ⟨w0, hw0⟩ : ∃ w0 : Fin W, y' w0 - D iStar w0 ≠ 0 :=
    let ⟨w0, h⟩ := not_forall.mp fun h => hne (funext h); ⟨w0, sub_ne_zero.mpr h⟩
  rw [PMF.toOuterMeasure_uniformOfFintype_toReal, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ZMod.card, Nat.cast_pow, one_div, inv_pow, inv_eq_one_div]
  refine div_le_div_of_nonneg_right (by
    norm_cast; refine Finset.card_le_one.mpr fun γ1 h1 γ2 h2 => funext fun c => ?_
    have hc (γ : Fin κ → ZMod p) (hv : vReinsPIReVerify (vReinsPIReDigest (Matrix.of fun c =>
        v c - γ c • fun r => ((if r = iStar then 1 else 0 : ℕ) : ZMod p)) D) γ y' z' = true) :
        γ c * (y' w0 - D iStar w0) = z' c w0 - ∑ r : Fin N, v c r * D r w0 := by
      have hcw := congrFun ((of_decide_eq_true hv) c) w0
      simp only [vReinsPIReDigest, Matrix.mul_apply, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Pi.add_apply, sub_mul, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        ite_mul, zero_mul, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at hcw
      linear_combination -hcw
    exact mul_right_cancel₀ hw0
      ((hc γ1 (Finset.mem_filter.mp h1).2).trans (hc γ2 (Finset.mem_filter.mp h2).2).symm))
    (by positivity)

/-! ### Computational Soundness & Client Privacy via ReInsPIRe -/

/-- Flattened `(1 + κ_mac) * N` plaintext message vector in `ZMod (F.q κ_sec)` encoding
`(e_{iStar}, M 0 + γ 0 • e_{iStar}, ..., M (κ_mac-1) + γ (κ_mac-1) • e_{iStar})`. -/
@[expose] def vReinsPIRePlainMsg (F : ReInsPIReFamily) (N κ_mac : ℕ)
    (M : Matrix (Fin κ_mac) (Fin N) (ZMod F.p)) (γ : Fin κ_mac → ZMod F.p) (iStar : Fin N)
    (κ_sec : ℕ) : Fin ((1 + κ_mac) * N) → ZMod (F.q κ_sec) := fun idx =>
  if hN : 0 < N then (((vReinsPIRePlainVec M γ iStar
    ⟨idx.val / N, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (mul_comm _ _))⟩
    ⟨idx.val % N, Nat.mod_lt _ hN⟩).val * (F.q κ_sec / F.p) : ℕ) : ZMod (F.q κ_sec)) else 0

/-- Encrypted `vReinsPIRe` client view for fixed `(M, γ, iStar)` under `F : ReInsPIReFamily`. -/
@[expose] noncomputable def vReinsPIReClientViewAt (F : ReInsPIReFamily)
    [∀ κ, NeZero (F.q κ)] (N κ_mac : ℕ) (M : Matrix (Fin κ_mac) (Fin N) (ZMod F.p))
    (γ : Fin κ_mac → ZMod F.p) (iStar : Fin N) (κ_sec : ℕ) : PMF (List Bool) :=
  inspiringClientViewEnsemble F.m (fun _ => (1 + κ_mac) * N) F.q F.bDec F.ℓ
    (fun k => F.secretLaw k) (fun k => F.kskErrorLaw k)
    (fun k => F.queryErrorLaw ((1 + κ_mac) * N) k) (vReinsPIRePlainMsg F N κ_mac M γ iStar) κ_sec

/-- Full `vReinsPIRe` server query distribution sampling uniform `(M, γ)` and encrypting
`vReinsPIRePlainVec M γ iStar`. -/
@[expose] noncomputable def vReinsPIReClientView (F : ReInsPIReFamily)
    [∀ κ, NeZero (F.q κ)] [Fact F.p.Prime] (N κ_mac : ℕ) (iStar : Fin N) (κ_sec : ℕ) :
    PMF (List Bool) :=
  (PMF.uniformOfFintype (Matrix (Fin κ_mac) (Fin N) (ZMod F.p) × (Fin κ_mac → ZMod F.p))).bind
    fun mg => vReinsPIReClientViewAt F N κ_mac mg.1 mg.2 iStar κ_sec

/-- Dummy all-zero query distribution used as the ideal reference for computational soundness. -/
@[expose] noncomputable def vReinsPIReDummyView (F : ReInsPIReFamily)
    [∀ κ, NeZero (F.q κ)] (N κ_mac : ℕ) (κ_sec : ℕ) : PMF (List Bool) :=
  inspiringClientViewEnsemble F.m (fun _ => (1 + κ_mac) * N) F.q F.bDec F.ℓ
    (fun k => F.secretLaw k) (fun k => F.kskErrorLaw k)
    (fun k => F.queryErrorLaw ((1 + κ_mac) * N) k) (fun _ _ => 0) κ_sec

/-- Cheating game for a malicious server `A : List Bool → PMF ((Fin W → ZMod F.p) ×
(Fin κ_mac → Fin W → ZMod F.p))` against a query sampler `qDist M γ`. -/
@[expose] noncomputable def vReinsPIReCheatGame {p κ_mac N W : ℕ} [Fact p.Prime]
    (D : Matrix (Fin N) (Fin W) (ZMod p)) (iStar : Fin N)
    (qDist : Matrix (Fin κ_mac) (Fin N) (ZMod p) → (Fin κ_mac → ZMod p) → PMF (List Bool))
    (A : List Bool → PMF ((Fin W → ZMod p) × (Fin κ_mac → Fin W → ZMod p))) : Game :=
  (PMF.uniformOfFintype (Matrix (Fin κ_mac) (Fin N) (ZMod p) × (Fin κ_mac → ZMod p))).bind
    fun mg => (qDist mg.1 mg.2).bind fun qW => (A qW).map fun yz =>
      decide (yz.1 ≠ D iStar ∧ vReinsPIReVerify (vReinsPIReDigest mg.1 D) mg.2 yz.1 yz.2 = true)

/-- **Computational soundness (`vReinsPIRe_computational_soundness_le`)**: over ReInsPIRe
ciphertexts, any malicious server's cheating probability is at most
`(1 / (F.p : ℝ)) ^ κ_mac + Adv_ReInsPIRe_priv`, where `Adv_ReInsPIRe_priv` is the ReInsPIRe
query-distinguishing advantage between `vReinsPIReClientViewAt` and `vReinsPIReDummyView`. -/
theorem vReinsPIRe_computational_soundness_le (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)]
    [Fact F.p.Prime] {κ_mac N W : ℕ} (D : Matrix (Fin N) (Fin W) (ZMod F.p)) (iStar : Fin N)
    (κ_sec : ℕ) (A : List Bool → PMF ((Fin W → ZMod F.p) × (Fin κ_mac → Fin W → ZMod F.p))) :
    let realCheat := vReinsPIReCheatGame D iStar
      (fun M γ => vReinsPIReClientViewAt F N κ_mac M γ iStar κ_sec) A
    let idealCheat := vReinsPIReCheatGame D iStar
      (fun _ _ => vReinsPIReDummyView F N κ_mac κ_sec) A
    (Game.succProbability realCheat : ℝ) ≤
      (1 / (F.p : ℝ)) ^ κ_mac + Game.advantage realCheat idealCheat := by
  dsimp only
  set realCheat := vReinsPIReCheatGame D iStar
    (fun M γ => vReinsPIReClientViewAt F N κ_mac M γ iStar κ_sec) A
  set idealCheat := vReinsPIReCheatGame D iStar (fun _ _ => vReinsPIReDummyView F N κ_mac κ_sec) A
  have htri : (Game.succProbability realCheat : ℝ) ≤
      (Game.succProbability idealCheat : ℝ) + (Game.advantage realCheat idealCheat : ℝ) := by
    rw [Game.coe_advantage]
    linarith [le_abs_self ((Game.succProbability realCheat : ℝ) - Game.succProbability idealCheat)]
  refine htri.trans (add_le_add ?_ le_rfl)
  let dummyOut := (vReinsPIReDummyView F N κ_mac κ_sec).bind A
  let pVerify : ((Fin W → ZMod F.p) × (Fin κ_mac → Fin W → ZMod F.p)) → PMF Bool :=
    fun yz => (PMF.uniformOfFintype (Matrix (Fin κ_mac) (Fin N) (ZMod F.p) ×
      (Fin κ_mac → ZMod F.p))).map fun mg => decide (yz.1 ≠ D iStar ∧
        vReinsPIReVerify (vReinsPIReDigest mg.1 D) mg.2 yz.1 yz.2 = true)
  have hideal_comm : idealCheat = dummyOut.bind pVerify := by
    dsimp only [idealCheat, vReinsPIReCheatGame, dummyOut, pVerify, PMF.map]
    rw [PMF.bind_comm, PMF.bind_bind]
    exact congrArg (PMF.bind _) (funext fun qW => by rw [PMF.bind_comm]; rfl)
  have hpoint : ∀ yz, (pVerify yz true).toReal ≤ (1 / (F.p : ℝ)) ^ κ_mac := by
    rintro ⟨y', z'⟩; dsimp only [pVerify]
    by_cases hy : y' = D iStar
    · simp [hy, PMF.map_apply]
    · have hev : pVerify (y', z') true = (PMF.uniformOfFintype (Matrix (Fin κ_mac) (Fin N)
          (ZMod F.p) × (Fin κ_mac → ZMod F.p))).toOuterMeasure
            {mg | vReinsPIReVerify (vReinsPIReDigest mg.1 D) mg.2 y' z' = true} := by
        classical
        simp only [pVerify]; rw [PMF.map_apply, PMF.toOuterMeasure_apply]
        refine tsum_congr fun mg => ?_
        by_cases hv : vReinsPIReVerify (vReinsPIReDigest mg.1 D) mg.2 y' z' = true <;>
          simp [hy, hv]
      rw [hev]; exact vReinsPIRe_statistical_soundness_le D iStar y' z' hy
  rw [hideal_comm, Game.coe_succProbability]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc (dummyOut.bind pVerify) true
      = ∑' yz, dummyOut yz * pVerify yz true := PMF.bind_apply _ _ _
    _ ≤ ∑' yz, dummyOut yz * ENNReal.ofReal ((1 / (F.p : ℝ)) ^ κ_mac) := tsum_le_tsum
          fun yz => mul_le_mul_of_nonneg_left
            ((ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) (by positivity)).mpr
              (hpoint yz)) (by positivity)
    _ = ENNReal.ofReal ((1 / (F.p : ℝ)) ^ κ_mac) := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem computableInPolyTime_vReinsPIRePlainMsg (F : ReInsPIReFamily)
    (hq : ComputableInPolyTime F.q encUnary encNat) (N κ_mac : ℕ)
    (M : Matrix (Fin κ_mac) (Fin N) (ZMod F.p)) (γ : Fin κ_mac → ZMod F.p) (iStar : Fin N) :
    ComputableInPolyTime
      (fun κ_sec => inspiringMsgCoeffs (vReinsPIRePlainMsg F N κ_mac M γ iStar κ_sec))
      encUnary (encList encNat) := by
  let vals : List ℕ := List.ofFn fun idx : Fin ((1 + κ_mac) * N) =>
    if hN : 0 < N then (vReinsPIRePlainVec M γ iStar
      ⟨idx.val / N, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (mul_comm _ _))⟩
      ⟨idx.val % N, Nat.mod_lt _ hN⟩).val else 0
  have heq : (fun κ_sec => inspiringMsgCoeffs (vReinsPIRePlainMsg F N κ_mac M γ iStar κ_sec)) =
      fun κ_sec => (List.range ((1 + κ_mac) * N)).map fun idx =>
        (vals.getD idx 0 * (F.q κ_sec / F.p)) % F.q κ_sec := by
    funext κ_sec; apply List.ext_getElem (by simp [inspiringMsgCoeffs]) fun idx hidx _ => ?_
    have hlt : idx < (1 + κ_mac) * N := by simpa [inspiringMsgCoeffs] using hidx
    by_cases hN : 0 < N
    · simp only [inspiringMsgCoeffs, List.getElem_ofFn, List.getElem_map, List.getElem_range,
        vReinsPIRePlainMsg, vals, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hlt,
        Option.getD_some, hN, ↓reduceDIte, ZMod.val_natCast]
    · have : N = 0 := by omega
      subst this; simp at hlt
  rw [heq]; open ComputableInPolyTime in
  refine mapWithInput (range.comp (const ((1 + κ_mac) * N))) ?_
  have hq1 := hq.comp (fst encUnary encUnary)
  have hvals : ComputableInPolyTime (fun _ : ℕ × ℕ => vals)
      (encPair encUnary encUnary) (encList encNat) := const vals
  exact binary_mod' (binary_mul' (listGetDWithInput hvals (snd encUnary encUnary) 0)
    (binary_div' hq1 (const F.p))) hq1

private theorem negligible_finset_sum {α : Type*} [Fintype α] (f : α → ℕ → ℝ≥0)
    (hf : ∀ x, Negligible (f x)) : Negligible (fun κ => ∑ x : α, f x κ) := by
  have : (fun κ => ∑ x : α, f x κ) = ∑ x : α, f x := by funext κ; simp
  rw [this]; exact Finset.univ.sum_induction (p := fun g : ℕ → ℝ≥0 => Negligible g) _
    (fun _ _ => Negligible.add) negligible_zero fun x _ => hf x

/-- **Computational soundness negligible error**: for any strict PPT malicious server `A`,
under `RLWEAutomorphCircularSecure` and rank-1 `DecisionModuleLWEWith` from `ReInsPIRe`, the
advantage `Game.advantage realCheat idealCheat` is `Negligible`. -/
theorem vReinsPIRe_computational_soundness_negligible (F : ReInsPIReFamily)
    [∀ κ, NeZero (F.q κ)] [Fact F.p.Prime] {κ_mac N W : ℕ}
    (D : Matrix (Fin N) (Fin W) (ZMod F.p)) (iStar : Fin N)
    (hF : F.IsPolyTime)
    (hcirc : RLWEAutomorphCircularSecure F.m (fun _ => (1 + κ_mac) * N) F.q F.bDec F.ℓ
      (fun κ => F.secretLaw κ) (fun κ => F.kskErrorLaw κ)
      (fun κ => F.queryErrorLaw ((1 + κ_mac) * N) κ))
    (hlwe : DecisionModuleLWEWith (fun _ => (1 + κ_mac) * N) (fun _ => 1)
      (fun κ => 2 ^ F.m κ) F.q (fun κ => F.secretLaw κ)
      (fun κ => F.queryErrorLaw ((1 + κ_mac) * N) κ))
    (A : ℕ → List Bool → ProbComp ((Fin W → ZMod F.p) × (Fin κ_mac → Fin W → ZMod F.p)))
    (hA : ∀ (M : Matrix (Fin κ_mac) (Fin N) (ZMod F.p)) (γ : Fin κ_mac → ZMod F.p),
      IsPPT encBool (fun κ qW => (fun yz =>
        decide (yz.1 ≠ D iStar ∧ vReinsPIReVerify (vReinsPIReDigest M D) γ yz.1 yz.2 = true)) <$>
        A κ qW)) :
    Negligible (fun κ_sec => Game.advantage
      (vReinsPIReCheatGame D iStar
        (fun M γ => vReinsPIReClientViewAt F N κ_mac M γ iStar κ_sec)
        (fun qW => ProbComp.eval (A κ_sec qW)))
      (vReinsPIReCheatGame D iStar
        (fun _ _ => vReinsPIReDummyView F N κ_mac κ_sec)
        (fun qW => ProbComp.eval (A κ_sec qW)))) := by
  rcases hF with ⟨hd, hq, _, hℓ, _, _, _⟩
  have hzero : ComputableInPolyTime (fun κ_sec => inspiringMsgCoeffs
      (fun _ : Fin ((1 + κ_mac) * N) => (0 : ZMod (F.q κ_sec)))) encUnary (encList encNat) := by
    rw [show (fun κ_sec => inspiringMsgCoeffs (fun _ : Fin ((1 + κ_mac) * N) =>
        (0 : ZMod (F.q κ_sec)))) = fun _ => List.replicate ((1 + κ_mac) * N) 0 from funext fun _ =>
      List.ext_getElem (by simp [inspiringMsgCoeffs]) fun _ _ _ => by simp [inspiringMsgCoeffs]]
    exact ComputableInPolyTime.const _
  let α := Matrix (Fin κ_mac) (Fin N) (ZMod F.p) × (Fin κ_mac → ZMod F.p)
  let pred (M : Matrix (Fin κ_mac) (Fin N) (ZMod F.p)) (γ : Fin κ_mac → ZMod F.p)
      (yz : (Fin W → ZMod F.p) × (Fin κ_mac → Fin W → ZMod F.p)) : Bool :=
    decide (yz.1 ≠ D iStar ∧ vReinsPIReVerify (vReinsPIReDigest M D) γ yz.1 yz.2 = true)
  let advTerm : α → ℕ → ℝ≥0 := fun mg κ_sec => Game.advantage
    (distinguishingGame (vReinsPIReClientViewAt F N κ_mac mg.1 mg.2 iStar κ_sec)
      (fun qW => pred mg.1 mg.2 <$> A κ_sec qW))
    (distinguishingGame (vReinsPIReDummyView F N κ_mac κ_sec)
      (fun qW => pred mg.1 mg.2 <$> A κ_sec qW))
  have hterm (mg : α) : Negligible (advTerm mg) :=
    inspiring_queries_indistinguishable F.m (fun _ => (1 + κ_mac) * N) F.q F.bDec F.ℓ
      (fun κ => F.secretLaw κ) (fun κ => F.kskErrorLaw κ)
      (fun κ => F.queryErrorLaw ((1 + κ_mac) * N) κ)
      (vReinsPIRePlainMsg F N κ_mac mg.1 mg.2 iStar) (fun _ _ => 0) hd (.const _) hℓ hq
      (computableInPolyTime_vReinsPIRePlainMsg F hq N κ_mac mg.1 mg.2 iStar) hzero hcirc hlwe
      (fun κ qW => pred mg.1 mg.2 <$> A κ qW) (hA mg.1 mg.2)
  have hnegl : Negligible (fun κ_sec => ∑ x, advTerm x κ_sec) :=
    negligible_finset_sum advTerm hterm
  have hle : ∀ κ_sec, Game.advantage
      (vReinsPIReCheatGame D iStar (fun M γ => vReinsPIReClientViewAt F N κ_mac M γ iStar κ_sec)
        (fun qW => ProbComp.eval (A κ_sec qW)))
      (vReinsPIReCheatGame D iStar (fun _ _ => vReinsPIReDummyView F N κ_mac κ_sec)
        (fun qW => ProbComp.eval (A κ_sec qW))) ≤ ∑ x, advTerm x κ_sec := by
    intro κ_sec
    let q1 : Matrix (Fin κ_mac) (Fin N) (ZMod F.p) → (Fin κ_mac → ZMod F.p) → PMF (List Bool) :=
      fun M γ => vReinsPIReClientViewAt F N κ_mac M γ iStar κ_sec
    let q2 : Matrix (Fin κ_mac) (Fin N) (ZMod F.p) → (Fin κ_mac → ZMod F.p) → PMF (List Bool) :=
      fun _ _ => vReinsPIReDummyView F N κ_mac κ_sec
    let g (qDist : Matrix (Fin κ_mac) (Fin N) (ZMod F.p) → (Fin κ_mac → ZMod F.p) →
        PMF (List Bool)) (mg : α) : Game :=
      distinguishingGame (qDist mg.1 mg.2) (fun qW => pred mg.1 mg.2 <$> A κ_sec qW)
    have hrew qDist : vReinsPIReCheatGame D iStar qDist (fun qW => ProbComp.eval (A κ_sec qW)) =
        (PMF.uniformOfFintype α).bind (g qDist) := by
      refine congrArg (PMF.bind _) (funext fun mg => ?_)
      simp only [g, pred, distinguishingGame_eq_bind, ProbComp.eval_map]; rfl
    rw [hrew q1, hrew q2]
    exact Game.advantage_bind_le_nnreal (PMF.uniformOfFintype α) (g q1) (g q2) fun mg =>
      Finset.single_le_sum (f := fun x => advTerm x κ_sec) (fun _ _ => bot_le) (Finset.mem_univ mg)
  exact negligible_of_le hnegl hle

/-- **Client query privacy (`vReinsPIRe_client_private`)**: for any two target indices
`i0, i1 : Fin N`, the `vReinsPIRe` query views are computationally indistinguishable against all
uniform strict PPT distinguishers under ReInsPIRe's `RLWEAutomorphCircularSecure` and
`DecisionModuleLWEWith` assumptions. -/
theorem vReinsPIRe_client_private (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)]
    [Fact F.p.Prime] {κ_mac N : ℕ} (i0 i1 : Fin N) (hF : F.IsPolyTime)
    (hcirc : RLWEAutomorphCircularSecure F.m (fun _ => (1 + κ_mac) * N) F.q F.bDec F.ℓ
      (fun κ => F.secretLaw κ) (fun κ => F.kskErrorLaw κ)
      (fun κ => F.queryErrorLaw ((1 + κ_mac) * N) κ))
    (hlwe : DecisionModuleLWEWith (fun _ => (1 + κ_mac) * N) (fun _ => 1)
      (fun κ => 2 ^ F.m κ) F.q (fun κ => F.secretLaw κ)
      (fun κ => F.queryErrorLaw ((1 + κ_mac) * N) κ)) :
    ComputationallyIndistinguishable
      (vReinsPIReClientView F N κ_mac i0) (vReinsPIReClientView F N κ_mac i1) := by
  rcases hF with ⟨hd, hq, _, hℓ, _, _, _⟩; intro D hD
  let advTerm : Matrix (Fin κ_mac) (Fin N) (ZMod F.p) × (Fin κ_mac → ZMod F.p) → ℕ → ℝ≥0 :=
    fun mg κ_sec => Game.advantage
      (distinguishingGame (vReinsPIReClientViewAt F N κ_mac mg.1 mg.2 i0 κ_sec) (D κ_sec))
      (distinguishingGame (vReinsPIReClientViewAt F N κ_mac mg.1 mg.2 i1 κ_sec) (D κ_sec))
  have hterm (mg : Matrix (Fin κ_mac) (Fin N) (ZMod F.p) × (Fin κ_mac → ZMod F.p)) :
      Negligible (advTerm mg) :=
    inspiring_queries_indistinguishable F.m (fun _ => (1 + κ_mac) * N) F.q F.bDec F.ℓ
      (fun κ => F.secretLaw κ) (fun κ => F.kskErrorLaw κ)
      (fun κ => F.queryErrorLaw ((1 + κ_mac) * N) κ)
      (vReinsPIRePlainMsg F N κ_mac mg.1 mg.2 i0) (vReinsPIRePlainMsg F N κ_mac mg.1 mg.2 i1)
      hd (.const _) hℓ hq (computableInPolyTime_vReinsPIRePlainMsg F hq N κ_mac mg.1 mg.2 i0)
      (computableInPolyTime_vReinsPIRePlainMsg F hq N κ_mac mg.1 mg.2 i1) hcirc hlwe D hD
  have hnegl : Negligible (fun κ_sec => ∑ x, advTerm x κ_sec) :=
    negligible_finset_sum advTerm hterm
  have hle : ∀ κ_sec, Game.advantage
      (distinguishingGame (vReinsPIReClientView F N κ_mac i0 κ_sec) (D κ_sec))
      (distinguishingGame (vReinsPIReClientView F N κ_mac i1 κ_sec) (D κ_sec)) ≤
      ∑ x, advTerm x κ_sec := by
    intro κ_sec
    let g (i : Fin N) (mg : Matrix (Fin κ_mac) (Fin N) (ZMod F.p) × (Fin κ_mac → ZMod F.p)) :
        Game :=
      distinguishingGame (vReinsPIReClientViewAt F N κ_mac mg.1 mg.2 i κ_sec) (D κ_sec)
    have hrew (i : Fin N) :
        distinguishingGame (vReinsPIReClientView F N κ_mac i κ_sec) (D κ_sec) =
        (PMF.uniformOfFintype (Matrix (Fin κ_mac) (Fin N) (ZMod F.p) ×
          (Fin κ_mac → ZMod F.p))).bind (g i) := by
      simp only [distinguishingGame_eq_bind, vReinsPIReClientView, g]
      exact PMF.bind_bind _ _ _
    rw [hrew i0, hrew i1]
    exact Game.advantage_bind_le_nnreal (PMF.uniformOfFintype _) (g i0) (g i1) fun mg =>
      Finset.single_le_sum (f := fun x => advTerm x κ_sec) (fun _ _ => bot_le) (Finset.mem_univ mg)
  exact negligible_of_le hnegl hle

/-- Direct slot-0 privacy corollary from `reinspire_isPartitionedCPIR`. -/
theorem vReinsPIRe_slotZero_private_of_reinspire (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)]
    (N W : ℕ) (hF : F.IsPolyTime) (hmargin : F.ValidMargin N W)
    (hcirc : RLWEAutomorphCircularSecure F.m (fun _ => N) F.q F.bDec F.ℓ
      (fun κ => F.secretLaw κ) (fun κ => F.kskErrorLaw κ) (fun κ => F.queryErrorLaw N κ))
    (hlwe : DecisionModuleLWEWith (fun _ => N) (fun _ => 1) (fun κ => 2 ^ F.m κ) F.q
      (fun κ => F.secretLaw κ) (fun κ => F.queryErrorLaw N κ)) :
    (reinspireSingleServerCPIR F N W).IsCompPrivate :=
  (reinspire_isPartitionedCPIR F (P := 1) (fun _ => N) W hF (fun _ => hmargin)
    (fun _ => hcirc) (fun _ => hlwe)).2.2.1 ⟨0, Nat.zero_lt_one⟩

/-! ## Section 4: Concrete Non-Vacuity Witnesses -/

/-- Witness 1 (`d = 4, t = 2`, `k = 1`, `q = 65537, p = 2, b = 6, ℓ = 3`):
1. `k = 1` binary `cmuxTree` folding 2 RLWE ciphertexts into 1 (`r₂* = 1`, non-zero RGSW noise
   `B_rgsw = 1`, noise `≤ 1536`, `2×` download reduction).
2. `monomialFold` on a `2`-strided packed ciphertext (`stride = 2`), multiplying by `X^{-2}` via
   1 external product and recovering both slots of record `r₂* = 1`.
3. Full 2D (`t = 2`) ReInsPIRe end-to-end correctness via `reinspire2D_cmuxTree_correct`. -/
theorem witness_2dim_d4_t2
    (D2 : Fin (2 ^ 1) → ReInsPIReDB reinspireWitnessParams)
    (a : (c : Fin 2) → Fin ((![2, 3] : Fin 2 → ℕ) c) → Fin 4 → ZMod 65537)
    (ksk5A kskNegA selA0 selA1 monoA0 monoA1 : Fin 3 → Negacyclic (ZMod 65537) 4)
    (idx : (c : Fin 2) → Fin ((![2, 3] : Fin 2 → ℕ) c)) :
    let prm := reinspireWitnessParams
    let s_int : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
    let s : Negacyclic (ZMod 65537) 4 := castPoly s_int
    let e5 : Fin 3 → Negacyclic ℤ 4 := fun _ => Negacyclic.ofCoeffs ![1, 0, -1, 0]
    let eNeg : Fin 3 → Negacyclic ℤ 4 := fun _ => Negacyclic.ofCoeffs ![0, 1, 0, -1]
    let e0 : Fin 3 → Negacyclic ℤ 4 := fun _ => Negacyclic.ofCoeffs ![1, 0, 0, -1]
    let e1 : Fin 3 → Negacyclic ℤ 4 := fun _ => Negacyclic.ofCoeffs ![0, -1, 1, 0]
    let kb : InspiRINGKeyBundle 4 65537 3 :=
      { ksk5 := fun j => (ksk5A j, ksk5A j * s + (2 ^ (j.val * 6) : ZMod 65537) •
          galoisAutomorph (two_pow_ne_zero 2) 5 odd_five s + castPoly (e5 j))
        kskNeg := fun j => (kskNegA j, kskNegA j * s + (2 ^ (j.val * 6) : ZMod 65537) •
          galoisAutomorph (two_pow_ne_zero 2) (2 * 2 ^ 2 - 1) (odd_two_mul_two_pow_sub_one 2) s +
            castPoly (eNeg j)) }
    let r2Star : Fin 2 := ⟨1, by decide⟩
    let sel : Fin 1 → RGSWCt 4 65537 3 := fun _ => rgswEncrypt 6 s 1 selA0 selA1 e0 e1
    let C_mono := rgswEncrypt 6 s
      (negacyclicMonomial (two_pow_ne_zero 2) (2 * 4 - 1 * (4 / 2))) monoA0 monoA1 e0 e1
    let ct0 : RLWECt 4 65537 := (Negacyclic.ofCoeffs ![3, 1, 4, 2],
      Negacyclic.ofCoeffs ![3, 1, 4, 2] * s + Negacyclic.ofCoeffs ![10, 20, 30, 40])
    let ct1 : RLWECt 4 65537 := (Negacyclic.ofCoeffs ![5, 2, 1, 7],
      Negacyclic.ofCoeffs ![5, 2, 1, 7] * s + Negacyclic.ofCoeffs ![11, 22, 33, 44])
    let f_pack : Fin 2 → Fin 2 → ZMod 65537 := ![![100, 200], ![300, 400]]
    let packed : RLWECt 4 65537 := (Negacyclic.ofCoeffs ![2, 5, 9, 3],
      Negacyclic.ofCoeffs ![2, 5, 9, 3] * s + ∑ r2 : Fin 2, ∑ w : Fin 2,
        f_pack r2 w • negacyclicMonomial (two_pow_ne_zero 2) (r2.val * 2 + w.val))
    let qry := reinspireQuery prm s kb a (fun _ _ => 1) idx
    let blockAns : Fin prm.numBlocks → AsymRLWECt 4 4096 1024 := fun blk =>
      asymModSwitch 4096 1024 (cmuxTree 6 3 1 sel fun r2 =>
        inspiringPack (preprocessPack 6 (reinspireBlockMasks prm (D2 r2) a blk) kb)
          (reinspireBlockBodies prm (D2 r2) qry.bodies blk))
    (∃ e_out : Negacyclic ℤ 4, rlwePhase s (cmuxTree 6 3 1 sel ![ct0, ct1]) =
      Negacyclic.ofCoeffs ![11, 22, 33, 44] + castPoly e_out ∧ ∀ i, |e_out.coeffs i| ≤ 1536) ∧
    (∀ i : Fin 2,
      (rlwePhase s (monomialFold 6 3 C_mono packed)).coeffs ⟨i.val, by omega⟩ = f_pack r2Star i +
        (castPoly (q := 65537) (rgswExtNoise 6 3 packed e0 e1)).coeffs ⟨i.val, by omega⟩ ∧
      ∀ j : Fin 4, |(rgswExtNoise 6 3 packed e0 e1).coeffs j| ≤ 1536) ∧
    (reinspireDecode prm s blockAns = fun c => D2 r2Star c (idx c)) := by
  extract_lets prm s_int s e5 eNeg e0 e1 kb r2Star sel C_mono ct0 ct1 f_pack packed qry blockAns
  have hs : ∀ i : Fin 4, |s_int.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have he0 : ∀ j i, |(e0 j).coeffs i| ≤ (1 : ℕ) := fun _ i => by fin_cases i <;> decide
  have he1 : ∀ j i, |(e1 j).coeffs i| ≤ (1 : ℕ) := fun _ i => by fin_cases i <;> decide
  have hval : prm.Valid := ⟨by decide, ⟨32768, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩
  have hsel : ∀ lvl : Fin 1, IsRGSWCt (d := 4) (q := 65537) (ℓ := 3) 6 s
      (if r2Star.val.testBit lvl.val then 1 else 0) (sel lvl) e0 e1 := fun lvl => by
    fin_cases lvl; simpa [r2Star] using isRGSWCt_rgswEncrypt 6 s 1 selA0 selA1 e0 e1
  refine ⟨?_, ?_, ?_⟩
  · let μ : Fin 2 → Negacyclic (ZMod 65537) 4 :=
      ![Negacyclic.ofCoeffs ![10, 20, 30, 40], Negacyclic.ofCoeffs ![11, 22, 33, 44]]
    obtain ⟨e_out, hph, hbd⟩ := cmuxTree_correct_and_noise_le (d := 4) (q := 65537) 6 3 64 1 0 1
      (by decide) (by decide) s r2Star sel (fun _ => e0) (fun _ => e1) hsel (fun _ => he0)
      (fun _ => he1) ![ct0, ct1] μ (fun _ => 0) (fun j => by fin_cases j <;> simp [ct0, ct1, μ,
      rlwePhase]) (fun _ _ => by simp)
    exact ⟨e_out, hph, fun i => (hbd i).trans (by decide)⟩
  · obtain ⟨hph, _⟩ := monomialFold_correct (two_pow_ne_zero 2) (by decide) (by decide) 6 3 64 1 0
      (by decide) (by decide) s r2Star C_mono e0 e1
      (isRGSWCt_rgswEncrypt 6 s _ monoA0 monoA1 e0 e1) he0 he1 packed f_pack 0
      (by simp only [packed, rlwePhase, map_zero, add_zero, add_sub_cancel_left]; rfl)
      (fun _ => by simp)
    exact fun i => ⟨by simpa only [mul_zero, zero_add] using hph i, fun j =>
      (abs_rgswExternalProduct_noise_le 6 3 64 1 (by decide) packed e0 e1 he0 he1 j).trans
        (by decide)⟩
  have hkb : IsInspiRINGKeyBundle (m := 2) (q := 65537) (ℓ := 3) 6 s kb e5 eNeg := by
    constructor <;> (intro _; simp only [kb, rlwePhase]; rw [add_assoc, add_sub_cancel_left])
  have hmax : prm.maxHeight = 3 := by change Finset.univ.sup (![2, 3] : Fin 2 → ℕ) = 3; decide
  exact reinspire2D_cmuxTree_correct prm hval 1 1 1 1 1 s_int hs kb e5 eNeg hkb
    (fun _ i => by fin_cases i <;> decide) (fun _ i => by fin_cases i <;> decide) D2 a
    (fun _ _ => 1) (fun _ _ => by decide) idx r2Star sel (fun _ => e0) (fun _ => e1) hsel
    (fun _ => he0) (fun _ => he1) (by
      rw [hmax]; dsimp only [prm, reinspireWitnessParams, ReInsPIReParams.d]
      rw [show asymModSwitchNoiseBound 65537 4096 1024 (2 ^ 2) 1 = 64 by decide,
        show inspiringPackNoiseBound 2 3 (2 ^ 6) 1 = 9216 by decide]; decide)

/-- Concrete `vReinsPIRe` parameters (`p = 7, κ = 2, N = 4, W = 3, d = 4, q = 65541`). -/
@[expose] def vReinsPIReWitnessParams : ReInsPIReParams where
  m := 2; q := 65541; p := 7; bDec := 2; ℓ := 10
  qA := 8192; qB := 4096; qReq := 65541; P := 3; N := fun _ => 4; W := 3

/-- Witness 2 (`p = 7, κ = 2, N = 4, W = 3`): verifies exact `vReinsPIRe_complete` over
ReInsPIRe (`27552 < 65541`) AND `vReinsPIRe_statistical_soundness_le` (`≤ 1 / 49`). -/
theorem witness_vreinspire_p7_k2 (a : (c : Fin 3) → Fin 4 → Fin 4 → ZMod 65541)
    (ksk5A kskNegA : Fin 10 → Negacyclic (ZMod 65541) 4)
    (y' : Fin 3 → ZMod 7) (z' : Fin 2 → Fin 3 → ZMod 7) :
    let prm := vReinsPIReWitnessParams; let : Fact (Nat.Prime 7) := ⟨by decide⟩
    let D : Matrix (Fin 4) (Fin 3) (ZMod 7) := !![1, 2, 3; 4, 5, 6; 2, 0, 4; 3, 6, 1]
    let M : Matrix (Fin 2) (Fin 4) (ZMod 7) := !![2, 1, 5, 3; 6, 4, 0, 2]
    let γ : Fin 2 → ZMod 7 := ![3, 5]; let iStar : Fin 4 := ⟨2, by decide⟩
    let s_int : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
    let s : Negacyclic (ZMod 65541) 4 := castPoly s_int
    let e5 : Fin 10 → Negacyclic ℤ 4 := fun _ => Negacyclic.ofCoeffs ![1, 0, -1, 0]
    let eNeg : Fin 10 → Negacyclic ℤ 4 := fun _ => Negacyclic.ofCoeffs ![0, 1, 0, -1]
    let kb : InspiRINGKeyBundle 4 65541 10 :=
      { ksk5 := fun j => (ksk5A j, ksk5A j * s + (2 ^ (j.val * 2) : ZMod 65541) •
          galoisAutomorph (two_pow_ne_zero 2) 5 odd_five s + castPoly (e5 j))
        kskNeg := fun j => (kskNegA j, kskNegA j * s + (2 ^ (j.val * 2) : ZMod 65541) •
          galoisAutomorph (two_pow_ne_zero 2) (2 * 2 ^ 2 - 1) (odd_two_mul_two_pow_sub_one 2) s +
            castPoly (eNeg j)) }
    let H := vReinsPIReDigest M D
    let qry := vReinsPIReQuery prm rfl (fun _ => rfl) s kb a (fun _ _ => 1) M γ iStar
    let ans := vReinsPIReAnswer prm (fun _ => rfl) rfl D a qry
    let yz := vReinsPIReDecode prm rfl rfl s ans
    (yz.1 = D iStar ∧ (∀ c : Fin 2, yz.2 c = H c + γ c • D iStar) ∧
      vReinsPIReVerify H γ yz.1 yz.2 = true) ∧
    (y' ≠ D iStar → ((PMF.uniformOfFintype (Matrix (Fin 2) (Fin 4) (ZMod 7) ×
      (Fin 2 → ZMod 7))).toOuterMeasure
        {mg | vReinsPIReVerify (vReinsPIReDigest mg.1 D) mg.2 y' z' = true}).toReal ≤ 1 / 49) := by
  extract_lets prm instP D M γ iStar s_int s e5 eNeg kb H qry ans yz
  have hval : prm.Valid := ⟨by decide, ⟨32770, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩
  have hkb : IsInspiRINGKeyBundle (m := 2) (q := 65541) (ℓ := 10) 2 s kb e5 eNeg := by
    constructor <;> (intro _; simp only [kb, rlwePhase]; rw [add_assoc, add_sub_cancel_left])
  have hmax : prm.maxHeight = 4 := by
    change Finset.univ.sup (fun _ : Fin 3 => 4) = 4; decide
  refine ⟨?_, fun hne => (vReinsPIRe_statistical_soundness_le D iStar y' z' hne).trans_eq
    (by norm_num)⟩
  exact vReinsPIRe_complete prm hval rfl (fun _ => rfl) rfl 1 1 1 s_int
    (fun i => by fin_cases i <;> decide) kb e5 eNeg hkb (fun _ i => by fin_cases i <;> decide)
    (fun _ i => by fin_cases i <;> decide) D a (fun _ _ => 1) (fun _ _ => by decide) M γ iStar
    (by rw [hmax]; dsimp only [prm, vReinsPIReWitnessParams, ReInsPIReParams.d]
        rw [show asymModSwitchNoiseBound 65541 8192 4096 (2 ^ 2) 1 = 24 by decide,
          show inspiringPackNoiseBound 2 10 (2 ^ 2) 1 = 1920 by decide]; decide)

end PaperLib.InformationTheory.Cryptography.ComputationalPIR
