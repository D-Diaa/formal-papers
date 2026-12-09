module

public import CslibFrontier.Crypto.Computational.LWE.Module
public import CslibFrontier.Crypto.Computational.SIS.Polynomial
public import CslibFrontier.Foundations.Algebra.Negacyclic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.ZMod.ValMinAbs
public import PaperLib.InformationTheory.Cryptography.RingLWE.AutomorphismKeySwitch

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CKKS '17 Approximate Arithmetic Homomorphic Encryption

Formalizes the Cheon–Kim–Kim–Song (CKKS '17 / HEAAN) approximate arithmetic Ring-LWE homomorphic
encryption scheme over `R_q = ℤ_q[X] / (X^d + 1)` built on `AutomorphismKeySwitch`:

1. **CKKS Slot-Ordered Canonical Embedding** (`ckksRoot`, `canonicalEmbed`, `canonicalEmbedReal`,
   `canonicalEmbedRealEquiv`, `canonicalEmbed_automorph_five`,
   `canonicalEmbed_automorph_neg_one`, `ckks_parseval`, `abs_coeffs_le_of_canonicalEmbed`):
   for `d = 2^m` (`m ≥ 2`), slot-ordered primitive `2d`-th roots `ζ_j = exp(iπ · 5^j / d)` yield a
   ring homomorphism `Negacyclic ℂ d →+* (Fin (d / 2) → ℂ)` restricting to an `ℝ`-linear
   equivalence `Negacyclic ℝ d ≃ₗ[ℝ] (Fin (d / 2) → ℂ)` under which `τ_5` performs cyclic slot
   rotation, `τ_{2d - 1}` performs slotwise complex conjugation, and Parseval's scaling isometry
   bounds coefficient norms by canonical-embedding norms (`‖p‖_∞ ≤ ‖σ(p)‖_∞`).
2. **Approximate Encoding & Decoding** (`ckksEncode`, `ckksDecode`, `ckksDecode_encode_error_le`):
   encoding via `(canonicalEmbedRealEquiv hm).symm`, scaling by `Δ > 0`, and coefficientwise
   rounding achieves `‖ckksDecode Δ (ckksEncode Δ z) j - z j‖ ≤ d / (2 * Δ)`.
3. **Homomorphic Operations, Rescaling, and Rotation** (`ckksEncrypt`, `ckksDecrypt`, `ckksAdd`,
   `ckksMulRelin`, `ckksRescale`, `ckksRotate`, `ckksRescale_phase_error_le`,
   `ckksMulRelin_error_le`, `ckksRotate_phase_and_error_le`): exact phase identities and
   canonical-embedding error bounds built on `M6`'s `rlweKeySwitch` and `rlweAutomorphKS`.
4. **End-to-End Leveled Approximate Evaluation** (`CKKSLeveledParams`, `CKKSCircuit`,
   `ckksDecrypt_approx_error_le`, `ckks_approx_eval_error_le`): structural error propagation across
   addition, multiplication + relinearization + rescaling, and cyclic rotation under an explicit
   non-wrap guard.
5. **IND-CPA Security from Rank-1 `ModuleLWE`** (`ckksCiphertextLaw`,
   `ckksCiphertextLaw_eq_moduleLWE_map`, `ckks_indcpa_advantage_le`): concrete two-message IND-CPA
   advantage reduction to rank-1 `ModuleLWE.advantage` for arbitrary moduli and secret/error laws.
6. **Non-Vacuity Witness** (`witness_ckks_d4`): `d = 4` (`2` slots), exercising cyclic slot swap
   under `τ_5`, `ckksDecode_encode_error_le`, and end-to-end `add + mul + relin + rescale`.

## References
* J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*, ASIACRYPT 2017, LNCS 10624, pp. 409–437 (doi:10.1007/978-3-319-70694-8_15).
* V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*, EUROCRYPT 2010, LNCS 6110, pp. 1–23 (doi:10.1007/978-3-642-13190-5_1).
* C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog Overhead*,
  EUROCRYPT 2012, LNCS 7237, pp. 465–482 (doi:10.1007/978-3-642-29011-4_28).
-/

public section

namespace PaperLib.InformationTheory.Cryptography.RingLWE

open Cslib Cslib.Crypto Probability
open scoped NNReal

/-! ## Section 1: CKKS Slot-Ordered Roots, Canonical Embedding, and Parseval Isometry -/

/-- For `m ≥ 2`, the slot count `2 ^ m / 2` is positive. -/
theorem ckksHalfDim_pos {m : ℕ} (hm : 2 ≤ m) : 0 < 2 ^ m / 2 := by
  have : 4 ≤ 2 ^ m := (by norm_num : 4 = 2 ^ 2).trans_le (Nat.pow_le_pow_right (by decide) hm)
  omega
/-- For `m ≥ 2`, `2 * (2 ^ m / 2) = 2 ^ m`. -/
theorem two_mul_ckksHalfDim {m : ℕ} (hm : 2 ≤ m) : 2 * (2 ^ m / 2) = 2 ^ m := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [pow_succ', Nat.mul_div_right _ (by decide)]
/-- `5` is odd. -/
theorem ckksOddFive : Odd 5 := ⟨2, rfl⟩
/-- `2 * d - 1` is odd whenever `d ≠ 0`. -/
theorem odd_two_mul_sub_one {d : ℕ} (hd : d ≠ 0) : Odd (2 * d - 1) := ⟨d - 1, by omega⟩

/-- The `j`-th CKKS slot-ordered primitive `2d`-th root of unity
`ζ_j = exp(i * π * 5^j / d)`. -/
@[expose] noncomputable def ckksRoot (d : ℕ) (j : Fin (d / 2)) : ℂ :=
  Complex.exp (Complex.I * Real.pi * ((5 ^ (j : ℕ) : ℕ) : ℂ) / d)
private lemma ckksRoot_eq_exp_real_mul_I (d : ℕ) (j : Fin (d / 2)) :
    ckksRoot d j =
      Complex.exp ((((Real.pi * ((5 ^ (j : ℕ) : ℕ) : ℝ) / (d : ℝ)) : ℝ) : ℂ) * Complex.I) := by
  unfold ckksRoot; congr 1; push_cast; ring
/-- Every CKKS root lies on the complex unit circle: `‖ckksRoot d j‖ = 1`. -/
@[simp] theorem norm_ckksRoot (d : ℕ) (j : Fin (d / 2)) : ‖ckksRoot d j‖ = 1 := by
  rw [ckksRoot_eq_exp_real_mul_I]; exact Complex.norm_exp_ofReal_mul_I _
/-- Every CKKS root satisfies `ζ_j ^ d = -1` for `d ≠ 0` (since `5^j` is odd). -/
theorem ckksRoot_pow_d {d : ℕ} (hd : d ≠ 0) (j : Fin (d / 2)) : (ckksRoot d j) ^ d = -1 := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [ckksRoot, ← Complex.exp_nat_mul,
    show (d : ℂ) * (Complex.I * Real.pi * ((5 ^ (j : ℕ) : ℕ) : ℂ) / d) =
      ((5 ^ (j : ℕ) : ℕ) : ℂ) * (Real.pi * Complex.I) by field_simp [hdC],
    Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  exact (Odd.pow ckksOddFive).neg_one_pow
/-- Every CKKS root satisfies `ζ_j ^ (2 * d) = 1` for `d ≠ 0`. -/
theorem ckksRoot_pow_two_mul_d {d : ℕ} (hd : d ≠ 0) (j : Fin (d / 2)) :
    (ckksRoot d j) ^ (2 * d) = 1 := by rw [mul_comm, pow_mul, ckksRoot_pow_d hd]; norm_num
/-- Complex conjugation sends `ckksRoot d j` to `exp(-i * π * 5^j / d)`. -/
theorem star_ckksRoot_eq_exp (d : ℕ) (j : Fin (d / 2)) :
    star (ckksRoot d j) =
      Complex.exp (-(Complex.I * Real.pi * ((5 ^ (j : ℕ) : ℕ) : ℂ) / d)) := by
  rw [ckksRoot_eq_exp_real_mul_I, Complex.star_def, ← Complex.exp_conj]
  congr 1; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]; push_cast; ring
/-- Complex conjugation acts as `(2 * d - 1)`-th powering on `ckksRoot d j` for `d ≠ 0`. -/
theorem star_ckksRoot_eq_pow {d : ℕ} (hd : d ≠ 0) (j : Fin (d / 2)) :
    star (ckksRoot d j) = (ckksRoot d j) ^ (2 * d - 1) := by
  have hmul : ckksRoot d j * (ckksRoot d j) ^ (2 * d - 1) = 1 := by
    rw [← pow_succ', show 2 * d - 1 + 1 = 2 * d by omega, ckksRoot_pow_two_mul_d hd]
  have hmul' : ckksRoot d j * star (ckksRoot d j) = 1 := by
    rw [star_ckksRoot_eq_exp, ckksRoot, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) (hmul'.trans hmul.symm)

private lemma ckks_exp_eq_of_int_modEq {d : ℕ} {a b : ℤ} (hd : d ≠ 0)
    (hmod : (a : ZMod (2 * d)) = (b : ZMod (2 * d))) :
    Complex.exp (Complex.I * Real.pi * (a : ℂ) / d) =
      Complex.exp (Complex.I * Real.pi * (b : ℂ) / d) := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  obtain ⟨k, hk⟩ : ((2 * d : ℕ) : ℤ) ∣ a - b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hmod, sub_self]
  have hkC : (a : ℂ) - (b : ℂ) = (2 * (d : ℂ)) * (k : ℂ) := by
    have hk' : ((a - b : ℤ) : ℂ) = (((2 * d : ℕ) : ℤ) * k : ℂ) := by exact_mod_cast hk
    push_cast at hk'; exact hk'
  have hdiff : Complex.I * Real.pi * (a : ℂ) / d =
      Complex.I * Real.pi * (b : ℂ) / d + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    have hsub : Complex.I * Real.pi * (a : ℂ) / d - Complex.I * Real.pi * (b : ℂ) / d =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by
      calc _ = Complex.I * Real.pi * ((a : ℂ) - (b : ℂ)) / d := by ring
        _ = Complex.I * Real.pi * (2 * (d : ℂ) * (k : ℂ)) / d := by rw [hkC]
        _ = (k : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hdC]
    linear_combination hsub
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]

private lemma zmod_five_pow_halfDim_eq_one {m : ℕ} (hm : 2 ≤ m) :
    (5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2) = 1 := by
  have hpow : 2 * 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ']
  have hhalf : 2 ^ m / 2 = 2 ^ (m + 1 - 2) := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [pow_succ', Nat.mul_div_right _ (by decide), show m' + 1 + 1 - 2 = m' by omega]
  have hu : (ZMod.unitFive (n := m + 1)) ^ (2 ^ m / 2) = 1 := by
    rw [← show orderOf (ZMod.unitFive (n := m + 1)) = 2 ^ m / 2 by
      rw [ZMod.orderOf_unitFive, hhalf], pow_orderOf_eq_one]
  have h5 : (5 : ZMod (2 ^ (m + 1))) ^ (2 ^ m / 2) = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one, ZMod.coe_unitFive] using
      congrArg (fun u : (ZMod (2 ^ (m + 1)))ˣ => (u : ZMod (2 ^ (m + 1)))) hu
  simpa only [map_pow, map_ofNat, map_one] using congrArg (ZMod.ringEquivCongr hpow.symm) h5

/-- Raising `ckksRoot (2 ^ m) j` to the `5 ^ r`-th power advances the slot index by `r`
modulo `2 ^ m / 2`. -/
theorem ckksRoot_pow_five_pow {m : ℕ} (hm : 2 ≤ m) (r : ℕ) (j : Fin (2 ^ m / 2)) :
    (ckksRoot (2 ^ m) j) ^ (5 ^ r) =
      ckksRoot (2 ^ m) ⟨(j.val + r) % (2 ^ m / 2), Nat.mod_lt _ (ckksHalfDim_pos hm)⟩ := by
  unfold ckksRoot; rw [← Complex.exp_nat_mul]
  rw [show ((5 ^ r : ℕ) : ℂ) * (Complex.I * Real.pi * ((5 ^ j.val : ℕ) : ℂ) / (2 ^ m : ℕ)) =
    Complex.I * Real.pi * (((5 ^ (j.val + r) : ℕ) : ℤ) : ℂ) / (2 ^ m : ℕ) by
      rw [pow_add]; push_cast; ring,
    show Complex.exp (Complex.I * Real.pi * ((5 ^ ((j.val + r) % (2 ^ m / 2)) : ℕ) : ℂ) /
      (2 ^ m : ℕ)) = Complex.exp (Complex.I * Real.pi *
        (((5 ^ ((j.val + r) % (2 ^ m / 2)) : ℕ) : ℤ) : ℂ) / (2 ^ m : ℕ)) by push_cast; rfl]
  apply ckks_exp_eq_of_int_modEq (two_pow_ne_zero m)
  conv_lhs => rw [← Nat.div_add_mod (j.val + r) (2 ^ m / 2)]
  push_cast [pow_add, pow_mul]; rw [zmod_five_pow_halfDim_eq_one hm, one_pow, one_mul]

/-- Raising `ckksRoot (2 ^ m) j` to the 5th power cyclically advances the slot index by 1. -/
theorem ckksRoot_pow_five {m : ℕ} (hm : 2 ≤ m) (j : Fin (2 ^ m / 2)) :
    (ckksRoot (2 ^ m) j) ^ 5 =
      ckksRoot (2 ^ m) ⟨(j.val + 1) % (2 ^ m / 2), Nat.mod_lt _ (ckksHalfDim_pos hm)⟩ := by
  simpa only [pow_one] using ckksRoot_pow_five_pow hm 1 j

private noncomputable def ckksRootLift {d : ℕ} (hd : d ≠ 0) (j : Fin (d / 2)) :
    AdjoinRoot ((Polynomial.X : Polynomial ℂ) ^ d + 1) →+* ℂ :=
  AdjoinRoot.lift (RingHom.id ℂ) (ckksRoot d j) (by
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one,
      ckksRoot_pow_d hd, neg_add_cancel])

private lemma ckksRootLift_negacyclicEquiv {d : ℕ} (hd : d ≠ 0) (j : Fin (d / 2))
    (p : Negacyclic ℂ d) :
    ckksRootLift hd j (Cslib.Crypto.negacyclicEquiv hd p) =
      ∑ k : Fin d, p.coeffs k * (ckksRoot d j) ^ (k : ℕ) := by
  rw [Cslib.Crypto.negacyclicEquiv_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [ckksRootLift, map_mul, map_pow, AdjoinRoot.lift_root]
  congr 1; exact AdjoinRoot.lift_of _

/-- **CKKS slot-ordered canonical embedding**: evaluates `p ∈ Negacyclic ℂ d` at the `d / 2`
slot-ordered primitive `2d`-th roots `ckksRoot d j`. Proved a ring homomorphism via
`Cslib.Crypto.negacyclicEquiv` and `(ckksRoot d j) ^ d = -1`. -/
@[expose] noncomputable def canonicalEmbed (d : ℕ) (hd : d ≠ 0) :
    Negacyclic ℂ d →+* (Fin (d / 2) → ℂ) where
  toFun p j := ∑ k : Fin d, p.coeffs k * (ckksRoot d j) ^ (k : ℕ)
  map_one' := by funext j; rw [← ckksRootLift_negacyclicEquiv hd j, map_one, map_one, Pi.one_apply]
  map_mul' p q := by
    funext j; simp only [Pi.mul_apply, ← ckksRootLift_negacyclicEquiv hd j, map_mul]
  map_zero' := by funext j; simp
  map_add' p q := by
    funext j; simp only [Negacyclic.coeffs_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]

@[simp] theorem canonicalEmbed_apply (d : ℕ) (hd : d ≠ 0) (p : Negacyclic ℂ d)
    (j : Fin (d / 2)) :
    canonicalEmbed d hd p j = ∑ k : Fin d, p.coeffs k * (ckksRoot d j) ^ (k : ℕ) := rfl
theorem canonicalEmbed_smul (d : ℕ) (hd : d ≠ 0) (c : ℂ) (p : Negacyclic ℂ d) :
    canonicalEmbed d hd (c • p) = c • canonicalEmbed d hd p := by
  funext j
  simp only [canonicalEmbed_apply, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul,
    mul_assoc, Finset.mul_sum]
/-- `canonicalEmbed` evaluates the monomial `X^e mod (X^d + 1)` to `(ckksRoot d j) ^ e`. -/
theorem canonicalEmbed_negacyclicMonomial (d : ℕ) (hd : d ≠ 0) (e : ℕ) (j : Fin (d / 2)) :
    canonicalEmbed d hd (negacyclicMonomial hd e) j = (ckksRoot d j) ^ e := by
  have h1 : 1 < d := by have := j.isLt; omega
  have hX : canonicalEmbed d hd (negacyclicX hd) j = ckksRoot d j := by
    rw [canonicalEmbed_apply, Finset.sum_eq_single ⟨1, h1⟩]
    · simp [negacyclicX, coeffs_negacyclicMonomial, Nat.mod_eq_of_lt h1, Nat.div_eq_of_lt h1]
    · intro k _ hk
      have hne : 1 % d ≠ k.val := by rw [Nat.mod_eq_of_lt h1]; exact fun h => hk (Fin.ext h.symm)
      simp [negacyclicX, coeffs_negacyclicMonomial, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [negacyclicMonomial_eq_pow, map_pow, Pi.pow_apply, hX]
/-- General Galois automorphism action on `canonicalEmbed`: `σ(τ_k(p)) j` evaluates `p` at
`(ckksRoot d j) ^ k`. -/
theorem canonicalEmbed_galoisAutomorph (d : ℕ) (hd : d ≠ 0) (k : ℕ) (hk : Odd k)
    (p : Negacyclic ℂ d) (j : Fin (d / 2)) :
    canonicalEmbed d hd (galoisAutomorph hd k hk p) j =
      ∑ i : Fin d, p.coeffs i * ((ckksRoot d j) ^ k) ^ (i : ℕ) := by
  rw [galoisAutomorph_apply, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [canonicalEmbed_smul, Pi.smul_apply, smul_eq_mul, canonicalEmbed_negacyclicMonomial,
    mul_comm i.val k, pow_mul]
/-- **Cyclic slot rotation (`τ_5`)**: under `canonicalEmbed`, the Galois automorphism `τ_5`
cyclically rotates the `d / 2` slots by 1 (`j ↦ (j + 1) % (d / 2)`). -/
theorem canonicalEmbed_automorph_five {m : ℕ} (hm : 2 ≤ m) (p : Negacyclic ℂ (2 ^ m))
    (j : Fin (2 ^ m / 2)) :
    canonicalEmbed (2 ^ m) (two_pow_ne_zero m)
        (galoisAutomorph (two_pow_ne_zero m) 5 ckksOddFive p) j =
      canonicalEmbed (2 ^ m) (two_pow_ne_zero m) p
        ⟨(j.val + 1) % (2 ^ m / 2), Nat.mod_lt _ (ckksHalfDim_pos hm)⟩ := by
  rw [canonicalEmbed_galoisAutomorph, canonicalEmbed_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [ckksRoot_pow_five hm]
/-- **Iterated cyclic slot rotation (`τ_{5^r}`)**: `τ_{5^r}` rotates the `d / 2` slots by `r`
modulo `d / 2`. -/
theorem canonicalEmbed_automorph_five_pow {m : ℕ} (hm : 2 ≤ m) (r : ℕ)
    (p : Negacyclic ℂ (2 ^ m)) (j : Fin (2 ^ m / 2)) :
    canonicalEmbed (2 ^ m) (two_pow_ne_zero m)
        (galoisAutomorph (two_pow_ne_zero m) (5 ^ r) (Odd.pow ckksOddFive) p) j =
      canonicalEmbed (2 ^ m) (two_pow_ne_zero m) p
        ⟨(j.val + r) % (2 ^ m / 2), Nat.mod_lt _ (ckksHalfDim_pos hm)⟩ := by
  rw [canonicalEmbed_galoisAutomorph, canonicalEmbed_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [ckksRoot_pow_five_pow hm]
/-- `Fin`-addition form of `canonicalEmbed_automorph_five_pow`, matching diagonal matrix-vector
products (`j + k`) in CKKS bootstrapping (`CoeffToSlot` / `SlotToCoeff`). -/
theorem canonicalEmbed_automorph_five_pow_add {m : ℕ} (hm : 2 ≤ m)
    (p : Negacyclic ℂ (2 ^ m)) (j k : Fin (2 ^ m / 2)) :
    canonicalEmbed (2 ^ m) (two_pow_ne_zero m)
        (galoisAutomorph (two_pow_ne_zero m) (5 ^ k.val) (Odd.pow ckksOddFive) p) j =
      canonicalEmbed (2 ^ m) (two_pow_ne_zero m) p (j + k) := by
  simpa only [Fin.add_def] using canonicalEmbed_automorph_five_pow hm k.val p j
/-- **Slotwise complex conjugation (`τ_{2d - 1}`)**: on real polynomials `p : Negacyclic ℝ d`,
the Galois automorphism `τ_{2d - 1}` conjugates every canonical-embedding slot. -/
theorem canonicalEmbed_automorph_neg_one (d : ℕ) (hd : d ≠ 0) (p : Negacyclic ℝ d)
    (j : Fin (d / 2)) :
    canonicalEmbed d hd
        (mapPoly Complex.ofRealHom (galoisAutomorph hd (2 * d - 1) (odd_two_mul_sub_one hd) p)) j =
      star (canonicalEmbed d hd (mapPoly Complex.ofRealHom p) j) := by
  rw [mapPoly_galoisAutomorph, canonicalEmbed_galoisAutomorph, canonicalEmbed_apply,
    Complex.star_def, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [coeffs_mapPoly, Complex.ofRealHom_eq_coe, map_mul, map_pow, Complex.conj_ofReal,
    ← Complex.star_def, ← star_ckksRoot_eq_pow hd]
/-- `ℓ₁`-norm bound on `canonicalEmbed`: `‖σ(p) j‖ ≤ ∑ k, ‖p.coeffs k‖`. -/
theorem norm_canonicalEmbed_le_sum (d : ℕ) (hd : d ≠ 0) (p : Negacyclic ℂ d) (j : Fin (d / 2)) :
    ‖canonicalEmbed d hd p j‖ ≤ ∑ k : Fin d, ‖p.coeffs k‖ := by
  rw [canonicalEmbed_apply]
  calc _ ≤ ∑ k : Fin d, ‖p.coeffs k * (ckksRoot d j) ^ (k : ℕ)‖ := norm_sum_le _ _
    _ = ∑ k : Fin d, ‖p.coeffs k‖ := Finset.sum_congr rfl fun k _ => by
          rw [norm_mul, norm_pow, norm_ckksRoot, one_pow, mul_one]
/-- `ℓ_∞`-to-canonical-embedding bound: if `∀ k, ‖p.coeffs k‖ ≤ B`, then `‖σ(p) j‖ ≤ d * B`. -/
theorem norm_canonicalEmbed_le (d : ℕ) (hd : d ≠ 0) (p : Negacyclic ℂ d) {B : ℝ}
    (hp : ∀ k : Fin d, ‖p.coeffs k‖ ≤ B) (j : Fin (d / 2)) :
    ‖canonicalEmbed d hd p j‖ ≤ (d : ℝ) * B := by
  calc _ ≤ ∑ k : Fin d, ‖p.coeffs k‖ := norm_canonicalEmbed_le_sum d hd p j
    _ ≤ ∑ _k : Fin d, B := Finset.sum_le_sum fun k _ => hp k
    _ = (d : ℝ) * B := by simp

/-- The `ℝ`-linear restriction of `canonicalEmbed` to real polynomials `Negacyclic ℝ d`. -/
@[expose] noncomputable def canonicalEmbedReal (d : ℕ) (hd : d ≠ 0) :
    Negacyclic ℝ d →ₗ[ℝ] (Fin (d / 2) → ℂ) where
  toFun p := canonicalEmbed d hd (mapPoly Complex.ofRealHom p)
  map_add' p q := by rw [map_add, map_add]
  map_smul' r p := by
    rw [mapPoly_smul, Complex.ofRealHom_eq_coe, canonicalEmbed_smul]
    funext j; simp [Complex.real_smul]

@[simp] theorem canonicalEmbedReal_apply (d : ℕ) (hd : d ≠ 0) (p : Negacyclic ℝ d)
    (j : Fin (d / 2)) :
    canonicalEmbedReal d hd p j = canonicalEmbed d hd (mapPoly Complex.ofRealHom p) j := rfl

private lemma ckks_allRoots_injective {m : ℕ} (hm : 2 ≤ m) :
    Function.Injective (fun p : Fin (2 ^ m / 2) × Fin 2 =>
      if p.2.val = 0 then ckksRoot (2 ^ m) p.1 else star (ckksRoot (2 ^ m) p.1)) := by
  have hdC : ((2 ^ m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (two_pow_ne_zero m)
  let sf : Fin (2 ^ m / 2) × Fin 2 → ℤ := fun p => (5 : ℤ) ^ p.1.val * (-1 : ℤ) ^ p.2.val
  have hrep : ∀ p : Fin (2 ^ m / 2) × Fin 2,
      (if p.2.val = 0 then ckksRoot (2 ^ m) p.1 else star (ckksRoot (2 ^ m) p.1)) =
        Complex.exp (Complex.I * Real.pi * (sf p : ℂ) / (2 ^ m : ℕ)) := fun ⟨e, s⟩ => by
    fin_cases s
    · simp only [Fin.zero_eta, Fin.val_zero, ↓reduceIte, ckksRoot, sf, pow_zero, mul_one,
        Int.cast_pow, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
    · simp only [Fin.mk_one, Fin.val_one, one_ne_zero, ↓reduceIte, star_ckksRoot_eq_exp, sf,
        pow_one, mul_neg_one, Int.cast_neg, Int.cast_pow, Int.cast_ofNat, Nat.cast_pow,
        Nat.cast_ofNat]
      congr 1; ring
  intro p₁ p₂ heq
  dsimp only at heq; rw [hrep p₁, hrep p₂] at heq
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmul := congrArg (fun z : ℂ => z * ((2 ^ m : ℕ) : ℂ) / (Complex.I * Real.pi)) hk
  rw [show Complex.I * Real.pi * (sf p₁ : ℂ) / (2 ^ m : ℕ) * (2 ^ m : ℕ) /
      (Complex.I * Real.pi) = (sf p₁ : ℂ) by field_simp [hdC, Complex.I_ne_zero, hpi],
    show (Complex.I * Real.pi * (sf p₂ : ℂ) / (2 ^ m : ℕ) + (k : ℂ) * (2 * Real.pi * Complex.I)) *
      (2 ^ m : ℕ) / (Complex.I * Real.pi) = (sf p₂ : ℂ) + (2 * ((2 ^ m : ℕ) : ℂ)) * (k : ℂ) by
      field_simp [hdC, Complex.I_ne_zero, hpi]] at hmul
  have hint : sf p₁ - sf p₂ = ((2 * 2 ^ m : ℕ) : ℤ) * k := by
    have hdiff : ((sf p₁ : ℂ) - (sf p₂ : ℂ)) = ((2 * 2 ^ m : ℕ) : ℂ) * (k : ℂ) := by
      push_cast at hmul ⊢; linear_combination hmul
    exact_mod_cast hdiff
  have hzmod : (sf p₁ : ZMod (2 * 2 ^ m)) = (sf p₂ : ZMod (2 * 2 ^ m)) := by
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨k, hint⟩
  exact (zmodTwoMulPowUnitsEquiv hm).injective (Units.ext (by
    rw [coe_zmodTwoMulPowUnitsEquiv, coe_zmodTwoMulPowUnitsEquiv]
    simpa only [sf, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_neg, Int.cast_one] using
      hzmod))

/-- The `d / 2` CKKS roots `ckksRoot (2 ^ m) j` are pairwise distinct for `m ≥ 2`. -/
theorem ckksRoot_injective {m : ℕ} (hm : 2 ≤ m) :
    Function.Injective (ckksRoot (2 ^ m)) := fun j₁ j₂ h =>
  congrArg Prod.fst (ckks_allRoots_injective hm (a₁ := (j₁, 0)) (a₂ := (j₂, 0)) (by simpa using h))

/-- No CKKS root equals the complex conjugate of another CKKS root (reflecting `5^j ≡ 1 (mod 4)`
versus `-5^{j'} ≡ 3 (mod 4)`). -/
theorem ckksRoot_ne_star {m : ℕ} (hm : 2 ≤ m) (j₁ j₂ : Fin (2 ^ m / 2)) :
    ckksRoot (2 ^ m) j₁ ≠ star (ckksRoot (2 ^ m) j₂) := fun h =>
  absurd (show (0 : Fin 2) = 1 from congrArg Prod.snd
    (ckks_allRoots_injective hm (a₁ := (j₁, 0)) (a₂ := (j₂, 1)) (by simpa using h))) (by decide)

private lemma ckks_odd_root_orthog {d : ℕ} (hd : d ≠ 0) (k₁ k₂ : Fin d) :
    (∑ r : Fin d,
      (Complex.exp (Complex.I * Real.pi * ((2 * r.val + 1 : ℕ) : ℂ) / d)) ^ k₁.val *
      star ((Complex.exp (Complex.I * Real.pi * ((2 * r.val + 1 : ℕ) : ℂ) / d)) ^ k₂.val)) =
      if k₁ = k₂ then (d : ℂ) else 0 := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  let diff : ℤ := (k₁.val : ℤ) - (k₂.val : ℤ)
  let α : ℂ := Complex.exp (Complex.I * Real.pi * (diff : ℂ) / d)
  let ζ : ℂ := Complex.exp (2 * Complex.I * Real.pi * (diff : ℂ) / d)
  have hterm : ∀ r : Fin d,
      (Complex.exp (Complex.I * Real.pi * ((2 * r.val + 1 : ℕ) : ℂ) / d)) ^ k₁.val *
      star ((Complex.exp (Complex.I * Real.pi * ((2 * r.val + 1 : ℕ) : ℂ) / d)) ^ k₂.val) =
      α * ζ ^ r.val := fun r => by
    have hconj : star (Complex.exp (Complex.I * Real.pi * ((2 * r.val + 1 : ℕ) : ℂ) / d)) =
        Complex.exp (-(Complex.I * Real.pi * ((2 * r.val + 1 : ℕ) : ℂ) / d)) := by
      rw [show Complex.I * Real.pi * ((2 * r.val + 1 : ℕ) : ℂ) / d =
        (((Real.pi * ((2 * r.val + 1 : ℕ) : ℝ) / (d : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.star_def, ← Complex.exp_conj]
      congr 1; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    rw [star_pow, hconj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; simp only [diff, Int.cast_sub, Int.cast_natCast]; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum]
  split_ifs with heq
  · subst heq; simp [α, ζ, diff]
  · have hζ_ne : ζ ≠ 1 := by
      intro h1; obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hmul := congrArg (fun z : ℂ => z * (d : ℂ) / (2 * Real.pi * Complex.I)) hn
      rw [show 2 * Complex.I * Real.pi * (diff : ℂ) / d * d / (2 * Real.pi * Complex.I) =
          (diff : ℂ) by field_simp [hdC, hpi, Complex.I_ne_zero],
        show (n : ℂ) * (2 * Real.pi * Complex.I) * d / (2 * Real.pi * Complex.I) =
          (n : ℂ) * (d : ℂ) by field_simp [hpi, Complex.I_ne_zero]] at hmul
      have hint : diff = n * (d : ℤ) := by exact_mod_cast hmul
      have hne_val : k₁.val ≠ k₂.val := fun h => heq (Fin.ext h)
      have hlt1 := k₁.isLt; have hlt2 := k₂.isLt; have hn0 : n = 0 := by nlinarith
      simp only [diff, hn0, zero_mul] at hint; omega
    have hζ_pow : ζ ^ d = 1 := by
      rw [← Complex.exp_nat_mul,
        show (d : ℂ) * (2 * Complex.I * Real.pi * (diff : ℂ) / d) =
          (diff : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hdC],
        Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    rw [Fin.sum_univ_eq_sum_range (fun n => ζ ^ n), geom_sum_eq hζ_ne, hζ_pow, sub_self,
      zero_div, mul_zero]

/-- **CKKS Parseval / scaling isometry identity**: for `d = 2 ^ m` (`m ≥ 2`) and any real
polynomial `p : Negacyclic ℝ d`, `d * ∑ k, (p.coeffs k)^2 = 2 * ∑ j, ‖σ(p) j‖^2`. -/
theorem ckks_parseval {m : ℕ} (hm : 2 ≤ m) (p : Negacyclic ℝ (2 ^ m)) :
    ((2 ^ m : ℕ) : ℝ) * ∑ k : Fin (2 ^ m), (p.coeffs k) ^ 2 =
      2 * ∑ j : Fin (2 ^ m / 2),
        ‖canonicalEmbedReal (2 ^ m) (two_pow_ne_zero m) p j‖ ^ 2 := by
  have hd := two_pow_ne_zero m; have : NeZero (2 * 2 ^ m) := ⟨by positivity⟩
  let toUnit : Fin (2 ^ m) → (ZMod (2 * 2 ^ m))ˣ := fun j =>
    ZMod.unitOfCoprime (2 * j.val + 1) (by
      rw [show 2 * 2 ^ m = 2 ^ (m + 1) by rw [pow_succ']]; exact odd_coprime_two_pow ⟨j.val, rfl⟩)
  have htoUnit_bij : Function.Bijective toUnit :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun j₁ j₂ h => by
      have hval := congrArg (fun u : (ZMod (2 * 2 ^ m))ˣ => (u : ZMod (2 * 2 ^ m)).val) h
      simp only [toUnit, ZMod.coe_unitOfCoprime, ZMod.val_natCast,
        Nat.mod_eq_of_lt (show 2 * j₁.val + 1 < 2 * 2 ^ m by omega),
        Nat.mod_eq_of_lt (show 2 * j₂.val + 1 < 2 * 2 ^ m by omega)] at hval
      exact Fin.ext (by omega), by
      rw [Fintype.card_fin, ZMod.card_units_eq_totient,
        show 2 * 2 ^ m = 2 ^ (m + 1) by rw [pow_succ'],
        Nat.totient_prime_pow_succ Nat.prime_two]; simp⟩
  let eOdd : Fin (2 ^ m / 2) × Fin 2 ≃ Fin (2 ^ m) :=
    (zmodTwoMulPowUnitsEquiv hm).trans (Equiv.ofBijective toUnit htoUnit_bij).symm
  let ω : Fin (2 ^ m) → ℂ := fun r =>
    Complex.exp (Complex.I * Real.pi * ((2 * r.val + 1 : ℕ) : ℂ) / (2 ^ m : ℕ))
  let ev : ℂ → ℂ := fun z => ∑ k : Fin (2 ^ m), (p.coeffs k : ℂ) * z ^ (k : ℕ)
  have hω_eOdd : ∀ q : Fin (2 ^ m / 2) × Fin 2,
      ω (eOdd q) = if q.2.val = 0 then ckksRoot (2 ^ m) q.1 else star (ckksRoot (2 ^ m) q.1) := by
    intro ⟨j, s⟩
    have hunit : toUnit (eOdd (j, s)) = zmodTwoMulPowUnitsEquiv hm (j, s) :=
      Equiv.apply_symm_apply (Equiv.ofBijective toUnit htoUnit_bij) _
    have hcoe := congrArg (fun u : (ZMod (2 * 2 ^ m))ˣ => (u : ZMod (2 * 2 ^ m))) hunit
    rw [coe_zmodTwoMulPowUnitsEquiv] at hcoe
    have hexp := ckks_exp_eq_of_int_modEq hd (by
      simp only [Int.cast_natCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_neg,
        Int.cast_one]
      simpa only [toUnit, ZMod.coe_unitOfCoprime] using hcoe :
        (((2 * (eOdd (j, s)).val + 1 : ℕ) : ℤ) : ZMod (2 * 2 ^ m)) =
          (((5 : ℤ) ^ j.val * (-1 : ℤ) ^ s.val : ℤ) : ZMod (2 * 2 ^ m)))
    fin_cases s
    · simpa only [ω, ckksRoot, Fin.zero_eta, Fin.val_zero, ↓reduceIte, pow_zero, mul_one,
        Int.cast_natCast, Int.cast_pow, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat] using hexp
    · simp only [Fin.mk_one, pow_one, mul_neg_one] at hexp
      simp only [ω, Fin.mk_one, one_ne_zero, ↓reduceIte, star_ckksRoot_eq_exp]
      rw [show Complex.exp (Complex.I * Real.pi * ((2 * (eOdd (j, 1)).val + 1 : ℕ) : ℂ) /
        (2 ^ m : ℕ)) = Complex.exp (Complex.I * Real.pi *
          (((2 * (eOdd (j, 1)).val + 1 : ℕ) : ℤ) : ℂ) / (2 ^ m : ℕ)) by push_cast; rfl, hexp]
      congr 1; simp only [Int.cast_neg, Int.cast_pow, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
      ring
  have hsum_eq : (∑ r : Fin (2 ^ m), ‖ev (ω r)‖ ^ 2) =
      2 * ∑ j : Fin (2 ^ m / 2), ‖canonicalEmbedReal (2 ^ m) hd p j‖ ^ 2 := by
    rw [← eOdd.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_two, hω_eOdd (j, 0), hω_eOdd (j, 1)]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
    have h0 : ev (ckksRoot (2 ^ m) j) = canonicalEmbedReal (2 ^ m) hd p j := by
      simp [ev, canonicalEmbedReal_apply, canonicalEmbed_apply]
    have h1 : ev (star (ckksRoot (2 ^ m) j)) = star (canonicalEmbedReal (2 ^ m) hd p j) := by
      simp only [ev, canonicalEmbedReal_apply, canonicalEmbed_apply, coeffs_mapPoly,
        Complex.ofRealHom_eq_coe, Complex.star_def, map_sum, map_mul, map_pow, Complex.conj_ofReal]
    rw [h0, h1, norm_star]; ring
  rw [← hsum_eq]; apply Complex.ofReal_injective; push_cast
  calc (2 : ℂ) ^ m * ∑ k : Fin (2 ^ m), (p.coeffs k : ℂ) ^ 2
      = ∑ k₁ : Fin (2 ^ m), ∑ k₂ : Fin (2 ^ m), (p.coeffs k₁ : ℂ) * (p.coeffs k₂ : ℂ) *
          (if k₁ = k₂ then ((2 ^ m : ℕ) : ℂ) else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.sum_eq_single k₁]
        · simp; ring
        · intro k₂ _ hne; simp [hne.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    _ = ∑ k₁ : Fin (2 ^ m), ∑ k₂ : Fin (2 ^ m), (p.coeffs k₁ : ℂ) * (p.coeffs k₂ : ℂ) *
          ∑ r : Fin (2 ^ m), (ω r) ^ k₁.val * star ((ω r) ^ k₂.val) :=
        Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => by
          rw [ckks_odd_root_orthog hd k₁ k₂]
    _ = ∑ r : Fin (2 ^ m), ev (ω r) * star (ev (ω r)) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext k₂; rw [Finset.sum_comm]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
        simp only [ev, Complex.star_def, map_sum, map_mul, map_pow, Complex.conj_ofReal,
          Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => by ring
    _ = ∑ r : Fin (2 ^ m), ((‖ev (ω r)‖ ^ 2 : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun r _ => by
          rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    _ = _ := by push_cast; rfl

/-- **Coefficient `ℓ_∞` bound from canonical embedding**: for `d = 2 ^ m` (`m ≥ 2`), every
coefficient of a real negacyclic polynomial is bounded by its canonical-embedding `ℓ_∞` norm:
`‖p‖_∞ ≤ ‖σ(p)‖_∞`. -/
theorem abs_coeffs_le_of_canonicalEmbed {m : ℕ} (hm : 2 ≤ m) (p : Negacyclic ℝ (2 ^ m))
    {B : ℝ} (hB : 0 ≤ B)
    (hp : ∀ j : Fin (2 ^ m / 2), ‖canonicalEmbedReal (2 ^ m) (two_pow_ne_zero m) p j‖ ≤ B)
    (i : Fin (2 ^ m)) :
    |p.coeffs i| ≤ B := by
  have hparseval := ckks_parseval hm p
  have hd_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (two_pow_ne_zero m))
  have hle_sum : (p.coeffs i) ^ 2 ≤ ∑ k : Fin (2 ^ m), (p.coeffs k) ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (p.coeffs k)) (Finset.mem_univ i)
  have hsum_bd : ∑ j : Fin (2 ^ m / 2),
      ‖canonicalEmbedReal (2 ^ m) (two_pow_ne_zero m) p j‖ ^ 2 ≤ ((2 ^ m / 2 : ℕ) : ℝ) * B ^ 2 :=
    (Finset.sum_le_sum fun j _ => by
      have hnn := norm_nonneg (canonicalEmbedReal (2 ^ m) (two_pow_ne_zero m) p j)
      exact sq_le_sq' (by linarith [hp j]) (hp j)).trans_eq (by simp)
  have h2d : (2 : ℝ) * ((2 ^ m / 2 : ℕ) : ℝ) = ((2 ^ m : ℕ) : ℝ) := by
    exact_mod_cast two_mul_ckksHalfDim hm
  exact (sq_le_sq.mp (by nlinarith : (p.coeffs i) ^ 2 ≤ B ^ 2)).trans_eq (abs_of_nonneg hB)

/-- `canonicalEmbedReal` is injective for `d = 2 ^ m` (`m ≥ 2`), immediate from `ckks_parseval`. -/
theorem canonicalEmbedReal_injective {m : ℕ} (hm : 2 ≤ m) :
    Function.Injective (canonicalEmbedReal (2 ^ m) (two_pow_ne_zero m)) := by
  rw [injective_iff_map_eq_zero]; intro p hp; ext i
  exact abs_nonpos_iff.mp (abs_coeffs_le_of_canonicalEmbed hm p le_rfl (fun j => by
    rw [congrFun hp j, Pi.zero_apply, norm_zero]) i)

/-- `canonicalEmbedReal` is bijective for `d = 2 ^ m` (`m ≥ 2`), by equal `ℝ`-dimensions. -/
theorem canonicalEmbedReal_bijective {m : ℕ} (hm : 2 ≤ m) :
    Function.Bijective (canonicalEmbedReal (2 ^ m) (two_pow_ne_zero m)) := by
  have : FiniteDimensional ℝ (Negacyclic ℝ (2 ^ m)) :=
    (Negacyclic.coeffsLinearEquiv ℝ).symm.finiteDimensional
  have hfin : Module.finrank ℝ (Negacyclic ℝ (2 ^ m)) =
      Module.finrank ℝ (Fin (2 ^ m / 2) → ℂ) := by
    rw [(Negacyclic.coeffsLinearEquiv ℝ).finrank_eq, Module.finrank_pi, Module.finrank_pi_fintype,
      Fintype.card_fin, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Complex.finrank_real_complex, mul_comm, two_mul_ckksHalfDim hm]
  exact ⟨canonicalEmbedReal_injective hm,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp
      (canonicalEmbedReal_injective hm)⟩

/-- **CKKS real canonical embedding equivalence**: for `d = 2 ^ m` (`m ≥ 2`), `canonicalEmbed`
restricts to an `ℝ`-linear equivalence `Negacyclic ℝ d ≃ₗ[ℝ] (Fin (d / 2) → ℂ)`. -/
@[expose] noncomputable def canonicalEmbedRealEquiv {m : ℕ} (hm : 2 ≤ m) :
    Negacyclic ℝ (2 ^ m) ≃ₗ[ℝ] (Fin (2 ^ m / 2) → ℂ) :=
  LinearEquiv.ofBijective (canonicalEmbedReal (2 ^ m) (two_pow_ne_zero m))
    (canonicalEmbedReal_bijective hm)
@[simp] theorem canonicalEmbedRealEquiv_apply {m : ℕ} (hm : 2 ≤ m)
    (p : Negacyclic ℝ (2 ^ m)) :
    canonicalEmbedRealEquiv hm p =
      canonicalEmbed (2 ^ m) (two_pow_ne_zero m) (mapPoly Complex.ofRealHom p) := rfl

/-! ## Section 2: CKKS Approximate Encoding and Decoding -/

/-- Ring homomorphism embedding integer negacyclic polynomials into `d / 2` complex slots. -/
@[expose] noncomputable def ckksEmbedInt {d : ℕ} (hd : d ≠ 0) :
    Negacyclic ℤ d →+* (Fin (d / 2) → ℂ) :=
  (canonicalEmbed d hd).comp (mapPoly (Int.castRingHom ℂ))
@[simp] theorem ckksEmbedInt_apply {d : ℕ} (hd : d ≠ 0) (p : Negacyclic ℤ d) (j : Fin (d / 2)) :
    ckksEmbedInt hd p j = canonicalEmbed d hd (mapPoly (Int.castRingHom ℂ) p) j := rfl
/-- Integer-polynomial corollary of `abs_coeffs_le_of_canonicalEmbed`. -/
theorem abs_coeffs_int_le_of_ckksEmbedInt {m : ℕ} (hm : 2 ≤ m) (p : Negacyclic ℤ (2 ^ m))
    {B : ℝ} (hB : 0 ≤ B)
    (hp : ∀ j : Fin (2 ^ m / 2), ‖ckksEmbedInt (two_pow_ne_zero m) p j‖ ≤ B) (i : Fin (2 ^ m)) :
    |(p.coeffs i : ℝ)| ≤ B := by
  have hcast : mapPoly Complex.ofRealHom (mapPoly (Int.castRingHom ℝ) p) =
      mapPoly (Int.castRingHom ℂ) p := by ext k; simp
  simpa only [coeffs_mapPoly, eq_intCast] using
    abs_coeffs_le_of_canonicalEmbed hm (mapPoly (Int.castRingHom ℝ) p) hB (fun j => by
      simpa only [canonicalEmbedReal_apply, hcast, ckksEmbedInt_apply] using hp j) i
/-- CKKS approximate encoding: maps `z : Fin (2 ^ m / 2) → ℂ` via
`(canonicalEmbedRealEquiv hm).symm`, scales by `Δ`, and rounds each coefficient to `ℤ`. -/
@[expose] noncomputable def ckksEncode {m : ℕ} (hm : 2 ≤ m) (Δ : ℝ)
    (z : Fin (2 ^ m / 2) → ℂ) : Negacyclic ℤ (2 ^ m) :=
  Negacyclic.ofCoeffs fun k => round (Δ * ((canonicalEmbedRealEquiv hm).symm z).coeffs k)
/-- CKKS approximate decoding: evaluates `p` via `canonicalEmbed` and scales by `Δ⁻¹`. -/
@[expose] noncomputable def ckksDecode {d : ℕ} (hd : d ≠ 0) (Δ : ℝ)
    (p : Negacyclic ℤ d) : Fin (d / 2) → ℂ :=
  fun j => ((Δ : ℂ)⁻¹) * canonicalEmbed d hd (mapPoly (Int.castRingHom ℂ) p) j
@[simp] theorem ckksDecode_apply {d : ℕ} (hd : d ≠ 0) (Δ : ℝ) (p : Negacyclic ℤ d)
    (j : Fin (d / 2)) :
    ckksDecode hd Δ p j = ((Δ : ℂ)⁻¹) * canonicalEmbed d hd (mapPoly (Int.castRingHom ℂ) p) j := rfl
theorem ckksDecode_add {d : ℕ} (hd : d ≠ 0) (Δ : ℝ) (p₁ p₂ : Negacyclic ℤ d) (j : Fin (d / 2)) :
    ckksDecode hd Δ (p₁ + p₂) j = ckksDecode hd Δ p₁ j + ckksDecode hd Δ p₂ j := by
  simp only [ckksDecode_apply, map_add, Pi.add_apply, mul_add]
theorem ckksDecode_mul {d : ℕ} (hd : d ≠ 0) (Δ₁ Δ₂ : ℝ) (p₁ p₂ : Negacyclic ℤ d) (j : Fin (d / 2)) :
    ckksDecode hd (Δ₁ * Δ₂) (p₁ * p₂) j = ckksDecode hd Δ₁ p₁ j * ckksDecode hd Δ₂ p₂ j := by
  simp only [ckksDecode_apply, map_mul, Pi.mul_apply, Complex.ofReal_mul, mul_inv]; ring
theorem ckksDecode_automorph_five {m : ℕ} (hm : 2 ≤ m) (Δ : ℝ)
    (p : Negacyclic ℤ (2 ^ m)) (j : Fin (2 ^ m / 2)) :
    ckksDecode (two_pow_ne_zero m) Δ (galoisAutomorph (two_pow_ne_zero m) 5 ckksOddFive p) j =
      ckksDecode (two_pow_ne_zero m) Δ p
        ⟨(j.val + 1) % (2 ^ m / 2), Nat.mod_lt _ (ckksHalfDim_pos hm)⟩ := by
  simp only [ckksDecode_apply, mapPoly_galoisAutomorph, canonicalEmbed_automorph_five hm]
theorem ckksDecode_automorph_neg_one {d : ℕ} (hd : d ≠ 0) (Δ : ℝ)
    (p : Negacyclic ℤ d) (j : Fin (d / 2)) :
    ckksDecode hd Δ (galoisAutomorph hd (2 * d - 1) (odd_two_mul_sub_one hd) p) j =
      star (ckksDecode hd Δ p j) := by
  have hcast : ∀ q : Negacyclic ℤ d, mapPoly (Int.castRingHom ℂ) q =
      mapPoly Complex.ofRealHom (mapPoly (Int.castRingHom ℝ) q) := fun q => by ext i; simp
  rw [ckksDecode_apply, ckksDecode_apply, hcast, mapPoly_galoisAutomorph,
    canonicalEmbed_automorph_neg_one d hd, ← hcast, star_mul', star_inv₀, Complex.star_def,
    Complex.conj_ofReal, mul_comm]

/-- **CKKS encode-decode approximation bound**: for `Δ > 0`, encoding and immediately decoding
`z` incurs slotwise error at most `d / (2 * Δ)`. -/
theorem ckksDecode_encode_error_le {m : ℕ} (hm : 2 ≤ m) {Δ : ℝ} (hΔ : 0 < Δ)
    (z : Fin (2 ^ m / 2) → ℂ) (j : Fin (2 ^ m / 2)) :
    ‖ckksDecode (two_pow_ne_zero m) Δ (ckksEncode hm Δ z) j - z j‖ ≤
      ((2 ^ m : ℕ) : ℝ) / (2 * Δ) := by
  let r : Negacyclic ℝ (2 ^ m) := (canonicalEmbedRealEquiv hm).symm z
  let p : Negacyclic ℤ (2 ^ m) := ckksEncode hm Δ z
  let err : Negacyclic ℝ (2 ^ m) := mapPoly (Int.castRingHom ℝ) p - Δ • r
  have hΔC : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
  have hr : canonicalEmbed (2 ^ m) (two_pow_ne_zero m) (mapPoly Complex.ofRealHom r) j = z j :=
    congrFun ((canonicalEmbedRealEquiv hm).apply_symm_apply z) j
  have hcast : mapPoly (Int.castRingHom ℂ) p =
      mapPoly Complex.ofRealHom (mapPoly (Int.castRingHom ℝ) p) := by ext k; simp
  have hsub : ckksDecode (two_pow_ne_zero m) Δ p j - z j = ((Δ : ℂ)⁻¹) *
      canonicalEmbed (2 ^ m) (two_pow_ne_zero m) (mapPoly Complex.ofRealHom err) j := by
    rw [ckksDecode_apply]
    simp only [err, map_sub, mapPoly_smul, Complex.ofRealHom_eq_coe, canonicalEmbed_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hcast, hr]; field_simp [hΔC]
  have herr_coeff : ∀ k : Fin (2 ^ m), ‖(mapPoly Complex.ofRealHom err).coeffs k‖ ≤ 1 / 2 :=
    fun k => by
      rw [show (mapPoly Complex.ofRealHom err).coeffs k =
          ((((round (Δ * r.coeffs k) : ℤ) : ℝ) - Δ * r.coeffs k : ℝ) : ℂ) by
            simp [err, p, ckksEncode, r],
        Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact abs_sub_round (Δ * r.coeffs k)
  rw [hsub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ]
  exact (mul_le_mul_of_nonneg_left (norm_canonicalEmbed_le _ _ _ herr_coeff j)
    (inv_nonneg.mpr hΔ.le)).trans_eq (by ring)

/-- Unscaled encode-embedding approximation bound: `‖σ(ckksEncode hm Δ z) j - Δ * z j‖ ≤ d / 2`. -/
theorem norm_ckksEmbedInt_encode_sub_le {m : ℕ} (hm : 2 ≤ m) {Δ : ℝ} (hΔ : 0 < Δ)
    (z : Fin (2 ^ m / 2) → ℂ) (j : Fin (2 ^ m / 2)) :
    ‖ckksEmbedInt (two_pow_ne_zero m) (ckksEncode hm Δ z) j - (Δ : ℂ) * z j‖ ≤
      ((2 ^ m : ℕ) : ℝ) / 2 := by
  have hΔC : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
  rw [show ckksEmbedInt (two_pow_ne_zero m) (ckksEncode hm Δ z) j - (Δ : ℂ) * z j =
      (Δ : ℂ) * (ckksDecode (two_pow_ne_zero m) Δ (ckksEncode hm Δ z) j - z j) by
        simp only [ckksDecode_apply, ckksEmbedInt_apply]; field_simp [hΔC],
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ]
  exact (mul_le_mul_of_nonneg_left (ckksDecode_encode_error_le hm hΔ z j) hΔ.le).trans_eq
    (by field_simp [hΔ.ne'])

/-! ## Section 3: CKKS Approximate Encryption, Homomorphic Ops, Rescaling, and Rotation -/

/-- Coefficientwise centered integer lift `(-q/2, q/2]` of `p : Negacyclic (ZMod q) d`. -/
@[expose] def ckksCenterLiftPoly {d q : ℕ} (p : Negacyclic (ZMod q) d) : Negacyclic ℤ d :=
  Negacyclic.ofCoeffs fun i => ZMod.valMinAbs (p.coeffs i)
@[simp] theorem coeffs_ckksCenterLiftPoly {d q : ℕ} (p : Negacyclic (ZMod q) d) (i : Fin d) :
    (ckksCenterLiftPoly p).coeffs i = ZMod.valMinAbs (p.coeffs i) := rfl
@[simp] theorem castPoly_ckksCenterLiftPoly {d q : ℕ} (p : Negacyclic (ZMod q) d) :
    castPoly (q := q) (ckksCenterLiftPoly p) = p := by ext i; simp [castPoly, ckksCenterLiftPoly]
/-- No-wrap recovery of an integer polynomial from its reduction modulo `q`: if every coefficient
satisfies `2 * |v.coeffs i| < q`, then `ckksCenterLiftPoly (castPoly v) = v`. -/
theorem ckksCenterLiftPoly_castPoly_eq {d q : ℕ} [NeZero q] {v : Negacyclic ℤ d}
    (hv : ∀ i : Fin d, 2 * |v.coeffs i| < (q : ℤ)) :
    ckksCenterLiftPoly (castPoly (q := q) v) = v := by
  have hq : 0 < q := NeZero.pos q; ext i; simp only [coeffs_ckksCenterLiftPoly, coeffs_castPoly]
  have hvi := hv i
  obtain ⟨k, hk⟩ : (q : ℤ) ∣ ZMod.valMinAbs (v.coeffs i : ZMod q) - v.coeffs i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, ZMod.coe_valMinAbs, sub_self]
  have hle : 2 * |ZMod.valMinAbs (v.coeffs i : ZMod q)| ≤ (q : ℤ) := by
    have hnat := ZMod.natAbs_valMinAbs_le (v.coeffs i : ZMod q)
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Int.natCast_natAbs] using
      (Int.ofNat_le.mpr (by omega) :
        ((2 * (ZMod.valMinAbs (v.coeffs i : ZMod q)).natAbs : ℕ) : ℤ) ≤ (q : ℤ))
  have habs : |ZMod.valMinAbs (v.coeffs i : ZMod q) - v.coeffs i| < (q : ℤ) := by
    linarith [abs_sub (ZMod.valMinAbs (v.coeffs i : ZMod q)) (v.coeffs i)]
  rw [hk, abs_mul, abs_of_pos (Int.natCast_pos.mpr hq)] at habs
  have hk_bounds := abs_lt.mp (by nlinarith : |k| < 1); have hk0 : k = 0 := by omega
  rw [hk0, mul_zero] at hk; linarith
/-- Real-guard form of `ckksCenterLiftPoly_castPoly_eq`: if `∀ i, |(v.coeffs i : ℝ)| < q / 2`,
then `ckksCenterLiftPoly (castPoly v) = v`. -/
theorem ckksCenterLiftPoly_castPoly_eq_of_real {d q : ℕ} [NeZero q] {v : Negacyclic ℤ d}
    (hv : ∀ i : Fin d, |(v.coeffs i : ℝ)| < (q : ℝ) / 2) :
    ckksCenterLiftPoly (castPoly (q := q) v) = v :=
  ckksCenterLiftPoly_castPoly_eq fun i => by exact_mod_cast (show (2 : ℝ) * |(v.coeffs i : ℝ)| < q
    by linarith [hv i])
/-- Pure-integer nearest-integer rounding division `⌊x / q + 1/2⌋ = ⌊(2 * x + q) / (2 * q)⌋`. -/
@[expose] def ckksRoundDiv (x : ℤ) (q : ℕ) : ℤ := (2 * x + (q : ℤ)) / (2 * (q : ℤ))
/-- Pure-integer rounding residual bound: for `0 < q`, `2 * |q * ckksRoundDiv x q - x| ≤ q`. -/
theorem two_mul_abs_ckksRoundDiv_error_le {q : ℕ} (hq : 0 < q) (x : ℤ) :
    2 * |(q : ℤ) * ckksRoundDiv x q - x| ≤ (q : ℤ) := by
  have h2q : (0 : ℤ) < 2 * (q : ℤ) := by positivity
  have hdiv := Int.mul_ediv_add_emod (2 * x + (q : ℤ)) (2 * (q : ℤ))
  have hlo := Int.emod_nonneg (2 * x + (q : ℤ)) h2q.ne'
  have hhi := Int.emod_lt_of_pos (2 * x + (q : ℤ)) h2q
  have hrel : 2 * ((q : ℤ) * ckksRoundDiv x q - x) =
      (q : ℤ) - (2 * x + (q : ℤ)) % (2 * (q : ℤ)) := by unfold ckksRoundDiv; linarith
  rw [show 2 * |(q : ℤ) * ckksRoundDiv x q - x| = |2 * ((q : ℤ) * ckksRoundDiv x q - x)| by
    rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)], hrel, abs_le]; constructor <;> linarith
/-- Real rounding residual bound: for `0 < q`, `|(ckksRoundDiv x q : ℝ) - x / q| ≤ 1 / 2`. -/
theorem abs_ckksRoundDiv_sub_div_le {q : ℕ} (hq : 0 < q) (x : ℤ) :
    |(ckksRoundDiv x q : ℝ) - (x : ℝ) / (q : ℝ)| ≤ (1 / 2 : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have h2 : (2 : ℝ) * |(q : ℝ) * (ckksRoundDiv x q : ℝ) - (x : ℝ)| ≤ (q : ℝ) := by
    exact_mod_cast two_mul_abs_ckksRoundDiv_error_le hq x
  rw [show (ckksRoundDiv x q : ℝ) - (x : ℝ) / (q : ℝ) =
    ((q : ℝ) * (ckksRoundDiv x q : ℝ) - (x : ℝ)) / (q : ℝ) by field_simp [hqR.ne'],
    abs_div, abs_of_pos hqR, div_le_iff₀ hqR]; linarith
private theorem ckksCastPoly_smul_self {d q : ℕ} (p : Negacyclic ℤ d) :
    castPoly (q := q) ((q : ℤ) • p) = 0 := by
  ext i; simp only [coeffs_castPoly, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul,
    Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, Negacyclic.coeffs_zero,
    Pi.zero_apply]
private theorem ckksExists_quot_of_castPoly_eq {d : ℕ} (q : ℕ) (p₁ p₂ : Negacyclic ℤ d)
    (h : castPoly (q := q) p₁ = castPoly (q := q) p₂) :
    ∃ K : Negacyclic ℤ d, p₁ = p₂ + (q : ℤ) • K := by
  have hdvd : ∀ i : Fin d, (q : ℤ) ∣ (p₁ - p₂).coeffs i := fun i => by
    have hi := congrArg (fun p : Negacyclic (ZMod q) d => p.coeffs i) (sub_eq_zero.mpr h)
    rw [← map_sub] at hi; simp only [coeffs_castPoly, Negacyclic.coeffs_zero, Pi.zero_apply] at hi
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hi
  refine ⟨Negacyclic.ofCoeffs fun i => (p₁ - p₂).coeffs i / (q : ℤ), ?_⟩
  ext i; have hmul := Int.mul_ediv_cancel' (hdvd i)
  simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Negacyclic.coeffs_smul,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hmul ⊢; linarith
/-- Symmetric CKKS RLWE encryption `(a, a * s + m + e)` mod `q`. -/
@[expose] def ckksEncrypt {d q : ℕ} (s a : Negacyclic (ZMod q) d)
    (m e : Negacyclic ℤ d) : RLWECt d q := (a, a * s + castPoly m + castPoly e)
theorem rlwePhase_ckksEncrypt {d q : ℕ} (s a : Negacyclic (ZMod q) d) (m e : Negacyclic ℤ d) :
    rlwePhase s (ckksEncrypt s a m e) = castPoly (m + e) := by
  simp only [rlwePhase, ckksEncrypt, map_add]; ring
/-- CKKS approximate decryption: centers `rlwePhase s ct` to `(-q/2, q/2]` and decodes at `Δ`. -/
@[expose] noncomputable def ckksDecrypt {d q : ℕ} (hd : d ≠ 0) (Δ : ℝ)
    (s : Negacyclic (ZMod q) d) (ct : RLWECt d q) : Fin (d / 2) → ℂ :=
  ckksDecode hd Δ (ckksCenterLiftPoly (rlwePhase s ct))
/-- Predicate asserting that `ksk` is a valid base-`2^b` CKKS key-switching key from `s_in` to `s`
with integer noise vector `e_int`. -/
@[expose] def IsCKKSKSK {d q ℓ : ℕ} (b : ℕ) (s s_in : Negacyclic (ZMod q) d)
    (ksk : RLWEKeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d) : Prop :=
  ∀ j : Fin ℓ, rlwePhase s (ksk j) = (2 ^ (j.val * b) : ZMod q) • s_in + castPoly (e_int j)
/-- CKKS homomorphic addition: componentwise RLWE ciphertext sum. -/
@[expose] def ckksAdd {d q : ℕ} (ct₁ ct₂ : RLWECt d q) : RLWECt d q := ct₁ + ct₂
/-- Exact phase and canonical-embedding error bound for `ckksAdd`. -/
theorem ckksAdd_phase_and_error_le {d q : ℕ} (hd : d ≠ 0) (s : Negacyclic (ZMod q) d)
    (ct₁ ct₂ : RLWECt d q) (m₁ m₂ e₁ e₂ : Negacyclic ℤ d) {B₁ B₂ : ℝ}
    (hph₁ : rlwePhase s ct₁ = castPoly (m₁ + e₁)) (hph₂ : rlwePhase s ct₂ = castPoly (m₂ + e₂))
    (hB₁ : ∀ j : Fin (d / 2), ‖ckksEmbedInt hd e₁ j‖ ≤ B₁)
    (hB₂ : ∀ j : Fin (d / 2), ‖ckksEmbedInt hd e₂ j‖ ≤ B₂) :
    rlwePhase s (ckksAdd ct₁ ct₂) = castPoly ((m₁ + m₂) + (e₁ + e₂)) ∧
      ∀ j : Fin (d / 2), ‖ckksEmbedInt hd (e₁ + e₂) j‖ ≤ B₁ + B₂ := by
  refine ⟨?_, fun j => ?_⟩
  · rw [ckksAdd, rlwePhase_add, hph₁, hph₂, ← map_add]; congr 1; ring
  · rw [map_add, Pi.add_apply]; exact (norm_add_le _ _).trans (add_le_add (hB₁ j) (hB₂ j))
/-- A 3-component quadratic CKKS ciphertext `(c₀, c₁, c₂)` with phase `c₀ - c₁ * s + c₂ * s^2`. -/
abbrev CKKSQuadCt (d q : ℕ) : Type :=
  Negacyclic (ZMod q) d × Negacyclic (ZMod q) d × Negacyclic (ZMod q) d
/-- Quadratic decryption phase `c₀ - c₁ * s + c₂ * s^2`. -/
@[expose] def ckksQuadPhase {d q : ℕ} (s : Negacyclic (ZMod q) d) (qct : CKKSQuadCt d q) :
    Negacyclic (ZMod q) d := qct.1 - qct.2.1 * s + qct.2.2 * s ^ 2
/-- CKKS tensor product of two RLWE ciphertexts into a quadratic ciphertext. -/
@[expose] def ckksTensorMul {d q : ℕ} (ct₁ ct₂ : RLWECt d q) : CKKSQuadCt d q :=
  (ct₁.2 * ct₂.2, ct₁.1 * ct₂.2 + ct₂.1 * ct₁.2, ct₁.1 * ct₂.1)
theorem ckksQuadPhase_ckksTensorMul {d q : ℕ} (s : Negacyclic (ZMod q) d) (ct₁ ct₂ : RLWECt d q) :
    ckksQuadPhase s (ckksTensorMul ct₁ ct₂) = rlwePhase s ct₁ * rlwePhase s ct₂ := by
  simp only [ckksQuadPhase, ckksTensorMul, rlwePhase]; ring
/-- CKKS relinearization via `M6`'s `rlweKeySwitch` from `s^2` back to `s`. -/
@[expose] def ckksRelin {d q : ℕ} (b ℓ : ℕ) (rlk : RLWEKeySwitchKey d q ℓ)
    (qct : CKKSQuadCt d q) : RLWECt d q := (qct.2.1, qct.1) - rlweKeySwitch b ℓ rlk (qct.2.2, 0)
/-- CKKS homomorphic multiplication followed by relinearization (`M6`'s `rlweKeySwitch`). -/
@[expose] def ckksMulRelin {d q : ℕ} (b ℓ : ℕ) (rlk : RLWEKeySwitchKey d q ℓ)
    (ct₁ ct₂ : RLWECt d q) : RLWECt d q := ckksRelin b ℓ rlk (ckksTensorMul ct₁ ct₂)

theorem ckksRelin_phase_and_noise_le {d q : ℕ} [NeZero q] (b ℓ B_u B_ksk : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b)) (hBu : 2 ^ b ≤ B_u)
    (s : Negacyclic (ZMod q) d) (rlk : RLWEKeySwitchKey d q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ d) (hrlk : IsCKKSKSK b s (s ^ 2) rlk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) (qct : CKKSQuadCt d q) :
    let e_ks := ksNoise (polyDecomp b ℓ qct.2.2) e_int
    rlwePhase s (ckksRelin b ℓ rlk qct) = ckksQuadPhase s qct + castPoly e_ks ∧
      ∀ i : Fin d, |e_ks.coeffs i| ≤ (ℓ * d * B_u * B_ksk : ℕ) := by
  obtain ⟨hks_ph, hks_bd⟩ := rlweKeySwitch_phase_noise_le b ℓ B_u B_ksk hq hBu s (s ^ 2) rlk
    e_int hrlk he (qct.2.2, 0)
  refine ⟨?_, fun i => by simpa only [Nat.cast_mul] using hks_bd i⟩
  rw [ckksRelin, rlwePhase_sub, hks_ph]; simp only [rlwePhase, ckksQuadPhase]; ring

/-- Canonical-embedding norm bound for integer polynomials with `ℓ_∞` bound `B`. -/
theorem norm_ckksEmbedInt_le {d : ℕ} (hd : d ≠ 0) (p : Negacyclic ℤ d) {B : ℝ}
    (hp : ∀ i : Fin d, |(p.coeffs i : ℝ)| ≤ B) (j : Fin (d / 2)) :
    ‖ckksEmbedInt hd p j‖ ≤ (d : ℝ) * B := by
  refine norm_canonicalEmbed_le d hd (mapPoly (Int.castRingHom ℂ) p) (fun k => ?_) j
  rw [show (mapPoly (Int.castRingHom ℂ) p).coeffs k = ((p.coeffs k : ℝ) : ℂ) by simp,
    Complex.norm_real, Real.norm_eq_abs]
  exact hp k

private theorem norm_ckksEmbedInt_ks_le {d ℓ B_u B_ksk : ℕ} (hd : d ≠ 0) (e_ks : Negacyclic ℤ d)
    (hbd : ∀ i : Fin d, |e_ks.coeffs i| ≤ (ℓ * d * B_u * B_ksk : ℕ)) (j : Fin (d / 2)) :
    ‖ckksEmbedInt hd e_ks j‖ ≤ (d : ℝ) * (ℓ : ℝ) * (d : ℝ) * (B_u : ℝ) * (B_ksk : ℝ) := by
  have h := norm_ckksEmbedInt_le hd e_ks (fun i => by
    have hi : |(e_ks.coeffs i : ℝ)| ≤ ((ℓ * d * B_u * B_ksk : ℕ) : ℝ) := by exact_mod_cast hbd i
    simpa only [Nat.cast_mul] using hi) j
  linarith

private lemma norm_mul_approx_add_le {a b x y k : ℂ} {M₁ M₂ E₁ E₂ K : ℝ}
    (hM₁ : ‖a‖ ≤ M₁) (hM₂ : ‖b‖ ≤ M₂) (hE₁ : ‖x - a‖ ≤ E₁) (hE₂ : ‖y - b‖ ≤ E₂)
    (hK : ‖k‖ ≤ K) : ‖x * y + k - a * b‖ ≤ M₁ * E₂ + M₂ * E₁ + E₁ * E₂ + K := by
  let t₁ := a * (y - b); let t₂ := b * (x - a); let t₃ := (x - a) * (y - b)
  rw [show x * y + k - a * b = t₁ + t₂ + t₃ + k by simp only [t₁, t₂, t₃]; ring]
  have hm (u v : ℂ) {U V : ℝ} (hu : ‖u‖ ≤ U) (hv : ‖v‖ ≤ V) : ‖u * v‖ ≤ U * V := by
    rw [norm_mul]; exact mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu)
  linarith [norm_add_le (t₁ + t₂ + t₃) k, norm_add_le (t₁ + t₂) t₃, norm_add_le t₁ t₂,
    hm a (y - b) hM₁ hE₂, hm b (x - a) hM₂ hE₁, hm (x - a) (y - b) hE₁ hE₂]

/-- **CKKS multiplication + relinearization error bound**:
`‖σ(e_mul) j‖ ≤ ‖σ(m₁) j‖ * B₂ + ‖σ(m₂) j‖ * B₁ + B₁ * B₂ + d * ℓ * d * B_u * B_ksk`. -/
theorem ckksMulRelin_error_le {d q : ℕ} [NeZero q] (hd : d ≠ 0) (b ℓ B_u B_ksk : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b)) (hBu : 2 ^ b ≤ B_u)
    (s : Negacyclic (ZMod q) d) (rlk : RLWEKeySwitchKey d q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ d) (hrlk : IsCKKSKSK b s (s ^ 2) rlk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct₁ ct₂ : RLWECt d q) (m₁ m₂ e₁ e₂ : Negacyclic ℤ d) {B₁ B₂ : ℝ}
    (hph₁ : rlwePhase s ct₁ = castPoly (m₁ + e₁))
    (hph₂ : rlwePhase s ct₂ = castPoly (m₂ + e₂))
    (hB₁ : ∀ j : Fin (d / 2), ‖ckksEmbedInt hd e₁ j‖ ≤ B₁)
    (hB₂ : ∀ j : Fin (d / 2), ‖ckksEmbedInt hd e₂ j‖ ≤ B₂) :
    let e_ks := ksNoise (polyDecomp b ℓ (ct₁.1 * ct₂.1)) e_int
    let e_mul := m₁ * e₂ + m₂ * e₁ + e₁ * e₂ + e_ks
    rlwePhase s (ckksMulRelin b ℓ rlk ct₁ ct₂) = castPoly (m₁ * m₂ + e_mul) ∧
      ∀ j : Fin (d / 2), ‖ckksEmbedInt hd e_mul j‖ ≤
        ‖ckksEmbedInt hd m₁ j‖ * B₂ + ‖ckksEmbedInt hd m₂ j‖ * B₁ + B₁ * B₂ +
          (d : ℝ) * (ℓ : ℝ) * (d : ℝ) * (B_u : ℝ) * (B_ksk : ℝ) := by
  obtain ⟨hrel_ph, hrel_bd⟩ := ckksRelin_phase_and_noise_le b ℓ B_u B_ksk hq hBu s rlk e_int
    hrlk he (ckksTensorMul ct₁ ct₂)
  refine ⟨?_, fun j => ?_⟩
  · rw [ckksMulRelin, hrel_ph, ckksQuadPhase_ckksTensorMul, hph₁, hph₂, ← map_mul, ← map_add]
    congr 1; simp only [ckksTensorMul]; ring
  · have hks := norm_ckksEmbedInt_ks_le hd _ hrel_bd j; dsimp only [ckksTensorMul] at hks
    have hmain := norm_mul_approx_add_le (le_refl ‖ckksEmbedInt hd m₁ j‖)
      (le_refl ‖ckksEmbedInt hd m₂ j‖)
      (by simpa only [add_sub_cancel_left] using hB₁ j :
        ‖(ckksEmbedInt hd m₁ j + ckksEmbedInt hd e₁ j) - ckksEmbedInt hd m₁ j‖ ≤ B₁)
      (by simpa only [add_sub_cancel_left] using hB₂ j :
        ‖(ckksEmbedInt hd m₂ j + ckksEmbedInt hd e₂ j) - ckksEmbedInt hd m₂ j‖ ≤ B₂) hks
    convert hmain using 2; simp only [map_add, map_mul, Pi.add_apply, Pi.mul_apply]; ring

/-- CKKS rescaling from modulus `q` to modulus `q'`: coefficientwise nearest-integer rounding of
`(q' / q) * (a, b)` on the centered lift of `ct`. -/
@[expose] def ckksRescale {d : ℕ} (q q' : ℕ) (ct : RLWECt d q) : RLWECt d q' :=
  (castPoly (q := q') (Negacyclic.ofCoeffs fun i =>
      ckksRoundDiv ((q' : ℤ) * (ckksCenterLiftPoly ct.1).coeffs i) q),
   castPoly (q := q') (Negacyclic.ofCoeffs fun i =>
      ckksRoundDiv ((q' : ℤ) * (ckksCenterLiftPoly ct.2).coeffs i) q))

private theorem abs_negacyclicMul_real_le {d : ℕ} {a b : Negacyclic ℝ d} {B_a B_b : ℝ}
    (ha : ∀ i : Fin d, |a.coeffs i| ≤ B_a) (hb : ∀ i : Fin d, |b.coeffs i| ≤ B_b) (i : Fin d) :
    |(a * b).coeffs i| ≤ (d : ℝ) * B_a * B_b := by
  have hB_a : 0 ≤ B_a := (abs_nonneg _).trans (ha i)
  rw [Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct]
  calc |∑ j : Fin d, rotMatrix a.coeffs i j * b.coeffs j|
      ≤ ∑ j : Fin d, |rotMatrix a.coeffs i j * b.coeffs j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin d, B_a * B_b := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        have hrot : |rotMatrix a.coeffs i j| ≤ B_a := by
          simp only [rotMatrix, Matrix.of_apply]; split_ifs
          · exact ha _
          · simpa only [abs_neg] using ha _
        exact mul_le_mul hrot (hb j) (abs_nonneg _) hB_a
    _ = (d : ℝ) * B_a * B_b := by simp; ring

private lemma ckks_round_poly_err_le {d q q' : ℕ} (hq : 0 < q) (p : Negacyclic ℤ d) (i : Fin d) :
    |(mapPoly (Int.castRingHom ℝ)
        (Negacyclic.ofCoeffs fun k => ckksRoundDiv ((q' : ℤ) * p.coeffs k) q) -
      ((q' : ℝ) / (q : ℝ)) • mapPoly (Int.castRingHom ℝ) p).coeffs i| ≤ (1 / 2 : ℝ) := by
  have h := abs_ckksRoundDiv_sub_div_le hq ((q' : ℤ) * p.coeffs i)
  rwa [show (mapPoly (Int.castRingHom ℝ)
      (Negacyclic.ofCoeffs fun k => ckksRoundDiv ((q' : ℤ) * p.coeffs k) q) -
      ((q' : ℝ) / (q : ℝ)) • mapPoly (Int.castRingHom ℝ) p).coeffs i =
      (ckksRoundDiv ((q' : ℤ) * p.coeffs i) q : ℝ) -
        (((q' : ℤ) * p.coeffs i : ℤ) : ℝ) / (q : ℝ) by
    simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, coeffs_mapPoly, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, eq_intCast]; ring]

/-- **CKKS rescaling phase and error bound**: rescaling `ct` from modulus `q` to `q'` maps phase
`v` to `v' = (q' / q) • v + e_rs` (exact over `ℝ`) with coefficient error
`|e_rs.coeffs i| ≤ (1 / 2) * (1 + d * B_s)` and canonical-embedding error
`‖σ(e_rs) j‖ ≤ (d / 2) * (1 + d * B_s)`. -/
theorem ckksRescale_phase_error_le {d q q' B_s : ℕ} [NeZero q] (hd : d ≠ 0)
    (s : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s.coeffs i| ≤ B_s)
    (ct : RLWECt d q) (v : Negacyclic ℤ d)
    (hph : rlwePhase (castPoly (q := q) s) ct = castPoly (q := q) v) :
    ∃ (v' : Negacyclic ℤ d) (e_rs : Negacyclic ℝ d),
      rlwePhase (castPoly (q := q') s) (ckksRescale q q' ct) = castPoly (q := q') v' ∧
      mapPoly (Int.castRingHom ℝ) v' =
        ((q' : ℝ) / (q : ℝ)) • mapPoly (Int.castRingHom ℝ) v + e_rs ∧
      (∀ i : Fin d, |e_rs.coeffs i| ≤ (1 / 2 : ℝ) * (1 + (d : ℝ) * (B_s : ℝ))) ∧
      (∀ j : Fin (d / 2),
        ‖canonicalEmbed d hd (mapPoly Complex.ofRealHom e_rs) j‖ ≤
          ((d : ℝ) / 2) * (1 + (d : ℝ) * (B_s : ℝ))) := by
  have hq_pos : 0 < q := NeZero.pos q
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  let a_int := ckksCenterLiftPoly ct.1; let b_int := ckksCenterLiftPoly ct.2
  obtain ⟨K, hK⟩ := ckksExists_quot_of_castPoly_eq q (b_int - a_int * s) v (by
    rw [map_sub, map_mul, castPoly_ckksCenterLiftPoly, castPoly_ckksCenterLiftPoly]; exact hph)
  let a' : Negacyclic ℤ d :=
    Negacyclic.ofCoeffs fun i => ckksRoundDiv ((q' : ℤ) * a_int.coeffs i) q
  let b' : Negacyclic ℤ d :=
    Negacyclic.ofCoeffs fun i => ckksRoundDiv ((q' : ℤ) * b_int.coeffs i) q
  let v' : Negacyclic ℤ d := b' - a' * s - (q' : ℤ) • K
  let δ_a : Negacyclic ℝ d :=
    mapPoly (Int.castRingHom ℝ) a' - ((q' : ℝ) / (q : ℝ)) • mapPoly (Int.castRingHom ℝ) a_int
  let δ_b : Negacyclic ℝ d :=
    mapPoly (Int.castRingHom ℝ) b' - ((q' : ℝ) / (q : ℝ)) • mapPoly (Int.castRingHom ℝ) b_int
  let e_rs : Negacyclic ℝ d := δ_b - δ_a * mapPoly (Int.castRingHom ℝ) s
  have hsR : ∀ i : Fin d, |(mapPoly (Int.castRingHom ℝ) s).coeffs i| ≤ (B_s : ℝ) := fun i => by
    have hsi : |(s.coeffs i : ℝ)| ≤ (B_s : ℝ) := by exact_mod_cast hs i
    simpa only [coeffs_mapPoly, eq_intCast] using hsi
  have he_coeff : ∀ i : Fin d, |e_rs.coeffs i| ≤ (1 / 2 : ℝ) * (1 + (d : ℝ) * (B_s : ℝ)) := fun i =>
    by
      have hmul_bd :=
        abs_negacyclicMul_real_le (ckks_round_poly_err_le (q' := q') hq_pos a_int) hsR i
      have hbi := ckks_round_poly_err_le (q' := q') hq_pos b_int i
      simp only [e_rs, Negacyclic.coeffs_sub, Pi.sub_apply]
      linarith [abs_sub (δ_b.coeffs i) ((δ_a * mapPoly (Int.castRingHom ℝ) s).coeffs i)]
  refine ⟨v', e_rs, ?_, ?_, he_coeff, fun j => ?_⟩
  · simp only [ckksRescale, rlwePhase, v', a', b', a_int, b_int, map_sub, map_mul,
      ckksCastPoly_smul_self, sub_zero]
  · have hKR : mapPoly (Int.castRingHom ℝ) b_int -
        mapPoly (Int.castRingHom ℝ) a_int * mapPoly (Int.castRingHom ℝ) s =
        mapPoly (Int.castRingHom ℝ) v + (q : ℝ) • mapPoly (Int.castRingHom ℝ) K := by
      simpa only [map_sub, map_mul, map_add, mapPoly_smul, eq_intCast, Int.cast_natCast] using
        congrArg (mapPoly (Int.castRingHom ℝ)) hK
    have ha'R : mapPoly (Int.castRingHom ℝ) a' =
        ((q' : ℝ) / (q : ℝ)) • mapPoly (Int.castRingHom ℝ) a_int + δ_a := by simp [δ_a]
    have hb'R : mapPoly (Int.castRingHom ℝ) b' =
        ((q' : ℝ) / (q : ℝ)) • mapPoly (Int.castRingHom ℝ) b_int + δ_b := by simp [δ_b]
    calc mapPoly (Int.castRingHom ℝ) v'
        = (((q' : ℝ) / (q : ℝ)) • mapPoly (Int.castRingHom ℝ) b_int + δ_b) -
            (((q' : ℝ) / (q : ℝ)) • mapPoly (Int.castRingHom ℝ) a_int + δ_a) *
              mapPoly (Int.castRingHom ℝ) s - (q' : ℝ) • mapPoly (Int.castRingHom ℝ) K := by
          simp only [v', map_sub, map_mul, mapPoly_smul, eq_intCast, Int.cast_natCast, ha'R, hb'R]
      _ = ((q' : ℝ) / (q : ℝ)) • (mapPoly (Int.castRingHom ℝ) v +
            (q : ℝ) • mapPoly (Int.castRingHom ℝ) K) -
            (q' : ℝ) • mapPoly (Int.castRingHom ℝ) K + e_rs := by
          rw [← hKR]; simp only [e_rs, add_mul, smul_mul_assoc, smul_sub]; abel
      _ = ((q' : ℝ) / (q : ℝ)) • mapPoly (Int.castRingHom ℝ) v + e_rs := by
          rw [smul_add, smul_smul, div_mul_cancel₀ _ hqR, add_sub_cancel_right]
  · calc ‖canonicalEmbed d hd (mapPoly Complex.ofRealHom e_rs) j‖
        ≤ (d : ℝ) * ((1 / 2 : ℝ) * (1 + (d : ℝ) * (B_s : ℝ))) :=
          norm_canonicalEmbed_le d hd _ (fun k => by
            simp only [coeffs_mapPoly, Complex.ofRealHom_eq_coe, Complex.norm_real,
              Real.norm_eq_abs]; exact he_coeff k) j
      _ = ((d : ℝ) / 2) * (1 + (d : ℝ) * (B_s : ℝ)) := by ring

/-- CKKS cyclic 1-slot homomorphic rotation via `M6`'s `rlweAutomorphKS` with `k = 5`. -/
@[expose] def ckksRotate {d q : ℕ} (hd : d ≠ 0) (b ℓ : ℕ)
    (rk : RLWEKeySwitchKey d q ℓ) (ct : RLWECt d q) : RLWECt d q :=
  rlweAutomorphKS hd b ℓ 5 ckksOddFive rk ct
/-- CKKS cyclic `r`-slot homomorphic rotation via `M6`'s `rlweAutomorphKS` with `k = 5 ^ r`. -/
@[expose] def ckksRotateBy {d q : ℕ} (hd : d ≠ 0) (b ℓ r : ℕ)
    (rk : RLWEKeySwitchKey d q ℓ) (ct : RLWECt d q) : RLWECt d q :=
  rlweAutomorphKS hd b ℓ (5 ^ r) (Odd.pow ckksOddFive) rk ct
/-- CKKS slotwise complex conjugation via `M6`'s `rlweAutomorphKS` with `k = 2 * d - 1`. -/
@[expose] def ckksConjugate {d q : ℕ} (hd : d ≠ 0) (b ℓ : ℕ)
    (ck : RLWEKeySwitchKey d q ℓ) (ct : RLWECt d q) : RLWECt d q :=
  rlweAutomorphKS hd b ℓ (2 * d - 1) (odd_two_mul_sub_one hd) ck ct

/-- **CKKS cyclic rotation phase and error bound**: `ckksRotate` shifts every slot by `+1 mod d/2`
with purely additive key-switching error `d * ℓ * d * B_u * B_ksk`. -/
theorem ckksRotate_phase_and_error_le {m q : ℕ} [NeZero q] (hm : 2 ≤ m) (b ℓ B_u B_ksk : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b)) (hBu : 2 ^ b ≤ B_u)
    (s : Negacyclic (ZMod q) (2 ^ m)) (rk : RLWEKeySwitchKey (2 ^ m) q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrk : IsCKKSKSK b s (galoisAutomorph (two_pow_ne_zero m) 5 ckksOddFive s) rk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct : RLWECt (2 ^ m) q) (msg err : Negacyclic ℤ (2 ^ m)) {B : ℝ}
    (hph : rlwePhase s ct = castPoly (msg + err))
    (hB : ∀ j : Fin (2 ^ m / 2), ‖ckksEmbedInt (two_pow_ne_zero m) err j‖ ≤ B) :
    let hd := two_pow_ne_zero m
    let e_ks := ksNoise (polyDecomp b ℓ (galoisAutomorph hd 5 ckksOddFive ct.1)) e_int
    let e_rot := galoisAutomorph hd 5 ckksOddFive err - e_ks
    rlwePhase s (ckksRotate hd b ℓ rk ct) =
        castPoly (galoisAutomorph hd 5 ckksOddFive msg + e_rot) ∧
      (∀ j : Fin (2 ^ m / 2),
        ckksEmbedInt hd (galoisAutomorph hd 5 ckksOddFive msg) j =
          ckksEmbedInt hd msg
            ⟨(j.val + 1) % (2 ^ m / 2), Nat.mod_lt _ (ckksHalfDim_pos hm)⟩) ∧
      (∀ j : Fin (2 ^ m / 2),
        ‖ckksEmbedInt hd e_rot j‖ ≤
          B + ((2 ^ m : ℕ) : ℝ) * (ℓ : ℝ) * ((2 ^ m : ℕ) : ℝ) * (B_u : ℝ) * (B_ksk : ℝ)) := by
  let hd := two_pow_ne_zero m
  obtain ⟨hks_ph, hks_bd⟩ := rlweAutomorphKS_phase hd b ℓ B_u B_ksk hq hBu 5 ckksOddFive
    s rk e_int hrk he ct
  refine ⟨?_, fun j => by simp only [ckksEmbedInt_apply, mapPoly_galoisAutomorph,
    canonicalEmbed_automorph_five hm], fun j => ?_⟩
  · rw [ckksRotate, hks_ph, hph, ← castPoly_galoisAutomorph, map_add, ← map_sub, add_sub_assoc]
  · have hks := norm_ckksEmbedInt_ks_le hd _
      (fun i => by simpa only [Nat.cast_mul] using hks_bd i) j
    have herr_rot : ‖ckksEmbedInt hd (galoisAutomorph hd 5 ckksOddFive err) j‖ ≤ B := by
      rw [ckksEmbedInt_apply, mapPoly_galoisAutomorph, canonicalEmbed_automorph_five hm]; exact hB _
    simp only [map_sub, Pi.sub_apply]
    linarith [norm_sub_le (ckksEmbedInt hd (galoisAutomorph hd 5 ckksOddFive err) j)
      (ckksEmbedInt hd (ksNoise (polyDecomp b ℓ (galoisAutomorph hd 5 ckksOddFive ct.1)) e_int) j)]

/-! ## Section 4: End-to-End Approximate Decryption and Leveled Circuit Evaluation -/

/-- **CKKS approximate decryption bound**: if `rlwePhase s ct = castPoly v` without wrap-around
(`‖v‖_∞ < q / 2`) and `‖σ(v) j - Δ * target j‖ ≤ B` for `Δ > 0`, then
`‖ckksDecode Δ (ckksCenterLiftPoly (rlwePhase s ct)) j - target j‖ ≤ B / Δ`. -/
theorem ckksDecrypt_approx_error_le {d q : ℕ} [NeZero q] (hd : d ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ)
    (s : Negacyclic (ZMod q) d) (ct : RLWECt d q) (v : Negacyclic ℤ d)
    (target : Fin (d / 2) → ℂ) {B : ℝ}
    (hph : rlwePhase s ct = castPoly (q := q) v)
    (hnowrap : ∀ i : Fin d, |(v.coeffs i : ℝ)| < (q : ℝ) / 2)
    (herr : ∀ j : Fin (d / 2), ‖ckksEmbedInt hd v j - (Δ : ℂ) * target j‖ ≤ B)
    (j : Fin (d / 2)) :
    ‖ckksDecode hd Δ (ckksCenterLiftPoly (rlwePhase s ct)) j - target j‖ ≤ B / Δ := by
  have hΔC : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
  rw [hph, ckksCenterLiftPoly_castPoly_eq_of_real hnowrap,
    show ckksDecode hd Δ v j - target j =
      ((Δ : ℂ)⁻¹) * (ckksEmbedInt hd v j - (Δ : ℂ) * target j) by
        simp only [ckksDecode_apply, ckksEmbedInt_apply]; field_simp [hΔC],
    norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (herr j) hΔ.le

/-- Parameters for a leveled CKKS circuit with modulus chain `q`, scale chain `Δ`, gadget
decomposition `(b, ksLen, digitBound, kskBound)`, secret bound `secretBound`, and fresh noise bound
`freshBound`. -/
structure CKKSLeveledParams (m : ℕ) where
  /-- Ciphertext modulus at level `ℓ`. -/
  q : ℕ → ℕ
  q_pos : ∀ ℓ, 0 < q ℓ
  /-- Scaling factor at level `ℓ`. -/
  Δ : ℕ → ℝ
  Δ_pos : ∀ ℓ, 0 < Δ ℓ
  scale_step : ∀ ℓ, Δ ℓ = ((q ℓ : ℝ) / (q (ℓ + 1) : ℝ)) * (Δ (ℓ + 1)) ^ 2
  /-- Base exponent `b` of the `2^b` key-switching gadget. -/
  b : ℕ
  /-- Number of gadget digits at level `ℓ`. -/
  ksLen : ℕ → ℕ
  q_le_gadget : ∀ ℓ, q ℓ ≤ 2 ^ (ksLen ℓ * b)
  /-- Upper bound on base-`2^b` gadget digits (`2^b ≤ digitBound`). -/
  digitBound : ℕ
  hBu : 2 ^ b ≤ digitBound
  /-- `ℓ_∞` noise bound on key-switching keys. -/
  kskBound : ℕ
  /-- `ℓ_∞` norm bound on the secret key polynomial. -/
  secretBound : ℕ
  /-- Canonical-embedding `ℓ_∞` bound on fresh encryption noise. -/
  freshBound : ℝ
/-- Leveled CKKS arithmetic circuits supporting fresh inputs, homomorphic addition, multiplication
with relinearization and rescaling, and cyclic slot rotation (`τ_5`). -/
inductive CKKSCircuit (m : ℕ) : ℕ → Type
  | input (ℓ : ℕ) (idx : ℕ) : CKKSCircuit m ℓ
  | add {ℓ : ℕ} (c₁ c₂ : CKKSCircuit m ℓ) : CKKSCircuit m ℓ
  | mulRescale {ℓ : ℕ} (c₁ c₂ : CKKSCircuit m (ℓ + 1)) : CKKSCircuit m ℓ
  | rotate {ℓ : ℕ} (c : CKKSCircuit m ℓ) : CKKSCircuit m ℓ
/-- Exact plaintext slot-vector semantics of a `CKKSCircuit`. -/
@[expose] def CKKSCircuit.evalPlain {m : ℕ} (hm : 2 ≤ m)
    (inputs : (ℓ : ℕ) → ℕ → Fin (2 ^ m / 2) → ℂ) :
    {ℓ : ℕ} → CKKSCircuit m ℓ → Fin (2 ^ m / 2) → ℂ
  | _, .input ℓ idx => inputs ℓ idx
  | _, .add c₁ c₂ => fun j => c₁.evalPlain hm inputs j + c₂.evalPlain hm inputs j
  | _, .mulRescale c₁ c₂ => fun j => c₁.evalPlain hm inputs j * c₂.evalPlain hm inputs j
  | _, .rotate c => fun j =>
      c.evalPlain hm inputs ⟨(j.val + 1) % (2 ^ m / 2), Nat.mod_lt _ (ckksHalfDim_pos hm)⟩
/-- Homomorphic ciphertext evaluation of a `CKKSCircuit`. -/
@[expose] def CKKSCircuit.evalCt {m : ℕ} (P : CKKSLeveledParams m)
    (rlk rotk : (ℓ : ℕ) → RLWEKeySwitchKey (2 ^ m) (P.q ℓ) (P.ksLen ℓ))
    (inCt : (ℓ : ℕ) → ℕ → RLWECt (2 ^ m) (P.q ℓ)) :
    {ℓ : ℕ} → CKKSCircuit m ℓ → RLWECt (2 ^ m) (P.q ℓ)
  | _, .input ℓ idx => inCt ℓ idx
  | _, .add c₁ c₂ => ckksAdd (c₁.evalCt P rlk rotk inCt) (c₂.evalCt P rlk rotk inCt)
  | ℓ, .mulRescale c₁ c₂ =>
      ckksRescale (P.q (ℓ + 1)) (P.q ℓ)
        (ckksMulRelin P.b (P.ksLen (ℓ + 1)) (rlk (ℓ + 1))
          (c₁.evalCt P rlk rotk inCt) (c₂.evalCt P rlk rotk inCt))
  | ℓ, .rotate c =>
      ckksRotate (two_pow_ne_zero m) P.b (P.ksLen ℓ) (rotk ℓ) (c.evalCt P rlk rotk inCt)
/-- Slot-magnitude bound propagated structurally through a `CKKSCircuit`. -/
@[expose] noncomputable def CKKSCircuit.plainBound {m : ℕ}
    (inMag : ℕ → ℕ → ℝ) : {ℓ : ℕ} → CKKSCircuit m ℓ → ℝ
  | _, .input ℓ idx => inMag ℓ idx
  | _, .add c₁ c₂ => c₁.plainBound inMag + c₂.plainBound inMag
  | _, .mulRescale c₁ c₂ => c₁.plainBound inMag * c₂.plainBound inMag
  | _, .rotate c => c.plainBound inMag
/-- Unscaled canonical-embedding error bound `‖σ(v) j - Δ ℓ * f(z) j‖ ≤ errorBound` propagated
structurally through a `CKKSCircuit`. -/
@[expose] noncomputable def CKKSCircuit.errorBound {m : ℕ} (P : CKKSLeveledParams m)
    (inMag : ℕ → ℕ → ℝ) : {ℓ : ℕ} → CKKSCircuit m ℓ → ℝ
  | _, .input _ _ => ((2 ^ m : ℕ) : ℝ) / 2 + P.freshBound
  | _, .add c₁ c₂ => c₁.errorBound P inMag + c₂.errorBound P inMag
  | ℓ, .mulRescale c₁ c₂ =>
      let dR : ℝ := (2 ^ m : ℕ)
      let E₁ := c₁.errorBound P inMag; let E₂ := c₂.errorBound P inMag
      let M₁ := c₁.plainBound inMag; let M₂ := c₂.plainBound inMag
      let E_ks := dR * (P.ksLen (ℓ + 1) : ℝ) * dR * (P.digitBound : ℝ) * (P.kskBound : ℝ)
      ((P.q ℓ : ℝ) / (P.q (ℓ + 1) : ℝ)) *
          (P.Δ (ℓ + 1) * M₁ * E₂ + P.Δ (ℓ + 1) * M₂ * E₁ + E₁ * E₂ + E_ks) +
        (dR / 2) * (1 + dR * (P.secretBound : ℝ))
  | ℓ, .rotate c =>
      let dR : ℝ := (2 ^ m : ℕ)
      c.errorBound P inMag + dR * (P.ksLen ℓ : ℝ) * dR * (P.digitBound : ℝ) * (P.kskBound : ℝ)
theorem CKKSCircuit.norm_evalPlain_le {m : ℕ} (hm : 2 ≤ m)
    (inputs : (ℓ : ℕ) → ℕ → Fin (2 ^ m / 2) → ℂ) (inMag : ℕ → ℕ → ℝ)
    (hin : ∀ ℓ idx j, ‖inputs ℓ idx j‖ ≤ inMag ℓ idx) :
    ∀ {ℓ : ℕ} (c : CKKSCircuit m ℓ) (j : Fin (2 ^ m / 2)),
      ‖c.evalPlain hm inputs j‖ ≤ c.plainBound inMag
  | _, .input ℓ idx, j => hin ℓ idx j
  | _, .add c₁ c₂, j => (norm_add_le _ _).trans
      (add_le_add (c₁.norm_evalPlain_le hm inputs inMag hin j)
        (c₂.norm_evalPlain_le hm inputs inMag hin j))
  | _, .mulRescale c₁ c₂, j => by
      simp only [CKKSCircuit.evalPlain, CKKSCircuit.plainBound, norm_mul]
      have h1 := c₁.norm_evalPlain_le hm inputs inMag hin j
      exact mul_le_mul h1 (c₂.norm_evalPlain_le hm inputs inMag hin j)
        (norm_nonneg _) ((norm_nonneg _).trans h1)
  | _, .rotate c, j => c.norm_evalPlain_le hm inputs inMag hin _
/-- Validity of evaluation keys (`rlk`, `rotk`) across all levels for a `CKKSLeveledParams`. -/
@[expose] def CKKSLeveledParams.ValidKeys {m : ℕ} (P : CKKSLeveledParams m)
    (s : Negacyclic ℤ (2 ^ m))
    (rlk rotk : (ℓ : ℕ) → RLWEKeySwitchKey (2 ^ m) (P.q ℓ) (P.ksLen ℓ)) : Prop :=
  (∀ i : Fin (2 ^ m), |s.coeffs i| ≤ P.secretBound) ∧
  (∀ ℓ, ∃ e_rlk : Fin (P.ksLen ℓ) → Negacyclic ℤ (2 ^ m),
    IsCKKSKSK P.b (castPoly (q := P.q ℓ) s) ((castPoly (q := P.q ℓ) s) ^ 2) (rlk ℓ) e_rlk ∧
    ∀ j i, |(e_rlk j).coeffs i| ≤ P.kskBound) ∧
  (∀ ℓ, ∃ e_rot : Fin (P.ksLen ℓ) → Negacyclic ℤ (2 ^ m),
    IsCKKSKSK P.b (castPoly (q := P.q ℓ) s)
      (galoisAutomorph (two_pow_ne_zero m) 5 ckksOddFive (castPoly (q := P.q ℓ) s))
      (rotk ℓ) e_rot ∧
    ∀ j i, |(e_rot j).coeffs i| ≤ P.kskBound)
/-- Validity of fresh input ciphertexts across all levels for a `CKKSLeveledParams`. -/
@[expose] def CKKSLeveledParams.ValidInputs {m : ℕ} (hm : 2 ≤ m) (P : CKKSLeveledParams m)
    (s : Negacyclic ℤ (2 ^ m)) (inputs : (ℓ : ℕ) → ℕ → Fin (2 ^ m / 2) → ℂ)
    (inCt : (ℓ : ℕ) → ℕ → RLWECt (2 ^ m) (P.q ℓ)) : Prop :=
  ∀ ℓ idx, ∃ e_in : Negacyclic ℤ (2 ^ m),
    rlwePhase (castPoly (q := P.q ℓ) s) (inCt ℓ idx) =
      castPoly (q := P.q ℓ) (ckksEncode hm (P.Δ ℓ) (inputs ℓ idx) + e_in) ∧
    ∀ j : Fin (2 ^ m / 2), ‖ckksEmbedInt (two_pow_ne_zero m) e_in j‖ ≤ P.freshBound
/-- Structural phase and canonical-embedding error invariant for `CKKSCircuit.evalCt`. -/
theorem ckks_circuit_eval_phase_and_error_le {m : ℕ} (hm : 2 ≤ m) (P : CKKSLeveledParams m)
    (s : Negacyclic ℤ (2 ^ m))
    (rlk rotk : (ℓ : ℕ) → RLWEKeySwitchKey (2 ^ m) (P.q ℓ) (P.ksLen ℓ))
    (inputs : (ℓ : ℕ) → ℕ → Fin (2 ^ m / 2) → ℂ) (inMag : ℕ → ℕ → ℝ)
    (inCt : (ℓ : ℕ) → ℕ → RLWECt (2 ^ m) (P.q ℓ))
    (hkeys : P.ValidKeys s rlk rotk) (hinCt : P.ValidInputs hm s inputs inCt)
    (hinMag : ∀ ℓ idx j, ‖inputs ℓ idx j‖ ≤ inMag ℓ idx) :
    ∀ {ℓ : ℕ} (c : CKKSCircuit m ℓ),
      ∃ v : Negacyclic ℤ (2 ^ m),
        rlwePhase (castPoly (q := P.q ℓ) s) (c.evalCt P rlk rotk inCt) =
          castPoly (q := P.q ℓ) v ∧
        ∀ j : Fin (2 ^ m / 2),
          ‖ckksEmbedInt (two_pow_ne_zero m) v j -
              (P.Δ ℓ : ℂ) * c.evalPlain hm inputs j‖ ≤ c.errorBound P inMag
  | ℓ, .input _ idx => by
      obtain ⟨e_in, hph, he_bd⟩ := hinCt ℓ idx
      refine ⟨ckksEncode hm (P.Δ ℓ) (inputs ℓ idx) + e_in, hph, fun j => ?_⟩
      simp only [CKKSCircuit.evalPlain, CKKSCircuit.errorBound, map_add, Pi.add_apply]
      rw [show ckksEmbedInt (two_pow_ne_zero m) (ckksEncode hm (P.Δ ℓ) (inputs ℓ idx)) j +
            ckksEmbedInt (two_pow_ne_zero m) e_in j - (P.Δ ℓ : ℂ) * inputs ℓ idx j =
          (ckksEmbedInt (two_pow_ne_zero m) (ckksEncode hm (P.Δ ℓ) (inputs ℓ idx)) j -
            (P.Δ ℓ : ℂ) * inputs ℓ idx j) + ckksEmbedInt (two_pow_ne_zero m) e_in j by ring]
      exact (norm_add_le _ _).trans
        (add_le_add (norm_ckksEmbedInt_encode_sub_le hm (P.Δ_pos ℓ) (inputs ℓ idx) j) (he_bd j))
  | ℓ, .add c₁ c₂ => by
      obtain ⟨v₁, hph₁, herr₁⟩ :=
        ckks_circuit_eval_phase_and_error_le hm P s rlk rotk inputs inMag inCt hkeys hinCt hinMag c₁
      obtain ⟨v₂, hph₂, herr₂⟩ :=
        ckks_circuit_eval_phase_and_error_le hm P s rlk rotk inputs inMag inCt hkeys hinCt hinMag c₂
      refine ⟨v₁ + v₂, by simp only [CKKSCircuit.evalCt, ckksAdd, rlwePhase_add, hph₁, hph₂,
        map_add], fun j => ?_⟩
      simp only [CKKSCircuit.evalPlain, CKKSCircuit.errorBound, map_add, Pi.add_apply]
      rw [show ckksEmbedInt (two_pow_ne_zero m) v₁ j + ckksEmbedInt (two_pow_ne_zero m) v₂ j -
            (P.Δ ℓ : ℂ) * (c₁.evalPlain hm inputs j + c₂.evalPlain hm inputs j) =
          (ckksEmbedInt (two_pow_ne_zero m) v₁ j - (P.Δ ℓ : ℂ) * c₁.evalPlain hm inputs j) +
          (ckksEmbedInt (two_pow_ne_zero m) v₂ j - (P.Δ ℓ : ℂ) * c₂.evalPlain hm inputs j) by ring]
      exact (norm_add_le _ _).trans (add_le_add (herr₁ j) (herr₂ j))
  | ℓ, .mulRescale c₁ c₂ => by
      let hd := two_pow_ne_zero m; have : NeZero (P.q (ℓ + 1)) := ⟨(P.q_pos (ℓ + 1)).ne'⟩
      obtain ⟨v₁, hph₁, herr₁⟩ :=
        ckks_circuit_eval_phase_and_error_le hm P s rlk rotk inputs inMag inCt hkeys hinCt hinMag c₁
      obtain ⟨v₂, hph₂, herr₂⟩ :=
        ckks_circuit_eval_phase_and_error_le hm P s rlk rotk inputs inMag inCt hkeys hinCt hinMag c₂
      obtain ⟨e_rlk, hrlk, he_rlk⟩ := hkeys.2.1 (ℓ + 1)
      let ct₁ := c₁.evalCt P rlk rotk inCt; let ct₂ := c₂.evalCt P rlk rotk inCt
      obtain ⟨hrel_ph, hrel_bd⟩ := ckksRelin_phase_and_noise_le P.b (P.ksLen (ℓ + 1)) P.digitBound
        P.kskBound (P.q_le_gadget (ℓ + 1)) P.hBu (castPoly (q := P.q (ℓ + 1)) s) (rlk (ℓ + 1))
        e_rlk hrlk he_rlk (ckksTensorMul ct₁ ct₂)
      let e_ks := ksNoise (polyDecomp P.b (P.ksLen (ℓ + 1)) (ct₁.1 * ct₂.1)) e_rlk
      let v_mul : Negacyclic ℤ (2 ^ m) := v₁ * v₂ + e_ks
      have hmul_ph : rlwePhase (castPoly (q := P.q (ℓ + 1)) s)
          (ckksMulRelin P.b (P.ksLen (ℓ + 1)) (rlk (ℓ + 1)) ct₁ ct₂) =
          castPoly (q := P.q (ℓ + 1)) v_mul := by
        rw [ckksMulRelin, hrel_ph, ckksQuadPhase_ckksTensorMul, hph₁, hph₂, ← map_mul, ← map_add]
        rfl
      obtain ⟨v', e_rs, hrs_ph, hrs_eq, _, hrs_emb⟩ :=
        ckksRescale_phase_error_le (q' := P.q ℓ) hd s hkeys.1 _ v_mul hmul_ph
      refine ⟨v', hrs_ph, fun j => ?_⟩
      let Δ₁ : ℝ := P.Δ (ℓ + 1); let r : ℝ := (P.q ℓ : ℝ) / (P.q (ℓ + 1) : ℝ)
      have hr_nn : 0 ≤ r := by positivity
      have hΔ₁_pos : 0 < Δ₁ := P.Δ_pos (ℓ + 1)
      have hM : ∀ c : CKKSCircuit m (ℓ + 1),
          ‖(Δ₁ : ℂ) * c.evalPlain hm inputs j‖ ≤ Δ₁ * c.plainBound inMag := fun c => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ₁_pos]
        exact mul_le_mul_of_nonneg_left (c.norm_evalPlain_le hm inputs inMag hinMag j) hΔ₁_pos.le
      have hmul_err : ‖ckksEmbedInt hd v_mul j - ((Δ₁ : ℂ) ^ 2) *
          (c₁.evalPlain hm inputs j * c₂.evalPlain hm inputs j)‖ ≤
          Δ₁ * c₁.plainBound inMag * c₂.errorBound P inMag +
          Δ₁ * c₂.plainBound inMag * c₁.errorBound P inMag +
          c₁.errorBound P inMag * c₂.errorBound P inMag +
          ((2 ^ m : ℕ) : ℝ) * (P.ksLen (ℓ + 1) : ℝ) * ((2 ^ m : ℕ) : ℝ) *
            (P.digitBound : ℝ) * (P.kskBound : ℝ) := by
        have h := norm_mul_approx_add_le (hM c₁) (hM c₂) (herr₁ j) (herr₂ j)
          (norm_ckksEmbedInt_ks_le hd e_ks hrel_bd j)
        convert h using 2; simp only [v_mul, map_add, map_mul, Pi.add_apply, Pi.mul_apply]; ring
      have hcastC : ∀ p : Negacyclic ℤ (2 ^ m), mapPoly (Int.castRingHom ℂ) p =
          mapPoly Complex.ofRealHom (mapPoly (Int.castRingHom ℝ) p) := fun p => by ext k; simp
      have hv'_emb : ckksEmbedInt hd v' j = (r : ℂ) * ckksEmbedInt hd v_mul j +
          canonicalEmbed (2 ^ m) hd (mapPoly Complex.ofRealHom e_rs) j := by
        simp only [ckksEmbedInt_apply, hcastC v', hrs_eq, map_add, mapPoly_smul,
          Complex.ofRealHom_eq_coe, canonicalEmbed_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, ← hcastC v_mul, r]
      have hstepC : (P.Δ ℓ : ℂ) = (r : ℂ) * (Δ₁ : ℂ) ^ 2 := by exact_mod_cast P.scale_step ℓ
      simp only [CKKSCircuit.evalPlain, CKKSCircuit.errorBound]
      rw [show ckksEmbedInt hd v' j - (P.Δ ℓ : ℂ) *
            (c₁.evalPlain hm inputs j * c₂.evalPlain hm inputs j) =
          (r : ℂ) * (ckksEmbedInt hd v_mul j -
            (Δ₁ : ℂ) ^ 2 * (c₁.evalPlain hm inputs j * c₂.evalPlain hm inputs j)) +
          canonicalEmbed (2 ^ m) hd (mapPoly Complex.ofRealHom e_rs) j by
        rw [hv'_emb, hstepC]; ring]
      refine (norm_add_le _ _).trans (add_le_add ?_ (hrs_emb j))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr_nn]
      exact mul_le_mul_of_nonneg_left hmul_err hr_nn
  | ℓ, .rotate c => by
      let hd := two_pow_ne_zero m; have : NeZero (P.q ℓ) := ⟨(P.q_pos ℓ).ne'⟩
      obtain ⟨v, hph, herr⟩ :=
        ckks_circuit_eval_phase_and_error_le hm P s rlk rotk inputs inMag inCt hkeys hinCt hinMag c
      obtain ⟨e_rot, hrot, he_rot⟩ := hkeys.2.2 ℓ
      obtain ⟨hks_ph, hks_bd⟩ := rlweAutomorphKS_phase hd P.b (P.ksLen ℓ) P.digitBound P.kskBound
        (P.q_le_gadget ℓ) P.hBu 5 ckksOddFive (castPoly (q := P.q ℓ) s) (rotk ℓ) e_rot hrot
        he_rot (c.evalCt P rlk rotk inCt)
      let e_ks := ksNoise (polyDecomp P.b (P.ksLen ℓ)
        (galoisAutomorph hd 5 ckksOddFive (c.evalCt P rlk rotk inCt).1)) e_rot
      refine ⟨galoisAutomorph hd 5 ckksOddFive v - e_ks,
        by rw [CKKSCircuit.evalCt, ckksRotate, hks_ph, hph, ← castPoly_galoisAutomorph, ← map_sub],
        fun j => ?_⟩
      let j' : Fin (2 ^ m / 2) := ⟨(j.val + 1) % (2 ^ m / 2), Nat.mod_lt _ (ckksHalfDim_pos hm)⟩
      simp only [CKKSCircuit.evalPlain, CKKSCircuit.errorBound, map_sub, Pi.sub_apply]
      rw [show ckksEmbedInt hd (galoisAutomorph hd 5 ckksOddFive v) j = ckksEmbedInt hd v j' by
          simp only [ckksEmbedInt_apply, mapPoly_galoisAutomorph, canonicalEmbed_automorph_five hm,
            j'],
        show ckksEmbedInt hd v j' - ckksEmbedInt hd e_ks j - (P.Δ ℓ : ℂ) * c.evalPlain hm inputs j'
          = (ckksEmbedInt hd v j' - (P.Δ ℓ : ℂ) * c.evalPlain hm inputs j') -
            ckksEmbedInt hd e_ks j by ring]
      exact (norm_sub_le _ _).trans (add_le_add (herr j')
        (norm_ckksEmbedInt_ks_le hd e_ks
          (fun i => by simpa only [Nat.cast_mul] using hks_bd i) j))
/-- **End-to-end CKKS approximate evaluation theorem**: evaluating any leveled `CKKSCircuit`
homomorphically and decrypting at level `ℓ` approximates `c.evalPlain hm inputs` to within
`c.errorBound P inMag / P.Δ ℓ` in every slot, whenever the total unscaled magnitude
`P.Δ ℓ * c.plainBound inMag + c.errorBound P inMag < P.q ℓ / 2` prevents modular wrap-around
(automatically verified via `abs_coeffs_int_le_of_ckksEmbedInt`). -/
theorem ckks_approx_eval_error_le {m ℓ : ℕ} (hm : 2 ≤ m) (P : CKKSLeveledParams m)
    (s : Negacyclic ℤ (2 ^ m))
    (rlk rotk : (k : ℕ) → RLWEKeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (inputs : (k : ℕ) → ℕ → Fin (2 ^ m / 2) → ℂ) (inMag : ℕ → ℕ → ℝ)
    (inCt : (k : ℕ) → ℕ → RLWECt (2 ^ m) (P.q k))
    (hkeys : P.ValidKeys s rlk rotk) (hinCt : P.ValidInputs hm s inputs inCt)
    (hinMag : ∀ k idx j, ‖inputs k idx j‖ ≤ inMag k idx) (c : CKKSCircuit m ℓ)
    (hnowrap : P.Δ ℓ * c.plainBound inMag + c.errorBound P inMag < (P.q ℓ : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    ‖ckksDecode (two_pow_ne_zero m) (P.Δ ℓ)
        (ckksCenterLiftPoly (rlwePhase (castPoly (q := P.q ℓ) s) (c.evalCt P rlk rotk inCt))) j -
      c.evalPlain hm inputs j‖ ≤ c.errorBound P inMag / P.Δ ℓ := by
  have : NeZero (P.q ℓ) := ⟨(P.q_pos ℓ).ne'⟩
  obtain ⟨v, hph, herr⟩ :=
    ckks_circuit_eval_phase_and_error_le hm P s rlk rotk inputs inMag inCt hkeys hinCt hinMag c
  have hv_emb : ∀ j' : Fin (2 ^ m / 2),
      ‖ckksEmbedInt (two_pow_ne_zero m) v j'‖ ≤
        P.Δ ℓ * c.plainBound inMag + c.errorBound P inMag := fun j' => by
    have hΔ_pos := P.Δ_pos ℓ
    have hpl : ‖(P.Δ ℓ : ℂ) * c.evalPlain hm inputs j'‖ ≤ P.Δ ℓ * c.plainBound inMag := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ_pos]
      exact mul_le_mul_of_nonneg_left (c.norm_evalPlain_le hm inputs inMag hinMag j') hΔ_pos.le
    rw [show ckksEmbedInt (two_pow_ne_zero m) v j' = (P.Δ ℓ : ℂ) * c.evalPlain hm inputs j' +
      (ckksEmbedInt (two_pow_ne_zero m) v j' - (P.Δ ℓ : ℂ) * c.evalPlain hm inputs j') by ring]
    exact (norm_add_le _ _).trans (add_le_add hpl (herr j'))
  have hB_nn : 0 ≤ P.Δ ℓ * c.plainBound inMag + c.errorBound P inMag :=
    (norm_nonneg _).trans (hv_emb ⟨0, ckksHalfDim_pos hm⟩)
  exact ckksDecrypt_approx_error_le (two_pow_ne_zero m) (P.Δ_pos ℓ) (castPoly s) _ v
    (c.evalPlain hm inputs) hph
    (fun i => (abs_coeffs_int_le_of_ckksEmbedInt hm v hB_nn hv_emb i).trans_lt hnowrap) herr j

/-! ## Section 5: IND-CPA Security of CKKS from Rank-1 `ModuleLWE` -/

/-- Identification of rank-1, single-sample `(1 × 1)` Module-LWE pairs with `RLWECt d q`. -/
@[expose] def ckksPairToCtEquiv (d q : ℕ) :
    (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) ≃ RLWECt d q where
  toFun p := (Negacyclic.ofCoeffs (p.1 0 0), Negacyclic.ofCoeffs (p.2 0))
  invFun ct := (Matrix.of fun _ _ => ct.1.coeffs, fun _ => ct.2.coeffs)
  left_inv p := Prod.ext (Matrix.ext fun i j => by fin_cases i; fin_cases j; rfl)
    (funext fun i => by fin_cases i; rfl)
  right_inv _ := rfl
/-- Shift an RLWE ciphertext `(a, b)` by an encoded plaintext `m`: `(a, b) ↦ (a, b + m)`. -/
@[expose] def ckksShiftCt {d q : ℕ} (m : Negacyclic (ZMod q) d) (ct : RLWECt d q) : RLWECt d q :=
  (ct.1, ct.2 + m)
/-- `ckksShiftCt m` is a bijection on `RLWECt d q` for any modulus `q`. -/
@[expose] def ckksShiftCtEquiv {d q : ℕ} (m : Negacyclic (ZMod q) d) : RLWECt d q ≃ RLWECt d q :=
  (Equiv.refl _).prodCongr (Equiv.addRight m)
/-- Lift a rank-1 `ModuleLWE` vector law to `Negacyclic (ZMod q) d`. -/
noncomputable abbrev ckksPolyLaw {d q : ℕ} (L : PMF (Fin 1 → Fin d → ZMod q)) :
    PMF (Negacyclic (ZMod q) d) := L.map fun v => Negacyclic.ofCoeffs (v 0)
/-- Distribution of a CKKS ciphertext `(a, a * s + e + castPoly m)` encrypting `m`. -/
@[expose] noncomputable def ckksCiphertextLaw {d q : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d)) (m : Negacyclic ℤ d) : PMF (RLWECt d q) := do
  let s ← secretLaw; let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d); let e ← errorLaw
  return (a, a * s + e + castPoly m)
/-- **CKKS-to-ModuleLWE law identity**: pushing forward rank-1 `ModuleLWE.sampleLaw` through
`(a, b) ↦ (a, b + castPoly m)` yields `ckksCiphertextLaw` for any modulus `q`. -/
theorem ckksCiphertextLaw_eq_moduleLWE_map {d q : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Fin 1 → Fin d → ZMod q)) (m : Negacyclic ℤ d) :
    ckksCiphertextLaw (ckksPolyLaw secretLaw) (ckksPolyLaw errorLaw) m =
      (ModuleLWE.sampleLaw secretLaw errorLaw).map
        (fun p => ckksShiftCt (castPoly m) (ckksPairToCtEquiv d q p)) := by
  let eMat : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) ≃ Negacyclic (ZMod q) d :=
    { toFun := fun A => Negacyclic.ofCoeffs (A 0 0)
      invFun := fun a => Matrix.of fun _ _ => a.coeffs
      left_inv := fun A => Matrix.ext fun i j => by fin_cases i; fin_cases j; rfl
      right_inv := fun _ => rfl }
  have hunif : (PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q))).map
      (fun A => Negacyclic.ofCoeffs (A 0 0)) = PMF.uniformOfFintype (Negacyclic (ZMod q) d) :=
    PMF.uniformOfFintype_map_equiv eMat
  unfold ckksCiphertextLaw ModuleLWE.sampleLaw; simp only [pmf_norm]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  rw [← hunif, PMF.bind_map]; dsimp only [Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun A =>
    congrArg (PMF.bind _) (funext fun e => congrArg PMF.pure ?_))
  have hsamp : Negacyclic.ofCoeffs (ModuleLWE.sample A s e 0) =
      Negacyclic.ofCoeffs (A 0 0) * Negacyclic.ofCoeffs (s 0) + Negacyclic.ofCoeffs (e 0) := by
    ext i; simp [ModuleLWE.sample, moduleSISMap]
  change (Negacyclic.ofCoeffs (A 0 0),
      Negacyclic.ofCoeffs (A 0 0) * Negacyclic.ofCoeffs (s 0) + Negacyclic.ofCoeffs (e 0) +
        castPoly m) =
    (Negacyclic.ofCoeffs (A 0 0), Negacyclic.ofCoeffs (ModuleLWE.sample A s e 0) + castPoly m)
  rw [hsamp]
/-- **Concrete two-message CKKS IND-CPA advantage bound from rank-1 `ModuleLWE`**: valid for any
modulus `q` and arbitrary secret/error distributions (including short ternary secrets). -/
theorem ckks_indcpa_advantage_le {d q : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Fin 1 → Fin d → ZMod q)) (m₀ m₁ : Negacyclic ℤ d)
    (D : RLWECt d q → ProbComp Bool) :
    Game.advantage
        ((ckksCiphertextLaw (ckksPolyLaw secretLaw) (ckksPolyLaw errorLaw) m₀).bind fun ct =>
          ProbComp.eval (D ct))
        ((ckksCiphertextLaw (ckksPolyLaw secretLaw) (ckksPolyLaw errorLaw) m₁).bind fun ct =>
          ProbComp.eval (D ct)) ≤
      ModuleLWE.advantage secretLaw errorLaw (fun A b =>
        D (ckksShiftCt (castPoly m₀) (ckksPairToCtEquiv d q (A, b)))) +
      ModuleLWE.advantage secretLaw errorLaw (fun A b =>
        D (ckksShiftCt (castPoly m₁) (ckksPairToCtEquiv d q (A, b)))) := by
  have hgame (m : Negacyclic ℤ d) :
      (ckksCiphertextLaw (ckksPolyLaw secretLaw) (ckksPolyLaw errorLaw) m).bind
          (fun ct => ProbComp.eval (D ct)) =
        ModuleLWE.realGame secretLaw errorLaw (fun A b =>
          D (ckksShiftCt (castPoly m) (ckksPairToCtEquiv d q (A, b)))) := by
    rw [ckksCiphertextLaw_eq_moduleLWE_map]
    simp only [ModuleLWE.realGame, ModuleLWE.eval_realExperiment, ModuleLWE.sampleLaw, pmf_norm]
    congr 1 with s : 1; rw [PMF.bind_comm]
  have hrand (m : Negacyclic ℤ d) :
      (PMF.uniformOfFintype (RLWECt d q)).bind (fun ct => ProbComp.eval (D ct)) =
        ModuleLWE.randomGame (fun A b =>
          D (ckksShiftCt (castPoly m) (ckksPairToCtEquiv d q (A, b)))) := by
    have hunif : (PMF.uniformOfFintype
        (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q))).map
          (fun p => ckksShiftCt (castPoly m) (ckksPairToCtEquiv d q p)) =
        PMF.uniformOfFintype (RLWECt d q) :=
      PMF.uniformOfFintype_map_equiv ((ckksPairToCtEquiv d q).trans (ckksShiftCtEquiv _))
    rw [← hunif, PMF.bind_map, ModuleLWE.randomGame_eq]; rfl
  rw [hgame m₀, hgame m₁]
  refine (Game.advantage_triangle _
    ((PMF.uniformOfFintype (RLWECt d q)).bind fun ct => ProbComp.eval (D ct)) _).trans ?_
  nth_rw 1 [hrand m₀]; rw [hrand m₁, Game.advantage_comm (ModuleLWE.randomGame _)]; rfl

/-! ## Section 6: Concrete Non-Vacuity Witness (`d = 4`, `2` Slots) -/

/-- Concrete `d = 4` (`m = 2`, `2` complex slots) leveled CKKS parameters with constant scale
`Δ = 1000`, modulus chain `q ℓ = 10 ^ 7 * 1000 ^ ℓ`, base `2 ^ 6 = 64`, `ksLen ℓ = 4 + 2 * ℓ`,
`secretBound = 1`, `kskBound = 1`, and fresh noise bound `freshBound = 4`. -/
@[expose] noncomputable def ckksWitnessParams : CKKSLeveledParams 2 where
  q ℓ := 10 ^ 7 * 1000 ^ ℓ
  q_pos _ := by positivity
  Δ _ := 1000
  Δ_pos _ := by norm_num
  scale_step ℓ := by
    have hpos : (0 : ℝ) < (10 ^ 7 : ℝ) * (1000 : ℝ) ^ ℓ := by positivity
    push_cast [pow_succ]; field_simp [hpos.ne']
  b := 6
  ksLen ℓ := 4 + 2 * ℓ
  q_le_gadget ℓ := by
    calc 10 ^ 7 * 1000 ^ ℓ ≤ 2 ^ 24 * (2 ^ 12) ^ ℓ :=
          Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) ℓ)
      _ = 2 ^ ((4 + 2 * ℓ) * 6) := by rw [← pow_mul, ← pow_add]; congr 1; ring
  digitBound := 64
  hBu := by decide
  kskBound := 1
  secretBound := 1
  freshBound := 4
/-- Witness secret key `s = 1 - X^2 + X^3` for `d = 4`. -/
@[expose] def ckksWitnessS : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, 0, -1, 1]
/-- Witness small error polynomial `e = 1 - X^2` for `d = 4`. -/
@[expose] def ckksWitnessE : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, 0, -1, 0]
/-- Witness public mask polynomial at level `ℓ` for `d = 4`. -/
@[expose] noncomputable def ckksWitnessA (ℓ : ℕ) :
    Negacyclic (ZMod (ckksWitnessParams.q ℓ)) (2 ^ 2) := Negacyclic.ofCoeffs ![3, 5, 7, 11]
/-- First 2-slot complex input vector `[1, i]` for the `d = 4` witness. -/
@[expose] noncomputable def ckksWitnessZ₀ : Fin (2 ^ 2 / 2) → ℂ := ![1, Complex.I]
/-- Second 2-slot complex input vector `[1/2, -1/2]` for the `d = 4` witness. -/
@[expose] noncomputable def ckksWitnessZ₁ : Fin (2 ^ 2 / 2) → ℂ := ![(1 / 2 : ℂ), -(1 / 2 : ℂ)]
/-- Third 2-slot complex input vector `[1, -1]` for the `d = 4` witness. -/
@[expose] noncomputable def ckksWitnessZ₂ : Fin (2 ^ 2 / 2) → ℂ := ![1, -1]
/-- Indexed input table for the `d = 4` leveled CKKS witness circuit. -/
@[expose] noncomputable def ckksWitnessInputs (idx : ℕ) : Fin (2 ^ 2 / 2) → ℂ :=
  match idx with | 0 => ckksWitnessZ₀ | 1 => ckksWitnessZ₁ | _ => ckksWitnessZ₂
/-- Fresh encrypted input ciphertexts for the `d = 4` witness circuit. -/
@[expose] noncomputable def ckksWitnessInCt :
    (ℓ : ℕ) → ℕ → RLWECt (2 ^ 2) (ckksWitnessParams.q ℓ) := fun ℓ idx =>
  ckksEncrypt (castPoly (q := ckksWitnessParams.q ℓ) ckksWitnessS) (ckksWitnessA ℓ)
    (ckksEncode le_rfl (ckksWitnessParams.Δ ℓ) (ckksWitnessInputs idx)) ckksWitnessE
/-- Relinearization keys (`s^2 → s`) across all levels for the `d = 4` witness. -/
@[expose] noncomputable def ckksWitnessRlk :
    (ℓ : ℕ) → RLWEKeySwitchKey (2 ^ 2) (ckksWitnessParams.q ℓ) (ckksWitnessParams.ksLen ℓ) :=
  fun ℓ j =>
    let s' := castPoly (q := ckksWitnessParams.q ℓ) ckksWitnessS
    (ckksWitnessA ℓ, ckksWitnessA ℓ * s' +
      (2 ^ (j.val * ckksWitnessParams.b) : ZMod (ckksWitnessParams.q ℓ)) • s' ^ 2 +
      castPoly (q := ckksWitnessParams.q ℓ) ckksWitnessE)
/-- Rotation keys (`τ_5(s) → s`) across all levels for the `d = 4` witness. -/
@[expose] noncomputable def ckksWitnessRotk :
    (ℓ : ℕ) → RLWEKeySwitchKey (2 ^ 2) (ckksWitnessParams.q ℓ) (ckksWitnessParams.ksLen ℓ) :=
  fun ℓ j =>
    let s' := castPoly (q := ckksWitnessParams.q ℓ) ckksWitnessS
    (ckksWitnessA ℓ, ckksWitnessA ℓ * s' +
      (2 ^ (j.val * ckksWitnessParams.b) : ZMod (ckksWitnessParams.q ℓ)) •
        galoisAutomorph (two_pow_ne_zero 2) 5 ckksOddFive s' +
      castPoly (q := ckksWitnessParams.q ℓ) ckksWitnessE)
/-- Concrete non-vacuity witness at `d = 4 = 2 ^ 2` (`d / 2 = 2` slots, `5^0 = 1, 5^1 = 5 mod 8`),
verifying:
1. `canonicalEmbed_automorph_five` swaps slots `j = 0 ↔ j = 1`;
2. `ckksDecode_encode_error_le` bounds encode-decode error at `Δ = 1000` by `1 / 500`;
3. `ckks_approx_eval_error_le` evaluates the concrete `add + mul + relin + rescale` circuit
   `(z₀ + z₁) * z₂` with explicit ternary secret, non-zero fresh/KSK noise, and final slotwise
   decryption error `≤ 1 / 20`. -/
theorem witness_ckks_d4 :
    let hd := two_pow_ne_zero 2
    let p : Negacyclic ℂ (2 ^ 2) := Negacyclic.ofCoeffs ![1, 2, -1, 3]
    let c : CKKSCircuit 2 0 := .mulRescale (.add (.input 1 0) (.input 1 1)) (.input 1 2)
    (canonicalEmbed (2 ^ 2) hd (galoisAutomorph hd 5 ckksOddFive p) ⟨0, by decide⟩ =
        canonicalEmbed (2 ^ 2) hd p ⟨1, by decide⟩ ∧
      canonicalEmbed (2 ^ 2) hd (galoisAutomorph hd 5 ckksOddFive p) ⟨1, by decide⟩ =
        canonicalEmbed (2 ^ 2) hd p ⟨0, by decide⟩) ∧
    (∀ j : Fin (2 ^ 2 / 2),
      ‖ckksDecode hd 1000 (ckksEncode le_rfl 1000 ckksWitnessZ₀) j - ckksWitnessZ₀ j‖ ≤ 1 / 500) ∧
    (∀ j : Fin (2 ^ 2 / 2),
      ‖ckksDecode hd (ckksWitnessParams.Δ 0)
          (ckksCenterLiftPoly (rlwePhase (castPoly (q := ckksWitnessParams.q 0) ckksWitnessS)
            (c.evalCt ckksWitnessParams ckksWitnessRlk ckksWitnessRotk ckksWitnessInCt))) j -
        (ckksWitnessZ₀ j + ckksWitnessZ₁ j) * ckksWitnessZ₂ j‖ ≤ 1 / 20) := by
  dsimp only
  refine ⟨⟨?_, ?_⟩, fun j => ?_, fun j => ?_⟩
  · simpa using canonicalEmbed_automorph_five (m := 2) le_rfl
      (Negacyclic.ofCoeffs ![1, 2, -1, 3]) ⟨0, by decide⟩
  · simpa using canonicalEmbed_automorph_five (m := 2) le_rfl
      (Negacyclic.ofCoeffs ![1, 2, -1, 3]) ⟨1, by decide⟩
  · exact (ckksDecode_encode_error_le (m := 2) le_rfl (by norm_num : (0 : ℝ) < 1000)
      ckksWitnessZ₀ j).trans (by norm_num)
  · have hs_bd : ∀ i : Fin (2 ^ 2), |ckksWitnessS.coeffs i| ≤ (1 : ℕ) := fun i => by
      fin_cases i <;> decide
    have he_bd : ∀ i : Fin (2 ^ 2), |ckksWitnessE.coeffs i| ≤ (1 : ℕ) := fun i => by
      fin_cases i <;> decide
    have hkeys : ckksWitnessParams.ValidKeys ckksWitnessS ckksWitnessRlk ckksWitnessRotk :=
      ⟨hs_bd, fun _ => ⟨fun _ => ckksWitnessE,
          fun _ => by simp only [ckksWitnessRlk, rlwePhase]; ring, fun _ i => he_bd i⟩,
        fun _ => ⟨fun _ => ckksWitnessE,
          fun _ => by simp only [ckksWitnessRotk, rlwePhase]; ring, fun _ i => he_bd i⟩⟩
    have hinCt : ckksWitnessParams.ValidInputs (m := 2) le_rfl ckksWitnessS
        (fun _ => ckksWitnessInputs) ckksWitnessInCt := fun ℓ idx =>
      ⟨ckksWitnessE, rlwePhase_ckksEncrypt _ _ _ _, fun j' => by
        have h := norm_ckksEmbedInt_le (two_pow_ne_zero 2) ckksWitnessE (B := 1)
          (fun i => by exact_mod_cast he_bd i) j'
        norm_num at h ⊢; exact h⟩
    have hinMag : ∀ (_ℓ : ℕ) idx (j' : Fin (2 ^ 2 / 2)), ‖ckksWitnessInputs idx j'‖ ≤ (1 : ℝ) :=
      fun _ idx j' => match idx with
        | 0 => by fin_cases j' <;> simp [ckksWitnessInputs, ckksWitnessZ₀]
        | 1 => by fin_cases j' <;> (simp [ckksWitnessInputs, ckksWitnessZ₁]; norm_num)
        | _ + 2 => by fin_cases j' <;> simp [ckksWitnessInputs, ckksWitnessZ₂]
    let c : CKKSCircuit 2 0 := .mulRescale (.add (.input 1 0) (.input 1 1)) (.input 1 2)
    have hnowrap : ckksWitnessParams.Δ 0 * c.plainBound (fun _ _ => 1) +
        c.errorBound ckksWitnessParams (fun _ _ => 1) < (ckksWitnessParams.q 0 : ℝ) / 2 := by
      simp only [c, ckksWitnessParams, CKKSCircuit.plainBound, CKKSCircuit.errorBound]; norm_num
    have herr_le : c.errorBound ckksWitnessParams (fun _ _ => 1) / ckksWitnessParams.Δ 0 ≤
        1 / 20 := by
      simp only [c, ckksWitnessParams, CKKSCircuit.plainBound, CKKSCircuit.errorBound]; norm_num
    exact (ckks_approx_eval_error_le le_rfl ckksWitnessParams ckksWitnessS ckksWitnessRlk
      ckksWitnessRotk (fun _ => ckksWitnessInputs) (fun _ _ => 1) ckksWitnessInCt hkeys hinCt
      hinMag c hnowrap j).trans herr_le

end PaperLib.InformationTheory.Cryptography.RingLWE
