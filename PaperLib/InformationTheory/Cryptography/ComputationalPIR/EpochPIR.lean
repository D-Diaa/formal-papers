/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Crypto.Computational.LWE.Module
public import CslibFrontier.Foundations.Algebra.Negacyclic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import PaperLib.InformationTheory.Cryptography.ComputationalPIR.ReInsPIRe
public import PaperLib.InformationTheory.Cryptography.ComputationalPIR.VReInsPIRe
public import PaperLib.InformationTheory.Cryptography.RingLWE.AutomorphismKeySwitch
public import PaperLib.InformationTheory.Cryptography.RingLWE.BFV
public import PaperLib.InformationTheory.Cryptography.RingLWE.CoeffExpansion
public import PaperLib.InformationTheory.Cryptography.RingLWE.InspiRING

import CslibFrontier.Languages.Probabilistic.Repeat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# EpochPIR: Rotated Secrets, Bivariate Hint Products, Hint Rounding, `Col`, and `RowSelector`

Formalizes the algebraic and correctness core of EpochPIR (Mahdavi–Patel–Seo–Yeo '26,
ePrint 2026/3025) over `Negacyclic (ZMod q) d` and `Negacyclic (ZMod Q) d'` built on top of
`RingLWE.CoeffExpansion` (`E1`), `RingLWE.InspiRING` (`M7`), `ComputationalPIR.ReInsPIRe` (`M8`),
and `ComputationalPIR.VReInsPIRe` (`M9`):

1. **Rotated Secrets & Hint-Product Transpose**
   (`epochSecret`, `mul_rotMatrix_row_eq_negacyclicRev`)
   (§3.1, Lemma 3.1): defines the `k`-th rotated secret `X^k * s mod (X^d + 1)` and proves that
   row `r` of `A * rotMatrix s.coeffs` equals `(ofCoeffs (A r) * negacyclicRev s.coeffs).coeffs`,
   reducing `d` correlated SimplePIR queries to a single rank-1 Module-LWE sample of `m` rows.
2. **Bivariate Negacyclic Hint Products (`hintKernel`, `hintProduct`,
   `hintProduct_eq_bivariateNegacyclicMul`, `hintProduct_phase_and_noise_le`)** (§3.2, Lemma 3.4
   & §3.5 `w ∣ d` windowed slice): realizes all `d` encrypted hint products simultaneously as
   one product in `Negacyclic (Negacyclic (ZMod Q) d') d`, proves exact `w ∣ d` windowed slicing,
   and proves the BFV hint-product noise bound `(Q % q') * d * B_s + d * d' * (q' / 2) * B_ϵ`.
3. **Hint Rounding & Column Selector `Col` (`roundHint`, `roundAns`, `hintRounding_error_le`,
   `colSelect`, `colSelect_phase_and_noise_le`)** (§3.3, Lemma A.1 & Lemma 3.5): divides `H` and
   `ans` by `2^r` (`q' = q / 2^r`, `p ∣ q'`) with error
   `‖η_k‖_∞ ≤ ‖D *ᵥ e_k‖_∞ / 2^r + (1 + ‖s‖_1) / 2`, and subtracts `W_{b,k}` from
   `Δ_{q'} • ans'^{(b)}_k` to obtain a BFV encryption of column `D^{(b)}[:, j]` with noise
   `‖e_Col‖_∞ ≤ Δ_{q'} * ‖η_k‖_∞ + ‖ϵ_W‖_∞ + (Q % q')`.
4. **Pluggable `RowSelector` & Concrete `cmuxRowSelector` (`RowSelector`, `cmuxRowSelector`,
   `cmuxRowSelector_correct`)** (§3.4, Def 3.7): modular interface for row selection over `B`
   blocks of `d'` rows, instantiated via `M9`'s `cmuxTree` + `monomialFold` + `M8`'s
   `asymModSwitch`.

## References
* R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *EpochPIR: Low Amortized Communication
  PIR at Near-Optimal Throughput*, IACR Cryptology ePrint Archive, Report 2026/3025
  (https://eprint.iacr.org/2026/3025).
* A. Henzinger, M. M. Hong, H. Corrigan-Gibbs, S. Meiklejohn, and V. Vaikuntanathan,
  *One Server for the Price of Two: Simple and Fast Single-Server Private Information Retrieval*,
  USENIX Security 2023, pp. 3889–3905.
* S. Angel, H. Chen, K. Laine, and S. Setty, *PIR with Compressed Queries and Amortized Query
  Processing*, IEEE S&P 2018, pp. 962–979 (doi:10.1109/SP.2018.00062).
* R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *InsPIRe: Communication-Efficient PIR with
  Server-Side Preprocessing*, IEEE S&P 2026, pp. 1463–1482 (doi:10.1109/SP63933.2026.00061).
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ComputationalPIR

open PaperLib.InformationTheory.Cryptography.RingLWE
open Cslib Cslib.Crypto Probability
open scoped BigOperators Matrix

/-! ## Section 1: §3.1 Rotated Secrets and Hint-Product Transpose Identity (Lemma 3.1) -/

/-- The `k`-th rotated epoch secret `X^k * s mod (X^d + 1)` as a coefficient vector `Fin d → R`.
This is column `k` of `rotMatrix s.coeffs`. -/
@[expose] def epochSecret {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0)
    (s : Negacyclic R d) (k : Fin d) : Fin d → R :=
  (negacyclicMonomial hd k.val * s).coeffs

/-- Entry `i` of `epochSecret hd s k` equals `rotMatrix s.coeffs i k`. -/
theorem epochSecret_eq_rotMatrix_col {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0)
    (s : Negacyclic R d) (i k : Fin d) :
    epochSecret hd s k i = rotMatrix s.coeffs i k := by
  rw [epochSecret, mul_comm, Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single k]
  · simp [coeffs_negacyclicMonomial, Nat.mod_eq_of_lt k.isLt, Nat.div_eq_of_lt k.isLt]
  · intro j _ hjk
    have hne : k.val % d ≠ j.val := by
      rw [Nat.mod_eq_of_lt k.isLt]
      exact fun h => hjk (Fin.ext h.symm)
    simp [coeffs_negacyclicMonomial, hne]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Entrywise absolute value of `epochSecret hd s k` over `ℤ` is bounded by `‖s‖_∞`. -/
theorem abs_epochSecret_le {d B_s : ℕ} (hd : d ≠ 0) {s : Negacyclic ℤ d}
    (hs : ∀ i : Fin d, |s.coeffs i| ≤ B_s) (k i : Fin d) :
    |epochSecret hd s k i| ≤ B_s := by
  rw [epochSecret_eq_rotMatrix_col]
  exact abs_rotMatrix_le hs i k

/-- Reducing `epochSecret` modulo `q'` commutes with `castPoly` / coefficient reduction. -/
theorem epochSecret_mapPoly {R S : Type*} [CommRing R] [CommRing S] {d : ℕ} (hd : d ≠ 0)
    (f : R →+* S) (s : Negacyclic R d) (k i : Fin d) :
    f (epochSecret hd s k i) = epochSecret hd (mapPoly f s) k i := by
  simp only [epochSecret, ← mapPoly_negacyclicMonomial f hd k.val, ← map_mul, coeffs_mapPoly]

/-- `rotMatrix (negacyclicRev a).coeffs` is the matrix transpose `(rotMatrix a)ᵀ` for any
coefficient ring `R`. -/
theorem rotMatrix_negacyclicRev_eq_transpose {R : Type*} [Ring R] {d : ℕ} (a : Fin d → R) :
    rotMatrix (negacyclicRev a).coeffs = (rotMatrix a)ᵀ := by
  ext k j
  simp only [Matrix.transpose_apply, rotMatrix, Matrix.of_apply, coeffs_negacyclicRev]
  by_cases hjk : j.val ≤ k.val
  · rw [dite_eq_left hjk]
    by_cases hkj : k.val ≤ j.val
    · have hjk_eq : j.val = k.val := le_antisymm hjk hkj
      have h0 : k.val - j.val = 0 := by omega
      rw [dite_eq_left h0, dite_eq_left hkj]
      exact congrArg a (Fin.ext (by dsimp; omega))
    · have hne0 : k.val - j.val ≠ 0 := by omega
      rw [dite_eq_right hne0, dite_eq_right hkj]
      exact congrArg (fun x => -a x) (Fin.ext (by dsimp; omega))
  · have hkj : k.val ≤ j.val := by omega
    have hne0 : d + k.val - j.val ≠ 0 := by omega
    rw [dite_eq_right hjk, dite_eq_right hne0, dite_eq_left hkj, neg_neg]
    exact congrArg a (Fin.ext (by dsimp; omega))

/-- Every column `k` of `rotMatrix s.coeffs` over `ℤ` is a signed permutation of `s.coeffs`,
so its `ℓ₁` norm equals `‖s‖₁ = ∑ i, |s.coeffs i|`. -/
theorem sum_abs_epochSecret_eq {d : ℕ} (hd : d ≠ 0) (s : Negacyclic ℤ d) (k : Fin d) :
    ∑ i : Fin d, |epochSecret hd s k i| = ∑ i : Fin d, |s.coeffs i| := by
  have hrow : ∑ i : Fin d, |epochSecret hd s k i| =
      ∑ i : Fin d, |rotMatrix (negacyclicRev s.coeffs).coeffs k i| := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [epochSecret_eq_rotMatrix_col, rotMatrix_negacyclicRev_eq_transpose]
    rfl
  rw [hrow, sum_abs_rotMatrix_apply]
  let revFinFn : Fin d → Fin d := fun i =>
    if h : i.val = 0 then ⟨0, Nat.pos_of_ne_zero hd⟩
    else ⟨d - i.val, Nat.sub_lt (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero h)⟩
  have hrev_inv : Function.Involutive revFinFn := fun i => by
    ext; dsimp [revFinFn]
    have hi_lt := i.isLt
    by_cases h0 : i.val = 0
    · simp [h0]
    · have h1 : d - i.val ≠ 0 := by omega
      simp [h0, h1]; omega
  let revFin : Fin d ≃ Fin d := hrev_inv.toPerm revFinFn
  rw [← revFin.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [revFin, revFinFn, Function.Involutive.coe_toPerm]
  have hi_lt := i.isLt
  by_cases h0 : i.val = 0
  · have hz : (⟨0, Nat.pos_of_ne_zero hd⟩ : Fin d) = i := Fin.ext h0.symm
    rw [dite_eq_left h0, hz, coeffs_negacyclicRev, dite_eq_left h0]
  · have h1 : (⟨d - i.val, Nat.sub_lt (Nat.pos_of_ne_zero hd)
        (Nat.pos_of_ne_zero h0)⟩ : Fin d).val ≠ 0 := by dsimp; omega
    have hidx : (⟨d - (⟨d - i.val, Nat.sub_lt (Nat.pos_of_ne_zero hd)
        (Nat.pos_of_ne_zero h0)⟩ : Fin d).val, by omega⟩ : Fin d) = i :=
      Fin.ext (by dsimp; omega)
    rw [dite_eq_right h0, coeffs_negacyclicRev, dite_eq_right h1, hidx, abs_neg]

/-- **EpochPIR Lemma 3.1 (`mul_rotMatrix_row_eq_negacyclicRev`)**: for any matrix
`A : Matrix (Fin m) (Fin d) R`, row `r : Fin m`, and query column `k : Fin d`,
`(A * rotMatrix s.coeffs) r k = (Negacyclic.ofCoeffs (A r) * negacyclicRev s.coeffs).coeffs k`. -/
theorem mul_rotMatrix_row_eq_negacyclicRev {R : Type*} [CommRing R] {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) R) (s : Negacyclic R d) (r : Fin m) (k : Fin d) :
    (A * rotMatrix s.coeffs) r k =
      (Negacyclic.ofCoeffs (A r) * negacyclicRev s.coeffs).coeffs k := by
  rw [mul_comm (Negacyclic.ofCoeffs (A r)) (negacyclicRev s.coeffs), Negacyclic.coeffs_mul,
    negacyclicMul, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rotMatrix_negacyclicRev_eq_transpose, Matrix.transpose_apply, Negacyclic.coeffs_ofCoeffs,
    mul_comm]

/-- Matrix-vector product `A *ᵥ epochSecret hd s k` at row `r` equals `(A * rotMatrix s.coeffs) r k`
and hence `(Negacyclic.ofCoeffs (A r) * negacyclicRev s.coeffs).coeffs k`. -/
theorem mulVec_epochSecret_eq_negacyclicRev {R : Type*} [CommRing R] {m d : ℕ} (hd : d ≠ 0)
    (A : Matrix (Fin m) (Fin d) R) (s : Negacyclic R d) (r : Fin m) (k : Fin d) :
    (A *ᵥ epochSecret hd s k) r =
      (Negacyclic.ofCoeffs (A r) * negacyclicRev s.coeffs).coeffs k := by
  rw [← mul_rotMatrix_row_eq_negacyclicRev A s r k, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [epochSecret_eq_rotMatrix_col]

/-! ## Section 2: §3.2 Bivariate Negacyclic Hint Products (Lemma 3.4 & §3.5 Windowing) -/

/-- Extended negacyclic hint kernel `hintKernel hd H b t : Negacyclic ℤ d'` for block `b : Fin B`:
takes centered lifts `(H b i (t % d)).valMinAbs` negated by `(-1) ^ (t / d)`. -/
@[expose] def hintKernel {B d' d q_hint : ℕ} (hd : d ≠ 0)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (t : ℕ) : Negacyclic ℤ d' :=
  (-1 : ℤ) ^ (t / d) •
    Negacyclic.ofCoeffs fun i : Fin d' =>
      (H b i ⟨t % d, Nat.mod_lt t (Nat.pos_of_ne_zero hd)⟩).valMinAbs

@[simp] theorem coeffs_hintKernel {B d' d q_hint : ℕ} (hd : d ≠ 0)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (t : ℕ) (i : Fin d') :
    (hintKernel hd H b t).coeffs i =
      (-1 : ℤ) ^ (t / d) * (H b i ⟨t % d, Nat.mod_lt t (Nat.pos_of_ne_zero hd)⟩).valMinAbs := rfl

/-- Shifting `t` by `d` negates `hintKernel hd H b t`:
`hintKernel hd H b (t + d) = -hintKernel hd H b t`. -/
theorem hintKernel_add_d {B d' d q_hint : ℕ} (hd : d ≠ 0)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (t : ℕ) :
    hintKernel hd H b (t + d) = -hintKernel hd H b t := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  ext i
  simp only [coeffs_hintKernel, Negacyclic.coeffs_neg, Pi.neg_apply,
    Nat.add_div_right t hd_pos, Nat.add_mod_right, pow_succ]
  ring

/-- Every coefficient of `hintKernel hd H b t` has absolute value at most `q_hint / 2`. -/
theorem abs_hintKernel_le {B d' d q_hint : ℕ} [NeZero q_hint] (hd : d ≠ 0)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (t : ℕ) (i : Fin d') :
    |(hintKernel hd H b t).coeffs i| ≤ (q_hint / 2 : ℕ) := by
  rw [coeffs_hintKernel, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    ← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr (ZMod.natAbs_valMinAbs_le _)

/-- Multiply an RLWE ciphertext `(a, b)` by a polynomial `p : Negacyclic (ZMod Q) d'`. -/
@[expose] def rlwePolyMul {d' Q : ℕ} (p : Negacyclic (ZMod Q) d') (ct : RLWECt d' Q) :
    RLWECt d' Q :=
  (p * ct.1, p * ct.2)

/-- `rlwePolyMul p ct` scales the decryption phase by `p`. -/
@[simp] theorem rlwePhase_rlwePolyMul {d' Q : ℕ} (z p : Negacyclic (ZMod Q) d')
    (ct : RLWECt d' Q) :
    rlwePhase z (rlwePolyMul p ct) = p * rlwePhase z ct :=
  rlwePhase_mul_const z p ct

/-- Bivariate-ready hint product `W_{b, k} := ∑ j : Fin d, hintKernel H b (j + k) * K j` over
`RLWECt d' Q`. -/
@[expose] def hintProduct {B d' d q_hint Q : ℕ} (hd : d ≠ 0) (K : Fin d → RLWECt d' Q)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (k : Fin d) : RLWECt d' Q :=
  ∑ j : Fin d, rlwePolyMul (castPoly (hintKernel hd H b (j.val + k.val))) (K j)

/-- Packed hint polynomial `H_b ∈ Negacyclic (Negacyclic (ZMod Q) d') d` whose `t`-th outer
coefficient is `castPoly (hintKernel hd H b t.val)`. -/
@[expose] def hintBivariatePoly {B d' d q_hint Q : ℕ} (hd : d ≠ 0)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) :
    Negacyclic (Negacyclic (ZMod Q) d') d :=
  Negacyclic.ofCoeffs fun t : Fin d => castPoly (hintKernel hd H b t.val)

private theorem sum_negacyclicRev_mul_eq_hintKernel {B d' d q_hint Q : ℕ} (hd : d ≠ 0)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (f : Fin d → Negacyclic (ZMod Q) d')
    (k : Fin d) :
    (hintBivariatePoly (Q := Q) hd H b * negacyclicRev f).coeffs k =
      ∑ j : Fin d, castPoly (q := Q) (hintKernel hd H b (j.val + k.val)) * f j := by
  let revFn : Fin d → Fin d := fun j =>
    if h : j.val = 0 then ⟨0, Nat.pos_of_ne_zero hd⟩
    else ⟨d - j.val, Nat.sub_lt (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero h)⟩
  have hrev_inv : Function.Involutive revFn := fun j => by
    ext; dsimp [revFn]
    have hj_lt := j.isLt
    by_cases h0 : j.val = 0
    · simp [h0]
    · have h1 : d - j.val ≠ 0 := by omega
      simp [h0, h1]; omega
  let revIdx : Fin d ≃ Fin d := hrev_inv.toPerm revFn
  rw [Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct, ← revIdx.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj_lt := j.isLt
  have hk_lt := k.isLt
  simp only [revIdx, revFn, Function.Involutive.coe_toPerm, rotMatrix, Matrix.of_apply,
    hintBivariatePoly, Negacyclic.coeffs_ofCoeffs, coeffs_negacyclicRev]
  by_cases hj0 : j.val = 0
  · have h0_eq : (⟨0, Nat.pos_of_ne_zero hd⟩ : Fin d) = j := Fin.ext hj0.symm
    rw [dite_eq_left hj0,
      dite_eq_left (by simp : (⟨0, Nat.pos_of_ne_zero hd⟩ : Fin d).val ≤ k.val),
      dite_eq_left (by simp : (⟨0, Nat.pos_of_ne_zero hd⟩ : Fin d).val = 0), h0_eq]
    simp only [Nat.sub_zero, hj0, zero_add]
  · have hrev0 : (⟨d - j.val, Nat.sub_lt (Nat.pos_of_ne_zero hd)
        (Nat.pos_of_ne_zero hj0)⟩ : Fin d).val ≠ 0 := by dsimp; omega
    have hidx : (⟨d - (⟨d - j.val, Nat.sub_lt (Nat.pos_of_ne_zero hd)
        (Nat.pos_of_ne_zero hj0)⟩ : Fin d).val, by omega⟩ : Fin d) = j :=
      Fin.ext (by dsimp; omega)
    rw [dite_eq_right hj0, dite_eq_right hrev0, hidx]
    by_cases hle : (⟨d - j.val, Nat.sub_lt (Nat.pos_of_ne_zero hd)
        (Nat.pos_of_ne_zero hj0)⟩ : Fin d).val ≤ k.val
    · have hge : d ≤ j.val + k.val := by dsimp at hle; omega
      have hadd_eq : j.val + k.val = (j.val + k.val - d) + d := by omega
      have hsub_eq : k.val - (⟨d - j.val, Nat.sub_lt (Nat.pos_of_ne_zero hd)
          (Nat.pos_of_ne_zero hj0)⟩ : Fin d).val = j.val + k.val - d := by dsimp; omega
      rw [dite_eq_left hle, hadd_eq, hintKernel_add_d hd H b, hsub_eq, map_neg, neg_mul, mul_neg,
        mul_comm]
    · have hsum_eq :
          d + k.val - (⟨d - j.val, Nat.sub_lt (Nat.pos_of_ne_zero hd)
            (Nat.pos_of_ne_zero hj0)⟩ : Fin d).val = j.val + k.val := by dsimp; omega
      rw [dite_eq_right hle, hsum_eq, neg_mul, mul_neg, neg_neg, mul_comm]

/-- **Bivariate Negacyclic Hint-Product Identity**: for both RLWE ciphertext components,
`hintProduct hd K H b k` is literally the `k`-th coefficient of the single bivariate negacyclic
product `hintBivariatePoly hd H b * negacyclicRev (fun j => (K j).{1,2})` in
`Negacyclic (Negacyclic (ZMod Q) d') d`. -/
theorem hintProduct_eq_bivariateNegacyclicMul {B d' d q_hint Q : ℕ} (hd : d ≠ 0)
    (K : Fin d → RLWECt d' Q) (H : Fin B → Fin d' → Fin d → ZMod q_hint)
    (b : Fin B) (k : Fin d) :
    (hintBivariatePoly (Q := Q) hd H b * negacyclicRev fun j => (K j).1).coeffs k =
        (hintProduct hd K H b k).1 ∧
      (hintBivariatePoly (Q := Q) hd H b * negacyclicRev fun j => (K j).2).coeffs k =
        (hintProduct hd K H b k).2 := by
  have h1 : (hintProduct hd K H b k).1 =
      ∑ j : Fin d, castPoly (q := Q) (hintKernel hd H b (j.val + k.val)) * (K j).1 := by
    simp [hintProduct, rlwePolyMul, Prod.fst_sum]
  have h2 : (hintProduct hd K H b k).2 =
      ∑ j : Fin d, castPoly (q := Q) (hintKernel hd H b (j.val + k.val)) * (K j).2 := by
    simp [hintProduct, rlwePolyMul, Prod.snd_sum]
  rw [h1, h2]
  exact ⟨sum_negacyclicRev_mul_eq_hintKernel hd H b (fun j => (K j).1) k,
    sum_negacyclicRev_mul_eq_hintKernel hd H b (fun j => (K j).2) k⟩

/-- §3.5 Windowed slice of a `d`-tuple `x : Fin d → α` restricted to window `u : Fin (d / w)` of
width `w` (`w ∣ d`). -/
@[expose] def hintWindowSlice {α : Type*} [Zero α] {d : ℕ} (w : ℕ)
    (x : Fin d → α) (u : Fin (d / w)) : Fin d → α :=
  fun j => if j.val / w = u.val then x j else 0

/-- §3.5 Windowed hint-product sum over window `u : Fin (d / w)` of width `w`. -/
@[expose] def hintWindowProduct {B d' d q_hint Q : ℕ} (hd : d ≠ 0) (w : ℕ)
    (K : Fin d → RLWECt d' Q) (H : Fin B → Fin d' → Fin d → ZMod q_hint)
    (b : Fin B) (u : Fin (d / w)) (k : Fin d) : RLWECt d' Q :=
  ∑ j : Fin d, if j.val / w = u.val then
    rlwePolyMul (castPoly (hintKernel hd H b (j.val + k.val))) (K j) else 0

/-- §3.5 Direct `w`-term slice formula for `hintWindowProduct` when `w ≠ 0` and `w ∣ d`. -/
@[expose] def hintWindowSliceSum {B d' d q_hint Q : ℕ} (hd : d ≠ 0) {w : ℕ} (_hw : w ≠ 0)
    (hdvd : w ∣ d) (K : Fin d → RLWECt d' Q) (H : Fin B → Fin d' → Fin d → ZMod q_hint)
    (b : Fin B) (u : Fin (d / w)) (k : Fin d) : RLWECt d' Q :=
  ∑ l : Fin w,
    let j : Fin d := ⟨u.val * w + l.val, by
      have hu : u.val + 1 ≤ d / w := u.isLt
      have hl := l.isLt
      have hmul : (u.val + 1) * w ≤ (d / w) * w := Nat.mul_le_mul_right w hu
      rw [Nat.div_mul_cancel hdvd, add_mul, one_mul] at hmul
      omega⟩
    rlwePolyMul (castPoly (hintKernel hd H b (j.val + k.val))) (K j)

/-- `hintWindowProduct` agrees with the `w`-term sum `hintWindowSliceSum` whenever `w ∣ d`. -/
theorem hintWindowProduct_eq_sliceSum {B d' d q_hint Q : ℕ} (hd : d ≠ 0) {w : ℕ} (hw : w ≠ 0)
    (hdvd : w ∣ d) (K : Fin d → RLWECt d' Q) (H : Fin B → Fin d' → Fin d → ZMod q_hint)
    (b : Fin B) (u : Fin (d / w)) (k : Fin d) :
    hintWindowProduct hd w K H b u k = hintWindowSliceSum hd hw hdvd K H b u k := by
  have hwpos : 0 < w := Nat.pos_of_ne_zero hw
  rw [hintWindowProduct, hintWindowSliceSum, ← Finset.sum_filter]
  refine (Finset.sum_bij (fun l _ => ⟨u.val * w + l.val, by
      have hu : u.val + 1 ≤ d / w := u.isLt
      have hl := l.isLt
      have hmul : (u.val + 1) * w ≤ (d / w) * w := Nat.mul_le_mul_right w hu
      rw [Nat.div_mul_cancel hdvd, add_mul, one_mul] at hmul
      omega⟩) ?_ ?_ ?_ ?_).symm
  · intro l _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mul_comm u.val w, Nat.mul_add_div hwpos, Nat.div_eq_of_lt l.isLt, add_zero]
  · intro l₁ _ l₂ _ h
    ext
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨j.val % w, Nat.mod_lt _ hwpos⟩, Finset.mem_univ _, ?_⟩
    ext; dsimp only
    rw [← hj, Nat.div_add_mod']
  · intro _ _; rfl

/-- Each §3.5 `w`-window product matches the bivariate negacyclic product with
`hintWindowSlice w K u`. -/
theorem hintWindowProduct_eq_bivariate_slice {B d' d q_hint Q : ℕ} (hd : d ≠ 0) (w : ℕ)
    (K : Fin d → RLWECt d' Q) (H : Fin B → Fin d' → Fin d → ZMod q_hint)
    (b : Fin B) (u : Fin (d / w)) (k : Fin d) :
    (hintBivariatePoly (Q := Q) hd H b *
        negacyclicRev (hintWindowSlice w (fun j => (K j).1) u)).coeffs k =
        (hintWindowProduct hd w K H b u k).1 ∧
      (hintBivariatePoly (Q := Q) hd H b *
        negacyclicRev (hintWindowSlice w (fun j => (K j).2) u)).coeffs k =
        (hintWindowProduct hd w K H b u k).2 := by
  have h1 := sum_negacyclicRev_mul_eq_hintKernel hd H b
    (hintWindowSlice w (fun j => (K j).1) u) k
  have h2 := sum_negacyclicRev_mul_eq_hintKernel hd H b
    (hintWindowSlice w (fun j => (K j).2) u) k
  rw [h1, h2]
  constructor <;>
  · simp only [hintWindowProduct, hintWindowSlice, Prod.fst_sum, Prod.snd_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [rlwePolyMul]

/-- Summing all `d / w` §3.5 windowed slices recovers the full `hintProduct`. -/
theorem sum_hintWindowProduct_eq_hintProduct {B d' d q_hint Q : ℕ} (hd : d ≠ 0) {w : ℕ}
    (hw : w ≠ 0) (hdvd : w ∣ d) (K : Fin d → RLWECt d' Q)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (k : Fin d) :
    (∑ u : Fin (d / w), hintWindowProduct hd w K H b u k) = hintProduct hd K H b k := by
  have hwpos : 0 < w := Nat.pos_of_ne_zero hw
  simp only [hintWindowProduct, hintProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj_lt : j.val / w < d / w := by
    rw [Nat.div_lt_iff_lt_mul hwpos]
    have hmul : d = (d / w) * w := (Nat.div_mul_cancel hdvd).symm
    exact lt_of_lt_of_eq j.isLt hmul
  rw [Finset.sum_eq_single ⟨j.val / w, hj_lt⟩]
  · simp
  · intro u _ hu
    have hne : j.val / w ≠ u.val := fun h => hu (Fin.ext h.symm)
    simp [hne]
  · intro hu; exact absurd (Finset.mem_univ _) hu

/-- Closed-form `ℓ_∞` noise bound for `hintProduct`:
`(Q % q_hint) * d * B_s + d * d' * (q_hint / 2) * B_ϵ`. -/
@[expose] def hintProductNoiseBound (d d' q_hint Q B_s B_ϵ : ℕ) : ℕ :=
  (Q % q_hint) * d * B_s + d * d' * (q_hint / 2) * B_ϵ

/-- **EpochPIR Lemma 3.4 (`hintProduct_phase_and_noise_le`)**: evaluating `hintProduct hd K H b k`
on expanded BFV key ciphertexts `K` encrypting `s_int` (with `‖s_int‖_∞ ≤ B_s` and `‖ϵ_j‖_∞ ≤ B_ϵ`)
produces a BFV ciphertext of the exact hint-secret inner product
`i ↦ (H b i) ⬝ᵥ epochSecret hd (castPoly s_int) k` with noise bounded in `ℓ_∞` by
`(Q % q_hint) * d * B_s + d * d' * (q_hint / 2) * B_ϵ`. -/
theorem hintProduct_phase_and_noise_le {B d' d q_hint Q B_s B_ϵ : ℕ}
    [NeZero q_hint] (hd : d ≠ 0) (_hd' : d' ≠ 0)
    (z : Negacyclic (ZMod Q) d') (s_int : Negacyclic ℤ d)
    (hs : ∀ j : Fin d, |s_int.coeffs j| ≤ B_s)
    (K : Fin d → RLWECt d' Q) (ϵ : Fin d → Negacyclic ℤ d')
    (hK : ∀ j : Fin d,
      rlwePhase z (K j) =
        (bfvDelta Q q_hint : ZMod Q) •
          algebraMap (ZMod Q) (Negacyclic (ZMod Q) d') (s_int.coeffs j : ZMod Q) +
          castPoly (ϵ j))
    (hϵ : ∀ (j : Fin d) (i : Fin d'), |(ϵ j).coeffs i| ≤ B_ϵ)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (k : Fin d) :
    let s_mod : Negacyclic (ZMod q_hint) d := castPoly (q := q_hint) s_int
    let msg : Negacyclic (ZMod q_hint) d' :=
      Negacyclic.ofCoeffs fun i : Fin d' => H b i ⬝ᵥ epochSecret hd s_mod k
    ∃ ϵ_W : Negacyclic ℤ d',
      rlwePhase z (hintProduct hd K H b k) =
        (bfvDelta Q q_hint : ZMod Q) • castPoly (q := Q) (bfvPlainLift msg) + castPoly ϵ_W ∧
      ∀ i : Fin d', |ϵ_W.coeffs i| ≤ hintProductNoiseBound d d' q_hint Q B_s B_ϵ := by
  dsimp only
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  have hq_pos : 0 < q_hint := NeZero.pos q_hint
  let s_mod : Negacyclic (ZMod q_hint) d := castPoly (q := q_hint) s_int
  let msg : Negacyclic (ZMod q_hint) d' :=
    Negacyclic.ofCoeffs fun i : Fin d' => H b i ⬝ᵥ epochSecret hd s_mod k
  let rotInv (t : Fin d) : Fin d :=
    if h : k.val ≤ t.val then ⟨t.val - k.val, by omega⟩ else ⟨d + t.val - k.val, by omega⟩
  let shiftEquiv : Fin d ≃ Fin d :=
    { toFun := fun j => ⟨(j.val + k.val) % d, Nat.mod_lt _ hd_pos⟩
      invFun := rotInv
      left_inv := fun j => by
        ext; dsimp [rotInv]
        have hj := j.isLt; have hk := k.isLt
        by_cases hlt : j.val + k.val < d
        · have hm : (j.val + k.val) % d = j.val + k.val := Nat.mod_eq_of_lt hlt
          rw [dite_eq_left (by omega)]; dsimp; omega
        · have hm : (j.val + k.val) % d = j.val + k.val - d := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [dite_eq_right (by omega)]; dsimp; omega
      right_inv := fun t => by
        ext; dsimp [rotInv]
        have ht := t.isLt; have hk := k.isLt
        split_ifs with hle
        · dsimp; rw [Nat.sub_add_cancel hle, Nat.mod_eq_of_lt ht]
        · dsimp
          have hsum : d + t.val - k.val + k.val = d + t.val := by omega
          rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt ht] }
  have hsum_int : ∀ i : Fin d',
      (∑ j : Fin d, (hintKernel hd H b (j.val + k.val)).coeffs i * s_int.coeffs j) =
        ∑ t : Fin d, (H b i t).valMinAbs * epochSecret hd s_int k t := fun i => by
    conv_rhs => rw [← shiftEquiv.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := j.isLt; have hk := k.isLt
    simp only [shiftEquiv, Equiv.coe_fn_mk, coeffs_hintKernel, epochSecret_eq_rotMatrix_col,
      rotMatrix, Matrix.of_apply]
    by_cases hlt : j.val + k.val < d
    · have hdiv : (j.val + k.val) / d = 0 := Nat.div_eq_of_lt hlt
      have hmod : (j.val + k.val) % d = j.val + k.val := Nat.mod_eq_of_lt hlt
      have hle : k.val ≤ (j.val + k.val) % d := by rw [hmod]; omega
      rw [hdiv, pow_zero, one_mul, dite_eq_left hle]
      have hs_idx : (⟨(j.val + k.val) % d - k.val, by omega⟩ : Fin d) = j :=
        Fin.ext (by dsimp; rw [hmod]; omega)
      rw [hs_idx, mul_comm]
    · have hge : d ≤ j.val + k.val := by omega
      have hsub_lt : j.val + k.val - d < d := by omega
      have hdiv : (j.val + k.val) / d = 1 := by
        have : j.val + k.val = d * 1 + (j.val + k.val - d) := by omega
        rw [this, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt hsub_lt, add_zero]
      have hmod : (j.val + k.val) % d = j.val + k.val - d := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt]
      have hnot : ¬ k.val ≤ (j.val + k.val) % d := by rw [hmod]; omega
      rw [hdiv, pow_one, dite_eq_right hnot, neg_one_mul, neg_mul, mul_neg]
      have hs_idx : (⟨d + (j.val + k.val) % d - k.val, by omega⟩ : Fin d) = j :=
        Fin.ext (by dsimp; rw [hmod]; omega)
      rw [hs_idx, mul_comm]
  let M_int : Fin d' → ℤ := fun i =>
    ∑ t : Fin d, (H b i t).valMinAbs * epochSecret hd s_int k t
  have hM_mod : ∀ i : Fin d', (M_int i : ZMod q_hint) = msg.coeffs i := fun i => by
    simp only [M_int, msg, dotProduct, Int.cast_sum, Int.cast_mul, ZMod.coe_valMinAbs]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    exact epochSecret_mapPoly hd (Int.castRingHom (ZMod q_hint)) s_int k t
  have hM_dvd : ∀ i : Fin d', (q_hint : ℤ) ∣ M_int i - ((msg.coeffs i).val : ℤ) := fun i => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hM_mod, Int.cast_natCast,
      ZMod.natCast_zmod_val, sub_self]
  let K_wrap : Fin d' → ℤ := fun i => (M_int i - ((msg.coeffs i).val : ℤ)) / (q_hint : ℤ)
  have hM_eq : ∀ i : Fin d', M_int i = ((msg.coeffs i).val : ℤ) + (q_hint : ℤ) * K_wrap i :=
    fun i => by
      have h := Int.mul_ediv_cancel' (hM_dvd i)
      dsimp only [K_wrap]
      linarith
  have hM_bd : ∀ i : Fin d', |M_int i| ≤ (d * (q_hint / 2) * B_s : ℕ) := fun i => by
    calc |M_int i|
        ≤ ∑ t : Fin d, |(H b i t).valMinAbs * epochSecret hd s_int k t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t : Fin d, ((q_hint / 2 : ℕ) : ℤ) * (B_s : ℤ) :=
          Finset.sum_le_sum fun t _ => by
            rw [abs_mul, ← Int.natCast_natAbs]
            exact mul_le_mul (Int.ofNat_le.mpr (ZMod.natAbs_valMinAbs_le _))
              (abs_epochSecret_le hd hs k t) (abs_nonneg _) (by positivity)
      _ = (d * (q_hint / 2) * B_s : ℕ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hK_wrap_bd : ∀ i : Fin d', |K_wrap i| ≤ (d * B_s : ℕ) := fun i => by
    by_cases hB0 : B_s = 0
    · have hM0 : M_int i = 0 := by
        have := hM_bd i
        rw [hB0, mul_zero, Nat.cast_zero] at this
        exact abs_nonpos_iff.mp this
      have hm0 : ((msg.coeffs i).val : ℤ) = 0 := by
        exact_mod_cast (show (msg.coeffs i).val = 0 by
          rw [← ZMod.val_zero (n := q_hint)]
          congr 1
          simpa [hM0] using (hM_mod i).symm)
      dsimp only [K_wrap]
      rw [hM0, hm0]
      simp [hB0]
    · have hq_lt : ((msg.coeffs i).val : ℤ) < (q_hint : ℤ) :=
        Int.ofNat_lt.mpr (ZMod.val_lt _)
      have hq_nn : (0 : ℤ) ≤ (msg.coeffs i).val := Int.natCast_nonneg _
      have hqK : (q_hint : ℤ) * |K_wrap i| = |M_int i - ((msg.coeffs i).val : ℤ)| := by
        rw [← abs_of_pos (show (0 : ℤ) < q_hint by exact_mod_cast hq_pos), ← abs_mul,
          Int.mul_ediv_cancel' (hM_dvd i)]
      have hbound : |M_int i - ((msg.coeffs i).val : ℤ)| < ((d * B_s + 1 : ℕ) : ℤ) * q_hint := by
        have htri := abs_sub (M_int i) ((msg.coeffs i).val : ℤ)
        rw [abs_of_nonneg hq_nn] at htri
        have hM1 := hM_bd i
        have hnat_le : d * (q_hint / 2) * B_s ≤ d * B_s * q_hint := by
          calc d * (q_hint / 2) * B_s ≤ d * q_hint * B_s :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.div_le_self _ _))
            _ = d * B_s * q_hint := by ring
        have hmul_le : ((d * (q_hint / 2) * B_s : ℕ) : ℤ) ≤
            ((d * B_s : ℕ) : ℤ) * (q_hint : ℤ) := by exact_mod_cast hnat_le
        have hM2 : |M_int i| ≤ ((d * B_s : ℕ) : ℤ) * (q_hint : ℤ) := hM1.trans hmul_le
        push_cast at hM2 ⊢
        linarith
      have hlt_nat : q_hint * (K_wrap i).natAbs < q_hint * (d * B_s + 1) := by
        have hz : ((q_hint * (K_wrap i).natAbs : ℕ) : ℤ) < ((q_hint * (d * B_s + 1) : ℕ) : ℤ) := by
          calc ((q_hint * (K_wrap i).natAbs : ℕ) : ℤ)
              = (q_hint : ℤ) * |K_wrap i| := by rw [Nat.cast_mul, Int.natCast_natAbs]
            _ = |M_int i - ((msg.coeffs i).val : ℤ)| := hqK
            _ < ((d * B_s + 1 : ℕ) : ℤ) * (q_hint : ℤ) := hbound
            _ = ((q_hint * (d * B_s + 1) : ℕ) : ℤ) := by push_cast; ring
        exact_mod_cast hz
      rw [← Int.natCast_natAbs]
      exact Int.ofNat_le.mpr (Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hlt_nat))
  let e_wrap : Negacyclic ℤ d' := Negacyclic.ofCoeffs fun i => -((Q % q_hint : ℕ) : ℤ) * K_wrap i
  let e_noise : Negacyclic ℤ d' := ∑ j : Fin d, hintKernel hd H b (j.val + k.val) * ϵ j
  refine ⟨e_wrap + e_noise, ?_, fun i => ?_⟩
  · have hphase : rlwePhase z (hintProduct hd K H b k) =
        ∑ j : Fin d, castPoly (q := Q) (hintKernel hd H b (j.val + k.val)) *
          ((bfvDelta Q q_hint : ZMod Q) •
            algebraMap (ZMod Q) (Negacyclic (ZMod Q) d') (s_int.coeffs j : ZMod Q) +
            castPoly (ϵ j)) := by
      simp only [hintProduct, rlwePhase]
      rw [Prod.fst_sum, Prod.snd_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := hK j
      simp only [rlwePhase] at hj
      rw [← hj]
      simp [rlwePolyMul]; ring
    rw [hphase]
    have hsplit : (∑ j : Fin d, castPoly (q := Q) (hintKernel hd H b (j.val + k.val)) *
        ((bfvDelta Q q_hint : ZMod Q) •
          algebraMap (ZMod Q) (Negacyclic (ZMod Q) d') (s_int.coeffs j : ZMod Q) +
          castPoly (ϵ j))) =
        (bfvDelta Q q_hint : ZMod Q) •
          (∑ j : Fin d, (s_int.coeffs j : ZMod Q) •
            castPoly (q := Q) (hintKernel hd H b (j.val + k.val))) +
          castPoly (q := Q) e_noise := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.smul_sum, e_noise, map_sum, map_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_smul_comm, mul_one, smul_comm]
    rw [hsplit, map_add, ← add_assoc]
    congr 1
    ext i
    have hq_mod : (bfvDelta Q q_hint : ZMod Q) * (q_hint : ZMod Q) =
        -((Q % q_hint : ℕ) : ZMod Q) := by
      have hQ0 : ((q_hint * bfvDelta Q q_hint + Q % q_hint : ℕ) : ZMod Q) = 0 := by
        rw [bfvDelta, Nat.div_add_mod Q q_hint, ZMod.natCast_self]
      push_cast at hQ0
      exact eq_neg_of_add_eq_zero_left (by linear_combination hQ0)
    simp only [Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
      Negacyclic.coeffs_sum, Finset.sum_apply, coeffs_castPoly, coeffs_bfvPlainLift,
      smul_eq_mul, e_wrap]
    have hsum_cast : (∑ j : Fin d, (s_int.coeffs j : ZMod Q) *
        ((hintKernel hd H b (j.val + k.val)).coeffs i : ZMod Q)) = (M_int i : ZMod Q) := by
      dsimp only [M_int]
      rw [← hsum_int i, Int.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Int.cast_mul, mul_comm]
    rw [hsum_cast, hM_eq i]
    dsimp only [msg]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_natCast, mul_add, ← mul_assoc,
      hq_mod]
    ring
  · rw [Negacyclic.coeffs_add, Pi.add_apply]
    have hw_bd : |e_wrap.coeffs i| ≤ ((Q % q_hint) * d * B_s : ℕ) := by
      simp only [e_wrap, neg_mul, abs_neg, abs_mul,
        abs_of_nonneg (Int.natCast_nonneg _)]
      calc ((Q % q_hint : ℕ) : ℤ) * |K_wrap i|
          ≤ ((Q % q_hint : ℕ) : ℤ) * ((d * B_s : ℕ) : ℤ) :=
            mul_le_mul_of_nonneg_left (hK_wrap_bd i) (Int.natCast_nonneg _)
        _ = ((Q % q_hint * d * B_s : ℕ) : ℤ) := by push_cast; ring
    have hn_bd : |e_noise.coeffs i| ≤ (d * d' * (q_hint / 2) * B_ϵ : ℕ) := by
      simp only [e_noise, Negacyclic.coeffs_sum, Finset.sum_apply]
      calc |∑ j : Fin d, (hintKernel hd H b (j.val + k.val) * ϵ j).coeffs i|
          ≤ ∑ j : Fin d, |(hintKernel hd H b (j.val + k.val) * ϵ j).coeffs i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin d, ((d' * (q_hint / 2) * B_ϵ : ℕ) : ℤ) :=
            Finset.sum_le_sum fun j _ => by
              rw [Negacyclic.coeffs_mul]
              exact abs_negacyclicMul_le (abs_hintKernel_le hd H b (j.val + k.val))
                (hϵ j) i
        _ = (d * d' * (q_hint / 2) * B_ϵ : ℕ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    simpa only [hintProductNoiseBound, Nat.cast_add] using
      (abs_add_le _ _).trans (add_le_add hw_bd hn_bd)

/-- Corollary of `hintProduct_phase_and_noise_le` when `Q ≡ 1 [MOD q_hint]` (`1 < q_hint`):
the wraparound noise term simplifies to `d * B_s`. -/
theorem hintProduct_phase_and_noise_le_of_mod_one {B d' d q_hint Q B_s B_ϵ : ℕ}
    [NeZero q_hint] (hd : d ≠ 0) (hd' : d' ≠ 0)
    (hq1 : 1 < q_hint) (hQmod : Q ≡ 1 [MOD q_hint])
    (z : Negacyclic (ZMod Q) d') (s_int : Negacyclic ℤ d)
    (hs : ∀ j : Fin d, |s_int.coeffs j| ≤ B_s)
    (K : Fin d → RLWECt d' Q) (ϵ : Fin d → Negacyclic ℤ d')
    (hK : ∀ j : Fin d,
      rlwePhase z (K j) =
        (bfvDelta Q q_hint : ZMod Q) •
          algebraMap (ZMod Q) (Negacyclic (ZMod Q) d') (s_int.coeffs j : ZMod Q) +
          castPoly (ϵ j))
    (hϵ : ∀ (j : Fin d) (i : Fin d'), |(ϵ j).coeffs i| ≤ B_ϵ)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (k : Fin d) :
    let s_mod : Negacyclic (ZMod q_hint) d := castPoly (q := q_hint) s_int
    let msg : Negacyclic (ZMod q_hint) d' :=
      Negacyclic.ofCoeffs fun i : Fin d' => H b i ⬝ᵥ epochSecret hd s_mod k
    ∃ ϵ_W : Negacyclic ℤ d',
      rlwePhase z (hintProduct hd K H b k) =
        (bfvDelta Q q_hint : ZMod Q) • castPoly (q := Q) (bfvPlainLift msg) + castPoly ϵ_W ∧
      ∀ i : Fin d', |ϵ_W.coeffs i| ≤ d * B_s + d * d' * (q_hint / 2) * B_ϵ := by
  obtain ⟨ϵ_W, hph, hbd⟩ := hintProduct_phase_and_noise_le hd hd' z s_int hs K ϵ hK hϵ H b k
  have hmod : Q % q_hint = 1 := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hq1] using hQmod
  refine ⟨ϵ_W, hph, fun i => ?_⟩
  simpa [hintProductNoiseBound, hmod] using hbd i

/-! ## Section 3: §3.3 Hint Rounding (Lemma A.1) and Column Selector `Col` (Lemma 3.5) -/

/-- Round the hint matrix `H` from modulus `q` to modulus `q' = q / 2^r`
by `bfvRoundDiv _ (2^r)`. -/
@[expose] def roundHint {B d' d : ℕ} (r q : ℕ)
    (H : Fin B → Fin d' → Fin d → ZMod q) : Fin B → Fin d' → Fin d → ZMod (q / 2 ^ r) :=
  fun b i t => (bfvRoundDiv ((H b i t).val : ℤ) (2 ^ r) : ZMod (q / 2 ^ r))

/-- Round the SimplePIR answer vector `ans` from modulus `q` to modulus `q' = q / 2^r`. -/
@[expose] def roundAns {B d' : ℕ} (r q : ℕ) (ans : Fin B → Fin d' → ZMod q) :
    Fin B → Fin d' → ZMod (q / 2 ^ r) :=
  fun b i => (bfvRoundDiv ((ans b i).val : ℤ) (2 ^ r) : ZMod (q / 2 ^ r))

/-- Integer noise bound for `hintRounding_error_le`:
`⌊(B_De + 2^(r-1) * (1 + s_l1)) / 2^r⌋` for `r ≥ 1` (and `B_De` for `r = 0`). -/
@[expose] def hintRoundingNoiseBound (r B_De s_l1 : ℕ) : ℕ :=
  if r = 0 then B_De else (B_De + 2 ^ (r - 1) * (1 + s_l1)) / 2 ^ r

/-- **EpochPIR Lemma A.1 (`hintRounding_error_le`)**: for `2^r ∣ q` (`q' = q / 2^r`) and `p ∣ q'`
(`Δ' = q' / p`), rounding both `H` and `ans_k = H *ᵥ epochSecret s k + D *ᵥ e_k + (q / p) • D[:, j]`
yields `ans'_k - H' *ᵥ epochSecret s' k ≡ Δ' • D[:, j] + η_k [ZMOD q']` with
`‖η_k‖_∞ ≤ ‖D *ᵥ e_k‖_∞ / 2^r + (1 + ‖s‖_1) / 2` (and integer bound `hintRoundingNoiseBound`). -/
theorem hintRounding_error_le {B d' d r q p B_De : ℕ} (hd : d ≠ 0) [NeZero q] [NeZero p]
    (hr : 2 ^ r ∣ q) (hp : p ∣ q / 2 ^ r)
    (s_int : Negacyclic ℤ d) (D : Fin B → Fin d' → Fin d → ZMod p)
    (H : Fin B → Fin d' → Fin d → ZMod q) (e_k : Fin d → ℤ)
    (he_De : ∀ b i, |∑ t : Fin d, ((D b i t).val : ℤ) * e_k t| ≤ B_De)
    (j k : Fin d) :
    let q' := q / 2 ^ r
    let Δ' := q' / p
    let s_q : Negacyclic (ZMod q) d := castPoly (q := q) s_int
    let s_q' : Negacyclic (ZMod q') d := castPoly (q := q') s_int
    let ans : Fin B → Fin d' → ZMod q := fun b i =>
      H b i ⬝ᵥ epochSecret hd s_q k +
        ∑ t : Fin d, ((D b i t).val : ZMod q) * (e_k t : ZMod q) +
        ((q / p : ℕ) : ZMod q) * ((D b i j).val : ZMod q)
    let H' := roundHint r q H
    let ans' := roundAns r q ans
    ∃ η : Fin B → Fin d' → ℤ,
      (∀ b i, ans' b i - H' b i ⬝ᵥ epochSecret hd s_q' k =
        (Δ' : ZMod q') * ((D b i j).val : ZMod q') + (η b i : ZMod q')) ∧
      (∀ b i, |(η b i : ℚ)| ≤
        |(∑ t : Fin d, ((D b i t).val : ℤ) * e_k t : ℚ)| / (2 ^ r : ℚ) +
          (1 + ∑ t : Fin d, (|s_int.coeffs t| : ℚ)) / 2) ∧
      (∀ b i, |η b i| ≤ hintRoundingNoiseBound r B_De (∑ t : Fin d, (s_int.coeffs t).natAbs)) := by
  dsimp only
  set q' := q / 2 ^ r
  set Δ' := q' / p
  have h2r_pos : 0 < 2 ^ r := Nat.pos_of_ne_zero (two_pow_ne_zero r)
  have hq_eq : q = 2 ^ r * q' := (Nat.mul_div_cancel' hr).symm
  have hqp_eq : q / p = 2 ^ r * Δ' := by
    have hq_p : q = 2 ^ r * (p * Δ') := by
      rw [hq_eq, Nat.mul_div_cancel' hp]
    rw [hq_p, show 2 ^ r * (p * Δ') = p * (2 ^ r * Δ') by ring,
      Nat.mul_div_right _ (NeZero.pos p)]
  let s_q : Negacyclic (ZMod q) d := castPoly (q := q) s_int
  let s_q' : Negacyclic (ZMod q') d := castPoly (q := q') s_int
  let ans : Fin B → Fin d' → ZMod q := fun b i =>
    H b i ⬝ᵥ epochSecret hd s_q k +
      ∑ t : Fin d, ((D b i t).val : ZMod q) * (e_k t : ZMod q) +
      ((q / p : ℕ) : ZMod q) * ((D b i j).val : ZMod q)
  let h'_int (b : Fin B) (i : Fin d') (t : Fin d) : ℤ := bfvRoundDiv ((H b i t).val : ℤ) (2 ^ r)
  let δ_H (b : Fin B) (i : Fin d') (t : Fin d) : ℤ :=
    ((H b i t).val : ℤ) - (2 ^ r : ℤ) * h'_int b i t
  let a'_int (b : Fin B) (i : Fin d') : ℤ := bfvRoundDiv ((ans b i).val : ℤ) (2 ^ r)
  let δ_a (b : Fin B) (i : Fin d') : ℤ := ((ans b i).val : ℤ) - (2 ^ r : ℤ) * a'_int b i
  have hδ_H : ∀ b i t, 2 * |δ_H b i t| ≤ (2 ^ r : ℤ) := fun b i t => by
    rw [show δ_H b i t = -((2 ^ r : ℤ) * h'_int b i t - ((H b i t).val : ℤ)) by ring, abs_neg]
    exact two_mul_abs_bfvRoundDiv_error_le h2r_pos _
  have hδ_a : ∀ b i, 2 * |δ_a b i| ≤ (2 ^ r : ℤ) := fun b i => by
    rw [show δ_a b i = -((2 ^ r : ℤ) * a'_int b i - ((ans b i).val : ℤ)) by ring, abs_neg]
    exact two_mul_abs_bfvRoundDiv_error_le h2r_pos _
  let rawSum (b : Fin B) (i : Fin d') : ℤ :=
    ∑ t : Fin d, ((H b i t).val : ℤ) * epochSecret hd s_int k t +
      ∑ t : Fin d, ((D b i t).val : ℤ) * e_k t +
      (2 ^ r * Δ' : ℤ) * ((D b i j).val : ℤ)
  have hraw_mod : ∀ b i, (rawSum b i : ZMod q) = ans b i := fun b i => by
    simp only [rawSum, ans, dotProduct, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_zmod_val, hqp_eq]
    push_cast
    congr 2
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    exact epochSecret_mapPoly hd (Int.castRingHom (ZMod q)) s_int k t
  have hdvd_q : ∀ b i, (q : ℤ) ∣ ((ans b i).val : ℤ) - rawSum b i := fun b i => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
      ZMod.natCast_zmod_val, hraw_mod b i, sub_self]
  let m_q (b : Fin B) (i : Fin d') : ℤ := (((ans b i).val : ℤ) - rawSum b i) / (q : ℤ)
  have hans_eq : ∀ b i, ((ans b i).val : ℤ) = rawSum b i + (q : ℤ) * m_q b i := fun b i => by
    have h := Int.mul_ediv_cancel' (hdvd_q b i)
    dsimp only [m_q]; linarith
  let η : Fin B → Fin d' → ℤ := fun b i =>
    a'_int b i - ∑ t : Fin d, h'_int b i t * epochSecret hd s_int k t -
      (Δ' : ℤ) * ((D b i j).val : ℤ) - (q' : ℤ) * m_q b i
  have h2r_eta : ∀ b i, (2 ^ r : ℤ) * η b i =
      ∑ t : Fin d, ((D b i t).val : ℤ) * e_k t +
        ∑ t : Fin d, δ_H b i t * epochSecret hd s_int k t - δ_a b i := fun b i => by
    have ha := hans_eq b i
    have ha_split : ((ans b i).val : ℤ) = (2 ^ r : ℤ) * a'_int b i + δ_a b i := by
      dsimp only [δ_a]; ring
    have hH_split : ∀ t, ((H b i t).val : ℤ) = (2 ^ r : ℤ) * h'_int b i t + δ_H b i t :=
      fun t => by dsimp only [δ_H]; ring
    have hsum_H : (∑ t : Fin d, ((H b i t).val : ℤ) * epochSecret hd s_int k t) =
        (2 ^ r : ℤ) * (∑ t : Fin d, h'_int b i t * epochSecret hd s_int k t) +
          ∑ t : Fin d, δ_H b i t * epochSecret hd s_int k t := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hH_split t]; ring
    have hq_z : (q : ℤ) = (2 ^ r : ℤ) * (q' : ℤ) := by exact_mod_cast hq_eq
    dsimp only [rawSum, η] at ha ⊢
    rw [ha_split, hsum_H, hq_z] at ha
    linarith
  refine ⟨η, fun b i => ?_, fun b i => ?_, fun b i => ?_⟩
  · have hη_eq : (η b i : ZMod q') =
        (a'_int b i : ZMod q') -
          ∑ t : Fin d, (h'_int b i t : ZMod q') * ((epochSecret hd s_int k t : ℤ) : ZMod q') -
          (Δ' : ZMod q') * ((D b i j).val : ZMod q') := by
      simp only [η, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
        zero_mul, sub_zero]
    simp only [roundAns, roundHint, dotProduct]
    change (a'_int b i : ZMod q') -
        ∑ t : Fin d, (h'_int b i t : ZMod q') * epochSecret hd s_q' k t = _
    have hs_eq : ∀ t, epochSecret hd s_q' k t = ((epochSecret hd s_int k t : ℤ) : ZMod q') :=
      fun t => (epochSecret_mapPoly hd (Int.castRingHom (ZMod q')) s_int k t).symm
    simp_rw [hs_eq]
    rw [hη_eq]; ring
  · have hsum_s : (∑ t : Fin d, |epochSecret hd s_int k t|) = ∑ t : Fin d, |s_int.coeffs t| :=
      sum_abs_epochSecret_eq hd s_int k
    have hq_2r : (0 : ℚ) < (2 ^ r : ℚ) := by positivity
    have htri : (2 ^ r : ℤ) * |η b i| ≤
        |∑ t : Fin d, ((D b i t).val : ℤ) * e_k t| +
          (∑ t : Fin d, |δ_H b i t| * |epochSecret hd s_int k t| + |δ_a b i|) := by
      rw [← abs_of_pos (show (0 : ℤ) < 2 ^ r by exact_mod_cast h2r_pos), ← abs_mul, h2r_eta]
      calc |∑ t : Fin d, ((D b i t).val : ℤ) * e_k t +
              ∑ t : Fin d, δ_H b i t * epochSecret hd s_int k t - δ_a b i|
          ≤ |∑ t : Fin d, ((D b i t).val : ℤ) * e_k t +
              ∑ t : Fin d, δ_H b i t * epochSecret hd s_int k t| + |δ_a b i| := abs_sub _ _
        _ ≤ (|∑ t : Fin d, ((D b i t).val : ℤ) * e_k t| +
              |∑ t : Fin d, δ_H b i t * epochSecret hd s_int k t|) + |δ_a b i| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ |∑ t : Fin d, ((D b i t).val : ℤ) * e_k t| +
              (∑ t : Fin d, |δ_H b i t| * |epochSecret hd s_int k t| + |δ_a b i|) := by
            have hsum_abs : |∑ t : Fin d, δ_H b i t * epochSecret hd s_int k t| ≤
                ∑ t : Fin d, |δ_H b i t| * |epochSecret hd s_int k t| :=
              (Finset.abs_sum_le_sum_abs _ _).trans_eq
                (Finset.sum_congr rfl fun t _ => abs_mul _ _)
            linarith
    have hrat_mul : (2 ^ r : ℚ) * |(η b i : ℚ)| ≤
        |(∑ t : Fin d, ((D b i t).val : ℤ) * e_k t : ℚ)| +
          ((2 ^ r : ℚ) / 2) * (1 + ∑ t : Fin d, (|s_int.coeffs t| : ℚ)) := by
      have hH_q : ∀ t, |(δ_H b i t : ℚ)| ≤ (2 ^ r : ℚ) / 2 := fun t => by
        have h : (2 : ℚ) * |(δ_H b i t : ℚ)| ≤ (2 ^ r : ℚ) := by exact_mod_cast hδ_H b i t
        linarith
      have ha_q : |(δ_a b i : ℚ)| ≤ (2 ^ r : ℚ) / 2 := by
        have h : (2 : ℚ) * |(δ_a b i : ℚ)| ≤ (2 ^ r : ℚ) := by exact_mod_cast hδ_a b i
        linarith
      have hsum_eq_q : (∑ t : Fin d, |((epochSecret hd s_int k t : ℤ) : ℚ)|) =
          ∑ t : Fin d, (|s_int.coeffs t| : ℚ) := by
        exact_mod_cast hsum_s
      have hsum_q : ∑ t : Fin d, |(δ_H b i t : ℚ)| * |((epochSecret hd s_int k t : ℤ) : ℚ)| ≤
          ((2 ^ r : ℚ) / 2) * ∑ t : Fin d, (|s_int.coeffs t| : ℚ) := by
        calc ∑ t : Fin d, |(δ_H b i t : ℚ)| * |((epochSecret hd s_int k t : ℤ) : ℚ)|
            ≤ ∑ t : Fin d, ((2 ^ r : ℚ) / 2) * |((epochSecret hd s_int k t : ℤ) : ℚ)| :=
              Finset.sum_le_sum fun t _ =>
                mul_le_mul_of_nonneg_right (hH_q t) (abs_nonneg _)
          _ = ((2 ^ r : ℚ) / 2) * ∑ t : Fin d, |((epochSecret hd s_int k t : ℤ) : ℚ)| :=
              (Finset.mul_sum _ _ _).symm
          _ = ((2 ^ r : ℚ) / 2) * ∑ t : Fin d, (|s_int.coeffs t| : ℚ) := by
              rw [hsum_eq_q]
      have htri_q : (2 ^ r : ℚ) * |(η b i : ℚ)| ≤
          |(∑ t : Fin d, ((D b i t).val : ℤ) * e_k t : ℚ)| +
            (∑ t : Fin d, |(δ_H b i t : ℚ)| * |((epochSecret hd s_int k t : ℤ) : ℚ)| +
              |(δ_a b i : ℚ)|) := by
        exact_mod_cast htri
      linarith
    calc |(η b i : ℚ)|
        = ((2 ^ r : ℚ) * |(η b i : ℚ)|) / (2 ^ r : ℚ) := by field_simp
      _ ≤ (|(∑ t : Fin d, ((D b i t).val : ℤ) * e_k t : ℚ)| +
            ((2 ^ r : ℚ) / 2) * (1 + ∑ t : Fin d, (|s_int.coeffs t| : ℚ))) / (2 ^ r : ℚ) :=
          div_le_div_of_nonneg_right hrat_mul hq_2r.le
      _ = |(∑ t : Fin d, ((D b i t).val : ℤ) * e_k t : ℚ)| / (2 ^ r : ℚ) +
            (1 + ∑ t : Fin d, (|s_int.coeffs t| : ℚ)) / 2 := by field_simp
  · unfold hintRoundingNoiseBound
    have hsum_s : (∑ t : Fin d, |epochSecret hd s_int k t|) = ∑ t : Fin d, |s_int.coeffs t| :=
      sum_abs_epochSecret_eq hd s_int k
    by_cases hr0 : r = 0
    · rw [ite_eq_left hr0]
      have h2r0 : (2 ^ r : ℤ) = 1 := by simp [hr0]
      have hH0 : ∀ t, δ_H b i t = 0 := fun t => by
        have := hδ_H b i t; rw [h2r0] at this; exact abs_nonpos_iff.mp (by linarith)
      have ha0 : δ_a b i = 0 := by
        have := hδ_a b i; rw [h2r0] at this; exact abs_nonpos_iff.mp (by linarith)
      have hη0 := h2r_eta b i
      simp only [h2r0, one_mul, hH0, zero_mul, Finset.sum_const_zero, add_zero, ha0,
        sub_zero] at hη0
      rw [hη0]; exact he_De b i
    · rw [ite_eq_right hr0]
      have h2r_split : 2 ^ r = 2 * 2 ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      have hH_le : ∀ t, |δ_H b i t| ≤ (2 ^ (r - 1) : ℤ) := fun t => by
        have := hδ_H b i t
        have hz : (2 ^ r : ℤ) = 2 * (2 ^ (r - 1) : ℤ) := by exact_mod_cast h2r_split
        omega
      have ha_le : |δ_a b i| ≤ (2 ^ (r - 1) : ℤ) := by
        have := hδ_a b i
        have hz : (2 ^ r : ℤ) = 2 * (2 ^ (r - 1) : ℤ) := by exact_mod_cast h2r_split
        omega
      have hmul_bd : (2 ^ r : ℤ) * |η b i| ≤
          ((B_De + 2 ^ (r - 1) * (1 + ∑ t : Fin d, (s_int.coeffs t).natAbs) : ℕ) : ℤ) := by
        have hsum_bd : ∑ t : Fin d, |δ_H b i t * epochSecret hd s_int k t| ≤
            ∑ t : Fin d, (2 ^ (r - 1) : ℤ) * |epochSecret hd s_int k t| := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hH_le t) (abs_nonneg _)
        have htri : (2 ^ r : ℤ) * |η b i| ≤
            (B_De : ℤ) +
              ∑ t : Fin d, (2 ^ (r - 1) : ℤ) * |epochSecret hd s_int k t| + (2 ^ (r - 1) : ℤ) := by
          rw [← abs_of_pos (show (0 : ℤ) < 2 ^ r by exact_mod_cast h2r_pos), ← abs_mul, h2r_eta]
          exact (abs_sub _ _).trans (add_le_add
            ((abs_add_le _ _).trans (add_le_add (he_De b i)
              ((Finset.abs_sum_le_sum_abs _ _).trans hsum_bd))) ha_le)
        have hsum_nat : (∑ t : Fin d, (2 ^ (r - 1) : ℤ) * |epochSecret hd s_int k t|) =
            (2 ^ (r - 1) : ℤ) * ((∑ t : Fin d, (s_int.coeffs t).natAbs : ℕ) : ℤ) := by
          rw [← Finset.mul_sum, hsum_s, Nat.cast_sum]
          congr 1; refine Finset.sum_congr rfl fun t _ => ?_; rw [Int.natCast_natAbs]
        rw [hsum_nat] at htri
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
        linarith [ha_le]
      have hnat : (η b i).natAbs * 2 ^ r ≤
          B_De + 2 ^ (r - 1) * (1 + ∑ t : Fin d, (s_int.coeffs t).natAbs) := by
        rw [← Int.ofNat_le, Nat.cast_mul, mul_comm, Int.natCast_natAbs]
        exact hmul_bd
      rw [← Int.natCast_natAbs]
      exact Int.ofNat_le.mpr ((Nat.le_div_iff_mul_le h2r_pos).mpr hnat)

/-- **Column Selector `Col`**: subtracts the precomputed homomorphic hint product `W_{b, k}` from
`(0, Δ_{q'} • ans'^{(b)}_k)` in `RLWECt d' Q`. -/
@[expose] def colSelect {d' q' Q : ℕ} (ans'_b : Fin d' → ZMod q') (W_bk : RLWECt d' Q) :
    RLWECt d' Q :=
  (0, (bfvDelta Q q' : ZMod Q) • Negacyclic.ofCoeffs fun i => ((ans'_b i).val : ZMod Q)) - W_bk

/-- Closed-form `ℓ_∞` column-selector noise bound: `Δ_{q'} * B_η + B_W + (Q % q')`. -/
@[expose] def colSelectNoiseBound (q' Q B_η B_W : ℕ) : ℕ :=
  bfvDelta Q q' * B_η + B_W + Q % q'

/-- **EpochPIR Lemma 3.5 (`colSelect_phase_and_noise_le`)**: whenever `p ∣ q'`, `2 ≤ p`,
`Q % q' < p` (automatically true when `Q ≡ 1 [MOD q']` or `q' ∣ Q`), `W_{b, k}` encrypts
`Δ_{q'} • h_dot` with noise `≤ B_W`, and `ans'_b - h_dot ≡ (q' / p) • D_col + η_b [ZMOD q']`
with `‖η_b‖_∞ ≤ B_η ≤ q' / p`, `colSelect ans'_b W_{b, k}` is a BFV encryption of `D_col` under
`z` with phase `(bfvDelta Q p : ZMod Q) • castPoly (bfvPlainLift D_col) + castPoly e_Col` and
`‖e_Col‖_∞ ≤ Δ_{q'} * B_η + B_W + (Q % q')`. -/
theorem colSelect_phase_and_noise_le {d' p q' Q B_η B_W : ℕ}
    [NeZero p] [NeZero q'] (hp2 : 2 ≤ p) (hp_dvd : p ∣ q') (hQ_rem : Q % q' < p)
    (z : Negacyclic (ZMod Q) d') (W_bk : RLWECt d' Q) (h_dot : Fin d' → ZMod q')
    (ϵ_W : Negacyclic ℤ d')
    (hW : rlwePhase z W_bk =
      (bfvDelta Q q' : ZMod Q) • castPoly (q := Q) (bfvPlainLift (Negacyclic.ofCoeffs h_dot)) +
        castPoly ϵ_W)
    (hϵ_W : ∀ i : Fin d', |ϵ_W.coeffs i| ≤ B_W)
    (ans'_b : Fin d' → ZMod q') (D_col : Fin d' → ZMod p) (η_b : Fin d' → ℤ)
    (h_ans : ∀ i : Fin d',
      ans'_b i - h_dot i = ((q' / p : ℕ) : ZMod q') * ((D_col i).val : ZMod q') + (η_b i : ZMod q'))
    (hη : ∀ i : Fin d', |η_b i| ≤ B_η) (hη_le : B_η ≤ q' / p) :
    ∃ e_Col : Negacyclic ℤ d',
      rlwePhase z (colSelect ans'_b W_bk) =
        (bfvDelta Q p : ZMod Q) • castPoly (q := Q) (bfvPlainLift (Negacyclic.ofCoeffs D_col)) +
          castPoly e_Col ∧
      ∀ i : Fin d', |e_Col.coeffs i| ≤ colSelectNoiseBound q' Q B_η B_W := by
  have hp_pos : 0 < p := by omega
  have hq'_pos : 0 < q' := NeZero.pos q'
  set Δ' := q' / p
  have hq'_eq : q' = p * Δ' := (Nat.mul_div_cancel' hp_dvd).symm
  have hΔ_eq : bfvDelta Q p = Δ' * bfvDelta Q q' := by
    have hQ : Q = p * (Δ' * bfvDelta Q q') + Q % q' := by
      have h := Nat.div_add_mod Q q'
      dsimp only [bfvDelta]
      calc Q = q' * (Q / q') + Q % q' := h.symm
        _ = (p * Δ') * (Q / q') + Q % q' := by rw [hq'_eq]
        _ = p * (Δ' * (Q / q')) + Q % q' := by ring
    have hdiv : Q / p = (p * (Δ' * bfvDelta Q q') + Q % q') / p := congrArg (· / p) hQ
    rw [Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hQ_rem, add_zero] at hdiv
    exact hdiv
  have hdvd_q' : ∀ i : Fin d',
      (q' : ℤ) ∣ (((ans'_b i).val : ℤ) - ((h_dot i).val : ℤ) -
        (Δ' : ℤ) * ((D_col i).val : ℤ) - η_b i) := fun i => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h_ans i]
    ring
  let K' : Fin d' → ℤ := fun i =>
    (((ans'_b i).val : ℤ) - ((h_dot i).val : ℤ) -
      (Δ' : ℤ) * ((D_col i).val : ℤ) - η_b i) / (q' : ℤ)
  have hdiff_eq : ∀ i : Fin d',
      ((ans'_b i).val : ℤ) - ((h_dot i).val : ℤ) =
        (Δ' : ℤ) * ((D_col i).val : ℤ) + η_b i + (q' : ℤ) * K' i := fun i => by
    have h := Int.mul_ediv_cancel' (hdvd_q' i)
    dsimp only [K']; linarith
  have hK'_bd : ∀ i : Fin d', |K' i| ≤ 1 := fun i => by
    have ha_lt : ((ans'_b i).val : ℤ) < q' := Int.ofNat_lt.mpr (ZMod.val_lt _)
    have ha_nn : (0 : ℤ) ≤ (ans'_b i).val := Int.natCast_nonneg _
    have hh_lt : ((h_dot i).val : ℤ) < q' := Int.ofNat_lt.mpr (ZMod.val_lt _)
    have hh_nn : (0 : ℤ) ≤ (h_dot i).val := Int.natCast_nonneg _
    have hD_le : (Δ' : ℤ) * ((D_col i).val : ℤ) ≤ (q' : ℤ) - Δ' := by
      have hDlt : (D_col i).val ≤ p - 1 := Nat.le_sub_one_of_lt (ZMod.val_lt _)
      have hm : Δ' * (D_col i).val ≤ Δ' * (p - 1) := Nat.mul_le_mul_left Δ' hDlt
      have hmul : Δ' * (p - 1) + Δ' = q' := by
        calc Δ' * (p - 1) + Δ' = Δ' * ((p - 1) + 1) := by ring
          _ = p * Δ' := by rw [Nat.sub_add_cancel (by omega)]; ring
          _ = q' := hq'_eq.symm
      omega
    have hD_nn : (0 : ℤ) ≤ (Δ' : ℤ) * ((D_col i).val : ℤ) := by positivity
    have hη_bd : |η_b i| ≤ Δ' := (hη i).trans (Int.ofNat_le.mpr hη_le)
    have hη_lo : -(Δ' : ℤ) ≤ η_b i := (abs_le.mp hη_bd).1
    have hη_hi : η_b i ≤ Δ' := (abs_le.mp hη_bd).2
    have hΔ_le : 2 * Δ' ≤ q' := by rw [hq'_eq]; exact Nat.mul_le_mul_right Δ' hp2
    have hnum_abs : |((ans'_b i).val : ℤ) - ((h_dot i).val : ℤ) -
        (Δ' : ℤ) * ((D_col i).val : ℤ) - η_b i| < 2 * (q' : ℤ) := by
      rw [abs_lt]; constructor <;> linarith
    have hqK : (q' : ℤ) * |K' i| < 2 * (q' : ℤ) := by
      conv_lhs =>
        rw [← abs_of_pos (show (0 : ℤ) < q' by exact_mod_cast hq'_pos), ← abs_mul,
          Int.mul_ediv_cancel' (hdvd_q' i)]
      exact hnum_abs
    nlinarith
  let e_Col : Negacyclic ℤ d' :=
    Negacyclic.ofCoeffs (fun i =>
      (bfvDelta Q q' : ℤ) * η_b i - ((Q % q' : ℕ) : ℤ) * K' i) - ϵ_W
  refine ⟨e_Col, ?_, fun i => ?_⟩
  · have hq'_mod : (bfvDelta Q q' : ZMod Q) * (q' : ZMod Q) = -((Q % q' : ℕ) : ZMod Q) := by
      have hQ0 : ((q' * bfvDelta Q q' + Q % q' : ℕ) : ZMod Q) = 0 := by
        rw [bfvDelta, Nat.div_add_mod Q q', ZMod.natCast_self]
      push_cast at hQ0
      exact eq_neg_of_add_eq_zero_left (by linear_combination hQ0)
    rw [colSelect, rlwePhase_sub, hW]
    have h0 : rlwePhase z (0, (bfvDelta Q q' : ZMod Q) •
        Negacyclic.ofCoeffs fun i => ((ans'_b i).val : ZMod Q)) =
        (bfvDelta Q q' : ZMod Q) • Negacyclic.ofCoeffs fun i => ((ans'_b i).val : ZMod Q) := by
      simp [rlwePhase]
    rw [h0]
    ext i
    simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, coeffs_castPoly, coeffs_bfvPlainLift, e_Col]
    simp only [Int.cast_natCast]
    have hlhs : (bfvDelta Q q' : ZMod Q) * ((ans'_b i).val : ZMod Q) -
        (bfvDelta Q q' : ZMod Q) * ((h_dot i).val : ZMod Q) =
        (bfvDelta Q q' : ZMod Q) * ((((ans'_b i).val : ℤ) - ((h_dot i).val : ℤ) : ℤ) : ZMod Q) := by
      push_cast; ring
    rw [show (bfvDelta Q q' : ZMod Q) * ((ans'_b i).val : ZMod Q) -
        ((bfvDelta Q q' : ZMod Q) * ((h_dot i).val : ZMod Q) + (ϵ_W.coeffs i : ZMod Q)) =
        ((bfvDelta Q q' : ZMod Q) * ((ans'_b i).val : ZMod Q) -
          (bfvDelta Q q' : ZMod Q) * ((h_dot i).val : ZMod Q)) - (ϵ_W.coeffs i : ZMod Q) by ring,
      hlhs, hdiff_eq i]
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    rw [mul_add, mul_add, ← mul_assoc (bfvDelta Q q' : ZMod Q) (q' : ZMod Q), hq'_mod,
      ← mul_assoc (bfvDelta Q q' : ZMod Q) (Δ' : ZMod Q), mul_comm (bfvDelta Q q' : ZMod Q) Δ',
      ← Nat.cast_mul Δ' (bfvDelta Q q'), ← hΔ_eq]
    ring
  · simp only [e_Col, Negacyclic.coeffs_sub, Pi.sub_apply, colSelectNoiseBound]
    have h1 : |(bfvDelta Q q' : ℤ) * η_b i| ≤ (bfvDelta Q q' : ℤ) * (B_η : ℤ) := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hη i) (Int.natCast_nonneg _)
    have h2 : |((Q % q' : ℕ) : ℤ) * K' i| ≤ ((Q % q' : ℕ) : ℤ) := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      simpa using mul_le_mul_of_nonneg_left (hK'_bd i) (Int.natCast_nonneg (Q % q'))
    have h3 : |ϵ_W.coeffs i| ≤ (B_W : ℤ) := hϵ_W i
    have htri := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3)
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul]
    linarith

/-! ## Section 4: §3.4 Pluggable `RowSelector` Interface (Def 3.7) & `cmuxRowSelector` -/

/-- **Pluggable Row-Selector Interface (`RowSelector`, EpochPIR Def 3.7)**:
abstracts any row-selection scheme mapping `B` column-selected RLWE ciphertexts in `RLWECt d' Q`
(encrypting `B * d'` rows of `D[:, j]`) to a compressed response decoding `D[i*, j]`. -/
structure RowSelector (d' Q p B : ℕ) where
  /-- Row-selector secret key type. -/
  SecretKey : Type
  /-- Public / evaluation key type. -/
  EvalKey : Type
  /-- Per-query row-selection query message type. -/
  Query : Type
  /-- Server response type. -/
  Resp : Type
  /-- Underlying RLWE secret key in `Negacyclic (ZMod Q) d'` shared with `Col`. -/
  rlweSecret : SecretKey → Negacyclic (ZMod Q) d'
  /-- Randomized key generation sampling `(sk, ek)`. -/
  keyGen : ProbComp (SecretKey × EvalKey)
  /-- Randomized query generation for target row `(bStar, lStar) : Fin B × Fin d'`. -/
  query : SecretKey → EvalKey → (Fin B × Fin d') → ProbComp Query
  /-- Deterministic server row selection over `B` column-selected RLWE ciphertexts. -/
  select : EvalKey → Query → (Fin B → RLWECt d' Q) → Resp
  /-- Deterministic client response decoding returning the database entry in `ZMod p`. -/
  decode : SecretKey → (Fin B × Fin d') → Resp → ZMod p

/-- Noise-tolerance correctness predicate for a `RowSelector`: whenever every block `C b` is a
BFV encryption of `cols b` under `Row.rlweSecret sk` with `ℓ_∞` noise at most `B_in`, every
supported key/query execution recovers `(cols bStar).coeffs lStar` exactly. -/
@[expose] def RowSelector.CorrectWithNoiseBound {d' Q p B : ℕ}
    (Row : RowSelector d' Q p B) (B_in : ℕ) : Prop :=
  ∀ (sk : Row.SecretKey) (ek : Row.EvalKey),
    (sk, ek) ∈ (ProbComp.eval Row.keyGen).support →
    ∀ (bStar : Fin B) (lStar : Fin d') (q_row : Row.Query),
      q_row ∈ (ProbComp.eval (Row.query sk ek (bStar, lStar))).support →
      ∀ (cols : Fin B → Negacyclic (ZMod p) d') (C : Fin B → RLWECt d' Q)
        (e_in : Fin B → Negacyclic ℤ d'),
        (∀ b : Fin B,
          rlwePhase (Row.rlweSecret sk) (C b) =
            (bfvDelta Q p : ZMod Q) • castPoly (q := Q) (bfvPlainLift (cols b)) +
              castPoly (e_in b)) →
        (∀ (b : Fin B) (l : Fin d'), |(e_in b).coeffs l| ≤ B_in) →
        Row.decode sk (bStar, lStar) (Row.select ek q_row C) = (cols bStar).coeffs lStar

/-- Concrete server selection for `cmuxRowSelector`: runs `M9`'s `cmuxTree` (`2^v → 1`),
`M9`'s `monomialFold` (slot `lStar → 0`), and `M8`'s `asymModSwitch qA qB`. -/
@[expose] def cmuxRowSelect {d' Q : ℕ} (v bDec ℓ qA qB : ℕ)
    (sel : Fin v → RGSWCt d' Q ℓ) (C_mono : RGSWCt d' Q ℓ)
    (C : Fin (2 ^ v) → RLWECt d' Q) : AsymRLWECt d' qA qB :=
  asymModSwitch qA qB (monomialFold bDec ℓ C_mono (cmuxTree bDec ℓ v sel C))

/-- Concrete client decoding for `cmuxRowSelector`: rescales `AsymRLWECt d' qA qB` back to `Q`,
computes `rlwePhase z`, reads slot `0`, and runs `reinspireRoundDecode Q p`. -/
@[expose] def cmuxRowDecode {d' Q p qA qB : ℕ} (hd' : d' ≠ 0) (z : Negacyclic (ZMod Q) d')
    (resp : AsymRLWECt d' qA qB) : ZMod p :=
  reinspireRoundDecode Q p
    ((rlwePhase z (asymModRescale Q resp)).coeffs ⟨0, Nat.pos_of_ne_zero hd'⟩)

/-- Closed-form `ℓ_∞` noise added by `cmuxRowSelect`: `(v + 1)` RGSW external products plus
asymmetric `(qA, qB)` modulus switching. -/
@[expose] def cmuxRowNoiseBound (d' v ℓ B_u B_rgsw Q qA qB B_z : ℕ) : ℕ :=
  (v + 1) * (2 * ℓ * d' * B_u * B_rgsw) + asymModSwitchNoiseBound Q qA qB d' B_z

/-- Deterministic correctness of `cmuxRowSelect` + `cmuxRowDecode` for arbitrary valid RGSW
selectors `sel`, `C_mono` and secret `z = castPoly z_int` (`‖z_int‖_∞ ≤ B_z`). -/
theorem cmuxRowSelector_deterministic_correct {d' Q p v bDec ℓ qA qB B_u B_rgsw B_z B_in : ℕ}
    [NeZero Q] [NeZero p] (hd' : d' ≠ 0) (hp2 : 2 ≤ p)
    (hQ_dec : Q ≤ 2 ^ (ℓ * bDec)) (hBu : 2 ^ bDec ≤ B_u)
    (hqA : 0 < qA) (hqB : 0 < qB)
    (z_int : Negacyclic ℤ d') (hz : ∀ i : Fin d', |z_int.coeffs i| ≤ B_z)
    (bStar : Fin (2 ^ v)) (lStar : Fin d')
    (sel : Fin v → RGSWCt d' Q ℓ) (e0_sel e1_sel : Fin v → Fin ℓ → Negacyclic ℤ d')
    (hsel : ∀ lvl : Fin v, IsRGSWCt bDec (castPoly (q := Q) z_int)
      (if bStar.val.testBit lvl.val then 1 else 0) (sel lvl) (e0_sel lvl) (e1_sel lvl))
    (he0_sel : ∀ lvl j i, |(e0_sel lvl j).coeffs i| ≤ B_rgsw)
    (he1_sel : ∀ lvl j i, |(e1_sel lvl j).coeffs i| ≤ B_rgsw)
    (C_mono : RGSWCt d' Q ℓ) (e0_m e1_m : Fin ℓ → Negacyclic ℤ d')
    (hmono : IsRGSWCt bDec (castPoly (q := Q) z_int)
      (negacyclicMonomial hd' (2 * d' - lStar.val)) C_mono e0_m e1_m)
    (he0_m : ∀ j i, |(e0_m j).coeffs i| ≤ B_rgsw)
    (he1_m : ∀ j i, |(e1_m j).coeffs i| ≤ B_rgsw)
    (cols : Fin (2 ^ v) → Negacyclic (ZMod p) d') (C : Fin (2 ^ v) → RLWECt d' Q)
    (e_in : Fin (2 ^ v) → Negacyclic ℤ d')
    (hC : ∀ b : Fin (2 ^ v),
      rlwePhase (castPoly (q := Q) z_int) (C b) =
        (bfvDelta Q p : ZMod Q) • castPoly (q := Q) (bfvPlainLift (cols b)) + castPoly (e_in b))
    (hein : ∀ (b : Fin (2 ^ v)) (l : Fin d'), |(e_in b).coeffs l| ≤ B_in)
    (hnoise : 2 * p * (B_in + cmuxRowNoiseBound d' v ℓ B_u B_rgsw Q qA qB B_z) + Q % p < Q) :
    cmuxRowDecode hd' (castPoly (q := Q) z_int) (cmuxRowSelect v bDec ℓ qA qB sel C_mono C) =
      (cols bStar).coeffs lStar := by
  let z := castPoly (q := Q) z_int
  let μ : Fin (2 ^ v) → Negacyclic (ZMod Q) d' := fun b =>
    (bfvDelta Q p : ZMod Q) • castPoly (q := Q) (bfvPlainLift (cols b))
  obtain ⟨e_cmux, hcmux_ph, hcmux_bd⟩ := cmuxTree_correct_and_noise_le bDec ℓ B_u B_rgsw B_in v
    hQ_dec hBu z bStar sel e0_sel e1_sel hsel he0_sel he1_sel C μ e_in hC hein
  let ct_cmux := cmuxTree bDec ℓ v sel C
  have h1 : d' / d' = 1 := Nat.div_self (Nat.pos_of_ne_zero hd')
  let zero1 : Fin (d' / d') :=
    ⟨0, by rw [h1]; exact Nat.zero_lt_one⟩
  have hslot_sum : μ bStar =
      ∑ r2 : Fin d', ∑ w : Fin (d' / d'), (fun r _ => (μ bStar).coeffs r) r2 w •
        negacyclicMonomial hd' (r2.val * (d' / d') + w.val) := by
    conv_lhs => rw [eq_sum_coeffs_smul_negacyclicMonomial hd' (μ bStar)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single zero1]
    · simp [zero1, h1]
    · intro w _ hw
      exfalso; apply hw; ext; have := w.isLt; omega
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hcmux_slot : rlwePhase z ct_cmux =
      (∑ r2 : Fin d', ∑ w : Fin (d' / d'), (fun r _ => (μ bStar).coeffs r) r2 w •
        negacyclicMonomial hd' (r2.val * (d' / d') + w.val)) + castPoly e_cmux := by
    rw [← hslot_sum]; exact hcmux_ph
  have hmono_inst := monomialFold_correct hd' hd' dvd_rfl bDec ℓ B_u B_rgsw
    (B_in + v * (2 * ℓ * d' * B_u * B_rgsw)) hQ_dec hBu z lStar C_mono e0_m e1_m
    (by simpa [h1] using hmono)
    he0_m he1_m ct_cmux (fun r _ => (μ bStar).coeffs r) e_cmux hcmux_slot hcmux_bd
  obtain ⟨hfold_ph, hfold_bd⟩ := hmono_inst
  have hfold_0 := hfold_ph zero1
  let ct_fold := monomialFold bDec ℓ C_mono ct_cmux
  obtain ⟨hms_ph, hms_bd, _⟩ := asymModSwitch_phase_error_le (q_a := qA) (q_b := qB)
    (NeZero.pos Q) hqA hqB z_int hz ct_fold
  set e_fold := negacyclicMonomial (R := ℤ) hd' (2 * d' - lStar.val * (d' / d')) * e_cmux +
    rgswExtNoise bDec ℓ ct_cmux e0_m e1_m
  set e_ms := asymModSwitchPhaseError qA qB z_int ct_fold
  let zeroD : Fin d' := ⟨0, Nat.pos_of_ne_zero hd'⟩
  have hms_0 := congrArg (fun p : Negacyclic (ZMod Q) d' => p.coeffs zeroD) hms_ph
  simp only [Negacyclic.coeffs_add, Pi.add_apply, coeffs_castPoly] at hms_0
  have hmu_lstar : (μ bStar).coeffs lStar =
      ((((cols bStar).coeffs lStar).val : ℤ) * (Q / p : ℕ) : ZMod Q) := by
    simp only [μ, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, coeffs_castPoly,
      coeffs_bfvPlainLift, bfvDelta]
    simp only [Int.cast_natCast]; ring
  rw [cmuxRowDecode, cmuxRowSelect]
  change reinspireRoundDecode Q p
    ((rlwePhase z (asymModRescale Q (asymModSwitch qA qB ct_fold))).coeffs zeroD) = _
  rw [hms_0]
  have hfold_0' : (rlwePhase z ct_fold).coeffs zeroD =
      (μ bStar).coeffs lStar + (e_fold.coeffs zeroD : ZMod Q) := by
    simpa [zeroD, zero1, ct_fold] using hfold_0
  rw [hfold_0', hmu_lstar]
  rw [show (((((cols bStar).coeffs lStar).val : ℤ) * (Q / p : ℕ) : ZMod Q) +
        (e_fold.coeffs zeroD : ZMod Q) + (e_ms.coeffs zeroD : ZMod Q)) =
      (((((cols bStar).coeffs lStar).val : ℤ) * (Q / p : ℕ) +
        (e_fold.coeffs zeroD + e_ms.coeffs zeroD) : ℤ) : ZMod Q) by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]; ring]
  have hnatAbs : (e_fold.coeffs zeroD + e_ms.coeffs zeroD).natAbs ≤
      B_in + cmuxRowNoiseBound d' v ℓ B_u B_rgsw Q qA qB B_z := by
    apply Int.ofNat_le.mp; rw [Int.natCast_natAbs]
    have htri := abs_add_le (e_fold.coeffs zeroD) (e_ms.coeffs zeroD)
    have hf := hfold_bd zeroD
    have hm := hms_bd zeroD
    simp only [cmuxRowNoiseBound]
    push_cast at hf hm ⊢
    linarith
  exact reinspireRoundDecode_eq hp2 ((cols bStar).coeffs lStar) _
    (by have := Nat.mul_le_mul_left (2 * p) hnatAbs; omega)

/-- Concrete `RowSelector` instantiation (`cmuxRowSelector`) using `M9`'s `cmuxTree` (`B = 2^v`),
`M9`'s `monomialFold`, and `M8`'s `asymModSwitch` (`qA, qB`). -/
@[expose] noncomputable def cmuxRowSelector (m' v Q p bDec ℓ qA qB : ℕ) [NeZero Q]
    (zSamp : ProbComp (Negacyclic ℤ (2 ^ m')))
    (eSamp : ProbComp (Negacyclic ℤ (2 ^ m'))) :
    RowSelector (2 ^ m') Q p (2 ^ v) where
  SecretKey := Negacyclic ℤ (2 ^ m')
  EvalKey := Unit
  Query := (Fin v → RGSWCt (2 ^ m') Q ℓ) × RGSWCt (2 ^ m') Q ℓ
  Resp := AsymRLWECt (2 ^ m') qA qB
  rlweSecret z_int := castPoly (q := Q) z_int
  keyGen := do
    let z_int ← zSamp
    return (z_int, ())
  query z_int _ idx := do
    let bStar := idx.1
    let lStar := idx.2
    let z : Negacyclic (ZMod Q) (2 ^ m') := castPoly (q := Q) z_int
    let sel ← OracleComp.pi fun lvl : Fin v => do
      let a0 ← ProbComp.uniform (Fin ℓ → Negacyclic (ZMod Q) (2 ^ m'))
      let a1 ← ProbComp.uniform (Fin ℓ → Negacyclic (ZMod Q) (2 ^ m'))
      let e0 ← OracleComp.replicate ℓ eSamp
      let e1 ← OracleComp.replicate ℓ eSamp
      return rgswEncrypt bDec z (if bStar.val.testBit lvl.val then 1 else 0)
        a0 a1 (fun j => e0.getD j.val 0) (fun j => e1.getD j.val 0)
    let a0_m ← ProbComp.uniform (Fin ℓ → Negacyclic (ZMod Q) (2 ^ m'))
    let a1_m ← ProbComp.uniform (Fin ℓ → Negacyclic (ZMod Q) (2 ^ m'))
    let e0_m ← OracleComp.replicate ℓ eSamp
    let e1_m ← OracleComp.replicate ℓ eSamp
    let C_mono := rgswEncrypt bDec z
      (negacyclicMonomial (two_pow_ne_zero m') (2 * 2 ^ m' - lStar.val))
      a0_m a1_m (fun j => e0_m.getD j.val 0) (fun j => e1_m.getD j.val 0)
    return (sel, C_mono)
  select _ q_row C := cmuxRowSelect v bDec ℓ qA qB q_row.1 q_row.2 C
  decode z_int _ resp := cmuxRowDecode (two_pow_ne_zero m') (castPoly (q := Q) z_int) resp

private theorem cmuxRowSelector_correct_concrete (m' v Q p bDec ℓ qA qB B_z B_rgsw B_in : ℕ)
    [NeZero Q] [NeZero p] (hp2 : 2 ≤ p) (hQ_dec : Q ≤ 2 ^ (ℓ * bDec))
    (hqA : 0 < qA) (hqB : 0 < qB)
    (zSamp eSamp : ProbComp (Negacyclic ℤ (2 ^ m')))
    (hz : ∀ z_int ∈ (ProbComp.eval zSamp).support, ∀ i : Fin (2 ^ m'), |z_int.coeffs i| ≤ B_z)
    (he : ∀ e_int ∈ (ProbComp.eval eSamp).support, ∀ i : Fin (2 ^ m'), |e_int.coeffs i| ≤ B_rgsw)
    (hnoise : 2 * p * (B_in + cmuxRowNoiseBound (2 ^ m') v ℓ (2 ^ bDec) B_rgsw Q qA qB B_z) +
      Q % p < Q)
    (z_int : Negacyclic ℤ (2 ^ m')) (ek : Unit)
    (hsk : (z_int, ek) ∈ (ProbComp.eval (do let z ← zSamp; return (z, ()))).support)
    (bStar : Fin (2 ^ v)) (lStar : Fin (2 ^ m'))
    (q_row : (Fin v → RGSWCt (2 ^ m') Q ℓ) × RGSWCt (2 ^ m') Q ℓ)
    (hq : q_row ∈ (ProbComp.eval (do
      let z : Negacyclic (ZMod Q) (2 ^ m') := castPoly (q := Q) z_int
      let sel ← OracleComp.pi fun lvl : Fin v => do
        let a0 ← ProbComp.uniform (Fin ℓ → Negacyclic (ZMod Q) (2 ^ m'))
        let a1 ← ProbComp.uniform (Fin ℓ → Negacyclic (ZMod Q) (2 ^ m'))
        let e0 ← OracleComp.replicate ℓ eSamp
        let e1 ← OracleComp.replicate ℓ eSamp
        return rgswEncrypt bDec z (if bStar.val.testBit lvl.val then 1 else 0)
          a0 a1 (fun j => e0.getD j.val 0) (fun j => e1.getD j.val 0)
      let a0_m ← ProbComp.uniform (Fin ℓ → Negacyclic (ZMod Q) (2 ^ m'))
      let a1_m ← ProbComp.uniform (Fin ℓ → Negacyclic (ZMod Q) (2 ^ m'))
      let e0_m ← OracleComp.replicate ℓ eSamp
      let e1_m ← OracleComp.replicate ℓ eSamp
      let C_mono := rgswEncrypt bDec z
        (negacyclicMonomial (two_pow_ne_zero m') (2 * 2 ^ m' - lStar.val))
        a0_m a1_m (fun j => e0_m.getD j.val 0) (fun j => e1_m.getD j.val 0)
      return (sel, C_mono))).support)
    (cols : Fin (2 ^ v) → Negacyclic (ZMod p) (2 ^ m')) (C : Fin (2 ^ v) → RLWECt (2 ^ m') Q)
    (e_in : Fin (2 ^ v) → Negacyclic ℤ (2 ^ m'))
    (hC : ∀ b : Fin (2 ^ v), rlwePhase (castPoly (q := Q) z_int) (C b) =
      (bfvDelta Q p : ZMod Q) • castPoly (q := Q) (bfvPlainLift (cols b)) + castPoly (e_in b))
    (hein : ∀ (b : Fin (2 ^ v)) (l : Fin (2 ^ m')), |(e_in b).coeffs l| ≤ B_in) :
    cmuxRowDecode (two_pow_ne_zero m') (castPoly (q := Q) z_int)
      (cmuxRowSelect v bDec ℓ qA qB q_row.1 q_row.2 C) = (cols bStar).coeffs lStar := by
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hsk hq
  obtain ⟨z0, hz0_supp, hz0_eq, _⟩ := hsk
  subst hz0_eq
  obtain ⟨sel, hsel_supp, a0_m, _, a1_m, _, e0_m, he0m_supp, e1_m, he1m_supp, hq_eq⟩ := hq
  rw [ProbComp.mem_support_pi_iff] at hsel_supp
  have hrep_bd : ∀ (L : List (Negacyclic ℤ (2 ^ m'))),
      L ∈ (ProbComp.eval (OracleComp.replicate ℓ eSamp)).support →
      ∀ (j : Fin ℓ) (i : Fin (2 ^ m')), |(L.getD j.val 0).coeffs i| ≤ B_rgsw := by
    intro L hL j i
    have hL' := (ProbComp.mem_support_replicate_iff _ _ _).mp hL
    rcases lt_or_ge j.val L.length with hlt | hge
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact he _ (hL'.2 _ (List.getElem_mem hlt)) i
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]
      simp
  have hsel_ex : ∀ lvl : Fin v, ∃ a0 a1 e0 e1,
      (∀ (j : Fin ℓ) (i : Fin (2 ^ m')), |(e0 j).coeffs i| ≤ (B_rgsw : ℤ)) ∧
      (∀ (j : Fin ℓ) (i : Fin (2 ^ m')), |(e1 j).coeffs i| ≤ (B_rgsw : ℤ)) ∧
      sel lvl = rgswEncrypt bDec (castPoly (q := Q) z_int)
        (if bStar.val.testBit lvl.val then 1 else 0) a0 a1 e0 e1 := fun lvl => by
    have hlvl := hsel_supp lvl
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hlvl
    obtain ⟨a0, _, a1, _, e0L, he0L, e1L, he1L, heq⟩ := hlvl
    exact ⟨a0, a1, fun j => e0L.getD j.val 0, fun j => e1L.getD j.val 0,
      hrep_bd e0L he0L, hrep_bd e1L he1L, heq⟩
  choose a0_s a1_s e0_s e1_s he0_s he1_s hsel_eq using hsel_ex
  have hsel_valid : ∀ lvl : Fin v, IsRGSWCt bDec (castPoly (q := Q) z_int)
      (if bStar.val.testBit lvl.val then 1 else 0) (sel lvl) (e0_s lvl) (e1_s lvl) := fun lvl => by
    rw [hsel_eq lvl]; exact isRGSWCt_rgswEncrypt _ _ _ _ _ _ _
  have hq_pair : q_row = (sel, rgswEncrypt bDec (castPoly (q := Q) z_int)
      (negacyclicMonomial (two_pow_ne_zero m') (2 * 2 ^ m' - lStar.val))
      a0_m a1_m (fun j => e0_m.getD j.val 0) (fun j => e1_m.getD j.val 0)) := hq_eq
  rw [hq_pair]
  exact cmuxRowSelector_deterministic_correct (two_pow_ne_zero m') hp2 hQ_dec le_rfl hqA hqB z_int
    (hz z_int hz0_supp) bStar lStar sel e0_s e1_s hsel_valid he0_s he1_s
    (rgswEncrypt bDec (castPoly (q := Q) z_int)
      (negacyclicMonomial (two_pow_ne_zero m') (2 * 2 ^ m' - lStar.val))
      a0_m a1_m (fun j => e0_m.getD j.val 0) (fun j => e1_m.getD j.val 0))
    (fun j => e0_m.getD j.val 0) (fun j => e1_m.getD j.val 0)
    (isRGSWCt_rgswEncrypt _ _ _ _ _ _ _) (hrep_bd e0_m he0m_supp) (hrep_bd e1_m he1m_supp)
    cols C e_in hC hein hnoise

/-- **Correctness of `cmuxRowSelector` (`cmuxRowSelector_correct`)**: under bounded secret
`zSamp` (`‖z_int‖_∞ ≤ B_z`), bounded RGSW error `eSamp` (`‖e‖_∞ ≤ B_rgsw`), `Q ≤ 2 ^ (ℓ * bDec)`,
and noise threshold `2 * p * (B_in + cmuxRowNoiseBound ...) + Q % p < Q`,
`cmuxRowSelector` satisfies `RowSelector.CorrectWithNoiseBound B_in`. -/
theorem cmuxRowSelector_correct (m' v Q p bDec ℓ qA qB B_z B_rgsw B_in : ℕ)
    [NeZero Q] [NeZero p] (hp2 : 2 ≤ p) (hQ_dec : Q ≤ 2 ^ (ℓ * bDec))
    (hqA : 0 < qA) (hqB : 0 < qB)
    (zSamp eSamp : ProbComp (Negacyclic ℤ (2 ^ m')))
    (hz : ∀ z_int ∈ (ProbComp.eval zSamp).support, ∀ i : Fin (2 ^ m'), |z_int.coeffs i| ≤ B_z)
    (he : ∀ e_int ∈ (ProbComp.eval eSamp).support, ∀ i : Fin (2 ^ m'), |e_int.coeffs i| ≤ B_rgsw)
    (hnoise : 2 * p * (B_in + cmuxRowNoiseBound (2 ^ m') v ℓ (2 ^ bDec) B_rgsw Q qA qB B_z) +
      Q % p < Q) :
    (cmuxRowSelector m' v Q p bDec ℓ qA qB zSamp eSamp).CorrectWithNoiseBound B_in :=
  fun z_int ek hsk bStar lStar q_row hq cols C e_in hC hein =>
    cmuxRowSelector_correct_concrete m' v Q p bDec ℓ qA qB B_z B_rgsw B_in hp2 hQ_dec hqA hqB
      zSamp eSamp hz he hnoise z_int ek hsk bStar lStar q_row hq cols C e_in hC hein

end PaperLib.InformationTheory.Cryptography.ComputationalPIR
