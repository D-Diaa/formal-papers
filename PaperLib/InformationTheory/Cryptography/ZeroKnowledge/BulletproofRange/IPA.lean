/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Bulletproofs Multi-Round Inner-Product Argument (IPA)

This module formalizes the logarithmic-size `k`-round recursive inner-product argument (IPA) of
Bulletproofs (Bünz, Bootle, Boneh, Poelstra, Wuille, and Maxwell, IEEE S&P 2018, Section 3) and
Bootle, Cerulli, Chaidos, Groth, and Petit (EUROCRYPT 2016), proved under standard Lean axioms.

## Main results

- `PaperLib.InformationTheory.Cryptography.ZeroKnowledge.ipa_complete`: unconditional
  completeness for all `k : ℕ`, witnesses `a, b : Fin (2 ^ k) → ZMod q`, and nonzero challenges
  `x : Fin k → (ZMod q)ˣ`, with proof size `2 * k + 2`.
- `PaperLib.InformationTheory.Cryptography.ZeroKnowledge.det_ipaChallengeMatrix_ne_zero` and
  `PaperLib.InformationTheory.Cryptography.ZeroKnowledge.ipa_linearOpen_of_three_sq`: three
  nonzero challenges with pairwise distinct squares invert the `3 × 3` challenge matrix
  `[xᵢ², 1, xᵢ⁻²]` and extract linear openings `(a, b, c)` of `L, P, R`.
- `PaperLib.InformationTheory.Cryptography.ZeroKnowledge.ipa_step_extract` and
  `PaperLib.InformationTheory.Cryptography.ZeroKnowledge.ipa_treeExtract_sound`: from a
  `4 ^ k`-ary accepting transcript tree whose four challenges per node have pairwise distinct
  nonzero squares (sharp: three distinct squares do not force `c = a ⬝ᵥ b`, while four
  arbitrary challenges `{±x, ±y}` only yield two distinct squares), deterministically extracts
  either a valid witness `(a, b)` with `ipaCommit g h u a b = P` or a nontrivial discrete-log
  relation among `(g, h, u)`.
- `PaperLib.InformationTheory.Cryptography.ZeroKnowledge.ipa_extract_split_u`: splitting the
  inner-product generator `u` via two distinct nonzero scaling challenges `w₀ ≠ w₁` (Bünz+ '18,
  Section 4.2) extracts a clean vector commitment opening `msm l g + msm r h' = P_vec` and
  `l ⬝ᵥ r = tHat`, or a nontrivial discrete-log relation.

## References

- B. Bünz, J. Bootle, D. Boneh, A. Poelstra, P. Wuille, and G. Maxwell, *Bulletproofs: Short
  Proofs for Confidential Transactions and More*, 2018 IEEE Symposium on Security and Privacy
  (SP), pp. 315–334, doi:10.1109/SP.2018.00020, OpenAlex:W2883748642.
- J. Bootle, A. Cerulli, P. Chaidos, J. Groth, and C. Petit, *Efficient Zero-Knowledge Arguments
  for Arithmetic Circuits in the Discrete Log Setting*, EUROCRYPT 2016, LNCS 9666, pp. 327–357,
  doi:10.1007/978-3-662-49896-5_12, OpenAlex:W2473389213.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ZeroKnowledge

open Finset Matrix Polynomial

section VectorOps

variable {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Multi-scalar multiplication `∑ i, v i • g i` in a `ZMod q`-module `G`. -/
@[expose] def msm {n : ℕ} (v : Fin n → ZMod q) (g : Fin n → G) : G :=
  ∑ i, v i • g i

/-- The all-ones vector `1ⁿ` in `Fin n → ZMod q`. -/
@[expose] def oneVec (n : ℕ) : Fin n → ZMod q := fun _ => 1

/-- The powers-of-two vector `(1, 2, 4, ..., 2^{n-1})` in `Fin n → ZMod q`. -/
@[expose] def twoPowVec (n : ℕ) : Fin n → ZMod q := fun i => (2 : ZMod q) ^ i.1

/-- The geometric vector `(1, y, y², ..., y^{n-1})` in `Fin n → ZMod q`. -/
@[expose] def powVec (n : ℕ) (y : ZMod q) : Fin n → ZMod q := fun i => y ^ i.1

/-- Entrywise scaling of a generator vector by powers of `s`: `i ↦ s ^ i • g i`. -/
@[expose] def scaleGen {n : ℕ} (s : ZMod q) (g : Fin n → G) : Fin n → G :=
  fun i => (s ^ i.1) • g i

/-- Left half of a length-`2^(k+1)` vector. -/
@[expose] def vecLeft {α : Type*} {k : ℕ} (v : Fin (2 ^ (k + 1)) → α) : Fin (2 ^ k) → α :=
  fun i => v ⟨i.1, by have := i.2; rw [pow_succ]; omega⟩

/-- Right half of a length-`2^(k+1)` vector. -/
@[expose] def vecRight {α : Type*} {k : ℕ} (v : Fin (2 ^ (k + 1)) → α) : Fin (2 ^ k) → α :=
  fun i => v ⟨i.1 + 2 ^ k, by have := i.2; rw [pow_succ]; omega⟩

/-- Concatenation of two length-`2^k` vectors into a length-`2^(k+1)` vector. -/
@[expose] def vecAppend {α : Type*} {k : ℕ} (vL vR : Fin (2 ^ k) → α) :
    Fin (2 ^ (k + 1)) → α :=
  fun i =>
    if h : i.1 < 2 ^ k then vL ⟨i.1, h⟩
    else vR ⟨i.1 - 2 ^ k, by
      have hi : i.1 < 2 ^ k + 2 ^ k := by simpa [pow_succ, mul_two] using i.2
      omega⟩

theorem msm_zero_left {n : ℕ} (g : Fin n → G) : msm (0 : Fin n → ZMod q) g = 0 := by
  simp [msm]

theorem msm_add_left {n : ℕ} (a b : Fin n → ZMod q) (g : Fin n → G) :
    msm (a + b) g = msm a g + msm b g := by
  simp [msm, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem msm_sub_left {n : ℕ} (a b : Fin n → ZMod q) (g : Fin n → G) :
    msm (a - b) g = msm a g - msm b g := by
  simp [msm, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem msm_smul_left {n : ℕ} (c : ZMod q) (a : Fin n → ZMod q) (g : Fin n → G) :
    msm (c • a) g = c • msm a g := by
  simp [msm, Pi.smul_apply, mul_smul, Finset.smul_sum]

theorem msm_finset_sum_left {ι : Type*} {n : ℕ} (s : Finset ι)
    (a : ι → Fin n → ZMod q) (g : Fin n → G) :
    msm (∑ j ∈ s, a j) g = ∑ j ∈ s, msm (a j) g := by
  simp only [msm, Finset.sum_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem msm_scaleGen {n : ℕ} (s : ZMod q) (v : Fin n → ZMod q) (g : Fin n → G) :
    msm v (scaleGen s g) = msm (fun i => v i * s ^ i.1) g := by
  simp [msm, scaleGen, mul_smul]

theorem msm_scaleGen_inv {n : ℕ} (y : (ZMod q)ˣ) (v : Fin n → ZMod q) (g : Fin n → G) :
    msm (fun i => (y : ZMod q) ^ i.1 * v i)
      (scaleGen (((y⁻¹ : (ZMod q)ˣ) : ZMod q)) g) = msm v g := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [scaleGen, smul_smul, mul_assoc]
  have h1 : (y : ZMod q) ^ i.1 * ((y⁻¹ : (ZMod q)ˣ) : ZMod q) ^ i.1 = 1 := by
    rw [← mul_pow, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow]
  rw [mul_comm (v i), ← mul_assoc, h1, one_mul]

private lemma sum_pow_two_succ {M : Type*} [AddCommMonoid M] {k : ℕ}
    (f : Fin (2 ^ (k + 1)) → M) :
    ∑ i : Fin (2 ^ (k + 1)), f i =
      (∑ i : Fin (2 ^ k), vecLeft f i) + ∑ i : Fin (2 ^ k), vecRight f i := by
  have hcast : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
  rw [← Fintype.sum_equiv (finCongr hcast.symm)
    (fun i : Fin (2 ^ k + 2 ^ k) => f (finCongr hcast.symm i)) f (fun _ => rfl)]
  rw [Fin.sum_univ_add]
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ => rfl)
    (Finset.sum_congr rfl fun i _ => congrArg f (Fin.ext (by simp [finCongr])))

theorem dotProduct_split {k : ℕ} (a b : Fin (2 ^ (k + 1)) → ZMod q) :
    a ⬝ᵥ b = vecLeft a ⬝ᵥ vecLeft b + vecRight a ⬝ᵥ vecRight b := by
  simpa [dotProduct, vecLeft, vecRight] using sum_pow_two_succ (fun i => a i * b i)

theorem msm_split {k : ℕ} (a : Fin (2 ^ (k + 1)) → ZMod q) (g : Fin (2 ^ (k + 1)) → G) :
    msm a g = msm (vecLeft a) (vecLeft g) + msm (vecRight a) (vecRight g) := by
  simpa [msm, vecLeft, vecRight] using sum_pow_two_succ (fun i => a i • g i)

@[simp]
theorem vecLeft_vecAppend {α : Type*} {k : ℕ} (u v : Fin (2 ^ k) → α) :
    vecLeft (vecAppend u v) = u := by
  funext i
  simp [vecLeft, vecAppend, i.2]

@[simp]
theorem vecRight_vecAppend {α : Type*} {k : ℕ} (u v : Fin (2 ^ k) → α) :
    vecRight (vecAppend u v) = v := by
  funext i
  have hnot : ¬ (i.1 + 2 ^ k < 2 ^ k) := by omega
  simp [vecRight, vecAppend, hnot]

theorem vecAppend_vecLeft_vecRight {α : Type*} {k : ℕ} (v : Fin (2 ^ (k + 1)) → α) :
    vecAppend (vecLeft v) (vecRight v) = v := by
  funext i
  by_cases h : i.1 < 2 ^ k
  · simp [vecAppend, vecLeft, h]
  · simp only [vecAppend, vecRight, h, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp; omega

theorem vecLeft_eq_and_vecRight_eq_iff {α : Type*} {k : ℕ}
    (u v : Fin (2 ^ (k + 1)) → α) :
    (vecLeft u = vecLeft v ∧ vecRight u = vecRight v) ↔ u = v := by
  constructor
  · rintro ⟨hL, hR⟩
    rw [← vecAppend_vecLeft_vecRight u, ← vecAppend_vecLeft_vecRight v, hL, hR]
  · rintro rfl; exact ⟨rfl, rfl⟩

theorem msm_vecAppend {k : ℕ} (u v : Fin (2 ^ k) → ZMod q) (g : Fin (2 ^ (k + 1)) → G) :
    msm (vecAppend u v) g = msm u (vecLeft g) + msm v (vecRight g) := by
  rw [msm_split, vecLeft_vecAppend, vecRight_vecAppend]

end VectorOps

/-! ### Section 1: Multi-Round Recursive Inner-Product Argument (Bünz+ '18 §3 / Bootle+ '16) -/

section IPA

variable {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Inner-product commitment `P = ∑ i, aᵢ • gᵢ + ∑ i, bᵢ • hᵢ + ⟨a, b⟩ • u`. -/
@[expose] def ipaCommit {k : ℕ} (g h : Fin (2 ^ k) → G) (u : G)
    (a b : Fin (2 ^ k) → ZMod q) : G :=
  msm a g + msm b h + (a ⬝ᵥ b) • u

/-- Left cross-term commitment `L` in one IPA halving step. -/
@[expose] def ipaCrossL {k : ℕ} (g h : Fin (2 ^ (k + 1)) → G) (u : G)
    (a b : Fin (2 ^ (k + 1)) → ZMod q) : G :=
  msm (vecLeft a) (vecRight g) + msm (vecRight b) (vecLeft h) +
    (vecLeft a ⬝ᵥ vecRight b) • u

/-- Right cross-term commitment `R` in one IPA halving step. -/
@[expose] def ipaCrossR {k : ℕ} (g h : Fin (2 ^ (k + 1)) → G) (u : G)
    (a b : Fin (2 ^ (k + 1)) → ZMod q) : G :=
  msm (vecRight a) (vecLeft g) + msm (vecLeft b) (vecRight h) +
    (vecRight a ⬝ᵥ vecLeft b) • u

/-- Folded `g`-generators `g' = x⁻¹ • g_L + x • g_R`. -/
@[expose] def ipaFoldG {k : ℕ} (g : Fin (2 ^ (k + 1)) → G) (x : (ZMod q)ˣ) :
    Fin (2 ^ k) → G :=
  fun i => ((x⁻¹ : (ZMod q)ˣ) : ZMod q) • vecLeft g i + (x : ZMod q) • vecRight g i

/-- Folded `h`-generators `h' = x • h_L + x⁻¹ • h_R`. -/
@[expose] def ipaFoldH {k : ℕ} (h : Fin (2 ^ (k + 1)) → G) (x : (ZMod q)ˣ) :
    Fin (2 ^ k) → G :=
  fun i => (x : ZMod q) • vecLeft h i + ((x⁻¹ : (ZMod q)ˣ) : ZMod q) • vecRight h i

/-- Folded commitment `P' = x² • L + P + x⁻² • R`. -/
@[expose] def ipaFoldP (P L R : G) (x : (ZMod q)ˣ) : G :=
  ((x : ZMod q) ^ 2) • L + P + (((x⁻¹ : (ZMod q)ˣ) : ZMod q) ^ 2) • R

/-- Folded witness vector `a' = x • a_L + x⁻¹ • a_R`. -/
@[expose] def ipaFoldA {k : ℕ} (a : Fin (2 ^ (k + 1)) → ZMod q) (x : (ZMod q)ˣ) :
    Fin (2 ^ k) → ZMod q :=
  (x : ZMod q) • vecLeft a + ((x⁻¹ : (ZMod q)ˣ) : ZMod q) • vecRight a

/-- Folded witness vector `b' = x⁻¹ • b_L + x • b_R`. -/
@[expose] def ipaFoldB {k : ℕ} (b : Fin (2 ^ (k + 1)) → ZMod q) (x : (ZMod q)ˣ) :
    Fin (2 ^ k) → ZMod q :=
  ((x⁻¹ : (ZMod q)ˣ) : ZMod q) • vecLeft b + (x : ZMod q) • vecRight b

/-- Single-step completeness identity for one IPA halving round. -/
theorem ipaCommit_fold [Fact q.Prime] {k : ℕ} (g h : Fin (2 ^ (k + 1)) → G) (u : G)
    (a b : Fin (2 ^ (k + 1)) → ZMod q) (x : (ZMod q)ˣ) :
    ipaCommit (ipaFoldG g x) (ipaFoldH h x) u (ipaFoldA a x) (ipaFoldB b x) =
      ipaFoldP (ipaCommit g h u a b) (ipaCrossL g h u a b) (ipaCrossR g h u a b) x := by
  have hx1 : (x : ZMod q) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hx2 : ((x⁻¹ : (ZMod q)ˣ) : ZMod q) * (x : ZMod q) = 1 := by
    rw [mul_comm, hx1]
  have hg : msm (ipaFoldA a x) (ipaFoldG g x) =
      msm a g + ((x : ZMod q) ^ 2) • msm (vecLeft a) (vecRight g) +
        (((x⁻¹ : (ZMod q)ˣ) : ZMod q) ^ 2) • msm (vecRight a) (vecLeft g) := by
    rw [msm_split a g]
    simp only [msm, ipaFoldA, ipaFoldG, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      smul_add, smul_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [add_mul, add_smul]
    have c1 : (x : ZMod q) * vecLeft a i * ((x⁻¹ : (ZMod q)ˣ) : ZMod q) = vecLeft a i := by
      linear_combination vecLeft a i * hx1
    have c2 : ((x⁻¹ : (ZMod q)ˣ) : ZMod q) * vecRight a i * (x : ZMod q) = vecRight a i := by
      linear_combination vecRight a i * hx2
    have c3 : (x : ZMod q) * vecLeft a i * (x : ZMod q) = (x : ZMod q) ^ 2 * vecLeft a i := by
      ring
    have c4 : ((x⁻¹ : (ZMod q)ˣ) : ZMod q) * vecRight a i * ((x⁻¹ : (ZMod q)ˣ) : ZMod q) =
        ((x⁻¹ : (ZMod q)ˣ) : ZMod q) ^ 2 * vecRight a i := by ring
    rw [c1, c2, c3, c4]; abel
  have hh : msm (ipaFoldB b x) (ipaFoldH h x) =
      msm b h + ((x : ZMod q) ^ 2) • msm (vecRight b) (vecLeft h) +
        (((x⁻¹ : (ZMod q)ˣ) : ZMod q) ^ 2) • msm (vecLeft b) (vecRight h) := by
    rw [msm_split b h]
    simp only [msm, ipaFoldB, ipaFoldH, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      smul_add, smul_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [add_mul, add_smul]
    have c1 : ((x⁻¹ : (ZMod q)ˣ) : ZMod q) * vecLeft b i * (x : ZMod q) = vecLeft b i := by
      linear_combination vecLeft b i * hx2
    have c2 : (x : ZMod q) * vecRight b i * ((x⁻¹ : (ZMod q)ˣ) : ZMod q) = vecRight b i := by
      linear_combination vecRight b i * hx1
    have c3 : (x : ZMod q) * vecRight b i * (x : ZMod q) = (x : ZMod q) ^ 2 * vecRight b i := by
      ring
    have c4 : ((x⁻¹ : (ZMod q)ˣ) : ZMod q) * vecLeft b i * ((x⁻¹ : (ZMod q)ˣ) : ZMod q) =
        ((x⁻¹ : (ZMod q)ˣ) : ZMod q) ^ 2 * vecLeft b i := by ring
    rw [c1, c2, c3, c4]; abel
  have hdot : ipaFoldA a x ⬝ᵥ ipaFoldB b x =
      a ⬝ᵥ b + (x : ZMod q) ^ 2 * (vecLeft a ⬝ᵥ vecRight b) +
        ((x⁻¹ : (ZMod q)ˣ) : ZMod q) ^ 2 * (vecRight a ⬝ᵥ vecLeft b) := by
    rw [dotProduct_split a b]
    simp only [dotProduct, ipaFoldA, ipaFoldB, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination (vecLeft a i * vecLeft b i + vecRight a i * vecRight b i) * hx1
  simp only [ipaCommit, ipaFoldP, ipaCrossL, ipaCrossR, hg, hh, hdot, smul_add, add_smul,
    smul_smul]
  abel

/-- Proof transcript of the `k`-round inner-product argument (`2 * k` cross-term group elements
plus `2` final field scalars, for `2 * k + 2` elements in total). -/
structure IPAProof (q : ℕ) (G : Type*) (k : ℕ) where
  /-- Left cross-term commitments `(L₀, ..., L_{k-1})`. -/
  L : Fin k → G
  /-- Right cross-term commitments `(R₀, ..., R_{k-1})`. -/
  R : Fin k → G
  /-- Final folded `a`-scalar at dimension `1`. -/
  aFinal : ZMod q
  /-- Final folded `b`-scalar at dimension `1`. -/
  bFinal : ZMod q

/-- Communication complexity of an `IPAProof` in group and field elements: `2 * k + 2`. -/
@[expose] def IPAProof.size {k : ℕ} (_pf : IPAProof q G k) : ℕ := 2 * k + 2

/-- Tail of a `(k + 1)`-round IPA proof after peeling off round `0`. -/
@[expose] def IPAProof.tail {k : ℕ} (pf : IPAProof q G (k + 1)) : IPAProof q G k where
  L := Fin.tail pf.L
  R := Fin.tail pf.R
  aFinal := pf.aFinal
  bFinal := pf.bFinal

/-- Recursive `k`-round IPA prover producing a proof of size `2 * k + 2`. -/
@[expose] def ipaProve : {k : ℕ} → (g h : Fin (2 ^ k) → G) → (u : G) →
    (a b : Fin (2 ^ k) → ZMod q) → (Fin k → (ZMod q)ˣ) → IPAProof q G k
  | 0, _, _, _, a, b, _ => ⟨Fin.elim0, Fin.elim0, a 0, b 0⟩
  | _ + 1, g, h, u, a, b, x =>
    let L0 := ipaCrossL g h u a b
    let R0 := ipaCrossR g h u a b
    let sub := ipaProve (ipaFoldG g (x 0)) (ipaFoldH h (x 0)) u
      (ipaFoldA a (x 0)) (ipaFoldB b (x 0)) (Fin.tail x)
    ⟨Fin.cons L0 sub.L, Fin.cons R0 sub.R, sub.aFinal, sub.bFinal⟩

/-- Recursive `k`-round IPA verifier. -/
@[expose] def ipaVerify : {k : ℕ} → (g h : Fin (2 ^ k) → G) → (u P : G) →
    (Fin k → (ZMod q)ˣ) → IPAProof q G k → Prop
  | 0, g, h, u, P, _, pf =>
    ipaCommit g h u (fun _ => pf.aFinal) (fun _ => pf.bFinal) = P
  | _ + 1, g, h, u, P, x, pf =>
    ipaVerify (ipaFoldG g (x 0)) (ipaFoldH h (x 0)) u
      (ipaFoldP P (pf.L 0) (pf.R 0) (x 0)) (Fin.tail x) pf.tail

/-- **Completeness of the `k`-round inner-product argument** (Bünz+ '18, Theorem 1): every
honest proof verifies for all `k : ℕ`, witnesses `a, b`, and nonzero challenges `x`. -/
theorem ipa_complete [Fact q.Prime] : {k : ℕ} → (g h : Fin (2 ^ k) → G) → (u : G) →
    (a b : Fin (2 ^ k) → ZMod q) → (x : Fin k → (ZMod q)ˣ) →
    ipaVerify g h u (ipaCommit g h u a b) x (ipaProve g h u a b x)
  | 0, g, h, u, a, b, _ => by
    simp only [ipaVerify, ipaProve]
    have ha : (fun _ : Fin (2 ^ 0) => a 0) = a := funext fun i => by fin_cases i; rfl
    have hb : (fun _ : Fin (2 ^ 0) => b 0) = b := funext fun i => by fin_cases i; rfl
    rw [ha, hb]
  | k + 1, g, h, u, a, b, x => by
    simp only [ipaVerify, ipaProve, IPAProof.tail, Fin.cons_zero, Fin.tail_cons]
    rw [← ipaCommit_fold]
    exact ipa_complete (ipaFoldG g (x 0)) (ipaFoldH h (x 0)) u
      (ipaFoldA a (x 0)) (ipaFoldB b (x 0)) (Fin.tail x)

/-! ### Section 2: IPA Tree Extraction and Witness-Extended Soundness -/

/-- A nontrivial discrete-logarithm relation among the generators `(g, h, u)`. -/
@[expose] def IsDLRelation {n : ℕ} (g h : Fin n → G) (u : G)
    (α β : Fin n → ZMod q) (γ : ZMod q) : Prop :=
  msm α g + msm β h + γ • u = 0 ∧ (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0)

/-- Existence of a nontrivial discrete-logarithm relation among `(g, h, u)` over `ZMod q`. -/
@[expose] def HasDLRelation (q : ℕ) {n : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    (g h : Fin n → G) (u : G) : Prop :=
  ∃ α β γ, IsDLRelation (q := q) g h u α β γ

private lemma msm_vecAppend_foldG {k : ℕ} (g : Fin (2 ^ (k + 1)) → G)
    (a' : Fin (2 ^ k) → ZMod q) (x : (ZMod q)ˣ) :
    msm (vecAppend (((x⁻¹ : (ZMod q)ˣ) : ZMod q) • a') ((x : ZMod q) • a')) g =
      msm a' (ipaFoldG g x) := by
  rw [msm_vecAppend, msm_smul_left, msm_smul_left]
  simp only [msm, ipaFoldG, smul_add, smul_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm (((x⁻¹ : (ZMod q)ˣ) : ZMod q)) (a' i), mul_comm ((x : ZMod q)) (a' i)]

private lemma msm_vecAppend_foldH {k : ℕ} (h : Fin (2 ^ (k + 1)) → G)
    (b' : Fin (2 ^ k) → ZMod q) (x : (ZMod q)ˣ) :
    msm (vecAppend ((x : ZMod q) • b') (((x⁻¹ : (ZMod q)ˣ) : ZMod q) • b')) h =
      msm b' (ipaFoldH h x) := by
  rw [msm_vecAppend, msm_smul_left, msm_smul_left]
  simp only [msm, ipaFoldH, smul_add, smul_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm ((x : ZMod q)) (b' i), mul_comm (((x⁻¹ : (ZMod q)ˣ) : ZMod q)) (b' i)]

/-- A nontrivial DL relation on folded generators `(g', h', u)` lifts to `(g, h, u)`. -/
theorem hasDLRelation_of_fold [Fact q.Prime] {k : ℕ} (g h : Fin (2 ^ (k + 1)) → G) (u : G)
    (x : (ZMod q)ˣ) (hrel : HasDLRelation q (ipaFoldG g x) (ipaFoldH h x) u) :
    HasDLRelation q g h u := by
  rcases hrel with ⟨α', β', γ, heq, hne⟩
  refine ⟨vecAppend (((x⁻¹ : (ZMod q)ˣ) : ZMod q) • α') ((x : ZMod q) • α'),
    vecAppend ((x : ZMod q) • β') (((x⁻¹ : (ZMod q)ˣ) : ZMod q) • β'), γ, ?_, ?_⟩
  · rw [msm_vecAppend_foldG, msm_vecAppend_foldH, heq]
  · rcases hne with hα | hβ | hγ
    · left
      intro hzero
      have hL : vecLeft (vecAppend (((x⁻¹ : (ZMod q)ˣ) : ZMod q) • α') ((x : ZMod q) • α')) =
          0 := by rw [hzero]; rfl
      rw [vecLeft_vecAppend] at hL
      apply hα; funext i
      have hi := congrFun hL i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left (x⁻¹ : (ZMod q)ˣ).ne_zero
    · right; left
      intro hzero
      have hL : vecLeft (vecAppend ((x : ZMod q) • β') (((x⁻¹ : (ZMod q)ˣ) : ZMod q) • β')) =
          0 := by rw [hzero]; rfl
      rw [vecLeft_vecAppend] at hL
      apply hβ; funext i
      have hi := congrFun hL i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left x.ne_zero
    · exact Or.inr (Or.inr hγ)

/-- The `3 × 3` challenge matrix with rows `[xᵢ², 1, xᵢ⁻²]` for three nonzero challenges. -/
@[expose] def ipaChallengeMatrix (x : Fin 3 → (ZMod q)ˣ) : Matrix (Fin 3) (Fin 3) (ZMod q) :=
  fun i j =>
    match j with
    | ⟨0, _⟩ => (x i : ZMod q) ^ 2
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => ((x i : ZMod q) ^ 2)⁻¹

/-- The `3 × 3` IPA challenge matrix has nonzero determinant whenever the three challenges
have pairwise distinct nonzero squares. -/
theorem det_ipaChallengeMatrix_ne_zero [Fact q.Prime] (x : Fin 3 → (ZMod q)ˣ)
    (hsq : Pairwise fun i j : Fin 3 => (x i : ZMod q) ^ 2 ≠ (x j : ZMod q) ^ 2) :
    (ipaChallengeMatrix x).det ≠ 0 := by
  let t : Fin 3 → ZMod q := fun i => (x i : ZMod q) ^ 2
  have ht0 : t 0 ≠ 0 := pow_ne_zero 2 (x 0).ne_zero
  have ht1 : t 1 ≠ 0 := pow_ne_zero 2 (x 1).ne_zero
  have ht2 : t 2 ≠ 0 := pow_ne_zero 2 (x 2).ne_zero
  have h01 : t 0 - t 1 ≠ 0 := sub_ne_zero.mpr (hsq (by decide : (0 : Fin 3) ≠ 1))
  have h02 : t 0 - t 2 ≠ 0 := sub_ne_zero.mpr (hsq (by decide : (0 : Fin 3) ≠ 2))
  have h12 : t 1 - t 2 ≠ 0 := sub_ne_zero.mpr (hsq (by decide : (1 : Fin 3) ≠ 2))
  have hmul : (t 0 * t 1 * t 2) * (ipaChallengeMatrix x).det =
      (t 1 - t 2) * (t 0 - t 1) * (t 0 - t 2) := by
    rw [Matrix.det_fin_three]
    simp only [ipaChallengeMatrix, t]
    field_simp [ht0, ht1, ht2]
    ring
  intro hdet
  rw [hdet, mul_zero] at hmul
  exact mul_ne_zero (mul_ne_zero h12 h01) h02 hmul.symm

/-- A polynomial of degree at most `n - 1` vanishing at `n` pairwise distinct points over a
prime field is identically zero. -/
theorem coeff_eq_zero_of_sum_pow_eq_zero [Fact q.Prime] {n : ℕ}
    (c : Fin n → ZMod q) (y : Fin n → ZMod q) (hy : Function.Injective y)
    (hvan : ∀ j : Fin n, ∑ i : Fin n, y j ^ i.1 * c i = 0) :
    ∀ i : Fin n, c i = 0 := by
  let p : (ZMod q)[X] := ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ i.1
  have hp_coeff : ∀ i : Fin n, p.coeff i.1 = c i := fun i => by
    change (Polynomial.lcoeff (ZMod q) i.1) p = c i
    simp only [p, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      have hne : i.1 ≠ k.1 := fun h => hki (Fin.ext h.symm)
      simp [hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hp_eval : ∀ j : Fin n, p.eval (y j) = 0 := fun j => by
    change (Polynomial.evalRingHom (y j)) p = 0
    simp only [p, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Polynomial.eval_X]
    simpa [mul_comm] using hvan j
  have hp_zero : p = 0 := by
    by_contra hne
    have hdeg : p.natDegree < n := by
      cases n with
      | zero => exact absurd (by simp [p]) hne
      | succ m =>
        refine Nat.lt_succ_of_le (Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_)
        calc (Polynomial.C (c i) * Polynomial.X ^ i.1).natDegree
            ≤ (Polynomial.C (c i)).natDegree + (Polynomial.X ^ i.1).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 0 + i.1 := by simp
          _ ≤ m := by omega
    have hsub : Finset.univ.image y ⊆ p.roots.toFinset := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
      exact hp_eval j
    have hcard1 : (Finset.univ.image y).card = n := by
      rw [Finset.card_image_of_injective _ hy, Finset.card_fin]
    have hcard2 : p.roots.toFinset.card ≤ p.natDegree :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p)
    have := (Finset.card_le_card hsub).trans hcard2
    omega
  intro i
  rw [← hp_coeff i, hp_zero, Polynomial.coeff_zero]

/-- Shared linear-combination helper for inverting the `3 × 3` IPA challenge matrix. -/
private lemma ipa_inv_row_eq [Fact q.Prime] {k : ℕ}
    (g h : Fin (2 ^ (k + 1)) → G) (u P L R : G)
    (x : Fin 3 → (ZMod q)ˣ)
    (hsq : Pairwise fun i j : Fin 3 => (x i : ZMod q) ^ 2 ≠ (x j : ZMod q) ^ 2)
    (a' b' : Fin 3 → Fin (2 ^ k) → ZMod q)
    (hacc : ∀ i : Fin 3,
      ipaCommit (ipaFoldG g (x i)) (ipaFoldH h (x i)) u (a' i) (b' i) =
        ipaFoldP P L R (x i))
    (r : Fin 3) :
    let N := (ipaChallengeMatrix x)⁻¹
    let A : Fin 3 → Fin (2 ^ (k + 1)) → ZMod q := fun i =>
      vecAppend (((x i)⁻¹ : (ZMod q)ˣ).val • a' i) ((x i : ZMod q) • a' i)
    let B : Fin 3 → Fin (2 ^ (k + 1)) → ZMod q := fun i =>
      vecAppend ((x i : ZMod q) • b' i) (((x i)⁻¹ : (ZMod q)ˣ).val • b' i)
    let C : Fin 3 → ZMod q := fun i => a' i ⬝ᵥ b' i
    msm (∑ j : Fin 3, N r j • A j) g + msm (∑ j : Fin 3, N r j • B j) h +
        (∑ j : Fin 3, N r j * C j) • u = ![L, P, R] r := by
  intro N A B C
  let M := ipaChallengeMatrix x
  have hNM : N * M = 1 :=
    Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr (det_ipaChallengeMatrix_ne_zero x hsq))
  have hEq : ∀ i : Fin 3, msm (A i) g + msm (B i) h + C i • u =
      M i 0 • L + M i 1 • P + M i 2 • R := fun i => by
    rw [msm_vecAppend_foldG, msm_vecAppend_foldH]
    have hRHS : ipaFoldP P L R (x i) = M i 0 • L + M i 1 • P + M i 2 • R := by
      simp only [ipaFoldP, M, ipaChallengeMatrix, one_smul, Units.val_inv_eq_inv_val, inv_pow]
    rw [← hRHS]
    exact hacc i
  have hsum : msm (∑ j : Fin 3, N r j • A j) g + msm (∑ j : Fin 3, N r j • B j) h +
      (∑ j : Fin 3, N r j * C j) • u =
      ∑ j : Fin 3, N r j • (msm (A j) g + msm (B j) h + C j • u) := by
    simp only [msm_finset_sum_left, msm_smul_left, Finset.sum_smul, smul_add, smul_smul,
      Finset.sum_add_distrib]
  rw [hsum]
  calc ∑ j : Fin 3, N r j • (msm (A j) g + msm (B j) h + C j • u)
      = ∑ j : Fin 3, N r j • (M j 0 • L + M j 1 • P + M j 2 • R) :=
        Finset.sum_congr rfl fun j _ => by rw [hEq j]
    _ = (∑ j : Fin 3, N r j * M j 0) • L + (∑ j : Fin 3, N r j * M j 1) • P +
          (∑ j : Fin 3, N r j * M j 2) • R := by
        simp only [smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul]
    _ = (N * M) r 0 • L + (N * M) r 1 • P + (N * M) r 2 • R := by simp [Matrix.mul_apply]
    _ = ![L, P, R] r := by rw [hNM]; fin_cases r <;> simp [Matrix.one_apply]

/-- Three-challenge linear opening extraction: from three nonzero challenges with pairwise
distinct squares and valid folded commitments, inverts the `3 × 3` challenge matrix to extract
linear openings of `L`, `P`, `R` under `(g, h, u)`. -/
theorem ipa_linearOpen_of_three_sq [Fact q.Prime] {k : ℕ}
    (g h : Fin (2 ^ (k + 1)) → G) (u P L R : G)
    (x : Fin 3 → (ZMod q)ˣ)
    (hsq : Pairwise fun i j : Fin 3 => (x i : ZMod q) ^ 2 ≠ (x j : ZMod q) ^ 2)
    (a' b' : Fin 3 → Fin (2 ^ k) → ZMod q)
    (hacc : ∀ i : Fin 3,
      ipaCommit (ipaFoldG g (x i)) (ipaFoldH h (x i)) u (a' i) (b' i) =
        ipaFoldP P L R (x i)) :
    ∃ aP bP : Fin (2 ^ (k + 1)) → ZMod q, ∃ cP : ZMod q,
      msm aP g + msm bP h + cP • u = P :=
  ⟨_, _, _, ipa_inv_row_eq g h u P L R x hsq a' b' hacc 1⟩

/-- Degree-3 vanishing helper: if `u_L, u_R, p_L, p_R, v_L, v_R` satisfy
`t • u_R + p_R + t⁻¹ • v_R = t • (t • u_L + p_L + t⁻¹ • v_L)` at four pairwise distinct
nonzero squares `t`, then `u_L = 0`, `u_R = p_L`, `v_L = p_R`, and `v_R = 0`. -/
private lemma shift_eq_of_four_nonzero_sq [Fact q.Prime] {m : ℕ}
    (t : Fin 4 → ZMod q) (ht_inj : Function.Injective t) (ht_ne : ∀ i, t i ≠ 0)
    (uL uR pL pR vL vR : Fin m → ZMod q)
    (hrel : ∀ i : Fin 4, ∀ idx : Fin m,
      t i * uR idx + pR idx + (t i)⁻¹ * vR idx =
        t i * (t i * uL idx + pL idx + (t i)⁻¹ * vL idx)) :
    uL = 0 ∧ uR = pL ∧ vL = pR ∧ vR = 0 := by
  have hcoord : ∀ idx : Fin m,
      uL idx = 0 ∧ uR idx = pL idx ∧ vL idx = pR idx ∧ vR idx = 0 := fun idx => by
    let c : Fin 4 → ZMod q := fun d =>
      match d with
      | ⟨0, _⟩ => -vR idx
      | ⟨1, _⟩ => vL idx - pR idx
      | ⟨2, _⟩ => pL idx - uR idx
      | ⟨3, _⟩ => uL idx
    have hvan : ∀ i : Fin 4, ∑ d : Fin 4, t i ^ d.1 * c d = 0 := fun i => by
      have hmul := congrArg (t i * ·) (hrel i idx)
      have hti : t i * (t i)⁻¹ = 1 := mul_inv_cancel₀ (ht_ne i)
      rw [Fin.sum_univ_four]
      change t i ^ 0 * (-vR idx) + t i ^ 1 * (vL idx - pR idx) +
        t i ^ 2 * (pL idx - uR idx) + t i ^ 3 * uL idx = 0
      linear_combination -hmul + (vR idx - t i * vL idx) * hti
    have h0 := coeff_eq_zero_of_sum_pow_eq_zero c t ht_inj hvan
    exact ⟨h0 3, (sub_eq_zero.mp (h0 2)).symm, sub_eq_zero.mp (h0 1), neg_eq_zero.mp (h0 0)⟩
  exact ⟨funext fun i => (hcoord i).1, funext fun i => (hcoord i).2.1,
    funext fun i => (hcoord i).2.2.1, funext fun i => (hcoord i).2.2.2⟩

/-- **Single-step IPA extraction** (Bünz+ '18, Theorem 1, Appendix A): from four accepting
folded witnesses under nonzero challenges with pairwise distinct squares, deterministically
extracts either a valid witness `(a, b)` for `P` or a nontrivial discrete-log relation among
`(g, h, u)`. -/
theorem ipa_step_extract [Fact q.Prime] {k : ℕ}
    (g h : Fin (2 ^ (k + 1)) → G) (u P L R : G)
    (x : Fin 4 → (ZMod q)ˣ)
    (hsq : Pairwise fun i j : Fin 4 => (x i : ZMod q) ^ 2 ≠ (x j : ZMod q) ^ 2)
    (a' b' : Fin 4 → Fin (2 ^ k) → ZMod q)
    (hacc : ∀ i : Fin 4,
      ipaCommit (ipaFoldG g (x i)) (ipaFoldH h (x i)) u (a' i) (b' i) =
        ipaFoldP P L R (x i)) :
    (∃ a b : Fin (2 ^ (k + 1)) → ZMod q, ipaCommit g h u a b = P) ∨
      HasDLRelation q g h u := by
  let x3 : Fin 3 → (ZMod q)ˣ := fun j => x j.castSucc
  let M := ipaChallengeMatrix x3
  let N := M⁻¹
  let t : Fin 4 → ZMod q := fun i => (x i : ZMod q) ^ 2
  let A : Fin 4 → Fin (2 ^ (k + 1)) → ZMod q := fun i =>
    vecAppend (((x i)⁻¹ : (ZMod q)ˣ).val • a' i) ((x i : ZMod q) • a' i)
  let B : Fin 4 → Fin (2 ^ (k + 1)) → ZMod q := fun i =>
    vecAppend ((x i : ZMod q) • b' i) (((x i)⁻¹ : (ZMod q)ˣ).val • b' i)
  let C : Fin 4 → ZMod q := fun i => a' i ⬝ᵥ b' i
  let aL := ∑ j : Fin 3, N 0 j • A j.castSucc
  let bL := ∑ j : Fin 3, N 0 j • B j.castSucc
  let cL := ∑ j : Fin 3, N 0 j * C j.castSucc
  let aP := ∑ j : Fin 3, N 1 j • A j.castSucc
  let bP := ∑ j : Fin 3, N 1 j • B j.castSucc
  let cP := ∑ j : Fin 3, N 1 j * C j.castSucc
  let aR := ∑ j : Fin 3, N 2 j • A j.castSucc
  let bR := ∑ j : Fin 3, N 2 j • B j.castSucc
  let cR := ∑ j : Fin 3, N 2 j * C j.castSucc
  have hsq3 : Pairwise fun i j : Fin 3 => (x3 i : ZMod q) ^ 2 ≠ (x3 j : ZMod q) ^ 2 :=
    fun i j hij => hsq (fun h => hij (Fin.castSucc_injective _ h))
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr (det_ipaChallengeMatrix_ne_zero x3 hsq3)
  have hNM : N * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hMN : M * N = 1 := Matrix.mul_nonsing_inv M hdet
  have hL : msm aL g + msm bL h + cL • u = L :=
    ipa_inv_row_eq g h u P L R x3 hsq3 (fun j => a' j.castSucc)
      (fun j => b' j.castSucc) (fun j => hacc j.castSucc) 0
  have hP : msm aP g + msm bP h + cP • u = P :=
    ipa_inv_row_eq g h u P L R x3 hsq3 (fun j => a' j.castSucc)
      (fun j => b' j.castSucc) (fun j => hacc j.castSucc) 1
  have hR : msm aR g + msm bR h + cR • u = R :=
    ipa_inv_row_eq g h u P L R x3 hsq3 (fun j => a' j.castSucc)
      (fun j => b' j.castSucc) (fun j => hacc j.castSucc) 2
  have hEq3 : msm (A 3) g + msm (B 3) h + C 3 • u = t 3 • L + P + (t 3)⁻¹ • R := by
    rw [msm_vecAppend_foldG, msm_vecAppend_foldH]
    have hRHS : ipaFoldP P L R (x 3) = t 3 • L + P + (t 3)⁻¹ • R := by
      simp only [ipaFoldP, t, Units.val_inv_eq_inv_val, inv_pow]
    rw [← hRHS]
    exact hacc 3
  let dA := A 3 - (t 3 • aL + aP + (t 3)⁻¹ • aR)
  let dB := B 3 - (t 3 • bL + bP + (t 3)⁻¹ • bR)
  let dC := C 3 - (t 3 * cL + cP + (t 3)⁻¹ * cR)
  by_cases hrel : dA ≠ 0 ∨ dB ≠ 0 ∨ dC ≠ 0
  · right
    refine ⟨dA, dB, dC, ?_, hrel⟩
    have h3 : msm (A 3) g + msm (B 3) h + C 3 • u =
        t 3 • (msm aL g + msm bL h + cL • u) + (msm aP g + msm bP h + cP • u) +
          (t 3)⁻¹ • (msm aR g + msm bR h + cR • u) := by
      rw [hL, hP, hR]; exact hEq3
    have hsub : (msm (A 3) g + msm (B 3) h + C 3 • u) -
        (t 3 • (msm aL g + msm bL h + cL • u) + (msm aP g + msm bP h + cP • u) +
          (t 3)⁻¹ • (msm aR g + msm bR h + cR • u)) = 0 := sub_eq_zero.mpr h3
    rw [← hsub]
    simp only [dA, dB, dC, msm_sub_left, msm_add_left, msm_smul_left, sub_smul, add_smul,
      smul_add, smul_smul]
    abel
  · push Not at hrel
    rcases hrel with ⟨hdA, hdB, _hdC⟩
    have hMN_lin : ∀ (V : Fin 3 → Fin (2 ^ (k + 1)) → ZMod q) (j : Fin 3),
        t j.castSucc • (∑ r : Fin 3, N 0 r • V r) + (∑ r : Fin 3, N 1 r • V r) +
          (t j.castSucc)⁻¹ • (∑ r : Fin 3, N 2 r • V r) = V j := fun V j => by
      funext idx
      simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
      calc ∑ r : Fin 3, t j.castSucc * (N 0 r * V r idx) + ∑ r : Fin 3, N 1 r * V r idx +
            ∑ r : Fin 3, (t j.castSucc)⁻¹ * (N 2 r * V r idx)
          = ∑ r : Fin 3, (M j 0 * N 0 r + M j 1 * N 1 r + M j 2 * N 2 r) * V r idx := by
            simp only [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ => ?_
            simp only [M, ipaChallengeMatrix, x3, t]; ring
        _ = ∑ r : Fin 3, (M * N) j r * V r idx := by
            refine Finset.sum_congr rfl fun r _ => ?_
            simp [Matrix.mul_apply, Fin.sum_univ_three]
        _ = V j idx := by
            have h1 : ∀ r : Fin 3, (M * N) j r = if j = r then 1 else 0 := fun r => by
              rw [hMN, Matrix.one_apply]
            simp only [h1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
              ↓reduceIte]
    have hA_all : ∀ i : Fin 4, A i = t i • aL + aP + (t i)⁻¹ • aR := fun i => by
      fin_cases i
      · exact (hMN_lin (fun j => A j.castSucc) 0).symm
      · exact (hMN_lin (fun j => A j.castSucc) 1).symm
      · exact (hMN_lin (fun j => A j.castSucc) 2).symm
      · exact sub_eq_zero.mp hdA
    have hB_all : ∀ i : Fin 4, B i = t i • bL + bP + (t i)⁻¹ • bR := fun i => by
      fin_cases i
      · exact (hMN_lin (fun j => B j.castSucc) 0).symm
      · exact (hMN_lin (fun j => B j.castSucc) 1).symm
      · exact (hMN_lin (fun j => B j.castSucc) 2).symm
      · exact sub_eq_zero.mp hdB
    have ht_inj : Function.Injective t := fun i j hij => by
      by_contra hne; exact hsq hne hij
    have ht_ne : ∀ i : Fin 4, t i ≠ 0 := fun i => pow_ne_zero 2 (x i).ne_zero
    have ha_shift : vecLeft aL = 0 ∧ vecRight aL = vecLeft aP ∧
        vecLeft aR = vecRight aP ∧ vecRight aR = 0 :=
      shift_eq_of_four_nonzero_sq t ht_inj ht_ne
        (vecLeft aL) (vecRight aL) (vecLeft aP) (vecRight aP) (vecLeft aR) (vecRight aR)
        fun i idx => by
          have hrelA : vecRight (A i) idx = t i * vecLeft (A i) idx := by
            simp only [A, vecLeft_vecAppend, vecRight_vecAppend, Pi.smul_apply, smul_eq_mul, t]
            rw [Units.val_inv_eq_inv_val]
            field_simp [(x i).ne_zero]
          have hL_i := congrFun (congrArg vecLeft (hA_all i)) idx
          have hR_i := congrFun (congrArg vecRight (hA_all i)) idx
          simp only [vecLeft, vecRight, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hL_i hR_i
          change vecRight (A i) idx = t i * vecLeft (A i) idx at hrelA
          simp only [vecLeft, vecRight] at hrelA ⊢
          rw [hL_i, hR_i] at hrelA
          exact hrelA
    have hb_shift : vecRight bL = 0 ∧ vecLeft bL = vecRight bP ∧
        vecRight bR = vecLeft bP ∧ vecLeft bR = 0 :=
      shift_eq_of_four_nonzero_sq t ht_inj ht_ne
        (vecRight bL) (vecLeft bL) (vecRight bP) (vecLeft bP) (vecRight bR) (vecLeft bR)
        fun i idx => by
          have hrelB : vecLeft (B i) idx = t i * vecRight (B i) idx := by
            simp only [B, vecLeft_vecAppend, vecRight_vecAppend, Pi.smul_apply, smul_eq_mul, t]
            rw [Units.val_inv_eq_inv_val]
            field_simp [(x i).ne_zero]
          have hL_i := congrFun (congrArg vecLeft (hB_all i)) idx
          have hR_i := congrFun (congrArg vecRight (hB_all i)) idx
          simp only [vecLeft, vecRight, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hL_i hR_i
          change vecLeft (B i) idx = t i * vecRight (B i) idx at hrelB
          simp only [vecLeft, vecRight] at hrelB ⊢
          rw [hL_i, hR_i] at hrelB
          exact hrelB
    have ha'_eq : ∀ i : Fin 4, a' i = ipaFoldA aP (x i) := fun i => by
      funext idx
      have hL_i := congrFun (congrArg vecLeft (hA_all i)) idx
      simp only [A, vecLeft_vecAppend, Pi.smul_apply, smul_eq_mul] at hL_i
      have hL1 : vecLeft aL idx = 0 := congrFun ha_shift.1 idx
      have hL2 : vecLeft aR idx = vecRight aP idx := congrFun ha_shift.2.2.1 idx
      change (((x i)⁻¹ : (ZMod q)ˣ) : ZMod q) * a' i idx =
        t i * vecLeft aL idx + vecLeft aP idx + (t i)⁻¹ * vecLeft aR idx at hL_i
      rw [hL1, hL2, mul_zero, zero_add] at hL_i
      have hmul := congrArg ((x i : ZMod q) * ·) hL_i
      simp only [ipaFoldA, Pi.add_apply, Pi.smul_apply, smul_eq_mul, t] at hmul ⊢
      rw [Units.val_inv_eq_inv_val] at hmul ⊢
      field_simp [(x i).ne_zero] at hmul ⊢
      linear_combination hmul
    have hb'_eq : ∀ i : Fin 4, b' i = ipaFoldB bP (x i) := fun i => by
      funext idx
      have hR_i := congrFun (congrArg vecRight (hB_all i)) idx
      simp only [B, vecRight_vecAppend, Pi.smul_apply, smul_eq_mul] at hR_i
      have hR1 : vecRight bL idx = 0 := congrFun hb_shift.1 idx
      have hR2 : vecRight bR idx = vecLeft bP idx := congrFun hb_shift.2.2.1 idx
      change (((x i)⁻¹ : (ZMod q)ˣ) : ZMod q) * b' i idx =
        t i * vecRight bL idx + vecRight bP idx + (t i)⁻¹ * vecRight bR idx at hR_i
      rw [hR1, hR2, mul_zero, zero_add] at hR_i
      have hmul := congrArg ((x i : ZMod q) * ·) hR_i
      simp only [ipaFoldB, Pi.add_apply, Pi.smul_apply, smul_eq_mul, t] at hmul ⊢
      rw [Units.val_inv_eq_inv_val] at hmul ⊢
      field_simp [(x i).ne_zero] at hmul ⊢
      linear_combination hmul
    have hC_eq : ∀ j : Fin 3,
        C j.castSucc = M j 0 * (vecLeft aP ⬝ᵥ vecRight bP) +
          M j 1 * (aP ⬝ᵥ bP) + M j 2 * (vecRight aP ⬝ᵥ vecLeft bP) := fun j => by
      simp only [C, ha'_eq, hb'_eq, dotProduct_split aP bP, M, ipaChallengeMatrix, x3, one_mul]
      simp only [dotProduct, ipaFoldA, ipaFoldB, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [Units.val_inv_eq_inv_val]
      field_simp [(x j.castSucc).ne_zero]
      ring
    have hcP_eq : cP = aP ⬝ᵥ bP := by
      calc cP = ∑ j : Fin 3, N 1 j * (M j 0 * (vecLeft aP ⬝ᵥ vecRight bP) +
            M j 1 * (aP ⬝ᵥ bP) + M j 2 * (vecRight aP ⬝ᵥ vecLeft bP)) :=
            Finset.sum_congr rfl fun j _ => by rw [hC_eq j]
        _ = (∑ j : Fin 3, N 1 j * M j 0) * (vecLeft aP ⬝ᵥ vecRight bP) +
            (∑ j : Fin 3, N 1 j * M j 1) * (aP ⬝ᵥ bP) +
            (∑ j : Fin 3, N 1 j * M j 2) * (vecRight aP ⬝ᵥ vecLeft bP) := by
            simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul]
        _ = (N * M) 1 0 * (vecLeft aP ⬝ᵥ vecRight bP) +
            (N * M) 1 1 * (aP ⬝ᵥ bP) +
            (N * M) 1 2 * (vecRight aP ⬝ᵥ vecLeft bP) := by
            simp [Matrix.mul_apply]
        _ = aP ⬝ᵥ bP := by
            rw [hNM]
            simp only [Matrix.one_apply, Fin.ext_iff]
            norm_num
    left
    refine ⟨aP, bP, ?_⟩
    rw [ipaCommit, ← hcP_eq]
    exact hP

/-- A `4 ^ k`-ary accepting transcript tree for the `k`-round inner-product argument, with four
nonzero challenges having pairwise distinct squares at every internal node. -/
inductive IPATree (q : ℕ) (G : Type*) : ℕ → Type _ where
  /-- Leaf transcript at dimension `1` (`k = 0`). -/
  | leaf (aFinal bFinal : ZMod q) : IPATree q G 0
  /-- Internal node at depth `k + 1` with four challenges having pairwise distinct squares. -/
  | node {k : ℕ} (L R : G) (x : Fin 4 → (ZMod q)ˣ)
      (hsq : Pairwise fun i j : Fin 4 => (x i : ZMod q) ^ 2 ≠ (x j : ZMod q) ^ 2)
      (children : Fin 4 → IPATree q G k) : IPATree q G (k + 1)

/-- Acceptance predicate for a `4 ^ k`-ary IPA transcript tree. -/
@[expose] def IPATree.Accepts : {k : ℕ} → (g h : Fin (2 ^ k) → G) → (u P : G) →
    IPATree q G k → Prop
  | 0, g, h, u, P, .leaf a b =>
    ipaCommit g h u (fun _ => a) (fun _ => b) = P
  | _ + 1, g, h, u, P, .node L R x _ children =>
    ∀ i : Fin 4, (children i).Accepts (ipaFoldG g (x i)) (ipaFoldH h (x i)) u
      (ipaFoldP P L R (x i))

/-- **Multi-round IPA tree-extraction soundness** (Bünz+ '18, Theorem 1): from any accepting
`4 ^ k`-ary transcript tree with pairwise distinct challenge squares at each node,
deterministically extracts either a valid opening `(a, b)` of `P` or a nontrivial
discrete-logarithm relation among `(g, h, u)`. -/
theorem ipa_treeExtract_sound [Fact q.Prime] : {k : ℕ} → (g h : Fin (2 ^ k) → G) → (u P : G) →
    (tree : IPATree q G k) → tree.Accepts g h u P →
    (∃ a b : Fin (2 ^ k) → ZMod q, ipaCommit g h u a b = P) ∨ HasDLRelation q g h u
  | 0, _, _, _, _, .leaf a b, hacc => Or.inl ⟨fun _ => a, fun _ => b, hacc⟩
  | _ + 1, g, h, u, P, .node L R x hsq children, hacc => by
    have hsub : ∀ i : Fin 4,
        (∃ a b, ipaCommit (ipaFoldG g (x i)) (ipaFoldH h (x i)) u a b =
          ipaFoldP P L R (x i)) ∨ HasDLRelation q (ipaFoldG g (x i)) (ipaFoldH h (x i)) u :=
      fun i => ipa_treeExtract_sound _ _ _ _ (children i) (hacc i)
    by_cases hdl : ∃ i : Fin 4, HasDLRelation q (ipaFoldG g (x i)) (ipaFoldH h (x i)) u
    · rcases hdl with ⟨i, hi⟩
      exact Or.inr (hasDLRelation_of_fold g h u (x i) hi)
    · push Not at hdl
      have hwit : ∀ i : Fin 4,
          ∃ a b, ipaCommit (ipaFoldG g (x i)) (ipaFoldH h (x i)) u a b =
            ipaFoldP P L R (x i) :=
        fun i => (hsub i).resolve_right (hdl i)
      choose a' b' hab' using hwit
      exact ipa_step_extract g h u P L R x hsq a' b' hab'

/-- Splitting `u` via two distinct nonzero scaling challenges `w₀ ≠ w₁` (Bünz+ '18, §4.2):
from IPA witnesses for `P_vec + (wⱼ * tHat) • u` under `(g, scaleGen y⁻¹ h, wⱼ • u)`, extracts
either a clean witness `(l, r)` satisfying both `l ⬝ᵥ r = tHat` and
`msm l g + msm r (scaleGen y⁻¹ h) = P_vec`, or a nontrivial DL relation among `(g, h, u)`. -/
theorem ipa_extract_split_u [Fact q.Prime] {k : ℕ} (g h : Fin (2 ^ k) → G) (u P_vec : G)
    (y : (ZMod q)ˣ) (tHat : ZMod q) (w₀ w₁ : (ZMod q)ˣ) (hw : w₀ ≠ w₁)
    (l₀ r₀ l₁ r₁ : Fin (2 ^ k) → ZMod q)
    (h0 : ipaCommit g (scaleGen (((y⁻¹ : (ZMod q)ˣ) : ZMod q)) h) ((w₀ : ZMod q) • u) l₀ r₀ =
      P_vec + ((w₀ : ZMod q) * tHat) • u)
    (h1 : ipaCommit g (scaleGen (((y⁻¹ : (ZMod q)ˣ) : ZMod q)) h) ((w₁ : ZMod q) • u) l₁ r₁ =
      P_vec + ((w₁ : ZMod q) * tHat) • u) :
    (l₀ ⬝ᵥ r₀ = tHat ∧
        msm l₀ g + msm r₀ (scaleGen (((y⁻¹ : (ZMod q)ˣ) : ZMod q)) h) = P_vec) ∨
      HasDLRelation q g h u := by
  let dL := l₀ - l₁
  let dR : Fin (2 ^ k) → ZMod q := fun i => (r₀ i - r₁ i) * ((y⁻¹ : (ZMod q)ˣ) : ZMod q) ^ i.1
  let dU := (w₀ : ZMod q) * (l₀ ⬝ᵥ r₀ - tHat) - (w₁ : ZMod q) * (l₁ ⬝ᵥ r₁ - tHat)
  have hzero : msm dL g + msm dR h + dU • u = 0 := by
    have hsub : (ipaCommit g (scaleGen (((y⁻¹ : (ZMod q)ˣ) : ZMod q)) h)
          ((w₀ : ZMod q) • u) l₀ r₀ - (P_vec + ((w₀ : ZMod q) * tHat) • u)) -
      (ipaCommit g (scaleGen (((y⁻¹ : (ZMod q)ˣ) : ZMod q)) h)
          ((w₁ : ZMod q) • u) l₁ r₁ - (P_vec + ((w₁ : ZMod q) * tHat) • u)) = 0 := by
      rw [h0, h1, sub_self, sub_self, sub_self]
    rw [← hsub]
    simp only [ipaCommit, dL, dR, dU, msm_sub_left, msm_scaleGen, smul_smul]
    have hR : msm (fun i => (r₀ i - r₁ i) * ((y⁻¹ : (ZMod q)ˣ) : ZMod q) ^ i.1) h =
        msm (fun i => r₀ i * ((y⁻¹ : (ZMod q)ˣ) : ZMod q) ^ i.1) h -
          msm (fun i => r₁ i * ((y⁻¹ : (ZMod q)ˣ) : ZMod q) ^ i.1) h := by
      rw [← msm_sub_left]
      congr 1; funext i; simp only [Pi.sub_apply]; ring
    have hU : ((w₀ : ZMod q) * (l₀ ⬝ᵥ r₀ - tHat) - (w₁ : ZMod q) * (l₁ ⬝ᵥ r₁ - tHat)) • u =
        ((l₀ ⬝ᵥ r₀ * (w₀ : ZMod q)) • u - ((w₀ : ZMod q) * tHat) • u) -
          ((l₁ ⬝ᵥ r₁ * (w₁ : ZMod q)) • u - ((w₁ : ZMod q) * tHat) • u) := by
      simp only [← sub_smul]; congr 1; ring
    rw [hR, hU]; abel
  by_cases hne : dL ≠ 0 ∨ dR ≠ 0 ∨ dU ≠ 0
  · exact Or.inr ⟨dL, dR, dU, hzero, hne⟩
  · push Not at hne
    rcases hne with ⟨hdL, hdR, hdU⟩
    have hl : l₀ = l₁ := sub_eq_zero.mp hdL
    have hr : r₀ = r₁ := funext fun i => by
      have hi := congrFun hdR i
      simp only [dR, Pi.zero_apply] at hi
      exact sub_eq_zero.mp
        ((mul_eq_zero.mp hi).resolve_right (pow_ne_zero i.1 (y⁻¹ : (ZMod q)ˣ).ne_zero))
    have hdot : l₀ ⬝ᵥ r₀ = tHat := by
      have hU' : ((w₀ : ZMod q) - (w₁ : ZMod q)) * (l₀ ⬝ᵥ r₀ - tHat) = 0 := by
        dsimp only [dU] at hdU
        rw [← hl, ← hr] at hdU
        linear_combination hdU
      have hne_w : (w₀ : ZMod q) - (w₁ : ZMod q) ≠ 0 :=
        sub_ne_zero.mpr (fun h => hw (Units.ext h))
      exact sub_eq_zero.mp ((mul_eq_zero.mp hU').resolve_left hne_w)
    left
    refine ⟨hdot, ?_⟩
    simp only [ipaCommit, hdot, smul_smul, mul_comm tHat] at h0
    exact add_right_cancel h0

end IPA

end PaperLib.InformationTheory.Cryptography.ZeroKnowledge
