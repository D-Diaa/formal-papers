/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Cslib.Probability.PMF
public import PaperLib.InformationTheory.Coding.FoldableCode

import CslibFrontier.Probability.PMF.UniformBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multilinear Sumcheck, ZeroCheck, and Permutation Grand-Product Primitives

This module provides reusable algebraic primitives for multilinear polynomial interactive oracle
proofs over arbitrary finite fields `F`:

1. **Polymorphic degree-`d` multilinear sumcheck (`sumcheckVerify`, `sumcheck_soundness`)**:
   verifier predicate, honest prover `polySumcheckHonestH` for any degree-`d` polynomial gate on
   `K` multilinear tables, perfect completeness, and `d * ν / |F|` soundness error.
2. **Multilinear Schwartz–Zippel (`mleEval_eq_zero_prob_le`)**: `Pr[mleEval v z = 0] ≤ ν / |F|` for
   any nonzero `v : Fin (2 ^ ν) → F`.
3. **Star-cycle permutations and binary-tree grand products (`starCyclePerm`, `grandProdTree`,
   `perm_grandProd_soundness`)**: explicit bijection construction from disjoint star-wiring graphs,
   inversion-free binary-tree grand product verification, and `2 * |ι| / |F|` soundness for
   permutation grand-product checks over arbitrary finite index types `ι`.

## Main definitions

* `PaperLib.Complexity.evalPolyVec`, `PaperLib.Complexity.sumcheckVerify`,
  `PaperLib.Complexity.polySumcheckHonestH`: polymorphic degree-`d` sumcheck protocol.
* `PaperLib.Complexity.starCyclePerm`, `PaperLib.Complexity.grandProdTree`: explicit star-cycle
  wiring permutations and binary-tree grand products.

## Main results

* `PaperLib.Complexity.sumcheck_honest_complete`, `PaperLib.Complexity.sumcheck_soundness`:
  completeness and `d * ν / |F|` soundness of degree-`d` polynomial sumcheck.
* `PaperLib.Complexity.mleEval_eq_zero_prob_le`: multilinear Schwartz–Zippel bound `ν / |F|`.
* `PaperLib.Complexity.forall_val_starCyclePerm_iff`,
  `PaperLib.Complexity.grandProdTree_root_eq_prod`,
  `PaperLib.Complexity.perm_grandProd_soundness`: permutation and grand-product soundness.

## References

* L. Lund, L. Fortnow, H. Karloff, and N. Nisan, *Algebraic methods for interactive proof systems*,
  Journal of the ACM **39**(4) (1992), 859–868, `doi:10.1145/146585.146605`.
* B. Chen, B. Bünz, D. Boneh, and Z. Zhang, *HyperPlonk: Plonk with linear-time prover and
  high-degree custom gates*, Advances in Cryptology – EUROCRYPT 2023, Part II, LNCS **14005**,
  Springer, 499–530, `doi:10.1007/978-3-031-30617-4_17`.

## Tags

sumcheck, ZeroCheck, Schwartz–Zippel, grand product, PLONK
-/

public section

open scoped BigOperators ENNReal
open Cslib.Probability PaperLib.Coding

namespace PaperLib.Complexity

universe u v

/-! ### 1. Polymorphic Degree-`d` Multilinear Sumcheck and Multilinear Schwartz–Zippel -/

/-- Evaluate a univariate polynomial of degree `≤ d` given by its coefficient vector
`c : Fin (d + 1) → F`. -/
@[expose]
def evalPolyVec {F : Type u} [CommRing F] {d : ℕ} (c : Fin (d + 1) → F) (x : F) : F :=
  ∑ j : Fin (d + 1), c j * x ^ j.val

/-- Convert a degree-`≤ d` coefficient vector into a `Polynomial F`. -/
noncomputable def toPoly {F : Type u} [CommRing F] {d : ℕ} (c : Fin (d + 1) → F) : Polynomial F :=
  ∑ j : Fin (d + 1), Polynomial.C (c j) * Polynomial.X ^ j.val

theorem toPoly_eval {F : Type u} [CommRing F] {d : ℕ} (c : Fin (d + 1) → F) (x : F) :
    (toPoly c).eval x = evalPolyVec c x := by
  change (Polynomial.evalRingHom x) (toPoly c) = evalPolyVec c x
  simp [toPoly, evalPolyVec, map_sum]

theorem toPoly_natDegree_le {F : Type u} [CommRing F] {d : ℕ} (c : Fin (d + 1) → F) :
    (toPoly c).natDegree ≤ d := by
  refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun j _ ↦ ?_
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    ((Polynomial.natDegree_X_pow_le j.val).trans (Nat.le_of_lt_succ j.isLt))

/-- Extract the coefficient vector `Fin (d + 1) → F` of a polynomial of degree `≤ d`. -/
noncomputable def polyCoeffs {F : Type u} [CommRing F] (d : ℕ) (p : Polynomial F) :
    Fin (d + 1) → F :=
  fun j ↦ p.coeff j.val

theorem evalPolyVec_polyCoeffs {F : Type u} [CommRing F] {d : ℕ} {p : Polynomial F}
    (hp : p.natDegree ≤ d) (x : F) :
    evalPolyVec (polyCoeffs d p) x = p.eval x := by
  unfold evalPolyVec polyCoeffs
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ p.coeff i * x ^ i) (d + 1)

/-- Prefix of `r : Fin ν → F` of length `k ≤ ν`. -/
@[expose]
def scPrefix {F : Type u} {ν k : ℕ} (hk : k ≤ ν) (r : Fin ν → F) : Fin k → F :=
  fun t ↦ r ⟨t.val, lt_of_lt_of_le t.isLt hk⟩

/-- Recursively fold a length-`2 ^ ν` vector along `k ≤ ν` challenges. -/
@[expose]
def scFoldPrefix {F : Type u} [CommRing F] :
    {ν k : ℕ} → (hk : k ≤ ν) → (Fin (2 ^ ν) → F) → (Fin k → F) → (Fin (2 ^ (ν - k)) → F)
  | _, 0, _, m, _ => m
  | 0, _ + 1, hk, _, _ => absurd hk (by omega)
  | ν' + 1, k' + 1, hk, m, β =>
    fun idx ↦ scFoldPrefix (ν := ν') (k := k') (Nat.le_of_succ_le_succ hk)
      (foldMsg (β 0) m) (β ∘ Fin.succ) (idx.cast (by congr 1; omega))

private lemma scFoldPrefix_succ_snoc {F : Type u} [CommRing F] :
    ∀ {ν k : ℕ} (hk : k + 1 ≤ ν) (m : Fin (2 ^ ν) → F) (r : Fin ν → F),
      scFoldPrefix hk m (scPrefix hk r) =
        foldMsg (r ⟨k, hk⟩)
          (fun idx : Fin (2 ^ ((ν - (k + 1)) + 1)) ↦
            scFoldPrefix (Nat.le_of_succ_le hk) m (scPrefix (Nat.le_of_succ_le hk) r)
              (idx.cast (by congr 1; omega)))
  | 0, _, hk, _, _ => absurd hk (by omega)
  | _ + 1, 0, _, m, r => by
    funext i
    simp [scFoldPrefix, foldMsg_apply, splitLeft_apply, splitRight_apply, scPrefix]
  | ν' + 1, k' + 1, hk, m, r => by
    funext i
    have ih := congrFun (scFoldPrefix_succ_snoc (ν := ν') (k := k') (Nat.le_of_succ_le_succ hk)
      (foldMsg (r 0) m) (r ∘ Fin.succ)) (i.cast (by congr 1; omega))
    have hpre1 : scPrefix hk r ∘ Fin.succ = scPrefix (Nat.le_of_succ_le_succ hk) (r ∘ Fin.succ) :=
      rfl
    have hpre2 : scPrefix (Nat.le_of_succ_le hk) r ∘ Fin.succ =
        scPrefix (Nat.le_of_succ_le (Nat.le_of_succ_le_succ hk)) (r ∘ Fin.succ) := rfl
    have h0a : scPrefix hk r 0 = r 0 := rfl
    have h0b : scPrefix (Nat.le_of_succ_le hk) r 0 = r 0 := rfl
    simp only [scFoldPrefix, hpre1, hpre2, h0a, h0b]
    rw [ih]
    simp only [foldMsg_apply, splitLeft_apply, splitRight_apply, Function.comp_apply, Fin.succ_mk]
    have hfin : ∀ {n : ℕ} (f : Fin n → F) {a b : Fin n}, a.val = b.val → f a = f b :=
      fun f _ _ h ↦ congrArg f (Fin.ext h)
    congr 1; congr 1; apply hfin
    simp [show ν' + 1 - (k' + 1 + 1) = ν' - (k' + 1) by omega]

private lemma scFoldPrefix_full {F : Type u} [CommRing F] :
    ∀ {ν : ℕ} (m : Fin (2 ^ ν) → F) (r : Fin ν → F),
      scFoldPrefix le_rfl m r ⟨0, by positivity⟩ = mleEval m r
  | 0, m, r => by simp [scFoldPrefix]
  | ν' + 1, m, r => by
    rw [scFoldPrefix]
    exact (scFoldPrefix_full (ν := ν') (foldMsg (r 0) m) (r ∘ Fin.succ)).trans
      (mleEval_succ m r).symm

/-- Running claim in a degree-`d` sumcheck protocol. -/
@[expose]
def sumcheckClaim {F : Type u} [CommRing F] {d ν : ℕ} (claim : F)
    (H : (k : Fin ν) → (Fin k.val → F) → Fin (d + 1) → F) (r : Fin ν → F) :
    (k : ℕ) → k ≤ ν → F
  | 0, _ => claim
  | k + 1, hk => evalPolyVec (H ⟨k, hk⟩ (scPrefix (Nat.le_of_lt hk) r)) (r ⟨k, hk⟩)

@[simp] theorem sumcheckClaim_zero {F : Type u} [CommRing F] {d ν : ℕ} (claim : F)
    (H : (k : Fin ν) → (Fin k.val → F) → Fin (d + 1) → F) (r : Fin ν → F) (h : 0 ≤ ν) :
    sumcheckClaim claim H r 0 h = claim := rfl

@[simp] theorem sumcheckClaim_succ {F : Type u} [CommRing F] {d ν k : ℕ} (claim : F)
    (H : (k : Fin ν) → (Fin k.val → F) → Fin (d + 1) → F) (r : Fin ν → F) (hk : k + 1 ≤ ν) :
    sumcheckClaim claim H r (k + 1) hk =
      evalPolyVec (H ⟨k, hk⟩ (scPrefix (Nat.le_of_lt hk) r)) (r ⟨k, hk⟩) := rfl

/-- Verifier acceptance predicate for a `ν`-round degree-`d` sumcheck with check `finalVal`. -/
@[expose] def sumcheckVerify {F : Type u} [CommRing F] [DecidableEq F] (d ν : ℕ) (claim : F)
    (H : (k : Fin ν) → (Fin k.val → F) → Fin (d + 1) → F) (r : Fin ν → F) (finalVal : F) : Bool :=
  ((List.finRange ν).all fun k ↦
    let h := H k (scPrefix (Nat.le_of_lt k.isLt) r)
    decide (evalPolyVec h 0 + evalPolyVec h 1 =
      sumcheckClaim claim H r k.val (Nat.le_of_lt k.isLt)))
  && decide (sumcheckClaim claim H r ν le_rfl = finalVal)

/-- `sumcheckVerify` accepts iff every round polynomial satisfies the sum consistency check and
the final claim matches `finalVal`. -/
theorem sumcheckVerify_eq_true_iff {F : Type u} [CommRing F] [DecidableEq F] (d ν : ℕ) (claim : F)
    (H : (k : Fin ν) → (Fin k.val → F) → Fin (d + 1) → F) (r : Fin ν → F) (finalVal : F) :
    sumcheckVerify d ν claim H r finalVal = true ↔
      (∀ k : Fin ν,
        evalPolyVec (H k (scPrefix (Nat.le_of_lt k.isLt) r)) 0 +
          evalPolyVec (H k (scPrefix (Nat.le_of_lt k.isLt) r)) 1 =
          sumcheckClaim claim H r k.val (Nat.le_of_lt k.isLt)) ∧
      sumcheckClaim claim H r ν le_rfl = finalVal := by
  simp [sumcheckVerify]

/-- Honest degree-`d` sumcheck prover for any polynomial gate `GPoly` of degree `≤ d` evaluated on
`K` multilinearly-extended tables `vs : Fin K → Fin (2 ^ ν) → F`. -/
noncomputable def polySumcheckHonestH {F : Type u} [CommRing F] {d ν K : ℕ}
    (GPoly : (Fin K → Polynomial F) → Polynomial F)
    (vs : Fin K → Fin (2 ^ ν) → F) :
    (k : Fin ν) → (Fin k.val → F) → Fin (d + 1) → F :=
  fun k pre ↦
    let cur (a : Fin K) : Fin (2 ^ ((ν - 1 - k.val) + 1)) → F := fun idx ↦
      scFoldPrefix (Nat.le_of_lt k.isLt) (vs a) pre (idx.cast (by congr 1; omega))
    let p : Polynomial F :=
      ∑ xRest : Fin (2 ^ (ν - 1 - k.val)),
        GPoly fun a ↦
          Polynomial.C (splitLeft (cur a) xRest) +
          Polynomial.C (splitRight (cur a) xRest - splitLeft (cur a) xRest) * Polynomial.X
    polyCoeffs d p

/-- Honest intermediate sumcheck claim after fixing `k ≤ ν` variables. -/
@[expose]
def polySumcheckClaim {F : Type u} [CommRing F] {ν K : ℕ}
    (G : (Fin K → F) → F) (vs : Fin K → Fin (2 ^ ν) → F)
    (k : ℕ) (hk : k ≤ ν) (pre : Fin k → F) : F :=
  ∑ xRest : Fin (2 ^ (ν - k)), G fun a ↦ scFoldPrefix hk (vs a) pre xRest

private lemma sum_fin_pow_succ_sc {μ : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin (2 ^ (μ + 1)) → M) :
    (∑ idx : Fin (2 ^ (μ + 1)), f idx) =
      (∑ i : Fin (2 ^ μ), f ⟨i.val, by have := pow_succ 2 μ; omega⟩) +
      (∑ i : Fin (2 ^ μ), f ⟨2 ^ μ + i.val, by have := pow_succ 2 μ; omega⟩) := by
  have h2 : 2 ^ (μ + 1) = 2 ^ μ + 2 ^ μ := by rw [pow_succ]; omega
  have heq : (∑ idx : Fin (2 ^ (μ + 1)), f idx) =
      ∑ idx : Fin (2 ^ μ + 2 ^ μ), f (Fin.cast h2.symm idx) :=
    Fintype.sum_equiv (Fin.castOrderIso h2).toEquiv _ _ fun _ ↦ rfl
  rw [heq, Fin.sum_univ_add]
  congr 1

/-- Evaluation of `polySumcheckHonestH` at any point `α : F` advances the honest sumcheck claim. -/
theorem evalPolyVec_polySumcheckHonestH {F : Type u} [CommRing F] {d ν K : ℕ}
    (G : (Fin K → F) → F) (GPoly : (Fin K → Polynomial F) → Polynomial F)
    (hdeg : ∀ q : Fin K → Polynomial F, (∀ a, (q a).natDegree ≤ 1) → (GPoly q).natDegree ≤ d)
    (heval : ∀ (q : Fin K → Polynomial F) (x : F), (GPoly q).eval x = G fun a ↦ (q a).eval x)
    (vs : Fin K → Fin (2 ^ ν) → F) (k : Fin ν) (r : Fin ν → F) (α : F) :
    evalPolyVec (polySumcheckHonestH (d := d) GPoly vs k (scPrefix (Nat.le_of_lt k.isLt) r)) α =
      ∑ xRest : Fin (2 ^ (ν - 1 - k.val)),
        G fun a ↦ foldMsg α (fun idx : Fin (2 ^ ((ν - 1 - k.val) + 1)) ↦
          scFoldPrefix (Nat.le_of_lt k.isLt) (vs a) (scPrefix (Nat.le_of_lt k.isLt) r)
            (idx.cast (by congr 1; omega))) xRest := by
  unfold polySumcheckHonestH
  have hpdeg : (∑ xRest : Fin (2 ^ (ν - 1 - k.val)),
      GPoly fun a ↦
        Polynomial.C (splitLeft (fun idx : Fin (2 ^ ((ν - 1 - k.val) + 1)) ↦
          scFoldPrefix (Nat.le_of_lt k.isLt) (vs a) (scPrefix (Nat.le_of_lt k.isLt) r)
            (idx.cast (by congr 1; omega))) xRest) +
        Polynomial.C (splitRight (fun idx : Fin (2 ^ ((ν - 1 - k.val) + 1)) ↦
          scFoldPrefix (Nat.le_of_lt k.isLt) (vs a) (scPrefix (Nat.le_of_lt k.isLt) r)
            (idx.cast (by congr 1; omega))) xRest -
          splitLeft (fun idx : Fin (2 ^ ((ν - 1 - k.val) + 1)) ↦
            scFoldPrefix (Nat.le_of_lt k.isLt) (vs a) (scPrefix (Nat.le_of_lt k.isLt) r)
              (idx.cast (by congr 1; omega))) xRest) * Polynomial.X).natDegree ≤ d := by
    refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun xRest _ ↦ ?_
    refine hdeg _ fun a ↦ (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  rw [evalPolyVec_polyCoeffs hpdeg]
  change (Polynomial.evalRingHom α) (∑ xRest, _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun xRest _ ↦ ?_
  change (GPoly _).eval α = _
  rw [heval]
  congr 1; funext a
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    foldMsg_apply]
  ring

private lemma polySumcheckClaim_honest_sum {F : Type u} [CommRing F] {d ν K : ℕ}
    (G : (Fin K → F) → F) (GPoly : (Fin K → Polynomial F) → Polynomial F)
    (hdeg : ∀ q : Fin K → Polynomial F, (∀ a, (q a).natDegree ≤ 1) → (GPoly q).natDegree ≤ d)
    (heval : ∀ (q : Fin K → Polynomial F) (x : F), (GPoly q).eval x = G fun a ↦ (q a).eval x)
    (vs : Fin K → Fin (2 ^ ν) → F) (k : Fin ν) (r : Fin ν → F) :
    evalPolyVec (polySumcheckHonestH (d := d) GPoly vs k (scPrefix (Nat.le_of_lt k.isLt) r)) 0 +
      evalPolyVec (polySumcheckHonestH (d := d) GPoly vs k (scPrefix (Nat.le_of_lt k.isLt) r)) 1 =
      polySumcheckClaim G vs k.val (Nat.le_of_lt k.isLt) (scPrefix (Nat.le_of_lt k.isLt) r) := by
  rw [evalPolyVec_polySumcheckHonestH G GPoly hdeg heval,
    evalPolyVec_polySumcheckHonestH G GPoly hdeg heval]
  unfold polySumcheckClaim
  have hcast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (f : Fin (2 ^ n₂) → F),
      (∑ i : Fin (2 ^ n₁), f (i.cast (congrArg (2 ^ ·) h))) = ∑ i : Fin (2 ^ n₂), f i := by
    rintro n₁ _ rfl f; rfl
  rw [← hcast (show (ν - 1 - k.val) + 1 = ν - k.val by omega)]
  rw [sum_fin_pow_succ_sc]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> congr 1 <;> funext a <;>
    simp [foldMsg_apply, splitLeft_apply, splitRight_apply]

private lemma polySumcheckClaim_honest_eval {F : Type u} [CommRing F] {d ν K : ℕ}
    (G : (Fin K → F) → F) (GPoly : (Fin K → Polynomial F) → Polynomial F)
    (hdeg : ∀ q : Fin K → Polynomial F, (∀ a, (q a).natDegree ≤ 1) → (GPoly q).natDegree ≤ d)
    (heval : ∀ (q : Fin K → Polynomial F) (x : F), (GPoly q).eval x = G fun a ↦ (q a).eval x)
    (vs : Fin K → Fin (2 ^ ν) → F) (k : Fin ν) (r : Fin ν → F) :
    evalPolyVec (polySumcheckHonestH (d := d) GPoly vs k (scPrefix (Nat.le_of_lt k.isLt) r))
        (r k) =
      polySumcheckClaim G vs (k.val + 1) (Nat.succ_le_of_lt k.isLt)
        (scPrefix (Nat.succ_le_of_lt k.isLt) r) := by
  rw [evalPolyVec_polySumcheckHonestH G GPoly hdeg heval]
  unfold polySumcheckClaim
  have hcast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (f : Fin (2 ^ n₂) → F),
      (∑ i : Fin (2 ^ n₁), f (i.cast (congrArg (2 ^ ·) h))) = ∑ i : Fin (2 ^ n₂), f i := by
    rintro n₁ _ rfl f; rfl
  rw [← hcast (show ν - 1 - k.val = ν - (k.val + 1) by omega)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; funext a
  have hsub : ν - 1 - k.val = ν - (k.val + 1) := by omega
  rw [congrFun (scFoldPrefix_succ_snoc (Nat.succ_le_of_lt k.isLt) (vs a) r)
    (i.cast (congrArg (2 ^ ·) hsub))]
  simp only [foldMsg_apply, splitLeft_apply, splitRight_apply]
  have hfin : ∀ {n : ℕ} (f : Fin n → F) {x y : Fin n}, x.val = y.val → f x = f y :=
    fun f _ _ h ↦ congrArg f (Fin.ext h)
  congr 1; congr 1; apply hfin; simp [hsub]

/-- **Perfect completeness of degree-`d` polynomial sumcheck**. -/
theorem sumcheck_honest_complete {F : Type u} [CommRing F] [DecidableEq F] {d ν K : ℕ}
    (G : (Fin K → F) → F) (GPoly : (Fin K → Polynomial F) → Polynomial F)
    (hdeg : ∀ q : Fin K → Polynomial F, (∀ a, (q a).natDegree ≤ 1) → (GPoly q).natDegree ≤ d)
    (heval : ∀ (q : Fin K → Polynomial F) (x : F), (GPoly q).eval x = G fun a ↦ (q a).eval x)
    (vs : Fin K → Fin (2 ^ ν) → F) (r : Fin ν → F) :
    sumcheckVerify d ν (∑ x : Fin (2 ^ ν), G fun a ↦ vs a x)
      (polySumcheckHonestH (d := d) GPoly vs) r (G fun a ↦ mleEval (vs a) r) = true := by
  have hclaim : ∀ (k : ℕ) (hk : k ≤ ν),
      sumcheckClaim (∑ x : Fin (2 ^ ν), G fun a ↦ vs a x)
        (polySumcheckHonestH (d := d) GPoly vs) r k hk =
      polySumcheckClaim G vs k hk (scPrefix hk r) := by
    intro k
    cases k with
    | zero => intro _; simp [sumcheckClaim, polySumcheckClaim, scFoldPrefix]
    | succ k =>
      intro hk
      exact polySumcheckClaim_honest_eval G GPoly hdeg heval vs ⟨k, hk⟩ r
  simp only [sumcheckVerify, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨fun k _ ↦ ?_, ?_⟩
  · rw [hclaim k.val (Nat.le_of_lt k.isLt)]
    exact polySumcheckClaim_honest_sum G GPoly hdeg heval vs k r
  · rw [hclaim ν le_rfl]
    unfold polySumcheckClaim
    have hcast : ∀ {n : ℕ} (h : n = 0) (f : Fin (2 ^ n) → F),
        (∑ i : Fin (2 ^ n), f i) = f ⟨0, by positivity⟩ := by
      rintro _ rfl f; simp
    rw [hcast (Nat.sub_self ν)]
    congr 1; funext a
    exact scFoldPrefix_full (vs a) r

private lemma sc_uniform_bad_round_prob_le {F : Type u} [Field F] [Fintype F]
    {ν : ℕ} (k : Fin ν) (P : (Fin k.val → F) → F → Prop)
    [∀ pre, DecidablePred (P pre)]
    (B : ℕ) (hB : ∀ pre : Fin k.val → F, (Finset.univ.filter fun α : F ↦ P pre α).card ≤ B) :
    (PMF.uniformOfFintype (Fin ν → F)).toOuterMeasure
      {r | P (scPrefix (Nat.le_of_lt k.isLt) r) (r k)} ≤
      (B : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  classical
  refine Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_div
    (Fintype.card_pos (α := F)) ?_
  let restEquiv : (Fin ν → F) ≃ F × ({j : Fin ν // j ≠ k} → F) :=
    { toFun := fun r ↦ (r k, fun j ↦ r j.1)
      invFun := fun p j ↦ if hj : j = k then p.1 else p.2 ⟨j, hj⟩
      left_inv := fun r ↦ by funext j; by_cases hj : j = k <;> simp [hj]
      right_inv := fun ⟨a, f⟩ ↦ Prod.ext (by simp) (funext fun j ↦ by simp [j.2]) }
  have hcard_eq : (Finset.univ.filter fun r : Fin ν → F ↦
      P (scPrefix (Nat.le_of_lt k.isLt) r) (r k)).card =
      ∑ f : {j : Fin ν // j ≠ k} → F,
        (Finset.univ.filter fun α : F ↦
          P (scPrefix (Nat.le_of_lt k.isLt) (restEquiv.symm (α, f))) α).card := by
    rw [← Fintype.card_subtype]
    have heq : Fintype.card {r : Fin ν → F // P (scPrefix (Nat.le_of_lt k.isLt) r) (r k)} =
        Fintype.card (Σ f : {j : Fin ν // j ≠ k} → F,
          {α : F // P (scPrefix (Nat.le_of_lt k.isLt) (restEquiv.symm (α, f))) α}) := by
      refine Fintype.card_congr
        { toFun := fun ⟨r, hr⟩ ↦ ⟨fun j ↦ r j.1, ⟨r k, by
            have hinv : restEquiv.symm (r k, fun j ↦ r j.1) = r := restEquiv.left_inv r
            simpa [hinv] using hr⟩⟩
          invFun := fun ⟨f, ⟨α, hα⟩⟩ ↦ ⟨restEquiv.symm (α, f), by simpa [restEquiv] using hα⟩
          left_inv := fun ⟨r, _⟩ ↦ by ext j; by_cases hj : j = k <;> simp [restEquiv, hj]
          right_inv := fun ⟨f, ⟨α, hα⟩⟩ ↦ by
            dsimp only
            have hf : (fun j : {j : Fin ν // j ≠ k} ↦ restEquiv.symm (α, f) j.1) = f :=
              funext fun j ↦ by simp [restEquiv, j.2]
            have hα_eq : restEquiv.symm (α, f) k = α := by simp [restEquiv]
            have hsub_heq : ∀ {ι : Type u} (Q : ι → F → Prop) {x₁ x₂ : ι} (hx : x₁ = x₂)
                {a b : F} (hab : a = b) (ha : Q x₁ a) (hb : Q x₂ b),
                (⟨a, ha⟩ : {v : F // Q x₁ v}) ≍ (⟨b, hb⟩ : {v : F // Q x₂ v}) := by
              rintro _ _ _ _ rfl _ _ rfl _ _; rfl
            exact Sigma.ext hf (hsub_heq
              (fun g a ↦ P (scPrefix (Nat.le_of_lt k.isLt) (restEquiv.symm (a, g))) a)
              hf hα_eq _ hα) }
    rw [heq, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun f _ ↦ by rw [Fintype.card_subtype]
  have hpre_indep : ∀ (f : {j : Fin ν // j ≠ k} → F) (α : F),
      scPrefix (Nat.le_of_lt k.isLt) (restEquiv.symm (α, f)) =
        fun t : Fin k.val ↦ f ⟨⟨t.val, lt_trans t.isLt k.isLt⟩, fun h ↦ by
          have := congrArg (Fin.val (n := ν)) h; dsimp at this; omega⟩ := by
    intro f α
    funext t
    have hne : (⟨t.val, lt_trans t.isLt k.isLt⟩ : Fin ν) ≠ k := fun h ↦ by
      have := congrArg (Fin.val (n := ν)) h; dsimp at this; omega
    simp [scPrefix, restEquiv, hne]
  have hsum_le : (Finset.univ.filter fun r : Fin ν → F ↦
      P (scPrefix (Nat.le_of_lt k.isLt) r) (r k)).card ≤
      B * Fintype.card ({j : Fin ν // j ≠ k} → F) := by
    rw [hcard_eq]
    calc ∑ f : {j : Fin ν // j ≠ k} → F,
          (Finset.univ.filter fun α : F ↦
            P (scPrefix (Nat.le_of_lt k.isLt) (restEquiv.symm (α, f))) α).card
        ≤ ∑ _f : {j : Fin ν // j ≠ k} → F, B := by
          refine Finset.sum_le_sum fun f _ ↦ ?_
          simp_rw [hpre_indep f]
          exact hB _
      _ = B * Fintype.card ({j : Fin ν // j ≠ k} → F) := by simp [mul_comm]
  have htot : Fintype.card (Fin ν → F) =
      Fintype.card F * Fintype.card ({j : Fin ν // j ≠ k} → F) := by
    rw [Fintype.card_congr restEquiv, Fintype.card_prod]
  rw [htot]
  calc Fintype.card F * (Finset.univ.filter fun r : Fin ν → F ↦
          P (scPrefix (Nat.le_of_lt k.isLt) r) (r k)).card
      ≤ Fintype.card F * (B * Fintype.card ({j : Fin ν // j ≠ k} → F)) :=
        Nat.mul_le_mul_left _ hsum_le
    _ = B * (Fintype.card F * Fintype.card ({j : Fin ν // j ≠ k} → F)) := by ring

private lemma polyVec_eval_agreement_le {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (h1 h2 : Fin (d + 1) → F) (hne : ∃ x : F, evalPolyVec h1 x ≠ evalPolyVec h2 x) :
    (Finset.univ.filter fun x : F ↦ evalPolyVec h1 x = evalPolyVec h2 x).card ≤ d := by
  have hpne : toPoly h1 ≠ toPoly h2 := by
    intro hEq
    obtain ⟨x, hx⟩ := hne
    exact hx (by rw [← toPoly_eval, ← toPoly_eval, hEq])
  have hsub : (Finset.univ.filter fun x : F ↦ evalPolyVec h1 x = evalPolyVec h2 x).val ⊆
      (toPoly h1 - toPoly h2).roots := by
    intro x hx
    rw [Finset.mem_val, Finset.mem_filter] at hx
    rw [Polynomial.mem_roots (sub_ne_zero.mpr hpne), Polynomial.IsRoot, Polynomial.eval_sub,
      toPoly_eval, toPoly_eval, sub_eq_zero]
    exact hx.2
  calc (Finset.univ.filter fun x : F ↦ evalPolyVec h1 x = evalPolyVec h2 x).card
      ≤ (toPoly h1 - toPoly h2).roots.card :=
        Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
    _ ≤ (toPoly h1 - toPoly h2).natDegree := Polynomial.card_roots' _
    _ ≤ max (toPoly h1).natDegree (toPoly h2).natDegree := Polynomial.natDegree_sub_le _ _
    _ ≤ d := max_le (toPoly_natDegree_le h1) (toPoly_natDegree_le h2)

/-- **Soundness of degree-`d` polynomial sumcheck**: if `claim ≠ ∑ x, G (vs · x)`, then against
any causal prover `H`, `sumcheckVerify` accepts with probability at most `(d * ν) / |F|`. -/
theorem sumcheck_soundness {F : Type u} [Field F] [Fintype F] [DecidableEq F] {d ν K : ℕ}
    (G : (Fin K → F) → F) (GPoly : (Fin K → Polynomial F) → Polynomial F)
    (hdeg : ∀ q : Fin K → Polynomial F, (∀ a, (q a).natDegree ≤ 1) → (GPoly q).natDegree ≤ d)
    (heval : ∀ (q : Fin K → Polynomial F) (x : F), (GPoly q).eval x = G fun a ↦ (q a).eval x)
    (vs : Fin K → Fin (2 ^ ν) → F) (claim : F)
    (hfalse : claim ≠ ∑ x : Fin (2 ^ ν), G fun a ↦ vs a x)
    (H : (k : Fin ν) → (Fin k.val → F) → Fin (d + 1) → F) :
    (PMF.uniformOfFintype (Fin ν → F)).toOuterMeasure
      {r | sumcheckVerify d ν claim H r (G fun a ↦ mleEval (vs a) r) = true} ≤
      ((d * ν : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  classical
  let Hhon := polySumcheckHonestH (d := d) GPoly vs
  let Bad (k : Fin ν) : Set (Fin ν → F) :=
    {r | evalPolyVec (H k (scPrefix (Nat.le_of_lt k.isLt) r)) 0 +
          evalPolyVec (H k (scPrefix (Nat.le_of_lt k.isLt) r)) 1 ≠
          evalPolyVec (Hhon k (scPrefix (Nat.le_of_lt k.isLt) r)) 0 +
          evalPolyVec (Hhon k (scPrefix (Nat.le_of_lt k.isLt) r)) 1 ∧
        evalPolyVec (H k (scPrefix (Nat.le_of_lt k.isLt) r)) (r k) =
          evalPolyVec (Hhon k (scPrefix (Nat.le_of_lt k.isLt) r)) (r k)}
  have hsub : {r : Fin ν → F |
      sumcheckVerify d ν claim H r (G fun a ↦ mleEval (vs a) r) = true} ⊆
      ⋃ k : Fin ν, Bad k := by
    intro r hr
    simp only [Set.mem_ofPred_eq, sumcheckVerify, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at hr
    obtain ⟨hsum, hfin⟩ := hr
    by_contra hnot
    have hnotB : ∀ k : Fin ν, r ∉ Bad k := fun k hk ↦ hnot (Set.mem_iUnion.mpr ⟨k, hk⟩)
    have hne : ∀ (k : ℕ) (hk : k ≤ ν),
        sumcheckClaim claim H r k hk ≠ polySumcheckClaim G vs k hk (scPrefix hk r) := by
      intro k
      induction k with
      | zero =>
        intro _
        simpa [sumcheckClaim, polySumcheckClaim, scFoldPrefix] using hfalse
      | succ k ih =>
        intro hk hEq
        have hprev := ih (Nat.le_of_succ_le hk)
        have hsk := hsum ⟨k, hk⟩ (List.mem_finRange _)
        have hhonS := polySumcheckClaim_honest_sum (d := d) G GPoly hdeg heval vs ⟨k, hk⟩ r
        have hhonE := polySumcheckClaim_honest_eval (d := d) G GPoly hdeg heval vs ⟨k, hk⟩ r
        apply hnotB ⟨k, hk⟩
        refine ⟨?_, ?_⟩
        · rw [hsk, hhonS]; exact hprev
        · exact hEq.trans hhonE.symm
    have hfin_hon : polySumcheckClaim G vs ν le_rfl (scPrefix le_rfl r) =
        G fun a ↦ mleEval (vs a) r := by
      unfold polySumcheckClaim
      have hcast : ∀ {n : ℕ} (h : n = 0) (f : Fin (2 ^ n) → F),
          (∑ i : Fin (2 ^ n), f i) = f ⟨0, by positivity⟩ := by
        rintro _ rfl f; simp
      rw [hcast (Nat.sub_self ν)]
      congr 1; funext a
      exact scFoldPrefix_full (vs a) r
    exact hne ν le_rfl (hfin.trans hfin_hon.symm)
  calc (PMF.uniformOfFintype (Fin ν → F)).toOuterMeasure _
      ≤ (PMF.uniformOfFintype (Fin ν → F)).toOuterMeasure (⋃ k : Fin ν, Bad k) :=
        MeasureTheory.measure_mono hsub
    _ ≤ ∑ k : Fin ν, (PMF.uniformOfFintype (Fin ν → F)).toOuterMeasure (Bad k) :=
        MeasureTheory.measure_iUnion_fintype_le _ _
    _ ≤ ∑ _k : Fin ν, (d : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
        refine Finset.sum_le_sum fun k _ ↦ sc_uniform_bad_round_prob_le k (fun pre α ↦
            evalPolyVec (H k pre) 0 + evalPolyVec (H k pre) 1 ≠
              evalPolyVec (Hhon k pre) 0 + evalPolyVec (Hhon k pre) 1 ∧
            evalPolyVec (H k pre) α = evalPolyVec (Hhon k pre) α) d fun pre ↦ ?_
        by_cases hdiff : evalPolyVec (H k pre) 0 + evalPolyVec (H k pre) 1 ≠
            evalPolyVec (Hhon k pre) 0 + evalPolyVec (Hhon k pre) 1
        · have hne : ∃ x : F, evalPolyVec (H k pre) x ≠ evalPolyVec (Hhon k pre) x := by
            by_contra hall
            push Not at hall
            exact hdiff (by rw [hall 0, hall 1])
          refine (Finset.card_le_card fun α hα ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hα).2.2⟩).trans
            (polyVec_eval_agreement_le (H k pre) (Hhon k pre) hne)
        · simp [hdiff]
    _ = ((d * ν : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.div_eq_inv_mul, Nat.cast_mul]
        ring

/-- **Multilinear Schwartz–Zippel lemma**: for any nonzero vector `v : Fin (2 ^ ν) → F`, its
multilinear extension `mleEval v z` vanishes on a uniformly random `z : Fin ν → F` with probability
at most `ν / |F|`. -/
theorem mleEval_eq_zero_prob_le {F : Type u} [Field F] [Fintype F] :
    ∀ {ν : ℕ} (v : Fin (2 ^ ν) → F), v ≠ 0 →
      (PMF.uniformOfFintype (Fin ν → F)).toOuterMeasure {z | mleEval v z = 0} ≤
        (ν : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)
  | 0, v, hv => by
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by
      have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
      rw [hi]; exact h0)
    have hemp : {z : Fin 0 → F | mleEval v z = 0} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      simpa using hv0
    rw [hemp]
    simp
  | ν + 1, v, hv => by
    classical
    let vL := splitLeft v
    let vR := splitRight v
    let splitEquiv : (Fin (ν + 1) → F) ≃ (Fin ν → F) × F :=
      { toFun := fun z ↦ (z ∘ Fin.succ, z 0)
        invFun := fun p ↦ Fin.cons p.2 p.1
        left_inv := fun z ↦ by
          funext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
        right_inv := fun ⟨zr, z0⟩ ↦ by ext <;> simp }
    have hmle_eq : ∀ (zr : Fin ν → F) (z0 : F),
        mleEval v (Fin.cons z0 zr) =
          mleEval vL zr + z0 * (mleEval (vR - vL) zr) := by
      intro zr z0
      rw [mleEval_succ]
      have hfm : foldMsg z0 v = vL + z0 • (vR - vL) := by
        funext i; simp only [foldMsg_apply, vL, vR, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
          smul_eq_mul]; ring
      have hcons : Fin.cons z0 zr ∘ Fin.succ = zr := by funext j; simp
      rw [Fin.cons_zero, hcons, hfm, mleEval_add, mleEval_smul]
    by_cases hdiff : vR - vL = 0
    · have hvL_ne : vL ≠ 0 := by
        intro h0
        apply hv
        have hR0 : vR = 0 := by rwa [h0, sub_zero] at hdiff
        rw [← joinHalves_split v]
        change joinHalves vL vR = 0
        rw [h0, hR0]; exact joinHalves_zero
      have hprob := mleEval_eq_zero_prob_le vL hvL_ne
      refine (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le splitEquiv
        (fun zr ↦ mleEval vL zr ≠ 0) (fun z ↦ mleEval v z = 0)
        (p_top := (ν : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) (p_bot := 0) ?_ ?_).trans ?_
      · simpa only [not_not] using hprob
      · intro zr hzr
        have hemp : {z0 : F | mleEval v (splitEquiv.symm (zr, z0)) = 0} = ∅ := by
          ext z0
          change mleEval v (Fin.cons z0 zr) = 0 ↔ False
          rw [hmle_eq, hdiff, mleEval_zero_vec, mul_zero, add_zero]
          exact iff_false_intro hzr
        rw [hemp]; simp
      · rw [add_zero]
        gcongr
        omega
    · have hprob := mleEval_eq_zero_prob_le (vR - vL) hdiff
      refine (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le splitEquiv
        (fun zr ↦ mleEval (vR - vL) zr ≠ 0) (fun z ↦ mleEval v z = 0)
        (p_top := (ν : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
        (p_bot := ((1 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) ?_ ?_).trans ?_
      · simpa only [not_not] using hprob
      · intro zr hzr
        refine Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_div
          (Fintype.card_pos (α := F)) ?_
        have hle1 : (Finset.univ.filter fun z0 : F ↦
            mleEval v (splitEquiv.symm (zr, z0)) = 0).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
          have h1 : mleEval vL zr + a * mleEval (vR - vL) zr = 0 := by
            simpa [splitEquiv, hmle_eq] using (Finset.mem_filter.mp ha).2
          have h2 : mleEval vL zr + b * mleEval (vR - vL) zr = 0 := by
            simpa [splitEquiv, hmle_eq] using (Finset.mem_filter.mp hb).2
          have hsub : (a - b) * mleEval (vR - vL) zr = 0 := by linear_combination h1 - h2
          exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hzr)
        simpa using Nat.mul_le_mul_left (Fintype.card F) hle1
      · rw [← ENNReal.add_div, ← Nat.cast_add]

/-! ### 3. Star-Cycle Permutation, Binary-Tree Grand Product, and PLONK Table -/

/-- Build an explicit cycle permutation on a finite type `α` from a 1-level parent pointer
`src : α → Option α` where every target is a root (`src x = some y → src y = none`). -/
private def starCycleList {α : Type u} [DecidableEq α] (order : List α)
    (src : α → Option α) (y : α) : List α :=
  y :: order.filter fun x ↦ src x = some y

/-- Construct a genuine bijection `Equiv.Perm α` whose orbits are precisely the stars
`{y} ∪ {x | src x = some y}` for roots `y` (`src y = none`). -/
noncomputable def starCyclePerm {α : Type u} [Fintype α] [DecidableEq α]
    (src : α → Option α) (hdisj : ∀ x y, src x = some y → src y = none) :
    Equiv.Perm α := by
  classical
  let order : List α := (Finset.univ : Finset α).toList
  have hmem_order : ∀ a : α, a ∈ order := fun a ↦ Finset.mem_toList.mpr (Finset.mem_univ a)
  have hnodup_order : order.Nodup := Finset.nodup_toList _
  let rootOf (a : α) : α := (src a).getD a
  have hroot_none : ∀ a : α, src (rootOf a) = none := by
    intro a
    cases hs : src a with
    | none => simp [rootOf, hs]
    | some y => simpa [rootOf, hs] using hdisj a y hs
  let star (y : α) : List α := starCycleList order src y
  have hstar_nodup : ∀ y : α, src y = none → (star y).Nodup := by
    intro y hy
    simp [star, starCycleList, hy, hnodup_order.filter]
  have hmem_star : ∀ a : α, a ∈ star (rootOf a) := by
    intro a
    cases hs : src a with
    | none => simp [star, starCycleList, rootOf, hs]
    | some y =>
      simp only [star, starCycleList, rootOf, hs, Option.getD_some, List.mem_cons, List.mem_filter,
        decide_eq_true_eq]
      exact Or.inr ⟨hmem_order a, trivial⟩
  have hroot_of_mem : ∀ {y a : α}, src y = none → a ∈ star y → rootOf a = y := by
    intro y a hy ha
    simp only [star, starCycleList, List.mem_cons, List.mem_filter, decide_eq_true_eq] at ha
    rcases ha with rfl | ⟨_, hs⟩
    · simp [rootOf, hy]
    · simp [rootOf, hs]
  let idxOf (a : α) : ℕ := (star (rootOf a)).idxOf a
  have hidx_lt : ∀ a : α, idxOf a < (star (rootOf a)).length := fun a ↦
    List.idxOf_lt_length_of_mem (hmem_star a)
  let stepFwd (a : α) : α :=
    let L := star (rootOf a)
    L[(idxOf a + 1) % L.length]'(Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) (hidx_lt a)))
  let stepBwd (a : α) : α :=
    let L := star (rootOf a)
    L[(idxOf a + L.length - 1) % L.length]'(Nat.mod_lt _
      (lt_of_le_of_lt (Nat.zero_le _) (hidx_lt a)))
  have hfwd_root : ∀ a : α, rootOf (stepFwd a) = rootOf a := fun a ↦
    hroot_of_mem (hroot_none a) (List.getElem_mem _)
  have hbwd_root : ∀ a : α, rootOf (stepBwd a) = rootOf a := fun a ↦
    hroot_of_mem (hroot_none a) (List.getElem_mem _)
  have hidx_get : ∀ (y : α) (hy : src y = none) (i : ℕ) (hi : i < (star y).length),
      (star y).idxOf ((star y)[i]'hi) = i := fun y hy i hi ↦
    (hstar_nodup y hy).idxOf_getElem i hi
  exact
    { toFun := stepFwd
      invFun := stepBwd
      left_inv := fun a ↦ by
        have hlen := hidx_lt a
        have hidx_fwd : idxOf (stepFwd a) = (idxOf a + 1) % (star (rootOf a)).length := by
          dsimp only [idxOf]
          rw [hfwd_root a]
          exact hidx_get (rootOf a) (hroot_none a) _ _
        have hmod : ((idxOf a + 1) % (star (rootOf a)).length + (star (rootOf a)).length - 1) %
            (star (rootOf a)).length = idxOf a := by
          by_cases hlast : idxOf a + 1 = (star (rootOf a)).length
          · rw [hlast, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
            omega
          · have hlt : idxOf a + 1 < (star (rootOf a)).length := by omega
            rw [Nat.mod_eq_of_lt hlt,
              show idxOf a + 1 + (star (rootOf a)).length - 1 =
                idxOf a + (star (rootOf a)).length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hlen]
        have h1 : stepBwd (stepFwd a) = (star (rootOf a))[idxOf a]'hlen := by
          dsimp only [stepBwd]
          have hget : ∀ (L : List α) (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
              i = j → L[i]'hi = L[j]'hj := fun L i j hi hj h ↦ by subst h; rfl
          simp only [hfwd_root a, hidx_fwd]
          exact hget _ _ _ _ _ hmod
        rw [h1]
        exact List.getElem_idxOf hlen
      right_inv := fun a ↦ by
        have hlen := hidx_lt a
        have hidx_bwd : idxOf (stepBwd a) =
            (idxOf a + (star (rootOf a)).length - 1) % (star (rootOf a)).length := by
          dsimp only [idxOf]
          rw [hbwd_root a]
          exact hidx_get (rootOf a) (hroot_none a) _ _
        have hmod : ((idxOf a + (star (rootOf a)).length - 1) % (star (rootOf a)).length + 1) %
            (star (rootOf a)).length = idxOf a := by
          rcases Nat.eq_zero_or_pos (idxOf a) with h0 | hpos
          · have hlt1 : (star (rootOf a)).length - 1 < (star (rootOf a)).length := by omega
            have hadd1 : (star (rootOf a)).length - 1 + 1 = (star (rootOf a)).length := by omega
            rw [h0, Nat.zero_add, Nat.mod_eq_of_lt hlt1, hadd1, Nat.mod_self]
          · have hrew : idxOf a + (star (rootOf a)).length - 1 =
                (idxOf a - 1) + (star (rootOf a)).length := by omega
            have hlt1 : idxOf a - 1 < (star (rootOf a)).length := by omega
            have hadd1 : idxOf a - 1 + 1 = idxOf a := by omega
            rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1, hadd1, Nat.mod_eq_of_lt hlen]
        have h1 : stepFwd (stepBwd a) = (star (rootOf a))[idxOf a]'hlen := by
          dsimp only [stepFwd]
          have hget : ∀ (L : List α) (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
              i = j → L[i]'hi = L[j]'hj := fun L i j hi hj h ↦ by subst h; rfl
          simp only [hbwd_root a, hidx_bwd]
          exact hget _ _ _ _ _ hmod
        rw [h1]
        exact List.getElem_idxOf hlen }

/-- `starCyclePerm` preserves any valuation that is constant along `src`-edges, and conversely
invariance under `starCyclePerm` forces every `src`-edge to carry equal values. -/
theorem forall_val_starCyclePerm_iff {α : Type u} [Fintype α] [DecidableEq α]
    {β : Type*} (src : α → Option α) (hdisj : ∀ x y, src x = some y → src y = none)
    (val : α → β) :
    (∀ a : α, val (starCyclePerm src hdisj a) = val a) ↔
      (∀ x y : α, src x = some y → val x = val y) := by
  classical
  let order : List α := (Finset.univ : Finset α).toList
  have hmem_order : ∀ a : α, a ∈ order := fun a ↦ Finset.mem_toList.mpr (Finset.mem_univ a)
  have hnodup_order : order.Nodup := Finset.nodup_toList _
  let rootOf (a : α) : α := (src a).getD a
  have hroot_none : ∀ a : α, src (rootOf a) = none := by
    intro a; cases hs : src a with
    | none => simp [rootOf, hs]
    | some y => simpa [rootOf, hs] using hdisj a y hs
  let star (y : α) : List α := starCycleList order src y
  have hroot_of_mem : ∀ {y a : α}, src y = none → a ∈ star y → rootOf a = y := by
    intro y a hy ha
    simp only [star, starCycleList, List.mem_cons, List.mem_filter, decide_eq_true_eq] at ha
    rcases ha with rfl | ⟨_, hs⟩
    · simp [rootOf, hy]
    · simp [rootOf, hs]
  constructor
  · intro hinv x y hxy
    have hy : src y = none := hdisj x y hxy
    have hnodup : (star y).Nodup := by
      simp [star, starCycleList, hy, hnodup_order.filter]
    have hx_mem : x ∈ star y := by
      simp only [star, starCycleList, List.mem_cons, List.mem_filter, decide_eq_true_eq]
      exact Or.inr ⟨hmem_order x, hxy⟩
    have hconst : ∀ (k : ℕ) (hk : k < (star y).length), val ((star y)[k]'hk) = val y := by
      intro k
      induction k with
      | zero => intro _; simp [star, starCycleList]
      | succ k ih =>
        intro hk
        have hk' : k < (star y).length := by omega
        let a := (star y)[k]'hk'
        have ha_root : rootOf a = y := hroot_of_mem hy (List.getElem_mem hk')
        have ha_idx : (star y).idxOf a = k := hnodup.idxOf_getElem k hk'
        have hstep : starCyclePerm src hdisj a = (star y)[k + 1]'hk := by
          change (star (rootOf a))[((star (rootOf a)).idxOf a + 1) % (star (rootOf a)).length]'_ =
            (star y)[k + 1]'hk
          have hget : ∀ (L : List α) (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
              i = j → L[i]'hi = L[j]'hj := fun L i j hi hj h ↦ by subst h; rfl
          simp only [ha_root]
          exact hget _ _ _ _ _ (by rw [ha_idx]; exact Nat.mod_eq_of_lt hk)
        rw [← hstep, hinv a]
        exact ih hk'
    have hlt := List.idxOf_lt_length_of_mem hx_mem
    have hget := List.getElem_idxOf hlt
    rw [← hget]
    exact hconst _ hlt
  · intro hval a
    have hval_root : ∀ z : α, val z = val (rootOf z) := fun z ↦ by
      cases hs : src z with
      | none => simp [rootOf, hs]
      | some y => simpa [rootOf, hs] using hval z y hs
    have hmem_step : starCyclePerm src hdisj a ∈ star (rootOf a) := List.getElem_mem _
    have hroot_step : rootOf (starCyclePerm src hdisj a) = rootOf a :=
      hroot_of_mem (hroot_none a) hmem_step
    rw [hval_root (starCyclePerm src hdisj a), hroot_step, ← hval_root a]

/-- Binary-tree grand product `T : Fin (2 ^ (ν + 1)) → F` of `f : Fin (2 ^ ν) → F`:
`T (2 ^ ν + i) = f i`, `T i = T (2 * i) * T (2 * i + 1)` for `1 ≤ i < 2 ^ ν`, and `T 0 = 0`. -/
def grandProdTree {F : Type u} [CommRing F] {ν : ℕ} (f : Fin (2 ^ ν) → F) :
    Fin (2 ^ (ν + 1)) → F :=
  let rec go : (k : ℕ) → k < 2 ^ (ν + 1) → F
    | k, hk =>
      if hge : 2 ^ ν ≤ k then
        f ⟨k - 2 ^ ν, by have := pow_succ 2 ν; omega⟩
      else if h0 : k = 0 then
        0
      else
        go (2 * k) (by have := pow_succ 2 ν; omega) *
          go (2 * k + 1) (by have := pow_succ 2 ν; omega)
  termination_by k => 2 ^ (ν + 1) - k
  fun idx ↦ go idx.val idx.isLt

/-- Leaf values of `grandProdTree f`: `grandProdTree f (2 ^ ν + i) = f i`. -/
theorem grandProdTree_leaf {F : Type u} [CommRing F] {ν : ℕ} (f : Fin (2 ^ ν) → F)
    (i : Fin (2 ^ ν)) :
    grandProdTree f ⟨2 ^ ν + i.val, by have := pow_succ 2 ν; omega⟩ = f i := by
  unfold grandProdTree
  rw [grandProdTree.go.eq_def]
  have hge : 2 ^ ν ≤ 2 ^ ν + i.val := by omega
  simp only [hge, ↓reduceDIte]
  congr 1; ext; simp

/-- Internal-node values of `grandProdTree f`: for `1 ≤ i < 2 ^ ν`,
`grandProdTree f i = grandProdTree f (2 * i) * grandProdTree f (2 * i + 1)`. -/
theorem grandProdTree_internal {F : Type u} [CommRing F] {ν : ℕ} (f : Fin (2 ^ ν) → F)
    (i : Fin (2 ^ ν)) (hi : 1 ≤ i.val) :
    grandProdTree f ⟨i.val, by have := pow_succ 2 ν; omega⟩ =
      grandProdTree f ⟨2 * i.val, by have := pow_succ 2 ν; omega⟩ *
      grandProdTree f ⟨2 * i.val + 1, by have := pow_succ 2 ν; omega⟩ := by
  unfold grandProdTree
  conv_lhs => rw [grandProdTree.go.eq_def]
  have hlt : ¬ (2 ^ ν ≤ i.val) := by omega
  have hne : i.val ≠ 0 := by omega
  simp [hlt, hne]

/-- Any table `T : Fin (2 ^ (ν + 1)) → F` satisfying the binary-tree leaf and internal-node
identities evaluates to `∏ i, f i` at root index `1`. -/
theorem grandProdTree_root_eq_prod {F : Type u} [CommRing F] {ν : ℕ}
    (f : Fin (2 ^ ν) → F) (T : Fin (2 ^ (ν + 1)) → F)
    (hleaf : ∀ i : Fin (2 ^ ν), T ⟨2 ^ ν + i.val, by have := pow_succ 2 ν; omega⟩ = f i)
    (hint : ∀ i : Fin (2 ^ ν), 1 ≤ i.val →
      T ⟨i.val, by have := pow_succ 2 ν; omega⟩ =
        T ⟨2 * i.val, by have := pow_succ 2 ν; omega⟩ *
        T ⟨2 * i.val + 1, by have := pow_succ 2 ν; omega⟩) :
    T ⟨1, by have := pow_succ 2 ν; have := Nat.one_le_pow ν 2 (by omega); omega⟩ =
      ∏ i : Fin (2 ^ ν), f i := by
  have hsub : ∀ (d : ℕ) (hd : d ≤ ν) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 2 ^ (ν - d + 1)),
      2 ^ (ν - d) ≤ k →
      T ⟨k, by
        have h1 : 2 ^ (ν - d + 1) ≤ 2 ^ (ν + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega⟩ =
      ∏ j : Fin (2 ^ d), f ⟨(k - 2 ^ (ν - d)) * 2 ^ d + j.val, by
        have hsub_lt : k - 2 ^ (ν - d) < 2 ^ (ν - d) := by
          have := pow_succ 2 (ν - d); omega
        have hprod : 2 ^ (ν - d) * 2 ^ d = 2 ^ ν := by rw [← pow_add, Nat.sub_add_cancel hd]
        have hj := j.isLt
        nlinarith⟩ := by
    intro d
    induction d with
    | zero =>
      intro _ k _ hk2 hge
      rw [Nat.sub_zero] at hk2 hge
      have hk_eq : k = 2 ^ ν + (k - 2 ^ ν) := by omega
      have hlt : k - 2 ^ ν < 2 ^ ν := by have := pow_succ 2 ν; omega
      have hL := hleaf ⟨k - 2 ^ ν, hlt⟩
      have hidx : (⟨2 ^ ν + (k - 2 ^ ν), by have := pow_succ 2 ν; omega⟩ : Fin (2 ^ (ν + 1))) =
          ⟨k, by have := pow_succ 2 ν; omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx] at hL
      rw [hL]
      simp
    | succ d ih =>
      intro hd k hk1 hk2 hge
      have hk_lt_half : k < 2 ^ ν := by
        have hle : ν - (d + 1) + 1 ≤ ν := by omega
        exact lt_of_lt_of_le hk2 (Nat.pow_le_pow_right (by omega) hle)
      have hsplit := hint ⟨k, hk_lt_half⟩ hk1
      have hpow_eq : ν - d = ν - (d + 1) + 1 := by omega
      have h2k_ge : 2 ^ (ν - d) ≤ 2 * k := by
        have hp : 2 ^ (ν - d) = 2 * 2 ^ (ν - (d + 1)) := by rw [hpow_eq, pow_succ]; ring
        omega
      have h2k_lt : 2 * k < 2 ^ (ν - d + 1) := by
        have hp : 2 ^ (ν - d + 1) = 2 * 2 ^ (ν - (d + 1) + 1) := by rw [hpow_eq, pow_succ]; ring
        omega
      have h2k1_lt : 2 * k + 1 < 2 ^ (ν - d + 1) := by
        have hp : 2 ^ (ν - d + 1) = 2 * 2 ^ (ν - (d + 1) + 1) := by rw [hpow_eq, pow_succ]; ring
        omega
      have hL := ih (Nat.le_of_succ_le hd) (2 * k) (by omega) h2k_lt h2k_ge
      have hR := ih (Nat.le_of_succ_le hd) (2 * k + 1) (by omega) h2k1_lt (by omega)
      rw [hsplit, hL, hR]
      have h2d : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
      have heq_prod : (∏ j : Fin (2 ^ (d + 1)),
            f ⟨(k - 2 ^ (ν - (d + 1))) * 2 ^ (d + 1) + j.val, by
              have hsub_lt : k - 2 ^ (ν - (d + 1)) < 2 ^ (ν - (d + 1)) := by
                have := pow_succ 2 (ν - (d + 1)); omega
              have hprod : 2 ^ (ν - (d + 1)) * 2 ^ (d + 1) = 2 ^ ν := by
                rw [← pow_add, Nat.sub_add_cancel hd]
              have hj := j.isLt; nlinarith⟩) =
          ∏ j : Fin (2 ^ d + 2 ^ d),
            f ⟨(k - 2 ^ (ν - (d + 1))) * 2 ^ (d + 1) + j.val, by
              have hsub_lt : k - 2 ^ (ν - (d + 1)) < 2 ^ (ν - (d + 1)) := by
                have := pow_succ 2 (ν - (d + 1)); omega
              have hprod : 2 ^ (ν - (d + 1)) * 2 ^ (d + 1) = 2 ^ ν := by
                rw [← pow_add, Nat.sub_add_cancel hd]
              have hj := j.isLt; nlinarith⟩ :=
        Fintype.prod_equiv (Fin.castOrderIso h2d).toEquiv _ _ fun _ ↦ rfl
      rw [heq_prod, Fin.prod_univ_add]
      congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        congr 1; ext; simp only [Fin.val_castAdd]
        have h1 : 2 ^ (ν - d) = 2 * 2 ^ (ν - (d + 1)) := by rw [hpow_eq, pow_succ]; ring
        have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
        rw [h1, h2]
        have : 2 * k - 2 * 2 ^ (ν - (d + 1)) = 2 * (k - 2 ^ (ν - (d + 1))) := by
          rw [Nat.mul_sub_left_distrib]
        rw [this]; ring
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        congr 1; ext; simp only [Fin.val_natAdd]
        have h1 : 2 ^ (ν - d) = 2 * 2 ^ (ν - (d + 1)) := by rw [hpow_eq, pow_succ]; ring
        have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
        rw [h1, h2]
        have : 2 * k + 1 - 2 * 2 ^ (ν - (d + 1)) = 2 * (k - 2 ^ (ν - (d + 1))) + 1 := by omega
        rw [this]; ring
  have h1 := hsub ν le_rfl 1 le_rfl (by simp) (by simp)
  simpa using h1

/-- **Permutation grand-product soundness**: over any finite field `F` and finite index type `ι`
with an injective cell identifier `cellId : ι → F`, if a table `val : ι → F` violates a
permutation `σ : Equiv.Perm ι`, then the two grand products `∏ p, (val p + β * cellId p + γ)` and
`∏ p, (val p + β * cellId (σ p) + γ)` agree on uniform `(β, γ) ∈ F × F` with probability at most
`2 * |ι| / |F|`. -/
theorem perm_grandProd_soundness {F : Type u} {ι : Type v} [Field F] [Fintype F] [Fintype ι]
    (cellId : ι → F) (hinj : Function.Injective cellId)
    (σ : Equiv.Perm ι) (val : ι → F) (hviol : ∃ p : ι, val (σ p) ≠ val p) :
    (PMF.uniformOfFintype (F × F)).toOuterMeasure
      {bg | (∏ p : ι, (val p + bg.1 * cellId p + bg.2)) =
            (∏ p : ι, (val p + bg.1 * cellId (σ p) + bg.2))} ≤
      ((2 * Fintype.card ι : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  classical
  obtain ⟨p₀, hp₀⟩ := hviol
  let q₀ := σ p₀
  let BadB (β : F) : Prop :=
    ∃ p : ι, val q₀ + β * cellId q₀ = val p + β * cellId (σ p)
  have hBadB_card : (Finset.univ.filter fun β : F ↦ BadB β).card ≤ Fintype.card ι := by
    let hit (p : ι) : Finset F :=
      Finset.univ.filter fun β : F ↦ val q₀ + β * cellId q₀ = val p + β * cellId (σ p)
    have hsub : Finset.univ.filter (fun β : F ↦ BadB β) ⊆
        (Finset.univ : Finset ι).biUnion hit := by
      intro β hβ
      obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hβ).2
      exact Finset.mem_biUnion.mpr
        ⟨p, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
    have hhit_le : ∀ p : ι, (hit p).card ≤ 1 := by
      intro p
      by_cases hp : p = p₀
      · subst p
        have hemp : hit p₀ = ∅ := by
          ext β; simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]
          intro hEq
          exact hp₀ (add_right_cancel hEq)
        simp [hemp]
      · have hne_id : cellId (σ p) - cellId q₀ ≠ 0 :=
          sub_ne_zero.mpr fun h ↦ hp (σ.injective (hinj h))
        refine Finset.card_le_one.mpr fun β₁ h₁ β₂ h₂ ↦ ?_
        have e1 := (Finset.mem_filter.mp h₁).2
        have e2 := (Finset.mem_filter.mp h₂).2
        have hdiff : (β₁ - β₂) * (cellId (σ p) - cellId q₀) = 0 := by linear_combination e2 - e1
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hne_id)
    calc (Finset.univ.filter fun β : F ↦ BadB β).card
        ≤ ((Finset.univ : Finset ι).biUnion hit).card := Finset.card_le_card hsub
      _ ≤ ∑ p : ι, (hit p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p : ι, 1 := Finset.sum_le_sum fun p _ ↦ hhit_le p
      _ = Fintype.card ι := by simp
  have hBadB_prob : (PMF.uniformOfFintype F).toOuterMeasure {β | BadB β} ≤
      (Fintype.card ι : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
    refine Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_div
      (Fintype.card_pos (α := F)) ?_
    simpa [mul_comm] using Nat.mul_le_mul_left (Fintype.card F) hBadB_card
  refine (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le (Equiv.refl _)
    (fun β ↦ ¬ BadB β) _ (p_bot := (Fintype.card ι : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
    (p_top := (Fintype.card ι : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) ?_ ?_).trans ?_
  · simpa only [not_not] using hBadB_prob
  · intro β hgoodB
    let PL : Polynomial F :=
      ∏ p : ι, (Polynomial.X + Polynomial.C (val p + β * cellId p))
    let PR : Polynomial F :=
      ∏ p : ι, (Polynomial.X + Polynomial.C (val p + β * cellId (σ p)))
    have hPL_eval : ∀ γ : F, PL.eval γ =
        ∏ p : ι, (val p + β * cellId p + γ) := fun γ ↦ by
      simp only [PL, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]
      refine Finset.prod_congr rfl fun p _ ↦ by ring
    have hPR_eval : ∀ γ : F, PR.eval γ =
        ∏ p : ι, (val p + β * cellId (σ p) + γ) := fun γ ↦ by
      simp only [PR, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]
      refine Finset.prod_congr rfl fun p _ ↦ by ring
    have hPne : PL ≠ PR := by
      intro hEq
      let x₀ : F := -(val q₀ + β * cellId q₀)
      have hL0 : PL.eval x₀ = 0 := by
        simp only [PL, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_C]
        exact Finset.prod_eq_zero (Finset.mem_univ q₀) (by simp [x₀])
      have hRne : PR.eval x₀ ≠ 0 := by
        simp only [PR, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_C]
        refine Finset.prod_ne_zero_iff.mpr fun p _ h0 ↦ hgoodB ⟨p, ?_⟩
        linear_combination -h0
      exact hRne (by rw [← hEq, hL0])
    have hdeg_le : ∀ f : ι → F,
        (∏ p : ι, (Polynomial.X + Polynomial.C (f p))).natDegree ≤ Fintype.card ι := by
      intro f
      have hprod_deg : ∀ s : Finset ι,
          (∏ p ∈ s, (Polynomial.X + Polynomial.C (f p))).natDegree ≤ s.card := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
          have h1 : (Polynomial.X + Polynomial.C (f a)).natDegree ≤ 1 :=
            (Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
          exact Polynomial.natDegree_mul_le.trans (by omega)
      exact (hprod_deg Finset.univ).trans (by simp)
    refine Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_div
      (Fintype.card_pos (α := F)) ?_
    have hcard_le : (Finset.univ.filter fun γ : F ↦
        (∏ p : ι, (val p + β * cellId p + γ)) =
        (∏ p : ι, (val p + β * cellId (σ p) + γ))).card ≤
        Fintype.card ι := by
      have hsub : (Finset.univ.filter fun γ : F ↦
          (∏ p : ι, (val p + β * cellId p + γ)) =
          (∏ p : ι, (val p + β * cellId (σ p) + γ))).val ⊆
          (PL - PR).roots := by
        intro γ hγ
        rw [Finset.mem_val, Finset.mem_filter] at hγ
        rw [Polynomial.mem_roots (sub_ne_zero.mpr hPne), Polynomial.IsRoot, Polynomial.eval_sub,
          hPL_eval, hPR_eval, sub_eq_zero]
        exact hγ.2
      calc _ ≤ (PL - PR).roots.card :=
            Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
        _ ≤ (PL - PR).natDegree := Polynomial.card_roots' _
        _ ≤ max PL.natDegree PR.natDegree := Polynomial.natDegree_sub_le _ _
        _ ≤ Fintype.card ι := max_le (hdeg_le _) (hdeg_le _)
    rw [mul_comm (Fintype.card ι)]
    exact Nat.mul_le_mul_left (Fintype.card F) hcard_le
  · rw [← ENNReal.add_div, ← Nat.cast_add]
    exact le_of_eq (by congr 1; exact_mod_cast (by ring : Fintype.card ι + Fintype.card ι =
      2 * Fintype.card ι))

end PaperLib.Complexity
