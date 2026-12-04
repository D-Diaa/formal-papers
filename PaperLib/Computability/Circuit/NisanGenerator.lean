/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Probability.PairwiseIndependentHash.Toeplitz
public import Mathlib.Data.ZMod.Basic
public import PaperLib.Computability.Circuit.BranchingProgramMatrix

import CslibFrontier.Probability.PairwiseIndependentHash.Mixing
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nisan's Recursive Pairwise-Independent Hash Generator

This module formalizes Nisan's pseudorandom generator (N. Nisan, *Pseudorandom generators for
space-bounded computation*, Combinatorica 12 (1992), 449–461) for length-$n$, width-$w$
deterministic read-once branching programs (`PaperLib.Computability.ROBP`) over finite alphabets,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Computability.nisanHashSeed`, `PaperLib.Computability.nisanHash`: computable binary
  Toeplitz hash family over `Fin m → ZMod 2` using `3 * m - 1` seed bits (`m ≥ 1`).
* `PaperLib.Computability.nisanSeed`, `PaperLib.Computability.nisanSeedBits`,
  `PaperLib.Computability.nisanBlockGen`: computable recursive Nisan block generator on `2 ^ k`
  blocks of `m`-bit vectors.
* `PaperLib.Computability.bitVecToNat`, `PaperLib.Computability.natToBitVec`,
  `PaperLib.Computability.bitVecToNatEquiv`, `PaperLib.Computability.bitVecModProj`,
  `PaperLib.Computability.nisanGen`, `PaperLib.Computability.nisanBitParam`: computable binary
  evaluation, modular alphabet projection, full length-`n` generator, and logarithmic bit-width
  parameter.
* `PaperLib.Computability.nisanHittingSet`: explicit computable hitting set induced by `nisanGen`.

## Main results

* `PaperLib.Computability.isPairwiseIndependentHash_nisanHash`,
  `PaperLib.Computability.card_nisanHashSeed`: pairwise independence and seed count for binary
  Toeplitz hashing.
* `PaperLib.Computability.expect_linftyRowNorm_hash_mix_le`: pairwise-independent hash mixing
  lemma for rectangular permutation matrices in `Matrix.linftyRowNorm`.
* `PaperLib.Computability.nisanBlockGen_expect_segment_error_le`,
  `PaperLib.Computability.nisanBlockGen_linftyRowNorm_sub_le`: inductive aligned-segment and
  full-length `linftyRowNorm` error bounds for `nisanBlockGen`.
* `PaperLib.Computability.nisanGen_fools_two_pow`, `PaperLib.Computability.nisanGen_fools_bool`,
  `PaperLib.Computability.nisanGen_fools_fin`: explicit PRG fooling theorems for `Fin (2 ^ b)`,
  `Bool`, and arbitrary `Fin q` (`[NeZero q]`).
* `PaperLib.Computability.nisanSeedBits_le_log_mul_log`,
  `PaperLib.Computability.nisanSeedBits_poly_isBigO_log_sq`: `O(log n * log(n q w / ε))` and
  `O((log n)^2)` seed-length bounds.
* `PaperLib.Computability.isROBPHittingSet_nisanHittingSet`,
  `PaperLib.Computability.card_nisanHittingSet_le`: hitting-set correctness and cardinality bound.

## References

* N. Nisan, *Pseudorandom generators for space-bounded computation*, Combinatorica **12** (1992),
  449–461, `doi:10.1007/bf01305237`.
* S. P. Vadhan, *Pseudorandomness*, Foundations and Trends in Theoretical Computer Science **7**
  (2012), no. 1–3, 1–336, `doi:10.1561/0400000010`.
* S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009, ISBN `978-0-521-42426-4`.
-/

public section

namespace PaperLib.Computability

open Finset Matrix
open scoped BigOperators

universe u v w'

section ToeplitzWrapper

/-! ### 1. Computable Binary Toeplitz Hash Wrapper -/

/-- Seed space `(Fin (m + m - 1) → ZMod 2) × (Fin m → ZMod 2)` for binary Toeplitz hashing on
`Fin m → ZMod 2`. -/
abbrev nisanHashSeed (m : ℕ) : Type :=
  (Fin (m + m - 1) → ZMod 2) × (Fin m → ZMod 2)

/-- Computable binary Toeplitz hash map `x ↦ T x + v` on `Fin m → ZMod 2`. -/
@[expose] def nisanHash (m : ℕ) (s : nisanHashSeed m) (x : Fin m → ZMod 2) : Fin m → ZMod 2 :=
  Cslib.Probability.toeplitzHash s x

/-- The binary Toeplitz hash family `nisanHash m` is pairwise independent. -/
theorem isPairwiseIndependentHash_nisanHash (m : ℕ) :
    Cslib.Probability.IsPairwiseIndependentHash (nisanHash m) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Cslib.Probability.isPairwiseIndependentHash_toeplitzHash

/-- For `m ≥ 1`, `nisanHashSeed m` has cardinality `2 ^ (3 * m - 1)`. -/
theorem card_nisanHashSeed (m : ℕ) (hm : 1 ≤ m) :
    Fintype.card (nisanHashSeed m) = 2 ^ (3 * m - 1) := by
  have hcard : Fintype.card (nisanHashSeed m) = Fintype.card (ZMod 2) ^ (m + 2 * m - 1) :=
    Cslib.Probability.card_toeplitzHash_seed (F := ZMod 2) (m := m) (n := m)
  rw [hcard, ZMod.card 2]
  congr 1
  omega

end ToeplitzWrapper

section HashMixing

/-! ### 2. Pairwise-Independent Hash Mixing for Rectangular Permutation Matrices -/

private lemma rectPermMatrix_mul_rectPermMatrix_entry {U V W : Type*} [Fintype V]
    [DecidableEq V] [DecidableEq W] (f : U → V) (g : V → W) (u : U) (w : W) :
    (Matrix.rectPermMatrix ℝ f * Matrix.rectPermMatrix ℝ g) u w =
      ∑ v : V, if f u = v ∧ g v = w then (1 : ℝ) else 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [Matrix.rectPermMatrix_apply]
  split_ifs <;> simp_all

private lemma sum_card_filter_eq_card {X α : Type*} [Fintype X] [Fintype α] [DecidableEq α]
    (φ : X → α) :
    ∑ a : α, (Finset.univ.filter fun x : X ↦ φ x = a).card = Fintype.card X := by
  classical
  rw [← Finset.card_biUnion]
  · congr 1
    ext x
    simp
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxa hxb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxa hxb
    exact hab (hxa.symm.trans hxb)

private lemma sum_dens_filter_eq_one {X α : Type*} [Fintype X] [Nonempty X]
    [Fintype α] [DecidableEq α] (φ : X → α) :
    ∑ a : α, ((Finset.univ.filter fun x : X ↦ φ x = a).dens : ℝ) = 1 := by
  have hcard_ne : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Finset.dens, NNRat.cast_div, NNRat.cast_natCast]
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_card_filter_eq_card φ, div_self hcard_ne]

private lemma dens_cast_real {X : Type*} [Fintype X] (A : Finset X) :
    (A.dens : ℝ) = (Fintype.card X : ℝ)⁻¹ * (A.card : ℝ) := by
  simp only [Finset.dens, NNRat.cast_mul, NNRat.cast_inv, NNRat.cast_natCast, div_eq_inv_mul]

/-- **Pairwise-independent hash mixing for rectangular permutation matrices**:
for any pairwise independent hash family `h : H → X → X` and maps `f : X → U → V`,
`g : X → V → W`, the expected `linftyRowNorm` error between `|X|⁻¹ • ∑ x, R(f x) * R(g (h s x))`
and the independent product `(|X|⁻¹ • ∑ x, R(f x)) * (|X|⁻¹ • ∑ y, R(g y))` is at most
`|U| * √(|V| * |W|) / √|X|`. -/
theorem expect_linftyRowNorm_hash_mix_le
    {H X U V W : Type*} [Fintype H] [Nonempty H] [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype U] [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {h : H → X → X} (hh : Cslib.Probability.IsPairwiseIndependentHash h)
    (f : X → U → V) (g : X → V → W) :
    let A : X → Matrix U V ℝ := fun x ↦ Matrix.rectPermMatrix ℝ (f x)
    let B : X → Matrix V W ℝ := fun y ↦ Matrix.rectPermMatrix ℝ (g y)
    let Abar : Matrix U V ℝ := (Fintype.card X : ℝ)⁻¹ • ∑ x : X, A x
    let Bbar : Matrix V W ℝ := (Fintype.card X : ℝ)⁻¹ • ∑ y : X, B y
    let M : H → Matrix U W ℝ := fun s ↦ (Fintype.card X : ℝ)⁻¹ • ∑ x : X, A x * B (h s x)
    (Fintype.card H : ℝ)⁻¹ * ∑ s : H, (M s - Abar * Bbar).linftyRowNorm ≤
      (Fintype.card U : ℝ) * Real.sqrt ((Fintype.card V : ℝ) * (Fintype.card W : ℝ)) /
        Real.sqrt (Fintype.card X : ℝ) := by
  intro A B Abar Bbar M
  let S : U → V → Finset X := fun u v ↦ Finset.univ.filter fun x : X ↦ f x u = v
  let T : V → W → Finset X := fun v w ↦ Finset.univ.filter fun y : X ↦ g y v = w
  have hentry : ∀ (s : H) (u : U) (w : W),
      (M s - Abar * Bbar) u w =
        ∑ v : V, ((({x ∈ S u v | h s x ∈ T v w}).dens : ℝ) -
          ((S u v).dens : ℝ) * ((T v w).dens : ℝ)) := by
    intro s u w
    have hM : (M s) u w = ∑ v : V, (({x ∈ S u v | h s x ∈ T v w}).dens : ℝ) := by
      simp only [M, A, B, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
        rectPermMatrix_mul_rectPermMatrix_entry]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [dens_cast_real]
      congr 1
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : f x u = v <;> by_cases h2 : g (h s x) v = w <;> simp [h1, h2]
    have hAB : (Abar * Bbar) u w = ∑ v : V, ((S u v).dens : ℝ) * ((T v w).dens : ℝ) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [Abar, Bbar, A, B, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
        Matrix.rectPermMatrix_apply]
      have hS : (Fintype.card X : ℝ)⁻¹ * (∑ x : X, if f x u = v then (1 : ℝ) else 0) =
          ((S u v).dens : ℝ) := by
        rw [dens_cast_real]; congr 1
        rw [← Finset.sum_filter, Finset.card_eq_sum_ones, Nat.cast_sum]; simp [S]
      have hT : (Fintype.card X : ℝ)⁻¹ * (∑ y : X, if g y v = w then (1 : ℝ) else 0) =
          ((T v w).dens : ℝ) := by
        rw [dens_cast_real]; congr 1
        rw [← Finset.sum_filter, Finset.card_eq_sum_ones, Nat.cast_sum]; simp [T]
      rw [hS, hT]
    simp only [Matrix.sub_apply, hM, hAB, Finset.sum_sub_distrib]
  let err : H → U → V → W → ℝ := fun s u v w ↦
    |(({x ∈ S u v | h s x ∈ T v w}).dens : ℝ) - ((S u v).dens : ℝ) * ((T v w).dens : ℝ)|
  have hnorm_le : ∀ s : H, (M s - Abar * Bbar).linftyRowNorm ≤
      ∑ u : U, ∑ v : V, ∑ w : W, err s u v w := fun s ↦ calc
    (M s - Abar * Bbar).linftyRowNorm ≤ ∑ u : U, ∑ w : W, |(M s - Abar * Bbar) u w| :=
        linftyRowNorm_le_sum_sum_abs _
    _ ≤ ∑ u : U, ∑ w : W, ∑ v : V, err s u v w :=
        Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun w _ ↦ by
          rw [hentry s u w]; exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ u : U, ∑ v : V, ∑ w : W, err s u v w :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hexpect_mix : ∀ u v w, (Fintype.card H : ℝ)⁻¹ * ∑ s : H, err s u v w ≤
      Real.sqrt (((S u v).dens : ℝ) * ((T v w).dens : ℝ)) / Real.sqrt (Fintype.card X : ℝ) := by
    intro u v w
    have hexp : (Fintype.card H : ℝ)⁻¹ * ∑ s : H, err s u v w = 𝔼 s : H, err s u v w := by
      simp only [Finset.expect_univ, NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast]
    rw [hexp]
    exact (hh.expect_abs_dens_filter_apply_mem_sub_le (S u v) (T v w)).trans_eq
      (Real.sqrt_div (by positivity) _)
  have hCS : ∀ u : U, ∑ v : V, ∑ w : W, Real.sqrt (((S u v).dens : ℝ) * ((T v w).dens : ℝ)) ≤
      Real.sqrt ((Fintype.card V : ℝ) * (Fintype.card W : ℝ)) := by
    intro u
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (V × W))
      (fun _ ↦ (1 : ℝ)) (fun p ↦ Real.sqrt (((S u p.fst).dens : ℝ) * ((T p.fst p.snd).dens : ℝ)))
    have hones : (∑ _p : V × W, (1 : ℝ) ^ 2) = (Fintype.card V : ℝ) * (Fintype.card W : ℝ) := by
      simp [Fintype.card_prod]
    have hpart :
        ∑ p : V × W, Real.sqrt (((S u p.fst).dens : ℝ) * ((T p.fst p.snd).dens : ℝ)) ^ 2 = 1 := by
      have hsq_eq : ∀ p : V × W,
          Real.sqrt (((S u p.fst).dens : ℝ) * ((T p.fst p.snd).dens : ℝ)) ^ 2 =
            ((S u p.fst).dens : ℝ) * ((T p.fst p.snd).dens : ℝ) :=
        fun _ ↦ Real.sq_sqrt (by positivity)
      simp_rw [hsq_eq, Fintype.sum_prod_type, ← Finset.mul_sum,
        show ∀ v : V, ∑ w : W, ((T v w).dens : ℝ) = 1 from fun v ↦ sum_dens_filter_eq_one (g · v),
        mul_one]
      exact sum_dens_filter_eq_one (f · u)
    rw [hones, hpart, mul_one] at hsq
    simp_rw [one_mul, Fintype.sum_prod_type] at hsq
    exact Real.le_sqrt_of_sq_le hsq
  have hswap : ∑ s : H, ∑ u : U, ∑ v : V, ∑ w : W, err s u v w =
      ∑ u : U, ∑ v : V, ∑ w : W, ∑ s : H, err s u v w := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  calc
    (Fintype.card H : ℝ)⁻¹ * ∑ s : H, (M s - Abar * Bbar).linftyRowNorm
        ≤ (Fintype.card H : ℝ)⁻¹ * ∑ s : H, ∑ u : U, ∑ v : V, ∑ w : W, err s u v w :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ hnorm_le s) (by positivity)
    _ = ∑ u : U, ∑ v : V, ∑ w : W, (Fintype.card H : ℝ)⁻¹ * ∑ s : H, err s u v w := by
          rw [hswap, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    _ ≤ ∑ u : U, ∑ v : V, ∑ w : W,
          Real.sqrt (((S u v).dens : ℝ) * ((T v w).dens : ℝ)) / Real.sqrt (Fintype.card X : ℝ) :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
            Finset.sum_le_sum fun w _ ↦ hexpect_mix u v w
    _ = ∑ u : U, (∑ v : V, ∑ w : W,
          Real.sqrt (((S u v).dens : ℝ) * ((T v w).dens : ℝ))) / Real.sqrt (Fintype.card X : ℝ) :=
          Finset.sum_congr rfl fun _ _ ↦ by simp_rw [← Finset.sum_div]
    _ ≤ ∑ _u : U,
          Real.sqrt ((Fintype.card V : ℝ) * (Fintype.card W : ℝ)) /
            Real.sqrt (Fintype.card X : ℝ) :=
          Finset.sum_le_sum fun u _ ↦ div_le_div_of_nonneg_right (hCS u) (Real.sqrt_nonneg _)
    _ = (Fintype.card U : ℝ) * Real.sqrt ((Fintype.card V : ℝ) * (Fintype.card W : ℝ)) /
          Real.sqrt (Fintype.card X : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end HashMixing

section GeneratorDefs

/-! ### 3. Computable Nisan Recursive Generator and Bit Projections -/

/-- Seed space `(Fin m → ZMod 2) × (Fin k → nisanHashSeed m)` for depth-`k` Nisan generator over
`m`-bit strings. -/
abbrev nisanSeed (m k : ℕ) : Type :=
  (Fin m → ZMod 2) × (Fin k → nisanHashSeed m)

/-- Seed length in bits for depth-`k` Nisan generator over `m`-bit strings (`m ≥ 1`):
`m + k * (3 * m - 1)`. -/
@[expose] def nisanSeedBits (m k : ℕ) : ℕ :=
  m + k * (3 * m - 1)

/-- For `m ≥ 1`, `nisanSeed m k` has cardinality `2 ^ nisanSeedBits m k`. -/
theorem card_nisanSeed (m k : ℕ) (hm : 1 ≤ m) :
    Fintype.card (nisanSeed m k) = 2 ^ nisanSeedBits m k := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card 2,
    Fintype.card_fin, Fintype.card_fin, card_nisanHashSeed m hm, ← pow_mul, ← pow_add]
  simp only [nisanSeedBits, Nat.mul_comm]

/-- Computable recursive Nisan block generator producing `2 ^ k` blocks of `m`-bit vectors from a
seed in `nisanSeed m k`. -/
@[expose] def nisanBlockGen (m : ℕ) : (k : ℕ) → nisanSeed m k → Fin (2 ^ k) → (Fin m → ZMod 2)
  | 0, z, _ => z.fst
  | k + 1, z, i =>
      let (x, hs) := z
      if h : i.val < 2 ^ k then
        nisanBlockGen m k (x, fun j ↦ hs j.castSucc) ⟨i.val, h⟩
      else
        nisanBlockGen m k (nisanHash m (hs (Fin.last k)) x, fun j ↦ hs j.castSucc)
          ⟨i.val - 2 ^ k, by
            have : i.val < 2 ^ k * 2 := by simpa [Nat.pow_succ] using i.isLt
            omega⟩

/-- Base equation for `nisanBlockGen` at depth `0`. -/
@[simp]
lemma nisanBlockGen_zero (m : ℕ) (z : nisanSeed m 0) (i : Fin (2 ^ 0)) :
    nisanBlockGen m 0 z i = z.fst := by
  cases z; rfl

/-- Left-half equation for `nisanBlockGen` at depth `k + 1`. -/
lemma nisanBlockGen_succ_left (m k : ℕ) (x : Fin m → ZMod 2) (hs : Fin (k + 1) → nisanHashSeed m)
    {i : Fin (2 ^ (k + 1))} (hi : i.val < 2 ^ k) :
    nisanBlockGen m (k + 1) (x, hs) i =
      nisanBlockGen m k (x, fun j ↦ hs j.castSucc) ⟨i.val, hi⟩ := by
  simp [nisanBlockGen, hi]

/-- Right-half equation for `nisanBlockGen` at depth `k + 1`. -/
lemma nisanBlockGen_succ_right (m k : ℕ) (x : Fin m → ZMod 2) (hs : Fin (k + 1) → nisanHashSeed m)
    {i : Fin (2 ^ (k + 1))} (hi : ¬ i.val < 2 ^ k) :
    nisanBlockGen m (k + 1) (x, hs) i =
      nisanBlockGen m k (nisanHash m (hs (Fin.last k)) x, fun j ↦ hs j.castSucc)
        ⟨i.val - 2 ^ k, by
          have : i.val < 2 ^ k * 2 := by simpa [Nat.pow_succ] using i.isLt
          omega⟩ := by
  simp [nisanBlockGen, hi]

/-- Computable binary evaluation of `x : Fin m → ZMod 2` in `[0, 2 ^ m)`. -/
@[expose] def bitVecToNat {m : ℕ} (x : Fin m → ZMod 2) : ℕ :=
  ∑ i : Fin m, (x i).val * 2 ^ i.val

/-- Computable inverse of `bitVecToNat` mapping a natural number `k` to its `m` lowest binary
digits in `Fin m → ZMod 2`. -/
@[expose] def natToBitVec (m k : ℕ) : Fin m → ZMod 2 :=
  fun i ↦ ((k / 2 ^ i.val : ℕ) : ZMod 2)

private lemma bitVecToNat_succ {m : ℕ} (x : Fin (m + 1) → ZMod 2) :
    bitVecToNat x = bitVecToNat (fun i : Fin m ↦ x i.castSucc) + (x (Fin.last m)).val * 2 ^ m := by
  simp only [bitVecToNat, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]

/-- `bitVecToNat x` is strictly less than `2 ^ m`. -/
theorem bitVecToNat_lt : ∀ {m : ℕ} (x : Fin m → ZMod 2), bitVecToNat x < 2 ^ m
  | 0, x => by simp [bitVecToNat]
  | m + 1, x => by
    have ih := bitVecToNat_lt (fun i : Fin m ↦ x i.castSucc)
    have hval : (x (Fin.last m)).val < 2 := ZMod.val_lt (x (Fin.last m))
    rw [bitVecToNat_succ, Nat.pow_succ]; nlinarith

/-- Left inverse law: `natToBitVec m (bitVecToNat x) = x`. -/
@[simp]
theorem natToBitVec_bitVecToNat :
    ∀ {m : ℕ} (x : Fin m → ZMod 2), natToBitVec m (bitVecToNat x) = x
  | 0, x => by funext i; exact Fin.elim0 i
  | m + 1, x => by
    have ih := natToBitVec_bitVecToNat (fun i : Fin m ↦ x i.castSucc)
    have hlt := bitVecToNat_lt (fun i : Fin m ↦ x i.castSucc)
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [natToBitVec, Fin.val_last, bitVecToNat_succ]
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt, Nat.zero_add,
        ZMod.natCast_zmod_val]
    · have hexp : 2 ^ m = 2 ^ (m - j.val) * 2 ^ j.val := by
        rw [← Nat.pow_add, Nat.sub_add_cancel j.isLt.le]
      have hdiv : bitVecToNat x / 2 ^ j.val =
          bitVecToNat (fun k : Fin m ↦ x k.castSucc) / 2 ^ j.val +
            (x (Fin.last m)).val * 2 ^ (m - j.val) := by
        rw [bitVecToNat_succ, hexp, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by positivity)]
      have hmod0 : (((x (Fin.last m)).val * 2 ^ (m - j.val) : ℕ) : ZMod 2) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr
          (dvd_mul_of_dvd_right (dvd_pow_self 2 (by have := j.isLt; omega)) _)
      have hj_eq := congrFun ih j
      simp only [natToBitVec, Fin.val_castSucc] at hj_eq ⊢
      rw [hdiv, Nat.cast_add, hmod0, add_zero, hj_eq]

/-- Right inverse law: `bitVecToNat (natToBitVec m k) = k` for `k < 2 ^ m`. -/
theorem bitVecToNat_natToBitVec :
    ∀ {m k : ℕ}, k < 2 ^ m → bitVecToNat (natToBitVec m k) = k
  | 0, k, hk => by
    have hk0 : k = 0 := Nat.lt_one_iff.mp (by simpa using hk)
    subst hk0; simp [bitVecToNat]
  | m + 1, k, hk => by
    have hrest : (fun i : Fin m ↦ natToBitVec (m + 1) k i.castSucc) =
      natToBitVec m (k % 2 ^ m) := by
      funext i
      have hexp : 2 ^ m = 2 ^ (m - i.val) * 2 ^ i.val := by
        rw [← Nat.pow_add, Nat.sub_add_cancel i.isLt.le]
      have hdiv_eq : k / 2 ^ i.val = (k % 2 ^ m) / 2 ^ i.val + (k / 2 ^ m) * 2 ^ (m - i.val) := by
        have hdecomp : k = k % 2 ^ m + ((k / 2 ^ m) * 2 ^ (m - i.val)) * 2 ^ i.val := by
          rw [Nat.mul_assoc, ← hexp]; linarith [Nat.div_add_mod' k (2 ^ m)]
        conv_lhs => rw [hdecomp]
        rw [Nat.add_mul_div_right _ _ (by positivity)]
      have hmod0 : (((k / 2 ^ m) * 2 ^ (m - i.val) : ℕ) : ZMod 2) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr
          (dvd_mul_of_dvd_right (dvd_pow_self 2 (by have := i.isLt; omega)) _)
      simp only [natToBitVec, Fin.val_castSucc, hdiv_eq, Nat.cast_add, hmod0, add_zero]
    have ih := bitVecToNat_natToBitVec (m := m) (k := k % 2 ^ m) (Nat.mod_lt k (by positivity))
    have hlast_lt : k / 2 ^ m < 2 :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by simpa [Nat.pow_succ, mul_comm] using hk)
    have hlast : (natToBitVec (m + 1) k (Fin.last m)).val = k / 2 ^ m := by
      simp only [natToBitVec, Fin.val_last, ZMod.val_natCast, Nat.mod_eq_of_lt hlast_lt]
    rw [bitVecToNat_succ, hrest, ih, hlast]; linarith [Nat.div_add_mod' k (2 ^ m)]

/-- Computable equivalence between `Fin m → ZMod 2` and `Fin (2 ^ m)` via `bitVecToNat`. -/
@[expose] def bitVecToNatEquiv (m : ℕ) : (Fin m → ZMod 2) ≃ Fin (2 ^ m) where
  toFun x := ⟨bitVecToNat x, bitVecToNat_lt x⟩
  invFun k := natToBitVec m k.val
  left_inv x := natToBitVec_bitVecToNat x
  right_inv k := Fin.ext (bitVecToNat_natToBitVec k.isLt)

/-- `bitVecToNat` induces a bijection `(Fin m → ZMod 2) → Fin (2 ^ m)`. -/
theorem bitVecToNat_bijective (m : ℕ) :
    Function.Bijective
      (fun x : Fin m → ZMod 2 ↦ (⟨bitVecToNat x, bitVecToNat_lt x⟩ : Fin (2 ^ m))) :=
  (bitVecToNatEquiv m).bijective

/-- Computable modular alphabet projection from `Fin m → ZMod 2` into `Fin q`. -/
@[expose] def bitVecModProj (m q : ℕ) [NeZero q] (x : Fin m → ZMod 2) : Fin q :=
  ⟨bitVecToNat x % q, Nat.mod_lt _ (NeZero.pos q)⟩

/-- Computable length-`n` Nisan pseudorandom generator over alphabet `Alph` via projection
`proj : (Fin m → ZMod 2) → Alph`. -/
@[expose] def nisanGen (m n : ℕ) {Alph : Type u} (proj : (Fin m → ZMod 2) → Alph)
    (z : nisanSeed m (Nat.clog 2 (max n 1))) (i : Fin n) : Alph :=
  proj (nisanBlockGen m (Nat.clog 2 (max n 1)) z
    ⟨i.val, lt_of_lt_of_le (lt_of_lt_of_le i.isLt (le_max_left n 1))
      (Nat.le_pow_clog (by decide) _)⟩)

/-- Bit-width parameter `m ≥ 1` ensuring both generator error `2 ^ k * w ^ 2 / √(2 ^ m) ≤ ε / 2`
and modular rounding error `n * q / 2 ^ m ≤ ε / 2`. -/
noncomputable def nisanBitParam (n w q : ℕ) (ε : ℝ) : ℕ :=
  let k := Nat.clog 2 (max n 1)
  Nat.clog 2 (max 2 (max
    (Nat.ceil (4 * ((2 : ℝ) ^ (2 * k)) * (w : ℝ) ^ 4 / ε ^ 2))
    (Nat.ceil (2 * (n : ℝ) * (q : ℝ) / ε))))

end GeneratorDefs

section MainTheorems

/-! ### 4. Fooling Bounds, Seed Length, and Explicit Hitting Sets -/

private lemma nisanBitParam_gen_err_le {n w q : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ((2 ^ Nat.clog 2 (max n 1) : ℕ) : ℝ) * (w : ℝ) ^ 2 /
        Real.sqrt ((2 ^ nisanBitParam n w q ε : ℕ) : ℝ) ≤ ε / 2 := by
  set k := Nat.clog 2 (max n 1)
  set m := nisanBitParam n w q ε
  have hceil : Nat.ceil (4 * ((2 : ℝ) ^ (2 * k)) * (w : ℝ) ^ 4 / ε ^ 2) ≤ 2 ^ m :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (Nat.le_pow_clog (by decide) _)
  have hreal : 4 * ((2 : ℝ) ^ (2 * k)) * (w : ℝ) ^ 4 / ε ^ 2 ≤ (2 ^ m : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
  have hmul : (2 * ((2 ^ k : ℕ) : ℝ) * (w : ℝ) ^ 2 / ε) ^ 2 ≤ (2 ^ m : ℝ) := by
    have heq : (2 * ((2 ^ k : ℕ) : ℝ) * (w : ℝ) ^ 2 / ε) ^ 2 =
        4 * ((2 : ℝ) ^ (2 * k)) * (w : ℝ) ^ 4 / ε ^ 2 := by
      push_cast; rw [mul_comm 2 k, pow_mul]; ring
    rw [heq]; exact hreal
  have hsqrt : 2 * ((2 ^ k : ℕ) : ℝ) * (w : ℝ) ^ 2 / ε ≤ Real.sqrt ((2 ^ m : ℕ) : ℝ) := by
    simpa using Real.le_sqrt_of_sq_le hmul
  rw [div_le_div_iff₀ (by positivity) zero_lt_two]
  have hmul2 := mul_le_mul_of_nonneg_right hsqrt hε.le
  rw [div_mul_cancel₀ _ hε.ne'] at hmul2
  linarith

private lemma nisanBitParam_mod_err_le {n w q : ℕ} {ε : ℝ} (hε : 0 < ε) :
    (n : ℝ) * (q : ℝ) / ((2 ^ nisanBitParam n w q ε : ℕ) : ℝ) ≤ ε / 2 := by
  set m := nisanBitParam n w q ε
  have hceil : Nat.ceil (2 * (n : ℝ) * (q : ℝ) / ε) ≤ 2 ^ m :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (Nat.le_pow_clog (by decide) _)
  have hreal : 2 * (n : ℝ) * (q : ℝ) / ε ≤ (2 ^ m : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
  rw [div_le_div_iff₀ (by positivity) zero_lt_two]
  have hmul2 := mul_le_mul_of_nonneg_right hreal hε.le
  rw [div_mul_cancel₀ _ hε.ne', mul_comm] at hmul2
  push_cast at hmul2 ⊢; linarith

private def snocSeedEquiv (k : ℕ) (α : Type*) :
    ((Fin k → α) × α) ≃ (Fin (k + 1) → α) where
  toFun p := Fin.snoc p.fst p.snd
  invFun f := (fun j ↦ f j.castSucc, f (Fin.last k))
  left_inv p := by ext j <;> simp
  right_inv f := by ext i; refine Fin.lastCases ?_ ?_ i <;> simp

private lemma linftyRowNorm_zero_matrix {U V : Type*} [Fintype U] [Fintype V] :
    (0 : Matrix U V ℝ).linftyRowNorm = 0 := by
  have hle : (0 : Matrix U V ℝ).linftyRowNorm ≤ 0 :=
    (linftyRowNorm_le_sum_sum_abs _).trans (by simp)
  exact le_antisymm hle (linftyRowNorm_nonneg _)

private noncomputable def nisanSegMat {Z : Type v} {m k N a b : ℕ}
    (hb_eq : b = a + 2 ^ k) (hb : b ≤ N) (P : ROBP.{0, v, w'} N (Fin m → ZMod 2) Z)
    (hs : Fin k → nisanHashSeed m) :
    Matrix (P.V ⟨a, Nat.lt_succ_of_le (le_trans (by rw [hb_eq]; exact Nat.le_add_right a _) hb)⟩)
      (P.V ⟨b, Nat.lt_succ_of_le hb⟩) ℝ :=
  ROBP.expectSegmentMatrix P a b (by rw [hb_eq]; exact Nat.le_add_right a _) hb
    (fun x (i : Fin (b - a)) ↦ nisanBlockGen m k (x, hs) ⟨i.val, by omega⟩)

private lemma expectSegmentMatrix_depth_zero {Z : Type v} {m N a b : ℕ}
    (hb_eq : b = a + 2 ^ 0) (hb : b ≤ N) (P : ROBP.{0, v, w'} N (Fin m → ZMod 2) Z)
    (hs : Fin 0 → nisanHashSeed m) :
    nisanSegMat hb_eq hb P hs =
      ROBP.uniformSegmentMatrix P a b (by rw [hb_eq]; exact Nat.le_add_right a _) hb := by
  have hba : b - a = 1 := by simp only [Nat.pow_zero] at hb_eq; omega
  let e : (Fin m → ZMod 2) ≃ (Fin (b - a) → (Fin m → ZMod 2)) :=
    { toFun := fun x _ ↦ x
      invFun := fun y ↦ y ⟨0, by omega⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ by
        funext i
        have hi : i.val = 0 := by have := i.isLt; omega
        exact congrArg y (Fin.ext hi.symm) }
  have hcard : Fintype.card (Fin m → ZMod 2) =
      Fintype.card (Fin (b - a) → (Fin m → ZMod 2)) := Fintype.card_congr e
  have hsum : ∑ x : Fin m → ZMod 2,
        ROBP.segmentMatrix P a b (by rw [hb_eq]; exact Nat.le_add_right a _) hb
          (fun i : Fin (b - a) ↦ nisanBlockGen m 0 (x, hs) ⟨i.val, by omega⟩) =
      ∑ y : Fin (b - a) → (Fin m → ZMod 2),
        ROBP.segmentMatrix P a b (by rw [hb_eq]; exact Nat.le_add_right a _) hb y :=
    Fintype.sum_equiv e _ _ fun _ ↦ by congr 1
  change ((Fintype.card (Fin m → ZMod 2) : ℝ)⁻¹) • ∑ x : Fin m → ZMod 2, _ =
    ((Fintype.card (Fin (b - a) → (Fin m → ZMod 2)) : ℝ)⁻¹) •
      ∑ y : Fin (b - a) → (Fin m → ZMod 2), _
  rw [hcard, hsum]; rfl

private lemma linftyRowNorm_sub_mul_le {U V W : Type*} [Fintype U] [Fintype V] [Fintype W]
    {M : Matrix U W ℝ} {A U_L : Matrix U V ℝ} {B U_R : Matrix V W ℝ}
    (hA : A.IsRectRowStochastic) (hUR : U_R.IsRectRowStochastic) :
    (M - U_L * U_R).linftyRowNorm ≤
      (M - A * B).linftyRowNorm + ((A - U_L).linftyRowNorm + (B - U_R).linftyRowNorm) := by
  rw [← sub_add_sub_cancel M (A * B) (U_L * U_R)]
  exact (linftyRowNorm_add_le _ _).trans
    (add_le_add le_rfl (linftyRowNorm_mul_sub_mul_le hA hUR))

private lemma nisanBlockGen_split_seg {Z : Type v} {m k N a mid b : ℕ}
    (hmid_def : mid = a + 2 ^ k) (hmid_eq : b = mid + 2 ^ k)
    (ham : a ≤ mid) (hmb : mid ≤ b) (hmid_le : mid ≤ N) (hb : b ≤ N)
    (P : ROBP.{0, v, w'} N (Fin m → ZMod 2) Z) (hs : Fin k → nisanHashSeed m)
    (s : nisanHashSeed m) (x : Fin m → ZMod 2) :
    ROBP.segmentMatrix P a b (ham.trans hmb) hb
        (fun i : Fin (b - a) ↦
          nisanBlockGen m (k + 1) (x, Fin.snoc hs s)
            ⟨i.val, by have := i.isLt; rw [Nat.pow_succ]; omega⟩) =
      ROBP.segmentMatrix P a mid ham hmid_le
          (fun i : Fin (mid - a) ↦ nisanBlockGen m k (x, hs) ⟨i.val, by omega⟩) *
        ROBP.segmentMatrix P mid b hmb hb
          (fun i : Fin (b - mid) ↦
            nisanBlockGen m k (nisanHash m s x, hs) ⟨i.val, by omega⟩) := by
  have hj : (fun j : Fin k ↦ (Fin.snoc hs s : Fin (k + 1) → nisanHashSeed m) j.castSucc) = hs :=
    funext fun j ↦ by simp
  have hlast : (Fin.snoc hs s : Fin (k + 1) → nisanHashSeed m) (Fin.last k) = s := by simp
  have hL :
      (fun i : Fin (mid - a) ↦ nisanBlockGen m (k + 1) (x, Fin.snoc hs s)
          ⟨i.val, by have := i.isLt; rw [Nat.pow_succ]; omega⟩) =
        fun i : Fin (mid - a) ↦ nisanBlockGen m k (x, hs) ⟨i.val, by omega⟩ := funext fun i ↦ by
    have hi : i.val < 2 ^ k := by have := i.isLt; omega
    have hlt : i.val < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    rw [nisanBlockGen_succ_left m k x (Fin.snoc hs s) (i := ⟨i.val, hlt⟩) hi, hj]
  have hR :
      (fun i : Fin (b - mid) ↦ nisanBlockGen m (k + 1) (x, Fin.snoc hs s)
          ⟨mid - a + i.val, by have := i.isLt; rw [Nat.pow_succ]; omega⟩) =
        fun i : Fin (b - mid) ↦
          nisanBlockGen m k (nisanHash m s x, hs) ⟨i.val, by omega⟩ := funext fun i ↦ by
    have hnot : ¬ (mid - a + i.val < 2 ^ k) := by omega
    have hlt : mid - a + i.val < 2 ^ (k + 1) := by have := i.isLt; rw [Nat.pow_succ]; omega
    rw [nisanBlockGen_succ_right m k x (Fin.snoc hs s) (i := ⟨mid - a + i.val, hlt⟩) hnot,
      hlast, hj]
    congr 1; exact Fin.ext (by dsimp only; omega)
  exact (ROBP.segmentMatrix_split P ham hmb hb _).trans
    (congrArg₂ (· * ·)
      (congrArg (ROBP.segmentMatrix P a mid ham hmid_le) hL)
      (congrArg (ROBP.segmentMatrix P mid b hmb hb) hR))

private lemma nisanBlockGen_step_mix_le {Z : Type v} {m w k N a mid b : ℕ}
    (hmid_def : mid = a + 2 ^ k) (hmid_eq : b = mid + 2 ^ k) (hb_eq : b = a + 2 ^ (k + 1))
    (ham : a ≤ mid) (hmb : mid ≤ b) (hmid_le : mid ≤ N) (hb : b ≤ N)
    (P : ROBP.{0, v, w'} N (Fin m → ZMod 2) Z) (hP : P.width ≤ w)
    (hs : Fin k → nisanHashSeed m) :
    (Fintype.card (nisanHashSeed m) : ℝ)⁻¹ * ∑ s : nisanHashSeed m,
        (nisanSegMat hb_eq hb P (Fin.snoc hs s) -
          ROBP.uniformSegmentMatrix P a mid ham hmid_le *
            ROBP.uniformSegmentMatrix P mid b hmb hb).linftyRowNorm ≤
      (w : ℝ) ^ 2 / Real.sqrt ((2 ^ m : ℕ) : ℝ) +
        (nisanSegMat hmid_def hmid_le P hs -
          ROBP.uniformSegmentMatrix P a mid ham hmid_le).linftyRowNorm +
        (nisanSegMat hmid_eq hb P hs -
          ROBP.uniformSegmentMatrix P mid b hmb hb).linftyRowNorm := by
  let _ := Classical.decEq (P.V ⟨mid, Nat.lt_succ_of_le hmid_le⟩)
  let _ := Classical.decEq (P.V ⟨b, Nat.lt_succ_of_le hb⟩)
  let U_L := ROBP.uniformSegmentMatrix P a mid ham hmid_le
  let U_R := ROBP.uniformSegmentMatrix P mid b hmb hb
  let f := fun x ↦ ROBP.evalSegment P a mid ham hmid_le
    (fun i : Fin (mid - a) ↦ nisanBlockGen m k (x, hs) ⟨i.val, by omega⟩)
  let g := fun y ↦ ROBP.evalSegment P mid b hmb hb
    (fun i : Fin (b - mid) ↦ nisanBlockGen m k (y, hs) ⟨i.val, by omega⟩)
  let Abar := nisanSegMat hmid_def hmid_le P hs
  let Bbar := nisanSegMat hmid_eq hb P hs
  have hAbar_stoch : Abar.IsRectRowStochastic :=
    ROBP.isRectRowStochastic_expectSegmentMatrix P a mid ham hmid_le _
  have hUR_stoch := ROBP.isRectRowStochastic_uniformSegmentMatrix P mid b hmb hb
  have hmix_raw := expect_linftyRowNorm_hash_mix_le (isPairwiseIndependentHash_nisanHash m) f g
  have hAbar_eq : Abar = (Fintype.card (Fin m → ZMod 2) : ℝ)⁻¹ •
      ∑ x : Fin m → ZMod 2, Matrix.rectPermMatrix ℝ (f x) := rfl
  have hBbar_eq : Bbar = (Fintype.card (Fin m → ZMod 2) : ℝ)⁻¹ •
      ∑ y : Fin m → ZMod 2, Matrix.rectPermMatrix ℝ (g y) := rfl
  have hMs_eq : ∀ s : nisanHashSeed m,
      nisanSegMat hb_eq hb P (Fin.snoc hs s) =
        (Fintype.card (Fin m → ZMod 2) : ℝ)⁻¹ • ∑ x : Fin m → ZMod 2,
          Matrix.rectPermMatrix ℝ (f x) * Matrix.rectPermMatrix ℝ (g (nisanHash m s x)) := by
    intro s
    change (Fintype.card (Fin m → ZMod 2) : ℝ)⁻¹ • ∑ x : Fin m → ZMod 2, _ = _
    congr 1
    exact Finset.sum_congr rfl fun x _ ↦
      nisanBlockGen_split_seg hmid_def hmid_eq ham hmb hmid_le hb P hs s x
  have hmix : (Fintype.card (nisanHashSeed m) : ℝ)⁻¹ * ∑ s : nisanHashSeed m,
        (nisanSegMat hb_eq hb P (Fin.snoc hs s) - Abar * Bbar).linftyRowNorm ≤
      (w : ℝ) ^ 2 / Real.sqrt ((2 ^ m : ℕ) : ℝ) := by
    have hmix' :
        (Fintype.card (nisanHashSeed m) : ℝ)⁻¹ * ∑ s : nisanHashSeed m,
            (nisanSegMat hb_eq hb P (Fin.snoc hs s) - Abar * Bbar).linftyRowNorm ≤
        (Fintype.card (P.V ⟨a, Nat.lt_succ_of_le ((ham.trans hmb).trans hb)⟩) : ℝ) *
          Real.sqrt ((Fintype.card (P.V ⟨mid, Nat.lt_succ_of_le hmid_le⟩) : ℝ) *
            (Fintype.card (P.V ⟨b, Nat.lt_succ_of_le hb⟩) : ℝ)) /
          Real.sqrt (Fintype.card (Fin m → ZMod 2) : ℝ) := by
      dsimp only at hmix_raw
      simpa only [← hMs_eq, ← hAbar_eq, ← hBbar_eq] using hmix_raw
    refine hmix'.trans ?_
    rw [show Fintype.card (Fin m → ZMod 2) = 2 ^ m by simp [ZMod.card]]
    have hw1 : (Fintype.card (P.V ⟨a, Nat.lt_succ_of_le ((ham.trans hmb).trans hb)⟩) : ℝ) ≤ w := by
      exact_mod_cast le_trans (P.card_layer_le_width _) hP
    have hw2 : (Fintype.card (P.V ⟨mid, Nat.lt_succ_of_le hmid_le⟩) : ℝ) ≤ w := by
      exact_mod_cast le_trans (P.card_layer_le_width _) hP
    have hw3 : (Fintype.card (P.V ⟨b, Nat.lt_succ_of_le hb⟩) : ℝ) ≤ w := by
      exact_mod_cast le_trans (P.card_layer_le_width _) hP
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have hsq : Real.sqrt ((Fintype.card (P.V ⟨mid, Nat.lt_succ_of_le hmid_le⟩) : ℝ) *
          (Fintype.card (P.V ⟨b, Nat.lt_succ_of_le hb⟩) : ℝ)) ≤ (w : ℝ) :=
      (Real.sqrt_le_sqrt (mul_le_mul hw2 hw3 (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans_eq
        (by rw [← sq, Real.sqrt_sq (Nat.cast_nonneg w)])
    exact (mul_le_mul hw1 hsq (Real.sqrt_nonneg _) (Nat.cast_nonneg w)).trans_eq (by ring)
  have hcardH_ne : (Fintype.card (nisanHashSeed m) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    _ ≤ (Fintype.card (nisanHashSeed m) : ℝ)⁻¹ * ∑ s : nisanHashSeed m,
          ((nisanSegMat hb_eq hb P (Fin.snoc hs s) - Abar * Bbar).linftyRowNorm +
            ((Abar - U_L).linftyRowNorm + (Bbar - U_R).linftyRowNorm)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun _ _ ↦ linftyRowNorm_sub_mul_le hAbar_stoch hUR_stoch)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = (Fintype.card (nisanHashSeed m) : ℝ)⁻¹ * ∑ s : nisanHashSeed m,
            (nisanSegMat hb_eq hb P (Fin.snoc hs s) - Abar * Bbar).linftyRowNorm +
          ((Abar - U_L).linftyRowNorm + (Bbar - U_R).linftyRowNorm) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_add, ← mul_assoc, inv_mul_cancel₀ hcardH_ne, one_mul]
    _ ≤ (w : ℝ) ^ 2 / Real.sqrt ((2 ^ m : ℕ) : ℝ) +
          ((Abar - U_L).linftyRowNorm + (Bbar - U_R).linftyRowNorm) :=
        add_le_add hmix le_rfl
    _ = _ := (add_assoc _ _ _).symm

private lemma nisanBlockGen_expect_segment_error_le_aux {Z : Type v} {m w : ℕ} :
    ∀ (k N a b : ℕ) (hb_eq : b = a + 2 ^ k) (hb : b ≤ N)
      (P : ROBP.{0, v, w'} N (Fin m → ZMod 2) Z),
      P.width ≤ w →
      ((Fintype.card (Fin k → nisanHashSeed m) : ℝ)⁻¹) *
          ∑ hs : Fin k → nisanHashSeed m,
            (nisanSegMat hb_eq hb P hs -
              ROBP.uniformSegmentMatrix P a b
                (by rw [hb_eq]; exact Nat.le_add_right a _) hb).linftyRowNorm ≤
        (((2 ^ k - 1 : ℕ) : ℝ) * (w : ℝ) ^ 2) / Real.sqrt ((2 ^ m : ℕ) : ℝ)
  | 0, N, a, b, hb_eq, hb, P, _ => by
    have hsum0 : ∑ hs : Fin 0 → nisanHashSeed m,
        (nisanSegMat hb_eq hb P hs -
          ROBP.uniformSegmentMatrix P a b
            (by rw [hb_eq]; exact Nat.le_add_right a _) hb).linftyRowNorm = 0 :=
      Finset.sum_eq_zero fun hs _ ↦ by
        rw [expectSegmentMatrix_depth_zero hb_eq hb P hs, sub_self, linftyRowNorm_zero_matrix]
    simp only [Nat.pow_zero, Nat.sub_self, Nat.cast_zero, zero_mul, zero_div, hsum0, mul_zero,
      le_refl]
  | k + 1, N, a, b, hb_eq, hb, P, hP => by
    let mid := a + 2 ^ k
    have hpow_succ : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hmid_eq : b = mid + 2 ^ k := by omega
    have ham : a ≤ mid := Nat.le_add_right a (2 ^ k)
    have hmb : mid ≤ b := by omega
    have hmid_le : mid ≤ N := le_trans hmb hb
    have hU_split := ROBP.uniformSegmentMatrix_split P ham hmb hb
    let U_L := ROBP.uniformSegmentMatrix P a mid ham hmid_le
    let U_R := ROBP.uniformSegmentMatrix P mid b hmb hb
    have ihL := nisanBlockGen_expect_segment_error_le_aux k N a mid rfl hmid_le P hP
    have ihR := nisanBlockGen_expect_segment_error_le_aux k N mid b hmid_eq hb P hP
    have hcard_snoc : Fintype.card (Fin (k + 1) → nisanHashSeed m) =
        Fintype.card (Fin k → nisanHashSeed m) * Fintype.card (nisanHashSeed m) := by
      simp [pow_succ]
    have hsum_snoc :
        ∑ hs' : Fin (k + 1) → nisanHashSeed m,
            (nisanSegMat hb_eq hb P hs' -
              ROBP.uniformSegmentMatrix P a b
                (by rw [hb_eq]; exact Nat.le_add_right a _) hb).linftyRowNorm =
          ∑ hs : Fin k → nisanHashSeed m, ∑ s : nisanHashSeed m,
            (nisanSegMat hb_eq hb P (Fin.snoc hs s) - U_L * U_R).linftyRowNorm := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (snocSeedEquiv k (nisanHashSeed m)).symm _ _ fun hs' ↦ ?_
      have hsnoc_id : Fin.snoc (fun j : Fin k ↦ hs' j.castSucc) (hs' (Fin.last k)) = hs' :=
        funext fun j ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) j
      simp only [snocSeedEquiv, Equiv.coe_fn_symm_mk, hsnoc_id, hU_split, U_L, U_R]
    have hcardK_ne : (Fintype.card (Fin k → nisanHashSeed m) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    calc
      _ = (Fintype.card (Fin k → nisanHashSeed m) : ℝ)⁻¹ * ∑ hs : Fin k → nisanHashSeed m,
            ((Fintype.card (nisanHashSeed m) : ℝ)⁻¹ * ∑ s : nisanHashSeed m,
              (nisanSegMat hb_eq hb P (Fin.snoc hs s) - U_L * U_R).linftyRowNorm) := by
            rw [hcard_snoc, Nat.cast_mul, mul_inv, hsum_snoc, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (Fintype.card (Fin k → nisanHashSeed m) : ℝ)⁻¹ * ∑ hs : Fin k → nisanHashSeed m,
            ((w : ℝ) ^ 2 / Real.sqrt ((2 ^ m : ℕ) : ℝ) +
              (nisanSegMat rfl hmid_le P hs - U_L).linftyRowNorm +
              (nisanSegMat hmid_eq hb P hs - U_R).linftyRowNorm) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun hs _ ↦
                nisanBlockGen_step_mix_le rfl hmid_eq hb_eq ham hmb hmid_le hb P hP hs)
              (by positivity)
      _ = (w : ℝ) ^ 2 / Real.sqrt ((2 ^ m : ℕ) : ℝ) +
            ((Fintype.card (Fin k → nisanHashSeed m) : ℝ)⁻¹ * ∑ hs : Fin k → nisanHashSeed m,
              (nisanSegMat rfl hmid_le P hs - U_L).linftyRowNorm) +
            ((Fintype.card (Fin k → nisanHashSeed m) : ℝ)⁻¹ * ∑ hs : Fin k → nisanHashSeed m,
              (nisanSegMat hmid_eq hb P hs - U_R).linftyRowNorm) := by
            simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              mul_add, ← mul_assoc, inv_mul_cancel₀ hcardK_ne, one_mul]
      _ ≤ (w : ℝ) ^ 2 / Real.sqrt ((2 ^ m : ℕ) : ℝ) +
            (((2 ^ k - 1 : ℕ) : ℝ) * (w : ℝ) ^ 2) / Real.sqrt ((2 ^ m : ℕ) : ℝ) +
            (((2 ^ k - 1 : ℕ) : ℝ) * (w : ℝ) ^ 2) / Real.sqrt ((2 ^ m : ℕ) : ℝ) := by gcongr
      _ = (((2 ^ (k + 1) - 1 : ℕ) : ℝ) * (w : ℝ) ^ 2) / Real.sqrt ((2 ^ m : ℕ) : ℝ) := by
            have hk1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
            have hnat : (2 ^ (k + 1) - 1 : ℕ) = 1 + (2 ^ k - 1) + (2 ^ k - 1) := by
              rw [Nat.pow_succ]; omega
            rw [hnat]; push_cast; ring

/-- **Inductive aligned-segment mixing bound for `nisanBlockGen`**:
for any `m k N a : ℕ` with `a + 2 ^ k ≤ N` and any length-`N` ROBP `P` over `Fin m → ZMod 2` of
width at most `w`, the expected `linftyRowNorm` error of `nisanBlockGen m k (·, hs)` on segment
`[a, a + 2 ^ k)` over `hs : Fin k → nisanHashSeed m` is at most `(2 ^ k - 1) * w ^ 2 / √(2 ^ m)`. -/
theorem nisanBlockGen_expect_segment_error_le {Z : Type v} {m k N a w : ℕ}
    (ha : a + 2 ^ k ≤ N) (P : ROBP.{0, v, w'} N (Fin m → ZMod 2) Z) (hP : P.width ≤ w) :
    ((Fintype.card (Fin k → nisanHashSeed m) : ℝ)⁻¹) *
        ∑ hs : Fin k → nisanHashSeed m,
          (ROBP.expectSegmentMatrix P a (a + 2 ^ k) (Nat.le_add_right a (2 ^ k)) ha
              (fun x (i : Fin ((a + 2 ^ k) - a)) ↦
                nisanBlockGen m k (x, hs) ⟨i.val, by omega⟩) -
            ROBP.uniformSegmentMatrix P a (a + 2 ^ k)
              (Nat.le_add_right a (2 ^ k)) ha).linftyRowNorm ≤
      (((2 ^ k - 1 : ℕ) : ℝ) * (w : ℝ) ^ 2) / Real.sqrt ((2 ^ m : ℕ) : ℝ) :=
  nisanBlockGen_expect_segment_error_le_aux k N a (a + 2 ^ k) rfl ha P hP

/-- **Full-length `linftyRowNorm` bound for `nisanBlockGen`**:
for any length-`2 ^ k` ROBP `P` over `Fin m → ZMod 2` of width at most `w`,
`‖M_P(nisanBlockGen m k) - U_P‖_∞ ≤ 2 ^ k * w ^ 2 / √(2 ^ m)`. -/
theorem nisanBlockGen_linftyRowNorm_sub_le {Z : Type v} {m k w : ℕ}
    (P : ROBP.{0, v, w'} (2 ^ k) (Fin m → ZMod 2) Z) (hP : P.width ≤ w) :
    (ROBP.genMatrix P (nisanBlockGen m k) - ROBP.uniformMatrix P).linftyRowNorm ≤
      ((2 ^ k : ℕ) : ℝ) * (w : ℝ) ^ 2 / Real.sqrt ((2 ^ m : ℕ) : ℝ) := by
  let D : Matrix (P.V ⟨0, Nat.lt_succ_of_le (Nat.zero_le _)⟩)
      (P.V ⟨2 ^ k, Nat.lt_succ_of_le le_rfl⟩) ℝ :=
    (Fintype.card (Fin k → nisanHashSeed m) : ℝ)⁻¹ •
      ∑ hs : Fin k → nisanHashSeed m,
        (nisanSegMat (Nat.zero_add _).symm le_rfl P hs -
          ROBP.uniformSegmentMatrix P 0 (2 ^ k) (Nat.zero_le (2 ^ k)) le_rfl)
  have hcard_ne : (Fintype.card (Fin k → nisanHashSeed m) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmat_eq : (ROBP.genMatrix P (nisanBlockGen m k) - ROBP.uniformMatrix P :
      Matrix (P.V ⟨0, Nat.lt_succ_of_le (Nat.zero_le _)⟩)
        (P.V ⟨2 ^ k, Nat.lt_succ_of_le le_rfl⟩) ℝ) = D := by
    have hrhs : ∀ (u' : P.V ⟨0, Nat.lt_succ_of_le (Nat.zero_le _)⟩)
        (v' : P.V ⟨2 ^ k, Nat.lt_succ_of_le le_rfl⟩),
        D u' v' = (Fintype.card (Fin k → nisanHashSeed m) : ℝ)⁻¹ * ∑ hs : Fin k → nisanHashSeed m,
          ((Fintype.card (Fin m → ZMod 2) : ℝ)⁻¹ * ∑ x : Fin m → ZMod 2,
              ROBP.segmentMatrix P 0 (2 ^ k) (Nat.zero_le (2 ^ k)) le_rfl
                (fun i ↦ nisanBlockGen m k (x, hs) ⟨i.val, by omega⟩) u' v' -
            (Fintype.card (Fin (2 ^ k - 0) → (Fin m → ZMod 2)) : ℝ)⁻¹ *
              ∑ x : Fin (2 ^ k - 0) → (Fin m → ZMod 2),
                ROBP.segmentMatrix P 0 (2 ^ k) (Nat.zero_le (2 ^ k)) le_rfl x u' v') := by
      intro u' v'
      change ((Fintype.card (Fin k → nisanHashSeed m) : ℝ)⁻¹ • ∑ hs : Fin k → nisanHashSeed m,
        (((Fintype.card (Fin m → ZMod 2) : ℝ)⁻¹ • ∑ x : Fin m → ZMod 2,
            ROBP.segmentMatrix P 0 (2 ^ k) (Nat.zero_le (2 ^ k)) le_rfl
              (fun i ↦ nisanBlockGen m k (x, hs) ⟨i.val, by omega⟩)) -
          ((Fintype.card (Fin (2 ^ k - 0) → (Fin m → ZMod 2)) : ℝ)⁻¹ •
            ∑ x : Fin (2 ^ k - 0) → (Fin m → ZMod 2),
              ROBP.segmentMatrix P 0 (2 ^ k) (Nat.zero_le (2 ^ k)) le_rfl x))) u' v' = _
      simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply, smul_eq_mul]
    ext u v
    have hlhs : (ROBP.genMatrix P (nisanBlockGen m k) - ROBP.uniformMatrix P) u v =
        (Fintype.card (nisanSeed m k) : ℝ)⁻¹ *
            ∑ s : nisanSeed m k, ROBP.wordMatrix P (nisanBlockGen m k s) u v -
          (Fintype.card (Fin (2 ^ k) → (Fin m → ZMod 2)) : ℝ)⁻¹ *
            ∑ x : Fin (2 ^ k) → (Fin m → ZMod 2), ROBP.wordMatrix P x u v := by
      change (((Fintype.card (nisanSeed m k) : ℝ)⁻¹ •
          ∑ s : nisanSeed m k, ROBP.wordMatrix P (nisanBlockGen m k s)) -
        ((Fintype.card (Fin (2 ^ k) → (Fin m → ZMod 2)) : ℝ)⁻¹ •
          ∑ x : Fin (2 ^ k) → (Fin m → ZMod 2), ROBP.wordMatrix P x)) u v = _
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    change (ROBP.genMatrix P (nisanBlockGen m k) - ROBP.uniformMatrix P) u v = D u v
    rw [hlhs, hrhs u v, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_sub, ← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]
    congr 1
    rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type, Finset.sum_comm,
      mul_comm (Fintype.card (Fin m → ZMod 2) : ℝ)⁻¹, mul_assoc, Finset.mul_sum]; rfl
  have hnorm_eq : (ROBP.genMatrix P (nisanBlockGen m k) - ROBP.uniformMatrix P).linftyRowNorm =
      D.linftyRowNorm := congrArg Matrix.linftyRowNorm hmat_eq
  rw [hnorm_eq]; dsimp only [D]
  rw [Matrix.linftyRowNorm_smul, abs_of_nonneg (by positivity)]
  have haux := nisanBlockGen_expect_segment_error_le_aux k (2 ^ k) 0 (2 ^ k)
    (Nat.zero_add _).symm le_rfl P hP
  calc
    _ ≤ (Fintype.card (Fin k → nisanHashSeed m) : ℝ)⁻¹ * ∑ hs : Fin k → nisanHashSeed m,
          (nisanSegMat (Nat.zero_add _).symm le_rfl P hs -
            ROBP.uniformSegmentMatrix P 0 (2 ^ k) (Nat.zero_le (2 ^ k)) le_rfl).linftyRowNorm :=
          mul_le_mul_of_nonneg_left (linftyRowNorm_sum_le _ _) (by positivity)
    _ ≤ (((2 ^ k - 1 : ℕ) : ℝ) * (w : ℝ) ^ 2) / Real.sqrt ((2 ^ m : ℕ) : ℝ) := haux
    _ ≤ ((2 ^ k : ℕ) : ℝ) * (w : ℝ) ^ 2 / Real.sqrt ((2 ^ m : ℕ) : ℝ) := by
          gcongr; exact Nat.cast_le.mpr (Nat.sub_le _ 1)

private lemma card_filter_bitVecModProj_eq (m q : ℕ) [NeZero q] (y : Fin q) :
    (Finset.univ.filter fun x : Fin m → ZMod 2 ↦ bitVecModProj m q x = y).card =
      if y.val < 2 ^ m % q then 2 ^ m / q + 1 else 2 ^ m / q := by
  have hq : 0 < q := NeZero.pos q
  have hcard1 :
      (Finset.univ.filter fun x : Fin m → ZMod 2 ↦ bitVecModProj m q x = y).card =
        (Finset.univ.filter fun t : Fin (2 ^ m) ↦ t.val % q = y.val).card :=
    Finset.card_bij (fun x _ ↦ bitVecToNatEquiv m x)
      (fun _ hx ↦ by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, bitVecModProj,
          bitVecToNatEquiv, Equiv.coe_fn_mk, Fin.ext_iff] using hx)
      (fun _ _ _ _ h ↦ (bitVecToNatEquiv m).injective h)
      (fun t ht ↦ ⟨(bitVecToNatEquiv m).symm t, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, bitVecModProj, Fin.ext_iff] at ht ⊢
        have heq : bitVecToNat ((bitVecToNatEquiv m).symm t) = t.val := by
          simpa [bitVecToNatEquiv] using congrArg Fin.val ((bitVecToNatEquiv m).apply_symm_apply t)
        rw [heq]; exact ht, (bitVecToNatEquiv m).apply_symm_apply t⟩)
  rw [hcard1]
  have hdecomp : 2 ^ m = 2 ^ m / q * q + 2 ^ m % q := (Nat.div_add_mod' (2 ^ m) q).symm
  symm
  rw [← Finset.card_range (if y.val < 2 ^ m % q then 2 ^ m / q + 1 else 2 ^ m / q)]
  refine Finset.card_bij
    (s := Finset.range (if y.val < 2 ^ m % q then 2 ^ m / q + 1 else 2 ^ m / q))
    (t := Finset.univ.filter fun t : Fin (2 ^ m) ↦ t.val % q = y.val)
    (fun j hj ↦ (⟨j * q + y.val, by
      simp only [Finset.mem_range] at hj
      split_ifs at hj with hy
      · have : j ≤ 2 ^ m / q := Nat.lt_succ_iff.mp hj; nlinarith [y.isLt]
      · have h1 : j * q + y.val < (j + 1) * q := by nlinarith [y.isLt]
        have h2 : (j + 1) * q ≤ 2 ^ m / q * q := Nat.mul_le_mul_right q hj; omega⟩ : Fin (2 ^ m)))
    (fun _ _ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt y.isLt])
    (fun _ _ _ _ h ↦ by have hval := congrArg Fin.val h; dsimp only at hval; nlinarith)
    (fun t ht ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      refine ⟨t.val / q, ?_, Fin.ext (by linarith [Nat.div_add_mod' t.val q])⟩
      simp only [Finset.mem_range]
      have ht_decomp : t.val = (t.val / q) * q + t.val % q := (Nat.div_add_mod' t.val q).symm
      have ht_lt : t.val < 2 ^ m := t.isLt
      split_ifs with hy
      · by_contra hge; have : 2 ^ m / q + 1 ≤ t.val / q := Nat.le_of_not_lt hge
        nlinarith [Nat.mod_lt (2 ^ m) hq]
      · by_contra hge; have : 2 ^ m / q ≤ t.val / q := Nat.le_of_not_lt hge
        nlinarith [Nat.mod_lt (2 ^ m) hq])

private lemma card_filter_bitVecModProj_two_pow {m b : ℕ} (hb : b ≤ m) (y : Fin (2 ^ b)) :
    (Finset.univ.filter fun x : Fin m → ZMod 2 ↦ bitVecModProj m (2 ^ b) x = y).card =
      2 ^ (m - b) := by
  have hmod : 2 ^ m % 2 ^ b = 0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hb)
  rw [card_filter_bitVecModProj_eq, hmod]
  simp only [Nat.not_lt_zero, ↓reduceIte]
  have hpow : 2 ^ m = 2 ^ (m - b) * 2 ^ b := by rw [← Nat.pow_add, Nat.sub_add_cancel hb]
  rw [hpow, Nat.mul_div_cancel _ (by positivity)]

private lemma sum_fibers_prod_eq {n : ℕ} {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (φ : X → Y) (g : (Fin n → Y) → ℝ) :
    ∑ x : Fin n → X, g (fun i ↦ φ (x i)) =
      ∑ y : Fin n → Y,
        (∏ i : Fin n, ((Finset.univ.filter fun a : X ↦ φ a = y i).card : ℝ)) * g y := by
  classical
  have hfib : ∀ y : Fin n → Y,
      ((Finset.univ.filter fun x : Fin n → X ↦ (fun i ↦ φ (x i)) = y).card : ℝ) =
        ∏ i : Fin n, ((Finset.univ.filter fun a : X ↦ φ a = y i).card : ℝ) := fun y ↦ by
    let e : {x : Fin n → X // (fun i ↦ φ (x i)) = y} ≃ ∀ i : Fin n, {a : X // φ a = y i} :=
      ⟨fun ⟨x, hx⟩ i ↦ ⟨x i, congrFun hx i⟩,
        fun f ↦ ⟨fun i ↦ (f i).val, funext fun i ↦ (f i).property⟩,
        fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
    have hcard := Fintype.card_congr e
    rw [Fintype.card_subtype, Fintype.card_pi] at hcard
    rw [hcard, Nat.cast_prod]
    exact Finset.prod_congr rfl fun _ _ ↦ by rw [Fintype.card_subtype]
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin n → X)) (fun x i ↦ φ (x i))]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_congr rfl (fun _ hx ↦ by rw [(Finset.mem_filter.mp hx).right]), Finset.sum_const,
    nsmul_eq_mul, hfib y]

private lemma sum_pad_prefix_eq {n N : ℕ} (hn : n ≤ N) {X : Type*} [Fintype X]
    (g : (Fin n → X) → ℝ) :
    ∑ x : Fin N → X, g (fun i : Fin n ↦ x ⟨i.val, lt_of_lt_of_le i.isLt hn⟩) =
      ((Fintype.card X : ℝ) ^ (N - n)) * ∑ y : Fin n → X, g y := by
  let e : (Fin N → X) ≃ (Fin n → X) × (Fin (N - n) → X) :=
    ⟨fun x ↦ (fun i ↦ x ⟨i.val, lt_of_lt_of_le i.isLt hn⟩, fun i ↦ x ⟨n + i.val, by omega⟩),
      fun p i ↦ if hi : i.val < n then p.fst ⟨i.val, hi⟩ else p.snd ⟨i.val - n, by omega⟩,
      fun x ↦ funext fun i ↦ by
        by_cases hi : i.val < n
        · simp [hi]
        · simp only [hi, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega),
      fun p ↦ Prod.ext (funext fun i ↦ by dsimp only; simp [i.isLt])
        (funext fun i ↦ by dsimp only; have : ¬ (n + i.val < n) := (by omega); simp [this])⟩
  rw [Fintype.sum_equiv e (fun x ↦ g (fun i ↦ x ⟨i.val, lt_of_lt_of_le i.isLt hn⟩))
    (fun p ↦ g p.fst) (fun _ ↦ rfl), Fintype.sum_prod_type, Finset.sum_comm]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; simp

/-- **Nisan's PRG theorem for power-of-two alphabets `Fin (2 ^ b)`**:
for any `b ≤ m` and `n w : ℕ`, `nisanGen m n (bitVecModProj m (2 ^ b))` is an `ε`-PRG for
length-`n`, width-`w` Boolean ROBPs over `Fin (2 ^ b)` with
`ε = 2 ^ Nat.clog 2 (max n 1) * w ^ 2 / √(2 ^ m)`. -/
theorem nisanGen_fools_two_pow {m b n w : ℕ} (hb : b ≤ m) :
    IsROBPPseudorandomGenerator (nisanGen m n (bitVecModProj m (2 ^ b))) w
      (((2 ^ Nat.clog 2 (max n 1) : ℕ) : ℝ) * (w : ℝ) ^ 2 / Real.sqrt ((2 ^ m : ℕ) : ℝ)) := by
  intro P hP
  rw [ROBP.fools_def]
  set k := Nat.clog 2 (max n 1)
  have hk_le : n ≤ 2 ^ k := le_trans (le_max_left n 1) (Nat.le_pow_clog (by decide) _)
  set proj := bitVecModProj m (2 ^ b)
  set P_pull := (P.padLength hk_le).comap proj
  have hP_pull_w : P_pull.width ≤ w :=
    le_trans ((P.padLength hk_le).comap_width_le proj) (le_trans (P.padLength_width_le hk_le) hP)
  have hrun_gen : ∀ z : nisanSeed m k,
      P.run (nisanGen m n proj z) = P_pull.run (nisanBlockGen m k z) := fun z ↦ by
    simp only [P_pull, ROBP.comap_run, ROBP.padLength_run]; rfl
  have hcardX : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by simp [ZMod.card]
  have hunif_eq :
      (Fintype.card (Fin (2 ^ k) → (Fin m → ZMod 2)) : ℝ)⁻¹ *
          ∑ x : Fin (2 ^ k) → (Fin m → ZMod 2), (if P_pull.run x then (1 : ℝ) else 0) =
        (Fintype.card (Fin n → Fin (2 ^ b)) : ℝ)⁻¹ *
          ∑ y : Fin n → Fin (2 ^ b), (if P.run y then (1 : ℝ) else 0) := by
    have hrun_pull : ∀ x : Fin (2 ^ k) → (Fin m → ZMod 2),
        P_pull.run x = P.run (fun i : Fin n ↦ proj (x ⟨i.val, lt_of_lt_of_le i.isLt hk_le⟩)) :=
      fun x ↦ by simp [P_pull, ROBP.comap_run, ROBP.padLength_run]
    have hsum1 : ∑ x : Fin (2 ^ k) → (Fin m → ZMod 2), (if P_pull.run x then (1 : ℝ) else 0) =
        ((2 ^ m : ℝ) ^ (2 ^ k - n)) * (((2 ^ (m - b) : ℝ) ^ n) *
          ∑ y : Fin n → Fin (2 ^ b), (if P.run y then (1 : ℝ) else 0)) := by
      simp_rw [hrun_pull]
      rw [sum_pad_prefix_eq hk_le (X := Fin m → ZMod 2)
        (fun x ↦ if P.run (fun i ↦ proj (x i)) then (1 : ℝ) else 0),
        sum_fibers_prod_eq proj (fun y ↦ if P.run y then (1 : ℝ) else 0), hcardX]
      have hfib_const : ∀ y : Fin n → Fin (2 ^ b),
          (∏ i : Fin n, ((Finset.univ.filter fun a : Fin m → ZMod 2 ↦ proj a = y i).card : ℝ)) =
            (2 ^ (m - b) : ℝ) ^ n := fun y ↦ by
        simp only [proj, card_filter_bitVecModProj_two_pow hb, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]; push_cast; rfl
      simp_rw [hfib_const, ← Finset.mul_sum]; push_cast; rfl
    have hcard_dom : (Fintype.card (Fin (2 ^ k) → (Fin m → ZMod 2)) : ℝ) =
        ((2 ^ m : ℝ) ^ (2 ^ k - n)) * ((2 ^ (m - b) : ℝ) ^ n) *
          (Fintype.card (Fin n → Fin (2 ^ b)) : ℝ) := by
      simp only [Fintype.card_fun, hcardX, Fintype.card_fin]; push_cast
      have hpow_k : ((2 : ℝ) ^ m) ^ (2 ^ k) = ((2 : ℝ) ^ m) ^ (2 ^ k - n) * ((2 : ℝ) ^ m) ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hk_le]
      have hpow_m : ((2 : ℝ) ^ m) ^ n = ((2 : ℝ) ^ (m - b)) ^ n * ((2 : ℝ) ^ b) ^ n := by
        rw [← mul_pow, ← pow_add, Nat.sub_add_cancel hb]
      rw [hpow_k, hpow_m, mul_assoc]
    rw [hsum1, hcard_dom]
    have : ((2 ^ m : ℝ) ^ (2 ^ k - n)) ≠ 0 := by positivity
    have : ((2 ^ (m - b) : ℝ) ^ n) ≠ 0 := by positivity
    have : (Fintype.card (Fin n → Fin (2 ^ b)) : ℝ) ≠ 0 := by positivity
    field_simp
  simp_rw [hrun_gen]
  rw [← hunif_eq]
  exact (ROBP.abs_acceptProb_sub_le_linftyRowNorm P_pull (nisanBlockGen m k)).trans
    (nisanBlockGen_linftyRowNorm_sub_le P_pull hP_pull_w)

/-- **Nisan's PRG theorem for Boolean ROBPs**:
for any `1 ≤ m` and `n w : ℕ`, `nisanGen m n (fun x ↦ decide (bitVecModProj m 2 x = 1))`
is an `ε`-PRG for length-`n`, width-`w` Boolean ROBPs over `Bool` with
`ε = 2 ^ Nat.clog 2 (max n 1) * w ^ 2 / √(2 ^ m)`. -/
theorem nisanGen_fools_bool {m n w : ℕ} (hm : 1 ≤ m) :
    IsROBPPseudorandomGenerator
      (nisanGen m n (fun x : Fin m → ZMod 2 ↦ decide (bitVecModProj m 2 x = 1))) w
      (((2 ^ Nat.clog 2 (max n 1) : ℕ) : ℝ) * (w : ℝ) ^ 2 / Real.sqrt ((2 ^ m : ℕ) : ℝ)) := by
  intro P hP
  rw [ROBP.fools_def]
  let e : Fin (2 ^ 1) ≃ Bool :=
    ⟨fun a ↦ decide (a = 1), fun b ↦ if b then 1 else 0,
      fun a ↦ by fin_cases a <;> decide, fun b ↦ by cases b <;> decide⟩
  let P' := (P.comap e).reindex
  have hP'w : P'.width ≤ w := by rw [ROBP.reindex_width]; exact (P.comap_width_le e).trans hP
  have hfools := nisanGen_fools_two_pow (m := m) (b := 1) (n := n) (w := w) hm P' hP'w
  rw [ROBP.fools_def] at hfools
  have hrun_eq : ∀ y : Fin n → Fin (2 ^ 1), P'.run y = P.run (e ∘ y) := fun y ↦ by
    simp [P', ROBP.reindex_run, ROBP.comap_run]
  have hgen_eq : ∀ z, P'.run (nisanGen m n (bitVecModProj m (2 ^ 1)) z) =
      P.run (nisanGen m n (fun x ↦ decide (bitVecModProj m 2 x = 1)) z) := fun z ↦ by
    rw [hrun_eq]; congr 1
  have hsum_unif : ∑ y : Fin n → Fin (2 ^ 1), (if P'.run y then (1 : ℝ) else 0) =
      ∑ x : Fin n → Bool, (if P.run x then (1 : ℝ) else 0) :=
    Fintype.sum_equiv (Equiv.piCongrRight fun _ ↦ e) _ _ fun y ↦ by rw [hrun_eq y]; rfl
  have hcard_unif : Fintype.card (Fin n → Fin (2 ^ 1)) = Fintype.card (Fin n → Bool) := by simp
  simpa only [hgen_eq, hsum_unif, hcard_unif] using hfools

private lemma chainMatProd_sum_smul {Alph : Type*} [Fintype Alph] :
    ∀ {k : ℕ} {V : Fin (k + 1) → Type*} [∀ t : Fin (k + 1), Fintype (V t)]
      (w : Fin k → Alph → ℝ) (M : ∀ i : Fin k, Alph → Matrix (V i.castSucc) (V i.succ) ℝ),
      chainMatProd (fun i ↦ ∑ a : Alph, w i a • M i a) =
        ∑ y : Fin k → Alph, (∏ i : Fin k, w i (y i)) • chainMatProd (fun i ↦ M i (y i))
  | 0, V, _, w, M => by
    classical
    simp only [chainMatProd_zero]
    symm
    have huniq := Fintype.sum_unique (fun y : Fin 0 → Alph ↦
      (∏ i : Fin 0, w i (y i)) • (1 : Matrix (V 0) (V 0) ℝ))
    rw [huniq]
    simp [Finset.univ_eq_empty]
  | k + 1, V, _, w, M => by
    have ih := chainMatProd_sum_smul (k := k) (V := fun t ↦ V t.castSucc)
      (fun i ↦ w i.castSucc) (fun i ↦ M i.castSucc)
    have hL :
        chainMatProd (k := k) (V := fun t ↦ V t.castSucc)
            (fun i ↦ ∑ a : Alph, w i.castSucc a • M i.castSucc a) *
          (∑ a : Alph, w (Fin.last k) a • M (Fin.last k) a) =
        ∑ p : (Fin k → Alph) × Alph,
          ((∏ i : Fin k, w i.castSucc (p.fst i)) * w (Fin.last k) p.snd) •
            (chainMatProd (k := k) (V := fun t ↦ V t.castSucc) (fun i ↦ M i.castSucc (p.fst i)) *
              M (Fin.last k) p.snd) := by
      rw [ih, Matrix.sum_mul, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [chainMatProd_succ]
    refine hL.trans ?_
    refine Fintype.sum_equiv (snocSeedEquiv k Alph) _ _ fun ⟨y, a⟩ ↦ ?_
    rw [chainMatProd_succ, Fin.prod_univ_castSucc]
    simp only [snocSeedEquiv, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last]
    rfl

private lemma chainMatProd_stepMatrix_mulVec {Alph : Type u} {Z : Type v} {n : ℕ}
    (P : ROBP.{u, v, w'} n Alph Z) :
    ∀ (t : ℕ) (ht : t ≤ n) (y : Fin t → Alph)
      (φ : P.V ⟨t, Nat.lt_succ_of_le ht⟩ → ℝ),
      (chainMatProd (k := t) (V := fun s : Fin (t + 1) ↦ P.V ⟨s.val, by omega⟩)
          (fun i : Fin t ↦ P.stepMatrix ⟨i.val, by omega⟩ (y i)) *ᵥ φ) P.start =
        φ (P.evalPrefix ⟨t, Nat.lt_succ_of_le ht⟩ y)
  | 0, ht, y, φ => by
    classical
    simp only [chainMatProd_zero, Matrix.one_mulVec]
    exact congrArg φ (P.evalPrefix_zero y).symm
  | t + 1, ht, y, φ => by
    let V' : Fin (t + 2) → Type w' := fun s ↦ P.V ⟨s.val, by omega⟩
    let M : ∀ i : Fin (t + 1), Matrix (V' i.castSucc) (V' i.succ) ℝ :=
      fun i ↦ P.stepMatrix ⟨i.val, by omega⟩ (y i)
    let A : Matrix (V' (Fin.castSucc 0)) (V' (Fin.last t).castSucc) ℝ :=
      chainMatProd (k := t) (V := fun s ↦ V' s.castSucc) (fun i ↦ M i.castSucc)
    let B : Matrix (V' (Fin.last t).castSucc) (V' (Fin.last t).succ) ℝ := M (Fin.last t)
    have ih := chainMatProd_stepMatrix_mulVec P t (Nat.le_of_succ_le ht) (fun i ↦ y i.castSucc)
      (B *ᵥ φ)
    have hstep : ((A * B) *ᵥ φ) P.start = (A *ᵥ (B *ᵥ φ)) P.start :=
      congrFun (Matrix.mulVec_mulVec φ A B).symm P.start
    exact hstep.trans (ih.trans ((ROBP.stepMatrix_mulVec P ⟨t, ht⟩ (y (Fin.last t)) φ _).trans
      (congrArg φ (ROBP.evalPrefix_step_right P ht y).symm)))

private lemma chainMatProd_stepMatrix_mulVec_full {Alph : Type u} {Z : Type v} {n : ℕ}
    (P : ROBP.{u, v, w'} n Alph Z) (y : Fin n → Alph) (φ : P.V (Fin.last n) → ℝ) :
    (chainMatProd (fun i : Fin n ↦ P.stepMatrix i (y i)) *ᵥ φ) P.start = φ (P.eval y) := by
  rw [ROBP.eval_eq_evalPrefix_last]
  exact chainMatProd_stepMatrix_mulVec P n le_rfl y φ

private lemma tv_dist_bitVecModProj_le (m q : ℕ) [NeZero q] :
    ∑ y : Fin q,
        |((Finset.univ.filter fun x : Fin m → ZMod 2 ↦ bitVecModProj m q x = y).card : ℝ) /
            ((2 ^ m : ℕ) : ℝ) -
          (q : ℝ)⁻¹| ≤
      (q : ℝ) / ((2 ^ m : ℕ) : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hm_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  set r := 2 ^ m % q
  set d := 2 ^ m / q
  have hdecomp : ((2 ^ m : ℕ) : ℝ) = (d : ℝ) * (q : ℝ) + (r : ℝ) := by
    exact_mod_cast (Nat.div_add_mod' (2 ^ m) q).symm
  have hr_lt : r < q := Nat.mod_lt _ (NeZero.pos q)
  have hterm : ∀ y : Fin q,
      |((Finset.univ.filter fun x : Fin m → ZMod 2 ↦ bitVecModProj m q x = y).card : ℝ) /
          ((2 ^ m : ℕ) : ℝ) -
        (q : ℝ)⁻¹| =
      if y.val < r then ((q : ℝ) - (r : ℝ)) / ((q : ℝ) * ((2 ^ m : ℕ) : ℝ))
      else (r : ℝ) / ((q : ℝ) * ((2 ^ m : ℕ) : ℝ)) := by
    intro y
    rw [card_filter_bitVecModProj_eq]
    split_ifs with hy
    · have hpos : 0 ≤ ((q : ℝ) - (r : ℝ)) / ((q : ℝ) * ((2 ^ m : ℕ) : ℝ)) := by
        have : (r : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hr_lt.le
        positivity
      have heq : (((d + 1 : ℕ) : ℝ)) / ((2 ^ m : ℕ) : ℝ) - (q : ℝ)⁻¹ =
          ((q : ℝ) - (r : ℝ)) / ((q : ℝ) * ((2 ^ m : ℕ) : ℝ)) := by
        rw [Nat.cast_add, Nat.cast_one]; field_simp; nlinarith [hdecomp]
      rw [heq, abs_of_nonneg hpos]
    · have hpos : 0 ≤ (r : ℝ) / ((q : ℝ) * ((2 ^ m : ℕ) : ℝ)) := by positivity
      have heq : (d : ℝ) / ((2 ^ m : ℕ) : ℝ) - (q : ℝ)⁻¹ =
          -((r : ℝ) / ((q : ℝ) * ((2 ^ m : ℕ) : ℝ))) := by
        field_simp; nlinarith [hdecomp]
      rw [heq, abs_neg, abs_of_nonneg hpos]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hcard1 : (Finset.univ.filter fun y : Fin q ↦ y.val < r).card = r := by
    have hbij : (Finset.univ.filter fun y : Fin q ↦ y.val < r).card =
        (Finset.univ : Finset (Fin r)).card :=
      Finset.card_bij (fun y hy ↦ (⟨y.val, (Finset.mem_filter.mp hy).right⟩ : Fin r))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))
        (fun z _ ↦ ⟨⟨z.val, lt_of_lt_of_le z.isLt hr_lt.le⟩, by simp [z.isLt], Fin.ext rfl⟩)
    simpa using hbij
  have hcard2 : (Finset.univ.filter fun y : Fin q ↦ ¬ y.val < r).card = q - r := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q)))
      (p := fun y : Fin q ↦ y.val < r)
    rw [Finset.card_univ, Fintype.card_fin, hcard1] at hsum; omega
  rw [hcard1, hcard2]
  have hbound : (r : ℝ) * (((q : ℝ) - (r : ℝ)) / ((q : ℝ) * ((2 ^ m : ℕ) : ℝ))) +
      ((q - r : ℕ) : ℝ) * ((r : ℝ) / ((q : ℝ) * ((2 ^ m : ℕ) : ℝ))) =
      2 * (r : ℝ) * ((q : ℝ) - (r : ℝ)) / ((q : ℝ) * ((2 ^ m : ℕ) : ℝ)) := by
    rw [Nat.cast_sub hr_lt.le]; ring
  rw [hbound, div_le_div_iff₀ (by positivity) hm_pos]
  have hquad : 2 * (r : ℝ) * ((q : ℝ) - (r : ℝ)) ≤ (q : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((q : ℝ) - 2 * (r : ℝ))]
  calc
    2 * (r : ℝ) * ((q : ℝ) - (r : ℝ)) * ((2 ^ m : ℕ) : ℝ)
        ≤ (q : ℝ) ^ 2 * ((2 ^ m : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hquad hm_pos.le
    _ = (q : ℝ) * ((q : ℝ) * ((2 ^ m : ℕ) : ℝ)) := by ring

private lemma inv_mul_cancel_factor {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b)⁻¹ * (a * (c * d)) = (c / b) * d := by
  field_simp

private lemma sum_prod_weight_eq_chainMatProd {n q : ℕ} (P : ROBP.{0, 0, 0} n (Fin q) Bool)
    (μ : Fin q → ℝ) :
    ∑ y : Fin n → Fin q, (∏ i : Fin n, μ (y i)) * (if P.run y then (1 : ℝ) else 0) =
      (chainMatProd (fun i : Fin n ↦ ∑ a : Fin q, μ a • P.stepMatrix i a) *ᵥ
        ((fun b : Bool ↦ if b then (1 : ℝ) else 0) ∘ P.output)) P.start := by
  rw [chainMatProd_sum_smul]
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  congr 1; rw [ROBP.run_eq]
  exact (chainMatProd_stepMatrix_mulVec_full P y
    ((fun b : Bool ↦ if b then (1 : ℝ) else 0) ∘ P.output)).symm

private lemma sum_pullback_expect_eq_chainMatProd {m n k q : ℕ} [NeZero q]
    (hk_le : n ≤ 2 ^ k) (P : ROBP.{0, 0, 0} n (Fin q) Bool) :
    (Fintype.card (Fin (2 ^ k) → (Fin m → ZMod 2)) : ℝ)⁻¹ *
        ∑ x : Fin (2 ^ k) → (Fin m → ZMod 2),
          (if ((P.padLength hk_le).comap (bitVecModProj m q)).run x then (1 : ℝ) else 0) =
      (chainMatProd (fun i : Fin n ↦ ∑ a : Fin q,
          (((Finset.univ.filter fun x : Fin m → ZMod 2 ↦ bitVecModProj m q x = a).card : ℝ) /
            ((2 ^ m : ℕ) : ℝ)) • P.stepMatrix i a) *ᵥ
        ((fun b : Bool ↦ if b then (1 : ℝ) else 0) ∘ P.output)) P.start := by
  set proj := bitVecModProj m q
  set ind : Bool → ℝ := fun b ↦ if b then 1 else 0
  set μ_proj : Fin q → ℝ := fun a ↦
    ((Finset.univ.filter fun x : Fin m → ZMod 2 ↦ proj x = a).card : ℝ) / ((2 ^ m : ℕ) : ℝ)
  have hcardX : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by simp [ZMod.card]
  have hrun_pull : ∀ x : Fin (2 ^ k) → (Fin m → ZMod 2),
      ((P.padLength hk_le).comap proj).run x =
        P.run (fun i : Fin n ↦ proj (x ⟨i.val, lt_of_lt_of_le i.isLt hk_le⟩)) :=
    fun x ↦ by simp [ROBP.comap_run, ROBP.padLength_run]
  rw [← sum_prod_weight_eq_chainMatProd P μ_proj]
  change (Fintype.card (Fin (2 ^ k) → (Fin m → ZMod 2)) : ℝ)⁻¹ *
      ∑ x : Fin (2 ^ k) → (Fin m → ZMod 2), ind (((P.padLength hk_le).comap proj).run x) = _
  simp_rw [hrun_pull]
  rw [sum_pad_prefix_eq hk_le (X := Fin m → ZMod 2) (fun x ↦ ind (P.run (fun i ↦ proj (x i)))),
    sum_fibers_prod_eq proj (fun y ↦ ind (P.run y)), Fintype.card_fun, hcardX, Fintype.card_fin,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hdiv : (∏ i : Fin n, μ_proj (y i)) =
      (∏ i : Fin n, ((Finset.univ.filter fun a ↦ proj a = y i).card : ℝ)) / ((2 ^ m : ℝ) ^ n) := by
    simp only [μ_proj, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]; push_cast; rfl
  have hpow : (((2 ^ m : ℕ) ^ 2 ^ k : ℕ) : ℝ) =
      ((2 ^ m : ℝ) ^ (2 ^ k - n)) * ((2 ^ m : ℝ) ^ n) := by
    push_cast; rw [← pow_add, Nat.sub_add_cancel hk_le]
  rw [hdiv, hpow]; push_cast
  exact inv_mul_cancel_factor (by positivity) (by positivity)

/-- **Nisan's PRG theorem for arbitrary finite alphabet `Fin q`**:
for any `n w q : ℕ` (`[NeZero q]`) and `ε > 0`, taking `m := nisanBitParam n w q ε`,
`nisanGen m n (bitVecModProj m q)` is an `ε`-PRG for length-`n`, width-`w` Boolean ROBPs over
`Fin q`. -/
theorem nisanGen_fools_fin (n w q : ℕ) [NeZero q] {ε : ℝ} (hε : 0 < ε) :
    IsROBPPseudorandomGenerator
      (nisanGen (nisanBitParam n w q ε) n (bitVecModProj (nisanBitParam n w q ε) q)) w ε := by
  intro P hP
  rw [ROBP.fools_def]
  set m := nisanBitParam n w q ε
  set k := Nat.clog 2 (max n 1)
  have hk_le : n ≤ 2 ^ k := le_trans (le_max_left n 1) (Nat.le_pow_clog (by decide) _)
  set proj := bitVecModProj m q
  set P_pull := (P.padLength hk_le).comap proj
  have hP_pull_w : P_pull.width ≤ w :=
    le_trans ((P.padLength hk_le).comap_width_le proj) (le_trans (P.padLength_width_le hk_le) hP)
  have hrun_gen : ∀ z : nisanSeed m k,
      P.run (nisanGen m n proj z) = P_pull.run (nisanBlockGen m k z) := fun z ↦ by
    simp only [P_pull, ROBP.comap_run, ROBP.padLength_run]; rfl
  let ind : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hind_norm : ‖ind ∘ P.output‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun v ↦ by dsimp [ind]; split_ifs <;> norm_num
  set p₁ : ℝ := (Fintype.card (nisanSeed m k) : ℝ)⁻¹ *
    ∑ s : nisanSeed m k, (if P_pull.run (nisanBlockGen m k s) then (1 : ℝ) else 0)
  set p₂ : ℝ := (Fintype.card (Fin (2 ^ k) → (Fin m → ZMod 2)) : ℝ)⁻¹ *
    ∑ x : Fin (2 ^ k) → (Fin m → ZMod 2), (if P_pull.run x then (1 : ℝ) else 0)
  set p₃ : ℝ := (Fintype.card (Fin n → Fin q) : ℝ)⁻¹ *
    ∑ y : Fin n → Fin q, (if P.run y then (1 : ℝ) else 0)
  have hp12 : |p₁ - p₂| ≤ ε / 2 :=
    (ROBP.abs_acceptProb_sub_le_linftyRowNorm P_pull (nisanBlockGen m k)).trans
      ((nisanBlockGen_linftyRowNorm_sub_le P_pull hP_pull_w).trans (nisanBitParam_gen_err_le hε))
  let μ_proj : Fin q → ℝ := fun a ↦
    ((Finset.univ.filter fun x : Fin m → ZMod 2 ↦ proj x = a).card : ℝ) / ((2 ^ m : ℕ) : ℝ)
  let μ_unif : Fin q → ℝ := fun _ ↦ (q : ℝ)⁻¹
  have hμ_proj_sum : ∑ a : Fin q, μ_proj a = 1 := by
    simp only [μ_proj, ← Finset.sum_div, ← Nat.cast_sum, sum_card_filter_eq_card proj]
    rw [show Fintype.card (Fin m → ZMod 2) = 2 ^ m by simp [ZMod.card], div_self (by positivity)]
  have hμ_unif_sum : ∑ a : Fin q, μ_unif a = 1 := by
    have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    simp [μ_unif, mul_inv_cancel₀ hq]
  have hp2_eq : p₂ = (chainMatProd (fun i : Fin n ↦ ∑ a : Fin q, μ_proj a • P.stepMatrix i a) *ᵥ
      (ind ∘ P.output)) P.start := sum_pullback_expect_eq_chainMatProd (m := m) hk_le P
  have hp3_eq : p₃ = (chainMatProd (fun i : Fin n ↦ ∑ a : Fin q, μ_unif a • P.stepMatrix i a) *ᵥ
      (ind ∘ P.output)) P.start := by
    rw [← sum_prod_weight_eq_chainMatProd P μ_unif]
    simp only [p₃, μ_unif, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; rw [inv_pow]
  have hp23 : |p₂ - p₃| ≤ ε / 2 := by
    let A : ∀ i : Fin n, Matrix (P.V i.castSucc) (P.V i.succ) ℝ :=
      fun i ↦ ∑ a : Fin q, μ_proj a • P.stepMatrix i a
    let B : ∀ i : Fin n, Matrix (P.V i.castSucc) (P.V i.succ) ℝ :=
      fun i ↦ ∑ a : Fin q, μ_unif a • P.stepMatrix i a
    have hA_stoch : ∀ i, (A i).IsRectRowStochastic := fun i ↦
      isRectRowStochastic_finset_sum_smul Finset.univ μ_proj _ (fun _ _ ↦ by positivity)
        hμ_proj_sum (fun a _ ↦ P.isRectRowStochastic_stepMatrix i a)
    have hB_stoch : ∀ i, (B i).IsRectRowStochastic := fun i ↦
      isRectRowStochastic_finset_sum_smul Finset.univ μ_unif _ (fun _ _ ↦ by positivity)
        hμ_unif_sum (fun a _ ↦ P.isRectRowStochastic_stepMatrix i a)
    have hlayer : ∀ i : Fin n, (A i - B i).linftyRowNorm ≤ (q : ℝ) / ((2 ^ m : ℕ) : ℝ) := fun i ↦ by
      rw [show A i - B i = ∑ a : Fin q, (μ_proj a - μ_unif a) • P.stepMatrix i a by
        simp only [A, B, ← Finset.sum_sub_distrib, sub_smul]]
      calc
        _ ≤ ∑ a : Fin q, ((μ_proj a - μ_unif a) • P.stepMatrix i a).linftyRowNorm :=
              linftyRowNorm_sum_le _ _
        _ ≤ ∑ a : Fin q, |μ_proj a - μ_unif a| := Finset.sum_le_sum fun a _ ↦ by
              rw [Matrix.linftyRowNorm_smul]
              exact (mul_le_mul_of_nonneg_left
                (isRectRowStochastic_linftyRowNorm_le_one (P.isRectRowStochastic_stepMatrix i a))
                (abs_nonneg _)).trans_eq (mul_one _)
        _ ≤ (q : ℝ) / ((2 ^ m : ℕ) : ℝ) := tv_dist_bitVecModProj_le m q
    have hnorm_bnd : |p₂ - p₃| ≤ (chainMatProd A - chainMatProd B).linftyRowNorm := by
      rw [hp2_eq, hp3_eq, ← Pi.sub_apply, ← Matrix.sub_mulVec]
      have hpi := norm_le_pi_norm ((chainMatProd A - chainMatProd B) *ᵥ (ind ∘ P.output)) P.start
      rw [Real.norm_eq_abs] at hpi
      exact hpi.trans ((Matrix.linftyRowNorm_mulVec_le _ _).trans
        ((mul_le_mul_of_nonneg_left hind_norm (Matrix.linftyRowNorm_nonneg _)).trans_eq
          (mul_one _)))
    calc
      |p₂ - p₃| ≤ ∑ i : Fin n, (A i - B i).linftyRowNorm :=
            hnorm_bnd.trans (linftyRowNorm_chainMatProd_sub_le A B hA_stoch hB_stoch)
      _ ≤ ∑ _i : Fin n, (q : ℝ) / ((2 ^ m : ℕ) : ℝ) := Finset.sum_le_sum fun i _ ↦ hlayer i
      _ = (n : ℝ) * (q : ℝ) / ((2 ^ m : ℕ) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]
      _ ≤ ε / 2 := nisanBitParam_mod_err_le hε
  simp_rw [hrun_gen]
  exact ((show p₁ - p₃ = (p₁ - p₂) + (p₂ - p₃) by ring) ▸ abs_add_le _ _).trans
    ((add_le_add hp12 hp23).trans_eq (add_halves ε))

/-- **Explicit `O(log n * log(n q w / ε))` seed-length bound**:
for `n, w, q ≥ 1` and `ε > 0`, `nisanSeedBits (nisanBitParam n w q ε) (Nat.clog 2 (max n 1))`
is bounded above by `24 * (Real.logb 2 n + 1) * (Real.logb 2 (n * q * w / min ε 1) + 1)`. -/
theorem nisanSeedBits_le_log_mul_log {n w q : ℕ} (hn : 1 ≤ n) (hw : 1 ≤ w) (hq : 1 ≤ q)
    {ε : ℝ} (hε : 0 < ε) :
    (nisanSeedBits (nisanBitParam n w q ε) (Nat.clog 2 (max n 1)) : ℝ) ≤
      24 * (Real.logb 2 (n : ℝ) + 1) *
        (Real.logb 2 ((n : ℝ) * (q : ℝ) * (w : ℝ) / min ε 1) + 1) := by
  set k := Nat.clog 2 (max n 1)
  set m := nisanBitParam n w q ε
  have hk_eq : k = Nat.clog 2 n := by simp [k, Nat.max_eq_left hn]
  have hk_le : (k : ℝ) ≤ Real.logb 2 (n : ℝ) + 1 := hk_eq ▸ nat_clog_two_le_logb_add_one hn
  have h2k_le : (2 ^ k : ℝ) ≤ 2 * (n : ℝ) := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp [hk_eq]
    · have hk_pos : 1 ≤ k := by
        rw [hk_eq]; by_contra hlt
        have hle := Nat.le_pow_clog (b := 2) (by decide) n
        have hc : Nat.clog 2 n = 0 := by omega
        rw [hc, pow_zero] at hle; omega
      have hlt : 2 ^ (k - 1) < n := by
        by_contra hle; push Not at hle
        have := (Nat.clog_le_iff_le_pow (b := 2) (by decide)).mpr hle; omega
      have hltR : (2 ^ (k - 1) : ℝ) < (n : ℝ) := by exact_mod_cast hlt
      have hk_pow : (2 ^ k : ℝ) = 2 * (2 ^ (k - 1) : ℝ) := by
        have : k = (k - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      rw [hk_pow]; linarith
  set ε₀ := min ε 1
  have hε₀_pos : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀_le : ε₀ ≤ ε := min_le_left ε 1
  set X : ℝ := (n : ℝ) * (q : ℝ) * (w : ℝ) / ε₀
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hq_ge : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hw_ge : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hinv_ge : (1 : ℝ) ≤ ε₀⁻¹ := (one_le_inv₀ hε₀_pos).mpr (min_le_right ε 1)
  have hX_ge : 1 ≤ X := by
    have : (1 : ℝ) ≤ (n : ℝ) * (q : ℝ) := by nlinarith
    have : (1 : ℝ) ≤ (n : ℝ) * (q : ℝ) * (w : ℝ) := by nlinarith
    dsimp [X]; rw [div_eq_mul_inv]; nlinarith
  have hterm1 : 4 * ((2 : ℝ) ^ (2 * k)) * (w : ℝ) ^ 4 / ε ^ 2 ≤ 16 * X ^ 4 := by
    rw [show (2 : ℝ) ^ (2 * k) = ((2 ^ k : ℝ)) ^ 2 by rw [mul_comm 2 k, pow_mul]]
    have h1 : 4 * ((2 ^ k : ℝ)) ^ 2 * (w : ℝ) ^ 4 / ε ^ 2 ≤
        4 * (2 * (n : ℝ)) ^ 2 * (w : ℝ) ^ 4 / ε₀ ^ 2 := by gcongr
    have h4 : 4 * (2 * (n : ℝ)) ^ 2 * (w : ℝ) ^ 4 / ε₀ ^ 2 =
        16 * ((n : ℝ) ^ 2 * (w : ℝ) ^ 4 / ε₀ ^ 2) := by ring
    have h5 : (n : ℝ) ^ 2 * (w : ℝ) ^ 4 / ε₀ ^ 2 ≤ X ^ 4 := by
      have hX4 : X ^ 4 = ((n : ℝ) ^ 2 * (w : ℝ) ^ 4 / ε₀ ^ 2) *
          ((q : ℝ) ^ 4 * ((n : ℝ) ^ 2 * (ε₀⁻¹) ^ 2)) := by dsimp [X]; field_simp
      rw [hX4]
      have h1' : 1 ≤ (q : ℝ) ^ 4 := one_le_pow₀ hq_ge
      have h2' : 1 ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn_ge
      have h3' : 1 ≤ (ε₀⁻¹) ^ 2 := one_le_pow₀ hinv_ge
      have h4' : 1 ≤ (n : ℝ) ^ 2 * (ε₀⁻¹) ^ 2 := by nlinarith
      exact le_mul_of_one_le_right (by positivity) (by nlinarith)
    linarith
  have hterm2 : 2 * (n : ℝ) * (q : ℝ) / ε ≤ 16 * X ^ 4 := by
    have h1 : 2 * (n : ℝ) * (q : ℝ) / ε ≤ 2 * (n : ℝ) * (q : ℝ) / ε₀ := by gcongr
    have h2 : 2 * (n : ℝ) * (q : ℝ) / ε₀ ≤ 2 * X := by
      have : 2 * X = (2 * (n : ℝ) * (q : ℝ) / ε₀) * (w : ℝ) := by dsimp [X]; ring
      rw [this]; exact le_mul_of_one_le_right (by positivity) hw_ge
    have hpow : X ≤ X ^ 4 := (pow_one X).symm.trans_le (pow_le_pow_right₀ hX_ge (by decide))
    linarith
  set M := max 2 (max (Nat.ceil (4 * ((2 : ℝ) ^ (2 * k)) * (w : ℝ) ^ 4 / ε ^ 2))
    (Nat.ceil (2 * (n : ℝ) * (q : ℝ) / ε)))
  have hM_ge : 1 ≤ M := le_trans (by decide : 1 ≤ 2) (le_max_left _ _)
  have hM_le : (M : ℝ) ≤ 32 * X ^ 4 := by
    have hX4_ge : 1 ≤ X ^ 4 := one_le_pow₀ hX_ge
    have hc1 : (Nat.ceil (4 * ((2 : ℝ) ^ (2 * k)) * (w : ℝ) ^ 4 / ε ^ 2) : ℝ) ≤ 16 * X ^ 4 + 1 := by
      linarith [Nat.ceil_lt_add_one (a := 4 * ((2 : ℝ) ^ (2 * k)) * (w : ℝ) ^ 4 / ε ^ 2)
        (by positivity)]
    have hc2 : (Nat.ceil (2 * (n : ℝ) * (q : ℝ) / ε) : ℝ) ≤ 16 * X ^ 4 + 1 := by
      linarith [Nat.ceil_lt_add_one (a := 2 * (n : ℝ) * (q : ℝ) / ε) (by positivity)]
    have hM_cast : (M : ℝ) = max (2 : ℝ) (max
        (Nat.ceil (4 * ((2 : ℝ) ^ (2 * k)) * (w : ℝ) ^ 4 / ε ^ 2) : ℝ)
        (Nat.ceil (2 * (n : ℝ) * (q : ℝ) / ε) : ℝ)) := by
      simp only [M, Nat.cast_max, Nat.cast_ofNat]
    rw [hM_cast]; linarith [max_le (by linarith : (2 : ℝ) ≤ 16 * X ^ 4 + 1) (max_le hc1 hc2)]
  have hm_le : (m : ℝ) ≤ 6 * (Real.logb 2 X + 1) := by
    have hm_clog : (m : ℝ) ≤ Real.logb 2 (M : ℝ) + 1 := nat_clog_two_le_logb_add_one hM_ge
    have hlog_M := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by exact_mod_cast hM_ge) hM_le
    have hlog_prod : Real.logb 2 (32 * X ^ 4) = 5 + 4 * Real.logb 2 X := by
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
        show Real.logb 2 32 = 5 by
          rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.logb_pow,
            Real.logb_self_eq_one (by norm_num)]; ring]
      push_cast; ring
    linarith [Real.logb_nonneg (b := 2) (by norm_num) hX_ge]
  have hlogn_nonneg : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) hn_ge
  have hlogX_nonneg : 0 ≤ Real.logb 2 X := Real.logb_nonneg (by norm_num) hX_ge
  have hseed_le : (nisanSeedBits m k : ℝ) ≤ (3 * (k : ℝ) + 1) * (m : ℝ) := by
    exact_mod_cast (show nisanSeedBits m k ≤ (3 * k + 1) * m by
      simp only [nisanSeedBits]; nlinarith [Nat.sub_le (3 * m) 1])
  calc
    (nisanSeedBits m k : ℝ) ≤ (3 * (k : ℝ) + 1) * (m : ℝ) := hseed_le
    _ ≤ (4 * (Real.logb 2 (n : ℝ) + 1)) * (6 * (Real.logb 2 X + 1)) :=
          mul_le_mul (by linarith) hm_le (by positivity) (by positivity)
    _ = 24 * (Real.logb 2 (n : ℝ) + 1) * (Real.logb 2 X + 1) := by ring

/-- **Polylogarithmic `O((log n)^2)` seed length for polynomial-width ROBPs**:
if `w(n) ≤ C_w (n + 1)^{d_w}`, `1 / ε(n) ≤ C_ε (n + 1)^{d_ε}`, and `q(n) ≤ C_q (n + 1)^{d_q}`
with `w, q ≥ 1` and `ε > 0`, then the Nisan seed length is `O((log n)^2)`. -/
theorem nisanSeedBits_poly_isBigO_log_sq
    {w q : ℕ → ℕ} {ε : ℕ → ℝ} {C_w C_ε C_q : ℝ} {d_w d_ε d_q : ℕ}
    (hw_pos : ∀ n, 1 ≤ w n) (hq_pos : ∀ n, 1 ≤ q n) (hε_pos : ∀ n, 0 < ε n)
    (hCw : 0 < C_w) (hCε : 0 < C_ε) (hCq : 0 < C_q)
    (hw : ∀ n, (w n : ℝ) ≤ C_w * ((n : ℝ) + 1) ^ d_w)
    (hε : ∀ n, 1 / ε n ≤ C_ε * ((n : ℝ) + 1) ^ d_ε)
    (hq : ∀ n, (q n : ℝ) ≤ C_q * ((n : ℝ) + 1) ^ d_q) :
    Computability.IsBigO
      (fun n ↦ (nisanSeedBits (nisanBitParam n (w n) (q n) (ε n))
        (Nat.clog 2 (max n 1)) : ℝ))
      (fun n : ℕ ↦ Real.log (n : ℝ) ^ 2) := by
  let C_eff : ℝ := max (C_q * C_w * max C_ε 1) 1
  let d_eff : ℕ := 1 + d_q + d_w + d_ε
  let c : ℝ := Real.logb 2 C_eff + 1
  have hlog_C : 0 ≤ Real.logb 2 C_eff := Real.logb_nonneg (by norm_num) (le_max_right _ _)
  have hc_nonneg : 0 ≤ c := by dsimp [c]; positivity
  refine isBigO_log_sq_of_le_logb_sq (C := 24 * (2 * (d_eff : ℝ) + c))
    (D := 24 * ((d_eff : ℝ) + 2 * c)) (by positivity) (by positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn1
  refine ⟨Nat.cast_nonneg _, ?_⟩
  have hbound := nisanSeedBits_le_log_mul_log hn1 (hw_pos n) (hq_pos n) (hε_pos n)
  set L := Real.logb 2 ((n : ℝ) + 2)
  have hlogb_n : Real.logb 2 (n : ℝ) ≤ L :=
    Real.logb_le_logb_of_le (b := 2) (by norm_num) (by exact_mod_cast hn1) (by linarith)
  have hL_nonneg : 0 ≤ L := Real.logb_nonneg (by norm_num) (by linarith)
  have hmin_pos : 0 < min (ε n) 1 := lt_min (hε_pos n) zero_lt_one
  have hinv_min : 1 / min (ε n) 1 ≤ max C_ε 1 * ((n : ℝ) + 1) ^ d_ε := by
    rcases le_total (ε n) 1 with hle | hle
    · rw [min_eq_left hle]
      exact (hε n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · rw [min_eq_right hle, div_one]
      have : 1 ≤ max C_ε 1 := le_max_right _ _
      have : 1 ≤ ((n : ℝ) + 1) ^ d_ε := one_le_pow₀ (by linarith)
      nlinarith
  have hX_le : (n : ℝ) * (q n : ℝ) * (w n : ℝ) / min (ε n) 1 ≤ C_eff * ((n : ℝ) + 2) ^ d_eff := by
    have hn1_le : (n : ℝ) + 1 ≤ (n : ℝ) + 2 := by linarith
    have hq' : (q n : ℝ) ≤ C_q * ((n : ℝ) + 2) ^ d_q :=
      (hq n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn1_le _) hCq.le)
    have hw' : (w n : ℝ) ≤ C_w * ((n : ℝ) + 2) ^ d_w :=
      (hw n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn1_le _) hCw.le)
    have hε' : 1 / min (ε n) 1 ≤ max C_ε 1 * ((n : ℝ) + 2) ^ d_ε :=
      hinv_min.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn1_le _)
        (by positivity))
    rw [div_eq_mul_one_div]
    calc
      (n : ℝ) * (q n : ℝ) * (w n : ℝ) * (1 / min (ε n) 1)
          ≤ ((n : ℝ) + 2) ^ 1 * (C_q * ((n : ℝ) + 2) ^ d_q) * (C_w * ((n : ℝ) + 2) ^ d_w) *
              (max C_ε 1 * ((n : ℝ) + 2) ^ d_ε) := by
            have : (n : ℝ) ≤ ((n : ℝ) + 2) ^ 1 := by linarith
            gcongr
      _ = (C_q * C_w * max C_ε 1) * ((n : ℝ) + 2) ^ d_eff := by simp only [d_eff, pow_add]; ring
      _ ≤ C_eff * ((n : ℝ) + 2) ^ d_eff := by gcongr; exact le_max_left _ _
  have hX_ge : 1 ≤ (n : ℝ) * (q n : ℝ) * (w n : ℝ) / min (ε n) 1 := by
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hq_r : (1 : ℝ) ≤ (q n : ℝ) := by exact_mod_cast hq_pos n
    have hw_r : (1 : ℝ) ≤ (w n : ℝ) := by exact_mod_cast hw_pos n
    have : (1 : ℝ) ≤ (n : ℝ) * (q n : ℝ) := by nlinarith
    have : (1 : ℝ) ≤ (n : ℝ) * (q n : ℝ) * (w n : ℝ) := by nlinarith
    rw [le_div_iff₀ hmin_pos]; linarith [min_le_right (ε n) 1]
  have hlogX_le : Real.logb 2 ((n : ℝ) * (q n : ℝ) * (w n : ℝ) / min (ε n) 1) + 1 ≤
      (d_eff : ℝ) * L + c := by
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) hX_le
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow] at hlog
    dsimp [c]; linarith
  have hlogX_nonneg : 0 ≤ Real.logb 2 ((n : ℝ) * (q n : ℝ) * (w n : ℝ) / min (ε n) 1) + 1 := by
    linarith [Real.logb_nonneg (b := 2) (by norm_num) hX_ge]
  have hL_sq : L ≤ L ^ 2 + 1 := by nlinarith [sq_nonneg (L - 1)]
  calc
    (nisanSeedBits (nisanBitParam n (w n) (q n) (ε n)) (Nat.clog 2 (max n 1)) : ℝ)
        ≤ 24 * (Real.logb 2 (n : ℝ) + 1) *
            (Real.logb 2 ((n : ℝ) * (q n : ℝ) * (w n : ℝ) / min (ε n) 1) + 1) := hbound
    _ ≤ 24 * (L + 1) * ((d_eff : ℝ) * L + c) := by gcongr
    _ = 24 * ((d_eff : ℝ) * L ^ 2 + ((d_eff : ℝ) + c) * L + c) := by ring
    _ ≤ 24 * ((d_eff : ℝ) * L ^ 2 + ((d_eff : ℝ) + c) * (L ^ 2 + 1) + c) := by gcongr
    _ = 24 * (2 * (d_eff : ℝ) + c) * L ^ 2 + 24 * ((d_eff : ℝ) + 2 * c) := by ring

/-- Explicit computable hitting set over `Fin n → Fin q` generated by `nisanGen`. -/
@[expose] def nisanHittingSet (m n q : ℕ) [NeZero q] : Finset (Fin n → Fin q) :=
  Finset.univ.image (nisanGen m n (bitVecModProj m q))

/-- **Explicit hitting-set theorem**: for any `n w q : ℕ` (`[NeZero q]`) and `0 < ε < δ`,
`nisanHittingSet (nisanBitParam n w q ε) n q` is a `δ`-hitting set for length-`n`, width-`w`
Boolean ROBPs over `Fin q`. -/
theorem isROBPHittingSet_nisanHittingSet (n w q : ℕ) [NeZero q] {ε δ : ℝ}
    (hε : 0 < ε) (hεδ : ε < δ) :
    IsROBPHittingSet (nisanHittingSet (nisanBitParam n w q ε) n q) w δ :=
  ((nisanGen_fools_fin n w q hε).to_isROBPHittingSet hεδ).left

/-- **Hitting-set cardinality bound**: for `1 ≤ m`, `nisanHittingSet m n q` has size at most
`2 ^ nisanSeedBits m (Nat.clog 2 (max n 1))`. -/
theorem card_nisanHittingSet_le {m n q : ℕ} [NeZero q] (hm : 1 ≤ m) :
    (nisanHittingSet m n q).card ≤ 2 ^ nisanSeedBits m (Nat.clog 2 (max n 1)) :=
  (Finset.card_image_le.trans (by simp)).trans_eq (card_nisanSeed m _ hm)

end MainTheorems

section Witnesses

/-! ### 5. Non-Vacuity Witnesses -/

private example : (nisanGen 1 2 (fun x : Fin 1 → ZMod 2 ↦ decide (bitVecModProj 1 2 x = 1))
    (fun _ ↦ 0, fun _ ↦ (fun _ ↦ 0, fun _ ↦ 0))) = fun _ ↦ false := by
  ext i; fin_cases i <;> decide

private example :
    ROBP.Fools (nisanGen 8 2 (fun x : Fin 8 → ZMod 2 ↦ decide (bitVecModProj 8 2 x = 1)))
      ((2 ^ Nat.clog 2 (max 2 1) : ℕ) * (2 : ℝ) ^ 2 / Real.sqrt ((2 ^ 8 : ℕ) : ℝ))
      ((parityROBP 2).reindex) :=
  nisanGen_fools_bool (by decide) ((parityROBP 2).reindex)
    (by rw [ROBP.reindex_width]; exact parityROBP_width_le 2)

private example :
    IsROBPHittingSet (nisanHittingSet (nisanBitParam 2 2 2 (1 / 4)) 2 2) 2 (1 / 2) :=
  isROBPHittingSet_nisanHittingSet 2 2 2 (by norm_num) (by norm_num)

end Witnesses

end PaperLib.Computability
