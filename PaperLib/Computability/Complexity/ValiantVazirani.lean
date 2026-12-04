/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import CslibFrontier.Computability.Complexity.Classes.Promise.Randomized
public import CslibFrontier.Computability.Complexity.Problems.USAT
public import CslibFrontier.Probability.PairwiseIndependentHash.Affine
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat

import CslibFrontier.Computability.Complexity.Classes.ValiantVazirani.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pairwise-Independent Affine Hashing and the Valiant–Vazirani Isolation Theorem

This module formalizes pairwise-independent random affine hashing over $\mathbb{F}_2$, the
Valiant–Vazirani isolation theorem (both for a fixed cardinality band and for a uniformly chosen
hash dimension), and the randomized polynomial-time reduction with one-sided error from `SAT` to
`PromiseUSAT` (Valiant and Vazirani 1986; Arora and Barak 2009, Section 17.4). All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.ValiantVazirani.f2AffineHash`: the affine hash map `x ↦ A *ᵥ x + b` from
  `Fin n → ZMod 2` to `Fin k → ZMod 2`.
* `PaperLib.ValiantVazirani.valiantVaziraniReduction`: the uniform strict probabilistic
  polynomial-time reduction from `CNF ℕ` to `CNF ℕ` that samples `(φ.vars.length + 2) ^ 2` fair
  bits and applies `Cslib.Complexity.ValiantVazirani.reduce`.

## Main results

* `PaperLib.ValiantVazirani.f2AffineHash_def`, `PaperLib.ValiantVazirani.f2AffineHash_apply`,
  `PaperLib.ValiantVazirani.f2AffineHash_eq_affineHash`: defining equations and agreement with
  `Cslib.Probability.affineHash`.
* `PaperLib.ValiantVazirani.isPairwiseIndependentHash_f2AffineHash`: pairwise independence of the
  $\mathbb{F}_2$-affine hash family.
* `PaperLib.ValiantVazirani.dens_f2AffineHash_eq`,
  `PaperLib.ValiantVazirani.dens_f2AffineHash_pair_eq`,
  `PaperLib.ValiantVazirani.pmf_map_f2AffineHash`,
  `PaperLib.ValiantVazirani.pmf_map_f2AffineHash_pair`: uniformity and pairwise independence in
  both `Finset.dens` and `Cslib.Probability.PMF.uniformOfFintype` forms.
* `PaperLib.ValiantVazirani.valiantVazirani_isolation_three_sixteenths`,
  `PaperLib.ValiantVazirani.valiantVazirani_isolation`,
  `PaperLib.ValiantVazirani.valiantVazirani_isolation_pmf_three_sixteenths`,
  `PaperLib.ValiantVazirani.valiantVazirani_isolation_pmf`: the fixed-band Valiant–Vazirani
  isolation bounds `≥ 3 / 16` and `≥ 1 / 8` for every `k : ℕ` with `2 ^ (k - 2) ≤ S.card` and
  `S.card ≤ 2 ^ (k - 1)`.
* `PaperLib.ValiantVazirani.exists_band_valiantVazirani`: every nonempty
  `S : Finset (Fin n → ZMod 2)` lies in an isolating band for some `k ∈ Finset.Icc 1 (n + 1)`.
* `PaperLib.ValiantVazirani.valiantVazirani_uniform_k_isolation_three_sixteenths`,
  `PaperLib.ValiantVazirani.valiantVazirani_uniform_k_isolation`,
  `PaperLib.ValiantVazirani.valiantVazirani_uniform_k_isolation_pmf_three_sixteenths`,
  `PaperLib.ValiantVazirani.valiantVazirani_uniform_k_isolation_pmf`: isolation probability
  `≥ 3 / (16 * (n + 1)) ≥ 1 / (8 * (n + 1))` when `k` is drawn uniformly from `{1, ..., n + 1}`,
  stated both as an average of densities and via `PMF.bind`.
* `PaperLib.ValiantVazirani.isPPTOn_valiantVaziraniReduction`,
  `PaperLib.ValiantVazirani.valiantVaziraniReduction_mem_UNSAT`,
  `PaperLib.ValiantVazirani.valiantVaziraniReduction_prob_mem_USAT`,
  `PaperLib.ValiantVazirani.sat_rpReducibleWithError_promiseUSAT`,
  `PaperLib.ValiantVazirani.exists_ppt_sat_to_promiseUSAT`: strict PPT reduction from `SAT` to
  `PromiseUSAT` with zero false positives on `UNSAT` and isolation probability at least
  `3 / (32 * (φ.vars.length + 3))` on `SAT`.

## References

* L. G. Valiant and V. V. Vazirani, *NP is as easy as detecting unique solutions*, Theoretical
  Computer Science 47(1):85–93, 1986, doi:10.1016/0304-3975(86)90135-0, Zbl 0621.68030.
* S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University
  Press, 2009, Section 17.4, ISBN 978-0-521-42426-4, doi:10.1017/CBO9780511804090, Zbl 1193.68112.

## Tags

Valiant-Vazirani, pairwise independent hashing, affine hash, unique satisfiability, PromiseUSAT,
randomized reduction
-/

public section

namespace PaperLib.ValiantVazirani

open Finset
open scoped Matrix NNReal ENNReal

/-! ### 1. Pairwise-Independent Affine Hashing over $\mathbb{F}_2$ -/

/-- The binary affine hash map `h_{A,b} : (Fin n → ZMod 2) → (Fin k → ZMod 2)` given by
`h_{A,b}(x) = A *ᵥ x + b`. -/
@[expose]
def f2AffineHash {n k : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod 2)) (b : Fin k → ZMod 2)
    (x : Fin n → ZMod 2) : Fin k → ZMod 2 :=
  A *ᵥ x + b

/-- Definitional expansion of `f2AffineHash`. -/
theorem f2AffineHash_def {n k : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod 2)) (b : Fin k → ZMod 2) :
    f2AffineHash A b = fun x => A *ᵥ x + b :=
  rfl

/-- Pointwise evaluation of `f2AffineHash`. -/
@[simp, grind =]
theorem f2AffineHash_apply {n k : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod 2)) (b : Fin k → ZMod 2)
    (x : Fin n → ZMod 2) :
    f2AffineHash A b x = A *ᵥ x + b :=
  rfl

/-- Agreement of `f2AffineHash` with `Cslib.Probability.affineHash` over `ZMod 2`. -/
theorem f2AffineHash_eq_affineHash {n k : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod 2))
    (b : Fin k → ZMod 2) (x : Fin n → ZMod 2) :
    f2AffineHash A b x = Cslib.Probability.affineHash (A, b) x :=
  rfl

/-- **Pairwise independence of binary affine hashing**: the affine maps `x ↦ A *ᵥ x + b` from
`Fin n → ZMod 2` to `Fin k → ZMod 2` form a pairwise independent hash family. -/
theorem isPairwiseIndependentHash_f2AffineHash (n k : ℕ) :
    Cslib.Probability.IsPairwiseIndependentHash
      (fun p : Matrix (Fin k) (Fin n) (ZMod 2) × (Fin k → ZMod 2) =>
        f2AffineHash p.fst p.snd) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Cslib.Probability.isPairwiseIndependentHash_affineHash
    (F := ZMod 2) (m := Fin k) (n := Fin n)

/-- **Pointwise uniformity (density form)**: for every `x : Fin n → ZMod 2` and
`y : Fin k → ZMod 2`, a `2 ^ (-k)` fraction of affine seeds `(A, b)` satisfy `A *ᵥ x + b = y`. -/
theorem dens_f2AffineHash_eq {n k : ℕ} (x : Fin n → ZMod 2) (y : Fin k → ZMod 2) :
    Finset.dens
        (Finset.univ.filter fun p : Matrix (Fin k) (Fin n) (ZMod 2) × (Fin k → ZMod 2) =>
          f2AffineHash p.fst p.snd x = y) =
      ((2 : ℚ≥0) ^ k)⁻¹ := by
  have h := (isPairwiseIndependentHash_f2AffineHash n k).dens_filter_apply_eq x y
  simpa [ZMod.card, Fintype.card_fin] using h

/-- **Pairwise independence (density form)**: for distinct `x₁ ≠ x₂` in `Fin n → ZMod 2` and any
`y₁ y₂ : Fin k → ZMod 2`, a `2 ^ (-2 * k)` fraction of affine seeds `(A, b)` satisfy
`A *ᵥ x₁ + b = y₁` and `A *ᵥ x₂ + b = y₂`. -/
theorem dens_f2AffineHash_pair_eq {n k : ℕ} {x₁ x₂ : Fin n → ZMod 2} (hx : x₁ ≠ x₂)
    (y₁ y₂ : Fin k → ZMod 2) :
    Finset.dens
        (Finset.univ.filter fun p : Matrix (Fin k) (Fin n) (ZMod 2) × (Fin k → ZMod 2) =>
          f2AffineHash p.fst p.snd x₁ = y₁ ∧ f2AffineHash p.fst p.snd x₂ = y₂) =
      (((2 : ℚ≥0) ^ k) ^ 2)⁻¹ := by
  have h := (isPairwiseIndependentHash_f2AffineHash n k).dens_filter_apply_eq_and_apply_eq hx y₁ y₂
  simpa [ZMod.card, Fintype.card_fin] using h

private lemma toOuterMeasure_uniformOfFintype_toReal_eq_dens {α : Type*} [Fintype α] [Nonempty α]
    (P : α → Prop) [DecidablePred P] :
    ((Cslib.Probability.PMF.uniformOfFintype α).toOuterMeasure {a | P a}).toReal =
      (Finset.dens (Finset.univ.filter P) : ℝ) := by
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, Finset.dens]
  push_cast
  rfl

private lemma pmf_map_eq_uniformOfFintype_of_dens {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] [DecidableEq β] (f : α → β)
    (hf : ∀ b : β, Finset.dens (Finset.univ.filter fun a => f a = b) = (Fintype.card β : ℚ≥0)⁻¹) :
    (Cslib.Probability.PMF.uniformOfFintype α).map f =
      Cslib.Probability.PMF.uniformOfFintype β := by
  ext b
  rw [Cslib.Probability.PMF.uniformOfFintype_map_apply,
    Cslib.Probability.PMF.uniformOfFintype_apply]
  have hcard : Nat.card {a // f a = b} = (Finset.univ.filter fun a => f a = b).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard]
  have hdens := hf b
  rw [Finset.dens] at hdens
  have hα : (Fintype.card α : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hβ : (Fintype.card β : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmul : (Finset.univ.filter fun a => f a = b).card * Fintype.card β = Fintype.card α := by
    have hq : ((Finset.univ.filter fun a => f a = b).card : ℚ≥0) * Fintype.card β =
        Fintype.card α := by
      have h1 : ((Finset.univ.filter fun a => f a = b).card : ℚ≥0) =
          (Fintype.card β : ℚ≥0)⁻¹ * Fintype.card α := by
        exact (div_eq_iff hα).mp hdens
      rw [h1, mul_assoc, mul_comm (Fintype.card α : ℚ≥0), ← mul_assoc, inv_mul_cancel₀ hβ, one_mul]
    exact_mod_cast hq
  have hα_ne : (Fintype.card α : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hα_top : (Fintype.card α : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hβ_ne : (Fintype.card β : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hβ_top : (Fintype.card β : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.div_eq_inv_mul, ← mul_one (Fintype.card β : ℝ≥0∞)⁻¹,
    ← ENNReal.mul_inv_cancel hα_ne hα_top]
  have hmul_e : ((Finset.univ.filter fun a => f a = b).card : ℝ≥0∞) * (Fintype.card β : ℝ≥0∞) =
      (Fintype.card α : ℝ≥0∞) := by exact_mod_cast hmul
  calc
    (Fintype.card α : ℝ≥0∞)⁻¹ * ((Finset.univ.filter fun a => f a = b).card : ℝ≥0∞)
      = (Fintype.card α : ℝ≥0∞)⁻¹ *
          ((Finset.univ.filter fun a => f a = b).card : ℝ≥0∞) *
          ((Fintype.card β : ℝ≥0∞) * (Fintype.card β : ℝ≥0∞)⁻¹) := by
        rw [ENNReal.mul_inv_cancel hβ_ne hβ_top, mul_one]
    _ = (Fintype.card β : ℝ≥0∞)⁻¹ *
          (((Finset.univ.filter fun a => f a = b).card : ℝ≥0∞) * (Fintype.card β : ℝ≥0∞) *
            (Fintype.card α : ℝ≥0∞)⁻¹) := by ring
    _ = (Fintype.card β : ℝ≥0∞)⁻¹ * ((Fintype.card α : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹) := by
        rw [hmul_e]

/-- **Pointwise uniformity (`PMF` form)**: pushing the uniform seed distribution forward along
`(A, b) ↦ A *ᵥ x + b` produces the uniform distribution on `Fin k → ZMod 2`. -/
theorem pmf_map_f2AffineHash {n k : ℕ} (x : Fin n → ZMod 2) :
    (Cslib.Probability.PMF.uniformOfFintype
        (Matrix (Fin k) (Fin n) (ZMod 2) × (Fin k → ZMod 2))).map
        (fun p => f2AffineHash p.fst p.snd x) =
      Cslib.Probability.PMF.uniformOfFintype (Fin k → ZMod 2) :=
  pmf_map_eq_uniformOfFintype_of_dens _ fun y =>
    (isPairwiseIndependentHash_f2AffineHash n k).dens_filter_apply_eq x y

/-- **Pairwise independence (`PMF` form)**: for distinct `x₁ ≠ x₂`, the joint distribution of
`(A *ᵥ x₁ + b, A *ᵥ x₂ + b)` under uniform `(A, b)` is the uniform distribution on
`(Fin k → ZMod 2) × (Fin k → ZMod 2)`. -/
theorem pmf_map_f2AffineHash_pair {n k : ℕ} {x₁ x₂ : Fin n → ZMod 2} (hx : x₁ ≠ x₂) :
    (Cslib.Probability.PMF.uniformOfFintype
        (Matrix (Fin k) (Fin n) (ZMod 2) × (Fin k → ZMod 2))).map
        (fun p => (f2AffineHash p.fst p.snd x₁, f2AffineHash p.fst p.snd x₂)) =
      Cslib.Probability.PMF.uniformOfFintype ((Fin k → ZMod 2) × (Fin k → ZMod 2)) := by
  refine pmf_map_eq_uniformOfFintype_of_dens _ fun ⟨y₁, y₂⟩ => ?_
  have h := (isPairwiseIndependentHash_f2AffineHash n k).dens_filter_apply_eq_and_apply_eq
    hx y₁ y₂
  simpa only [Prod.mk.injEq, Fintype.card_prod, Nat.cast_mul, sq] using h

/-! ### 2. The Valiant–Vazirani Isolation Theorem -/

/-- **Valiant–Vazirani isolation theorem (sharp `3 / 16` bound, density form)**: for any
`n k : ℕ` and any `S : Finset (Fin n → ZMod 2)` satisfying `2 ^ (k - 2) ≤ S.card` and
`S.card ≤ 2 ^ (k - 1)` (covering `k = 0`, `k = 1`, and `k ≥ 2` uniformly), at least a `3 / 16`
fraction of affine seeds `(A, b)` isolate a unique element of `S` in the kernel of
`f2AffineHash A b`. -/
theorem valiantVazirani_isolation_three_sixteenths {n k : ℕ} {S : Finset (Fin n → ZMod 2)}
    (hlo : 2 ^ (k - 2) ≤ S.card) (hhi : S.card ≤ 2 ^ (k - 1)) :
    (3 : ℚ≥0) / 16 ≤
      Finset.dens
        (Finset.univ.filter fun p : Matrix (Fin k) (Fin n) (ZMod 2) × (Fin k → ZMod 2) =>
          (S.filter fun x => f2AffineHash p.fst p.snd x = 0).card = 1) := by
  rcases k with _ | k'
  · have hScard : S.card = 1 := by
      simp only [Nat.zero_sub, pow_zero] at hlo hhi
      omega
    have hfilt :
        (Finset.univ.filter fun p : Matrix (Fin 0) (Fin n) (ZMod 2) × (Fin 0 → ZMod 2) =>
          (S.filter fun x => f2AffineHash p.fst p.snd x = 0).card = 1) = Finset.univ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hzero : (S.filter fun x => f2AffineHash p.fst p.snd x = 0) = S := by
        ext x
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro _
        exact Subsingleton.elim _ _
      rw [hzero, hScard]
    rw [hfilt, Finset.dens, Finset.card_univ, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
      ← NNRat.cast_le (K := ℚ)]
    norm_num
  · have hY : Fintype.card (Fin (k' + 1) → ZMod 2) = 2 ^ (k' + 1) := by
      simp [ZMod.card, Fintype.card_fin]
    have hS₁ : Fintype.card (Fin (k' + 1) → ZMod 2) ≤ 4 * S.card := by
      rw [hY]
      rcases k' with _ | k''
      · change 2 ^ 0 ≤ S.card at hlo
        omega
      · have hpow : 2 ^ (k'' + 2) = 4 * 2 ^ k'' := by ring
        have hsub : k'' + 1 + 1 - 2 = k'' := by omega
        rw [hsub] at hlo
        linarith
    have hS₂ : 2 * S.card ≤ Fintype.card (Fin (k' + 1) → ZMod 2) := by
      rw [hY]
      have hsub : k' + 1 - 1 = k' := by omega
      rw [hsub] at hhi
      rw [pow_succ']
      omega
    exact
      Cslib.Probability.IsPairwiseIndependentHash.three_sixteenths_le_dens_filter_card_filter_eq_one
        (isPairwiseIndependentHash_f2AffineHash n (k' + 1)) (S := S) 0 hS₁ hS₂

/-- **Valiant–Vazirani isolation theorem (`1 / 8` bound, density form)**: for any `n k : ℕ` and
`S : Finset (Fin n → ZMod 2)` with `2 ^ (k - 2) ≤ S.card ≤ 2 ^ (k - 1)`, at least a `1 / 8`
fraction of affine seeds `(A, b)` isolate a unique element of `S`. -/
theorem valiantVazirani_isolation {n k : ℕ} {S : Finset (Fin n → ZMod 2)}
    (hlo : 2 ^ (k - 2) ≤ S.card) (hhi : S.card ≤ 2 ^ (k - 1)) :
    (1 : ℚ≥0) / 8 ≤
      Finset.dens
        (Finset.univ.filter fun p : Matrix (Fin k) (Fin n) (ZMod 2) × (Fin k → ZMod 2) =>
          (S.filter fun x => f2AffineHash p.fst p.snd x = 0).card = 1) := by
  have hle : (1 : ℚ≥0) / 8 ≤ (3 : ℚ≥0) / 16 := by
    rw [← NNRat.cast_le (K := ℚ)]
    norm_num
  exact le_trans hle (valiantVazirani_isolation_three_sixteenths hlo hhi)

/-- **Valiant–Vazirani isolation theorem (`3 / 16` bound, `PMF` form)**: under the uniform
distribution on affine seeds `(A, b)`, the event `|{x ∈ S : A *ᵥ x + b = 0}| = 1` has probability
at least `3 / 16`. -/
theorem valiantVazirani_isolation_pmf_three_sixteenths {n k : ℕ} {S : Finset (Fin n → ZMod 2)}
    (hlo : 2 ^ (k - 2) ≤ S.card) (hhi : S.card ≤ 2 ^ (k - 1)) :
    (3 : ℝ) / 16 ≤
      ((Cslib.Probability.PMF.uniformOfFintype
          (Matrix (Fin k) (Fin n) (ZMod 2) × (Fin k → ZMod 2))).toOuterMeasure
        {p | (S.filter fun x => f2AffineHash p.fst p.snd x = 0).card = 1}).toReal := by
  rw [toOuterMeasure_uniformOfFintype_toReal_eq_dens]
  have h := valiantVazirani_isolation_three_sixteenths hlo hhi
  have h' : ((3 / 16 : ℚ≥0) : ℝ) ≤ _ := NNRat.cast_le.mpr h
  simpa using h'

/-- **Valiant–Vazirani isolation theorem (`1 / 8` bound, `PMF` form)**: under the uniform
distribution on affine seeds `(A, b)`, the event `|{x ∈ S : A *ᵥ x + b = 0}| = 1` has probability
at least `1 / 8`. -/
theorem valiantVazirani_isolation_pmf {n k : ℕ} {S : Finset (Fin n → ZMod 2)}
    (hlo : 2 ^ (k - 2) ≤ S.card) (hhi : S.card ≤ 2 ^ (k - 1)) :
    (1 : ℝ) / 8 ≤
      ((Cslib.Probability.PMF.uniformOfFintype
          (Matrix (Fin k) (Fin n) (ZMod 2) × (Fin k → ZMod 2))).toOuterMeasure
        {p | (S.filter fun x => f2AffineHash p.fst p.snd x = 0).card = 1}).toReal :=
  le_trans (by norm_num) (valiantVazirani_isolation_pmf_three_sixteenths hlo hhi)

/-- **Existence of an isolating dimension band**: every nonempty `S : Finset (Fin n → ZMod 2)`
satisfies `2 ^ (k - 2) ≤ S.card ≤ 2 ^ (k - 1)` for some `k ∈ Finset.Icc 1 (n + 1)`. -/
theorem exists_band_valiantVazirani {n : ℕ} {S : Finset (Fin n → ZMod 2)} (hS : S.Nonempty) :
    ∃ k ∈ Finset.Icc 1 (n + 1), 2 ^ (k - 2) ≤ S.card ∧ S.card ≤ 2 ^ (k - 1) := by
  refine ⟨Nat.clog 2 S.card + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, ?_⟩, ?_, ?_⟩
  · have hcard : S.card ≤ 2 ^ n := by
      calc S.card ≤ Fintype.card (Fin n → ZMod 2) := Finset.card_le_univ S
        _ = 2 ^ n := by simp [ZMod.card, Fintype.card_fin]
    have hclog : Nat.clog 2 S.card ≤ n := by
      calc Nat.clog 2 S.card ≤ Nat.clog 2 (2 ^ n) := Nat.clog_mono_right 2 hcard
        _ = n := Nat.clog_pow 2 n (by decide)
    omega
  · rcases hc : Nat.clog 2 S.card with _ | c
    · simp only [Nat.zero_add, Nat.reduceSub, pow_zero]
      exact hS.card_pos
    · have hsub : c + 1 + 1 - 2 = c := by omega
      rw [hsub]
      have hlt : c < Nat.clog 2 S.card := by omega
      exact le_of_lt ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hlt)
  · simpa only [Nat.add_sub_cancel] using Nat.le_pow_clog (by decide : 1 < 2) S.card

/-- **Uniform-dimension Valiant–Vazirani isolation (`3 / (16 (n + 1))` bound, averaged density)**:
averaging the isolation density uniformly over `k ∈ {1, ..., n + 1}` yields probability at least
`3 / (16 * (n + 1))` for every nonempty `S : Finset (Fin n → ZMod 2)`. -/
theorem valiantVazirani_uniform_k_isolation_three_sixteenths {n : ℕ}
    {S : Finset (Fin n → ZMod 2)} (hS : S.Nonempty) :
    (3 : ℝ) / (16 * ((n : ℝ) + 1)) ≤
      (∑ k : Fin (n + 1),
        (Finset.dens
          (Finset.univ.filter fun
            p : Matrix (Fin (k.val + 1)) (Fin n) (ZMod 2) × (Fin (k.val + 1) → ZMod 2) =>
              (S.filter fun x => f2AffineHash p.fst p.snd x = 0).card = 1) : ℝ)) /
        ((n : ℝ) + 1) := by
  obtain ⟨k₀, hk₀_mem, hlo, hhi⟩ := exists_band_valiantVazirani hS
  rw [Finset.mem_Icc] at hk₀_mem
  let j₀ : Fin (n + 1) := ⟨k₀ - 1, by omega⟩
  have hj₀ : j₀.val + 1 = k₀ := by
    dsimp only [j₀]
    omega
  have hterm :
      (3 : ℝ) / 16 ≤
        (Finset.dens
          (Finset.univ.filter fun
            p : Matrix (Fin (j₀.val + 1)) (Fin n) (ZMod 2) × (Fin (j₀.val + 1) → ZMod 2) =>
              (S.filter fun x => f2AffineHash p.fst p.snd x = 0).card = 1) : ℝ) := by
    have hq := valiantVazirani_isolation_three_sixteenths (k := j₀.val + 1)
      (by rwa [hj₀]) (by rwa [hj₀])
    have hr : ((3 / 16 : ℚ≥0) : ℝ) ≤ _ := NNRat.cast_le.mpr hq
    simpa using hr
  have hsum :
      (3 : ℝ) / 16 ≤
        ∑ k : Fin (n + 1),
          (Finset.dens
            (Finset.univ.filter fun
              p : Matrix (Fin (k.val + 1)) (Fin n) (ZMod 2) × (Fin (k.val + 1) → ZMod 2) =>
                (S.filter fun x => f2AffineHash p.fst p.snd x = 0).card = 1) : ℝ) := by
    refine le_trans hterm ?_
    exact Finset.single_le_sum
      (f := fun k : Fin (n + 1) =>
        (Finset.dens
          (Finset.univ.filter fun
            p : Matrix (Fin (k.val + 1)) (Fin n) (ZMod 2) × (Fin (k.val + 1) → ZMod 2) =>
              (S.filter fun x => f2AffineHash p.fst p.snd x = 0).card = 1) : ℝ))
      (fun _ _ => NNRat.cast_nonneg _) (Finset.mem_univ j₀)
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right hsum hpos.le

/-- **Uniform-dimension Valiant–Vazirani isolation (`1 / (8 (n + 1))` bound, averaged density)**:
averaging the isolation density uniformly over `k ∈ {1, ..., n + 1}` yields probability at least
`1 / (8 * (n + 1))` for every nonempty `S : Finset (Fin n → ZMod 2)`. -/
theorem valiantVazirani_uniform_k_isolation {n : ℕ} {S : Finset (Fin n → ZMod 2)}
    (hS : S.Nonempty) :
    (1 : ℝ) / (8 * ((n : ℝ) + 1)) ≤
      (∑ k : Fin (n + 1),
        (Finset.dens
          (Finset.univ.filter fun
            p : Matrix (Fin (k.val + 1)) (Fin n) (ZMod 2) × (Fin (k.val + 1) → ZMod 2) =>
              (S.filter fun x => f2AffineHash p.fst p.snd x = 0).card = 1) : ℝ)) /
        ((n : ℝ) + 1) := by
  have h := valiantVazirani_uniform_k_isolation_three_sixteenths hS
  have hcmp : (1 : ℝ) / (8 * ((n : ℝ) + 1)) ≤ 3 / (16 * ((n : ℝ) + 1)) := by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact le_trans hcmp h

/-- **Uniform-dimension Valiant–Vazirani isolation (`3 / (16 (n + 1))` bound, `PMF.bind` form)**:
drawing `k` uniformly from `Fin (n + 1)` (representing `k.val + 1 ∈ {1, ..., n + 1}`) and `(A, b)`
uniformly from `Matrix (Fin (k.val + 1)) (Fin n) (ZMod 2) × (Fin (k.val + 1) → ZMod 2)`, the
resulting random fiber `{x ∈ S : A *ᵥ x + b = 0}` has cardinality `1` with probability at least
`3 / (16 * (n + 1))`. -/
theorem valiantVazirani_uniform_k_isolation_pmf_three_sixteenths {n : ℕ}
    {S : Finset (Fin n → ZMod 2)} (hS : S.Nonempty) :
    (3 : ℝ) / (16 * ((n : ℝ) + 1)) ≤
      (((Cslib.Probability.PMF.uniformOfFintype (Fin (n + 1))).bind fun k =>
          (Cslib.Probability.PMF.uniformOfFintype
            (Matrix (Fin (k.val + 1)) (Fin n) (ZMod 2) × (Fin (k.val + 1) → ZMod 2))).map
              fun p => S.filter fun x => f2AffineHash p.fst p.snd x = 0).toOuterMeasure
        {T : Finset (Fin n → ZMod 2) | T.card = 1}).toReal := by
  rw [Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
  have hrewrite :
      (∑ k : Fin (n + 1),
        ((Cslib.Probability.PMF.uniformOfFintype (Fin (n + 1))) k).toReal *
          (((Cslib.Probability.PMF.uniformOfFintype
              (Matrix (Fin (k.val + 1)) (Fin n) (ZMod 2) × (Fin (k.val + 1) → ZMod 2))).map
                fun p => S.filter fun x => f2AffineHash p.fst p.snd x = 0).toOuterMeasure
            {T : Finset (Fin n → ZMod 2) | T.card = 1}).toReal) =
      (∑ k : Fin (n + 1),
        (Finset.dens
          (Finset.univ.filter fun
            p : Matrix (Fin (k.val + 1)) (Fin n) (ZMod 2) × (Fin (k.val + 1) → ZMod 2) =>
              (S.filter fun x => f2AffineHash p.fst p.snd x = 0).card = 1) : ℝ)) /
        ((n : ℝ) + 1) := by
    rw [div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk :
        ((Cslib.Probability.PMF.uniformOfFintype (Fin (n + 1))) k).toReal = ((n : ℝ) + 1)⁻¹ := by
      rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Fintype.card_fin]
      push_cast
      rfl
    rw [hk]
    congr 1
    rw [PMF.toOuterMeasure_map_apply]
    exact toOuterMeasure_uniformOfFintype_toReal_eq_dens
      (fun p : Matrix (Fin (k.val + 1)) (Fin n) (ZMod 2) × (Fin (k.val + 1) → ZMod 2) =>
        (S.filter fun x => f2AffineHash p.fst p.snd x = 0).card = 1)
  rw [hrewrite]
  exact valiantVazirani_uniform_k_isolation_three_sixteenths hS

/-- **Uniform-dimension Valiant–Vazirani isolation (`1 / (8 (n + 1))` bound, `PMF.bind` form)**:
the two-stage uniform fiber `{x ∈ S : A *ᵥ x + b = 0}` has cardinality `1` with probability at
least `1 / (8 * (n + 1))`. -/
theorem valiantVazirani_uniform_k_isolation_pmf {n : ℕ} {S : Finset (Fin n → ZMod 2)}
    (hS : S.Nonempty) :
    (1 : ℝ) / (8 * ((n : ℝ) + 1)) ≤
      (((Cslib.Probability.PMF.uniformOfFintype (Fin (n + 1))).bind fun k =>
          (Cslib.Probability.PMF.uniformOfFintype
            (Matrix (Fin (k.val + 1)) (Fin n) (ZMod 2) × (Fin (k.val + 1) → ZMod 2))).map
              fun p => S.filter fun x => f2AffineHash p.fst p.snd x = 0).toOuterMeasure
        {T : Finset (Fin n → ZMod 2) | T.card = 1}).toReal := by
  have h := valiantVazirani_uniform_k_isolation_pmf_three_sixteenths hS
  have hcmp : (1 : ℝ) / (8 * ((n : ℝ) + 1)) ≤ 3 / (16 * ((n : ℝ) + 1)) := by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact le_trans hcmp h

/-! ### 3. Randomized Polynomial-Time Reduction from `SAT` to `PromiseUSAT` -/

/-- The uniform probabilistic Valiant–Vazirani reduction on CNF formulas: on input `φ`, it samples
`(φ.vars.length + 2) ^ 2` independent fair bits and outputs
`Cslib.Complexity.ValiantVazirani.reduce (φ, r)`. -/
noncomputable def valiantVaziraniReduction (φ : Cslib.Logic.PL.CNF ℕ) :
    Cslib.ProbComp (Cslib.Logic.PL.CNF ℕ) :=
  (fun r => Cslib.Complexity.ValiantVazirani.reduce (φ, r)) <$>
    Cslib.BitString.sampleList ((φ.vars.length + 2) ^ 2)

private lemma computableInPolyTime_sampleCount :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun φ : Cslib.Logic.PL.CNF ℕ => (φ.vars.length + 2) ^ 2)
      Cslib.Complexity.encCNF Turing.MultiTapeTM.encUnary := by
  have hvars :
      Turing.MultiTapeTM.ComputableInPolyTime (fun φ : Cslib.Logic.PL.CNF ℕ => φ.vars)
        Cslib.Complexity.encCNF (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat) :=
    Cslib.Logic.PL.CNF.computableInPolyTime_vars Turing.MultiTapeTM.encNat
  have hlen :
      Turing.MultiTapeTM.ComputableInPolyTime (fun φ : Cslib.Logic.PL.CNF ℕ => φ.vars.length)
        Cslib.Complexity.encCNF Turing.MultiTapeTM.encUnary :=
    (Turing.MultiTapeTM.ComputableInPolyTime.length_list Turing.MultiTapeTM.encNat).comp hvars
  have hpoly :
      Turing.MultiTapeTM.ComputableInPolyTime (fun m : ℕ => (m + 2) ^ 2)
        Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
    have h := Turing.MultiTapeTM.ComputableInPolyTime.unary_eval
      ((Polynomial.X + Polynomial.C 2) ^ 2 : Polynomial ℕ)
    simpa only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C] using h
  exact hpoly.comp hlen

/-- `valiantVaziraniReduction` is a uniform strict probabilistic polynomial-time program. -/
theorem isPPTOn_valiantVaziraniReduction :
    Cslib.Probability.IsPPTOn Cslib.Complexity.encCNF Cslib.Complexity.encCNF
      valiantVaziraniReduction :=
  Cslib.Probability.IsPPTOn.of_seeded computableInPolyTime_sampleCount
    Cslib.Complexity.ValiantVazirani.computableInPolyTime_reduce

/-- **Zero false positives on `UNSAT`**: if `φ ∈ UNSAT`, then every formula in the support of
`valiantVaziraniReduction φ` belongs to `UNSAT`. -/
theorem valiantVaziraniReduction_mem_UNSAT {φ : Cslib.Logic.PL.CNF ℕ}
    (hφ : φ ∈ Cslib.Complexity.UNSAT) :
    ∀ ψ ∈ (Cslib.ProbComp.eval (valiantVaziraniReduction φ)).support,
      ψ ∈ Cslib.Complexity.UNSAT := by
  intro ψ hψ
  rw [valiantVaziraniReduction, Cslib.ProbComp.eval_map, Cslib.BitString.eval_sampleList,
    PMF.mem_support_map_iff] at hψ
  obtain ⟨r, _, rfl⟩ := hψ
  exact Cslib.Complexity.ValiantVazirani.reduce_mem_UNSAT hφ r

/-- **Inverse-polynomial isolation probability on `SAT`**: if `φ ∈ SAT`, then
`valiantVaziraniReduction φ` outputs a formula in `USAT` with probability at least
`3 / (32 * (φ.vars.length + 3))`. -/
theorem valiantVaziraniReduction_prob_mem_USAT {φ : Cslib.Logic.PL.CNF ℕ}
    (hφ : φ ∈ Cslib.Complexity.SAT) :
    (3 : ℝ) / (32 * ((φ.vars.length : ℝ) + 3)) ≤
      ((Cslib.ProbComp.eval (valiantVaziraniReduction φ)).toOuterMeasure
        Cslib.Complexity.USAT).toReal := by
  classical
  rw [valiantVaziraniReduction, Cslib.ProbComp.eval_map, Cslib.BitString.eval_sampleList,
    Cslib.BitString.toOuterMeasure_map_uniformList_toReal]
  have hcard := Cslib.Complexity.ValiantVazirani.three_mul_two_pow_le_card_reduce_mem_USAT hφ
    (Cslib.Complexity.ValiantVazirani.randomBits_le φ)
  have hreal :
      (3 : ℝ) * (2 : ℝ) ^ ((φ.vars.length + 2) ^ 2) ≤
        32 * ((φ.vars.length : ℝ) + 3) *
          ((Finset.univ.filter fun r : Fin ((φ.vars.length + 2) ^ 2) → Bool =>
            Cslib.Complexity.ValiantVazirani.reduce (φ, List.ofFn r) ∈
              Cslib.Complexity.USAT).card : ℝ) := by
    exact_mod_cast hcard
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- **Valiant–Vazirani randomized reduction from `SAT` to `PromiseUSAT`** (in the complement-duality
form of `Cslib.Complexity.PromiseProblem.RPReducibleWithError`): there is a strict PPT reduction
mapping every unsatisfiable formula exclusively to unsatisfiable formulas and every satisfiable
formula to a uniquely satisfiable formula with probability at least
`3 / (32 * (φ.vars.length + 3))`. -/
theorem sat_rpReducibleWithError_promiseUSAT :
    Cslib.Complexity.PromiseProblem.RPReducibleWithError
      Cslib.Complexity.encCNF Cslib.Complexity.encCNF
      (fun φ => 3 / (32 * ((φ.vars.length : ℝ) + 3)))
      (Cslib.Complexity.PromiseProblem.ofSet Cslib.Complexity.SAT)ᶜ
      Cslib.Complexity.PromiseUSATᶜ := by
  rw [Cslib.Complexity.PromiseProblem.rpReducibleWithError_compl_iff]
  refine ⟨valiantVaziraniReduction, isPPTOn_valiantVaziraniReduction, ?_, ?_⟩
  · intro φ hφ
    exact valiantVaziraniReduction_mem_UNSAT hφ
  · intro φ hφ
    exact valiantVaziraniReduction_prob_mem_USAT hφ

/-- **Unpacked Valiant–Vazirani reduction theorem**: there exists a uniform strict PPT program
`R : CNF ℕ → ProbComp (CNF ℕ)` such that every unsatisfiable formula maps exclusively to
unsatisfiable formulas in the support of `R φ`, and every satisfiable formula maps into `USAT`
with probability at least `3 / (32 * (φ.vars.length + 3))`. -/
theorem exists_ppt_sat_to_promiseUSAT :
    ∃ R : Cslib.Logic.PL.CNF ℕ → Cslib.ProbComp (Cslib.Logic.PL.CNF ℕ),
      Cslib.Probability.IsPPTOn Cslib.Complexity.encCNF Cslib.Complexity.encCNF R ∧
      (∀ φ ∈ Cslib.Complexity.UNSAT,
        ∀ ψ ∈ (Cslib.ProbComp.eval (R φ)).support, ψ ∈ Cslib.Complexity.UNSAT) ∧
      ∀ φ ∈ Cslib.Complexity.SAT,
        (3 : ℝ) / (32 * ((φ.vars.length : ℝ) + 3)) ≤
          ((Cslib.ProbComp.eval (R φ)).toOuterMeasure Cslib.Complexity.USAT).toReal :=
  (Cslib.Complexity.PromiseProblem.rpReducibleWithError_compl_iff).mp
    sat_rpReducibleWithError_promiseUSAT

/-! ### 4. Concrete Non-Degenerate Witnesses and Band Sharpness -/

-- Concrete `n = 2, k = 2` witness: `S = {0, e₀}` satisfies the band `1 ≤ |S| ≤ 2`,
-- the identity seed `(1, 0)` isolates `0`, and `valiantVazirani_isolation_three_sixteenths`
-- applies directly.
example :
    let e₀ : Fin 2 → ZMod 2 := fun i => if i = 0 then 1 else 0
    let S : Finset (Fin 2 → ZMod 2) := {0, e₀}
    (S.filter fun x => f2AffineHash (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 x = 0).card = 1 ∧
      (3 : ℚ≥0) / 16 ≤
        Finset.dens
          (Finset.univ.filter fun p : Matrix (Fin 2) (Fin 2) (ZMod 2) × (Fin 2 → ZMod 2) =>
            (S.filter fun x => f2AffineHash p.fst p.snd x = 0).card = 1) := by
  intro e₀ S
  have hne : (0 : Fin 2 → ZMod 2) ≠ e₀ := by
    intro h
    have h0 := congrFun h 0
    simp [e₀] at h0
  have hcard : S.card = 2 := Finset.card_pair hne
  have hfilt :
      (S.filter fun x => f2AffineHash (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 x = 0) = {0} := by
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, f2AffineHash_apply,
      Matrix.one_mulVec, add_zero]
    constructor
    · rintro ⟨rfl | rfl, hx⟩
      · rfl
      · exfalso
        exact hne hx.symm
    · rintro rfl
      exact ⟨Or.inl rfl, rfl⟩
  refine ⟨by rw [hfilt, Finset.card_singleton], ?_⟩
  exact valiantVazirani_isolation_three_sixteenths (by omega) (by omega)

-- Band sharpness boundary witness (`n = 2, k = 1, |S| = 4 > 2 ^ (1 - 1)`):
-- when `S = Finset.univ : Finset (Fin 2 → ZMod 2)` violates the upper band bound `|S| ≤ 1`,
-- every affine map `F_2^2 → F_2^1` has a nontrivial kernel vector `v ≠ 0` with `A *ᵥ v = 0`,
-- so zero seeds isolate an element of `S` (density `0 < 1 / 8`).
example :
    let S : Finset (Fin 2 → ZMod 2) := Finset.univ
    S.card = 4 ∧
      Finset.dens
        (Finset.univ.filter fun p : Matrix (Fin 1) (Fin 2) (ZMod 2) × (Fin 1 → ZMod 2) =>
          (S.filter fun x => f2AffineHash p.fst p.snd x = 0).card = 1) = 0 := by
  intro S
  have hScard : S.card = 4 := by
    simp [S, ZMod.card]
  refine ⟨hScard, ?_⟩
  have hzero :
      (Finset.univ.filter fun p : Matrix (Fin 1) (Fin 2) (ZMod 2) × (Fin 1 → ZMod 2) =>
        (S.filter fun x => f2AffineHash p.fst p.snd x = 0).card = 1) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    rintro ⟨A, b⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_one] at hp
    obtain ⟨x₀, hx₀⟩ := hp
    have hx₀_eval : A *ᵥ x₀ + b = 0 := by
      have hm : x₀ ∈ S.filter (fun x => f2AffineHash A b x = 0) := by
        rw [hx₀]
        exact Finset.mem_singleton_self x₀
      simpa using (Finset.mem_filter.mp hm).2
    have hker : ∃ v : Fin 2 → ZMod 2, v ≠ 0 ∧ A *ᵥ v = 0 := by
      by_cases h0 : A 0 0 = 0
      · refine ⟨fun i => if i = 0 then 1 else 0, ?_, ?_⟩
        · intro h
          have := congrFun h 0
          simp at this
        · ext i
          fin_cases i
          simp [Matrix.mulVec, dotProduct, h0]
      · by_cases h1 : A 0 1 = 0
        · refine ⟨fun i => if i = 1 then 1 else 0, ?_, ?_⟩
          · intro h
            have := congrFun h 1
            simp at this
          · ext i
            fin_cases i
            simp [Matrix.mulVec, dotProduct, h1]
        · have h01 : A 0 0 = 1 := by
            revert h0
            generalize A 0 0 = z
            fin_cases z
            · exact fun h => absurd rfl h
            · exact fun _ => rfl
          have h11 : A 0 1 = 1 := by
            revert h1
            generalize A 0 1 = z
            fin_cases z
            · exact fun h => absurd rfl h
            · exact fun _ => rfl
          refine ⟨fun _ => 1, ?_, ?_⟩
          · intro h
            have := congrFun h 0
            simp at this
          · ext i
            fin_cases i
            change (A *ᵥ fun _ => (1 : ZMod 2)) 0 = 0
            rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01, h11]
            decide
    obtain ⟨v, hv_ne, hv_ker⟩ := hker
    have hx₁_mem : x₀ + v ∈ S.filter (fun x => f2AffineHash A b x = 0) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [f2AffineHash_apply, Matrix.mulVec_add, hv_ker, add_zero, hx₀_eval]
    rw [hx₀, Finset.mem_singleton] at hx₁_mem
    exact hv_ne (add_eq_left.mp hx₁_mem)
  rw [hzero, Finset.dens, Finset.card_empty, Nat.cast_zero, zero_div]

-- Non-vacuity witness for `SAT` / `UNSAT` and the randomized reduction bound:
example :
    let φSat : Cslib.Logic.PL.CNF ℕ := [[(0, true)], [(1, false)]]
    let φUnsat : Cslib.Logic.PL.CNF ℕ := [[(0, true)], [(0, false)]]
    φSat ∈ Cslib.Complexity.SAT ∧
      φUnsat ∈ Cslib.Complexity.UNSAT ∧
      0 < (3 : ℝ) / (32 * ((φSat.vars.length : ℝ) + 3)) := by
  refine ⟨⟨fun v => v == 0, ?_⟩, ?_, by positivity⟩
  · simp [Cslib.Logic.PL.CNF.eval, Cslib.Logic.PL.Clause.eval, Cslib.Logic.PL.Literal.eval]
  · rintro ⟨σ, hσ⟩
    simp only [Cslib.Logic.PL.CNF.eval, List.all_cons, List.all_nil, Bool.and_true,
      Cslib.Logic.PL.Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
      Cslib.Logic.PL.Literal.eval] at hσ
    cases h0 : σ 0 <;> simp_all

end PaperLib.ValiantVazirani
