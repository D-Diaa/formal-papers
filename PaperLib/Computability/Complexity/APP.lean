/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Computability.Complexity.Classes.AWPP
public import CslibFrontier.Computability.Complexity.Classes.AWPP.Amplification
public import CslibFrontier.Computability.Complexity.Classes.CountingHierarchy
public import CslibFrontier.Computability.Complexity.Classes.PP.Oracle

import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Complexity.Classes.PP.Characterization
import CslibFrontier.Computability.Complexity.Classes.SharpP.Aggregation
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Complexity.Classes.SharpP.Products
import CslibFrontier.Computability.Complexity.Classes.SharpP.WeightedReplay
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Combinatorics.MajorityVote.Weighted
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Amplified Probabilistic Polynomial Time (`APP`), `PP`-Lowness, and Counting Hierarchy Collapse

This module formalizes Fenner's gap-ratio characterization of the counting complexity class `APP`
(introduced by Li, 1993), proves `AWPP ⊆ APP ⊆ PP` and the `PP`-lowness theorem
`PP^A = PP` for every `A ∈ APP`, and establishes the collapse of the union counting hierarchy `CH`
to `PP` relative to any `PP`-low superclass of `PP`. All results are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Computability.APP`: languages whose membership is decided with a constant promise gap
  `0 ≤ lam < ups ≤ 1` by the ratio `f a / g (1^|enc a|)` of two `GapP` functions with positive
  unary denominator `g (1^n) > 0`.
* `PaperLib.Computability.CountingHierarchy`: the union `⋃ a : ℕ, CountingLevel a enc` of all
  finite levels of the counting hierarchy `CH`.
* `PaperLib.Computability.PWithClassOracle`: polynomial-time languages relative to an oracle chosen
  from a complexity class `C`.
* `PaperLib.Computability.PPWithClassOracle`: strict-majority `PP` languages relative to an oracle
  chosen from a complexity class `C`.

## Main results

* `PaperLib.Computability.AWPP_subset_APP`: `AWPP ⊆ APP`.
* `PaperLib.Computability.exists_APP_gap_two_thirds`: constant-gap binomial threshold amplification
  normalizing any `(lam, ups)` witness for `APP` to `(1/3, 2/3)`.
* `PaperLib.Computability.APP_subset_PP`: `APP ⊆ PP`.
* `PaperLib.Computability.compl_mem_APP`: closure of `APP` under complementation.
* `PaperLib.Computability.majorityPolynomial_bounds_of_pos`: exponential majority-polynomial error
  bounds `2^(-e)` against an arbitrary positive integer denominator `D > 0`.
* `PaperLib.Computability.exists_APP_queryWeights`: Fenner's common-product-denominator `GapP`
  query weights for bounded-length adaptive oracle queries to an `APP` language.
* `PaperLib.Computability.PPWithOracle_eq_PP_of_mem_APP`: every language in `APP` is low for `PP`
  (`PPWithOracle A enc = PP enc`).
* `PaperLib.Computability.PPWithClassOracle_APP_eq_PP`: `PP^APP = PP`.
* `PaperLib.Computability.CountingHierarchy_eq_PP_of_PP_low`: if `C` contains `PP` and every
  language in `C` is `PP`-low, then every level `CountingLevel a` (for `1 ≤ a`) and the full union
  `CountingHierarchy` collapse to `PP`.

## References

* L. Li, *On the Counting Functions* (1993), PhD thesis, University of Chicago, Chapter 6.
* S. Fenner, *PP-Lowness and a Simple Definition of AWPP* (2003), Theory of Computing Systems
  36(2), 199–212, doi:10.1007/s00224-002-1089-8.
* S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (2009), Cambridge
  University Press, Chapter 17, ISBN 978-0-521-42426-4.

## Tags

computational complexity, APP, AWPP, GapP, PP-lowness, counting hierarchy
-/

public section

namespace PaperLib.Computability

open Cslib Cslib.Complexity Cslib.Probability.AdaptiveWeights Finset
open _root_.Turing (MultiTapePTM)
open _root_.Turing.MultiTapeMachine (FiniteConfig)
open _root_.Turing.MultiTapePTM (replyStep)
open _root_.Turing.MultiTapeTM
  (ComputableInPolyTime encBits encBits_apply encBool encBool_apply encIntBin encNat encPair
    encUnary encUnary_apply length_encPair)

/-! ### 1. Definition of `APP`, basic inclusions, and constant-gap normalization -/

/-- Fenner's characterization of **Amplified Probabilistic Polynomial Time (`APP`)**: a set `L`
belongs to `APP enc` when there exist `f ∈ GapP enc`, `g ∈ GapP encBits`, and real constants
`0 ≤ lam < ups ≤ 1` such that `g (1^n) > 0` for all `n`, `ups * g (1^|enc a|) ≤ f a ≤ g (1^|enc a|)`
for `a ∈ L`, and `0 ≤ f a ≤ lam * g (1^|enc a|)` for `a ∉ L`. -/
@[expose]
def APP {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (f : α → ℤ) (g : List Bool → ℤ) (lam ups : ℝ),
    f ∈ GapP enc ∧ g ∈ GapP encBits ∧
    0 ≤ lam ∧ lam < ups ∧ ups ≤ 1 ∧
    (∀ n, 0 < g (List.replicate n true)) ∧
    ∀ a,
      (a ∈ L → ups * (g (List.replicate (enc a).length true) : ℝ) ≤ (f a : ℝ) ∧
        (f a : ℝ) ≤ (g (List.replicate (enc a).length true) : ℝ)) ∧
      (a ∉ L → 0 ≤ (f a : ℝ) ∧
        (f a : ℝ) ≤ lam * (g (List.replicate (enc a).length true) : ℝ))}

/-- Unfolding membership in `PaperLib.Computability.APP`. -/
theorem mem_APP {α : Type} {enc : α ↪ List Bool} {L : Set α} :
    L ∈ APP enc ↔ ∃ (f : α → ℤ) (g : List Bool → ℤ) (lam ups : ℝ),
      f ∈ GapP enc ∧ g ∈ GapP encBits ∧
      0 ≤ lam ∧ lam < ups ∧ ups ≤ 1 ∧
      (∀ n, 0 < g (List.replicate n true)) ∧
      ∀ a,
        (a ∈ L → ups * (g (List.replicate (enc a).length true) : ℝ) ≤ (f a : ℝ) ∧
          (f a : ℝ) ≤ (g (List.replicate (enc a).length true) : ℝ)) ∧
        (a ∉ L → 0 ≤ (f a : ℝ) ∧
          (f a : ℝ) ≤ lam * (g (List.replicate (enc a).length true) : ℝ)) :=
  Iff.rfl

/-- Every `AWPP` language belongs to `APP`, taking `(lam, ups) = (1/3, 2/3)` and dyadic unary
denominator `g y = 2 ^ p(|y|)`. -/
theorem AWPP_subset_APP {α : Type} {enc : α ↪ List Bool} : AWPP enc ⊆ APP enc := by
  rintro L ⟨f, hf, p, hL⟩
  refine ⟨f, fun y ↦ (2 : ℤ) ^ p.eval y.length, 1 / 3, 2 / 3, hf,
    GapP.two_pow_mem (enc := encBits) p, by norm_num, by norm_num, by norm_num,
    fun n ↦ by positivity, fun a ↦ ?_⟩
  obtain ⟨⟨h0, h1⟩, hy, hn⟩ := hL a
  simp only [List.length_replicate, Int.cast_pow, Int.cast_ofNat]
  refine ⟨fun ha ↦ ⟨?_, by exact_mod_cast h1⟩, fun ha ↦ ⟨by exact_mod_cast h0, ?_⟩⟩
  · have hy' : (2 : ℝ) * (2 : ℝ) ^ p.eval (enc a).length ≤ 3 * (f a : ℝ) := by exact_mod_cast hy ha
    linarith
  · have hn' : (3 : ℝ) * (f a : ℝ) ≤ (2 : ℝ) ^ p.eval (enc a).length := by exact_mod_cast hn ha
    linarith

private lemma computableInPolyTime_unaryReplicate {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → ℕ} (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun x ↦ List.replicate (f x) true) enc encBits := by
  simpa only [encUnary_apply] using hf.encoding_comp

/-- `APP` is closed under complementation by replacing `f a` with `g (1^|enc a|) - f a` and
`(lam, ups)` with `(1 - ups, 1 - lam)`. -/
theorem compl_mem_APP {α : Type} {enc : α ↪ List Bool} {L : Set α} (hL : L ∈ APP enc) :
    Lᶜ ∈ APP enc := by
  obtain ⟨f, g, lam, ups, hf, hg, hlam0, hlt, hups1, hgpos, hbounds⟩ := hL
  have hunary : ComputableInPolyTime (fun a : α ↦ List.replicate (enc a).length true)
      enc encBits := computableInPolyTime_unaryReplicate (by fun_prop)
  have hd : (fun a : α ↦ g (List.replicate (enc a).length true)) ∈ GapP enc :=
    GapP.comp_mem hg hunary
  refine ⟨fun a ↦ g (List.replicate (enc a).length true) - f a, g, 1 - ups, 1 - lam,
    GapP.sub_mem' hd hf, hg, by linarith, by linarith, by linarith, hgpos, fun a ↦ ?_⟩
  obtain ⟨hy, hn⟩ := hbounds a
  simp only [Set.mem_compl_iff, not_not, Int.cast_sub]
  refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
  · obtain ⟨h0, hle⟩ := hn ha
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨hge, h1⟩ := hy ha
    exact ⟨by linarith, by linarith⟩

private def bernWeight (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1 - p

private lemma bernWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    0 ≤ bernWeight p b := by
  cases b <;> dsimp [bernWeight] <;> linarith

private lemma sum_bernWeight (p : ℝ) : ∑ b : Bool, bernWeight p b = 1 := by
  simp [bernWeight]

private lemma sum_prod_bernWeight (p : ℝ) (K : ℕ) :
    ∑ ω : Fin K → Bool, ∏ i : Fin K, bernWeight p (ω i) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin K) (b : Bool) ↦ bernWeight p b)]
  simp only [sum_bernWeight, prod_const_one]

private lemma sum_centered_sq_prod_bernWeight (p : ℝ) (K : ℕ) :
    ∑ ω : Fin K → Bool,
        (((univ.filter fun i : Fin K ↦ ω i = true).card : ℝ) - (K : ℝ) * p) ^ 2 *
          ∏ k : Fin K, bernWeight p (ω k) ≤
      (K : ℝ) / 4 := by
  let X : Fin K → (Fin K → Bool) → ℝ := fun i ω ↦ (if ω i then (1 : ℝ) else 0) - p
  have hsum_X (ω : Fin K → Bool) :
      (∑ i : Fin K, X i ω) =
        ((univ.filter fun i : Fin K ↦ ω i = true).card : ℝ) - (K : ℝ) * p := by
    simp only [X, sum_sub_distrib, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hterm (i j : Fin K) :
      ∑ ω : Fin K → Bool, X i ω * X j ω * ∏ k : Fin K, bernWeight p (ω k) =
        if i = j then p * (1 - p) else 0 := by
    by_cases hij : i = j
    · subst hij
      let factor : Fin K → Bool → ℝ := fun k b ↦
        if k = i then ((if b then (1 : ℝ) else 0) - p) ^ 2 * bernWeight p b else bernWeight p b
      have hrew (ω : Fin K → Bool) :
          X i ω * X i ω * ∏ k : Fin K, bernWeight p (ω k) = ∏ k : Fin K, factor k (ω k) := by
        rw [← prod_erase_mul univ _ (mem_univ i), ← prod_erase_mul univ _ (mem_univ i)]
        have heq : ∏ k ∈ univ.erase i, bernWeight p (ω k) =
            ∏ k ∈ univ.erase i, factor k (ω k) :=
          prod_congr rfl fun k hk ↦ by simp only [factor, ne_of_mem_erase hk, ↓reduceIte]
        rw [heq]
        simp only [factor, ↓reduceIte, X]
        ring
      simp_rw [hrew]
      rw [← Fintype.prod_sum factor, ← prod_erase_mul univ _ (mem_univ i)]
      have herase : ∏ k ∈ univ.erase i, ∑ b : Bool, factor k b = 1 :=
        prod_eq_one fun k hk ↦ by
          simp only [factor, ne_of_mem_erase hk, ↓reduceIte, sum_bernWeight]
      have hdiag : ∑ b : Bool, factor i b = p * (1 - p) := by
        simp [factor, bernWeight]
        ring
      rw [herase, one_mul, hdiag]
      simp
    · let factor : Fin K → Bool → ℝ := fun k b ↦
        if k = i then ((if b then (1 : ℝ) else 0) - p) * bernWeight p b
        else if k = j then ((if b then (1 : ℝ) else 0) - p) * bernWeight p b
        else bernWeight p b
      have hji : j ≠ i := Ne.symm hij
      have hrew (ω : Fin K → Bool) :
          X i ω * X j ω * ∏ k : Fin K, bernWeight p (ω k) = ∏ k : Fin K, factor k (ω k) := by
        have hj_mem : j ∈ univ.erase i := mem_erase.mpr ⟨hji, mem_univ j⟩
        rw [← prod_erase_mul univ _ (mem_univ i), ← prod_erase_mul (univ.erase i) _ hj_mem]
        rw [← prod_erase_mul univ (fun k ↦ factor k (ω k)) (mem_univ i),
          ← prod_erase_mul (univ.erase i) (fun k ↦ factor k (ω k)) hj_mem]
        have heq : ∏ k ∈ (univ.erase i).erase j, bernWeight p (ω k) =
            ∏ k ∈ (univ.erase i).erase j, factor k (ω k) :=
          prod_congr rfl fun k hk ↦ by
            have hkj : k ≠ j := (mem_erase.mp hk).1
            have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
            simp only [factor, hki, hkj, ↓reduceIte]
        rw [heq]
        simp only [factor, ↓reduceIte, hji, X]
        ring
      simp_rw [hrew]
      rw [← Fintype.prod_sum factor]
      simp only [hij, ↓reduceIte]
      refine prod_eq_zero (mem_univ i) ?_
      simp [factor, bernWeight]
      ring
  have hexpand :
      ∑ ω : Fin K → Bool,
          (((univ.filter fun i : Fin K ↦ ω i = true).card : ℝ) - (K : ℝ) * p) ^ 2 *
            ∏ k : Fin K, bernWeight p (ω k) =
        (K : ℝ) * (p * (1 - p)) := by
    simp_rw [← hsum_X, sq, sum_mul, mul_sum]
    rw [sum_comm]
    simp_rw [sum_mul]
    calc
      ∑ i : Fin K, ∑ ω : Fin K → Bool, ∑ j : Fin K,
          X i ω * X j ω * ∏ k : Fin K, bernWeight p (ω k)
        = ∑ i : Fin K, ∑ j : Fin K, ∑ ω : Fin K → Bool,
            X i ω * X j ω * ∏ k : Fin K, bernWeight p (ω k) :=
          sum_congr rfl fun _ _ ↦ sum_comm
      _ = ∑ i : Fin K, ∑ j : Fin K, if i = j then p * (1 - p) else 0 :=
          sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ hterm i j
      _ = (K : ℝ) * (p * (1 - p)) := by simp
  rw [hexpand]
  have hp_quarter : p * (1 - p) ≤ 1 / 4 := by nlinarith [(sq_nonneg (p - 1 / 2))]
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  nlinarith

private def thresholdPoly (K t : ℕ) (g D : ℤ) : ℤ :=
  ∑ ω : Fin K → Bool with t ≤ (univ.filter fun i : Fin K ↦ ω i = true).card,
    ∏ i : Fin K, if ω i then g else D - g

private lemma thresholdPoly_mem_GapP {α : Type} {enc : α ↪ List Bool} (K t : ℕ)
    {f d : α → ℤ} (hf : f ∈ GapP enc) (hd : d ∈ GapP enc) :
    (fun a ↦ thresholdPoly K t (f a) (d a)) ∈ GapP enc := by
  have hprod (ω : Fin K → Bool) :
      (fun a ↦ ∏ i : Fin K, if ω i then f a else d a - f a) ∈ GapP enc := by
    convert GapP.prod_mem (enc := enc) (univ : Finset (Fin K))
      (g := fun i a ↦ if ω i then f a else d a - f a)
      (fun i _ ↦ by
        by_cases hω : ω i = true <;> simp only [hω, ↓reduceIte]
        · exact hf
        · exact GapP.sub_mem' hd hf) using 1
    ext a
    simp
  convert GapP.sum_mem (enc := enc)
    (univ.filter fun ω : Fin K → Bool ↦ t ≤ (univ.filter fun i : Fin K ↦ ω i = true).card)
    (g := fun ω a ↦ ∏ i : Fin K, if ω i then f a else d a - f a)
    (fun ω _ ↦ hprod ω) using 1
  ext a
  simp [thresholdPoly]

private lemma thresholdPoly_cast_eq (K t : ℕ) (g D : ℤ) (hD : 0 < D) :
    (thresholdPoly K t g D : ℝ) =
      (D : ℝ) ^ K *
        ∑ ω : Fin K → Bool with t ≤ (univ.filter fun i : Fin K ↦ ω i = true).card,
          ∏ i : Fin K, bernWeight ((g : ℝ) / (D : ℝ)) (ω i) := by
  have hD_ne : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [thresholdPoly, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun ω _ ↦ ?_
  rw [Int.cast_prod, ← Fin.prod_const K (D : ℝ), ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  cases ω i <;> simp [bernWeight] <;> field_simp [hD_ne]

/-- **Constant-gap threshold amplification for `APP`**: every language `L ∈ APP enc` admits an
`APP` witness normalized to completeness `2/3` and soundness `1/3`, i.e., `f₁ ∈ GapP enc` and
`g₁ ∈ GapP encBits` with `g₁ (1^n) > 0`, `0 ≤ f₁ a ≤ g₁ (1^|enc a|)`, `2 * g₁ (1^|enc a|) ≤ 3 * f₁
a`
on `L`, and `3 * f₁ a ≤ g₁ (1^|enc a|)` outside `L`. -/
theorem exists_APP_gap_two_thirds {α : Type} {enc : α ↪ List Bool} {L : Set α}
    (hL : L ∈ APP enc) :
    ∃ (f₁ : α → ℤ) (g₁ : List Bool → ℤ),
      f₁ ∈ GapP enc ∧ g₁ ∈ GapP encBits ∧
      (∀ n, 0 < g₁ (List.replicate n true)) ∧
      ∀ a,
        let D := g₁ (List.replicate (enc a).length true)
        (0 ≤ f₁ a ∧ f₁ a ≤ D) ∧
          (a ∈ L → 2 * D ≤ 3 * f₁ a) ∧
          (a ∉ L → 3 * f₁ a ≤ D) := by
  obtain ⟨f, g, lam, ups, hf, hg, hlam0, hlt, hups1, hgpos, hbounds⟩ := hL
  -- Step 1: Choose constant trial count `K = M ^ 2` and integer threshold `t` separating `lam` and
  -- `ups`.
  let δ : ℝ := (ups - lam) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let μ : ℝ := (ups + lam) / 2
  have hμ0 : 0 ≤ μ := by dsimp [μ]; linarith
  let M : ℕ := max 4 ⌈3 / δ⌉₊
  let K : ℕ := M ^ 2
  let t : ℕ := ⌊(K : ℝ) * μ⌋₊ + 1
  have hM4 : 4 ≤ M := le_max_left _ _
  have hMδ : 3 ≤ (M : ℝ) * δ := by
    have hceil : 3 / δ ≤ (M : ℝ) :=
      (Nat.le_ceil (3 / δ)).trans (by exact_mod_cast le_max_right 4 ⌈3 / δ⌉₊)
    exact (div_le_iff₀ hδ).mp hceil
  have hKδ : 2 * (M : ℝ) ≤ (K : ℝ) * δ - 1 := by
    have hM_real : (4 : ℝ) ≤ M := by exact_mod_cast hM4
    have hK_eq : (K : ℝ) = (M : ℝ) * (M : ℝ) := by dsimp [K]; push_cast; ring
    rw [hK_eq]
    nlinarith
  have hsq_bound : 4 * (K : ℝ) ≤ ((K : ℝ) * δ - 1) ^ 2 := by
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have hK_eq : (K : ℝ) = (M : ℝ) ^ 2 := by dsimp [K]; push_cast; rfl
    have hmul : 0 ≤ ((K : ℝ) * δ - 1 - 2 * (M : ℝ)) * ((K : ℝ) * δ - 1 + 2 * (M : ℝ)) :=
      mul_nonneg (by linarith) (by linarith)
    rw [hK_eq] at hmul ⊢
    linarith
  have ht_gt : (K : ℝ) * μ < t := by
    dsimp [t]
    exact_mod_cast Nat.lt_floor_add_one ((K : ℝ) * μ)
  have ht_le : (t : ℝ) ≤ (K : ℝ) * μ + 1 := by
    dsimp [t]
    push_cast
    linarith [Nat.floor_le (mul_nonneg (Nat.cast_nonneg K) hμ0)]
  -- Step 2: Construct `f₁` and `g₁` in `GapP`.
  have hunary : ComputableInPolyTime (fun a : α ↦ List.replicate (enc a).length true)
      enc encBits := computableInPolyTime_unaryReplicate (by fun_prop)
  have hd : (fun a : α ↦ g (List.replicate (enc a).length true)) ∈ GapP enc :=
    GapP.comp_mem hg hunary
  let f₁ : α → ℤ := fun a ↦ thresholdPoly K t (f a) (g (List.replicate (enc a).length true))
  let g₁ : List Bool → ℤ := fun y ↦ g y ^ K
  have hf₁ : f₁ ∈ GapP enc := thresholdPoly_mem_GapP K t hf hd
  have hg₁ : g₁ ∈ GapP encBits := GapP.pow_mem hg K
  have hg₁_pos (n : ℕ) : 0 < g₁ (List.replicate n true) := pow_pos (hgpos n) K
  refine ⟨f₁, g₁, hf₁, hg₁, hg₁_pos, fun a ↦ ?_⟩
  -- Step 3: Apply the Chebyshev variance bound on `Fin K → Bool` at `p = f a / g(1^n)`.
  set D₀ : ℤ := g (List.replicate (enc a).length true)
  have hD₀ : 0 < D₀ := hgpos (enc a).length
  have hD₀_real : (0 : ℝ) < D₀ := by exact_mod_cast hD₀
  obtain ⟨hy_a, hn_a⟩ := hbounds a
  have hf_bounds : (0 : ℝ) ≤ (f a : ℝ) ∧ (f a : ℝ) ≤ (D₀ : ℝ) := by
    by_cases ha : a ∈ L
    · obtain ⟨hge, hle⟩ := hy_a ha
      exact ⟨le_trans (mul_nonneg (by linarith) hD₀_real.le) hge, hle⟩
    · obtain ⟨hge, hle⟩ := hn_a ha
      exact ⟨hge, le_trans hle (by nlinarith)⟩
  let p : ℝ := (f a : ℝ) / (D₀ : ℝ)
  have hp0 : 0 ≤ p := div_nonneg hf_bounds.1 hD₀_real.le
  have hp1 : p ≤ 1 := (div_le_one hD₀_real).mpr hf_bounds.2
  let good : Finset (Fin K → Bool) :=
    univ.filter fun ω : Fin K → Bool ↦ t ≤ (univ.filter fun i : Fin K ↦ ω i = true).card
  let bad : Finset (Fin K → Bool) :=
    univ.filter fun ω : Fin K → Bool ↦ ¬ t ≤ (univ.filter fun i : Fin K ↦ ω i = true).card
  have hsplit : (∑ ω ∈ good, ∏ k : Fin K, bernWeight p (ω k)) +
      (∑ ω ∈ bad, ∏ k : Fin K, bernWeight p (ω k)) = 1 := by
    simpa only [good, bad, sum_bernWeight] using
      (sum_filter_add_sum_filter_not (univ : Finset (Fin K → Bool))
        (fun ω : Fin K → Bool ↦ t ≤ (univ.filter fun i : Fin K ↦ ω i = true).card)
        (fun ω ↦ ∏ k : Fin K, bernWeight p (ω k))).trans (sum_prod_bernWeight p K)
  have hP_nonneg (ω : Fin K → Bool) : 0 ≤ ∏ k : Fin K, bernWeight p (ω k) :=
    prod_nonneg fun _ _ ↦ bernWeight_nonneg hp0 hp1 _
  have hgood_nonneg : 0 ≤ ∑ ω ∈ good, ∏ k : Fin K, bernWeight p (ω k) :=
    sum_nonneg fun ω _ ↦ hP_nonneg ω
  have hbad_nonneg : 0 ≤ ∑ ω ∈ bad, ∏ k : Fin K, bernWeight p (ω k) :=
    sum_nonneg fun ω _ ↦ hP_nonneg ω
  have hgood_le_one : ∑ ω ∈ good, ∏ k : Fin K, bernWeight p (ω k) ≤ 1 := by linarith
  have hcast_f₁ : (f₁ a : ℝ) =
      ((D₀ : ℝ) ^ K) * ∑ ω ∈ good, ∏ k : Fin K, bernWeight p (ω k) :=
    thresholdPoly_cast_eq K t (f a) D₀ hD₀
  have hD₁_pos : (0 : ℝ) < (D₀ : ℝ) ^ K := pow_pos hD₀_real K
  have hvar := sum_centered_sq_prod_bernWeight p K
  have hK_pos : (0 : ℝ) < K := by
    have : 0 < K := by dsimp [K]; positivity
    exact_mod_cast this
  dsimp only [g₁]
  refine ⟨⟨?_, ?_⟩, fun ha ↦ ?_, fun ha ↦ ?_⟩
  · have : (0 : ℝ) ≤ (f₁ a : ℝ) := by rw [hcast_f₁]; exact mul_nonneg hD₁_pos.le hgood_nonneg
    exact_mod_cast this
  · have : (f₁ a : ℝ) ≤ ((D₀ ^ K : ℤ) : ℝ) := by
      rw [hcast_f₁, Int.cast_pow]
      nlinarith
    exact_mod_cast this
  · have hp_ge : ups ≤ p := (le_div_iff₀ hD₀_real).mpr (hy_a ha).1
    have hbad_cheb : 4 * (K : ℝ) * ∑ ω ∈ bad, ∏ k : Fin K, bernWeight p (ω k) ≤ (K : ℝ) / 4 := by
      rw [mul_sum]
      refine (sum_le_sum fun ω hω ↦ ?_).trans
        ((sum_le_sum_of_subset_of_nonneg (subset_univ bad) fun _ _ _ ↦
          mul_nonneg (sq_nonneg _) (hP_nonneg _)).trans hvar)
      have hlt_t : (univ.filter fun i : Fin K ↦ ω i = true).card < t :=
        not_le.mp (mem_filter.mp hω).2
      have hle_t : ((univ.filter fun i : Fin K ↦ ω i = true).card : ℝ) + 1 ≤ t := by
        exact_mod_cast hlt_t
      have hups_eq : ups = μ + δ := by dsimp [μ, δ]; ring
      have hdiff : (K : ℝ) * δ - 1 ≤
          (K : ℝ) * p - ((univ.filter fun i : Fin K ↦ ω i = true).card : ℝ) := by
        nlinarith
      have hsq : 4 * (K : ℝ) ≤
          (((univ.filter fun i : Fin K ↦ ω i = true).card : ℝ) - (K : ℝ) * p) ^ 2 := by
        refine hsq_bound.trans ?_
        have h0 : 0 ≤ (K : ℝ) * δ - 1 := by linarith [Nat.cast_nonneg (α := ℝ) M]
        nlinarith
      exact mul_le_mul_of_nonneg_right hsq (hP_nonneg ω)
    have hbad_le : ∑ ω ∈ bad, ∏ k : Fin K, bernWeight p (ω k) ≤ 1 / 3 := by nlinarith
    have hgood_ge : 2 / 3 ≤ ∑ ω ∈ good, ∏ k : Fin K, bernWeight p (ω k) := by linarith
    have hgoal : (2 : ℝ) * ((D₀ ^ K : ℤ) : ℝ) ≤ 3 * (f₁ a : ℝ) := by
      rw [hcast_f₁, Int.cast_pow]
      nlinarith
    exact_mod_cast hgoal
  · have hp_le : p ≤ lam := (div_le_iff₀ hD₀_real).mpr (hn_a ha).2
    have hgood_cheb :
        4 * (K : ℝ) * ∑ ω ∈ good, ∏ k : Fin K, bernWeight p (ω k) ≤ (K : ℝ) / 4 := by
      rw [mul_sum]
      refine (sum_le_sum fun ω hω ↦ ?_).trans
        ((sum_le_sum_of_subset_of_nonneg (subset_univ good) fun _ _ _ ↦
          mul_nonneg (sq_nonneg _) (hP_nonneg _)).trans hvar)
      have hge_t : (t : ℝ) ≤ ((univ.filter fun i : Fin K ↦ ω i = true).card : ℝ) := by
        exact_mod_cast (mem_filter.mp hω).2
      have hlam_eq : lam = μ - δ := by dsimp [μ, δ]; ring
      have hdiff : (K : ℝ) * δ - 1 ≤
          ((univ.filter fun i : Fin K ↦ ω i = true).card : ℝ) - (K : ℝ) * p := by
        nlinarith
      have hsq : 4 * (K : ℝ) ≤
          (((univ.filter fun i : Fin K ↦ ω i = true).card : ℝ) - (K : ℝ) * p) ^ 2 := by
        refine hsq_bound.trans ?_
        have h0 : 0 ≤ (K : ℝ) * δ - 1 := by linarith [Nat.cast_nonneg (α := ℝ) M]
        nlinarith
      exact mul_le_mul_of_nonneg_right hsq (hP_nonneg ω)
    have hgood_le : ∑ ω ∈ good, ∏ k : Fin K, bernWeight p (ω k) ≤ 1 / 3 := by nlinarith
    have hgoal : 3 * (f₁ a : ℝ) ≤ ((D₀ ^ K : ℤ) : ℝ) := by
      rw [hcast_f₁, Int.cast_pow]
      nlinarith
    exact_mod_cast hgoal

/-- Every `APP` language belongs to `PP`: after normalizing the promise gap to `(1/3, 2/3)`,
`2 * f₁ a - g₁ (1^|enc a|)` is positive precisely on members of `L`. -/
theorem APP_subset_PP {α : Type} {enc : α ↪ List Bool} : APP enc ⊆ PP enc := by
  intro L hL
  obtain ⟨f₁, g₁, hf₁, hg₁, hg₁_pos, hbounds⟩ := exists_APP_gap_two_thirds hL
  have hunary : ComputableInPolyTime (fun a : α ↦ List.replicate (enc a).length true)
      enc encBits := computableInPolyTime_unaryReplicate (by fun_prop)
  have hd : (fun a : α ↦ g₁ (List.replicate (enc a).length true)) ∈ GapP enc :=
    GapP.comp_mem hg₁ hunary
  refine mem_PP_iff_exists_GapP.mpr
    ⟨fun a ↦ (f₁ a + f₁ a) - g₁ (List.replicate (enc a).length true),
      GapP.sub_mem' (GapP.add_mem hf₁ hf₁) hd, fun a ↦ ?_⟩
  have hpos := hg₁_pos (enc a).length
  obtain ⟨_, hy, hn⟩ := hbounds a
  by_cases ha : a ∈ L
  · exact iff_of_true ha (by linarith [hy ha])
  · exact iff_of_false ha (by linarith [hn ha])

/-! ### 2. Arbitrary-denominator majority amplification and Fenner's `PP`-lowness of `APP` -/

private lemma eight_ninths_six_pow_le (e : ℕ) :
    ((8 : ℝ) / 9) ^ (6 * e) ≤ ((2 : ℝ) ^ e)⁻¹ := by
  rw [pow_mul, ← inv_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num : ((8 : ℝ) / 9) ^ 6 ≤ 2⁻¹) e

private lemma majorityPolynomial_cast_eq_bernWeight {g D : ℤ} (hD : 0 < D) (R : ℕ) :
    (AWPPAmplification.majorityPolynomial g D R : ℝ) =
      (D : ℝ) ^ (2 * R) *
        ∑ w : Fin (2 * R) → Bool with
          R < (univ.filter fun i : Fin (2 * R) ↦ w i = true).card,
          ∏ i : Fin (2 * R), bernWeight ((g : ℝ) / (D : ℝ)) (w i) := by
  have hD_ne : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hcount (w : Fin (2 * R) → Bool) :
      (List.ofFn w).countP id = (univ.filter fun i : Fin (2 * R) ↦ w i = true).card := by
    rw [List.countP_ofFn]
    rfl
  rw [AWPPAmplification.majorityPolynomial, Int.cast_sum, sum_filter, mul_sum]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [hcount]
  split_ifs with hw
  · set k := (univ.filter fun i : Fin (2 * R) ↦ w i = true).card
    have hcompl : k + (univ.filter fun i : Fin (2 * R) ↦ ¬ w i = true).card = 2 * R := by
      simpa using card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * R))))
        (fun i ↦ w i = true)
    have hprod : ∏ i : Fin (2 * R), ((D : ℝ) * bernWeight ((g : ℝ) / (D : ℝ)) (w i)) =
        (g : ℝ) ^ k * ((D : ℝ) - (g : ℝ)) ^ (2 * R - k) := by
      have hstep (i : Fin (2 * R)) : (D : ℝ) * bernWeight ((g : ℝ) / (D : ℝ)) (w i) =
          if w i = true then (g : ℝ) else (D : ℝ) - (g : ℝ) := by
        cases w i <;> simp [bernWeight] <;> field_simp [hD_ne]
      simp_rw [hstep]
      rw [prod_ite, prod_const, prod_const]
      congr 2
      omega
    rw [← Fin.prod_const (2 * R) (D : ℝ), ← prod_mul_distrib, hprod]
    push_cast
    rfl
  · simp

/-- **Majority-polynomial bounds for arbitrary positive integer denominators**: if `0 < D` and
`0 ≤ g ≤ D`, then `H = majorityPolynomial g D (6 * e)` satisfies `0 ≤ H ≤ D ^ (12 * e)` and achieves
error at most `2 ^ (-e)` against `D ^ (12 * e)` from any `(1/3, 2/3)` promise gap. -/
theorem majorityPolynomial_bounds_of_pos {g D : ℤ} {e : ℕ}
    (hD : 0 < D) (h0 : 0 ≤ g) (h1 : g ≤ D) :
    let H := AWPPAmplification.majorityPolynomial g D (6 * e)
    let M := D ^ (12 * e)
    (0 ≤ H ∧ H ≤ M) ∧
      (2 * D ≤ 3 * g → (2 : ℤ) ^ e * (M - H) ≤ M) ∧
      (3 * g ≤ D → (2 : ℤ) ^ e * H ≤ M) := by
  have hD_real : (0 : ℝ) < D := by exact_mod_cast hD
  let p : ℝ := (g : ℝ) / (D : ℝ)
  have hp0 : 0 ≤ p := div_nonneg (by exact_mod_cast h0) hD_real.le
  have hp1 : p ≤ 1 := (div_le_one hD_real).mpr (by exact_mod_cast h1)
  have hq : ∀ b : Bool, 0 ≤ bernWeight p b := bernWeight_nonneg hp0 hp1
  have hqsum : ∑ b : Bool, bernWeight p b = 1 := sum_bernWeight p
  set R := 6 * e
  have h12 : 2 * R = 12 * e := by dsimp [R]; ring
  have hM_pos : (0 : ℝ) < (D : ℝ) ^ (2 * R) := pow_pos hD_real (2 * R)
  have hcast := majorityPolynomial_cast_eq_bernWeight (g := g) hD R
  let majSet : Finset (Fin (2 * R) → Bool) :=
    univ.filter fun w : Fin (2 * R) → Bool ↦
      R < (univ.filter fun i : Fin (2 * R) ↦ w i = true).card
  let minSet : Finset (Fin (2 * R) → Bool) :=
    univ.filter fun w : Fin (2 * R) → Bool ↦
      ¬ R < (univ.filter fun i : Fin (2 * R) ↦ w i = true).card
  have hsplit : (∑ w ∈ majSet, ∏ i, bernWeight p (w i)) +
      (∑ w ∈ minSet, ∏ i, bernWeight p (w i)) = 1 := by
    simpa only [majSet, minSet] using
      (sum_filter_add_sum_filter_not (univ : Finset (Fin (2 * R) → Bool))
        (fun w : Fin (2 * R) → Bool ↦ R < (univ.filter fun i ↦ w i = true).card)
        (fun w ↦ ∏ i, bernWeight p (w i))).trans (sum_prod_bernWeight p (2 * R))
  have hmaj_nonneg : 0 ≤ ∑ w ∈ majSet, ∏ i, bernWeight p (w i) :=
    sum_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ hq _
  have hmin_nonneg : 0 ≤ ∑ w ∈ minSet, ∏ i, bernWeight p (w i) :=
    sum_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ hq _
  have h2e_pos : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
  dsimp only
  rw [← h12]
  refine ⟨⟨?_, ?_⟩, fun hy ↦ ?_, fun hn ↦ ?_⟩
  · have : (0 : ℝ) ≤ (AWPPAmplification.majorityPolynomial g D R : ℝ) := by
      rw [hcast]
      exact mul_nonneg hM_pos.le hmaj_nonneg
    exact_mod_cast this
  · have : (AWPPAmplification.majorityPolynomial g D R : ℝ) ≤ ((D ^ (2 * R) : ℤ) : ℝ) := by
      rw [hcast, Int.cast_pow]
      nlinarith
    exact_mod_cast this
  · have hp_yes : 2 ≤ 3 * ∑ b ∈ ({true} : Finset Bool), bernWeight p b := by
      simp only [sum_singleton, bernWeight, ↓reduceIte, p, ← mul_div_assoc, le_div_iff₀ hD_real]
      exact_mod_cast hy
    have htail := sum_prod_le_of_card_filter_le (bernWeight p) hq hqsum ({true} : Finset Bool)
      hp_yes R
    have hmin_eq : minSet =
        univ.filter (fun w : Fin (2 * R) → Bool ↦
          (univ.filter fun i ↦ w i ∈ ({true} : Finset Bool)).card ≤ R) := by
      ext w
      simp [minSet]
    rw [← hmin_eq] at htail
    have htail2 : ∑ w ∈ minSet, ∏ i, bernWeight p (w i) ≤ ((2 : ℝ) ^ e)⁻¹ :=
      htail.trans (eight_ninths_six_pow_le e)
    have hmul : (2 : ℝ) ^ e * ∑ w ∈ minSet, ∏ i, bernWeight p (w i) ≤ 1 :=
      (mul_le_mul_of_nonneg_left htail2 h2e_pos.le).trans_eq (mul_inv_cancel₀ h2e_pos.ne')
    have hgoal : (2 : ℝ) ^ e * (((D ^ (2 * R) : ℤ) : ℝ) -
        (AWPPAmplification.majorityPolynomial g D R : ℝ)) ≤ ((D ^ (2 * R) : ℤ) : ℝ) := by
      rw [hcast, Int.cast_pow]
      have hsub : (D : ℝ) ^ (2 * R) - (D : ℝ) ^ (2 * R) * ∑ w ∈ majSet, ∏ i, bernWeight p (w i) =
          (D : ℝ) ^ (2 * R) * ∑ w ∈ minSet, ∏ i, bernWeight p (w i) := by nlinarith
      rw [hsub]
      nlinarith
    exact_mod_cast hgoal
  · have hp_no : 2 ≤ 3 * ∑ b ∈ ({false} : Finset Bool), bernWeight p b := by
      simp only [sum_singleton, bernWeight, Bool.false_eq_true, ↓reduceIte, p]
      have hn' : (3 : ℝ) * g ≤ D := by exact_mod_cast hn
      have hsub : 3 * (1 - (g : ℝ) / D) = (3 * ((D : ℝ) - g)) / D := by
        field_simp [hD_real.ne']
      rw [hsub, le_div_iff₀ hD_real]
      linarith
    have htail := sum_prod_le_of_card_filter_le (bernWeight p) hq hqsum ({false} : Finset Bool)
      hp_no R
    have hmaj_sub : majSet ⊆
        univ.filter (fun w : Fin (2 * R) → Bool ↦
          (univ.filter fun i ↦ w i ∈ ({false} : Finset Bool)).card ≤ R) := by
      intro w hw
      simp only [majSet, mem_filter, mem_univ, true_and, mem_singleton] at hw ⊢
      have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * R))))
        (fun i ↦ w i = true)
      simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at hc
      omega
    have htail2 : ∑ w ∈ majSet, ∏ i, bernWeight p (w i) ≤ ((2 : ℝ) ^ e)⁻¹ :=
      ((sum_le_sum_of_subset_of_nonneg hmaj_sub fun _ _ _ ↦ prod_nonneg fun _ _ ↦ hq _).trans
        htail).trans (eight_ninths_six_pow_le e)
    have hmul : (2 : ℝ) ^ e * ∑ w ∈ majSet, ∏ i, bernWeight p (w i) ≤ 1 :=
      (mul_le_mul_of_nonneg_left htail2 h2e_pos.le).trans_eq (mul_inv_cancel₀ h2e_pos.ne')
    have hgoal : (2 : ℝ) ^ e * (AWPPAmplification.majorityPolynomial g D R : ℝ) ≤
        ((D ^ (2 * R) : ℤ) : ℝ) := by
      rw [hcast, Int.cast_pow]
      nlinarith
    exact_mod_cast hgoal

/-- **Fenner's product-denominator `GapP` query weights for `APP` (Fenner 2003, Theorem 4.2)**:
for any `A ∈ APP encBits` and polynomial-time unary bounds `T, e : α → ℕ`, there exist a common
per-instance positive denominator `D ∈ GapP enc` (`D a = ∏_{i ≤ T a} g₁(1^i)^(12 * e a)`) and
amplified request numerators `H ∈ GapP (encPair enc encBits)` achieving error at most `2 ^ (-e a)`
on all queries truncated to length `T a`. -/
theorem exists_APP_queryWeights {α : Type} {enc : α ↪ List Bool} {A : Set (List Bool)}
    (hA : A ∈ APP encBits) {T e : α → ℕ}
    (hT : ComputableInPolyTime T enc encUnary)
    (he : ComputableInPolyTime e enc encUnary) :
    ∃ D ∈ GapP enc, ∃ H ∈ GapP (encPair enc encBits),
      (∀ a, 0 < D a) ∧
      ∀ a w,
        (0 ≤ H (a, w) ∧ H (a, w) ≤ D a) ∧
          (w.take (T a) ∈ A → (2 : ℤ) ^ e a * (D a - H (a, w)) ≤ D a) ∧
          (w.take (T a) ∉ A → (2 : ℤ) ^ e a * H (a, w) ≤ D a) := by
  obtain ⟨f₁, g₁, hf₁, hg₁, hg₁_pos, hbounds⟩ := exists_APP_gap_two_thirds hA
  let query : α × List Bool → List Bool := fun x ↦ x.2.take (T x.1)
  have hquery : ComputableInPolyTime query (encPair enc encBits) encBits := by
    dsimp [query]; fun_prop
  have hqUnary : ComputableInPolyTime
      (fun x : α × List Bool ↦ List.replicate (query x).length true)
      (encPair enc encBits) encBits :=
    computableInPolyTime_unaryReplicate (by dsimp [query]; fun_prop)
  let H₀ : α × List Bool → ℤ := fun x ↦
    AWPPAmplification.majorityPolynomial (f₁ (query x))
      (g₁ (List.replicate (query x).length true)) (6 * e x.1)
  have hH₀ : H₀ ∈ GapP (encPair enc encBits) :=
    AWPPAmplification.majorityPolynomial_mem
      (GapP.comp_mem hf₁ hquery) (GapP.comp_mem hg₁ hqUnary) (by fun_prop)
  -- Common per-instance product denominator `D a = ∏_{i < T a + 1} g₁(1^i)^(12 * e a)`.
  let factor : α × ℕ → ℤ := fun p ↦ (g₁ (List.replicate p.2 true)) ^ (12 * e p.1)
  have hfactor : factor ∈ GapP (encPair enc encUnary) := by
    refine GapP.pow_mem_polyTime
      (GapP.comp_mem hg₁ (computableInPolyTime_unaryReplicate (by fun_prop)))
      (by fun_prop)
  let D : α → ℤ := fun a ↦ ∏ i ∈ range (T a + 1), factor (a, i)
  have hD : D ∈ GapP enc := GapP.prod_range_mem hfactor (by fun_prop)
  have hD_pos (a : α) : 0 < D a :=
    prod_pos fun i _ ↦ pow_pos (hg₁_pos i) _
  -- Padding product omitting `i = (query x).length`.
  let padFactor : (α × List Bool) × ℕ → ℤ := fun p ↦
    if p.2 = (query p.1).length then 1 else factor (p.1.1, p.2)
  have hpadFactor : padFactor ∈ GapP (encPair (encPair enc encBits) encUnary) := by
    have hcond : ComputableInPolyTime
        (fun p : (α × List Bool) × ℕ ↦ decide (p.2 = (query p.1).length))
        (encPair (encPair enc encBits) encUnary) encBool := by dsimp [query]; fun_prop
    have hproj : ComputableInPolyTime (fun p : (α × List Bool) × ℕ ↦ (p.1.1, p.2))
        (encPair (encPair enc encBits) encUnary) (encPair enc encUnary) := by fun_prop
    convert GapP.ite_mem hcond GapP.one_mem (GapP.comp_mem hfactor hproj) using 1
    ext p
    simp [padFactor]
  let Pad : α × List Bool → ℤ := fun x ↦ ∏ i ∈ range (T x.1 + 1), padFactor (x, i)
  have hPad : Pad ∈ GapP (encPair enc encBits) :=
    GapP.prod_range_mem hpadFactor (by fun_prop)
  let H : α × List Bool → ℤ := fun x ↦ H₀ x * Pad x
  have hH : H ∈ GapP (encPair enc encBits) := GapP.mul_mem hH₀ hPad
  refine ⟨D, hD, H, hH, hD_pos, fun a w ↦ ?_⟩
  let q := query (a, w)
  have hq_lt : q.length < T a + 1 := Nat.lt_succ_of_le (List.length_take_le (T a) w)
  have hPad_pos : 0 < Pad (a, w) := by
    refine prod_pos fun i _ ↦ ?_
    dsimp [padFactor, factor]
    split_ifs
    · norm_num
    · exact pow_pos (hg₁_pos i) _
  have hD_split : D a = factor (a, q.length) * Pad (a, w) := by
    dsimp [D, Pad]
    rw [← mul_prod_erase (range (T a + 1)) (fun i ↦ factor (a, i)) (mem_range.mpr hq_lt),
      ← mul_prod_erase (range (T a + 1)) (fun i ↦ padFactor ((a, w), i)) (mem_range.mpr hq_lt)]
    have hself : padFactor ((a, w), q.length) = 1 := by simp [padFactor, q]
    have hrest : ∏ i ∈ (range (T a + 1)).erase q.length, factor (a, i) =
        ∏ i ∈ (range (T a + 1)).erase q.length, padFactor ((a, w), i) :=
      prod_congr rfl fun i hi ↦ by simp [padFactor, q, ne_of_mem_erase hi]
    rw [hself, one_mul, hrest]
  obtain ⟨hb_q, hy_q, hn_q⟩ := hbounds q
  simp only [encBits_apply] at hb_q hy_q hn_q
  obtain ⟨hb_maj, hy_maj, hn_maj⟩ :=
    majorityPolynomial_bounds_of_pos (e := e a) (hg₁_pos q.length) hb_q.1 hb_q.2
  dsimp only [H]
  rw [hD_split]
  refine ⟨⟨mul_nonneg hb_maj.1 hPad_pos.le,
      mul_le_mul_of_nonneg_right hb_maj.2 hPad_pos.le⟩, fun ha ↦ ?_, fun ha ↦ ?_⟩
  · calc
      (2 : ℤ) ^ e a * (factor (a, q.length) * Pad (a, w) - H₀ (a, w) * Pad (a, w))
        = (2 : ℤ) ^ e a * (factor (a, q.length) - H₀ (a, w)) * Pad (a, w) := by ring
      _ ≤ factor (a, q.length) * Pad (a, w) :=
          mul_le_mul_of_nonneg_right (hy_maj (hy_q ha)) hPad_pos.le
  · calc
      (2 : ℤ) ^ e a * (H₀ (a, w) * Pad (a, w))
        = ((2 : ℤ) ^ e a * H₀ (a, w)) * Pad (a, w) := by ring
      _ ≤ factor (a, q.length) * Pad (a, w) :=
          mul_le_mul_of_nonneg_right (hn_maj (hn_q ha)) hPad_pos.le

private theorem answerStep_take_iterate_app {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (g : List Bool → Bool)
    (input : List Bool) (T n : ℕ) (hn : n ≤ T) :
    (machine.answerStep (fun q ↦ [g (q.2.take T)]))^[n]
        (FiniteConfig.init machine.initial input) =
      (machine.answerStep (fun q ↦ [g q.2]))^[n]
        (FiniteConfig.init machine.initial input) := by
  have hspace (i : ℕ) : FiniteConfig.SpaceBound input.length i 1
      ((machine.answerStep (fun q ↦ [g q.2]))^[i]
        (FiniteConfig.init machine.initial input)) := by
    induction i with
    | zero => exact FiniteConfig.spaceBound_init _ _ _
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact machine.spaceBound_answerStep g ih
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega),
      machine.answerStep_bit (fun w ↦ g (w.take T)), machine.answerStep_bit g,
      List.take_of_length_le ((machine.length_pendingRequest_le (hspace n)).trans (by omega))]

private theorem weightedReplay_error_general {α : Type} {A : Set (List Bool)}
    {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit)
    (input : α → List Bool) (T : α → ℕ) (D : α → ℤ) (H : α × List Bool → ℤ)
    (a : α) (e : ℕ) (hDa : 0 ≤ D a)
    (hw : ∀ w,
      (0 ≤ H (a, w) ∧ H (a, w) ≤ D a) ∧
        (w.take (T a) ∈ A → (2 : ℤ) ^ e * (D a - H (a, w)) ≤ D a) ∧
        (w.take (T a) ∉ A → (2 : ℤ) ^ e * H (a, w) ≤ D a)) :
    (2 : ℤ) ^ e * |weightedReplay machine input T D H a -
      D a ^ T a * (if (OracleComp.interpret (m := Id) (languageOracle A)
        (machine.run (pure false) (fun op word ↦ OracleComp.query (op, word))
          (T a) (input a))).headD false then 1 else 0)| ≤
      (T a : ℤ) * D a ^ T a := by
  classical
  let g : List Bool → Bool := fun w ↦ decide (w ∈ A)
  let p := fun cfg ↦
    if (machine.pendingQuery cfg).isSome then H (a, machine.pendingRequest cfg) else 0
  let answer := fun cfg ↦ if (machine.pendingQuery cfg).isSome then
    g ((machine.pendingRequest cfg).take (T a)) else false
  have hstep : (fun cfg ↦ machine.replyStep cfg (answer cfg)) =
      machine.answerStep (fun q ↦ [g (q.2.take (T a))]) := funext fun cfg ↦ by
    rw [machine.answerStep_bit (fun w ↦ g (w.take (T a))) cfg]
    by_cases hq : (machine.pendingQuery cfg).isSome <;> simp [replyStep, answer, hq]
  have h := acceptWeight_error machine.replyStep (fun cfg ↦ cfg.tapes.output.headD false) answer
    (p := p) hDa (show 0 ≤ (2 : ℤ) ^ e by positivity)
    (fun cfg ↦ by
      dsimp only [p]
      split
      · exact (hw _).1
      · exact ⟨le_rfl, hDa⟩)
    (fun cfg ↦ by
      by_cases hq : (machine.pendingQuery cfg).isSome
      · by_cases ha : (machine.pendingRequest cfg).take (T a) ∈ A
        · simpa [branchWeight, p, answer, g, hq, ha] using (hw _).2.1 ha
        · simpa [branchWeight, p, answer, g, hq, ha] using (hw _).2.2 ha
      · simpa [branchWeight, p, answer, hq] using hDa)
    (T a) (FiniteConfig.init machine.initial (input a))
  rw [hstep, answerStep_take_iterate_app machine g (input a) (T a) (T a) le_rfl] at h
  have hout : OracleComp.interpret (m := Id) (languageOracle A)
      (machine.run (pure false) (fun op word ↦ OracleComp.query (op, word)) (T a) (input a)) =
      ((machine.answerStep (fun q ↦ [g q.2]))^[T a]
        (FiniteConfig.init machine.initial (input a))).tapes.output :=
    machine.interpret_run_pure_false (languageOracle A) (T a) (input a)
  simpa only [weightedReplay, p, hout] using h

private theorem positive_gap_iff_app {S C B E : ℤ} (hE : 0 < E)
    (herr : 16 * |S - C * E| ≤ E) :
    0 < 4 * S - (2 * B + 1) * E ↔ B < 2 * C := by
  have h1 := le_abs_self (S - C * E)
  have h2 := neg_le_abs (S - C * E)
  refine ⟨fun hpos ↦ by_contra fun hn ↦ ?_, fun hgt ↦ ?_⟩
  · have := mul_le_mul_of_nonneg_right (show 2 * C ≤ B by omega) hE.le
    nlinarith
  · have := mul_le_mul_of_nonneg_right (show B + 1 ≤ 2 * C by omega) hE.le
    nlinarith

/-- **`APP` is low for `PP` (Li 1993, Theorem 6.4.14; Fenner 2003, Theorem 4.2)**: for every
oracle language `A ∈ APP encBits`, `PPWithOracle A enc = PP enc`. -/
theorem PPWithOracle_eq_PP_of_mem_APP {α : Type} {A : Set (List Bool)}
    (hA : A ∈ APP encBits) (enc : α ↪ List Bool) :
    PPWithOracle A enc = PP enc := by
  classical
  refine Set.Subset.antisymm ?_ (PP_subset_PPWithOracle A enc)
  rintro L ⟨p, V, ⟨program, hprogram, hV⟩, hL⟩
  obtain ⟨k, m, machine, c, d, hrun⟩ :=
    Cslib.Probability.IsOraclePPTOn.exists_fin_run_pure_false hprogram
  let r : α → ℕ := fun a ↦ p.eval (enc a).length
  let T : α → ℕ := fun a ↦ c * (2 * (enc a).length + 1 + r a + 1) ^ d
  have hr : ComputableInPolyTime r enc encUnary := by dsimp [r]; fun_prop
  have hT : ComputableInPolyTime T enc encUnary := by dsimp [T]; fun_prop
  let e : α → ℕ := fun a ↦ r a + T a + 4
  have he : ComputableInPolyTime e enc encUnary := by dsimp [e]; fun_prop
  obtain ⟨D, hD, H, hH, hD_pos, hweights⟩ := exists_APP_queryWeights hA hT he
  let input : α × List Bool → List Bool := encPair enc encBits
  let F := weightedReplay machine input (fun x ↦ T x.1) (fun x ↦ D x.1)
    (fun x ↦ H (x.1.1, x.2))
  have hF : F ∈ GapP (encPair enc encBits) := by
    refine GapP.weightedReplay_mem machine ?_ (by fun_prop)
      (GapP.comp_mem hD (by fun_prop)) (GapP.comp_mem hH (by fun_prop))
    dsimp [input]; fun_prop
  let S : α → ℤ := fun a ↦ ∑ w : Fin (r a) → Bool, F (a, List.ofFn w)
  let E : α → ℤ := fun a ↦ D a ^ T a
  have hE : E ∈ GapP enc := GapP.pow_mem_polyTime hD hT
  refine mem_PP_iff_exists_GapP.mpr ⟨fun a ↦ 4 * S a - (2 * (2 : ℤ) ^ r a + 1) * E a,
    GapP.sub_mem' (GapP.mul_mem (mem_GapP_of_polyTime (by fun_prop)) (GapP.sum_bits_mem hF hr))
      (GapP.mul_mem (mem_GapP_of_polyTime (by fun_prop)) hE),
    fun a ↦ ?_⟩
  have hE_pos : 0 < E a := pow_pos (hD_pos a) (T a)
  have herror (w : Fin (r a) → Bool) : (2 : ℤ) ^ (r a + T a + 4) *
      |F (a, List.ofFn w) - E a * (if V (a, List.ofFn w) then 1 else 0)| ≤ (T a : ℤ) * E a := by
    have hw := weightedReplay_error_general (A := A) machine input
      (fun x ↦ T x.1) (fun x ↦ D x.1) (fun x ↦ H (x.1.1, x.2)) (a, List.ofFn w) (e a)
      (hD_pos a).le (hweights a)
    have hclock : T a = c * ((encPair enc encBits (a, List.ofFn w)).length + 1) ^ d := by
      simp only [T, length_encPair, encBits_apply, List.length_ofFn]
    have hout := hrun (a, List.ofFn w) (languageOracle A)
    rw [hV] at hout
    simpa only [input, F, E, e, hclock, hout, encBool_apply, List.headD_cons] using hw
  have hbatch := sum_error hE_pos.le
    (fun w : Fin (r a) → Bool ↦ F (a, List.ofFn w)) (fun w ↦ V (a, List.ofFn w)) herror
  have hcount : (∑ w : Fin (r a) → Bool, if V (a, List.ofFn w) then (1 : ℤ) else 0) =
      acceptCount V a (r a) := by
    simp only [acceptCount, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hcount, mul_comm (E a)] at hbatch
  rw [hL a]
  exact_mod_cast (positive_gap_iff_app (B := (2 : ℤ) ^ r a) hE_pos hbatch).symm

/-! ### 3. Relativized class operators and Counting Hierarchy collapse -/

/-- Deterministic polynomial-time languages relative to an oracle language chosen from a class `C`,
commonly written `P^C`. -/
@[expose]
def PWithClassOracle (C : Set (Set (List Bool))) {α : Type} (enc : α ↪ List Bool) :
    Set (Set α) :=
  {L | ∃ A ∈ C, L ∈ PWithOracle A enc}

/-- Strict-majority `PP` languages relative to an oracle language chosen from a class `C`, commonly
written `PP^C`. -/
@[expose]
def PPWithClassOracle (C : Set (Set (List Bool))) {α : Type} (enc : α ↪ List Bool) :
    Set (Set α) :=
  {L | ∃ A ∈ C, L ∈ PPWithOracle A enc}

@[simp]
theorem PWithClassOracle_empty {α : Type} (enc : α ↪ List Bool) :
    PWithClassOracle ∅ enc = ∅ := by
  simp [PWithClassOracle]

@[simp]
theorem PPWithClassOracle_empty {α : Type} (enc : α ↪ List Bool) :
    PPWithClassOracle ∅ enc = ∅ := by
  simp [PPWithClassOracle]

/-- The union **Counting Hierarchy (`CH`)**: `⋃ a : ℕ, CountingLevel a enc`. -/
@[expose]
def CountingHierarchy {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ a : ℕ, CountingLevel a enc

/-- Every finite level `CountingLevel a enc` is contained in `CountingHierarchy enc`. -/
theorem CountingLevel_subset_CountingHierarchy {α : Type} (a : ℕ) (enc : α ↪ List Bool) :
    CountingLevel a enc ⊆ CountingHierarchy enc :=
  Set.subset_iUnion (fun k ↦ CountingLevel k enc) a

/-- `PP` is contained in `CountingHierarchy` (as level `1`). -/
theorem PP_subset_CountingHierarchy {α : Type} (enc : α ↪ List Bool) :
    PP enc ⊆ CountingHierarchy enc := by
  rw [← CountingLevel_one]
  exact CountingLevel_subset_CountingHierarchy 1 enc

/-- `P^PP` is contained in `CountingHierarchy` (inside level `2 = PP^PP`). -/
theorem PWithClassOracle_PP_subset_CountingHierarchy {α : Type} (enc : α ↪ List Bool) :
    PWithClassOracle (PP encBits) enc ⊆ CountingHierarchy enc := by
  rintro L ⟨A, hA, hL⟩
  refine CountingLevel_subset_CountingHierarchy 2 enc ?_
  exact ⟨A, by simpa [CountingLevel_one] using hA, PWithOracle_subset_PPWithOracle A enc hL⟩

/-- If `C` is nonempty and every oracle in `C` is `PP`-low at `enc`, then `PP^C = PP`. -/
theorem PPWithClassOracle_eq_PP_of_forall_low {α : Type} {enc : α ↪ List Bool}
    {C : Set (Set (List Bool))}
    (hne : C.Nonempty) (hlow : ∀ A ∈ C, PPWithOracle A enc = PP enc) :
    PPWithClassOracle C enc = PP enc := by
  obtain ⟨A₀, hA₀⟩ := hne
  refine Set.Subset.antisymm ?_ fun L hL ↦ ⟨A₀, hA₀, PP_subset_PPWithOracle A₀ enc hL⟩
  rintro L ⟨A, hA, hL⟩
  rwa [hlow A hA] at hL

/-- **`PP^APP = PP`**, combining `APP` nonemptiness (`∅ ∈ AWPP ⊆ APP`) with
`PPWithOracle_eq_PP_of_mem_APP`. -/
theorem PPWithClassOracle_APP_eq_PP {α : Type} (enc : α ↪ List Bool) :
    PPWithClassOracle (APP encBits) enc = PP enc :=
  PPWithClassOracle_eq_PP_of_forall_low
    ⟨∅, AWPP_subset_APP (BPP_subset_AWPP (P_subset_BPP empty_mem_P))⟩
    fun _ hA ↦ PPWithOracle_eq_PP_of_mem_APP hA enc

/-- **Counting Hierarchy collapse from `PP`-lowness**: if `PP encBits ⊆ C` and every language in
`C` is `PP`-low on bitstrings and at `enc`, then every level `CountingLevel a enc` lies in `PP enc`,
and `CountingHierarchy enc = PP enc`. -/
theorem CountingHierarchy_eq_PP_of_PP_low {α : Type} {C : Set (Set (List Bool))}
    (enc : α ↪ List Bool)
    (hPP : PP encBits ⊆ C)
    (hlow_bits : ∀ A ∈ C, PPWithOracle A encBits = PP encBits)
    (hlow : ∀ A ∈ C, PPWithOracle A enc = PP enc) :
    CountingHierarchy enc = PP enc := by
  have hlevel_bits : ∀ a : ℕ, CountingLevel a encBits ⊆ PP encBits := by
    intro a
    induction a with
    | zero => exact fun _ h ↦ BPP_subset_PP (P_subset_BPP h)
    | succ a ih =>
      rintro L ⟨A, hA, hL⟩
      have hAC : A ∈ C := hPP (ih hA)
      rwa [hlow_bits A hAC] at hL
  refine Set.Subset.antisymm ?_ (PP_subset_CountingHierarchy enc)
  refine Set.iUnion_subset fun a ↦ ?_
  cases a with
  | zero => exact fun _ h ↦ BPP_subset_PP (P_subset_BPP h)
  | succ a =>
    rintro L ⟨A, hA, hL⟩
    have hAC : A ∈ C := hPP (hlevel_bits a hA)
    rwa [hlow A hAC] at hL

-- Non-vacuity check: the non-empty language `{x | x.headD false = true}` belongs to `APP encBits`,
-- is `PP`-low, and lies in `CountingHierarchy encBits`.
example :
    ∃ L : Set (List Bool),
      L.Nonempty ∧ Lᶜ.Nonempty ∧
      L ∈ APP encBits ∧
      PPWithOracle L encBits = PP encBits ∧
      L ∈ CountingHierarchy encBits := by
  let L : Set (List Bool) := {x | x.headD false = true}
  have hP : L ∈ P encBits := ⟨fun x ↦ x.headD false, by fun_prop, fun _ ↦ Iff.rfl⟩
  have hAPP : L ∈ APP encBits := AWPP_subset_APP (BPP_subset_AWPP (P_subset_BPP hP))
  refine ⟨L, ⟨[true], rfl⟩, ⟨[false], by simp [L]⟩, hAPP,
    PPWithOracle_eq_PP_of_mem_APP hAPP encBits,
    PP_subset_CountingHierarchy encBits (APP_subset_PP hAPP)⟩

end PaperLib.Computability
