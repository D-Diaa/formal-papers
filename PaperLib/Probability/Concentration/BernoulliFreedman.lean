/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Predictable Multiplicative Freedman Inequality for Independent Bernoulli Products

This module establishes a predictable multiplicative Freedman exponential moment inequality and
upper-tail concentration bound on independent Boolean product spaces `Fin M → Bool` with
coordinate biases `q : Fin M → ℝ`, proved under standard Lean axioms. For predictable step weights
`0 ≤ c j (ω_{< j}) ≤ L` depending only on the strict prefix `ω_{< j} : Fin j.1 → Bool`, the
realized sum `X ω = ∑ j, if ω j then c j (ω_{< j}) else 0` is bounded multiplicatively above
its predictable conditional expectation `A ω = ∑ j, q j * c j (ω_{< j})`.

## Main results

* `PaperLib.ProbabilityTheory.bernoulliProd_predictable_mgf_le`: inductive exponential moment
  generating bound `∑ ω, w(ω) * exp (lam * (X ω - (1 + lam * L) * A ω)) ≤ 1` for `0 ≤ lam` with
  `lam * L ≤ 1`.
* `PaperLib.ProbabilityTheory.bernoulliProd_predictable_upper_tail`: predictable multiplicative
  Freedman upper-tail inequality `P ((1 + δ) * A + u ≤ X) ≤ exp (-δ * u / L)` for `0 < L`,
  `0 < δ ≤ 1`, and `u : ℝ`.

## References

* D. A. Freedman, *On Tail Probabilities for Martingales*, The Annals of Probability **3** (1975),
  no. 1, 100–118, `doi:10.1214/aop/1176996452`.
* D. P. Dubhashi and A. Panconesi, *Concentration of Measure for the Analysis of Randomized
  Algorithms*, Cambridge University Press, 2009, ISBN `9780521884273`.

## Tags

Freedman inequality, martingale concentration, predictable weights, Bernoulli product
-/

public section

open Finset
open scoped BigOperators

namespace PaperLib.ProbabilityTheory

section Helpers

private lemma bernoulliProdWeight_nonneg {M : ℕ} {q : Fin M → ℝ}
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1) (ω : Fin M → Bool) :
    0 ≤ ∏ j : Fin M, if ω j then q j else 1 - q j :=
  Finset.prod_nonneg fun j _ ↦ by cases ω j <;> simp [hq0 j, sub_nonneg.mpr (hq1 j)]

private lemma exp_le_one_add_add_sq {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
  linarith

private lemma bool_step_mgf_le {p clast L lam : ℝ} (hp0 : 0 ≤ p)
    (hclast0 : 0 ≤ clast) (hclastL : clast ≤ L) (hlam0 : 0 ≤ lam) (hlamL : lam * L ≤ 1) :
    ∑ b : Bool, (if b then p else 1 - p) *
      Real.exp (lam * ((if b then clast else 0) - (1 + lam * L) * (p * clast))) ≤ 1 := by
  let x := lam * clast
  have hx0 : 0 ≤ x := mul_nonneg hlam0 hclast0
  have hx_le : x ≤ lam * L := mul_le_mul_of_nonneg_left hclastL hlam0
  have hx1 : |x| ≤ 1 := by rw [abs_of_nonneg hx0]; linarith
  have hexp_x : Real.exp x ≤ 1 + x + x ^ 2 := exp_le_one_add_add_sq hx1
  have hlin : (1 - p) + p * Real.exp x ≤ Real.exp ((1 + lam * L) * p * x) := by
    have h1 : (1 - p) + p * Real.exp x ≤ (1 - p) + p * (1 + x + x ^ 2) := by
      linarith [mul_le_mul_of_nonneg_left hexp_x hp0]
    have h2 : (1 - p) + p * (1 + x + x ^ 2) = 1 + p * x * (1 + x) := by ring
    have h3 : 1 + p * x * (1 + x) ≤ 1 + (1 + lam * L) * p * x := by
      nlinarith [mul_nonneg hp0 hx0, hx_le]
    exact ((h1.trans_eq h2).trans h3).trans
      (by linarith [Real.add_one_le_exp ((1 + lam * L) * p * x)])
  have hsum_eq : ∑ b : Bool, (if b then p else 1 - p) *
      Real.exp (lam * ((if b then clast else 0) - (1 + lam * L) * (p * clast))) =
      Real.exp (-((1 + lam * L) * p * x)) * ((1 - p) + p * Real.exp x) := by
    rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    have h1 : lam * (clast - (1 + lam * L) * (p * clast)) =
        -((1 + lam * L) * p * x) + x := by dsimp only [x]; ring
    have h2 : lam * (0 - (1 + lam * L) * (p * clast)) =
        -((1 + lam * L) * p * x) := by dsimp only [x]; ring
    rw [h1, h2, Real.exp_add]
    ring
  rw [hsum_eq]
  calc Real.exp (-((1 + lam * L) * p * x)) * ((1 - p) + p * Real.exp x)
      ≤ Real.exp (-((1 + lam * L) * p * x)) * Real.exp ((1 + lam * L) * p * x) :=
        mul_le_mul_of_nonneg_left hlin (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

end Helpers

/-- **Predictable exponential moment bound** for independent Bernoulli product spaces
`Fin M → Bool`: if `0 ≤ q j ≤ 1` for all `j`, predictable weights satisfy `0 ≤ c j h ≤ L`,
and `0 ≤ lam` with `lam * L ≤ 1`, then
`∑ ω, w(ω) * Real.exp (lam * (X ω - (1 + lam * L) * A ω)) ≤ 1`. -/
theorem bernoulliProd_predictable_mgf_le {M : ℕ} {q : Fin M → ℝ}
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1)
    (c : (j : Fin M) → (Fin j.1 → Bool) → ℝ) {L lam : ℝ}
    (hc0 : ∀ j h, 0 ≤ c j h) (hcL : ∀ j h, c j h ≤ L)
    (hlam0 : 0 ≤ lam) (hlamL : lam * L ≤ 1) :
    let prefixOf : (j : Fin M) → (Fin M → Bool) → (Fin j.1 → Bool) :=
      fun j ω k ↦ ω ⟨k.1, lt_trans k.2 j.2⟩
    let X : (Fin M → Bool) → ℝ := fun ω ↦
      ∑ j : Fin M, if ω j then c j (prefixOf j ω) else 0
    let A : (Fin M → Bool) → ℝ := fun ω ↦
      ∑ j : Fin M, q j * c j (prefixOf j ω)
    ∑ ω : Fin M → Bool,
        (∏ j : Fin M, if ω j then q j else 1 - q j) *
          Real.exp (lam * (X ω - (1 + lam * L) * A ω)) ≤ 1 := by
  induction M with
  | zero =>
    simp
  | succ M ih =>
    intro prefixOf X A
    let e : (Fin M → Bool) × Bool ≃ (Fin (M + 1) → Bool) :=
      { toFun := fun p ↦ Fin.snoc (α := fun _ ↦ Bool) p.fst p.snd
        invFun := fun ω ↦ (Fin.init ω, ω (Fin.last M))
        left_inv := fun ⟨ω₀, b⟩ ↦ Prod.ext (by ext j; simp [Fin.init, Fin.snoc_castSucc]) (by simp)
        right_inv := fun ω ↦ Fin.snoc_init_self ω }
    let q₀ : Fin M → ℝ := fun j ↦ q j.castSucc
    let c₀ : (j : Fin M) → (Fin j.1 → Bool) → ℝ := fun j h ↦ c j.castSucc h
    let prefixOf₀ : (j : Fin M) → (Fin M → Bool) → (Fin j.1 → Bool) :=
      fun j ω₀ k ↦ ω₀ ⟨k.val, lt_trans k.isLt j.isLt⟩
    let X₀ : (Fin M → Bool) → ℝ := fun ω₀ ↦
      ∑ j : Fin M, if ω₀ j then c₀ j (prefixOf₀ j ω₀) else 0
    let A₀ : (Fin M → Bool) → ℝ := fun ω₀ ↦
      ∑ j : Fin M, q₀ j * c₀ j (prefixOf₀ j ω₀)
    rw [← Fintype.sum_equiv e
      (fun p ↦ (∏ j : Fin (M + 1), if e p j then q j else 1 - q j) *
        Real.exp (lam * (X (e p) - (1 + lam * L) * A (e p))))
      _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    have hstep_le : ∀ ω₀ : Fin M → Bool,
        ∑ b : Bool, (∏ j : Fin (M + 1), if e (ω₀, b) j then q j else 1 - q j) *
          Real.exp (lam * (X (e (ω₀, b)) - (1 + lam * L) * A (e (ω₀, b)))) ≤
        (∏ j : Fin M, if ω₀ j then q₀ j else 1 - q₀ j) *
          Real.exp (lam * (X₀ ω₀ - (1 + lam * L) * A₀ ω₀)) := by
      intro ω₀
      let clast : ℝ := c (Fin.last M) (prefixOf (Fin.last M) (e (ω₀, false)))
      have hclast_eq : ∀ b : Bool,
          c (Fin.last M) (prefixOf (Fin.last M) (e (ω₀, b))) = clast := fun b ↦ by
        congr 1
        funext k
        simp only [prefixOf, e, Equiv.coe_fn_mk]
        have hk : (⟨k.val, lt_trans k.isLt (Fin.last M).isLt⟩ : Fin (M + 1)) = k.castSucc := rfl
        rw [hk, Fin.snoc_castSucc, Fin.snoc_castSucc]
      have hclast0 : 0 ≤ clast := hc0 (Fin.last M) _
      have hclastL : clast ≤ L := hcL (Fin.last M) _
      have hterm : ∀ b : Bool,
          (∏ j : Fin (M + 1), if e (ω₀, b) j then q j else 1 - q j) *
            Real.exp (lam * (X (e (ω₀, b)) - (1 + lam * L) * A (e (ω₀, b)))) =
          ((∏ j : Fin M, if ω₀ j then q₀ j else 1 - q₀ j) *
            Real.exp (lam * (X₀ ω₀ - (1 + lam * L) * A₀ ω₀))) *
          ((if b then q (Fin.last M) else 1 - q (Fin.last M)) *
            Real.exp (lam * ((if b then clast else 0) -
              (1 + lam * L) * (q (Fin.last M) * clast)))) := fun b ↦ by
        have hprod : (∏ j : Fin (M + 1), if e (ω₀, b) j then q j else 1 - q j) =
            (∏ j : Fin M, if ω₀ j then q₀ j else 1 - q₀ j) *
              (if b then q (Fin.last M) else 1 - q (Fin.last M)) := by
          rw [Fin.prod_univ_castSucc]
          simp [e, q₀, Fin.snoc_castSucc, Fin.snoc_last]
        have hpf_cast : ∀ j : Fin M,
            prefixOf j.castSucc (e (ω₀, b)) = prefixOf₀ j ω₀ := fun j ↦ by
          funext k
          simp only [prefixOf, prefixOf₀, e, Equiv.coe_fn_mk]
          have hk : (⟨k.val, lt_trans k.isLt j.castSucc.isLt⟩ : Fin (M + 1)) =
              (⟨k.val, lt_trans k.isLt j.isLt⟩ : Fin M).castSucc := rfl
          rw [hk, Fin.snoc_castSucc]
        have hX : X (e (ω₀, b)) = X₀ ω₀ + if b then clast else 0 := by
          dsimp only [X, X₀]
          rw [Fin.sum_univ_castSucc, hclast_eq b]
          congr 1
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hpf_cast j]
            simp only [e, Equiv.coe_fn_mk, Fin.snoc_castSucc, c₀]
          · simp [e, Fin.snoc_last]
        have hA : A (e (ω₀, b)) = A₀ ω₀ + q (Fin.last M) * clast := by
          dsimp only [A, A₀]
          rw [Fin.sum_univ_castSucc, hclast_eq b]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hpf_cast j]
        have hexp_split :
            lam * (X (e (ω₀, b)) - (1 + lam * L) * A (e (ω₀, b))) =
            lam * (X₀ ω₀ - (1 + lam * L) * A₀ ω₀) +
              lam * ((if b then clast else 0) - (1 + lam * L) * (q (Fin.last M) * clast)) := by
          rw [hX, hA]; ring
        rw [hprod, hexp_split, Real.exp_add]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hfactor_le : ∑ b : Bool, (if b then q (Fin.last M) else 1 - q (Fin.last M)) *
          Real.exp (lam * ((if b then clast else 0) -
            (1 + lam * L) * (q (Fin.last M) * clast))) ≤ 1 :=
        bool_step_mgf_le (hq0 (Fin.last M)) hclast0 hclastL hlam0 hlamL
      have hpre_nonneg : 0 ≤ (∏ j : Fin M, if ω₀ j then q₀ j else 1 - q₀ j) *
          Real.exp (lam * (X₀ ω₀ - (1 + lam * L) * A₀ ω₀)) :=
        mul_nonneg
          (bernoulliProdWeight_nonneg (fun j ↦ hq0 j.castSucc) (fun j ↦ hq1 j.castSucc) ω₀)
          (Real.exp_nonneg _)
      calc ((∏ j : Fin M, if ω₀ j then q₀ j else 1 - q₀ j) *
              Real.exp (lam * (X₀ ω₀ - (1 + lam * L) * A₀ ω₀))) * _
          ≤ ((∏ j : Fin M, if ω₀ j then q₀ j else 1 - q₀ j) *
              Real.exp (lam * (X₀ ω₀ - (1 + lam * L) * A₀ ω₀))) * 1 :=
            mul_le_mul_of_nonneg_left hfactor_le hpre_nonneg
        _ = _ := mul_one _
    exact (Finset.sum_le_sum fun ω₀ _ ↦ hstep_le ω₀).trans
      (ih (fun j ↦ hq0 j.castSucc) (fun j ↦ hq1 j.castSucc) c₀
        (fun j h ↦ hc0 j.castSucc h) (fun j h ↦ hcL j.castSucc h))

/-- **Predictable multiplicative Freedman upper tail** on `Fin M → Bool`: for predictable weights
`0 ≤ c j (ω_{< j}) ≤ L` with `L > 0` and `0 < δ ≤ 1`, the probability that
`(1 + δ) * A ω + u ≤ X ω` is at most `Real.exp (-δ * u / L)`. -/
theorem bernoulliProd_predictable_upper_tail {M : ℕ} {q : Fin M → ℝ}
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1)
    (c : (j : Fin M) → (Fin j.1 → Bool) → ℝ) {L δ : ℝ}
    (hL : 0 < L) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hc0 : ∀ j h, 0 ≤ c j h) (hcL : ∀ j h, c j h ≤ L) (u : ℝ) :
    let prefixOf : (j : Fin M) → (Fin M → Bool) → (Fin j.1 → Bool) :=
      fun j ω k ↦ ω ⟨k.1, lt_trans k.2 j.2⟩
    let X : (Fin M → Bool) → ℝ := fun ω ↦
      ∑ j : Fin M, if ω j then c j (prefixOf j ω) else 0
    let A : (Fin M → Bool) → ℝ := fun ω ↦
      ∑ j : Fin M, q j * c j (prefixOf j ω)
    ∑ ω ∈ Finset.univ.filter (fun ω ↦ (1 + δ) * A ω + u ≤ X ω),
        (∏ j : Fin M, if ω j then q j else 1 - q j) ≤
      Real.exp (-δ * u / L) := by
  classical
  intro prefixOf X A
  let lam : ℝ := δ / L
  have hlam0 : 0 ≤ lam := by positivity
  have hlamL : lam * L ≤ 1 := by
    dsimp only [lam]
    rw [div_mul_cancel₀ _ hL.ne']
    exact hδ1
  have hlamL_eq : 1 + lam * L = 1 + δ := by
    dsimp only [lam]
    rw [div_mul_cancel₀ _ hL.ne']
  have hmgf := bernoulliProd_predictable_mgf_le hq0 hq1 c hc0 hcL hlam0 hlamL
  let E := Finset.univ.filter (fun ω : Fin M → Bool ↦ (1 + δ) * A ω + u ≤ X ω)
  have hbound : Real.exp (lam * u) *
      ∑ ω ∈ E, (∏ j : Fin M, if ω j then q j else 1 - q j) ≤ 1 := by
    rw [Finset.mul_sum]
    calc ∑ ω ∈ E, Real.exp (lam * u) * (∏ j : Fin M, if ω j then q j else 1 - q j)
        ≤ ∑ ω ∈ E, (∏ j : Fin M, if ω j then q j else 1 - q j) *
            Real.exp (lam * (X ω - (1 + lam * L) * A ω)) := by
          refine Finset.sum_le_sum fun ω hω ↦ ?_
          have hcond : u ≤ X ω - (1 + lam * L) * A ω := by
            have hmem := (Finset.mem_filter.mp hω).2
            rw [hlamL_eq]
            linarith
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcond hlam0))
            (bernoulliProdWeight_nonneg hq0 hq1 ω)
      _ ≤ ∑ ω : Fin M → Bool, (∏ j : Fin M, if ω j then q j else 1 - q j) *
            Real.exp (lam * (X ω - (1 + lam * L) * A ω)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ω _ _ ↦
            mul_nonneg (bernoulliProdWeight_nonneg hq0 hq1 ω) (Real.exp_nonneg _)
      _ ≤ 1 := hmgf
  have hexp_pos : 0 < Real.exp (lam * u) := Real.exp_pos _
  have hle : ∑ ω ∈ E, (∏ j : Fin M, if ω j then q j else 1 - q j) ≤
      1 / Real.exp (lam * u) :=
    (le_div_iff₀' hexp_pos).mpr hbound
  refine hle.trans_eq ?_
  rw [one_div, ← Real.exp_neg]
  congr 1
  dsimp only [lam]
  ring

/-- Non-vacuity check on `Fin 2 → Bool` with strictly history-dependent weights and strictly
positive tail probability strictly below `1`. -/
example :
    ∃ (q : Fin 2 → ℝ) (c : (j : Fin 2) → (Fin j.1 → Bool) → ℝ) (L δ u : ℝ),
      (∀ j, 0 ≤ q j) ∧ (∀ j, q j ≤ 1) ∧ 0 < L ∧ 0 < δ ∧ δ ≤ 1 ∧
      (∀ j h, 0 ≤ c j h) ∧ (∀ j h, c j h ≤ L) ∧
      (∃ (j : Fin 2) (h₁ h₂ : Fin j.1 → Bool), c j h₁ ≠ c j h₂) ∧
      (let prefixOf : (j : Fin 2) → (Fin 2 → Bool) → (Fin j.1 → Bool) :=
        fun j ω k ↦ ω ⟨k.1, lt_trans k.2 j.2⟩
      let X : (Fin 2 → Bool) → ℝ := fun ω ↦ ∑ j : Fin 2, if ω j then c j (prefixOf j ω) else 0
      let A : (Fin 2 → Bool) → ℝ := fun ω ↦ ∑ j : Fin 2, q j * c j (prefixOf j ω)
      0 < ∑ ω ∈ Finset.univ.filter (fun ω ↦ (1 + δ) * A ω + u ≤ X ω),
            (∏ j : Fin 2, if ω j then q j else 1 - q j) ∧
      ∑ ω ∈ Finset.univ.filter (fun ω ↦ (1 + δ) * A ω + u ≤ X ω),
          (∏ j : Fin 2, if ω j then q j else 1 - q j) ≤
        Real.exp (-δ * u / L) ∧
      Real.exp (-δ * u / L) < 1) := by
  let q : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let c : (j : Fin 2) → (Fin j.1 → Bool) → ℝ := fun j h ↦
    if hj : j.val = 0 then 1 else if h ⟨0, by omega⟩ then 2 else 1 / 2
  refine ⟨q, c, 2, 1 / 2, 1 / 4, ?_, ?_, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro j; norm_num [q]
  · intro j; norm_num [q]
  · intro j h
    dsimp only [c]
    split_ifs <;> norm_num
  · intro j h
    dsimp only [c]
    split_ifs <;> norm_num
  · refine ⟨⟨1, by decide⟩, (fun _ ↦ true), (fun _ ↦ false), ?_⟩
    dsimp only [c]
    norm_num
  · dsimp only
    let prefixOf : (j : Fin 2) → (Fin 2 → Bool) → (Fin j.1 → Bool) :=
      fun j ω k ↦ ω ⟨k.val, lt_trans k.isLt j.isLt⟩
    let X : (Fin 2 → Bool) → ℝ := fun ω ↦ ∑ j : Fin 2, if ω j then c j (prefixOf j ω) else 0
    let A : (Fin 2 → Bool) → ℝ := fun ω ↦ ∑ j : Fin 2, q j * c j (prefixOf j ω)
    have htail :
        ∑ ω ∈ Finset.univ.filter (fun ω ↦ (1 + (1 / 2 : ℝ)) * A ω + (1 / 4 : ℝ) ≤ X ω),
            (∏ j : Fin 2, if ω j then q j else 1 - q j) ≤
          Real.exp (-(1 / 2 : ℝ) * (1 / 4 : ℝ) / 2) :=
      bernoulliProd_predictable_upper_tail (q := q)
        (fun j ↦ by norm_num [q]) (fun j ↦ by norm_num [q]) c
        (by norm_num) (by norm_num) (by norm_num)
        (fun j h ↦ by dsimp only [c]; split_ifs <;> norm_num)
        (fun j h ↦ by dsimp only [c]; split_ifs <;> norm_num)
        (1 / 4)
    have hω₀_mem : (fun _ : Fin 2 ↦ true) ∈
        Finset.univ.filter (fun ω ↦ (1 + (1 / 2 : ℝ)) * A ω + (1 / 4 : ℝ) ≤ X ω) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hX : X (fun _ ↦ true) = 3 := by
        dsimp only [X, prefixOf, c]
        rw [Fin.sum_univ_two]
        norm_num
      have hA : A (fun _ ↦ true) = 3 / 2 := by
        dsimp only [A, prefixOf, q, c]
        rw [Fin.sum_univ_two]
        norm_num
      linarith
    have hpos :
        0 < ∑ ω ∈ Finset.univ.filter
              (fun ω ↦ (1 + (1 / 2 : ℝ)) * A ω + (1 / 4 : ℝ) ≤ X ω),
            (∏ j : Fin 2, if ω j then q j else 1 - q j) := by
      have hw : 0 < ∏ j : Fin 2, if (fun _ : Fin 2 ↦ true) j then q j else 1 - q j := by
        dsimp only [q]
        rw [Fin.prod_univ_two]
        norm_num
      exact lt_of_lt_of_le hw
        (Finset.single_le_sum (f := fun ω : Fin 2 → Bool ↦
          ∏ j : Fin 2, if ω j then q j else 1 - q j)
          (fun ω _ ↦ bernoulliProdWeight_nonneg
            (fun j ↦ by norm_num [q]) (fun j ↦ by norm_num [q]) ω)
          hω₀_mem)
    refine ⟨hpos, htail, ?_⟩
    exact Real.exp_lt_one_iff.mpr (by norm_num)

end PaperLib.ProbabilityTheory
