/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.Virtual.GaussDiagramParityArrow.ArrowTangleTransfer

import PaperLib.KnotTheory.Virtual.GaussDiagramParityArrow.ArrowSegmentGlue
import Mathlib.GroupTheory.Perm.Basic

/-!
# Reidemeister III Invariance of the Arrow Polynomial

This module proves invariance of `PaperLib.KnotTheory.Virtual.arrowPoly` under Reidemeister III
(`Ω₃`) moves across all `16` sign-orientation coherent configurations on `1`-component closed-circle
Gauss diagrams under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.KnotTheory.Virtual.arrowPoly_omega3`: invariance of `arrowPoly` under a Reidemeister III
  (`Ω₃`) move across all `16` sign-coherent configurations.

## References

* H. A. Dye and L. H. Kauffman, *Virtual crossing number and the arrow polynomial*, J. Knot Theory
  Ramifications **18** (2009), no. 10, 1335–1356.
* Y. Miyazawa, *A multi-variable polynomial invariant for virtual knots and links*, J. Knot Theory
  Ramifications **17** (2008), no. 11, 1311–1326.

## Tags

virtual knot, Gauss diagram, arrow polynomial, Reidemeister III invariance
-/

public section

namespace PaperLib.KnotTheory.Virtual

open _root_.KnotTheory _root_.KnotTheory.Virtual

private abbrev V3 := (Fin 3 × Bool × Bool) ⊕ (Fin 3 × Bool)

private abbrev B3 := Fin 3 × Bool

private def signZ (b : Bool) : ℤ := if b then 1 else -1

private def coherentBool (e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ : Bool) : Bool :=
  (((e₁ == e₂) == s₁₂) == ((e₂ == e₃) == s₂₃)) &&
    (((e₂ == e₃) == s₂₃) == ((e₁ == e₃) == s₁₃))

private lemma coherentBool_of_signZ (e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ : Bool)
    (h1 : signZ e₁ * signZ e₂ * signZ s₁₂ = signZ e₂ * signZ e₃ * signZ s₂₃)
    (h2 : signZ e₂ * signZ e₃ * signZ s₂₃ = signZ e₁ * signZ e₃ * signZ s₁₃) :
    coherentBool e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ = true := by
  revert e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ h1 h2
  decide

private lemma coherentBool_of_omega3SignCoherent {p₁ q₁ p₂ q₂ p₃ q₃ : ℕ} {s₁₂ s₂₃ s₁₃ : Bool}
    (h : Omega3SignCoherent p₁ q₁ p₂ q₂ p₃ q₃ s₁₂ s₂₃ s₁₃) :
    coherentBool (decide (p₁ < q₁)) (decide (p₂ < q₂)) (decide (p₃ < q₃)) s₁₂ s₂₃ s₁₃ = true := by
  rcases h with ⟨h1, h2⟩
  refine coherentBool_of_signZ _ _ _ s₁₂ s₂₃ s₁₃ ?_ ?_
  · simpa [signZ, segmentSign_def] using h1
  · simpa [signZ, segmentSign_def] using h2

private def alpha3Fun (s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂ : Bool) : V3 ⊕ B3 → V3 ⊕ B3
  | Sum.inl (Sum.inl (idx, ih, d)) =>
      let pos := match idx with | 0 => s₁₂ | 1 => s₂₃ | 2 => s₁₃
      let sig := match idx with | 0 => σ₀ | 1 => σ₁ | 2 => σ₂
      Sum.inl (Sum.inl (idx, !ih, if sig == pos then !d else d))
  | Sum.inl (Sum.inr b) => Sum.inr b
  | Sum.inr b => Sum.inl (Sum.inr b)

private lemma alpha3Fun_involutive (s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂ : Bool) (z : V3 ⊕ B3) :
    alpha3Fun s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂ (alpha3Fun s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂ z) = z := by
  rcases z with ((⟨idx, ih, d⟩ | b) | b)
  · fin_cases idx <;> cases ih <;> cases d <;> simp only [alpha3Fun, Bool.not_not] <;>
      split_ifs <;> simp
  · rfl
  · rfl

private def alpha3 (s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂ : Bool) : Equiv.Perm (V3 ⊕ B3) where
  toFun := alpha3Fun s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂
  invFun := alpha3Fun s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂
  left_inv := alpha3Fun_involutive s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂
  right_inv := alpha3Fun_involutive s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂

private lemma alpha3_inv (s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂ : Bool) (z : V3 ⊕ B3) :
    alpha3 s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂ (alpha3 s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂ z) = z :=
  (alpha3 s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂).left_inv z

private def segPair3 (isR e₁ e₂ e₃ : Bool) (i : Fin 3) :
    (Fin 3 × Bool) × (Fin 3 × Bool) :=
  match i with
  | 0 => if e₁ != isR then ((0, false), (2, false)) else ((2, false), (0, false))
  | 1 => if e₂ != isR then ((0, true), (1, false)) else ((1, false), (0, true))
  | 2 => if e₃ != isR then ((2, true), (1, true)) else ((1, true), (2, true))

private def beta3Fun (isR e₁ e₂ e₃ : Bool) : V3 → V3
  | Sum.inr (i, false) =>
      let u := (segPair3 isR e₁ e₂ e₃ i).1
      Sum.inl (u.1, u.2, false)
  | Sum.inr (i, true) =>
      let u := (segPair3 isR e₁ e₂ e₃ i).2
      Sum.inl (u.1, u.2, true)
  | Sum.inl (idx, ih, d) =>
      let i : Fin 3 := match (idx, ih) with
        | (0, false) => 0 | (2, false) => 0
        | (0, true) => 1 | (1, false) => 1
        | (_, _) => 2
      let pr := segPair3 isR e₁ e₂ e₃ i
      let isFirst := (idx, ih) == pr.1
      if d then
        if isFirst then Sum.inl (pr.2.1, pr.2.2, false) else Sum.inr (i, true)
      else
        if isFirst then Sum.inr (i, false) else Sum.inl (pr.1.1, pr.1.2, true)

private lemma segPair3_eq_norm (isR e₁ e₂ e₃ : Bool) :
    segPair3 isR e₁ e₂ e₃ = segPair3 false (e₁ != isR) (e₂ != isR) (e₃ != isR) := by
  funext i; fin_cases i <;> simp [segPair3]

private lemma beta3Fun_eq_norm (isR e₁ e₂ e₃ : Bool) :
    beta3Fun isR e₁ e₂ e₃ = beta3Fun false (e₁ != isR) (e₂ != isR) (e₃ != isR) := by
  funext v
  rcases v with (⟨idx, ih, d⟩ | ⟨i, d⟩) <;> simp [beta3Fun, segPair3_eq_norm]

private lemma beta3Fun_involutive_norm (b₀ b₁ b₂ : Bool) (v : V3) :
    beta3Fun false b₀ b₁ b₂ (beta3Fun false b₀ b₁ b₂ v) = v := by
  revert b₀ b₁ b₂ v; decide

private def beta3 (isR e₁ e₂ e₃ : Bool) : Equiv.Perm V3 where
  toFun := beta3Fun isR e₁ e₂ e₃
  invFun := beta3Fun isR e₁ e₂ e₃
  left_inv := fun v ↦ by rw [beta3Fun_eq_norm]; exact beta3Fun_involutive_norm _ _ _ v
  right_inv := fun v ↦ by rw [beta3Fun_eq_norm]; exact beta3Fun_involutive_norm _ _ _ v

private lemma beta3_inv (isR e₁ e₂ e₃ : Bool) (v : V3) :
    beta3 isR e₁ e₂ e₃ (beta3 isR e₁ e₂ e₃ v) = v :=
  (beta3 isR e₁ e₂ e₃).left_inv v

private def weight3 (s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂ : Bool) : V3 → ℤ
  | Sum.inl (idx, ih, d) =>
      let pos := match idx with | 0 => s₁₂ | 1 => s₂₃ | 2 => s₁₃
      let sig := match idx with | 0 => σ₀ | 1 => σ₁ | 2 => σ₂
      if sig == pos then 0
      else (if ih then 1 else -1) * (if pos then 1 else -1) * (if d then -1 else 1)
  | Sum.inr _ => 0

private lemma weight3_flip (s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂ : Bool) (v : V3) :
    weight3 (!s₁₂) (!s₂₃) (!s₁₃) (!σ₀) (!σ₁) (!σ₂) v =
      -weight3 s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂ v := by
  rcases v with ⟨idx, ih, d⟩ | ⟨i, d⟩
  · fin_cases idx
    · cases s₁₂ <;> cases σ₀ <;> cases ih <;> cases d <;> rfl
    · cases s₂₃ <;> cases σ₁ <;> cases ih <;> cases d <;> rfl
    · cases s₁₃ <;> cases σ₂ <;> cases ih <;> cases d <;> rfl
  · rfl

private def step3 (isR e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂ : Bool) : V3 ⊕ B3 → V3 ⊕ B3
  | Sum.inl v => alpha3Fun s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂ (Sum.inl (beta3Fun isR e₁ e₂ e₃ v))
  | Sum.inr b => alpha3Fun s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂ (Sum.inr b)

private lemma alpha3Fun_eq_norm (s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂ : Bool) :
    alpha3Fun s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂ =
      alpha3Fun true true true (σ₀ == s₁₂) (σ₁ == s₂₃) (σ₂ == s₁₃) := by
  funext z
  rcases z with ((⟨idx, ih, d⟩ | b) | b)
  · fin_cases idx <;> simp [alpha3Fun]
  · rfl
  · rfl

private lemma step3_eq_norm (isR e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂ : Bool) :
    step3 isR e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂ =
      step3 false (e₁ != isR) (e₂ != isR) (e₃ != isR) true true true
        (σ₀ == s₁₂) (σ₁ == s₂₃) (σ₂ == s₁₃) := by
  funext z
  rcases z with v | b <;> simp [step3, alpha3Fun_eq_norm, beta3Fun_eq_norm]

private lemma bool_beq_not_left_right (a b : Bool) : ((!a) == (!b)) = (a == b) := by
  cases a <;> cases b <;> rfl

private lemma bool_bne_true_eq (a : Bool) : (a != true) = ((!a) != false) := by
  cases a <;> rfl

private lemma bool_beq_true (a : Bool) : (a == true) = a := by cases a <;> rfl

private lemma bool_beq_false (a : Bool) : (a == false) = !a := by cases a <;> rfl

private lemma step3_flip_sign (isR e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂ : Bool) :
    step3 isR e₁ e₂ e₃ (!s₁₂) (!s₂₃) (!s₁₃) (!σ₀) (!σ₁) (!σ₂) =
      step3 isR e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂ := by
  conv_lhs => rw [step3_eq_norm]
  conv_rhs => rw [step3_eq_norm]
  rw [bool_beq_not_left_right, bool_beq_not_left_right, bool_beq_not_left_right]

private lemma step3_true_eq (e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂ : Bool) :
    step3 true e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂ =
      step3 false (!e₁) (!e₂) (!e₃) s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂ := by
  conv_lhs => rw [step3_eq_norm]
  conv_rhs => rw [step3_eq_norm]
  rw [bool_bne_true_eq, bool_bne_true_eq, bool_bne_true_eq]

private lemma beta3Fun_true_eq (e₁ e₂ e₃ : Bool) :
    beta3Fun true e₁ e₂ e₃ = beta3Fun false (!e₁) (!e₂) (!e₃) := by
  conv_lhs => rw [beta3Fun_eq_norm]
  conv_rhs => rw [beta3Fun_eq_norm]
  rw [bool_bne_true_eq, bool_bne_true_eq, bool_bne_true_eq]

private lemma step3_d_true (isR e₁ e₂ e₃ p₀ p₁ p₂ : Bool) :
    step3 isR e₁ e₂ e₃ ((e₁ == e₂) == true) ((e₂ == e₃) == true) ((e₁ == e₃) == true)
        p₀ p₁ p₂ =
      step3 isR e₁ e₂ e₃ (!(e₁ == e₂)) (!(e₂ == e₃)) (!(e₁ == e₃)) (!p₀) (!p₁) (!p₂) := by
  simp only [bool_beq_true]
  simpa only [Bool.not_not] using
    step3_flip_sign isR e₁ e₂ e₃ (!(e₁ == e₂)) (!(e₂ == e₃)) (!(e₁ == e₃)) (!p₀) (!p₁) (!p₂)

private lemma weight3_d_true (e₁ e₂ e₃ p₀ p₁ p₂ : Bool) (v : V3) :
    weight3 ((e₁ == e₂) == true) ((e₂ == e₃) == true) ((e₁ == e₃) == true) p₀ p₁ p₂ v =
      -weight3 (!(e₁ == e₂)) (!(e₂ == e₃)) (!(e₁ == e₃)) (!p₀) (!p₁) (!p₂) v := by
  simp only [bool_beq_true]
  simpa only [Bool.not_not] using
    weight3_flip (!(e₁ == e₂)) (!(e₂ == e₃)) (!(e₁ == e₃)) (!p₀) (!p₁) (!p₂) v

private lemma retStep_3 (isR e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂ : Bool) (z : V3 ⊕ B3) :
    retStep (alpha3 s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂) (beta3 isR e₁ e₂ e₃) z =
      step3 isR e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂ z := by
  rw [retStep_def]
  rcases z with ((⟨idx, ih, d⟩ | ⟨i, d⟩) | ⟨i, d⟩) <;> rfl

private lemma coherentBool_param (e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ : Bool)
    (h : coherentBool e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ = true) :
    let d := (e₁ == e₂) == s₁₂
    s₁₂ = ((e₁ == e₂) == d) ∧ s₂₃ = ((e₂ == e₃) == d) ∧ s₁₃ = ((e₁ == e₃) == d) := by
  revert e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ h
  decide

private abbrev RetCheckNormProp (b₀ b₁ : Bool) : Prop :=
  ∀ b₂ c₀ c₁ c₂ : Bool, ∀ b : B3,
    let st := step3 false b₀ b₁ b₂ true true true c₀ c₁ c₂
    let res := findRetLocal (0, false) st 8 1 (Sum.inr b)
    1 ≤ res.1 ∧
    (((List.range (res.1 - 1)).map (· + 1)).all
      fun j ↦ (st^[j] (Sum.inr b)).isLeft) = true ∧
    st^[res.1] (Sum.inr b) = Sum.inr res.2

private lemma omega3_ret_check_ff : RetCheckNormProp false false := by decide

private lemma omega3_ret_check_ft : RetCheckNormProp false true := by decide

private lemma omega3_ret_check_tf : RetCheckNormProp true false := by decide

private lemma omega3_ret_check_tt : RetCheckNormProp true true := by decide

private lemma omega3_ret_check :
    ∀ isR e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂ : Bool, ∀ b : B3,
      let st := step3 isR e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂
      let res := findRetLocal (0, false) st 8 1 (Sum.inr b)
      1 ≤ res.1 ∧
      (((List.range (res.1 - 1)).map (· + 1)).all
        fun j ↦ (st^[j] (Sum.inr b)).isLeft) = true ∧
      st^[res.1] (Sum.inr b) = Sum.inr res.2 := by
  intro isR e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂ b
  rw [step3_eq_norm]
  cases h0 : (e₁ != isR) <;> cases h1 : (e₂ != isR)
  · simpa [h0, h1] using omega3_ret_check_ff (e₃ != isR) (σ₀ == s₁₂) (σ₁ == s₂₃) (σ₂ == s₁₃) b
  · simpa [h0, h1] using omega3_ret_check_ft (e₃ != isR) (σ₀ == s₁₂) (σ₁ == s₂₃) (σ₂ == s₁₃) b
  · simpa [h0, h1] using omega3_ret_check_tf (e₃ != isR) (σ₀ == s₁₂) (σ₁ == s₂₃) (σ₂ == s₁₃) b
  · simpa [h0, h1] using omega3_ret_check_tt (e₃ != isR) (σ₀ == s₁₂) (σ₁ == s₂₃) (σ₂ == s₁₃) b

private def traceRetAux {V B : Type*} (b₀ : B) (step : V ⊕ B → V ⊕ B) (w : V → ℤ) :
    ℕ → ℤ → V ⊕ B → B × ℤ
  | 0, acc, _ => (b₀, acc)
  | m + 1, acc, z =>
    match step z with
    | Sum.inr b' => (b', acc)
    | Sum.inl v => traceRetAux b₀ step w m (acc + w v) (Sum.inl v)

private lemma findRetLocal_le {V B : Type*} (b₀ : B) (step : V ⊕ B → V ⊕ B) :
    ∀ (m k : ℕ) (z : V ⊕ B), k ≤ (findRetLocal b₀ step m k z).1
  | 0, k, _ => le_rfl
  | m + 1, k, z => by
    dsimp only [findRetLocal]
    cases step z with
    | inr _ => exact le_rfl
    | inl v => exact le_trans (Nat.le_succ k) (findRetLocal_le b₀ step m (k + 1) (Sum.inl v))

private lemma range_succ_eq_cons (n : ℕ) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    conv_lhs => rw [List.range_succ, ih]
    conv_rhs => rw [List.range_succ, List.map_append]
    rfl

private lemma list_map_neg_sum {α : Type*} (l : List α) (f : α → ℤ) :
    (l.map fun x ↦ -f x).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]; omega

private lemma retSum_neg {V B : Type*} (b₀ : B) (step : V ⊕ B → V ⊕ B) (w : V → ℤ) (b : B) :
    retSum b₀ step (fun v ↦ -w v) b = -retSum b₀ step w b := by
  rw [retSum_def, retSum_def]
  dsimp only
  rw [← list_map_neg_sum]
  congr 1
  refine List.map_congr_left fun j _ ↦ ?_
  cases step^[j] (Sum.inr b) <;> simp

private lemma traceRetAux_eq {V B : Type*} (b₀ : B) (step : V ⊕ B → V ⊕ B) (w : V → ℤ) :
    ∀ (m k : ℕ) (acc : ℤ) (z : V ⊕ B),
      traceRetAux b₀ step w m acc z =
        ((findRetLocal b₀ step m k z).2,
          acc + (((List.range ((findRetLocal b₀ step m k z).1 - k)).map (· + 1)).map fun j ↦
            match step^[j] z with | Sum.inl v => w v | Sum.inr _ => 0).sum)
  | 0, k, acc, z => by simp [traceRetAux, findRetLocal]
  | m + 1, k, acc, z => by
    dsimp only [traceRetAux, findRetLocal]
    cases hz : step z with
    | inr b' => simp
    | inl v =>
      dsimp only
      rw [traceRetAux_eq b₀ step w m (k + 1) (acc + w v) (Sum.inl v)]
      have hle := findRetLocal_le b₀ step m (k + 1) (Sum.inl v)
      set r := findRetLocal b₀ step m (k + 1) (Sum.inl v)
      have hsub : r.1 - k = (r.1 - (k + 1)) + 1 := by omega
      rw [hsub, range_succ_eq_cons, List.map_cons, List.map_cons, List.sum_cons,
        Function.iterate_one, hz]
      dsimp only
      have hrest :
          ((List.range (r.1 - (k + 1))).map (· + 1)).map (fun j ↦
            match step^[j] (Sum.inl v) with | Sum.inl v' => w v' | Sum.inr _ => 0) =
          (((List.range (r.1 - (k + 1))).map (· + 1)).map (· + 1)).map (fun j ↦
            match step^[j] z with | Sum.inl v' => w v' | Sum.inr _ => 0) := by
        conv_lhs => rw [List.map_map]
        conv_rhs => rw [List.map_map, List.map_map]
        refine List.map_congr_left fun j _ ↦ ?_
        simp only [Function.comp_apply, Function.iterate_succ_apply, hz]
      rw [hrest, add_assoc]

private lemma traceRetAux_retTarget_retSum {V B : Type*} (b₀ : B)
    (step : V ⊕ B → V ⊕ B) (w : V → ℤ) (b : B) :
    traceRetAux b₀ step w 8 0 (Sum.inr b) = (retTarget b₀ step b, retSum b₀ step w b) := by
  rw [traceRetAux_eq b₀ step w 8 1 0 (Sum.inr b), zero_add, retTarget_def, retSum_def]
  rfl

private lemma omega3_ret_diag_check_fast :
    ∀ e₁ e₂ e₃ : Bool,
      ∀ p ∈ [(true, false, true), (false, true, true), (false, false, false)], ∀ b : B3,
        let s₁₂ := !(e₁ == e₂)
        let s₂₃ := !(e₂ == e₃)
        let s₁₃ := !(e₁ == e₃)
        let stL := step3 false e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2
        let stR := step3 true e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2
        let w := weight3 s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2
        traceRetAux (0, false) stL w 8 0 (Sum.inr b) =
          traceRetAux (0, false) stR w 8 0 (Sum.inr b) := by
  decide

private lemma omega3_ret_diag_check_param (d e₁ e₂ e₃ : Bool)
    {p : Bool × Bool × Bool} (hp : p ∈ [(!d, d, !d), (d, !d, !d), (d, d, d)]) (b : B3) :
    let s₁₂ := (e₁ == e₂) == d
    let s₂₃ := (e₂ == e₃) == d
    let s₁₃ := (e₁ == e₃) == d
    let stL := step3 false e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2
    let stR := step3 true e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2
    let w := weight3 s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2
    retTarget (0, false) stL b = retTarget (0, false) stR b ∧
    retSum (0, false) stL w b = retSum (0, false) stR w b := by
  cases d
  · have hc := omega3_ret_diag_check_fast e₁ e₂ e₃ p (by simpa using hp) b
    dsimp only at hc ⊢; simp only [bool_beq_false]
    rw [traceRetAux_retTarget_retSum, traceRetAux_retTarget_retSum] at hc
    exact Prod.mk.inj hc
  · have hp' : (!p.1, !p.2.1, !p.2.2) ∈
        [(true, false, true), (false, true, true), (false, false, false)] := by
      rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> simp
    have hc := omega3_ret_diag_check_fast e₁ e₂ e₃ (!p.1, !p.2.1, !p.2.2) hp' b
    dsimp only at hc ⊢
    rw [traceRetAux_retTarget_retSum, traceRetAux_retTarget_retSum] at hc
    obtain ⟨hT, hS⟩ := Prod.mk.inj hc
    rw [step3_d_true, step3_d_true,
      (funext (weight3_d_true e₁ e₂ e₃ p.1 p.2.1 p.2.2) :
        weight3 ((e₁ == e₂) == true) ((e₂ == e₃) == true) ((e₁ == e₃) == true) p.1 p.2.1 p.2.2 =
          fun v ↦ -weight3 (!(e₁ == e₂)) (!(e₂ == e₃)) (!(e₁ == e₃)) (!p.1) (!p.2.1) (!p.2.2) v),
      retSum_neg, retSum_neg]
    exact ⟨hT, congrArg Neg.neg hS⟩

private lemma omega3_ret_diag_check :
    ∀ e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ : Bool,
      coherentBool e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ = true →
      let d := ((e₁ == e₂) == s₁₂)
      ∀ p ∈ [(!d, d, !d), (d, !d, !d), (d, d, d)], ∀ b : B3,
        let stL := step3 false e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2
        let stR := step3 true e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2
        let w := weight3 s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2
        retTarget (0, false) stL b = retTarget (0, false) stR b ∧
        retSum (0, false) stL w b = retSum (0, false) stR w b := by
  intro e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ hcoh d p hp b
  obtain ⟨h1, h2, h3⟩ := coherentBool_param e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ hcoh
  have h := omega3_ret_diag_check_param d e₁ e₂ e₃ hp b
  dsimp only at h ⊢; dsimp only [d] at h ⊢; rwa [← h1, ← h2, ← h3] at h

private abbrev RetBucketFastProp (isR : Bool) : Prop :=
  ∀ e₁ e₂ e₃ : Bool,
    ∀ p ∈ [(true, true, true), (true, true, false), (true, false, false), (false, true, false)],
      ∀ b : B3,
        let s₁₂ := !(e₁ == e₂)
        let s₂₃ := !(e₂ == e₃)
        let s₁₃ := !(e₁ == e₃)
        let st := step3 isR e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2
        let stOpp := step3 (!isR) e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ false false true
        let w := weight3 s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2
        let wOpp := weight3 s₁₂ s₂₃ s₁₃ false false true
        traceRetAux (0, false) st w 8 0 (Sum.inr b) =
          traceRetAux (0, false) stOpp wOpp 8 0 (Sum.inr b)

private lemma omega3_ret_bucket_fast_f : RetBucketFastProp false := by decide

private lemma omega3_ret_bucket_fast_t : RetBucketFastProp true := by decide

private lemma omega3_ret_bucket_fast_pair (isR e₁ e₂ e₃ : Bool)
    {q : Bool × Bool × Bool}
    (hq : q ∈ [(true, true, true), (true, true, false), (true, false, false), (false, true, false)])
    (b : B3) :
    let s₁₂ := !(e₁ == e₂); let s₂₃ := !(e₂ == e₃); let s₁₃ := !(e₁ == e₃)
    let st := step3 isR e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ q.1 q.2.1 q.2.2
    let stOpp := step3 (!isR) e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ false false true
    let w := weight3 s₁₂ s₂₃ s₁₃ q.1 q.2.1 q.2.2
    let wOpp := weight3 s₁₂ s₂₃ s₁₃ false false true
    retTarget (0, false) st b = retTarget (0, false) stOpp b ∧
    retSum (0, false) st w b = retSum (0, false) stOpp wOpp b := by
  cases isR <;>
    [have hc := omega3_ret_bucket_fast_f e₁ e₂ e₃ q hq b;
     have hc := omega3_ret_bucket_fast_t e₁ e₂ e₃ q hq b] <;>
    (dsimp only at hc ⊢; rw [traceRetAux_retTarget_retSum, traceRetAux_retTarget_retSum] at hc;
     exact Prod.mk.inj hc)

private lemma omega3_ret_bucket_check_param (d isR e₁ e₂ e₃ : Bool)
    {p : Bool × Bool × Bool}
    (hp : p ∈ [(!d, !d, !d), (!d, !d, d), (!d, d, d), (d, !d, d)]) (b : B3) :
    let s₁₂ := (e₁ == e₂) == d
    let s₂₃ := (e₂ == e₃) == d
    let s₁₃ := (e₁ == e₃) == d
    let st := step3 isR e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2
    let stOpp := step3 (!isR) e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ d d (!d)
    let w := weight3 s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2
    let wOpp := weight3 s₁₂ s₂₃ s₁₃ d d (!d)
    retTarget (0, false) st b = retTarget (0, false) stOpp b ∧
    retSum (0, false) st w b = retSum (0, false) stOpp wOpp b := by
  cases d
  · simp only [bool_beq_false]; exact omega3_ret_bucket_fast_pair isR e₁ e₂ e₃ (by simpa using hp) b
  · have hp' : (!p.1, !p.2.1, !p.2.2) ∈
        [(true, true, true), (true, true, false), (true, false, false), (false, true, false)] := by
      rw [List.mem_cons, List.mem_cons, List.mem_cons, List.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp
    obtain ⟨hT, hS⟩ := omega3_ret_bucket_fast_pair isR e₁ e₂ e₃ hp' b
    dsimp only at hT hS ⊢; simp only [Bool.not_true]
    rw [step3_d_true, step3_d_true (!isR) e₁ e₂ e₃ true true false,
      (funext (weight3_d_true e₁ e₂ e₃ p.1 p.2.1 p.2.2) :
        weight3 ((e₁ == e₂) == true) ((e₂ == e₃) == true) ((e₁ == e₃) == true) p.1 p.2.1 p.2.2 =
          fun v ↦ -weight3 (!(e₁ == e₂)) (!(e₂ == e₃)) (!(e₁ == e₃)) (!p.1) (!p.2.1) (!p.2.2) v),
      (funext (weight3_d_true e₁ e₂ e₃ true true false) :
        weight3 ((e₁ == e₂) == true) ((e₂ == e₃) == true) ((e₁ == e₃) == true) true true false =
          fun v ↦ -weight3 (!(e₁ == e₂)) (!(e₂ == e₃)) (!(e₁ == e₃)) false false true v),
      retSum_neg, retSum_neg]
    exact ⟨hT, congrArg Neg.neg hS⟩

private lemma omega3_ret_bucket_check :
    ∀ e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ : Bool,
      coherentBool e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ = true →
      let d := ((e₁ == e₂) == s₁₂)
      ∀ isR : Bool,
      ∀ p ∈ [(!d, !d, !d), (!d, !d, d), (!d, d, d), (d, !d, d)], ∀ b : B3,
        let st := step3 isR e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2
        let stOpp := step3 (!isR) e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ d d (!d)
        let w := weight3 s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2
        let wOpp := weight3 s₁₂ s₂₃ s₁₃ d d (!d)
        retTarget (0, false) st b = retTarget (0, false) stOpp b ∧
        retSum (0, false) st w b = retSum (0, false) stOpp wOpp b := by
  intro e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ hcoh d isR p hp b
  obtain ⟨h1, h2, h3⟩ := coherentBool_param e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ hcoh
  have h := omega3_ret_bucket_check_param d isR e₁ e₂ e₃ hp b
  dsimp only at h ⊢
  dsimp only [d] at h ⊢
  rwa [← h1, ← h2, ← h3] at h

private def findRightStep3 (st : V3 ⊕ B3 → V3 ⊕ B3) : ℕ → ℕ → V3 ⊕ B3 → Option ℕ
  | 0, _, _ => none
  | m + 1, k, z => if z.isRight then some k else findRightStep3 st m (k + 1) (st z)

private lemma findRightStep3_sound (st : V3 ⊕ B3 → V3 ⊕ B3) (m k : ℕ) (z : V3 ⊕ B3)
    {j : ℕ} (h : findRightStep3 st m k z = some j) :
    k ≤ j ∧ j < k + m ∧ (st^[j - k] z).isRight = true := by
  induction m generalizing k z with
  | zero => simp [findRightStep3] at h
  | succ m ih =>
    dsimp only [findRightStep3] at h
    split_ifs at h with hr
    · cases h; exact ⟨le_rfl, by omega, by simpa using hr⟩
    · obtain ⟨h1, h2, h3⟩ := ih (k + 1) (st z) h
      refine ⟨by omega, by omega, ?_⟩
      rw [show j - k = (j - (k + 1)) + 1 by omega, Function.iterate_add_apply,
        Function.iterate_one]
      exact h3

private abbrev ClosedBdryNormProp (b₀ b₁ : Bool) : Prop :=
  ∀ b₂ c₀ c₁ c₂ : Bool,
    (c₀, c₁, c₂) ≠ (!(b₀ == b₁), !(b₁ == b₂), b₀ == b₂) → ∀ v : V3,
    (findRightStep3 (step3 false b₀ b₁ b₂ true true true c₀ c₁ c₂)
      8 0 (Sum.inl v)).isSome = true

private lemma omega3_closed_bdry_norm_ff : ClosedBdryNormProp false false := by decide

private lemma omega3_closed_bdry_norm_ft : ClosedBdryNormProp false true := by decide

private lemma omega3_closed_bdry_norm_tf : ClosedBdryNormProp true false := by decide

private lemma omega3_closed_bdry_norm_tt : ClosedBdryNormProp true true := by decide

private lemma coherent_ne_norm (isR e₁ e₂ e₃ d σ₀ σ₁ σ₂ : Bool)
    (hne : (σ₀, σ₁, σ₂) ≠ (!d, !d, d)) :
    (σ₀ == ((e₁ == e₂) == d), σ₁ == ((e₂ == e₃) == d), σ₂ == ((e₁ == e₃) == d)) ≠
      (!((e₁ != isR) == (e₂ != isR)), !((e₂ != isR) == (e₃ != isR)),
        (e₁ != isR) == (e₃ != isR)) := by
  revert isR e₁ e₂ e₃ d σ₀ σ₁ σ₂ hne; decide

private lemma omega3_closed_bdry_check :
    ∀ e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ : Bool,
      coherentBool e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ = true →
      let d := ((e₁ == e₂) == s₁₂)
      ∀ isR σ₀ σ₁ σ₂ : Bool, (σ₀, σ₁, σ₂) ≠ (!d, !d, d) → ∀ v : V3,
        ∃ j ∈ List.range 8,
          ((step3 isR e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂)^[j] (Sum.inl v)).isRight = true := by
  intro e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ hcoh d isR σ₀ σ₁ σ₂ hne v
  obtain ⟨h1, h2, h3⟩ := coherentBool_param e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ hcoh
  have hne' := coherent_ne_norm isR e₁ e₂ e₃ d σ₀ σ₁ σ₂ hne
  dsimp only [d] at hne'
  rw [← h1, ← h2, ← h3] at hne'
  have hsome :
      (findRightStep3
        (step3 false (e₁ != isR) (e₂ != isR) (e₃ != isR) true true true
          (σ₀ == s₁₂) (σ₁ == s₂₃) (σ₂ == s₁₃))
        8 0 (Sum.inl v)).isSome = true := by
    cases h0 : (e₁ != isR) <;> cases h1b : (e₂ != isR)
    · rw [h0, h1b] at hne'
      exact omega3_closed_bdry_norm_ff (e₃ != isR) (σ₀ == s₁₂) (σ₁ == s₂₃) (σ₂ == s₁₃) hne' v
    · rw [h0, h1b] at hne'
      exact omega3_closed_bdry_norm_ft (e₃ != isR) (σ₀ == s₁₂) (σ₁ == s₂₃) (σ₂ == s₁₃) hne' v
    · rw [h0, h1b] at hne'
      exact omega3_closed_bdry_norm_tf (e₃ != isR) (σ₀ == s₁₂) (σ₁ == s₂₃) (σ₂ == s₁₃) hne' v
    · rw [h0, h1b] at hne'
      exact omega3_closed_bdry_norm_tt (e₃ != isR) (σ₀ == s₁₂) (σ₁ == s₂₃) (σ₂ == s₁₃) hne' v
  cases hfind : findRightStep3
      (step3 false (e₁ != isR) (e₂ != isR) (e₃ != isR) true true true
        (σ₀ == s₁₂) (σ₁ == s₂₃) (σ₂ == s₁₃))
      8 0 (Sum.inl v) with
  | none => rw [hfind] at hsome; cases hsome
  | some j =>
    obtain ⟨_, hlt, hr⟩ := findRightStep3_sound _ 8 0 (Sum.inl v) hfind
    rw [← step3_eq_norm, Nat.sub_zero] at hr
    exact ⟨j, List.mem_range.mpr (by omega), hr⟩

private abbrev ClosedLoopCheckProp (isR d : Bool) : Prop :=
  ∀ e₁ e₂ e₃ : Bool,
    let s₁₂ := (e₁ == e₂) == d
    let s₂₃ := (e₂ == e₃) == d
    let s₁₃ := (e₁ == e₃) == d
    let st := step3 isR e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ (!d) (!d) d
    let w := weight3 s₁₂ s₂₃ s₁₃ (!d) (!d) d
    let v₀ : V3 := Sum.inl (0, false, e₁ != isR)
    st^[3] (Sum.inl v₀) = Sum.inl v₀ ∧
    (((List.range 3).map fun j ↦ st^[j] (Sum.inl v₀)).all fun z ↦ z.isLeft) = true ∧
    listNodupBool ((List.range 3).map fun j ↦ st^[j] (Sum.inl v₀)) = true ∧
    (((List.range 3).map fun j ↦ st^[j] (Sum.inl v₀)).map (Sum.elim w (0 : B3 → ℤ))).sum = 0 ∧
    (∀ v : V3,
      ((List.range 3).map fun j ↦ st^[j] (Sum.inl v₀)).elem (Sum.inl v) = true ∨
      ((List.range 3).map fun j ↦ st^[j] (Sum.inl v₀)).elem
        (Sum.inl (beta3Fun isR e₁ e₂ e₃ v)) = true ∨
      (findRightStep3 st 8 0 (Sum.inl v)).isSome = true)

private lemma omega3_closed_loop_check_ff : ClosedLoopCheckProp false false := by decide

private lemma omega3_closed_loop_check_fd (d : Bool) : ClosedLoopCheckProp false d := by
  cases d
  · exact omega3_closed_loop_check_ff
  · intro e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ st w v₀
    have hc := omega3_closed_loop_check_ff e₁ e₂ e₃
    dsimp only at hc ⊢
    have hst : st = step3 false e₁ e₂ e₃ ((e₁ == e₂) == false) ((e₂ == e₃) == false)
        ((e₁ == e₃) == false) (!false) (!false) false := by
      dsimp only [st, s₁₂, s₂₃, s₁₃]; simp only [bool_beq_false, Bool.not_true]
      simpa only [Bool.not_true] using step3_d_true false e₁ e₂ e₃ false false true
    have hw : w = fun v ↦ -weight3 ((e₁ == e₂) == false) ((e₂ == e₃) == false)
        ((e₁ == e₃) == false) (!false) (!false) false v := by
      funext v; dsimp only [w, s₁₂, s₂₃, s₁₃]; simp only [bool_beq_false, Bool.not_true]
      simpa only [Bool.not_true] using weight3_d_true e₁ e₂ e₃ false false true v
    rw [hst]
    refine ⟨hc.1, hc.2.1, hc.2.2.1, ?_, hc.2.2.2.2⟩
    let st0 := step3 false e₁ e₂ e₃ ((e₁ == e₂) == false) ((e₂ == e₃) == false)
        ((e₁ == e₃) == false) (!false) (!false) false
    let w0 := weight3 ((e₁ == e₂) == false) ((e₂ == e₃) == false)
        ((e₁ == e₃) == false) (!false) (!false) false
    have hsum_neg :
        (((List.range 3).map fun j ↦ st0^[j] (Sum.inl v₀)).map (Sum.elim w 0)).sum =
          -(((List.range 3).map fun j ↦ st0^[j] (Sum.inl v₀)).map (Sum.elim w0 0)).sum := by
      rw [← list_map_neg_sum]
      congr 1; refine List.map_congr_left fun z _ ↦ ?_
      cases z with | inl v => simp [hw, w0] | inr b => simp
    rw [hsum_neg, hc.2.2.2.1, neg_zero]

private lemma omega3_closed_loop_check_param (isR d : Bool) : ClosedLoopCheckProp isR d := by
  cases isR
  · exact omega3_closed_loop_check_fd d
  · intro e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ st w v₀
    have hc := omega3_closed_loop_check_fd d (!e₁) (!e₂) (!e₃)
    dsimp only at hc ⊢
    dsimp only [st, w, s₁₂, s₂₃, s₁₃, v₀]
    rw [← bool_beq_not_left_right e₁ e₂, ← bool_beq_not_left_right e₂ e₃,
      ← bool_beq_not_left_right e₁ e₃, bool_bne_true_eq, step3_true_eq, beta3Fun_true_eq]
    exact hc

private lemma omega3_closed_loop_check :
    ∀ e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ : Bool,
      coherentBool e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ = true →
      let d := ((e₁ == e₂) == s₁₂)
      ∀ isR : Bool,
      let st := step3 isR e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ (!d) (!d) d
      let w := weight3 s₁₂ s₂₃ s₁₃ (!d) (!d) d
      let v₀ : V3 := Sum.inl (0, false, e₁ != isR)
      st^[3] (Sum.inl v₀) = Sum.inl v₀ ∧
      (((List.range 3).map fun j ↦ st^[j] (Sum.inl v₀)).all fun z ↦ z.isLeft) = true ∧
      listNodupBool ((List.range 3).map fun j ↦ st^[j] (Sum.inl v₀)) = true ∧
      (((List.range 3).map fun j ↦ st^[j] (Sum.inl v₀)).map (Sum.elim w (0 : B3 → ℤ))).sum = 0 ∧
      (∀ v : V3,
        ((List.range 3).map fun j ↦ st^[j] (Sum.inl v₀)).elem (Sum.inl v) = true ∨
        ((List.range 3).map fun j ↦ st^[j] (Sum.inl v₀)).elem
          (Sum.inl (beta3Fun isR e₁ e₂ e₃ v)) = true ∨
        ∃ j ∈ List.range 8, (st^[j] (Sum.inl v)).isRight = true) := by
  intro e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ hcoh d isR st w v₀
  obtain ⟨h1, h2, h3⟩ := coherentBool_param e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ hcoh
  have hp := omega3_closed_loop_check_param isR d e₁ e₂ e₃
  dsimp only at hp
  dsimp only [d] at hp
  rw [← h1, ← h2, ← h3] at hp
  refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, fun v ↦ ?_⟩
  rcases hp.2.2.2.2 v with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ?_)
    cases hfind : findRightStep3 st 8 0 (Sum.inl v) with
    | none => rw [hfind] at h; cases h
    | some j =>
      obtain ⟨_, hlt, hr⟩ := findRightStep3_sound _ 8 0 (Sum.inl v) hfind
      rw [Nat.sub_zero] at hr
      exact ⟨j, List.mem_range.mpr (by omega), hr⟩

private lemma weight3_anti (s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂ : Bool) (z : V3 ⊕ B3) :
    Sum.elim (weight3 s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂) (0 : B3 → ℤ)
        (alpha3 s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂ z) =
      -Sum.elim (weight3 s₁₂ s₂₃ s₁₃ σ₀ σ₁ σ₂) (0 : B3 → ℤ) z := by
  rcases z with ((⟨idx, ih, d⟩ | b) | b)
  · fin_cases idx
    · cases s₁₂ <;> cases σ₀ <;> cases ih <;> cases d <;> rfl
    · cases s₂₃ <;> cases σ₁ <;> cases ih <;> cases d <;> rfl
    · cases s₁₃ <;> cases σ₂ <;> cases ih <;> cases d <;> rfl
  · rfl
  · rfl

private lemma sum_bool3_split (d : Bool) (f : Bool × Bool × Bool → ArrowPolyRing) :
    (∑ p : Bool × Bool × Bool, f p) =
      f (!d, d, !d) + f (d, !d, !d) + f (d, d, d) + f (d, d, !d) +
      (f (!d, !d, !d) + f (!d, !d, d) + f (!d, d, d) + f (d, !d, d)) := by
  cases d <;> simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.not_false, Bool.not_true] <;>
    ring

private lemma omega3_bucket_alg (d : Bool) :
    aBool (!d) * aBool (!d) * aBool (!d) * 1 +
      aBool (!d) * aBool (!d) * aBool d * arrowLoopVal +
      aBool (!d) * aBool d * aBool d * 1 +
      aBool d * aBool (!d) * aBool d * 1 =
      aBool d * aBool d * aBool (!d) * 1 := by
  cases d <;> simp only [aBool_def, arrowLoopVal_eq_sq, Bool.not_false, Bool.not_true,
    ↓reduceIte, Bool.false_eq_true]
  · calc
      arrowA * arrowA * arrowA * 1 + arrowA * arrowA * arrowAInv * -(arrowA ^ 2 + arrowAInv ^ 2) +
          arrowA * arrowAInv * arrowAInv * 1 + arrowAInv * arrowA * arrowAInv * 1
        = arrowA ^ 3 - arrowA * (arrowA * arrowAInv) * (arrowA ^ 2 + arrowAInv ^ 2) +
            2 * (arrowA * arrowAInv) * arrowAInv := by ring
      _ = arrowA ^ 3 - arrowA * (arrowA ^ 2 + arrowAInv ^ 2) + 2 * arrowAInv := by
            rw [arrowA_mul_arrowAInv]; ring
      _ = -(arrowA * arrowAInv) * arrowAInv + 2 * arrowAInv := by ring
      _ = arrowAInv := by rw [arrowA_mul_arrowAInv]; ring
      _ = arrowAInv * (arrowA * arrowAInv) := by rw [arrowA_mul_arrowAInv, mul_one]
      _ = arrowAInv * arrowAInv * arrowA * 1 := by ring
  · calc
      arrowAInv * arrowAInv * arrowAInv * 1 +
          arrowAInv * arrowAInv * arrowA * -(arrowA ^ 2 + arrowAInv ^ 2) +
          arrowAInv * arrowA * arrowA * 1 + arrowA * arrowAInv * arrowA * 1
        = arrowAInv ^ 3 - arrowAInv * (arrowA * arrowAInv) * (arrowA ^ 2 + arrowAInv ^ 2) +
            2 * (arrowA * arrowAInv) * arrowA := by ring
      _ = arrowAInv ^ 3 - arrowAInv * (arrowA ^ 2 + arrowAInv ^ 2) + 2 * arrowA := by
            rw [arrowA_mul_arrowAInv]; ring
      _ = -(arrowA * arrowAInv) * arrowA + 2 * arrowA := by ring
      _ = arrowA := by rw [arrowA_mul_arrowAInv]; ring
      _ = arrowA * (arrowA * arrowAInv) := by rw [arrowA_mul_arrowAInv, mul_one]
      _ = arrowA * arrowA * arrowAInv * 1 := by ring

private lemma omega3_locBeta_eq
    {p₁ q₁ p₂ q₂ p₃ q₃ : ℕ} (hp1 : p₁ ≠ q₁) (hp2 : p₂ ≠ q₂) (hp3 : p₃ ≠ q₃)
    {seg : Fin 3 → ℕ × ℕ} (hseg : ∀ i : Fin 3, (seg i).1 < (seg i).2)
    (hdisj_seg : ∀ i j : Fin 3, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hseg_disj : ∀ {i j : Fin 3}, i ≠ j → (seg i).2 < (seg j).1 ∨ (seg j).2 < (seg i).1)
    (hin0 : (seg 0).1 < p₁ ∧ p₁ < (seg 0).2 ∧ (seg 0).1 < q₁ ∧ q₁ < (seg 0).2)
    (hin1 : (seg 1).1 < p₂ ∧ p₂ < (seg 1).2 ∧ (seg 1).1 < q₂ ∧ q₂ < (seg 1).2)
    (hin2 : (seg 2).1 < p₃ ∧ p₃ < (seg 2).2 ∧ (seg 2).1 < q₃ ∧ q₃ < (seg 2).2)
    (isR : Bool) {Lset : GaussDiagram 1} (hL : Lset.IsWellFormed)
    (hinside : ∀ x ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin 3, (seg i).1 < endptPos (x, ih) ∧ endptPos (x, ih) < (seg i).2)
    (a0 a1 a2 : ↥Lset) (hcov : ∀ x : ↥Lset, x = a0 ∨ x = a1 ∨ x = a2)
    (hseg0 : endptPos (a0.1, false) = (if isR then q₁ else p₁) ∧
      endptPos (a2.1, false) = (if isR then p₁ else q₁))
    (hseg1 : endptPos (a0.1, true) = (if isR then q₂ else p₂) ∧
      endptPos (a1.1, false) = (if isR then p₂ else q₂))
    (hseg2 : endptPos (a2.1, true) = (if isR then q₃ else p₃) ∧
      endptPos (a1.1, true) = (if isR then p₃ else q₃))
    (eL : ↥Lset ≃ Fin 3) (he0 : eL a0 = 0) (he1 : eL a1 = 1) (he2 : eL a2 = 2) :
    ∀ v,
      Equiv.sumCongr (Equiv.prodCongr eL (Equiv.refl _)) (Equiv.refl _)
          (locBeta seg hL hseg hdisj_seg hinside v) =
        beta3 isR (decide (p₁ < q₁)) (decide (p₂ < q₂)) (decide (p₃ < q₃))
          (Equiv.sumCongr (Equiv.prodCongr eL (Equiv.refl _)) (Equiv.refl _) v) := by
  classical
  set e₁ := decide (p₁ < q₁)
  set e₂ := decide (p₂ < q₂)
  set e₃ := decide (p₃ < q₃)
  have hpt_seg0 : ∀ {p : ↥Lset × Bool}, (seg 0).1 < endptPos (p.1.1, p.2) →
      endptPos (p.1.1, p.2) < (seg 0).2 → p = (a0, false) ∨ p = (a2, false) := by
    rintro ⟨x, ih⟩ h1 h2
    have h01 := hseg_disj (by decide : (0 : Fin 3) ≠ 1)
    have h02 := hseg_disj (by decide : (0 : Fin 3) ≠ 2)
    rcases hcov x with rfl | rfl | rfl <;> cases ih
    · exact Or.inl rfl
    · exfalso; cases isR <;> simp only [hseg1.1, Bool.false_eq_true, ↓reduceIte] at h1 h2 <;>
        rcases h01 with _ | _ <;> omega
    · exfalso; cases isR <;> simp only [hseg1.2, Bool.false_eq_true, ↓reduceIte] at h1 h2 <;>
        rcases h01 with _ | _ <;> omega
    · exfalso; cases isR <;> simp only [hseg2.2, Bool.false_eq_true, ↓reduceIte] at h1 h2 <;>
        rcases h02 with _ | _ <;> omega
    · exact Or.inr rfl
    · exfalso; cases isR <;> simp only [hseg2.1, Bool.false_eq_true, ↓reduceIte] at h1 h2 <;>
        rcases h02 with _ | _ <;> omega
  have hpt_seg1 : ∀ {p : ↥Lset × Bool}, (seg 1).1 < endptPos (p.1.1, p.2) →
      endptPos (p.1.1, p.2) < (seg 1).2 → p = (a0, true) ∨ p = (a1, false) := by
    rintro ⟨x, ih⟩ h1 h2
    have h01 := hseg_disj (by decide : (0 : Fin 3) ≠ 1)
    have h12' := hseg_disj (by decide : (1 : Fin 3) ≠ 2)
    rcases hcov x with rfl | rfl | rfl <;> cases ih
    · exfalso; cases isR <;> simp only [hseg0.1, Bool.false_eq_true, ↓reduceIte] at h1 h2 <;>
        rcases h01 with _ | _ <;> omega
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso; cases isR <;> simp only [hseg2.2, Bool.false_eq_true, ↓reduceIte] at h1 h2 <;>
        rcases h12' with _ | _ <;> omega
    · exfalso; cases isR <;> simp only [hseg0.2, Bool.false_eq_true, ↓reduceIte] at h1 h2 <;>
        rcases h01 with _ | _ <;> omega
    · exfalso; cases isR <;> simp only [hseg2.1, Bool.false_eq_true, ↓reduceIte] at h1 h2 <;>
        rcases h12' with _ | _ <;> omega
  have hpt_seg2 : ∀ {p : ↥Lset × Bool}, (seg 2).1 < endptPos (p.1.1, p.2) →
      endptPos (p.1.1, p.2) < (seg 2).2 → p = (a2, true) ∨ p = (a1, true) := by
    rintro ⟨x, ih⟩ h1 h2
    have h02 := hseg_disj (by decide : (0 : Fin 3) ≠ 2)
    have h12' := hseg_disj (by decide : (1 : Fin 3) ≠ 2)
    rcases hcov x with rfl | rfl | rfl <;> cases ih
    · exfalso; cases isR <;> simp only [hseg0.1, Bool.false_eq_true, ↓reduceIte] at h1 h2 <;>
        rcases h02 with _ | _ <;> omega
    · exfalso; cases isR <;> simp only [hseg1.1, Bool.false_eq_true, ↓reduceIte] at h1 h2 <;>
        rcases h12' with _ | _ <;> omega
    · exfalso; cases isR <;> simp only [hseg1.2, Bool.false_eq_true, ↓reduceIte] at h1 h2 <;>
        rcases h12' with _ | _ <;> omega
    · exact Or.inr rfl
    · exfalso; cases isR <;> simp only [hseg0.2, Bool.false_eq_true, ↓reduceIte] at h1 h2 <;>
        rcases h02 with _ | _ <;> omega
    · exact Or.inl rfl
  let u0₁ : ↥Lset × Bool := if e₁ != isR then (a0, false) else (a2, false)
  let u0₂ : ↥Lset × Bool := if e₁ != isR then (a2, false) else (a0, false)
  let u1₁ : ↥Lset × Bool := if e₂ != isR then (a0, true) else (a1, false)
  let u1₂ : ↥Lset × Bool := if e₂ != isR then (a1, false) else (a0, true)
  let u2₁ : ↥Lset × Bool := if e₃ != isR then (a2, true) else (a1, true)
  let u2₂ : ↥Lset × Bool := if e₃ != isR then (a1, true) else (a2, true)
  have hu0 : (seg 0).1 < endptPos (u0₁.1.1, u0₁.2) ∧
      endptPos (u0₁.1.1, u0₁.2) < endptPos (u0₂.1.1, u0₂.2) ∧
      endptPos (u0₂.1.1, u0₂.2) < (seg 0).2 := by
    cases isR <;> cases h1 : e₁ <;> (
      simp only [u0₁, u0₂, h1, Bool.bne_false, Bool.bne_true, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, hseg0.1, hseg0.2]
      simp only [e₁, decide_eq_true_eq, decide_eq_false_iff_not] at h1; omega)
  have hu1 : (seg 1).1 < endptPos (u1₁.1.1, u1₁.2) ∧
      endptPos (u1₁.1.1, u1₁.2) < endptPos (u1₂.1.1, u1₂.2) ∧
      endptPos (u1₂.1.1, u1₂.2) < (seg 1).2 := by
    cases isR <;> cases h2 : e₂ <;> (
      simp only [u1₁, u1₂, h2, Bool.bne_false, Bool.bne_true, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, hseg1.1, hseg1.2]
      simp only [e₂, decide_eq_true_eq, decide_eq_false_iff_not] at h2; omega)
  have hu2 : (seg 2).1 < endptPos (u2₁.1.1, u2₁.2) ∧
      endptPos (u2₁.1.1, u2₁.2) < endptPos (u2₂.1.1, u2₂.2) ∧
      endptPos (u2₂.1.1, u2₂.2) < (seg 2).2 := by
    cases isR <;> cases h3 : e₃ <;> (
      simp only [u2₁, u2₂, h3, Bool.bne_false, Bool.bne_true, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, hseg2.1, hseg2.2]
      simp only [e₃, decide_eq_true_eq, decide_eq_false_iff_not] at h3; omega)
  have hβ_0 := locBeta_two_pts_seg seg hL hseg hdisj_seg hinside 0 u0₁ u0₂
    hu0.1 hu0.2.1 hu0.2.2 fun p h1 h2 ↦ by
      rcases hpt_seg0 h1 h2 with rfl | rfl <;> cases isR <;> cases h : e₁ <;> simp [u0₁, u0₂, h]
  have hβ_1 := locBeta_two_pts_seg seg hL hseg hdisj_seg hinside 1 u1₁ u1₂
    hu1.1 hu1.2.1 hu1.2.2 fun p h1 h2 ↦ by
      rcases hpt_seg1 h1 h2 with rfl | rfl <;> cases isR <;> cases h : e₂ <;> simp [u1₁, u1₂, h]
  have hβ_2 := locBeta_two_pts_seg seg hL hseg hdisj_seg hinside 2 u2₁ u2₂
    hu2.1 hu2.2.1 hu2.2.2 fun p h1 h2 ↦ by
      rcases hpt_seg2 h1 h2 with rfl | rfl <;> cases isR <;> cases h : e₃ <;> simp [u2₁, u2₂, h]
  rcases hβ_0 with ⟨h01, h02, h03, h04, h05, h06⟩
  rcases hβ_1 with ⟨h11, h12, h13, h14, h15, h16⟩
  rcases hβ_2 with ⟨h21, h22, h23, h24, h25, h26⟩
  rintro (⟨x, ih, d⟩ | ⟨i, d⟩)
  · rcases hcov x with rfl | rfl | rfl <;> cases ih
    · cases d <;> cases h : (e₁ != isR) <;>
        (simp only [u0₁, u0₂, h, ↓reduceIte, Bool.false_eq_true] at h02 h03 h05 h06
         (first | rw [h02] | rw [h03] | rw [h05] | rw [h06])
         simp [he0, he2, beta3, beta3Fun, segPair3, h])
    · cases d <;> cases h : (e₂ != isR) <;>
        (simp only [u1₁, u1₂, h, ↓reduceIte, Bool.false_eq_true] at h12 h13 h15 h16
         (first | rw [h12] | rw [h13] | rw [h15] | rw [h16])
         simp [he0, he1, beta3, beta3Fun, segPair3, h])
    · cases d <;> cases h : (e₂ != isR) <;>
        (simp only [u1₁, u1₂, h, ↓reduceIte, Bool.false_eq_true] at h12 h13 h15 h16
         (first | rw [h12] | rw [h13] | rw [h15] | rw [h16])
         simp [he0, he1, beta3, beta3Fun, segPair3, h])
    · cases d <;> cases h : (e₃ != isR) <;>
        (simp only [u2₁, u2₂, h, ↓reduceIte, Bool.false_eq_true] at h22 h23 h25 h26
         (first | rw [h22] | rw [h23] | rw [h25] | rw [h26])
         simp [he1, he2, beta3, beta3Fun, segPair3, h])
    · cases d <;> cases h : (e₁ != isR) <;>
        (simp only [u0₁, u0₂, h, ↓reduceIte, Bool.false_eq_true] at h02 h03 h05 h06
         (first | rw [h02] | rw [h03] | rw [h05] | rw [h06])
         simp [he0, he2, beta3, beta3Fun, segPair3, h])
    · cases d <;> cases h : (e₃ != isR) <;>
        (simp only [u2₁, u2₂, h, ↓reduceIte, Bool.false_eq_true] at h22 h23 h25 h26
         (first | rw [h22] | rw [h23] | rw [h25] | rw [h26])
         simp [he1, he2, beta3, beta3Fun, segPair3, h])
  · obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · cases d <;> cases h : (e₁ != isR) <;>
        (simp only [u0₁, u0₂, h, ↓reduceIte, Bool.false_eq_true] at h01 h04
         (first | rw [h01] | rw [h04]); simp [he0, he2, beta3, beta3Fun, segPair3, h])
    · cases d <;> cases h : (e₂ != isR) <;>
        (simp only [u1₁, u1₂, h, ↓reduceIte, Bool.false_eq_true] at h11 h14
         (first | rw [h11] | rw [h14]); simp [he0, he1, beta3, beta3Fun, segPair3, h])
    · cases d <;> cases h : (e₃ != isR) <;>
        (simp only [u2₁, u2₂, h, ↓reduceIte, Bool.false_eq_true] at h21 h24
         (first | rw [h21] | rw [h24]); simp [he1, he2, beta3, beta3Fun, segPair3, h])

private lemma omega3_side_sum
    {D₀ : GaussDiagram 1} {p₁ q₁ p₂ q₂ p₃ q₃ : ℕ} {s₁₂ s₂₃ s₁₃ : Bool}
    (hD₀ : D₀.IsWellFormed) (hp1 : p₁ ≠ q₁) (hp2 : p₂ ≠ q₂) (hp3 : p₃ ≠ q₃)
    {seg : Fin 3 → ℕ × ℕ} (hseg : ∀ i : Fin 3, (seg i).1 < (seg i).2)
    (hdisj_seg : ∀ i j : Fin 3, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin 3, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (hseg_disj : ∀ {i j : Fin 3}, i ≠ j → (seg i).2 < (seg j).1 ∨ (seg j).2 < (seg i).1)
    (hin0 : (seg 0).1 < p₁ ∧ p₁ < (seg 0).2 ∧ (seg 0).1 < q₁ ∧ q₁ < (seg 0).2)
    (hin1 : (seg 1).1 < p₂ ∧ p₂ < (seg 1).2 ∧ (seg 1).1 < q₂ ∧ q₂ < (seg 1).2)
    (hin2 : (seg 2).1 < p₃ ∧ p₃ < (seg 2).2 ∧ (seg 2).1 < q₃ ∧ q₃ < (seg 2).2)
    (isR : Bool) (Lset : GaussDiagram 1) (hL : Lset.IsWellFormed)
    (hDL : (Lset ∪ D₀).IsWellFormed) (hLne : Lset.Nonempty)
    (hinside : ∀ x ∈ Lset, ∀ ih : Bool,
      ∃ i : Fin 3, (seg i).1 < endptPos (x, ih) ∧ endptPos (x, ih) < (seg i).2)
    (a0 a1 a2 : ↥Lset)
    (ha0_s : a0.1.isPositive = s₁₂) (ha1_s : a1.1.isPositive = s₂₃)
    (ha2_s : a2.1.isPositive = s₁₃)
    (ha01 : a0 ≠ a1) (ha02 : a0 ≠ a2) (ha12 : a1 ≠ a2)
    (hcov : ∀ x : ↥Lset, x = a0 ∨ x = a1 ∨ x = a2)
    (hseg0 : endptPos (a0.1, false) = (if isR then q₁ else p₁) ∧
      endptPos (a2.1, false) = (if isR then p₁ else q₁))
    (hseg1 : endptPos (a0.1, true) = (if isR then q₂ else p₂) ∧
      endptPos (a1.1, false) = (if isR then p₂ else q₂))
    (hseg2 : endptPos (a2.1, true) = (if isR then q₃ else p₃) ∧
      endptPos (a1.1, true) = (if isR then p₃ else q₃)) (σ₀ : D₀ → Bool) :
    (∑ σ_L : Lset → Bool, arrowStateTerm hDL fun x ↦
      if hx : x.1 ∈ Lset then σ_L ⟨x.1, hx⟩
      else σ₀ ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩) =
    ∑ p : Bool × Bool × Bool,
      MvPolynomial.C (aBool p.1 * aBool p.2.1 * aBool p.2.2) *
      closedPart (alpha3 s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2)
        (beta3 isR (decide (p₁ < q₁)) (decide (p₂ < q₂)) (decide (p₃ < q₃)))
        (weight3 s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2) *
      (MvPolynomial.C (∏ b : D₀, if σ₀ b then arrowA else arrowAInv) *
        closedPart (extAlpha D₀ 3 σ₀) (extBeta seg hD₀ hseg hdisj_seg hav) (extWeight D₀ 3 σ₀) *
        loopTerm (Equiv.sumCongr
          (retBdry (alpha3 s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2)
            (beta3 isR (decide (p₁ < q₁)) (decide (p₂ < q₂)) (decide (p₃ < q₃)))
            (alpha3_inv s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2)
            (beta3_inv isR (decide (p₁ < q₁)) (decide (p₂ < q₂)) (decide (p₃ < q₃))))
          (retBdry (extAlpha D₀ 3 σ₀) (extBeta seg hD₀ hseg hdisj_seg hav)
            (extAlpha_involutive D₀ 3 σ₀) (extBeta_involutive seg hD₀ hseg hdisj_seg hav)))
          (Equiv.sumComm B3 B3)
          (Sum.elim
            (bdryWeight (extAlpha D₀ 3 σ₀) (extBeta seg hD₀ hseg hdisj_seg hav)
              (extWeight D₀ 3 σ₀))
            (bdryWeight (alpha3 s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2)
              (beta3 isR (decide (p₁ < q₁)) (decide (p₂ < q₂)) (decide (p₃ < q₃)))
              (weight3 s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2)))) := by
  classical
  let e₁ := decide (p₁ < q₁)
  let e₂ := decide (p₂ < q₂)
  let e₃ := decide (p₃ < q₃)
  let eL : ↥Lset ≃ Fin 3 :=
    { toFun := fun x ↦ if x = a0 then 0 else if x = a1 then 1 else 2
      invFun := fun i ↦ match i with | 0 => a0 | 1 => a1 | 2 => a2
      left_inv := fun x ↦ by
        rcases hcov x with rfl | rfl | rfl
        · simp
        · simp [ha01.symm]
        · simp [ha02.symm, ha12.symm]
      right_inv := fun i ↦ by
        obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
        · simp
        · simp [ha01.symm]
        · simp [ha02.symm, ha12.symm] }
  let e : (↥Lset × Bool × Bool) ⊕ (Fin 3 × Bool) ≃ V3 :=
    Equiv.sumCongr (Equiv.prodCongr eL (Equiv.refl _)) (Equiv.refl _)
  have he0 : eL a0 = 0 := by simp [eL]
  have he1 : eL a1 = 1 := by simp [eL, ha01.symm]
  have he2 : eL a2 = 2 := by simp [eL, ha02.symm, ha12.symm]
  have hβ_eq := omega3_locBeta_eq hp1 hp2 hp3 hseg hdisj_seg hseg_disj hin0 hin1 hin2
    isR hL hinside a0 a1 a2 hcov hseg0 hseg1 hseg2 eL he0 he1 he2
  let mkσL : Bool → Bool → Bool → Lset → Bool := fun b₀ b₁ b₂ x ↦
    if x = a0 then b₀ else if x = a1 then b₁ else b₂
  have hret_of : ∀ (b₀ b₁ b₂ : Bool),
      let σL := mkσL b₀ b₁ b₂
      retBdry (localAlpha Lset 3 σL) (locBeta seg hL hseg hdisj_seg hinside)
        (localAlpha_involutive Lset 3 σL) (locBeta_involutive seg hL hseg hdisj_seg hinside) =
        retBdry (alpha3 s₁₂ s₂₃ s₁₃ b₀ b₁ b₂) (beta3 isR e₁ e₂ e₃)
          (alpha3_inv s₁₂ s₂₃ s₁₃ b₀ b₁ b₂) (beta3_inv isR e₁ e₂ e₃) ∧
      bdryWeight (localAlpha Lset 3 σL) (locBeta seg hL hseg hdisj_seg hinside)
        (localWeight Lset 3 σL) =
        bdryWeight (alpha3 s₁₂ s₂₃ s₁₃ b₀ b₁ b₂) (beta3 isR e₁ e₂ e₃)
          (weight3 s₁₂ s₂₃ s₁₃ b₀ b₁ b₂) ∧
      closedPart (localAlpha Lset 3 σL) (locBeta seg hL hseg hdisj_seg hinside)
        (localWeight Lset 3 σL) =
        closedPart (alpha3 s₁₂ s₂₃ s₁₃ b₀ b₁ b₂) (beta3 isR e₁ e₂ e₃)
          (weight3 s₁₂ s₂₃ s₁₃ b₀ b₁ b₂) := by
    intro b₀ b₁ b₂ σL
    have hα_eq : ∀ z, Equiv.sumCongr e (Equiv.refl B3) (localAlpha Lset 3 σL z) =
        alpha3 s₁₂ s₂₃ s₁₃ b₀ b₁ b₂ (Equiv.sumCongr e (Equiv.refl B3) z) := by
      rintro ((⟨x, ih, d⟩ | ⟨i, d⟩) | ⟨i, d⟩)
      · rcases hcov x with rfl | rfl | rfl
        · simp [localAlpha_inl_inl, diagramAlpha_apply, alpha3, alpha3Fun, e, he0, σL, mkσL,
            ha0_s]
        · simp [localAlpha_inl_inl, diagramAlpha_apply, alpha3, alpha3Fun, e, he1, σL, mkσL,
            ha01.symm, ha1_s]
        · simp [localAlpha_inl_inl, diagramAlpha_apply, alpha3, alpha3Fun, e, he2, σL, mkσL,
            ha02.symm, ha12.symm, ha2_s]
      · simp [alpha3, alpha3Fun, e]
      · simp [alpha3, alpha3Fun, e]
    have hw_eq : ∀ v, weight3 s₁₂ s₂₃ s₁₃ b₀ b₁ b₂ (e v) = localWeight Lset 3 σL v := by
      rintro (⟨x, ih, d⟩ | ⟨i, d⟩)
      · rcases hcov x with rfl | rfl | rfl
        · simp [e, he0, weight3, σL, mkσL, GaussArrow.signInt_def, ha0_s]
        · simp [e, he1, weight3, σL, mkσL, ha01.symm, GaussArrow.signInt_def, ha1_s]
        · simp [e, he2, weight3, σL, mkσL, ha02.symm, ha12.symm, GaussArrow.signInt_def, ha2_s]
      · simp [e, weight3]
    have hr := retBdry_bdryWeight_of_equiv e (localAlpha_involutive Lset 3 σL)
      (locBeta_involutive seg hL hseg hdisj_seg hinside)
      (alpha3_inv s₁₂ s₂₃ s₁₃ b₀ b₁ b₂) (beta3_inv isR e₁ e₂ e₃)
      hα_eq hβ_eq hw_eq (step3 isR e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ b₀ b₁ b₂)
      (retStep_3 isR e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ b₀ b₁ b₂) (0, false)
      (omega3_ret_check isR e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ b₀ b₁ b₂)
    exact ⟨hr.1, hr.2.1, closedPart_congr_equiv e hα_eq hβ_eq hw_eq⟩
  have hprod_L : ∀ (b₀ b₁ b₂ : Bool),
      (∏ x : Lset, if mkσL b₀ b₁ b₂ x then arrowA else arrowAInv) =
        aBool b₀ * aBool b₁ * aBool b₂ := by
    intro b₀ b₁ b₂
    rw [Fintype.prod_equiv eL _
      (fun i ↦ match i with | 0 => aBool b₀ | 1 => aBool b₁ | 2 => aBool b₂)
      fun x ↦ by
        rcases hcov x with rfl | rfl | rfl
        · simp [he0, mkσL, aBool_def]
        · simp [he1, mkσL, ha01.symm, aBool_def]
        · simp [he2, mkσL, ha02.symm, ha12.symm, aBool_def]]
    rw [Fin.prod_univ_three]
  let eFin3 : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
    { toFun := fun f ↦ (f 0, f 1, f 2)
      invFun := fun p i ↦ match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
      left_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  let eBool3 : (Lset → Bool) ≃ Bool × Bool × Bool :=
    (Equiv.arrowCongr eL (Equiv.refl Bool)).trans eFin3
  rw [Fintype.sum_equiv eBool3 _ (fun p ↦ arrowStateTerm hDL fun x ↦
      if hx : x.1 ∈ Lset then mkσL p.1 p.2.1 p.2.2 ⟨x.1, hx⟩
      else σ₀ ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩)
    fun f ↦ by
      congr 1; funext x; by_cases hx : x.1 ∈ Lset
      · rcases hcov ⟨x.1, hx⟩ with hxa | hxa | hxa
        · simp [hx, hxa, mkσL, eBool3, eFin3, eL]
        · simp [hx, hxa, mkσL, eBool3, eFin3, eL, ha01.symm]
        · simp [hx, hxa, mkσL, eBool3, eFin3, eL, ha02.symm, ha12.symm]
      · simp [hx]]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hfac := arrowStateTerm_segment_factor hD₀ hL hDL hLne seg hseg hdisj_seg hav hinside
    (mkσL p.1 p.2.1 p.2.2) σ₀
  have hr := hret_of p.1 p.2.1 p.2.2
  rw [hfac, hprod_L, hr.1, hr.2.1, hr.2.2]
  ring

private noncomputable def omega3Term3 (e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ : Bool)
    (outer : Equiv.Perm B3 → (B3 → ℤ) → ArrowPolyRing)
    (isR : Bool) (p : Bool × Bool × Bool) : ArrowPolyRing :=
  MvPolynomial.C (aBool p.1 * aBool p.2.1 * aBool p.2.2) *
  closedPart (alpha3 s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2) (beta3 isR e₁ e₂ e₃)
    (weight3 s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2) *
  outer (retBdry (alpha3 s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2) (beta3 isR e₁ e₂ e₃)
      (alpha3_inv s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2) (beta3_inv isR e₁ e₂ e₃))
    (bdryWeight (alpha3 s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2) (beta3 isR e₁ e₂ e₃)
      (weight3 s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2))

private lemma omega3_ret3 (e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ isR : Bool) (p : Bool × Bool × Bool) :
    (∀ b : B3, retBdry (alpha3 s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2) (beta3 isR e₁ e₂ e₃)
        (alpha3_inv s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2) (beta3_inv isR e₁ e₂ e₃) b =
      retTarget (0, false) (step3 isR e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2) b) ∧
    (∀ b : B3, bdryWeight (alpha3 s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2) (beta3 isR e₁ e₂ e₃)
        (weight3 s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2) b =
      retSum (0, false) (step3 isR e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2)
        (weight3 s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2) b) := by
  have hc := omega3_ret_check isR e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2
  refine ⟨fun b ↦ ?_, fun b ↦ ?_⟩
  · exact (retBdry_bdryWeight_of_spec (alpha3_inv s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2)
      (beta3_inv isR e₁ e₂ e₃) (weight3 s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2)
      (retStep_3 isR e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2) b _
      (hc b).1 (hc b).2.1 (hc b).2.2).1
  · exact (retBdry_bdryWeight_of_spec (alpha3_inv s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2)
      (beta3_inv isR e₁ e₂ e₃) (weight3 s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2)
      (retStep_3 isR e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2) b _
      (hc b).1 (hc b).2.1 (hc b).2.2).2

private lemma omega3_cp_bdry {e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ : Bool}
    (hcohB : coherentBool e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ = true) (isR : Bool) (p : Bool × Bool × Bool)
    (hne : p ≠ (!((e₁ == e₂) == s₁₂), !((e₁ == e₂) == s₁₂), ((e₁ == e₂) == s₁₂))) :
    closedPart (alpha3 s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2) (beta3 isR e₁ e₂ e₃)
      (weight3 s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2) = 1 :=
  closedPart_eq_one_of_bdry_range _ (step3 isR e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2)
    (retStep_3 isR e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2) 8
    (omega3_closed_bdry_check e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ hcohB isR p.1 p.2.1 p.2.2 hne)

private lemma omega3_cp_loop {e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ : Bool}
    (hcohB : coherentBool e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ = true) (isR : Bool) :
    let d := (e₁ == e₂) == s₁₂
    closedPart (alpha3 s₁₂ s₂₃ s₁₃ (!d) (!d) d) (beta3 isR e₁ e₂ e₃)
      (weight3 s₁₂ s₂₃ s₁₃ (!d) (!d) d) = MvPolynomial.C arrowLoopVal := by
  intro d
  have hlc := omega3_closed_loop_check e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ hcohB isR
  exact closedPart_eq_arrowLoopVal_of_cycle
    (alpha3_inv s₁₂ s₂₃ s₁₃ (!d) (!d) d) (beta3_inv isR e₁ e₂ e₃)
    (weight3_anti s₁₂ s₂₃ s₁₃ (!d) (!d) d)
    (step3 isR e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ (!d) (!d) d)
    (retStep_3 isR e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ (!d) (!d) d)
    (Sum.inl (0, false, e₁ != isR)) 3 (by decide) hlc.1 hlc.2.1
    (nodup_of_listNodupBool hlc.2.2.1) hlc.2.2.2.1
    fun v ↦ by
      rcases hlc.2.2.2.2 v with h | h | h
      · exact Or.inl (List.mem_of_elem_eq_true h)
      · exact Or.inr (Or.inl (List.mem_of_elem_eq_true h))
      · exact Or.inr (Or.inr h)

private lemma omega3_diag_eq {e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ : Bool}
    (hcohB : coherentBool e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ = true)
    (outer : Equiv.Perm B3 → (B3 → ℤ) → ArrowPolyRing) :
    let d := (e₁ == e₂) == s₁₂
    ∀ p ∈ [(!d, d, !d), (d, !d, !d), (d, d, d)],
      omega3Term3 e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ outer false p =
        omega3Term3 e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ outer true p := by
  intro d p hp
  have hne : p ≠ (!d, !d, d) := by
    rcases List.mem_cons.mp hp with rfl | hp
    · intro h; cases d <;> simp at h
    · rcases List.mem_cons.mp hp with rfl | hp
      · intro h; cases d <;> simp at h
      · rw [List.mem_singleton.mp hp]; intro h; cases d <;> simp at h
  have hchk := omega3_ret_diag_check e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ hcohB p hp
  have hrL := omega3_ret3 e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ false p
  have hrR := omega3_ret3 e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ true p
  dsimp only [omega3Term3]
  rw [omega3_cp_bdry hcohB false p hne, omega3_cp_bdry hcohB true p hne]
  congr 2
  · refine Equiv.ext fun b ↦ ?_
    rw [hrL.1 b, hrR.1 b]
    exact (hchk b).1
  · funext b
    rw [hrL.2 b, hrR.2 b]
    exact (hchk b).2

private lemma omega3_bucket_eq {e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ : Bool}
    (hcohB : coherentBool e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ = true)
    (outer : Equiv.Perm B3 → (B3 → ℤ) → ArrowPolyRing) (isR : Bool) :
    let d := (e₁ == e₂) == s₁₂
    omega3Term3 e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ outer isR (!d, !d, !d) +
      omega3Term3 e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ outer isR (!d, !d, d) +
      omega3Term3 e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ outer isR (!d, d, d) +
      omega3Term3 e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ outer isR (d, !d, d) =
    omega3Term3 e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ outer (!isR) (d, d, !d) := by
  intro d
  have hout : ∀ p ∈ [(!d, !d, !d), (!d, !d, d), (!d, d, d), (d, !d, d)],
      outer (retBdry (alpha3 s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2) (beta3 isR e₁ e₂ e₃)
          (alpha3_inv s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2) (beta3_inv isR e₁ e₂ e₃))
        (bdryWeight (alpha3 s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2) (beta3 isR e₁ e₂ e₃)
          (weight3 s₁₂ s₂₃ s₁₃ p.1 p.2.1 p.2.2)) =
      outer (retBdry (alpha3 s₁₂ s₂₃ s₁₃ d d (!d)) (beta3 (!isR) e₁ e₂ e₃)
          (alpha3_inv s₁₂ s₂₃ s₁₃ d d (!d)) (beta3_inv (!isR) e₁ e₂ e₃))
        (bdryWeight (alpha3 s₁₂ s₂₃ s₁₃ d d (!d)) (beta3 (!isR) e₁ e₂ e₃)
          (weight3 s₁₂ s₂₃ s₁₃ d d (!d))) := by
    intro p hp
    have hchk := omega3_ret_bucket_check e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ hcohB isR p hp
    have hr1 := omega3_ret3 e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ isR p
    have hr0 := omega3_ret3 e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ (!isR) (d, d, !d)
    congr 1
    · refine Equiv.ext fun b ↦ ?_
      rw [hr1.1 b, hr0.1 b]
      exact (hchk b).1
    · funext b
      rw [hr1.2 b, hr0.2 b]
      exact (hchk b).2
  have hne_d : ∀ b : Bool, (!b) ≠ b := by decide
  dsimp only [omega3Term3]
  rw [omega3_cp_bdry hcohB isR (!d, !d, !d) fun h ↦ hne_d d (congrArg (fun x ↦ x.2.2) h),
    omega3_cp_loop hcohB isR,
    omega3_cp_bdry hcohB isR (!d, d, d) fun h ↦ hne_d d (congrArg (fun x ↦ x.2.1) h).symm,
    omega3_cp_bdry hcohB isR (d, !d, d) fun h ↦ hne_d d (congrArg Prod.fst h).symm,
    omega3_cp_bdry hcohB (!isR) (d, d, !d) fun h ↦ hne_d d (congrArg (fun x ↦ x.2.2) h),
    hout (!d, !d, !d) (by simp), hout (!d, !d, d) (by simp),
    hout (!d, d, d) (by simp), hout (d, !d, d) (by simp)]
  have halg := congrArg (fun z : LaurentPolynomial ℤ ↦ MvPolynomial.C z *
    outer (retBdry (alpha3 s₁₂ s₂₃ s₁₃ d d (!d)) (beta3 (!isR) e₁ e₂ e₃)
        (alpha3_inv s₁₂ s₂₃ s₁₃ d d (!d)) (beta3_inv (!isR) e₁ e₂ e₃))
      (bdryWeight (alpha3 s₁₂ s₂₃ s₁₃ d d (!d)) (beta3 (!isR) e₁ e₂ e₃)
        (weight3 s₁₂ s₂₃ s₁₃ d d (!d)))) (omega3_bucket_alg d)
  simpa only [map_add, map_mul, map_one, add_mul] using halg

private lemma omega3_core_eq {e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ : Bool}
    (hcohB : coherentBool e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ = true)
    (outer : Equiv.Perm B3 → (B3 → ℤ) → ArrowPolyRing) :
    (∑ p : Bool × Bool × Bool, omega3Term3 e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ outer false p) =
      ∑ p : Bool × Bool × Bool, omega3Term3 e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ outer true p := by
  let d := (e₁ == e₂) == s₁₂
  have hd1 := omega3_diag_eq hcohB outer (!d, d, !d) (by simp [d])
  have hd2 := omega3_diag_eq hcohB outer (d, !d, !d) (by simp [d])
  have hd3 := omega3_diag_eq hcohB outer (d, d, d) (by simp [d])
  have hbL := omega3_bucket_eq hcohB outer false
  have hbR := omega3_bucket_eq hcohB outer true
  simp only [Bool.not_false, Bool.not_true] at hbL hbR
  rw [sum_bool3_split d (omega3Term3 e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ outer false),
    sum_bool3_split d (omega3Term3 e₁ e₂ e₃ s₁₂ s₂₃ s₁₃ outer true),
    hd1, hd2, hd3, hbL, hbR, add_right_comm]

private lemma omega3_sum_eq
    {D₀ : GaussDiagram 1} {p₁ q₁ p₂ q₂ p₃ q₃ : ℕ} {s₁₂ s₂₃ s₁₃ : Bool}
    (hD₀ : D₀.IsWellFormed) (hp1 : p₁ ≠ q₁) (hp2 : p₂ ≠ q₂) (hp3 : p₃ ≠ q₃)
    {seg : Fin 3 → ℕ × ℕ} (hseg : ∀ i : Fin 3, (seg i).1 < (seg i).2)
    (hdisj_seg : ∀ i j : Fin 3, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin 3, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (hseg_disj : ∀ {i j : Fin 3}, i ≠ j → (seg i).2 < (seg j).1 ∨ (seg j).2 < (seg i).1)
    (hin0 : (seg 0).1 < p₁ ∧ p₁ < (seg 0).2 ∧ (seg 0).1 < q₁ ∧ q₁ < (seg 0).2)
    (hin1 : (seg 1).1 < p₂ ∧ p₂ < (seg 1).2 ∧ (seg 1).1 < q₂ ∧ q₂ < (seg 1).2)
    (hin2 : (seg 2).1 < p₃ ∧ p₃ < (seg 2).2 ∧ (seg 2).1 < q₃ ∧ q₃ < (seg 2).2)
    (hcohB : coherentBool (decide (p₁ < q₁)) (decide (p₂ < q₂)) (decide (p₃ < q₃))
      s₁₂ s₂₃ s₁₃ = true)
    {L_L L_R : GaussDiagram 1}
    (hL_L : L_L.IsWellFormed) (hL_R : L_R.IsWellFormed)
    (hD_wf_u : (L_L ∪ D₀).IsWellFormed) (hD'_wf_u : (L_R ∪ D₀).IsWellFormed)
    (hne_L : L_L.Nonempty) (hne_R : L_R.Nonempty)
    (hinside_L : ∀ x ∈ L_L, ∀ ih : Bool,
      ∃ i : Fin 3, (seg i).1 < endptPos (x, ih) ∧ endptPos (x, ih) < (seg i).2)
    (hinside_R : ∀ x ∈ L_R, ∀ ih : Bool,
      ∃ i : Fin 3, (seg i).1 < endptPos (x, ih) ∧ endptPos (x, ih) < (seg i).2)
    (aL0 aL1 aL2 : ↥L_L) (haL0_s : aL0.1.isPositive = s₁₂)
    (haL1_s : aL1.1.isPositive = s₂₃) (haL2_s : aL2.1.isPositive = s₁₃)
    (haL01 : aL0 ≠ aL1) (haL02 : aL0 ≠ aL2) (haL12 : aL1 ≠ aL2)
    (hcovL : ∀ x : ↥L_L, x = aL0 ∨ x = aL1 ∨ x = aL2)
    (hsegL0 : endptPos (aL0.1, false) = p₁ ∧ endptPos (aL2.1, false) = q₁)
    (hsegL1 : endptPos (aL0.1, true) = p₂ ∧ endptPos (aL1.1, false) = q₂)
    (hsegL2 : endptPos (aL2.1, true) = p₃ ∧ endptPos (aL1.1, true) = q₃)
    (aR0 aR1 aR2 : ↥L_R) (haR0_s : aR0.1.isPositive = s₁₂)
    (haR1_s : aR1.1.isPositive = s₂₃) (haR2_s : aR2.1.isPositive = s₁₃)
    (haR01 : aR0 ≠ aR1) (haR02 : aR0 ≠ aR2) (haR12 : aR1 ≠ aR2)
    (hcovR : ∀ x : ↥L_R, x = aR0 ∨ x = aR1 ∨ x = aR2)
    (hsegR0 : endptPos (aR0.1, false) = q₁ ∧ endptPos (aR2.1, false) = p₁)
    (hsegR1 : endptPos (aR0.1, true) = q₂ ∧ endptPos (aR1.1, false) = p₂)
    (hsegR2 : endptPos (aR2.1, true) = q₃ ∧ endptPos (aR1.1, true) = p₃)
    (σ₀ : D₀ → Bool) :
    (∑ σ_L : L_L → Bool, arrowStateTerm hD_wf_u fun x ↦
      if hx : x.1 ∈ L_L then σ_L ⟨x.1, hx⟩
      else σ₀ ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩) =
    (∑ σ_L : L_R → Bool, arrowStateTerm hD'_wf_u fun x ↦
      if hx : x.1 ∈ L_R then σ_L ⟨x.1, hx⟩
      else σ₀ ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩) := by
  have hL_sum := omega3_side_sum hD₀ hp1 hp2 hp3 hseg hdisj_seg hav hseg_disj hin0 hin1 hin2
    false L_L hL_L hD_wf_u hne_L hinside_L aL0 aL1 aL2 haL0_s haL1_s haL2_s
    haL01 haL02 haL12 hcovL hsegL0 hsegL1 hsegL2 σ₀
  have hR_sum := omega3_side_sum hD₀ hp1 hp2 hp3 hseg hdisj_seg hav hseg_disj hin0 hin1 hin2
    true L_R hL_R hD'_wf_u hne_R hinside_R aR0 aR1 aR2 haR0_s haR1_s haR2_s
    haR01 haR02 haR12 hcovR hsegR0 hsegR1 hsegR2 σ₀
  let outer : Equiv.Perm B3 → (B3 → ℤ) → ArrowPolyRing := fun r bw ↦
    MvPolynomial.C (∏ b : D₀, if σ₀ b then arrowA else arrowAInv) *
    closedPart (extAlpha D₀ 3 σ₀) (extBeta seg hD₀ hseg hdisj_seg hav) (extWeight D₀ 3 σ₀) *
    loopTerm (Equiv.sumCongr r (retBdry (extAlpha D₀ 3 σ₀) (extBeta seg hD₀ hseg hdisj_seg hav)
        (extAlpha_involutive D₀ 3 σ₀) (extBeta_involutive seg hD₀ hseg hdisj_seg hav)))
      (Equiv.sumComm B3 B3)
      (Sum.elim (bdryWeight (extAlpha D₀ 3 σ₀) (extBeta seg hD₀ hseg hdisj_seg hav)
        (extWeight D₀ 3 σ₀)) bw)
  rw [hL_sum, hR_sum]
  exact omega3_core_eq hcohB outer

private lemma arrowPoly_omega3_scaled {D D' D₀ : GaussDiagram 1}
    {p₁ q₁ p₂ q₂ p₃ q₃ : ℕ} {s₁₂ s₂₃ s₁₃ : Bool}
    (hD₀ : D₀.IsWellFormed)
    (hD_eq : D = insert ⟨0, p₁, 0, p₂, s₁₂⟩ (insert ⟨0, q₂, 0, q₃, s₂₃⟩
      (insert ⟨0, q₁, 0, p₃, s₁₃⟩ D₀)))
    (hD'_eq : D' = insert ⟨0, q₁, 0, q₂, s₁₂⟩ (insert ⟨0, p₂, 0, p₃, s₂₃⟩
      (insert ⟨0, p₁, 0, q₃, s₁₃⟩ D₀)))
    (ha₁₂ : (⟨0, p₁, 0, p₂, s₁₂⟩ : GaussArrow 1) ∉ D₀)
    (ha₂₃ : (⟨0, q₂, 0, q₃, s₂₃⟩ : GaussArrow 1) ∉ D₀)
    (ha₁₃ : (⟨0, q₁, 0, p₃, s₁₃⟩ : GaussArrow 1) ∉ D₀)
    (ha'₁₂ : (⟨0, q₁, 0, q₂, s₁₂⟩ : GaussArrow 1) ∉ D₀)
    (ha'₂₃ : (⟨0, p₂, 0, p₃, s₂₃⟩ : GaussArrow 1) ∉ D₀)
    (ha'₁₃ : (⟨0, p₁, 0, q₃, s₁₃⟩ : GaussArrow 1) ∉ D₀)
    (hp1 : p₁ ≠ q₁) (hp2 : p₂ ≠ q₂) (hp3 : p₃ ≠ q₃)
    (h12 : DisjointSegments p₁ q₁ p₂ q₂) (h23 : DisjointSegments p₂ q₂ p₃ q₃)
    (h13 : DisjointSegments p₁ q₁ p₃ q₃)
    (hcoh : Omega3SignCoherent p₁ q₁ p₂ q₂ p₃ q₃ s₁₂ s₂₃ s₁₃)
    (hav0 : ∀ b ∈ D₀, AvoidsSegment b 0 p₁ q₁ ∧ AvoidsSegment b 0 p₂ q₂ ∧ AvoidsSegment b 0 p₃ q₃)
    (seg : Fin 3 → ℕ × ℕ) (hseg : ∀ i : Fin 3, (seg i).1 < (seg i).2)
    (hdisj_seg : ∀ i j : Fin 3, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin 3, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (hin0 : (seg 0).1 < p₁ ∧ p₁ < (seg 0).2 ∧ (seg 0).1 < q₁ ∧ q₁ < (seg 0).2)
    (hin1 : (seg 1).1 < p₂ ∧ p₂ < (seg 1).2 ∧ (seg 1).1 < q₂ ∧ q₂ < (seg 1).2)
    (hin2 : (seg 2).1 < p₃ ∧ p₃ < (seg 2).2 ∧ (seg 2).1 < q₃ ∧ q₃ < (seg 2).2) :
    arrowPoly D = arrowPoly D' := by
  classical
  set a₁₂ : GaussArrow 1 := ⟨0, p₁, 0, p₂, s₁₂⟩
  set a₂₃ : GaussArrow 1 := ⟨0, q₂, 0, q₃, s₂₃⟩
  set a₁₃ : GaussArrow 1 := ⟨0, q₁, 0, p₃, s₁₃⟩
  set a'₁₂ : GaussArrow 1 := ⟨0, q₁, 0, q₂, s₁₂⟩
  set a'₂₃ : GaussArrow 1 := ⟨0, p₂, 0, p₃, s₂₃⟩
  set a'₁₃ : GaussArrow 1 := ⟨0, p₁, 0, q₃, s₁₃⟩
  have hne₁₂_₂₃ : a₁₂ ≠ a₂₃ := fun h ↦ by
    rcases h12 with ⟨_, _, _⟩; have : p₁ = q₂ := congrArg GaussArrow.tailPos h; omega
  have hne₁₂_₁₃ : a₁₂ ≠ a₁₃ := fun h ↦ hp1 (congrArg GaussArrow.tailPos h)
  have hne₂₃_₁₃ : a₂₃ ≠ a₁₃ := fun h ↦ hp3.symm (congrArg GaussArrow.headPos h)
  have hne'₁₂_₂₃ : a'₁₂ ≠ a'₂₃ := fun h ↦ by
    rcases h12 with ⟨_, _, _⟩; have : q₁ = p₂ := congrArg GaussArrow.tailPos h; omega
  have hne'₁₂_₁₃ : a'₁₂ ≠ a'₁₃ := fun h ↦ hp1.symm (congrArg GaussArrow.tailPos h)
  have hne'₂₃_₁₃ : a'₂₃ ≠ a'₁₃ := fun h ↦ hp3 (congrArg GaussArrow.headPos h)
  let L_L : GaussDiagram 1 := {a₁₂, a₂₃, a₁₃}
  let L_R : GaussDiagram 1 := {a'₁₂, a'₂₃, a'₁₃}
  have hD_u : D = L_L ∪ D₀ := by rw [hD_eq]; ext x; simp [L_L, Finset.mem_insert]
  have hD'_u : D' = L_R ∪ D₀ := by rw [hD'_eq]; ext x; simp [L_R, Finset.mem_insert]
  have hD_wf : D.IsWellFormed := hD_eq ▸ isWellFormed_omega3_side_one h12 h23 h13 hav0 hD₀
    (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
  have hD'_wf : D'.IsWellFormed := hD'_eq ▸ isWellFormed_omega3_side_one h12 h23 h13 hav0 hD₀
    (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
  have hL_L : L_L.IsWellFormed := hD_wf.subset (hD_u ▸ Finset.subset_union_left)
  have hL_R : L_R.IsWellFormed := hD'_wf.subset (hD'_u ▸ Finset.subset_union_left)
  have hinside_L : ∀ x ∈ L_L, ∀ ih : Bool,
      ∃ i : Fin 3, (seg i).1 < endptPos (x, ih) ∧ endptPos (x, ih) < (seg i).2 := by
    intro x hx ih
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · cases ih <;> simp only [endptPos_def, Bool.false_eq_true, ↓reduceIte] <;>
        [exact ⟨0, hin0.1, hin0.2.1⟩; exact ⟨1, hin1.1, hin1.2.1⟩]
    · rcases Finset.mem_insert.mp hx' with rfl | hx''
      · cases ih <;> simp only [endptPos_def, Bool.false_eq_true, ↓reduceIte] <;>
          [exact ⟨1, hin1.2.2.1, hin1.2.2.2⟩; exact ⟨2, hin2.2.2.1, hin2.2.2.2⟩]
      · rw [Finset.mem_singleton.mp hx'']; cases ih <;> simp only [endptPos_def, Bool.false_eq_true,
          ↓reduceIte] <;> [exact ⟨0, hin0.2.2.1, hin0.2.2.2⟩; exact ⟨2, hin2.1, hin2.2.1⟩]
  have hinside_R : ∀ x ∈ L_R, ∀ ih : Bool,
      ∃ i : Fin 3, (seg i).1 < endptPos (x, ih) ∧ endptPos (x, ih) < (seg i).2 := by
    intro x hx ih
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · cases ih <;> simp only [endptPos_def, Bool.false_eq_true, ↓reduceIte] <;>
        [exact ⟨0, hin0.2.2.1, hin0.2.2.2⟩; exact ⟨1, hin1.2.2.1, hin1.2.2.2⟩]
    · rcases Finset.mem_insert.mp hx' with rfl | hx''
      · cases ih <;> simp only [endptPos_def, Bool.false_eq_true, ↓reduceIte] <;>
          [exact ⟨1, hin1.1, hin1.2.1⟩; exact ⟨2, hin2.1, hin2.2.1⟩]
      · rw [Finset.mem_singleton.mp hx'']; cases ih <;> simp only [endptPos_def, Bool.false_eq_true,
          ↓reduceIte] <;> [exact ⟨0, hin0.1, hin0.2.1⟩; exact ⟨2, hin2.2.2.1, hin2.2.2.2⟩]
  have hdisj_L : Disjoint L_L D₀ := disjoint_of_inside_avoids seg hseg hav hinside_L
  have hdisj_R : Disjoint L_R D₀ := disjoint_of_inside_avoids seg hseg hav hinside_R
  have hne_L : L_L.Nonempty := ⟨a₁₂, Finset.mem_insert_self _ _⟩
  have hne_R : L_R.Nonempty := ⟨a'₁₂, Finset.mem_insert_self _ _⟩
  have hseg_disj : ∀ {i j : Fin 3}, i ≠ j →
      (seg i).2 < (seg j).1 ∨ (seg j).2 < (seg i).1 := fun {i j} hij ↦ by
    have h := (disjointSegments_iff (seg i).1 (seg i).2 (seg j).1 (seg j).2).mp (hdisj_seg i j hij)
    rw [min_eq_left (hseg i).le, max_eq_right (hseg i).le,
      min_eq_left (hseg j).le, max_eq_right (hseg j).le] at h; exact h.2.2
  have hcohB : coherentBool (decide (p₁ < q₁)) (decide (p₂ < q₂)) (decide (p₃ < q₃))
      s₁₂ s₂₃ s₁₃ = true := coherentBool_of_omega3SignCoherent hcoh
  have hD_wf_u : (L_L ∪ D₀).IsWellFormed := hD_u ▸ hD_wf
  have hD'_wf_u : (L_R ∪ D₀).IsWellFormed := hD'_u ▸ hD'_wf
  let aL0 : ↥L_L := ⟨a₁₂, Finset.mem_insert_self _ _⟩
  let aL1 : ↥L_L := ⟨a₂₃, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  let aL2 : ↥L_L :=
    ⟨a₁₃, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  let aR0 : ↥L_R := ⟨a'₁₂, Finset.mem_insert_self _ _⟩
  let aR1 : ↥L_R := ⟨a'₂₃, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  let aR2 : ↥L_R :=
    ⟨a'₁₃, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  have hcovL : ∀ x : ↥L_L, x = aL0 ∨ x = aL1 ∨ x = aL2 := fun x ↦ by
    rcases Finset.mem_insert.mp x.2 with hx | hx <;> [exact Or.inl (Subtype.ext hx);
      rcases Finset.mem_insert.mp hx with hx' | hx' <;>
        [exact Or.inr (Or.inl (Subtype.ext hx'));
          exact Or.inr (Or.inr (Subtype.ext (Finset.mem_singleton.mp hx')))]]
  have hcovR : ∀ x : ↥L_R, x = aR0 ∨ x = aR1 ∨ x = aR2 := fun x ↦ by
    rcases Finset.mem_insert.mp x.2 with hx | hx <;> [exact Or.inl (Subtype.ext hx);
      rcases Finset.mem_insert.mp hx with hx' | hx' <;>
        [exact Or.inr (Or.inl (Subtype.ext hx'));
          exact Or.inr (Or.inr (Subtype.ext (Finset.mem_singleton.mp hx')))]]
  have hwr : diagramWrithe D = diagramWrithe D' := by
    have hL : diagramWrithe D = a₁₂.signInt + a₂₃.signInt + a₁₃.signInt + diagramWrithe D₀ := by
      rw [hD_eq, diagramWrithe_def, Finset.sum_insert (by simp [hne₁₂_₂₃, hne₁₂_₁₃, ha₁₂]),
        Finset.sum_insert (by simp [hne₂₃_₁₃, ha₂₃]), Finset.sum_insert ha₁₃,
        ← diagramWrithe_def]; ring
    have hR : diagramWrithe D' = a'₁₂.signInt + a'₂₃.signInt + a'₁₃.signInt + diagramWrithe D₀ := by
      rw [hD'_eq, diagramWrithe_def, Finset.sum_insert (by simp [hne'₁₂_₂₃, hne'₁₂_₁₃, ha'₁₂]),
        Finset.sum_insert (by simp [hne'₂₃_₁₃, ha'₂₃]), Finset.sum_insert ha'₁₃,
        ← diagramWrithe_def]; ring
    rw [hL, hR]; simp [a₁₂, a₂₃, a₁₃, a'₁₂, a'₂₃, a'₁₃, GaussArrow.signInt_def]
  have hL_sum_eq :
      (∑ σ : ↥(L_L ∪ D₀) → Bool, arrowStateTerm hD_wf_u σ) =
        ∑ σ : ↥(L_R ∪ D₀) → Bool, arrowStateTerm hD'_wf_u σ := by
    rw [sum_union_factor hdisj_L, sum_union_factor hdisj_R]
    refine Finset.sum_congr rfl fun σ₀ _ ↦ ?_
    exact omega3_sum_eq hD₀ hp1 hp2 hp3 hseg hdisj_seg hav hseg_disj hin0 hin1 hin2 hcohB
      hL_L hL_R hD_wf_u hD'_wf_u hne_L hne_R hinside_L hinside_R
      aL0 aL1 aL2 rfl rfl rfl
      (fun h ↦ hne₁₂_₂₃ (congrArg Subtype.val h))
      (fun h ↦ hne₁₂_₁₃ (congrArg Subtype.val h))
      (fun h ↦ hne₂₃_₁₃ (congrArg Subtype.val h))
      hcovL ⟨by simp [aL0, a₁₂, endptPos_def], by simp [aL2, a₁₃, endptPos_def]⟩
      ⟨by simp [aL0, a₁₂, endptPos_def], by simp [aL1, a₂₃, endptPos_def]⟩
      ⟨by simp [aL2, a₁₃, endptPos_def], by simp [aL1, a₂₃, endptPos_def]⟩
      aR0 aR1 aR2 rfl rfl rfl
      (fun h ↦ hne'₁₂_₂₃ (congrArg Subtype.val h))
      (fun h ↦ hne'₁₂_₁₃ (congrArg Subtype.val h))
      (fun h ↦ hne'₂₃_₁₃ (congrArg Subtype.val h))
      hcovR ⟨by simp [aR0, a'₁₂, endptPos_def], by simp [aR2, a'₁₃, endptPos_def]⟩
      ⟨by simp [aR0, a'₁₂, endptPos_def], by simp [aR1, a'₂₃, endptPos_def]⟩
      ⟨by simp [aR2, a'₁₃, endptPos_def], by simp [aR1, a'₂₃, endptPos_def]⟩ σ₀
  rw [arrowPoly_of_isWellFormed hD_wf, arrowPoly_of_isWellFormed hD'_wf, hwr]
  have hcastL : (∑ σ : D → Bool, arrowStateTerm hD_wf σ) =
      ∑ σ : ↥(L_L ∪ D₀) → Bool, arrowStateTerm hD_wf_u σ := by subst hD_u; rfl
  have hcastR : (∑ σ : D' → Bool, arrowStateTerm hD'_wf σ) =
      ∑ σ : ↥(L_R ∪ D₀) → Bool, arrowStateTerm hD'_wf_u σ := by subst hD'_u; rfl
  rw [hcastL, hcastR, hL_sum_eq]

/-- Invariance of `arrowPoly` under a Reidemeister III (`Ω₃`) move across all `16` sign-coherent
configurations. -/
theorem arrowPoly_omega3 {D D' : GaussDiagram 1} (h₃ : IsOmega3Move D D') :
    arrowPoly D = arrowPoly D' := by
  rcases h₃ with ⟨D₀, c₁, c₂, c₃, p₁, q₁, p₂, q₂, p₃, q₃, s₁₂, s₂₃, s₁₃, hrest⟩
  dsimp only at hrest
  have hc1 : c₁ = 0 := Subsingleton.elim _ _; subst hc1
  have hc2 : c₂ = 0 := Subsingleton.elim _ _; subst hc2
  have hc3 : c₃ = 0 := Subsingleton.elim _ _; subst hc3
  rcases hrest with ⟨hD, hD', ha12, ha23, ha13, ha'12, ha'23, ha'13,
    hp1, hp2, hp3, hds12, hds23, hds13, hcoh, hav⟩
  have h12 := hds12 rfl; have h23 := hds23 rfl; have h13 := hds13 rfl
  by_cases hD₀ : D₀.IsWellFormed
  · let D₀' := reparamDiagram scale3 D₀
    let p₁' := scale3 0 p₁; let q₁' := scale3 0 q₁
    let p₂' := scale3 0 p₂; let q₂' := scale3 0 q₂
    let p₃' := scale3 0 p₃; let q₃' := scale3 0 q₃
    have hinj := GaussArrow.reparam_injective (fun i ↦ (strictMono_scale3 i).injective)
    have hD₀' : D₀'.IsWellFormed :=
      (isWellFormed_reparamDiagram_iff (fun i ↦ (strictMono_scale3 i).injective) D₀).mpr hD₀
    have hmem_not : ∀ (x y : ℕ) (s : Bool),
        (⟨0, x, 0, y, s⟩ : GaussArrow 1) ∉ D₀ →
        (⟨0, scale3 0 x, 0, scale3 0 y, s⟩ : GaussArrow 1) ∉ D₀' := by
      intro x y s hx hm
      dsimp only [D₀'] at hm
      rw [reparamDiagram_def, Finset.mem_image] at hm
      rcases hm with ⟨b, hb, hba⟩
      have hrep : (⟨0, x, 0, y, s⟩ : GaussArrow 1).reparam scale3 =
          ⟨0, scale3 0 x, 0, scale3 0 y, s⟩ := rfl
      rw [← hrep] at hba
      exact hx (hinj hba ▸ hb)
    have hds_scale : ∀ a b c d : ℕ, DisjointSegments a b c d →
        DisjointSegments (scale3 0 a) (scale3 0 b) (scale3 0 c) (scale3 0 d) := by
      intro a b c d h
      rcases h with ⟨_, _, hord⟩
      simp only [disjointSegments_iff, scale3_apply]
      refine ⟨by omega, by omega, ?_⟩
      rcases hord with _ | _ <;> [left; right] <;> omega
    have h12' : DisjointSegments p₁' q₁' p₂' q₂' := hds_scale p₁ q₁ p₂ q₂ h12
    have h23' : DisjointSegments p₂' q₂' p₃' q₃' := hds_scale p₂ q₂ p₃ q₃ h23
    have h13' : DisjointSegments p₁' q₁' p₃' q₃' := hds_scale p₁ q₁ p₃ q₃ h13
    have hcoh' : Omega3SignCoherent p₁' q₁' p₂' q₂' p₃' q₃' s₁₂ s₂₃ s₁₃ := by
      rcases hcoh with ⟨h1, h2⟩
      have hss (x y : ℕ) : segmentSign (scale3 0 x) (scale3 0 y) = segmentSign x y := by
        simp only [segmentSign_def, scale3_apply]
        split_ifs with h h' h' <;> first | rfl | omega
      refine ⟨?_, ?_⟩ <;> simp only [p₁', q₁', p₂', q₂', p₃', q₃', hss] <;> assumption
    have hav0' : ∀ b ∈ D₀', AvoidsSegment b 0 p₁' q₁' ∧ AvoidsSegment b 0 p₂' q₂' ∧
        AvoidsSegment b 0 p₃' q₃' := by
      have hav_sc : ∀ (x : GaussArrow 1) (a b : ℕ), AvoidsSegment x 0 a b →
          AvoidsSegment (x.reparam scale3) 0 (scale3 0 a) (scale3 0 b) := fun x a b hxb ↦ by
        have h1 := hxb.1 (Subsingleton.elim _ _); have h2 := hxb.2 (Subsingleton.elim _ _)
        simp only [avoidsSegment_iff, GaussArrow.tailPos_reparam, GaussArrow.headPos_reparam,
          scale3_apply]
        exact ⟨fun _ ↦ by rcases h1 with _ | _ <;> omega,
          fun _ ↦ by rcases h2 with _ | _ <;> omega⟩
      intro b hb; dsimp only [D₀'] at hb; rw [reparamDiagram_def, Finset.mem_image] at hb
      rcases hb with ⟨x, hx, rfl⟩; have hxb := hav x hx
      exact ⟨hav_sc x p₁ q₁ hxb.1, hav_sc x p₂ q₂ hxb.2.1, hav_sc x p₃ q₃ hxb.2.2⟩
    let seg : Fin 3 → ℕ × ℕ := fun i ↦ match i with
      | 0 => (3 * min p₁ q₁ + 1, 3 * max p₁ q₁ + 3)
      | 1 => (3 * min p₂ q₂ + 1, 3 * max p₂ q₂ + 3)
      | 2 => (3 * min p₃ q₃ + 1, 3 * max p₃ q₃ + 3)
    have hseg : ∀ i : Fin 3, (seg i).1 < (seg i).2 := fun i ↦ by
      fin_cases i <;> simp only [seg] <;> omega
    have hdisj_seg : ∀ i j : Fin 3, i ≠ j →
        DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2 := fun i j hij ↦ by
      have hds_seg : ∀ a b c d : ℕ, DisjointSegments a b c d →
          DisjointSegments (3 * min a b + 1) (3 * max a b + 3)
            (3 * min c d + 1) (3 * max c d + 3) := fun a b c d ⟨_, _, hord⟩ ↦ by
        rw [disjointSegments_iff]; refine ⟨by omega, by omega, ?_⟩
        rcases hord with _ | _ <;> [left; right] <;> omega
      have hds_symm : ∀ a b c d : ℕ, DisjointSegments a b c d → DisjointSegments c d a b :=
        fun a b c d ⟨hab, hcd, hord⟩ ↦ ⟨hcd, hab, hord.symm⟩
      fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij
      · exact hds_seg _ _ _ _ h12
      · exact hds_seg _ _ _ _ h13
      · exact hds_seg _ _ _ _ (hds_symm _ _ _ _ h12)
      · exact hds_seg _ _ _ _ h23
      · exact hds_seg _ _ _ _ (hds_symm _ _ _ _ h13)
      · exact hds_seg _ _ _ _ (hds_symm _ _ _ _ h23)
    have hav' : ∀ b ∈ D₀', ∀ i : Fin 3, AvoidsSegment b 0 (seg i).1 (seg i).2 := by
      have hav_sg : ∀ (x : GaussArrow 1) (a b : ℕ), AvoidsSegment x 0 a b →
          AvoidsSegment (x.reparam scale3) 0 (3 * min a b + 1) (3 * max a b + 3) :=
        fun x a b hxb ↦ by
          have h1 := hxb.1 (Subsingleton.elim _ _); have h2 := hxb.2 (Subsingleton.elim _ _)
          rw [avoidsSegment_iff]; simp only [GaussArrow.tailPos_reparam, GaussArrow.headPos_reparam,
            scale3_apply]
          exact ⟨fun _ ↦ by rcases h1 with _ | _ <;> omega,
            fun _ ↦ by rcases h2 with _ | _ <;> omega⟩
      intro b hb i; dsimp only [D₀'] at hb; rw [reparamDiagram_def, Finset.mem_image] at hb
      rcases hb with ⟨x, hx, rfl⟩; have hxb := hav x hx
      fin_cases i <;> [exact hav_sg x p₁ q₁ hxb.1; exact hav_sg x p₂ q₂ hxb.2.1;
        exact hav_sg x p₃ q₃ hxb.2.2]
    have hrepD : reparamDiagram scale3 D = insert ⟨0, p₁', 0, p₂', s₁₂⟩
        (insert ⟨0, q₂', 0, q₃', s₂₃⟩ (insert ⟨0, q₁', 0, p₃', s₁₃⟩ D₀')) := by
      rw [hD, reparamDiagram_def, Finset.image_insert, Finset.image_insert, Finset.image_insert,
        ← reparamDiagram_def]; rfl
    have hrepD' : reparamDiagram scale3 D' = insert ⟨0, q₁', 0, q₂', s₁₂⟩
        (insert ⟨0, p₂', 0, p₃', s₂₃⟩ (insert ⟨0, p₁', 0, q₃', s₁₃⟩ D₀')) := by
      rw [hD', reparamDiagram_def, Finset.image_insert, Finset.image_insert, Finset.image_insert,
        ← reparamDiagram_def]; rfl
    rw [← arrowPoly_reparamDiagram strictMono_scale3 D,
      ← arrowPoly_reparamDiagram strictMono_scale3 D']
    exact arrowPoly_omega3_scaled hD₀' hrepD hrepD'
      (hmem_not p₁ p₂ s₁₂ ha12) (hmem_not q₂ q₃ s₂₃ ha23) (hmem_not q₁ p₃ s₁₃ ha13)
      (hmem_not q₁ q₂ s₁₂ ha'12) (hmem_not p₂ p₃ s₂₃ ha'23) (hmem_not p₁ q₃ s₁₃ ha'13)
      (by simp only [p₁', q₁', scale3_apply]; omega)
      (by simp only [p₂', q₂', scale3_apply]; omega)
      (by simp only [p₃', q₃', scale3_apply]; omega)
      h12' h23' h13' hcoh' hav0' seg hseg hdisj_seg hav'
      (by simp only [seg, p₁', q₁', scale3_apply]; omega)
      (by simp only [seg, p₂', q₂', scale3_apply]; omega)
      (by simp only [seg, p₃', q₃', scale3_apply]; omega)
  · have hnwf3 : ∀ {x y z : GaussArrow 1}, ¬(insert x (insert y (insert z D₀))).IsWellFormed :=
      fun {x y z} h ↦ hD₀ (h.subset (Finset.Subset.trans (Finset.subset_insert _ _)
        (Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _))))
    rw [arrowPoly_of_not_isWellFormed (hD ▸ hnwf3), arrowPoly_of_not_isWellFormed (hD' ▸ hnwf3)]

end PaperLib.KnotTheory.Virtual
