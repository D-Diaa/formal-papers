/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.KnotTheory.PDCode.Kauffman
public import PaperLib.KnotTheory.Tangle.RationalTangle.ConwayMutation

import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.SumCongr
import TauCeti.Algebra.TemperleyLieb.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Diagrammatic 2-Tangles and Temperley--Lieb Kauffman-Bracket Calculus

This module develops a diagrammatic 2-tangle calculus `TanglePD` on `TauCeti.PDCode` and
evaluates its two-strand Temperley--Lieb (`TL_2`) Kauffman-bracket state vector `(u, v)`:

1. **Perfect matching pair contraction**: recursive contraction of paired boundary points on
   `TauCeti.PerfectMatching`, preserving total loop counts.
2. **Diagrammatic 2-tangles and `TL_2` bracket calculus**: `TanglePD n`, state connectivity
   `TanglePD.stateConnectivity`, planarity `TanglePD.IsPlanar`, tangle operations (`hsum`,
   `vsum`, `rot90`, `mirror`, `numeratorClosure`, `denominatorClosure`, `glueClosure`),
   the `TL_2` state vector `tangleStateVector` and algebra map `tangleTL2`, and exact
   `TauCeti.PDCode.kauffmanBracket` composition formulas including Krebes's gluing linearity
   formula `kauffmanBracket_glueClosure`.

All results are proved under standard Lean axioms.
-/

public section

namespace KnotTheory.BMWTangleJonesRoots

open PaperLib.KnotTheory TauCeti TauCeti.PDCode TauCeti.TemperleyLieb

/-! ### Section 1: Perfect Matching Pair Contraction -/

section MatchingContraction

variable {α β γ δ : Type*}

private def sumMatching (M₁ : PerfectMatching α) (M₂ : PerfectMatching β) :
    PerfectMatching (α ⊕ β) :=
  PerfectMatching.mk (Equiv.Perm.sumCongr M₁.val M₂.val)
    (fun x ↦ by cases x with | inl a => simp [M₁.apply_apply] | inr b => simp [M₂.apply_apply])
    (fun x ↦ by cases x with | inl a => simp [M₁.apply_ne] | inr b => simp [M₂.apply_ne])

private lemma sumMatching_val (M₁ : PerfectMatching α) (M₂ : PerfectMatching β) :
    (sumMatching M₁ M₂).val = Equiv.Perm.sumCongr M₁.val M₂.val :=
  PerfectMatching.val_mk _ _ _

private lemma congr_sumMatching (e₁ : α ≃ γ) (e₂ : β ≃ δ)
    (M₁ : PerfectMatching α) (M₂ : PerfectMatching β) :
    PerfectMatching.congr (e₁.sumCongr e₂) (sumMatching M₁ M₂) =
      sumMatching (PerfectMatching.congr e₁ M₁) (PerfectMatching.congr e₂ M₂) := by
  apply PerfectMatching.ext; intro x; cases x <;> simp [sumMatching_val]

private def swapBoolMatching : PerfectMatching Bool :=
  PerfectMatching.ofInvolutive Bool.not_not (by intro b; cases b <;> decide)

@[simp] private lemma swapBoolMatching_val (b : Bool) : swapBoolMatching.val b = !b :=
  PerfectMatching.ofInvolutive_apply _ _ b

private def pairsMatching (k : ℕ) : PerfectMatching (Fin k × Bool) :=
  PerfectMatching.mk (Equiv.prodCongrRight fun _ ↦ swapBoolMatching.val)
    (fun x ↦ Prod.ext rfl (swapBoolMatching.apply_apply x.2))
    (fun x h ↦ swapBoolMatching.apply_ne x.2 (congrArg Prod.snd h))

private lemma pairsMatching_val (k : ℕ) (x : Fin k × Bool) :
    (pairsMatching k).val x = (x.1, !x.2) := by
  rcases x with ⟨i, b⟩; simp [pairsMatching, PerfectMatching.val_mk]

private noncomputable def matchingLoops (M₁ M₂ : PerfectMatching α) : ℕ :=
  orbitCount (M₁.val * M₂.val) / 2

private lemma matchingLoops_comm (M₁ M₂ : PerfectMatching α) :
    matchingLoops M₁ M₂ = matchingLoops M₂ M₁ := by simp [matchingLoops, orbitCount_mul_comm]

private lemma matchingLoops_congr (e : α ≃ γ) (M₁ M₂ : PerfectMatching α) :
    matchingLoops (PerfectMatching.congr e M₁) (PerfectMatching.congr e M₂) =
      matchingLoops M₁ M₂ := by
  have hmul : e.permCongr M₁.val * e.permCongr M₂.val = e.permCongr (M₁.val * M₂.val) := by
    ext x; simp [Equiv.permCongr_apply]
  simp only [matchingLoops, PerfectMatching.congr_val, hmul, Equiv.orbitCount_permCongr]

private lemma matchingLoops_sumMatching [Finite α] [Finite β]
    (A₁ A₂ : PerfectMatching α) (B₁ B₂ : PerfectMatching β) :
    matchingLoops (sumMatching A₁ B₁) (sumMatching A₂ B₂) =
      matchingLoops A₁ A₂ + matchingLoops B₁ B₂ := by
  classical
  rcases A₁.property.even_orbitCount_mul A₂.property with ⟨kA, hkA⟩
  rcases B₁.property.even_orbitCount_mul B₂.property with ⟨kB, hkB⟩
  have hmul : (sumMatching A₁ B₁).val * (sumMatching A₂ B₂).val =
      Equiv.Perm.sumCongr (A₁.val * A₂.val) (B₁.val * B₂.val) := by
    ext x; cases x <;> simp [sumMatching_val]
  simp only [matchingLoops, hmul, Equiv.Perm.orbitCount_sumCongr, hkA, hkB]; omega

private lemma matchingLoops_swapBool_self :
    matchingLoops swapBoolMatching swapBoolMatching = 1 := by
  have h1 : swapBoolMatching.val * swapBoolMatching.val = 1 := by ext b; cases b <;> simp
  simp [matchingLoops, h1, orbitCount_one]

private lemma isRight_of_val_false (M : PerfectMatching (α ⊕ Bool))
    (h : M.val (.inr false) = .inr true) : ∀ b : Bool, (M.val (.inr b)).isRight := fun b ↦ by
  cases b
  · rw [h]; rfl
  · rw [M.apply_eq_of_apply_eq h]; rfl

private lemma eq_sumMatching_swapBool (M : PerfectMatching (α ⊕ Bool))
    (h : M.val (.inr false) = .inr true) :
    M = sumMatching (M.restrictInl (isRight_of_val_false M h)) swapBoolMatching := by
  apply PerfectMatching.ext; intro x; cases x with
  | inl a => simp [sumMatching_val, PerfectMatching.inl_restrictInl_val]
  | inr b => cases b <;> simp [sumMatching_val, h, M.apply_eq_of_apply_eq h]

private def contractPair [DecidableEq α] (M : PerfectMatching (α ⊕ Bool)) :
    PerfectMatching α × ℕ :=
  if h : M.val (.inr false) = .inr true then (M.restrictInl (isRight_of_val_false M h), 1)
  else
    let M' := M.reconnect (.inr false) (.inr true)
    (M'.restrictInl (isRight_of_val_false M' (PerfectMatching.reconnect_val_self (D := M)
      (by simp))), 0)

private lemma contractPair_val [DecidableEq α] (M : PerfectMatching (α ⊕ Bool)) (a : α) :
    Sum.inl ((contractPair M).1.val a) =
      if M.val (.inr false) = .inr true then M.val (.inl a)
      else (M.reconnect (.inr false) (.inr true)).val (.inl a) := by
  unfold contractPair; split_ifs with h <;> exact PerfectMatching.inl_restrictInl_val _ _ a

private lemma contractPair_val_eq [DecidableEq α] (M : PerfectMatching (α ⊕ Bool)) (a : α) :
    (contractPair M).1.val a =
      match (if M.val (.inr false) = .inr true then M.val (.inl a)
        else (M.reconnect (.inr false) (.inr true)).val (.inl a)) with
      | .inl b => b | .inr _ => a := by rw [← contractPair_val M a]

private lemma contractPair_snd [DecidableEq α] (M : PerfectMatching (α ⊕ Bool)) :
    (contractPair M).2 = if M.val (.inr false) = .inr true then 1 else 0 := by
  unfold contractPair; split_ifs <;> rfl

private lemma matchingLoops_contractPair [Finite α] [DecidableEq α]
    (M : PerfectMatching (α ⊕ Bool)) (T : PerfectMatching α) :
    matchingLoops (sumMatching T swapBoolMatching) M =
      matchingLoops T (contractPair M).1 + (contractPair M).2 := by
  unfold contractPair; split_ifs with h
  · conv_lhs => rw [eq_sumMatching_swapBool M h]
    rw [matchingLoops_sumMatching, matchingLoops_swapBool_self]
  · set M' := M.reconnect (.inr false) (.inr true)
    have h' : M'.val (.inr false) = .inr true :=
      PerfectMatching.reconnect_val_self (D := M) (by simp)
    have hTa : (sumMatching T swapBoolMatching).val (.inr false) = .inr true := by
      simp [sumMatching_val]
    have hrec := M.orbitCount_mul_reconnect (T := (sumMatching T swapBoolMatching).val)
      (a := .inr false) ((sumMatching T swapBoolMatching).apply_apply _)
      ((sumMatching T swapBoolMatching).apply_ne _) (by rw [hTa]; exact h)
    have hm' : matchingLoops (sumMatching T swapBoolMatching) M' =
        matchingLoops T (M'.restrictInl (isRight_of_val_false M' h')) + 1 := by
      conv_lhs => rw [eq_sumMatching_swapBool M' h']
      rw [matchingLoops_sumMatching, matchingLoops_swapBool_self]
    simp only [hTa, matchingLoops, Nat.add_zero] at hrec hm' ⊢; dsimp only [M'] at hm' hrec; omega

private lemma contractPair_congr [DecidableEq α] [DecidableEq γ]
    (e : α ≃ γ) (M : PerfectMatching (α ⊕ Bool)) :
    contractPair (PerfectMatching.congr (e.sumCongr (Equiv.refl Bool)) M) =
      (PerfectMatching.congr e (contractPair M).1, (contractPair M).2) := by
  set M1 := PerfectMatching.congr (e.sumCongr (Equiv.refl Bool)) M
  have hiff : M1.val (.inr false) = .inr true ↔ M.val (.inr false) = .inr true := by
    simp only [M1, PerfectMatching.congr_val_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
      Equiv.refl_symm, Equiv.refl_apply, Sum.map_inr]
    cases M.val (.inr false) <;> simp
  refine Prod.ext (PerfectMatching.ext fun c ↦ ?_) (by simp [contractPair_snd, hiff])
  apply Sum.inl.inj (β := Bool)
  rw [contractPair_val M1 c, PerfectMatching.congr_val_apply e]
  have hv := contractPair_val M (e.symm c)
  by_cases h1 : M1.val (.inr false) = .inr true
  · have h2 : M.val (.inr false) = .inr true := hiff.mp h1
    simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte] at hv; simp [M1, ← hv]
  · have h2 : M.val (.inr false) ≠ .inr true := fun h ↦ h1 (hiff.mpr h)
    simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte] at hv
    have hrec : M1.reconnect (.inr false) (.inr true) =
        PerfectMatching.congr (e.sumCongr (Equiv.refl Bool))
          (M.reconnect (.inr false) (.inr true)) :=
      (PerfectMatching.congr_reconnect (e.sumCongr (Equiv.refl Bool)) M
        (.inr false) (.inr true)).symm
    change (M1.reconnect (.inr false) (.inr true)).val (.inl c) = _
    rw [hrec, PerfectMatching.congr_val_apply]; simp [← hv]

private def pairSuccEquiv (k : ℕ) : Fin (k + 1) × Bool ≃ (Fin k × Bool) ⊕ Bool where
  toFun x := Fin.lastCases (.inr x.2) (fun i ↦ .inl (i, x.2)) x.1
  invFun | .inl (i, b) => (i.castSucc, b) | .inr b => (Fin.last k, b)
  left_inv x := by rcases x with ⟨i, b⟩; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  right_inv y := by cases y <;> simp

private def sumPairSuccEquiv (α : Type*) (k : ℕ) :
    α ⊕ (Fin (k + 1) × Bool) ≃ (α ⊕ (Fin k × Bool)) ⊕ Bool :=
  (Equiv.sumCongr (Equiv.refl α) (pairSuccEquiv k)).trans
    (Equiv.sumAssoc α (Fin k × Bool) Bool).symm

private def sumFin0BoolEquiv (α : Type*) : α ⊕ (Fin 0 × Bool) ≃ α where
  toFun := Sum.elim id (fun x ↦ x.1.elim0)
  invFun := Sum.inl
  left_inv x := by cases x with | inl a => rfl | inr y => exact y.1.elim0
  right_inv _ := rfl

private lemma pairSuccEquiv_zero : ∀ b, pairSuccEquiv 0 (0, b) = .inr b := by decide

private lemma pairSuccEquiv_zero_symm : ∀ b, (pairSuccEquiv 0).symm (.inr b) = (0, b) := by decide

private lemma pairSuccEquiv_one_zero : ∀ b, pairSuccEquiv 1 (0, b) = .inl (0, b) := by decide

private lemma pairSuccEquiv_one_one : ∀ b, pairSuccEquiv 1 (1, b) = .inr b := by decide

private lemma pairSuccEquiv_one_symm_inl :
    ∀ b, (pairSuccEquiv 1).symm (.inl (0, b)) = (0, b) := by decide

private lemma pairSuccEquiv_one_symm_inr :
    ∀ b, (pairSuccEquiv 1).symm (.inr b) = (1, b) := by decide

private lemma sumFin0BoolEquiv_inl (a : α) : sumFin0BoolEquiv α (.inl a) = a := rfl

private lemma sumFin0BoolEquiv_symm (a : α) : (sumFin0BoolEquiv α).symm a = .inl a := rfl

private def contractPairs [DecidableEq α] :
    ∀ {k : ℕ}, PerfectMatching (α ⊕ (Fin k × Bool)) → PerfectMatching α × ℕ
  | 0, M => (PerfectMatching.congr (sumFin0BoolEquiv α) M, 0)
  | k + 1, M =>
    let step := contractPair (PerfectMatching.congr (sumPairSuccEquiv α k) M)
    let rest := contractPairs step.1
    (rest.1, step.2 + rest.2)

private lemma matchingLoops_contractPairs [Finite α] [DecidableEq α] :
    ∀ {k : ℕ} (M : PerfectMatching (α ⊕ (Fin k × Bool))) (T : PerfectMatching α),
      matchingLoops (sumMatching T (pairsMatching k)) M =
        matchingLoops T (contractPairs M).1 + (contractPairs M).2
  | 0, M, T => by
    change matchingLoops (sumMatching T (pairsMatching 0)) M =
      matchingLoops T (PerfectMatching.congr (sumFin0BoolEquiv α) M) + 0
    rw [Nat.add_zero, ← matchingLoops_congr (sumFin0BoolEquiv α)]
    congr 1; apply PerfectMatching.ext; intro a
    simp only [PerfectMatching.congr_val_apply, sumMatching_val, Equiv.Perm.sumCongr_apply]; rfl
  | k + 1, M, T => by
    simp only [contractPairs]
    set M1 := PerfectMatching.congr (sumPairSuccEquiv α k) M
    have hstep : matchingLoops (sumMatching T (pairsMatching (k + 1))) M =
        matchingLoops (sumMatching (sumMatching T (pairsMatching k)) swapBoolMatching) M1 := by
      rw [← matchingLoops_congr (sumPairSuccEquiv α k)]
      congr 1; apply PerfectMatching.ext; intro x
      cases x with
      | inl y =>
        cases y with
        | inl a => simp [sumPairSuccEquiv, sumMatching_val]
        | inr ib => simp [sumPairSuccEquiv, pairSuccEquiv, sumMatching_val, pairsMatching_val]
      | inr b => simp [sumPairSuccEquiv, pairSuccEquiv, sumMatching_val, pairsMatching_val]
    rw [hstep, matchingLoops_contractPair M1 (sumMatching T (pairsMatching k)),
      matchingLoops_contractPairs (contractPair M1).1 T]; omega

private lemma contractPairs_congr [DecidableEq α] [DecidableEq γ]
    (e : α ≃ γ) : ∀ {k : ℕ} (M : PerfectMatching (α ⊕ (Fin k × Bool))),
      contractPairs (PerfectMatching.congr (e.sumCongr (Equiv.refl _)) M) =
        (PerfectMatching.congr e (contractPairs M).1, (contractPairs M).2)
  | 0, M => by
    refine Prod.ext ?_ rfl
    have heq : (e.sumCongr (Equiv.refl (Fin 0 × Bool))).trans (sumFin0BoolEquiv γ) =
        (sumFin0BoolEquiv α).trans e := by
      ext x; cases x with | inl a => rfl | inr y => exact y.1.elim0
    simp only [contractPairs, PerfectMatching.congr_trans, heq]
  | k + 1, M => by
    simp only [contractPairs]
    have hcomm : (e.sumCongr (Equiv.refl (Fin (k + 1) × Bool))).trans (sumPairSuccEquiv γ k) =
        (sumPairSuccEquiv α k).trans
          ((e.sumCongr (Equiv.refl (Fin k × Bool))).sumCongr (Equiv.refl Bool)) := by
      ext x; cases x with
      | inl a => rfl
      | inr ib =>
        rcases ib with ⟨i, b⟩
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [sumPairSuccEquiv, pairSuccEquiv]
    rw [PerfectMatching.congr_trans, hcomm, ← PerfectMatching.congr_trans, contractPair_congr,
      contractPairs_congr e]

private def sumLeftSwapEquiv (α β γ : Type*) : (α ⊕ β) ⊕ γ ≃ (α ⊕ γ) ⊕ β where
  toFun | .inl (.inl a) => .inl (.inl a) | .inl (.inr b) => .inr b | .inr c => .inl (.inr c)
  invFun | .inl (.inl a) => .inl (.inl a) | .inl (.inr c) => .inr c | .inr b => .inl (.inr b)
  left_inv x := by cases x with | inl y => cases y <;> rfl | inr c => rfl
  right_inv x := by cases x with | inl y => cases y <;> rfl | inr b => rfl

private lemma contractPair_sumLeft [DecidableEq α] [DecidableEq γ]
    (M₁ : PerfectMatching (α ⊕ Bool)) (M₂ : PerfectMatching γ) :
    contractPair (PerfectMatching.congr (sumLeftSwapEquiv α Bool γ) (sumMatching M₁ M₂)) =
      (sumMatching (contractPair M₁).1 M₂, (contractPair M₁).2) := by
  let e := sumLeftSwapEquiv α Bool γ
  set M := PerfectMatching.congr e (sumMatching M₁ M₂)
  have hiff : M.val (.inr false) = .inr true ↔ M₁.val (.inr false) = .inr true := by
    have hval : M.val (.inr false) = e (.inl (M₁.val (.inr false))) := by
      simp [M, e, sumLeftSwapEquiv, sumMatching_val]
    rw [hval]; cases M₁.val (.inr false) <;> simp [e, sumLeftSwapEquiv]
  refine Prod.ext (PerfectMatching.ext fun x ↦ ?_) (by simp [contractPair_snd, hiff])
  apply Sum.inl.inj (β := Bool); rw [contractPair_val]
  have hrec : M.reconnect (.inr false) (.inr true) =
      PerfectMatching.congr e (sumMatching (M₁.reconnect (.inr false) (.inr true)) M₂) := by
    have hc := PerfectMatching.congr_reconnect e (sumMatching M₁ M₂)
      (.inl (.inr false)) (.inl (.inr true))
    change M.reconnect (e (.inl (.inr false))) (e (.inl (.inr true))) = _; rw [← hc]; congr 1
    have hswl : ∀ z : α ⊕ Bool, Equiv.swap (Sum.inl (M₁.val (.inr false)) : (α ⊕ Bool) ⊕ γ)
        (.inl (.inr true)) (.inl z) = .inl (Equiv.swap (M₁.val (.inr false)) (.inr true) z) :=
      fun z ↦ by simp only [Equiv.swap_apply_def]; split_ifs <;> simp_all
    have hswr : ∀ c : γ, Equiv.swap (Sum.inl (M₁.val (.inr false)) : (α ⊕ Bool) ⊕ γ)
        (.inl (.inr true)) (.inr c) = .inr c := fun c ↦ by simp [Equiv.swap_apply_def]
    apply PerfectMatching.ext; intro y
    cases y <;> simp [PerfectMatching.reconnect_def, sumMatching_val, hswl, hswr]
  cases x with
  | inl a =>
    have hv := contractPair_val M₁ a
    by_cases h1 : M.val (.inr false) = .inr true
    · have h2 : M₁.val (.inr false) = .inr true := hiff.mp h1
      simp only [h1, ↓reduceIte]
      simp only [h2, ↓reduceIte] at hv
      have hm : M.val (.inl (.inl a)) = e (.inl (M₁.val (.inl a))) := by
        simp [M, e, sumLeftSwapEquiv, sumMatching_val]
      rw [hm, ← hv, sumMatching_val]; rfl
    · have h2 : M₁.val (.inr false) ≠ .inr true := fun h ↦ h1 (hiff.mpr h)
      simp only [h1, ↓reduceIte]
      simp only [h2, ↓reduceIte] at hv
      rw [hrec]
      have hm : (PerfectMatching.congr e
          (sumMatching (M₁.reconnect (.inr false) (.inr true)) M₂)).val (.inl (.inl a)) =
          e (.inl ((M₁.reconnect (.inr false) (.inr true)).val (.inl a))) := by
        simp [e, sumLeftSwapEquiv, sumMatching_val]
      rw [hm, ← hv, sumMatching_val]; rfl
  | inr c =>
    split_ifs with h1
    · simp [M, e, sumLeftSwapEquiv, sumMatching_val]
    · rw [hrec]; simp [e, sumLeftSwapEquiv, sumMatching_val]

private lemma contractPairs_sumLeft [DecidableEq α] [DecidableEq γ] :
    ∀ {k : ℕ} (M₁ : PerfectMatching (α ⊕ (Fin k × Bool))) (M₂ : PerfectMatching γ),
      contractPairs
          (PerfectMatching.congr (sumLeftSwapEquiv α (Fin k × Bool) γ) (sumMatching M₁ M₂)) =
        (sumMatching (contractPairs M₁).1 M₂, (contractPairs M₁).2)
  | 0, M₁, M₂ => by
    refine Prod.ext (PerfectMatching.ext fun x ↦ ?_) rfl
    cases x with
    | inl a =>
      simp only [contractPairs, PerfectMatching.congr_val_apply, sumMatching_val,
        Equiv.Perm.sumCongr_apply, Sum.map_inl]
      change sumFin0BoolEquiv (α ⊕ γ) (sumLeftSwapEquiv α (Fin 0 × Bool) γ
        (Sum.inl (M₁.val (.inl a)))) = Sum.inl (sumFin0BoolEquiv α (M₁.val (.inl a)))
      cases M₁.val (.inl a) with | inl _ => rfl | inr y => exact y.1.elim0
    | inr c =>
      simp only [contractPairs, PerfectMatching.congr_val_apply, sumMatching_val,
        Equiv.Perm.sumCongr_apply]; rfl
  | k + 1, M₁, M₂ => by
    simp only [contractPairs]
    let eB := ((sumPairSuccEquiv α k).sumCongr (Equiv.refl γ)).trans
      ((sumLeftSwapEquiv (α ⊕ (Fin k × Bool)) Bool γ).trans
        ((sumLeftSwapEquiv α (Fin k × Bool) γ).sumCongr (Equiv.refl Bool)))
    have heq : (sumLeftSwapEquiv α (Fin (k + 1) × Bool) γ).trans (sumPairSuccEquiv (α ⊕ γ) k) =
        eB := by
      ext x; cases x with
      | inl y =>
        cases y with
        | inl a => rfl
        | inr ib =>
          rcases ib with ⟨i, b⟩
          refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
            simp [eB, sumLeftSwapEquiv, sumPairSuccEquiv, pairSuccEquiv]
      | inr c => rfl
    rw [PerfectMatching.congr_trans, heq, ← PerfectMatching.congr_trans,
      ← PerfectMatching.congr_trans, congr_sumMatching, PerfectMatching.congr_refl,
      contractPair_congr, contractPair_sumLeft, contractPairs_sumLeft]

end MatchingContraction

/-! ### Section 2: Diagrammatic 2-Tangles and `TL_2` Kauffman-Bracket Calculus -/

/-- A diagrammatic 2-tangle with `n` crossings and 4 boundary endpoints
`nw, ne, se, sw : TangleBoundaryPoint`. -/
@[ext]
structure TanglePD (n : ℕ) where
  /-- Fixed-point-free involution pairing the `4 * n` internal half-edges and 4 boundary points. -/
  edgePair : PerfectMatching (Fin (4 * n) ⊕ TangleBoundaryPoint)
  /-- Crossing over/under strand convention at each crossing. -/
  overPair : Fin n → Bool
  /-- Number of closed crossingless loops disjoint from all crossings and boundary arcs. -/
  crossinglessComponentCount : ℕ

/-- The canonical perfect matching on `TangleBoundaryPoint` induced by a `TanglePairing`. -/
def pairingMatching (p : TanglePairing) : PerfectMatching TangleBoundaryPoint :=
  PerfectMatching.ofInvolutive (TanglePairing.partner_partner p) (TanglePairing.partner_ne_self p)

/-- Evaluation of `pairingMatching` on a boundary point. -/
@[simp]
lemma pairingMatching_val_apply (p : TanglePairing) (b : TangleBoundaryPoint) :
    (pairingMatching p).val b = p.partner b :=
  PerfectMatching.ofInvolutive_apply _ _ b

private lemma partner_eq (p : TanglePairing) (b : TangleBoundaryPoint) :
    p.partner b = match p, b with
      | .horiz, .nw => .ne | .horiz, .ne => .nw | .horiz, .sw => .se | .horiz, .se => .sw
      | .vert, .nw => .sw | .vert, .sw => .nw | .vert, .ne => .se | .vert, .se => .ne
      | .cross, .nw => .se | .cross, .se => .nw | .cross, .ne => .sw | .cross, .sw => .ne := by
  cases p <;> cases b <;> rfl

private lemma pairing_hsum_eq (p₁ p₂ : TanglePairing) :
    p₁.hsum p₂ = match p₁, p₂ with
      | .vert, _ | _, .vert => .vert
      | .horiz, .horiz | .cross, .cross => .horiz
      | .horiz, .cross | .cross, .horiz => .cross := by
  cases p₁ <;> cases p₂ <;> rfl

private def boundaryEquivFin4 : TangleBoundaryPoint ≃ Fin 4 where
  toFun | .nw => 0 | .ne => 1 | .se => 2 | .sw => 3
  invFun | 0 => .nw | 1 => .ne | 2 => .se | 3 => .sw
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private def pairingPairsEquiv (p : TanglePairing) : TangleBoundaryPoint ≃ Fin 2 × Bool where
  toFun b := match p, b with
    | .horiz, .nw => (0, false) | .horiz, .ne => (0, true)
    | .horiz, .sw => (1, false) | .horiz, .se => (1, true)
    | .vert, .nw => (0, false) | .vert, .sw => (0, true)
    | .vert, .ne => (1, false) | .vert, .se => (1, true)
    | .cross, .nw => (0, false) | .cross, .se => (0, true)
    | .cross, .ne => (1, false) | .cross, .sw => (1, true)
  invFun x := match p, x with
    | .horiz, (0, false) => .nw | .horiz, (0, true) => .ne
    | .horiz, (1, false) => .sw | .horiz, (1, true) => .se
    | .vert, (0, false) => .nw | .vert, (0, true) => .sw
    | .vert, (1, false) => .ne | .vert, (1, true) => .se
    | .cross, (0, false) => .nw | .cross, (0, true) => .se
    | .cross, (1, false) => .ne | .cross, (1, true) => .sw
  left_inv b := by cases p <;> cases b <;> rfl
  right_inv x := by rcases x with ⟨i, b⟩; cases p <;> fin_cases i <;> cases b <;> rfl

private lemma pairingMatching_eq_congr_pairs (p : TanglePairing) :
    pairingMatching p = PerfectMatching.congr (pairingPairsEquiv p).symm (pairsMatching 2) := by
  apply PerfectMatching.ext; intro b
  cases p <;> cases b <;>
    (simp only [pairingMatching_val_apply, PerfectMatching.congr_val_apply, Equiv.symm_symm,
      pairingPairsEquiv, pairsMatching_val, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]; rfl)

private def matchingToPairing (M : PerfectMatching TangleBoundaryPoint) : TanglePairing :=
  match M.val .nw with | .ne => .horiz | .sw => .vert | .se => .cross | .nw => .horiz

private lemma pairingMatching_matchingToPairing (M : PerfectMatching TangleBoundaryPoint) :
    pairingMatching (matchingToPairing M) = M := by
  have hM := (isPerfectMatching_fin_four_iff _).mp
    (PerfectMatching.isPerfectMatching_permCongr boundaryEquivFin4 M.property)
  have hcheck : ∀ p : TanglePairing, boundaryEquivFin4.permCongr (pairingMatching p).val =
      match p with
      | .horiz => Equiv.swap 0 1 * Equiv.swap 2 3
      | .cross => Equiv.swap 0 2 * Equiv.swap 1 3
      | .vert => Equiv.swap 0 3 * Equiv.swap 1 2 := fun p ↦ by
    ext x; cases p <;> fin_cases x <;>
      (simp only [Equiv.permCongr_apply, pairingMatching_val_apply, boundaryEquivFin4,
        Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]; decide)
  have hfrom : ∀ p : TanglePairing,
      boundaryEquivFin4.permCongr M.val = boundaryEquivFin4.permCongr (pairingMatching p).val →
      pairingMatching (matchingToPairing M) = M := fun p hp ↦ by
    have hMeq : M = pairingMatching p := PerfectMatching.ext fun b ↦
      congrArg (fun σ : Equiv.Perm _ ↦ σ b) (boundaryEquivFin4.permCongr.injective hp)
    rw [hMeq]; cases p <;>
      (simp only [matchingToPairing, pairingMatching_val_apply]; rfl)
  rcases hM with h | h | h
  · exact hfrom .horiz (h.trans (hcheck .horiz).symm)
  · exact hfrom .cross (h.trans (hcheck .cross).symm)
  · exact hfrom .vert (h.trans (hcheck .vert).symm)

private lemma matchingLoops_pairingMatching (p q : TanglePairing) :
    matchingLoops (pairingMatching p) (pairingMatching q) = if p = q then 2 else 1 := by
  rw [← matchingLoops_congr boundaryEquivFin4, matchingLoops, PerfectMatching.congr_val,
    PerfectMatching.congr_val,
    (PerfectMatching.isPerfectMatching_permCongr boundaryEquivFin4
      (pairingMatching p).property).orbitCount_mul_fin_four
      (PerfectMatching.isPerfectMatching_permCongr boundaryEquivFin4 (pairingMatching q).property)]
  have hiff : boundaryEquivFin4.permCongr (pairingMatching p).val =
      boundaryEquivFin4.permCongr (pairingMatching q).val ↔ p = q := by
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
    have hv := congrArg (fun σ : Equiv.Perm TangleBoundaryPoint ↦ σ .nw)
      (boundaryEquivFin4.permCongr.injective h)
    simp only [pairingMatching_val_apply] at hv
    cases p <;> cases q <;> first | rfl | exact absurd hv (by decide)
  rw [if_congr hiff rfl rfl]; split_ifs <;> decide

private lemma pairing_loops_ext {p q : TanglePairing} {L₁ L₂ : ℕ}
    (h : ∀ r : TanglePairing,
      matchingLoops (pairingMatching p) (pairingMatching r) + L₁ =
        matchingLoops (pairingMatching q) (pairingMatching r) + L₂) :
    p = q ∧ L₁ = L₂ := by
  have hp := h p; have hq := h q
  simp only [matchingLoops_pairingMatching, ↓reduceIte] at hp hq
  by_cases hpq : p = q
  · subst hpq; simp only [↓reduceIte] at hp; exact ⟨rfl, by omega⟩
  · have hqp : q ≠ p := fun e ↦ hpq e.symm
    simp only [hpq, hqp, ↓reduceIte] at hp hq; omega

private def slotPairEquiv (b : Bool) : Fin 4 ≃ Fin 2 × Bool where
  toFun s := match b, s with
    | true, 0 => (0, false) | true, 1 => (0, true) | true, 2 => (1, false) | true, 3 => (1, true)
    | false, 0 => (0, false) | false, 3 => (0, true)
    | false, 1 => (1, false) | false, 2 => (1, true)
  invFun x := match b, x with
    | true, (0, false) => 0 | true, (0, true) => 1 | true, (1, false) => 2 | true, (1, true) => 3
    | false, (0, false) => 0 | false, (0, true) => 3
    | false, (1, false) => 1 | false, (1, true) => 2
  left_inv s := by cases b <;> fin_cases s <;> rfl
  right_inv x := by rcases x with ⟨i, c⟩; cases b <;> fin_cases i <;> cases c <;> rfl

private def smoothPairsEquiv (n : ℕ) (b : Fin n → Bool) : Fin (4 * n) ≃ Fin (2 * n) × Bool :=
  (crossingSlotEquiv n).symm.trans
    ((Equiv.sigmaEquivProd (Fin n) (Fin 4)).symm.trans
      ((Equiv.sigmaCongrRight fun i ↦ slotPairEquiv (b i)).trans
        ((Equiv.sigmaEquivProd (Fin n) (Fin 2 × Bool)).trans
          ((Equiv.prodAssoc (Fin n) (Fin 2) Bool).symm.trans
            ((finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))).prodCongr (Equiv.refl Bool))))))

private def smoothingMatching (n : ℕ) (b : Fin n → Bool) : PerfectMatching (Fin (4 * n)) :=
  PerfectMatching.congr (crossingSlotEquiv n)
    (PerfectMatching.mk (Equiv.prodCongrRight fun i ↦ slotSmoothing (b i))
      (fun x ↦ Prod.ext rfl (slotSmoothing_apply_apply (b x.1) x.2))
      (fun x h ↦ slotSmoothing_ne (b x.1) x.2 (congrArg Prod.snd h)))

private lemma smoothingMatching_val (n : ℕ) (b : Fin n → Bool) :
    (smoothingMatching n b).val =
      (crossingSlotEquiv n).permCongr (Equiv.prodCongrRight fun i ↦ slotSmoothing (b i)) := by
  simp [smoothingMatching, PerfectMatching.congr_val, PerfectMatching.val_mk]

private lemma smoothingMatching_eq_congr_pairs (n : ℕ) (b : Fin n → Bool) :
    smoothingMatching n b =
      PerfectMatching.congr (smoothPairsEquiv n b).symm (pairsMatching (2 * n)) := by
  apply PerfectMatching.ext; intro x
  obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
  rw [smoothingMatching_val, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    Equiv.prodCongrRight_apply, PerfectMatching.congr_val_apply]
  simp only [smoothPairsEquiv, Equiv.symm_symm, Equiv.trans_apply, Equiv.symm_trans_apply,
    Equiv.symm_apply_apply, Equiv.sigmaEquivProd_symm_apply, Equiv.sigmaCongrRight_apply,
    Equiv.sigmaEquivProd_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply,
    Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.refl_apply, pairsMatching_val, Prod.map_apply,
    Equiv.prodAssoc_apply, Equiv.sigmaCongrRight_symm]
  congr 2; cases hbi : b i
  · fin_cases s <;>
      (simp only [slotPairEquiv, slotSmoothing_false, Equiv.coe_fn_mk,
        Equiv.coe_fn_symm_mk]; decide)
  · fin_cases s <;>
      (simp only [slotPairEquiv, slotSmoothing_true, Equiv.coe_fn_mk,
        Equiv.coe_fn_symm_mk]; decide)

private def tangleSmoothingChoice {n : ℕ} (T : TanglePD n) (s : Fin n → Bool) (i : Fin n) : Bool :=
  if s i then T.overPair i else !T.overPair i

/-- The Kauffman state connectivity (boundary pairing and internal loop count) of `T` in state `s`.
-/
def TanglePD.stateConnectivity {n : ℕ} (T : TanglePD n) (s : Fin n → Bool) : TangleConnectivity :=
  let e := (Equiv.sumComm (Fin (4 * n)) TangleBoundaryPoint).trans
    (Equiv.sumCongr (Equiv.refl _) (smoothPairsEquiv n (tangleSmoothingChoice T s)))
  let res := contractPairs (PerfectMatching.congr e T.edgePair)
  ⟨matchingToPairing res.1, res.2 + T.crossinglessComponentCount⟩

private lemma TanglePD.matchingLoops_boundary_eq {n : ℕ} (T : TanglePD n)
    (s : Fin n → Bool) (r : TanglePairing) :
    matchingLoops (sumMatching (smoothingMatching n (tangleSmoothingChoice T s))
        (pairingMatching r)) T.edgePair + T.crossinglessComponentCount =
      matchingLoops (pairingMatching (T.stateConnectivity s).pairing) (pairingMatching r) +
        (T.stateConnectivity s).internalLoops := by
  let e := (Equiv.sumComm (Fin (4 * n)) TangleBoundaryPoint).trans
    (Equiv.sumCongr (Equiv.refl _) (smoothPairsEquiv n (tangleSmoothingChoice T s)))
  have h1 : matchingLoops (sumMatching (smoothingMatching n (tangleSmoothingChoice T s))
      (pairingMatching r)) T.edgePair =
      matchingLoops (sumMatching (pairingMatching r) (pairsMatching (2 * n)))
        (PerfectMatching.congr e T.edgePair) := by
    rw [← matchingLoops_congr e]; congr 1; apply PerfectMatching.ext; intro x
    cases x with
    | inl b => simp [e, sumMatching_val]
    | inr y => simp [e, sumMatching_val, smoothingMatching_eq_congr_pairs]
  rw [h1, matchingLoops_contractPairs, matchingLoops_comm (pairingMatching r)]
  dsimp only [e, TanglePD.stateConnectivity]; rw [pairingMatching_matchingToPairing]; omega

/-- A 2-tangle diagram `T` is planar-state if no Kauffman smoothing produces `.cross`. -/
def TanglePD.IsPlanar {n : ℕ} (T : TanglePD n) : Prop :=
  ∀ s : Fin n → Bool, (T.stateConnectivity s).pairing ≠ .cross

/-- Unfolding characterization of `TanglePD.IsPlanar`. -/
lemma TanglePD.isPlanar_iff {n : ℕ} (T : TanglePD n) :
    T.IsPlanar ↔ ∀ s : Fin n → Bool, (T.stateConnectivity s).pairing ≠ .cross := by exact Iff.rfl

private def closurePD {n : ℕ} (T : TanglePD n) (r : TanglePairing) : PDCode n :=
  let res := contractPairs
    (PerfectMatching.congr (Equiv.sumCongr (Equiv.refl (Fin (4 * n))) (pairingPairsEquiv r))
      T.edgePair)
  ⟨1, res.1, T.crossinglessComponentCount + res.2, T.overPair⟩

/-- Numerator closure `N(T)` of a 2-tangle `T`, joining `nw ↔ ne` and `sw ↔ se`. -/
def numeratorClosure {n : ℕ} (T : TanglePD n) : PDCode n := closurePD T .horiz

/-- Denominator closure `D(T)` of a 2-tangle `T`, joining `nw ↔ sw` and `ne ↔ se`. -/
def denominatorClosure {n : ℕ} (T : TanglePD n) : PDCode n := closurePD T .vert

private lemma stateLoopCount_closurePD {n : ℕ} (T : TanglePD n) (r : TanglePairing)
    (s : Fin n → Bool) :
    (closurePD T r).stateLoopCount s =
      matchingLoops (pairingMatching (T.stateConnectivity s).pairing) (pairingMatching r) +
        (T.stateConnectivity s).internalLoops := by
  let e := Equiv.sumCongr (Equiv.refl (Fin (4 * n))) (pairingPairsEquiv r)
  have hsc : (closurePD T r).smoothingChoice s = tangleSmoothingChoice T s := by
    funext i; cases hsi : s i
    · rw [(closurePD T r).smoothingChoice_of_false hsi]; simp [tangleSmoothingChoice, hsi,
      closurePD]
    · rw [(closurePD T r).smoothingChoice_of_true hsi]; simp [tangleSmoothingChoice, hsi, closurePD]
  have hturn : (closurePD T r).smoothingTurn ((closurePD T r).smoothingChoice s) =
      (smoothingMatching n (tangleSmoothingChoice T s)).val := by
    rw [(closurePD T r).smoothingTurn_def, hsc, smoothingMatching_val]; simp [closurePD]
  have hloop : (closurePD T r).stateLoopCount s =
      matchingLoops (smoothingMatching n (tangleSmoothingChoice T s))
        (contractPairs (PerfectMatching.congr e T.edgePair)).1 +
        (T.crossinglessComponentCount +
          (contractPairs (PerfectMatching.congr e T.edgePair)).2) := by
    rw [(closurePD T r).stateLoopCount_def, (closurePD T r).statePerm_def, hturn]; rfl
  have hcongr : matchingLoops (sumMatching (smoothingMatching n (tangleSmoothingChoice T s))
      (pairingMatching r)) T.edgePair =
      matchingLoops (sumMatching (smoothingMatching n (tangleSmoothingChoice T s))
          (pairsMatching 2))
        (PerfectMatching.congr e T.edgePair) := by
    rw [← matchingLoops_congr e]; congr 1; apply PerfectMatching.ext; intro x
    cases x with
    | inl a => simp [e, sumMatching_val]
    | inr y => simp [e, sumMatching_val, pairingMatching_eq_congr_pairs]
  rw [hloop, ← T.matchingLoops_boundary_eq s r, hcongr, matchingLoops_contractPairs]; omega

/-- State loop count of the numerator closure `N(T)`. -/
theorem stateLoopCount_numeratorClosure {n : ℕ} (T : TanglePD n) (s : Fin n → Bool) :
    (numeratorClosure T).stateLoopCount s = (T.stateConnectivity s).numeratorComponents := by
  rw [numeratorClosure, stateLoopCount_closurePD, matchingLoops_pairingMatching,
    TangleConnectivity.numeratorComponents_apply]
  cases (T.stateConnectivity s).pairing <;> simp <;> omega

/-- State loop count of the denominator closure `D(T)`. -/
theorem stateLoopCount_denominatorClosure {n : ℕ} (T : TanglePD n) (s : Fin n → Bool) :
    (denominatorClosure T).stateLoopCount s = (T.stateConnectivity s).denominatorComponents := by
  rw [denominatorClosure, stateLoopCount_closurePD, matchingLoops_pairingMatching,
    TangleConnectivity.denominatorComponents_apply]
  cases (T.stateConnectivity s).pairing <;> simp <;> omega

private def zeroHalfEdgeSumEquiv : Fin (4 * 0) ⊕ TangleBoundaryPoint ≃ TangleBoundaryPoint where
  toFun := Sum.elim (fun x ↦ x.elim0) id
  invFun := Sum.inr
  left_inv x := by cases x with | inl a => exact a.elim0 | inr b => rfl
  right_inv _ := rfl

/-- The horizontal `0`-tangle `[0]` with zero crossings. -/
def zeroTangle : TanglePD 0 :=
  ⟨PerfectMatching.congr zeroHalfEdgeSumEquiv.symm (pairingMatching .horiz), Fin.elim0, 0⟩

/-- The vertical `∞`-tangle `[∞]` with zero crossings. -/
def inftyTangle : TanglePD 0 :=
  ⟨PerfectMatching.congr zeroHalfEdgeSumEquiv.symm (pairingMatching .vert), Fin.elim0, 0⟩

private def singleCrossingEdgePair : PerfectMatching (Fin (4 * 1) ⊕ TangleBoundaryPoint) :=
  PerfectMatching.ofInvolutive
    (f := Sum.elim (fun x ↦ .inr (boundaryEquivFin4.symm x)) (fun b ↦ .inl (boundaryEquivFin4 b)))
    (fun x ↦ by cases x <;> simp) (fun x ↦ by cases x <;> simp)

private lemma singleCrossingEdgePair_val (x : Fin (4 * 1) ⊕ TangleBoundaryPoint) :
    singleCrossingEdgePair.val x =
      Sum.elim (fun y ↦ .inr (boundaryEquivFin4.symm y))
        (fun b ↦ .inl (boundaryEquivFin4 b)) x :=
  PerfectMatching.ofInvolutive_apply _ _ x

/-- The positive single-crossing twist tangle `[+1]` (slope `+1` at `ζ₈`). -/
def posTwistTangle : TanglePD 1 := ⟨singleCrossingEdgePair, fun _ ↦ false, 0⟩

/-- The negative single-crossing twist tangle `[-1]` (slope `-1` at `ζ₈`). -/
def negTwistTangle : TanglePD 1 := ⟨singleCrossingEdgePair, fun _ ↦ true, 0⟩

/-- Mirror image of a 2-tangle, flipping every crossing over/under strand. -/
def TanglePD.mirror {n : ℕ} (T : TanglePD n) : TanglePD n :=
  ⟨T.edgePair, fun i ↦ !T.overPair i, T.crossinglessComponentCount⟩

private def rot90Boundary : Equiv.Perm TangleBoundaryPoint where
  toFun | .nw => .ne | .ne => .se | .se => .sw | .sw => .nw
  invFun | .nw => .sw | .ne => .nw | .se => .ne | .sw => .se
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- 90-degree rotation of a 2-tangle, exchanging horizontal and vertical boundary pairings. -/
def TanglePD.rot90 {n : ℕ} (T : TanglePD n) : TanglePD n :=
  ⟨PerfectMatching.congr (Equiv.sumCongr (Equiv.refl _) rot90Boundary) T.edgePair,
    T.overPair, T.crossinglessComponentCount⟩

private def halfEdgeAddEquiv (n₁ n₂ : ℕ) : Fin (4 * n₁) ⊕ Fin (4 * n₂) ≃ Fin (4 * (n₁ + n₂)) :=
  ((crossingSlotEquiv n₁).symm.sumCongr (crossingSlotEquiv n₂).symm).trans
    ((Equiv.sumProdDistrib (Fin n₁) (Fin n₂) (Fin 4)).symm.trans
      ((finSumFinEquiv.prodCongr (Equiv.refl (Fin 4))).trans (crossingSlotEquiv (n₁ + n₂))))

private def hsumBoundarySplit :
    TangleBoundaryPoint ⊕ TangleBoundaryPoint ≃ TangleBoundaryPoint ⊕ (Fin 2 × Bool) where
  toFun
    | .inl .nw => .inl .nw | .inl .sw => .inl .sw | .inr .ne => .inl .ne | .inr .se => .inl .se
    | .inl .ne => .inr (0, false) | .inr .nw => .inr (0, true)
    | .inl .se => .inr (1, false) | .inr .sw => .inr (1, true)
  invFun
    | .inl .nw => .inl .nw | .inl .sw => .inl .sw | .inl .ne => .inr .ne | .inl .se => .inr .se
    | .inr (0, false) => .inl .ne | .inr (0, true) => .inr .nw
    | .inr (1, false) => .inl .se | .inr (1, true) => .inr .sw
  left_inv x := by cases x with | inl b => cases b <;> rfl | inr b => cases b <;> rfl
  right_inv x := by
    cases x with
    | inl b => cases b <;> rfl
    | inr ib => rcases ib with ⟨i, c⟩; fin_cases i <;> cases c <;> rfl

private def hsumInterfaceEquiv (n₁ n₂ : ℕ) :
    (Fin (4 * n₁) ⊕ TangleBoundaryPoint) ⊕ (Fin (4 * n₂) ⊕ TangleBoundaryPoint) ≃
      (Fin (4 * (n₁ + n₂)) ⊕ TangleBoundaryPoint) ⊕ (Fin 2 × Bool) :=
  (Equiv.sumSumSumComm _ _ _ _).trans
    (((halfEdgeAddEquiv n₁ n₂).sumCongr hsumBoundarySplit).trans (Equiv.sumAssoc _ _ _).symm)

/-- Horizontal tangle sum `T₁ +_h T₂`. -/
def TanglePD.hsum {n₁ n₂ : ℕ} (T₁ : TanglePD n₁) (T₂ : TanglePD n₂) : TanglePD (n₁ + n₂) :=
  let res := contractPairs
    (PerfectMatching.congr (hsumInterfaceEquiv n₁ n₂) (sumMatching T₁.edgePair T₂.edgePair))
  ⟨res.1, Fin.append T₁.overPair T₂.overPair,
    T₁.crossinglessComponentCount + T₂.crossinglessComponentCount + res.2⟩

/-- Vertical tangle sum `T₁ +_v T₂`, realized by conjugating `hsum` by `rot90`. -/
def TanglePD.vsum {n₁ n₂ : ℕ} (T₁ : TanglePD n₁) (T₂ : TanglePD n₂) : TanglePD (n₁ + n₂) :=
  (T₁.rot90.hsum T₂.rot90).rot90

/-- Definitional unfolding of `TanglePD.vsum`. -/
lemma TanglePD.vsum_def {n₁ n₂ : ℕ} (T₁ : TanglePD n₁) (T₂ : TanglePD n₂) :
    T₁.vsum T₂ = (T₁.rot90.hsum T₂.rot90).rot90 := by rfl

/-- Closed link diagram `N(T₁ +_h T₂)`. -/
def glueClosure {n₁ n₂ : ℕ} (T₁ : TanglePD n₁) (T₂ : TanglePD n₂) : PDCode (n₁ + n₂) :=
  numeratorClosure (T₁.hsum T₂)

/-- Definitional unfolding of `glueClosure`. -/
lemma glueClosure_def {n₁ n₂ : ℕ} (T₁ : TanglePD n₁) (T₂ : TanglePD n₂) :
    glueClosure T₁ T₂ = numeratorClosure (T₁.hsum T₂) := by rfl

private lemma stateConnectivity_zeroCrossing (p : TanglePairing) (s : Fin 0 → Bool) :
    ({ edgePair := PerfectMatching.congr zeroHalfEdgeSumEquiv.symm (pairingMatching p)
       overPair := Fin.elim0, crossinglessComponentCount := 0 } : TanglePD 0).stateConnectivity s =
      ⟨p, 0⟩ := by
  let T : TanglePD 0 :=
    ⟨PerfectMatching.congr zeroHalfEdgeSumEquiv.symm (pairingMatching p), Fin.elim0, 0⟩
  have h : ∀ r : TanglePairing,
      matchingLoops (pairingMatching (T.stateConnectivity s).pairing) (pairingMatching r) +
        (T.stateConnectivity s).internalLoops =
      matchingLoops (pairingMatching p) (pairingMatching r) + 0 := fun r ↦ by
    rw [← T.matchingLoops_boundary_eq s r, Nat.add_zero, Nat.add_zero,
      ← matchingLoops_congr zeroHalfEdgeSumEquiv, matchingLoops_comm]
    congr 1
    · simp [T, PerfectMatching.congr_trans]
    · apply PerfectMatching.ext; intro b
      simp only [PerfectMatching.congr_val_apply, sumMatching_val, Equiv.Perm.sumCongr_apply]; rfl
  rcases pairing_loops_ext h with ⟨hp, hl⟩
  cases hc : T.stateConnectivity s; simp only [hc] at hp hl; subst hp; subst hl; rfl

private lemma stateConnectivity_singleCrossing (ov : Bool) (s : Fin 1 → Bool) :
    ({ edgePair := singleCrossingEdgePair, overPair := fun _ ↦ ov,
       crossinglessComponentCount := 0 } : TanglePD 1).stateConnectivity s =
      ⟨if (if s 0 then ov else !ov) then .horiz else .vert, 0⟩ := by
  let T : TanglePD 1 := ⟨singleCrossingEdgePair, fun _ ↦ ov, 0⟩
  let q := if (if s 0 then ov else !ov) then TanglePairing.horiz else .vert
  have h : ∀ r : TanglePairing,
      matchingLoops (pairingMatching (T.stateConnectivity s).pairing) (pairingMatching r) +
        (T.stateConnectivity s).internalLoops =
      matchingLoops (pairingMatching q) (pairingMatching r) + 0 := fun r ↦ by
    rw [← T.matchingLoops_boundary_eq s r, Nat.add_zero, Nat.add_zero]
    have hS : ∀ b : Bool, smoothingMatching 1 (fun _ ↦ b) =
        PerfectMatching.congr boundaryEquivFin4 (pairingMatching (if b then .horiz else .vert))
          := by
      intro b; apply PerfectMatching.ext; intro x
      have hslot : ∀ y : Fin 4, crossingSlotEquiv 1 (0, y) = y := fun y ↦ by
        apply Fin.ext; simpa using crossingSlotEquiv_apply_val (0 : Fin 1) y
      rw [← hslot x, smoothingMatching_val, Equiv.permCongr_apply, Equiv.symm_apply_apply,
        Equiv.prodCongrRight_apply, hslot, PerfectMatching.congr_val_apply, hslot]
      cases b <;> fin_cases x <;>
        (simp only [Bool.false_eq_true, ↓reduceIte, slotSmoothing_false, slotSmoothing_true,
          pairingMatching_val_apply, boundaryEquivFin4, Equiv.coe_fn_mk,
          Equiv.coe_fn_symm_mk]; decide)
    have hch : tangleSmoothingChoice T s = fun _ ↦ if s 0 then ov else !ov := by
      funext i; fin_cases i; rfl
    rw [hch, hS]
    let e2 : Fin (4 * 1) ⊕ TangleBoundaryPoint ≃ TangleBoundaryPoint ⊕ TangleBoundaryPoint :=
      boundaryEquivFin4.symm.sumCongr (Equiv.refl _)
    let sw := PerfectMatching.ofInvolutive (f := Sum.swap (α := TangleBoundaryPoint))
      (fun x ↦ by cases x <;> rfl) (fun x ↦ by cases x <;> simp)
    have hsw_val : ∀ x, sw.val x = Sum.swap x := fun x ↦ PerfectMatching.ofInvolutive_apply _ _ x
    rw [← matchingLoops_congr e2]
    have hL : PerfectMatching.congr e2 (sumMatching
        (PerfectMatching.congr boundaryEquivFin4 (pairingMatching q)) (pairingMatching r)) =
        sumMatching (pairingMatching q) (pairingMatching r) := by
      rw [congr_sumMatching, PerfectMatching.congr_trans]; simp
    have hR : PerfectMatching.congr e2 T.edgePair = sw := by
      apply PerfectMatching.ext; intro x; rw [PerfectMatching.congr_val_apply, hsw_val]
      cases x with
      | inl b =>
        dsimp only [T, e2, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Equiv.symm_symm,
          Equiv.refl_symm, Equiv.refl_apply, Sum.map_inl]
        rw [singleCrossingEdgePair_val]; simp
      | inr b =>
        dsimp only [T, e2, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Equiv.symm_symm,
          Equiv.refl_symm, Equiv.refl_apply, Sum.map_inr]
        rw [singleCrossingEdgePair_val]; simp
    rw [hL, hR]
    let eB := Equiv.sumCongr (Equiv.refl TangleBoundaryPoint) (pairingPairsEquiv r)
    have h1 : matchingLoops (sumMatching (pairingMatching q) (pairingMatching r)) sw =
        matchingLoops (sumMatching (pairingMatching q) (pairsMatching 2))
          (PerfectMatching.congr eB sw) := by
      rw [← matchingLoops_congr eB, congr_sumMatching, PerfectMatching.congr_refl]
      congr 2; rw [pairingMatching_eq_congr_pairs, PerfectMatching.congr_trans]; simp
    rw [h1, matchingLoops_contractPairs]
    have haux : contractPairs (PerfectMatching.congr eB sw) = (pairingMatching r, 0) := by
      refine Prod.ext (PerfectMatching.ext fun b ↦ ?_) ?_
      · cases r <;> cases b <;>
          simp [contractPairs, contractPair_val_eq, sumPairSuccEquiv, pairSuccEquiv_zero,
            pairSuccEquiv_zero_symm, pairSuccEquiv_one_zero, pairSuccEquiv_one_one,
            pairSuccEquiv_one_symm_inl, pairSuccEquiv_one_symm_inr, sumFin0BoolEquiv_inl,
            sumFin0BoolEquiv_symm, eB, pairingPairsEquiv, hsw_val, PerfectMatching.reconnect_def,
            Equiv.swap_apply_def, partner_eq]
      · cases r <;>
          simp [contractPairs, contractPair_snd, contractPair_val_eq, sumPairSuccEquiv,
            pairSuccEquiv_zero_symm, pairSuccEquiv_one_symm_inl, pairSuccEquiv_one_symm_inr,
            eB, pairingPairsEquiv, hsw_val, PerfectMatching.reconnect_def, Equiv.swap_apply_def]
    rw [haux, Nat.add_zero]
  rcases pairing_loops_ext h with ⟨hp, hl⟩
  cases hc : T.stateConnectivity s; simp only [hc] at hp hl; subst hp; subst hl; rfl

private lemma stateConnectivity_mirror {n : ℕ} (T : TanglePD n) (s : Fin n → Bool) :
    T.mirror.stateConnectivity s = T.stateConnectivity (fun i ↦ !s i) := by
  have hch : tangleSmoothingChoice T.mirror s = tangleSmoothingChoice T (fun i ↦ !s i) := by
    funext i; cases hsi : s i <;> simp [tangleSmoothingChoice, TanglePD.mirror, hsi]
  unfold TanglePD.stateConnectivity; rw [hch]; rfl

private lemma stateConnectivity_rot90 {n : ℕ} (T : TanglePD n) (s : Fin n → Bool) :
    T.rot90.stateConnectivity s = (T.stateConnectivity s).rot90 := by
  have h : ∀ r : TanglePairing,
      matchingLoops (pairingMatching (T.rot90.stateConnectivity s).pairing) (pairingMatching r) +
        (T.rot90.stateConnectivity s).internalLoops =
      matchingLoops (pairingMatching (T.stateConnectivity s).pairing.rot90) (pairingMatching r) +
        (T.stateConnectivity s).internalLoops := fun r ↦ by
    rw [← T.rot90.matchingLoops_boundary_eq s r]
    have hrotP : ∀ p : TanglePairing,
        PerfectMatching.congr rot90Boundary.symm (pairingMatching p) = pairingMatching p.rot90 :=
      fun p ↦ PerfectMatching.ext fun b ↦ by
        cases p <;> cases b <;>
          (simp only [PerfectMatching.congr_val_apply, pairingMatching_val_apply, rot90Boundary,
            Equiv.coe_fn_symm_mk]; rfl)
    have hch : tangleSmoothingChoice T.rot90 s = tangleSmoothingChoice T s := rfl
    have hstep : matchingLoops
        (sumMatching (smoothingMatching n (tangleSmoothingChoice T.rot90 s)) (pairingMatching r))
        T.rot90.edgePair =
        matchingLoops
          (sumMatching (smoothingMatching n (tangleSmoothingChoice T s)) (pairingMatching r.rot90))
          T.edgePair := by
      rw [hch, ← matchingLoops_congr (Equiv.sumCongr (Equiv.refl (Fin (4 * n))) rot90Boundary.symm),
        congr_sumMatching, PerfectMatching.congr_refl, hrotP]
      simp [TanglePD.rot90, PerfectMatching.congr_trans]
    rw [hstep, show T.rot90.crossinglessComponentCount = T.crossinglessComponentCount from rfl,
      T.matchingLoops_boundary_eq s r.rot90]
    congr 1; simp only [matchingLoops_pairingMatching]
    cases (T.stateConnectivity s).pairing <;> cases r <;> rfl
  rcases pairing_loops_ext h with ⟨hp, hl⟩
  exact TangleConnectivity.ext (hp.trans (TangleConnectivity.rot90_pairing _).symm)
    (hl.trans (TangleConnectivity.rot90_internalLoops _).symm)

private lemma contractPairs_hsumBoundary (p₁ p₂ : TanglePairing) :
    let res := contractPairs (PerfectMatching.congr hsumBoundarySplit
      (sumMatching (pairingMatching p₁) (pairingMatching p₂)))
    res.1 = pairingMatching (p₁.hsum p₂) ∧
      res.2 = if (p₁ == .vert && p₂ == .vert) then 1 else 0 := by
  refine ⟨PerfectMatching.ext fun b ↦ ?_, ?_⟩
  · cases p₁ <;> cases p₂ <;> cases b <;>
      simp [contractPairs, contractPair_val_eq, sumPairSuccEquiv, pairSuccEquiv_zero,
        pairSuccEquiv_zero_symm, pairSuccEquiv_one_zero, pairSuccEquiv_one_one,
        pairSuccEquiv_one_symm_inl, pairSuccEquiv_one_symm_inr, sumFin0BoolEquiv_inl,
        sumFin0BoolEquiv_symm, hsumBoundarySplit, sumMatching_val, PerfectMatching.reconnect_def,
        Equiv.swap_apply_def, partner_eq, pairing_hsum_eq]
  · cases p₁ <;> cases p₂ <;>
      simp [contractPairs, contractPair_snd, contractPair_val_eq, sumPairSuccEquiv,
        pairSuccEquiv_zero, pairSuccEquiv_zero_symm, pairSuccEquiv_one_zero,
        pairSuccEquiv_one_symm_inl, pairSuccEquiv_one_symm_inr,
        hsumBoundarySplit, sumMatching_val, PerfectMatching.reconnect_def, Equiv.swap_apply_def,
        partner_eq]

private lemma stateConnectivity_hsum {n₁ n₂ : ℕ} (T₁ : TanglePD n₁) (T₂ : TanglePD n₂)
    (s₁ : Fin n₁ → Bool) (s₂ : Fin n₂ → Bool) :
    (T₁.hsum T₂).stateConnectivity (Fin.append s₁ s₂) =
      (T₁.stateConnectivity s₁).hsum (T₂.stateConnectivity s₂) := by
  have h : ∀ r : TanglePairing,
      matchingLoops (pairingMatching ((T₁.hsum T₂).stateConnectivity (Fin.append s₁ s₂)).pairing)
          (pairingMatching r) +
        ((T₁.hsum T₂).stateConnectivity (Fin.append s₁ s₂)).internalLoops =
      matchingLoops
          (pairingMatching ((T₁.stateConnectivity s₁).hsum (T₂.stateConnectivity s₂)).pairing)
          (pairingMatching r) +
        ((T₁.stateConnectivity s₁).hsum (T₂.stateConnectivity s₂)).internalLoops := fun r ↦ by
    rw [← (T₁.hsum T₂).matchingLoops_boundary_eq (Fin.append s₁ s₂) r]
    let M := PerfectMatching.congr (hsumInterfaceEquiv n₁ n₂) (sumMatching T₁.edgePair T₂.edgePair)
    let S₁ := smoothingMatching n₁ (tangleSmoothingChoice T₁ s₁)
    let S₂ := smoothingMatching n₂ (tangleSmoothingChoice T₂ s₂)
    let S₁₂ := smoothingMatching (n₁ + n₂) (tangleSmoothingChoice (T₁.hsum T₂) (Fin.append s₁ s₂))
    have hS₁₂ : S₁₂ = PerfectMatching.congr (halfEdgeAddEquiv n₁ n₂) (sumMatching S₁ S₂) := by
      apply PerfectMatching.ext; intro x
      obtain ⟨⟨i, sl⟩, rfl⟩ := (crossingSlotEquiv (n₁ + n₂)).surjective x
      rw [smoothingMatching_val, Equiv.permCongr_apply, Equiv.symm_apply_apply,
        Equiv.prodCongrRight_apply, PerfectMatching.congr_val_apply]
      have hsc : ∀ k : Fin (n₁ + n₂),
          tangleSmoothingChoice (T₁.hsum T₂) (Fin.append s₁ s₂) k =
            Fin.append (tangleSmoothingChoice T₁ s₁) (tangleSmoothingChoice T₂ s₂) k := fun k ↦ by
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k <;> simp [tangleSmoothingChoice,
          TanglePD.hsum]
      rw [hsc i]
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;>
        simp [S₁, S₂, halfEdgeAddEquiv, sumMatching_val, smoothingMatching_val,
          Equiv.permCongr_apply]
    have hleft :
        matchingLoops (sumMatching S₁₂ (pairingMatching r)) (T₁.hsum T₂).edgePair +
          (T₁.hsum T₂).crossinglessComponentCount =
        matchingLoops (sumMatching (sumMatching S₁₂ (pairingMatching r)) (pairsMatching 2)) M +
          T₁.crossinglessComponentCount + T₂.crossinglessComponentCount := by
      simp only [TanglePD.hsum]; rw [matchingLoops_contractPairs M]; dsimp only [M]; omega
    rw [hleft]
    let B_ext := PerfectMatching.congr hsumBoundarySplit.symm
      (sumMatching (pairingMatching r) (pairsMatching 2))
    let e1 := (Equiv.sumComm (Fin (4 * n₁)) TangleBoundaryPoint).trans
      (Equiv.sumCongr (Equiv.refl _) (smoothPairsEquiv n₁ (tangleSmoothingChoice T₁ s₁)))
    let e2 := (Equiv.sumComm (Fin (4 * n₂)) TangleBoundaryPoint).trans
      (Equiv.sumCongr (Equiv.refl _) (smoothPairsEquiv n₂ (tangleSmoothingChoice T₂ s₂)))
    let M1 := PerfectMatching.congr e1 T₁.edgePair
    let M2 := PerfectMatching.congr e2 T₂.edgePair
    let eStep1 := sumLeftSwapEquiv TangleBoundaryPoint (Fin (2 * n₁) × Bool)
      (TangleBoundaryPoint ⊕ (Fin (2 * n₂) × Bool))
    let eAssoc := (Equiv.sumAssoc TangleBoundaryPoint TangleBoundaryPoint
      (Fin (2 * n₂) × Bool)).symm
    let eTotal := ((hsumInterfaceEquiv n₁ n₂).symm.trans (e1.sumCongr e2)).trans
      (eStep1.trans (eAssoc.sumCongr (Equiv.refl _)))
    have hS1p : PerfectMatching.congr (smoothPairsEquiv n₁ (tangleSmoothingChoice T₁ s₁)) S₁ =
        pairsMatching (2 * n₁) := by
      rw [show S₁ = PerfectMatching.congr (smoothPairsEquiv n₁ _).symm (pairsMatching (2 * n₁))
        from smoothingMatching_eq_congr_pairs _ _, PerfectMatching.congr_trans]; simp
    have hS2p : PerfectMatching.congr (smoothPairsEquiv n₂ (tangleSmoothingChoice T₂ s₂)) S₂ =
        pairsMatching (2 * n₂) := by
      rw [show S₂ = PerfectMatching.congr (smoothPairsEquiv n₂ _).symm (pairsMatching (2 * n₂))
        from smoothingMatching_eq_congr_pairs _ _, PerfectMatching.congr_trans]; simp
    have hstep1 :
        matchingLoops (sumMatching (sumMatching S₁₂ (pairingMatching r)) (pairsMatching 2)) M =
        matchingLoops (sumMatching (sumMatching B_ext (pairsMatching (2 * n₂)))
            (pairsMatching (2 * n₁)))
          (PerfectMatching.congr (eAssoc.sumCongr (Equiv.refl _))
            (PerfectMatching.congr eStep1 (sumMatching M1 M2))) := by
      rw [← matchingLoops_congr eTotal]; congr 1
      · apply PerfectMatching.ext; intro x
        cases x with
        | inl y =>
          cases y with
          | inl b =>
            cases hsp : hsumBoundarySplit b with
            | inl bp =>
              cases hbp : hsumBoundarySplit.symm (.inl (r.partner bp)) <;>
                cases b <;>
                simp [eTotal, eStep1, eAssoc, e1, e2, hsumInterfaceEquiv, B_ext,
                  sumLeftSwapEquiv, sumMatching_val, hsp, hbp]
            | inr jp =>
              cases hbp : hsumBoundarySplit.symm (.inr ((pairsMatching 2).val jp)) <;>
                cases b <;>
                simp [eTotal, eStep1, eAssoc, e1, e2, hsumInterfaceEquiv, B_ext,
                  sumLeftSwapEquiv, sumMatching_val, hsp, hbp]
          | inr j2 =>
            have h2 := congrArg (fun X : PerfectMatching (Fin (2 * n₂) × Bool) ↦ X.val j2) hS2p
            simpa [eTotal, eStep1, eAssoc, e1, e2, hsumInterfaceEquiv, hS₁₂, sumLeftSwapEquiv,
              sumMatching_val] using h2
        | inr j1 =>
          have h1 := congrArg (fun X : PerfectMatching (Fin (2 * n₁) × Bool) ↦ X.val j1) hS1p
          simpa [eTotal, eStep1, eAssoc, e1, e2, hsumInterfaceEquiv, hS₁₂, sumLeftSwapEquiv,
            sumMatching_val] using h1
      · have he : (hsumInterfaceEquiv n₁ n₂).trans eTotal =
            (e1.sumCongr e2).trans (eStep1.trans (eAssoc.sumCongr (Equiv.refl _))) := by
          ext x; simp [eTotal]
        change PerfectMatching.congr eTotal
            (PerfectMatching.congr (hsumInterfaceEquiv n₁ n₂)
              (sumMatching T₁.edgePair T₂.edgePair)) = _
        rw [PerfectMatching.congr_trans, he, ← PerfectMatching.congr_trans,
          ← PerfectMatching.congr_trans, congr_sumMatching]
    rw [hstep1, matchingLoops_contractPairs, contractPairs_congr, contractPairs_sumLeft]
    let C1 := (contractPairs M1).1
    have hC1 : C1 = pairingMatching (T₁.stateConnectivity s₁).pairing := by
      dsimp only [C1, M1, e1, TanglePD.stateConnectivity]
      exact (pairingMatching_matchingToPairing _).symm
    let eSwap := (Equiv.sumComm TangleBoundaryPoint TangleBoundaryPoint).sumCongr
      (Equiv.refl (Fin (2 * n₂) × Bool))
    have hstep2 :
        matchingLoops (sumMatching B_ext (pairsMatching (2 * n₂)))
          (PerfectMatching.congr eAssoc (sumMatching C1 M2)) =
        matchingLoops (sumMatching (PerfectMatching.congr (Equiv.sumComm _ _) B_ext)
            (pairsMatching (2 * n₂)))
          (PerfectMatching.congr (sumLeftSwapEquiv TangleBoundaryPoint (Fin (2 * n₂) × Bool)
            TangleBoundaryPoint) (sumMatching M2 C1)) := by
      rw [← matchingLoops_congr eSwap, congr_sumMatching, PerfectMatching.congr_refl]; congr 1
      apply PerfectMatching.ext; intro x; cases x with
      | inl y =>
        cases y with
        | inl b =>
          simp only [eSwap, eAssoc, sumLeftSwapEquiv, sumMatching_val,
            PerfectMatching.congr_val_apply, Equiv.sumCongr_apply,
            Equiv.sumCongr_symm, Equiv.sumComm_apply, Equiv.sumComm_symm, Equiv.refl_symm,
            Sum.map_inl, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
          cases hM2 : M2.val (.inl b) <;> simp [hM2]
        | inr b => simp [eSwap, eAssoc, sumLeftSwapEquiv, sumMatching_val]
      | inr j =>
        simp only [eSwap, eAssoc, sumLeftSwapEquiv, sumMatching_val,
          PerfectMatching.congr_val_apply, Equiv.sumCongr_apply, Equiv.sumCongr_symm,
          Equiv.refl_symm, Equiv.refl_apply, Sum.map_inr, Equiv.coe_fn_mk,
          Equiv.coe_fn_symm_mk]
        cases hM2 : M2.val (.inr j) <;> simp [hM2]
    rw [hstep2, matchingLoops_contractPairs, contractPairs_sumLeft]
    have hC2 : (contractPairs M2).1 = pairingMatching (T₂.stateConnectivity s₂).pairing := by
      dsimp only [M2, e2, TanglePD.stateConnectivity]
      exact (pairingMatching_matchingToPairing _).symm
    rw [hC1, hC2]
    have hcomm :
        matchingLoops (PerfectMatching.congr (Equiv.sumComm _ _) B_ext)
          (sumMatching (pairingMatching (T₂.stateConnectivity s₂).pairing)
            (pairingMatching (T₁.stateConnectivity s₁).pairing)) =
        matchingLoops (sumMatching (pairingMatching r) (pairsMatching 2))
          (PerfectMatching.congr hsumBoundarySplit
            (sumMatching (pairingMatching (T₁.stateConnectivity s₁).pairing)
              (pairingMatching (T₂.stateConnectivity s₂).pairing))) := by
      rw [← matchingLoops_congr ((Equiv.sumComm _ _).trans hsumBoundarySplit)]; congr 1
      · have hid : (hsumBoundarySplit.symm.trans (Equiv.sumComm _ _)).trans
            ((Equiv.sumComm _ _).trans hsumBoundarySplit) = Equiv.refl _ := by ext x; simp
        simp only [B_ext, PerfectMatching.congr_trans, hid, PerfectMatching.congr_refl]
      · apply PerfectMatching.ext; intro x
        cases hsp : hsumBoundarySplit.symm x <;> simp [hsp, sumMatching_val]
    rw [hcomm, matchingLoops_contractPairs]
    rcases contractPairs_hsumBoundary (T₁.stateConnectivity s₁).pairing
      (T₂.stateConnectivity s₂).pairing with ⟨hp, hl⟩
    rw [hp, hl, matchingLoops_comm (pairingMatching r)]
    simp only [TangleConnectivity.hsum_pairing, TangleConnectivity.hsum_internalLoops]
    dsimp only [TanglePD.stateConnectivity, M1, M2, e1, e2] at *
    omega
  rcases pairing_loops_ext h with ⟨hp, hl⟩
  exact TangleConnectivity.ext hp hl

private lemma stateConnectivity_vsum {n₁ n₂ : ℕ} (T₁ : TanglePD n₁) (T₂ : TanglePD n₂)
    (s₁ : Fin n₁ → Bool) (s₂ : Fin n₂ → Bool) :
    (T₁.vsum T₂).stateConnectivity (Fin.append s₁ s₂) =
      (T₁.stateConnectivity s₁).vsum (T₂.stateConnectivity s₂) := by
  rw [TanglePD.vsum, stateConnectivity_rot90, stateConnectivity_hsum,
    stateConnectivity_rot90, stateConnectivity_rot90,
    ← TangleConnectivity.rot90_vsum, TangleConnectivity.rot90_rot90]

/-- The `0`-tangle is planar-state. -/
theorem isPlanar_zeroTangle : zeroTangle.IsPlanar := fun s ↦ by
  rw [zeroTangle, stateConnectivity_zeroCrossing]; decide

/-- The `∞`-tangle is planar-state. -/
theorem isPlanar_inftyTangle : inftyTangle.IsPlanar := fun s ↦ by
  rw [inftyTangle, stateConnectivity_zeroCrossing]; decide

/-- The positive single-crossing twist tangle is planar-state. -/
theorem isPlanar_posTwistTangle : posTwistTangle.IsPlanar := fun s ↦ by
  rw [posTwistTangle, stateConnectivity_singleCrossing]; cases s 0 <;> decide

/-- The negative single-crossing twist tangle is planar-state. -/
theorem isPlanar_negTwistTangle : negTwistTangle.IsPlanar := fun s ↦ by
  rw [negTwistTangle, stateConnectivity_singleCrossing]; cases s 0 <;> decide

/-- Planarity is preserved by taking the mirror image. -/
theorem TanglePD.IsPlanar.mirror {n : ℕ} {T : TanglePD n} (h : T.IsPlanar) : T.mirror.IsPlanar :=
  fun s ↦ by rw [stateConnectivity_mirror]; exact h _

/-- Planarity is preserved by 90-degree rotation. -/
theorem TanglePD.IsPlanar.rot90 {n : ℕ} {T : TanglePD n} (h : T.IsPlanar) : T.rot90.IsPlanar := by
  intro s; rw [stateConnectivity_rot90, TangleConnectivity.rot90_pairing]; have hs := h s
  cases hp : (T.stateConnectivity s).pairing <;> simp [hp] at hs ⊢

/-- Planarity is preserved by horizontal tangle sum. -/
theorem TanglePD.IsPlanar.hsum {n₁ n₂ : ℕ} {T₁ : TanglePD n₁} {T₂ : TanglePD n₂}
    (h₁ : T₁.IsPlanar) (h₂ : T₂.IsPlanar) : (T₁.hsum T₂).IsPlanar := by
  intro s
  let s₁ : Fin n₁ → Bool := fun i ↦ s (Fin.castAdd n₂ i)
  let s₂ : Fin n₂ → Bool := fun j ↦ s (Fin.natAdd n₁ j)
  have hs : s = Fin.append s₁ s₂ := by
    funext k; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k <;> simp [s₁, s₂]
  rw [hs, stateConnectivity_hsum, TangleConnectivity.hsum_pairing]
  have hp1 := h₁ s₁; have hp2 := h₂ s₂
  cases h1 : (T₁.stateConnectivity s₁).pairing <;> cases h2 : (T₂.stateConnectivity s₂).pairing
  all_goals first | exact absurd h1 hp1 | exact absurd h2 hp2 | decide

/-- Planarity is preserved by vertical tangle sum. -/
theorem TanglePD.IsPlanar.vsum {n₁ n₂ : ℕ} {T₁ : TanglePD n₁} {T₂ : TanglePD n₂}
    (h₁ : T₁.IsPlanar) (h₂ : T₂.IsPlanar) : (T₁.vsum T₂).IsPlanar :=
  (h₁.rot90.hsum h₂.rot90).rot90

section StateVector

variable {R : Type*} [CommRing R]

/-- Kauffman state-sum coefficient of a 2-tangle `T` restricted to boundary pairing `p`. -/
def statePairingCoeff {n : ℕ} (T : TanglePD n) (a : Rˣ) (p : TanglePairing) : R :=
  ∑ s : Fin n → Bool,
    if (T.stateConnectivity s).pairing = p then
      (stateWeight s a : R) * jonesDelta a ^ (T.stateConnectivity s).internalLoops
    else 0

/-- Definitional unfolding of `statePairingCoeff`. -/
lemma statePairingCoeff_def {n : ℕ} (T : TanglePD n) (a : Rˣ) (p : TanglePairing) :
    statePairingCoeff T a p =
      ∑ s : Fin n → Bool,
        if (T.stateConnectivity s).pairing = p then
          (stateWeight s a : R) * jonesDelta a ^ (T.stateConnectivity s).internalLoops
        else 0 := by rfl

/-- The `TL_2` Kauffman-bracket state vector `(u, v)` of a 2-tangle `T` at parameter `a : Rˣ`. -/
def tangleStateVector {n : ℕ} (T : TanglePD n) (a : Rˣ) : R × R :=
  (statePairingCoeff T a .horiz, statePairingCoeff T a .vert)

/-- Definitional unfolding of `tangleStateVector`. -/
lemma tangleStateVector_def {n : ℕ} (T : TanglePD n) (a : Rˣ) :
    tangleStateVector T a = (statePairingCoeff T a .horiz, statePairingCoeff T a .vert) := by rfl

/-- Canonical image of a 2-tangle `T` in `TauCeti.TemperleyLieb R (jonesDelta a) 2`. -/
def tangleTL2 {n : ℕ} (T : TanglePD n) (a : Rˣ) : TemperleyLieb R (jonesDelta a) 2 :=
  (tangleStateVector T a).1 • 1 + (tangleStateVector T a).2 • TemperleyLieb.e (jonesDelta a) 0

/-- Definitional unfolding of `tangleTL2`. -/
lemma tangleTL2_def {n : ℕ} (T : TanglePD n) (a : Rˣ) :
    tangleTL2 T a =
      (tangleStateVector T a).1 • 1 +
        (tangleStateVector T a).2 • TemperleyLieb.e (jonesDelta a) 0 := by rfl

/-- Ring homomorphisms commute with `statePairingCoeff`. -/
theorem map_statePairingCoeff {S : Type*} [CommRing S] (f : R →+* S)
    {n : ℕ} (T : TanglePD n) (a : Rˣ) (p : TanglePairing) :
    f (statePairingCoeff T a p) = statePairingCoeff T (Units.map f.toMonoidHom a) p := by
  have hwt : ∀ s : Fin n → Bool,
      f (stateWeight s a : R) = ((stateWeight s (Units.map f.toMonoidHom a) : Sˣ) : S) := fun s ↦ by
    change ((Units.map f.toMonoidHom (stateWeight s a) : Sˣ) : S) = _
    congr 1; simp only [stateWeight_def, map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by cases s i <;> simp
  simp only [statePairingCoeff_def, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs with h
  · rw [map_mul, map_pow, hwt, jonesDelta_def, jonesDelta_def, map_neg, map_add,
      map_pow, map_pow]; rfl
  · exact map_zero f

/-- Ring homomorphisms commute with `tangleStateVector`. -/
theorem map_tangleStateVector {S : Type*} [CommRing S] (f : R →+* S)
    {n : ℕ} (T : TanglePD n) (a : Rˣ) :
    (f (tangleStateVector T a).1, f (tangleStateVector T a).2) =
      tangleStateVector T (Units.map f.toMonoidHom a) :=
  Prod.ext (map_statePairingCoeff f T a .horiz) (map_statePairingCoeff f T a .vert)

/-- State vector of the `0`-tangle. -/
@[simp]
theorem tangleStateVector_zeroTangle (a : Rˣ) :
    tangleStateVector zeroTangle a = ((1 : R), (0 : R)) := by
  have hz : ∀ s : Fin 0 → Bool, zeroTangle.stateConnectivity s = ⟨.horiz, 0⟩ :=
    stateConnectivity_zeroCrossing .horiz
  simp [tangleStateVector, statePairingCoeff, hz, stateWeight_def]

/-- State vector of the `∞`-tangle. -/
@[simp]
theorem tangleStateVector_inftyTangle (a : Rˣ) :
    tangleStateVector inftyTangle a = ((0 : R), (1 : R)) := by
  have hi : ∀ s : Fin 0 → Bool, inftyTangle.stateConnectivity s = ⟨.vert, 0⟩ :=
    stateConnectivity_zeroCrossing .vert
  simp [tangleStateVector, statePairingCoeff, hi, stateWeight_def]

/-- State vector of the positive single-crossing twist tangle. -/
@[simp]
theorem tangleStateVector_posTwistTangle (a : Rˣ) :
    tangleStateVector posTwistTangle a = (((a⁻¹ : Rˣ) : R), (a : R)) := by
  let heq : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
  have hsum : ∀ p : TanglePairing, statePairingCoeff posTwistTangle a p =
      (if TanglePairing.vert = p then (a : R) else 0) +
      (if TanglePairing.horiz = p then ((a⁻¹ : Rˣ) : R) else 0) := fun p ↦ by
    rw [statePairingCoeff, ← Equiv.sum_comp heq.symm, Fintype.sum_bool]
    simp [heq, posTwistTangle, stateConnectivity_singleCrossing, stateWeight_def]
  exact Prod.ext (by simp [tangleStateVector, hsum]) (by simp [tangleStateVector, hsum])

/-- State vector of the negative single-crossing twist tangle. -/
@[simp]
theorem tangleStateVector_negTwistTangle (a : Rˣ) :
    tangleStateVector negTwistTangle a = ((a : R), ((a⁻¹ : Rˣ) : R)) := by
  let heq : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
  have hsum : ∀ p : TanglePairing, statePairingCoeff negTwistTangle a p =
      (if TanglePairing.horiz = p then (a : R) else 0) +
      (if TanglePairing.vert = p then ((a⁻¹ : Rˣ) : R) else 0) := fun p ↦ by
    rw [statePairingCoeff, ← Equiv.sum_comp heq.symm, Fintype.sum_bool]
    simp [heq, negTwistTangle, stateConnectivity_singleCrossing, stateWeight_def]
  exact Prod.ext (by simp [tangleStateVector, hsum]) (by simp [tangleStateVector, hsum])

/-- 90-degree rotation swaps the two components of `tangleStateVector`. -/
theorem tangleStateVector_rot90 {n : ℕ} (T : TanglePD n) (a : Rˣ) :
    tangleStateVector T.rot90 a = ((tangleStateVector T a).2, (tangleStateVector T a).1) := by
  refine Prod.ext ?_ ?_ <;>
  · simp only [tangleStateVector, statePairingCoeff, stateConnectivity_rot90,
      TangleConnectivity.rot90_pairing, TangleConnectivity.rot90_internalLoops]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    cases (T.stateConnectivity s).pairing <;> simp

/-- Mirroring a tangle inverts the bracket parameter `a` in `tangleStateVector`. -/
theorem tangleStateVector_mirror {n : ℕ} (T : TanglePD n) (a : Rˣ) :
    tangleStateVector T.mirror a = tangleStateVector T a⁻¹ := by
  let invEquiv : (Fin n → Bool) ≃ (Fin n → Bool) :=
    ⟨fun s i ↦ !s i, fun s i ↦ !s i, fun s ↦ by funext i; simp, fun s ↦ by funext i; simp⟩
  refine Prod.ext ?_ ?_ <;>
  · simp only [tangleStateVector, statePairingCoeff]; rw [← Equiv.sum_comp invEquiv]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hst : T.mirror.stateConnectivity (invEquiv s) = T.stateConnectivity s := by
      rw [stateConnectivity_mirror]; congr 1; funext i; simp [invEquiv]
    have hwt : stateWeight (invEquiv s) a = stateWeight s a⁻¹ := by
      rw [stateWeight_inv, ← stateWeight_not]; rfl
    rw [hst, hwt, jonesDelta_inv]

/-- Kauffman bracket of the numerator closure `N(T)` of a planar tangle `T`. -/
theorem kauffmanBracket_numeratorClosure {n : ℕ} {T : TanglePD n} (hT : T.IsPlanar) (a : Rˣ) :
    (numeratorClosure T).kauffmanBracket a =
      jonesDelta a * (tangleStateVector T a).1 + (tangleStateVector T a).2 := by
  rw [PDCode.kauffmanBracket_def, tangleStateVector, statePairingCoeff, statePairingCoeff,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [stateLoopCount_numeratorClosure, TangleConnectivity.numeratorComponents_apply]
  have hp := hT s
  cases hc : (T.stateConnectivity s).pairing
  · simp [pow_succ]; ring
  · simp
  · exact absurd hc hp

/-- Kauffman bracket of the denominator closure `D(T)` of a planar tangle `T`. -/
theorem kauffmanBracket_denominatorClosure {n : ℕ} {T : TanglePD n} (hT : T.IsPlanar) (a : Rˣ) :
    (denominatorClosure T).kauffmanBracket a =
      (tangleStateVector T a).1 + jonesDelta a * (tangleStateVector T a).2 := by
  rw [PDCode.kauffmanBracket_def, tangleStateVector, statePairingCoeff, statePairingCoeff,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [stateLoopCount_denominatorClosure, TangleConnectivity.denominatorComponents_apply]
  have hp := hT s
  cases hc : (T.stateConnectivity s).pairing
  · simp
  · simp [pow_succ]; ring
  · exact absurd hc hp

private def appendBoolEquiv (n₁ n₂ : ℕ) :
    (Fin n₁ → Bool) × (Fin n₂ → Bool) ≃ (Fin (n₁ + n₂) → Bool) where
  toFun p := Fin.append p.1 p.2
  invFun s := (fun i ↦ s (Fin.castAdd n₂ i), fun j ↦ s (Fin.natAdd n₁ j))
  left_inv p := by ext i <;> simp
  right_inv s := by funext k; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k <;> simp

/-- Exact `TL_2` composition formula for horizontal tangle sum:
`(u₁, v₁) +_h (u₂, v₂) = (u₁ u₂, u₁ v₂ + v₁ u₂ + δ v₁ v₂)`. -/
theorem tangleStateVector_hsum {n₁ n₂ : ℕ} {T₁ : TanglePD n₁} {T₂ : TanglePD n₂}
    (h₁ : T₁.IsPlanar) (h₂ : T₂.IsPlanar) (a : Rˣ) :
    tangleStateVector (T₁.hsum T₂) a =
      ((tangleStateVector T₁ a).1 * (tangleStateVector T₂ a).1,
       (tangleStateVector T₁ a).1 * (tangleStateVector T₂ a).2 +
         (tangleStateVector T₁ a).2 * (tangleStateVector T₂ a).1 +
         jonesDelta a * (tangleStateVector T₁ a).2 * (tangleStateVector T₂ a).2) := by
  have hdecomp : ∀ p : TanglePairing, statePairingCoeff (T₁.hsum T₂) a p =
      ∑ s₁ : Fin n₁ → Bool, ∑ s₂ : Fin n₂ → Bool,
        if ((T₁.stateConnectivity s₁).hsum (T₂.stateConnectivity s₂)).pairing = p then
          (stateWeight s₁ a : R) * (stateWeight s₂ a : R) *
            jonesDelta a ^ ((T₁.stateConnectivity s₁).hsum (T₂.stateConnectivity s₂)).internalLoops
        else 0 := fun p ↦ by
    rw [statePairingCoeff, ← Equiv.sum_comp (appendBoolEquiv n₁ n₂), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦ ?_
    simp only [appendBoolEquiv, Equiv.coe_fn_mk, stateConnectivity_hsum, stateWeight_append,
      Units.val_mul]
  refine Prod.ext ?_ ?_
  · change statePairingCoeff (T₁.hsum T₂) a .horiz =
      statePairingCoeff T₁ a .horiz * statePairingCoeff T₂ a .horiz
    rw [hdecomp .horiz, statePairingCoeff, statePairingCoeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
    have hp1 := h₁ s₁; have hp2 := h₂ s₂
    cases hc1 : (T₁.stateConnectivity s₁).pairing <;>
      cases hc2 : (T₂.stateConnectivity s₂).pairing
    all_goals first
      | exact absurd hc1 hp1 | exact absurd hc2 hp2
      | (simp [TangleConnectivity.hsum_pairing, TangleConnectivity.hsum_internalLoops,
          pairing_hsum_eq, hc1, hc2, pow_add]; ring)
      | simp [TangleConnectivity.hsum_pairing, pairing_hsum_eq, hc1, hc2]
  · change statePairingCoeff (T₁.hsum T₂) a .vert =
      statePairingCoeff T₁ a .horiz * statePairingCoeff T₂ a .vert +
      statePairingCoeff T₁ a .vert * statePairingCoeff T₂ a .horiz +
      jonesDelta a * statePairingCoeff T₁ a .vert * statePairingCoeff T₂ a .vert
    rw [hdecomp .vert, statePairingCoeff, statePairingCoeff, statePairingCoeff, statePairingCoeff]
    have hmul3 : jonesDelta a * (∑ s₁, if (T₁.stateConnectivity s₁).pairing = .vert then
          (stateWeight s₁ a : R) * jonesDelta a ^ (T₁.stateConnectivity s₁).internalLoops else 0) =
        ∑ s₁, jonesDelta a * (if (T₁.stateConnectivity s₁).pairing = .vert then
          (stateWeight s₁ a : R) * jonesDelta a ^ (T₁.stateConnectivity s₁).internalLoops else 0) :=
      Finset.mul_sum _ _ _
    rw [hmul3, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
    have hp1 := h₁ s₁; have hp2 := h₂ s₂
    cases hc1 : (T₁.stateConnectivity s₁).pairing <;>
      cases hc2 : (T₂.stateConnectivity s₂).pairing
    all_goals first
      | exact absurd hc1 hp1 | exact absurd hc2 hp2
      | (simp [TangleConnectivity.hsum_pairing, pairing_hsum_eq, hc1, hc2]; done)
      | (simp [TangleConnectivity.hsum_pairing, TangleConnectivity.hsum_internalLoops,
          pairing_hsum_eq, hc1, hc2, pow_add, pow_succ]; ring)

/-- Horizontal tangle sum corresponds precisely to multiplication in
`TauCeti.TemperleyLieb R δ 2`. -/
theorem tangleTL2_hsum {n₁ n₂ : ℕ} {T₁ : TanglePD n₁} {T₂ : TanglePD n₂}
    (h₁ : T₁.IsPlanar) (h₂ : T₂.IsPlanar) (a : Rˣ) :
    tangleTL2 (T₁.hsum T₂) a = tangleTL2 T₁ a * tangleTL2 T₂ a := by
  simp only [tangleTL2, tangleStateVector_hsum h₁ h₂]
  set u₁ := (tangleStateVector T₁ a).1; set v₁ := (tangleStateVector T₁ a).2
  set u₂ := (tangleStateVector T₂ a).1; set v₂ := (tangleStateVector T₂ a).2
  set e₀ := TemperleyLieb.e (R := R) (n := 2) (jonesDelta a) (0 : Fin (2 - 1))
  have he2 : e₀ * e₀ = jonesDelta a • e₀ :=
    TemperleyLieb.e_mul_self (R := R) (n := 2) (δ := jonesDelta a) (0 : Fin (2 - 1))
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, he2,
    add_smul, smul_add, smul_smul]
  rw [show jonesDelta a * v₁ * v₂ = v₂ * (v₁ * jonesDelta a) by ring,
    show u₁ * u₂ = u₂ * u₁ by ring, show u₁ * v₂ = v₂ * u₁ by ring,
    show v₁ * u₂ = u₂ * v₁ by ring]
  abel

/-- Exact `TL_2` composition formula for vertical tangle sum. -/
theorem tangleStateVector_vsum {n₁ n₂ : ℕ} {T₁ : TanglePD n₁} {T₂ : TanglePD n₂}
    (h₁ : T₁.IsPlanar) (h₂ : T₂.IsPlanar) (a : Rˣ) :
    tangleStateVector (T₁.vsum T₂) a =
      (jonesDelta a * (tangleStateVector T₁ a).1 * (tangleStateVector T₂ a).1 +
         (tangleStateVector T₁ a).1 * (tangleStateVector T₂ a).2 +
         (tangleStateVector T₁ a).2 * (tangleStateVector T₂ a).1,
       (tangleStateVector T₁ a).2 * (tangleStateVector T₂ a).2) := by
  rw [TanglePD.vsum, tangleStateVector_rot90, tangleStateVector_hsum h₁.rot90 h₂.rot90,
    tangleStateVector_rot90, tangleStateVector_rot90]
  exact Prod.ext (by ring) (by ring)

/-- Krebes's fundamental Kauffman-bracket linearity formula:
`⟨N(T +_h S)⟩ = u(T) ⟨N(S)⟩ + v(T) ⟨D(S)⟩` for any planar `T` and any `S`. -/
theorem kauffmanBracket_glueClosure {n₁ n₂ : ℕ} {T : TanglePD n₁} (hT : T.IsPlanar)
    (S : TanglePD n₂) (a : Rˣ) :
    (glueClosure T S).kauffmanBracket a =
      (tangleStateVector T a).1 * (numeratorClosure S).kauffmanBracket a +
        (tangleStateVector T a).2 * (denominatorClosure S).kauffmanBracket a := by
  rw [glueClosure_def, PDCode.kauffmanBracket_def, ← Equiv.sum_comp (appendBoolEquiv n₁ n₂),
    Fintype.sum_prod_type, tangleStateVector, statePairingCoeff, statePairingCoeff,
    PDCode.kauffmanBracket_def, PDCode.kauffmanBracket_def,
    Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
  simp only [appendBoolEquiv, Equiv.coe_fn_mk, stateLoopCount_numeratorClosure,
    stateLoopCount_denominatorClosure, stateConnectivity_hsum, stateWeight_append, Units.val_mul,
    TangleConnectivity.numeratorComponents_apply, TangleConnectivity.denominatorComponents_apply,
    TangleConnectivity.hsum_pairing, TangleConnectivity.hsum_internalLoops]
  have hp1 := hT s₁
  cases hc1 : (T.stateConnectivity s₁).pairing
  · cases hc2 : (S.stateConnectivity s₂).pairing <;>
      simp [pairing_hsum_eq, pow_add, pow_succ] <;> ring
  · cases hc2 : (S.stateConnectivity s₂).pairing <;>
      simp [pairing_hsum_eq, pow_add, pow_succ] <;> ring
  · exact absurd hc1 hp1

end StateVector

end KnotTheory.BMWTangleJonesRoots
