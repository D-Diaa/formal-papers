/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.SafeRecursion.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.FinCases
import PaperLib.Computability.Complexity.BinaryNat
import PaperLib.Computability.Complexity.SafeRecursion.Combinators
import PaperLib.Computability.Complexity.SafeRecursion.PolyBound

/-!
# Bellantoni–Cook Completeness and Exact Characterization of `FPTime`

This module proves the completeness direction of Bellantoni and Cook's characterization of
deterministic polynomial-time functions (`Computability.FPTime.bellantoniCook`) and combines it
with `Computability.BellantoniCook.fpTime` to establish the exact equivalence
`Computability.bellantoniCook_iff_fpTime`.

## Main results

- `Computability.FPTime.bellantoniCook`: completeness of Bellantoni–Cook safe recursion for
  multivariate polynomial-time computable functions (`Computability.FPTime`).
- `Computability.bellantoniCook_iff_fpTime`: exact characterization of `Computability.FPTime` as
  the zero-safe-argument fragment of `Computability.BellantoniCook`.
- `Computability.not_fpTime_two_pow`, `Computability.fpTime_const`,
  `Computability.fpTime_proj`: exponential non-membership and closure of `Computability.FPTime`
  under constant functions and coordinate projections.

## References

- S. Bellantoni and S. Cook, *A new recursion-theoretic characterization of the polytime functions*,
  Comput. Complexity 2 (1992), no. 2, 97–110, doi:10.1007/BF01201998.
- P. Clote and E. Kranakis, *Boolean Functions and Computation Models*, Springer-Verlag, Berlin,
  2002, ISBN 3-540-59436-1.
- S. Cook and P. Nguyen, *Logical Foundations of Proof Complexity*, Cambridge University Press,
  2010, doi:10.1017/CBO9780511676277, ISBN 978-0-521-51729-4.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009, doi:10.1017/CBO9780511804090, ISBN 978-0-521-42426-4.

## Tags

Bellantoni-Cook, safe recursion, polynomial time, FP, Turing machine simulation
-/

public section

namespace Computability

/-! ### Section 1: Totalized Multi-Stack Step and Finite Reachable Symbol Sets -/

private def stepTotal (tm : Turing.FinTM2) (c : tm.Cfg) : tm.Cfg :=
  (tm.step c).getD c

private lemma stepTotal_of_l_none (tm : Turing.FinTM2) {c : tm.Cfg} (h : c.l = none) :
    stepTotal tm c = c := by
  rcases c with ⟨l, v, S⟩
  dsimp only at h
  subst h
  rfl

private lemma stepTotal_of_l_some (tm : Turing.FinTM2) (l : tm.Λ) (v : tm.σ)
    (S : ∀ k, List (tm.Γ k)) :
    stepTotal tm ⟨some l, v, S⟩ =
      let _ := tm.kDecidableEq
      Turing.TM2.stepAux (tm.m l) v S := rfl

private lemma iterate_stepTotal_of_l_none (tm : Turing.FinTM2) {c : tm.Cfg} (h : c.l = none)
    (n : ℕ) : (stepTotal tm)^[n] c = c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, stepTotal_of_l_none tm h]

private lemma iterate_bind_none_local {α : Type*} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

private lemma iterate_stepTotal_of_evals (tm : Turing.FinTM2) (t : ℕ) {c c' : tm.Cfg}
    (h : (flip bind tm.step)^[t] (some c) = some c') : (stepTotal tm)^[t] c = c' := by
  induction t generalizing c with
  | zero => exact Option.some.inj h
  | succ t ih =>
    rcases hstep : tm.step c with _ | c₁
    · rw [Function.iterate_succ_apply] at h
      change (flip bind tm.step)^[t] (tm.step c) = some c' at h
      rw [hstep, iterate_bind_none_local] at h
      cases h
    · rw [Function.iterate_succ_apply] at h ⊢
      change (flip bind tm.step)^[t] (tm.step c) = some c' at h
      rw [hstep] at h
      have htot : stepTotal tm c = c₁ := by unfold stepTotal; rw [hstep]; rfl
      rw [htot]
      exact ih h

private lemma iterate_stepTotal_ge_of_evals (tm : Turing.FinTM2) {t N : ℕ} {c c' : tm.Cfg}
    (h : (flip bind tm.step)^[t] (some c) = some c') (hc' : c'.l = none) (htN : t ≤ N) :
    (stepTotal tm)^[N] c = c' := by
  rw [show N = (N - t) + t by omega, Function.iterate_add_apply,
    iterate_stepTotal_of_evals tm t h, iterate_stepTotal_of_l_none tm hc']

private lemma length_stepTotal_stk_le (tm : Turing.FinTM2) (c : tm.Cfg) (k : tm.K) :
    ((stepTotal tm c).stk k).length ≤ (c.stk k).length + tm.stepPushBound := by
  rcases hstep : tm.step c with _ | c₁
  · have htot : stepTotal tm c = c := by unfold stepTotal; rw [hstep]; rfl
    rw [htot]
    exact Nat.le_add_right _ _
  · have htot : stepTotal tm c = c₁ := by unfold stepTotal; rw [hstep]; rfl
    rw [htot]
    exact tm.length_step_stk_le hstep k

private lemma length_iterate_stepTotal_stk_le (tm : Turing.FinTM2) (t : ℕ) (c : tm.Cfg)
    (k : tm.K) :
    (((stepTotal tm)^[t] c).stk k).length ≤ (c.stk k).length + t * tm.stepPushBound := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have h1 := length_stepTotal_stk_le tm ((stepTotal tm)^[t] c) k
    rw [Nat.succ_mul]
    omega

private def stmtPushed (tm : Turing.FinTM2) [∀ k, DecidableEq (tm.Γ k)] (k : tm.K) :
    Turing.TM2.Stmt tm.Γ tm.Λ tm.σ → Finset (tm.Γ k)
  | .push k' g q =>
    let _ := tm.kDecidableEq
    let _ := tm.σFin
    (if h : k' = k then Finset.univ.image (fun v : tm.σ ↦ h ▸ g v) else ∅) ∪ stmtPushed tm k q
  | .peek _ _ q | .pop _ _ q | .load _ q => stmtPushed tm k q
  | .branch _ q₁ q₂ => stmtPushed tm k q₁ ∪ stmtPushed tm k q₂
  | .goto _ | .halt => ∅

private def reachSym (tm : Turing.FinTM2) [∀ k, DecidableEq (tm.Γ k)] (k : tm.K) :
    Finset (tm.Γ k) :=
  let _ := tm.kDecidableEq
  let _ := tm.ΛFin
  let _ := tm.Γk₀Fin
  (Finset.univ.biUnion fun l : tm.Λ ↦ stmtPushed tm k (tm.m l)) ∪
    if h : k = tm.k₀ then h ▸ (Finset.univ : Finset (tm.Γ tm.k₀)) else ∅

private lemma mem_reachSym_k₀ (tm : Turing.FinTM2) [∀ k, DecidableEq (tm.Γ k)]
    (a : tm.Γ tm.k₀) : a ∈ reachSym tm tm.k₀ := by
  let _ := tm.kDecidableEq
  let _ := tm.ΛFin
  let _ := tm.Γk₀Fin
  unfold reachSym
  refine Finset.mem_union_right _ ?_
  simp only [↓reduceDIte]
  exact Finset.mem_univ a

private lemma stmtPushed_subset_reachSym (tm : Turing.FinTM2) [∀ k, DecidableEq (tm.Γ k)]
    (l : tm.Λ) (k : tm.K) : stmtPushed tm k (tm.m l) ⊆ reachSym tm k := by
  let _ := tm.kDecidableEq
  let _ := tm.ΛFin
  let _ := tm.Γk₀Fin
  unfold reachSym
  exact (Finset.subset_biUnion_of_mem (fun l' : tm.Λ ↦ stmtPushed tm k (tm.m l'))
    (Finset.mem_univ l)).trans Finset.subset_union_left

private def AllInReach (tm : Turing.FinTM2) [∀ k, DecidableEq (tm.Γ k)]
    (S : ∀ k, List (tm.Γ k)) : Prop :=
  ∀ k a, a ∈ S k → a ∈ reachSym tm k

private lemma allInReach_initList (tm : Turing.FinTM2) [∀ k, DecidableEq (tm.Γ k)]
    (L : List (tm.Γ tm.k₀)) : AllInReach tm (Turing.initList tm L).stk := by
  intro k a ha
  let _ := tm.kDecidableEq
  simp only [Turing.initList] at ha
  split_ifs at ha with hk
  · subst hk
    exact mem_reachSym_k₀ tm a
  · cases ha

private lemma allInReach_update_cons (tm : Turing.FinTM2) [∀ k, DecidableEq (tm.Γ k)]
    {S : ∀ k, List (tm.Γ k)} (hS : AllInReach tm S) {k' : tm.K} {a : tm.Γ k'}
    (ha : a ∈ reachSym tm k') : AllInReach tm (Function.update S k' (a :: S k')) := by
  intro k x hx
  by_cases hk : k = k'
  · subst hk
    rw [Function.update_self] at hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ha
    · exact hS k x hx'
  · rw [Function.update_of_ne hk] at hx
    exact hS k x hx

private lemma allInReach_update_tail (tm : Turing.FinTM2) [∀ k, DecidableEq (tm.Γ k)]
    {S : ∀ k, List (tm.Γ k)} (hS : AllInReach tm S) (k' : tm.K) :
    AllInReach tm (Function.update S k' (S k').tail) := by
  intro k x hx
  by_cases hk : k = k'
  · subst hk
    rw [Function.update_self] at hx
    exact hS k x (List.mem_of_mem_tail hx)
  · rw [Function.update_of_ne hk] at hx
    exact hS k x hx

private lemma mem_reachSym_push (tm : Turing.FinTM2) [∀ k, DecidableEq (tm.Γ k)]
    {k' : tm.K} {g : tm.σ → tm.Γ k'} {q : Turing.TM2.Stmt tm.Γ tm.Λ tm.σ}
    (hq : ∀ k, stmtPushed tm k (.push k' g q) ⊆ reachSym tm k) (v : tm.σ) :
    g v ∈ reachSym tm k' := by
  let _ := tm.σFin
  refine hq k' (Finset.mem_union_left _ ?_)
  simp only [↓reduceDIte]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ v)

private lemma allInReach_stepAux (tm : Turing.FinTM2) [∀ k, DecidableEq (tm.Γ k)]
    (q : Turing.TM2.Stmt tm.Γ tm.Λ tm.σ) (hq : ∀ k, stmtPushed tm k q ⊆ reachSym tm k)
    (v : tm.σ) (S : ∀ k, List (tm.Γ k)) (hS : AllInReach tm S) :
    let _ := tm.kDecidableEq
    AllInReach tm (Turing.TM2.stepAux q v S).stk := by
  let _ := tm.kDecidableEq
  induction q generalizing v S with
  | push k' g q ih =>
    have hq' : ∀ k, stmtPushed tm k q ⊆ reachSym tm k := fun k ↦
      Finset.subset_union_right.trans (hq k)
    exact ih hq' v _ (allInReach_update_cons tm hS (mem_reachSym_push tm hq v))
  | peek k' f q ih =>
    exact ih hq (f v (S k').head?) S hS
  | pop k' f q ih =>
    exact ih hq (f v (S k').head?) _ (allInReach_update_tail tm hS k')
  | load f q ih =>
    exact ih hq (f v) S hS
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [Turing.TM2.stepAux]
    cases c v
    · exact ih₂ (fun k ↦ Finset.subset_union_right.trans (hq k)) v S hS
    · exact ih₁ (fun k ↦ Finset.subset_union_left.trans (hq k)) v S hS
  | goto _ => exact hS
  | halt => exact hS

private lemma allInReach_stepTotal (tm : Turing.FinTM2) [∀ k, DecidableEq (tm.Γ k)]
    {c : tm.Cfg} (hc : AllInReach tm c.stk) : AllInReach tm (stepTotal tm c).stk := by
  rcases c with ⟨_ | l, v, S⟩
  · exact hc
  · rw [stepTotal_of_l_some]
    exact allInReach_stepAux tm (tm.m l) (stmtPushed_subset_reachSym tm l) v S hc

private lemma allInReach_iterate_stepTotal (tm : Turing.FinTM2) [∀ k, DecidableEq (tm.Γ k)]
    {c : tm.Cfg} (hc : AllInReach tm c.stk) (t : ℕ) :
    AllInReach tm ((stepTotal tm)^[t] c).stk := by
  induction t with
  | zero => exact hc
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact allInReach_stepTotal tm ih

/-! ### Section 2: Fixed Bit-Width Configuration Encoding -/

private structure MachineEnc (tm : Turing.FinTM2) [∀ k, DecidableEq (tm.Γ k)] where
  r : ℕ
  dL : ℕ
  dS : ℕ
  dG : tm.K → ℕ
  eK : tm.K ≃ Fin r
  eL : Option tm.Λ ≃ Fin dL
  eS : tm.σ ≃ Fin dS
  eG : ∀ k, {a : tm.Γ k // a ∈ reachSym tm k} ≃ Fin (dG k)
  b : ℕ
  hb_pos : 1 ≤ b
  hdL : dL < 2 ^ b
  hdS : dS < 2 ^ b
  hdG : ∀ k, dG k + 1 < 2 ^ b

private lemma exists_machineEnc (tm : Turing.FinTM2) [∀ k, DecidableEq (tm.Γ k)] :
    Nonempty (MachineEnc tm) := by
  let _ := tm.kDecidableEq
  let _ := tm.kFin
  let _ := tm.ΛFin
  let _ := tm.σFin
  let eK := Fintype.equivFin tm.K
  let eL := Fintype.equivFin (Option tm.Λ)
  let eS := Fintype.equivFin tm.σ
  let dG : tm.K → ℕ := fun k ↦ Fintype.card {a : tm.Γ k // a ∈ reachSym tm k}
  let eG : ∀ k, {a : tm.Γ k // a ∈ reachSym tm k} ≃ Fin (dG k) :=
    fun k ↦ Fintype.equivFin {a : tm.Γ k // a ∈ reachSym tm k}
  let b : ℕ := max 1 (max (Fintype.card (Option tm.Λ))
    (max (Fintype.card tm.σ) (Finset.univ.sup dG + 1)))
  refine ⟨⟨Fintype.card tm.K, Fintype.card (Option tm.Λ), Fintype.card tm.σ, dG, eK, eL, eS, eG,
    b, le_max_left _ _, ?_, ?_, ?_⟩⟩
  · exact lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) Nat.lt_two_pow_self
  · exact lt_of_le_of_lt
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) Nat.lt_two_pow_self
  · intro k
    have hk : dG k ≤ Finset.univ.sup dG := Finset.le_sup (Finset.mem_univ k)
    have hle : dG k + 1 ≤ b :=
      (Nat.add_le_add_right hk 1).trans
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    exact lt_of_le_of_lt hle Nat.lt_two_pow_self

private def encSym {tm : Turing.FinTM2} [∀ k, DecidableEq (tm.Γ k)] (E : MachineEnc tm)
    (k : tm.K) (a : tm.Γ k) : ℕ :=
  if h : a ∈ reachSym tm k then (E.eG k ⟨a, h⟩).val + 1 else 0

private lemma encSym_lt {tm : Turing.FinTM2} [∀ k, DecidableEq (tm.Γ k)] (E : MachineEnc tm)
    (k : tm.K) (a : tm.Γ k) : encSym E k a < 2 ^ E.b := by
  unfold encSym
  split_ifs with h
  · have h1 := (E.eG k ⟨a, h⟩).isLt
    have h2 := E.hdG k
    omega
  · exact Nat.two_pow_pos E.b

private lemma encSym_pos {tm : Turing.FinTM2} [∀ k, DecidableEq (tm.Γ k)] (E : MachineEnc tm)
    {k : tm.K} {a : tm.Γ k} (ha : a ∈ reachSym tm k) : 0 < encSym E k a := by
  simp [encSym, ha]

private def encStack {tm : Turing.FinTM2} [∀ k, DecidableEq (tm.Γ k)] (E : MachineEnc tm)
    (k : tm.K) : List (tm.Γ k) → ℕ
  | [] => 0
  | a :: L => encSym E k a + 2 ^ E.b * encStack E k L

private lemma encStack_lt {tm : Turing.FinTM2} [∀ k, DecidableEq (tm.Γ k)] (E : MachineEnc tm)
    (k : tm.K) (L : List (tm.Γ k)) : encStack E k L < 2 ^ (E.b * L.length) := by
  induction L with
  | nil => simp [encStack]
  | cons a L ih =>
    simp only [encStack, List.length_cons, Nat.mul_succ, pow_add, mul_comm (2 ^ (E.b * L.length))]
    have ha : encSym E k a < 2 ^ E.b := encSym_lt E k a
    have h1 : encStack E k L + 1 ≤ 2 ^ (E.b * L.length) := ih
    calc encSym E k a + 2 ^ E.b * encStack E k L
      _ < 2 ^ E.b + 2 ^ E.b * encStack E k L := Nat.add_lt_add_right ha _
      _ = 2 ^ E.b * (encStack E k L + 1) := by ring
      _ ≤ 2 ^ E.b * 2 ^ (E.b * L.length) := Nat.mul_le_mul_left _ h1

private lemma encStack_cons_mod {tm : Turing.FinTM2} [∀ k, DecidableEq (tm.Γ k)]
    (E : MachineEnc tm) (k : tm.K) (a : tm.Γ k) (L : List (tm.Γ k)) :
    encStack E k (a :: L) % 2 ^ E.b = encSym E k a := by
  simp only [encStack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (encSym_lt E k a)]

private lemma encStack_cons_div {tm : Turing.FinTM2} [∀ k, DecidableEq (tm.Γ k)]
    (E : MachineEnc tm) (k : tm.K) (a : tm.Γ k) (L : List (tm.Γ k)) :
    encStack E k (a :: L) / 2 ^ E.b = encStack E k L := by
  simp only [encStack, Nat.add_mul_div_left _ _ (Nat.two_pow_pos E.b),
    Nat.div_eq_of_lt (encSym_lt E k a), zero_add]

private lemma encStack_div_eq_tail {tm : Turing.FinTM2} [∀ k, DecidableEq (tm.Γ k)]
    (E : MachineEnc tm) (k : tm.K) (L : List (tm.Γ k)) :
    encStack E k L / 2 ^ E.b = encStack E k L.tail := by
  cases L with
  | nil => simp [encStack]
  | cons a L => exact encStack_cons_div E k a L

private lemma encStack_congr {tm : Turing.FinTM2} [∀ k, DecidableEq (tm.Γ k)] (E : MachineEnc tm)
    (S : ∀ k, List (tm.Γ k)) {k₁ k₂ : tm.K} (h : k₁ = k₂) :
    encStack E k₁ (S k₁) = encStack E k₂ (S k₂) := by
  subst h; rfl

private lemma vec_ofFn_zero (f : Fin 0 → ℕ) : List.Vector.ofFn f = List.Vector.nil := by
  ext i; exact i.elim0

private lemma vec_ofFn_const_one {α : Type*} (a : α) :
    List.Vector.ofFn (fun _ : Fin 1 ↦ a) = a ::ᵥ List.Vector.nil := by
  ext i; fin_cases i; simp

private lemma bc_compZero {s m n : ℕ} {h : List.Vector ℕ 0 → List.Vector ℕ s → ℕ}
    {ts : Fin s → List.Vector ℕ m → List.Vector ℕ n → ℕ}
    (hh : BellantoniCook h) (hts : ∀ j, BellantoniCook (ts j)) :
    BellantoniCook (fun xs ys ↦ h List.Vector.nil (List.Vector.ofFn fun j ↦ ts j xs ys)) :=
  (BellantoniCook.comp hh (gs := fun i : Fin 0 ↦ i.elim0) (fun i ↦ i.elim0) hts).of_eq
    fun _ _ ↦ by rw [vec_ofFn_zero]

private def cfgSlots {tm : Turing.FinTM2} [∀ k, DecidableEq (tm.Γ k)] (E : MachineEnc tm)
    (c : tm.Cfg) (j : Fin (E.r + 2)) : ℕ :=
  Fin.cases (E.eL c.l).val
    (Fin.cases (E.eS c.var).val
      (fun i ↦ encStack E (E.eK.symm i) (c.stk (E.eK.symm i)))) j

private def stateVec {tm : Turing.FinTM2} [∀ k, DecidableEq (tm.Γ k)] (E : MachineEnc tm)
    (v : tm.σ) (S : ∀ k, List (tm.Γ k)) : List.Vector ℕ (E.r + 1) :=
  (E.eS v).val ::ᵥ List.Vector.ofFn (fun i : Fin E.r ↦ encStack E (E.eK.symm i) (S (E.eK.symm i)))

private lemma stateVec_head {tm : Turing.FinTM2} [∀ k, DecidableEq (tm.Γ k)]
    (E : MachineEnc tm) (v : tm.σ) (S : ∀ k, List (tm.Γ k)) :
    (stateVec E v S).head = (E.eS v).val := rfl

private lemma stateVec_get_zero {tm : Turing.FinTM2} [∀ k, DecidableEq (tm.Γ k)]
    (E : MachineEnc tm) (v : tm.σ) (S : ∀ k, List (tm.Γ k)) :
    (stateVec E v S).get 0 = (E.eS v).val := by
  simp [stateVec]

private lemma stateVec_get_succ {tm : Turing.FinTM2} [∀ k, DecidableEq (tm.Γ k)]
    (E : MachineEnc tm) (v : tm.σ) (S : ∀ k, List (tm.Γ k)) (i : Fin E.r) :
    (stateVec E v S).get i.succ = encStack E (E.eK.symm i) (S (E.eK.symm i)) := by
  simp [stateVec]

/-! ### Section 3: One-Step Multi-Stack Simulation in `BellantoniCook` -/

private lemma exists_bc_stateTab {tm : Turing.FinTM2} [∀ k, DecidableEq (tm.Γ k)]
    (E : MachineEnc tm) (g : tm.σ → ℕ) :
    ∃ G : List.Vector ℕ 0 → List.Vector ℕ (E.r + 1) → ℕ, BellantoniCook G ∧
      ∀ (v : tm.σ) (S : ∀ k, List (tm.Γ k)), G List.Vector.nil (stateVec E v S) = g v := by
  refine ⟨fun _ ys ↦
      if h : ys.get 0 < E.dS then g (E.eS.symm ⟨ys.get 0, h⟩) else 0,
    BellantoniCook.caseFin (BellantoniCook.projSafe 0)
      (fun i ↦ BellantoniCook.constNat 0 (E.r + 1) (g (E.eS.symm i)))
      (BellantoniCook.constNat 0 (E.r + 1) 0), ?_⟩
  intro v S
  have hv : (stateVec E v S).get 0 = (E.eS v).val := stateVec_get_zero E v S
  simp only [hv, (E.eS v).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]

private lemma exists_bc_peekTab {tm : Turing.FinTM2} [∀ k, DecidableEq (tm.Γ k)]
    (E : MachineEnc tm) (k : tm.K) (g : tm.σ → Option (tm.Γ k) → ℕ) :
    ∃ G : List.Vector ℕ 0 → List.Vector ℕ (E.r + 1) → ℕ, BellantoniCook G ∧
      ∀ (v : tm.σ) (S : ∀ k', List (tm.Γ k')), AllInReach tm S →
        G List.Vector.nil (stateVec E v S) = g v (S k).head? := by
  obtain ⟨G0, hG0, hG0_eq⟩ := exists_bc_stateTab E (fun v ↦ g v none)
  have hbr_ex : ∀ c : Fin (E.dG k),
      ∃ Gc : List.Vector ℕ 0 → List.Vector ℕ (E.r + 1) → ℕ, BellantoniCook Gc ∧
        ∀ (v : tm.σ) (S : ∀ k', List (tm.Γ k')),
          Gc List.Vector.nil (stateVec E v S) = g v (some ((E.eG k).symm c).val) :=
    fun c ↦ exists_bc_stateTab E (fun v ↦ g v (some ((E.eG k).symm c).val))
  choose Gs hGs hGs_eq using hbr_ex
  let branches : Fin (E.dG k + 1) → List.Vector ℕ 0 → List.Vector ℕ (E.r + 1) → ℕ :=
    Fin.cases G0 Gs
  have hbr : ∀ c, BellantoniCook (branches c) := fun c ↦ Fin.cases hG0 hGs c
  let key : List.Vector ℕ 0 → List.Vector ℕ (E.r + 1) → ℕ :=
    fun _ ys ↦ ys.get (E.eK k).succ % 2 ^ E.b
  have hkey : BellantoniCook key :=
    BellantoniCook.comp_modTwoPow E.b (BellantoniCook.projSafe (E.eK k).succ)
  refine ⟨fun xs ys ↦
      if h : key xs ys < E.dG k + 1 then branches ⟨key xs ys, h⟩ xs ys else 0,
    BellantoniCook.caseFin hkey hbr (BellantoniCook.constNat 0 (E.r + 1) 0), ?_⟩
  intro v S hS
  have htop : key List.Vector.nil (stateVec E v S) = encStack E k (S k) % 2 ^ E.b := by
    simp only [key, stateVec_get_succ]
    exact congrArg (· % 2 ^ E.b) (encStack_congr E S (E.eK.symm_apply_apply k))
  dsimp only
  rw [htop]
  rcases hSk : S k with _ | ⟨a, L⟩
  · simp only [encStack, Nat.zero_mod, Nat.zero_lt_succ, ↓reduceDIte, List.head?_nil]
    exact hG0_eq v S
  · have ha : a ∈ reachSym tm k := hS k a (by simp [hSk])
    have hmod : encStack E k (a :: L) % 2 ^ E.b = (E.eG k ⟨a, ha⟩).val + 1 := by
      simp only [encStack_cons_mod, encSym, ha, ↓reduceDIte]
    have hlt : (E.eG k ⟨a, ha⟩).val + 1 < E.dG k + 1 := Nat.succ_lt_succ (E.eG k ⟨a, ha⟩).isLt
    simp only [hmod, hlt, ↓reduceDIte]
    have hidx : (⟨(E.eG k ⟨a, ha⟩).val + 1, hlt⟩ : Fin (E.dG k + 1)) =
        (E.eG k ⟨a, ha⟩).succ := rfl
    rw [hidx]
    simpa [branches] using hGs_eq (E.eG k ⟨a, ha⟩) v S

private lemma bc_slotKeepRest {tm : Turing.FinTM2} [∀ k, DecidableEq (tm.Γ k)] (E : MachineEnc tm)
    {G : List.Vector ℕ 0 → List.Vector ℕ (E.r + 1) → ℕ} (hG : BellantoniCook G) :
    let F : Fin (E.r + 2) → List.Vector ℕ 0 → List.Vector ℕ (E.r + 1) → ℕ :=
      Fin.cases G (Fin.cases (fun _ ys ↦ ys.get 0) (fun i _ ys ↦ ys.get i.succ))
    (∀ j, BellantoniCook (F j)) ∧
      ∀ (v : tm.σ) (S : ∀ k, List (tm.Γ k)) (l : Option tm.Λ),
        G List.Vector.nil (stateVec E v S) = (E.eL l).val →
        ∀ j, F j List.Vector.nil (stateVec E v S) = cfgSlots E ⟨l, v, S⟩ j := by
  intro F
  refine ⟨fun j ↦ Fin.cases hG (fun j' ↦
      Fin.cases (BellantoniCook.projSafe 0) (fun i ↦ BellantoniCook.projSafe i.succ) j') j,
    fun v S l hGl j ↦ ?_⟩
  refine Fin.cases (by simpa [F, cfgSlots] using hGl) (fun j' ↦ ?_) j
  refine Fin.cases ?_ (fun i ↦ by simp [F, cfgSlots, stateVec_get_succ]) j'
  change (stateVec E v S).get 0 = (E.eS v).val
  exact stateVec_get_zero E v S

private lemma bc_compStateTab {tm : Turing.FinTM2} [∀ k, DecidableEq (tm.Γ k)]
    (E : MachineEnc tm) {F : Fin (E.r + 2) → List.Vector ℕ 0 → List.Vector ℕ (E.r + 1) → ℕ}
    (hF : ∀ j, BellantoniCook (F j)) {G : List.Vector ℕ 0 → List.Vector ℕ (E.r + 1) → ℕ}
    (hG : BellantoniCook G) :
    let ts : Fin (E.r + 1) → List.Vector ℕ 0 → List.Vector ℕ (E.r + 1) → ℕ :=
      Fin.cases G (fun i _ ys ↦ ys.get i.succ)
    (∀ j, BellantoniCook (fun xs ys ↦ F j List.Vector.nil (List.Vector.ofFn fun i ↦ ts i xs ys))) ∧
      ∀ (v : tm.σ) (S : ∀ k, List (tm.Γ k)) (v' : tm.σ),
        G List.Vector.nil (stateVec E v S) = (E.eS v').val →
        List.Vector.ofFn (fun i ↦ ts i List.Vector.nil (stateVec E v S)) = stateVec E v' S := by
  intro ts
  have hts : ∀ i, BellantoniCook (ts i) := fun i ↦
    Fin.cases hG (fun j ↦ BellantoniCook.projSafe j.succ) i
  refine ⟨fun j ↦ bc_compZero (hF j) hts, fun v S v' hGv ↦ ?_⟩
  ext i
  refine Fin.cases (by simpa [ts, stateVec_head] using hGv)
    (fun i' ↦ by simp [ts, stateVec_get_succ]) i

private lemma exists_bc_stepAux {tm : Turing.FinTM2} [∀ k, DecidableEq (tm.Γ k)]
    (E : MachineEnc tm) (q : Turing.TM2.Stmt tm.Γ tm.Λ tm.σ)
    (hq : ∀ k, stmtPushed tm k q ⊆ reachSym tm k) :
    let _ := tm.kDecidableEq
    ∃ F : Fin (E.r + 2) → List.Vector ℕ 0 → List.Vector ℕ (E.r + 1) → ℕ,
      (∀ j, BellantoniCook (F j)) ∧
      ∀ (v : tm.σ) (S : ∀ k, List (tm.Γ k)), AllInReach tm S →
        ∀ j, F j List.Vector.nil (stateVec E v S) =
          cfgSlots E (Turing.TM2.stepAux q v S) j := by
  let _ := tm.kDecidableEq
  induction q with
  | halt =>
    obtain ⟨hF, hFeq⟩ := bc_slotKeepRest E (BellantoniCook.constNat 0 (E.r + 1) (E.eL none).val)
    exact ⟨_, hF, fun v S _ j ↦ hFeq v S none rfl j⟩
  | goto l =>
    obtain ⟨Gl, hGl, hGl_eq⟩ := exists_bc_stateTab E (fun v ↦ (E.eL (some (l v))).val)
    obtain ⟨hF, hFeq⟩ := bc_slotKeepRest E hGl
    exact ⟨_, hF, fun v S _ j ↦ hFeq v S (some (l v)) (hGl_eq v S) j⟩
  | load f q ih =>
    obtain ⟨Fq, hFq, hFq_eq⟩ := ih hq
    obtain ⟨Gf, hGf, hGf_eq⟩ := exists_bc_stateTab E (fun v ↦ (E.eS (f v)).val)
    obtain ⟨hF, hvec_eq⟩ := bc_compStateTab E hFq hGf
    refine ⟨_, hF, fun v S hS j ↦ ?_⟩
    dsimp only
    rw [hvec_eq v S (f v) (hGf_eq v S), hFq_eq (f v) S hS j]
    rfl
  | branch c q₁ q₂ ih₁ ih₂ =>
    obtain ⟨F₁, hF₁, hF₁_eq⟩ := ih₁ (fun k ↦ Finset.subset_union_left.trans (hq k))
    obtain ⟨F₂, hF₂, hF₂_eq⟩ := ih₂ (fun k ↦ Finset.subset_union_right.trans (hq k))
    obtain ⟨Gc, hGc, hGc_eq⟩ := exists_bc_stateTab E (fun v ↦ if c v then 0 else 1)
    refine ⟨fun j xs ys ↦ if Gc xs ys = 0 then F₁ j xs ys else F₂ j xs ys,
      fun j ↦ BellantoniCook.iteZero hGc (hF₁ j) (hF₂ j), ?_⟩
    intro v S hS j
    dsimp only
    rw [hGc_eq v S]
    simp only [Turing.TM2.stepAux]
    cases hcv : c v
    · simp [hF₂_eq v S hS j]
    · simp [hF₁_eq v S hS j]
  | push k' g q ih =>
    have hq' : ∀ k, stmtPushed tm k q ⊆ reachSym tm k := fun k ↦
      Finset.subset_union_right.trans (hq k)
    obtain ⟨Fq, hFq, hFq_eq⟩ := ih hq'
    obtain ⟨Gg, hGg, hGg_eq⟩ := exists_bc_stateTab E (fun v ↦ encSym E k' (g v))
    let ts : Fin (E.r + 1) → List.Vector ℕ 0 → List.Vector ℕ (E.r + 1) → ℕ :=
      Fin.cases (fun _ ys ↦ ys.get 0) fun i xs ys ↦
        if i = E.eK k' then Gg xs ys % 2 ^ E.b + 2 ^ E.b * ys.get i.succ else ys.get i.succ
    have hts : ∀ i, BellantoniCook (ts i) := by
      intro i
      refine Fin.cases (BellantoniCook.projSafe 0) (fun i' ↦ ?_) i
      by_cases hi : i' = E.eK k'
      · simpa [ts, hi] using
          BellantoniCook.comp_mulTwoPowAdd E.b hGg (BellantoniCook.projSafe i'.succ)
      · simpa [ts, hi] using BellantoniCook.projSafe (m := 0) (n := E.r + 1) i'.succ
    refine ⟨fun j xs ys ↦ Fq j List.Vector.nil (List.Vector.ofFn fun i ↦ ts i xs ys),
      fun j ↦ bc_compZero (hFq j) hts, ?_⟩
    intro v S hS j
    have hS' : AllInReach tm (Function.update S k' (g v :: S k')) :=
      allInReach_update_cons tm hS (mem_reachSym_push tm hq v)
    have hvec : List.Vector.ofFn (fun i ↦ ts i List.Vector.nil (stateVec E v S)) =
        stateVec E v (Function.update S k' (g v :: S k')) := by
      ext i
      refine Fin.cases (by simp [ts, stateVec_head]) (fun i' ↦ ?_) i
      simp only [List.Vector.get_ofFn, ts, Fin.cases_succ, stateVec_get_succ]
      by_cases hi : i' = E.eK k'
      · subst hi
        simp only [↓reduceIte, hGg_eq v S, Nat.mod_eq_of_lt (encSym_lt E k' (g v))]
        rw [encStack_congr E S (E.eK.symm_apply_apply k'),
          encStack_congr E (Function.update S k' (g v :: S k')) (E.eK.symm_apply_apply k'),
          Function.update_self]
        rfl
      · have hne : E.eK.symm i' ≠ k' := fun h ↦ hi (by rw [← h, Equiv.apply_symm_apply])
        simp [hi, Function.update_of_ne hne]
    dsimp only
    rw [hvec, hFq_eq v (Function.update S k' (g v :: S k')) hS' j]
    rfl
  | peek k' f q ih =>
    obtain ⟨Fq, hFq, hFq_eq⟩ := ih hq
    obtain ⟨Gf, hGf, hGf_eq⟩ := exists_bc_peekTab E k' (fun v o ↦ (E.eS (f v o)).val)
    obtain ⟨hF, hvec_eq⟩ := bc_compStateTab E hFq hGf
    refine ⟨_, hF, fun v S hS j ↦ ?_⟩
    dsimp only
    rw [hvec_eq v S (f v (S k').head?) (hGf_eq v S hS), hFq_eq (f v (S k').head?) S hS j]
    rfl
  | pop k' f q ih =>
    obtain ⟨Fq, hFq, hFq_eq⟩ := ih hq
    obtain ⟨Gf, hGf, hGf_eq⟩ := exists_bc_peekTab E k' (fun v o ↦ (E.eS (f v o)).val)
    let ts : Fin (E.r + 1) → List.Vector ℕ 0 → List.Vector ℕ (E.r + 1) → ℕ :=
      Fin.cases Gf fun i _ ys ↦ if i = E.eK k' then ys.get i.succ / 2 ^ E.b else ys.get i.succ
    have hts : ∀ i, BellantoniCook (ts i) := by
      intro i
      refine Fin.cases hGf (fun i' ↦ ?_) i
      by_cases hi : i' = E.eK k'
      · simpa [ts, hi] using BellantoniCook.comp_divTwoPow E.b
          (BellantoniCook.projSafe (m := 0) (n := E.r + 1) i'.succ)
      · simpa [ts, hi] using BellantoniCook.projSafe (m := 0) (n := E.r + 1) i'.succ
    refine ⟨fun j xs ys ↦ Fq j List.Vector.nil (List.Vector.ofFn fun i ↦ ts i xs ys),
      fun j ↦ bc_compZero (hFq j) hts, ?_⟩
    intro v S hS j
    have hS' : AllInReach tm (Function.update S k' (S k').tail) :=
      allInReach_update_tail tm hS k'
    have hvec : List.Vector.ofFn (fun i ↦ ts i List.Vector.nil (stateVec E v S)) =
        stateVec E (f v (S k').head?) (Function.update S k' (S k').tail) := by
      ext i
      refine Fin.cases (by simpa [ts, stateVec_head] using hGf_eq v S hS) (fun i' ↦ ?_) i
      simp only [List.Vector.get_ofFn, ts, Fin.cases_succ, stateVec_get_succ]
      by_cases hi : i' = E.eK k'
      · subst hi
        simp only [↓reduceIte]
        rw [encStack_congr E S (E.eK.symm_apply_apply k'),
          encStack_congr E (Function.update S k' (S k').tail) (E.eK.symm_apply_apply k'),
          Function.update_self, encStack_div_eq_tail]
      · have hne : E.eK.symm i' ≠ k' := fun h ↦ hi (by rw [← h, Equiv.apply_symm_apply])
        simp [hi, Function.update_of_ne hne]
    dsimp only
    rw [hvec, hFq_eq (f v (S k').head?) (Function.update S k' (S k').tail) hS' j]
    rfl

private lemma exists_bc_stepSlots {tm : Turing.FinTM2} [∀ k, DecidableEq (tm.Γ k)]
    (E : MachineEnc tm) :
    ∃ stepSlots : Fin (E.r + 2) → List.Vector ℕ 0 → List.Vector ℕ (E.r + 2) → ℕ,
      (∀ j, BellantoniCook (stepSlots j)) ∧
      ∀ (c : tm.Cfg), AllInReach tm c.stk →
        ∀ j, stepSlots j List.Vector.nil (List.Vector.ofFn (cfgSlots E c)) =
          cfgSlots E (stepTotal tm c) j := by
  have hex : ∀ l : tm.Λ,
      ∃ F : Fin (E.r + 2) → List.Vector ℕ 0 → List.Vector ℕ (E.r + 1) → ℕ,
        (∀ j, BellantoniCook (F j)) ∧
        ∀ (v : tm.σ) (S : ∀ k, List (tm.Γ k)), AllInReach tm S →
          ∀ j, F j List.Vector.nil (stateVec E v S) =
            cfgSlots E (stepTotal tm ⟨some l, v, S⟩) j := by
    intro l
    obtain ⟨F, hF, hFeq⟩ := exists_bc_stepAux E (tm.m l) (stmtPushed_subset_reachSym tm l)
    exact ⟨F, hF, fun v S hS j ↦ by rw [stepTotal_of_l_some]; exact hFeq v S hS j⟩
  choose Fl hFl hFl_eq using hex
  let branch : Fin (E.r + 2) → Fin E.dL → List.Vector ℕ 0 → List.Vector ℕ (E.r + 2) → ℕ :=
    fun j idx _ ys ↦
      match E.eL.symm idx with
      | none => ys.get j
      | some l => Fl l j List.Vector.nil
          (List.Vector.ofFn fun i : Fin (E.r + 1) ↦ ys.get i.succ)
  have hbr : ∀ j idx, BellantoniCook (branch j idx) := by
    intro j idx
    dsimp only [branch]
    cases E.eL.symm idx with
    | none => exact BellantoniCook.projSafe j
    | some l => exact bc_compZero (hFl l j) (fun i ↦ BellantoniCook.projSafe i.succ)
  refine ⟨fun j xs ys ↦
      if h : ys.get 0 < E.dL then branch j ⟨ys.get 0, h⟩ xs ys else 0,
    fun j ↦ BellantoniCook.caseFin (BellantoniCook.projSafe 0) (hbr j)
      (BellantoniCook.constNat 0 (E.r + 2) 0), ?_⟩
  intro c hc j
  have h0 : (List.Vector.ofFn (cfgSlots E c)).get 0 = (E.eL c.l).val := by simp [cfgSlots]
  dsimp only
  simp only [h0, (E.eL c.l).isLt, ↓reduceDIte]
  have hsymm : E.eL.symm ⟨(E.eL c.l).val, (E.eL c.l).isLt⟩ = c.l := by
    rw [Fin.eta, Equiv.symm_apply_apply]
  dsimp only [branch]
  rw [hsymm]
  rcases c with ⟨_ | l, v, S⟩
  · simp only [List.Vector.get_ofFn]
    rfl
  · have htail : List.Vector.ofFn (fun i : Fin (E.r + 1) ↦
        (List.Vector.ofFn (cfgSlots E ⟨some l, v, S⟩)).get i.succ) = stateVec E v S := by
      ext i
      refine Fin.cases (by simp [cfgSlots, stateVec_head])
        (fun i' ↦ by simp [cfgSlots, stateVec_get_succ]) i
    rw [htail]
    exact hFl_eq l v S hc j

private lemma exists_bc_stepPacked {tm : Turing.FinTM2} [∀ k, DecidableEq (tm.Γ k)]
    (E : MachineEnc tm) :
    ∃ stepPacked : List.Vector ℕ 1 → List.Vector ℕ 1 → ℕ, BellantoniCook stepPacked ∧
      ∀ (w : ℕ) (c : tm.Cfg), AllInReach tm c.stk →
        (∀ i, cfgSlots E c i < 2 ^ w.size) →
        stepPacked (w ::ᵥ List.Vector.nil) (bcPackFin w (cfgSlots E c) ::ᵥ List.Vector.nil) =
          bcPackFin w (cfgSlots E (stepTotal tm c)) := by
  obtain ⟨stepSlots, hStep, hStep_eq⟩ := exists_bc_stepSlots E
  let unpacks : Fin (E.r + 2) → List.Vector ℕ 1 → List.Vector ℕ 1 → ℕ :=
    fun i xs ys ↦ bcUnpackFin (xs.get 0) i (ys.get 0)
  have hunp : ∀ i, BellantoniCook (unpacks i) := fun i ↦
    BellantoniCook.comp_bcUnpackFin i (BellantoniCook.projNormal 0) (BellantoniCook.projSafe 0)
  let nextSlot : Fin (E.r + 2) → List.Vector ℕ 1 → List.Vector ℕ 1 → ℕ :=
    fun j xs ys ↦ stepSlots j List.Vector.nil (List.Vector.ofFn fun i ↦ unpacks i xs ys)
  have hnext : ∀ j, BellantoniCook (nextSlot j) := fun j ↦ bc_compZero (hStep j) hunp
  refine ⟨fun xs ys ↦ bcPackFin (xs.get 0) (fun j ↦ nextSlot j xs ys),
    BellantoniCook.comp_bcPackFin (BellantoniCook.projNormal 0) hnext, ?_⟩
  intro w c hc hlt
  have hunpack_vec : List.Vector.ofFn (fun i ↦
      unpacks i (w ::ᵥ List.Vector.nil) (bcPackFin w (cfgSlots E c) ::ᵥ List.Vector.nil)) =
      List.Vector.ofFn (cfgSlots E c) := by
    ext i
    simp only [List.Vector.get_ofFn, unpacks, List.Vector.get_zero, List.Vector.head_cons]
    exact bcUnpackFin_bcPackFin hlt i
  simp only [List.Vector.get_zero, List.Vector.head_cons]
  congr 1
  funext j
  dsimp only [nextSlot]
  rw [hunpack_vec]
  exact hStep_eq c hc j

/-! ### Section 4: Input Encoding, Output Decoding, and Completeness -/

private lemma encodeBinaryNat_two_mul {k : ℕ} (hk : k ≠ 0) :
    encodeBinaryNat (2 * k) = false :: encodeBinaryNat k := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def, Nat.bit0_bits k hk]

private lemma encodeBinaryNat_two_mul_add_one (k : ℕ) :
    encodeBinaryNat (2 * k + 1) = true :: encodeBinaryNat k := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def, Nat.bit1_bits k]

private def prependBool {tm : Turing.FinTM2} [∀ k, DecidableEq (tm.Γ k)] (E : MachineEnc tm)
    (inEquiv : tm.Γ tm.k₀ ≃ Bool) (b : Bool) (rest : ℕ) : ℕ :=
  encSym E tm.k₀ (inEquiv.symm b) + 2 ^ E.b * rest

private def prependBools {tm : Turing.FinTM2} [∀ k, DecidableEq (tm.Γ k)] (E : MachineEnc tm)
    (inEquiv : tm.Γ tm.k₀ ≃ Bool) (L : List Bool) (rest : ℕ) : ℕ :=
  L.foldr (prependBool E inEquiv) rest

private lemma prependBools_append {tm : Turing.FinTM2} [∀ k, DecidableEq (tm.Γ k)]
    (E : MachineEnc tm) (inEquiv : tm.Γ tm.k₀ ≃ Bool) (L₁ L₂ : List Bool) (rest : ℕ) :
    prependBools E inEquiv (L₁ ++ L₂) rest =
      prependBools E inEquiv L₁ (prependBools E inEquiv L₂ rest) := by
  simp [prependBools]

private lemma prependBools_zero {tm : Turing.FinTM2} [∀ k, DecidableEq (tm.Γ k)]
    (E : MachineEnc tm) (inEquiv : tm.Γ tm.k₀ ≃ Bool) (L : List Bool) :
    prependBools E inEquiv L 0 = encStack E tm.k₀ (L.map inEquiv.symm) := by
  induction L with
  | nil => rfl
  | cons b L ih => simp [prependBools, prependBool, encStack, ← ih]

private lemma bc_comp_prependBool {tm : Turing.FinTM2} [∀ k, DecidableEq (tm.Γ k)]
    (E : MachineEnc tm) (inEquiv : tm.Γ tm.k₀ ≃ Bool) (b : Bool) {m n : ℕ}
    {f : List.Vector ℕ m → List.Vector ℕ n → ℕ} (hf : BellantoniCook f) :
    BellantoniCook (fun xs ys ↦ prependBool E inEquiv b (f xs ys)) := by
  refine (BellantoniCook.comp_mulTwoPowAdd E.b
    (BellantoniCook.constNat m n (encSym E tm.k₀ (inEquiv.symm b))) hf).of_eq fun xs ys ↦ ?_
  rw [Nat.mod_eq_of_lt (encSym_lt E tm.k₀ (inEquiv.symm b))]
  rfl

private lemma bc_encDelimOne {tm : Turing.FinTM2} [∀ k, DecidableEq (tm.Γ k)]
    (E : MachineEnc tm) (inEquiv : tm.Γ tm.k₀ ≃ Bool) :
    BellantoniCook (m := 1) (n := 1) (fun xs ys ↦
      prependBools E inEquiv
        ((encodeBinaryNat xs.head).flatMap (fun b ↦ [true, b]) ++ [false, false]) ys.head) := by
  let g : List.Vector ℕ 0 → List.Vector ℕ 1 → ℕ :=
    fun _ ys ↦ prependBool E inEquiv false (prependBool E inEquiv false (ys.get 0))
  let h₀ : List.Vector ℕ 1 → List.Vector ℕ 2 → ℕ :=
    fun _ ys ↦ prependBool E inEquiv true (prependBool E inEquiv false (ys.get 1))
  let h₁ : List.Vector ℕ 1 → List.Vector ℕ 2 → ℕ :=
    fun _ ys ↦ prependBool E inEquiv true (prependBool E inEquiv true (ys.get 1))
  have hg : BellantoniCook g :=
    bc_comp_prependBool E inEquiv false (bc_comp_prependBool E inEquiv false
      (BellantoniCook.projSafe 0))
  have hh₀ : BellantoniCook h₀ :=
    bc_comp_prependBool E inEquiv true (bc_comp_prependBool E inEquiv false
      (BellantoniCook.projSafe 1))
  have hh₁ : BellantoniCook h₁ :=
    bc_comp_prependBool E inEquiv true (bc_comp_prependBool E inEquiv true
      (BellantoniCook.projSafe 1))
  refine (BellantoniCook.srec hg hh₀ hh₁).of_eq fun xs ys ↦ ?_
  obtain ⟨x, rfl⟩ : ∃ x, xs = x ::ᵥ List.Vector.nil := by
    refine ⟨xs.head, ?_⟩
    have htail : xs.tail = List.Vector.nil := by ext i; exact i.elim0
    rw [← htail]; exact (List.Vector.cons_head_tail xs).symm
  simp only [List.Vector.head_cons]
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rcases eq_or_ne x 0 with rfl | hx
    · simp [g, prependBools, List.Vector.get_zero]
    · rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩
      · have hk : k ≠ 0 := by omega
        rw [safeRecOnNotation_two_mul _ _ _ hk, ih k (by omega)]
        simp only [h₀, encodeBinaryNat_two_mul hk, List.flatMap_cons,
          List.cons_append, List.nil_append, prependBools, List.foldr_cons]
        rw [show (1 : Fin 2) = Fin.last 1 from rfl, vecSnoc_get_last]
      · rw [safeRecOnNotation_two_mul_add_one, ih k (by omega)]
        simp only [h₁, encodeBinaryNat_two_mul_add_one, List.flatMap_cons,
          List.cons_append, List.nil_append, prependBools, List.foldr_cons]
        rw [show (1 : Fin 2) = Fin.last 1 from rfl, vecSnoc_get_last]

private lemma bc_prependEncodeBinaryNatVec {tm : Turing.FinTM2} [∀ k, DecidableEq (tm.Γ k)]
    (E : MachineEnc tm) (inEquiv : tm.Γ tm.k₀ ≃ Bool) :
    ∀ m : ℕ, BellantoniCook (m := m) (n := 1)
      (fun xs ys ↦ prependBools E inEquiv (encodeBinaryNatVec m xs) (ys.get 0))
  | 0 => (BellantoniCook.projSafe 0).of_eq fun xs ys ↦ by
    simp [encodeBinaryNatVec_def, prependBools]
  | m + 1 => by
    have ih := bc_prependEncodeBinaryNatVec E inEquiv m
    have hrest : BellantoniCook (m := m + 1) (n := 1)
        (fun xs ys ↦ prependBools E inEquiv (encodeBinaryNatVec m xs.tail) (ys.get 0)) :=
      ih.weakenNormal
    refine (BellantoniCook.comp (bc_encDelimOne E inEquiv)
      (gs := fun _ xs _ ↦ xs.get 0) (fun _ ↦ BellantoniCook.projNormal 0)
      (ts := fun _ (xs : List.Vector ℕ (m + 1)) ys ↦
        prependBools E inEquiv (encodeBinaryNatVec m xs.tail) (ys.get 0))
      (fun _ ↦ hrest)).of_eq fun xs ys ↦ ?_
    have hlist : xs.toList = xs.head :: xs.tail.toList := by
      cases xs using List.Vector.casesOn with
      | cons a v => rfl
    simp only [List.Vector.head_ofFn, List.Vector.get_zero, encodeBinaryNatVec_def, hlist,
      encodeBinaryNatList_cons, prependBools_append]

private lemma bc_encodeInputStack {tm : Turing.FinTM2} [∀ k, DecidableEq (tm.Γ k)]
    (E : MachineEnc tm) (inEquiv : tm.Γ tm.k₀ ≃ Bool) (m : ℕ) :
    BellantoniCook (m := m) (n := 0) (fun xs _ ↦
      encStack E tm.k₀ ((encodeBinaryNatVec m xs).map inEquiv.symm)) := by
  refine (BellantoniCook.comp (bc_prependEncodeBinaryNatVec E inEquiv m)
    (gs := fun i xs _ ↦ xs.get i) (fun i ↦ BellantoniCook.projNormal i)
    (ts := fun _ _ _ ↦ 0) (fun _ ↦ BellantoniCook.constZero m 0)).of_eq fun xs _ ↦ ?_
  have hxs : List.Vector.ofFn (fun i : Fin m ↦ xs.get i) = xs := by ext i; simp
  simp only [hxs, List.Vector.get_ofFn, prependBools_zero]

private lemma natOfBits_drop (L : List Bool) (j : ℕ) :
    natOfBits (L.drop j) = natOfBits L / 2 ^ j := by
  induction j generalizing L with
  | zero => simp
  | succ j ih =>
    cases L with
    | nil => simp
    | cons b bs =>
      rw [List.drop_succ_cons, ih bs, pow_succ', ← Nat.div_div_eq_div_mul, natOfBits_cons]
      cases b
      · simp
      · simp only [↓reduceIte]
        rw [show (1 + 2 * natOfBits bs) / 2 = natOfBits bs by omega]

private lemma natOfBits_mod_two (L : List Bool) :
    natOfBits L % 2 = match L with | [] => 0 | b :: _ => if b then 1 else 0 := by
  cases L with
  | nil => simp
  | cons b bs =>
    rw [natOfBits_cons]
    cases b <;> simp

private def isTrueCode {tm : Turing.FinTM2} [∀ k, DecidableEq (tm.Γ k)] (E : MachineEnc tm)
    (outEquiv : tm.Γ tm.k₁ ≃ Bool) (code : ℕ) : ℕ :=
  if outEquiv.symm true ∈ reachSym tm tm.k₁ then
    if code = encSym E tm.k₁ (outEquiv.symm true) then 1 else 0
  else 0

private lemma isTrueCode_zero {tm : Turing.FinTM2} [∀ k, DecidableEq (tm.Γ k)]
    (E : MachineEnc tm) (outEquiv : tm.Γ tm.k₁ ≃ Bool) :
    isTrueCode E outEquiv 0 = 0 := by
  unfold isTrueCode
  split_ifs with h1 h2
  · have hpos := encSym_pos E h1
    omega
  · rfl
  · rfl

private lemma isTrueCode_encSym {tm : Turing.FinTM2} [∀ k, DecidableEq (tm.Γ k)]
    (E : MachineEnc tm) (outEquiv : tm.Γ tm.k₁ ≃ Bool) (b : Bool)
    (hb : outEquiv.symm b ∈ reachSym tm tm.k₁) :
    isTrueCode E outEquiv (encSym E tm.k₁ (outEquiv.symm b)) = if b then 1 else 0 := by
  unfold isTrueCode
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with h1 h2
    · exfalso
      simp only [encSym, hb, h1, ↓reduceDIte, Nat.add_right_cancel_iff] at h2
      have hfin : E.eG tm.k₁ ⟨outEquiv.symm false, hb⟩ = E.eG tm.k₁ ⟨outEquiv.symm true, h1⟩ :=
        Fin.ext h2
      have hsub := (E.eG tm.k₁).injective hfin
      have heq : outEquiv.symm false = outEquiv.symm true := congrArg Subtype.val hsub
      exact Bool.false_ne_true (outEquiv.symm.injective heq)
    · rfl
    · rfl
  · simp [hb]

private lemma bc_comp_isTrueCode {tm : Turing.FinTM2} [∀ k, DecidableEq (tm.Γ k)]
    (E : MachineEnc tm) (outEquiv : tm.Γ tm.k₁ ≃ Bool) {m n : ℕ}
    {f : List.Vector ℕ m → List.Vector ℕ n → ℕ} (hf : BellantoniCook f) :
    BellantoniCook (fun xs ys ↦ isTrueCode E outEquiv (f xs ys)) := by
  unfold isTrueCode
  by_cases hT : outEquiv.symm true ∈ reachSym tm tm.k₁
  · simp only [hT, ↓reduceIte]
    exact (BellantoniCook.iteZero
      (BellantoniCook.eqConst (encSym E tm.k₁ (outEquiv.symm true)) hf)
      (BellantoniCook.constNat m n 1) (BellantoniCook.constNat m n 0)).of_eq fun xs ys ↦ by
        by_cases h : f xs ys = encSym E tm.k₁ (outEquiv.symm true) <;> simp [h]
  · simp only [hT, ↓reduceIte]
    exact BellantoniCook.constZero m n

private lemma exists_bc_decodeOutput {tm : Turing.FinTM2} [∀ k, DecidableEq (tm.Γ k)]
    (E : MachineEnc tm) (outEquiv : tm.Γ tm.k₁ ≃ Bool) :
    ∃ dec : List.Vector ℕ 1 → List.Vector ℕ 1 → ℕ, BellantoniCook dec ∧
      ∀ (w : ℕ) (L : List Bool),
        (∀ a ∈ L.map outEquiv.symm, a ∈ reachSym tm tm.k₁) →
        E.b * L.length ≤ w.size →
        dec (w ::ᵥ List.Vector.nil)
          (encStack E tm.k₁ (L.map outEquiv.symm) ::ᵥ List.Vector.nil) = natOfBits L := by
  -- Step 1: Construct the bit-reversal decoder in `BellantoniCook`.
  let decInit : List.Vector ℕ 1 → List.Vector ℕ 1 → ℕ :=
    fun xs ys ↦ bcPack2 (xs.get 0) (ys.get 0) 0
  have hInit : BellantoniCook decInit :=
    BellantoniCook.comp_bcPack2 (BellantoniCook.projNormal 0) (BellantoniCook.projSafe 0)
      (BellantoniCook.constZero 1 1)
  let sCur : List.Vector ℕ 1 → List.Vector ℕ 2 → ℕ :=
    fun xs ys ↦ bcFst (xs.get 0) (ys.get 1)
  let rCur : List.Vector ℕ 1 → List.Vector ℕ 2 → ℕ :=
    fun xs ys ↦ bcSnd (xs.get 0) (ys.get 1)
  have hsCur : BellantoniCook sCur :=
    BellantoniCook.comp_bcFst (BellantoniCook.projNormal 0) (BellantoniCook.projSafe 1)
  have hrCur : BellantoniCook rCur :=
    BellantoniCook.comp_bcSnd (BellantoniCook.projNormal 0) (BellantoniCook.projSafe 1)
  let bitCur : List.Vector ℕ 1 → List.Vector ℕ 2 → ℕ :=
    fun xs ys ↦ isTrueCode E outEquiv (sCur xs ys % 2 ^ E.b)
  have hbitCur : BellantoniCook bitCur :=
    bc_comp_isTrueCode E outEquiv (BellantoniCook.comp_modTwoPow E.b hsCur)
  let decStep : List.Vector ℕ 1 → List.Vector ℕ 2 → ℕ :=
    fun xs ys ↦ bcPack2 (xs.get 0) (sCur xs ys / 2 ^ E.b)
      (if bitCur xs ys = 0 then bcSucc false (rCur xs ys) else bcSucc true (rCur xs ys))
  have hStep : BellantoniCook decStep :=
    BellantoniCook.comp_bcPack2 (BellantoniCook.projNormal 0)
      (BellantoniCook.comp_divTwoPow E.b hsCur)
      (BellantoniCook.iteZero hbitCur
        (BellantoniCook.comp_bcSucc false hrCur) (BellantoniCook.comp_bcSucc true hrCur))
  let iterDec : List.Vector ℕ 2 → List.Vector ℕ 1 → ℕ :=
    fun xs ys ↦ (fun r ↦ decStep xs.tail (vecSnoc ys r))^[xs.head.size] (decInit xs.tail ys)
  have hIter : BellantoniCook iterDec := BellantoniCook.iterNormal hInit hStep
  let iterSame : List.Vector ℕ 1 → List.Vector ℕ 1 → ℕ :=
    fun xs ys ↦ iterDec (List.Vector.ofFn fun _ : Fin 2 ↦ xs.get 0)
      (List.Vector.ofFn fun _ : Fin 1 ↦ ys.get 0)
  have hIterSame : BellantoniCook iterSame :=
    BellantoniCook.comp hIter (fun _ ↦ BellantoniCook.projNormal 0)
      (fun _ ↦ BellantoniCook.projSafe 0)
  let revFn : List.Vector ℕ 1 → List.Vector ℕ 1 → ℕ :=
    fun xs ys ↦ bcSnd (xs.get 0) (iterSame xs ys)
  have hRev : BellantoniCook revFn :=
    BellantoniCook.comp_bcSnd (BellantoniCook.projNormal 0) hIterSame
  let dec : List.Vector ℕ 1 → List.Vector ℕ 1 → ℕ :=
    fun xs ys ↦ bcRevMerge (xs.get 0) (revFn xs ys) 0
  have hDec : BellantoniCook dec := by
    let ts : Fin 2 → List.Vector ℕ 1 → List.Vector ℕ 1 → ℕ
      | ⟨0, _⟩ => revFn
      | ⟨1, _⟩ => fun _ _ ↦ 0
    have hts : ∀ j, BellantoniCook (ts j) := by
      intro j; fin_cases j
      · exact hRev
      · exact BellantoniCook.constZero 1 1
    exact (BellantoniCook.comp BellantoniCook.bcRevMerge
      (gs := fun _ xs _ ↦ xs.get 0) (fun _ ↦ BellantoniCook.projNormal 0) hts).of_eq
      fun _ _ ↦ by simp [dec, ts]
  refine ⟨dec, hDec, ?_⟩
  intro w L hL hlen
  -- Step 2: Prove the loop invariant for `decStep` over the packed stack and reversed bits.
  have hdrop_lt : ∀ j : ℕ, encStack E tm.k₁ ((L.drop j).map outEquiv.symm) < 2 ^ w.size := by
    intro j
    have hdrop_len : E.b * ((L.drop j).map outEquiv.symm).length ≤ w.size := by
      rw [List.length_map, List.length_drop]
      exact (Nat.mul_le_mul_left E.b (Nat.sub_le _ _)).trans hlen
    exact (encStack_lt E tm.k₁ _).trans_le (Nat.pow_le_pow_right (by decide) hdrop_len)
  have hinv : ∀ j : ℕ,
      (fun r ↦ decStep (w ::ᵥ List.Vector.nil) (vecSnoc (encStack E tm.k₁ (L.map outEquiv.symm) ::ᵥ
        List.Vector.nil) r))^[j] (bcPack2 w (encStack E tm.k₁ (L.map outEquiv.symm)) 0) =
      bcPack2 w (encStack E tm.k₁ ((L.drop j).map outEquiv.symm)) (bitRev j (natOfBits L)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      have hs_lt := hdrop_lt j
      dsimp only [decStep, sCur, rCur, bitCur]
      simp only [List.Vector.get_zero, List.Vector.head_cons,
        show (1 : Fin 2) = Fin.last 1 from rfl, vecSnoc_get_last,
        bcFst_bcPack2 w _ _ hs_lt, bcSnd_bcPack2 w _ _ hs_lt, encStack_div_eq_tail,
        ← List.map_tail, List.tail_drop, bitRev_succ, ← natOfBits_drop]
      congr 1
      rcases hdj : L.drop j with _ | ⟨b, bs⟩
      · simp [encStack, isTrueCode_zero]
      · have hb_mem : outEquiv.symm b ∈ L.map outEquiv.symm :=
          List.mem_map_of_mem (List.mem_of_mem_drop (hdj ▸ List.mem_cons_self))
        have hb_reach : outEquiv.symm b ∈ reachSym tm tm.k₁ := hL _ hb_mem
        rw [List.map_cons, encStack_cons_mod, isTrueCode_encSym E outEquiv b hb_reach,
          natOfBits_mod_two]
        cases b <;> simp
  -- Step 3: Extract `bitRev w.size (natOfBits L)` and invert via `bcRevMerge`.
  have hrev_eq : revFn (w ::ᵥ List.Vector.nil)
      (encStack E tm.k₁ (L.map outEquiv.symm) ::ᵥ List.Vector.nil) =
      bitRev w.size (natOfBits L) := by
    have hof2 : List.Vector.ofFn (fun _ : Fin 2 ↦ (w ::ᵥ List.Vector.nil).get 0) =
        w ::ᵥ w ::ᵥ List.Vector.nil := by
      ext i; fin_cases i <;> rfl
    have hof1 : List.Vector.ofFn (fun _ : Fin 1 ↦
        (encStack E tm.k₁ (L.map outEquiv.symm) ::ᵥ List.Vector.nil).get 0) =
        encStack E tm.k₁ (L.map outEquiv.symm) ::ᵥ List.Vector.nil :=
      vec_ofFn_const_one _
    have htail : (w ::ᵥ w ::ᵥ List.Vector.nil).tail = w ::ᵥ List.Vector.nil := rfl
    have hinit_eq : decInit (w ::ᵥ List.Vector.nil)
        (encStack E tm.k₁ (L.map outEquiv.symm) ::ᵥ List.Vector.nil) =
        bcPack2 w (encStack E tm.k₁ (L.map outEquiv.symm)) 0 := rfl
    dsimp only [revFn, iterSame]
    rw [hof2, hof1]
    dsimp only [iterDec]
    rw [List.Vector.head_cons, htail, hinit_eq, hinv w.size]
    exact bcSnd_bcPack2 w _ _ (hdrop_lt w.size)
  dsimp only [dec]
  rw [List.Vector.get_zero, List.Vector.head_cons, hrev_eq, bcRevMerge_def, mul_zero, zero_add,
    bitRev_bitRev]
  have hL_le : L.length ≤ w.size :=
    (Nat.le_mul_of_pos_left L.length E.hb_pos).trans hlen
  have hlt_pow : natOfBits L < 2 ^ w.size :=
    (natOfBits_lt_two_pow L).trans_le (Nat.pow_le_pow_right (by decide) hL_le)
  exact Nat.mod_eq_of_lt hlt_pow

/-- Completeness of Bellantoni and Cook's safe-normal algebra: every multivariate polynomial-time
computable function `f : List.Vector ℕ m → ℕ` belongs to `Computability.BellantoniCook` with zero
safe arguments. -/
theorem FPTime.bellantoniCook {m : ℕ} {f : List.Vector ℕ m → ℕ} (hf : FPTime f) :
    BellantoniCook (fun xs (_ : List.Vector ℕ 0) ↦ f xs) := by
  -- Step 1: Choose a finite machine encoding and polynomial clocks for time and stack width.
  obtain ⟨M⟩ := computableInPolyTime_iff.mp (fpTime_iff.mp hf)
  let tm := M.tm
  let _ : ∀ k, DecidableEq (tm.Γ k) := fun k ↦ Classical.decEq (tm.Γ k)
  let _ := tm.kDecidableEq
  obtain ⟨E⟩ := exists_machineEnc tm
  let pIn : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C (2 * m)
  let pTime : Polynomial ℕ := M.time.comp pIn
  obtain ⟨C, hC, hC_ge⟩ := BellantoniCook.exists_bitLength_poly_clock m pTime
  obtain ⟨pC, hpC⟩ := hC.exists_poly_bitLength_bound
  let pW : Polynomial ℕ := Polynomial.C E.b * (pIn + pC * Polynomial.C tm.stepPushBound + 1)
  obtain ⟨W, hW, hW_ge⟩ := BellantoniCook.exists_bitLength_poly_clock m pW
  -- Step 2: Build the packed initial configuration, packed step, iteration, and decoder in B.
  have hInStk : BellantoniCook (m := m) (n := 0) (fun xs _ ↦
      encStack E tm.k₀ ((encodeBinaryNatVec m xs).map M.inputAlphabet.symm)) :=
    bc_encodeInputStack E M.inputAlphabet m
  let initSlot : Fin (E.r + 2) → List.Vector ℕ m → List.Vector ℕ 0 → ℕ :=
    Fin.cases (fun _ _ ↦ (E.eL (some tm.main)).val)
      (Fin.cases (fun _ _ ↦ (E.eS tm.initialState).val) fun i xs _ ↦
        if E.eK.symm i = tm.k₀ then
          encStack E tm.k₀ ((encodeBinaryNatVec m xs).map M.inputAlphabet.symm)
        else 0)
  have hInitSlot : ∀ j, BellantoniCook (initSlot j) := by
    intro j
    refine Fin.cases (BellantoniCook.constNat m 0 (E.eL (some tm.main)).val) ?_ j
    intro j'
    refine Fin.cases (BellantoniCook.constNat m 0 (E.eS tm.initialState).val) (fun i ↦ ?_) j'
    by_cases hi : E.eK.symm i = tm.k₀
    · simpa [initSlot, hi] using hInStk
    · simpa [initSlot, hi] using BellantoniCook.constZero m 0
  let initPacked : List.Vector ℕ m → List.Vector ℕ 0 → ℕ :=
    fun xs ys ↦ bcPackFin (W xs List.Vector.nil) (fun j ↦ initSlot j xs ys)
  have hInitPacked : BellantoniCook initPacked :=
    BellantoniCook.comp_bcPackFin hW hInitSlot
  obtain ⟨stepPacked, hStepPacked, hStepPacked_eq⟩ := exists_bc_stepPacked E
  let simStep : List.Vector ℕ 1 → List.Vector ℕ 2 → ℕ :=
    fun xs ys ↦ stepPacked (List.Vector.ofFn fun _ : Fin 1 ↦ xs.get 0)
      (List.Vector.ofFn fun _ : Fin 1 ↦ ys.get 1)
  have hSimStep : BellantoniCook simStep :=
    BellantoniCook.comp hStepPacked (fun _ ↦ BellantoniCook.projNormal 0)
      (fun _ ↦ BellantoniCook.projSafe 1)
  let simIter : List.Vector ℕ 2 → List.Vector ℕ 1 → ℕ :=
    fun xs ys ↦ (fun r ↦ simStep xs.tail (vecSnoc ys r))^[xs.head.size] (ys.get 0)
  have hSimIter : BellantoniCook simIter :=
    BellantoniCook.iterNormal (BellantoniCook.projSafe 0) hSimStep
  let gsSim : Fin 2 → List.Vector ℕ m → List.Vector ℕ 0 → ℕ
    | ⟨0, _⟩ => C
    | ⟨1, _⟩ => W
  have hgsSim : ∀ i, BellantoniCook (gsSim i) := by
    intro i; fin_cases i
    · exact hC
    · exact hW
  let finalPacked : List.Vector ℕ m → List.Vector ℕ 0 → ℕ :=
    fun xs ys ↦ simIter (List.Vector.ofFn fun i ↦ gsSim i xs List.Vector.nil)
      (List.Vector.ofFn fun _ : Fin 1 ↦ initPacked xs ys)
  have hFinalPacked : BellantoniCook finalPacked :=
    BellantoniCook.comp hSimIter hgsSim (fun _ ↦ hInitPacked)
  let outCode : List.Vector ℕ m → List.Vector ℕ 0 → ℕ :=
    fun xs ys ↦ bcUnpackFin (W xs List.Vector.nil) (E.eK tm.k₁).succ.succ (finalPacked xs ys)
  have hOutCode : BellantoniCook outCode :=
    BellantoniCook.comp_bcUnpackFin (E.eK tm.k₁).succ.succ hW hFinalPacked
  obtain ⟨dec, hDec, hDec_eq⟩ := exists_bc_decodeOutput E M.outputAlphabet
  let result : List.Vector ℕ m → List.Vector ℕ 0 → ℕ :=
    fun xs ys ↦ dec (List.Vector.ofFn fun _ : Fin 1 ↦ W xs List.Vector.nil)
      (List.Vector.ofFn fun _ : Fin 1 ↦ outCode xs ys)
  have hResult : BellantoniCook result :=
    BellantoniCook.comp hDec (fun _ ↦ hW) (fun _ ↦ hOutCode)
  refine hResult.of_eq fun xs ys ↦ ?_
  have hys : ys = List.Vector.nil := by ext i; exact i.elim0
  subst hys
  -- Step 3: Establish time and field-width bounds for all `t ≤ c.size` steps.
  set L_in := encodeBinaryNatVec m xs
  set c₀ := Turing.initList tm (L_in.map M.inputAlphabet.symm)
  set w := W xs List.Vector.nil
  set c := C xs List.Vector.nil
  have hLin_len : pIn.eval (vecBitLengthSum xs) = L_in.length := by
    simp [pIn, L_in, length_encodeBinaryNatVec]
  have hC_bound : M.time.eval L_in.length ≤ c.size := by
    have h := hC_ge xs
    simp only [pTime, Polynomial.eval_comp, hLin_len] at h
    exact h
  have hC_upper : c.size ≤ pC.eval (vecBitLengthSum xs) := by
    simpa [c] using hpC xs List.Vector.nil
  have hW_bound : E.b * (L_in.length + c.size * tm.stepPushBound + 1) ≤ w.size := by
    have h := hW_ge xs
    simp only [pW, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_one, hLin_len] at h
    have hstep : c.size * tm.stepPushBound ≤ pC.eval (vecBitLengthSum xs) * tm.stepPushBound :=
      Nat.mul_le_mul_right _ hC_upper
    exact (Nat.mul_le_mul_left E.b (by omega)).trans h
  have hEb_le_w : E.b ≤ w.size := by
    have : E.b * 1 ≤ E.b * (L_in.length + c.size * tm.stepPushBound + 1) :=
      Nat.mul_le_mul_left E.b (by omega)
    omega
  have hc₀_reach : AllInReach tm c₀.stk := allInReach_initList tm _
  have hc₀_stk_len : ∀ k : tm.K, (c₀.stk k).length ≤ L_in.length := by
    intro k
    simp only [c₀, Turing.initList]
    split_ifs with hk
    · subst hk; simp
    · simp
  have hslots_lt : ∀ t ≤ c.size, ∀ j : Fin (E.r + 2),
      cfgSlots E ((stepTotal tm)^[t] c₀) j < 2 ^ w.size := by
    intro t ht j
    refine Fin.cases ?_ ?_ j
    · exact ((E.eL _).isLt.trans E.hdL).trans_le (Nat.pow_le_pow_right (by decide) hEb_le_w)
    · intro j'
      refine Fin.cases ?_ ?_ j'
      · exact ((E.eS _).isLt.trans E.hdS).trans_le (Nat.pow_le_pow_right (by decide) hEb_le_w)
      · intro i
        have hlen_t := length_iterate_stepTotal_stk_le tm t c₀ (E.eK.symm i)
        have hlen_le : (((stepTotal tm)^[t] c₀).stk (E.eK.symm i)).length ≤
            L_in.length + c.size * tm.stepPushBound := by
          have h0 := hc₀_stk_len (E.eK.symm i)
          have ht' : t * tm.stepPushBound ≤ c.size * tm.stepPushBound :=
            Nat.mul_le_mul_right _ ht
          omega
        have hmul : E.b * (((stepTotal tm)^[t] c₀).stk (E.eK.symm i)).length ≤ w.size :=
          (Nat.mul_le_mul_left E.b (by omega)).trans hW_bound
        exact (encStack_lt E _ _).trans_le (Nat.pow_le_pow_right (by decide) hmul)
  -- Step 4: Verify the packed simulation invariant through `c.size` steps to halting.
  have hinit_eq : initPacked xs List.Vector.nil = bcPackFin w (cfgSlots E c₀) := by
    dsimp only [initPacked]
    congr 1
    funext j
    refine Fin.cases rfl ?_ j
    intro j'
    refine Fin.cases rfl ?_ j'
    intro i
    simp only [initSlot, Fin.cases_succ, cfgSlots, c₀, Turing.initList]
    split_ifs with h1
    · generalize E.eK.symm i = k at h1 ⊢
      subst h1; rfl
    · rfl
  have hsim_inv : ∀ t ≤ c.size,
      (fun r ↦ simStep (w ::ᵥ List.Vector.nil)
        (vecSnoc (initPacked xs List.Vector.nil ::ᵥ List.Vector.nil) r))^[t]
        (initPacked xs List.Vector.nil) =
      bcPackFin w (cfgSlots E ((stepTotal tm)^[t] c₀)) := by
    intro t ht
    induction t with
    | zero => simpa using hinit_eq
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le ht)]
      have hofw : List.Vector.ofFn (fun _ : Fin 1 ↦ (w ::ᵥ List.Vector.nil).get 0) =
          w ::ᵥ List.Vector.nil := vec_ofFn_const_one _
      have hofr : List.Vector.ofFn (fun _ : Fin 1 ↦
          (vecSnoc (initPacked xs List.Vector.nil ::ᵥ List.Vector.nil)
            (bcPackFin w (cfgSlots E ((stepTotal tm)^[t] c₀)))).get 1) =
          bcPackFin w (cfgSlots E ((stepTotal tm)^[t] c₀)) ::ᵥ List.Vector.nil := by
        rw [vec_ofFn_const_one, show (1 : Fin 2) = Fin.last 1 from rfl, vecSnoc_get_last]
      dsimp only [simStep]
      rw [hofw, hofr, hStepPacked_eq w ((stepTotal tm)^[t] c₀)
        (allInReach_iterate_stepTotal tm hc₀_reach t) (hslots_lt t (Nat.le_of_succ_le ht)),
        Function.iterate_succ_apply']
  have hfinal_eq : finalPacked xs List.Vector.nil =
      bcPackFin w (cfgSlots E ((stepTotal tm)^[c.size] c₀)) := by
    have hgs_eq : List.Vector.ofFn (fun i ↦ gsSim i xs List.Vector.nil) =
        c ::ᵥ w ::ᵥ List.Vector.nil := by
      ext i; fin_cases i <;> rfl
    have hys_eq : List.Vector.ofFn (fun _ : Fin 1 ↦ initPacked xs List.Vector.nil) =
        initPacked xs List.Vector.nil ::ᵥ List.Vector.nil := vec_ofFn_const_one _
    dsimp only [finalPacked]
    rw [hgs_eq, hys_eq]
    exact hsim_inv c.size le_rfl
  -- Step 5: Unpack and decode the halting output stack to recover `f xs`.
  have hout_eval := M.outputsFun xs
  have hhalt : (stepTotal tm)^[c.size] c₀ =
      Turing.haltList tm ((encodeBinaryNat (f xs)).map M.outputAlphabet.symm) :=
    iterate_stepTotal_ge_of_evals tm hout_eval.evals_in_steps rfl
      (hout_eval.steps_le_m.trans hC_bound)
  have hhalt_stk :
      ((Turing.haltList tm ((encodeBinaryNat (f xs)).map M.outputAlphabet.symm)).stk tm.k₁) =
        (encodeBinaryNat (f xs)).map M.outputAlphabet.symm := by
    simp [Turing.haltList]
  have houtCode_eq : outCode xs List.Vector.nil =
      encStack E tm.k₁ ((encodeBinaryNat (f xs)).map M.outputAlphabet.symm) := by
    dsimp only [outCode]
    rw [hfinal_eq, bcUnpackFin_bcPackFin (hslots_lt c.size le_rfl), hhalt]
    change encStack E (E.eK.symm (E.eK tm.k₁))
      ((Turing.haltList tm ((encodeBinaryNat (f xs)).map M.outputAlphabet.symm)).stk
        (E.eK.symm (E.eK tm.k₁))) = _
    have hcongr : ∀ k', k' = tm.k₁ →
        encStack E k' ((Turing.haltList tm
          ((encodeBinaryNat (f xs)).map M.outputAlphabet.symm)).stk k') =
        encStack E tm.k₁ ((Turing.haltList tm
          ((encodeBinaryNat (f xs)).map M.outputAlphabet.symm)).stk tm.k₁) := by
      rintro _ rfl; rfl
    rw [hcongr _ (E.eK.symm_apply_apply tm.k₁), hhalt_stk]
  have hout_reach : ∀ a ∈ (encodeBinaryNat (f xs)).map M.outputAlphabet.symm,
      a ∈ reachSym tm tm.k₁ := by
    intro a ha
    have hreach := allInReach_iterate_stepTotal tm hc₀_reach c.size tm.k₁ a
    rw [hhalt, hhalt_stk] at hreach
    exact hreach ha
  have hout_len : E.b * (encodeBinaryNat (f xs)).length ≤ w.size := by
    have hlen_t := length_iterate_stepTotal_stk_le tm c.size c₀ tm.k₁
    rw [hhalt, hhalt_stk, List.length_map] at hlen_t
    have h0 := hc₀_stk_len tm.k₁
    exact (Nat.mul_le_mul_left E.b (by omega)).trans hW_bound
  have hofw : List.Vector.ofFn (fun _ : Fin 1 ↦ W xs List.Vector.nil) =
      w ::ᵥ List.Vector.nil := vec_ofFn_const_one _
  have hofo : List.Vector.ofFn (fun _ : Fin 1 ↦ outCode xs List.Vector.nil) =
      encStack E tm.k₁ ((encodeBinaryNat (f xs)).map M.outputAlphabet.symm) ::ᵥ
        List.Vector.nil := by
    rw [vec_ofFn_const_one, houtCode_eq]
  dsimp only [result]
  rw [hofw, hofo, hDec_eq w (encodeBinaryNat (f xs)) hout_reach hout_len,
    natOfBits_encodeBinaryNat]

/-- Bellantoni–Cook theorem: a multivariate function `f : List.Vector ℕ m → ℕ` is computable in
deterministic polynomial time (`Computability.FPTime`) if and only if its zero-safe-argument form
belongs to `Computability.BellantoniCook`. -/
theorem bellantoniCook_iff_fpTime {m : ℕ} (f : List.Vector ℕ m → ℕ) :
    BellantoniCook (fun xs (_ : List.Vector ℕ 0) ↦ f xs) ↔ FPTime f :=
  ⟨fun h ↦ h.fpTime, fun h ↦ h.bellantoniCook⟩

/-! ### Section 5: Corollaries -/

/-- Exponential growth `x ↦ 2 ^ x` is not computable in deterministic polynomial time. -/
theorem not_fpTime_two_pow : ¬ FPTime (fun xs : List.Vector ℕ 1 ↦ 2 ^ xs.head) :=
  fun hf ↦ not_bellantoniCook_two_pow ((bellantoniCook_iff_fpTime _).mpr hf)

/-- Every constant function on `List.Vector ℕ m` belongs to `Computability.FPTime`. -/
theorem fpTime_const {m : ℕ} (c : ℕ) : FPTime (fun _ : List.Vector ℕ m ↦ c) :=
  (bellantoniCook_iff_fpTime _).mp (BellantoniCook.constNat m 0 c)

/-- Every coordinate projection on `List.Vector ℕ m` belongs to `Computability.FPTime`. -/
theorem fpTime_proj {m : ℕ} (j : Fin m) : FPTime (fun xs : List.Vector ℕ m ↦ xs.get j) :=
  (bellantoniCook_iff_fpTime _).mp (BellantoniCook.projNormal j)

end Computability
