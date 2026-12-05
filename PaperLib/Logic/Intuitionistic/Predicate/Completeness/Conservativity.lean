/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.Intuitionistic.Predicate.Hilbert

import TauCeti.ModelTheory.Term.Substitution

/-!
# Bound-Variable Permutation, Abstraction Generalization, and Variable Conservativity for `∀INT`

Establishes simultaneous bound-variable substitution admissibility
(`provable_substBound_of_provable`), bound-variable permutation invariance (`provable_permBound`),
vacuous-slot elimination (`provable_of_liftAt_one_zero`), depth-`m` abstraction generalization
(`provable_abstractVar_all`), variable retraction along any injection (`provable_of_relabel_inj`),
and arbitrary-type variable conservativity (`provable_of_relabel_inl`) for
`IntBoundedFormula.Provable` over any language `L : FirstOrder.Language.{u, v}` under standard
Lean axioms.

## Main definitions
- `PaperLib.IntuitionisticPredicate.extendPerm`, `PaperLib.IntuitionisticPredicate.permBound`

## Main results
- `PaperLib.IntuitionisticPredicate.provable_substBound_of_provable`, `provable_permBound`
- `PaperLib.IntuitionisticPredicate.provable_of_liftAt_one_zero`, `provable_abstractVar_all`
- `PaperLib.IntuitionisticPredicate.provable_of_relabel_inj`, `provable_of_relabel_inl`

## References
- A. S. Troelstra and D. van Dalen, *Constructivism in Mathematics*, Vol. I–II, 1988,
  doi:10.1016/s0049-237x(09)x7019-9.
- R. H. Thomason, "On the strong semantical completeness of the intuitionistic predicate calculus",
  *Journal of Symbolic Logic* 33(1), 1968, 1–7, doi:10.2307/2270047.
- D. M. Gabbay, V. Shehtman, and D. Skvortsov, *Quantification in Nonclassical Logic*, Vol. 1, 2009.

## Tags
intuitionistic predicate logic, Hilbert calculus, bound substitution, abstraction generalization,
variable conservativity
-/

public section

universe u u' v v'

namespace PaperLib

namespace IntuitionisticPredicate

open FirstOrder FirstOrder.Language
open FirstOrder.Language.IntBoundedFormula

section BoundPermAndConservativity

variable {L : Language.{u, v}}

/-! ### 1. Simultaneous Bound Substitution, Permutation Invariance, and Vacuous Elimination -/

/-- Extends a permutation `π : Equiv.Perm (Fin n)` to `Equiv.Perm (Fin (n + 1))` by fixing
`Fin.last n` and acting by `π` on `Fin.castSucc`. -/
@[expose] def extendPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) (fun i ↦ (π i).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun i ↦ (π.symm i).castSucc)
  left_inv i := Fin.lastCases (by simp) (fun _ ↦ by simp) i
  right_inv i := Fin.lastCases (by simp) (fun _ ↦ by simp) i

@[simp, grind =] theorem extendPerm_castSucc {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    extendPerm π i.castSucc = (π i).castSucc := by simp [extendPerm]
@[simp, grind =] theorem extendPerm_last {n : ℕ} (π : Equiv.Perm (Fin n)) :
    extendPerm π (Fin.last n) = Fin.last n := by simp [extendPerm]
@[simp, grind =] theorem extendPerm_one {n : ℕ} : extendPerm (1 : Equiv.Perm (Fin n)) = 1 := by
  ext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp) i
@[simp, grind =] theorem extendPerm_mul {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) :
    extendPerm (π₂ * π₁) = extendPerm π₂ * extendPerm π₁ := by
  ext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp) i

/-- Permutes bound-variable indices of `φ : L.IntBoundedFormula α n` along
`π : Equiv.Perm (Fin n)`. -/
@[expose] def permBound {α : Type u'} :
    ∀ {n : ℕ}, Equiv.Perm (Fin n) → L.IntBoundedFormula α n → L.IntBoundedFormula α n
  | _, _, .falsum => .falsum
  | _, π, .rel R ts => .rel R (fun i ↦ (ts i).relabel (Sum.map id π))
  | _, π, .and φ ψ => (permBound π φ).and (permBound π ψ)
  | _, π, .or φ ψ => (permBound π φ).or (permBound π ψ)
  | _, π, .imp φ ψ => (permBound π φ).imp (permBound π ψ)
  | _, π, .all φ => (permBound (extendPerm π) φ).all
  | _, π, .ex φ => (permBound (extendPerm π) φ).ex

section PermBoundSimp
variable {α : Type u'} {n : ℕ} (π : Equiv.Perm (Fin n)) (φ ψ : L.IntBoundedFormula α n)
@[simp, grind =] theorem permBound_falsum :
    permBound π (.falsum : L.IntBoundedFormula α n) = .falsum := rfl
@[simp, grind =] theorem permBound_rel {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    permBound π (.rel R ts) = .rel R (fun i ↦ (ts i).relabel (Sum.map id π)) := rfl
@[simp, grind =] theorem permBound_and :
    permBound π (φ.and ψ) = (permBound π φ).and (permBound π ψ) := rfl
@[simp, grind =] theorem permBound_or :
    permBound π (φ.or ψ) = (permBound π φ).or (permBound π ψ) := rfl
@[simp, grind =] theorem permBound_imp :
    permBound π (φ.imp ψ) = (permBound π φ).imp (permBound π ψ) := rfl
@[simp, grind =] theorem permBound_all (θ : L.IntBoundedFormula α (n + 1)) :
    permBound π θ.all = (permBound (extendPerm π) θ).all := rfl
@[simp, grind =] theorem permBound_ex (θ : L.IntBoundedFormula α (n + 1)) :
    permBound π θ.ex = (permBound (extendPerm π) θ).ex := rfl
@[simp, grind =] theorem permBound_top : permBound π (.top : L.IntBoundedFormula α n) = .top := rfl
@[simp, grind =] theorem permBound_neg : permBound π φ.neg = (permBound π φ).neg := rfl
end PermBoundSimp

section LocalAPI
private lemma substBoundVar_inr' {α : Type*} {m n : ℕ}
    (ρ : Fin n → L.Term (α ⊕ Fin m)) (i : Fin n) : substBoundVar ρ (.inr i) = ρ i := rfl
private lemma termSubstBound_def' {α : Type*} {m n : ℕ} (ρ : Fin n → L.Term (α ⊕ Fin m))
    (t : L.Term (α ⊕ Fin n)) : t.substBound ρ = t.subst (substBoundVar ρ) := rfl
private lemma substIdxVar_inl' {α : Type*} {k n : ℕ} (hk : k ≤ n) (u : L.Term (α ⊕ Fin k))
    (a : α) : substIdxVar hk u (.inl a) = Term.var (.inl a) := rfl
private lemma substIdxVar_inr' {α : Type*} {k n : ℕ} (hk : k ≤ n) (u : L.Term (α ⊕ Fin k))
    (i : Fin (n + 1)) : substIdxVar hk u (.inr i) =
      if _ : i.val < k then Term.var (.inr ⟨i.val, by omega⟩)
      else if _ : i.val = k then u.relabel (Sum.map id (Fin.castLE hk))
      else Term.var (.inr ⟨i.val - 1, by omega⟩) := rfl
section AbstractIdxAPI
variable {α : Type*} [DecidableEq α] {k n : ℕ} (hk : k ≤ n) (x : α)
private lemma abstractIdxVar_inl' (a : α) :
    abstractIdxVar hk x (.inl a) = if a = x then .inr ⟨k, Nat.lt_succ_of_le hk⟩ else .inl a := rfl
private lemma abstractIdxVar_inr' (i : Fin n) : abstractIdxVar hk x (.inr i) =
    if hlt : i.val < k then .inr ⟨i.val, Nat.lt_succ_of_lt (lt_of_lt_of_le hlt hk)⟩
    else .inr i.succ := rfl
private lemma abstractIdx_falsum' : (falsum : L.IntBoundedFormula α n).abstractIdx hk x = falsum :=
  rfl
private lemma abstractIdx_rel' {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (rel R ts).abstractIdx hk x = rel R fun i ↦ (ts i).relabel (abstractIdxVar hk x) := rfl
private lemma abstractIdx_and' (φ ψ : L.IntBoundedFormula α n) :
    (φ.and ψ).abstractIdx hk x = (φ.abstractIdx hk x).and (ψ.abstractIdx hk x) := rfl
private lemma abstractIdx_or' (φ ψ : L.IntBoundedFormula α n) :
    (φ.or ψ).abstractIdx hk x = (φ.abstractIdx hk x).or (ψ.abstractIdx hk x) := rfl
private lemma abstractIdx_imp' (φ ψ : L.IntBoundedFormula α n) :
    (φ.imp ψ).abstractIdx hk x = (φ.abstractIdx hk x).imp (ψ.abstractIdx hk x) := rfl
private lemma abstractIdx_all' (φ : L.IntBoundedFormula α (n + 1)) :
    φ.all.abstractIdx hk x = (φ.abstractIdx (hk.trans (Nat.le_succ _)) x).all := rfl
private lemma abstractIdx_ex' (φ : L.IntBoundedFormula α (n + 1)) :
    φ.ex.abstractIdx hk x = (φ.abstractIdx (hk.trans (Nat.le_succ _)) x).ex := rfl
end AbstractIdxAPI
end LocalAPI

private def allsDrop {α : Type u'} :
    ∀ (m : ℕ) {n : ℕ}, L.IntBoundedFormula α (n + m) → L.IntBoundedFormula α n
  | 0, _, φ => φ
  | m + 1, _, φ => allsDrop m φ.all

private lemma allsDrop_all {α : Type u'} :
    ∀ (m : ℕ) {n : ℕ} (φ : L.IntBoundedFormula α (n + m + 1)),
      allsDrop m φ.all = (allsDrop m (φ.castLE (by omega))).all
  | 0, _, φ => by simp [allsDrop]
  | m + 1, _, φ => by
    change allsDrop m φ.all.all = (allsDrop m (φ.castLE (by omega)).all).all
    rw [← castLE_all]; exact allsDrop_all m φ.all

private lemma allsDrop_substLast {α : Type u'} :
    ∀ (m : ℕ) {n : ℕ} (φ : L.IntBoundedFormula α ((n + 1) + m)) (u : L.Term (α ⊕ Fin n)),
      (allsDrop m φ).substLast u =
        allsDrop m ((φ.castLE (by omega)).substIdx (Nat.le_add_right n m) u)
  | 0, _, φ, u => by simp [allsDrop, substLast_def]
  | m + 1, n, φ, u => by
    change (allsDrop m φ.all).substLast u =
      allsDrop m (((φ.castLE (by omega)).substIdx (Nat.le_add_right n (m + 1)) u).all)
    rw [allsDrop_substLast m φ.all u, castLE_all, ← substIdx_all]

private lemma allsDrop_liftAt {α : Type u'} :
    ∀ (m : ℕ) {n k : ℕ} (_hkn : k ≤ n) (φ : L.IntBoundedFormula α (n + m)),
      (allsDrop m φ).liftAt 1 k = allsDrop m ((φ.liftAt 1 k).castLE (by omega))
  | 0, _, _, _, φ => by simp [allsDrop]
  | m + 1, _, k, hkn, φ => by
    change (allsDrop m φ.all).liftAt 1 k = allsDrop m (((φ.liftAt 1 k).castLE (by omega)).all)
    rw [allsDrop_liftAt m hkn φ.all, liftAt_one_all]; simp [castLE_all]

private lemma allsDrop_castLE_zero {α : Type u'} : ∀ {m : ℕ} (φ : L.IntBoundedFormula α m),
    allsDrop m (φ.castLE (Nat.zero_add m).symm.le) = φ.alls
  | 0, _ => by simp [allsDrop]
  | m + 1, φ => by
    change allsDrop m ((φ.castLE (Nat.zero_add (m + 1)).symm.le).all) = φ.all.alls
    rw [← castLE_all]; exact allsDrop_castLE_zero φ.all

private lemma snoc_var_add {α : Type u'} (k n : ℕ) :
    Fin.snoc (fun i : Fin n ↦
        ((Term.var (.inr ⟨k + i.val, by omega⟩) : L.Term (α ⊕ Fin (k + n))).relabel
          (Sum.map id Fin.castSucc))) (Term.var (.inr (Fin.last (k + n)))) =
      fun i : Fin (n + 1) ↦ Term.var (.inr ⟨k + i.val, by omega⟩) := by
  funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.ext_iff]

private lemma liftAt_substBound_add {α : Type u'} : ∀ {m : ℕ} (k : ℕ) (φ : L.IntBoundedFormula α m),
    (((φ.substBound (fun i : Fin m ↦
        (Term.var (.inr ⟨k + i.val, by omega⟩) : L.Term (α ⊕ Fin (k + m))))).liftAt 1 k).castLE
        (by omega) : L.IntBoundedFormula α ((k + 1) + m)) =
      φ.substBound (fun i ↦ Term.var (.inr ⟨(k + 1) + i.val, by omega⟩))
  | _, _, .falsum => rfl
  | m, k, .rel R ts => by
    simp only [substBound_rel, liftAt_rel, castLE_rel, Function.comp_def, Term.liftAt,
      Term.relabel_relabel]
    congr 1; funext i; simp only [termSubstBound_def']; induction ts i with
    | var z =>
      rcases z with a | j
      · rfl
      · have hlt : ¬ (k + j.val < k) := by omega
        simp [Term.subst, substBoundVar_inr', Term.relabel, Sum.map_inr, hlt, Fin.ext_iff]; omega
    | func f us ih => simp only [Term.subst, Term.relabel]; congr 1; funext j; exact ih j
  | _, k, .and φ₁ φ₂ => by
    simp only [substBound_and, liftAt_and, castLE_and, liftAt_substBound_add k φ₁,
      liftAt_substBound_add k φ₂]
  | _, k, .or φ₁ φ₂ => by
    simp only [substBound_or, liftAt_or, castLE_or, liftAt_substBound_add k φ₁,
      liftAt_substBound_add k φ₂]
  | _, k, .imp φ₁ φ₂ => by
    simp only [substBound_imp, liftAt_imp, castLE_imp, liftAt_substBound_add k φ₁,
      liftAt_substBound_add k φ₂]
  | m, k, .all φ => by
    simp only [substBound_all, liftAt_one_all, castLE_all]; congr 1
    rw [snoc_var_add (L := L) k m, snoc_var_add (L := L) (k + 1) m]
    simpa [castLE_castLE] using liftAt_substBound_add k φ
  | m, k, .ex φ => by
    simp only [substBound_ex, liftAt_one_ex, castLE_ex]; congr 1
    rw [snoc_var_add (L := L) k m, snoc_var_add (L := L) (k + 1) m]
    simpa [castLE_castLE] using liftAt_substBound_add k φ

private lemma substBound_zero_eq_castLE {α : Type u'} {m : ℕ} (φ : L.IntBoundedFormula α m) :
    φ.substBound (fun i ↦ Term.var (.inr ⟨0 + i.val, by omega⟩)) =
      φ.castLE (Nat.zero_add m).symm.le := by
  induction φ with
  | falsum => rfl
  | rel R ts =>
    simp only [substBound_rel, castLE_rel, Function.comp_def]; congr 1; funext i
    simp only [termSubstBound_def']
    induction ts i with
    | var z =>
      rcases z with a | j
      · rfl
      · simp [substBoundVar_inr', Fin.ext_iff]
    | func f us ih => simp only [Term.subst, Term.relabel]; congr 1; funext j; exact ih j
  | and _ _ ih₁ ih₂ => simp only [substBound_and, castLE_and, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp only [substBound_or, castLE_or, ih₁, ih₂]
  | imp _ _ ih₁ ih₂ => simp only [substBound_imp, castLE_imp, ih₁, ih₂]
  | all _ ih =>
    simp only [substBound_all, castLE_all]; congr 1; rw [snoc_var_add (L := L) 0 _]; exact ih
  | ex _ ih =>
    simp only [substBound_ex, castLE_ex]; congr 1; rw [snoc_var_add (L := L) 0 _]; exact ih

private lemma liftSentence_alls_aux {α : Type u'} : ∀ (k m : ℕ) (φ : L.IntBoundedFormula α m),
    liftSentence k φ.alls =
      allsDrop m (φ.substBound (fun i ↦ Term.var (.inr ⟨k + i.val, by omega⟩)))
  | 0, m, φ => by rw [liftSentence_zero, substBound_zero_eq_castLE, allsDrop_castLE_zero]
  | k + 1, m, φ => by
    rw [liftSentence_succ, liftSentence_alls_aux k m φ, allsDrop_liftAt m (le_refl k)]
    congr 1; simpa [Nat.add_assoc] using liftAt_substBound_add k φ

private def etaStep {α : Type u'} {m n : ℕ} (ρ : Fin m → L.Term (α ⊕ Fin n)) (r : ℕ)
    (hr : r ≤ m) (i : Fin m) : L.Term (α ⊕ Fin (n + (m - r))) :=
  if hi : i.val < r then
    (ρ ⟨i.val, lt_of_lt_of_le hi hr⟩).relabel (Sum.map id (Fin.castLE (Nat.le_add_right n _)))
  else Term.var (.inr ⟨n + (i.val - r), by omega⟩)

private lemma etaStep_substIdxVar {α : Type u'} {m n r : ℕ} (hr : r + 1 ≤ m)
    (ρ : Fin m → L.Term (α ⊕ Fin n)) :
    (fun i : Fin m ↦ Term.subst
        ((etaStep ρ r (Nat.le_of_succ_le hr) i).relabel (Sum.map id (Fin.castLE (by omega))))
        (substIdxVar (Nat.le_add_right n (m - (r + 1))) (ρ ⟨r, hr⟩))) =
      etaStep ρ (r + 1) hr := by
  funext i; by_cases hi : i.val < r
  · have hi' : i.val < r + 1 := Nat.lt_succ_of_lt hi
    simp only [etaStep, hi, ↓reduceDIte, hi', Term.relabel_relabel]
    induction ρ ⟨i.val, lt_of_lt_of_le hi (Nat.le_of_succ_le hr)⟩ with
    | var z =>
      rcases z with a | j
      · rfl
      · simp [Term.relabel, Term.subst, substIdxVar_inr', Fin.ext_iff]
    | func f us ih => simp only [Term.relabel, Term.subst]; congr 1; funext j; exact ih j
  · by_cases hEq : i.val = r
    · have hi' : i.val < r + 1 := by omega
      have hmeq : n + (i.val - r) = n := by omega
      simp only [etaStep, hi, ↓reduceDIte, hi', Term.relabel, Sum.map_inr, Term.subst,
        substIdxVar_inr', Fin.val_castLE, hmeq, lt_irrefl]
      rw [show ρ ⟨r, hr⟩ = ρ ⟨i.val, lt_of_lt_of_le hi' hr⟩ from congrArg ρ (Fin.ext hEq.symm)]
    · have hi' : ¬ (i.val < r + 1) := by omega
      have hnotlt : ¬ (n + (i.val - r) < n) := by omega
      have hneq : n + (i.val - r) ≠ n := by omega
      simp only [etaStep, hi, ↓reduceDIte, hi', Term.relabel, Sum.map_inr, Term.subst,
        substIdxVar_inr', Fin.val_castLE, hnotlt, hneq]
      congr 2; ext; simp only; omega

private lemma substBound_castLE_eq {α : Type u'} {m a b : ℕ} (hab : a = b)
    (φ : L.IntBoundedFormula α m) (ρ : Fin m → L.Term (α ⊕ Fin a)) :
    (φ.substBound ρ).castLE hab.le =
      φ.substBound (fun i ↦ (ρ i).relabel (Sum.map id (Fin.castLE hab.le))) := by subst hab; simp

private lemma substIdx_substBound_snoc {α : Type u'} {m k n : ℕ} (hk : k ≤ n)
    (ρ : Fin m → L.Term (α ⊕ Fin (n + 1))) (u : L.Term (α ⊕ Fin k)) :
    (fun i : Fin (m + 1) ↦
        ((Fin.snoc (fun j : Fin m ↦ (ρ j).relabel (Sum.map id Fin.castSucc))
          (Term.var (.inr (Fin.last (n + 1)))) :
            Fin (m + 1) → L.Term (α ⊕ Fin (n + 2))) i).subst
          (substIdxVar (hk.trans (Nat.le_succ n)) u)) =
      Fin.snoc (fun i : Fin m ↦
          ((ρ i).subst (substIdxVar hk u)).relabel (Sum.map id Fin.castSucc))
        (Term.var (.inr (Fin.last n))) := by
  funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [substIdxVar_inr', show ¬ (n + 1 < k) by omega, show n + 1 ≠ k by omega, Fin.ext_iff]
  · simp only [Fin.snoc_castSucc, Term.subst_relabel]
    induction ρ j with
    | var z =>
      rcases z with a | q
      · rfl
      · simp only [Sum.map_inr, Term.subst, Function.comp_apply]
        by_cases hlt : q.val < k
        · simp [substIdxVar_inr', hlt]
        · by_cases hEq : q.val = k
          · simp only [substIdxVar_inr', Fin.val_castSucc, ↓reduceDIte, hEq, lt_irrefl,
              Term.relabel_relabel]
            congr 1; funext z; rcases z with a | b <;> simp
          · simp only [substIdxVar_inr', Fin.val_castSucc, hlt, ↓reduceDIte, hEq]; rfl
    | func f us ihu => simp only [Term.relabel, Term.subst]; congr 1; funext p; exact ihu p

private lemma substIdx_substBound_eq {α : Type u'} {m k n : ℕ} (hk : k ≤ n)
    (φ : L.IntBoundedFormula α m) (ρ : Fin m → L.Term (α ⊕ Fin (n + 1))) (u : L.Term (α ⊕ Fin k)) :
    (φ.substBound ρ).substIdx hk u = φ.substBound (fun i ↦ (ρ i).subst (substIdxVar hk u)) := by
  induction φ generalizing k n with
  | falsum => simp
  | rel R ts =>
    simp only [substBound_rel, substIdx_rel]; congr 1; funext i
    simp only [termSubstBound_def', Term.subst_subst]
    congr 1; funext z; rcases z with a | j <;> rfl
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all φ ih => simp only [substBound_all, substIdx_all, ih (hk.trans (Nat.le_succ n)),
      substIdx_substBound_snoc hk ρ u]
  | ex φ ih => simp only [substBound_ex, substIdx_ex, ih (hk.trans (Nat.le_succ n)),
      substIdx_substBound_snoc hk ρ u]

/-- Simultaneous bound substitution preserves Hilbert provability: `Ax ⊢ φ` at depth `m`
implies `Ax ⊢ φ.substBound ρ` at depth `n`. -/
theorem provable_substBound_of_provable {α : Type u'} {Ax : Set (L.IntFormula α)} {m : ℕ}
    (φ : L.IntBoundedFormula α m) (h : Provable Ax φ) :
    ∀ {n : ℕ} (ρ : Fin m → L.Term (α ⊕ Fin n)), Provable Ax (φ.substBound ρ) := by
  intro n ρ; have hall0 : Provable Ax φ.alls := (provable_alls_iff φ).mpr h
  have hstep : ∀ (r : ℕ) (hr : r ≤ m),
      Provable Ax (allsDrop (m - r) (φ.substBound (etaStep ρ r hr))) := by
    intro r; induction r with
    | zero =>
      intro hr
      have h0 : liftSentence n φ.alls = allsDrop (m - 0) (φ.substBound (etaStep ρ 0 hr)) := by
        simp only [Nat.sub_zero]; rw [liftSentence_alls_aux]; congr 1
      rw [← h0]; exact Provable.liftSentence_of_provable hall0 n
    | succ r ih =>
      intro hr; have hr0 : r ≤ m := Nat.le_of_succ_le hr; have hprev := ih hr0
      have hd : ∀ (a b : ℕ) (hab : a = b + 1) (ψ : L.IntBoundedFormula α (n + a)),
          allsDrop a ψ = (allsDrop b (ψ.castLE (by omega))).all := by
        rintro _ b rfl ψ; exact allsDrop_all b ψ
      rw [hd (m - r) (m - (r + 1)) (by omega) (φ.substBound (etaStep ρ r hr0))] at hprev
      have hinst := Provable.mp (.allInst _ (ρ ⟨r, hr⟩)) hprev
      rw [allsDrop_substLast] at hinst
      have heq2 : (((φ.substBound (etaStep ρ r hr0)).castLE (by omega)).castLE
            (show (n + 1) + (m - (r + 1)) ≤ n + (m - (r + 1)) + 1 by omega)) =
          φ.substBound (fun i ↦ (etaStep ρ r hr0 i).relabel
            (Sum.map id (Fin.castLE (show n + (m - r) ≤ n + (m - (r + 1)) + 1 by omega)))) := by
        rw [castLE_castLE]; exact substBound_castLE_eq (by omega) φ _
      rw [heq2, substIdx_substBound_eq] at hinst; simpa only [etaStep_substIdxVar hr] using hinst
  have hd0 : ∀ (n₀ k : ℕ) (hk : k = 0) (ψ : L.IntBoundedFormula α (n₀ + k)),
      Provable Ax (allsDrop k ψ) → Provable Ax (ψ.castLE (Nat.add_le_add_left hk.le n₀)) := by
    rintro _ _ rfl ψ hψ; simpa [allsDrop] using hψ
  have hfin0 := hd0 n (m - m) (Nat.sub_self m) (φ.substBound (etaStep ρ m le_rfl))
    (hstep m le_rfl)
  rw [substBound_castLE_eq (by omega) φ (etaStep ρ m le_rfl)] at hfin0
  have heta : (fun i : Fin m ↦ (etaStep ρ m le_rfl i).relabel
      (Sum.map id (Fin.castLE (show n + (m - m) ≤ n by omega)))) = ρ := by
    funext i; simp only [etaStep, i.isLt, ↓reduceDIte, Term.relabel_relabel]
    induction ρ i with
    | var z => rcases z with a | j <;> simp
    | func f us ih => simp only [Term.relabel]; congr 1; funext j; exact ih j
  rwa [heta] at hfin0

/-- Bound-variable permutation preserves Hilbert provability: `Ax ⊢ φ` implies
`Ax ⊢ permBound π φ`. -/
theorem provable_permBound {α : Type u'} {Ax : Set (L.IntFormula α)} {m : ℕ}
    (π : Equiv.Perm (Fin m)) {φ : L.IntBoundedFormula α m} (h : Provable Ax φ) :
    Provable Ax (permBound π φ) := by
  have hsb := provable_substBound_of_provable φ h (fun i ↦ Term.var (.inr (π i)))
  have hperm : permBound π φ = φ.substBound (fun i ↦ Term.var (.inr (π i))) := by
    clear h hsb; induction φ with
    | falsum => rfl
    | rel R ts =>
      simp only [permBound_rel, substBound_rel]; congr 1; funext i; simp only [termSubstBound_def']
      induction ts i with
      | var z => rcases z with a | j <;> rfl
      | func f us ih => simp only [Term.relabel, Term.subst]; congr 1; funext j; exact ih j
    | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | all _ ih =>
      simp only [permBound_all, substBound_all, ih (extendPerm π)]
      congr 2; funext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp [Term.relabel]) i
    | ex _ ih =>
      simp only [permBound_ex, substBound_ex, ih (extendPerm π)]
      congr 2; funext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp [Term.relabel]) i
  rwa [hperm]

private def rotLastPerm (m : ℕ) : Equiv.Perm (Fin (m + 1)) where
  toFun i := if hi : i.val = 0 then Fin.last m else ⟨i.val - 1, by omega⟩
  invFun j := if hj : j.val = m then 0 else ⟨j.val + 1, by omega⟩
  left_inv i := by
    rcases i with ⟨v, hv⟩; ext; simp only; by_cases h1 : v = 0
    · simp [h1]
    · simp [h1, show v - 1 ≠ m by omega]; omega
  right_inv j := by rcases j with ⟨v, hv⟩; ext; simp only; by_cases h1 : v = m <;> simp [h1]

private lemma liftAt_perm_extend {k m : ℕ} (hmk : m ≤ k) (π : Equiv.Perm (Fin (k + 1)))
    (hπ : ∀ i : Fin k, π (Fin.addNat i 1) =
      if i.val < m then Fin.castAdd 1 i else Fin.addNat i 1)
    (i : Fin (k + 1)) :
    extendPerm π (Fin.addNat i 1) = if i.val < m then Fin.castAdd 1 i else Fin.addNat i 1 := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have hnotlt : ¬ (k < m) := Nat.not_lt.mpr hmk
    have hlast : Fin.addNat (Fin.last k) 1 = Fin.last (k + 1) := by ext; rfl
    simp only [Fin.val_last, hnotlt, ↓reduceIte, hlast, extendPerm_last]
  · have hadd : Fin.addNat j.castSucc 1 = (Fin.addNat j 1).castSucc := by ext; rfl
    simp only [Fin.val_castSucc, hadd, extendPerm_castSucc, hπ j]; split_ifs <;> ext <;> rfl

/-- Vacuous-slot elimination: `Ax ⊢ ↑^1_0 χ` at depth `n + 1` implies `Ax ⊢ χ` at depth `n`. -/
theorem provable_of_liftAt_one_zero {α : Type u'} {Ax : Set (L.IntFormula α)}
    {n : ℕ} {χ : L.IntBoundedFormula α n} (h : Provable Ax (χ.liftAt 1 0)) : Provable Ax χ := by
  have hperm : ∀ {k : ℕ} (m : ℕ), m ≤ k → ∀ (π : Equiv.Perm (Fin (k + 1))),
      (∀ i : Fin k, π (Fin.addNat i 1) =
        if i.val < m then Fin.castAdd 1 i else Fin.addNat i 1) →
      ∀ (ψ : L.IntBoundedFormula α k), permBound π (ψ.liftAt 1 0) = ψ.liftAt 1 m := by
    intro k m hmk π hπ ψ; induction ψ generalizing m with
    | falsum => rfl
    | rel R ts =>
      simp only [liftAt_rel, permBound_rel, Term.liftAt, Term.relabel_relabel]
      congr 1; funext i; induction ts i with
      | var z =>
        rcases z with a | j
        · rfl
        · simp only [Term.relabel, Sum.map_inr, Nat.not_lt_zero, ↓reduceIte]
          exact congrArg (Term.var ∘ Sum.inr) (hπ j)
      | func f us ih => simp only [Term.relabel]; congr 1; funext j; exact ih j
    | and _ _ ih₁ ih₂ => simp only [liftAt_and, permBound_and, ih₁ m hmk π hπ, ih₂ m hmk π hπ]
    | or _ _ ih₁ ih₂ => simp only [liftAt_or, permBound_or, ih₁ m hmk π hπ, ih₂ m hmk π hπ]
    | imp _ _ ih₁ ih₂ => simp only [liftAt_imp, permBound_imp, ih₁ m hmk π hπ, ih₂ m hmk π hπ]
    | all _ ih =>
      simp only [liftAt_one_all, permBound_all]
      exact congrArg IntBoundedFormula.all
        (ih m (hmk.trans (Nat.le_succ _)) (extendPerm π) (liftAt_perm_extend hmk π hπ))
    | ex _ ih =>
      simp only [liftAt_one_ex, permBound_ex]
      exact congrArg IntBoundedFormula.ex
        (ih m (hmk.trans (Nat.le_succ _)) (extendPerm π) (liftAt_perm_extend hmk π hπ))
  have hp := hperm n le_rfl (rotLastPerm n) (fun i ↦ by ext; simp [rotLastPerm, i.isLt]) χ
  have h1 := provable_permBound (rotLastPerm n) h
  rw [hp] at h1; exact .mp (.allNonempty χ) (.gen h1)

/-! ### 2. Depth-`m` Abstraction Generalization -/

private lemma provable_of_provable_all {α : Type u'} {Ax : Set (L.IntFormula α)} {n : ℕ}
    {φ : L.IntBoundedFormula α (n + 1)} (h : Provable Ax φ.all) : Provable Ax φ := by
  have hw : Provable Ax (φ.liftAt 1 n).all := by
    rw [← liftAt_one_all n φ]; exact .weaken h
  have hi := Provable.mp (.allInst _ (Term.var (.inr (Fin.last n)))) hw
  rwa [substLast_liftAt_one_top] at hi

private lemma abstractIdxVar_perm_extend {α : Type u'} [DecidableEq α] (x : α)
    {n k r : ℕ} (hk : k ≤ n) (hr : r ≤ n) (π : Equiv.Perm (Fin (n + 1)))
    (hπ : ∀ z : α ⊕ Fin n, Sum.map id π (abstractIdxVar hk x z) = abstractIdxVar hr x z)
    (z : α ⊕ Fin (n + 1)) :
    Sum.map id (extendPerm π) (abstractIdxVar (hk.trans (Nat.le_succ n)) x z) =
      abstractIdxVar (hr.trans (Nat.le_succ n)) x z := by
  rcases z with a | i
  · have hza := hπ (.inl a)
    by_cases hax : a = x
    · subst hax; simp only [abstractIdxVar_inl', ↓reduceIte, Sum.map_inr] at hza ⊢
      refine congrArg Sum.inr (Fin.ext ?_)
      have hx : (⟨k, Nat.lt_succ_of_le (hk.trans (Nat.le_succ n))⟩ : Fin (n + 2)) =
          (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)).castSucc := rfl
      rw [hx, extendPerm_castSucc, Fin.val_castSucc]; exact congrArg Fin.val (Sum.inr.inj hza)
    · simp [abstractIdxVar_inl', hax]
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [abstractIdxVar_inr', Nat.not_lt.mpr hk, Nat.not_lt.mpr hr, extendPerm_last]
    · have hzj := hπ (.inr j)
      let u : Fin (n + 1) := if j.val < k then ⟨j.val, by omega⟩ else j.succ
      let v : Fin (n + 1) := if j.val < r then ⟨j.val, by omega⟩ else j.succ
      have hu1 : abstractIdxVar hk x (.inr j) = .inr u := by
        by_cases h : j.val < k <;> simp [abstractIdxVar_inr', h, u]
      have hu2 : abstractIdxVar (hk.trans (Nat.le_succ n)) x (.inr j.castSucc) =
          .inr u.castSucc := by by_cases h : j.val < k <;> simp [abstractIdxVar_inr', h, u]
      have hv1 : abstractIdxVar hr x (.inr j) = .inr v := by
        by_cases h : j.val < r <;> simp [abstractIdxVar_inr', h, v]
      have hv2 : abstractIdxVar (hr.trans (Nat.le_succ n)) x (.inr j.castSucc) =
          .inr v.castSucc := by by_cases h : j.val < r <;> simp [abstractIdxVar_inr', h, v]
      rw [hu1, hv1, Sum.map_inr] at hzj
      rw [hu2, hv2, Sum.map_inr, extendPerm_castSucc]
      exact congrArg (fun q ↦ Sum.inr q.castSucc) (Sum.inr.inj hzj)

private lemma abstractIdxVar_perm {α : Type u'} [DecidableEq α] (x : α) :
    ∀ {n k r : ℕ} (hk : k ≤ n) (hr : r ≤ n) (π : Equiv.Perm (Fin (n + 1))),
      (∀ z : α ⊕ Fin n, Sum.map id π (abstractIdxVar hk x z) = abstractIdxVar hr x z) →
      ∀ (φ : L.IntBoundedFormula α n), permBound π (φ.abstractIdx hk x) = φ.abstractIdx hr x
  | _, _, _, _, _, _, _, .falsum => rfl
  | _, _, _, _, _, π, hπ, .rel _ _ => by
    simp only [abstractIdx_rel', permBound_rel, Term.relabel_relabel]
    congr 1; funext i; congr 1; exact funext hπ
  | _, _, _, hk, hr, π, hπ, .and φ₁ φ₂ => by simp only [abstractIdx_and', permBound_and,
      abstractIdxVar_perm x hk hr π hπ φ₁, abstractIdxVar_perm x hk hr π hπ φ₂]
  | _, _, _, hk, hr, π, hπ, .or φ₁ φ₂ => by simp only [abstractIdx_or', permBound_or,
      abstractIdxVar_perm x hk hr π hπ φ₁, abstractIdxVar_perm x hk hr π hπ φ₂]
  | _, _, _, hk, hr, π, hπ, .imp φ₁ φ₂ => by simp only [abstractIdx_imp', permBound_imp,
      abstractIdxVar_perm x hk hr π hπ φ₁, abstractIdxVar_perm x hk hr π hπ φ₂]
  | n, k, r, hk, hr, π, hπ, .all φ => by
    simp only [abstractIdx_all', permBound_all]
    exact congrArg IntBoundedFormula.all (abstractIdxVar_perm x (hk.trans (Nat.le_succ n))
      (hr.trans (Nat.le_succ n)) (extendPerm π) (abstractIdxVar_perm_extend x hk hr π hπ) φ)
  | n, k, r, hk, hr, π, hπ, .ex φ => by
    simp only [abstractIdx_ex', permBound_ex]
    exact congrArg IntBoundedFormula.ex (abstractIdxVar_perm x (hk.trans (Nat.le_succ n))
      (hr.trans (Nat.le_succ n)) (extendPerm π) (abstractIdxVar_perm_extend x hk hr π hπ) φ)

private lemma abstractIdx_swap_last {α : Type u'} [DecidableEq α] (n : ℕ) (x : α)
    (φ : L.IntBoundedFormula α (n + 1)) :
    permBound (Equiv.swap (Fin.castSucc (Fin.last n)) (Fin.last (n + 1)))
        (φ.abstractIdx le_rfl x) = φ.abstractIdx (Nat.le_succ n) x := by
  refine abstractIdxVar_perm x le_rfl (Nat.le_succ n)
    (Equiv.swap (Fin.castSucc (Fin.last n)) (Fin.last (n + 1))) (fun z ↦ ?_) φ
  rcases z with a | i
  · by_cases hax : a = x
    · subst hax; simp only [abstractIdxVar_inl', ↓reduceIte, Sum.map_inr]
      refine congrArg Sum.inr (Fin.ext ?_)
      have harg : (⟨n + 1, Nat.lt_succ_of_le (le_refl (n + 1))⟩ : Fin (n + 2)) =
          Fin.last (n + 1) := Fin.ext rfl
      rw [harg, Equiv.swap_apply_right]; rfl
    · simp [abstractIdxVar_inl', hax]
  · simp only [abstractIdxVar_inr', i.isLt, ↓reduceDIte, Sum.map_inr]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hnot : ¬ ((Fin.last n).val < n) := Nat.lt_irrefl n
      simp only [hnot, ↓reduceDIte]; refine congrArg Sum.inr (Fin.ext ?_)
      have harg : (⟨(Fin.last n).val, by omega⟩ : Fin (n + 2)) = (Fin.last n).castSucc := rfl
      rw [harg, Equiv.swap_apply_left]; rfl
    · have hlt : j.castSucc.val < n := j.isLt
      simp only [hlt, ↓reduceDIte]; refine congrArg Sum.inr (Fin.ext ?_)
      have harg : (⟨j.castSucc.val, by omega⟩ : Fin (n + 2)) = ⟨j.val, by omega⟩ := rfl
      have hne1 : (⟨j.val, by omega⟩ : Fin (n + 2)) ≠ (Fin.last n).castSucc := by
        simp [Fin.ext_iff]; omega
      have hne2 : (⟨j.val, by omega⟩ : Fin (n + 2)) ≠ Fin.last (n + 1) := by
        simp [Fin.ext_iff]; omega
      rw [harg, Equiv.swap_apply_of_ne_of_ne hne1 hne2]

private lemma liftAt_abstractVar_extend {α : Type u'} [DecidableEq α] (x : α)
    {n m k r : ℕ} (hm : m ≤ n) (hk : k ≤ n) (hr : r ≤ n + 1)
    (π : Equiv.Perm (Fin (n + 2)))
    (hπ : ∀ z : α ⊕ Fin n,
      Sum.map id π (Sum.map id (fun i : Fin (n + 1) ↦
          if i.val < m + 1 then i.castSucc else i.succ) (abstractIdxVar hk x z)) =
        abstractIdxVar hr x (Sum.map id (fun i : Fin n ↦
          if i.val < m then i.castSucc else i.succ) z))
    (z : α ⊕ Fin (n + 1)) :
    Sum.map id (extendPerm π) (Sum.map id (fun i : Fin (n + 2) ↦
        if i.val < m + 1 then i.castSucc else i.succ)
        (abstractIdxVar (hk.trans (Nat.le_succ n)) x z)) =
      abstractIdxVar (hr.trans (Nat.le_succ (n + 1))) x (Sum.map id (fun i : Fin (n + 1) ↦
        if i.val < m then i.castSucc else i.succ) z) := by
  rcases z with a | i
  · have hza := hπ (.inl a)
    by_cases hax : a = x
    · subst hax
      simp only [abstractIdxVar_inl', ↓reduceIte, Sum.map_inl, id_eq, Sum.map_inr] at hza ⊢
      by_cases hkm : k < m + 1 <;> simp only [hkm, ↓reduceIte] at hza ⊢ <;>
        refine congrArg Sum.inr (Fin.ext ?_)
      · have hx : (⟨k, Nat.lt_succ_of_le (hk.trans (Nat.le_succ n))⟩ : Fin (n + 2)).castSucc =
            (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)).castSucc.castSucc := rfl
        rw [hx, extendPerm_castSucc, Fin.val_castSucc]; exact congrArg Fin.val (Sum.inr.inj hza)
      · have hx : (⟨k, Nat.lt_succ_of_le (hk.trans (Nat.le_succ n))⟩ : Fin (n + 2)).succ =
            (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)).succ.castSucc := rfl
        rw [hx, extendPerm_castSucc, Fin.val_castSucc]; exact congrArg Fin.val (Sum.inr.inj hza)
    · simp [abstractIdxVar_inl', hax]
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [abstractIdxVar_inr', Nat.not_lt.mpr hk, Nat.not_lt.mpr hm,
        Nat.not_lt.mpr (Nat.add_le_add_right hm 1), Nat.not_lt.mpr hr, extendPerm_last]
    · have hzj := hπ (.inr j)
      let u : Fin (n + 1) := if j.val < k then ⟨j.val, by omega⟩ else j.succ
      let f₁ : Fin (n + 1) → Fin (n + 2) := fun q ↦ if q.val < m + 1 then q.castSucc else q.succ
      let v : Fin (n + 1) := if j.val < m then j.castSucc else j.succ
      let w : Fin (n + 2) := if v.val < r then ⟨v.val, by omega⟩ else v.succ
      have hu1 : abstractIdxVar hk x (.inr j) = .inr u := by
        by_cases h : j.val < k <;> simp [abstractIdxVar_inr', h, u]
      have hu2 : abstractIdxVar (hk.trans (Nat.le_succ n)) x (.inr j.castSucc) =
          .inr u.castSucc := by by_cases h : j.val < k <;> simp [abstractIdxVar_inr', h, u]
      have hf : (if u.castSucc.val < m + 1 then u.castSucc.castSucc else u.castSucc.succ) =
          (f₁ u).castSucc := by by_cases h : u.val < m + 1 <;> simp [f₁, h]
      have hv2 : (if j.castSucc.val < m then j.castSucc.castSucc else j.castSucc.succ) =
          v.castSucc := by by_cases h : j.val < m <;> simp [v, h]
      have hw1 : abstractIdxVar hr x (.inr v) = .inr w := by
        by_cases h : v.val < r <;> simp [abstractIdxVar_inr', h, w]
      have hw2 : abstractIdxVar (hr.trans (Nat.le_succ (n + 1))) x (.inr v.castSucc) =
          .inr w.castSucc := by by_cases h : v.val < r <;> simp [abstractIdxVar_inr', h, w]
      simp only [hu1, Sum.map_inr] at hzj
      change Sum.inr (π (f₁ u)) = abstractIdxVar hr x (.inr v) at hzj
      rw [hw1] at hzj
      change (Sum.map id (extendPerm π))
        (Sum.map id (fun i : Fin (n + 2) ↦ if i.val < m + 1 then i.castSucc else i.succ)
          (abstractIdxVar (hk.trans (Nat.le_succ n)) x (.inr j.castSucc))) =
        abstractIdxVar (hr.trans (Nat.le_succ (n + 1))) x
          (Sum.map id (fun i : Fin (n + 1) ↦ if i.val < m then i.castSucc else i.succ)
            (.inr j.castSucc))
      rw [hu2, Sum.map_inr, hf, Sum.map_inr, extendPerm_castSucc, Sum.map_inr, hv2, hw2]
      exact congrArg (fun q ↦ Sum.inr q.castSucc) (Sum.inr.inj hzj)

private lemma liftAt_abstractVar_aux {α : Type u'} [DecidableEq α] (x : α) :
    ∀ {n m k r : ℕ} (_hm : m ≤ n) (hk : k ≤ n) (hr : r ≤ n + 1)
      (π : Equiv.Perm (Fin (n + 2))),
      (∀ z : α ⊕ Fin n,
        Sum.map id π (Sum.map id (fun i : Fin (n + 1) ↦
            if i.val < m + 1 then i.castSucc else i.succ) (abstractIdxVar hk x z)) =
          abstractIdxVar hr x (Sum.map id (fun i : Fin n ↦
            if i.val < m then i.castSucc else i.succ) z)) →
      ∀ (φ : L.IntBoundedFormula α n),
        permBound π ((φ.abstractIdx hk x).liftAt 1 (m + 1)) = (φ.liftAt 1 m).abstractIdx hr x
  | _, _, _, _, _, _, _, _, _, .falsum => rfl
  | _, _, _, _, _, _, _, _, hπ, .rel _ _ => by
    simp only [abstractIdx_rel', liftAt_rel, permBound_rel, Term.liftAt, Term.relabel_relabel]
    congr 1; funext i; congr 1
    have hlift : ∀ {d s : ℕ},
        (fun i : Fin d ↦ if i.val < s then Fin.castAdd 1 i else Fin.addNat i 1) =
          (fun i : Fin d ↦ if i.val < s then i.castSucc else i.succ) :=
      funext fun i ↦ by split_ifs <;> rfl
    rw [hlift, hlift]; exact funext hπ
  | _, _, _, _, hm, hk, hr, π, hπ, .and φ₁ φ₂ => by
    simp only [abstractIdx_and', liftAt_and, permBound_and,
      liftAt_abstractVar_aux x hm hk hr π hπ φ₁, liftAt_abstractVar_aux x hm hk hr π hπ φ₂]
  | _, _, _, _, hm, hk, hr, π, hπ, .or φ₁ φ₂ => by
    simp only [abstractIdx_or', liftAt_or, permBound_or,
      liftAt_abstractVar_aux x hm hk hr π hπ φ₁, liftAt_abstractVar_aux x hm hk hr π hπ φ₂]
  | _, _, _, _, hm, hk, hr, π, hπ, .imp φ₁ φ₂ => by
    simp only [abstractIdx_imp', liftAt_imp, permBound_imp,
      liftAt_abstractVar_aux x hm hk hr π hπ φ₁, liftAt_abstractVar_aux x hm hk hr π hπ φ₂]
  | n, _, _, _, hm, hk, hr, π, hπ, .all φ => by
    simp only [abstractIdx_all', liftAt_one_all, permBound_all]
    exact congrArg IntBoundedFormula.all (liftAt_abstractVar_aux x (hm.trans (Nat.le_succ n))
      (hk.trans (Nat.le_succ n)) (hr.trans (Nat.le_succ (n + 1))) (extendPerm π)
      (liftAt_abstractVar_extend x hm hk hr π hπ) φ)
  | n, _, _, _, hm, hk, hr, π, hπ, .ex φ => by
    simp only [abstractIdx_ex', liftAt_one_ex, permBound_ex]
    exact congrArg IntBoundedFormula.ex (liftAt_abstractVar_aux x (hm.trans (Nat.le_succ n))
      (hk.trans (Nat.le_succ n)) (hr.trans (Nat.le_succ (n + 1))) (extendPerm π)
      (liftAt_abstractVar_extend x hm hk hr π hπ) φ)

private lemma liftAt_abstractVar_swap {α : Type u'} [DecidableEq α] {n : ℕ} (x : α)
    (φ : L.IntBoundedFormula α n) :
    permBound (Equiv.swap (Fin.castSucc (Fin.last n)) (Fin.last (n + 1)))
        ((φ.abstractVar x).liftAt 1 (n + 1)) = (φ.liftAt 1 n).abstractVar x := by
  rw [abstractVar_def, abstractVar_def]
  refine liftAt_abstractVar_aux x le_rfl le_rfl le_rfl
    (Equiv.swap (Fin.castSucc (Fin.last n)) (Fin.last (n + 1))) (fun z ↦ ?_) φ
  rcases z with a | i
  · by_cases hax : a = x
    · subst hax
      simp only [abstractIdxVar_inl', ↓reduceIte, Sum.map_inl, id_eq, Sum.map_inr, Nat.lt_add_one]
      refine congrArg Sum.inr (Fin.ext ?_)
      have heq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
      rw [heq, Equiv.swap_apply_left]; rfl
    · simp [abstractIdxVar_inl', hax]
  · simp only [abstractIdxVar_inr', i.isLt, ↓reduceDIte, Sum.map_inr, Nat.lt_succ_of_lt i.isLt,
      ↓reduceIte, Fin.val_castSucc, Fin.castSucc_mk]
    have hne1 : (⟨i.val, by omega⟩ : Fin (n + 2)) ≠ (Fin.last n).castSucc := by
      simp [Fin.ext_iff]; omega
    have hne2 : (⟨i.val, by omega⟩ : Fin (n + 2)) ≠ Fin.last (n + 1) := by
      simp [Fin.ext_iff]; omega
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]

private lemma permBound_one {α : Type u'} :
    ∀ {n : ℕ} (φ : L.IntBoundedFormula α n), permBound (1 : Equiv.Perm (Fin n)) φ = φ
  | _, .falsum => rfl | _, .rel _ _ => by simp [permBound_rel]
  | _, .and φ₁ φ₂ => by simp [permBound_one φ₁, permBound_one φ₂]
  | _, .or φ₁ φ₂ => by simp [permBound_one φ₁, permBound_one φ₂]
  | _, .imp φ₁ φ₂ => by simp [permBound_one φ₁, permBound_one φ₂]
  | _, .all φ => by simp [permBound_one φ] | _, .ex φ => by simp [permBound_one φ]

private lemma abstractIdx_liftAt_same {α : Type u'} [DecidableEq α] (x : α) :
    ∀ {n : ℕ} (φ : L.IntBoundedFormula α n),
      (φ.liftAt 1 n).abstractIdx (Nat.le_succ n) x = (φ.abstractVar x).liftAt 1 (n + 1) := by
  intro n φ
  rw [← permBound_one ((φ.abstractVar x).liftAt 1 (n + 1)), abstractVar_def]
  refine (liftAt_abstractVar_aux x le_rfl le_rfl (Nat.le_succ n) 1 (fun z ↦ ?_) φ).symm
  rcases z with a | i
  · by_cases hax : a = x <;> simp [abstractIdxVar_inl', hax]
  · simp [abstractIdxVar_inr', i.isLt]

private lemma abstractIdx_substIdx {α : Type u'} [DecidableEq α] (x : α) :
    ∀ {k n : ℕ} (hk : k ≤ n) (φ : L.IntBoundedFormula α (n + 1)) (u : L.Term (α ⊕ Fin k)),
      (φ.substIdx hk u).abstractIdx hk x =
        (φ.abstractIdx (hk.trans (Nat.le_succ _)) x).substIdx (Nat.succ_le_succ hk)
          (u.relabel (abstractIdxVar le_rfl x))
  | _, _, _, .falsum, _ => by simp [substIdx_falsum, abstractIdx_falsum']
  | k, n, hk, .rel R ts, u => by
    simp only [substIdx_rel, abstractIdx_rel', Term.relabel_subst, Term.subst_relabel]
    congr 1; funext i; congr 1; funext z; rcases z with a | q
    · by_cases hax : a = x <;>
        simp [substIdxVar_inl', substIdxVar_inr', abstractIdxVar_inl', hax, Term.relabel]
    · simp only [Function.comp_apply, substIdxVar_inr', abstractIdxVar_inr']
      by_cases hqk : q.val < k
      · simp [hqk, Nat.lt_succ_of_lt hqk, Term.relabel, abstractIdxVar_inr', substIdxVar_inr']
      · by_cases hqEq : q.val = k
        · have heq1 : q.succ.val = k + 1 := by simp [hqEq]
          simp only [↓reduceDIte, hqEq, lt_irrefl, substIdxVar_inr', heq1,
            Term.relabel_relabel]
          congr 1; funext w; rcases w with a | j
          · by_cases hax : a = x <;> simp [abstractIdxVar_inl', hax]
          · simp [abstractIdxVar_inr', j.isLt]
        · have hnot : ¬ (q.succ.val < k + 1) := by simp; omega
          have hne : q.succ.val ≠ k + 1 := by simp; omega
          have hne0 : ¬ (q.val - 1 < k) := by omega
          simp only [hqk, ↓reduceDIte, hqEq, substIdxVar_inr', hnot, hne, Term.relabel,
            abstractIdxVar_inr', hne0, Fin.succ_mk]
          congr 2; ext; simp; omega
  | _, _, hk, .and φ₁ φ₂, u => by simp only [substIdx_and, abstractIdx_and',
      abstractIdx_substIdx x hk φ₁ u, abstractIdx_substIdx x hk φ₂ u]
  | _, _, hk, .or φ₁ φ₂, u => by simp only [substIdx_or, abstractIdx_or',
      abstractIdx_substIdx x hk φ₁ u, abstractIdx_substIdx x hk φ₂ u]
  | _, _, hk, .imp φ₁ φ₂, u => by simp only [substIdx_imp, abstractIdx_imp',
      abstractIdx_substIdx x hk φ₁ u, abstractIdx_substIdx x hk φ₂ u]
  | _, _, hk, .all φ, u => by
    simp only [substIdx_all, abstractIdx_all']
    exact congrArg _ (abstractIdx_substIdx x (hk.trans (Nat.le_succ _)) φ u)
  | _, _, hk, .ex φ, u => by
    simp only [substIdx_ex, abstractIdx_ex']
    exact congrArg _ (abstractIdx_substIdx x (hk.trans (Nat.le_succ _)) φ u)

private lemma abstractVar_substLast {α : Type u'} [DecidableEq α] {n : ℕ} (x : α)
    (φ : L.IntBoundedFormula α (n + 1)) (t : L.Term (α ⊕ Fin n)) :
    (φ.substLast t).abstractVar x =
      (φ.abstractIdx (Nat.le_succ n) x).substLast (t.relabel (abstractIdxVar le_rfl x)) :=
  abstractIdx_substIdx x le_rfl φ t

/-- Depth-`m` abstraction generalization: for `∅ ⊢ θ` at depth `m` and `x : α`,
`∅ ⊢ (θ.abstractVar x).all` at depth `m`. -/
theorem provable_abstractVar_all {α : Type u'} [inst₀ : DecidableEq α] (x : α) :
    ∀ {m : ℕ} {θ : L.IntBoundedFormula α m},
      Provable (∅ : Set (L.IntFormula α)) θ →
        Provable (∅ : Set (L.IntFormula α)) (θ.abstractVar x).all
  | _, _, .hyp hm => False.elim (Set.notMem_empty _ hm)
  | _, _, .mp h₁₂ h₁ => by
    have ih₁₂ := provable_abstractVar_all x h₁₂; rw [abstractVar_imp] at ih₁₂
    exact .mp (.mp (.allDist _ _) ih₁₂) (provable_abstractVar_all x h₁)
  | n, _, .gen (φ := ξ) h => by
    have ih := provable_of_provable_all (provable_abstractVar_all x h)
    have hp := provable_permBound (Equiv.swap (Fin.castSucc (Fin.last n)) (Fin.last (n + 1))) ih
    rw [abstractVar_def, abstractIdx_swap_last n x ξ] at hp
    rw [abstractVar_all]; exact .gen (.gen hp)
  | _, _, @Provable.genFree _ _ _ inst y _ h => by
    obtain rfl : inst = inst₀ := Subsingleton.elim _ _; exact .genFree x (Provable.genFree y h)
  | _, _, .weaken (n := n) (φ := ξ) h => by
    have hw : Provable ∅ ((ξ.abstractVar x).liftAt 1 (n + 1)) :=
      .weaken (provable_of_provable_all (provable_abstractVar_all x h))
    have hp := provable_permBound (Equiv.swap (Fin.castSucc (Fin.last n)) (Fin.last (n + 1))) hw
    rw [liftAt_abstractVar_swap x ξ] at hp; exact .gen hp
  | _, _, .propI1 _ _ => .gen (.propI1 _ _) | _, _, .propI2 _ _ _ => .gen (.propI2 _ _ _)
  | _, _, .propC1 _ _ => .gen (.propC1 _ _) | _, _, .propC2 _ _ => .gen (.propC2 _ _)
  | _, _, .propC3 _ _ => .gen (.propC3 _ _) | _, _, .propD1 _ _ => .gen (.propD1 _ _)
  | _, _, .propD2 _ _ => .gen (.propD2 _ _) | _, _, .propD3 _ _ _ => .gen (.propD3 _ _ _)
  | _, _, .propEFQ _ => .gen (.propEFQ _)
  | _, _, .allInst _ _ => by
    rw [abstractVar_imp, abstractVar_all, abstractVar_substLast]; exact .gen (.allInst _ _)
  | _, _, .allDist _ _ => by
    rw [abstractVar_imp, abstractVar_imp, abstractVar_all, abstractVar_all, abstractVar_all,
      abstractIdx_imp']; exact .gen (.allDist _ _)
  | _, _, .allVac _ => by
    rw [abstractVar_imp, abstractVar_all, abstractIdx_liftAt_same]; exact .gen (.allVac _)
  | _, _, .allNonempty _ => by
    rw [abstractVar_imp, abstractVar_all, abstractIdx_liftAt_same]; exact .gen (.allNonempty _)
  | _, _, .exIntro _ _ => by
    rw [abstractVar_imp, abstractVar_substLast, abstractVar_ex]; exact .gen (.exIntro _ _)
  | _, _, .exElim _ _ => by
    rw [abstractVar_imp, abstractVar_all, abstractVar_imp, abstractVar_ex, abstractIdx_imp',
      abstractIdx_liftAt_same]; exact .gen (.exElim _ _)

/-! ### 3. Variable Retraction and Arbitrary-Type Conservativity -/

private lemma provable_castLE_eq {α : Type u'} {Ax : Set (L.IntFormula α)}
    {m n : ℕ} (hmn : m = n) {φ : L.IntBoundedFormula α m} (h : Provable Ax φ) :
    Provable Ax (φ.castLE hmn.le) := by subst hmn; simpa using h

private def elimAllTerm {β : Type v'} [DecidableEq β] (l : List β) {n : ℕ} :
    (t : L.Term (β ⊕ Fin n)) → (∀ b ∈ t.varFinsetLeft, b ∈ l) →
      L.Term (Empty ⊕ Fin (l.length + n))
  | .var (.inl b), ht =>
    .var (.inr ⟨l.idxOf b, Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem (ht b (by simp)))
      (Nat.le_add_right _ _)⟩)
  | .var (.inr i), _ => .var (.inr ⟨l.length + i.val, by omega⟩)
  | .func f ts, ht => .func f fun i ↦ elimAllTerm l (ts i) fun b hb ↦ by
    apply ht b; simp only [Term.varFinsetLeft, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨i, hb⟩

private def elimAllFormula {β : Type v'} [DecidableEq β] :
    ∀ (l : List β) {n : ℕ} (φ : L.IntBoundedFormula β n),
      (∀ b ∈ φ.freeVarFinset, b ∈ l) → L.IntBoundedFormula Empty (l.length + n)
  | _, _, .falsum, _ => .falsum
  | l, _, .rel R ts, hφ => .rel R fun i ↦ elimAllTerm l (ts i) fun b hb ↦ by
    apply hφ b; simp only [freeVarFinset_rel, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨i, hb⟩
  | l, _, .and φ₁ φ₂, hφ =>
    (elimAllFormula l φ₁ fun b hb ↦ hφ b (by simp [hb])).and
      (elimAllFormula l φ₂ fun b hb ↦ hφ b (by simp [hb]))
  | l, _, .or φ₁ φ₂, hφ =>
    (elimAllFormula l φ₁ fun b hb ↦ hφ b (by simp [hb])).or
      (elimAllFormula l φ₂ fun b hb ↦ hφ b (by simp [hb]))
  | l, _, .imp φ₁ φ₂, hφ =>
    (elimAllFormula l φ₁ fun b hb ↦ hφ b (by simp [hb])).imp
      (elimAllFormula l φ₂ fun b hb ↦ hφ b (by simp [hb]))
  | l, _, .all φ, hφ => (elimAllFormula l φ fun b hb ↦ hφ b hb).all
  | l, _, .ex φ, hφ => (elimAllFormula l φ fun b hb ↦ hφ b hb).ex

private lemma elimAllTerm_cons {β : Type v'} [DecidableEq β] {b' : β} {l : List β} (hb' : b' ∉ l)
    {n : ℕ} (t : L.Term (β ⊕ Fin n)) (ht : ∀ b ∈ t.varFinsetLeft, b ∈ l)
    (ht' : ∀ b ∈ t.varFinsetLeft, b ∈ b' :: l) :
    elimAllTerm (b' :: l) t ht' = ((elimAllTerm l t ht).liftAt 1 0).relabel
        (Sum.map id (Fin.castLE (by simp only [List.length_cons]; omega))) := by
  induction t with
  | var z =>
    rcases z with b | i
    · have hne : b' ≠ b := fun h ↦ hb' (h ▸ ht b (by simp))
      simp [elimAllTerm, Term.liftAt, List.idxOf_cons_ne _ hne]
    · simp [elimAllTerm, Term.liftAt, Fin.ext_iff]; omega
  | func f ts ih =>
    simp only [elimAllTerm, Term.liftAt, Term.relabel]; congr 1; funext j; exact ih j _ _

private lemma elimAllFormula_cons {β : Type v'} [DecidableEq β] {b' : β} {l : List β}
    (hb' : b' ∉ l) :
    ∀ {n : ℕ} (φ : L.IntBoundedFormula β n) (hφ : ∀ b ∈ φ.freeVarFinset, b ∈ l)
      (hφ' : ∀ b ∈ φ.freeVarFinset, b ∈ b' :: l),
      elimAllFormula (b' :: l) φ hφ' =
        ((elimAllFormula l φ hφ).liftAt 1 0).castLE (by simp only [List.length_cons]; omega)
  | _, .falsum, _, _ => rfl
  | _, .rel R ts, _, _ => by
    simp only [elimAllFormula, liftAt_rel, castLE_rel, Function.comp_def]
    congr 1; funext i; exact elimAllTerm_cons hb' (ts i) _ _
  | _, .and φ₁ φ₂, _, _ => by
    simp only [elimAllFormula, liftAt_and, castLE_and]
    rw [elimAllFormula_cons hb' φ₁ _ _, elimAllFormula_cons hb' φ₂ _ _]
  | _, .or φ₁ φ₂, _, _ => by
    simp only [elimAllFormula, liftAt_or, castLE_or]
    rw [elimAllFormula_cons hb' φ₁ _ _, elimAllFormula_cons hb' φ₂ _ _]
  | _, .imp φ₁ φ₂, _, _ => by
    simp only [elimAllFormula, liftAt_imp, castLE_imp]
    rw [elimAllFormula_cons hb' φ₁ _ _, elimAllFormula_cons hb' φ₂ _ _]
  | _, .all φ, _, _ => by
    simp only [elimAllFormula, liftAt_one_all, castLE_all]
    exact congrArg IntBoundedFormula.all (elimAllFormula_cons hb' φ _ _)
  | _, .ex φ, _, _ => by
    simp only [elimAllFormula, liftAt_one_ex, castLE_ex]
    exact congrArg IntBoundedFormula.ex (elimAllFormula_cons hb' φ _ _)

private lemma provable_of_elimAllFormula_append {β : Type v'} [DecidableEq β] :
    ∀ (l₁ : List β) {l₂ : List β}, l₁.Nodup → List.Disjoint l₁ l₂ →
      ∀ {n : ℕ} {ψ : L.IntBoundedFormula β n} (hψ : ∀ b ∈ ψ.freeVarFinset, b ∈ l₂)
        (hψ' : ∀ b ∈ ψ.freeVarFinset, b ∈ l₁ ++ l₂),
        Provable (∅ : Set (L.IntFormula Empty)) (elimAllFormula (l₁ ++ l₂) ψ hψ') →
          Provable ∅ (elimAllFormula l₂ ψ hψ)
  | [], _, _, _, _, _, hψ, hψ', h => by simpa [elimAllFormula] using h
  | b' :: l₁, l₂, hnd, hdisj, n, ψ, hψ, hψ', h => by
    have hb' : b' ∉ l₁ ++ l₂ := by
      rw [List.mem_append]; push Not
      exact ⟨(List.nodup_cons.mp hnd).1, fun hm ↦ hdisj List.mem_cons_self hm⟩
    have hcov : ∀ b ∈ ψ.freeVarFinset, b ∈ l₁ ++ l₂ :=
      fun b hb ↦ List.mem_append.mpr (.inr (hψ b hb))
    change Provable ∅ (elimAllFormula (b' :: (l₁ ++ l₂)) ψ hψ') at h
    rw [elimAllFormula_cons hb' ψ hcov hψ'] at h
    have h0 : Provable ∅ (((elimAllFormula (l₁ ++ l₂) ψ hcov).liftAt 1 0)) := by
      have hc := provable_castLE_eq (n := (l₁ ++ l₂).length + n + 1)
        (by simp only [List.length_cons, List.length_append]; omega) h
      simpa [castLE_castLE] using hc
    exact provable_of_elimAllFormula_append l₁ (List.nodup_cons.mp hnd).2
      (fun a ha ↦ hdisj (List.mem_cons_of_mem _ ha)) hψ hcov (provable_of_liftAt_one_zero h0)

private lemma elimAllTerm_liftAt {β : Type v'} [DecidableEq β] (l : List β) (m : ℕ) {n : ℕ}
    (t : L.Term (β ⊕ Fin n)) (ht : ∀ b ∈ t.varFinsetLeft, b ∈ l)
    (ht' : ∀ b ∈ (t.liftAt 1 m).varFinsetLeft, b ∈ l) :
    elimAllTerm l (t.liftAt 1 m) ht' = (elimAllTerm l t ht).liftAt 1 (l.length + m) := by
  induction t with
  | var z =>
    rcases z with b | i
    · have hlt : l.idxOf b < l.length + m :=
        Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem (ht b (by simp))) (Nat.le_add_right _ _)
      simp [elimAllTerm, Term.liftAt, hlt]
    · by_cases him : i.val < m
      · simp [elimAllTerm, Term.liftAt, him, show l.length + i.val < l.length + m by omega]
      · simp [elimAllTerm, Term.liftAt, him, show ¬ (l.length + i.val < l.length + m) by omega,
          Fin.ext_iff]; omega
  | func f ts ih =>
    simp only [Term.liftAt, Term.relabel, elimAllTerm]; congr 1; funext j; exact ih j _ _

private lemma elimAllFormula_liftAt {β : Type v'} [DecidableEq β] (l : List β) (m : ℕ) :
    ∀ {n : ℕ} (φ : L.IntBoundedFormula β n) (hφ : ∀ b ∈ φ.freeVarFinset, b ∈ l)
      (hφ' : ∀ b ∈ (φ.liftAt 1 m).freeVarFinset, b ∈ l),
      elimAllFormula l (φ.liftAt 1 m) hφ' = (elimAllFormula l φ hφ).liftAt 1 (l.length + m)
  | _, .falsum, _, _ => rfl
  | _, .rel R ts, _, _ => by
    simp only [liftAt_rel, elimAllFormula]
    congr 1; funext i; exact elimAllTerm_liftAt l m (ts i) _ _
  | _, .and φ₁ φ₂, _, _ => by
    simp only [liftAt_and, elimAllFormula]
    rw [elimAllFormula_liftAt l m φ₁ _ _, elimAllFormula_liftAt l m φ₂ _ _]
  | _, .or φ₁ φ₂, _, _ => by
    simp only [liftAt_or, elimAllFormula]
    rw [elimAllFormula_liftAt l m φ₁ _ _, elimAllFormula_liftAt l m φ₂ _ _]
  | _, .imp φ₁ φ₂, _, _ => by
    simp only [liftAt_imp, elimAllFormula]
    rw [elimAllFormula_liftAt l m φ₁ _ _, elimAllFormula_liftAt l m φ₂ _ _]
  | _, .all φ, _, _ => by
    simp only [liftAt_one_all, elimAllFormula]
    exact congrArg IntBoundedFormula.all (elimAllFormula_liftAt l m φ _ _)
  | _, .ex φ, _, _ => by
    simp only [liftAt_one_ex, elimAllFormula]
    exact congrArg IntBoundedFormula.ex (elimAllFormula_liftAt l m φ _ _)

private lemma elimAllTerm_relabel_castLE {β : Type v'} [DecidableEq β] (l : List β) {k n : ℕ}
    (hk : k ≤ n) (u : L.Term (β ⊕ Fin k)) (hu : ∀ b ∈ u.varFinsetLeft, b ∈ l)
    (hu' : ∀ b ∈ (u.relabel (Sum.map id (Fin.castLE hk))).varFinsetLeft, b ∈ l) :
    elimAllTerm l (u.relabel (Sum.map id (Fin.castLE hk))) hu' =
      (elimAllTerm l u hu).relabel
        (Sum.map id (Fin.castLE (Nat.add_le_add_left hk l.length))) := by
  induction u with
  | var w => rcases w with b | q <;> simp [elimAllTerm]
  | func f us ih => simp only [Term.relabel, elimAllTerm]; congr 1; funext j; exact ih j _ _

private lemma elimAllTerm_substIdx {β : Type v'} [DecidableEq β] (l : List β) {k n : ℕ}
    (hk : k ≤ n) (u : L.Term (β ⊕ Fin k)) (s : L.Term (β ⊕ Fin (n + 1)))
    (hu : ∀ b ∈ u.varFinsetLeft, b ∈ l) (hs : ∀ b ∈ s.varFinsetLeft, b ∈ l)
    (hsu : ∀ b ∈ (s.subst (substIdxVar hk u)).varFinsetLeft, b ∈ l) :
    elimAllTerm l (s.subst (substIdxVar hk u)) hsu =
      (elimAllTerm l s hs).subst
        (substIdxVar (Nat.add_le_add_left hk l.length) (elimAllTerm l u hu)) := by
  induction s with
  | var z =>
    rcases z with b | i
    · have hlt : l.idxOf b < l.length + k :=
        Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem (hs b (by simp))) (Nat.le_add_right _ _)
      simp [elimAllTerm, substIdxVar_inl', substIdxVar_inr', hlt]
    · by_cases hik : i.val < k
      · simp [elimAllTerm, substIdxVar_inr', hik, show l.length + i.val < l.length + k by omega]
      · by_cases hiEq : i.val = k
        · simp only [Term.subst, substIdxVar_inr', ↓reduceDIte, hiEq, elimAllTerm, lt_irrefl]
          exact elimAllTerm_relabel_castLE l hk u hu _
        · have hnot : ¬ (l.length + i.val < l.length + k) := by omega
          have hne : l.length + i.val ≠ l.length + k := by omega
          simp only [Term.subst, substIdxVar_inr', hik, ↓reduceDIte, hiEq, elimAllTerm, hnot, hne]
          congr 2; ext; simp only; omega
  | func f ts ih => simp only [Term.subst, elimAllTerm]; congr 1; funext j; exact ih j _ _

private lemma elimAllFormula_substIdx {β : Type v'} [DecidableEq β] (l : List β) :
    ∀ {k n : ℕ} (hk : k ≤ n) (θ : L.IntBoundedFormula β (n + 1)) (u : L.Term (β ⊕ Fin k))
      (hθ : ∀ b ∈ θ.freeVarFinset, b ∈ l) (hu : ∀ b ∈ u.varFinsetLeft, b ∈ l)
      (hθu : ∀ b ∈ (θ.substIdx hk u).freeVarFinset, b ∈ l),
      elimAllFormula l (θ.substIdx hk u) hθu =
        (elimAllFormula l θ hθ).substIdx (Nat.add_le_add_left hk l.length) (elimAllTerm l u hu)
  | _, _, _, .falsum, _, _, _, _ => by simp [elimAllFormula]
  | _, _, hk, .rel R ts, u, _, _, _ => by
    simp only [substIdx_rel, elimAllFormula]; congr 1; funext i
    exact elimAllTerm_substIdx l hk u (ts i) _ _ _
  | _, _, hk, .and θ₁ θ₂, u, _, _, _ => by
    simp only [substIdx_and, elimAllFormula]
    rw [elimAllFormula_substIdx l hk θ₁ u _ _ _, elimAllFormula_substIdx l hk θ₂ u _ _ _]
  | _, _, hk, .or θ₁ θ₂, u, _, _, _ => by
    simp only [substIdx_or, elimAllFormula]
    rw [elimAllFormula_substIdx l hk θ₁ u _ _ _, elimAllFormula_substIdx l hk θ₂ u _ _ _]
  | _, _, hk, .imp θ₁ θ₂, u, _, _, _ => by
    simp only [substIdx_imp, elimAllFormula]
    rw [elimAllFormula_substIdx l hk θ₁ u _ _ _, elimAllFormula_substIdx l hk θ₂ u _ _ _]
  | _, _, hk, .all θ, u, _, _, _ => by
    simp only [substIdx_all, elimAllFormula]
    exact congrArg _ (elimAllFormula_substIdx l (hk.trans (Nat.le_succ _)) θ u _ _ _)
  | _, _, hk, .ex θ, u, _, _, _ => by
    simp only [substIdx_ex, elimAllFormula]
    exact congrArg _ (elimAllFormula_substIdx l (hk.trans (Nat.le_succ _)) θ u _ _ _)

private lemma elimAllTerm_rot_abstractIdx {β : Type v'} [DecidableEq β]
    (x₀ : β) {l : List β} (hx₀ : x₀ ∉ l) (n : ℕ) (π : Equiv.Perm (Fin (l.length + 1 + n)))
    (h0 : π ⟨0, by omega⟩ = ⟨l.length, by omega⟩)
    (hj : ∀ (j : ℕ) (_hjl : j < l.length), π ⟨j + 1, by omega⟩ = ⟨j, by omega⟩)
    (hi : ∀ i : Fin n, π ⟨l.length + 1 + i.val, by omega⟩ = ⟨l.length + 1 + i.val, by omega⟩)
    (t : L.Term (β ⊕ Fin n)) (ht : ∀ b ∈ t.varFinsetLeft, b ∈ x₀ :: l)
    (hta : ∀ b ∈ (t.relabel (abstractIdxVar (Nat.zero_le n) x₀)).varFinsetLeft, b ∈ l) :
    ((elimAllTerm (x₀ :: l) t ht).relabel (Sum.map id π)).relabel
        (Sum.map id (Fin.castLE (by omega))) =
      elimAllTerm l (t.relabel (abstractIdxVar (Nat.zero_le n) x₀)) hta := by
  induction t with
  | var z =>
    rcases z with b | i
    · by_cases hb : b = x₀
      · subst hb
        simp only [elimAllTerm, List.idxOf_cons_self, Term.relabel, Sum.map_inr,
          abstractIdxVar_inl', ↓reduceIte]
        congr 2; ext; simpa using congrArg Fin.val h0
      · have hbl : b ∈ l := (List.mem_cons.mp (ht b (by simp))).resolve_left hb
        have hj' := congrArg Fin.val (hj (l.idxOf b) (List.idxOf_lt_length_of_mem hbl))
        simp only [elimAllTerm, List.idxOf_cons_ne _ (Ne.symm hb), Term.relabel, Sum.map_inr,
          abstractIdxVar_inl', hb, ↓reduceIte]
        congr 2; ext; simpa using hj'
    · simp only [elimAllTerm, List.length_cons, Term.relabel, Sum.map_inr,
        abstractIdxVar_inr', Nat.not_lt_zero, ↓reduceDIte]
      congr 2; ext; simpa [Nat.add_assoc, Nat.add_comm 1 i.val] using congrArg Fin.val (hi i)
  | func f us ih => simp only [elimAllTerm, Term.relabel]; congr 1; funext j; exact ih j _ _

private lemma extendPerm_lt {m : ℕ} (π : Equiv.Perm (Fin m)) {a b : ℕ}
    (ha : a < m) (hb : b < m) (h : π ⟨a, ha⟩ = ⟨b, hb⟩) :
    extendPerm π ⟨a, Nat.lt_succ_of_lt ha⟩ = ⟨b, Nat.lt_succ_of_lt hb⟩ := by
  rw [show (⟨a, Nat.lt_succ_of_lt ha⟩ : Fin (m + 1)) = (⟨a, ha⟩ : Fin m).castSucc from rfl,
    extendPerm_castSucc, h]; rfl

private lemma extendPerm_add {m n : ℕ} (π : Equiv.Perm (Fin (m + n)))
    (hi : ∀ i : Fin n, π ⟨m + i.val, by omega⟩ = ⟨m + i.val, by omega⟩) (i : Fin (n + 1)) :
    extendPerm π ⟨m + i.val, by omega⟩ = ⟨m + i.val, by omega⟩ := by
  refine Fin.lastCases ?_ (fun q ↦ ?_) i
  · simp only [Fin.val_last, show (⟨m + n, by omega⟩ : Fin (m + (n + 1))) =
      Fin.last (m + n) from rfl]; ext; simp [extendPerm_last]
  · rw [show (⟨m + q.castSucc.val, by omega⟩ : Fin (m + (n + 1))) =
      (⟨m + q.val, by omega⟩ : Fin (m + n)).castSucc from rfl, extendPerm_castSucc, hi q]

private lemma elimAllFormula_rot_abstractIdx {β : Type v'} [DecidableEq β]
    (x₀ : β) {l : List β} (hx₀ : x₀ ∉ l) :
    ∀ (n : ℕ) (π : Equiv.Perm (Fin (l.length + 1 + n)))
      (_h0 : π ⟨0, by omega⟩ = ⟨l.length, by omega⟩)
      (_hj : ∀ (j : ℕ) (_hjl : j < l.length), π ⟨j + 1, by omega⟩ = ⟨j, by omega⟩)
      (_hi : ∀ i : Fin n, π ⟨l.length + 1 + i.val, by omega⟩ = ⟨l.length + 1 + i.val, by omega⟩)
      (φ : L.IntBoundedFormula β n) (hφ : ∀ b ∈ φ.freeVarFinset, b ∈ x₀ :: l)
      (hφa : ∀ b ∈ (φ.abstractIdx (Nat.zero_le n) x₀).freeVarFinset, b ∈ l),
      (permBound π (elimAllFormula (x₀ :: l) φ hφ)).castLE (by omega) =
        elimAllFormula l (φ.abstractIdx (Nat.zero_le n) x₀) hφa
  | _, _, _, _, _, .falsum, _, _ => rfl
  | n, π, h0, hj, hi, .rel R ts, _, _ => by
    simp only [elimAllFormula, permBound_rel, castLE_rel, abstractIdx_rel', Function.comp_def]
    congr 1; funext p; exact elimAllTerm_rot_abstractIdx x₀ hx₀ n π h0 hj hi (ts p) _ _
  | n, π, h0, hj, hi, .and φ₁ φ₂, _, _ => by
    simp only [elimAllFormula, permBound_and, castLE_and, abstractIdx_and']
    rw [elimAllFormula_rot_abstractIdx x₀ hx₀ n π h0 hj hi φ₁ _ _,
      elimAllFormula_rot_abstractIdx x₀ hx₀ n π h0 hj hi φ₂ _ _]
  | n, π, h0, hj, hi, .or φ₁ φ₂, _, _ => by
    simp only [elimAllFormula, permBound_or, castLE_or, abstractIdx_or']
    rw [elimAllFormula_rot_abstractIdx x₀ hx₀ n π h0 hj hi φ₁ _ _,
      elimAllFormula_rot_abstractIdx x₀ hx₀ n π h0 hj hi φ₂ _ _]
  | n, π, h0, hj, hi, .imp φ₁ φ₂, _, _ => by
    simp only [elimAllFormula, permBound_imp, castLE_imp, abstractIdx_imp']
    rw [elimAllFormula_rot_abstractIdx x₀ hx₀ n π h0 hj hi φ₁ _ _,
      elimAllFormula_rot_abstractIdx x₀ hx₀ n π h0 hj hi φ₂ _ _]
  | n, π, h0, hj, hi, .all φ, _, _ => by
    simp only [elimAllFormula, permBound_all, castLE_all, abstractIdx_all']
    refine congrArg _ (elimAllFormula_rot_abstractIdx x₀ hx₀ (n + 1)
      (extendPerm π) (extendPerm_lt π _ _ h0) (fun j hjl ↦ extendPerm_lt π _ _ (hj j hjl))
      (extendPerm_add π hi) φ _ _)
  | n, π, h0, hj, hi, .ex φ, _, _ => by
    simp only [elimAllFormula, permBound_ex, castLE_ex, abstractIdx_ex']
    refine congrArg _ (elimAllFormula_rot_abstractIdx x₀ hx₀ (n + 1)
      (extendPerm π) (extendPerm_lt π _ _ h0) (fun j hjl ↦ extendPerm_lt π _ _ (hj j hjl))
      (extendPerm_add π hi) φ _ _)

private def insertErasePerm (m j : ℕ) (hj : j < m) : Equiv.Perm (Fin m) where
  toFun k :=
    if k.val < j then k else if hk : k.val = m - 1 then ⟨j, hj⟩ else ⟨k.val + 1, by omega⟩
  invFun i :=
    if i.val < j then i else if hi : i.val = j then ⟨m - 1, by omega⟩ else ⟨i.val - 1, by omega⟩
  left_inv k := by ext; dsimp only; split_ifs <;> dsimp only at * <;> simp_all <;> omega
  right_inv i := by ext; dsimp only; split_ifs <;> dsimp only at * <;> simp_all <;> omega

private lemma idxOf_erase_lt {β : Type*} [DecidableEq β] {x₀ v : β} {l : List β}
    (hnd : l.Nodup) (hx₀ : x₀ ∈ l) (hv : v ∈ l) (hne : v ≠ x₀) :
    (l.erase x₀).idxOf v = if l.idxOf v < l.idxOf x₀ then l.idxOf v else l.idxOf v - 1 := by
  induction l with
  | nil => simp at hv
  | cons a t ih =>
    rcases eq_or_ne a x₀ with rfl | hax
    · simp [List.erase_cons_head, List.idxOf_cons_ne _ hne.symm]
    · obtain ⟨hat, hnt⟩ := List.nodup_cons.mp hnd
      have hx₀t : x₀ ∈ t := (List.mem_cons.mp hx₀).resolve_left hax.symm
      rw [List.erase_cons, ite_eq_right (by simpa [beq_iff_eq] using hax)]
      by_cases hva : v = a
      · subst hva; simp [List.idxOf_cons_self]
      · have hvt : v ∈ t := (List.mem_cons.mp hv).resolve_left hva
        have hidxne : t.idxOf v ≠ t.idxOf x₀ := (List.idxOf_inj hvt).not.mpr hne
        rw [List.idxOf_cons_ne _ (Ne.symm hva), List.idxOf_cons_ne _ (Ne.symm hva),
          List.idxOf_cons_ne _ hax, ih hnt hx₀t hvt]
        split_ifs <;> simp <;> omega

private lemma elimAllTerm_insertErase {β : Type v'} [DecidableEq β] {x₀ : β} {l : List β}
    (hnd : l.Nodup) (hx₀ : x₀ ∈ l) (n : ℕ) (π : Equiv.Perm (Fin (l.length + n)))
    (hl : ∀ (v : β) (hv : v ∈ l) (hne : v ≠ x₀),
      π ⟨(l.erase x₀).idxOf v, by
        have := List.idxOf_lt_length_of_mem ((List.mem_erase_of_ne hne).mpr hv)
        have hlen := List.length_erase_of_mem hx₀; omega⟩ =
      ⟨l.idxOf v, Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem hv) (Nat.le_add_right _ _)⟩)
    (hi : ∀ i : Fin n, π ⟨l.length + i.val, by omega⟩ = ⟨l.length + i.val, by omega⟩)
    (t : L.Term (β ⊕ Fin n)) (ht' : ∀ b ∈ t.varFinsetLeft, b ∈ l.erase x₀)
    (ht : ∀ b ∈ t.varFinsetLeft, b ∈ l) :
    (((elimAllTerm (l.erase x₀) t ht').liftAt 1 (l.erase x₀).length).relabel
        (Sum.map id (Fin.castLE (by
          have hlen := List.length_erase_of_mem hx₀
          have hpos := List.length_pos_of_mem hx₀; omega)))).relabel (Sum.map id π) =
      elimAllTerm l t ht := by
  have hlen := List.length_erase_of_mem hx₀
  have hpos := List.length_pos_of_mem hx₀
  induction t with
  | var z =>
    rcases z with b | i
    · have hb' : b ∈ l.erase x₀ := ht' b (by simp)
      have hlt : (l.erase x₀).idxOf b < (l.erase x₀).length := List.idxOf_lt_length_of_mem hb'
      have hl' := congrArg Fin.val
        (hl b (List.mem_of_mem_erase hb') (fun h ↦ hnd.not_mem_erase (h ▸ hb')))
      simp only [elimAllTerm, Term.liftAt, Term.relabel, Sum.map_inr, hlt, ↓reduceIte]
      congr 2; ext; simpa using hl'
    · have hnot : ¬ ((l.erase x₀).length + i.val < (l.erase x₀).length) := by omega
      have hilt := i.isLt
      simp only [elimAllTerm, Term.liftAt, Term.relabel, Sum.map_inr, hnot, ↓reduceIte]; congr 2
      have harg : (Fin.castLE (show (l.erase x₀).length + n + 1 ≤ l.length + n by omega)
          (Fin.addNat (⟨(l.erase x₀).length + i.val, by omega⟩ :
            Fin ((l.erase x₀).length + n)) 1) : Fin (l.length + n)) =
          ⟨l.length + i.val, by omega⟩ := Fin.ext (by simp; omega)
      rw [harg, hi i]
  | func f us ih =>
    simp only [elimAllTerm, Term.liftAt, Term.relabel]; congr 1; funext j; exact ih j _ _

private lemma elimAllFormula_insertErase {β : Type v'} [DecidableEq β] {x₀ : β} {l : List β}
    (hnd : l.Nodup) (hx₀ : x₀ ∈ l) :
    ∀ (n : ℕ) (π : Equiv.Perm (Fin (l.length + n)))
      (_hl : ∀ (v : β) (hv : v ∈ l) (hne : v ≠ x₀),
        π ⟨(l.erase x₀).idxOf v, by
          have := List.idxOf_lt_length_of_mem ((List.mem_erase_of_ne hne).mpr hv)
          have hlen := List.length_erase_of_mem hx₀; omega⟩ =
        ⟨l.idxOf v, Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem hv) (Nat.le_add_right _ _)⟩)
      (_hi : ∀ i : Fin n, π ⟨l.length + i.val, by omega⟩ = ⟨l.length + i.val, by omega⟩)
      (φ : L.IntBoundedFormula β n) (hφ' : ∀ b ∈ φ.freeVarFinset, b ∈ l.erase x₀)
      (hφ : ∀ b ∈ φ.freeVarFinset, b ∈ l),
      permBound π (((elimAllFormula (l.erase x₀) φ hφ').liftAt 1 (l.erase x₀).length).castLE (by
          have hlen := List.length_erase_of_mem hx₀
          have hpos := List.length_pos_of_mem hx₀; omega)) = elimAllFormula l φ hφ
  | _, _, _, _, .falsum, _, _ => rfl
  | n, π, hl, hi, .rel R ts, _, _ => by
    simp only [elimAllFormula, liftAt_rel, castLE_rel, permBound_rel, Function.comp_def]
    congr 1; funext p; exact elimAllTerm_insertErase hnd hx₀ n π hl hi (ts p) _ _
  | n, π, hl, hi, .and φ₁ φ₂, _, _ => by
    simp only [elimAllFormula, liftAt_and, castLE_and, permBound_and]
    rw [elimAllFormula_insertErase hnd hx₀ n π hl hi φ₁ _ _,
      elimAllFormula_insertErase hnd hx₀ n π hl hi φ₂ _ _]
  | n, π, hl, hi, .or φ₁ φ₂, _, _ => by
    simp only [elimAllFormula, liftAt_or, castLE_or, permBound_or]
    rw [elimAllFormula_insertErase hnd hx₀ n π hl hi φ₁ _ _,
      elimAllFormula_insertErase hnd hx₀ n π hl hi φ₂ _ _]
  | n, π, hl, hi, .imp φ₁ φ₂, _, _ => by
    simp only [elimAllFormula, liftAt_imp, castLE_imp, permBound_imp]
    rw [elimAllFormula_insertErase hnd hx₀ n π hl hi φ₁ _ _,
      elimAllFormula_insertErase hnd hx₀ n π hl hi φ₂ _ _]
  | n, π, hl, hi, .all φ, _, _ => by
    simp only [elimAllFormula, liftAt_one_all, castLE_all, permBound_all]
    refine congrArg IntBoundedFormula.all (elimAllFormula_insertErase hnd hx₀ (n + 1) (extendPerm π)
      (fun v hv hne ↦ extendPerm_lt π _ _ (hl v hv hne)) (extendPerm_add π hi) φ _ _)
  | n, π, hl, hi, .ex φ, _, _ => by
    simp only [elimAllFormula, liftAt_one_ex, castLE_ex, permBound_ex]
    refine congrArg IntBoundedFormula.ex (elimAllFormula_insertErase hnd hx₀ (n + 1) (extendPerm π)
      (fun v hv hne ↦ extendPerm_lt π _ _ (hl v hv hne)) (extendPerm_add π hi) φ _ _)

private lemma freshDiffFinset {β : Type*} (S : Finset β) (l : List β) :
    ∃ l₁ : List β, l₁.Nodup ∧ List.Disjoint l₁ l ∧ ∀ b ∈ S, b ∈ l₁ ++ l := by
  classical
  let S' : Finset β := S.filter (fun b ↦ b ∉ l)
  refine ⟨S'.toList, Finset.nodup_toList _, fun b hb₁ hbl ↦
    (Finset.mem_filter.mp (Finset.mem_toList.mp hb₁)).2 hbl, fun b hb ↦ ?_⟩
  by_cases hbl : b ∈ l
  · exact List.mem_append.mpr (.inr hbl)
  · exact List.mem_append.mpr (.inl (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hb, hbl⟩)))

private lemma varFinsetLeft_subst_substIdxVar {α : Type u'} [DecidableEq α] {k n : ℕ} (hk : k ≤ n)
    (u : L.Term (α ⊕ Fin k)) (t : L.Term (α ⊕ Fin (n + 1))) :
    (t.subst (substIdxVar hk u)).varFinsetLeft ⊆ t.varFinsetLeft ∪ u.varFinsetLeft := by
  induction t with
  | var z =>
    rcases z with a | i
    · simp only [Term.subst, substIdxVar_inl', Term.varFinsetLeft, Finset.singleton_subset_iff]
      exact Finset.mem_union_left _ (Finset.mem_singleton_self a)
    · simp only [Term.subst, substIdxVar_inr']
      split_ifs
      · simp [Term.varFinsetLeft]
      · intro a ha
        have hsub : ∀ {β γ : Type} (g : β → γ) (s : L.Term (α ⊕ β)),
            (s.relabel (Sum.map id g)).varFinsetLeft = s.varFinsetLeft := by
          intro β γ g s; induction s with
          | var w => rcases w with b | j <;> simp [Term.varFinsetLeft]
          | func _ _ ih => ext b; simp [Term.varFinsetLeft, ih]
        rw [hsub (Fin.castLE hk) u] at ha; exact Finset.mem_union_right _ ha
      · simp [Term.varFinsetLeft]
  | func f ts ih =>
    intro a ha; simp only [Term.subst, Term.varFinsetLeft, Finset.mem_biUnion, Finset.mem_univ,
      true_and] at ha; rcases ha with ⟨i, hi⟩
    rcases Finset.mem_union.mp (ih i hi) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩)
    · exact Finset.mem_union_right _ h

private lemma union_sub_right {α : Type*} [DecidableEq α] {A B C D E : Finset α}
    (h₁ : A ⊆ B ∪ D) (h₂ : C ⊆ E ∪ D) : A ∪ C ⊆ (B ∪ E) ∪ D := Finset.union_subset
  (h₁.trans (Finset.union_subset_union_left Finset.subset_union_left))
  (h₂.trans (Finset.union_subset_union_left Finset.subset_union_right))

private lemma freeVarFinset_substIdx_subset_local {α : Type u'} [DecidableEq α] {k : ℕ} :
    ∀ {n : ℕ} (hk : k ≤ n) (φ : L.IntBoundedFormula α (n + 1)) (u : L.Term (α ⊕ Fin k)),
      (φ.substIdx hk u).freeVarFinset ⊆ φ.freeVarFinset ∪ u.varFinsetLeft
  | _, _, .falsum, _ => by simp [substIdx_falsum]
  | _, hk, .rel _ ts, u => fun a ha ↦ by
    simp only [substIdx_rel, freeVarFinset_rel, Finset.mem_biUnion, Finset.mem_univ,
      true_and] at ha; rcases ha with ⟨i, hi⟩
    rcases Finset.mem_union.mp (varFinsetLeft_subst_substIdxVar hk u (ts i) hi) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩)
    · exact Finset.mem_union_right _ h
  | _, hk, .and φ₁ φ₂, u => by
    simpa [substIdx_and] using union_sub_right
      (freeVarFinset_substIdx_subset_local hk φ₁ u) (freeVarFinset_substIdx_subset_local hk φ₂ u)
  | _, hk, .or φ₁ φ₂, u => by
    simpa [substIdx_or] using union_sub_right
      (freeVarFinset_substIdx_subset_local hk φ₁ u) (freeVarFinset_substIdx_subset_local hk φ₂ u)
  | _, hk, .imp φ₁ φ₂, u => by
    simpa [substIdx_imp] using union_sub_right
      (freeVarFinset_substIdx_subset_local hk φ₁ u) (freeVarFinset_substIdx_subset_local hk φ₂ u)
  | _, hk, .all φ, u => by
    simpa [substIdx_all] using freeVarFinset_substIdx_subset_local (hk.trans (Nat.le_succ _)) φ u
  | _, hk, .ex φ, u => by
    simpa [substIdx_ex] using freeVarFinset_substIdx_subset_local (hk.trans (Nat.le_succ _)) φ u

private lemma provable_elimAllFormula {β : Type v'} [inst₀ : DecidableEq β] :
    ∀ {n : ℕ} {ψ : L.IntBoundedFormula β n}, Provable (∅ : Set (L.IntFormula β)) ψ →
      ∀ (l : List β), l.Nodup → (hcov : ∀ b ∈ ψ.freeVarFinset, b ∈ l) →
        Provable (∅ : Set (L.IntFormula Empty)) (elimAllFormula l ψ hcov)
  | _, _, .hyp hm, _, _, _ => False.elim (Set.notMem_empty _ hm)
  | _, _, .mp (φ := φ₁) (ψ := φ₂) h₁₂ h₁, l, hnd, hcov => by
    obtain ⟨l₁, hnd₁, hdisj, hcov₁⟩ := freshDiffFinset φ₁.freeVarFinset l
    have hnd' : (l₁ ++ l).Nodup :=
      List.nodup_append.mpr ⟨hnd₁, hnd, fun a ha b hb hab ↦ hdisj ha (hab ▸ hb)⟩
    have hcov₂ : ∀ b ∈ φ₂.freeVarFinset, b ∈ l₁ ++ l :=
      fun b hb ↦ List.mem_append.mpr (.inr (hcov b hb))
    have h12 := provable_elimAllFormula h₁₂ (l₁ ++ l) hnd'
      fun b hb ↦ Or.elim (Finset.mem_union.mp hb) (hcov₁ b) (hcov₂ b)
    exact provable_of_elimAllFormula_append l₁ hnd₁ hdisj hcov hcov₂
      (.mp h12 (provable_elimAllFormula h₁ (l₁ ++ l) hnd' hcov₁))
  | _, _, .gen h, l, hnd, hcov => .gen (provable_elimAllFormula h l hnd hcov)
  | _, _, @Provable.genFree _ _ _ inst x₀ ξ h, l, hnd, hcov => by
    obtain rfl : inst = inst₀ := Subsingleton.elim _ _
    have hgen_fresh : ∀ {l₀ : List β}, l₀.Nodup → x₀ ∉ l₀ →
        (hcov₀ : ∀ b ∈ (ξ.abstractVar x₀).freeVarFinset, b ∈ l₀) →
        Provable (∅ : Set (L.IntFormula Empty))
          (elimAllFormula l₀ (ξ.abstractVar x₀) hcov₀).all := by
      intro l₀ hnd₀ hx₀ hcov₀
      have hξcov : ∀ b ∈ ξ.freeVarFinset, b ∈ x₀ :: l₀ := fun b hb ↦ by
        by_cases hb' : b = x₀
        · exact hb' ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hcov₀ b (by simp [hb, hb']))
      have ih := provable_elimAllFormula h (x₀ :: l₀) (List.nodup_cons.mpr ⟨hx₀, hnd₀⟩) hξcov
      have heq := elimAllFormula_rot_abstractIdx x₀ hx₀ 0 (rotLastPerm l₀.length)
        (by ext; simp [rotLastPerm]) (fun j _ ↦ by simp [rotLastPerm]) (fun i ↦ Fin.elim0 i)
        ξ hξcov hcov₀
      exact .gen (heq ▸ provable_castLE_eq (n := l₀.length + 1) rfl
        (provable_permBound (rotLastPerm l₀.length) ih))
    by_cases hx₀ : x₀ ∈ l
    · let l' := l.erase x₀
      have hcov_a : ∀ b ∈ (ξ.abstractVar x₀).freeVarFinset, b ∈ l' := fun b hb ↦
        (List.mem_erase_of_ne fun (heq : b = x₀) ↦
          notMem_freeVarFinset_abstractVar x₀ ξ (heq ▸ hb)).mpr (hcov b hb)
      have h1 := hgen_fresh (hnd.erase x₀) hnd.not_mem_erase hcov_a
      have hlen : l'.length = l.length - 1 := List.length_erase_of_mem hx₀
      have hpos : 0 < l.length := List.length_pos_of_mem hx₀
      let τ := insertErasePerm l.length (l.idxOf x₀) (List.idxOf_lt_length_of_mem hx₀)
      have hperm := provable_permBound τ (provable_castLE_eq (by rw [hlen]; omega) (.weaken h1))
      have heq2 := elimAllFormula_insertErase hnd hx₀ 0 τ
        (fun v hv hne ↦ by
          have hidx := idxOf_erase_lt hnd hx₀ hv hne
          have hvl := List.idxOf_lt_length_of_mem hv; have hxl := List.idxOf_lt_length_of_mem hx₀
          have : (⟨l'.idxOf v, by
              have hmem : v ∈ l' := (List.mem_erase_of_ne hne).mpr hv
              have := List.idxOf_lt_length_of_mem hmem; omega⟩ : Fin l.length) =
              ⟨if l.idxOf v < l.idxOf x₀ then l.idxOf v else l.idxOf v - 1,
                by split_ifs <;> omega⟩ := Fin.ext hidx
          rw [this]; dsimp only [τ, insertErasePerm]; split_ifs with hlt
          · simp [hlt]
          · have hne_idx : l.idxOf v ≠ l.idxOf x₀ := (List.idxOf_inj hv).not.mpr hne
            simp [show ¬ (l.idxOf v - 1 < l.idxOf x₀) by omega,
              show l.idxOf v - 1 ≠ l.length - 1 by omega, Fin.ext_iff]; omega)
        (fun i ↦ Fin.elim0 i) (ξ.abstractVar x₀).all hcov_a hcov
      change permBound τ
        (((elimAllFormula l' (ξ.abstractVar x₀) hcov_a).all.liftAt 1 l'.length).castLE _) = _
        at heq2
      exact heq2 ▸ hperm
    · exact hgen_fresh hnd hx₀ hcov
  | _, _, .weaken (n := m) (φ := φ) h, l, hnd, hcov => by
    have hφcov : ∀ b ∈ φ.freeVarFinset, b ∈ l := fun b hb ↦ hcov b (by simpa using hb)
    rw [elimAllFormula_liftAt l m φ hφcov hcov]
    exact .weaken (provable_elimAllFormula h l hnd hφcov)
  | _, _, .propI1 _ _, _, _, _ => .propI1 _ _ | _, _, .propI2 _ _ _, _, _, _ => .propI2 _ _ _
  | _, _, .propC1 _ _, _, _, _ => .propC1 _ _ | _, _, .propC2 _ _, _, _, _ => .propC2 _ _
  | _, _, .propC3 _ _, _, _, _ => .propC3 _ _ | _, _, .propD1 _ _, _, _, _ => .propD1 _ _
  | _, _, .propD2 _ _, _, _, _ => .propD2 _ _ | _, _, .propD3 _ _ _, _, _, _ => .propD3 _ _ _
  | _, _, .propEFQ _, _, _, _ => .propEFQ _
  | _, _, .allInst (n := m) θ t, l, hnd, hcov => by
    obtain ⟨l₁, hnd₁, hdisj, ht'⟩ := freshDiffFinset t.varFinsetLeft l
    have hθ' : ∀ b ∈ θ.freeVarFinset, b ∈ l₁ ++ l := fun b hb ↦ by simp [hcov b (by simp [hb])]
    have hcov' : ∀ b ∈ (θ.all.imp (θ.substLast t)).freeVarFinset, b ∈ l₁ ++ l :=
      fun b hb ↦ List.mem_append.mpr (.inr (hcov b hb))
    have hθt : ∀ b ∈ (θ.substIdx le_rfl t).freeVarFinset, b ∈ l₁ ++ l := fun b hb ↦
      (Finset.mem_union.mp (freeVarFinset_substIdx_subset_local le_rfl θ t hb)).elim (hθ' b) (ht' b)
    exact provable_of_elimAllFormula_append l₁ hnd₁ hdisj hcov hcov' (by
      change Provable ∅ ((elimAllFormula (l₁ ++ l) θ hθ').all.imp
        (elimAllFormula (l₁ ++ l) (θ.substIdx le_rfl t) hθt))
      rw [elimAllFormula_substIdx (l₁ ++ l) le_rfl θ t hθ' ht' hθt]; exact .allInst _ _)
  | _, _, .allDist _ _, _, _, _ => .allDist _ _
  | _, _, .allVac (n := m) θ, l, _, hcov => by
    change Provable ∅ ((elimAllFormula l θ _).imp (elimAllFormula l (θ.liftAt 1 m) _).all)
    rw [elimAllFormula_liftAt l m θ (fun b hb ↦ hcov b (by simp [hb])) _]; exact .allVac _
  | _, _, .allNonempty (n := m) θ, l, _, hcov => by
    change Provable ∅ ((elimAllFormula l (θ.liftAt 1 m) _).all.imp (elimAllFormula l θ _))
    rw [elimAllFormula_liftAt l m θ (fun b hb ↦ hcov b (by simp [hb])) _]; exact .allNonempty _
  | _, _, .exIntro (n := m) θ t, l, hnd, hcov => by
    obtain ⟨l₁, hnd₁, hdisj, ht'⟩ := freshDiffFinset t.varFinsetLeft l
    have hθ' : ∀ b ∈ θ.freeVarFinset, b ∈ l₁ ++ l := fun b hb ↦ by simp [hcov b (by simp [hb])]
    have hcov' : ∀ b ∈ ((θ.substLast t).imp θ.ex).freeVarFinset, b ∈ l₁ ++ l :=
      fun b hb ↦ List.mem_append.mpr (.inr (hcov b hb))
    have hθt : ∀ b ∈ (θ.substIdx le_rfl t).freeVarFinset, b ∈ l₁ ++ l := fun b hb ↦
      (Finset.mem_union.mp (freeVarFinset_substIdx_subset_local le_rfl θ t hb)).elim (hθ' b) (ht' b)
    exact provable_of_elimAllFormula_append l₁ hnd₁ hdisj hcov hcov' (by
      change Provable ∅ ((elimAllFormula (l₁ ++ l) (θ.substIdx le_rfl t) hθt).imp
        (elimAllFormula (l₁ ++ l) θ hθ').ex)
      rw [elimAllFormula_substIdx (l₁ ++ l) le_rfl θ t hθ' ht' hθt]; exact .exIntro _ _)
  | _, _, .exElim (n := m) φ ψ, l, _, hcov => by
    change Provable ∅ (((elimAllFormula l φ _).imp (elimAllFormula l (ψ.liftAt 1 m) _)).all.imp
      ((elimAllFormula l φ _).ex.imp (elimAllFormula l ψ _)))
    rw [elimAllFormula_liftAt l m ψ (fun b hb ↦ hcov b (by simp [hb])) _]; exact .exElim _ _

private lemma relabel_castLE {α : Type u'} {β : Type v'} (g : α → β) :
    ∀ {a b : ℕ} (hab : a ≤ b) (ψ : L.IntBoundedFormula α a),
      (ψ.castLE hab).relabel g = (ψ.relabel g).castLE hab
  | _, _, _, .falsum => rfl
  | _, _, _, .rel _ _ => by
    simp only [castLE_rel, relabel_rel]; congr 1; funext i
    simp only [Function.comp_apply, Term.relabel_relabel]; congr 1; funext z; cases z <;> rfl
  | _, _, hab, .and ψ₁ ψ₂ => by simp [relabel_castLE g hab ψ₁, relabel_castLE g hab ψ₂]
  | _, _, hab, .or ψ₁ ψ₂ => by simp [relabel_castLE g hab ψ₁, relabel_castLE g hab ψ₂]
  | _, _, hab, .imp ψ₁ ψ₂ => by simp [relabel_castLE g hab ψ₁, relabel_castLE g hab ψ₂]
  | _, _, hab, .all ψ => by simp [relabel_castLE g (Nat.add_le_add_right hab 1) ψ]
  | _, _, hab, .ex ψ => by simp [relabel_castLE g (Nat.add_le_add_right hab 1) ψ]

private lemma relabel_liftAt {α : Type u'} {β : Type v'} (g : α → β) :
    ∀ {n : ℕ} (n' m : ℕ) (φ : L.IntBoundedFormula α n),
      (φ.liftAt n' m).relabel g = (φ.relabel g).liftAt n' m
  | _, _, _, .falsum => rfl
  | _, _, _, .rel _ _ => by
    simp only [liftAt_rel, relabel_rel, Term.liftAt, Term.relabel_relabel]
    congr 1; funext i; congr 1; funext z; cases z <;> rfl
  | _, n', m, .and φ₁ φ₂ => by simp [relabel_liftAt g n' m φ₁, relabel_liftAt g n' m φ₂]
  | _, n', m, .or φ₁ φ₂ => by simp [relabel_liftAt g n' m φ₁, relabel_liftAt g n' m φ₂]
  | _, n', m, .imp φ₁ φ₂ => by simp [relabel_liftAt g n' m φ₁, relabel_liftAt g n' m φ₂]
  | _, n', m, .all φ => by simp only [liftAt_all, relabel_all, relabel_castLE, relabel_liftAt g]
  | _, n', m, .ex φ => by simp only [liftAt_ex, relabel_ex, relabel_castLE, relabel_liftAt g]

private lemma relabel_substIdx {α : Type u'} {β : Type v'} (g : α → β) :
    ∀ {k n : ℕ} (hk : k ≤ n) (φ : L.IntBoundedFormula α (n + 1)) (u : L.Term (α ⊕ Fin k)),
      (φ.substIdx hk u).relabel g = (φ.relabel g).substIdx hk (u.relabel (Sum.map g id))
  | _, _, _, .falsum, _ => by simp [substIdx_falsum]
  | k, _, hk, .rel _ _, u => by
    simp only [substIdx_rel, relabel_rel, Term.relabel_subst, Term.subst_relabel]
    congr 1; funext i; congr 1; funext z; rcases z with a | j
    · rfl
    · simp only [Function.comp_apply, Sum.map_inr, id_eq, substIdxVar_inr']
      by_cases hjk : j.val < k
      · simp [hjk]
      · by_cases hjEq : j.val = k <;> simp [hjk, hjEq, Term.relabel_relabel]
  | _, _, hk, .and φ₁ φ₂, u => by simp [relabel_substIdx g hk φ₁ u, relabel_substIdx g hk φ₂ u]
  | _, _, hk, .or φ₁ φ₂, u => by simp [relabel_substIdx g hk φ₁ u, relabel_substIdx g hk φ₂ u]
  | _, _, hk, .imp φ₁ φ₂, u => by simp [relabel_substIdx g hk φ₁ u, relabel_substIdx g hk φ₂ u]
  | _, _, hk, .all φ, u => by simp [relabel_substIdx g (hk.trans (Nat.le_succ _)) φ u]
  | _, _, hk, .ex φ, u => by simp [relabel_substIdx g (hk.trans (Nat.le_succ _)) φ u]

private lemma provable_of_relabel_empty {α : Type u'} (e : Empty → α) :
    ∀ {n : ℕ} {φ : L.IntBoundedFormula Empty n},
      Provable (∅ : Set (L.IntFormula Empty)) φ → Provable (∅ : Set (L.IntFormula α)) (φ.relabel e)
  | _, _, .hyp hm => False.elim (Set.notMem_empty _ hm)
  | _, _, .mp h₁ h₂ => .mp (provable_of_relabel_empty e h₁) (provable_of_relabel_empty e h₂)
  | _, _, .gen h => .gen (provable_of_relabel_empty e h)
  | _, _, @Provable.genFree _ _ _ _ x _ _ => Empty.elim x
  | _, _, .weaken h => by simpa [relabel_liftAt] using .weaken (provable_of_relabel_empty e h)
  | _, _, .propI1 _ _ => .propI1 _ _ | _, _, .propI2 _ _ _ => .propI2 _ _ _
  | _, _, .propC1 _ _ => .propC1 _ _ | _, _, .propC2 _ _ => .propC2 _ _
  | _, _, .propC3 _ _ => .propC3 _ _ | _, _, .propD1 _ _ => .propD1 _ _
  | _, _, .propD2 _ _ => .propD2 _ _ | _, _, .propD3 _ _ _ => .propD3 _ _ _
  | _, _, .propEFQ _ => .propEFQ _
  | _, _, .allInst θ t =>
    by simpa [relabel_imp, relabel_all, substLast_def, relabel_substIdx] using
      .allInst (θ.relabel e) (t.relabel (Sum.map e id))
  | _, _, .allDist _ _ => .allDist _ _
  | _, _, .allVac θ =>
    by simpa [relabel_imp, relabel_all, relabel_liftAt] using .allVac (θ.relabel e)
  | _, _, .allNonempty θ =>
    by simpa [relabel_imp, relabel_all, relabel_liftAt] using .allNonempty (θ.relabel e)
  | _, _, .exIntro θ t =>
    by simpa [relabel_imp, relabel_ex, substLast_def, relabel_substIdx] using
      .exIntro (θ.relabel e) (t.relabel (Sum.map e id))
  | _, _, .exElim φ ψ =>
    by simpa [relabel_imp, relabel_all, relabel_ex, relabel_liftAt] using
      .exElim (φ.relabel e) (ψ.relabel e)

private def backSubstEnv {α : Type u'} (xs : List α) (k n : ℕ) (_hk : k = xs.length) :
    Fin (k + n) → L.Term (α ⊕ Fin n) := fun j ↦
  if hj : j.val < xs.length then Term.var (.inl xs[j.val])
  else Term.var (.inr ⟨j.val - xs.length, by have := j.isLt; omega⟩)

private lemma backSubstEnv_snoc {α : Type u'} {β : Type v'} (g : α → β) (xs : List α) (n : ℕ) :
    Fin.snoc (fun i : Fin ((xs.map g).length + n) ↦
        ((backSubstEnv (L := L) xs (xs.map g).length n (List.length_map g) i).relabel
          (Sum.map id Fin.castSucc))) (Term.var (.inr (Fin.last n))) =
      backSubstEnv (L := L) xs (xs.map g).length (n + 1) (List.length_map g) := by
  funext j; refine Fin.lastCases ?_ (fun q ↦ ?_) j
  · simp only [Fin.snoc_last, backSubstEnv, Fin.val_last,
      show ¬ ((xs.map g).length + n < xs.length) by simp, ↓reduceDIte]; congr 2; ext; simp
  · by_cases hq : q.val < xs.length <;> simp [backSubstEnv, hq, Term.relabel]

private lemma elimAllTerm_relabel_substBound {α : Type u'} {β : Type v'} [DecidableEq β]
    {g : α → β} (hg : Function.Injective g) (xs : List α) {n : ℕ} (t : L.Term (α ⊕ Fin n))
    (ht : ∀ b ∈ (t.relabel (Sum.map g id)).varFinsetLeft, b ∈ xs.map g) :
    ((elimAllTerm (xs.map g) (t.relabel (Sum.map g id)) ht).relabel (Sum.map Empty.elim id)).subst
        (substBoundVar (backSubstEnv (L := L) xs (xs.map g).length n (List.length_map g))) =
      t := by
  induction t with
  | var z =>
    rcases z with a | j
    · have hga : g a ∈ xs.map g := ht (g a) (by simp)
      have hlt : (xs.map g).idxOf (g a) < xs.length := by
        simpa using List.idxOf_lt_length_of_mem hga
      have hget : xs[(xs.map g).idxOf (g a)] = a := by
        have := List.getElem_idxOf (List.idxOf_lt_length_of_mem hga)
        rw [List.getElem_map] at this; exact hg this
      simp [Term.relabel, elimAllTerm, substBoundVar_inr', backSubstEnv, hlt, hget]
    · simp [Term.relabel, elimAllTerm, substBoundVar_inr', backSubstEnv]
  | func f us ih =>
    simp only [Term.relabel, elimAllTerm, Term.subst]; congr 1; funext p; exact ih p _

private lemma elimAllFormula_relabel_substBound {α : Type u'} {β : Type v'} [DecidableEq β]
    {g : α → β} (hg : Function.Injective g) (xs : List α) :
    ∀ {n : ℕ} (φ : L.IntBoundedFormula α n)
      (hcov : ∀ b ∈ (φ.relabel g).freeVarFinset, b ∈ xs.map g),
      ((elimAllFormula (xs.map g) (φ.relabel g) hcov).relabel Empty.elim).substBound
          (backSubstEnv (L := L) xs (xs.map g).length n (List.length_map g)) = φ
  | _, .falsum, _ => rfl
  | _, .rel R ts, _ => by
    simp only [relabel_rel, elimAllFormula, substBound_rel, termSubstBound_def']
    congr 1; funext i; exact elimAllTerm_relabel_substBound hg xs (ts i) _
  | _, .and φ₁ φ₂, _ => by
    simp only [relabel_and, elimAllFormula, substBound_and]
    rw [elimAllFormula_relabel_substBound hg xs φ₁ _, elimAllFormula_relabel_substBound hg xs φ₂ _]
  | _, .or φ₁ φ₂, _ => by
    simp only [relabel_or, elimAllFormula, substBound_or]
    rw [elimAllFormula_relabel_substBound hg xs φ₁ _, elimAllFormula_relabel_substBound hg xs φ₂ _]
  | _, .imp φ₁ φ₂, _ => by
    simp only [relabel_imp, elimAllFormula, substBound_imp]
    rw [elimAllFormula_relabel_substBound hg xs φ₁ _, elimAllFormula_relabel_substBound hg xs φ₂ _]
  | _, .all φ, _ => by
    simp only [relabel_all, elimAllFormula, substBound_all, backSubstEnv_snoc]
    exact congrArg _ (elimAllFormula_relabel_substBound hg xs φ _)
  | _, .ex φ, _ => by
    simp only [relabel_ex, elimAllFormula, substBound_ex, backSubstEnv_snoc]
    exact congrArg _ (elimAllFormula_relabel_substBound hg xs φ _)

/-- Variable retraction along an injection `g : α → β`: `∅ ⊢ φ.relabel g` over `β` implies
`∅ ⊢ φ` over `α` (holding for arbitrary, possibly empty or finite, `α`). -/
theorem provable_of_relabel_inj {α : Type u'} {β : Type v'}
    {g : α → β} (hg : Function.Injective g) {n : ℕ} {φ : L.IntBoundedFormula α n}
    (h : Provable (∅ : Set (L.IntFormula β)) (φ.relabel g)) :
    Provable (∅ : Set (L.IntFormula α)) φ := by
  classical
  let xs : List α := φ.freeVarFinset.toList
  have hcov : ∀ b ∈ (φ.relabel g).freeVarFinset, b ∈ xs.map g := fun b hb ↦ by
    rw [freeVarFinset_relabel] at hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩
  have h3 := provable_substBound_of_provable _ (provable_of_relabel_empty (Empty.elim : Empty → α)
    (provable_elimAllFormula h (xs.map g) ((Finset.nodup_toList _).map hg) hcov))
    (backSubstEnv (L := L) xs (xs.map g).length n (List.length_map g))
  rwa [elimAllFormula_relabel_substBound hg xs φ hcov] at h3

/-- Arbitrary-type variable conservativity: for any (possibly empty or finite) `α` and any `U`,
`∅ ⊢ φ.relabel Sum.inl` over `α ⊕ U` implies `∅ ⊢ φ` over `α`. -/
theorem provable_of_relabel_inl {α : Type u'} {U : Type v'}
    {n : ℕ} {φ : L.IntBoundedFormula α n}
    (h : Provable (∅ : Set (L.IntFormula (α ⊕ U))) (φ.relabel Sum.inl)) :
    Provable (∅ : Set (L.IntFormula α)) φ :=
  provable_of_relabel_inj Sum.inl_injective h

end BoundPermAndConservativity

end IntuitionisticPredicate

end PaperLib
