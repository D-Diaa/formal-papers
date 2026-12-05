/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.Modal.Quantified.Hilbert

import TauCeti.ModelTheory.Term.Substitution

/-!
# Bound-Variable Permutation and Variable Conservativity for Quantified Modal Logic

Establishes simultaneous bound-variable substitution admissibility
(`provable_substBound_of_provable`), bound-variable permutation invariance (`provable_permBound`),
vacuous-slot elimination (`provable_of_liftAt_one_zero`), infinite-supply variable retraction
(`provable_of_relabel_inj` when free-variable sets are finite), and arbitrary-type variable
conservativity (`provable_of_relabel_inl`) for the quantified modal Hilbert calculi `Provable S`
over an arbitrary first-order language `L : FirstOrder.Language.{u, v}` under standard Lean
axioms.

## Main results

- `PaperLib.QuantifiedModal.BoundedFormula.provable_substBound_of_provable`
- `PaperLib.QuantifiedModal.BoundedFormula.provable_permBound`
- `PaperLib.QuantifiedModal.BoundedFormula.provable_of_liftAt_one_zero`
- `PaperLib.QuantifiedModal.BoundedFormula.provable_of_relabel_inj`
- `PaperLib.QuantifiedModal.BoundedFormula.provable_of_relabel_inl`

## References

- G. E. Hughes and M. J. Cresswell, *A New Introduction to Modal Logic*, Routledge, 1996,
  doi:10.4324/9780203028100.
- M. Fitting and R. L. Mendelsohn, *First-Order Modal Logic*, Kluwer Academic Publishers, 1998.

## Tags

quantified modal logic, Hilbert calculus, bound substitution, variable conservativity
-/

public section

universe u u' v v'

namespace PaperLib

namespace QuantifiedModal

open FirstOrder FirstOrder.Language

namespace BoundedFormula

section BoundPermAndConservativity

variable {L : Language.{u, v}}

private lemma substBoundVar_inl' {α : Type u'} {m n : ℕ} (ρ : Fin n → L.Term (α ⊕ Fin m))
    (a : α) : substBoundVar ρ (.inl a) = Term.var (.inl a) := rfl

private lemma substBoundVar_inr' {α : Type u'} {m n : ℕ} (ρ : Fin n → L.Term (α ⊕ Fin m))
    (i : Fin n) : substBoundVar ρ (.inr i) = ρ i := rfl

private lemma termSubstBound_def' {α : Type u'} {m n : ℕ} (ρ : Fin n → L.Term (α ⊕ Fin m))
    (t : L.Term (α ⊕ Fin n)) : termSubstBound ρ t = t.subst (substBoundVar ρ) := rfl

private lemma substIdxVar_inl' {α : Type u'} {k n : ℕ} (hk : k ≤ n) (u : L.Term (α ⊕ Fin k))
    (a : α) : substIdxVar hk u (.inl a) = Term.var (.inl a) := rfl

private lemma substIdxVar_inr' {α : Type u'} {k n : ℕ} (hk : k ≤ n) (u : L.Term (α ⊕ Fin k))
    (i : Fin (n + 1)) :
    substIdxVar hk u (.inr i) =
      if _ : i.val < k then Term.var (.inr ⟨i.val, by omega⟩)
      else if _ : i.val = k then u.relabel (Sum.map id (Fin.castLE hk))
      else Term.var (.inr ⟨i.val - 1, by omega⟩) := rfl

private lemma abstractIdxVar_inl' {α : Type u'} [DecidableEq α] {k n : ℕ} (hk : k ≤ n)
    (x a : α) :
    BoundedFormula.abstractIdxVar hk x (.inl a) =
      if a = x then .inr ⟨k, Nat.lt_succ_of_le hk⟩ else .inl a := rfl

private lemma abstractIdxVar_inr' {α : Type u'} [DecidableEq α] {k n : ℕ} (hk : k ≤ n) (x : α)
    (i : Fin n) :
    BoundedFormula.abstractIdxVar hk x (.inr i) =
      if hlt : i.val < k then .inr ⟨i.val, Nat.lt_succ_of_lt (lt_of_lt_of_le hlt hk)⟩
      else .inr i.succ := rfl

private def allsDrop {α : Type u'} :
    ∀ (m : ℕ) {n : ℕ}, BoundedFormula L α (n + m) → BoundedFormula L α n
  | 0, _, φ => φ | m + 1, _, φ => allsDrop m φ.all

private lemma allsDrop_all {α : Type u'} : ∀ (m : ℕ) {n : ℕ} (φ : BoundedFormula L α (n + m + 1)),
    allsDrop m φ.all = (allsDrop m (φ.castLE (by omega))).all
  | 0, _, φ => by simp [allsDrop]
  | m + 1, n, φ => by
    change allsDrop m φ.all.all = (allsDrop m (φ.castLE (by omega)).all).all
    rw [← castLE_all]; exact allsDrop_all m φ.all

private lemma allsDrop_substLast {α : Type u'} :
    ∀ (m : ℕ) {n : ℕ} (φ : BoundedFormula L α ((n + 1) + m)) (u : L.Term (α ⊕ Fin n)),
      (allsDrop m φ).substLast u =
        allsDrop m ((φ.castLE (by omega)).substIdx (Nat.le_add_right n m) u)
  | 0, _, φ, u => by simp [allsDrop, substLast_def]
  | m + 1, n, φ, u => by
    change (allsDrop m φ.all).substLast u =
      allsDrop m (((φ.castLE (by omega)).substIdx (Nat.le_add_right n (m + 1)) u).all)
    rw [allsDrop_substLast m φ.all u, castLE_all, ← substIdx_all]

private lemma allsDrop_liftAt {α : Type u'} :
    ∀ (m : ℕ) {n k : ℕ} (_hkn : k ≤ n) (φ : BoundedFormula L α (n + m)),
      (allsDrop m φ).liftAt 1 k = allsDrop m ((φ.liftAt 1 k).castLE (by omega))
  | 0, _, _, _, φ => by simp [allsDrop]
  | m + 1, n, k, hkn, φ => by
    change (allsDrop m φ.all).liftAt 1 k = allsDrop m (((φ.liftAt 1 k).castLE (by omega)).all)
    rw [allsDrop_liftAt m hkn φ.all, liftAt_one_all]; simp [castLE_all]

private lemma allsDrop_castLE_zero {α : Type u'} : ∀ {m : ℕ} (φ : BoundedFormula L α m),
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

private lemma liftAt_substBound_add {α : Type u'} : ∀ {m : ℕ} (k : ℕ) (φ : BoundedFormula L α m),
    (((φ.substBound (fun i : Fin m ↦
        (Term.var (.inr ⟨k + i.val, by omega⟩) : L.Term (α ⊕ Fin (k + m))))).liftAt 1 k).castLE
        (by omega) : BoundedFormula L α ((k + 1) + m)) =
      φ.substBound (fun i ↦ Term.var (.inr ⟨(k + 1) + i.val, by omega⟩))
  | _, _, .falsum => rfl
  | m, k, .rel R ts => by
    simp only [substBound_rel, liftAt_rel, castLE_rel, Function.comp_def, Term.liftAt,
      Term.relabel_relabel]
    congr 1; funext i; simp only [termSubstBound_def', Term.relabel_subst]
    induction ts i with
    | var z =>
      rcases z with a | j
      · rfl
      · have hlt : ¬ (k + j.val < k) := by omega
        simp [Term.subst, substBoundVar_inr', Term.relabel, Sum.map_inr, hlt, Fin.ext_iff]; omega
    | func f us ih => simp only [Term.subst]; congr 1; funext j; exact ih j
  | m, k, .imp φ₁ φ₂ => by
    simp only [substBound_imp, liftAt_imp, castLE_imp]
    rw [liftAt_substBound_add k φ₁, liftAt_substBound_add k φ₂]
  | m, k, .all φ => by
    simp only [substBound_all, liftAt_all, castLE_all]; congr 1
    rw [snoc_var_add (L := L) k m, snoc_var_add (L := L) (k + 1) m]
    simpa [castLE_castLE] using liftAt_substBound_add k φ
  | m, k, .box φ => by
    simp only [substBound_box, liftAt_box, castLE_box]; rw [liftAt_substBound_add]

private lemma substBound_zero_eq_castLE {α : Type u'} {m : ℕ} (φ : BoundedFormula L α m) :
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
  | imp _ _ ih₁ ih₂ => simp only [substBound_imp, castLE_imp, ih₁, ih₂]
  | all φ ih =>
    rename_i n; simp only [substBound_all, castLE_all]; congr 1
    rw [snoc_var_add (L := L) 0 n]; exact ih
  | box _ ih => simp only [substBound_box, castLE_box, ih]

private lemma liftSentence_alls_aux {α : Type u'} : ∀ (k m : ℕ) (φ : BoundedFormula L α m),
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
    (φ : BoundedFormula L α m) (ρ : Fin m → L.Term (α ⊕ Fin a)) :
    (φ.substBound ρ).castLE hab.le =
      φ.substBound (fun i ↦ (ρ i).relabel (Sum.map id (Fin.castLE hab.le))) := by subst hab; simp

private lemma substIdx_substBound_eq {α : Type u'} {m k n : ℕ} (hk : k ≤ n)
    (φ : BoundedFormula L α m) (ρ : Fin m → L.Term (α ⊕ Fin (n + 1))) (u : L.Term (α ⊕ Fin k)) :
    (φ.substBound ρ).substIdx hk u = φ.substBound (fun i ↦ (ρ i).subst (substIdxVar hk u)) := by
  induction φ generalizing k n with
  | falsum => simp
  | rel R ts =>
    simp only [substBound_rel, substIdx_rel]; congr 1; funext i
    simp only [termSubstBound_def', Term.subst_subst]
    congr 1; funext z; rcases z with a | j <;> rfl
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all φ ih =>
    simp only [substBound_all, substIdx_all, ih (hk.trans (Nat.le_succ n))]; congr 2; funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have h1 : ¬ (n + 1 < k) := by omega
      have h2 : n + 1 ≠ k := by omega
      simp [substIdxVar_inr', h1, h2, Fin.ext_iff]
    · simp only [Fin.snoc_castSucc, Term.subst_relabel]
      induction ρ j with
      | var z =>
        rcases z with a | q
        · rfl
        · have hqlt := q.isLt; simp only [Sum.map_inr, Term.subst, Function.comp_apply]
          by_cases hlt : q.val < k
          · simp [substIdxVar_inr', hlt]
          · by_cases hEq : q.val = k
            · simp only [substIdxVar_inr', Fin.val_castSucc, ↓reduceDIte, hEq, lt_irrefl,
                Term.relabel_relabel]
              congr 1; funext z; rcases z with a | b <;> simp
            · simp only [substIdxVar_inr', Fin.val_castSucc, hlt, ↓reduceDIte, hEq]; rfl
      | func f us ihu => simp only [Term.relabel, Term.subst]; congr 1; funext p; exact ihu p
  | box _ ih => simp [ih]

/-- Simultaneous bound substitution preserves Hilbert provability: `A ⊢_S φ` at depth `m`
implies `A ⊢_S φ.substBound ρ` at depth `n`. -/
theorem provable_substBound_of_provable {α : Type u'} {S : ModalSystemSpec}
    {A : Set (Formula L α)} {m : ℕ} (φ : BoundedFormula L α m) (h : Provable S A φ) :
    ∀ {n : ℕ} (ρ : Fin m → L.Term (α ⊕ Fin n)), Provable S A (φ.substBound ρ) := by
  intro n ρ; have hall0 : Provable S A φ.alls := (provable_alls_iff φ).mpr h
  have hstep : ∀ (r : ℕ) (hr : r ≤ m),
      Provable S A (allsDrop (m - r) (φ.substBound (etaStep ρ r hr))) := by
    intro r; induction r with
    | zero =>
      intro hr
      have h0 : liftSentence n φ.alls = allsDrop (m - 0) (φ.substBound (etaStep ρ 0 hr)) := by
        simp only [Nat.sub_zero]; rw [liftSentence_alls_aux]; congr 1
      rw [← h0]; exact Provable.liftSentence_of_provable hall0 n
    | succ r ih =>
      intro hr; have hr0 : r ≤ m := Nat.le_of_succ_le hr; have hprev := ih hr0
      have hsub : m - r = (m - (r + 1)) + 1 := by omega
      have hle1 : n + (m - r) ≤ (n + 1) + (m - (r + 1)) := by omega
      have hprev1 : Provable S A
          (allsDrop (m - (r + 1)) ((φ.substBound (etaStep ρ r hr0)).castLE hle1)).all := by
        have hd : ∀ (a b : ℕ) (hab : a = b + 1) (ψ : BoundedFormula L α (n + a)),
            allsDrop a ψ = (allsDrop b (ψ.castLE (by omega))).all := by
          rintro _ b rfl ψ; exact allsDrop_all b ψ
        rwa [hd (m - r) (m - (r + 1)) hsub (φ.substBound (etaStep ρ r hr0))] at hprev
      have hinst := Provable.mp (.allInst _ (ρ ⟨r, hr⟩)) hprev1
      rw [allsDrop_substLast] at hinst
      have heq2 : (((φ.substBound (etaStep ρ r hr0)).castLE hle1).castLE
            (show (n + 1) + (m - (r + 1)) ≤ n + (m - (r + 1)) + 1 by omega)) =
          φ.substBound (fun i ↦ (etaStep ρ r hr0 i).relabel
            (Sum.map id (Fin.castLE (show n + (m - r) ≤ n + (m - (r + 1)) + 1 by omega)))) := by
        rw [castLE_castLE]
        exact substBound_castLE_eq (show n + (m - r) = n + (m - (r + 1)) + 1 by omega) φ _
      rw [heq2, substIdx_substBound_eq] at hinst
      simpa only [etaStep_substIdxVar hr] using hinst
  have hfin := hstep m le_rfl
  have hd0 : ∀ (n₀ k : ℕ) (hk : k = 0) (ψ : BoundedFormula L α (n₀ + k)),
      Provable S A (allsDrop k ψ) → Provable S A (ψ.castLE (Nat.add_le_add_left hk.le n₀)) := by
    rintro _ _ rfl ψ hψ; simpa [allsDrop] using hψ
  have hfin0 := hd0 n (m - m) (Nat.sub_self m) (φ.substBound (etaStep ρ m le_rfl)) hfin
  rw [substBound_castLE_eq (show n + (m - m) = n by omega) φ (etaStep ρ m le_rfl)] at hfin0
  have heta : (fun i : Fin m ↦ (etaStep ρ m le_rfl i).relabel
      (Sum.map id (Fin.castLE (show n + (m - m) ≤ n by omega)))) = ρ := by
    funext i; simp only [etaStep, i.isLt, ↓reduceDIte, Term.relabel_relabel]
    induction ρ i with
    | var z => rcases z with a | j <;> simp
    | func f us ih => simp only [Term.relabel]; congr 1; funext j; exact ih j
  rwa [heta] at hfin0

/-- Bound-variable permutation preserves Hilbert provability: `A ⊢_S φ` implies
`A ⊢_S φ.permBound π`. -/
theorem provable_permBound {α : Type u'} {S : ModalSystemSpec} {A : Set (Formula L α)}
    {m : ℕ} (π : Equiv.Perm (Fin m)) {φ : BoundedFormula L α m} (h : Provable S A φ) :
    Provable S A (φ.permBound π) := by
  have hsb := provable_substBound_of_provable φ h (fun i ↦ Term.var (.inr (π i)))
  have hperm : φ.permBound π = φ.substBound (fun i ↦ Term.var (.inr (π i))) := by
    clear h hsb; induction φ with
    | falsum => rfl
    | rel R ts =>
      simp only [permBound_rel, substBound_rel]; congr 1; funext i; simp only [termSubstBound_def']
      induction ts i with
      | var z => rcases z with a | j <;> rfl
      | func f us ih => simp only [Term.relabel, Term.subst]; congr 1; funext j; exact ih j
    | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | all φ ih =>
      simp only [permBound_all, substBound_all, ih (extendPerm π)]
      congr 2; funext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp [Term.relabel]) i
    | box _ ih => simp [ih]
  rwa [hperm]

private def rotLastPerm (m : ℕ) : Equiv.Perm (Fin (m + 1)) where
  toFun i := if hi : i.val = 0 then Fin.last m else ⟨i.val - 1, by omega⟩
  invFun j := if hj : j.val = m then 0 else ⟨j.val + 1, by omega⟩
  left_inv i := by
    rcases i with ⟨v, hv⟩; ext; simp only; by_cases h1 : v = 0
    · simp [h1]
    · simp [h1, show v - 1 ≠ m by omega]; omega
  right_inv j := by rcases j with ⟨v, hv⟩; ext; simp only; by_cases h1 : v = m <;> simp [h1]

/-- Vacuous-slot elimination: `A ⊢_S ↑^1_0 χ` at depth `n + 1` implies `A ⊢_S χ` at depth `n`. -/
theorem provable_of_liftAt_one_zero {α : Type u'} {S : ModalSystemSpec} {A : Set (Formula L α)}
    {n : ℕ} {χ : BoundedFormula L α n} (h : Provable S A (χ.liftAt 1 0)) : Provable S A χ := by
  have hperm : ∀ {k : ℕ} (m : ℕ), m ≤ k → ∀ (π : Equiv.Perm (Fin (k + 1))),
      (∀ i : Fin k, π (Fin.addNat i 1) =
        if i.val < m then Fin.castAdd 1 i else Fin.addNat i 1) →
      ∀ (ψ : BoundedFormula L α k), (ψ.liftAt 1 0).permBound π = ψ.liftAt 1 m := by
    intro k m hmk π hπ ψ; induction ψ generalizing m with
    | falsum => rfl
    | rel R ts =>
      simp only [liftAt_rel, permBound_rel, Function.comp_def, Term.liftAt, Term.relabel_relabel]
      congr 1; funext i; induction ts i with
      | var z =>
        rcases z with a | j
        · rfl
        · simp only [Term.relabel, Sum.map_inr, Nat.not_lt_zero, ↓reduceIte]
          exact congrArg (Term.var ∘ Sum.inr) (hπ j)
      | func f us ih => simp only [Term.relabel]; congr 1; funext j; exact ih j
    | imp _ _ ih₁ ih₂ => simp only [liftAt_imp, permBound_imp, ih₁ m hmk π hπ, ih₂ m hmk π hπ]
    | all φ ih =>
      rename_i k; simp only [liftAt_one_all, permBound_all]
      refine congrArg BoundedFormula.all (ih m (hmk.trans (Nat.le_succ k)) (extendPerm π)
        (fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i))
      · have hnotlt : ¬ (k < m) := Nat.not_lt.mpr hmk
        have hlast : Fin.addNat (Fin.last k) 1 = Fin.last (k + 1) := by ext; rfl
        simp only [Fin.val_last, hnotlt, ↓reduceIte, hlast, extendPerm_last]
      · have hadd : Fin.addNat j.castSucc 1 = (Fin.addNat j 1).castSucc := by ext; rfl
        simp only [Fin.val_castSucc, hadd, extendPerm_castSucc, hπ j]; split_ifs <;> ext <;> rfl
    | box _ ih => simp only [liftAt_box, permBound_box, ih m hmk π hπ]
  have hp := hperm n le_rfl (rotLastPerm n) (fun i ↦ by ext; simp [rotLastPerm, i.isLt]) χ
  have h1 := provable_permBound (rotLastPerm n) h
  rw [hp] at h1; exact .mp (.allNonempty χ) (.gen h1)

private lemma provable_castLE_eq {α : Type u'} {S : ModalSystemSpec} {A : Set (Formula L α)}
    {m n : ℕ} (hmn : m = n) {φ : BoundedFormula L α m} (h : Provable S A φ) :
    Provable S A (φ.castLE hmn.le) := by subst hmn; simpa using h

private def elimAllTerm {β : Type v'} [DecidableEq β] (l : List β) {n : ℕ} :
    (t : L.Term (β ⊕ Fin n)) → (∀ b ∈ termVarSetLeft t, b ∈ l) →
      L.Term (Empty ⊕ Fin (l.length + n))
  | .var (.inl b), ht =>
    .var (.inr ⟨l.idxOf b, Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem (ht b (by simp)))
      (Nat.le_add_right _ _)⟩)
  | .var (.inr i), _ => .var (.inr ⟨l.length + i.val, by omega⟩)
  | .func f ts, ht => .func f fun i ↦
    elimAllTerm l (ts i) fun b hb ↦ by
      apply ht b; simp only [termVarSetLeft_func, Set.mem_iUnion]; exact ⟨i, hb⟩

private def elimAllFormula {β : Type v'} [DecidableEq β] :
    ∀ (l : List β) {n : ℕ} (φ : BoundedFormula L β n),
      (∀ b ∈ φ.freeVarSet, b ∈ l) → BoundedFormula L Empty (l.length + n)
  | _, _, .falsum, _ => .falsum
  | l, _, .rel R ts, hφ => .rel R fun i ↦
    elimAllTerm l (ts i) fun b hb ↦ by
      apply hφ b; simp only [freeVarSet_rel, Set.mem_iUnion]; exact ⟨i, hb⟩
  | l, _, .imp φ₁ φ₂, hφ =>
    (elimAllFormula l φ₁ fun b hb ↦ hφ b (by simp [hb])).imp
      (elimAllFormula l φ₂ fun b hb ↦ hφ b (by simp [hb]))
  | l, _, .all φ, hφ => (elimAllFormula l φ fun b hb ↦ hφ b hb).all
  | l, _, .box φ, hφ => (elimAllFormula l φ fun b hb ↦ hφ b hb).box

private lemma elimAllTerm_cons {β : Type v'} [DecidableEq β] {b' : β} {l : List β} (hb' : b' ∉ l)
    {n : ℕ} (t : L.Term (β ⊕ Fin n)) (ht : ∀ b ∈ termVarSetLeft t, b ∈ l)
    (ht' : ∀ b ∈ termVarSetLeft t, b ∈ b' :: l) :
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
    ∀ {n : ℕ} (φ : BoundedFormula L β n) (hφ : ∀ b ∈ φ.freeVarSet, b ∈ l)
      (hφ' : ∀ b ∈ φ.freeVarSet, b ∈ b' :: l),
      elimAllFormula (b' :: l) φ hφ' =
        ((elimAllFormula l φ hφ).liftAt 1 0).castLE (by simp only [List.length_cons]; omega)
  | _, .falsum, _, _ => rfl
  | _, .rel R ts, _, _ => by
    simp only [elimAllFormula, liftAt_rel, castLE_rel, Function.comp_def]
    congr 1; funext i; exact elimAllTerm_cons hb' (ts i) _ _
  | _, .imp φ₁ φ₂, _, _ => by
    simp only [elimAllFormula, liftAt_imp, castLE_imp]
    rw [elimAllFormula_cons hb' φ₁ _ _, elimAllFormula_cons hb' φ₂ _ _]
  | _, .all φ, _, _ => by
    simp only [elimAllFormula, liftAt_one_all, castLE_all]
    exact congrArg BoundedFormula.all (elimAllFormula_cons hb' φ _ _)
  | _, .box φ, _, _ => by
    simp only [elimAllFormula, liftAt_box, castLE_box]
    exact congrArg BoundedFormula.box (elimAllFormula_cons hb' φ _ _)

private lemma provable_of_elimAllFormula_append {β : Type v'} [DecidableEq β]
    {S : ModalSystemSpec} :
    ∀ (l₁ : List β) {l₂ : List β}, l₁.Nodup → List.Disjoint l₁ l₂ →
      ∀ {n : ℕ} {ψ : BoundedFormula L β n} (hψ : ∀ b ∈ ψ.freeVarSet, b ∈ l₂)
        (hψ' : ∀ b ∈ ψ.freeVarSet, b ∈ l₁ ++ l₂),
        Provable S (∅ : Set (Formula L Empty)) (elimAllFormula (l₁ ++ l₂) ψ hψ') →
          Provable S ∅ (elimAllFormula l₂ ψ hψ)
  | [], _, _, _, _, _, hψ, hψ', h => by simpa [elimAllFormula] using h
  | b' :: l₁, l₂, hnd, hdisj, n, ψ, hψ, hψ', h => by
    have hb' : b' ∉ l₁ ++ l₂ := by
      rw [List.mem_append]; push Not
      exact ⟨(List.nodup_cons.mp hnd).1, fun hm ↦ hdisj List.mem_cons_self hm⟩
    have hcov : ∀ b ∈ ψ.freeVarSet, b ∈ l₁ ++ l₂ := fun b hb ↦ List.mem_append.mpr (.inr (hψ b hb))
    change Provable S ∅ (elimAllFormula (b' :: (l₁ ++ l₂)) ψ hψ') at h
    rw [elimAllFormula_cons hb' ψ hcov hψ'] at h
    have h0 : Provable S ∅ (((elimAllFormula (l₁ ++ l₂) ψ hcov).liftAt 1 0)) := by
      have hc := provable_castLE_eq (n := (l₁ ++ l₂).length + n + 1)
        (by simp only [List.length_cons, List.length_append]; omega) h
      simpa [castLE_castLE] using hc
    exact provable_of_elimAllFormula_append l₁ (List.nodup_cons.mp hnd).2
      (fun a ha ↦ hdisj (List.mem_cons_of_mem _ ha)) hψ hcov (provable_of_liftAt_one_zero h0)

private lemma elimAllTerm_liftAt {β : Type v'} [DecidableEq β] (l : List β) (m : ℕ) {n : ℕ}
    (t : L.Term (β ⊕ Fin n)) (ht : ∀ b ∈ termVarSetLeft t, b ∈ l)
    (ht' : ∀ b ∈ termVarSetLeft (t.liftAt 1 m), b ∈ l) :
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
    ∀ {n : ℕ} (φ : BoundedFormula L β n) (hφ : ∀ b ∈ φ.freeVarSet, b ∈ l)
      (hφ' : ∀ b ∈ (φ.liftAt 1 m).freeVarSet, b ∈ l),
      elimAllFormula l (φ.liftAt 1 m) hφ' = (elimAllFormula l φ hφ).liftAt 1 (l.length + m)
  | _, .falsum, _, _ => rfl
  | _, .rel R ts, _, _ => by
    simp only [liftAt_rel, elimAllFormula]
    congr 1; funext i; exact elimAllTerm_liftAt l m (ts i) _ _
  | _, .imp φ₁ φ₂, _, _ => by
    simp only [liftAt_imp, elimAllFormula]
    rw [elimAllFormula_liftAt l m φ₁ _ _, elimAllFormula_liftAt l m φ₂ _ _]
  | _, .all φ, _, _ => by
    simp only [liftAt_one_all, elimAllFormula]
    exact congrArg BoundedFormula.all (elimAllFormula_liftAt l m φ _ _)
  | _, .box φ, _, _ => by
    simp only [liftAt_box, elimAllFormula]
    exact congrArg BoundedFormula.box (elimAllFormula_liftAt l m φ _ _)

private lemma elimAllTerm_relabel_castLE {β : Type v'} [DecidableEq β] (l : List β) {k n : ℕ}
    (hk : k ≤ n) (u : L.Term (β ⊕ Fin k)) (hu : ∀ b ∈ termVarSetLeft u, b ∈ l)
    (hu' : ∀ b ∈ termVarSetLeft (u.relabel (Sum.map id (Fin.castLE hk))), b ∈ l) :
    elimAllTerm l (u.relabel (Sum.map id (Fin.castLE hk))) hu' =
      (elimAllTerm l u hu).relabel
        (Sum.map id (Fin.castLE (Nat.add_le_add_left hk l.length))) := by
  induction u with
  | var w => rcases w with b | q <;> simp [elimAllTerm]
  | func f us ih => simp only [Term.relabel, elimAllTerm]; congr 1; funext j; exact ih j _ _

private lemma elimAllTerm_substIdx {β : Type v'} [DecidableEq β] (l : List β) {k n : ℕ}
    (hk : k ≤ n) (u : L.Term (β ⊕ Fin k)) (s : L.Term (β ⊕ Fin (n + 1)))
    (hu : ∀ b ∈ termVarSetLeft u, b ∈ l) (hs : ∀ b ∈ termVarSetLeft s, b ∈ l)
    (hsu : ∀ b ∈ termVarSetLeft (s.subst (substIdxVar hk u)), b ∈ l) :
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
    ∀ {k n : ℕ} (hk : k ≤ n) (θ : BoundedFormula L β (n + 1)) (u : L.Term (β ⊕ Fin k))
      (hθ : ∀ b ∈ θ.freeVarSet, b ∈ l) (hu : ∀ b ∈ termVarSetLeft u, b ∈ l)
      (hθu : ∀ b ∈ (θ.substIdx hk u).freeVarSet, b ∈ l),
      elimAllFormula l (θ.substIdx hk u) hθu =
        (elimAllFormula l θ hθ).substIdx (Nat.add_le_add_left hk l.length) (elimAllTerm l u hu)
  | _, _, _, .falsum, _, _, _, _ => by simp [elimAllFormula]
  | _, _, hk, .rel R ts, u, _, _, _ => by
    simp only [substIdx_rel, elimAllFormula]
    congr 1; funext i; exact elimAllTerm_substIdx l hk u (ts i) _ _ _
  | _, _, hk, .imp θ₁ θ₂, u, _, _, _ => by
    simp only [substIdx_imp, elimAllFormula]
    rw [elimAllFormula_substIdx l hk θ₁ u _ _ _, elimAllFormula_substIdx l hk θ₂ u _ _ _]
  | _, _, hk, .all θ, u, _, _, _ => by
    simp only [substIdx_all, elimAllFormula]
    exact congrArg BoundedFormula.all
      (elimAllFormula_substIdx l (hk.trans (Nat.le_succ _)) θ u _ _ _)
  | _, _, hk, .box θ, u, _, _, _ => by
    simp only [substIdx_box, elimAllFormula]
    exact congrArg BoundedFormula.box (elimAllFormula_substIdx l hk θ u _ _ _)

private lemma elimAllTerm_rot_abstractIdx {β : Type v'} [DecidableEq β]
    (x₀ : β) {l : List β} (hx₀ : x₀ ∉ l) (n : ℕ) (π : Equiv.Perm (Fin (l.length + 1 + n)))
    (h0 : π ⟨0, by omega⟩ = ⟨l.length, by omega⟩)
    (hj : ∀ (j : ℕ) (hjl : j < l.length), π ⟨j + 1, by omega⟩ = ⟨j, by omega⟩)
    (hi : ∀ i : Fin n, π ⟨l.length + 1 + i.val, by omega⟩ = ⟨l.length + 1 + i.val, by omega⟩)
    (t : L.Term (β ⊕ Fin n)) (ht : ∀ b ∈ termVarSetLeft t, b ∈ x₀ :: l)
    (hta : ∀ b ∈ termVarSetLeft (t.relabel (BoundedFormula.abstractIdxVar (Nat.zero_le n) x₀)),
      b ∈ l) :
    ((elimAllTerm (x₀ :: l) t ht).relabel (Sum.map id π)).relabel
        (Sum.map id (Fin.castLE (by omega))) =
      elimAllTerm l (t.relabel (BoundedFormula.abstractIdxVar (Nat.zero_le n) x₀)) hta := by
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
        abstractIdxVar_inr', Nat.not_lt_zero]
      congr 2; ext; simpa [Nat.add_assoc, Nat.add_comm 1 i.val] using congrArg Fin.val (hi i)
  | func f us ih => simp only [elimAllTerm, Term.relabel]; congr 1; funext j; exact ih j _ _

private lemma elimAllFormula_rot_abstractIdx {β : Type v'} [DecidableEq β]
    (x₀ : β) {l : List β} (hx₀ : x₀ ∉ l) :
    ∀ (n : ℕ) (π : Equiv.Perm (Fin (l.length + 1 + n)))
      (_h0 : π ⟨0, by omega⟩ = ⟨l.length, by omega⟩)
      (_hj : ∀ (j : ℕ) (hjl : j < l.length), π ⟨j + 1, by omega⟩ = ⟨j, by omega⟩)
      (_hi : ∀ i : Fin n, π ⟨l.length + 1 + i.val, by omega⟩ = ⟨l.length + 1 + i.val, by omega⟩)
      (φ : BoundedFormula L β n) (hφ : ∀ b ∈ φ.freeVarSet, b ∈ x₀ :: l)
      (hφa : ∀ b ∈ (φ.abstractIdx (Nat.zero_le n) x₀).freeVarSet, b ∈ l),
      ((elimAllFormula (x₀ :: l) φ hφ).permBound π).castLE (by omega) =
        elimAllFormula l (φ.abstractIdx (Nat.zero_le n) x₀) hφa
  | _, _, _, _, _, .falsum, _, _ => rfl
  | n, π, h0, hj, hi, .rel R ts, _, _ => by
    simp only [elimAllFormula, permBound_rel, castLE_rel, BoundedFormula.abstractIdx,
      Function.comp_def]
    congr 1; funext p; exact elimAllTerm_rot_abstractIdx x₀ hx₀ n π h0 hj hi (ts p) _ _
  | n, π, h0, hj, hi, .imp φ₁ φ₂, _, _ => by
    simp only [elimAllFormula, permBound_imp, castLE_imp, BoundedFormula.abstractIdx]
    rw [elimAllFormula_rot_abstractIdx x₀ hx₀ n π h0 hj hi φ₁ _ _,
      elimAllFormula_rot_abstractIdx x₀ hx₀ n π h0 hj hi φ₂ _ _]
  | n, π, h0, hj, hi, .all φ, _, _ => by
    simp only [elimAllFormula, permBound_all, castLE_all, BoundedFormula.abstractIdx]
    refine congrArg BoundedFormula.all
      (elimAllFormula_rot_abstractIdx x₀ hx₀ (n + 1) (extendPerm π) ?_ ?_ ?_ φ _ _)
    · rw [show (⟨0, by omega⟩ : Fin (l.length + 1 + (n + 1))) =
        (⟨0, by omega⟩ : Fin (l.length + 1 + n)).castSucc from rfl, extendPerm_castSucc, h0]; rfl
    · intro j hjlt
      rw [show (⟨j + 1, by omega⟩ : Fin (l.length + 1 + (n + 1))) =
        (⟨j + 1, by omega⟩ : Fin (l.length + 1 + n)).castSucc from rfl,
        extendPerm_castSucc, hj j hjlt]; rfl
    · intro i; refine Fin.lastCases ?_ (fun q ↦ ?_) i
      · simp only [Fin.val_last, show (⟨l.length + 1 + n, by omega⟩ :
            Fin (l.length + 1 + (n + 1))) = Fin.last (l.length + 1 + n) from rfl]
        ext; simp [extendPerm_last]
      · rw [show (⟨l.length + 1 + q.castSucc.val, by omega⟩ : Fin (l.length + 1 + (n + 1))) =
          (⟨l.length + 1 + q.val, by omega⟩ : Fin (l.length + 1 + n)).castSucc from rfl,
          extendPerm_castSucc, hi q]
  | n, π, h0, hj, hi, .box φ, _, _ => by
    simp only [elimAllFormula, permBound_box, castLE_box, BoundedFormula.abstractIdx]
    exact congrArg BoundedFormula.box (elimAllFormula_rot_abstractIdx x₀ hx₀ n π h0 hj hi φ _ _)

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
    (t : L.Term (β ⊕ Fin n)) (ht' : ∀ b ∈ termVarSetLeft t, b ∈ l.erase x₀)
    (ht : ∀ b ∈ termVarSetLeft t, b ∈ l) :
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
      (φ : BoundedFormula L β n) (hφ' : ∀ b ∈ φ.freeVarSet, b ∈ l.erase x₀)
      (hφ : ∀ b ∈ φ.freeVarSet, b ∈ l),
      (((elimAllFormula (l.erase x₀) φ hφ').liftAt 1 (l.erase x₀).length).castLE (by
          have hlen := List.length_erase_of_mem hx₀
          have hpos := List.length_pos_of_mem hx₀; omega)).permBound π = elimAllFormula l φ hφ
  | _, _, _, _, .falsum, _, _ => rfl
  | n, π, hl, hi, .rel R ts, _, _ => by
    simp only [elimAllFormula, liftAt_rel, castLE_rel, permBound_rel, Function.comp_def]
    congr 1; funext p; exact elimAllTerm_insertErase hnd hx₀ n π hl hi (ts p) _ _
  | n, π, hl, hi, .imp φ₁ φ₂, _, _ => by
    simp only [elimAllFormula, liftAt_imp, castLE_imp, permBound_imp]
    rw [elimAllFormula_insertErase hnd hx₀ n π hl hi φ₁ _ _,
      elimAllFormula_insertErase hnd hx₀ n π hl hi φ₂ _ _]
  | n, π, hl, hi, .all φ, _, _ => by
    have hlen := List.length_erase_of_mem hx₀
    have hpos := List.length_pos_of_mem hx₀
    simp only [elimAllFormula, liftAt_one_all, castLE_all, permBound_all]
    refine congrArg BoundedFormula.all
      (elimAllFormula_insertErase hnd hx₀ (n + 1) (extendPerm π) ?_ ?_ φ _ _)
    · intro v hv hne
      have hlt : (l.erase x₀).idxOf v < l.length + n := by
        have := List.idxOf_lt_length_of_mem ((List.mem_erase_of_ne hne).mpr hv); omega
      rw [show (⟨(l.erase x₀).idxOf v, by omega⟩ : Fin (l.length + (n + 1))) =
        (⟨(l.erase x₀).idxOf v, hlt⟩ : Fin (l.length + n)).castSucc from rfl,
        extendPerm_castSucc, hl v hv hne]; rfl
    · intro i; refine Fin.lastCases ?_ (fun q ↦ ?_) i
      · simp only [Fin.val_last, show (⟨l.length + n, by omega⟩ : Fin (l.length + (n + 1))) =
          Fin.last (l.length + n) from rfl]; ext; simp [extendPerm_last]
      · rw [show (⟨l.length + q.castSucc.val, by omega⟩ : Fin (l.length + (n + 1))) =
          (⟨l.length + q.val, by omega⟩ : Fin (l.length + n)).castSucc from rfl,
          extendPerm_castSucc, hi q]
  | n, π, hl, hi, .box φ, _, _ => by
    simp only [elimAllFormula, liftAt_box, castLE_box, permBound_box]
    exact congrArg BoundedFormula.box (elimAllFormula_insertErase hnd hx₀ n π hl hi φ _ _)

private lemma freshDiffList {β : Type*} (S : Set β) (hS : S.Finite) (l : List β) :
    ∃ l₁ : List β, l₁.Nodup ∧ List.Disjoint l₁ l ∧ ∀ b ∈ S, b ∈ l₁ ++ l := by
  classical
  have hfin : {b : β | b ∈ S ∧ b ∉ l}.Finite := hS.subset fun _ h ↦ h.1
  refine ⟨hfin.toFinset.toList, Finset.nodup_toList _, fun b hb₁ hbl ↦
    (hfin.mem_toFinset.mp (Finset.mem_toList.mp hb₁)).2 hbl, fun b hb ↦ ?_⟩
  by_cases hbl : b ∈ l
  · exact List.mem_append.mpr (.inr hbl)
  · exact List.mem_append.mpr (.inl (Finset.mem_toList.mpr (hfin.mem_toFinset.mpr ⟨hb, hbl⟩)))

private lemma provable_elimAllFormula {β : Type v'} [inst₀ : DecidableEq β] {S : ModalSystemSpec} :
    ∀ {n : ℕ} {ψ : BoundedFormula L β n}, Provable S (∅ : Set (Formula L β)) ψ →
      ∀ (l : List β), l.Nodup → (hcov : ∀ b ∈ ψ.freeVarSet, b ∈ l) →
        Provable S (∅ : Set (Formula L Empty)) (elimAllFormula l ψ hcov)
  | _, _, .hyp hm, _, _, _ => False.elim (Set.notMem_empty _ hm)
  | _, _, .mp (φ := φ₁) (ψ := φ₂) h₁₂ h₁, l, hnd, hcov => by
    obtain ⟨l₁, hnd₁, hdisj, hcov₁⟩ := freshDiffList φ₁.freeVarSet φ₁.freeVarSet_finite l
    have hnd' : (l₁ ++ l).Nodup :=
      List.nodup_append.mpr ⟨hnd₁, hnd, fun a ha b hb hab ↦ hdisj ha (hab ▸ hb)⟩
    have hcov₂ : ∀ b ∈ φ₂.freeVarSet, b ∈ l₁ ++ l :=
      fun b hb ↦ List.mem_append.mpr (.inr (hcov b hb))
    have h12 := provable_elimAllFormula h₁₂ (l₁ ++ l) hnd'
      fun b hb ↦ Or.elim (by simpa using hb) (hcov₁ b) (hcov₂ b)
    exact provable_of_elimAllFormula_append l₁ hnd₁ hdisj hcov hcov₂
      (.mp h12 (provable_elimAllFormula h₁ (l₁ ++ l) hnd' hcov₁))
  | _, _, .nec h, l, hnd, hcov => .nec (provable_elimAllFormula h l hnd hcov)
  | _, _, .gen h, l, hnd, hcov => .gen (provable_elimAllFormula h l hnd hcov)
  | _, _, @Provable.genFree _ _ _ _ inst x₀ ξ h, l, hnd, hcov => by
    obtain rfl : inst = inst₀ := Subsingleton.elim _ _
    have hgen_fresh : ∀ {l₀ : List β}, l₀.Nodup → x₀ ∉ l₀ →
        (hcov₀ : ∀ b ∈ (ξ.abstractVar x₀).freeVarSet, b ∈ l₀) →
        Provable S (∅ : Set (Formula L Empty))
          (elimAllFormula l₀ (ξ.abstractVar x₀) hcov₀).all := by
      intro l₀ hnd₀ hx₀ hcov₀
      have hξcov : ∀ b ∈ ξ.freeVarSet, b ∈ x₀ :: l₀ := fun b hb ↦ by
        by_cases hb' : b = x₀
        · exact hb' ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hcov₀ b (by simp [hb, hb']))
      have ih := provable_elimAllFormula h (x₀ :: l₀) (List.nodup_cons.mpr ⟨hx₀, hnd₀⟩) hξcov
      have heq := elimAllFormula_rot_abstractIdx x₀ hx₀ 0 (rotLastPerm l₀.length)
        (by ext; simp [rotLastPerm]) (fun j _ ↦ by simp [rotLastPerm]) (fun i ↦ Fin.elim0 i)
        ξ hξcov hcov₀
      have hcast := provable_castLE_eq (n := l₀.length + 1) rfl
        (provable_permBound (rotLastPerm l₀.length) ih)
      exact .gen (heq ▸ hcast)
    by_cases hx₀ : x₀ ∈ l
    · let l' := l.erase x₀
      have hcov_a : ∀ b ∈ (ξ.abstractVar x₀).freeVarSet, b ∈ l' := fun b hb ↦ by
        have hne : b ≠ x₀ :=
          fun (heq : b = x₀) ↦ (by simp : x₀ ∉ (ξ.abstractVar x₀).freeVarSet) (heq ▸ hb)
        exact (List.mem_erase_of_ne hne).mpr (hcov b hb)
      have h1 := hgen_fresh (hnd.erase x₀) hnd.not_mem_erase hcov_a
      have hlen : l'.length = l.length - 1 := List.length_erase_of_mem hx₀
      have hpos : 0 < l.length := List.length_pos_of_mem hx₀
      let τ := insertErasePerm l.length (l.idxOf x₀) (List.idxOf_lt_length_of_mem hx₀)
      have hperm := provable_permBound τ (provable_castLE_eq (by rw [hlen]; omega) (.weaken h1))
      have heq2 := elimAllFormula_insertErase hnd hx₀ 0 τ
        (fun v hv hne ↦ by
          have hidx := idxOf_erase_lt hnd hx₀ hv hne
          have hvl := List.idxOf_lt_length_of_mem hv
          have hxl := List.idxOf_lt_length_of_mem hx₀
          have harg : (⟨(l.erase x₀).idxOf v, by
                have := List.idxOf_lt_length_of_mem ((List.mem_erase_of_ne hne).mpr hv)
                have hlen' := List.length_erase_of_mem hx₀; omega⟩ : Fin l.length) =
              ⟨if l.idxOf v < l.idxOf x₀ then l.idxOf v else l.idxOf v - 1,
                by split_ifs <;> omega⟩ := Fin.ext hidx
          rw [harg]; dsimp only [τ, insertErasePerm]; split_ifs with hlt
          · simp [hlt]
          · have hne_idx : l.idxOf v ≠ l.idxOf x₀ := (List.idxOf_inj hv).not.mpr hne
            have hnotlt : ¬ (l.idxOf v - 1 < l.idxOf x₀) := by omega
            have hne_last : l.idxOf v - 1 ≠ l.length - 1 := by omega
            simp [hnotlt, hne_last, Fin.ext_iff]; omega)
        (fun i ↦ Fin.elim0 i) (ξ.abstractVar x₀).all hcov_a hcov
      change ((((elimAllFormula l' (ξ.abstractVar x₀) hcov_a).all.liftAt 1 l'.length).castLE
        _).permBound τ) = _ at heq2
      exact heq2 ▸ hperm
    · exact hgen_fresh hnd hx₀ hcov
  | _, _, .weaken (n := m) (φ := φ) h, l, hnd, hcov => by
    have hφcov : ∀ b ∈ φ.freeVarSet, b ∈ l := fun b hb ↦ hcov b (by simpa using hb)
    rw [elimAllFormula_liftAt l m φ hφcov hcov]
    exact .weaken (provable_elimAllFormula h l hnd hφcov)
  | _, _, .propI1 _ _, _, _, _ => .propI1 _ _ | _, _, .propI2 _ _ _, _, _, _ => .propI2 _ _ _
  | _, _, .propDNE _, _, _, _ => .propDNE _ | _, _, .axiomK _ _, _, _, _ => .axiomK _ _
  | _, _, .axiomT hT _, _, _, _ => .axiomT hT _ | _, _, .axiom4 h4 _, _, _, _ => .axiom4 h4 _
  | _, _, .allInst (n := m) θ t, l, hnd, hcov => by
    obtain ⟨l₁, hnd₁, hdisj, ht'⟩ := freshDiffList (termVarSetLeft t) (termVarSetLeft_finite t) l
    have hθ' : ∀ b ∈ θ.freeVarSet, b ∈ l₁ ++ l :=
      fun b hb ↦ List.mem_append.mpr (.inr (hcov b (by simp [hb])))
    have hcov' : ∀ b ∈ (θ.all.imp (θ.substLast t)).freeVarSet, b ∈ l₁ ++ l :=
      fun b hb ↦ List.mem_append.mpr (.inr (hcov b hb))
    have hθt : ∀ b ∈ (θ.substIdx le_rfl t).freeVarSet, b ∈ l₁ ++ l :=
      fun b hb ↦ hcov' b (Or.inr (by simpa [substLast_def] using hb))
    have hinst : Provable S (∅ : Set (Formula L Empty))
        (elimAllFormula (l₁ ++ l) (θ.all.imp (θ.substLast t)) hcov') := by
      change Provable S ∅ ((elimAllFormula (l₁ ++ l) θ hθ').all.imp
        (elimAllFormula (l₁ ++ l) (θ.substIdx le_rfl t) hθt))
      rw [elimAllFormula_substIdx (l₁ ++ l) le_rfl θ t hθ' ht' hθt]; exact .allInst _ _
    exact provable_of_elimAllFormula_append l₁ hnd₁ hdisj hcov hcov' hinst
  | _, _, .allDist _ _, _, _, _ => .allDist _ _
  | _, _, .allVac (n := m) θ, l, _, hcov => by
    change Provable S ∅ ((elimAllFormula l θ _).imp (elimAllFormula l (θ.liftAt 1 m) _).all)
    rw [elimAllFormula_liftAt l m θ (fun b hb ↦ hcov b (by simp [hb])) _]; exact .allVac _
  | _, _, .allNonempty (n := m) θ, l, _, hcov => by
    change Provable S ∅ ((elimAllFormula l (θ.liftAt 1 m) _).all.imp (elimAllFormula l θ _))
    rw [elimAllFormula_liftAt l m θ (fun b hb ↦ hcov b (by simp [hb])) _]; exact .allNonempty _

private lemma provable_of_relabel_empty {α : Type u'} {S : ModalSystemSpec} (e : Empty → α) :
    ∀ {n : ℕ} {φ : BoundedFormula L Empty n},
      Provable S (∅ : Set (Formula L Empty)) φ → Provable S (∅ : Set (Formula L α)) (φ.relabel e)
  | _, _, .hyp hm => False.elim (Set.notMem_empty _ hm)
  | _, _, .mp h₁ h₂ => .mp (provable_of_relabel_empty e h₁) (provable_of_relabel_empty e h₂)
  | _, _, .nec h => .nec (provable_of_relabel_empty e h)
  | _, _, .gen h => .gen (provable_of_relabel_empty e h)
  | _, _, @Provable.genFree _ _ _ _ _ x _ _ => Empty.elim x
  | _, _, .weaken h => by simpa [relabel_liftAt] using .weaken (provable_of_relabel_empty e h)
  | _, _, .propI1 _ _ => .propI1 _ _ | _, _, .propI2 _ _ _ => .propI2 _ _ _
  | _, _, .propDNE _ => .propDNE _ | _, _, .axiomK _ _ => .axiomK _ _
  | _, _, .axiomT hT _ => .axiomT hT _ | _, _, .axiom4 h4 _ => .axiom4 h4 _
  | _, _, .allInst θ t => by
    simpa [relabel_imp, relabel_all, relabel_substLast] using
      .allInst (θ.relabel e) (t.relabel (Sum.map e id))
  | _, _, .allDist _ _ => .allDist _ _
  | _, _, .allVac θ => by
    simpa [relabel_imp, relabel_all, relabel_liftAt] using .allVac (θ.relabel e)
  | _, _, .allNonempty θ => by
    simpa [relabel_imp, relabel_all, relabel_liftAt] using .allNonempty (θ.relabel e)

private def backSubstEnv {α : Type u'} (xs : List α) (k n : ℕ) (_hk : k = xs.length) :
    Fin (k + n) → L.Term (α ⊕ Fin n) := fun j ↦
  if hj : j.val < xs.length then Term.var (.inl xs[j.val])
  else Term.var (.inr ⟨j.val - xs.length, by have := j.isLt; omega⟩)

private lemma elimAllTerm_relabel_substBound {α : Type u'} {β : Type v'} [DecidableEq β]
    {g : α → β} (hg : Function.Injective g) (xs : List α) {n : ℕ} (t : L.Term (α ⊕ Fin n))
    (ht : ∀ b ∈ termVarSetLeft (t.relabel (Sum.map g id)), b ∈ xs.map g) :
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
    ∀ {n : ℕ} (φ : BoundedFormula L α n) (hcov : ∀ b ∈ (φ.relabel g).freeVarSet, b ∈ xs.map g),
      ((elimAllFormula (xs.map g) (φ.relabel g) hcov).relabel Empty.elim).substBound
          (backSubstEnv (L := L) xs (xs.map g).length n (List.length_map g)) = φ
  | _, .falsum, _ => rfl
  | n, .rel R ts, _ => by
    simp only [relabel_rel, elimAllFormula, substBound_rel, termSubstBound_def']
    congr 1; funext i; exact elimAllTerm_relabel_substBound hg xs (ts i) _
  | n, .imp φ₁ φ₂, _ => by
    simp only [relabel_imp, elimAllFormula, substBound_imp]
    rw [elimAllFormula_relabel_substBound hg xs φ₁ _, elimAllFormula_relabel_substBound hg xs φ₂ _]
  | n, .all φ, _ => by
    simp only [relabel_all, elimAllFormula, substBound_all]; congr 1
    have hsnoc : Fin.snoc (fun i : Fin ((xs.map g).length + n) ↦
          ((backSubstEnv (L := L) xs (xs.map g).length n (List.length_map g) i).relabel
            (Sum.map id Fin.castSucc))) (Term.var (.inr (Fin.last n))) =
        backSubstEnv (L := L) xs (xs.map g).length (n + 1) (List.length_map g) := by
      funext j; refine Fin.lastCases ?_ (fun q ↦ ?_) j
      · have hnot : ¬ ((xs.map g).length + n < xs.length) := by simp
        simp only [Fin.snoc_last, backSubstEnv, Fin.val_last, hnot, ↓reduceDIte]; congr 2; ext; simp
      · by_cases hq : q.val < xs.length <;> simp [backSubstEnv, hq, Term.relabel]
    rw [hsnoc]; exact elimAllFormula_relabel_substBound hg xs φ _
  | n, .box φ, _ => by
    simp only [relabel_box, elimAllFormula, substBound_box]
    exact congrArg BoundedFormula.box (elimAllFormula_relabel_substBound hg xs φ _)

/-- Variable retraction along an injection `g : α → β`: `∅ ⊢_S φ.relabel g` over `β` implies
`∅ ⊢_S φ` over `α` (holding for arbitrary, possibly empty or finite, `α`). -/
theorem provable_of_relabel_inj {α : Type u'} {β : Type v'} {S : ModalSystemSpec}
    {g : α → β} (hg : Function.Injective g) {n : ℕ} {φ : BoundedFormula L α n}
    (h : Provable S (∅ : Set (Formula L β)) (φ.relabel g)) :
    Provable S (∅ : Set (Formula L α)) φ := by
  classical
  let xs : List α := φ.freeVarFinset.toList
  have hcov : ∀ b ∈ (φ.relabel g).freeVarSet, b ∈ xs.map g := by
    intro b hb; rw [freeVarSet_relabel] at hb; obtain ⟨a, ha, rfl⟩ := hb
    exact List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ((mem_freeVarFinset_iff φ a).mpr ha), rfl⟩
  have h1 := provable_elimAllFormula h (xs.map g) ((Finset.nodup_toList _).map hg) hcov
  have h2 := provable_of_relabel_empty (Empty.elim : Empty → α) h1
  have h3 := provable_substBound_of_provable _ h2
    (backSubstEnv (L := L) xs (xs.map g).length n (List.length_map g))
  rwa [elimAllFormula_relabel_substBound hg xs φ hcov] at h3

/-- Arbitrary-type variable conservativity: for any (possibly empty or finite) `α` and any `U`,
`∅ ⊢_S φ.relabel Sum.inl` over `α ⊕ U` implies `∅ ⊢_S φ` over `α`. -/
theorem provable_of_relabel_inl {α : Type u'} {U : Type v'} {S : ModalSystemSpec}
    {n : ℕ} {φ : BoundedFormula L α n}
    (h : Provable S (∅ : Set (Formula L (α ⊕ U))) (φ.relabel Sum.inl)) :
    Provable S (∅ : Set (Formula L α)) φ :=
  provable_of_relabel_inj Sum.inl_injective h

end BoundPermAndConservativity

end BoundedFormula

end QuantifiedModal

end PaperLib
