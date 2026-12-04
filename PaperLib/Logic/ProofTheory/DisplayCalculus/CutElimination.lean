/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.ProofTheory.DisplayCalculus.Rules

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Belnap Cut Elimination for Proper Display Calculi

Full constructive Belnap-style cut elimination for the proper display calculus $\mathbf{D.LE}$
over an arbitrary lattice-expansion signature `LESig.{u}` extended with an arbitrary set
`RSet : Set (AnalyticStructuralRule sig)` of analytic structural rules.

Because every rule in `RSet` is purely structural, linear in its conclusion, and closed under
arbitrary structural valuations, Belnap's display-calculus conditions hold unconditionally. The
proof proceeds via a two-stage parametric replacement induction on the size of the cut formula
and the sizes of cut-free subderivations. All results are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `DisplayCalculus.CutFreeProvable.cut`: admissibility of the cut rule for cut-free
  derivations in $\mathbf{D.LE} + R$.
- `DisplayCalculus.DisplayDeriv.cut_elimination`: transformation of any derivation with
  cut into a cut-free derivation of the same sequent.
- `DisplayCalculus.provable_iff_cutFreeProvable`: equivalence between provability with
  cut and cut-free provability in $\mathbf{D.LE} + R$.

## References

- N. D. Belnap Jr., *Display logic*, J. Philos. Logic **11** (1982), no. 4, 375–417.
- G. Greco, M. Ma, A. Palmigiano, A. Tzimoulis, and Z. Zhao, *Unified correspondence as a
  proof-theoretic tool*, J. Logic Comput. **28** (2018), no. 7, 1367–1442
  (`arXiv:1603.08204`, `doi:10.48550/arxiv.1603.08204`).

## Tags

display calculus, cut elimination, Belnap, proof theory, lattice expansion
-/

public section

universe u w

namespace DisplayCalculus

section ParametricReplacement

variable {sig : LESig.{u}} {α : Type w}

/-- Parametric replacement relation on structures: `ReplaceStruct s₀ A U X₁ X₂` holds when `X₂`
is obtained from `X₁` by replacing zero or more occurrences of `.form s₀ A` by `U`. -/
private inductive ReplaceStruct (s₀ : SortTag) (A : Formula sig α) (U : Struct sig α s₀) :
    {s : SortTag} → Struct sig α s → Struct sig α s → Prop
  | refl {s : SortTag} (X : Struct sig α s) : ReplaceStruct s₀ A U X X
  | here : ReplaceStruct s₀ A U (.form s₀ A) U
  | op {s : SortTag} (o : StructOp sig s)
      {args₁ args₂ : (i : Fin o.arity) → Struct sig α (s.act (o.ot i))} :
      (∀ i, ReplaceStruct s₀ A U (args₁ i) (args₂ i)) →
      ReplaceStruct s₀ A U (.op o args₁) (.op o args₂)

/-- Componentwise parametric replacement relation on sequents. -/
private def ReplaceSeq (s₀ : SortTag) (A : Formula sig α) (U : Struct sig α s₀)
    (S₁ S₂ : Sequent sig α) : Prop :=
  ReplaceStruct s₀ A U S₁.1 S₂.1 ∧ ReplaceStruct s₀ A U S₁.2 S₂.2

private theorem ReplaceStruct.of_heq {s₀ s₁ s₂ : SortTag} {A : Formula sig α}
    {U : Struct sig α s₀} {X₁ X₂ : Struct sig α s₁} {Y₁ Y₂ : Struct sig α s₂}
    (hs : s₁ = s₂) (h₁ : HEq X₁ Y₁) (h₂ : HEq X₂ Y₂)
    (h : ReplaceStruct s₀ A U X₁ X₂) : ReplaceStruct s₀ A U Y₁ Y₂ := by
  subst hs
  cases eq_of_heq h₁
  cases eq_of_heq h₂
  exact h

private theorem ReplaceStruct.inv_op {s₀ s : SortTag} {A : Formula sig α} {U : Struct sig α s₀}
    {o : StructOp sig s} {args₁ : (i : Fin o.arity) → Struct sig α (s.act (o.ot i))}
    {Z : Struct sig α s} (h : ReplaceStruct s₀ A U (.op o args₁) Z) :
    ∃ args₂, Z = .op o args₂ ∧ ∀ i, ReplaceStruct s₀ A U (args₁ i) (args₂ i) := by
  cases h with
  | refl => exact ⟨args₁, rfl, fun i ↦ .refl (args₁ i)⟩
  | op _ hargs => exact ⟨_, rfl, hargs⟩

private theorem ReplaceStruct.inv_form_ne {s₀ s : SortTag} {A B : Formula sig α}
    {U : Struct sig α s₀} {Z : Struct sig α s} (hs : s₀ ≠ s)
    (h : ReplaceStruct s₀ A U (.form s B) Z) : Z = .form s B := by
  cases h with
  | refl => rfl
  | here => exact absurd rfl hs

private theorem ReplaceSeq.mkOrientedSeq_of {s₀ h : SortTag} {A : Formula sig α}
    {U : Struct sig α s₀} {X₁ X₂ : Struct sig α h} {Y₁ Y₂ : Struct sig α h.flip}
    (hX : ReplaceStruct s₀ A U X₁ X₂) (hY : ReplaceStruct s₀ A U Y₁ Y₂) :
    ReplaceSeq s₀ A U (mkOrientedSeq X₁ Y₁) (mkOrientedSeq X₂ Y₂) := by
  cases h with
  | fSort => exact ⟨hX, hY⟩
  | gSort => exact ⟨hY, hX⟩

private theorem ReplaceSeq.inv_mkOrientedSeq {s₀ h : SortTag} {A : Formula sig α}
    {U : Struct sig α s₀} {X₁ : Struct sig α h} {Y₁ : Struct sig α h.flip}
    {S₂ : Sequent sig α} (hrep : ReplaceSeq s₀ A U (mkOrientedSeq X₁ Y₁) S₂) :
    ∃ (X₂ : Struct sig α h) (Y₂ : Struct sig α h.flip),
      S₂ = mkOrientedSeq X₂ Y₂ ∧
      ReplaceStruct s₀ A U X₁ X₂ ∧
      ReplaceStruct s₀ A U Y₁ Y₂ := by
  rcases S₂ with ⟨Γ, Δ⟩
  cases h with
  | fSort => exact ⟨Γ, Δ, rfl, hrep.1, hrep.2⟩
  | gSort => exact ⟨Δ, Γ, rfl, hrep.2, hrep.1⟩

private theorem ReplaceSeq.liftDisplayStep_bwd {s₀ s : SortTag} {A : Formula sig α}
    {U : Struct sig α s₀} (o : sig.Op s) (k : Fin (sig.arity o))
    (args : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i)))
    (Y : Struct sig α s.flip) {S₂' : Sequent sig α}
    (hrep : ReplaceSeq s₀ A U (mkOrientedSeq (.op (.prim o) args) Y) S₂') :
    ∃ S₁',
      ReplaceSeq s₀ A U
        (mkOrientedSeq (args k) (.op (sig.resStructOp o k) (resArgs o k args Y))) S₁' ∧
      DisplayStep sig α S₁' S₂' := by
  rcases ReplaceSeq.inv_mkOrientedSeq hrep with ⟨X', Y', rfl, hX, hY⟩
  rcases ReplaceStruct.inv_op hX with ⟨args', rfl, hargs⟩
  refine ⟨mkOrientedSeq (args' k) (.op (sig.resStructOp o k) (resArgs o k args' Y')), ?_,
    .bwd o k args' Y'⟩
  refine ReplaceSeq.mkOrientedSeq_of (hargs k) (.op (sig.resStructOp o k) fun i ↦ ?_)
  let j : Fin (sig.arity o) := i.cast (sig.resStructOp_arity o k)
  have hot : (sig.resStructOp o k).ot i = OrderType.resOT (sig.ot o) k j := by
    have h := sig.resStructOp_ot o k j
    simpa [j] using h
  by_cases hik : i.val = k.val
  · have hjk : j = k := Fin.ext hik
    have hsort : s.flip =
        (OrderType.resSort s (sig.ot o k)).act ((sig.resStructOp o k).ot i) := by
      rw [hot, hjk, OrderType.act_resOT_self]
    exact ReplaceStruct.of_heq hsort
      (resArgs_heq_self o k args Y i hik).symm
      (resArgs_heq_self o k args' Y' i hik).symm hY
  · have hjk : j ≠ k := fun h ↦ hik (congrArg Fin.val h)
    have hsort : s.act (sig.ot o j) =
        (OrderType.resSort s (sig.ot o k)).act ((sig.resStructOp o k).ot i) := by
      rw [hot, OrderType.act_resOT_ne s (sig.ot o) hjk]
    exact ReplaceStruct.of_heq hsort
      (resArgs_heq_ne o k args Y i hik).symm
      (resArgs_heq_ne o k args' Y' i hik).symm (hargs j)

private theorem ReplaceSeq.liftDisplayStep_fwd {s₀ s : SortTag} {A : Formula sig α}
    {U : Struct sig α s₀} (o : sig.Op s) (k : Fin (sig.arity o))
    (args : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i)))
    (Y : Struct sig α s.flip) {S₂' : Sequent sig α}
    (hrep : ReplaceSeq s₀ A U
      (mkOrientedSeq (args k) (.op (sig.resStructOp o k) (resArgs o k args Y))) S₂') :
    ∃ S₁', ReplaceSeq s₀ A U (mkOrientedSeq (.op (.prim o) args) Y) S₁' ∧
      DisplayStep sig α S₁' S₂' := by
  rcases ReplaceSeq.inv_mkOrientedSeq hrep with ⟨Xk', Z', rfl, hXk, hZ⟩
  rcases ReplaceStruct.inv_op hZ with ⟨rargs', rfl, hrargs⟩
  have hsort_k :
      (OrderType.resSort s (sig.ot o k)).act
        ((sig.resStructOp o k).ot (k.cast (sig.resStructOp_arity o k).symm)) = s.flip := by
    rw [sig.resStructOp_ot o k k, OrderType.act_resOT_self]
  have hsort_ne : ∀ (j : Fin (sig.arity o)), j ≠ k →
      (OrderType.resSort s (sig.ot o k)).act
        ((sig.resStructOp o k).ot (j.cast (sig.resStructOp_arity o k).symm)) =
        s.act (sig.ot o j) := by
    intro j hjk
    rw [sig.resStructOp_ot o k j, OrderType.act_resOT_ne s (sig.ot o) hjk]
  let Y' : Struct sig α s.flip :=
    cast (congrArg (Struct sig α) hsort_k) (rargs' (k.cast (sig.resStructOp_arity o k).symm))
  let args' : (j : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o j)) := fun j ↦
    if hjk : j = k then hjk.symm ▸ Xk'
    else cast (congrArg (Struct sig α) (hsort_ne j hjk))
      (rargs' (j.cast (sig.resStructOp_arity o k).symm))
  have hargs'_k : args' k = Xk' := by simp [args']
  have hargs'_ne : ∀ (j : Fin (sig.arity o)) (hjk : j ≠ k),
      args' j = cast (congrArg (Struct sig α) (hsort_ne j hjk))
        (rargs' (j.cast (sig.resStructOp_arity o k).symm)) := by
    intro j hjk
    dsimp only [args']
    split_ifs with h
    · exact absurd h hjk
    · rfl
  have hres_eq : resArgs o k args' Y' = rargs' := by
    funext i
    apply eq_of_heq
    by_cases hik : i.val = k.val
    · have hik' : k.cast (sig.resStructOp_arity o k).symm = i := Fin.ext hik.symm
      have h1 : HEq (resArgs o k args' Y' i) Y' := resArgs_heq_self o k args' Y' i hik
      have h2 : HEq Y' (rargs' (k.cast (sig.resStructOp_arity o k).symm)) := cast_heq _ _
      have h3 : HEq (rargs' (k.cast (sig.resStructOp_arity o k).symm)) (rargs' i) := by
        cases hik'; rfl
      exact h1.trans (h2.trans h3)
    · let j : Fin (sig.arity o) := i.cast (sig.resStructOp_arity o k)
      have hjk : j ≠ k := fun h ↦ hik (congrArg Fin.val h)
      have hij : j.cast (sig.resStructOp_arity o k).symm = i := Fin.ext rfl
      have h1 : HEq (resArgs o k args' Y' i) (args' j) := resArgs_heq_ne o k args' Y' i hik
      have h2 : HEq (args' j) (rargs' (j.cast (sig.resStructOp_arity o k).symm)) := by
        rw [hargs'_ne j hjk]
        exact cast_heq _ _
      have h3 : HEq (rargs' (j.cast (sig.resStructOp_arity o k).symm)) (rargs' i) := by
        cases hij; rfl
      exact h1.trans (h2.trans h3)
  refine ⟨mkOrientedSeq (.op (.prim o) args') Y', ?_, ?_⟩
  · refine ReplaceSeq.mkOrientedSeq_of (.op (.prim o) fun j ↦ ?_) ?_
    · by_cases hjk : j = k
      · subst hjk
        rw [hargs'_k]
        exact hXk
      · have hj_ne : (j.cast (sig.resStructOp_arity o k).symm).val ≠ k.val :=
          fun h ↦ hjk (Fin.ext h)
        have h1 :
            HEq (resArgs o k args Y (j.cast (sig.resStructOp_arity o k).symm)) (args j) := by
          have h := resArgs_heq_ne o k args Y (j.cast (sig.resStructOp_arity o k).symm) hj_ne
          have hjj :
              (j.cast (sig.resStructOp_arity o k).symm).cast (sig.resStructOp_arity o k) = j :=
            Fin.ext rfl
          have h' :
              HEq (args ((j.cast (sig.resStructOp_arity o k).symm).cast
                (sig.resStructOp_arity o k))) (args j) := by
            cases hjj; rfl
          exact h.trans h'
        have h2 : HEq (rargs' (j.cast (sig.resStructOp_arity o k).symm)) (args' j) := by
          rw [hargs'_ne j hjk]
          exact (cast_heq _ _).symm
        exact ReplaceStruct.of_heq (hsort_ne j hjk) h1 h2
          (hrargs (j.cast (sig.resStructOp_arity o k).symm))
    · have h1 : HEq (resArgs o k args Y (k.cast (sig.resStructOp_arity o k).symm)) Y :=
        resArgs_heq_self o k args Y (k.cast (sig.resStructOp_arity o k).symm) rfl
      have h2 : HEq (rargs' (k.cast (sig.resStructOp_arity o k).symm)) Y' :=
        (cast_heq _ _).symm
      exact ReplaceStruct.of_heq hsort_k h1 h2
        (hrargs (k.cast (sig.resStructOp_arity o k).symm))
  · have hstep' := DisplayStep.fwd o k args' Y'
    rw [hargs'_k, hres_eq] at hstep'
    exact hstep'

private theorem ReplaceSeq.liftDisplayStep {s₀ : SortTag} {A : Formula sig α}
    {U : Struct sig α s₀} {S₁ S₂ S₂' : Sequent sig α}
    (hstep : DisplayStep sig α S₁ S₂) (hrep : ReplaceSeq s₀ A U S₂ S₂') :
    ∃ S₁', ReplaceSeq s₀ A U S₁ S₁' ∧ DisplayStep sig α S₁' S₂' := by
  cases hstep with
  | bwd o k args Y => exact ReplaceSeq.liftDisplayStep_bwd o k args Y hrep
  | fwd o k args Y => exact ReplaceSeq.liftDisplayStep_fwd o k args Y hrep

private theorem MStruct.occCount_arg_le_op {s : SortTag} (o : StructOp sig s)
    (args : (i : Fin o.arity) → MStruct sig (s.act (o.ot i)))
    (i : Fin o.arity) (t : SortTag) (id : ℕ) :
    (args i).occCount t id ≤ (MStruct.op o args).occCount t id := by
  rw [MStruct.occCount_op]
  exact Finset.single_le_sum (f := fun k ↦ (args k).occCount t id)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

private theorem mstruct_inst_congr_of_occCount {ρ₁ ρ₂ : (t : SortTag) → ℕ → Struct sig α t}
    {s : SortTag} (M : MStruct sig s)
    (h : ∀ t id, 0 < M.occCount t id → ρ₁ t id = ρ₂ t id) :
    M.inst ρ₁ = M.inst ρ₂ := by
  induction M with
  | mvar s j =>
    rw [MStruct.inst_mvar, MStruct.inst_mvar]
    exact h s j (by simp)
  | op o args ih =>
    simp only [MStruct.inst_op]
    congr 1
    funext i
    refine ih i fun t id hpos ↦ h t id ?_
    exact lt_of_lt_of_le hpos (MStruct.occCount_arg_le_op o args i t id)

private theorem ReplaceStruct.mstruct_inst {s₀ s : SortTag} {A : Formula sig α}
    {U : Struct sig α s₀} {ρ ρ' : (t : SortTag) → ℕ → Struct sig α t}
    (hρ : ∀ t id, ReplaceStruct s₀ A U (ρ t id) (ρ' t id)) (M : MStruct sig s) :
    ReplaceStruct s₀ A U (M.inst ρ) (M.inst ρ') := by
  induction M with
  | mvar s j =>
    rw [MStruct.inst_mvar, MStruct.inst_mvar]
    exact hρ s j
  | op o args ih =>
    rw [MStruct.inst_op, MStruct.inst_op]
    exact .op o ih

private theorem exists_val_of_replace_mstruct {s₀ s : SortTag} {A : Formula sig α}
    {U : Struct sig α s₀} {ρ : (t : SortTag) → ℕ → Struct sig α t}
    (M : MStruct sig s) (hlin : ∀ t id, M.occCount t id ≤ 1)
    {Z : Struct sig α s} (h : ReplaceStruct s₀ A U (M.inst ρ) Z) :
    ∃ ρ' : (t : SortTag) → ℕ → Struct sig α t,
      M.inst ρ' = Z ∧
      (∀ t id, ReplaceStruct s₀ A U (ρ t id) (ρ' t id)) ∧
      (∀ t id, M.occCount t id = 0 → ρ' t id = ρ t id) := by
  classical
  induction M with
  | mvar s j =>
    rw [MStruct.inst_mvar] at h
    refine ⟨fun t id ↦ if ht : t = s then if id = j then ht ▸ Z else ρ t id else ρ t id,
      ?_, ?_, ?_⟩
    · simp
    · intro t id
      by_cases ht : t = s
      · subst ht
        by_cases hj : id = j
        · subst hj; simpa using h
        · simp only [↓reduceDIte, hj, ↓reduceIte]; exact .refl _
      · simp only [ht, ↓reduceDIte]; exact .refl _
    · intro t id hzero
      simp only [MStruct.occCount_mvar] at hzero
      by_cases ht : t = s
      · subst ht
        have hj : id ≠ j := by
          intro heq
          subst heq
          simp at hzero
        simp [hj]
      · simp [ht]
  | op o args ih =>
    rw [MStruct.inst_op] at h
    rcases ReplaceStruct.inv_op h with ⟨argsZ, rfl, hargs⟩
    have hlin_arg : ∀ i t id, (args i).occCount t id ≤ 1 := fun i t id ↦
      le_trans (MStruct.occCount_arg_le_op o args i t id) (hlin t id)
    have huniq : ∀ t id i₁ i₂,
        0 < (args i₁).occCount t id → 0 < (args i₂).occCount t id → i₁ = i₂ := by
      intro t id i₁ i₂ h₁ h₂
      by_contra hne
      have h1 := hlin t id
      rw [MStruct.occCount_op] at h1
      have hsub : ∑ k ∈ ({i₁, i₂} : Finset (Fin o.arity)), (args k).occCount t id ≤
          ∑ k, (args k).occCount t id :=
        Finset.sum_le_sum_of_subset (f := fun k ↦ (args k).occCount t id)
          (Finset.subset_univ {i₁, i₂})
      rw [Finset.sum_pair hne] at hsub
      omega
    have hex_i : ∀ i, ∃ ρi : (t : SortTag) → ℕ → Struct sig α t,
        (args i).inst ρi = argsZ i ∧
        (∀ t id, ReplaceStruct s₀ A U (ρ t id) (ρi t id)) ∧
        (∀ t id, (args i).occCount t id = 0 → ρi t id = ρ t id) :=
      fun i ↦ ih i (hlin_arg i) (hargs i)
    let ρi : Fin o.arity → (t : SortTag) → ℕ → Struct sig α t := fun i ↦ (hex_i i).choose
    have hρi_inst : ∀ i, (args i).inst (ρi i) = argsZ i := fun i ↦ (hex_i i).choose_spec.1
    have hρi_rep : ∀ i t id, ReplaceStruct s₀ A U (ρ t id) (ρi i t id) :=
      fun i ↦ (hex_i i).choose_spec.2.1
    let ρ' : (t : SortTag) → ℕ → Struct sig α t := fun t id ↦
      if hex : ∃ i, 0 < (args i).occCount t id then ρi hex.choose t id else ρ t id
    refine ⟨ρ', ?_, ?_, ?_⟩
    · simp only [MStruct.inst_op]
      congr 1
      funext i
      rw [← hρi_inst i]
      refine mstruct_inst_congr_of_occCount (args i) fun t id hpos ↦ ?_
      dsimp only [ρ']
      split_ifs with hex'
      · have heq : hex'.choose = i := huniq t id hex'.choose i hex'.choose_spec hpos
        rw [heq]
      · exact absurd ⟨i, hpos⟩ hex'
    · intro t id
      dsimp only [ρ']
      split_ifs with hex
      · exact hρi_rep hex.choose t id
      · exact .refl _
    · intro t id hzero
      dsimp only [ρ']
      have hno : ¬ ∃ i, 0 < (args i).occCount t id := by
        rintro ⟨i, hi⟩
        have hle := MStruct.occCount_arg_le_op o args i t id
        omega
      exact dite_eq_right_iff.mpr (fun h ↦ absurd h hno)

private theorem ReplaceSeq.liftAnalyticRule {s₀ : SortTag} {A : Formula sig α}
    {U : Struct sig α s₀} (r : AnalyticStructuralRule sig)
    (ρ : (t : SortTag) → ℕ → Struct sig α t) {S' : Sequent sig α}
    (hrep : ReplaceSeq s₀ A U (r.concl.inst ρ) S') :
    ∃ ρ' : (t : SortTag) → ℕ → Struct sig α t,
      r.concl.inst ρ' = S' ∧
      ∀ i : Fin r.numPrem,
        ReplaceSeq s₀ A U ((r.premises i).inst ρ) ((r.premises i).inst ρ') := by
  classical
  rcases r with ⟨numPrem, premises, ⟨Φ, Ψ⟩, hlin, hsub⟩
  rcases S' with ⟨Γ', Δ'⟩
  have hrep' : ReplaceStruct s₀ A U (Φ.inst ρ) Γ' ∧ ReplaceStruct s₀ A U (Ψ.inst ρ) Δ' := by
    simpa only [ReplaceSeq, MSequent.inst_mk] using hrep
  have hlin₁ : ∀ t id, Φ.occCount t id ≤ 1 := fun t id ↦ by
    have h := hlin t id; simp only [MSequent.occCount_mk] at h; omega
  have hlin₂ : ∀ t id, Ψ.occCount t id ≤ 1 := fun t id ↦ by
    have h := hlin t id; simp only [MSequent.occCount_mk] at h; omega
  rcases exists_val_of_replace_mstruct Φ hlin₁ hrep'.1 with ⟨ρ₁, hinst₁, hrep₁, _⟩
  rcases exists_val_of_replace_mstruct Ψ hlin₂ hrep'.2 with ⟨ρ₂, hinst₂, hrep₂, _⟩
  let ρ' : (t : SortTag) → ℕ → Struct sig α t := fun t id ↦
    if 0 < Φ.occCount t id then ρ₁ t id else ρ₂ t id
  have hρ' : ∀ t id, ReplaceStruct s₀ A U (ρ t id) (ρ' t id) := by
    intro t id
    dsimp only [ρ']
    split_ifs
    · exact hrep₁ t id
    · exact hrep₂ t id
  refine ⟨ρ', ?_, fun i ↦ ?_⟩
  · simp only [MSequent.inst_mk, Prod.mk.injEq]
    constructor
    · rw [← hinst₁]
      refine mstruct_inst_congr_of_occCount Φ fun t id hpos ↦ ?_
      simp [ρ', hpos]
    · rw [← hinst₂]
      refine mstruct_inst_congr_of_occCount Ψ fun t id hpos ↦ ?_
      have hzero : ¬ 0 < Φ.occCount t id := by
        have h := hlin t id; simp only [MSequent.occCount_mk] at h; omega
      simp [ρ', hzero]
  · rcases hpi : premises i with ⟨P₁, P₂⟩
    dsimp only
    rw [hpi]
    simp only [ReplaceSeq, MSequent.inst_mk]
    exact ⟨ReplaceStruct.mstruct_inst hρ' P₁, ReplaceStruct.mstruct_inst hρ' P₂⟩

end ParametricReplacement

section BelnapCutElimination

variable {sig : LESig.{u}} {RSet : Set (AnalyticStructuralRule sig)} {α : Type w}

/-- Right-principal cut data for formula `A` with antecedent structure `Γ`: encodes the premise
provability witnesses available immediately above a right introduction of `A`. -/
private def RightPrincipal (sig : LESig.{u}) (RSet : Set (AnalyticStructuralRule sig))
    {α : Type w} (Γ : Struct sig α .fSort) : Formula sig α → Prop
  | .atom a => CutFreeProvable sig RSet α (Γ, .form .gSort (.atom a))
  | .top => True
  | .bot => CutFreeProvable sig RSet α (Γ, .botCheck)
  | .and A B =>
      CutFreeProvable sig RSet α (Γ, .form .gSort A) ∧
      CutFreeProvable sig RSet α (Γ, .form .gSort B)
  | .or A B =>
      CutFreeProvable sig RSet α (Γ, .form .gSort A) ∨
      CutFreeProvable sig RSet α (Γ, .form .gSort B)
  | .app (s := .fSort) f B =>
      ∃ Ξ, Γ = .op (.prim f) Ξ ∧
        ∀ i, CutFreeProvable sig RSet α (mkFormulaSeq (Ξ i) (B i))
  | .app (s := .gSort) g B =>
      CutFreeProvable sig RSet α
        (Γ, .op (.prim g) (fun i ↦ .form (SortTag.gSort.act (sig.ot g i)) (B i)))

private theorem cut_oriented {h : SortTag} {B : Formula sig α}
    {X : Struct sig α h} {R : Struct sig α h.flip}
    (hcut : ∀ Γ Δ, CutFreeProvable sig RSet α (Γ, .form .gSort B) →
      CutFreeProvable sig RSet α (.form .fSort B, Δ) → CutFreeProvable sig RSet α (Γ, Δ))
    (hX : CutFreeProvable sig RSet α (mkFormulaSeq X B))
    (hR : CutFreeProvable sig RSet α (mkOrientedSeq (.form h B) R)) :
    CutFreeProvable sig RSet α (mkOrientedSeq X R) := by
  cases h with
  | fSort => exact hcut X R hX hR
  | gSort => exact hcut R X hR hX

/-- Replace all formula arguments of a primitive structural connective `o` by structures `Ξ` using
single-formula cuts on each argument formula `B i`. -/
private theorem cut_op_coords {s : SortTag} (o : sig.Op s)
    (B : Fin (sig.arity o) → Formula sig α)
    (Ξ : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i)))
    (Y : Struct sig α s.flip)
    (hcut : ∀ (i : Fin (sig.arity o)) Γ Δ,
      CutFreeProvable sig RSet α (Γ, .form .gSort (B i)) →
      CutFreeProvable sig RSet α (.form .fSort (B i), Δ) →
      CutFreeProvable sig RSet α (Γ, Δ))
    (hprems : ∀ i, CutFreeProvable sig RSet α (mkFormulaSeq (Ξ i) (B i)))
    (hbase : CutFreeProvable sig RSet α
      (mkOrientedSeq (.op (.prim o) (fun i ↦ .form (s.act (sig.ot o i)) (B i))) Y)) :
    CutFreeProvable sig RSet α (mkOrientedSeq (.op (.prim o) Ξ) Y) := by
  let mix (k : ℕ) : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i)) :=
    fun i ↦ if i.val < k then Ξ i else .form (s.act (sig.ot o i)) (B i)
  have hstep : ∀ k, k ≤ sig.arity o →
      CutFreeProvable sig RSet α (mkOrientedSeq (.op (.prim o) (mix k)) Y) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : mix 0 = fun i ↦ .form (s.act (sig.ot o i)) (B i) := by
        funext i; simp [mix]
      rw [h0]; exact hbase
    | succ k ih =>
      intro hk
      rcases ih (Nat.le_of_succ_le hk) with ⟨dk⟩
      let idx : Fin (sig.arity o) := ⟨k, hk⟩
      have hd_fwd : CutFreeProvable sig RSet α
          (mkOrientedSeq (mix k idx)
            (.op (sig.resStructOp o idx) (resArgs o idx (mix k) Y))) :=
        ⟨.display (.fwd o idx (mix k) Y) dk⟩
      have hmix_k : mix k idx = .form (s.act (sig.ot o idx)) (B idx) := by
        simp [mix, idx]
      rw [hmix_k] at hd_fwd
      have hd_cut := cut_oriented (hcut idx) (hprems idx) hd_fwd
      have hmix_succ : Ξ idx = mix (k + 1) idx := by
        simp [mix, idx]
      have hres : resArgs o idx (mix k) Y = resArgs o idx (mix (k + 1)) Y := by
        refine resArgs_congr o idx (fun i hi ↦ ?_) Y
        have hne : i.val ≠ k := fun h ↦ hi (Fin.ext h)
        by_cases hlt : i.val < k
        · have hlt' : i.val < k + 1 := Nat.lt_succ_of_lt hlt
          simp [mix, hlt, hlt']
        · have hlt' : ¬ i.val < k + 1 := by omega
          simp [mix, hlt, hlt']
      rw [hmix_succ, hres] at hd_cut
      rcases hd_cut with ⟨d'⟩
      exact ⟨.display (.bwd o idx (mix (k + 1)) Y) d'⟩
  have hfull : mix (sig.arity o) = Ξ := by
    funext i; simp [mix, i.isLt]
  rw [← hfull]
  exact hstep (sig.arity o) (le_refl _)

private theorem cut_step_display {s₀ : SortTag} {A : Formula sig α} {U : Struct sig α s₀}
    {n : ℕ}
    (ih : ∀ m < n, ∀ {S : Sequent sig α} (S' : Sequent sig α) (d : CutFreeDeriv sig RSet α S),
      d.size ≤ m → ReplaceSeq s₀ A U S S' → CutFreeProvable sig RSet α S')
    {S₁ S₂ : Sequent sig α} (S₂' : Sequent sig α) (hstep : DisplayStep sig α S₁ S₂)
    (d : CutFreeDeriv sig RSet α S₁) (hsz : (CutFreeDeriv.display hstep d).size ≤ n)
    (hrep : ReplaceSeq s₀ A U S₂ S₂') :
    CutFreeProvable sig RSet α S₂' := by
  rcases ReplaceSeq.liftDisplayStep hstep hrep with ⟨S₁', hrep₁, hstep'⟩
  have hlt := Nat.lt_of_lt_of_le (CutFreeDeriv.size_display_lt hstep d) hsz
  rcases ih d.size hlt S₁' d (le_refl _) hrep₁ with ⟨d'⟩
  exact ⟨.display hstep' d'⟩

private theorem cut_step_topHatW {s₀ : SortTag} {A : Formula sig α} {U : Struct sig α s₀}
    {n : ℕ}
    (ih : ∀ m < n, ∀ {S : Sequent sig α} (S' : Sequent sig α) (d : CutFreeDeriv sig RSet α S),
      d.size ≤ m → ReplaceSeq s₀ A U S S' → CutFreeProvable sig RSet α S')
    {Γ₀ : Struct sig α .fSort} {Δ : Struct sig α .gSort}
    (Γ' : Struct sig α .fSort) (Δ' : Struct sig α .gSort)
    (d : CutFreeDeriv sig RSet α (.topHat, Δ))
    (hsz : (CutFreeDeriv.topHatW Γ₀ d).size ≤ n)
    (hrep : ReplaceSeq s₀ A U (Γ₀, Δ) (Γ', Δ')) :
    CutFreeProvable sig RSet α (Γ', Δ') := by
  have hlt := Nat.lt_of_lt_of_le (CutFreeDeriv.size_topHatW_lt Γ₀ d) hsz
  rcases ih d.size hlt (.topHat, Δ') d (le_refl _) ⟨.refl .topHat, hrep.2⟩ with ⟨d'⟩
  exact ⟨.topHatW Γ' d'⟩

private theorem cut_step_botCheckW {s₀ : SortTag} {A : Formula sig α} {U : Struct sig α s₀}
    {n : ℕ}
    (ih : ∀ m < n, ∀ {S : Sequent sig α} (S' : Sequent sig α) (d : CutFreeDeriv sig RSet α S),
      d.size ≤ m → ReplaceSeq s₀ A U S S' → CutFreeProvable sig RSet α S')
    {Γ : Struct sig α .fSort} {Δ₀ : Struct sig α .gSort}
    (Γ' : Struct sig α .fSort) (Δ' : Struct sig α .gSort)
    (d : CutFreeDeriv sig RSet α (Γ, .botCheck))
    (hsz : (CutFreeDeriv.botCheckW Δ₀ d).size ≤ n)
    (hrep : ReplaceSeq s₀ A U (Γ, Δ₀) (Γ', Δ')) :
    CutFreeProvable sig RSet α (Γ', Δ') := by
  have hlt := Nat.lt_of_lt_of_le (CutFreeDeriv.size_botCheckW_lt Δ₀ d) hsz
  rcases ih d.size hlt (Γ', .botCheck) d (le_refl _) ⟨hrep.1, .refl .botCheck⟩ with ⟨d'⟩
  exact ⟨.botCheckW Δ' d'⟩

private theorem cut_step_rule {s₀ : SortTag} {A : Formula sig α} {U : Struct sig α s₀}
    {n : ℕ}
    (ih : ∀ m < n, ∀ {S : Sequent sig α} (S' : Sequent sig α) (d : CutFreeDeriv sig RSet α S),
      d.size ≤ m → ReplaceSeq s₀ A U S S' → CutFreeProvable sig RSet α S')
    (S' : Sequent sig α) (r : AnalyticStructuralRule sig) (hr : r ∈ RSet)
    (ρ : (t : SortTag) → ℕ → Struct sig α t)
    (ds : (i : Fin r.numPrem) → CutFreeDeriv sig RSet α ((r.premises i).inst ρ))
    (hsz : (CutFreeDeriv.rule r hr ρ ds).size ≤ n)
    (hrep : ReplaceSeq s₀ A U (r.concl.inst ρ) S') :
    CutFreeProvable sig RSet α S' := by
  rcases ReplaceSeq.liftAnalyticRule r ρ hrep with ⟨ρ', heq, hprems⟩
  have hds' : ∀ i, CutFreeProvable sig RSet α ((r.premises i).inst ρ') := fun i ↦
    ih (ds i).size (Nat.lt_of_lt_of_le (CutFreeDeriv.size_rule_lt r hr ρ ds i) hsz)
      ((r.premises i).inst ρ') (ds i) (le_refl _) (hprems i)
  exact ⟨heq ▸ .rule r hr ρ' (fun i ↦ (hds' i).some)⟩

/-- Stage 1 of Belnap's cut elimination: given right-principal data for `A` at `Γ` and cut
admissibility for all strictly smaller formulas, any cut-free derivation of `S₂` yields a cut-free
derivation of any sequent `S₂'` obtained by replacing occurrences of `(.form .fSort A)` by `Γ`. -/
private theorem cutRightPrincipal {A : Formula sig α}
    (ihA : ∀ B : Formula sig α, B.size < A.size →
      ∀ (Γ : Struct sig α .fSort) (Δ : Struct sig α .gSort),
        CutFreeProvable sig RSet α (Γ, .form .gSort B) →
        CutFreeProvable sig RSet α (.form .fSort B, Δ) →
        CutFreeProvable sig RSet α (Γ, Δ))
    {Γ : Struct sig α .fSort} (hRP : RightPrincipal sig RSet Γ A)
    (n : ℕ) :
    ∀ {S₂ : Sequent sig α} (S₂' : Sequent sig α) (d₂ : CutFreeDeriv sig RSet α S₂),
      d₂.size ≤ n →
      ReplaceSeq .fSort A Γ S₂ S₂' →
      CutFreeProvable sig RSet α S₂' := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S₂ S₂' d₂ hsz hrep
    rcases S₂' with ⟨Γ', Δ'⟩
    cases d₂ with
    | idAtom a =>
      have hR := ReplaceStruct.inv_form_ne (by decide) hrep.2
      subst hR
      cases hrep.1 with
      | refl => exact ⟨.idAtom a⟩
      | here => exact hRP
    | display hstep d => exact cut_step_display ih (Γ', Δ') hstep d hsz hrep
    | topHatW Γ₂ d => exact cut_step_topHatW ih Γ' Δ' d hsz hrep
    | botCheckW Δ₂ d => exact cut_step_botCheckW ih Γ' Δ' d hsz hrep
    | topL d =>
      have hlt := Nat.lt_of_lt_of_le (CutFreeDeriv.size_topL_lt d) hsz
      rcases ih d.size hlt (.topHat, Δ') d (le_refl _) ⟨.refl .topHat, hrep.2⟩ with ⟨d'⟩
      cases hrep.1 with
      | refl => exact ⟨.topL d'⟩
      | here => exact ⟨.topHatW Γ' d'⟩
    | topR Γ₂ =>
      have hR := ReplaceStruct.inv_form_ne (by decide) hrep.2
      subst hR
      exact ⟨.topR Γ'⟩
    | botL Δ₂ =>
      cases hrep.1 with
      | refl => exact ⟨.botL Δ'⟩
      | here =>
        rcases hRP with ⟨d₁'⟩
        exact ⟨.botCheckW Δ' d₁'⟩
    | botR d =>
      have hR := ReplaceStruct.inv_form_ne (by decide) hrep.2
      subst hR
      have hlt := Nat.lt_of_lt_of_le (CutFreeDeriv.size_botR_lt d) hsz
      rcases ih d.size hlt (Γ', .botCheck) d (le_refl _) ⟨hrep.1, .refl .botCheck⟩ with ⟨d'⟩
      exact ⟨.botR d'⟩
    | andL₁ B d =>
      rename_i A₂ Δ₂
      have hlt := Nat.lt_of_lt_of_le (CutFreeDeriv.size_andL₁_lt B d) hsz
      have hd' := ih d.size hlt (.form .fSort A₂, Δ') d (le_refl _) ⟨.refl _, hrep.2⟩
      cases hrep.1 with
      | refl => rcases hd' with ⟨d'⟩; exact ⟨.andL₁ B d'⟩
      | here => exact ihA A₂ (by simp only [Formula.size_and]; omega) Γ' Δ' hRP.1 hd'
    | andL₂ A₂ d =>
      rename_i B₂ Δ₂
      have hlt := Nat.lt_of_lt_of_le (CutFreeDeriv.size_andL₂_lt A₂ d) hsz
      have hd' := ih d.size hlt (.form .fSort B₂, Δ') d (le_refl _) ⟨.refl _, hrep.2⟩
      cases hrep.1 with
      | refl => rcases hd' with ⟨d'⟩; exact ⟨.andL₂ A₂ d'⟩
      | here => exact ihA B₂ (by simp only [Formula.size_and]; omega) Γ' Δ' hRP.2 hd'
    | andR d₁ d₂ =>
      rename_i Γ₂ A₂ B₂
      have hR := ReplaceStruct.inv_form_ne (by decide) hrep.2
      subst hR
      have hlt₁ := Nat.lt_of_lt_of_le (CutFreeDeriv.size_andR_left_lt d₁ d₂) hsz
      have hlt₂ := Nat.lt_of_lt_of_le (CutFreeDeriv.size_andR_right_lt d₁ d₂) hsz
      rcases ih d₁.size hlt₁ (Γ', .form .gSort A₂) d₁ (le_refl _) ⟨hrep.1, .refl _⟩ with ⟨d₁'⟩
      rcases ih d₂.size hlt₂ (Γ', .form .gSort B₂) d₂ (le_refl _) ⟨hrep.1, .refl _⟩ with ⟨d₂'⟩
      exact ⟨.andR d₁' d₂'⟩
    | orL d₁ d₂ =>
      rename_i A₂ B₂ Δ₂
      have hlt₁ := Nat.lt_of_lt_of_le (CutFreeDeriv.size_orL_left_lt d₁ d₂) hsz
      have hlt₂ := Nat.lt_of_lt_of_le (CutFreeDeriv.size_orL_right_lt d₁ d₂) hsz
      have hd₁' := ih d₁.size hlt₁ (.form .fSort A₂, Δ') d₁ (le_refl _) ⟨.refl _, hrep.2⟩
      have hd₂' := ih d₂.size hlt₂ (.form .fSort B₂, Δ') d₂ (le_refl _) ⟨.refl _, hrep.2⟩
      cases hrep.1 with
      | refl =>
        rcases hd₁' with ⟨d₁'⟩
        rcases hd₂' with ⟨d₂'⟩
        exact ⟨.orL d₁' d₂'⟩
      | here =>
        rcases hRP with hRP₁ | hRP₂
        · exact ihA A₂ (by simp only [Formula.size_or]; omega) Γ' Δ' hRP₁ hd₁'
        · exact ihA B₂ (by simp only [Formula.size_or]; omega) Γ' Δ' hRP₂ hd₂'
    | orR₁ B d =>
      rename_i Γ₂ A₂
      have hR := ReplaceStruct.inv_form_ne (by decide) hrep.2
      subst hR
      have hlt := Nat.lt_of_lt_of_le (CutFreeDeriv.size_orR₁_lt B d) hsz
      rcases ih d.size hlt (Γ', .form .gSort A₂) d (le_refl _) ⟨hrep.1, .refl _⟩ with ⟨d'⟩
      exact ⟨.orR₁ B d'⟩
    | orR₂ A₂ d =>
      rename_i Γ₂ B₂
      have hR := ReplaceStruct.inv_form_ne (by decide) hrep.2
      subst hR
      have hlt := Nat.lt_of_lt_of_le (CutFreeDeriv.size_orR₂_lt A₂ d) hsz
      rcases ih d.size hlt (Γ', .form .gSort B₂) d (le_refl _) ⟨hrep.1, .refl _⟩ with ⟨d'⟩
      exact ⟨.orR₂ A₂ d'⟩
    | fL f B d =>
      have hlt := Nat.lt_of_lt_of_le (CutFreeDeriv.size_fL_lt f B d) hsz
      have hd' := ih d.size hlt
        (.op (.prim f) (fun i ↦ .form (SortTag.fSort.act (sig.ot f i)) (B i)), Δ')
        d (le_refl _) ⟨.refl _, hrep.2⟩
      cases hrep.1 with
      | refl => rcases hd' with ⟨d'⟩; exact ⟨.fL f B d'⟩
      | here =>
        rcases hRP with ⟨Ξ, rfl, hprems⟩
        exact cut_op_coords (s := .fSort) f B Ξ Δ'
          (fun i ↦ ihA (B i) (Formula.size_arg_lt f B i)) hprems hd'
    | fR f B Ξ ds =>
      have hR := ReplaceStruct.inv_form_ne (by decide) hrep.2
      subst hR
      rcases ReplaceStruct.inv_op hrep.1 with ⟨Ξ', rfl, hΞ⟩
      have hds' : ∀ i, CutFreeProvable sig RSet α (mkFormulaSeq (Ξ' i) (B i)) := fun i ↦
        ih (ds i).size (Nat.lt_of_lt_of_le (CutFreeDeriv.size_fR_lt f B Ξ ds i) hsz)
          (mkFormulaSeq (Ξ' i) (B i)) (ds i) (le_refl _)
          (ReplaceSeq.mkOrientedSeq_of (hΞ i) (.refl _))
      exact ⟨.fR f B Ξ' (fun i ↦ (hds' i).some)⟩
    | gL g B Ξ ds =>
      rcases ReplaceStruct.inv_op hrep.2 with ⟨Ξ', rfl, hΞ⟩
      have hds' : ∀ i, CutFreeProvable sig RSet α (mkFormulaSeq (Ξ' i) (B i)) := fun i ↦
        ih (ds i).size (Nat.lt_of_lt_of_le (CutFreeDeriv.size_gL_lt g B Ξ ds i) hsz)
          (mkFormulaSeq (Ξ' i) (B i)) (ds i) (le_refl _)
          (ReplaceSeq.mkOrientedSeq_of (hΞ i) (.refl _))
      cases hrep.1 with
      | refl => exact ⟨.gL g B Ξ' (fun i ↦ (hds' i).some)⟩
      | here =>
        exact cut_op_coords (s := .gSort) g B Ξ' Γ'
          (fun i ↦ ihA (B i) (Formula.size_arg_lt g B i)) hds' hRP
    | gR g B d =>
      have hR := ReplaceStruct.inv_form_ne (by decide) hrep.2
      subst hR
      have hlt := Nat.lt_of_lt_of_le (CutFreeDeriv.size_gR_lt g B d) hsz
      rcases ih d.size hlt
          (Γ', .op (.prim g) (fun i ↦ .form (SortTag.gSort.act (sig.ot g i)) (B i)))
          d (le_refl _) ⟨hrep.1, .refl _⟩ with ⟨d'⟩
      exact ⟨.gR g B d'⟩
    | rule r hr ρ ds => exact cut_step_rule ih (Γ', Δ') r hr ρ ds hsz hrep

/-- Stage 2 of Belnap's cut elimination: given a cut-free derivation of `A ⊢ Δ` and cut
admissibility for all strictly smaller formulas, any cut-free derivation of `S₁` yields a cut-free
derivation of any sequent `S₁'` obtained by replacing occurrences of `(.form .gSort A)` by `Δ`. -/
private theorem cutLeftGeneral {A : Formula sig α}
    (ihA : ∀ B : Formula sig α, B.size < A.size →
      ∀ (Γ : Struct sig α .fSort) (Δ : Struct sig α .gSort),
        CutFreeProvable sig RSet α (Γ, .form .gSort B) →
        CutFreeProvable sig RSet α (.form .fSort B, Δ) →
        CutFreeProvable sig RSet α (Γ, Δ))
    {Δ : Struct sig α .gSort} (d₂ : CutFreeDeriv sig RSet α (.form .fSort A, Δ))
    (n : ℕ) :
    ∀ {S₁ : Sequent sig α} (S₁' : Sequent sig α) (d₁ : CutFreeDeriv sig RSet α S₁),
      d₁.size ≤ n →
      ReplaceSeq .gSort A Δ S₁ S₁' →
      CutFreeProvable sig RSet α S₁' := by
  have hcutRP : ∀ (Γ : Struct sig α .fSort),
      RightPrincipal sig RSet Γ A → CutFreeProvable sig RSet α (Γ, Δ) :=
    fun Γ hRP ↦ cutRightPrincipal ihA hRP d₂.size (Γ, Δ) d₂ (le_refl _) ⟨.here, .refl Δ⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S₁ S₁' d₁ hsz hrep
    rcases S₁' with ⟨Γ', Δ'⟩
    cases d₁ with
    | idAtom a =>
      have hL := ReplaceStruct.inv_form_ne (by decide) hrep.1
      subst hL
      cases hrep.2 with
      | refl => exact ⟨.idAtom a⟩
      | here => exact ⟨d₂⟩
    | display hstep d => exact cut_step_display ih (Γ', Δ') hstep d hsz hrep
    | topHatW Γ₁ d => exact cut_step_topHatW ih Γ' Δ' d hsz hrep
    | botCheckW Δ₁ d => exact cut_step_botCheckW ih Γ' Δ' d hsz hrep
    | topL d =>
      have hL := ReplaceStruct.inv_form_ne (by decide) hrep.1
      subst hL
      have hlt := Nat.lt_of_lt_of_le (CutFreeDeriv.size_topL_lt d) hsz
      rcases ih d.size hlt (.topHat, Δ') d (le_refl _) ⟨.refl .topHat, hrep.2⟩ with ⟨d'⟩
      exact ⟨.topL d'⟩
    | topR Γ₁ =>
      cases hrep.2 with
      | refl => exact ⟨.topR Γ'⟩
      | here => exact hcutRP Γ' trivial
    | botL Δ₁ =>
      have hL := ReplaceStruct.inv_form_ne (by decide) hrep.1
      subst hL
      exact ⟨.botL Δ'⟩
    | botR d =>
      have hlt := Nat.lt_of_lt_of_le (CutFreeDeriv.size_botR_lt d) hsz
      have hd' := ih d.size hlt (Γ', .botCheck) d (le_refl _) ⟨hrep.1, .refl .botCheck⟩
      cases hrep.2 with
      | refl => rcases hd' with ⟨d'⟩; exact ⟨.botR d'⟩
      | here => exact hcutRP Γ' hd'
    | andL₁ B d =>
      rename_i A₁ Δ₁
      have hL := ReplaceStruct.inv_form_ne (by decide) hrep.1
      subst hL
      have hlt := Nat.lt_of_lt_of_le (CutFreeDeriv.size_andL₁_lt B d) hsz
      rcases ih d.size hlt (.form .fSort A₁, Δ') d (le_refl _) ⟨.refl _, hrep.2⟩ with ⟨d'⟩
      exact ⟨.andL₁ B d'⟩
    | andL₂ A₁ d =>
      rename_i B₁ Δ₁
      have hL := ReplaceStruct.inv_form_ne (by decide) hrep.1
      subst hL
      have hlt := Nat.lt_of_lt_of_le (CutFreeDeriv.size_andL₂_lt A₁ d) hsz
      rcases ih d.size hlt (.form .fSort B₁, Δ') d (le_refl _) ⟨.refl _, hrep.2⟩ with ⟨d'⟩
      exact ⟨.andL₂ A₁ d'⟩
    | andR d₁ d₂' =>
      rename_i Γ₁ A₁ B₁
      have hlt₁ := Nat.lt_of_lt_of_le (CutFreeDeriv.size_andR_left_lt d₁ d₂') hsz
      have hlt₂ := Nat.lt_of_lt_of_le (CutFreeDeriv.size_andR_right_lt d₁ d₂') hsz
      have hd₁' := ih d₁.size hlt₁ (Γ', .form .gSort A₁) d₁ (le_refl _) ⟨hrep.1, .refl _⟩
      have hd₂' := ih d₂'.size hlt₂ (Γ', .form .gSort B₁) d₂' (le_refl _) ⟨hrep.1, .refl _⟩
      cases hrep.2 with
      | refl =>
        rcases hd₁' with ⟨da'⟩
        rcases hd₂' with ⟨db'⟩
        exact ⟨.andR da' db'⟩
      | here => exact hcutRP Γ' ⟨hd₁', hd₂'⟩
    | orL d₁ d₂' =>
      rename_i A₁ B₁ Δ₁
      have hL := ReplaceStruct.inv_form_ne (by decide) hrep.1
      subst hL
      have hlt₁ := Nat.lt_of_lt_of_le (CutFreeDeriv.size_orL_left_lt d₁ d₂') hsz
      have hlt₂ := Nat.lt_of_lt_of_le (CutFreeDeriv.size_orL_right_lt d₁ d₂') hsz
      rcases ih d₁.size hlt₁ (.form .fSort A₁, Δ') d₁ (le_refl _) ⟨.refl _, hrep.2⟩ with ⟨da'⟩
      rcases ih d₂'.size hlt₂ (.form .fSort B₁, Δ') d₂' (le_refl _) ⟨.refl _, hrep.2⟩ with ⟨db'⟩
      exact ⟨.orL da' db'⟩
    | orR₁ B d =>
      rename_i Γ₁ A₁
      have hlt := Nat.lt_of_lt_of_le (CutFreeDeriv.size_orR₁_lt B d) hsz
      have hd' := ih d.size hlt (Γ', .form .gSort A₁) d (le_refl _) ⟨hrep.1, .refl _⟩
      cases hrep.2 with
      | refl => rcases hd' with ⟨d'⟩; exact ⟨.orR₁ B d'⟩
      | here => exact hcutRP Γ' (Or.inl hd')
    | orR₂ A₁ d =>
      rename_i Γ₁ B₁
      have hlt := Nat.lt_of_lt_of_le (CutFreeDeriv.size_orR₂_lt A₁ d) hsz
      have hd' := ih d.size hlt (Γ', .form .gSort B₁) d (le_refl _) ⟨hrep.1, .refl _⟩
      cases hrep.2 with
      | refl => rcases hd' with ⟨d'⟩; exact ⟨.orR₂ A₁ d'⟩
      | here => exact hcutRP Γ' (Or.inr hd')
    | fL f B d =>
      have hL := ReplaceStruct.inv_form_ne (by decide) hrep.1
      subst hL
      have hlt := Nat.lt_of_lt_of_le (CutFreeDeriv.size_fL_lt f B d) hsz
      rcases ih d.size hlt
          (.op (.prim f) (fun i ↦ .form (SortTag.fSort.act (sig.ot f i)) (B i)), Δ')
          d (le_refl _) ⟨.refl _, hrep.2⟩ with ⟨d'⟩
      exact ⟨.fL f B d'⟩
    | fR f B Ξ ds =>
      rcases ReplaceStruct.inv_op hrep.1 with ⟨Ξ', rfl, hΞ⟩
      have hds' : ∀ i, CutFreeProvable sig RSet α (mkFormulaSeq (Ξ' i) (B i)) := fun i ↦
        ih (ds i).size (Nat.lt_of_lt_of_le (CutFreeDeriv.size_fR_lt f B Ξ ds i) hsz)
          (mkFormulaSeq (Ξ' i) (B i)) (ds i) (le_refl _)
          (ReplaceSeq.mkOrientedSeq_of (hΞ i) (.refl _))
      cases hrep.2 with
      | refl => exact ⟨.fR f B Ξ' (fun i ↦ (hds' i).some)⟩
      | here => exact hcutRP (.op (.prim f) Ξ') ⟨Ξ', rfl, hds'⟩
    | gL g B Ξ ds =>
      have hL := ReplaceStruct.inv_form_ne (by decide) hrep.1
      subst hL
      rcases ReplaceStruct.inv_op hrep.2 with ⟨Ξ', rfl, hΞ⟩
      have hds' : ∀ i, CutFreeProvable sig RSet α (mkFormulaSeq (Ξ' i) (B i)) := fun i ↦
        ih (ds i).size (Nat.lt_of_lt_of_le (CutFreeDeriv.size_gL_lt g B Ξ ds i) hsz)
          (mkFormulaSeq (Ξ' i) (B i)) (ds i) (le_refl _)
          (ReplaceSeq.mkOrientedSeq_of (hΞ i) (.refl _))
      exact ⟨.gL g B Ξ' (fun i ↦ (hds' i).some)⟩
    | gR g B d =>
      have hlt := Nat.lt_of_lt_of_le (CutFreeDeriv.size_gR_lt g B d) hsz
      have hd' := ih d.size hlt
        (Γ', .op (.prim g) (fun i ↦ .form (SortTag.gSort.act (sig.ot g i)) (B i)))
        d (le_refl _) ⟨hrep.1, .refl _⟩
      cases hrep.2 with
      | refl => rcases hd' with ⟨d'⟩; exact ⟨.gR g B d'⟩
      | here => exact hcutRP Γ' hd'
    | rule r hr ρ ds => exact cut_step_rule ih (Γ', Δ') r hr ρ ds hsz hrep

private theorem cut_by_size (n : ℕ) :
    ∀ {A : Formula sig α}, A.size ≤ n →
      ∀ (Γ : Struct sig α .fSort) (Δ : Struct sig α .gSort),
        CutFreeProvable sig RSet α (Γ, .form .gSort A) →
        CutFreeProvable sig RSet α (.form .fSort A, Δ) →
        CutFreeProvable sig RSet α (Γ, Δ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hA Γ Δ h₁ h₂
    rcases h₁ with ⟨d₁⟩
    rcases h₂ with ⟨d₂⟩
    have ihA : ∀ B : Formula sig α, B.size < A.size →
        ∀ Γ' Δ',
          CutFreeProvable sig RSet α (Γ', .form .gSort B) →
          CutFreeProvable sig RSet α (.form .fSort B, Δ') →
          CutFreeProvable sig RSet α (Γ', Δ') :=
      fun B hB ↦ ih B.size (by omega) (le_refl _)
    exact cutLeftGeneral ihA d₂ d₁.size (Γ, Δ) d₁ (le_refl _) ⟨.refl Γ, .here⟩

end BelnapCutElimination

/-! ### Public Cut-Elimination Theorems -/

/-- Admissibility of the cut rule for cut-free derivations in $\mathbf{D.LE} + R$: if
$\Gamma \vdash A$ and $A \vdash \Delta$ are cut-free provable, then $\Gamma \vdash \Delta$ is
cut-free provable. -/
theorem CutFreeProvable.cut {sig : LESig.{u}} {RSet : Set (AnalyticStructuralRule sig)}
    {α : Type w} {A : Formula sig α} {Γ : Struct sig α .fSort} {Δ : Struct sig α .gSort}
    (h₁ : CutFreeProvable sig RSet α (Γ, .form .gSort A))
    (h₂ : CutFreeProvable sig RSet α (.form .fSort A, Δ)) :
    CutFreeProvable sig RSet α (Γ, Δ) :=
  cut_by_size A.size (le_refl _) Γ Δ h₁ h₂

/-- Belnap cut elimination: every derivation (with cut) in $\mathbf{D.LE} + R$ admits a cut-free
derivation of the same sequent. -/
theorem DisplayDeriv.cut_elimination {sig : LESig.{u}} {RSet : Set (AnalyticStructuralRule sig)}
    {α : Type w} {S : Sequent sig α} (d : DisplayDeriv sig RSet α S) :
    CutFreeProvable sig RSet α S := by
  induction d with
  | idAtom a => exact ⟨.idAtom a⟩
  | display h _ ih => rcases ih with ⟨d'⟩; exact ⟨.display h d'⟩
  | topHatW Γ _ ih => rcases ih with ⟨d'⟩; exact ⟨.topHatW Γ d'⟩
  | botCheckW Δ _ ih => rcases ih with ⟨d'⟩; exact ⟨.botCheckW Δ d'⟩
  | topL _ ih => rcases ih with ⟨d'⟩; exact ⟨.topL d'⟩
  | topR Γ => exact ⟨.topR Γ⟩
  | botL Δ => exact ⟨.botL Δ⟩
  | botR _ ih => rcases ih with ⟨d'⟩; exact ⟨.botR d'⟩
  | andL₁ B _ ih => rcases ih with ⟨d'⟩; exact ⟨.andL₁ B d'⟩
  | andL₂ A _ ih => rcases ih with ⟨d'⟩; exact ⟨.andL₂ A d'⟩
  | andR _ _ ih₁ ih₂ => rcases ih₁ with ⟨d₁'⟩; rcases ih₂ with ⟨d₂'⟩; exact ⟨.andR d₁' d₂'⟩
  | orL _ _ ih₁ ih₂ => rcases ih₁ with ⟨d₁'⟩; rcases ih₂ with ⟨d₂'⟩; exact ⟨.orL d₁' d₂'⟩
  | orR₁ B _ ih => rcases ih with ⟨d'⟩; exact ⟨.orR₁ B d'⟩
  | orR₂ A _ ih => rcases ih with ⟨d'⟩; exact ⟨.orR₂ A d'⟩
  | fL f A _ ih => rcases ih with ⟨d'⟩; exact ⟨.fL f A d'⟩
  | fR f A Ξ _ ih => exact ⟨.fR f A Ξ (fun i ↦ (ih i).some)⟩
  | gL g A Ξ _ ih => exact ⟨.gL g A Ξ (fun i ↦ (ih i).some)⟩
  | gR g A _ ih => rcases ih with ⟨d'⟩; exact ⟨.gR g A d'⟩
  | rule r hr ρ _ ih => exact ⟨.rule r hr ρ (fun i ↦ (ih i).some)⟩
  | cut _ _ _ ih₁ ih₂ => exact CutFreeProvable.cut ih₁ ih₂

/-- Equivalence between provability with cut and cut-free provability in $\mathbf{D.LE} + R$. -/
theorem provable_iff_cutFreeProvable {sig : LESig.{u}} {RSet : Set (AnalyticStructuralRule sig)}
    {α : Type w} {S : Sequent sig α} :
    Provable sig RSet α S ↔ CutFreeProvable sig RSet α S :=
  ⟨fun ⟨d⟩ ↦ DisplayDeriv.cut_elimination d, fun ⟨d⟩ ↦ ⟨d.toDisplayDeriv⟩⟩

/-! ### Non-Vacuity Check -/

example :
    let sig : LESig.{0} :=
      { Op := fun s ↦ match s with | .fSort => PUnit | .gSort => PEmpty
        arity := fun {s} _ ↦ match s with | .fSort => 1 | .gSort => 0
        ot := fun {s} o ↦ match s, o with | .fSort, _ => fun _ ↦ .pos }
    let r : AnalyticStructuralRule sig :=
      { numPrem := 1
        premises := fun _ ↦ (.mvar .fSort 0, .mvar .gSort 0)
        concl := (.mvar .fSort 0, .mvar .gSort 0)
        concl_linear := fun s id ↦ by
          simp only [MSequent.occCount_mk, MStruct.occCount_mvar]
          cases s <;> by_cases h : id = 0 <;> simp [h, Ne.symm]
        prem_subset_concl := fun _ _ _ h ↦ h }
    let A : Formula sig Bool := .and (.atom true) (.atom false)
    CutFreeProvable sig {r} Bool (.form .fSort A, .form .gSort (.atom true)) := by
  intro sig r A
  have d₁ : DisplayDeriv sig {r} Bool (.form .fSort A, .form .gSort A) :=
    (CutFreeDeriv.idFormula A).toDisplayDeriv
  have d₂ : DisplayDeriv sig {r} Bool (.form .fSort A, .form .gSort (.atom true)) :=
    .andL₁ (.atom false) (.idAtom true)
  exact DisplayDeriv.cut_elimination (.cut A d₁ d₂)

end DisplayCalculus

end
