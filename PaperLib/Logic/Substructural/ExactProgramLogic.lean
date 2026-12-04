/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.Substructural.SeparationAlgebra

/-!
# Exact, Over-Approximating, and Under-Approximating Program Logic Soundness

This module defines execution outcomes (`PaperLib.SeparationLogic.ExecOutcome`) and the semantic
validity predicates for over-approximating (`OXValid`), under-approximating (`UXValid`), and
**exact** (`EXValid := OXValid ∧ UXValid`) separation logic specifications over an arbitrary store
carrier `σ` and partial commutative monoid heap carrier `μ`.

It establishes the abstract structural soundness rules (equivalence, consequence, disjunction,
existentials, sequential composition, and framing under abstract store-invariance properties),
characterizes non-terminating specifications (`False` postconditions), and proves counterexamples
demonstrating the failure of both postcondition weakening and the conjunction rule in exact
program logic. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.SeparationLogic.ExecOutcome`: abstract big-step execution outcome (`ok`, `err`, `miss`).
* `PaperLib.SeparationLogic.postByOutcome`: outcome-indexed postcondition selector.
* `PaperLib.SeparationLogic.OXValid`, `PaperLib.SeparationLogic.UXValid`,
  `PaperLib.SeparationLogic.EXValid`: semantic validity predicates for over-approximating,
  under-approximating, and exact quadruples.

## Main results

* `PaperLib.SeparationLogic.postByOutcome_ok`, `PaperLib.SeparationLogic.postByOutcome_err`,
  `PaperLib.SeparationLogic.postByOutcome_miss`, `PaperLib.SeparationLogic.oxValid_def`,
  `PaperLib.SeparationLogic.uxValid_def`, `PaperLib.SeparationLogic.exValid_def`,
  `PaperLib.SeparationLogic.exValid_iff`: unfolding equations for outcomes and validity predicates.
* `PaperLib.SeparationLogic.oxValid_equiv`, `PaperLib.SeparationLogic.uxValid_equiv`,
  `PaperLib.SeparationLogic.exValid_equiv`, `PaperLib.SeparationLogic.oxValid_consequence`,
  `PaperLib.SeparationLogic.uxValid_consequence`: equivalence and consequence rules.
* `PaperLib.SeparationLogic.exValid_disj`, `PaperLib.SeparationLogic.exValid_exists`: disjunction
  and existential quantification rules for exact validity.
* `PaperLib.SeparationLogic.oxValid_frame_of_storeInvariance`,
  `PaperLib.SeparationLogic.uxValid_frame_of_storeInvariance`,
  `PaperLib.SeparationLogic.exValid_frame_of_storeInvariance`: frame rules under forward and
  backward store invariance.
* `PaperLib.SeparationLogic.oxValid_seq_of_seqRule`,
  `PaperLib.SeparationLogic.uxValid_seq_of_seqRule`,
  `PaperLib.SeparationLogic.exValid_seq_of_seqRule`: sequential composition rules with
  short-circuiting errors.
* `PaperLib.SeparationLogic.uxValid_false_post`, `PaperLib.SeparationLogic.oxValid_false_post_iff`,
  `PaperLib.SeparationLogic.exValid_false_post_iff`: characterization of non-terminating
  specifications.
* `PaperLib.SeparationLogic.not_exValid_post_weaken_counterexample`,
  `PaperLib.SeparationLogic.not_exValid_conj_rule_counterexample`: counterexamples separating `EX`
  from `OX` via postcondition weakening and the conjunction rule.

## References

* N. Zilberstein, A. Saliling, and A. Silva, *Outcome Separation Logic: Local Reasoning for
  Correctness and Incorrectness with Computational Effects*, Proc. ACM Program. Lang., 2024,
  doi:10.1145/3649821.
* N. Zilberstein, D. Dreyer, and A. Silva, *Outcome Logic: A Unifying Foundation for Correctness
  and Incorrectness Reasoning*, Proc. ACM Program. Lang., 2023, doi:10.1145/3586045.
* P. W. O'Hearn and D. J. Pym, *The Logic of Bunched Implications*, Bull. Symb. Log., 1999,
  doi:10.2307/421090.

## Tags

separation logic, exact program logic, incorrectness logic, outcome logic, frame rule, soundness
-/

universe u v w

namespace PaperLib.SeparationLogic

public section

/-- Abstract big-step execution outcome: normal termination (`ok`), recoverable language error
(`err`), or missing-resource / semantic fault (`miss`). -/
inductive ExecOutcome : Type
  /-- Normal terminating execution. -/
  | ok
  /-- Recoverable language-level error. -/
  | err
  /-- Missing-resource or semantic fault. -/
  | miss
  deriving DecidableEq, Repr

/-- Select the `ok` or `err` postcondition corresponding to an outcome, defaulting to `False` on
`miss`. -/
@[expose]
def postByOutcome {σ : Type u} {μ : Type v} (Qok Qerr : σ → μ → Prop) :
    ExecOutcome → σ → μ → Prop
  | .ok => Qok
  | .err => Qerr
  | .miss => fun _ _ ↦ False

/-- `postByOutcome` selects `Qok` on the normal outcome `.ok`. -/
@[simp]
theorem postByOutcome_ok {σ : Type u} {μ : Type v} (Qok Qerr : σ → μ → Prop) :
    postByOutcome Qok Qerr .ok = Qok :=
  rfl

/-- `postByOutcome` selects `Qerr` on the error outcome `.err`. -/
@[simp]
theorem postByOutcome_err {σ : Type u} {μ : Type v} (Qok Qerr : σ → μ → Prop) :
    postByOutcome Qok Qerr .err = Qerr :=
  rfl

/-- `postByOutcome` selects the unsatisfiable predicate on the fault outcome `.miss`. -/
@[simp]
theorem postByOutcome_miss {σ : Type u} {μ : Type v} (Qok Qerr : σ → μ → Prop) :
    postByOutcome Qok Qerr .miss = (fun _ _ ↦ False) :=
  rfl

private lemma postByOutcome_imp {σ : Type u} {μ : Type v}
    {Qok Qok' Qerr Qerr' : σ → μ → Prop} {o : ExecOutcome} {s : σ} {m m' : μ}
    (ho : o ≠ .miss) (hOk : Qok s m → Qok' s m') (hErr : Qerr s m → Qerr' s m')
    (hq : postByOutcome Qok Qerr o s m) : postByOutcome Qok' Qerr' o s m' := by
  cases o with
  | ok => exact hOk hq
  | err => exact hErr hq
  | miss => exact absurd rfl ho

section Validity

variable {σ : Type u} {μ : Type v} [PartialCommMonoid μ]

/-- Over-approximating validity (`OX`): starting from any state satisfying `P` extended with any
disjoint frame heap `mf`, no execution ends in `miss`, and every final heap decomposes as `m' ⨄ mf`
with `(s', m')` satisfying `Qok` or `Qerr`. -/
@[expose]
def OXValid (sem : (σ × μ) → ExecOutcome → (σ × μ) → Prop)
    (P Qok Qerr : σ → μ → Prop) : Prop :=
  ∀ s m mf o s' m'',
    P s m →
    PartialCommMonoid.disjoint m mf →
    sem (s, PartialCommMonoid.union m mf) o (s', m'') →
    o ≠ .miss ∧ ∃ m',
      PartialCommMonoid.disjoint m' mf ∧
      m'' = PartialCommMonoid.union m' mf ∧
      postByOutcome Qok Qerr o s' m'

/-- Under-approximating validity (`UX`): every target state `(s', m')` satisfying `Qok` or `Qerr`
extended with any disjoint frame heap `mf` is reachable from some state `(s, m)` satisfying `P`
extended with the same `mf`. -/
@[expose]
def UXValid (sem : (σ × μ) → ExecOutcome → (σ × μ) → Prop)
    (P Qok Qerr : σ → μ → Prop) : Prop :=
  ∀ o s' m' mf,
    o ≠ .miss →
    postByOutcome Qok Qerr o s' m' →
    PartialCommMonoid.disjoint m' mf →
    ∃ s m,
      P s m ∧
      PartialCommMonoid.disjoint m mf ∧
      sem (s, PartialCommMonoid.union m mf) o (s', PartialCommMonoid.union m' mf)

/-- Exact validity (`EX`): simultaneous over-approximating and under-approximating validity. -/
@[expose]
def EXValid (sem : (σ × μ) → ExecOutcome → (σ × μ) → Prop)
    (P Qok Qerr : σ → μ → Prop) : Prop :=
  OXValid sem P Qok Qerr ∧ UXValid sem P Qok Qerr

/-- Unfolding equation for `OXValid`. -/
theorem oxValid_def (sem : (σ × μ) → ExecOutcome → (σ × μ) → Prop)
    (P Qok Qerr : σ → μ → Prop) :
    OXValid sem P Qok Qerr = (∀ s m mf o s' m'',
      P s m → PartialCommMonoid.disjoint m mf →
      sem (s, PartialCommMonoid.union m mf) o (s', m'') →
      o ≠ .miss ∧ ∃ m', PartialCommMonoid.disjoint m' mf ∧
        m'' = PartialCommMonoid.union m' mf ∧ postByOutcome Qok Qerr o s' m') :=
  rfl

/-- Unfolding equation for `UXValid`. -/
theorem uxValid_def (sem : (σ × μ) → ExecOutcome → (σ × μ) → Prop)
    (P Qok Qerr : σ → μ → Prop) :
    UXValid sem P Qok Qerr = (∀ o s' m' mf, o ≠ .miss →
      postByOutcome Qok Qerr o s' m' → PartialCommMonoid.disjoint m' mf →
      ∃ s m, P s m ∧ PartialCommMonoid.disjoint m mf ∧
        sem (s, PartialCommMonoid.union m mf) o (s', PartialCommMonoid.union m' mf)) :=
  rfl

/-- Unfolding equation for `EXValid`. -/
theorem exValid_def (sem : (σ × μ) → ExecOutcome → (σ × μ) → Prop)
    (P Qok Qerr : σ → μ → Prop) :
    EXValid sem P Qok Qerr = (OXValid sem P Qok Qerr ∧ UXValid sem P Qok Qerr) :=
  rfl

/-- Equivalence decomposing `EXValid` into `OXValid` and `UXValid`. -/
theorem exValid_iff (sem : (σ × μ) → ExecOutcome → (σ × μ) → Prop)
    (P Qok Qerr : σ → μ → Prop) :
    EXValid sem P Qok Qerr ↔ OXValid sem P Qok Qerr ∧ UXValid sem P Qok Qerr :=
  Iff.rfl

/-- Rule of consequence for over-approximating validity: strengthen the precondition and weaken
both postconditions. -/
theorem oxValid_consequence {sem : (σ × μ) → ExecOutcome → (σ × μ) → Prop}
    {P P' Qok Qok' Qerr Qerr' : σ → μ → Prop}
    (h : OXValid sem P' Qok' Qerr')
    (hP : ∀ s m, P s m → P' s m)
    (hOk : ∀ s m, Qok' s m → Qok s m)
    (hErr : ∀ s m, Qerr' s m → Qerr s m) :
    OXValid sem P Qok Qerr := by
  intro s m mf o s' m'' hp hdisj hstep
  obtain ⟨ho, m', hm', rfl, hq⟩ := h s m mf o s' m'' (hP s m hp) hdisj hstep
  exact ⟨ho, m', hm', rfl, postByOutcome_imp ho (hOk s' m') (hErr s' m') hq⟩

/-- Rule of consequence for under-approximating validity: weaken the precondition and strengthen
both postconditions. -/
theorem uxValid_consequence {sem : (σ × μ) → ExecOutcome → (σ × μ) → Prop}
    {P P' Qok Qok' Qerr Qerr' : σ → μ → Prop}
    (h : UXValid sem P' Qok' Qerr')
    (hP : ∀ s m, P' s m → P s m)
    (hOk : ∀ s m, Qok s m → Qok' s m)
    (hErr : ∀ s m, Qerr s m → Qerr' s m) :
    UXValid sem P Qok Qerr := by
  intro o s' m' mf ho hq hdisj
  have hq' := postByOutcome_imp ho (hOk s' m') (hErr s' m') hq
  obtain ⟨s, m, hp', hm', hstep⟩ := h o s' m' mf ho hq' hdisj
  exact ⟨s, m, hP s m hp', hm', hstep⟩

/-- Over-approximating validity is preserved under pointwise equivalence of assertions. -/
theorem oxValid_equiv {sem : (σ × μ) → ExecOutcome → (σ × μ) → Prop}
    {P P' Qok Qok' Qerr Qerr' : σ → μ → Prop}
    (h : OXValid sem P' Qok' Qerr')
    (hP : ∀ s m, P s m ↔ P' s m)
    (hOk : ∀ s m, Qok s m ↔ Qok' s m)
    (hErr : ∀ s m, Qerr s m ↔ Qerr' s m) :
    OXValid sem P Qok Qerr :=
  oxValid_consequence h (fun s m hp ↦ (hP s m).mp hp)
    (fun s m hq ↦ (hOk s m).mpr hq) (fun s m hq ↦ (hErr s m).mpr hq)

/-- Under-approximating validity is preserved under pointwise equivalence of assertions. -/
theorem uxValid_equiv {sem : (σ × μ) → ExecOutcome → (σ × μ) → Prop}
    {P P' Qok Qok' Qerr Qerr' : σ → μ → Prop}
    (h : UXValid sem P' Qok' Qerr')
    (hP : ∀ s m, P s m ↔ P' s m)
    (hOk : ∀ s m, Qok s m ↔ Qok' s m)
    (hErr : ∀ s m, Qerr s m ↔ Qerr' s m) :
    UXValid sem P Qok Qerr :=
  uxValid_consequence h (fun s m hp ↦ (hP s m).mpr hp)
    (fun s m hq ↦ (hOk s m).mp hq) (fun s m hq ↦ (hErr s m).mp hq)

/-- Exact validity is preserved under pointwise equivalence of precondition and postconditions. -/
theorem exValid_equiv {sem : (σ × μ) → ExecOutcome → (σ × μ) → Prop}
    {P P' Qok Qok' Qerr Qerr' : σ → μ → Prop}
    (h : EXValid sem P' Qok' Qerr')
    (hP : ∀ s m, P s m ↔ P' s m)
    (hOk : ∀ s m, Qok s m ↔ Qok' s m)
    (hErr : ∀ s m, Qerr s m ↔ Qerr' s m) :
    EXValid sem P Qok Qerr :=
  ⟨oxValid_equiv h.1 hP hOk hErr, uxValid_equiv h.2 hP hOk hErr⟩

/-- Disjunction rule for exact validity: exact specifications combine under binary disjunction. -/
theorem exValid_disj {sem : (σ × μ) → ExecOutcome → (σ × μ) → Prop}
    {P₁ P₂ Qok₁ Qok₂ Qerr₁ Qerr₂ : σ → μ → Prop}
    (h₁ : EXValid sem P₁ Qok₁ Qerr₁) (h₂ : EXValid sem P₂ Qok₂ Qerr₂) :
    EXValid sem (fun s m ↦ P₁ s m ∨ P₂ s m)
      (fun s m ↦ Qok₁ s m ∨ Qok₂ s m) (fun s m ↦ Qerr₁ s m ∨ Qerr₂ s m) := by
  refine ⟨?_, ?_⟩
  · intro s m mf o s' m'' hp hdisj hstep
    rcases hp with hp | hp
    · obtain ⟨ho, m', hm', rfl, hq⟩ := h₁.1 s m mf o s' m'' hp hdisj hstep
      exact ⟨ho, m', hm', rfl, postByOutcome_imp ho Or.inl Or.inl hq⟩
    · obtain ⟨ho, m', hm', rfl, hq⟩ := h₂.1 s m mf o s' m'' hp hdisj hstep
      exact ⟨ho, m', hm', rfl, postByOutcome_imp ho Or.inr Or.inr hq⟩
  · intro o s' m' mf ho hq hdisj
    have hor : postByOutcome Qok₁ Qerr₁ o s' m' ∨ postByOutcome Qok₂ Qerr₂ o s' m' := by
      cases o with
      | ok => exact hq
      | err => exact hq
      | miss => exact absurd rfl ho
    rcases hor with hq₁ | hq₂
    · obtain ⟨s, m, hp, hm, hstep⟩ := h₁.2 o s' m' mf ho hq₁ hdisj
      exact ⟨s, m, Or.inl hp, hm, hstep⟩
    · obtain ⟨s, m, hp, hm, hstep⟩ := h₂.2 o s' m' mf ho hq₂ hdisj
      exact ⟨s, m, Or.inr hp, hm, hstep⟩

/-- Existential rule for exact validity: families of exact specifications combine under
existential quantification. -/
theorem exValid_exists {ι : Sort w} {sem : (σ × μ) → ExecOutcome → (σ × μ) → Prop}
    {P Qok Qerr : ι → σ → μ → Prop}
    (h : ∀ i : ι, EXValid sem (P i) (Qok i) (Qerr i)) :
    EXValid sem (fun s m ↦ ∃ i : ι, P i s m)
      (fun s m ↦ ∃ i : ι, Qok i s m) (fun s m ↦ ∃ i : ι, Qerr i s m) := by
  refine ⟨?_, ?_⟩
  · intro s m mf o s' m'' ⟨i, hp⟩ hdisj hstep
    obtain ⟨ho, m', hm', rfl, hq⟩ := (h i).1 s m mf o s' m'' hp hdisj hstep
    exact ⟨ho, m', hm', rfl, postByOutcome_imp ho (fun hq ↦ ⟨i, hq⟩) (fun hq ↦ ⟨i, hq⟩) hq⟩
  · intro o s' m' mf ho hq hdisj
    have hex : ∃ i : ι, postByOutcome (Qok i) (Qerr i) o s' m' := by
      cases o with
      | ok => exact hq
      | err => exact hq
      | miss => exact absurd rfl ho
    rcases hex with ⟨i, hqi⟩
    obtain ⟨s, m, hp, hm, hstep⟩ := (h i).2 o s' m' mf ho hqi hdisj
    exact ⟨s, m, ⟨i, hp⟩, hm, hstep⟩

/-- Frame rule for over-approximating validity under forward store invariance of the frame
assertion `R`. -/
theorem oxValid_frame_of_storeInvariance
    {sem : (σ × μ) → ExecOutcome → (σ × μ) → Prop}
    {P Qok Qerr R : σ → μ → Prop}
    (h : OXValid sem P Qok Qerr)
    (hR : ∀ s m mf o s' m'',
      PartialCommMonoid.disjoint m mf →
      sem (s, PartialCommMonoid.union m mf) o (s', m'') →
      ∀ mR, R s mR → R s' mR) :
    OXValid sem (fun s m ↦ sepConj (P s) (R s) m)
      (fun s m ↦ sepConj (Qok s) (R s) m)
      (fun s m ↦ sepConj (Qerr s) (R s) m) := by
  intro s m mf o s' m'' hp_sep hdisj hstep
  rcases hp_sep with ⟨m₁, mR, h1R, hm, hp, hr⟩
  subst hm
  obtain ⟨hR_f, h1_Rf⟩ := disjoint_union_assoc_left h1R hdisj
  have hstep' :
      sem (s, PartialCommMonoid.union m₁ (PartialCommMonoid.union mR mf)) o (s', m'') := by
    rw [← PartialCommMonoid.union_assoc_of_disjoint h1R hdisj]
    exact hstep
  obtain ⟨ho, m₁', hm₁'_Rf, rfl, hq⟩ :=
    h s m₁ (PartialCommMonoid.union mR mf) o s' m'' hp h1_Rf hstep'
  obtain ⟨hm₁'_R, h1R_f⟩ := disjoint_union_assoc_right hR_f hm₁'_Rf
  have hr' : R s' mR := hR s m₁ (PartialCommMonoid.union mR mf) o s'
    (PartialCommMonoid.union m₁' (PartialCommMonoid.union mR mf)) h1_Rf hstep' mR hr
  refine ⟨ho, PartialCommMonoid.union m₁' mR, h1R_f,
    (PartialCommMonoid.union_assoc_of_disjoint hm₁'_R h1R_f).symm, ?_⟩
  exact postByOutcome_imp ho (fun hq ↦ ⟨m₁', mR, hm₁'_R, rfl, hq, hr'⟩)
    (fun hq ↦ ⟨m₁', mR, hm₁'_R, rfl, hq, hr'⟩) hq

/-- Frame rule for under-approximating validity under backward store invariance of the frame
assertion `R`. -/
theorem uxValid_frame_of_storeInvariance
    {sem : (σ × μ) → ExecOutcome → (σ × μ) → Prop}
    {P Qok Qerr R : σ → μ → Prop}
    (h : UXValid sem P Qok Qerr)
    (hR_back : ∀ s m mf o s' m',
      PartialCommMonoid.disjoint m mf →
      PartialCommMonoid.disjoint m' mf →
      sem (s, PartialCommMonoid.union m mf) o (s', PartialCommMonoid.union m' mf) →
      ∀ mR, R s' mR → R s mR) :
    UXValid sem (fun s m ↦ sepConj (P s) (R s) m)
      (fun s m ↦ sepConj (Qok s) (R s) m)
      (fun s m ↦ sepConj (Qerr s) (R s) m) := by
  intro o s' m' mf ho hq hdisj
  have hsep : sepConj (postByOutcome Qok Qerr o s') (R s') m' := by
    cases o with
    | ok => exact hq
    | err => exact hq
    | miss => exact absurd rfl ho
  rcases hsep with ⟨m₁', mR, h1R', rfl, hq₁, hr'⟩
  obtain ⟨hR_f, h1_Rf'⟩ := disjoint_union_assoc_left h1R' hdisj
  obtain ⟨s, m₁, hp, hm₁_Rf, hstep⟩ := h o s' m₁' (PartialCommMonoid.union mR mf) ho hq₁ h1_Rf'
  obtain ⟨hm₁_R, h1R_f⟩ := disjoint_union_assoc_right hR_f hm₁_Rf
  have hr : R s mR :=
    hR_back s m₁ (PartialCommMonoid.union mR mf) o s' m₁' hm₁_Rf h1_Rf' hstep mR hr'
  refine ⟨s, PartialCommMonoid.union m₁ mR, ⟨m₁, mR, hm₁_R, rfl, hp, hr⟩, h1R_f, ?_⟩
  rw [PartialCommMonoid.union_assoc_of_disjoint hm₁_R h1R_f,
    PartialCommMonoid.union_assoc_of_disjoint h1R' hdisj]
  exact hstep

/-- Frame rule for exact validity under forward and backward store invariance of `R`. -/
theorem exValid_frame_of_storeInvariance
    {sem : (σ × μ) → ExecOutcome → (σ × μ) → Prop}
    {P Qok Qerr R : σ → μ → Prop}
    (h : EXValid sem P Qok Qerr)
    (hR_fwd : ∀ s m mf o s' m'',
      PartialCommMonoid.disjoint m mf →
      sem (s, PartialCommMonoid.union m mf) o (s', m'') →
      ∀ mR, R s mR → R s' mR)
    (hR_back : ∀ s m mf o s' m',
      PartialCommMonoid.disjoint m mf →
      PartialCommMonoid.disjoint m' mf →
      sem (s, PartialCommMonoid.union m mf) o (s', PartialCommMonoid.union m' mf) →
      ∀ mR, R s' mR → R s mR) :
    EXValid sem (fun s m ↦ sepConj (P s) (R s) m)
      (fun s m ↦ sepConj (Qok s) (R s) m)
      (fun s m ↦ sepConj (Qerr s) (R s) m) :=
  ⟨oxValid_frame_of_storeInvariance h.1 hR_fwd, uxValid_frame_of_storeInvariance h.2 hR_back⟩

/-- Sequential composition rule for over-approximating validity with short-circuiting errors. -/
theorem oxValid_seq_of_seqRule
    {sem₁ sem₂ sem₁₂ : (σ × μ) → ExecOutcome → (σ × μ) → Prop}
    {P P₁ Qok Qerr₁ Qerr₂ : σ → μ → Prop}
    (h₁ : OXValid sem₁ P P₁ Qerr₁) (h₂ : OXValid sem₂ P₁ Qok Qerr₂)
    (hseq : ∀ a o c, sem₁₂ a o c ↔
      (o = .err ∧ sem₁ a .err c) ∨
      (o = .miss ∧ sem₁ a .miss c) ∨
      (∃ b, sem₁ a .ok b ∧ sem₂ b o c)) :
    OXValid sem₁₂ P Qok (fun s m ↦ Qerr₁ s m ∨ Qerr₂ s m) := by
  intro s m mf o s'' m'' hp hdisj hstep
  rw [hseq] at hstep
  rcases hstep with ⟨rfl, h1err⟩ | ⟨rfl, h1miss⟩ | ⟨⟨sm, mm⟩, h1ok, h2⟩
  · obtain ⟨_, m', hm', rfl, hq1⟩ := h₁ s m mf .err s'' m'' hp hdisj h1err
    exact ⟨by decide, m', hm', rfl, Or.inl hq1⟩
  · obtain ⟨hmiss, _⟩ := h₁ s m mf .miss s'' m'' hp hdisj h1miss
    exact absurd rfl hmiss
  · obtain ⟨_, m₁, hm₁, rfl, hp₁⟩ := h₁ s m mf .ok sm mm hp hdisj h1ok
    obtain ⟨ho, m', hm', rfl, hq2⟩ := h₂ sm m₁ mf o s'' m'' hp₁ hm₁ h2
    exact ⟨ho, m', hm', rfl, postByOutcome_imp ho id Or.inr hq2⟩

/-- Sequential composition rule for under-approximating validity with short-circuiting errors. -/
theorem uxValid_seq_of_seqRule
    {sem₁ sem₂ sem₁₂ : (σ × μ) → ExecOutcome → (σ × μ) → Prop}
    {P P₁ Qok Qerr₁ Qerr₂ : σ → μ → Prop}
    (h₁ : UXValid sem₁ P P₁ Qerr₁) (h₂ : UXValid sem₂ P₁ Qok Qerr₂)
    (hseq : ∀ a o c, sem₁₂ a o c ↔
      (o = .err ∧ sem₁ a .err c) ∨
      (o = .miss ∧ sem₁ a .miss c) ∨
      (∃ b, sem₁ a .ok b ∧ sem₂ b o c)) :
    UXValid sem₁₂ P Qok (fun s m ↦ Qerr₁ s m ∨ Qerr₂ s m) := by
  intro o s'' m'' mf ho hq hdisj
  cases o with
  | miss => exact absurd rfl ho
  | ok =>
    obtain ⟨sm, m₁, hp₁, hm₁, h2⟩ := h₂ .ok s'' m'' mf ho hq hdisj
    obtain ⟨s, m, hp, hm, h1⟩ := h₁ .ok sm m₁ mf (by decide) hp₁ hm₁
    exact ⟨s, m, hp, hm,
      (hseq _ _ _).mpr (Or.inr (Or.inr ⟨(sm, PartialCommMonoid.union m₁ mf), h1, h2⟩))⟩
  | err =>
    rcases hq with hq1 | hq2
    · obtain ⟨s, m, hp, hm, h1⟩ := h₁ .err s'' m'' mf (by decide) hq1 hdisj
      exact ⟨s, m, hp, hm, (hseq _ _ _).mpr (Or.inl ⟨rfl, h1⟩)⟩
    · obtain ⟨sm, m₁, hp₁, hm₁, h2⟩ := h₂ .err s'' m'' mf (by decide) hq2 hdisj
      obtain ⟨s, m, hp, hm, h1⟩ := h₁ .ok sm m₁ mf (by decide) hp₁ hm₁
      exact ⟨s, m, hp, hm,
        (hseq _ _ _).mpr (Or.inr (Or.inr ⟨(sm, PartialCommMonoid.union m₁ mf), h1, h2⟩))⟩

/-- Sequential composition rule for exact validity with short-circuiting errors. -/
theorem exValid_seq_of_seqRule
    {sem₁ sem₂ sem₁₂ : (σ × μ) → ExecOutcome → (σ × μ) → Prop}
    {P P₁ Qok Qerr₁ Qerr₂ : σ → μ → Prop}
    (h₁ : EXValid sem₁ P P₁ Qerr₁) (h₂ : EXValid sem₂ P₁ Qok Qerr₂)
    (hseq : ∀ a o c, sem₁₂ a o c ↔
      (o = .err ∧ sem₁ a .err c) ∨
      (o = .miss ∧ sem₁ a .miss c) ∨
      (∃ b, sem₁ a .ok b ∧ sem₂ b o c)) :
    EXValid sem₁₂ P Qok (fun s m ↦ Qerr₁ s m ∨ Qerr₂ s m) :=
  ⟨oxValid_seq_of_seqRule h₁.1 h₂.1 hseq, uxValid_seq_of_seqRule h₁.2 h₂.2 hseq⟩

/-- Under-approximating validity holds vacuously when both postconditions are `False`. -/
theorem uxValid_false_post (sem : (σ × μ) → ExecOutcome → (σ × μ) → Prop)
    (P : σ → μ → Prop) :
    UXValid sem P (fun _ _ ↦ False) (fun _ _ ↦ False) := by
  intro o _ _ _ ho hq _
  cases o with
  | ok => exact False.elim hq
  | err => exact False.elim hq
  | miss => exact absurd rfl ho

/-- Over-approximating validity with `False` postconditions characterizes non-termination from
every framed `P`-state. -/
theorem oxValid_false_post_iff {sem : (σ × μ) → ExecOutcome → (σ × μ) → Prop}
    {P : σ → μ → Prop} :
    OXValid sem P (fun _ _ ↦ False) (fun _ _ ↦ False) ↔
      ∀ s m mf o s' m'', P s m → PartialCommMonoid.disjoint m mf →
        ¬ sem (s, PartialCommMonoid.union m mf) o (s', m'') := by
  constructor
  · intro h s m mf o s' m'' hp hdisj hstep
    obtain ⟨ho, _, _, _, hq⟩ := h s m mf o s' m'' hp hdisj hstep
    cases o with
    | ok => exact hq
    | err => exact hq
    | miss => exact ho rfl
  · intro h s m mf o s' m'' hp hdisj hstep
    exact absurd hstep (h s m mf o s' m'' hp hdisj)

/-- Exact validity with `False` postconditions characterizes non-termination from every framed
`P`-state. -/
theorem exValid_false_post_iff {sem : (σ × μ) → ExecOutcome → (σ × μ) → Prop}
    {P : σ → μ → Prop} :
    EXValid sem P (fun _ _ ↦ False) (fun _ _ ↦ False) ↔
      ∀ s m mf o s' m'', P s m → PartialCommMonoid.disjoint m mf →
        ¬ sem (s, PartialCommMonoid.union m mf) o (s', m'') := by
  rw [exValid_iff, oxValid_false_post_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, uxValid_false_post sem P⟩⟩

end Validity

section Counterexamples

private lemma empty_finmap_eq_empty (m : Finmap (fun _ : Empty ↦ Unit)) : m = ∅ := by
  apply Finmap.ext_lookup
  intro x
  exact x.elim

private lemma empty_finmap_eq (m₁ m₂ : Finmap (fun _ : Empty ↦ Unit)) : m₁ = m₂ :=
  (empty_finmap_eq_empty m₁).trans (empty_finmap_eq_empty m₂).symm

/-- Postcondition weakening fails for exact validity (`EXValid`): a command mapping `true`
exclusively to `true` satisfies exact validity for `Q₁ := fun b _ ↦ b = true`, yet fails
under-approximating validity when weakened to `Q₂ := fun _ _ ↦ True`, since `false` cannot be
reached. -/
theorem not_exValid_post_weaken_counterexample :
    ∃ (sem : (Bool × Finmap (fun _ : Empty ↦ Unit)) → ExecOutcome →
        (Bool × Finmap (fun _ : Empty ↦ Unit)) → Prop)
      (P Q₁ Q₂ Qerr : Bool → Finmap (fun _ : Empty ↦ Unit) → Prop),
      EXValid sem P Q₁ Qerr ∧ (∀ s m, Q₁ s m → Q₂ s m) ∧ ¬ EXValid sem P Q₂ Qerr := by
  let μ := Finmap (fun _ : Empty ↦ Unit)
  let sem : (Bool × μ) → ExecOutcome → (Bool × μ) → Prop :=
    fun ⟨b, _⟩ o ⟨b', _⟩ ↦ o = .ok ∧ b = true ∧ b' = true
  let P : Bool → μ → Prop := fun b _ ↦ b = true
  let Q₁ : Bool → μ → Prop := fun b _ ↦ b = true
  let Q₂ : Bool → μ → Prop := fun _ _ ↦ True
  let Qerr : Bool → μ → Prop := fun _ _ ↦ False
  refine ⟨sem, P, Q₁, Q₂, Qerr, ?_, fun _ _ _ ↦ trivial, ?_⟩
  · refine ⟨?_, ?_⟩
    · rintro s m mf o s' m'' rfl _ ⟨rfl, _, rfl⟩
      exact ⟨by decide, ∅, Finmap.disjoint_empty mf, empty_finmap_eq _ _, rfl⟩
    · rintro o s' m' mf ho hq _
      cases o with
      | ok =>
        rcases hq with rfl
        exact ⟨true, ∅, rfl, Finmap.disjoint_empty mf, ⟨rfl, rfl, rfl⟩⟩
      | err => exact False.elim hq
      | miss => exact absurd rfl ho
  · intro h
    obtain ⟨_, _, _, _, hstep⟩ :=
      h.2 .ok false ∅ ∅ (by decide) trivial (Finmap.disjoint_empty ∅)
    exact absurd hstep.2.2 (by decide)

/-- The conjunction rule fails in general for exact validity (`EXValid`): when `P₁` (`s = 0`) and
`P₂` (`s = 1`) are disjoint preconditions whose postconditions `Q₁` and `Q₂` overlap on `s = 0`,
`P₁ ∧ P₂` is unsatisfiable whereas `Q₁ ∧ Q₂` holds at `s = 0`, violating under-approximating
validity. -/
theorem not_exValid_conj_rule_counterexample :
    ∃ (sem : (Nat × Finmap (fun _ : Empty ↦ Unit)) → ExecOutcome →
        (Nat × Finmap (fun _ : Empty ↦ Unit)) → Prop)
      (P₁ P₂ Q₁ Q₂ Qerr : Nat → Finmap (fun _ : Empty ↦ Unit) → Prop),
      EXValid sem P₁ Q₁ Qerr ∧ EXValid sem P₂ Q₂ Qerr ∧
      ¬ EXValid sem (fun s m ↦ P₁ s m ∧ P₂ s m)
        (fun s m ↦ Q₁ s m ∧ Q₂ s m) Qerr := by
  let μ := Finmap (fun _ : Empty ↦ Unit)
  let sem : (Nat × μ) → ExecOutcome → (Nat × μ) → Prop :=
    fun ⟨s, _⟩ o ⟨s', _⟩ ↦ o = .ok ∧ ((s = 0 ∧ s' = 0) ∨ (s = 1 ∧ s' = 0) ∨ (s = 0 ∧ s' = 1))
  let P₁ : Nat → μ → Prop := fun s _ ↦ s = 0
  let P₂ : Nat → μ → Prop := fun s _ ↦ s = 1
  let Q₁ : Nat → μ → Prop := fun s _ ↦ s = 0 ∨ s = 1
  let Q₂ : Nat → μ → Prop := fun s _ ↦ s = 0
  let Qerr : Nat → μ → Prop := fun _ _ ↦ False
  refine ⟨sem, P₁, P₂, Q₁, Q₂, Qerr, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rintro s m mf o s' m'' rfl _ ⟨rfl, hcases⟩
      rcases hcases with ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨_, rfl⟩
      · exact ⟨by decide, ∅, Finmap.disjoint_empty mf, empty_finmap_eq _ _, Or.inl rfl⟩
      · exact absurd h1 (by decide)
      · exact ⟨by decide, ∅, Finmap.disjoint_empty mf, empty_finmap_eq _ _, Or.inr rfl⟩
    · intro o s' m' mf ho hq _
      cases o with
      | ok =>
        rcases hq with rfl | rfl
        · exact ⟨0, ∅, rfl, Finmap.disjoint_empty mf, ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
        · exact ⟨0, ∅, rfl, Finmap.disjoint_empty mf, ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩⟩
      | err => exact False.elim hq
      | miss => exact absurd rfl ho
  · refine ⟨?_, ?_⟩
    · rintro s m mf o s' m'' rfl _ ⟨rfl, hcases⟩
      rcases hcases with ⟨h0, _⟩ | ⟨_, rfl⟩ | ⟨h0, _⟩
      · exact absurd h0 (by decide)
      · exact ⟨by decide, ∅, Finmap.disjoint_empty mf, empty_finmap_eq _ _, rfl⟩
      · exact absurd h0 (by decide)
    · intro o s' m' mf ho hq _
      cases o with
      | ok =>
        rcases hq with rfl
        exact ⟨1, ∅, rfl, Finmap.disjoint_empty mf, ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩
      | err => exact False.elim hq
      | miss => exact absurd rfl ho
  · intro h
    obtain ⟨_, _, ⟨rfl, h1⟩, _, _⟩ :=
      h.2 .ok 0 ∅ ∅ (by decide) ⟨Or.inl rfl, rfl⟩ (Finmap.disjoint_empty ∅)
    exact absurd h1 (by decide)

end Counterexamples

end

end PaperLib.SeparationLogic
