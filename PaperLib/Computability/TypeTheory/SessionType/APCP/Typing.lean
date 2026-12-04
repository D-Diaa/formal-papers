module

public import PaperLib.Computability.TypeTheory.SessionType.Priority
public import PaperLib.Computability.TypeTheory.SessionType.APCP.Subst

/-!
# Priority-Annotated Typing and Unfolding Relations in APCP

This module formalizes the parameterized linear session typing judgment `APCP.HasTypeGen` for
Asynchronous Priority-based Classical Processes (APCP), its priority-checked specialization
`APCP.HasType` and priority-erased specialization `APCP.HasUnprioType`, priority-check
monotonicity, the up-to-unfolding context relation `APCP.TypingUnfold` and its symmetric closure
`APCP.TypingUnfoldEquiv`, reflexivity on typed processes, and constructive non-vacuity and
priority-separation witnesses under standard Lean axioms.

## Main declarations

- `APCP.HasTypeGen`, `APCP.HasTypeGenBranches`, `APCP.HasType`, `APCP.HasUnprioType`: inductive
  priority-annotated and priority-erased session typing judgments.
- `APCP.hasTypeGenBranches_iff_forall₂`, `APCP.HasTypeGen.branch_of_forall₂`,
  `APCP.HasTypeGen.ind`: `List.Forall₂` branch equivalence and single-motive induction eliminator.
- `APCP.hasTypeGen_mono_checkPrio`, `APCP.hasType_to_hasUnprioType`: monotonicity of typing under
  erasure of priority checks.
- `APCP.TypeUnfoldEquiv`, `APCP.TypeUnfoldEquivBranches`, `APCP.HasOuterTensor`,
  `APCP.CtxUnfoldEquiv`: congruence-equivalence on session types and linear contexts up to
  arbitrary recursive folding and unfolding.
- `APCP.TypingUnfold`, `APCP.TypingUnfoldBranches`, `APCP.TypingUnfoldEquiv`,
  `APCP.TypingUnfoldEquiv_def`, `APCP.TypingUnfoldEquiv_iff`, `APCP.TypingUnfoldEquiv.symm`,
  `APCP.TypingUnfoldEquiv.trans`, `APCP.TypingUnfold.refl_of_hasTypeGen`: asymmetric and symmetric
  context-unfolding relations together with reflexivity, transitivity, and context soundness.
- `APCP.exists_hasType_nontrivial`, `APCP.exists_hasUnprioType_not_hasType`,
  `APCP.exists_hasType_shadowed_binder`, `APCP.exists_typingUnfoldEquiv_two_unfold`,
  `APCP.exists_not_typingUnfoldEquiv_prioMismatch`: closed nontrivial typing, priority-check
  separation, shadowed-binder, multi-step unfolding, and priority-mismatch witnesses.
-/

public section

namespace APCP

open SessionType

universe u v w

mutual
  /-- Parameterized linear session typing judgment `HasTypeGen checkPrio Ω Γ P` for APCP
  processes. When `checkPrio = true`, input and branching prefixes enforce strict priority
  ordering `(o : ℕ∞) < prEnv Γ`; when `checkPrio = false`, priority checks are erased. -/
  inductive HasTypeGen {Name : Type u} {Label : Type v} {RecVar : Type w}
      (checkPrio : Bool) [DecidableEq Name] [DecidableEq RecVar] :
      RecCtx Label RecVar → LinCtx Name Label RecVar → Proc Name Label RecVar → Prop
    | empty {Ω : RecCtx Label RecVar} : HasTypeGen checkPrio Ω ∅ .nil
    | unit {Ω : RecCtx Label RecVar} {Γ : LinCtx Name Label RecVar}
        {P : Proc Name Label RecVar} (x : Name) (hx : x ∉ Γ)
        (h : HasTypeGen checkPrio Ω Γ P) :
        HasTypeGen checkPrio Ω (Γ.insert x .unit) P
    | fwd {Ω : RecCtx Label RecVar} (x y : Name) (hxy : x ≠ y)
        (A : PriorityType Label RecVar) :
        HasTypeGen checkPrio Ω (ctxOfZip [x, y] [A.dual, A]) (.fwd x y)
    | mix {Ω : RecCtx Label RecVar} {Γ Δ : LinCtx Name Label RecVar}
        {P Q : Proc Name Label RecVar} (hdisj : Γ.Disjoint Δ)
        (hP : HasTypeGen checkPrio Ω Γ P) (hQ : HasTypeGen checkPrio Ω Δ Q) :
        HasTypeGen checkPrio Ω (Γ ∪ Δ) (.par P Q)
    | cycle {Ω : RecCtx Label RecVar} (fwdEn : Bool) (x y : Name) (hxy : x ≠ y)
        {Γ : LinCtx Name Label RecVar} {P : Proc Name Label RecVar}
        (hx : x ∉ Γ) (hy : y ∉ Γ) (A : PriorityType Label RecVar)
        (hP : HasTypeGen checkPrio Ω ((Γ.insert x A).insert y A.dual) P) :
        HasTypeGen checkPrio Ω Γ (.res fwdEn x y P)
    | tensor {Ω : RecCtx Label RecVar} (o : ℕ) (x y z : Name)
        (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (A B : PriorityType Label RecVar) :
        HasTypeGen checkPrio Ω
          (ctxOfZip [x, y, z] [.tensor o A B, A.dual, B.dual]) (.output x y z)
    | parr {Ω : RecCtx Label RecVar} (o : ℕ) (x y z : Name)
        {Γ : LinCtx Name Label RecVar} {P : Proc Name Label RecVar}
        (hx : x ∉ Γ) (hy : y ∉ Γ) (hz : z ∉ Γ) (hyz : y ≠ z)
        (A B : PriorityType Label RecVar) (hprio : checkPrio = true → (o : ℕ∞) < prEnv Γ)
        (hP : HasTypeGen checkPrio Ω ((Γ.insert y A).insert z B) P) :
        HasTypeGen checkPrio Ω (Γ.insert x (.parr o A B)) (.input x y z P)
    | oplus {Ω : RecCtx Label RecVar} (o : ℕ) (x z : Name) (hxz : x ≠ z)
        (j : Label) (Aⱼ : PriorityType Label RecVar)
        (bs : List (Label × PriorityType Label RecVar)) (hj : (j, Aⱼ) ∈ bs) :
        HasTypeGen checkPrio Ω (ctxOfZip [x, z] [.select o bs, Aⱼ.dual]) (.select x z j)
    | branch {Ω : RecCtx Label RecVar} (o : ℕ) (x z : Name)
        {Γ : LinCtx Name Label RecVar} (hx : x ∉ Γ) (hz : z ∉ Γ)
        (bsT : List (Label × PriorityType Label RecVar))
        (bsP : List (Label × Proc Name Label RecVar))
        (hprio : checkPrio = true → (o : ℕ∞) < prEnv Γ)
        (hbs : HasTypeGenBranches checkPrio Ω Γ z bsT bsP) :
        HasTypeGen checkPrio Ω (Γ.insert x (.branch o bsT)) (.branch x z bsP)
    | recDef [Infinite RecVar] {Ω : RecCtx Label RecVar} (X : RecVar) (hX : X ∉ Ω)
        (zs : List Name) (hzs : zs.Nodup) (As : List (PriorityType Label RecVar))
        (hlen : zs.length = As.length) (t : ℕ) (ht : topPriorityList As < t)
        {P : Proc Name Label RecVar}
        (hP : HasTypeGen checkPrio (Ω.insert X As)
          (ctxOfZip zs (As.map (PriorityType.unfold t X))) P) :
        HasTypeGen checkPrio Ω (ctxOfZip zs (As.map (.mu X))) (.recDef X zs P)
    | recCall {Ω : RecCtx Label RecVar} (X : RecVar)
        (As : List (PriorityType Label RecVar)) (hX : Ω.lookup X = some As)
        (zs : List Name) (hzs : zs.Nodup) (hlen : zs.length = As.length) (t : ℕ) :
        HasTypeGen checkPrio Ω
          (ctxOfZip zs (As.map (fun A ↦ .mu X (A.lift t)))) (.recCall X zs)

  /-- Pointwise typing judgment across labelled branch lists, matching branch labels
  syntactically and typing each branch process under `Γ.insert z A`. -/
  inductive HasTypeGenBranches {Name : Type u} {Label : Type v} {RecVar : Type w}
      (checkPrio : Bool) [DecidableEq Name] [DecidableEq RecVar] :
      RecCtx Label RecVar → LinCtx Name Label RecVar → Name →
      List (Label × PriorityType Label RecVar) →
      List (Label × Proc Name Label RecVar) → Prop
    | nil {Ω : RecCtx Label RecVar} {Γ : LinCtx Name Label RecVar} {z : Name} :
        HasTypeGenBranches checkPrio Ω Γ z [] []
    | cons {Ω : RecCtx Label RecVar} {Γ : LinCtx Name Label RecVar} {z : Name}
        {ℓ : Label} {A : PriorityType Label RecVar} {P : Proc Name Label RecVar}
        {bsT : List (Label × PriorityType Label RecVar)}
        {bsP : List (Label × Proc Name Label RecVar)} :
        HasTypeGen checkPrio Ω (Γ.insert z A) P →
        HasTypeGenBranches checkPrio Ω Γ z bsT bsP →
        HasTypeGenBranches checkPrio Ω Γ z ((ℓ, A) :: bsT) ((ℓ, P) :: bsP)
end

/-- Priority-checked APCP typing judgment `P ⊢ Ω; Γ`. -/
abbrev HasType {Name : Type u} {Label : Type v} {RecVar : Type w}
    [DecidableEq Name] [DecidableEq RecVar]
    (Ω : RecCtx Label RecVar) (Γ : LinCtx Name Label RecVar)
    (P : Proc Name Label RecVar) : Prop :=
  HasTypeGen true Ω Γ P

/-- Priority-erased APCP typing judgment `P ⊢* Ω; Γ`. -/
abbrev HasUnprioType {Name : Type u} {Label : Type v} {RecVar : Type w}
    [DecidableEq Name] [DecidableEq RecVar]
    (Ω : RecCtx Label RecVar) (Γ : LinCtx Name Label RecVar)
    (P : Proc Name Label RecVar) : Prop :=
  HasTypeGen false Ω Γ P

mutual
  /-- Congruence-equivalence of priority-annotated session types up to arbitrary recursive
  folding and unfolding (`μ X. A ~ A.unfold t X`). -/
  inductive TypeUnfoldEquiv {Label : Type v} {RecVar : Type w} [DecidableEq RecVar] :
      PriorityType Label RecVar → PriorityType Label RecVar → Prop
    | refl (A : PriorityType Label RecVar) : TypeUnfoldEquiv A A
    | symm {A B : PriorityType Label RecVar} (h : TypeUnfoldEquiv A B) : TypeUnfoldEquiv B A
    | trans {A B C : PriorityType Label RecVar}
        (h₁ : TypeUnfoldEquiv A B) (h₂ : TypeUnfoldEquiv B C) : TypeUnfoldEquiv A C
    | tensor (o : ℕ) {A₁ A₂ B₁ B₂ : PriorityType Label RecVar}
        (hA : TypeUnfoldEquiv A₁ A₂) (hB : TypeUnfoldEquiv B₁ B₂) :
        TypeUnfoldEquiv (.tensor o A₁ B₁) (.tensor o A₂ B₂)
    | parr (o : ℕ) {A₁ A₂ B₁ B₂ : PriorityType Label RecVar}
        (hA : TypeUnfoldEquiv A₁ A₂) (hB : TypeUnfoldEquiv B₁ B₂) :
        TypeUnfoldEquiv (.parr o A₁ B₁) (.parr o A₂ B₂)
    | oplus (o : ℕ) {bs₁ bs₂ : List (Label × PriorityType Label RecVar)}
        (hbs : TypeUnfoldEquivBranches bs₁ bs₂) :
        TypeUnfoldEquiv (.select o bs₁) (.select o bs₂)
    | branch (o : ℕ) {bs₁ bs₂ : List (Label × PriorityType Label RecVar)}
        (hbs : TypeUnfoldEquivBranches bs₁ bs₂) :
        TypeUnfoldEquiv (.branch o bs₁) (.branch o bs₂)
    | mu (X : RecVar) {A B : PriorityType Label RecVar}
        (h : TypeUnfoldEquiv A B) : TypeUnfoldEquiv (.mu X A) (.mu X B)
    | unfold [Infinite RecVar] (t : ℕ) (X : RecVar) (A : PriorityType Label RecVar) :
        TypeUnfoldEquiv (.mu X A) (A.unfold t X)

  /-- Pointwise branch equivalence for `TypeUnfoldEquiv`. -/
  inductive TypeUnfoldEquivBranches {Label : Type v} {RecVar : Type w} [DecidableEq RecVar] :
      List (Label × PriorityType Label RecVar) →
      List (Label × PriorityType Label RecVar) → Prop
    | nil : TypeUnfoldEquivBranches [] []
    | cons {ℓ : Label} {A B : PriorityType Label RecVar}
        {bs₁ bs₂ : List (Label × PriorityType Label RecVar)}
        (hA : TypeUnfoldEquiv A B) (hbs : TypeUnfoldEquivBranches bs₁ bs₂) :
        TypeUnfoldEquivBranches ((ℓ, A) :: bs₁) ((ℓ, B) :: bs₂)
end

attribute [refl] TypeUnfoldEquiv.refl TypeUnfoldEquivBranches.nil
attribute [symm] TypeUnfoldEquiv.symm
attribute [trans] TypeUnfoldEquiv.trans

/-- `TypeUnfoldEquiv` is an equivalence relation on `PriorityType`. -/
theorem TypeUnfoldEquiv.equivalence {Label : Type v} {RecVar : Type w} [DecidableEq RecVar] :
    Equivalence (TypeUnfoldEquiv (Label := Label) (RecVar := RecVar)) where
  refl := TypeUnfoldEquiv.refl
  symm := TypeUnfoldEquiv.symm
  trans := TypeUnfoldEquiv.trans

private theorem TypeUnfoldEquivBranches.symm {Label : Type v} {RecVar : Type w} [DecidableEq RecVar]
    {bs₁ bs₂ : List (Label × PriorityType Label RecVar)}
    (h : TypeUnfoldEquivBranches bs₁ bs₂) : TypeUnfoldEquivBranches bs₂ bs₁ := by
  cases h with
  | nil => exact .nil
  | cons hA hbs => exact .cons hA.symm (TypeUnfoldEquivBranches.symm hbs)

private theorem TypeUnfoldEquivBranches.trans {Label : Type v} {RecVar : Type w}
    [DecidableEq RecVar]
    {bs₁ bs₂ bs₃ : List (Label × PriorityType Label RecVar)}
    (h₁₂ : TypeUnfoldEquivBranches bs₁ bs₂) (h₂₃ : TypeUnfoldEquivBranches bs₂ bs₃) :
    TypeUnfoldEquivBranches bs₁ bs₃ := by
  cases h₁₂ with
  | nil => cases h₂₃; exact .nil
  | cons hA hbs₁ =>
    cases h₂₃ with
    | cons hB hbs₂ => exact .cons (hA.trans hB) (TypeUnfoldEquivBranches.trans hbs₁ hbs₂)

private theorem typeUnfoldEquivBranches_dual {Label : Type v} {RecVar : Type w} [DecidableEq RecVar]
    {bs₁ bs₂ : List (Label × PriorityType Label RecVar)} (h : TypeUnfoldEquivBranches bs₁ bs₂)
    (ih : ∀ p ∈ bs₁, ∀ Q, TypeUnfoldEquiv p.2 Q → TypeUnfoldEquiv p.2.dual Q.dual) :
    TypeUnfoldEquivBranches (bs₁.map (Prod.map id PriorityType.dual))
      (bs₂.map (Prod.map id PriorityType.dual)) := by
  cases h with
  | nil => exact .nil
  | cons hA hbs =>
    exact .cons (ih _ List.mem_cons_self _ hA)
      (typeUnfoldEquivBranches_dual hbs fun q hq ↦ ih q (List.mem_cons_of_mem _ hq))

/-- Type-level unfolding equivalence `TypeUnfoldEquiv` commutes with session-type duality. -/
theorem TypeUnfoldEquiv.dual {Label : Type v} {RecVar : Type w} [DecidableEq RecVar]
    {A B : PriorityType Label RecVar} (h : TypeUnfoldEquiv A B) :
    TypeUnfoldEquiv A.dual B.dual := by
  refine TypeUnfoldEquiv.rec
    (motive_1 := fun A B _ ↦ TypeUnfoldEquiv A.dual B.dual)
    (motive_2 := fun bs₁ bs₂ _ ↦ TypeUnfoldEquivBranches
      (bs₁.map (Prod.map id PriorityType.dual))
      (bs₂.map (Prod.map id PriorityType.dual)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro A; exact .refl _
  · intro _ _ _ ih; exact ih.symm
  · intro _ _ _ _ _ ih1 ih2; exact ih1.trans ih2
  · intro o _ _ _ _ _ _ ihA ihB; simp only [PriorityType.dual_tensor]; exact .parr o ihA ihB
  · intro o _ _ _ _ _ _ ihA ihB; simp only [PriorityType.dual_parr]; exact .tensor o ihA ihB
  · intro o _ _ _ ih; simp only [PriorityType.dual_select]; exact .branch o ih
  · intro o _ _ _ ih; simp only [PriorityType.dual_branch]; exact .oplus o ih
  · intro X _ _ _ ih; simp only [PriorityType.dual_mu]; exact .mu X ih
  · intro _ t X A
    rw [PriorityType.dual_mu, PriorityType.unfold_dual]
    exact .unfold t X A.dual
  · exact .nil
  · intro _ _ _ _ _ _ _ ihA ihB; exact .cons ihA ihB

/-- Predicate witnessing that a session type unwraps finite leading `μ`-binders to an outer
`tensor o` constructor. -/
inductive HasOuterTensor {Label : Type v} {RecVar : Type w} (o : ℕ) :
    PriorityType Label RecVar → Prop
  | base (A B : PriorityType Label RecVar) : HasOuterTensor o (.tensor o A B)
  | mu (X : RecVar) {A : PriorityType Label RecVar} :
      HasOuterTensor o A → HasOuterTensor o (.mu X A)

private theorem HasOuterTensor.perm {Label : Type v} {RecVar : Type w} [DecidableEq RecVar]
    {o : ℕ} (π : Equiv.Perm RecVar) {A : PriorityType Label RecVar} (h : HasOuterTensor o A) :
    HasOuterTensor o (A.perm π) := by
  induction h with
  | base A B => simp only [PriorityType.perm_tensor]; exact .base _ _
  | mu X _ ih => simp only [PriorityType.perm_mu]; exact .mu (π X) ih

private theorem HasOuterTensor.perm_iff {Label : Type v} {RecVar : Type w} [DecidableEq RecVar]
    {o : ℕ} (π : Equiv.Perm RecVar) (A : PriorityType Label RecVar) :
    HasOuterTensor o (A.perm π) ↔ HasOuterTensor o A := by
  refine ⟨fun h ↦ ?_, HasOuterTensor.perm π⟩
  have h1 := HasOuterTensor.perm π⁻¹ h
  rwa [← PriorityType.perm_mul, inv_mul_cancel, PriorityType.perm_one] at h1

private theorem hasOuterTensor_lift_elim_aux {Label : Type v} {RecVar : Type w} {o t : ℕ}
    (n : ℕ) :
    ∀ A : PriorityType Label RecVar, A.size ≤ n →
      HasOuterTensor o (A.lift t) → ∃ o', o = o' + t ∧ HasOuterTensor o' A := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A hsz h0
    cases A with
    | tensor o' A₁ A₂ =>
      simp only [PriorityType.lift_tensor] at h0
      cases h0
      exact ⟨o', rfl, .base A₁ A₂⟩
    | parr | select | branch | unit | var =>
      simp only [PriorityType.lift_parr, PriorityType.lift_select, PriorityType.lift_branch,
        PriorityType.lift_unit, PriorityType.lift_var] at h0
      cases h0
    | mu X B =>
      simp only [PriorityType.lift_mu] at h0
      simp only [PriorityType.size_mu] at hsz
      cases h0 with
      | mu _ hB =>
        rcases ih B.size (by omega) B le_rfl hB with ⟨o', rfl, hBo'⟩
        exact ⟨o', rfl, .mu X hBo'⟩

private theorem hasOuterTensor_lift_elim {Label : Type v} {RecVar : Type w} {o t : ℕ}
    {A : PriorityType Label RecVar} (h : HasOuterTensor o (A.lift t)) :
    ∃ o', o = o' + t ∧ HasOuterTensor o' A :=
  hasOuterTensor_lift_elim_aux A.size A le_rfl h

private theorem hasOuterTensor_subst_aux {Label : Type v} {RecVar : Type w}
    [DecidableEq RecVar] [Infinite RecVar] {o : ℕ} (n : ℕ) :
    ∀ A : PriorityType Label RecVar, A.size ≤ n → HasOuterTensor o A → ∀ X B,
      HasOuterTensor o (A.subst X B) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A hsz hA X B
    cases hA with
    | base _ _ => simp only [PriorityType.subst_tensor]; exact .base _ _
    | @mu Y C hC =>
      simp only [PriorityType.size_mu] at hsz
      by_cases hYX : Y = X
      · subst hYX
        rw [PriorityType.subst_mu_self]
        exact .mu Y hC
      · by_cases hmem : Y ∈ B.frv
        · rw [PriorityType.subst_mu_of_ne_mem hYX hmem]
          dsimp only
          exact .mu _ (ih (C.perm _).size (by rw [PriorityType.size_perm]; omega)
            _ le_rfl ((HasOuterTensor.perm_iff _ C).mpr hC) _ _)
        · rw [PriorityType.subst_mu_of_ne_notMem hYX hmem]
          exact .mu Y (ih C.size (by omega) C le_rfl hC _ _)

private theorem hasOuterTensor_subst_of_has {Label : Type v} {RecVar : Type w}
    [DecidableEq RecVar] [Infinite RecVar] {o : ℕ}
    (A : PriorityType Label RecVar) (h : HasOuterTensor o A) (X : RecVar)
    (B : PriorityType Label RecVar) : HasOuterTensor o (A.subst X B) :=
  hasOuterTensor_subst_aux A.size A le_rfl h X B

private theorem hasOuterTensor_subst_elim_aux {Label : Type v} {RecVar : Type w}
    [DecidableEq RecVar] [Infinite RecVar] {o : ℕ} (X : RecVar)
    (B : PriorityType Label RecVar) (n : ℕ) :
    ∀ C : PriorityType Label RecVar, C.size ≤ n →
      HasOuterTensor o (C.subst X B) →
      HasOuterTensor o C ∨ (HasOuterTensor o B ∧ ∀ o', ¬ HasOuterTensor o' C) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro C hsz h0
    cases C with
    | tensor o' C₁ C₂ =>
      simp only [PriorityType.subst_tensor] at h0
      cases h0
      exact Or.inl (.base _ _)
    | parr | select | branch | unit =>
      simp only [PriorityType.subst_parr, PriorityType.subst_select,
        PriorityType.subst_branch, PriorityType.subst_unit] at h0
      cases h0
    | var Y =>
      by_cases hYX : Y = X
      · subst hYX
        rw [PriorityType.subst_var_self] at h0
        exact Or.inr ⟨h0, fun _ h ↦ by cases h⟩
      · rw [PriorityType.subst_var_ne hYX] at h0
        cases h0
    | mu Y D =>
      simp only [PriorityType.size_mu] at hsz
      by_cases hYX : Y = X
      · subst hYX
        rw [PriorityType.subst_mu_self] at h0
        exact Or.inl h0
      · by_cases hmem : Y ∈ B.frv
        · rw [PriorityType.subst_mu_of_ne_mem hYX hmem] at h0
          dsimp only at h0
          cases h0 with
          | mu _ hsub =>
            rcases ih (D.perm _).size (by rw [PriorityType.size_perm]; omega) _ le_rfl hsub
              with hp | ⟨hB, hno⟩
            · exact Or.inl (.mu Y ((HasOuterTensor.perm_iff _ D).mp hp))
            · exact Or.inr ⟨hB, fun o' hmu ↦ by
                cases hmu with | mu _ hD => exact hno o' ((HasOuterTensor.perm_iff _ D).mpr hD)⟩
        · rw [PriorityType.subst_mu_of_ne_notMem hYX hmem] at h0
          cases h0 with
          | mu _ hsub =>
            rcases ih D.size (by omega) D le_rfl hsub with hD | ⟨hB, hno⟩
            · exact Or.inl (.mu Y hD)
            · exact Or.inr ⟨hB, fun o' hmu ↦ by cases hmu with | mu _ hD => exact hno o' hD⟩

private theorem hasOuterTensor_subst_elim {Label : Type v} {RecVar : Type w}
    [DecidableEq RecVar] [Infinite RecVar] {o : ℕ} (X : RecVar)
    (B C : PriorityType Label RecVar) (h0 : HasOuterTensor o (C.subst X B)) :
    HasOuterTensor o C ∨ (HasOuterTensor o B ∧ ∀ o', ¬ HasOuterTensor o' C) :=
  hasOuterTensor_subst_elim_aux X B C.size C le_rfl h0

/-- `TypeUnfoldEquiv` preserves outer `tensor o` heads (up to leading `μ`-binders). -/
theorem TypeUnfoldEquiv.hasOuterTensor_iff {Label : Type v} {RecVar : Type w}
    [DecidableEq RecVar] (o : ℕ) {A B : PriorityType Label RecVar} (h : TypeUnfoldEquiv A B) :
    HasOuterTensor o A ↔ HasOuterTensor o B := by
  refine TypeUnfoldEquiv.rec
    (motive_1 := fun A B _ ↦ HasOuterTensor o A ↔ HasOuterTensor o B)
    (motive_2 := fun _ _ _ ↦ True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro _; exact Iff.rfl
  · intro _ _ _ ih; exact ih.symm
  · intro _ _ _ _ _ ih1 ih2; exact ih1.trans ih2
  · intro o' _ _ _ _ _ _ _ _
    constructor <;> intro h0 <;> cases h0 <;> exact .base _ _
  · intro _ _ _ _ _ _ _ _ _; constructor <;> intro h0 <;> cases h0
  · intro _ _ _ _ _; constructor <;> intro h0 <;> cases h0
  · intro _ _ _ _ _; constructor <;> intro h0 <;> cases h0
  · intro X _ _ _ ih
    exact ⟨fun h0 ↦ by cases h0 with | mu _ hA => exact .mu X (ih.mp hA),
      fun h0 ↦ by cases h0 with | mu _ hB => exact .mu X (ih.mpr hB)⟩
  · intro _ t X A
    rw [PriorityType.unfold_def]
    constructor
    · intro h0
      cases h0 with
      | mu _ hA => exact hasOuterTensor_subst_of_has A hA X (.mu X (A.lift t))
    · intro h0
      rcases hasOuterTensor_subst_elim X (.mu X (A.lift t)) A h0 with hA | ⟨hB, hno⟩
      · exact .mu X hA
      · cases hB with
        | mu _ hlift =>
          rcases hasOuterTensor_lift_elim hlift with ⟨o', _, hAo'⟩
          exact False.elim (hno o' hAo')
  · trivial
  · intro _ _ _ _ _ _ _ _ _; trivial

/-- Pointwise equivalence of linear contexts up to recursive type unfolding (`TypeUnfoldEquiv`). -/
def CtxUnfoldEquiv {Name : Type u} {Label : Type v} {RecVar : Type w}
    [DecidableEq Name] [DecidableEq RecVar]
    (Γ Γ' : LinCtx Name Label RecVar) : Prop :=
  ∀ x : Name, match Γ.lookup x, Γ'.lookup x with
    | none, none => True
    | some A, some A' => TypeUnfoldEquiv A A'
    | _, _ => False

/-- Definitional characterization of `CtxUnfoldEquiv`. -/
theorem ctxUnfoldEquiv_def {Name : Type u} {Label : Type v} {RecVar : Type w}
    [DecidableEq Name] [DecidableEq RecVar] (Γ Γ' : LinCtx Name Label RecVar) :
    CtxUnfoldEquiv Γ Γ' ↔ ∀ x : Name, match Γ.lookup x, Γ'.lookup x with
      | none, none => True
      | some A, some A' => TypeUnfoldEquiv A A'
      | _, _ => False :=
  Iff.rfl

/-- Reflexivity of `CtxUnfoldEquiv`. -/
@[refl] theorem CtxUnfoldEquiv.refl {Name : Type u} {Label : Type v} {RecVar : Type w}
    [DecidableEq Name] [DecidableEq RecVar] (Γ : LinCtx Name Label RecVar) :
    CtxUnfoldEquiv Γ Γ := by
  intro x; cases Γ.lookup x <;> simp [TypeUnfoldEquiv.refl]

/-- Symmetry of `CtxUnfoldEquiv`. -/
@[symm] theorem CtxUnfoldEquiv.symm {Name : Type u} {Label : Type v} {RecVar : Type w}
    [DecidableEq Name] [DecidableEq RecVar] {Γ Γ' : LinCtx Name Label RecVar}
    (h : CtxUnfoldEquiv Γ Γ') : CtxUnfoldEquiv Γ' Γ := by
  intro x
  have hx := h x
  cases h1 : Γ.lookup x <;> cases h2 : Γ'.lookup x <;> simp_all only [TypeUnfoldEquiv.symm]

/-- Transitivity of `CtxUnfoldEquiv`. -/
@[trans] theorem CtxUnfoldEquiv.trans {Name : Type u} {Label : Type v} {RecVar : Type w}
    [DecidableEq Name] [DecidableEq RecVar] {Γ₁ Γ₂ Γ₃ : LinCtx Name Label RecVar}
    (h₁₂ : CtxUnfoldEquiv Γ₁ Γ₂) (h₂₃ : CtxUnfoldEquiv Γ₂ Γ₃) : CtxUnfoldEquiv Γ₁ Γ₃ := by
  intro x
  have ha := h₁₂ x
  have hb := h₂₃ x
  cases h1 : Γ₁.lookup x <;> cases h2 : Γ₂.lookup x <;> cases h3 : Γ₃.lookup x <;>
    simp_all only
  · exact ha.trans hb

/-- `CtxUnfoldEquiv` is an equivalence relation on `LinCtx`. -/
theorem CtxUnfoldEquiv.equivalence {Name : Type u} {Label : Type v} {RecVar : Type w}
    [DecidableEq Name] [DecidableEq RecVar] :
    Equivalence (CtxUnfoldEquiv (Name := Name) (Label := Label) (RecVar := RecVar)) where
  refl := CtxUnfoldEquiv.refl
  symm := CtxUnfoldEquiv.symm
  trans := CtxUnfoldEquiv.trans

private theorem CtxUnfoldEquiv.mem_iff {Name : Type u} {Label : Type v} {RecVar : Type w}
    [DecidableEq Name] [DecidableEq RecVar] {Γ Γ' : LinCtx Name Label RecVar}
    (h : CtxUnfoldEquiv Γ Γ') (x : Name) : x ∈ Γ ↔ x ∈ Γ' := by
  have hx := h x
  rw [Finmap.mem_iff, Finmap.mem_iff]
  cases h1 : Γ.lookup x <;> cases h2 : Γ'.lookup x <;> simp_all

/-- Inserting unfolding-equivalent types at any channel preserves `CtxUnfoldEquiv`. -/
theorem CtxUnfoldEquiv.insert {Name : Type u} {Label : Type v} {RecVar : Type w}
    [DecidableEq Name] [DecidableEq RecVar] {Γ Γ' : LinCtx Name Label RecVar}
    (h : CtxUnfoldEquiv Γ Γ') {x : Name} {A A' : PriorityType Label RecVar}
    (hA : TypeUnfoldEquiv A A') : CtxUnfoldEquiv (Γ.insert x A) (Γ'.insert x A') := by
  intro y
  rcases eq_or_ne y x with rfl | hyx
  · simp [hA]
  · simp only [Finmap.lookup_insert_of_ne _ hyx]; exact h y

/-- Disjoint union of unfolding-equivalent contexts preserves `CtxUnfoldEquiv`. -/
theorem CtxUnfoldEquiv.union {Name : Type u} {Label : Type v} {RecVar : Type w}
    [DecidableEq Name] [DecidableEq RecVar] {Γ Γ' Δ Δ' : LinCtx Name Label RecVar}
    (hΓ : CtxUnfoldEquiv Γ Γ') (_hdisj : Γ.Disjoint Δ) (_hdisj' : Γ'.Disjoint Δ')
    (hΔ : CtxUnfoldEquiv Δ Δ') : CtxUnfoldEquiv (Γ ∪ Δ) (Γ' ∪ Δ') := by
  intro y
  by_cases hyΓ : y ∈ Γ
  · have hyΓ' := (hΓ.mem_iff y).mp hyΓ
    rw [Finmap.lookup_union_left hyΓ, Finmap.lookup_union_left hyΓ']
    exact hΓ y
  · have hyΓ' : y ∉ Γ' := fun hc ↦ hyΓ ((hΓ.mem_iff y).mpr hc)
    rw [Finmap.lookup_union_right hyΓ, Finmap.lookup_union_right hyΓ']
    exact hΔ y

private theorem CtxUnfoldEquiv.of_insert_pair {Name : Type u} {Label : Type v} {RecVar : Type w}
    [DecidableEq Name] [DecidableEq RecVar] {Γ Γ' : LinCtx Name Label RecVar}
    {x y : Name} {A B A' B' : PriorityType Label RecVar}
    (hx : x ∉ Γ) (hy : y ∉ Γ) (hx' : x ∉ Γ') (hy' : y ∉ Γ')
    (h : CtxUnfoldEquiv ((Γ.insert x A).insert y B) ((Γ'.insert x A').insert y B')) :
    CtxUnfoldEquiv Γ Γ' := by
  intro k
  rcases eq_or_ne k x with rfl | hkx
  · rw [Finmap.lookup_eq_none.mpr hx, Finmap.lookup_eq_none.mpr hx']; trivial
  rcases eq_or_ne k y with rfl | hky
  · rw [Finmap.lookup_eq_none.mpr hy, Finmap.lookup_eq_none.mpr hy']; trivial
  have hk := h k
  rwa [Finmap.lookup_insert_of_ne _ hky, Finmap.lookup_insert_of_ne _ hkx,
    Finmap.lookup_insert_of_ne _ hky, Finmap.lookup_insert_of_ne _ hkx] at hk

private theorem CtxUnfoldEquiv.of_insert_val {Name : Type u} {Label : Type v} {RecVar : Type w}
    [DecidableEq Name] [DecidableEq RecVar] {Γ Γ' : LinCtx Name Label RecVar}
    (z : Name) {A A' : PriorityType Label RecVar}
    (h : CtxUnfoldEquiv (Γ.insert z A) (Γ'.insert z A')) : TypeUnfoldEquiv A A' := by
  have hz := h z
  simpa using hz

private theorem CtxUnfoldEquiv.destruct_pair {Name : Type u} {Label : Type v} {RecVar : Type w}
    [DecidableEq Name] [DecidableEq RecVar] {Γ Γ' : LinCtx Name Label RecVar}
    {x y z : Name} {A B A' B' : PriorityType Label RecVar}
    (hx : x ∉ Γ) (hy : y ∉ Γ) (hz : z ∉ Γ) (hx' : x ∉ Γ') (hy' : y ∉ Γ') (hz' : z ∉ Γ')
    (hyz : y ≠ z)
    (h : CtxUnfoldEquiv ((Γ.insert y A).insert z B) ((Γ'.insert y A').insert z B')) :
    CtxUnfoldEquiv Γ Γ' ∧ TypeUnfoldEquiv A A' ∧ TypeUnfoldEquiv B B' := by
  have _ := hx; have _ := hx'
  refine ⟨CtxUnfoldEquiv.of_insert_pair hy hz hy' hz' h, ?_, CtxUnfoldEquiv.of_insert_val z h⟩
  have hyk := h y
  simpa [Finmap.lookup_insert_of_ne _ hyz] using hyk

mutual
  /-- Asymmetric up-to-unfolding context relation `(P; Γ) ≺ Γ'`, relating a process-context pair
  to a linear context equal to `Γ` up to arbitrary folding and unfolding of recursive types
  consistent with the typing structure of `P`. -/
  inductive TypingUnfold {Name : Type u} {Label : Type v} {RecVar : Type w}
      [DecidableEq Name] [DecidableEq RecVar] :
      Proc Name Label RecVar → LinCtx Name Label RecVar → LinCtx Name Label RecVar → Prop
    | fold [Infinite Name] [Infinite RecVar] (X : RecVar) (zs : List Name) (hzs : zs.Nodup)
        (As' : List (PriorityType Label RecVar)) (hlen : zs.length = As'.length) (t : ℕ)
        {P : Proc Name Label RecVar} {Γ : LinCtx Name Label RecVar}
        (h : TypingUnfold (PaperLib.APCP.Proc.unfoldRec P X zs P) Γ
          (ctxOfZip zs (As'.map (PriorityType.unfold t X)))) :
        TypingUnfold (PaperLib.APCP.Proc.unfoldRec P X zs P) Γ (ctxOfZip zs (As'.map (.mu X)))
    | unfold [Infinite RecVar] (X : RecVar) (zs : List Name) (hzs : zs.Nodup)
        (As' : List (PriorityType Label RecVar)) (hlen : zs.length = As'.length) (t : ℕ)
        {P : Proc Name Label RecVar} {Γ : LinCtx Name Label RecVar}
        (h : TypingUnfold (.recDef X zs P) Γ (ctxOfZip zs (As'.map (.mu X)))) :
        TypingUnfold (.recDef X zs P) Γ (ctxOfZip zs (As'.map (PriorityType.unfold t X)))
    | empty : TypingUnfold .nil ∅ ∅
    | unit {P : Proc Name Label RecVar} {Γ Γ' : LinCtx Name Label RecVar}
        (x : Name) (hx : x ∉ Γ) (hx' : x ∉ Γ') (h : TypingUnfold P Γ Γ') :
        TypingUnfold P (Γ.insert x .unit) (Γ'.insert x .unit)
    | fwd (x y : Name) (hxy : x ≠ y) (A : PriorityType Label RecVar) :
        TypingUnfold (.fwd x y) (ctxOfZip [x, y] [A.dual, A]) (ctxOfZip [x, y] [A.dual, A])
    | mix {P Q : Proc Name Label RecVar} {Γ Δ Γ' Δ' : LinCtx Name Label RecVar}
        (hdisj : Γ.Disjoint Δ) (hdisj' : Γ'.Disjoint Δ')
        (hP : TypingUnfold P Γ Γ') (hQ : TypingUnfold Q Δ Δ') :
        TypingUnfold (.par P Q) (Γ ∪ Δ) (Γ' ∪ Δ')
    | cycle (fwdEn : Bool) (x y : Name) (hxy : x ≠ y)
        {Γ Γ' : LinCtx Name Label RecVar} {P : Proc Name Label RecVar}
        (hx : x ∉ Γ) (hy : y ∉ Γ) (hx' : x ∉ Γ') (hy' : y ∉ Γ')
        (A A' : PriorityType Label RecVar)
        (hP : TypingUnfold P ((Γ.insert x A).insert y A.dual)
          ((Γ'.insert x A').insert y A'.dual)) :
        TypingUnfold (.res fwdEn x y P) Γ Γ'
    | tensor (o : ℕ) (x y z : Name) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
        (A B : PriorityType Label RecVar) :
        TypingUnfold (.output x y z)
          (ctxOfZip [x, y, z] [.tensor o A B, A.dual, B.dual])
          (ctxOfZip [x, y, z] [.tensor o A B, A.dual, B.dual])
    | parr (o : ℕ) (x y z : Name) {Γ Γ' : LinCtx Name Label RecVar}
        {P : Proc Name Label RecVar}
        (hx : x ∉ Γ) (hy : y ∉ Γ) (hz : z ∉ Γ)
        (hx' : x ∉ Γ') (hy' : y ∉ Γ') (hz' : z ∉ Γ')
        (hyz : y ≠ z)
        (A B A' B' : PriorityType Label RecVar)
        (hP : TypingUnfold P ((Γ.insert y A).insert z B) ((Γ'.insert y A').insert z B')) :
        TypingUnfold (.input x y z P) (Γ.insert x (.parr o A B)) (Γ'.insert x (.parr o A' B'))
    | oplus (o : ℕ) (x z : Name) (hxz : x ≠ z) (j : Label) (Aⱼ : PriorityType Label RecVar)
        (bs : List (Label × PriorityType Label RecVar)) (hj : (j, Aⱼ) ∈ bs) :
        TypingUnfold (.select x z j)
          (ctxOfZip [x, z] [.select o bs, Aⱼ.dual])
          (ctxOfZip [x, z] [.select o bs, Aⱼ.dual])
    | branch (o : ℕ) (x z : Name) {Γ Γ' : LinCtx Name Label RecVar}
        (hx : x ∉ Γ) (hz : z ∉ Γ) (hx' : x ∉ Γ') (hz' : z ∉ Γ')
        (bsT bsT' : List (Label × PriorityType Label RecVar))
        (bsP : List (Label × Proc Name Label RecVar))
        (hbs : TypingUnfoldBranches Γ Γ' z bsT bsT' bsP) :
        TypingUnfold (.branch x z bsP) (Γ.insert x (.branch o bsT)) (Γ'.insert x (.branch o bsT'))
    | recDef [Infinite RecVar] (X : RecVar) (zs : List Name) (hzs : zs.Nodup)
        (As As' : List (PriorityType Label RecVar))
        (hlen : zs.length = As.length) (hlen' : zs.length = As'.length)
        (t : ℕ) (ht : topPriorityList As < t) {P : Proc Name Label RecVar}
        (hP : TypingUnfold P (ctxOfZip zs (As.map (PriorityType.unfold t X)))
          (ctxOfZip zs (As'.map (PriorityType.unfold t X)))) :
        TypingUnfold (.recDef X zs P)
          (ctxOfZip zs (As.map (.mu X))) (ctxOfZip zs (As'.map (.mu X)))
    | recCall (X : RecVar) (As : List (PriorityType Label RecVar))
        (zs : List Name) (hzs : zs.Nodup) (hlen : zs.length = As.length) (t : ℕ) :
        TypingUnfold (.recCall X zs)
          (ctxOfZip zs (As.map (fun A ↦ .mu X (A.lift t))))
          (ctxOfZip zs (As.map (fun A ↦ .mu X (A.lift t))))
    | unfoldRight {P : Proc Name Label RecVar} {Γ Γ₁ Γ₂ : LinCtx Name Label RecVar}
        (h : TypingUnfold P Γ Γ₁) (hc : CtxUnfoldEquiv Γ₁ Γ₂) :
        TypingUnfold P Γ Γ₂

  /-- Pointwise up-to-unfolding branch relation across matching label-type and label-process
  lists. -/
  inductive TypingUnfoldBranches {Name : Type u} {Label : Type v} {RecVar : Type w}
      [DecidableEq Name] [DecidableEq RecVar] :
      LinCtx Name Label RecVar → LinCtx Name Label RecVar → Name →
      List (Label × PriorityType Label RecVar) →
      List (Label × PriorityType Label RecVar) →
      List (Label × Proc Name Label RecVar) → Prop
    | nil {Γ Γ' : LinCtx Name Label RecVar} {z : Name}
        (hΓ : CtxUnfoldEquiv Γ Γ') :
        TypingUnfoldBranches Γ Γ' z [] [] []
    | cons {Γ Γ' : LinCtx Name Label RecVar} {z : Name}
        {ℓ : Label} {A A' : PriorityType Label RecVar} {P : Proc Name Label RecVar}
        {bsT bsT' : List (Label × PriorityType Label RecVar)}
        {bsP : List (Label × Proc Name Label RecVar)} :
        TypingUnfold P (Γ.insert z A) (Γ'.insert z A') →
        TypingUnfoldBranches Γ Γ' z bsT bsT' bsP →
        TypingUnfoldBranches Γ Γ' z ((ℓ, A) :: bsT) ((ℓ, A') :: bsT') ((ℓ, P) :: bsP)
end

/-- Symmetric up-to-unfolding equivalence `(P; Γ) ≺≻ (Q; Γ')`. -/
def TypingUnfoldEquiv {Name : Type u} {Label : Type v} {RecVar : Type w}
    [DecidableEq Name] [DecidableEq RecVar]
    (P : Proc Name Label RecVar) (Γ : LinCtx Name Label RecVar)
    (Q : Proc Name Label RecVar) (Γ' : LinCtx Name Label RecVar) : Prop :=
  TypingUnfold P Γ Γ' ∧ TypingUnfold Q Γ' Γ

section ContextLemmas

variable {Name : Type u} {Label : Type v} {RecVar : Type w} [DecidableEq Name]

/-- The minimum context priority `prEnv Γ` is bounded above by the head priority of every entry
present in `Γ`. -/
theorem prEnv_le_of_lookup {Γ : LinCtx Name Label RecVar} {x : Name}
    {A : PriorityType Label RecVar} (hx : Γ.lookup x = some A) :
    prEnv Γ ≤ A.pr := by
  rw [prEnv_def]
  have hmem : x ∈ Γ.keys := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hx)
  exact (Finset.inf_le hmem).trans_eq (by simp [hx])

end ContextLemmas

section Properties

variable {Name : Type u} {Label : Type v} {RecVar : Type w}
  [DecidableEq Name] [DecidableEq RecVar]

/-- Definitional unfolding of `APCP.TypingUnfoldEquiv`. -/
theorem TypingUnfoldEquiv_def (P : Proc Name Label RecVar) (Γ : LinCtx Name Label RecVar)
    (Q : Proc Name Label RecVar) (Γ' : LinCtx Name Label RecVar) :
    TypingUnfoldEquiv P Γ Q Γ' = (TypingUnfold P Γ Γ' ∧ TypingUnfold Q Γ' Γ) := by
  rw [TypingUnfoldEquiv]

/-- Characterization of `APCP.TypingUnfoldEquiv` as a mutual pair of `TypingUnfold`
judgments. -/
@[simp] theorem TypingUnfoldEquiv_iff (P : Proc Name Label RecVar)
    (Γ : LinCtx Name Label RecVar) (Q : Proc Name Label RecVar)
    (Γ' : LinCtx Name Label RecVar) :
    TypingUnfoldEquiv P Γ Q Γ' ↔ TypingUnfold P Γ Γ' ∧ TypingUnfold Q Γ' Γ := by
  rw [TypingUnfoldEquiv_def]

/-- Symmetry of `TypingUnfoldEquiv`. -/
@[symm] theorem TypingUnfoldEquiv.symm {P Q : Proc Name Label RecVar}
    {Γ Γ' : LinCtx Name Label RecVar} (h : TypingUnfoldEquiv P Γ Q Γ') :
    TypingUnfoldEquiv Q Γ' P Γ :=
  ⟨h.2, h.1⟩

/-- Equivalence between `HasTypeGenBranches` and `List.Forall₂`. -/
theorem hasTypeGenBranches_iff_forall₂ {checkPrio : Bool} {Ω : RecCtx Label RecVar}
    {Γ : LinCtx Name Label RecVar} {z : Name}
    {bsT : List (Label × PriorityType Label RecVar)}
    {bsP : List (Label × Proc Name Label RecVar)} :
    HasTypeGenBranches checkPrio Ω Γ z bsT bsP ↔
      List.Forall₂
        (fun t p ↦ t.1 = p.1 ∧ HasTypeGen checkPrio Ω (Γ.insert z t.2) p.2) bsT bsP := by
  constructor
  · intro h
    refine HasTypeGenBranches.rec (motive_1 := fun _ _ _ _ ↦ True)
      (motive_2 := fun Ω Γ z bsT bsP _ ↦ List.Forall₂
        (fun t p ↦ t.1 = p.1 ∧ HasTypeGen checkPrio Ω (Γ.insert z t.2) p.2) bsT bsP)
      (by intros; trivial) (by intros; trivial) (by intros; trivial)
      (by intros; trivial) (by intros; trivial) (by intros; trivial)
      (by intros; trivial) (by intros; trivial) (by intros; trivial)
      (by intros; trivial) (by intros; trivial)
      ?_ ?_ h
    · intro _ _ _; exact .nil
    · intro _ _ _ _ _ _ _ _ hP _ _ ih; exact .cons ⟨rfl, hP⟩ ih
  · intro h
    induction h with
    | nil => exact .nil
    | @cons t p ts ps htp _ ih =>
      rcases t with ⟨ℓt, A⟩
      rcases p with ⟨ℓp, P⟩
      rcases htp with ⟨rfl, hP⟩
      exact .cons hP ih

/-- Derived `branch` typing rule taking a `List.Forall₂` premise directly. -/
theorem HasTypeGen.branch_of_forall₂ {checkPrio : Bool} {Ω : RecCtx Label RecVar}
    (o : ℕ) (x z : Name) {Γ : LinCtx Name Label RecVar}
    (hx : x ∉ Γ) (hz : z ∉ Γ)
    (bsT : List (Label × PriorityType Label RecVar))
    (bsP : List (Label × Proc Name Label RecVar))
    (hprio : checkPrio = true → (o : ℕ∞) < prEnv Γ)
    (hbs : List.Forall₂
      (fun t p ↦ t.1 = p.1 ∧ HasTypeGen checkPrio Ω (Γ.insert z t.2) p.2) bsT bsP) :
    HasTypeGen checkPrio Ω (Γ.insert x (.branch o bsT)) (.branch x z bsP) :=
  .branch o x z hx hz bsT bsP hprio (hasTypeGenBranches_iff_forall₂.mpr hbs)

/-- Single-motive induction principle for `HasTypeGen`, providing `List.Forall₂` induction
hypotheses for `branch`. -/
@[induction_eliminator]
theorem HasTypeGen.ind {checkPrio : Bool}
    {motive : ∀ (Ω : RecCtx Label RecVar) (Γ : LinCtx Name Label RecVar)
      (P : Proc Name Label RecVar), HasTypeGen checkPrio Ω Γ P → Prop}
    (empty : ∀ {Ω : RecCtx Label RecVar}, motive Ω ∅ .nil .empty)
    (unit : ∀ {Ω : RecCtx Label RecVar} {Γ : LinCtx Name Label RecVar}
      {P : Proc Name Label RecVar} (x : Name) (hx : x ∉ Γ)
      (h : HasTypeGen checkPrio Ω Γ P),
      motive Ω Γ P h → motive Ω (Γ.insert x .unit) P (.unit x hx h))
    (fwd : ∀ {Ω : RecCtx Label RecVar} (x y : Name) (hxy : x ≠ y)
      (A : PriorityType Label RecVar),
      motive Ω (ctxOfZip [x, y] [A.dual, A]) (.fwd x y) (.fwd x y hxy A))
    (mix : ∀ {Ω : RecCtx Label RecVar} {Γ Δ : LinCtx Name Label RecVar}
      {P Q : Proc Name Label RecVar} (hdisj : Γ.Disjoint Δ)
      (hP : HasTypeGen checkPrio Ω Γ P) (hQ : HasTypeGen checkPrio Ω Δ Q),
      motive Ω Γ P hP → motive Ω Δ Q hQ →
      motive Ω (Γ ∪ Δ) (.par P Q) (.mix hdisj hP hQ))
    (cycle : ∀ {Ω : RecCtx Label RecVar} (fwdEn : Bool) (x y : Name) (hxy : x ≠ y)
      {Γ : LinCtx Name Label RecVar} {P : Proc Name Label RecVar}
      (hx : x ∉ Γ) (hy : y ∉ Γ) (A : PriorityType Label RecVar)
      (hP : HasTypeGen checkPrio Ω ((Γ.insert x A).insert y A.dual) P),
      motive Ω ((Γ.insert x A).insert y A.dual) P hP →
      motive Ω Γ (.res fwdEn x y P) (.cycle fwdEn x y hxy hx hy A hP))
    (tensor : ∀ {Ω : RecCtx Label RecVar} (o : ℕ) (x y z : Name)
      (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (A B : PriorityType Label RecVar),
      motive Ω (ctxOfZip [x, y, z] [.tensor o A B, A.dual, B.dual]) (.output x y z)
        (.tensor o x y z hxy hxz hyz A B))
    (parr : ∀ {Ω : RecCtx Label RecVar} (o : ℕ) (x y z : Name)
      {Γ : LinCtx Name Label RecVar} {P : Proc Name Label RecVar}
      (hx : x ∉ Γ) (hy : y ∉ Γ) (hz : z ∉ Γ) (hyz : y ≠ z)
      (A B : PriorityType Label RecVar) (hprio : checkPrio = true → (o : ℕ∞) < prEnv Γ)
      (hP : HasTypeGen checkPrio Ω ((Γ.insert y A).insert z B) P),
      motive Ω ((Γ.insert y A).insert z B) P hP →
      motive Ω (Γ.insert x (.parr o A B)) (.input x y z P)
        (.parr o x y z hx hy hz hyz A B hprio hP))
    (oplus : ∀ {Ω : RecCtx Label RecVar} (o : ℕ) (x z : Name) (hxz : x ≠ z)
      (j : Label) (Aⱼ : PriorityType Label RecVar)
      (bs : List (Label × PriorityType Label RecVar)) (hj : (j, Aⱼ) ∈ bs),
      motive Ω (ctxOfZip [x, z] [.select o bs, Aⱼ.dual]) (.select x z j)
        (.oplus o x z hxz j Aⱼ bs hj))
    (branch : ∀ {Ω : RecCtx Label RecVar} (o : ℕ) (x z : Name)
      {Γ : LinCtx Name Label RecVar} (hx : x ∉ Γ) (hz : z ∉ Γ)
      (bsT : List (Label × PriorityType Label RecVar))
      (bsP : List (Label × Proc Name Label RecVar))
      (hprio : checkPrio = true → (o : ℕ∞) < prEnv Γ)
      (hbs : HasTypeGenBranches checkPrio Ω Γ z bsT bsP),
      List.Forall₂
        (fun t p ↦ t.1 = p.1 ∧ ∃ hp : HasTypeGen checkPrio Ω (Γ.insert z t.2) p.2,
          motive Ω (Γ.insert z t.2) p.2 hp)
        bsT bsP →
      motive Ω (Γ.insert x (.branch o bsT)) (.branch x z bsP)
        (.branch o x z hx hz bsT bsP hprio hbs))
    (recDef : ∀ [Infinite RecVar] {Ω : RecCtx Label RecVar} (X : RecVar) (hX : X ∉ Ω)
      (zs : List Name) (hzs : zs.Nodup) (As : List (PriorityType Label RecVar))
      (hlen : zs.length = As.length) (t : ℕ) (ht : topPriorityList As < t)
      {P : Proc Name Label RecVar}
      (hP : HasTypeGen checkPrio (Ω.insert X As)
        (ctxOfZip zs (As.map (PriorityType.unfold t X))) P),
      motive (Ω.insert X As) (ctxOfZip zs (As.map (PriorityType.unfold t X))) P hP →
      motive Ω (ctxOfZip zs (As.map (.mu X))) (.recDef X zs P)
        (.recDef X hX zs hzs As hlen t ht hP))
    (recCall : ∀ {Ω : RecCtx Label RecVar} (X : RecVar)
      (As : List (PriorityType Label RecVar)) (hX : Ω.lookup X = some As)
      (zs : List Name) (hzs : zs.Nodup) (hlen : zs.length = As.length) (t : ℕ),
      motive Ω (ctxOfZip zs (As.map (fun A ↦ .mu X (A.lift t)))) (.recCall X zs)
        (.recCall X As hX zs hzs hlen t))
    {Ω : RecCtx Label RecVar} {Γ : LinCtx Name Label RecVar} {P : Proc Name Label RecVar}
    (h : HasTypeGen checkPrio Ω Γ P) : motive Ω Γ P h := by
  refine HasTypeGen.rec (motive_1 := motive)
    (motive_2 := fun Ω Γ z bsT bsP _ ↦ List.Forall₂
      (fun t p ↦ t.1 = p.1 ∧ ∃ hp : HasTypeGen checkPrio Ω (Γ.insert z t.2) p.2,
        motive Ω (Γ.insert z t.2) p.2 hp)
      bsT bsP)
    empty unit fwd mix cycle tensor parr oplus branch recDef recCall ?_ ?_ h
  · intro _ _ _; exact .nil
  · intro _ _ _ _ _ _ _ _ hP _ ihP ihB; exact .cons ⟨rfl, hP, ihP⟩ ihB

/-- Weakening priority checks (`c₂ ≤ c₁`) preserves typing derivations. -/
theorem hasTypeGen_mono_checkPrio {c₁ c₂ : Bool} (hc : c₂ ≤ c₁)
    {Ω : RecCtx Label RecVar} {Γ : LinCtx Name Label RecVar} {P : Proc Name Label RecVar}
    (h : HasTypeGen c₁ Ω Γ P) : HasTypeGen c₂ Ω Γ P := by
  refine HasTypeGen.rec
    (motive_1 := fun Ω Γ P _ ↦ HasTypeGen c₂ Ω Γ P)
    (motive_2 := fun Ω Γ z bsT bsP _ ↦ HasTypeGenBranches c₂ Ω Γ z bsT bsP)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · exact .empty
  · intro _ _ _ x hx _ ih; exact .unit x hx ih
  · intro _ x y hxy A; exact .fwd x y hxy A
  · intro _ _ _ _ _ hdisj _ _ ihP ihQ; exact .mix hdisj ihP ihQ
  · intro _ fwdEn x y hxy _ _ hx hy A _ ih; exact .cycle fwdEn x y hxy hx hy A ih
  · intro _ o x y z hxy hxz hyz A B; exact .tensor o x y z hxy hxz hyz A B
  · intro _ o x y z _ _ hx hy hz hyz A B hprio _ ih
    refine .parr o x y z hx hy hz hyz A B (fun h2 ↦ hprio ?_) ih
    subst h2; cases c₁ <;> [exact absurd hc (by decide); rfl]
  · intro _ o x z hxz j Aⱼ bs hj; exact .oplus o x z hxz j Aⱼ bs hj
  · intro _ o x z _ hx hz bsT bsP hprio _ ih
    refine .branch o x z hx hz bsT bsP (fun h2 ↦ hprio ?_) ih
    subst h2; cases c₁ <;> [exact absurd hc (by decide); rfl]
  · intro _ _ X hX zs hzs As hlen t ht _ _ ih; exact .recDef X hX zs hzs As hlen t ht ih
  · intro _ X As hX zs hzs hlen t; exact .recCall X As hX zs hzs hlen t
  · intro _ _ _; exact .nil
  · intro _ _ _ _ _ _ _ _ _ _ ihP ihB; exact .cons ihP ihB

/-- Every priority-checked typing derivation yields a priority-erased derivation. -/
theorem hasType_to_hasUnprioType {Ω : RecCtx Label RecVar}
    {Γ : LinCtx Name Label RecVar} {P : Proc Name Label RecVar}
    (h : HasType Ω Γ P) : HasUnprioType Ω Γ P :=
  hasTypeGen_mono_checkPrio (by decide) h

omit [DecidableEq RecVar] in
private theorem lookup_ctxOfZip_map_mem {zs : List Name} (hzs : zs.Nodup)
    {As : List (PriorityType Label RecVar)} (hlen : zs.length = As.length)
    (f : PriorityType Label RecVar → PriorityType Label RecVar)
    {i : ℕ} (hi : i < zs.length) :
    (ctxOfZip zs (As.map f)).lookup zs[i] = some (f (As[i]'(hlen ▸ hi))) := by
  induction zs generalizing As i with
  | nil => simp at hi
  | cons z zs ih =>
    cases As with
    | nil => simp at hlen
    | cons A As =>
      simp only [List.nodup_cons] at hzs
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      cases i with
      | zero => simp [ctxOfZip_cons]
      | succ j =>
        have hj : j < zs.length := by simpa using hi
        have hne : zs[j] ≠ z := fun heq ↦ hzs.1 (heq ▸ List.getElem_mem hj)
        simp only [List.getElem_cons_succ, List.map_cons, ctxOfZip_cons,
          Finmap.lookup_insert_of_ne _ hne]
        exact ih hzs.2 hlen hj

private theorem lookup_ctxOfZip_unfold_pair [Infinite RecVar] {zs : List Name} (hzs : zs.Nodup)
    {As As' : List (PriorityType Label RecVar)} (hlen : zs.length = As.length)
    (hlen' : zs.length = As'.length) (t : ℕ) (X : RecVar)
    (h : CtxUnfoldEquiv (ctxOfZip zs (As.map (PriorityType.unfold t X)))
      (ctxOfZip zs (As'.map (PriorityType.unfold t X)))) :
    CtxUnfoldEquiv (ctxOfZip zs (As.map (.mu X))) (ctxOfZip zs (As'.map (.mu X))) := by
  intro x
  by_cases hx : x ∈ zs
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have h1 := lookup_ctxOfZip_map_mem hzs hlen (PriorityType.unfold t X) hi
    have h2 := lookup_ctxOfZip_map_mem hzs hlen' (PriorityType.unfold t X) hi
    have h3 := lookup_ctxOfZip_map_mem hzs hlen (.mu X) hi
    have h4 := lookup_ctxOfZip_map_mem hzs hlen' (.mu X) hi
    have hu := h zs[i]
    rw [h1, h2] at hu
    rw [h3, h4]
    exact (TypeUnfoldEquiv.unfold t X _).trans (hu.trans (.symm (TypeUnfoldEquiv.unfold t X _)))
  · rw [Finmap.lookup_eq_none.mpr (notMem_ctxOfZip_of_notMem hx _),
      Finmap.lookup_eq_none.mpr (notMem_ctxOfZip_of_notMem hx _)]
    trivial

private theorem lookup_ctxOfZip_unfold_fold [Infinite RecVar] {zs : List Name} (hzs : zs.Nodup)
    {As : List (PriorityType Label RecVar)} (hlen : zs.length = As.length)
    (t : ℕ) (X : RecVar) :
    CtxUnfoldEquiv (ctxOfZip zs (As.map (.mu X)))
      (ctxOfZip zs (As.map (PriorityType.unfold t X))) := by
  intro x
  by_cases hx : x ∈ zs
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [lookup_ctxOfZip_map_mem hzs hlen (.mu X) hi,
      lookup_ctxOfZip_map_mem hzs hlen (PriorityType.unfold t X) hi]
    exact TypeUnfoldEquiv.unfold t X _
  · rw [Finmap.lookup_eq_none.mpr (notMem_ctxOfZip_of_notMem hx _),
      Finmap.lookup_eq_none.mpr (notMem_ctxOfZip_of_notMem hx _)]
    trivial

private theorem typingUnfold_to_ctxUnfoldEquiv_aux :
    (∀ {P : Proc Name Label RecVar} {Γ Γ' : LinCtx Name Label RecVar},
      TypingUnfold P Γ Γ' → CtxUnfoldEquiv Γ Γ') ∧
    (∀ {Γ Γ' : LinCtx Name Label RecVar} {z : Name}
      {bsT bsT' : List (Label × PriorityType Label RecVar)}
      {bsP : List (Label × Proc Name Label RecVar)},
      TypingUnfoldBranches Γ Γ' z bsT bsT' bsP →
      CtxUnfoldEquiv Γ Γ' ∧ TypeUnfoldEquivBranches bsT bsT') := by
  refine ⟨?_, ?_⟩
  · intro P Γ Γ' h
    refine TypingUnfold.rec
      (motive_1 := fun _ Γ Γ' _ ↦ CtxUnfoldEquiv Γ Γ')
      (motive_2 := fun Γ Γ' _ bsT bsT' _ _ ↦
        CtxUnfoldEquiv Γ Γ' ∧ TypeUnfoldEquivBranches bsT bsT')
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
    · intro _ _ X zs hzs As' hlen t _ _ _ ih
      exact ih.trans (lookup_ctxOfZip_unfold_fold hzs hlen t X).symm
    · intro _ X zs hzs As' hlen t _ _ _ ih
      exact ih.trans (lookup_ctxOfZip_unfold_fold hzs hlen t X)
    · exact CtxUnfoldEquiv.refl _
    · intro _ _ _ x hx hx' _ ih; exact ih.insert (.refl .unit)
    · intro x y hxy A; exact CtxUnfoldEquiv.refl _
    · intro _ _ _ _ _ _ hdisj hdisj' _ _ ihP ihQ; exact ihP.union hdisj hdisj' ihQ
    · intro _ x y _ _ _ _ hx hy hx' hy' A A' _ ih
      exact CtxUnfoldEquiv.of_insert_pair hx hy hx' hy' ih
    · intro _ x y z _ _ _ A B; exact CtxUnfoldEquiv.refl _
    · intro _ x y z _ _ _ hx hy hz hx' hy' hz' hyz A B A' B' _ ih
      obtain ⟨hΓ, hA, hB⟩ := CtxUnfoldEquiv.destruct_pair hx hy hz hx' hy' hz' hyz ih
      exact hΓ.insert (.parr _ hA hB)
    · intro _ x z _ j Aⱼ bs hj; exact CtxUnfoldEquiv.refl _
    · intro _ x z _ _ hx hz hx' hz' bsT bsT' bsP _ ih
      exact ih.1.insert (.branch _ ih.2)
    · intro _ X zs hzs As As' hlen hlen' t _ _ _ ih
      exact lookup_ctxOfZip_unfold_pair hzs hlen hlen' t X ih
    · intro X As zs _ _ _; exact CtxUnfoldEquiv.refl _
    · intro _ _ _ _ _ hc ih; exact ih.trans hc
    · intro _ _ _ hΓ; exact ⟨hΓ, .nil⟩
    · intro Γ Γ' z ℓ A A' P bsT bsT' bsP hP hbs ihP ihB
      exact ⟨ihB.1, .cons (CtxUnfoldEquiv.of_insert_val z ihP) ihB.2⟩
  · intro Γ Γ' z bsT bsT' bsP h
    refine TypingUnfoldBranches.rec
      (motive_1 := fun _ Γ Γ' _ ↦ CtxUnfoldEquiv Γ Γ')
      (motive_2 := fun Γ Γ' _ bsT bsT' _ _ ↦
        CtxUnfoldEquiv Γ Γ' ∧ TypeUnfoldEquivBranches bsT bsT')
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
    · intro _ _ X zs hzs As' hlen t _ _ _ ih
      exact ih.trans (lookup_ctxOfZip_unfold_fold hzs hlen t X).symm
    · intro _ X zs hzs As' hlen t _ _ _ ih
      exact ih.trans (lookup_ctxOfZip_unfold_fold hzs hlen t X)
    · exact CtxUnfoldEquiv.refl _
    · intro _ _ _ x hx hx' _ ih; exact ih.insert (.refl .unit)
    · intro x y hxy A; exact CtxUnfoldEquiv.refl _
    · intro _ _ _ _ _ _ hdisj hdisj' _ _ ihP ihQ; exact ihP.union hdisj hdisj' ihQ
    · intro _ x y _ _ _ _ hx hy hx' hy' A A' _ ih
      exact CtxUnfoldEquiv.of_insert_pair hx hy hx' hy' ih
    · intro _ x y z _ _ _ A B; exact CtxUnfoldEquiv.refl _
    · intro _ x y z _ _ _ hx hy hz hx' hy' hz' hyz A B A' B' _ ih
      obtain ⟨hΓ, hA, hB⟩ := CtxUnfoldEquiv.destruct_pair hx hy hz hx' hy' hz' hyz ih
      exact hΓ.insert (.parr _ hA hB)
    · intro _ x z _ j Aⱼ bs hj; exact CtxUnfoldEquiv.refl _
    · intro _ x z _ _ hx hz hx' hz' bsT bsT' bsP _ ih
      exact ih.1.insert (.branch _ ih.2)
    · intro _ X zs hzs As As' hlen hlen' t _ _ _ ih
      exact lookup_ctxOfZip_unfold_pair hzs hlen hlen' t X ih
    · intro X As zs _ _ _; exact CtxUnfoldEquiv.refl _
    · intro _ _ _ _ _ hc ih; exact ih.trans hc
    · intro _ _ _ hΓ; exact ⟨hΓ, .nil⟩
    · intro Γ Γ' z ℓ A A' P bsT bsT' bsP hP hbs ihP ihB
      exact ⟨ihB.1, .cons (CtxUnfoldEquiv.of_insert_val z ihP) ihB.2⟩

/-- Every `TypingUnfold` judgment guarantees pointwise `TypeUnfoldEquiv` between `Γ` and `Γ'`. -/
theorem TypingUnfold.to_ctxUnfoldEquiv {P : Proc Name Label RecVar}
    {Γ Γ' : LinCtx Name Label RecVar} (h : TypingUnfold P Γ Γ') : CtxUnfoldEquiv Γ Γ' :=
  typingUnfold_to_ctxUnfoldEquiv_aux.1 h

/-- Every `TypingUnfoldEquiv` relation guarantees pointwise `TypeUnfoldEquiv` between `Γ` and
`Γ'`. -/
theorem TypingUnfoldEquiv.to_ctxUnfoldEquiv {P Q : Proc Name Label RecVar}
    {Γ Γ' : LinCtx Name Label RecVar} (h : TypingUnfoldEquiv P Γ Q Γ') : CtxUnfoldEquiv Γ Γ' :=
  h.1.to_ctxUnfoldEquiv

/-- Every typed process is reflexive with respect to `TypingUnfold`. -/
theorem TypingUnfold.refl_of_hasTypeGen {checkPrio : Bool} {Ω : RecCtx Label RecVar}
    {Γ : LinCtx Name Label RecVar} {P : Proc Name Label RecVar}
    (h : HasTypeGen checkPrio Ω Γ P) : TypingUnfold P Γ Γ := by
  refine HasTypeGen.rec
    (motive_1 := fun _ Γ P _ ↦ TypingUnfold P Γ Γ)
    (motive_2 := fun _ Γ z bsT bsP _ ↦ TypingUnfoldBranches Γ Γ z bsT bsT bsP)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · exact .empty
  · intro _ _ _ x hx _ ih; exact .unit x hx hx ih
  · intro _ x y hxy A; exact .fwd x y hxy A
  · intro _ _ _ _ _ hdisj _ _ ihP ihQ; exact .mix hdisj hdisj ihP ihQ
  · intro _ fwdEn x y hxy _ _ hx hy A _ ih; exact .cycle fwdEn x y hxy hx hy hx hy A A ih
  · intro _ o x y z hxy hxz hyz A B; exact .tensor o x y z hxy hxz hyz A B
  · intro _ o x y z _ _ hx hy hz hyz A B _ _ ih
    exact .parr o x y z hx hy hz hx hy hz hyz A B A B ih
  · intro _ o x z hxz j Aⱼ bs hj; exact .oplus o x z hxz j Aⱼ bs hj
  · intro _ o x z _ hx hz bsT bsP _ _ ih
    exact .branch o x z hx hz hx hz bsT bsT bsP ih
  · intro _ _ X _ zs hzs As hlen t ht _ _ ih; exact .recDef X zs hzs As As hlen hlen t ht ih
  · intro _ X As _ zs hzs hlen t; exact .recCall X As zs hzs hlen t
  · intro _ Γ _; exact .nil (CtxUnfoldEquiv.refl Γ)
  · intro _ _ _ _ _ _ _ _ _ _ ihP ihB; exact .cons ihP ihB

/-- Every priority-checked typed process is reflexive with respect to `TypingUnfold`. -/
theorem TypingUnfold.refl_of_hasType {Ω : RecCtx Label RecVar}
    {Γ : LinCtx Name Label RecVar} {P : Proc Name Label RecVar}
    (h : HasType Ω Γ P) : TypingUnfold P Γ Γ :=
  TypingUnfold.refl_of_hasTypeGen h

/-- Every priority-erased typed process is reflexive with respect to `TypingUnfold`. -/
theorem TypingUnfold.refl_of_hasUnprioType {Ω : RecCtx Label RecVar}
    {Γ : LinCtx Name Label RecVar} {P : Proc Name Label RecVar}
    (h : HasUnprioType Ω Γ P) : TypingUnfold P Γ Γ :=
  TypingUnfold.refl_of_hasTypeGen h

/-- A typed process `(P; Γ)` unfolds to any context `Γ'` satisfying `CtxUnfoldEquiv Γ Γ'`. -/
theorem TypingUnfold.of_hasTypeGen_ctxUnfoldEquiv {checkPrio : Bool} {Ω : RecCtx Label RecVar}
    {Γ Γ' : LinCtx Name Label RecVar} {P : Proc Name Label RecVar}
    (h : HasTypeGen checkPrio Ω Γ P) (hc : CtxUnfoldEquiv Γ Γ') : TypingUnfold P Γ Γ' :=
  .unfoldRight (.refl_of_hasTypeGen h) hc

/-- Every typed process is reflexive with respect to `TypingUnfoldEquiv`. -/
theorem TypingUnfoldEquiv.refl_of_hasTypeGen {checkPrio : Bool} {Ω : RecCtx Label RecVar}
    {Γ : LinCtx Name Label RecVar} {P : Proc Name Label RecVar}
    (h : HasTypeGen checkPrio Ω Γ P) : TypingUnfoldEquiv P Γ P Γ :=
  ⟨TypingUnfold.refl_of_hasTypeGen h, TypingUnfold.refl_of_hasTypeGen h⟩

/-- Two typed processes with pointwise unfolding-equivalent contexts are related by
`TypingUnfoldEquiv`. -/
theorem TypingUnfoldEquiv.of_ctxUnfoldEquiv {c₁ c₂ : Bool}
    {Ω₁ Ω₂ : RecCtx Label RecVar} {Γ Γ' : LinCtx Name Label RecVar}
    {P Q : Proc Name Label RecVar}
    (hP : HasTypeGen c₁ Ω₁ Γ P) (hQ : HasTypeGen c₂ Ω₂ Γ' Q) (hc : CtxUnfoldEquiv Γ Γ') :
    TypingUnfoldEquiv P Γ Q Γ' :=
  ⟨.of_hasTypeGen_ctxUnfoldEquiv hP hc, .of_hasTypeGen_ctxUnfoldEquiv hQ hc.symm⟩

/-- Transitivity of symmetric up-to-unfolding context equivalence `TypingUnfoldEquiv`. -/
@[trans] theorem TypingUnfoldEquiv.trans {P M Q : Proc Name Label RecVar}
    {Γ Γ₁ Γ' : LinCtx Name Label RecVar}
    (h₁ : TypingUnfoldEquiv P Γ M Γ₁) (h₂ : TypingUnfoldEquiv M Γ₁ Q Γ') :
    TypingUnfoldEquiv P Γ Q Γ' :=
  ⟨.unfoldRight h₁.1 h₂.to_ctxUnfoldEquiv, .unfoldRight h₂.2 h₁.to_ctxUnfoldEquiv.symm⟩

end Properties

section Witnesses

/-- Non-vacuity witness: there exists a nontrivial closed process (`P ≠ .nil` and
`P.hasActionOrFwd = true`) typable under empty contexts in `HasType`. -/
theorem exists_hasType_nontrivial :
    ∃ P : Proc ℕ Unit ℕ,
      HasType (∅ : RecCtx Unit ℕ) (∅ : LinCtx ℕ Unit ℕ) P ∧
        P ≠ .nil ∧ P.hasActionOrFwd = true := by
  let P : Proc ℕ Unit ℕ :=
    .res false 0 3
      (.par (.branch 0 1 [((), .nil)])
        (.res false 4 5 (.par (.select 3 4 ()) .nil)))
  refine ⟨P, ?_, (fun h ↦ by simp [P] at h), by simp [P]⟩
  have hbr : HasType (∅ : RecCtx Unit ℕ)
      ((∅ : LinCtx ℕ Unit ℕ).insert 0 (.branch 0 [((), .unit)]))
      (.branch 0 1 [((), .nil)]) := by
    refine .branch 0 0 1 Finmap.notMem_empty Finmap.notMem_empty
      [((), .unit)] [((), .nil)] (fun _ ↦ by simp) ?_
    exact .cons (.unit 1 Finmap.notMem_empty .empty) .nil
  have hsel : HasType (∅ : RecCtx Unit ℕ)
      (ctxOfZip [3, 4] [.select 0 [((), .unit)], (.unit : PriorityType Unit ℕ).dual])
      (.select 3 4 ()) :=
    .oplus 0 3 4 (by decide) () .unit [((), .unit)] (by simp)
  have hnil5 : HasType (∅ : RecCtx Unit ℕ) ((∅ : LinCtx ℕ Unit ℕ).insert 5 .unit) .nil :=
    .unit 5 Finmap.notMem_empty .empty
  have hdisj45 :
      (ctxOfZip [3, 4] [.select 0 [((), .unit)], (.unit : PriorityType Unit ℕ).dual]).Disjoint
        ((∅ : LinCtx ℕ Unit ℕ).insert 5 .unit) := by
    intro k hk1 hk2
    simp only [ctxOfZip_cons, ctxOfZip_nil_left, Finmap.mem_insert,
      Finmap.notMem_empty, or_false] at hk1 hk2
    omega
  have hres45 : HasType (∅ : RecCtx Unit ℕ)
      ((∅ : LinCtx ℕ Unit ℕ).insert 3 (.select 0 [((), .unit)]))
      (.res false 4 5 (.par (.select 3 4 ()) .nil)) := by
    refine .cycle false 4 5 (by decide)
      (by simp [Finmap.mem_insert, Finmap.notMem_empty])
      (by simp [Finmap.mem_insert, Finmap.notMem_empty]) .unit ?_
    have heq :
        (((∅ : LinCtx ℕ Unit ℕ).insert 3 (.select 0 [((), .unit)])).insert 4 .unit).insert 5
          (.unit : PriorityType Unit ℕ).dual =
        ctxOfZip [3, 4] [.select 0 [((), .unit)], (.unit : PriorityType Unit ℕ).dual] ∪
          ((∅ : LinCtx ℕ Unit ℕ).insert 5 .unit) := by
      refine Finmap.ext_lookup fun k ↦ ?_
      simp only [ctxOfZip_cons, ctxOfZip_nil_left]
      rcases eq_or_ne k 5 with rfl | hk5
      · rw [Finmap.lookup_union_right (by simp [Finmap.mem_insert, Finmap.notMem_empty])]
        simp
      rcases eq_or_ne k 4 with rfl | hk4
      · rw [Finmap.lookup_union_left (by simp [Finmap.mem_insert])]
        simp [Finmap.lookup_insert_of_ne]
      rcases eq_or_ne k 3 with rfl | hk3
      · rw [Finmap.lookup_union_left (by simp [Finmap.mem_insert])]
        simp [Finmap.lookup_insert_of_ne]
      rw [Finmap.lookup_union_right
        (by simp [Finmap.mem_insert, Finmap.notMem_empty, hk4, hk3])]
      simp [Finmap.lookup_insert_of_ne, hk5, hk4, hk3]
    rw [heq]
    exact .mix hdisj45 hsel hnil5
  have hdisj03 : ((∅ : LinCtx ℕ Unit ℕ).insert 0 (.branch 0 [((), .unit)])).Disjoint
      ((∅ : LinCtx ℕ Unit ℕ).insert 3 (.select 0 [((), .unit)])) := by
    intro k hk1 hk2
    have h0 : k = 0 := by simpa [Finmap.mem_insert, Finmap.notMem_empty] using hk1
    have h3 : k = 3 := by simpa [Finmap.mem_insert, Finmap.notMem_empty] using hk2
    omega
  refine .cycle false 0 3 (by decide) Finmap.notMem_empty Finmap.notMem_empty
    (.branch 0 [((), .unit)]) ?_
  have heq :
      (((∅ : LinCtx ℕ Unit ℕ).insert 0 (.branch 0 [((), .unit)])).insert 3
        (.branch 0 [((), .unit)] : PriorityType Unit ℕ).dual) =
      ((∅ : LinCtx ℕ Unit ℕ).insert 0 (.branch 0 [((), .unit)])) ∪
        ((∅ : LinCtx ℕ Unit ℕ).insert 3 (.select 0 [((), .unit)])) := by
    refine Finmap.ext_lookup fun k ↦ ?_
    rcases eq_or_ne k 3 with rfl | hk3
    · rw [Finmap.lookup_union_right (by simp [Finmap.mem_insert, Finmap.notMem_empty])]
      simp
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [Finmap.lookup_union_left (by simp [Finmap.mem_insert])]
      simp [Finmap.lookup_insert_of_ne]
    rw [Finmap.lookup_union_right (by simp [Finmap.mem_insert, Finmap.notMem_empty, hk0])]
    simp [Finmap.lookup_insert_of_ne, hk3, hk0]
  rw [heq]
  exact .mix hdisj03 hbr hres45

private theorem not_hasType_prioViolation_aux {Ω : RecCtx Unit ℕ}
    {Γ : LinCtx ℕ Unit ℕ} {Q : Proc ℕ Unit ℕ} (h : HasType Ω Γ Q) :
    Q = .input 0 1 2 (.input 3 4 5 .nil) →
    Γ.lookup 0 = some (.parr 1 .unit .unit) →
    Γ.lookup 3 = some (.parr 0 .unit .unit) →
    False := by
  induction h using HasTypeGen.ind with
  | empty | fwd | mix | cycle | tensor | oplus | branch | recDef | recCall =>
    intro hq; cases hq
  | unit x _ _ ih =>
    intro hq hk0 hk3
    have hx0 : 0 ≠ x := fun hxeq ↦ by subst hxeq; simp at hk0
    have hx3 : 3 ≠ x := fun hxeq ↦ by subst hxeq; simp at hk3
    rw [Finmap.lookup_insert_of_ne _ hx0] at hk0
    rw [Finmap.lookup_insert_of_ne _ hx3] at hk3
    exact ih hq hk0 hk3
  | parr o x y z hx hy hz hyz A B hprio _ _ =>
    intro hq hk0 hk3
    cases hq
    rw [Finmap.lookup_insert] at hk0
    cases hk0
    rw [Finmap.lookup_insert_of_ne _ (by decide)] at hk3
    have hle : prEnv _ ≤ (PriorityType.parr 0 (.unit : PriorityType Unit ℕ) .unit).pr :=
      prEnv_le_of_lookup hk3
    have hlt : (1 : ℕ∞) < prEnv _ := hprio rfl
    exact absurd (lt_of_lt_of_le hlt hle) (by simp)

private theorem not_hasType_prioViolation {Γ : LinCtx ℕ Unit ℕ}
    (h0 : Γ.lookup 0 = some (.parr 1 .unit .unit))
    (h3 : Γ.lookup 3 = some (.parr 0 .unit .unit)) :
    ¬ HasType (∅ : RecCtx Unit ℕ) Γ (.input 0 1 2 (.input 3 4 5 .nil)) :=
  fun h ↦ not_hasType_prioViolation_aux h rfl h0 h3

/-- Separation witness: there exists a process and context that satisfy `HasUnprioType`
(priority-erased typing) while violating the priority constraint `o < prEnv Γ` required by
`HasType`. -/
theorem exists_hasUnprioType_not_hasType :
    ∃ (Γ : LinCtx ℕ Unit ℕ) (P : Proc ℕ Unit ℕ),
      HasUnprioType (∅ : RecCtx Unit ℕ) Γ P ∧ ¬ HasType (∅ : RecCtx Unit ℕ) Γ P := by
  let Γ₀ : LinCtx ℕ Unit ℕ := (∅ : LinCtx ℕ Unit ℕ).insert 3 (.parr 0 .unit .unit)
  let Γ : LinCtx ℕ Unit ℕ := Γ₀.insert 0 (.parr 1 .unit .unit)
  let P : Proc ℕ Unit ℕ := .input 0 1 2 (.input 3 4 5 .nil)
  refine ⟨Γ, P, ?_, not_hasType_prioViolation ?_ ?_⟩
  · have hinner : HasUnprioType (∅ : RecCtx Unit ℕ) Γ₀ (.input 3 4 5 .nil) := by
      refine .parr 0 3 4 5 Finmap.notMem_empty Finmap.notMem_empty Finmap.notMem_empty
        (by decide) .unit .unit (fun h ↦ by cases h) ?_
      exact .unit 5 (by simp [Finmap.mem_insert, Finmap.notMem_empty])
        (.unit 4 Finmap.notMem_empty .empty)
    refine .parr 1 0 1 2
      (by simp [Γ₀, Finmap.mem_insert, Finmap.notMem_empty])
      (by simp [Γ₀, Finmap.mem_insert, Finmap.notMem_empty])
      (by simp [Γ₀, Finmap.mem_insert, Finmap.notMem_empty])
      (by decide) .unit .unit (fun h ↦ by cases h) ?_
    exact .unit 2 (by simp [Γ₀, Finmap.mem_insert, Finmap.notMem_empty])
      (.unit 1 (by simp [Γ₀, Finmap.mem_insert, Finmap.notMem_empty]) hinner)
  · simp [Γ]
  · simp [Γ, Γ₀, Finmap.lookup_insert_of_ne]

/-- Shadowed-binder witness: `HasType` admits bound names equal to the subject channel in both
`parr` (`0(0, 2).[0 ↔ 2]`) and `branch` (`0[0] ▷ [((), 0)]`). -/
theorem exists_hasType_shadowed_binder :
    HasType (∅ : RecCtx Unit ℕ) ((∅ : LinCtx ℕ Unit ℕ).insert 0 (.parr 0 .unit .unit))
      (.input 0 0 2 (.fwd 0 2)) ∧
      HasType (∅ : RecCtx Unit ℕ)
        ((∅ : LinCtx ℕ Unit ℕ).insert 0 (.branch 0 [((), .unit)]))
        (.branch 0 0 [((), .nil)]) := by
  refine ⟨?_, ?_⟩
  · refine .parr 0 0 0 2 Finmap.notMem_empty Finmap.notMem_empty Finmap.notMem_empty
      (by decide) .unit .unit (fun _ ↦ by simp) ?_
    have hfwd := HasTypeGen.fwd (checkPrio := true) (Ω := (∅ : RecCtx Unit ℕ))
      0 2 (by decide) (.unit : PriorityType Unit ℕ)
    have heq : ctxOfZip [0, 2] [(.unit : PriorityType Unit ℕ).dual, .unit] =
        ((∅ : LinCtx ℕ Unit ℕ).insert 0 .unit).insert 2 .unit := by
      refine Finmap.ext_lookup fun k ↦ ?_
      by_cases hk0 : k = 0
      · subst hk0; simp [ctxOfZip_cons, Finmap.lookup_insert_of_ne _ (by decide : (0 : ℕ) ≠ 2)]
      · by_cases hk2 : k = 2
        · subst hk2; simp [ctxOfZip_cons, Finmap.lookup_insert_of_ne _ (by decide : (2 : ℕ) ≠ 0)]
        · simp [ctxOfZip_cons, Finmap.lookup_insert_of_ne _ hk0, Finmap.lookup_insert_of_ne _ hk2]
    rw [heq] at hfwd
    exact hfwd
  · refine .branch 0 0 0 Finmap.notMem_empty Finmap.notMem_empty [((), .unit)] [((), .nil)]
      (fun _ ↦ by simp) ?_
    exact .cons (.unit 0 Finmap.notMem_empty .empty) .nil

/-- Two-step unfolding witness: `P_ex = μ0(0). 0(1, 2). 0⟨2⟩` and its two-step unfolded form
`Q₂ = 0(1, 2). 2(3, 4). μ0(4). 4(5, 6). 0⟨6⟩` are both typable and related by
`TypingUnfoldEquiv`. -/
theorem exists_typingUnfoldEquiv_two_unfold :
    let A : PriorityType Unit ℕ := .parr 0 .unit (.var 0)
    let P_ex : Proc ℕ Unit ℕ := .recDef 0 [0] (.input 0 1 2 (.recCall 0 [2]))
    let Γ_ex : LinCtx ℕ Unit ℕ := (∅ : LinCtx ℕ Unit ℕ).insert 0 (.mu 0 A)
    let M₂ : PriorityType Unit ℕ := .mu 0 (.parr 3 .unit (.var 0))
    let Q₂ : Proc ℕ Unit ℕ :=
      .input 0 1 2 (.input 2 3 4 (.recDef 0 [4] (.input 4 5 6 (.recCall 0 [6]))))
    let Γ₂ : LinCtx ℕ Unit ℕ := (∅ : LinCtx ℕ Unit ℕ).insert 0 (.parr 0 .unit (.parr 1 .unit M₂))
    HasType (∅ : RecCtx Unit ℕ) Γ_ex P_ex ∧
      HasType (∅ : RecCtx Unit ℕ) Γ₂ Q₂ ∧
      TypingUnfoldEquiv P_ex Γ_ex Q₂ Γ₂ := by
  intro A P_ex Γ_ex M₂ Q₂ Γ₂
  have hP : HasType (∅ : RecCtx Unit ℕ) Γ_ex P_ex := by
    have hrec : HasType (∅ : RecCtx Unit ℕ) (ctxOfZip [0] ([A].map (.mu 0))) P_ex := by
      dsimp only [P_ex]
      refine HasTypeGen.recDef (Name := ℕ) (Label := Unit) (RecVar := ℕ) 0
        Finmap.notMem_empty [0] (by simp) [A] rfl 1 (by simp [A]) ?_
      have hunf : PriorityType.unfold 1 0 A = .parr 0 .unit (.mu 0 (A.lift 1)) := by
        rw [PriorityType.unfold_def]; simp [A]
      simp only [List.map_cons, List.map_nil, ctxOfZip_cons, ctxOfZip_nil_left, hunf]
      refine .parr 0 0 1 2 Finmap.notMem_empty Finmap.notMem_empty Finmap.notMem_empty
        (by decide) .unit (.mu 0 (A.lift 1)) (fun _ ↦ by simp) ?_
      have heq : (((∅ : LinCtx ℕ Unit ℕ).insert 1 .unit).insert 2 (.mu 0 (A.lift 1))) =
          (((∅ : LinCtx ℕ Unit ℕ).insert 2 (.mu 0 (A.lift 1))).insert 1 .unit) := by
        refine Finmap.ext_lookup fun k ↦ ?_
        by_cases hk1 : k = 1
        · subst hk1; simp [Finmap.lookup_insert_of_ne _ (by decide : (1 : ℕ) ≠ 2)]
        · by_cases hk2 : k = 2
          · subst hk2; simp [Finmap.lookup_insert_of_ne _ (by decide : (2 : ℕ) ≠ 1)]
          · simp [Finmap.lookup_insert_of_ne _ hk1, Finmap.lookup_insert_of_ne _ hk2]
      rw [heq]
      refine .unit 1 (by simp [Finmap.mem_insert, Finmap.notMem_empty]) ?_
      have hvar := HasTypeGen.recCall (Name := ℕ) (checkPrio := true)
        (Ω := (∅ : RecCtx Unit ℕ).insert 0 [A]) 0 [A] (Finmap.lookup_insert ∅) [2]
        (by simp) rfl 1
      simpa [ctxOfZip_cons, ctxOfZip_nil_left] using hvar
    simpa [Γ_ex] using hrec
  have hQ : HasType (∅ : RecCtx Unit ℕ) Γ₂ Q₂ := by
    let A₃ : PriorityType Unit ℕ := .parr 3 .unit (.var 0)
    have hrec : HasType (∅ : RecCtx Unit ℕ)
        ((∅ : LinCtx ℕ Unit ℕ).insert 4 M₂) (.recDef 0 [4] (.input 4 5 6 (.recCall 0 [6]))) := by
      have hrec0 : HasType (∅ : RecCtx Unit ℕ) (ctxOfZip [4] ([A₃].map (.mu 0)))
          (.recDef 0 [4] (.input 4 5 6 (.recCall 0 [6]))) := by
        refine HasTypeGen.recDef (Name := ℕ) (Label := Unit) (RecVar := ℕ) 0
          Finmap.notMem_empty [4] (by simp) [A₃] rfl 4 (by simp [A₃]) ?_
        have hunf : PriorityType.unfold 4 0 A₃ = .parr 3 .unit (.mu 0 (A₃.lift 4)) := by
          rw [PriorityType.unfold_def]; simp [A₃]
        simp only [List.map_cons, List.map_nil, ctxOfZip_cons, ctxOfZip_nil_left, hunf]
        refine .parr 3 4 5 6 Finmap.notMem_empty Finmap.notMem_empty Finmap.notMem_empty
          (by decide) .unit (.mu 0 (A₃.lift 4))
          (fun _ ↦ by simp only [prEnv_empty]; decide) ?_
        have heq : (((∅ : LinCtx ℕ Unit ℕ).insert 5 .unit).insert 6 (.mu 0 (A₃.lift 4))) =
            (((∅ : LinCtx ℕ Unit ℕ).insert 6 (.mu 0 (A₃.lift 4))).insert 5 .unit) := by
          refine Finmap.ext_lookup fun k ↦ ?_
          by_cases hk5 : k = 5
          · subst hk5; simp [Finmap.lookup_insert_of_ne _ (by decide : (5 : ℕ) ≠ 6)]
          · by_cases hk6 : k = 6
            · subst hk6; simp [Finmap.lookup_insert_of_ne _ (by decide : (6 : ℕ) ≠ 5)]
            · simp [Finmap.lookup_insert_of_ne _ hk5, Finmap.lookup_insert_of_ne _ hk6]
        rw [heq]
        refine .unit 5 (by simp [Finmap.mem_insert, Finmap.notMem_empty]) ?_
        have hvar := HasTypeGen.recCall (Name := ℕ) (checkPrio := true)
          (Ω := (∅ : RecCtx Unit ℕ).insert 0 [A₃]) 0 [A₃] (Finmap.lookup_insert ∅) [6]
          (by simp) rfl 4
        simpa [ctxOfZip_cons, ctxOfZip_nil_left] using hvar
      simpa [M₂, A₃] using hrec0
    have hmid : HasType (∅ : RecCtx Unit ℕ)
        ((∅ : LinCtx ℕ Unit ℕ).insert 2 (.parr 1 .unit M₂))
        (.input 2 3 4 (.recDef 0 [4] (.input 4 5 6 (.recCall 0 [6])))) := by
      refine .parr 1 2 3 4 Finmap.notMem_empty Finmap.notMem_empty Finmap.notMem_empty
        (by decide) .unit M₂ (fun _ ↦ by simp) ?_
      have heq : (((∅ : LinCtx ℕ Unit ℕ).insert 3 .unit).insert 4 M₂) =
          (((∅ : LinCtx ℕ Unit ℕ).insert 4 M₂).insert 3 .unit) := by
        refine Finmap.ext_lookup fun k ↦ ?_
        by_cases hk3 : k = 3
        · subst hk3; simp [Finmap.lookup_insert_of_ne _ (by decide : (3 : ℕ) ≠ 4)]
        · by_cases hk4 : k = 4
          · subst hk4; simp [Finmap.lookup_insert_of_ne _ (by decide : (4 : ℕ) ≠ 3)]
          · simp [Finmap.lookup_insert_of_ne _ hk3, Finmap.lookup_insert_of_ne _ hk4]
      rw [heq]
      exact .unit 3 (by simp [Finmap.mem_insert, Finmap.notMem_empty]) hrec
    refine .parr 0 0 1 2 Finmap.notMem_empty Finmap.notMem_empty Finmap.notMem_empty
      (by decide) .unit (.parr 1 .unit M₂) (fun _ ↦ by simp) ?_
    have heq : (((∅ : LinCtx ℕ Unit ℕ).insert 1 .unit).insert 2 (.parr 1 .unit M₂)) =
        (((∅ : LinCtx ℕ Unit ℕ).insert 2 (.parr 1 .unit M₂)).insert 1 .unit) := by
      refine Finmap.ext_lookup fun k ↦ ?_
      by_cases hk1 : k = 1
      · subst hk1; simp [Finmap.lookup_insert_of_ne _ (by decide : (1 : ℕ) ≠ 2)]
      · by_cases hk2 : k = 2
        · subst hk2; simp [Finmap.lookup_insert_of_ne _ (by decide : (2 : ℕ) ≠ 1)]
        · simp [Finmap.lookup_insert_of_ne _ hk1, Finmap.lookup_insert_of_ne _ hk2]
    rw [heq]
    exact .unit 1 (by simp [Finmap.mem_insert, Finmap.notMem_empty]) hmid
  have h1 : TypeUnfoldEquiv (.mu 0 A) (.parr 0 .unit (.mu 0 (A.lift 1))) := by
    have hu := TypeUnfoldEquiv.unfold (Label := Unit) 1 (0 : ℕ) A
    simpa [A, PriorityType.unfold_def] using hu
  have h2 : TypeUnfoldEquiv (.mu 0 (A.lift 1)) (.parr 1 .unit M₂) := by
    have hu := TypeUnfoldEquiv.unfold (Label := Unit) 2 (0 : ℕ) (A.lift 1)
    simpa [A, M₂, PriorityType.unfold_def] using hu
  have hty : TypeUnfoldEquiv (.mu 0 A) (.parr 0 .unit (.parr 1 .unit M₂)) :=
    h1.trans (.parr 0 (.refl .unit) h2)
  have hctx : CtxUnfoldEquiv Γ_ex Γ₂ := by
    refine CtxUnfoldEquiv.insert ?_ hty
    exact CtxUnfoldEquiv.refl _
  exact ⟨hP, hQ, TypingUnfoldEquiv.of_ctxUnfoldEquiv hP hQ hctx⟩

/-- Refutation witness: `TypingUnfoldEquiv` and `TypeUnfoldEquiv` reject outer priority
mismatches and distinct head constructors (`tensor` vs `parr`). -/
theorem exists_not_typingUnfoldEquiv_prioMismatch :
    ¬ TypeUnfoldEquiv (.tensor 0 .unit .unit : PriorityType Unit ℕ) (.tensor 1 .unit .unit) ∧
      ¬ TypeUnfoldEquiv (.tensor 0 .unit .unit : PriorityType Unit ℕ) (.parr 0 .unit .unit) ∧
      ¬ TypingUnfoldEquiv (.output 0 1 2 : Proc ℕ Unit ℕ)
          (ctxOfZip [0, 1, 2] [.tensor 0 .unit .unit, .unit, .unit])
          (.output 0 1 2 : Proc ℕ Unit ℕ)
          (ctxOfZip [0, 1, 2] [.tensor 1 .unit .unit, .unit, .unit]) := by
  have h01 : ¬ TypeUnfoldEquiv (.tensor 0 .unit .unit : PriorityType Unit ℕ)
      (.tensor 1 .unit .unit) := by
    intro h
    have hiff := TypeUnfoldEquiv.hasOuterTensor_iff 0 h
    have ht0 : HasOuterTensor (Label := Unit) (RecVar := ℕ) 0 (.tensor 0 .unit .unit) :=
      .base .unit .unit
    cases hiff.mp ht0
  have htp : ¬ TypeUnfoldEquiv (.tensor 0 .unit .unit : PriorityType Unit ℕ)
      (.parr 0 .unit .unit) := by
    intro h
    have hiff := TypeUnfoldEquiv.hasOuterTensor_iff 0 h
    cases hiff.mp (.base .unit .unit)
  refine ⟨h01, htp, ?_⟩
  intro h
  have hctx := h.to_ctxUnfoldEquiv 0
  simp only [ctxOfZip_cons, Finmap.lookup_insert] at hctx
  exact h01 hctx

end Witnesses

end APCP
