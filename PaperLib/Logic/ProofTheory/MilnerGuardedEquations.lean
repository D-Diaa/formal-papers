module

public import PaperLib.Logic.ProofTheory.MilnerRecursionSystem

import Mathlib.Data.Fin.Basic

/-!
# Milner's Guarded Equational Systems and Unique Solution of Equations

This module develops finite guarded recursion equation systems over regular recursion process
expressions (`PaperLib.RecursionExpr.RecExpr A`) in Milner's equational proof systems
`milnerRecMinSystem` and `milnerRecSystem` (Milner 1984, Theorems 4.3 and 5.7):

- Parallel substitution and renaming admissibility, substitution congruence, and
  closedness-preserving guarded normal forms.
- Finite guarded equation systems (`evalSubst`, `IsGuardedSystem`, `IsClosedSystemAt`,
  `IsClosedSystem`, `ProvablySatisfies`).
- Inductive Gaussian/Arden elimination (`elimHead`, `solveSystem`), existence of canonical
  syntactic solutions, and **Milner's Unique Solution of Guarded Equations Theorem**
  (`derivable_milnerRecSystem_eq_solveSystem`, `derivable_milnerRecSystem_unique_solution`).

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.ProofTheory.EquationalSystem.evalSubst`: parallel substitution instantiating
  unknowns `0, ..., n - 1` by a solution vector and shifting free parameter variables `n + k`
  to `k`.
- `PaperLib.ProofTheory.EquationalSystem.IsGuardedSystem`,
  `PaperLib.ProofTheory.EquationalSystem.IsClosedSystemAt`,
  `PaperLib.ProofTheory.EquationalSystem.IsClosedSystem`,
  `PaperLib.ProofTheory.EquationalSystem.ProvablySatisfies`: guardedness, closedness, and
  provable satisfaction for finite equation systems.
- `PaperLib.ProofTheory.EquationalSystem.elimHead`,
  `PaperLib.ProofTheory.EquationalSystem.solveSystem`: inductive Gaussian/Arden elimination and
  canonical syntactic solution of finite equation systems.

## Main results

- `PaperLib.ProofTheory.EquationalSystem.derivable_milnerRecMinSystem_subst`,
  `PaperLib.ProofTheory.EquationalSystem.derivable_milnerRecMinSystem_rename`,
  `PaperLib.ProofTheory.EquationalSystem.derivable_milnerRecSystem_subst`,
  `PaperLib.ProofTheory.EquationalSystem.derivable_milnerRecSystem_rename`,
  `PaperLib.ProofTheory.EquationalSystem.derivable_milnerRecMinSystem_subst_congr`,
  `PaperLib.ProofTheory.EquationalSystem.derivable_milnerRecSystem_subst_congr`: substitution
  admissibility and congruence for Milner's systems.
- `PaperLib.ProofTheory.EquationalSystem.exists_isGuarded_isClosedAt_derivable_milnerRecMinSystem`,
  `PaperLib.ProofTheory.EquationalSystem.exists_isGuarded_isClosed_derivable_milnerRecSystem`:
  closedness-preserving guarded normal forms.
- `PaperLib.ProofTheory.EquationalSystem.solveSystem_provablySatisfies_min`,
  `PaperLib.ProofTheory.EquationalSystem.solveSystem_provablySatisfies`: existence of canonical
  syntactic solutions for finite equation systems.
- `PaperLib.ProofTheory.EquationalSystem.derivable_milnerRecSystem_eq_solveSystem`,
  `PaperLib.ProofTheory.EquationalSystem.derivable_milnerRecSystem_unique_solution`,
  `PaperLib.ProofTheory.EquationalSystem.derivable_milnerRecSystem_unique_solution_at`,
  `PaperLib.ProofTheory.EquationalSystem.openBisim_unique_solution_of_isGuardedSystem`: Milner's
  Unique Solution of Guarded Equations Theorem (Milner 1984, Theorems 4.3 and 5.7).

## References

* Robin Milner, *A complete inference system for a class of regular behaviours*, Journal of
  Computer and System Sciences 28(3), 439--466, 1984, DOI `10.1016/0022-0000(84)90023-0`.
* Robin Milner, *Communication and Concurrency*, Prentice Hall, 1989, ISBN `978-0-13-115007-2`.
-/

public section

namespace PaperLib

universe u

namespace ProofTheory.EquationalSystem

open RecursionExpr

/-! ### 1. Substitution Admissibility, Congruence, and Closed Guarded Normal Forms -/

section SubstitutionAdmissibility

private lemma deriv_min_refl {A : Type u} (e : RecExpr A) :
    Derivable (milnerRecMinSystem A) e e :=
  Derivable.rule (R := recReflRule A) (prems := Fin.elim0) (by simp)
    ((recReflRule_iff _ _).mpr ⟨e, rfl⟩) (fun i ↦ Fin.elim0 i)

private lemma deriv_min_symm {A : Type u} {e₁ e₂ : RecExpr A}
    (h : Derivable (milnerRecMinSystem A) e₁ e₂) :
    Derivable (milnerRecMinSystem A) e₂ e₁ :=
  Derivable.rule (R := recSymmRule A) (prems := fun _ ↦ (e₁, e₂)) (by simp)
    ((recSymmRule_iff _ _).mpr ⟨e₁, e₂, rfl, rfl⟩) (fun _ ↦ h)

private lemma deriv_min_trans {A : Type u} {e₁ e₂ e₃ : RecExpr A}
    (h₁ : Derivable (milnerRecMinSystem A) e₁ e₂)
    (h₂ : Derivable (milnerRecMinSystem A) e₂ e₃) :
    Derivable (milnerRecMinSystem A) e₁ e₃ :=
  Derivable.rule (R := recTransRule A) (by simp)
    (prems := fun i ↦ match i with | ⟨0, _⟩ => (e₁, e₂) | ⟨1, _⟩ => (e₂, e₃))
    ((recTransRule_iff _ _).mpr ⟨e₁, e₂, e₃, rfl, rfl, rfl⟩)
    (fun i ↦ match i with | ⟨0, _⟩ => h₁ | ⟨1, _⟩ => h₂)

private lemma deriv_min_cxt {A : Type u} (c : RecContext A) {e₁ e₂ : RecExpr A}
    (h : Derivable (milnerRecMinSystem A) e₁ e₂) :
    Derivable (milnerRecMinSystem A) (c.plug e₁) (c.plug e₂) :=
  Derivable.rule (R := recCxtRule A) (prems := fun _ ↦ (e₁, e₂)) (by simp)
    ((recCxtRule_iff _ _).mpr ⟨c, e₁, e₂, rfl, rfl⟩) (fun _ ↦ h)

private lemma deriv_min_sum_congr {A : Type u} {e₁ e₂ f₁ f₂ : RecExpr A}
    (he : Derivable (milnerRecMinSystem A) e₁ e₂)
    (hf : Derivable (milnerRecMinSystem A) f₁ f₂) :
    Derivable (milnerRecMinSystem A) (.sum e₁ f₁) (.sum e₂ f₂) :=
  deriv_min_trans (deriv_min_cxt (.sumL .hole f₁) he) (deriv_min_cxt (.sumR e₂ .hole) hf)

private lemma deriv_min_mu_unfold {A : Type u} (e : RecExpr A) :
    Derivable (milnerRecMinSystem A) (.mu e) (e.subst0 (.mu e)) :=
  Derivable.ax (by
    rw [milnerRecMinSystem_axioms, mem_milnerRecAxioms_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, rfl⟩)))))

private lemma deriv_sys_refl {A : Type u} (e : RecExpr A) :
    Derivable (milnerRecSystem A) e e :=
  (deriv_min_refl e).lift_subsystem (milnerRecMinSystem_isSubsystem_milnerRecSystem A)

private lemma deriv_sys_symm {A : Type u} {e₁ e₂ : RecExpr A}
    (h : Derivable (milnerRecSystem A) e₁ e₂) :
    Derivable (milnerRecSystem A) e₂ e₁ :=
  Derivable.rule (R := recSymmRule A) (prems := fun _ ↦ (e₁, e₂)) (by simp)
    ((recSymmRule_iff _ _).mpr ⟨e₁, e₂, rfl, rfl⟩) (fun _ ↦ h)

private lemma deriv_sys_trans {A : Type u} {e₁ e₂ e₃ : RecExpr A}
    (h₁ : Derivable (milnerRecSystem A) e₁ e₂)
    (h₂ : Derivable (milnerRecSystem A) e₂ e₃) :
    Derivable (milnerRecSystem A) e₁ e₃ :=
  Derivable.rule (R := recTransRule A) (by simp)
    (prems := fun i ↦ match i with | ⟨0, _⟩ => (e₁, e₂) | ⟨1, _⟩ => (e₂, e₃))
    ((recTransRule_iff _ _).mpr ⟨e₁, e₂, e₃, rfl, rfl, rfl⟩)
    (fun i ↦ match i with | ⟨0, _⟩ => h₁ | ⟨1, _⟩ => h₂)

private lemma deriv_sys_cxt {A : Type u} (c : RecContext A) {e₁ e₂ : RecExpr A}
    (h : Derivable (milnerRecSystem A) e₁ e₂) :
    Derivable (milnerRecSystem A) (c.plug e₁) (c.plug e₂) :=
  Derivable.rule (R := recCxtRule A) (prems := fun _ ↦ (e₁, e₂)) (by simp)
    ((recCxtRule_iff _ _).mpr ⟨c, e₁, e₂, rfl, rfl⟩) (fun _ ↦ h)

private lemma deriv_sys_uniqueFix {A : Type u} {E F : RecExpr A}
    (hE : E.IsGuardedAt 0) (hF : Derivable (milnerRecSystem A) F (E.subst0 F)) :
    Derivable (milnerRecSystem A) F (.mu E) :=
  Derivable.rule (R := recUniqueFixRule A) (prems := fun _ ↦ (F, E.subst0 F)) (by simp)
    ((recUniqueFixRule_iff _ _).mpr ⟨E, F, hE, rfl, rfl⟩) (fun _ ↦ hF)

private lemma deriv_subst_cxt {A : Type u} {S : EquationalCalculus (RecExpr A)}
    (hcxt : ∀ (c : RecContext A) {x y : RecExpr A},
      Derivable S x y → Derivable S (c.plug x) (c.plug y))
    (c : RecContext A) {e₁ e₂ : RecExpr A}
    (h : ∀ σ : Nat → RecExpr A, Derivable S (e₁.subst σ) (e₂.subst σ)) :
    ∀ σ : Nat → RecExpr A, Derivable S ((c.plug e₁).subst σ) ((c.plug e₂).subst σ) := by
  induction c with
  | hole => exact h
  | pre a body ih =>
    intro σ
    exact hcxt (.pre a .hole) (ih σ)
  | sumL left right ih =>
    intro σ
    exact hcxt (.sumL .hole (right.subst σ)) (ih σ)
  | sumR left right ih =>
    intro σ
    exact hcxt (.sumR (left.subst σ) .hole) (ih σ)
  | mu body ih =>
    intro σ
    exact hcxt (.mu .hole) (ih (liftSubst σ))

private lemma milnerRecAxioms_subst {A : Type u} {S : EquationalCalculus (RecExpr A)}
    (hax : milnerRecAxioms A ⊆ S.axioms) {e₁ e₂ : RecExpr A}
    (h : (e₁, e₂) ∈ milnerRecAxioms A) (σ : Nat → RecExpr A) :
    Derivable S (e₁.subst σ) (e₂.subst σ) := by
  rw [mem_milnerRecAxioms_iff] at h
  rcases h with
    ⟨a, b, c, heq⟩ | ⟨a, b, heq⟩ | ⟨a, heq⟩ | ⟨a, heq⟩ | ⟨a, heq⟩ | ⟨a, heq⟩
  · cases heq
    exact Derivable.ax (hax ((mem_milnerRecAxioms_iff _).mpr
      (Or.inl ⟨a.subst σ, b.subst σ, c.subst σ, rfl⟩)))
  · cases heq
    exact Derivable.ax (hax ((mem_milnerRecAxioms_iff _).mpr
      (Or.inr (Or.inl ⟨a.subst σ, b.subst σ, rfl⟩))))
  · cases heq
    exact Derivable.ax (hax ((mem_milnerRecAxioms_iff _).mpr
      (Or.inr (Or.inr (Or.inl ⟨e₂.subst σ, rfl⟩)))))
  · cases heq
    exact Derivable.ax (hax ((mem_milnerRecAxioms_iff _).mpr
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨e₂.subst σ, rfl⟩))))))
  · cases heq
    rw [RecExpr.subst_mu, ← RecExpr.subst_subst0]
    exact Derivable.ax (hax ((mem_milnerRecAxioms_iff _).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨RecExpr.subst (liftSubst σ) a, rfl⟩)))))))
  · cases heq
    simp only [RecExpr.subst_mu, RecExpr.subst_sum, RecExpr.subst_var_apply, liftSubst_zero]
    exact Derivable.ax (hax ((mem_milnerRecAxioms_iff _).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨RecExpr.subst (liftSubst σ) a, rfl⟩)))))))

private lemma isGuardedAt_zero_subst_liftSubst {A : Type u} {E : RecExpr A}
    (hE : E.IsGuardedAt 0) (σ : Nat → RecExpr A) :
    (E.subst (liftSubst σ)).IsGuardedAt 0 := by
  refine RecExpr.isGuardedAt_subst (i := 0) ?_ hE
  intro j hj
  cases j with
  | zero => exact absurd rfl hj
  | succ k =>
    rw [liftSubst_succ]
    exact RecExpr.isGuardedAt_rename_succ (σ k)

/-- Parallel substitution admissibility in `milnerRecMinSystem A`. -/
theorem derivable_milnerRecMinSystem_subst {A : Type u} {e₁ e₂ : RecExpr A}
    (h : Derivable (milnerRecMinSystem A) e₁ e₂) (σ : Nat → RecExpr A) :
    Derivable (milnerRecMinSystem A) (e₁.subst σ) (e₂.subst σ) := by
  have hsound : IsSoundFor (milnerRecMinSystem A)
      (fun x y ↦ ∀ τ : Nat → RecExpr A,
        Derivable (milnerRecMinSystem A) (x.subst τ) (y.subst τ)) := by
    refine isSoundFor_of_axioms_rules ?_ ?_
    · rintro ⟨x, y⟩ hxy τ
      rw [milnerRecMinSystem_axioms] at hxy
      exact milnerRecAxioms_subst (by rw [milnerRecMinSystem_axioms]) hxy τ
    · rintro ⟨n, R⟩ hR prems concl hr hprems
      rw [milnerRecMinSystem_rules, mem_recEqLogicRules_iff] at hR
      rcases hR with hR | hR | hR | hR
      · cases hR
        rcases (recReflRule_iff _ _).mp hr with ⟨e, rfl⟩
        intro τ; exact deriv_min_refl (e.subst τ)
      · cases hR
        rcases (recSymmRule_iff _ _).mp hr with ⟨x, y, h0, rfl⟩
        intro τ
        have hp := hprems 0
        rw [h0] at hp
        exact deriv_min_symm (hp τ)
      · cases hR
        rcases (recTransRule_iff _ _).mp hr with ⟨x, y, z, h0, h1, rfl⟩
        intro τ
        have hp0 := hprems 0; rw [h0] at hp0
        have hp1 := hprems 1; rw [h1] at hp1
        exact deriv_min_trans (hp0 τ) (hp1 τ)
      · cases hR
        rcases (recCxtRule_iff _ _).mp hr with ⟨c, x, y, h0, rfl⟩
        have hp := hprems 0; rw [h0] at hp
        exact deriv_subst_cxt (fun c' _ _ hd ↦ deriv_min_cxt c' hd) c hp
  exact (isSoundFor_iff.mp hsound) e₁ e₂ h σ

/-- Renaming admissibility in `milnerRecMinSystem A`. -/
theorem derivable_milnerRecMinSystem_rename {A : Type u} {e₁ e₂ : RecExpr A}
    (h : Derivable (milnerRecMinSystem A) e₁ e₂) (ρ : Nat → Nat) :
    Derivable (milnerRecMinSystem A) (e₁.rename ρ) (e₂.rename ρ) := by
  have h1 : e₁.rename ρ = e₁.subst (RecExpr.var ∘ ρ) := by
    rw [← RecExpr.subst_rename, RecExpr.subst_var]
  have h2 : e₂.rename ρ = e₂.subst (RecExpr.var ∘ ρ) := by
    rw [← RecExpr.subst_rename, RecExpr.subst_var]
  rw [h1, h2]
  exact derivable_milnerRecMinSystem_subst h (RecExpr.var ∘ ρ)

/-- Parallel substitution admissibility in `milnerRecSystem A`. -/
theorem derivable_milnerRecSystem_subst {A : Type u} {e₁ e₂ : RecExpr A}
    (h : Derivable (milnerRecSystem A) e₁ e₂) (σ : Nat → RecExpr A) :
    Derivable (milnerRecSystem A) (e₁.subst σ) (e₂.subst σ) := by
  have hsound : IsSoundFor (milnerRecSystem A)
      (fun x y ↦ ∀ τ : Nat → RecExpr A,
        Derivable (milnerRecSystem A) (x.subst τ) (y.subst τ)) := by
    refine isSoundFor_of_axioms_rules ?_ ?_
    · rintro ⟨x, y⟩ hxy τ
      rw [milnerRecSystem_axioms] at hxy
      exact milnerRecAxioms_subst (by rw [milnerRecSystem_axioms]) hxy τ
    · rintro ⟨n, R⟩ hR prems concl hr hprems
      rw [milnerRecSystem_rules, Set.mem_insert_iff, mem_recEqLogicRules_iff] at hR
      rcases hR with hR | hR | hR | hR | hR
      · cases hR
        rcases (recUniqueFixRule_iff _ _).mp hr with ⟨E, F, hE, h0, rfl⟩
        intro τ
        have hp := hprems 0
        rw [h0] at hp
        have hp' : Derivable (milnerRecSystem A) (F.subst τ)
            ((E.subst (liftSubst τ)).subst0 (F.subst τ)) := by
          rw [RecExpr.subst_subst0]
          exact hp τ
        rw [RecExpr.subst_mu]
        exact deriv_sys_uniqueFix (isGuardedAt_zero_subst_liftSubst hE τ) hp'
      · cases hR
        rcases (recReflRule_iff _ _).mp hr with ⟨e, rfl⟩
        intro τ; exact deriv_sys_refl (e.subst τ)
      · cases hR
        rcases (recSymmRule_iff _ _).mp hr with ⟨x, y, h0, rfl⟩
        intro τ
        have hp := hprems 0; rw [h0] at hp
        exact deriv_sys_symm (hp τ)
      · cases hR
        rcases (recTransRule_iff _ _).mp hr with ⟨x, y, z, h0, h1, rfl⟩
        intro τ
        have hp0 := hprems 0; rw [h0] at hp0
        have hp1 := hprems 1; rw [h1] at hp1
        exact deriv_sys_trans (hp0 τ) (hp1 τ)
      · cases hR
        rcases (recCxtRule_iff _ _).mp hr with ⟨c, x, y, h0, rfl⟩
        have hp := hprems 0; rw [h0] at hp
        exact deriv_subst_cxt (fun c' _ _ hd ↦ deriv_sys_cxt c' hd) c hp
  exact (isSoundFor_iff.mp hsound) e₁ e₂ h σ

/-- Renaming admissibility in `milnerRecSystem A`. -/
theorem derivable_milnerRecSystem_rename {A : Type u} {e₁ e₂ : RecExpr A}
    (h : Derivable (milnerRecSystem A) e₁ e₂) (ρ : Nat → Nat) :
    Derivable (milnerRecSystem A) (e₁.rename ρ) (e₂.rename ρ) := by
  have h1 : e₁.rename ρ = e₁.subst (RecExpr.var ∘ ρ) := by
    rw [← RecExpr.subst_rename, RecExpr.subst_var]
  have h2 : e₂.rename ρ = e₂.subst (RecExpr.var ∘ ρ) := by
    rw [← RecExpr.subst_rename, RecExpr.subst_var]
  rw [h1, h2]
  exact derivable_milnerRecSystem_subst h (RecExpr.var ∘ ρ)

/-- Substitution congruence in `milnerRecMinSystem A`. -/
theorem derivable_milnerRecMinSystem_subst_congr {A : Type u} {σ₁ σ₂ : Nat → RecExpr A}
    (hσ : ∀ k, Derivable (milnerRecMinSystem A) (σ₁ k) (σ₂ k)) (e : RecExpr A) :
    Derivable (milnerRecMinSystem A) (e.subst σ₁) (e.subst σ₂) := by
  induction e generalizing σ₁ σ₂ with
  | nil => exact deriv_min_refl .nil
  | var k => exact hσ k
  | pre a body ih => exact deriv_min_cxt (.pre a .hole) (ih hσ)
  | sum l r ihl ihr => exact deriv_min_sum_congr (ihl hσ) (ihr hσ)
  | mu body ih =>
    refine deriv_min_cxt (.mu .hole) (ih ?_)
    intro k
    cases k with
    | zero => exact deriv_min_refl (.var 0)
    | succ j => exact derivable_milnerRecMinSystem_rename (hσ j) Nat.succ

/-- Substitution congruence in `milnerRecSystem A`. -/
theorem derivable_milnerRecSystem_subst_congr {A : Type u} {σ₁ σ₂ : Nat → RecExpr A}
    (hσ : ∀ k, Derivable (milnerRecSystem A) (σ₁ k) (σ₂ k)) (e : RecExpr A) :
    Derivable (milnerRecSystem A) (e.subst σ₁) (e.subst σ₂) := by
  induction e generalizing σ₁ σ₂ with
  | nil => exact deriv_sys_refl .nil
  | var k => exact hσ k
  | pre a body ih => exact deriv_sys_cxt (.pre a .hole) (ih hσ)
  | sum l r ihl ihr =>
    exact deriv_sys_trans (deriv_sys_cxt (.sumL .hole (r.subst σ₁)) (ihl hσ))
      (deriv_sys_cxt (.sumR (l.subst σ₂) .hole) (ihr hσ))
  | mu body ih =>
    refine deriv_sys_cxt (.mu .hole) (ih ?_)
    intro k
    cases k with
    | zero => exact deriv_sys_refl (.var 0)
    | succ j => exact derivable_milnerRecSystem_rename (hσ j) Nat.succ

/-- Congruence of `subst0` in `milnerRecMinSystem A`. -/
theorem derivable_milnerRecMinSystem_subst0_congr {A : Type u} {g₁ g₂ : RecExpr A}
    (hg : Derivable (milnerRecMinSystem A) g₁ g₂) (e : RecExpr A) :
    Derivable (milnerRecMinSystem A) (e.subst0 g₁) (e.subst0 g₂) := by
  refine derivable_milnerRecMinSystem_subst_congr ?_ e
  intro k
  cases k with
  | zero => exact hg
  | succ j => exact deriv_min_refl (.var j)

/-- Congruence of `subst0` in `milnerRecSystem A`. -/
theorem derivable_milnerRecSystem_subst0_congr {A : Type u} {g₁ g₂ : RecExpr A}
    (hg : Derivable (milnerRecSystem A) g₁ g₂) (e : RecExpr A) :
    Derivable (milnerRecSystem A) (e.subst0 g₁) (e.subst0 g₂) := by
  refine derivable_milnerRecSystem_subst_congr ?_ e
  intro k
  cases k with
  | zero => exact hg
  | succ j => exact deriv_sys_refl (.var j)

private lemma isClosedAt_subst_of_forall {A : Type u} {d : Nat} {σ : Nat → RecExpr A}
    (hσ : ∀ k, (σ k).IsClosedAt d) (e : RecExpr A) : (e.subst σ).IsClosedAt d := by
  induction e generalizing d σ with
  | nil => trivial
  | var k => exact hσ k
  | pre a body ih => exact ih hσ
  | sum l r ihl ihr => exact ⟨ihl hσ, ihr hσ⟩
  | mu body ih =>
    refine ih ?_
    intro k
    cases k with
    | zero => exact Nat.zero_lt_succ d
    | succ j =>
      exact RecExpr.isClosedAt_rename (fun m hm ↦ Nat.succ_lt_succ hm) (hσ j)

/-- Closedness-preserving guarded normal form in `milnerRecMinSystem A`: if `e.IsClosedAt d`,
there is a guarded expression `g` with `g.IsClosedAt d` derivably equal to `e`. -/
theorem exists_isGuarded_isClosedAt_derivable_milnerRecMinSystem {A : Type u} {d : Nat}
    {e : RecExpr A} (he : e.IsClosedAt d) :
    ∃ g : RecExpr A, g.IsGuarded ∧ g.IsClosedAt d ∧ Derivable (milnerRecMinSystem A) e g := by
  obtain ⟨g₀, hg₀, hder⟩ := exists_isGuarded_derivable_milnerRecMinSystem e
  let π : Nat → RecExpr A := fun k ↦ if k < d then .var k else .nil
  have hπG : ∀ k, (π k).IsGuarded := by
    intro k; simp only [π]; split <;> trivial
  have hπC : ∀ k, (π k).IsClosedAt d := by
    intro k; simp only [π]; split
    · assumption
    · trivial
  have heπ : e.subst π = e := by
    calc e.subst π = e.subst RecExpr.var :=
          RecExpr.subst_eq_of_isClosedAt (fun k hk ↦ by simp [π, hk]) he
      _ = e := RecExpr.subst_var e
  refine ⟨g₀.subst π, RecExpr.isGuarded_subst hπG hg₀, isClosedAt_subst_of_forall hπC g₀, ?_⟩
  rw [← heπ]
  exact derivable_milnerRecMinSystem_subst hder π

/-- Closed guarded normal form in `milnerRecMinSystem A`. -/
theorem exists_isGuarded_isClosed_derivable_milnerRecMinSystem {A : Type u}
    {e : RecExpr A} (he : e.IsClosed) :
    ∃ g : RecExpr A, g.IsGuarded ∧ g.IsClosed ∧ Derivable (milnerRecMinSystem A) e g :=
  exists_isGuarded_isClosedAt_derivable_milnerRecMinSystem he

/-- Closedness-preserving guarded normal form in `milnerRecSystem A`. -/
theorem exists_isGuarded_isClosedAt_derivable_milnerRecSystem {A : Type u} {d : Nat}
    {e : RecExpr A} (he : e.IsClosedAt d) :
    ∃ g : RecExpr A, g.IsGuarded ∧ g.IsClosedAt d ∧ Derivable (milnerRecSystem A) e g := by
  obtain ⟨g, hg, hc, hd⟩ := exists_isGuarded_isClosedAt_derivable_milnerRecMinSystem he
  exact ⟨g, hg, hc, hd.lift_subsystem (milnerRecMinSystem_isSubsystem_milnerRecSystem A)⟩

/-- Closed guarded normal form in `milnerRecSystem A`. -/
theorem exists_isGuarded_isClosed_derivable_milnerRecSystem {A : Type u}
    {e : RecExpr A} (he : e.IsClosed) :
    ∃ g : RecExpr A, g.IsGuarded ∧ g.IsClosed ∧ Derivable (milnerRecSystem A) e g :=
  exists_isGuarded_isClosedAt_derivable_milnerRecSystem he

end SubstitutionAdmissibility

/-! ### 2. Finite Guarded Equation Systems and Provable Satisfaction -/

section GuardedSystems

/-- Evaluation substitution for a tuple `sol : Fin n → RecExpr A`: maps unknown index `k < n` to
`sol ⟨k, hk⟩` and free parameter index `k ≥ n` to `.var (k - n)`. -/
@[expose] def evalSubst {A : Type u} {n : Nat} (sol : Fin n → RecExpr A) (k : Nat) : RecExpr A :=
  if h : k < n then sol ⟨k, h⟩ else .var (k - n)

lemma evalSubst_def {A : Type u} {n : Nat} (sol : Fin n → RecExpr A) (k : Nat) :
    evalSubst sol k = if h : k < n then sol ⟨k, h⟩ else .var (k - n) := rfl

@[simp, grind =] theorem evalSubst_lt {A : Type u} {n : Nat} (sol : Fin n → RecExpr A)
    {k : Nat} (hk : k < n) : evalSubst sol k = sol ⟨k, hk⟩ :=
  dite_eq_left hk

@[simp, grind =] theorem evalSubst_ge {A : Type u} {n : Nat} (sol : Fin n → RecExpr A)
    {k : Nat} (hk : n ≤ k) : evalSubst sol k = .var (k - n) :=
  dite_eq_right (Nat.not_lt.mpr hk)

@[grind =] theorem evalSubst_fin {A : Type u} {n : Nat} (sol : Fin n → RecExpr A)
    (i : Fin n) : evalSubst sol i.val = sol i :=
  dite_eq_left i.isLt

@[grind =] theorem evalSubst_add {A : Type u} {n : Nat} (sol : Fin n → RecExpr A)
    (k : Nat) : evalSubst sol (n + k) = .var k := by
  rw [evalSubst_ge sol (Nat.le_add_right n k), Nat.add_sub_cancel_left]

@[grind =] theorem evalSubst_zero_succ {A : Type u} {n : Nat}
    (sol : Fin (n + 1) → RecExpr A) : evalSubst sol 0 = sol 0 :=
  dite_eq_left (Nat.zero_lt_succ n)

@[simp, grind =] theorem evalSubst_succ_succ {A : Type u} {n : Nat}
    (sol : Fin (n + 1) → RecExpr A) (k : Nat) :
    evalSubst sol (k + 1) = evalSubst (fun j : Fin n ↦ sol j.succ) k := by
  by_cases h : k < n
  · have h' : k + 1 < n + 1 := Nat.succ_lt_succ h
    rw [evalSubst_lt sol h', evalSubst_lt _ h]
    rfl
  · have hge : n ≤ k := Nat.not_lt.mp h
    rw [evalSubst_ge sol (Nat.succ_le_succ hge), evalSubst_ge _ hge]
    simp [Nat.succ_sub_succ]

theorem subst_evalSubst_fin1 {A : Type u} (sol : Fin 1 → RecExpr A) (e : RecExpr A) :
    e.subst (evalSubst sol) = e.subst0 (sol 0) := by
  rw [RecExpr.subst0_def]
  congr 1
  funext k
  cases k with
  | zero => exact evalSubst_zero_succ sol
  | succ j =>
    rw [evalSubst_ge sol (Nat.succ_le_succ (Nat.zero_le j))]
    simp

theorem subst_evalSubst_cons {A : Type u} {n : Nat} (sol : Fin (n + 1) → RecExpr A)
    (e : RecExpr A) :
    (e.subst (liftSubst (evalSubst (fun j : Fin n ↦ sol j.succ)))).subst0 (sol 0) =
      e.subst (evalSubst sol) := by
  rw [RecExpr.subst0_def, RecExpr.subst_subst]
  congr 1
  funext k
  cases k with
  | zero => simp
  | succ j =>
    rw [liftSubst_succ, ← RecExpr.subst0_def, RecExpr.subst0_rename_succ, evalSubst_succ_succ]

theorem isClosedAt_subst_evalSubst {A : Type u} {n d : Nat} {sol : Fin n → RecExpr A}
    (hsol : ∀ i : Fin n, (sol i).IsClosedAt d) {e : RecExpr A} (he : e.IsClosedAt (n + d)) :
    (e.subst (evalSubst sol)).IsClosedAt d := by
  refine RecExpr.isClosedAt_subst ?_ he
  intro k hk
  by_cases hlt : k < n
  · rw [evalSubst_lt sol hlt]
    exact hsol ⟨k, hlt⟩
  · rw [evalSubst_ge sol (Nat.not_lt.mp hlt)]
    change k - n < d
    omega

/-- A finite system `sys : Fin n → RecExpr A` is guarded when every unknown `j : Fin n` is
guarded in every right-hand side `sys i`. -/
@[expose] def IsGuardedSystem {A : Type u} {n : Nat} (sys : Fin n → RecExpr A) : Prop :=
  ∀ i j : Fin n, (sys i).IsGuardedAt j.val

lemma isGuardedSystem_def {A : Type u} {n : Nat} (sys : Fin n → RecExpr A) :
    IsGuardedSystem sys = ∀ i j : Fin n, (sys i).IsGuardedAt j.val := rfl

lemma isGuardedSystem_iff {A : Type u} {n : Nat} {sys : Fin n → RecExpr A} :
    IsGuardedSystem sys ↔ ∀ i j : Fin n, (sys i).IsGuardedAt j.val := Iff.rfl

instance instDecidableIsGuardedSystem {A : Type u} {n : Nat} (sys : Fin n → RecExpr A) :
    Decidable (IsGuardedSystem sys) :=
  inferInstanceAs (Decidable (∀ i j : Fin n, (sys i).IsGuardedAt j.val))

/-- A finite system `sys : Fin n → RecExpr A` is closed at parameter level `d` when every
right-hand side has all free variables strictly below `n + d`. -/
@[expose] def IsClosedSystemAt {A : Type u} {n : Nat} (d : Nat)
    (sys : Fin n → RecExpr A) : Prop :=
  ∀ i : Fin n, (sys i).IsClosedAt (n + d)

lemma isClosedSystemAt_def {A : Type u} {n : Nat} (d : Nat) (sys : Fin n → RecExpr A) :
    IsClosedSystemAt d sys = ∀ i : Fin n, (sys i).IsClosedAt (n + d) := rfl

lemma isClosedSystemAt_iff {A : Type u} {n : Nat} {d : Nat} {sys : Fin n → RecExpr A} :
    IsClosedSystemAt d sys ↔ ∀ i : Fin n, (sys i).IsClosedAt (n + d) := Iff.rfl

instance instDecidableIsClosedSystemAt {A : Type u} {n : Nat} (d : Nat)
    (sys : Fin n → RecExpr A) : Decidable (IsClosedSystemAt d sys) :=
  inferInstanceAs (Decidable (∀ i : Fin n, (sys i).IsClosedAt (n + d)))

/-- A finite system `sys : Fin n → RecExpr A` is closed when it contains no free parameter
variables outside the `n` unknowns (`IsClosedSystemAt 0 sys`). -/
@[expose] def IsClosedSystem {A : Type u} {n : Nat} (sys : Fin n → RecExpr A) : Prop :=
  IsClosedSystemAt 0 sys

lemma isClosedSystem_def {A : Type u} {n : Nat} (sys : Fin n → RecExpr A) :
    IsClosedSystem sys = IsClosedSystemAt 0 sys := rfl

lemma isClosedSystem_iff {A : Type u} {n : Nat} {sys : Fin n → RecExpr A} :
    IsClosedSystem sys ↔ ∀ i : Fin n, (sys i).IsClosedAt n := by
  simp [IsClosedSystem, IsClosedSystemAt]

instance instDecidableIsClosedSystem {A : Type u} {n : Nat} (sys : Fin n → RecExpr A) :
    Decidable (IsClosedSystem sys) :=
  instDecidableIsClosedSystemAt 0 sys

/-- A tuple `sol : Fin n → RecExpr A` provably satisfies `sys : Fin n → RecExpr A` in an
equational calculus `S` when `S ⊢ sol i = (sys i).subst (evalSubst sol)` for every `i`. -/
@[expose] def ProvablySatisfies {A : Type u} {n : Nat} (S : EquationalCalculus (RecExpr A))
    (sys : Fin n → RecExpr A) (sol : Fin n → RecExpr A) : Prop :=
  ∀ i : Fin n, Derivable S (sol i) ((sys i).subst (evalSubst sol))

lemma provablySatisfies_def {A : Type u} {n : Nat} (S : EquationalCalculus (RecExpr A))
    (sys sol : Fin n → RecExpr A) :
    ProvablySatisfies S sys sol =
      ∀ i : Fin n, Derivable S (sol i) ((sys i).subst (evalSubst sol)) := rfl

lemma provablySatisfies_iff {A : Type u} {n : Nat} {S : EquationalCalculus (RecExpr A)}
    {sys sol : Fin n → RecExpr A} :
    ProvablySatisfies S sys sol ↔
      ∀ i : Fin n, Derivable S (sol i) ((sys i).subst (evalSubst sol)) := Iff.rfl

theorem ProvablySatisfies.lift_subsystem {A : Type u} {n : Nat}
    {S₁ S₂ : EquationalCalculus (RecExpr A)} {sys sol : Fin n → RecExpr A}
    (hsub : IsSubsystem S₁ S₂) (hsat : ProvablySatisfies S₁ sys sol) :
    ProvablySatisfies S₂ sys sol :=
  fun i ↦ (hsat i).lift_subsystem hsub

theorem ProvablySatisfies.congr_min {A : Type u} {n : Nat}
    {sys sol₁ sol₂ : Fin n → RecExpr A}
    (heq : ∀ i : Fin n, Derivable (milnerRecMinSystem A) (sol₁ i) (sol₂ i))
    (hsat : ProvablySatisfies (milnerRecMinSystem A) sys sol₁) :
    ProvablySatisfies (milnerRecMinSystem A) sys sol₂ := by
  intro i
  have hsub : ∀ k, Derivable (milnerRecMinSystem A) (evalSubst sol₁ k) (evalSubst sol₂ k) := by
    intro k
    by_cases hlt : k < n
    · rw [evalSubst_lt sol₁ hlt, evalSubst_lt sol₂ hlt]
      exact heq ⟨k, hlt⟩
    · rw [evalSubst_ge sol₁ (Nat.not_lt.mp hlt), evalSubst_ge sol₂ (Nat.not_lt.mp hlt)]
      exact deriv_min_refl _
  exact deriv_min_trans (deriv_min_symm (heq i))
    (deriv_min_trans (hsat i) (derivable_milnerRecMinSystem_subst_congr hsub (sys i)))

theorem ProvablySatisfies.congr {A : Type u} {n : Nat}
    {sys sol₁ sol₂ : Fin n → RecExpr A}
    (heq : ∀ i : Fin n, Derivable (milnerRecSystem A) (sol₁ i) (sol₂ i))
    (hsat : ProvablySatisfies (milnerRecSystem A) sys sol₁) :
    ProvablySatisfies (milnerRecSystem A) sys sol₂ := by
  intro i
  have hsub : ∀ k, Derivable (milnerRecSystem A) (evalSubst sol₁ k) (evalSubst sol₂ k) := by
    intro k
    by_cases hlt : k < n
    · rw [evalSubst_lt sol₁ hlt, evalSubst_lt sol₂ hlt]
      exact heq ⟨k, hlt⟩
    · rw [evalSubst_ge sol₁ (Nat.not_lt.mp hlt), evalSubst_ge sol₂ (Nat.not_lt.mp hlt)]
      exact deriv_sys_refl _
  exact deriv_sys_trans (deriv_sys_symm (heq i))
    (deriv_sys_trans (hsat i) (derivable_milnerRecSystem_subst_congr hsub (sys i)))

end GuardedSystems

/-! ### 3. Inductive Gaussian/Arden Elimination and Unique Solution of Guarded Equations -/

section UniqueSolution

/-- One step of Gaussian/Arden elimination: solve unknown `0` by `μ. (sys 0)` and substitute it
into the remaining `n` equations. -/
@[expose] def elimHead {A : Type u} {n : Nat} (sys : Fin (n + 1) → RecExpr A) :
    Fin n → RecExpr A :=
  fun i ↦ (sys i.succ).subst0 (.mu (sys 0))

lemma elimHead_def {A : Type u} {n : Nat} (sys : Fin (n + 1) → RecExpr A) :
    elimHead sys = fun i ↦ (sys i.succ).subst0 (.mu (sys 0)) := rfl

@[simp, grind =] theorem elimHead_apply {A : Type u} {n : Nat}
    (sys : Fin (n + 1) → RecExpr A) (i : Fin n) :
    elimHead sys i = (sys i.succ).subst0 (.mu (sys 0)) := rfl

theorem isGuardedSystem_elimHead {A : Type u} {n : Nat} {sys : Fin (n + 1) → RecExpr A}
    (hsys : IsGuardedSystem sys) : IsGuardedSystem (elimHead sys) := by
  intro i j
  rw [elimHead_apply, RecExpr.subst0_def]
  refine RecExpr.isGuardedAt_subst (i := j.val + 1) ?_ (hsys i.succ j.succ)
  intro m hm
  cases m with
  | zero =>
    rw [RecExpr.isGuardedAt_mu]
    exact hsys 0 j.succ
  | succ r =>
    rw [RecExpr.isGuardedAt_var]
    intro hr
    exact hm (congrArg Nat.succ hr)

theorem isGuarded_elimHead {A : Type u} {n : Nat} {sys : Fin (n + 1) → RecExpr A}
    (hguard0 : (sys 0).IsGuardedAt 0) (hG : ∀ i : Fin (n + 1), (sys i).IsGuarded)
    (i : Fin n) : (elimHead sys i).IsGuarded :=
  RecExpr.isGuarded_subst0 ((RecExpr.isGuarded_mu (sys 0)).mpr ⟨hguard0, hG 0⟩) (hG i.succ)

theorem isClosedSystemAt_elimHead {A : Type u} {n d : Nat} {sys : Fin (n + 1) → RecExpr A}
    (hclosed : IsClosedSystemAt d sys) : IsClosedSystemAt d (elimHead sys) := by
  intro i
  rw [elimHead_apply]
  have h0 : (RecExpr.mu (sys 0)).IsClosedAt (n + d) := by
    rw [RecExpr.isClosedAt_mu]
    have hc := hclosed 0
    rwa [Nat.succ_add] at hc
  have hi : (sys i.succ).IsClosedAt (n + d + 1) := by
    have hc := hclosed i.succ
    rwa [Nat.succ_add] at hc
  exact RecExpr.isClosedAt_subst0 h0 hi

theorem isClosedSystem_elimHead {A : Type u} {n : Nat} {sys : Fin (n + 1) → RecExpr A}
    (hclosed : IsClosedSystem sys) : IsClosedSystem (elimHead sys) :=
  isClosedSystemAt_elimHead hclosed

/-- Canonical syntactic solution of a finite equation system constructed by inductive
Gaussian/Arden elimination. -/
@[expose] def solveSystem {A : Type u} : {n : Nat} → (Fin n → RecExpr A) → Fin n → RecExpr A
  | 0, _ => Fin.elim0
  | _ + 1, sys =>
    let sol' := solveSystem (elimHead sys)
    Fin.cases ((RecExpr.mu (sys 0)).subst (evalSubst sol')) sol'

lemma solveSystem_def {A : Type u} {n : Nat} (sys : Fin (n + 1) → RecExpr A) :
    solveSystem sys =
      Fin.cases ((RecExpr.mu (sys 0)).subst (evalSubst (solveSystem (elimHead sys))))
        (solveSystem (elimHead sys)) := rfl

@[simp] theorem solveSystem_zero {A : Type u} (sys : Fin 0 → RecExpr A) (i : Fin 0) :
    solveSystem sys i = Fin.elim0 i := rfl

@[simp, grind =] theorem solveSystem_succ_zero {A : Type u} {n : Nat}
    (sys : Fin (n + 1) → RecExpr A) :
    solveSystem sys 0 = (RecExpr.mu (sys 0)).subst (evalSubst (solveSystem (elimHead sys))) := rfl

@[simp, grind =] theorem solveSystem_succ_succ {A : Type u} {n : Nat}
    (sys : Fin (n + 1) → RecExpr A) (i : Fin n) :
    solveSystem sys i.succ = solveSystem (elimHead sys) i := rfl

/-- Every finite equation system is provably satisfied by its canonical solution `solveSystem sys`
already in `milnerRecMinSystem A`. -/
theorem solveSystem_provablySatisfies_min {A : Type u} :
    ∀ {n : Nat} (sys : Fin n → RecExpr A),
      ProvablySatisfies (milnerRecMinSystem A) sys (solveSystem sys)
  | 0, _ => fun i ↦ Fin.elim0 i
  | n + 1, sys => by
    let sol' := solveSystem (elimHead sys)
    have ih : ProvablySatisfies (milnerRecMinSystem A) (elimHead sys) sol' :=
      solveSystem_provablySatisfies_min (elimHead sys)
    have htail : (fun j : Fin n ↦ solveSystem sys j.succ) = sol' := rfl
    intro i
    refine Fin.cases ?_ ?_ i
    · have h0eq : solveSystem sys 0 = .mu ((sys 0).subst (liftSubst (evalSubst sol'))) := rfl
      have hsub :
          ((sys 0).subst (liftSubst (evalSubst sol'))).subst0 (solveSystem sys 0) =
            (sys 0).subst (evalSubst (solveSystem sys)) := by
        simpa [htail] using subst_evalSubst_cons (solveSystem sys) (sys 0)
      rw [← hsub, h0eq]
      exact deriv_min_mu_unfold ((sys 0).subst (liftSubst (evalSubst sol')))
    · intro j
      have hj := ih j
      rw [elimHead_apply, ← RecExpr.subst_subst0] at hj
      have hsub :
          ((sys j.succ).subst (liftSubst (evalSubst sol'))).subst0
              ((RecExpr.mu (sys 0)).subst (evalSubst sol')) =
            (sys j.succ).subst (evalSubst (solveSystem sys)) := by
        simpa [htail, solveSystem_succ_zero] using
          subst_evalSubst_cons (solveSystem sys) (sys j.succ)
      rw [solveSystem_succ_succ, ← hsub]
      exact hj

/-- Every finite equation system is provably satisfied by `solveSystem sys` in
`milnerRecSystem A`. -/
theorem solveSystem_provablySatisfies {A : Type u} {n : Nat} (sys : Fin n → RecExpr A) :
    ProvablySatisfies (milnerRecSystem A) sys (solveSystem sys) :=
  (solveSystem_provablySatisfies_min sys).lift_subsystem
    (milnerRecMinSystem_isSubsystem_milnerRecSystem A)

theorem solveSystem_isGuarded {A : Type u} :
    ∀ {n : Nat} {sys : Fin n → RecExpr A},
      IsGuardedSystem sys → (∀ i : Fin n, (sys i).IsGuarded) →
        ∀ i : Fin n, (solveSystem sys i).IsGuarded
  | 0, _, _, _, i => Fin.elim0 i
  | n + 1, sys, hsys, hG, i => by
    have ih := solveSystem_isGuarded (isGuardedSystem_elimHead hsys)
      (isGuarded_elimHead (hsys 0 0) hG)
    refine Fin.cases ?_ ?_ i
    · rw [solveSystem_succ_zero]
      refine RecExpr.isGuarded_subst ?_ ((RecExpr.isGuarded_mu (sys 0)).mpr ⟨hsys 0 0, hG 0⟩)
      intro k
      by_cases hlt : k < n
      · rw [evalSubst_lt _ hlt]; exact ih ⟨k, hlt⟩
      · rw [evalSubst_ge _ (Nat.not_lt.mp hlt)]; trivial
    · intro j
      rw [solveSystem_succ_succ]
      exact ih j

theorem solveSystem_isClosedAt {A : Type u} :
    ∀ {n d : Nat} {sys : Fin n → RecExpr A},
      IsClosedSystemAt d sys → ∀ i : Fin n, (solveSystem sys i).IsClosedAt d
  | 0, _, _, _, i => Fin.elim0 i
  | n + 1, d, sys, hclosed, i => by
    have ih := solveSystem_isClosedAt (isClosedSystemAt_elimHead hclosed)
    refine Fin.cases ?_ ?_ i
    · rw [solveSystem_succ_zero]
      have hmu : (RecExpr.mu (sys 0)).IsClosedAt (n + d) := by
        rw [RecExpr.isClosedAt_mu]
        have hc := hclosed 0
        rwa [Nat.succ_add] at hc
      exact isClosedAt_subst_evalSubst ih hmu
    · intro j
      rw [solveSystem_succ_succ]
      exact ih j

theorem solveSystem_isClosed {A : Type u} {n : Nat} {sys : Fin n → RecExpr A}
    (hclosed : IsClosedSystem sys) (i : Fin n) : (solveSystem sys i).IsClosed :=
  solveSystem_isClosedAt hclosed i

/-- **Milner's Unique Solution Theorem (canonical form)** (Milner 1984, Theorems 4.3 and 5.7):
every solution vector provably satisfying a guarded finite equation system in
`milnerRecSystem A` is provably equal componentwise to `solveSystem sys`. -/
theorem derivable_milnerRecSystem_eq_solveSystem {A : Type u} :
    ∀ {n : Nat} {sys sol : Fin n → RecExpr A},
      IsGuardedSystem sys →
      ProvablySatisfies (milnerRecSystem A) sys sol →
      ∀ i : Fin n, Derivable (milnerRecSystem A) (sol i) (solveSystem sys i)
  | 0, _, _, _, _, i => Fin.elim0 i
  | n + 1, sys, sol, hsys, hsat, i => by
    let sol' : Fin n → RecExpr A := fun j ↦ sol j.succ
    let G : RecExpr A := .mu (sys 0)
    have h0_eq : Derivable (milnerRecSystem A) (sol 0) (G.subst (evalSubst sol')) := by
      have hguard : ((sys 0).subst (liftSubst (evalSubst sol'))).IsGuardedAt 0 :=
        isGuardedAt_zero_subst_liftSubst (hsys 0 0) (evalSubst sol')
      have hprem : Derivable (milnerRecSystem A) (sol 0)
          (((sys 0).subst (liftSubst (evalSubst sol'))).subst0 (sol 0)) := by
        rw [subst_evalSubst_cons sol (sys 0)]
        exact hsat 0
      rw [show G.subst (evalSubst sol') = .mu ((sys 0).subst (liftSubst (evalSubst sol'))) from rfl]
      exact deriv_sys_uniqueFix hguard hprem
    have hsat' : ProvablySatisfies (milnerRecSystem A) (elimHead sys) sol' := by
      intro j
      rw [elimHead_apply, ← RecExpr.subst_subst0]
      have hstep1 : Derivable (milnerRecSystem A) (sol j.succ)
          (((sys j.succ).subst (liftSubst (evalSubst sol'))).subst0 (sol 0)) := by
        rw [subst_evalSubst_cons sol (sys j.succ)]
        exact hsat j.succ
      have hstep2 := derivable_milnerRecSystem_subst0_congr h0_eq
        ((sys j.succ).subst (liftSubst (evalSubst sol')))
      exact deriv_sys_trans hstep1 hstep2
    have ih : ∀ j : Fin n,
        Derivable (milnerRecSystem A) (sol' j) (solveSystem (elimHead sys) j) :=
      derivable_milnerRecSystem_eq_solveSystem (isGuardedSystem_elimHead hsys) hsat'
    refine Fin.cases ?_ ?_ i
    · rw [solveSystem_succ_zero]
      have hsub : ∀ k, Derivable (milnerRecSystem A)
          (evalSubst sol' k) (evalSubst (solveSystem (elimHead sys)) k) := by
        intro k
        by_cases hlt : k < n
        · rw [evalSubst_lt _ hlt, evalSubst_lt _ hlt]
          exact ih ⟨k, hlt⟩
        · rw [evalSubst_ge _ (Nat.not_lt.mp hlt), evalSubst_ge _ (Nat.not_lt.mp hlt)]
          exact deriv_sys_refl _
      exact deriv_sys_trans h0_eq (derivable_milnerRecSystem_subst_congr hsub G)
    · intro j
      rw [solveSystem_succ_succ]
      exact ih j

/-- **Milner's Unique Solution of Guarded Equations Theorem** (Milner 1984, Theorems 4.3 and 5.7):
any two solution vectors provably satisfying the same guarded finite equation system in
`milnerRecSystem A` are provably equal componentwise. -/
theorem derivable_milnerRecSystem_unique_solution {A : Type u} {n : Nat}
    {sys sol₁ sol₂ : Fin n → RecExpr A}
    (hsys : IsGuardedSystem sys)
    (hsat₁ : ProvablySatisfies (milnerRecSystem A) sys sol₁)
    (hsat₂ : ProvablySatisfies (milnerRecSystem A) sys sol₂)
    (i : Fin n) :
    Derivable (milnerRecSystem A) (sol₁ i) (sol₂ i) :=
  deriv_sys_trans
    (derivable_milnerRecSystem_eq_solveSystem hsys hsat₁ i)
    (deriv_sys_symm (derivable_milnerRecSystem_eq_solveSystem hsys hsat₂ i))

/-- Componentwise expression-level form of Milner's Unique Solution Theorem: any two expressions
provably satisfying the same guarded finite equation system at index `i₀` are provably equal. -/
theorem derivable_milnerRecSystem_unique_solution_at {A : Type u} {n : Nat}
    {sys : Fin n → RecExpr A} {i₀ : Fin n} {e₁ e₂ : RecExpr A}
    (hsys : IsGuardedSystem sys)
    (h₁ : ∃ sol₁ : Fin n → RecExpr A,
      sol₁ i₀ = e₁ ∧ ProvablySatisfies (milnerRecSystem A) sys sol₁)
    (h₂ : ∃ sol₂ : Fin n → RecExpr A,
      sol₂ i₀ = e₂ ∧ ProvablySatisfies (milnerRecSystem A) sys sol₂) :
    Derivable (milnerRecSystem A) e₁ e₂ := by
  rcases h₁ with ⟨sol₁, rfl, hsat₁⟩
  rcases h₂ with ⟨sol₂, rfl, hsat₂⟩
  exact derivable_milnerRecSystem_unique_solution hsys hsat₁ hsat₂ i₀

/-- Semantic consequence via soundness: any two solutions provably satisfying the same guarded
finite equation system in `milnerRecSystem A` are open-bisimilar. -/
theorem openBisim_unique_solution_of_isGuardedSystem {A : Type u} {n : Nat}
    {sys sol₁ sol₂ : Fin n → RecExpr A}
    (hsys : IsGuardedSystem sys)
    (hsat₁ : ProvablySatisfies (milnerRecSystem A) sys sol₁)
    (hsat₂ : ProvablySatisfies (milnerRecSystem A) sys sol₂)
    (i : Fin n) :
    OpenBisim (sol₁ i) (sol₂ i) :=
  (isSoundFor_iff.mp (milnerRecSystem_isSoundFor_openBisim A)) (sol₁ i) (sol₂ i)
    (derivable_milnerRecSystem_unique_solution hsys hsat₁ hsat₂ i)

end UniqueSolution

/-! ### 4. Hypothesis-Sharpness Witness -/

section Witnesses

private theorem exists_unguarded_system_nonunique_solutions :
    ∃ (sys sol₁ sol₂ : Fin 1 → RecExpr Bool),
      ¬ IsGuardedSystem sys ∧
      ProvablySatisfies (milnerRecSystem Bool) sys sol₁ ∧
      ProvablySatisfies (milnerRecSystem Bool) sys sol₂ ∧
      ¬ Derivable (milnerRecSystem Bool) (sol₁ 0) (sol₂ 0) := by
  let sys : Fin 1 → RecExpr Bool := fun _ ↦ .var 0
  let sol₁ : Fin 1 → RecExpr Bool := fun _ ↦ .nil
  let sol₂ : Fin 1 → RecExpr Bool := fun _ ↦ .pre true .nil
  refine ⟨sys, sol₁, sol₂, ?_, ?_, ?_, ?_⟩
  · intro hguard
    exact hguard 0 0 rfl
  · intro i
    rw [Fin.eq_zero i]
    exact deriv_sys_refl .nil
  · intro i
    rw [Fin.eq_zero i]
    exact deriv_sys_refl (.pre true .nil)
  · intro hder
    have hbis := closedBisim_of_derivable_milnerRecSystem
      RecExpr.isClosed_nil ((RecExpr.isClosed_pre_iff true .nil).mpr RecExpr.isClosed_nil) hder
    obtain ⟨q, hq, _⟩ := hbis.symm.step (Step.pre true .nil)
    cases hq

end Witnesses

end ProofTheory.EquationalSystem

end PaperLib
