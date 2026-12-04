/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.LambdaCalculus.IdealizedParallelAlgol.Typing
public import Mathlib.Logic.Relation

/-!
# Operational Semantics, Subject Reduction, and Observational Equivalence

This module defines the small-step operational semantics for Idealized Parallel Algol
($\mathsf{IA}_{\parallel}$) and its fragments ($\mathsf{PCF}$, $\mathsf{PCF}_{\parallel}$, and
$\mathsf{IA}$), together with store agreement, well-typed runtime configurations, subject reduction,
fragment closure, determinism of $\mathsf{PCF}$, divergence of $\bot_A$, observational
equivalence, and the full abstraction predicate.

## Main definitions

- `IdealizedParallelAlgol.Store`, `IdealizedParallelAlgol.Config`,
  `IdealizedParallelAlgol.StoreAgree`, `IdealizedParallelAlgol.WellTypedConfig`: runtime stores,
  configurations, domain agreement with store typings, and well-typed configurations.
- `IdealizedParallelAlgol.Step`, `IdealizedParallelAlgol.StepStar`,
  `IdealizedParallelAlgol.Converges`: small-step reduction, its reflexive-transitive closure, and
  ground-value convergence from the empty store.
- `IdealizedParallelAlgol.ObsEquiv`, `IdealizedParallelAlgol.IsFullyAbstract`: contextual
  observational equivalence and full abstraction.

## Main results

- `IdealizedParallelAlgol.Step.keys_eq`, `IdealizedParallelAlgol.StepStar.keys_eq`,
  `IdealizedParallelAlgol.Step.not_of_isValue`, `IdealizedParallelAlgol.StepStar.eq_of_isValue`:
  domain invariance and value irreducibility.
- `IdealizedParallelAlgol.Step.preservation`, `IdealizedParallelAlgol.StepStar.preservation`:
  subject reduction for single and multi-step execution.
- `IdealizedParallelAlgol.Step.inRuntimeFragment`, `IdealizedParallelAlgol.Step.pure_store_empty`,
  `IdealizedParallelAlgol.Step.deterministic_of_pcf`,
  `IdealizedParallelAlgol.StepStar.eq_value_of_pcf`, `IdealizedParallelAlgol.not_converges_bot`:
  fragment closure, store purity, determinism of the pure sequential fragment, and non-termination
  of `Term.bot`.
- `IdealizedParallelAlgol.obsEquiv_equivalence`, `IdealizedParallelAlgol.ObsEquiv.congruence`,
  `IdealizedParallelAlgol.ObsEquiv.anti_mono`: equivalence, congruence, and fragment
  anti-monotonicity of observational equivalence.

## References

- D. R. Ghica and A. S. Murawski, *Angelic semantics of fine-grained concurrency*, Annals of Pure
  and Applied Logic 151 (2008), 89--114, `doi:10.1016/j.apal.2007.10.005`.
- S. Brookes, *The Essence of Parallel Algol*, Information and Computation 179 (2002), 118--149,
  `doi:10.1006/inco.2002.2995`.
-/

namespace IdealizedParallelAlgol

public section

/-! ### Runtime stores, configurations, and store agreement -/

/-- Finite runtime store mapping allocated memory locations to natural-number contents. -/
abbrev Store : Type := Finmap (fun _ : ℕ ↦ ℕ)

/-- Runtime machine configuration consisting of a term and a finite store. -/
abbrev Config : Type := Term × Store

/-- Domain agreement between a store typing `S` and a runtime store `s`. -/
@[expose] def StoreAgree (S : StoreCtx) (s : Store) : Prop :=
  S.keys = s.keys

/-- Characterization of `StoreAgree S s` as key-set equality. -/
lemma storeAgree_def (S : StoreCtx) (s : Store) : StoreAgree S s ↔ S.keys = s.keys :=
  Iff.rfl

/-- The empty store typing agrees with the empty runtime store. -/
lemma storeAgree_empty : StoreAgree ∅ ∅ := rfl

/-- Domain agreement identifies membership in `S.keys` and `s.keys`. -/
lemma StoreAgree.mem_keys_iff {S : StoreCtx} {s : Store} (h : StoreAgree S s) (ℓ : ℕ) :
    ℓ ∈ S.keys ↔ ℓ ∈ s.keys := by
  rw [h]

private lemma finmap_keys_insert {β : ℕ → Type} (ℓ : ℕ) (v : β ℓ) (m : Finmap β) :
    (m.insert ℓ v).keys = insert ℓ m.keys := by
  ext x
  simp [Finmap.mem_keys, Finmap.mem_insert]

/-- Simultaneous insertion at location `ℓ` preserves store domain agreement. -/
lemma StoreAgree.insert {S : StoreCtx} {s : Store} (h : StoreAgree S s)
    (ℓ : ℕ) (τ : LocTy) (n : ℕ) : StoreAgree (S.insert ℓ τ) (s.insert ℓ n) := by
  rw [storeAgree_def, finmap_keys_insert, finmap_keys_insert, h]

/-- Updating an existing runtime location preserves store domain agreement. -/
lemma StoreAgree.update {S : StoreCtx} {s : Store} (h : StoreAgree S s)
    {ℓ : ℕ} (hℓ : ℓ ∈ s.keys) (n : ℕ) : StoreAgree S (s.insert ℓ n) := by
  rw [storeAgree_def, finmap_keys_insert, Finset.insert_eq_of_mem hℓ]
  exact h

/-- A runtime configuration `cfg = (M, s)` is well-typed at type `A` under store typing `S` if
`M` is closed and has type `A` under `S`, and `s` agrees in domain with `S`. -/
@[expose] def WellTypedConfig (S : StoreCtx) (cfg : Config) (A : Ty) : Prop :=
  HasType S [] cfg.1 A ∧ StoreAgree S cfg.2

/-- Characterization of `WellTypedConfig S cfg A`. -/
@[simp] lemma wellTypedConfig_iff (S : StoreCtx) (cfg : Config) (A : Ty) :
    WellTypedConfig S cfg A ↔ HasType S [] cfg.1 A ∧ StoreAgree S cfg.2 :=
  Iff.rfl

/-! ### Small-step operational semantics -/

/-- Small-step operational semantics `Step cfg cfg'` for Idealized Parallel Algol. -/
inductive Step : Config → Config → Prop
  | beta {A M N s} :
      Step ⟨.app (.lam A M) N, s⟩ ⟨M.subst0 N, s⟩
  | seq_skip {N s} :
      Step ⟨.seq .skip N, s⟩ ⟨N, s⟩
  | ite_tt {N₁ N₂ s} :
      Step ⟨.ite .tt N₁ N₂, s⟩ ⟨N₁, s⟩
  | ite_ff {N₁ N₂ s} :
      Step ⟨.ite .ff N₁ N₂, s⟩ ⟨N₂, s⟩
  | succ_nat {n s} :
      Step ⟨.succ (.natLit n), s⟩ ⟨.natLit (n + 1), s⟩
  | pred_zero {s} :
      Step ⟨.pred (.natLit 0), s⟩ ⟨.natLit 0, s⟩
  | pred_succ {n s} :
      Step ⟨.pred (.natLit (n + 1)), s⟩ ⟨.natLit n, s⟩
  | iszero_zero {s} :
      Step ⟨.iszero (.natLit 0), s⟩ ⟨.tt, s⟩
  | iszero_succ {n s} :
      Step ⟨.iszero (.natLit (n + 1)), s⟩ ⟨.ff, s⟩
  | fix_unfold {M s} :
      Step ⟨.fix M, s⟩ ⟨.app M (.fix M), s⟩
  | letIn_val {v M s} :
      v.IsValue → Step ⟨.letIn v M, s⟩ ⟨M.subst0 v, s⟩
  | newref_val {n v s} :
      v.IsValue → Step ⟨.newref n v, s⟩ ⟨v, s⟩
  | newsem_val {n v s} :
      v.IsValue → Step ⟨.newsem n v, s⟩ ⟨v, s⟩
  | assign_mkvar {M N n s} :
      Step ⟨.assign (.mkvar M N) (.natLit n), s⟩ ⟨.app M (.natLit n), s⟩
  | deref_mkvar {M N s} :
      Step ⟨.deref (.mkvar M N), s⟩ ⟨N, s⟩
  | grab_mksem {M N s} :
      Step ⟨.grab (.mksem M N), s⟩ ⟨M, s⟩
  | release_mksem {M N s} :
      Step ⟨.release (.mksem M N), s⟩ ⟨N, s⟩
  | deref_loc {ℓ n s} :
      s.lookup ℓ = some n → Step ⟨.deref (.loc ℓ), s⟩ ⟨.natLit n, s⟩
  | assign_loc {ℓ n s} :
      ℓ ∈ s.keys → Step ⟨.assign (.loc ℓ) (.natLit n), s⟩ ⟨.skip, s.insert ℓ n⟩
  | grab_loc {ℓ s} :
      s.lookup ℓ = some 0 → Step ⟨.grab (.loc ℓ), s⟩ ⟨.skip, s.insert ℓ 1⟩
  | release_loc {ℓ n s} :
      s.lookup ℓ = some n → 0 < n → Step ⟨.release (.loc ℓ), s⟩ ⟨.skip, s.insert ℓ 0⟩
  | plet_val {v₁ v₂ M s} :
      v₁.IsValue → v₂.IsValue → Step ⟨.plet v₁ v₂ M, s⟩ ⟨M.subst01 v₁ v₂, s⟩
  | app_fun {M M' N s s'} :
      Step ⟨M, s⟩ ⟨M', s'⟩ → Step ⟨.app M N, s⟩ ⟨.app M' N, s'⟩
  | seq_left {M M' N s s'} :
      Step ⟨M, s⟩ ⟨M', s'⟩ → Step ⟨.seq M N, s⟩ ⟨.seq M' N, s'⟩
  | ite_cond {M M' N₁ N₂ s s'} :
      Step ⟨M, s⟩ ⟨M', s'⟩ → Step ⟨.ite M N₁ N₂, s⟩ ⟨.ite M' N₁ N₂, s'⟩
  | succ_arg {M M' s s'} :
      Step ⟨M, s⟩ ⟨M', s'⟩ → Step ⟨.succ M, s⟩ ⟨.succ M', s'⟩
  | pred_arg {M M' s s'} :
      Step ⟨M, s⟩ ⟨M', s'⟩ → Step ⟨.pred M, s⟩ ⟨.pred M', s'⟩
  | iszero_arg {M M' s s'} :
      Step ⟨M, s⟩ ⟨M', s'⟩ → Step ⟨.iszero M, s⟩ ⟨.iszero M', s'⟩
  | deref_arg {M M' s s'} :
      Step ⟨M, s⟩ ⟨M', s'⟩ → Step ⟨.deref M, s⟩ ⟨.deref M', s'⟩
  | assign_rhs {M N N' s s'} :
      Step ⟨N, s⟩ ⟨N', s'⟩ → Step ⟨.assign M N, s⟩ ⟨.assign M N', s'⟩
  | assign_lhs {M M' v s s'} :
      v.IsValue → Step ⟨M, s⟩ ⟨M', s'⟩ → Step ⟨.assign M v, s⟩ ⟨.assign M' v, s'⟩
  | grab_arg {M M' s s'} :
      Step ⟨M, s⟩ ⟨M', s'⟩ → Step ⟨.grab M, s⟩ ⟨.grab M', s'⟩
  | release_arg {M M' s s'} :
      Step ⟨M, s⟩ ⟨M', s'⟩ → Step ⟨.release M, s⟩ ⟨.release M', s'⟩
  | letIn_arg {N N' M s s'} :
      Step ⟨N, s⟩ ⟨N', s'⟩ → Step ⟨.letIn N M, s⟩ ⟨.letIn N' M, s'⟩
  | plet_left {N₁ N₁' N₂ M s s'} :
      Step ⟨N₁, s⟩ ⟨N₁', s'⟩ → Step ⟨.plet N₁ N₂ M, s⟩ ⟨.plet N₁' N₂ M, s'⟩
  | plet_right {N₁ N₂ N₂' M s s'} :
      Step ⟨N₂, s⟩ ⟨N₂', s'⟩ → Step ⟨.plet N₁ N₂ M, s⟩ ⟨.plet N₁ N₂' M, s'⟩
  | newref_step {ℓ n n' M M' s s'} :
      ℓ ∉ s.keys → ℓ ∉ s'.keys → ℓ ∉ M.locs → ℓ ∉ M'.locs →
      Step ⟨M.subst0 (.loc ℓ), s.insert ℓ n⟩ ⟨M'.subst0 (.loc ℓ), s'.insert ℓ n'⟩ →
      Step ⟨.newref n M, s⟩ ⟨.newref n' M', s'⟩
  | newsem_step {ℓ n n' M M' s s'} :
      ℓ ∉ s.keys → ℓ ∉ s'.keys → ℓ ∉ M.locs → ℓ ∉ M'.locs →
      Step ⟨M.subst0 (.loc ℓ), s.insert ℓ n⟩ ⟨M'.subst0 (.loc ℓ), s'.insert ℓ n'⟩ →
      Step ⟨.newsem n M, s⟩ ⟨.newsem n' M', s'⟩

/-- Reflexive-transitive closure of the small-step operational semantics `Step`. -/
abbrev StepStar : Config → Config → Prop :=
  Relation.ReflTransGen Step

/-- A closed program `M` converges if it reduces in finitely many steps from the empty store to a
ground value with the empty store. -/
@[expose] def Converges (M : Term) : Prop :=
  ∃ v : Term, v.IsValue ∧ StepStar ⟨M, ∅⟩ ⟨v, ∅⟩

/-- Characterization of convergence from the empty store. -/
lemma converges_iff (M : Term) :
    Converges M ↔ ∃ v : Term, v.IsValue ∧ StepStar ⟨M, ∅⟩ ⟨v, ∅⟩ :=
  Iff.rfl

/-- Every ground value converges in zero steps. -/
lemma converges_of_isValue {v : Term} (hv : v.IsValue) : Converges v :=
  ⟨v, hv, .refl⟩

/-- Convergence is backward-closed under single empty-store steps. -/
lemma Converges.of_step {M M' : Term} (hstep : Step ⟨M, ∅⟩ ⟨M', ∅⟩) (h : Converges M') :
    Converges M := by
  rcases h with ⟨v, hv, hstar⟩
  exact ⟨v, hv, .head hstep hstar⟩

/-- Convergence is backward-closed under multi-step empty-store reductions. -/
lemma Converges.of_stepStar {M M' : Term} (hstar : StepStar ⟨M, ∅⟩ ⟨M', ∅⟩) (h : Converges M') :
    Converges M := by
  rcases h with ⟨v, hv, hstar'⟩
  exact ⟨v, hv, hstar.trans hstar'⟩

/-! ### Store-domain invariance and value irreducibility -/

private lemma step_keys_eq_aux {cfg cfg' : Config} (h : Step cfg cfg') :
    cfg.2.keys = cfg'.2.keys := by
  induction h with
  | beta | seq_skip | ite_tt | ite_ff | succ_nat | pred_zero | pred_succ
  | iszero_zero | iszero_succ | fix_unfold | letIn_val _ | newref_val _ | newsem_val _
  | assign_mkvar | deref_mkvar | grab_mksem | release_mksem | deref_loc _ | plet_val _ _ =>
    rfl
  | assign_loc hℓ =>
    rw [finmap_keys_insert, Finset.insert_eq_of_mem hℓ]
  | @grab_loc ℓ s hlookup =>
    have hℓ : ℓ ∈ s.keys := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlookup)
    rw [finmap_keys_insert, Finset.insert_eq_of_mem hℓ]
  | @release_loc ℓ _ s hlookup _ =>
    have hℓ : ℓ ∈ s.keys := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlookup)
    rw [finmap_keys_insert, Finset.insert_eq_of_mem hℓ]
  | app_fun _ ih | seq_left _ ih | ite_cond _ ih | succ_arg _ ih | pred_arg _ ih
  | iszero_arg _ ih | deref_arg _ ih | assign_rhs _ ih | assign_lhs _ _ ih | grab_arg _ ih
  | release_arg _ ih | letIn_arg _ ih | plet_left _ ih | plet_right _ ih =>
    exact ih
  | @newref_step ℓ _ _ _ _ s s' hℓs hℓs' _ _ _ ih
  | @newsem_step ℓ _ _ _ _ s s' hℓs hℓs' _ _ _ ih =>
    simp only [finmap_keys_insert] at ih
    have herase := congrArg (fun t ↦ t.erase ℓ) ih
    rwa [Finset.erase_insert hℓs, Finset.erase_insert hℓs'] at herase

/-- Every single operational step preserves the set of allocated store locations. -/
theorem Step.keys_eq {M M' : Term} {s s' : Store} (h : Step ⟨M, s⟩ ⟨M', s'⟩) :
    s.keys = s'.keys :=
  step_keys_eq_aux h

/-- Multi-step reduction preserves the set of allocated store locations. -/
theorem StepStar.keys_eq {M M' : Term} {s s' : Store} (h : StepStar ⟨M, s⟩ ⟨M', s'⟩) :
    s.keys = s'.keys := by
  have aux : ∀ {cfg cfg' : Config}, StepStar cfg cfg' → cfg.2.keys = cfg'.2.keys := by
    intro cfg cfg' hstar
    induction hstar with
    | refl => rfl
    | tail _ hstep ih => exact ih.trans (step_keys_eq_aux hstep)
  exact aux h

/-- Ground values are irreducible under `Step`. -/
lemma Step.not_of_isValue {v : Term} {s : Store} {cfg' : Config} (hv : v.IsValue) :
    ¬ Step ⟨v, s⟩ cfg' := by
  intro h
  cases v with
  | skip | tt | ff | natLit _ => cases h
  | _ => exact False.elim hv

/-- Multi-step reduction from a ground value cannot change the configuration. -/
lemma StepStar.eq_of_isValue {v : Term} {s : Store} {cfg' : Config}
    (hv : v.IsValue) (h : StepStar ⟨v, s⟩ cfg') : cfg' = ⟨v, s⟩ := by
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hstep _ => exact False.elim (hstep.not_of_isValue hv)

/-! ### Multi-step congruence rules -/

private lemma stepStar_lift {f : Term → Term}
    (hf : ∀ {M M' s s'}, Step ⟨M, s⟩ ⟨M', s'⟩ → Step ⟨f M, s⟩ ⟨f M', s'⟩)
    {M M' : Term} {s s' : Store} (h : StepStar ⟨M, s⟩ ⟨M', s'⟩) :
    StepStar ⟨f M, s⟩ ⟨f M', s'⟩ := by
  have aux : ∀ {cfg cfg' : Config}, StepStar cfg cfg' →
      StepStar ⟨f cfg.1, cfg.2⟩ ⟨f cfg'.1, cfg'.2⟩ := by
    intro cfg cfg' hstar
    induction hstar with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail (hf hstep)
  exact aux h

/-- Multi-step reduction in the function position of an application. -/
lemma StepStar.app_fun {M M' N : Term} {s s' : Store}
    (h : StepStar ⟨M, s⟩ ⟨M', s'⟩) : StepStar ⟨.app M N, s⟩ ⟨.app M' N, s'⟩ :=
  stepStar_lift Step.app_fun h

/-- Multi-step reduction in the left branch of sequential composition. -/
lemma StepStar.seq_left {M M' N : Term} {s s' : Store}
    (h : StepStar ⟨M, s⟩ ⟨M', s'⟩) : StepStar ⟨.seq M N, s⟩ ⟨.seq M' N, s'⟩ :=
  stepStar_lift Step.seq_left h

/-- Multi-step reduction in the guard of a conditional. -/
lemma StepStar.ite_cond {M M' N₁ N₂ : Term} {s s' : Store}
    (h : StepStar ⟨M, s⟩ ⟨M', s'⟩) : StepStar ⟨.ite M N₁ N₂, s⟩ ⟨.ite M' N₁ N₂, s'⟩ :=
  stepStar_lift Step.ite_cond h

/-- Multi-step reduction under `Term.succ`. -/
lemma StepStar.succ_arg {M M' : Term} {s s' : Store}
    (h : StepStar ⟨M, s⟩ ⟨M', s'⟩) : StepStar ⟨.succ M, s⟩ ⟨.succ M', s'⟩ :=
  stepStar_lift Step.succ_arg h

/-- Multi-step reduction under `Term.pred`. -/
lemma StepStar.pred_arg {M M' : Term} {s s' : Store}
    (h : StepStar ⟨M, s⟩ ⟨M', s'⟩) : StepStar ⟨.pred M, s⟩ ⟨.pred M', s'⟩ :=
  stepStar_lift Step.pred_arg h

/-- Multi-step reduction under `Term.iszero`. -/
lemma StepStar.iszero_arg {M M' : Term} {s s' : Store}
    (h : StepStar ⟨M, s⟩ ⟨M', s'⟩) : StepStar ⟨.iszero M, s⟩ ⟨.iszero M', s'⟩ :=
  stepStar_lift Step.iszero_arg h

/-- Multi-step reduction under `Term.deref`. -/
lemma StepStar.deref_arg {M M' : Term} {s s' : Store}
    (h : StepStar ⟨M, s⟩ ⟨M', s'⟩) : StepStar ⟨.deref M, s⟩ ⟨.deref M', s'⟩ :=
  stepStar_lift Step.deref_arg h

/-- Multi-step reduction on the right-hand side of an assignment. -/
lemma StepStar.assign_rhs {M N N' : Term} {s s' : Store}
    (h : StepStar ⟨N, s⟩ ⟨N', s'⟩) : StepStar ⟨.assign M N, s⟩ ⟨.assign M N', s'⟩ :=
  stepStar_lift Step.assign_rhs h

/-- Multi-step reduction on the left-hand side of an assignment once the RHS is a value. -/
lemma StepStar.assign_lhs {M M' v : Term} {s s' : Store} (hv : v.IsValue)
    (h : StepStar ⟨M, s⟩ ⟨M', s'⟩) : StepStar ⟨.assign M v, s⟩ ⟨.assign M' v, s'⟩ :=
  stepStar_lift (Step.assign_lhs hv) h

/-- Multi-step reduction under `Term.grab`. -/
lemma StepStar.grab_arg {M M' : Term} {s s' : Store}
    (h : StepStar ⟨M, s⟩ ⟨M', s'⟩) : StepStar ⟨.grab M, s⟩ ⟨.grab M', s'⟩ :=
  stepStar_lift Step.grab_arg h

/-- Multi-step reduction under `Term.release`. -/
lemma StepStar.release_arg {M M' : Term} {s s' : Store}
    (h : StepStar ⟨M, s⟩ ⟨M', s'⟩) : StepStar ⟨.release M, s⟩ ⟨.release M', s'⟩ :=
  stepStar_lift Step.release_arg h

/-- Multi-step reduction in the bound expression of sequential `let`. -/
lemma StepStar.letIn_arg {N N' M : Term} {s s' : Store}
    (h : StepStar ⟨N, s⟩ ⟨N', s'⟩) : StepStar ⟨.letIn N M, s⟩ ⟨.letIn N' M, s'⟩ :=
  stepStar_lift Step.letIn_arg h

/-- Multi-step reduction in the left binding of parallel `let`. -/
lemma StepStar.plet_left {N₁ N₁' N₂ M : Term} {s s' : Store}
    (h : StepStar ⟨N₁, s⟩ ⟨N₁', s'⟩) : StepStar ⟨.plet N₁ N₂ M, s⟩ ⟨.plet N₁' N₂ M, s'⟩ :=
  stepStar_lift Step.plet_left h

/-- Multi-step reduction in the right binding of parallel `let`. -/
lemma StepStar.plet_right {N₁ N₂ N₂' M : Term} {s s' : Store}
    (h : StepStar ⟨N₂, s⟩ ⟨N₂', s'⟩) : StepStar ⟨.plet N₁ N₂ M, s⟩ ⟨.plet N₁ N₂' M, s'⟩ :=
  stepStar_lift Step.plet_right h

/-! ### Subject reduction (type preservation) -/

private lemma hasType_of_isValue_ctx {S : StoreCtx} {Γ Δ : Ctx} {v : Term} {A : Ty}
    (hv : v.IsValue) (ht : HasType S Γ v A) : HasType S Δ v A := by
  cases v with
  | skip => cases ht; exact .skip
  | tt => cases ht; exact .tt
  | ff => cases ht; exact .ff
  | natLit n => cases ht; exact .natLit n
  | _ => exact False.elim hv

private lemma step_preservation_aux {cfg cfg' : Config} (hstep : Step cfg cfg') :
    ∀ {S : StoreCtx} {A : Ty}, HasType S [] cfg.1 A → StoreAgree S cfg.2 →
      HasType S [] cfg'.1 A := by
  induction hstep with
  | beta =>
    intro _ _ ht _; cases ht with | app hlam hN => cases hlam with | lam hM => exact hM.subst0 hN
  | seq_skip => intro _ _ ht _; cases ht with | seq _ _ hN => exact hN
  | ite_tt => intro _ _ ht _; cases ht with | ite _ _ h₁ _ => exact h₁
  | ite_ff => intro _ _ ht _; cases ht with | ite _ _ _ h₂ => exact h₂
  | succ_nat | pred_zero | pred_succ | deref_loc _ => intro _ _ ht _; cases ht; exact .natLit _
  | iszero_zero => intro _ _ ht _; cases ht; exact .tt
  | iszero_succ => intro _ _ ht _; cases ht; exact .ff
  | fix_unfold => intro _ _ ht _; cases ht with | fix hM => exact .app hM (.fix hM)
  | letIn_val _ => intro _ _ ht _; cases ht with | letIn _ _ hN hM => exact hM.subst0 hN
  | newref_val hv =>
    intro _ _ ht _; cases ht with | newref _ hM => exact hasType_of_isValue_ctx hv hM
  | newsem_val hv =>
    intro _ _ ht _; cases ht with | newsem _ hM => exact hasType_of_isValue_ctx hv hM
  | assign_mkvar =>
    intro _ _ ht _
    cases ht with | assign hmk hnat => cases hmk with | mkvar hM _ => exact .app hM hnat
  | deref_mkvar =>
    intro _ _ ht _; cases ht with | deref hmk => cases hmk with | mkvar _ hN => exact hN
  | grab_mksem =>
    intro _ _ ht _; cases ht with | grab hmk => cases hmk with | mksem hM _ => exact hM
  | release_mksem =>
    intro _ _ ht _; cases ht with | release hmk => cases hmk with | mksem _ hN => exact hN
  | assign_loc _ | grab_loc _ | release_loc _ _ => intro _ _ ht _; cases ht; exact .skip
  | plet_val _ _ => intro _ _ ht _; cases ht with | plet _ _ h₁ h₂ hM => exact hM.subst01 h₁ h₂
  | app_fun _ ih => intro _ _ ht hsa; cases ht with | app hM hN => exact .app (ih hM hsa) hN
  | seq_left _ ih => intro _ _ ht hsa; cases ht with | seq hX hM hN => exact .seq hX (ih hM hsa) hN
  | ite_cond _ ih =>
    intro _ _ ht hsa; cases ht with | ite hX hM h₁ h₂ => exact .ite hX (ih hM hsa) h₁ h₂
  | succ_arg _ ih => intro _ _ ht hsa; cases ht with | succ hM => exact .succ (ih hM hsa)
  | pred_arg _ ih => intro _ _ ht hsa; cases ht with | pred hM => exact .pred (ih hM hsa)
  | iszero_arg _ ih => intro _ _ ht hsa; cases ht with | iszero hM => exact .iszero (ih hM hsa)
  | deref_arg _ ih => intro _ _ ht hsa; cases ht with | deref hM => exact .deref (ih hM hsa)
  | assign_rhs _ ih =>
    intro _ _ ht hsa; cases ht with | assign hM hN => exact .assign hM (ih hN hsa)
  | assign_lhs _ _ ih =>
    intro _ _ ht hsa; cases ht with | assign hM hN => exact .assign (ih hM hsa) hN
  | grab_arg _ ih => intro _ _ ht hsa; cases ht with | grab hM => exact .grab (ih hM hsa)
  | release_arg _ ih => intro _ _ ht hsa; cases ht with | release hM => exact .release (ih hM hsa)
  | letIn_arg _ ih =>
    intro _ _ ht hsa; cases ht with | letIn hX hY hN hM => exact .letIn hX hY (ih hN hsa) hM
  | plet_left _ ih =>
    intro _ _ ht hsa; cases ht with | plet hX hY h₁ h₂ hM => exact .plet hX hY (ih h₁ hsa) h₂ hM
  | plet_right _ ih =>
    intro _ _ ht hsa; cases ht with | plet hX hY h₁ h₂ hM => exact .plet hX hY h₁ (ih h₂ hsa) hM
  | @newref_step ℓ n _ M M' s _ hℓs _ _ hℓM' _ ih =>
    intro S A ht hsa
    cases ht with
    | newref hX hM =>
      have hℓS : ℓ ∉ S.keys := (hsa.mem_keys_iff ℓ).not.mpr hℓs
      have hloc : HasType (S.insert ℓ .ref) [] (.loc ℓ) .ref :=
        HasType.loc (τ := .ref) (Finmap.lookup_insert S)
      have hsub' := ih ((hM.insert_store hℓS).subst0 hloc) (hsa.insert ℓ .ref n)
      have hclose : HasType S [.ref] ((M'.subst0 (.loc ℓ)).closeLoc ℓ) A := hsub'.closeLoc
      rw [Term.closeLoc_subst0_loc hℓM'] at hclose
      exact .newref hX hclose
  | @newsem_step ℓ n _ M M' s _ hℓs _ _ hℓM' _ ih =>
    intro S A ht hsa
    cases ht with
    | newsem hX hM =>
      have hℓS : ℓ ∉ S.keys := (hsa.mem_keys_iff ℓ).not.mpr hℓs
      have hloc : HasType (S.insert ℓ .sem) [] (.loc ℓ) .sem :=
        HasType.loc (τ := .sem) (Finmap.lookup_insert S)
      have hsub' := ih ((hM.insert_store hℓS).subst0 hloc) (hsa.insert ℓ .sem n)
      have hclose : HasType S [.sem] ((M'.subst0 (.loc ℓ)).closeLoc ℓ) A := hsub'.closeLoc
      rw [Term.closeLoc_subst0_loc hℓM'] at hclose
      exact .newsem hX hclose

/-- Subject reduction: a single operational step preserves closed typing and store agreement. -/
theorem Step.preservation {S : StoreCtx} {M M' : Term} {s s' : Store} {A : Ty}
    (ht : HasType S [] M A) (hsa : StoreAgree S s) (hstep : Step ⟨M, s⟩ ⟨M', s'⟩) :
    HasType S [] M' A ∧ StoreAgree S s' :=
  ⟨step_preservation_aux hstep ht hsa, hsa.trans hstep.keys_eq⟩

/-- Multi-step subject reduction: `StepStar` preserves well-typed runtime configurations. -/
theorem StepStar.preservation {S : StoreCtx} {cfg cfg' : Config} {A : Ty}
    (hw : WellTypedConfig S cfg A) (h : StepStar cfg cfg') :
    WellTypedConfig S cfg' A := by
  induction h with
  | refl => exact hw
  | tail _ hstep ih => exact hstep.preservation ih.1 ih.2

/-! ### Fragment closure, store purity, and determinism of PCF -/

private lemma inRuntimeFragment_of_subst {L : Fragment} {M : Term} {σ : ℕ → Term}
    (h : (M.subst σ).InRuntimeFragment L) : M.InRuntimeFragment L := by
  induction M generalizing σ with
  | skip | tt | ff | natLit _ | var _ => trivial
  | loc _ => exact h
  | lam _ _ ih => exact ⟨h.1, ih h.2⟩
  | app _ _ ih₁ ih₂ | seq _ _ ih₁ ih₂ | letIn _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | ite _ _ _ ih₁ ih₂ ih₃ => exact ⟨ih₁ h.1, ih₂ h.2.1, ih₃ h.2.2⟩
  | succ _ ih | pred _ ih | iszero _ ih | fix _ ih => exact ih h
  | newref _ _ ih | deref _ ih | newsem _ _ ih | grab _ ih | release _ ih =>
    exact ⟨h.1, ih h.2⟩
  | assign _ _ ih₁ ih₂ | mkvar _ _ ih₁ ih₂ | mksem _ _ ih₁ ih₂ =>
    exact ⟨h.1, ih₁ h.2.1, ih₂ h.2.2⟩
  | plet _ _ _ ih₁ ih₂ ih₃ =>
    exact ⟨h.1, ih₁ h.2.1, ih₂ h.2.2.1, ih₃ h.2.2.2⟩

private lemma step_inRuntimeFragment_aux {L : Fragment} {cfg cfg' : Config}
    (hstep : Step cfg cfg') : cfg.1.InRuntimeFragment L → cfg'.1.InRuntimeFragment L := by
  induction hstep with
  | beta => intro h; exact h.1.2.subst0 h.2
  | seq_skip => intro h; exact h.2
  | ite_tt => intro h; exact h.2.1
  | ite_ff => intro h; exact h.2.2
  | succ_nat | pred_zero | pred_succ | iszero_zero | iszero_succ
  | deref_loc _ | assign_loc _ | grab_loc _ | release_loc _ _ =>
    intro _; trivial
  | fix_unfold => intro h; exact ⟨h, h⟩
  | letIn_val _ => intro h; exact h.2.subst0 h.1
  | newref_val _ | newsem_val _ => intro h; exact h.2
  | assign_mkvar => intro h; exact ⟨h.2.1.2.1, h.2.2⟩
  | deref_mkvar => intro h; exact h.2.2.2
  | grab_mksem => intro h; exact h.2.2.1
  | release_mksem => intro h; exact h.2.2.2
  | plet_val _ _ => intro h; exact h.2.2.2.subst01 h.2.1 h.2.2.1
  | app_fun _ ih | seq_left _ ih | letIn_arg _ ih => intro h; exact ⟨ih h.1, h.2⟩
  | ite_cond _ ih => intro h; exact ⟨ih h.1, h.2.1, h.2.2⟩
  | succ_arg _ ih | pred_arg _ ih | iszero_arg _ ih => intro h; exact ih h
  | deref_arg _ ih | grab_arg _ ih | release_arg _ ih => intro h; exact ⟨h.1, ih h.2⟩
  | assign_rhs _ ih => intro h; exact ⟨h.1, h.2.1, ih h.2.2⟩
  | assign_lhs _ _ ih => intro h; exact ⟨h.1, ih h.2.1, h.2.2⟩
  | plet_left _ ih => intro h; exact ⟨h.1, ih h.2.1, h.2.2.1, h.2.2.2⟩
  | plet_right _ ih => intro h; exact ⟨h.1, h.2.1, ih h.2.2.1, h.2.2.2⟩
  | newref_step _ _ _ _ _ ih | newsem_step _ _ _ _ _ ih =>
    intro h
    have hsub : (_ : Term).InRuntimeFragment L := ih (h.2.subst0 h.1)
    exact ⟨h.1, inRuntimeFragment_of_subst hsub⟩

/-- Runtime fragment membership is preserved by every single operational step. -/
theorem Step.inRuntimeFragment {L : Fragment} {M M' : Term} {s s' : Store}
    (hM : M.InRuntimeFragment L) (hstep : Step ⟨M, s⟩ ⟨M', s'⟩) :
    M'.InRuntimeFragment L :=
  step_inRuntimeFragment_aux hstep hM

/-- Multi-step reduction preserves runtime fragment membership. -/
theorem StepStar.inRuntimeFragment {L : Fragment} {M M' : Term} {s s' : Store}
    (hM : M.InRuntimeFragment L) (h : StepStar ⟨M, s⟩ ⟨M', s'⟩) :
    M'.InRuntimeFragment L := by
  have aux : ∀ {cfg cfg' : Config}, StepStar cfg cfg' →
      cfg.1.InRuntimeFragment L → cfg'.1.InRuntimeFragment L := by
    intro cfg cfg' hstar hcfg
    induction hstar with
    | refl => exact hcfg
    | tail _ hstep ih => exact step_inRuntimeFragment_aux hstep ih
  exact aux h hM

private lemma locs_eq_empty_of_pure {L : Fragment} (hpure : L.hasInterference = false)
    {M : Term} (hM : M.InRuntimeFragment L) : M.locs = ∅ := by
  induction M with
  | skip | tt | ff | natLit _ | var _ => rfl
  | loc _ => have h : L.hasInterference = true := hM; rw [hpure] at h; cases h
  | lam _ _ ih | succ _ ih | pred _ ih | iszero _ ih | fix _ ih =>
    first | exact ih hM.2 | exact ih hM
  | app _ _ ih₁ ih₂ | seq _ _ ih₁ ih₂ | letIn _ _ ih₁ ih₂ =>
    simp [ih₁ hM.1, ih₂ hM.2]
  | ite _ _ _ ih₁ ih₂ ih₃ =>
    simp [ih₁ hM.1, ih₂ hM.2.1, ih₃ hM.2.2]
  | newref _ _ _ | deref _ _ | newsem _ _ _ | grab _ _ | release _ _
  | assign _ _ _ _ | mkvar _ _ _ _ | mksem _ _ _ _ =>
    exact absurd hM.1 (by simp [hpure])
  | plet _ _ _ ih₁ ih₂ ih₃ =>
    simp [ih₁ hM.2.1, ih₂ hM.2.2.1, ih₃ hM.2.2.2]

private lemma store_eq_empty_of_keys_empty {s : Store} (h : s.keys = ∅) : s = ∅ := by
  apply Finmap.ext_lookup
  intro ℓ
  rw [Finmap.lookup_empty]
  cases hlu : s.lookup ℓ with
  | none => rfl
  | some _ =>
    have hmem : ℓ ∈ s.keys := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlu)
    rw [h] at hmem
    exact False.elim (Finset.notMem_empty ℓ hmem)

/-- In any interference-free fragment, single-step reduction from the empty store preserves surface
fragment membership and leaves the store empty. -/
theorem Step.pure_store_empty {L : Fragment} {M M' : Term} {s' : Store}
    (hpure : L.hasInterference = false) (hM : M.InFragment L)
    (hstep : Step ⟨M, ∅⟩ ⟨M', s'⟩) : M'.InFragment L ∧ s' = ∅ := by
  have hrt : M'.InRuntimeFragment L := hstep.inRuntimeFragment hM.1
  have hkeys : s'.keys = ∅ := hstep.keys_eq.symm
  exact ⟨⟨hrt, locs_eq_empty_of_pure hpure hrt⟩, store_eq_empty_of_keys_empty hkeys⟩

/-- Multi-step reduction in an interference-free fragment from the empty store preserves surface
fragment membership and leaves the store empty. -/
theorem StepStar.pure_store_empty {L : Fragment} {M M' : Term} {s' : Store}
    (hpure : L.hasInterference = false) (hM : M.InFragment L)
    (h : StepStar ⟨M, ∅⟩ ⟨M', s'⟩) : M'.InFragment L ∧ s' = ∅ := by
  have hrt : M'.InRuntimeFragment L := h.inRuntimeFragment hM.1
  have hkeys : s'.keys = ∅ := h.keys_eq.symm
  exact ⟨⟨hrt, locs_eq_empty_of_pure hpure hrt⟩, store_eq_empty_of_keys_empty hkeys⟩

private lemma step_not_of_lam {A : Ty} {M : Term} {s : Store} {cfg' : Config} :
    ¬ Step ⟨.lam A M, s⟩ cfg' := by
  intro h; cases h

private lemma step_deterministic_of_pcf_aux {cfg cfg₁ : Config} (h₁ : Step cfg cfg₁) :
    ∀ {cfg₂ : Config}, cfg.1.InRuntimeFragment .pcf → Step cfg cfg₂ → cfg₁ = cfg₂ := by
  induction h₁ with
  | beta =>
    intro cfg₂ _ h₂
    cases h₂ with
    | beta => rfl
    | app_fun h => exact False.elim (step_not_of_lam h)
  | seq_skip =>
    intro cfg₂ _ h₂
    cases h₂ with
    | seq_skip => rfl
    | seq_left h => exact False.elim (h.not_of_isValue Term.isValue_skip)
  | ite_tt =>
    intro cfg₂ _ h₂
    cases h₂ with
    | ite_tt => rfl
    | ite_cond h => exact False.elim (h.not_of_isValue Term.isValue_tt)
  | ite_ff =>
    intro cfg₂ _ h₂
    cases h₂ with
    | ite_ff => rfl
    | ite_cond h => exact False.elim (h.not_of_isValue Term.isValue_ff)
  | succ_nat =>
    intro cfg₂ _ h₂
    cases h₂ with
    | succ_nat => rfl
    | succ_arg h => exact False.elim (h.not_of_isValue (Term.isValue_natLit _))
  | pred_zero =>
    intro cfg₂ _ h₂
    cases h₂ with
    | pred_zero => rfl
    | pred_arg h => exact False.elim (h.not_of_isValue (Term.isValue_natLit 0))
  | pred_succ =>
    intro cfg₂ _ h₂
    cases h₂ with
    | pred_succ => rfl
    | pred_arg h => exact False.elim (h.not_of_isValue (Term.isValue_natLit _))
  | iszero_zero =>
    intro cfg₂ _ h₂
    cases h₂ with
    | iszero_zero => rfl
    | iszero_arg h => exact False.elim (h.not_of_isValue (Term.isValue_natLit 0))
  | iszero_succ =>
    intro cfg₂ _ h₂
    cases h₂ with
    | iszero_succ => rfl
    | iszero_arg h => exact False.elim (h.not_of_isValue (Term.isValue_natLit _))
  | fix_unfold =>
    intro cfg₂ _ h₂
    cases h₂
    rfl
  | letIn_val hv =>
    intro cfg₂ _ h₂
    cases h₂ with
    | letIn_val _ => rfl
    | letIn_arg h => exact False.elim (h.not_of_isValue hv)
  | newref_val _ | newsem_val _ | assign_mkvar | deref_mkvar | grab_mksem | release_mksem
  | deref_loc _ | assign_loc _ | grab_loc _ | release_loc _ _ | plet_val _ _
  | deref_arg _ | assign_rhs _ | assign_lhs _ _ | grab_arg _ | release_arg _
  | plet_left _ | plet_right _ | newref_step _ _ _ _ _ | newsem_step _ _ _ _ _ =>
    intro _ hpcf _
    exact False.elim (by cases hpcf.1)
  | app_fun hM ih =>
    intro cfg₂ hpcf h₂
    cases h₂ with
    | beta => exact False.elim (step_not_of_lam hM)
    | app_fun hM' =>
      rcases Prod.mk.inj (ih hpcf.1 hM') with ⟨rfl, rfl⟩
      rfl
  | seq_left hM ih =>
    intro cfg₂ hpcf h₂
    cases h₂ with
    | seq_skip => exact False.elim (hM.not_of_isValue Term.isValue_skip)
    | seq_left hM' =>
      rcases Prod.mk.inj (ih hpcf.1 hM') with ⟨rfl, rfl⟩
      rfl
  | ite_cond hM ih =>
    intro cfg₂ hpcf h₂
    cases h₂ with
    | ite_tt => exact False.elim (hM.not_of_isValue Term.isValue_tt)
    | ite_ff => exact False.elim (hM.not_of_isValue Term.isValue_ff)
    | ite_cond hM' =>
      rcases Prod.mk.inj (ih hpcf.1 hM') with ⟨rfl, rfl⟩
      rfl
  | succ_arg hM ih =>
    intro cfg₂ hpcf h₂
    cases h₂ with
    | succ_nat => exact False.elim (hM.not_of_isValue (Term.isValue_natLit _))
    | succ_arg hM' =>
      rcases Prod.mk.inj (ih hpcf hM') with ⟨rfl, rfl⟩
      rfl
  | pred_arg hM ih =>
    intro cfg₂ hpcf h₂
    cases h₂ with
    | pred_zero => exact False.elim (hM.not_of_isValue (Term.isValue_natLit 0))
    | pred_succ => exact False.elim (hM.not_of_isValue (Term.isValue_natLit _))
    | pred_arg hM' =>
      rcases Prod.mk.inj (ih hpcf hM') with ⟨rfl, rfl⟩
      rfl
  | iszero_arg hM ih =>
    intro cfg₂ hpcf h₂
    cases h₂ with
    | iszero_zero => exact False.elim (hM.not_of_isValue (Term.isValue_natLit 0))
    | iszero_succ => exact False.elim (hM.not_of_isValue (Term.isValue_natLit _))
    | iszero_arg hM' =>
      rcases Prod.mk.inj (ih hpcf hM') with ⟨rfl, rfl⟩
      rfl
  | letIn_arg hN ih =>
    intro cfg₂ hpcf h₂
    cases h₂ with
    | letIn_val hv => exact False.elim (hN.not_of_isValue hv)
    | letIn_arg hN' =>
      rcases Prod.mk.inj (ih hpcf.1 hN') with ⟨rfl, rfl⟩
      rfl

/-- Determinism of the pure sequential fragment `PCF`. -/
theorem Step.deterministic_of_pcf {M : Term} {cfg₁ cfg₂ : Config}
    (hM : M.InFragment .pcf) (h₁ : Step ⟨M, ∅⟩ cfg₁) (h₂ : Step ⟨M, ∅⟩ cfg₂) :
    cfg₁ = cfg₂ :=
  step_deterministic_of_pcf_aux h₁ hM.1 h₂

/-- In `PCF`, any two terminating executions from the empty store yield the same ground value. -/
theorem StepStar.eq_value_of_pcf {M v₁ v₂ : Term}
    (hM : M.InFragment .pcf) (hv₁ : v₁.IsValue) (hv₂ : v₂.IsValue)
    (h₁ : StepStar ⟨M, ∅⟩ ⟨v₁, ∅⟩) (h₂ : StepStar ⟨M, ∅⟩ ⟨v₂, ∅⟩) : v₁ = v₂ := by
  have aux : ∀ {cfg₁ cfg₂ : Config}, StepStar cfg₁ cfg₂ →
      cfg₁.1.InFragment .pcf → cfg₁.2 = ∅ → cfg₂.1.IsValue →
      ∀ {v : Term}, v.IsValue → StepStar cfg₁ ⟨v, ∅⟩ → cfg₂.1 = v := by
    intro cfg₁ cfg₂ hstar
    induction hstar using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro _ hstore hv₂ v _ hstar₂
      rcases cfg₂ with ⟨M₀, s₀⟩
      dsimp only at hstore hv₂
      subst hstore
      exact (Prod.mk.inj (StepStar.eq_of_isValue hv₂ hstar₂)).1.symm
    | @head a b hstep _ ih =>
      intro ha hstore hv₂ v hv hstar₂
      cases hstar₂ using Relation.ReflTransGen.head_induction_on with
      | refl => exact False.elim (hstep.not_of_isValue hv)
      | head hstep' hrest =>
        rcases a with ⟨M₀, s₀⟩
        dsimp only at ha hstore
        subst hstore
        rcases b with ⟨M₁, s₁⟩
        have hpure := Step.pure_store_empty rfl ha hstep
        have heq := Step.deterministic_of_pcf ha hstep hstep'
        subst heq
        exact ih hpure.1 hpure.2 hv₂ hv hrest
  exact aux h₁ hM rfl hv₁ hv₂ h₂

/-! ### Non-termination of `Term.bot` -/

private def IsBotOrbit (A : Ty) (M : Term) : Prop :=
  M = .bot A ∨ M = .app (.lam A (.var 0)) (.bot A)

private lemma isBotOrbit_step {A : Ty} {cfg cfg' : Config}
    (horb : IsBotOrbit A cfg.1) (hstep : Step cfg cfg') : IsBotOrbit A cfg'.1 := by
  rcases cfg with ⟨M, s⟩
  rcases cfg' with ⟨M', s'⟩
  rcases horb with rfl | rfl
  · change Step ⟨.fix (.lam A (.var 0)), s⟩ ⟨M', s'⟩ at hstep
    cases hstep with
    | fix_unfold => exact Or.inr rfl
  · cases hstep with
    | beta => exact Or.inl rfl
    | app_fun h => exact False.elim (step_not_of_lam h)

private lemma isBotOrbit_stepStar {A : Ty} {cfg cfg' : Config}
    (horb : IsBotOrbit A cfg.1) (hstar : StepStar cfg cfg') : IsBotOrbit A cfg'.1 := by
  induction hstar with
  | refl => exact horb
  | tail _ hstep ih => exact isBotOrbit_step ih hstep

private lemma not_isValue_of_isBotOrbit {A : Ty} {M : Term} (horb : IsBotOrbit A M) :
    ¬ M.IsValue := by
  rcases horb with rfl | rfl <;> exact id

/-- The canonical diverging term `Term.bot A` does not converge at any type `A`. -/
theorem not_converges_bot (A : Ty) : ¬ Converges (Term.bot A) := by
  rintro ⟨v, hv, hstar⟩
  exact not_isValue_of_isBotOrbit (isBotOrbit_stepStar (Or.inl rfl) hstar) hv

/-! ### Observational equivalence and full abstraction -/

/-- Contextual observational equivalence in fragment `L`: two terms `M, N` of type `A` in context
`Γ` are observationally equivalent if every closing `L`-context of ground type `unit` either
converges on both `M` and `N` or diverges on both. -/
@[expose] def ObsEquiv (L : Fragment) (Γ : Ctx) (A : Ty) (M N : Term) : Prop :=
  ∀ C : TermCtx, CtxHasType L Γ A [] .unit C → (Converges (C.plug M) ↔ Converges (C.plug N))

/-- Extensional equality characterization of `ObsEquiv L Γ A`. -/
lemma obsEquiv_def (L : Fragment) (Γ : Ctx) (A : Ty) :
    ObsEquiv L Γ A = fun M N ↦
      ∀ C : TermCtx, CtxHasType L Γ A [] .unit C →
        (Converges (C.plug M) ↔ Converges (C.plug N)) :=
  rfl

/-- Characterization of `ObsEquiv L Γ A M N` in terms of closing `unit`-typed contexts. -/
lemma obsEquiv_iff (L : Fragment) (Γ : Ctx) (A : Ty) (M N : Term) :
    ObsEquiv L Γ A M N ↔
      ∀ C : TermCtx, CtxHasType L Γ A [] .unit C →
        (Converges (C.plug M) ↔ Converges (C.plug N)) :=
  Iff.rfl

/-- Reflexivity of observational equivalence. -/
lemma ObsEquiv.refl (L : Fragment) (Γ : Ctx) (A : Ty) (M : Term) :
    ObsEquiv L Γ A M M :=
  fun _ _ ↦ Iff.rfl

/-- Symmetry of observational equivalence. -/
lemma ObsEquiv.symm {L : Fragment} {Γ : Ctx} {A : Ty} {M N : Term}
    (h : ObsEquiv L Γ A M N) : ObsEquiv L Γ A N M :=
  fun C hC ↦ (h C hC).symm

/-- Transitivity of observational equivalence. -/
lemma ObsEquiv.trans {L : Fragment} {Γ : Ctx} {A : Ty} {M N P : Term}
    (h₁ : ObsEquiv L Γ A M N) (h₂ : ObsEquiv L Γ A N P) : ObsEquiv L Γ A M P :=
  fun C hC ↦ (h₁ C hC).trans (h₂ C hC)

/-- Observational equivalence in any fragment `L`, context `Γ`, and type `A` is an equivalence
relation on terms. -/
theorem obsEquiv_equivalence (L : Fragment) (Γ : Ctx) (A : Ty) :
    Equivalence (ObsEquiv L Γ A) where
  refl := ObsEquiv.refl L Γ A
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-- Observational equivalence is a congruence with respect to all typed program contexts in `L`. -/
theorem ObsEquiv.congruence {L : Fragment} {Γ₀ Γ : Ctx} {A₀ A : Ty} {C : TermCtx} {M N : Term}
    (hC : CtxHasType L Γ₀ A₀ Γ A C) (hMN : ObsEquiv L Γ₀ A₀ M N) :
    ObsEquiv L Γ A (C.plug M) (C.plug N) := by
  intro C' hC'
  rw [← TermCtx.plug_comp, ← TermCtx.plug_comp]
  exact hMN (C'.comp C) (hC'.comp hC)

/-- Anti-monotonicity of observational equivalence: equivalence in a larger fragment `L₂` implies
equivalence in every sub-fragment `L₁ ≤ L₂`. -/
theorem ObsEquiv.anti_mono {L₁ L₂ : Fragment} (hL : L₁ ≤ L₂) {Γ : Ctx} {A : Ty} {M N : Term}
    (hMN : ObsEquiv L₂ Γ A M N) : ObsEquiv L₁ Γ A M N :=
  fun C hC ↦ hMN C (hC.mono hL)

/-- Full abstraction of a denotational interpretation `interp` for fragment `L`: two surface
fragment-typed terms are observationally equivalent in `L` if and only if they have equal
denotations. -/
@[expose] def IsFullyAbstract.{u} (L : Fragment) (Sem : Ctx → Ty → Type u)
    (interp : ∀ {Γ : Ctx} {A : Ty} {M : Term}, HasFragmentType L Γ M A → Sem Γ A) : Prop :=
  ∀ {Γ : Ctx} {A : Ty} {M N : Term} (hM : HasFragmentType L Γ M A)
    (hN : HasFragmentType L Γ N A), ObsEquiv L Γ A M N ↔ interp hM = interp hN

/-- Characterization of full abstraction for `interp`. -/
lemma isFullyAbstract_iff.{u} (L : Fragment) (Sem : Ctx → Ty → Type u)
    (interp : ∀ {Γ : Ctx} {A : Ty} {M : Term}, HasFragmentType L Γ M A → Sem Γ A) :
    IsFullyAbstract L Sem interp ↔
      ∀ {Γ : Ctx} {A : Ty} {M N : Term} (hM : HasFragmentType L Γ M A)
        (hN : HasFragmentType L Γ N A), ObsEquiv L Γ A M N ↔ interp hM = interp hN :=
  Iff.rfl

end

end IdealizedParallelAlgol
