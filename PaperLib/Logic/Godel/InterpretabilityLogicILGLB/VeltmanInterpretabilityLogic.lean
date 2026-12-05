/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.Modal.Interpretability
public import PaperLib.Logic.Modal.ProvabilityCompleteness

import PaperLib.Logic.Modal.VeltmanCompleteness
import PaperLib.Logic.Modal.NormalCompleteness
import PaperLib.Logic.NonClassical.KripkeSemantics
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Equiv.Defs
import Mathlib.Order.WellFounded

/-!
# Interpretability Logic $\mathbf{IL}$/$\mathbf{ILM}$ and $\mathbf{GL}$-Conservativity

This module formalizes Visser's core interpretability logic $\mathbf{IL}$, its soundness and
finite Veltman completeness (the de Jongh–Veltman theorem), strict separation from Montagna's
logic $\mathbf{ILM}$, and conservativity of both $\mathbf{IL}$ and $\mathbf{ILM}$ over Gödel–Löb
provability logic $\mathbf{GL}$. All results are verified under standard Lean axioms.

## Main definitions

* `PaperLib.Logic.WainerVeltmanAssemblies.ILVeltmanFrame`,
  `PaperLib.Logic.WainerVeltmanAssemblies.ValuedILVeltmanFrame`,
  `PaperLib.Logic.WainerVeltmanAssemblies.ValuedILVeltmanFrame.Satisfies`,
  `PaperLib.Logic.WainerVeltmanAssemblies.ValuedILVeltmanFrame.Valid`: Veltman frames and
  valuations for Visser's core interpretability logic $\mathbf{IL}$, omitting Montagna's condition.
* `PaperLib.Logic.WainerVeltmanAssemblies.ILBaseAxiom`,
  `PaperLib.Logic.WainerVeltmanAssemblies.DerivesIL`,
  `PaperLib.Logic.WainerVeltmanAssemblies.IsConsistentIL`,
  `PaperLib.Logic.WainerVeltmanAssemblies.IsMaximalConsistentIL`: Hilbert calculus and maximal
  consistent sets for $\mathbf{IL}$.
* `PaperLib.Logic.WainerVeltmanAssemblies.montagnaFormula`,
  `PaperLib.Logic.WainerVeltmanAssemblies.montagnaSchema`: Montagna's axiom schema $\mathrm{M}$.
* `PaperLib.Logic.WainerVeltmanAssemblies.veltmanFrameOfTransIrrefl`: canonical $\mathbf{ILM}$
  Veltman frame induced by a finite transitive irreflexive Kripke frame.

## Main results

* `PaperLib.Logic.WainerVeltmanAssemblies.derivesIL_imp_iff`,
  `PaperLib.Logic.WainerVeltmanAssemblies.DerivesIL.nec`,
  `PaperLib.Logic.WainerVeltmanAssemblies.derivesIL_rhd_and_box_neg`,
  `PaperLib.Logic.WainerVeltmanAssemblies.exists_finset_equiv_ILn`: deduction theorem,
  necessitation, the de Jongh–Veltman principle, and local tabularity of $\mathbf{IL}_n$.
* `PaperLib.Logic.WainerVeltmanAssemblies.sound_IL_veltman`,
  `PaperLib.Logic.WainerVeltmanAssemblies.exists_fin_countermodel_of_not_derivesIL`,
  `PaperLib.Logic.WainerVeltmanAssemblies.complete_IL_finite_veltman`: soundness and finite
  Veltman completeness (de Jongh–Veltman theorem) for $\mathbf{IL}$.
* `PaperLib.Logic.WainerVeltmanAssemblies.DerivesIL.toILM`,
  `PaperLib.Logic.WainerVeltmanAssemblies.montagna_separated_single_var`,
  `PaperLib.Logic.WainerVeltmanAssemblies.montagnaSchema_separated`,
  `PaperLib.Logic.WainerVeltmanAssemblies.veltmanFrame_soundComplete_visserLogicIL`: embedding of
  $\mathbf{IL}$ into $\mathbf{ILM}$, strict separation of Montagna's schema, and the combined
  soundness/completeness/separation package.
* `PaperLib.Logic.WainerVeltmanAssemblies.DerivesGL.toIL`,
  `PaperLib.Logic.WainerVeltmanAssemblies.ilConservativelyExtends_godelLobGL_box`: syntactic
  embedding of $\mathbf{GL}$ into $\mathbf{IL}$ and conservativity of $\mathbf{IL}$ and
  $\mathbf{ILM}$ over $\mathbf{GL}$.

## References

* A. Visser, *An Overview of Interpretability Logic*, UvA-DARE (University of Amsterdam), 1996.
* D. de Jongh, F. Veltman, *Provability Logics for Relative Interpretability*, Mathematical Logic,
  Springer, 1990, doi:10.1007/978-1-4613-0609-2_3.
* A. Berarducci, *The interpretability logic of Peano arithmetic*, Journal of Symbolic Logic,
  1990, doi:10.2307/2274474.
* P. Hájek, P. Pudlák, *Metamathematics of First-Order Arithmetic*, Perspectives in Mathematical
  Logic, Springer, 1993, doi:10.1007/978-3-662-22156-3.
* P. Lindström, *Aspects of Incompleteness*, Lecture Notes in Logic, Springer, 1997,
  doi:10.1007/978-3-662-21635-4.
-/

public section

namespace PaperLib.Logic.WainerVeltmanAssemblies

open ModalLogic

/-! ### Part 1: Veltman Semantics and Hilbert System for $\mathbf{IL}$ -/

/-- A Veltman frame $(W, \sqsubset, \{\preceq_w\}_{w \in W})$ for Visser's core interpretability
logic $\mathbf{IL}$, omitting Montagna's condition `srel_rel_trans`. -/
structure ILVeltmanFrame (W : Type*) where
  /-- Primary accessibility successor set $\{u \mid w \sqsubset u\}$. -/
  relSet : W → Set W
  /-- World-indexed interpretability preorder target set $\{v \mid u \preceq_w v\}$. -/
  srelSet : W → W → Set W
  /-- Converse well-foundedness of `relSet`. -/
  wf_inv : WellFounded (fun u w ↦ u ∈ relSet w)
  /-- Left domain restriction: $u \preceq_w v \implies w \sqsubset u$. -/
  srel_mem_left : ∀ {w u v}, v ∈ srelSet w u → u ∈ relSet w
  /-- Right domain restriction: $u \preceq_w v \implies w \sqsubset v$. -/
  srel_mem_right : ∀ {w u v}, v ∈ srelSet w u → v ∈ relSet w
  /-- Reflexivity of $\preceq_w$ on the $\sqsubset$-successors of $w$. -/
  srel_refl : ∀ {w u}, u ∈ relSet w → u ∈ srelSet w u
  /-- Transitivity of $\preceq_w$. -/
  srel_trans : ∀ {w u v z}, v ∈ srelSet w u → z ∈ srelSet w v → z ∈ srelSet w u
  /-- Compatibility with $\sqsubset$: $w \sqsubset u \land u \sqsubset v \implies u \preceq_w v$. -/
  rel_trans_srel : ∀ {w u v}, u ∈ relSet w → v ∈ relSet u → v ∈ srelSet w u

namespace ILVeltmanFrame
variable {W : Type*}
/-- Primary accessibility relation $w \sqsubset u$ of an `ILVeltmanFrame`. -/
@[expose] def rel (F : ILVeltmanFrame W) (w u : W) : Prop := u ∈ F.relSet w

/-- World-indexed interpretability preorder $u \preceq_w v$ of an `ILVeltmanFrame`. -/
@[expose] def srel (F : ILVeltmanFrame W) (w u v : W) : Prop := v ∈ F.srelSet w u

/-- The primary relation `rel` of an `ILVeltmanFrame` is transitive. -/
theorem rel_trans (F : ILVeltmanFrame W) {w u v : W} (h₁ : F.rel w u) (h₂ : F.rel u v) :
    F.rel w v := F.srel_mem_right (F.rel_trans_srel h₁ h₂)

/-- The primary relation `rel` of an `ILVeltmanFrame` is irreflexive. -/
theorem rel_irrefl (F : ILVeltmanFrame W) (w : W) : ¬ F.rel w w :=
  F.wf_inv.induction (C := fun x ↦ ¬ F.rel x x) w fun x ih hxx ↦ ih x hxx hxx
end ILVeltmanFrame

/-- A valued $\mathbf{IL}$-Veltman frame equipping a nonempty `ILVeltmanFrame W` with a
valuation. -/
structure ValuedILVeltmanFrame (W : Type*) (P : Type*) extends ILVeltmanFrame W where
  /-- The underlying world domain `W` is nonempty. -/
  nonempty : Nonempty W
  /-- Propositional valuation assigning to each variable $p \in P$ its truth set. -/
  val : P → Set W

namespace ValuedILVeltmanFrame
variable {W P : Type*}

/-- Tarskian satisfaction $M, w \Vdash \varphi$ in a valued $\mathbf{IL}$-Veltman frame `M`. -/
@[expose] def Satisfies (M : ValuedILVeltmanFrame W P) : W → InterpretabilityFormula P → Prop
  | w, .var p => w ∈ M.val p | _, .bot => False
  | w, .imp φ ψ => M.Satisfies w φ → M.Satisfies w ψ
  | w, .rhd φ ψ => ∀ v, M.rel w v → M.Satisfies v φ → ∃ z, M.srel w v z ∧ M.Satisfies z ψ

lemma satisfies_def (M : ValuedILVeltmanFrame W P) (w : W) (φ : InterpretabilityFormula P) :
    M.Satisfies w φ = InterpretabilityFormula.casesOn φ (fun p ↦ w ∈ M.val p) False
      (fun ψ χ ↦ M.Satisfies w ψ → M.Satisfies w χ)
      (fun ψ χ ↦ ∀ v, M.rel w v → M.Satisfies v ψ → ∃ z, M.srel w v z ∧ M.Satisfies z χ) := by
  cases φ <;> rfl

section SatisfiesSimp
variable (M : ValuedILVeltmanFrame W P) (w : W)
@[simp, grind =] lemma satisfies_var (p : P) : M.Satisfies w (.var p) ↔ w ∈ M.val p := Iff.rfl

@[simp, grind =] lemma satisfies_bot : M.Satisfies w .bot ↔ False := Iff.rfl

@[simp, grind =] lemma satisfies_imp (φ ψ : InterpretabilityFormula P) :
    M.Satisfies w (φ.imp ψ) ↔ (M.Satisfies w φ → M.Satisfies w ψ) := Iff.rfl

@[simp, grind =] lemma satisfies_rhd (φ ψ : InterpretabilityFormula P) : M.Satisfies w (φ.rhd ψ) ↔
    ∀ v, M.rel w v → M.Satisfies v φ → ∃ z, M.srel w v z ∧ M.Satisfies z ψ := Iff.rfl

@[simp, grind =] lemma satisfies_neg (φ : InterpretabilityFormula P) :
    M.Satisfies w φ.neg ↔ ¬ M.Satisfies w φ := Iff.rfl

@[simp, grind =] lemma satisfies_top : M.Satisfies w .top ↔ True := by
  simp [InterpretabilityFormula.top_def]

@[simp, grind =] lemma satisfies_or (φ ψ : InterpretabilityFormula P) :
    M.Satisfies w (φ.or ψ) ↔ M.Satisfies w φ ∨ M.Satisfies w ψ := by
  rw [InterpretabilityFormula.or_def, satisfies_imp, satisfies_neg]; tauto

@[simp, grind =] lemma satisfies_and (φ ψ : InterpretabilityFormula P) :
    M.Satisfies w (φ.and ψ) ↔ M.Satisfies w φ ∧ M.Satisfies w ψ := by
  rw [InterpretabilityFormula.and_def, satisfies_neg, satisfies_imp, satisfies_neg]; tauto

@[simp, grind =] lemma satisfies_iff (φ ψ : InterpretabilityFormula P) :
    M.Satisfies w (φ.iff ψ) ↔ (M.Satisfies w φ ↔ M.Satisfies w ψ) := by
  rw [InterpretabilityFormula.iff_def, satisfies_and, satisfies_imp, satisfies_imp]; tauto

@[simp, grind =] lemma satisfies_box (φ : InterpretabilityFormula P) :
    M.Satisfies w φ.box ↔ ∀ v, M.rel w v → M.Satisfies v φ := by
  rw [InterpretabilityFormula.box_def, satisfies_rhd]
  exact ⟨fun h v hwv ↦ by by_contra hnv; exact (h v hwv hnv).choose_spec.2,
    fun h v hwv hnv ↦ False.elim (hnv (h v hwv))⟩

@[simp, grind =] lemma satisfies_diamond (φ : InterpretabilityFormula P) :
    M.Satisfies w φ.diamond ↔ ∃ v, M.rel w v ∧ M.Satisfies v φ := by
  rw [InterpretabilityFormula.diamond_def, satisfies_neg, satisfies_box]
  simp only [satisfies_neg, not_forall, Classical.not_not, exists_prop]

@[simp, grind =] lemma satisfies_boxIter (n : ℕ) (φ : InterpretabilityFormula P) :
    M.Satisfies w (InterpretabilityFormula.boxIter n φ) ↔
      ∀ v, KripkeFrame.relIter M.rel n w v → M.Satisfies v φ := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    simp only [InterpretabilityFormula.boxIter_succ, satisfies_box, ih,
      KripkeFrame.relIter_succ, forall_exists_index, and_imp]
    exact ⟨fun h v u hwu huv ↦ h u hwu v huv, fun h u hwu v huv ↦ h v u hwu huv⟩

@[simp, grind =] lemma satisfies_boxdot (φ : InterpretabilityFormula P) :
    M.Satisfies w φ.boxdot ↔ M.Satisfies w φ ∧ ∀ v, M.rel w v → M.Satisfies v φ := by
  rw [InterpretabilityFormula.boxdot_def, satisfies_and, satisfies_box]

@[simp, grind =] lemma satisfies_conjList (l : List (InterpretabilityFormula P)) :
    M.Satisfies w (InterpretabilityFormula.conjList l) ↔ ∀ φ ∈ l, M.Satisfies w φ := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

@[simp, grind =] lemma satisfies_disjList (l : List (InterpretabilityFormula P)) :
    M.Satisfies w (InterpretabilityFormula.disjList l) ↔ ∃ φ ∈ l, M.Satisfies w φ := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

/-- Symmetric existential characterization of $\triangleright$ in `ValuedILVeltmanFrame`. -/
theorem satisfies_rhd_iff_exists (φ ψ : InterpretabilityFormula P) :
    M.Satisfies w (φ.rhd ψ) ↔ ∀ v, M.rel w v →
      (∃ z, M.srel w v z ∧ M.Satisfies z φ) → (∃ z, M.srel w v z ∧ M.Satisfies z ψ) := by
  refine ⟨fun h v _ ⟨z, hvz, hzφ⟩ ↦ ?_, fun h v hwv hvφ ↦ h v hwv ⟨v, M.srel_refl hwv, hvφ⟩⟩
  obtain ⟨z', hzz', hz'ψ⟩ := h z (M.srel_mem_right hvz) hzφ; exact ⟨z', M.srel_trans hvz hzz', hz'ψ⟩
end SatisfiesSimp

/-- Validity $M \models \varphi$: `φ` holds at every world of `M`. -/
@[expose] def Valid (M : ValuedILVeltmanFrame W P) (φ : InterpretabilityFormula P) : Prop :=
  ∀ w : W, M.Satisfies w φ

lemma valid_def (M : ValuedILVeltmanFrame W P) (φ : InterpretabilityFormula P) :
    M.Valid φ = ∀ w : W, M.Satisfies w φ := rfl

lemma valid_iff {M : ValuedILVeltmanFrame W P} {φ : InterpretabilityFormula P} :
    M.Valid φ ↔ ∀ w : W, M.Satisfies w φ := Iff.rfl

/-- Translation of unimodal formulas preserves Kripke satisfaction on `(M.rel, M.val)`. -/
theorem satisfies_ofUnimodal_iff (M : ValuedILVeltmanFrame W P) (w : W) (φ : UnimodalFormula P) :
    M.Satisfies w (InterpretabilityFormula.ofUnimodal φ) ↔
      UnimodalFormula.satisfies M.rel M.val w φ := by
  induction φ generalizing w with
  | var _ | bot => rfl | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂] | box _ ih => simp [ih]
end ValuedILVeltmanFrame

/-- Forgetful embedding from an $\mathbf{ILM}$ `VeltmanFrame` to an `ILVeltmanFrame`. -/
@[expose] def toILVeltmanFrame {W : Type*} (F : VeltmanFrame W) : ILVeltmanFrame W where
  relSet w := {u | F.rel w u}; srelSet w u := {v | F.srel w u v}
  wf_inv := F.wf_inv; srel_mem_left := F.srel_mem_left
  srel_mem_right := F.srel_mem_right; srel_refl := F.srel_refl
  srel_trans := F.srel_trans; rel_trans_srel := F.rel_trans_srel

lemma toILVeltmanFrame_def {W : Type*} (F : VeltmanFrame W) :
    toILVeltmanFrame F = ⟨fun w ↦ {u | F.rel w u}, fun w u ↦ {v | F.srel w u v},
      F.wf_inv, F.srel_mem_left, F.srel_mem_right, F.srel_refl, F.srel_trans,
      F.rel_trans_srel⟩ := rfl

/-- Forgetful embedding from a `ValuedVeltmanFrame` to a `ValuedILVeltmanFrame`. -/
@[expose] def toValuedILVeltmanFrame {W P : Type*} (M : ValuedVeltmanFrame W P) :
    ValuedILVeltmanFrame W P where
  toILVeltmanFrame := toILVeltmanFrame M.toVeltmanFrame; nonempty := M.nonempty; val := M.val

lemma toValuedILVeltmanFrame_def {W P : Type*} (M : ValuedVeltmanFrame W P) :
    toValuedILVeltmanFrame M =
      { toILVeltmanFrame := toILVeltmanFrame M.toVeltmanFrame,
        nonempty := M.nonempty, val := M.val } := rfl

@[simp, grind =] theorem satisfies_toValuedILVeltmanFrame_iff {W P : Type*}
    (M : ValuedVeltmanFrame W P) (w : W) (φ : InterpretabilityFormula P) :
    (toValuedILVeltmanFrame M).Satisfies w φ ↔ M.Satisfies w φ := by
  induction φ generalizing w with
  | var _ | bot => rfl | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | rhd _ _ ih₁ ih₂ =>
    simp only [ValuedILVeltmanFrame.satisfies_rhd, ValuedVeltmanFrame.satisfies_rhd]
    exact forall₂_congr fun v _ ↦ imp_congr (ih₁ v)
      (exists_congr fun z ↦ and_congr_right fun _ ↦ ih₂ z)

@[simp, grind =] theorem valid_toValuedILVeltmanFrame_iff {W P : Type*}
    (M : ValuedVeltmanFrame W P) (φ : InterpretabilityFormula P) :
    (toValuedILVeltmanFrame M).Valid φ ↔ M.Valid φ := by
  simp [ValuedILVeltmanFrame.valid_iff, ValuedILVeltmanFrame.valid_iff]

/-- Base axiom schemata of Visser's core interpretability logic $\mathbf{IL}$. -/
inductive ILBaseAxiom {P : Type*} : InterpretabilityFormula P → Prop
  | taut {φ : InterpretabilityFormula P} (h : InterpretabilityFormula.IsTautology φ) :
      ILBaseAxiom φ
  | axK (φ ψ : InterpretabilityFormula P) : ILBaseAxiom ((φ.imp ψ).box.imp (φ.box.imp ψ.box))
  | ax4 (φ : InterpretabilityFormula P) : ILBaseAxiom (φ.box.imp φ.box.box)
  | axLoeb (φ : InterpretabilityFormula P) : ILBaseAxiom ((φ.box.imp φ).box.imp φ.box)
  | axJ1 (φ ψ : InterpretabilityFormula P) : ILBaseAxiom ((φ.imp ψ).box.imp (φ.rhd ψ))
  | axJ2 (φ ψ χ : InterpretabilityFormula P) :
      ILBaseAxiom (((φ.rhd ψ).and (ψ.rhd χ)).imp (φ.rhd χ))
  | axJ3 (φ ψ χ : InterpretabilityFormula P) :
      ILBaseAxiom (((φ.rhd χ).and (ψ.rhd χ)).imp ((φ.or ψ).rhd χ))
  | axJ5 (φ : InterpretabilityFormula P) : ILBaseAxiom (φ.diamond.rhd φ)

/-- Necessitation-free Hilbert derivability $\Gamma \vdash_{\mathbf{IL}} \varphi$ in Visser's
core interpretability logic $\mathbf{IL}$ (omitting Montagna's axiom schema $\mathrm{M}$). -/
inductive DerivesIL {P : Type*} (Γ : Set (InterpretabilityFormula P)) :
    InterpretabilityFormula P → Prop
  | hyp {φ : InterpretabilityFormula P} (h : φ ∈ Γ) : DerivesIL Γ φ
  | ax (n : ℕ) {φ : InterpretabilityFormula P} (h : ILBaseAxiom φ) :
      DerivesIL Γ (InterpretabilityFormula.boxIter n φ)
  | mp {φ ψ : InterpretabilityFormula P} :
      DerivesIL Γ (φ.imp ψ) → DerivesIL Γ φ → DerivesIL Γ ψ

/-- Every classical propositional derivation embeds into `DerivesIL`. -/
theorem DerivesCL.toIL {P : Type*} {Γ : Set (InterpretabilityFormula P)}
    {φ : InterpretabilityFormula P} (h : InterpretabilityFormula.DerivesCL Γ φ) :
    DerivesIL Γ φ := by
  induction h with
  | hyp h => exact .hyp h | axK α β => exact .ax 0 (.taut (.axK α β))
  | axS α β γ => exact .ax 0 (.taut (.axS α β γ))
  | axDNE α => exact .ax 0 (.taut (.axDNE α)) | mp _ _ i₁ i₂ => exact .mp i₁ i₂

section SystemIL
open InterpretabilityFormula
variable {P : Type*}

private lemma il_taut {φ : InterpretabilityFormula P}
    (h : ∀ vVar vRhd, propEval vVar vRhd φ = true) : IsTautology φ :=
  (isTautology_iff_forall_propEval φ).mpr h

private lemma il_ax_taut {Γ : Set (InterpretabilityFormula P)} {φ : InterpretabilityFormula P}
    (h : ∀ vVar vRhd, propEval vVar vRhd φ = true) : DerivesIL Γ φ := .ax 0 (.taut (il_taut h))

private lemma il_box_taut {Γ : Set (InterpretabilityFormula P)} {φ : InterpretabilityFormula P}
    (h : ∀ vVar vRhd, propEval vVar vRhd φ = true) : DerivesIL Γ φ.box := .ax 1 (.taut (il_taut h))

/-- Uniform substitution preserves `ILBaseAxiom`. -/
theorem ILBaseAxiom.subst {Q : Type*} {φ : InterpretabilityFormula P}
    (σ : P → InterpretabilityFormula Q) (h : ILBaseAxiom φ) :
    ILBaseAxiom (InterpretabilityFormula.subst σ φ) := by
  cases h with
  | taut ht => exact .taut (by simpa [isTautology_iff] using ht.subst σ)
  | axK _ _ => exact .axK _ _ | ax4 _ => exact .ax4 _ | axLoeb _ => exact .axLoeb _
  | axJ1 _ _ => exact .axJ1 _ _ | axJ2 _ _ _ => exact .axJ2 _ _ _
  | axJ3 _ _ _ => exact .axJ3 _ _ _ | axJ5 _ => exact .axJ5 _

/-- Monotonicity of `DerivesIL` under hypothesis inclusion. -/
theorem DerivesIL.mono {Γ₁ Γ₂ : Set (InterpretabilityFormula P)} (hsub : Γ₁ ⊆ Γ₂)
    {φ : InterpretabilityFormula P} (h : DerivesIL Γ₁ φ) : DerivesIL Γ₂ φ := by
  induction h with
  | hyp h => exact .hyp (hsub h) | ax n h => exact .ax n h | mp _ _ i₁ i₂ => exact .mp i₁ i₂

/-- Deduction theorem for `DerivesIL`: `Γ ⊢ φ → ψ` if and only if `insert φ Γ ⊢ ψ`. -/
theorem derivesIL_imp_iff (Γ : Set (InterpretabilityFormula P))
    (φ ψ : InterpretabilityFormula P) : DerivesIL Γ (φ.imp ψ) ↔ DerivesIL (insert φ Γ) ψ := by
  refine ⟨fun h ↦ .mp (h.mono (Set.subset_insert φ Γ)) (.hyp (Set.mem_insert φ Γ)), fun h ↦ ?_⟩
  induction h with
  | hyp hm => rcases Set.mem_insert_iff.mp hm with rfl | hΓ
              exacts [.ax 0 (.taut (DerivesCL.id ∅ _)), .mp (.ax 0 (.taut (.axK _ φ))) (.hyp hΓ)]
  | ax n h => exact .mp (.ax 0 (.taut (.axK _ φ))) (.ax n h)
  | mp _ _ i₁ i₂ => exact .mp (.mp (.ax 0 (.taut (.axS φ _ _))) i₁) i₂

/-- Finite-subset compactness of `DerivesIL`. -/
theorem derivesIL_iff_exists_finset (Γ : Set (InterpretabilityFormula P))
    (φ : InterpretabilityFormula P) : DerivesIL Γ φ ↔
      ∃ Δ : Finset (InterpretabilityFormula P), (↑Δ : Set _) ⊆ Γ ∧ DerivesIL (↑Δ) φ := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨_, hΔ, hd⟩ ↦ hd.mono hΔ⟩
  induction h with
  | @hyp ψ hm => exact ⟨{ψ}, by simpa using hm, .hyp (by simp)⟩
  | ax n h => exact ⟨∅, by simp, .ax n h⟩
  | mp _ _ i₁ i₂ =>
    rcases i₁ with ⟨Δ₁, h₁, d₁⟩; rcases i₂ with ⟨Δ₂, h₂, d₂⟩
    exact ⟨Δ₁ ∪ Δ₂, by rw [Finset.coe_union]; exact Set.union_subset h₁ h₂,
      .mp (d₁.mono (by rw [Finset.coe_union]; exact Set.subset_union_left))
        (d₂.mono (by rw [Finset.coe_union]; exact Set.subset_union_right))⟩

/-- Admissibility of the necessitation rule for `DerivesIL`. -/
theorem DerivesIL.nec {φ : InterpretabilityFormula P} (h : DerivesIL ∅ φ) : DerivesIL ∅ φ.box := by
  induction h with
  | hyp hm => exact False.elim hm
  | ax n h => rw [← boxIter_succ]; exact .ax (n + 1) h
  | mp _ _ i₁ i₂ => exact .mp (.mp (.ax 0 (.axK _ _)) i₁) i₂

/-- Uniform substitution preserves `DerivesIL` derivability. -/
theorem DerivesIL.subst {Q : Type*} {Γ : Set (InterpretabilityFormula P)}
    {φ : InterpretabilityFormula P} (σ : P → InterpretabilityFormula Q) (h : DerivesIL Γ φ) :
    DerivesIL (InterpretabilityFormula.subst σ '' Γ) (InterpretabilityFormula.subst σ φ) := by
  induction h with
  | hyp hm => exact .hyp ⟨_, hm, rfl⟩
  | ax n h => rw [subst_boxIter]; exact .ax n (h.subst σ)
  | mp _ _ i₁ i₂ => exact .mp i₁ i₂

/-- Conjunction introduction in `DerivesIL`. -/
theorem DerivesIL.and_intro {Γ : Set (InterpretabilityFormula P)} {φ ψ : InterpretabilityFormula P}
    (h₁ : DerivesIL Γ φ) (h₂ : DerivesIL Γ ψ) : DerivesIL Γ (φ.and ψ) :=
  .mp (.mp (il_ax_taut fun _ _ ↦ by simp [propEval_imp, propEval_and]; grind) h₁) h₂

/-- Biconditional introduction in `DerivesIL`. -/
theorem DerivesIL.iff_intro {Γ : Set (InterpretabilityFormula P)} {φ ψ : InterpretabilityFormula P}
    (h₁ : DerivesIL Γ (φ.imp ψ)) (h₂ : DerivesIL Γ (ψ.imp φ)) : DerivesIL Γ (φ.iff ψ) :=
  h₁.and_intro h₂

/-- Implication transitivity in `DerivesIL`. -/
theorem DerivesIL.imp_trans {Γ : Set (InterpretabilityFormula P)}
    {φ ψ χ : InterpretabilityFormula P} (h₁ : DerivesIL Γ (φ.imp ψ))
    (h₂ : DerivesIL Γ (ψ.imp χ)) : DerivesIL Γ (φ.imp χ) :=
  .mp (.mp (il_ax_taut fun _ _ ↦ by simp [propEval_imp]; grind) h₁) h₂

/-- Transitivity of $\triangleright$ in `DerivesIL`. -/
theorem DerivesIL.rhd_trans {Γ : Set (InterpretabilityFormula P)}
    {φ ψ χ : InterpretabilityFormula P} (h₁ : DerivesIL Γ (φ.rhd ψ))
    (h₂ : DerivesIL Γ (ψ.rhd χ)) : DerivesIL Γ (φ.rhd χ) :=
  .mp (.ax 0 (.axJ2 φ ψ χ)) (h₁.and_intro h₂)

/-- Box monotonicity in `DerivesIL`. -/
theorem DerivesIL.box_mono {Γ : Set (InterpretabilityFormula P)}
    {φ ψ : InterpretabilityFormula P} (h : DerivesIL Γ (φ.imp ψ).box) :
    DerivesIL Γ (φ.box.imp ψ.box) := .mp (.ax 0 (.axK φ ψ)) h

/-- Reflexivity of interpretability: $\vdash_{\mathbf{IL}} \varphi \triangleright \varphi$. -/
theorem derivesIL_rhd_refl (φ : InterpretabilityFormula P) : DerivesIL ∅ (φ.rhd φ) :=
  .mp (.ax 0 (.axJ1 φ φ)) (.ax 1 (.taut (DerivesCL.id ∅ φ)))

/-- Falsum interprets every formula: $\vdash_{\mathbf{IL}} \bot \triangleright \varphi$. -/
theorem derivesIL_bot_rhd (φ : InterpretabilityFormula P) :
    DerivesIL ∅ ((bot : InterpretabilityFormula P).rhd φ) :=
  .mp (.ax 0 (.axJ1 .bot φ)) (.ax 1 (.taut (DerivesCL.efq ∅ φ)))

/-- Derived principle $\mathrm{J4}$: $\vdash_{\mathbf{IL}} (\varphi \triangleright \psi) \to
(\Diamond \varphi \to \Diamond \psi)$. -/
theorem derivesIL_J4 (φ ψ : InterpretabilityFormula P) :
    DerivesIL ∅ ((φ.rhd ψ).imp (φ.diamond.imp ψ.diamond)) := by
  have h1 : DerivesIL ∅ (φ.neg.neg.rhd φ) := .mp (.ax 0 (.axJ1 _ _)) (.ax 1 (.taut (.axDNE φ)))
  have h2 : DerivesIL ∅ (ψ.rhd ψ.neg.neg) :=
    .mp (.ax 0 (.axJ1 _ _)) (il_box_taut fun _ _ ↦ by simp [propEval_imp, propEval_neg])
  have hbox : DerivesIL ∅ ((φ.rhd ψ).imp (ψ.neg.box.imp φ.neg.box)) := by
    rw [derivesIL_imp_iff, derivesIL_imp_iff]
    exact (((h1.mono (Set.empty_subset _)).rhd_trans
      (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))).rhd_trans
      (h2.mono (Set.empty_subset _))).rhd_trans (.hyp (Set.mem_insert _ _))
  rw [diamond_def, diamond_def]
  exact hbox.imp_trans (il_ax_taut fun _ _ ↦ by simp [propEval_imp, propEval_neg]; grind)

/-- Key de Jongh–Veltman principle in $\mathbf{IL}$:
$\vdash_{\mathbf{IL}} \varphi \triangleright (\varphi \land \Box \neg \varphi)$. -/
theorem derivesIL_rhd_and_box_neg (φ : InterpretabilityFormula P) :
    DerivesIL ∅ (φ.rhd (φ.and φ.neg.box)) := by
  set ψ : InterpretabilityFormula P := φ.and φ.neg.box
  have hdm : DerivesIL ∅ (ψ.neg.imp (φ.neg.box.imp φ.neg)).box := il_box_taut fun _ _ ↦ by
    simp [ψ, propEval_imp, propEval_neg, propEval_and]; grind
  have hdia : DerivesIL ∅ (φ.diamond.imp ψ.diamond) := by
    rw [diamond_def, diamond_def]
    exact .mp (il_ax_taut fun _ _ ↦ by simp [propEval_imp, propEval_neg]; grind)
      ((DerivesIL.box_mono hdm).imp_trans (.ax 0 (.axLoeb φ.neg)))
  have hdisj : DerivesIL ∅ ((ψ.or φ.diamond).rhd ψ) := .mp (.ax 0 (.axJ3 ψ φ.diamond ψ))
    ((derivesIL_rhd_refl ψ).and_intro
      ((DerivesIL.mp (.ax 0 (.axJ1 φ.diamond ψ.diamond)) hdia.nec).rhd_trans (.ax 0 (.axJ5 ψ))))
  have hsplit : DerivesIL ∅ (φ.imp (ψ.or φ.diamond)).box := il_box_taut fun _ _ ↦ by
    simp [ψ, diamond_def, propEval_imp, propEval_or, propEval_and, propEval_neg]; grind
  exact (DerivesIL.mp (.ax 0 (.axJ1 φ (ψ.or φ.diamond))) hsplit).rhd_trans hdisj

/-- Finite disjunction splitting on the left of $\triangleright$ in $\mathbf{IL}$. -/
theorem derivesIL_rhd_disjList {Γ : Set (InterpretabilityFormula P)}
    (l : List (InterpretabilityFormula P)) (ψ : InterpretabilityFormula P)
    (h : ∀ φ ∈ l, DerivesIL Γ (φ.rhd ψ)) : DerivesIL Γ ((disjList l).rhd ψ) := by
  induction l with
  | nil => exact (derivesIL_bot_rhd ψ).mono (Set.empty_subset _)
  | cons φ tl ih =>
    exact .mp (.ax 0 (.axJ3 φ (disjList tl) ψ))
      ((h φ List.mem_cons_self).and_intro (ih fun χ hχ ↦ h χ (List.mem_cons_of_mem φ hχ)))

private lemma derivesIL_box_conjList_imp (l : List (InterpretabilityFormula P)) :
    DerivesIL ∅ ((conjList (l.map box)).imp (conjList l).box) := by
  induction l with
  | nil => exact .mp (.ax 0 (.taut (.axK _ _))) (.ax 1 (.taut (DerivesCL.id ∅ .bot)))
  | cons φ tl ih =>
    have h1 : DerivesIL ∅ (φ.box.imp ((conjList tl).box.imp (φ.and (conjList tl)).box)) :=
      (DerivesIL.box_mono (il_box_taut fun _ _ ↦ by
        simp [propEval_imp, propEval_and]; grind)).imp_trans (.ax 0 (.axK (conjList tl) _))
    exact .mp (.mp (il_ax_taut fun _ _ ↦ by simp [propEval_imp, propEval_and]; grind) ih) h1

/-- Congruence of $\triangleright$ under boxed biconditionals in an arbitrary context `Γ`. -/
theorem derivesIL_rhd_congr_ctx {Γ : Set (InterpretabilityFormula P)}
    {φ₁ φ₂ ψ₁ ψ₂ : InterpretabilityFormula P}
    (hφ : DerivesIL Γ (φ₁.iff φ₂).box) (hψ : DerivesIL Γ (ψ₁.iff ψ₂).box) :
    DerivesIL Γ ((φ₁.rhd ψ₁).iff (φ₂.rhd ψ₂)) := by
  have il_l (α β : InterpretabilityFormula P) : DerivesIL Γ ((α.iff β).imp (α.imp β)).box :=
    il_box_taut fun _ _ ↦ by simp [propEval_imp, propEval_iff]; grind
  have il_r (α β : InterpretabilityFormula P) : DerivesIL Γ ((α.iff β).imp (β.imp α)).box :=
    il_box_taut fun _ _ ↦ by simp [propEval_imp, propEval_iff]; grind
  have h12 := DerivesIL.mp (.ax 0 (.axJ1 _ _)) (.mp (.box_mono (il_l _ _)) hφ)
  have h21 := DerivesIL.mp (.ax 0 (.axJ1 _ _)) (.mp (.box_mono (il_r _ _)) hφ)
  have g12 := DerivesIL.mp (.ax 0 (.axJ1 _ _)) (.mp (.box_mono (il_l _ _)) hψ)
  have g21 := DerivesIL.mp (.ax 0 (.axJ1 _ _)) (.mp (.box_mono (il_r _ _)) hψ)
  exact ((derivesIL_imp_iff _ _ _).mpr (((h21.mono (Set.subset_insert _ _)).rhd_trans
    (.hyp (Set.mem_insert _ _))).rhd_trans (g12.mono (Set.subset_insert _ _)))).iff_intro
      ((derivesIL_imp_iff _ _ _).mpr (((h12.mono (Set.subset_insert _ _)).rhd_trans
        (.hyp (Set.mem_insert _ _))).rhd_trans (g21.mono (Set.subset_insert _ _))))

private lemma validIL_boxIter_of_valid {W : Type*} (M : ValuedILVeltmanFrame W P)
    (n : ℕ) {φ : InterpretabilityFormula P} (h : M.Valid φ) : M.Valid (boxIter n φ) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact fun w ↦ (M.satisfies_box w _).mpr fun v _ ↦ ih v

private lemma validIL_of_isTautology {W : Type*} (M : ValuedILVeltmanFrame W P)
    {φ : InterpretabilityFormula P} (h : IsTautology φ) : M.Valid φ := by
  classical
  intro w; let vV : P → Bool := fun p ↦ decide (w ∈ M.val p)
  let vR : InterpretabilityFormula P → InterpretabilityFormula P → Bool :=
    fun α β ↦ decide (M.Satisfies w (α.rhd β))
  have heq : ∀ ψ, propEval vV vR ψ = true ↔ M.Satisfies w ψ := fun ψ ↦ by
    induction ψ with
    | var _ | bot | rhd _ _ => simp [vV, vR]
    | imp _ _ ihα ihβ => rw [propEval_imp_eq_true_iff, ihα, ihβ, M.satisfies_imp]
  exact (heq φ).mp ((isTautology_iff_forall_propEval φ).mp h vV vR)

open ValuedILVeltmanFrame in
private lemma validIL_of_ax {W : Type*} (M : ValuedILVeltmanFrame W P)
    {φ : InterpretabilityFormula P} (h : ILBaseAxiom φ) : M.Valid φ := by
  cases h with
  | taut ht => exact validIL_of_isTautology M ht
  | axK _ _ =>
    simp only [valid_iff, satisfies_imp, satisfies_box]
    exact fun _ h1 h2 v hwv ↦ h1 v hwv (h2 v hwv)
  | ax4 _ =>
    simp only [valid_iff, satisfies_imp, satisfies_box]
    exact fun _ h1 u hwu v huv ↦ h1 v (M.rel_trans hwu huv)
  | axLoeb α =>
    simp only [valid_iff, satisfies_imp, satisfies_box]
    exact fun w h1 v hwv ↦ M.wf_inv.induction (C := fun x ↦ M.rel w x → M.Satisfies x α) v
      (fun x ih hwx ↦ h1 x hwx fun z hxz ↦ ih z hxz (M.rel_trans hwx hxz)) hwv
  | axJ1 _ _ =>
    simp only [valid_iff, satisfies_imp, satisfies_box, satisfies_rhd]
    exact fun _ h1 v hwv hv ↦ ⟨v, M.srel_refl hwv, h1 v hwv hv⟩
  | axJ2 _ _ _ =>
    simp only [valid_iff, satisfies_imp, satisfies_and, satisfies_rhd]
    rintro w ⟨hαβ, hβγ⟩ v hwv hv; obtain ⟨u, hvu, hu⟩ := hαβ v hwv hv
    obtain ⟨z, huz, hz⟩ := hβγ u (M.srel_mem_right hvu) hu; exact ⟨z, M.srel_trans hvu huz, hz⟩
  | axJ3 _ _ _ =>
    simp only [valid_iff, satisfies_imp, satisfies_and, satisfies_rhd, satisfies_or]
    rintro w ⟨hαγ, hβγ⟩ v hwv (hα | hβ); exacts [hαγ v hwv hα, hβγ v hwv hβ]
  | axJ5 _ =>
    simp only [valid_iff, satisfies_rhd, satisfies_diamond]
    rintro w v hwv ⟨u, hvu, hu⟩; exact ⟨u, M.rel_trans_srel hwv hvu, hu⟩

/-- Soundness of $\mathbf{IL}$ with respect to valued $\mathbf{IL}$-Veltman frames. -/
theorem sound_IL_veltman {W : Type*} (M : ValuedILVeltmanFrame W P)
    {φ : InterpretabilityFormula P} (h : DerivesIL ∅ φ) : M.Valid φ := by
  induction h with
  | hyp hm => exact False.elim hm
  | ax n hax => exact validIL_boxIter_of_valid M n (validIL_of_ax M hax)
  | mp _ _ i₁ i₂ => exact fun w ↦ i₁ w (i₂ w)

/-! ### Finite Veltman Completeness of $\mathbf{IL}$ -/

private lemma derivesIL_iff_derivesCL_union {Γ : Set (InterpretabilityFormula P)}
    {φ : InterpretabilityFormula P} :
    DerivesIL Γ φ ↔ InterpretabilityFormula.DerivesCL (Γ ∪ {ψ | DerivesIL ∅ ψ}) φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | hyp h => exact .hyp (Or.inl h)
    | ax n h => exact .hyp (Or.inr (.ax n h))
    | mp _ _ i₁ i₂ => exact .mp i₁ i₂
  · induction h with
    | hyp h => rcases h with h | h; exacts [.hyp h, h.mono (Set.empty_subset Γ)]
    | axK α β => exact .ax 0 (.taut (.axK α β))
    | axS α β γ => exact .ax 0 (.taut (.axS α β γ))
    | axDNE α => exact .ax 0 (.taut (.axDNE α))
    | mp _ _ i₁ i₂ => exact .mp i₁ i₂

private lemma derivesIL_conjList_imp_iff (l : List (InterpretabilityFormula P))
    (φ : InterpretabilityFormula P) :
    DerivesIL ∅ ((conjList l).imp φ) ↔ DerivesIL {ψ | ψ ∈ l} φ := by
  induction l generalizing φ with
  | nil =>
    have hset : ({ψ : InterpretabilityFormula P | ψ ∈ ([] : List _)} : Set _) = ∅ := by ext; simp
    rw [conjList_nil, hset]
    exact ⟨fun h ↦ .mp h (.ax 0 (.taut (DerivesCL.id ∅ .bot))),
      fun h ↦ .mp (.ax 0 (.taut (.axK φ .top))) h⟩
  | cons a l ih =>
    have hset : ({ψ : InterpretabilityFormula P | ψ ∈ a :: l} : Set _) =
        insert a {ψ : InterpretabilityFormula P | ψ ∈ l} := by ext; simp
    rw [conjList_cons, hset, ← derivesIL_imp_iff, ← ih (a.imp φ)]
    refine ⟨fun h ↦ .mp (il_ax_taut fun _ _ ↦ ?_) h, fun h ↦ .mp (il_ax_taut fun _ _ ↦ ?_) h⟩ <;>
    · simp [propEval_imp, propEval_and]; grind

private lemma derivesIL_iff_exists_conjList {Γ : Set (InterpretabilityFormula P)}
    {φ : InterpretabilityFormula P} :
    DerivesIL Γ φ ↔ ∃ l : List (InterpretabilityFormula P),
      (∀ ψ ∈ l, ψ ∈ Γ) ∧ DerivesIL ∅ ((conjList l).imp φ) := by
  refine ⟨fun h ↦ ?_, fun ⟨l, hl, hd⟩ ↦ ((derivesIL_conjList_imp_iff l φ).mp hd).mono fun _ ↦ hl _⟩
  classical
  obtain ⟨Δ, hΔ, hd⟩ := (derivesIL_iff_exists_finset Γ φ).mp h
  refine ⟨Δ.toList, fun ψ hψ ↦ hΔ (Finset.mem_toList.mp hψ), ?_⟩
  rw [derivesIL_conjList_imp_iff]; exact hd.mono fun _ hψ ↦ Finset.mem_toList.mpr hψ

/-- $\mathbf{IL}$-consistency: `Γ` does not derive `bot` in `DerivesIL`. -/
@[expose] def IsConsistentIL (Γ : Set (InterpretabilityFormula P)) : Prop := ¬ DerivesIL Γ .bot

lemma isConsistentIL_def (Γ : Set (InterpretabilityFormula P)) :
    IsConsistentIL Γ = ¬ DerivesIL Γ .bot := rfl

@[simp, grind =] lemma isConsistentIL_iff {Γ : Set (InterpretabilityFormula P)} :
    IsConsistentIL Γ ↔ ¬ DerivesIL Γ .bot := Iff.rfl

/-- Maximal $\mathbf{IL}$-consistency. -/
@[expose] def IsMaximalConsistentIL (M : Set (InterpretabilityFormula P)) : Prop :=
  IsConsistentIL M ∧ ∀ φ : InterpretabilityFormula P, IsConsistentIL (insert φ M) → φ ∈ M

lemma isMaximalConsistentIL_def (M : Set (InterpretabilityFormula P)) : IsMaximalConsistentIL M =
    (IsConsistentIL M ∧ ∀ φ : InterpretabilityFormula P, IsConsistentIL (insert φ M) → φ ∈ M) := rfl

@[grind =] lemma isMaximalConsistentIL_iff {M : Set (InterpretabilityFormula P)} :
    IsMaximalConsistentIL M ↔
      IsConsistentIL M ∧ ∀ φ : InterpretabilityFormula P, IsConsistentIL (insert φ M) → φ ∈ M :=
  Iff.rfl

/-- Lindenbaum's lemma for `DerivesIL`. -/
theorem exists_isMaximalConsistentIL_superset {Γ : Set (InterpretabilityFormula P)}
    (hcons : IsConsistentIL Γ) :
    ∃ M : Set (InterpretabilityFormula P), Γ ⊆ M ∧ IsMaximalConsistentIL M := by
  obtain ⟨M, hsub, hMCL⟩ := exists_isMaximalConsistentCL_superset
    (fun hbot ↦ hcons (derivesIL_iff_derivesCL_union.mpr hbot))
  have hthms : {ψ : InterpretabilityFormula P | DerivesIL ∅ ψ} ⊆ M :=
    Set.subset_union_right.trans hsub
  refine ⟨M, Set.subset_union_left.trans hsub,
    fun hbot ↦ hMCL.1 ((Set.union_eq_left.mpr hthms) ▸ derivesIL_iff_derivesCL_union.mp hbot),
    fun φ hconsφ ↦ hMCL.2 φ fun hbot ↦ ?_⟩
  have hins : insert φ M ∪ {ψ | DerivesIL ∅ ψ} = insert φ M :=
    Set.union_eq_left.mpr (hthms.trans (Set.subset_insert φ M))
  exact hconsφ (derivesIL_iff_derivesCL_union.mpr (hins.symm ▸ hbot))

private lemma IsMaximalConsistentIL.mem_of_derivesIL {M : Set (InterpretabilityFormula P)}
    (hM : IsMaximalConsistentIL M) {φ : InterpretabilityFormula P} (h : DerivesIL M φ) : φ ∈ M :=
  hM.2 φ fun hbot ↦ hM.1 (.mp ((derivesIL_imp_iff M φ .bot).mpr hbot) h)

private lemma IsMaximalConsistentIL.theorem_mem {M : Set (InterpretabilityFormula P)}
    (hM : IsMaximalConsistentIL M) {φ : InterpretabilityFormula P} (h : DerivesIL ∅ φ) : φ ∈ M :=
  hM.mem_of_derivesIL (h.mono (Set.empty_subset M))

private lemma IsMaximalConsistentIL.isMaximalConsistentCL {M : Set (InterpretabilityFormula P)}
    (hM : IsMaximalConsistentIL M) : IsMaximalConsistentCL M := by
  have hthms : {ψ : InterpretabilityFormula P | DerivesIL ∅ ψ} ⊆ M := fun _ h ↦ hM.theorem_mem h
  refine ⟨fun hbot ↦ hM.1 (DerivesCL.toIL hbot), fun φ hconsφ ↦ hM.2 φ fun hbot ↦ ?_⟩
  have hins : insert φ M ∪ {ψ | DerivesIL ∅ ψ} = insert φ M :=
    Set.union_eq_left.mpr (hthms.trans (Set.subset_insert φ M))
  exact hconsφ (hins ▸ derivesIL_iff_derivesCL_union.mp hbot)

private lemma propEval_conjList_il (vV : P → Bool)
    (vR : InterpretabilityFormula P → InterpretabilityFormula P → Bool)
    (l : List (InterpretabilityFormula P)) :
    propEval vV vR (conjList l) = l.all (propEval vV vR) := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

private lemma propEval_disjList_il (vV : P → Bool)
    (vR : InterpretabilityFormula P → InterpretabilityFormula P → Bool)
    (l : List (InterpretabilityFormula P)) :
    propEval vV vR (disjList l) = l.any (propEval vV vR) := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

private def critSetIL (w : Set (InterpretabilityFormula P)) (X C : InterpretabilityFormula P) :
    Set (InterpretabilityFormula P) :=
  {ψ | box ψ ∈ w} ∪ {θ | ∃ ψ, box ψ ∈ w ∧ θ = box ψ} ∪ {X, X.neg.box} ∪
    {θ | ∃ γ, rhd γ C ∈ w ∧ θ = γ.neg}

private lemma rhd_mem_of_crit_list_bot_il {w : Set (InterpretabilityFormula P)}
    (hw : IsMaximalConsistentIL w) {X C : InterpretabilityFormula P}
    {l : List (InterpretabilityFormula P)} (hl : ∀ φ ∈ l, φ ∈ critSetIL w X C)
    (hd : DerivesIL ∅ ((conjList l).imp .bot)) : ((X.and X.neg.box).rhd C) ∈ w := by
  classical
  let lK := l.filter (fun φ ↦ decide (φ.box ∈ w))
  let lG := l.filterMap fun φ ↦
    if h : ∃ γ, rhd γ C ∈ w ∧ φ = γ.neg then some h.choose else none
  have hlK : ∀ θ ∈ lK, θ.box ∈ w := fun θ hθ ↦ by simpa [lK] using (List.mem_filter.mp hθ).2
  have hlG : ∀ γ ∈ lG, (γ.rhd C) ∈ w := fun γ hγ ↦ by
    rcases List.mem_filterMap.mp hγ with ⟨_, _, hm⟩
    split_ifs at hm with h; cases hm; exact h.choose_spec.1
  have hcov : ∀ φ ∈ l, φ ∈ lK ∨ φ = X ∨ φ = X.neg.box ∨ ∃ γ ∈ lG, φ = γ.neg := fun φ hφ ↦ by
    rcases hl φ hφ with ((hBox | ⟨ψ, hψ, rfl⟩) | (rfl | rfl)) | ⟨γ, hγ, rfl⟩
    · exact Or.inl (List.mem_filter.mpr ⟨hφ, decide_eq_true hBox⟩)
    · exact Or.inl (List.mem_filter.mpr ⟨hφ, decide_eq_true
        ((hw.isMaximalConsistentCL.imp_mem_iff _ _).mp (hw.theorem_mem (.ax 0 (.ax4 ψ))) hψ)⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · have hex : ∃ γ', rhd γ' C ∈ w ∧ γ.neg = γ'.neg := ⟨γ, hγ, rfl⟩
      exact Or.inr (Or.inr (Or.inr ⟨hex.choose,
        List.mem_filterMap.mpr ⟨γ.neg, hφ, by simp [hex]⟩, hex.choose_spec.2⟩))
  have hstep : DerivesIL ∅ ((conjList lK).box.imp ((X.and X.neg.box).imp (disjList lG)).box) := by
    refine (DerivesIL.mp (il_ax_taut fun v r ↦ ?_) hd).nec.box_mono
    simp only [propEval_imp, propEval_bot, Bool.or_false, propEval_conjList_il, propEval_and,
      propEval_disjList_il]
    by_cases h1 : l.all (propEval v r) = true; · simp [h1]
    by_cases h2 : lK.all (propEval v r) = true
    · by_cases h3 : (propEval v r X && propEval v r X.neg.box) = true
      · simp only [Bool.and_eq_true] at h3
        obtain ⟨φ, hφl, hφf⟩ := by simpa [List.all_eq_true] using h1
        have hdisj : lG.any (propEval v r) = true := by
          rcases hcov φ hφl with hφK | rfl | rfl | ⟨γ, hγG, rfl⟩
          · exact absurd (List.all_eq_true.mp h2 φ hφK) (by simp [hφf])
          · exact absurd h3.1 (by simp [hφf])
          · exact absurd h3.2 (by simp [hφf])
          · simp only [propEval_neg, Bool.not_eq_false'] at hφf
            exact List.any_eq_true.mpr ⟨γ, hγG, hφf⟩
        simp [h2, h3.1, h3.2, hdisj]
      · simp [h2, h3]
    · simp [h2]
  have hrhd1 : ((X.and X.neg.box).rhd (disjList lG)) ∈ w :=
    (hw.isMaximalConsistentCL.imp_mem_iff _ _).mp (hw.theorem_mem
      (((derivesIL_box_conjList_imp lK).imp_trans hstep).imp_trans (.ax 0 (.axJ1 _ _))))
      ((hw.isMaximalConsistentCL.conjList_mem_iff _).mpr fun η hη ↦ by
        rcases List.mem_map.mp hη with ⟨θ, hθ, rfl⟩; exact hlK θ hθ)
  exact hw.mem_of_derivesIL ((DerivesIL.hyp hrhd1).rhd_trans
    (.hyp (hw.mem_of_derivesIL (derivesIL_rhd_disjList lG C fun γ hγ ↦ .hyp (hlG γ hγ)))))

private lemma exists_critRel_aux {w : Set (InterpretabilityFormula P)}
    {X C : InterpretabilityFormula P} (hcons : IsConsistentIL (critSetIL w X C)) :
    ∃ u : Set (InterpretabilityFormula P), IsMaximalConsistentIL u ∧ critRel w u C ∧ X ∈ u ∧
      X.neg.box ∈ u := by
  obtain ⟨u, hsub, hu⟩ := exists_isMaximalConsistentIL_superset hcons
  exact ⟨u, hu, ⟨fun ψ hψ ↦ ⟨hsub (Or.inl (Or.inl (Or.inl hψ))),
    hsub (Or.inl (Or.inl (Or.inr ⟨ψ, hψ, rfl⟩)))⟩, fun γ hγ ↦ hsub (Or.inr ⟨γ, hγ, rfl⟩)⟩,
    hsub (Or.inl (Or.inr (Or.inl rfl))), hsub (Or.inl (Or.inr (Or.inr rfl)))⟩

private lemma exists_critRel_of_not_rhd_mem_il {w : Set (InterpretabilityFormula P)}
    (hw : IsMaximalConsistentIL w) {A B : InterpretabilityFormula P} (hnot : (A.rhd B) ∉ w) :
    ∃ u : Set (InterpretabilityFormula P), IsMaximalConsistentIL u ∧ critRel w u B ∧ A ∈ u ∧
      A.neg.box ∈ u :=
  exists_critRel_aux fun hbot ↦ by
    obtain ⟨l, hl, hd⟩ := derivesIL_iff_exists_conjList.mp hbot
    exact hnot (hw.mem_of_derivesIL (((derivesIL_rhd_and_box_neg A).mono
      (Set.empty_subset w)).rhd_trans (.hyp (rhd_mem_of_crit_list_bot_il hw hl hd))))

private lemma exists_critRel_of_rhd_mem_il {w u : Set (InterpretabilityFormula P)}
    (hw : IsMaximalConsistentIL w) (hu : IsMaximalConsistentIL u)
    {A B C : InterpretabilityFormula P} (hrhd : (A.rhd B) ∈ w) (hcrit : critRel w u C)
    (hAu : A ∈ u) : ∃ v : Set (InterpretabilityFormula P), IsMaximalConsistentIL v ∧
      critRel w v C ∧ B ∈ v ∧ B.neg.box ∈ v :=
  exists_critRel_aux fun hbot ↦ by
    obtain ⟨l, hl, hd⟩ := derivesIL_iff_exists_conjList.mp hbot
    have hAB' := hw.mem_of_derivesIL
      ((DerivesIL.hyp hrhd).rhd_trans ((derivesIL_rhd_and_box_neg B).mono (Set.empty_subset w)))
    have hAC := hw.mem_of_derivesIL
      ((DerivesIL.hyp hAB').rhd_trans (.hyp (rhd_mem_of_crit_list_bot_il hw hl hd)))
    exact (hu.isMaximalConsistentCL.neg_mem_iff A).mp (hcrit.2 A hAC) hAu

private lemma critRel_bot_iff_il {w u : Set (InterpretabilityFormula P)}
    (hw : IsMaximalConsistentIL w) :
    critRel w u .bot ↔ ∀ ψ : InterpretabilityFormula P, ψ.box ∈ w → ψ ∈ u ∧ ψ.box ∈ u := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun γ hγ ↦ ?_⟩⟩
  have h1 : DerivesIL ∅ (γ.neg.neg.rhd γ) := .mp (.ax 0 (.axJ1 _ _)) (.ax 1 (.taut (.axDNE γ)))
  exact (h γ.neg (hw.mem_of_derivesIL ((h1.mono (Set.empty_subset w)).rhd_trans (.hyp hγ)))).1

private lemma critRel_stepRel_trans_il {a u v : Set (InterpretabilityFormula P)}
    (ha : IsMaximalConsistentIL a) (hu : IsMaximalConsistentIL u) {C : InterpretabilityFormula P}
    (h : critRel a u C) (hgl : ∀ ψ : InterpretabilityFormula P, ψ.box ∈ u → ψ ∈ v ∧ ψ.box ∈ v) :
    critRel a v C := by
  refine ⟨fun ψ hψ ↦ hgl ψ (h.1 ψ hψ).2, fun γ hγ ↦ ?_⟩
  have hneg := h.2 γ.diamond (ha.mem_of_derivesIL ((DerivesIL.ax 0 (.axJ5 γ)).rhd_trans (.hyp hγ)))
  rw [diamond_def, hu.isMaximalConsistentCL.neg_mem_iff, hu.isMaximalConsistentCL.neg_mem_iff,
    Classical.not_not] at hneg
  exact (hgl γ.neg hneg).1

private noncomputable def ilDnfFormula {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → InterpretabilityFormula P) (f : (ι → Bool) → Bool) : InterpretabilityFormula P :=
  disjList (((Finset.univ : Finset (ι → Bool)).toList.filter f).map fun a ↦
    conjList ((Finset.univ : Finset ι).toList.map fun i ↦ if a i then g i else (g i).neg))

private lemma propEval_ilDnfFormula {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → InterpretabilityFormula P) (f : (ι → Bool) → Bool) (vV : P → Bool)
    (vR : InterpretabilityFormula P → InterpretabilityFormula P → Bool) :
    propEval vV vR (ilDnfFormula g f) = f (fun i ↦ propEval vV vR (g i)) := by
  have hmin : ∀ a : ι → Bool, propEval vV vR (conjList ((Finset.univ : Finset ι).toList.map
        fun i ↦ if a i then g i else (g i).neg)) = true ↔
      (fun i ↦ propEval vV vR (g i)) = a := fun a ↦ by
    simp only [propEval_conjList_il, List.all_map, List.all_eq_true, Finset.mem_toList,
      Finset.mem_univ, forall_true_left, Function.comp_apply, funext_iff]
    exact forall_congr' fun i ↦ by cases a i <;> simp
  rw [Bool.eq_iff_iff]; simp only [ilDnfFormula, propEval_disjList_il, List.any_map,
    List.any_eq_true, List.mem_filter, Finset.mem_toList, Function.comp_apply, hmin]
  exact ⟨fun ⟨a, ⟨_, hfa⟩, heq⟩ ↦ heq ▸ hfa, fun hf ↦ ⟨_, ⟨Finset.mem_univ _, hf⟩, rfl⟩⟩

private lemma derivesIL_iff_trans {Γ : Set (InterpretabilityFormula P)}
    {φ ψ χ : InterpretabilityFormula P}
    (h₁ : DerivesIL Γ (φ.iff ψ)) (h₂ : DerivesIL Γ (ψ.iff χ)) : DerivesIL Γ (φ.iff χ) :=
  .mp (.mp (il_ax_taut fun _ _ ↦ by simp [propEval_imp, propEval_iff]; grind) h₁) h₂

private lemma derivesIL_imp_congr {Γ : Set (InterpretabilityFormula P)}
    {α₁ α₂ β₁ β₂ : InterpretabilityFormula P}
    (hα : DerivesIL Γ (α₁.iff α₂)) (hβ : DerivesIL Γ (β₁.iff β₂)) :
    DerivesIL Γ ((α₁.imp β₁).iff (α₂.imp β₂)) :=
  .mp (.mp (il_ax_taut fun _ _ ↦ by simp [propEval_imp, propEval_iff]; grind) hα) hβ

/-- Syntactic local tabularity of $\mathbf{IL}_n$. -/
theorem exists_finset_equiv_ILn [Finite P] (n : ℕ) :
    ∃ X : Finset (InterpretabilityFormula P),
      ∀ φ : InterpretabilityFormula P, ∃ ψ ∈ X, DerivesIL {boxIter n .bot} (φ.iff ψ) := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  induction n with
  | zero => exact ⟨{.bot}, fun _ ↦ ⟨.bot, Finset.mem_singleton_self _,
      DerivesCL.toIL (.mp (DerivesCL.efq _ _) (.hyp rfl))⟩⟩
  | succ n ih =>
    obtain ⟨Xn, hXn⟩ := ih
    let ι := P ⊕ ({α // α ∈ Xn} × {β // β ∈ Xn})
    let g : ι → InterpretabilityFormula P := Sum.elim var (fun p ↦ p.1.1.rhd p.2.1)
    refine ⟨(Finset.univ : Finset ((ι → Bool) → Bool)).image (ilDnfFormula g), fun φ ↦ ?_⟩
    suffices h : ∃ f, DerivesIL {boxIter (n + 1) .bot} (φ.iff (ilDnfFormula g f)) from
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ h.choose), h.choose_spec⟩
    induction φ with
    | var p => exact ⟨fun a ↦ a (Sum.inl p), il_ax_taut fun _ _ ↦ by
        simp [propEval_iff, propEval_var, propEval_ilDnfFormula, g]⟩
    | bot => exact ⟨fun _ ↦ false, il_ax_taut fun _ _ ↦ by
        simp [propEval_iff, propEval_bot, propEval_ilDnfFormula]⟩
    | imp α β ihα ihβ =>
      obtain ⟨f₁, hf₁⟩ := ihα; obtain ⟨f₂, hf₂⟩ := ihβ
      exact ⟨fun a ↦ !f₁ a || f₂ a, derivesIL_iff_trans (derivesIL_imp_congr hf₁ hf₂)
        (il_ax_taut fun _ _ ↦ by simp [propEval_iff, propEval_imp, propEval_ilDnfFormula])⟩
    | rhd α β _ _ =>
      obtain ⟨α', hα'm, hα'⟩ := hXn α; obtain ⟨β', hβ'm, hβ'⟩ := hXn β
      have mkBox {θ χ : InterpretabilityFormula P} (h : DerivesIL {boxIter n .bot} (θ.iff χ)) :
          DerivesIL {boxIter (n + 1) .bot} (θ.iff χ).box := by
        have h1 : DerivesIL ∅ ((boxIter n .bot).imp (θ.iff χ)) :=
          (derivesIL_imp_iff ∅ _ _).mpr (by simpa using h)
        simpa [boxIter_succ] using (derivesIL_imp_iff ∅ _ _).mp h1.nec.box_mono
      exact ⟨fun a ↦ a (Sum.inr (⟨α', hα'm⟩, ⟨β', hβ'm⟩)),
        derivesIL_iff_trans (derivesIL_rhd_congr_ctx (mkBox hα') (mkBox hβ'))
          (il_ax_taut fun _ _ ↦ by simp [propEval_iff, propEval_rhd, propEval_ilDnfFormula, g])⟩

section TaggedILVeltman
variable {M : Set (Set (InterpretabilityFormula P))} {T : Type*}
  (form : T → InterpretabilityFormula P) (rk : {w // w ∈ M} → ℕ)

private def stepRelIL (w u : {w // w ∈ M}) : Prop :=
  (∀ ψ : InterpretabilityFormula P, ψ.box ∈ w.1 → ψ ∈ u.1 ∧ ψ.box ∈ u.1) ∧ rk u < rk w

private def tagOkIL (a w : {w // w ∈ M}) : Option T → Prop
  | none => True | some c => stepRelIL rk a w ∧ critRel a.1 w.1 (form c)

private lemma tagOkIL_step (hM : ∀ w : {w // w ∈ M}, IsMaximalConsistentIL w.1)
    {a x u : {w // w ∈ M}} {c : T} (hx : tagOkIL form rk a x (some c)) (hxu : stepRelIL rk x u) :
    tagOkIL form rk a u (some c) :=
  ⟨⟨fun ψ hψ ↦ hxu.1 ψ (hx.1.1 ψ hψ).2, Nat.lt_trans hxu.2 hx.1.2⟩,
    critRel_stepRel_trans_il (hM a) (hM x) hx.2 hxu.1⟩

private abbrev TaggedWorldIL :=
  { p : {w // w ∈ M} × ({w // w ∈ M} → Option T) // ∀ a, tagOkIL form rk a p.1 (p.2 a) }

private lemma taggedWorldIL_self_none (x : TaggedWorldIL form rk) : x.1.2 x.1.1 = none := by
  have hok := x.2 x.1.1
  cases h : x.1.2 x.1.1 with
  | none => rfl | some _ => rw [h] at hok; exact absurd hok.1.2 (Nat.lt_irrefl _)

private def taggedRelIL (x y : TaggedWorldIL form rk) : Prop :=
  stepRelIL rk x.1.1 y.1.1 ∧ ∀ a c, x.1.2 a = some c → y.1.2 a = some c

private def taggedSrelIL (x y z : TaggedWorldIL form rk) : Prop :=
  taggedRelIL form rk x y ∧ taggedRelIL form rk x z ∧ ∀ c, y.1.2 x.1.1 = some c →
    z.1.2 x.1.1 = some c

private def taggedILVeltmanModel (w₀ : {w // w ∈ M}) :
    ValuedILVeltmanFrame (TaggedWorldIL form rk) P where
  relSet x := {y | taggedRelIL form rk x y}
  srelSet x y := {z | taggedSrelIL form rk x y z}
  wf_inv := Subrelation.wf (fun h ↦ h.1.2)
    (InvImage.wf (fun x : TaggedWorldIL form rk ↦ rk x.1.1) wellFounded_lt)
  srel_mem_left h := h.1; srel_mem_right h := h.2.1; srel_refl h := ⟨h, h, fun _ hc ↦ hc⟩
  srel_trans h₁ h₂ := ⟨h₁.1, h₂.2.1, fun c hc ↦ h₂.2.2 c (h₁.2.2 c hc)⟩
  rel_trans_srel := fun {x _ _} hxy hyz ↦
    ⟨hxy, ⟨⟨fun ψ hψ ↦ hyz.1.1 ψ (hxy.1.1 ψ hψ).2, Nat.lt_trans hyz.1.2 hxy.1.2⟩,
      fun a c hca ↦ hyz.2 a c (hxy.2 a c hca)⟩, fun c hc ↦ hyz.2 x.1.1 c hc⟩
  nonempty := ⟨⟨(w₀, fun _ ↦ none), fun _ ↦ trivial⟩⟩; val p := {x | var p ∈ x.1.1.1}

private lemma taggedILVeltmanModel_satisfies_iff
    (hM : ∀ w : {w // w ∈ M}, IsMaximalConsistentIL w.1) (w₀ : {w // w ∈ M})
    (Q : InterpretabilityFormula P → Prop)
    (hQ_imp : ∀ {α β}, Q (α.imp β) → Q α ∧ Q β) (hQ_rhd : ∀ {α β}, Q (α.rhd β) → Q α ∧ Q β)
    (hW1 : ∀ (w : {w // w ∈ M}) (A B : InterpretabilityFormula P), Q (A.rhd B) → (A.rhd B) ∉ w.1 →
      ∃ (u : {w // w ∈ M}) (c : T), stepRelIL rk w u ∧ critRel w.1 u.1 (form c) ∧ A ∈ u.1 ∧
        ∀ v : {w // w ∈ M}, critRel w.1 v.1 (form c) → B ∉ v.1)
    (hW2 : ∀ (w u : {w // w ∈ M}) (A B : InterpretabilityFormula P),
      Q (A.rhd B) → (A.rhd B) ∈ w.1 → stepRelIL rk w u → A ∈ u.1 →
      (∀ c : T, critRel w.1 u.1 (form c) →
        ∃ v : {w // w ∈ M}, stepRelIL rk w v ∧ critRel w.1 v.1 (form c) ∧ B ∈ v.1) ∧
      (∃ v : {w // w ∈ M}, stepRelIL rk w v ∧ B ∈ v.1))
    {ψ : InterpretabilityFormula P} (hψ : Q ψ) (x : TaggedWorldIL form rk) :
    (taggedILVeltmanModel form rk w₀).Satisfies x ψ ↔ ψ ∈ x.1.1.1 := by
  classical
  induction ψ generalizing x with
  | var _ => rfl | bot => exact ⟨False.elim, (hM x.1.1).isMaximalConsistentCL.not_bot_mem⟩
  | imp α β ihα ihβ =>
    obtain ⟨hα, hβ⟩ := hQ_imp hψ
    simp only [ValuedILVeltmanFrame.satisfies_imp, ihα hα x, ihβ hβ x,
      (hM x.1.1).isMaximalConsistentCL.imp_mem_iff]
  | rhd A B ihA ihB =>
    obtain ⟨hA, hB⟩ := hQ_rhd hψ; simp only [ValuedILVeltmanFrame.satisfies_rhd]
    refine ⟨fun hsat ↦ ?_, fun hrhd y hxy hyA ↦ ?_⟩
    · by_contra hnot; obtain ⟨u, c₀, hwu, hcrit, hAu, hnoB⟩ := hW1 x.1.1 A B hψ hnot
      let g : {w // w ∈ M} → Option T := fun a ↦ if a = x.1.1 then some c₀ else x.1.2 a
      have hgOk : ∀ a, tagOkIL form rk a u (g a) := fun a ↦ by
        dsimp only [g]; split_ifs with hax
        · subst hax; exact ⟨hwu, hcrit⟩
        · cases hv : x.1.2 a with
          | none => trivial
          | some _ => exact tagOkIL_step form rk hM (by simpa [hv] using x.2 a) hwu
      let y : TaggedWorldIL form rk := ⟨(u, g), hgOk⟩
      have hxy : taggedRelIL form rk x y := ⟨hwu, fun a c hca ↦ by
        have hne : a ≠ x.1.1 := fun heq ↦ by
          rw [heq, taggedWorldIL_self_none form rk x] at hca; cases hca
        simp [y, g, hne, hca]⟩
      obtain ⟨z, hxyz, hzB⟩ := hsat y hxy ((ihA hA y).mpr hAu)
      have hzw : z.1.2 x.1.1 = some c₀ := hxyz.2.2 c₀ (by simp [y, g])
      have hok := z.2 x.1.1; rw [hzw] at hok; exact hnoB z.1.1 hok.2 ((ihB hB z).mp hzB)
    · obtain ⟨h2a, h2b⟩ := hW2 x.1.1 y.1.1 A B hψ hrhd hxy.1 ((ihA hA y).mp hyA)
      have hvEx : ∃ v : {w // w ∈ M}, stepRelIL rk x.1.1 v ∧ B ∈ v.1 ∧
          ∀ c, y.1.2 x.1.1 = some c → critRel x.1.1.1 v.1 (form c) := by
        cases hgy : y.1.2 x.1.1 with
        | some c₀ =>
          have hok := y.2 x.1.1; rw [hgy] at hok; obtain ⟨v, hwv, hcV, hBv⟩ := h2a c₀ hok.2
          exact ⟨v, hwv, hBv, fun _ hc ↦ by cases hc; exact hcV⟩
        | none => obtain ⟨v, hwv, hBv⟩ := h2b; exact ⟨v, hwv, hBv, fun _ hc ↦ by cases hc⟩
      obtain ⟨v, hwv, hBv, hcritFull⟩ := hvEx
      let h : {w // w ∈ M} → Option T := fun a ↦
        match x.1.2 a with | some c => some c | none => if a = x.1.1 then y.1.2 x.1.1 else none
      have hhOk : ∀ a, tagOkIL form rk a v (h a) := fun a ↦ by
        dsimp only [h]; cases hxf : x.1.2 a with
        | some _ => exact tagOkIL_step form rk hM (by simpa [hxf] using x.2 a) hwv
        | none =>
          split_ifs with hax
          · subst hax
            cases hgy : y.1.2 x.1.1 with
            | none => trivial | some c => exact ⟨hwv, hcritFull c hgy⟩
          · trivial
      let z : TaggedWorldIL form rk := ⟨(v, h), hhOk⟩
      refine ⟨z, ⟨hxy, ⟨hwv, fun a c hca ↦ by simp [z, h, hca]⟩, fun c hc ↦ ?_⟩, (ihB hB z).mpr hBv⟩
      simp [z, h, taggedWorldIL_self_none form rk x, hc]
end TaggedILVeltman

private lemma satisfies_ilBoxIter_of_rk_lt
    {M : Set (Set (InterpretabilityFormula P))} {T : Type*}
    (form : T → InterpretabilityFormula P) (rk : {w // w ∈ M} → ℕ) (w₀ : {w // w ∈ M}) :
    ∀ (k : ℕ) (x : TaggedWorldIL form rk), rk x.1.1 < k →
      (taggedILVeltmanModel form rk w₀).Satisfies x (boxIter k .bot)
  | 0, _, hlt => (Nat.not_lt_zero _ hlt).elim
  | k + 1, x, hlt => by
    rw [boxIter_succ, ValuedILVeltmanFrame.satisfies_box]
    exact fun y hxy ↦ satisfies_ilBoxIter_of_rk_lt form rk w₀ k y
      (Nat.lt_of_lt_of_le hxy.1.2 (Nat.lt_succ_iff.mp hlt))

private lemma exists_not_derivesIL_boxIter_imp {φ : InterpretabilityFormula P}
    (hnot : ¬ DerivesIL ∅ φ) : ∃ d : ℕ, ¬ DerivesIL ∅ ((boxIter (d + 1) .bot).imp φ) := by
  classical
  let S := subformulas φ; have hS := isSubformulaClosed_subformulas φ
  let BS : Finset (InterpretabilityFormula P) := S.image fun ψ ↦ ψ.neg.box
  let M : Set (Set (InterpretabilityFormula P)) := {w | IsMaximalConsistentIL w}
  let form : {ψ // ψ ∈ S} → InterpretabilityFormula P := Subtype.val
  let rk : {w // w ∈ M} → ℕ := fun w ↦ (BS.filter (· ∉ w.1)).card
  have hrk_lt : ∀ (w u : {w // w ∈ M}) (ψ : InterpretabilityFormula P), ψ ∈ S →
      (∀ χ, χ.box ∈ w.1 → χ ∈ u.1 ∧ χ.box ∈ u.1) → ψ ∈ u.1 → ψ.neg.box ∈ u.1 → rk u < rk w := by
    intro w u ψ hψS hgl hψu hboxu
    have hnotw : ψ.neg.box ∉ w.1 :=
      fun hin ↦ (u.2.isMaximalConsistentCL.neg_mem_iff ψ).mp (hgl ψ.neg hin).1 hψu
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun θ hθ ↦ ?_, fun hEq ↦ ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_image, BS] at hθ ⊢
      rcases hθ with ⟨⟨χ, hχS, rfl⟩, hnotu⟩
      exact ⟨⟨χ, hχS, rfl⟩, fun hinw ↦ hnotu (hgl χ.neg hinw).2⟩
    · have hmem : ψ.neg.box ∈ BS.filter (· ∉ w.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨ψ, hψS, rfl⟩, hnotw⟩
      rw [← hEq] at hmem; exact (Finset.mem_filter.mp hmem).2 hboxu
  have hcons0 : IsConsistentIL {φ.neg} := fun hbot ↦ hnot (.mp (.ax 0 (.taut (.axDNE φ)))
    ((derivesIL_imp_iff ∅ φ.neg .bot).mpr (by simpa using hbot)))
  obtain ⟨w₀Set, hw₀sub, hw₀MCS⟩ := exists_isMaximalConsistentIL_superset hcons0
  let w₀ : {w // w ∈ M} := ⟨w₀Set, hw₀MCS⟩
  let x₀ : TaggedWorldIL form rk := ⟨(w₀, fun _ ↦ none), fun _ ↦ trivial⟩
  have htruth : (taggedILVeltmanModel form rk w₀).Satisfies x₀ φ ↔ φ ∈ w₀.1 := by
    refine taggedILVeltmanModel_satisfies_iff form rk (fun w ↦ w.2) w₀
      (fun ψ ↦ ψ ∈ S) (fun h ↦ hS.1 h) (fun h ↦ hS.2 h) ?_ ?_ (self_mem_subformulas φ) x₀
    · intro w A B hAB hnotAB
      obtain ⟨uSet, huMCS, hcrit, hAu, hboxA⟩ := exists_critRel_of_not_rhd_mem_il w.2 hnotAB
      exact ⟨⟨uSet, huMCS⟩, ⟨B, (hS.2 hAB).2⟩,
        ⟨hcrit.1, hrk_lt w ⟨uSet, huMCS⟩ A (hS.2 hAB).1 hcrit.1 hAu hboxA⟩, hcrit, hAu,
        fun v hcV ↦ (v.2.isMaximalConsistentCL.neg_mem_iff B).mp
          (hcV.2 B (w.2.theorem_mem (derivesIL_rhd_refl B)))⟩
    · intro w u A B hAB hABw hwu hAu; refine ⟨fun c hcrit ↦ ?_, ?_⟩
      · obtain ⟨vSet, hvMCS, hc, hB, hbx⟩ := exists_critRel_of_rhd_mem_il w.2 u.2 hABw hcrit hAu
        exact ⟨⟨vSet, hvMCS⟩, ⟨hc.1, hrk_lt w ⟨vSet, hvMCS⟩ B (hS.2 hAB).2 hc.1 hB hbx⟩, hc, hB⟩
      · obtain ⟨vSet, hvMCS, hc, hB, hbx⟩ :=
          exists_critRel_of_rhd_mem_il w.2 u.2 hABw ((critRel_bot_iff_il w.2).mpr hwu.1) hAu
        exact ⟨⟨vSet, hvMCS⟩, ⟨hc.1, hrk_lt w ⟨vSet, hvMCS⟩ B (hS.2 hAB).2 hc.1 hB hbx⟩, hB⟩
  have hnsat : ¬ (taggedILVeltmanModel form rk w₀).Satisfies x₀ φ :=
    fun hs ↦ (hw₀MCS.isMaximalConsistentCL.neg_mem_iff φ).mp (hw₀sub rfl) (htruth.mp hs)
  exact ⟨BS.card, fun hder ↦ hnsat (sound_IL_veltman _ hder x₀
    (satisfies_ilBoxIter_of_rk_lt form rk w₀ (BS.card + 1) x₀
      (Nat.lt_succ_of_le (Finset.card_filter_le _ _))))⟩

private def transportValuedILVeltmanFrame {W₁ W₂ : Type*} (e : W₁ ≃ W₂)
    (M : ValuedILVeltmanFrame W₁ P) : ValuedILVeltmanFrame W₂ P where
  relSet x := {y | M.rel (e.symm x) (e.symm y)}
  srelSet x y := {z | M.srel (e.symm x) (e.symm y) (e.symm z)}
  wf_inv := InvImage.wf e.symm M.wf_inv; srel_mem_left h := M.srel_mem_left h
  srel_mem_right h := M.srel_mem_right h; srel_refl h := M.srel_refl h
  srel_trans h₁ h₂ := M.srel_trans h₁ h₂; rel_trans_srel h₁ h₂ := M.rel_trans_srel h₁ h₂
  nonempty := M.nonempty.map e; val p := e.symm ⁻¹' M.val p

private lemma satisfies_transport_il_iff {W₁ W₂ : Type*} (e : W₁ ≃ W₂)
    (M : ValuedILVeltmanFrame W₁ P) (w : W₁) (φ : InterpretabilityFormula P) :
    (transportValuedILVeltmanFrame e M).Satisfies (e w) φ ↔ M.Satisfies w φ := by
  induction φ generalizing w with
  | var _ => simp [transportValuedILVeltmanFrame] | bot => rfl
  | imp _ _ ih₁ ih₂ => simp [ih₁ w, ih₂ w]
  | rhd _ _ ihα ihβ =>
    simp only [ValuedILVeltmanFrame.satisfies_rhd]
    refine ⟨fun h v hwv hvα ↦ ?_, fun h v hwv hvα ↦ ?_⟩
    · obtain ⟨z, hsz, hzβ⟩ :=
        h (e v) (by simpa [transportValuedILVeltmanFrame, ILVeltmanFrame.rel] using hwv)
          ((ihα v).mpr hvα)
      exact ⟨e.symm z, by simpa [transportValuedILVeltmanFrame, ILVeltmanFrame.srel] using hsz,
        (ihβ (e.symm z)).mp (by simpa using hzβ)⟩
    · obtain ⟨z, hsz, hzβ⟩ :=
        h (e.symm v) (by simpa [transportValuedILVeltmanFrame, ILVeltmanFrame.rel] using hwv)
          ((ihα (e.symm v)).mp (by simpa using hvα))
      exact ⟨e z, by simpa [transportValuedILVeltmanFrame, ILVeltmanFrame.srel] using hsz,
        (ihβ z).mpr hzβ⟩

private lemma exists_fin_countermodel_of_finite_not_derivesIL_boxIter [Finite P]
    {m : ℕ} {φ : InterpretabilityFormula P} (hnot : ¬ DerivesIL ∅ ((boxIter (m + 1) .bot).imp φ)) :
    ∃ (n : ℕ) (M : ValuedILVeltmanFrame (Fin (n + 1)) P) (w₀ : Fin (n + 1)),
      ¬ M.Satisfies w₀ φ := by
  classical
  obtain ⟨X, hX⟩ := exists_finset_equiv_ILn (P := P) (m + 1)
  let M : Set (Set (InterpretabilityFormula P)) :=
    {w | IsMaximalConsistentIL w ∧ boxIter (m + 1) .bot ∈ w}
  have hM_fin : Finite {w // w ∈ M} := by
    refine Finite.of_injective (fun (w : {w // w ∈ M}) (ψ : {ψ // ψ ∈ X}) ↦ decide (ψ.1 ∈ w.1))
      fun w₁ w₂ hEq ↦ Subtype.ext (Set.ext fun ψ ↦ ?_)
    obtain ⟨ψ', hψ'X, hiff⟩ := hX ψ
    have h1 := w₁.2.1.mem_of_derivesIL (hiff.mono (Set.singleton_subset_iff.mpr w₁.2.2))
    have h2 := w₂.2.1.mem_of_derivesIL (hiff.mono (Set.singleton_subset_iff.mpr w₂.2.2))
    rw [(w₁.2.1.isMaximalConsistentCL.iff_mem_iff ψ ψ').mp h1,
      (w₂.2.1.isMaximalConsistentCL.iff_mem_iff ψ ψ').mp h2]
    simpa [decide_eq_decide] using congrFun hEq ⟨ψ', hψ'X⟩
  let rk : {w // w ∈ M} → ℕ := fun w ↦ Nat.find (⟨m + 1, w.2.2⟩ : ∃ k, boxIter k .bot ∈ w.1)
  have hrk_spec (w : {w // w ∈ M}) : boxIter (rk w) .bot ∈ w.1 :=
    Nat.find_spec (⟨m + 1, w.2.2⟩ : ∃ k, boxIter k .bot ∈ w.1)
  have hrk_lt : ∀ w u : {w // w ∈ M},
      (∀ ψ : InterpretabilityFormula P, ψ.box ∈ w.1 → ψ ∈ u.1 ∧ ψ.box ∈ u.1) → rk u < rk w := by
    intro w u hgl
    have hpos : 0 < rk w := Nat.pos_of_ne_zero fun h0 ↦
      w.2.1.isMaximalConsistentCL.not_bot_mem (by simpa [h0] using hrk_spec w)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hle : rk u ≤ k := Nat.find_min' (⟨m + 1, u.2.2⟩ : ∃ j, boxIter j .bot ∈ u.1)
      (hgl _ (by simpa [hk] using hrk_spec w)).1
    omega
  have hcons0 : IsConsistentIL {boxIter (m + 1) .bot, φ.neg} := fun hbot ↦ by
    have hne : DerivesIL (insert φ.neg {boxIter (m + 1) .bot}) .bot := by
      simpa [Set.pair_comm] using hbot
    exact hnot ((derivesIL_imp_iff ∅ (boxIter (m + 1) .bot) φ).mpr (by
      simpa using DerivesIL.mp (.ax 0 (.taut (.axDNE φ)))
        ((derivesIL_imp_iff _ φ.neg .bot).mpr hne)))
  obtain ⟨w₀Set, hw₀sub, hw₀MCS⟩ := exists_isMaximalConsistentIL_superset hcons0
  let w₀ : {w // w ∈ M} := ⟨w₀Set, hw₀MCS, hw₀sub (Or.inl rfl)⟩
  let form : {ψ // ψ ∈ X} → InterpretabilityFormula P := Subtype.val
  let _ : Fintype (TaggedWorldIL form rk) := Fintype.ofFinite (TaggedWorldIL form rk)
  let x₀ : TaggedWorldIL form rk := ⟨(w₀, fun _ ↦ none), fun _ ↦ trivial⟩
  have htruth : (taggedILVeltmanModel form rk w₀).Satisfies x₀ φ ↔ φ ∈ w₀.1 := by
    refine taggedILVeltmanModel_satisfies_iff form rk (fun w ↦ w.2.1) w₀
      (fun _ ↦ True) (fun _ ↦ ⟨trivial, trivial⟩) (fun _ ↦ ⟨trivial, trivial⟩) ?_ ?_ trivial x₀
    · intro w A B _ hnotAB; obtain ⟨B', hB'X, hBiff⟩ := hX B
      have hbox_d : DerivesIL (P := P) {boxIter (m + 1) .bot} (boxIter (m + 1) .bot).box :=
        .mp (.ax 0 (.ax4 (boxIter m .bot))) (.hyp rfl)
      have hboxBiff : DerivesIL {boxIter (m + 1) .bot} (B.iff B').box :=
        .mp (((derivesIL_imp_iff ∅ _ _).mpr (by simpa using hBiff)).nec.box_mono.mono
          (Set.empty_subset _)) hbox_d
      have hnotAB' : (A.rhd B') ∉ w.1 := fun hin ↦ hnotAB <|
        ((w.2.1.isMaximalConsistentCL.iff_mem_iff _ _).mp (w.2.1.mem_of_derivesIL
          ((derivesIL_rhd_congr_ctx (il_box_taut fun _ _ ↦ by simp) hboxBiff).mono
            (Set.singleton_subset_iff.mpr w.2.2)))).mpr hin
      obtain ⟨uSet, huMCS, hcrit, hAu, _⟩ := exists_critRel_of_not_rhd_mem_il w.2.1 hnotAB'
      let u : {w // w ∈ M} := ⟨uSet, huMCS, (hcrit.1 (boxIter m .bot) w.2.2).2⟩
      refine ⟨u, ⟨B', hB'X⟩, ⟨hcrit.1, hrk_lt w u hcrit.1⟩, hcrit, hAu, fun v hcV hBv ↦ ?_⟩
      have hB'v := ((v.2.1.isMaximalConsistentCL.iff_mem_iff B B').mp
        (v.2.1.mem_of_derivesIL (hBiff.mono (Set.singleton_subset_iff.mpr v.2.2)))).mp hBv
      exact (v.2.1.isMaximalConsistentCL.neg_mem_iff B').mp
        (hcV.2 B' (w.2.1.theorem_mem (derivesIL_rhd_refl B'))) hB'v
    · intro w u A B _ hABw hwu hAu; refine ⟨fun c hcrit ↦ ?_, ?_⟩
      · obtain ⟨vSet, hvMCS, hc, hB, _⟩ := exists_critRel_of_rhd_mem_il w.2.1 u.2.1 hABw hcrit hAu
        exact ⟨⟨vSet, hvMCS, (hc.1 (boxIter m .bot) w.2.2).2⟩, ⟨hc.1, hrk_lt w _ hc.1⟩, hc, hB⟩
      · obtain ⟨vSet, hvMCS, hc, hB, _⟩ :=
          exists_critRel_of_rhd_mem_il w.2.1 u.2.1 hABw ((critRel_bot_iff_il w.2.1).mpr hwu.1) hAu
        exact ⟨⟨vSet, hvMCS, (hc.1 (boxIter m .bot) w.2.2).2⟩, ⟨hc.1, hrk_lt w _ hc.1⟩, hB⟩
  have hnsat : ¬ (taggedILVeltmanModel form rk w₀).Satisfies x₀ φ := fun hs ↦
    (hw₀MCS.isMaximalConsistentCL.neg_mem_iff φ).mp (hw₀sub (Or.inr rfl)) (htruth.mp hs)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.mpr ⟨x₀⟩).ne'
  let e := (Fintype.equivFin (TaggedWorldIL form rk)).trans (finCongr hn)
  exact ⟨n, transportValuedILVeltmanFrame e (taggedILVeltmanModel form rk w₀), e x₀,
    fun hs ↦ hnsat ((satisfies_transport_il_iff e _ x₀ φ).mp hs)⟩

private def ilRestrictVars [DecidableEq P] :
    (φ : InterpretabilityFormula P) → (S : Finset P) → φ.vars ⊆ S →
      InterpretabilityFormula {p : P // p ∈ S}
  | .var p, _, h => .var ⟨p, h (by simp)⟩ | .bot, _, _ => .bot
  | .imp α β, S, h => (ilRestrictVars α S (Finset.union_subset_left h)).imp
      (ilRestrictVars β S (Finset.union_subset_right h))
  | .rhd α β, S, h => (ilRestrictVars α S (Finset.union_subset_left h)).rhd
      (ilRestrictVars β S (Finset.union_subset_right h))

private lemma subst_ilRestrictVars [DecidableEq P] (φ : InterpretabilityFormula P) (S : Finset P)
    (h : φ.vars ⊆ S) :
    InterpretabilityFormula.subst (fun p : {p // p ∈ S} ↦ .var p.1) (ilRestrictVars φ S h) = φ := by
  induction φ with
  | var _ | bot => rfl | imp _ _ ih₁ ih₂ | rhd _ _ ih₁ ih₂ => simp [ilRestrictVars, ih₁, ih₂]

private lemma satisfies_liftVal_il_iff [DecidableEq P] {W : Type*} {S : Finset P}
    (M₀ : ValuedILVeltmanFrame W {p : P // p ∈ S}) (w : W)
    (ψ : InterpretabilityFormula {p : P // p ∈ S}) :
    ({ toILVeltmanFrame := M₀.toILVeltmanFrame, nonempty := M₀.nonempty,
       val := fun p ↦ if hp : p ∈ S then M₀.val ⟨p, hp⟩ else ∅ } :
        ValuedILVeltmanFrame W P).Satisfies w
      (InterpretabilityFormula.subst (fun p ↦ .var p.1) ψ) ↔ M₀.Satisfies w ψ := by
  induction ψ generalizing w with
  | var p => simp [p.2] | bot => rfl | imp α β ihα ihβ => simp [ihα w, ihβ w]
  | rhd _ _ ihα ihβ =>
    simp only [subst_rhd, ValuedILVeltmanFrame.satisfies_rhd]
    exact forall₂_congr fun v _ ↦ imp_congr (ihα v) (exists_congr fun z ↦ and_congr_right fun _ ↦
      ihβ z)

/-- Finite Veltman countermodel completeness for $\mathbf{IL}$ on `Fin (n + 1)`. -/
theorem exists_fin_countermodel_of_not_derivesIL {φ : InterpretabilityFormula P}
    (hnot : ¬ DerivesIL ∅ φ) :
    ∃ (n : ℕ) (M : ValuedILVeltmanFrame (Fin (n + 1)) P) (w₀ : Fin (n + 1)),
      ¬ M.Satisfies w₀ φ := by
  classical
  let S := φ.vars; let φ₀ := ilRestrictVars φ S Finset.Subset.rfl
  have hnot₀ : ¬ DerivesIL ∅ φ₀ := fun hd ↦ by
    have hsub := hd.subst (fun p : {p // p ∈ S} ↦ .var p.1)
    rw [Set.image_empty, subst_ilRestrictVars] at hsub; exact hnot hsub
  obtain ⟨d, hnotd⟩ := exists_not_derivesIL_boxIter_imp hnot₀
  obtain ⟨n, M₀, w₀, hnsat₀⟩ := exists_fin_countermodel_of_finite_not_derivesIL_boxIter hnotd
  let M : ValuedILVeltmanFrame (Fin (n + 1)) P :=
    { toILVeltmanFrame := M₀.toILVeltmanFrame, nonempty := M₀.nonempty,
      val := fun p ↦ if hp : p ∈ S then M₀.val ⟨p, hp⟩ else ∅ }
  refine ⟨n, M, w₀, fun hsat ↦ hnsat₀ ((satisfies_liftVal_il_iff M₀ w₀ φ₀).mp ?_)⟩
  simpa [φ₀, subst_ilRestrictVars] using hsat

universe u v

/-- Soundness and finite Veltman completeness (de Jongh–Veltman theorem) for $\mathbf{IL}$ in an
arbitrary world universe `v`. -/
theorem complete_IL_finite_veltman {P : Type u} {φ : InterpretabilityFormula P} :
    DerivesIL ∅ φ ↔ ∀ (W : Type v) [Finite W] (M : ValuedILVeltmanFrame W P), M.Valid φ := by
  refine ⟨fun h _ _ M ↦ sound_IL_veltman M h, fun hval ↦ ?_⟩
  by_contra hnot; obtain ⟨n, M, w₀, hnsat⟩ := exists_fin_countermodel_of_not_derivesIL hnot
  let e : Fin (n + 1) ≃ ULift.{v} (Fin (n + 1)) := Equiv.ulift.symm
  exact hnsat ((satisfies_transport_il_iff e M w₀ φ).mp
    (hval (ULift.{v} (Fin (n + 1))) (transportValuedILVeltmanFrame e M) (e w₀)))

/-! ### Montagna Separation $\mathbf{IL} \subsetneq \mathbf{ILM}$ -/

/-- Montagna's axiom schema $\mathrm{M}(\alpha, \beta, \gamma)$. -/
@[expose] def montagnaFormula (α β γ : InterpretabilityFormula P) : InterpretabilityFormula P :=
  (α.rhd β).imp (((γ.box).and α).rhd ((γ.box).and β))

lemma montagnaFormula_def (α β γ : InterpretabilityFormula P) :
    montagnaFormula α β γ = (α.rhd β).imp (((γ.box).and α).rhd ((γ.box).and β)) := rfl

/-- Montagna's propositional schema on variables `p₀, p₁, p₂`. -/
@[expose] def montagnaSchema (p₀ p₁ p₂ : P) : InterpretabilityFormula P :=
  montagnaFormula (.var p₀) (.var p₁) (.var p₂)

lemma montagnaSchema_def (p₀ p₁ p₂ : P) :
    montagnaSchema p₀ p₁ p₂ = ((var p₀).rhd (.var p₁)).imp
      ((((var p₂).box).and (.var p₀)).rhd (((var p₂).box).and (.var p₁))) := rfl

private def montagnaRel (w u : Fin 4) : Prop := (w.1 = 0 ∧ u.1 ≠ 0) ∨ (w.1 = 2 ∧ u.1 = 3)

private def montagnaSrel (w u v : Fin 4) : Prop :=
  montagnaRel w u ∧ montagnaRel w v ∧
    (u = v ∨ montagnaRel u v ∨ (w.1 = 0 ∧ u.1 = 1 ∧ (v.1 = 2 ∨ v.1 = 3)))

private lemma mRel_01 : montagnaRel 0 1 := by simp [montagnaRel]

private lemma mRel_23 : montagnaRel 2 3 := by simp [montagnaRel]

private lemma mSrel_012 : montagnaSrel 0 1 2 := by simp [montagnaSrel, montagnaRel]

private lemma mRel_1 {u : Fin 4} : ¬ montagnaRel 1 u := by simp [montagnaRel]

private lemma mRel_3 {u : Fin 4} : ¬ montagnaRel 3 u := by simp [montagnaRel]

private def montagnaILFrame : ILVeltmanFrame (Fin 4) where
  relSet x := {y | montagnaRel x y}
  srelSet x y := {z | montagnaSrel x y z}
  wf_inv := by
    let _ : IsTrans (Fin 4) (fun u w ↦ montagnaRel w u) :=
      ⟨fun _ _ _ h₁ h₂ ↦ by simp only [montagnaRel] at *; omega⟩
    let _ : Std.Irrefl (fun u w ↦ montagnaRel w u) :=
      ⟨fun _ h ↦ by simp only [montagnaRel] at h; omega⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  srel_mem_left h := h.1; srel_mem_right h := h.2.1; srel_refl h := ⟨h, h, Or.inl rfl⟩
  srel_trans h₁ h₂ := by
    simp only [Set.mem_ofPred_eq, montagnaSrel, montagnaRel, Fin.ext_iff] at h₁ h₂ ⊢; omega
  rel_trans_srel h₁ h₂ := by
    simp only [Set.mem_ofPred_eq, montagnaSrel, montagnaRel, Fin.ext_iff] at h₁ h₂ ⊢; omega

private def montagnaValuedFrame (val : P → Set (Fin 4)) : ValuedILVeltmanFrame (Fin 4) P where
  toILVeltmanFrame := montagnaILFrame; nonempty := ⟨0⟩; val := val

private lemma ilBaseAxiom_toILM {φ : InterpretabilityFormula P} (h : ILBaseAxiom φ) :
    DerivesILM (∅ : Set (InterpretabilityFormula P)) φ := by
  cases h with
  | taut ht => exact .taut 0 ht | axK _ _ => exact .axK 0 _ _ | ax4 _ => exact .ax4 _
  | axLoeb _ => exact .axLoeb _ | axJ1 _ _ => exact .axJ1 _ _ | axJ2 _ _ _ => exact .axJ2 _ _ _
  | axJ3 _ _ _ => exact .axJ3 _ _ _ | axJ5 _ => exact .axJ5 _

/-- Every formula derivable in $\mathbf{IL}$ is derivable in $\mathbf{ILM}$. -/
theorem DerivesIL.toILM {P : Type*} {Γ : Set (InterpretabilityFormula P)}
    {φ : InterpretabilityFormula P} (h : DerivesIL Γ φ) : DerivesILM Γ φ := by
  induction h with
  | hyp hmem => exact .hyp hmem
  | @ax n χ hax =>
    have hn : ∀ m : ℕ, DerivesILM (∅ : Set (InterpretabilityFormula P)) (boxIter m χ) := by
      intro m; induction m with | zero => exact ilBaseAxiom_toILM hax | succ _ ih => exact ih.nec
    exact (hn n).mono (Set.empty_subset Γ)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Single-variable separation: `montagnaFormula (.var p) (.box .bot).neg (.var p)` lies in
$\mathbf{ILM} \setminus \mathbf{IL}$. -/
theorem montagna_separated_single_var {P : Type*} (p : P) :
    DerivesILM ∅ (montagnaFormula (.var p) (box .bot).neg (.var p)) ∧
      ¬ DerivesIL ∅ (montagnaFormula (.var p) (box .bot).neg (.var p)) := by
  refine ⟨.axM _ _ _, fun hder ↦ ?_⟩
  let M : ValuedILVeltmanFrame (Fin 4) P := montagnaValuedFrame (fun _ ↦ {1})
  have hval := sound_IL_veltman M hder 0
  rw [montagnaFormula_def, ValuedILVeltmanFrame.satisfies_imp] at hval
  have hant : M.Satisfies 0 ((var p).rhd (box .bot).neg) := fun v _ hv ↦ by
    have hv1 : v = 1 := by simpa [M, montagnaValuedFrame] using hv
    subst hv1; refine ⟨2, mSrel_012, ?_⟩
    simp only [ValuedILVeltmanFrame.satisfies_neg, ValuedILVeltmanFrame.satisfies_box,
      ValuedILVeltmanFrame.satisfies_bot, not_forall, not_false_eq_true, exists_prop, and_true]
    exact ⟨3, mRel_23⟩
  have h1 : M.Satisfies 1 (((var p).box).and (.var p)) :=
    (ValuedILVeltmanFrame.satisfies_and M 1 _ _).mpr
      ⟨fun _ h1u ↦ False.elim (mRel_1 h1u), by simp [M, montagnaValuedFrame]⟩
  obtain ⟨z, hsrel, hsat⟩ := hval hant 1 mRel_01 h1
  simp only [ValuedILVeltmanFrame.satisfies_and, ValuedILVeltmanFrame.satisfies_box,
    ValuedILVeltmanFrame.satisfies_neg, ValuedILVeltmanFrame.satisfies_bot] at hsat
  have hz : z = 1 ∨ z = 2 ∨ z = 3 := by
    simp only [M, montagnaValuedFrame, montagnaILFrame, ILVeltmanFrame.srel, Set.mem_ofPred_eq,
      montagnaSrel, montagnaRel, Fin.ext_iff] at hsrel ⊢; omega
  rcases hz with rfl | rfl | rfl
  · exact hsat.2 fun _ h1u ↦ False.elim (mRel_1 h1u)
  · have h3p := hsat.1 3 mRel_23; simp [M, montagnaValuedFrame] at h3p
  · exact hsat.2 fun _ h3u ↦ False.elim (mRel_3 h3u)

/-- Distinct-variable Montagna schema separation between $\mathbf{IL}$ and $\mathbf{ILM}$. -/
theorem montagnaSchema_separated {P : Type*} {p₀ p₁ p₂ : P} (h₀₁ : p₀ ≠ p₁) :
    DerivesILM ∅ (montagnaSchema p₀ p₁ p₂) ∧ ¬ DerivesIL ∅ (montagnaSchema p₀ p₁ p₂) := by
  classical
  refine ⟨.axM _ _ _, fun hder ↦ ?_⟩
  let M : ValuedILVeltmanFrame (Fin 4) P :=
    montagnaValuedFrame (fun q ↦ if q = p₀ then {1} else if q = p₁ then {2} else ∅)
  have hval := sound_IL_veltman M hder 0
  rw [montagnaSchema_def, ValuedILVeltmanFrame.satisfies_imp] at hval
  have hant : M.Satisfies 0 ((var p₀).rhd (.var p₁)) := fun v _ hv ↦ by
    have hv1 : v = 1 := by simpa [M, montagnaValuedFrame] using hv
    subst hv1; exact ⟨2, mSrel_012, by simp [M, montagnaValuedFrame, h₀₁.symm]⟩
  have h1 : M.Satisfies 1 (((var p₂).box).and (.var p₀)) :=
    (ValuedILVeltmanFrame.satisfies_and M 1 _ _).mpr
      ⟨fun _ h1u ↦ False.elim (mRel_1 h1u), by simp [M, montagnaValuedFrame]⟩
  obtain ⟨z, hsrel, hsat⟩ := hval hant 1 mRel_01 h1
  rw [ValuedILVeltmanFrame.satisfies_and, ValuedILVeltmanFrame.satisfies_box] at hsat
  have hz : z = 1 ∨ z = 2 ∨ z = 3 := by
    simp only [M, montagnaValuedFrame, montagnaILFrame, ILVeltmanFrame.srel, Set.mem_ofPred_eq,
      montagnaSrel, montagnaRel, Fin.ext_iff] at hsrel ⊢; omega
  rcases hz with rfl | rfl | rfl
  · have h := hsat.2; simp only [ValuedILVeltmanFrame.satisfies_var, M, montagnaValuedFrame] at h
    split_ifs at h with h10' <;> [exact h₀₁ h10'.symm; simp at h]
  · have h := hsat.1 3 mRel_23
    simp only [ValuedILVeltmanFrame.satisfies_var, M, montagnaValuedFrame] at h
    split_ifs at h <;> simp at h
  · have h := hsat.2; simp only [ValuedILVeltmanFrame.satisfies_var, M, montagnaValuedFrame] at h
    split_ifs at h <;> simp at h

/-- **Visser's Core Interpretability Logic $\mathbf{IL}$ and Finite Veltman Completeness**. -/
theorem veltmanFrame_soundComplete_visserLogicIL {P : Type u} :
    (∀ φ : InterpretabilityFormula P,
      DerivesIL ∅ φ ↔ ∀ (W : Type v) [Finite W] (M : ValuedILVeltmanFrame W P), M.Valid φ) ∧
    (∀ φ : InterpretabilityFormula P,
      DerivesILM ∅ φ ↔ ∀ (W : Type v) [Finite W] (M : ValuedVeltmanFrame W P), M.Valid φ) ∧
    (∀ φ : InterpretabilityFormula P, DerivesIL ∅ φ → DerivesILM ∅ φ) ∧
    (Nonempty P → ∃ ψ : InterpretabilityFormula P, DerivesILM ∅ ψ ∧ ¬ DerivesIL ∅ ψ) :=
  ⟨fun _ ↦ complete_IL_finite_veltman, fun _ ↦ complete_ILM_finite_veltman,
   fun _ h ↦ h.toILM, fun ⟨p⟩ ↦ ⟨_, montagna_separated_single_var p⟩⟩

end SystemIL

/-! ### Part 2: Conservativity of $\mathbf{IL}$ and $\mathbf{ILM}$ over Gödel–Löb $\mathbf{GL}$ -/

section ConservativityGL
variable {P : Type*}

private lemma isTautology_ofUnimodal {φ : UnimodalFormula P} (ht : UnimodalFormula.IsTautology φ) :
    InterpretabilityFormula.IsTautology (InterpretabilityFormula.ofUnimodal φ) := by
  rw [InterpretabilityFormula.isTautology_iff_forall_propEval]; intro vVar vRhd
  let vBox : UnimodalFormula P → Bool :=
    fun ψ ↦ vRhd (InterpretabilityFormula.ofUnimodal ψ).neg .bot
  have hrel : ∀ α : UnimodalFormula P,
      InterpretabilityFormula.propEval vVar vRhd (InterpretabilityFormula.ofUnimodal α) =
        UnimodalFormula.propEval vVar vBox α := fun α ↦ by
    induction α with | var _ | bot => rfl | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂] | box _ _ => rfl
  rw [hrel]; exact (UnimodalFormula.isTautology_iff_forall_propEval.mp ht) vVar vBox

private lemma derivesK_toIL {Γ : Set (UnimodalFormula P)} {φ : UnimodalFormula P}
    (h : UnimodalFormula.DerivesK Γ φ) :
    DerivesIL (InterpretabilityFormula.ofUnimodal '' Γ) (InterpretabilityFormula.ofUnimodal φ) := by
  induction h with
  | hyp hmem => exact .hyp ⟨_, hmem, rfl⟩
  | taut n ht =>
    rw [InterpretabilityFormula.ofUnimodal_boxIter]; exact .ax n (.taut (isTautology_ofUnimodal ht))
  | axK n _ _ => rw [InterpretabilityFormula.ofUnimodal_boxIter]; exact .ax n (.axK _ _)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

private lemma derivesK4_toIL {Γ : Set (UnimodalFormula P)} {φ : UnimodalFormula P}
    (h : UnimodalFormula.DerivesK4 Γ φ) :
    DerivesIL (InterpretabilityFormula.ofUnimodal '' Γ) (InterpretabilityFormula.ofUnimodal φ) := by
  induction h with
  | hyp hmem => exact .hyp ⟨_, hmem, rfl⟩
  | ofK hK => exact (by simpa using derivesK_toIL hK : DerivesIL ∅ _).mono (Set.empty_subset _)
  | ax4 _ => exact .ax 0 (.ax4 _)
  | axBox4 _ => exact .ax 1 (.ax4 _)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Syntactic embedding of Gödel–Löb provability logic $\mathbf{GL}$ into $\mathbf{IL}$. -/
theorem DerivesGL.toIL {Γ : Set (UnimodalFormula P)} {φ : UnimodalFormula P}
    (h : UnimodalFormula.DerivesGL Γ φ) :
    DerivesIL (InterpretabilityFormula.ofUnimodal '' Γ) (InterpretabilityFormula.ofUnimodal φ) := by
  induction h with
  | hyp hmem => exact .hyp ⟨_, hmem, rfl⟩
  | ofK4 hK4 => exact (by simpa using derivesK4_toIL hK4 : DerivesIL ∅ _).mono (Set.empty_subset _)
  | axLoeb _ => exact .ax 0 (.axLoeb _)
  | axBoxLoeb _ => exact .ax 1 (.axLoeb _)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Canonical `ValuedVeltmanFrame` constructed from any finite transitive irreflexive Kripke
frame `(W, R, V)`. -/
@[expose] def veltmanFrameOfTransIrrefl {W : Type*} [Finite W] [Nonempty W]
    (R : W → W → Prop) (hTrans : ∀ x y z : W, R x y → R y z → R x z)
    (hIrrefl : ∀ x : W, ¬ R x x) (V : P → Set W) : ValuedVeltmanFrame W P where
  rel := R; srel w u v := R w u ∧ R w v ∧ (u = v ∨ R u v)
  wf_inv := by
    let _ : IsTrans W (fun u v : W ↦ R v u) := ⟨fun u v z huv hvz ↦ hTrans z v u hvz huv⟩
    let _ : Std.Irrefl (fun u v : W ↦ R v u) := ⟨hIrrefl⟩
    exact Finite.wellFounded_of_trans_of_irrefl (fun u v : W ↦ R v u)
  srel_mem_left h := h.1; srel_mem_right h := h.2.1; srel_refl h := ⟨h, h, Or.inl rfl⟩
  srel_trans := by
    rintro w u v z ⟨hwu, _, huv⟩ ⟨_, hwz, hvz⟩; refine ⟨hwu, hwz, ?_⟩
    rcases huv with rfl | huv
    · exact hvz
    · rcases hvz with rfl | hvz; exacts [Or.inr huv, Or.inr (hTrans u v z huv hvz)]
  rel_trans_srel hwu huv := ⟨hwu, hTrans _ _ _ hwu huv, Or.inr huv⟩
  srel_rel_trans := by
    rintro w u v z ⟨_, _, huv⟩ hvz; rcases huv with rfl | huv; exacts [hvz, hTrans u v z huv hvz]
  nonempty := inferInstance; val := V

/-- **Conservativity of $\mathbf{IL}$ and $\mathbf{ILM}$ over $\mathbf{GL}$**. -/
theorem ilConservativelyExtends_godelLobGL_box (φ : UnimodalFormula P) :
    (DerivesIL ∅ (InterpretabilityFormula.ofUnimodal φ) ↔ UnimodalFormula.DerivesGL ∅ φ) ∧
    (InterpretabilityFormula.DerivesILM ∅ (InterpretabilityFormula.ofUnimodal φ) ↔
      UnimodalFormula.DerivesGL ∅ φ) := by
  have htoGL : InterpretabilityFormula.DerivesILM ∅ (InterpretabilityFormula.ofUnimodal φ) →
      UnimodalFormula.DerivesGL ∅ φ := fun hilm ↦ by
    refine UnimodalFormula.complete_GL_finite_trans_irrefl (fun (W : Type) _ _ R hT hI V w ↦ ?_)
    let M := veltmanFrameOfTransIrrefl R hT hI V
    exact (M.satisfies_ofUnimodal_iff w φ).mp (InterpretabilityFormula.sound_ILM_veltman M hilm w)
  refine ⟨⟨fun hil ↦ htoGL hil.toILM, fun hgl ↦ ?_⟩, ⟨htoGL, fun hgl ↦ ?_⟩⟩
  · simpa using DerivesGL.toIL hgl
  · exact (by simpa using DerivesGL.toIL hgl :
      DerivesIL ∅ (InterpretabilityFormula.ofUnimodal φ)).toILM

end ConservativityGL

end PaperLib.Logic.WainerVeltmanAssemblies
