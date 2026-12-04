/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.TypeTheory.LambdaD.Conversion

import Mathlib.Data.Nat.Notation

/-!
# $\beta\delta$-Conversion Invariance and Environment $\alpha$-Equivalence in $\lambda D$

This module extends `PaperLib.Computability.TypeTheory.LambdaD.Conversion` with
parameter-closure invariants for definitions and environments (`DescriptiveDef.IsClosedParams`,
`PrimitiveDef.IsClosedParams`, `Def.IsClosedParams`, `EnvIsClosedParams`), parameter-renaming
$\alpha$-equivalence on definitions and environments (`DescriptiveDef.AlphaEquiv`,
`PrimitiveDef.AlphaEquiv`, `Def.AlphaEquiv`, `EnvAlphaEquiv`), variable-permutation invariance and
environment-$\alpha$ invariance of $\beta\delta$-conversion (`BetaDeltaConv.perm`,
`BetaDeltaConv.of_envAlphaEquiv`), and right-hand substitution congruence
(`BetaDeltaConv.subst_right`). All declarations live in `namespace PaperLib.LambdaD` and are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.LambdaD.DescriptiveDef.IsClosedParams`,
  `PaperLib.LambdaD.PrimitiveDef.IsClosedParams`, `PaperLib.LambdaD.Def.IsClosedParams`,
  `PaperLib.LambdaD.EnvIsClosedParams`: parameter distinctness and free-variable containment for
  definitions and environments.
- `PaperLib.LambdaD.DescriptiveDef.AlphaEquiv`, `PaperLib.LambdaD.PrimitiveDef.AlphaEquiv`,
  `PaperLib.LambdaD.Def.AlphaEquiv`, `PaperLib.LambdaD.EnvAlphaEquiv`: parameter-renaming
  $\alpha$-equivalence and equivalence laws for definitions and environments.
- `PaperLib.LambdaD.BetaDeltaConv.perm`, `PaperLib.LambdaD.BetaDeltaConv.of_envAlphaEquiv`,
  `PaperLib.LambdaD.BetaDeltaConv.subst_right`: equivariance, environment-$\alpha$ transport, and
  right-hand substitution congruence of $\beta\delta$-conversion.

## References

* Rob Nederpelt and Herman Geuvers, *Type Theory and Formal Proof: An Introduction*,
  Cambridge University Press, 2014, doi:10.1017/cbo9781139567725, ISBN 978-1-107-03650-5,
  Zbl 1317.03001.
* Henk P. Barendregt, *The Lambda Calculus: Its Syntax and Semantics*, rev. ed.,
  Studies in Logic and the Foundations of Mathematics 103, North-Holland Publishing Co.,
  Amsterdam, 1984, ISBN 0-444-87508-5, Zbl 0551.03007.
-/

public section

namespace PaperLib.LambdaD

section EnvironmentAlphaAndInvariance

/-- A descriptive definition has closed parameters if its parameter variable names are
duplicate-free and all free variables of its definiens and type are declared in `params`. -/
@[expose]
def DescriptiveDef.IsClosedParams (d : DescriptiveDef) : Prop :=
  (d.params.map Decl.var).Nodup ∧
    (∀ z ∈ d.definiens.freeVars, z ∈ d.params.map Decl.var) ∧
    (∀ z ∈ d.ty.freeVars, z ∈ d.params.map Decl.var)

/-- Definitional unfolding of `PaperLib.LambdaD.DescriptiveDef.IsClosedParams`. -/
lemma DescriptiveDef.isClosedParams_def (d : DescriptiveDef) :
    d.IsClosedParams = ((d.params.map Decl.var).Nodup ∧
      (∀ z ∈ d.definiens.freeVars, z ∈ d.params.map Decl.var) ∧
      (∀ z ∈ d.ty.freeVars, z ∈ d.params.map Decl.var)) := rfl

/-- Equivalence characterization of `PaperLib.LambdaD.DescriptiveDef.IsClosedParams`. -/
lemma DescriptiveDef.isClosedParams_iff {d : DescriptiveDef} :
    d.IsClosedParams ↔ (d.params.map Decl.var).Nodup ∧
      (∀ z ∈ d.definiens.freeVars, z ∈ d.params.map Decl.var) ∧
      (∀ z ∈ d.ty.freeVars, z ∈ d.params.map Decl.var) := Iff.rfl

/-- A primitive definition has closed parameters if its parameter variable names are
duplicate-free and all free variables of its type are declared in `params`. -/
@[expose]
def PrimitiveDef.IsClosedParams (p : PrimitiveDef) : Prop :=
  (p.params.map Decl.var).Nodup ∧
    (∀ z ∈ p.ty.freeVars, z ∈ p.params.map Decl.var)

/-- Definitional unfolding of `PaperLib.LambdaD.PrimitiveDef.IsClosedParams`. -/
lemma PrimitiveDef.isClosedParams_def (p : PrimitiveDef) :
    p.IsClosedParams = ((p.params.map Decl.var).Nodup ∧
      (∀ z ∈ p.ty.freeVars, z ∈ p.params.map Decl.var)) := rfl

/-- Equivalence characterization of `PaperLib.LambdaD.PrimitiveDef.IsClosedParams`. -/
lemma PrimitiveDef.isClosedParams_iff {p : PrimitiveDef} :
    p.IsClosedParams ↔ (p.params.map Decl.var).Nodup ∧
      (∀ z ∈ p.ty.freeVars, z ∈ p.params.map Decl.var) := Iff.rfl

/-- Parameter-closure condition for an arbitrary environment definition entry. -/
@[expose]
def Def.IsClosedParams : Def → Prop
  | .descriptive d => d.IsClosedParams
  | .primitive p => p.IsClosedParams

/-- Parameter-closure condition for descriptive definitions. -/
@[simp, grind =]
lemma Def.isClosedParams_descriptive (d : DescriptiveDef) :
    (Def.descriptive d).IsClosedParams ↔ d.IsClosedParams := Iff.rfl

/-- Parameter-closure condition for primitive definitions. -/
@[simp, grind =]
lemma Def.isClosedParams_primitive (p : PrimitiveDef) :
    (Def.primitive p).IsClosedParams ↔ p.IsClosedParams := Iff.rfl

/-- Every definition entry in environment $\Delta$ has duplicate-free parameter names containing all
free variables of its definiens and type. -/
@[expose]
def EnvIsClosedParams (Δ : List Def) : Prop :=
  ∀ d ∈ Δ, d.IsClosedParams

/-- Definitional unfolding of `PaperLib.LambdaD.EnvIsClosedParams`. -/
lemma envIsClosedParams_def (Δ : List Def) :
    EnvIsClosedParams Δ = ∀ d ∈ Δ, d.IsClosedParams := rfl

/-- Equivalence characterization of `PaperLib.LambdaD.EnvIsClosedParams`. -/
lemma envIsClosedParams_iff {Δ : List Def} :
    EnvIsClosedParams Δ ↔ ∀ d ∈ Δ, d.IsClosedParams := Iff.rfl

/-- Parameter-renaming $\alpha$-equivalence for descriptive definitions. -/
@[expose]
def DescriptiveDef.AlphaEquiv (d₁ d₂ : DescriptiveDef) : Prop :=
  ∃ π : Equiv.Perm ℕ,
    d₁.const = d₂.const ∧
    d₁.params.length = d₂.params.length ∧
    d₂.params.map Decl.var = (d₁.params.map Decl.var).map π ∧
    (∀ (i : ℕ) (h₁ : i < d₁.params.length) (h₂ : i < d₂.params.length),
      AlphaEq ((d₁.params[i]'h₁).ty.perm π) (d₂.params[i]'h₂).ty) ∧
    AlphaEq (d₁.definiens.perm π) d₂.definiens ∧
    AlphaEq (d₁.ty.perm π) d₂.ty

/-- Parameter-renaming $\alpha$-equivalence for primitive definitions. -/
@[expose]
def PrimitiveDef.AlphaEquiv (p₁ p₂ : PrimitiveDef) : Prop :=
  ∃ π : Equiv.Perm ℕ,
    p₁.const = p₂.const ∧
    p₁.params.length = p₂.params.length ∧
    p₂.params.map Decl.var = (p₁.params.map Decl.var).map π ∧
    (∀ (i : ℕ) (h₁ : i < p₁.params.length) (h₂ : i < p₂.params.length),
      AlphaEq ((p₁.params[i]'h₁).ty.perm π) (p₂.params[i]'h₂).ty) ∧
    AlphaEq (p₁.ty.perm π) p₂.ty

/-- Parameter-renaming $\alpha$-equivalence for environment definition entries. -/
@[expose]
def Def.AlphaEquiv : Def → Def → Prop
  | .descriptive d₁, .descriptive d₂ => d₁.AlphaEquiv d₂
  | .primitive p₁, .primitive p₂ => p₁.AlphaEquiv p₂
  | _, _ => False

/-- Entrywise parameter-renaming $\alpha$-equivalence for $\lambda D$ environments. -/
@[expose]
def EnvAlphaEquiv (Δ₁ Δ₂ : List Def) : Prop :=
  List.Forall₂ Def.AlphaEquiv Δ₁ Δ₂

/-- Definitional unfolding of `PaperLib.LambdaD.EnvAlphaEquiv`. -/
lemma envAlphaEquiv_def (Δ₁ Δ₂ : List Def) :
    EnvAlphaEquiv Δ₁ Δ₂ = List.Forall₂ Def.AlphaEquiv Δ₁ Δ₂ := rfl

namespace DescriptiveDef

/-- `DescriptiveDef.AlphaEquiv` is reflexive. -/
@[refl]
theorem alphaEquiv_refl (d : DescriptiveDef) : d.AlphaEquiv d :=
  ⟨1, rfl, rfl, by simp, fun _ _ _ ↦ by simp [AlphaEq.refl], by simp [AlphaEq.refl],
    by simp [AlphaEq.refl]⟩

/-- `DescriptiveDef.AlphaEquiv` is symmetric. -/
@[symm]
theorem alphaEquiv_symm {d₁ d₂ : DescriptiveDef} (h : d₁.AlphaEquiv d₂) : d₂.AlphaEquiv d₁ := by
  rcases h with ⟨π, hc, hlen, hvars, hps, hdef, hty⟩
  refine ⟨π⁻¹, hc.symm, hlen.symm, ?_, fun i h₂ h₁ ↦ ?_, ?_, ?_⟩
  · simp [hvars, List.map_map, Function.comp_def]
  · have hα := AlphaEq.perm π⁻¹ (hps i h₁ h₂)
    simpa [← Expr.perm_mul] using hα.symm
  · have hα := AlphaEq.perm π⁻¹ hdef
    simpa [← Expr.perm_mul] using hα.symm
  · have hα := AlphaEq.perm π⁻¹ hty
    simpa [← Expr.perm_mul] using hα.symm

/-- `DescriptiveDef.AlphaEquiv` is transitive. -/
@[trans]
theorem alphaEquiv_trans {d₁ d₂ d₃ : DescriptiveDef}
    (h₁ : d₁.AlphaEquiv d₂) (h₂ : d₂.AlphaEquiv d₃) : d₁.AlphaEquiv d₃ := by
  rcases h₁ with ⟨π₁, hc₁, hl₁, hv₁, hp₁, hd₁, ht₁⟩
  rcases h₂ with ⟨π₂, hc₂, hl₂, hv₂, hp₂, hd₂, ht₂⟩
  refine ⟨π₂ * π₁, hc₁.trans hc₂, hl₁.trans hl₂, ?_, fun i h₁' h₃' ↦ ?_, ?_, ?_⟩
  · simp [hv₂, hv₁, List.map_map, Function.comp_def]
  · have h₂' : i < d₂.params.length := hl₁ ▸ h₁'
    rw [Expr.perm_mul]
    exact AlphaEq.trans (AlphaEq.perm π₂ (hp₁ i h₁' h₂')) (hp₂ i h₂' h₃')
  · rw [Expr.perm_mul]
    exact AlphaEq.trans (AlphaEq.perm π₂ hd₁) hd₂
  · rw [Expr.perm_mul]
    exact AlphaEq.trans (AlphaEq.perm π₂ ht₁) ht₂

/-- Permuting a descriptive definition yields an $\alpha$-equivalent definition. -/
theorem alphaEquiv_perm (π : Equiv.Perm ℕ) (d : DescriptiveDef) : d.AlphaEquiv (d.perm π) := by
  refine ⟨π, rfl, by simp, by simp [List.map_map, Function.comp_def], fun i _ _ ↦ ?_, ?_, ?_⟩
  · simp [AlphaEq.refl]
  · simp [AlphaEq.refl]
  · simp [AlphaEq.refl]

end DescriptiveDef

namespace PrimitiveDef

/-- `PrimitiveDef.AlphaEquiv` is reflexive. -/
@[refl]
theorem alphaEquiv_refl (p : PrimitiveDef) : p.AlphaEquiv p :=
  ⟨1, rfl, rfl, by simp, fun _ _ _ ↦ by simp [AlphaEq.refl], by simp [AlphaEq.refl]⟩

/-- `PrimitiveDef.AlphaEquiv` is symmetric. -/
@[symm]
theorem alphaEquiv_symm {p₁ p₂ : PrimitiveDef} (h : p₁.AlphaEquiv p₂) : p₂.AlphaEquiv p₁ := by
  rcases h with ⟨π, hc, hlen, hvars, hps, hty⟩
  refine ⟨π⁻¹, hc.symm, hlen.symm, ?_, fun i h₂ h₁ ↦ ?_, ?_⟩
  · simp [hvars, List.map_map, Function.comp_def]
  · have hα := AlphaEq.perm π⁻¹ (hps i h₁ h₂)
    simpa [← Expr.perm_mul] using hα.symm
  · have hα := AlphaEq.perm π⁻¹ hty
    simpa [← Expr.perm_mul] using hα.symm

/-- `PrimitiveDef.AlphaEquiv` is transitive. -/
@[trans]
theorem alphaEquiv_trans {p₁ p₂ p₃ : PrimitiveDef}
    (h₁ : p₁.AlphaEquiv p₂) (h₂ : p₂.AlphaEquiv p₃) : p₁.AlphaEquiv p₃ := by
  rcases h₁ with ⟨π₁, hc₁, hl₁, hv₁, hp₁, ht₁⟩
  rcases h₂ with ⟨π₂, hc₂, hl₂, hv₂, hp₂, ht₂⟩
  refine ⟨π₂ * π₁, hc₁.trans hc₂, hl₁.trans hl₂, ?_, fun i h₁' h₃' ↦ ?_, ?_⟩
  · simp [hv₂, hv₁, List.map_map, Function.comp_def]
  · have h₂' : i < p₂.params.length := hl₁ ▸ h₁'
    rw [Expr.perm_mul]
    exact AlphaEq.trans (AlphaEq.perm π₂ (hp₁ i h₁' h₂')) (hp₂ i h₂' h₃')
  · rw [Expr.perm_mul]
    exact AlphaEq.trans (AlphaEq.perm π₂ ht₁) ht₂

/-- Permuting a primitive definition yields an $\alpha$-equivalent definition. -/
theorem alphaEquiv_perm (π : Equiv.Perm ℕ) (p : PrimitiveDef) : p.AlphaEquiv (p.perm π) := by
  refine ⟨π, rfl, by simp, by simp [List.map_map, Function.comp_def], fun i _ _ ↦ ?_, ?_⟩
  · simp [AlphaEq.refl]
  · simp [AlphaEq.refl]

end PrimitiveDef

namespace Def

/-- `Def.AlphaEquiv` is reflexive. -/
@[refl]
theorem alphaEquiv_refl (d : Def) : d.AlphaEquiv d := by
  cases d with
  | descriptive d => exact DescriptiveDef.alphaEquiv_refl d
  | primitive p => exact PrimitiveDef.alphaEquiv_refl p

/-- `Def.AlphaEquiv` is symmetric. -/
@[symm]
theorem alphaEquiv_symm {d₁ d₂ : Def} (h : d₁.AlphaEquiv d₂) : d₂.AlphaEquiv d₁ := by
  cases d₁ with
  | descriptive d₁ =>
    cases d₂ with
    | descriptive d₂ => exact DescriptiveDef.alphaEquiv_symm h
    | primitive p₂ => exact h.elim
  | primitive p₁ =>
    cases d₂ with
    | descriptive d₂ => exact h.elim
    | primitive p₂ => exact PrimitiveDef.alphaEquiv_symm h

/-- `Def.AlphaEquiv` is transitive. -/
@[trans]
theorem alphaEquiv_trans {d₁ d₂ d₃ : Def} (h₁ : d₁.AlphaEquiv d₂) (h₂ : d₂.AlphaEquiv d₃) :
    d₁.AlphaEquiv d₃ := by
  cases d₁ with
  | descriptive d₁ =>
    cases d₂ with
    | descriptive d₂ =>
      cases d₃ with
      | descriptive d₃ => exact DescriptiveDef.alphaEquiv_trans h₁ h₂
      | primitive p₃ => exact h₂.elim
    | primitive p₂ => exact h₁.elim
  | primitive p₁ =>
    cases d₂ with
    | descriptive d₂ => exact h₁.elim
    | primitive p₂ =>
      cases d₃ with
      | descriptive d₃ => exact h₂.elim
      | primitive p₃ => exact PrimitiveDef.alphaEquiv_trans h₁ h₂

/-- `Def.AlphaEquiv` preserves constant identifiers. -/
theorem AlphaEquiv.const_eq {d₁ d₂ : Def} (h : d₁.AlphaEquiv d₂) : d₁.const = d₂.const := by
  cases d₁ <;> cases d₂
  · rcases h with ⟨_, hc, _⟩; exact hc
  · cases h
  · cases h
  · rcases h with ⟨_, hc, _⟩; exact hc

/-- Permuting a definition entry yields an $\alpha$-equivalent entry. -/
theorem alphaEquiv_perm (π : Equiv.Perm ℕ) (d : Def) : d.AlphaEquiv (d.perm π) := by
  cases d with
  | descriptive d => exact DescriptiveDef.alphaEquiv_perm π d
  | primitive p => exact PrimitiveDef.alphaEquiv_perm π p

end Def

namespace EnvAlphaEquiv

/-- `EnvAlphaEquiv` is reflexive. -/
@[refl]
theorem refl (Δ : List Def) : EnvAlphaEquiv Δ Δ := by
  induction Δ with
  | nil => exact .nil
  | cons d ds ih => exact .cons (Def.alphaEquiv_refl d) ih

/-- `EnvAlphaEquiv` is symmetric. -/
@[symm]
theorem symm {Δ₁ Δ₂ : List Def} (h : EnvAlphaEquiv Δ₁ Δ₂) : EnvAlphaEquiv Δ₂ Δ₁ := by
  induction h with
  | nil => exact .nil
  | cons hd _ ih => exact .cons (Def.alphaEquiv_symm hd) ih

/-- `EnvAlphaEquiv` is transitive. -/
@[trans]
theorem trans {Δ₁ Δ₂ Δ₃ : List Def} (h₁ : EnvAlphaEquiv Δ₁ Δ₂) (h₂ : EnvAlphaEquiv Δ₂ Δ₃) :
    EnvAlphaEquiv Δ₁ Δ₃ := by
  induction h₁ generalizing Δ₃ with
  | nil => cases h₂; exact .nil
  | cons h12 _ ih =>
    cases h₂ with
    | cons h23 hrest => exact .cons (Def.alphaEquiv_trans h12 h23) (ih hrest)

/-- Appending preserves `EnvAlphaEquiv`. -/
theorem append {Δ₁ Δ₂ Δ₁' Δ₂' : List Def}
    (h : EnvAlphaEquiv Δ₁ Δ₂) (h' : EnvAlphaEquiv Δ₁' Δ₂') :
    EnvAlphaEquiv (Δ₁ ++ Δ₁') (Δ₂ ++ Δ₂') := by
  induction h with
  | nil => exact h'
  | cons hd _ ih => exact .cons hd ih

/-- $\alpha$-equivalent environments define the exact same sequence of constant names. -/
theorem const_map {Δ₁ Δ₂ : List Def} (h : EnvAlphaEquiv Δ₁ Δ₂) :
    Δ₁.map Def.const = Δ₂.map Def.const := by
  induction h with
  | nil => rfl
  | cons hd _ ih => simp only [List.map_cons, hd.const_eq, ih]

end EnvAlphaEquiv

/-- Positive non-vacuity witness for `Def.AlphaEquiv`: two distinct $\alpha$-equivalent
definitions. -/
lemma exists_defAlphaEquiv : ∃ d₁ d₂ : Def, d₁ ≠ d₂ ∧ d₁.AlphaEquiv d₂ := by
  refine ⟨.descriptive ⟨[⟨0, .star⟩], 0, .var 0, .star⟩,
    .descriptive ⟨[⟨1, .star⟩], 0, .var 1, .star⟩, ?_, ?_⟩
  · intro h; cases h
  · refine ⟨Equiv.swap 0 1, rfl, rfl, by simp, fun i hi _ ↦ ?_, by simp [AlphaEq.refl],
      by simp [AlphaEq.refl]⟩
    simp only [List.length_cons, List.length_nil] at hi
    obtain rfl : i = 0 := by omega
    simp [AlphaEq.refl]

/-- Negative non-tautology witness for `Def.AlphaEquiv`. -/
lemma exists_not_defAlphaEquiv : ∃ d₁ d₂ : Def, ¬ d₁.AlphaEquiv d₂ :=
  ⟨.descriptive ⟨[], 0, .star, .box⟩, .descriptive ⟨[], 1, .star, .box⟩,
    fun h ↦ by have := h.const_eq; simp at this⟩

private lemma betaStep_perm_conv {Δ : List Def} {M N : Expr} (π : Equiv.Perm ℕ)
    (h : BetaStep M N) : BetaDeltaConv Δ (M.perm π) (N.perm π) := by
  induction h with
  | @beta x A M' N' =>
    simp only [Expr.perm_app, Expr.perm_lam]
    exact .trans (.of_betaStep .beta) (.of_alphaEq (alphaEq_perm_subst π x N' M').symm)
  | @appLeft M₁ M₂ N' _ ih =>
    simp only [Expr.perm_app]; exact .appLeft ih
  | @appRight M' N₁ N₂ _ ih =>
    simp only [Expr.perm_app]; exact .appRight ih
  | @lamDom x A₁ A₂ B _ ih =>
    simp only [Expr.perm_lam]; exact .lamDom ih
  | @lamBody x A B₁ B₂ _ ih =>
    simp only [Expr.perm_lam]; exact .lamBody ih
  | @piDom x A₁ A₂ B _ ih =>
    simp only [Expr.perm_pi]; exact .piDom ih
  | @piBody x A B₁ B₂ _ ih =>
    simp only [Expr.perm_pi]; exact .piBody ih
  | @constApp c pre post a₁ a₂ _ ih =>
    simpa [Expr.perm_constApp, List.map_append] using
      BetaDeltaConv.constApp_elem (pre.map (Expr.perm π)) (post.map (Expr.perm π)) ih

private lemma deltaStep_perm_conv {Δ : List Def} (hcl : EnvIsClosedParams Δ) {M N : Expr}
    (π : Equiv.Perm ℕ) (h : DeltaStep Δ M N) : BetaDeltaConv Δ (M.perm π) (N.perm π) := by
  induction h with
  | @delta d args hmem hlen =>
    simp only [Expr.perm_constApp]
    have hstep := BetaDeltaConv.of_deltaStep
      (DeltaStep.delta (d := d) (args := args.map (Expr.perm π)) hmem (by simp [hlen]))
    rcases hcl (.descriptive d) hmem with ⟨hnodup, hfv_def, _⟩
    have hperm_sub := alphaEq_perm_substEnv π ((d.params.map Decl.var).zip args) d.definiens
    rw [permMap_zip] at hperm_sub
    have hclose := alphaEq_substEnv_perm_of_subset (args := args.map (Expr.perm π))
      π hnodup (by simp [hlen]) hfv_def
    exact .trans hstep (.of_alphaEq (AlphaEq.trans hclose.symm hperm_sub.symm))
  | @appLeft M₁ M₂ N' _ ih =>
    simp only [Expr.perm_app]; exact .appLeft ih
  | @appRight M' N₁ N₂ _ ih =>
    simp only [Expr.perm_app]; exact .appRight ih
  | @lamDom x A₁ A₂ B _ ih =>
    simp only [Expr.perm_lam]; exact .lamDom ih
  | @lamBody x A B₁ B₂ _ ih =>
    simp only [Expr.perm_lam]; exact .lamBody ih
  | @piDom x A₁ A₂ B _ ih =>
    simp only [Expr.perm_pi]; exact .piDom ih
  | @piBody x A B₁ B₂ _ ih =>
    simp only [Expr.perm_pi]; exact .piBody ih
  | @constApp c pre post a₁ a₂ _ ih =>
    simpa [Expr.perm_constApp, List.map_append] using
      BetaDeltaConv.constApp_elem (pre.map (Expr.perm π)) (post.map (Expr.perm π)) ih

/-- Variable-permutation invariance of $\beta\delta$-conversion in parameter-closed
environments. -/
theorem BetaDeltaConv.perm {Δ : List Def} (hcl : EnvIsClosedParams Δ) {M N : Expr}
    (π : Equiv.Perm ℕ) (h : BetaDeltaConv Δ M N) :
    BetaDeltaConv Δ (M.perm π) (N.perm π) := by
  induction h with
  | rel _ _ hrel =>
    rcases hrel with hb | hd | ha
    · exact betaStep_perm_conv π hb
    · exact deltaStep_perm_conv hcl π hd
    · exact .of_alphaEq (AlphaEq.perm π ha)
  | refl _ => exact .refl _ _
  | symm _ _ _ ih => exact .symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

private lemma forall₂_mem_left {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, R a b := by
  induction h with
  | nil => cases ha
  | cons hab _ ih =>
    simp only [List.mem_cons] at ha
    rcases ha with rfl | hmem
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hrel⟩ := ih hmem
      exact ⟨b, List.mem_cons_of_mem _ hb, hrel⟩

private lemma deltaStep_envAlphaEquiv {Δ₁ Δ₂ : List Def}
    (hcl : EnvIsClosedParams Δ₁) (heqv : EnvAlphaEquiv Δ₁ Δ₂) {M N : Expr}
    (h : DeltaStep Δ₁ M N) : BetaDeltaConv Δ₂ M N := by
  induction h with
  | @delta d₁ args hmem hlen =>
    obtain ⟨e₂, he₂_mem, he₂_eqv⟩ := forall₂_mem_left heqv hmem
    cases e₂ with
    | primitive p₂ => cases he₂_eqv
    | descriptive d₂ =>
      rcases he₂_eqv with ⟨π, hc, hlen', hvars, _, hdef, _⟩
      rcases hcl (.descriptive d₁) hmem with ⟨hnodup, hfv_def, _⟩
      have hstep := BetaDeltaConv.of_deltaStep
        (.delta (d := d₂) he₂_mem (hlen'.symm.trans hlen))
      rw [← hc] at hstep
      have hsub₁ := alphaEq_substEnv_perm_of_subset (args := args) π hnodup
        (by simp [hlen]) hfv_def
      have hsub₂ : AlphaEq (substEnv (((d₁.params.map Decl.var).map π).zip args)
          (d₁.definiens.perm π))
          (substEnv ((d₂.params.map Decl.var).zip args) d₂.definiens) := by
        rw [hvars]
        exact alphaEq_substEnv_congr hdef fun _ _ ↦ AlphaEq.refl _
      exact .trans hstep (.of_alphaEq (AlphaEq.trans hsub₂.symm hsub₁))
  | appLeft _ ih => exact .appLeft ih
  | appRight _ ih => exact .appRight ih
  | lamDom _ ih => exact .lamDom ih
  | lamBody _ ih => exact .lamBody ih
  | piDom _ ih => exact .piDom ih
  | piBody _ ih => exact .piBody ih
  | constApp _ ih => exact BetaDeltaConv.constApp_elem _ _ ih

/-- Environment-$\alpha$ invariance of $\beta\delta$-conversion under parameter-closed
environments. -/
theorem BetaDeltaConv.of_envAlphaEquiv {Δ₁ Δ₂ : List Def}
    (hcl : EnvIsClosedParams Δ₁) (heqv : EnvAlphaEquiv Δ₁ Δ₂) {M N : Expr}
    (h : BetaDeltaConv Δ₁ M N) : BetaDeltaConv Δ₂ M N := by
  induction h with
  | rel _ _ hrel =>
    rcases hrel with hb | hd | ha
    · exact .of_betaStep hb
    · exact deltaStep_envAlphaEquiv hcl heqv hd
    · exact .of_alphaEq ha
  | refl _ => exact .refl _ _
  | symm _ _ _ ih => exact .symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

private lemma exists_fresh_var_conv (L : List ℕ) : ∃ z : ℕ, z ∉ L := by
  have hle : ∀ (xs : List ℕ) (x : ℕ), x ∈ xs → x ≤ xs.foldr max 0 := by
    intro xs
    induction xs with
    | nil => intro _ hx; cases hx
    | cons y ys ih =>
      intro x hx; simp only [List.mem_cons] at hx; simp only [List.foldr_cons]
      rcases hx with rfl | hmem'
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih x hmem') (Nat.le_max_right _ _)
  exact ⟨L.foldr max 0 + 1, fun hmem ↦ by have := hle L _ hmem; omega⟩

/-- Right-hand substitution congruence of $\beta\delta$-conversion. -/
theorem BetaDeltaConv.subst_right {Δ : List Def} {x : ℕ} {N₁ N₂ M : Expr}
    (h : BetaDeltaConv Δ N₁ N₂) :
    BetaDeltaConv Δ (subst x N₁ M) (subst x N₂ M) := by
  induction hn : M.size using Nat.strongRecOn generalizing M with
  | ind n ih =>
    subst hn
    cases M with
    | var y =>
      by_cases hyx : y = x
      · subst hyx; simp only [subst_var_self]; exact h
      · rw [subst_var_ne hyx, subst_var_ne hyx]
    | const c => simp only [subst_const]; exact .refl _ _
    | star => simp only [subst_star]; exact .refl _ _
    | box => simp only [subst_box]; exact .refl _ _
    | app A B =>
      simp only [subst_app]
      exact .app (ih A.size (by simp; omega) rfl) (ih B.size (by simp; omega) rfl)
    | lam y A B =>
      obtain ⟨w, hw⟩ := exists_fresh_var_conv
        (x :: y :: (B.freeVars ++ N₁.freeVars ++ N₂.freeVars))
      have hwx : w ≠ x := fun heq ↦ hw (by simp [heq])
      have hwB : ¬ B.FreeVar w := fun hm ↦ hw (by rw [Expr.freeVar_iff] at hm; simp [hm])
      have hwN₁ : ¬ N₁.FreeVar w := fun hm ↦ hw (by rw [Expr.freeVar_iff] at hm; simp [hm])
      have hwN₂ : ¬ N₂.FreeVar w := fun hm ↦ hw (by rw [Expr.freeVar_iff] at hm; simp [hm])
      have hL := alphaEq_subst_congr (x := x) (AlphaEq.refl N₁)
        (AlphaEq.lam_swap y w A B (Or.inr hwB))
      have hR := alphaEq_subst_congr (x := x) (AlphaEq.refl N₂)
        (AlphaEq.lam_swap y w A B (Or.inr hwB)).symm
      refine .trans (.of_alphaEq hL) (.trans ?_ (.of_alphaEq hR))
      rw [subst_lam_of_fresh hwx hwN₁, subst_lam_of_fresh hwx hwN₂]
      exact .lam (ih A.size (by simp; omega) rfl)
        (ih (swapVar y w B).size (by simp [size_swapVar]; omega) rfl)
    | pi y A B =>
      obtain ⟨w, hw⟩ := exists_fresh_var_conv
        (x :: y :: (B.freeVars ++ N₁.freeVars ++ N₂.freeVars))
      have hwx : w ≠ x := fun heq ↦ hw (by simp [heq])
      have hwB : ¬ B.FreeVar w := fun hm ↦ hw (by rw [Expr.freeVar_iff] at hm; simp [hm])
      have hwN₁ : ¬ N₁.FreeVar w := fun hm ↦ hw (by rw [Expr.freeVar_iff] at hm; simp [hm])
      have hwN₂ : ¬ N₂.FreeVar w := fun hm ↦ hw (by rw [Expr.freeVar_iff] at hm; simp [hm])
      have hL := alphaEq_subst_congr (x := x) (AlphaEq.refl N₁)
        (AlphaEq.pi_swap y w A B (Or.inr hwB))
      have hR := alphaEq_subst_congr (x := x) (AlphaEq.refl N₂)
        (AlphaEq.pi_swap y w A B (Or.inr hwB)).symm
      refine .trans (.of_alphaEq hL) (.trans ?_ (.of_alphaEq hR))
      rw [subst_pi_of_fresh hwx hwN₁, subst_pi_of_fresh hwx hwN₂]
      exact .pi (ih A.size (by simp; omega) rfl)
        (ih (swapVar y w B).size (by simp [size_swapVar]; omega) rfl)
    | constApp c args =>
      simp only [subst_constApp]
      refine .constApp (by simp) fun i hi₁ _ ↦ ?_
      simp only [List.getElem_map]
      have hi₁' : i < args.length := by simpa using hi₁
      have ha_mem := List.getElem_mem hi₁'
      exact ih (args[i]'hi₁').size (Expr.size_lt_constApp_of_mem ha_mem) rfl

end EnvironmentAlphaAndInvariance

end PaperLib.LambdaD
