/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Topological.Transfinite.System
public import PaperLib.Topology.Homeomorph.Conjugacy

/-!
# Transfinite, Sequential, and Orbital Conjugacy

This module develops conjugacy notions for transfinite dynamical systems `(X, (fₙ), f)` on a
space `X` and proves their equivalence and preservation properties under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Transfinite `μ`-conjugacy and complete conjugacy**: `Dynamics.IsLambdaConjugacyEquiv`,
   `Dynamics.IsLambdaConjugate`, `Dynamics.IsTopLambdaConjugacy`,
   `Dynamics.IsTopLambdaConjugate`, `Dynamics.IsCompletelyConjugate`, and
   `Dynamics.IsTopCompletelyConjugate`.
2. **Sequential conjugacy**: `Dynamics.IsSeqConjugacyEquiv`, `Dynamics.IsSeqConjugate`,
   `Dynamics.IsTopSeqConjugacy`, and `Dynamics.IsTopSeqConjugate`, together with propagation of
   sequential conjugacy to transfinite iterates, ordinal degrees, and complete conjugacy under
   finite convergence.
3. **Orbital extended distance and convergence**: `Dynamics.orbitalEDist` and
   `Dynamics.IsOrbitallyConvergent`, establishing extended metric axioms, stabilization for
   finite sequences, and pointwise convergence of all finite iterates.
4. **Concrete `[0, 1]` and `[0, 2]` witnesses**: constant-map conjugacies, a non-finite
   orbitally convergent scaling conjugacy between `[0, 1]` and `[0, 2]`, and a negative witness
   separating the identity and constant-`0` systems on `[0, 1]`.

## Main definitions

* `Dynamics.IsLambdaConjugacyEquiv`, `Dynamics.IsLambdaConjugate`: bijective `μ`-conjugacy up to
  ordinal `μ`.
* `Dynamics.IsTopLambdaConjugacy`, `Dynamics.IsTopLambdaConjugate`: topological `μ`-conjugacy
  via a homeomorphism.
* `Dynamics.IsCompletelyConjugate`, `Dynamics.IsTopCompletelyConjugate`: conjugacy at a shared
  system ordinal degree `μ ≤ ω₁`.
* `Dynamics.IsSeqConjugacyEquiv`, `Dynamics.IsSeqConjugate`, `Dynamics.IsTopSeqConjugacy`,
  `Dynamics.IsTopSeqConjugate`: bijective and topological sequential conjugacies along `seqX`
  and `seqY`.
* `Dynamics.orbitalEDist`, `Dynamics.IsOrbitallyConvergent`: orbital extended distance
  `⨆ k x, edist (f^[k] x) (g^[k] x)` and orbital convergence `orbitalEDist (seq n) f → 0`.

## Main results

* `Dynamics.isLambdaConjugacyEquiv_iff_optionMap`, `Dynamics.isLambdaConjugacyEquiv_omega0_iff`,
  `Dynamics.isTopLambdaConjugacy_omega0_iff`, `Dynamics.isTopLambdaConjugate_omega0_iff`:
  characterizations of `μ`-conjugacy and specialization at `ω` to classical conjugacy under
  finite convergence.
* `Dynamics.IsSeqConjugacyEquiv.isLambdaConjugacyEquiv`,
  `Dynamics.IsSeqConjugacyEquiv.pointDegree_eq`, `Dynamics.IsSeqConjugacyEquiv.systemDegree_eq`,
  `Dynamics.IsTopSeqConjugate.isTopCompletelyConjugate`: propagation of sequential conjugacy
  to transfinite iterates, ordinal degrees, and complete conjugacy.
* `Dynamics.orbitalEDist_eq_zero_iff`, `Dynamics.IsFiniteTransfiniteSeq.isOrbitallyConvergent`,
  `Dynamics.IsOrbitallyConvergent.tendsto_iterate`: metric separation, stabilization, and
  pointwise iterate convergence.
* `Dynamics.exists_isTopSeqConjugate_scaling_Icc`,
  `Dynamics.exists_not_isTopLambdaConjugate_Icc`: positive and negative interval witnesses.

## Tags

transfinite dynamical system, topological conjugacy, sequential conjugacy, orbital distance
-/

public section

open Filter Function Order Set Topology
open scoped ENNReal Ordinal

namespace Dynamics

section TransfiniteConjugacy

variable {X Y Z : Type*}

/-- Bijective `μ`-conjugacy between `(seqX, f)` and `(seqY, g)` up to ordinal `μ`. -/
def IsLambdaConjugacyEquiv (e : X ≃ Y) (seqX : ℕ → X → X) (f : X → X)
    (seqY : ℕ → Y → Y) (g : Y → Y) (μ : Ordinal.{0}) : Prop :=
  ∀ β : Ordinal.{0}, β < μ →
    e '' transfiniteDomain seqX f (β + 1) = transfiniteDomain seqY g (β + 1) ∧
    ∀ x : X, Option.map e (transfiniteIterate seqX f β x) = transfiniteIterate seqY g β (e x)

/-- Definitional unfolding of `Dynamics.IsLambdaConjugacyEquiv`. -/
lemma isLambdaConjugacyEquiv_def (e : X ≃ Y) (seqX : ℕ → X → X) (f : X → X) (seqY : ℕ → Y → Y)
    (g : Y → Y) (μ : Ordinal.{0}) : IsLambdaConjugacyEquiv e seqX f seqY g μ =
      (∀ β : Ordinal.{0}, β < μ → e '' transfiniteDomain seqX f (β + 1) =
        transfiniteDomain seqY g (β + 1) ∧ ∀ x : X, Option.map e (transfiniteIterate seqX f β x)
          = transfiniteIterate seqY g β (e x)) := by rfl

section
variable {seqX : ℕ → X → X} {f : X → X} {seqY : ℕ → Y → Y} {g : Y → Y}

section
variable {e : X ≃ Y}

/-- Characterization of `Dynamics.IsLambdaConjugacyEquiv`. -/
@[simp] lemma isLambdaConjugacyEquiv_iff {μ : Ordinal.{0}} :
    IsLambdaConjugacyEquiv e seqX f seqY g μ ↔ ∀ β : Ordinal.{0}, β < μ →
      e '' transfiniteDomain seqX f (β + 1) = transfiniteDomain seqY g (β + 1) ∧
      ∀ x : X, Option.map e (transfiniteIterate seqX f β x) =
        transfiniteIterate seqY g β (e x) := by rfl

private lemma image_transfiniteDomain_of_optionMap {μ ν : Ordinal.{0}} (hν : ν ≤ μ)
    (hopt : ∀ β : Ordinal.{0}, β < μ → ∀ x : X,
      Option.map e (transfiniteIterate seqX f β x) = transfiniteIterate seqY g β (e x)) :
    e '' transfiniteDomain seqX f ν = transfiniteDomain seqY g ν := by
  ext y
  rw [e.image_eq_preimage_symm]
  simp only [mem_preimage, mem_transfiniteDomain_iff]
  constructor
  · intro hy γ hγ
    have heq := hopt γ (hγ.trans_le hν) (e.symm y)
    rw [e.apply_symm_apply] at heq
    rw [← heq, Option.isSome_map]
    exact hy γ hγ
  · intro hy γ hγ
    have heq := hopt γ (hγ.trans_le hν) (e.symm y)
    rw [e.apply_symm_apply] at heq
    rw [← Option.isSome_map (f := e), heq]
    exact hy γ hγ

/-- `IsLambdaConjugacyEquiv` is equivalent to `Option.map e` intertwining of `{f}^β` (`β < μ`). -/
theorem isLambdaConjugacyEquiv_iff_optionMap {μ : Ordinal.{0}} :
    IsLambdaConjugacyEquiv e seqX f seqY g μ ↔ ∀ β : Ordinal.{0}, β < μ → ∀ x : X,
      Option.map e (transfiniteIterate seqX f β x) = transfiniteIterate seqY g β (e x) :=
  ⟨fun h β hβ ↦ (h β hβ).2, fun hopt β hβ ↦
    ⟨image_transfiniteDomain_of_optionMap (Order.succ_le_of_lt hβ) hopt, hopt β hβ⟩⟩

/-- Successor-domain image equality at `β < μ` under `IsLambdaConjugacyEquiv`. -/
lemma IsLambdaConjugacyEquiv.image_transfiniteDomain_succ {μ β : Ordinal.{0}}
    (h : IsLambdaConjugacyEquiv e seqX f seqY g μ) (hβ : β < μ) :
    e '' transfiniteDomain seqX f (β + 1) = transfiniteDomain seqY g (β + 1) := (h β hβ).1

/-- Domain image equality at every cutoff `ν ≤ μ` under `IsLambdaConjugacyEquiv`. -/
theorem IsLambdaConjugacyEquiv.image_transfiniteDomain {μ ν : Ordinal.{0}}
    (h : IsLambdaConjugacyEquiv e seqX f seqY g μ) (hν : ν ≤ μ) :
    e '' transfiniteDomain seqX f ν = transfiniteDomain seqY g ν :=
  image_transfiniteDomain_of_optionMap hν (fun β hβ ↦ (h β hβ).2)

/-- Intertwining of transfinite iterates at `β < μ` under `IsLambdaConjugacyEquiv`. -/
lemma IsLambdaConjugacyEquiv.optionMap_transfiniteIterate {μ β : Ordinal.{0}}
    (h : IsLambdaConjugacyEquiv e seqX f seqY g μ) (hβ : β < μ) (x : X) :
    Option.map e (transfiniteIterate seqX f β x) = transfiniteIterate seqY g β (e x) := (h β hβ).2 x

/-- Antitonicity of `IsLambdaConjugacyEquiv` in the ordinal bound `μ`. -/
lemma IsLambdaConjugacyEquiv.mono {μ₁ μ₂ : Ordinal.{0}} (hle : μ₁ ≤ μ₂)
    (h : IsLambdaConjugacyEquiv e seqX f seqY g μ₂) :
    IsLambdaConjugacyEquiv e seqX f seqY g μ₁ := fun β hβ ↦ h β (lt_of_lt_of_le hβ hle)

/-- Symmetry of `IsLambdaConjugacyEquiv` via the inverse equivalence `e.symm`. -/
lemma IsLambdaConjugacyEquiv.symm {μ : Ordinal.{0}} (h : IsLambdaConjugacyEquiv e seqX f seqY g μ) :
    IsLambdaConjugacyEquiv e.symm seqY g seqX f μ := by
  refine isLambdaConjugacyEquiv_iff_optionMap.mpr fun β hβ y ↦ ?_
  have heq := congrArg (Option.map e.symm) (h.optionMap_transfiniteIterate hβ (e.symm y))
  rw [e.apply_symm_apply, Option.map_map] at heq
  simpa [Function.comp_def] using heq.symm

/-- Under finite convergence, `IsLambdaConjugacyEquiv` at `ω` reduces to `Semiconj e f g`. -/
theorem isLambdaConjugacyEquiv_omega0_iff (hf : IsFinitelyConvergent seqX f)
    (hg : IsFinitelyConvergent seqY g) :
    IsLambdaConjugacyEquiv e seqX f seqY g ω ↔ Function.Semiconj e f g := by
  refine ⟨fun he x ↦ ?_, fun hsem ↦ isLambdaConjugacyEquiv_iff_optionMap.mpr fun β hβ x ↦ ?_⟩
  · have heq := he.optionMap_transfiniteIterate Ordinal.one_lt_omega0 x
    rw [transfiniteIterate_one hf x, transfiniteIterate_one hg (e x), Option.map_some] at heq
    exact Option.some.inj heq
  · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβ
    rw [transfiniteIterate_natCast hf n x, transfiniteIterate_natCast hg n (e x), Option.map_some,
      (hsem.iterate_right n).eq x]

end

/-- Reflexivity of `IsLambdaConjugacyEquiv` via `Equiv.refl`. -/
lemma IsLambdaConjugacyEquiv.refl (seq : ℕ → X → X) (f : X → X) (μ : Ordinal.{0}) :
    IsLambdaConjugacyEquiv (Equiv.refl X) seq f seq f μ :=
  isLambdaConjugacyEquiv_iff_optionMap.mpr fun _ _ _ ↦ by simp

/-- Transitivity of `IsLambdaConjugacyEquiv` under composition of bijections. -/
lemma IsLambdaConjugacyEquiv.trans {e₁ : X ≃ Y} {e₂ : Y ≃ Z} {seqZ : ℕ → Z → Z} {k : Z → Z}
    {μ : Ordinal.{0}} (h₁ : IsLambdaConjugacyEquiv e₁ seqX f seqY g μ)
    (h₂ : IsLambdaConjugacyEquiv e₂ seqY g seqZ k μ) :
    IsLambdaConjugacyEquiv (e₁.trans e₂) seqX f seqZ k μ := by
  refine isLambdaConjugacyEquiv_iff_optionMap.mpr fun β hβ x ↦ ?_
  rw [show Option.map (e₁.trans e₂) (transfiniteIterate seqX f β x) =
    Option.map e₂ (Option.map e₁ (transfiniteIterate seqX f β x)) by rw [Option.map_map]; rfl,
    h₁.optionMap_transfiniteIterate hβ x]
  exact h₂.optionMap_transfiniteIterate hβ (e₁ x)

/-- Two systems `(seqX, f)` and `(seqY, g)` are *`μ`-conjugate* if a bijection witnesses
`IsLambdaConjugacyEquiv`. -/
def IsLambdaConjugate (seqX : ℕ → X → X) (f : X → X) (seqY : ℕ → Y → Y) (g : Y → Y)
    (μ : Ordinal.{0}) : Prop := ∃ e : X ≃ Y, IsLambdaConjugacyEquiv e seqX f seqY g μ

/-- Definitional unfolding of `Dynamics.IsLambdaConjugate`. -/
lemma isLambdaConjugate_def (seqX : ℕ → X → X) (f : X → X) (seqY : ℕ → Y → Y) (g : Y → Y)
    (μ : Ordinal.{0}) : IsLambdaConjugate seqX f seqY g μ =
      (∃ e : X ≃ Y, IsLambdaConjugacyEquiv e seqX f seqY g μ) := by rfl

/-- Existential characterization of `Dynamics.IsLambdaConjugate`. -/
@[simp] lemma isLambdaConjugate_iff {μ : Ordinal.{0}} : IsLambdaConjugate seqX f seqY g μ ↔
    ∃ e : X ≃ Y, IsLambdaConjugacyEquiv e seqX f seqY g μ := by rfl

/-- Antitonicity of `IsLambdaConjugate` in the ordinal bound `μ`. -/
lemma IsLambdaConjugate.mono {μ₁ μ₂ : Ordinal.{0}} (hle : μ₁ ≤ μ₂)
    (h : IsLambdaConjugate seqX f seqY g μ₂) : IsLambdaConjugate seqX f seqY g μ₁ :=
  let ⟨e, he⟩ := h; ⟨e, he.mono hle⟩

/-- Reflexivity of `IsLambdaConjugate`. -/
lemma IsLambdaConjugate.refl (seq : ℕ → X → X) (f : X → X) (μ : Ordinal.{0}) :
    IsLambdaConjugate seq f seq f μ := ⟨Equiv.refl X, IsLambdaConjugacyEquiv.refl seq f μ⟩

/-- Symmetry of `IsLambdaConjugate`. -/
lemma IsLambdaConjugate.symm {μ : Ordinal.{0}} (h : IsLambdaConjugate seqX f seqY g μ) :
    IsLambdaConjugate seqY g seqX f μ := let ⟨e, he⟩ := h; ⟨e.symm, he.symm⟩

/-- Transitivity of `IsLambdaConjugate`. -/
lemma IsLambdaConjugate.trans {seqZ : ℕ → Z → Z} {k : Z → Z} {μ : Ordinal.{0}}
    (h₁ : IsLambdaConjugate seqX f seqY g μ) (h₂ : IsLambdaConjugate seqY g seqZ k μ) :
    IsLambdaConjugate seqX f seqZ k μ :=
  let ⟨e₁, he₁⟩ := h₁; let ⟨e₂, he₂⟩ := h₂; ⟨e₁.trans e₂, he₁.trans he₂⟩

section Topological

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Topological `μ`-conjugacy via a homeomorphism `h : X ≃ₜ Y`. -/
def IsTopLambdaConjugacy (h : X ≃ₜ Y) (seqX : ℕ → X → X) (f : X → X) (seqY : ℕ → Y → Y)
    (g : Y → Y) (μ : Ordinal.{0}) : Prop := IsLambdaConjugacyEquiv h.toEquiv seqX f seqY g μ

/-- Definitional unfolding of `Dynamics.IsTopLambdaConjugacy`. -/
lemma isTopLambdaConjugacy_def (h : X ≃ₜ Y) (seqX : ℕ → X → X) (f : X → X) (seqY : ℕ → Y → Y)
    (g : Y → Y) (μ : Ordinal.{0}) : IsTopLambdaConjugacy h seqX f seqY g μ =
      IsLambdaConjugacyEquiv h.toEquiv seqX f seqY g μ := by rfl

/-- Characterization of `Dynamics.IsTopLambdaConjugacy` via the underlying bijection. -/
@[simp] lemma isTopLambdaConjugacy_iff {h : X ≃ₜ Y} {μ : Ordinal.{0}} :
    IsTopLambdaConjugacy h seqX f seqY g μ ↔
      IsLambdaConjugacyEquiv h.toEquiv seqX f seqY g μ := by rfl

/-- Reflexivity of `IsTopLambdaConjugacy` via `Homeomorph.refl`. -/
lemma IsTopLambdaConjugacy.refl (seq : ℕ → X → X) (f : X → X) (μ : Ordinal.{0}) :
    IsTopLambdaConjugacy (Homeomorph.refl X) seq f seq f μ := IsLambdaConjugacyEquiv.refl seq f μ

/-- Symmetry of `IsTopLambdaConjugacy` via `h.symm`. -/
lemma IsTopLambdaConjugacy.symm {h : X ≃ₜ Y} {μ : Ordinal.{0}}
    (hh : IsTopLambdaConjugacy h seqX f seqY g μ) :
    IsTopLambdaConjugacy h.symm seqY g seqX f μ := IsLambdaConjugacyEquiv.symm hh

/-- Transitivity of `IsTopLambdaConjugacy` under composition of homeomorphisms. -/
lemma IsTopLambdaConjugacy.trans {h₁ : X ≃ₜ Y} {h₂ : Y ≃ₜ Z} {seqZ : ℕ → Z → Z} {k : Z → Z}
    {μ : Ordinal.{0}} (hh₁ : IsTopLambdaConjugacy h₁ seqX f seqY g μ)
    (hh₂ : IsTopLambdaConjugacy h₂ seqY g seqZ k μ) :
    IsTopLambdaConjugacy (h₁.trans h₂) seqX f seqZ k μ := IsLambdaConjugacyEquiv.trans hh₁ hh₂

/-- Under finite convergence, topological `ω`-conjugacy via `h` reduces to
`h.IsTopologicalConjugacy f g`. -/
theorem isTopLambdaConjugacy_omega0_iff {h : X ≃ₜ Y} (hf : IsFinitelyConvergent seqX f)
    (hg : IsFinitelyConvergent seqY g) :
    IsTopLambdaConjugacy h seqX f seqY g ω ↔ h.IsTopologicalConjugacy f g := by
  rw [isTopLambdaConjugacy_iff, isLambdaConjugacyEquiv_omega0_iff hf hg,
    Homeomorph.isTopologicalConjugacy_iff]; rfl

/-- Existence of a topological `μ`-conjugacy between `(seqX, f)` and `(seqY, g)`. -/
def IsTopLambdaConjugate (seqX : ℕ → X → X) (f : X → X) (seqY : ℕ → Y → Y) (g : Y → Y)
    (μ : Ordinal.{0}) : Prop := ∃ h : X ≃ₜ Y, IsTopLambdaConjugacy h seqX f seqY g μ

/-- Definitional unfolding of `Dynamics.IsTopLambdaConjugate`. -/
lemma isTopLambdaConjugate_def (seqX : ℕ → X → X) (f : X → X) (seqY : ℕ → Y → Y) (g : Y → Y)
    (μ : Ordinal.{0}) : IsTopLambdaConjugate seqX f seqY g μ =
      (∃ h : X ≃ₜ Y, IsTopLambdaConjugacy h seqX f seqY g μ) := by rfl

/-- Existential characterization of `Dynamics.IsTopLambdaConjugate`. -/
@[simp] lemma isTopLambdaConjugate_iff {μ : Ordinal.{0}} : IsTopLambdaConjugate seqX f seqY g μ ↔
    ∃ h : X ≃ₜ Y, IsTopLambdaConjugacy h seqX f seqY g μ := by rfl

/-- Reflexivity of `IsTopLambdaConjugate`. -/
lemma IsTopLambdaConjugate.refl (seq : ℕ → X → X) (f : X → X) (μ : Ordinal.{0}) :
    IsTopLambdaConjugate seq f seq f μ := ⟨Homeomorph.refl X, IsTopLambdaConjugacy.refl seq f μ⟩

/-- Symmetry of `IsTopLambdaConjugate`. -/
lemma IsTopLambdaConjugate.symm {μ : Ordinal.{0}} (h : IsTopLambdaConjugate seqX f seqY g μ) :
    IsTopLambdaConjugate seqY g seqX f μ := let ⟨e, he⟩ := h; ⟨e.symm, he.symm⟩

/-- Transitivity of `IsTopLambdaConjugate`. -/
lemma IsTopLambdaConjugate.trans {seqZ : ℕ → Z → Z} {k : Z → Z} {μ : Ordinal.{0}}
    (h₁ : IsTopLambdaConjugate seqX f seqY g μ) (h₂ : IsTopLambdaConjugate seqY g seqZ k μ) :
    IsTopLambdaConjugate seqX f seqZ k μ :=
  let ⟨e₁, he₁⟩ := h₁; let ⟨e₂, he₂⟩ := h₂; ⟨e₁.trans e₂, he₁.trans he₂⟩

/-- Under finite convergence, topological `ω`-conjugacy coincides with
`Dynamics.IsTopologicallyConjugate`. -/
theorem isTopLambdaConjugate_omega0_iff (hf : IsFinitelyConvergent seqX f)
    (hg : IsFinitelyConvergent seqY g) :
    IsTopLambdaConjugate seqX f seqY g ω ↔ IsTopologicallyConjugate f g := by
  simp only [isTopLambdaConjugate_iff, isTopologicallyConjugate_iff]
  exact exists_congr fun h ↦ isTopLambdaConjugacy_omega0_iff hf hg

end Topological

/-- Complete conjugacy at a shared system ordinal degree `μ ≤ ω₁`. -/
def IsCompletelyConjugate (seqX : ℕ → X → X) (f : X → X) (seqY : ℕ → Y → Y) (g : Y → Y) : Prop :=
  ∃ μ : Ordinal.{0}, μ ≤ ω₁ ∧ μ = systemDegree seqX f ∧ μ = systemDegree seqY g ∧
    IsLambdaConjugate seqX f seqY g μ

/-- Definitional unfolding of `Dynamics.IsCompletelyConjugate`. -/
lemma isCompletelyConjugate_def (seqX : ℕ → X → X) (f : X → X) (seqY : ℕ → Y → Y) (g : Y → Y) :
    IsCompletelyConjugate seqX f seqY g = (∃ μ : Ordinal.{0}, μ ≤ ω₁ ∧ μ = systemDegree seqX f ∧
      μ = systemDegree seqY g ∧ IsLambdaConjugate seqX f seqY g μ) := by rfl

/-- Existential characterization of `Dynamics.IsCompletelyConjugate`. -/
@[simp] lemma isCompletelyConjugate_iff : IsCompletelyConjugate seqX f seqY g ↔
    (∃ μ : Ordinal.{0}, μ ≤ ω₁ ∧ μ = systemDegree seqX f ∧ μ = systemDegree seqY g ∧
      IsLambdaConjugate seqX f seqY g μ) := by rfl

/-- Reflexivity of `IsCompletelyConjugate`. -/
lemma IsCompletelyConjugate.refl (seq : ℕ → X → X) (f : X → X) :
    IsCompletelyConjugate seq f seq f :=
  ⟨systemDegree seq f, systemDegree_le_omega_one seq f, rfl, rfl, IsLambdaConjugate.refl seq f _⟩

/-- Symmetry of `IsCompletelyConjugate`. -/
lemma IsCompletelyConjugate.symm (h : IsCompletelyConjugate seqX f seqY g) :
    IsCompletelyConjugate seqY g seqX f :=
  let ⟨μ, hμω, hμX, hμY, hc⟩ := h; ⟨μ, hμω, hμY, hμX, hc.symm⟩

/-- Transitivity of `IsCompletelyConjugate`. -/
lemma IsCompletelyConjugate.trans {seqZ : ℕ → Z → Z} {k : Z → Z}
    (h₁ : IsCompletelyConjugate seqX f seqY g) (h₂ : IsCompletelyConjugate seqY g seqZ k) :
    IsCompletelyConjugate seqX f seqZ k := by
  rcases h₁ with ⟨μ₁, h₁ω, h₁X, h₁Y, hc₁⟩
  rcases h₂ with ⟨μ₂, _, h₂Y, h₂Z, hc₂⟩
  obtain rfl : μ₁ = μ₂ := h₁Y.trans h₂Y.symm
  exact ⟨μ₁, h₁ω, h₁X, h₂Z, hc₁.trans hc₂⟩

section TopologicalComplete

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Topological complete conjugacy at a shared system ordinal degree `μ ≤ ω₁`. -/
def IsTopCompletelyConjugate (seqX : ℕ → X → X) (f : X → X) (seqY : ℕ → Y → Y)
    (g : Y → Y) : Prop :=
  ∃ μ : Ordinal.{0}, μ ≤ ω₁ ∧ μ = systemDegree seqX f ∧ μ = systemDegree seqY g ∧
    IsTopLambdaConjugate seqX f seqY g μ

/-- Definitional unfolding of `Dynamics.IsTopCompletelyConjugate`. -/
lemma isTopCompletelyConjugate_def (seqX : ℕ → X → X) (f : X → X) (seqY : ℕ → Y → Y)
    (g : Y → Y) : IsTopCompletelyConjugate seqX f seqY g = (∃ μ : Ordinal.{0}, μ ≤ ω₁ ∧
      μ = systemDegree seqX f ∧ μ = systemDegree seqY g ∧
        IsTopLambdaConjugate seqX f seqY g μ) := by rfl

/-- Existential characterization of `Dynamics.IsTopCompletelyConjugate`. -/
@[simp] lemma isTopCompletelyConjugate_iff : IsTopCompletelyConjugate seqX f seqY g ↔
    (∃ μ : Ordinal.{0}, μ ≤ ω₁ ∧ μ = systemDegree seqX f ∧ μ = systemDegree seqY g ∧
      IsTopLambdaConjugate seqX f seqY g μ) := by rfl

/-- Topological complete conjugacy implies bijective complete conjugacy. -/
lemma IsTopCompletelyConjugate.isCompletelyConjugate (h : IsTopCompletelyConjugate seqX f seqY g) :
    IsCompletelyConjugate seqX f seqY g :=
  let ⟨μ, hμω, hμX, hμY, ⟨e, he⟩⟩ := h; ⟨μ, hμω, hμX, hμY, ⟨e.toEquiv, he⟩⟩

/-- Reflexivity of `IsTopCompletelyConjugate`. -/
lemma IsTopCompletelyConjugate.refl (seq : ℕ → X → X) (f : X → X) :
    IsTopCompletelyConjugate seq f seq f :=
  ⟨systemDegree seq f, systemDegree_le_omega_one seq f, rfl, rfl, IsTopLambdaConjugate.refl seq f _⟩

/-- Symmetry of `IsTopCompletelyConjugate`. -/
lemma IsTopCompletelyConjugate.symm (h : IsTopCompletelyConjugate seqX f seqY g) :
    IsTopCompletelyConjugate seqY g seqX f :=
  let ⟨μ, hμω, hμX, hμY, hc⟩ := h; ⟨μ, hμω, hμY, hμX, hc.symm⟩

/-- Transitivity of `IsTopCompletelyConjugate`. -/
lemma IsTopCompletelyConjugate.trans {seqZ : ℕ → Z → Z} {k : Z → Z}
    (h₁ : IsTopCompletelyConjugate seqX f seqY g) (h₂ : IsTopCompletelyConjugate seqY g seqZ k) :
    IsTopCompletelyConjugate seqX f seqZ k := by
  rcases h₁ with ⟨μ₁, h₁ω, h₁X, h₁Y, hc₁⟩
  rcases h₂ with ⟨μ₂, _, h₂Y, h₂Z, hc₂⟩
  obtain rfl : μ₁ = μ₂ := h₁Y.trans h₂Y.symm
  exact ⟨μ₁, h₁ω, h₁X, h₂Z, hc₁.trans hc₂⟩

end TopologicalComplete

end

end TransfiniteConjugacy

section SequentialConjugacy

variable {X Y Z : Type*}

/-- Bijective sequential conjugacy: `Function.Semiconj e (seqX n) (seqY n)` for every `n`. -/
def IsSeqConjugacyEquiv (e : X ≃ Y) (seqX : ℕ → X → X) (seqY : ℕ → Y → Y) : Prop :=
  ∀ n : ℕ, Function.Semiconj e (seqX n) (seqY n)

/-- Definitional unfolding of `Dynamics.IsSeqConjugacyEquiv`. -/
lemma isSeqConjugacyEquiv_def (e : X ≃ Y) (seqX : ℕ → X → X) (seqY : ℕ → Y → Y) :
    IsSeqConjugacyEquiv e seqX seqY = ∀ n : ℕ, Function.Semiconj e (seqX n) (seqY n) := by rfl

section
variable {seqX : ℕ → X → X} {seqY : ℕ → Y → Y}

/-- Universal characterization of `Dynamics.IsSeqConjugacyEquiv`. -/
@[simp] lemma isSeqConjugacyEquiv_iff {e : X ≃ Y} :
    IsSeqConjugacyEquiv e seqX seqY ↔ ∀ n : ℕ, Function.Semiconj e (seqX n) (seqY n) := by rfl

/-- Reflexivity of `IsSeqConjugacyEquiv`. -/
lemma IsSeqConjugacyEquiv.refl (seq : ℕ → X → X) : IsSeqConjugacyEquiv (Equiv.refl X) seq seq :=
  fun _ ↦ Semiconj.id_left

/-- Symmetry of `IsSeqConjugacyEquiv`. -/
lemma IsSeqConjugacyEquiv.symm {e : X ≃ Y} (h : IsSeqConjugacyEquiv e seqX seqY) :
    IsSeqConjugacyEquiv e.symm seqY seqX := fun n ↦ (h n).inverse_left e.left_inv e.right_inv

/-- Transitivity of `IsSeqConjugacyEquiv`. -/
lemma IsSeqConjugacyEquiv.trans {e₁ : X ≃ Y} {e₂ : Y ≃ Z} {seqZ : ℕ → Z → Z}
    (h₁ : IsSeqConjugacyEquiv e₁ seqX seqY) (h₂ : IsSeqConjugacyEquiv e₂ seqY seqZ) :
    IsSeqConjugacyEquiv (e₁.trans e₂) seqX seqZ := fun n ↦ (h₂ n).comp_left (h₁ n)

section
variable {e : X ≃ Y} {f : X → X} {g : Y → Y}

/-- Under finite convergence, a sequential conjugacy intertwines the limit maps `f` and `g`. -/
theorem IsSeqConjugacyEquiv.semiconj (h : IsSeqConjugacyEquiv e seqX seqY)
    (hf : IsFinitelyConvergent seqX f) (hg : IsFinitelyConvergent seqY g) :
    Function.Semiconj e f g := fun x ↦ by
  obtain ⟨N₁, hN₁⟩ := isFinitelyConvergent_iff.mp hf x
  obtain ⟨N₂, hN₂⟩ := isFinitelyConvergent_iff.mp hg (e x)
  let n := max N₁ N₂ + 1
  calc e (f x) = e (seqX n x) := congrArg e (hN₁ n (Nat.lt_succ_of_le (le_max_left N₁ N₂))).symm
    _ = seqY n (e x) := h n x
    _ = g (e x) := hN₂ n (Nat.lt_succ_of_le (le_max_right N₁ N₂))

private lemma mem_mapOrbit_image_iff (h : Function.Semiconj e f g) (x y : X) :
    e y ∈ mapOrbit g (e x) ↔ y ∈ mapOrbit f x := by
  simp only [mem_mapOrbit_iff]
  exact exists_congr fun k ↦ and_congr_right fun _ ↦ by
    rw [← (h.iterate_right k).eq x, e.injective.eq_iff]

private lemma mem_asymptoticOrbit_image_iff (h : IsSeqConjugacyEquiv e seqX seqY) (x y : X) :
    e y ∈ asymptoticOrbit seqY (e x) ↔ y ∈ asymptoticOrbit seqX x := by
  simp only [mem_asymptoticOrbit_iff]
  exact Filter.eventually_congr
    (Filter.Eventually.of_forall fun n ↦ mem_mapOrbit_image_iff (h n) x y)

private lemma orbitLt_image_iff (h : Function.Semiconj e f g) (x y z : X) :
    orbitLt g (e x) (e y) (e z) ↔ orbitLt f x y z := by
  simp only [orbitLt_iff, mem_mapOrbit_image_iff h]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun k ↦
    and_congr_right fun _ ↦ ?_
  rw [← (h.iterate_right k).eq x, e.injective.eq_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun j _ ↦ ?_
  rw [← (h.iterate_right j).eq x, ne_eq, ne_eq, e.injective.eq_iff]

private lemma asymptoticLt_image_iff (h : IsSeqConjugacyEquiv e seqX seqY) (x y z : X) :
    asymptoticLt seqY (e x) (e y) (e z) ↔ asymptoticLt seqX x y z := by
  simp only [asymptoticLt_iff_eventually, mem_asymptoticOrbit_image_iff h]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ Filter.eventually_congr
    (Filter.Eventually.of_forall fun n ↦ orbitLt_image_iff (h n) x y z)

private lemma isNextBasicIterate_image_mp (h : IsSeqConjugacyEquiv e seqX seqY)
    (x : X) (O : Set X) (z : X) (hz : IsNextBasicIterate seqX x O z) :
    IsNextBasicIterate seqY (e x) (e '' O) (e z) := by
  rw [isNextBasicIterate_iff] at hz ⊢
  rcases hz with ⟨hz_orb, hzO, hz_min, hz_well⟩
  refine ⟨(mem_asymptoticOrbit_image_iff h x z).mpr hz_orb,
    fun ⟨a, haO, hae⟩ ↦ hzO (e.injective hae ▸ haO), ?_, ?_⟩
  · rintro _ ⟨a, haO, rfl⟩
    exact (asymptoticLt_image_iff h x a z).mpr (hz_min a haO)
  · intro b hb_orb hbO hbz
    rw [← e.apply_symm_apply b]
    refine (asymptoticLt_image_iff h x z (e.symm b)).mpr (hz_well (e.symm b) ?_ ?_ ?_)
    · exact (mem_asymptoticOrbit_image_iff h x (e.symm b)).mp (by simpa using hb_orb)
    · exact fun hm ↦ hbO ⟨e.symm b, hm, e.apply_symm_apply b⟩
    · exact fun heq ↦ hbz (by simpa using congrArg e heq)

private lemma isNextBasicIterate_image_iff (h : IsSeqConjugacyEquiv e seqX seqY)
    (x : X) (O : Set X) (z : X) :
    IsNextBasicIterate seqY (e x) (e '' O) (e z) ↔ IsNextBasicIterate seqX x O z := by
  refine ⟨fun hz ↦ ?_, isNextBasicIterate_image_mp h x O z⟩
  simpa [e.symm_image_image] using isNextBasicIterate_image_mp h.symm (e x) (e '' O) (e z) hz

private lemma optionMap_basicIterate_of_seq (h : IsSeqConjugacyEquiv e seqX seqY)
    (hf : IsFinitelyConvergent seqX f) (hg : IsFinitelyConvergent seqY g) (β : Ordinal.{0}) :
    ∀ x : X, Option.map e (basicIterate seqX f β x) = basicIterate seqY g β (e x) := by
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro x
    -- Step 1: Handle base cases `β = 0`, `β = 1`, and cutoffs `ω₁ ≤ β`.
    rcases eq_or_ne β 0 with rfl | h0
    · simp
    rcases eq_or_ne β 1 with rfl | h1
    · simp [(h.semiconj hf hg).eq x]
    rcases le_or_gt ω₁ β with hw | hltω
    · rw [basicIterate_of_omega_one_le hw, basicIterate_of_omega_one_le hw, Option.map_none]
    -- Step 2: For `1 < β < ω₁`, match `some z` outputs via `basicOrbitPrefix`.
    have h1lt : 1 < β := lt_of_le_of_ne (Order.one_le_iff_ne_zero.mpr h0) h1.symm
    have hopt : ∀ z : X,
        basicIterate seqX f β x = some z ↔ basicIterate seqY g β (e x) = some (e z) := by
      intro z
      rw [basicIterate_eq_some_iff_of_one_lt h1lt hltω,
        basicIterate_eq_some_iff_of_one_lt h1lt hltω]
      have hdom : (∀ γ : Ordinal.{0}, 1 ≤ γ → γ < β → (basicIterate seqX f γ x).isSome) ↔
          (∀ γ : Ordinal.{0}, 1 ≤ γ → γ < β → (basicIterate seqY g γ (e x)).isSome) :=
        forall₃_congr fun γ _ hγ ↦ by rw [← ih γ hγ x, Option.isSome_map]
      have hpre : basicOrbitPrefix seqY g β (e x) = e '' basicOrbitPrefix seqX f β x := by
        ext y'
        rw [e.image_eq_preimage_symm]
        simp only [mem_preimage, mem_basicOrbitPrefix_iff]
        refine exists_congr fun γ ↦ and_congr_right fun _ ↦ and_congr_right fun hγ ↦ ?_
        rw [← ih γ hγ x, Option.map_eq_some_iff]
        exact ⟨fun ⟨a, ha, hae⟩ ↦ (e.eq_symm_apply.mpr hae) ▸ ha,
          fun ha ↦ ⟨e.symm y', ha, e.apply_symm_apply y'⟩⟩
      rw [hpre, isNextBasicIterate_image_iff h]
      exact and_congr hdom Iff.rfl
    cases hbx : basicIterate seqX f β x with
    | none =>
      cases hby : basicIterate seqY g β (e x) with
      | none => rfl
      | some y' =>
        have hs := (hopt (e.symm y')).mpr (by simpa using hby)
        rw [hbx] at hs
        cases hs
    | some z => exact ((hopt z).mp hbx).symm

private lemma hasTransfiniteIterate_of_seq (h : IsSeqConjugacyEquiv e seqX seqY)
    (hf : IsFinitelyConvergent seqX f) (hg : IsFinitelyConvergent seqY g)
    {x z : X} {β : Ordinal.{0}} (hd : HasTransfiniteIterate seqX f x β z) :
    HasTransfiniteIterate seqY g (e x) β (e z) := by
  induction hd with
  | zero u => exact HasTransfiniteIterate.zero (e u)
  | @basic u _ γ hbasic =>
    have hb := optionMap_basicIterate_of_seq h hf hg γ u
    rw [hbasic, Option.map_some] at hb
    exact HasTransfiniteIterate.basic hb.symm
  | comp _ _ ih₁ ih₂ => exact HasTransfiniteIterate.comp ih₁ ih₂

/-- Under finite convergence, a sequential conjugacy gives a `μ`-conjugacy at every `μ`. -/
theorem IsSeqConjugacyEquiv.isLambdaConjugacyEquiv (h : IsSeqConjugacyEquiv e seqX seqY)
    (hf : IsFinitelyConvergent seqX f) (hg : IsFinitelyConvergent seqY g) (μ : Ordinal.{0}) :
    IsLambdaConjugacyEquiv e seqX f seqY g μ := by
  refine isLambdaConjugacyEquiv_iff_optionMap.mpr fun β _ x ↦ ?_
  cases htx : transfiniteIterate seqX f β x with
  | some z =>
    have hd := hasTransfiniteIterate_of_seq h hf hg ((transfiniteIterate_eq_some_iff hf).mp htx)
    rw [Option.map_some, (transfiniteIterate_eq_some_iff hg).mpr hd]
  | none =>
    cases hty : transfiniteIterate seqY g β (e x) with
    | none => rfl
    | some y' =>
      have hdx := hasTransfiniteIterate_of_seq h.symm hg hf
        ((transfiniteIterate_eq_some_iff hg).mp hty)
      rw [e.symm_apply_apply] at hdx
      have hs := (transfiniteIterate_eq_some_iff hf).mpr hdx
      rw [htx] at hs
      cases hs

private lemma pointDegree_le_of_isSeqConjugacyEquiv (h : IsSeqConjugacyEquiv e seqX seqY)
    (hf : IsFinitelyConvergent seqX f) (hg : IsFinitelyConvergent seqY g) (x : X) :
    pointDegree seqX f x ≤ pointDegree seqY g (e x) := by
  have hω₁ := h.isLambdaConjugacyEquiv hf hg ω₁
  refine (le_pointDegree_iff hg).mpr fun β hβ ↦ ?_
  rw [← hω₁.optionMap_transfiniteIterate (hβ.trans (pointDegree_lt_omega_one hf x)) x,
    Option.isSome_map]
  exact (lt_pointDegree_iff hf).mp hβ

/-- Under finite convergence, a sequential conjugacy preserves pointwise ordinal degrees. -/
theorem IsSeqConjugacyEquiv.pointDegree_eq (h : IsSeqConjugacyEquiv e seqX seqY)
    (hf : IsFinitelyConvergent seqX f) (hg : IsFinitelyConvergent seqY g) (x : X) :
    pointDegree seqY g (e x) = pointDegree seqX f x := by
  refine le_antisymm ?_ (pointDegree_le_of_isSeqConjugacyEquiv h hf hg x)
  simpa using pointDegree_le_of_isSeqConjugacyEquiv h.symm hg hf (e x)

/-- Under finite convergence, a sequential conjugacy preserves system ordinal degree. -/
theorem IsSeqConjugacyEquiv.systemDegree_eq (h : IsSeqConjugacyEquiv e seqX seqY)
    (hf : IsFinitelyConvergent seqX f) (hg : IsFinitelyConvergent seqY g) :
    systemDegree seqY g = systemDegree seqX f := by
  have hrange : Set.range (pointDegree seqY g) = Set.range (pointDegree seqX f) := by
    ext α
    refine ⟨?_, fun ⟨x, hx⟩ ↦ ⟨e x, hx ▸ h.pointDegree_eq hf hg x⟩⟩
    rintro ⟨y, rfl⟩
    exact ⟨e.symm y, by simpa using (h.pointDegree_eq hf hg (e.symm y)).symm⟩
  rw [systemDegree_def, systemDegree_def, iSup, iSup, hrange]

end

/-- Existence of a bijective sequential conjugacy between `seqX` and `seqY`. -/
def IsSeqConjugate (seqX : ℕ → X → X) (seqY : ℕ → Y → Y) : Prop :=
  ∃ e : X ≃ Y, IsSeqConjugacyEquiv e seqX seqY

/-- Definitional unfolding of `Dynamics.IsSeqConjugate`. -/
lemma isSeqConjugate_def (seqX : ℕ → X → X) (seqY : ℕ → Y → Y) :
    IsSeqConjugate seqX seqY = ∃ e : X ≃ Y, IsSeqConjugacyEquiv e seqX seqY := by rfl

/-- Existential characterization of `Dynamics.IsSeqConjugate`. -/
@[simp] lemma isSeqConjugate_iff : IsSeqConjugate seqX seqY ↔
    ∃ e : X ≃ Y, IsSeqConjugacyEquiv e seqX seqY := by rfl

/-- Reflexivity of `IsSeqConjugate`. -/
lemma IsSeqConjugate.refl (seq : ℕ → X → X) : IsSeqConjugate seq seq :=
  ⟨Equiv.refl X, IsSeqConjugacyEquiv.refl seq⟩

/-- Symmetry of `IsSeqConjugate`. -/
lemma IsSeqConjugate.symm (h : IsSeqConjugate seqX seqY) : IsSeqConjugate seqY seqX :=
  let ⟨e, he⟩ := h; ⟨e.symm, he.symm⟩

/-- Transitivity of `IsSeqConjugate`. -/
lemma IsSeqConjugate.trans {seqZ : ℕ → Z → Z} (h₁ : IsSeqConjugate seqX seqY)
    (h₂ : IsSeqConjugate seqY seqZ) : IsSeqConjugate seqX seqZ :=
  let ⟨e₁, he₁⟩ := h₁; let ⟨e₂, he₂⟩ := h₂; ⟨e₁.trans e₂, he₁.trans he₂⟩

/-- Under finite convergence, sequential conjugacy implies complete conjugacy. -/
theorem IsSeqConjugate.isCompletelyConjugate {f : X → X} {g : Y → Y}
    (h : IsSeqConjugate seqX seqY) (hf : IsFinitelyConvergent seqX f)
    (hg : IsFinitelyConvergent seqY g) : IsCompletelyConjugate seqX f seqY g :=
  let ⟨e, he⟩ := h; ⟨systemDegree seqX f, systemDegree_le_omega_one seqX f, rfl,
    (he.systemDegree_eq hf hg).symm, ⟨e, he.isLambdaConjugacyEquiv hf hg _⟩⟩

section TopologicalSeq

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Topological sequential conjugacy: `h.IsTopologicalConjugacy (seqX n) (seqY n)` for all `n`. -/
def IsTopSeqConjugacy (h : X ≃ₜ Y) (seqX : ℕ → X → X) (seqY : ℕ → Y → Y) : Prop :=
  ∀ n : ℕ, h.IsTopologicalConjugacy (seqX n) (seqY n)

/-- Definitional unfolding of `Dynamics.IsTopSeqConjugacy`. -/
lemma isTopSeqConjugacy_def (h : X ≃ₜ Y) (seqX : ℕ → X → X) (seqY : ℕ → Y → Y) :
    IsTopSeqConjugacy h seqX seqY = ∀ n : ℕ, h.IsTopologicalConjugacy (seqX n) (seqY n) := by rfl

/-- Universal characterization of `Dynamics.IsTopSeqConjugacy`. -/
@[simp] lemma isTopSeqConjugacy_iff {h : X ≃ₜ Y} :
    IsTopSeqConjugacy h seqX seqY ↔ ∀ n : ℕ, h.IsTopologicalConjugacy (seqX n) (seqY n) := by rfl

/-- Reflexivity of `IsTopSeqConjugacy`. -/
lemma IsTopSeqConjugacy.refl (seq : ℕ → X → X) : IsTopSeqConjugacy (Homeomorph.refl X) seq seq :=
  fun n ↦ Homeomorph.IsTopologicalConjugacy.refl (seq n)

/-- Symmetry of `IsTopSeqConjugacy`. -/
lemma IsTopSeqConjugacy.symm {h : X ≃ₜ Y} (hh : IsTopSeqConjugacy h seqX seqY) :
    IsTopSeqConjugacy h.symm seqY seqX := fun n ↦ (hh n).symm

/-- Transitivity of `IsTopSeqConjugacy`. -/
lemma IsTopSeqConjugacy.trans {h₁ : X ≃ₜ Y} {h₂ : Y ≃ₜ Z} {seqZ : ℕ → Z → Z}
    (hh₁ : IsTopSeqConjugacy h₁ seqX seqY) (hh₂ : IsTopSeqConjugacy h₂ seqY seqZ) :
    IsTopSeqConjugacy (h₁.trans h₂) seqX seqZ := fun n ↦ (hh₁ n).trans (hh₂ n)

/-- Under finite convergence, `IsTopSeqConjugacy` preserves limit-map topological conjugacy. -/
theorem IsTopSeqConjugacy.isTopologicalConjugacy {h : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hh : IsTopSeqConjugacy h seqX seqY) (hf : IsFinitelyConvergent seqX f)
    (hg : IsFinitelyConvergent seqY g) : h.IsTopologicalConjugacy f g :=
  IsSeqConjugacyEquiv.semiconj hh hf hg

/-- Under finite convergence, `IsTopSeqConjugacy` gives `IsTopLambdaConjugacy` at every `μ`. -/
theorem IsTopSeqConjugacy.isTopLambdaConjugacy {h : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hh : IsTopSeqConjugacy h seqX seqY) (hf : IsFinitelyConvergent seqX f)
    (hg : IsFinitelyConvergent seqY g) (μ : Ordinal.{0}) :
    IsTopLambdaConjugacy h seqX f seqY g μ := IsSeqConjugacyEquiv.isLambdaConjugacyEquiv hh hf hg μ

/-- Existence of a topological sequential conjugacy between `seqX` and `seqY`. -/
def IsTopSeqConjugate (seqX : ℕ → X → X) (seqY : ℕ → Y → Y) : Prop :=
  ∃ h : X ≃ₜ Y, IsTopSeqConjugacy h seqX seqY

/-- Definitional unfolding of `Dynamics.IsTopSeqConjugate`. -/
lemma isTopSeqConjugate_def (seqX : ℕ → X → X) (seqY : ℕ → Y → Y) :
    IsTopSeqConjugate seqX seqY = ∃ h : X ≃ₜ Y, IsTopSeqConjugacy h seqX seqY := by rfl

/-- Existential characterization of `Dynamics.IsTopSeqConjugate`. -/
@[simp] lemma isTopSeqConjugate_iff : IsTopSeqConjugate seqX seqY ↔
    ∃ h : X ≃ₜ Y, IsTopSeqConjugacy h seqX seqY := by rfl

/-- Reflexivity of `IsTopSeqConjugate`. -/
lemma IsTopSeqConjugate.refl (seq : ℕ → X → X) : IsTopSeqConjugate seq seq :=
  ⟨Homeomorph.refl X, IsTopSeqConjugacy.refl seq⟩

/-- Symmetry of `IsTopSeqConjugate`. -/
lemma IsTopSeqConjugate.symm (h : IsTopSeqConjugate seqX seqY) : IsTopSeqConjugate seqY seqX :=
  let ⟨e, he⟩ := h; ⟨e.symm, he.symm⟩

/-- Transitivity of `IsTopSeqConjugate`. -/
lemma IsTopSeqConjugate.trans {seqZ : ℕ → Z → Z} (h₁ : IsTopSeqConjugate seqX seqY)
    (h₂ : IsTopSeqConjugate seqY seqZ) : IsTopSeqConjugate seqX seqZ :=
  let ⟨e₁, he₁⟩ := h₁; let ⟨e₂, he₂⟩ := h₂; ⟨e₁.trans e₂, he₁.trans he₂⟩

/-- Under finite convergence, `IsTopSeqConjugate` preserves limit-map topological conjugacy. -/
theorem IsTopSeqConjugate.isTopologicallyConjugate {f : X → X} {g : Y → Y}
    (h : IsTopSeqConjugate seqX seqY) (hf : IsFinitelyConvergent seqX f)
    (hg : IsFinitelyConvergent seqY g) : IsTopologicallyConjugate f g :=
  let ⟨e, he⟩ := h; ⟨e, he.isTopologicalConjugacy hf hg⟩

/-- Under finite convergence, `IsTopSeqConjugate` implies topological complete conjugacy. -/
theorem IsTopSeqConjugate.isTopCompletelyConjugate {f : X → X} {g : Y → Y}
    (h : IsTopSeqConjugate seqX seqY) (hf : IsFinitelyConvergent seqX f)
    (hg : IsFinitelyConvergent seqY g) : IsTopCompletelyConjugate seqX f seqY g :=
  let ⟨e, he⟩ := h; ⟨systemDegree seqX f, systemDegree_le_omega_one seqX f, rfl,
    (IsSeqConjugacyEquiv.systemDegree_eq he hf hg).symm, ⟨e, he.isTopLambdaConjugacy hf hg _⟩⟩

end TopologicalSeq

end

end SequentialConjugacy

section OrbitalConvergence

variable {X : Type*}

/-- Orbital extended distance `⨆ k x, edist (f^[k] x) (g^[k] x)` on a pseudo-emetric space. -/
noncomputable def orbitalEDist [PseudoEMetricSpace X] (f g : X → X) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (x : X), edist (f^[k] x) (g^[k] x)

/-- Definitional unfolding of `Dynamics.orbitalEDist`. -/
lemma orbitalEDist_def [PseudoEMetricSpace X] (f g : X → X) :
    orbitalEDist f g = ⨆ (k : ℕ) (x : X), edist (f^[k] x) (g^[k] x) := by rfl

/-- Pointwise iterate bound by `Dynamics.orbitalEDist`. -/
theorem edist_iterate_le_orbitalEDist [PseudoEMetricSpace X] (f g : X → X) (k : ℕ) (x : X) :
    edist (f^[k] x) (g^[k] x) ≤ orbitalEDist f g := by
  rw [orbitalEDist_def]; exact le_iSup₂_of_le k x le_rfl

/-- Self orbital extended distance vanishes. -/
@[simp] lemma orbitalEDist_self [PseudoEMetricSpace X] (f : X → X) : orbitalEDist f f = 0 := by
  rw [orbitalEDist_def]; simp

/-- Symmetry of `Dynamics.orbitalEDist`. -/
theorem orbitalEDist_comm [PseudoEMetricSpace X] (f g : X → X) :
    orbitalEDist f g = orbitalEDist g f := by simp only [orbitalEDist_def, edist_comm]

/-- Triangle inequality for `Dynamics.orbitalEDist`. -/
theorem orbitalEDist_triangle [PseudoEMetricSpace X] (f g h : X → X) :
    orbitalEDist f h ≤ orbitalEDist f g + orbitalEDist g h := by
  rw [orbitalEDist_def]
  exact iSup₂_le fun k x ↦ (edist_triangle (f^[k] x) (g^[k] x) (h^[k] x)).trans
    (add_le_add (edist_iterate_le_orbitalEDist f g k x) (edist_iterate_le_orbitalEDist g h k x))

/-- Restriction of `Dynamics.orbitalEDist` to strictly positive iterate indices `1 ≤ k`. -/
theorem orbitalEDist_eq_iSup_pos [PseudoEMetricSpace X] (f g : X → X) :
    orbitalEDist f g = ⨆ (k : ℕ) (_ : 1 ≤ k) (x : X), edist (f^[k] x) (g^[k] x) := by
  refine le_antisymm ?_ (iSup₂_le fun k _ ↦ iSup_le fun x ↦ edist_iterate_le_orbitalEDist f g k x)
  rw [orbitalEDist_def]
  refine iSup₂_le fun k x ↦ ?_
  rcases k with _ | k
  · simp
  · exact le_iSup₂_of_le (k + 1) (Nat.succ_pos k)
      (le_iSup (fun y ↦ edist (f^[k + 1] y) (g^[k + 1] y)) x)

/-- In an `EMetricSpace`, `orbitalEDist f g = 0` holds if and only if `f = g`. -/
theorem orbitalEDist_eq_zero_iff [EMetricSpace X] {f g : X → X} : orbitalEDist f g = 0 ↔ f = g := by
  refine ⟨fun h ↦ funext fun x ↦ ?_, fun h ↦ h ▸ orbitalEDist_self f⟩
  have h1 := edist_iterate_le_orbitalEDist f g 1 x
  rw [h, nonpos_iff_eq_zero, Function.iterate_one, Function.iterate_one] at h1
  exact edist_eq_zero.mp h1

/-- Orbital convergence `orbitalEDist (seq n) f → 0` as `n → ∞`. -/
def IsOrbitallyConvergent [PseudoEMetricSpace X] (seq : ℕ → X → X) (f : X → X) : Prop :=
  Filter.Tendsto (fun n : ℕ ↦ orbitalEDist (seq n) f) Filter.atTop (nhds 0)

/-- Definitional unfolding of `Dynamics.IsOrbitallyConvergent`. -/
lemma isOrbitallyConvergent_def [PseudoEMetricSpace X] (seq : ℕ → X → X) (f : X → X) :
    IsOrbitallyConvergent seq f =
      Filter.Tendsto (fun n : ℕ ↦ orbitalEDist (seq n) f) Filter.atTop (nhds 0) := by rfl

/-- Filter-limit characterization of `Dynamics.IsOrbitallyConvergent`. -/
@[simp] lemma isOrbitallyConvergent_iff [PseudoEMetricSpace X] {seq : ℕ → X → X} {f : X → X} :
    IsOrbitallyConvergent seq f ↔
      Filter.Tendsto (fun n : ℕ ↦ orbitalEDist (seq n) f) Filter.atTop (nhds 0) := by rfl

/-- A constant sequence `(fun _ ↦ f)` converges orbitally to `f`. -/
lemma isOrbitallyConvergent_const [PseudoEMetricSpace X] (f : X → X) :
    IsOrbitallyConvergent (fun _ ↦ f) f := by simp

/-- Every finite sequence stabilizing at `f` converges orbitally to `f`. -/
theorem IsFiniteTransfiniteSeq.isOrbitallyConvergent [PseudoEMetricSpace X]
    {seq : ℕ → X → X} {f : X → X} (h : IsFiniteTransfiniteSeq seq f) :
    IsOrbitallyConvergent seq f := by
  obtain ⟨N, hN⟩ := isFiniteTransfiniteSeq_iff.mp h
  exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ by rw [hN n hn, orbitalEDist_self]

/-- Orbital convergence implies pointwise convergence of every finite iterate `(seq n)^[k] x`. -/
theorem IsOrbitallyConvergent.tendsto_iterate [PseudoEMetricSpace X]
    {seq : ℕ → X → X} {f : X → X} (h : IsOrbitallyConvergent seq f) (k : ℕ) (x : X) :
    Filter.Tendsto (fun n : ℕ ↦ (seq n)^[k] x) Filter.atTop (nhds (f^[k] x)) := by
  rw [EMetric.tendsto_nhds]
  intro ε hε
  filter_upwards [(tendsto_order.mp h).2 ε hε] with n hn
  exact (edist_iterate_le_orbitalEDist (seq n) f k x).trans_lt hn

end OrbitalConvergence

section Witnesses

/-- Every homeomorphism conjugates constant sequences sequentially. -/
theorem isTopSeqConjugate_const {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) (c : X) :
    IsTopSeqConjugate (fun (_ : ℕ) (_ : X) ↦ c) (fun (_ : ℕ) (_ : Y) ↦ h c) :=
  ⟨h, fun _ _ ↦ rfl⟩

/-- Every homeomorphism induces topological complete conjugacy between constant systems. -/
theorem isTopCompletelyConjugate_const {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) (c : X) : IsTopCompletelyConjugate (fun (_ : ℕ) (_ : X) ↦ c) (fun _ ↦ c)
      (fun (_ : ℕ) (_ : Y) ↦ h c) (fun _ ↦ h c) :=
  (isTopSeqConjugate_const h c).isTopCompletelyConjugate
    (isFinitelyConvergent_iff.mpr fun _ ↦ ⟨0, fun _ _ ↦ rfl⟩)
    (isFinitelyConvergent_iff.mpr fun _ ↦ ⟨0, fun _ _ ↦ rfl⟩)

private noncomputable def scalingIntervalHomeo : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 2 where
  toFun x := ⟨2 * x.1, by constructor <;> linarith [x.2.1, x.2.2]⟩
  invFun y := ⟨y.1 / 2, by constructor <;> linarith [y.2.1, y.2.2]⟩
  left_inv _ := by ext; dsimp; ring
  right_inv _ := by ext; dsimp; ring
  continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk fun x ↦ by
    change 2 * x.1 ∈ Set.Icc (0 : ℝ) 2
    constructor <;> linarith [x.2.1, x.2.2]
  continuous_invFun := (continuous_subtype_val.div_const 2).subtype_mk fun y ↦ by
    constructor <;> linarith [y.2.1, y.2.2]

private noncomputable def halfUnitMap (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨x.1 / 2, by constructor <;> linarith [x.2.1, x.2.2]⟩

private noncomputable def halfUnitSeq (n : ℕ) (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  if x.1 ≤ (2 : ℝ)⁻¹ ^ (n + 1) then ⟨0, le_rfl, zero_le_one⟩ else halfUnitMap x

private lemma halfUnitMap_continuous : Continuous halfUnitMap :=
  (continuous_subtype_val.div_const 2).subtype_mk fun x ↦ by
    constructor <;> linarith [x.2.1, x.2.2]

private lemma halfUnitSeq_isFinitelyConvergent :
    IsFinitelyConvergent halfUnitSeq halfUnitMap := by
  refine isFinitelyConvergent_iff.mpr fun x ↦ ?_
  have htend : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  rcases le_or_gt x.1 0 with hx0 | hxpos
  · refine ⟨0, fun n _ ↦ ?_⟩
    dsimp only [halfUnitSeq]
    split_ifs with h
    · ext; simp [halfUnitMap, le_antisymm hx0 x.2.1]
    · exact absurd (hx0.trans (by positivity)) h
  · obtain ⟨N, hN⟩ := (htend.eventually (Iio_mem_nhds hxpos)).exists_forall_of_atTop
    refine ⟨N, fun n hn ↦ ?_⟩
    dsimp only [halfUnitSeq]
    split_ifs with h
    · exact absurd (h.trans_lt (hN n hn.le)) (lt_irrefl _)
    · rfl

private lemma halfUnitSeq_not_isFiniteTransfiniteSeq :
    ¬ IsFiniteTransfiniteSeq halfUnitSeq halfUnitMap := by
  intro hfin
  obtain ⟨N, hN⟩ := isFiniteTransfiniteSeq_iff.mp hfin
  have hm : (2 : ℝ)⁻¹ ^ (N + 1) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hv := congrArg Subtype.val (congrFun (hN N le_rfl) ⟨(2 : ℝ)⁻¹ ^ (N + 1), hm⟩)
  dsimp [halfUnitSeq, halfUnitMap] at hv
  split_ifs at hv with h
  · have hp : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (N + 1) / 2 := by positivity
    exact hp.ne hv
  · exact h le_rfl

private lemma halfUnitSeq_iterate_eq_or (n k : ℕ) (x : Set.Icc (0 : ℝ) 1) :
    ((halfUnitSeq n)^[k] x = halfUnitMap^[k] x) ∨
      ((halfUnitSeq n)^[k] x = ⟨0, le_rfl, zero_le_one⟩ ∧
        (halfUnitMap^[k] x).1 ≤ (2 : ℝ)⁻¹ ^ (n + 1)) := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rcases ih with heq | ⟨h0, _⟩
    · rw [heq]; dsimp only [halfUnitSeq]; split_ifs with hle
      · exact Or.inr ⟨rfl, by
          have := (halfUnitMap^[k] x).2.1
          change (halfUnitMap^[k] x).1 / 2 ≤ _
          linarith⟩
      · exact Or.inl rfl
    · rw [h0]; dsimp only [halfUnitSeq]; split_ifs with hle
      · refine Or.inr ⟨rfl, ?_⟩
        have := (halfUnitMap^[k] x).2.1
        change (halfUnitMap^[k] x).1 / 2 ≤ _
        linarith
      · exact absurd (by positivity) hle

private lemma halfUnitSeq_isOrbitallyConvergent :
    IsOrbitallyConvergent halfUnitSeq halfUnitMap := by
  have htend : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have hed_bd : ∀ n : ℕ,
      orbitalEDist (halfUnitSeq n) halfUnitMap ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1)) := by
    intro n
    rw [orbitalEDist_def]
    refine iSup₂_le fun k x ↦ ?_
    rcases halfUnitSeq_iterate_eq_or n k x with heq | ⟨h0, hle⟩
    · rw [heq, edist_self]; exact bot_le
    · rw [h0, edist_dist]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ hle)
      rw [Subtype.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (halfUnitMap^[k] x).2.1]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal htend) (fun _ ↦ bot_le) hed_bd

/-- Concrete positive witness via scaling homeomorphism $[0, 1] \simeq_t [0, 2]$: non-finite
orbitally convergent systems exhibiting topological sequential, complete, and limit conjugacy. -/
theorem exists_isTopSeqConjugate_scaling_Icc :
    ∃ (seqX : ℕ → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1)
      (f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1)
      (seqY : ℕ → Set.Icc (0 : ℝ) 2 → Set.Icc (0 : ℝ) 2)
      (g : Set.Icc (0 : ℝ) 2 → Set.Icc (0 : ℝ) 2),
      IsTransfiniteSystem seqX f ∧ IsTransfiniteSystem seqY g ∧
      ¬ IsFiniteTransfiniteSeq seqX f ∧ IsOrbitallyConvergent seqX f ∧
      IsTopSeqConjugate seqX seqY ∧ IsTopCompletelyConjugate seqX f seqY g ∧
      IsTopologicallyConjugate f g := by
  let h := scalingIntervalHomeo
  let g : Set.Icc (0 : ℝ) 2 → Set.Icc (0 : ℝ) 2 := fun y ↦ h (halfUnitMap (h.symm y))
  let seqY : ℕ → Set.Icc (0 : ℝ) 2 → Set.Icc (0 : ℝ) 2 := fun n y ↦ h (halfUnitSeq n (h.symm y))
  have hg_conv : IsFinitelyConvergent seqY g := isFinitelyConvergent_iff.mpr fun y ↦
    let ⟨N, hN⟩ := isFinitelyConvergent_iff.mp halfUnitSeq_isFinitelyConvergent (h.symm y)
    ⟨N, fun n hn ↦ congrArg h (hN n hn)⟩
  have hsc : IsTopSeqConjugate halfUnitSeq seqY :=
    ⟨h, fun n x ↦ by dsimp [seqY]; rw [h.symm_apply_apply]⟩
  exact ⟨halfUnitSeq, halfUnitMap, seqY, g,
    isTransfiniteSystem_iff.mpr ⟨halfUnitMap_continuous, halfUnitSeq_isFinitelyConvergent⟩,
    isTransfiniteSystem_iff.mpr ⟨h.continuous.comp (halfUnitMap_continuous.comp h.symm.continuous),
      hg_conv⟩,
    halfUnitSeq_not_isFiniteTransfiniteSeq, halfUnitSeq_isOrbitallyConvergent, hsc,
    hsc.isTopCompletelyConjugate halfUnitSeq_isFinitelyConvergent hg_conv,
    hsc.isTopologicallyConjugate halfUnitSeq_isFinitelyConvergent hg_conv⟩

/-- Negative witness on `[0, 1]`: the identity and constant-`0` systems are neither topologically
`ω`-conjugate, topologically sequentially conjugate, nor topologically completely conjugate. -/
theorem exists_not_isTopLambdaConjugate_Icc :
    ∃ (seq₁ : ℕ → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1)
      (f₁ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1)
      (seq₂ : ℕ → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1)
      (f₂ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1),
      IsTransfiniteSystem seq₁ f₁ ∧ IsTransfiniteSystem seq₂ f₂ ∧
      ¬ IsTopLambdaConjugate seq₁ f₁ seq₂ f₂ ω ∧ ¬ IsTopSeqConjugate seq₁ seq₂ ∧
      ¬ IsTopCompletelyConjugate seq₁ f₁ seq₂ f₂ := by
  let I := Set.Icc (0 : ℝ) 1
  let z0 : I := ⟨0, le_rfl, zero_le_one⟩
  let z1 : I := ⟨1, zero_le_one, le_rfl⟩
  let seq₁ : ℕ → I → I := fun _ x ↦ x
  let f₁ : I → I := id
  let seq₂ : ℕ → I → I := fun _ _ ↦ z0
  let f₂ : I → I := fun _ ↦ z0
  have hf₁ : IsFinitelyConvergent seq₁ f₁ := isFinitelyConvergent_iff.mpr fun _ ↦ ⟨0, fun _ _ ↦ rfl⟩
  have hf₂ : IsFinitelyConvergent seq₂ f₂ := isFinitelyConvergent_iff.mpr fun _ ↦ ⟨0, fun _ _ ↦ rfl⟩
  have hnt : ¬ IsTopologicallyConjugate f₁ f₂ := by
    rintro ⟨h, hh⟩
    have hv := congrArg Subtype.val (h.injective ((hh.eq z0).trans (hh.eq z1).symm))
    norm_num [f₁, z0, z1] at hv
  have hno : ¬ IsTopLambdaConjugate seq₁ f₁ seq₂ f₂ ω :=
    fun h ↦ hnt ((isTopLambdaConjugate_omega0_iff hf₁ hf₂).mp h)
  exact ⟨seq₁, f₁, seq₂, f₂, isTransfiniteSystem_iff.mpr ⟨continuous_id, hf₁⟩,
    isTransfiniteSystem_const z0, hno,
    fun h ↦ hnt (IsTopSeqConjugate.isTopologicallyConjugate h hf₁ hf₂),
    fun ⟨_, _, hμ, _, ⟨e, he⟩⟩ ↦ hno ⟨e, he.mono (hμ ▸ omega0_le_systemDegree hf₁)⟩⟩

end Witnesses

end Dynamics
