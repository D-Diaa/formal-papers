/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.Modal.PolymodalSyntax
public import PaperLib.SetTheory.Ordinal.KetonenSolovay

import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.SuccPred
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Order.MinMax
import Mathlib.Order.WellFounded
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.SetTheory.Ordinal.Exponential

/-!
# Japaridze's Bimodal Provability Logic $\mathbf{GLB}$ and Ignatiev's Universal Frame

This module formalizes Japaridze's bimodal provability logic $\mathbf{GLB}$, its syntactic
embedding into polymodal provability logic $\mathbf{GLP}$, Beklemishev's ordinal topological
semantics, and Beklemishev's reduction from $\mathbf{GLB}$ to the Kripke-complete subsystem
$\mathbf{J}_2$ via Ignatiev's universal bimodal Kripke frame. All results are verified under
standard Lean axioms.

## Main definitions

* `PaperLib.Logic.WainerVeltmanAssemblies.glbToGLP`: syntactic embedding of bimodal formulas
  (`Fin 2`) into polymodal formulas (`ℕ`).
* `PaperLib.Logic.WainerVeltmanAssemblies.GLBBaseAxiom`,
  `PaperLib.Logic.WainerVeltmanAssemblies.DerivesGLB`: base axiom schemata and Hilbert
  derivability for Japaridze's bimodal provability logic $\mathbf{GLB}$.
* `PaperLib.Logic.WainerVeltmanAssemblies.ordinalGLBSatisfies`: Beklemishev's ordinal topological
  satisfaction for $\mathbf{GLB}$ over `Ordinal.{0}`.
* `PaperLib.Logic.WainerVeltmanAssemblies.IgnatievFrame2`,
  `PaperLib.Logic.WainerVeltmanAssemblies.ignRel0`,
  `PaperLib.Logic.WainerVeltmanAssemblies.ignRel1`,
  `PaperLib.Logic.WainerVeltmanAssemblies.ignRel`,
  `PaperLib.Logic.WainerVeltmanAssemblies.IgnatievFrame2.Satisfies`: Ignatiev's universal bimodal
  Kripke frame $\mathcal{I}_2$, its accessibility relations, and Kripke satisfaction.
* `PaperLib.Logic.WainerVeltmanAssemblies.J2BaseAxiom`,
  `PaperLib.Logic.WainerVeltmanAssemblies.DerivesJ2`,
  `PaperLib.Logic.WainerVeltmanAssemblies.IsMonoClosed`: Hilbert system for the Kripke-complete
  subsystem $\mathbf{J}_2$ and necessitated monotonicity closure.

## Main results

* `PaperLib.Logic.WainerVeltmanAssemblies.derivesGLB_imp_iff`,
  `PaperLib.Logic.WainerVeltmanAssemblies.DerivesGLB.nec`,
  `PaperLib.Logic.WainerVeltmanAssemblies.DerivesGLB.toGLP`: deduction theorem, necessitation for
  both modalities, and embedding of $\mathbf{GLB}$ into $\mathbf{GLP}$.
* `PaperLib.Logic.WainerVeltmanAssemblies.DerivesGLB.sound_ordinalFrame`,
  `PaperLib.Logic.WainerVeltmanAssemblies.not_derivesGLB_bot`,
  `PaperLib.Logic.WainerVeltmanAssemblies.not_derivesGLB_boxOne_imp_boxZero`: soundness of
  $\mathbf{GLB}$ in Beklemishev's ordinal topological frame, consistency, and non-collapse of the
  two modalities.
* `PaperLib.Logic.WainerVeltmanAssemblies.sound_J2_ignatiev`,
  `PaperLib.Logic.WainerVeltmanAssemblies.derivesGLB_iff_exists_monoClosed_derivesJ2`,
  `PaperLib.Logic.WainerVeltmanAssemblies.not_derivesJ2_mono`,
  `PaperLib.Logic.WainerVeltmanAssemblies.japaridzeBimodalGLB_ignatievUniversalFrame`: soundness of
  $\mathbf{J}_2$ on $\mathcal{I}_2$, Beklemishev's reduction of $\mathbf{GLB}$ to $\mathbf{J}_2$
  modulo necessitated monotonicity axioms, separation of monotonicity on $\mathcal{I}_2$, and the
  combined package.

## References

* L. D. Beklemishev, *Provability algebras and proof-theoretic ordinals, I*, Annals of Pure and
  Applied Logic, 2004, doi:10.1016/j.apal.2003.11.030.
* L. D. Beklemishev, J. J. Joosten, M. Vervoort, *A Finitary Treatment of the Closed Fragment of
  Japaridze's Provability Logic*, Journal of Logic and Computation, 2005,
  doi:10.1093/logcom/exi038.
* L. D. Beklemishev, *Kripke semantics for provability logic GLP*, Annals of Pure and Applied
  Logic, 2009, doi:10.1016/j.apal.2009.06.011.
* L. D. Beklemishev, D. Gabelaia, *Ordinal Completeness of Bimodal Provability Logic GLB*,
  Lecture Notes in Computer Science, 2011, doi:10.1007/978-3-642-22303-7_1.
* K. N. Ignatiev, *On strong provability predicates and the associated modal logics*, Journal of
  Symbolic Logic, 1993, doi:10.2307/2275337.
* G. Boolos, *The Logic of Provability*, Cambridge University Press, 1984,
  doi:10.1017/cbo9780511625183.
-/

public section

namespace PaperLib.Logic.WainerVeltmanAssemblies

open ModalLogic

section JaparidzeGLB
variable {P : Type*}

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | _, hi⟩; exacts [Or.inl rfl, Or.inr rfl, by omega]

private lemma polymodal_taut {I : Type*} {φ : PolymodalFormula I P}
    (h : ∀ vVar vBox, PolymodalFormula.propEval vVar vBox φ = true) :
    PolymodalFormula.IsTautology φ :=
  PolymodalFormula.isTautology_iff_forall_propEval.mpr h

private lemma polymodal_sat_taut {W : Type*} (sat : W → PolymodalFormula (Fin 2) P → Prop)
    (hbot : ∀ w, ¬ sat w .bot)
    (himp : ∀ w α β, sat w (α.imp β) ↔ (sat w α → sat w β))
    {φ : PolymodalFormula (Fin 2) P} (ht : φ.IsTautology) (w : W) : sat w φ := by
  classical
  let vV : P → Bool := fun p ↦ decide (sat w (.var p))
  let vB : Fin 2 → PolymodalFormula (Fin 2) P → Bool := fun i ψ ↦ decide (sat w (.box i ψ))
  have heq : ∀ ψ, PolymodalFormula.propEval vV vB ψ = true ↔ sat w ψ := fun ψ ↦ by
    induction ψ with
    | var _ => simp [vV]
    | bot => simp [hbot]
    | box _ _ => simp [vB]
    | imp α β i₁ i₂ => rw [PolymodalFormula.propEval_imp_eq_true_iff, i₁, i₂, himp]
  exact (heq φ).mp ((PolymodalFormula.isTautology_iff_forall_propEval.mp ht) vV vB)

/-- Embedding of bimodal formulas (`Fin 2`) into polymodal formulas (`ℕ`). -/
@[expose] def glbToGLP : PolymodalFormula (Fin 2) P → PolymodalFormula ℕ P
  | .var p => .var p | .bot => .bot
  | .imp φ ψ => (glbToGLP φ).imp (glbToGLP ψ) | .box i φ => .box i.1 (glbToGLP φ)

lemma glbToGLP_def (φ : PolymodalFormula (Fin 2) P) :
    glbToGLP φ = match φ with
      | .var p => .var p | .bot => .bot
      | .imp α β => (glbToGLP α).imp (glbToGLP β) | .box i α => .box i.1 (glbToGLP α) := by
  cases φ <;> rfl

@[simp, grind =] lemma glbToGLP_var (p : P) : glbToGLP (.var p) = .var p := rfl

@[simp, grind =] lemma glbToGLP_bot : (glbToGLP (.bot : PolymodalFormula (Fin 2) P)) = .bot := rfl

@[simp, grind =] lemma glbToGLP_imp (φ ψ : PolymodalFormula (Fin 2) P) :
    glbToGLP (φ.imp ψ) = (glbToGLP φ).imp (glbToGLP ψ) := rfl

@[simp, grind =] lemma glbToGLP_box (i : Fin 2) (φ : PolymodalFormula (Fin 2) P) :
    glbToGLP (PolymodalFormula.box i φ) = .box i.1 (glbToGLP φ) := rfl

@[simp, grind =] lemma glbToGLP_neg (φ : PolymodalFormula (Fin 2) P) :
    glbToGLP φ.neg = (glbToGLP φ).neg := rfl

private lemma isTautology_glbToGLP {φ : PolymodalFormula (Fin 2) P} (h : φ.IsTautology) :
    (glbToGLP φ).IsTautology := by
  rw [PolymodalFormula.isTautology_iff_forall_propEval] at h ⊢; intro vVar vBox
  let vBox2 : Fin 2 → PolymodalFormula (Fin 2) P → Bool := fun i ψ ↦ vBox i.1 (glbToGLP ψ)
  have hrel : ∀ α, PolymodalFormula.propEval vVar vBox (glbToGLP α) =
      PolymodalFormula.propEval vVar vBox2 α := fun α ↦ by
    induction α with | var _ | bot => rfl | imp _ _ i₁ i₂ => simp [i₁, i₂] | box _ _ _ => rfl
  rw [hrel]; exact h vVar vBox2

/-- Base axiom schemata of Japaridze's bimodal provability logic $\mathbf{GLB}$. -/
inductive GLBBaseAxiom {P : Type*} : PolymodalFormula (Fin 2) P → Prop
  | taut {φ : PolymodalFormula (Fin 2) P} (h : φ.IsTautology) : GLBBaseAxiom φ
  | axK (i : Fin 2) (φ ψ : PolymodalFormula (Fin 2) P) : GLBBaseAxiom
      ((PolymodalFormula.box i (φ.imp ψ)).imp
        ((PolymodalFormula.box i φ).imp (PolymodalFormula.box i ψ)))
  | ax4 (i : Fin 2) (φ : PolymodalFormula (Fin 2) P) :
      GLBBaseAxiom ((PolymodalFormula.box i φ).imp
        (PolymodalFormula.box i (PolymodalFormula.box i φ)))
  | axLoeb (i : Fin 2) (φ : PolymodalFormula (Fin 2) P) :
      GLBBaseAxiom ((PolymodalFormula.box i ((PolymodalFormula.box i φ).imp φ)).imp
        (PolymodalFormula.box i φ))
  | axMono (φ : PolymodalFormula (Fin 2) P) :
      GLBBaseAxiom ((PolymodalFormula.box 0 φ).imp (PolymodalFormula.box 1 φ))
  | axNegIntro (φ : PolymodalFormula (Fin 2) P) :
      GLBBaseAxiom ((PolymodalFormula.box 0 φ).neg.imp
        (PolymodalFormula.box 1 (PolymodalFormula.box 0 φ).neg))

/-- Hilbert derivability $\Gamma \vdash_{\mathbf{GLB}} \varphi$ in Japaridze's bimodal
provability logic $\mathbf{GLB}$. -/
inductive DerivesGLB {P : Type*} (Γ : Set (PolymodalFormula (Fin 2) P)) :
    PolymodalFormula (Fin 2) P → Prop
  | hyp {φ : PolymodalFormula (Fin 2) P} (h : φ ∈ Γ) : DerivesGLB Γ φ
  | base {φ : PolymodalFormula (Fin 2) P} (h : GLBBaseAxiom φ) : DerivesGLB Γ φ
  | boxZero {φ : PolymodalFormula (Fin 2) P} (h : GLBBaseAxiom φ) : DerivesGLB Γ (.box 0 φ)
  | mp {φ ψ : PolymodalFormula (Fin 2) P} :
      DerivesGLB Γ (φ.imp ψ) → DerivesGLB Γ φ → DerivesGLB Γ ψ

/-- Monotonicity of `DerivesGLB` under hypothesis inclusion. -/
theorem DerivesGLB.mono {Γ₁ Γ₂ : Set (PolymodalFormula (Fin 2) P)} (hsub : Γ₁ ⊆ Γ₂)
    {φ : PolymodalFormula (Fin 2) P} (h : DerivesGLB Γ₁ φ) : DerivesGLB Γ₂ φ := by
  induction h with
  | hyp h => exact .hyp (hsub h)
  | base h => exact .base h
  | boxZero h => exact .boxZero h
  | mp _ _ i₁ i₂ => exact .mp i₁ i₂

/-- Hypothesis cut in `DerivesGLB`. -/
theorem DerivesGLB.cut {Γ₁ Γ₂ : Set (PolymodalFormula (Fin 2) P)}
    (hΓ : ∀ ψ ∈ Γ₁, DerivesGLB Γ₂ ψ) {φ : PolymodalFormula (Fin 2) P} (h : DerivesGLB Γ₁ φ) :
    DerivesGLB Γ₂ φ := by
  induction h with
  | hyp h => exact hΓ _ h
  | base h => exact .base h
  | boxZero h => exact .boxZero h
  | mp _ _ i₁ i₂ => exact .mp i₁ i₂

/-- Classical propositional derivability embeds into `DerivesGLB`. -/
theorem DerivesGLB.of_derivesCL {Γ : Set (PolymodalFormula (Fin 2) P)}
    {φ : PolymodalFormula (Fin 2) P} (h : PolymodalFormula.DerivesCL Γ φ) : DerivesGLB Γ φ := by
  induction h with
  | hyp h => exact .hyp h
  | axK α β => exact .base (.taut (.axK α β))
  | axS α β γ => exact .base (.taut (.axS α β γ))
  | axDNE α => exact .base (.taut (.axDNE α))
  | mp _ _ i₁ i₂ => exact .mp i₁ i₂

/-- Deduction theorem for `DerivesGLB`. -/
theorem derivesGLB_imp_iff (Γ : Set (PolymodalFormula (Fin 2) P))
    (φ ψ : PolymodalFormula (Fin 2) P) : DerivesGLB Γ (φ.imp ψ) ↔ DerivesGLB (insert φ Γ) ψ := by
  refine ⟨fun h ↦ .mp (h.mono (Set.subset_insert φ Γ)) (.hyp (Set.mem_insert φ Γ)), fun h ↦ ?_⟩
  induction h with
  | hyp hm => rcases Set.mem_insert_iff.mp hm with rfl | hΓ
              exacts [.base (.taut (.id ∅ _)), .mp (.base (.taut (.axK _ φ))) (.hyp hΓ)]
  | base h => exact .mp (.base (.taut (.axK _ φ))) (.base h)
  | boxZero h => exact .mp (.base (.taut (.axK _ φ))) (.boxZero h)
  | mp _ _ i₁ i₂ => exact .mp (.mp (.base (.taut (.axS φ _ _))) i₁) i₂

/-- Implication transitivity in `DerivesGLB`. -/
theorem DerivesGLB.imp_trans {Γ : Set (PolymodalFormula (Fin 2) P)}
    {φ ψ χ : PolymodalFormula (Fin 2) P} (h₁ : DerivesGLB Γ (φ.imp ψ))
    (h₂ : DerivesGLB Γ (ψ.imp χ)) : DerivesGLB Γ (φ.imp χ) :=
  .mp (.mp (.base (.taut (polymodal_taut fun _ _ ↦ by
    simp [PolymodalFormula.propEval_imp]; grind))) h₁) h₂

/-- `[0]`-necessitation admissibility in `DerivesGLB`. -/
theorem DerivesGLB.necZero {φ : PolymodalFormula (Fin 2) P} (h : DerivesGLB ∅ φ) :
    DerivesGLB ∅ (.box 0 φ) := by
  induction h with
  | hyp hm => exact False.elim hm
  | base hax => exact .boxZero hax
  | boxZero hax => exact .mp (.base (.ax4 0 _)) (.boxZero hax)
  | mp _ _ i₁ i₂ => exact .mp (.mp (.base (.axK 0 _ _)) i₁) i₂

/-- Necessitation rule for both modalities in `DerivesGLB`. -/
theorem DerivesGLB.nec (i : Fin 2) {φ : PolymodalFormula (Fin 2) P} (h : DerivesGLB ∅ φ) :
    DerivesGLB ∅ (.box i φ) := by
  rcases fin2_cases i with rfl | rfl; exacts [h.necZero, .mp (.base (.axMono φ)) h.necZero]

private lemma glbBaseAxiom_toGLP {φ : PolymodalFormula (Fin 2) P} (h : GLBBaseAxiom φ) :
    PolymodalFormula.GLPBaseAxiom (glbToGLP φ) := by
  cases h with
  | taut ht => exact .taut (isTautology_glbToGLP ht)
  | axK i _ _ => exact .axK i.1 _ _
  | ax4 i _ => exact .ax4 i.1 _
  | axLoeb i _ => exact .axLoeb i.1 _
  | axMono _ => exact .axMono 0 _
  | axNegIntro _ => exact .axNegIntro 0 _

/-- Embedding of `DerivesGLB` into `ModalLogic.PolymodalFormula.DerivesGLP`. -/
theorem DerivesGLB.toGLP {Γ : Set (PolymodalFormula (Fin 2) P)}
    {φ : PolymodalFormula (Fin 2) P} (h : DerivesGLB Γ φ) :
    PolymodalFormula.DerivesGLP (glbToGLP '' Γ) (glbToGLP φ) := by
  induction h with
  | hyp hm => exact .hyp ⟨_, hm, rfl⟩
  | base hax => exact .base (glbBaseAxiom_toGLP hax)
  | boxZero hax => exact .boxZero (glbBaseAxiom_toGLP hax)
  | mp _ _ i₁ i₂ => exact .mp i₁ i₂

/-- Beklemishev's ordinal topological satisfaction for $\mathbf{GLB}$. -/
@[expose] def ordinalGLBSatisfies (V : P → Set Ordinal.{0}) :
    Ordinal.{0} → PolymodalFormula (Fin 2) P → Prop
  | α, .var p => α ∈ V p | _, .bot => False
  | α, .imp φ ψ => ordinalGLBSatisfies V α φ → ordinalGLBSatisfies V α ψ
  | α, .box i φ => if i = 0 then ∀ β < α, ordinalGLBSatisfies V β φ
      else α = 0 ∨ ∃ β < α, ∀ γ, β < γ → γ < α → ordinalGLBSatisfies V γ φ

lemma ordinalGLBSatisfies_def (V : P → Set Ordinal.{0}) (α : Ordinal.{0})
    (φ : PolymodalFormula (Fin 2) P) :
    ordinalGLBSatisfies V α φ = PolymodalFormula.casesOn φ (fun p ↦ α ∈ V p) False
      (fun ψ χ ↦ ordinalGLBSatisfies V α ψ → ordinalGLBSatisfies V α χ)
      (fun i ψ ↦ if i = 0 then ∀ β < α, ordinalGLBSatisfies V β ψ
        else α = 0 ∨ ∃ β < α, ∀ γ, β < γ → γ < α → ordinalGLBSatisfies V γ ψ) := by
  cases φ <;> rfl

section OrdinalSimp
variable (V : P → Set Ordinal.{0}) (α : Ordinal.{0})
@[simp, grind =] lemma ordinalGLBSatisfies_var (p : P) :
    ordinalGLBSatisfies V α (.var p) ↔ α ∈ V p := Iff.rfl

@[simp, grind =] lemma ordinalGLBSatisfies_bot :
    ordinalGLBSatisfies V α (.bot : PolymodalFormula (Fin 2) P) ↔ False := Iff.rfl

@[simp, grind =] lemma ordinalGLBSatisfies_imp (φ ψ : PolymodalFormula (Fin 2) P) :
    ordinalGLBSatisfies V α (φ.imp ψ) ↔
      (ordinalGLBSatisfies V α φ → ordinalGLBSatisfies V α ψ) := Iff.rfl

@[simp, grind =] lemma ordinalGLBSatisfies_box_zero (φ : PolymodalFormula (Fin 2) P) :
    ordinalGLBSatisfies V α (.box 0 φ) ↔ ∀ β < α, ordinalGLBSatisfies V β φ := by
  dsimp [ordinalGLBSatisfies]; simp

@[simp, grind =] lemma ordinalGLBSatisfies_box_one (φ : PolymodalFormula (Fin 2) P) :
    ordinalGLBSatisfies V α (.box 1 φ) ↔
      α = 0 ∨ ∃ β < α, ∀ γ, β < γ → γ < α → ordinalGLBSatisfies V γ φ := by
  dsimp [ordinalGLBSatisfies]; simp

@[simp, grind =] lemma ordinalGLBSatisfies_neg (φ : PolymodalFormula (Fin 2) P) :
    ordinalGLBSatisfies V α φ.neg ↔ ¬ ordinalGLBSatisfies V α φ := Iff.rfl
end OrdinalSimp

private lemma ordinalGLBSatisfies_base (V : P → Set Ordinal.{0}) {φ : PolymodalFormula (Fin 2) P}
    (h : GLBBaseAxiom φ) (α : Ordinal.{0}) : ordinalGLBSatisfies V α φ := by
  cases h with
  | taut ht =>
    exact polymodal_sat_taut (ordinalGLBSatisfies V) (fun _ h ↦ h) (fun _ _ _ ↦ Iff.rfl) ht α
  | axK i _ _ =>
    rcases fin2_cases i with rfl | rfl
    · simp only [ordinalGLBSatisfies_imp, ordinalGLBSatisfies_box_zero]
      exact fun h1 h2 β hβα ↦ h1 β hβα (h2 β hβα)
    · simp only [ordinalGLBSatisfies_imp, ordinalGLBSatisfies_box_one]
      rintro (hα | ⟨β₁, hβ₁, h1⟩) (hα' | ⟨β₂, hβ₂, h2⟩)
      · exact Or.inl hα
      · exact Or.inl hα
      · exact Or.inl hα'
      · exact Or.inr ⟨max β₁ β₂, max_lt hβ₁ hβ₂, fun γ hγ hγα ↦
          h1 γ (lt_of_le_of_lt (le_max_left _ _) hγ) hγα
            (h2 γ (lt_of_le_of_lt (le_max_right _ _) hγ) hγα)⟩
  | ax4 i _ =>
    rcases fin2_cases i with rfl | rfl
    · simp only [ordinalGLBSatisfies_imp, ordinalGLBSatisfies_box_zero]
      exact fun h1 β hβα γ hγβ ↦ h1 γ (lt_trans hγβ hβα)
    · simp only [ordinalGLBSatisfies_imp, ordinalGLBSatisfies_box_one]
      rintro (rfl | ⟨β₀, hβ₀, h1⟩); · exact Or.inl rfl
      exact Or.inr ⟨β₀, hβ₀, fun γ hβγ hγα ↦
        Or.inr ⟨β₀, hβγ, fun δ hγδ hδγ ↦ h1 δ hγδ (lt_trans hδγ hγα)⟩⟩
  | axLoeb i ψ =>
    rcases fin2_cases i with rfl | rfl
    · simp only [ordinalGLBSatisfies_imp, ordinalGLBSatisfies_box_zero]
      exact fun hstep β hβα ↦ wellFounded_lt.induction
        (C := fun δ ↦ δ < α → ordinalGLBSatisfies V δ ψ) β
        (fun δ ih hδα ↦ hstep δ hδα fun ε hεδ ↦ ih ε hεδ (lt_trans hεδ hδα)) hβα
    · simp only [ordinalGLBSatisfies_imp, ordinalGLBSatisfies_box_one]
      rintro (rfl | ⟨β₀, hβ₀, hstep⟩); · exact Or.inl rfl
      refine Or.inr ⟨β₀, hβ₀, fun γ hβγ hγα ↦ ?_⟩; by_contra hng
      let S : Set Ordinal.{0} := {δ | β₀ < δ ∧ δ < α ∧ ¬ ordinalGLBSatisfies V δ ψ}
      have hSne : S.Nonempty := ⟨γ, hβγ, hγα, hng⟩
      obtain ⟨hβδ, hδα, hnδ⟩ := wellFounded_lt.min_mem S hSne
      apply hnδ (hstep (wellFounded_lt.min S hSne) hβδ hδα (Or.inr ⟨β₀, hβδ, fun ε hβε hεδ ↦ ?_⟩))
      by_contra hnε; exact wellFounded_lt.not_lt_min S ⟨hβε, lt_trans hεδ hδα, hnε⟩ hεδ
  | axMono _ =>
    simp only [ordinalGLBSatisfies_imp, ordinalGLBSatisfies_box_zero, ordinalGLBSatisfies_box_one]
    intro h0; rcases eq_zero_or_pos α with rfl | hpos
    exacts [Or.inl rfl, Or.inr ⟨0, hpos, fun γ _ hγα ↦ h0 γ hγα⟩]
  | axNegIntro _ =>
    simp only [ordinalGLBSatisfies_imp, ordinalGLBSatisfies_neg, ordinalGLBSatisfies_box_zero,
      ordinalGLBSatisfies_box_one, not_forall]
    rintro ⟨β₀, hβ₀, hnψ⟩; exact Or.inr ⟨β₀, hβ₀, fun γ hβγ _ ↦ ⟨β₀, hβγ, hnψ⟩⟩

/-- Soundness of $\mathbf{GLB}$ in Beklemishev's ordinal topological frame. -/
theorem DerivesGLB.sound_ordinalFrame (V : P → Set Ordinal.{0})
    {φ : PolymodalFormula (Fin 2) P} (h : DerivesGLB ∅ φ) (α : Ordinal.{0}) :
    ordinalGLBSatisfies V α φ := by
  induction h generalizing α with
  | hyp hm => exact False.elim hm
  | base hax => exact ordinalGLBSatisfies_base V hax α
  | boxZero hax =>
    exact (ordinalGLBSatisfies_box_zero V α _).mpr fun β _ ↦ ordinalGLBSatisfies_base V hax β
  | mp _ _ i₁ i₂ => exact i₁ α (i₂ α)

/-- Consistency of $\mathbf{GLB}$: $\not\vdash_{\mathbf{GLB}} \bot$. -/
theorem not_derivesGLB_bot : ¬ DerivesGLB (∅ : Set (PolymodalFormula (Fin 2) P)) .bot :=
  fun h ↦ h.sound_ordinalFrame (fun _ ↦ ∅) 0

/-- Non-collapse of modalities in $\mathbf{GLB}$: $\not\vdash_{\mathbf{GLB}} [1]p \to [0]p$. -/
theorem not_derivesGLB_boxOne_imp_boxZero (p : P) :
    ¬ DerivesGLB ∅ ((PolymodalFormula.box 1 (.var p)).imp (.box 0 (.var p))) := by
  intro h; have hval := h.sound_ordinalFrame (fun _ ↦ ∅) 1
  rw [ordinalGLBSatisfies_imp, ordinalGLBSatisfies_box_one, ordinalGLBSatisfies_box_zero] at hval
  have h1 : (1 : Ordinal.{0}) = 0 ∨
      ∃ β < (1 : Ordinal.{0}), ∀ γ, β < γ → γ < (1 : Ordinal.{0}) → γ ∈ (∅ : Set Ordinal.{0}) :=
    Or.inr ⟨0, zero_lt_one, fun γ h0γ hγ1 ↦ by
      rw [← zero_add (1 : Ordinal.{0}), Order.lt_add_one_iff] at hγ1
      exact absurd (lt_of_lt_of_le h0γ hγ1) (lt_irrefl 0)⟩
  exact hval h1 0 zero_lt_one

/-- Ignatiev's universal bimodal Kripke frame $\mathcal{I}_2$ over $\mathbf{Ord}^2$. -/
@[ext]
structure IgnatievFrame2 : Type 1 where
  /-- First ordinal coordinate of a world in $\mathcal{I}_2$. -/
  fst : Ordinal.{0}
  /-- Second ordinal coordinate of a world in $\mathcal{I}_2$. -/
  snd : Ordinal.{0}
  /-- Cantor normal form exponent bound: `fst = 0` or `snd ≤ Ordinal.shortCNFExp fst`. -/
  bound : fst = 0 ∨ snd ≤ Ordinal.shortCNFExp fst

/-- Primary accessibility relation $R_0$ on Ignatiev's bimodal frame. -/
@[expose] def ignRel0 (w u : IgnatievFrame2) : Prop := u.fst < w.fst

lemma ignRel0_def (w u : IgnatievFrame2) : ignRel0 w u = (u.fst < w.fst) := rfl

/-- Secondary accessibility relation $R_1$ on Ignatiev's bimodal frame. -/
@[expose] def ignRel1 (w u : IgnatievFrame2) : Prop := u.fst = w.fst ∧ u.snd < w.snd

lemma ignRel1_def (w u : IgnatievFrame2) : ignRel1 w u = (u.fst = w.fst ∧ u.snd < w.snd) := rfl

/-- Indexed accessibility relation on Ignatiev's bimodal frame. -/
@[expose] def ignRel (i : Fin 2) (w u : IgnatievFrame2) : Prop :=
  if i = 0 then ignRel0 w u else ignRel1 w u

lemma ignRel_def (i : Fin 2) (w u : IgnatievFrame2) :
    ignRel i w u = (if i = 0 then ignRel0 w u else ignRel1 w u) := rfl

@[simp, grind =] lemma ignRel_zero (w u : IgnatievFrame2) : ignRel 0 w u ↔ ignRel0 w u := by
  simp [ignRel_def]

@[simp, grind =] lemma ignRel_one (w u : IgnatievFrame2) : ignRel 1 w u ↔ ignRel1 w u := by
  simp [ignRel_def]

/-- Kripke satisfaction on Ignatiev's bimodal frame $\mathcal{I}_2$. -/
@[expose] def IgnatievFrame2.Satisfies (V : P → Set IgnatievFrame2) :
    IgnatievFrame2 → PolymodalFormula (Fin 2) P → Prop
  | w, .var p => w ∈ V p | _, .bot => False
  | w, .imp φ ψ => IgnatievFrame2.Satisfies V w φ → IgnatievFrame2.Satisfies V w ψ
  | w, .box i φ => ∀ u : IgnatievFrame2, ignRel i w u → IgnatievFrame2.Satisfies V u φ

lemma IgnatievFrame2.satisfies_def (V : P → Set IgnatievFrame2) (w : IgnatievFrame2)
    (φ : PolymodalFormula (Fin 2) P) :
    IgnatievFrame2.Satisfies V w φ = PolymodalFormula.casesOn φ (fun p ↦ w ∈ V p) False
      (fun ψ χ ↦ IgnatievFrame2.Satisfies V w ψ → IgnatievFrame2.Satisfies V w χ)
      (fun i ψ ↦ ∀ u, ignRel i w u → IgnatievFrame2.Satisfies V u ψ) := by
  cases φ <;> rfl

section IgnatievSimp
variable (V : P → Set IgnatievFrame2) (w : IgnatievFrame2)
@[simp, grind =] lemma IgnatievFrame2.satisfies_var (p : P) :
    IgnatievFrame2.Satisfies V w (.var p) ↔ w ∈ V p := Iff.rfl

@[simp, grind =] lemma IgnatievFrame2.satisfies_bot :
    IgnatievFrame2.Satisfies V w (.bot : PolymodalFormula (Fin 2) P) ↔ False := Iff.rfl

@[simp, grind =] lemma IgnatievFrame2.satisfies_imp (φ ψ : PolymodalFormula (Fin 2) P) :
    IgnatievFrame2.Satisfies V w (φ.imp ψ) ↔
      (IgnatievFrame2.Satisfies V w φ → IgnatievFrame2.Satisfies V w ψ) := Iff.rfl

@[simp, grind =] lemma IgnatievFrame2.satisfies_box (i : Fin 2) (φ : PolymodalFormula (Fin 2) P) :
    IgnatievFrame2.Satisfies V w (.box i φ) ↔
      ∀ u, ignRel i w u → IgnatievFrame2.Satisfies V u φ := Iff.rfl

@[simp, grind =] lemma IgnatievFrame2.satisfies_neg (φ : PolymodalFormula (Fin 2) P) :
    IgnatievFrame2.Satisfies V w φ.neg ↔ ¬ IgnatievFrame2.Satisfies V w φ := Iff.rfl
end IgnatievSimp

private lemma ignRel_trans (i : Fin 2) {w u v : IgnatievFrame2}
    (h₁ : ignRel i w u) (h₂ : ignRel i u v) : ignRel i w v := by
  rcases fin2_cases i with rfl | rfl
  exacts [lt_trans h₂ h₁, ⟨h₂.1.trans h₁.1, lt_trans h₂.2 h₁.2⟩]

private lemma ignRel_wf (i : Fin 2) : WellFounded (fun u w ↦ ignRel i w u) := by
  rcases fin2_cases i with rfl | rfl
  exacts [Subrelation.wf (fun h ↦ h) (InvImage.wf IgnatievFrame2.fst wellFounded_lt),
    Subrelation.wf (fun h ↦ h.2) (InvImage.wf IgnatievFrame2.snd wellFounded_lt)]

/-- Base axiom schemata of the bimodal Kripke logic $\mathbf{J}_2$ (Ignatiev's frame logic). -/
inductive J2BaseAxiom {P : Type*} : PolymodalFormula (Fin 2) P → Prop
  | taut {φ : PolymodalFormula (Fin 2) P} (h : φ.IsTautology) : J2BaseAxiom φ
  | axK (i : Fin 2) (φ ψ : PolymodalFormula (Fin 2) P) : J2BaseAxiom
      ((PolymodalFormula.box i (φ.imp ψ)).imp
        ((PolymodalFormula.box i φ).imp (PolymodalFormula.box i ψ)))
  | ax4 (i : Fin 2) (φ : PolymodalFormula (Fin 2) P) :
      J2BaseAxiom ((PolymodalFormula.box i φ).imp
        (PolymodalFormula.box i (PolymodalFormula.box i φ)))
  | axLoeb (i : Fin 2) (φ : PolymodalFormula (Fin 2) P) :
      J2BaseAxiom ((PolymodalFormula.box i ((PolymodalFormula.box i φ).imp φ)).imp
        (PolymodalFormula.box i φ))
  | ax010 (φ : PolymodalFormula (Fin 2) P) :
      J2BaseAxiom ((PolymodalFormula.box 0 φ).imp
        (PolymodalFormula.box 1 (PolymodalFormula.box 0 φ)))
  | ax001 (φ : PolymodalFormula (Fin 2) P) :
      J2BaseAxiom ((PolymodalFormula.box 0 φ).imp
        (PolymodalFormula.box 0 (PolymodalFormula.box 1 φ)))
  | axNegIntro (φ : PolymodalFormula (Fin 2) P) :
      J2BaseAxiom ((PolymodalFormula.box 0 φ).neg.imp
        (PolymodalFormula.box 1 (PolymodalFormula.box 0 φ).neg))

/-- Hilbert derivability $\Gamma \vdash_{\mathbf{J}_2} \varphi$, closed under `[0]` and `[1]`
necessitation of base axioms and modus ponens. -/
inductive DerivesJ2 {P : Type*} (Γ : Set (PolymodalFormula (Fin 2) P)) :
    PolymodalFormula (Fin 2) P → Prop
  | hyp {φ : PolymodalFormula (Fin 2) P} (h : φ ∈ Γ) : DerivesJ2 Γ φ
  | base {φ : PolymodalFormula (Fin 2) P} (h : J2BaseAxiom φ) : DerivesJ2 Γ φ
  | box (i : Fin 2) {φ : PolymodalFormula (Fin 2) P} (h : J2BaseAxiom φ) : DerivesJ2 Γ (.box i φ)
  | mp {φ ψ : PolymodalFormula (Fin 2) P} :
      DerivesJ2 Γ (φ.imp ψ) → DerivesJ2 Γ φ → DerivesJ2 Γ ψ

/-- Monotonicity of `DerivesJ2` under hypothesis inclusion. -/
theorem DerivesJ2.mono {Γ₁ Γ₂ : Set (PolymodalFormula (Fin 2) P)} (hsub : Γ₁ ⊆ Γ₂)
    {φ : PolymodalFormula (Fin 2) P} (h : DerivesJ2 Γ₁ φ) : DerivesJ2 Γ₂ φ := by
  induction h with
  | hyp h => exact .hyp (hsub h)
  | base h => exact .base h
  | box i h => exact .box i h
  | mp _ _ i₁ i₂ => exact .mp i₁ i₂

/-- Deduction theorem for `DerivesJ2`. -/
theorem derivesJ2_imp_iff (Γ : Set (PolymodalFormula (Fin 2) P))
    (φ ψ : PolymodalFormula (Fin 2) P) : DerivesJ2 Γ (φ.imp ψ) ↔ DerivesJ2 (insert φ Γ) ψ := by
  refine ⟨fun h ↦ .mp (h.mono (Set.subset_insert φ Γ)) (.hyp (Set.mem_insert φ Γ)), fun h ↦ ?_⟩
  induction h with
  | hyp hm => rcases Set.mem_insert_iff.mp hm with rfl | hΓ
              exacts [.base (.taut (.id ∅ _)), .mp (.base (.taut (.axK _ φ))) (.hyp hΓ)]
  | base h => exact .mp (.base (.taut (.axK _ φ))) (.base h)
  | box i h => exact .mp (.base (.taut (.axK _ φ))) (.box i h)
  | mp _ _ i₁ i₂ => exact .mp (.mp (.base (.taut (.axS φ _ _))) i₁) i₂

/-- Full `[0]`- and `[1]`-necessitation for `DerivesJ2`. -/
theorem DerivesJ2.nec (i : Fin 2) {φ : PolymodalFormula (Fin 2) P} (h : DerivesJ2 ∅ φ) :
    DerivesJ2 ∅ (.box i φ) := by
  induction h with
  | hyp hm => exact False.elim hm
  | base hax => exact .box i hax
  | box j hax =>
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact .mp (.base (.ax4 0 _)) (.box 0 hax)
    | ⟨0, _⟩, ⟨1, _⟩ => exact .mp (.base (.ax001 _)) (.box 0 hax)
    | ⟨1, _⟩, ⟨0, _⟩ => exact .mp (.base (.ax010 _)) (.box 0 hax)
    | ⟨1, _⟩, ⟨1, _⟩ => exact .mp (.base (.ax4 1 _)) (.box 1 hax)
  | mp _ _ i₁ i₂ => exact .mp (.mp (.base (.axK i _ _)) i₁) i₂

private lemma ignatiev_sound_base {φ : PolymodalFormula (Fin 2) P} (h : J2BaseAxiom φ)
    (V : P → Set IgnatievFrame2) (w : IgnatievFrame2) : IgnatievFrame2.Satisfies V w φ := by
  cases h with
  | taut ht =>
    exact polymodal_sat_taut (IgnatievFrame2.Satisfies V) (fun _ h ↦ h) (fun _ _ _ ↦ Iff.rfl) ht w
  | axK _ _ _ => exact fun h1 h2 u hwu ↦ h1 u hwu (h2 u hwu)
  | ax4 i _ => exact fun h1 u hwu v huv ↦ h1 v (ignRel_trans i hwu huv)
  | axLoeb i ψ =>
    intro hstep u hwu
    exact (ignRel_wf i).induction (C := fun x ↦ ignRel i w x → IgnatievFrame2.Satisfies V x ψ) u
      (fun x ih hwx ↦ hstep x hwx fun z hxz ↦ ih z hxz (ignRel_trans i hwx hxz)) hwu
  | ax010 _ =>
    intro h0 u hwu v huv; rw [ignRel_one] at hwu; rw [ignRel_zero] at huv
    exact h0 v (lt_of_lt_of_eq huv hwu.1)
  | ax001 _ =>
    intro h0 u hwu v huv; rw [ignRel_zero] at hwu; rw [ignRel_one] at huv
    exact h0 v (lt_of_eq_of_lt huv.1 hwu)
  | axNegIntro _ =>
    simp only [IgnatievFrame2.satisfies_imp, IgnatievFrame2.satisfies_neg,
      IgnatievFrame2.satisfies_box, ignRel_zero, ignRel_one, not_forall]
    rintro ⟨u, hu, hn⟩ v hv; exact ⟨u, lt_of_lt_of_eq hu hv.1.symm, hn⟩

/-- Soundness of $\mathbf{J}_2$ on Ignatiev's universal bimodal Kripke frame $\mathcal{I}_2$. -/
theorem sound_J2_ignatiev {φ : PolymodalFormula (Fin 2) P} (h : DerivesJ2 ∅ φ)
    (V : P → Set IgnatievFrame2) (w : IgnatievFrame2) : IgnatievFrame2.Satisfies V w φ := by
  induction h generalizing w with
  | hyp hm => exact False.elim hm
  | base hax => exact ignatiev_sound_base hax V w
  | box _ hax => exact fun u _ ↦ ignatiev_sound_base hax V u
  | mp _ _ i₁ i₂ => exact i₁ w (i₂ w)

/-- Closure of monotonicity axioms `[0]χ → [1]χ` under `[0]` and `[1]` necessitation. -/
inductive IsMonoClosed {P : Type*} : PolymodalFormula (Fin 2) P → Prop
  | mono (χ : PolymodalFormula (Fin 2) P) :
      IsMonoClosed ((PolymodalFormula.box 0 χ).imp (PolymodalFormula.box 1 χ))
  | box (i : Fin 2) {ψ : PolymodalFormula (Fin 2) P} (h : IsMonoClosed ψ) :
      IsMonoClosed (PolymodalFormula.box i ψ)

private lemma isMonoClosed_derivesGLB {ψ : PolymodalFormula (Fin 2) P} (h : IsMonoClosed ψ) :
    DerivesGLB (∅ : Set (PolymodalFormula (Fin 2) P)) ψ := by
  induction h with | mono χ => exact .base (.axMono χ) | box i _ ih => exact ih.nec i

private lemma j2Base_toGLB {φ : PolymodalFormula (Fin 2) P} (h : J2BaseAxiom φ) :
    DerivesGLB (∅ : Set (PolymodalFormula (Fin 2) P)) φ := by
  cases h with
  | taut ht => exact .base (.taut ht)
  | axK i φ ψ => exact .base (.axK i φ ψ)
  | ax4 i φ => exact .base (.ax4 i φ)
  | axLoeb i φ => exact .base (.axLoeb i φ)
  | axNegIntro φ => exact .base (.axNegIntro φ)
  | ax010 φ => exact DerivesGLB.imp_trans (.base (.ax4 0 φ)) (.base (.axMono (.box 0 φ)))
  | ax001 φ =>
    exact DerivesGLB.imp_trans (.base (.ax4 0 φ)) (.mp (.base (.axK 0 _ _)) (.boxZero (.axMono φ)))

private lemma derivesJ2_toGLB {Γ : Set (PolymodalFormula (Fin 2) P)}
    {φ : PolymodalFormula (Fin 2) P} (h : DerivesJ2 Γ φ) : DerivesGLB Γ φ := by
  induction h with
  | hyp hm => exact .hyp hm
  | base hax => exact (j2Base_toGLB hax).mono (Set.empty_subset _)
  | box i hax => exact ((j2Base_toGLB hax).nec i).mono (Set.empty_subset _)
  | mp _ _ i₁ i₂ => exact .mp i₁ i₂

private lemma glbBase_to_j2_or_mono {φ : PolymodalFormula (Fin 2) P} (h : GLBBaseAxiom φ) :
    J2BaseAxiom φ ∨ ∃ χ, φ = (PolymodalFormula.box 0 χ).imp (.box 1 χ) := by
  cases h with
  | taut ht => exact Or.inl (.taut ht)
  | axK i a b => exact Or.inl (.axK i a b)
  | ax4 i a => exact Or.inl (.ax4 i a)
  | axLoeb i a => exact Or.inl (.axLoeb i a)
  | axNegIntro a => exact Or.inl (.axNegIntro a)
  | axMono χ => exact Or.inr ⟨χ, rfl⟩

/-- Beklemishev's reduction theorem from $\mathbf{GLB}$ to $\mathbf{J}_2$ modulo `IsMonoClosed`
hypotheses. -/
theorem derivesGLB_iff_exists_monoClosed_derivesJ2 (φ : PolymodalFormula (Fin 2) P) :
    DerivesGLB ∅ φ ↔ ∃ Δ : Finset (PolymodalFormula (Fin 2) P),
      (∀ ψ ∈ Δ, IsMonoClosed ψ) ∧ DerivesJ2 (↑Δ) φ := by
  classical
  refine ⟨fun h ↦ ?_,
    fun ⟨Δ, hΔ, hd⟩ ↦ (derivesJ2_toGLB hd).cut fun ψ hψ ↦ isMonoClosed_derivesGLB (hΔ ψ hψ)⟩
  induction h with
  | hyp hm => exact False.elim hm
  | base hax =>
    rcases glbBase_to_j2_or_mono hax with h2 | ⟨χ, rfl⟩
    · exact ⟨∅, fun _ h ↦ by simp at h, .base h2⟩
    · exact ⟨{((PolymodalFormula.box 0 χ).imp (.box 1 χ))},
        fun ψ hψ ↦ by simp only [Finset.mem_singleton] at hψ; subst hψ; exact .mono χ,
        .hyp (by simp)⟩
  | boxZero hax =>
    rcases glbBase_to_j2_or_mono hax with h2 | ⟨χ, rfl⟩
    · exact ⟨∅, fun _ h ↦ by simp at h, .box 0 h2⟩
    · exact ⟨{.box 0 ((PolymodalFormula.box 0 χ).imp (.box 1 χ))},
        fun ψ hψ ↦ by simp only [Finset.mem_singleton] at hψ; subst hψ; exact .box 0 (.mono χ),
        .hyp (by simp)⟩
  | mp _ _ i₁ i₂ =>
    obtain ⟨Δ₁, h₁, d₁⟩ := i₁; obtain ⟨Δ₂, h₂, d₂⟩ := i₂
    refine ⟨Δ₁ ∪ Δ₂, fun ψ hψ ↦ ?_,
      .mp (d₁.mono (by simp only [Finset.coe_union]; exact Set.subset_union_left))
        (d₂.mono (by simp only [Finset.coe_union]; exact Set.subset_union_right))⟩
    rcases Finset.mem_union.mp hψ with hψ₁ | hψ₂; exacts [h₁ ψ hψ₁, h₂ ψ hψ₂]

/-- Separation of monotonicity on Ignatiev's frame: $\not\vdash_{\mathbf{J}_2} [0]p \to [1]p$,
witnessed at $(\omega, 1) \in \mathcal{I}_2$. -/
theorem not_derivesJ2_mono (p : P) :
    ¬ DerivesJ2 ∅ ((PolymodalFormula.box 0 (.var p)).imp (.box 1 (.var p))) := by
  intro h
  let w₀ : IgnatievFrame2 := ⟨Ordinal.omega0, 1, Or.inr (by
    rw [← Ordinal.opow_one Ordinal.omega0, (Ordinal.shortCNF_omega0_opow 1).2])⟩
  let u₀ : IgnatievFrame2 := ⟨Ordinal.omega0, 0, Or.inr _root_.zero_le⟩
  let V : P → Set IgnatievFrame2 := fun _ ↦ {u | u.fst < Ordinal.omega0}
  have hsat := sound_J2_ignatiev h V w₀
  rw [IgnatievFrame2.satisfies_imp, IgnatievFrame2.satisfies_box, IgnatievFrame2.satisfies_box]
    at hsat
  exact lt_irrefl Ordinal.omega0
    (hsat (fun u hu ↦ hu) u₀ ((ignRel_one w₀ u₀).mpr ⟨rfl, zero_lt_one⟩))

/-- **Japaridze's Bimodal Provability Logic $\mathbf{GLB}$ and Ignatiev's Universal Frame**. -/
theorem japaridzeBimodalGLB_ignatievUniversalFrame {P : Type*} :
    (∀ φ : PolymodalFormula (Fin 2) P, DerivesGLB ∅ φ →
      PolymodalFormula.DerivesGLP ∅ (glbToGLP φ)) ∧
    (∀ (V : P → Set Ordinal.{0}) (α : Ordinal.{0}) (φ : PolymodalFormula (Fin 2) P),
      DerivesGLB ∅ φ → ordinalGLBSatisfies V α φ) ∧
    ¬ DerivesGLB (∅ : Set (PolymodalFormula (Fin 2) P)) .bot ∧
    (∀ p : P, ¬ DerivesGLB ∅ ((PolymodalFormula.box 1 (.var p)).imp (.box 0 (.var p)))) ∧
    (∀ (V : P → Set IgnatievFrame2) (w : IgnatievFrame2) (φ : PolymodalFormula (Fin 2) P),
      DerivesJ2 ∅ φ → IgnatievFrame2.Satisfies V w φ) ∧
    (∀ φ : PolymodalFormula (Fin 2) P, DerivesGLB ∅ φ ↔
      ∃ Δ : Finset (PolymodalFormula (Fin 2) P),
        (∀ ψ ∈ Δ, IsMonoClosed ψ) ∧ DerivesJ2 (↑Δ) φ) ∧
    (∀ p : P, ¬ DerivesJ2 ∅ ((PolymodalFormula.box 0 (.var p)).imp (.box 1 (.var p)))) :=
  ⟨fun _ h ↦ by simpa using h.toGLP, fun V α _ h ↦ h.sound_ordinalFrame V α,
   not_derivesGLB_bot, not_derivesGLB_boxOne_imp_boxZero,
   fun V w _ h ↦ sound_J2_ignatiev h V w, derivesGLB_iff_exists_monoClosed_derivesJ2,
   not_derivesJ2_mono⟩

end JaparidzeGLB

end PaperLib.Logic.WainerVeltmanAssemblies
