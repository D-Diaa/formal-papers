module

public import Mathlib.Data.Finset.Defs

import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Order.SetNotation
import Mathlib.Order.Zorn

/-!
# Non-Deterministic Matrices, Restricted Nmatrices, and Swap Structures

This module develops abstract consequence relations, non-deterministic matrices (Nmatrices),
restricted Nmatrices (RNmatrices), swap-structure Nmatrices over `Bool × (I → Bool)`, and
classical-base Hilbert calculi with strong completeness via Lindenbaum–Łoś $A$-saturation over
universe-polymorphic variable types `α`, modal index types `I`, and value carriers `V` under
standard Lean axioms.

## Main definitions

- `PaperLib.Logic.NonDeterministic.IsTarskian`, `PaperLib.Logic.NonDeterministic.IsFinitary`,
  `PaperLib.Logic.NonDeterministic.IsStructural`, `PaperLib.Logic.NonDeterministic.IsClosedTheory`,
  `PaperLib.Logic.NonDeterministic.IsSaturated`: abstract Tarskian consequence predicates and
  $A$-saturated theories.
- `PaperLib.Logic.NonDeterministic.SatisfiesSet`,
  `PaperLib.Logic.NonDeterministic.SemConsequence`,
  `PaperLib.Logic.NonDeterministic.IsValClosedUnder`: valuation-family semantic consequence.
- `PaperLib.Logic.NonDeterministic.MultiModalFormula`, `and`, `or`, `iff`, `subst`,
  `IsSubstEndo`, `substEquiv`: multimodal propositional syntax and substitution endomorphisms.
- `PaperLib.Logic.NonDeterministic.IsNMatrixVal`, `swapDesignated`, `swapNeg`, `swapImp`,
  `swapMod`, `swapValOfFst`: Nmatrix valuations and swap-structure multioperations over
  `Bool × (I → Bool)`.
- `PaperLib.Logic.NonDeterministic.HilbertDeriv`, `swapRNVals`, `IsHilbertSeq`: classical-base
  multimodal Hilbert calculi and canonical swap RNmatrices.

## Main results

- `PaperLib.Logic.NonDeterministic.IsSaturated.isClosedTheory`,
  `PaperLib.Logic.NonDeterministic.exists_isSaturated_superset`: Lindenbaum–Łoś saturation theorem.
- `PaperLib.Logic.NonDeterministic.isTarskian_semConsequence`,
  `PaperLib.Logic.NonDeterministic.isStructural_semConsequence`: Tarskianity and structurality of
  valuation semantics.
- `PaperLib.Logic.NonDeterministic.isNMatrixVal_swap_iff`,
  `PaperLib.Logic.NonDeterministic.swapVal_eq_swapValOfFst`: characterization of swap Nmatrix
  valuations.
- `PaperLib.Logic.NonDeterministic.hilbertDeriv_iff_semConsequence_swapRN`,
  `PaperLib.Logic.NonDeterministic.hilbertDeriv_empty_iff_semConsequence_swap`: strong soundness
  and completeness of local multimodal Hilbert calculi over swap RNmatrices.

## References

* A. Avron and I. Lev, *Non-deterministic Multiple-valued Structures*, Journal of Logic and
  Computation 15 (2005), 241–261, doi:10.1093/logcom/exi001.
* M. E. Coniglio, A. Figallo-Orellano, and A. C. Golzio, *Non-deterministic algebraization of
  logics by swap structures*, Logic Journal of the IGPL 28 (2020), 1021–1059,
  doi:10.1093/jigpal/jzy072.
* M. E. Coniglio, L. Fariñas del Cerro, and N. M. Peron, *Modal logic with non-deterministic
  semantics: Part I—Propositional case*, Logic Journal of the IGPL 28 (2020), 281–315,
  doi:10.1093/jigpal/jzz027.
-/

public section

namespace PaperLib.Logic.NonDeterministic

universe u v w

/-! ### Abstract consequence relations and Lindenbaum–Łoś saturation -/

section AbstractConsequence
variable {F : Type u}

/-- A consequence relation `C` is **Tarskian** if it satisfies reflexivity, monotonicity, and cut.
-/
def IsTarskian (C : Set F → F → Prop) : Prop :=
  (∀ (Γ : Set F) (A : F), A ∈ Γ → C Γ A) ∧
    (∀ (Γ Δ : Set F) (A : F), Γ ⊆ Δ → C Γ A → C Δ A) ∧
    (∀ (Γ Δ : Set F) (A : F), (∀ B ∈ Δ, C Γ B) → C Δ A → C Γ A)

/-- Definitional expansion of `IsTarskian`. -/
lemma isTarskian_def (C : Set F → F → Prop) :
    IsTarskian C = ((∀ (Γ : Set F) (A : F), A ∈ Γ → C Γ A) ∧
      (∀ (Γ Δ : Set F) (A : F), Γ ⊆ Δ → C Γ A → C Δ A) ∧
      (∀ (Γ Δ : Set F) (A : F), (∀ B ∈ Δ, C Γ B) → C Δ A → C Γ A)) := by rfl

/-- Characterization of `IsTarskian`. -/
@[grind =] theorem isTarskian_iff {C : Set F → F → Prop} :
    IsTarskian C ↔ (∀ (Γ : Set F) (A : F), A ∈ Γ → C Γ A) ∧
      (∀ (Γ Δ : Set F) (A : F), Γ ⊆ Δ → C Γ A → C Δ A) ∧
      (∀ (Γ Δ : Set F) (A : F), (∀ B ∈ Δ, C Γ B) → C Δ A → C Γ A) := Iff.rfl

/-- Reflexivity projection for a Tarskian consequence relation: `A ∈ Γ → C Γ A`. -/
theorem IsTarskian.refl {C : Set F → F → Prop} (hC : IsTarskian C) {Γ : Set F} {A : F}
    (hA : A ∈ Γ) : C Γ A := hC.1 Γ A hA

/-- Monotonicity projection for a Tarskian consequence relation: `Γ ⊆ Δ → C Γ A → C Δ A`. -/
theorem IsTarskian.mono {C : Set F → F → Prop} (hC : IsTarskian C) {Γ Δ : Set F} {A : F}
    (hsub : Γ ⊆ Δ) (h : C Γ A) : C Δ A := hC.2.1 Γ Δ A hsub h

/-- Cut (transitivity) projection for a Tarskian consequence relation. -/
theorem IsTarskian.cut {C : Set F → F → Prop} (hC : IsTarskian C) {Γ Δ : Set F} {A : F}
    (hΔ : ∀ B ∈ Δ, C Γ B) (hA : C Δ A) : C Γ A := hC.2.2 Γ Δ A hΔ hA

/-- Single-formula cut for a Tarskian consequence relation. -/
theorem IsTarskian.cut_insert {C : Set F → F → Prop} (hC : IsTarskian C) {Γ : Set F} {B A : F}
    (hB : C Γ B) (hA : C (insert B Γ) A) : C Γ A := by
  refine hC.cut (fun X hX ↦ ?_) hA
  rcases Set.mem_insert_iff.mp hX with rfl | hXΓ
  · exact hB
  · exact hC.refl hXΓ

/-- A consequence relation `C` is **finitary** if every consequence is witnessed by a `Finset`. -/
def IsFinitary (C : Set F → F → Prop) : Prop :=
  ∀ Γ A, C Γ A → ∃ Δ : Finset F, (Δ : Set F) ⊆ Γ ∧ C (Δ : Set F) A

/-- Definitional expansion of `IsFinitary`. -/
lemma isFinitary_def (C : Set F → F → Prop) :
    IsFinitary C = (∀ Γ A, C Γ A → ∃ Δ : Finset F, (Δ : Set F) ⊆ Γ ∧ C (Δ : Set F) A) := by rfl

/-- Characterization of `IsFinitary`. -/
@[grind =] theorem isFinitary_iff {C : Set F → F → Prop} :
    IsFinitary C ↔ ∀ Γ A, C Γ A → ∃ Δ : Finset F, (Δ : Set F) ⊆ Γ ∧ C (Δ : Set F) A := Iff.rfl

/-- A consequence relation `C` is **structural** with respect to `Subs : Set (F → F)`. -/
def IsStructural (Subs : Set (F → F)) (C : Set F → F → Prop) : Prop :=
  ∀ ρ ∈ Subs, ∀ Γ A, C Γ A → C (ρ '' Γ) (ρ A)

/-- Definitional expansion of `IsStructural`. -/
lemma isStructural_def (Subs : Set (F → F)) (C : Set F → F → Prop) :
    IsStructural Subs C = (∀ ρ ∈ Subs, ∀ Γ A, C Γ A → C (ρ '' Γ) (ρ A)) := by rfl

/-- Characterization of `IsStructural`. -/
@[grind =] theorem isStructural_iff {Subs : Set (F → F)} {C : Set F → F → Prop} :
    IsStructural Subs C ↔ ∀ ρ ∈ Subs, ∀ Γ A, C Γ A → C (ρ '' Γ) (ρ A) := Iff.rfl

/-- A set `Δ : Set F` is a **closed theory** under `C` if `C Δ B ↔ B ∈ Δ` for every `B`. -/
def IsClosedTheory (C : Set F → F → Prop) (Δ : Set F) : Prop := ∀ B, C Δ B ↔ B ∈ Δ

/-- Definitional expansion of `IsClosedTheory`. -/
lemma isClosedTheory_def (C : Set F → F → Prop) (Δ : Set F) :
    IsClosedTheory C Δ = (∀ B, C Δ B ↔ B ∈ Δ) := by rfl

/-- Characterization of `IsClosedTheory`. -/
@[grind =] theorem isClosedTheory_iff {C : Set F → F → Prop} {Δ : Set F} :
    IsClosedTheory C Δ ↔ ∀ B, C Δ B ↔ B ∈ Δ := Iff.rfl

/-- A set `Δ : Set F` is **$A$-saturated** under `C` if `¬ C Δ A` and adjoining any `B ∉ Δ`
yields `C (insert B Δ) A`. -/
def IsSaturated (C : Set F → F → Prop) (A : F) (Δ : Set F) : Prop :=
  ¬ C Δ A ∧ ∀ B, B ∉ Δ → C (insert B Δ) A

/-- Definitional expansion of `IsSaturated`. -/
lemma isSaturated_def (C : Set F → F → Prop) (A : F) (Δ : Set F) :
    IsSaturated C A Δ = (¬ C Δ A ∧ ∀ B, B ∉ Δ → C (insert B Δ) A) := by rfl

/-- Characterization of `IsSaturated`. -/
@[grind =] theorem isSaturated_iff {C : Set F → F → Prop} {A : F} {Δ : Set F} :
    IsSaturated C A Δ ↔ ¬ C Δ A ∧ ∀ B, B ∉ Δ → C (insert B Δ) A := Iff.rfl

/-- Every $A$-saturated set under a Tarskian consequence relation is a closed theory. -/
theorem IsSaturated.isClosedTheory {C : Set F → F → Prop} {A : F} {Δ : Set F}
    (hC : IsTarskian C) (hΔ : IsSaturated C A Δ) : IsClosedTheory C Δ := by
  intro B
  refine ⟨fun hCB ↦ ?_, hC.refl⟩
  by_contra hB
  exact hΔ.1 (hC.cut_insert hCB (hΔ.2 B hB))

private lemma finset_subset_sUnion_chain {c : Set (Set F)}
    (hc : IsChain (· ⊆ ·) c) (hcne : c.Nonempty) (Δ : Finset F)
    (hΔ : (Δ : Set F) ⊆ ⋃₀ c) : ∃ Θ ∈ c, (Δ : Set F) ⊆ Θ := by
  classical
  induction Δ using Finset.induction with
  | empty => obtain ⟨Θ, hΘ⟩ := hcne; exact ⟨Θ, hΘ, by simp⟩
  | @insert x Δ _ ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hΔ
    obtain ⟨Θ₁, hΘ₁, hΔΘ₁⟩ := ih hΔ.2
    obtain ⟨Θ₂, hΘ₂, hxΘ₂⟩ := hΔ.1
    rw [Finset.coe_insert]
    rcases hc.total hΘ₁ hΘ₂ with h₁₂ | h₂₁
    · exact ⟨Θ₂, hΘ₂, Set.insert_subset hxΘ₂ (hΔΘ₁.trans h₁₂)⟩
    · exact ⟨Θ₁, hΘ₁, Set.insert_subset (h₂₁ hxΘ₂) hΔΘ₁⟩

/-- **Lindenbaum–Łoś theorem**: for any Tarskian finitary consequence relation `C`, if `¬ C Γ A`,
then `Γ` extends to an $A$-saturated superset `Δ`. -/
theorem exists_isSaturated_superset {C : Set F → F → Prop} (hT : IsTarskian C)
    (hF : IsFinitary C) {Γ : Set F} {A : F} (hnot : ¬ C Γ A) :
    ∃ Δ, Γ ⊆ Δ ∧ IsSaturated C A Δ := by
  let S : Set (Set F) := {Θ | Γ ⊆ Θ ∧ ¬ C Θ A}
  have hzorn : ∃ Δ, Γ ⊆ Δ ∧ Maximal (· ∈ S) Δ := by
    refine zorn_subset_nonempty S (fun c hcS hchain hcne ↦ ?_) Γ ⟨Set.Subset.rfl, hnot⟩
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun Θ hΘ ↦ Set.subset_sUnion_of_mem hΘ⟩
    · obtain ⟨Θ₀, hΘ₀⟩ := hcne
      exact (hcS hΘ₀).1.trans (Set.subset_sUnion_of_mem hΘ₀)
    · intro hUA
      obtain ⟨Δ, hΔsub, hΔA⟩ := hF (⋃₀ c) A hUA
      obtain ⟨Θ, hΘc, hΔΘ⟩ := finset_subset_sUnion_chain hchain hcne Δ hΔsub
      exact (hcS hΘc).2 (hT.mono hΔΘ hΔA)
  obtain ⟨Δ, hΓΔ, hmax⟩ := hzorn
  refine ⟨Δ, hΓΔ, hmax.prop.2, fun B hB ↦ ?_⟩
  by_contra hnotB
  have hmem : insert B Δ ∈ S := ⟨hΓΔ.trans (Set.subset_insert B Δ), hnotB⟩
  exact hB (hmax.le_of_ge hmem (Set.subset_insert B Δ) (Set.mem_insert B Δ))

end AbstractConsequence

/-! ### Abstract RNmatrix semantic consequence -/

section SemanticConsequence
variable {F : Type u} {V : Type w}

/-- A valuation `v : F → V` satisfies `Γ : Set F` relative to `D : Set V` if `∀ B ∈ Γ, v B ∈ D`.
-/
def SatisfiesSet (D : Set V) (v : F → V) (Γ : Set F) : Prop := ∀ B ∈ Γ, v B ∈ D

/-- Definitional expansion of `SatisfiesSet`. -/
lemma satisfiesSet_def (D : Set V) (v : F → V) (Γ : Set F) :
    SatisfiesSet D v Γ = (∀ B ∈ Γ, v B ∈ D) := by rfl

/-- Characterization of `SatisfiesSet`. -/
@[grind =] theorem satisfiesSet_iff {D : Set V} {v : F → V} {Γ : Set F} :
    SatisfiesSet D v Γ ↔ ∀ B ∈ Γ, v B ∈ D := Iff.rfl

/-- Every valuation satisfies the empty set of premises. -/
theorem satisfiesSet_empty (D : Set V) (v : F → V) : SatisfiesSet D v ∅ :=
  fun _ h ↦ False.elim h

/-- Satisfaction of `insert A Γ` splits into `v A ∈ D` and `SatisfiesSet D v Γ`. -/
theorem satisfiesSet_insert {D : Set V} {v : F → V} {A : F} {Γ : Set F} :
    SatisfiesSet D v (insert A Γ) ↔ v A ∈ D ∧ SatisfiesSet D v Γ := by
  simp [satisfiesSet_iff]

/-- **Semantic consequence** `SemConsequence D ℱ Γ A` over designated set `D` and family `ℱ`. -/
def SemConsequence (D : Set V) (ℱ : Set (F → V)) (Γ : Set F) (A : F) : Prop :=
  ∀ v ∈ ℱ, SatisfiesSet D v Γ → v A ∈ D

/-- Definitional expansion of `SemConsequence`. -/
lemma semConsequence_def (D : Set V) (ℱ : Set (F → V)) (Γ : Set F) (A : F) :
    SemConsequence D ℱ Γ A = (∀ v ∈ ℱ, SatisfiesSet D v Γ → v A ∈ D) := by rfl

/-- Characterization of `SemConsequence`. -/
@[grind =] theorem semConsequence_iff {D : Set V} {ℱ : Set (F → V)} {Γ : Set F} {A : F} :
    SemConsequence D ℱ Γ A ↔ ∀ v ∈ ℱ, SatisfiesSet D v Γ → v A ∈ D := Iff.rfl

/-- Valuation family `ℱ` is **closed under** `Subs` if `v ∘ ρ ∈ ℱ` for `v ∈ ℱ, ρ ∈ Subs`. -/
def IsValClosedUnder (Subs : Set (F → F)) (ℱ : Set (F → V)) : Prop :=
  ∀ v ∈ ℱ, ∀ ρ ∈ Subs, (v ∘ ρ) ∈ ℱ

/-- Definitional expansion of `IsValClosedUnder`. -/
lemma isValClosedUnder_def (Subs : Set (F → F)) (ℱ : Set (F → V)) :
    IsValClosedUnder Subs ℱ = (∀ v ∈ ℱ, ∀ ρ ∈ Subs, (v ∘ ρ) ∈ ℱ) := by rfl

/-- Characterization of `IsValClosedUnder`. -/
@[grind =] theorem isValClosedUnder_iff {Subs : Set (F → F)} {ℱ : Set (F → V)} :
    IsValClosedUnder Subs ℱ ↔ ∀ v ∈ ℱ, ∀ ρ ∈ Subs, (v ∘ ρ) ∈ ℱ := Iff.rfl

/-- Semantic consequence over any `(D, ℱ)` is Tarskian. -/
theorem isTarskian_semConsequence (D : Set V) (ℱ : Set (F → V)) :
    IsTarskian (SemConsequence D ℱ) :=
  ⟨fun _ _ hA _ _ hv ↦ hv _ hA,
   fun _ _ _ hsub h v hvℱ hvΔ ↦ h v hvℱ fun _ hB ↦ hvΔ _ (hsub hB),
   fun _ _ _ hΔ hA v hvℱ hvΓ ↦ hA v hvℱ fun _ hB ↦ hΔ _ hB v hvℱ hvΓ⟩

/-- If `ℱ` is closed under `Subs`, then `SemConsequence D ℱ` is structural under `Subs`. -/
theorem isStructural_semConsequence {D : Set V} {Subs : Set (F → F)} {ℱ : Set (F → V)}
    (hℱ : IsValClosedUnder Subs ℱ) : IsStructural Subs (SemConsequence D ℱ) :=
  fun ρ hρ _ _ h v hvℱ hvimg ↦
    h (v ∘ ρ) (hℱ v hvℱ ρ hρ) fun _ hB ↦ hvimg _ (Set.mem_image_of_mem ρ hB)

/-- Semantic consequence is antitone in the valuation family `ℱ`. -/
theorem semConsequence_anti_vals {D : Set V} {ℱ₁ ℱ₂ : Set (F → V)} (h : ℱ₁ ⊆ ℱ₂)
    {Γ : Set F} {A : F} : SemConsequence D ℱ₂ Γ A → SemConsequence D ℱ₁ Γ A :=
  fun h2 v hv₁ hvΓ ↦ h2 v (h hv₁) hvΓ

/-- Semantic consequence is monotone in the premise set `Γ`. -/
theorem semConsequence_mono_set {D : Set V} {ℱ : Set (F → V)} {Γ Δ : Set F} (h : Γ ⊆ Δ)
    {A : F} : SemConsequence D ℱ Γ A → SemConsequence D ℱ Δ A :=
  (isTarskian_semConsequence D ℱ).mono h

end SemanticConsequence

/-! ### Multimodal propositional syntax, substitutions, and Nmatrix valuations -/

/-- Multimodal propositional formulas over modal indices `I : Type u` and variables `α : Type v`.
-/
inductive MultiModalFormula (I : Type u) (α : Type v) : Type (max u v) where
  /-- Propositional variable `p : α`. -/
  | var (p : α) : MultiModalFormula I α
  /-- Classical negation `¬φ`. -/
  | neg (φ : MultiModalFormula I α) : MultiModalFormula I α
  /-- Implication `φ → ψ`. -/
  | imp (φ ψ : MultiModalFormula I α) : MultiModalFormula I α
  /-- Unary modality `□_i φ` indexed by `i : I`. -/
  | mod (i : I) (φ : MultiModalFormula I α) : MultiModalFormula I α
  deriving DecidableEq

namespace MultiModalFormula

section Syntax
variable {I : Type u} {α : Type v}

/-- Derived classical conjunction `φ ∧ ψ := ¬(φ → ¬ψ)`. -/
def and (φ ψ : MultiModalFormula I α) : MultiModalFormula I α := .neg (.imp φ (.neg ψ))

/-- Definitional expansion of `MultiModalFormula.and`. -/
lemma and_def (φ ψ : MultiModalFormula I α) : φ.and ψ = .neg (.imp φ (.neg ψ)) := by rfl

/-- Derived classical disjunction `φ ∨ ψ := ¬φ → ψ`. -/
def or (φ ψ : MultiModalFormula I α) : MultiModalFormula I α := .imp (.neg φ) ψ

/-- Definitional expansion of `MultiModalFormula.or`. -/
lemma or_def (φ ψ : MultiModalFormula I α) : φ.or ψ = .imp (.neg φ) ψ := by rfl

/-- Derived classical biconditional `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def iff (φ ψ : MultiModalFormula I α) : MultiModalFormula I α := and (.imp φ ψ) (.imp ψ φ)

/-- Definitional expansion of `MultiModalFormula.iff`. -/
lemma iff_def (φ ψ : MultiModalFormula I α) : φ.iff ψ = and (.imp φ ψ) (.imp ψ φ) := by rfl

/-- Simultaneous substitution along `σ : α → MultiModalFormula I α`. -/
def subst (σ : α → MultiModalFormula I α) : MultiModalFormula I α → MultiModalFormula I α
  | .var p => σ p
  | .neg φ => .neg (subst σ φ)
  | .imp φ ψ => .imp (subst σ φ) (subst σ ψ)
  | .mod i φ => .mod i (subst σ φ)

/-- Structural match expansion of `MultiModalFormula.subst`. -/
lemma subst_def (σ : α → MultiModalFormula I α) (φ : MultiModalFormula I α) :
    subst σ φ = match φ with
      | .var p => σ p | .neg ψ => .neg (subst σ ψ)
      | .imp ψ χ => .imp (subst σ ψ) (subst σ χ) | .mod i ψ => .mod i (subst σ ψ) := by
  cases φ <;> rfl

/-- Substitution on a variable `.var p` returns `σ p`. -/
@[simp, grind =] theorem subst_var (σ : α → MultiModalFormula I α) (p : α) :
    subst σ (.var p) = σ p := by rfl

/-- Substitution distributes over `.neg`. -/
@[simp, grind =] theorem subst_neg (σ : α → MultiModalFormula I α) (φ : MultiModalFormula I α) :
    subst σ (.neg φ) = .neg (subst σ φ) := by rfl

/-- Substitution distributes over `.imp`. -/
@[simp, grind =] theorem subst_imp (σ : α → MultiModalFormula I α)
    (φ ψ : MultiModalFormula I α) : subst σ (.imp φ ψ) = .imp (subst σ φ) (subst σ ψ) := by rfl

/-- Substitution distributes over `.mod i`. -/
@[simp, grind =] theorem subst_mod (σ : α → MultiModalFormula I α) (i : I)
    (φ : MultiModalFormula I α) : subst σ (.mod i φ) = .mod i (subst σ φ) := by rfl

/-- Substituting each variable by itself fixes every formula. -/
@[simp, grind =] theorem subst_id (A : MultiModalFormula I α) : subst .var A = A := by
  induction A <;> simp [*]

/-- Composition law for simultaneous substitutions. -/
@[simp, grind =] theorem subst_comp (σ τ : α → MultiModalFormula I α)
    (A : MultiModalFormula I α) : subst τ (subst σ A) = subst (subst τ ∘ σ) A := by
  induction A <;> simp [*]

/-- Substitution distributes over derived conjunction `MultiModalFormula.and`. -/
@[simp, grind =] theorem subst_and (σ : α → MultiModalFormula I α)
    (φ ψ : MultiModalFormula I α) : subst σ (φ.and ψ) = (subst σ φ).and (subst σ ψ) := by rfl

/-- Substitution distributes over derived disjunction `MultiModalFormula.or`. -/
@[simp, grind =] theorem subst_or (σ : α → MultiModalFormula I α)
    (φ ψ : MultiModalFormula I α) : subst σ (φ.or ψ) = (subst σ φ).or (subst σ ψ) := by rfl

/-- Substitution distributes over derived biconditional `MultiModalFormula.iff`. -/
@[simp, grind =] theorem subst_iff (σ : α → MultiModalFormula I α)
    (φ ψ : MultiModalFormula I α) : subst σ (φ.iff ψ) = (subst σ φ).iff (subst σ ψ) := by rfl

/-- A formula endomorphism `ρ` is a **substitution endomorphism** if it commutes with `neg`,
`imp`, and `mod i`. -/
def IsSubstEndo (ρ : MultiModalFormula I α → MultiModalFormula I α) : Prop :=
  (∀ A, ρ (.neg A) = .neg (ρ A)) ∧
    (∀ A B, ρ (.imp A B) = .imp (ρ A) (ρ B)) ∧ (∀ i A, ρ (.mod i A) = .mod i (ρ A))

/-- Definitional expansion of `MultiModalFormula.IsSubstEndo`. -/
lemma isSubstEndo_def (ρ : MultiModalFormula I α → MultiModalFormula I α) :
    IsSubstEndo ρ = ((∀ A, ρ (.neg A) = .neg (ρ A)) ∧
      (∀ A B, ρ (.imp A B) = .imp (ρ A) (ρ B)) ∧ (∀ i A, ρ (.mod i A) = .mod i (ρ A))) := by rfl

/-- Characterization of `MultiModalFormula.IsSubstEndo`. -/
@[grind =] theorem isSubstEndo_iff {ρ : MultiModalFormula I α → MultiModalFormula I α} :
    IsSubstEndo ρ ↔ (∀ A, ρ (.neg A) = .neg (ρ A)) ∧
      (∀ A B, ρ (.imp A B) = .imp (ρ A) (ρ B)) ∧ (∀ i A, ρ (.mod i A) = .mod i (ρ A)) :=
  Iff.rfl

/-- Every substitution map `subst σ` is a substitution endomorphism. -/
theorem isSubstEndo_subst (σ : α → MultiModalFormula I α) : IsSubstEndo (subst σ) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Every substitution endomorphism `ρ` coincides with `subst (fun p ↦ ρ (.var p))`. -/
theorem IsSubstEndo.eq_subst {ρ : MultiModalFormula I α → MultiModalFormula I α}
    (hρ : IsSubstEndo ρ) : ρ = subst (fun p ↦ ρ (.var p)) := by
  funext A
  induction A with
  | var _ => rfl
  | neg A ih => rw [hρ.1, ih, subst_neg]
  | imp A B ihA ihB => rw [hρ.2.1, ihA, ihB, subst_imp]
  | mod i A ih => rw [hρ.2.2, ih, subst_mod]

/-- A formula endomorphism is a substitution endomorphism iff it is in the range of `subst`. -/
theorem isSubstEndo_iff_exists_subst {ρ : MultiModalFormula I α → MultiModalFormula I α} :
    IsSubstEndo ρ ↔ ∃ σ, ρ = subst σ :=
  ⟨fun h ↦ ⟨fun p ↦ ρ (.var p), h.eq_subst⟩, fun ⟨σ, hσ⟩ ↦ hσ ▸ isSubstEndo_subst σ⟩

/-- The identity map is a substitution endomorphism. -/
theorem isSubstEndo_id : IsSubstEndo (id : MultiModalFormula I α → MultiModalFormula I α) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Composition of two substitution endomorphisms is a substitution endomorphism. -/
theorem IsSubstEndo.comp {ρ₁ ρ₂ : MultiModalFormula I α → MultiModalFormula I α}
    (h₁ : IsSubstEndo ρ₁) (h₂ : IsSubstEndo ρ₂) : IsSubstEndo (ρ₁ ∘ ρ₂) :=
  ⟨fun A ↦ by simp only [Function.comp_apply, h₂.1, h₁.1],
   fun A B ↦ by simp only [Function.comp_apply, h₂.2.1, h₁.2.1],
   fun i A ↦ by simp only [Function.comp_apply, h₂.2.2, h₁.2.2]⟩

/-- Canonical equivalence between variable assignments `α → MultiModalFormula I α` and
substitution endomorphisms `{ρ // MultiModalFormula.IsSubstEndo ρ}`. -/
def substEquiv :
    (α → MultiModalFormula I α) ≃
      {ρ : MultiModalFormula I α → MultiModalFormula I α // IsSubstEndo ρ} where
  toFun σ := ⟨subst σ, isSubstEndo_subst σ⟩
  invFun ρ p := ρ.1 (.var p)
  left_inv _ := rfl
  right_inv ρ := Subtype.ext ρ.2.eq_subst.symm

/-- Forward application formula for `MultiModalFormula.substEquiv`. -/
@[simp, grind =] theorem substEquiv_apply (σ : α → MultiModalFormula I α) :
    (substEquiv (I := I) (α := α) σ).1 = subst σ := by rfl

/-- Inverse application formula for `MultiModalFormula.substEquiv`. -/
@[simp, grind =] theorem substEquiv_symm_apply
    (ρ : {ρ : MultiModalFormula I α → MultiModalFormula I α // IsSubstEndo ρ}) (p : α) :
    substEquiv.symm ρ p = ρ.1 (.var p) := by rfl

end Syntax
end MultiModalFormula

section NMatrix
variable {I : Type u} {α : Type v} {V : Type w}

/-- Predicate asserting that `v : MultiModalFormula I α → V` is a legal **Nmatrix valuation** for
the multioperations `opNeg`, `opImp`, and `opMod`. -/
def IsNMatrixVal (opNeg : V → Set V) (opImp : V → V → Set V) (opMod : I → V → Set V)
    (v : MultiModalFormula I α → V) : Prop :=
  (∀ A, v (.neg A) ∈ opNeg (v A)) ∧
    (∀ A B, v (.imp A B) ∈ opImp (v A) (v B)) ∧ (∀ i A, v (.mod i A) ∈ opMod i (v A))

/-- Definitional expansion of `IsNMatrixVal`. -/
lemma isNMatrixVal_def (opNeg : V → Set V) (opImp : V → V → Set V) (opMod : I → V → Set V)
    (v : MultiModalFormula I α → V) :
    IsNMatrixVal opNeg opImp opMod v = ((∀ A, v (.neg A) ∈ opNeg (v A)) ∧
      (∀ A B, v (.imp A B) ∈ opImp (v A) (v B)) ∧ (∀ i A, v (.mod i A) ∈ opMod i (v A))) := by rfl

/-- Characterization of `IsNMatrixVal`. -/
@[grind =] theorem isNMatrixVal_iff {opNeg : V → Set V} {opImp : V → V → Set V}
    {opMod : I → V → Set V} {v : MultiModalFormula I α → V} :
    IsNMatrixVal opNeg opImp opMod v ↔ (∀ A, v (.neg A) ∈ opNeg (v A)) ∧
      (∀ A B, v (.imp A B) ∈ opImp (v A) (v B)) ∧ (∀ i A, v (.mod i A) ∈ opMod i (v A)) := Iff.rfl

/-- Negation clause of `IsNMatrixVal`. -/
lemma IsNMatrixVal.neg {opNeg : V → Set V} {opImp : V → V → Set V} {opMod : I → V → Set V}
    {v : MultiModalFormula I α → V} (hv : IsNMatrixVal opNeg opImp opMod v)
    (A : MultiModalFormula I α) : v (.neg A) ∈ opNeg (v A) := hv.1 A

/-- Implication clause of `IsNMatrixVal`. -/
lemma IsNMatrixVal.imp {opNeg : V → Set V} {opImp : V → V → Set V} {opMod : I → V → Set V}
    {v : MultiModalFormula I α → V} (hv : IsNMatrixVal opNeg opImp opMod v)
    (A B : MultiModalFormula I α) : v (.imp A B) ∈ opImp (v A) (v B) := hv.2.1 A B

/-- Modality clause of `IsNMatrixVal`. -/
lemma IsNMatrixVal.mod {opNeg : V → Set V} {opImp : V → V → Set V} {opMod : I → V → Set V}
    {v : MultiModalFormula I α → V} (hv : IsNMatrixVal opNeg opImp opMod v) (i : I)
    (A : MultiModalFormula I α) : v (.mod i A) ∈ opMod i (v A) := hv.2.2 i A

/-- Precomposing an Nmatrix valuation with any substitution endomorphism preserves `IsNMatrixVal`.
-/
theorem isNMatrixVal_comp_endo {opNeg : V → Set V} {opImp : V → V → Set V}
    {opMod : I → V → Set V} {v : MultiModalFormula I α → V}
    (hv : IsNMatrixVal opNeg opImp opMod v)
    {ρ : MultiModalFormula I α → MultiModalFormula I α} (hρ : MultiModalFormula.IsSubstEndo ρ) :
    IsNMatrixVal opNeg opImp opMod (v ∘ ρ) :=
  ⟨fun A ↦ by simpa [hρ.1] using hv.neg (ρ A),
   fun A B ↦ by simpa [hρ.2.1] using hv.imp (ρ A) (ρ B),
   fun i A ↦ by simpa [hρ.2.2] using hv.mod i (ρ A)⟩

/-- Precomposing an Nmatrix valuation with `subst σ` yields an Nmatrix valuation. -/
theorem isNMatrixVal_comp_subst {opNeg : V → Set V} {opImp : V → V → Set V}
    {opMod : I → V → Set V} {v : MultiModalFormula I α → V}
    (hv : IsNMatrixVal opNeg opImp opMod v) (σ : α → MultiModalFormula I α) :
    IsNMatrixVal opNeg opImp opMod (v ∘ MultiModalFormula.subst σ) :=
  isNMatrixVal_comp_endo hv (MultiModalFormula.isSubstEndo_subst σ)

/-- The set of all Nmatrix valuations is closed under substitution endomorphisms. -/
theorem isValClosedUnder_isNMatrixVal (opNeg : V → Set V) (opImp : V → V → Set V)
    (opMod : I → V → Set V) :
    IsValClosedUnder
      {ρ : MultiModalFormula I α → MultiModalFormula I α | MultiModalFormula.IsSubstEndo ρ}
      {v | IsNMatrixVal opNeg opImp opMod v} :=
  fun _ hv _ hρ ↦ isNMatrixVal_comp_endo hv hρ

/-- The set of all Nmatrix valuations is closed under `Set.range MultiModalFormula.subst`. -/
theorem isValClosedUnder_isNMatrixVal_subst (opNeg : V → Set V) (opImp : V → V → Set V)
    (opMod : I → V → Set V) :
    IsValClosedUnder
      (Set.range (MultiModalFormula.subst :
        (α → MultiModalFormula I α) → MultiModalFormula I α → MultiModalFormula I α))
      {v | IsNMatrixVal opNeg opImp opMod v} :=
  fun _ hv _ ⟨σ, hσ⟩ ↦ hσ ▸ isNMatrixVal_comp_subst hv σ

/-- Monotonicity of `IsNMatrixVal` under pointwise inclusion of multioperations. -/
theorem IsNMatrixVal.mono {opNeg₁ opNeg₂ : V → Set V} {opImp₁ opImp₂ : V → V → Set V}
    {opMod₁ opMod₂ : I → V → Set V} {v : MultiModalFormula I α → V}
    (hv : IsNMatrixVal opNeg₁ opImp₁ opMod₁ v)
    (hNeg : ∀ x, opNeg₁ x ⊆ opNeg₂ x) (hImp : ∀ x y, opImp₁ x y ⊆ opImp₂ x y)
    (hMod : ∀ i x, opMod₁ i x ⊆ opMod₂ i x) :
    IsNMatrixVal opNeg₂ opImp₂ opMod₂ v :=
  ⟨fun A ↦ hNeg (v A) (hv.neg A), fun A B ↦ hImp (v A) (v B) (hv.imp A B),
   fun i A ↦ hMod i (v A) (hv.mod i A)⟩

end NMatrix

/-! ### General $I$-modal swap-structure Nmatrices -/

section SwapStructure
variable {I : Type u} {α : Type v}

/-- Designated truth-value subset `{z | z.1 = true}` of `Bool × (I → Bool)`. -/
def swapDesignated : Set (Bool × (I → Bool)) := {z | z.1 = true}

/-- Definitional expansion of `swapDesignated`. -/
lemma swapDesignated_def : (swapDesignated : Set (Bool × (I → Bool))) = {z | z.1 = true} := by rfl

/-- Membership characterization for `swapDesignated`. -/
@[simp, grind =] theorem mem_swapDesignated_iff {z : Bool × (I → Bool)} :
    z ∈ (swapDesignated : Set (Bool × (I → Bool))) ↔ z.1 = true := Iff.rfl

/-- Non-deterministic negation multioperation on `Bool × (I → Bool)`. -/
def swapNeg (z : Bool × (I → Bool)) : Set (Bool × (I → Bool)) := {w | w.1 = !z.1}

/-- Definitional expansion of `swapNeg`. -/
lemma swapNeg_def (z : Bool × (I → Bool)) : swapNeg z = {w | w.1 = !z.1} := by rfl

/-- Membership characterization for `swapNeg`. -/
@[simp, grind =] theorem mem_swapNeg_iff {z w : Bool × (I → Bool)} :
    w ∈ swapNeg z ↔ w.1 = !z.1 := Iff.rfl

/-- Non-deterministic implication multioperation on `Bool × (I → Bool)`. -/
def swapImp (z w : Bool × (I → Bool)) : Set (Bool × (I → Bool)) := {u | u.1 = (!z.1 || w.1)}

/-- Definitional expansion of `swapImp`. -/
lemma swapImp_def (z w : Bool × (I → Bool)) : swapImp z w = {u | u.1 = (!z.1 || w.1)} := by rfl

/-- Membership characterization for `swapImp`. -/
@[simp, grind =] theorem mem_swapImp_iff {z w u : Bool × (I → Bool)} :
    u ∈ swapImp z w ↔ u.1 = (!z.1 || w.1) := Iff.rfl

/-- Non-deterministic unary modality multioperation for `i : I` on `Bool × (I → Bool)`. -/
def swapMod (i : I) (z : Bool × (I → Bool)) : Set (Bool × (I → Bool)) := {w | w.1 = z.2 i}

/-- Definitional expansion of `swapMod`. -/
lemma swapMod_def (i : I) (z : Bool × (I → Bool)) : swapMod i z = {w | w.1 = z.2 i} := by rfl

/-- Membership characterization for `swapMod`. -/
@[simp, grind =] theorem mem_swapMod_iff {i : I} {z w : Bool × (I → Bool)} :
    w ∈ swapMod i z ↔ w.1 = z.2 i := Iff.rfl

/-- Canonical swap valuation built from `f : MultiModalFormula I α → Bool`. -/
def swapValOfFst (f : MultiModalFormula I α → Bool) (A : MultiModalFormula I α) :
    Bool × (I → Bool) := (f A, fun i ↦ f (.mod i A))

/-- Definitional expansion of `swapValOfFst`. -/
lemma swapValOfFst_def (f : MultiModalFormula I α → Bool) (A : MultiModalFormula I α) :
    swapValOfFst f A = (f A, fun i ↦ f (.mod i A)) := by rfl

/-- First coordinate of `swapValOfFst f A` equals `f A`. -/
@[simp, grind =] theorem swapValOfFst_fst (f : MultiModalFormula I α → Bool)
    (A : MultiModalFormula I α) : (swapValOfFst f A).1 = f A := by rfl

/-- Second coordinate of `swapValOfFst f A` at index `i` equals `f (.mod i A)`. -/
@[simp, grind =] theorem swapValOfFst_snd (f : MultiModalFormula I α → Bool)
    (A : MultiModalFormula I α) (i : I) : (swapValOfFst f A).2 i = f (.mod i A) := by rfl

/-- Characterization of swap-structure Nmatrix valuations via coordinate equations. -/
theorem isNMatrixVal_swap_iff {v : MultiModalFormula I α → Bool × (I → Bool)} :
    IsNMatrixVal swapNeg swapImp swapMod v ↔
      (∀ A, (v (.neg A)).1 = !(v A).1) ∧
        (∀ A B, (v (.imp A B)).1 = (!(v A).1 || (v B).1)) ∧
        (∀ i A, (v (.mod i A)).1 = (v A).2 i) := Iff.rfl

/-- Characterization of when `swapValOfFst f` is a swap-structure Nmatrix valuation. -/
theorem isNMatrixVal_swapValOfFst_iff {f : MultiModalFormula I α → Bool} :
    IsNMatrixVal swapNeg swapImp swapMod (swapValOfFst f) ↔
      (∀ A, f (.neg A) = !f A) ∧ (∀ A B, f (.imp A B) = (!f A || f B)) :=
  ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun _ _ ↦ rfl⟩⟩

/-- Constructing a swap-structure Nmatrix valuation from a Boolean map respecting `neg` and
`imp`. -/
theorem isNMatrixVal_swapValOfFst {f : MultiModalFormula I α → Bool}
    (hNeg : ∀ A, f (.neg A) = !f A) (hImp : ∀ A B, f (.imp A B) = (!f A || f B)) :
    IsNMatrixVal swapNeg swapImp swapMod (swapValOfFst f) :=
  isNMatrixVal_swapValOfFst_iff.mpr ⟨hNeg, hImp⟩

/-- Every swap-structure Nmatrix valuation equals `swapValOfFst (fun A ↦ (v A).1)`. -/
theorem swapVal_eq_swapValOfFst {v : MultiModalFormula I α → Bool × (I → Bool)}
    (hv : IsNMatrixVal swapNeg swapImp swapMod v) :
    v = swapValOfFst (fun A ↦ (v A).1) := by
  funext A; ext
  · rfl
  · exact (hv.mod _ A).symm

/-- First coordinate of a swap Nmatrix valuation on derived conjunction `A.and B`. -/
theorem swapVal_and_fst {v : MultiModalFormula I α → Bool × (I → Bool)}
    (hv : IsNMatrixVal swapNeg swapImp swapMod v) (A B : MultiModalFormula I α) :
    (v (A.and B)).1 = ((v A).1 && (v B).1) := by
  rw [MultiModalFormula.and_def, hv.neg, hv.imp, hv.neg]
  cases (v A).1 <;> cases (v B).1 <;> rfl

/-- First coordinate of a swap Nmatrix valuation on derived disjunction `A.or B`. -/
theorem swapVal_or_fst {v : MultiModalFormula I α → Bool × (I → Bool)}
    (hv : IsNMatrixVal swapNeg swapImp swapMod v) (A B : MultiModalFormula I α) :
    (v (A.or B)).1 = ((v A).1 || (v B).1) := by
  rw [MultiModalFormula.or_def, hv.imp, hv.neg]
  cases (v A).1 <;> cases (v B).1 <;> rfl

/-- First coordinate of a swap Nmatrix valuation on derived biconditional `A.iff B`. -/
theorem swapVal_iff_fst {v : MultiModalFormula I α → Bool × (I → Bool)}
    (hv : IsNMatrixVal swapNeg swapImp swapMod v) (A B : MultiModalFormula I α) :
    (v (A.iff B)).1 = ((v A).1 == (v B).1) := by
  rw [MultiModalFormula.iff_def, swapVal_and_fst hv, hv.imp, hv.imp]
  cases (v A).1 <;> cases (v B).1 <;> rfl

end SwapStructure

/-! ### Classical-base Hilbert calculus and swap RNmatrix completeness -/

section HilbertCalculus
variable {I : Type u} {α : Type v}

/-- Classical-base multimodal Hilbert derivability `HilbertDeriv Ax Γ A` with extra axioms `Ax`,
premises `Γ`, classical propositional axioms `ax1`, `ax2`, `ax3`, and modus ponens `mp`. -/
inductive HilbertDeriv (Ax : Set (MultiModalFormula I α))
    (Γ : Set (MultiModalFormula I α)) : MultiModalFormula I α → Prop where
  /-- Premise rule: any formula `A ∈ Γ` is derivable from `Γ`. -/
  | prem {A : MultiModalFormula I α} (h : A ∈ Γ) : HilbertDeriv Ax Γ A
  /-- Extra axiom rule: any formula `A ∈ Ax` is derivable from `Γ`. -/
  | extra {A : MultiModalFormula I α} (h : A ∈ Ax) : HilbertDeriv Ax Γ A
  /-- Classical axiom schema 1: `A → (B → A)`. -/
  | ax1 (A B : MultiModalFormula I α) : HilbertDeriv Ax Γ (.imp A (.imp B A))
  /-- Classical axiom schema 2: `(A → (B → C)) → ((A → B) → (A → C))`. -/
  | ax2 (A B C : MultiModalFormula I α) :
      HilbertDeriv Ax Γ (.imp (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C)))
  /-- Classical axiom schema 3: `(¬B → ¬A) → (A → B)`. -/
  | ax3 (A B : MultiModalFormula I α) :
      HilbertDeriv Ax Γ (.imp (.imp (.neg B) (.neg A)) (.imp A B))
  /-- Modus ponens: from `A → B` and `A`, infer `B`. -/
  | mp {A B : MultiModalFormula I α} :
      HilbertDeriv Ax Γ (.imp A B) → HilbertDeriv Ax Γ A → HilbertDeriv Ax Γ B

/-- The restricted Nmatrix (RNmatrix) valuation family `swapRNVals Ax` of swap valuations
satisfying every formula in `Ax`. -/
def swapRNVals (Ax : Set (MultiModalFormula I α)) :
    Set (MultiModalFormula I α → Bool × (I → Bool)) :=
  {v | IsNMatrixVal swapNeg swapImp swapMod v ∧ ∀ A ∈ Ax, v A ∈ swapDesignated}

/-- Definitional expansion of `swapRNVals`. -/
lemma swapRNVals_def (Ax : Set (MultiModalFormula I α)) :
    swapRNVals Ax =
      {v | IsNMatrixVal swapNeg swapImp swapMod v ∧ ∀ A ∈ Ax, v A ∈ swapDesignated} := by rfl

/-- Membership characterization for `swapRNVals`. -/
@[grind =] theorem mem_swapRNVals_iff {Ax : Set (MultiModalFormula I α)}
    {v : MultiModalFormula I α → Bool × (I → Bool)} :
    v ∈ swapRNVals Ax ↔
      IsNMatrixVal swapNeg swapImp swapMod v ∧ ∀ A ∈ Ax, v A ∈ swapDesignated := Iff.rfl

/-- Finite Hilbert proof-sequence predicate `IsHilbertSeq Ax Γ L`. -/
def IsHilbertSeq (Ax Γ : Set (MultiModalFormula I α))
    (L : List (MultiModalFormula I α)) : Prop :=
  ∀ (k : ℕ) (hk : k < L.length),
    L[k] ∈ Γ ∨ L[k] ∈ Ax ∨
      (∃ A B, L[k] = .imp A (.imp B A)) ∨
      (∃ A B C, L[k] = .imp (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C))) ∨
      (∃ A B, L[k] = .imp (.imp (.neg B) (.neg A)) (.imp A B)) ∨
      (∃ (i j : ℕ) (hi : i < k) (hj : j < k),
        L[j]'(hj.trans hk) = .imp (L[i]'(hi.trans hk)) L[k])

/-- Definitional expansion of `IsHilbertSeq`. -/
lemma isHilbertSeq_def (Ax Γ : Set (MultiModalFormula I α))
    (L : List (MultiModalFormula I α)) :
    IsHilbertSeq Ax Γ L = (∀ (k : ℕ) (hk : k < L.length),
      L[k] ∈ Γ ∨ L[k] ∈ Ax ∨
        (∃ A B, L[k] = .imp A (.imp B A)) ∨
        (∃ A B C, L[k] = .imp (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C))) ∨
        (∃ A B, L[k] = .imp (.imp (.neg B) (.neg A)) (.imp A B)) ∨
        (∃ (i j : ℕ) (hi : i < k) (hj : j < k),
          L[j]'(hj.trans hk) = .imp (L[i]'(hi.trans hk)) L[k])) := by rfl

/-- Characterization of `IsHilbertSeq`. -/
@[grind =] theorem isHilbertSeq_iff {Ax Γ : Set (MultiModalFormula I α)}
    {L : List (MultiModalFormula I α)} :
    IsHilbertSeq Ax Γ L ↔ ∀ (k : ℕ) (hk : k < L.length),
      L[k] ∈ Γ ∨ L[k] ∈ Ax ∨
        (∃ A B, L[k] = .imp A (.imp B A)) ∨
        (∃ A B C, L[k] = .imp (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C))) ∨
        (∃ A B, L[k] = .imp (.imp (.neg B) (.neg A)) (.imp A B)) ∨
        (∃ (i j : ℕ) (hi : i < k) (hj : j < k),
          L[j]'(hj.trans hk) = .imp (L[i]'(hi.trans hk)) L[k]) := Iff.rfl

private lemma isHilbertSeq_singleton {Ax Γ : Set (MultiModalFormula I α)}
    {A : MultiModalFormula I α}
    (hA : A ∈ Γ ∨ A ∈ Ax ∨ (∃ X Y, A = .imp X (.imp Y X)) ∨
      (∃ X Y Z, A = .imp (.imp X (.imp Y Z)) (.imp (.imp X Y) (.imp X Z))) ∨
      (∃ X Y, A = .imp (.imp (.neg Y) (.neg X)) (.imp X Y))) :
    ∃ L, IsHilbertSeq Ax Γ (L ++ [A]) := by
  refine ⟨[], fun k hk ↦ ?_⟩
  have hk0 : k = 0 := by simp at hk; omega
  subst hk0; exact hA.elim Or.inl fun h ↦ Or.inr (h.elim Or.inl fun h ↦ Or.inr
    (h.elim Or.inl fun h ↦ Or.inr (h.elim Or.inl fun h ↦ Or.inr (Or.inl h))))

private lemma isHilbertSeq_prefix {Ax Γ : Set (MultiModalFormula I α)}
    {L R : List (MultiModalFormula I α)} (hL : IsHilbertSeq Ax Γ L)
    {k : ℕ} (hk : k < (L ++ R).length) (hk1 : k < L.length) :
    (L ++ R)[k] ∈ Γ ∨ (L ++ R)[k] ∈ Ax ∨
      (∃ A B, (L ++ R)[k] = .imp A (.imp B A)) ∨
      (∃ A B C, (L ++ R)[k] = .imp (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C))) ∨
      (∃ A B, (L ++ R)[k] = .imp (.imp (.neg B) (.neg A)) (.imp A B)) ∨
      (∃ (i j : ℕ) (hi : i < k) (hj : j < k),
        (L ++ R)[j]'(hj.trans hk) = .imp ((L ++ R)[i]'(hi.trans hk)) (L ++ R)[k]) := by
  rw [List.getElem_append_left hk1]
  rcases hL k hk1 with h | h | h | h | h | ⟨i, j, hi, hj, hmp⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, hi, hj, ?_⟩))))
    rw [List.getElem_append_left (hj.trans hk1), List.getElem_append_left (hi.trans hk1)]
    exact hmp

private lemma isHilbertSeq_shift {Ax Γ : Set (MultiModalFormula I α)}
    {L₁ L₂ : List (MultiModalFormula I α)}
    (h₁ : IsHilbertSeq Ax Γ L₁) (h₂ : IsHilbertSeq Ax Γ L₂) :
    IsHilbertSeq Ax Γ (L₁ ++ L₂) := by
  intro k hk
  by_cases hk1 : k < L₁.length
  · exact isHilbertSeq_prefix h₁ hk hk1
  · have hge : L₁.length ≤ k := Nat.le_of_not_lt hk1
    have hk2 : k - L₁.length < L₂.length := by simp only [List.length_append] at hk; omega
    rw [List.getElem_append_right hge]
    rcases h₂ (k - L₁.length) hk2 with h | h | h | h | h | ⟨i, j, hi, hj, hmp⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨L₁.length + i, L₁.length + j, by omega, by omega, ?_⟩))))
      rw [List.getElem_append_right (Nat.le_add_right _ _),
        List.getElem_append_right (Nat.le_add_right _ _)]
      simpa [Nat.add_sub_cancel_left] using hmp

private lemma hilbertDeriv_of_isHilbertSeq {Ax Γ : Set (MultiModalFormula I α)}
    {L : List (MultiModalFormula I α)} (hL : IsHilbertSeq Ax Γ L) :
    ∀ k (hk : k < L.length), HilbertDeriv Ax Γ L[k] := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rcases hL k hk with h | h | ⟨A, B, h⟩ | ⟨A, B, C, h⟩ | ⟨A, B, h⟩ | ⟨i, j, hi, hj, hmp⟩
    · exact .prem h
    · exact .extra h
    · rw [h]; exact .ax1 A B
    · rw [h]; exact .ax2 A B C
    · rw [h]; exact .ax3 A B
    · have hij := ih j hj (hj.trans hk)
      have hii := ih i hi (hi.trans hk)
      rw [hmp] at hij; exact .mp hij hii

private lemma isHilbertSeq_snoc_mp {Ax Γ : Set (MultiModalFormula I α)}
    {L : List (MultiModalFormula I α)} (hL : IsHilbertSeq Ax Γ L)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) {X Y : MultiModalFormula I α}
    (hXi : L[i] = X) (hXYj : L[j] = .imp X Y) : IsHilbertSeq Ax Γ (L ++ [Y]) := by
  intro k hk
  by_cases hk1 : k < L.length
  · exact isHilbertSeq_prefix hL hk hk1
  · have hlen : k = L.length := by
      simp only [List.length_append, List.length_singleton] at hk; omega
    subst hlen
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, hi, hj, ?_⟩))))
    rw [List.getElem_append_right (le_refl _), List.getElem_append_left hj,
      List.getElem_append_left hi, hXYj, hXi]
    simp

/-- Finite proof-sequence characterization of `HilbertDeriv`. -/
theorem hilbertDeriv_iff_exists_seq {Ax Γ : Set (MultiModalFormula I α)}
    {A : MultiModalFormula I α} :
    HilbertDeriv Ax Γ A ↔ ∃ L, IsHilbertSeq Ax Γ (L ++ [A]) := by
  constructor
  · intro h
    induction h with
    | prem hA => exact isHilbertSeq_singleton (Or.inl hA)
    | extra hA => exact isHilbertSeq_singleton (Or.inr (Or.inl hA))
    | ax1 X Y => exact isHilbertSeq_singleton (Or.inr (Or.inr (Or.inl ⟨X, Y, rfl⟩)))
    | ax2 X Y Z => exact isHilbertSeq_singleton (Or.inr (Or.inr (Or.inr (Or.inl ⟨X, Y, Z, rfl⟩))))
    | ax3 X Y => exact isHilbertSeq_singleton (Or.inr (Or.inr (Or.inr (Or.inr ⟨X, Y, rfl⟩))))
    | @mp X Y _ _ ih₁ ih₂ =>
      obtain ⟨L₁, hL₁⟩ := ih₁
      obtain ⟨L₂, hL₂⟩ := ih₂
      let L := (L₁ ++ [X.imp Y]) ++ (L₂ ++ [X])
      have hi : L₁.length + 1 + L₂.length < L.length := by
        simp only [L, List.length_append, List.length_singleton]; omega
      have hj : L₁.length < L.length := by
        simp only [L, List.length_append, List.length_singleton]; omega
      have hXi : L[L₁.length + 1 + L₂.length] = X := by
        have hle : (L₁ ++ [X.imp Y]).length ≤ L₁.length + 1 + L₂.length := by simp
        rw [List.getElem_append_right hle]
        simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel_left]
        simp
      have hXYj : L[L₁.length] = .imp X Y := by
        have hlt : L₁.length < (L₁ ++ [X.imp Y]).length := by simp
        rw [List.getElem_append_left hlt, List.getElem_append_right (le_refl _)]
        simp
      exact ⟨L, isHilbertSeq_snoc_mp (isHilbertSeq_shift hL₁ hL₂) hi hj hXi hXYj⟩
  · rintro ⟨L, hL⟩
    simpa using hilbertDeriv_of_isHilbertSeq hL L.length (by simp)

/-- Weakening of both extra axioms and premises preserves `HilbertDeriv`. -/
theorem hilbertDeriv_lift {Ax₁ Ax₂ Γ₁ Γ₂ : Set (MultiModalFormula I α)}
    (hAx : Ax₁ ⊆ Ax₂) (hΓ : Γ₁ ⊆ Γ₂) {A : MultiModalFormula I α}
    (hd : HilbertDeriv Ax₁ Γ₁ A) : HilbertDeriv Ax₂ Γ₂ A := by
  induction hd with
  | prem hA => exact .prem (hΓ hA)
  | extra hA => exact .extra (hAx hA)
  | ax1 A B => exact .ax1 A B
  | ax2 A B C => exact .ax2 A B C
  | ax3 A B => exact .ax3 A B
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Monotonicity of `HilbertDeriv Ax` in the premise set `Γ`. -/
theorem hilbertDeriv_mono {Ax Γ Δ : Set (MultiModalFormula I α)} (h : Γ ⊆ Δ)
    {A : MultiModalFormula I α} (hd : HilbertDeriv Ax Γ A) : HilbertDeriv Ax Δ A :=
  hilbertDeriv_lift Set.Subset.rfl h hd

private lemma hilbertDeriv_cut {Ax Γ Δ : Set (MultiModalFormula I α)} {A : MultiModalFormula I α}
    (hΔ : ∀ B ∈ Δ, HilbertDeriv Ax Γ B) (hd : HilbertDeriv Ax Δ A) :
    HilbertDeriv Ax Γ A := by
  induction hd with
  | prem hA => exact hΔ _ hA
  | extra hA => exact .extra hA
  | ax1 A B => exact .ax1 A B
  | ax2 A B C => exact .ax2 A B C
  | ax3 A B => exact .ax3 A B
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Hilbert derivability `HilbertDeriv Ax` is Tarskian for any extra axiom set `Ax`. -/
theorem isTarskian_hilbertDeriv (Ax : Set (MultiModalFormula I α)) :
    IsTarskian (HilbertDeriv Ax) :=
  ⟨fun _ _ h ↦ .prem h, fun _ _ _ hsub hd ↦ hilbertDeriv_mono hsub hd,
   fun _ _ _ hΔ hd ↦ hilbertDeriv_cut hΔ hd⟩

/-- Hilbert derivability `HilbertDeriv Ax` is finitary for any extra axiom set `Ax`. -/
theorem isFinitary_hilbertDeriv (Ax : Set (MultiModalFormula I α)) :
    IsFinitary (HilbertDeriv Ax) := by
  classical
  intro Γ A h
  induction h with
  | @prem A' hA =>
    refine ⟨{A'}, ?_, .prem (by simp)⟩
    rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.mpr hA
  | extra hA => exact ⟨∅, by simp, .extra hA⟩
  | ax1 X Y => exact ⟨∅, by simp, .ax1 X Y⟩
  | ax2 X Y Z => exact ⟨∅, by simp, .ax2 X Y Z⟩
  | ax3 X Y => exact ⟨∅, by simp, .ax3 X Y⟩
  | mp _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, hΔ₁, hd₁⟩ := ih₁
    obtain ⟨Δ₂, hΔ₂, hd₂⟩ := ih₂
    refine ⟨Δ₁ ∪ Δ₂, ?_, .mp (hilbertDeriv_mono ?_ hd₁) (hilbertDeriv_mono ?_ hd₂)⟩
    · rw [Finset.coe_union]; exact Set.union_subset hΔ₁ hΔ₂
    · rw [Finset.coe_union]; exact Set.subset_union_left
    · rw [Finset.coe_union]; exact Set.subset_union_right

private lemma hilbertDeriv_map_endo {Ax : Set (MultiModalFormula I α)}
    {ρ : MultiModalFormula I α → MultiModalFormula I α} (hρ : MultiModalFormula.IsSubstEndo ρ)
    (hAx : ∀ A ∈ Ax, ρ A ∈ Ax) {Γ : Set (MultiModalFormula I α)} {A : MultiModalFormula I α}
    (hd : HilbertDeriv Ax Γ A) : HilbertDeriv Ax (ρ '' Γ) (ρ A) := by
  induction hd with
  | prem hA => exact .prem (Set.mem_image_of_mem ρ hA)
  | extra hA => exact .extra (hAx _ hA)
  | ax1 X Y => rw [hρ.2.1, hρ.2.1]; exact .ax1 (ρ X) (ρ Y)
  | ax2 X Y Z => simp only [hρ.2.1]; exact .ax2 (ρ X) (ρ Y) (ρ Z)
  | ax3 X Y => simp only [hρ.2.1, hρ.1]; exact .ax3 (ρ X) (ρ Y)
  | mp _ _ ih₁ ih₂ => rw [hρ.2.1] at ih₁; exact .mp ih₁ ih₂

/-- If `Ax` is closed under substitution endomorphisms, `HilbertDeriv Ax` is structural under
`{ρ | MultiModalFormula.IsSubstEndo ρ}`. -/
theorem isStructural_hilbertDeriv {Ax : Set (MultiModalFormula I α)}
    (hAx : ∀ ρ, MultiModalFormula.IsSubstEndo ρ → ∀ A ∈ Ax, ρ A ∈ Ax) :
    IsStructural
      {ρ : MultiModalFormula I α → MultiModalFormula I α | MultiModalFormula.IsSubstEndo ρ}
      (HilbertDeriv Ax) :=
  fun ρ hρ _ _ hd ↦ hilbertDeriv_map_endo hρ (hAx ρ hρ) hd

/-- If `Ax` is closed under `subst σ`, `HilbertDeriv Ax` is structural under
`Set.range MultiModalFormula.subst`. -/
theorem isStructural_hilbertDeriv_subst {Ax : Set (MultiModalFormula I α)}
    (hAx : ∀ σ, ∀ A ∈ Ax, MultiModalFormula.subst σ A ∈ Ax) :
    IsStructural
      (Set.range (MultiModalFormula.subst :
        (α → MultiModalFormula I α) → MultiModalFormula I α → MultiModalFormula I α))
      (HilbertDeriv Ax) :=
  fun _ ⟨σ, hσ⟩ _ _ hd ↦
    hσ ▸ hilbertDeriv_map_endo (MultiModalFormula.isSubstEndo_subst σ) (hAx σ) hd

/-- If `Ax` is closed under substitution endomorphisms, `swapRNVals Ax` is closed under
substitution endomorphisms. -/
theorem isValClosedUnder_swapRNVals {Ax : Set (MultiModalFormula I α)}
    (hAx : ∀ ρ, MultiModalFormula.IsSubstEndo ρ → ∀ A ∈ Ax, ρ A ∈ Ax) :
    IsValClosedUnder
      {ρ : MultiModalFormula I α → MultiModalFormula I α | MultiModalFormula.IsSubstEndo ρ}
      (swapRNVals Ax) :=
  fun _ hv ρ hρ ↦ ⟨isNMatrixVal_comp_endo hv.1 hρ, fun A hA ↦ hv.2 (ρ A) (hAx ρ hρ A hA)⟩

/-- If `Ax` is closed under `subst σ`, `swapRNVals Ax` is closed under
`Set.range MultiModalFormula.subst`. -/
theorem isValClosedUnder_swapRNVals_subst {Ax : Set (MultiModalFormula I α)}
    (hAx : ∀ σ, ∀ A ∈ Ax, MultiModalFormula.subst σ A ∈ Ax) :
    IsValClosedUnder
      (Set.range (MultiModalFormula.subst :
        (α → MultiModalFormula I α) → MultiModalFormula I α → MultiModalFormula I α))
      (swapRNVals Ax) :=
  fun _ hv _ ⟨σ, hσ⟩ ↦
    ⟨hσ ▸ isNMatrixVal_comp_subst hv.1 σ, fun A hA ↦ hσ ▸ hv.2 _ (hAx σ A hA)⟩

/-- Classical identity implication `A → A` is derivable in `HilbertDeriv Ax Γ`. -/
theorem hilbertDeriv_self_imp {Ax Γ : Set (MultiModalFormula I α)}
    (A : MultiModalFormula I α) : HilbertDeriv Ax Γ (.imp A A) :=
  .mp (.mp (.ax2 A (.imp A A) A) (.ax1 A (.imp A A))) (.ax1 A A)

/-- **Deduction theorem** for `HilbertDeriv`. -/
theorem hilbertDeriv_imp_iff {Ax Γ : Set (MultiModalFormula I α)}
    {A B : MultiModalFormula I α} :
    HilbertDeriv Ax Γ (.imp A B) ↔ HilbertDeriv Ax (insert A Γ) B := by
  constructor
  · intro h
    exact .mp (hilbertDeriv_mono (Set.subset_insert A Γ) h) (.prem (Set.mem_insert A Γ))
  · intro h
    induction h with
    | prem hX =>
      rcases Set.mem_insert_iff.mp hX with rfl | hXΓ
      · exact hilbertDeriv_self_imp _
      · exact .mp (.ax1 _ A) (.prem hXΓ)
    | extra hX => exact .mp (.ax1 _ A) (.extra hX)
    | ax1 X Y => exact .mp (.ax1 _ A) (.ax1 X Y)
    | ax2 X Y Z => exact .mp (.ax1 _ A) (.ax2 X Y Z)
    | ax3 X Y => exact .mp (.ax1 _ A) (.ax3 X Y)
    | mp _ _ ih₁ ih₂ => exact .mp (.mp (.ax2 A _ _) ih₁) ih₂

/-- **Ex falso quodlibet**: `¬A → (A → B)` is derivable in `HilbertDeriv Ax Γ`. -/
theorem hilbertDeriv_efq {Ax Γ : Set (MultiModalFormula I α)}
    (A B : MultiModalFormula I α) : HilbertDeriv Ax Γ (.imp (.neg A) (.imp A B)) := by
  rw [hilbertDeriv_imp_iff, hilbertDeriv_imp_iff]
  have hnotA : HilbertDeriv Ax (insert A (insert (.neg A) Γ)) (.neg A) :=
    .prem (Set.mem_insert_of_mem A (Set.mem_insert (.neg A) Γ))
  have hA : HilbertDeriv Ax (insert A (insert (.neg A) Γ)) A := .prem (Set.mem_insert A _)
  exact .mp (.mp (.ax3 A B) (.mp (.ax1 (.neg A) (.neg B)) hnotA)) hA

/-- **Double negation elimination**: `¬¬A → A` is derivable in `HilbertDeriv Ax Γ`. -/
theorem hilbertDeriv_dne {Ax Γ : Set (MultiModalFormula I α)}
    (A : MultiModalFormula I α) : HilbertDeriv Ax Γ (.imp (.neg (.neg A)) A) := by
  rw [hilbertDeriv_imp_iff]
  have hnnA : HilbertDeriv Ax (insert (.neg (.neg A)) Γ) (.neg (.neg A)) :=
    .prem (Set.mem_insert (.neg (.neg A)) Γ)
  have hstep : HilbertDeriv Ax (insert (.neg (.neg A)) Γ) (.imp (.neg A) (.neg (.neg (.neg A)))) :=
    .mp (hilbertDeriv_efq (.neg A) (.neg (.neg (.neg A)))) hnnA
  exact .mp (.mp (.ax3 (.neg (.neg A)) A) hstep) hnnA

/-- **Double negation introduction**: `A → ¬¬A` is derivable in `HilbertDeriv Ax Γ`. -/
theorem hilbertDeriv_dni {Ax Γ : Set (MultiModalFormula I α)}
    (A : MultiModalFormula I α) : HilbertDeriv Ax Γ (.imp A (.neg (.neg A))) :=
  .mp (.ax3 A (.neg (.neg A))) (hilbertDeriv_dne (.neg A))

/-- **Contraposition**: `(A → B) → (¬B → ¬A)` is derivable in `HilbertDeriv Ax Γ`. -/
theorem hilbertDeriv_contrapositive {Ax Γ : Set (MultiModalFormula I α)}
    (A B : MultiModalFormula I α) :
    HilbertDeriv Ax Γ (.imp (.imp A B) (.imp (.neg B) (.neg A))) := by
  rw [hilbertDeriv_imp_iff]
  have hAB : HilbertDeriv Ax (insert (.imp A B) Γ) (.imp A B) :=
    .prem (Set.mem_insert (.imp A B) Γ)
  have hnn : HilbertDeriv Ax (insert (.imp A B) Γ) (.imp (.neg (.neg A)) (.neg (.neg B))) := by
    rw [hilbertDeriv_imp_iff]
    have hnnA : HilbertDeriv Ax (insert (.neg (.neg A)) (insert (.imp A B) Γ)) (.neg (.neg A)) :=
      .prem (Set.mem_insert _ _)
    have hAB' : HilbertDeriv Ax (insert (.neg (.neg A)) (insert (.imp A B) Γ)) (.imp A B) :=
      hilbertDeriv_mono (Set.subset_insert _ _) hAB
    exact .mp (hilbertDeriv_dni B) (.mp hAB' (.mp (hilbertDeriv_dne A) hnnA))
  exact .mp (.ax3 (.neg B) (.neg A)) hnn

private lemma hilbertDeriv_clavius {Ax Γ : Set (MultiModalFormula I α)}
    (A : MultiModalFormula I α) : HilbertDeriv Ax Γ (.imp (.imp (.neg A) A) A) := by
  rw [hilbertDeriv_imp_iff]
  let T := MultiModalFormula.imp A A
  have hT : HilbertDeriv Ax (insert (.imp (.neg A) A) Γ) T := hilbertDeriv_self_imp A
  have himp : HilbertDeriv Ax (insert (.imp (.neg A) A) Γ) (.imp (.neg A) (.neg T)) := by
    rw [hilbertDeriv_imp_iff]
    have hnA : HilbertDeriv Ax (insert (.neg A) (insert (.imp (.neg A) A) Γ)) (.neg A) :=
      .prem (Set.mem_insert _ _)
    have h_nAA :
        HilbertDeriv Ax (insert (.neg A) (insert (.imp (.neg A) A) Γ)) (.imp (.neg A) A) :=
      .prem (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    exact .mp (.mp (hilbertDeriv_efq A (.neg T)) hnA) (.mp h_nAA hnA)
  exact .mp (.mp (.ax3 T A) himp) hT

private lemma hilbertDeriv_by_cases {Ax Γ : Set (MultiModalFormula I α)}
    {A B : MultiModalFormula I α}
    (h1 : HilbertDeriv Ax (insert A Γ) B) (h2 : HilbertDeriv Ax (insert (.neg A) Γ) B) :
    HilbertDeriv Ax Γ B := by
  have hAB : HilbertDeriv Ax Γ (.imp A B) := hilbertDeriv_imp_iff.mpr h1
  have hnAB : HilbertDeriv Ax Γ (.imp (.neg A) B) := hilbertDeriv_imp_iff.mpr h2
  have hnBA : HilbertDeriv Ax Γ (.imp (.neg B) (.neg A)) :=
    .mp (hilbertDeriv_contrapositive A B) hAB
  have hnBB : HilbertDeriv Ax Γ (.imp (.neg B) B) := by
    rw [hilbertDeriv_imp_iff]
    have hnB : HilbertDeriv Ax (insert (.neg B) Γ) (.neg B) := .prem (Set.mem_insert _ _)
    exact .mp (hilbertDeriv_mono (Set.subset_insert _ _) hnAB)
      (.mp (hilbertDeriv_mono (Set.subset_insert _ _) hnBA) hnB)
  exact .mp (hilbertDeriv_clavius B) hnBB

/-- Every extra axiom in `Ax` belongs to every $A$-saturated set under `HilbertDeriv Ax`. -/
theorem IsSaturated.extra_mem {Ax : Set (MultiModalFormula I α)}
    {A B : MultiModalFormula I α} {Δ : Set (MultiModalFormula I α)}
    (hΔ : IsSaturated (HilbertDeriv Ax) A Δ) (hB : B ∈ Ax) : B ∈ Δ :=
  (hΔ.isClosedTheory (isTarskian_hilbertDeriv Ax) B).mp (.extra hB)

/-- Negation completeness for $A$-saturated sets under `HilbertDeriv Ax`: `(.neg B) ∈ Δ ↔ B ∉ Δ`.
-/
theorem IsSaturated.neg_mem_iff {Ax : Set (MultiModalFormula I α)}
    {A B : MultiModalFormula I α} {Δ : Set (MultiModalFormula I α)}
    (hΔ : IsSaturated (HilbertDeriv Ax) A Δ) : .neg B ∈ Δ ↔ B ∉ Δ := by
  constructor
  · intro hnB hB
    exact hΔ.1 (.mp (.mp (hilbertDeriv_efq B A) (.prem hnB)) (.prem hB))
  · intro hB
    by_contra hnB
    exact hΔ.1 (hilbertDeriv_by_cases (hΔ.2 B hB) (hΔ.2 (.neg B) hnB))

/-- Implication completeness for $A$-saturated sets under `HilbertDeriv Ax`. -/
theorem IsSaturated.imp_mem_iff {Ax : Set (MultiModalFormula I α)}
    {A B C : MultiModalFormula I α} {Δ : Set (MultiModalFormula I α)}
    (hΔ : IsSaturated (HilbertDeriv Ax) A Δ) : .imp B C ∈ Δ ↔ (B ∈ Δ → C ∈ Δ) := by
  have hclosed := hΔ.isClosedTheory (isTarskian_hilbertDeriv Ax)
  constructor
  · intro hBC hB
    exact (hclosed C).mp (.mp (.prem hBC) (.prem hB))
  · intro h
    by_cases hB : B ∈ Δ
    · exact (hclosed (.imp B C)).mp (.mp (.ax1 C B) (.prem (h hB)))
    · have hnB : .neg B ∈ Δ := hΔ.neg_mem_iff.mpr hB
      exact (hclosed (.imp B C)).mp (.mp (hilbertDeriv_efq B C) (.prem hnB))

/-- Every $A$-saturated set `Δ` under `HilbertDeriv Ax` induces a swap RNmatrix valuation
`v ∈ swapRNVals Ax` matching membership in `Δ`. -/
theorem IsSaturated.exists_swapRNVal {Ax : Set (MultiModalFormula I α)}
    {A : MultiModalFormula I α} {Δ : Set (MultiModalFormula I α)}
    (hΔ : IsSaturated (HilbertDeriv Ax) A Δ) :
    ∃ v ∈ swapRNVals Ax, ∀ B, v B ∈ swapDesignated ↔ B ∈ Δ := by
  classical
  let f : MultiModalFormula I α → Bool := fun B ↦ decide (B ∈ Δ)
  refine ⟨swapValOfFst f, ⟨isNMatrixVal_swapValOfFst ?_ ?_, fun B hB ↦ ?_⟩, fun B ↦ ?_⟩
  · intro B; by_cases hB : B ∈ Δ <;> simp [f, hB, hΔ.neg_mem_iff]
  · intro B C; by_cases hB : B ∈ Δ <;> by_cases hC : C ∈ Δ <;> simp [f, hB, hC, hΔ.imp_mem_iff]
  · simpa [f] using hΔ.extra_mem hB
  · simp [f]

private lemma hilbertDeriv_sound_swapRN {Ax Γ : Set (MultiModalFormula I α)}
    {A : MultiModalFormula I α} (hd : HilbertDeriv Ax Γ A) :
    SemConsequence swapDesignated (swapRNVals Ax) Γ A := by
  intro v hv hvΓ
  have hneg : ∀ X, (v (.neg X)).1 = !(v X).1 := fun X ↦ hv.1.neg X
  have himp : ∀ X Y, (v (.imp X Y)).1 = (!(v X).1 || (v Y).1) := fun X Y ↦ hv.1.imp X Y
  induction hd with
  | prem h => exact hvΓ _ h
  | extra h => exact hv.2 _ h
  | ax1 X Y => simp only [mem_swapDesignated_iff, himp]; cases (v X).1 <;> cases (v Y).1 <;> rfl
  | ax2 X Y Z =>
    simp only [mem_swapDesignated_iff, himp]
    cases (v X).1 <;> cases (v Y).1 <;> cases (v Z).1 <;> rfl
  | ax3 X Y =>
    simp only [mem_swapDesignated_iff, himp, hneg]; cases (v X).1 <;> cases (v Y).1 <;> rfl
  | @mp X Y _ _ ih₁ ih₂ =>
    simp only [mem_swapDesignated_iff] at ih₁ ih₂ ⊢
    rw [himp X Y] at ih₁
    cases hX : (v X).1
    · rw [hX] at ih₂; cases ih₂
    · rw [hX] at ih₁; simpa using ih₁

/-- **Soundness and strong completeness** of `HilbertDeriv Ax` with respect to `swapRNVals Ax`.
-/
theorem hilbertDeriv_iff_semConsequence_swapRN {Ax Γ : Set (MultiModalFormula I α)}
    {A : MultiModalFormula I α} :
    HilbertDeriv Ax Γ A ↔ SemConsequence swapDesignated (swapRNVals Ax) Γ A := by
  refine ⟨hilbertDeriv_sound_swapRN, fun hsem ↦ ?_⟩
  by_contra hnot
  obtain ⟨Δ, hΓΔ, hΔ⟩ :=
    exists_isSaturated_superset (isTarskian_hilbertDeriv Ax) (isFinitary_hilbertDeriv Ax) hnot
  obtain ⟨v, hv, hvΔ⟩ := hΔ.exists_swapRNVal
  have hvΓ : SatisfiesSet swapDesignated v Γ := fun B hB ↦ (hvΔ B).mpr (hΓΔ hB)
  exact hΔ.1 (.prem ((hvΔ A).mp (hsem v hv hvΓ)))

/-- Soundness and strong completeness for `HilbertDeriv ∅` with respect to the unrestricted swap
Nmatrix valuation family `{v | IsNMatrixVal swapNeg swapImp swapMod v}`. -/
theorem hilbertDeriv_empty_iff_semConsequence_swap {Γ : Set (MultiModalFormula I α)}
    {A : MultiModalFormula I α} :
    HilbertDeriv (∅ : Set (MultiModalFormula I α)) Γ A ↔
      SemConsequence swapDesignated
        {v : MultiModalFormula I α → Bool × (I → Bool) | IsNMatrixVal swapNeg swapImp swapMod v}
        Γ A := by
  have hswap :
      swapRNVals (∅ : Set (MultiModalFormula I α)) =
        {v : MultiModalFormula I α → Bool × (I → Bool) |
          IsNMatrixVal swapNeg swapImp swapMod v} := by
    ext v; simp [mem_swapRNVals_iff]
  rw [← hswap]
  exact hilbertDeriv_iff_semConsequence_swapRN

end HilbertCalculus

end PaperLib.Logic.NonDeterministic
