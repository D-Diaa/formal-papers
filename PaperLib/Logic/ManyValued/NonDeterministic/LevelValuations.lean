module

public import Mathlib.Order.SetNotation
public import PaperLib.Logic.ManyValued.NonDeterministic.Basic

import Mathlib.Data.Finset.Dedup

/-!
# Kearns Level Valuations and Theorem-Level Necessitation

Multimodal Kearns descending level hierarchies `kearnsLevel` and limit families `kearnsLimit`,
the multimodal theorem calculus `GlobalTheorem` with necessitation across all modal indices
`i : I`, its associated local implication-chain syntactic and semantic consequence relations
`GlobalConsequence` and `GlobalSemConsequence` (where necessitation applies only to theorems,
not arbitrary premises, so the deduction theorem holds and consequence coincides with pointwise
`SemConsequence` over `kearnsLimit`), three-way soundness and completeness
(`GlobalConsequence` ↔ `GlobalSemConsequence` ↔ `SemConsequence`), Tarskianity and structurality
of the limit semantics, and strict level descent at every finite step `m → m + 1`.

All declarations live in the shared namespace `PaperLib.Logic.NonDeterministic`.

## Main definitions

- `PaperLib.Logic.NonDeterministic.kearnsLevel`, `PaperLib.Logic.NonDeterministic.kearnsLimit`:
  Kearns descending level valuations and their limit family.
- `PaperLib.Logic.NonDeterministic.GlobalTheorem`, `PaperLib.Logic.NonDeterministic.impChain`,
  `PaperLib.Logic.NonDeterministic.GlobalConsequence`,
  `PaperLib.Logic.NonDeterministic.GlobalSemConsequence`: multimodal Hilbert theorems with
  necessitation and the induced local implication-chain syntactic and semantic consequence
  relations.

## Main results

- `PaperLib.Logic.NonDeterministic.kearnsLevel_antitone`,
  `PaperLib.Logic.NonDeterministic.kearnsLimit_subset`,
  `PaperLib.Logic.NonDeterministic.isValClosedUnder_kearnsLevel`,
  `PaperLib.Logic.NonDeterministic.isValClosedUnder_kearnsLimit`: antitonicity and substitution
  closure along the Kearns hierarchy.
- `PaperLib.Logic.NonDeterministic.kearnsLimit_eq_models_globalTheorem`,
  `PaperLib.Logic.NonDeterministic.kearnsLimit_eq_swapRNVals_globalTheorem`: identification of the
  Kearns limit family via theorems of `GlobalTheorem`.
- `PaperLib.Logic.NonDeterministic.globalTheorem_iff_valid_kearnsLimit`,
  `PaperLib.Logic.NonDeterministic.globalConsequence_iff_globalSemConsequence_kearnsLimit`,
  `PaperLib.Logic.NonDeterministic.globalSemConsequence_kearnsLimit_iff_semConsequence`,
  `PaperLib.Logic.NonDeterministic.globalConsequence_iff_semConsequence_kearnsLimit`: three-way
  soundness and completeness for local consequence under theorem-level necessitation.
- `PaperLib.Logic.NonDeterministic.exists_mem_kearnsLevel_not_mem_succ`,
  `PaperLib.Logic.NonDeterministic.kearnsLevel_succ_ssubset`,
  `PaperLib.Logic.NonDeterministic.exists_mem_kearnsLevel_zero_not_mem_one`: strict finite-step
  level descent.

## References

* J. T. Kearns, *Modal semantics without possible worlds*, Journal of Symbolic Logic 46 (1981),
  77–86, doi:10.2307/2273259.
* H. Omori and D. Skurt, *More modal semantics without possible worlds*, IfCoLog Journal of Logics
  and their Applications 3 (2016), no. 5, 815–846.
* M. E. Coniglio, L. Fariñas del Cerro, and N. M. Peron, *Finite non-deterministic semantics for
  some modal systems*, Journal of Applied Non-Classical Logics 25 (2015), 20–45,
  doi:10.1080/11663081.2015.1011543.
* M. E. Coniglio, L. Fariñas del Cerro, and N. M. Peron, *Modal logic with non-deterministic
  semantics: Part I—Propositional case*, Logic Journal of the IGPL 28 (2020), 281–315,
  doi:10.1093/jigpal/jzz027.
-/

public section

namespace PaperLib.Logic.NonDeterministic

universe u v

section KearnsHierarchy
variable {I : Type u} {α : Type v}

/-- The $m$-th **Kearns level** `kearnsLevel ℱ m` starting from a valuation family `ℱ`,
filtering simultaneously over all modal indices `i : I`. -/
def kearnsLevel (ℱ : Set (MultiModalFormula I α → Bool × (I → Bool))) :
    ℕ → Set (MultiModalFormula I α → Bool × (I → Bool))
  | 0 => ℱ
  | m + 1 =>
    {v ∈ kearnsLevel ℱ m |
      ∀ B, (∀ w ∈ kearnsLevel ℱ m, (w B).1 = true) → ∀ i : I, (v B).2 i = true}

/-- Structural match expansion of `kearnsLevel`. -/
lemma kearnsLevel_def (ℱ : Set (MultiModalFormula I α → Bool × (I → Bool))) (m : ℕ) :
    kearnsLevel ℱ m = match m with
      | 0 => ℱ
      | n + 1 => {v ∈ kearnsLevel ℱ n |
          ∀ B, (∀ w ∈ kearnsLevel ℱ n, (w B).1 = true) → ∀ i : I, (v B).2 i = true} := by
  cases m <;> rfl

/-- Base clause of `kearnsLevel`: level `0` equals `ℱ`. -/
@[simp, grind =] theorem kearnsLevel_zero
    (ℱ : Set (MultiModalFormula I α → Bool × (I → Bool))) : kearnsLevel ℱ 0 = ℱ := by rfl

/-- Successor clause of `kearnsLevel`. -/
@[simp, grind =] theorem kearnsLevel_succ
    (ℱ : Set (MultiModalFormula I α → Bool × (I → Bool))) (m : ℕ) :
    kearnsLevel ℱ (m + 1) =
      {v ∈ kearnsLevel ℱ m |
        ∀ B, (∀ w ∈ kearnsLevel ℱ m, (w B).1 = true) → ∀ i : I, (v B).2 i = true} := by rfl

/-- The **Kearns limit** valuation family `kearnsLimit ℱ := ⋂ m, kearnsLevel ℱ m`. -/
def kearnsLimit (ℱ : Set (MultiModalFormula I α → Bool × (I → Bool))) :
    Set (MultiModalFormula I α → Bool × (I → Bool)) := ⋂ m, kearnsLevel ℱ m

/-- Definitional expansion of `kearnsLimit`. -/
lemma kearnsLimit_def (ℱ : Set (MultiModalFormula I α → Bool × (I → Bool))) :
    kearnsLimit ℱ = ⋂ m, kearnsLevel ℱ m := by rfl

/-- Membership characterization for `kearnsLimit`. -/
theorem mem_kearnsLimit_iff
    {ℱ : Set (MultiModalFormula I α → Bool × (I → Bool))}
    {v : MultiModalFormula I α → Bool × (I → Bool)} :
    v ∈ kearnsLimit ℱ ↔ ∀ m, v ∈ kearnsLevel ℱ m := Set.mem_iInter

/-- Successor inclusion `kearnsLevel ℱ (m + 1) ⊆ kearnsLevel ℱ m`. -/
theorem kearnsLevel_succ_subset (ℱ : Set (MultiModalFormula I α → Bool × (I → Bool))) (m : ℕ) :
    kearnsLevel ℱ (m + 1) ⊆ kearnsLevel ℱ m :=
  fun _ hv ↦ hv.1

/-- The Kearns level sequence `kearnsLevel ℱ` is antitone in `ℕ`. -/
theorem kearnsLevel_antitone (ℱ : Set (MultiModalFormula I α → Bool × (I → Bool))) :
    Antitone (kearnsLevel ℱ) := by
  intro m n hmn
  induction hmn with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact fun _ hv ↦ ih hv.1

/-- The Kearns limit is a subset of every finite level `kearnsLevel ℱ m`. -/
theorem kearnsLimit_subset (ℱ : Set (MultiModalFormula I α → Bool × (I → Bool)))
    (m : ℕ) : kearnsLimit ℱ ⊆ kearnsLevel ℱ m :=
  fun _ hv ↦ (mem_kearnsLimit_iff.mp hv) m

/-- Every Kearns level `kearnsLevel ℱ m` inherits closure under `Subs` from `ℱ`. -/
theorem isValClosedUnder_kearnsLevel
    {Subs : Set (MultiModalFormula I α → MultiModalFormula I α)}
    {ℱ : Set (MultiModalFormula I α → Bool × (I → Bool))}
    (hℱ : IsValClosedUnder Subs ℱ) (m : ℕ) :
    IsValClosedUnder Subs (kearnsLevel ℱ m) := by
  induction m with
  | zero => simpa using hℱ
  | succ m ih =>
    rw [isValClosedUnder_iff] at ih ⊢
    intro v hv ρ hρ
    refine ⟨ih v hv.1 ρ hρ, fun B hB i ↦ ?_⟩
    exact hv.2 (ρ B) (fun w hw ↦ hB (w ∘ ρ) (ih w hw ρ hρ)) i

/-- The Kearns limit `kearnsLimit ℱ` inherits closure under `Subs` from `ℱ`. -/
theorem isValClosedUnder_kearnsLimit
    {Subs : Set (MultiModalFormula I α → MultiModalFormula I α)}
    {ℱ : Set (MultiModalFormula I α → Bool × (I → Bool))}
    (hℱ : IsValClosedUnder Subs ℱ) :
    IsValClosedUnder Subs (kearnsLimit ℱ) :=
  isValClosedUnder_iff.mpr fun v hv ρ hρ ↦
    mem_kearnsLimit_iff.mpr fun m ↦
      isValClosedUnder_iff.mp (isValClosedUnder_kearnsLevel hℱ m) v
        (mem_kearnsLimit_iff.mp hv m) ρ hρ

/-- Modal theorems `GlobalTheorem Ax A` generated by extra axioms `Ax`, classical axioms `ax1`,
`ax2`, `ax3`, modus ponens `mp`, and the necessitation rule `nec` for all `i : I`. -/
inductive GlobalTheorem (Ax : Set (MultiModalFormula I α)) :
    MultiModalFormula I α → Prop where
  /-- Any extra axiom `A ∈ Ax` is a theorem. -/
  | extra {A : MultiModalFormula I α} (h : A ∈ Ax) : GlobalTheorem Ax A
  /-- Classical axiom schema 1: `A → (B → A)`. -/
  | ax1 (A B : MultiModalFormula I α) : GlobalTheorem Ax (.imp A (.imp B A))
  /-- Classical axiom schema 2: `(A → (B → C)) → ((A → B) → (A → C))`. -/
  | ax2 (A B C : MultiModalFormula I α) :
      GlobalTheorem Ax (.imp (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C)))
  /-- Classical axiom schema 3: `(¬B → ¬A) → (A → B)`. -/
  | ax3 (A B : MultiModalFormula I α) :
      GlobalTheorem Ax (.imp (.imp (.neg B) (.neg A)) (.imp A B))
  /-- Modus ponens: from `A → B` and `A`, infer `B`. -/
  | mp {A B : MultiModalFormula I α} :
      GlobalTheorem Ax (.imp A B) → GlobalTheorem Ax A → GlobalTheorem Ax B
  /-- Necessitation rule: from `A`, infer `□_i A` for any modality `i : I`. -/
  | nec (i : I) {A : MultiModalFormula I α} :
      GlobalTheorem Ax A → GlobalTheorem Ax (.mod i A)

/-- Right-nested implication chain `impChain [B₁, ..., Bₙ] A = B₁ → ... → Bₙ → A`. -/
def impChain (l : List (MultiModalFormula I α)) (A : MultiModalFormula I α) :
    MultiModalFormula I α := l.foldr .imp A

/-- Definitional expansion of `impChain`. -/
lemma impChain_def (l : List (MultiModalFormula I α)) (A : MultiModalFormula I α) :
    impChain l A = l.foldr .imp A := by rfl

/-- Empty implication chain `impChain [] A` equals `A`. -/
@[simp, grind =] theorem impChain_nil (A : MultiModalFormula I α) : impChain [] A = A := by rfl

/-- Cons clause for `impChain`. -/
@[simp, grind =] theorem impChain_cons (B : MultiModalFormula I α)
    (l : List (MultiModalFormula I α)) (A : MultiModalFormula I α) :
    impChain (B :: l) A = .imp B (impChain l A) := by rfl

/-- Local (implication-chain) syntactic consequence `GlobalConsequence Ax Γ A` relative to
`GlobalTheorem Ax`: `A` follows from finitely many premises in `Γ` via a `GlobalTheorem Ax`
implication chain. Note that necessitation applies only to theorems, not to premises in `Γ`. -/
def GlobalConsequence (Ax : Set (MultiModalFormula I α))
    (Γ : Set (MultiModalFormula I α)) (A : MultiModalFormula I α) : Prop :=
  ∃ l : List (MultiModalFormula I α), (∀ B ∈ l, B ∈ Γ) ∧ GlobalTheorem Ax (impChain l A)

/-- Definitional expansion of `GlobalConsequence`. -/
lemma globalConsequence_def (Ax : Set (MultiModalFormula I α))
    (Γ : Set (MultiModalFormula I α)) (A : MultiModalFormula I α) :
    GlobalConsequence Ax Γ A = (∃ l : List (MultiModalFormula I α),
      (∀ B ∈ l, B ∈ Γ) ∧ GlobalTheorem Ax (impChain l A)) := by rfl

/-- Characterization of `GlobalConsequence`. -/
theorem globalConsequence_iff {Ax : Set (MultiModalFormula I α)}
    {Γ : Set (MultiModalFormula I α)} {A : MultiModalFormula I α} :
    GlobalConsequence Ax Γ A ↔
      ∃ l : List (MultiModalFormula I α), (∀ B ∈ l, B ∈ Γ) ∧ GlobalTheorem Ax (impChain l A) :=
  Iff.rfl

/-- Implication-chain semantic consequence `GlobalSemConsequence ℱ Γ A`: there exists a finite
list of premises in `Γ` whose implication chain to `A` is valid across all valuations in `ℱ`.
For `ℱ = kearnsLimit (swapRNVals Ax)`, this coincides with local pointwise `SemConsequence`. -/
def GlobalSemConsequence (ℱ : Set (MultiModalFormula I α → Bool × (I → Bool)))
    (Γ : Set (MultiModalFormula I α)) (A : MultiModalFormula I α) : Prop :=
  ∃ l : List (MultiModalFormula I α),
    (∀ B ∈ l, B ∈ Γ) ∧ ∀ v ∈ ℱ, (v (impChain l A)).1 = true

/-- Definitional expansion of `GlobalSemConsequence`. -/
lemma globalSemConsequence_def (ℱ : Set (MultiModalFormula I α → Bool × (I → Bool)))
    (Γ : Set (MultiModalFormula I α)) (A : MultiModalFormula I α) :
    GlobalSemConsequence ℱ Γ A = (∃ l : List (MultiModalFormula I α),
      (∀ B ∈ l, B ∈ Γ) ∧ ∀ v ∈ ℱ, (v (impChain l A)).1 = true) := by rfl

/-- Characterization of `GlobalSemConsequence`. -/
theorem globalSemConsequence_iff
    {ℱ : Set (MultiModalFormula I α → Bool × (I → Bool))}
    {Γ : Set (MultiModalFormula I α)} {A : MultiModalFormula I α} :
    GlobalSemConsequence ℱ Γ A ↔ ∃ l : List (MultiModalFormula I α),
      (∀ B ∈ l, B ∈ Γ) ∧ ∀ v ∈ ℱ, (v (impChain l A)).1 = true := Iff.rfl

private def kearnsAxioms (Ax : Set (MultiModalFormula I α)) :
    ℕ → Set (MultiModalFormula I α)
  | 0 => Ax
  | m + 1 => kearnsAxioms Ax m ∪
      {C | ∃ B i, HilbertDeriv (kearnsAxioms Ax m) ∅ B ∧ C = .mod i B}

private lemma kearnsAxioms_mono {Ax : Set (MultiModalFormula I α)} {m n : ℕ}
    (hmn : m ≤ n) : kearnsAxioms Ax m ⊆ kearnsAxioms Ax n := by
  induction hmn with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact fun _ h ↦ Or.inl (ih h)

private lemma kearnsLevel_eq_swapRNVals (Ax : Set (MultiModalFormula I α)) (m : ℕ) :
    kearnsLevel (swapRNVals Ax) m = swapRNVals (kearnsAxioms Ax m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext v
    rw [kearnsLevel_succ, ih]
    simp only [Set.mem_ofPred_eq, mem_swapRNVals_iff, mem_swapDesignated_iff]
    constructor
    · rintro ⟨⟨hvN, hvAx⟩, hnec⟩
      refine ⟨hvN, fun C hC ↦ ?_⟩
      rcases hC with hC | ⟨B, i, hB, rfl⟩
      · exact hvAx C hC
      · rw [mem_swapMod_iff.mp (hvN.mod i B)]
        exact hnec B (fun w hw ↦
          mem_swapDesignated_iff.mp
            (semConsequence_iff.mp (hilbertDeriv_iff_semConsequence_swapRN.mp hB)
              w (mem_swapRNVals_iff.mpr ⟨hw.1, fun A hA ↦ mem_swapDesignated_iff.mpr (hw.2 A hA)⟩)
              (satisfiesSet_empty _ _))) i
    · rintro ⟨hvN, hvAx⟩
      refine ⟨⟨hvN, fun C hC ↦ hvAx C (Or.inl hC)⟩, fun B hB i ↦ ?_⟩
      have hderiv : HilbertDeriv (kearnsAxioms Ax m) ∅ B :=
        hilbertDeriv_iff_semConsequence_swapRN.mpr
          (semConsequence_iff.mpr fun w hw _ ↦
            mem_swapDesignated_iff.mpr
              (hB w ⟨(mem_swapRNVals_iff.mp hw).1,
                fun A hA ↦ mem_swapDesignated_iff.mp ((mem_swapRNVals_iff.mp hw).2 A hA)⟩))
      rw [← mem_swapMod_iff.mp (hvN.mod i B)]
      exact hvAx (.mod i B) (Or.inr ⟨B, i, hderiv, rfl⟩)

private lemma globalTheorem_of_hilbertDeriv {Ax S : Set (MultiModalFormula I α)}
    (hS : ∀ C ∈ S, GlobalTheorem Ax C) {A : MultiModalFormula I α}
    (h : HilbertDeriv S ∅ A) : GlobalTheorem Ax A := by
  induction h with
  | prem h => exact False.elim h
  | extra h => exact hS _ h
  | ax1 X Y => exact .ax1 X Y
  | ax2 X Y Z => exact .ax2 X Y Z
  | ax3 X Y => exact .ax3 X Y
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

private lemma kearnsAxioms_subset_globalTheorem (Ax : Set (MultiModalFormula I α))
    (n : ℕ) : ∀ C ∈ kearnsAxioms Ax n, GlobalTheorem Ax C := by
  induction n with
  | zero => exact fun _ hC ↦ .extra hC
  | succ n ih =>
    rintro C (hC | ⟨B, i, hB, rfl⟩)
    · exact ih C hC
    · exact .nec i (globalTheorem_of_hilbertDeriv ih hB)

private lemma globalTheorem_iff_exists_kearnsAxioms {Ax : Set (MultiModalFormula I α)}
    {A : MultiModalFormula I α} :
    GlobalTheorem Ax A ↔ ∃ m, HilbertDeriv (kearnsAxioms Ax m) ∅ A := by
  refine ⟨fun h ↦ ?_, fun ⟨m, hm⟩ ↦
    globalTheorem_of_hilbertDeriv (kearnsAxioms_subset_globalTheorem Ax m) hm⟩
  induction h with
  | extra h => exact ⟨0, .extra h⟩
  | ax1 X Y => exact ⟨0, .ax1 X Y⟩
  | ax2 X Y Z => exact ⟨0, .ax2 X Y Z⟩
  | ax3 X Y => exact ⟨0, .ax3 X Y⟩
  | mp _ _ ih₁ ih₂ =>
    obtain ⟨m₁, hm₁⟩ := ih₁
    obtain ⟨m₂, hm₂⟩ := ih₂
    exact ⟨max m₁ m₂,
      .mp (hilbertDeriv_lift (kearnsAxioms_mono (le_max_left _ _)) Set.Subset.rfl hm₁)
        (hilbertDeriv_lift (kearnsAxioms_mono (le_max_right _ _)) Set.Subset.rfl hm₂)⟩
  | @nec i B _ ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨m + 1, .extra (Or.inr ⟨B, i, hm, rfl⟩)⟩

/-- **Kearns limit characterization**: `kearnsLimit (swapRNVals Ax)` equals the set of all swap
RNmatrix valuations for `Ax` that assign `true` in coordinate `1` to every `GlobalTheorem Ax`.
-/
theorem kearnsLimit_eq_models_globalTheorem (Ax : Set (MultiModalFormula I α)) :
    kearnsLimit (swapRNVals Ax) =
      {v ∈ swapRNVals Ax | ∀ C, GlobalTheorem Ax C → (v C).1 = true} := by
  ext v
  simp only [mem_kearnsLimit_iff, Set.mem_ofPred_eq, kearnsLevel_eq_swapRNVals,
    mem_swapRNVals_iff, mem_swapDesignated_iff]
  constructor
  · intro hv
    refine ⟨hv 0, fun C hC ↦ ?_⟩
    obtain ⟨m, hm⟩ := globalTheorem_iff_exists_kearnsAxioms.mp hC
    exact mem_swapDesignated_iff.mp
      (semConsequence_iff.mp (hilbertDeriv_iff_semConsequence_swapRN.mp hm) v
        (mem_swapRNVals_iff.mpr ⟨(hv m).1, fun A hA ↦ mem_swapDesignated_iff.mpr ((hv m).2 A hA)⟩)
        (satisfiesSet_empty _ _))
  · rintro ⟨⟨hvN, _⟩, hG⟩ m
    exact ⟨hvN, fun C hC ↦ hG C (kearnsAxioms_subset_globalTheorem Ax m C hC)⟩

/-- `kearnsLimit (swapRNVals Ax)` coincides with `swapRNVals {C | GlobalTheorem Ax C}`. -/
theorem kearnsLimit_eq_swapRNVals_globalTheorem (Ax : Set (MultiModalFormula I α)) :
    kearnsLimit (swapRNVals Ax) = swapRNVals {C | GlobalTheorem Ax C} := by
  rw [kearnsLimit_eq_models_globalTheorem]
  ext v
  simp only [Set.mem_ofPred_eq, mem_swapRNVals_iff, mem_swapDesignated_iff]
  exact ⟨fun ⟨hv, hG⟩ ↦ ⟨hv.1, hG⟩,
    fun ⟨hvN, hG⟩ ↦ ⟨⟨hvN, fun C hC ↦ hG C (.extra hC)⟩, hG⟩⟩

/-- Every Kearns level `kearnsLevel (swapRNVals Ax) m` inherits substitution closure when `Ax` is
closed under substitution endomorphisms. -/
theorem isValClosedUnder_kearnsLevel_swapRNVals {Ax : Set (MultiModalFormula I α)}
    (hAx : ∀ ρ, MultiModalFormula.IsSubstEndo ρ → ∀ A ∈ Ax, ρ A ∈ Ax) (m : ℕ) :
    IsValClosedUnder
      {ρ : MultiModalFormula I α → MultiModalFormula I α | MultiModalFormula.IsSubstEndo ρ}
      (kearnsLevel (swapRNVals Ax) m) :=
  isValClosedUnder_kearnsLevel (isValClosedUnder_swapRNVals hAx) m

/-- `kearnsLimit (swapRNVals Ax)` is closed under substitution endomorphisms when `Ax` is. -/
theorem isValClosedUnder_kearnsLimit_swapRNVals {Ax : Set (MultiModalFormula I α)}
    (hAx : ∀ ρ, MultiModalFormula.IsSubstEndo ρ → ∀ A ∈ Ax, ρ A ∈ Ax) :
    IsValClosedUnder
      {ρ : MultiModalFormula I α → MultiModalFormula I α | MultiModalFormula.IsSubstEndo ρ}
      (kearnsLimit (swapRNVals Ax)) :=
  isValClosedUnder_kearnsLimit (isValClosedUnder_swapRNVals hAx)

/-- Semantic consequence over `kearnsLimit (swapRNVals Ax)` is Tarskian. -/
theorem isTarskian_semConsequence_kearnsLimit (Ax : Set (MultiModalFormula I α)) :
    IsTarskian (SemConsequence swapDesignated (kearnsLimit (swapRNVals Ax))) :=
  isTarskian_semConsequence swapDesignated (kearnsLimit (swapRNVals Ax))

/-- Semantic consequence over `kearnsLimit (swapRNVals Ax)` is structural whenever `Ax` is
closed under substitution endomorphisms. -/
theorem isStructural_semConsequence_kearnsLimit {Ax : Set (MultiModalFormula I α)}
    (hAx : ∀ ρ, MultiModalFormula.IsSubstEndo ρ → ∀ A ∈ Ax, ρ A ∈ Ax) :
    IsStructural
      {ρ : MultiModalFormula I α → MultiModalFormula I α | MultiModalFormula.IsSubstEndo ρ}
      (SemConsequence swapDesignated (kearnsLimit (swapRNVals Ax))) :=
  isStructural_semConsequence (isValClosedUnder_kearnsLimit_swapRNVals hAx)

/-- **Kearns theorem completeness**: `A` is a theorem of `GlobalTheorem Ax` iff `(v A).1 = true`
for every `v ∈ kearnsLimit (swapRNVals Ax)`. -/
theorem globalTheorem_iff_valid_kearnsLimit {Ax : Set (MultiModalFormula I α)}
    {A : MultiModalFormula I α} :
    GlobalTheorem Ax A ↔ ∀ v ∈ kearnsLimit (swapRNVals Ax), (v A).1 = true := by
  rw [kearnsLimit_eq_models_globalTheorem]
  refine ⟨fun hA v hv ↦ hv.2 A hA, fun hvalid ↦ ?_⟩
  by_contra hnot
  let AxInf : Set (MultiModalFormula I α) := {C | GlobalTheorem Ax C}
  have hnotD : ¬ HilbertDeriv AxInf ∅ A :=
    fun hd ↦ hnot (globalTheorem_of_hilbertDeriv (fun _ h ↦ h) hd)
  rw [hilbertDeriv_iff_semConsequence_swapRN] at hnotD
  simp only [semConsequence_iff, mem_swapRNVals_iff, mem_swapDesignated_iff,
    satisfiesSet_empty, forall_true_left, not_forall] at hnotD
  obtain ⟨v, ⟨hvN, hvInf⟩, hnotA⟩ := hnotD
  exact hnotA (hvalid v ⟨mem_swapRNVals_iff.mpr
    ⟨hvN, fun C hC ↦ mem_swapDesignated_iff.mpr (hvInf C (.extra hC))⟩, hvInf⟩)

/-- **Soundness and completeness for implication-chain consequence**: `GlobalConsequence Ax Γ A`
holds iff `GlobalSemConsequence (kearnsLimit (swapRNVals Ax)) Γ A`. -/
theorem globalConsequence_iff_globalSemConsequence_kearnsLimit
    {Ax : Set (MultiModalFormula I α)} {Γ : Set (MultiModalFormula I α)}
    {A : MultiModalFormula I α} :
    GlobalConsequence Ax Γ A ↔
      GlobalSemConsequence (kearnsLimit (swapRNVals Ax)) Γ A := by
  simp only [globalConsequence_iff, globalSemConsequence_iff]
  exact exists_congr fun l ↦ and_congr_right fun _ ↦ globalTheorem_iff_valid_kearnsLimit

private lemma impChain_swapVal_fst {v : MultiModalFormula I α → Bool × (I → Bool)}
    (hv : IsNMatrixVal swapNeg swapImp swapMod v) (l : List (MultiModalFormula I α))
    (A : MultiModalFormula I α) :
    (v (impChain l A)).1 = true ↔ (∀ B ∈ l, (v B).1 = true) → (v A).1 = true := by
  induction l with
  | nil => simp
  | cons B l ih =>
    rw [impChain_cons, mem_swapImp_iff.mp (hv.imp _ _)]
    cases hB : (v B).1 <;> simp [ih, hB]

private lemma hilbertDeriv_impChain_of_union {Ax : Set (MultiModalFormula I α)}
    (l : List (MultiModalFormula I α)) {Δ : Set (MultiModalFormula I α)}
    {A : MultiModalFormula I α}
    (hd : HilbertDeriv Ax (Δ ∪ {B | B ∈ l}) A) :
    HilbertDeriv Ax Δ (impChain l A) := by
  induction l generalizing Δ with
  | nil =>
    simp only [impChain_nil]
    refine hilbertDeriv_mono (fun X hX ↦ ?_) hd
    rcases hX with h | h
    · exact h
    · cases h
  | cons B l ih =>
    rw [impChain_cons, hilbertDeriv_imp_iff]
    refine ih (Δ := insert B Δ) (hilbertDeriv_mono (fun X hX ↦ ?_) hd)
    rcases hX with h | h
    · exact Or.inl (Set.mem_insert_of_mem B h)
    · simp only [List.mem_cons, Set.mem_ofPred_eq] at h
      rcases h with rfl | hl
      · exact Or.inl (Set.mem_insert X Δ)
      · exact Or.inr hl

/-- **Equivalence of implication-chain and pointwise semantic consequence over
`kearnsLimit (swapRNVals Ax)`**: `GlobalSemConsequence (kearnsLimit (swapRNVals Ax)) Γ A`
coincides with `SemConsequence swapDesignated (kearnsLimit (swapRNVals Ax)) Γ A`. -/
theorem globalSemConsequence_kearnsLimit_iff_semConsequence
    {Ax : Set (MultiModalFormula I α)} {Γ : Set (MultiModalFormula I α)}
    {A : MultiModalFormula I α} :
    GlobalSemConsequence (kearnsLimit (swapRNVals Ax)) Γ A ↔
      SemConsequence swapDesignated (kearnsLimit (swapRNVals Ax)) Γ A := by
  rw [globalSemConsequence_iff]
  constructor
  · rw [semConsequence_iff]
    rintro ⟨l, hlΓ, hvalid⟩ v hv hvΓ
    have hvN : IsNMatrixVal swapNeg swapImp swapMod v :=
      (mem_swapRNVals_iff.mp (kearnsLimit_subset (swapRNVals Ax) 0 hv)).1
    have himp := (impChain_swapVal_fst hvN l A).mp (hvalid v hv)
    exact mem_swapDesignated_iff.mpr
      (himp fun B hB ↦ mem_swapDesignated_iff.mp (satisfiesSet_iff.mp hvΓ B (hlΓ B hB)))
  · intro hsem
    have hsem' : SemConsequence swapDesignated (swapRNVals {C | GlobalTheorem Ax C}) Γ A := by
      rw [← kearnsLimit_eq_swapRNVals_globalTheorem]
      exact hsem
    have hderiv : HilbertDeriv {C | GlobalTheorem Ax C} Γ A :=
      hilbertDeriv_iff_semConsequence_swapRN.mpr hsem'
    obtain ⟨Δ, hΔΓ, hΔA⟩ :=
      isFinitary_iff.mp (isFinitary_hilbertDeriv {C | GlobalTheorem Ax C}) Γ A hderiv
    refine ⟨Δ.toList, fun B hB ↦ hΔΓ (Finset.mem_toList.mp hB), fun v hv ↦ ?_⟩
    have himpDeriv : HilbertDeriv {C | GlobalTheorem Ax C} ∅ (impChain Δ.toList A) := by
      refine hilbertDeriv_impChain_of_union Δ.toList (hilbertDeriv_mono (fun X hX ↦ ?_) hΔA)
      exact Or.inr (Finset.mem_toList.mpr hX)
    have hthm : GlobalTheorem Ax (impChain Δ.toList A) :=
      globalTheorem_of_hilbertDeriv (fun _ h ↦ h) himpDeriv
    exact globalTheorem_iff_valid_kearnsLimit.mp hthm v hv

/-- **Three-way soundness and completeness**: `GlobalConsequence Ax Γ A` holds iff
`SemConsequence swapDesignated (kearnsLimit (swapRNVals Ax)) Γ A`. -/
theorem globalConsequence_iff_semConsequence_kearnsLimit
    {Ax : Set (MultiModalFormula I α)} {Γ : Set (MultiModalFormula I α)}
    {A : MultiModalFormula I α} :
    GlobalConsequence Ax Γ A ↔
      SemConsequence swapDesignated (kearnsLimit (swapRNVals Ax)) Γ A :=
  globalConsequence_iff_globalSemConsequence_kearnsLimit.trans
    globalSemConsequence_kearnsLimit_iff_semConsequence

private def iterMod (i : I) (x : α) : ℕ → MultiModalFormula I α
  | 0 => .imp (.var x) (.var x)
  | m + 1 => .mod i (iterMod i x m)

private noncomputable def levelSepFst : ℕ → MultiModalFormula I α → Bool
  | _, .var _ => false
  | m, .neg φ => !(levelSepFst m φ)
  | m, .imp φ ψ => !(levelSepFst m φ) || levelSepFst m ψ
  | 0, .mod _ _ => false
  | m + 1, .mod _ φ => by
    classical
    exact decide (∀ w ∈ kearnsLevel (swapRNVals (I := I) (α := α) ∅) m, (w φ).1 = true)

private lemma iterMod_valid_at_level (i : I) (x : α) (m : ℕ) :
    ∀ w ∈ kearnsLevel (swapRNVals (I := I) (α := α) ∅) m,
      (w (iterMod i x m)).1 = true := by
  induction m with
  | zero =>
    intro w hw
    rw [kearnsLevel_zero, mem_swapRNVals_iff] at hw
    rw [iterMod, mem_swapImp_iff.mp (hw.1.imp _ _)]
    cases (w (.var x)).1 <;> rfl
  | succ m ih =>
    intro w hw
    have hw0 : w ∈ swapRNVals (I := I) (α := α) ∅ :=
      kearnsLevel_antitone (swapRNVals ∅) (Nat.zero_le (m + 1)) hw
    rw [iterMod, mem_swapMod_iff.mp ((mem_swapRNVals_iff.mp hw0).1.mod i (iterMod i x m))]
    exact hw.2 (iterMod i x m) ih i

private lemma levelSepVal_mem_and_not_valid (i : I) (x : α) (m : ℕ) :
    swapValOfFst (levelSepFst (I := I) (α := α) m) ∈
        kearnsLevel (swapRNVals (I := I) (α := α) ∅) m ∧
      (swapValOfFst (levelSepFst (I := I) (α := α) m) (iterMod i x (m + 1))).1 = false := by
  classical
  induction m with
  | zero =>
    refine ⟨mem_swapRNVals_iff.mpr
      ⟨isNMatrixVal_swapValOfFst (fun _ ↦ rfl) (fun _ _ ↦ rfl), fun _ h ↦ False.elim h⟩, ?_⟩
    simp [iterMod, levelSepFst]
  | succ m ih =>
    have hmem_k : ∀ k : ℕ, k ≤ m + 1 →
        swapValOfFst (levelSepFst (I := I) (α := α) (m + 1)) ∈
          kearnsLevel (swapRNVals (I := I) (α := α) ∅) k := by
      intro k hk
      induction k with
      | zero =>
        exact mem_swapRNVals_iff.mpr
          ⟨isNMatrixVal_swapValOfFst (fun _ ↦ rfl) (fun _ _ ↦ rfl), fun _ h ↦ False.elim h⟩
      | succ k ihk =>
        have hk' : k ≤ m := Nat.le_of_lt_succ hk
        refine ⟨ihk (Nat.le_trans hk' (Nat.le_succ m)), fun B hB _ ↦ ?_⟩
        rw [swapValOfFst_snd]
        simp only [levelSepFst, decide_eq_true_eq]
        intro w hw
        exact hB w (kearnsLevel_antitone (swapRNVals ∅) hk' hw)
    have hnot : ¬ ∀ w ∈ kearnsLevel (swapRNVals (I := I) (α := α) ∅) m,
        (w (iterMod i x (m + 1))).1 = true := by
      intro hvalid
      have hfalse := ih.2
      rw [hvalid _ ih.1] at hfalse
      cases hfalse
    refine ⟨hmem_k (m + 1) (le_refl _), ?_⟩
    rw [swapValOfFst_fst, iterMod, levelSepFst]
    exact decide_eq_false hnot

/-- **Strict descent at step `m → m + 1` for minimal logic**: whenever `α` and `I` are nonempty,
for every `m : ℕ` there exists a valuation in `kearnsLevel (swapRNVals ∅) m` outside
`kearnsLevel (swapRNVals ∅) (m + 1)`. -/
theorem exists_mem_kearnsLevel_not_mem_succ [Nonempty α] [Nonempty I] (m : ℕ) :
    ∃ v : MultiModalFormula I α → Bool × (I → Bool),
      v ∈ kearnsLevel (swapRNVals (I := I) (α := α) ∅) m ∧
        v ∉ kearnsLevel (swapRNVals (I := I) (α := α) ∅) (m + 1) := by
  obtain ⟨x⟩ := ‹Nonempty α›
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨hv_mem, hv_false⟩ := levelSepVal_mem_and_not_valid i x m
  refine ⟨swapValOfFst (levelSepFst m), hv_mem, fun hv_succ ↦ ?_⟩
  have hmod := hv_succ.2 (iterMod i x m) (iterMod_valid_at_level i x m) i
  have hmod' : (swapValOfFst (levelSepFst m) (iterMod i x (m + 1))).1 = true := by
    simpa [iterMod] using hmod
  rw [hv_false] at hmod'
  cases hmod'

/-- Strict inclusion `kearnsLevel (swapRNVals ∅) (m + 1) ⊂ kearnsLevel (swapRNVals ∅) m` for all
`m : ℕ` when `α` and `I` are nonempty. -/
theorem kearnsLevel_succ_ssubset [Nonempty α] [Nonempty I] (m : ℕ) :
    kearnsLevel (swapRNVals (I := I) (α := α) ∅) (m + 1) ⊂
      kearnsLevel (swapRNVals (I := I) (α := α) ∅) m := by
  refine ⟨kearnsLevel_succ_subset (swapRNVals ∅) m, fun hsub ↦ ?_⟩
  obtain ⟨v, hv, hnot⟩ := exists_mem_kearnsLevel_not_mem_succ (I := I) (α := α) m
  exact hnot (hsub hv)

/-- **Strict descent at step `0 → 1`**: when `α` and `I` are nonempty,
`kearnsLevel (swapRNVals ∅) 0` strictly contains `kearnsLevel (swapRNVals ∅) 1`. -/
theorem exists_mem_kearnsLevel_zero_not_mem_one [Nonempty α] [Nonempty I] :
    ∃ v : MultiModalFormula I α → Bool × (I → Bool),
      v ∈ kearnsLevel (swapRNVals (I := I) (α := α) ∅) 0 ∧
        v ∉ kearnsLevel (swapRNVals (I := I) (α := α) ∅) 1 :=
  exists_mem_kearnsLevel_not_mem_succ 0

end KearnsHierarchy

end PaperLib.Logic.NonDeterministic
