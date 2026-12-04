module

public import PaperLib.Logic.Modal.Awareness.Syntax

/-!
# Hilbert Calculus, Derived Rules, and Soundness of $\Lambda_{\mathrm{HMS}}$

This module formalizes the Heifetz–Meier–Schipper (HMS) deductive calculus $\Lambda_{\mathrm{HMS}}$
over the explicit-knowledge awareness language $\mathcal{L}$ (`EpistemicAwareness.AwarenessFormula`)
under standard Lean axioms:

- **Atomic occurrence lists (`EpistemicAwareness.AwarenessFormula.atomList`)**: ordered list of
  propositional atoms occurring in a formula, agreeing extensionally with `atoms`
  (`mem_atomList_iff`).
- **Hilbert calculus $\Lambda_{\mathrm{HMS}}$ (`EpistemicAwareness.HMSTheorem`,
  `EpistemicAwareness.HMSProvable`, `EpistemicAwareness.HMSConsistent`)**: classical propositional
  tautologies, Modica–Rustichini awareness axioms (`axSymm`, `axConj`, `axRefl`), epistemic axioms
  `T` and `4`, Modus Ponens, and the restricted necessitation rule `RK`-Inference
  (`φ.atoms ⊆ (conjList Δ).atoms`), together with finite-premise derivability, the deduction
  theorem (`HMSProvable.deduction`), and list conjunction derivability (`hmsProvable_conjList`).
- **Derived HMS theorems**: awareness introspection (`hms_aware_introspection`), atomic awareness
  decomposition (`hms_aware_iff_conjList_atoms`), weak negative introspection
  (`hms_weak_neg_introspection`, `hms_unaware_imp_neg_know`), restricted theorem necessitation
  (`hms_aware_imp_know_of_theorem`, `hms_aware_imp_know_em`), and collapse of awareness under
  Axiom 5 (`hms_axiom5_collapses_awareness`).
- **Three-valued HMS soundness and two-valued FH soundness (`EpistemicAwareness.HMSTheorem.sound`,
  `EpistemicAwareness.HMSProvable.sound`, `EpistemicAwareness.HMSTheorem.sound_fh`,
  `EpistemicAwareness.HMSProvable.sound_fh`, `EpistemicAwareness.not_hmsTheorem_bot`,
  `EpistemicAwareness.hmsConsistent_empty`)**: soundness over all HMS spaces and over all
  partitional propositionally determined Fagin–Halpern awareness structures, together with syntactic
  consistency.

## Main declarations

- `EpistemicAwareness.AwarenessFormula.atomList`,
  `EpistemicAwareness.AwarenessFormula.mem_atomList_iff`
- `EpistemicAwareness.HMSTheorem`, `EpistemicAwareness.HMSProvable`,
  `EpistemicAwareness.HMSConsistent`, `EpistemicAwareness.HMSProvable.deduction`,
  `EpistemicAwareness.hmsProvable_conjList`
- `EpistemicAwareness.hms_aware_introspection`, `EpistemicAwareness.hms_aware_iff_conjList_atoms`,
  `EpistemicAwareness.hms_weak_neg_introspection`,
  `EpistemicAwareness.hms_unaware_imp_neg_know`,
  `EpistemicAwareness.hms_aware_imp_know_of_theorem`, `EpistemicAwareness.hms_aware_imp_know_em`,
  `EpistemicAwareness.hms_axiom5_collapses_awareness`
- `EpistemicAwareness.HMSTheorem.sound`, `EpistemicAwareness.HMSProvable.sound`,
  `EpistemicAwareness.not_hmsTheorem_bot`, `EpistemicAwareness.hmsConsistent_empty`,
  `EpistemicAwareness.HMSTheorem.sound_fh`, `EpistemicAwareness.HMSProvable.sound_fh`

## Source correspondence

- `\label{sec:ehms_calculus}`:
  - `\label{def:ehms_calculus}`: `EpistemicAwareness.AwarenessFormula.atomList`,
    `EpistemicAwareness.HMSTheorem`, `EpistemicAwareness.HMSProvable`,
    `EpistemicAwareness.HMSConsistent`.
  - `\label{prop:ehms_deduction_and_derived}`:
    `EpistemicAwareness.AwarenessFormula.mem_atomList_iff`, `EpistemicAwareness.HMSProvable.hyp`,
    `EpistemicAwareness.HMSProvable.of_theorem`, `EpistemicAwareness.HMSProvable.mp`,
    `EpistemicAwareness.HMSProvable.mono`, `EpistemicAwareness.HMSProvable.deduction`,
    `EpistemicAwareness.hmsProvable_conjList`, `EpistemicAwareness.hms_aware_introspection`,
    `EpistemicAwareness.hms_aware_iff_conjList_atoms`,
    `EpistemicAwareness.hms_weak_neg_introspection`,
    `EpistemicAwareness.hms_unaware_imp_neg_know`,
    `EpistemicAwareness.hms_aware_imp_know_of_theorem`,
    `EpistemicAwareness.hms_aware_imp_know_em`,
    `EpistemicAwareness.hms_axiom5_collapses_awareness`.
  - `\label{thm:ehms_soundness}`: `EpistemicAwareness.HMSTheorem.sound`,
    `EpistemicAwareness.HMSProvable.sound`, `EpistemicAwareness.not_hmsTheorem_bot`,
    `EpistemicAwareness.hmsConsistent_empty`, `EpistemicAwareness.HMSTheorem.sound_fh`,
    `EpistemicAwareness.HMSProvable.sound_fh`.
-/

public section

namespace EpistemicAwareness

universe u v

/-! ### Atomic Occurrence Lists for $\mathcal{L}$ -/

namespace AwarenessFormula

variable {Ag : Type u} {At : Type v}

/-- Ordered list of atomic proposition occurrences in `φ : AwarenessFormula Ag At`. -/
def atomList : AwarenessFormula Ag At → List At
  | .top => []
  | .var p => [p]
  | .neg φ => atomList φ
  | .and φ ψ => atomList φ ++ atomList ψ
  | .know _ φ => atomList φ

/-- Definitional expansion of `AwarenessFormula.atomList`. -/
theorem atomList_def (φ : AwarenessFormula Ag At) :
    φ.atomList = match φ with
      | .top => []
      | .var p => [p]
      | .neg ψ => ψ.atomList
      | .and ψ χ => ψ.atomList ++ χ.atomList
      | .know _ ψ => ψ.atomList := by cases φ <;> rfl

/-- Atomic list of `⊤` is empty. -/
@[simp, grind =] theorem atomList_top :
    (top : AwarenessFormula Ag At).atomList = [] := by rfl

/-- Atomic list of `var p` is `[p]`. -/
@[simp, grind =] theorem atomList_var (p : At) :
    (var p : AwarenessFormula Ag At).atomList = [p] := by rfl

/-- Atomic list of `¬ φ` equals `φ.atomList`. -/
@[simp, grind =] theorem atomList_neg (φ : AwarenessFormula Ag At) :
    (neg φ).atomList = φ.atomList := by rfl

/-- Atomic list of `φ ∧ ψ` equals `φ.atomList ++ ψ.atomList`. -/
@[simp, grind =] theorem atomList_and (φ ψ : AwarenessFormula Ag At) :
    (and φ ψ).atomList = φ.atomList ++ ψ.atomList := by rfl

/-- Atomic list of `K_a φ` equals `φ.atomList`. -/
@[simp, grind =] theorem atomList_know (a : Ag) (φ : AwarenessFormula Ag At) :
    (know a φ).atomList = φ.atomList := by rfl

/-- Membership in `φ.atomList` coincides with membership in `φ.atoms`. -/
@[simp, grind =] theorem mem_atomList_iff {p : At} {φ : AwarenessFormula Ag At} :
    p ∈ φ.atomList ↔ p ∈ φ.atoms := by
  induction φ with
  | top => simp
  | var q => simp
  | neg ψ ih => simpa using ih
  | and ψ χ ih₁ ih₂ => simp [ih₁, ih₂]
  | know _ ψ ih => simpa using ih

end AwarenessFormula

open AwarenessFormula

/-! ### Hilbert Calculus $\Lambda_{\mathrm{HMS}}$ and Derived Rules -/

section Calculus

/-- Theoremhood `⊢_{HMS} φ` in the Heifetz–Meier–Schipper logic $\Lambda_{\mathrm{HMS}}$ over
`AwarenessFormula Ag At`. -/
inductive HMSTheorem {Ag : Type u} {At : Type v} : AwarenessFormula Ag At → Prop where
  /-- All classical propositional tautologies in $\mathcal{L}$. -/
  | taut {φ : AwarenessFormula Ag At} : φ.IsTautology → HMSTheorem φ
  /-- Symmetry of awareness: `A_a ¬φ ↔ A_a φ`. -/
  | axSymm (a : Ag) (φ : AwarenessFormula Ag At) :
      HMSTheorem ((φ.neg.aware a).iff (φ.aware a))
  /-- Awareness conjunction: `A_a (φ ∧ ψ) ↔ (A_a φ ∧ A_a ψ)`. -/
  | axConj (a : Ag) (φ ψ : AwarenessFormula Ag At) :
      HMSTheorem (((φ.and ψ).aware a).iff ((φ.aware a).and (ψ.aware a)))
  /-- Awareness knowledge reflection: `A_a φ ↔ A_a K_b φ`. -/
  | axRefl (a b : Ag) (φ : AwarenessFormula Ag At) :
      HMSTheorem ((φ.aware a).iff ((φ.know b).aware a))
  /-- Axiom T (truth of explicit knowledge): `K_a φ → φ`. -/
  | axT (a : Ag) (φ : AwarenessFormula Ag At) :
      HMSTheorem ((φ.know a).imp φ)
  /-- Axiom 4 (positive introspection of explicit knowledge): `K_a φ → K_a K_a φ`. -/
  | ax4 (a : Ag) (φ : AwarenessFormula Ag At) :
      HMSTheorem ((φ.know a).imp ((φ.know a).know a))
  /-- Modus Ponens: from `⊢ φ → ψ` and `⊢ φ` infer `⊢ ψ`. -/
  | mp {φ ψ : AwarenessFormula Ag At} :
      HMSTheorem (φ.imp ψ) → HMSTheorem φ → HMSTheorem ψ
  /-- Restricted necessitation (`RK`-Inference): if `At(φ) ⊆ At(⋀ Δ)` and `⊢ ⋀ Δ → φ`, then
  `⊢ ⋀ (Δ.map K_a) → K_a φ`. -/
  | rk (a : Ag) (Δ : List (AwarenessFormula Ag At)) (φ : AwarenessFormula Ag At) :
      φ.atoms ⊆ (conjList Δ).atoms →
      HMSTheorem ((conjList Δ).imp φ) →
      HMSTheorem ((conjList (Δ.map (know a))).imp (φ.know a))

/-- Finite-premise derivability `Γ ⊢_{HMS} φ` from a premise set `Γ` in $\Lambda_{\mathrm{HMS}}$. -/
def HMSProvable {Ag : Type u} {At : Type v} (Γ : Set (AwarenessFormula Ag At))
    (φ : AwarenessFormula Ag At) : Prop :=
  ∃ Δ : List (AwarenessFormula Ag At), (∀ ψ ∈ Δ, ψ ∈ Γ) ∧ HMSTheorem ((conjList Δ).imp φ)

/-- Definitional expansion of `HMSProvable`. -/
theorem hmsProvable_def {Ag : Type u} {At : Type v} (Γ : Set (AwarenessFormula Ag At))
    (φ : AwarenessFormula Ag At) :
    HMSProvable Γ φ =
      (∃ Δ : List (AwarenessFormula Ag At),
        (∀ ψ ∈ Δ, ψ ∈ Γ) ∧ HMSTheorem ((conjList Δ).imp φ)) := by rfl

/-- Syntactic consistency `Γ ⊬_{HMS} ⊥` of a set of formulas `Γ`. -/
def HMSConsistent {Ag : Type u} {At : Type v} (Γ : Set (AwarenessFormula Ag At)) : Prop :=
  ¬ HMSProvable Γ bot

/-- Definitional expansion of `HMSConsistent`. -/
theorem hmsConsistent_def {Ag : Type u} {At : Type v} (Γ : Set (AwarenessFormula Ag At)) :
    HMSConsistent Γ = ¬ HMSProvable Γ bot := by rfl

private lemma hms_taut {Ag : Type u} {At : Type v} {φ : AwarenessFormula Ag At}
    (h : ∀ (vA : At → Bool) (vK : Ag → AwarenessFormula Ag At → Bool),
      φ.propEval vA vK = true) :
    HMSTheorem φ :=
  HMSTheorem.taut ((isTautology_def φ).mpr h)

private lemma hmsPropEval_bot {Ag : Type u} {At : Type v} (vA : At → Bool)
    (vK : Ag → AwarenessFormula Ag At → Bool) :
    (bot : AwarenessFormula Ag At).propEval vA vK = false := by
  rw [bot_def, propEval_neg, propEval_top]
  rfl

private lemma hmsPropEval_or {Ag : Type u} {At : Type v} (vA : At → Bool)
    (vK : Ag → AwarenessFormula Ag At → Bool) (φ ψ : AwarenessFormula Ag At) :
    (φ.or ψ).propEval vA vK = (φ.propEval vA vK || ψ.propEval vA vK) := by
  rw [or_def, propEval_neg, propEval_and, propEval_neg, propEval_neg]
  cases φ.propEval vA vK <;> cases ψ.propEval vA vK <;> rfl

private lemma hmsPropEval_imp {Ag : Type u} {At : Type v} (vA : At → Bool)
    (vK : Ag → AwarenessFormula Ag At → Bool) (φ ψ : AwarenessFormula Ag At) :
    (φ.imp ψ).propEval vA vK = (!(φ.propEval vA vK) || ψ.propEval vA vK) := by
  rw [imp_def, propEval_neg, propEval_and, propEval_neg]
  cases φ.propEval vA vK <;> cases ψ.propEval vA vK <;> rfl

private lemma hmsPropEval_iff {Ag : Type u} {At : Type v} (vA : At → Bool)
    (vK : Ag → AwarenessFormula Ag At → Bool) (φ ψ : AwarenessFormula Ag At) :
    (φ.iff ψ).propEval vA vK = (φ.propEval vA vK == ψ.propEval vA vK) := by
  rw [AwarenessFormula.iff_def, propEval_and, hmsPropEval_imp, hmsPropEval_imp]
  cases φ.propEval vA vK <;> cases ψ.propEval vA vK <;> rfl

private lemma hms_imp_trans {Ag : Type u} {At : Type v} {φ ψ χ : AwarenessFormula Ag At}
    (h₁ : HMSTheorem (φ.imp ψ)) (h₂ : HMSTheorem (ψ.imp χ)) : HMSTheorem (φ.imp χ) := by
  have ht : HMSTheorem ((ψ.imp χ).imp ((φ.imp ψ).imp (φ.imp χ))) :=
    hms_taut fun vA vK ↦ by
      simp only [hmsPropEval_imp]
      cases φ.propEval vA vK <;> cases ψ.propEval vA vK <;> cases χ.propEval vA vK <;> rfl
  exact HMSTheorem.mp (HMSTheorem.mp ht h₂) h₁

private lemma hms_iff_mp {Ag : Type u} {At : Type v} {φ ψ : AwarenessFormula Ag At}
    (h : HMSTheorem (φ.iff ψ)) : HMSTheorem (φ.imp ψ) :=
  HMSTheorem.mp (hms_taut fun vA vK ↦ by
    simp only [hmsPropEval_imp, hmsPropEval_iff]
    cases φ.propEval vA vK <;> cases ψ.propEval vA vK <;> rfl) h

private lemma hms_iff_mpr {Ag : Type u} {At : Type v} {φ ψ : AwarenessFormula Ag At}
    (h : HMSTheorem (φ.iff ψ)) : HMSTheorem (ψ.imp φ) :=
  HMSTheorem.mp (hms_taut fun vA vK ↦ by
    simp only [hmsPropEval_imp, hmsPropEval_iff]
    cases φ.propEval vA vK <;> cases ψ.propEval vA vK <;> rfl) h

private lemma hms_iff_intro {Ag : Type u} {At : Type v} {φ ψ : AwarenessFormula Ag At}
    (h₁ : HMSTheorem (φ.imp ψ)) (h₂ : HMSTheorem (ψ.imp φ)) : HMSTheorem (φ.iff ψ) := by
  have ht : HMSTheorem ((φ.imp ψ).imp ((ψ.imp φ).imp (φ.iff ψ))) :=
    hms_taut fun vA vK ↦ by
      simp only [hmsPropEval_imp, hmsPropEval_iff]
      cases φ.propEval vA vK <;> cases ψ.propEval vA vK <;> rfl
  exact HMSTheorem.mp (HMSTheorem.mp ht h₁) h₂

private lemma hms_iff_trans {Ag : Type u} {At : Type v} {φ ψ χ : AwarenessFormula Ag At}
    (h₁ : HMSTheorem (φ.iff ψ)) (h₂ : HMSTheorem (ψ.iff χ)) : HMSTheorem (φ.iff χ) :=
  hms_iff_intro (hms_imp_trans (hms_iff_mp h₁) (hms_iff_mp h₂))
    (hms_imp_trans (hms_iff_mpr h₂) (hms_iff_mpr h₁))

private lemma hms_and_congr {Ag : Type u} {At : Type v} {φ₁ φ₂ ψ₁ ψ₂ : AwarenessFormula Ag At}
    (h₁ : HMSTheorem (φ₁.iff φ₂)) (h₂ : HMSTheorem (ψ₁.iff ψ₂)) :
    HMSTheorem ((φ₁.and ψ₁).iff (φ₂.and ψ₂)) := by
  have ht : HMSTheorem ((φ₁.iff φ₂).imp ((ψ₁.iff ψ₂).imp ((φ₁.and ψ₁).iff (φ₂.and ψ₂)))) :=
    hms_taut fun vA vK ↦ by
      simp only [hmsPropEval_imp, hmsPropEval_iff, propEval_and]
      cases φ₁.propEval vA vK <;> cases φ₂.propEval vA vK <;>
        cases ψ₁.propEval vA vK <;> cases ψ₂.propEval vA vK <;> rfl
  exact HMSTheorem.mp (HMSTheorem.mp ht h₁) h₂

private lemma hms_conjList_append {Ag : Type u} {At : Type v}
    (Δ₁ Δ₂ : List (AwarenessFormula Ag At)) :
    HMSTheorem ((conjList (Δ₁ ++ Δ₂)).iff ((conjList Δ₁).and (conjList Δ₂))) := by
  induction Δ₁ with
  | nil =>
      exact hms_taut fun vA vK ↦ by
        simp only [List.nil_append, conjList_nil, hmsPropEval_iff, propEval_and, propEval_top]
        cases (conjList Δ₂).propEval vA vK <;> rfl
  | cons ψ rest ih =>
      simp only [List.cons_append, conjList_cons]
      have hcongr := hms_and_congr
        (hms_taut fun vA vK ↦ by simp only [hmsPropEval_iff]; cases ψ.propEval vA vK <;> rfl)
        ih
      have hassoc : HMSTheorem
          ((ψ.and ((conjList rest).and (conjList Δ₂))).iff
            ((ψ.and (conjList rest)).and (conjList Δ₂))) :=
        hms_taut fun vA vK ↦ by
          simp only [hmsPropEval_iff, propEval_and]
          cases ψ.propEval vA vK <;> cases (conjList rest).propEval vA vK <;>
            cases (conjList Δ₂).propEval vA vK <;> rfl
      exact hms_iff_trans hcongr hassoc

private lemma hms_conjList_imp_map {Ag : Type u} {At : Type v}
    (Δ : List (AwarenessFormula Ag At)) (f : AwarenessFormula Ag At → AwarenessFormula Ag At)
    (hf : ∀ χ ∈ Δ, HMSTheorem (χ.imp (f χ))) :
    HMSTheorem ((conjList Δ).imp (conjList (Δ.map f))) := by
  induction Δ with
  | nil =>
      exact hms_taut fun _ _ ↦ by
        simp only [List.map_nil, conjList_nil, hmsPropEval_imp, propEval_top]
        rfl
  | cons χ rest ih =>
      have hχ := hf χ (List.mem_cons_self ..)
      have hrest := ih fun η hη ↦ hf η (List.mem_cons_of_mem _ hη)
      have ht : HMSTheorem
          ((χ.imp (f χ)).imp (((conjList rest).imp (conjList (rest.map f))).imp
            ((conjList (χ :: rest)).imp (conjList ((χ :: rest).map f))))) :=
        hms_taut fun vA vK ↦ by
          simp only [List.map_cons, conjList_cons, hmsPropEval_imp, propEval_and]
          cases χ.propEval vA vK <;> cases (f χ).propEval vA vK <;>
            cases (conjList rest).propEval vA vK <;>
            cases (conjList (rest.map f)).propEval vA vK <;> rfl
      exact HMSTheorem.mp (HMSTheorem.mp ht hχ) hrest

/-- A single hypothesis `φ ∈ Γ` is derivable from `Γ`. -/
theorem HMSProvable.hyp {Ag : Type u} {At : Type v} {Γ : Set (AwarenessFormula Ag At)}
    {φ : AwarenessFormula Ag At} (hφ : φ ∈ Γ) : HMSProvable Γ φ :=
  ⟨[φ], fun _ h ↦ (List.mem_singleton.mp h) ▸ hφ,
    hms_taut fun vA vK ↦ by
      simp only [conjList_cons, conjList_nil, hmsPropEval_imp, propEval_and, propEval_top]
      cases φ.propEval vA vK <;> rfl⟩

/-- Any theorem of $\Lambda_{\mathrm{HMS}}$ is derivable from every premise set `Γ`. -/
theorem HMSProvable.of_theorem {Ag : Type u} {At : Type v} {Γ : Set (AwarenessFormula Ag At)}
    {φ : AwarenessFormula Ag At} (hφ : HMSTheorem φ) : HMSProvable Γ φ :=
  ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h),
    HMSTheorem.mp (hms_taut fun vA vK ↦ by
      simp only [conjList_nil, hmsPropEval_imp, propEval_top]
      cases φ.propEval vA vK <;> rfl) hφ⟩

/-- Modus Ponens for finite-premise derivability `HMSProvable`. -/
theorem HMSProvable.mp {Ag : Type u} {At : Type v} {Γ : Set (AwarenessFormula Ag At)}
    {φ ψ : AwarenessFormula Ag At}
    (himp : HMSProvable Γ (φ.imp ψ)) (hφ : HMSProvable Γ φ) : HMSProvable Γ ψ := by
  rcases himp with ⟨Δ₁, hΔ₁, hd₁⟩
  rcases hφ with ⟨Δ₂, hΔ₂, hd₂⟩
  refine ⟨Δ₁ ++ Δ₂, fun χ hχ ↦ (List.mem_append.mp hχ).elim (hΔ₁ χ) (hΔ₂ χ), ?_⟩
  have ht : HMSTheorem
      (((conjList Δ₁).imp (φ.imp ψ)).imp (((conjList Δ₂).imp φ).imp
        (((conjList Δ₁).and (conjList Δ₂)).imp ψ))) :=
    hms_taut fun vA vK ↦ by
      simp only [hmsPropEval_imp, propEval_and]
      cases (conjList Δ₁).propEval vA vK <;> cases (conjList Δ₂).propEval vA vK <;>
        cases φ.propEval vA vK <;> cases ψ.propEval vA vK <;> rfl
  exact hms_imp_trans (hms_iff_mp (hms_conjList_append Δ₁ Δ₂))
    (HMSTheorem.mp (HMSTheorem.mp ht hd₁) hd₂)

/-- Monotonicity of `HMSProvable` with respect to premise inclusion `Γ ⊆ Γ'`. -/
theorem HMSProvable.mono {Ag : Type u} {At : Type v} {Γ Γ' : Set (AwarenessFormula Ag At)}
    (hsub : Γ ⊆ Γ') {φ : AwarenessFormula Ag At} (h : HMSProvable Γ φ) : HMSProvable Γ' φ := by
  rcases h with ⟨Δ, hΔ, hd⟩
  exact ⟨Δ, fun ψ hψ ↦ hsub (hΔ ψ hψ), hd⟩

private lemma exists_hmsList_subset_of_insert {Ag : Type u} {At : Type v}
    (Γ : Set (AwarenessFormula Ag At)) (ψ : AwarenessFormula Ag At)
    (Δ : List (AwarenessFormula Ag At)) (hΔ : ∀ χ ∈ Δ, χ ∈ insert ψ Γ) :
    ∃ Δ' : List (AwarenessFormula Ag At), (∀ χ ∈ Δ', χ ∈ Γ) ∧
      HMSTheorem ((ψ.and (conjList Δ')).imp (conjList Δ)) := by
  induction Δ with
  | nil =>
      refine ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), ?_⟩
      exact hms_taut fun vA vK ↦ by
        simp only [conjList_nil, hmsPropEval_imp, propEval_and, propEval_top]
        cases ψ.propEval vA vK <;> rfl
  | cons χ rest ih =>
      obtain ⟨Δ', hΔ', hd⟩ := ih fun η hη ↦ hΔ η (List.mem_cons_of_mem _ hη)
      rcases hΔ χ (List.mem_cons_self ..) with rfl | hχΓ
      · refine ⟨Δ', hΔ', ?_⟩
        exact HMSTheorem.mp (hms_taut fun vA vK ↦ by
          simp only [conjList_cons, hmsPropEval_imp, propEval_and]
          cases χ.propEval vA vK <;> cases (conjList Δ').propEval vA vK <;>
            cases (conjList rest).propEval vA vK <;> rfl) hd
      · refine ⟨χ :: Δ', fun η hη ↦ (List.mem_cons.mp hη).elim (fun h ↦ h ▸ hχΓ) (hΔ' η), ?_⟩
        exact HMSTheorem.mp (hms_taut fun vA vK ↦ by
          simp only [conjList_cons, hmsPropEval_imp, propEval_and]
          cases ψ.propEval vA vK <;> cases χ.propEval vA vK <;>
            cases (conjList Δ').propEval vA vK <;>
            cases (conjList rest).propEval vA vK <;> rfl) hd

/-- Deduction theorem for $\Lambda_{\mathrm{HMS}}$: `insert ψ Γ ⊢ φ ↔ Γ ⊢ ψ → φ`. -/
theorem HMSProvable.deduction {Ag : Type u} {At : Type v} {Γ : Set (AwarenessFormula Ag At)}
    {ψ φ : AwarenessFormula Ag At} :
    HMSProvable (insert ψ Γ) φ ↔ HMSProvable Γ (ψ.imp φ) := by
  constructor
  · rintro ⟨Δ, hΔ, hd⟩
    obtain ⟨Δ', hΔ', hsub⟩ := exists_hmsList_subset_of_insert Γ ψ Δ hΔ
    refine ⟨Δ', hΔ', ?_⟩
    have hcomp := hms_imp_trans hsub hd
    exact HMSTheorem.mp (hms_taut fun vA vK ↦ by
      simp only [hmsPropEval_imp, propEval_and]
      cases ψ.propEval vA vK <;> cases (conjList Δ').propEval vA vK <;>
        cases φ.propEval vA vK <;> rfl) hcomp
  · intro h
    exact (h.mono (Set.subset_insert ψ Γ)).mp (HMSProvable.hyp (Set.mem_insert ψ Γ))

/-- Finite list conjunction derivability in `HMSProvable`. -/
theorem hmsProvable_conjList {Ag : Type u} {At : Type v} {Γ : Set (AwarenessFormula Ag At)}
    (Δ : List (AwarenessFormula Ag At)) (hΔ : ∀ ψ ∈ Δ, HMSProvable Γ ψ) :
    HMSProvable Γ (conjList Δ) := by
  induction Δ with
  | nil => exact HMSProvable.of_theorem (hms_taut fun _ _ ↦ by simp)
  | cons ψ rest ih =>
      have hψ := hΔ ψ (List.mem_cons_self ..)
      have hrest := ih fun χ hχ ↦ hΔ χ (List.mem_cons_of_mem _ hχ)
      have ht : HMSProvable Γ (ψ.imp ((conjList rest).imp (conjList (ψ :: rest)))) :=
        HMSProvable.of_theorem <| hms_taut fun vA vK ↦ by
          simp only [conjList_cons, hmsPropEval_imp, propEval_and]
          cases ψ.propEval vA vK <;> cases (conjList rest).propEval vA vK <;> rfl
      exact (ht.mp hψ).mp hrest

/-- Derived awareness introspection in $\Lambda_{\mathrm{HMS}}$: `⊢ A_a φ → K_a A_a φ`. -/
theorem hms_aware_introspection {Ag : Type u} {At : Type v}
    (a : Ag) (φ : AwarenessFormula Ag At) :
    HMSTheorem ((φ.aware a).imp ((φ.aware a).know a)) := by
  have h₁ : HMSTheorem (((φ.know a).know a).imp ((φ.aware a).know a)) := by
    have hrk := HMSTheorem.rk a [φ.know a] (φ.aware a) (by simp) <|
      hms_taut fun vA vK ↦ by
        simp only [conjList_cons, conjList_nil, aware_def, hmsPropEval_imp, hmsPropEval_or,
          propEval_and, propEval_top]
        cases (φ.know a).propEval vA vK <;> cases ((φ.know a).neg.know a).propEval vA vK <;> rfl
    exact hms_imp_trans
      (hms_taut fun vA vK ↦ by
        simp only [List.map_cons, List.map_nil, conjList_cons, conjList_nil, hmsPropEval_imp,
          propEval_and, propEval_top]
        cases ((φ.know a).know a).propEval vA vK <;> rfl) hrk
  have h₂ : HMSTheorem ((((φ.know a).neg.know a).know a).imp ((φ.aware a).know a)) := by
    have hrk := HMSTheorem.rk a [(φ.know a).neg.know a] (φ.aware a) (by simp) <|
      hms_taut fun vA vK ↦ by
        simp only [conjList_cons, conjList_nil, aware_def, hmsPropEval_imp, hmsPropEval_or,
          propEval_and, propEval_top]
        cases (φ.know a).propEval vA vK <;> cases ((φ.know a).neg.know a).propEval vA vK <;> rfl
    exact hms_imp_trans
      (hms_taut fun vA vK ↦ by
        simp only [List.map_cons, List.map_nil, conjList_cons, conjList_nil, hmsPropEval_imp,
          propEval_and, propEval_top]
        cases (((φ.know a).neg.know a).know a).propEval vA vK <;> rfl) hrk
  have hk₁ := hms_imp_trans (HMSTheorem.ax4 a φ) h₁
  have hk₂ := hms_imp_trans (HMSTheorem.ax4 a (φ.know a).neg) h₂
  have hcomb : HMSTheorem
      (((φ.know a).imp ((φ.aware a).know a)).imp
        ((((φ.know a).neg.know a).imp ((φ.aware a).know a)).imp
          (((φ.know a).or ((φ.know a).neg.know a)).imp ((φ.aware a).know a)))) :=
    hms_taut fun vA vK ↦ by
      simp only [hmsPropEval_imp, hmsPropEval_or]
      cases (φ.know a).propEval vA vK <;> cases ((φ.know a).neg.know a).propEval vA vK <;>
        cases ((φ.aware a).know a).propEval vA vK <;> rfl
  have hor := HMSTheorem.mp (HMSTheorem.mp hcomb hk₁) hk₂
  rwa [← aware_def] at hor

/-- Atomic decomposition of awareness in $\Lambda_{\mathrm{HMS}}$:
`⊢ A_a φ ↔ ⋀_{p ∈ φ.atomList} A_a p`. -/
theorem hms_aware_iff_conjList_atoms {Ag : Type u} {At : Type v}
    (a : Ag) (φ : AwarenessFormula Ag At) :
    HMSTheorem ((φ.aware a).iff (conjList (φ.atomList.map fun p ↦ (var p).aware a))) := by
  induction φ with
  | top =>
      have hrk : HMSTheorem
          ((conjList (([] : List (AwarenessFormula Ag At)).map (know a))).imp
            ((top : AwarenessFormula Ag At).know a)) :=
        HMSTheorem.rk a [] (top : AwarenessFormula Ag At) (by simp) <|
          hms_taut fun _ _ ↦ by
            simp only [conjList_nil, hmsPropEval_imp, propEval_top]
            rfl
      have hktop : HMSTheorem ((top : AwarenessFormula Ag At).know a) :=
        HMSTheorem.mp (hms_imp_trans
          (hms_taut fun _ _ ↦ by
            simp only [List.map_nil, conjList_nil, hmsPropEval_imp, propEval_top]
            rfl)
          (hms_imp_trans hrk (hms_taut fun vA vK ↦ by
            simp only [hmsPropEval_imp]
            cases ((top : AwarenessFormula Ag At).know a).propEval vA vK <;> rfl)))
          (hms_taut fun _ _ ↦ propEval_top _ _)
      have hatop : HMSTheorem ((top : AwarenessFormula Ag At).aware a) :=
        HMSTheorem.mp (hms_taut fun vA vK ↦ by
          simp only [aware_def, hmsPropEval_imp, hmsPropEval_or]
          cases ((top : AwarenessFormula Ag At).know a).propEval vA vK <;>
            cases (((top : AwarenessFormula Ag At).know a).neg.know a).propEval vA vK <;> rfl)
          hktop
      exact hms_iff_intro
        (HMSTheorem.mp (hms_taut fun vA vK ↦ by
          simp only [atomList_top, List.map_nil, conjList_nil, hmsPropEval_imp, propEval_top]
          cases ((top : AwarenessFormula Ag At).aware a).propEval vA vK <;> rfl) hatop)
        (HMSTheorem.mp (hms_taut fun vA vK ↦ by
          simp only [atomList_top, List.map_nil, conjList_nil, hmsPropEval_imp, propEval_top]
          cases ((top : AwarenessFormula Ag At).aware a).propEval vA vK <;> rfl) hatop)
  | var p =>
      exact hms_taut fun vA vK ↦ by
        simp only [atomList_var, List.map_cons, List.map_nil, conjList_cons, conjList_nil,
          hmsPropEval_iff, propEval_and, propEval_top]
        cases ((var p).aware a).propEval vA vK <;> rfl
  | neg ψ ih =>
      simpa only [atomList_neg] using hms_iff_trans (HMSTheorem.axSymm a ψ) ih
  | and ψ χ ih₁ ih₂ =>
      simp only [atomList_and, List.map_append]
      exact hms_iff_trans (HMSTheorem.axConj a ψ χ)
        (hms_iff_trans (hms_and_congr ih₁ ih₂) (hms_iff_intro
          (hms_iff_mpr (hms_conjList_append _ _)) (hms_iff_mp (hms_conjList_append _ _))))
  | know b ψ ih =>
      simpa only [atomList_know] using hms_iff_trans (hms_iff_intro
        (hms_iff_mpr (HMSTheorem.axRefl a b ψ)) (hms_iff_mp (HMSTheorem.axRefl a b ψ))) ih

/-- Weak negative introspection in $\Lambda_{\mathrm{HMS}}$:
`⊢ K_a ¬ K_a ¬ K_a φ → A_a φ`. -/
theorem hms_weak_neg_introspection {Ag : Type u} {At : Type v}
    (a : Ag) (φ : AwarenessFormula Ag At) :
    HMSTheorem ((((φ.know a).neg.know a).neg.know a).imp (φ.aware a)) := by
  have hk : HMSTheorem
      ((((φ.know a).neg.know a).neg.know a).imp (((φ.know a).neg.know a).neg.aware a)) :=
    hms_taut fun vA vK ↦ by
      simp only [aware_def, hmsPropEval_imp, hmsPropEval_or]
      cases (((φ.know a).neg.know a).neg.know a).propEval vA vK <;>
        cases ((((φ.know a).neg.know a).neg.know a).neg.know a).propEval vA vK <;> rfl
  have h1 := hms_iff_mp (HMSTheorem.axSymm a ((φ.know a).neg.know a))
  have h2 := hms_iff_mpr (HMSTheorem.axRefl a a (φ.know a).neg)
  have h3 := hms_iff_mp (HMSTheorem.axSymm a (φ.know a))
  have h4 := hms_iff_mpr (HMSTheorem.axRefl a a φ)
  exact hms_imp_trans hk (hms_imp_trans h1 (hms_imp_trans h2 (hms_imp_trans h3 h4)))

/-- Contrapositive weak negative introspection in $\Lambda_{\mathrm{HMS}}$:
`⊢ ¬ A_a φ → ¬ K_a ¬ K_a ¬ K_a φ`. -/
theorem hms_unaware_imp_neg_know {Ag : Type u} {At : Type v}
    (a : Ag) (φ : AwarenessFormula Ag At) :
    HMSTheorem ((φ.aware a).neg.imp (((φ.know a).neg.know a).neg.know a).neg) := by
  have ht : HMSTheorem
      (((((φ.know a).neg.know a).neg.know a).imp (φ.aware a)).imp
        ((φ.aware a).neg.imp (((φ.know a).neg.know a).neg.know a).neg)) :=
    hms_taut fun vA vK ↦ by
      simp only [hmsPropEval_imp, propEval_neg]
      cases ((((φ.know a).neg.know a).neg.know a).propEval vA vK) <;>
        cases ((φ.aware a).propEval vA vK) <;> rfl
  exact HMSTheorem.mp ht (hms_weak_neg_introspection a φ)

/-- Awareness-conditional necessitation for theorems of $\Lambda_{\mathrm{HMS}}$:
if `⊢ φ`, then `⊢ A_a φ → K_a φ`. -/
theorem hms_aware_imp_know_of_theorem {Ag : Type u} {At : Type v}
    (a : Ag) {φ : AwarenessFormula Ag At} (h : HMSTheorem φ) :
    HMSTheorem ((φ.aware a).imp (φ.know a)) := by
  let Δ : List (AwarenessFormula Ag At) := φ.atomList.map fun p ↦ (var p).aware a
  have hsub : φ.atoms ⊆ (conjList Δ).atoms := by
    intro p hp
    rw [atoms_conjList]
    refine Set.mem_iUnion₂.mpr ⟨(var p).aware a, ?_, by simp⟩
    exact List.mem_map.mpr ⟨p, mem_atomList_iff.mpr hp, rfl⟩
  have himp : HMSTheorem ((conjList Δ).imp φ) :=
    HMSTheorem.mp (hms_taut fun vA vK ↦ by
      simp only [hmsPropEval_imp]
      cases (conjList Δ).propEval vA vK <;> cases φ.propEval vA vK <;> rfl) h
  have hrk := HMSTheorem.rk a Δ φ hsub himp
  have hmap : HMSTheorem ((conjList Δ).imp (conjList (Δ.map (know a)))) :=
    hms_conjList_imp_map Δ (know a) fun χ hχ ↦ by
      rcases List.mem_map.mp hχ with ⟨p, _, rfl⟩
      exact hms_aware_introspection a (var p)
  exact hms_imp_trans (hms_iff_mp (hms_aware_iff_conjList_atoms a φ))
    (hms_imp_trans hmap hrk)

/-- Awareness of an atom `p` entails knowing the excluded middle `p ∨ ¬ p`. -/
theorem hms_aware_imp_know_em {Ag : Type u} {At : Type v} (a : Ag) (p : At) :
    HMSTheorem (((var p).aware a).imp (((var p).or (var p).neg).know a)) := by
  have hsub : ((var p : AwarenessFormula Ag At).or (var p).neg).atoms ⊆
      (conjList [(var p : AwarenessFormula Ag At).aware a]).atoms := by simp
  have hrk := HMSTheorem.rk a [(var p).aware a] ((var p).or (var p).neg) hsub <|
    hms_taut fun vA vK ↦ by
      simp only [conjList_cons, conjList_nil, hmsPropEval_imp, propEval_and, hmsPropEval_or,
        propEval_neg, propEval_top]
      cases ((var p).aware a).propEval vA vK <;> cases (var p).propEval vA vK <;> rfl
  exact hms_imp_trans (hms_aware_introspection a (var p))
    (hms_imp_trans
      (hms_taut fun vA vK ↦ by
        simp only [List.map_cons, List.map_nil, conjList_cons, conjList_nil, hmsPropEval_imp,
          propEval_and, propEval_top]
        cases (((var p).aware a).know a).propEval vA vK <;> rfl) hrk)

/-- Adjoining full negative introspection (`¬ K_a φ → K_a ¬ K_a φ`) collapses awareness
(`⊢ A_a φ`). -/
theorem hms_axiom5_collapses_awareness {Ag : Type u} {At : Type v}
    (a : Ag) (φ : AwarenessFormula Ag At)
    (h5 : HMSTheorem ((φ.know a).neg.imp ((φ.know a).neg.know a))) :
    HMSTheorem (φ.aware a) :=
  HMSTheorem.mp (hms_taut fun vA vK ↦ by
    simp only [aware_def, hmsPropEval_imp, hmsPropEval_or, propEval_neg]
    cases (φ.know a).propEval vA vK <;>
      cases ((φ.know a).neg.know a).propEval vA vK <;> rfl) h5

end Calculus

/-! ### Three-Valued HMS Soundness and Two-Valued FH Soundness -/

section Soundness

private lemma models_of_models_proj {Ag : Type u} {At : Type v}
    {SIdx : Type*} {Space : SIdx → Type*} [CompleteLattice SIdx] [∀ i, Nonempty (Space i)]
    (M : HMSSpace Ag At SIdx Space) {i j : SIdx} (hij : i ≤ j) {x : Space i} {y : Space j}
    (hproj : M.frame.proj hij y = x) {φ : AwarenessFormula Ag At}
    (hdef : φ.atoms ⊆ M.definedAtoms i) (hmod : M.Models ⟨j, y⟩ φ) :
    M.Models ⟨i, x⟩ φ := by
  have hb : (M.truthSet φ).base ≤ i := M.truthSet_base_le_iff.mpr hdef
  rw [M.models_def, Event.set_def, M.frame.mem_upwardsClosure_iff] at hmod ⊢
  obtain ⟨_, hy⟩ := hmod
  refine ⟨hb, ?_⟩
  rw [← hproj, ← M.frame.proj_comp hb hij y]
  exact hy

/-- Soundness of $\Lambda_{\mathrm{HMS}}$ theoremhood: every theorem of $\Lambda_{\mathrm{HMS}}$
is three-valued valid over the class of all HMS spaces. -/
theorem HMSTheorem.sound {Ag : Type u} {At : Type v} {φ : AwarenessFormula Ag At}
    (h : HMSTheorem φ)
    {SIdx : Type*} {Space : SIdx → Type*} [CompleteLattice SIdx] [∀ i, Nonempty (Space i)] :
    HMSValidOn (Set.univ : Set (HMSSpace Ag At SIdx Space)) φ := by
  induction h with
  | taut htaut =>
      rw [hmsValidOn_def]
      intro M _ w hdef
      exact htaut.hms_models M hdef
  | axSymm a ψ =>
      rw [hmsValidOn_def]
      intro M _ w hdef
      simp only [atoms_iff, atoms_aware, atoms_neg, Set.union_self] at hdef
      rw [M.models_iff_iff (φ := ψ.neg.aware a) (ψ := ψ.aware a) (by simp [hdef]) (by simp [hdef])]
      simp [M.models_aware_iff]
  | axConj a ψ χ =>
      rw [hmsValidOn_def]
      intro M _ w hdef
      simp only [atoms_iff, atoms_aware, atoms_and, Set.union_self] at hdef
      have hψ : ψ.atoms ⊆ M.definedAtoms w.1 := Set.subset_union_left.trans hdef
      have hχ : χ.atoms ⊆ M.definedAtoms w.1 := Set.subset_union_right.trans hdef
      rw [M.models_iff_iff (φ := (ψ.and χ).aware a) (ψ := (ψ.aware a).and (χ.aware a))
          (by simp [hdef]) (by simp [hdef]),
        M.models_and, M.models_aware_iff, M.models_aware_iff, M.models_aware_iff]
      simp only [atoms_and, Set.union_subset_iff]
      exact ⟨fun ⟨_, hall⟩ ↦ ⟨⟨hψ, fun v hv ↦ (hall v hv).1⟩, ⟨hχ, fun v hv ↦ (hall v hv).2⟩⟩,
        fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨⟨hψ, hχ⟩, fun v hv ↦ ⟨h1 v hv, h2 v hv⟩⟩⟩
  | axRefl a b ψ =>
      rw [hmsValidOn_def]
      intro M _ w hdef
      simp only [atoms_iff, atoms_aware, atoms_know, Set.union_self] at hdef
      rw [M.models_iff_iff (φ := ψ.aware a) (ψ := (ψ.know b).aware a)
        (by simp [hdef]) (by simp [hdef])]
      simp [M.models_aware_iff]
  | axT a ψ =>
      rw [hmsValidOn_def]
      intro M _ w hdef
      simp only [atoms_imp, atoms_know, Set.union_self] at hdef
      rw [M.models_imp_iff (φ := ψ.know a) (ψ := ψ) (by simp [hdef]) hdef, M.models_know]
      intro hknow
      obtain ⟨v, hv, hvw, hproj⟩ := M.frame.gref a w
      exact M.models_of_proj (hknow v hv) hvw hproj
  | ax4 a ψ =>
      rw [hmsValidOn_def]
      intro M _ w hdef
      simp only [atoms_imp, atoms_know, Set.union_self] at hdef
      rw [M.models_imp_iff (φ := ψ.know a) (ψ := (ψ.know a).know a)
        (by simp [hdef]) (by simp [hdef])]
      intro hknow
      rw [M.models_know] at hknow ⊢
      intro v hv
      rw [M.models_know]
      intro u hu
      rw [M.frame.stat a hv] at hu
      exact hknow u hu
  | mp _ _ ih₁ ih₂ =>
      rw [hmsValidOn_def]
      intro M hM ⟨i, x⟩ hdef
      obtain ⟨y, hy⟩ := M.frame.proj_surj (le_top : i ≤ ⊤) x
      have htop : ∀ χ : AwarenessFormula Ag At, χ.atoms ⊆ M.definedAtoms ⊤ :=
        fun _ _ _ ↦ M.mem_definedAtoms_iff.mpr le_top
      have h1 := (hmsValidOn_def _ _).mp ih₁ M hM ⟨⊤, y⟩ (htop _)
      have h2 := (hmsValidOn_def _ _).mp ih₂ M hM ⟨⊤, y⟩ (htop _)
      rw [M.models_imp_iff (htop _) (htop _)] at h1
      exact models_of_models_proj M le_top hy hdef (h1 h2)
  | rk a Δ ψ hsub _ ih =>
      rw [hmsValidOn_def]
      intro M hM w hdef
      have hΔmap : ∀ L : List (AwarenessFormula Ag At),
          (conjList (L.map (know a))).atoms = (conjList L).atoms := fun L ↦ by
        induction L with
        | nil => simp
        | cons η rest ihr =>
            simp only [List.map_cons, conjList_cons, atoms_and, atoms_know, ihr]
      simp only [atoms_imp, hΔmap Δ, atoms_know] at hdef
      have hΔdef : (conjList Δ).atoms ⊆ M.definedAtoms w.1 :=
        Set.subset_union_left.trans hdef
      have hψdef : ψ.atoms ⊆ M.definedAtoms w.1 := Set.subset_union_right.trans hdef
      rw [M.models_imp_iff (φ := conjList (Δ.map (know a))) (ψ := ψ.know a)
        (by rw [hΔmap Δ]; exact hΔdef) (by rw [atoms_know]; exact hψdef), M.models_know]
      intro hknow v hv
      have hvΔ : M.Models v (conjList Δ) := by
        rw [M.models_conjList_iff]
        intro η hη
        have hmem : know a η ∈ Δ.map (know a) := List.mem_map.mpr ⟨η, hη, rfl⟩
        exact (M.models_know w a η).mp ((M.models_conjList_iff w _).mp hknow _ hmem) v hv
      have hvΔdef : (conjList Δ).atoms ⊆ M.definedAtoms v.1 := M.atoms_subset_of_models hvΔ
      have hvψdef : ψ.atoms ⊆ M.definedAtoms v.1 := hsub.trans hvΔdef
      have himp := (hmsValidOn_def _ _).mp ih M hM v
        (by rw [atoms_imp]; exact Set.union_subset hvΔdef hvψdef)
      rw [M.models_imp_iff hvΔdef hvψdef] at himp
      exact himp hvΔ

/-- Soundness of finite-premise $\Lambda_{\mathrm{HMS}}$ derivability over HMS spaces. -/
theorem HMSProvable.sound {Ag : Type u} {At : Type v} {Γ : Set (AwarenessFormula Ag At)}
    {φ : AwarenessFormula Ag At} (h : HMSProvable Γ φ)
    {SIdx : Type*} {Space : SIdx → Type*} [CompleteLattice SIdx] [∀ i, Nonempty (Space i)]
    (M : HMSSpace Ag At SIdx Space) (w : Σ i, Space i)
    (hΓ : ∀ ψ ∈ Γ, M.Models w ψ) (hφ : φ.atoms ⊆ M.definedAtoms w.1) :
    M.Models w φ := by
  rcases h with ⟨Δ, hΔ, hd⟩
  have hΔmod : M.Models w (conjList Δ) :=
    (M.models_conjList_iff w Δ).mpr fun ψ hψ ↦ hΓ ψ (hΔ ψ hψ)
  have hΔdef : (conjList Δ).atoms ⊆ M.definedAtoms w.1 := M.atoms_subset_of_models hΔmod
  have himp := (hmsValidOn_def _ _).mp hd.sound M (Set.mem_univ M) w
    (by rw [atoms_imp]; exact Set.union_subset hΔdef hφ)
  rw [M.models_imp_iff hΔdef hφ] at himp
  exact himp hΔmod

private def unitHMSSpace (Ag : Type u) (At : Type v) :
    HMSSpace Ag At Unit (fun _ ↦ Unit) where
  frame :=
    { proj := fun _ x ↦ x
      proj_surj := fun _ x ↦ ⟨x, rfl⟩
      proj_self := fun _ _ ↦ rfl
      proj_comp := fun _ _ _ ↦ rfl
      poss := fun _ w ↦ {w}
      conf := fun _ w ↦ ⟨w.1, le_rfl, fun _ hv ↦ hv ▸ rfl⟩
      gref := fun _ w ↦ ⟨w, rfl, le_rfl, rfl⟩
      stat := fun _ _ _ hv ↦ hv ▸ rfl
      ppi := by
        intro _ _ _ _ _ _ ⟨_, _, hvu, _⟩
        exact ⟨⟨(), ()⟩, rfl, hvu, rfl⟩
      ppk := fun _ _ _ _ _ _ _ ↦ by simp }
  val := fun _ ↦ ⟨(), Set.univ⟩

/-- Falsum `⊥` is not a theorem of $\Lambda_{\mathrm{HMS}}$ for any `Ag` and `At`. -/
theorem not_hmsTheorem_bot (Ag : Type u) (At : Type v) :
    ¬ HMSTheorem (bot : AwarenessFormula Ag At) := by
  intro hbot
  have hvalid := (hmsValidOn_def _ _).mp hbot.sound (unitHMSSpace Ag At) (Set.mem_univ _)
    ⟨(), ()⟩ (by simp)
  exact (unitHMSSpace Ag At).not_models_bot ⟨(), ()⟩ hvalid

/-- The empty premise set is consistent in $\Lambda_{\mathrm{HMS}}$. -/
theorem hmsConsistent_empty (Ag : Type u) (At : Type v) :
    HMSConsistent (∅ : Set (AwarenessFormula Ag At)) := by
  rintro ⟨Δ, hΔ, hd⟩
  have hnil : Δ = [] := List.eq_nil_iff_forall_not_mem.mpr hΔ
  subst hnil
  exact not_hmsTheorem_bot Ag At
    (HMSTheorem.mp hd (hms_taut fun _ _ ↦ by simp only [conjList_nil, propEval_top]))

/-- Two-valued Halpern–Rêgo soundness of $\Lambda_{\mathrm{HMS}}$ theoremhood over partitional,
propositionally determined Fagin–Halpern awareness structures. -/
theorem HMSTheorem.sound_fh {Ag : Type u} {At : Type v} {φ : AwarenessFormula Ag At}
    (h : HMSTheorem φ) {W : Type*} [Nonempty W]
    (S : AwarenessStructure Ag At W (AwarenessFormula Ag At))
    (hgen : S.IsPropGenerated var atoms) (hka : S.KnowsAwareness)
    (heq : ∀ a, SetRel.IsRefl (S.rel a) ∧ SetRel.IsSymm (S.rel a) ∧
      SetRel.IsTrans (S.rel a))
    (w : W) : S.Models w φ := by
  have hgen' := (S.isPropGenerated_def var atoms).mp hgen
  have hka' := S.knowsAwareness_def.mp hka
  have heuc : ∀ a, (S.rel a).IsEuclidean := fun a u v z huv huz ↦
    (heq a).2.2.trans v u z ((heq a).2.1.symm u v huv) huz
  induction h generalizing w with
  | taut htaut => exact htaut.fh_models S w
  | axSymm a ψ =>
      rw [S.models_iff, S.models_aware_iff hgen (heuc a), S.models_aware_iff hgen (heuc a),
        hgen', hgen', atoms_neg]
  | axConj a ψ χ =>
      rw [S.models_iff, S.models_and, S.models_aware_iff hgen (heuc a),
        S.models_aware_iff hgen (heuc a), S.models_aware_iff hgen (heuc a), hgen', hgen', hgen']
      simp only [atoms_and, Set.mem_union]
      exact ⟨fun h ↦ ⟨fun p hp ↦ h p (Or.inl hp), fun p hp ↦ h p (Or.inr hp)⟩,
        fun ⟨h1, h2⟩ p hp ↦ hp.elim (h1 p) (h2 p)⟩
  | axRefl a b ψ =>
      rw [S.models_iff, S.models_aware_iff hgen (heuc a), S.models_aware_iff hgen (heuc a),
        hgen', hgen', atoms_know]
  | axT a ψ =>
      rw [S.models_imp, S.models_know]
      rintro ⟨_, hknow⟩
      exact hknow w ((heq a).1.refl w)
  | ax4 a ψ =>
      rw [S.models_imp, S.models_know]
      rintro ⟨hψ, hknow⟩
      rw [S.models_know]
      refine ⟨(hgen' a w (ψ.know a)).mpr fun p hp ↦
        (hgen' a w ψ).mp hψ p (by simpa only [atoms_know] using hp), fun v hwv ↦ ?_⟩
      exact (S.models_know v a ψ).mpr
        ⟨(hka' a w v hwv) ▸ hψ, fun u hvu ↦ hknow u ((heq a).2.2.trans w v u hwv hvu)⟩
  | mp _ _ ih₁ ih₂ =>
      exact (S.models_imp w _ _).mp (ih₁ w) (ih₂ w)
  | rk a Δ ψ hsub _ ih =>
      rw [S.models_imp, S.models_conjList, S.models_know]
      intro hknow
      refine ⟨(hgen' a w ψ).mpr fun p hp ↦ ?_, fun v hwv ↦ ?_⟩
      · have hpΔ : p ∈ (conjList Δ).atoms := hsub hp
        rw [atoms_conjList, Set.mem_iUnion₂] at hpΔ
        rcases hpΔ with ⟨χ, hχ, hpχ⟩
        have hχmod := hknow (χ.know a) (List.mem_map.mpr ⟨χ, hχ, rfl⟩)
        rw [S.models_know] at hχmod
        exact (hgen' a w χ).mp hχmod.1 p hpχ
      · have hvΔ : S.Models v (conjList Δ) := by
          rw [S.models_conjList]
          intro χ hχ
          have hχmod := hknow (χ.know a) (List.mem_map.mpr ⟨χ, hχ, rfl⟩)
          rw [S.models_know] at hχmod
          exact hχmod.2 v hwv
        exact (S.models_imp v (conjList Δ) ψ).mp (ih v) hvΔ

/-- Two-valued Halpern–Rêgo soundness of finite-premise derivability `HMSProvable` over
partitional, propositionally determined Fagin–Halpern awareness structures. -/
theorem HMSProvable.sound_fh {Ag : Type u} {At : Type v} {Γ : Set (AwarenessFormula Ag At)}
    {φ : AwarenessFormula Ag At} (h : HMSProvable Γ φ) {W : Type*} [Nonempty W]
    (S : AwarenessStructure Ag At W (AwarenessFormula Ag At))
    (hgen : S.IsPropGenerated var atoms) (hka : S.KnowsAwareness)
    (heq : ∀ a, SetRel.IsRefl (S.rel a) ∧ SetRel.IsSymm (S.rel a) ∧
      SetRel.IsTrans (S.rel a))
    (w : W) (hΓ : ∀ ψ ∈ Γ, S.Models w ψ) : S.Models w φ := by
  rcases h with ⟨Δ, hΔ, hd⟩
  have hΔmod : S.Models w (conjList Δ) :=
    (S.models_conjList w Δ).mpr fun ψ hψ ↦ hΓ ψ (hΔ ψ hψ)
  exact (S.models_imp w _ _).mp (hd.sound_fh S hgen hka heq w) hΔmod

end Soundness

end EpistemicAwareness
