module

public import PaperLib.Logic.ProofTheory.BaseExtension.Defs
public import PaperLib.ModelTheory.Arithmetic.FirstOrderProof

/-!
# Sandqvist's Base-Extension Semantics for Classical First-Order Logic

This module formalizes Sandqvist's inferentialist base-extension semantics for classical
first-order logic over an arbitrary first-order language `L : FirstOrder.Language.{u, v}`,
building on `PaperLib.Logic.ProofTheory.BaseExtension.Defs` and
`PaperLib.ModelTheory.Arithmetic.FirstOrderProof`.

An atomic base `AtomicBase L` is a set of flat (discharge-free) atomic inference rules
`FlatRule (ClosedAtom L)` over closed atomic formulas (`t₁ = t₂` and `R(t₁, …, tₙ)`). Support
`BaseSupports B φ` is defined by well-founded recursion on `logicDepth φ`, and consequence
`TheoryEntails Γ φ` is defined compactly over finite subsets `Δ ⊆ Γ`.

## Main definitions

- `PaperLib.BaseExtension.FlatRule`, `PaperLib.BaseExtension.FlatRule.ofAtom`,
  `PaperLib.BaseExtension.FlatRule.toAtomicRule`, `PaperLib.BaseExtension.FlatRule.map`,
  `PaperLib.BaseExtension.FlatDerives`: discharge-free atomic inference rules and derivability.
- `PaperLib.BaseExtension.Sandqvist.ClosedTerm`, `PaperLib.BaseExtension.Sandqvist.ClosedAtom`,
  `PaperLib.BaseExtension.Sandqvist.ClosedAtom.toSentence`,
  `PaperLib.BaseExtension.Sandqvist.AtomicBase`, `PaperLib.BaseExtension.Sandqvist.logicDepth`:
  closed terms, closed atomic sentences, atomic bases, and substitution-invariant logical depth.
- `PaperLib.BaseExtension.Sandqvist.BaseSupports`,
  `PaperLib.BaseExtension.Sandqvist.BaseEntailsFinset`,
  `PaperLib.BaseExtension.Sandqvist.EntailsFinset`,
  `PaperLib.BaseExtension.Sandqvist.TheoryEntails`: Sandqvist's support judgment and compact
  base-extension consequence.
- `PaperLib.BaseExtension.Sandqvist.IsTermGenerated`,
  `PaperLib.BaseExtension.Sandqvist.saturatedBase`: term-generated structures and their
  saturated atomic bases.

## Main results

- `PaperLib.BaseExtension.FlatRule.toAtomicRule_injective`,
  `PaperLib.BaseExtension.FlatDerives.mono_ctx`, `PaperLib.BaseExtension.FlatDerives.mono_base`,
  `PaperLib.BaseExtension.FlatDerives.cut`,
  `PaperLib.BaseExtension.FlatDerives.exists_finset_rules_subset`,
  `PaperLib.BaseExtension.FlatDerives.flatDerives_iff_atomicDerives`: structural laws, rule
  compactness, and equivalence with `AtomicDerives` on discharge-free embeddings.
- `PaperLib.BaseExtension.Sandqvist.BaseSupports.mono`,
  `PaperLib.BaseExtension.Sandqvist.BaseSupports.ex_falso`,
  `PaperLib.BaseExtension.Sandqvist.BaseSupports.dne`,
  `PaperLib.BaseExtension.Sandqvist.baseSupports_alls_iff`: base monotonicity, ex falso quodlibet,
  double-negation elimination, and universal-closure characterization.
- `PaperLib.BaseExtension.Sandqvist.baseSupports_saturatedBase_iff`: agreement between Sandqvist
  support in saturated bases of term-generated structures and classical Tarskian satisfaction.

## References

- Alexander V. Gheorghiu and David J. Pym, *Definite Formulae, Negation-as-Failure, and the
  Base-Extension Semantics of Intuitionistic Propositional Logic*, Bulletin of the Section of
  Logic 52 (2023), DOI `10.18778/0138-0680.2023.16`.
- Alexander V. Gheorghiu and David J. Pym, *From Proof-Theoretic Validity to Base-Extension
  Semantics for Intuitionistic Propositional Logic*, Studia Logica (2025),
  DOI `10.1007/s11225-024-10163-9`.
- Dirk van Dalen, *Logic and Structure*, Universitext, Springer (1980),
  DOI `10.1007/978-1-4471-4558-5`.
- Wilfrid Hodges, *A Shorter Model Theory*, Cambridge University Press (1997),
  ISBN `0521587131`.
- Katrin Tent and Martin Ziegler, *A Course in Model Theory*, Lecture Notes in Logic, Cambridge
  University Press (2012), DOI `10.1017/cbo9781139015417`.
-/

public section

universe u v

namespace PaperLib.BaseExtension

/-! ### 1. Flat Atomic Rules and Derivations -/

/-- A discharge-free atomic inference rule with a finite list of atomic `premises` and an
atomic `conclusion`. -/
@[ext]
structure FlatRule (At : Type u) where
  /-- The list of atomic premises of the rule. -/
  premises : List At
  /-- The atomic conclusion of the rule. -/
  conclusion : At

namespace FlatRule

/-- An atomic axiom concluding `p` from no premises. -/
@[expose]
def ofAtom {At : Type u} (p : At) : FlatRule At where
  premises := []
  conclusion := p

@[simp, grind =]
theorem premises_ofAtom {At : Type u} (p : At) : (ofAtom p).premises = [] := rfl

@[simp, grind =]
theorem conclusion_ofAtom {At : Type u} (p : At) : (ofAtom p).conclusion = p := rfl

/-- Embeds a discharge-free `FlatRule` into `AtomicRule` with empty discharged sets. -/
@[expose]
def toAtomicRule {At : Type u} (r : FlatRule At) : AtomicRule At where
  premises := r.premises.map (fun p ↦ ⟨∅, Set.finite_empty, p⟩)
  conclusion := r.conclusion

@[simp, grind =]
theorem premises_toAtomicRule {At : Type u} (r : FlatRule At) :
    r.toAtomicRule.premises = r.premises.map (fun p ↦ ⟨∅, Set.finite_empty, p⟩) := rfl

@[simp, grind =]
theorem conclusion_toAtomicRule {At : Type u} (r : FlatRule At) :
    r.toAtomicRule.conclusion = r.conclusion := rfl

/-- Embedding flat rules into `AtomicRule At` is injective. -/
theorem toAtomicRule_injective {At : Type u} :
    Function.Injective (toAtomicRule (At := At)) := by
  intro r₁ r₂ h
  have hp := congrArg AtomicRule.premises h
  simp only [premises_toAtomicRule] at hp
  have hinj : Function.Injective (fun p : At ↦ (⟨∅, Set.finite_empty, p⟩ : AtomicPremise At)) :=
    fun _ _ hab ↦ congrArg AtomicPremise.conclusion hab
  exact FlatRule.ext ((List.map_injective_iff.mpr hinj) hp) (congrArg AtomicRule.conclusion h)

/-- Image of a `FlatRule` along a map `f : At₁ → At₂`. -/
@[expose]
def map {At₁ : Type u} {At₂ : Type v} (f : At₁ → At₂) (r : FlatRule At₁) : FlatRule At₂ where
  premises := r.premises.map f
  conclusion := f r.conclusion

@[simp, grind =]
theorem premises_map {At₁ : Type u} {At₂ : Type v} (f : At₁ → At₂) (r : FlatRule At₁) :
    (r.map f).premises = r.premises.map f := rfl

@[simp, grind =]
theorem conclusion_map {At₁ : Type u} {At₂ : Type v} (f : At₁ → At₂) (r : FlatRule At₁) :
    (r.map f).conclusion = f r.conclusion := rfl

end FlatRule

/-- Derivability `FlatDerives B Γ p` of basic sentence `p` from hypotheses `Γ` using
discharge-free atomic rules from `B`. -/
inductive FlatDerives {At : Type u} (B : Set (FlatRule At)) : Set At → At → Prop
  /-- Hypothesis rule. -/
  | hyp {Γ : Set At} {p : At} : p ∈ Γ → FlatDerives B Γ p
  /-- Rule application. -/
  | rule {Γ : Set At} {r : FlatRule At} :
      r ∈ B → (∀ p ∈ r.premises, FlatDerives B Γ p) → FlatDerives B Γ r.conclusion

namespace FlatDerives

variable {At : Type u}

/-- Context weakening for flat atomic derivations. -/
theorem mono_ctx {B : Set (FlatRule At)} {Γ Γ' : Set At} {p : At}
    (hd : FlatDerives B Γ p) (hsub : Γ ⊆ Γ') : FlatDerives B Γ' p := by
  induction hd with
  | hyp hp => exact hyp (hsub hp)
  | rule hr _ ih => exact rule hr ih

/-- Base extension monotonicity for flat atomic derivations. -/
theorem mono_base {B B' : Set (FlatRule At)} {Γ : Set At} {p : At}
    (hd : FlatDerives B Γ p) (hsub : B ⊆ B') : FlatDerives B' Γ p := by
  induction hd with
  | hyp hp => exact hyp hp
  | rule hr _ ih => exact rule (hsub hr) ih

/-- Cut admissibility for flat atomic derivations. -/
theorem cut {B : Set (FlatRule At)} {Γ Δ : Set At} {q : At}
    (hd : FlatDerives B Δ q) (hΔ : ∀ x ∈ Δ, FlatDerives B Γ x) :
    FlatDerives B Γ q := by
  induction hd with
  | hyp hx => exact hΔ _ hx
  | rule hr _ ih => exact rule hr ih

/-- Finite rule compactness for flat atomic derivations. -/
theorem exists_finset_rules_subset {B : Set (FlatRule At)} {Γ : Set At} {p : At}
    (hd : FlatDerives B Γ p) :
    ∃ B₀ : Finset (FlatRule At), (B₀ : Set (FlatRule At)) ⊆ B ∧
      FlatDerives (B₀ : Set (FlatRule At)) Γ p := by
  classical
  induction hd with
  | hyp hp => exact ⟨∅, by simp, hyp hp⟩
  | rule hr _ ih =>
    rename_i r hprems
    choose f hfsub hfder using ih
    let B₀ : Finset (FlatRule At) :=
      insert r (r.premises.attach.toFinset.biUnion (fun x ↦ f x.1 x.2))
    refine ⟨B₀, ?_, rule (Finset.mem_insert_self r _) (fun p hp ↦ ?_)⟩
    · intro r' hr'
      rcases Finset.mem_insert.mp hr' with rfl | hr'
      · exact hr
      · obtain ⟨⟨p, hp⟩, _, hmem⟩ := Finset.mem_biUnion.mp hr'
        exact hfsub p hp hmem
    · refine (hfder p hp).mono_base (fun r' hr' ↦ Finset.mem_insert_of_mem ?_)
      exact Finset.mem_biUnion.mpr ⟨⟨p, hp⟩, List.mem_toFinset.mpr (List.mem_attach _ _), hr'⟩

/-- Equivalence between `FlatDerives B Γ p` and `AtomicDerives` on the embedded base
`FlatRule.toAtomicRule '' B`. -/
theorem flatDerives_iff_atomicDerives {B : Set (FlatRule At)} {Γ : Set At} {p : At} :
    FlatDerives B Γ p ↔ AtomicDerives (FlatRule.toAtomicRule '' B) Γ p := by
  constructor
  · intro hd
    induction hd with
    | hyp hp => exact AtomicDerives.hyp hp
    | rule hr _ ih =>
      refine AtomicDerives.rule (Set.mem_image_of_mem _ hr) (fun prem hp ↦ ?_)
      simp only [FlatRule.premises_toAtomicRule, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      simpa using ih q hq
  · intro hd
    induction hd with
    | hyp hp => exact hyp hp
    | rule hr _ ih =>
      obtain ⟨r₀, hr₀, rfl⟩ := hr
      refine rule hr₀ (fun q hq ↦ ?_)
      have hprem := ih ⟨∅, Set.finite_empty, q⟩ (by
        simp only [FlatRule.premises_toAtomicRule, List.mem_map]
        exact ⟨q, hq, rfl⟩)
      simpa using hprem

end FlatDerives

/-! ### 2. Sandqvist Base-Extension Semantics over First-Order Languages -/

namespace Sandqvist

open _root_.FirstOrder _root_.FirstOrder.Language
open PaperLib.FirstOrder.BoundedFormula (substBound)
open PaperLib.FirstOrder.Language.BoundedFormula
  (substLast substLast_def realize_substLast substBound_id substBound_substBound)

/-- Closed first-order terms of `L`. -/
abbrev ClosedTerm (L : Language.{u, v}) : Type u :=
  L.Term (Empty ⊕ Fin 0)

/-- Closed atomic sentences of `L` (equalities `t₁ = t₂` and relation applications `R(ts)`),
excluding the logical constant `⊥`. -/
inductive ClosedAtom (L : Language.{u, v}) : Type (max u v)
  /-- Atomic equality between two closed terms. -/
  | equal (t₁ t₂ : ClosedTerm L) : ClosedAtom L
  /-- Atomic relation symbol applied to closed terms. -/
  | rel {n : ℕ} (R : L.Relations n) (ts : Fin n → ClosedTerm L) : ClosedAtom L

namespace ClosedAtom

/-- Embeds a `ClosedAtom L` as an `L.Sentence`. -/
@[expose]
def toSentence {L : Language.{u, v}} : ClosedAtom L → L.Sentence
  | .equal t₁ t₂ => BoundedFormula.equal t₁ t₂
  | .rel R ts => BoundedFormula.rel R ts

@[simp, grind =]
theorem toSentence_equal {L : Language.{u, v}} (t₁ t₂ : ClosedTerm L) :
    (equal t₁ t₂).toSentence = BoundedFormula.equal t₁ t₂ := rfl

@[simp, grind =]
theorem toSentence_rel {L : Language.{u, v}} {n : ℕ} (R : L.Relations n)
    (ts : Fin n → ClosedTerm L) :
    (rel R ts).toSentence = BoundedFormula.rel R ts := rfl

/-- Embedding `ClosedAtom L` into `L.Sentence` is injective. -/
theorem toSentence_injective {L : Language.{u, v}} :
    Function.Injective (toSentence (L := L)) := by
  intro a b hab
  cases a with
  | equal t₁ t₂ =>
    cases b with
    | equal s₁ s₂ =>
      simp only [toSentence_equal, BoundedFormula.equal.injEq] at hab
      rw [hab.1, hab.2]
    | rel _ _ => simp only [toSentence_equal, toSentence_rel, reduceCtorEq] at hab
  | rel R ts =>
    cases b with
    | equal _ _ => simp only [toSentence_rel, toSentence_equal, reduceCtorEq] at hab
    | rel R' ts' =>
      simp only [toSentence_rel, BoundedFormula.rel.injEq] at hab
      rcases hab with ⟨rfl, hR, hts⟩
      cases eq_of_heq hR
      cases eq_of_heq hts
      rfl

end ClosedAtom

/-- An atomic base for `L` is a set of discharge-free atomic rules over `ClosedAtom L`. -/
abbrev AtomicBase (L : Language.{u, v}) : Type (max u v) :=
  Set (FlatRule (ClosedAtom L))

/-- Logical connective depth of a bounded formula (atoms and `⊥` have depth `0`), invariant under
term substitution. -/
@[expose]
def logicDepth {L : Language} {α : Type*} : ∀ {k : ℕ}, L.BoundedFormula α k → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp φ ψ => max (logicDepth φ) (logicDepth ψ) + 1
  | _, .all φ => logicDepth φ + 1

@[simp, grind =]
theorem logicDepth_falsum {L : Language} {α : Type*} {k : ℕ} :
    logicDepth (⊥ : L.BoundedFormula α k) = 0 := rfl

@[simp, grind =]
theorem logicDepth_equal {L : Language} {α : Type*} {k : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin k)) :
    logicDepth (BoundedFormula.equal t₁ t₂) = 0 := rfl

@[simp, grind =]
theorem logicDepth_rel {L : Language} {α : Type*} {k n : ℕ} (R : L.Relations n)
    (ts : Fin n → L.Term (α ⊕ Fin k)) :
    logicDepth (BoundedFormula.rel R ts) = 0 := rfl

@[simp, grind =]
theorem logicDepth_imp {L : Language} {α : Type*} {k : ℕ} (φ ψ : L.BoundedFormula α k) :
    logicDepth (φ ⟹ ψ) = max (logicDepth φ) (logicDepth ψ) + 1 := rfl

@[simp, grind =]
theorem logicDepth_all {L : Language} {α : Type*} {k : ℕ} (φ : L.BoundedFormula α (k + 1)) :
    logicDepth (∀' φ) = logicDepth φ + 1 := rfl

private lemma substBound_imp' {L : Language} {α : Type*} {n m : ℕ}
    (φ₁ φ₂ : L.BoundedFormula α n) (σ : Fin n → L.Term (α ⊕ Fin m)) :
    substBound (φ₁ ⟹ φ₂) σ = substBound φ₁ σ ⟹ substBound φ₂ σ := rfl

private lemma substBound_all' {L : Language} {α : Type*} {n m : ℕ}
    (φ : L.BoundedFormula α (n + 1)) (σ : Fin n → L.Term (α ⊕ Fin m)) :
    substBound (∀' φ) σ = ∀' (substBound φ
      (Fin.snoc (fun i : Fin n ↦ (σ i).relabel (Sum.map id Fin.castSucc)) (&(Fin.last m)))) :=
  rfl

@[simp]
theorem logicDepth_substBound {L : Language} {α : Type*} {n m : ℕ}
    (φ : L.BoundedFormula α n) (σ : Fin n → L.Term (α ⊕ Fin m)) :
    logicDepth (substBound φ σ) = logicDepth φ := by
  induction φ generalizing m with
  | falsum => rfl
  | equal _ _ => rfl
  | rel _ _ => rfl
  | imp _ _ ih₁ ih₂ => rw [substBound_imp', logicDepth_imp, ih₁, ih₂, logicDepth_imp]
  | all _ ih => rw [substBound_all', logicDepth_all, ih, logicDepth_all]

@[simp]
theorem logicDepth_substLast {L : Language} {α : Type*} {k : ℕ}
    (φ : L.BoundedFormula α (k + 1)) (t : L.Term (α ⊕ Fin k)) :
    logicDepth (substLast φ t) = logicDepth φ := by
  rw [substLast_def, logicDepth_substBound]

/-- Sandqvist's base-extension support judgment `B ⊩ φ` for closed formulas `φ : L.Sentence` over
an atomic base `B : AtomicBase L`. -/
@[expose]
def BaseSupports {L : Language.{u, v}} (B : AtomicBase L) (φ : L.Sentence) : Prop :=
  match φ with
  | .falsum => ∀ a : ClosedAtom L, FlatDerives B ∅ a
  | .equal t₁ t₂ => FlatDerives B ∅ (.equal t₁ t₂)
  | .rel R ts => FlatDerives B ∅ (.rel R ts)
  | .imp φ₁ φ₂ => ∀ C : AtomicBase L, B ⊆ C → BaseSupports C φ₁ → BaseSupports C φ₂
  | .all φ₁ => ∀ t : ClosedTerm L, BaseSupports B (substLast φ₁ t)
termination_by logicDepth φ
decreasing_by
  · exact Nat.lt_succ_of_le (le_max_left _ _)
  · exact Nat.lt_succ_of_le (le_max_right _ _)
  · rw [logicDepth_substLast]; exact Nat.lt_succ_self _

@[simp, grind =]
theorem baseSupports_falsum {L : Language.{u, v}} (B : AtomicBase L) :
    BaseSupports B (⊥ : L.Sentence) ↔ ∀ a : ClosedAtom L, FlatDerives B ∅ a := by
  rw [BaseSupports.eq_def]

@[simp, grind =]
theorem baseSupports_equal {L : Language.{u, v}} (B : AtomicBase L) (t₁ t₂ : ClosedTerm L) :
    BaseSupports B (BoundedFormula.equal t₁ t₂) ↔ FlatDerives B ∅ (.equal t₁ t₂) := by
  rw [BaseSupports.eq_def]

@[simp, grind =]
theorem baseSupports_bdEqual {L : Language.{u, v}} (B : AtomicBase L) (t₁ t₂ : ClosedTerm L) :
    BaseSupports B (t₁ =' t₂) ↔ FlatDerives B ∅ (.equal t₁ t₂) :=
  baseSupports_equal B t₁ t₂

@[simp, grind =]
theorem baseSupports_rel {L : Language.{u, v}} (B : AtomicBase L) {n : ℕ} (R : L.Relations n)
    (ts : Fin n → ClosedTerm L) :
    BaseSupports B (BoundedFormula.rel R ts) ↔ FlatDerives B ∅ (.rel R ts) := by
  rw [BaseSupports.eq_def]

@[simp, grind =]
theorem baseSupports_imp {L : Language.{u, v}} (B : AtomicBase L) (φ₁ φ₂ : L.Sentence) :
    BaseSupports B (φ₁ ⟹ φ₂) ↔
      ∀ C : AtomicBase L, B ⊆ C → BaseSupports C φ₁ → BaseSupports C φ₂ := by
  rw [BaseSupports.eq_def]

@[simp, grind =]
theorem baseSupports_all {L : Language.{u, v}} (B : AtomicBase L)
    (φ₁ : L.BoundedFormula Empty 1) :
    BaseSupports B (∀' φ₁) ↔ ∀ t : ClosedTerm L, BaseSupports B (substLast φ₁ t) := by
  rw [BaseSupports.eq_def]

@[simp, grind =]
theorem baseSupports_not {L : Language.{u, v}} (B : AtomicBase L) (φ : L.Sentence) :
    BaseSupports B (∼φ) ↔ ∀ C : AtomicBase L, B ⊆ C → BaseSupports C φ → BaseSupports C ⊥ :=
  baseSupports_imp B φ ⊥

/-- Every atomic base supports logical truth `⊤`. -/
@[simp]
theorem baseSupports_top {L : Language.{u, v}} (B : AtomicBase L) :
    BaseSupports B (⊤ : L.Sentence) := by
  change BaseSupports B ((⊥ : L.Sentence) ⟹ ⊥)
  rw [baseSupports_imp]
  exact fun _ _ h ↦ h

/-- Monotonicity of Sandqvist support under base extension. -/
theorem BaseSupports.mono {L : Language.{u, v}} {B C : AtomicBase L} (hsub : B ⊆ C)
    {φ : L.Sentence} (h : BaseSupports B φ) : BaseSupports C φ := by
  induction hdepth : logicDepth φ using Nat.strong_induction_on generalizing φ B C with
  | ind n ih =>
    cases φ with
    | falsum =>
      change BaseSupports B (⊥ : L.Sentence) at h
      change BaseSupports C (⊥ : L.Sentence)
      rw [baseSupports_falsum] at h ⊢
      exact fun a ↦ (h a).mono_base hsub
    | equal t₁ t₂ =>
      rw [baseSupports_equal] at h ⊢
      exact h.mono_base hsub
    | rel R ts =>
      rw [baseSupports_rel] at h ⊢
      exact h.mono_base hsub
    | imp φ₁ φ₂ =>
      rw [baseSupports_imp] at h ⊢
      exact fun D hCD h₁ ↦ h D (hsub.trans hCD) h₁
    | all φ₁ =>
      rw [baseSupports_all] at h ⊢
      intro t
      have hlt : logicDepth (substLast φ₁ t) < n := by
        rw [← hdepth, logicDepth_all, logicDepth_substLast]; exact Nat.lt_succ_self _
      exact ih _ hlt hsub (h t) rfl

/-- Ex falso quodlibet: any base supporting `⊥` supports every closed formula. -/
theorem BaseSupports.ex_falso {L : Language.{u, v}} {B : AtomicBase L}
    (hbot : BaseSupports B (⊥ : L.Sentence)) (φ : L.Sentence) : BaseSupports B φ := by
  induction hdepth : logicDepth φ using Nat.strong_induction_on generalizing φ B with
  | ind n ih =>
    cases φ with
    | falsum => exact hbot
    | equal t₁ t₂ =>
      rw [baseSupports_equal]; rw [baseSupports_falsum] at hbot; exact hbot _
    | rel R ts =>
      rw [baseSupports_rel]; rw [baseSupports_falsum] at hbot; exact hbot _
    | imp φ₁ φ₂ =>
      rw [baseSupports_imp]
      intro C hBC _
      have hlt : logicDepth φ₂ < n := by
        rw [← hdepth, logicDepth_imp]; exact Nat.lt_succ_of_le (le_max_right _ _)
      exact ih _ hlt (hbot.mono hBC) _ rfl
    | all φ₁ =>
      rw [baseSupports_all]
      intro t
      have hlt : logicDepth (substLast φ₁ t) < n := by
        rw [← hdepth, logicDepth_all, logicDepth_substLast]; exact Nat.lt_succ_self _
      exact ih _ hlt hbot _ rfl

private lemma flatDerives_insert_neg_rules {L : Language.{u, v}} {B : AtomicBase L}
    {a : ClosedAtom L} {q : ClosedAtom L}
    (hd : FlatDerives (B ∪ Set.range (fun b : ClosedAtom L ↦ ⟨[a], b⟩)) ∅ q) :
    FlatDerives B ∅ q ∨ FlatDerives B ∅ a := by
  have aux : ∀ Γ q, FlatDerives (B ∪ Set.range (fun b : ClosedAtom L ↦ ⟨[a], b⟩)) Γ q →
      Γ = ∅ → FlatDerives B ∅ q ∨ FlatDerives B ∅ a := by
    intro Γ q hd'
    induction hd' with
    | hyp hp => intro hΓ; subst hΓ; exact False.elim hp
    | rule hr _ ih =>
      intro hΓ
      rcases hr with hrB | ⟨b, rfl⟩
      · by_cases ha : FlatDerives B ∅ a
        · exact Or.inr ha
        · refine Or.inl (FlatDerives.rule hrB (fun p hp ↦ ?_))
          exact (ih p hp hΓ).resolve_right ha
      · exact (ih a (List.mem_singleton_self a) hΓ).elim Or.inr Or.inr
  exact aux ∅ q hd rfl

/-- Classical double-negation elimination in Sandqvist's semantics: `B ⊩ ∼∼φ` implies `B ⊩ φ`. -/
theorem BaseSupports.dne {L : Language.{u, v}} {B : AtomicBase L} {φ : L.Sentence}
    (h : BaseSupports B (∼∼φ)) : BaseSupports B φ := by
  induction hdepth : logicDepth φ using Nat.strong_induction_on generalizing φ B with
  | ind n ih =>
    cases φ with
    | falsum =>
      change BaseSupports B (∼∼(⊥ : L.Sentence)) at h
      rw [baseSupports_not] at h
      refine h B Set.Subset.rfl ?_
      rw [baseSupports_not]
      exact fun _ _ hbot ↦ hbot
    | equal t₁ t₂ =>
      rw [baseSupports_not] at h
      rw [baseSupports_equal]
      let C : AtomicBase L :=
        B ∪ Set.range (fun b : ClosedAtom L ↦ ⟨[.equal t₁ t₂], b⟩)
      have hC_not : BaseSupports C (∼(BoundedFormula.equal t₁ t₂)) := by
        rw [baseSupports_not]
        intro D hCD hD
        rw [baseSupports_equal] at hD
        rw [baseSupports_falsum]
        intro b
        refine FlatDerives.rule (hCD (Set.mem_union_right _ ⟨b, rfl⟩)) (fun p hp ↦ ?_)
        simp only [List.mem_singleton] at hp
        subst hp
        exact hD
      have hbot := h C Set.subset_union_left hC_not
      rw [baseSupports_falsum] at hbot
      rcases flatDerives_insert_neg_rules (hbot (.equal t₁ t₂)) with hd | hd <;> exact hd
    | rel R ts =>
      rw [baseSupports_not] at h
      rw [baseSupports_rel]
      let C : AtomicBase L :=
        B ∪ Set.range (fun b : ClosedAtom L ↦ ⟨[.rel R ts], b⟩)
      have hC_not : BaseSupports C (∼(BoundedFormula.rel R ts)) := by
        rw [baseSupports_not]
        intro D hCD hD
        rw [baseSupports_rel] at hD
        rw [baseSupports_falsum]
        intro b
        refine FlatDerives.rule (hCD (Set.mem_union_right _ ⟨b, rfl⟩)) (fun p hp ↦ ?_)
        simp only [List.mem_singleton] at hp
        subst hp
        exact hD
      have hbot := h C Set.subset_union_left hC_not
      rw [baseSupports_falsum] at hbot
      rcases flatDerives_insert_neg_rules (hbot (.rel R ts)) with hd | hd <;> exact hd
    | imp φ₁ φ₂ =>
      rw [baseSupports_imp]
      intro C hBC h₁
      have hlt : logicDepth φ₂ < n := by
        rw [← hdepth, logicDepth_imp]; exact Nat.lt_succ_of_le (le_max_right _ _)
      refine ih _ hlt ?_ rfl
      rw [baseSupports_not]
      intro D hCD hnot₂
      have hC_nn : BaseSupports C (∼∼(φ₁ ⟹ φ₂)) := h.mono hBC
      rw [baseSupports_not] at hC_nn
      refine hC_nn D hCD ?_
      rw [baseSupports_not]
      intro E hDE himp
      rw [baseSupports_imp] at himp
      have h₂ := himp E Set.Subset.rfl (h₁.mono (hCD.trans hDE))
      rw [baseSupports_not] at hnot₂
      exact hnot₂ E hDE h₂
    | all φ₁ =>
      rw [baseSupports_all]
      intro t
      have hlt : logicDepth (substLast φ₁ t) < n := by
        rw [← hdepth, logicDepth_all, logicDepth_substLast]; exact Nat.lt_succ_self _
      refine ih _ hlt ?_ rfl
      rw [baseSupports_not]
      intro C hBC hnot_inst
      rw [baseSupports_not] at h
      refine h C hBC ?_
      rw [baseSupports_not]
      intro D hCD hall
      rw [baseSupports_all] at hall
      rw [baseSupports_not] at hnot_inst
      exact hnot_inst D hCD (hall t)

/-- Characterization of double-negated support `B ⊩ ∼∼φ` as `B ⊩ φ`. -/
theorem baseSupports_not_not_iff {L : Language.{u, v}} (B : AtomicBase L) (φ : L.Sentence) :
    BaseSupports B (∼∼φ) ↔ BaseSupports B φ := by
  refine ⟨BaseSupports.dne, fun h ↦ ?_⟩
  rw [baseSupports_not]
  intro C hBC hnot
  rw [baseSupports_not] at hnot
  exact hnot C Set.Subset.rfl (h.mono hBC)

/-- Characterization of conjunction support `B ⊩ φ₁ ⊓ φ₂` as `B ⊩ φ₁ ∧ B ⊩ φ₂`. -/
@[simp]
theorem baseSupports_inf {L : Language.{u, v}} (B : AtomicBase L) (φ₁ φ₂ : L.Sentence) :
    BaseSupports B (φ₁ ⊓ φ₂) ↔ BaseSupports B φ₁ ∧ BaseSupports B φ₂ := by
  change BaseSupports B (∼(φ₁ ⟹ ∼φ₂)) ↔ BaseSupports B φ₁ ∧ BaseSupports B φ₂
  constructor
  · intro h
    rw [baseSupports_not] at h
    refine ⟨BaseSupports.dne ?_, BaseSupports.dne ?_⟩
    · rw [baseSupports_not]
      intro C hBC hn₁
      refine h C hBC ?_
      rw [baseSupports_imp]
      intro D hCD h₁
      rw [baseSupports_not] at hn₁
      exact (hn₁ D hCD h₁).ex_falso (∼φ₂)
    · rw [baseSupports_not]
      intro C hBC hn₂
      refine h C hBC ?_
      rw [baseSupports_imp]
      intro D hCD _
      exact hn₂.mono hCD
  · rintro ⟨h₁, h₂⟩
    rw [baseSupports_not]
    intro C hBC himp
    rw [baseSupports_imp] at himp
    have hn₂ := himp C Set.Subset.rfl (h₁.mono hBC)
    rw [baseSupports_not] at hn₂
    exact hn₂ C Set.Subset.rfl (h₂.mono hBC)

/-- Characterization of disjunction support `B ⊩ φ₁ ⊔ φ₂`. -/
@[simp]
theorem baseSupports_sup {L : Language.{u, v}} (B : AtomicBase L) (φ₁ φ₂ : L.Sentence) :
    BaseSupports B (φ₁ ⊔ φ₂) ↔
      ∀ C : AtomicBase L, B ⊆ C → BaseSupports C (∼φ₁) → BaseSupports C φ₂ := by
  change BaseSupports B (∼φ₁ ⟹ φ₂) ↔ _
  exact baseSupports_imp B (∼φ₁) φ₂

/-- Characterization of biconditional support `B ⊩ φ₁ ⇔ φ₂`. -/
theorem baseSupports_iff {L : Language.{u, v}} (B : AtomicBase L) (φ₁ φ₂ : L.Sentence) :
    BaseSupports B (φ₁ ⇔ φ₂) ↔ BaseSupports B (φ₁ ⟹ φ₂) ∧ BaseSupports B (φ₂ ⟹ φ₁) :=
  baseSupports_inf B (φ₁ ⟹ φ₂) (φ₂ ⟹ φ₁)

/-- Base-relativized consequence `Δ ⊩_B φ` for a finite set of sentences `Δ`. -/
@[expose]
def BaseEntailsFinset {L : Language.{u, v}} (B : AtomicBase L)
    (Δ : Finset L.Sentence) (φ : L.Sentence) : Prop :=
  ∀ C : AtomicBase L, B ⊆ C → (∀ ψ ∈ Δ, BaseSupports C ψ) → BaseSupports C φ

/-- Universal finite-premise consequence `Δ ⊩ φ` across all atomic bases. -/
@[expose]
def EntailsFinset {L : Language.{u, v}} (Δ : Finset L.Sentence) (φ : L.Sentence) : Prop :=
  ∀ B : AtomicBase L, BaseEntailsFinset B Δ φ

/-- Simplifies `EntailsFinset Δ φ` to all bases supporting every sentence in `Δ` supporting
`φ`. -/
theorem entailsFinset_iff {L : Language.{u, v}} {Δ : Finset L.Sentence} {φ : L.Sentence} :
    EntailsFinset Δ φ ↔ ∀ C : AtomicBase L, (∀ ψ ∈ Δ, BaseSupports C ψ) → BaseSupports C φ :=
  ⟨fun h C ↦ h C C Set.Subset.rfl, fun h _ C _ hC ↦ h C hC⟩

/-- Equivalence between universal `EntailsFinset Δ φ` and empty-base `BaseEntailsFinset ∅ Δ
φ`. -/
theorem entailsFinset_iff_baseEntailsFinset_empty {L : Language.{u, v}}
    {Δ : Finset L.Sentence} {φ : L.Sentence} :
    EntailsFinset Δ φ ↔ BaseEntailsFinset (∅ : AtomicBase L) Δ φ := by
  rw [entailsFinset_iff]
  dsimp [BaseEntailsFinset]
  simp only [Set.empty_subset, forall_true_left]

/-- Compact Sandqvist consequence `Γ ⊩ φ` for an arbitrary (possibly infinite) theory `Γ`. -/
@[expose]
def TheoryEntails {L : Language.{u, v}} (Γ : L.Theory) (φ : L.Sentence) : Prop :=
  ∃ Δ : Finset L.Sentence, (Δ : L.Theory) ⊆ Γ ∧ EntailsFinset Δ φ

namespace TheoryEntails

/-- Every sentence in `Γ` is entailed by `Γ`. -/
theorem mem {L : Language.{u, v}} {Γ : L.Theory} {φ : L.Sentence} (h : φ ∈ Γ) :
    TheoryEntails Γ φ :=
  ⟨{φ}, by simpa using h, entailsFinset_iff.mpr fun _ hC ↦ hC φ (Finset.mem_singleton_self φ)⟩

/-- Monotonicity of Sandqvist entailment under theory inclusion. -/
theorem mono {L : Language.{u, v}} {Γ₁ Γ₂ : L.Theory} (hsub : Γ₁ ⊆ Γ₂) {φ : L.Sentence}
    (h : TheoryEntails Γ₁ φ) : TheoryEntails Γ₂ φ :=
  let ⟨Δ, hΔ, hent⟩ := h
  ⟨Δ, hΔ.trans hsub, hent⟩

/-- Modus ponens for compact Sandqvist theory entailment. -/
theorem mp {L : Language.{u, v}} {Γ : L.Theory} {φ ψ : L.Sentence}
    (h₁ : TheoryEntails Γ (φ ⟹ ψ)) (h₂ : TheoryEntails Γ φ) : TheoryEntails Γ ψ := by
  classical
  obtain ⟨Δ₁, hΔ₁, hent₁⟩ := h₁
  obtain ⟨Δ₂, hΔ₂, hent₂⟩ := h₂
  refine ⟨Δ₁ ∪ Δ₂, by simpa [Finset.coe_union] using Set.union_subset hΔ₁ hΔ₂, ?_⟩
  rw [entailsFinset_iff]
  intro C hC
  have h1 := (entailsFinset_iff.mp hent₁) C fun δ hδ ↦ hC δ (Finset.mem_union_left Δ₂ hδ)
  have h2 := (entailsFinset_iff.mp hent₂) C fun δ hδ ↦ hC δ (Finset.mem_union_right Δ₁ hδ)
  rw [baseSupports_imp] at h1
  exact h1 C Set.Subset.rfl h2

/-- Ex falso quodlibet for compact Sandqvist theory entailment. -/
theorem ex_falso {L : Language.{u, v}} {Γ : L.Theory}
    (hbot : TheoryEntails Γ (⊥ : L.Sentence)) (φ : L.Sentence) : TheoryEntails Γ φ :=
  let ⟨Δ, hΔ, hent⟩ := hbot
  ⟨Δ, hΔ, entailsFinset_iff.mpr fun C hC ↦ ((entailsFinset_iff.mp hent) C hC).ex_falso φ⟩

/-- Double negation elimination for compact Sandqvist theory entailment. -/
theorem dne {L : Language.{u, v}} {Γ : L.Theory} {φ : L.Sentence}
    (h : TheoryEntails Γ (∼∼φ)) : TheoryEntails Γ φ :=
  let ⟨Δ, hΔ, hent⟩ := h
  ⟨Δ, hΔ, entailsFinset_iff.mpr fun C hC ↦ ((entailsFinset_iff.mp hent) C hC).dne⟩

/-- Soundness refutation: any base `B` supporting every sentence of `Γ` and failing to support `φ`
refutes `TheoryEntails Γ φ`. -/
theorem of_baseSupports {L : Language.{u, v}} {Γ : L.Theory} {B : AtomicBase L} {φ : L.Sentence}
    (hΓ : ∀ σ ∈ Γ, BaseSupports B σ) (hφ : ¬ BaseSupports B φ) : ¬ TheoryEntails Γ φ := by
  rintro ⟨Δ, hΔ, hent⟩
  exact hφ ((entailsFinset_iff.mp hent) B fun δ hδ ↦ hΓ δ (hΔ hδ))

/-- Any base `B` supporting every sentence of `Γ` and failing to support `⊥` refutes
`TheoryEntails Γ ⊥`. -/
theorem not_bot_of_baseSupports {L : Language.{u, v}} {Γ : L.Theory} {B : AtomicBase L}
    (hΓ : ∀ σ ∈ Γ, BaseSupports B σ) (hbot : ¬ BaseSupports B (⊥ : L.Sentence)) :
    ¬ TheoryEntails Γ (⊥ : L.Sentence) :=
  of_baseSupports hΓ hbot

end TheoryEntails

/-! ### 3. Saturated Bases Induced by Term-Generated Structures -/

/-- A structure `M` is *term-generated* over `L` if every element of `M` is the interpretation
of some closed `L`-term. -/
@[expose]
def IsTermGenerated (L : Language.{u, v}) (M : Type*) [L.Structure M] : Prop :=
  ∀ x : M, ∃ t : ClosedTerm L, t.realize (Sum.elim Empty.elim finZeroElim) = x

/-- The saturated atomic base `saturatedBase L M` of an `L`-structure `M`: it contains the
atomic axiom `⊢ a` for every closed atom `a` true in `M`, and the explosion rule `a ⊢ b` for
every closed atom `a` false in `M` and every closed atom `b`. -/
@[expose]
def saturatedBase (L : Language.{u, v}) (M : Type*) [L.Structure M] : AtomicBase L :=
  { r | (∃ a : ClosedAtom L, M ⊨ a.toSentence ∧ r = FlatRule.ofAtom a) ∨
        (∃ a b : ClosedAtom L, ¬ (M ⊨ a.toSentence) ∧ r = ⟨[a], b⟩) }

/-- Membership characterization for `saturatedBase L M`. -/
@[grind =]
theorem mem_saturatedBase_iff {L : Language.{u, v}} {M : Type*} [L.Structure M]
    (r : FlatRule (ClosedAtom L)) :
    r ∈ saturatedBase L M ↔
      (∃ a : ClosedAtom L, M ⊨ a.toSentence ∧ r = FlatRule.ofAtom a) ∨
      (∃ a b : ClosedAtom L, ¬ (M ⊨ a.toSentence) ∧ r = ⟨[a], b⟩) := Iff.rfl

private lemma flatDerives_saturatedBase_not_models {L : Language.{u, v}} {M : Type*}
    [L.Structure M] {q : ClosedAtom L}
    (hd : FlatDerives (saturatedBase L M) ∅ q) :
    M ⊨ q.toSentence := by
  have aux : ∀ Γ q, FlatDerives (saturatedBase L M) Γ q → Γ = ∅ → M ⊨ q.toSentence := by
    intro Γ q hd'
    induction hd' with
    | hyp hp => intro hΓ; subst hΓ; exact False.elim hp
    | rule hr _ ih =>
      intro hΓ
      rcases hr with ⟨a, ha, rfl⟩ | ⟨a, b, hna, rfl⟩
      · exact ha
      · exact absurd (ih a (List.mem_singleton_self a) hΓ) hna
  exact aux ∅ q hd rfl

private lemma flatDerives_iff_models_of_saturatedBase {L : Language.{u, v}} {M : Type*}
    [L.Structure M] {C : AtomicBase L} (hsub : saturatedBase L M ⊆ C)
    (hbot : ¬ BaseSupports C (⊥ : L.Sentence)) (a : ClosedAtom L) :
    FlatDerives C ∅ a ↔ M ⊨ a.toSentence := by
  constructor
  · intro hd
    by_contra hna
    apply hbot
    rw [baseSupports_falsum]
    intro b
    refine FlatDerives.rule (hsub (Or.inr ⟨a, b, hna, rfl⟩)) (fun p hp ↦ ?_)
    simp only [List.mem_singleton] at hp
    subst hp
    exact hd
  · intro ha
    refine FlatDerives.rule (hsub (Or.inl ⟨a, ha, rfl⟩)) (fun p hp ↦ ?_)
    simp at hp

/-- If `M` falsifies at least one closed atom of `L`, then `saturatedBase L M` does not support
`⊥`. -/
theorem not_baseSupports_bot_saturatedBase {L : Language.{u, v}} {M : Type*} [L.Structure M]
    (hne : ∃ a : ClosedAtom L, ¬ (M ⊨ a.toSentence)) :
    ¬ BaseSupports (saturatedBase L M) (⊥ : L.Sentence) := by
  rw [baseSupports_falsum]
  intro hbot
  obtain ⟨a, hna⟩ := hne
  exact hna (flatDerives_saturatedBase_not_models (hbot a))

/-- On any consistent extension `C ⊇ saturatedBase L M` of the saturated base of a
term-generated structure `M`, Sandqvist support agrees with classical satisfaction `M ⊨ φ`. -/
theorem baseSupports_iff_models_of_saturatedBase {L : Language.{u, v}} {M : Type*} [L.Structure M]
    (hgen : IsTermGenerated L M) {C : AtomicBase L} (hsub : saturatedBase L M ⊆ C)
    (hbot : ¬ BaseSupports C (⊥ : L.Sentence)) (φ : L.Sentence) :
    BaseSupports C φ ↔ M ⊨ φ := by
  induction hdepth : logicDepth φ using Nat.strong_induction_on generalizing φ C with
  | ind n ih =>
    cases φ with
    | falsum =>
      change BaseSupports C (⊥ : L.Sentence) ↔ M ⊨ (⊥ : L.Sentence)
      rw [Sentence.Realize]
      exact ⟨fun h ↦ absurd h hbot, False.elim⟩
    | equal t₁ t₂ =>
      rw [baseSupports_equal]
      simpa [Sentence.Realize, Formula.Realize, BoundedFormula.Realize] using
        flatDerives_iff_models_of_saturatedBase hsub hbot (.equal t₁ t₂)
    | rel R ts =>
      rw [baseSupports_rel]
      simpa [Sentence.Realize, Formula.Realize, BoundedFormula.Realize] using
        flatDerives_iff_models_of_saturatedBase hsub hbot (.rel R ts)
    | imp φ₁ φ₂ =>
      have hlt₁ : logicDepth φ₁ < n := by
        rw [← hdepth, logicDepth_imp]; exact Nat.lt_succ_of_le (le_max_left _ _)
      have hlt₂ : logicDepth φ₂ < n := by
        rw [← hdepth, logicDepth_imp]; exact Nat.lt_succ_of_le (le_max_right _ _)
      rw [baseSupports_imp]
      simp only [Sentence.Realize, Formula.Realize, BoundedFormula.Realize]
      constructor
      · intro h h1
        have hs1 := (ih _ hlt₁ hsub hbot _ rfl).mpr h1
        exact (ih _ hlt₂ hsub hbot _ rfl).mp (h C Set.Subset.rfl hs1)
      · intro h D hCD hs1
        by_cases hDbot : BaseSupports D (⊥ : L.Sentence)
        · exact hDbot.ex_falso φ₂
        · have hm1 := (ih _ hlt₁ (hsub.trans hCD) hDbot _ rfl).mp hs1
          exact (ih _ hlt₂ (hsub.trans hCD) hDbot _ rfl).mpr (h hm1)
    | all φ₁ =>
      rw [baseSupports_all]
      have hreal : ∀ t : ClosedTerm L,
          M ⊨ substLast φ₁ t ↔
            φ₁.Realize (Empty.elim : Empty → M)
              (Fin.snoc (finZeroElim : Fin 0 → M)
                (t.realize (Sum.elim (Empty.elim : Empty → M) (finZeroElim : Fin 0 → M)))) := by
        intro t
        have h : (substLast φ₁ t).Realize (default : Empty → M) (default : Fin 0 → M) ↔
            φ₁.Realize (default : Empty → M)
              (Fin.snoc (default : Fin 0 → M) (t.realize (Sum.elim default default))) :=
          realize_substLast (M := M) (φ := φ₁) (t := t)
            (v := (default : Empty → M)) (xs := (default : Fin 0 → M))
        change (substLast φ₁ t).Realize default default ↔ _ at *
        simp only [Subsingleton.elim (default : Empty → M) Empty.elim,
          Subsingleton.elim (default : Fin 0 → M) finZeroElim] at h ⊢
        exact h
      constructor
      · intro h
        rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all]
        intro x
        obtain ⟨t, rfl⟩ := hgen x
        have hlt : logicDepth (substLast φ₁ t) < n := by
          rw [← hdepth, logicDepth_all, logicDepth_substLast]; exact Nat.lt_succ_self _
        have hm := (ih _ hlt hsub hbot _ rfl).mp (h t)
        rw [hreal t] at hm
        simpa [Subsingleton.elim (default : Empty → M) Empty.elim,
          Subsingleton.elim (default : Fin 0 → M) finZeroElim] using hm
      · intro h t
        have hlt : logicDepth (substLast φ₁ t) < n := by
          rw [← hdepth, logicDepth_all, logicDepth_substLast]; exact Nat.lt_succ_self _
        refine (ih _ hlt hsub hbot _ rfl).mpr ?_
        rw [hreal t]
        rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all] at h
        simpa [Subsingleton.elim (default : Empty → M) Empty.elim,
          Subsingleton.elim (default : Fin 0 → M) finZeroElim] using
          h (t.realize (Sum.elim Empty.elim finZeroElim))

/-- Equivalence between Sandqvist support in `saturatedBase L M` and classical satisfaction `M ⊨ φ`
for any term-generated structure `M` refuting at least one closed atom. -/
theorem baseSupports_saturatedBase_iff {L : Language.{u, v}} {M : Type*} [L.Structure M]
    (hgen : IsTermGenerated L M) (hne : ∃ a : ClosedAtom L, ¬ (M ⊨ a.toSentence))
    (φ : L.Sentence) :
    BaseSupports (saturatedBase L M) φ ↔ M ⊨ φ :=
  baseSupports_iff_models_of_saturatedBase hgen Set.Subset.rfl
    (not_baseSupports_bot_saturatedBase hne) φ

/-! ### 4. Universal Closures and Substitution Helpers -/

private lemma closedTerm_relabel_castSucc_snoc {L : Language.{u, v}}
    (s t : ClosedTerm L) :
    (s.relabel (Sum.map id (Fin.castSucc : Fin 0 → Fin 1))).subst
      (Sum.elim (Term.var ∘ Sum.inl) (Fin.snoc (fun i : Fin 0 ↦ &i) t)) = s := by
  induction s with
  | var x => cases x with | inl e => exact e.elim | inr i => exact Fin.elim0 i
  | func _ _ ih => simp only [Term.relabel, Term.subst, ih]

private lemma substBound_snoc_relabel {L : Language.{u, v}} {k : ℕ}
    (φ : L.BoundedFormula Empty (k + 1)) (σ : Fin k → ClosedTerm L) (t : ClosedTerm L) :
    substLast (substBound φ
      (Fin.snoc (fun i : Fin k ↦ (σ i).relabel (Sum.map id Fin.castSucc))
        (Term.var (.inr (Fin.last 0))))) t =
      substBound φ (Fin.snoc σ t) := by
  rw [substLast_def, substBound_substBound]
  congr 1; funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Fin.snoc_last, Term.subst, Sum.elim_inr, Fin.last_zero]
    exact @Fin.snoc_last 0 (fun _ ↦ ClosedTerm L) t (fun j : Fin 0 ↦ Fin.elim0 j)
  · simp only [Fin.snoc_castSucc]
    exact closedTerm_relabel_castSucc_snoc (σ j) t

/-- Characterizes Sandqvist support of a universal closure `φ.alls` via closed-term
substitutions. -/
theorem baseSupports_alls_iff {L : Language.{u, v}} (B : AtomicBase L) :
    ∀ {n : ℕ} (φ : L.BoundedFormula Empty n),
      BaseSupports B φ.alls ↔ ∀ σ : Fin n → ClosedTerm L, BaseSupports B (substBound φ σ)
  | 0, φ => by
    change BaseSupports B φ ↔ ∀ σ : Fin 0 → ClosedTerm L, BaseSupports B (substBound φ σ)
    refine ⟨fun h σ ↦ ?_, fun h ↦ ?_⟩
    · have hσ : σ = (fun i : Fin 0 ↦ Term.var (.inr i)) := Subsingleton.elim _ _
      rw [hσ, substBound_id]; exact h
    · have h0 := h (fun i : Fin 0 ↦ Term.var (.inr i))
      rwa [substBound_id] at h0
  | n + 1, φ => by
    change BaseSupports B (∀' φ).alls ↔ _
    rw [baseSupports_alls_iff B (∀' φ)]
    constructor
    · intro h σ
      have h' := h (fun i ↦ σ (Fin.castSucc i))
      change BaseSupports B (∀' (substBound φ
        (Fin.snoc (fun i : Fin n ↦ ((σ (Fin.castSucc i)).relabel (Sum.map id Fin.castSucc)))
          (Term.var (.inr (Fin.last 0)))))) at h'
      rw [baseSupports_all] at h'
      have h'' := h' (σ (Fin.last n))
      rw [substBound_snoc_relabel] at h''
      have hsnoc : Fin.snoc (fun i : Fin n ↦ σ i.castSucc) (σ (Fin.last n)) = σ := by
        funext i; exact Fin.lastCases (by simp) (fun j ↦ by simp) i
      rwa [hsnoc] at h''
    · intro h σ
      change BaseSupports B (∀' (substBound φ
        (Fin.snoc (fun i : Fin n ↦ ((σ i).relabel (Sum.map id Fin.castSucc)))
          (Term.var (.inr (Fin.last 0))))))
      rw [baseSupports_all]
      intro t
      rw [substBound_snoc_relabel]
      exact h (Fin.snoc σ t)

/-! ### 5. Concrete Non-Vacuity Witnesses -/

private def natSuccLang : Language.{0, 0} where
  Functions
    | 0 => Unit
    | 1 => Unit
    | _ + 2 => Empty
  Relations _ := Empty

private noncomputable local instance instNatSuccLangStructure :
    natSuccLang.Structure ℕ where
  funMap {n} f x :=
    match n, f with
    | 0, () => 0
    | 1, () => x 0 + 1
    | _ + 2, f => Empty.elim f
  RelMap {_} r _ := Empty.elim r

private def natZeroTerm : ClosedTerm natSuccLang :=
  Term.func (l := 0) () finZeroElim

private def natSuccTerm (t : ClosedTerm natSuccLang) : ClosedTerm natSuccLang :=
  Term.func (l := 1) () (fun _ ↦ t)

private lemma natSuccLang_isTermGenerated : IsTermGenerated natSuccLang ℕ := by
  intro n
  induction n with
  | zero => exact ⟨natZeroTerm, rfl⟩
  | succ _ ih =>
    rcases ih with ⟨t, ht⟩
    refine ⟨natSuccTerm t, ?_⟩
    simp only [natSuccTerm, Term.realize, ht]
    rfl

private lemma natSuccLang_false_atom :
    ∃ a : ClosedAtom natSuccLang, ¬ (ℕ ⊨ a.toSentence) := by
  refine ⟨ClosedAtom.equal natZeroTerm (natSuccTerm natZeroTerm), ?_⟩
  simp [ClosedAtom.toSentence, natZeroTerm, natSuccTerm, Sentence.Realize, Formula.Realize,
    BoundedFormula.Realize, Term.realize]

example :
    ¬ Subsingleton ℕ ∧
      (IsTermGenerated natSuccLang ℕ ∧ ∃ a : ClosedAtom natSuccLang, ¬ (ℕ ⊨ a.toSentence)) ∧
      ¬ BaseSupports (saturatedBase natSuccLang ℕ) (⊥ : natSuccLang.Sentence) ∧
      (∀ φ : natSuccLang.Sentence, BaseSupports (saturatedBase natSuccLang ℕ) φ ↔ ℕ ⊨ φ) :=
  ⟨fun _ ↦ Nat.zero_ne_one (Subsingleton.elim 0 1),
    ⟨natSuccLang_isTermGenerated, natSuccLang_false_atom⟩,
    not_baseSupports_bot_saturatedBase natSuccLang_false_atom,
    baseSupports_saturatedBase_iff natSuccLang_isTermGenerated natSuccLang_false_atom⟩

example :
    ∃ C : AtomicBase natSuccLang, saturatedBase natSuccLang ℕ ⊆ C ∧
      ¬ BaseSupports C (⊥ : natSuccLang.Sentence) ∧
      ∀ φ : natSuccLang.Sentence, BaseSupports C φ ↔ ℕ ⊨ φ :=
  ⟨saturatedBase natSuccLang ℕ, Set.Subset.rfl,
    not_baseSupports_bot_saturatedBase natSuccLang_false_atom,
    baseSupports_iff_models_of_saturatedBase natSuccLang_isTermGenerated Set.Subset.rfl
      (not_baseSupports_bot_saturatedBase natSuccLang_false_atom)⟩

end Sandqvist

end PaperLib.BaseExtension
