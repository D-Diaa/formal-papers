module

public import Mathlib.ModelTheory.Complexity
public import TauCeti.ModelTheory.ModelExistence.ElementaryEmbedding
public import TauCeti.ModelTheory.ModelExistence.Presentation

import PaperLib.ModelTheory.Infinitary.Basic
import PaperLib.ModelTheory.Infinitary.Morleyization
import PaperLib.ModelTheory.Infinitary.MorleyReduction
import PaperLib.ModelTheory.UniversalAlgebra.PromiseCSP.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Relation
import Mathlib.ModelTheory.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto
import TauCeti.ModelTheory.Infinitary.CodedConnectives
import TauCeti.ModelTheory.Infinitary.FirstOrderImage
import TauCeti.ModelTheory.Infinitary.FormationClosed
import TauCeti.ModelTheory.Infinitary.Fragment
import TauCeti.ModelTheory.Infinitary.IndexCoding
import TauCeti.ModelTheory.Infinitary.Reindex
import TauCeti.ModelTheory.ModelExistence.Morleyization

/-!
# Infinitary Syntax, Fragment Subformula Closure, and Morleyization Interoperability Bridge

This module establishes the syntactic and semantic interoperability bridge connecting finitary
first-order formulas (`FirstOrder.Language.BoundedFormula`), countable and general infinitary
formulas (`FirstOrder.Language.BoundedFormulaω` and `FirstOrder.Language.BoundedFormulaInf`),
generated `L_{ω₁,ω}`-fragments (`FirstOrder.Language.Fragment.generated`), and first-order
Morleyization (`FirstOrder.Language.morleyize`, `FirstOrder.Language.morleyExpansion`,
`FirstOrder.Language.definingTheory`, `FirstOrder.Language.morleyTheory`).

All results are proved under standard Lean axioms, with full universe polymorphism over languages,
free-variable types, index carriers, and structures.

## Main declarations

- `ModelTheory.InfinitaryGaifmanInterop.toInf_injective`,
  `ModelTheory.InfinitaryGaifmanInterop.toOmega_injective`,
  `ModelTheory.InfinitaryGaifmanInterop.reindex_injective`,
  `ModelTheory.InfinitaryGaifmanInterop.boundedFormulaToInfEmbedding`,
  `ModelTheory.InfinitaryGaifmanInterop.boundedFormulaToOmegaEmbedding`,
  `ModelTheory.InfinitaryGaifmanInterop.boundedFormulaReindexEmbedding`,
  `ModelTheory.InfinitaryGaifmanInterop.boundedFormulaOmega_embed_infinitary`,
  `ModelTheory.InfinitaryGaifmanInterop.formulaOmega_embed_infinitary`,
  `ModelTheory.InfinitaryGaifmanInterop.sentenceOmega_embed_infinitary`.
- `ModelTheory.InfinitaryGaifmanInterop.IsSubformula`,
  `ModelTheory.InfinitaryGaifmanInterop.subformulaClosure`,
  `ModelTheory.InfinitaryGaifmanInterop.mem_fragmentGenerated_iff_exists_isSubformula`,
  `ModelTheory.InfinitaryGaifmanInterop.fragmentGenerated_closure_subformulas`.
- `ModelTheory.InfinitaryGaifmanInterop.canonicalMorleyExpansion_unique`,
  `ModelTheory.InfinitaryGaifmanInterop.canonicalMorleyExpansion_unique_of_fragment`,
  `ModelTheory.InfinitaryGaifmanInterop.canonicalMorleyExpansion_unique_firstOrder`,
  `ModelTheory.InfinitaryGaifmanInterop.elementaryEmbeddingToMorleyEmbedding`,
  `ModelTheory.InfinitaryGaifmanInterop.morleyEmbeddingToElementaryEmbedding`,
  `ModelTheory.InfinitaryGaifmanInterop.morleyEmbeddingEquivElementaryEmbedding`,
  `ModelTheory.InfinitaryGaifmanInterop.aElementary_iff_morleyEmbedding`.
- `ModelTheory.InfinitaryGaifmanInterop.morleyAtomicFormula`,
  `ModelTheory.InfinitaryGaifmanInterop.unMorleyizeFinitary`,
  `ModelTheory.InfinitaryGaifmanInterop.morleyize_quantifierFree_equiv_firstOrder`,
  `ModelTheory.InfinitaryGaifmanInterop.morleyize_firstOrder_quantifier_elimination`.
- `ModelTheory.InfinitaryGaifmanInterop.witness_fin2_order_morleyAtomic_and_subformula`,
  `ModelTheory.InfinitaryGaifmanInterop.witness_nat_ltLanguage_shift_not_morleyEmbedding`,
  `ModelTheory.InfinitaryGaifmanInterop.witness_fin2_morleyTheory_uniqueness_contrast`.
-/

public section

namespace ModelTheory.InfinitaryGaifmanInterop

open FirstOrder FirstOrder.Language PaperLib.FirstOrder.Language

universe u v u' uι uκ uμ w w' w''

/-! ## Section 1: Infinitary Syntax Embeddings and Carrier Transport -/

section SyntaxEmbeddings

variable {L : Language.{u, v}} {ι : Type uι} {κ : Type uκ} {μ : Type uμ} {α : Type u'}

/-- The embedding `BoundedFormula.toInf` of finitary bounded formulas into `L_{∞,ω}` is injective
at every branching carrier `ι`. -/
theorem toInf_injective {n : ℕ} :
    Function.Injective (BoundedFormula.toInf (L := L) (ι := ι) (α := α) (n := n)) := by
  intro φ ψ h
  induction φ <;> cases ψ <;> simp only [BoundedFormula.toInf_falsum, BoundedFormula.toInf_equal,
    BoundedFormula.toInf_rel, BoundedFormula.toInf_imp, BoundedFormula.toInf_all, reduceCtorEq,
    BoundedFormulaInf.equal.injEq, BoundedFormulaInf.rel.injEq, BoundedFormulaInf.imp.injEq,
    BoundedFormulaInf.all.injEq] at h
  · rfl
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · obtain ⟨rfl, hR, hts⟩ := h; cases hR; cases hts; rfl
  · rename_i ih₁ ih₂ _ _; rw [ih₁ h.1, ih₂ h.2]
  · rename_i ih _; rw [ih h]

/-- The embedding `BoundedFormula.toOmega` of finitary bounded formulas into `L_{ω₁,ω}` is
injective. -/
theorem toOmega_injective {n : ℕ} :
    Function.Injective (BoundedFormula.toOmega (L := L) (α := α) (n := n)) :=
  toInf_injective

/-- Transporting infinitary formulas along any index coding `c : TauCeti.IndexCoding ι κ` is
injective on syntax. -/
theorem reindex_injective (c : TauCeti.IndexCoding ι κ) {n : ℕ} :
    Function.Injective (BoundedFormulaInf.reindex (L := L) (α := α) (n := n) c) := by
  intro φ ψ h
  induction φ <;> cases ψ <;> simp only [BoundedFormulaInf.reindex_falsum,
    BoundedFormulaInf.reindex_equal, BoundedFormulaInf.reindex_rel, BoundedFormulaInf.reindex_imp,
    BoundedFormulaInf.reindex_all, BoundedFormulaInf.reindex_iSup, BoundedFormulaInf.reindex_iInf,
    BoundedFormulaInf.iSupAlong_def, BoundedFormulaInf.iInfAlong_def, reduceCtorEq,
    BoundedFormulaInf.equal.injEq, BoundedFormulaInf.rel.injEq, BoundedFormulaInf.imp.injEq,
    BoundedFormulaInf.all.injEq, BoundedFormulaInf.iSup.injEq, BoundedFormulaInf.iInf.injEq] at h
  · rfl
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · obtain ⟨rfl, hR, hts⟩ := h; cases hR; cases hts; rfl
  · rename_i ih₁ ih₂ _ _; rw [ih₁ h.1, ih₂ h.2]
  · rename_i ih _; rw [ih h]
  · rename_i ih _
    refine congrArg BoundedFormulaInf.iSup (funext fun i => ih i ?_)
    simpa only [TauCeti.IndexCoding.pad_encode] using congrFun h (c.encode i)
  · rename_i ih _
    refine congrArg BoundedFormulaInf.iInf (funext fun i => ih i ?_)
    simpa only [TauCeti.IndexCoding.pad_encode] using congrFun h (c.encode i)

/-- The bundled syntactic embedding of finitary bounded formulas into `L_{∞,ω}`. -/
def boundedFormulaToInfEmbedding (L : Language.{u, v}) (ι : Type uι) (α : Type u') (n : ℕ) :
    L.BoundedFormula α n ↪ L.BoundedFormulaInf ι α n :=
  ⟨BoundedFormula.toInf, toInf_injective⟩

/-- Definitional equation for `boundedFormulaToInfEmbedding`. -/
theorem boundedFormulaToInfEmbedding_def (L : Language.{u, v}) (ι : Type uι) (α : Type u')
    (n : ℕ) :
    boundedFormulaToInfEmbedding L ι α n = ⟨BoundedFormula.toInf, toInf_injective⟩ :=
  (rfl)

/-- Evaluation of `boundedFormulaToInfEmbedding`. -/
@[simp, grind =]
theorem boundedFormulaToInfEmbedding_apply (L : Language.{u, v}) (ι : Type uι) (α : Type u')
    (n : ℕ) (φ : L.BoundedFormula α n) :
    boundedFormulaToInfEmbedding L ι α n φ = BoundedFormula.toInf φ :=
  (rfl)

/-- The bundled syntactic embedding of finitary bounded formulas into `L_{ω₁,ω}`. -/
def boundedFormulaToOmegaEmbedding (L : Language.{u, v}) (α : Type u') (n : ℕ) :
    L.BoundedFormula α n ↪ L.BoundedFormulaω α n :=
  boundedFormulaToInfEmbedding L ℕ α n

/-- Definitional equation for `boundedFormulaToOmegaEmbedding`. -/
theorem boundedFormulaToOmegaEmbedding_def (L : Language.{u, v}) (α : Type u') (n : ℕ) :
    boundedFormulaToOmegaEmbedding L α n = boundedFormulaToInfEmbedding L ℕ α n :=
  (rfl)

/-- Evaluation of `boundedFormulaToOmegaEmbedding`. -/
@[simp, grind =]
theorem boundedFormulaToOmegaEmbedding_apply (L : Language.{u, v}) (α : Type u') (n : ℕ)
    (φ : L.BoundedFormula α n) :
    boundedFormulaToOmegaEmbedding L α n φ = φ.toOmega :=
  (rfl)

/-- The bundled syntactic embedding transporting `L_{∞,ω}` formulas along an index coding. -/
def boundedFormulaReindexEmbedding (L : Language.{u, v}) (c : TauCeti.IndexCoding ι κ)
    (α : Type u') (n : ℕ) :
    L.BoundedFormulaInf ι α n ↪ L.BoundedFormulaInf κ α n :=
  ⟨BoundedFormulaInf.reindex c, reindex_injective c⟩

/-- Definitional equation for `boundedFormulaReindexEmbedding`. -/
theorem boundedFormulaReindexEmbedding_def (L : Language.{u, v}) (c : TauCeti.IndexCoding ι κ)
    (α : Type u') (n : ℕ) :
    boundedFormulaReindexEmbedding L c α n = ⟨BoundedFormulaInf.reindex c, reindex_injective c⟩ :=
  (rfl)

/-- Evaluation of `boundedFormulaReindexEmbedding`. -/
@[simp, grind =]
theorem boundedFormulaReindexEmbedding_apply (L : Language.{u, v}) (c : TauCeti.IndexCoding ι κ)
    (α : Type u') (n : ℕ) (φ : L.BoundedFormulaInf ι α n) :
    boundedFormulaReindexEmbedding L c α n φ = BoundedFormulaInf.reindex c φ :=
  (rfl)

/-- Transporting along the identity index coding yields the identity embedding on formulas. -/
@[simp, grind =]
theorem boundedFormulaReindexEmbedding_id (L : Language.{u, v}) (ι : Type uι) (α : Type u')
    (n : ℕ) :
    boundedFormulaReindexEmbedding L (.id ι) α n = Function.Embedding.refl _ := by
  ext φ
  simp only [boundedFormulaReindexEmbedding_apply, BoundedFormulaInf.reindex_id,
    Function.Embedding.refl_apply]

/-- Transporting along a composite index coding is the composition of the syntactic embeddings. -/
@[simp, grind =]
theorem boundedFormulaReindexEmbedding_trans (L : Language.{u, v})
    (c₁ : TauCeti.IndexCoding ι κ) (c₂ : TauCeti.IndexCoding κ μ) (α : Type u') (n : ℕ) :
    boundedFormulaReindexEmbedding L (c₁.trans c₂) α n =
      (boundedFormulaReindexEmbedding L c₁ α n).trans (boundedFormulaReindexEmbedding L c₂ α n)
        := by
  ext φ
  simp only [boundedFormulaReindexEmbedding_apply, Function.Embedding.trans_apply,
    BoundedFormulaInf.reindex_trans]

/-- Embedding finitary formulas into `L_{ω₁,ω}` and reindexing along `c : IndexCoding ℕ ι`
recovers the direct embedding into `L_{∞,ω}`. -/
@[simp, grind =]
theorem boundedFormulaToOmegaEmbedding_trans_reindex (L : Language.{u, v})
    (c : TauCeti.IndexCoding ℕ ι) (α : Type u') (n : ℕ) :
    (boundedFormulaToOmegaEmbedding L α n).trans (boundedFormulaReindexEmbedding L c α n) =
      boundedFormulaToInfEmbedding L ι α n := by
  ext φ
  simp only [Function.Embedding.trans_apply, boundedFormulaToOmegaEmbedding_apply,
    boundedFormulaReindexEmbedding_apply, boundedFormulaToInfEmbedding_apply,
    BoundedFormulaInf.reindex_toInf]

/-- **Finitary-to-`L_{ω₁,ω}`-to-`L_{∞,ω}` embedding bridge.** Along any index coding
`c : TauCeti.IndexCoding ℕ ι`, composing `BoundedFormula.toOmega` with `BoundedFormulaInf.reindex c`
agrees syntactically with `BoundedFormula.toInf`, is injective, and preserves realization across
all `L`-structures `M : Type w`. -/
theorem boundedFormulaOmega_embed_infinitary {n : ℕ} (c : TauCeti.IndexCoding ℕ ι) :
    let f : L.BoundedFormula α n → L.BoundedFormulaInf ι α n :=
      fun φ => BoundedFormulaInf.reindex c φ.toOmega
    (∀ φ, f φ = BoundedFormula.toInf (ι := ι) φ) ∧
      Function.Injective f ∧
      (∀ (M : Type w) [L.Structure M] (φ : L.BoundedFormula α n) (v : α → M) (xs : Fin n → M),
        (f φ).Realize v xs ↔ φ.Realize v xs) :=
  ⟨fun φ => BoundedFormulaInf.reindex_toInf c φ,
    (reindex_injective c).comp toOmega_injective,
    fun _ _ φ v xs => by rw [BoundedFormulaInf.realize_reindex, BoundedFormula.realize_toInf]⟩

/-- Formula-level specialization (`n = 0`) of `boundedFormulaOmega_embed_infinitary`. -/
theorem formulaOmega_embed_infinitary (c : TauCeti.IndexCoding ℕ ι) :
    let f : L.Formula α → L.FormulaInf ι α := fun φ => BoundedFormulaInf.reindex c φ.toOmega
    (∀ φ, f φ = BoundedFormula.toInf (ι := ι) φ) ∧
      Function.Injective f ∧
      (∀ (M : Type w) [L.Structure M] (φ : L.Formula α) (v : α → M),
        FormulaInf.Realize (f φ) v ↔ φ.Realize v) :=
  ⟨fun φ => BoundedFormulaInf.reindex_toInf c φ,
    (reindex_injective c).comp toOmega_injective,
    fun _ _ φ v => by
      rw [FormulaInf.realize_def, BoundedFormulaInf.realize_reindex,
        BoundedFormula.realize_toInf, Formula.Realize]⟩

/-- Sentence-level specialization (`α = Empty`, `n = 0`) of `boundedFormulaOmega_embed_infinitary`.
-/
theorem sentenceOmega_embed_infinitary (c : TauCeti.IndexCoding ℕ ι) :
    let f : L.Sentence → L.SentenceInf ι := fun φ => BoundedFormulaInf.reindex c φ.toOmega
    (∀ φ, f φ = BoundedFormula.toInf (ι := ι) φ) ∧
      Function.Injective f ∧
      (∀ (M : Type w) [L.Structure M] (φ : L.Sentence),
        SentenceInf.Realize (f φ) M ↔ M ⊨ φ) :=
  ⟨fun φ => BoundedFormulaInf.reindex_toInf c φ,
    (reindex_injective c).comp toOmega_injective,
    fun M _ φ => by
      rw [SentenceInf.realize_def, FormulaInf.realize_def, BoundedFormulaInf.realize_reindex,
        BoundedFormula.realize_toInf, Sentence.Realize, Formula.Realize,
        Subsingleton.elim (Empty.elim : Empty → M) default]⟩

end SyntaxEmbeddings

/-! ## Section 2: Subformula Relation and Generated Fragment Closure -/

section SubformulasAndFragments

variable {L : Language.{u, v}}

/-- `IsSubformula p q` holds when the tagged `L_{ω₁,ω}` formula `p` is reached from `q` by
finitely many constructor-component steps (so `p` is a subformula of `q`). -/
inductive IsSubformula :
    (Σ n, L.BoundedFormulaω Empty n) → (Σ n, L.BoundedFormulaω Empty n) → Prop
  | refl (p) : IsSubformula p p
  | imp_left {p} {n : ℕ} {φ ψ : L.BoundedFormulaω Empty n} :
      IsSubformula p ⟨n, φ⟩ → IsSubformula p ⟨n, φ.imp ψ⟩
  | imp_right {p} {n : ℕ} {φ ψ : L.BoundedFormulaω Empty n} :
      IsSubformula p ⟨n, ψ⟩ → IsSubformula p ⟨n, φ.imp ψ⟩
  | all_body {p} {n : ℕ} {φ : L.BoundedFormulaω Empty (n + 1)} :
      IsSubformula p ⟨n + 1, φ⟩ → IsSubformula p ⟨n, φ.all⟩
  | iInf_comp {p} {n : ℕ} {φs : ℕ → L.BoundedFormulaω Empty n} (k : ℕ) :
      IsSubformula p ⟨n, φs k⟩ → IsSubformula p ⟨n, .iInf φs⟩
  | iSup_comp {p} {n : ℕ} {φs : ℕ → L.BoundedFormulaω Empty n} (k : ℕ) :
      IsSubformula p ⟨n, φs k⟩ → IsSubformula p ⟨n, .iSup φs⟩

/-- Single syntactic component step from parent formula `q` to immediate subformula `p`. -/
private inductive ImmediateSubformulaStep :
    (Σ n, L.BoundedFormulaω Empty n) → (Σ n, L.BoundedFormulaω Empty n) → Prop
  | imp_left {n : ℕ} (φ ψ : L.BoundedFormulaω Empty n) :
      ImmediateSubformulaStep ⟨n, φ.imp ψ⟩ ⟨n, φ⟩
  | imp_right {n : ℕ} (φ ψ : L.BoundedFormulaω Empty n) :
      ImmediateSubformulaStep ⟨n, φ.imp ψ⟩ ⟨n, ψ⟩
  | all_body {n : ℕ} (φ : L.BoundedFormulaω Empty (n + 1)) :
      ImmediateSubformulaStep ⟨n, φ.all⟩ ⟨n + 1, φ⟩
  | iInf_comp {n : ℕ} (φs : ℕ → L.BoundedFormulaω Empty n) (k : ℕ) :
      ImmediateSubformulaStep ⟨n, .iInf φs⟩ ⟨n, φs k⟩
  | iSup_comp {n : ℕ} (φs : ℕ → L.BoundedFormulaω Empty n) (k : ℕ) :
      ImmediateSubformulaStep ⟨n, .iSup φs⟩ ⟨n, φs k⟩

private theorem isSubformula_iff_reflTransGen {p q : Σ n, L.BoundedFormulaω Empty n} :
    IsSubformula p q ↔ Relation.ReflTransGen ImmediateSubformulaStep q p := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | imp_left _ ih => exact Relation.ReflTransGen.head (.imp_left _ _) ih
    | imp_right _ ih => exact Relation.ReflTransGen.head (.imp_right _ _) ih
    | all_body _ ih => exact Relation.ReflTransGen.head (.all_body _) ih
    | iInf_comp k _ ih => exact Relation.ReflTransGen.head (.iInf_comp _ k) ih
    | iSup_comp k _ ih => exact Relation.ReflTransGen.head (.iSup_comp _ k) ih
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl _
    | head hstep _ ih =>
      cases hstep with
      | imp_left _ _ => exact .imp_left ih
      | imp_right _ _ => exact .imp_right ih
      | all_body _ => exact .all_body ih
      | iInf_comp _ k => exact .iInf_comp k ih
      | iSup_comp _ k => exact .iSup_comp k ih

/-- Transitivity of the subformula relation. -/
theorem IsSubformula.trans {p q r : Σ n, L.BoundedFormulaω Empty n}
    (hpq : IsSubformula p q) (hqr : IsSubformula q r) : IsSubformula p r :=
  isSubformula_iff_reflTransGen.2
    ((isSubformula_iff_reflTransGen.1 hqr).trans (isSubformula_iff_reflTransGen.1 hpq))

/-- Every fragment is downward closed under `IsSubformula`. -/
theorem IsSubformula.mem_fragment {A : Fragment L} {p q : Σ n, L.BoundedFormulaω Empty n}
    (hpq : IsSubformula p q) (hq : q ∈ A) : p ∈ A := by
  induction hpq with
  | refl => exact hq
  | imp_left _ ih => exact ih (A.imp_left_mem hq)
  | imp_right _ ih => exact ih (A.imp_right_mem hq)
  | all_body _ ih => exact ih (A.all_mem hq)
  | iInf_comp k _ ih => exact ih (A.iInf_mem hq k)
  | iSup_comp k _ ih => exact ih (A.iSup_mem hq k)

/-- The subformula closure of a set `S` of tagged `L_{ω₁,ω}` formulas. -/
def subformulaClosure (S : Set (Σ n, L.BoundedFormulaω Empty n)) :
    Set (Σ n, L.BoundedFormulaω Empty n) :=
  {p | ∃ q ∈ S, IsSubformula p q}

/-- Definitional equation for `subformulaClosure`. -/
theorem subformulaClosure_def (S : Set (Σ n, L.BoundedFormulaω Empty n)) :
    subformulaClosure S = {p | ∃ q ∈ S, IsSubformula p q} :=
  (rfl)

/-- Membership in `subformulaClosure S` is equivalent to being a subformula of a member of `S`. -/
theorem mem_subformulaClosure_iff {S : Set (Σ n, L.BoundedFormulaω Empty n)}
    {p : Σ n, L.BoundedFormulaω Empty n} :
    p ∈ subformulaClosure S ↔ ∃ q ∈ S, IsSubformula p q :=
  Iff.rfl

/-- Every set of formulas is contained in its subformula closure. -/
theorem subset_subformulaClosure (S : Set (Σ n, L.BoundedFormulaω Empty n)) :
    S ⊆ subformulaClosure S :=
  fun p hp => ⟨p, hp, .refl p⟩

/-- Monotonicity of subformula closure. -/
theorem subformulaClosure_mono {S T : Set (Σ n, L.BoundedFormulaω Empty n)} (h : S ⊆ T) :
    subformulaClosure S ⊆ subformulaClosure T :=
  fun _ ⟨q, hq, hpq⟩ => ⟨q, h hq, hpq⟩

/-- Idempotence of subformula closure. -/
@[simp, grind =]
theorem subformulaClosure_idem (S : Set (Σ n, L.BoundedFormulaω Empty n)) :
    subformulaClosure (subformulaClosure S) = subformulaClosure S := by
  ext p
  exact ⟨fun ⟨_, ⟨r, hr, hqr⟩, hpq⟩ => ⟨r, hr, hpq.trans hqr⟩,
    fun hp => subset_subformulaClosure _ hp⟩

/-- Membership in `Fragment.generated S` coincides with being a subformula of a generator in `S`. -/
theorem mem_fragmentGenerated_iff_exists_isSubformula
    {S : Set (Σ n, L.BoundedFormulaω Empty n)} {p : Σ n, L.BoundedFormulaω Empty n} :
    p ∈ Fragment.generated S ↔ ∃ q ∈ S, IsSubformula p q := by
  constructor
  · intro hp
    rw [Fragment.mem_generated] at hp
    induction hp with
    | base h => exact ⟨_, h, .refl _⟩
    | imp_left _ ih =>
      obtain ⟨q, hq, h⟩ := ih
      exact ⟨q, hq, (IsSubformula.imp_left (.refl _)).trans h⟩
    | imp_right _ ih =>
      obtain ⟨q, hq, h⟩ := ih
      exact ⟨q, hq, (IsSubformula.imp_right (.refl _)).trans h⟩
    | all_body _ ih =>
      obtain ⟨q, hq, h⟩ := ih
      exact ⟨q, hq, (IsSubformula.all_body (.refl _)).trans h⟩
    | iInf_comp k _ ih =>
      obtain ⟨q, hq, h⟩ := ih
      exact ⟨q, hq, (IsSubformula.iInf_comp k (.refl _)).trans h⟩
    | iSup_comp k _ ih =>
      obtain ⟨q, hq, h⟩ := ih
      exact ⟨q, hq, (IsSubformula.iSup_comp k (.refl _)).trans h⟩
  · rintro ⟨q, hq, hpq⟩
    exact hpq.mem_fragment (Fragment.subset_generated S hq)

/-- The carrier set of `Fragment.generated S` equals `subformulaClosure S`. -/
theorem coe_fragmentGenerated_eq_subformulaClosure (S : Set (Σ n, L.BoundedFormulaω Empty n)) :
    ((Fragment.generated S : Fragment L) : Set (Σ n, L.BoundedFormulaω Empty n)) =
      subformulaClosure S :=
  Set.ext fun _ => mem_fragmentGenerated_iff_exists_isSubformula

/-- A fragment containing `φ.not` contains both `φ` and `⊥`. -/
theorem fragment_not_mem (A : Fragment L) {n : ℕ} {φ : L.BoundedFormulaω Empty n}
    (h : (⟨n, φ.not⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A) :
    (⟨n, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A ∧
      (⟨n, ⊥⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A :=
  ⟨A.imp_left_mem h, A.imp_right_mem h⟩

/-- A fragment containing `φ ⊓ ψ` contains both `φ` and `ψ`. -/
theorem fragment_inf_mem (A : Fragment L) {n : ℕ} {φ ψ : L.BoundedFormulaω Empty n}
    (h : (⟨n, φ ⊓ ψ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A) :
    (⟨n, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A ∧
      (⟨n, ψ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A := by
  rw [BoundedFormulaInf.inf_def] at h
  have h1 := (fragment_not_mem A h).1
  exact ⟨A.imp_left_mem h1, (fragment_not_mem A (A.imp_right_mem h1)).1⟩

/-- A fragment containing `φ ⊔ ψ` contains both `φ` and `ψ`. -/
theorem fragment_sup_mem (A : Fragment L) {n : ℕ} {φ ψ : L.BoundedFormulaω Empty n}
    (h : (⟨n, φ ⊔ ψ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A) :
    (⟨n, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A ∧
      (⟨n, ψ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A := by
  rw [BoundedFormulaInf.sup_def] at h
  exact ⟨(fragment_not_mem A (A.imp_left_mem h)).1, A.imp_right_mem h⟩

/-- A fragment containing `φ.iff ψ` contains both `φ` and `ψ`. -/
theorem fragment_iff_mem (A : Fragment L) {n : ℕ} {φ ψ : L.BoundedFormulaω Empty n}
    (h : (⟨n, φ.iff ψ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A) :
    (⟨n, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A ∧
      (⟨n, ψ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A := by
  rw [BoundedFormulaInf.iff_def] at h
  have h1 := (fragment_inf_mem A h).1
  exact ⟨A.imp_left_mem h1, A.imp_right_mem h1⟩

/-- A fragment containing `φ.ex` contains its body `φ`. -/
theorem fragment_ex_mem (A : Fragment L) {n : ℕ} {φ : L.BoundedFormulaω Empty (n + 1)}
    (h : (⟨n, φ.ex⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A) :
    (⟨n + 1, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A :=
  (fragment_not_mem A (A.all_mem (fragment_not_mem A h).1)).1

/-- A fragment containing the universal closure `φ.alls` contains `φ`. -/
theorem fragment_alls_mem (A : Fragment L) :
    ∀ {n : ℕ} {φ : L.BoundedFormulaω Empty n},
      (⟨0, φ.alls⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A →
        (⟨n, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A
  | 0, _, h => by simpa only [BoundedFormulaInf.alls_zero] using h
  | _ + 1, _, h =>
      A.all_mem (fragment_alls_mem A (by simpa only [BoundedFormulaInf.alls_succ] using h))

/-- A fragment containing the existential closure `φ.exs` contains `φ`. -/
theorem fragment_exs_mem (A : Fragment L) :
    ∀ {n : ℕ} {φ : L.BoundedFormulaω Empty n},
      (⟨0, φ.exs⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A →
        (⟨n, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A
  | 0, _, h => by simpa only [BoundedFormulaInf.exs_zero] using h
  | _ + 1, _, h =>
      fragment_ex_mem A (fragment_exs_mem A (by simpa only [BoundedFormulaInf.exs_succ] using h))

/-- A fragment containing `BoundedFormulaInf.exsLast φ` contains `φ`. -/
theorem fragment_exsLast_mem (A : Fragment L) {n : ℕ} :
    ∀ {k : ℕ} {φ : L.BoundedFormulaω Empty (n + k)},
      (⟨n, BoundedFormulaInf.exsLast φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A →
        (⟨n + k, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A
  | 0, _, h => by rw [BoundedFormulaInf.exsLast_zero] at h; exact h
  | _ + 1, _, h =>
      fragment_ex_mem A
        (fragment_exsLast_mem A (by simpa only [BoundedFormulaInf.exsLast_succ] using h))

/-- A fragment containing a coded conjunction `iInfAlong c φs` contains every branch `φs i`. -/
theorem fragment_iInfAlong_mem (A : Fragment L) {ι : Type uι} (c : TauCeti.IndexCoding ι ℕ)
    {n : ℕ} {φs : ι → L.BoundedFormulaω Empty n}
    (h : (⟨n, BoundedFormulaInf.iInfAlong c φs⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A) (i : ι) :
    (⟨n, φs i⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A := by
  rw [BoundedFormulaInf.iInfAlong_def] at h
  have hi := A.iInf_mem h (c.encode i)
  rwa [TauCeti.IndexCoding.pad_encode] at hi

/-- A fragment containing a coded disjunction `iSupAlong c φs` contains every branch `φs i`. -/
theorem fragment_iSupAlong_mem (A : Fragment L) {ι : Type uι} (c : TauCeti.IndexCoding ι ℕ)
    {n : ℕ} {φs : ι → L.BoundedFormulaω Empty n}
    (h : (⟨n, BoundedFormulaInf.iSupAlong c φs⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A) (i : ι) :
    (⟨n, φs i⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A := by
  rw [BoundedFormulaInf.iSupAlong_def] at h
  have hi := A.iSup_mem h (c.encode i)
  rwa [TauCeti.IndexCoding.pad_encode] at hi

/-- **Subformula and connective closure of generated fragments.** For every set `S` of tagged
`L_{ω₁,ω}` formulas, `Fragment.generated S` has carrier equal to `subformulaClosure S` and is closed
under decomposing `imp`, `not`, `⊓`, `⊔`, `iff`, `all`, `ex`, `alls`, `exs`, `exsLast`, `iInf`,
`iSup`, `iInfAlong`, and `iSupAlong`. -/
theorem fragmentGenerated_closure_subformulas (S : Set (Σ n, L.BoundedFormulaω Empty n)) :
    let A := Fragment.generated S
    ((A : Set (Σ n, L.BoundedFormulaω Empty n)) = subformulaClosure S) ∧
      (∀ {n} {φ ψ : L.BoundedFormulaω Empty n}, ⟨n, φ.imp ψ⟩ ∈ A → ⟨n, φ⟩ ∈ A ∧ ⟨n, ψ⟩ ∈ A) ∧
      (∀ {n} {φ : L.BoundedFormulaω Empty n}, ⟨n, φ.not⟩ ∈ A → ⟨n, φ⟩ ∈ A ∧ ⟨n, ⊥⟩ ∈ A) ∧
      (∀ {n} {φ ψ : L.BoundedFormulaω Empty n}, ⟨n, φ ⊓ ψ⟩ ∈ A → ⟨n, φ⟩ ∈ A ∧ ⟨n, ψ⟩ ∈ A) ∧
      (∀ {n} {φ ψ : L.BoundedFormulaω Empty n}, ⟨n, φ ⊔ ψ⟩ ∈ A → ⟨n, φ⟩ ∈ A ∧ ⟨n, ψ⟩ ∈ A) ∧
      (∀ {n} {φ ψ : L.BoundedFormulaω Empty n}, ⟨n, φ.iff ψ⟩ ∈ A → ⟨n, φ⟩ ∈ A ∧ ⟨n, ψ⟩ ∈ A) ∧
      (∀ {n} {φ : L.BoundedFormulaω Empty (n + 1)}, ⟨n, φ.all⟩ ∈ A → ⟨n + 1, φ⟩ ∈ A) ∧
      (∀ {n} {φ : L.BoundedFormulaω Empty (n + 1)}, ⟨n, φ.ex⟩ ∈ A → ⟨n + 1, φ⟩ ∈ A) ∧
      (∀ {n} {φ : L.BoundedFormulaω Empty n}, ⟨0, φ.alls⟩ ∈ A → ⟨n, φ⟩ ∈ A) ∧
      (∀ {n} {φ : L.BoundedFormulaω Empty n}, ⟨0, φ.exs⟩ ∈ A → ⟨n, φ⟩ ∈ A) ∧
      (∀ {n k} {φ : L.BoundedFormulaω Empty (n + k)},
        ⟨n, BoundedFormulaInf.exsLast φ⟩ ∈ A → ⟨n + k, φ⟩ ∈ A) ∧
      (∀ {n} {φs : ℕ → L.BoundedFormulaω Empty n}, ⟨n, .iInf φs⟩ ∈ A → ∀ k, ⟨n, φs k⟩ ∈ A) ∧
      (∀ {n} {φs : ℕ → L.BoundedFormulaω Empty n}, ⟨n, .iSup φs⟩ ∈ A → ∀ k, ⟨n, φs k⟩ ∈ A) ∧
      (∀ {n} (c : TauCeti.IndexCoding ℕ ℕ) {φs : ℕ → L.BoundedFormulaω Empty n},
        ⟨n, BoundedFormulaInf.iInfAlong c φs⟩ ∈ A → ∀ i, ⟨n, φs i⟩ ∈ A) ∧
      (∀ {n} (c : TauCeti.IndexCoding ℕ ℕ) {φs : ℕ → L.BoundedFormulaω Empty n},
        ⟨n, BoundedFormulaInf.iSupAlong c φs⟩ ∈ A → ∀ i, ⟨n, φs i⟩ ∈ A) :=
  ⟨coe_fragmentGenerated_eq_subformulaClosure S,
    fun h => ⟨(Fragment.generated S).imp_left_mem h, (Fragment.generated S).imp_right_mem h⟩,
    fun h => fragment_not_mem _ h,
    fun h => fragment_inf_mem _ h,
    fun h => fragment_sup_mem _ h,
    fun h => fragment_iff_mem _ h,
    fun h => (Fragment.generated S).all_mem h,
    fun h => fragment_ex_mem _ h,
    fun h => fragment_alls_mem _ h,
    fun h => fragment_exs_mem _ h,
    fun h => fragment_exsLast_mem _ h,
    fun h => (Fragment.generated S).iInf_mem h,
    fun h => (Fragment.generated S).iSup_mem h,
    fun {_} c {_} h i => fragment_iInfAlong_mem _ c h i,
    fun {_} c {_} h i => fragment_iSupAlong_mem _ c h i⟩

/-- Every subformula of an embedded finitary formula is itself the image of a finitary formula. -/
theorem isFinitary_of_isSubformula_toOmega {n : ℕ} {φ : L.BoundedFormula Empty n}
    {p : Σ m, L.BoundedFormulaω Empty m} (hp : IsSubformula p ⟨n, φ.toOmega⟩) :
    ∃ ψ : L.BoundedFormula Empty p.1, ψ.toOmega = p.2 :=
  Fragment.mem_firstOrder_iff.1 (hp.mem_fragment (Fragment.toOmega_mem_firstOrder φ))

/-- If every generator in `S` is finitary, then `Fragment.generated S ≤ Fragment.firstOrder L`. -/
theorem fragmentGenerated_le_firstOrder {S : Set (Σ n, L.BoundedFormulaω Empty n)}
    (hS : S ⊆ (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n))) :
    Fragment.generated S ≤ Fragment.firstOrder L :=
  Fragment.generated_le_iff.2 hS

/-- The first-order image fragment generates itself. -/
theorem fragmentGenerated_firstOrder_eq (L : Language.{u, v}) :
    Fragment.generated (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n)) =
      Fragment.firstOrder L :=
  Fragment.generated_coe (Fragment.firstOrder L)

/-- The fragment generated by the empty set is the bottom fragment. -/
theorem fragmentGenerated_empty_eq_bot (L : Language.{u, v}) :
    Fragment.generated (∅ : Set (Σ n, L.BoundedFormulaω Empty n)) = ⊥ :=
  le_antisymm (Fragment.generated_le_iff.2 (Set.empty_subset _)) bot_le

/-- Comparison with `Fragment.formationClosure`: `Fragment.generated S` lies below
`Fragment.formationClosure S`, and on `S = ∅` the inclusion is strict since
`Fragment.formationClosure ∅ = Fragment.firstOrder L`. -/
theorem fragmentGenerated_vs_formationClosure (S : Set (Σ n, L.BoundedFormulaω Empty n)) :
    Fragment.generated S ≤ Fragment.formationClosure S ∧
      Fragment.generated (∅ : Set (Σ n, L.BoundedFormulaω Empty n)) <
        Fragment.formationClosure (∅ : Set (Σ n, L.BoundedFormulaω Empty n)) := by
  refine ⟨Fragment.generated_le_formationClosure S, ?_⟩
  rw [fragmentGenerated_empty_eq_bot, Fragment.formationClosure_empty]
  refine lt_of_le_of_ne bot_le fun hEq => ?_
  have hmem : (⟨0, (BoundedFormula.falsum : L.Sentence).toOmega⟩ :
      Σ n, L.BoundedFormulaω Empty n) ∈ (⊥ : Fragment L) := by
    rw [hEq]
    exact Fragment.toOmega_mem_firstOrder BoundedFormula.falsum
  exact Fragment.notMem_bot _ hmem

/-- Every formation-closed fragment is closed under universal and existential closures `alls` and
`exs`. -/
theorem formationClosed_closed_under_quantifier_prefixes {A : Fragment L}
    (hA : A.FormationClosed) {n : ℕ} (φ : L.BoundedFormulaω Empty n)
    (hφ : (⟨n, φ⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A) :
    (⟨0, φ.alls⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A ∧
      (⟨0, φ.exs⟩ : Σ n, L.BoundedFormulaω Empty n) ∈ A :=
  ⟨BoundedFormulaInf.close_alls (P := fun {m} ψ => (⟨m, ψ⟩ : Σ k, L.BoundedFormulaω Empty k) ∈ A)
      (fun {_ _} h => hA.all_mem h) hφ,
    BoundedFormulaInf.close_exs (P := fun {m} ψ => (⟨m, ψ⟩ : Σ k, L.BoundedFormulaω Empty k) ∈ A)
      (fun {_ _} h => hA.ex_mem h) hφ⟩

end SubformulasAndFragments

/-! ## Section 3: Canonical Unique Expansion and Elementary Embedding Equivalence -/

section CanonicalExpansionAndEmbeddings

variable {L : Language.{u, v}}

/-- **Uniqueness of the canonical Morley expansion modulo `definingTheory Φ`.** Every `L`-structure
`M` admits a unique expansion `S` along `lhomMorleyize Φ` that models `definingTheory Φ`, namely
`morleyExpansion Φ M`. -/
theorem canonicalMorleyExpansion_unique (Φ : Set (Σ n, L.BoundedFormulaω Empty n))
    (M : Type w) [L.Structure M] :
    ∃! S : (morleyize L Φ).Structure M,
      @LHom.IsExpansionOn L (morleyize L Φ) (lhomMorleyize Φ) M _ S ∧
        @Theoryω.Model (morleyize L Φ) (definingTheory Φ) M S := by
  refine ⟨morleyExpansion Φ M, ⟨isExpansionOn_morleyExpansion, definingTheory_model⟩, ?_⟩
  rintro S ⟨hExp, hMod⟩
  let _ := hExp
  exact eq_morleyExpansion_of_model_definingTheory S hMod

/-- **Uniqueness of the canonical Morley expansion via the first-order presentation.** For any
fragment `A : Fragment L`, `morleyExpansion A M` is the unique expansion of `M` along
`lhomMorleyize A` that models `morleyTheory A` and omits every obstruction type in `morleyTypes A`.
-/
theorem canonicalMorleyExpansion_unique_of_fragment (A : Fragment L)
    (M : Type w) [L.Structure M] :
    ∃! S : (morleyize L A).Structure M,
      @LHom.IsExpansionOn L (morleyize L A)
        (lhomMorleyize (A : Set (Σ n, L.BoundedFormulaω Empty n))) M _ S ∧
        @Theory.Model (morleyize L A) M S (morleyTheory A) ∧
        ∀ p ∈ morleyTypes A,
          @OmitsType (morleyize L A) M S p.1 (BoundedFormula.toOmega '' p.2) := by
  refine ⟨morleyExpansion (A : Set (Σ n, L.BoundedFormulaω Empty n)) M,
    ⟨isExpansionOn_morleyExpansion, morleyTheory_model A,
      fun _ hp => morleyExpansion_omitsType_of_mem_morleyTypes A hp⟩, ?_⟩
  rintro S ⟨hExp, hMod, hOmit⟩
  let _ := S
  let _ := hExp
  exact (model_morleyTheory_and_omitsType_iff_eq_morleyExpansion A).1 ⟨hMod, hOmit⟩

/-- The first-order image fragment has no infinitary constructors and therefore no obstruction
types. -/
theorem morleyTypes_firstOrder_eq_empty (L : Language.{u, v}) :
    morleyTypes (Fragment.firstOrder L) = ∅ := by
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hp
  rcases (mem_morleyTypes_iff (Fragment.firstOrder L)).1 hp with
    ⟨n, φs, hφ, _⟩ | ⟨n, φs, hφ, _⟩
  · obtain ⟨χ, hχ⟩ := Fragment.mem_firstOrder_iff.1 hφ
    cases χ <;> simp only [BoundedFormula.toOmega, BoundedFormula.toInf_falsum,
      BoundedFormula.toInf_equal, BoundedFormula.toInf_rel, BoundedFormula.toInf_imp,
      BoundedFormula.toInf_all, reduceCtorEq] at hχ
  · obtain ⟨χ, hχ⟩ := Fragment.mem_firstOrder_iff.1 hφ
    cases χ <;> simp only [BoundedFormula.toOmega, BoundedFormula.toInf_falsum,
      BoundedFormula.toInf_equal, BoundedFormula.toInf_rel, BoundedFormula.toInf_imp,
      BoundedFormula.toInf_all, reduceCtorEq] at hχ

/-- **Uniqueness of the canonical first-order Morley expansion without omitted types.** For
`Fragment.firstOrder L`, the first-order theory `morleyTheory (Fragment.firstOrder L)` alone
uniquely characterizes `morleyExpansion (Fragment.firstOrder L) M` among expansions of `M`. -/
theorem canonicalMorleyExpansion_unique_firstOrder (M : Type w) [L.Structure M] :
    ∃! S : (morleyize L (Fragment.firstOrder L)).Structure M,
      @LHom.IsExpansionOn L (morleyize L (Fragment.firstOrder L))
        (lhomMorleyize (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n))) M _ S ∧
        @Theory.Model (morleyize L (Fragment.firstOrder L)) M S
          (morleyTheory (Fragment.firstOrder L)) := by
  obtain ⟨S₀, ⟨hExp₀, hMod₀, _⟩, hUniq⟩ :=
    canonicalMorleyExpansion_unique_of_fragment (Fragment.firstOrder L) M
  refine ⟨S₀, ⟨hExp₀, hMod₀⟩, fun S ⟨hExp, hMod⟩ => hUniq S ⟨hExp, hMod, fun p hp => ?_⟩⟩
  rw [morleyTypes_firstOrder_eq_empty] at hp
  exact hp.elim

section Embeddings

variable {Φ : Set (Σ n, L.BoundedFormulaω Empty n)}
  {M : Type w} {N : Type w'} {P : Type w''} [L.Structure M] [L.Structure N] [L.Structure P]

/-- Lifting an elementary embedding `f : N ↪ₑ[L] M` to a plain embedding of canonical Morley
expansions for any family `Φ ⊆ Fragment.firstOrder L`. -/
def elementaryEmbeddingToMorleyEmbedding
    (hΦ : Φ ⊆ (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n))) (f : N ↪ₑ[L] M) :
    @Embedding (morleyize L Φ) N M (morleyExpansion Φ N) (morleyExpansion Φ M) :=
  let _ := morleyExpansion Φ N
  let _ := morleyExpansion Φ M
  { toFun := f
    inj' := f.injective
    map_fun' := fun F x => by
      have hN := morleyExpansion_funMap (L := L) (Φ := Φ) (M := N) F x
      have hM := morleyExpansion_funMap (L := L) (Φ := Φ) (M := M) F (f ∘ x)
      exact (congrArg f hN).trans ((f.map_fun F x).trans hM.symm)
    map_rel' := fun R x => by
      rcases R with R | ⟨φ, hφ⟩
      · rw [morleyExpansion_relMap_inl, morleyExpansion_relMap_inl]
        exact f.map_rel R x
      · obtain ⟨χ, rfl⟩ := Fragment.mem_firstOrder_iff.1 (hΦ hφ)
        change (morleyExpansion Φ M).RelMap (morleyRel χ.toOmega hφ) (f ∘ x) ↔
          (morleyExpansion Φ N).RelMap (morleyRel χ.toOmega hφ) x
        simp only [morleyExpansion_relMap_morleyRel, BoundedFormula.realize_toInf]
        have hmap := f.map_boundedFormula χ Empty.elim x
        rwa [Subsingleton.elim (f ∘ (Empty.elim : Empty → N)) Empty.elim] at hmap }

/-- Definitional equation for the underlying function of `elementaryEmbeddingToMorleyEmbedding`. -/
theorem elementaryEmbeddingToMorleyEmbedding_def
    (hΦ : Φ ⊆ (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n))) (f : N ↪ₑ[L] M) :
    ⇑(elementaryEmbeddingToMorleyEmbedding hΦ f) = ⇑f :=
  (rfl)

/-- Pointwise evaluation of `elementaryEmbeddingToMorleyEmbedding`. -/
@[simp, grind =]
theorem elementaryEmbeddingToMorleyEmbedding_apply
    (hΦ : Φ ⊆ (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n)))
    (f : N ↪ₑ[L] M) (x : N) :
    elementaryEmbeddingToMorleyEmbedding hΦ f x = f x :=
  (rfl)

/-- `elementaryEmbeddingToMorleyEmbedding` preserves identity embeddings. -/
@[simp, grind =]
theorem elementaryEmbeddingToMorleyEmbedding_refl
    (hΦ : Φ ⊆ (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n))) :
    elementaryEmbeddingToMorleyEmbedding hΦ (ElementaryEmbedding.refl L M) =
      @Embedding.refl (morleyize L Φ) M (morleyExpansion Φ M) := by
  let _ := morleyExpansion Φ M
  ext x; rfl

/-- `elementaryEmbeddingToMorleyEmbedding` preserves composition of elementary embeddings. -/
@[simp, grind =]
theorem elementaryEmbeddingToMorleyEmbedding_comp
    (hΦ : Φ ⊆ (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n)))
    (g : N ↪ₑ[L] P) (f : M ↪ₑ[L] N) :
    elementaryEmbeddingToMorleyEmbedding hΦ (g.comp f) =
      @Embedding.comp (morleyize L Φ) M N (morleyExpansion Φ M) (morleyExpansion Φ N)
        P (morleyExpansion Φ P) (elementaryEmbeddingToMorleyEmbedding hΦ g)
        (elementaryEmbeddingToMorleyEmbedding hΦ f) := by
  let _ := morleyExpansion Φ M
  let _ := morleyExpansion Φ N
  let _ := morleyExpansion Φ P
  ext x; rfl

/-- Restricting a plain embedding of canonical Morley expansions to an elementary embedding of the
underlying `L`-structures whenever `Fragment.firstOrder L ⊆ Φ`. -/
def morleyEmbeddingToElementaryEmbedding
    (hΦ : (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n)) ⊆ Φ)
    (g : @Embedding (morleyize L Φ) N M (morleyExpansion Φ N) (morleyExpansion Φ M)) :
    N ↪ₑ[L] M :=
  let _ := morleyExpansion Φ N
  let _ := morleyExpansion Φ M
  { toFun := g
    map_formula' := fun n φ x => by
      have hmem : (⟨n, (BoundedFormula.relabel Sum.inr φ).toOmega⟩ :
          Σ m, L.BoundedFormulaω Empty m) ∈ Φ :=
        hΦ (Fragment.toOmega_mem_firstOrder (BoundedFormula.relabel Sum.inr φ))
      have hrel := g.map_rel (morleyRel _ hmem) x
      simpa only [morleyExpansion_relMap_morleyRel, BoundedFormula.realize_toInf,
        Formula.realize_relabel_sumInr] using hrel }

/-- Definitional equation for the underlying function of `morleyEmbeddingToElementaryEmbedding`. -/
theorem morleyEmbeddingToElementaryEmbedding_def
    (hΦ : (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n)) ⊆ Φ)
    (g : @Embedding (morleyize L Φ) N M (morleyExpansion Φ N) (morleyExpansion Φ M)) :
    ⇑(morleyEmbeddingToElementaryEmbedding hΦ g) = ⇑g :=
  (rfl)

/-- Pointwise evaluation of `morleyEmbeddingToElementaryEmbedding`. -/
@[simp, grind =]
theorem morleyEmbeddingToElementaryEmbedding_apply
    (hΦ : (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n)) ⊆ Φ)
    (g : @Embedding (morleyize L Φ) N M (morleyExpansion Φ N) (morleyExpansion Φ M)) (x : N) :
    morleyEmbeddingToElementaryEmbedding hΦ g x = g x :=
  (rfl)

/-- `morleyEmbeddingToElementaryEmbedding` preserves identity embeddings. -/
@[simp, grind =]
theorem morleyEmbeddingToElementaryEmbedding_refl
    (hΦ : (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n)) ⊆ Φ) :
    morleyEmbeddingToElementaryEmbedding hΦ
        (@Embedding.refl (morleyize L Φ) M (morleyExpansion Φ M)) =
      ElementaryEmbedding.refl L M := by
  let _ := morleyExpansion Φ M
  ext x; rfl

/-- `morleyEmbeddingToElementaryEmbedding` preserves composition of Morley embeddings. -/
@[simp, grind =]
theorem morleyEmbeddingToElementaryEmbedding_comp
    (hΦ : (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n)) ⊆ Φ)
    (g : @Embedding (morleyize L Φ) N P (morleyExpansion Φ N) (morleyExpansion Φ P))
    (f : @Embedding (morleyize L Φ) M N (morleyExpansion Φ M) (morleyExpansion Φ N)) :
    morleyEmbeddingToElementaryEmbedding hΦ
        (@Embedding.comp (morleyize L Φ) M N (morleyExpansion Φ M) (morleyExpansion Φ N)
          P (morleyExpansion Φ P) g f) =
      (morleyEmbeddingToElementaryEmbedding hΦ g).comp
        (morleyEmbeddingToElementaryEmbedding hΦ f) := by
  let _ := morleyExpansion Φ M
  let _ := morleyExpansion Φ N
  let _ := morleyExpansion Φ P
  ext x; rfl

/-- **Equivalence between plain Morley embeddings and elementary embeddings.** For the first-order
image fragment `Fragment.firstOrder L`, plain embeddings between canonical Morley expansions are in
canonical bijection with elementary embeddings of the underlying `L`-structures. -/
def morleyEmbeddingEquivElementaryEmbedding :
    @Embedding (morleyize L (Fragment.firstOrder L)) N M
      (morleyExpansion (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n)) N)
      (morleyExpansion (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n)) M) ≃
        (N ↪ₑ[L] M) where
  toFun := morleyEmbeddingToElementaryEmbedding Set.Subset.rfl
  invFun := elementaryEmbeddingToMorleyEmbedding Set.Subset.rfl
  left_inv _ := by
    let _ := morleyExpansion (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n)) N
    let _ := morleyExpansion (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n)) M
    ext x; rfl
  right_inv _ := by ext x; rfl

/-- Definitional equation for the forward map of `morleyEmbeddingEquivElementaryEmbedding`. -/
theorem morleyEmbeddingEquivElementaryEmbedding_def
    (g : @Embedding (morleyize L (Fragment.firstOrder L)) N M
      (morleyExpansion (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n)) N)
      (morleyExpansion (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n)) M)) :
    morleyEmbeddingEquivElementaryEmbedding g =
      morleyEmbeddingToElementaryEmbedding Set.Subset.rfl g :=
  (rfl)

/-- Pointwise evaluation of `morleyEmbeddingEquivElementaryEmbedding`. -/
@[simp, grind =]
theorem morleyEmbeddingEquivElementaryEmbedding_apply
    (g : @Embedding (morleyize L (Fragment.firstOrder L)) N M
      (morleyExpansion (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n)) N)
      (morleyExpansion (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n)) M)) (x : N) :
    morleyEmbeddingEquivElementaryEmbedding g x = g x :=
  (rfl)

/-- Pointwise evaluation of `morleyEmbeddingEquivElementaryEmbedding.symm`. -/
@[simp, grind =]
theorem morleyEmbeddingEquivElementaryEmbedding_symm_apply (f : N ↪ₑ[L] M) (x : N) :
    morleyEmbeddingEquivElementaryEmbedding.symm f x = f x :=
  (rfl)

/-- `morleyEmbeddingEquivElementaryEmbedding` sends the identity Morley embedding to the identity
elementary embedding. -/
@[simp, grind =]
theorem morleyEmbeddingEquivElementaryEmbedding_refl :
    morleyEmbeddingEquivElementaryEmbedding
        (@Embedding.refl (morleyize L (Fragment.firstOrder L)) M
          (morleyExpansion (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n)) M)) =
      ElementaryEmbedding.refl L M :=
  morleyEmbeddingToElementaryEmbedding_refl (M := M) Set.Subset.rfl

/-- `morleyEmbeddingEquivElementaryEmbedding` respects composition of embeddings. -/
@[simp, grind =]
theorem morleyEmbeddingEquivElementaryEmbedding_comp
    (g : @Embedding (morleyize L (Fragment.firstOrder L)) N P
      (morleyExpansion (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n)) N)
      (morleyExpansion (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n)) P))
    (f : @Embedding (morleyize L (Fragment.firstOrder L)) M N
      (morleyExpansion (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n)) M)
      (morleyExpansion (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n)) N)) :
    morleyEmbeddingEquivElementaryEmbedding
        (@Embedding.comp (morleyize L (Fragment.firstOrder L)) M N
          (morleyExpansion (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n)) M)
          (morleyExpansion (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n)) N)
          P (morleyExpansion (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n)) P)
          g f) =
      (morleyEmbeddingEquivElementaryEmbedding g).comp
        (morleyEmbeddingEquivElementaryEmbedding f) :=
  morleyEmbeddingToElementaryEmbedding_comp Set.Subset.rfl g f

/-- For any fragment `A`, an `L`-embedding `f : N ↪[L] M` is `A`-elementary if and only if it lifts
to a plain embedding of canonical `A`-Morley expansions. -/
theorem aElementary_iff_morleyEmbedding (A : Fragment L) (f : N ↪[L] M) :
    AElementary A f ↔
      ∃ g : @Embedding (morleyize L A) N M
        (morleyExpansion (A : Set (Σ n, L.BoundedFormulaω Empty n)) N)
        (morleyExpansion (A : Set (Σ n, L.BoundedFormulaω Empty n)) M), ⇑g = ⇑f :=
  (exists_morleyEmbedding_iff_aElementary A f).symm

/-- For `Fragment.firstOrder L`, `AElementary` coincides with lifting to an elementary embedding. -/
theorem aElementary_firstOrder_iff_exists_elementaryEmbedding (f : N ↪[L] M) :
    AElementary (Fragment.firstOrder L) f ↔ ∃ e : N ↪ₑ[L] M, e.toEmbedding = f :=
  ⟨fun hf => ⟨hf.toElementaryEmbedding le_rfl, hf.toElementaryEmbedding_toEmbedding le_rfl⟩,
    fun ⟨e, he⟩ => he ▸ e.aElementary_firstOrder⟩

end Embeddings

end CanonicalExpansionAndEmbeddings

/-! ## Section 4: Atomic Morley Names and Quantifier Elimination -/

section QuantifierElimination

variable {L : Language.{u, v}}

/-- The atomic `(morleyize L Φ)`-formula `R_φ(x₀, …, xₙ₋₁)` naming a finitary `L`-formula `φ`
whose `L_{ω₁,ω}` image belongs to `Φ`. -/
def morleyAtomicFormula {Φ : Set (Σ n, L.BoundedFormulaω Empty n)} {n : ℕ}
    (φ : L.BoundedFormula Empty n) (hφ : (⟨n, φ.toOmega⟩ : Σ m, L.BoundedFormulaω Empty m) ∈ Φ) :
    (morleyize L Φ).BoundedFormula Empty n :=
  (morleyRel φ.toOmega hφ).boundedFormula fun i => Term.var (Sum.inr i)

/-- Definitional equation for `morleyAtomicFormula`. -/
theorem morleyAtomicFormula_def {Φ : Set (Σ n, L.BoundedFormulaω Empty n)} {n : ℕ}
    (φ : L.BoundedFormula Empty n) (hφ : (⟨n, φ.toOmega⟩ : Σ m, L.BoundedFormulaω Empty m) ∈ Φ) :
    morleyAtomicFormula φ hφ =
      (morleyRel φ.toOmega hφ).boundedFormula (fun i => Term.var (Sum.inr i)) :=
  (rfl)

/-- Every `morleyAtomicFormula` is syntactically atomic. -/
theorem morleyAtomicFormula_isAtomic {Φ : Set (Σ n, L.BoundedFormulaω Empty n)} {n : ℕ}
    (φ : L.BoundedFormula Empty n) (hφ : (⟨n, φ.toOmega⟩ : Σ m, L.BoundedFormulaω Empty m) ∈ Φ) :
    (morleyAtomicFormula φ hφ).IsAtomic :=
  Relations.isAtomic (morleyRel φ.toOmega hφ) _

/-- Every `morleyAtomicFormula` is quantifier-free. -/
theorem morleyAtomicFormula_isQF {Φ : Set (Σ n, L.BoundedFormulaω Empty n)} {n : ℕ}
    (φ : L.BoundedFormula Empty n) (hφ : (⟨n, φ.toOmega⟩ : Σ m, L.BoundedFormulaω Empty m) ∈ Φ) :
    (morleyAtomicFormula φ hφ).IsQF :=
  Relations.isQF (morleyRel φ.toOmega hφ) _

/-- Realization of `morleyAtomicFormula` in any `(morleyize L Φ)`-structure `S`. -/
@[simp, grind =]
theorem realize_morleyAtomicFormula {Φ : Set (Σ n, L.BoundedFormulaω Empty n)} {n : ℕ}
    {M : Type w} [S : (morleyize L Φ).Structure M]
    (φ : L.BoundedFormula Empty n) (hφ : (⟨n, φ.toOmega⟩ : Σ m, L.BoundedFormulaω Empty m) ∈ Φ)
    (xs : Fin n → M) :
    (morleyAtomicFormula φ hφ).Realize Empty.elim xs ↔ S.RelMap (morleyRel φ.toOmega hφ) xs := by
  simp only [morleyAtomicFormula_def, Relations.boundedFormula, BoundedFormula.Realize,
    Term.realize_var, Sum.elim_inr]

/-- In the canonical Morley expansion, `morleyAtomicFormula φ hφ` realizes identically to `φ`. -/
theorem realize_morleyAtomicFormula_morleyExpansion_iff {Φ : Set (Σ n, L.BoundedFormulaω Empty n)}
    {n : ℕ} {M : Type w} [L.Structure M]
    (φ : L.BoundedFormula Empty n) (hφ : (⟨n, φ.toOmega⟩ : Σ m, L.BoundedFormulaω Empty m) ∈ Φ)
    (xs : Fin n → M) :
    (@BoundedFormula.Realize (morleyize L Φ) M (morleyExpansion Φ M) Empty n
        (morleyAtomicFormula φ hφ) Empty.elim xs) ↔ φ.Realize Empty.elim xs := by
  let _ := morleyExpansion Φ M
  rw [realize_morleyAtomicFormula, morleyExpansion_relMap_morleyRel, BoundedFormula.realize_toInf]

/-- Modulo `definingTheory Φ`, `morleyAtomicFormula φ hφ` realizes identically to `φ` in every
expansion `S` of `M`. -/
theorem realize_morleyAtomicFormula_of_model_definingTheory
    {Φ : Set (Σ n, L.BoundedFormulaω Empty n)} {n : ℕ} {M : Type w} [L.Structure M]
    (S : (morleyize L Φ).Structure M)
    [@LHom.IsExpansionOn L (morleyize L Φ) (lhomMorleyize Φ) M _ S]
    (hMod : @Theoryω.Model (morleyize L Φ) (definingTheory Φ) M S)
    (φ : L.BoundedFormula Empty n) (hφ : (⟨n, φ.toOmega⟩ : Σ m, L.BoundedFormulaω Empty m) ∈ Φ)
    (xs : Fin n → M) :
    (@BoundedFormula.Realize (morleyize L Φ) M S Empty n
        (morleyAtomicFormula φ hφ) Empty.elim xs) ↔ φ.Realize Empty.elim xs := by
  have hEq : S = morleyExpansion Φ M := eq_morleyExpansion_of_model_definingTheory S hMod
  subst hEq
  exact realize_morleyAtomicFormula_morleyExpansion_iff φ hφ xs

/-- Modulo `morleyTheory A` (with no `OmitsType` hypothesis), `morleyAtomicFormula φ hφ` realizes
identically to `φ` for every finitary `φ` whose image belongs to `A`. -/
theorem realize_morleyAtomicFormula_of_model_morleyTheory {A : Fragment L} {n : ℕ} {M : Type w}
    [L.Structure M] (S : (morleyize L A).Structure M)
    [@LHom.IsExpansionOn L (morleyize L A)
      (lhomMorleyize (A : Set (Σ n, L.BoundedFormulaω Empty n))) M _ S]
    (hMod : @Theory.Model (morleyize L A) M S (morleyTheory A))
    (φ : L.BoundedFormula Empty n) (hφ : (⟨n, φ.toOmega⟩ : Σ m, L.BoundedFormulaω Empty m) ∈ A)
    (xs : Fin n → M) :
    (@BoundedFormula.Realize (morleyize L A) M S Empty n
        (morleyAtomicFormula φ hφ) Empty.elim xs) ↔ φ.Realize Empty.elim xs := by
  let _ := S
  have hEq : morleyAtomicFormula φ hφ = morleyAtom A φ.toOmega hφ :=
    (morleyAtom_def A φ.toOmega hφ).symm
  rw [hEq]
  exact realize_morleyAtom_toOmega_of_model_morleyTheory A hMod φ hφ xs

/-- Simultaneous substitution of terms for all bound variables of a finitary bounded formula. -/
private def substBoundsFinitary {α : Type u'} :
    ∀ {m k : ℕ}, (Fin m → L.Term (α ⊕ Fin k)) → L.BoundedFormula α m → L.BoundedFormula α k
  | _, _, _, .falsum => .falsum
  | _, _, σ, .equal t₁ t₂ =>
      .equal (t₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
             (t₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
  | _, _, σ, .rel R ts =>
      .rel R fun i => (ts i).subst (Sum.elim (Term.var ∘ Sum.inl) σ)
  | _, _, σ, .imp φ ψ =>
      (substBoundsFinitary σ φ).imp (substBoundsFinitary σ ψ)
  | _, k, σ, .all φ =>
      (substBoundsFinitary
        (Fin.snoc (fun i => (σ i).relabel (Sum.map id Fin.castSucc))
          (Term.var (Sum.inr (Fin.last k)))) φ).all

private theorem realize_term_substBoundsFinitary {α : Type u'} {m k : ℕ} {M : Type w}
    [L.Structure M]
    (σ : Fin m → L.Term (α ⊕ Fin k)) (t : L.Term (α ⊕ Fin m)) (v : α → M) (xs : Fin k → M) :
    (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ)).realize (Sum.elim v xs) =
      t.realize (Sum.elim v fun i => (σ i).realize (Sum.elim v xs)) := by
  rw [Term.realize_subst]
  congr 1; funext z
  cases z with
  | inl a => simp only [Sum.elim_inl, Function.comp_apply, Term.realize_var]
  | inr i => simp only [Sum.elim_inr]

private theorem realize_substBoundsFinitary {α : Type u'} {M : Type w} [L.Structure M] :
    ∀ {m k : ℕ} (σ : Fin m → L.Term (α ⊕ Fin k)) (φ : L.BoundedFormula α m)
      (v : α → M) (xs : Fin k → M),
      (substBoundsFinitary σ φ).Realize v xs ↔
        φ.Realize v (fun i => (σ i).realize (Sum.elim v xs))
  | _, _, _, .falsum, _, _ => Iff.rfl
  | _, _, σ, .equal t₁ t₂, v, xs => by
    simp only [substBoundsFinitary, BoundedFormula.Realize, realize_term_substBoundsFinitary]
  | _, _, σ, .rel R ts, v, xs => by
    simp only [substBoundsFinitary, BoundedFormula.Realize, realize_term_substBoundsFinitary]
  | _, _, σ, .imp φ ψ, v, xs => by
    simp only [substBoundsFinitary, BoundedFormula.realize_imp]
    exact imp_congr (realize_substBoundsFinitary σ φ v xs)
      (realize_substBoundsFinitary σ ψ v xs)
  | _, _, σ, .all φ, v, xs => by
    simp only [substBoundsFinitary, BoundedFormula.realize_all]
    refine forall_congr' fun y => ?_
    rw [realize_substBoundsFinitary]
    refine iff_of_eq (congrArg (φ.Realize v) (funext fun i => ?_))
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.snoc_last, Term.realize_var, Sum.elim_inr]
    · intro j
      simp only [Fin.snoc_castSucc, Term.realize_relabel]
      congr 1; funext z
      cases z with
      | inl a => simp only [Function.comp_apply, Sum.map_inl, id_eq, Sum.elim_inl]
      | inr r => simp only [Function.comp_apply, Sum.map_inr, Sum.elim_inr, Fin.snoc_castSucc]

/-- Back-translation of any finitary `(morleyize L Φ)`-formula into a finitary `L`-formula when
every symbol in `Φ` names a finitary formula (`Φ ⊆ Fragment.firstOrder L`). -/
noncomputable def unMorleyizeFinitary {Φ : Set (Σ n, L.BoundedFormulaω Empty n)}
    (hΦ : Φ ⊆ (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n))) :
    ∀ {n : ℕ}, (morleyize L Φ).BoundedFormula Empty n → L.BoundedFormula Empty n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal t₁.unMorleyize t₂.unMorleyize
  | _, .rel (Sum.inl R) ts => .rel R fun i => (ts i).unMorleyize
  | _, .rel (Sum.inr ⟨_, hφ⟩) ts =>
      substBoundsFinitary (fun i => (ts i).unMorleyize)
        (Fragment.mem_firstOrder_iff.1 (hΦ hφ)).choose
  | _, .imp ψ₁ ψ₂ => (unMorleyizeFinitary hΦ ψ₁).imp (unMorleyizeFinitary hΦ ψ₂)
  | _, .all ψ => (unMorleyizeFinitary hΦ ψ).all

/-- In the canonical Morley expansion, `unMorleyizeFinitary hΦ ψ` realizes identically to `ψ`. -/
theorem realize_unMorleyizeFinitary_morleyExpansion_iff {Φ : Set (Σ n, L.BoundedFormulaω Empty n)}
    (hΦ : Φ ⊆ (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n)))
    {M : Type w} [L.Structure M] :
    ∀ {n : ℕ} (ψ : (morleyize L Φ).BoundedFormula Empty n) (xs : Fin n → M),
      (unMorleyizeFinitary hΦ ψ).Realize Empty.elim xs ↔
        @BoundedFormula.Realize (morleyize L Φ) M (morleyExpansion Φ M) Empty n ψ Empty.elim xs
  | _, .falsum, _ => Iff.rfl
  | _, .equal t₁ t₂, xs => by
    let _ := morleyExpansion Φ M
    simp only [unMorleyizeFinitary, BoundedFormula.Realize, Term.realize_unMorleyize]
  | _, .rel (Sum.inl R) ts, xs => by
    let _ := morleyExpansion Φ M
    simp only [unMorleyizeFinitary, BoundedFormula.Realize, morleyExpansion_relMap_inl,
      Term.realize_unMorleyize]
  | _, .rel (Sum.inr ⟨φ, hφ⟩) ts, xs => by
    let _ := morleyExpansion Φ M
    have hchoose : (Fragment.mem_firstOrder_iff.1 (hΦ hφ)).choose.toOmega = φ :=
      (Fragment.mem_firstOrder_iff.1 (hΦ hφ)).choose_spec
    simp only [unMorleyizeFinitary, realize_substBoundsFinitary, BoundedFormula.Realize,
      Term.realize_unMorleyize]
    change _ ↔ (morleyExpansion Φ M).RelMap (morleyRel φ hφ) _
    rw [morleyExpansion_relMap_morleyRel, ← BoundedFormula.realize_toInf (ι := ℕ)]
    exact iff_of_eq (congrArg (fun ψ : L.BoundedFormulaω Empty _ => ψ.Realize Empty.elim _) hchoose)
  | _, .imp ψ₁ ψ₂, xs => by
    let _ := morleyExpansion Φ M
    simp only [unMorleyizeFinitary, BoundedFormula.realize_imp]
    exact imp_congr (realize_unMorleyizeFinitary_morleyExpansion_iff hΦ ψ₁ xs)
      (realize_unMorleyizeFinitary_morleyExpansion_iff hΦ ψ₂ xs)
  | _, .all ψ, xs => by
    let _ := morleyExpansion Φ M
    simp only [unMorleyizeFinitary, BoundedFormula.realize_all]
    exact forall_congr' fun y =>
      realize_unMorleyizeFinitary_morleyExpansion_iff hΦ ψ (Fin.snoc xs y)

/-- Modulo `definingTheory Φ`, `unMorleyizeFinitary hΦ ψ` realizes identically to `ψ` in every
expansion `S` of `M`. -/
theorem realize_unMorleyizeFinitary_of_model_definingTheory
    {Φ : Set (Σ n, L.BoundedFormulaω Empty n)}
    (hΦ : Φ ⊆ (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n)))
    {M : Type w} [L.Structure M] (S : (morleyize L Φ).Structure M)
    [@LHom.IsExpansionOn L (morleyize L Φ) (lhomMorleyize Φ) M _ S]
    (hMod : @Theoryω.Model (morleyize L Φ) (definingTheory Φ) M S)
    {n : ℕ} (ψ : (morleyize L Φ).BoundedFormula Empty n) (xs : Fin n → M) :
    (unMorleyizeFinitary hΦ ψ).Realize Empty.elim xs ↔
      @BoundedFormula.Realize (morleyize L Φ) M S Empty n ψ Empty.elim xs := by
  have hEq : S = morleyExpansion Φ M := eq_morleyExpansion_of_model_definingTheory S hMod
  subst hEq
  exact realize_unMorleyizeFinitary_morleyExpansion_iff hΦ ψ xs

/-- Modulo `morleyTheory (Fragment.firstOrder L)` (without omitted types), `unMorleyizeFinitary`
realizes identically to `ψ` in every expansion `S` of `M`. -/
theorem realize_unMorleyizeFinitary_of_model_morleyTheory_firstOrder
    {M : Type w} [L.Structure M] (S : (morleyize L (Fragment.firstOrder L)).Structure M)
    [@LHom.IsExpansionOn L (morleyize L (Fragment.firstOrder L))
      (lhomMorleyize (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n))) M _ S]
    (hMod : @Theory.Model (morleyize L (Fragment.firstOrder L)) M S
      (morleyTheory (Fragment.firstOrder L)))
    {n : ℕ} (ψ : (morleyize L (Fragment.firstOrder L)).BoundedFormula Empty n) (xs : Fin n → M) :
    (unMorleyizeFinitary Set.Subset.rfl ψ).Realize Empty.elim xs ↔
      @BoundedFormula.Realize (morleyize L (Fragment.firstOrder L)) M S Empty n ψ Empty.elim
        xs := by
  obtain ⟨S₀, _, hUniq⟩ := canonicalMorleyExpansion_unique_firstOrder (L := L) M
  have h1 : S = S₀ := hUniq S ⟨inferInstance, hMod⟩
  have h2 : morleyExpansion (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n)) M = S₀ :=
    hUniq _ ⟨isExpansionOn_morleyExpansion, morleyTheory_model (Fragment.firstOrder L)⟩
  rw [h1, ← h2]
  exact realize_unMorleyizeFinitary_morleyExpansion_iff Set.Subset.rfl ψ xs

/-- In the infinitary semantics of `morleyize L Φ`, `unMorleyizeFinitary hΦ ψ` agrees with the
infinitary back-translation `BoundedFormulaInf.unMorleyize ψ.toOmega` modulo `definingTheory Φ`. -/
theorem unMorleyizeFinitary_equiv_unMorleyize_inf {Φ : Set (Σ n, L.BoundedFormulaω Empty n)}
    (hΦ : Φ ⊆ (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n)))
    {M : Type w} [S' : (morleyize L Φ).Structure M]
    (hMod : @Theoryω.Model (morleyize L Φ) (definingTheory Φ) M S')
    {n : ℕ} (ψ : (morleyize L Φ).BoundedFormula Empty n) (xs : Fin n → M) :
    ((lhomMorleyize Φ).onBoundedFormulaInf (unMorleyizeFinitary hΦ ψ).toOmega).Realize
        Empty.elim xs ↔
      ((lhomMorleyize Φ).onBoundedFormulaInf ψ.toOmega.unMorleyize).Realize Empty.elim xs := by
  let S₀ : L.Structure M := (lhomMorleyize Φ).reduct M
  let _ : L.Structure M := S₀
  have _ : @LHom.IsExpansionOn L (morleyize L Φ) (lhomMorleyize Φ) M S₀ S' :=
    @LHom.isExpansionOn_reduct L (morleyize L Φ) (lhomMorleyize Φ) M S'
  rw [LHom.realize_onBoundedFormulaInf, BoundedFormula.realize_toInf,
    ← BoundedFormulaInf.realize_iff_onBoundedFormulaInf_unMorleyize_of_model_definingTheory hMod,
    BoundedFormula.realize_toInf]
  exact realize_unMorleyizeFinitary_of_model_definingTheory hΦ S' hMod ψ xs

/-- **Two-way equivalence between finitary `L`-formulas and quantifier-free Morleyized formulas.**
For `Φ = {p | ∃ χ : L.BoundedFormula Empty p.1, χ.toOmega = p.2}` (the finitary image fragment):
1. Every finitary `L`-formula `φ` is semantically equivalent (in every canonical expansion and in
   every expansion modeling `definingTheory Φ`) to an atomic, quantifier-free
   `(morleyize L Φ)`-formula.
2. Conversely, every quantifier-free `(morleyize L Φ)`-formula `ψ` is semantically equivalent (in
   every canonical expansion and in every expansion modeling `definingTheory Φ`) to a finitary
   `L`-formula `φ`. -/
theorem morleyize_quantifierFree_equiv_firstOrder {n : ℕ} :
    let Φ : Set (Σ m, L.BoundedFormulaω Empty m) :=
      {p | ∃ χ : L.BoundedFormula Empty p.1, χ.toOmega = p.2}
    (∀ φ : L.BoundedFormula Empty n,
      ∃ θ : (morleyize L Φ).BoundedFormula Empty n,
        θ.IsAtomic ∧ θ.IsQF ∧
          (∀ (M : Type w) [L.Structure M] (xs : Fin n → M),
            @BoundedFormula.Realize (morleyize L Φ) M (morleyExpansion Φ M) Empty n
                θ Empty.elim xs ↔ φ.Realize Empty.elim xs) ∧
          (∀ (M : Type w) [L.Structure M] (S : (morleyize L Φ).Structure M)
              [@LHom.IsExpansionOn L (morleyize L Φ) (lhomMorleyize Φ) M _ S],
              @Theoryω.Model (morleyize L Φ) (definingTheory Φ) M S →
              ∀ xs : Fin n → M,
                @BoundedFormula.Realize (morleyize L Φ) M S Empty n θ Empty.elim xs ↔
                  φ.Realize Empty.elim xs)) ∧
    (∀ ψ : (morleyize L Φ).BoundedFormula Empty n, ψ.IsQF →
      ∃ φ : L.BoundedFormula Empty n,
        (∀ (M : Type w) [L.Structure M] (xs : Fin n → M),
          @BoundedFormula.Realize (morleyize L Φ) M (morleyExpansion Φ M) Empty n
              ψ Empty.elim xs ↔ φ.Realize Empty.elim xs) ∧
        (∀ (M : Type w) [L.Structure M] (S : (morleyize L Φ).Structure M)
            [@LHom.IsExpansionOn L (morleyize L Φ) (lhomMorleyize Φ) M _ S],
            @Theoryω.Model (morleyize L Φ) (definingTheory Φ) M S →
            ∀ xs : Fin n → M,
              @BoundedFormula.Realize (morleyize L Φ) M S Empty n ψ Empty.elim xs ↔
                φ.Realize Empty.elim xs)) := by
  dsimp only
  have hSub : ({p : Σ m, L.BoundedFormulaω Empty m |
      ∃ χ : L.BoundedFormula Empty p.1, χ.toOmega = p.2} :
      Set (Σ m, L.BoundedFormulaω Empty m)) ⊆
      (Fragment.firstOrder L : Set (Σ m, L.BoundedFormulaω Empty m)) := by
    rintro ⟨m, φ⟩ ⟨χ, hχ⟩
    exact Fragment.mem_firstOrder_iff.2 ⟨χ, hχ⟩
  constructor
  · intro φ
    have hφ : (⟨n, φ.toOmega⟩ : Σ m, L.BoundedFormulaω Empty m) ∈
        {p : Σ m, L.BoundedFormulaω Empty m |
          ∃ χ : L.BoundedFormula Empty p.1, χ.toOmega = p.2} := ⟨φ, rfl⟩
    exact ⟨morleyAtomicFormula φ hφ, morleyAtomicFormula_isAtomic φ hφ,
      morleyAtomicFormula_isQF φ hφ,
      fun M _ xs => realize_morleyAtomicFormula_morleyExpansion_iff φ hφ xs,
      fun M _ S _ hMod xs => realize_morleyAtomicFormula_of_model_definingTheory S hMod φ hφ xs⟩
  · intro ψ _
    exact ⟨unMorleyizeFinitary hSub ψ,
      fun M _ xs => (realize_unMorleyizeFinitary_morleyExpansion_iff hSub ψ xs).symm,
      fun M _ S _ hMod xs =>
        (realize_unMorleyizeFinitary_of_model_definingTheory hSub S hMod ψ xs).symm⟩

/-- **Exact quantifier elimination of first-order Morleyization.** Every finitary
`(morleyize L (Fragment.firstOrder L))`-formula `ψ` is equivalent, in every expansion of every
`L`-structure modeling `morleyTheory (Fragment.firstOrder L)`, to an atomic (hence quantifier-free)
formula `θ`. -/
theorem morleyize_firstOrder_quantifier_elimination {n : ℕ}
    (ψ : (morleyize L (Fragment.firstOrder L)).BoundedFormula Empty n) :
    ∃ θ : (morleyize L (Fragment.firstOrder L)).BoundedFormula Empty n,
      θ.IsAtomic ∧ θ.IsQF ∧
        ∀ (M : Type w) [L.Structure M] (S : (morleyize L (Fragment.firstOrder L)).Structure M)
          [@LHom.IsExpansionOn L (morleyize L (Fragment.firstOrder L))
            (lhomMorleyize (Fragment.firstOrder L : Set (Σ m, L.BoundedFormulaω Empty m))) M _ S],
          @Theory.Model (morleyize L (Fragment.firstOrder L)) M S
            (morleyTheory (Fragment.firstOrder L)) →
          ∀ xs : Fin n → M,
            @BoundedFormula.Realize (morleyize L (Fragment.firstOrder L)) M S Empty n
              ψ Empty.elim xs ↔
            @BoundedFormula.Realize (morleyize L (Fragment.firstOrder L)) M S Empty n
              θ Empty.elim xs := by
  let φ : L.BoundedFormula Empty n := unMorleyizeFinitary Set.Subset.rfl ψ
  have hφ := Fragment.toOmega_mem_firstOrder φ
  refine ⟨morleyAtomicFormula φ hφ, morleyAtomicFormula_isAtomic φ hφ,
    morleyAtomicFormula_isQF φ hφ, fun M _ S _ hMod xs => ?_⟩
  have h1 := realize_unMorleyizeFinitary_of_model_morleyTheory_firstOrder S hMod ψ xs
  have h2 := realize_morleyAtomicFormula_of_model_morleyTheory S hMod φ hφ xs
  tauto

end QuantifierElimination

/-! ## Section 5: Non-Degenerate Witnesses -/

section NonDegenerateWitnesses

/-- **Non-degenerate witness on `Fin 2` with the order language.** Exhibits a relational language
`L`, an `L`-structure on the 2-element carrier `Fin 2`, a finitary quantified formula `φ` (stating
that a point is minimal), and an index coding `c : IndexCoding ℕ (ℕ × ℕ)` separating `![0]` from
`![1]`, witnessing `boundedFormulaOmega_embed_infinitary`, `morleyAtomicFormula`, `IsSubformula`,
and finitary containment of `Fragment.generated`. -/
theorem witness_fin2_order_morleyAtomic_and_subformula :
    ∃ (L : Language.{0, 0}) (S : L.Structure (Fin 2)) (φ : L.BoundedFormula Empty 1)
      (c : TauCeti.IndexCoding ℕ (ℕ × ℕ)),
      let _ := S
      φ.Realize Empty.elim ![(0 : Fin 2)] ∧
      ¬ φ.Realize Empty.elim ![(1 : Fin 2)] ∧
      BoundedFormulaInf.reindex c φ.toOmega = BoundedFormula.toInf φ ∧
      (morleyAtomicFormula φ (Fragment.toOmega_mem_firstOrder φ)).IsAtomic ∧
      (morleyAtomicFormula φ (Fragment.toOmega_mem_firstOrder φ)).IsQF ∧
      @BoundedFormula.Realize (morleyize L (Fragment.firstOrder L)) (Fin 2)
        (morleyExpansion (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n)) (Fin 2))
        Empty 1 (morleyAtomicFormula φ (Fragment.toOmega_mem_firstOrder φ)) Empty.elim
        ![(0 : Fin 2)] ∧
      ¬ @BoundedFormula.Realize (morleyize L (Fragment.firstOrder L)) (Fin 2)
        (morleyExpansion (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n)) (Fin 2))
        Empty 1 (morleyAtomicFormula φ (Fragment.toOmega_mem_firstOrder φ)) Empty.elim
        ![(1 : Fin 2)] ∧
      (∃ p : Σ n, L.BoundedFormulaω Empty n,
        p ≠ ⟨1, φ.toOmega⟩ ∧ IsSubformula p ⟨1, φ.toOmega⟩ ∧
          p ∈ Fragment.generated ({⟨1, φ.toOmega⟩} : Set (Σ n, L.BoundedFormulaω Empty n))) ∧
      Fragment.generated ({⟨1, φ.toOmega⟩} : Set (Σ n, L.BoundedFormulaω Empty n)) ≤
        Fragment.firstOrder L := by
  let _ : Language.order.Structure (Fin 2) := Language.orderStructure (Fin 2)
  have _ : Language.order.OrderedStructure (Fin 2) := ⟨fun _ => Iff.rfl⟩
  let body : Language.order.BoundedFormula Empty 2 :=
    Term.le (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))
  let φ : Language.order.BoundedFormula Empty 1 := body.all
  let c : TauCeti.IndexCoding ℕ (ℕ × ℕ) := TauCeti.IndexCoding.ofEquiv Nat.pairEquiv.symm
  have h0 : φ.Realize Empty.elim ![(0 : Fin 2)] := by
    simp only [φ, body, BoundedFormula.realize_all, Term.realize_le, Term.realize_var,
      Sum.elim_inr]
    intro y; fin_cases y <;> simp
  have h1 : ¬ φ.Realize Empty.elim ![(1 : Fin 2)] := by
    simp only [φ, body, BoundedFormula.realize_all, Term.realize_le, Term.realize_var,
      Sum.elim_inr, not_forall]
    exact ⟨0, by simp⟩
  have hSub : IsSubformula (⟨2, body.toOmega⟩ : Σ n, Language.order.BoundedFormulaω Empty n)
      ⟨1, φ.toOmega⟩ := by
    simpa only [φ, BoundedFormula.toOmega, BoundedFormula.toInf_all] using
      IsSubformula.all_body (IsSubformula.refl ⟨2, body.toOmega⟩)
  have hEmb := boundedFormulaOmega_embed_infinitary.{0, 0, 0, 0, 0}
    (L := Language.order) (α := Empty) (n := 1) c
  refine ⟨Language.order, Language.orderStructure (Fin 2), φ, c, h0, h1, hEmb.1 φ,
    morleyAtomicFormula_isAtomic φ (Fragment.toOmega_mem_firstOrder φ),
    morleyAtomicFormula_isQF φ (Fragment.toOmega_mem_firstOrder φ), ?_, ?_, ?_, ?_⟩
  · exact (realize_morleyAtomicFormula_morleyExpansion_iff φ
      (Fragment.toOmega_mem_firstOrder φ) ![0]).2 h0
  · intro h
    exact h1 ((realize_morleyAtomicFormula_morleyExpansion_iff φ
      (Fragment.toOmega_mem_firstOrder φ) ![1]).1 h)
  · refine ⟨⟨2, body.toOmega⟩, ?_, hSub, ?_⟩
    · intro hEq
      have hArity : (2 : ℕ) = 1 := congrArg Sigma.fst hEq
      omega
    · exact mem_fragmentGenerated_iff_exists_isSubformula.2
        ⟨⟨1, φ.toOmega⟩, Set.mem_singleton _, hSub⟩
  · exact fragmentGenerated_le_firstOrder (Set.singleton_subset_iff.2
      (Fragment.toOmega_mem_firstOrder φ))

/-- **Sharpness witness on `(ℕ, <)` (`ltLanguage`).** The successor shift `n ↦ n + 1` is a plain
`ltLanguage`-embedding `ℕ ↪[ltLanguage] ℕ`, yet fails to be `Fragment.firstOrder`-elementary and
admits no lift to a plain embedding of canonical Morley expansions, whereas the identity embedding
lifts canonically via `morleyEmbeddingEquivElementaryEmbedding`. -/
theorem witness_nat_ltLanguage_shift_not_morleyEmbedding :
    ∃ (L : Language.{0, 0}) (S : L.Structure ℕ) (φ : L.BoundedFormula Empty 1),
      let _ := S
      ∃ f : ℕ ↪[L] ℕ,
        ¬ φ.Realize Empty.elim ![(0 : ℕ)] ∧
        φ.Realize Empty.elim ![(1 : ℕ)] ∧
        f 0 = 1 ∧
        ¬ AElementary (Fragment.firstOrder L) f ∧
        (¬ ∃ g : @Embedding (morleyize L (Fragment.firstOrder L)) ℕ ℕ
            (morleyExpansion (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n)) ℕ)
            (morleyExpansion (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n)) ℕ),
            ⇑g = ⇑f) ∧
        (morleyEmbeddingEquivElementaryEmbedding
          (@Embedding.refl (morleyize L (Fragment.firstOrder L)) ℕ
            (morleyExpansion (Fragment.firstOrder L : Set (Σ n, L.BoundedFormulaω Empty n)) ℕ)) =
          ElementaryEmbedding.refl L ℕ) := by
  let φ : ltLanguage.BoundedFormula Empty 1 :=
    (BoundedFormula.rel (L := ltLanguage) (l := 2) ()
      ![Term.var (Sum.inr 1), Term.var (Sum.inr 0)]).ex
  let f : ℕ ↪[ltLanguage] ℕ :=
    { toFun := Nat.succ
      inj' := Nat.succ_injective
      map_fun' := fun {n} fn => Empty.elim fn
      map_rel' := fun {n} R x => by
        cases n with
        | zero => exact Empty.elim R
        | succ m =>
          cases m with
          | zero => exact Empty.elim R
          | succ k =>
            cases k with
            | zero =>
              have hR : R = () := rfl
              subst hR
              rw [relMap_ltLanguage_nat, relMap_ltLanguage_nat]
              simp only [Function.comp_apply]; omega
            | succ _ => exact Empty.elim R }
  have h0 : ¬ φ.Realize Empty.elim ![(0 : ℕ)] := by
    rw [BoundedFormula.realize_ex, not_exists]
    intro y
    simp only [BoundedFormula.Realize]
    rw [relMap_ltLanguage_nat]
    simp
  have h1 : φ.Realize Empty.elim ![(1 : ℕ)] := by
    rw [BoundedFormula.realize_ex]
    refine ⟨0, ?_⟩
    simp only [BoundedFormula.Realize]
    rw [relMap_ltLanguage_nat]
    simp
  have hNotElem : ¬ AElementary (Fragment.firstOrder ltLanguage) f := by
    intro hElem
    have hiff := hElem.realize_iff (Fragment.toOmega_mem_firstOrder φ) ![0]
    simp only [BoundedFormula.realize_toInf] at hiff
    have hcomp : f ∘ ![(0 : ℕ)] = ![(1 : ℕ)] := by funext i; fin_cases i; rfl
    rw [hcomp] at hiff
    exact h0 (hiff.1 h1)
  refine ⟨ltLanguage, inferInstance, φ, f, h0, h1, rfl, hNotElem, ?_,
    morleyEmbeddingEquivElementaryEmbedding_refl (M := ℕ)⟩
  intro hLift
  exact hNotElem ((aElementary_iff_morleyEmbedding (Fragment.firstOrder ltLanguage) f).2 hLift)

/-- **Finitary vs. infinitary Morley-theory uniqueness contrast on `Fin 2`.** On the 2-element
carrier `Fin 2` over `Language.empty`, `morleyTheory (Fragment.firstOrder Language.empty)` uniquely
determines the canonical Morley expansion without omitting types, whereas for a genuine infinitary
fragment `A` there exists a non-canonical expansion modeling `morleyTheory A`. -/
theorem witness_fin2_morleyTheory_uniqueness_contrast :
    let _ : Language.empty.Structure (Fin 2) := Language.emptyStructure
    (∃! S : (morleyize Language.empty (Fragment.firstOrder Language.empty)).Structure (Fin 2),
      @LHom.IsExpansionOn Language.empty
        (morleyize Language.empty (Fragment.firstOrder Language.empty))
        (lhomMorleyize (Fragment.firstOrder Language.empty :
          Set (Σ n, Language.empty.BoundedFormulaω Empty n))) (Fin 2) _ S ∧
      @Theory.Model (morleyize Language.empty (Fragment.firstOrder Language.empty)) (Fin 2) S
        (morleyTheory (Fragment.firstOrder Language.empty))) ∧
    (∃ (A : Fragment Language.empty) (S : (morleyize Language.empty A).Structure (Fin 2)),
      @LHom.IsExpansionOn Language.empty (morleyize Language.empty A)
        (lhomMorleyize (A : Set (Σ n, Language.empty.BoundedFormulaω Empty n))) (Fin 2) _ S ∧
      @Theory.Model (morleyize Language.empty A) (Fin 2) S (morleyTheory A) ∧
      S ≠ @morleyExpansion Language.empty A (Fin 2) Language.emptyStructure) := by
  let _ : Language.empty.Structure (Fin 2) := Language.emptyStructure
  refine ⟨canonicalMorleyExpansion_unique_firstOrder (L := Language.empty) (Fin 2), ?_⟩
  exact ⟨Fragment.ofSentence PaperLib.FirstOrder.Language.iInfTopSentence,
    PaperLib.FirstOrder.Language.nonCanonicalMorleyStructure (Fin 2),
    PaperLib.FirstOrder.Language.isExpansionOn_nonCanonicalMorleyStructure (Fin 2),
    PaperLib.FirstOrder.Language.model_morleyTheory_nonCanonicalMorleyStructure (Fin 2),
    PaperLib.FirstOrder.Language.nonCanonicalMorleyStructure_ne_morleyExpansion (Fin 2)⟩

end NonDegenerateWitnesses

end ModelTheory.InfinitaryGaifmanInterop
