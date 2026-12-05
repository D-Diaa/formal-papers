module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.ModelTheory.DirectLimit
public import Mathlib.ModelTheory.Types
public import Mathlib.SetTheory.Cardinal.Regular

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Logic.Small.Basic
import Mathlib.Logic.Small.Set
import Mathlib.ModelTheory.Skolem
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Ordinal.Arithmetic
import PaperLib.ModelTheory.Semantics.ElementaryDiagramRobinson.RobinsonCraigBeth

/-!
# Shelah Abstract Elementary Classes, Directed Colimits, Galois Types, and Monster Saturation

Foundations of Shelah's Abstract Elementary Classes over `L : FirstOrder.Language.{u, v}` under
standard Lean axioms: `AbstractElementaryClass`, `aec_directedColimit_universal`,
`GaloisTypeEquiv`, `IsTameAEC`, and `aec_monsterGaloisSaturation_of_jep_ap`.
-/
public section
universe u v w z
open FirstOrder FirstOrder.Language Cardinal Ordinal Set
namespace ModelTheory.AECContinuousRobinson
/-! ## Section 1: Abstract Elementary Classes -/
/-- Shelah's **Abstract Elementary Class (AEC)** over `L`, with models in `Type w`. -/
structure AbstractElementaryClass (L : Language.{u, v}) : Type (max u v (w + 1)) where
  /-- Set of `L`-structures `(M, inst)` belonging to the class `K`. -/
  inClassSet : Set (Σ M : Type w, L.Structure M)
  /-- Set of strong `L`-embeddings `(M, N, sM, sN, f)`. -/
  isStrongEmbSet : Set (Σ (M N : Type w) (_ : L.Structure M) (_ : L.Structure N), M ↪[L] N)
  /-- Domain of a strong embedding lies in `K`. -/
  inClass_dom : ∀ {M N : Type w} [sM : L.Structure M] [sN : L.Structure N] {f : M ↪[L] N},
    (⟨M, N, sM, sN, f⟩ ∈ isStrongEmbSet) → ⟨M, sM⟩ ∈ inClassSet
  /-- Codomain of a strong embedding lies in `K`. -/
  inClass_cod : ∀ {M N : Type w} [sM : L.Structure M] [sN : L.Structure N] {f : M ↪[L] N},
    (⟨M, N, sM, sN, f⟩ ∈ isStrongEmbSet) → ⟨N, sN⟩ ∈ inClassSet
  /-- Every `L`-isomorphism out of a model in `K` is strong. -/
  isStrongEmb_of_equiv : ∀ {M N : Type w} [sM : L.Structure M] [sN : L.Structure N]
    (e : M ≃[L] N), ⟨M, sM⟩ ∈ inClassSet → ⟨M, N, sM, sN, e.toEmbedding⟩ ∈ isStrongEmbSet
  /-- Strong embeddings are closed under composition. -/
  isStrongEmb_comp : ∀ {M N P : Type w} [sM : L.Structure M] [sN : L.Structure N]
    [sP : L.Structure P] {f : M ↪[L] N} {g : N ↪[L] P},
    (⟨M, N, sM, sN, f⟩ ∈ isStrongEmbSet) → (⟨N, P, sN, sP, g⟩ ∈ isStrongEmbSet) →
    ⟨M, P, sM, sP, g.comp f⟩ ∈ isStrongEmbSet
  /-- Coherence axiom: if `g` and `g ∘ f` are strong, then `f` is strong. -/
  coherence : ∀ {M N P : Type w} [sM : L.Structure M] [sN : L.Structure N]
    [sP : L.Structure P] {f : M ↪[L] N} {g : N ↪[L] P},
    (⟨N, P, sN, sP, g⟩ ∈ isStrongEmbSet) → (⟨M, P, sM, sP, g.comp f⟩ ∈ isStrongEmbSet) →
    ⟨M, N, sM, sN, f⟩ ∈ isStrongEmbSet
  /-- Tarski–Vaught chain axiom: canonical maps into well-ordered chain colimits are strong. -/
  isStrongEmb_chainLimit_of :
    ∀ {ι : Type w} [LinearOrder ι] [IsWellOrder ι (· < ·)] [Nonempty ι] {G : ι → Type w}
      [sG : ∀ i, L.Structure (G i)] (f : ∀ i j, i ≤ j → G i ↪[L] G j)
      [DirectedSystem G fun i j h => f i j h],
      (∀ i j h, ⟨G i, G j, sG i, sG j, f i j h⟩ ∈ isStrongEmbSet) →
      ∀ i, ⟨G i, Language.DirectLimit G f, sG i, inferInstance,
        Language.DirectLimit.of L ι G f i⟩ ∈ isStrongEmbSet
  /-- Tarski–Vaught chain axiom: compatible strong cocones lift strongly out of the colimit. -/
  isStrongEmb_chainLimit_lift :
    ∀ {ι : Type w} [LinearOrder ι] [IsWellOrder ι (· < ·)] [Nonempty ι] {G : ι → Type w}
      [sG : ∀ i, L.Structure (G i)] (f : ∀ i j, i ≤ j → G i ↪[L] G j)
      [DirectedSystem G fun i j h => f i j h],
      (∀ i j h, ⟨G i, G j, sG i, sG j, f i j h⟩ ∈ isStrongEmbSet) →
      ∀ {P : Type w} [sP : L.Structure P] (g : ∀ i, G i ↪[L] P)
        (hg : ∀ i j h x, g j (f i j h x) = g i x),
        (∀ i, ⟨G i, P, sG i, sP, g i⟩ ∈ isStrongEmbSet) →
        ⟨Language.DirectLimit G f, P, inferInstance, sP,
          Language.DirectLimit.lift L ι G f g hg⟩ ∈ isStrongEmbSet
  /-- The Löwenheim–Skolem–Tarski number `LS(K)`. -/
  lsNumber : Cardinal.{w}
  /-- `LS(K)` is infinite (`ℵ₀ ≤ LS(K)`). -/
  aleph0_le_lsNumber : ℵ₀ ≤ lsNumber
  /-- `LS(K)` dominates the cardinality of the language `L`. -/
  card_lang_le_lsNumber : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} lsNumber
  /-- Löwenheim–Skolem–Tarski axiom. -/
  exists_strongSubstructure_card_le : ∀ {M : Type w} [sM : L.Structure M],
    ⟨M, sM⟩ ∈ inClassSet → ∀ A : Set M, ∃ S : L.Substructure M, A ⊆ S ∧
      ⟨↥S, M, inferInstance, sM, S.subtype⟩ ∈ isStrongEmbSet ∧ #S ≤ max (#A) lsNumber
namespace AbstractElementaryClass
variable {L : Language.{u, v}} (K : AbstractElementaryClass.{u, v, w} L)
/-- Membership predicate selecting the `L`-structures belonging to `K`. -/
@[expose, reducible] def InClass (M : Type w) [s : L.Structure M] : Prop := ⟨M, s⟩ ∈ K.inClassSet

/-- Strong embedding relation `f : M ↪_K N`. -/
@[expose, reducible] def IsStrongEmb {M N : Type w} [sM : L.Structure M] [sN : L.Structure N]
    (f : M ↪[L] N) : Prop := ⟨M, N, sM, sN, f⟩ ∈ K.isStrongEmbSet

@[simp] theorem inClass_def (M : Type w) [s : L.Structure M] :
    K.InClass M = (⟨M, s⟩ ∈ K.inClassSet) := rfl

@[simp] theorem isStrongEmb_def {M N : Type w} [sM : L.Structure M] [sN : L.Structure N]
    (f : M ↪[L] N) : K.IsStrongEmb f = (⟨M, N, sM, sN, f⟩ ∈ K.isStrongEmbSet) := rfl

/-- `InClass` is closed under `L`-isomorphism. -/
theorem inClass_of_equiv {M N : Type w} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) (hM : K.InClass M) : K.InClass N := K.inClass_cod (K.isStrongEmb_of_equiv e hM)

/-- `InClass` is invariant under `L`-isomorphism. -/
theorem inClass_iff_of_equiv {M N : Type w} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) : K.InClass M ↔ K.InClass N := ⟨K.inClass_of_equiv e, K.inClass_of_equiv e.symm⟩

/-- The identity embedding on a model in `K` is strong. -/
theorem isStrongEmb_refl {M : Type w} [L.Structure M] (hM : K.InClass M) :
    K.IsStrongEmb (Embedding.refl L M) := K.isStrongEmb_of_equiv (Language.Equiv.refl L M) hM

@[simp] theorem isStrongEmb_refl_iff {M : Type w} [L.Structure M] :
    K.IsStrongEmb (Embedding.refl L M) ↔ K.InClass M := ⟨K.inClass_dom, K.isStrongEmb_refl⟩

/-- Pre-composing a strong embedding with an `L`-isomorphism is strong. -/
theorem isStrongEmb_comp_equiv {M' M N : Type w} [L.Structure M'] [L.Structure M] [L.Structure N]
    {f : M ↪[L] N} (hf : K.IsStrongEmb f) (e : M' ≃[L] M) : K.IsStrongEmb (f.comp e.toEmbedding) :=
  K.isStrongEmb_comp (K.isStrongEmb_of_equiv e (K.inClass_of_equiv e.symm (K.inClass_dom hf))) hf

/-- Post-composing a strong embedding with an `L`-isomorphism is strong. -/
theorem isStrongEmb_equiv_comp {M N N' : Type w} [L.Structure M] [L.Structure N] [L.Structure N']
    {f : M ↪[L] N} (hf : K.IsStrongEmb f) (e : N ≃[L] N') : K.IsStrongEmb (e.toEmbedding.comp f) :=
  K.isStrongEmb_comp hf (K.isStrongEmb_of_equiv e (K.inClass_cod hf))

theorem isStrongEmb_comp_equiv_iff {M' M N : Type w} [L.Structure M'] [L.Structure M]
    [L.Structure N] (f : M ↪[L] N) (e : M' ≃[L] M) :
    K.IsStrongEmb (f.comp e.toEmbedding) ↔ K.IsStrongEmb f :=
  ⟨fun h => (show (f.comp e.toEmbedding).comp e.symm.toEmbedding = f by ext x; simp) ▸
      K.isStrongEmb_comp_equiv h e.symm, fun h => K.isStrongEmb_comp_equiv h e⟩

theorem isStrongEmb_equiv_comp_iff {M N N' : Type w} [L.Structure M] [L.Structure N]
    [L.Structure N'] (f : M ↪[L] N) (e : N ≃[L] N') :
    K.IsStrongEmb (e.toEmbedding.comp f) ↔ K.IsStrongEmb f :=
  ⟨fun h => (show e.symm.toEmbedding.comp (e.toEmbedding.comp f) = f by ext x; simp) ▸
      K.isStrongEmb_equiv_comp h e.symm, fun h => K.isStrongEmb_equiv_comp h e⟩

/-- Substructure coherence: `S₀ ≤ S₁`, `S₀ ≼_K M`, `S₁ ≼_K M` implies `S₀ ≼_K S₁`. -/
theorem coherence_substructure {M : Type w} [L.Structure M] {S₀ S₁ : L.Substructure M}
    (h01 : S₀ ≤ S₁) (hS₀ : K.IsStrongEmb S₀.subtype) (hS₁ : K.IsStrongEmb S₁.subtype) :
    K.IsStrongEmb (Substructure.inclusion h01) :=
  K.coherence hS₁ ((show S₁.subtype.comp (Substructure.inclusion h01) = S₀.subtype from rfl) ▸ hS₀)

/-- The direct limit of a nonempty well-ordered chain of strong embeddings belongs to `K`. -/
theorem inClass_chainLimit {ι : Type w} [LinearOrder ι] [IsWellOrder ι (· < ·)] [Nonempty ι]
    {G : ι → Type w} [∀ i, L.Structure (G i)] (f : ∀ i j, i ≤ j → G i ↪[L] G j)
    [DirectedSystem G fun i j h => f i j h] (hf : ∀ i j h, K.IsStrongEmb (f i j h)) :
    K.InClass (Language.DirectLimit G f) :=
  K.inClass_cod (K.isStrongEmb_chainLimit_of f hf (Classical.arbitrary ι))

/-- The Amalgamation Property (AP) for an AEC `K`. -/
def HasAP : Prop := ∀ {M N₁ N₂ : Type w} [L.Structure M] [L.Structure N₁] [L.Structure N₂]
    (f₁ : M ↪[L] N₁) (f₂ : M ↪[L] N₂), K.IsStrongEmb f₁ → K.IsStrongEmb f₂ →
    ∃ (P : Type w) (_ : L.Structure P) (g₁ : N₁ ↪[L] P) (g₂ : N₂ ↪[L] P),
      K.IsStrongEmb g₁ ∧ K.IsStrongEmb g₂ ∧ g₁.comp f₁ = g₂.comp f₂

/-- The Joint Embedding Property (JEP) for an AEC `K`. -/
def HasJEP : Prop := ∀ {M₁ M₂ : Type w} [L.Structure M₁] [L.Structure M₂], K.InClass M₁ →
    K.InClass M₂ → ∃ (P : Type w) (_ : L.Structure P) (g₁ : M₁ ↪[L] P) (g₂ : M₂ ↪[L] P),
      K.IsStrongEmb g₁ ∧ K.IsStrongEmb g₂

/-- Nonemptiness of the model class `K`. -/
def HasNonemptyClass : Prop := ∃ (M : Type w) (_ : L.Structure M), K.InClass M

theorem HasNonemptyClass.of_inClass {K : AbstractElementaryClass.{u, v, w} L} {M : Type w}
    [L.Structure M] (hM : K.InClass M) : K.HasNonemptyClass := ⟨M, inferInstance, hM⟩

theorem hasAP_def : K.HasAP = ∀ {M N₁ N₂ : Type w} [L.Structure M] [L.Structure N₁]
    [L.Structure N₂] (f₁ : M ↪[L] N₁) (f₂ : M ↪[L] N₂), K.IsStrongEmb f₁ → K.IsStrongEmb f₂ →
    ∃ (P : Type w) (_ : L.Structure P) (g₁ : N₁ ↪[L] P) (g₂ : N₂ ↪[L] P),
      K.IsStrongEmb g₁ ∧ K.IsStrongEmb g₂ ∧ g₁.comp f₁ = g₂.comp f₂ := by rfl

theorem hasJEP_def : K.HasJEP = ∀ {M₁ M₂ : Type w} [L.Structure M₁] [L.Structure M₂], K.InClass M₁ →
    K.InClass M₂ → ∃ (P : Type w) (_ : L.Structure P) (g₁ : M₁ ↪[L] P) (g₂ : M₂ ↪[L] P),
      K.IsStrongEmb g₁ ∧ K.IsStrongEmb g₂ := by rfl

theorem hasNonemptyClass_def :
    K.HasNonemptyClass = ∃ (M : Type w) (_ : L.Structure M), K.InClass M := by rfl
end AbstractElementaryClass
/-! ## Section 2: First-Order Elementary Classes as AECs -/
section FO
variable {L : Language.{u, v}}
/-- A first-order embedding `f : M ↪[L] N` is elementary when it preserves and reflects all
first-order formulas on finite tuples from `M`. -/
def IsElementaryEmb {M N : Type*} [L.Structure M] [L.Structure N] (f : M ↪[L] N) : Prop :=
  ∀ ⦃n : ℕ⦄ (φ : L.Formula (Fin n)) (x : Fin n → M), φ.Realize (f ∘ x) ↔ φ.Realize x

theorem isElementaryEmb_def {M N : Type*} [L.Structure M] [L.Structure N] (f : M ↪[L] N) :
    IsElementaryEmb f = ∀ ⦃n : ℕ⦄ (φ : L.Formula (Fin n)) (x : Fin n → M),
      φ.Realize (f ∘ x) ↔ φ.Realize x := by rfl

/-- Bundle an `IsElementaryEmb` as a `Language.ElementaryEmbedding`. -/
def IsElementaryEmb.toElementaryEmbedding {M N : Type*} [L.Structure M] [L.Structure N]
    {f : M ↪[L] N} (hf : IsElementaryEmb f) : M ↪ₑ[L] N := ⟨f, hf⟩

@[simp] theorem IsElementaryEmb.coe_toElementaryEmbedding {M N : Type*} [L.Structure M]
    [L.Structure N] {f : M ↪[L] N} (hf : IsElementaryEmb f) :
    (hf.toElementaryEmbedding : M → N) = (f : M → N) := by rfl

theorem IsElementaryEmb.of_elementaryEmbedding {M N : Type*} [L.Structure M] [L.Structure N]
    (f : M ↪ₑ[L] N) : IsElementaryEmb f.toEmbedding := fun _ φ x => f.map_formula φ x

/-- Tarski–Vaught elementary chain theorem for arbitrary nonempty directed systems. -/
theorem directLimit_of_isElementaryEmb {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {G : ι → Type*} [∀ i, L.Structure (G i)] (f : ∀ i j, i ≤ j → G i ↪[L] G j)
    [DirectedSystem G fun i j h => f i j h] (hf : ∀ i j h, IsElementaryEmb (f i j h)) (i : ι) :
    IsElementaryEmb (Language.DirectLimit.of L ι G f i) := fun _ φ x => by
  rw [← φ.realize_relabel_sumInr, ← φ.realize_relabel_sumInr]
  exact @PaperLib.ModelTheory.AECContinuousRobinson.tarskiVaught_directLimit L ι _ _ _ G _
    (fun a b hab => (hf a b hab).toElementaryEmbedding) ‹_› _ _ i x

/-- Direct-limit lift of a compatible elementary cocone is elementary. -/
theorem directLimit_lift_isElementaryEmb {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {G : ι → Type*} [∀ i, L.Structure (G i)] (f : ∀ i j, i ≤ j → G i ↪[L] G j)
    [DirectedSystem G fun i j h => f i j h] (hf : ∀ i j h, IsElementaryEmb (f i j h))
    {P : Type*} [L.Structure P] (g : ∀ i, G i ↪[L] P) (hg : ∀ i j h x, g j (f i j h x) = g i x)
    (hge : ∀ i, IsElementaryEmb (g i)) :
    IsElementaryEmb (Language.DirectLimit.lift L ι G f g hg) := fun _ φ x => by
  obtain ⟨i, y, hy⟩ := Language.DirectLimit.exists_quotient_mk'_sigma_mk'_eq G f x
  have hx : Language.DirectLimit.of L ι G f i ∘ y = x := hy.symm
  rw [← hx, show (Language.DirectLimit.lift L ι G f g hg) ∘
      (Language.DirectLimit.of L ι G f i ∘ y) = g i ∘ y from funext fun _ => by simp]
  exact (hge i φ y).trans (directLimit_of_isElementaryEmb f hf i φ y).symm

private lemma exists_elemSub_card_le {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (A : Set M) {μ : Cardinal.{w}} (hμ0 : ℵ₀ ≤ μ)
    (hμL : Cardinal.lift.{w, max u v} L.card ≤ Cardinal.lift.{max u v, w} μ) :
    ∃ S : L.ElementarySubstructure M, A ⊆ S ∧ #S ≤ max (#A) μ := by
  rcases le_or_gt (max (#A) μ) #M with hκM | hMκ
  · obtain ⟨S, hAS, hSc⟩ := Language.exists_elementarySubstructure_card_eq L A (max (#A) μ)
      (hμ0.trans (le_max_right _ _)) (Cardinal.lift_le.mpr (le_max_left _ _))
      (hμL.trans (Cardinal.lift_le.mpr (le_max_right _ _))) (Cardinal.lift_le.mpr hκM)
    exact ⟨S, hAS, le_of_eq (Cardinal.lift_inj.mp hSc)⟩
  · exact ⟨⊤, fun _ _ => trivial, (mk_univ (α := M)).trans_le hMκ.le⟩

/-- Canonical AEC `(Mod(T), ≼)` associated to any first-order theory `T : L.Theory`. -/
@[nolint defsWithUnderscore] noncomputable def firstOrderElementary_toAEC (T : L.Theory) :
    AbstractElementaryClass.{u, v, max u v w} L where
  inClassSet := { p | let _ := p.2; Nonempty p.1 ∧ p.1 ⊨ T }
  isStrongEmbSet := { p | let _ := p.2.2.1; let _ := p.2.2.2.1
    (Nonempty p.1 ∧ p.1 ⊨ T) ∧ (Nonempty p.2.1 ∧ p.2.1 ⊨ T) ∧ IsElementaryEmb p.2.2.2.2 }
  inClass_dom h := h.1; inClass_cod h := h.2.1
  isStrongEmb_of_equiv e hM := ⟨hM, ⟨hM.1.map e, (e.toElementaryEmbedding.theory_model_iff T).mp
    hM.2⟩, IsElementaryEmb.of_elementaryEmbedding e.toElementaryEmbedding⟩
  isStrongEmb_comp hf hg := ⟨hf.1, hg.2.1, fun _ φ x => (hg.2.2 φ _).trans (hf.2.2 φ x)⟩
  coherence hg hgf := ⟨hgf.1, hg.1, fun _ φ x => (hg.2.2 φ _).symm.trans (hgf.2.2 φ x)⟩
  isStrongEmb_chainLimit_of {ι} _ _ _ {G} _ f _ hf i :=
    let hof := directLimit_of_isElementaryEmb f (fun a b hab => (hf a b hab).2.2) i
    let hi := (hf i i le_rfl).1; ⟨hi, ⟨hi.1.map (Language.DirectLimit.of L ι G f i),
      (hof.toElementaryEmbedding.theory_model_iff T).mp hi.2⟩, hof⟩
  isStrongEmb_chainLimit_lift {ι} _ _ _ {G} _ f _ hf {P} _ g hg hge :=
    let hfe := fun a b hab => (hf a b hab).2.2; let i₀ := Classical.arbitrary ι
    let hof := directLimit_of_isElementaryEmb f hfe i₀; let hi₀ := (hf i₀ i₀ le_rfl).1
    ⟨⟨hi₀.1.map (Language.DirectLimit.of L ι G f i₀),
      (hof.toElementaryEmbedding.theory_model_iff T).mp hi₀.2⟩, (hge i₀).2.1,
      directLimit_lift_isElementaryEmb f hfe g hg fun i => (hge i).2.2⟩
  lsNumber := max ℵ₀ (Cardinal.lift.{w, max u v} L.card); aleph0_le_lsNumber := le_max_left _ _
  card_lang_le_lsNumber := by simp [Cardinal.lift_max, Cardinal.lift_lift]
  exists_strongSubstructure_card_le {M} _ hM A := by
    have : Nonempty M := hM.1; have : M ⊨ T := hM.2
    obtain ⟨S, hAS, hSc⟩ := exists_elemSub_card_le (L := L) A
      (μ := max ℵ₀ (Cardinal.lift.{w, max u v} L.card)) (le_max_left _ _)
      (by simp [Cardinal.lift_max, Cardinal.lift_lift])
    exact ⟨S.toSubstructure, hAS, ⟨⟨S.instNonempty, S.theory_model⟩, hM,
      IsElementaryEmb.of_elementaryEmbedding S.subtype⟩, hSc⟩

@[simp] theorem firstOrderElementary_toAEC_inClass_iff (T : L.Theory) (M : Type (max u v w))
    [L.Structure M] :
    (firstOrderElementary_toAEC.{u, v, w} T).InClass M ↔ Nonempty M ∧ M ⊨ T := Iff.rfl

@[simp] theorem firstOrderElementary_toAEC_isStrongEmb_iff (T : L.Theory) {M N : Type (max u v w)}
    [L.Structure M] [L.Structure N] (f : M ↪[L] N) :
    (firstOrderElementary_toAEC.{u, v, w} T).IsStrongEmb f ↔
      (Nonempty M ∧ M ⊨ T) ∧ (Nonempty N ∧ N ⊨ T) ∧ IsElementaryEmb f := by rfl

@[simp] theorem firstOrderElementary_toAEC_lsNumber (T : L.Theory) :
    (firstOrderElementary_toAEC.{u, v, w} T).lsNumber = max ℵ₀ (Cardinal.lift L.card) := by rfl
end FO
/-! ## Section 3: Pure Embeddings of Left `R`-Modules as an AEC -/
/-- First-order language of left `R`-modules: `0`, `-`, `r • ·` (`r : R`), `+`, no relations. -/
@[expose] def moduleLanguage (R : Type u) : Language.{u, 0} where
  Functions | 0 => PUnit | 1 => PUnit ⊕ R | 2 => PUnit | _ + 3 => PEmpty
  Relations _ := PEmpty

/-- Zero in a `moduleLanguage R`-structure. -/
def modZero (R : Type u) (M : Type w) [(moduleLanguage R).Structure M] : M :=
  Structure.funMap (L := moduleLanguage R) (n := 0) PUnit.unit Fin.elim0

/-- Negation in a `moduleLanguage R`-structure. -/
def modNeg (R : Type u) (M : Type w) [(moduleLanguage R).Structure M] (x : M) : M :=
  Structure.funMap (L := moduleLanguage R) (n := 1) (Sum.inl PUnit.unit) ![x]

/-- Scalar multiplication in a `moduleLanguage R`-structure. -/
def modSmul (R : Type u) (M : Type w) [(moduleLanguage R).Structure M] (r : R) (x : M) : M :=
  Structure.funMap (L := moduleLanguage R) (n := 1) (Sum.inr r) ![x]

/-- Addition in a `moduleLanguage R`-structure. -/
def modAdd (R : Type u) (M : Type w) [(moduleLanguage R).Structure M] (x y : M) : M :=
  Structure.funMap (L := moduleLanguage R) (n := 2) PUnit.unit ![x, y]

/-- Recursive finite sum in a `moduleLanguage R`-structure. -/
def modFinSum (R : Type u) {M : Type w} [(moduleLanguage R).Structure M] :
    ∀ {n : ℕ}, (Fin n → M) → M
  | 0, _ => modZero R M | _ + 1, v => modAdd R M (v 0) (modFinSum R (v ∘ Fin.succ))
section ModHom
variable {R : Type u} {M N : Type w} {F : Type*} [(moduleLanguage R).Structure M]
  [(moduleLanguage R).Structure N] [FunLike F M N] [HomClass (moduleLanguage R) F M N]
private lemma hom_map_ops (f : F) : f (modZero R M) = modZero R N ∧
    (∀ x, f (modNeg R M x) = modNeg R N (f x)) ∧
    (∀ r x, f (modSmul R M r x) = modSmul R N r (f x)) ∧
    ∀ x y, f (modAdd R M x y) = modAdd R N (f x) (f y) :=
  ⟨(HomClass.map_fun f (n := 0) PUnit.unit Fin.elim0).trans (congrArg _ (funext fun i => i.elim0)),
   fun _ => (HomClass.map_fun f (n := 1) (Sum.inl PUnit.unit) ![_]).trans
     (congrArg _ (funext fun i => by fin_cases i; rfl)),
   fun r _ => (HomClass.map_fun f (n := 1) (Sum.inr r) ![_]).trans
     (congrArg _ (funext fun i => by fin_cases i; rfl)),
   fun _ _ => (HomClass.map_fun f (n := 2) PUnit.unit ![_, _]).trans
     (congrArg _ (funext fun i => by fin_cases i <;> rfl))⟩

private lemma hom_map_linComb (f : F) {n : ℕ} (c : Fin n → R) (v : Fin n → M) :
    f (modFinSum R fun j => modSmul R M (c j) (v j)) =
      modFinSum R fun j => modSmul R N (c j) (f (v j)) := by
  induction n with | zero => exact (hom_map_ops f).1 | succ _ ih =>
    simp only [modFinSum, (hom_map_ops f).2.2.2, (hom_map_ops f).2.2.1]; exact congrArg _ (ih _ _)
end ModHom
/-- Equational axioms expressing that a `moduleLanguage R`-structure is a left `R`-module. -/
structure IsModuleStructure (R : Type u) [Ring R] (M : Type w)
    [(moduleLanguage R).Structure M] : Prop where
  add_assoc : ∀ x y z : M, modAdd R M (modAdd R M x y) z = modAdd R M x (modAdd R M y z)
  zero_add : ∀ x : M, modAdd R M (modZero R M) x = x
  add_zero : ∀ x : M, modAdd R M x (modZero R M) = x
  neg_add_cancel : ∀ x : M, modAdd R M (modNeg R M x) x = modZero R M
  add_comm : ∀ x y : M, modAdd R M x y = modAdd R M y x
  one_smul : ∀ x : M, modSmul R M (1 : R) x = x
  mul_smul : ∀ r s : R, ∀ x : M, modSmul R M (r * s) x = modSmul R M r (modSmul R M s x)
  smul_zero : ∀ r : R, modSmul R M r (modZero R M) = modZero R M
  smul_add : ∀ r : R, ∀ x y : M,
    modSmul R M r (modAdd R M x y) = modAdd R M (modSmul R M r x) (modSmul R M r y)
  add_smul : ∀ r s : R, ∀ x : M,
    modSmul R M (r + s) x = modAdd R M (modSmul R M r x) (modSmul R M s x)
  zero_smul : ∀ x : M, modSmul R M (0 : R) x = modZero R M

/-- Canonical `moduleLanguage R`-structure on a left `R`-module. -/
@[instance_reducible] def moduleToLanguageStructure (R : Type u) [Ring R] (M : Type w)
    [AddCommGroup M] [Module R M] : (moduleLanguage R).Structure M where
  funMap {n} s v := match n, s, v with
    | 0, PUnit.unit, _ => 0 | 1, Sum.inl PUnit.unit, v => -v 0
    | 1, Sum.inr r, v => r • v 0 | 2, PUnit.unit, v => v 0 + v 1 | _ + 3, e, _ => PEmpty.elim e
  RelMap {_} e _ := PEmpty.elim e

theorem isModuleStructure_of_module (R : Type u) [Ring R] (M : Type w) [AddCommGroup M]
    [Module R M] : @IsModuleStructure R _ M (moduleToLanguageStructure R M) :=
  let _ := moduleToLanguageStructure R M; ⟨add_assoc, zero_add, add_zero, neg_add_cancel, add_comm,
    one_smul R, mul_smul, smul_zero, smul_add, add_smul, zero_smul R⟩

/-- Purity: finite `R`-linear matrix systems `A x = f(b)` solvable in `N` are solvable in `M`. -/
def IsPureEmb (R : Type u) {M N : Type w} [(moduleLanguage R).Structure M]
    [(moduleLanguage R).Structure N] (f : M ↪[moduleLanguage R] N) : Prop :=
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) R) (b : Fin m → M), (∃ y : Fin n → N, ∀ i : Fin m,
    modFinSum R (fun j : Fin n => modSmul R N (A i j) (y j)) = f (b i)) →
    ∃ x : Fin n → M, ∀ i : Fin m, modFinSum R (fun j : Fin n => modSmul R M (A i j) (x j)) = b i

theorem isPureEmb_def (R : Type u) {M N : Type w} [(moduleLanguage R).Structure M]
    [(moduleLanguage R).Structure N] (f : M ↪[moduleLanguage R] N) : IsPureEmb R f =
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) R) (b : Fin m → M), (∃ y : Fin n → N, ∀ i : Fin m,
      modFinSum R (fun j : Fin n => modSmul R N (A i j) (y j)) = f (b i)) → ∃ x : Fin n → M,
      ∀ i : Fin m, modFinSum R (fun j : Fin n => modSmul R M (A i j) (x j)) = b i := by rfl

/-- On genuine `R`-modules, `IsPureEmb` agrees with `∑ j, A i j • x j = b i`. -/
theorem isPureEmb_iff_sum (R : Type u) [Ring R] {M N : Type w}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : @Embedding (moduleLanguage R) M N
      (moduleToLanguageStructure R M) (moduleToLanguageStructure R N)) :
    @IsPureEmb R M N (moduleToLanguageStructure R M) (moduleToLanguageStructure R N) f ↔
      ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) R) (b : Fin m → M),
        (∃ y : Fin n → N, ∀ i : Fin m, ∑ j : Fin n, A i j • y j = f (b i)) →
        ∃ x : Fin n → M, ∀ i : Fin m, ∑ j : Fin n, A i j • x j = b i := by
  let _ := moduleToLanguageStructure R M; let _ := moduleToLanguageStructure R N
  have hs : ∀ {P : Type w} [AddCommGroup P] [Module R P] {n : ℕ} (v : Fin n → P),
      @modFinSum R P (moduleToLanguageStructure R P) n v = ∑ j : Fin n, v j := fun {P} _ _ n v => by
    induction n with | zero => rfl | succ _ ih => rw [Fin.sum_univ_succ, modFinSum, ih]; rfl
  simp only [IsPureEmb, hs]; rfl

private lemma isModuleStructure_of_emb {R : Type u} [Ring R] {M N : Type w}
    [(moduleLanguage R).Structure M] [(moduleLanguage R).Structure N]
    (f : M ↪[moduleLanguage R] N) (hN : IsModuleStructure R N) : IsModuleStructure R M := by
  obtain ⟨h0, hneg, hsm, hadd⟩ := hom_map_ops f
  constructor <;> intros <;> apply f.injective <;> simp only [hadd, h0, hneg, hsm, hN.add_assoc,
    hN.zero_add, hN.add_zero, hN.neg_add_cancel, hN.add_comm, hN.one_smul, hN.mul_smul,
    hN.smul_zero, hN.smul_add, hN.add_smul, hN.zero_smul]

private lemma isModuleStructure_directLimit {R : Type u} [Ring R] {ι : Type w} [Preorder ι]
    [IsDirectedOrder ι] [Nonempty ι] {G : ι → Type w} [∀ i, (moduleLanguage R).Structure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪[moduleLanguage R] G j) [DirectedSystem G fun i j h => f i j h]
    (hG : ∀ i, IsModuleStructure R (G i)) : IsModuleStructure R (Language.DirectLimit G f) := by
  let of := Language.DirectLimit.of (moduleLanguage R) ι G f
  have l3 (x y z : Language.DirectLimit G f) : ∃ i a b c, of i a = x ∧ of i b = y ∧ of i c = z :=
    let ⟨i, v, hv⟩ := Language.DirectLimit.exists_quotient_mk'_sigma_mk'_eq G f ![x, y, z]
    ⟨i, v 0, v 1, v 2, (congr_fun hv 0).symm, (congr_fun hv 1).symm, (congr_fun hv 2).symm⟩
  have hm i := hom_map_ops (of i); constructor <;> intros <;> first
    | (let i := Classical.arbitrary ι; rw [← (hm i).1, ← (hm i).2.2.1, (hG i).smul_zero])
    | (rename_i x y z; obtain ⟨i, _, _, _, rfl, rfl, rfl⟩ := l3 x y z
       simp [← (hm i).2.2.2, (hG i).add_assoc])
    | (rename_i x y; obtain ⟨i, _, _, _, rfl, rfl, _⟩ := l3 x y x
       simp [← (hm i).2.2.2, ← (hm i).2.2.1, (hG i).add_comm, (hG i).smul_add])
    | (rename_i x; obtain ⟨i, _, _, _, rfl, _, _⟩ := l3 x x x
       simp [← (hm i).1, ← (hm i).2.1, ← (hm i).2.2.1, ← (hm i).2.2.2, (hG i).zero_add,
         (hG i).add_zero, (hG i).neg_add_cancel, (hG i).one_smul, (hG i).mul_smul,
         (hG i).add_smul, (hG i).zero_smul])

private lemma card_moduleLanguage_lift_le (R : Type u) {κ : Cardinal.{max u w}}
    (hκ : max ℵ₀ (Cardinal.lift.{w, u} #R) ≤ κ) :
    Cardinal.lift.{max u w, u} (moduleLanguage R).card ≤ Cardinal.lift.{u, max u w} κ := by
  have hinj : Function.Injective (fun
      | ⟨0, _⟩ => Sum.inl ⟨0⟩ | ⟨1, Sum.inl _⟩ => Sum.inl ⟨1⟩ | ⟨1, Sum.inr r⟩ => Sum.inr r
      | ⟨2, _⟩ => Sum.inl ⟨2⟩ | ⟨_ + 3, e⟩ => PEmpty.elim e :
      (Σ n, (moduleLanguage R).Functions n) → ULift.{u} (Fin 3) ⊕ R) :=
    Function.LeftInverse.injective (g := fun
      | Sum.inl ⟨⟨0, _⟩⟩ => ⟨0, PUnit.unit⟩ | Sum.inl ⟨⟨1, _⟩⟩ => ⟨1, Sum.inl PUnit.unit⟩
      | Sum.inl ⟨⟨2, _⟩⟩ => ⟨2, PUnit.unit⟩ | Sum.inr r => ⟨1, Sum.inr r⟩) fun
      | ⟨0, _⟩ | ⟨1, Sum.inl _⟩ | ⟨1, Sum.inr _⟩ | ⟨2, _⟩ => rfl | ⟨_ + 3, e⟩ => PEmpty.elim e
  have hr : #(Σ l, (moduleLanguage R).Relations l) = 0 :=
    Cardinal.mk_eq_zero_iff.mpr ⟨fun ⟨_, e⟩ => PEmpty.elim e⟩
  have hc : (moduleLanguage R).card ≤ max ℵ₀ #R := by
    rw [Language.card, Language.Symbols, Cardinal.mk_sum, hr]
    simp only [Cardinal.lift_zero, add_zero, Cardinal.lift_id'.{u, 0}]
    refine (Cardinal.mk_le_of_injective hinj).trans ?_
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_uLift, Cardinal.mk_fin,
      Cardinal.lift_natCast]
    exact (add_le_add (Cardinal.natCast_lt_aleph0.le.trans (le_max_left _ _))
      (le_max_right _ _)).trans (by rw [Cardinal.add_eq_self (le_max_left _ _)])
  simpa [Cardinal.lift_lift, Cardinal.lift_id'.{u, w}] using Cardinal.lift_le.{u, max u w}.mpr
    ((by simpa [Cardinal.lift_max, Cardinal.lift_aleph0] using Cardinal.lift_le.{w, u}.mpr hc :
      Cardinal.lift.{w, u} (moduleLanguage R).card ≤ max ℵ₀ (Cardinal.lift.{w, u} #R)).trans hκ)

private lemma realize_foldr_inf {L : Language.{u, v}} {α M : Type*} [L.Structure M]
    (v : α → M) (l : List (L.Formula α)) : (l.foldr (· ⊓ ·) ⊤).Realize v ↔ ∀ φ ∈ l, φ.Realize v :=
  by induction l with | nil => simp | cons _ _ ih => simp [ih]

private def modLinTerm (R : Type u) (m : ℕ) :
    ∀ {n : ℕ}, (Fin n → R) → (moduleLanguage R).Term (Fin m ⊕ Fin n)
  | 0, _ => Term.func (L := moduleLanguage R) (l := 0) PUnit.unit Fin.elim0
  | _ + 1, c => Term.func (L := moduleLanguage R) (l := 2) PUnit.unit
      ![Term.func (L := moduleLanguage R) (l := 1) (Sum.inr (c 0)) ![Term.var (Sum.inr 0)],
        (modLinTerm R m (c ∘ Fin.succ)).relabel (Sum.map id Fin.succ)]

private lemma realize_modLinTerm {R : Type u} {M : Type w} [(moduleLanguage R).Structure M]
    {m n : ℕ} (c : Fin n → R) (u : Fin m → M) (v : Fin n → M) :
    (modLinTerm R m c).realize (Sum.elim u v) = modFinSum R fun j => modSmul R M (c j) (v j) := by
  induction n with | zero => exact congrArg _ (funext fun i => i.elim0) | succ _ ih =>
    simp only [modLinTerm, Term.realize, modFinSum, modAdd, modSmul]; congr 1; funext i; fin_cases i
    · exact congrArg _ (funext fun | ⟨0, _⟩ => rfl)
    · change Term.realize (Sum.elim u v) ((modLinTerm R m _).relabel _) = _
      rw [Term.realize_relabel, show Sum.elim u v ∘ Sum.map id Fin.succ = Sum.elim u (v ∘ Fin.succ)
        from funext fun | Sum.inl _ => rfl | Sum.inr _ => rfl]; exact ih _ _

private lemma isPureEmb_of_elementaryEmbedding {R : Type u} {M N : Type w}
    [(moduleLanguage R).Structure M] [(moduleLanguage R).Structure N]
    (e : M ↪ₑ[moduleLanguage R] N) : IsPureEmb R e.toEmbedding := fun m n A b ⟨y, hy⟩ => by
  let φ : (moduleLanguage R).Formula (Fin m) := Formula.iExs (Fin n) (((List.finRange m).map
    fun i => (modLinTerm R m (A i)).equal (Term.var (Sum.inl i))).foldr (· ⊓ ·) ⊤)
  obtain ⟨x, hx⟩ := Formula.realize_iExs.mp ((e.map_formula φ b).mp (Formula.realize_iExs.mpr
    ⟨y, (realize_foldr_inf _ _).mpr fun _ hψ => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hψ; simpa [realize_modLinTerm] using hy i⟩))
  exact ⟨x, fun i => by simpa [realize_modLinTerm] using
    (realize_foldr_inf _ _).mp hx _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)⟩

/-- Canonical algebraic AEC of left `R`-modules with pure embeddings over a ring `R`. -/
noncomputable def pureSubmoduleAEC (R : Type u) [Ring R] :
    AbstractElementaryClass.{u, 0, max u w} (moduleLanguage R) where
  inClassSet := { p | let _ := p.2; IsModuleStructure R p.1 }
  isStrongEmbSet := { p | let _ := p.2.2.1; let _ := p.2.2.2.1
    IsModuleStructure R p.1 ∧ IsModuleStructure R p.2.1 ∧ IsPureEmb R p.2.2.2.2 }
  inClass_dom h := h.1; inClass_cod h := h.2.1
  isStrongEmb_of_equiv e hM := ⟨hM, isModuleStructure_of_emb e.symm.toEmbedding hM,
    fun _ _ A _ ⟨y, hy⟩ => ⟨fun j => e.symm (y j), fun i => e.injective <| by
      rw [hom_map_linComb e]
      simpa only [Language.Equiv.coe_toEmbedding, Language.Equiv.apply_symm_apply] using hy i⟩⟩
  isStrongEmb_comp hf hg := ⟨hf.1, hg.2.1, fun m n A b h => hf.2.2 m n A b (hg.2.2 m n A _ h)⟩
  coherence {_ _ _} _ _ _ {f g} hg hgf := ⟨hgf.1, hg.1, fun m n A b ⟨y, hy⟩ => hgf.2.2 m n A b
    ⟨fun j => g (y j), fun i => by rw [← hom_map_linComb g]; exact congrArg g (hy i)⟩⟩
  isStrongEmb_chainLimit_of {ι} _ _ _ {G} _ f _ hf i := by
    have hG := fun j => (hf j j le_rfl).1
    refine ⟨hG i, isModuleStructure_directLimit f hG, fun m n A b ⟨y, hy⟩ => ?_⟩
    obtain ⟨k, y', rfl⟩ := Language.DirectLimit.exists_quotient_mk'_sigma_mk'_eq G f y
    obtain ⟨l, hil, hkl⟩ := directed_of (· ≤ ·) i k
    let ofl := Language.DirectLimit.of (moduleLanguage R) ι G f l
    refine (hf i l hil).2.2 m n A b ⟨fun j => f k l hkl (y' j), fun r => ofl.injective ?_⟩
    rw [hom_map_linComb ofl]
    have h1 : modFinSum R (fun j => modSmul R _ (A r j) (Language.DirectLimit.of _ ι G f k (y' j)))
        = Language.DirectLimit.of _ ι G f i (b r) := hy r
    simpa only [ofl, Language.DirectLimit.of_f (f := f)] using h1
  isStrongEmb_chainLimit_lift {ι} _ _ _ {G} _ f _ hf {P} _ g hg hgp := by
    have hG := fun j => (hf j j le_rfl).1
    refine ⟨isModuleStructure_directLimit f hG, (hgp (Classical.arbitrary ι)).2.1,
      fun m n A b ⟨z, hz⟩ => ?_⟩
    obtain ⟨i, b', rfl⟩ := Language.DirectLimit.exists_quotient_mk'_sigma_mk'_eq G f b
    obtain ⟨x', hx'⟩ := (hgp i).2.2 m n A b' ⟨z, fun r => by simpa using hz r⟩
    let ofi := Language.DirectLimit.of (moduleLanguage R) ι G f i
    exact ⟨fun j => ofi (x' j), fun r => by rw [← hom_map_linComb ofi]; exact congrArg ofi (hx' r)⟩
  lsNumber := max ℵ₀ (Cardinal.lift.{w, u} #R); aleph0_le_lsNumber := le_max_left _ _
  card_lang_le_lsNumber := card_moduleLanguage_lift_le R le_rfl
  exists_strongSubstructure_card_le {M} _ hM A := by
    have : Nonempty M := ⟨modZero R M⟩
    obtain ⟨S, hAS, hSc⟩ := exists_elemSub_card_le (L := moduleLanguage R) A (le_max_left _ _)
      (card_moduleLanguage_lift_le R le_rfl)
    exact ⟨S.toSubstructure, hAS, ⟨isModuleStructure_of_emb S.toSubstructure.subtype hM, hM,
      isPureEmb_of_elementaryEmbedding S.subtype⟩, hSc⟩

@[simp] theorem pureSubmoduleAEC_inClass_iff (R : Type u) [Ring R]
    (M : Type (max u w)) [(moduleLanguage R).Structure M] :
    (pureSubmoduleAEC.{u, w} R).InClass M ↔ IsModuleStructure R M := Iff.rfl

@[simp] theorem pureSubmoduleAEC_isStrongEmb_iff (R : Type u) [Ring R]
    {M N : Type (max u w)} [(moduleLanguage R).Structure M] [(moduleLanguage R).Structure N]
    (f : M ↪[moduleLanguage R] N) : (pureSubmoduleAEC.{u, w} R).IsStrongEmb f ↔
      IsModuleStructure R M ∧ IsModuleStructure R N ∧ IsPureEmb R f := Iff.rfl

/-- Every split injection (with homomorphism retraction) is pure in `pureSubmoduleAEC R`. -/
theorem pureSubmodule_isStrongEmb_of_split (R : Type u) [Ring R]
    {M N : Type (max u w)} [(moduleLanguage R).Structure M] [(moduleLanguage R).Structure N]
    (hM : IsModuleStructure R M) (hN : IsModuleStructure R N)
    (f : M ↪[moduleLanguage R] N) (r : N →[moduleLanguage R] M) (hret : ∀ x : M, r (f x) = x) :
    (pureSubmoduleAEC.{u, w} R).IsStrongEmb f := ⟨hM, hN, fun _ _ A _ ⟨y, hy⟩ =>
  ⟨fun j => r (y j), fun i => by rw [← hom_map_linComb r, hy i, hret]⟩⟩
/-! ## Section 4: Directed Colimit Extension Theorem -/
section DirColim
variable {L : Language.{u, v}}
private def IsStrongDirectLimit (K : AbstractElementaryClass.{u, v, w} L) {ι : Type w} [Preorder ι]
    [IsDirectedOrder ι] [Nonempty ι] {G : ι → Type w} [∀ i, L.Structure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪[L] G j) [DirectedSystem G fun i j h => f i j h] : Prop :=
  K.InClass (Language.DirectLimit G f) ∧ (∀ i, K.IsStrongEmb (Language.DirectLimit.of L ι G f i)) ∧
  ∀ {P : Type w} [L.Structure P] (g : ∀ i, G i ↪[L] P) (hg : ∀ i j h x, g j (f i j h x) = g i x),
    (∀ i, K.IsStrongEmb (g i)) → K.IsStrongEmb (Language.DirectLimit.lift L ι G f g hg)

private lemma directLimit_ext {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {G : ι → Type*} [∀ i, L.Structure (G i)] (f : ∀ i j, i ≤ j → G i ↪[L] G j)
    [DirectedSystem G fun i j h => f i j h] {P : Type*} [L.Structure P]
    {g₁ g₂ : Language.DirectLimit G f ↪[L] P} (h : ∀ i x,
      g₁ (Language.DirectLimit.of L ι G f i x) = g₂ (Language.DirectLimit.of L ι G f i x))
    (z : Language.DirectLimit G f) : g₁ z = g₂ z :=
  let ⟨i, x, hx⟩ := Language.DirectLimit.exists_of z; hx ▸ h i x

private theorem aec_directLimit_of_chainIso (K : AbstractElementaryClass.{u, v, w} L)
    {ι : Type w} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {G : ι → Type w}
    [∀ i, L.Structure (G i)] (f : ∀ i j, i ≤ j → G i ↪[L] G j)
    [DirectedSystem G fun i j h => f i j h] {J : Type w} [LinearOrder J]
    [IsWellOrder J (· < ·)] [Nonempty J] {D : J → Type w} [∀ j, L.Structure (D j)]
    (t : ∀ a b, a ≤ b → D a ↪[L] D b) [DirectedSystem D fun a b h => t a b h]
    (ht : ∀ a b h, K.IsStrongEmb (t a b h)) (ψ : ∀ j, D j ↪[L] Language.DirectLimit G f)
    (hψ : ∀ a b h z, ψ b (t a b h z) = ψ a z) (hfac : ∀ i : ι, ∃ (j : J) (e : G i ↪[L] D j),
      K.IsStrongEmb e ∧ (ψ j).comp e = Language.DirectLimit.of L ι G f i)
    (hlift : ∀ {P : Type w} [L.Structure P] (g : ∀ i, G i ↪[L] P)
      (_hg : ∀ i j h x, g j (f i j h x) = g i x), (∀ i, K.IsStrongEmb (g i)) →
      ∃ (gJ : ∀ j, D j ↪[L] P) (_hgJ : ∀ a b h z, gJ b (t a b h z) = gJ a z),
        (∀ j, K.IsStrongEmb (gJ j)) ∧ ∀ i j (e : G i ↪[L] D j),
          (ψ j).comp e = Language.DirectLimit.of L ι G f i → ∀ x, gJ j (e x) = g i x) :
    IsStrongDirectLimit K f := by
  let Φemb := Language.DirectLimit.lift L J D t ψ hψ
  let ofG := Language.DirectLimit.of L ι G f; let ofD := Language.DirectLimit.of L J D t
  have hΦ : ∀ {i j} {e : G i ↪[L] D j}, (ψ j).comp e = ofG i → ∀ x, Φemb (ofD j (e x)) = ofG i x :=
    fun he x => by simpa [Φemb, ofD] using DFunLike.congr_fun he x
  let Φ : Language.DirectLimit D t ≃[L] Language.DirectLimit G f :=
    ⟨_root_.Equiv.ofBijective Φemb ⟨Φemb.injective, fun z =>
      let ⟨i, x, hx⟩ := Language.DirectLimit.exists_of z; let ⟨j, e, _, he⟩ := hfac i
      ⟨_, hx ▸ hΦ he x⟩⟩, Φemb.map_fun', Φemb.map_rel'⟩
  have hof i : K.IsStrongEmb (ofG i) := by
    obtain ⟨j, e, he_str, he⟩ := hfac i
    rw [show ofG i = Φ.toEmbedding.comp ((ofD j).comp e) from Embedding.ext fun x => (hΦ he x).symm]
    exact K.isStrongEmb_equiv_comp
      (K.isStrongEmb_comp he_str (K.isStrongEmb_chainLimit_of t ht j)) Φ
  refine ⟨K.inClass_cod (hof (Classical.arbitrary ι)), hof, fun {P} _ g hg hgs => ?_⟩
  obtain ⟨gJ, hgJ, hgJs, hcompat⟩ := hlift g hg hgs
  let gLim := Language.DirectLimit.lift L J D t gJ hgJ
  rw [show Language.DirectLimit.lift L ι G f g hg = gLim.comp Φ.symm.toEmbedding from
    Embedding.ext <| directLimit_ext f fun i x => by
      obtain ⟨j, e, _, he⟩ := hfac i; have hΦj : Φ (ofD j (e x)) = ofG i x := hΦ he x
      rw [← hΦj, Embedding.comp_apply, Language.Equiv.coe_toEmbedding,
        Language.Equiv.symm_apply_apply, hΦj]; simp only [gLim, ofD, Language.DirectLimit.lift_of]
      exact (hcompat i j e he x).symm]
  exact K.isStrongEmb_comp_equiv (K.isStrongEmb_chainLimit_lift t ht gJ hgJ hgJs) Φ.symm

private theorem aec_directedColimit_of_cofinal_chain (K : AbstractElementaryClass.{u, v, w} L)
    {ι : Type w} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {G : ι → Type w}
    [∀ i, L.Structure (G i)] (f : ∀ i j, i ≤ j → G i ↪[L] G j)
    [ds : DirectedSystem G fun i j h => f i j h] (hf : ∀ i j h, K.IsStrongEmb (f i j h))
    {J : Type w} [LinearOrder J] [IsWellOrder J (· < ·)] [Nonempty J] (c : J → ι)
    (hmono : Monotone c) (hcof : ∀ i : ι, ∃ j : J, i ≤ c j) : IsStrongDirectLimit K f := by
  let f' a b h : G (c a) ↪[L] G (c b) := f (c a) (c b) (hmono h)
  have : DirectedSystem (fun j => G (c j)) (fun a b h => f' a b h) :=
    ⟨fun _ x => ds.map_self x, fun _ _ _ _ _ x => ds.map_map _ _ x⟩
  exact aec_directLimit_of_chainIso K f f' (fun a b h => hf (c a) (c b) (hmono h))
    (fun j => Language.DirectLimit.of L ι G f (c j)) (fun _ _ _ _ => Language.DirectLimit.of_f)
    (fun i => let ⟨j, hij⟩ := hcof i
      ⟨j, f i (c j) hij, hf i (c j) hij, Embedding.ext fun _ => Language.DirectLimit.of_f⟩)
    (fun g hg hgs => ⟨fun j => g (c j), fun a b h x => hg (c a) (c b) (hmono h) x, fun j => hgs _,
      fun _ _ _ he x => by
        simpa only [Embedding.comp_apply, Language.DirectLimit.lift_of] using
          congrArg (Language.DirectLimit.lift L ι G f g hg) (DFunLike.congr_fun he x)⟩)

/-- Shelah's directed colimit extension theorem: Tarski–Vaught closure for well-ordered chains
extends to arbitrary nonempty directed systems `(ι, G, f)` of strong embeddings in an AEC `K`,
proved by strong transfinite induction on `#ι`. -/
theorem aec_directedColimit_universal (K : AbstractElementaryClass.{u, v, w} L)
    {ι : Type w} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {G : ι → Type w}
    [∀ i, L.Structure (G i)] (f : ∀ i j, i ≤ j → G i ↪[L] G j)
    [DirectedSystem G fun i j h => f i j h] (hf : ∀ i j h, K.IsStrongEmb (f i j h)) :
    K.InClass (Language.DirectLimit G f) ∧
    (∀ i, K.IsStrongEmb (Language.DirectLimit.of L ι G f i)) ∧
    ∀ {P : Type w} [L.Structure P] (g : ∀ i, G i ↪[L] P) (hg : ∀ i j h x, g j (f i j h x) = g i x),
      (∀ i, K.IsStrongEmb (g i)) → K.IsStrongEmb (Language.DirectLimit.lift L ι G f g hg) := by
  classical
  suffices hmain : ∀ (κ : Cardinal.{w}) (ι : Type w) [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
      (G : ι → Type w) [∀ i, L.Structure (G i)] (f : ∀ i j, i ≤ j → G i ↪[L] G j)
      [DirectedSystem G fun i j h => f i j h], #ι = κ → (∀ i j h, K.IsStrongEmb (f i j h)) →
      IsStrongDirectLimit K f from hmain (#ι) ι G f rfl hf
  intro κ; induction κ using WellFoundedLT.induction with
  | ind κ ih =>
    intro ι _ _ _ G _ f ds hκ hf; let u (x y : ι) := Classical.choose (directed_of (· ≤ ·) x y)
    have hu1 (x y : ι) : x ≤ u x y := (Classical.choose_spec (directed_of (· ≤ ·) x y)).1
    have hu2 (x y : ι) : y ≤ u x y := (Classical.choose_spec (directed_of (· ≤ ·) x y)).2
    rcases lt_trichotomy κ ℵ₀ with hfin | hcount | huncount
    · have : Finite ι := lt_aleph0_iff_finite.mp (hκ.trans_lt hfin)
      obtain ⟨m, hm⟩ := Finite.bddAbove_range (id : ι → ι)
      exact aec_directedColimit_of_cofinal_chain K f hf (J := PUnit.{w + 1}) (fun _ => m)
        (fun _ _ _ => le_rfl) fun i => ⟨PUnit.unit, hm ⟨i, rfl⟩⟩
    · obtain ⟨e⟩ := Cardinal.eq.mp (show #(ULift.{w} ℕ) = #ι by
        rw [hκ, hcount, mk_uLift, mk_nat, lift_aleph0])
      let c₀ : ℕ → ι := Nat.rec (e ⟨0⟩) fun n cn => u cn (e ⟨n + 1⟩)
      let _ : LinearOrder (ULift.{w} ℕ) := LinearOrder.lift' ULift.down ULift.down_injective
      have : IsWellOrder (ULift.{w} ℕ) (· < ·) := { wf := InvImage.wf ULift.down wellFounded_lt }
      exact aec_directedColimit_of_cofinal_chain K f hf (J := ULift.{w} ℕ) (fun n => c₀ n.down)
        (fun _ _ h => monotone_nat_of_le_succ (fun _ => hu1 _ _) h) fun i => by
          rcases h : e.symm i with ⟨n⟩; have hi : e ⟨n⟩ = i := h ▸ e.apply_symm_apply i
          cases n with | zero => exact ⟨⟨0⟩, hi.ge⟩ | succ k => exact ⟨⟨k + 1⟩, hi ▸ hu2 (c₀ k) _⟩
    · let J : Type w := κ.ord.ToType
      have : Nonempty J := ⟨ToType.mk ⟨0, ord_pos.mpr (aleph0_pos.trans huncount)⟩⟩
      obtain ⟨e⟩ := Cardinal.eq.mp (show #J = #ι by rw [hκ, mk_toType, card_ord])
      let step (n : ℕ) (S : Set ι) : Set ι :=
        Nat.rec S (fun _ T => T ∪ (fun p : T × T => u p.1.1 p.2.1) '' Set.univ) n
      let dirCl (S : Set ι) : Set ι := ⋃ n : ULift.{w} ℕ, step n.down S
      have hstep_mono : ∀ {S₁ S₂ : Set ι}, S₁ ⊆ S₂ → ∀ n, step n S₁ ⊆ step n S₂ := fun hS n => by
        induction n with | zero => exact hS | succ _ ih =>
          rintro z (hz | ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, _, rfl⟩)
          exacts [Or.inl (ih hz), Or.inr ⟨⟨⟨x, ih hx⟩, ⟨y, ih hy⟩⟩, trivial, rfl⟩]
      have hdirCl_dir S : IsDirectedOrder (dirCl S) := ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ =>
        let hle : Monotone (fun n => step n S) := monotone_nat_of_le_succ fun _ _ => Or.inl
        let ⟨⟨m⟩, hm⟩ := mem_iUnion.mp hx; let ⟨⟨n⟩, hn⟩ := mem_iUnion.mp hy
        ⟨⟨u x y, mem_iUnion.mpr ⟨⟨max m n + 1⟩, Or.inr ⟨⟨⟨x, hle (le_max_left m n) hm⟩,
          ⟨y, hle (le_max_right m n) hn⟩⟩, trivial, rfl⟩⟩⟩, hu1 x y, hu2 x y⟩⟩
      have hdirCl_card S : #(dirCl S) ≤ max ℵ₀ #S := by
        let μ := max ℵ₀ #S; have hμ := le_max_left ℵ₀ #S; have hsc (n : ℕ) : #↥(step n S) ≤ μ := by
          induction n with | zero => exact le_max_right _ _ | succ _ ih =>
            refine (mk_union_le _ _).trans ((add_le_add ih (mk_image_le.trans ?_)).trans
              (by rw [add_eq_self hμ]))
            rw [mk_univ, mk_prod, Cardinal.lift_id]
            exact (mul_le_mul' ih ih).trans (by rw [mul_eq_self hμ])
        exact (mk_iUnion_le_sum_mk.trans (sum_le_sum _ (fun _ : ULift.{w} ℕ => μ)
          fun n => hsc n.down)).trans (by rw [sum_const, Cardinal.lift_id, Cardinal.lift_id,
            mk_uLift, mk_nat, lift_aleph0, aleph0_mul_eq hμ])
      let I (α : J) : Set ι := dirCl (e '' {β : J | β ≤ α})
      have hI_mem (α : J) : e α ∈ I α := mem_iUnion.mpr ⟨⟨0⟩, mem_image_of_mem e (le_rfl : α ≤ α)⟩
      have : ∀ α, Nonempty (I α) := fun α => ⟨⟨e α, hI_mem α⟩⟩
      have : ∀ α, IsDirectedOrder (I α) := fun α => hdirCl_dir _
      have hI_mono : ∀ {α β : J}, α ≤ β → I α ⊆ I β := fun h _ hx =>
        let ⟨⟨n⟩, hn⟩ := mem_iUnion.mp hx
        mem_iUnion.mpr ⟨⟨n⟩, hstep_mono (image_mono fun _ hγ => le_trans hγ h) n hn⟩
      have hI_card (α : J) : #(I α) < κ := by
        refine (hdirCl_card _).trans_lt (max_lt huncount (mk_image_le.trans_lt ?_))
        rw [show {β : J | β ≤ α} = insert α {β : J | β < α} from (by ext β; simp [le_iff_eq_or_lt])]
        have hbij : ({β : J | β < α} : Set J) ≃ α.toOrd.1.ToType :=
          ⟨fun ⟨β, hβ⟩ => ToType.mk ⟨β.toOrd.1, ToType.mk.symm.lt_iff_lt.mpr hβ⟩,
           fun γ => ⟨ToType.mk ⟨γ.toOrd.1, mem_Iio.mpr (γ.toOrd.2.trans α.toOrd.2)⟩,
             ToType.mk.symm.lt_iff_lt.mp (by rw [OrderIso.symm_apply_apply]; exact γ.toOrd.2)⟩,
           fun _ => by ext; simp, fun _ => by simp⟩
        refine mk_insert_le.trans_lt (add_lt_of_lt huncount.le ?_ (one_le_aleph0.trans_lt huncount))
        rw [mk_congr hbij, mk_toType]; exact lt_ord.mp α.toOrd.2
      let Gsub (α : J) (x : I α) := G x.1
      let fsub (α : J) (x y : I α) (h : x ≤ y) : Gsub α x ↪[L] Gsub α y := f x.1 y.1 h
      have : ∀ α, DirectedSystem (Gsub α) (fun x y h => fsub α x y h) :=
        fun _ => ⟨fun _ a => ds.map_self a, fun _ _ _ _ _ a => ds.map_map _ _ a⟩
      have hIH α := ih #(I α) (hI_card α) (I α) (Gsub α) (fsub α) rfl fun x y h => hf x.1 y.1 h
      let D (α : J) := Language.DirectLimit (Gsub α) (fsub α)
      let ofS (α : J) := Language.DirectLimit.of L (I α) (Gsub α) (fsub α)
      let t (α β : J) (h : α ≤ β) : D α ↪[L] D β :=
        Language.DirectLimit.lift L (I α) (Gsub α) (fsub α) (fun x => ofS β ⟨x.1, hI_mono h x.2⟩)
          fun x y hij _ => Language.DirectLimit.of_f (G := Gsub β) (f := fsub β)
            (i := ⟨x.1, hI_mono h x.2⟩) (j := ⟨y.1, hI_mono h y.2⟩) (hij := hij)
      have : DirectedSystem D (fun α β h => t α β h) :=
        ⟨fun α => directLimit_ext (fsub α) (g₂ := Embedding.refl L (D α)) fun _ _ => by
          dsimp only [t, ofS]; rw [Language.DirectLimit.lift_of]; rfl,
         fun ⦃γ β α⦄ h1 h2 => directLimit_ext (fsub α) (g₁ := (t β γ h2).comp (t α β h1))
           (g₂ := t α γ (h1.trans h2)) fun _ _ => by
             dsimp only [Embedding.comp_apply, t, ofS]; repeat rw [Language.DirectLimit.lift_of]⟩
      let ψ (α : J) : D α ↪[L] Language.DirectLimit G f :=
        Language.DirectLimit.lift L (I α) (Gsub α) (fsub α)
          (fun x => Language.DirectLimit.of L ι G f x.1) (fun _ _ _ _ => Language.DirectLimit.of_f)
      exact aec_directLimit_of_chainIso K f t
        (fun α β h => (hIH α).2.2 _ _ fun x => (hIH β).2.1 ⟨x.1, hI_mono h x.2⟩) ψ
        (fun a b h => directLimit_ext (fsub a) (g₁ := (ψ b).comp (t a b h)) (g₂ := ψ a) fun _ _ =>
          by dsimp only [Embedding.comp_apply, ψ, t, ofS]; repeat rw [Language.DirectLimit.lift_of])
        (fun i => let hi : i ∈ I (e.symm i) := by simpa using hI_mem (e.symm i)
          ⟨e.symm i, ofS (e.symm i) ⟨i, hi⟩, (hIH _).2.1 ⟨i, hi⟩, Embedding.ext fun _ => by
            dsimp only [Embedding.comp_apply, ψ, ofS]; rw [Language.DirectLimit.lift_of]⟩)
        (fun {P} _ g hg hgs =>
          let gJ (α : J) := Language.DirectLimit.lift L (I α) (Gsub α) (fsub α) (fun x => g x.1)
            fun _ _ h a => hg _ _ h a
          ⟨gJ, fun a b h => directLimit_ext (fsub a) (g₁ := (gJ b).comp (t a b h)) (g₂ := gJ a)
            fun _ _ => by dsimp only [Embedding.comp_apply, gJ, t, ofS]
                          repeat rw [Language.DirectLimit.lift_of],
           fun α => (hIH α).2.2 _ _ fun x => hgs x.1, fun i α ev hev a => by
             have h1 := congrArg (Language.DirectLimit.lift L ι G f g hg) (DFunLike.congr_fun hev a)
             dsimp only [Embedding.comp_apply] at h1; rw [Language.DirectLimit.lift_of] at h1
             rw [← h1]; exact directLimit_ext (fsub α) (g₁ := gJ α)
               (g₂ := (Language.DirectLimit.lift L ι G f g hg).comp (ψ α)) (fun _ _ => by
                 dsimp only [Embedding.comp_apply, gJ, ψ]
                 repeat rw [Language.DirectLimit.lift_of]) (ev a)⟩)
end DirColim
/-! ## Section 5: Orbital Galois Types, Syntactic Coincidence, and Tameness -/
section Galois
variable {L : Language.{u, v}}
/-- Orbital **Galois type equivalence** over `M ∈ K`: tuples `a₁, a₂` over strong embeddings
`f₁ : M ↪_K N₁`, `f₂ : M ↪_K N₂` realize the same Galois type iff they amalgamate over `M`. -/
def GaloisTypeEquiv (K : AbstractElementaryClass.{u, v, w} L) {M N₁ N₂ : Type w}
    [L.Structure M] [L.Structure N₁] [L.Structure N₂] {α : Type z}
    (f₁ : M ↪[L] N₁) (a₁ : α → N₁) (f₂ : M ↪[L] N₂) (a₂ : α → N₂) : Prop :=
  K.IsStrongEmb f₁ ∧ K.IsStrongEmb f₂ ∧
  ∃ (P : Type w) (_ : L.Structure P) (g₁ : N₁ ↪[L] P) (g₂ : N₂ ↪[L] P),
    K.IsStrongEmb g₁ ∧ K.IsStrongEmb g₂ ∧ g₁.comp f₁ = g₂.comp f₂ ∧ g₁ ∘ a₁ = g₂ ∘ a₂

theorem galoisTypeEquiv_def (K : AbstractElementaryClass.{u, v, w} L) {M N₁ N₂ : Type w}
    [L.Structure M] [L.Structure N₁] [L.Structure N₂] {α : Type z}
    (f₁ : M ↪[L] N₁) (a₁ : α → N₁) (f₂ : M ↪[L] N₂) (a₂ : α → N₂) :
    GaloisTypeEquiv K f₁ a₁ f₂ a₂ = (K.IsStrongEmb f₁ ∧ K.IsStrongEmb f₂ ∧
      ∃ (P : Type w) (_ : L.Structure P) (g₁ : N₁ ↪[L] P) (g₂ : N₂ ↪[L] P),
        K.IsStrongEmb g₁ ∧ K.IsStrongEmb g₂ ∧ g₁.comp f₁ = g₂.comp f₂ ∧ g₁ ∘ a₁ = g₂ ∘ a₂) :=
  by unfold GaloisTypeEquiv; rfl

/-- Reflexivity of orbital Galois type equivalence (unconditional). -/
theorem GaloisTypeEquiv.refl {K : AbstractElementaryClass.{u, v, w} L} {M N : Type w}
    [L.Structure M] [L.Structure N] {α : Type z} {f : M ↪[L] N} (hf : K.IsStrongEmb f)
    (a : α → N) : GaloisTypeEquiv K f a f a :=
  ⟨hf, hf, N, inferInstance, Embedding.refl L N, Embedding.refl L N,
    K.isStrongEmb_refl (K.inClass_cod hf), K.isStrongEmb_refl (K.inClass_cod hf), rfl, rfl⟩

/-- Symmetry of orbital Galois type equivalence (unconditional). -/
theorem GaloisTypeEquiv.symm {K : AbstractElementaryClass.{u, v, w} L} {M N₁ N₂ : Type w}
    [L.Structure M] [L.Structure N₁] [L.Structure N₂] {α : Type z}
    {f₁ : M ↪[L] N₁} {a₁ : α → N₁} {f₂ : M ↪[L] N₂} {a₂ : α → N₂}
    (h : GaloisTypeEquiv K f₁ a₁ f₂ a₂) : GaloisTypeEquiv K f₂ a₂ f₁ a₁ :=
  let ⟨hf₁, hf₂, P, hP, g₁, g₂, hg₁, hg₂, hf, ha⟩ := h
  ⟨hf₂, hf₁, P, hP, g₂, g₁, hg₂, hg₁, hf.symm, ha.symm⟩

/-- Transitivity of orbital Galois type equivalence under the Amalgamation Property `HasAP`. -/
theorem GaloisTypeEquiv.trans {K : AbstractElementaryClass.{u, v, w} L} (hAP : K.HasAP)
    {M N₁ N₂ N₃ : Type w} [L.Structure M] [L.Structure N₁] [L.Structure N₂] [L.Structure N₃]
    {α : Type z} {f₁ : M ↪[L] N₁} {a₁ : α → N₁} {f₂ : M ↪[L] N₂} {a₂ : α → N₂}
    {f₃ : M ↪[L] N₃} {a₃ : α → N₃} (h₁₂ : GaloisTypeEquiv K f₁ a₁ f₂ a₂)
    (h₂₃ : GaloisTypeEquiv K f₂ a₂ f₃ a₃) : GaloisTypeEquiv K f₁ a₁ f₃ a₃ :=
  let ⟨hf₁, _, _, _, g₁, g₂, hg₁, hg₂, hf12, ha12⟩ := h₁₂
  let ⟨_, hf₃, _, _, h₂, h₃, hh₂, hh₃, hf23, ha23⟩ := h₂₃
  let ⟨Q, _, k₁, k₂, hk₁, hk₂, hk⟩ := hAP g₂ h₂ hg₂ hh₂
  ⟨hf₁, hf₃, Q, inferInstance, k₁.comp g₁, k₂.comp h₃, K.isStrongEmb_comp hg₁ hk₁,
    K.isStrongEmb_comp hh₃ hk₂, Embedding.ext fun m =>
      (congrArg k₁ (DFunLike.congr_fun hf12 m)).trans
        ((DFunLike.congr_fun hk (f₂ m)).trans (congrArg k₂ (DFunLike.congr_fun hf23 m))),
    funext fun i => (congrArg k₁ (congr_fun ha12 i)).trans
      ((DFunLike.congr_fun hk (a₂ i)).trans (congrArg k₂ (congr_fun ha23 i)))⟩

/-- Restricting the base along a strong embedding preserves Galois type equivalence. -/
theorem GaloisTypeEquiv.restrictBase {K : AbstractElementaryClass.{u, v, w} L}
    {M₀ M N₁ N₂ : Type w} [L.Structure M₀] [L.Structure M] [L.Structure N₁] [L.Structure N₂]
    {α : Type z} {f₁ : M ↪[L] N₁} {a₁ : α → N₁} {f₂ : M ↪[L] N₂} {a₂ : α → N₂}
    (h : GaloisTypeEquiv K f₁ a₁ f₂ a₂) {j : M₀ ↪[L] M} (hj : K.IsStrongEmb j) :
    GaloisTypeEquiv K (f₁.comp j) a₁ (f₂.comp j) a₂ :=
  let ⟨hf₁, hf₂, P, _, g₁, g₂, hg₁, hg₂, hfg, ha⟩ := h
  ⟨K.isStrongEmb_comp hj hf₁, K.isStrongEmb_comp hj hf₂, P, inferInstance, g₁, g₂, hg₁, hg₂,
    Embedding.ext fun m => DFunLike.congr_fun hfg (j m), ha⟩

/-- Reindexing tuples preserves Galois type equivalence. -/
theorem GaloisTypeEquiv.relabel {K : AbstractElementaryClass.{u, v, w} L} {M N₁ N₂ : Type w}
    [L.Structure M] [L.Structure N₁] [L.Structure N₂] {α β : Type*}
    {f₁ : M ↪[L] N₁} {a₁ : α → N₁} {f₂ : M ↪[L] N₂} {a₂ : α → N₂}
    (h : GaloisTypeEquiv K f₁ a₁ f₂ a₂) (r : β → α) : GaloisTypeEquiv K f₁ (a₁ ∘ r) f₂ (a₂ ∘ r) :=
  let ⟨hf₁, hf₂, P, _, g₁, g₂, hg₁, hg₂, hfg, ha⟩ := h
  ⟨hf₁, hf₂, P, inferInstance, g₁, g₂, hg₁, hg₂, hfg, funext fun b => congr_fun ha (r b)⟩

private lemma firstOrderElementary_amalgam (T : L.Theory) {N₁ N₂ : Type (max u v w)}
    [L.Structure N₁] [L.Structure N₂] (h₁ : (firstOrderElementary_toAEC.{u, v, w} T).InClass N₁)
    (h₂ : (firstOrderElementary_toAEC.{u, v, w} T).InClass N₂) {β : Type*} (u₁ : β → N₁)
    (u₂ : β → N₂) (hsyn : ∀ φ : L.Formula β, φ.Realize u₁ ↔ φ.Realize u₂) :
    ∃ (P : Type (max u v w)) (_ : L.Structure P) (g₁ : N₁ ↪[L] P) (g₂ : N₂ ↪[L] P),
      (firstOrderElementary_toAEC.{u, v, w} T).IsStrongEmb g₁ ∧
      (firstOrderElementary_toAEC.{u, v, w} T).IsStrongEmb g₂ ∧ g₁ ∘ u₁ = g₂ ∘ u₂ := by classical
  have : Nonempty N₁ := h₁.1; have : Nonempty N₂ := h₂.1; have : N₁ ⊨ T := h₁.2
  let ι₁ : L[[N₁]] →ᴸ L[[N₁ ⊕ N₂]] := (LHom.id L).sumMap (LHom.constantsOnMap Sum.inl)
  let ι₂ : L[[N₂]] →ᴸ L[[N₁ ⊕ N₂]] := (LHom.id L).sumMap (LHom.constantsOnMap Sum.inr)
  let eqS (b : β) : L[[N₁ ⊕ N₂]].Sentence :=
    (L.con (Sum.inl (u₁ b))).term.equal (L.con (Sum.inr (u₂ b))).term
  let Γ := (ι₁.onTheory (L.elementaryDiagram N₁) ∪ ι₂.onTheory (L.elementaryDiagram N₂)) ∪
    Set.range eqS
  have hsat : Γ.IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]; intro Γ₀ hΓ₀
    let S₂ := Γ₀.biUnion fun s =>
      if h : ∃ φ ∈ L.elementaryDiagram N₂, ι₂.onSentence φ = s then {Classical.choose h} else ∅
    let FB := Γ₀.biUnion fun s => if h : ∃ b : β, eqS b = s then {Classical.choose h} else ∅
    let θ₀ : L.Formula N₂ := (S₂.toList.map Formula.equivSentence.symm).foldr (· ⊓ ·) ⊤
    have hθ₀ : θ₀.Realize (id : N₂ → N₂) := (realize_foldr_inf _ _).mpr fun ψ hψ => by
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hψ
      obtain ⟨_, _, hs⟩ := Finset.mem_biUnion.mp (Finset.mem_toList.mp hφ); split_ifs at hs with hex
      · exact (Formula.realize_equivSentence_symm_con N₂ φ).mpr
          ((Finset.mem_singleton.mp hs) ▸ (Classical.choose_spec hex).1)
      · exact (Finset.notMem_empty _ hs).elim
    let C := θ₀.freeVarFinset ∪ FB.image u₂
    let eqForm (b : {b // b ∈ FB}) : L.Formula (β ⊕ C) := (Term.var (Sum.inl b.1)).equal
      (Term.var (Sum.inr ⟨u₂ b.1, Finset.mem_union_right _ (Finset.mem_image_of_mem u₂ b.2)⟩))
    let χ : L.Formula β := Formula.iExs C ((θ₀.restrictFreeVar fun v =>
      Sum.inr ⟨v.1, Finset.mem_union_left _ v.2⟩) ⊓ (FB.attach.toList.map eqForm).foldr (· ⊓ ·) ⊤)
    have hχ₂ : χ.Realize u₂ := Formula.realize_iExs.mpr ⟨Subtype.val, Formula.realize_inf.mpr
      ⟨(BoundedFormula.realize_restrictFreeVar (v := Sum.elim u₂ Subtype.val) (id : N₂ → N₂)
        fun _ => rfl).mpr hθ₀, (realize_foldr_inf _ _).mpr fun _ hψ =>
          let ⟨b, _, hb⟩ := List.mem_map.mp hψ; hb ▸ by simp [eqForm]⟩⟩
    obtain ⟨w₁, hw₁⟩ := Formula.realize_iExs.mp ((hsyn χ).mpr hχ₂); rw [Formula.realize_inf] at hw₁
    let v₂ (y : N₂) : N₁ := if hy : y ∈ C then w₁ ⟨y, hy⟩ else Classical.arbitrary N₁
    let _ : (constantsOn (N₁ ⊕ N₂)).Structure N₁ := constantsOn.structure (Sum.elim id v₂)
    have hθ₀_N₁ : θ₀.Realize v₂ := (BoundedFormula.realize_restrictFreeVar (v := Sum.elim u₁ w₁)
      v₂ fun v => by simp only [Sum.elim_inr, v₂]; exact (dite_eq_left_iff.mpr fun h =>
        absurd (Finset.mem_union_left _ v.2) h).symm).mp hw₁.1
    have hB_N₁ : ∀ b ∈ FB, u₁ b = v₂ (u₂ b) := fun b hb => by
      have h1 := (realize_foldr_inf _ _).mp hw₁.2 (eqForm ⟨b, hb⟩)
        (List.mem_map.mpr ⟨⟨b, hb⟩, Finset.mem_toList.mpr (Finset.mem_attach FB _), rfl⟩)
      simp only [eqForm, Formula.realize_equal, Term.realize_var, Sum.elim_inl, Sum.elim_inr] at h1
      exact h1.trans (dite_eq_left_iff.mpr fun h =>
        absurd (Finset.mem_union_right _ (Finset.mem_image_of_mem u₂ hb)) h).symm
    have hT₀ : N₁ ⊨ (Γ₀ : L[[N₁ ⊕ N₂]].Theory) := ⟨fun s hs => by
      have hExp {α : Type _} (c : α → N₁ ⊕ N₂) (f : α → N₁)
          (h : ∀ a, Sum.elim id v₂ (c a) = f a) : let _ := constantsOn.structure f
          ((LHom.id L).sumMap (LHom.constantsOnMap c)).IsExpansionOn N₁ :=
        let _ := constantsOn.structure f
        ⟨fun {n} fn _ => by cases fn with | inl _ => rfl | inr a => cases n with
          | zero => exact h a | succ _ => exact PEmpty.elim a,
         fun r _ => by cases r with | inl _ => rfl | inr e => exact Empty.elim e⟩
      rcases hΓ₀ hs with (⟨φ, hφ, rfl⟩ | ⟨φ, hφ, rfl⟩) | ⟨b, rfl⟩
      · have : ι₁.IsExpansionOn N₁ := hExp Sum.inl id fun _ => rfl
        exact (LHom.realize_onSentence (M := N₁) ι₁ φ).mpr hφ
      · have hex : ∃ ψ ∈ L.elementaryDiagram N₂, ι₂.onSentence ψ = ι₂.onSentence φ := ⟨φ, hφ, rfl⟩
        have hψS₂ : Classical.choose hex ∈ S₂ :=
          Finset.mem_biUnion.mpr ⟨_, hs, by split_ifs; exact Finset.mem_singleton_self _⟩
        rw [← (Classical.choose_spec hex).2]; let _ := constantsOn.structure v₂
        have : ι₂.IsExpansionOn N₁ := hExp Sum.inr v₂ fun _ => rfl
        rw [LHom.realize_onSentence (M := N₁) ι₂ _]
        exact (Formula.realize_equivSentence_symm N₁ _ v₂).mp ((realize_foldr_inf v₂ _).mp hθ₀_N₁ _
          (List.mem_map.mpr ⟨_, Finset.mem_toList.mpr hψS₂, rfl⟩))
      · have hex : ∃ b' : β, eqS b' = eqS b := ⟨b, rfl⟩
        have hb' : Classical.choose hex ∈ FB :=
          Finset.mem_biUnion.mpr ⟨_, hs, by split_ifs; exact Finset.mem_singleton_self _⟩
        rw [← Classical.choose_spec hex, Sentence.Realize]; dsimp only [eqS]
        rw [Formula.realize_equal, Term.realize_constants, Term.realize_constants]
        exact hB_N₁ _ hb'⟩
    exact @Theory.Model.isSatisfiable _ (Γ₀ : L[[N₁ ⊕ N₂]].Theory) N₁ _ _ hT₀
  obtain ⟨P⟩ := hsat; let _ : L.Structure P := (L.lhomWithConstants (N₁ ⊕ N₂)).reduct P
  let _ : L[[N₁]].Structure P := ι₁.reduct P; let _ : L[[N₂]].Structure P := ι₂.reduct P
  have : P ⊨ L.elementaryDiagram N₁ := (@LHom.onTheory_model _ _ P (ι₁.reduct P) _ ι₁
    (ι₁.isExpansionOn_reduct P) _).mp (P.is_model.mono (subset_union_left.trans subset_union_left))
  have : P ⊨ L.elementaryDiagram N₂ := (@LHom.onTheory_model _ _ P (ι₂.reduct P) _ ι₂
    (ι₂.isExpansionOn_reduct P) _).mp (P.is_model.mono (subset_union_right.trans subset_union_left))
  have : (L.lhomWithConstants N₁).IsExpansionOn P := ⟨fun {_} _ _ => rfl, fun {_} _ _ => rfl⟩
  have : (L.lhomWithConstants N₂).IsExpansionOn P := ⟨fun {_} _ _ => rfl, fun {_} _ _ => rfl⟩
  let g₁ := ElementaryEmbedding.ofModelsElementaryDiagram L N₁ P
  let g₂ := ElementaryEmbedding.ofModelsElementaryDiagram L N₂ P
  refine ⟨P, inferInstance, g₁.toEmbedding, g₂.toEmbedding, ⟨h₁, ⟨inferInstance,
    (g₁.theory_model_iff T).mp inferInstance⟩, IsElementaryEmb.of_elementaryEmbedding g₁⟩, ⟨h₂,
    ⟨inferInstance, (g₁.theory_model_iff T).mp inferInstance⟩,
    IsElementaryEmb.of_elementaryEmbedding g₂⟩, funext fun b => ?_⟩
  have heq := Theory.realize_sentence_of_mem Γ (subset_union_right ⟨b, rfl⟩) (M := P)
  dsimp only [Sentence.Realize, eqS] at heq
  rw [Formula.realize_equal, Term.realize_constants, Term.realize_constants] at heq; exact heq

/-- Coincidence of orbital Galois types and complete formulas in `firstOrderElementary_toAEC`. -/
theorem firstOrderElementary_galoisTypeEquiv_iff_formula (T : L.Theory)
    {M N₁ N₂ : Type (max u v w)} [L.Structure M] [L.Structure N₁] [L.Structure N₂] {α : Type z}
    {f₁ : M ↪[L] N₁} {a₁ : α → N₁} {f₂ : M ↪[L] N₂} {a₂ : α → N₂}
    (hf₁ : (firstOrderElementary_toAEC.{u, v, w} T).IsStrongEmb f₁)
    (hf₂ : (firstOrderElementary_toAEC.{u, v, w} T).IsStrongEmb f₂) :
    GaloisTypeEquiv (firstOrderElementary_toAEC.{u, v, w} T) f₁ a₁ f₂ a₂ ↔
      ∀ φ : L.Formula (M ⊕ α), φ.Realize (Sum.elim f₁ a₁) ↔ φ.Realize (Sum.elim f₂ a₂) := by
  refine ⟨fun ⟨_, _, _, _, g₁, g₂, hg₁, hg₂, hfg, ha⟩ φ => ?_, fun hsyn => ?_⟩
  · have heq : g₁ ∘ Sum.elim f₁ a₁ = g₂ ∘ Sum.elim f₂ a₂ :=
      funext fun | Sum.inl m => DFunLike.congr_fun hfg m | Sum.inr i => congr_fun ha i
    rw [← hg₁.2.2.toElementaryEmbedding.map_formula φ _, IsElementaryEmb.coe_toElementaryEmbedding,
      heq, ← IsElementaryEmb.coe_toElementaryEmbedding hg₂.2.2,
      hg₂.2.2.toElementaryEmbedding.map_formula φ _]
  · obtain ⟨P, _, g₁, g₂, hg₁, hg₂, heq⟩ := firstOrderElementary_amalgam T hf₁.2.1 hf₂.2.1
      (Sum.elim f₁ a₁) (Sum.elim f₂ a₂) hsyn
    exact ⟨hf₁, hf₂, P, inferInstance, g₁, g₂, hg₁, hg₂,
      Embedding.ext fun m => congr_fun heq (Sum.inl m), funext fun i => congr_fun heq (Sum.inr i)⟩

/-- Coincidence of orbital Galois types with `L[[M]]`-formula realization (`Theory.typeOf`). -/
theorem firstOrderElementary_galoisTypeEquiv_iff_typeOf (T : L.Theory)
    {M N₁ N₂ : Type (max u v w)} [L.Structure M] [L.Structure N₁] [L.Structure N₂] {α : Type z}
    {f₁ : M ↪[L] N₁} {a₁ : α → N₁} {f₂ : M ↪[L] N₂} {a₂ : α → N₂}
    (hf₁ : (firstOrderElementary_toAEC.{u, v, w} T).IsStrongEmb f₁)
    (hf₂ : (firstOrderElementary_toAEC.{u, v, w} T).IsStrongEmb f₂) :
    GaloisTypeEquiv (firstOrderElementary_toAEC.{u, v, w} T) f₁ a₁ f₂ a₂ ↔ ∀ φ : L[[M]].Formula α,
      (let _ : (constantsOn M).Structure N₁ := constantsOn.structure f₁; φ.Realize a₁) ↔
      (let _ : (constantsOn M).Structure N₂ := constantsOn.structure f₂; φ.Realize a₂) := by
  rw [firstOrderElementary_galoisTypeEquiv_iff_formula T hf₁ hf₂]
  let _ := constantsOn.structure f₁; let _ := constantsOn.structure f₂
  refine ⟨fun h φ => (BoundedFormula.realize_constantsVarsEquiv (L := L) (M := N₁) (φ := φ)
      (v := a₁) (xs := default)).symm.trans ((h _).trans (BoundedFormula.realize_constantsVarsEquiv
      (L := L) (M := N₂) (φ := φ) (v := a₂) (xs := default))), fun h φ => ?_⟩
  have h1 := BoundedFormula.realize_constantsVarsEquiv (L := L) (M := N₁)
    (φ := BoundedFormula.constantsVarsEquiv.symm φ) (v := a₁) (xs := default)
  have h2 := BoundedFormula.realize_constantsVarsEquiv (L := L) (M := N₂)
    (φ := BoundedFormula.constantsVarsEquiv.symm φ) (v := a₂) (xs := default)
  rw [_root_.Equiv.apply_symm_apply] at h1 h2; exact h1.trans ((h _).trans h2.symm)

/-- Every first-order elementary AEC `(Mod(T), ≼)` satisfies the Amalgamation Property. -/
theorem firstOrderElementary_hasAP (T : L.Theory) :
    (firstOrderElementary_toAEC.{u, v, w} T).HasAP := fun f₁ f₂ hf₁ hf₂ =>
  let ⟨P, _, g₁, g₂, hg₁, hg₂, heq⟩ := firstOrderElementary_amalgam T hf₁.2.1 hf₂.2.1 f₁ f₂ fun φ =>
    (hf₁.2.2.toElementaryEmbedding.map_formula φ id).trans
      (hf₂.2.2.toElementaryEmbedding.map_formula φ id).symm
  ⟨P, inferInstance, g₁, g₂, hg₁, hg₂, Embedding.ext (congr_fun heq)⟩

/-- Every complete first-order theory induces an AEC with the Joint Embedding Property. -/
theorem firstOrderElementary_hasJEP_of_isComplete {T : L.Theory} (hT : T.IsComplete) :
    (firstOrderElementary_toAEC.{u, v, w} T).HasJEP := fun {M₁ M₂} _ _ h₁ h₂ => by
  have : Nonempty M₁ := h₁.1; have : Nonempty M₂ := h₂.1; have : M₁ ⊨ T := h₁.2
  have : M₂ ⊨ T := h₂.2; obtain ⟨P, _, g₁, g₂, hg₁, hg₂, _⟩ := firstOrderElementary_amalgam T h₁ h₂
    (Empty.elim : Empty → M₁) (Empty.elim : Empty → M₂) fun φ => by
      simp only [Unique.eq_default]
      exact (hT.realize_sentence_iff φ M₁).trans (hT.realize_sentence_iff φ M₂).symm
  exact ⟨P, inferInstance, g₁, g₂, hg₁, hg₂⟩

/-- Grossberg–VanDieren **`χ`-tameness**: Galois 1-types over `M` agree if restrictions `≤ χ` do. -/
def IsTameAEC (K : AbstractElementaryClass.{u, v, w} L) (χ : Cardinal.{w}) : Prop :=
  ∀ {M N₁ N₂ : Type w} [L.Structure M] [L.Structure N₁] [L.Structure N₂]
    (f₁ : M ↪[L] N₁) (a₁ : N₁) (f₂ : M ↪[L] N₂) (a₂ : N₂), K.IsStrongEmb f₁ → K.IsStrongEmb f₂ →
    (∀ (S : L.Substructure M), K.IsStrongEmb S.subtype → #S ≤ χ →
      GaloisTypeEquiv K (f₁.comp S.subtype) (fun _ : Unit => a₁)
        (f₂.comp S.subtype) (fun _ : Unit => a₂)) →
    GaloisTypeEquiv K f₁ (fun _ : Unit => a₁) f₂ (fun _ : Unit => a₂)

/-- Tameness is monotone in the locality cardinal `χ`. -/
theorem IsTameAEC.mono {K : AbstractElementaryClass.{u, v, w} L} {χ₁ χ₂ : Cardinal.{w}}
    (hχ : χ₁ ≤ χ₂) (h : IsTameAEC K χ₁) : IsTameAEC K χ₂ :=
  fun f₁ a₁ f₂ a₂ hf₁ hf₂ hloc => h f₁ a₁ f₂ a₂ hf₁ hf₂ fun S hS hSc => hloc S hS (hSc.trans hχ)

/-- Every first-order elementary AEC `(Mod(T), ≼)` is `LS(K)`-tame. -/
theorem firstOrderElementary_isTame (T : L.Theory) :
    IsTameAEC (firstOrderElementary_toAEC.{u, v, w} T)
      (firstOrderElementary_toAEC.{u, v, w} T).lsNumber := by classical
  let K := firstOrderElementary_toAEC.{u, v, w} T; intro M N₁ N₂ _ _ _ f₁ a₁ f₂ a₂ hf₁ hf₂ hloc
  rw [firstOrderElementary_galoisTypeEquiv_iff_formula T hf₁ hf₂]; intro φ
  let A : Set M := {m : M | Sum.inl m ∈ φ.freeVarFinset}
  have hA_fin : A.Finite := (φ.freeVarFinset.preimage Sum.inl
    (fun _ _ _ _ h => Sum.inl.inj h)).finite_toSet.subset fun _ hm => Finset.mem_preimage.mpr hm
  obtain ⟨S, hAS, hSstr, hScard⟩ := K.exists_strongSubstructure_card_le (K.inClass_dom hf₁) A
  have hgtS := (firstOrderElementary_galoisTypeEquiv_iff_formula T (K.isStrongEmb_comp hSstr hf₁)
    (K.isStrongEmb_comp hSstr hf₂)).mp (hloc S hSstr (hScard.trans (max_le
      ((lt_aleph0_iff_finite.mpr hA_fin.to_subtype).le.trans K.aleph0_le_lsNumber) le_rfl)))
  let φS : L.Formula (S ⊕ Unit) := φ.restrictFreeVar fun
    | ⟨Sum.inl m, hm⟩ => Sum.inl ⟨m, hAS hm⟩ | ⟨Sum.inr u, _⟩ => Sum.inr u
  exact (BoundedFormula.realize_restrictFreeVar (Sum.elim f₁ fun _ : Unit => a₁) fun
      | ⟨Sum.inl _, _⟩ | ⟨Sum.inr _, _⟩ => rfl).symm.trans
    ((hgtS φS).trans (BoundedFormula.realize_restrictFreeVar (Sum.elim f₂ fun _ : Unit => a₂) fun
      | ⟨Sum.inl _, _⟩ | ⟨Sum.inr _, _⟩ => rfl))
end Galois
/-! ## Section 6: Monster Model and `κ`-Galois Saturation Assembly -/
section Monster
variable {L : Language.{u, v}}
/-- `𝔐 ∈ K` is **`κ`-universal** if every `N ∈ K` of size `< κ` strongly embeds into `𝔐`. -/
def IsKappaUniversal (K : AbstractElementaryClass.{u, v, w} L) (κ : Cardinal.{w})
    (𝔐 : Type w) [L.Structure 𝔐] : Prop :=
  ∀ (N : Type w) [L.Structure N], K.InClass N → #N < κ → ∃ f : N ↪[L] 𝔐, K.IsStrongEmb f

/-- `𝔐 ∈ K` is **`κ`-model-homogeneous** for strong extensions `A ↪_K N` (`#A, #N < κ`). -/
def IsKappaModelHomogeneous (K : AbstractElementaryClass.{u, v, w} L) (κ : Cardinal.{w})
    (𝔐 : Type w) [L.Structure 𝔐] : Prop :=
  ∀ {A N : Type w} [L.Structure A] [L.Structure N] (i : A ↪[L] 𝔐) (g : A ↪[L] N),
    K.IsStrongEmb i → K.IsStrongEmb g → #A < κ → #N < κ →
      ∃ h : N ↪[L] 𝔐, K.IsStrongEmb h ∧ h.comp g = i

/-- `𝔐 ∈ K` is **`κ`-Galois-saturated** if Galois 1-types over `A ↪_K 𝔐` (`#A < κ`) are realized. -/
def IsKappaGaloisSaturated (K : AbstractElementaryClass.{u, v, w} L) (κ : Cardinal.{w})
    (𝔐 : Type w) [L.Structure 𝔐] : Prop :=
  ∀ {A N : Type w} [L.Structure A] [L.Structure N] (i : A ↪[L] 𝔐) (g : A ↪[L] N) (a : N),
    K.IsStrongEmb i → K.IsStrongEmb g → #A < κ →
      ∃ b : 𝔐, GaloisTypeEquiv K i (fun _ : Unit => b) g (fun _ : Unit => a)

/-- Under `HasAP` and `K.lsNumber < κ`, `κ`-model-homogeneity implies `κ`-Galois-saturation. -/
theorem isKappaGaloisSaturated_of_modelHomogeneous {K : AbstractElementaryClass.{u, v, w} L}
    {κ : Cardinal.{w}} {𝔐 : Type w} [L.Structure 𝔐] (hAP : K.HasAP) (hκ_ls : K.lsNumber < κ)
    (hHom : IsKappaModelHomogeneous K κ 𝔐) : IsKappaGaloisSaturated K κ 𝔐 := by
  intro A N _ _ i g a hi hg hA; have hκ : ℵ₀ < κ := lt_of_le_of_lt K.aleph0_le_lsNumber hκ_ls
  obtain ⟨S, hsub, hSstr, hSc⟩ :=
    K.exists_strongSubstructure_card_le (K.inClass_cod hg) (Set.range g ∪ {a})
  have hrg : #((Set.range g ∪ {a} : Set _)) < κ := ((mk_union_le _ _).trans
    (add_le_add mk_range_le (le_of_eq (mk_singleton a)))).trans_lt
      (add_lt_of_lt hκ.le hA (lt_trans one_lt_aleph0 hκ))
  let gS : _ ↪[L] S := ⟨⟨fun x => ⟨g x, hsub (Or.inl ⟨x, rfl⟩)⟩, fun _ _ h =>
    g.injective (congr_arg Subtype.val h)⟩, fun _ _ => Subtype.ext (g.map_fun _ _),
    fun _ _ => g.map_rel _ _⟩; have hgS : S.subtype.comp gS = g := Embedding.ext fun _ => rfl
  obtain ⟨h, hh, hc⟩ := hHom i gS hi (K.coherence hSstr (hgS.symm ▸ hg)) hA
    (lt_of_le_of_lt hSc (max_lt hrg hκ_ls))
  obtain ⟨P, _, k₁, k₂, hk₁, hk₂, hcomm⟩ := hAP h S.subtype hh hSstr
  exact ⟨h ⟨a, hsub (Or.inr rfl)⟩, hi, hg, P, inferInstance, k₁, k₂, hk₁, hk₂,
    by rw [← hc, ← hgS]; exact Embedding.ext fun x => DFunLike.congr_fun hcomm (gS x),
    funext fun _ => DFunLike.congr_fun hcomm ⟨a, hsub (Or.inr rfl)⟩⟩

private lemma small_structure_of_aec (K : AbstractElementaryClass.{u, v, w} L) (S : Type w) :
    Small.{w} (L.Structure S) := by
  have hc : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} #K.lsNumber.out :=
    (mk_out K.lsNumber).symm ▸ K.card_lang_le_lsNumber
  obtain ⟨ef⟩ := (lift_mk_le.{v, u, w} (α := Σ n, L.Functions n)).mp <| by
    simpa only [Cardinal.lift_lift] using (Cardinal.lift_le.{w}.mpr
      (show Cardinal.lift.{v} #(Σ n, L.Functions n) ≤ L.card by simp [Language.card])).trans hc
  obtain ⟨er⟩ := (lift_mk_le.{u, v, w} (α := Σ n, L.Relations n)).mp <| by
    simpa only [Cardinal.lift_lift] using (Cardinal.lift_le.{w}.mpr
      (show Cardinal.lift.{u} #(Σ n, L.Relations n) ≤ L.card by simp [Language.card])).trans hc
  have : ∀ n, Small.{w} (L.Functions n) := fun n => small_of_injective (f := fun f => ef ⟨n, f⟩)
    fun _ _ h => by simpa using ef.injective h
  have : ∀ n, Small.{w} (L.Relations n) := fun n => small_of_injective (f := fun r => er ⟨n, r⟩)
    fun _ _ h => by simpa using er.injective h
  exact small_of_injective
    (β := (∀ n, L.Functions n → (Fin n → S) → S) × (∀ n, L.Relations n → (Fin n → S) → Prop))
    (f := fun s : L.Structure S => (fun n => @s.funMap n, fun n => @s.RelMap n)) fun ⟨_, _⟩
    ⟨_, _⟩ h => by congr 1 <;> funext n <;> first
      | exact congr_fun (congr_arg Prod.fst h) n | exact congr_fun (congr_arg Prod.snd h) n

private noncomputable abbrev decS {S : Type w} (hS : Small.{w} (L.Structure S))
    (s : @Shrink.{w} (L.Structure S) hS) : L.Structure S := (@equivShrink _ hS).symm s

private lemma copyToSub {κ : Cardinal.{w}}
    (hSmall : ∀ S : Set κ.ord.ToType, Small.{w} (L.Structure S)) {N : Type w} [L.Structure N]
    (hN : #N < κ) : ∃ (S : Set κ.ord.ToType) (s : @Shrink.{w} (L.Structure S) (hSmall S)),
      let _ := decS (hSmall S) s; Nonempty (N ≃[L] S) := by
  obtain ⟨eN⟩ := (le_def N κ.ord.ToType).mp (by rw [mk_toType, card_ord]; exact hN.le)
  let S := Set.range eN; let φ : N ≃ S := _root_.Equiv.ofInjective eN eN.injective
  let sS : L.Structure S :=
    ⟨fun f x => φ (Structure.funMap f (φ.symm ∘ x)), fun r x => Structure.RelMap r (φ.symm ∘ x)⟩
  let eL : @Language.Equiv L N S ‹_› sS := ⟨φ, fun f x =>
    congrArg (fun g => φ (Structure.funMap f g)) (funext fun _ => (φ.symm_apply_apply _).symm),
    fun r x => by change Structure.RelMap r (φ.symm ∘ φ ∘ x) ↔ _
                  rw [show φ.symm ∘ φ ∘ x = x from funext fun _ => φ.symm_apply_apply _]⟩
  exact ⟨S, @equivShrink _ (hSmall S) sS, by rw [decS, _root_.Equiv.symm_apply_apply]; exact ⟨eL⟩⟩

private abbrev ModelBundle (L : Language.{u, v}) := Σ M : Type w, L.Structure M

private abbrev EmbM (A B : ModelBundle.{u, v, w} L) := let _ := A.2; let _ := B.2; A.1 ↪[L] B.1

private abbrev embComp {A B C : ModelBundle.{u, v, w} L} (g : EmbM B C) (f : EmbM A B) :
    EmbM A C := let _ := A.2; let _ := B.2; let _ := C.2; g.comp f

private abbrev embRefl (A : ModelBundle.{u, v, w} L) := let _ := A.2; Embedding.refl L A.1

private abbrev IsStrongB (K : AbstractElementaryClass.{u, v, w} L)
    {A B : ModelBundle.{u, v, w} L} (f : EmbM A B) := let _ := A.2; let _ := B.2; K.IsStrongEmb f

private structure EmbBundle (L : Language.{u, v}) : Type (max u v (w + 1)) where
  dom : ModelBundle.{u, v, w} L
  cod : ModelBundle.{u, v, w} L
  hom : EmbM dom cod

private def EmbBundle.toEmb {A B : ModelBundle.{u, v, w} L} (e : EmbBundle.{u, v, w} L)
    (hd : e.dom = A) (hc : e.cod = B) : EmbM A B := by subst hd; subst hc; exact e.hom

private inductive EmbBundle.IsComp :
    EmbBundle.{u, v, w} L → EmbBundle.{u, v, w} L → EmbBundle.{u, v, w} L → Prop
  | mk {A B C : ModelBundle.{u, v, w} L} (f : EmbM A B) (g : EmbM B C) :
      IsComp ⟨A, B, f⟩ ⟨B, C, g⟩ ⟨A, C, embComp g f⟩

private lemma EmbBundle.toEmb_comp {A B C : ModelBundle.{u, v, w} L}
    {e₁ e₂ e₃ : EmbBundle.{u, v, w} L} (h : IsComp e₁ e₂ e₃) (h1d : e₁.dom = A) (h1c : e₁.cod = B)
    (h2d : e₂.dom = B) (h2c : e₂.cod = C) (h3d : e₃.dom = A) (h3c : e₃.cod = C) :
    embComp (e₂.toEmb h2d h2c) (e₁.toEmb h1d h1c) = e₃.toEmb h3d h3c := by
  cases h; subst h1d; subst h1c; subst h2c; rfl

private lemma EmbBundle.isStrong_toEmb {K : AbstractElementaryClass.{u, v, w} L}
    {A B : ModelBundle.{u, v, w} L} {e : EmbBundle.{u, v, w} L} (hd : e.dom = A) (hc : e.cod = B)
    (h : IsStrongB K e.hom) : IsStrongB K (e.toEmb hd hc) := by subst hd; subst hc; exact h

private lemma EmbBundle.mk_toEmb {A B : ModelBundle.{u, v, w} L} (e : EmbBundle.{u, v, w} L)
    (hd : e.dom = A) (hc : e.cod = B) : EmbBundle.mk A B (e.toEmb hd hc) = e := by
  cases e; simp only at hd hc; subst hd; subst hc; rfl

private structure PartialStepChain (K : AbstractElementaryClass.{u, v, w} L) (J : Type w)
    [LinearOrder J] (jMin : J) (M₀ : ModelBundle.{u, v, w} L)
    (Step : J → EmbBundle.{u, v, w} L → EmbBundle.{u, v, w} L → Prop) where
  dom : Set J
  isLower : IsLowerSet dom
  obj : J → ModelBundle.{u, v, w} L
  mor : J → J → EmbBundle.{u, v, w} L
  at_min : jMin ∈ dom → obj jMin = M₀
  refl_eq : ∀ {i}, i ∈ dom → mor i i = ⟨obj i, obj i, embRefl (obj i)⟩
  mor_ok : ∀ {i j}, i ∈ dom → j ∈ dom → i ≤ j →
    (mor i j).dom = obj i ∧ (mor i j).cod = obj j ∧ IsStrongB K (mor i j).hom
  comp_ok : ∀ {i j k}, i ∈ dom → j ∈ dom → k ∈ dom → i ≤ j → j ≤ k →
    EmbBundle.IsComp (mor i j) (mor j k) (mor i k)
  step_succ : ∀ {i j}, i ∈ dom → j ∈ dom → (∀ k, k < j ↔ k ≤ i) → Step j (mor i j) (mor jMin i)

private lemma exists_step_chain (K : AbstractElementaryClass.{u, v, w} L) (J : Type w)
    [LinearOrder J] [IsWellOrder J (· < ·)] (jMin : J) (hmin : ∀ j : J, jMin ≤ j)
    (M₀ : ModelBundle.{u, v, w} L) (hM₀ : let _ := M₀.2; K.InClass M₀.1)
    (Step : J → EmbBundle.{u, v, w} L → EmbBundle.{u, v, w} L → Prop)
    (hstep : ∀ (j : J) (P : ModelBundle.{u, v, w} L) (b : EmbM M₀ P), IsStrongB K b →
      ∃ (Q : ModelBundle.{u, v, w} L) (s : EmbM P Q), IsStrongB K s ∧ Step j ⟨P, Q, s⟩ ⟨M₀, P, b⟩) :
    ∃ (G : J → Type w) (inst : ∀ j, L.Structure (G j))
      (f : ∀ i j, i ≤ j → EmbM ⟨G i, inst i⟩ ⟨G j, inst j⟩)
      (_ : DirectedSystem G fun i j h => f i j h) (_hbot : ⟨G jMin, inst jMin⟩ = M₀),
      (∀ i j h, IsStrongB K (f i j h)) ∧ ∀ {i j} (hsucc : ∀ k, k < j ↔ k ≤ i),
        Step j ⟨⟨G i, inst i⟩, ⟨G j, inst j⟩, f i j (le_of_lt ((hsucc i).mpr le_rfl))⟩
               ⟨⟨G jMin, inst jMin⟩, ⟨G i, inst i⟩, f jMin i (hmin i)⟩ := by classical
  let PC := PartialStepChain K J jMin M₀ Step; let _ : Preorder PC := {
    le := fun P Q => P.dom ⊆ Q.dom ∧ (∀ i ∈ P.dom, P.obj i = Q.obj i) ∧
      ∀ i ∈ P.dom, ∀ j ∈ P.dom, P.mor i j = Q.mor i j,
    le_refl := fun _ => ⟨Subset.rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩,
    le_trans := fun _ _ _ h1 h2 => ⟨h1.1.trans h2.1, fun i hi => (h1.2.1 i hi).trans
      (h2.2.1 i (h1.1 hi)), fun i hi j hj => (h1.2.2 i hi j hj).trans
        (h2.2.2 i (h1.1 hi) j (h1.1 hj))⟩ }
  obtain ⟨P, hPmax⟩ := zorn_le (α := PC) fun C hC => by
    let Udom := ⋃ P ∈ C, P.dom
    let Uobj j := if h : ∃ P ∈ C, j ∈ P.dom then (Classical.choose h).obj j else M₀
    let Umor i j := if h : ∃ P ∈ C, i ∈ P.dom ∧ j ∈ P.dom then
      (Classical.choose h).mor i j else ⟨M₀, M₀, embRefl M₀⟩
    have hobj (P : PC) (hPC : P ∈ C) i (hi : i ∈ P.dom) : Uobj i = P.obj i :=
      have hex : ∃ Q ∈ C, i ∈ Q.dom := ⟨P, hPC, hi⟩
      (dite_eq_left hex).trans ((hC.total (Classical.choose_spec hex).1 hPC).elim
        (fun l => l.2.1 i (Classical.choose_spec hex).2) fun l => (l.2.1 i hi).symm)
    have hmor (P : PC) (hPC : P ∈ C) i (hi : i ∈ P.dom) j (hj : j ∈ P.dom) :
        Umor i j = P.mor i j :=
      have hex : ∃ Q ∈ C, i ∈ Q.dom ∧ j ∈ Q.dom := ⟨P, hPC, hi, hj⟩
      let ⟨hQC, hiQ, hjQ⟩ := Classical.choose_spec hex
      (dite_eq_left hex).trans ((hC.total hQC hPC).elim
        (fun l => l.2.2 i hiQ j hjQ) fun l => (l.2.2 i hi j hj).symm)
    have hex2 {i j} (hi : i ∈ Udom) (hj : j ∈ Udom) : ∃ P ∈ C, i ∈ P.dom ∧ j ∈ P.dom :=
      let ⟨P, hPC, hiP⟩ := mem_iUnion₂.mp hi; let ⟨Q, hQC, hjQ⟩ := mem_iUnion₂.mp hj
      (hC.total hPC hQC).elim (fun l => ⟨Q, hQC, l.1 hiP, hjQ⟩) fun l => ⟨P, hPC, hiP, l.1 hjQ⟩
    refine ⟨{
      dom := Udom, obj := Uobj, mor := Umor,
      isLower := fun _ _ hji hi =>
        let ⟨P, hPC, hiP⟩ := mem_iUnion₂.mp hi; mem_iUnion₂.mpr ⟨P, hPC, P.isLower hji hiP⟩,
      at_min := fun hm =>
        let ⟨P, hPC, hmP⟩ := mem_iUnion₂.mp hm; (hobj P hPC _ hmP).trans (P.at_min hmP),
      refl_eq := fun hi => let ⟨P, hPC, hiP⟩ := mem_iUnion₂.mp hi; by
        rw [hmor P hPC _ hiP _ hiP, hobj P hPC _ hiP]; exact P.refl_eq hiP,
      mor_ok := fun hi hj hij => let ⟨Q, hQC, hiQ, hjQ⟩ := hex2 hi hj; by
        rw [hmor Q hQC _ hiQ _ hjQ, hobj Q hQC _ hiQ, hobj Q hQC _ hjQ]; exact Q.mor_ok hiQ hjQ hij,
      comp_ok := fun hi hj hk hij hjk => by
        obtain ⟨Q, hQC, hiQ, hjQ⟩ := hex2 hi hj; obtain ⟨R, hRC, hkR⟩ := mem_iUnion₂.mp hk
        obtain ⟨S, hSC, hiS, hjS, hkS⟩ : ∃ S ∈ C, _ ∈ S.dom ∧ _ ∈ S.dom ∧ _ ∈ S.dom :=
          (hC.total hQC hRC).elim (fun l => ⟨R, hRC, l.1 hiQ, l.1 hjQ, hkR⟩)
            fun l => ⟨Q, hQC, hiQ, hjQ, l.1 hkR⟩
        rw [hmor S hSC _ hiS _ hjS, hmor S hSC _ hjS _ hkS, hmor S hSC _ hiS _ hkS]
        exact S.comp_ok hiS hjS hkS hij hjk,
      step_succ := fun {i j} hi hj hsucc => let ⟨P, hPC, hiP, hjP⟩ := hex2 hi hj; by
        rw [hmor P hPC _ hiP _ hjP, hmor P hPC _ (P.isLower (hmin i) hiP) _ hiP]
        exact P.step_succ hiP hjP hsucc },
      fun P hPC => ⟨fun _ hi => mem_iUnion₂.mpr ⟨P, hPC, hi⟩,
        fun i hi => (hobj P hPC i hi).symm, fun i hi j hj => (hmor P hPC i hi j hj).symm⟩⟩
  have hPuniv : P.dom = Set.univ := by
    by_contra hne
    have hcomp_ne : (P.domᶜ).Nonempty := nonempty_iff_ne_empty.mpr (mt compl_empty_iff.mp hne)
    let j₀ : J := WellFounded.min wellFounded_lt P.domᶜ hcomp_ne
    have hj₀_not : j₀ ∉ P.dom := WellFounded.min_mem wellFounded_lt P.domᶜ hcomp_ne
    have hdom k : k ∈ P.dom ↔ k < j₀ := ⟨fun hk => lt_of_not_ge fun h => hj₀_not (P.isLower h hk),
      fun hlt => by_contra fun hk => WellFounded.not_lt_min wellFounded_lt P.domᶜ hk hlt⟩
    by_cases hjmin : j₀ = jMin
    · have hemp : P.dom = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun k hk => not_lt_of_ge (hmin k) (hjmin ▸ (hdom k).mp hk)
      let Q : PC := {
        dom := {j₀}, obj := fun _ => M₀, mor := fun _ _ => ⟨M₀, M₀, embRefl M₀⟩,
        at_min := fun _ => rfl, refl_eq := fun _ => rfl, comp_ok := fun _ _ _ _ _ => .mk _ _,
        isLower := fun _ j hji hi => by subst hi; exact le_antisymm hji (hjmin ▸ hmin j),
        mor_ok := fun _ _ _ => ⟨rfl, rfl, let _ := M₀.2; K.isStrongEmb_refl hM₀⟩,
        step_succ := fun hi hj hsucc => by
          subst hi; subst hj; exact absurd ((hsucc j₀).mpr le_rfl) (lt_irrefl _) }
      exact hj₀_not ((hPmax (b := Q) ⟨by simp [hemp], fun _ h => (hemp ▸ h).elim,
        fun _ h => (hemp ▸ h).elim⟩).1 rfl)
    · have hmP : jMin ∈ P.dom := (hdom jMin).mpr (lt_of_le_of_ne (hmin j₀) (Ne.symm hjmin))
      let morE {k l} hk hl h := (P.mor k l).toEmb (P.mor_ok hk hl h).1 (P.mor_ok hk hl h).2.1
      have toEmb_rfl {A : ModelBundle.{u, v, w} L} {e : EmbBundle.{u, v, w} L}
          (he : e = ⟨A, A, embRefl A⟩) (hd : e.dom = A) (hc : e.cod = A) :
          e.toEmb hd hc = embRefl A := by subst he; rfl
      have hex_ext : ∃ (Qobj : ModelBundle.{u, v, w} L) (cone : ∀ k ∈ P.dom, EmbM (P.obj k) Qobj),
          (let _ := Qobj.2; K.InClass Qobj.1) ∧ (∀ k hk, IsStrongB K (cone k hk)) ∧
          (∀ {k l} hk hl (_ : k ≤ l),
            EmbBundle.IsComp (P.mor k l) ⟨P.obj l, Qobj, cone l hl⟩ ⟨P.obj k, Qobj, cone k hk⟩) ∧
          (∀ i (hi : i ∈ P.dom), (∀ k, k < j₀ ↔ k ≤ i) →
            Step j₀ ⟨P.obj i, Qobj, cone i hi⟩ (P.mor jMin i)) := by
        by_cases hmax : ∃ i₀ ∈ P.dom, ∀ k ∈ P.dom, k ≤ i₀
        · obtain ⟨i₀, hi₀, hle⟩ := hmax
          obtain ⟨Qobj, s, hs_str, hQstep⟩ := hstep j₀ (P.obj i₀)
            ((P.mor jMin i₀).toEmb ((P.mor_ok hmP hi₀ (hmin i₀)).1.trans (P.at_min hmP))
              (P.mor_ok hmP hi₀ (hmin i₀)).2.1)
            (EmbBundle.isStrong_toEmb _ _ (P.mor_ok hmP hi₀ (hmin i₀)).2.2)
          refine ⟨Qobj, fun k hk => embComp s (morE hk hi₀ (hle k hk)),
            let _ := (P.obj i₀).2; let _ := Qobj.2; K.inClass_cod hs_str,
            fun k hk => let _ := (P.obj k).2; let _ := (P.obj i₀).2; let _ := Qobj.2
              K.isStrongEmb_comp (EmbBundle.isStrong_toEmb _ _ (P.mor_ok hk hi₀ (hle k hk)).2.2)
                hs_str, fun {k l} hk hl hkl => by
              have hcomp : embComp (embComp s (morE hl hi₀ (hle l hl))) (morE hk hl hkl) =
                  embComp s (morE hk hi₀ (hle k hk)) := by
                dsimp only [morE]; change embComp s (embComp _ _) = _
                rw [← EmbBundle.toEmb_comp (P.comp_ok hk hl hi₀ hkl (hle l hl)) _ _ _ _ _ _]
              dsimp only; rw [← EmbBundle.mk_toEmb (P.mor k l) _ _, ← hcomp]; exact .mk _ _,
            fun i hi hsucc => by
              obtain rfl : i = i₀ := le_antisymm (hle i hi) ((hsucc i₀).mp ((hdom i₀).mp hi₀))
              dsimp only; rw [show embComp s (morE hi hi₀ (hle i hi)) = s from by
                dsimp only [morE]; rw [toEmb_rfl (P.refl_eq hi)]; rfl,
                ← EmbBundle.mk_toEmb (P.mor jMin i) _ _]; exact hQstep⟩
        · have : Nonempty P.dom := ⟨⟨jMin, hmP⟩⟩
          let Gp (x : P.dom) := (P.obj x.1).1
          let _ (x : P.dom) : L.Structure (Gp x) := (P.obj x.1).2
          let fp (x y : P.dom) (h : x ≤ y) : Gp x ↪[L] Gp y := morE x.2 y.2 h
          have : DirectedSystem Gp fun x y h => fp x y h :=
            ⟨fun x a => DFunLike.congr_fun (toEmb_rfl (P.refl_eq x.2) _ _) a,
             fun i j k hkj hji a => DFunLike.congr_fun
               (EmbBundle.toEmb_comp (P.comp_ok k.2 j.2 i.2 hkj hji) _ _ _ _ _ _) a⟩
          have hof := K.isStrongEmb_chainLimit_of fp fun x y h =>
            EmbBundle.isStrong_toEmb _ _ (P.mor_ok x.2 y.2 h).2.2
          refine ⟨⟨Language.DirectLimit Gp fp, inferInstance⟩,
            fun k hk => Language.DirectLimit.of L P.dom Gp fp ⟨k, hk⟩,
            K.inClass_cod (hof ⟨jMin, hmP⟩), fun k hk => hof ⟨k, hk⟩, fun {k l} hk hl hkl => by
              have hof_eq : embComp (A := P.obj k) (B := P.obj l)
                  (C := ⟨Language.DirectLimit Gp fp, inferInstance⟩)
                  (Language.DirectLimit.of L P.dom Gp fp ⟨l, hl⟩) (fp ⟨k, hk⟩ ⟨l, hl⟩ hkl) =
                  Language.DirectLimit.of L P.dom Gp fp ⟨k, hk⟩ := let _ := (P.obj k).2
                Embedding.ext fun _ => Language.DirectLimit.of_f (G := Gp) (f := fp) (hij := hkl)
              dsimp only; rw [← EmbBundle.mk_toEmb (P.mor k l) _ _, ← hof_eq]; exact .mk _ _,
            fun i hi hsucc => absurd ⟨i, hi, fun k hk => (hsucc k).mp ((hdom k).mp hk)⟩ hmax⟩
      obtain ⟨Qobj, cone, hQ_in, hcone_str, hcone_comp, hcone_succ⟩ := hex_ext
      have hne_j {a} (ha : a ∈ P.dom) := ne_of_lt ((hdom a).mp ha)
      have hnle_j {a} (ha : a ∈ P.dom) : ¬ j₀ ≤ a := fun h => not_lt_of_ge h ((hdom _).mp ha)
      let QobjF i : ModelBundle.{u, v, w} L := if i = j₀ then Qobj else P.obj i
      let QmorF i j : EmbBundle.{u, v, w} L := if j = j₀ then
        if hi : i ∈ P.dom then ⟨P.obj i, Qobj, cone i hi⟩ else ⟨Qobj, Qobj, embRefl Qobj⟩
        else P.mor i j
      have hQo0 : QobjF j₀ = Qobj := by simp [QobjF]
      have hQo1 {i} (h : i ≠ j₀) : QobjF i = P.obj i := ite_eq_right h
      have hQm00 : QmorF j₀ j₀ = ⟨Qobj, Qobj, embRefl Qobj⟩ := by simp [QmorF, hj₀_not]
      have hQmP0 {i} (hi : i ∈ P.dom) : QmorF i j₀ = ⟨_, _, cone i hi⟩ := by simp [QmorF, hi]
      have hQmPP {i j} (hj : j ≠ j₀) : QmorF i j = P.mor i j := ite_eq_right hj; let Q : PC := {
        dom := insert j₀ P.dom, obj := QobjF, mor := QmorF,
        isLower := fun _ j hji hi => hi.elim
          (fun h => (eq_or_lt_of_le (h ▸ hji)).elim Or.inl fun l => Or.inr ((hdom j).mpr l))
          fun hiP => Or.inr (P.isLower hji hiP),
        at_min := fun _ => by rw [hQo1 (Ne.symm hjmin), P.at_min hmP],
        refl_eq := fun hi => hi.elim (fun h => by subst h; rw [hQm00, hQo0])
          fun hiP => by rw [hQmPP (hne_j hiP), hQo1 (hne_j hiP), P.refl_eq hiP],
        mor_ok := fun hi hj hij => by
          rcases hi with rfl | hiP <;> rcases hj with rfl | hjP
          · rw [hQm00, hQo0]; exact ⟨rfl, rfl, let _ := Qobj.2; K.isStrongEmb_refl hQ_in⟩
          · exact absurd hij (hnle_j hjP)
          · rw [hQmP0 hiP, hQo1 (hne_j hiP), hQo0]; exact ⟨rfl, rfl, hcone_str _ hiP⟩
          · rw [hQmPP (hne_j hjP), hQo1 (hne_j hiP), hQo1 (hne_j hjP)]; exact P.mor_ok hiP hjP hij,
        comp_ok := fun hi hj hk hij hjk => by
          rcases hi with rfl | hiP <;> rcases hj with rfl | hjP <;> rcases hk with rfl | hkP <;>
            first | exact absurd hij (hnle_j ‹_›) | exact absurd hjk (hnle_j ‹_›) |
              (rw [hQm00]; exact .mk _ _) | (rw [hQmP0 hiP, hQm00]; exact .mk _ _) |
              (rw [hQmPP (hne_j hjP), hQmP0 hjP, hQmP0 hiP]; exact hcone_comp hiP hjP hij) |
              (simp only [hQmPP (hne_j hjP), hQmPP (hne_j hkP)]
               exact P.comp_ok hiP hjP hkP hij hjk),
        step_succ := fun {i j} hi hj hsucc => by
          have hij : i < j := (hsucc i).mpr le_rfl
          rcases hi with rfl | hiP <;> rcases hj with rfl | hjP <;>
            first | exact absurd hij (lt_irrefl _) | exact absurd hij.le (hnle_j ‹_›) |
              (rw [hQmP0 hiP, hQmPP (hne_j hiP)]; exact hcone_succ i hiP hsucc) |
              (rw [hQmPP (hne_j hjP), hQmPP (hne_j hiP)]; exact P.step_succ hiP hjP hsucc) }
      exact hj₀_not ((hPmax (b := Q) ⟨subset_insert _ _, fun _ hi => (hQo1 (hne_j hi)).symm,
        fun _ _ _ hj => (hQmPP (hne_j hj)).symm⟩).1 (mem_insert j₀ P.dom))
  have hm j : j ∈ P.dom := hPuniv ▸ Set.mem_univ j
  let G j := (P.obj j).1; let inst (j : J) : L.Structure (G j) := (P.obj j).2
  let f i j (h : i ≤ j) : EmbM ⟨G i, inst i⟩ ⟨G j, inst j⟩ :=
    (P.mor i j).toEmb (P.mor_ok (hm i) (hm j) h).1 (P.mor_ok (hm i) (hm j) h).2.1
  have hRefl : ∀ {A : ModelBundle.{u, v, w} L} {e : EmbBundle.{u, v, w} L} hd hc,
      e = ⟨A, A, embRefl A⟩ → e.toEmb hd hc = embRefl A := by rintro _ _ _ _ rfl; rfl
  exact ⟨G, inst, f, ⟨fun i a => DFunLike.congr_fun
      (hRefl (P.mor_ok (hm i) (hm i) le_rfl).1 _ (P.refl_eq (hm i))) a,
    fun i j k hkj hji a => DFunLike.congr_fun
      (EmbBundle.toEmb_comp (P.comp_ok (hm k) (hm j) (hm i) hkj hji) _ _ _ _ _ _) a⟩,
    P.at_min (hm jMin), fun i j h => EmbBundle.isStrong_toEmb _ _ (P.mor_ok (hm i) (hm j) h).2.2,
    fun {i j} hsucc => by dsimp only [f]; rw [EmbBundle.mk_toEmb, EmbBundle.mk_toEmb]
                          exact P.step_succ (hm i) (hm j) hsucc⟩

private lemma ord_index_setup (Task : Type w) : ∃ (J : Type w) (_ : LinearOrder J)
    (_ : IsWellOrder J (· < ·)) (jMin : J) (_ : ∀ j : J, jMin ≤ j) (pred idx : Task → J),
    Function.Injective idx ∧ ∀ t : Task, ∀ k : J, k < idx t ↔ k ≤ pred t := by
  let J := (Order.succ (#Task).ord).ToType
  have eOrd : (#Task).ord.ToType ≃ Task := (Cardinal.eq.mp (by rw [mk_toType, card_ord])).some
  let jMin : J := ToType.mk ⟨0, lt_of_le_of_lt zero_le (Order.lt_succ (#Task).ord)⟩
  let pred (t : Task) : J := ToType.mk
    ⟨(eOrd.symm t).toOrd.1, mem_Iio.mpr ((eOrd.symm t).toOrd.2.trans (Order.lt_succ _))⟩
  let idx (t : Task) : J := ToType.mk
    ⟨Order.succ (eOrd.symm t).toOrd.1, mem_Iio.mpr (Order.succ_lt_succ (eOrd.symm t).toOrd.2)⟩
  exact ⟨J, inferInstance, inferInstance, jMin, fun j => ToType.mk.symm.le_iff_le.mp
    (by simp only [jMin, OrderIso.symm_apply_apply]; exact Subtype.mk_le_mk.mpr zero_le),
    pred, idx, fun _ _ h => eOrd.symm.injective (ToType.mk.symm.injective (Subtype.ext
      (Order.succ_eq_succ_iff.mp (by simpa only [idx, ToType.toOrd,
        OrderIso.symm_apply_apply] using congr_arg (fun x : J => x.toOrd.1) h)))),
    fun t k => by rw [← ToType.mk.symm.lt_iff_lt, ← ToType.mk.symm.le_iff_le]
                  simp only [idx, pred, OrderIso.symm_apply_apply]
                  exact @Order.lt_succ_iff Ordinal.{w} _ _ _ _ _⟩

private structure UnivTask (K : AbstractElementaryClass.{u, v, w} L) (κ : Cardinal.{w})
    (hS : ∀ S : Set κ.ord.ToType, Small.{w} (L.Structure S)) : Type w where
  S : Set κ.ord.ToType
  s : @Shrink.{w} (L.Structure S) (hS S)
  inK : let _ := decS (hS S) s; K.InClass S

private structure AmalgTask (K : AbstractElementaryClass.{u, v, w} L) (κ : Cardinal.{w})
    (hS : ∀ S : Set κ.ord.ToType, Small.{w} (L.Structure S)) (M : Type w) [L.Structure M] :
    Type w where
  SA : Set κ.ord.ToType
  SN : Set κ.ord.ToType
  sA : @Shrink.{w} (L.Structure SA) (hS SA)
  sN : @Shrink.{w} (L.Structure SN) (hS SN)
  iS : let _ := decS (hS SA) sA; SA ↪[L] M
  gS : let _ := decS (hS SA) sA; let _ := decS (hS SN) sN; SA ↪[L] SN
  hiS : let _ := decS (hS SA) sA; K.IsStrongEmb iS
  hgS : let _ := decS (hS SA) sA; let _ := decS (hS SN) sN; K.IsStrongEmb gS

private lemma exists_oneStep_amalgam_model (K : AbstractElementaryClass.{u, v, w} L)
    (hJEP : K.HasJEP) (hAP : K.HasAP) (κ : Cardinal.{w}) (M : Type w) [instM : L.Structure M]
    (hM : K.InClass M) : ∃ (M' : Type w) (_ : L.Structure M') (f : M ↪[L] M'),
      K.IsStrongEmb f ∧ IsKappaUniversal K κ M' ∧ ∀ {A N : Type w} [L.Structure A]
        [L.Structure N] (i : A ↪[L] M) (g : A ↪[L] N), K.IsStrongEmb i → K.IsStrongEmb g →
        #A < κ → #N < κ → ∃ h : N ↪[L] M', K.IsStrongEmb h ∧ h.comp g = f.comp i := by classical
  let hS : ∀ S : Set κ.ord.ToType, Small.{w} (L.Structure S) := fun S => small_structure_of_aec K S
  let UT := UnivTask K κ hS; let AT := AmalgTask K κ hS M
  obtain ⟨J, _, _, jMin, hmin, pred, idx, hidx_inj, hsucc_idx⟩ := ord_index_setup (UT ⊕ AT)
  let Step : J → EmbBundle.{u, v, w} L → EmbBundle.{u, v, w} L → Prop := fun j e eb =>
    (∀ t : UT, idx (Sum.inl t) = j → let _ := decS (hS t.S) t.s; let _ := e.cod.2
      ∃ g : t.S ↪[L] e.cod.1, K.IsStrongEmb g) ∧
    (∀ t : AT, idx (Sum.inr t) = j → ∀ (hb : eb.dom = ⟨M, instM⟩) (hbc : eb.cod = e.dom),
      let _ := decS (hS t.SA) t.sA; let _ := decS (hS t.SN) t.sN; let _ := e.dom.2; let _ := e.cod.2
      ∃ h : t.SN ↪[L] e.cod.1, K.IsStrongEmb h ∧
        h.comp t.gS = (e.hom.comp (eb.toEmb hb hbc)).comp t.iS)
  obtain ⟨G, instG, f, _, hbot, hf, hstep_succ⟩ :=
    exists_step_chain K J jMin hmin ⟨M, instM⟩ hM Step fun j P b hb => by
      by_cases h : ∃ t : UT ⊕ AT, idx t = j
      · have hU {x : UT ⊕ AT} (hx : idx x = j) := hidx_inj (hx.trans (Classical.choose_spec h).symm)
        rcases hch : Classical.choose h with t | t
        · let _ := decS (hS t.S) t.s; let _ := P.2
          obtain ⟨Q, instQ, g₁, g₂, hg₁, hg₂⟩ := hJEP (K.inClass_cod hb) t.inK
          exact ⟨⟨Q, instQ⟩, g₁, hg₁, (fun _ h' => by
            cases Sum.inl.inj (hch ▸ hU h'); exact ⟨g₂, hg₂⟩), (fun _ h' => by cases (hch ▸ hU h'))⟩
        · let _ := decS (hS t.SA) t.sA; let _ := decS (hS t.SN) t.sN; let _ := P.2
          obtain ⟨Q, instQ, k₁, k₂, hk₁, hk₂, hcomm⟩ :=
            hAP (b.comp t.iS) t.gS (K.isStrongEmb_comp t.hiS hb) t.hgS
          exact ⟨⟨Q, instQ⟩, k₁, hk₁, (fun _ h' => by cases (hch ▸ hU h')),
            (fun _ h' _ _ => by cases Sum.inr.inj (hch ▸ hU h'); exact ⟨k₂, hk₂, hcomm.symm⟩)⟩
      · exact ⟨P, embRefl P, let _ := P.2; K.isStrongEmb_refl (K.inClass_cod hb),
          fun t ht => (h ⟨Sum.inl t, ht⟩).elim, fun t ht => (h ⟨Sum.inr t, ht⟩).elim⟩
  have : Nonempty J := ⟨jMin⟩; let M' : Type w := Language.DirectLimit G f
  have hof := K.isStrongEmb_chainLimit_of f hf; let of := Language.DirectLimit.of L J G f
  let embM : EmbM ⟨M, instM⟩ ⟨M', inferInstance⟩ :=
    (EmbBundle.mk ⟨G jMin, instG jMin⟩ ⟨M', inferInstance⟩ (of jMin)).toEmb hbot rfl
  have hembM : K.IsStrongEmb (sM := instM) embM :=
    EmbBundle.isStrong_toEmb (A := ⟨M, instM⟩) (B := ⟨M', inferInstance⟩) hbot rfl (hof jMin)
  refine ⟨M', inferInstance, embM, hembM,
    fun N _ hN hNcard => ?_, fun {A N} _ _ i g hi hg hA hN => ?_⟩
  · obtain ⟨S, s, ⟨eL⟩⟩ := copyToSub hS hNcard; let _ := decS (hS S) s
    let t : UT := ⟨S, s, K.inClass_of_equiv eL hN⟩
    obtain ⟨g', hg'⟩ := (hstep_succ (hsucc_idx (Sum.inl t))).1 t rfl
    exact ⟨((of _).comp g').comp eL.toEmbedding,
      K.isStrongEmb_comp (K.isStrongEmb_of_equiv eL hN) (K.isStrongEmb_comp hg' (hof _))⟩
  · obtain ⟨SA, sA, ⟨eLA⟩⟩ := copyToSub hS hA; obtain ⟨SN, sN, ⟨eLN⟩⟩ := copyToSub hS hN
    let _ := decS (hS SA) sA; let _ := decS (hS SN) sN
    let t : AT := ⟨SA, SN, sA, sN, i.comp eLA.symm.toEmbedding,
      (eLN.toEmbedding.comp g).comp eLA.symm.toEmbedding, K.isStrongEmb_comp_equiv hi eLA.symm,
      K.isStrongEmb_comp_equiv (K.isStrongEmb_equiv_comp hg eLN) eLA.symm⟩
    obtain ⟨hS', hhS, hcommS⟩ := (hstep_succ (hsucc_idx (Sum.inr t))).2 t rfl hbot rfl
    refine ⟨((of _).comp hS').comp eLN.toEmbedding, K.isStrongEmb_comp
      (K.isStrongEmb_of_equiv eLN (K.inClass_cod hg)) (K.isStrongEmb_comp hhS (hof _)),
      Embedding.ext fun a => ?_⟩
    have h1 := DFunLike.congr_fun hcommS (eLA a)
    simp only [t, Embedding.comp_apply, Language.Equiv.coe_toEmbedding,
      Language.Equiv.symm_apply_apply] at h1
    change of (idx (Sum.inr t)) (hS' (eLN (g a))) = embM (i a); rw [h1]
    let p := pred (Sum.inr t); let q := idx (Sum.inr t)
    have hpq : p ≤ q := le_of_lt ((hsucc_idx (Sum.inr t) _).mpr le_rfl)
    have stepFun : ∀ (A : ModelBundle L) (h : A = ⟨M, instM⟩) (e₁ : EmbM A ⟨G p, instG p⟩)
        (e₂ : EmbM A ⟨M', inferInstance⟩), (∀ x, of q (f p q hpq (e₁ x)) = e₂ x) →
        of q (f p q hpq ((EmbBundle.mk A ⟨G p, instG p⟩ e₁).toEmb h rfl (i a))) =
        (EmbBundle.mk A ⟨M', inferInstance⟩ e₂).toEmb h rfl (i a) := fun _ h _ _ H => by
      subst h; exact H _
    exact stepFun ⟨G jMin, instG jMin⟩ hbot (f jMin p (hmin _)) (of jMin) fun x => by
      dsimp only [of]; rw [Language.DirectLimit.of_f (f := f), Language.DirectLimit.of_f (f := f)]

/-- **Monster / `κ`-Galois-Saturated Model Assembly Theorem**: for any Abstract Elementary Class
`K` with JEP, AP, and a nonempty class, and any regular cardinal `κ > LS(K)`, there exists a
model `𝔐 ∈ K` that is simultaneously `κ`-universal, `κ`-model-homogeneous, and
`κ`-Galois-saturated. -/
theorem aec_monsterGaloisSaturation_of_jep_ap (K : AbstractElementaryClass.{u, v, w} L)
    (hJEP : K.HasJEP) (hAP : K.HasAP) (hNE : K.HasNonemptyClass)
    {κ : Cardinal.{w}} (hκ_reg : κ.IsRegular) (hκ_ls : K.lsNumber < κ) :
    ∃ (𝔐 : Type w) (_ : L.Structure 𝔐), K.InClass 𝔐 ∧ IsKappaUniversal K κ 𝔐 ∧
      IsKappaModelHomogeneous K κ 𝔐 ∧ IsKappaGaloisSaturated K κ 𝔐 := by classical
  obtain ⟨M₀, inst₀, hM₀⟩ := hNE; let J := κ.ord.ToType
  let jMin : J := ToType.mk ⟨0, ord_pos.mpr (lt_of_le_of_lt zero_le hκ_ls)⟩
  have hmin j : jMin ≤ j := ToType.mk.symm.le_iff_le.mp
    (by simp only [jMin, OrderIso.symm_apply_apply]; exact Subtype.mk_le_mk.mpr zero_le)
  have : Nonempty J := ⟨jMin⟩
  let Step : J → EmbBundle.{u, v, w} L → EmbBundle.{u, v, w} L → Prop := fun _ e _ =>
    let _ := e.dom.2; let _ := e.cod.2; IsKappaUniversal K κ e.cod.1 ∧
    ∀ {A N : Type w} [L.Structure A] [L.Structure N] (i : A ↪[L] e.dom.1) (g : A ↪[L] N),
      K.IsStrongEmb i → K.IsStrongEmb g → #A < κ → #N < κ →
        ∃ h : N ↪[L] e.cod.1, K.IsStrongEmb h ∧ h.comp g = e.hom.comp i
  obtain ⟨G, _, f, _, _, hf, hstep_succ⟩ :=
    exists_step_chain K J jMin hmin ⟨M₀, inst₀⟩ hM₀ Step fun _ P _ hb => by
      let _ := P.2; obtain ⟨Q, instQ, s, hs, hu, he⟩ :=
        exists_oneStep_amalgam_model K hJEP hAP κ P.1 (K.inClass_cod hb)
      exact ⟨⟨Q, instQ⟩, s, hs, hu, he⟩
  let 𝔐 : Type w := Language.DirectLimit G f; have hof := K.isStrongEmb_chainLimit_of f hf
  let of := Language.DirectLimit.of L J G f
  have hsucc (j₀ : J) : ∃ j₁ : J, ∀ k : J, k < j₁ ↔ k ≤ j₀ := ⟨ToType.mk ⟨Order.succ j₀.toOrd.1,
    (isSuccLimit_ord hκ_reg.aleph0_le).succ_lt j₀.toOrd.2⟩, fun k => by
      rw [← ToType.mk.symm.lt_iff_lt, ← ToType.mk.symm.le_iff_le]
      simp only [OrderIso.symm_apply_apply]; exact @Order.lt_succ_iff Ordinal.{w} _ _ _ _ _⟩
  have h𝔐_univ : IsKappaUniversal K κ 𝔐 := fun N _ hN hNcard => by
    obtain ⟨j₁, hj₁⟩ := hsucc jMin; obtain ⟨e, he⟩ := (hstep_succ hj₁).1 N hN hNcard
    exact ⟨(of j₁).comp e, K.isStrongEmb_comp he (hof j₁)⟩
  have h𝔐_hom : IsKappaModelHomogeneous K κ 𝔐 := fun {A N} _ _ i g hi hg hA hN => by
    let jOf (a : A) := Classical.choose (Language.DirectLimit.exists_of (G := G) (f := f) (i a))
    let j₀ : J := ToType.mk ⟨⨆ a : A, (jOf a).toOrd.1,
      Ordinal.iSup_lt_of_lt_cof (lt_of_lt_of_le hA hκ_reg.le_cof_ord) fun a => (jOf a).toOrd.2⟩
    have hj_le (a : A) : jOf a ≤ j₀ := ToType.mk.symm.le_iff_le.mp (by
      simp only [j₀, OrderIso.symm_apply_apply]; exact Subtype.mk_le_mk.mpr (Ordinal.le_iSup _ a))
    have hex_in_j₀ (a : A) : ∃ x : G j₀, of j₀ x = i a :=
      let ⟨x, hx⟩ := Classical.choose_spec (Language.DirectLimit.exists_of (G := G) (f := f) (i a))
      ⟨f (jOf a) j₀ (hj_le a) x, by dsimp only [of]; rw [Language.DirectLimit.of_f (f := f), hx]⟩
    let i₀_fun (a : A) : G j₀ := Classical.choose (hex_in_j₀ a)
    have hi₀_spec (a : A) : of j₀ (i₀_fun a) = i a := Classical.choose_spec (hex_in_j₀ a)
    let i₀ : A ↪[L] G j₀ := ⟨⟨i₀_fun, fun _ _ h => i.injective (by rw [← hi₀_spec, ← hi₀_spec, h])⟩,
      fun fn x => (of j₀).injective (by rw [Embedding.map_fun, hi₀_spec, Embedding.map_fun]
                                        congr 1; funext _; exact (hi₀_spec _).symm),
      fun r x => ((of j₀).map_rel r (i₀_fun ∘ x)).symm.trans (by
        rw [show of j₀ ∘ i₀_fun ∘ x = i ∘ x from funext fun _ => hi₀_spec _]; exact i.map_rel r x)⟩
    obtain ⟨j₁, hsucc_rel⟩ := hsucc j₀; obtain ⟨h₁, hh₁, hcomm₁⟩ := (hstep_succ hsucc_rel).2 i₀ g
      (K.coherence (hof j₀) ((Embedding.ext hi₀_spec : (of j₀).comp i₀ = i).symm ▸ hi)) hg hA hN
    refine ⟨(of j₁).comp h₁, K.isStrongEmb_comp hh₁ (hof j₁), Embedding.ext fun a => ?_⟩
    change of j₁ ((h₁.comp g) a) = i a; dsimp only [of]
    rw [hcomm₁, Embedding.comp_apply, Language.DirectLimit.of_f (f := f)]; exact hi₀_spec a
  exact ⟨𝔐, inferInstance, K.inClass_cod (hof jMin), h𝔐_univ, h𝔐_hom,
    isKappaGaloisSaturated_of_modelHomogeneous hAP hκ_ls h𝔐_hom⟩
end Monster
/-! ## Section 7: Concrete Non-Vacuity Witnesses -/
/-- Non-vacuity witness: the complete theory of `ℕ` in `Language.empty` yields an AEC with
nonempty class, `HasAP`, `HasJEP`, `LS(K) = ℵ₀`, `IsTameAEC`, and an `ℵ₁`-monster model. -/
theorem witness_firstOrderElementary_empty_nat :
    let _ : Language.empty.Structure ℕ := Language.emptyStructure
    let K := firstOrderElementary_toAEC.{0, 0, 0} (Language.empty.completeTheory ℕ)
    K.InClass ℕ ∧ K.HasNonemptyClass ∧ K.HasAP ∧ K.HasJEP ∧ K.lsNumber = ℵ₀ ∧ IsTameAEC K ℵ₀ ∧
    (∃ (𝔐 : Type 0) (_ : Language.empty.Structure 𝔐), K.InClass 𝔐 ∧
      IsKappaUniversal K (Cardinal.aleph 1) 𝔐 ∧ IsKappaModelHomogeneous K (Cardinal.aleph 1) 𝔐 ∧
      IsKappaGaloisSaturated K (Cardinal.aleph 1) 𝔐) := by
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  let T := Language.empty.completeTheory ℕ; let K := firstOrderElementary_toAEC.{0, 0, 0} T
  have hNat : K.InClass ℕ := ⟨inferInstance, Language.model_completeTheory⟩
  have hLS : K.lsNumber = ℵ₀ := by simp [K, Language.card]
  have hJEP : K.HasJEP := firstOrderElementary_hasJEP_of_isComplete
    (Language.completeTheory.isComplete Language.empty ℕ)
  exact ⟨hNat, ⟨ℕ, inferInstance, hNat⟩, firstOrderElementary_hasAP T, hJEP, hLS,
    hLS ▸ firstOrderElementary_isTame T, aec_monsterGaloisSaturation_of_jep_ap K hJEP
      (firstOrderElementary_hasAP T) ⟨ℕ, inferInstance, hNat⟩ isRegular_aleph_one
      (by rw [hLS, ← aleph_zero]; exact aleph_lt_aleph.mpr zero_lt_one)⟩

/-- Non-vacuity witness: pure embeddings of `ℤ`-modules are inhabited by `ℤ` and `ℤ × ℤ` with the
canonical split inclusion `ℤ ↪ ℤ × ℤ` strong. -/
theorem witness_pureSubmodule_int : let K := pureSubmoduleAEC.{0, 0} ℤ
    let _ : (moduleLanguage ℤ).Structure ℤ := moduleToLanguageStructure ℤ ℤ
    let _ : (moduleLanguage ℤ).Structure (ℤ × ℤ) := moduleToLanguageStructure ℤ (ℤ × ℤ)
    K.InClass ℤ ∧ K.InClass (ℤ × ℤ) ∧ ∃ f : ℤ ↪[moduleLanguage ℤ] (ℤ × ℤ), K.IsStrongEmb f := by
  let _ := moduleToLanguageStructure ℤ ℤ; let _ := moduleToLanguageStructure ℤ (ℤ × ℤ)
  let f : ℤ ↪[moduleLanguage ℤ] (ℤ × ℤ) := ⟨⟨fun z => (z, 0), fun _ _ h => congr_arg Prod.fst h⟩,
    fun {n} fn _ => match n, fn with
      | 0, _ => rfl | 1, Sum.inl _ => Prod.ext rfl neg_zero.symm
      | 1, Sum.inr r => Prod.ext rfl (smul_zero r).symm | 2, _ => Prod.ext rfl (add_zero 0).symm
      | _ + 3, e => PEmpty.elim e, fun r => PEmpty.elim r⟩
  let r : (ℤ × ℤ) →[moduleLanguage ℤ] ℤ := ⟨Prod.fst, fun {n} fn _ => match n, fn with
    | 0, _ | 1, Sum.inl _ | 1, Sum.inr _ | 2, _ => rfl | _ + 3, e => PEmpty.elim e,
    fun r => PEmpty.elim r⟩
  let hZ := isModuleStructure_of_module ℤ ℤ; let hZZ := isModuleStructure_of_module ℤ (ℤ × ℤ)
  exact ⟨hZ, hZZ, f, pureSubmodule_isStrongEmb_of_split ℤ hZ hZZ f r fun _ => rfl⟩
end ModelTheory.AECContinuousRobinson
