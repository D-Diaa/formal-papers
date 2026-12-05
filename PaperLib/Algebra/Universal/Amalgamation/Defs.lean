module

public import PaperLib.ModelTheory.UniversalAlgebra.Quasivariety
public import PaperLib.ModelTheory.UniversalAlgebra.Subdirect

import Mathlib.Algebra.Field.Rat

/-!
# Congruence Extension, Amalgamation, Bacsich's Equivalence, and Extensibility

This module develops the Congruence Extension Property (`HasClassCEP` and
`HasSubstructureCEP`), amalgamation spans and amalgams (`Span`, `Span.Amalgam`), the Amalgamation
Property (`HasAmalgamationProperty`), the Transferable Injections Property
(`HasTransferableInjectionsProperty`), Bacsich's Equivalence Theorem (`TIP ↔ CEP ∧ AP`), and
substructure-automorphism extensibility (`IsExtensibleStructure`) for first-order structures and
equational varieties under standard Lean axioms.

## Main definitions

- `PaperLib.FirstOrder.Language.HasClassCEP`: class-level Congruence Extension Property (`CEP`).
- `PaperLib.FirstOrder.Language.HasSubstructureCEP`: single-structure substructure `CEP`.
- `PaperLib.FirstOrder.Language.Span`, `PaperLib.FirstOrder.Language.Span.MemClass`,
  `PaperLib.FirstOrder.Language.Span.Amalgam`, `PaperLib.FirstOrder.Language.Span.AmalgamatesIn`:
  bundled spans of `L`-embeddings and their amalgamating cospans.
- `PaperLib.FirstOrder.Language.HasAmalgamationProperty`: class-level Amalgamation Property (`AP`).
- `PaperLib.FirstOrder.Language.HasTransferableInjectionsProperty`: Transferable Injections
  Property (`TIP`).
- `PaperLib.FirstOrder.Language.IsExtensibleStructure`: extensibility of isomorphisms between
  nontrivial substructures to ambient automorphisms.

## Main results

- `PaperLib.FirstOrder.Language.hasClassCEP_iff_substructure`: substructure reformulation of
  class-level `CEP`, together with antitonicity and isomorphism-closure invariance.
- `PaperLib.FirstOrder.Language.Equiv.hasSubstructureCEP_iff`,
  `PaperLib.FirstOrder.Language.hasSubstructureCEP_iff_forall_substructure_simple`: `L`-isomorphism
  invariance and simple-carrier characterization of `HasSubstructureCEP`.
- `PaperLib.FirstOrder.Language.hasAmalgamationProperty_iff_span`,
  `PaperLib.FirstOrder.Language.exists_embeddings_prod_of_subsingleton`,
  `PaperLib.FirstOrder.Language.exists_amalgam_of_subsingleton`: span reformulation of `AP` and
  one-element base amalgamation in binary direct products over algebraic languages.
- `PaperLib.FirstOrder.Language.hasTransferableInjectionsProperty_iff_of_closed`,
  `PaperLib.FirstOrder.Language.IsEquationalVariety.hasTransferableInjectionsProperty_iff`,
  `PaperLib.FirstOrder.Language.Variety.hasTransferableInjectionsProperty_modelsFinEquations_iff`:
  Bacsich's equivalence `TIP ↔ CEP ∧ AP` for classes closed under congruence quotients and binary
  products, specialized to equational varieties.
- `PaperLib.FirstOrder.Language.Equiv.isExtensibleStructure_iff`,
  `PaperLib.FirstOrder.Language.isExtensibleStructure_of_forall_nontrivial_eq_top`: isomorphism
  invariance and sufficiency criteria for `IsExtensibleStructure`.
- Domain-authentic positive and negative separation witnesses over `FirstOrder.Language.empty`
  (`Set.univ` satisfies `CEP`, `AP`, and `TIP`) and `FirstOrder.Language.ring` (`ZMod 2` satisfies
  `IsExtensibleStructure` and `HasSubstructureCEP`; `Fin 3 → ZMod 2` fails `IsExtensibleStructure`;
  `Matrix (Fin 2) (Fin 2) (ZMod 2)` fails `HasSubstructureCEP`; `commRingClass` and `ringClass`
  fail `CEP`, `AP`, and `TIP`).

## References

- A. Day, *A note on the congruence extension property*, Algebra Universalis **1** (1971),
  234–235, `doi:10.1007/bf02944983`.
- D. Pigozzi, *Amalgamation, congruence-extension, and interpolation properties in algebras*,
  Algebra Universalis **1** (1971), `doi:10.1007/bf02944991`.
- P. D. Bacsich, *Amalgamation properties and interpolation theorems for equational theories*,
  Algebra Universalis **5** (1975), `doi:10.1007/bf02485230`.
- S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in Mathematics
  **78**, Springer-Verlag, New York, 1981, `doi:10.1007/978-1-4613-8130-3`.
-/

public section

universe u v w w'

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder (Language)
open _root_.FirstOrder.Language
open scoped _root_.FirstOrder
open CategoryTheory (Bundled)

/-! ### Congruence Pullback Helpers and Substructure Isomorphisms -/

section Helpers
variable {L : Language.{u, v}}

/-- Pulling back the bottom congruence `⊥` along an injective `L`-homomorphism yields `⊥`. -/
theorem Congruence.comap_bot_of_injective {M : Type w} {N : Type w'} [L.Structure M]
    [L.Structure N] {φ : M →[L] N} (hφ : Function.Injective φ) :
    (⊥ : L.Congruence N).comap φ = ⊥ :=
  (_root_.FirstOrder.Language.Congruence.ker_eq_bot_iff φ).mpr hφ

/-- Pulling back `⊥` along any `L`-embedding yields `⊥`. -/
@[simp] theorem Congruence.comap_bot_embedding {M : Type w} {N : Type w'} [L.Structure M]
    [L.Structure N] (e : M ↪[L] N) : (⊥ : L.Congruence N).comap e.toHom = ⊥ :=
  Congruence.comap_bot_of_injective e.injective

/-- Canonical `L`-isomorphism `(S.comap e.toHom) ≃[L] S` induced by `e : M ≃[L] N` on a
substructure `S : L.Substructure N`. -/
@[expose] def Substructure.comapEquiv {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) (S : L.Substructure N) : S.comap e.toHom ≃[L] S where
  toFun x := ⟨e x.1, x.2⟩
  invFun y := ⟨e.symm y.1, by change e (e.symm y.1) ∈ S; rw [e.apply_symm_apply]; exact y.2⟩
  left_inv x := by exact Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := by exact Subtype.ext (e.apply_symm_apply y.1)
  map_fun' f x := by exact Subtype.ext (e.map_fun' f fun i ↦ (x i).1)
  map_rel' r x := by exact e.map_rel' r fun i ↦ (x i).1

/-- Underlying coercion of `Substructure.comapEquiv e S` at `x` evaluates to `e x.1`. -/
@[simp, grind =] theorem Substructure.coe_comapEquiv {M : Type w} {N : Type w'} [L.Structure M]
    [L.Structure N] (e : M ≃[L] N) (S : L.Substructure N) (x : S.comap e.toHom) :
    (Substructure.comapEquiv e S x : N) = e x.1 := rfl

/-- Underlying coercion of `(Substructure.comapEquiv e S).symm` at `y` evaluates to `e.symm y.1`. -/
@[simp, grind =] theorem Substructure.coe_comapEquiv_symm {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) (S : L.Substructure N) (y : S) :
    ((Substructure.comapEquiv e S).symm y : M) = e.symm y.1 := rfl

/-- Pairing an `L`-embedding `g : M ↪[L] N₁` with an `L`-homomorphism `h : M →[L] N₂` produces an
`L`-embedding `M ↪[L] N₁ × N₂` over any first-order language `L`. -/
@[expose] def Embedding.prodRight {M N₁ N₂ : Type*} [L.Structure M] [L.Structure N₁]
    [L.Structure N₂] (g : M ↪[L] N₁) (h : M →[L] N₂) : M ↪[L] N₁ × N₂ where
  toFun x := (g x, h x)
  inj' _ _ hxy := by exact g.injective (congrArg Prod.fst hxy)
  map_fun' f x := by exact (g.toHom.prod h).map_fun' f x
  map_rel' r x := by
    exact ⟨fun hr ↦ (g.map_rel' r x).mp hr.1, fun hr ↦ ⟨(g.map_rel' r x).mpr hr, h.map_rel r x hr⟩⟩

/-- Definitional evaluation of `Embedding.prodRight g h` at `x : M`. -/
@[simp, grind =] theorem Embedding.prodRight_apply {M N₁ N₂ : Type*} [L.Structure M]
    [L.Structure N₁] [L.Structure N₂] (g : M ↪[L] N₁) (h : M →[L] N₂) (x : M) :
    Embedding.prodRight g h x = (g x, h x) := rfl

/-- The underlying `L`-homomorphism of `Embedding.prodRight g h` is `g.toHom.prod h`. -/
@[simp] theorem Embedding.prodRight_toHom {M N₁ N₂ : Type*} [L.Structure M] [L.Structure N₁]
    [L.Structure N₂] (g : M ↪[L] N₁) (h : M →[L] N₂) :
    (Embedding.prodRight g h).toHom = g.toHom.prod h := rfl

/-- Pairing an `L`-homomorphism `g : M →[L] N₁` with an `L`-embedding `h : M ↪[L] N₂` produces an
`L`-embedding `M ↪[L] N₁ × N₂` over any first-order language `L`. -/
@[expose] def Embedding.prodLeft {M N₁ N₂ : Type*} [L.Structure M] [L.Structure N₁]
    [L.Structure N₂] (g : M →[L] N₁) (h : M ↪[L] N₂) : M ↪[L] N₁ × N₂ where
  toFun x := (g x, h x)
  inj' _ _ hxy := by exact h.injective (congrArg Prod.snd hxy)
  map_fun' f x := by exact (g.prod h.toHom).map_fun' f x
  map_rel' r x := by
    exact ⟨fun hr ↦ (h.map_rel' r x).mp hr.2, fun hr ↦ ⟨g.map_rel r x hr, (h.map_rel' r x).mpr hr⟩⟩

/-- Definitional evaluation of `Embedding.prodLeft g h` at `x : M`. -/
@[simp, grind =] theorem Embedding.prodLeft_apply {M N₁ N₂ : Type*} [L.Structure M]
    [L.Structure N₁] [L.Structure N₂] (g : M →[L] N₁) (h : M ↪[L] N₂) (x : M) :
    Embedding.prodLeft g h x = (g x, h x) := rfl

/-- The underlying `L`-homomorphism of `Embedding.prodLeft g h` is `g.prod h.toHom`. -/
@[simp] theorem Embedding.prodLeft_toHom {M N₁ N₂ : Type*} [L.Structure M] [L.Structure N₁]
    [L.Structure N₂] (g : M →[L] N₁) (h : M ↪[L] N₂) :
    (Embedding.prodLeft g h).toHom = g.prod h.toHom := rfl

end Helpers

/-! ### Congruence Extension Property (`CEP`) and Substructure `CEP` -/

section CEP
variable {L : Language.{u, v}}

/-- A class `K` of bundled `L`-structures has the *Congruence Extension Property* (`CEP`) if every
`L`-congruence on `A ∈ K` extends along any `L`-embedding `e : A ↪[L] B` into `B ∈ K`. -/
@[expose] def HasClassCEP (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∀ ⦃A B : Bundled.{w} L.Structure⦄, A ∈ K → B ∈ K →
    ∀ (e : A ↪[L] B) (θ : L.Congruence A), ∃ Φ : L.Congruence B, Φ.comap e.toHom = θ

/-- Definitional equality for `HasClassCEP`. -/
theorem hasClassCEP_def (K : Set (Bundled.{w} L.Structure)) :
    HasClassCEP K =
      (∀ ⦃A B : Bundled.{w} L.Structure⦄, A ∈ K → B ∈ K →
        ∀ (e : A ↪[L] B) (θ : L.Congruence A), ∃ Φ : L.Congruence B, Φ.comap e.toHom = θ) := rfl

/-- Unfolding characterization of `HasClassCEP`. -/
@[grind =] theorem hasClassCEP_iff
    {K : Set (Bundled.{w} L.Structure)} :
    HasClassCEP K ↔
      ∀ ⦃A B : Bundled.{w} L.Structure⦄, A ∈ K → B ∈ K →
        ∀ (e : A ↪[L] B) (θ : L.Congruence A), ∃ Φ : L.Congruence B, Φ.comap e.toHom = θ :=
  Iff.rfl

/-- The empty class vacuously satisfies `HasClassCEP`. -/
theorem hasClassCEP_empty :
    HasClassCEP (∅ : Set (Bundled.{w} L.Structure)) := fun _ _ h ↦ False.elim h

/-- `HasClassCEP` is antitone with respect to class inclusion `K₁ ⊆ K₂`. -/
theorem HasClassCEP.anti {K₁ K₂ : Set (Bundled.{w} L.Structure)}
    (hK : K₁ ⊆ K₂) (h : HasClassCEP K₂) :
    HasClassCEP K₁ :=
  fun _ _ hA hB e θ ↦ h (hK hA) (hK hB) e θ

/-- Congruence extension transfers across `L`-isomorphisms on domain and codomain. -/
theorem Congruence.exists_comap_eq_of_equiv {A B A' B' : Type*} [L.Structure A] [L.Structure B]
    [L.Structure A'] [L.Structure B'] (iA : A ≃[L] A') (iB : B ≃[L] B') (e : A ↪[L] B)
    (hext : ∀ θ' : L.Congruence A',
      ∃ Φ' : L.Congruence B',
        Φ'.comap ((iB.toEmbedding.comp e).comp iA.symm.toEmbedding).toHom = θ')
    (θ : L.Congruence A) :
    ∃ Φ : L.Congruence B, Φ.comap e.toHom = θ := by
  obtain ⟨Φ', hΦ'⟩ := hext (θ.comap iA.symm.toHom)
  refine ⟨Φ'.comap iB.toHom, _root_.FirstOrder.Language.Congruence.ext fun x y ↦ ?_⟩
  simpa [iA.symm_apply_apply] using
    _root_.FirstOrder.Language.Congruence.ext_iff.mp hΦ' (iA x) (iA y)

/-- If every structure in `K₁` is `L`-isomorphic to a structure in `K₂`, then `HasClassCEP K₂`
implies `HasClassCEP K₁`. -/
theorem HasClassCEP.of_forall_exists_equiv
    {K₁ K₂ : Set (Bundled.{w} L.Structure)}
    (hIso : ∀ A ∈ K₁, ∃ A' ∈ K₂, Nonempty (A ≃[L] A'))
    (hK₂ : HasClassCEP K₂) :
    HasClassCEP K₁ := by
  intro A B hA hB e θ
  obtain ⟨A', hA', ⟨iA⟩⟩ := hIso A hA; obtain ⟨B', hB', ⟨iB⟩⟩ := hIso B hB
  exact Congruence.exists_comap_eq_of_equiv iA iB e
    (fun θ' ↦ hK₂ hA' hB' ((iB.toEmbedding.comp e).comp iA.symm.toEmbedding) θ') θ

/-- Two classes with the same `L`-isomorphism closure agree on `HasClassCEP`. -/
theorem hasClassCEP_congr_equiv {K₁ K₂ : Set (Bundled.{w} L.Structure)}
    (h₁₂ : ∀ A ∈ K₁, ∃ A' ∈ K₂, Nonempty (A ≃[L] A'))
    (h₂₁ : ∀ A' ∈ K₂, ∃ A ∈ K₁, Nonempty (A' ≃[L] A)) :
    HasClassCEP K₁ ↔ HasClassCEP K₂ :=
  ⟨fun h ↦ h.of_forall_exists_equiv h₂₁, fun h ↦ h.of_forall_exists_equiv h₁₂⟩

/-- Substructure reformulation of `HasClassCEP`: for any class `K` closed under `L`-isomorphisms,
`K` has `CEP` if and only if congruences extend from every `L`-substructure `S ≤ B`
(`B ∈ K`, `S ∈ K`) along the canonical inclusion `S.subtype`. -/
theorem hasClassCEP_iff_substructure {K : Set (Bundled.{w} L.Structure)}
    (hIso : ∀ A ∈ K, ∀ B : Bundled.{w} L.Structure, Nonempty (A ≃[L] B) → B ∈ K) :
    HasClassCEP K ↔
      ∀ B ∈ K, ∀ S : L.Substructure B,
        Bundled.of (c := L.Structure) S ∈ K →
          ∀ θ : L.Congruence S, ∃ Φ : L.Congruence B, Φ.comap S.subtype.toHom = θ := by
  refine ⟨fun h B hB S hS θ ↦ h hS hB S.subtype θ, fun h A B hA hB e θ ↦ ?_⟩
  let S : L.Substructure B := e.toHom.range
  obtain ⟨Φ, hΦ⟩ := h B hB S (hIso A hA (Bundled.of (c := L.Structure) S) ⟨e.equivRange⟩)
    (θ.comap e.equivRange.symm.toHom)
  exact ⟨Φ, _root_.FirstOrder.Language.Congruence.ext fun x y ↦ by
    simpa [_root_.Equiv.symm_apply_apply] using
      _root_.FirstOrder.Language.Congruence.ext_iff.mp hΦ (e.equivRange x) (e.equivRange y)⟩

/-- Single-structure substructure Congruence Extension Property: every `L`-congruence on any
nonempty substructure `S : L.Substructure A` extends to an `L`-congruence on `A`. -/
@[expose] def HasSubstructureCEP (L : Language.{u, v}) (A : Type w) [L.Structure A] : Prop :=
  ∀ (S : L.Substructure A), (S : Set A).Nonempty →
    ∀ θ : L.Congruence S, ∃ Φ : L.Congruence A, Φ.comap S.subtype.toHom = θ

/-- Definitional equality for `HasSubstructureCEP`. -/
theorem hasSubstructureCEP_def (L : Language.{u, v}) (A : Type w) [L.Structure A] :
    HasSubstructureCEP L A =
      (∀ (S : L.Substructure A), (S : Set A).Nonempty →
        ∀ θ : L.Congruence S, ∃ Φ : L.Congruence A, Φ.comap S.subtype.toHom = θ) := rfl

/-- Unfolding characterization of `HasSubstructureCEP`. -/
@[grind =] theorem hasSubstructureCEP_iff {A : Type w} [L.Structure A] :
    HasSubstructureCEP L A ↔
      ∀ (S : L.Substructure A), (S : Set A).Nonempty →
        ∀ θ : L.Congruence S, ∃ Φ : L.Congruence A, Φ.comap S.subtype.toHom = θ :=
  Iff.rfl

/-- `HasSubstructureCEP L A` is equivalent to congruence extension from all substructures of `A`
(including empty substructures, where `⊥` extends the unique congruence). -/
theorem hasSubstructureCEP_iff_forall {A : Type w} [L.Structure A] :
    HasSubstructureCEP L A ↔
      ∀ (S : L.Substructure A) (θ : L.Congruence S),
        ∃ Φ : L.Congruence A, Φ.comap S.subtype.toHom = θ := by
  refine ⟨fun h S θ ↦ ?_, fun h S _ θ ↦ h S θ⟩
  by_cases hne : (S : Set A).Nonempty
  · exact h S hne θ
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨⊥, _root_.FirstOrder.Language.Congruence.ext
      fun x ↦ False.elim (hne ▸ x.2 : x.1 ∈ (∅ : Set A))⟩

private theorem hasSubstructureCEP_of_equiv {M : Type w} {N : Type w'} [L.Structure M]
    [L.Structure N] (e : M ≃[L] N) (hM : HasSubstructureCEP L M) : HasSubstructureCEP L N := by
  intro S ⟨y, hy⟩ θ
  have hne : ((S.comap e.toHom : L.Substructure M) : Set M).Nonempty :=
    ⟨e.symm y, by change e (e.symm y) ∈ S; rwa [e.apply_symm_apply]⟩
  let isoS : S.comap e.toHom ≃[L] S := Substructure.comapEquiv e S
  obtain ⟨Φ', hΦ'⟩ := hM (S.comap e.toHom) hne (θ.comap isoS.toHom)
  exact ⟨Φ'.comap e.symm.toHom, _root_.FirstOrder.Language.Congruence.ext fun u v ↦ by
    simpa [isoS, _root_.Equiv.apply_symm_apply] using
      _root_.FirstOrder.Language.Congruence.ext_iff.mp hΦ' (isoS.symm u) (isoS.symm v)⟩

/-- `HasSubstructureCEP` is invariant under `L`-isomorphism. -/
theorem Equiv.hasSubstructureCEP_iff {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) : HasSubstructureCEP L M ↔ HasSubstructureCEP L N :=
  ⟨hasSubstructureCEP_of_equiv e, hasSubstructureCEP_of_equiv e.symm⟩

/-- Every subsingleton `L`-structure satisfies `HasSubstructureCEP`. -/
theorem hasSubstructureCEP_of_subsingleton (L : Language.{u, v}) (A : Type w) [L.Structure A]
    [Subsingleton A] : HasSubstructureCEP L A := fun _ _ θ ↦
  ⟨⊥, _root_.FirstOrder.Language.Congruence.ext fun x y ↦
    ⟨fun _ ↦ Subsingleton.elim x y ▸ θ.refl x, fun _ ↦ Subsingleton.elim x.1 y.1⟩⟩

/-- For any `L`-structure `A` whose only congruences are `⊥` and `⊤` (in particular any simple
`L`-structure), `HasSubstructureCEP L A` holds if and only if every nonempty substructure of `A`
has only congruences `⊥` and `⊤`. -/
theorem hasSubstructureCEP_iff_forall_substructure_simple {A : Type w} [L.Structure A]
    (hA : ∀ c : L.Congruence A, c = ⊥ ∨ c = ⊤) :
    HasSubstructureCEP L A ↔
      ∀ (S : L.Substructure A), (S : Set A).Nonempty →
        ∀ θ : L.Congruence S, θ = ⊥ ∨ θ = ⊤ := by
  refine ⟨fun h S hS θ ↦ ?_, fun h S hS θ ↦ ?_⟩
  · obtain ⟨Φ, rfl⟩ := h S hS θ
    rcases hA Φ with rfl | rfl
    · exact .inl (Congruence.comap_bot_embedding S.subtype)
    · exact .inr (_root_.FirstOrder.Language.Congruence.comap_top S.subtype.toHom)
  · rcases h S hS θ with rfl | rfl
    · exact ⟨⊥, Congruence.comap_bot_embedding S.subtype⟩
    · exact ⟨⊤, _root_.FirstOrder.Language.Congruence.comap_top S.subtype.toHom⟩

/-- For a simple `L`-structure `A`, `HasSubstructureCEP L A` holds iff every nonempty substructure
has only congruences `⊥` and `⊤`. -/
theorem IsSimpleStructure.hasSubstructureCEP_iff {A : Type w} [L.Structure A]
    (hA : IsSimpleStructure L A) :
    HasSubstructureCEP L A ↔
      ∀ (S : L.Substructure A), (S : Set A).Nonempty →
        ∀ θ : L.Congruence S, θ = ⊥ ∨ θ = ⊤ :=
  hasSubstructureCEP_iff_forall_substructure_simple hA.eq_bot_or_eq_top

/-- A simple `L`-structure `A` has `HasSubstructureCEP` if and only if every nontrivial
`L`-substructure of `A` is simple. -/
theorem IsSimpleStructure.hasSubstructureCEP_iff_forall_isSimpleStructure {A : Type w}
    [L.Structure A] (hA : IsSimpleStructure L A) :
    HasSubstructureCEP L A ↔
      ∀ S : L.Substructure A, Nontrivial S → IsSimpleStructure L S := by
  rw [IsSimpleStructure.hasSubstructureCEP_iff hA]
  refine ⟨fun h S hnt ↦ let ⟨x, _, _⟩ := exists_pair_ne S; ⟨hnt, h S ⟨x.1, x.2⟩⟩, fun h S _ θ ↦ ?_⟩
  by_cases hnt : Nontrivial S
  · exact (h S hnt).eq_bot_or_eq_top θ
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact .inl (_root_.FirstOrder.Language.Congruence.ext fun x y ↦
      ⟨fun _ ↦ Subsingleton.elim x y, fun hxy ↦ hxy ▸ θ.refl x⟩)

end CEP

/-! ### Spans, Amalgams, Amalgamation Property (`AP`), and Transferable Injections (`TIP`) -/

/-- A span of `L`-embeddings `B ↩[L] A ↪[L] C` among bundled `L`-structures in universe `w`. -/
structure Span (L : Language.{u, v}) : Type (max u v (w + 1)) where
  /-- Common base structure `A`. -/ A : Bundled.{w} L.Structure
  /-- First target structure `B`. -/ B : Bundled.{w} L.Structure
  /-- Second target structure `C`. -/ C : Bundled.{w} L.Structure
  /-- First `L`-embedding `A ↪[L] B`. -/ φB : A ↪[L] B
  /-- Second `L`-embedding `A ↪[L] C`. -/ φC : A ↪[L] C

namespace Span
variable {L : Language.{u, v}}

/-- Predicate asserting that all three vertices `s.A`, `s.B`, `s.C` of a span `s` belong to `K`. -/
@[expose] def MemClass (s : Span.{u, v, w} L) (K : Set (Bundled.{w} L.Structure)) : Prop :=
  s.A ∈ K ∧ s.B ∈ K ∧ s.C ∈ K

/-- Definitional equality for `Span.MemClass`. -/
theorem memClass_def (s : Span.{u, v, w} L) (K : Set (Bundled.{w} L.Structure)) :
    s.MemClass K = (s.A ∈ K ∧ s.B ∈ K ∧ s.C ∈ K) := rfl

/-- Unfolding characterization of `Span.MemClass`. -/
@[grind =] theorem memClass_iff {s : Span.{u, v, w} L} {K : Set (Bundled.{w} L.Structure)} :
    s.MemClass K ↔ s.A ∈ K ∧ s.B ∈ K ∧ s.C ∈ K := Iff.rfl

/-- `Span.MemClass` is monotone in the ambient class `K`. -/
theorem MemClass.mono {s : Span.{u, v, w} L} {K₁ K₂ : Set (Bundled.{w} L.Structure)}
    (hK : K₁ ⊆ K₂) (hs : s.MemClass K₁) : s.MemClass K₂ :=
  ⟨hK hs.1, hK hs.2.1, hK hs.2.2⟩

/-- Symmetric span obtained by swapping the two legs `(B, φB)` and `(C, φC)`. -/
@[expose] def symm (s : Span.{u, v, w} L) : Span.{u, v, w} L := ⟨s.A, s.C, s.B, s.φC, s.φB⟩

/-- Definitional equality for `Span.symm`. -/
theorem symm_def (s : Span.{u, v, w} L) : s.symm = ⟨s.A, s.C, s.B, s.φC, s.φB⟩ := rfl

/-- `Span.symm` is an involution. -/
@[simp] theorem symm_symm (s : Span.{u, v, w} L) : s.symm.symm = s := rfl

/-- `s.symm` lies in `K` if and only if `s` lies in `K`. -/
@[grind =] theorem memClass_symm_iff {s : Span.{u, v, w} L} {K : Set (Bundled.{w} L.Structure)} :
    s.symm.MemClass K ↔ s.MemClass K :=
  ⟨fun ⟨hA, hC, hB⟩ ↦ ⟨hA, hB, hC⟩, fun ⟨hA, hB, hC⟩ ↦ ⟨hA, hC, hB⟩⟩

/-- An amalgam of a span `s : Span L`, consisting of a bundled `L`-structure `D` and `L`-embeddings
`ψB : s.B ↪[L] D`, `ψC : s.C ↪[L] D` making the square over `s.A` commute. -/
structure Amalgam (s : Span.{u, v, w} L) : Type (max u v (w + 1)) where
  /-- Amalgamating target structure `D`. -/ D : Bundled.{w} L.Structure
  /-- First cospan `L`-embedding `s.B ↪[L] D`. -/ ψB : s.B ↪[L] D
  /-- Second cospan `L`-embedding `s.C ↪[L] D`. -/ ψC : s.C ↪[L] D
  /-- Commutativity of `ψB ∘ φB` and `ψC ∘ φC` on `s.A`. -/
  comm : ψB.toHom.comp s.φB.toHom = ψC.toHom.comp s.φC.toHom

/-- Pointwise agreement of `a.ψB (s.φB x)` and `a.ψC (s.φC x)` in an amalgam `a : s.Amalgam`. -/
theorem Amalgam.apply_eq {s : Span.{u, v, w} L} (a : s.Amalgam) (x : s.A) :
    a.ψB (s.φB x) = a.ψC (s.φC x) :=
  DFunLike.congr_fun a.comm x

/-- Swapping the two cospan legs transports an amalgam of `s` to an amalgam of `s.symm`. -/
@[expose] def Amalgam.symm {s : Span.{u, v, w} L} (a : s.Amalgam) : s.symm.Amalgam where
  D := a.D; ψB := a.ψC; ψC := a.ψB; comm := by exact a.comm.symm

/-- Predicate asserting that a span `s` admits an amalgam whose target structure belongs to `K`. -/
@[expose] def AmalgamatesIn (s : Span.{u, v, w} L) (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∃ a : s.Amalgam, a.D ∈ K

/-- Definitional equality for `Span.AmalgamatesIn`. -/
theorem amalgamatesIn_def (s : Span.{u, v, w} L) (K : Set (Bundled.{w} L.Structure)) :
    s.AmalgamatesIn K = (∃ a : s.Amalgam, a.D ∈ K) := rfl

/-- Unfolding characterization of `Span.AmalgamatesIn`. -/
@[grind =] theorem amalgamatesIn_iff {s : Span.{u, v, w} L}
    {K : Set (Bundled.{w} L.Structure)} :
    s.AmalgamatesIn K ↔ ∃ a : s.Amalgam, a.D ∈ K := Iff.rfl

/-- `Span.AmalgamatesIn` is monotone in the target class `K`. -/
theorem AmalgamatesIn.mono {s : Span.{u, v, w} L} {K₁ K₂ : Set (Bundled.{w} L.Structure)}
    (hK : K₁ ⊆ K₂) (h : s.AmalgamatesIn K₁) : s.AmalgamatesIn K₂ :=
  let ⟨a, ha⟩ := h; ⟨a, hK ha⟩

end Span

section APAndTIP
variable {L : Language.{u, v}}

/-- A class `K` of bundled `L`-structures has the *Amalgamation Property* (`AP`) if every span
`B ↩[L] A ↪[L] C` with `A, B, C ∈ K` can be completed to a commuting square of `L`-embeddings into
some `D ∈ K`. -/
@[expose] def HasAmalgamationProperty (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∀ ⦃A B C : Bundled.{w} L.Structure⦄, A ∈ K → B ∈ K → C ∈ K →
    ∀ (φB : A ↪[L] B) (φC : A ↪[L] C),
      ∃ D ∈ K, ∃ (ψB : B ↪[L] D) (ψC : C ↪[L] D),
        ψB.toHom.comp φB.toHom = ψC.toHom.comp φC.toHom

/-- Definitional equality for `HasAmalgamationProperty`. -/
theorem hasAmalgamationProperty_def (K : Set (Bundled.{w} L.Structure)) :
    HasAmalgamationProperty K =
      (∀ ⦃A B C : Bundled.{w} L.Structure⦄, A ∈ K → B ∈ K → C ∈ K →
        ∀ (φB : A ↪[L] B) (φC : A ↪[L] C),
          ∃ D ∈ K, ∃ (ψB : B ↪[L] D) (ψC : C ↪[L] D),
            ψB.toHom.comp φB.toHom = ψC.toHom.comp φC.toHom) := rfl

/-- Unfolding characterization of `HasAmalgamationProperty`. -/
@[grind =] theorem hasAmalgamationProperty_iff {K : Set (Bundled.{w} L.Structure)} :
    HasAmalgamationProperty K ↔
      ∀ ⦃A B C : Bundled.{w} L.Structure⦄, A ∈ K → B ∈ K → C ∈ K →
        ∀ (φB : A ↪[L] B) (φC : A ↪[L] C),
          ∃ D ∈ K, ∃ (ψB : B ↪[L] D) (ψC : C ↪[L] D),
            ψB.toHom.comp φB.toHom = ψC.toHom.comp φC.toHom := Iff.rfl

/-- The empty class vacuously satisfies `HasAmalgamationProperty`. -/
theorem hasAmalgamationProperty_empty :
    HasAmalgamationProperty (∅ : Set (Bundled.{w} L.Structure)) := fun _ _ _ h ↦ False.elim h

/-- Bridge between `HasAmalgamationProperty` and bundled `Span` / `Span.Amalgam` data. -/
theorem hasAmalgamationProperty_iff_span {K : Set (Bundled.{w} L.Structure)} :
    HasAmalgamationProperty K ↔
      ∀ s : Span.{u, v, w} L, s.MemClass K → ∃ a : s.Amalgam, a.D ∈ K :=
  ⟨fun h s ⟨hA, hB, hC⟩ ↦
    let ⟨D, hD, ψB, ψC, hcomm⟩ := h hA hB hC s.φB s.φC; ⟨⟨D, ψB, ψC, hcomm⟩, hD⟩,
   fun h A B C hA hB hC φB φC ↦
    let ⟨⟨D, ψB, ψC, hcomm⟩, hD⟩ := h ⟨A, B, C, φB, φC⟩ ⟨hA, hB, hC⟩; ⟨D, hD, ψB, ψC, hcomm⟩⟩

/-- Reformulation of `HasAmalgamationProperty` via `Span.AmalgamatesIn`. -/
theorem hasAmalgamationProperty_iff_amalgamatesIn {K : Set (Bundled.{w} L.Structure)} :
    HasAmalgamationProperty K ↔ ∀ s : Span.{u, v, w} L, s.MemClass K → s.AmalgamatesIn K :=
  hasAmalgamationProperty_iff_span

/-- If `K₁` and `K₂` have the same `L`-isomorphism closure, `HasAmalgamationProperty K₂` transfers
to `HasAmalgamationProperty K₁`. -/
theorem HasAmalgamationProperty.of_forall_exists_equiv {K₁ K₂ : Set (Bundled.{w} L.Structure)}
    (h₁₂ : ∀ A ∈ K₁, ∃ A' ∈ K₂, Nonempty (A ≃[L] A'))
    (h₂₁ : ∀ D' ∈ K₂, ∃ D ∈ K₁, Nonempty (D' ≃[L] D))
    (hK₂ : HasAmalgamationProperty K₂) : HasAmalgamationProperty K₁ := by
  intro A B C hA hB hC φB φC
  obtain ⟨A', hA', ⟨iA⟩⟩ := h₁₂ A hA; obtain ⟨B', hB', ⟨iB⟩⟩ := h₁₂ B hB
  obtain ⟨C', hC', ⟨iC⟩⟩ := h₁₂ C hC
  let φB' : A' ↪[L] B' := (iB.toEmbedding.comp φB).comp iA.symm.toEmbedding
  let φC' : A' ↪[L] C' := (iC.toEmbedding.comp φC).comp iA.symm.toEmbedding
  obtain ⟨D', hD', ψB', ψC', hcomm'⟩ := hK₂ hA' hB' hC' φB' φC'
  obtain ⟨D, hD, ⟨iD⟩⟩ := h₂₁ D' hD'
  refine ⟨D, hD, (iD.toEmbedding.comp ψB').comp iB.toEmbedding,
    (iD.toEmbedding.comp ψC').comp iC.toEmbedding, _root_.FirstOrder.Language.Hom.ext fun x ↦ ?_⟩
  simpa [φB', φC', iA.symm_apply_apply] using congrArg iD (DFunLike.congr_fun hcomm' (iA x))

/-- Two classes with the same `L`-isomorphism closure agree on `HasAmalgamationProperty`. -/
theorem hasAmalgamationProperty_congr_equiv {K₁ K₂ : Set (Bundled.{w} L.Structure)}
    (h₁₂ : ∀ A ∈ K₁, ∃ A' ∈ K₂, Nonempty (A ≃[L] A'))
    (h₂₁ : ∀ A' ∈ K₂, ∃ A ∈ K₁, Nonempty (A' ≃[L] A)) :
    HasAmalgamationProperty K₁ ↔ HasAmalgamationProperty K₂ :=
  ⟨fun h ↦ h.of_forall_exists_equiv h₂₁ h₁₂, fun h ↦ h.of_forall_exists_equiv h₁₂ h₂₁⟩

/-- Constant `L`-homomorphism `M →[L] A` into a nonempty subsingleton `L`-structure `A` over an
algebraic language `L`. -/
@[expose] noncomputable def Hom.constOfSubsingleton [L.IsAlgebraic] (M : Type*) [L.Structure M]
    (A : Type*) [L.Structure A] [Nonempty A] [Subsingleton A] : M →[L] A where
  toFun _ := Classical.arbitrary A
  map_fun' _ _ := by exact Subsingleton.elim _ _
  map_rel' {_} r := by exact isEmptyElim r

/-- Over an algebraic language `L`, any span `B ↩[L] A ↪[L] C` over a nonempty subsingleton base
`A` amalgamates directly inside the binary product `B × C`. -/
theorem exists_embeddings_prod_of_subsingleton [L.IsAlgebraic] {A : Type*} {B : Type w}
    {C : Type w'} [L.Structure A] [L.Structure B] [L.Structure C] [Nonempty A] [Subsingleton A]
    (φB : A ↪[L] B) (φC : A ↪[L] C) :
    ∃ (ψB : B ↪[L] B × C) (ψC : C ↪[L] B × C),
      ψB.toHom.comp φB.toHom = ψC.toHom.comp φC.toHom :=
  ⟨Embedding.prodRight (_root_.FirstOrder.Language.Embedding.refl L B)
      (φC.toHom.comp (Hom.constOfSubsingleton B A)),
   Embedding.prodLeft (φB.toHom.comp (Hom.constOfSubsingleton C A))
      (_root_.FirstOrder.Language.Embedding.refl L C),
   _root_.FirstOrder.Language.Hom.ext fun x ↦
     Prod.ext (congrArg φB (Subsingleton.elim x (Classical.arbitrary A)))
       (congrArg φC (Subsingleton.elim (Classical.arbitrary A) x))⟩

/-- **One-element base amalgamation lemma**: over an algebraic language `L`, if `A` is a nonempty
subsingleton structure and `Bundled.of (B × C) ∈ K`, then every span `(φB, φC)` out of `A` into
`(B, C)` has an amalgam in `K` (realized on `B × C`). -/
theorem exists_amalgam_of_subsingleton [L.IsAlgebraic] {K : Set (Bundled.{w} L.Structure)}
    {A B C : Bundled.{w} L.Structure} [Nonempty A] [Subsingleton A]
    (hBC : Bundled.of (c := L.Structure) (B × C) ∈ K) (φB : A ↪[L] B) (φC : A ↪[L] C) :
    ∃ D ∈ K, ∃ (ψB : B ↪[L] D) (ψC : C ↪[L] D),
      ψB.toHom.comp φB.toHom = ψC.toHom.comp φC.toHom :=
  let ⟨ψB, ψC, hcomm⟩ := exists_embeddings_prod_of_subsingleton φB φC
  ⟨Bundled.of (c := L.Structure) (B × C), hBC, ψB, ψC, hcomm⟩

/-- Explicit `Span.Amalgam` on `s.B × s.C` for any span `s` over a nonempty subsingleton base in an
algebraic language. -/
@[expose] noncomputable def Span.amalgamProdOfSubsingleton [L.IsAlgebraic] (s : Span.{u, v, w} L)
    [Nonempty s.A] [Subsingleton s.A] : s.Amalgam where
  D := Bundled.of (c := L.Structure) (s.B × s.C)
  ψB := Embedding.prodRight (_root_.FirstOrder.Language.Embedding.refl L s.B)
    (s.φC.toHom.comp (Hom.constOfSubsingleton s.B s.A))
  ψC := Embedding.prodLeft (s.φB.toHom.comp (Hom.constOfSubsingleton s.C s.A))
    (_root_.FirstOrder.Language.Embedding.refl L s.C)
  comm := by
    exact _root_.FirstOrder.Language.Hom.ext fun x ↦
      Prod.ext (congrArg s.φB (Subsingleton.elim x (Classical.arbitrary s.A)))
        (congrArg s.φC (Subsingleton.elim (Classical.arbitrary s.A) x))

/-- A class `K` of bundled `L`-structures has the *Transferable Injections Property* (`TIP`) if for
every `A, B, C ∈ K`, every homomorphism `φB : A →[L] B`, and every `L`-embedding `φC : A ↪[L] C`,
there exist `D ∈ K`, an `L`-embedding `ψB : B ↪[L] D`, and a homomorphism `ψC : C →[L] D` such that
`ψB ∘ φB = ψC ∘ φC`. -/
@[expose] def HasTransferableInjectionsProperty (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∀ ⦃A B C : Bundled.{w} L.Structure⦄, A ∈ K → B ∈ K → C ∈ K →
    ∀ (φB : A →[L] B) (φC : A ↪[L] C),
      ∃ D ∈ K, ∃ (ψB : B ↪[L] D) (ψC : C →[L] D), ψB.toHom.comp φB = ψC.comp φC.toHom

/-- Definitional equality for `HasTransferableInjectionsProperty`. -/
theorem hasTransferableInjectionsProperty_def (K : Set (Bundled.{w} L.Structure)) :
    HasTransferableInjectionsProperty K =
      (∀ ⦃A B C : Bundled.{w} L.Structure⦄, A ∈ K → B ∈ K → C ∈ K →
        ∀ (φB : A →[L] B) (φC : A ↪[L] C),
          ∃ D ∈ K, ∃ (ψB : B ↪[L] D) (ψC : C →[L] D), ψB.toHom.comp φB = ψC.comp φC.toHom) := rfl

/-- Unfolding characterization of `HasTransferableInjectionsProperty`. -/
@[grind =] theorem hasTransferableInjectionsProperty_iff
    {K : Set (Bundled.{w} L.Structure)} :
    HasTransferableInjectionsProperty K ↔
      ∀ ⦃A B C : Bundled.{w} L.Structure⦄, A ∈ K → B ∈ K → C ∈ K →
        ∀ (φB : A →[L] B) (φC : A ↪[L] C),
          ∃ D ∈ K, ∃ (ψB : B ↪[L] D) (ψC : C →[L] D), ψB.toHom.comp φB = ψC.comp φC.toHom :=
  Iff.rfl

/-- The empty class vacuously satisfies `HasTransferableInjectionsProperty`. -/
theorem hasTransferableInjectionsProperty_empty :
    HasTransferableInjectionsProperty (∅ : Set (Bundled.{w} L.Structure)) :=
  fun _ _ _ h ↦ False.elim h

/-- If `K₁` and `K₂` have the same `L`-isomorphism closure, `HasTransferableInjectionsProperty K₂`
transfers to `HasTransferableInjectionsProperty K₁`. -/
theorem HasTransferableInjectionsProperty.of_forall_exists_equiv
    {K₁ K₂ : Set (Bundled.{w} L.Structure)}
    (h₁₂ : ∀ A ∈ K₁, ∃ A' ∈ K₂, Nonempty (A ≃[L] A'))
    (h₂₁ : ∀ D' ∈ K₂, ∃ D ∈ K₁, Nonempty (D' ≃[L] D))
    (hK₂ : HasTransferableInjectionsProperty K₂) : HasTransferableInjectionsProperty K₁ := by
  intro A B C hA hB hC φB φC
  obtain ⟨A', hA', ⟨iA⟩⟩ := h₁₂ A hA; obtain ⟨B', hB', ⟨iB⟩⟩ := h₁₂ B hB
  obtain ⟨C', hC', ⟨iC⟩⟩ := h₁₂ C hC
  let φB' : A' →[L] B' := (iB.toHom.comp φB).comp iA.symm.toHom
  let φC' : A' ↪[L] C' := (iC.toEmbedding.comp φC).comp iA.symm.toEmbedding
  obtain ⟨D', hD', ψB', ψC', hcomm'⟩ := hK₂ hA' hB' hC' φB' φC'
  obtain ⟨D, hD, ⟨iD⟩⟩ := h₂₁ D' hD'
  refine ⟨D, hD, (iD.toEmbedding.comp ψB').comp iB.toEmbedding,
    (iD.toHom.comp ψC').comp iC.toHom, _root_.FirstOrder.Language.Hom.ext fun x ↦ ?_⟩
  simpa [φB', φC', iA.symm_apply_apply] using congrArg iD (DFunLike.congr_fun hcomm' (iA x))

/-- Two classes with the same `L`-isomorphism closure agree on
`HasTransferableInjectionsProperty`. -/
theorem hasTransferableInjectionsProperty_congr_equiv {K₁ K₂ : Set (Bundled.{w} L.Structure)}
    (h₁₂ : ∀ A ∈ K₁, ∃ A' ∈ K₂, Nonempty (A ≃[L] A'))
    (h₂₁ : ∀ A' ∈ K₂, ∃ A ∈ K₁, Nonempty (A' ≃[L] A)) :
    HasTransferableInjectionsProperty K₁ ↔ HasTransferableInjectionsProperty K₂ :=
  ⟨fun h ↦ h.of_forall_exists_equiv h₂₁ h₁₂, fun h ↦ h.of_forall_exists_equiv h₁₂ h₂₁⟩

end APAndTIP

/-! ### Bacsich's Equivalence Theorem (`TIP ↔ CEP ∧ AP`) -/

section Bacsich
variable {L : Language.{u, v}}

/-- For any class `V` closed under binary direct products, `HasTransferableInjectionsProperty V`
implies `HasAmalgamationProperty V` (over an arbitrary first-order language `L`). -/
theorem HasTransferableInjectionsProperty.hasAmalgamationProperty
    {V : Set (Bundled.{w} L.Structure)}
    (hProd : ∀ A ∈ V, ∀ B ∈ V, Bundled.of (c := L.Structure) (A × B) ∈ V)
    (hTIP : HasTransferableInjectionsProperty V) : HasAmalgamationProperty V := by
  intro A B C hA hB hC φB φC
  obtain ⟨D₁, hD₁, ψ₁, χ₁, hcomm₁⟩ := hTIP hA hB hC φB.toHom φC
  obtain ⟨D₂, hD₂, χ₂, ψ₂, hcomm₂⟩ := hTIP hA hC hB φC.toHom φB
  exact ⟨Bundled.of (c := L.Structure) (D₁ × D₂), hProd D₁ hD₁ D₂ hD₂,
    Embedding.prodRight ψ₁ ψ₂, Embedding.prodLeft χ₁ χ₂,
    _root_.FirstOrder.Language.Hom.ext fun x ↦
      Prod.ext (DFunLike.congr_fun hcomm₁ x) (DFunLike.congr_fun hcomm₂ x).symm⟩

/-- For any class `V` closed under congruence quotients, `HasTransferableInjectionsProperty V`
implies `HasClassCEP V` (over an arbitrary first-order language `L`). -/
theorem HasTransferableInjectionsProperty.hasClassCEP
    {V : Set (Bundled.{w} L.Structure)}
    (hH : ∀ A ∈ V, ∀ θ : L.Congruence A, Bundled.of (c := L.Structure) θ.Quotient ∈ V)
    (hTIP : HasTransferableInjectionsProperty V) : HasClassCEP V := by
  intro A B hA hB e θ
  obtain ⟨D, _, ψB, ψC, hcomm⟩ := hTIP hA (hH A hA θ) hB θ.quotMk e
  refine ⟨_root_.FirstOrder.Language.Congruence.ker ψC,
    _root_.FirstOrder.Language.Congruence.ext fun x y ↦ ?_⟩
  have hx : ψB (θ.quotMk x) = ψC (e x) := DFunLike.congr_fun hcomm x
  have hy : ψB (θ.quotMk y) = ψC (e y) := DFunLike.congr_fun hcomm y
  change ψC (e x) = ψC (e y) ↔ θ x y
  rw [← hx, ← hy, ψB.injective.eq_iff, _root_.FirstOrder.Language.Congruence.quotMk_eq_iff]

/-- Over an algebraic language `L`, for any class `V` closed under congruence quotients,
`HasClassCEP V` and `HasAmalgamationProperty V` jointly imply
`HasTransferableInjectionsProperty V`. -/
theorem hasTransferableInjectionsProperty_of_cep_of_ap [L.IsAlgebraic]
    {V : Set (Bundled.{w} L.Structure)}
    (hH : ∀ A ∈ V, ∀ θ : L.Congruence A, Bundled.of (c := L.Structure) θ.Quotient ∈ V)
    (hCEP : HasClassCEP V) (hAP : HasAmalgamationProperty V) :
    HasTransferableInjectionsProperty V := by
  intro A B C hA hB hC φB φC
  let θ : L.Congruence A := _root_.FirstOrder.Language.Congruence.ker φB
  let Q : Bundled.{w} L.Structure := Bundled.of (c := L.Structure) θ.Quotient
  let eB : Q ↪[L] B := _root_.FirstOrder.Language.Congruence.kerLiftEmbedding φB
  obtain ⟨Φ, hΦ⟩ := hCEP hA hC φC θ
  let C' : Bundled.{w} L.Structure := Bundled.of (c := L.Structure) Φ.Quotient
  let g : A →[L] C' := Φ.quotMk.comp φC.toHom
  have hker : _root_.FirstOrder.Language.Congruence.ker g = θ :=
    _root_.FirstOrder.Language.Congruence.ext fun x y ↦
      (_root_.FirstOrder.Language.Congruence.quotMk_eq_iff (c := Φ)).trans
        (_root_.FirstOrder.Language.Congruence.ext_iff.mp hΦ x y)
  let eC : Q ↪[L] C' := _root_.FirstOrder.Language.Embedding.ofInjective
    ((_root_.FirstOrder.Language.Congruence.injective_lift_iff hker.ge).mpr hker.symm)
  obtain ⟨D, hD, ψB, hC_emb, hcomm⟩ := hAP (hH A hA θ) hB (hH C hC Φ) eB eC
  refine ⟨D, hD, ψB, hC_emb.toHom.comp Φ.quotMk, _root_.FirstOrder.Language.Hom.ext fun x ↦ ?_⟩
  have hq : ψB (eB (θ.quotMk x)) = hC_emb (eC (θ.quotMk x)) :=
    DFunLike.congr_fun hcomm (θ.quotMk x)
  have heB : eB (θ.quotMk x) = φB x :=
    _root_.FirstOrder.Language.Congruence.kerLiftEmbedding_quotMk φB x
  have heC : eC (θ.quotMk x) = Φ.quotMk (φC x) :=
    _root_.FirstOrder.Language.Congruence.lift_quotMk θ g hker.ge x
  change ψB (φB x) = hC_emb (Φ.quotMk (φC x))
  rwa [← heB, ← heC]

/-- **Bacsich's Equivalence Theorem**: over an algebraic first-order language `L`, for any class
`V` of bundled `L`-structures closed under congruence quotients and binary direct products, `V` has
the Transferable Injections Property (`TIP`) if and only if `V` has both the Congruence Extension
Property (`CEP`) and the Amalgamation Property (`AP`). -/
theorem hasTransferableInjectionsProperty_iff_of_closed [L.IsAlgebraic]
    {V : Set (Bundled.{w} L.Structure)}
    (hH : ∀ A ∈ V, ∀ θ : L.Congruence A, Bundled.of (c := L.Structure) θ.Quotient ∈ V)
    (hProd : ∀ A ∈ V, ∀ B ∈ V, Bundled.of (c := L.Structure) (A × B) ∈ V) :
    HasTransferableInjectionsProperty V ↔
      HasClassCEP V ∧ HasAmalgamationProperty V :=
  ⟨fun h ↦ ⟨h.hasClassCEP hH, h.hasAmalgamationProperty hProd⟩,
   fun ⟨hCEP, hAP⟩ ↦ hasTransferableInjectionsProperty_of_cep_of_ap hH hCEP hAP⟩

/-- **Bacsich's Equivalence for Equational Varieties**: over an algebraic language `L`, an
equational variety `V` satisfies `TIP` if and only if `V` satisfies `CEP` and `AP`. -/
theorem IsEquationalVariety.hasTransferableInjectionsProperty_iff [L.IsAlgebraic]
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V) :
    HasTransferableInjectionsProperty V ↔
      HasClassCEP V ∧ HasAmalgamationProperty V := by
  rcases hV with ⟨E, rfl⟩
  exact hasTransferableInjectionsProperty_iff_of_closed
    (fun _ hA θ ↦ mem_modelsFinEquations_iff.mpr fun e he ↦
      SatisfiesEquation.of_surjective θ.quotMk θ.quotMk_surjective
        (mem_modelsFinEquations_iff.mp hA e he))
    (fun _ hA _ hB ↦ mem_modelsFinEquations_iff.mpr fun e he ↦
      SatisfiesEquation.prod (mem_modelsFinEquations_iff.mp hA e he)
        (mem_modelsFinEquations_iff.mp hB e he))

/-- **Bacsich's Equivalence for `FirstOrder.Language.Variety`**: over an algebraic language `L`,
for any `V : L.Variety`, its model class `modelsFinEquations V.equations` in any universe `w`
satisfies `TIP` if and only if it satisfies `CEP` and `AP`. -/
theorem Variety.hasTransferableInjectionsProperty_modelsFinEquations_iff [L.IsAlgebraic]
    (V : L.Variety) :
    HasTransferableInjectionsProperty (modelsFinEquations.{u, v, w} V.equations) ↔
      HasClassCEP (modelsFinEquations.{u, v, w} V.equations) ∧
        HasAmalgamationProperty (modelsFinEquations.{u, v, w} V.equations) :=
  IsEquationalVariety.hasTransferableInjectionsProperty_iff
    (isEquationalVariety_modelsFinEquations V.equations)

end Bacsich

/-! ### Extensible Structures (`IsExtensibleStructure`) -/

section Extensible
variable {L : Language.{u, v}}

/-- An `L`-structure `A` is *extensible* if every `L`-isomorphism `φ : S₁ ≃[L] S₂` between
nontrivial `L`-substructures of `A` extends to an ambient `L`-automorphism `ψ : A ≃[L] A`. -/
@[expose] def IsExtensibleStructure (L : Language.{u, v}) (A : Type w) [L.Structure A] : Prop :=
  ∀ (S₁ S₂ : L.Substructure A), Nontrivial S₁ → Nontrivial S₂ →
    ∀ φ : S₁ ≃[L] S₂, ∃ ψ : A ≃[L] A, ∀ x : S₁, ψ x.1 = (φ x).1

/-- Definitional equality for `IsExtensibleStructure`. -/
theorem isExtensibleStructure_def (L : Language.{u, v}) (A : Type w) [L.Structure A] :
    IsExtensibleStructure L A =
      (∀ (S₁ S₂ : L.Substructure A), Nontrivial S₁ → Nontrivial S₂ →
        ∀ φ : S₁ ≃[L] S₂, ∃ ψ : A ≃[L] A, ∀ x : S₁, ψ x.1 = (φ x).1) := rfl

/-- Unfolding characterization of `IsExtensibleStructure`. -/
@[grind =] theorem isExtensibleStructure_iff {A : Type w} [L.Structure A] :
    IsExtensibleStructure L A ↔
      ∀ (S₁ S₂ : L.Substructure A), Nontrivial S₁ → Nontrivial S₂ →
        ∀ φ : S₁ ≃[L] S₂, ∃ ψ : A ≃[L] A, ∀ x : S₁, ψ x.1 = (φ x).1 := Iff.rfl

private theorem isExtensibleStructure_of_equiv {M : Type w} {N : Type w'} [L.Structure M]
    [L.Structure N] (e : M ≃[L] N) (hM : IsExtensibleStructure L M) :
    IsExtensibleStructure L N := by
  intro S₁ S₂ h₁ h₂ φ
  let e₁ : S₁.comap e.toHom ≃[L] S₁ := Substructure.comapEquiv e S₁
  let e₂ : S₂.comap e.toHom ≃[L] S₂ := Substructure.comapEquiv e S₂
  obtain ⟨ψ', hψ'⟩ := hM (S₁.comap e.toHom) (S₂.comap e.toHom)
    (e₁.toEquiv.nontrivial_congr.mpr h₁) (e₂.toEquiv.nontrivial_congr.mpr h₂)
    ((e₂.symm.comp φ).comp e₁)
  refine ⟨(e.comp ψ').comp e.symm, fun y ↦ ?_⟩
  have hy := hψ' (e₁.symm y)
  change e (ψ' (e.symm y.1)) = (φ y).1
  have harg : e.symm y.1 = (e₁.symm y).1 := rfl
  rw [harg, hy]; simp [e₁, e₂]

/-- Extensibility of `L`-structures is invariant under `L`-isomorphism. -/
theorem Equiv.isExtensibleStructure_iff {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) : IsExtensibleStructure L M ↔ IsExtensibleStructure L N :=
  ⟨isExtensibleStructure_of_equiv e, isExtensibleStructure_of_equiv e.symm⟩

/-- Every subsingleton `L`-structure is vacuously extensible. -/
theorem isExtensibleStructure_of_subsingleton (L : Language.{u, v}) (A : Type w) [L.Structure A]
    [Subsingleton A] : IsExtensibleStructure L A :=
  fun S₁ _ _ _ _ ↦ False.elim (false_of_nontrivial_of_subsingleton S₁)

/-- Any `L`-structure `A` having no proper nontrivial `L`-substructures
(`∀ S, Nontrivial S → S = ⊤`) is automatically extensible. -/
theorem isExtensibleStructure_of_forall_nontrivial_eq_top {A : Type w} [L.Structure A]
    (hA : ∀ S : L.Substructure A, Nontrivial S → S = ⊤) :
    IsExtensibleStructure L A := by
  intro S₁ S₂ h₁ h₂ φ
  have hS₁ : S₁ = ⊤ := hA S₁ h₁; have hS₂ : S₂ = ⊤ := hA S₂ h₂; subst hS₁; subst hS₂
  refine ⟨_root_.FirstOrder.Language.Substructure.topEquiv.comp
    (φ.comp _root_.FirstOrder.Language.Substructure.topEquiv.symm), fun x ↦ ?_⟩
  have hx : _root_.FirstOrder.Language.Substructure.topEquiv.symm x.1 = x := Subtype.ext rfl
  change _root_.FirstOrder.Language.Substructure.topEquiv
    (φ (_root_.FirstOrder.Language.Substructure.topEquiv.symm x.1)) = (φ x).1
  rw [hx]; rfl

end Extensible

/-! ### Positive and Negative Separation Witnesses -/

section EmptyLanguageWitnesses

/-- Over `Language.empty`, `Set.univ` satisfies `HasClassCEP`. -/
theorem hasClassCEP_univ_empty :
    HasClassCEP (Set.univ : Set (Bundled.{w} Language.empty.Structure)) := by
  intro A B _ _ e θ
  refine ⟨{
    toSetoid := {
      r := fun x y ↦ x = y ∨ ∃ a₁ a₂ : A, e a₁ = x ∧ e a₂ = y ∧ θ a₁ a₂
      iseqv := {
        refl := fun _ ↦ .inl rfl
        symm := by
          rintro _ _ (rfl | ⟨a₁, a₂, rfl, rfl, h⟩)
          · exact .inl rfl
          · exact .inr ⟨a₂, a₁, rfl, rfl, θ.symm h⟩
        trans := by
          rintro _ _ _ (rfl | ⟨a₁, a₂, rfl, h₂, h₁₂⟩) (rfl | ⟨b₁, b₂, hb₁, rfl, h₂₃⟩)
          · exact .inl rfl
          · exact .inr ⟨b₁, b₂, hb₁, rfl, h₂₃⟩
          · exact .inr ⟨a₁, a₂, rfl, h₂, h₁₂⟩
          · exact .inr ⟨a₁, b₂, rfl, rfl, θ.trans h₁₂ (e.injective (h₂.trans hb₁.symm) ▸ h₂₃)⟩ } }
    fun_equiv' := fun {_} f ↦ Empty.elim f },
    _root_.FirstOrder.Language.Congruence.ext fun u v ↦ ?_⟩
  change (e u = e v ∨ ∃ a₁ a₂ : A, e a₁ = e u ∧ e a₂ = e v ∧ θ a₁ a₂) ↔ θ u v
  refine ⟨?_, fun huv ↦ .inr ⟨u, v, rfl, rfl, huv⟩⟩
  rintro (hEq | ⟨a₁, a₂, hu, hv, hθ⟩)
  · exact e.injective hEq ▸ θ.refl u
  · exact e.injective hu ▸ e.injective hv ▸ hθ

/-- Over `Language.empty`, `Set.univ` satisfies `HasAmalgamationProperty`. -/
theorem hasAmalgamationProperty_univ_empty :
    HasAmalgamationProperty (Set.univ : Set (Bundled.{w} Language.empty.Structure)) := by
  intro A B C _ _ _ φB φC
  classical
  let DType : Type w := B ⊕ {c : C // c ∉ Set.range φC}
  let _ : Language.empty.Structure DType := ⟨fun f ↦ Empty.elim f, fun r ↦ Empty.elim r⟩
  let D : Bundled.{w} Language.empty.Structure := Bundled.of (c := Language.empty.Structure) DType
  let ψB : B ↪[Language.empty] D :=
    ⟨⟨Sum.inl, Sum.inl_injective⟩, fun f ↦ Empty.elim f, fun r ↦ Empty.elim r⟩
  let fC : C → DType := fun c ↦
    if hc : c ∈ Set.range φC then Sum.inl (φB hc.choose) else Sum.inr ⟨c, hc⟩
  have hfC : Function.Injective fC := by
    intro c₁ c₂ hEq; simp only [fC] at hEq; split_ifs at hEq with h₁ h₂
    · exact h₁.choose_spec.symm.trans
        ((congrArg φC (φB.injective (Sum.inl.inj hEq))).trans h₂.choose_spec)
    · exact congrArg Subtype.val (Sum.inr.inj hEq)
  let ψC : C ↪[Language.empty] D := ⟨⟨fC, hfC⟩, fun f ↦ Empty.elim f, fun r ↦ Empty.elim r⟩
  refine ⟨D, Set.mem_univ D, ψB, ψC, _root_.FirstOrder.Language.Hom.ext fun a ↦ ?_⟩
  change Sum.inl (φB a) = fC (φC a); dsimp only [fC]; split_ifs with h
  · exact congrArg (fun u ↦ Sum.inl (φB u)) (φC.injective h.choose_spec).symm
  · exact absurd ⟨a, rfl⟩ h

/-- Over `Language.empty`, the equational variety `Set.univ` satisfies
`HasTransferableInjectionsProperty` (by Bacsich's Equivalence Theorem). -/
theorem hasTransferableInjectionsProperty_univ_empty :
    HasTransferableInjectionsProperty (Set.univ : Set (Bundled.{w} Language.empty.Structure)) :=
  (IsEquationalVariety.hasTransferableInjectionsProperty_iff isEquationalVariety_univ).mpr
    ⟨hasClassCEP_univ_empty, hasAmalgamationProperty_univ_empty⟩

end EmptyLanguageWitnesses

section RingWitnesses

/-- Local `CompatibleRing` instance on `ZMod n`, avoiding product/pi diamond overlap. -/
@[instance_reducible]
local instance instAmalgCompatibleRingZMod (n : ℕ) :
    _root_.FirstOrder.Ring.CompatibleRing (ZMod n) :=
  _root_.FirstOrder.Ring.compatibleRingOfRing (ZMod n)

/-- Local `CompatibleRing` instance on `2 × 2` matrices over `ZMod n`. -/
@[instance_reducible]
local instance instAmalgCompatibleRingMatrixZMod (n : ℕ) :
    _root_.FirstOrder.Ring.CompatibleRing (Matrix (Fin 2) (Fin 2) (ZMod n)) :=
  _root_.FirstOrder.Ring.compatibleRingOfRing (Matrix (Fin 2) (Fin 2) (ZMod n))

/-- Every `Language.ring`-substructure of `ZMod 2` equals `⊤`. -/
theorem zmod2_substructure_eq_top (S : Language.ring.Substructure (ZMod 2)) : S = ⊤ := by
  ext x; simp only [_root_.FirstOrder.Language.Substructure.mem_top, iff_true]; fin_cases x
  · exact S.fun_mem _root_.FirstOrder.Ring.zeroFunc Fin.elim0 fun i ↦ i.elim0
  · exact S.fun_mem _root_.FirstOrder.Ring.oneFunc Fin.elim0 fun i ↦ i.elim0

/-- **Positive extensibility witness**: `ZMod 2` over `Language.ring` is extensible. -/
theorem zmod2_isExtensibleStructure : IsExtensibleStructure Language.ring (ZMod 2) :=
  isExtensibleStructure_of_forall_nontrivial_eq_top fun S _ ↦ zmod2_substructure_eq_top S

/-- **Positive substructure `CEP` witness**: `ZMod 2` over `Language.ring` satisfies
`HasSubstructureCEP`. -/
theorem zmod2_hasSubstructureCEP : HasSubstructureCEP Language.ring (ZMod 2) := by
  rw [IsSimpleStructure.hasSubstructureCEP_iff_forall_isSimpleStructure zmod2_isSimpleStructure]
  intro S _; have hS : S = ⊤ := zmod2_substructure_eq_top S; subst hS
  exact _root_.FirstOrder.Language.Substructure.topEquiv.symm.isSimpleStructure_iff.mp
    zmod2_isSimpleStructure

private def fin3Sub₁ : Language.ring.Substructure (Fin 3 → ZMod 2) where
  carrier := {x | x 1 = x 2}
  fun_mem {_} f v hv := by
    cases f
    · exact congrArg₂ (· + ·) (hv 0) (hv 1)
    · exact congrArg₂ (· * ·) (hv 0) (hv 1)
    · exact congrArg Neg.neg (hv 0)
    · rfl
    · rfl

private def fin3Sub₂ : Language.ring.Substructure (Fin 3 → ZMod 2) where
  carrier := {x | x 0 = x 1}
  fun_mem {_} f v hv := by
    cases f
    · exact congrArg₂ (· + ·) (hv 0) (hv 1)
    · exact congrArg₂ (· * ·) (hv 0) (hv 1)
    · exact congrArg Neg.neg (hv 0)
    · rfl
    · rfl

private def fin3SubEquiv : fin3Sub₁ ≃[Language.ring] fin3Sub₂ where
  toFun x := ⟨![x.1 0, x.1 0, x.1 1], rfl⟩
  invFun y := ⟨![y.1 0, y.1 2, y.1 2], rfl⟩
  left_inv x := Subtype.ext <| funext fun | 0 => rfl | 1 => rfl | 2 => x.2
  right_inv y := Subtype.ext <| funext fun | 0 => rfl | 1 => y.2 | 2 => rfl
  map_fun' {_} f _ := Subtype.ext <| funext fun i ↦ by cases f <;> fin_cases i <;> rfl
  map_rel' {_} r := Empty.elim r

/-- **Negative extensibility witness**: the `8`-element Boolean ring `Fin 3 → ZMod 2` over
`Language.ring` is not extensible (`![1, 0, 0] ↦ ![1, 1, 0]` between `4`-element subrings cannot
extend to a ring automorphism). -/
theorem not_fin3_zmod2_isExtensibleStructure :
    ¬ IsExtensibleStructure Language.ring (Fin 3 → ZMod 2) := by
  intro hext
  let e₀ : fin3Sub₁ := ⟨![1, 0, 0], rfl⟩
  have hnt₁ : Nontrivial fin3Sub₁ :=
    ⟨⟨e₀, ⟨![0, 0, 0], rfl⟩, fun h ↦ by
      have h0 := congr_fun (congrArg Subtype.val h) 0; revert h0; decide⟩⟩
  obtain ⟨ψ, hψ⟩ := hext fin3Sub₁ fin3Sub₂ hnt₁
    (fin3SubEquiv.toEquiv.nontrivial_congr.mp hnt₁) fin3SubEquiv
  have hψe : ψ ![1, 0, 0] = ![1, 1, 0] := hψ e₀
  have hψ0 : ψ 0 = 0 := ψ.map_fun _root_.FirstOrder.Ring.zeroFunc Fin.elim0
  have hψmul : ∀ a b : Fin 3 → ZMod 2, ψ (a * b) = ψ a * ψ b :=
    fun a b ↦ ψ.map_fun _root_.FirstOrder.Ring.mulFunc ![a, b]
  let u : Fin 3 → ZMod 2 := ![1, 0, 0]
  let x : Fin 3 → ZMod 2 := ψ.symm u
  have hex : u * x = 0 ∨ u * x = u := by
    match hx0 : x 0 with
    | 0 => refine .inl (funext fun i ↦ ?_); fin_cases i <;> [
        (change (1 : ZMod 2) * x 0 = 0; rw [hx0]; decide);
        (change (0 : ZMod 2) * x 1 = 0; simp); (change (0 : ZMod 2) * x 2 = 0; simp)]
    | 1 => refine .inr (funext fun i ↦ ?_); fin_cases i <;> [
        (change (1 : ZMod 2) * x 0 = 1; rw [hx0]; decide);
        (change (0 : ZMod 2) * x 1 = 0; simp); (change (0 : ZMod 2) * x 2 = 0; simp)]
  have hprod : (![1, 1, 0] : Fin 3 → ZMod 2) * u = ψ (u * x) := by
    rw [hψmul, hψe, ψ.apply_symm_apply]
  rcases hex with h0 | hu
  · rw [h0, hψ0] at hprod; have h00 := congr_fun hprod 0; revert h00; decide
  · rw [hu, hψe] at hprod; have h11 := congr_fun hprod 1; revert h11; decide

private def diagMatrixEmbedding :
    ZMod 2 × ZMod 2 ↪[Language.ring] Matrix (Fin 2) (Fin 2) (ZMod 2) where
  toFun p := Matrix.diagonal ![p.1, p.2]
  inj' _ _ hpq := Prod.ext (by simpa using congr_fun (congr_fun hpq 0) 0)
    (by simpa using congr_fun (congr_fun hpq 1) 1)
  map_fun' {_} f v := by
    cases f
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> rfl
    · ext i j; fin_cases i <;> fin_cases j
      · change -(v 0).1 = _; simp
      · simp
      · simp
      · change -(v 0).2 = _; simp
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
  map_rel' {_} r := Empty.elim r

/-- **Negative substructure `CEP` witness**: the `16`-element matrix ring
`Matrix (Fin 2) (Fin 2) (ZMod 2)` over `Language.ring` fails `HasSubstructureCEP` (its diagonal
subring `ZMod 2 × ZMod 2` has a proper nontrivial congruence that cannot extend). -/
theorem not_matrix_zmod2_hasSubstructureCEP :
    ¬ HasSubstructureCEP Language.ring (Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  intro hcep
  let e := diagMatrixEmbedding
  let S : Language.ring.Substructure (Matrix (Fin 2) (Fin 2) (ZMod 2)) := e.toHom.range
  let θ₀ : Language.ring.Congruence (ZMod 2 × ZMod 2) :=
    _root_.FirstOrder.Language.Congruence.ker
      (_root_.FirstOrder.Language.Hom.fst Language.ring (ZMod 2) (ZMod 2))
  obtain ⟨Φ, hΦ⟩ := hcep S ⟨e (0, 0), e.toHom.mem_range_self (0, 0)⟩
    (θ₀.comap e.equivRange.symm.toHom)
  have hcomap : ∀ p q : ZMod 2 × ZMod 2, Φ (e p) (e q) ↔ θ₀ p q := fun p q ↦ by
    simpa [_root_.Equiv.symm_apply_apply] using
      _root_.FirstOrder.Language.Congruence.ext_iff.mp hΦ (e.equivRange p) (e.equivRange q)
  have he0 : e (0, 0) = (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hE₂ : Φ (e (0, 1)) 0 := he0 ▸ (hcomap (0, 1) (0, 0)).mpr rfl
  let P : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![![0, 1], ![1, 0] ]
  have hP₁ : Φ (P * e (0, 1)) (P * 0) :=
    Φ.fun_equiv _root_.FirstOrder.Ring.mulFunc (x := ![P, e (0, 1)]) (y := ![P, 0])
      fun | 0 => Φ.refl P | 1 => hE₂
  have hP₂ : Φ (P * e (0, 1) * P) (P * 0 * P) :=
    Φ.fun_equiv _root_.FirstOrder.Ring.mulFunc (x := ![P * e (0, 1), P]) (y := ![P * 0, P])
      fun | 0 => hP₁ | 1 => Φ.refl P
  have hswap : P * e (0, 1) * P = e (1, 0) := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hzero : P * 0 * P = (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) := by simp
  have hE₁ : Φ (e (1, 0)) 0 := by rwa [hswap, hzero] at hP₂
  have hsum : Φ (e (1, 0) + e (0, 1)) (0 + 0) :=
    Φ.fun_equiv _root_.FirstOrder.Ring.addFunc (x := ![e (1, 0), e (0, 1)]) (y := ![0, 0])
      fun | 0 => hE₁ | 1 => hE₂
  have h11 : e (1, 0) + e (0, 1) = e (1, 1) := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have h00 : (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) + 0 = e (0, 0) := by simp [he0]
  rw [h11, h00] at hsum
  have h10 : (1 : ZMod 2) = 0 := (hcomap (1, 1) (0, 0)).mp hsum
  revert h10; decide

private def uliftCommRingBundled (R : Type) [CommRing R] :
    Bundled.{w} Language.ring.Structure :=
  ⟨ULift.{w} R, (_root_.FirstOrder.Ring.compatibleRingOfRing (ULift.{w} R)).toStructure⟩

private theorem uliftCommRingBundled_mem (R : Type) [CommRing R] :
    uliftCommRingBundled.{w} R ∈ commRingClass.{w} :=
  mem_commRingClass_iff.mpr ⟨(inferInstance : CommRing (ULift.{w} R)), rfl⟩

private def uliftRingHom {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    uliftCommRingBundled.{w} R →[Language.ring] uliftCommRingBundled.{w} S where
  toFun x := ULift.up (f x.down)
  map_fun' {_} op v := ULift.ext <| by
    cases op
    · exact f.map_add (v 0).down (v 1).down
    · exact f.map_mul (v 0).down (v 1).down
    · exact f.map_neg (v 0).down
    · exact f.map_zero
    · exact f.map_one
  map_rel' {_} r := Empty.elim r

private def uliftRingEmbedding {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) :
    uliftCommRingBundled.{w} R ↪[Language.ring] uliftCommRingBundled.{w} S :=
  _root_.FirstOrder.Language.Embedding.ofInjective (f := uliftRingHom.{w} f)
    fun _ _ h ↦ ULift.ext (hf (congrArg ULift.down h))

/-- **Negative `CEP` witness for varieties**: the variety `commRingClass` of commutative rings
fails `HasClassCEP` in every universe `w` (the modulo-`2` congruence on `ℤ` does not extend along
`ℤ ↪ ℚ`). -/
theorem not_hasClassCEP_commRingClass :
    ¬ HasClassCEP commRingClass.{w} := by
  intro hcep
  let e := uliftRingEmbedding.{w} (Int.castRingHom ℚ) Int.cast_injective
  let mod2 := uliftRingHom.{w} (Int.castRingHom (ZMod 2))
  obtain ⟨Φ, hΦ⟩ := hcep (uliftCommRingBundled_mem.{w} ℤ) (uliftCommRingBundled_mem.{w} ℚ)
    e (_root_.FirstOrder.Language.Congruence.ker mod2)
  have h20 : Φ (e (ULift.up 2)) (e (ULift.up 0)) :=
    (_root_.FirstOrder.Language.Congruence.ext_iff.mp hΦ (ULift.up 2) (ULift.up 0)).mpr
      (ULift.ext (by decide : ((2 : ℤ) : ZMod 2) = ((0 : ℤ) : ZMod 2)))
  let half : uliftCommRingBundled.{w} ℚ := ULift.up (2⁻¹ : ℚ)
  have hmul := Φ.fun_equiv _root_.FirstOrder.Ring.mulFunc
    (x := ![half, e (ULift.up 2)]) (y := ![half, e (ULift.up 0)]) fun | 0 => Φ.refl half | 1 => h20
  have h1 : Structure.funMap (L := Language.ring) _root_.FirstOrder.Ring.mulFunc
      ![half, e (ULift.up 2)] = e (ULift.up 1) :=
    ULift.ext (inv_mul_cancel₀ (by decide : (2 : ℚ) ≠ 0))
  have h0 : Structure.funMap (L := Language.ring) _root_.FirstOrder.Ring.mulFunc
      ![half, e (ULift.up 0)] = e (ULift.up 0) := ULift.ext (mul_zero (2⁻¹ : ℚ))
  rw [h1, h0] at hmul
  have h10 : ((1 : ℤ) : ZMod 2) = ((0 : ℤ) : ZMod 2) :=
    congrArg ULift.down
      ((_root_.FirstOrder.Language.Congruence.ext_iff.mp hΦ (ULift.up 1) (ULift.up 0)).mp hmul)
  revert h10; decide

/-- The variety `ringClass` of associative unital rings fails `HasClassCEP`. -/
theorem not_hasClassCEP_ringClass :
    ¬ HasClassCEP ringClass.{w} :=
  fun h ↦ not_hasClassCEP_commRingClass (h.anti commRingClass_subset_ringClass)

/-- **Negative `TIP` witness for varieties**: `commRingClass` fails
`HasTransferableInjectionsProperty`. -/
theorem not_hasTransferableInjectionsProperty_commRingClass :
    ¬ HasTransferableInjectionsProperty commRingClass.{w} := fun h ↦
  not_hasClassCEP_commRingClass
    ((IsEquationalVariety.hasTransferableInjectionsProperty_iff
      isEquationalVariety_commRingClass).mp h).1

/-- `ringClass` fails `HasTransferableInjectionsProperty`. -/
theorem not_hasTransferableInjectionsProperty_ringClass :
    ¬ HasTransferableInjectionsProperty ringClass.{w} := fun h ↦
  not_hasClassCEP_ringClass
    ((IsEquationalVariety.hasTransferableInjectionsProperty_iff
      isEquationalVariety_ringClass).mp h).1

/-- **Negative `AP` witness for varieties**: no class `K` with `commRingClass ⊆ K ⊆ ringClass`
satisfies `HasAmalgamationProperty` (`2 ∈ ℤ` becomes invertible in `ℚ` and annihilates `(0, 1)` in
`ℤ × ZMod 2`). -/
theorem not_hasAmalgamationProperty_of_commRingClass_subset_of_subset_ringClass
    {K : Set (Bundled.{w} Language.ring.Structure)}
    (hcomm : commRingClass.{w} ⊆ K) (hring : K ⊆ ringClass.{w}) :
    ¬ HasAmalgamationProperty K := by
  intro hap
  let φB := uliftRingEmbedding.{w} (Int.castRingHom ℚ) Int.cast_injective
  let fC : ℤ →+* ℤ × ZMod 2 := (RingHom.id ℤ).prod (Int.castRingHom (ZMod 2))
  let φC := uliftRingEmbedding.{w} fC fun _ _ h ↦ congrArg Prod.fst h
  obtain ⟨⟨DCarrier, strD⟩, hDK, ψB, ψC, hcommSq⟩ := hap
    (hcomm (uliftCommRingBundled_mem.{w} ℤ)) (hcomm (uliftCommRingBundled_mem.{w} ℚ))
    (hcomm (uliftCommRingBundled_mem.{w} (ℤ × ZMod 2))) φB φC
  have hmemD := mem_ringClass_iff.mp (hring hDK)
  change ∃ inst : Ring DCarrier,
    (@_root_.FirstOrder.Ring.compatibleRingOfRing DCarrier inst.toAdd inst.toMul inst.toNeg
      inst.toOne inst.toZero).toStructure = strD at hmemD
  obtain ⟨instD, hstrD⟩ := hmemD; subst hstrD
  let _ : Ring DCarrier := instD
  let _ : _root_.FirstOrder.Ring.CompatibleRing DCarrier :=
    @_root_.FirstOrder.Ring.compatibleRingOfRing DCarrier instD.toAdd instD.toMul instD.toNeg
      instD.toOne instD.toZero
  have hmulB : ∀ a b : uliftCommRingBundled.{w} ℚ, ψB a * ψB b =
      ψB (Structure.funMap (L := Language.ring) _root_.FirstOrder.Ring.mulFunc ![a, b]) :=
    fun a b ↦ (ψB.map_fun _root_.FirstOrder.Ring.mulFunc ![a, b]).symm
  have hmulC : ∀ a b : uliftCommRingBundled.{w} (ℤ × ZMod 2), ψC a * ψC b =
      ψC (Structure.funMap (L := Language.ring) _root_.FirstOrder.Ring.mulFunc ![a, b]) :=
    fun a b ↦ (ψC.map_fun _root_.FirstOrder.Ring.mulFunc ![a, b]).symm
  let oneQ : uliftCommRingBundled.{w} ℚ := ULift.up 1
  let half : uliftCommRingBundled.{w} ℚ := ULift.up (2⁻¹ : ℚ)
  let zeroC : uliftCommRingBundled.{w} (ℤ × ZMod 2) := ULift.up (0, 0)
  let z : uliftCommRingBundled.{w} (ℤ × ZMod 2) := ULift.up (0, 1)
  have h1B : ψB oneQ = 1 := ψB.map_fun _root_.FirstOrder.Ring.oneFunc Fin.elim0
  have h0C : ψC zeroC = 0 := ψC.map_fun _root_.FirstOrder.Ring.zeroFunc Fin.elim0
  have h2eq : ψB (φB (ULift.up 2)) = ψC (φC (ULift.up 2)) :=
    DFunLike.congr_fun hcommSq (ULift.up 2)
  have hinv : ψB half * ψB (φB (ULift.up 2)) = 1 := by
    rw [hmulB]
    have hq : Structure.funMap (L := Language.ring) _root_.FirstOrder.Ring.mulFunc
        ![half, φB (ULift.up 2)] = oneQ := ULift.ext (inv_mul_cancel₀ (by decide : (2 : ℚ) ≠ 0))
    rw [hq, h1B]
  have hann : ψC (φC (ULift.up 2)) * ψC z = 0 := by
    rw [hmulC]
    have hc : Structure.funMap (L := Language.ring) _root_.FirstOrder.Ring.mulFunc
        ![φC (ULift.up 2), z] = zeroC := ULift.ext (Prod.ext (by decide) (by decide))
    rw [hc, h0C]
  have hz0 : ψC z = ψC zeroC := by
    calc
      ψC z = 1 * ψC z := (one_mul _).symm
      _ = (ψB half * ψB (φB (ULift.up 2))) * ψC z := by rw [hinv]
      _ = ψB half * (ψC (φC (ULift.up 2)) * ψC z) := by rw [h2eq, mul_assoc]
      _ = 0 := by rw [hann, mul_zero]
      _ = ψC zeroC := h0C.symm
  have h10 : (1 : ZMod 2) = 0 := congrArg Prod.snd (congrArg ULift.down (ψC.injective hz0))
  revert h10; decide

/-- The variety `commRingClass` of commutative rings fails `HasAmalgamationProperty`. -/
theorem not_hasAmalgamationProperty_commRingClass :
    ¬ HasAmalgamationProperty commRingClass.{w} :=
  not_hasAmalgamationProperty_of_commRingClass_subset_of_subset_ringClass
    Set.Subset.rfl commRingClass_subset_ringClass

/-- The variety `ringClass` of associative unital rings fails `HasAmalgamationProperty`. -/
theorem not_hasAmalgamationProperty_ringClass :
    ¬ HasAmalgamationProperty ringClass.{w} :=
  not_hasAmalgamationProperty_of_commRingClass_subset_of_subset_ringClass
    commRingClass_subset_ringClass Set.Subset.rfl

end RingWitnesses

end PaperLib.FirstOrder.Language
