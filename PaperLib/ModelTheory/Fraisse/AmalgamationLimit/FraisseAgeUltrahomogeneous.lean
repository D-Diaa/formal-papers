/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.ModelTheory.Fraisse
public import Mathlib.ModelTheory.Graph
public import Mathlib.ModelTheory.Order
public import PaperLib.Combinatorics.SimpleGraph.RadoGraph
public import PaperLib.ModelTheory.BackAndForth.Fraisse
public import PaperLib.ModelTheory.LinearOrder.StrictOrder
public import TauCeti.Combinatorics.SimpleGraph.ExtensionProperty
public import TauCeti.ModelTheory.BackAndForth.AtomicType
public import TauCeti.ModelTheory.BackAndForth.PotentialIso
public import TauCeti.ModelTheory.Scott.Rank

import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic
import TauCeti.ModelTheory.BackAndForth.Countable
import TauCeti.ModelTheory.BackAndForth.ExtensionPair
import TauCeti.ModelTheory.BackAndForth.Graph
import TauCeti.ModelTheory.BackAndForth.Presentation
import TauCeti.ModelTheory.PartialEquiv
import TauCeti.ModelTheory.Scott.RandomGraph

/-!
# Fraïssé Classes, Amalgamation Limits, and Ultrahomogeneous Structures

Unified API under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. **Predicates & Age Theory**: `HasHereditaryProperty`, `HasJointEmbedding`,
   `HasAmalgamationProperty`, `IsFraisseClass`, `IsIsoClosed`, `IsUltrahomogeneous`, monotonicity,
   cofinality, isomorphism invariance, AP ⇒ JEP without constants, and extension-pair / atomic-type
   orbit characterizations.
2. **Fraïssé's Theorem**: `fraisse_existsUnique_limit`, uniqueness, countable universality,
   back-and-forth equivalence, potential isomorphism, and internal Scott rank `1`.
3. **Cantor's DLO & Rado's Random Graph**: direct HP/JEP/AP proofs for finite linear orders and
   finite simple graphs, Fraïssé limits `(ℚ, ≤)`, `(ℚ, <)`, `TauCeti.radoGraph`, and
   `SimpleGraph.radoPrimesGraph`.
4. **Witnesses & Separations**: positive limits (`ℕ`, `ℚ`, `TauCeti.radoGraph`) and separations
   (`PathThreeVertex`, `(ℕ, ≤)`, and `constBoolUniformClass`).
-/

public section

namespace PaperLib.ModelTheory.UltraproductFraisse

universe u v w w' w₁ w₂

open CategoryTheory FirstOrder
open FirstOrder.Language FirstOrder.Language.Structure FirstOrder.Language.Substructure

/-! ### 1. Fraïssé Class Predicates, Monotonicity, Isomorphism Closure, and Age Theory -/

section Predicates

variable {L : Language.{u, v}}

/-- Class `K` has HP: every finitely generated structure embedding into a member lies in `K`. -/
def HasHereditaryProperty (L : Language.{u, v}) (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∀ M : Bundled.{w} L.Structure, M ∈ K → L.age M ⊆ K

/-- Definitional unfolding of `HasHereditaryProperty`. -/
theorem hasHereditaryProperty_def (L : Language.{u, v}) (K : Set (Bundled.{w} L.Structure)) :
    HasHereditaryProperty L K = (∀ M : Bundled.{w} L.Structure, M ∈ K → L.age M ⊆ K) := by
  unfold HasHereditaryProperty; rfl

/-- Equivalence between `HasHereditaryProperty` and `FirstOrder.Language.Hereditary`. -/
theorem hasHereditaryProperty_iff_hereditary (L : Language.{u, v})
    (K : Set (Bundled.{w} L.Structure)) : HasHereditaryProperty L K ↔ Language.Hereditary K :=
  Iff.rfl

/-- Explicit embedding characterization of `HasHereditaryProperty`. -/
theorem hasHereditaryProperty_iff (L : Language.{u, v}) (K : Set (Bundled.{w} L.Structure)) :
    HasHereditaryProperty L K ↔ ∀ ⦃M N : Bundled.{w} L.Structure⦄,
      M ∈ K → Structure.FG L N → Nonempty (N ↪[L] M) → N ∈ K :=
  ⟨fun h _ _ hM hNfg hNemb ↦ h _ hM ⟨hNfg, hNemb⟩, fun h _ hM _ hN ↦ h hM hN.1 hN.2⟩

/-- Class `K` satisfies the joint embedding property (JEP). -/
def HasJointEmbedding (L : Language.{u, v}) (K : Set (Bundled.{w} L.Structure)) : Prop :=
  Language.JointEmbedding K

/-- Definitional unfolding of `HasJointEmbedding`. -/
theorem hasJointEmbedding_def (L : Language.{u, v}) (K : Set (Bundled.{w} L.Structure)) :
    HasJointEmbedding L K = Language.JointEmbedding K := by unfold HasJointEmbedding; rfl

/-- Equivalence between `HasJointEmbedding` and `FirstOrder.Language.JointEmbedding`. -/
theorem hasJointEmbedding_iff_jointEmbedding (L : Language.{u, v})
    (K : Set (Bundled.{w} L.Structure)) : HasJointEmbedding L K ↔ Language.JointEmbedding K :=
  Iff.rfl

/-- Explicit embedding characterization of `HasJointEmbedding`. -/
theorem hasJointEmbedding_iff (L : Language.{u, v}) (K : Set (Bundled.{w} L.Structure)) :
    HasJointEmbedding L K ↔ ∀ ⦃M N : Bundled.{w} L.Structure⦄,
      M ∈ K → N ∈ K → ∃ P ∈ K, Nonempty (M ↪[L] P) ∧ Nonempty (N ↪[L] P) :=
  ⟨fun h M N hM hN ↦ h M hM N hN, fun h _ hM _ hN ↦ h hM hN⟩

/-- Class `K` satisfies the amalgamation property (AP). -/
def HasAmalgamationProperty (L : Language.{u, v}) (K : Set (Bundled.{w} L.Structure)) : Prop :=
  Language.Amalgamation K

/-- Definitional unfolding of `HasAmalgamationProperty`. -/
theorem hasAmalgamationProperty_def (L : Language.{u, v}) (K : Set (Bundled.{w} L.Structure)) :
    HasAmalgamationProperty L K = Language.Amalgamation K := by unfold HasAmalgamationProperty; rfl

/-- Equivalence between `HasAmalgamationProperty` and `FirstOrder.Language.Amalgamation`. -/
theorem hasAmalgamationProperty_iff_amalgamation (L : Language.{u, v})
    (K : Set (Bundled.{w} L.Structure)) :
    HasAmalgamationProperty L K ↔ Language.Amalgamation K := Iff.rfl

/-- Explicit commuting-square characterization of `HasAmalgamationProperty`. -/
theorem hasAmalgamationProperty_iff (L : Language.{u, v}) (K : Set (Bundled.{w} L.Structure)) :
    HasAmalgamationProperty L K ↔
      ∀ (M N P : Bundled.{w} L.Structure) (MN : M ↪[L] N) (MP : M ↪[L] P),
        M ∈ K → N ∈ K → P ∈ K →
        ∃ (Q : Bundled.{w} L.Structure) (NQ : N ↪[L] Q) (PQ : P ↪[L] Q),
          Q ∈ K ∧ NQ.comp MN = PQ.comp MP := Iff.rfl

/-- Class `K` is a Fraïssé class (nonempty, FG, essentially countable, HP, JEP, AP). -/
def IsFraisseClass (L : Language.{u, v}) (K : Set (Bundled.{w} L.Structure)) : Prop :=
  K.Nonempty ∧ (∀ M : Bundled.{w} L.Structure, M ∈ K → Structure.FG L M) ∧
    (Quotient.mk' '' K).Countable ∧ HasHereditaryProperty L K ∧
    HasJointEmbedding L K ∧ HasAmalgamationProperty L K

/-- Definitional unfolding of `IsFraisseClass`. -/
theorem isFraisseClass_def (L : Language.{u, v}) (K : Set (Bundled.{w} L.Structure)) :
    IsFraisseClass L K = (K.Nonempty ∧
      (∀ M : Bundled.{w} L.Structure, M ∈ K → Structure.FG L M) ∧
      (Quotient.mk' '' K).Countable ∧ HasHereditaryProperty L K ∧
      HasJointEmbedding L K ∧ HasAmalgamationProperty L K) := by unfold IsFraisseClass; rfl

/-- Expanded characterization of `IsFraisseClass`. -/
theorem isFraisseClass_iff (L : Language.{u, v}) (K : Set (Bundled.{w} L.Structure)) :
    IsFraisseClass L K ↔ K.Nonempty ∧
      (∀ M : Bundled.{w} L.Structure, M ∈ K → Structure.FG L M) ∧
      (Quotient.mk' '' K).Countable ∧ HasHereditaryProperty L K ∧
      HasJointEmbedding L K ∧ HasAmalgamationProperty L K := Iff.rfl

/-- Equivalence between `IsFraisseClass L K` and `FirstOrder.Language.IsFraisse K`. -/
theorem isFraisseClass_iff_isFraisse (L : Language.{u, v}) (K : Set (Bundled.{w} L.Structure)) :
    IsFraisseClass L K ↔ Language.IsFraisse K :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩,
   fun h ↦ ⟨h.is_nonempty, h.FG, h.is_essentially_countable, h.hereditary, h.jointEmbedding,
     h.amalgamation⟩⟩

/-- Structure `M` is ultrahomogeneous if FG substructure embeddings extend to `M ≃[L] M`. -/
def IsUltrahomogeneous (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  Language.IsUltrahomogeneous L M

/-- Definitional unfolding of `IsUltrahomogeneous`. -/
theorem isUltrahomogeneous_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsUltrahomogeneous L M = Language.IsUltrahomogeneous L M := by unfold IsUltrahomogeneous; rfl

/-- Equivalence between `IsUltrahomogeneous L M` and `FirstOrder.Language.IsUltrahomogeneous`. -/
theorem isUltrahomogeneous_iff_lang (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsUltrahomogeneous L M ↔ Language.IsUltrahomogeneous L M := Iff.rfl

/-- Explicit substructure-embedding characterization of `IsUltrahomogeneous`. -/
theorem isUltrahomogeneous_iff (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsUltrahomogeneous L M ↔ ∀ (S : L.Substructure M) (_ : S.FG) (f : S ↪[L] M),
      ∃ g : M ≃[L] M, f = g.toEmbedding.comp S.subtype := Iff.rfl

/-- Class `K` of bundled `L`-structures is closed under `L`-isomorphism. -/
def IsIsoClosed (L : Language.{u, v}) (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∀ ⦃M N : Bundled.{w} L.Structure⦄, M ∈ K → Nonempty (M ≃[L] N) → N ∈ K

/-- Definitional unfolding of `IsIsoClosed`. -/
theorem isIsoClosed_def (L : Language.{u, v}) (K : Set (Bundled.{w} L.Structure)) :
    IsIsoClosed L K = (∀ ⦃M N : Bundled.{w} L.Structure⦄, M ∈ K → Nonempty (M ≃[L] N) → N ∈ K) := by
  unfold IsIsoClosed; rfl

/-- Equivalence characterization of `IsIsoClosed`. -/
theorem isIsoClosed_iff (L : Language.{u, v}) (K : Set (Bundled.{w} L.Structure)) :
    IsIsoClosed L K ↔ ∀ ⦃M N : Bundled.{w} L.Structure⦄, M ∈ K → Nonempty (M ≃[L] N) → N ∈ K :=
  Iff.rfl

end Predicates

section ClassProperties

variable {L : Language.{u, v}} {K K₁ K₂ : Set (Bundled.{w} L.Structure)}

/-- A hereditary class of finitely generated structures is closed under `L`-isomorphism. -/
theorem HasHereditaryProperty.isIsoClosed_of_fg (hK : HasHereditaryProperty L K)
    (hfg : ∀ M : Bundled.{w} L.Structure, M ∈ K → Structure.FG L M) : IsIsoClosed L K :=
  fun _ _ hM he ↦
    ((hasHereditaryProperty_iff_hereditary L K).mp hK |>.is_equiv_invariant_of_fg hfg _ _ he).mp hM

/-- Hereditary property is preserved under binary intersection. -/
theorem HasHereditaryProperty.inter (h₁ : HasHereditaryProperty L K₁)
    (h₂ : HasHereditaryProperty L K₂) : HasHereditaryProperty L (K₁ ∩ K₂) :=
  fun M hM _ hN ↦ ⟨h₁ M hM.1 hN, h₂ M hM.2 hN⟩

/-- Hereditary property is preserved under arbitrary intersection. -/
theorem HasHereditaryProperty.iInter {ι : Sort*} {F : ι → Set (Bundled.{w} L.Structure)}
    (hF : ∀ i, HasHereditaryProperty L (F i)) : HasHereditaryProperty L (⋂ i, F i) :=
  fun M hM _ hN ↦ Set.mem_iInter.mpr fun i ↦ hF i M (Set.mem_iInter.mp hM i) hN

/-- Hereditary property is preserved under binary union. -/
theorem HasHereditaryProperty.union (h₁ : HasHereditaryProperty L K₁)
    (h₂ : HasHereditaryProperty L K₂) : HasHereditaryProperty L (K₁ ∪ K₂) :=
  fun M hM _ hN ↦ hM.elim (fun h ↦ Or.inl (h₁ M h hN)) (fun h ↦ Or.inr (h₂ M h hN))

/-- Joint embedding transfers upward along cofinal subclasses (`K₁ ⊆ K₂`). -/
theorem HasJointEmbedding.of_cofinal (h₁ : HasJointEmbedding L K₁) (hsub : K₁ ⊆ K₂)
    (hcof : ∀ M ∈ K₂, ∃ N ∈ K₁, Nonempty (M ↪[L] N)) : HasJointEmbedding L K₂ := fun M hM N hN ↦ by
  obtain ⟨M', hM'₁, ⟨fM⟩⟩ := hcof M hM; obtain ⟨N', hN'₁, ⟨fN⟩⟩ := hcof N hN
  obtain ⟨P, hP₁, ⟨gM⟩, ⟨gN⟩⟩ := h₁ M' hM'₁ N' hN'₁
  exact ⟨P, hsub hP₁, ⟨gM.comp fM⟩, ⟨gN.comp fN⟩⟩

/-- If `K` has an initial object embedding into every member of `K`, AP implies JEP. -/
theorem HasAmalgamationProperty.jointEmbedding_of_hasInitial (hAP : HasAmalgamationProperty L K)
    (hinit : ∃ E ∈ K, ∀ M ∈ K, Nonempty (E ↪[L] M)) : HasJointEmbedding L K := by
  obtain ⟨E, hEK, hE⟩ := hinit; intro M hM N hN
  obtain ⟨fM⟩ := hE M hM; obtain ⟨fN⟩ := hE N hN
  obtain ⟨Q, gM, gN, hQK, _⟩ := hAP E M N fM fN hEK hM hN; exact ⟨Q, hQK, ⟨gM⟩, ⟨gN⟩⟩

/-- Without constants or nullary relations, nonempty HP + AP implies JEP. -/
theorem HasAmalgamationProperty.jointEmbedding_of_isEmpty_constants [IsEmpty L.Constants]
    [IsEmpty (L.Relations 0)] (hne : K.Nonempty) (hHP : HasHereditaryProperty L K)
    (hAP : HasAmalgamationProperty L K) : HasJointEmbedding L K := by
  obtain ⟨M₀, hM₀⟩ := hne
  let E : Bundled.{w} L.Structure := Bundled.of (closure L (∅ : Set M₀))
  have : IsEmpty E := ⟨fun x ↦ Substructure.closure_induction (p := fun _ ↦ False) x.2
    (fun _ h ↦ h) (fun {n} f _ ih ↦ match n with | 0 => isEmptyElim f | _ + 1 => ih 0)⟩
  refine hAP.jointEmbedding_of_hasInitial
    ⟨E, hHP M₀ hM₀ (age.fg_substructure (fg_closure Set.finite_empty)), fun _ _ ↦ ⟨{
      toFun := isEmptyElim, inj' := fun x ↦ isEmptyElim x,
      map_fun' := fun {n} f xs ↦ match n with | 0 => isEmptyElim f | _ + 1 => isEmptyElim (xs 0),
      map_rel' := fun {n} r xs ↦
        match n with | 0 => isEmptyElim r | _ + 1 => isEmptyElim (xs 0) }⟩⟩

/-- The age of any structure is isomorphism-closed and satisfies HP and JEP. -/
theorem age_basic_properties (M : Type w) [L.Structure M] :
    IsIsoClosed L (L.age M) ∧ HasHereditaryProperty L (L.age M) ∧ HasJointEmbedding L (L.age M) :=
  ⟨fun _ _ hN hNP ↦ (age.is_equiv_invariant L M _ _ hNP).mp hN, age.hereditary M,
    age.jointEmbedding M⟩

/-- Embeddings induce monotonicity of ages: if `M ↪[L] N`, then `L.age M ⊆ L.age N`. -/
theorem age_mono_of_embedding {M N : Type w} [L.Structure M] [L.Structure N]
    (f : M ↪[L] N) : L.age M ⊆ L.age N := f.age_subset_age

/-- Isomorphic structures have the same age. -/
theorem age_eq_of_equiv {M N : Type w} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) : L.age M = L.age N := e.age_eq_age

private lemma set_eq_of_isoClosed {K₁ K₂ : Set (Bundled.{w} L.Structure)}
    (hiso₁ : IsIsoClosed L K₁) (hiso₂ : IsIsoClosed L K₂)
    (h₁₂ : ∀ A ∈ K₁, ∃ B ∈ K₂, Nonempty (A ≃[L] B))
    (h₂₁ : ∀ B ∈ K₂, ∃ A ∈ K₁, Nonempty (B ≃[L] A)) : K₁ = K₂ :=
  Set.ext fun A ↦ ⟨fun hA ↦ by obtain ⟨B, hB, ⟨e⟩⟩ := h₁₂ A hA; exact hiso₂ hB ⟨e.symm⟩,
    fun hA ↦ by obtain ⟨B, hB, ⟨e⟩⟩ := h₂₁ A hA; exact hiso₁ hB ⟨e.symm⟩⟩

/-- `HasJointEmbedding` is invariant between mutually isomorphism-equivalent classes. -/
theorem HasJointEmbedding.congr_equiv
    (h₁₂ : ∀ A ∈ K₁, ∃ B ∈ K₂, Nonempty (A ≃[L] B))
    (h₂₁ : ∀ B ∈ K₂, ∃ A ∈ K₁, Nonempty (B ≃[L] A)) :
    HasJointEmbedding L K₁ ↔ HasJointEmbedding L K₂ := by
  have fwd : ∀ {X Y : Set (Bundled.{w} L.Structure)},
      (∀ A ∈ X, ∃ B ∈ Y, Nonempty (A ≃[L] B)) → (∀ B ∈ Y, ∃ A ∈ X, Nonempty (B ≃[L] A)) →
      HasJointEmbedding L X → HasJointEmbedding L Y := fun hXY hYX hX A hA B hB ↦ by
    obtain ⟨A', hA', ⟨eA⟩⟩ := hYX A hA; obtain ⟨B', hB', ⟨eB⟩⟩ := hYX B hB
    obtain ⟨P', hP', ⟨fA⟩, ⟨fB⟩⟩ := hX A' hA' B' hB'; obtain ⟨P, hP, ⟨eP⟩⟩ := hXY P' hP'
    exact ⟨P, hP, ⟨eP.toEmbedding.comp (fA.comp eA.toEmbedding)⟩,
      ⟨eP.toEmbedding.comp (fB.comp eB.toEmbedding)⟩⟩
  exact ⟨fwd h₁₂ h₂₁, fwd h₂₁ h₁₂⟩

/-- `HasAmalgamationProperty` is invariant between mutually isomorphism-equivalent classes. -/
theorem HasAmalgamationProperty.congr_equiv
    (h₁₂ : ∀ A ∈ K₁, ∃ B ∈ K₂, Nonempty (A ≃[L] B))
    (h₂₁ : ∀ B ∈ K₂, ∃ A ∈ K₁, Nonempty (B ≃[L] A)) :
    HasAmalgamationProperty L K₁ ↔ HasAmalgamationProperty L K₂ := by
  have fwd : ∀ {X Y : Set (Bundled.{w} L.Structure)},
      (∀ A ∈ X, ∃ B ∈ Y, Nonempty (A ≃[L] B)) → (∀ B ∈ Y, ∃ A ∈ X, Nonempty (B ≃[L] A)) →
      HasAmalgamationProperty L X → HasAmalgamationProperty L Y :=
    fun hXY hYX hX A B C fB fC hA hB hC ↦ by
      obtain ⟨A', hA', ⟨eA⟩⟩ := hYX A hA; obtain ⟨B', hB', ⟨eB⟩⟩ := hYX B hB
      obtain ⟨C', hC', ⟨eC⟩⟩ := hYX C hC
      obtain ⟨Q', gB', gC', hQ', hcomm⟩ := hX A' B' C'
        (eB.toEmbedding.comp (fB.comp eA.symm.toEmbedding))
        (eC.toEmbedding.comp (fC.comp eA.symm.toEmbedding)) hA' hB' hC'
      obtain ⟨Q, hQ, ⟨eQ⟩⟩ := hXY Q' hQ'
      refine ⟨Q, eQ.toEmbedding.comp (gB'.comp eB.toEmbedding),
        eQ.toEmbedding.comp (gC'.comp eC.toEmbedding), hQ, Embedding.ext fun a ↦ ?_⟩
      simpa [Embedding.comp_apply] using congrArg eQ (DFunLike.congr_fun hcomm (eA a))
  exact ⟨fwd h₁₂ h₂₁, fwd h₂₁ h₁₂⟩

/-- For isomorphism-closed classes, `HasHereditaryProperty` transfers across equivalence. -/
theorem HasHereditaryProperty.congr_equiv (hiso₁ : IsIsoClosed L K₁) (hiso₂ : IsIsoClosed L K₂)
    (h₁₂ : ∀ A ∈ K₁, ∃ B ∈ K₂, Nonempty (A ≃[L] B))
    (h₂₁ : ∀ B ∈ K₂, ∃ A ∈ K₁, Nonempty (B ≃[L] A)) :
    HasHereditaryProperty L K₁ ↔ HasHereditaryProperty L K₂ := by
  rw [set_eq_of_isoClosed hiso₁ hiso₂ h₁₂ h₂₁]

/-- Nonemptiness of a Fraïssé class. -/
theorem IsFraisseClass.nonempty (hK : IsFraisseClass L K) : K.Nonempty := hK.1

/-- Every member of a Fraïssé class is finitely generated. -/
theorem IsFraisseClass.fg (hK : IsFraisseClass L K)
    {M : Bundled.{w} L.Structure} (hM : M ∈ K) : Structure.FG L M := hK.2.1 M hM

/-- Essential countability of a Fraïssé class. -/
theorem IsFraisseClass.essentiallyCountable (hK : IsFraisseClass L K) :
    (Quotient.mk' '' K).Countable := hK.2.2.1

/-- Hereditary property of a Fraïssé class. -/
theorem IsFraisseClass.hereditary (hK : IsFraisseClass L K) : HasHereditaryProperty L K :=
    hK.2.2.2.1

/-- Joint embedding property of a Fraïssé class. -/
theorem IsFraisseClass.jointEmbedding (hK : IsFraisseClass L K) : HasJointEmbedding L K :=
  hK.2.2.2.2.1

/-- Amalgamation property of a Fraïssé class. -/
theorem IsFraisseClass.amalgamation (hK : IsFraisseClass L K) : HasAmalgamationProperty L K :=
  hK.2.2.2.2.2

/-- Convert `IsFraisseClass L K` to `FirstOrder.Language.IsFraisse K`. -/
theorem IsFraisseClass.isFraisse (hK : IsFraisseClass L K) : Language.IsFraisse K :=
  (isFraisseClass_iff_isFraisse L K).mp hK

/-- Convert `FirstOrder.Language.IsFraisse K` to `IsFraisseClass L K`. -/
theorem IsFraisseClass.of_isFraisse (hK : Language.IsFraisse K) : IsFraisseClass L K :=
  (isFraisseClass_iff_isFraisse L K).mpr hK

/-- Every Fraïssé class is closed under `L`-isomorphism. -/
theorem IsFraisseClass.isIsoClosed (hK : IsFraisseClass L K) : IsIsoClosed L K :=
  hK.hereditary.isIsoClosed_of_fg fun _ hM ↦ hK.fg hM

/-- `IsFraisseClass` transfers across equivalence onto an isomorphism-closed class. -/
theorem IsFraisseClass.congr_equiv (hK₁ : IsFraisseClass L K₁) (hiso₂ : IsIsoClosed L K₂)
    (h₁₂ : ∀ A ∈ K₁, ∃ B ∈ K₂, Nonempty (A ≃[L] B))
    (h₂₁ : ∀ B ∈ K₂, ∃ A ∈ K₁, Nonempty (B ≃[L] A)) : IsFraisseClass L K₂ := by
  rwa [← set_eq_of_isoClosed hK₁.isIsoClosed hiso₂ h₁₂ h₂₁]

/-- Without constants or nullary relations, HP and AP suffice for `IsFraisseClass`. -/
theorem IsFraisseClass.of_hp_ap_of_isEmpty_constants [IsEmpty L.Constants]
    [IsEmpty (L.Relations 0)] (hne : K.Nonempty)
    (hfg : ∀ M : Bundled.{w} L.Structure, M ∈ K → Structure.FG L M)
    (hcnt : (Quotient.mk' '' K).Countable) (hHP : HasHereditaryProperty L K)
    (hAP : HasAmalgamationProperty L K) : IsFraisseClass L K :=
  ⟨hne, hfg, hcnt, hHP, hAP.jointEmbedding_of_isEmpty_constants hne hHP, hAP⟩

end ClassProperties

section UltrahomogeneousAPI

variable {L : Language.{u, v}}

/-- Two embeddings of an FG structure into ultrahomogeneous `M` are `Aut(M)`-conjugate. -/
theorem IsUltrahomogeneous.exists_aut_comp_eq {M : Type w} [L.Structure M]
    (hM : IsUltrahomogeneous L M) {A : Type w'} [L.Structure A] (hA : Structure.FG L A)
    (f g : A ↪[L] M) : ∃ σ : M ≃[L] M, σ.toEmbedding.comp f = g := by
  obtain ⟨σ, hσ⟩ := hM f.toHom.range (hA.range f.toHom) (g.comp f.equivRange.symm.toEmbedding)
  exact ⟨σ, Embedding.ext fun a ↦ by simpa [Embedding.comp_apply, Equiv.coe_toEmbedding,
    Substructure.coe_subtype, Embedding.equivRange_apply, Equiv.symm_apply_apply] using
      (DFunLike.congr_fun hσ (f.equivRange a)).symm⟩

/-- Ultrahomogeneity iff conjugate embeddings of finitely generated structures. -/
theorem isUltrahomogeneous_iff_fg_embedding (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsUltrahomogeneous L M ↔ ∀ (A : Type w) [L.Structure A], Structure.FG L A →
      ∀ (f g : A ↪[L] M), ∃ σ : M ≃[L] M, σ.toEmbedding.comp f = g := by
  refine ⟨fun hM A _ hA f g ↦ hM.exists_aut_comp_eq hA f g, fun h S hS f ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := h S ((Substructure.fg_iff_structure_fg S).mp hS) S.subtype f; exact ⟨σ, hσ.symm⟩

/-- Ultrahomogeneity iff every finitely generated partial automorphism extends to `M ≃[L] M`. -/
theorem isUltrahomogeneous_iff_fgEquiv_aut (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsUltrahomogeneous L M ↔
      ∀ f : L.FGEquiv M M, ∃ σ : M ≃[L] M, f.1 ≤ σ.toEmbedding.toPartialEquiv := by
  refine ⟨fun hM f ↦ ?_, fun h S hS f ↦ ?_⟩
  · obtain ⟨σ, hσ⟩ := hM f.1.dom f.2 ((Substructure.subtype f.1.cod).comp f.1.toEquiv.toEmbedding)
    exact ⟨σ, le_top, Embedding.ext fun x ↦ (DFunLike.congr_fun hσ x).symm⟩
  · obtain ⟨σ, hle⟩ := h ⟨⟨S, f.toHom.range, f.equivRange⟩, hS⟩
    exact ⟨σ, Embedding.ext fun x ↦
      (DFunLike.congr_fun (PartialEquiv.subtype_toEquiv_inclusion hle) x).symm⟩

private theorem equiv_transfer_aux {A : Type w₁} {B : Type w₂} [L.Structure A] [L.Structure B]
    (φ : A ≃[L] B) (hA : IsUltrahomogeneous L A) : IsUltrahomogeneous L B := fun S hS f ↦ by
  obtain ⟨σ, hσ⟩ := hA.exists_aut_comp_eq ((Substructure.fg_iff_structure_fg S).mp hS)
    (φ.symm.toEmbedding.comp S.subtype) (φ.symm.toEmbedding.comp f)
  refine ⟨φ.comp (σ.comp φ.symm), Embedding.ext fun x ↦ ?_⟩
  have hx := congrArg φ (DFunLike.congr_fun hσ x)
  change φ (σ (φ.symm (S.subtype x))) = φ (φ.symm (f x)) at hx
  rw [φ.apply_symm_apply] at hx; exact hx.symm

/-- Ultrahomogeneity is preserved across `L`-isomorphisms (even across distinct universes). -/
theorem IsUltrahomogeneous.equiv_transfer {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    IsUltrahomogeneous L M ↔ IsUltrahomogeneous L N :=
  ⟨equiv_transfer_aux e, equiv_transfer_aux e.symm⟩

/-- A countably generated structure `M` is ultrahomogeneous iff `(M, M)` is an extension pair. -/
theorem isUltrahomogeneous_iff_isExtensionPair {M : Type w} [L.Structure M]
    (hMCG : Structure.CG L M) : IsUltrahomogeneous L M ↔ L.IsExtensionPair M M :=
  Language.isUltrahomogeneous_iff_IsExtensionPair hMCG

/-- Over a relational language, CG `M` is ultrahomogeneous iff atomic matches extend by one. -/
theorem isUltrahomogeneous_iff_forall_exists_snoc [L.IsRelational] {M : Type w} [L.Structure M]
    (hMCG : Structure.CG L M) :
    IsUltrahomogeneous L M ↔
      ∀ {n : ℕ} {a b : Fin n → M}, TauCeti.SameAtomicType (L := L) a b →
        ∀ x : M, ∃ y : M, TauCeti.SameAtomicType (L := L) (Fin.snoc a x) (Fin.snoc b y) := by
  rw [isUltrahomogeneous_iff_isExtensionPair hMCG, TauCeti.isExtensionPair_iff_forall_exists_snoc]

/-- In a relational language, `M` is ultrahomogeneous iff `SameAtomicType` equals `Aut`-orbit. -/
theorem isUltrahomogeneous_iff_sameAtomicType_orbit [L.IsRelational] (M : Type w)
    [L.Structure M] :
    IsUltrahomogeneous L M ↔ ∀ {n : ℕ} (a b : Fin n → M),
      TauCeti.SameAtomicType (L := L) a b ↔ ∃ σ : M ≃[L] M, σ ∘ a = b := by
  classical
  refine ⟨fun hM n a b ↦ ⟨fun hab ↦ ?_, ?_⟩, fun h S hS f ↦ ?_⟩
  · obtain ⟨f, a', ha', hb', _⟩ := hab.exists_fgEquiv
    obtain ⟨σ, hle⟩ := (isUltrahomogeneous_iff_fgEquiv_aut L M).mp hM f
    refine ⟨σ, funext fun i ↦ ?_⟩
    have hx := DFunLike.congr_fun (PartialEquiv.subtype_toEquiv_inclusion hle) (a' i)
    change σ (a' i : M) = f.1.toEmbedding (a' i) at hx
    exact ((congrArg σ (ha' i).symm).trans hx).trans (hb' i)
  · rintro ⟨σ, rfl⟩
    exact (TauCeti.sameAtomicType_iff a (σ ∘ a)).mpr
      ⟨fun i j ↦ σ.injective.eq_iff.symm, fun R g ↦ (σ.map_rel R (a ∘ g)).symm⟩
  · obtain ⟨n, a, ha⟩ := Substructure.fg_iff_exists_fin_generating_family.mp hS
    have hSset : (S : Set M) = Set.range a := ha ▸ Substructure.closure_eq_of_isRelational L _
    let a' : Fin n → S := fun i ↦ ⟨a i, ha ▸ Substructure.subset_closure ⟨i, rfl⟩⟩
    obtain ⟨σ, hσ⟩ := (h a (f ∘ a')).mp <| (TauCeti.sameAtomicType_iff a (f ∘ a')).mpr
      ⟨fun i j ↦ ⟨fun hij ↦ by simp [a', hij], fun hij ↦ congrArg Subtype.val (f.injective hij)⟩,
       fun {k} R g ↦ ((f.map_rel R (a' ∘ g)).trans (S.subtype.map_rel R (a' ∘ g)).symm).symm⟩
    refine ⟨σ, Embedding.ext fun x ↦ ?_⟩
    obtain ⟨i, hi⟩ := (show x.1 ∈ Set.range a from hSset ▸ x.2)
    exact ((congrArg f (Subtype.ext hi).symm).trans (congr_fun hσ i).symm).trans (congrArg σ hi)

/-- The age of any ultrahomogeneous structure satisfies AP. -/
theorem IsUltrahomogeneous.amalgamation_age {M : Type w} [L.Structure M]
    (hM : IsUltrahomogeneous L M) : HasAmalgamationProperty L (L.age M) :=
  Language.IsUltrahomogeneous.amalgamation_age hM

/-- The age of any countable ultrahomogeneous structure is a Fraïssé class. -/
theorem IsUltrahomogeneous.age_isFraisseClass {M : Type w} [L.Structure M] [Countable M]
    (hM : IsUltrahomogeneous L M) : IsFraisseClass L (L.age M) :=
  IsFraisseClass.of_isFraisse (Language.IsUltrahomogeneous.age_isFraisse hM)

end UltrahomogeneousAPI

/-! ### 2. Fraïssé's Existence and Uniqueness Theorem, Universality, and Back-and-Forth -/

section FraisseTheorem

variable {L : Language.{u, v}}

/-- Characterization of `FirstOrder.Language.IsFraisseLimit` via `IsUltrahomogeneous` and age. -/
theorem isFraisseLimit_iff_ultrahomogeneous_and_age [Countable (Σ l, L.Functions l)]
    (K : Set (Bundled.{w} L.Structure)) (M : Type w) [L.Structure M] [Countable M] :
    Language.IsFraisseLimit K M ↔ IsUltrahomogeneous L M ∧ L.age M = K :=
  ⟨fun h ↦ ⟨h.ultrahomogeneous, h.age⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- **Fraïssé's Theorem**: Fraïssé classes admit unique countable ultrahomogeneous limits. -/
theorem fraisse_existsUnique_limit [Countable (Σ l, L.Functions l)]
    {K : Set (Bundled.{w} L.Structure)} (hK : IsFraisseClass L K) :
    ∃ (M : Bundled.{w} L.Structure) (_ : Countable M),
      IsUltrahomogeneous L M ∧ L.age M = K ∧
      ∀ (N : Bundled.{w} L.Structure) [Countable N],
        IsUltrahomogeneous L N → L.age N = K → Nonempty (M ≃[L] N) := by
  have : Language.IsFraisse K := hK.isFraisse
  exact ⟨Language.fraisseLimit L K, Language.instCountableFraisseLimit,
    Language.fraisseLimit_isUltrahomogeneous, Language.fraisseLimit_age, fun N _ hN hNage ↦
      (Language.isFraisseLimit_fraisseLimit (L := L) (K := K)).nonempty_equiv ⟨hN, hNage⟩⟩

/-- A class `K` is Fraïssé iff it admits a countable Fraïssé limit. -/
theorem isFraisseClass_iff_exists_fraisseLimit [Countable (Σ l, L.Functions l)]
    (K : Set (Bundled.{w} L.Structure)) :
    IsFraisseClass L K ↔
      ∃ (M : Bundled.{w} L.Structure) (_ : Countable M), Language.IsFraisseLimit K M := by
  rw [isFraisseClass_iff_isFraisse]; exact Language.isFraisse_iff_exists_isFraisseLimit

/-- Two countable ultrahomogeneous structures are isomorphic iff they have the same age. -/
theorem nonempty_equiv_iff_age_eq_of_countable_ultrahomogeneous {M N : Type w}
    [L.Structure M] [L.Structure N] [Countable M] [Countable N]
    (hM : IsUltrahomogeneous L M) (hN : IsUltrahomogeneous L N) :
    Nonempty (M ≃[L] N) ↔ L.age M = L.age N :=
  Language.IsUltrahomogeneous.nonempty_equiv_iff_age_eq_of_cg hM hN
    Structure.cg_of_countable Structure.cg_of_countable

/-- Ultrahomogeneous structures with equal ages are potentially isomorphic and `M ≅[L] N`. -/
theorem potentialIso_and_elementarilyEquivalent_of_age_eq {M N : Type w}
    [L.Structure M] [L.Structure N]
    (hM : IsUltrahomogeneous L M) (hN : IsUltrahomogeneous L N) (hage : L.age M = L.age N) :
    TauCeti.PotentialIso (L := L) M N ∧ (M ≅[L] N) :=
  ⟨Language.IsUltrahomogeneous.potentialIso_of_age_eq hM hN hage,
    Language.IsUltrahomogeneous.elementarilyEquivalent_of_age_eq hM hN hage⟩

/-- **Countable Universality**: countable `N` embeds into `M` iff `L.age N ⊆ L.age M`. -/
theorem nonempty_embedding_iff_age_subset_of_countable {M N : Type w}
    [L.Structure M] [L.Structure N] [Countable N] (hM : IsUltrahomogeneous L M) :
    Nonempty (N ↪[L] M) ↔ L.age N ⊆ L.age M :=
  Language.IsUltrahomogeneous.nonempty_embedding_iff_age_subset_of_cg hM Structure.cg_of_countable

/-- Every finitely generated substructure of `N` embeds into `M` iff `L.age N ⊆ L.age M`. -/
theorem fg_substructure_embedding_iff (M N : Type w) [L.Structure M] [L.Structure N] :
    (∀ S : L.Substructure N, S.FG → Nonempty (S ↪[L] M)) ↔ L.age N ⊆ L.age M := by
  refine ⟨fun h A ⟨hAfg, ⟨e⟩⟩ ↦ ?_, fun h S hS ↦ (h (age.fg_substructure hS)).2⟩
  obtain ⟨f⟩ := h e.toHom.range (hAfg.range e.toHom); exact ⟨hAfg,
    ⟨f.comp e.equivRange.toEmbedding⟩⟩

/-- Countable `N` embeds into ultrahomogeneous `M` iff every FG substructure of `N` does. -/
theorem nonempty_embedding_iff_forall_fg_substructure {M N : Type w}
    [L.Structure M] [L.Structure N] [Countable N] (hM : IsUltrahomogeneous L M) :
    Nonempty (N ↪[L] M) ↔ ∀ S : L.Substructure N, S.FG → Nonempty (S ↪[L] M) :=
  (nonempty_embedding_iff_age_subset_of_countable hM).trans (fg_substructure_embedding_iff M N).symm

/-- **Back-and-Forth**: extension pairs `(M, N), (N, M)` iff ultrahomogeneous with equal age. -/
theorem backAndForth_iff_ultrahomogeneous_age_eq {M N : Type w}
    [L.Structure M] [L.Structure N] (hMCG : Structure.CG L M) (hNCG : Structure.CG L N) :
    (L.IsExtensionPair M N ∧ L.IsExtensionPair N M ∧ Nonempty (L.FGEquiv M N)) ↔
      (IsUltrahomogeneous L M ∧ IsUltrahomogeneous L N ∧ L.age M = L.age N) := by
  constructor
  · rintro ⟨hMN, hNM, ⟨g⟩⟩
    obtain ⟨e, -⟩ := Language.equiv_between_cg hMCG hNCG g hMN hNM
    have hMext : L.IsExtensionPair M M := fun f m ↦ by
      let fEmb := e.toEmbedding.comp ((Substructure.subtype f.1.cod).comp f.1.toEquiv.toEmbedding)
      let f' : L.FGEquiv M N := ⟨⟨f.1.dom, fEmb.toHom.range, fEmb.equivRange⟩, f.2⟩
      obtain ⟨p', hm, hfp'⟩ := hMN f' m
      let pEmb := e.symm.toEmbedding.comp
        ((Substructure.subtype p'.1.cod).comp p'.1.toEquiv.toEmbedding)
      let p : L.FGEquiv M M := ⟨⟨p'.1.dom, pEmb.toHom.range, pEmb.equivRange⟩, p'.2⟩
      have hdom : f.1.dom ≤ p.1.dom := PartialEquiv.dom_le_dom (f := f'.1) (g := p'.1) hfp'
      refine ⟨p, hm, hdom, Embedding.ext fun x ↦ ?_⟩
      have hx := DFunLike.congr_fun (PartialEquiv.subtype_toEquiv_inclusion hfp') x
      change (p'.1.toEquiv (Substructure.inclusion hdom x) : N) = e (f.1.toEquiv x : M) at hx
      change (p.1.toEquiv (Substructure.inclusion hdom x) : M) = (f.1.toEquiv x : M)
      exact (congrArg e.symm hx).trans (e.symm_apply_apply _)
    have hMUH : IsUltrahomogeneous L M := (isUltrahomogeneous_iff_isExtensionPair hMCG).mpr hMext
    exact ⟨hMUH, (IsUltrahomogeneous.equiv_transfer e).mp hMUH, e.age_eq_age⟩
  · rintro ⟨hMUH, hNUH, hage⟩
    exact ⟨Language.IsUltrahomogeneous.isExtensionPair_of_age_subset hNUH hage.le,
      Language.IsUltrahomogeneous.isExtensionPair_of_age_subset hMUH hage.ge,
      Language.nonempty_fgEquiv_of_age_subset hage.le⟩

/-- Any finitely generated partial isomorphism between Fraïssé limits extends to `M ≃[L] N`. -/
theorem exists_le_equiv_of_isFraisseLimit [Countable (Σ l, L.Functions l)]
    {K : Set (Bundled.{w} L.Structure)} {M N : Type w}
    [L.Structure M] [L.Structure N] [Countable M] [Countable N]
    (hM : Language.IsFraisseLimit K M) (hN : Language.IsFraisseLimit K N)
    (g : L.FGEquiv M N) : ∃ e : M ≃[L] N, g.1 ≤ e.toEmbedding.toPartialEquiv :=
  Language.equiv_between_cg Structure.cg_of_countable Structure.cg_of_countable g
    (hM.isExtensionPair hN) (hN.isExtensionPair hM)

/-- Relational Fraïssé limits have internal Scott rank `1` and atomic-type orbit homogeneity. -/
theorem internalScottRank_and_tupleHomogeneity_of_fraisseLimit [L.IsRelational]
    {K : Set (Bundled.{w} L.Structure)} {M : Type w} [L.Structure M] [Countable M]
    (hM : Language.IsFraisseLimit K M) :
    TauCeti.internalScottRank (L := L) M = 1 ∧
      ∀ {n : ℕ} (a b : Fin n → M),
        TauCeti.SameAtomicType (L := L) a b ↔ ∃ σ : M ≃[L] M, σ ∘ a = b :=
  ⟨hM.internalScottRank_eq_one, fun a b ↦
    (isUltrahomogeneous_iff_sameAtomicType_orbit M).mp hM.ultrahomogeneous a b⟩

end FraisseTheorem

/-! ### Shared Amalgamation Quotient Helper -/

section AmalgamationHelper

private lemma fin2_eq {α : Type*} (xs : Fin 2 → α) : xs = ![xs 0, xs 1] :=
  funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

private def amalgRel {A B C : Type*} (f : A → B) (g : A → C) : B ⊕ C → B ⊕ C → Prop
  | .inl b₁, .inl b₂ => b₁ = b₂ | .inr c₁, .inr c₂ => c₁ = c₂
  | .inl b, .inr c => ∃ a : A, f a = b ∧ g a = c | .inr c, .inl b => ∃ a : A, g a = c ∧ f a = b

private lemma amalgRel_trans {A B C : Type*} {f : A → B} {g : A → C}
    (hf : Function.Injective f) (hg : Function.Injective g) {x y z : B ⊕ C}
    (hxy : amalgRel f g x y) (hyz : amalgRel f g y z) : amalgRel f g x z := by
  match x, y, z with
  | .inl _, .inl _, .inl _ | .inr _, .inr _, .inr _ => exact hxy.trans hyz
  | .inl _, .inl _, .inr _ => rcases hyz with ⟨a, ha, rfl⟩; exact ⟨a, hxy ▸ ha, rfl⟩
  | .inl _, .inr _, .inl _ =>
    rcases hxy with ⟨a₁, rfl, rfl⟩; rcases hyz with ⟨a₂, ha₂, rfl⟩; exact congrArg f (hg ha₂.symm)
  | .inl _, .inr _, .inr _ | .inr _, .inl _, .inl _ =>
    rcases hxy with ⟨a, rfl, rfl⟩; exact ⟨a, rfl, hyz⟩
  | .inr _, .inl _, .inr _ =>
    rcases hxy with ⟨a₁, rfl, rfl⟩; rcases hyz with ⟨a₂, ha₂, rfl⟩; exact congrArg g (hf ha₂.symm)
  | .inr _, .inr _, .inl _ => rcases hyz with ⟨a, ha, rfl⟩; exact ⟨a, ha.trans hxy.symm, rfl⟩

private def amalgSetoid {A B C : Type*} (f : A → B) (g : A → C)
    (hf : Function.Injective f) (hg : Function.Injective g) : Setoid (B ⊕ C) where
  r := amalgRel f g
  iseqv := ⟨fun x ↦ by cases x <;> rfl,
     fun {x y} h ↦ by
      cases x <;> cases y <;>
        first | exact h.symm | (rcases h with ⟨a, rfl, rfl⟩; exact ⟨a, rfl, rfl⟩),
     fun hxy hyz ↦ amalgRel_trans hf hg hxy hyz⟩

end AmalgamationHelper

/-! ### 3. Cantor's Dense Linear Order Instantiation -/

section CantorDLO

open scoped Cardinal

/-- The class of finite linear orders in universe `w`, regarded as `Language.order` structures. -/
def finiteLinearOrderClass : Set (Bundled.{w} Language.order.Structure) :=
  {M | Finite M ∧ M ⊨ Language.order.linearOrderTheory}

/-- Definitional unfolding of `finiteLinearOrderClass`. -/
theorem finiteLinearOrderClass_def :
    finiteLinearOrderClass.{w} = {M : Bundled.{w} Language.order.Structure |
      Finite M ∧ M ⊨ Language.order.linearOrderTheory} := by unfold finiteLinearOrderClass; rfl

/-- Membership characterization for `finiteLinearOrderClass`. -/
@[simp] theorem mem_finiteLinearOrderClass_iff (M : Bundled.{w} Language.order.Structure) :
    M ∈ finiteLinearOrderClass.{w} ↔ Finite M ∧ M ⊨ Language.order.linearOrderTheory := by
  rw [finiteLinearOrderClass_def]; rfl

/-- The class of finite nonempty linear orders in universe `w`. -/
def finiteNonemptyLinearOrderClass : Set (Bundled.{w} Language.order.Structure) :=
  {M | Finite M ∧ Nonempty M ∧ M ⊨ Language.order.linearOrderTheory}

/-- Definitional unfolding of `finiteNonemptyLinearOrderClass`. -/
theorem finiteNonemptyLinearOrderClass_def :
    finiteNonemptyLinearOrderClass.{w} = {M : Bundled.{w} Language.order.Structure |
      Finite M ∧ Nonempty M ∧ M ⊨ Language.order.linearOrderTheory} := by
  unfold finiteNonemptyLinearOrderClass; rfl

/-- Membership characterization for `finiteNonemptyLinearOrderClass`. -/
theorem mem_finiteNonemptyLinearOrderClass_iff (M : Bundled.{w} Language.order.Structure) :
    M ∈ finiteNonemptyLinearOrderClass.{w} ↔
      Finite M ∧ Nonempty M ∧ M ⊨ Language.order.linearOrderTheory := by
  rw [finiteNonemptyLinearOrderClass_def]; rfl

/-- `finiteLinearOrderClass` is nonempty, finitely generated, and essentially countable. -/
theorem finiteLinearOrderClass_base_properties :
    finiteLinearOrderClass.{w}.Nonempty ∧
      (∀ M ∈ finiteLinearOrderClass.{w}, Structure.FG Language.order M) ∧
      (Quotient.mk' '' finiteLinearOrderClass.{w}).Countable := by
  classical
  refine ⟨?_, fun M hM ↦ ?_, ?_⟩
  · let := Language.orderStructure (ULift.{w} Unit)
    exact ⟨Bundled.mk (ULift.{w} Unit),
      (mem_finiteLinearOrderClass_iff _).mpr ⟨inferInstance, Language.model_linearOrder⟩⟩
  · have := (mem_finiteLinearOrderClass_iff M).mp hM |>.1; exact Structure.FG.of_finite
  · let rep : ℕ → Quotient (Language.equivSetoid (L := Language.order)) := fun n ↦
      let := Language.orderStructure (ULift.{w} (Fin n)); ⟦Bundled.mk (ULift.{w} (Fin n))⟧
    refine (Set.countable_range rep).mono ?_; rintro _ ⟨M, hM, rfl⟩
    obtain ⟨_, _⟩ := (mem_finiteLinearOrderClass_iff M).mp hM
    have : Fintype M := Fintype.ofFinite M; let := Language.order.linearOrderOfModels M
    let isoFin := Fintype.orderIsoFinOfCardEq M rfl
    let e : ULift.{w} (Fin (Fintype.card M)) ≃o M :=
      { toEquiv := Equiv.ulift.trans isoFin.toEquiv, map_rel_iff' :=
        fun {_ _} ↦ isoFin.map_rel_iff }
    let := Language.orderStructure (ULift.{w} (Fin (Fintype.card M)))
    have : Language.OrderedStructure Language.order (ULift.{w} (Fin (Fintype.card M))) :=
      ⟨fun _ ↦ Iff.rfl⟩
    exact ⟨Fintype.card M, Quotient.sound ⟨StrongHomClass.toEquiv e⟩⟩

/-- Direct proof that `finiteLinearOrderClass` satisfies `HasHereditaryProperty`. -/
theorem hasHereditaryProperty_finiteLinearOrderClass :
    HasHereditaryProperty Language.order finiteLinearOrderClass.{w} := fun M hM _ hN ↦ by
  obtain ⟨hMfin, hMlin⟩ := (mem_finiteLinearOrderClass_iff M).mp hM
  have := hMfin; have := hMlin
  exact (mem_finiteLinearOrderClass_iff _).mpr
    ⟨Finite.of_injective hN.2.some hN.2.some.injective,
      Theory.IsUniversal.models_of_embedding hN.2.some⟩

private lemma rankLT_strictMono {α : Type*} [Fintype α] [LinearOrder α] :
    StrictMono (fun x : α ↦ (Finset.univ.filter (· < x)).card) := fun a b hab ↦
  Finset.card_lt_card ⟨fun _ hz ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; exact hz.trans hab,
    fun hsub ↦ lt_irrefl a (by
      have ha := hsub (by simpa using hab)
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using ha)⟩

@[instance_reducible]
private noncomputable def linearOrderPullback {α β : Type*} [LinearOrder β]
    (f : α → β) (hf : Function.Injective f) : LinearOrder α where
  le x y := f x ≤ f y; lt x y := f x < f y
  le_refl x := le_refl (f x); le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := hf (le_antisymm h₁ h₂); le_total x y := le_total (f x) (f y)
  lt_iff_le_not_ge x y := @lt_iff_le_not_ge β _ (f x) (f y)
  toDecidableLE := by classical exact inferInstance

private structure SumOrder (M N : Type*) where val : M ⊕ N

@[instance_reducible]
private noncomputable def sumLinearOrder (M N : Type*) [LinearOrder M] [LinearOrder N] :
    LinearOrder (SumOrder M N) where
  le x y := match x.val, y.val with
    | .inl a, .inl b => a ≤ b | .inl _, .inr _ => True
    | .inr _, .inl _ => False | .inr a, .inr b => a ≤ b
  lt x y := match x.val, y.val with
    | .inl a, .inl b => a < b | .inl _, .inr _ => True
    | .inr _, .inl _ => False | .inr a, .inr b => a < b
  le_refl x := by rcases x with ⟨_ | _⟩ <;> exact le_refl _
  le_trans x y z h₁ h₂ := by
    rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;> rcases z with ⟨_ | _⟩ <;>
      first | exact False.elim h₁ | exact False.elim h₂ | exact trivial | exact le_trans h₁ h₂
  le_antisymm x y h₁ h₂ := by
    rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;>
      first | exact False.elim h₁ | exact False.elim h₂ |
        exact congrArg SumOrder.mk (congrArg _ (le_antisymm h₁ h₂))
  le_total x y := by
    rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;>
      first | exact Or.inl trivial | exact Or.inr trivial | exact le_total _ _
  lt_iff_le_not_ge x y := by
    rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;>
      first | exact ⟨fun _ ↦ ⟨trivial, not_false⟩, fun _ ↦ trivial⟩ |
        exact ⟨False.elim, fun h ↦ h.1.elim⟩ | exact lt_iff_le_not_ge
  toDecidableLE := by classical exact inferInstance

/-- Direct proof that `finiteLinearOrderClass` satisfies `HasJointEmbedding`. -/
theorem hasJointEmbedding_finiteLinearOrderClass :
    HasJointEmbedding Language.order finiteLinearOrderClass.{w} := by
  classical
  intro M hM N hN
  obtain ⟨_, _⟩ := (mem_finiteLinearOrderClass_iff M).mp hM
  obtain ⟨_, _⟩ := (mem_finiteLinearOrderClass_iff N).mp hN
  let := Language.order.linearOrderOfModels M; let := Language.order.linearOrderOfModels N
  let := sumLinearOrder M N
  have : Finite (SumOrder M N) :=
    Finite.of_equiv (M ⊕ N) ⟨SumOrder.mk, SumOrder.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩
  let strSum := Language.orderStructure (SumOrder M N); let := strSum
  have : Language.OrderedStructure Language.order (SumOrder M N) := ⟨fun _ ↦ Iff.rfl⟩
  let eM : M ↪o SumOrder M N := ⟨⟨fun a ↦ ⟨.inl a⟩, fun {_ _} h ↦ Sum.inl.inj
    (congrArg SumOrder.val h)⟩, Iff.rfl⟩
  let eN : N ↪o SumOrder M N := ⟨⟨fun b ↦ ⟨.inr b⟩, fun {_ _} h ↦ Sum.inr.inj
    (congrArg SumOrder.val h)⟩, Iff.rfl⟩
  exact ⟨⟨SumOrder M N, strSum⟩,
    (mem_finiteLinearOrderClass_iff _).mpr ⟨inferInstance, Language.model_linearOrder⟩,
    ⟨StrongHomClass.toEmbedding eM⟩, ⟨StrongHomClass.toEmbedding eN⟩⟩

private lemma hrk_image_eq {A B : Type*} [Fintype A] [LinearOrder A] [LinearOrder B]
    (f : A ↪o B) (a : A) :
    (Finset.univ.filter (f · ≤ f a)).card + (Finset.univ.filter (f · < f a)).card =
      2 * (Finset.univ.filter (· < a)).card + 1 := by
  have hle : Finset.univ.filter (f · ≤ f a) = insert a (Finset.univ.filter (· < a)) := by
    ext a'; simp [f.le_iff_le, le_iff_eq_or_lt]
  have hlt : Finset.univ.filter (f · < f a) = Finset.univ.filter (· < a) := by
    ext a'; simp [f.lt_iff_lt]
  rw [hle, hlt, Finset.card_insert_of_notMem (by simp)]; omega

private def amalgSideKey {A B : Type*} [Fintype A] [Fintype B] [LinearOrder A] [LinearOrder B]
    (f : A ↪o B) (tag : ℕ) (b : B) : Lex (ℕ × Lex (ℕ × ℕ)) :=
  let rk := (Finset.univ.filter (f · ≤ b)).card + (Finset.univ.filter (f · < b)).card
  if ∃ a : A, f a = b then toLex (rk, toLex (1, 0))
  else toLex (rk, toLex (tag, (Finset.univ.filter (· < b)).card))

private lemma amalgSideKey_image {A B : Type*} [Fintype A] [Fintype B]
    [LinearOrder A] [LinearOrder B] (f : A ↪o B) (tag : ℕ) (a : A) :
    amalgSideKey f tag (f a) =
      toLex (2 * (Finset.univ.filter (· < a)).card + 1, toLex (1, 0)) := by
  have h : ∃ a' : A, f a' = f a := ⟨a, rfl⟩
  simp only [amalgSideKey, h, ↓reduceIte, hrk_image_eq]

private lemma amalgOrder_strictMono {A B : Type*} [Fintype A] [Fintype B]
    [LinearOrder A] [LinearOrder B] (f : A ↪o B) (tag : ℕ) :
    StrictMono (amalgSideKey f tag) := fun b₁ b₂ hb ↦ by
  have hle1 : Finset.univ.filter (f · ≤ b₁) ⊆ Finset.univ.filter (f · ≤ b₂) := fun a ha ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha.trans hb.le
  have hle2 : Finset.univ.filter (f · < b₁) ⊆ Finset.univ.filter (f · < b₂) := fun a ha ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha.trans hb
  have hc1 := Finset.card_le_card hle1; have hc2 := Finset.card_le_card hle2
  rcases Nat.lt_or_eq_of_le (Nat.add_le_add hc1 hc2) with hlt | heq
  · by_cases h1 : ∃ a, f a = b₁ <;> by_cases h2 : ∃ a, f a = b₂ <;>
      simp only [amalgSideKey, h1, h2, ↓reduceIte] <;> exact Prod.Lex.lt_iff.mpr (Or.inl hlt)
  · have hs1 := Finset.eq_of_subset_of_card_le hle1 (by omega)
    have hs2 := Finset.eq_of_subset_of_card_le hle2 (by omega)
    have hn1 : ¬ ∃ a, f a = b₁ := fun ⟨a, ha⟩ ↦ by
      subst ha; have m1 : a ∈ Finset.univ.filter (f · ≤ b₂) := by rw [← hs1]; simp
      have m2 : a ∉ Finset.univ.filter (f · < b₂) := by rw [← hs2]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at m1 m2
      exact hb.ne (le_antisymm m1 (not_lt.mp m2))
    have hn2 : ¬ ∃ a, f a = b₂ := fun ⟨a, ha⟩ ↦ by
      subst ha; have m1 : a ∈ Finset.univ.filter (f · ≤ b₁) := by rw [hs1]; simp
      have m2 : a ∉ Finset.univ.filter (f · < b₁) := by rw [hs2]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at m1 m2
      exact hb.ne (le_antisymm (not_lt.mp m2) m1)
    simp only [amalgSideKey, hn1, hn2, ↓reduceIte, heq]
    exact Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl,
      rankLT_strictMono hb⟩)⟩)

private lemma amalgSideKey_eq_cross {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [LinearOrder A] [LinearOrder B] [LinearOrder C] {f : A ↪o B} {g : A ↪o C} {b : B} {c : C}
    (h : amalgSideKey f 0 b = amalgSideKey g 2 c) : ∃ a : A, f a = b ∧ g a = c := by
  by_cases hb : ∃ a, f a = b <;> by_cases hc : ∃ a, g a = c <;>
    simp only [amalgSideKey, hb, hc, ↓reduceIte] at h
  · rcases hb with ⟨a₁, rfl⟩; rcases hc with ⟨a₂, rfl⟩
    have hfst := congrArg (fun p ↦ (ofLex p).1) h
    rw [hrk_image_eq f a₁, hrk_image_eq g a₂] at hfst; simp only [ofLex_toLex] at hfst
    obtain rfl : a₁ = a₂ := rankLT_strictMono.injective (by omega); exact ⟨a₁, rfl, rfl⟩
  all_goals (have htag := congrArg (fun p ↦ (ofLex (ofLex p).2).1) h
             simp only [ofLex_toLex] at htag; omega)

/-- Direct proof that `finiteLinearOrderClass` satisfies `HasAmalgamationProperty`. -/
theorem hasAmalgamationProperty_finiteLinearOrderClass :
    HasAmalgamationProperty Language.order finiteLinearOrderClass.{w} := by
  classical
  intro A B C f g hA hB hC
  obtain ⟨_, _⟩ := (mem_finiteLinearOrderClass_iff A).mp hA
  obtain ⟨_, _⟩ := (mem_finiteLinearOrderClass_iff B).mp hB
  obtain ⟨_, _⟩ := (mem_finiteLinearOrderClass_iff C).mp hC
  have : Fintype A := Fintype.ofFinite A; have : Fintype B := Fintype.ofFinite B
  have : Fintype C := Fintype.ofFinite C
  let := Language.order.linearOrderOfModels A; let := Language.order.linearOrderOfModels B
  let := Language.order.linearOrderOfModels C
  let fOrd := OrderEmbedding.ofStrictMono f (HomClass.strictMono f)
  let gOrd := OrderEmbedding.ofStrictMono g (HomClass.strictMono g)
  let s := amalgSetoid f g f.injective g.injective; let Q := Quotient s
  let key : B ⊕ C → Lex (ℕ × Lex (ℕ × ℕ))
    | .inl b => amalgSideKey fOrd 0 b | .inr c => amalgSideKey gOrd 2 c
  have hkey_wd : ∀ x y : B ⊕ C, s.r x y → key x = key y := by
    rintro (b | c) (b' | c') hxy
    · obtain rfl : b = b' := hxy; rfl
    · rcases hxy with ⟨a, rfl, rfl⟩
      exact (amalgSideKey_image fOrd 0 a).trans (amalgSideKey_image gOrd 2 a).symm
    · rcases hxy with ⟨a, rfl, rfl⟩
      exact (amalgSideKey_image gOrd 2 a).trans (amalgSideKey_image fOrd 0 a).symm
    · obtain rfl : c = c' := hxy; rfl
  let keyQ : Q → Lex (ℕ × Lex (ℕ × ℕ)) := Quotient.lift key hkey_wd
  have hkeyQ_inj : Function.Injective keyQ := Quotient.ind₂ fun x y hxy ↦ Quotient.sound <| by
    change key x = key y at hxy
    rcases x with b₁ | c₁ <;> rcases y with b₂ | c₂
    · exact (amalgOrder_strictMono fOrd 0).injective hxy
    · exact amalgSideKey_eq_cross hxy
    · rcases amalgSideKey_eq_cross hxy.symm with ⟨a, ha, hb⟩; exact ⟨a, hb, ha⟩
    · exact (amalgOrder_strictMono gOrd 2).injective hxy
  let := linearOrderPullback keyQ hkeyQ_inj
  let strQ := Language.orderStructure Q; let := strQ
  have : Language.OrderedStructure Language.order Q := ⟨fun _ ↦ Iff.rfl⟩
  let eB : B ↪o Q := OrderEmbedding.ofStrictMono (fun b ↦ Quotient.mk s (.inl b))
    (amalgOrder_strictMono fOrd 0)
  let eC : C ↪o Q := OrderEmbedding.ofStrictMono (fun c ↦ Quotient.mk s (.inr c))
    (amalgOrder_strictMono gOrd 2)
  refine ⟨⟨Q, strQ⟩, StrongHomClass.toEmbedding eB, StrongHomClass.toEmbedding eC,
    (mem_finiteLinearOrderClass_iff _).mpr ⟨inferInstance, Language.model_linearOrder⟩,
    Embedding.ext fun a ↦ Quotient.sound ⟨a, rfl, rfl⟩⟩

/-- The class of finite linear orders in universe `w` is a Fraïssé class. -/
theorem isFraisseClass_finiteLinearOrderClass :
    IsFraisseClass Language.order finiteLinearOrderClass.{w} :=
  ⟨finiteLinearOrderClass_base_properties.1, finiteLinearOrderClass_base_properties.2.1,
    finiteLinearOrderClass_base_properties.2.2, hasHereditaryProperty_finiteLinearOrderClass,
    hasJointEmbedding_finiteLinearOrderClass, hasAmalgamationProperty_finiteLinearOrderClass⟩

/-- `(ℚ, ≤)` is a countable ultrahomogeneous Fraïssé limit of `finiteLinearOrderClass.{0}`. -/
theorem rat_order_fraisseLimit :
    let := Language.orderStructure ℚ
    IsUltrahomogeneous Language.order ℚ ∧
      Language.order.age ℚ = finiteLinearOrderClass.{0} ∧
      Language.IsFraisseLimit finiteLinearOrderClass.{0} ℚ ∧
      {M ∈ Language.order.age ℚ | Nonempty M} = finiteNonemptyLinearOrderClass.{0} := by
  intro _; have : Language.OrderedStructure Language.order ℚ := ⟨fun _ ↦ Iff.rfl⟩
  have hage : Language.order.age ℚ = finiteLinearOrderClass.{0} := Language.dlo_age ℚ
  refine ⟨Language.isUltrahomogeneous_rat_order, hage,
    Language.isFraisseLimit_of_countable_nonempty_dlo ℚ, ?_⟩
  ext M; change M ∈ Language.order.age ℚ ∧ Nonempty M ↔ M ∈ finiteNonemptyLinearOrderClass.{0}
  rw [hage, mem_finiteLinearOrderClass_iff, mem_finiteNonemptyLinearOrderClass_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h3⟩, h2⟩⟩

/-- `finiteNonemptyLinearOrderClass` fails HP in `Language.order` due to `⊥`. -/
theorem not_hasHereditaryProperty_finiteNonemptyLinearOrderClass :
    ¬ HasHereditaryProperty Language.order finiteNonemptyLinearOrderClass.{w} := fun hHP ↦ by
  let := Language.orderStructure (ULift.{w} Unit)
  let M : Bundled.{w} Language.order.Structure := Bundled.mk (ULift.{w} Unit)
  have hM : M ∈ finiteNonemptyLinearOrderClass.{w} :=
    (mem_finiteNonemptyLinearOrderClass_iff M).mpr ⟨inferInstance, ⟨⟨()⟩⟩,
      Language.model_linearOrder⟩
  obtain ⟨⟨_, hx⟩⟩ := (mem_finiteNonemptyLinearOrderClass_iff _).mp
    (hHP M hM (age.fg_substructure (fg_closure Set.finite_empty))) |>.2.1
  exact Substructure.closure_induction (p := fun _ ↦ False) hx (fun _ h ↦ h)
    (fun {n} f _ _ ↦ isEmptyElim f)

/-- Every countable linear order embeds into `(ℚ, ≤)`. -/
theorem countable_linearOrder_embeds_rat (M : Type) [Countable M] [Language.order.Structure M]
    (hM : M ⊨ Language.order.linearOrderTheory) :
    let := Language.orderStructure ℚ
    Nonempty (M ↪[Language.order] ℚ) := by
  intro _
  refine (nonempty_embedding_iff_age_subset_of_countable rat_order_fraisseLimit.1).mpr ?_
  intro N ⟨hNfg, ⟨e⟩⟩; rw [rat_order_fraisseLimit.2.1, mem_finiteLinearOrderClass_iff]
  exact ⟨hNfg.finite, Theory.IsUniversal.models_of_embedding e⟩

/-- Every finite nonempty linear order embeds into `(ℚ, ≤)`. -/
theorem finiteNonemptyLinearOrderClass_embeds_rat
    (M : Bundled.{0} Language.order.Structure) (hM : M ∈ finiteNonemptyLinearOrderClass.{0}) :
    let := Language.orderStructure ℚ
    Nonempty (M ↪[Language.order] ℚ) := by
  intro _; have : Countable M := have := hM.1; inferInstance
  exact countable_linearOrder_embeds_rat M hM.2.2

/-- `dlo` is `ℵ₀`-categorical and every countable nonempty model is isomorphic to `(ℚ, ≤)`. -/
theorem dlo_fraisse_and_aleph0_categorical (M : Type) [Language.order.Structure M] [Countable M]
    [Nonempty M] [M ⊨ Language.order.dlo] :
    Language.IsFraisseLimit finiteLinearOrderClass.{0} M ∧
      Cardinal.Categorical (ℵ₀) Language.order.dlo ∧
      (let := Language.orderStructure ℚ; Nonempty (M ≃[Language.order] ℚ)) := by
  have hM : Language.IsFraisseLimit finiteLinearOrderClass.{0} M := by
    rw [finiteLinearOrderClass_def]; exact Language.isFraisseLimit_of_countable_nonempty_dlo M
  refine ⟨hM, Language.aleph0_categorical_dlo, ?_⟩
  intro _; exact hM.nonempty_equiv rat_order_fraisseLimit.2.2.1

/-- Any countable nonempty DLO without endpoints in universe `w` is order isomorphic to `ℚ`. -/
theorem rat_orderIso_of_countable_nonempty_dlo (M : Type w) [LinearOrder M] [Countable M]
    [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M] : Nonempty (M ≃o ℚ) := by
  let := Language.orderStructure M; let := Language.orderStructure ℚ
  have : Language.OrderedStructure Language.order M := ⟨fun _ ↦ Iff.rfl⟩
  have : Language.OrderedStructure Language.order ℚ := ⟨fun _ ↦ Iff.rfl⟩
  obtain ⟨e, -⟩ := Language.equiv_between_cg
    (L := Language.order) (M := M) (N := ℚ) Structure.cg_of_countable Structure.cg_of_countable
    (default : Language.order.FGEquiv M ℚ)
    (Language.dlo_isExtensionPair M ℚ) (Language.dlo_isExtensionPair ℚ M)
  let := Language.StrongHomClass.toOrderIsoClass Language.order M ℚ (M ≃[Language.order] ℚ)
  exact ⟨OrderIso.ofClass e⟩

/-- `(ℚ, <)` in `Language.strictOrder` is ultrahomogeneous and unique among countable DLOs. -/
theorem rat_strictOrder_ultrahomogeneous_and_unique :
    (let := Language.strictOrderStructure ℚ; IsUltrahomogeneous Language.strictOrder ℚ) ∧
      ∀ (M : Type w) [Language.strictOrder.Structure M] [Countable M] [Nonempty M],
        M ⊨ Language.strictDLO Language.strictOrder →
        let := Language.strictOrderStructure ℚ; Nonempty (M ≃[Language.strictOrder] ℚ) := by
  constructor
  · intro _ S hS f
    let := Language.orderStructure ℚ
    have hSfin : Finite S := (Substructure.fg_iff_structure_fg S |>.mp hS).finite
    have f_strict : StrictMono f := fun a b hab ↦
      (f.map_rel Language.IsStrictOrdered.ltSymb ![a, b]).mpr hab
    let strS := Language.orderStructure S
    let sEmb : @Language.Embedding Language.order S ℚ strS (Language.orderStructure ℚ) :=
      { toFun := Subtype.val, inj' := Subtype.val_injective, map_fun' := fun fn ↦ isEmptyElim fn,
        map_rel' := fun {_} r xs ↦ by cases r; rw [fin2_eq xs]; rfl }
    let fEmb : @Language.Embedding Language.order S ℚ strS (Language.orderStructure ℚ) :=
      { toFun := f, inj' := f.injective, map_fun' := fun fn ↦ isEmptyElim fn,
        map_rel' := fun {_} r xs ↦ by
          cases r; rw [fin2_eq xs]; change f (xs 0) ≤ f (xs 1) ↔ xs 0 ≤ xs 1
          rw [le_iff_lt_or_eq, le_iff_lt_or_eq, f.injective.eq_iff, f_strict.lt_iff_lt] }
    obtain ⟨σ, hσ⟩ := @IsUltrahomogeneous.exists_aut_comp_eq Language.order ℚ
      (Language.orderStructure ℚ) rat_order_fraisseLimit.1 S strS
      (@Structure.FG.of_finite Language.order S strS hSfin) sEmb fEmb
    let := Language.StrongHomClass.toOrderIsoClass Language.order ℚ ℚ (ℚ ≃[Language.order] ℚ)
    let σOrd : ℚ ≃o ℚ := OrderIso.ofClass σ
    refine ⟨⟨σOrd.toEquiv, fun fn ↦ isEmptyElim fn,
      fun {_} r xs ↦ by cases r; rw [fin2_eq xs]; exact σOrd.lt_iff_lt⟩,
      Embedding.ext fun x ↦ (DFunLike.congr_fun hσ x).symm⟩
  · intro M _ _ _ hM _
    let := Language.linearOrderOfModelStrictLinearOrder Language.strictOrder M
    obtain ⟨_, _, _, _⟩ :=
      (Language.model_strictDLO_iff (L := Language.strictOrder) (M := M)).mp hM
    obtain ⟨e⟩ := rat_orderIso_of_countable_nonempty_dlo M
    exact ⟨⟨e.toEquiv, fun fn ↦ isEmptyElim fn,
      fun {_} r xs ↦ by cases r; rw [fin2_eq xs]; exact e.lt_iff_lt⟩⟩

end CantorDLO

/-! ### 4. Rado Random Graph Instantiation -/

section RadoGraphSection

/-- The class of finite simple graphs in universe `w`. -/
def finiteSimpleGraphClass : Set (Bundled.{w} Language.graph.Structure) :=
  {G | Finite G ∧ G ⊨ Language.Theory.simpleGraph}

/-- Definitional unfolding of `finiteSimpleGraphClass`. -/
theorem finiteSimpleGraphClass_def :
    finiteSimpleGraphClass.{w} = {G : Bundled.{w} Language.graph.Structure |
      Finite G ∧ G ⊨ Language.Theory.simpleGraph} := by unfold finiteSimpleGraphClass; rfl

/-- Membership characterization for `finiteSimpleGraphClass`. -/
@[simp] theorem mem_finiteSimpleGraphClass_iff (G : Bundled.{w} Language.graph.Structure) :
    G ∈ finiteSimpleGraphClass.{w} ↔ Finite G ∧ G ⊨ Language.Theory.simpleGraph := by
  rw [finiteSimpleGraphClass_def]; rfl

private def embCastLeft {L : Language.{u, v}} {A B : Type*} {SA₁ SA₂ : L.Structure A}
    {SB : L.Structure B} (h : SA₁ = SA₂) (e : @Language.Embedding L A B SA₁ SB) :
    @Language.Embedding L A B SA₂ SB := h ▸ e

private lemma embCastLeft_apply {L : Language.{u, v}} {A B : Type*} {SA₁ SA₂ : L.Structure A}
    {SB : L.Structure B} (h : SA₁ = SA₂) (e : @Language.Embedding L A B SA₁ SB) (a : A) :
    embCastLeft h e a = e a := by subst h; rfl

private def equivCastRight {L : Language.{u, v}} {A B : Type*} {SA : L.Structure A}
    {SB₁ SB₂ : L.Structure B} (h : SB₁ = SB₂) (e : @Language.Equiv L A B SA SB₁) :
    @Language.Equiv L A B SA SB₂ := h ▸ e

private lemma map_adj_iff {V W : Type*} [Language.graph.Structure V] [Language.graph.Structure W]
    (e : V ↪[Language.graph] W) (x y : V) :
    RelMap Language.adj ![e x, e y] ↔ RelMap Language.adj ![x, y] := by
  have h : (⇑e ∘ ![x, y]) = ![e x, e y] := fin2_eq _
  simpa [h] using e.map_rel Language.adj ![x, y]

private def graphEmbToLang {V : Type w₁} {W : Type w₂} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ↪g H) : @Language.Embedding Language.graph V W G.structure H.structure :=
  let _ := G.structure; let _ := H.structure
  { toFun := e, inj' := e.injective, map_fun' := fun fn ↦ isEmptyElim fn,
    map_rel' := fun {_} r xs ↦ by cases r; rw [fin2_eq xs]; exact e.map_rel_iff }

private def langEmbToGraph {V : Type w₁} {W : Type w₂} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : @Language.Embedding Language.graph V W G.structure H.structure) : G ↪g H :=
  let _ := G.structure; let _ := H.structure
  { toFun := e, inj' := e.injective, map_rel_iff' := fun {a b} ↦ map_adj_iff e a b }

/-- `finiteSimpleGraphClass` is nonempty, finitely generated, and essentially countable. -/
theorem finiteSimpleGraphClass_base_properties :
    finiteSimpleGraphClass.{w}.Nonempty ∧
      (∀ G ∈ finiteSimpleGraphClass.{w}, Structure.FG Language.graph G) ∧
      (Quotient.mk' '' finiteSimpleGraphClass.{w}).Countable := by
  classical
  refine ⟨?_, fun G hG ↦ ?_, ?_⟩
  · let str := (⊥ : SimpleGraph (ULift.{w} Unit)).structure; let := str
    exact ⟨⟨ULift.{w} Unit, str⟩,
      (mem_finiteSimpleGraphClass_iff _).mpr ⟨inferInstance, Language.simpleGraph_model _⟩⟩
  · have := (mem_finiteSimpleGraphClass_iff G).mp hG |>.1; exact Structure.FG.of_finite
  · have hcntSG : ∀ n : ℕ, Countable (SimpleGraph (Fin n)) := fun n ↦
      Function.Embedding.countable ⟨fun (H : SimpleGraph (Fin n)) (p : Fin n × Fin n) ↦
        @decide (H.Adj p.1 p.2) (Classical.propDecidable _), fun _ _ h ↦ by
          ext u v; simpa using congr_fun h (u, v)⟩
    let rep : (Σ n : ℕ, SimpleGraph (Fin n)) →
        Quotient (Language.equivSetoid (L := Language.graph)) := fun ⟨n, H⟩ ↦
      ⟦⟨ULift.{w} (Fin n), (H.comap Equiv.ulift).structure⟩⟧
    refine (Set.countable_range rep).mono ?_; rintro _ ⟨G, hG, rfl⟩
    obtain ⟨_, hmod⟩ := (mem_finiteSimpleGraphClass_iff G).mp hG
    have : Fintype G := Fintype.ofFinite G; have := hmod
    let SG := Language.simpleGraphOfStructure G
    let H := SG.comap (Fintype.equivFin G).symm
    let gIso : (H.comap Equiv.ulift) ≃g SG :=
      ⟨Equiv.ulift.trans (Fintype.equivFin G).symm, Iff.rfl⟩
    exact ⟨⟨Fintype.card G, H⟩, Quotient.sound
      ⟨equivCastRight Language.structure_simpleGraphOfStructure gIso.toLanguageEquiv⟩⟩

/-- Direct proof that `finiteSimpleGraphClass` satisfies `HasHereditaryProperty`. -/
theorem hasHereditaryProperty_finiteSimpleGraphClass :
    HasHereditaryProperty Language.graph finiteSimpleGraphClass.{w} := fun G hG _ hH ↦ by
  obtain ⟨hGfin, hGmod⟩ := (mem_finiteSimpleGraphClass_iff G).mp hG
  have := hGfin; have := hGmod; obtain ⟨e⟩ := hH.2
  refine (mem_finiteSimpleGraphClass_iff _).mpr ⟨Finite.of_injective e e.injective, ?_⟩
  rw [Language.Theory.simpleGraph_model_iff]
  have hGrel := (Language.Theory.simpleGraph_model_iff (V := G)).mp hGmod
  exact ⟨⟨fun x hx ↦ hGrel.1.irrefl (e x) ((map_adj_iff e x x).mpr hx)⟩,
    ⟨fun x y hxy ↦ (map_adj_iff e y x).mp
      (hGrel.2.symm (e x) (e y) ((map_adj_iff e x y).mpr hxy))⟩⟩

/-- Direct proof that `finiteSimpleGraphClass` satisfies `HasJointEmbedding` via `G₁ ⊕g G₂`. -/
theorem hasJointEmbedding_finiteSimpleGraphClass :
    HasJointEmbedding Language.graph finiteSimpleGraphClass.{w} := fun G hG H hH ↦ by
  obtain ⟨_, hGmod⟩ := (mem_finiteSimpleGraphClass_iff G).mp hG
  obtain ⟨_, hHmod⟩ := (mem_finiteSimpleGraphClass_iff H).mp hH
  have := hGmod; have := hHmod
  let S₁ := Language.simpleGraphOfStructure G; let S₂ := Language.simpleGraphOfStructure H
  let Ssum := S₁ ⊕g S₂; let strSum := Ssum.structure; let := strSum
  refine ⟨⟨G ⊕ H, strSum⟩,
    (mem_finiteSimpleGraphClass_iff _).mpr ⟨inferInstance, Language.simpleGraph_model Ssum⟩,
    ⟨embCastLeft Language.structure_simpleGraphOfStructure
      (graphEmbToLang SimpleGraph.Embedding.sumInl)⟩,
    ⟨embCastLeft Language.structure_simpleGraphOfStructure
      (graphEmbToLang SimpleGraph.Embedding.sumInr)⟩⟩

private lemma amalg_adj_cross {A B C : Type*} {f : A → B} {g : A → C}
    (hf : Function.Injective f) (hg : Function.Injective g)
    {RA : A → A → Prop} {RB : B → B → Prop} {RC : C → C → Prop}
    (hfR : ∀ a₁ a₂, RB (f a₁) (f a₂) ↔ RA a₁ a₂)
    (hgR : ∀ a₁ a₂, RC (g a₁) (g a₂) ↔ RA a₁ a₂) {b₁ b₂ : B} {c₁ c₂ : C}
    (h1 : Quotient.mk (amalgSetoid f g hf hg) (.inl b₁) = Quotient.mk _ (.inr c₁))
    (h2 : Quotient.mk (amalgSetoid f g hf hg) (.inl b₂) = Quotient.mk _ (.inr c₂)) :
    RB b₁ b₂ ↔ RC c₁ c₂ := by
  rcases Quotient.exact h1 with ⟨a₁, ha₁, hb₁⟩; rcases Quotient.exact h2 with ⟨a₂, ha₂, hb₂⟩
  rw [← ha₁, ← ha₂, ← hb₁, ← hb₂, hfR, hgR]

/-- Direct proof that `finiteSimpleGraphClass` satisfies `HasAmalgamationProperty`. -/
theorem hasAmalgamationProperty_finiteSimpleGraphClass :
    HasAmalgamationProperty Language.graph finiteSimpleGraphClass.{w} := by
  classical
  intro A B C f g hA hB hC
  obtain ⟨_, hAmod⟩ := (mem_finiteSimpleGraphClass_iff A).mp hA
  obtain ⟨_, hBmod⟩ := (mem_finiteSimpleGraphClass_iff B).mp hB
  obtain ⟨_, hCmod⟩ := (mem_finiteSimpleGraphClass_iff C).mp hC
  have := hAmod; have := hBmod; have := hCmod
  let GA := Language.simpleGraphOfStructure A; let GB := Language.simpleGraphOfStructure B
  let GC := Language.simpleGraphOfStructure C
  have hf_adj : ∀ a₁ a₂ : A, GB.Adj (f a₁) (f a₂) ↔ GA.Adj a₁ a₂ := fun a₁ a₂ ↦ map_adj_iff f a₁ a₂
  have hg_adj : ∀ a₁ a₂ : A, GC.Adj (g a₁) (g a₂) ↔ GA.Adj a₁ a₂ := fun a₁ a₂ ↦ map_adj_iff g a₁ a₂
  let s := amalgSetoid f g f.injective g.injective; let Q := Quotient s
  let GQ : SimpleGraph Q :=
    { Adj := fun q₁ q₂ ↦
        (∃ b₁ b₂ : B, Quotient.mk s (.inl b₁) = q₁ ∧ Quotient.mk s (.inl b₂) = q₂ ∧ GB.Adj b₁ b₂) ∨
        (∃ c₁ c₂ : C, Quotient.mk s (.inr c₁) = q₁ ∧ Quotient.mk s (.inr c₂) = q₂ ∧ GC.Adj c₁ c₂)
      symm := ⟨fun {q₁ q₂} h ↦ h.elim
        (fun ⟨b₁, b₂, h1, h2, ha⟩ ↦ Or.inl ⟨b₂, b₁, h2, h1, ha.symm⟩)
        (fun ⟨c₁, c₂, h1, h2, ha⟩ ↦ Or.inr ⟨c₂, c₁, h2, h1, ha.symm⟩)⟩
      loopless := ⟨fun {q} h ↦ h.elim
        (fun ⟨b₁, b₂, h1, h2, ha⟩ ↦ GB.loopless.irrefl b₁ (Quotient.exact (h1.trans h2.symm) ▸ ha))
        (fun ⟨c₁, c₂, h1, h2, ha⟩ ↦
          GC.loopless.irrefl c₁ (Quotient.exact (h1.trans h2.symm) ▸ ha))⟩ }
  let eB : GB ↪g GQ :=
    { toFun := fun b ↦ Quotient.mk s (.inl b), inj' := fun _ _ h ↦ Quotient.exact h,
      map_rel_iff' := fun {b₁ b₂} ↦ ⟨fun h ↦ h.elim
        (fun ⟨b₁', b₂', h1, h2, ha⟩ ↦
          (Quotient.exact h1 ▸ Quotient.exact h2 ▸ ha : GB.Adj b₁ b₂))
        (fun ⟨c₁, c₂, h1, h2, ha⟩ ↦
          (amalg_adj_cross f.injective g.injective hf_adj hg_adj h1.symm h2.symm).mpr ha),
        fun ha ↦ Or.inl ⟨b₁, b₂, rfl, rfl, ha⟩⟩ }
  let eC : GC ↪g GQ :=
    { toFun := fun c ↦ Quotient.mk s (.inr c), inj' := fun _ _ h ↦ Quotient.exact h,
      map_rel_iff' := fun {c₁ c₂} ↦ ⟨fun h ↦ h.elim
        (fun ⟨b₁, b₂, h1, h2, ha⟩ ↦
          (amalg_adj_cross f.injective g.injective hf_adj hg_adj h1 h2).mp ha)
        (fun ⟨c₁', c₂', h1, h2, ha⟩ ↦
          (Quotient.exact h1 ▸ Quotient.exact h2 ▸ ha : GC.Adj c₁ c₂)),
        fun ha ↦ Or.inr ⟨c₁, c₂, rfl, rfl, ha⟩⟩ }
  let strQ := GQ.structure; let := strQ
  refine ⟨⟨Q, strQ⟩,
    embCastLeft Language.structure_simpleGraphOfStructure (graphEmbToLang eB),
    embCastLeft Language.structure_simpleGraphOfStructure (graphEmbToLang eC),
    (mem_finiteSimpleGraphClass_iff _).mpr ⟨inferInstance, Language.simpleGraph_model GQ⟩,
    Embedding.ext fun a ↦ ?_⟩
  simp only [Embedding.comp_apply, embCastLeft_apply]
  exact Quotient.sound (s := s) (show amalgRel f g (.inl (f a)) (.inr (g a)) from ⟨a, rfl, rfl⟩)

/-- The class of finite simple graphs in universe `w` is a Fraïssé class. -/
theorem isFraisseClass_finiteSimpleGraphClass :
    IsFraisseClass Language.graph finiteSimpleGraphClass.{w} :=
  ⟨finiteSimpleGraphClass_base_properties.1, finiteSimpleGraphClass_base_properties.2.1,
    finiteSimpleGraphClass_base_properties.2.2, hasHereditaryProperty_finiteSimpleGraphClass,
    hasJointEmbedding_finiteSimpleGraphClass, hasAmalgamationProperty_finiteSimpleGraphClass⟩

/-- Any countable simple graph with `HasExtensionProperty` is ultrahomogeneous. -/
theorem isUltrahomogeneous_of_hasExtensionProperty {V : Type w} [Countable V]
    {G : SimpleGraph V} (hG : G.HasExtensionProperty) :
    let := G.structure; IsUltrahomogeneous Language.graph V := by
  intro _; exact (isUltrahomogeneous_iff_isExtensionPair Structure.cg_of_countable).mpr
    (hG.isExtensionPair G)

/-- Any simple graph with `HasExtensionProperty` has age `finiteSimpleGraphClass`. -/
theorem age_eq_finiteSimpleGraphClass_of_hasExtensionProperty {V : Type w}
    {G : SimpleGraph V} (hG : G.HasExtensionProperty) :
    let := G.structure; Language.graph.age V = finiteSimpleGraphClass.{w} := by
  intro _; have : IsEmpty (Language.graph.Relations 0) := ⟨fun r ↦ by cases r⟩
  ext H
  refine ⟨fun ⟨hHfg, ⟨e⟩⟩ ↦ ?_, fun hH ↦ ?_⟩
  · refine (mem_finiteSimpleGraphClass_iff H).mpr ⟨hHfg.finite, ?_⟩
    rw [Language.Theory.simpleGraph_model_iff]
    exact ⟨⟨fun x hx ↦ G.loopless.irrefl (e x) ((map_adj_iff e x x).mpr hx)⟩,
      ⟨fun x y hxy ↦ (map_adj_iff e y x).mp
        (G.symm.symm (e x) (e y) ((map_adj_iff e x y).mpr hxy))⟩⟩
  · obtain ⟨hHfin, hHmod⟩ := (mem_finiteSimpleGraphClass_iff H).mp hH
    have := hHfin; have := hHmod; let SH := Language.simpleGraphOfStructure H
    obtain ⟨e, -⟩ := @Language.embedding_from_cg Language.graph H V SH.structure G.structure
      (@Structure.cg_of_countable Language.graph H SH.structure inferInstance)
      (@default (@Language.FGEquiv Language.graph H V SH.structure G.structure)
        (@Language.inhabited_FGEquiv_of_IsEmpty_Constants_and_Relations
          Language.graph H V SH.structure G.structure inferInstance inferInstance))
      (hG.isExtensionPair SH)
    exact ⟨Structure.FG.of_finite, ⟨embCastLeft Language.structure_simpleGraphOfStructure e⟩⟩

/-- For countable simple graphs, being a Fraïssé limit is equivalent to `HasExtensionProperty`. -/
theorem isFraisseLimit_graph_iff_hasExtensionProperty {V : Type w} [Countable V]
    (G : SimpleGraph V) :
    (let := G.structure; Language.IsFraisseLimit finiteSimpleGraphClass.{w} V) ↔
      G.HasExtensionProperty := by
  let := G.structure
  refine ⟨fun h ↦ SimpleGraph.hasExtensionProperty_def.mpr fun s t hst ↦ ?_,
    fun hG ↦ ⟨isUltrahomogeneous_of_hasExtensionProperty hG,
      age_eq_finiteSimpleGraphClass_of_hasExtensionProperty hG⟩⟩
  classical
  let S : Language.graph.Substructure V := closure Language.graph (↑(s ∪ t) : Set V)
  have hSfg : S.FG := fg_closure (s ∪ t).finite_toSet
  have hSfin : Finite S := (Substructure.fg_iff_structure_fg S |>.mp hSfg).finite
  let G' : SimpleGraph (Option S) :=
    { Adj := fun x y ↦ match x, y with
        | none, some u | some u, none => u.1 ∈ s
        | some u, some v => G.Adj u.1 v.1 | none, none => False
      symm := ⟨fun {x y} h ↦ by cases x <;> cases y <;> first | exact h | exact h.symm⟩
      loopless := ⟨fun {x} h ↦ match x with | none => h | some _ => G.loopless.irrefl _ h⟩ }
  let strG' := G'.structure; let := strG'
  have hG'age : ⟨Option S, strG'⟩ ∈ Language.graph.age V :=
    h.age.symm ▸ (mem_finiteSimpleGraphClass_iff _).mpr ⟨inferInstance,
      Language.simpleGraph_model G'⟩
  obtain ⟨emb⟩ := hG'age.2
  let someEmb : S ↪[Language.graph] Option S :=
    { toFun := Option.some, inj' := Option.some_injective _, map_fun' := fun fn ↦ isEmptyElim fn,
      map_rel' := fun {_} r xs ↦ by cases r; rw [fin2_eq xs]; rfl }
  obtain ⟨σ, hσ⟩ := IsUltrahomogeneous.exists_aut_comp_eq h.ultrahomogeneous
    ((Substructure.fg_iff_structure_fg S).mp hSfg) (emb.comp someEmb) S.subtype
  let z : V := σ (emb none)
  have hmemS : ∀ u ∈ s ∪ t, u ∈ S := fun u hu ↦ subset_closure hu
  have hadj_s_or_t : ∀ u ∈ s ∪ t, G.Adj z u ↔ u ∈ s := fun u hu ↦ by
    have hσu : σ (emb (some ⟨u, hmemS u hu⟩)) = u := DFunLike.congr_fun hσ ⟨u, hmemS u hu⟩
    have hmap := map_adj_iff σ.toEmbedding (emb none) (emb (some ⟨u, hmemS u hu⟩))
    change G.Adj (σ (emb none)) (σ (emb (some _))) ↔ G.Adj (emb none) (emb (some _)) at hmap
    exact ((hσu ▸ hmap).trans (map_adj_iff emb none (some ⟨u, hmemS u hu⟩)))
  refine ⟨z, fun hzt ↦ ?_, fun u hu ↦ (hadj_s_or_t u (Finset.mem_union_left t hu)).mpr hu,
    fun w hw hadj ↦ ?_⟩
  · cases emb.injective (σ.injective (DFunLike.congr_fun hσ ⟨z,
      hmemS z (Finset.mem_union_right s hzt)⟩))
  · exact Finset.disjoint_right.mp hst hw ((hadj_s_or_t w (Finset.mem_union_right s hw)).mp hadj)

/-- **Rado Graph Theorem**: `TauCeti.radoGraph` is a Fraïssé limit of finite simple graphs. -/
theorem radoRandomGraph_fraisseLimit :
    (let := TauCeti.radoGraph.structure; IsUltrahomogeneous Language.graph ℕ ∧
      Language.graph.age ℕ = finiteSimpleGraphClass.{0} ∧
      Language.IsFraisseLimit finiteSimpleGraphClass.{0} ℕ ∧
      TauCeti.internalScottRank (L := Language.graph) ℕ = 1) := by
  let := TauCeti.radoGraph.structure
  have hF := (isFraisseLimit_graph_iff_hasExtensionProperty TauCeti.radoGraph).mpr
    TauCeti.hasExtensionProperty_radoGraph
  exact ⟨hF.ultrahomogeneous, hF.age, hF, hF.internalScottRank_eq_one⟩

/-- **Countable Universality**: every countable simple graph embeds into `TauCeti.radoGraph`. -/
theorem countable_universal_radoGraph {V : Type w} [Countable V] (G : SimpleGraph V) :
    Nonempty (G ↪g TauCeti.radoGraph) ∧
      (let := G.structure; let := TauCeti.radoGraph.structure
        Nonempty (V ↪[Language.graph] ℕ)) := by
  let := G.structure; let := TauCeti.radoGraph.structure
  have : IsEmpty (Language.graph.Relations 0) := ⟨fun r ↦ by cases r⟩
  obtain ⟨e, -⟩ := Language.embedding_from_cg (L := Language.graph) (M := V) (N := ℕ)
    Structure.cg_of_countable default (TauCeti.hasExtensionProperty_radoGraph.isExtensionPair G)
  exact ⟨⟨langEmbToGraph e⟩, ⟨e⟩⟩

/-- Isomorphism between `TauCeti.radoGraph` and `SimpleGraph.radoPrimesGraph`. -/
theorem radoRandomGraph_iso_radoPrimesGraph :
    Nonempty (TauCeti.radoGraph ≃g SimpleGraph.radoPrimesGraph) ∧
      (let := TauCeti.radoGraph.structure; let := SimpleGraph.radoPrimesGraph.structure
        Nonempty (ℕ ≃[Language.graph] SimpleGraph.RadoPrime) ∧
          Language.IsFraisseLimit finiteSimpleGraphClass.{0} SimpleGraph.RadoPrime) := by
  obtain ⟨e⟩ := SimpleGraph.nonempty_iso_radoPrimesGraph_radoGraph
  let := TauCeti.radoGraph.structure; let := SimpleGraph.radoPrimesGraph.structure
  exact ⟨⟨e.symm⟩, ⟨e.symm.toLanguageEquiv⟩,
    (isFraisseLimit_graph_iff_hasExtensionProperty SimpleGraph.radoPrimesGraph).mpr
      SimpleGraph.hasExtensionProperty_radoPrimesGraph⟩

end RadoGraphSection

/-! ### 5. Non-Vacuity and Axiom Independence Witnesses -/

section Witnesses

/-- The class of finite pure sets (structures in `Language.empty`) in universe `w`. -/
def finiteEmptyClass : Set (Bundled.{w} Language.empty.Structure) := {S | Finite S}

/-- Definitional unfolding of `finiteEmptyClass`. -/
theorem finiteEmptyClass_def :
    finiteEmptyClass.{w} = {S : Bundled.{w} Language.empty.Structure | Finite S} := by
  unfold finiteEmptyClass; rfl

/-- Membership characterization for `finiteEmptyClass`. -/
@[simp] theorem mem_finiteEmptyClass_iff (S : Bundled.{w} Language.empty.Structure) :
    S ∈ finiteEmptyClass.{w} ↔ Finite S := by rw [finiteEmptyClass_def]; rfl

/-- Positive Fraïssé witnesses for empty, linear order, and simple graph classes. -/
private theorem positive_fraisse_witnesses :
    (IsFraisseClass Language.empty finiteEmptyClass.{0} ∧
      (let := (Language.emptyStructure : Language.empty.Structure ℕ);
        IsUltrahomogeneous Language.empty ℕ ∧ Language.IsFraisseLimit finiteEmptyClass.{0} ℕ)) ∧
      IsFraisseClass Language.order finiteLinearOrderClass.{0} ∧
      IsFraisseClass Language.graph finiteSimpleGraphClass.{0} ∧ Nonempty (Fin 3 ↪o ℚ) ∧
      (let := TauCeti.radoGraph.structure;
        Nonempty (Language.PathThreeVertex ↪[Language.graph] ℕ)) := by
  let := (Language.emptyStructure : Language.empty.Structure ℕ)
  have hE : Language.IsFraisseLimit finiteEmptyClass.{0} ℕ :=
    Language.empty.isFraisseLimit_of_countable_infinite ℕ
  refine ⟨⟨IsFraisseClass.of_isFraisse Language.empty.isFraisse_finite, hE.ultrahomogeneous, hE⟩,
    isFraisseClass_finiteLinearOrderClass, isFraisseClass_finiteSimpleGraphClass,
    ⟨⟨⟨fun i : Fin 3 ↦ (i : ℚ), fun _ _ h ↦ Fin.ext (Nat.cast_injective h)⟩,
      fun {_ _} ↦ Nat.cast_le⟩⟩, (countable_universal_radoGraph Language.pathThreeVertexGraph).2⟩

/-- **Independence of Amalgamation (`HP + JEP ⇏ AP`)** via `PathThreeVertex` ($P_3$). -/
theorem pathThreeVertex_age_hp_jep_not_ap :
    HasHereditaryProperty Language.graph (Language.graph.age Language.PathThreeVertex) ∧
      HasJointEmbedding Language.graph (Language.graph.age Language.PathThreeVertex) ∧
      ¬ HasAmalgamationProperty Language.graph (Language.graph.age Language.PathThreeVertex) ∧
      ¬ IsFraisseClass Language.graph (Language.graph.age Language.PathThreeVertex) :=
  ⟨Language.hereditary_age_pathThreeVertex, Language.jointEmbedding_age_pathThreeVertex,
   Language.not_amalgamation_age_pathThreeVertex,
   fun h ↦ Language.not_isFraisse_age_pathThreeVertex h.isFraisse⟩

/-- Direct witness that `PathThreeVertex` ($P_3$) is not ultrahomogeneous. -/
theorem not_isUltrahomogeneous_pathThreeVertex :
    ¬ IsUltrahomogeneous Language.graph Language.PathThreeVertex := fun hUH ↦
  Language.not_amalgamation_age_pathThreeVertex hUH.amalgamation_age

/-- `(ℕ, ≤)` has a Fraïssé age (`finiteLinearOrderClass.{0}`) yet is not ultrahomogeneous. -/
theorem nat_order_age_fraisse_not_ultrahomogeneous :
    let := Language.orderStructure ℕ
    Language.order.age ℕ = finiteLinearOrderClass.{0} ∧
      IsFraisseClass Language.order (Language.order.age ℕ) ∧
      ¬ IsUltrahomogeneous Language.order ℕ := by
  classical
  let := Language.orderStructure ℕ
  have : Language.OrderedStructure Language.order ℕ := ⟨fun _ ↦ Iff.rfl⟩
  have hage : Language.order.age ℕ = finiteLinearOrderClass.{0} := by
    ext M
    refine ⟨fun ⟨hMfg, ⟨e⟩⟩ ↦ (mem_finiteLinearOrderClass_iff M).mpr
      ⟨hMfg.finite, Theory.IsUniversal.models_of_embedding e⟩, fun hM ↦ ?_⟩
    obtain ⟨_, _⟩ := (mem_finiteLinearOrderClass_iff M).mp hM
    have : Fintype M := Fintype.ofFinite M; let := Language.order.linearOrderOfModels M
    have : Language.OrderedStructure Language.order M := ⟨fun xs ↦ by rw [fin2_eq xs]; rfl⟩
    let embNat : M ↪o ℕ := (Fintype.orderIsoFinOfCardEq M rfl).symm.toOrderEmbedding.trans
      ⟨⟨Fin.val, Fin.val_injective⟩, fun {_ _} ↦ Iff.rfl⟩
    exact ⟨Structure.FG.of_finite, ⟨StrongHomClass.toEmbedding embNat⟩⟩
  refine ⟨hage, hage ▸ isFraisseClass_finiteLinearOrderClass, fun hUH ↦ ?_⟩
  let S : Language.order.Substructure ℕ := closure Language.order ({1} : Set ℕ)
  have hS_eq : ∀ x : S, x.1 = 1 := fun x ↦ by
    have hx : x.1 ∈ (closure Language.order ({1} : Set ℕ) : Set ℕ) := x.2
    rw [closure_eq_of_isRelational Language.order ({1} : Set ℕ)] at hx
    exact Set.mem_singleton_iff.mp hx
  obtain ⟨σ, hσ⟩ := hUH S (fg_closure (Set.finite_singleton 1))
    { toFun := fun _ ↦ 0, inj' := fun x y _ ↦ Subtype.ext ((hS_eq x).trans (hS_eq y).symm),
      map_fun' := fun fn ↦ isEmptyElim fn, map_rel' := fun {_} r xs ↦ by
        cases r; change (0 : ℕ) ≤ 0 ↔ (xs 0).1 ≤ (xs 1).1; simp [hS_eq] }
  have hσ1 : σ 1 = 0 := (DFunLike.congr_fun hσ ⟨1, subset_closure (Set.mem_singleton 1)⟩).symm
  have hmono : σ 0 ≤ σ 1 := (Language.HomClass.monotone σ) (Nat.zero_le 1)
  have hne : σ 0 ≠ σ 1 := fun h ↦ by cases σ.injective h
  rw [hσ1] at hmono hne; omega

/-- Signature with one constant symbol and one unary relation symbol. -/
@[expose] def constBoolLang : Language.{0, 0} where
  Functions | 0 => Unit | _ => Empty
  Relations | 1 => Unit | _ => Empty

/-- Definitional unfolding of `constBoolLang`. -/
theorem constBoolLang_def :
    constBoolLang = ⟨fun | 0 => Unit | _ => Empty, fun | 1 => Unit | _ => Empty⟩ := by
  unfold constBoolLang; rfl

/-- Finite `constBoolLang`-structures where the unary predicate holds everywhere or nowhere. -/
def constBoolUniformClass : Set (Bundled.{0} constBoolLang.Structure) :=
  {M | Finite M ∧ ((∀ x : M, RelMap (L := constBoolLang) (n := 1) () ![x]) ∨
    (∀ x : M, ¬ RelMap (L := constBoolLang) (n := 1) () ![x]))}

/-- Definitional unfolding of `constBoolUniformClass`. -/
theorem constBoolUniformClass_def :
    constBoolUniformClass = {M : Bundled.{0} constBoolLang.Structure | Finite M ∧
      ((∀ x : M, RelMap (L := constBoolLang) (n := 1) () ![x]) ∨
        (∀ x : M, ¬ RelMap (L := constBoolLang) (n := 1) () ![x]))} := by
  unfold constBoolUniformClass; rfl

/-- Membership characterization for `constBoolUniformClass`. -/
theorem mem_constBoolUniformClass_iff (M : Bundled.{0} constBoolLang.Structure) :
    M ∈ constBoolUniformClass ↔ Finite M ∧
      ((∀ x : M, RelMap (L := constBoolLang) (n := 1) () ![x]) ∨
        (∀ x : M, ¬ RelMap (L := constBoolLang) (n := 1) () ![x])) := by
  rw [constBoolUniformClass_def]; rfl

private lemma fin1_eq {α : Type*} (xs : Fin 1 → α) : xs = ![xs 0] :=
  funext (Fin.forall_fin_one.2 rfl)

private lemma comp_finOne {α β : Type*} (f : α → β) (xs : Fin 1 → α) :
    (f ∘ xs) = ![f (xs 0)] := fin1_eq (f ∘ xs)

private lemma map_constBool_rel {M N : Type*} [constBoolLang.Structure M]
    [constBoolLang.Structure N] (e : M ↪[constBoolLang] N) (x : M) :
    RelMap (L := constBoolLang) (n := 1) () ![e x] ↔
      RelMap (L := constBoolLang) (n := 1) () ![x] := by
  have h : (⇑e ∘ ![x]) = ![e x] := comp_finOne e ![x]
  simpa [h] using e.map_rel (L := constBoolLang) (n := 1) () ![x]

private lemma constBool_map_fun {M N : Type*} [constBoolLang.Structure M]
    [constBoolLang.Structure N] (e : M ↪[constBoolLang] N) :
    e (Structure.funMap (L := constBoolLang) (n := 0) () finZeroElim) =
      Structure.funMap (L := constBoolLang) (n := 0) () finZeroElim := by
  have h := e.map_fun (L := constBoolLang) (n := 0) () finZeroElim
  rwa [Subsingleton.elim (⇑e ∘ finZeroElim) finZeroElim] at h

@[instance_reducible]
private def mkConstBoolFinStruct (n : ℕ) (c₀ : Fin n) (b : Bool) :
    constBoolLang.Structure (Fin n) where
  funMap {k} f _ := match k, f with | 0, _ => c₀
  RelMap {k} r _ := match k, r with | 1, _ => b = true

private lemma constBool_rel_unif_iff {M : Type*} [constBoolLang.Structure M]
    (hunif : (∀ x : M, RelMap (L := constBoolLang) (n := 1) () ![x]) ∨
      (∀ x : M, ¬ RelMap (L := constBoolLang) (n := 1) () ![x]))
    {xs : Fin 1 → M} (hx : RelMap (L := constBoolLang) (n := 1) () xs) (y : M) :
    RelMap (L := constBoolLang) (n := 1) () ![y] := by
  rw [fin1_eq xs] at hx; exact hunif.elim (fun hp ↦ hp y) (fun hn ↦ absurd hx (hn (xs 0)))

/-- **Independence of JEP (`HP + AP + Nonempty ⇏ JEP`)** via `constBoolUniformClass`. -/
theorem constBoolUniformClass_hp_ap_not_jep :
    constBoolUniformClass.Nonempty ∧
      (∀ M ∈ constBoolUniformClass, Structure.FG constBoolLang M) ∧
      (Quotient.mk' '' constBoolUniformClass).Countable ∧
      HasHereditaryProperty constBoolLang constBoolUniformClass ∧
      HasAmalgamationProperty constBoolLang constBoolUniformClass ∧
      ¬ HasJointEmbedding constBoolLang constBoolUniformClass := by
  classical
  let mkStruct (b : Bool) : constBoolLang.Structure Unit :=
    { funMap := fun {_} _ _ ↦ (), RelMap := fun {_} _ _ ↦ b = true }
  let M_true : Bundled.{0} constBoolLang.Structure := ⟨Unit, mkStruct true⟩
  let M_false : Bundled.{0} constBoolLang.Structure := ⟨Unit, mkStruct false⟩
  have hT : M_true ∈ constBoolUniformClass :=
    (mem_constBoolUniformClass_iff _).mpr ⟨inferInstance, Or.inl fun _ ↦ rfl⟩
  have hF : M_false ∈ constBoolUniformClass :=
    (mem_constBoolUniformClass_iff _).mpr ⟨inferInstance, Or.inr fun _ h ↦ by cases h⟩
  refine ⟨⟨M_true, hT⟩, fun M hM ↦ ?_, ?_, ?_, ?_, fun hJEP ↦ ?_⟩
  · have := (mem_constBoolUniformClass_iff M).mp hM |>.1; exact Structure.FG.of_finite
  · let rep : (Σ n : ℕ, Fin n × Bool) →
        Quotient (Language.equivSetoid (L := constBoolLang)) := fun ⟨n, c₀, b⟩ ↦
      ⟦⟨Fin n, mkConstBoolFinStruct n c₀ b⟩⟧
    refine (Set.countable_range rep).mono ?_; rintro _ ⟨M, hM, rfl⟩
    obtain ⟨_, hunif⟩ := (mem_constBoolUniformClass_iff M).mp hM
    have : Fintype M := Fintype.ofFinite M; let e := Fintype.equivFin M
    let c₀ := e (Structure.funMap (L := constBoolLang) (n := 0) () finZeroElim)
    have hpred : ∀ b : Bool,
        (∀ x : M, RelMap (L := constBoolLang) (n := 1) () ![x] ↔ b = true) →
        ∃ q, rep q = ⟦M⟧ := fun b hb ↦ by
      let str := mkConstBoolFinStruct (Fintype.card M) c₀ b
      let eIso : @Language.Equiv constBoolLang (Fin (Fintype.card M)) M str M.str :=
        let _ := str
        { toEquiv := e.symm, map_fun' := fun {k} f _ ↦ match k, f with
            | 0, () => (e.symm_apply_apply _).trans (by congr; exact Subsingleton.elim _ _)
          map_rel' := fun {k} r xs ↦ match k, r with
            | 1, () => by
              change RelMap (L := constBoolLang) (n := 1) () (e.symm ∘ xs) ↔ b = true
              rw [comp_finOne]; exact hb (e.symm (xs 0)) }
      exact ⟨⟨Fintype.card M, c₀, b⟩, Quotient.sound (s := Language.equivSetoid) ⟨eIso⟩⟩
    exact hunif.elim (fun hp ↦ hpred true fun x ↦ ⟨fun _ ↦ rfl, fun _ ↦ hp x⟩)
      (fun hn ↦ hpred false fun x ↦ ⟨fun h ↦ absurd h (hn x), fun h ↦ by cases h⟩)
  · intro M hM N hN
    obtain ⟨hMfin, hMunif⟩ := (mem_constBoolUniformClass_iff M).mp hM
    have := hMfin; obtain ⟨e⟩ := hN.2
    refine (mem_constBoolUniformClass_iff N).mpr ⟨Finite.of_injective e e.injective, ?_⟩
    exact hMunif.elim (fun hp ↦ Or.inl fun x ↦ (map_constBool_rel e x).mp (hp (e x)))
      (fun hn ↦ Or.inr fun x h ↦ hn (e x) ((map_constBool_rel e x).mpr h))
  · intro A B C f g hA hB hC
    obtain ⟨_, _⟩ := (mem_constBoolUniformClass_iff A).mp hA
    obtain ⟨_, hBunif⟩ := (mem_constBoolUniformClass_iff B).mp hB
    obtain ⟨_, hCunif⟩ := (mem_constBoolUniformClass_iff C).mp hC
    let c (X : Type) [constBoolLang.Structure X] : X :=
      Structure.funMap (L := constBoolLang) (n := 0) () finZeroElim
    have hf_c : f (c A) = c B := constBool_map_fun f
    have hg_c : g (c A) = c C := constBool_map_fun g
    let s := amalgSetoid f g f.injective g.injective; let Q := Quotient s
    have hBc' : RelMap (L := constBoolLang) (n := 1) () ![c B] ↔
        RelMap (L := constBoolLang) (n := 1) () ![c C] := by
      rw [← hf_c, ← hg_c]
      exact (map_constBool_rel f (c A)).trans (map_constBool_rel g (c A)).symm
    have hagree : (∀ x : B, RelMap (L := constBoolLang) (n := 1) () ![x]) ↔
        (∀ y : C, RelMap (L := constBoolLang) (n := 1) () ![y]) :=
      ⟨fun hBp y ↦ hCunif.elim (· y) (fun hn ↦ absurd (hBc'.mp (hBp (c B))) (hn (c C))),
       fun hCp x ↦ hBunif.elim (· x) (fun hn ↦ absurd (hBc'.mpr (hCp (c C))) (hn (c B)))⟩
    let bval : Prop := ∀ x : B, RelMap (L := constBoolLang) (n := 1) () ![x]
    let strQ : constBoolLang.Structure Q :=
      { funMap := fun {k} _ _ ↦ match k with | 0 => Quotient.mk s (.inl (c B)),
        RelMap := fun {_} _ _ ↦ bval }
    let eB : @Language.Embedding constBoolLang B Q B.str strQ :=
      { toFun := fun b ↦ Quotient.mk s (.inl b), inj' := fun _ _ h ↦ Quotient.exact h,
        map_fun' := fun {k} fn xs ↦ match k, fn with
          | 0, () => by rw [Subsingleton.elim (α := Fin 0 → B) xs finZeroElim]; rfl
        map_rel' := fun {k} r xs ↦ match k, r with
          | 1, () => ⟨fun hb ↦ by rw [fin1_eq xs]; exact hb (xs 0),
            fun hx ↦ constBool_rel_unif_iff hBunif hx⟩ }
    let eC : @Language.Embedding constBoolLang C Q C.str strQ :=
      { toFun := fun c ↦ Quotient.mk s (.inr c), inj' := fun _ _ h ↦ Quotient.exact h,
        map_fun' := fun {k} fn xs ↦ match k, fn with
          | 0, () => by
            rw [Subsingleton.elim (α := Fin 0 → C) xs finZeroElim]
            exact Quotient.sound (s := s)
              (show amalgRel f g (.inr (c C)) (.inl (c B)) from ⟨c A, hg_c, hf_c⟩)
        map_rel' := fun {k} r xs ↦ match k, r with
          | 1, () => ⟨fun hb ↦ by rw [fin1_eq xs]; exact hagree.mp hb (xs 0),
            fun hx ↦ hagree.mpr (constBool_rel_unif_iff hCunif hx)⟩ }
    exact ⟨⟨Q, strQ⟩, eB, eC, (mem_constBoolUniformClass_iff _).mpr ⟨inferInstance,
      if hb : bval then Or.inl fun _ ↦ hb else Or.inr fun _ ↦ hb⟩,
      Embedding.ext fun a ↦ Quotient.sound (s := s) ⟨a, rfl, rfl⟩⟩
  · obtain ⟨P, hP, ⟨eT⟩, ⟨eF⟩⟩ := hJEP M_true hT M_false hF
    obtain ⟨_, hPunif⟩ := (mem_constBoolUniformClass_iff P).mp hP
    have hpos : RelMap (L := constBoolLang) (n := 1) () ![eT ()] :=
      (@map_constBool_rel M_true P M_true.str P.str eT ()).mpr rfl
    have hneg : ¬ RelMap (L := constBoolLang) (n := 1) () ![eF ()] := fun h ↦ by
      have hf := (@map_constBool_rel M_false P M_false.str P.str eF ()).mp h; cases hf
    exact hPunif.elim (fun hp ↦ hneg (hp (eF ()))) (fun hn ↦ hn (eT ()) hpos)

end Witnesses

end PaperLib.ModelTheory.UltraproductFraisse
