/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Universal.CongruenceExtension.Basic
public import PaperLib.Algebra.Universal.Amalgamation.Defs
public import PaperLib.Algebra.Universal.Amalgamation.Ultraproduct

import PaperLib.Algebra.Universal.Modularity.Maltsev
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Zorn

/-!
# Congruence Extension Transfer, Hereditarily Simple Generators, and Sharpness

This module re-exports `PaperLib.Algebra.Universal.CongruenceExtension.Basic`, bridges the
substructure-based (`HasCongruenceExtensionOn`, `HasCongruenceExtensionProperty`) and
embedding-based (`HasSubstructureCEP`, `HasClassCEP`) formulations of the Congruence Extension
Property (`CEP`), and establishes the transfer theory of `CEP` between a congruence-distributive
variety and its class of finitely subdirectly irreducible (`FSI`) members, together with finite
hereditarily simple generator criteria and an explicit five-element sharpness counterexample under
standard Lean axioms:

- **Bridge between substructure and class `CEP` formulations**: equivalence between
  `HasCongruenceExtensionOn` and `HasSubstructureCEP`
  (`hasCongruenceExtensionOn_iff_hasSubstructureCEP`), and equivalence between
  `HasCongruenceExtensionProperty` and `HasClassCEP` on `classS`-closed classes, equational
  varieties, and `algClassS`-closed classes.
- **Simple-class `CEP`, nonempty-carrier reduction, and Bacsich corollaries**: two-element
  structure simplicity (`isSimpleStructure_of_exists_pair`), bijectivity and isomorphism upgrade of
  surjective homomorphisms from structures whose congruences are `{⊥, ⊤}` onto nontrivial targets,
  automatic `CEP` for classes of simple structures (`hasClassCEP_of_forall_simple`), equivalence of
  `CEP` between `classHSP K` and `algVariety K` (and between `modelsFinEquations` and
  `Variety.algClass`), and Bacsich's `TIP ↔ CEP ∧ AP` equivalence specialized to `classHSP K`,
  `algVariety K`, and `Variety.algClass`.
- **Meet-irreducible decomposition and Fussner–Metcalfe `CEP` transfer**: arbitrary congruence
  decomposition into finitely meet-irreducible (`InfIrred`) congruences
  (`Congruence.eq_sInf_infIrred`), Zorn construction of maximal pullback congruences and their
  meet-irreducibility under congruence distributivity, and the **Fussner–Metcalfe Subalgebra-Closed
  CEP Transfer Theorem** (`hasClassCEP_iff_classFSI`), proving
  `HasClassCEP V ↔ HasClassCEP (classFSI V)` whenever `V` is quotient-closed,
  congruence-distributive, and `classFSI V` is closed under nontrivial subalgebras.
- **Finite hereditarily simple generator corollary**: for any finite structure `A` over an
  algebraic language whose congruences are `{⊥, ⊤}`, satisfying `HasSubstructureCEP L A` and
  generating a congruence-distributive variety, every `FSI` member of `algVariety {A}` is
  isomorphic to a nontrivial substructure of `A` and is simple, so `classFSI (algVariety {A})`,
  `algVariety {A}`, and `classHSP {A}` all satisfy `HasClassCEP`.
- **Five-element sharpness counterexample**: explicit `5`-element algebra `CepCounterElem` (`Fin 5`)
  over `cepCounterLang` generating a congruence-distributive variety whose `FSI` members are all
  simple (`HasClassCEP (classFSI (algVariety {Bundled.of CepCounterElem}))`), yet whose `4`-element
  subalgebra `{0, 1, 2, 3} ≃ {0, 3} × {0, 3}` carries a congruence failing to extend to
  `CepCounterElem`, refuting unguarded `CEP` transfer from `classFSI V` to `V`
  (`exists_congruenceDistributive_cep_classFSI_not_cep`).

## Main definitions

- `PaperLib.FirstOrder.Language.Equiv.ofSurjectiveOfForallCongruence`,
  `PaperLib.FirstOrder.Language.IsSimpleStructure.equivOfSurjective`: isomorphism upgrades for
  surjective homomorphisms out of simple structures onto nontrivial targets.
- `PaperLib.FirstOrder.Language.CepCounterOp`, `PaperLib.FirstOrder.Language.cepCounterLang`,
  `PaperLib.FirstOrder.Language.CepCounterElem`, `PaperLib.FirstOrder.Language.cepComp`,
  `PaperLib.FirstOrder.Language.cepProbe`, `PaperLib.FirstOrder.Language.cepMeet`,
  `PaperLib.FirstOrder.Language.cepJoin`, `PaperLib.FirstOrder.Language.cepGate`,
  `PaperLib.FirstOrder.Language.cepSubTwo`, `PaperLib.FirstOrder.Language.cepSubFour`,
  `PaperLib.FirstOrder.Language.cepFstCoord`, `PaperLib.FirstOrder.Language.cepSndCoord`,
  `PaperLib.FirstOrder.Language.cepPairDecode`,
  `PaperLib.FirstOrder.Language.cepSubFourEquivProd`: signature, five-element carrier, subalgebras,
  and product decomposition of the sharpness counterexample.

## Main results

- `PaperLib.FirstOrder.Language.hasCongruenceExtensionOn_iff_hasSubstructureCEP`,
  `PaperLib.FirstOrder.Language.hasCongruenceExtensionProperty_iff_hasClassCEP_of_classS_subset`,
  `PaperLib.FirstOrder.Language.IsEquationalVariety.hasCongruenceExtensionProperty_iff_hasClassCEP`,
  `PaperLib.FirstOrder.Language.hasCongruenceExtensionProperty_iff_hasClassCEP_of_algClassS`.
- `PaperLib.FirstOrder.Language.isSimpleStructure_of_exists_pair`,
  `PaperLib.FirstOrder.Language.Hom.bijective_of_surjective_of_forall_congruence`,
  `PaperLib.FirstOrder.Language.isSimpleStructure_of_surjective_of_forall_congruence`,
  `PaperLib.FirstOrder.Language.hasClassCEP_of_forall_simple`,
  `PaperLib.FirstOrder.Language.hasClassCEP_of_forall_isSimpleStructure`.
- `PaperLib.FirstOrder.Language.hasClassCEP_sep_nonempty_iff`,
  `PaperLib.FirstOrder.Language.hasClassCEP_classHSP_iff_algVariety`,
  `PaperLib.FirstOrder.Language.Variety.hasClassCEP_modelsFinEquations_iff_algClass`,
  `PaperLib.FirstOrder.Language.hasTransferableInjectionsProperty_classHSP_iff`,
  `PaperLib.FirstOrder.Language.hasTransferableInjectionsProperty_algVariety_iff`,
  `PaperLib.FirstOrder.Language.Variety.hasTransferableInjectionsProperty_algClass_iff_cep_and_ap`.
- `PaperLib.FirstOrder.Language.Congruence.eq_sInf_infIrred`,
  `PaperLib.FirstOrder.Language.Congruence.sInf_infIrred_eq_bot`,
  `PaperLib.FirstOrder.Language.Congruence.exists_comap_eq_of_forall_infIrred`,
  `PaperLib.FirstOrder.Language.Congruence.exists_maximal_comap_le`,
  `PaperLib.FirstOrder.Language.Congruence.infIrred_of_maximal_comap_le`,
  `PaperLib.FirstOrder.Language.hasClassCEP_iff_classFSI`,
  `PaperLib.FirstOrder.Language.hasClassCEP_iff_classFSI_of_algClassS`,
  `PaperLib.FirstOrder.Language.hasClassCEP_algVariety_iff_classFSI`,
  `PaperLib.FirstOrder.Language.hasClassCEP_classHSP_iff_classFSI`,
  `PaperLib.FirstOrder.Language.Variety.hasClassCEP_algClass_iff_classFSI`,
  `PaperLib.FirstOrder.Language.Variety.hasClassCEP_modelsFinEquations_iff_classFSI`.
- `PaperLib.FirstOrder.Language.exists_substructure_equiv_of_mem_classFSI_singleton`,
  `PaperLib.FirstOrder.Language.hasClassCEP_classFSI_singleton_of_simple`,
  `PaperLib.FirstOrder.Language.hasClassCEP_algVariety_singleton_of_simple`,
  `PaperLib.FirstOrder.Language.hasClassCEP_classHSP_singleton_of_simple`.
- `PaperLib.FirstOrder.Language.isCongruenceDistributiveClass_classHSP_cepCounterElem`,
  `PaperLib.FirstOrder.Language.isSimpleStructure_cepCounterElem`,
  `PaperLib.FirstOrder.Language.cepCounterElem_substructure_eq`,
  `PaperLib.FirstOrder.Language.not_isFinitelySubdirectlyIrreducible_cepSubFour`,
  `PaperLib.FirstOrder.Language.hasClassCEP_classFSI_algVariety_cepCounterElem`,
  `PaperLib.FirstOrder.Language.not_hasClassCEP_algVariety_cepCounterElem`,
  `PaperLib.FirstOrder.Language.not_hasClassCEP_classHSP_cepCounterElem`,
  `PaperLib.FirstOrder.Language.exists_congruenceDistributive_cep_classFSI_not_cep`.

## References

- A. Day, *A note on the congruence extension property*, Algebra Universalis **1** (1971),
  234–235, `doi:10.1007/bf02944983`.
- D. Pigozzi, *Amalgamation, congruence-extension, and interpolation properties in algebras*,
  Algebra Universalis **1** (1971), `doi:10.1007/bf02944991`.
- G. Grätzer and H. Lakser, *The structure of pseudocomplemented distributive lattices. II:
  Congruence extension and amalgamation*, Trans. Amer. Math. Soc. **156** (1971),
  `doi:10.1090/s0002-9947-1971-0274359-9`.
- P. D. Bacsich, *Amalgamation properties and interpolation theorems for equational theories*,
  Algebra Universalis **5** (1975), `doi:10.1007/bf02485230`.
- S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in Mathematics
  **78**, Springer-Verlag, New York, 1981, `doi:10.1007/978-1-4613-8130-3`.
- W. Fussner and G. Metcalfe, *Transfer theorems for finitely subdirectly irreducible algebras*,
  2024.

## Tags

universal algebra, congruence extension property, congruence distributivity,
finitely subdirectly irreducible, Jónsson's lemma, transferable injections
-/

public section

universe u v w w'

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder (Language)
open _root_.FirstOrder.Language
open scoped _root_.FirstOrder
open CategoryTheory (Bundled)

/-! ### Equivalence of Substructure and Class CEP Formulations -/

section CEPBridge

variable {L : Language.{u, v}}

/-- Single-structure congruence extension (`HasCongruenceExtensionOn L A`) is equivalent to
`HasSubstructureCEP L A` (extending congruences from every nonempty substructure). -/
theorem hasCongruenceExtensionOn_iff_hasSubstructureCEP {A : Type w} [L.Structure A] :
    HasCongruenceExtensionOn L A ↔ HasSubstructureCEP L A :=
  hasCongruenceExtensionOn_iff.trans hasSubstructureCEP_iff_forall.symm

/-- For any `classS`-closed class `K`, `HasCongruenceExtensionProperty K` is equivalent to
`HasClassCEP K`. -/
theorem hasCongruenceExtensionProperty_iff_hasClassCEP_of_classS_subset
    {K : Set (Bundled.{w} L.Structure)} (hS : classS K ⊆ K) :
    HasCongruenceExtensionProperty K ↔ HasClassCEP K :=
  (hasCongruenceExtensionProperty_iff_forall_embedding_of_classS_subset hS).trans
    ⟨fun h _ _ hA hB e θ ↦ h _ hA _ hB e θ, fun h _ hA _ hB e δ ↦ h hA hB e δ⟩

/-- For any equational variety `V`, `HasCongruenceExtensionProperty V` is equivalent to
`HasClassCEP V`. -/
theorem IsEquationalVariety.hasCongruenceExtensionProperty_iff_hasClassCEP
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V) :
    HasCongruenceExtensionProperty V ↔ HasClassCEP V :=
  (IsEquationalVariety.hasCongruenceExtensionProperty_iff_forall_embedding hV).trans
    ⟨fun h _ _ hA hB e θ ↦ h _ hA _ hB e θ, fun h _ hA _ hB e δ ↦ h hA hB e δ⟩

/-- For any class `K` closed under nonempty substructures (`algClassS K ⊆ K`),
`HasCongruenceExtensionProperty K` is equivalent to `HasClassCEP K`. -/
theorem hasCongruenceExtensionProperty_iff_hasClassCEP_of_algClassS
    {K : Set (Bundled.{w} L.Structure)} (hS : algClassS K ⊆ K) :
    HasCongruenceExtensionProperty K ↔ HasClassCEP K := by
  refine ⟨fun h _ B _ hB e θ ↦ (h B hB).exists_comap_eq_of_embedding e θ, fun h B hB S δ ↦ ?_⟩
  by_cases hne : (S : Set B).Nonempty
  · have hSne : Nonempty S := hne.to_subtype
    have hS_mem : Bundled.of (c := L.Structure) S ∈ K := hS ⟨hSne, B, hB, ⟨S.subtype⟩⟩
    exact h hS_mem hB S.subtype δ
  · have : IsEmpty S := not_nonempty_iff.mp fun ⟨⟨x, hx⟩⟩ ↦ hne ⟨x, hx⟩
    exact ⟨⊥, _root_.FirstOrder.Language.Congruence.ext fun x ↦ isEmptyElim x⟩

end CEPBridge

/-! ### Simple-Class CEP, Nonempty-Carrier Reduction, and Bacsich Corollaries -/

section SimpleAndVarietyCEP

variable {L : Language.{u, v}}

/-- Any `L`-structure whose carrier is exhausted by two distinct elements `a ≠ b` is simple. -/
theorem isSimpleStructure_of_exists_pair {M : Type w} [L.Structure M] {a b : M} (hab : a ≠ b)
    (hcov : ∀ x : M, x = a ∨ x = b) : IsSimpleStructure L M := by
  refine ⟨⟨a, b, hab⟩, fun θ ↦ ?_⟩
  by_cases hθ : θ a b
  · refine .inr (top_unique fun x y _ ↦ ?_)
    rcases hcov x with rfl | rfl <;> rcases hcov y with rfl | rfl
    exacts [θ.refl _, hθ, θ.symm hθ, θ.refl _]
  · refine .inl (Congruence.ext fun x y ↦ ⟨fun hxy ↦ ?_, fun hxy ↦ hxy ▸ θ.refl x⟩)
    rcases hcov x with rfl | rfl <;> rcases hcov y with rfl | rfl
    exacts [rfl, (hθ hxy).elim, (hθ (θ.symm hxy)).elim, rfl]

/-- Any surjective `L`-homomorphism from a structure whose only congruences are `⊥` and `⊤` onto a
nontrivial `L`-structure is bijective. -/
theorem Hom.bijective_of_surjective_of_forall_congruence {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [Nontrivial N]
    (hM : ∀ c : L.Congruence M, c = ⊥ ∨ c = ⊤) {f : M →[L] N} (hf : Function.Surjective f) :
    Function.Bijective f := by
  refine ⟨(Congruence.ker_eq_bot_iff f).mp ?_, hf⟩
  rcases hM (Congruence.ker f) with hbot | htop
  · exact hbot
  · obtain ⟨n₁, n₂, hne⟩ := exists_pair_ne N
    obtain ⟨m₁, rfl⟩ := hf n₁
    obtain ⟨m₂, rfl⟩ := hf n₂
    have hrel : Congruence.ker f m₁ m₂ := htop ▸ Congruence.top_rel m₁ m₂
    exact (hne hrel).elim

/-- Any surjective `L`-homomorphism out of a simple `L`-structure onto a nontrivial `L`-structure is
bijective. -/
theorem IsSimpleStructure.bijective_of_surjective {M : Type w} {N : Type w'} [L.Structure M]
    [L.Structure N] [Nontrivial N] (hM : IsSimpleStructure L M) {f : M →[L] N}
    (hf : Function.Surjective f) : Function.Bijective f :=
  Hom.bijective_of_surjective_of_forall_congruence hM.eq_bot_or_eq_top hf

/-- Over an algebraic language `L`, any surjective `L`-homomorphism from a structure whose only
congruences are `⊥` and `⊤` onto a nontrivial `L`-structure upgrades to an `L`-isomorphism. -/
@[expose] noncomputable def Equiv.ofSurjectiveOfForallCongruence [L.IsAlgebraic] {M : Type w}
    {N : Type w'} [L.Structure M] [L.Structure N] [Nontrivial N]
    (hM : ∀ c : L.Congruence M, c = ⊥ ∨ c = ⊤) (f : M →[L] N) (hf : Function.Surjective f) :
    M ≃[L] N :=
  _root_.FirstOrder.Language.Equiv.ofBijective f
    (Hom.bijective_of_surjective_of_forall_congruence hM hf)

/-- Applying `Equiv.ofSurjectiveOfForallCongruence` evaluates to the underlying homomorphism `f`. -/
@[simp, grind =] theorem Equiv.ofSurjectiveOfForallCongruence_apply [L.IsAlgebraic] {M : Type w}
    {N : Type w'} [L.Structure M] [L.Structure N] [Nontrivial N]
    (hM : ∀ c : L.Congruence M, c = ⊥ ∨ c = ⊤) (f : M →[L] N) (hf : Function.Surjective f)
    (x : M) : Equiv.ofSurjectiveOfForallCongruence hM f hf x = f x := rfl

/-- Over an algebraic language `L`, any surjective `L`-homomorphism from a simple `L`-structure onto
a nontrivial `L`-structure upgrades to an `L`-isomorphism. -/
@[expose] noncomputable def IsSimpleStructure.equivOfSurjective [L.IsAlgebraic] {M : Type w}
    {N : Type w'} [L.Structure M] [L.Structure N] [Nontrivial N] (hM : IsSimpleStructure L M)
    (f : M →[L] N) (hf : Function.Surjective f) : M ≃[L] N :=
  Equiv.ofSurjectiveOfForallCongruence hM.eq_bot_or_eq_top f hf

/-- Over an algebraic language `L`, any nontrivial homomorphic image of a structure whose only
congruences are `⊥` and `⊤` is simple (`IsSimpleStructure`). -/
theorem isSimpleStructure_of_surjective_of_forall_congruence [L.IsAlgebraic] {M : Type w}
    {N : Type w'} [L.Structure M] [L.Structure N] [Nontrivial N]
    (hM : ∀ c : L.Congruence M, c = ⊥ ∨ c = ⊤) {f : M →[L] N} (hf : Function.Surjective f) :
    IsSimpleStructure L N := by
  let e : M ≃[L] N := Equiv.ofSurjectiveOfForallCongruence hM f hf
  exact e.isSimpleStructure_iff.mp ⟨e.toEquiv.nontrivial_congr.mpr inferInstance, hM⟩

/-- Any class `K` of bundled `L`-structures whose members have only `⊥` and `⊤` as congruences
automatically satisfies `HasClassCEP`. -/
theorem hasClassCEP_of_forall_simple {K : Set (Bundled.{w} L.Structure)}
    (hSimple : ∀ A ∈ K, ∀ θ : L.Congruence A, θ = ⊥ ∨ θ = ⊤) :
    HasClassCEP K := by
  intro A B hA _ e θ
  rcases hSimple A hA θ with rfl | rfl
  · exact ⟨⊥, Congruence.comap_bot_embedding e⟩
  · exact ⟨⊤, Congruence.comap_top e.toHom⟩

/-- Any class `K` of simple bundled `L`-structures satisfies `HasClassCEP`. -/
theorem hasClassCEP_of_forall_isSimpleStructure
    {K : Set (Bundled.{w} L.Structure)} (hSimple : ∀ A ∈ K, IsSimpleStructure L A) :
    HasClassCEP K :=
  hasClassCEP_of_forall_simple fun A hA ↦ (hSimple A hA).eq_bot_or_eq_top

/-- Restricting a class `K` to its nonempty members neither creates nor destroys `HasClassCEP`: an
empty domain has a unique congruence extending to `⊥`, while an embedding out of a nonempty domain
forces a nonempty codomain. -/
theorem hasClassCEP_sep_nonempty_iff {K : Set (Bundled.{w} L.Structure)} :
    HasClassCEP {A ∈ K | Nonempty A} ↔ HasClassCEP K := by
  refine ⟨fun h A B hA hB e θ ↦ ?_, fun h ↦ h.anti fun _ hA ↦ hA.1⟩
  by_cases hne : Nonempty A
  · exact h ⟨hA, hne⟩ ⟨hB, hne.map e⟩ e θ
  · have : IsEmpty A := not_nonempty_iff.mp hne
    exact ⟨⊥, Congruence.ext fun x ↦ isEmptyElim x⟩

/-- Over any first-order language `L`, `classHSP K` satisfies `HasClassCEP` if and only if the
nonempty variety `algVariety K` satisfies `HasClassCEP`. -/
theorem hasClassCEP_classHSP_iff_algVariety {K : Set (Bundled.{w} L.Structure)} :
    HasClassCEP (classHSP K) ↔ HasClassCEP (algVariety K) := by
  rw [algVariety_def, hasClassCEP_sep_nonempty_iff]

/-- Over any first-order language `L` and syntactic variety `V : L.Variety`,
`modelsFinEquations V.equations` satisfies `HasClassCEP` if and only if `V.algClass` satisfies
`HasClassCEP`. -/
theorem Variety.hasClassCEP_modelsFinEquations_iff_algClass (V : L.Variety) :
    HasClassCEP (modelsFinEquations.{u, v, w} V.equations) ↔
      HasClassCEP (PaperLib.FirstOrder.Language.Variety.algClass V :
        Set (Bundled.{w} L.Structure)) := by
  rw [PaperLib.FirstOrder.Language.Variety.algClass_def, hasClassCEP_sep_nonempty_iff]

/-- Every congruence quotient of a member of `algVariety K` belongs to `algVariety K`. -/
theorem quotient_mem_algVariety {K : Set (Bundled.{w} L.Structure)} {A : Bundled.{w} L.Structure}
    (hA : A ∈ algVariety K) (θ : L.Congruence A) :
    Bundled.of (c := L.Structure) θ.Quotient ∈ algVariety K :=
  classH_algVariety_subset K (mem_classH_of_surjective hA θ.quotMk θ.quotMk_surjective)

/-- Every congruence quotient of a member of `V.algClass` belongs to `V.algClass`. -/
theorem Variety.quotient_mem_algClass {V : L.Variety} {A : Bundled.{w} L.Structure}
    (hA : A ∈ PaperLib.FirstOrder.Language.Variety.algClass V) (θ : L.Congruence A) :
    Bundled.of (c := L.Structure) θ.Quotient ∈
      PaperLib.FirstOrder.Language.Variety.algClass V :=
  PaperLib.FirstOrder.Language.Variety.classH_algClass_subset V
    (mem_classH_of_surjective hA θ.quotMk θ.quotMk_surjective)

/-- **Bacsich's Equivalence for `classHSP K`**: over an algebraic language `L`, `classHSP K` has the
Transferable Injections Property (`TIP`) if and only if it has both `CEP` and `AP`. -/
theorem hasTransferableInjectionsProperty_classHSP_iff [L.IsAlgebraic]
    {K : Set (Bundled.{w} L.Structure)} :
    HasTransferableInjectionsProperty (classHSP K) ↔
      HasClassCEP (classHSP K) ∧ HasAmalgamationProperty (classHSP K) :=
  hasTransferableInjectionsProperty_iff_of_closed
    (fun _ hA θ ↦ quotient_mem_classHSP hA θ)
    (fun _ hA _ hB ↦ prod_mem_classHSP hA hB)

/-- **Bacsich's Equivalence for `algVariety K`**: over an algebraic language `L`, the nonempty
variety `algVariety K` has the Transferable Injections Property (`TIP`) if and only if it has both
`CEP` and `AP`. -/
theorem hasTransferableInjectionsProperty_algVariety_iff [L.IsAlgebraic]
    {K : Set (Bundled.{w} L.Structure)} :
    HasTransferableInjectionsProperty (algVariety K) ↔
      HasClassCEP (algVariety K) ∧ HasAmalgamationProperty (algVariety K) :=
  hasTransferableInjectionsProperty_iff_of_closed
    (fun _ hA θ ↦ quotient_mem_algVariety hA θ)
    (fun _ hA _ hB ↦ prod_mem_algVariety hA hB)

/-- **Bacsich's Equivalence for `Variety.algClass`**: over an algebraic language `L`, for any
`V : L.Variety`, its nonempty algebra class `V.algClass` satisfies `TIP` if and only if it satisfies
`CEP` and `AP`. -/
theorem Variety.hasTransferableInjectionsProperty_algClass_iff_cep_and_ap [L.IsAlgebraic]
    (V : L.Variety) :
    HasTransferableInjectionsProperty
        (PaperLib.FirstOrder.Language.Variety.algClass V : Set (Bundled.{w} L.Structure)) ↔
      HasClassCEP
        (PaperLib.FirstOrder.Language.Variety.algClass V : Set (Bundled.{w} L.Structure)) ∧
        HasAmalgamationProperty
          (PaperLib.FirstOrder.Language.Variety.algClass V : Set (Bundled.{w} L.Structure)) :=
  hasTransferableInjectionsProperty_iff_of_closed
    (fun _ hA θ ↦ PaperLib.FirstOrder.Language.Variety.quotient_mem_algClass hA θ)
    (fun _ hA _ hB ↦ PaperLib.FirstOrder.Language.Variety.prod_mem_algClass hA hB)

end SimpleAndVarietyCEP

/-! ### Meet-Irreducible Decomposition and Fussner–Metcalfe CEP Transfer -/

section FussnerMetcalfeTransfer

variable {L : Language.{u, v}}

/-- Every congruence `θ : L.Congruence M` equals the infimum of all finitely meet-irreducible
(`InfIrred`) congruences containing `θ`. -/
theorem Congruence.eq_sInf_infIrred {M : Type w} [L.Structure M] (θ : L.Congruence M) :
    θ = sInf {ψ : L.Congruence M | θ ≤ ψ ∧ InfIrred ψ} := by
  refine le_antisymm (le_sInf fun _ h ↦ h.1) ?_
  calc sInf {ψ : L.Congruence M | θ ≤ ψ ∧ InfIrred ψ}
      ≤ sInf {ψ : L.Congruence M | θ ≤ ψ ∧ IsCompletelyMeetIrred ψ} :=
        sInf_le_sInf fun _ ⟨hθ, hcm⟩ ↦ ⟨hθ, hcm.infIrred⟩
    _ = θ := (_root_.FirstOrder.Language.Congruence.eq_sInf_isCompletelyMeetIrred θ).symm

/-- The infimum of all finitely meet-irreducible congruences on `M` equals `⊥`. -/
theorem Congruence.sInf_infIrred_eq_bot {M : Type w} [L.Structure M] :
    sInf {ψ : L.Congruence M | InfIrred ψ} = (⊥ : L.Congruence M) := by
  simpa only [bot_le, true_and, eq_comm] using
    PaperLib.FirstOrder.Language.Congruence.eq_sInf_infIrred (⊥ : L.Congruence M)

/-- Extending a congruence `θ : L.Congruence A` along an `L`-embedding `e : A ↪[L] B` reduces to
extending every finitely meet-irreducible congruence `ψ ≥ θ`, since `Congruence.comap e.toHom`
preserves arbitrary infima. -/
theorem Congruence.exists_comap_eq_of_forall_infIrred {A : Type w} {B : Type w'} [L.Structure A]
    [L.Structure B] (e : A ↪[L] B) (θ : L.Congruence A)
    (h : ∀ ψ : L.Congruence A, θ ≤ ψ → InfIrred ψ →
      ∃ Φ : L.Congruence B, Φ.comap e.toHom = ψ) :
    ∃ Φ : L.Congruence B, Φ.comap e.toHom = θ := by
  let S : Set (L.Congruence A) := {ψ | θ ≤ ψ ∧ InfIrred ψ}
  choose Φ hΦ using fun i : S ↦ h i.1 i.2.1 i.2.2
  refine ⟨⨅ i : S, Φ i, ?_⟩
  rw [_root_.FirstOrder.Language.Congruence.comap_iInf]; simp_rw [hΦ]
  rw [← sInf_eq_iInf', ← PaperLib.FirstOrder.Language.Congruence.eq_sInf_infIrred]

/-- By Zorn's Lemma in the algebraic lattice `L.Congruence B`, for any `L`-embedding `e : A ↪[L] B`
and congruence `ψ : L.Congruence A`, there exists a congruence `Φ : L.Congruence B` maximal with
respect to `Φ.comap e.toHom ≤ ψ`. -/
theorem Congruence.exists_maximal_comap_le {A : Type w} {B : Type w'} [L.Structure A]
    [L.Structure B] (e : A ↪[L] B) (ψ : L.Congruence A) :
    ∃ Φ : L.Congruence B, Maximal (fun Ξ : L.Congruence B ↦ Ξ.comap e.toHom ≤ ψ) Φ := by
  refine zorn_le₀ {Ξ : L.Congruence B | Ξ.comap e.toHom ≤ ψ} fun C hC hchain ↦ ?_
  rcases C.eq_empty_or_nonempty with rfl | hne
  · refine ⟨⊥, ?_, fun _ h ↦ False.elim h⟩
    change (⊥ : L.Congruence B).comap e.toHom ≤ ψ
    rw [PaperLib.FirstOrder.Language.Congruence.comap_bot_embedding]; exact bot_le
  · refine ⟨sSup C, fun x y hxy ↦ ?_, fun _ hΞ ↦ le_sSup hΞ⟩
    obtain ⟨Ξ, hΞC, hΞxy⟩ :=
      (_root_.FirstOrder.Language.Congruence.mem_sSup_of_directedOn hne hchain.directedOn).mp hxy
    exact hC hΞC hΞxy

/-- If `L.Congruence A` is distributive and `ψ : L.Congruence A` is finitely meet-irreducible, then
any congruence `Φ : L.Congruence B` maximal with respect to `Φ.comap e.toHom ≤ ψ` along an
`L`-embedding `e : A ↪[L] B` is itself finitely meet-irreducible (`InfIrred Φ`). -/
theorem Congruence.infIrred_of_maximal_comap_le {A : Type w} {B : Type w'} [L.Structure A]
    [L.Structure B] (hDA : IsCongruenceDistributive L A) {e : A ↪[L] B} {ψ : L.Congruence A}
    (hψ : InfIrred ψ) {Φ : L.Congruence B}
    (hΦ : Maximal (fun Ξ : L.Congruence B ↦ Ξ.comap e.toHom ≤ ψ) Φ) :
    InfIrred Φ := by
  refine ⟨fun hmax ↦ ?_, fun Φ₁ Φ₂ hmeet ↦ ?_⟩
  · have hΦ_top : Φ = ⊤ := top_unique (hmax le_top)
    have hψ_top : ψ = ⊤ := top_unique <| by
      simpa only [hΦ_top, _root_.FirstOrder.Language.Congruence.comap_top] using hΦ.prop
    exact hψ.ne_top hψ_top
  · have hle : Φ₁.comap e.toHom ⊓ Φ₂.comap e.toHom ≤ ψ := by
      rw [← _root_.FirstOrder.Language.Congruence.comap_inf, hmeet]
      exact hΦ.prop
    have hsup : (ψ ⊔ Φ₁.comap e.toHom) ⊓ (ψ ⊔ Φ₂.comap e.toHom) = ψ :=
      le_antisymm ((hDA.le_sup_inf ψ _ _).trans (sup_le le_rfl hle))
        (le_inf le_sup_left le_sup_left)
    rcases hψ.2 hsup with h₁ | h₂
    · exact .inl (le_antisymm (hΦ.le_of_ge (sup_eq_left.mp h₁) (hmeet ▸ inf_le_left))
        (hmeet ▸ inf_le_left))
    · exact .inr (le_antisymm (hΦ.le_of_ge (sup_eq_left.mp h₂) (hmeet ▸ inf_le_right))
        (hmeet ▸ inf_le_right))

/-- For any isomorphism-closed class `V`, closure of `classFSI V` under nontrivial `L`-substructures
is equivalent to closure of `classFSI V` under nontrivial members of `algClassS (classFSI V)`. -/
theorem forall_substructure_mem_classFSI_iff_algClassS {V : Set (Bundled.{w} L.Structure)}
    (hIso : ∀ A ∈ V, ∀ B : Bundled.{w} L.Structure, Nonempty (A ≃[L] B) → B ∈ V) :
    (∀ M ∈ classFSI V, ∀ S : L.Substructure M,
        Nontrivial S → Bundled.of (c := L.Structure) S ∈ classFSI V) ↔
      (∀ A ∈ algClassS (classFSI V), Nontrivial A → A ∈ classFSI V) := by
  refine ⟨fun hSub A hA hAnt ↦ ?_, fun hSubS M hM S hSnt ↦
    hSubS (Bundled.of (c := L.Structure) S) ⟨hSnt.to_nonempty, M, hM, ⟨S.subtype⟩⟩ hSnt⟩
  obtain ⟨M, hM, S, _, ⟨e⟩⟩ := mem_algClassS_iff_exists_nonempty_substructure.mp hA
  have hS_fsi := hSub M hM S (e.toEquiv.nontrivial_congr.mp hAnt)
  exact ⟨hIso (Bundled.of (c := L.Structure) S) hS_fsi.1 A ⟨e.symm⟩,
    (PaperLib.FirstOrder.Language.Equiv.isFinitelySubdirectlyIrreducible_iff e).mpr hS_fsi.2⟩

/-- **Fussner–Metcalfe Subalgebra-Closed CEP Transfer Theorem** (Fussner–Metcalfe, 2024): over an
algebraic language `L`, let `V` be a class of bundled `L`-structures closed under congruence
quotients and satisfying `IsCongruenceDistributiveClass V`, such that every nontrivial
`L`-substructure of a member of `classFSI V` belongs to `classFSI V`. Then `V` satisfies
`HasClassCEP` if and only if `classFSI V` satisfies `HasClassCEP`. -/
theorem hasClassCEP_iff_classFSI [L.IsAlgebraic]
    {V : Set (Bundled.{w} L.Structure)}
    (hH : ∀ B ∈ V, ∀ Φ : L.Congruence B, Bundled.of (c := L.Structure) Φ.Quotient ∈ V)
    (hCD : IsCongruenceDistributiveClass V)
    (hSub : ∀ M ∈ classFSI V, ∀ S : L.Substructure M,
      Nontrivial S → Bundled.of (c := L.Structure) S ∈ classFSI V) :
    HasClassCEP V ↔ HasClassCEP (classFSI V) := by
  refine ⟨fun h ↦ h.anti (classFSI_subset V), fun hFSI A B hA hB e θ ↦ ?_⟩
  refine PaperLib.FirstOrder.Language.Congruence.exists_comap_eq_of_forall_infIrred e θ
    fun ψ _ hψ ↦ ?_
  obtain ⟨Φ, hΦ⟩ := PaperLib.FirstOrder.Language.Congruence.exists_maximal_comap_le e ψ
  have hΦ_irred : InfIrred Φ :=
    PaperLib.FirstOrder.Language.Congruence.infIrred_of_maximal_comap_le (hCD A hA) hψ hΦ
  let Q : Bundled.{w} L.Structure := Bundled.of (c := L.Structure) Φ.Quotient
  have hQ_fsi : Q ∈ classFSI V :=
    ⟨hH B hB Φ,
      PaperLib.FirstOrder.Language.Congruence.isFinitelySubdirectlyIrreducible_quotient_iff.mpr
        hΦ_irred⟩
  let g : A →[L] Φ.Quotient := Φ.quotMk.comp e.toHom
  have hker_eq : _root_.FirstOrder.Language.Congruence.ker g = Φ.comap e.toHom :=
    _root_.FirstOrder.Language.Congruence.ext fun _ _ ↦
      _root_.FirstOrder.Language.Congruence.quotMk_eq_iff
  have hker_le : _root_.FirstOrder.Language.Congruence.ker g ≤ ψ := hker_eq.trans_le hΦ.prop
  have hker_ne_top : _root_.FirstOrder.Language.Congruence.ker g ≠ ⊤ :=
    fun htop ↦ hψ.ne_top (top_unique (htop ▸ hker_le))
  let iso : (_root_.FirstOrder.Language.Congruence.ker g).Quotient ≃[L] g.range :=
    _root_.FirstOrder.Language.Congruence.quotientKerEquivRange g
  have hRange_nt : Nontrivial g.range :=
    iso.toEquiv.nontrivial_congr.mp
      ((_root_.FirstOrder.Language.Congruence.ker g).nontrivial_quotient_iff.mpr hker_ne_top)
  have hRange_fsi : Bundled.of (c := L.Structure) g.range ∈ classFSI V :=
    hSub Q hQ_fsi g.range hRange_nt
  let ψQ : L.Congruence (_root_.FirstOrder.Language.Congruence.ker g).Quotient :=
    (_root_.FirstOrder.Language.Congruence.ker g).correspondence ⟨ψ, hker_le⟩
  let ψRange : L.Congruence g.range := ψQ.comap iso.symm.toHom
  obtain ⟨Ξ', hΞ'⟩ := hFSI hRange_fsi hQ_fsi g.range.subtype ψRange
  refine ⟨Ξ'.comap Φ.quotMk, _root_.FirstOrder.Language.Congruence.ext fun x y ↦ ?_⟩
  have hmem := _root_.FirstOrder.Language.Congruence.ext_iff.mp hΞ'
    ⟨g x, g.mem_range_self x⟩ ⟨g y, g.mem_range_self y⟩
  change Ξ' (g x) (g y) ↔ ψ x y
  have hmem' : Ξ' (g x) (g y) ↔ ψRange ⟨g x, g.mem_range_self x⟩ ⟨g y, g.mem_range_self y⟩ := hmem
  rw [hmem']
  change ψQ (iso.symm ⟨g x, g.mem_range_self x⟩) (iso.symm ⟨g y, g.mem_range_self y⟩) ↔ ψ x y
  rw [_root_.FirstOrder.Language.Congruence.quotientKerEquivRange_symm_apply,
    _root_.FirstOrder.Language.Congruence.quotientKerEquivRange_symm_apply]
  exact _root_.FirstOrder.Language.Congruence.quotCongruence_toQuotient hker_le x y

/-- `algClassS`-formulated variant of the **Fussner–Metcalfe CEP Transfer Theorem**. -/
theorem hasClassCEP_iff_classFSI_of_algClassS [L.IsAlgebraic]
    {V : Set (Bundled.{w} L.Structure)}
    (hH : ∀ B ∈ V, ∀ Φ : L.Congruence B, Bundled.of (c := L.Structure) Φ.Quotient ∈ V)
    (hCD : IsCongruenceDistributiveClass V)
    (hSubS : ∀ A ∈ algClassS (classFSI V), Nontrivial A → A ∈ classFSI V) :
    HasClassCEP V ↔ HasClassCEP (classFSI V) :=
  hasClassCEP_iff_classFSI hH hCD fun M hM S hSnt ↦
    hSubS (Bundled.of (c := L.Structure) S) ⟨hSnt.to_nonempty, M, hM, ⟨S.subtype⟩⟩ hSnt

/-- Congruence distributivity of `classHSP K` is equivalent to congruence distributivity of
`algVariety K` (empty carriers have subsingleton congruence lattices). -/
theorem isCongruenceDistributiveClass_classHSP_iff_algVariety
    {K : Set (Bundled.{w} L.Structure)} :
    IsCongruenceDistributiveClass (classHSP K) ↔
      IsCongruenceDistributiveClass (algVariety K) := by
  refine ⟨fun h B hB ↦ h B hB.1, fun h B hB ↦ ?_⟩
  by_cases hne : Nonempty B
  · exact h B ⟨hB, hne⟩
  · have : Subsingleton B := not_nontrivial_iff_subsingleton.mp fun hnt ↦ hne hnt.to_nonempty
    exact IsDistribLattice.of_inf_sup_le fun _ _ _ ↦ (Subsingleton.elim _ _).le

/-- Congruence distributivity of `modelsFinEquations V.equations` is equivalent to congruence
distributivity of `V.algClass`. -/
theorem Variety.isCongruenceDistributiveClass_modelsFinEquations_iff_algClass (V : L.Variety) :
    IsCongruenceDistributiveClass (modelsFinEquations.{u, v, w} V.equations) ↔
      IsCongruenceDistributiveClass
        (PaperLib.FirstOrder.Language.Variety.algClass V :
          Set (Bundled.{w} L.Structure)) := by
  refine ⟨fun h B hB ↦ h B hB.1, fun h B hB ↦ ?_⟩
  by_cases hne : Nonempty B
  · exact h B ⟨hB, hne⟩
  · have : Subsingleton B := not_nontrivial_iff_subsingleton.mp fun hnt ↦ hne hnt.to_nonempty
    exact IsDistribLattice.of_inf_sup_le fun _ _ _ ↦ (Subsingleton.elim _ _).le

/-- **Fussner–Metcalfe CEP Transfer for `algVariety K`**: over an algebraic language `L`, if
`algVariety K` is congruence-distributive and every nontrivial substructure of a member of
`classFSI (algVariety K)` is finitely subdirectly irreducible, then `algVariety K` satisfies `CEP`
if and only if `classFSI (algVariety K)` satisfies `CEP`. -/
theorem hasClassCEP_algVariety_iff_classFSI [L.IsAlgebraic]
    {K : Set (Bundled.{w} L.Structure)} (hCD : IsCongruenceDistributiveClass (algVariety K))
    (hSub : ∀ M ∈ classFSI (algVariety K), ∀ S : L.Substructure M,
      Nontrivial S → IsFinitelySubdirectlyIrreducible L S) :
    HasClassCEP (algVariety K) ↔ HasClassCEP (classFSI (algVariety K)) :=
  hasClassCEP_iff_classFSI
    (fun _ hB Φ ↦ quotient_mem_algVariety hB Φ) hCD
    fun M hM S hSnt ↦
      ⟨algClassS_algVariety_subset K ⟨hSnt.to_nonempty, M, hM.1, ⟨S.subtype⟩⟩, hSub M hM S hSnt⟩

/-- **Fussner–Metcalfe CEP Transfer for `classHSP K`**: over an algebraic language `L`, if
`classHSP K` is congruence-distributive and every nontrivial substructure of a member of
`classFSI (classHSP K)` is finitely subdirectly irreducible, then `classHSP K` satisfies `CEP` if
and only if `classFSI (classHSP K)` satisfies `CEP`. -/
theorem hasClassCEP_classHSP_iff_classFSI [L.IsAlgebraic]
    {K : Set (Bundled.{w} L.Structure)} (hCD : IsCongruenceDistributiveClass (classHSP K))
    (hSub : ∀ M ∈ classFSI (classHSP K), ∀ S : L.Substructure M,
      Nontrivial S → IsFinitelySubdirectlyIrreducible L S) :
    HasClassCEP (classHSP K) ↔ HasClassCEP (classFSI (classHSP K)) := by
  rw [hasClassCEP_classHSP_iff_algVariety, ← classFSI_algVariety_eq]
  exact hasClassCEP_algVariety_iff_classFSI
    (isCongruenceDistributiveClass_classHSP_iff_algVariety.mp hCD)
    fun M hM S hSnt ↦ hSub M (classFSI_algVariety_eq K ▸ hM) S hSnt

/-- **Fussner–Metcalfe CEP Transfer for `Variety.algClass`**: over an algebraic language `L`, for
any syntactic variety `V : L.Variety` whose nonempty algebra class `V.algClass` is
congruence-distributive and whose `FSI` members have `FSI` nontrivial substructures, `V.algClass`
has `CEP` if and only if `classFSI V.algClass` has `CEP`. -/
theorem Variety.hasClassCEP_algClass_iff_classFSI [L.IsAlgebraic]
    (V : L.Variety)
    (hCD : IsCongruenceDistributiveClass
      (PaperLib.FirstOrder.Language.Variety.algClass V : Set (Bundled.{w} L.Structure)))
    (hSub : ∀ M ∈ classFSI
        (PaperLib.FirstOrder.Language.Variety.algClass V : Set (Bundled.{w} L.Structure)),
      ∀ S : L.Substructure M, Nontrivial S → IsFinitelySubdirectlyIrreducible L S) :
    HasClassCEP
        (PaperLib.FirstOrder.Language.Variety.algClass V : Set (Bundled.{w} L.Structure)) ↔
      HasClassCEP (classFSI
        (PaperLib.FirstOrder.Language.Variety.algClass V : Set (Bundled.{w} L.Structure))) :=
  hasClassCEP_iff_classFSI
    (fun _ hB Φ ↦ PaperLib.FirstOrder.Language.Variety.quotient_mem_algClass hB Φ) hCD
    fun M hM S hSnt ↦
      ⟨PaperLib.FirstOrder.Language.Variety.algClassS_algClass_subset V
        ⟨hSnt.to_nonempty, M, hM.1, ⟨S.subtype⟩⟩, hSub M hM S hSnt⟩

/-- **Fussner–Metcalfe CEP Transfer for `modelsFinEquations V.equations`**. -/
theorem Variety.hasClassCEP_modelsFinEquations_iff_classFSI [L.IsAlgebraic]
    (V : L.Variety)
    (hCD : IsCongruenceDistributiveClass (modelsFinEquations.{u, v, w} V.equations))
    (hSub : ∀ M ∈ classFSI (modelsFinEquations.{u, v, w} V.equations), ∀ S : L.Substructure M,
      Nontrivial S → IsFinitelySubdirectlyIrreducible L S) :
    HasClassCEP (modelsFinEquations.{u, v, w} V.equations) ↔
      HasClassCEP (classFSI (modelsFinEquations.{u, v, w} V.equations)) := by
  rw [Variety.hasClassCEP_modelsFinEquations_iff_algClass,
    ← PaperLib.FirstOrder.Language.Variety.classFSI_algClass_eq]
  exact Variety.hasClassCEP_algClass_iff_classFSI V
    ((Variety.isCongruenceDistributiveClass_modelsFinEquations_iff_algClass V).mp hCD)
    fun M hM S hSnt ↦
      hSub M (PaperLib.FirstOrder.Language.Variety.classFSI_algClass_eq V ▸ hM) S hSnt

end FussnerMetcalfeTransfer

/-! ### Finite Hereditarily Simple Generator Corollary -/

section FiniteHereditarilySimpleGenerator

variable {L : Language.{u, v}} [L.IsAlgebraic]

/-- Over an algebraic language `L`, if `A` is finite, has only `⊥` and `⊤` as congruences, satisfies
`HasSubstructureCEP L A`, and generates a congruence-distributive variety, then every finitely
subdirectly irreducible member `M ∈ classFSI (algVariety {Bundled.of A})` is `L`-isomorphic to a
nontrivial `L`-substructure of `A` and is simple (`IsSimpleStructure L M`). -/
theorem exists_substructure_equiv_of_mem_classFSI_singleton {A : Type w} [L.Structure A] [Finite A]
    (hA : ∀ c : L.Congruence A, c = ⊥ ∨ c = ⊤) (hSub : HasSubstructureCEP L A)
    (hCD : IsCongruenceDistributiveClass (classHSP {Bundled.of (c := L.Structure) A}))
    {M : Bundled.{w} L.Structure}
    (hM : M ∈ classFSI (algVariety {Bundled.of (c := L.Structure) A})) :
    (∃ S : L.Substructure A, Nontrivial S ∧ Nonempty (M ≃[L] S)) ∧ IsSimpleStructure L M := by
  let AB : Bundled.{w} L.Structure := Bundled.of (c := L.Structure) A
  have : Finite AB := ‹Finite A›
  have hM_hsp : M ∈ classFSI (classHSP {AB}) := (classFSI_algVariety_eq {AB}) ▸ hM
  have hM_nt : Nontrivial M := hM_hsp.2.nontrivial
  obtain ⟨C, hC, f, hf⟩ := classFSI_classHSP_singleton_subset hCD hM_hsp
  obtain ⟨_, rfl, S, hS_ne, ⟨eCS⟩⟩ := mem_algClassS_iff_exists_nonempty_substructure.mp hC
  let g : S →[L] M := f.comp eCS.symm.toHom
  have hg_surj : Function.Surjective g := hf.comp eCS.symm.surjective
  have hS_con : ∀ θ : L.Congruence S, θ = ⊥ ∨ θ = ⊤ :=
    (hasSubstructureCEP_iff_forall_substructure_simple hA).mp hSub S hS_ne
  let iso : S ≃[L] M := Equiv.ofSurjectiveOfForallCongruence hS_con g hg_surj
  exact ⟨⟨S, iso.toEquiv.nontrivial_congr.mpr hM_nt, ⟨iso.symm⟩⟩,
    isSimpleStructure_of_surjective_of_forall_congruence hS_con hg_surj⟩

/-- `IsSimpleStructure` specialization of `exists_substructure_equiv_of_mem_classFSI_singleton`. -/
theorem IsSimpleStructure.exists_substructure_equiv_of_mem_classFSI_singleton {A : Type w}
    [L.Structure A] [Finite A] (hA : IsSimpleStructure L A) (hSub : HasSubstructureCEP L A)
    (hCD : IsCongruenceDistributiveClass (classHSP {Bundled.of (c := L.Structure) A}))
    {M : Bundled.{w} L.Structure}
    (hM : M ∈ classFSI (algVariety {Bundled.of (c := L.Structure) A})) :
    (∃ S : L.Substructure A, Nontrivial S ∧ Nonempty (M ≃[L] S)) ∧ IsSimpleStructure L M :=
  PaperLib.FirstOrder.Language.exists_substructure_equiv_of_mem_classFSI_singleton
    hA.eq_bot_or_eq_top hSub hCD hM

/-- Under the hypotheses of `exists_substructure_equiv_of_mem_classFSI_singleton`,
`classFSI (algVariety {Bundled.of A})` satisfies `HasClassCEP`. -/
theorem hasClassCEP_classFSI_singleton_of_forall_simple {A : Type w}
    [L.Structure A] [Finite A] (hA : ∀ c : L.Congruence A, c = ⊥ ∨ c = ⊤)
    (hSub : HasSubstructureCEP L A)
    (hCD : IsCongruenceDistributiveClass (classHSP {Bundled.of (c := L.Structure) A})) :
    HasClassCEP (classFSI (algVariety {Bundled.of (c := L.Structure) A})) :=
  hasClassCEP_of_forall_isSimpleStructure fun _ hM ↦
    (exists_substructure_equiv_of_mem_classFSI_singleton hA hSub hCD hM).2

/-- For a finite simple structure `A` satisfying `HasSubstructureCEP L A` and generating a
congruence-distributive variety, `classFSI (algVariety {Bundled.of A})` satisfies `CEP`. -/
theorem hasClassCEP_classFSI_singleton_of_simple {A : Type w} [L.Structure A]
    [Finite A] (hA : IsSimpleStructure L A) (hSub : HasSubstructureCEP L A)
    (hCD : IsCongruenceDistributiveClass (classHSP {Bundled.of (c := L.Structure) A})) :
    HasClassCEP (classFSI (algVariety {Bundled.of (c := L.Structure) A})) :=
  hasClassCEP_classFSI_singleton_of_forall_simple hA.eq_bot_or_eq_top hSub hCD

/-- **Finite Hereditarily Simple Generator Theorem (`algVariety` form, general congruences)**: over
an algebraic language `L`, if `A` is finite, has only `⊥` and `⊤` as congruences, satisfies
`HasSubstructureCEP L A`, and `classHSP {Bundled.of A}` is congruence-distributive, then
`algVariety {Bundled.of A}` satisfies `HasClassCEP`. -/
theorem hasClassCEP_algVariety_singleton_of_forall_simple {A : Type w}
    [L.Structure A] [Finite A] (hA : ∀ c : L.Congruence A, c = ⊥ ∨ c = ⊤)
    (hSub : HasSubstructureCEP L A)
    (hCD : IsCongruenceDistributiveClass (classHSP {Bundled.of (c := L.Structure) A})) :
    HasClassCEP (algVariety {Bundled.of (c := L.Structure) A}) := by
  refine (hasClassCEP_algVariety_iff_classFSI
    (isCongruenceDistributiveClass_classHSP_iff_algVariety.mp hCD) ?_).mpr
    (hasClassCEP_classFSI_singleton_of_forall_simple hA hSub hCD)
  intro M hM T hT_nt
  obtain ⟨⟨S, _, ⟨eMS⟩⟩, _⟩ := exists_substructure_equiv_of_mem_classFSI_singleton hA hSub hCD hM
  let emb : T ↪[L] A := S.subtype.comp (eMS.toEmbedding.comp T.subtype)
  let U : L.Substructure A := emb.toHom.range
  obtain ⟨t₀⟩ := hT_nt.to_nonempty
  have hU_ne : (U : Set A).Nonempty := ⟨emb t₀, emb.toHom.mem_range_self t₀⟩
  have hU_nt : Nontrivial U := emb.equivRange.toEquiv.nontrivial_congr.mp hT_nt
  have hU_simple : IsSimpleStructure L U :=
    ⟨hU_nt, (hasSubstructureCEP_iff_forall_substructure_simple hA).mp hSub U hU_ne⟩
  exact PaperLib.FirstOrder.Language.IsSimpleStructure.isFinitelySubdirectlyIrreducible
    (emb.equivRange.isSimpleStructure_iff.mpr hU_simple)

/-- **Finite Hereditarily Simple Generator Theorem (`algVariety` form)**: over an algebraic
language `L`, if `A` is a finite simple `L`-structure satisfying `HasSubstructureCEP L A` and
generating a congruence-distributive variety, then `algVariety {Bundled.of A}` satisfies
`HasClassCEP`. -/
theorem hasClassCEP_algVariety_singleton_of_simple {A : Type w} [L.Structure A]
    [Finite A] (hA : IsSimpleStructure L A) (hSub : HasSubstructureCEP L A)
    (hCD : IsCongruenceDistributiveClass (classHSP {Bundled.of (c := L.Structure) A})) :
    HasClassCEP (algVariety {Bundled.of (c := L.Structure) A}) :=
  hasClassCEP_algVariety_singleton_of_forall_simple hA.eq_bot_or_eq_top hSub hCD

/-- **Finite Hereditarily Simple Generator Theorem (`classHSP` form, general congruences)**: over
an algebraic language `L`, if `A` is finite, has only `⊥` and `⊤` as congruences, satisfies
`HasSubstructureCEP L A`, and `classHSP {Bundled.of A}` is congruence-distributive, then
`classHSP {Bundled.of A}` satisfies `HasClassCEP`. -/
theorem hasClassCEP_classHSP_singleton_of_forall_simple {A : Type w}
    [L.Structure A] [Finite A] (hA : ∀ c : L.Congruence A, c = ⊥ ∨ c = ⊤)
    (hSub : HasSubstructureCEP L A)
    (hCD : IsCongruenceDistributiveClass (classHSP {Bundled.of (c := L.Structure) A})) :
    HasClassCEP (classHSP {Bundled.of (c := L.Structure) A}) :=
  hasClassCEP_classHSP_iff_algVariety.mpr
    (hasClassCEP_algVariety_singleton_of_forall_simple hA hSub hCD)

/-- **Finite Hereditarily Simple Generator Theorem (`classHSP` form)**: over an algebraic language
`L`, if `A` is a finite simple `L`-structure satisfying `HasSubstructureCEP L A` and generating a
congruence-distributive variety, then `classHSP {Bundled.of A}` satisfies `HasClassCEP`. -/
theorem hasClassCEP_classHSP_singleton_of_simple {A : Type w} [L.Structure A]
    [Finite A] (hA : IsSimpleStructure L A) (hSub : HasSubstructureCEP L A)
    (hCD : IsCongruenceDistributiveClass (classHSP {Bundled.of (c := L.Structure) A})) :
    HasClassCEP (classHSP {Bundled.of (c := L.Structure) A}) :=
  hasClassCEP_classHSP_singleton_of_forall_simple hA.eq_bot_or_eq_top hSub hCD

end FiniteHereditarilySimpleGenerator

/-! ### Five-Element Sharpness Counterexample Refuting Unguarded CEP Transfer -/

section SharpnessCounterexample

/-- Arity-indexed function symbols of `cepCounterLang`, modeling the 5-element sharpness
counterexample algebra `{0, a, b, 1, ⊤}` (`Fin 5`). -/
inductive CepCounterOp : ℕ → Type
  /-- Nullary bottom constant `0`. -/
  | zero : CepCounterOp 0
  /-- Unary Boolean complement on `{0, 1, 2, 3}` mapping `4` (`⊤`) to `0`. -/
  | comp : CepCounterOp 1
  /-- Unary probe sending `4` (`⊤`) to `1` (`a`) and `{0, 1, 2, 3}` to `0`. -/
  | probe : CepCounterOp 1
  /-- Binary distributive-lattice meet `⊓` on `{0 < 1, 2 < 3 < 4}`. -/
  | meet : CepCounterOp 2
  /-- Binary distributive-lattice join `⊔` on `{0 < 1, 2 < 3 < 4}`. -/
  | join : CepCounterOp 2
  /-- Binary gate agreeing with `meet` on `{0, 1, 2, 3}`, annihilated by `0`, and absorbing to
  `4` (`⊤`) on `(4, x)` and `(x, 4)` for `x ∈ {1, 2, 3, 4}`. -/
  | gate : CepCounterOp 2

/-- Concrete algebraic language `cepCounterLang : Language.{0, 0}` for the 5-element counterexample
witnessing sharpness of subalgebra closure in `hasClassCEP_iff_classFSI`. -/
@[expose] def cepCounterLang : Language.{0, 0} := ⟨CepCounterOp, fun _ ↦ Empty⟩

/-- `cepCounterLang` has empty relation types at every arity and is therefore algebraic. -/
instance instIsAlgebraicCepCounterLang : cepCounterLang.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- `cepCounterLang` possesses the nullary constant symbol `CepCounterOp.zero`. -/
instance instNonemptyConstantsCepCounterLang : Nonempty cepCounterLang.Constants :=
  ⟨CepCounterOp.zero⟩

/-- Five-element carrier `Fin 5` (`{0, 1, 2, 3, 4}` representing `{0, a, b, 1, ⊤}`) of the
sharpness counterexample refuting unguarded `CEP` transfer from `classFSI V` to `V`. -/
abbrev CepCounterElem : Type := Fin 5

/-- Unary complement table `![3, 2, 1, 0, 0]` on `CepCounterElem`. -/
@[expose] def cepComp : CepCounterElem → CepCounterElem := ![3, 2, 1, 0, 0]

/-- Unary probe table `![0, 0, 0, 0, 1]` on `CepCounterElem`. -/
@[expose] def cepProbe : CepCounterElem → CepCounterElem := ![0, 0, 0, 0, 1]

/-- Binary distributive-lattice meet on `CepCounterElem` (`{0 < 1, 2 < 3 < 4}` with `1 ⊓ 2 = 0`). -/
@[expose] def cepMeet : CepCounterElem → CepCounterElem → CepCounterElem
  | 0, _ | _, 0 => 0
  | 4, y => y
  | x, 4 => x
  | 3, y => y
  | x, 3 => x
  | 1, 1 => 1
  | 2, 2 => 2
  | _, _ => 0

/-- Binary distributive-lattice join on `CepCounterElem` (`{0 < 1, 2 < 3 < 4}` with `1 ⊔ 2 = 3`). -/
@[expose] def cepJoin : CepCounterElem → CepCounterElem → CepCounterElem
  | 4, _ | _, 4 => 4
  | 0, y => y
  | x, 0 => x
  | 3, _ | _, 3 => 3
  | 1, 1 => 1
  | 2, 2 => 2
  | _, _ => 3

/-- Binary gate operation on `CepCounterElem`: agrees with `cepMeet` on `{0, 1, 2, 3}`, satisfies
`cepGate 4 0 = cepGate 0 4 = 0`, and satisfies `cepGate 4 x = cepGate x 4 = 4` for `x ≠ 0`. -/
@[expose] def cepGate (x y : CepCounterElem) : CepCounterElem :=
  if x = 0 ∨ y = 0 then 0 else if x = 4 ∨ y = 4 then 4 else cepMeet x y

/-- Canonical `cepCounterLang`-structure on `CepCounterElem` (`Fin 5`). -/
instance instStructureCepCounterElem : cepCounterLang.Structure CepCounterElem where
  funMap f v := match f with
    | .zero => 0
    | .comp => cepComp (v 0)
    | .probe => cepProbe (v 0)
    | .meet => cepMeet (v 0) (v 1)
    | .join => cepJoin (v 0) (v 1)
    | .gate => cepGate (v 0) (v 1)
  RelMap r _ := Empty.elim r

/-- Evaluation of `CepCounterOp.zero` on `CepCounterElem`. -/
@[simp, grind =] theorem cepCounterElem_funMap_zero (v : Fin 0 → CepCounterElem) :
    Structure.funMap (L := cepCounterLang) CepCounterOp.zero v = 0 := rfl

/-- Evaluation of `CepCounterOp.comp` on `CepCounterElem`. -/
@[simp, grind =] theorem cepCounterElem_funMap_comp (v : Fin 1 → CepCounterElem) :
    Structure.funMap (L := cepCounterLang) CepCounterOp.comp v = cepComp (v 0) := rfl

/-- Evaluation of `CepCounterOp.probe` on `CepCounterElem`. -/
@[simp, grind =] theorem cepCounterElem_funMap_probe (v : Fin 1 → CepCounterElem) :
    Structure.funMap (L := cepCounterLang) CepCounterOp.probe v = cepProbe (v 0) := rfl

/-- Evaluation of `CepCounterOp.meet` on `CepCounterElem`. -/
@[simp, grind =] theorem cepCounterElem_funMap_meet (v : Fin 2 → CepCounterElem) :
    Structure.funMap (L := cepCounterLang) CepCounterOp.meet v = cepMeet (v 0) (v 1) := rfl

/-- Evaluation of `CepCounterOp.join` on `CepCounterElem`. -/
@[simp, grind =] theorem cepCounterElem_funMap_join (v : Fin 2 → CepCounterElem) :
    Structure.funMap (L := cepCounterLang) CepCounterOp.join v = cepJoin (v 0) (v 1) := rfl

/-- Evaluation of `CepCounterOp.gate` on `CepCounterElem`. -/
@[simp, grind =] theorem cepCounterElem_funMap_gate (v : Fin 2 → CepCounterElem) :
    Structure.funMap (L := cepCounterLang) CepCounterOp.gate v = cepGate (v 0) (v 1) := rfl

private def cepMeetTerm {α : Type*} (t₁ t₂ : cepCounterLang.Term α) : cepCounterLang.Term α :=
  Term.func (L := cepCounterLang) CepCounterOp.meet (Fin.cases t₁ fun _ ↦ t₂)

private def cepJoinTerm {α : Type*} (t₁ t₂ : cepCounterLang.Term α) : cepCounterLang.Term α :=
  Term.func (L := cepCounterLang) CepCounterOp.join (Fin.cases t₁ fun _ ↦ t₂)

private def cepCounterJonssonTerms : Fin 3 → cepCounterLang.Term (Fin 3)
  | 0 => Term.var 0
  | 1 => cepJoinTerm
      (cepJoinTerm (cepMeetTerm (Term.var 0) (Term.var 1))
        (cepMeetTerm (Term.var 1) (Term.var 2)))
      (cepMeetTerm (Term.var 2) (Term.var 0))
  | 2 => Term.var 2

private theorem isJonssonTermSeqOn_cepCounterElem :
    IsJonssonTermSeqOn cepCounterLang CepCounterElem cepCounterJonssonTerms := by
  refine ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun i x y ↦ ?_, fun i hi x z ↦ ?_,
    fun i hi x z ↦ ?_⟩
  · fin_cases i
    exacts [rfl, (by decide : ∀ a b : Fin 5,
      cepJoin (cepJoin (cepMeet a b) (cepMeet b a)) (cepMeet a a) = a) x y, rfl]
  · fin_cases i
    exacts [(by decide : ∀ a c : Fin 5,
      a = cepJoin (cepJoin (cepMeet a a) (cepMeet a c)) (cepMeet c a)) x z,
      (Nat.not_even_one hi).elim]
  · fin_cases i
    exacts [(Nat.not_odd_zero hi).elim, (by decide : ∀ a c : Fin 5,
      cepJoin (cepJoin (cepMeet a c) (cepMeet c c)) (cepMeet c a) = c) x z]

/-- The variety `classHSP {Bundled.of CepCounterElem}` is congruence-distributive, witnessed by the
lattice majority term `((x ⊓ y) ⊔ (y ⊓ z)) ⊔ (z ⊓ x)`. -/
theorem isCongruenceDistributiveClass_classHSP_cepCounterElem :
    IsCongruenceDistributiveClass
      (classHSP {Bundled.of (c := cepCounterLang.Structure) CepCounterElem}) :=
  (isCongruenceDistributiveClass_classHSP_iff.{0, 0, 0} _).mpr
    ⟨2, cepCounterJonssonTerms, by rintro A rfl; exact isJonssonTermSeqOn_cepCounterElem⟩

/-- The nonempty variety `algVariety {Bundled.of CepCounterElem}` is congruence-distributive. -/
theorem isCongruenceDistributiveClass_algVariety_cepCounterElem :
    IsCongruenceDistributiveClass
      (algVariety {Bundled.of (c := cepCounterLang.Structure) CepCounterElem}) :=
  isCongruenceDistributiveClass_classHSP_iff_algVariety.mp
    isCongruenceDistributiveClass_classHSP_cepCounterElem

private def cepSymmDiff (x y : CepCounterElem) : CepCounterElem :=
  cepJoin (cepMeet x (cepComp y)) (cepMeet (cepComp x) y)

private lemma cep_congruence_symmDiff {θ : cepCounterLang.Congruence CepCounterElem}
    {x y : CepCounterElem} (hxy : θ x y) : θ (cepSymmDiff x x) (cepSymmDiff x y) := by
  have hc : θ (cepComp x) (cepComp y) :=
    θ.fun_equiv CepCounterOp.comp (x := ![x]) (y := ![y]) fun | 0 => hxy
  have hm₁ : θ (cepMeet x (cepComp x)) (cepMeet x (cepComp y)) :=
    θ.fun_equiv CepCounterOp.meet (x := ![x, cepComp x]) (y := ![x, cepComp y])
      fun | 0 => θ.refl x | 1 => hc
  have hm₂ : θ (cepMeet (cepComp x) x) (cepMeet (cepComp x) y) :=
    θ.fun_equiv CepCounterOp.meet (x := ![cepComp x, x]) (y := ![cepComp x, y])
      fun | 0 => θ.refl (cepComp x) | 1 => hxy
  exact θ.fun_equiv CepCounterOp.join
    (x := ![cepMeet x (cepComp x), cepMeet (cepComp x) x])
    (y := ![cepMeet x (cepComp y), cepMeet (cepComp x) y])
    fun | 0 => hm₁ | 1 => hm₂

private lemma cep_congruence_eq_top_of_rel_zero {θ : cepCounterLang.Congruence CepCounterElem}
    {u : CepCounterElem} (hu : u ≠ 0) (h0u : θ 0 u) : θ = ⊤ := by
  have hg := θ.fun_equiv CepCounterOp.gate (x := ![4, 0]) (y := ![4, u])
    fun | 0 => θ.refl 4 | 1 => h0u
  have hg₀ : cepGate 4 0 = 0 := rfl
  have hgu : cepGate 4 u = 4 := (by decide : ∀ v : Fin 5, v ≠ 0 → cepGate 4 v = 4) u hu
  change θ (cepGate 4 0) (cepGate 4 u) at hg
  rw [hg₀, hgu] at hg
  have hall : ∀ z : CepCounterElem, θ z 4 := fun z ↦ by
    have hj := θ.fun_equiv CepCounterOp.join (x := ![0, z]) (y := ![4, z])
      fun | 0 => hg | 1 => θ.refl z
    have hj₀ : cepJoin 0 z = z := (by decide : ∀ v : Fin 5, cepJoin 0 v = v) z
    have hj₄ : cepJoin 4 z = 4 := rfl
    change θ (cepJoin 0 z) (cepJoin 4 z) at hj
    rwa [hj₀, hj₄] at hj
  exact top_unique fun x y _ ↦ θ.trans (hall x) (θ.symm (hall y))

/-- The 5-element algebra `CepCounterElem` is simple (`IsSimpleStructure`). -/
theorem isSimpleStructure_cepCounterElem : IsSimpleStructure cepCounterLang CepCounterElem := by
  refine ⟨inferInstance, fun θ ↦ ?_⟩
  by_cases hbot : θ = ⊥
  · exact .inl hbot
  · refine .inr ?_
    have hex : ∃ x y : CepCounterElem, x ≠ y ∧ θ x y := by
      by_contra hno; push Not at hno
      exact hbot (_root_.FirstOrder.Language.Congruence.ext fun x y ↦
        ⟨fun hxy ↦ by_contra fun hne ↦ hno x y hne hxy, fun hxy ↦ hxy ▸ θ.refl x⟩)
    obtain ⟨x, y, hne, hxy⟩ := hex
    by_cases hy4 : y = 4
    · subst hy4
      have hp := θ.fun_equiv CepCounterOp.probe (x := ![x]) (y := ![4]) fun | 0 => hxy
      have hpx : cepProbe x = 0 := (by decide : ∀ v : Fin 5, v ≠ 4 → cepProbe v = 0) x hne
      change θ (cepProbe x) (cepProbe 4) at hp
      rw [hpx] at hp
      exact cep_congruence_eq_top_of_rel_zero (by decide : cepProbe 4 ≠ 0) hp
    · by_cases hx4 : x = 4
      · subst hx4
        have hp := θ.fun_equiv CepCounterOp.probe (x := ![y]) (y := ![4]) fun | 0 => θ.symm hxy
        have hpy : cepProbe y = 0 := (by decide : ∀ v : Fin 5, v ≠ 4 → cepProbe v = 0) y hne.symm
        change θ (cepProbe y) (cepProbe 4) at hp
        rw [hpy] at hp
        exact cep_congruence_eq_top_of_rel_zero (by decide : cepProbe 4 ≠ 0) hp
      · have hs := cep_congruence_symmDiff hxy
        have hs₀ : cepSymmDiff x x = 0 :=
          (by decide : ∀ a : Fin 5, a ≠ 4 → cepSymmDiff a a = 0) x hx4
        have hsu : cepSymmDiff x y ≠ 0 :=
          (by decide : ∀ a b : Fin 5, a ≠ 4 → b ≠ 4 → a ≠ b → cepSymmDiff a b ≠ 0) x y hx4 hy4 hne
        rw [hs₀] at hs
        exact cep_congruence_eq_top_of_rel_zero hsu hs

/-- Two-element minimum subalgebra `{0, 3}` of `CepCounterElem`. -/
@[expose] def cepSubTwo : cepCounterLang.Substructure CepCounterElem where
  carrier := {x : CepCounterElem | x = 0 ∨ x = 3}
  fun_mem {_} f v hv := by
    cases f
    · exact .inl rfl
    · exact (by decide : ∀ a : Fin 5, a = 0 ∨ a = 3 → cepComp a = 0 ∨ cepComp a = 3) (v 0) (hv 0)
    · exact (by decide : ∀ a : Fin 5, a = 0 ∨ a = 3 → cepProbe a = 0 ∨ cepProbe a = 3)
        (v 0) (hv 0)
    · exact (by decide : ∀ a b : Fin 5, (a = 0 ∨ a = 3) → (b = 0 ∨ b = 3) →
        cepMeet a b = 0 ∨ cepMeet a b = 3) (v 0) (v 1) (hv 0) (hv 1)
    · exact (by decide : ∀ a b : Fin 5, (a = 0 ∨ a = 3) → (b = 0 ∨ b = 3) →
        cepJoin a b = 0 ∨ cepJoin a b = 3) (v 0) (v 1) (hv 0) (hv 1)
    · exact (by decide : ∀ a b : Fin 5, (a = 0 ∨ a = 3) → (b = 0 ∨ b = 3) →
        cepGate a b = 0 ∨ cepGate a b = 3) (v 0) (v 1) (hv 0) (hv 1)

/-- Membership in `cepSubTwo` holds iff `x = 0 ∨ x = 3`. -/
@[simp, grind =] theorem mem_cepSubTwo_iff {x : CepCounterElem} :
    x ∈ cepSubTwo ↔ x = 0 ∨ x = 3 := Iff.rfl

/-- Four-element Boolean subalgebra `{0, 1, 2, 3}` (`{x | x ≠ 4}`) of `CepCounterElem`. -/
@[expose] def cepSubFour : cepCounterLang.Substructure CepCounterElem where
  carrier := {x : CepCounterElem | x ≠ 4}
  fun_mem {_} f v hv := by
    cases f
    · exact (by decide : (0 : Fin 5) ≠ 4)
    · exact (by decide : ∀ a : Fin 5, cepComp a ≠ 4) (v 0)
    · exact (by decide : ∀ a : Fin 5, cepProbe a ≠ 4) (v 0)
    · exact (by decide : ∀ a b : Fin 5, a ≠ 4 → b ≠ 4 → cepMeet a b ≠ 4) (v 0) (v 1) (hv 0) (hv 1)
    · exact (by decide : ∀ a b : Fin 5, a ≠ 4 → b ≠ 4 → cepJoin a b ≠ 4) (v 0) (v 1) (hv 0) (hv 1)
    · exact (by decide : ∀ a b : Fin 5, a ≠ 4 → b ≠ 4 → cepGate a b ≠ 4) (v 0) (v 1) (hv 0) (hv 1)

/-- Membership in `cepSubFour` holds iff `x ≠ 4`. -/
@[simp, grind =] theorem mem_cepSubFour_iff {x : CepCounterElem} :
    x ∈ cepSubFour ↔ x ≠ 4 := Iff.rfl

/-- **Subalgebra Classification for `CepCounterElem`**: the `cepCounterLang`-substructures of
`CepCounterElem` are precisely `cepSubTwo` (`{0, 3}`), `cepSubFour` (`{0, 1, 2, 3}`), and `⊤`. -/
theorem cepCounterElem_substructure_eq (S : cepCounterLang.Substructure CepCounterElem) :
    S = cepSubTwo ∨ S = cepSubFour ∨ S = ⊤ := by
  have h0 : (0 : CepCounterElem) ∈ S := S.fun_mem CepCounterOp.zero Fin.elim0 fun i ↦ i.elim0
  have h3 : (3 : CepCounterElem) ∈ S :=
    S.fun_mem CepCounterOp.comp ![0] fun i ↦ by fin_cases i; exact h0
  by_cases h4 : (4 : CepCounterElem) ∈ S
  · have h1 : (1 : CepCounterElem) ∈ S :=
      S.fun_mem CepCounterOp.probe ![4] fun i ↦ by fin_cases i; exact h4
    have h2 : (2 : CepCounterElem) ∈ S :=
      S.fun_mem CepCounterOp.comp ![1] fun i ↦ by fin_cases i; exact h1
    refine .inr (.inr (SetLike.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩))
    fin_cases x; exacts [h0, h1, h2, h3, h4]
  · by_cases h12 : (1 : CepCounterElem) ∈ S ∨ (2 : CepCounterElem) ∈ S
    · have h12_both : (1 : CepCounterElem) ∈ S ∧ (2 : CepCounterElem) ∈ S := by
        rcases h12 with h1 | h2
        · exact ⟨h1, S.fun_mem CepCounterOp.comp ![1] fun i ↦ by fin_cases i; exact h1⟩
        · exact ⟨S.fun_mem CepCounterOp.comp ![2] fun i ↦ by fin_cases i; exact h2, h2⟩
      refine .inr (.inl (SetLike.ext fun x ↦
        ⟨fun hx ↦ mem_cepSubFour_iff.mpr fun hEq ↦ h4 (hEq ▸ hx), fun hx ↦ ?_⟩))
      fin_cases x
      exacts [h0, h12_both.1, h12_both.2, h3, (mem_cepSubFour_iff.mp hx rfl).elim]
    · push Not at h12
      refine .inl (SetLike.ext fun x ↦ ?_)
      fin_cases x
      exacts [⟨fun _ ↦ .inl rfl, fun _ ↦ h0⟩,
        ⟨fun hx ↦ (h12.1 hx).elim, fun h ↦
          False.elim (by rcases mem_cepSubTwo_iff.mp h with h | h <;> revert h <;> decide)⟩,
        ⟨fun hx ↦ (h12.2 hx).elim, fun h ↦
          False.elim (by rcases mem_cepSubTwo_iff.mp h with h | h <;> revert h <;> decide)⟩,
        ⟨fun _ ↦ .inr rfl, fun _ ↦ h3⟩,
        ⟨fun hx ↦ (h4 hx).elim, fun h ↦
          False.elim (by rcases mem_cepSubTwo_iff.mp h with h | h <;> revert h <;> decide)⟩]

/-- The two-element subalgebra `cepSubTwo` (`{0, 3}`) is simple (`IsSimpleStructure`). -/
theorem isSimpleStructure_cepSubTwo : IsSimpleStructure cepCounterLang cepSubTwo := by
  refine isSimpleStructure_of_exists_pair (a := ⟨0, .inl rfl⟩) (b := ⟨3, .inr rfl⟩)
    (fun h ↦ by have h' := congrArg Subtype.val h; revert h'; decide) fun ⟨x, hx⟩ ↦ ?_
  rcases hx with rfl | rfl; exacts [.inl rfl, .inr rfl]

/-- `cepSubTwo` has a nontrivial carrier (`0 ≠ 3`). -/
instance instNontrivialCepSubTwo : Nontrivial cepSubTwo :=
  isSimpleStructure_cepSubTwo.nontrivial

/-- First Boolean coordinate map `{0, 1, 2, 3} → {0, 3}` sending `0, 1 ↦ 0` and `2, 3 ↦ 3`. -/
@[expose] def cepFstCoord : CepCounterElem → CepCounterElem
  | 2 | 3 => 3
  | _ => 0

/-- Second Boolean coordinate map `{0, 1, 2, 3} → {0, 3}` sending `0, 2 ↦ 0` and `1, 3 ↦ 3`. -/
@[expose] def cepSndCoord : CepCounterElem → CepCounterElem
  | 1 | 3 => 3
  | _ => 0

/-- Inverse Boolean pair decoder `{0, 3} × {0, 3} → {0, 1, 2, 3}`. -/
@[expose] def cepPairDecode : CepCounterElem → CepCounterElem → CepCounterElem
  | 0, 3 => 1
  | 3, 0 => 2
  | 3, 3 => 3
  | _, _ => 0

/-- Explicit `cepCounterLang`-isomorphism `cepSubFour ≃[cepCounterLang] cepSubTwo × cepSubTwo`
sending `0 ↦ (0, 0)`, `1 ↦ (0, 3)`, `2 ↦ (3, 0)`, and `3 ↦ (3, 3)`. -/
@[expose] def cepSubFourEquivProd : cepSubFour ≃[cepCounterLang] cepSubTwo × cepSubTwo where
  toFun x :=
    (⟨cepFstCoord x.1, (by decide : ∀ a : Fin 5, cepFstCoord a = 0 ∨ cepFstCoord a = 3) x.1⟩,
     ⟨cepSndCoord x.1, (by decide : ∀ a : Fin 5, cepSndCoord a = 0 ∨ cepSndCoord a = 3) x.1⟩)
  invFun p := ⟨cepPairDecode p.1.1 p.2.1,
    (by decide : ∀ a b : Fin 5, cepPairDecode a b ≠ 4) p.1.1 p.2.1⟩
  left_inv x := Subtype.ext <|
    (by decide : ∀ a : Fin 5, a ≠ 4 → cepPairDecode (cepFstCoord a) (cepSndCoord a) = a) x.1 x.2
  right_inv p := by
    have h := (by decide : ∀ a b : Fin 5, (a = 0 ∨ a = 3) → (b = 0 ∨ b = 3) →
      cepFstCoord (cepPairDecode a b) = a ∧ cepSndCoord (cepPairDecode a b) = b)
      p.1.1 p.2.1 p.1.2 p.2.2
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  map_fun' {_} f v := by
    cases f
    · rfl
    · have h := (by decide : ∀ a : Fin 5, a ≠ 4 →
        cepFstCoord (cepComp a) = cepComp (cepFstCoord a) ∧
          cepSndCoord (cepComp a) = cepComp (cepSndCoord a)) (v 0).1 (v 0).2
      exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
    · have h := (by decide : ∀ a : Fin 5, a ≠ 4 →
        cepFstCoord (cepProbe a) = cepProbe (cepFstCoord a) ∧
          cepSndCoord (cepProbe a) = cepProbe (cepSndCoord a)) (v 0).1 (v 0).2
      exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
    · have h := (by decide : ∀ a b : Fin 5, a ≠ 4 → b ≠ 4 →
        cepFstCoord (cepMeet a b) = cepMeet (cepFstCoord a) (cepFstCoord b) ∧
          cepSndCoord (cepMeet a b) = cepMeet (cepSndCoord a) (cepSndCoord b))
        (v 0).1 (v 1).1 (v 0).2 (v 1).2
      exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
    · have h := (by decide : ∀ a b : Fin 5, a ≠ 4 → b ≠ 4 →
        cepFstCoord (cepJoin a b) = cepJoin (cepFstCoord a) (cepFstCoord b) ∧
          cepSndCoord (cepJoin a b) = cepJoin (cepSndCoord a) (cepSndCoord b))
        (v 0).1 (v 1).1 (v 0).2 (v 1).2
      exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
    · have h := (by decide : ∀ a b : Fin 5, a ≠ 4 → b ≠ 4 →
        cepFstCoord (cepGate a b) = cepGate (cepFstCoord a) (cepFstCoord b) ∧
          cepSndCoord (cepGate a b) = cepGate (cepSndCoord a) (cepSndCoord b))
        (v 0).1 (v 1).1 (v 0).2 (v 1).2
      exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  map_rel' {_} r := Empty.elim r

/-- The 4-element subalgebra `cepSubFour` (`{0, 1, 2, 3}`) is NOT finitely subdirectly irreducible,
because `cepSubFour ≃[cepCounterLang] cepSubTwo × cepSubTwo` splits as a product of two nontrivial
structures. -/
theorem not_isFinitelySubdirectlyIrreducible_cepSubFour :
    ¬ IsFinitelySubdirectlyIrreducible cepCounterLang cepSubFour := by
  rw [PaperLib.FirstOrder.Language.Equiv.isFinitelySubdirectlyIrreducible_iff cepSubFourEquivProd]
  exact not_isFinitelySubdirectlyIrreducible_prod

/-- Every finitely subdirectly irreducible member of `classHSP {Bundled.of CepCounterElem}` is
`cepCounterLang`-isomorphic either to `cepSubTwo` (`2` elements) or to `CepCounterElem` (`5`
elements). -/
theorem exists_equiv_of_mem_classFSI_cepCounterElem {M : Bundled.{0} cepCounterLang.Structure}
    (hM : M ∈ classFSI (classHSP {Bundled.of (c := cepCounterLang.Structure) CepCounterElem})) :
    Nonempty (M ≃[cepCounterLang] cepSubTwo) ∨ Nonempty (M ≃[cepCounterLang] CepCounterElem) := by
  let B : Bundled.{0} cepCounterLang.Structure :=
    Bundled.of (c := cepCounterLang.Structure) CepCounterElem
  have : Finite B := (inferInstance : Finite CepCounterElem)
  have hM_nt : Nontrivial M := hM.2.nontrivial
  obtain ⟨C, hC, f, hf⟩ :=
    classFSI_classHSP_singleton_subset isCongruenceDistributiveClass_classHSP_cepCounterElem hM
  obtain ⟨_, rfl, S, _, ⟨eCS⟩⟩ := mem_algClassS_iff_exists_nonempty_substructure.mp hC
  let g : S →[cepCounterLang] M := f.comp eCS.symm.toHom
  have hg_surj : Function.Surjective g := hf.comp eCS.symm.surjective
  rcases cepCounterElem_substructure_eq S with rfl | rfl | rfl
  · exact .inl ⟨(IsSimpleStructure.equivOfSurjective isSimpleStructure_cepSubTwo g hg_surj).symm⟩
  · let π₁ : cepSubFour →[cepCounterLang] cepSubTwo :=
      (_root_.FirstOrder.Language.Hom.fst cepCounterLang cepSubTwo cepSubTwo).comp
        cepSubFourEquivProd.toHom
    let π₂ : cepSubFour →[cepCounterLang] cepSubTwo :=
      (_root_.FirstOrder.Language.Hom.snd cepCounterLang cepSubTwo cepSubTwo).comp
        cepSubFourEquivProd.toHom
    have hπ₁_surj : Function.Surjective π₁ :=
      (Prod.fst_surjective (β := cepSubTwo)).comp cepSubFourEquivProd.surjective
    have hπ₂_surj : Function.Surjective π₂ :=
      (Prod.snd_surjective (α := cepSubTwo)).comp cepSubFourEquivProd.surjective
    have hmeet_bot :
        _root_.FirstOrder.Language.Congruence.ker π₁ ⊓
          _root_.FirstOrder.Language.Congruence.ker π₂ = ⊥ := by
      have hprod_eq : π₁.prod π₂ = cepSubFourEquivProd.toHom := by ext x <;> rfl
      rw [← _root_.FirstOrder.Language.Congruence.ker_prod, hprod_eq,
        _root_.FirstOrder.Language.Congruence.ker_eq_bot_iff]
      exact cepSubFourEquivProd.injective
    have hSub_hsp : Bundled.of (c := cepCounterLang.Structure) cepSubFour ∈ classHSP {B} :=
      subset_classH _ ⟨B, subset_classP _ rfl, ⟨cepSubFour.subtype⟩⟩
    have hDist_sub : IsDistribLattice (cepCounterLang.Congruence cepSubFour) :=
      isCongruenceDistributiveClass_classHSP_cepCounterElem _ hSub_hsp
    let θ : cepCounterLang.Congruence cepSubFour := _root_.FirstOrder.Language.Congruence.ker g
    have hθ_irred : InfIrred θ :=
      PaperLib.FirstOrder.Language.Congruence.isFinitelySubdirectlyIrreducible_quotient_iff.mp <|
        (PaperLib.FirstOrder.Language.Equiv.isFinitelySubdirectlyIrreducible_iff
          (_root_.FirstOrder.Language.Congruence.quotientKerEquivOfSurjective g hg_surj)).mpr hM.2
    have hsup :
        (θ ⊔ _root_.FirstOrder.Language.Congruence.ker π₁) ⊓
          (θ ⊔ _root_.FirstOrder.Language.Congruence.ker π₂) = θ :=
      le_antisymm
        ((hDist_sub.le_sup_inf θ _ _).trans (sup_le le_rfl (hmeet_bot ▸ bot_le)))
        (le_inf le_sup_left le_sup_left)
    rcases hθ_irred.2 hsup with h₁ | h₂
    · let qEquiv := _root_.FirstOrder.Language.Congruence.quotientKerEquivOfSurjective π₁ hπ₁_surj
      let desc : cepSubTwo →[cepCounterLang] M :=
        ((_root_.FirstOrder.Language.Congruence.ker π₁).lift g (sup_eq_left.mp h₁)).comp
          qEquiv.symm.toHom
      have hdesc_surj : Function.Surjective desc :=
        ((_root_.FirstOrder.Language.Congruence.surjective_lift_iff (sup_eq_left.mp h₁)).mpr
          hg_surj).comp qEquiv.symm.surjective
      exact .inl
        ⟨(IsSimpleStructure.equivOfSurjective isSimpleStructure_cepSubTwo desc hdesc_surj).symm⟩
    · let qEquiv := _root_.FirstOrder.Language.Congruence.quotientKerEquivOfSurjective π₂ hπ₂_surj
      let desc : cepSubTwo →[cepCounterLang] M :=
        ((_root_.FirstOrder.Language.Congruence.ker π₂).lift g (sup_eq_left.mp h₂)).comp
          qEquiv.symm.toHom
      have hdesc_surj : Function.Surjective desc :=
        ((_root_.FirstOrder.Language.Congruence.surjective_lift_iff (sup_eq_left.mp h₂)).mpr
          hg_surj).comp qEquiv.symm.surjective
      exact .inl
        ⟨(IsSimpleStructure.equivOfSurjective isSimpleStructure_cepSubTwo desc hdesc_surj).symm⟩
  · have hTop_simple : IsSimpleStructure cepCounterLang
        (⊤ : cepCounterLang.Substructure CepCounterElem) :=
      Substructure.topEquiv.isSimpleStructure_iff.mpr isSimpleStructure_cepCounterElem
    exact .inr
      ⟨Substructure.topEquiv.comp (IsSimpleStructure.equivOfSurjective hTop_simple g hg_surj).symm⟩

/-- Every finitely subdirectly irreducible member of `classHSP {Bundled.of CepCounterElem}` is
simple (`IsSimpleStructure`). -/
theorem isSimpleStructure_of_mem_classFSI_cepCounterElem {M : Bundled.{0} cepCounterLang.Structure}
    (hM : M ∈ classFSI (classHSP {Bundled.of (c := cepCounterLang.Structure) CepCounterElem})) :
    IsSimpleStructure cepCounterLang M := by
  rcases exists_equiv_of_mem_classFSI_cepCounterElem hM with h | h <;> obtain ⟨e⟩ := h
  · exact e.symm.isSimpleStructure_iff.mp isSimpleStructure_cepSubTwo
  · exact e.symm.isSimpleStructure_iff.mp isSimpleStructure_cepCounterElem

/-- **Positive `classFSI` CEP on the sharpness counterexample**:
`classFSI (classHSP {Bundled.of CepCounterElem})` satisfies `HasClassCEP`. -/
theorem hasClassCEP_classFSI_classHSP_cepCounterElem :
    HasClassCEP
      (classFSI (classHSP {Bundled.of (c := cepCounterLang.Structure) CepCounterElem})) :=
  hasClassCEP_of_forall_isSimpleStructure fun _ hM ↦
    isSimpleStructure_of_mem_classFSI_cepCounterElem hM

/-- **Positive `classFSI` CEP (`algVariety` form)**:
`classFSI (algVariety {Bundled.of CepCounterElem})` satisfies `HasClassCEP`. -/
theorem hasClassCEP_classFSI_algVariety_cepCounterElem :
    HasClassCEP
      (classFSI (algVariety {Bundled.of (c := cepCounterLang.Structure) CepCounterElem})) := by
  rw [classFSI_algVariety_eq]
  exact hasClassCEP_classFSI_classHSP_cepCounterElem

/-- `CepCounterElem` fails `HasSubstructureCEP`: the projection kernel `ker π₁` (`0 ~ 1`, `0 ≁ 3`)
on the 4-element subalgebra `cepSubFour` does not extend to `CepCounterElem`. -/
theorem not_hasSubstructureCEP_cepCounterElem :
    ¬ HasSubstructureCEP cepCounterLang CepCounterElem := by
  intro hsub
  have hs0 : (0 : CepCounterElem) ∈ cepSubFour := mem_cepSubFour_iff.mpr (by decide)
  have hs1 : (1 : CepCounterElem) ∈ cepSubFour := mem_cepSubFour_iff.mpr (by decide)
  have hs3 : (3 : CepCounterElem) ∈ cepSubFour := mem_cepSubFour_iff.mpr (by decide)
  have hS_con :=
    ((PaperLib.FirstOrder.Language.IsSimpleStructure.hasSubstructureCEP_iff
      isSimpleStructure_cepCounterElem).mp hsub) cepSubFour ⟨0, hs0⟩
  let π₁ : cepSubFour →[cepCounterLang] cepSubTwo :=
    (_root_.FirstOrder.Language.Hom.fst cepCounterLang cepSubTwo cepSubTwo).comp
      cepSubFourEquivProd.toHom
  rcases hS_con (_root_.FirstOrder.Language.Congruence.ker π₁) with hbot | htop
  · have h01 : _root_.FirstOrder.Language.Congruence.ker π₁ ⟨0, hs0⟩ ⟨1, hs1⟩ := rfl
    rw [hbot, _root_.FirstOrder.Language.Congruence.bot_rel, Subtype.mk.injEq] at h01
    revert h01; decide
  · have h03 : _root_.FirstOrder.Language.Congruence.ker π₁ ⟨0, hs0⟩ ⟨3, hs3⟩ :=
      htop ▸ _root_.FirstOrder.Language.Congruence.top_rel _ _
    have hval : (0 : Fin 5) = 3 := congrArg Subtype.val h03
    revert hval; decide

/-- **Negative `CEP` on `algVariety {Bundled.of CepCounterElem}`**: despite `classFSI` satisfying
`CEP` and the variety being congruence-distributive, `algVariety {Bundled.of CepCounterElem}` does
NOT satisfy `HasClassCEP`. -/
theorem not_hasClassCEP_algVariety_cepCounterElem :
    ¬ HasClassCEP (algVariety {Bundled.of (c := cepCounterLang.Structure) CepCounterElem}) := by
  intro hcep
  refine not_hasSubstructureCEP_cepCounterElem fun S ⟨x₀, hx₀⟩ θ ↦ ?_
  let B : Bundled.{0} cepCounterLang.Structure :=
    Bundled.of (c := cepCounterLang.Structure) CepCounterElem
  have hB : B ∈ algVariety {B} := ⟨subset_classHSP {B} rfl, ⟨(0 : CepCounterElem)⟩⟩
  have hS : Bundled.of (c := cepCounterLang.Structure) S ∈ algVariety {B} :=
    algClassS_algVariety_subset {B} ⟨⟨⟨x₀, hx₀⟩⟩, B, hB, ⟨S.subtype⟩⟩
  exact hcep hS hB S.subtype θ

/-- **Negative `CEP` on `classHSP {Bundled.of CepCounterElem}`**:
`classHSP {Bundled.of CepCounterElem}` does NOT satisfy `HasClassCEP`. -/
theorem not_hasClassCEP_classHSP_cepCounterElem :
    ¬ HasClassCEP (classHSP {Bundled.of (c := cepCounterLang.Structure) CepCounterElem}) :=
  fun h ↦ not_hasClassCEP_algVariety_cepCounterElem
    (hasClassCEP_classHSP_iff_algVariety.mp h)

/-- **Sharpness of Subalgebra Closure in Fussner–Metcalfe `CEP` Transfer**: there exist an algebraic
first-order language `L` and a finite simple `L`-structure `A` generating a congruence-distributive
equational variety `V = classHSP {A} = algVariety {A}` such that `classFSI V` satisfies
`HasClassCEP` (every member of `classFSI V` is simple), yet `V` fails `HasClassCEP` because
`classFSI V` is not closed under nontrivial subalgebras. -/
theorem exists_congruenceDistributive_cep_classFSI_not_cep :
    ∃ (L : Language.{0, 0}) (_ : L.IsAlgebraic) (A : Bundled.{0} L.Structure),
      Finite A ∧
      IsSimpleStructure L A ∧
      IsEquationalVariety (classHSP {A}) ∧
      IsCongruenceDistributiveClass (classHSP {A}) ∧
      HasClassCEP (classFSI (algVariety {A})) ∧
      HasClassCEP (classFSI (classHSP {A})) ∧
      ¬ HasClassCEP (algVariety {A}) ∧
      ¬ HasClassCEP (classHSP {A}) :=
  ⟨cepCounterLang, inferInstance, Bundled.of (c := cepCounterLang.Structure) CepCounterElem,
    (inferInstance : Finite CepCounterElem), isSimpleStructure_cepCounterElem,
    isEquationalVariety_iff_eq_classHSP.mpr (classHSP_idem _).symm,
    isCongruenceDistributiveClass_classHSP_cepCounterElem,
    hasClassCEP_classFSI_algVariety_cepCounterElem,
    hasClassCEP_classFSI_classHSP_cepCounterElem,
    not_hasClassCEP_algVariety_cepCounterElem,
    not_hasClassCEP_classHSP_cepCounterElem⟩

end SharpnessCounterexample

end PaperLib.FirstOrder.Language
