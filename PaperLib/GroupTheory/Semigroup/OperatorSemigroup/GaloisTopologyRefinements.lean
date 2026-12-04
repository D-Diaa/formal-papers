/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Semigroup.OperatorSemigroup.Galois
public import PaperLib.GroupTheory.Semigroup.OperatorSemigroup.ThetaMorphism
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TFAE

/-!
# Galois Topology Refinements and Arrow-Set Characterizations

Extends `PaperLib.GroupTheory.Semigroup.OperatorSemigroup.Galois` and
`PaperLib.GroupTheory.Semigroup.OperatorSemigroup.ThetaMorphism` with four refinements proved
unconditionally under standard Lean axioms:

1. **Empty-base-compatible topology realizability (`realizersIntEnd`, `realizersIntAut`)**:
   without requiring `B.Nonempty`, `T.topoIntEnd hS B` (resp. `T.topoIntAut hS B`) is the
   coarsest topology on `↥S` whose nonempty closed quasi-`T`-subspaces containing `B ∩ S` are
   precisely the nonempty members of `T.intEndOn hS B` (resp. `T.intAutOn hS B`), and
   realizability is equivalent to binary union closure, `⊔`-closure in `T.SubTSpace`, and the
   topological-basis property for `{K'ᶜ | K' ∈ T.intEndOn hS B} ∪ {Set.univ}`.
2. **Complete-join sufficiency (`topoGSMn_realizable_of_sSup_closed`,
   `topoGSGr_realizable_of_sSup_closed`)**: closure of `T.gSMn hS B` (resp. `T.gSGr hS B`) under
   nonempty complete joins `sSup` suffices for topological realizability of `T.topoGSMn hS B`
   (resp. `T.topoGSGr hS B`).
3. **Codomain- and distributivity-free arrow refinements**: characterizations of `ArrowSet` into
   `T.tSpan V`, `ThetaArrowSet` into `T₂.tSpan V` (with and without `IsThetaDistributive`), and
   `ThetaBiArrowSet` via mutually inverse constructible maps without `IsThetaDistributive`.
4. **Concrete finite witnesses** on `Fin 2` (for `B = ∅` with both `∅ ∉ intEnd` and
   `∅ ∈ intEnd ∩ intAut`) and on `Fin 3` (for `ThetaBiArrowSet` without `IsThetaDistributive`).

## Main definitions

* `Semigroup.OperatorSemigroup.realizersIntEnd`, `Semigroup.OperatorSemigroup.realizersIntAut`:
  topologies on `↥S` realizing the nonempty members of `T.intEndOn hS B` and `T.intAutOn hS B`
  among nonempty closed quasi-`T`-subspaces containing `B ∩ S`.
* `Semigroup.OperatorSemigroup.intEndSubTSpace`, `Semigroup.OperatorSemigroup.intAutSubTSpace`:
  `T.intEnd hS B` and `T.intAut hS B` lifted into the complete lattice `T.SubTSpace`.

## Main results

* `Semigroup.OperatorSemigroup.subset_le_topoIntEnd_of_realizes_nonempty`,
  `Semigroup.OperatorSemigroup.subset_le_topoIntAut_of_realizes_nonempty`: coarseness of the
  closed-subbasis topologies among nonempty-closed realizers.
* `Semigroup.OperatorSemigroup.isTopologicalBasis_topoIntEnd_iff`,
  `Semigroup.OperatorSemigroup.isTopologicalBasis_topoIntAut_iff`: topological-basis criterion
  for binary union closure.
* `Semigroup.OperatorSemigroup.topoIntEnd_nonempty_realizable_tfae`,
  `Semigroup.OperatorSemigroup.topoIntAut_nonempty_realizable_tfae`: empty-base-compatible TFAE
  realizability characterizations.
* `Semigroup.OperatorSemigroup.topoGSMn_realizable_of_sSup_closed`,
  `Semigroup.OperatorSemigroup.topoGSGr_realizable_of_sSup_closed`: complete-join sufficiency
  for stabilizer topology realizability.
* `Semigroup.OperatorSemigroup.arrowSet_iff_exists_morphism_cod`,
  `Semigroup.OperatorSemigroup.thetaArrowSet_iff_exists_constructible_cod`,
  `Semigroup.OperatorSemigroup.thetaArrowSet_iff_exists_morphism_cod`,
  `Semigroup.OperatorSemigroup.thetaBiArrowSet_iff_exists_equiv`: codomain-explicit and
  distributivity-free arrow characterizations.
* `Semigroup.OperatorSemigroup.fin2_emptyBase_realizability_witness`,
  `Semigroup.OperatorSemigroup.fin3_thetaBiArrowSet_nonDistributive_witness`: finite separation
  witnesses.

## References

* [B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*][davey_priestley] (2002),
  2nd ed., Cambridge University Press, New York, Chapter 7, ISBN 0-521-78451-4,
  doi:10.1017/CBO9780511809088, MR1902334.
* [K. Denecke, M. Erné, and S. L. Wismath (eds.), *Galois Connections and Applications*] (2004),
  Kluwer Academic Publishers, Dordrecht, doi:10.1007/978-1-4020-1898-5.

## Tags

operator semigroup, Galois correspondence, closed-subbasis topology, arrow set, theta-morphism
-/

public section

namespace Semigroup.OperatorSemigroup

open scoped Topology

private lemma val_image_preimage_eq {D : Type*} {S K : Set D} (hK : K ⊆ S) :
    (Subtype.val : S → D) '' (Subtype.val ⁻¹' K) = K := by
  ext x; exact ⟨fun ⟨_, hy, hEq⟩ ↦ hEq ▸ hy, fun hx ↦ ⟨⟨x, hK hx⟩, hx, rfl⟩⟩

private lemma image_sInter_subtype {X : Type*} {P : X → Prop} {𝒞 : Set (Set {x // P x})}
    (hne : 𝒞.Nonempty) : (Subtype.val '' ⋂₀ 𝒞) = ⋂ K ∈ 𝒞, Subtype.val '' K := by
  ext x; simp only [Set.mem_image, Set.mem_sInter, Set.mem_iInter, Subtype.exists]
  refine ⟨fun ⟨y, hy, hmem, hEq⟩ K hK ↦ ⟨y, hy, hmem K hK, hEq⟩, fun h ↦ ?_⟩
  rcases hne with ⟨K₀, hK₀⟩; rcases h K₀ hK₀ with ⟨y, hy, _, rfl⟩
  exact ⟨y, hy, fun K hK ↦ by rcases h K hK with ⟨z, _, hz, heq⟩; subst heq; exact hz, rfl⟩

private lemma intEndOn_subset_quasi {D : Type*} {T : OperatorSemigroup D} {S : Set D}
    (hS : T.IsTSpace S) {B : Set D} : T.intEndOn hS B ⊆ T.quasiTSpacesOn S B := by
  rintro K' hK'
  rcases (mem_intEnd_iff_exists hS).1 ((mem_intEndOn_iff hS).1 hK') with ⟨_, hM, hBK, hfix⟩
  rw [mem_quasiTSpacesOn_iff]
  exact ⟨hfix ▸ fixedBy_isQuasiTSpace hS hM, fun _ ha ↦ by
    obtain ⟨b, hb, hba⟩ := hBK ha; exact Subtype.ext hba ▸ hb⟩

private lemma intAutOn_subset_quasi {D : Type*} {T : OperatorSemigroup D} {S : Set D}
    (hS : T.IsTSpace S) {B : Set D} : T.intAutOn hS B ⊆ T.quasiTSpacesOn S B := by
  rintro K' hK'
  rcases (mem_intAut_iff_exists hS).1 ((mem_intAutOn_iff hS).1 hK') with ⟨_, hG, hBK, hfix⟩
  rw [mem_quasiTSpacesOn_iff]
  exact ⟨hfix ▸ fixedByAut_isQuasiTSpace hS hG, fun _ ha ↦ by
    obtain ⟨b, hb, hba⟩ := hBK ha; exact Subtype.ext hba ▸ hb⟩

private lemma sInter_mem_intEndOn {D : Type*} {T : OperatorSemigroup D} {S : Set D}
    (hS : T.IsTSpace S) {B : Set D} {𝒞 : Set (Set S)} (hne : 𝒞.Nonempty)
    (h𝒞 : ∀ K' ∈ 𝒞, K' ∈ T.intEndOn hS B) : ⋂₀ 𝒞 ∈ T.intEndOn hS B := by
  rw [mem_intEndOn_iff, image_sInter_subtype hne, ← Set.sInter_image]
  exact sInter_mem_intEnd hS (hne.image _)
    (Set.forall_mem_image.2 fun K' hK' ↦ (mem_intEndOn_iff hS).1 (h𝒞 K' hK'))

private lemma sInter_mem_intAutOn {D : Type*} {T : OperatorSemigroup D} {S : Set D}
    (hS : T.IsTSpace S) {B : Set D} {𝒞 : Set (Set S)} (hne : 𝒞.Nonempty)
    (h𝒞 : ∀ K' ∈ 𝒞, K' ∈ T.intAutOn hS B) : ⋂₀ 𝒞 ∈ T.intAutOn hS B := by
  rw [mem_intAutOn_iff, image_sInter_subtype hne, ← Set.sInter_image]
  exact sInter_mem_intAut hS (hne.image _)
    (Set.forall_mem_image.2 fun K' hK' ↦ (mem_intAutOn_iff hS).1 (h𝒞 K' hK'))

private lemma biUnion_finset_mem_of_union {X : Type*} {ℱ : Set (Set X)}
    (hun : ∀ s₁ ∈ ℱ, ∀ s₂ ∈ ℱ, s₁ ∪ s₂ ∈ ℱ) {F : Finset (Set X)} (hFne : F.Nonempty)
    (hF : ∀ s ∈ F, s ∈ ℱ) : (⋃ s ∈ F, s) ∈ ℱ := by
  classical
  induction hFne using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hF a (Finset.mem_singleton_self a)
  | cons a F ha _ ih =>
    have hEq : (⋃ s ∈ Finset.cons a F ha, s) = a ∪ ⋃ s ∈ F, s := by ext x; simp
    rw [hEq]; exact hun a (hF a (Finset.mem_cons_self a F)) _
      (ih fun s hs ↦ hF s (Finset.mem_cons_of_mem hs))

/-! ### 1. Empty-Base-Compatible Topology Realizability -/

section EmptyBaseRealizability
variable {D : Type*}

/-- Topologies on `↥S` whose nonempty closed quasi-`T`-subspaces containing `B ∩ S` are
precisely the nonempty members of `T.intEndOn hS B`. -/
def realizersIntEnd (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (B : Set D) : Set (TopologicalSpace S) :=
  {t | {K' ∈ T.quasiTSpacesOn S B | IsClosed[t] K' ∧ K'.Nonempty} =
    {K' ∈ T.intEndOn hS B | K'.Nonempty}}

/-- Defining set-comprehension expression for `T.realizersIntEnd hS B`. -/
theorem realizersIntEnd_def (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (B : Set D) : T.realizersIntEnd hS B =
      {t | {K' ∈ T.quasiTSpacesOn S B | IsClosed[t] K' ∧ K'.Nonempty} =
        {K' ∈ T.intEndOn hS B | K'.Nonempty}} := by rfl

/-- Membership characterization for `T.realizersIntEnd hS B`. -/
@[simp, grind =] theorem mem_realizersIntEnd_iff {T : OperatorSemigroup D} {S : Set D}
    (hS : T.IsTSpace S) {B : Set D} {t : TopologicalSpace S} :
    t ∈ T.realizersIntEnd hS B ↔
      {K' ∈ T.quasiTSpacesOn S B | IsClosed[t] K' ∧ K'.Nonempty} =
        {K' ∈ T.intEndOn hS B | K'.Nonempty} := by rfl

/-- Topologies on `↥S` whose nonempty closed quasi-`T`-subspaces containing `B ∩ S` are
precisely the nonempty members of `T.intAutOn hS B`. -/
def realizersIntAut (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (B : Set D) : Set (TopologicalSpace S) :=
  {t | {K' ∈ T.quasiTSpacesOn S B | IsClosed[t] K' ∧ K'.Nonempty} =
    {K' ∈ T.intAutOn hS B | K'.Nonempty}}

/-- Defining set-comprehension expression for `T.realizersIntAut hS B`. -/
theorem realizersIntAut_def (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (B : Set D) : T.realizersIntAut hS B =
      {t | {K' ∈ T.quasiTSpacesOn S B | IsClosed[t] K' ∧ K'.Nonempty} =
        {K' ∈ T.intAutOn hS B | K'.Nonempty}} := by rfl

/-- Membership characterization for `T.realizersIntAut hS B`. -/
@[simp, grind =] theorem mem_realizersIntAut_iff {T : OperatorSemigroup D} {S : Set D}
    (hS : T.IsTSpace S) {B : Set D} {t : TopologicalSpace S} :
    t ∈ T.realizersIntAut hS B ↔
      {K' ∈ T.quasiTSpacesOn S B | IsClosed[t] K' ∧ K'.Nonempty} =
        {K' ∈ T.intAutOn hS B | K'.Nonempty} := by rfl

/-- `T.intEnd hS B` lifted into the complete lattice `T.SubTSpace hS.isQuasiTSpace`. -/
def intEndSubTSpace (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (B : Set D) : Set (T.SubTSpace hS.isQuasiTSpace) :=
  {K | (K : Set D) ∈ T.intEnd hS B}

/-- Defining set-comprehension expression for `T.intEndSubTSpace hS B`. -/
theorem intEndSubTSpace_def (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (B : Set D) :
    T.intEndSubTSpace hS B = {K : T.SubTSpace hS.isQuasiTSpace | (K : Set D) ∈ T.intEnd hS B} := by
  rfl

/-- Membership characterization for `T.intEndSubTSpace hS B`. -/
@[simp, grind =] theorem mem_intEndSubTSpace_iff {T : OperatorSemigroup D} {S : Set D}
    (hS : T.IsTSpace S) {B : Set D} {K : T.SubTSpace hS.isQuasiTSpace} :
    K ∈ T.intEndSubTSpace hS B ↔ (K : Set D) ∈ T.intEnd hS B := by rfl

/-- `T.intAut hS B` lifted into the complete lattice `T.SubTSpace hS.isQuasiTSpace`. -/
def intAutSubTSpace (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (B : Set D) : Set (T.SubTSpace hS.isQuasiTSpace) :=
  {K | (K : Set D) ∈ T.intAut hS B}

/-- Defining set-comprehension expression for `T.intAutSubTSpace hS B`. -/
theorem intAutSubTSpace_def (T : OperatorSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (B : Set D) :
    T.intAutSubTSpace hS B = {K : T.SubTSpace hS.isQuasiTSpace | (K : Set D) ∈ T.intAut hS B} := by
  rfl

/-- Membership characterization for `T.intAutSubTSpace hS B`. -/
@[simp, grind =] theorem mem_intAutSubTSpace_iff {T : OperatorSemigroup D} {S : Set D}
    (hS : T.IsTSpace S) {B : Set D} {K : T.SubTSpace hS.isQuasiTSpace} :
    K ∈ T.intAutSubTSpace hS B ↔ (K : Set D) ∈ T.intAut hS B := by rfl

section
variable {T : OperatorSemigroup D} {S : Set D}

/-- Every topology realizing the nonempty closed sets `T.intEndOn hS B` is finer than
`T.topoIntEnd hS B`. -/
theorem subset_le_topoIntEnd_of_realizes_nonempty (hS : T.IsTSpace S) {B : Set D}
    {t : TopologicalSpace S} (ht : t ∈ T.realizersIntEnd hS B) : t ≤ T.topoIntEnd hS B := by
  refine (T.le_topoIntEnd_iff hS).2 fun K' hK' ↦ ?_
  by_cases hne : K'.Nonempty
  · have hmem : K' ∈ {K' ∈ T.intEndOn hS B | K'.Nonempty} := ⟨hK', hne⟩
    rw [mem_realizersIntEnd_iff hS] at ht
    rw [← ht] at hmem
    exact hmem.2.1
  · rw [Set.not_nonempty_iff_eq_empty.1 hne]
    exact @isClosed_empty S t

/-- Every topology realizing the nonempty closed sets `T.intAutOn hS B` is finer than
`T.topoIntAut hS B`. -/
theorem subset_le_topoIntAut_of_realizes_nonempty (hS : T.IsTSpace S) {B : Set D}
    {t : TopologicalSpace S} (ht : t ∈ T.realizersIntAut hS B) : t ≤ T.topoIntAut hS B := by
  refine (T.le_topoIntAut_iff hS).2 fun K' hK' ↦ ?_
  by_cases hne : K'.Nonempty
  · have hmem : K' ∈ {K' ∈ T.intAutOn hS B | K'.Nonempty} := ⟨hK', hne⟩
    rw [mem_realizersIntAut_iff hS] at ht
    rw [← ht] at hmem
    exact hmem.2.1
  · rw [Set.not_nonempty_iff_eq_empty.1 hne]
    exact @isClosed_empty S t

private lemma isTopologicalBasis_of_closedSubbasis_iff {ℱ : Set (Set S)}
    (huniv : Set.univ ∈ ℱ) (hinter : ∀ 𝒞 : Set (Set S), 𝒞.Nonempty → 𝒞 ⊆ ℱ → ⋂₀ 𝒞 ∈ ℱ) :
    @TopologicalSpace.IsTopologicalBasis S (TopologicalSpace.ofClosedSubbasis ℱ)
      ({K'ᶜ | K' ∈ ℱ} ∪ {Set.univ}) ↔ ∀ K₁' ∈ ℱ, ∀ K₂' ∈ ℱ, K₁' ∪ K₂' ∈ ℱ := by
  let _ := TopologicalSpace.ofClosedSubbasis ℱ
  constructor
  · intro hb K₁' hK₁' K₂' hK₂'
    by_cases h1 : K₁'.Nonempty
    · by_cases hu : K₁' ∪ K₂' = Set.univ
      · rwa [hu]
      · let 𝒞 : Set (Set S) := {K' ∈ ℱ | K₁' ∪ K₂' ⊆ K'}
        have h𝒞ne : 𝒞.Nonempty := ⟨Set.univ, huniv, Set.subset_univ _⟩
        have hopen : IsOpen (K₁' ∪ K₂')ᶜ :=
          ((TopologicalSpace.isClosed_of_mem_ofClosedSubbasis hK₁').union
            (TopologicalSpace.isClosed_of_mem_ofClosedSubbasis hK₂')).isOpen_compl
        have hEq : K₁' ∪ K₂' = ⋂₀ 𝒞 := by
          refine Set.Subset.antisymm (Set.subset_sInter fun _ hK ↦ hK.2) fun x hx ↦ ?_
          by_contra hxnot
          obtain ⟨U, hU, hxU, hUsub⟩ := hb.exists_subset_of_mem_open hxnot hopen
          rcases hU with ⟨K', hK', rfl⟩ | rfl
          · exact hxU (Set.mem_sInter.1 hx K' ⟨hK', Set.compl_subset_compl.1 hUsub⟩)
          · obtain ⟨y, hy⟩ := h1
            exact hUsub (Set.mem_univ y) (Or.inl hy)
        rw [hEq]
        exact hinter 𝒞 h𝒞ne fun _ hK ↦ hK.1
    · rw [Set.not_nonempty_iff_eq_empty.1 h1, Set.empty_union]; exact hK₂'
  · intro hun
    have hsub : TopologicalSpace.ofClosedSubbasis ℱ =
        TopologicalSpace.generateFrom {K'ᶜ | K' ∈ ℱ} :=
      TopologicalSpace.ofClosedSubbasis_def ℱ
    have hbasis := TopologicalSpace.isTopologicalBasis_of_subbasis_of_inter hsub
      (by rintro _ ⟨K₁', hK₁', rfl⟩ _ ⟨K₂', hK₂', rfl⟩
          exact ⟨K₁' ∪ K₂', hun K₁' hK₁' K₂' hK₂', Set.compl_union K₁' K₂'⟩)
    simpa only [Set.union_singleton] using hbasis

private lemma union_on_iff_union {D : Type*} {S : Set D} {ℱ : Set (Set D)} {ℱOn : Set (Set S)}
    (hmem_on : ∀ K' : Set S, K' ∈ ℱOn ↔ Subtype.val '' K' ∈ ℱ)
    (hsub : ∀ K ∈ ℱ, K ⊆ S) :
    (∀ K₁' ∈ ℱOn, ∀ K₂' ∈ ℱOn, K₁' ∪ K₂' ∈ ℱOn) ↔
      ∀ K₁ ∈ ℱ, ∀ K₂ ∈ ℱ, K₁ ∪ K₂ ∈ ℱ := by
  refine ⟨fun h K₁ hK₁ K₂ hK₂ ↦ ?_, fun h K₁' hK₁' K₂' hK₂' ↦ ?_⟩
  · have hK₁S := hsub K₁ hK₁
    have hK₂S := hsub K₂ hK₂
    have h' := h (Subtype.val ⁻¹' K₁)
      ((hmem_on _).2 (by rw [val_image_preimage_eq hK₁S]; exact hK₁))
      (Subtype.val ⁻¹' K₂)
      ((hmem_on _).2 (by rw [val_image_preimage_eq hK₂S]; exact hK₂))
    rwa [hmem_on, Set.image_union, val_image_preimage_eq hK₁S,
      val_image_preimage_eq hK₂S] at h'
  · rw [hmem_on, Set.image_union]
    exact h _ ((hmem_on _).1 hK₁') _ ((hmem_on _).1 hK₂')

/-- For `B ⊆ S`, `{K'ᶜ | K' ∈ T.intEndOn hS B} ∪ {Set.univ}` is a topological basis for
`T.topoIntEnd hS B` iff `T.intEnd hS B` is closed under binary union. -/
theorem isTopologicalBasis_topoIntEnd_iff (hS : T.IsTSpace S) {B : Set D} (hB : B ⊆ S) :
    @TopologicalSpace.IsTopologicalBasis S (T.topoIntEnd hS B)
      ({K'ᶜ | K' ∈ T.intEndOn hS B} ∪ {Set.univ}) ↔
      ∀ K₁ ∈ T.intEnd hS B, ∀ K₂ ∈ T.intEnd hS B, K₁ ∪ K₂ ∈ T.intEnd hS B := by
  rw [topoIntEnd_def]
  have huniv : (Set.univ : Set S) ∈ T.intEndOn hS B := by
    rw [mem_intEndOn_iff, Subtype.coe_image_univ]; exact self_mem_intEnd hS hB
  exact (isTopologicalBasis_of_closedSubbasis_iff huniv
    (fun 𝒞 hne h𝒞 ↦ sInter_mem_intEndOn hS hne h𝒞)).trans
    (union_on_iff_union (fun _ ↦ mem_intEndOn_iff hS) fun _ hK ↦ ((mem_intEnd_iff hS).1 hK).2.1)

/-- For `B ⊆ S`, `{K'ᶜ | K' ∈ T.intAutOn hS B} ∪ {Set.univ}` is a topological basis for
`T.topoIntAut hS B` iff `T.intAut hS B` is closed under binary union. -/
theorem isTopologicalBasis_topoIntAut_iff (hS : T.IsTSpace S) {B : Set D} (hB : B ⊆ S) :
    @TopologicalSpace.IsTopologicalBasis S (T.topoIntAut hS B)
      ({K'ᶜ | K' ∈ T.intAutOn hS B} ∪ {Set.univ}) ↔
      ∀ K₁ ∈ T.intAut hS B, ∀ K₂ ∈ T.intAut hS B, K₁ ∪ K₂ ∈ T.intAut hS B := by
  rw [topoIntAut_def]
  have huniv : (Set.univ : Set S) ∈ T.intAutOn hS B := by
    rw [mem_intAutOn_iff, Subtype.coe_image_univ]; exact self_mem_intAut hS hB
  exact (isTopologicalBasis_of_closedSubbasis_iff huniv
    (fun 𝒞 hne h𝒞 ↦ sInter_mem_intAutOn hS hne h𝒞)).trans
    (union_on_iff_union (fun _ ↦ mem_intAutOn_iff hS) fun _ hK ↦ ((mem_intAut_iff hS).1 hK).2.1)

private lemma union_mem_of_realizes_nonempty {T : OperatorSemigroup D} {S B : Set D}
    {ℱ : Set (Set D)} {ℱOn : Set (Set S)}
    (hmem_on : ∀ K' : Set S, K' ∈ ℱOn ↔ Subtype.val '' K' ∈ ℱ)
    (hsub : ∀ K ∈ ℱ, K ⊆ S) {t : TopologicalSpace S}
    (ht : {K' ∈ T.quasiTSpacesOn S B | IsClosed[t] K' ∧ K'.Nonempty} = {K' ∈ ℱOn | K'.Nonempty}) :
    ∀ K₁ ∈ ℱ, ∀ K₂ ∈ ℱ, K₁ ∪ K₂ ∈ ℱ := by
  intro K₁ hK₁ K₂ hK₂
  let _ := t
  by_cases h1 : K₁.Nonempty
  · by_cases h2 : K₂.Nonempty
    · have hK₁S := hsub K₁ hK₁
      have hK₂S := hsub K₂ hK₂
      let K₁' : Set S := Subtype.val ⁻¹' K₁
      let K₂' : Set S := Subtype.val ⁻¹' K₂
      have hK₁' : K₁' ∈ {K' ∈ ℱOn | K'.Nonempty} := by
        obtain ⟨x, hx⟩ := h1
        exact ⟨(hmem_on _).2 (by rw [val_image_preimage_eq hK₁S]; exact hK₁), ⟨⟨x, hK₁S hx⟩, hx⟩⟩
      have hK₂' : K₂' ∈ {K' ∈ ℱOn | K'.Nonempty} := by
        obtain ⟨x, hx⟩ := h2
        exact ⟨(hmem_on _).2 (by rw [val_image_preimage_eq hK₂S]; exact hK₂), ⟨⟨x, hK₂S hx⟩, hx⟩⟩
      rw [← ht] at hK₁' hK₂'
      have hq₁ := mem_quasiTSpacesOn_iff.1 hK₁'.1
      have hq₂ := mem_quasiTSpacesOn_iff.1 hK₂'.1
      have hun : K₁' ∪ K₂' ∈ {K' ∈ T.quasiTSpacesOn S B | IsClosed[t] K' ∧ K'.Nonempty} :=
        ⟨mem_quasiTSpacesOn_iff.2
            ⟨Set.image_union Subtype.val K₁' K₂' ▸ T.isQuasiTSpace_union hq₁.1 hq₂.1,
              hq₁.2.trans Set.subset_union_left⟩,
          hK₁'.2.1.union hK₂'.2.1, hK₁'.2.2.mono Set.subset_union_left⟩
      rw [ht] at hun
      have hEq := hun.1
      rwa [hmem_on, Set.image_union, val_image_preimage_eq hK₁S,
        val_image_preimage_eq hK₂S] at hEq
    · rw [Set.not_nonempty_iff_eq_empty.1 h2, Set.union_empty]; exact hK₁
  · rw [Set.not_nonempty_iff_eq_empty.1 h1, Set.empty_union]; exact hK₂

private lemma realizes_ofClosedSubbasis_of_union {T : OperatorSemigroup D} {S B : Set D}
    {ℱOn : Set (Set S)} (huniv : (Set.univ : Set S) ∈ ℱOn)
    (hsInter : ∀ 𝒞 : Set (Set S), 𝒞.Nonempty → 𝒞 ⊆ ℱOn → ⋂₀ 𝒞 ∈ ℱOn)
    (hquasi : ℱOn ⊆ T.quasiTSpacesOn S B)
    (hunOn : ∀ s₁ ∈ ℱOn, ∀ s₂ ∈ ℱOn, s₁ ∪ s₂ ∈ ℱOn) :
    {K' ∈ T.quasiTSpacesOn S B |
      IsClosed[TopologicalSpace.ofClosedSubbasis ℱOn] K' ∧ K'.Nonempty} =
      {K' ∈ ℱOn | K'.Nonempty} := by
  refine Set.Subset.antisymm ?_ fun K' ⟨hK', hne⟩ ↦
    ⟨hquasi hK', TopologicalSpace.isClosed_of_mem_ofClosedSubbasis hK', hne⟩
  rintro K' ⟨_, hclosed, hne⟩
  rcases (TopologicalSpace.isClosed_ofClosedSubbasis_nonempty_iff hne
    ⟨Set.univ, huniv, Set.subset_univ K'⟩).1 hclosed with ⟨𝒞, h𝒞ne, h𝒞, rfl⟩
  refine ⟨?_, hne⟩
  have hMem : ∀ F ∈ 𝒞, (⋃ s ∈ F, s) ∈ ℱOn := fun F hF ↦
    biUnion_finset_mem_of_union hunOn (h𝒞 F hF).1 (h𝒞 F hF).2
  rw [← Set.sInter_image]
  exact hsInter _ (h𝒞ne.image _) (Set.forall_mem_image.2 hMem)

/-- Empty-base-compatible topological realizability for `T.topoIntEnd hS B` (without
requiring `B.Nonempty`). -/
theorem topoIntEnd_nonempty_realizable_tfae (hS : T.IsTSpace S) {B : Set D} (hB : B ⊆ S) :
    List.TFAE [
      (T.realizersIntEnd hS B).Nonempty,
      ∀ K₁ ∈ T.intEnd hS B, ∀ K₂ ∈ T.intEnd hS B, K₁ ∪ K₂ ∈ T.intEnd hS B,
      ∀ K₁ ∈ T.intEndSubTSpace hS B, ∀ K₂ ∈ T.intEndSubTSpace hS B,
        K₁ ⊔ K₂ ∈ T.intEndSubTSpace hS B,
      T.topoIntEnd hS B ∈ T.realizersIntEnd hS B
    ] := by
  tfae_have 1 → 2 := by
    rintro ⟨t, ht⟩
    rw [mem_realizersIntEnd_iff hS] at ht
    exact union_mem_of_realizes_nonempty (fun _ ↦ mem_intEndOn_iff hS)
      (fun _ hK ↦ ((mem_intEnd_iff hS).1 hK).2.1) ht
  tfae_have 2 ↔ 3 := by
    refine ⟨fun h K₁ hK₁ K₂ hK₂ ↦ ?_, fun h K₁ hK₁ K₂ hK₂ ↦ ?_⟩
    · rw [mem_intEndSubTSpace_iff, SubTSpace.coe_sup]; exact h _ hK₁ _ hK₂
    · rcases (mem_intEnd_iff_exists hS).1 hK₁ with ⟨_, hM₁, _, rfl⟩
      rcases (mem_intEnd_iff_exists hS).1 hK₂ with ⟨_, hM₂, _, rfl⟩
      have hres := h ⟨_, fixedBy_isQuasiTSpace hS hM₁, fixedBy_subset S _⟩ hK₁
        ⟨_, fixedBy_isQuasiTSpace hS hM₂, fixedBy_subset S _⟩ hK₂
      simpa [mem_intEndSubTSpace_iff, SubTSpace.coe_sup] using hres
  tfae_have 2 → 4 := by
    intro hun
    rw [mem_realizersIntEnd_iff hS, topoIntEnd_def]
    have huniv : (Set.univ : Set S) ∈ T.intEndOn hS B := by
      rw [mem_intEndOn_iff, Subtype.coe_image_univ]; exact self_mem_intEnd hS hB
    have hunOn : ∀ s₁ ∈ T.intEndOn hS B, ∀ s₂ ∈ T.intEndOn hS B, s₁ ∪ s₂ ∈ T.intEndOn hS B :=
      (union_on_iff_union (fun _ ↦ mem_intEndOn_iff hS)
        fun _ hK ↦ ((mem_intEnd_iff hS).1 hK).2.1).2 hun
    exact realizes_ofClosedSubbasis_of_union huniv (fun _ hne h𝒞 ↦ sInter_mem_intEndOn hS hne h𝒞)
      (fun _ hK ↦ intEndOn_subset_quasi hS hK) hunOn
  tfae_have 4 → 1 := fun h ↦ ⟨T.topoIntEnd hS B, h⟩
  tfae_finish

/-- Empty-base-compatible topological realizability for `T.topoIntAut hS B` (without
requiring `B.Nonempty`). -/
theorem topoIntAut_nonempty_realizable_tfae (hS : T.IsTSpace S) {B : Set D} (hB : B ⊆ S) :
    List.TFAE [
      (T.realizersIntAut hS B).Nonempty,
      ∀ K₁ ∈ T.intAut hS B, ∀ K₂ ∈ T.intAut hS B, K₁ ∪ K₂ ∈ T.intAut hS B,
      ∀ K₁ ∈ T.intAutSubTSpace hS B, ∀ K₂ ∈ T.intAutSubTSpace hS B,
        K₁ ⊔ K₂ ∈ T.intAutSubTSpace hS B,
      T.topoIntAut hS B ∈ T.realizersIntAut hS B
    ] := by
  tfae_have 1 → 2 := by
    rintro ⟨t, ht⟩
    rw [mem_realizersIntAut_iff hS] at ht
    exact union_mem_of_realizes_nonempty (fun _ ↦ mem_intAutOn_iff hS)
      (fun _ hK ↦ ((mem_intAut_iff hS).1 hK).2.1) ht
  tfae_have 2 ↔ 3 := by
    refine ⟨fun h K₁ hK₁ K₂ hK₂ ↦ ?_, fun h K₁ hK₁ K₂ hK₂ ↦ ?_⟩
    · rw [mem_intAutSubTSpace_iff, SubTSpace.coe_sup]; exact h _ hK₁ _ hK₂
    · rcases (mem_intAut_iff_exists hS).1 hK₁ with ⟨_, hG₁, _, rfl⟩
      rcases (mem_intAut_iff_exists hS).1 hK₂ with ⟨_, hG₂, _, rfl⟩
      have hres := h ⟨_, fixedByAut_isQuasiTSpace hS hG₁, fixedByAut_subset S _⟩ hK₁
        ⟨_, fixedByAut_isQuasiTSpace hS hG₂, fixedByAut_subset S _⟩ hK₂
      simpa [mem_intAutSubTSpace_iff, SubTSpace.coe_sup] using hres
  tfae_have 2 → 4 := by
    intro hun
    rw [mem_realizersIntAut_iff hS, topoIntAut_def]
    have huniv : (Set.univ : Set S) ∈ T.intAutOn hS B := by
      rw [mem_intAutOn_iff, Subtype.coe_image_univ]; exact self_mem_intAut hS hB
    have hunOn : ∀ s₁ ∈ T.intAutOn hS B, ∀ s₂ ∈ T.intAutOn hS B, s₁ ∪ s₂ ∈ T.intAutOn hS B :=
      (union_on_iff_union (fun _ ↦ mem_intAutOn_iff hS)
        fun _ hK ↦ ((mem_intAut_iff hS).1 hK).2.1).2 hun
    exact realizes_ofClosedSubbasis_of_union huniv (fun _ hne h𝒞 ↦ sInter_mem_intAutOn hS hne h𝒞)
      (fun _ hK ↦ intAutOn_subset_quasi hS hK) hunOn
  tfae_have 4 → 1 := fun h ↦ ⟨T.topoIntAut hS B, h⟩
  tfae_finish

end
end EmptyBaseRealizability

/-! ### 2. Complete-Join Sufficiency for Stabilizer Topologies -/

section StabilizerJoinSufficiency
variable {D : Type*} {T : OperatorSemigroup D} {S : Set D}

private lemma sInter_biUnion_mem_of_sSup_closed
    {α H L : Type*} [CompleteLattice L] [SetLike L α]
    {ι : H → α} {𝒢 : Set L} {𝒢Set : Set (Set H)}
    {𝒞 : Set (Finset (Set H))} (h𝒞ne : 𝒞.Nonempty)
    (h𝒞 : ∀ F ∈ 𝒞, F.Nonempty ∧ ∀ s ∈ F, s ∈ 𝒢Set)
    (hsSup : ∀ 𝒞' : Set L, 𝒞'.Nonempty → 𝒞' ⊆ 𝒢 → sSup 𝒞' ∈ 𝒢)
    (hiInf : Nonempty 𝒞 → ∀ (f : 𝒞 → L), (∀ i, f i ∈ 𝒢) → (⨅ i, f i) ∈ 𝒢)
    (hmem_iInf : ∀ (f : 𝒞 → L) (x : α), x ∈ (⨅ i, f i) ↔ ∀ i, x ∈ f i)
    (hle_iff : ∀ A B : L, A ≤ B ↔ ∀ x ∈ A, x ∈ B)
    (h𝒢Set_iff : ∀ s : Set H, s ∈ 𝒢Set ↔ ∃ N ∈ 𝒢, ι ⁻¹' (N : Set α) = s)
    (h𝒢_sub : ∀ N ∈ 𝒢, ∀ σ ∈ N, ∃ τ : H, ι τ = σ)
    (Mtilde : L) (hMtilde_mem : ∀ τ : H, ι τ ∈ Mtilde ↔ τ ∈ ⋂ F ∈ 𝒞, ⋃ s ∈ F, s)
    (hMtilde_sub : ∀ σ ∈ Mtilde, ∃ τ : H, ι τ = σ) :
    (⋂ F ∈ 𝒞, ⋃ s ∈ F, s) ∈ 𝒢Set := by
  classical
  have hFne : ∀ F : 𝒞, F.1.Nonempty := fun F ↦ (h𝒞 F.1 F.2).1
  have hNmem : ∀ s : Set H, s ∈ 𝒢Set → ∃ N ∈ 𝒢, ι ⁻¹' (N : Set α) = s := fun s hs ↦
    (h𝒢Set_iff s).1 hs
  let Nof : (F : 𝒞) → F.1 → L := fun F s ↦
    if hs : s.1 ∈ 𝒢Set then (hNmem s.1 hs).choose else ⊥
  have hNof_mem : ∀ (F : 𝒞) (s : F.1), Nof F s ∈ 𝒢 := fun F s ↦ by
    have hs : s.1 ∈ 𝒢Set := (h𝒞 F.1 F.2).2 s.1 s.2
    simp only [Nof, hs, ↓reduceDIte]; exact (hNmem s.1 hs).choose_spec.1
  have hNof_pre : ∀ (F : 𝒞) (s : F.1), ι ⁻¹' (Nof F s : Set α) = s.1 := fun F s ↦ by
    have hs : s.1 ∈ 𝒢Set := (h𝒞 F.1 F.2).2 s.1 s.2
    simp only [Nof, hs, ↓reduceDIte]; exact (hNmem s.1 hs).choose_spec.2
  let Choice := (F : 𝒞) → F.1
  let Nf : Choice → L := fun f ↦ ⨅ F : 𝒞, Nof F (f F)
  let 𝒞' : Set L := Set.range Nf
  have h𝒞'ne : 𝒞'.Nonempty := by
    have : Nonempty Choice := ⟨fun F ↦ ⟨(hFne F).choose, (hFne F).choose_spec⟩⟩
    exact Set.range_nonempty Nf
  have h𝒞'sub : 𝒞' ⊆ 𝒢 := by
    rintro _ ⟨f, rfl⟩
    exact hiInf ⟨⟨h𝒞ne.choose, h𝒞ne.choose_spec⟩⟩ (fun F ↦ Nof F (f F))
      fun F ↦ hNof_mem F (f F)
  -- Step: show `Mtilde = sSup 𝒞'` using choice functions across `𝒞`.
  have hMtilde_eq : Mtilde = sSup 𝒞' := by
    refine le_antisymm ?_ (sSup_le ?_)
    · rw [hle_iff]
      intro σ hσ
      obtain ⟨τ, rfl⟩ := hMtilde_sub σ hσ
      have hτint : τ ∈ ⋂ F ∈ 𝒞, ⋃ s ∈ F, s := (hMtilde_mem τ).1 hσ
      have hpick : ∀ F : 𝒞, ∃ s : F.1, τ ∈ s.1 := fun F ↦ by
        have hF := Set.mem_iInter₂.1 hτint F.1 F.2
        rw [Set.mem_iUnion₂] at hF
        rcases hF with ⟨s, hsF, hτs⟩
        exact ⟨⟨s, hsF⟩, hτs⟩
      let f : Choice := fun F ↦ (hpick F).choose
      have hle : Nf f ≤ sSup 𝒞' := le_sSup ⟨f, rfl⟩
      refine (hle_iff _ _).1 hle _ ?_
      rw [hmem_iInf]
      intro F
      have hτs : τ ∈ (f F).1 := (hpick F).choose_spec
      rwa [← hNof_pre F (f F)] at hτs
    · rintro _ ⟨f, rfl⟩
      rw [hle_iff]
      intro σ hσ
      obtain ⟨τ, rfl⟩ := h𝒢_sub _ (h𝒞'sub ⟨f, rfl⟩) σ hσ
      refine (hMtilde_mem τ).2 (Set.mem_iInter₂.2 fun F hF ↦
        Set.mem_iUnion₂.2 ⟨(f ⟨F, hF⟩).1, (f ⟨F, hF⟩).2, ?_⟩)
      rw [← hNof_pre ⟨F, hF⟩ (f ⟨F, hF⟩)]
      exact (hmem_iInf (fun G ↦ Nof G (f G)) (ι τ)).1 hσ ⟨F, hF⟩
  refine (h𝒢Set_iff _).2 ⟨Mtilde, hMtilde_eq ▸ hsSup 𝒞' h𝒞'ne h𝒞'sub, ?_⟩
  ext τ
  exact hMtilde_mem τ

/-- If `T.gSMn hS B` is closed under nonempty complete joins `sSup` in
`Submonoid (Function.End S)`, then `T.topoGSMn hS B` realizes `T.gSMnSet hS B` among
`T.submonoidsFixing hS B`. -/
theorem topoGSMn_realizable_of_sSup_closed (hS : T.IsTSpace S) {B : Set D} (hB : B ⊆ S)
    (hsSup : ∀ 𝒞 : Set (Submonoid (Function.End S)),
      𝒞.Nonempty → 𝒞 ⊆ T.gSMn hS B → sSup 𝒞 ∈ T.gSMn hS B) :
    T.topoGSMn hS B ∈ {t | {H ∈ T.submonoidsFixing hS B | IsClosed[t] H} = T.gSMnSet hS B} ∧
      {t | {H ∈ T.submonoidsFixing hS B | IsClosed[t] H} = T.gSMnSet hS B}.Nonempty := by
  have hmem : T.topoGSMn hS B ∈
      {t | {H ∈ T.submonoidsFixing hS B | IsClosed[t] H} = T.gSMnSet hS B} := by
    refine ((T.topoGSMn_realizable_tfae hS hB).out 2 3).1 fun 𝒞 h𝒞ne h𝒞 hM ↦ ?_
    rcases (mem_submonoidsFixing_iff hS).1 hM with ⟨M, _, hMeq⟩
    let Mtilde : Submonoid (Function.End S) := M.map (T.endSubmonoid hS).subtype
    refine sInter_biUnion_mem_of_sSup_closed (ι := (T.endSubmonoid hS).subtype)
      h𝒞ne h𝒞 hsSup (fun _ _ h ↦ iInf_mem_gSMn hS h) (fun _ _ ↦ Submonoid.mem_iInf)
      (fun _ _ ↦ IsConcreteLE.le_iff) (fun _ ↦ mem_gSMnSet_iff hS)
      (fun _ hN _ hσ ↦ ⟨⟨_, ((mem_gSMn_iff hS).1 hN).1 hσ⟩, rfl⟩) Mtilde ?_
      (fun _ h ↦ by rcases Submonoid.mem_map.1 h with ⟨τ, _, rfl⟩; exact ⟨τ, rfl⟩)
    intro τ
    change τ.1 ∈ Mtilde ↔ τ ∈ ⋂ F ∈ 𝒞, ⋃ s ∈ F, s
    rw [← hMeq]
    exact ⟨fun ⟨τ', hτ', hEq⟩ ↦ Subtype.ext hEq ▸ hτ', fun hτ ↦ ⟨τ, hτ, rfl⟩⟩
  exact ⟨hmem, ⟨T.topoGSMn hS B, hmem⟩⟩

/-- If `T.gSGr hS B` is closed under nonempty complete joins `sSup` in `Subgroup (Equiv.Perm S)`,
then `T.topoGSGr hS B` realizes `T.gSGrSet hS B` among `T.subgroupsFixing hS B`. -/
theorem topoGSGr_realizable_of_sSup_closed (hS : T.IsTSpace S) {B : Set D} (hB : B ⊆ S)
    (hsSup : ∀ 𝒞 : Set (Subgroup (Equiv.Perm S)),
      𝒞.Nonempty → 𝒞 ⊆ T.gSGr hS B → sSup 𝒞 ∈ T.gSGr hS B) :
    T.topoGSGr hS B ∈ {t | {H ∈ T.subgroupsFixing hS B | IsClosed[t] H} = T.gSGrSet hS B} ∧
      {t | {H ∈ T.subgroupsFixing hS B | IsClosed[t] H} = T.gSGrSet hS B}.Nonempty := by
  have hmem : T.topoGSGr hS B ∈
      {t | {H ∈ T.subgroupsFixing hS B | IsClosed[t] H} = T.gSGrSet hS B} := by
    refine ((T.topoGSGr_realizable_tfae hS hB).out 2 3).1 fun 𝒞 h𝒞ne h𝒞 hG ↦ ?_
    rcases (mem_subgroupsFixing_iff hS).1 hG with ⟨G, _, hGeq⟩
    let Gtilde : Subgroup (Equiv.Perm S) := G.map (T.autSubgroup hS).subtype
    refine sInter_biUnion_mem_of_sSup_closed (ι := (T.autSubgroup hS).subtype)
      h𝒞ne h𝒞 hsSup (fun _ _ h ↦ iInf_mem_gSGr hS h) (fun _ _ ↦ Subgroup.mem_iInf)
      (fun _ _ ↦ IsConcreteLE.le_iff) (fun _ ↦ mem_gSGrSet_iff hS)
      (fun _ hN _ hσ ↦ ⟨⟨_, ((mem_gSGr_iff hS).1 hN).1 hσ⟩, rfl⟩) Gtilde ?_
      (fun _ h ↦ by rcases Subgroup.mem_map.1 h with ⟨τ, _, rfl⟩; exact ⟨τ, rfl⟩)
    intro τ
    change τ.1 ∈ Gtilde ↔ τ ∈ ⋂ F ∈ 𝒞, ⋃ s ∈ F, s
    rw [← hGeq]
    exact ⟨fun ⟨τ', hτ', hEq⟩ ↦ Subtype.ext hEq ▸ hτ', fun hτ ↦ ⟨τ, hτ, rfl⟩⟩
  exact ⟨hmem, ⟨T.topoGSGr hS B, hmem⟩⟩

end StabilizerJoinSufficiency

/-! ### 3. Codomain- and Distributivity-Free Arrow Refinements -/

section ArrowRefinements
variable {D D₁ D₂ : Type*}

private lemma arrowSet_of_constructible {T : OperatorSemigroup D} {U S₂ : Set D} {α : U → D}
    {σ : T.tSpan U → S₂} (hc : IsConstructibleBy T U σ α) : ArrowSet (T : Set (D → D)) U α := by
  rw [arrowSet_iff]
  intro f hf g hg u w hfw
  refine (isConstructibleBy_iff.1 hc u f hf).symm.trans ?_
  rw [(Subtype.ext hfw : (⟨f u.1, mem_tSpan_iff.mpr ⟨f, hf, u.1, u.2, rfl⟩⟩ : T.tSpan U) =
    ⟨g w.1, mem_tSpan_iff.mpr ⟨g, hg, w.1, w.2, rfl⟩⟩)]
  exact isConstructibleBy_iff.1 hc w g hg

/-- `ArrowSet T U α` for `α : U → V` holds iff there is a `T`-morphism `T.tSpan U → T.tSpan V`
constructible by `α`. -/
theorem arrowSet_iff_exists_morphism_cod {T : OperatorSemigroup D} {U V : Set D} {α : U → V} :
    ArrowSet (T : Set (D → D)) U (fun u ↦ (α u : D)) ↔
      ∃ σ : T.tSpan U → T.tSpan V,
        T.IsTMorphism (T.tSpan U) (T.tSpan V) σ ∧
          IsConstructibleBy T U σ (fun u ↦ (α u : D)) := by
  refine ⟨fun hα ↦ ?_, fun ⟨_, _, hc⟩ ↦ arrowSet_of_constructible hc⟩
  rcases arrowSet_iff_exists_morphism.1 hα with ⟨σ₀, _, hc₀⟩
  have hsub : Set.range (fun u : U ↦ (α u : D)) ⊆ V := by rintro _ ⟨u, rfl⟩; exact (α u).2
  let σ : T.tSpan U → T.tSpan V := fun a ↦ ⟨(σ₀ a : D), T.tSpan_mono hsub (σ₀ a).2⟩
  have hc : IsConstructibleBy T U σ (fun u ↦ (α u : D)) :=
    isConstructibleBy_iff.2 fun u f hf ↦ isConstructibleBy_iff.1 hc₀ u f hf
  exact ⟨σ, hc.isTMorphism (T.isTSpace_tSpan V), hc⟩

section ThetaRefinements
variable {T₁ : OperatorSemigroup D₁} {T₂ : OperatorSemigroup D₂}
  {θ : Set ((D₁ → D₁) × (D₂ → D₂))}

private lemma thetaArrowSet_of_constructible
    (hθ_fst : Prod.fst '' θ = (T₁ : Set (D₁ → D₁))) {U : Set D₁} {S₂ : Set D₂}
    {α : U → D₂} {φ : T₁.tSpan U → S₂} (hc : IsThetaConstructibleBy T₁ θ U φ α) :
    ThetaArrowSet θ U α := by
  rw [thetaArrowSet_iff]
  intro f hf g hg u w hfw
  have hfT : f ∈ T₁ := by rw [← SetLike.mem_coe, ← hθ_fst]; exact hf
  have hgT : g ∈ T₁ := by rw [← SetLike.mem_coe, ← hθ_fst]; exact hg
  refine ⟨_, isThetaConstructibleBy_iff.1 hc u f hfT, ?_⟩
  rw [(Subtype.ext hfw : (⟨f u.1, mem_tSpan_iff.mpr ⟨f, hfT, u.1, u.2, rfl⟩⟩ : T₁.tSpan U) =
    ⟨g w.1, mem_tSpan_iff.mpr ⟨g, hgT, w.1, w.2, rfl⟩⟩)]
  exact isThetaConstructibleBy_iff.1 hc w g hgT

/-- Without distributivity, `ThetaArrowSet θ U α` for `α : U → V` holds iff there is a
`θ`-constructible map `T₁.tSpan U → T₂.tSpan V`. -/
theorem thetaArrowSet_iff_exists_constructible_cod
    (hθ : θ ⊆ (T₁ : Set _) ×ˢ (T₂ : Set _))
    (hθ_fst : Prod.fst '' θ = (T₁ : Set (D₁ → D₁))) {U : Set D₁} {V : Set D₂} {α : U → V} :
    ThetaArrowSet θ U (fun u ↦ (α u : D₂)) ↔
      ∃ φ : T₁.tSpan U → T₂.tSpan V,
        IsThetaConstructibleBy T₁ θ U φ (fun u ↦ (α u : D₂)) := by
  refine ⟨fun hα ↦ ?_, fun ⟨_, hc⟩ ↦ thetaArrowSet_of_constructible hθ_fst hc⟩
  rcases (thetaArrowSet_iff_exists_constructible hθ hθ_fst).1 hα with ⟨φ₀, hc₀⟩
  have hsub : Set.range (fun u : U ↦ (α u : D₂)) ⊆ V := by rintro _ ⟨u, rfl⟩; exact (α u).2
  exact ⟨fun a ↦ ⟨(φ₀ a : D₂), T₂.tSpan_mono hsub (φ₀ a).2⟩,
    isThetaConstructibleBy_iff.2 fun u f hf ↦ isThetaConstructibleBy_iff.1 hc₀ u f hf⟩

/-- Under distributivity on `Set.range α`, `ThetaArrowSet θ U α` for `α : U → V` holds iff there
is a `θ`-constructible `θ`-morphism `T₁.tSpan U → T₂.tSpan V`. -/
theorem thetaArrowSet_iff_exists_morphism_cod
    (hθ : θ ⊆ (T₁ : Set _) ×ˢ (T₂ : Set _))
    (hθ_fst : Prod.fst '' θ = (T₁ : Set (D₁ → D₁))) {U : Set D₁} {V : Set D₂} {α : U → V}
    (hdist : IsThetaDistributive θ (Set.range (fun u ↦ (α u : D₂)))) :
    ThetaArrowSet θ U (fun u ↦ (α u : D₂)) ↔
      ∃ φ : T₁.tSpan U → T₂.tSpan V,
        IsThetaMorphism T₁ T₂ θ (T₁.tSpan U) (T₂.tSpan V) φ ∧
          IsThetaConstructibleBy T₁ θ U φ (fun u ↦ (α u : D₂)) := by
  refine ⟨fun hα ↦ ?_, fun ⟨_, _, hc⟩ ↦ thetaArrowSet_of_constructible hθ_fst hc⟩
  rcases (thetaArrowSet_iff_exists_constructible_cod hθ hθ_fst).1 hα with ⟨φ, hc⟩
  exact ⟨φ, hc.isThetaMorphism hθ hθ_fst (T₂.isTSpace_tSpan V) hdist, hc⟩

private lemma thetaConstructible_left_inv_cod (hθ : θ ⊆ (T₁ : Set _) ×ˢ (T₂ : Set _))
    {U : Set D₁} {V : Set D₂} {α : U → V} {β : V → U} (hβα : ∀ u, β (α u) = u)
    {φ : T₁.tSpan U → T₂.tSpan V} {ψ : T₂.tSpan V → T₁.tSpan U}
    (hφ : IsThetaConstructibleBy T₁ θ U φ (fun u ↦ (α u : D₂)))
    (hψ : IsThetaConstructibleBy T₂ (relInv θ) V ψ (fun v ↦ (β v : D₁)))
    (a : T₁.tSpan U) : (ψ (φ a) : D₁) = a.1 := by
  rcases mem_tSpan_iff.mp a.2 with ⟨f, hf, u, hu, hfa⟩
  have hmem : (φ a : D₂) ∈ thetaEval θ f (α ⟨u, hu⟩ : D₂) := by
    rw [(Subtype.ext hfa.symm : a = ⟨f u, mem_tSpan_iff.mpr ⟨f, hf, u, hu, rfl⟩⟩)]
    exact isThetaConstructibleBy_iff.1 hφ ⟨u, hu⟩ f hf
  rcases (mem_thetaEval_iff.mp hmem).1 with ⟨g, hfg⟩
  have hφa : φ a =
      ⟨g (α ⟨u, hu⟩ : D₂), mem_tSpan_iff.mpr ⟨g, (hθ hfg).2, _, (α ⟨u, hu⟩).2, rfl⟩⟩ :=
    Subtype.ext (eq_of_mem_thetaEval hmem hfg).symm
  rw [hφa]
  have hEq := eq_of_mem_thetaEval
    (isThetaConstructibleBy_iff.1 hψ (α ⟨u, hu⟩) g (hθ hfg).2) (mem_relInv_iff.mpr hfg)
  rw [hβα ⟨u, hu⟩] at hEq
  exact hEq.symm.trans hfa

/-- Without distributivity, `ThetaBiArrowSet θ U V α` holds iff there is an equivalence
`e : T₁.tSpan U ≃ T₂.tSpan V` such that `e` is `θ`-constructible by `α` and `e.symm` is
`relInv θ`-constructible by `α.symm`. -/
theorem thetaBiArrowSet_iff_exists_equiv
    (hθ : θ ⊆ (T₁ : Set _) ×ˢ (T₂ : Set _))
    (hθ_fst : Prod.fst '' θ = (T₁ : Set (D₁ → D₁)))
    (hθ_snd : Prod.snd '' θ = (T₂ : Set (D₂ → D₂)))
    {U : Set D₁} {V : Set D₂} {α : U ≃ V} :
    ThetaBiArrowSet θ U V α ↔
      ∃ e : T₁.tSpan U ≃ T₂.tSpan V,
        IsThetaConstructibleBy T₁ θ U e (fun u ↦ (α u : D₂)) ∧
          IsThetaConstructibleBy T₂ (relInv θ) V e.symm (fun v ↦ (α.symm v : D₁)) := by
  have hθ_rel : Prod.fst '' relInv θ = (T₂ : Set (D₂ → D₂)) := (fst_image_relInv θ).trans hθ_snd
  rw [thetaBiArrowSet_iff]
  constructor
  · rintro ⟨hUV, hVU⟩
    rcases (thetaArrowSet_iff_exists_constructible_cod hθ hθ_fst).1 hUV with ⟨φ, hφ⟩
    rcases (thetaArrowSet_iff_exists_constructible_cod (relInv_subset_prod hθ) hθ_rel).1 hVU with
      ⟨ψ, hψ⟩
    exact ⟨Equiv.mk φ ψ
        (fun a ↦ Subtype.ext (thetaConstructible_left_inv_cod hθ α.symm_apply_apply hφ hψ a))
        (fun b ↦ Subtype.ext (thetaConstructible_left_inv_cod (relInv_subset_prod hθ)
          α.apply_symm_apply hψ (by simpa [relInv_relInv] using hφ) b)),
      hφ, hψ⟩
  · rintro ⟨_, hc, hcs⟩
    exact ⟨thetaArrowSet_of_constructible hθ_fst hc, thetaArrowSet_of_constructible hθ_rel hcs⟩

end ThetaRefinements
end ArrowRefinements

/-! ### 4. Concrete Finite Witnesses -/

section Witnesses

/-- Empty-base realizability witness on `Fin 2`:
(1) for `T₁ = {_root_.id, fun _ ↦ 0}`, `∅ ∉ T₁.intEnd hS₁ ∅` (so naive non-empty-free
realizability fails), yet `T₁.topoIntEnd hS₁ ∅ ∈ T₁.realizersIntEnd hS₁ ∅`;
(2) for `T₂ = {_root_.id}`, `∅ ∈ T₂.intEnd hS₂ ∅` and `∅ ∈ T₂.intAut hS₂ ∅`, and both
`T₂.topoIntEnd hS₂ ∅ ∈ T₂.realizersIntEnd hS₂ ∅` and
`T₂.topoIntAut hS₂ ∅ ∈ T₂.realizersIntAut hS₂ ∅` hold. -/
theorem fin2_emptyBase_realizability_witness :
    ∃ (T₁ T₂ : OperatorSemigroup (Fin 2)) (S : Set (Fin 2))
      (hS₁ : T₁.IsTSpace S) (hS₂ : T₂.IsTSpace S),
      (∅ : Set (Fin 2)) ∉ T₁.intEnd hS₁ ∅ ∧
      (∅ : Set S) ∈ T₁.quasiTSpacesOn S ∅ ∧
      {t : TopologicalSpace S | {K' ∈ T₁.quasiTSpacesOn S ∅ | IsClosed[t] K'} =
        T₁.intEndOn hS₁ ∅} = ∅ ∧
      T₁.topoIntEnd hS₁ ∅ ∈ T₁.realizersIntEnd hS₁ ∅ ∧
      (∅ : Set (Fin 2)) ∈ T₂.intEnd hS₂ ∅ ∧
      (∅ : Set (Fin 2)) ∈ T₂.intAut hS₂ ∅ ∧
      T₂.topoIntEnd hS₂ ∅ ∈ T₂.realizersIntEnd hS₂ ∅ ∧
      T₂.topoIntAut hS₂ ∅ ∈ T₂.realizersIntAut hS₂ ∅ := by
  let z : Fin 2 → Fin 2 := fun _ ↦ 0
  let T₁ : OperatorSemigroup (Fin 2) :=
    ⟨{_root_.id, z}, by
      rintro f g (rfl | rfl) (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inr rfl⟩
  let T₂ : OperatorSemigroup (Fin 2) := ⟨{_root_.id}, by rintro _ _ rfl rfl; rfl⟩
  let S : Set (Fin 2) := Set.univ
  have hS₁ : T₁.IsTSpace S := isTSpace_iff.2 ⟨Set.univ, by
    ext x; simp only [S, mem_tSpan_iff, Set.mem_univ, iff_true]
    exact ⟨_root_.id, by simp [T₁], x, trivial, rfl⟩⟩
  have hS₂ : T₂.IsTSpace S := isTSpace_iff.2 ⟨Set.univ, by
    ext x; simp only [S, mem_tSpan_iff, Set.mem_univ, iff_true]
    exact ⟨_root_.id, by simp [T₂], x, trivial, rfl⟩⟩
  have hz_fix : ∀ K ∈ T₁.intEnd hS₁ ∅, (0 : Fin 2) ∈ K := by
    intro K hK
    rcases (mem_intEnd_iff_exists hS₁).1 hK with ⟨M, hM, _, rfl⟩
    rw [mem_fixedBy_iff]
    refine ⟨trivial, fun σ hσ ↦ Subtype.ext ?_⟩
    have hc := (mem_endSubmonoid_iff hS₁).1 (hM hσ) z (by simp [T₁]) ⟨0, trivial⟩
    simpa [z] using hc
  have hnot_empty : (∅ : Set (Fin 2)) ∉ T₁.intEnd hS₁ ∅ := fun h ↦ hz_fix ∅ h
  have hq_empty : (∅ : Set S) ∈ T₁.quasiTSpacesOn S ∅ :=
    mem_quasiTSpacesOn_iff.2 ⟨by simp, fun _ h ↦ False.elim h⟩
  have hno_naive : {t : TopologicalSpace S |
      {K' ∈ T₁.quasiTSpacesOn S ∅ | IsClosed[t] K'} = T₁.intEndOn hS₁ ∅} = ∅ := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro ht
    have hmem : (∅ : Set S) ∈ {K' ∈ T₁.quasiTSpacesOn S ∅ | IsClosed[t] K'} :=
      ⟨hq_empty, @isClosed_empty S t⟩
    rw [ht] at hmem
    exact hnot_empty (by simpa [mem_intEndOn_iff] using hmem)
  have hreal₁ : T₁.topoIntEnd hS₁ ∅ ∈ T₁.realizersIntEnd hS₁ ∅ := by
    refine ((T₁.topoIntEnd_nonempty_realizable_tfae hS₁ (Set.empty_subset S)).out 2 4).1 ?_
    intro K₁ hK₁ K₂ hK₂
    by_cases h1 : (1 : Fin 2) ∈ K₁ ∪ K₂
    · have huniv : K₁ ∪ K₂ = Set.univ := Set.eq_univ_iff_forall.2 fun x ↦ by
        fin_cases x
        · exact Or.inl (hz_fix K₁ hK₁)
        · exact h1
      rw [huniv]; exact self_mem_intEnd hS₁ (Set.empty_subset S)
    · have hsub : ∀ K ∈ T₁.intEnd hS₁ ∅, (1 : Fin 2) ∉ K → K = {0} := fun K hK hnot ↦ by
        ext x; fin_cases x
        · exact ⟨fun _ ↦ rfl, fun _ ↦ hz_fix K hK⟩
        · exact ⟨fun h ↦ (hnot h).elim, fun h ↦ absurd h (by decide)⟩
      have hK₁0 : K₁ = {0} := hsub K₁ hK₁ fun h ↦ h1 (Or.inl h)
      have hK₂0 : K₂ = {0} := hsub K₂ hK₂ fun h ↦ h1 (Or.inr h)
      simpa [hK₁0, hK₂0] using hK₁
  have hT₂end_empty : (∅ : Set (Fin 2)) ∈ T₂.intEnd hS₂ ∅ := by
    refine (mem_intEnd_iff_exists hS₂).2 ⟨T₂.endSubmonoid hS₂, le_rfl, Set.empty_subset _, ?_⟩
    ext x; refine ⟨fun hx ↦ ?_, fun h ↦ False.elim h⟩
    obtain ⟨_, hfix⟩ := mem_fixedBy_iff.1 hx
    let c0 : Function.End S := fun _ ↦ ⟨0, trivial⟩
    let c1 : Function.End S := fun _ ↦ ⟨1, trivial⟩
    have hc0 : c0 ∈ T₂.endSubmonoid hS₂ := by rw [mem_endSubmonoid_iff hS₂]; rintro _ rfl _; rfl
    have hc1 : c1 ∈ T₂.endSubmonoid hS₂ := by rw [mem_endSubmonoid_iff hS₂]; rintro _ rfl _; rfl
    have h0 : (0 : Fin 2) = x := congrArg Subtype.val (hfix c0 hc0)
    have h1 : (1 : Fin 2) = x := congrArg Subtype.val (hfix c1 hc1)
    exact absurd (h0.trans h1.symm) (by decide)
  have hT₂aut_empty : (∅ : Set (Fin 2)) ∈ T₂.intAut hS₂ ∅ := by
    refine (mem_intAut_iff_exists hS₂).2 ⟨T₂.autSubgroup hS₂, le_rfl, Set.empty_subset _, ?_⟩
    ext x; refine ⟨fun hx ↦ ?_, fun h ↦ False.elim h⟩
    obtain ⟨_, hfix⟩ := mem_fixedByAut_iff.1 hx
    let sw : Equiv.Perm S := Equiv.swap ⟨0, trivial⟩ ⟨1, trivial⟩
    have hsw : sw ∈ T₂.autSubgroup hS₂ := by rw [mem_autSubgroup_iff hS₂]; rintro _ rfl _; rfl
    have hEq := congrArg Subtype.val (hfix sw hsw)
    fin_cases x <;> simp [sw] at hEq
  have hT₂end_real : T₂.topoIntEnd hS₂ ∅ ∈ T₂.realizersIntEnd hS₂ ∅ := by
    refine ((T₂.topoIntEnd_nonempty_realizable_tfae hS₂ (Set.empty_subset S)).out 2 4).1 ?_
    intro K₁ _ K₂ _
    refine (mem_intEnd_iff hS₂).2 ⟨Set.empty_subset _, Set.subset_univ _, ?_⟩
    ext x; rw [mem_fixedBy_iff]
    refine ⟨fun ⟨_, hfix⟩ ↦ ?_, fun hx ↦ ⟨trivial, fun σ hσ ↦
      ((mem_galoisSubmonoid_iff hS₂).1 hσ).2 x trivial hx⟩⟩
    by_contra hxnot
    let c : Function.End S := fun y ↦ if y.1 = x then ⟨x + 1, trivial⟩ else y
    have hc : c ∈ T₂.galoisSubmonoid hS₂ (K₁ ∪ K₂) :=
      (mem_galoisSubmonoid_iff hS₂).2
        ⟨by rw [mem_endSubmonoid_iff hS₂]; rintro _ rfl _; rfl,
          fun y _ hy ↦ by
            have hne : y ≠ x := fun hEq ↦ hxnot (hEq ▸ hy)
            simp [c, hne]⟩
    have hfix' := congrArg Subtype.val (hfix c hc)
    simp only [c, ↓reduceIte] at hfix'
    fin_cases x <;> simp at hfix'
  have hT₂aut_real : T₂.topoIntAut hS₂ ∅ ∈ T₂.realizersIntAut hS₂ ∅ := by
    refine ((T₂.topoIntAut_nonempty_realizable_tfae hS₂ (Set.empty_subset S)).out 2 4).1 ?_
    have hsub : ∀ K ∈ T₂.intAut hS₂ ∅, K = ∅ ∨ K = Set.univ := fun K hK ↦ by
      rcases (mem_intAut_iff_exists hS₂).1 hK with ⟨G, _, _, rfl⟩
      let sw : Equiv.Perm S := Equiv.swap ⟨0, trivial⟩ ⟨1, trivial⟩
      by_cases hsw : sw ∈ G
      · left
        ext x
        refine ⟨fun hx ↦ ?_, fun h ↦ False.elim h⟩
        obtain ⟨_, hfix⟩ := mem_fixedByAut_iff.1 hx
        have hval := congrArg Subtype.val (hfix sw hsw)
        fin_cases x <;> simp [sw] at hval
      · right
        refine Set.eq_univ_iff_forall.2 fun x ↦ mem_fixedByAut_iff.2 ⟨trivial, fun e he ↦ ?_⟩
        by_contra hne
        have heq : e = sw := by
          ext y
          have h01 : (e ⟨0, trivial⟩).1 = 1 := by
            have h0 : (e ⟨0, trivial⟩).1 ≠ 0 := by
              intro h0
              have h1 : (e ⟨1, trivial⟩).1 = 1 := by
                have hinj := e.injective.ne (show (⟨1, trivial⟩ : S) ≠ ⟨0, trivial⟩ by decide)
                have hval : (e ⟨1, trivial⟩).1 ≠ (e ⟨0, trivial⟩).1 :=
                  fun h ↦ hinj (Subtype.ext h)
                rw [h0] at hval
                generalize (e ⟨1, trivial⟩).1 = z at hval ⊢
                fin_cases z <;> simp_all
              fin_cases x
              · exact hne (Subtype.ext h0)
              · exact hne (Subtype.ext h1)
            generalize (e ⟨0, trivial⟩).1 = z at h0 ⊢
            fin_cases z <;> simp_all
          have h10 : (e ⟨1, trivial⟩).1 = 0 := by
            have hinj := e.injective.ne (show (⟨1, trivial⟩ : S) ≠ ⟨0, trivial⟩ by decide)
            have hval : (e ⟨1, trivial⟩).1 ≠ (e ⟨0, trivial⟩).1 := fun h ↦ hinj (Subtype.ext h)
            rw [h01] at hval
            generalize (e ⟨1, trivial⟩).1 = z at hval ⊢
            fin_cases z <;> simp_all
          rcases y with ⟨y, _⟩
          fin_cases y <;> simp [sw, h01, h10]
        exact hsw (heq ▸ he)
    intro K₁ hK₁ K₂ hK₂
    rcases hsub K₁ hK₁ with rfl | rfl
    · rw [Set.empty_union]; exact hK₂
    · rw [Set.univ_union]; exact self_mem_intAut hS₂ (Set.empty_subset S)
  exact ⟨T₁, T₂, S, hS₁, hS₂, hnot_empty, hq_empty, hno_naive, hreal₁,
    hT₂end_empty, hT₂aut_empty, hT₂end_real, hT₂aut_real⟩

/-- Non-distributive `ThetaBiArrowSet` witness on `Fin 3`:
for `T₁ = T₂ = {_root_.id, fun _ ↦ 1}` on `Fin 3`, the swap relation
`θ = {(_root_.id, fun _ ↦ 1), (fun _ ↦ 1, _root_.id)}` on `U = V = {0}` satisfies
`ThetaBiArrowSet θ U V (Equiv.refl U)` and induces a mutually constructible equivalence
`e : T₁.tSpan U ≃ T₂.tSpan V`, while `IsThetaDistributive θ V` fails and `e` is not a
`θ`-morphism. -/
theorem fin3_thetaBiArrowSet_nonDistributive_witness :
    ∃ (T₁ T₂ : OperatorSemigroup (Fin 3))
      (θ : Set ((Fin 3 → Fin 3) × (Fin 3 → Fin 3)))
      (U V : Set (Fin 3)) (α : U ≃ V),
      θ ⊆ (T₁ : Set _) ×ˢ (T₂ : Set _) ∧
      Prod.fst '' θ = (T₁ : Set (Fin 3 → Fin 3)) ∧
      Prod.snd '' θ = (T₂ : Set (Fin 3 → Fin 3)) ∧
      ¬ IsThetaDistributive θ V ∧
      ThetaBiArrowSet θ U V α ∧
      ∃ e : T₁.tSpan U ≃ T₂.tSpan V,
        IsThetaConstructibleBy T₁ θ U e (fun u ↦ (α u : Fin 3)) ∧
        IsThetaConstructibleBy T₂ (relInv θ) V e.symm (fun v ↦ (α.symm v : Fin 3)) ∧
        ¬ IsThetaMorphism T₁ T₂ θ (T₁.tSpan U) (T₂.tSpan V) e := by
  let c1 : Fin 3 → Fin 3 := fun _ ↦ 1
  have hne : (_root_.id : Fin 3 → Fin 3) ≠ c1 := fun h ↦ by
    have h0 := congrFun h 0; simp [c1] at h0
  let T : OperatorSemigroup (Fin 3) :=
    ⟨{_root_.id, c1}, by
      rintro f g (rfl | rfl) (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inr rfl⟩
  let θ : Set ((Fin 3 → Fin 3) × (Fin 3 → Fin 3)) := {(_root_.id, c1), (c1, _root_.id)}
  let U : Set (Fin 3) := {0}
  let α : U ≃ U := Equiv.refl U
  have hθ : θ ⊆ (T : Set _) ×ˢ (T : Set _) := by
    rintro p (rfl | rfl) <;> simp [T]
  have hθ_fst : Prod.fst '' θ = (T : Set (Fin 3 → Fin 3)) := by
    ext f; simp [θ, T]
  have hθ_snd : Prod.snd '' θ = (T : Set (Fin 3 → Fin 3)) := by
    ext f; simp [θ, T, or_comm]
  have hndist : ¬ IsThetaDistributive θ U := by
    intro h
    rw [isThetaDistributive_iff] at h
    obtain ⟨y, z, hy, hz1, hz2⟩ :=
      h c1 (by rw [hθ_fst]; simp [T]) _root_.id (by rw [hθ_fst]; simp [T]) 0 rfl
    have hy1 : y = 1 := (eq_of_mem_thetaEval hy (g := c1) (by simp [θ])).symm
    have hzy : z = y := (eq_of_mem_thetaEval hz1 (g := _root_.id) (by simp [θ])).symm
    have hz0 : z = 0 :=
      (eq_of_mem_thetaEval hz2 (g := _root_.id) (by simp [θ, Function.comp_def, c1])).symm
    rw [hy1] at hzy
    exact absurd (hz0.symm.trans hzy) (by decide)
  have harr : ThetaArrowSet θ U (fun u ↦ (α u : Fin 3)) := by
    rw [thetaArrowSet_iff]
    rintro f hf g hg ⟨u, hu⟩ ⟨w, hw⟩ hfw
    rcases Set.mem_singleton_iff.1 hu with rfl
    rcases Set.mem_singleton_iff.1 hw with rfl
    rw [hθ_fst] at hf hg
    rcases hf with rfl | rfl <;> rcases hg with rfl | rfl
    · refine ⟨1, mem_thetaEval_iff.2 ⟨⟨c1, by simp [θ]⟩, ?_⟩,
        mem_thetaEval_iff.2 ⟨⟨c1, by simp [θ]⟩, ?_⟩⟩ <;>
      · rintro h (hEq | hEq)
        · cases hEq; rfl
        · exact (hne (Prod.mk.inj hEq).1).elim
    · simp [c1] at hfw
    · simp [c1] at hfw
    · refine ⟨0, mem_thetaEval_iff.2 ⟨⟨_root_.id, by simp [θ]⟩, ?_⟩,
        mem_thetaEval_iff.2 ⟨⟨_root_.id, by simp [θ]⟩, ?_⟩⟩ <;>
      · rintro h (hEq | hEq)
        · exact (hne (Prod.mk.inj hEq).1.symm).elim
        · cases hEq; rfl
  have hrel : relInv θ = θ := by
    ext ⟨a, b⟩
    simp only [mem_relInv_iff, θ, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    tauto
  have hbi : ThetaBiArrowSet θ U U α :=
    thetaBiArrowSet_iff.2 ⟨harr, by rwa [hrel]⟩
  obtain ⟨e, he, hes⟩ := (thetaBiArrowSet_iff_exists_equiv hθ hθ_fst hθ_snd).1 hbi
  have hnmorph : ¬ IsThetaMorphism T T θ (T.tSpan U) (T.tSpan U) e := by
    intro hm
    let a₁ : T.tSpan U := ⟨c1 0, mem_tSpan_iff.mpr ⟨c1, by simp [T], 0, rfl, rfl⟩⟩
    have he1 : (e a₁ : Fin 3) = 0 :=
      (eq_of_mem_thetaEval (isThetaConstructibleBy_iff.1 he ⟨0, rfl⟩ c1 (by simp [T]))
        (g := _root_.id) (by simp [θ])).symm
    have hpair : (_root_.id, c1) ∈ θ := by simp [θ]
    have hcm := hm.coe_apply hpair a₁
    have ha₁eq : (⟨_root_.id a₁.1,
        hm.isTSpace_dom.apply_mem a₁.2 (hm.subset_prod hpair).1⟩ : T.tSpan U) = a₁ :=
      Subtype.ext rfl
    rw [ha₁eq, he1] at hcm
    exact absurd hcm (by decide)
  exact ⟨T, T, θ, U, U, α, hθ, hθ_fst, hθ_snd, hndist, hbi, ⟨e, he, hes, hnmorph⟩⟩

end Witnesses

end Semigroup.OperatorSemigroup
