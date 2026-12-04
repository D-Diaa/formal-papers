/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.NonClassical.EsakiaCategory
public import PaperLib.Order.BooleanAlgebra.StoneDuality

/-!
# Esakia Spaces, Bounded p-Morphisms, Heyting Algebra Duality, and Rooted Cones

This module develops topological characterizations of compact Esakia spaces, converse Priestley
implication characterizations, explicit bounded p-morphism bridges, categorical and Stone–Boolean
duality, rooted Esakia cones, and finite Birkhoff–Esakia poset duality inside
`namespace PaperLib.Order.Heyting`, extending `PaperLib.Logic.NonClassical.EsakiaCategory`
and `PaperLib.Order.BooleanAlgebra.StoneDuality`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Order.Heyting.IsEsakiaSpace`: predicate characterizing compact Priestley spaces in
  which the downward closure of every clopen set is clopen.
* `PaperLib.Order.Heyting.booleanEsakiaClopensIso`: Stone–Boolean representation
  `B ≃o TopologicalSpace.Clopens (HeytingSpectrum B)` recovered via Esakia duality.
* `PaperLib.Order.Heyting.IsBoundedPMorphism`: upper-cone-image characterization
  `f '' Set.Ici x = Set.Ici (f x)` of bounded p-morphisms between preorders.
* `PaperLib.Order.Heyting.esakiaHomEquivContinuousBoundedPMorphism`,
  `PaperLib.Order.Heyting.heytingHomEquivContinuousBoundedPMorphism`,
  `PaperLib.Order.Heyting.heytingHomEquivSpectrumBoundedPMorphism`: explicit bijections
  between `EsakiaHom`, `HeytingHom`, and continuous bounded p-morphisms.
* `PaperLib.Order.Heyting.IsRootedEsakiaCone`: compact Esakia spaces possessing an isolated
  least element.
* `PaperLib.Order.Heyting.finitePosetClopenUpperSetOrderIso`,
  `PaperLib.Order.Heyting.finiteHeytingUpperSetOrderIso`,
  `PaperLib.Order.Heyting.finitePosetSpectrumUpperSetOrderIso`: finite Birkhoff–Esakia poset
  duality isomorphisms `ClopenUpperSet X ≃o OrderDual (UpperSet X)`,
  `H ≃o OrderDual (UpperSet (HeytingSpectrum H))`, and
  `P ≃o HeytingSpectrum (OrderDual (UpperSet P))`.

## Main results

* `PaperLib.Order.Heyting.isClosed_le_of_priestley`,
  `PaperLib.Order.Heyting.isClosed_lowerClosure_of_isClosed_priestley`,
  `PaperLib.Order.Heyting.isClosed_upperClosure_of_isClosed_priestley`: closedness of the order
  relation and of downward/upward closures of closed sets in compact Priestley spaces.
* `PaperLib.Order.Heyting.isTopologicalBasis_clopen_of_priestley`,
  `PaperLib.Order.Heyting.isEsakiaSpace_iff_priestley_isOpen_lowerClosure_of_isOpen`: clopen
  basis theorem and Esakia's open-downward-closure characterization.
* `PaperLib.Order.Heyting.esakiaDuality_clopenUpset_isHeytingAlgebra`,
  `PaperLib.Order.Heyting.isEsakiaSpace_iff_clopenUpperSet_closed_under_himp`,
  `PaperLib.Order.Heyting.isEsakiaSpace_iff_clopenUpperSet_himp_set_isClopen`: clopen upper-set
  Heyting representation and converse Priestley characterizations via `U ⇨ V`.
* `PaperLib.Order.Heyting.esakia_discrete_iff_boolean_clopenUpset`,
  `PaperLib.Order.Heyting.heytingSpectrum_discrete_iff_complemented`,
  `PaperLib.Order.Heyting.esakia_discrete_stoneClopensIso`: Stone–Boolean recovery from Esakia
  duality when the spectrum order is discrete.
* `PaperLib.Order.Heyting.comap_lifts_to_heytingHom_iff_isBoundedPMorphism`,
  `PaperLib.Order.Heyting.heytingHom_iff_esakiaBoundedPMorphism_dual`: morphism-level and
  categorical contravariant duality `HeytAlg.{u}ᵒᵖ ≌ EsakiaCat.{u}`.
* `PaperLib.Order.Heyting.isSubdirectlyIrreducible_clopenUpperSet_iff_rooted_esakia`,
  `PaperLib.Order.Heyting.isSubdirectlyIrreducible_heyting_iff_rooted_esakia`,
  `PaperLib.Order.Heyting.exists_rooted_isEsakiaSpace_not_isRootedEsakiaCone`: subdirect
  irreducibility duality for rooted Esakia cones and sharpness counterexample.

## References

* [L. L. Esakia, *Topological Kripke models*][esakia_1974] (1974), Dokl. Akad. Nauk SSSR **214**,
  298–301; English transl. Soviet Math. Dokl. **15** (1974), 147–151.
* [B. A. Davey and H. A. Priestley, *Introduction to lattices and order*][davey_priestley] (2002),
  Second edition, Cambridge University Press, Ch. 5 & Ch. 11, doi:10.1017/CBO9780511809088,
  ISBN 0-521-78451-4, MR1902334.
* [G. Grätzer, *Lattice Theory: Foundation*][Gratzer2011] (2011), Springer, Basel, Ch. I–II,
  doi:10.1007/978-3-0348-0018-1, ISBN 978-3-0348-0018-1, MR2768581.
* [M. H. Stone, *Topological representations of distributive lattices and Brouwerian logics*]
  [Stone1938] (1938), Časopis pro pěstování matematiky a fysiky **67**(1).
* [G. Birkhoff, *Rings of sets*][birkhoff1937] (1937), Duke Math. J. **3**(3), 443–454,
  doi:10.1215/S0012-7094-37-00334-X.
-/

public section

namespace PaperLib.Order.Heyting

open scoped EsakiaIso

private lemma priestley_exists_clopenUpper_sdiff_mem {X : Type*} [PartialOrder X]
    [TopologicalSpace X] (hC : CompactSpace X) (hX : PriestleySpace X) {W : Set X}
    (hW : IsOpen W) {x : X} (hx : x ∈ W) :
    ∃ U V : ClopenUpperSet X, x ∈ (U : Set X) \ V ∧ (U : Set X) \ V ⊆ W := by
  let _ := hC
  let _ := hX
  have hsep : ∀ y : (Wᶜ : Set X), ∃ UV : ClopenUpperSet X × ClopenUpperSet X,
      x ∈ (UV.1 : Set X) \ UV.2 ∧ y.1 ∉ (UV.1 : Set X) \ UV.2 := fun y ↦ by
    have hne : x ≠ y.1 := fun h ↦ y.2 (h ▸ hx)
    have hnotle : ¬ x ≤ y.1 ∨ ¬ y.1 ≤ x := by
      by_contra hall
      push Not at hall
      exact hne (le_antisymm hall.1 hall.2)
    rcases hnotle with h | h
    · obtain ⟨U, hUcl, hUup, hxU, hyU⟩ := PriestleySpace.priestley h
      exact ⟨(ClopenUpperSet.ofIsClopen U hUcl hUup, ⊥),
        ⟨hxU, ClopenUpperSet.notMem_bot x⟩, fun hy ↦ hyU hy.1⟩
    · obtain ⟨V, hVcl, hVup, hyV, hxV⟩ := PriestleySpace.priestley h
      exact ⟨(⊤, ClopenUpperSet.ofIsClopen V hVcl hVup),
        ⟨ClopenUpperSet.mem_top x, hxV⟩, fun hy ↦ hy.2 hyV⟩
  choose UV hUVx hUVy using hsep
  obtain ⟨t, ht⟩ := hW.isClosed_compl.isCompact.elim_finite_subcover
    (fun y : (Wᶜ : Set X) ↦ ((UV y).1 \ (UV y).2 : Set X)ᶜ)
    (fun y ↦ ((UV y).1.isClopen.diff (UV y).2.isClopen).compl.isOpen)
    (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hUVy ⟨y, hy⟩⟩)
  refine ⟨t.inf (fun y ↦ (UV y).1), t.sup (fun y ↦ (UV y).2),
    ⟨ClopenUpperSet.mem_finsetInf_iff.mpr fun y _ ↦ (hUVx y).1, fun hxsup ↦
      let ⟨y, _, hxy⟩ := ClopenUpperSet.mem_finsetSup_iff.mp hxsup
      (hUVx y).2 hxy⟩,
    fun z ⟨hzinf, hzsup⟩ ↦ by
      by_contra hzW
      obtain ⟨y, hyt, hzy⟩ := Set.mem_iUnion₂.mp (ht hzW)
      exact hzy ⟨ClopenUpperSet.mem_finsetInf_iff.mp hzinf y hyt,
        fun hzV ↦ hzsup (ClopenUpperSet.mem_finsetSup_iff.mpr ⟨y, hyt, hzV⟩)⟩⟩

/-! ### Section 1: Esakia spaces and open/clopen downward closures -/

section EsakiaSpaces

/-- An *Esakia space* is a compact Priestley space in which the downward closure
`lowerClosure s` of every clopen subset `s` is clopen. -/
def IsEsakiaSpace (X : Type*) [PartialOrder X] [TopologicalSpace X] : Prop :=
  CompactSpace X ∧ PriestleySpace X ∧
    ∀ ⦃s : Set X⦄, IsClopen s → IsClopen (lowerClosure s : Set X)

/-- Definitional unfolding of `IsEsakiaSpace`. -/
theorem isEsakiaSpace_def (X : Type*) [PartialOrder X] [TopologicalSpace X] :
    IsEsakiaSpace X =
      (CompactSpace X ∧ PriestleySpace X ∧
        ∀ ⦃s : Set X⦄, IsClopen s → IsClopen (lowerClosure s : Set X)) := by rfl

/-- Characterization of `IsEsakiaSpace`. -/
theorem isEsakiaSpace_iff (X : Type*) [PartialOrder X] [TopologicalSpace X] :
    IsEsakiaSpace X ↔
      CompactSpace X ∧ PriestleySpace X ∧
        ∀ ⦃s : Set X⦄, IsClopen s → IsClopen (lowerClosure s : Set X) := Iff.rfl

/-- Every Esakia space is compact. -/
theorem IsEsakiaSpace.compactSpace {X : Type*} [PartialOrder X] [TopologicalSpace X]
    (hX : IsEsakiaSpace X) : CompactSpace X := hX.1

/-- Every Esakia space is a `PriestleySpace`. -/
theorem IsEsakiaSpace.priestleySpace {X : Type*} [PartialOrder X] [TopologicalSpace X]
    (hX : IsEsakiaSpace X) : PriestleySpace X := hX.2.1

/-- Every Esakia space carries the `EsakiaSpace` typeclass structure. -/
theorem IsEsakiaSpace.esakiaSpace {X : Type*} [PartialOrder X] [TopologicalSpace X]
    (hX : IsEsakiaSpace X) : EsakiaSpace X :=
  { toPriestleySpace := hX.2.1
    isClopen_lowerClosure := fun hs ↦ hX.2.2 hs }

/-- Every Esakia space is Hausdorff (`T2Space`). -/
theorem IsEsakiaSpace.t2Space {X : Type*} [PartialOrder X] [TopologicalSpace X]
    (hX : IsEsakiaSpace X) : T2Space X :=
  let _ : PriestleySpace X := hX.2.1
  inferInstance

/-- In an Esakia space, the downward closure of any clopen set is clopen. -/
theorem IsEsakiaSpace.isClopen_lowerClosure {X : Type*} [PartialOrder X] [TopologicalSpace X]
    (hX : IsEsakiaSpace X) {s : Set X} (hs : IsClopen s) :
    IsClopen (lowerClosure s : Set X) := hX.2.2 hs

/-- `IsEsakiaSpace X` is equivalent to `CompactSpace X ∧ EsakiaSpace X`. -/
theorem isEsakiaSpace_iff_compact_esakiaSpace (X : Type*) [PartialOrder X] [TopologicalSpace X] :
    IsEsakiaSpace X ↔ CompactSpace X ∧ EsakiaSpace X :=
  ⟨fun hX ↦ ⟨hX.compactSpace, hX.esakiaSpace⟩,
    fun ⟨hC, hE⟩ ↦ ⟨hC, hE.toPriestleySpace,
      fun _ hs ↦ @EsakiaSpace.isClopen_lowerClosure X _ _ hE _ hs⟩⟩

/-- In any Priestley space, the partial order relation `{(x, y) | x ≤ y}` is closed in `X × X`. -/
theorem isClosed_le_of_priestley {X : Type*} [PartialOrder X] [TopologicalSpace X]
    (hX : PriestleySpace X) :
    IsClosed {p : X × X | p.1 ≤ p.2} := by
  let _ := hX
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro p hp
  obtain ⟨U, hUcl, hUup, hp1, hp2⟩ := PriestleySpace.priestley (show ¬ p.1 ≤ p.2 from hp)
  exact ⟨U ×ˢ Uᶜ, fun ⟨_, _⟩ ⟨ha, hb⟩ hab ↦ hb (hUup hab ha),
    hUcl.isOpen.prod hUcl.compl.isOpen, hp1, hp2⟩

/-- In any compact Priestley space, the downward closure `lowerClosure K` of every closed set `K`
is closed. -/
theorem isClosed_lowerClosure_of_isClosed_priestley {X : Type*} [PartialOrder X]
    [TopologicalSpace X] (hC : CompactSpace X) (hX : PriestleySpace X) {K : Set X}
    (hK : IsClosed K) :
    IsClosed (lowerClosure K : Set X) := by
  let _ := hC
  let _ := hX
  let R : Set (X × X) := {p : X × X | p.1 ≤ p.2}
  have hRK : IsClosed (R ∩ (Set.univ ×ˢ K)) :=
    (isClosed_le_of_priestley hX).inter (isClosed_univ.prod hK)
  have heq : (lowerClosure K : Set X) = Prod.fst '' (R ∩ (Set.univ ×ˢ K)) := by
    ext x
    simp only [SetLike.mem_coe, mem_lowerClosure, Set.mem_image, Set.mem_inter_iff,
      Set.mem_prod, Set.mem_univ, true_and, Prod.exists, R, Set.mem_ofPred_eq]
    exact ⟨fun ⟨y, hyK, hxy⟩ ↦ ⟨x, y, ⟨hxy, hyK⟩, rfl⟩,
      fun ⟨_, y, ⟨hxy, hyK⟩, rfl⟩ ↦ ⟨y, hyK, hxy⟩⟩
  rw [heq]
  exact (hRK.isCompact.image continuous_fst).isClosed

/-- In any compact Priestley space, the upward closure `upperClosure K` of every closed set `K`
is closed. -/
theorem isClosed_upperClosure_of_isClosed_priestley {X : Type*} [PartialOrder X]
    [TopologicalSpace X] (hC : CompactSpace X) (hX : PriestleySpace X) {K : Set X}
    (hK : IsClosed K) :
    IsClosed (upperClosure K : Set X) := by
  let _ := hC
  let _ := hX
  let R : Set (X × X) := {p : X × X | p.1 ≤ p.2}
  have hRK : IsClosed (R ∩ (K ×ˢ Set.univ)) :=
    (isClosed_le_of_priestley hX).inter (hK.prod isClosed_univ)
  have heq : (upperClosure K : Set X) = Prod.snd '' (R ∩ (K ×ˢ Set.univ)) := by
    ext y
    simp only [SetLike.mem_coe, mem_upperClosure, Set.mem_image, Set.mem_inter_iff,
      Set.mem_prod, Set.mem_univ, and_true, Prod.exists, R, Set.mem_ofPred_eq]
    exact ⟨fun ⟨x, hxK, hxy⟩ ↦ ⟨x, y, ⟨hxy, hxK⟩, rfl⟩,
      fun ⟨x, _, ⟨hxy, hxK⟩, rfl⟩ ↦ ⟨x, hxK, hxy⟩⟩
  rw [heq]
  exact (hRK.isCompact.image continuous_snd).isClosed

/-- A compact Priestley space is an Esakia space iff the downward closure of every clopen set is
open (closedness being automatic from compactness and closedness of the order relation). -/
theorem isEsakiaSpace_iff_priestley_isOpen_lowerClosure (X : Type*) [PartialOrder X]
    [TopologicalSpace X] :
    IsEsakiaSpace X ↔
      CompactSpace X ∧ PriestleySpace X ∧
        ∀ ⦃s : Set X⦄, IsClopen s → IsOpen (lowerClosure s : Set X) :=
  ⟨fun hX ↦ ⟨hX.1, hX.2.1, fun _ hs ↦ (hX.2.2 hs).isOpen⟩,
    fun ⟨hC, hP, hopen⟩ ↦
      ⟨hC, hP, fun _ hs ↦ ⟨isClosed_lowerClosure_of_isClosed_priestley hC hP hs.isClosed,
        hopen hs⟩⟩⟩

/-- In any compact Priestley space, every open neighborhood of a point contains a clopen
neighborhood of that point. -/
theorem priestley_exists_clopen_subset_of_mem_isOpen {X : Type*} [PartialOrder X]
    [TopologicalSpace X] (hC : CompactSpace X) (hX : PriestleySpace X) {U : Set X}
    (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ C : Set X, IsClopen C ∧ x ∈ C ∧ C ⊆ U := by
  obtain ⟨A, B, hxAB, hsub⟩ := priestley_exists_clopenUpper_sdiff_mem hC hX hU hx
  exact ⟨(A : Set X) \ B, A.isClopen.diff B.isClopen, hxAB, hsub⟩

/-- The family of clopen subsets forms a topological basis of any compact Priestley space. -/
theorem isTopologicalBasis_clopen_of_priestley {X : Type*} [PartialOrder X] [TopologicalSpace X]
    (hC : CompactSpace X) (hX : PriestleySpace X) :
    TopologicalSpace.IsTopologicalBasis {C : Set X | IsClopen C} :=
  TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ hC ↦ hC.isOpen) fun _ _ hx hU ↦
    let ⟨C, hC, hxC, hCU⟩ := priestley_exists_clopen_subset_of_mem_isOpen hC hX hU hx
    ⟨C, hC, hxC, hCU⟩

/-- In any Esakia space, the downward closure of every open set is open. -/
theorem isOpen_lowerClosure_of_isOpen_of_isEsakiaSpace {X : Type*} [PartialOrder X]
    [TopologicalSpace X] (hX : IsEsakiaSpace X) {U : Set X} (hU : IsOpen U) :
    IsOpen (lowerClosure U : Set X) := by
  have heq : (lowerClosure U : Set X) =
      ⋃ C ∈ {C : Set X | IsClopen C ∧ C ⊆ U}, (lowerClosure C : Set X) := by
    ext x
    simp only [SetLike.mem_coe, mem_lowerClosure, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    refine ⟨fun ⟨y, hyU, hxy⟩ ↦ ?_, fun ⟨_, ⟨_, hCU⟩, y, hyC, hxy⟩ ↦ ⟨y, hCU hyC, hxy⟩⟩
    obtain ⟨C, hCcl, hyC, hCU⟩ :=
      priestley_exists_clopen_subset_of_mem_isOpen hX.compactSpace hX.priestleySpace hU hyU
    exact ⟨C, ⟨hCcl, hCU⟩, y, hyC, hxy⟩
  rw [heq]
  exact isOpen_biUnion fun _ hC ↦ (hX.isClopen_lowerClosure hC.1).isOpen

/-- Esakia's open-downward-closure characterization: a compact Priestley space is an Esakia space
if and only if the downward closure of every open subset is open. -/
theorem isEsakiaSpace_iff_priestley_isOpen_lowerClosure_of_isOpen (X : Type*) [PartialOrder X]
    [TopologicalSpace X] :
    IsEsakiaSpace X ↔
      CompactSpace X ∧ PriestleySpace X ∧
        ∀ ⦃U : Set X⦄, IsOpen U → IsOpen (lowerClosure U : Set X) :=
  ⟨fun hX ↦ ⟨hX.compactSpace, hX.priestleySpace,
      fun _ hU ↦ isOpen_lowerClosure_of_isOpen_of_isEsakiaSpace hX hU⟩,
    fun ⟨hC, hP, hopen⟩ ↦
      (isEsakiaSpace_iff_priestley_isOpen_lowerClosure X).mpr ⟨hC, hP, fun _ hs ↦ hopen hs.isOpen⟩⟩

/-- The prime filter spectrum `HeytingSpectrum H` of any Heyting algebra `H` is an Esakia space. -/
theorem isEsakiaSpace_heytingSpectrum (H : Type*) [HeytingAlgebra H] :
    IsEsakiaSpace (HeytingSpectrum H) :=
  (isEsakiaSpace_iff_compact_esakiaSpace (HeytingSpectrum H)).mpr ⟨inferInstance, inferInstance⟩

/-- Every finite discrete partially ordered topological space is an Esakia space. -/
theorem isEsakiaSpace_finite_discrete (X : Type*) [PartialOrder X] [TopologicalSpace X] [Finite X]
    [DiscreteTopology X] :
    IsEsakiaSpace X :=
  (isEsakiaSpace_iff_compact_esakiaSpace X).mpr ⟨Finite.compactSpace, inferInstance⟩

end EsakiaSpaces

/-! ### Section 2: Clopen-upset Heyting representation, converse Priestley, and Stone duality -/

section ClopenUpsetDuality

/-- Main representation theorem for clopen upper sets of Esakia spaces and Heyting algebras:
exposes the canonical Heyting algebra structure on `ClopenUpperSet X`, the downward-closure
formula and Kripke membership characterization for `U ⇨ V`, the algebraic representation
`H ≃o ClopenUpperSet (HeytingSpectrum H)` preserving `⇨`, and the spatial Esakia isomorphism
`X ≃ₑ HeytingSpectrum (ClopenUpperSet X)` (using canonical `EsakiaIso` and
`EsakiaSpace.evalEsakiaIso`). -/
theorem esakiaDuality_clopenUpset_isHeytingAlgebra
    (X : Type*) [PartialOrder X] [TopologicalSpace X] [CompactSpace X] [EsakiaSpace X]
    (H : Type*) [HeytingAlgebra H] :
    IsEsakiaSpace X ∧
    (∀ U V : ClopenUpperSet X,
      ((U ⇨ V : ClopenUpperSet X) : Set X) = (lowerClosure ((U : Set X) \ V) : Set X)ᶜ) ∧
    (∀ (U V : ClopenUpperSet X) (x : X),
      x ∈ U ⇨ V ↔ ∀ y : X, x ≤ y → y ∈ U → y ∈ V) ∧
    (∃ e : H ≃o ClopenUpperSet (HeytingSpectrum H), ∀ a b : H, e (a ⇨ b) = e a ⇨ e b) ∧
    Nonempty (X ≃ₑ HeytingSpectrum (ClopenUpperSet X)) :=
  ⟨(isEsakiaSpace_iff_compact_esakiaSpace X).mpr ⟨inferInstance, inferInstance⟩,
    fun U V ↦ ClopenUpperSet.coe_himp U V,
    fun _ _ _ ↦ ClopenUpperSet.mem_himp_iff,
    ⟨HeytingSpectrum.clopenUpperSetEquiv H, HeytingSpectrum.clopenUpperSetEquiv_map_himp⟩,
    ⟨EsakiaSpace.evalEsakiaIso X⟩⟩

/-- In any compact Priestley space, every open neighborhood `W` of a point `x` contains a
difference `(U : Set X) \ V` of two clopen upper sets containing `x`. -/
theorem priestley_exists_clopenUpper_sdiff_subset_of_mem_isOpen {X : Type*} [PartialOrder X]
    [TopologicalSpace X] (hC : CompactSpace X) (hX : PriestleySpace X) {W : Set X}
    (hW : IsOpen W) {x : X} (hx : x ∈ W) :
    ∃ U V : ClopenUpperSet X, x ∈ (U : Set X) \ V ∧ (U : Set X) \ V ⊆ W :=
  priestley_exists_clopenUpper_sdiff_mem hC hX hW hx

/-- Set-level identity identifying the complement of `lowerClosure (U \ V)` with the Kripke
implication set `{x | ∀ y, x ≤ y → y ∈ U → y ∈ V}`. -/
theorem compl_lowerClosure_sdiff_eq_himp_set {X : Type*} [Preorder X] [TopologicalSpace X]
    (U V : ClopenUpperSet X) :
    (lowerClosure ((U : Set X) \ V) : Set X)ᶜ = {x : X | ∀ y : X, x ≤ y → y ∈ U → y ∈ V} := by
  ext x
  simp only [Set.mem_compl_iff, SetLike.mem_coe, mem_lowerClosure, Set.mem_sdiff,
    Set.mem_ofPred_eq, not_exists, not_and]
  exact ⟨fun h y hxy hyU ↦ Classical.not_not.mp fun hyV ↦ h y ⟨hyU, hyV⟩ hxy,
    fun h y hy hxy ↦ hy.2 (h y hxy hy.1)⟩

/-- Converse Priestley characterization: a compact Priestley space `X` is an Esakia space if and
only if for all clopen upper sets `U, V : ClopenUpperSet X`, `lowerClosure (U \ V)` is clopen. -/
theorem isEsakiaSpace_iff_clopenUpperSet_closed_under_himp {X : Type*} [PartialOrder X]
    [TopologicalSpace X] (hC : CompactSpace X) (hP : PriestleySpace X) :
    IsEsakiaSpace X ↔
      ∀ U V : ClopenUpperSet X, IsClopen (lowerClosure ((U : Set X) \ V) : Set X) := by
  let _ := hC
  refine ⟨fun hX U V ↦ hX.isClopen_lowerClosure (U.isClopen.diff V.isClopen), fun hcl ↦
    ⟨hC, hP, ?_⟩⟩
  intro s hs
  have hbasis : ∀ p : s, ∃ UV : ClopenUpperSet X × ClopenUpperSet X,
      p.1 ∈ (UV.1 : Set X) \ UV.2 ∧ (UV.1 : Set X) \ UV.2 ⊆ s := fun p ↦
    let ⟨U, V, hp, hsub⟩ :=
      priestley_exists_clopenUpper_sdiff_subset_of_mem_isOpen hC hP hs.isOpen p.2
    ⟨(U, V), hp, hsub⟩
  choose UV hUV_mem hUV_sub using hbasis
  obtain ⟨t, ht⟩ := hs.isClosed.isCompact.elim_finite_subcover
    (fun p : s ↦ ((UV p).1 : Set X) \ (UV p).2)
    (fun p ↦ ((UV p).1.isClopen.diff (UV p).2.isClopen).isOpen)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hUV_mem ⟨x, hx⟩⟩)
  have hlow : (lowerClosure s : Set X) =
      ⋃ p ∈ t, (lowerClosure (((UV p).1 : Set X) \ (UV p).2) : Set X) := by
    ext x
    simp only [SetLike.mem_coe, mem_lowerClosure, Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨y, hys, hxy⟩ ↦ ?_, fun ⟨p, _, y, hy, hxy⟩ ↦ ⟨y, hUV_sub p hy, hxy⟩⟩
    obtain ⟨p, hpt, hyp⟩ := Set.mem_iUnion₂.mp (ht hys)
    exact ⟨p, hpt, y, hyp, hxy⟩
  rw [hlow]
  exact isClopen_biUnion_finset fun p _ ↦ hcl (UV p).1 (UV p).2

/-- Equivalent implication-set form of the converse Priestley characterization: a compact
Priestley space `X` is an Esakia space if and only if `{x | ∀ y, x ≤ y → y ∈ U → y ∈ V}` is
clopen for all `U, V : ClopenUpperSet X`. -/
theorem isEsakiaSpace_iff_clopenUpperSet_himp_set_isClopen {X : Type*} [PartialOrder X]
    [TopologicalSpace X] (hC : CompactSpace X) (hP : PriestleySpace X) :
    IsEsakiaSpace X ↔
      ∀ U V : ClopenUpperSet X, IsClopen {x : X | ∀ y : X, x ≤ y → y ∈ U → y ∈ V} := by
  rw [isEsakiaSpace_iff_clopenUpperSet_closed_under_himp hC hP]
  refine ⟨fun h U V ↦ (compl_lowerClosure_sdiff_eq_himp_set U V) ▸ (h U V).compl, fun h U V ↦ ?_⟩
  have hc := (h U V).compl
  rwa [← compl_lowerClosure_sdiff_eq_himp_set U V, compl_compl] at hc

/-- Stone Boolean duality criterion on Esakia spaces: a compact Esakia space `X` carries the
discrete partial order (`x ≤ y ↔ x = y`) if and only if `ClopenUpperSet X` is complemented. -/
theorem esakia_discrete_iff_boolean_clopenUpset (X : Type*) [PartialOrder X] [TopologicalSpace X]
    [EsakiaSpace X] :
    (∀ x y : X, x ≤ y ↔ x = y) ↔ ComplementedLattice (ClopenUpperSet X) := by
  refine ⟨fun hdisc ↦ ⟨fun U ↦ ⟨Uᶜ, disjoint_compl_right, codisjoint_iff.mpr (SetLike.ext fun x ↦
    ⟨fun _ ↦ ClopenUpperSet.mem_top x, fun _ ↦ by
      by_cases hx : x ∈ U
      · exact Or.inl hx
      · exact Or.inr (ClopenUpperSet.mem_compl_iff.mpr fun y hxy hyU ↦
          hx (((hdisc x y).mp hxy) ▸ hyU))⟩)⟩⟩, fun hcomp x y ↦ ⟨fun hxy ↦ ?_, fun h ↦ h ▸ le_rfl⟩⟩
  by_contra hne
  have hnot : ¬ y ≤ x := fun hyx ↦ hne (le_antisymm hxy hyx)
  obtain ⟨U, hUcl, hUup, hyU, hxU⟩ := PriestleySpace.priestley hnot
  let Uc : ClopenUpperSet X := ClopenUpperSet.ofIsClopen U hUcl hUup
  obtain ⟨V, hdisj, hcodisj⟩ := hcomp.exists_isCompl Uc
  have hxUV : x ∈ Uc ⊔ V := by rw [hcodisj.eq_top]; exact ClopenUpperSet.mem_top x
  have hybot : y ∈ Uc ⊓ V :=
    ⟨hyU, V.upper hxy ((ClopenUpperSet.mem_sup_iff.mp hxUV).resolve_left hxU)⟩
  rw [hdisj.eq_bot] at hybot
  exact ClopenUpperSet.notMem_bot y hybot

/-- Algebraic Stone specialization: a Heyting algebra `H` is complemented (Boolean) if and only
if the partial order on `HeytingSpectrum H` is discrete. -/
theorem heytingSpectrum_discrete_iff_complemented (H : Type*) [HeytingAlgebra H] :
    ComplementedLattice H ↔ ∀ P Q : HeytingSpectrum H, P ≤ Q ↔ P = Q := by
  rw [(HeytingSpectrum.clopenUpperSetEquiv H).complementedLattice_iff,
    ← esakia_discrete_iff_boolean_clopenUpset (HeytingSpectrum H)]

/-- For any Boolean algebra `B`, `HeytingSpectrum B` has discrete order (`P ≤ Q ↔ P = Q`). -/
theorem heytingSpectrum_discrete_of_booleanAlgebra (B : Type*) [BooleanAlgebra B]
    {P Q : HeytingSpectrum B} :
    P ≤ Q ↔ P = Q :=
  (heytingSpectrum_discrete_iff_complemented B).mp inferInstance P Q

private def clopenUpperSetOrderIsoClopensOfDiscrete {X : Type*} [PartialOrder X]
    [TopologicalSpace X] (hdisc : ∀ x y : X, x ≤ y ↔ x = y) :
    ClopenUpperSet X ≃o TopologicalSpace.Clopens X where
  toFun U := ⟨(U : Set X), U.isClopen⟩
  invFun K := ClopenUpperSet.ofIsClopen (K : Set X) K.isClopen
    fun x y hxy hx ↦ (hdisc x y).mp hxy ▸ hx
  left_inv _ := SetLike.ext fun _ ↦ Iff.rfl
  right_inv _ := SetLike.ext fun _ ↦ Iff.rfl
  map_rel_iff' := Iff.rfl

/-- Stone representation recovered via Esakia duality: every Boolean algebra `B` is
order-isomorphic to `TopologicalSpace.Clopens (HeytingSpectrum B)`. -/
noncomputable def booleanEsakiaClopensIso (B : Type*) [BooleanAlgebra B] :
    B ≃o TopologicalSpace.Clopens (HeytingSpectrum B) :=
  (HeytingSpectrum.clopenUpperSetEquiv B).trans
    (clopenUpperSetOrderIsoClopensOfDiscrete
      (fun _ _ : HeytingSpectrum B ↦ heytingSpectrum_discrete_of_booleanAlgebra B))

/-- Membership characterization for `booleanEsakiaClopensIso B`. -/
@[simp, grind =] theorem mem_booleanEsakiaClopensIso_iff {B : Type*} [BooleanAlgebra B]
    {a : B} {P : HeytingSpectrum B} :
    P ∈ booleanEsakiaClopensIso B a ↔ a ∈ P := by rfl

/-- Recovery of Stone Boolean duality from Esakia duality: for every Boolean algebra `B`,
`HeytingSpectrum B` is a discrete-ordered Esakia space whose clopen algebra represents `B`,
matching `StoneSpectrum.clopensOrderIso B`. -/
theorem esakia_discrete_stoneClopensIso (B : Type*) [BooleanAlgebra B] :
    IsEsakiaSpace (HeytingSpectrum B) ∧
    (∀ P Q : HeytingSpectrum B, P ≤ Q ↔ P = Q) ∧
    Nonempty (B ≃o TopologicalSpace.Clopens (HeytingSpectrum B)) ∧
    Nonempty (B ≃o TopologicalSpace.Clopens (StoneSpectrum B)) :=
  ⟨isEsakiaSpace_heytingSpectrum B,
    fun _ _ ↦ heytingSpectrum_discrete_of_booleanAlgebra B,
    ⟨booleanEsakiaClopensIso B⟩,
    ⟨StoneSpectrum.clopensOrderIso B⟩⟩

end ClopenUpsetDuality

/-! ### Section 3: Bounded p-morphisms and exact contravariant duality `Heyt^op ≌ Esakia` -/

section BoundedPMorphisms

/-- A map `f : X → Y` between preorders is a *bounded p-morphism* if
`f '' Set.Ici x = Set.Ici (f x)` for every `x : X`. -/
def IsBoundedPMorphism {X Y : Type*} [Preorder X] [Preorder Y] (f : X → Y) : Prop :=
  ∀ x : X, f '' Set.Ici x = Set.Ici (f x)

/-- Definitional unfolding of `IsBoundedPMorphism`. -/
theorem isBoundedPMorphism_def {X Y : Type*} [Preorder X] [Preorder Y] (f : X → Y) :
    IsBoundedPMorphism f = ∀ x : X, f '' Set.Ici x = Set.Ici (f x) := by rfl

/-- Characterization of `IsBoundedPMorphism` via upper-cone images. -/
theorem isBoundedPMorphism_iff {X Y : Type*} [Preorder X] [Preorder Y]
    {f : X → Y} :
    IsBoundedPMorphism f ↔ ∀ x : X, f '' Set.Ici x = Set.Ici (f x) := Iff.rfl

/-- A map `f : X → Y` between preorders is a bounded p-morphism iff it is monotone and satisfies
the forth lifting condition `f x ≤ y' → ∃ x' ≥ x, f x' = y'`. -/
theorem isBoundedPMorphism_iff_monotone_and_forth {X Y : Type*} [Preorder X] [Preorder Y]
    {f : X → Y} :
    IsBoundedPMorphism f ↔
      Monotone f ∧ ∀ ⦃x : X⦄ ⦃y' : Y⦄, f x ≤ y' → ∃ x' : X, x ≤ x' ∧ f x' = y' := by
  refine ⟨fun hf ↦ ⟨fun x x' hxx' ↦ ?_, fun x y' hxy' ↦ ?_⟩, fun ⟨hmono, hforth⟩ x ↦ ?_⟩
  · have hmem : f x' ∈ f '' Set.Ici x := ⟨x', hxx', rfl⟩
    rw [hf x] at hmem
    exact hmem
  · have hmem : y' ∈ f '' Set.Ici x := by
      rw [hf x]
      exact hxy'
    exact hmem
  · ext y'
    simp only [Set.mem_image, Set.mem_Ici]
    exact ⟨fun ⟨x', hxx', heq⟩ ↦ heq ▸ hmono hxx', fun hxy' ↦ hforth hxy'⟩

/-- Every bounded p-morphism is monotone. -/
theorem IsBoundedPMorphism.monotone {X Y : Type*} [Preorder X] [Preorder Y] {f : X → Y}
    (hf : IsBoundedPMorphism f) : Monotone f :=
  (isBoundedPMorphism_iff_monotone_and_forth.mp hf).1

/-- Every bounded p-morphism satisfies the forth lifting property. -/
theorem IsBoundedPMorphism.exists_map_eq_of_map_le {X Y : Type*} [Preorder X] [Preorder Y]
    {f : X → Y} (hf : IsBoundedPMorphism f) {x : X} {y' : Y} (h : f x ≤ y') :
    ∃ x' : X, x ≤ x' ∧ f x' = y' :=
  (isBoundedPMorphism_iff_monotone_and_forth.mp hf).2 h

/-- Preimages along a bounded p-morphism commute with `lowerClosure`. -/
theorem IsBoundedPMorphism.preimage_lowerClosure {X Y : Type*} [Preorder X] [Preorder Y]
    {f : X → Y} (hf : IsBoundedPMorphism f) (s : Set Y) :
    f ⁻¹' (lowerClosure s : Set Y) = (lowerClosure (f ⁻¹' s) : Set X) := by
  ext x
  simp only [Set.mem_preimage, SetLike.mem_coe, mem_lowerClosure]
  refine ⟨fun ⟨y, hys, hfxy⟩ ↦ ?_, fun ⟨x', hx's, hxx'⟩ ↦ ⟨f x', hx's, hf.monotone hxx'⟩⟩
  obtain ⟨x', hxx', rfl⟩ := hf.exists_map_eq_of_map_le hfxy
  exact ⟨x', hys, hxx'⟩

/-- The identity map on any preorder is a bounded p-morphism. -/
theorem isBoundedPMorphism_id (X : Type*) [Preorder X] : IsBoundedPMorphism (id : X → X) :=
  fun x ↦ by simp

/-- Bounded p-morphisms are closed under composition. -/
theorem IsBoundedPMorphism.comp {X Y Z : Type*} [Preorder X] [Preorder Y] [Preorder Z]
    {g : Y → Z} {f : X → Y} (hg : IsBoundedPMorphism g) (hf : IsBoundedPMorphism f) :
    IsBoundedPMorphism (g ∘ f) := fun x ↦ by
  rw [Set.image_comp, hf x, hg (f x)]
  rfl

/-- A continuous monotone map `f : X →Co Y` between compact Esakia spaces is a bounded p-morphism
if and only if `ClopenUpperSet.comap f` preserves Heyting implication `⇨`. -/
theorem comap_himp_iff_isBoundedPMorphism {X Y : Type*} [PartialOrder X] [TopologicalSpace X]
    [CompactSpace X] [EsakiaSpace X] [PartialOrder Y] [TopologicalSpace Y]
    [EsakiaSpace Y] (f : X →Co Y) :
    IsBoundedPMorphism f ↔
      ∀ U V : ClopenUpperSet Y,
        ClopenUpperSet.comap f (U ⇨ V) =
          ClopenUpperSet.comap f U ⇨ ClopenUpperSet.comap f V := by
  rw [isBoundedPMorphism_iff_monotone_and_forth,
    EsakiaSpace.exists_map_eq_of_map_le_iff_comap_himp f]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨f.monotone', h⟩⟩

/-- A continuous monotone map `f : X →Co Y` between compact Esakia spaces is a bounded p-morphism
if and only if `ClopenUpperSet.comap f` lifts to a `HeytingHom`. -/
theorem comap_lifts_to_heytingHom_iff_isBoundedPMorphism {X Y : Type*} [PartialOrder X]
    [TopologicalSpace X] [CompactSpace X] [EsakiaSpace X] [PartialOrder Y]
    [TopologicalSpace Y] [EsakiaSpace Y] (f : X →Co Y) :
    IsBoundedPMorphism f ↔
      ∃ φ : HeytingHom (ClopenUpperSet Y) (ClopenUpperSet X),
        ∀ U : ClopenUpperSet Y, φ U = ClopenUpperSet.comap f U := by
  rw [comap_himp_iff_isBoundedPMorphism f]
  refine ⟨fun hhimp ↦ ⟨{
    toFun := ClopenUpperSet.comap f
    map_sup' := fun _ _ ↦ rfl
    map_inf' := fun _ _ ↦ rfl
    map_bot' := rfl
    map_himp' := hhimp }, fun _ ↦ rfl⟩, fun ⟨φ, hφ⟩ U V ↦ ?_⟩
  rw [← hφ (U ⇨ V), map_himp φ U V, hφ U, hφ V]

/-- Canonical bijection between bundled `EsakiaHom X Y` and continuous bounded p-morphisms. -/
def esakiaHomEquivContinuousBoundedPMorphism (X Y : Type*) [Preorder X] [TopologicalSpace X]
    [Preorder Y] [TopologicalSpace Y] :
    EsakiaHom X Y ≃ {f : X → Y // Continuous f ∧ IsBoundedPMorphism f} where
  toFun f := ⟨f, f.continuous_toFun,
    isBoundedPMorphism_iff_monotone_and_forth.mpr ⟨f.monotone', f.exists_map_eq_of_map_le'⟩⟩
  invFun f :=
    { toFun := f.1
      monotone' := f.2.2.monotone
      continuous_toFun := f.2.1
      exists_map_eq_of_map_le' := fun _ _ h ↦ f.2.2.exists_map_eq_of_map_le h }
  left_inv f := by ext x; rfl
  right_inv f := by ext x; rfl

/-- Evaluation of `esakiaHomEquivContinuousBoundedPMorphism`. -/
@[simp, grind =] theorem esakiaHomEquivContinuousBoundedPMorphism_apply {X Y : Type*}
    [Preorder X] [TopologicalSpace X] [Preorder Y] [TopologicalSpace Y]
    (f : EsakiaHom X Y) (x : X) :
    (esakiaHomEquivContinuousBoundedPMorphism X Y f).1 x = f x := by rfl

/-- Evaluation of `(esakiaHomEquivContinuousBoundedPMorphism X Y).symm`. -/
@[simp, grind =] theorem esakiaHomEquivContinuousBoundedPMorphism_symm_apply {X Y : Type*}
    [Preorder X] [TopologicalSpace X] [Preorder Y] [TopologicalSpace Y]
    (f : {g : X → Y // Continuous g ∧ IsBoundedPMorphism g}) (x : X) :
    (esakiaHomEquivContinuousBoundedPMorphism X Y).symm f x = f.1 x := by rfl

/-- Contravariant arrow bijection between Heyting homomorphisms
`ClopenUpperSet Y → ClopenUpperSet X` and continuous bounded p-morphisms `X → Y`, built via
canonical `ClopenUpperSet.comapEquiv`. -/
noncomputable def heytingHomEquivContinuousBoundedPMorphism (X Y : Type*) [PartialOrder X]
    [TopologicalSpace X] [CompactSpace X] [EsakiaSpace X] [PartialOrder Y]
    [TopologicalSpace Y] [CompactSpace Y] [EsakiaSpace Y] :
    HeytingHom (ClopenUpperSet Y) (ClopenUpperSet X) ≃
      {f : X → Y // Continuous f ∧ IsBoundedPMorphism f} :=
  (ClopenUpperSet.comapEquiv X Y).symm.trans (esakiaHomEquivContinuousBoundedPMorphism X Y)

/-- Evaluation of `heytingHomEquivContinuousBoundedPMorphism`. -/
@[simp, grind =] theorem heytingHomEquivContinuousBoundedPMorphism_apply {X Y : Type*}
    [PartialOrder X] [TopologicalSpace X] [CompactSpace X] [EsakiaSpace X]
    [PartialOrder Y] [TopologicalSpace Y] [CompactSpace Y] [EsakiaSpace Y]
    (ψ : HeytingHom (ClopenUpperSet Y) (ClopenUpperSet X)) (x : X) :
    (heytingHomEquivContinuousBoundedPMorphism X Y ψ).1 x =
      (EsakiaSpace.evalOrderIso Y).symm
        (HeytingSpectrum.comap ψ (EsakiaSpace.evalSpectrum x)) := by rfl

/-- Evaluation of `(heytingHomEquivContinuousBoundedPMorphism X Y).symm`. -/
@[simp, grind =] theorem heytingHomEquivContinuousBoundedPMorphism_symm_apply {X Y : Type*}
    [PartialOrder X] [TopologicalSpace X] [CompactSpace X] [EsakiaSpace X]
    [PartialOrder Y] [TopologicalSpace Y] [CompactSpace Y] [EsakiaSpace Y]
    (f : {g : X → Y // Continuous g ∧ IsBoundedPMorphism g}) (U : ClopenUpperSet Y) (x : X) :
    x ∈ (heytingHomEquivContinuousBoundedPMorphism X Y).symm f U ↔ f.1 x ∈ U := by rfl

/-- Spectral arrow bijection between Heyting homomorphisms `H₁ → H₂` and continuous bounded
p-morphisms `HeytingSpectrum H₂ → HeytingSpectrum H₁`, built via canonical
`HeytingSpectrum.comap`. -/
noncomputable def heytingHomEquivSpectrumBoundedPMorphism (H₁ H₂ : Type*) [HeytingAlgebra H₁]
    [HeytingAlgebra H₂] :
    HeytingHom H₁ H₂ ≃
      {f : HeytingSpectrum H₂ → HeytingSpectrum H₁ // Continuous f ∧ IsBoundedPMorphism f} where
  toFun φ := esakiaHomEquivContinuousBoundedPMorphism _ _ (HeytingSpectrum.comap φ)
  invFun f :=
    ((HeytingSpectrum.clopenUpperSetEquiv H₂).symm :
        HeytingHom (ClopenUpperSet (HeytingSpectrum H₂)) H₂).comp
      (((esakiaHomEquivContinuousBoundedPMorphism _ _).symm f).comapHeytingHom.comp
        ((HeytingSpectrum.clopenUpperSetEquiv H₁ :
          HeytingHom H₁ (ClopenUpperSet (HeytingSpectrum H₁)))))
  left_inv φ := by
    ext a
    change (HeytingSpectrum.clopenUpperSetEquiv H₂).symm
        ((HeytingSpectrum.comap φ).comapHeytingHom (HeytingSpectrum.clopenUpperSetEquiv H₁ a)) =
      φ a
    rw [HeytingSpectrum.comapHeytingHom_comap_clopenUpperSetEquiv φ a, OrderIso.symm_apply_apply]
  right_inv f := by
    apply Subtype.ext
    funext P
    ext a
    change a ∈ HeytingSpectrum.comap _ P ↔ a ∈ f.1 P
    rw [HeytingSpectrum.mem_comap_iff]
    change (HeytingSpectrum.clopenUpperSetEquiv H₂).symm
        (((esakiaHomEquivContinuousBoundedPMorphism _ _).symm f).comapHeytingHom
          (HeytingSpectrum.clopenUpperSetEquiv H₁ a)) ∈ P ↔ a ∈ f.1 P
    rw [← HeytingSpectrum.mem_clopenUpperSetEquiv_iff, OrderIso.apply_symm_apply]
    rfl

/-- Evaluation of `heytingHomEquivSpectrumBoundedPMorphism` on `φ : HeytingHom H₁ H₂`. -/
@[simp, grind =] theorem heytingHomEquivSpectrumBoundedPMorphism_apply {H₁ H₂ : Type*}
    [HeytingAlgebra H₁] [HeytingAlgebra H₂] (φ : HeytingHom H₁ H₂) (P : HeytingSpectrum H₂) :
    (heytingHomEquivSpectrumBoundedPMorphism H₁ H₂ φ).1 P = HeytingSpectrum.comap φ P := by rfl

section CategoricalDuality

universe u

open CategoryTheory

/-- Complete contravariant morphism duality between Heyting algebras and Esakia spaces (reusing
canonical `EsakiaCat`, `esakiaDuality`, and `EsakiaHom` injective–surjective duality):
(i) continuous monotone maps `f : X →Co Y` induce Heyting homomorphisms iff they are bounded
p-morphisms, (ii) bijections of `EsakiaHom X Y` and `HeytingHom (ClopenUpperSet Y)
(ClopenUpperSet X)` with continuous bounded p-morphisms, (iii) spectral arrow bijection
`HeytingHom H₁ H₂ ≃ {f : HeytingSpectrum H₂ → HeytingSpectrum H₁ //
Continuous f ∧ IsBoundedPMorphism f}`, (iv) injective–surjective duality, and
(v) categorical equivalence `HeytAlg.{u}ᵒᵖ ≌ EsakiaCat.{u}`. -/
theorem heytingHom_iff_esakiaBoundedPMorphism_dual
    (X Y : Type u) [PartialOrder X] [TopologicalSpace X] [CompactSpace X] [EsakiaSpace X]
    [PartialOrder Y] [TopologicalSpace Y] [CompactSpace Y] [EsakiaSpace Y]
    (H₁ H₂ : Type u) [HeytingAlgebra H₁] [HeytingAlgebra H₂] :
    (∀ f : X →Co Y,
      IsBoundedPMorphism f ↔
        ∃ φ : HeytingHom (ClopenUpperSet Y) (ClopenUpperSet X),
          ∀ U : ClopenUpperSet Y, φ U = ClopenUpperSet.comap f U) ∧
    Nonempty (EsakiaHom X Y ≃ {f : X → Y // Continuous f ∧ IsBoundedPMorphism f}) ∧
    Nonempty (HeytingHom (ClopenUpperSet Y) (ClopenUpperSet X) ≃
      {f : X → Y // Continuous f ∧ IsBoundedPMorphism f}) ∧
    Nonempty (HeytingHom H₁ H₂ ≃
      {f : HeytingSpectrum H₂ → HeytingSpectrum H₁ // Continuous f ∧ IsBoundedPMorphism f}) ∧
    (∀ f : EsakiaHom X Y,
      (Function.Injective f ↔ Function.Surjective f.comapHeytingHom) ∧
      (Function.Surjective f ↔ Function.Injective f.comapHeytingHom)) ∧
    Nonempty (HeytAlg.{u}ᵒᵖ ≌ EsakiaCat.{u}) :=
  ⟨comap_lifts_to_heytingHom_iff_isBoundedPMorphism,
    ⟨esakiaHomEquivContinuousBoundedPMorphism X Y⟩,
    ⟨heytingHomEquivContinuousBoundedPMorphism X Y⟩,
    ⟨heytingHomEquivSpectrumBoundedPMorphism H₁ H₂⟩,
    fun f ↦ ⟨(EsakiaHom.surjective_comapHeytingHom_iff_injective f).symm,
      (EsakiaHom.injective_comapHeytingHom_iff_surjective f).symm⟩,
    ⟨esakiaDuality.{u}⟩⟩

end CategoricalDuality

end BoundedPMorphisms

/-! ### Section 4: Rooted Esakia cones, subdirect irreducibility, and finite poset duality -/

section RootedConesAndFiniteDuality

/-- A *rooted Esakia cone* is an Esakia space `X` that is strongly rooted in the sense of
`EsakiaSpace.IsStronglyRooted X` (possessing an isolated least element `r`). -/
def IsRootedEsakiaCone (X : Type*) [PartialOrder X] [TopologicalSpace X] : Prop :=
  IsEsakiaSpace X ∧ EsakiaSpace.IsStronglyRooted X

/-- Definitional unfolding of `IsRootedEsakiaCone`. -/
theorem isRootedEsakiaCone_def (X : Type*) [PartialOrder X] [TopologicalSpace X] :
    IsRootedEsakiaCone X = (IsEsakiaSpace X ∧ EsakiaSpace.IsStronglyRooted X) := by rfl

/-- Characterization of `IsRootedEsakiaCone` via explicit isolated least element. -/
theorem isRootedEsakiaCone_iff (X : Type*) [PartialOrder X]
    [TopologicalSpace X] :
    IsRootedEsakiaCone X ↔
      IsEsakiaSpace X ∧ ∃ r : X, (∀ x : X, r ≤ x) ∧ IsOpen ({r} : Set X) := Iff.rfl

/-- Every rooted Esakia cone is an Esakia space. -/
theorem IsRootedEsakiaCone.isEsakiaSpace {X : Type*} [PartialOrder X] [TopologicalSpace X]
    (hX : IsRootedEsakiaCone X) : IsEsakiaSpace X := hX.1

/-- Every rooted Esakia cone is strongly rooted. -/
theorem IsRootedEsakiaCone.isStronglyRooted {X : Type*} [PartialOrder X] [TopologicalSpace X]
    (hX : IsRootedEsakiaCone X) : EsakiaSpace.IsStronglyRooted X := hX.2

/-- `IsRootedEsakiaCone X` is equivalent to `IsEsakiaSpace X ∧ EsakiaSpace.IsStronglyRooted X`. -/
theorem isRootedEsakiaCone_iff_stronglyRooted (X : Type*) [PartialOrder X] [TopologicalSpace X] :
    IsRootedEsakiaCone X ↔ IsEsakiaSpace X ∧ EsakiaSpace.IsStronglyRooted X := Iff.rfl

/-- Duality between subdirect irreducibility and rooted Esakia cones (spatial form): for any
compact Esakia space `X`, `ClopenUpperSet X` is subdirectly irreducible if and only if `X` is a
rooted Esakia cone. -/
theorem isSubdirectlyIrreducible_clopenUpperSet_iff_rooted_esakia (X : Type*) [PartialOrder X]
    [TopologicalSpace X] [CompactSpace X] [EsakiaSpace X] :
    HeytingAlgebra.IsSubdirectlyIrreducible (ClopenUpperSet X) ↔ IsRootedEsakiaCone X := by
  rw [isRootedEsakiaCone_iff_stronglyRooted,
    ← EsakiaSpace.isStronglyRooted_iff_isSubdirectlyIrreducible X]
  exact ⟨fun h ↦ ⟨(isEsakiaSpace_iff_compact_esakiaSpace X).mpr ⟨inferInstance, inferInstance⟩, h⟩,
    fun h ↦ h.2⟩

/-- Duality between subdirect irreducibility and rooted Esakia cones (algebraic form): a Heyting
algebra `H` is subdirectly irreducible if and only if `HeytingSpectrum H` is a rooted Esakia
cone. -/
theorem isSubdirectlyIrreducible_heyting_iff_rooted_esakia (H : Type*) [HeytingAlgebra H] :
    HeytingAlgebra.IsSubdirectlyIrreducible H ↔ IsRootedEsakiaCone (HeytingSpectrum H) := by
  rw [HeytingAlgebra.isSubdirectlyIrreducible_iff_isStronglyRooted_spectrum H,
    isRootedEsakiaCone_iff_stronglyRooted]
  exact ⟨fun h ↦ ⟨isEsakiaSpace_heytingSpectrum H, h⟩, fun h ↦ h.2⟩

/-- Every finite Priestley space carries the discrete topology. -/
theorem discreteTopology_of_finite_priestley {X : Type*} [PartialOrder X] [TopologicalSpace X]
    [Finite X] (hX : PriestleySpace X) :
    DiscreteTopology X :=
  let _ := hX
  inferInstance

/-- The prime filter spectrum `HeytingSpectrum H` of any finite Heyting algebra `H` is finite. -/
theorem finite_heytingSpectrum (H : Type*) [HeytingAlgebra H] [Finite H] :
    Finite (HeytingSpectrum H) :=
  Finite.of_injective (HeytingSpectrum.indicator (H := H)) HeytingSpectrum.indicator_injective

/-- For any discrete preordered space `X`, `ClopenUpperSet X` is order-isomorphic to
`OrderDual (UpperSet X)` (upper sets ordered by inclusion `⊆`, matching Mathlib's
reverse-inclusion order on `UpperSet`). -/
def finitePosetClopenUpperSetOrderIso (X : Type*) [Preorder X] [TopologicalSpace X]
    [DiscreteTopology X] :
    ClopenUpperSet X ≃o OrderDual (UpperSet X) where
  toFun U := OrderDual.toDual ⟨(U : Set X), U.upper⟩
  invFun S :=
    ClopenUpperSet.ofIsClopen ((OrderDual.ofDual S : UpperSet X) : Set X)
      (isClopen_discrete _) (OrderDual.ofDual S : UpperSet X).upper'
  left_inv U := by ext x; rfl
  right_inv S := OrderDual.ofDual.injective (by ext x; rfl)
  map_rel_iff' := Iff.rfl

/-- Membership characterization for `finitePosetClopenUpperSetOrderIso`. -/
@[simp, grind =] theorem mem_finitePosetClopenUpperSetOrderIso_iff {X : Type*}
    [Preorder X] [TopologicalSpace X] [DiscreteTopology X] (U : ClopenUpperSet X) (x : X) :
    x ∈ (OrderDual.ofDual (finitePosetClopenUpperSetOrderIso X U) : UpperSet X) ↔
      x ∈ U := by rfl

/-- Finite Birkhoff–Esakia representation (algebraic side): every finite Heyting algebra `H` is
order-isomorphic (hence Heyting-isomorphic) to `OrderDual (UpperSet (HeytingSpectrum H))`. -/
noncomputable def finiteHeytingUpperSetOrderIso (H : Type*) [HeytingAlgebra H]
    [Finite H] :
    H ≃o OrderDual (UpperSet (HeytingSpectrum H)) :=
  have : Finite (HeytingSpectrum H) := finite_heytingSpectrum H
  have : DiscreteTopology (HeytingSpectrum H) :=
    discreteTopology_of_finite_priestley (isEsakiaSpace_heytingSpectrum H).priestleySpace
  (HeytingSpectrum.clopenUpperSetEquiv H).trans
    (finitePosetClopenUpperSetOrderIso (HeytingSpectrum H))

/-- Membership characterization for `finiteHeytingUpperSetOrderIso`. -/
@[simp, grind =] theorem mem_finiteHeytingUpperSetOrderIso_iff {H : Type*}
    [HeytingAlgebra H] [Finite H] (a : H) (P : HeytingSpectrum H) :
    P ∈ (OrderDual.ofDual (finiteHeytingUpperSetOrderIso H a) :
      UpperSet (HeytingSpectrum H)) ↔ a ∈ P := by rfl

/-- `finiteHeytingUpperSetOrderIso` preserves Heyting implication. -/
theorem finiteHeytingUpperSetOrderIso_map_himp {H : Type*} [HeytingAlgebra H]
    [Finite H] (a b : H) :
    finiteHeytingUpperSetOrderIso H (a ⇨ b) =
      finiteHeytingUpperSetOrderIso H a ⇨
        finiteHeytingUpperSetOrderIso H b :=
  map_himp (finiteHeytingUpperSetOrderIso H) a b

private noncomputable def heytingSpectrumOrderIsoOfOrderIso {A B : Type*} [HeytingAlgebra A]
    [HeytingAlgebra B] (e : A ≃o B) : HeytingSpectrum A ≃o HeytingSpectrum B where
  toFun P := HeytingSpectrum.comap (e.symm : HeytingHom B A) P
  invFun Q := HeytingSpectrum.comap (e : HeytingHom A B) Q
  left_inv P := by
    ext a
    simp only [HeytingSpectrum.mem_comap_iff]
    change e.symm (e a) ∈ P ↔ a ∈ P
    rw [e.symm_apply_apply]
  right_inv Q := by
    ext b
    simp only [HeytingSpectrum.mem_comap_iff]
    change e (e.symm b) ∈ Q ↔ b ∈ Q
    rw [e.apply_symm_apply]
  map_rel_iff' := by
    intro P₁ P₂
    refine ⟨fun h a ha ↦ ?_, fun h b hb ↦ h hb⟩
    have := @h (e a) (by change e.symm (e a) ∈ P₁; rwa [e.symm_apply_apply])
    change e.symm (e a) ∈ P₂ at this
    rwa [e.symm_apply_apply] at this

/-- Finite Birkhoff–Esakia representation (poset side): every finite partially ordered set `P` is
order-isomorphic to `HeytingSpectrum (OrderDual (UpperSet P))`. -/
noncomputable def finitePosetSpectrumUpperSetOrderIso (P : Type*) [PartialOrder P] [Finite P] :
    P ≃o HeytingSpectrum (OrderDual (UpperSet P)) :=
  let _ : TopologicalSpace P := ⊥
  have : DiscreteTopology P := ⟨rfl⟩
  have : CompactSpace P := Finite.compactSpace
  (EsakiaSpace.evalOrderIso P).trans
    (heytingSpectrumOrderIsoOfOrderIso (finitePosetClopenUpperSetOrderIso P))

/-- Membership characterization for `finitePosetSpectrumUpperSetOrderIso`. -/
@[simp, grind =] theorem mem_finitePosetSpectrumUpperSetOrderIso_iff {P : Type*}
    [PartialOrder P] [Finite P] (x : P) (U : OrderDual (UpperSet P)) :
    U ∈ finitePosetSpectrumUpperSetOrderIso P x ↔ x ∈ (OrderDual.ofDual U : UpperSet P) := by rfl

/-- Sharpness of `IsRootedEsakiaCone`: there exists an Esakia space possessing a least element
`r` whose singleton `{r}` is not open (so the space is not a rooted Esakia cone). -/
theorem exists_rooted_isEsakiaSpace_not_isRootedEsakiaCone :
    ∃ (X : Type) (_ : PartialOrder X) (_ : TopologicalSpace X),
      IsEsakiaSpace X ∧ (∃ r : X, ∀ x : X, r ≤ x) ∧ ¬ IsRootedEsakiaCone X := by
  obtain ⟨X, hP, hT, hC, hE, _, hroot, hnsr⟩ :=
    EsakiaSpace.exists_nontrivial_rooted_not_isStronglyRooted
  exact ⟨X, hP, hT, (isEsakiaSpace_iff_compact_esakiaSpace X).mpr ⟨hC, hE⟩, hroot,
    fun hcone ↦ hnsr hcone.isStronglyRooted⟩

-- Sanity check (1): `Fin 3` is a discrete Esakia space, subdirectly irreducible non-Boolean
-- Heyting algebra, with rooted cone spectrum and `Fin 3 ≃o OrderDual (UpperSet (Spec (Fin 3)))`.
example :
    IsEsakiaSpace (Fin 3) ∧
      HeytingAlgebra.IsSubdirectlyIrreducible (Fin 3) ∧
      IsRootedEsakiaCone (HeytingSpectrum (Fin 3)) ∧
      Nonempty (Fin 3 ≃o OrderDual (UpperSet (HeytingSpectrum (Fin 3)))) ∧
      ((1 : Fin 3)ᶜᶜ = (2 : Fin 3) ∧ (1 : Fin 3)ᶜᶜ ≠ (1 : Fin 3)) := by
  have hsi : HeytingAlgebra.IsSubdirectlyIrreducible (Fin 3) := by
    rw [HeytingAlgebra.isSubdirectlyIrreducible_iff]
    refine ⟨(1 : Fin 3), by decide, fun x hx ↦ ?_⟩
    fin_cases x
    · decide
    · decide
    · exact absurd hx (by decide)
  have hcc : (1 : Fin 3)ᶜᶜ = (2 : Fin 3) ∧ (1 : Fin 3)ᶜᶜ ≠ (1 : Fin 3) := by
    have h1 : (1 : Fin 3)ᶜ = (0 : Fin 3) := by
      have hinf : (1 : Fin 3) ⊓ (1 : Fin 3)ᶜ = 0 := inf_compl_eq_bot
      rcases min_choice (1 : Fin 3) (1 : Fin 3)ᶜ with h | h
      · exact absurd (h.symm.trans hinf) (by decide)
      · exact h.symm.trans hinf
    have h0 : (0 : Fin 3)ᶜ = (2 : Fin 3) := compl_bot
    rw [h1, h0]
    exact ⟨rfl, by decide⟩
  exact ⟨isEsakiaSpace_finite_discrete (Fin 3), hsi,
    (isSubdirectlyIrreducible_heyting_iff_rooted_esakia (Fin 3)).mp hsi,
    ⟨finiteHeytingUpperSetOrderIso (Fin 3)⟩, hcc⟩

-- Sanity check (2): `Bool × Bool` is not subdirectly irreducible and its spectrum is not rooted.
example :
    ¬ HeytingAlgebra.IsSubdirectlyIrreducible (Bool × Bool) ∧
      ¬ IsRootedEsakiaCone (HeytingSpectrum (Bool × Bool)) := by
  have hnsi : ¬ HeytingAlgebra.IsSubdirectlyIrreducible (Bool × Bool) :=
    HeytingAlgebra.not_isSubdirectlyIrreducible_bool_prod
  exact ⟨hnsi, fun hcone ↦
    hnsi ((isSubdirectlyIrreducible_heyting_iff_rooted_esakia (Bool × Bool)).mpr hcone)⟩

end RootedConesAndFiniteDuality

end PaperLib.Order.Heyting
