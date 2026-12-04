module

public import PaperLib.Topology.TopologicalSpace.Bases.BundledOpens
public import PaperLib.Topology.TopologicalSpace.Bases.MultiplicativeBasis
public import TauCeti.CategoryTheory.Sites.TopologicalBasis

/-!
# Bundled Multiplicative Open Bases and Basis Coverages

This module develops the theory of bundled multiplicative open bases
(`PaperLib.TopologicalSpace.Opens.IsMultiplicativeBasis`), defined as a transparent compatibility
alias applying the canonical unbundled predicate `PaperLib.TopologicalSpace.IsMultiplicativeBasis`
to the image of underlying open subsets `((↑) : Opens X → Set X) '' B` (matching Mathlib's
`TopologicalSpace.Opens.IsBasis`). We characterize bundled multiplicative open bases internally in
the frame `TopologicalSpace.Opens X` via `Opens.IsBasis` and finite-meet stability (`⊤`, `⊥`, and
binary infima `U ⊓ V`), establish the two-way equivalence with
`PaperLib.TopologicalSpace.IsMultiplicativeBasis`, prove invariance under homeomorphisms
(`Homeomorph.opensCongr` and `Opens.comap`), pullbacks along inducing continuous maps, and binary
Cartesian products, exhibit proper positive and binary-meet-closed negative witnesses on Alexandrov
lower-set spaces (`Topology.WithLowerSet`), and connect bundled multiplicative open bases to
`TauCeti` basis coverages, sheaf descent criteria, and strict non-shrinking pullback stability of
basis covers along basis inclusions.

## Main declarations

* `PaperLib.TopologicalSpace.Opens.IsMultiplicativeBasis` and
  `PaperLib.TopologicalSpace.Opens.isMultiplicativeBasis_iff`: transparent compatibility alias
  wrapping `PaperLib.TopologicalSpace.IsMultiplicativeBasis (((↑) : Opens X → Set X) '' B)` and its
  internal frame characterization (`Opens.IsBasis`, `⊤ ∈ B`, `⊥ ∈ B`, and closure under `U ⊓ V`),
  together with projections `PaperLib.TopologicalSpace.Opens.IsMultiplicativeBasis.isBasis`,
  `PaperLib.TopologicalSpace.Opens.IsMultiplicativeBasis.top_mem`,
  `PaperLib.TopologicalSpace.Opens.IsMultiplicativeBasis.bot_mem`,
  `PaperLib.TopologicalSpace.Opens.IsMultiplicativeBasis.inf_mem`, finite-meet closure
  `PaperLib.TopologicalSpace.Opens.IsMultiplicativeBasis.finset_inf_mem`, and universal witness
  `PaperLib.TopologicalSpace.Opens.isMultiplicativeBasis_univ`.
* `PaperLib.TopologicalSpace.Opens.isMultiplicativeBasis_coe_image_iff`,
  `PaperLib.TopologicalSpace.IsMultiplicativeBasis.opens`, and
  `PaperLib.TopologicalSpace.isMultiplicativeBasis_iff_opens`: unbundled-to-bundled equivalence
  between `PaperLib.TopologicalSpace.IsMultiplicativeBasis` and
  `PaperLib.TopologicalSpace.Opens.IsMultiplicativeBasis`.
* `PaperLib.TopologicalSpace.Opens.IsMultiplicativeBasis.comap_image_of_isInducing`,
  `PaperLib.Homeomorph.isMultiplicativeBasis_opensCongr_image`,
  `PaperLib.Homeomorph.isMultiplicativeBasis_opensCongr_image_iff`,
  `PaperLib.Homeomorph.isMultiplicativeBasis_comap_image`,
  `PaperLib.Homeomorph.isMultiplicativeBasis_comap_image_iff`, and
  `PaperLib.TopologicalSpace.Opens.IsMultiplicativeBasis.prod`: functoriality along inducing
  continuous maps, homeomorphisms, and binary Cartesian products.
* `PaperLib.TopologicalSpace.Opens.isMultiplicativeBasis_withLowerSet_insert_range_Iic`,
  `PaperLib.TopologicalSpace.Opens.withLowerSet_insert_range_Iic_prod_nat_ne_univ`,
  `PaperLib.TopologicalSpace.Opens.exists_nontrivial_isMultiplicativeBasis`,
  `PaperLib.TopologicalSpace.Opens.not_isMultiplicativeBasis_pair_bot_top_withLowerSet_nat`, and
  `PaperLib.TopologicalSpace.Opens.exists_nontrivial_not_isMultiplicativeBasis`: positive
  proper-basis and negative binary-meet-closed witnesses on `Topology.WithLowerSet`.
* `PaperLib.TopologicalSpace.Opens.IsMultiplicativeBasis.basisCoverage_toGrothendieck`,
  `PaperLib.TopologicalSpace.Opens.IsMultiplicativeBasis.isSheaf_iff_isSheafFor_basisCoverage`,
  `PaperLib.TopologicalSpace.Opens.IsMultiplicativeBasis.isSheaf_iff_isSheafFor_basisCoverage_comp`,
  `PaperLib.TopologicalSpace.Opens.basisPullbackPresieve`,
  `PaperLib.TopologicalSpace.Opens.basisPullbackPresieve_def`,
  `PaperLib.TopologicalSpace.Opens.mem_basisPullbackPresieve_iff`, and
  `PaperLib.TopologicalSpace.Opens.IsMultiplicativeBasis.isBasisCover_basisPullbackPresieve`:
  Grothendieck topology generation, sheaf criteria, and strict pullback stability of basis covers.
-/

public section

open TopologicalSpace

namespace PaperLib.TopologicalSpace

namespace Opens

open _root_.TopologicalSpace.Opens

section Core

variable {X : Type*} [TopologicalSpace X]

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- A collection `B` of bundled open subsets of a topological space `X` is a bundled multiplicative
open basis if its image `((↑) : Opens X → Set X) '' B` of underlying subsets is a multiplicative
topological basis (`PaperLib.TopologicalSpace.IsMultiplicativeBasis`). Equivalently, `B` is a basis
in `Opens X`, contains `⊤` and `⊥`, and is closed under binary meets `U ⊓ V`. -/
abbrev IsMultiplicativeBasis (B : Set (Opens X)) : Prop :=
  PaperLib.TopologicalSpace.IsMultiplicativeBasis (((↑) : Opens X → Set X) '' B)

/-- Unfolding characterization of `PaperLib.TopologicalSpace.Opens.IsMultiplicativeBasis` in terms
of `Opens.IsBasis`, `⊤`, `⊥`, and binary meets `U ⊓ V`. -/
lemma isMultiplicativeBasis_iff {B : Set (Opens X)} :
    IsMultiplicativeBasis B ↔
      IsBasis B ∧ ⊤ ∈ B ∧ ⊥ ∈ B ∧ ∀ ⦃U : Opens X⦄, U ∈ B → ∀ ⦃V : Opens X⦄, V ∈ B → U ⊓ V ∈ B := by
  rw [IsMultiplicativeBasis, PaperLib.TopologicalSpace.isMultiplicativeBasis_iff]
  refine and_congr_right' ?_
  have htop : (Set.univ : Set X) ∈ ((↑) : Opens X → Set X) '' B ↔ (⊤ : Opens X) ∈ B :=
    ⟨by rintro ⟨U, hU, hcoe⟩; exact ext (hcoe.trans coe_top.symm) ▸ hU,
      fun h ↦ ⟨⊤, h, coe_top⟩⟩
  have hbot : (∅ : Set X) ∈ ((↑) : Opens X → Set X) '' B ↔ (⊥ : Opens X) ∈ B :=
    ⟨by rintro ⟨U, hU, hcoe⟩; exact ext (hcoe.trans coe_bot.symm) ▸ hU,
      fun h ↦ ⟨⊥, h, coe_bot⟩⟩
  rw [htop, hbot]
  refine and_congr_right' (and_congr_right' ⟨?_, ?_⟩)
  · intro hint U hU V hV
    obtain ⟨W, hW, hcoe⟩ := hint ⟨U, hU, rfl⟩ ⟨V, hV, rfl⟩
    have hWUV : W = U ⊓ V := ext (hcoe.trans (coe_inf U V).symm)
    exact hWUV ▸ hW
  · rintro hinf _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩
    exact ⟨U ⊓ V, hinf hU hV, coe_inf U V⟩

/-- Every bundled multiplicative open basis is a basis in `Opens X`. -/
lemma IsMultiplicativeBasis.isBasis {B : Set (Opens X)} (hB : IsMultiplicativeBasis B) :
    IsBasis B :=
  hB.isTopologicalBasis

/-- Every bundled multiplicative open basis contains the top open subset `⊤`. -/
lemma IsMultiplicativeBasis.top_mem {B : Set (Opens X)} (hB : IsMultiplicativeBasis B) :
    ⊤ ∈ B :=
  (isMultiplicativeBasis_iff.mp hB).2.1

/-- Every bundled multiplicative open basis contains the bottom open subset `⊥`. -/
lemma IsMultiplicativeBasis.bot_mem {B : Set (Opens X)} (hB : IsMultiplicativeBasis B) :
    ⊥ ∈ B :=
  (isMultiplicativeBasis_iff.mp hB).2.2.1

/-- Every bundled multiplicative open basis is closed under binary meets `U ⊓ V`. -/
lemma IsMultiplicativeBasis.inf_mem {B : Set (Opens X)} (hB : IsMultiplicativeBasis B)
    {U V : Opens X} (hU : U ∈ B) (hV : V ∈ B) : U ⊓ V ∈ B :=
  (isMultiplicativeBasis_iff.mp hB).2.2.2 hU hV

/-- Every bundled multiplicative open basis is closed under `Finset`-indexed meets in `Opens X`. -/
lemma IsMultiplicativeBasis.finset_inf_mem {ι : Type*} {B : Set (Opens X)}
    (hB : IsMultiplicativeBasis B) (s : Finset ι) (U : ι → Opens X) (hU : ∀ i ∈ s, U i ∈ B) :
    s.inf U ∈ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.inf_empty] using hB.top_mem
  | insert a s _ ih =>
    rw [Finset.inf_insert]
    exact hB.inf_mem (hU a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hU i (Finset.mem_insert_of_mem hi))

variable (X) in
/-- The collection `Set.univ` of all bundled open subsets of `X` is a bundled multiplicative open
basis. -/
theorem isMultiplicativeBasis_univ : IsMultiplicativeBasis (Set.univ : Set (Opens X)) :=
  isMultiplicativeBasis_iff.mpr
    ⟨isBasis_iff_nbhd.mpr fun {U _} hx ↦ ⟨U, Set.mem_univ U, hx, le_rfl⟩,
      Set.mem_univ ⊤, Set.mem_univ ⊥, fun _ _ _ _ ↦ Set.mem_univ _⟩

/-- A collection `B` of bundled open subsets of `X` has underlying carrier family forming a
multiplicative topological basis if and only if `B` is a bundled multiplicative open basis. -/
theorem isMultiplicativeBasis_coe_image_iff {B : Set (Opens X)} :
    PaperLib.TopologicalSpace.IsMultiplicativeBasis (((↑) : Opens X → Set X) '' B) ↔
      IsMultiplicativeBasis B :=
  Iff.rfl

end Core

end Opens

section UnbundledEquivalence

variable {X : Type*} [TopologicalSpace X]

private lemma coe_image_setOf_mem_of_isOpen {S : Set (Set X)} (hopen : ∀ s ∈ S, IsOpen s) :
    ((↑) : Opens X → Set X) '' {U : Opens X | (U : Set X) ∈ S} = S := by
  ext s
  exact ⟨by rintro ⟨U, hU, rfl⟩; exact hU, fun hs ↦ ⟨⟨s, hopen s hs⟩, hs, rfl⟩⟩

/-- A family `S` of subsets of `X` is a multiplicative topological basis if and only if every
member of `S` is open and the bundled open sets with carrier in `S` form a bundled multiplicative
open basis. -/
theorem isMultiplicativeBasis_iff_opens {S : Set (Set X)} :
    IsMultiplicativeBasis S ↔
      (∀ s ∈ S, IsOpen s) ∧ Opens.IsMultiplicativeBasis {U : Opens X | (U : Set X) ∈ S} := by
  refine ⟨fun hS ↦ ?_, fun ⟨hopen, hB⟩ ↦ ?_⟩
  · have hopen : ∀ s ∈ S, IsOpen s := fun _ hs ↦ hS.isOpen hs
    exact ⟨hopen, Opens.isMultiplicativeBasis_coe_image_iff.mp
      ((coe_image_setOf_mem_of_isOpen hopen).symm ▸ hS)⟩
  · exact coe_image_setOf_mem_of_isOpen hopen ▸ Opens.isMultiplicativeBasis_coe_image_iff.mpr hB

/-- Every multiplicative topological basis `S` of `X` induces a bundled multiplicative open basis
consisting of the bundled open sets whose carrier belongs to `S`. -/
theorem IsMultiplicativeBasis.opens {S : Set (Set X)} (hS : IsMultiplicativeBasis S) :
    Opens.IsMultiplicativeBasis {U : Opens X | (U : Set X) ∈ S} :=
  (isMultiplicativeBasis_iff_opens.mp hS).2

end UnbundledEquivalence

namespace Opens

open _root_.TopologicalSpace.Opens

section Functoriality

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Pulling back a bundled multiplicative open basis along an inducing continuous map yields a
bundled multiplicative open basis on the domain. -/
theorem IsMultiplicativeBasis.comap_image_of_isInducing {B : Set (Opens Y)}
    (hB : IsMultiplicativeBasis B) (f : C(X, Y)) (hf : Topology.IsInducing f) :
    IsMultiplicativeBasis (Opens.comap f '' B) := by
  rw [isMultiplicativeBasis_iff]
  refine ⟨PaperLib.TopologicalSpace.Opens.IsBasis.comap_image_of_isInducing hB.isBasis f hf,
    ⟨⊤, hB.top_mem, ext Set.preimage_univ⟩,
    ⟨⊥, hB.bot_mem, ext Set.preimage_empty⟩, ?_⟩
  rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩
  exact ⟨U ⊓ V, hB.inf_mem hU hV, ext Set.preimage_inter⟩

/-- Pairwise Cartesian products `U ×ˢ V` of members of bundled multiplicative open bases on `X` and
`Y` form a bundled multiplicative open basis on `X × Y`. -/
protected theorem IsMultiplicativeBasis.prod {B₁ : Set (Opens X)} {B₂ : Set (Opens Y)}
    (h₁ : IsMultiplicativeBasis B₁) (h₂ : IsMultiplicativeBasis B₂) :
    IsMultiplicativeBasis (Set.image2 (· ×ˢ ·) B₁ B₂) := by
  rw [isMultiplicativeBasis_iff]
  refine ⟨PaperLib.TopologicalSpace.Opens.IsBasis.prod h₁.isBasis h₂.isBasis,
    ⟨⊤, h₁.top_mem, ⊤, h₂.top_mem, top_prod_top⟩,
    ⟨⊥, h₁.bot_mem, ⊥, h₂.bot_mem, bot_prod ⊥⟩, ?_⟩
  rintro _ ⟨U₁, hU₁, V₁, hV₁, rfl⟩ _ ⟨U₂, hU₂, V₂, hV₂, rfl⟩
  exact ⟨U₁ ⊓ U₂, h₁.inf_mem hU₁ hU₂, V₁ ⊓ V₂, h₂.inf_mem hV₁ hV₂,
    (prod_inf_prod U₁ U₂ V₁ V₂).symm⟩

end Functoriality

end Opens

end PaperLib.TopologicalSpace

namespace PaperLib.Homeomorph

section OpenBasisTransport

open _root_.TopologicalSpace.Opens

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism transports a bundled multiplicative open basis from `X` to `Y` via
`Homeomorph.opensCongr`. -/
theorem isMultiplicativeBasis_opensCongr_image (e : X ≃ₜ Y)
    {B : Set (Opens X)} (hB : PaperLib.TopologicalSpace.Opens.IsMultiplicativeBasis B) :
    PaperLib.TopologicalSpace.Opens.IsMultiplicativeBasis (e.opensCongr '' B) := by
  rw [Homeomorph.opensCongr_apply]
  exact hB.comap_image_of_isInducing (e.symm : C(Y, X)) e.symm.isInducing

/-- Transporting a family of bundled open sets along `Homeomorph.opensCongr` preserves and reflects
bundled multiplicative open bases. -/
theorem isMultiplicativeBasis_opensCongr_image_iff (e : X ≃ₜ Y)
    {B : Set (Opens X)} :
    PaperLib.TopologicalSpace.Opens.IsMultiplicativeBasis (e.opensCongr '' B) ↔
      PaperLib.TopologicalSpace.Opens.IsMultiplicativeBasis B := by
  refine ⟨fun h ↦ ?_, isMultiplicativeBasis_opensCongr_image e⟩
  have himg : e.symm.opensCongr '' (e.opensCongr '' B) = B := by
    rw [← e.opensCongr_symm, ← Set.image_comp]
    have hcomp : (⇑e.opensCongr.symm ∘ ⇑e.opensCongr) = id :=
      funext e.opensCongr.symm_apply_apply
    rw [hcomp]
    exact Set.image_id B
  exact himg ▸ isMultiplicativeBasis_opensCongr_image e.symm h

/-- Pulling back a bundled multiplicative open basis along a homeomorphism `e : X ≃ₜ Y` via
`Opens.comap` yields a bundled multiplicative open basis on `X`. -/
theorem isMultiplicativeBasis_comap_image (e : X ≃ₜ Y)
    {B : Set (Opens Y)} (hB : PaperLib.TopologicalSpace.Opens.IsMultiplicativeBasis B) :
    PaperLib.TopologicalSpace.Opens.IsMultiplicativeBasis (Opens.comap (e : C(X, Y)) '' B) :=
  hB.comap_image_of_isInducing (e : C(X, Y)) e.isInducing

/-- Pulling back a family of bundled open sets along a homeomorphism `e : X ≃ₜ Y` via
`Opens.comap` preserves and reflects bundled multiplicative open bases. -/
theorem isMultiplicativeBasis_comap_image_iff (e : X ≃ₜ Y)
    {B : Set (Opens Y)} :
    PaperLib.TopologicalSpace.Opens.IsMultiplicativeBasis (Opens.comap (e : C(X, Y)) '' B) ↔
      PaperLib.TopologicalSpace.Opens.IsMultiplicativeBasis B := by
  have heq : (⇑(Opens.comap (e : C(X, Y)))) = ⇑e.symm.opensCongr := by
    rw [Homeomorph.opensCongr_apply, Homeomorph.symm_symm]
  rw [heq]
  exact isMultiplicativeBasis_opensCongr_image_iff e.symm

end OpenBasisTransport

end PaperLib.Homeomorph

namespace PaperLib.TopologicalSpace

namespace Opens

open _root_.TopologicalSpace.Opens

section Witnesses

open _root_.Topology

/-- On any meet-semilattice `α` endowed with the Alexandrov lower-set topology
`Topology.WithLowerSet`, the bundled open sets whose carriers are `∅`, `Set.univ`, or principal
ideals `Set.Iic` form a bundled multiplicative open basis. -/
theorem isMultiplicativeBasis_withLowerSet_insert_range_Iic (α : Type*) [SemilatticeInf α] :
    IsMultiplicativeBasis
      {U : Opens (WithLowerSet α) |
        (U : Set (WithLowerSet α)) ∈
          insert (∅ : Set (WithLowerSet α))
            (insert Set.univ (Set.range fun a : α ↦ Set.Iic (WithLowerSet.toLowerSet a)))} :=
  (PaperLib.TopologicalSpace.isMultiplicativeBasis_withLowerSet_insert_range_Iic α).opens

/-- On `WithLowerSet (ℕ × ℕ)`, the bundled principal lower-set multiplicative basis is strictly
smaller than `Set.univ`. -/
theorem withLowerSet_insert_range_Iic_prod_nat_ne_univ :
    {U : Opens (WithLowerSet (ℕ × ℕ)) |
      (U : Set (WithLowerSet (ℕ × ℕ))) ∈
        insert (∅ : Set (WithLowerSet (ℕ × ℕ)))
          (insert Set.univ
            (Set.range fun p : ℕ × ℕ ↦ Set.Iic (WithLowerSet.toLowerSet p)))} ≠
      Set.univ := by
  intro h
  apply PaperLib.TopologicalSpace.insert_range_Iic_withLowerSet_prod_nat_ne_setOf_isOpen
  ext s
  refine ⟨fun hs ↦
    (PaperLib.TopologicalSpace.isMultiplicativeBasis_withLowerSet_insert_range_Iic
      (ℕ × ℕ)).isOpen hs,
    fun hs ↦ ?_⟩
  have hmem : (⟨s, hs⟩ : Opens (WithLowerSet (ℕ × ℕ))) ∈ (Set.univ : Set _) :=
    Set.mem_univ _
  rw [← h] at hmem
  exact hmem

/-- Positive non-vacuity witness: there exists a nontrivial topological space admitting a proper
bundled multiplicative open basis strictly smaller than `Set.univ`. -/
theorem exists_nontrivial_isMultiplicativeBasis :
    ∃ (X : Type) (t : TopologicalSpace X)
      (B : {S : Set (@Opens X t) // S ≠ Set.univ}),
      Nontrivial X ∧ @IsMultiplicativeBasis X t B.1 :=
  ⟨WithLowerSet (ℕ × ℕ), inferInstance,
    ⟨_, withLowerSet_insert_range_Iic_prod_nat_ne_univ⟩,
    ⟨⟨WithLowerSet.toLowerSet (0, 0), WithLowerSet.toLowerSet (1, 0),
      mt WithLowerSet.toLowerSet_inj.mp (by decide)⟩⟩,
    isMultiplicativeBasis_withLowerSet_insert_range_Iic (ℕ × ℕ)⟩

private lemma inf_mem_pair_bot_top (X : Type*) [TopologicalSpace X] {U V : Opens X}
    (hU : U ∈ ({⊥, ⊤} : Set (Opens X))) (hV : V ∈ ({⊥, ⊤} : Set (Opens X))) :
    U ⊓ V ∈ ({⊥, ⊤} : Set (Opens X)) := by
  rcases hU with rfl | rfl
  · simp only [bot_inf_eq, Set.mem_insert_iff, true_or]
  · simpa only [top_inf_eq] using hV

/-- On `WithLowerSet ℕ`, the two-element family `{⊥, ⊤}` contains `⊤` and `⊥` and is closed under
binary meets yet fails to be a bundled multiplicative open basis. -/
theorem not_isMultiplicativeBasis_pair_bot_top_withLowerSet_nat :
    ¬ IsMultiplicativeBasis ({⊥, ⊤} : Set (Opens (WithLowerSet ℕ))) := by
  rw [← isMultiplicativeBasis_coe_image_iff]
  have himg : ((↑) : Opens (WithLowerSet ℕ) → Set (WithLowerSet ℕ)) '' {⊥, ⊤} = {∅, Set.univ} := by
    rw [Set.image_pair, coe_bot, coe_top]
  rw [himg]
  exact PaperLib.TopologicalSpace.not_isMultiplicativeBasis_pair_empty_univ_withLowerSet_nat

/-- Non-tautology witness: there exists a nontrivial topological space and a binary-meet-closed
family of bundled open sets containing `⊤` and `⊥` that fails to be a bundled multiplicative open
basis. -/
theorem exists_nontrivial_not_isMultiplicativeBasis :
    ∃ (X : Type) (t : TopologicalSpace X)
      (B : {S : Set (@Opens X t) // (⊤ : @Opens X t) ∈ S ∧ (⊥ : @Opens X t) ∈ S ∧
        ∀ ⦃U : @Opens X t⦄, U ∈ S → ∀ ⦃V : @Opens X t⦄, V ∈ S → U ⊓ V ∈ S}),
      Nontrivial X ∧ ¬ @IsMultiplicativeBasis X t B.1 :=
  ⟨WithLowerSet ℕ, inferInstance,
    ⟨{⊥, ⊤}, Set.mem_insert_of_mem _ (Set.mem_singleton _), Set.mem_insert _ _,
      fun _ hU _ hV ↦ inf_mem_pair_bot_top _ hU hV⟩,
    ⟨⟨WithLowerSet.toLowerSet 0, WithLowerSet.toLowerSet 1,
      mt WithLowerSet.toLowerSet_inj.mp (by decide)⟩⟩,
    not_isMultiplicativeBasis_pair_bot_top_withLowerSet_nat⟩

end Witnesses

section Coverage

open CategoryTheory

universe u

variable {X : Type u} [TopologicalSpace X]

/-- For a bundled multiplicative open basis `B` on `X`, the induced basis coverage generates the
open-cover Grothendieck topology `Opens.grothendieckTopology X`. -/
theorem IsMultiplicativeBasis.basisCoverage_toGrothendieck {B : Set (Opens X)}
    (hB : IsMultiplicativeBasis B) :
    (TauCeti.TopologicalSpace.Opens.basisCoverage hB.isBasis).toGrothendieck =
      Opens.grothendieckTopology X :=
  TauCeti.TopologicalSpace.Opens.basisCoverage_toGrothendieck hB.isBasis

/-- A `Type`-valued presheaf on `Opens X` is a sheaf for `Opens.grothendieckTopology X` if and only
if it satisfies the sheaf condition for every `B`-basis cover with respect to a bundled
multiplicative open basis `B`. -/
theorem IsMultiplicativeBasis.isSheaf_iff_isSheafFor_basisCoverage {B : Set (Opens X)}
    (hB : IsMultiplicativeBasis B) (P : (Opens X)ᵒᵖ ⥤ Type*) :
    Presieve.IsSheaf (Opens.grothendieckTopology X) P ↔
      ∀ ⦃U : Opens X⦄ (R : Presieve U),
        TauCeti.TopologicalSpace.Opens.IsBasisCover B R → Presieve.IsSheafFor P R :=
  TauCeti.TopologicalSpace.Opens.isSheaf_iff_isSheafFor_basisCoverage hB.isBasis P

/-- A presheaf on `Opens X` valued in an arbitrary category `C` is a sheaf for
`Opens.grothendieckTopology X` if and only if for every object `E : C`, the `Type`-valued presheaf
`P ⋙ coyoneda.obj (op E)` satisfies the sheaf condition for every `B`-basis cover with respect to a
bundled multiplicative open basis `B`. -/
theorem IsMultiplicativeBasis.isSheaf_iff_isSheafFor_basisCoverage_comp {B : Set (Opens X)}
    (hB : IsMultiplicativeBasis B) {C : Type*} [Category C] (P : (Opens X)ᵒᵖ ⥤ C) :
    Presheaf.IsSheaf (Opens.grothendieckTopology X) P ↔
      ∀ (E : C) ⦃U : Opens X⦄ (R : Presieve U),
        TauCeti.TopologicalSpace.Opens.IsBasisCover B R →
          Presieve.IsSheafFor (P ⋙ coyoneda.obj (Opposite.op E)) R :=
  TauCeti.TopologicalSpace.Opens.isSheaf_iff_isSheafFor_basisCoverage_comp hB.isBasis P

/-- The intersected pullback presieve of a presieve `R` on `U : Opens X` along `W : Opens X`,
consisting of those inclusions `Z ⟶ W` of the form `V ⊓ W ⟶ W` for morphisms `f : V ⟶ U` in `R`. -/
@[expose] def basisPullbackPresieve {U : Opens X} (R : Presieve U) (W : Opens X) : Presieve W :=
  fun ⦃Z⦄ _ ↦ ∃ (V : Opens X) (f : V ⟶ U), R f ∧ Z = V ⊓ W

/-- Explicit formula for `PaperLib.TopologicalSpace.Opens.basisPullbackPresieve`. -/
theorem basisPullbackPresieve_def {U : Opens X} (R : Presieve U) (W : Opens X) :
    basisPullbackPresieve R W = fun ⦃Z⦄ _ ↦ ∃ (V : Opens X) (f : V ⟶ U), R f ∧ Z = V ⊓ W :=
  rfl

/-- Membership characterization for `PaperLib.TopologicalSpace.Opens.basisPullbackPresieve`. -/
@[grind =]
lemma mem_basisPullbackPresieve_iff {U W Z : Opens X} {R : Presieve U} (g : Z ⟶ W) :
    basisPullbackPresieve R W g ↔ ∃ (V : Opens X) (f : V ⟶ U), R f ∧ Z = V ⊓ W :=
  Iff.rfl

/-- For a bundled multiplicative open basis `B`, pulling back any `B`-basis cover `R` of `U` to a
basis member `W ∈ B` with `W ≤ U` via `basisPullbackPresieve R W` directly yields a `B`-basis cover
of `W` without shrinking. -/
theorem IsMultiplicativeBasis.isBasisCover_basisPullbackPresieve {B : Set (Opens X)}
    (hB : IsMultiplicativeBasis B) {U W : Opens X} (hW : W ∈ B) (hWU : W ≤ U)
    {R : Presieve U} (hR : TauCeti.TopologicalSpace.Opens.IsBasisCover B R) :
    TauCeti.TopologicalSpace.Opens.IsBasisCover B (basisPullbackPresieve R W) := by
  rw [TauCeti.TopologicalSpace.Opens.isBasisCover_iff]
  refine ⟨?_, fun x hxW ↦ ?_⟩
  · rintro _ _ ⟨V, f, hf, rfl⟩
    exact hB.inf_mem (hR.mem_basis hf) hW
  · obtain ⟨V, f, hf, hxV⟩ := hR.exists_mem (hWU hxW)
    exact ⟨V ⊓ W, homOfLE inf_le_right, ⟨V, f, hf, rfl⟩, ⟨hxV, hxW⟩⟩

end Coverage

end Opens

end PaperLib.TopologicalSpace

end
