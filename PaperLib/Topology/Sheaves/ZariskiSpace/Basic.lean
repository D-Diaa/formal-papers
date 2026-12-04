module

public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.NhdsKer
public import Mathlib.Topology.Sheaves.Stalks
public import TauCeti.Topology.Sheaves.Cohomology.Instances

import PaperLib.Topology.Sets.SpecializationClosure.Defs
import Mathlib.Topology.Sheaves.Abelian
import TauCeti.Algebra.Homology.Ext.Basic

/-!
# Zariski Topological Spaces and Point Generization Loci

This module defines Zariski topological spaces (`PaperLib.TopologicalSpace.IsZariskiSpace`), namely
Noetherian sober spaces (`NoetherianSpace`, `QuasiSober`, `T0Space`), develops their invariance
under homeomorphisms and inheritance by open and closed subspaces alongside the instance on
`PrimeSpectrum R` for any Noetherian commutative semiring `R`, studies the point generization
locus `PaperLib.TopologicalSpace.generizationLocus p`, and establishes Grothendieck's local
point-sheaf properties on `X_p := TopCat.of ↥(generizationLocus p)`:

1. Every open neighborhood of `p₀ := ⟨p, _⟩` in `X_p` equals `⊤` (`Unique (OpenNhds p₀)`).
2. Global sections `G(⊤)` of any sheaf `G` on `X_p` identify naturally with the stalk
   `G.presheaf.stalk p₀` (`PaperLib.TopologicalSpace.globalSectionsAddEquivStalk`).
3. The global sections functor `Sheaf.Γ` on `X_p` is exact (`PreservesFiniteColimits`), and
   sheaf cohomology vanishes in every positive degree (`Subsingleton (Sheaf.H G (i + 1))`).
4. Concrete `[Nontrivial]` positive, non-`$T_1$`, and axiom-independence witnesses on
   `PrimeSpectrum ℤ`, `ℝ`, `CofiniteTopology ℕ`, and the indiscrete two-point space.

## Main declarations

- `PaperLib.TopologicalSpace.IsZariskiSpace`, `PaperLib.TopologicalSpace.isZariskiSpace_def`,
  `PaperLib.TopologicalSpace.isZariskiSpace_iff`: Noetherian sober topological spaces.
- `PaperLib.Homeomorph.isZariskiSpace_iff`, `PaperLib.IsClosed.isZariskiSpace`,
  `PaperLib.IsOpen.isZariskiSpace`, `PaperLib.PrimeSpectrum.instIsZariskiSpace`: permanence under
  homeomorphisms, closed/open subspaces, and Noetherian prime spectra.
- `PaperLib.TopologicalSpace.generizationLocus`, `PaperLib.TopologicalSpace.generizationLocus_def`,
  `PaperLib.TopologicalSpace.generizationLocus_eq_nhdsKer`,
  `PaperLib.TopologicalSpace.mem_generizationLocus_iff`,
  `PaperLib.TopologicalSpace.mem_generizationLocus_iff_specializes`,
  `PaperLib.TopologicalSpace.mem_generizationLocus_self`,
  `PaperLib.TopologicalSpace.stableUnderGeneralization_generizationLocus`,
  `PaperLib.TopologicalSpace.isClosed_singleton_generizationLocus`: point generization loci.
- `PaperLib.TopologicalSpace.openNhds_eq_top_of_mem_generizationLocus`,
  `PaperLib.TopologicalSpace.instUniqueOpenNhdsGenerizationLocus`,
  `PaperLib.TopologicalSpace.isIso_germ_top_generizationLocus`,
  `PaperLib.TopologicalSpace.globalSectionsIsoStalk`,
  `PaperLib.TopologicalSpace.globalSectionsNatIsoStalk`,
  `PaperLib.TopologicalSpace.globalSectionsAddEquivStalk`,
  `PaperLib.TopologicalSpace.preservesFiniteColimits_gamma_generizationLocus`,
  `PaperLib.TopologicalSpace.subsingleton_sheafH_succ_generizationLocus`: focal-point neighborhood
  uniqueness, natural stalk identification of global sections, exactness of `Γ`, and positive-degree
  cohomology vanishing on `X_p`.
- `PaperLib.TopologicalSpace.exists_nontrivial_isZariskiSpace_not_t1Space`,
  `PaperLib.TopologicalSpace.exists_nontrivial_sober_not_isZariskiSpace`,
  `PaperLib.TopologicalSpace.exists_nontrivial_noetherian_t0_not_isZariskiSpace`,
  `PaperLib.TopologicalSpace.exists_nontrivial_noetherian_quasiSober_not_isZariskiSpace`:
  `[Nontrivial]` witnesses and independence of the three defining axioms.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite Set Topology _root_.TopologicalSpace

namespace PaperLib

namespace TopologicalSpace

/-! ### Zariski spaces and permanence properties -/

section IsZariskiSpace

/-- A topological space is a *Zariski space* if it is Noetherian, quasi-sober, and $T_0$
(equivalently, Noetherian and sober). -/
class IsZariskiSpace (X : Type*) [TopologicalSpace X] : Prop extends QuasiSober X, T0Space X where
  /-- Every ascending chain of open subsets stabilizes (Noetherian space). -/
  noetherianSpace : NoetherianSpace X := by infer_instance

attribute [instance] IsZariskiSpace.noetherianSpace

/-- Definitional characterization of `PaperLib.TopologicalSpace.IsZariskiSpace`. -/
theorem isZariskiSpace_def (X : Type*) [TopologicalSpace X] :
    IsZariskiSpace X ↔ NoetherianSpace X ∧ QuasiSober X ∧ T0Space X :=
  ⟨fun h ↦ ⟨h.noetherianSpace, h.toQuasiSober, h.toT0Space⟩,
    fun ⟨_, _, _⟩ ↦ { noetherianSpace := inferInstance }⟩

/-- A topological space is a Zariski space if and only if it is Noetherian, quasi-sober, and
$T_0$. -/
@[grind =]
theorem isZariskiSpace_iff (X : Type*) [TopologicalSpace X] :
    IsZariskiSpace X ↔ NoetherianSpace X ∧ QuasiSober X ∧ T0Space X :=
  isZariskiSpace_def X

end IsZariskiSpace

end TopologicalSpace

namespace Homeomorph

/-- Being a Zariski space is preserved and reflected by homeomorphisms. -/
theorem isZariskiSpace_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    TopologicalSpace.IsZariskiSpace X ↔ TopologicalSpace.IsZariskiSpace Y := by
  simp only [TopologicalSpace.isZariskiSpace_def]
  refine ⟨fun ⟨hN, _, _⟩ ↦ ⟨?_, ?_, ?_⟩, fun ⟨hN, _, _⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · exact (_root_.TopologicalSpace.noetherianSpace_iff_of_homeomorph e).mp hN
  · exact e.symm.isClosedEmbedding.quasiSober
  · exact e.symm.isEmbedding.t0Space
  · exact (_root_.TopologicalSpace.noetherianSpace_iff_of_homeomorph e).mpr hN
  · exact e.isClosedEmbedding.quasiSober
  · exact e.isEmbedding.t0Space

end Homeomorph

namespace IsClosed

/-- Every closed subspace of a Zariski space is a Zariski space. -/
theorem isZariskiSpace {X : Type*} [TopologicalSpace X] [TopologicalSpace.IsZariskiSpace X]
    {s : Set X} (hs : IsClosed s) : TopologicalSpace.IsZariskiSpace s :=
  let _ : QuasiSober s := hs.isClosedEmbedding_subtypeVal.quasiSober
  { noetherianSpace := inferInstance }

end IsClosed

namespace IsOpen

/-- Every open subspace of a Zariski space is a Zariski space. -/
theorem isZariskiSpace {X : Type*} [TopologicalSpace X] [TopologicalSpace.IsZariskiSpace X]
    {U : Set X} (hU : IsOpen U) : TopologicalSpace.IsZariskiSpace U :=
  let _ : QuasiSober U := hU.isOpenEmbedding_subtypeVal.quasiSober
  { noetherianSpace := inferInstance }

end IsOpen

namespace PrimeSpectrum

/-- The prime spectrum of any Noetherian commutative semiring (in particular, any Noetherian
commutative ring) is a Zariski space. -/
instance instIsZariskiSpace (R : Type*) [CommSemiring R] [IsNoetherianRing R] :
    TopologicalSpace.IsZariskiSpace (PrimeSpectrum R) :=
  { noetherianSpace := inferInstance }

end PrimeSpectrum

namespace TopologicalSpace

/-! ### Point generization loci -/

section GenerizationLocus

variable {X : Type*} [TopologicalSpace X]

/-- The *generization locus* of a point `p : X`, defined as the neighborhoods kernel
`nhdsKer ({p} : Set X)` and consisting of all points `q : X` specializing to `p`. -/
@[expose]
def generizationLocus (p : X) : Set X :=
  nhdsKer ({p} : Set X)

/-- Set-builder characterization of `PaperLib.TopologicalSpace.generizationLocus`. -/
theorem generizationLocus_def (p : X) :
    generizationLocus p = {q : X | p ∈ closure ({q} : Set X)} := by
  ext q
  change q ∈ nhdsKer ({p} : Set X) ↔ p ∈ closure ({q} : Set X)
  rw [mem_nhdsKer_singleton, specializes_iff_mem_closure]

/-- Definitional identification of `PaperLib.TopologicalSpace.generizationLocus` with `nhdsKer`. -/
theorem generizationLocus_eq_nhdsKer (p : X) :
    generizationLocus p = nhdsKer ({p} : Set X) :=
  rfl

/-- A point `q` belongs to `PaperLib.TopologicalSpace.generizationLocus p` if and only if
`p ∈ closure ({q} : Set X)`. -/
@[simp, grind =]
theorem mem_generizationLocus_iff {p q : X} :
    q ∈ generizationLocus p ↔ p ∈ closure ({q} : Set X) := by
  rw [generizationLocus_eq_nhdsKer, mem_nhdsKer_singleton, specializes_iff_mem_closure]

/-- A point `q` belongs to `PaperLib.TopologicalSpace.generizationLocus p` if and only if
`q ⤳ p`. -/
theorem mem_generizationLocus_iff_specializes {p q : X} :
    q ∈ generizationLocus p ↔ q ⤳ p := by
  rw [generizationLocus_eq_nhdsKer, mem_nhdsKer_singleton]

/-- Every point belongs to its own generization locus. -/
theorem mem_generizationLocus_self (p : X) : p ∈ generizationLocus p :=
  mem_generizationLocus_iff_specializes.mpr specializes_rfl

/-- Every generization locus is stable under generalization. -/
@[simp]
theorem stableUnderGeneralization_generizationLocus (p : X) :
    StableUnderGeneralization (generizationLocus p) :=
  stableUnderGeneralization_nhdsKer ({p} : Set X)

/-- When `{p}` is closed in `X`, its image point `⟨p, mem_generizationLocus_self p⟩` is closed in
the subspace `generizationLocus p`. -/
theorem isClosed_singleton_generizationLocus {p : X} (hp : IsClosed ({p} : Set X)) :
    IsClosed ({(⟨p, mem_generizationLocus_self p⟩ : ↥(generizationLocus p))} :
      Set ↥(generizationLocus p)) := by
  have hpre : (Subtype.val : ↥(generizationLocus p) → X) ⁻¹' ({p} : Set X) =
      {⟨p, mem_generizationLocus_self p⟩} := by
    ext ⟨q, hq⟩
    simp [Subtype.ext_iff]
  rw [← hpre]
  exact hp.preimage continuous_subtype_val

end GenerizationLocus

/-! ### Focal-point neighborhoods, stalks, exactness of `Γ`, and cohomology vanishing -/

section FocalPointSheaves

universe u

variable {X : Type u} [TopologicalSpace X]

/-- In `TopCat.of ↥(generizationLocus p)`, every open subset containing
`⟨p, mem_generizationLocus_self p⟩` is the entire space `⊤`. -/
theorem openNhds_eq_top_of_mem_generizationLocus (p : X)
    (W : Opens (TopCat.of ↥(generizationLocus p)))
    (hW : (⟨p, mem_generizationLocus_self p⟩ : TopCat.of ↥(generizationLocus p)) ∈ W) :
    W = ⊤ := by
  refine eq_top_iff.mpr fun q _ ↦ ?_
  obtain ⟨U, hU, hUW⟩ := isOpen_induced_iff.mp W.isOpen
  have hpU : p ∈ U := by
    have hmem : (⟨p, mem_generizationLocus_self p⟩ : ↥(generizationLocus p)) ∈
        (Subtype.val : ↥(generizationLocus p) → X) ⁻¹' U := hUW ▸ hW
    exact hmem
  have hsub : generizationLocus p ⊆ U :=
    nhdsKer_minimal (Set.singleton_subset_iff.mpr hpU) hU
  have hq_pre : (q : ↥(generizationLocus p)) ∈
      (Subtype.val : ↥(generizationLocus p) → X) ⁻¹' U := hsub q.2
  rw [← SetLike.mem_coe, ← hUW]
  exact hq_pre

/-- The focal point `⟨p, mem_generizationLocus_self p⟩` of `TopCat.of ↥(generizationLocus p)` has
a unique open neighborhood, namely `⊤`. -/
instance instUniqueOpenNhdsGenerizationLocus (p : X) :
    Unique (OpenNhds (X := TopCat.of ↥(generizationLocus p))
      ⟨p, mem_generizationLocus_self p⟩) where
  default := ⊤
  uniq W := Subtype.ext (openNhds_eq_top_of_mem_generizationLocus p W.1 W.2)

/-- The germ map from global sections `P(⊤)` to the stalk at `⟨p, mem_generizationLocus_self p⟩`
is an isomorphism for any presheaf `P` on `TopCat.of ↥(generizationLocus p)` taking values in a
cocomplete category. -/
instance isIso_germ_top_generizationLocus (p : X) {C : Type*} [Category.{u} C] [HasColimits C]
    (P : (TopCat.of ↥(generizationLocus p)).Presheaf C) :
    IsIso (P.germ (⊤ : Opens (TopCat.of ↥(generizationLocus p)))
      (⟨p, mem_generizationLocus_self p⟩ : TopCat.of ↥(generizationLocus p)) True.intro) := by
  let p₀ : TopCat.of ↥(generizationLocus p) := ⟨p, mem_generizationLocus_self p⟩
  let topOpen : Opens (TopCat.of ↥(generizationLocus p)) := ⊤
  let cc : Cocone ((OpenNhds.inclusion p₀).op ⋙ P) :=
    { pt := P.obj (op topOpen)
      ι :=
        { app U := P.map (homOfLE (le_of_eq
            (openNhds_eq_top_of_mem_generizationLocus p U.unop.1 U.unop.2).symm)).op
          naturality {U V} i := by
            dsimp
            rw [Category.comp_id]
            refine (Functor.map_comp P _ _).symm.trans ?_
            congr 1 } }
  let inv : P.stalk p₀ ⟶ P.obj (op topOpen) := colimit.desc ((OpenNhds.inclusion p₀).op ⋙ P) cc
  refine ⟨inv, ?_, ?_⟩
  · change colimit.ι ((OpenNhds.inclusion p₀).op ⋙ P) (op ⟨topOpen, True.intro⟩) ≫ inv = 𝟙 _
    have hdesc0 : colimit.ι ((OpenNhds.inclusion p₀).op ⋙ P) (op ⟨topOpen, True.intro⟩) ≫ inv =
        cc.ι.app (op ⟨topOpen, True.intro⟩) :=
      colimit.ι_desc cc (op (⟨topOpen, True.intro⟩ : OpenNhds p₀))
    rw [hdesc0]
    change P.map (homOfLE (le_of_eq rfl)).op = 𝟙 _
    rw [Subsingleton.elim (homOfLE (le_of_eq rfl)) (𝟙 _), op_id, P.map_id]
  · refine TopCat.Presheaf.stalk_hom_ext P fun U hU ↦ ?_
    rw [Category.comp_id]
    change P.germ U p₀ hU ≫ inv ≫ P.germ topOpen p₀ True.intro = P.germ U p₀ hU
    have hdesc : P.germ U p₀ hU ≫ inv =
        P.map (homOfLE (le_of_eq (openNhds_eq_top_of_mem_generizationLocus p U hU).symm)).op :=
      colimit.ι_desc cc (op (⟨U, hU⟩ : OpenNhds p₀))
    rw [← Category.assoc, hdesc]
    exact TopCat.Presheaf.germ_res P
      (homOfLE (le_of_eq (openNhds_eq_top_of_mem_generizationLocus p U hU).symm)) p₀ True.intro

/-- The canonical isomorphism between global sections `G(⊤)` and the focal stalk `G_{p₀}` for
any sheaf `G` on `TopCat.of ↥(generizationLocus p)`. -/
@[expose]
noncomputable def globalSectionsIsoStalk (p : X)
    (G : (TopCat.of ↥(generizationLocus p)).Sheaf AddCommGrpCat.{u}) :
    G.obj.obj (op ⊤) ≅
      G.presheaf.stalk (⟨p, mem_generizationLocus_self p⟩ : TopCat.of ↥(generizationLocus p)) :=
  asIso (G.presheaf.germ (⊤ : Opens (TopCat.of ↥(generizationLocus p)))
    (⟨p, mem_generizationLocus_self p⟩ : TopCat.of ↥(generizationLocus p)) True.intro)

/-- Applying `globalSectionsIsoStalk p G` in the forward direction takes a global section to its
germ at `⟨p, mem_generizationLocus_self p⟩`. -/
@[simp]
theorem globalSectionsIsoStalk_hom_apply (p : X)
    (G : (TopCat.of ↥(generizationLocus p)).Sheaf AddCommGrpCat.{u}) (s : G.obj.obj (op ⊤)) :
    (globalSectionsIsoStalk p G).hom s =
      G.presheaf.germ (⊤ : Opens (TopCat.of ↥(generizationLocus p)))
        (⟨p, mem_generizationLocus_self p⟩ : TopCat.of ↥(generizationLocus p)) True.intro s :=
  rfl

/-- Natural isomorphism identifying the global sections functor `Sheaf.Γ` on
`TopCat.of ↥(generizationLocus p)` with the stalk functor at `⟨p, mem_generizationLocus_self p⟩`.
-/
noncomputable def globalSectionsNatIsoStalk (p : X) :
    CategoryTheory.Sheaf.Γ (Opens.grothendieckTopology (TopCat.of ↥(generizationLocus p)))
        AddCommGrpCat.{u} ≅
      TopCat.Sheaf.forget AddCommGrpCat.{u} (TopCat.of ↥(generizationLocus p)) ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u}
          (⟨p, mem_generizationLocus_self p⟩ : TopCat.of ↥(generizationLocus p)) :=
  CategoryTheory.Sheaf.ΓNatIsoSheafSections _ _ isTerminalTop ≪≫
    sheafSectionsNatIsoEvaluation _ _ ≪≫
    NatIso.ofComponents (fun G ↦ globalSectionsIsoStalk p G) fun {G₁ G₂} φ ↦ by
      let p₀ : TopCat.of ↥(generizationLocus p) := ⟨p, mem_generizationLocus_self p⟩
      ext s
      exact (TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ p₀ True.intro φ.hom s).symm

/-- Additive equivalence identifying global sections `G(⊤)` of an abelian sheaf on
`TopCat.of ↥(generizationLocus p)` with its stalk at `⟨p, mem_generizationLocus_self p⟩`. -/
@[expose]
noncomputable def globalSectionsAddEquivStalk (p : X)
    (G : (TopCat.of ↥(generizationLocus p)).Sheaf AddCommGrpCat.{u}) :
    G.obj.obj (op ⊤) ≃+
      G.presheaf.stalk (⟨p, mem_generizationLocus_self p⟩ : TopCat.of ↥(generizationLocus p)) :=
  (globalSectionsIsoStalk p G).addCommGroupIsoToAddEquiv

/-- Evaluating `globalSectionsAddEquivStalk p G` returns the germ at
`⟨p, mem_generizationLocus_self p⟩`. -/
@[simp]
theorem globalSectionsAddEquivStalk_apply (p : X)
    (G : (TopCat.of ↥(generizationLocus p)).Sheaf AddCommGrpCat.{u}) (s : G.obj.obj (op ⊤)) :
    globalSectionsAddEquivStalk p G s =
      G.presheaf.germ (⊤ : Opens (TopCat.of ↥(generizationLocus p)))
        (⟨p, mem_generizationLocus_self p⟩ : TopCat.of ↥(generizationLocus p)) True.intro s :=
  rfl

/-- Naturality of `globalSectionsAddEquivStalk p` with respect to morphisms of sheaves. -/
theorem globalSectionsAddEquivStalk_naturality (p : X)
    {G₁ G₂ : (TopCat.of ↥(generizationLocus p)).Sheaf AddCommGrpCat.{u}} (φ : G₁ ⟶ G₂)
    (s : G₁.obj.obj (op ⊤)) :
    globalSectionsAddEquivStalk p G₂ (φ.hom.app (op ⊤) s) =
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u}
        (⟨p, mem_generizationLocus_self p⟩ : TopCat.of ↥(generizationLocus p))).map φ.hom
          (globalSectionsAddEquivStalk p G₁ s) := by
  let p₀ : TopCat.of ↥(generizationLocus p) := ⟨p, mem_generizationLocus_self p⟩
  exact (TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ p₀ True.intro φ.hom s).symm

/-- The global sections functor on `TopCat.of ↥(generizationLocus p)` preserves finite colimits
(and, being a right adjoint, preserves finite limits, hence is exact). -/
instance preservesFiniteColimits_gamma_generizationLocus (p : X) :
    PreservesFiniteColimits
      (CategoryTheory.Sheaf.Γ (Opens.grothendieckTopology (TopCat.of ↥(generizationLocus p)))
        AddCommGrpCat.{u}) := by
  let p₀ : TopCat.of ↥(generizationLocus p) := ⟨p, mem_generizationLocus_self p⟩
  let F := TopCat.Sheaf.forget AddCommGrpCat.{u} (TopCat.of ↥(generizationLocus p)) ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} p₀
  have : F.Additive :=
    ⟨fun {G₁ G₂ f g} ↦ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} p₀).map_add⟩
  have hlimcol : PreservesFiniteLimits F ∧ PreservesFiniteColimits F :=
    (F.exact_tfae.out 4 2).mpr fun S hS ↦
      (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact (C := AddCommGrpCat.{u})
        (X := TopCat.of ↥(generizationLocus p)) S).mp hS p₀
  have hcol : PreservesFiniteColimits F := hlimcol.2
  exact preservesFiniteColimits_of_natIso (globalSectionsNatIsoStalk p).symm

/-- Every epimorphism of abelian sheaves on `TopCat.of ↥(generizationLocus p)` is surjective on
global sections. -/
theorem surjective_app_top_of_epi_generizationLocus (p : X)
    {G₁ G₂ : (TopCat.of ↥(generizationLocus p)).Sheaf AddCommGrpCat.{u}}
    (φ : G₁ ⟶ G₂) [Epi φ] :
    Function.Surjective (φ.hom.app (op ⊤)) := by
  let p₀ : TopCat.of ↥(generizationLocus p) := ⟨p, mem_generizationLocus_self p⟩
  let F := TopCat.Sheaf.forget AddCommGrpCat.{u} (TopCat.of ↥(generizationLocus p)) ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} p₀
  have : F.Additive :=
    ⟨fun {G₁ G₂ f g} ↦ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} p₀).map_add⟩
  have hlimcol : PreservesFiniteLimits F ∧ PreservesFiniteColimits F :=
    (F.exact_tfae.out 4 2).mpr fun S hS ↦
      (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact (C := AddCommGrpCat.{u})
        (X := TopCat.of ↥(generizationLocus p)) S).mp hS p₀
  have hcol : PreservesFiniteColimits F := hlimcol.2
  have hepi : Epi (F.map φ) := Functor.map_epi F φ
  have hsurj : Function.Surjective
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} p₀).map φ.hom) :=
    (AddCommGrpCat.epi_iff_surjective _).mp hepi
  intro s
  obtain ⟨t, ht⟩ := hsurj (globalSectionsAddEquivStalk p G₂ s)
  obtain ⟨u, rfl⟩ := (globalSectionsAddEquivStalk p G₁).surjective t
  refine ⟨u, (globalSectionsAddEquivStalk p G₂).injective ?_⟩
  exact (globalSectionsAddEquivStalk_naturality p φ u).trans ht

/-- The global sections functor on `TopCat.of ↥(generizationLocus p)` preserves short exact
sequences of abelian sheaves. -/
theorem shortExact_map_gamma_generizationLocus (p : X)
    {S : ShortComplex ((TopCat.of ↥(generizationLocus p)).Sheaf AddCommGrpCat.{u})}
    (hS : S.ShortExact) :
    (S.map (CategoryTheory.Sheaf.Γ
      (Opens.grothendieckTopology (TopCat.of ↥(generizationLocus p)))
      AddCommGrpCat.{u})).ShortExact :=
  hS.map_of_exact _

/-- Higher sheaf cohomology of every abelian sheaf on `TopCat.of ↥(generizationLocus p)` vanishes
in every positive degree: $H^{i+1}(X_p, G) = 0$. -/
instance subsingleton_sheafH_succ_generizationLocus (p : X)
    (G : (TopCat.of ↥(generizationLocus p)).Sheaf AddCommGrpCat.{u}) (i : ℕ) :
    Subsingleton (CategoryTheory.Sheaf.H G (i + 1)) := by
  induction i generalizing G with
  | zero =>
    let S := TauCeti.injectiveCokernelSequence G
    have hS : S.ShortExact := TauCeti.injectiveCokernelSequence_shortExact G
    have : Injective S.X₂ := inferInstanceAs (Injective (Injective.under G))
    have : Epi S.g := hS.epi_g
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    obtain ⟨y, rfl⟩ := Abelian.Ext.covariant_sequence_exact₁ _ hS x (Subsingleton.elim _ _)
      (zero_add 1)
    obtain ⟨t, ht⟩ := surjective_app_top_of_epi_generizationLocus p S.g
      (CategoryTheory.Sheaf.H.equiv₀ S.X₃ isTerminalTop y)
    let z : CategoryTheory.Sheaf.H S.X₂ 0 :=
      (CategoryTheory.Sheaf.H.equiv₀ S.X₂ isTerminalTop).symm t
    have hy : z.comp (Abelian.Ext.mk₀ S.g) (add_zero 0) = y := by
      refine (CategoryTheory.Sheaf.H.equiv₀ S.X₃ isTerminalTop).injective ?_
      change CategoryTheory.Sheaf.H.equiv₀ S.X₃ isTerminalTop
          (CategoryTheory.Sheaf.H.map S.g 0 z) = _
      rw [← CategoryTheory.Sheaf.H.equiv₀_naturality]
      dsimp [z]
      rw [AddEquiv.apply_symm_apply, ht]
    rw [← hy, Abelian.Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Abelian.Ext.comp_zero]
  | succ i ih =>
    let S := TauCeti.injectiveCokernelSequence G
    have hS : S.ShortExact := TauCeti.injectiveCokernelSequence_shortExact G
    have : Injective S.X₂ := inferInstanceAs (Injective (Injective.under G))
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    obtain ⟨y, rfl⟩ := Abelian.Ext.covariant_sequence_exact₁ _ hS x (Subsingleton.elim _ _) rfl
    have : Subsingleton (CategoryTheory.Sheaf.H S.X₃ (i + 1)) := ih S.X₃
    rw [Subsingleton.elim y 0, Abelian.Ext.zero_comp]

end FocalPointSheaves

/-! ### Concrete `[Nontrivial]` witnesses and axiom independence -/

section Witnesses

/-- `PrimeSpectrum ℤ` is nontrivial, witnessed by the generic prime `⊥` and a maximal ideal
above `2`. -/
theorem nontrivial_primeSpectrum_int : Nontrivial (PrimeSpectrum ℤ) := by
  have hne : Ideal.span ({(2 : ℤ)} : Set ℤ) ≠ ⊤ := by
    intro htop
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (htop.symm ▸ Submodule.mem_top : (1 : ℤ) ∈ _)
    omega
  obtain ⟨m, hm_max, hm_le⟩ := Ideal.exists_le_maximal _ hne
  refine ⟨⟨⟨⊥, inferInstance⟩, ⟨m, hm_max.isPrime⟩, fun h ↦ ?_⟩⟩
  have hm_bot : m = ⊥ := (congrArg PrimeSpectrum.asIdeal h).symm
  have hmem : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := hm_bot ▸ hm_le (Ideal.mem_span_singleton_self (2 : ℤ))
  exact absurd (Ideal.mem_bot.mp hmem) (by decide)

/-- `PrimeSpectrum ℤ` is not a $T_1$ space because its generic point `⊥` is not closed. -/
theorem not_t1Space_primeSpectrum_int : ¬ T1Space (PrimeSpectrum ℤ) := by
  intro ht1
  have hclosed : IsClosed ({(⟨⊥, inferInstance⟩ : PrimeSpectrum ℤ)} : Set (PrimeSpectrum ℤ)) :=
    T1Space.t1 _
  rw [PrimeSpectrum.isClosed_singleton_iff_isMaximal] at hclosed
  have hne : (⊥ : Ideal ℤ) ≠ Ideal.span {(2 : ℤ)} := by
    intro h
    have hmem : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := h ▸ Ideal.mem_span_singleton_self (2 : ℤ)
    exact absurd (Ideal.mem_bot.mp hmem) (by decide)
  have h2ne : Ideal.span ({(2 : ℤ)} : Set ℤ) ≠ ⊤ := by
    intro htop
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (htop.symm ▸ Submodule.mem_top : (1 : ℤ) ∈ _)
    omega
  exact hne (hclosed.eq_of_le h2ne bot_le)

/-- Positive `[Nontrivial]` witness: `PrimeSpectrum ℤ` is a nontrivial Zariski space that is not
$T_1$. -/
theorem exists_nontrivial_isZariskiSpace_not_t1Space :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X),
      IsZariskiSpace X ∧ ¬ T1Space X :=
  ⟨PrimeSpectrum ℤ, inferInstance, nontrivial_primeSpectrum_int, inferInstance,
    not_t1Space_primeSpectrum_int⟩

/-- `ℝ` is not a Zariski space because it is Hausdorff and infinite, hence not Noetherian. -/
theorem not_isZariskiSpace_real : ¬ IsZariskiSpace ℝ := by
  intro h
  have : NoetherianSpace ℝ := h.noetherianSpace
  have : Finite ℝ := NoetherianSpace.finite
  exact not_finite ℝ

/-- Negative `[Nontrivial]` witness: `ℝ` is a nontrivial sober $T_0$ space (`QuasiSober ℝ` and
`T0Space ℝ`) that is not a Zariski space. -/
theorem exists_nontrivial_sober_not_isZariskiSpace :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X),
      QuasiSober X ∧ T0Space X ∧ ¬ IsZariskiSpace X :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, not_isZariskiSpace_real⟩

/-- Axiom-independence `[Nontrivial]` witness: `CofiniteTopology ℕ` is a nontrivial Noetherian
$T_0$ space that is not quasi-sober, hence not a Zariski space. -/
theorem exists_nontrivial_noetherian_t0_not_isZariskiSpace :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X),
      NoetherianSpace X ∧ T0Space X ∧ ¬ QuasiSober X ∧ ¬ IsZariskiSpace X := by
  have hnt : Nontrivial (CofiniteTopology ℕ) := ⟨⟨CofiniteTopology.of 0, CofiniteTopology.of 1,
    fun h ↦ by have := CofiniteTopology.of.injective h; omega⟩⟩
  have hnot_qs : ¬ QuasiSober (CofiniteTopology ℕ) := by
    intro hqs
    have hirr : IsPreirreducible (Set.univ : Set (CofiniteTopology ℕ)) := by
      intro U V hU hV hUne hVne
      rw [CofiniteTopology.isOpen_iff] at hU hV
      have hUc : Uᶜ.Finite := hU (by rcases hUne with ⟨a, _, ha⟩; exact ⟨a, ha⟩)
      have hVc : Vᶜ.Finite := hV (by rcases hVne with ⟨a, _, ha⟩; exact ⟨a, ha⟩)
      have hfin : (Uᶜ ∪ Vᶜ : Set (CofiniteTopology ℕ)).Finite := hUc.union hVc
      have hinf : (Set.univ : Set (CofiniteTopology ℕ)).Infinite := by
        simpa using (Set.infinite_univ (α := ℕ)).image CofiniteTopology.of.injective.injOn
      obtain ⟨x, -, hx⟩ := (hinf.sdiff hfin).nonempty
      refine ⟨x, trivial, ?_, ?_⟩
      · by_contra hxU
        exact hx (Or.inl hxU)
      · by_contra hxV
        exact hx (Or.inr hxV)
    obtain ⟨x, hx⟩ := QuasiSober.sober ⟨Set.univ_nonempty, hirr⟩ isClosed_univ
    have hcl : closure ({x} : Set (CofiniteTopology ℕ)) = {x} := isClosed_singleton.closure_eq
    rw [hx.def] at hcl
    obtain ⟨y, hy⟩ := exists_ne x
    have hy_mem : y ∈ (Set.univ : Set (CofiniteTopology ℕ)) := trivial
    rw [hcl, Set.mem_singleton_iff] at hy_mem
    exact hy hy_mem
  exact ⟨CofiniteTopology ℕ, inferInstance, hnt, inferInstance, inferInstance, hnot_qs,
    fun h ↦ hnot_qs h.toQuasiSober⟩

/-- Axiom-independence `[Nontrivial]` witness: the indiscrete space on `Fin 2` is a nontrivial
Noetherian quasi-sober space that is not $T_0$, hence not a Zariski space. -/
theorem exists_nontrivial_noetherian_quasiSober_not_isZariskiSpace :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X),
      NoetherianSpace X ∧ QuasiSober X ∧ ¬ T0Space X ∧ ¬ IsZariskiSpace X := by
  let _ : TopologicalSpace (Fin 2) := ⊤
  have : IndiscreteTopology (Fin 2) := ⟨rfl⟩
  have hnot_t0 : ¬ T0Space (Fin 2) := by
    intro ht0
    have h01 : Inseparable (0 : Fin 2) 1 :=
      (_root_.TopologicalSpace.indiscrete_iff_forall_inseparable.mp inferInstance) 0 1
    exact absurd h01.eq (by decide)
  exact ⟨Fin 2, _, inferInstance, Finite.to_noetherianSpace, inferInstance, hnot_t0,
    fun h ↦ hnot_t0 h.toT0Space⟩

end Witnesses

end TopologicalSpace

end PaperLib
