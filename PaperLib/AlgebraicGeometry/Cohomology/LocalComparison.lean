module

public import PaperLib.RingTheory.LocalCohomology.RightDerived
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Topology.NhdsKer
public import TauCeti.Topology.Sheaves.LocalCohomology.Basic

import PaperLib.RingTheory.LocalCohomology.Principal
import PaperLib.Topology.Sheaves.GrothendieckVanishing
import PaperLib.Topology.Sheaves.SectionSupport.Pullback
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.KrullDimension.PID
import TauCeti.AlgebraicGeometry.Cohomology.Affine
import TauCeti.AlgebraicGeometry.Modules.Pullback.ToSheaf
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flasque
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import TauCeti.CategoryTheory.Sites.SheafCohomology.Equivalence
import TauCeti.Topology.Sheaves.Cohomology.Basic
import TauCeti.Topology.Sheaves.Cohomology.Restriction

/-!
# Comparison of Algebraic Local Cohomology and Zariski Supported Sheaf Cohomology

This module establishes the comparison between algebraic local cohomology `localCohomology I i`
and Zariski sheaf cohomology with closed supports `supportedH ... (zeroLocus I) ⊤ i` on
`Spec (.of R)`, together with the local spectrum embedding at `Localization.AtPrime p.asIdeal`,
functorial transport of `supportedH` across homeomorphisms, Noetherian local Grothendieck
vanishing for arbitrary (not necessarily finite) modules, and concrete `[Nontrivial]` witnesses
over `ℤ` and `ℤ_{(2)}`.

## Main declarations

- `AlgebraicGeometry.supportedSectionsSpecTildeAddEquivPowerTorsion`,
  `AlgebraicGeometry.supportedSectionsSpecTildeNatIso`: degree-zero natural identification
  between sections of `(tilde M)` supported in `V(I)` on `Spec (.of R)` and `I.powerTorsion M`.
- `AlgebraicGeometry.localCohomologyAddEquivSupportedH`,
  `AlgebraicGeometry.localCohomologyAddEquivSupportedHOfModule`: flasque-resolution comparison
  `(localCohomology I i).obj M ≃+ ((SheafOfModules.toSheaf _).obj (tilde M)).supportedH ... ⊤ i`.
- `AlgebraicGeometry.primeSpectrumLocalizationAtPrimeHomeomorph`,
  `AlgebraicGeometry.pullbackToSheafTildeIso`,
  `CategoryTheory.Sheaf.supportedHHomeomorphEquiv`,
  `AlgebraicGeometry.pullbackNhdsKerSupportedHEquiv`: local spectrum embedding
  `Spec (Localization.AtPrime p.asIdeal) ≃ₜ nhdsKer {p}`, pullback identification of `tilde M`,
  and transport of cohomology with closed supports.
- `localCohomology.isZero_maximalIdeal_of_ringKrullDim_le`,
  `localCohomology.subsingleton_maximalIdeal_of_ringKrullDim_le`: Noetherian local Grothendieck
  vanishing above `ringKrullDim B` for arbitrary modules.
- Concrete `[Nontrivial]` witnesses over `ℤ` at `(2)` and `ℤ_{(2)}`.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Abelian
open TauCeti.AlgebraicGeometry TauCeti.CategoryTheory

universe u

/-! ### Section 1: Supported Sections and Local Cohomology Comparison on `Spec R` -/

namespace AlgebraicGeometry

section SupportedSectionsComparison

variable {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R)

/-- A global section `StructureSheaf.toOpenₗ R M ⊤ m` of `tilde M` on `Spec (.of R)` is
supported in `PrimeSpectrum.zeroLocus I` if and only if `m ∈ I.powerTorsion M`. -/
theorem mem_supportedSections_tilde_top_iff (M : ModuleCat.{u} R) (m : M) :
    (StructureSheaf.toOpenₗ R M ⊤ m :
        ((SheafOfModules.toSheaf (Spec (.of R)).ringCatSheaf).obj (tilde M)).obj.obj (op ⊤)) ∈
      ((SheafOfModules.toSheaf (Spec (.of R)).ringCatSheaf).obj (tilde M)).supportedSections
        ⟨PrimeSpectrum.zeroLocus (I : Set R), PrimeSpectrum.isClosed_zeroLocus _⟩ ⊤ ↔
      m ∈ I.powerTorsion M := by
  classical
  let F : Sheaf (Opens.grothendieckTopology (Spec (.of R))) AddCommGrpCat.{u} :=
    (SheafOfModules.toSheaf (Spec (.of R)).ringCatSheaf).obj (tilde M)
  let S : Closeds (Spec (.of R)) :=
    ⟨PrimeSpectrum.zeroLocus (I : Set R), PrimeSpectrum.isClosed_zeroLocus _⟩
  let s0 : F.obj.obj (op ⊤) := StructureSheaf.toOpenₗ R M ⊤ m
  let b (g : R) : Opens (Spec (.of R)) := PrimeSpectrum.basicOpen g
  obtain ⟨G, hG⟩ := IsNoetherian.noetherian I
  have hG_span : Ideal.span (G : Set R) = I := hG
  have hDg_le : ∀ g ∈ G, b g ≤ ⊤ ⊓ S.compl := by
    intro g hg p hp
    refine ⟨Opens.mem_top p, fun hpZ ↦ hp ?_⟩
    let q : PrimeSpectrum R := p
    have hpZ' : (I : Set R) ⊆ q.asIdeal :=
      (PrimeSpectrum.mem_zeroLocus (R := R) (s := (I : Set R)) q).mp hpZ
    exact hpZ' (hG_span ▸ Ideal.subset_span hg)
  have hcover : (⊤ ⊓ S.compl : Opens (Spec (.of R))) ≤ ⨆ g : G, b g.1 := by
    intro p ⟨_, hpS⟩
    let q : PrimeSpectrum R := p
    have hpS' : ¬ I ≤ q.asIdeal := fun h ↦
      hpS ((PrimeSpectrum.mem_zeroLocus (R := R) (s := (I : Set R)) q).mpr
        (SetLike.coe_subset_coe.mpr h))
    rw [← hG_span, Ideal.span_le] at hpS'
    obtain ⟨g, hg, hgp⟩ := Set.not_subset.mp hpS'
    exact Opens.mem_iSup.mpr ⟨⟨g, hg⟩, hgp⟩
  have hres_eq (g : R) (hg : g ∈ G) :
      F.obj.map (homOfLE (hDg_le g hg)).op (F.obj.map (S.complInclusion ⊤).op s0) =
        StructureSheaf.toOpenₗ R M (PrimeSpectrum.basicOpen g) m := by
    change (F.obj.map (S.complInclusion ⊤).op ≫ F.obj.map (homOfLE (hDg_le g hg)).op) s0 = _
    rw [← Functor.map_comp, ← op_comp]
    rfl
  change s0 ∈ F.supportedSections S ⊤ ↔ m ∈ I.powerTorsion M
  rw [CategoryTheory.Sheaf.mem_supportedSections_iff]
  rw [show I.powerTorsion M = (Ideal.span (G : Set R)).primaryComponent M by
    rw [hG_span, Ideal.powerTorsion_eq_primaryComponent]]
  rw [Ideal.mem_primaryComponent_span_iff G]
  constructor
  · intro hs g hg
    have h0 : StructureSheaf.toOpenₗ R M (PrimeSpectrum.basicOpen g) m = 0 :=
      (hres_eq g hg).symm.trans ((congrArg _ hs).trans (map_zero _))
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_zero_iff (.powers g)
      (StructureSheaf.toOpenₗ R M (PrimeSpectrum.basicOpen g))).mp h0
    exact ⟨n, hn⟩
  · intro hpow
    refine TopCat.Sheaf.eq_of_locally_eq' F (fun g : G ↦ b g.1)
      (⊤ ⊓ S.compl) (fun g ↦ homOfLE (hDg_le g.1 g.2)) hcover _ 0 fun g ↦ ?_
    rw [map_zero, hres_eq g.1 g.2]
    obtain ⟨n, hn⟩ := hpow g.1 g.2
    exact (IsLocalizedModule.eq_zero_iff (.powers g.1)
      (StructureSheaf.toOpenₗ R M (PrimeSpectrum.basicOpen g.1))).mpr ⟨⟨g.1 ^ n, n, rfl⟩, hn⟩

/-- For a Noetherian commutative ring `R`, an ideal `I : Ideal R`, and an `R`-module
`M : ModuleCat.{u} R`, global sections of `(tilde M)` on `Spec (.of R)` supported in
`PrimeSpectrum.zeroLocus I` are additively equivalent to `I.powerTorsion M`. -/
@[expose]
def supportedSectionsSpecTildeAddEquivPowerTorsion (M : ModuleCat.{u} R) :
    ((SheafOfModules.toSheaf (Spec (.of R)).ringCatSheaf).obj (tilde M)).supportedSections
      ⟨PrimeSpectrum.zeroLocus (I : Set R), PrimeSpectrum.isClosed_zeroLocus _⟩ ⊤ ≃+
      I.powerTorsion M :=
  let e : M ≃+
      ((SheafOfModules.toSheaf (Spec (.of R)).ringCatSheaf).obj (tilde M)).obj.obj (op ⊤) :=
    AddEquiv.ofBijective (StructureSheaf.toOpenₗ R M ⊤).toAddMonoidHom
      StructureSheaf.toOpenₗ_top_bijective
  { toFun := fun s ↦ ⟨e.symm s.1, by
      have hs : s.1 = StructureSheaf.toOpenₗ R M ⊤ (e.symm s.1) :=
        (e.apply_symm_apply s.1).symm
      exact (mem_supportedSections_tilde_top_iff I M _).mp (hs ▸ s.2)⟩
    invFun := fun m ↦
      ⟨StructureSheaf.toOpenₗ R M ⊤ m.1, (mem_supportedSections_tilde_top_iff I M m.1).mpr m.2⟩
    left_inv := fun s ↦ Subtype.ext (e.apply_symm_apply s.1)
    right_inv := fun m ↦ Subtype.ext (e.symm_apply_apply m.1)
    map_add' := fun s t ↦ Subtype.ext (map_add e.symm s.1 t.1) }

/-- Equational characterization of `supportedSectionsSpecTildeAddEquivPowerTorsion`. -/
theorem supportedSectionsSpecTildeAddEquivPowerTorsion_def (M : ModuleCat.{u} R) :
    supportedSectionsSpecTildeAddEquivPowerTorsion I M =
      let e : M ≃+
          ((SheafOfModules.toSheaf (Spec (.of R)).ringCatSheaf).obj (tilde M)).obj.obj (op ⊤) :=
        AddEquiv.ofBijective (StructureSheaf.toOpenₗ R M ⊤).toAddMonoidHom
          StructureSheaf.toOpenₗ_top_bijective
      { toFun := fun s ↦ ⟨e.symm s.1, (mem_supportedSections_tilde_top_iff I M _).mp
          (((e.apply_symm_apply s.1).symm) ▸ s.2)⟩
        invFun := fun m ↦ ⟨StructureSheaf.toOpenₗ R M ⊤ m.1,
          (mem_supportedSections_tilde_top_iff I M m.1).mpr m.2⟩
        left_inv := fun s ↦ Subtype.ext (e.apply_symm_apply s.1)
        right_inv := fun m ↦ Subtype.ext (e.symm_apply_apply m.1)
        map_add' := fun s t ↦ Subtype.ext (map_add e.symm s.1 t.1) } := rfl

@[simp]
theorem toOpenₗ_supportedSectionsSpecTildeAddEquivPowerTorsion_apply (M : ModuleCat.{u} R)
    (s : ((SheafOfModules.toSheaf (Spec (.of R)).ringCatSheaf).obj (tilde M)).supportedSections
      ⟨PrimeSpectrum.zeroLocus (I : Set R), PrimeSpectrum.isClosed_zeroLocus _⟩ ⊤) :
    (StructureSheaf.toOpenₗ R M ⊤ (supportedSectionsSpecTildeAddEquivPowerTorsion I M s : M) :
        ((SheafOfModules.toSheaf (Spec (.of R)).ringCatSheaf).obj (tilde M)).obj.obj (op ⊤)) =
      s.1 :=
  (AddEquiv.ofBijective (StructureSheaf.toOpenₗ R M ⊤).toAddMonoidHom
    StructureSheaf.toOpenₗ_top_bijective).apply_symm_apply s.1

@[simp]
theorem coe_supportedSectionsSpecTildeAddEquivPowerTorsion_symm_apply (M : ModuleCat.{u} R)
    (m : I.powerTorsion M) :
    ((supportedSectionsSpecTildeAddEquivPowerTorsion I M).symm m).1 =
      StructureSheaf.toOpenₗ R M ⊤ m.1 := rfl

/-- Naturality of `supportedSectionsSpecTildeAddEquivPowerTorsion` in the `R`-module `M`. -/
theorem supportedSectionsSpecTildeAddEquivPowerTorsion_naturality {M N : ModuleCat.{u} R}
    (f : M ⟶ N)
    (s : ((SheafOfModules.toSheaf (Spec (.of R)).ringCatSheaf).obj (tilde M)).supportedSections
      ⟨PrimeSpectrum.zeroLocus (I : Set R), PrimeSpectrum.isClosed_zeroLocus _⟩ ⊤) :
    (supportedSectionsSpecTildeAddEquivPowerTorsion I N
      ⟨((SheafOfModules.toSheaf (Spec (.of R)).ringCatSheaf).map
            ((tilde.functor (.of R)).map f)).hom.app (op ⊤) s.1,
        CategoryTheory.Sheaf.map_mem_supportedSections
          ((SheafOfModules.toSheaf (Spec (.of R)).ringCatSheaf).map
            ((tilde.functor (.of R)).map f)) s.2⟩ : N) =
      f (supportedSectionsSpecTildeAddEquivPowerTorsion I M s) := by
  apply (StructureSheaf.toOpenₗ_top_bijective (R := R) (M := N)).1
  let φ_sh := (SheafOfModules.toSheaf (Spec (.of R)).ringCatSheaf).map
    ((tilde.functor (.of R)).map f)
  let s' : ((SheafOfModules.toSheaf (Spec (.of R)).ringCatSheaf).obj (tilde N)).obj.obj (op ⊤) :=
    φ_sh.hom.app (op ⊤) s.1
  have hs_mem : s' ∈
      ((SheafOfModules.toSheaf (Spec (.of R)).ringCatSheaf).obj (tilde N)).supportedSections
        ⟨PrimeSpectrum.zeroLocus (I : Set R), PrimeSpectrum.isClosed_zeroLocus _⟩ ⊤ :=
    CategoryTheory.Sheaf.map_mem_supportedSections φ_sh s.2
  have h1 : (StructureSheaf.toOpenₗ R N ⊤
      (supportedSectionsSpecTildeAddEquivPowerTorsion I N ⟨s', hs_mem⟩ : N) :
        ((SheafOfModules.toSheaf (Spec (.of R)).ringCatSheaf).obj (tilde N)).obj.obj (op ⊤)) =
      s' :=
    toOpenₗ_supportedSectionsSpecTildeAddEquivPowerTorsion_apply I N ⟨s', hs_mem⟩
  have h2 : s' = StructureSheaf.toOpenₗ R N ⊤
      (f (supportedSectionsSpecTildeAddEquivPowerTorsion I M s)) := by
    have hs := toOpenₗ_supportedSectionsSpecTildeAddEquivPowerTorsion_apply I M s
    dsimp only [s', φ_sh]
    rw [← hs]
    apply Subtype.ext
    funext x
    exact LocalizedModule.map_mk x.1.asIdeal.primeCompl f.hom _ 1
  exact h1.trans h2

/-- Natural isomorphism between supported global sections of `tilde M` in `V(I)` on `Spec (.of R)`
and the underlying abelian group of `I.powerTorsionFunctor`. -/
@[expose]
def supportedSectionsSpecTildeNatIso :
    (tilde.functor (.of R) ⋙
      SheafOfModules.toSheaf (Spec (.of R)).ringCatSheaf ⋙
      CategoryTheory.Sheaf.supportedSectionsFunctor
        ⟨PrimeSpectrum.zeroLocus (I : Set R), PrimeSpectrum.isClosed_zeroLocus _⟩ ⋙
      (sheafSections (Opens.grothendieckTopology (Spec (.of R))) AddCommGrpCat.{u}).obj
        (op (⊤ : Opens (Spec (.of R))))) ≅
      I.powerTorsionFunctor ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} :=
  NatIso.ofComponents
    (fun M ↦ (supportedSectionsSpecTildeAddEquivPowerTorsion I M).toAddCommGrpIso)
    fun {M N} f ↦ by
      ext s
      apply Subtype.ext
      let S : Closeds (Spec (.of R)) :=
        ⟨PrimeSpectrum.zeroLocus (I : Set R), PrimeSpectrum.isClosed_zeroLocus _⟩
      let φ_sh := (SheafOfModules.toSheaf (Spec (.of R)).ringCatSheaf).map
        ((tilde.functor (.of R)).map f)
      have hsub : ((CategoryTheory.Sheaf.supportedSectionsFunctor S).map φ_sh).hom.app (op ⊤) s =
          ⟨φ_sh.hom.app (op ⊤) s.1,
            CategoryTheory.Sheaf.map_mem_supportedSections φ_sh s.2⟩ := by
        apply Subtype.ext
        exact CategoryTheory.Sheaf.coe_supportedSectionsFunctor_map_hom_app_apply _ _ _ _
      change (supportedSectionsSpecTildeAddEquivPowerTorsion I N
          (((CategoryTheory.Sheaf.supportedSectionsFunctor S).map φ_sh).hom.app (op ⊤) s) : N) =
        f (supportedSectionsSpecTildeAddEquivPowerTorsion I M s)
      rw [hsub]
      exact supportedSectionsSpecTildeAddEquivPowerTorsion_naturality I f s

@[simp]
theorem supportedSectionsSpecTildeNatIso_hom_app (M : ModuleCat.{u} R) :
    (supportedSectionsSpecTildeNatIso I).hom.app M =
      (supportedSectionsSpecTildeAddEquivPowerTorsion I M).toAddCommGrpIso.hom := rfl

@[simp]
theorem supportedSectionsSpecTildeNatIso_inv_app (M : ModuleCat.{u} R) :
    (supportedSectionsSpecTildeNatIso I).inv.app M =
      (supportedSectionsSpecTildeAddEquivPowerTorsion I M).toAddCommGrpIso.inv := rfl

end SupportedSectionsComparison

section LocalCohomologyComparison

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

private def supportedSectionsHomEquiv {X : TopCat.{u}} (S : Closeds X) (W : Opens X)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    (relativeFreeYonedaSheaf (Opens.grothendieckTopology X) (S.complInclusion W) ⟶ F) ≃
      F.supportedSections S W :=
  (relativeFreeYonedaSheafHomEquiv (Opens.grothendieckTopology X)
    (S.complInclusion W) F).toEquiv.trans
    { toFun := fun x ↦ ⟨x.1, (CategoryTheory.Sheaf.mem_supportedSections_iff _).mpr x.2⟩
      invFun := fun x ↦ ⟨x.1, (CategoryTheory.Sheaf.mem_supportedSections_iff _).mp x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private def supportedSectionsCorepresentableBy {X : TopCat.{u}} (S : Closeds X) (W : Opens X) :
    ((CategoryTheory.Sheaf.supportedSectionsFunctor S ⋙
        (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (op W)) ⋙
      forget AddCommGrpCat).CorepresentableBy
        (relativeFreeYonedaSheaf (Opens.grothendieckTopology X) (S.complInclusion W)) where
  homEquiv {F} := supportedSectionsHomEquiv S W F
  homEquiv_comp {Y Z} f g := by
    apply Subtype.ext
    have hL : (supportedSectionsHomEquiv S W Z (g ≫ f)).1 =
        (relativeFreeYonedaSheafHomEquiv (Opens.grothendieckTopology X)
          (S.complInclusion W) Z (g ≫ f)).1 := rfl
    have hR : (((CategoryTheory.Sheaf.supportedSectionsFunctor S ⋙
          (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (op W)) ⋙
        forget AddCommGrpCat).map f (supportedSectionsHomEquiv S W Y g)).1 =
        f.hom.app (op W) (relativeFreeYonedaSheafHomEquiv (Opens.grothendieckTopology X)
          (S.complInclusion W) Y g).1 :=
      CategoryTheory.Sheaf.coe_supportedSectionsFunctor_map_hom_app_apply _ _ _ _
    exact hL.trans ((relativeFreeYonedaSheafHomEquiv_naturality_right
      (Opens.grothendieckTopology X) (S.complInclusion W) g f).trans hR.symm)

private instance additive_supportedSectionsEval {X : TopCat.{u}} (S : Closeds X) (W : Opens X) :
    (CategoryTheory.Sheaf.supportedSectionsFunctor S ⋙
      (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (op W)).Additive :=
  have : ((sheafSections (Opens.grothendieckTopology X)
      AddCommGrpCat.{u}).obj (op W)).Additive :=
    Functor.additive_of_iso (sheafSectionsNatIsoEvaluation
      (J := Opens.grothendieckTopology X) (A := AddCommGrpCat.{u}) (X := W)).symm
  inferInstance

private lemma exact_tilde_toSheaf (R₀ : CommRingCat.{u}) :
    (tilde.functor R₀ ⋙ TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf (Spec R₀)).Additive ∧
      PreservesFiniteLimits
        (tilde.functor R₀ ⋙ TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf (Spec R₀)) ∧
      PreservesFiniteColimits
        (tilde.functor R₀ ⋙ TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf (Spec R₀)) := by
  have : PreservesFiniteLimits (tilde.functor R₀) := preservesFiniteLimits_tildeFunctor
  have : PreservesColimitsOfSize.{0, 0} (tilde.functor R₀) :=
    (tilde.adjunction (R := R₀)).leftAdjoint_preservesColimits.{0, 0}
  exact ⟨inferInstance, inferInstance, inferInstance⟩

private lemma isFlasque_toSheaf_tilde_of_injective (R₀ : CommRingCat.{u}) [IsNoetherianRing R₀]
    (M : ModuleCat.{u} R₀) [Injective M] :
    TopCat.Presheaf.IsFlasque
      ((TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf (Spec R₀)).obj (tilde M)).obj := by
  have : Module.Injective R₀ M :=
    @Module.injective_module_of_injective_object R₀ M _ _ _ ‹_›
  exact isFlasque_tilde_of_injective M

/-- **Comparison between algebraic local cohomology and Zariski supported sheaf cohomology.**
Over a Noetherian commutative ring `R`, for any ideal `I : Ideal R`, any `M : ModuleCat.{u} R`,
and any degree `i : ℕ`, `(localCohomology I i).obj M` is additively equivalent to the sheaf
cohomology `H^i_{V(I)}(Spec R, M~)` with closed support in `PrimeSpectrum.zeroLocus I`. -/
def localCohomologyAddEquivSupportedH (I : Ideal R) (M : ModuleCat.{u} R) (i : ℕ) :
    (localCohomology I i).obj M ≃+
      ((SheafOfModules.toSheaf (Spec (.of R)).ringCatSheaf).obj (tilde M)).supportedH
        ⟨PrimeSpectrum.zeroLocus (I : Set R), PrimeSpectrum.isClosed_zeroLocus _⟩ ⊤ i := by
  let S : Closeds (Spec (.of R)) :=
    ⟨PrimeSpectrum.zeroLocus (I : Set R), PrimeSpectrum.isClosed_zeroLocus _⟩
  let J := injectiveResolution M
  let T : ModuleCat.{u} (CommRingCat.of R) ⥤
      Sheaf (Opens.grothendieckTopology (Spec (.of R))) AddCommGrpCat.{u} :=
    tilde.functor (.of R) ⋙ TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf (Spec (.of R))
  obtain ⟨hTAdd, hTPFL, hTPFC⟩ := exact_tilde_toSheaf (.of R)
  have : T.Additive := hTAdd
  have : PreservesFiniteLimits T := hTPFL
  have : PreservesFiniteColimits T := hTPFC
  let K := (T.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex
  let ι : T.obj M ⟶ K.X 0 := T.map J.ι₀
  have hι : ι ≫ K.d 0 1 = 0 := by
    change T.map J.ι₀ ≫ T.map (J.cocomplex.d 0 1) = 0
    rw [← T.map_comp, J.ι₀_comp_d, T.map_zero]
  have hι_ex : (ShortComplex.mk ι (K.d 0 1) hι).Exact := J.exact_ι₀.map T
  have hK : ∀ j, K.ExactAt (j + 1) := fun j ↦ (J.cocomplex_exactAt_succ j).map T
  have hP : ∀ j k, Subsingleton
      (Ext (relativeFreeYonedaSheaf (Opens.grothendieckTopology (Spec (.of R)))
        (S.complInclusion ⊤)) (K.X j) (k + 1)) := fun j k ↦ by
    have hInj : Injective (J.cocomplex.X j) := J.injective j
    have : TopCat.Presheaf.IsFlasque (K.X j).obj :=
      isFlasque_toSheaf_tilde_of_injective (.of R) (J.cocomplex.X j)
    exact CategoryTheory.Sheaf.relativeH'.subsingleton_succ_of_isFlasque (K.X j)
      (S.complInclusion ⊤) k
  let G := CategoryTheory.Sheaf.supportedSectionsFunctor S ⋙
    (sheafSections (Opens.grothendieckTopology (Spec (.of R))) AddCommGrpCat.{u}).obj
      (op (⊤ : Opens (Spec (.of R))))
  let e_ext : ((SheafOfModules.toSheaf (Spec (.of R)).ringCatSheaf).obj (tilde M)).supportedH
      S ⊤ i ≃+ ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homology i :=
    CochainComplex.extAddEquivHomologyOfResolution ι hι hι_ex hK hP G
      (supportedSectionsCorepresentableBy S ⊤) i
  let F := forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}
  let e_loc : (localCohomology I i).obj M ≅
      ((I.powerTorsionFunctor.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        J.cocomplex).homology i :=
    J.isoLocalCohomologyObj I i
  let e_f : F.obj (((I.powerTorsionFunctor.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        J.cocomplex).homology i) ≅
      (((I.powerTorsionFunctor ⋙ F).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        J.cocomplex).homology i :=
    (F.mapHomologicalComplexCompHomologyFunctorIso (ComplexShape.up ℕ) i).symm.app
      ((I.powerTorsionFunctor.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex) ≪≫
      (HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.up ℕ) i).mapIso
        ((Functor.mapHomologicalComplexCompIso (Iso.refl (I.powerTorsionFunctor ⋙ F))
          (ComplexShape.up ℕ)).app J.cocomplex)
  have hLHS_add : (tilde.functor (.of R) ⋙
      SheafOfModules.toSheaf (Spec (.of R)).ringCatSheaf ⋙
      CategoryTheory.Sheaf.supportedSectionsFunctor
        ⟨PrimeSpectrum.zeroLocus (I : Set R), PrimeSpectrum.isClosed_zeroLocus _⟩ ⋙
      (sheafSections (Opens.grothendieckTopology (Spec (.of R))) AddCommGrpCat.{u}).obj
        (op (⊤ : Opens (Spec (.of R))))).Additive :=
    { map_add := fun {X Y} f g ↦ by
        change G.map (T.map (f + g)) = G.map (T.map f) + G.map (T.map g)
        rw [hTAdd.map_add, G.map_add] }
  let e_nat : ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homology i ≅
      (((I.powerTorsionFunctor ⋙ F).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        J.cocomplex).homology i :=
    (HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.up ℕ) i).mapIso
      (((Functor.mapHomologicalComplexCompIso (Iso.refl (T ⋙ G))
          (ComplexShape.up ℕ)).app J.cocomplex) ≪≫
        (NatIso.mapHomologicalComplex (supportedSectionsSpecTildeNatIso I)
          (ComplexShape.up ℕ)).app J.cocomplex)
  let e_all : F.obj ((localCohomology I i).obj M) ≅
      ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homology i :=
    F.mapIso e_loc ≪≫ e_f ≪≫ e_nat.symm
  exact e_all.addCommGroupIsoToAddEquiv.trans e_ext.symm

/-- Type-level convenience form of `localCohomologyAddEquivSupportedH` for `M : Type u`. -/
def localCohomologyAddEquivSupportedHOfModule (I : Ideal R) (M : Type u) [AddCommGroup M]
    [Module R M] (i : ℕ) :
    (localCohomology I i).obj (ModuleCat.of R M) ≃+
      ((SheafOfModules.toSheaf (Spec (.of R)).ringCatSheaf).obj
        (tilde (ModuleCat.of R M))).supportedH
        ⟨PrimeSpectrum.zeroLocus (I : Set R), PrimeSpectrum.isClosed_zeroLocus _⟩ ⊤ i :=
  localCohomologyAddEquivSupportedH I (ModuleCat.of R M) i

end LocalCohomologyComparison

/-! ### Section 2: Local Spectrum Embedding, `tilde` Pullback, and `supportedH` Transport -/

section LocalSpectrumEmbedding

variable {R : Type u} [CommRing R]

/-- The range of `PrimeSpectrum.comap (algebraMap R (Localization.AtPrime p.asIdeal))` is
the generization locus `nhdsKer {p}`. -/
theorem localization_atPrime_comap_range (p : PrimeSpectrum R) :
    Set.range (PrimeSpectrum.comap (algebraMap R (Localization.AtPrime p.asIdeal))) =
      nhdsKer ({p} : Set (PrimeSpectrum R)) := by
  rw [PrimeSpectrum.localization_comap_range (Localization.AtPrime p.asIdeal) p.asIdeal.primeCompl]
  ext q
  rw [Set.mem_ofPred_eq, mem_nhdsKer_iff_specializes]
  simp only [Set.mem_singleton_iff, exists_eq_left, ← PrimeSpectrum.le_iff_specializes,
    Set.disjoint_left, SetLike.mem_coe, Ideal.primeCompl]
  constructor
  · intro h x hxq; by_contra hxp; exact h hxp hxq
  · intro h x hxp hxq; exact hxp (h hxq)

/-- The canonical homeomorphism between `PrimeSpectrum (Localization.AtPrime p.asIdeal)` and
the generization locus `nhdsKer {p} = {q | q.asIdeal ≤ p.asIdeal}` inside `PrimeSpectrum R`. -/
@[expose]
def primeSpectrumLocalizationAtPrimeHomeomorph (p : PrimeSpectrum R) :
    PrimeSpectrum (Localization.AtPrime p.asIdeal) ≃ₜ
      ↥(nhdsKer ({p} : Set (PrimeSpectrum R))) :=
  (PrimeSpectrum.localization_comap_isEmbedding (Localization.AtPrime p.asIdeal)
    p.asIdeal.primeCompl).toHomeomorph.trans
    (Homeomorph.setCongr (localization_atPrime_comap_range p))

@[simp]
theorem primeSpectrumLocalizationAtPrimeHomeomorph_apply_coe (p : PrimeSpectrum R)
    (q : PrimeSpectrum (Localization.AtPrime p.asIdeal)) :
    ((primeSpectrumLocalizationAtPrimeHomeomorph p q :
        ↥(nhdsKer ({p} : Set (PrimeSpectrum R)))) : PrimeSpectrum R) =
      PrimeSpectrum.comap (algebraMap R (Localization.AtPrime p.asIdeal)) q := rfl

@[simp]
theorem primeSpectrumLocalizationAtPrimeHomeomorph_closedPoint (p : PrimeSpectrum R) :
    primeSpectrumLocalizationAtPrimeHomeomorph p
        (IsLocalRing.closedPoint (Localization.AtPrime p.asIdeal)) =
      ⟨p, subset_nhdsKer (Set.mem_singleton p)⟩ := by
  ext x
  change x ∈ (PrimeSpectrum.comap (algebraMap R (Localization.AtPrime p.asIdeal))
    (IsLocalRing.closedPoint (Localization.AtPrime p.asIdeal))).asIdeal ↔ x ∈ p.asIdeal
  rw [PrimeSpectrum.comap_asIdeal]
  exact IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime p.asIdeal) p.asIdeal x

theorem primeSpectrumLocalizationAtPrimeHomeomorph_preimage_basicOpen (p : PrimeSpectrum R)
    (a : R) (s : p.asIdeal.primeCompl) :
    (primeSpectrumLocalizationAtPrimeHomeomorph p).symm ⁻¹'
        (PrimeSpectrum.basicOpen (Localization.mk a s) :
          Set (PrimeSpectrum (Localization.AtPrime p.asIdeal))) =
      Subtype.val ⁻¹' (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R)) := by
  ext ⟨q, hq⟩
  rw [Set.mem_preimage, Set.mem_preimage, SetLike.mem_coe, SetLike.mem_coe]
  have h1 : (primeSpectrumLocalizationAtPrimeHomeomorph p).symm ⟨q, hq⟩ ∈
      PrimeSpectrum.basicOpen (Localization.mk a s) ↔
      ⟨q, hq⟩ ∈ primeSpectrumLocalizationAtPrimeHomeomorph p ''
        (PrimeSpectrum.basicOpen (Localization.mk a s) :
          Set (PrimeSpectrum (Localization.AtPrime p.asIdeal))) :=
    ⟨fun h ↦ ⟨_, h, (primeSpectrumLocalizationAtPrimeHomeomorph p).apply_symm_apply ⟨q, hq⟩⟩,
      fun ⟨x, hx, hxq⟩ ↦ by
        rwa [← hxq, (primeSpectrumLocalizationAtPrimeHomeomorph p).symm_apply_apply]⟩
  rw [h1]
  constructor
  · rintro ⟨x, hx, hxq⟩
    have hx' : PrimeSpectrum.comap (algebraMap R (Localization.AtPrime p.asIdeal)) x = q :=
      congrArg Subtype.val hxq
    change q ∈ PrimeSpectrum.basicOpen a
    rw [← hx']
    simp only [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] at hx ⊢
    intro ha; apply hx
    have hfac : Localization.mk a s =
        (Localization.mk 1 s) * algebraMap R (Localization.AtPrime p.asIdeal) a := by
      rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul, mul_one]
    rw [hfac]; exact x.asIdeal.mul_mem_left _ ha
  · intro hqa
    obtain ⟨x, hx⟩ := (localization_atPrime_comap_range p).symm.subset hq
    refine ⟨x, ?_, Subtype.ext hx⟩
    simp only [PrimeSpectrum.mem_basicOpen] at hqa ⊢
    intro hmem; apply hqa
    rw [← hx, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
    have hmul := x.asIdeal.mul_mem_left (algebraMap R (Localization.AtPrime p.asIdeal) s.1) hmem
    have heq : algebraMap R (Localization.AtPrime p.asIdeal) s.1 * Localization.mk a s =
        algebraMap R (Localization.AtPrime p.asIdeal) a := by
      rw [Localization.mk_eq_mk', IsLocalization.mul_mk'_eq_mk'_of_mul,
        IsLocalization.mk'_mul_cancel_left]
    rwa [heq] at hmul

end LocalSpectrumEmbedding

section TildePullbackComparison

variable {R : Type u} [CommRing R]

private abbrev specStalk (M : ModuleCat.{u} R) (q : PrimeSpectrum R) :=
  TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := PrimeSpectrum.Top R)
    (moduleStructurePresheaf R M).presheaf q

private abbrev locStalk (p : PrimeSpectrum R) (M : ModuleCat.{u} R)
    (q : PrimeSpectrum (Localization.AtPrime p.asIdeal)) :=
  TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
    (X := PrimeSpectrum.Top (Localization.AtPrime p.asIdeal))
    (moduleStructurePresheaf (Localization.AtPrime p.asIdeal)
      (LocalizedModule p.asIdeal.primeCompl M)).presheaf q

private lemma toSheaf_map_tilde_smul_stalk (M : ModuleCat.{u} R) (q : PrimeSpectrum R) (r : R)
    (y : specStalk M q) :
    ((TopCat.Presheaf.stalkFunctor (X := PrimeSpectrum.Top R) AddCommGrpCat.{u} q).map
      ((SheafOfModules.toSheaf (Spec (.of R)).ringCatSheaf).map
        (tilde.map (r • 𝟙 M))).hom) y =
      r • y := by
  let φ_pre : (moduleStructurePresheaf R M).presheaf ⟶ (moduleStructurePresheaf R M).presheaf :=
    ((SheafOfModules.toSheaf (Spec (.of R)).ringCatSheaf).map (tilde.map (r • 𝟙 M))).hom
  change ((TopCat.Presheaf.stalkFunctor (X := PrimeSpectrum.Top R) AddCommGrpCat.{u} q).map
      φ_pre) y = r • y
  obtain ⟨U, hqU, s, hy⟩ :=
    TopCat.Presheaf.exists_germ_eq (C := AddCommGrpCat.{u}) (X := PrimeSpectrum.Top R)
      (moduleStructurePresheaf R M).presheaf y
  subst hy
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  let s' : (structureSheafInType R M).obj.obj (op U) := s
  have hs : (φ_pre.app (op U) s : (structureSheafInType R M).obj.obj (op U)) =
      algebraMap R ((structureSheafInType R R).obj.obj (op U)) r • s' := by
    apply Subtype.ext
    funext x
    induction hx : s'.1 x using LocalizedModule.induction_on with | h a t =>
    change LocalizedModule.map x.1.asIdeal.primeCompl (r • LinearMap.id) (s'.1 x) =
      (algebraMap R ((structureSheafInType R R).obj.obj (op U)) r).1 x • s'.1 x
    rw [hx, LocalizedModule.map_mk, LinearMap.smul_apply, LinearMap.id_apply]
    change LocalizedModule.mk (r • a) t =
      (algebraMap R (Localization.AtPrime x.1.asIdeal) r) • LocalizedModule.mk a t
    rw [algebraMap_smul, LocalizedModule.smul'_mk]
  let rU : (structurePresheafInCommRingCat R ⋙ forget₂ CommRingCat RingCat).obj (op U) :=
    algebraMap R ((structureSheafInType R R).obj.obj (op U)) r
  let s_mod : (moduleStructurePresheaf R M).obj (op U) := s
  have hs' : (φ_pre.app (op U) s : (moduleStructurePresheaf R M).obj (op U)) = rU • s_mod := hs
  have h1 : TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (X := PrimeSpectrum.Top R)
      (moduleStructurePresheaf R M).presheaf U q hqU (φ_pre.app (op U) s) =
      ((structurePresheafInCommRingCat R).germ U q hqU rU) •
        TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (X := PrimeSpectrum.Top R)
          (moduleStructurePresheaf R M).presheaf U q hqU s := by
    rw [hs']
    exact PresheafOfModules.germ_smul (M := moduleStructurePresheaf R M) q U hqU rU s_mod
  have h2 : (structurePresheafInCommRingCat R).germ U q hqU rU = StructureSheaf.toStalk R q r :=
    StructureSheaf.algebraMap_germ_apply U q hqU r
  exact h1.trans (by rw [h2]; rfl)

private def localizedStalkMap (p : PrimeSpectrum R) (M : ModuleCat.{u} R)
    (q : PrimeSpectrum (Localization.AtPrime p.asIdeal))
    [Module R (locStalk p M q)]
    [IsScalarTower R (Localization.AtPrime p.asIdeal) (locStalk p M q)] :
    M →ₗ[R] locStalk p M q where
  toFun m := StructureSheaf.toStalkₗ (Localization.AtPrime p.asIdeal)
    (LocalizedModule p.asIdeal.primeCompl M) q (LocalizedModule.mk m 1)
  map_add' m₁ m₂ := by
    change StructureSheaf.toStalkₗ (Localization.AtPrime p.asIdeal)
        (LocalizedModule p.asIdeal.primeCompl M) q
        (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M (m₁ + m₂)) = _
    rw [map_add, map_add]
    rfl
  map_smul' r m := by
    change StructureSheaf.toStalkₗ (Localization.AtPrime p.asIdeal)
        (LocalizedModule p.asIdeal.primeCompl M) q
        (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M (r • m)) =
      r • StructureSheaf.toStalkₗ (Localization.AtPrime p.asIdeal)
        (LocalizedModule p.asIdeal.primeCompl M) q (LocalizedModule.mk m 1)
    rw [map_smul, ← algebraMap_smul (Localization.AtPrime p.asIdeal) r, map_smul,
      LocalizedModule.mkLinearMap_apply, algebraMap_smul]

private lemma isLocalizedModule_comp_localization_atPrime (p : PrimeSpectrum R)
    (M : ModuleCat.{u} R) (q : PrimeSpectrum (Localization.AtPrime p.asIdeal))
    [Module R (locStalk p M q)]
    [IsScalarTower R (Localization.AtPrime p.asIdeal) (locStalk p M q)] :
    IsLocalizedModule (PrimeSpectrum.comap (algebraMap R (Localization.AtPrime p.asIdeal))
      q).asIdeal.primeCompl (localizedStalkMap p M q) := by
  let Rₚ := Localization.AtPrime p.asIdeal
  let q₀ : PrimeSpectrum R := PrimeSpectrum.comap (algebraMap R Rₚ) q
  let Mₚ := LocalizedModule p.asIdeal.primeCompl M
  let ι₂ := StructureSheaf.toStalkₗ Rₚ Mₚ q
  have hle : q₀.asIdeal ≤ p.asIdeal := by
    intro a ha
    by_contra hap
    have hunit : IsUnit (algebraMap R Rₚ a) :=
      IsLocalization.map_units (M := p.asIdeal.primeCompl) Rₚ ⟨a, hap⟩
    exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ha hunit)
  refine ⟨?_, ?_, ?_⟩
  · intro s
    rw [Module.End.isUnit_iff]
    have hs_mem : algebraMap R Rₚ s.1 ∈ q.asIdeal.primeCompl := fun hmem ↦ s.2 hmem
    have hunit := IsLocalizedModule.map_units ι₂ ⟨algebraMap R Rₚ s.1, hs_mem⟩
    rw [Module.End.isUnit_iff] at hunit
    convert hunit using 2
    ext z
    change s.1 • z = algebraMap R Rₚ s.1 • z
    exact (algebraMap_smul Rₚ s.1 z).symm
  · intro z
    obtain ⟨⟨x, t⟩, hxt⟩ := IsLocalizedModule.surj q.asIdeal.primeCompl ι₂ z
    induction x using LocalizedModule.induction_on with | h m u =>
    obtain ⟨⟨a, v⟩, hav⟩ := IsLocalization.surj p.asIdeal.primeCompl (t : Rₚ)
    have ha_mem : a ∈ q₀.asIdeal.primeCompl := fun ha ↦ by
      have ha_q : algebraMap R Rₚ a ∈ q.asIdeal := ha
      have hvt : (t : Rₚ) * algebraMap R Rₚ v ∈ q.asIdeal := by rw [hav]; exact ha_q
      rcases q.isPrime.mem_or_mem hvt with ht | hv
      · exact t.2 ht
      · exact v.2 (hle hv)
    have hu_mem : u.1 ∈ q₀.asIdeal.primeCompl := fun hu ↦ u.2 (hle hu)
    refine ⟨⟨v.1 • m, ⟨a * u.1, q₀.asIdeal.primeCompl.mul_mem ha_mem hu_mem⟩⟩, ?_⟩
    change (a * u.1) • z = ι₂ (LocalizedModule.mk (v.1 • m) 1)
    have hxt' : (t : Rₚ) • z = ι₂ (LocalizedModule.mk m u) := hxt
    have hsmul : (a * u.1) • z = algebraMap R Rₚ v.1 • ι₂ (LocalizedModule.mk m 1) := by
      have ht_eq : (t : Rₚ) * algebraMap R Rₚ v.1 = algebraMap R Rₚ a := hav
      calc (a * u.1) • z
          = algebraMap R Rₚ (a * u.1) • z := (algebraMap_smul Rₚ (a * u.1) z).symm
        _ = (algebraMap R Rₚ u.1 * algebraMap R Rₚ a) • z := by rw [map_mul, mul_comm]
        _ = algebraMap R Rₚ u.1 • (algebraMap R Rₚ a • z) := mul_smul _ _ _
        _ = algebraMap R Rₚ u.1 • ((algebraMap R Rₚ v.1 * (t : Rₚ)) • z) := by
            rw [mul_comm (algebraMap R Rₚ v.1) (t : Rₚ), ht_eq]
        _ = (algebraMap R Rₚ u.1 * algebraMap R Rₚ v.1) • ((t : Rₚ) • z) := by
            rw [mul_smul, mul_smul]
        _ = algebraMap R Rₚ v.1 • (algebraMap R Rₚ u.1 • ι₂ (LocalizedModule.mk m u)) := by
            rw [hxt', mul_comm (algebraMap R Rₚ u.1), mul_smul]
        _ = algebraMap R Rₚ v.1 • ι₂ (u.1 • LocalizedModule.mk m u) := by
            rw [← map_smul, ← algebraMap_smul Rₚ u.1]
        _ = algebraMap R Rₚ v.1 • ι₂ (LocalizedModule.mk m 1) := by
            rw [LocalizedModule.smul'_mk, ← Submonoid.smul_def u, LocalizedModule.mk_cancel]
    rw [hsmul, ← map_smul, algebraMap_smul, LocalizedModule.smul'_mk]
  · intro x₁ x₂ hx
    have hm : localizedStalkMap p M q (x₁ - x₂) = 0 := by rw [map_sub, sub_eq_zero]; exact hx
    obtain ⟨⟨t, ht⟩, htm⟩ := (IsLocalizedModule.eq_zero_iff q.asIdeal.primeCompl ι₂).mp hm
    obtain ⟨⟨a, v⟩, hav⟩ := IsLocalization.surj p.asIdeal.primeCompl t
    have ha_mem : a ∈ q₀.asIdeal.primeCompl := fun ha ↦ by
      have hvt : t * algebraMap R Rₚ v ∈ q.asIdeal := by rw [hav]; exact ha
      rcases q.isPrime.mem_or_mem hvt with ht' | hv
      · exact ht ht'
      · exact v.2 (hle hv)
    have ham : algebraMap R Rₚ a •
        LocalizedModule.mk (S := p.asIdeal.primeCompl) (x₁ - x₂) 1 = 0 := by
      rw [← hav, mul_comm, mul_smul, ← Submonoid.smul_def ⟨t, ht⟩, htm, smul_zero]
    rw [algebraMap_smul, LocalizedModule.smul'_mk, ← LocalizedModule.mkLinearMap_apply] at ham
    obtain ⟨u, hu⟩ := (IsLocalizedModule.eq_zero_iff p.asIdeal.primeCompl
      (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M)).mp ham
    refine ⟨⟨u.1 * a, q₀.asIdeal.primeCompl.mul_mem (fun hu' ↦ u.2 (hle hu')) ha_mem⟩, ?_⟩
    change (u.1 * a) • x₁ = (u.1 * a) • x₂
    rw [← sub_eq_zero, ← smul_sub (u.1 * a) x₁ x₂, mul_smul]
    exact hu

private lemma tilde_toOpen_eq_toOpenₗ (M : ModuleCat.{u} R) (m : M) :
    (tilde.toOpen (R := .of R) M ⊤ m :
      ((SheafOfModules.toSheaf (Spec (.of R)).ringCatSheaf).obj (tilde M)).obj.obj (op ⊤)) =
      StructureSheaf.toOpenₗ R M ⊤ m := by
  dsimp only [tilde.toOpen, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
  change ((tilde.modulesSpecToSheafIso (R := .of R) M).app (op ⊤)).inv
    (StructureSheaf.toOpenₗ R M ⊤ m) = _
  dsimp only [tilde.modulesSpecToSheafIso, NatIso.ofComponents_inv_app,
    LinearEquiv.toModuleIso_inv]
  rfl

/-- For any `p : PrimeSpectrum R` and `M : ModuleCat.{u} R`, the abelian sheaf pullback of
`(tilde M)` along `Spec (Localization.AtPrime p.asIdeal) ⟶ Spec (.of R)` is isomorphic to the
underlying abelian sheaf of `tilde (LocalizedModule p.asIdeal.primeCompl M)`. -/
def pullbackToSheafTildeIso (p : PrimeSpectrum R) (M : ModuleCat.{u} R) :
    (TopCat.Sheaf.pullback AddCommGrpCat.{u}
        (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.AtPrime p.asIdeal)))).base).obj
        ((SheafOfModules.toSheaf (Spec (.of R)).ringCatSheaf).obj (tilde M)) ≅
      (SheafOfModules.toSheaf
          (Spec (.of (Localization.AtPrime p.asIdeal))).ringCatSheaf).obj
        (tilde (ModuleCat.of (Localization.AtPrime p.asIdeal)
          (LocalizedModule p.asIdeal.primeCompl M))) := by
  let Rₚ := Localization.AtPrime p.asIdeal
  let φ : CommRingCat.of R ⟶ CommRingCat.of Rₚ := CommRingCat.ofHom (algebraMap R Rₚ)
  let f : Spec (.of Rₚ) ⟶ Spec (.of R) := Spec.map φ
  let toSh := TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf (Spec (.of R))
  let toShₚ := TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf (Spec (.of Rₚ))
  let F_R : TopCat.Sheaf AddCommGrpCat.{u} (Spec (.of R)).toTopCat := toSh.obj (tilde M)
  let Mₚ := ModuleCat.of Rₚ (LocalizedModule p.asIdeal.primeCompl M)
  let F₂ : TopCat.Sheaf AddCommGrpCat.{u} (Spec (.of Rₚ)).toTopCat := toShₚ.obj (tilde Mₚ)
  let ψ_mod : (Scheme.Modules.pullback f).obj (tilde M) ⟶ tilde Mₚ :=
    (tildeFunctorCompPullbackIso φ).hom.app M ≫
      tilde.map (M.extendScalarsLocalizationIso p.asIdeal.primeCompl).hom
  let Ψ : (TopCat.Sheaf.pullback AddCommGrpCat.{u} f.base).obj F_R ⟶ F₂ :=
    (Scheme.Hom.toSheafPullbackComparison f).app (tilde M) ≫ toShₚ.map ψ_mod
  have hΨ_iso : IsIso Ψ := by
    rw [TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso]
    intro q
    rw [ConcreteCategory.isIso_iff_bijective]
    let q_pt : PrimeSpectrum (Localization.AtPrime p.asIdeal) := q
    let q₀ : PrimeSpectrum R := f.base q
    let _ : Module R (locStalk p M q_pt) :=
      Module.compHom (locStalk p M q_pt) (algebraMap R (Localization.AtPrime p.asIdeal))
    let _ : IsScalarTower R (Localization.AtPrime p.asIdeal) (locStalk p M q_pt) :=
      ⟨fun r a z ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
    let e₁ : F_R.presheaf.stalk (f.base q) ≅
        ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f.base).obj F_R).presheaf.stalk q :=
      TopCat.Sheaf.stalkPullbackIso f.base F_R q
    let σ := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} q).map Ψ.hom
    have hcomp_bij : Function.Bijective (e₁.hom ≫ σ) → Function.Bijective σ := fun h ↦ by
      rw [← ConcreteCategory.isIso_iff_bijective] at h ⊢
      exact IsIso.of_isIso_comp_left e₁.hom σ
    refine hcomp_bij ?_
    have heq_pull (r : R) : e₁.hom ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} q).map
          ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f.base).map
            (toSh.map (tilde.map (r • 𝟙 M)))).hom =
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f.base q)).map
          (toSh.map (tilde.map (r • 𝟙 M))).hom ≫ e₁.hom := by
      let α : F_R ⟶ F_R := toSh.map (tilde.map (r • 𝟙 M))
      apply TopCat.Presheaf.stalk_hom_ext F_R.presheaf
      intro U hqU
      let η := (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f.base).unit.app F_R
      let gF := F_R.presheaf.germ U (f.base q) hqU
      let gP := ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f.base).obj F_R).presheaf.germ
        ((Opens.map f.base).obj U) q hqU
      let mP := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} q).map
        ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f.base).map α).hom
      let mF := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f.base q)).map α.hom
      have hunit := congrArg (fun τ ↦ τ.hom.app (op U))
        ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f.base).unit.naturality α)
      have s1 : gF ≫ (e₁.hom ≫ mP) = (gF ≫ e₁.hom) ≫ mP := (Category.assoc _ _ _).symm
      have s2 : (gF ≫ e₁.hom) ≫ mP = η.hom.app (op U) ≫ (gP ≫ mP) :=
        (congrArg (· ≫ mP) (TopCat.Sheaf.germ_stalkPullbackIso_hom f.base F_R q U hqU)).trans
          (Category.assoc _ _ _)
      have s3 : η.hom.app (op U) ≫ (gP ≫ mP) =
          (η.hom.app (op U) ≫ ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f.base).map α).hom.app
            (op ((Opens.map f.base).obj U))) ≫ gP :=
        (congrArg (η.hom.app (op U) ≫ ·) (TopCat.Presheaf.stalkFunctor_map_germ
          ((Opens.map f.base).obj U) q hqU _)).trans (Category.assoc _ _ _).symm
      have s4 := congrArg (· ≫ gP) hunit.symm
      have s5 : (α.hom.app (op U) ≫ η.hom.app (op U)) ≫ gP = α.hom.app (op U) ≫ (gF ≫ e₁.hom) :=
        (Category.assoc _ _ _).trans (congrArg (α.hom.app (op U) ≫ ·)
          (TopCat.Sheaf.germ_stalkPullbackIso_hom f.base F_R q U hqU).symm)
      have s6 : α.hom.app (op U) ≫ (gF ≫ e₁.hom) = gF ≫ (mF ≫ e₁.hom) :=
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e₁.hom)
          (TopCat.Presheaf.stalkFunctor_map_germ U (f.base q) hqU α.hom).symm).trans
          (Category.assoc _ _ _))
      exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))
    have h_nat_ψ (r : R) :
        (TopCat.Sheaf.pullback AddCommGrpCat.{u} f.base).map (toSh.map (tilde.map (r • 𝟙 M))) ≫ Ψ =
        Ψ ≫ toShₚ.map (tilde.map (φ.hom r • 𝟙 Mₚ)) := by
      have h1 := (Scheme.Hom.toSheafPullbackComparison f).naturality (tilde.map (r • 𝟙 M))
      have h3 : (ModuleCat.extendScalars φ.hom).map (r • 𝟙 M) ≫
          (M.extendScalarsLocalizationIso p.asIdeal.primeCompl).hom =
          (M.extendScalarsLocalizationIso p.asIdeal.primeCompl).hom ≫ (φ.hom r • 𝟙 Mₚ) := by
        rw [ModuleCat.extendScalars_map_smul_id]
        exact ModuleCat.hom_ext <| LinearMap.ext fun x ↦
          map_smul (M.extendScalarsLocalizationIso p.asIdeal.primeCompl).hom.hom (φ.hom r) x
      have h2 := (tildeFunctorCompPullbackIso φ).hom.naturality (r • 𝟙 M)
      have h234 : (Scheme.Modules.pullback f).map (tilde.map (r • 𝟙 M)) ≫ ψ_mod =
          ψ_mod ≫ tilde.map (φ.hom r • 𝟙 Mₚ) :=
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h2).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) ((tilde.map_comp _ _).symm.trans
            ((congrArg tilde.map h3).trans (tilde.map_comp _ _)))).trans
          (Category.assoc _ _ _).symm)))
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((toShₚ.map_comp _ _).symm.trans
          ((congrArg toShₚ.map h234).trans (toShₚ.map_comp _ _)))).trans
        (Category.assoc _ _ _).symm)))
    let g_lin : specStalk M q₀ →ₗ[R] locStalk p M q_pt :=
      { toFun := e₁.hom ≫ σ
        map_add' := map_add _
        map_smul' := fun r y ↦ by
          let y₀ : F_R.presheaf.stalk (f.base q) := y
          let ry₀ : F_R.presheaf.stalk (f.base q) := r • y
          let y₂ : locStalk p M q_pt := σ (e₁.hom y₀)
          have hr_lhs : (e₁.hom ≫ σ) (r • y) = σ (e₁.hom ry₀) := rfl
          have hr_rhs : (r • y₂ : locStalk p M q_pt) =
              algebraMap R (Localization.AtPrime p.asIdeal) r • y₂ :=
            (algebraMap_smul (Localization.AtPrime p.asIdeal) r y₂).symm
          change (e₁.hom ≫ σ) (r • y) = (r • y₂ : locStalk p M q_pt)
          rw [hr_lhs, hr_rhs]
          let α : F_R ⟶ F_R := toSh.map (tilde.map (r • 𝟙 M))
          have hr_stalk : ry₀ =
              (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f.base q)).map α.hom y₀ :=
            (toSheaf_map_tilde_smul_stalk M q₀ r y).symm
          have h_app := ConcreteCategory.congr_hom (congrArg (fun τ ↦
            (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} q).map τ.hom) (h_nat_ψ r)) (e₁.hom y₀)
          have h_lhs : σ (((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} q).map
              ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f.base).map α).hom) (e₁.hom y₀)) =
              ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} q).map
                (((TopCat.Sheaf.pullback AddCommGrpCat.{u} f.base).map α ≫ Ψ).hom))
                (e₁.hom y₀) :=
            (ConcreteCategory.comp_apply _ _ _).symm.trans (ConcreteCategory.congr_hom
              ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} q).map_comp _ _).symm (e₁.hom y₀))
          have h_rhs : ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} q).map
                ((Ψ ≫ toShₚ.map (tilde.map (φ.hom r • 𝟙 Mₚ))).hom)) (e₁.hom y₀) =
              ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} q).map
                (toShₚ.map (tilde.map (φ.hom r • 𝟙 Mₚ))).hom) y₂ :=
            (ConcreteCategory.congr_hom
              ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} q).map_comp _ _) (e₁.hom y₀)).trans
              (ConcreteCategory.comp_apply _ _ _)
          have h_pull_eq : σ (e₁.hom ry₀) =
              ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} q).map
                (toShₚ.map (tilde.map (φ.hom r • 𝟙 Mₚ))).hom) y₂ := by
            rw [hr_stalk]
            exact ((congrArg σ (ConcreteCategory.congr_hom (heq_pull r) y₀)).symm.trans
              ((ConcreteCategory.comp_apply _ _ _).symm.trans
                (h_lhs.trans (h_app.trans h_rhs))) : _)
          exact h_pull_eq.trans (toSheaf_map_tilde_smul_stalk
            (M := ModuleCat.of (Localization.AtPrime p.asIdeal)
              (LocalizedModule p.asIdeal.primeCompl M)) q_pt (φ.hom r) y₂) }
    let ι₁ : M →ₗ[R] specStalk M q₀ := StructureSheaf.toStalkₗ R M q₀
    let h_map : M →ₗ[R] locStalk p M q_pt := localizedStalkMap p M q_pt
    have : IsLocalizedModule q₀.asIdeal.primeCompl ι₁ :=
      inferInstanceAs (IsLocalizedModule q₀.asIdeal.primeCompl (StructureSheaf.toStalkₗ R M q₀))
    have : IsLocalizedModule q₀.asIdeal.primeCompl h_map :=
      isLocalizedModule_comp_localization_atPrime p M q_pt
    have hcomm : g_lin.comp ι₁ = h_map := by
      ext m
      let h_top : q ∈ (Opens.map f.base).obj (⊤ : Opens (Spec (.of R)).toTopCat) := trivial
      have h1 : (g_lin.comp ι₁) m =
          σ (e₁.hom (F_R.presheaf.germ ⊤ (f.base q) h_top (StructureSheaf.toOpenₗ R M ⊤ m))) :=
        rfl
      have h2 : h_map m = TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
          (X := PrimeSpectrum.Top (Localization.AtPrime p.asIdeal))
          (moduleStructurePresheaf (Localization.AtPrime p.asIdeal)
            (LocalizedModule p.asIdeal.primeCompl M)).presheaf
          ⊤ q_pt trivial (StructureSheaf.toOpenₗ (Localization.AtPrime p.asIdeal)
            (LocalizedModule p.asIdeal.primeCompl M) ⊤ (LocalizedModule.mk m 1)) := by
        dsimp only [h_map, localizedStalkMap, LinearMap.coe_mk, AddHom.coe_mk,
          StructureSheaf.toStalkₗ]; rfl
      rw [h1, h2]
      have h_eq_germ : e₁.hom (F_R.presheaf.germ ⊤ (f.base q) h_top
            (StructureSheaf.toOpenₗ R M ⊤ m)) =
          ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f.base).obj F_R).presheaf.germ
            ((Opens.map f.base).obj ⊤) q h_top
            (((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u}
              f.base).unit.app F_R).hom.app (op ⊤) (StructureSheaf.toOpenₗ R M ⊤ m)) :=
        (ConcreteCategory.comp_apply _ _ _).symm.trans ((ConcreteCategory.congr_hom
          (TopCat.Sheaf.germ_stalkPullbackIso_hom f.base F_R q ⊤ h_top)
          (StructureSheaf.toOpenₗ R M ⊤ m)).trans (ConcreteCategory.comp_apply _ _ _))
      have h_nat_germ : ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} q).map Ψ.hom)
            (((TopCat.Sheaf.pullback AddCommGrpCat.{u} f.base).obj F_R).presheaf.germ
              ((Opens.map f.base).obj ⊤) q h_top
              (((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u}
                f.base).unit.app F_R).hom.app (op ⊤) (StructureSheaf.toOpenₗ R M ⊤ m))) =
          F₂.presheaf.germ ((Opens.map f.base).obj ⊤) q h_top
            (Ψ.hom.app (op ((Opens.map f.base).obj ⊤))
              (((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u}
                f.base).unit.app F_R).hom.app (op ⊤) (StructureSheaf.toOpenₗ R M ⊤ m))) :=
        ConcreteCategory.congr_hom
          (TopCat.Presheaf.stalkFunctor_map_germ ((Opens.map f.base).obj ⊤) q h_top Ψ.hom) _
      have hsec : Ψ.hom.app (op ((Opens.map f.base).obj ⊤))
          (((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u}
            f.base).unit.app F_R).hom.app (op ⊤) (StructureSheaf.toOpenₗ R M ⊤ m)) =
          StructureSheaf.toOpenₗ (Localization.AtPrime p.asIdeal)
            (LocalizedModule p.asIdeal.primeCompl M) ⊤ (LocalizedModule.mk m 1) := by
        have h_in : (StructureSheaf.toOpenₗ R M ⊤ m : F_R.obj.obj (op ⊤)) =
            tilde.toOpen (R := .of R) M ⊤ m := (tilde_toOpen_eq_toOpenₗ M m).symm
        have h_unit := congrArg (fun τ ↦ τ.hom.app (op ⊤) (StructureSheaf.toOpenₗ R M ⊤ m))
          (Scheme.Hom.toSheafPullbackComparison_unit f (tilde M))
        have h_unit_in := congrArg (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
          (tilde M)).val.app (op ⊤)) h_in
        have h_psi : Ψ.hom.app (op ((Opens.map f.base).obj ⊤))
            (((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u}
              f.base).unit.app F_R).hom.app (op ⊤) (StructureSheaf.toOpenₗ R M ⊤ m)) =
            (tilde.map (M.extendScalarsLocalizationIso p.asIdeal.primeCompl).hom).val.app (op ⊤)
              (((tildeFunctorCompPullbackIso φ).hom.app M).val.app (op ⊤)
                (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (tilde M)).val.app
                  (op ⊤) (tilde.toOpen (R := .of R) M ⊤ m))) :=
          congrArg ((toShₚ.map ψ_mod).hom.app (op ⊤)) (h_unit.symm.trans h_unit_in)
        open scoped ChangeOfRings in
        have h_u1 := tildeFunctorCompPullbackIso_hom_app_unit_toOpen φ M m
        open scoped ChangeOfRings in
        have h_u2 := tilde_map_val_app_toOpen (R := .of Rₚ)
          (M := (ModuleCat.extendScalars φ.hom).obj M) (N := Mₚ)
          (M.extendScalarsLocalizationIso p.asIdeal.primeCompl).hom ⊤ ((1 : Rₚ) ⊗ₜ[R, φ.hom] m)
        open scoped ChangeOfRings in
        have h_u3 : (M.extendScalarsLocalizationIso p.asIdeal.primeCompl).hom
            ((1 : Rₚ) ⊗ₜ[R, φ.hom] m) = LocalizedModule.mk m 1 :=
          ModuleCat.extendScalarsLocalizationIso_hom_one_tmul M p.asIdeal.primeCompl m
        have h_out :
            ((tilde.map (M.extendScalarsLocalizationIso p.asIdeal.primeCompl).hom).val.app
                (op ⊤) (((tildeFunctorCompPullbackIso φ).hom.app M).val.app (op ⊤)
                  (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (tilde M)).val.app
                    (op ⊤) (tilde.toOpen (R := .of R) M ⊤ m)))) =
              tilde.toOpen (R := .of Rₚ) Mₚ ⊤ (LocalizedModule.mk m 1) := by
          rw [h_u1, h_u2, h_u3]
        exact h_psi.trans (h_out.trans (tilde_toOpen_eq_toOpenₗ Mₚ (LocalizedModule.mk m 1)))
      exact (congrArg σ h_eq_germ).trans (h_nat_germ.trans (congrArg
        (TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
          (X := PrimeSpectrum.Top (Localization.AtPrime p.asIdeal))
          (moduleStructurePresheaf (Localization.AtPrime p.asIdeal)
            (LocalizedModule p.asIdeal.primeCompl M)).presheaf ⊤ q_pt trivial) hsec))
    have h_eq : g_lin =
        (IsLocalizedModule.linearEquiv q₀.asIdeal.primeCompl ι₁ h_map).toLinearMap :=
      IsLocalizedModule.ext q₀.asIdeal.primeCompl ι₁ (IsLocalizedModule.map_units h_map)
        (by ext m; simp [hcomm])
    change Function.Bijective g_lin
    rw [h_eq]
    exact (IsLocalizedModule.linearEquiv q₀.asIdeal.primeCompl ι₁ h_map).bijective
  exact @asIso _ _ _ _ Ψ hΨ_iso

end TildePullbackComparison

end AlgebraicGeometry

namespace CategoryTheory.Sheaf

section HomeomorphTransport

private noncomputable def sheafPushforwardId (X : TopCat.{u}) :
    TopCat.Sheaf.pushforward AddCommGrpCat.{u} (𝟙 X) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun F ↦ ObjectProperty.isoMk _ (TopCat.Presheaf.Pushforward.id F.1))
    (fun _ ↦ by ext; rfl)

private noncomputable def sheafPushforwardComp {X Y Z : TopCat.{u}} (g : X ⟶ Y) (h : Y ⟶ Z) :
    TopCat.Sheaf.pushforward AddCommGrpCat.{u} (g ≫ h) ≅
      TopCat.Sheaf.pushforward AddCommGrpCat.{u} g ⋙
        TopCat.Sheaf.pushforward AddCommGrpCat.{u} h :=
  NatIso.ofComponents (fun F ↦ ObjectProperty.isoMk _ (TopCat.Presheaf.Pushforward.comp g h F.1))
    (fun _ ↦ by ext; rfl)

private noncomputable def sheafPullbackId (X : TopCat.{u}) :
    TopCat.Sheaf.pullback AddCommGrpCat.{u} (𝟙 X) ≅ 𝟭 _ :=
  Adjunction.leftAdjointUniq
    ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} (𝟙 X)).ofNatIsoRight
      (sheafPushforwardId X)) Adjunction.id

private noncomputable def sheafPullbackComp {X Y Z : TopCat.{u}} (g : X ⟶ Y) (h : Y ⟶ Z) :
    TopCat.Sheaf.pullback AddCommGrpCat.{u} (g ≫ h) ≅
      TopCat.Sheaf.pullback AddCommGrpCat.{u} h ⋙
        TopCat.Sheaf.pullback AddCommGrpCat.{u} g :=
  Adjunction.leftAdjointUniq
    ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} (g ≫ h)).ofNatIsoRight
      (sheafPushforwardComp g h))
    ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} h).comp
      (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} g))

private noncomputable def sheafPullbackCongr {X Y : TopCat.{u}} {g₁ g₂ : X ⟶ Y} (h : g₁ = g₂) :
    TopCat.Sheaf.pullback AddCommGrpCat.{u} g₁ ≅ TopCat.Sheaf.pullback AddCommGrpCat.{u} g₂ :=
  eqToIso (h ▸ rfl)

private noncomputable def sheafPullbackEquivalence {X Y : TopCat.{u}} (e : X ≅ Y) :
    Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u} ≌
      Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  let pb := TopCat.Sheaf.pullback AddCommGrpCat.{u} e.hom
  let pbInv := TopCat.Sheaf.pullback AddCommGrpCat.{u} e.inv
  Equivalence.mk pb pbInv
    ((sheafPullbackId Y).symm ≪≫ (sheafPullbackCongr e.inv_hom_id).symm ≪≫
      sheafPullbackComp e.inv e.hom)
    ((sheafPullbackComp e.hom e.inv).symm ≪≫ sheafPullbackCongr e.hom_inv_id ≪≫
      sheafPullbackId X)

private noncomputable def pullbackRelativeFreeYonedaIso {X Y : TopCat.{u}} (f : X ⟶ Y)
    (S : Closeds Y) (W : Opens Y) :
    (TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj
        (relativeFreeYonedaSheaf (Opens.grothendieckTopology Y) (S.complInclusion W)) ≅
      relativeFreeYonedaSheaf (Opens.grothendieckTopology X)
        ((S.preimage f.hom.continuous).complInclusion ((Opens.map f).obj W)) := by
  let J_Y := Opens.grothendieckTopology Y
  let J_X := Opens.grothendieckTopology X
  let pb : Sheaf J_Y AddCommGrpCat.{u} ⥤ Sheaf J_X AddCommGrpCat.{u} :=
    (Opens.map f).sheafPullback AddCommGrpCat.{u} J_Y J_X
  have : PreservesColimitsOfSize.{0, 0} pb :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u}
      f).leftAdjoint_preservesColimits.{0, 0}
  let c := (Opens.map f).freeYonedaSheafToSheafPullback J_Y J_X
  let S' : Closeds X := S.preimage f.hom.continuous
  let W' : Opens X := (Opens.map f).obj W
  have heq : (Opens.map f).obj (W ⊓ S.compl) = W' ⊓ S'.compl := rfl
  let e1 : pb.obj (relativeFreeYonedaSheaf J_Y (S.complInclusion W)) ≅
      cokernel (pb.map ((freeYonedaSheafFunctor J_Y).map (S.complInclusion W))) :=
    PreservesCokernel.iso pb ((freeYonedaSheafFunctor J_Y).map (S.complInclusion W))
  let eL : pb.obj ((freeYonedaSheafFunctor J_Y).obj (W ⊓ S.compl)) ≅
      (freeYonedaSheafFunctor J_X).obj (W' ⊓ S'.compl) :=
    (asIso (c.app (W ⊓ S.compl))).symm ≪≫ (freeYonedaSheafFunctor J_X).mapIso (eqToIso heq)
  let eR : pb.obj ((freeYonedaSheafFunctor J_Y).obj W) ≅ (freeYonedaSheafFunctor J_X).obj W' :=
    (asIso (c.app W)).symm
  have hcomm : pb.map ((freeYonedaSheafFunctor J_Y).map (S.complInclusion W)) ≫ eR.hom =
      eL.hom ≫ (freeYonedaSheafFunctor J_X).map (S'.complInclusion W') := by
    let isoW := asIso (c.app W); let isoWS := asIso (c.app (W ⊓ S.compl))
    have hnat : (freeYonedaSheafFunctor J_X).map ((Opens.map f).map (S.complInclusion W)) ≫
        isoW.hom = isoWS.hom ≫ pb.map ((freeYonedaSheafFunctor J_Y).map (S.complInclusion W)) :=
      c.naturality (S.complInclusion W)
    have h_inv : pb.map ((freeYonedaSheafFunctor J_Y).map (S.complInclusion W)) ≫ isoW.inv =
        isoWS.inv ≫ (freeYonedaSheafFunctor J_X).map ((Opens.map f).map (S.complInclusion W)) := by
      rw [Iso.comp_inv_eq, Category.assoc, hnat, Iso.inv_hom_id_assoc]
    have heR : eR.hom = isoW.inv := rfl
    have heL : eL.hom = isoWS.inv ≫ (freeYonedaSheafFunctor J_X).map (eqToIso heq).hom := rfl
    rw [heR, heL, h_inv, Category.assoc, ← (freeYonedaSheafFunctor J_X).map_comp]; congr 2
  exact e1 ≪≫ cokernel.mapIso _ _ eL eR hcomm

/-- Transport of cohomology with closed supports along an isomorphism in `TopCat.{u}`. -/
def supportedHTopCatIsoEquiv {X Y : TopCat.{u}} (e : X ≅ Y)
    (F : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u})
    (S : Closeds Y) (W : Opens Y) (n : ℕ) :
    F.supportedH S W n ≃+
      ((TopCat.Sheaf.pullback AddCommGrpCat.{u} e.hom).obj F).supportedH
        (S.preimage e.hom.hom.continuous) ((Opens.map e.hom).obj W) n := by
  let pb := TopCat.Sheaf.pullback AddCommGrpCat.{u} e.hom
  let pbInv := TopCat.Sheaf.pullback AddCommGrpCat.{u} e.inv
  let eqv := sheafPullbackEquivalence e
  have : RepresentablyFlat (Opens.map e.hom) :=
    _root_.CategoryTheory.flat_of_preservesFiniteLimits _
  have : RepresentablyFlat (Opens.map e.inv) :=
    _root_.CategoryTheory.flat_of_preservesFiniteLimits _
  have : PreservesFiniteLimits pb :=
    Functor.sheafPullbackConstruction.preservesFiniteLimits (Opens.map e.hom) AddCommGrpCat.{u} _ _
  have : PreservesFiniteLimits pbInv :=
    Functor.sheafPullbackConstruction.preservesFiniteLimits (Opens.map e.inv) AddCommGrpCat.{u} _ _
  have : pb.Additive := Functor.additive_of_preserves_binary_products pb
  have : pbInv.Additive := Functor.additive_of_preserves_binary_products pbInv
  have : PreservesColimitsOfSize.{0, 0} pb :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u}
      e.hom).leftAdjoint_preservesColimits.{0, 0}
  have : PreservesFiniteColimits pb := inferInstance
  have : PreservesColimitsOfSize.{0, 0} pbInv :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u}
      e.inv).leftAdjoint_preservesColimits.{0, 0}
  have : PreservesFiniteColimits pbInv := inferInstance
  have : eqv.functor.Additive := inferInstanceAs pb.Additive
  have : eqv.inverse.Additive := inferInstanceAs pbInv.Additive
  have : PreservesFiniteLimits eqv.functor := inferInstanceAs (PreservesFiniteLimits pb)
  have : PreservesFiniteColimits eqv.functor := inferInstanceAs (PreservesFiniteColimits pb)
  have : PreservesFiniteLimits eqv.inverse := inferInstanceAs (PreservesFiniteLimits pbInv)
  have : PreservesFiniteColimits eqv.inverse := inferInstanceAs (PreservesFiniteColimits pbInv)
  let P := relativeFreeYonedaSheaf (Opens.grothendieckTopology Y) (S.complInclusion W)
  let e_unit : Ext P F n ≃+ Ext P (eqv.inverse.obj (eqv.functor.obj F)) n :=
    TauCeti.extAddEquivOfIso (Iso.refl P) (eqv.unitIso.app F) n
  let e_adj : Ext (eqv.functor.obj P) (eqv.functor.obj F) n ≃+
      Ext P (eqv.inverse.obj (eqv.functor.obj F)) n := eqv.toAdjunction.extEquiv
  let e_obj : pb.obj P ≅ relativeFreeYonedaSheaf (Opens.grothendieckTopology X)
      ((S.preimage e.hom.hom.continuous).complInclusion ((Opens.map e.hom).obj W)) :=
    pullbackRelativeFreeYonedaIso e.hom S W
  let e_P : Ext (pb.obj P) (pb.obj F) n ≃+
      ((TopCat.Sheaf.pullback AddCommGrpCat.{u} e.hom).obj F).supportedH
        (S.preimage e.hom.hom.continuous) ((Opens.map e.hom).obj W) n :=
    TauCeti.extAddEquivOfIso e_obj (Iso.refl (pb.obj F)) n
  exact e_unit.trans (e_adj.symm.trans e_P)

/-- Functorial transport of cohomology with closed supports along a homeomorphism `e : X ≃ₜ Y`. -/
def supportedHHomeomorphEquiv {X Y : TopCat.{u}} (e : X ≃ₜ Y)
    (F : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u})
    (S : Closeds Y) (W : Opens Y) (n : ℕ) :
    F.supportedH S W n ≃+
      ((TopCat.Sheaf.pullback AddCommGrpCat.{u} (TopCat.ofHom (e : ContinuousMap X Y))).obj
        F).supportedH (S.preimage e.continuous)
        ((Opens.map (TopCat.ofHom (e : ContinuousMap X Y))).obj W) n :=
  supportedHTopCatIsoEquiv (TopCat.isoOfHomeo e) F S W n

end HomeomorphTransport

end CategoryTheory.Sheaf

namespace AlgebraicGeometry

section LocalPullbackComparison

/-- The point `⟨p, ...⟩` is closed in the subspace `nhdsKer ({p} : Set (PrimeSpectrum R))`. -/
theorem isClosed_singleton_nhdsKer {R : Type u} [CommRing R] (p : PrimeSpectrum R) :
    IsClosed ({(⟨p, subset_nhdsKer (Set.mem_singleton p)⟩ :
      ↥(nhdsKer ({p} : Set (PrimeSpectrum R))))} :
      Set ↥(nhdsKer ({p} : Set (PrimeSpectrum R)))) := by
  let e := primeSpectrumLocalizationAtPrimeHomeomorph p
  have himg : e '' {IsLocalRing.closedPoint (Localization.AtPrime p.asIdeal)} =
      {(⟨p, subset_nhdsKer (Set.mem_singleton p)⟩ :
        ↥(nhdsKer ({p} : Set (PrimeSpectrum R))))} := by
    rw [Set.image_singleton, primeSpectrumLocalizationAtPrimeHomeomorph_closedPoint]
  rw [← himg]; exact e.isClosed_image.mpr (IsLocalRing.isClosed_singleton_closedPoint _)

/-- Over a Noetherian commutative ring `R`, for `p : PrimeSpectrum R` and `M : ModuleCat.{u} R`,
the cohomology `H^i_{{p}}(nhdsKer {p}, j⁻¹ M~)` with support at the closed point `p` agrees
additively with `localCohomology (IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal)) i`
applied to `LocalizedModule p.asIdeal.primeCompl M`. -/
def pullbackNhdsKerSupportedHEquiv {R : Type u} [CommRing R] [IsNoetherianRing R]
    (p : PrimeSpectrum R) (M : ModuleCat.{u} R) (i : ℕ) :
    let j : TopCat.of ↥(nhdsKer ({p} : Set (PrimeSpectrum R))) ⟶ (Spec (.of R)).toTopCat :=
      TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    let p₀ : ↥(nhdsKer ({p} : Set (PrimeSpectrum R))) := ⟨p, subset_nhdsKer (Set.mem_singleton p)⟩
    ((TopCat.Sheaf.pullback AddCommGrpCat.{u} j).obj
        ((SheafOfModules.toSheaf (Spec (.of R)).ringCatSheaf).obj (tilde M))).supportedH
        ⟨{p₀}, isClosed_singleton_nhdsKer p⟩ ⊤ i ≃+
      (localCohomology (IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal)) i).obj
        (ModuleCat.of (Localization.AtPrime p.asIdeal)
          (LocalizedModule p.asIdeal.primeCompl M)) := by
  intro j p₀
  let Rₚ := Localization.AtPrime p.asIdeal
  let φ : CommRingCat.of R ⟶ CommRingCat.of Rₚ := CommRingCat.ofHom (algebraMap R Rₚ)
  let f : Spec (.of Rₚ) ⟶ Spec (.of R) := Spec.map φ
  let F_R := (SheafOfModules.toSheaf (Spec (.of R)).ringCatSheaf).obj (tilde M)
  let eTop : (Spec (.of Rₚ)).toTopCat ≅ TopCat.of ↥(nhdsKer ({p} : Set (PrimeSpectrum R))) :=
    TopCat.isoOfHomeo (primeSpectrumLocalizationAtPrimeHomeomorph p)
  let S₀ : Closeds (TopCat.of ↥(nhdsKer ({p} : Set (PrimeSpectrum R)))) :=
    ⟨{p₀}, isClosed_singleton_nhdsKer p⟩
  let e₁ := CategoryTheory.Sheaf.supportedHTopCatIsoEquiv eTop
    ((TopCat.Sheaf.pullback AddCommGrpCat.{u} j).obj F_R) S₀ ⊤ i
  have hej : eTop.hom ≫ j = f.base := by ext q; rfl
  let e_sheaf : (TopCat.Sheaf.pullback AddCommGrpCat.{u} eTop.hom).obj
        ((TopCat.Sheaf.pullback AddCommGrpCat.{u} j).obj F_R) ≅
      (SheafOfModules.toSheaf (Spec (.of Rₚ)).ringCatSheaf).obj
        (tilde (ModuleCat.of Rₚ (LocalizedModule p.asIdeal.primeCompl M))) :=
    (CategoryTheory.Sheaf.sheafPullbackComp eTop.hom j).symm.app F_R ≪≫
      (CategoryTheory.Sheaf.sheafPullbackCongr hej).app F_R ≪≫ pullbackToSheafTildeIso p M
  let S_max : Closeds (Spec (.of Rₚ)) :=
    ⟨PrimeSpectrum.zeroLocus (IsLocalRing.maximalIdeal Rₚ : Set Rₚ),
      PrimeSpectrum.isClosed_zeroLocus _⟩
  have hS_eq : S₀.preimage eTop.hom.hom.continuous = S_max := by
    ext q
    change eTop.hom q = p₀ ↔ (IsLocalRing.maximalIdeal Rₚ : Set Rₚ) ⊆ (q : PrimeSpectrum Rₚ).asIdeal
    constructor
    · intro hq
      have hq' : primeSpectrumLocalizationAtPrimeHomeomorph p q =
          primeSpectrumLocalizationAtPrimeHomeomorph p (IsLocalRing.closedPoint Rₚ) :=
        hq.trans (primeSpectrumLocalizationAtPrimeHomeomorph_closedPoint p).symm
      rw [(primeSpectrumLocalizationAtPrimeHomeomorph p).injective hq']; rfl
    · intro hq
      have hmax : q.asIdeal = IsLocalRing.maximalIdeal Rₚ :=
        ((IsLocalRing.maximalIdeal.isMaximal Rₚ).eq_of_le q.isPrime.ne_top hq).symm
      rw [show q = IsLocalRing.closedPoint Rₚ from PrimeSpectrum.ext hmax]
      exact primeSpectrumLocalizationAtPrimeHomeomorph_closedPoint p
  have hW_eq : (Opens.map eTop.hom).obj (⊤ : Opens _) = ⊤ := rfl
  let P_loc := relativeFreeYonedaSheaf (Opens.grothendieckTopology (Spec (.of Rₚ)))
    (S_max.complInclusion ⊤)
  let P_pre := relativeFreeYonedaSheaf (Opens.grothendieckTopology (Spec (.of Rₚ)))
    ((S₀.preimage eTop.hom.hom.continuous).complInclusion ((Opens.map eTop.hom).obj ⊤))
  have hP_eq : P_pre = P_loc := by
    dsimp only [P_pre, P_loc]
    rw [hS_eq, hW_eq]
  let e₂ : ((TopCat.Sheaf.pullback AddCommGrpCat.{u} eTop.hom).obj
        ((TopCat.Sheaf.pullback AddCommGrpCat.{u} j).obj F_R)).supportedH
        (S₀.preimage eTop.hom.hom.continuous) ((Opens.map eTop.hom).obj ⊤) i ≃+
      ((SheafOfModules.toSheaf (Spec (.of Rₚ)).ringCatSheaf).obj
        (tilde (ModuleCat.of Rₚ (LocalizedModule p.asIdeal.primeCompl M)))).supportedH
        S_max ⊤ i :=
    TauCeti.extAddEquivOfIso (eqToIso hP_eq) e_sheaf i
  let e₃ := (localCohomologyAddEquivSupportedH (IsLocalRing.maximalIdeal Rₚ)
    (ModuleCat.of Rₚ (LocalizedModule p.asIdeal.primeCompl M)) i).symm
  exact e₁.trans (e₂.trans e₃)

end LocalPullbackComparison

end AlgebraicGeometry

/-! ### Section 3: Noetherian Local Grothendieck Vanishing -/

namespace localCohomology

open AlgebraicGeometry CategoryTheory.Sheaf

section LocalGrothendieckVanishing

private lemma topologicalKrullDim_punctured_spec_le {B : Type u} [CommRing B] [IsLocalRing B]
    {m : ℕ} (hd : ringKrullDim B ≤ ((m + 1 : ℕ) : WithBot ℕ∞)) :
    topologicalKrullDim (TopCat.of ↥(((Closeds.mk (PrimeSpectrum.zeroLocus
      (IsLocalRing.maximalIdeal B : Set B)) (PrimeSpectrum.isClosed_zeroLocus _) :
        Closeds (Spec (.of B))).compl : Opens (Spec (.of B))) : Set (Spec (.of B)))) ≤
      (m : WithBot ℕ∞) := by
  let Z : Closeds (Spec (.of B)) :=
    ⟨PrimeSpectrum.zeroLocus (IsLocalRing.maximalIdeal B : Set B),
      PrimeSpectrum.isClosed_zeroLocus _⟩
  let U : Opens (Spec (.of B)) := Z.compl
  let U_set : Set (PrimeSpectrum B) := (U : Set (Spec (.of B)))
  have hU_open : IsOpen U_set := U.isOpen
  refine iSup_le fun p ↦ ?_
  let e := IrreducibleCloseds.orderIsoOfIsOpenEmbedding (α := PrimeSpectrum B)
    (β := ↥U_set) Subtype.val hU_open.isOpenEmbedding_subtypeVal
  let bot_pt : IrreducibleCloseds (PrimeSpectrum B) :=
    ⟨{IsLocalRing.closedPoint B}, isIrreducible_singleton,
      IsLocalRing.isClosed_singleton_closedPoint B⟩
  have h_bot_lt : bot_pt < (e (p 0)).1 := by
    obtain ⟨⟨y, hyU⟩, hy0⟩ := (p 0).isIrreducible.nonempty
    let y' : PrimeSpectrum B := y
    have hy_mem : y' ∈ ((e (p 0)).1 : Set (PrimeSpectrum B)) := by
      have h1 : (⟨y', hyU⟩ : ↥U_set) ∈
          ((e.symm (e (p 0)) : IrreducibleCloseds ↥U_set) : Set ↥U_set) := by
        rw [e.symm_apply_apply (p 0)]; exact hy0
      exact h1
    have hy_ne : y' ≠ IsLocalRing.closedPoint B := fun hy_eq ↦ by
      have hyU' : y' ∉ PrimeSpectrum.zeroLocus (IsLocalRing.maximalIdeal B : Set B) := hyU
      exact hyU' (by rw [PrimeSpectrum.mem_zeroLocus, hy_eq]; rfl)
    have hxm_mem : IsLocalRing.closedPoint B ∈ ((e (p 0)).1 : Set (PrimeSpectrum B)) :=
      (IsLocalRing.specializes_closedPoint y').mem_closed (e (p 0)).1.isClosed hy_mem
    refine lt_of_le_of_ne (fun z hz ↦ ?_) fun heq ↦ hy_ne ?_
    · rw [Set.mem_singleton_iff.mp hz]; exact hxm_mem
    · have hy_in_bot : y' ∈ (bot_pt : Set (PrimeSpectrum B)) := by rw [heq]; exact hy_mem
      exact Set.mem_singleton_iff.mp hy_in_bot
  let q : LTSeries (IrreducibleCloseds (PrimeSpectrum B)) :=
    (p.map (fun C ↦ (e C).1) (fun _ _ h ↦ e.strictMono h)).cons bot_pt h_bot_lt
  have hlen' : ((q.length : ℕ∞) : WithBot ℕ∞) ≤
      Order.krullDim (IrreducibleCloseds (PrimeSpectrum B)) := Order.LTSeries.length_le_krullDim q
  have hlen : ((p.length + 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim (PrimeSpectrum B) := by
    change ((p.length + 1 : ℕ) : WithBot ℕ∞) ≤ Order.krullDim (IrreducibleCloseds (PrimeSpectrum B))
    simpa [q] using hlen'
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim] at hlen
  have hle : ((p.length + 1 : ℕ) : WithBot ℕ∞) ≤ ((m + 1 : ℕ) : WithBot ℕ∞) := hlen.trans hd
  exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (Nat.succ_le_succ_iff.mp
    (Nat.cast_le.mp (WithBot.coe_le_coe.mp hle))))

private lemma subsingleton_H'_of_topologicalKrullDim_subtype_le {X : TopCat.{u}}
    (U : Opens X) [NoetherianSpace (TopCat.of ↥U)] {d : ℕ}
    (hU : topologicalKrullDim (TopCat.of ↥U) ≤ d)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) {n : ℕ} (hn : d < n) :
    Subsingleton (F.H' n U) := by
  have := PaperLib.CategoryTheory.Sheaf.subsingleton_H_of_topologicalKrullDim_le hU
    (U.sheafRestrict.obj F) hn
  exact (U.cohomologyPresheafObjIsoSheafRestrictH F
    n).addCommGroupIsoToAddEquiv.injective.subsingleton

/-- **Noetherian local Grothendieck vanishing (`IsZero` form).** Over a Noetherian local ring `B`
with `ringKrullDim B ≤ d` (`d : ℕ`), for ANY (not necessarily finite) `B`-module `M` and ANY
degree `i > d`, `(localCohomology (IsLocalRing.maximalIdeal B) i).obj M` vanishes. -/
theorem isZero_maximalIdeal_of_ringKrullDim_le {B : Type u} [CommRing B] [IsLocalRing B]
    [IsNoetherianRing B] {d : ℕ} (hd : ringKrullDim B ≤ (d : WithBot ℕ∞))
    (M : ModuleCat.{u} B) {i : ℕ} (hi : d < i) :
    IsZero ((localCohomology (IsLocalRing.maximalIdeal B) i).obj M) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  rcases d with _ | m
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have : Ring.KrullDimLE 0 B := Ring.krullDimLE_iff.mpr hd
    have : IsArtinianRing B := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
    exact ModuleCat.isZero_iff_subsingleton.mp
      (isZero_succ_of_le_maximalIdeal_of_isArtinianRing le_rfl k M)
  · obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    have hn : m < n := by omega
    let Z : Closeds (Spec (.of B)) :=
      ⟨PrimeSpectrum.zeroLocus (IsLocalRing.maximalIdeal B : Set B),
        PrimeSpectrum.isClosed_zeroLocus _⟩
    let M' : ModuleCat.{u} (CommRingCat.of B) := M
    let F := (SheafOfModules.toSheaf (Spec (.of B)).ringCatSheaf).obj (tilde M')
    let U : Opens (Spec (.of B)) := Z.compl
    let U_set : Set (PrimeSpectrum B) := (U : Set (Spec (.of B)))
    have : NoetherianSpace (PrimeSpectrum B) := inferInstance
    have : NoetherianSpace (TopCat.of ↥U) :=
      TopologicalSpace.NoetherianSpace.set U_set
    have hU_dim : topologicalKrullDim (TopCat.of ↥U) ≤ m :=
      topologicalKrullDim_punctured_spec_le hd
    have hU_van : Subsingleton (F.H' n U) :=
      subsingleton_H'_of_topologicalKrullDim_subtype_le U hU_dim F hn
    have hTop_van : Subsingleton (F.H' (n + 1) ⊤) := by
      have hH := Scheme.Modules.subsingleton_cohomology_succ_of_isAffine (tilde M') n
      exact Function.Injective.subsingleton
        (f := ConcreteCategory.hom
          (CategoryTheory.Sheaf.cohomologyPresheafObjIsoH F (n + 1) isTerminalTop).hom)
        (ConcreteCategory.bijective_of_isIso _).injective
    have hex := CategoryTheory.Sheaf.relativeH'.exact_δ_toH' F (Z.complInclusion ⊤)
      (show 1 + n = n + 1 by omega)
    have hU_eq : (⊤ : Opens (Spec (.of B))) ⊓ Z.compl = U := top_inf_eq _
    have hU_van' : Subsingleton (F.H' n (⊤ ⊓ Z.compl)) := hU_eq ▸ hU_van
    have hSupp_van : Subsingleton (F.supportedH Z ⊤ (n + 1)) := by
      refine subsingleton_of_forall_eq 0 fun x ↦ ?_
      have h0 : CategoryTheory.Sheaf.relativeH'.toH' F (Z.complInclusion ⊤) (n + 1) x = 0 :=
        Subsingleton.elim _ _
      obtain ⟨y, rfl⟩ := (hex x).mp h0
      rw [Subsingleton.elim y 0, map_zero]
    exact (AlgebraicGeometry.localCohomologyAddEquivSupportedH (IsLocalRing.maximalIdeal B) M'
      (n + 1)).injective.subsingleton

/-- **Noetherian local Grothendieck vanishing (`Subsingleton` form).** Over a Noetherian local ring
`B` with `ringKrullDim B ≤ d` (`d : ℕ`), for ANY `B`-module `M` and ANY `i > d`,
`Subsingleton ((localCohomology (IsLocalRing.maximalIdeal B) i).obj M)`. -/
theorem subsingleton_maximalIdeal_of_ringKrullDim_le {B : Type u} [CommRing B] [IsLocalRing B]
    [IsNoetherianRing B] {d : ℕ} (hd : ringKrullDim B ≤ (d : WithBot ℕ∞))
    (M : ModuleCat.{u} B) {i : ℕ} (hi : d < i) :
    Subsingleton ((localCohomology (IsLocalRing.maximalIdeal B) i).obj M) :=
  ModuleCat.isZero_iff_subsingleton.mp (isZero_maximalIdeal_of_ringKrullDim_le hd M hi)

/-- Type-level form of `localCohomology.subsingleton_maximalIdeal_of_ringKrullDim_le`. -/
theorem subsingleton_maximalIdeal_of_ringKrullDim_le_of_type {B : Type u} [CommRing B]
    [IsLocalRing B] [IsNoetherianRing B] {d : ℕ} (hd : ringKrullDim B ≤ (d : WithBot ℕ∞))
    (M : Type u) [AddCommGroup M] [Module B M] {i : ℕ} (hi : d < i) :
    Subsingleton ((localCohomology (IsLocalRing.maximalIdeal B) i).obj (ModuleCat.of B M)) :=
  subsingleton_maximalIdeal_of_ringKrullDim_le hd (ModuleCat.of B M) hi

/-- `[Ring.KrullDimLE d B]` form of Noetherian local Grothendieck vanishing. -/
theorem subsingleton_maximalIdeal_of_krullDimLE {B : Type u} [CommRing B] [IsLocalRing B]
    [IsNoetherianRing B] (d : ℕ) [Ring.KrullDimLE d B] (M : ModuleCat.{u} B) {i : ℕ}
    (hi : d < i) : Subsingleton ((localCohomology (IsLocalRing.maximalIdeal B) i).obj M) :=
  subsingleton_maximalIdeal_of_ringKrullDim_le (Ring.krullDimLE_iff.mp inferInstance) M hi

end LocalGrothendieckVanishing

end localCohomology

/-! ### Section 4: Concrete `[Nontrivial]` Witnesses over `ℤ` and `ℤ_{(2)}` -/

namespace AlgebraicGeometry

section Witnesses

/-- Over `ℤ` at `I = (2)`, `H^1_{(2)}(ℤ)` is additively equivalent to
`H^1_{V(2)}(Spec ℤ, 𝒪_{Spec ℤ})`. -/
def localCohomologyAddEquivSupportedHIntSpanTwo :
    (localCohomology (Ideal.span {(2 : ℤ)}) 1).obj (ModuleCat.of ℤ ℤ) ≃+
      ((SheafOfModules.toSheaf (Spec (.of ℤ)).ringCatSheaf).obj
        (SheafOfModules.unit (Spec (.of ℤ)).ringCatSheaf)).supportedH
          ⟨PrimeSpectrum.zeroLocus (Ideal.span {(2 : ℤ)} : Set ℤ),
            PrimeSpectrum.isClosed_zeroLocus _⟩ ⊤ 1 :=
  localCohomologyAddEquivSupportedH (Ideal.span {(2 : ℤ)}) (ModuleCat.of ℤ ℤ) 1

/-- Non-degenerate `[Nontrivial]` witness: `H^1_{V(2)}(Spec ℤ, 𝒪_{Spec ℤ})` is nontrivial. -/
theorem nontrivial_supportedH_one_spec_int_span_two :
    Nontrivial (((SheafOfModules.toSheaf (Spec (.of ℤ)).ringCatSheaf).obj
      (SheafOfModules.unit (Spec (.of ℤ)).ringCatSheaf)).supportedH
        ⟨PrimeSpectrum.zeroLocus (Ideal.span {(2 : ℤ)} : Set ℤ),
          PrimeSpectrum.isClosed_zeroLocus _⟩ ⊤ 1) := by
  have := localCohomology.nontrivial_one_span_two_int
  exact localCohomologyAddEquivSupportedHIntSpanTwo.injective.nontrivial

/-- In degree `0`, `H^0_{V(2)}(Spec ℤ, 𝒪_{Spec ℤ})` vanishes. -/
theorem subsingleton_supportedH_zero_spec_int_span_two :
    Subsingleton (((SheafOfModules.toSheaf (Spec (.of ℤ)).ringCatSheaf).obj
      (SheafOfModules.unit (Spec (.of ℤ)).ringCatSheaf)).supportedH
        ⟨PrimeSpectrum.zeroLocus (Ideal.span {(2 : ℤ)} : Set ℤ),
          PrimeSpectrum.isClosed_zeroLocus _⟩ ⊤ 0) := by
  have := localCohomology.subsingleton_zero_span_two_int
  exact (localCohomologyAddEquivSupportedH (Ideal.span {(2 : ℤ)}) (ModuleCat.of ℤ ℤ)
    0).symm.injective.subsingleton

/-- In degrees `i + 2`, `H^{i+2}_{V(2)}(Spec ℤ, 𝒪_{Spec ℤ})` vanishes. -/
theorem subsingleton_supportedH_add_two_spec_int_span_two (i : ℕ) :
    Subsingleton (((SheafOfModules.toSheaf (Spec (.of ℤ)).ringCatSheaf).obj
      (SheafOfModules.unit (Spec (.of ℤ)).ringCatSheaf)).supportedH
        ⟨PrimeSpectrum.zeroLocus (Ideal.span {(2 : ℤ)} : Set ℤ),
          PrimeSpectrum.isClosed_zeroLocus _⟩ ⊤ (i + 2)) := by
  have := ModuleCat.isZero_iff_subsingleton.mp (localCohomology.isZero_add_two_span_two_int i)
  exact (localCohomologyAddEquivSupportedH (Ideal.span {(2 : ℤ)}) (ModuleCat.of ℤ ℤ)
    (i + 2)).symm.injective.subsingleton

/-- Non-degenerate `[Nontrivial]` witness in degree `0`: global sections of `(ℤ ⧸ (4))~`
supported in `V(2)` on `Spec ℤ` form a nontrivial group. -/
theorem nontrivial_supportedSections_spec_int_quotient_four :
    Nontrivial (((SheafOfModules.toSheaf (Spec (.of ℤ)).ringCatSheaf).obj
      (tilde (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(4 : ℤ)})))).supportedSections
        ⟨PrimeSpectrum.zeroLocus (Ideal.span {(2 : ℤ)} : Set ℤ),
          PrimeSpectrum.isClosed_zeroLocus _⟩ ⊤) := by
  have : Nontrivial (ℤ ⧸ Ideal.span {(4 : ℤ)}) := by
    refine Submodule.Quotient.nontrivial_iff.mpr fun htop ↦ ?_
    have h1 : (1 : ℤ) ∈ Ideal.span {(4 : ℤ)} := htop.symm ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at h1
    omega
  have htop : (Ideal.span {(2 : ℤ)}).powerTorsion (ℤ ⧸ Ideal.span {(4 : ℤ)}) = ⊤ :=
    Ideal.powerTorsion_span_two_quotient_four_int
  have : Nontrivial ((Ideal.span {(2 : ℤ)}).powerTorsion (ℤ ⧸ Ideal.span {(4 : ℤ)})) :=
    (LinearEquiv.ofEq _ _ htop |>.trans Submodule.topEquiv).symm.injective.nontrivial
  exact (supportedSectionsSpecTildeAddEquivPowerTorsion (Ideal.span {(2 : ℤ)})
    (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(4 : ℤ)}))).symm.injective.nontrivial

private lemma prime_two_int : Prime (2 : ℤ) :=
  ⟨by decide, fun ⟨u, hu⟩ ↦ by have h1 : (2 : ℤ) * u.inv = 1 := hu ▸ u.val_inv; omega,
    fun a b ⟨c, hc⟩ ↦ by
      rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact Or.inl ⟨k, by ring⟩
      · rcases Int.even_or_odd b with ⟨l, rfl⟩ | ⟨l, rfl⟩
        · exact Or.inr ⟨l, by ring⟩
        · exfalso; have hmod := congrArg (· % 2) hc; simp [Int.mul_emod, Int.add_emod] at hmod⟩

private lemma isPrime_span_two_int : (Ideal.span {(2 : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr prime_two_int

/-- Over `ℤ_{(2)}`, local Grothendieck vanishing holds for EVERY module in all degrees `i ≥ 2`. -/
theorem subsingleton_maximalIdeal_localization_two_int (I : Ideal ℤ) [I.IsPrime]
    (hI : I = Ideal.span {(2 : ℤ)}) (M : ModuleCat.{0} (Localization.AtPrime I)) {i : ℕ}
    (hi : 1 < i) :
    Subsingleton
      ((localCohomology (IsLocalRing.maximalIdeal (Localization.AtPrime I)) i).obj M) := by
  let B := Localization.AtPrime I
  have hne : I ≠ ⊥ := fun hbot ↦ by
    have h2 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := hbot ▸ hI ▸ Ideal.mem_span_singleton_self 2
    rw [Ideal.mem_bot] at h2; omega
  have : IsDiscreteValuationRing B :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ hne B
  have : Ring.KrullDimLE 1 B := IsPrincipalIdealRing.krullDimLE_one B
  exact localCohomology.subsingleton_maximalIdeal_of_krullDimLE 1 M hi

/-- Sharpness witness for `ℤ_{(2)}`: `H^1_{𝔪}(ℤ_{(2)})` is nontrivial at degree `1`. -/
theorem nontrivial_maximalIdeal_one_localization_two_int (I : Ideal ℤ) [I.IsPrime]
    (hI : I = Ideal.span {(2 : ℤ)}) :
    Nontrivial ((localCohomology (IsLocalRing.maximalIdeal (Localization.AtPrime I)) 1).obj
      (ModuleCat.of (Localization.AtPrime I) (Localization.AtPrime I))) := by
  let B := Localization.AtPrime I
  let x₂ : B := algebraMap ℤ B 2
  have hmax' : IsLocalRing.maximalIdeal B = Ideal.map (algebraMap ℤ B) I :=
    Localization.AtPrime.map_eq_maximalIdeal.symm
  have hI_map : Ideal.map (algebraMap ℤ B) I = Ideal.map (algebraMap ℤ B) (Ideal.span {(2 : ℤ)}) :=
    congrArg (Ideal.map (algebraMap ℤ B)) hI
  have hmax : IsLocalRing.maximalIdeal B = Ideal.span {x₂} := by
    rw [hmax', hI_map, Ideal.map_span, Set.image_singleton]
  rw [hmax]
  let e := localCohomology.principalOneEquivCokerAwayOfIsNoetherianRing x₂ (ModuleCat.of B B)
  have : Nontrivial (LocalizedModule (Submonoid.powers x₂) B ⧸
      LinearMap.range (LocalizedModule.mkLinearMap (Submonoid.powers x₂) B)) := by
    refine Submodule.Quotient.nontrivial_iff.mpr fun htop ↦ ?_
    obtain ⟨b, hb⟩ : LocalizedModule.mk (1 : B) ⟨x₂, Submonoid.mem_powers x₂⟩ ∈
        LinearMap.range (LocalizedModule.mkLinearMap (Submonoid.powers x₂) B) :=
      htop.symm ▸ Submodule.mem_top
    rw [LocalizedModule.mkLinearMap_apply, LocalizedModule.mk_eq] at hb
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := hb
    have hne0 : x₂ ≠ 0 := fun h0 ↦ by
      have : (2 : ℤ) = 0 := IsLocalization.injective B I.primeCompl_le_nonZeroDivisors
        (by simpa [x₂] using h0)
      omega
    have heq : x₂ * b = 1 := by
      have hk' : x₂ ^ k * (x₂ * b) = x₂ ^ k * 1 := by
        simpa [Submonoid.smul_def, smul_eq_mul, mul_one] using hk
      have h1 : x₂ ^ k * (x₂ * b - 1) = 0 := by rw [mul_sub, sub_eq_zero]; exact hk'
      rcases mul_eq_zero.mp h1 with hk0 | hb1
      · exact False.elim (pow_ne_zero k hne0 hk0)
      · exact sub_eq_zero.mp hb1
    have hunit : IsUnit x₂ := isUnit_iff_exists_inv.mpr ⟨b, heq⟩
    have hmem : x₂ ∈ IsLocalRing.maximalIdeal B :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff B I 2).mpr
        (hI ▸ Ideal.mem_span_singleton_self 2)
    exact (IsLocalRing.maximalIdeal.isMaximal B).ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hunit)
  exact e.symm.injective.nontrivial

/-- `[Nontrivial]` non-vacuity and sharpness witness at `d = 1`: `ℤ_{(2)}` is a 1-dimensional
Noetherian local domain whose maximal-ideal local cohomology is nontrivial in degree `1` and
vanishes for every `ℤ_{(2)}`-module in every degree `i > 1`. -/
theorem exists_nontrivial_noetherian_local_grothendieck_vanishing_one :
    ∃ (B : Type 0) (_ : CommRing B) (_ : IsLocalRing B) (_ : IsNoetherianRing B),
      Nontrivial B ∧ ringKrullDim B = 1 ∧
      Nontrivial ((localCohomology (IsLocalRing.maximalIdeal B) 1).obj (ModuleCat.of B B)) ∧
      ∀ (M : ModuleCat.{0} B) {i : ℕ}, 1 < i →
        Subsingleton ((localCohomology (IsLocalRing.maximalIdeal B) i).obj M) := by
  have : (Ideal.span {(2 : ℤ)}).IsPrime := isPrime_span_two_int
  let B := Localization.AtPrime (Ideal.span {(2 : ℤ)})
  have hne : Ideal.span {(2 : ℤ)} ≠ ⊥ := fun hbot ↦ by
    have h2 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := hbot ▸ Ideal.mem_span_singleton_self 2
    rw [Ideal.mem_bot] at h2; omega
  have : IsDiscreteValuationRing B :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ hne B
  have hdim : ringKrullDim B = 1 :=
    IsPrincipalIdealRing.ringKrullDim_eq_one B (IsDiscreteValuationRing.not_isField B)
  exact ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, hdim,
    nontrivial_maximalIdeal_one_localization_two_int (Ideal.span {(2 : ℤ)}) rfl,
    fun M {i} hi ↦ subsingleton_maximalIdeal_localization_two_int (Ideal.span {(2 : ℤ)}) rfl M hi⟩

end Witnesses

end AlgebraicGeometry
