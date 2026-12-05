module

public import PaperLib.AlgebraicTopology.SteenrodAlgebra.DyerLashof.QSZeroHomology
public import PaperLib.AlgebraicTopology.SingularHomology.MappingCone
public import PaperLib.AlgebraicTopology.SingularHomology.PuppeSequence
public import PaperLib.AlgebraicTopology.Cohomology.Reduced
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative

import Mathlib.Algebra.Field.ZMod
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field

/-!
# Relative Mod-2 Steenrod Squares, Adem Relations, and Module Cartan Formula

Constructs relative mod-$2$ Steenrod squares
$\mathrm{Sq}^k_n \colon H^n(X, A; \mathbb{Z}/2\mathbb{Z}) \to
H^{n+k}(X, A; \mathbb{Z}/2\mathbb{Z})$ for arbitrary topological pairs $(X, A)$ in `TopCat.{0}`
via the mapping-cone cohomology identification
$H^n(X, A; \mathbb{Z}/2\mathbb{Z}) \simeq \widetilde{H}^n(\mathrm{C}_A; \mathbb{Z}/2\mathbb{Z})$
and its canonical split embedding into $H^n(\mathrm{C}_A; \mathbb{Z}/2\mathbb{Z})$, establishes
identity, unstability, naturality, restriction compatibility, graded Adem relations, and the module
Cartan formula for $H^*(X) \otimes H^*(X, A) \to H^*(X, A)$ under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicTopology.relModTwoCohomology`: degree-$n$ relative mod-$2$ singular
  cohomology $H^n(P; \mathbb{Z}/2\mathbb{Z})$ of a topological pair `P : TopPair.{0}`.
- `PaperLib.AlgebraicTopology.cylProjPair`: canonical morphism of pairs
  $(\mathrm{M}_{i_A}, \mathrm{range}(\mathrm{incl}_{i_A})) \to (X, A)$ induced by the mapping
  cylinder projection.
- `PaperLib.AlgebraicTopology.relConeApexIso`, `PaperLib.AlgebraicTopology.relConeIso`:
  canonical $\mathbb{Z}/2\mathbb{Z}$-linear identifications
  $H^n(X, A; \mathbb{Z}/2\mathbb{Z}) \simeq H^n(\mathrm{C}_A, \{v_A\}; \mathbb{Z}/2\mathbb{Z})
  \simeq \widetilde{H}^n(\mathrm{C}_A; \mathbb{Z}/2\mathbb{Z})$.
- `PaperLib.AlgebraicTopology.relConeEmb`, `PaperLib.AlgebraicTopology.relConeProj`: split
  embedding $H^n(X, A; \mathbb{Z}/2\mathbb{Z}) \hookrightarrow
  H^n(\mathrm{C}_A; \mathbb{Z}/2\mathbb{Z})$ and its left-inverse projection.
- `PaperLib.AlgebraicTopology.relSq`: relative mod-$2$ Steenrod square
  $\mathrm{Sq}^k_n \colon H^n(X, A; \mathbb{Z}/2\mathbb{Z}) \to_{\mathbb{Z}/2\mathbb{Z}}
  H^{n+k}(X, A; \mathbb{Z}/2\mathbb{Z})$.

## Main results

- `PaperLib.AlgebraicTopology.relConeIso_naturality`,
  `PaperLib.AlgebraicTopology.relConeEmb_naturality`: naturality of the mapping-cone
  identification and embedding.
- `PaperLib.AlgebraicTopology.relConeProj_relConeEmb`,
  `PaperLib.AlgebraicTopology.relConeEmb_relConeProj_succ`,
  `PaperLib.AlgebraicTopology.relConeEmb_injective`: splitting and injectivity of `relConeEmb`.
- `PaperLib.AlgebraicTopology.relSq_zero`, `PaperLib.AlgebraicTopology.relSq_of_gt`,
  `PaperLib.AlgebraicTopology.relSq_naturality`,
  `PaperLib.AlgebraicTopology.relSq_singularCohomologyπ`: identity, unstability, naturality, and
  compatibility with restriction to $H^*(X; \mathbb{Z}/2\mathbb{Z})$.
- `PaperLib.AlgebraicTopology.relSq_adem`: graded mod-$2$ Adem relations for `relSq`.
- `PaperLib.AlgebraicTopology.relSq_module_cartan`: module Cartan formula for the cup-product
  action of $H^*(X; \mathbb{Z}/2\mathbb{Z})$ on $H^*(X, A; \mathbb{Z}/2\mathbb{Z})$.

## References

- N. E. Steenrod, *Products of cocycles and extensions of mappings*, Ann. of Math. (2) 48 (1947),
  290–320.
- J. Adem, *The iteration of the Steenrod squares in algebraic topology*, Proc. Nat. Acad. Sci.
  U.S.A. 38 (1952), 720–726.
- N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations*, Annals of Mathematics Studies 50,
  Princeton University Press (1962).
- A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002), Section 4.L.
-/

public section

noncomputable section

namespace PaperLib.AlgebraicTopology

open _root_.AlgebraicTopology CategoryTheory Limits MonoidalCategory TauCeti

/-- Degree-`n` relative mod-$2$ singular cohomology $H^n(P; \mathbb{Z}/2\mathbb{Z})$ of a
topological pair `P : TopPair.{0}`. -/
abbrev relModTwoCohomology (P : TopPair.{0}) (n : ℕ) : Type :=
  P.singularCohomology (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
    (ModuleCat.of (ZMod 2) (ZMod 2)) n

private def moduleIsoToLinearEquiv {R : Type*} [Ring R] {M N : ModuleCat.{0} R} (e : M ≅ N) :
    M ≃ₗ[R] N where
  toFun := e.hom; invFun := e.inv; map_add' := map_add e.hom.hom; map_smul' := map_smul e.hom.hom
  left_inv x := ConcreteCategory.congr_hom e.hom_inv_id x
  right_inv y := ConcreteCategory.congr_hom e.inv_hom_id y

private abbrev R₂ : ModuleCat.{0} (ZMod 2) := ModuleCat.of (ZMod 2) (ZMod 2)

private abbrev R₀ : ModuleCat.{0} (ZMod 2) := 𝟙_ (ModuleCat.{0} (ZMod 2))

private def r2Inv : R₂ ⟶ R₂ ⊗ R₂ := (λ_ R₀).inv

private def r2Hom : R₂ ⊗ R₂ ⟶ R₂ := (λ_ R₀).hom

private abbrev subVal {X : Type*} [TopologicalSpace X] (U : Set X) := ContinuousMap.subtypeVal U

private abbrev coneObj {X : Type} [TopologicalSpace X] (U : Set X) :=
  TopCat.of (MappingCone (subVal U))

private abbrev cylObj {X : Type} [TopologicalSpace X] (U : Set X) :=
  TopCat.of (MappingCylinder (subVal U))

private abbrev fromCyl {X : Type} [TopologicalSpace X] (U : Set X) :=
  MappingCone.fromMappingCylinder (subVal U)

private abbrev pTop {X : Type} [TopologicalSpace X] (A : Set X) :=
  TopPair.ofSubset (X := TopCat.of X) A

private abbrev cohMap₂ {A B : TopCat.{0}} (f : A ⟶ B) (m : ℕ) :=
  TopCat.singularCohomologyMap (R := R₂) (k := ZMod 2) (M := R₂) f m

private abbrev pairπ₂ (P : TopPair.{0}) (n : ℕ) := P.singularCohomologyπ R₂ (ZMod 2) R₂ n

private abbrev pairMap₂ {P Q : TopPair.{0}} (f : P ⟶ Q) (n : ℕ) :=
  TopPair.singularCohomologyMap (R := R₂) (k := ZMod 2) (M := R₂) f n

private abbrev cohMap₀ {A B : TopCat.{0}} (f : A ⟶ B) (m : ℕ) :=
  TopCat.singularCohomologyMap (R := R₀) (k := ZMod 2) (M := R₀) f m

private lemma mono_pi_of_epi_map (P : TopPair.{0}) (m : ℕ) [Epi (cohMap₂ P.map m)] :
    Mono (pairπ₂ P (m + 1)) := by
  have hδ : P.singularCohomologyδ R₂ (ZMod 2) R₂ m (m + 1) rfl = 0 := by
    rw [← cancel_epi (cohMap₂ P.map m),
      P.singularCohomologyMap_comp_singularCohomologyδ R₂ (ZMod 2) R₂ m (m + 1) rfl, comp_zero]
  exact (P.singularCohomology_exact_relative R₂ (ZMod 2) R₂ m (m + 1) rfl).mono_g hδ

private lemma top_singularCup_eq_gmul (X : TopCat.{0}) {p q : ℕ} (a : X.modTwoCohomology p)
    (b : X.modTwoCohomology q) :
    X.singularCup (ZMod 2) r2Inv r2Hom p q (p + q) rfl a b = GradedMonoid.GMul.mul a b := rfl

private lemma eqRec_singularCohomologyπ {P : TopPair.{0}} {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (x : relModTwoCohomology P m₁) : pairπ₂ P m₂ (hm ▸ x) = hm ▸ pairπ₂ P m₁ x := by
  cases hm; rfl

private lemma eqRec_singularCohomologyMap_pair {P Q : TopPair.{0}} (f : P ⟶ Q) {m₁ m₂ : ℕ}
    (hm : m₁ = m₂) (x : relModTwoCohomology Q m₁) :
    pairMap₂ f m₂ (hm ▸ x) = hm ▸ pairMap₂ f m₁ x := by cases hm; rfl

/-! ### Part 1: Mapping-Cone Relative Cohomology Embedding -/

section MappingConeEmbedding

private lemma mapsTo_cylProjPair {X : Type*} [TopologicalSpace X] (A : Set X) :
    Set.MapsTo (TopCat.ofHom (MappingCylinder.proj (subVal A)))
      (Set.range (MappingCylinder.incl (subVal A))) A := by
  rintro _ ⟨a, rfl⟩; change MappingCylinder.proj _ (MappingCylinder.incl _ a) ∈ A
  rw [MappingCylinder.incl_apply, MappingCylinder.proj_mkCyl]; exact a.2

/-- Canonical map of pairs $(\mathrm{M}_{i_A}, \mathrm{range}(\mathrm{incl}_{i_A})) \to (X, A)$
induced by the mapping cylinder projection. -/
def cylProjPair {X : Type*} [TopologicalSpace X] (A : Set X) :
    mappingCylinderSourcePair (ContinuousMap.subtypeVal A) ⟶
      TopPair.ofSubset (X := TopCat.of X) A :=
  TopPair.ofSubsetMap (TopCat.ofHom (MappingCylinder.proj (ContinuousMap.subtypeVal A)))
    (mapsTo_cylProjPair A)

private lemma cylProjPair_fst {X : Type*} [TopologicalSpace X] (A : Set X) :
    TopPair.Hom.fst (cylProjPair A) = TopCat.ofHom (MappingCylinder.proj (subVal A)) :=
  TopPair.ofSubsetMap_fst _ _

private lemma isIso_cylProjPair_cohomology {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ) :
    IsIso (pairMap₂ (cylProjPair A) n) := by
  let i := subVal A; let e := (MappingCylinder.inclHomeomorph i).symm
  refine TopPair.isIso_singularCohomologyMap_of_forall_isIso (cylProjPair A) (fun m ↦ by
    rw [cylProjPair_fst, ← MappingCylinder.homotopyEquiv_toFun]
    exact (MappingCylinder.homotopyEquiv i).isIso_singularCohomologyMap _ _ _ m) (fun m ↦ by
    rw [show TopPair.Hom.snd (cylProjPair A) =
        TopCat.ofHom (e : C(Set.range (MappingCylinder.incl i), A)) from
      TopCat.ext fun p ↦ Subtype.ext <| by
        obtain ⟨a, ha⟩ := p.2
        have h2 : MappingCylinder.proj i p.1 = a.1 := by
          rw [← ha, MappingCylinder.incl_apply, MappingCylinder.proj_mkCyl]; rfl
        exact (TopPair.ofSubsetMap_snd_apply (TopCat.ofHom (MappingCylinder.proj i))
          (mapsTo_cylProjPair A) p).trans (h2.trans (congrArg Subtype.val ((congrArg e
          (Subtype.ext ha.symm)).trans (MappingCylinder.inclHomeomorph_symm_incl a)).symm))]
    exact e.toHomotopyEquiv.isIso_singularCohomologyMap _ _ _ m) n

private def cylProjCohomologyEquiv {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ) :
    relModTwoCohomology (pTop A) n ≃ₗ[ZMod 2]
      relModTwoCohomology (mappingCylinderSourcePair (subVal A)) n :=
  moduleIsoToLinearEquiv <| @asIso _ _ _ _ (pairMap₂ (cylProjPair A) n)
    (isIso_cylProjPair_cohomology A n)

private def coneFromCylCohomologyEquiv {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ) :
    relModTwoCohomology (mappingConeApexPair (subVal A)) n ≃ₗ[ZMod 2]
      relModTwoCohomology (mappingCylinderSourcePair (subVal A)) n :=
  let eHom := moduleIsoToLinearEquiv (@asIso _ _ _ _ (TopPair.singularHomologyMap
    (mappingConeFromCylinderPairMap (subVal A)) R₂ n)
    (isIso_singularHomologyMap_mappingConeFromCylinderPairMap (subVal A) R₂ n))
  ((mappingConeApexPair (subVal A)).singularCohomologyDualEquiv (k := ZMod 2) n).trans <|
    (LinearEquiv.dualMap eHom).trans
      ((mappingCylinderSourcePair (subVal A)).singularCohomologyDualEquiv (k := ZMod 2) n).symm

private lemma coneFromCylCohomologyEquiv_apply {X : Type} [TopologicalSpace X] (A : Set X)
    (n : ℕ) (u : relModTwoCohomology (mappingConeApexPair (subVal A)) n) :
    coneFromCylCohomologyEquiv A n u =
      pairMap₂ (mappingConeFromCylinderPairMap (subVal A)) n u := by
  apply ((mappingCylinderSourcePair (subVal A)).singularCohomologyDualEquiv (k := ZMod 2)
    n).injective; dsimp [coneFromCylCohomologyEquiv]
  rw [LinearEquiv.apply_symm_apply, TopPair.singularCohomologyDualEquiv_singularCohomologyMap]; rfl

/-- Relative cohomology equivalence identifying $H^n(X, A; \mathbb{Z}/2\mathbb{Z})$ with
$H^n(\mathrm{C}_A, \{v_A\}; \mathbb{Z}/2\mathbb{Z})$. -/
def relConeApexIso {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ) :
    relModTwoCohomology (TopPair.ofSubset (X := TopCat.of X) A) n ≃ₗ[ZMod 2]
      relModTwoCohomology (mappingConeApexPair (ContinuousMap.subtypeVal A)) n :=
  (cylProjCohomologyEquiv A n).trans (coneFromCylCohomologyEquiv A n).symm

/-- `relConeApexIso` is characterized by pulling back along `mappingConeFromCylinderPairMap` to
the pullback along `MappingCylinder.proj`. -/
lemma singularCohomologyMap_fromCyl_relConeApexIso {X : Type} [TopologicalSpace X] (A : Set X)
    (n : ℕ) (x : relModTwoCohomology (TopPair.ofSubset (X := TopCat.of X) A) n) :
    TopPair.singularCohomologyMap (mappingConeFromCylinderPairMap (ContinuousMap.subtypeVal A)) n
        (relConeApexIso A n x) = TopPair.singularCohomologyMap (cylProjPair A) n x := by
  rw [← coneFromCylCohomologyEquiv_apply, relConeApexIso, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]; rfl

/-- Canonical $\mathbb{Z}/2\mathbb{Z}$-linear equivalence
$H^n(X, A; \mathbb{Z}/2\mathbb{Z}) \simeq \widetilde{H}^n(\mathrm{C}_A; \mathbb{Z}/2\mathbb{Z})$.
-/
def relConeIso {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ) :
    relModTwoCohomology (TopPair.ofSubset (X := TopCat.of X) A) n ≃ₗ[ZMod 2]
      (TopCat.of (MappingCone (ContinuousMap.subtypeVal A))).reducedSingularCohomology
        (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) n :=
  (relConeApexIso A n).trans <| moduleIsoToLinearEquiv <|
    reducedSingularCohomologyIsoOfSubsetSingleton R₂ (ZMod 2) R₂ (MappingCone.apex (subVal A)) n

/-- Evaluation of `relConeIso` via `relConeApexIso` and
`TauCeti.reducedSingularCohomologyIsoOfSubsetSingleton`. -/
lemma relConeIso_apply {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ)
    (x : relModTwoCohomology (TopPair.ofSubset (X := TopCat.of X) A) n) :
    relConeIso A n x = (reducedSingularCohomologyIsoOfSubsetSingleton
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
      (MappingCone.apex (ContinuousMap.subtypeVal A)) n).hom (relConeApexIso A n x) := (rfl)

private abbrev restrictMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X}
    {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) : C(A, B) :=
  ⟨hf.restrict, f.continuous.restrict hf⟩

private abbrev coneMapOfMapsTo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X}
    {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) :
    C(MappingCone (subVal A), MappingCone (subVal B)) :=
  MappingCone.map (subVal A) (subVal B) (restrictMap f hf) f rfl

private lemma mapsTo_mappingConeMap_apex {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) :
    Set.MapsTo (TopCat.ofHom (coneMapOfMapsTo f hf))
      {MappingCone.apex (subVal A)} {MappingCone.apex (subVal B)} :=
  Set.mapsTo_singleton.2 (Set.mem_singleton_iff.2 <| by
    rw [TopCat.ofHom_apply]; exact MappingCone.map_apex (f := subVal A) (f' := subVal B) rfl)

private lemma relConeApexIso_naturality {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) (n : ℕ)
    (y : relModTwoCohomology (pTop B) n) :
    relConeApexIso A n (pairMap₂ (TopPair.ofSubsetMap (TopCat.ofHom f) hf) n y) =
      pairMap₂ (TopPair.ofSubsetMap (TopCat.ofHom (coneMapOfMapsTo f hf))
        (mapsTo_mappingConeMap_apex f hf)) n (relConeApexIso B n y) := by
  let cylMap := MappingCylinder.map (subVal A) (subVal B) (restrictMap f hf) f rfl
  have hmcyl : Set.MapsTo (TopCat.ofHom cylMap) (Set.range (MappingCylinder.incl (subVal A)))
      (Set.range (MappingCylinder.incl (subVal B))) := by
    rintro _ ⟨a, rfl⟩; rw [TopCat.ofHom_apply]
    exact MappingCylinder.mapsTo_map_range_incl (f := subVal A) (f' := subVal B) rfl ⟨a, rfl⟩
  have hproj : TopPair.ofSubsetMap (TopCat.ofHom cylMap) hmcyl ≫ cylProjPair B =
      cylProjPair A ≫ TopPair.ofSubsetMap (TopCat.ofHom f) hf := by
    apply TopPair.ofSubsetMap_comp_ofSubsetMap_eq; rw [← TopCat.ofHom_comp, ← TopCat.ofHom_comp]
    congr 1; refine MappingCylinder.hom_ext (fun _ ↦ ?_) (fun _ ↦ ?_)
    · change MappingCylinder.proj (subVal B) (cylMap _) = f (MappingCylinder.proj (subVal A) _)
      dsimp only [cylMap]; erw [MappingCylinder.map_mkCyl, MappingCylinder.proj_mkCyl,
        MappingCylinder.proj_mkCyl]; rfl
    · change MappingCylinder.proj (subVal B) (cylMap _) = f (MappingCylinder.proj (subVal A) _)
      dsimp only [cylMap]; erw [MappingCylinder.map_mkBase, MappingCylinder.proj_mkBase,
        MappingCylinder.proj_mkBase]
  apply (coneFromCylCohomologyEquiv A n).injective
  have h1 := congrArg (pairMap₂ · n (relConeApexIso B n y))
    (mappingCylinderSourcePairMap_comp (subVal A) (f' := subVal B) (h := restrictMap f hf)
      (g := f) rfl)
  have h2 := congrArg (pairMap₂ · n y) hproj
  simp only [TopPair.singularCohomologyMap_comp_apply] at h1 h2; dsimp only [pairMap₂]
  rw [coneFromCylCohomologyEquiv_apply, coneFromCylCohomologyEquiv_apply,
    singularCohomologyMap_fromCyl_relConeApexIso, ← h2,
    ← singularCohomologyMap_fromCyl_relConeApexIso B n y]; exact h1

/-- Naturality of `relConeIso` under maps of pairs $(X, A) \to (Y, B)$. -/
theorem relConeIso_naturality {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) (n : ℕ)
    (y : relModTwoCohomology (TopPair.ofSubset (X := TopCat.of Y) B) n) :
    relConeIso A n (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (TopCat.ofHom f) hf) n y) =
      TopCat.reducedSingularCohomologyMap (TopCat.ofHom (MappingCone.map
        (ContinuousMap.subtypeVal A) (ContinuousMap.subtypeVal B)
        ⟨hf.restrict, f.continuous.restrict hf⟩ f rfl)) n (relConeIso B n y) := by
  change relConeIso A n _ =
    TopCat.reducedSingularCohomologyMap (TopCat.ofHom (coneMapOfMapsTo f hf)) n (relConeIso B n y)
  rw [relConeIso_apply, relConeIso_apply, relConeApexIso_naturality f hf n y]
  exact ConcreteCategory.congr_hom (reducedSingularCohomologyIsoOfSubsetSingleton_hom_naturality
    R₂ (ZMod 2) R₂ (coneMapOfMapsTo f hf) (MappingCone.map_apex (f := subVal A) (f' := subVal B)
      (h := restrictMap f hf) (g := f) rfl) n) (relConeApexIso B n y)

private def reducedToAbs {Z : Type} [TopologicalSpace Z] (z₀ : Z) : (n : ℕ) →
    (TopCat.of Z).reducedSingularCohomology R₂ (ZMod 2) R₂ n →ₗ[ZMod 2]
      (TopCat.of Z).modTwoCohomology n
  | 0 => (biprod.inr ≫ ((TopCat.of Z).singularCohomology₀SplitIso R₂ (ZMod 2) R₂ z₀).inv).hom
  | _ + 1 => LinearMap.id

/-- Canonical $\mathbb{Z}/2\mathbb{Z}$-linear embedding
$H^n(X, A; \mathbb{Z}/2\mathbb{Z}) \hookrightarrow H^n(\mathrm{C}_A; \mathbb{Z}/2\mathbb{Z})$. -/
def relConeEmb {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ) :
    relModTwoCohomology (TopPair.ofSubset (X := TopCat.of X) A) n →ₗ[ZMod 2]
      (TopCat.of (MappingCone (ContinuousMap.subtypeVal A))).modTwoCohomology n :=
  (reducedToAbs (MappingCone.apex (ContinuousMap.subtypeVal A)) n).comp (relConeIso A n).toLinearMap

/-- Canonical left inverse $H^n(\mathrm{C}_A; \mathbb{Z}/2\mathbb{Z}) \to
H^n(X, A; \mathbb{Z}/2\mathbb{Z})$ to `relConeEmb` (two-sided inverse in degrees $n \ge 1$). -/
def relConeProj {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ) :
    (TopCat.of (MappingCone (ContinuousMap.subtypeVal A))).modTwoCohomology n →ₗ[ZMod 2]
      relModTwoCohomology (TopPair.ofSubset (X := TopCat.of X) A) n :=
  (relConeIso A n).symm.toLinearMap.comp
    ((TopCat.of (MappingCone (ContinuousMap.subtypeVal A))).reducedSingularCohomologyπ
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) n).hom

/-- `relConeProj` is a left inverse to `relConeEmb` in every degree $n \in \mathbb{N}$. -/
@[simp] theorem relConeProj_relConeEmb {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ)
    (x : relModTwoCohomology (TopPair.ofSubset (X := TopCat.of X) A) n) :
    relConeProj A n (relConeEmb A n x) = x := by
  cases n with
  | zero =>
    change (relConeIso A 0).symm (((biprod.inr ≫ ((coneObj A).singularCohomology₀SplitIso R₂
      (ZMod 2) R₂ (MappingCone.apex (subVal A))).inv) ≫
      (coneObj A).reducedSingularCohomologyπ R₂ (ZMod 2) R₂ 0) (relConeIso A 0 x)) = x
    rw [Category.assoc, TopCat.inr_singularCohomology₀SplitIso_inv_comp_π, ModuleCat.id_apply,
      LinearEquiv.symm_apply_apply]
  | succ m =>
    dsimp only [relConeProj, relConeEmb, reducedToAbs, LinearMap.comp_apply, LinearMap.id_apply,
      LinearEquiv.coe_coe]
    rw [TopCat.reducedSingularCohomologyπ_succ]; exact (relConeIso A (m + 1)).symm_apply_apply x

/-- In positive degrees $n + 1$, `relConeEmb` is also a right inverse to `relConeProj`. -/
@[simp] theorem relConeEmb_relConeProj_succ {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ)
    (z : (TopCat.of (MappingCone (ContinuousMap.subtypeVal A))).modTwoCohomology (n + 1)) :
    relConeEmb A (n + 1) (relConeProj A (n + 1) z) = z := by
  dsimp only [relConeEmb, relConeProj, reducedToAbs, LinearMap.comp_apply, LinearMap.id_apply,
    LinearEquiv.coe_coe]
  rw [TopCat.reducedSingularCohomologyπ_succ]; exact (relConeIso A (n + 1)).apply_symm_apply z

/-- `relConeEmb` is injective in every degree $n \in \mathbb{N}$. -/
theorem relConeEmb_injective {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ) :
    Function.Injective (relConeEmb A n) := fun _ _ h ↦ by
  simpa only [relConeProj_relConeEmb] using congrArg (relConeProj A n) h

/-- `relConeEmb A n x` coincides with `singularCohomologyπ` on `mappingConeApexPair` applied to
`relConeApexIso A n x`. -/
theorem relConeEmb_eq_apex_pi {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ)
    (x : relModTwoCohomology (TopPair.ofSubset (X := TopCat.of X) A) n) :
    relConeEmb A n x = (mappingConeApexPair (ContinuousMap.subtypeVal A)).singularCohomologyπ
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) n
      (relConeApexIso A n x) := by
  let i := subVal A; let v₀ := MappingCone.apex i
  cases n with
  | zero =>
    let y := pairπ₂ (mappingConeApexPair i) 0 (relConeApexIso A 0 x)
    let sIso := (coneObj A).singularCohomology₀SplitIso R₂ (ZMod 2) R₂ v₀
    have heval : (coneObj A).singularCohomology₀Eval R₂ (ZMod 2) R₂ v₀ y = 0 :=
      ConcreteCategory.congr_hom ((mappingConeApexPair
        i).singularCohomologyπ_comp_singularCohomology₀Eval R₂ (ZMod 2) R₂ ⟨v₀, rfl⟩)
        (relConeApexIso A 0 x)
    have hsplit : sIso.hom ≫ sIso.inv = (coneObj A).singularCohomology₀Eval R₂ (ZMod 2) R₂ v₀ ≫
        (coneObj A).singularCohomology₀η R₂ (ZMod 2) R₂ +
        (coneObj A).reducedSingularCohomologyπ R₂ (ZMod 2) R₂ 0 ≫ (biprod.inr ≫ sIso.inv) := by
      rw [← Category.comp_id sIso.hom, ← biprod.total, Category.assoc]
      simp only [sIso, Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
        TopCat.singularCohomology₀SplitIso_hom_fst_assoc,
        TopCat.inl_singularCohomology₀SplitIso_inv,
        TopCat.singularCohomology₀SplitIso_hom_snd_assoc]
    have hid := ConcreteCategory.congr_hom sIso.hom_inv_id y; rw [hsplit] at hid
    change (coneObj A).singularCohomology₀η R₂ (ZMod 2) R₂ ((coneObj A).singularCohomology₀Eval R₂
      (ZMod 2) R₂ v₀ y) + (biprod.inr ≫ sIso.inv) ((coneObj A).reducedSingularCohomologyπ R₂
      (ZMod 2) R₂ 0 y) = y at hid
    rw [heval, map_zero, zero_add] at hid; refine (?_ : relConeEmb A 0 x = _).trans hid
    dsimp only [relConeEmb, reducedToAbs, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [relConeIso_apply, TauCeti.reducedSingularCohomologyIsoOfSubsetSingleton_hom]; rfl
  | succ m =>
    have h1 : relConeEmb A (m + 1) x = ((coneObj A).reducedSingularCohomologyπ R₂ (ZMod 2) R₂
        (m + 1)) (pairπ₂ (mappingConeApexPair i) (m + 1) (relConeApexIso A (m + 1) x)) := by
      change relConeIso A (m + 1) x = _; rw [relConeIso_apply]
      exact ConcreteCategory.congr_hom
        (TauCeti.reducedSingularCohomologyIsoOfSubsetSingleton_hom R₂ (ZMod 2) R₂ v₀ (m + 1)) _
    exact h1.trans (by rw [TopCat.reducedSingularCohomologyπ_succ]; rfl)

/-- Pulling back `relConeEmb A n x` along `MappingCone.fromMappingCylinder` recovers the pullback
of `(TopPair.ofSubset A).singularCohomologyπ n x` along `MappingCylinder.proj`. -/
theorem singularCohomologyMap_fromMappingCylinder_relConeEmb {X : Type} [TopologicalSpace X]
    (A : Set X) (n : ℕ) (x : relModTwoCohomology (TopPair.ofSubset (X := TopCat.of X) A) n) :
    TopCat.singularCohomologyMap (TopCat.ofHom (MappingCone.fromMappingCylinder
        (ContinuousMap.subtypeVal A))) n (relConeEmb A n x) =
      TopCat.singularCohomologyMap (TopCat.ofHom (MappingCylinder.proj
          (ContinuousMap.subtypeVal A))) n ((TopPair.ofSubset (X := TopCat.of X)
          A).singularCohomologyπ (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
          (ModuleCat.of (ZMod 2) (ZMod 2)) n x) := by
  let i := subVal A; rw [relConeEmb_eq_apex_pi]
  have h1 := ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_naturality (R := R₂)
    (k := ZMod 2) (M := R₂) (mappingConeFromCylinderPairMap i) n) (relConeApexIso A n x)
  have h2 := ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_naturality (R := R₂)
    (k := ZMod 2) (M := R₂) (cylProjPair A) n) x
  simp only [ConcreteCategory.comp_apply] at h1 h2
  rw [mappingConeFromCylinderPairMap_fst] at h1; rw [cylProjPair_fst] at h2
  exact h1.trans ((congrArg (pairπ₂ (mappingCylinderSourcePair i) n)
    (singularCohomologyMap_fromCyl_relConeApexIso A n x)).trans h2.symm)

/-- Naturality of `relConeEmb` under maps of pairs $(X, A) \to (Y, B)$. -/
theorem relConeEmb_naturality {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) (n : ℕ)
    (y : relModTwoCohomology (TopPair.ofSubset (X := TopCat.of Y) B) n) :
    TopCat.modTwoCohomologyMap (TopCat.ofHom (MappingCone.map (ContinuousMap.subtypeVal A)
        (ContinuousMap.subtypeVal B) ⟨hf.restrict, f.continuous.restrict hf⟩ f rfl))
        n (relConeEmb B n y) =
      relConeEmb A n
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (TopCat.ofHom f) hf) n y) := by
  change TopCat.modTwoCohomologyMap (TopCat.ofHom (coneMapOfMapsTo f hf)) n (relConeEmb B n y) = _
  rw [relConeEmb_eq_apex_pi B n y, relConeEmb_eq_apex_pi A n]
  have hπ := ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_naturality (R := R₂)
    (k := ZMod 2) (M := R₂) (TopPair.ofSubsetMap (TopCat.ofHom (coneMapOfMapsTo f hf))
      (mapsTo_mappingConeMap_apex f hf)) n) (relConeApexIso B n y)
  simp only [ConcreteCategory.comp_apply] at hπ; rw [TopPair.ofSubsetMap_fst] at hπ
  exact hπ.trans (congrArg (pairπ₂ (mappingConeApexPair (subVal A)) n)
    (relConeApexIso_naturality f hf n y).symm)

end MappingConeEmbedding

/-! ### Part 2: Relative Steenrod Squares and Basic Properties -/

section RelativeSteenrodSquares

/-- Relative mod-$2$ Steenrod square
$\mathrm{Sq}^k_n \colon H^n(X, A; \mathbb{Z}/2\mathbb{Z}) \to_{\mathbb{Z}/2\mathbb{Z}}
H^{n+k}(X, A; \mathbb{Z}/2\mathbb{Z})$ induced via `relConeEmb` and `relConeProj`. -/
def relSq (sqInst : ∀ X : TopCat.{0}, SteenrodSquares X.modTwoCohomology)
    {X : Type} [TopologicalSpace X] (A : Set X) (k n : ℕ) :
    relModTwoCohomology (TopPair.ofSubset (X := TopCat.of X) A) n →ₗ[ZMod 2]
      relModTwoCohomology (TopPair.ofSubset (X := TopCat.of X) A) (n + k) :=
  let sqLin : (coneObj A).modTwoCohomology n →ₗ[ZMod 2] (coneObj A).modTwoCohomology (n + k) :=
    { toFun := (sqInst (coneObj A)).sq k n, map_add' := map_add ((sqInst (coneObj A)).sq k n)
      map_smul' c _ := by
        rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c with rfl | rfl <;> simp }
  (relConeProj A (n + k)).comp (sqLin.comp (relConeEmb A n))

/-- Explicit evaluation of `relSq`. -/
lemma relSq_apply (sqInst : ∀ X : TopCat.{0}, SteenrodSquares X.modTwoCohomology)
    {X : Type} [TopologicalSpace X] (A : Set X) (k n : ℕ)
    (x : relModTwoCohomology (TopPair.ofSubset (X := TopCat.of X) A) n) :
    relSq sqInst A k n x = relConeProj A (n + k)
      ((sqInst (TopCat.of (MappingCone (ContinuousMap.subtypeVal A)))).sq k n
        (relConeEmb A n x)) := (rfl)

/-- `relConeEmb` intertwines `relSq` with the absolute Steenrod square on $\mathrm{C}_A$. -/
theorem relConeEmb_relSq {sqInst : ∀ X : TopCat.{0}, SteenrodSquares X.modTwoCohomology}
    {dualInst : ∀ X : TopCat.{0}, DualSteenrodOps (ZMod 2) X.ModTwoHomology}
    (hSys : TopCat.IsNaturalModTwoSteenrodSystem sqInst dualInst) {X : Type} [TopologicalSpace X]
    (A : Set X) (k n : ℕ) (x : relModTwoCohomology (TopPair.ofSubset (X := TopCat.of X) A) n) :
    relConeEmb A (n + k) (relSq sqInst A k n x) =
      (sqInst (TopCat.of (MappingCone (ContinuousMap.subtypeVal A)))).sq k n
        (relConeEmb A n x) := by
  rw [relSq_apply]; rcases Nat.eq_zero_or_pos (n + k) with h0 | hpos
  · obtain ⟨rfl, rfl⟩ : n = 0 ∧ k = 0 := ⟨by omega, by omega⟩
    rw [(hSys.isSteenrodAlgebra _).sq_zero 0]
    exact congrArg (relConeEmb A 0) (relConeProj_relConeEmb A 0 x)
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hs : ∀ m' d, m' = d + 1 → ∀ z, relConeEmb A m' (relConeProj A m' z) = z := by
      rintro _ d rfl z; exact relConeEmb_relConeProj_succ A d z
    exact hs (n + k) m hm _

/-- Identity axiom for relative Steenrod squares: $\mathrm{Sq}^0_n(x) = x$. -/
theorem relSq_zero {sqInst : ∀ X : TopCat.{0}, SteenrodSquares X.modTwoCohomology}
    {dualInst : ∀ X : TopCat.{0}, DualSteenrodOps (ZMod 2) X.ModTwoHomology}
    (hSys : TopCat.IsNaturalModTwoSteenrodSystem sqInst dualInst) {X : Type} [TopologicalSpace X]
    (A : Set X) (n : ℕ) (x : relModTwoCohomology (TopPair.ofSubset (X := TopCat.of X) A) n) :
    relSq sqInst A 0 n x = x := by
  rw [relSq_apply, (hSys.isSteenrodAlgebra _).sq_zero n]; exact relConeProj_relConeEmb A n x

/-- Unstability axiom for relative Steenrod squares: $\mathrm{Sq}^k_n(x) = 0$ whenever $n < k$. -/
theorem relSq_of_gt {sqInst : ∀ X : TopCat.{0}, SteenrodSquares X.modTwoCohomology}
    {dualInst : ∀ X : TopCat.{0}, DualSteenrodOps (ZMod 2) X.ModTwoHomology}
    (hSys : TopCat.IsNaturalModTwoSteenrodSystem sqInst dualInst) {X : Type} [TopologicalSpace X]
    (A : Set X) {k n : ℕ} (hk : n < k)
    (x : relModTwoCohomology (TopPair.ofSubset (X := TopCat.of X) A) n) :
    relSq sqInst A k n x = 0 := by
  rw [relSq_apply, (hSys.isSteenrodAlgebra _).sq_of_gt _ hk]; exact map_zero _

/-- Naturality of relative Steenrod squares under maps of pairs $(X, A) \to (Y, B)$. -/
theorem relSq_naturality {sqInst : ∀ X : TopCat.{0}, SteenrodSquares X.modTwoCohomology}
    {dualInst : ∀ X : TopCat.{0}, DualSteenrodOps (ZMod 2) X.ModTwoHomology}
    (hSys : TopCat.IsNaturalModTwoSteenrodSystem sqInst dualInst) {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) (k n : ℕ)
    (y : relModTwoCohomology (TopPair.ofSubset (X := TopCat.of Y) B) n) :
    TopPair.singularCohomologyMap (TopPair.ofSubsetMap (TopCat.ofHom f) hf) (n + k)
        (relSq sqInst B k n y) =
      relSq sqInst A k n
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (TopCat.ofHom f) hf) n y) := by
  apply relConeEmb_injective A (n + k)
  rw [← relConeEmb_naturality f hf (n + k), relConeEmb_relSq hSys B k n y,
    hSys.cohomology_naturality (TopCat.ofHom (MappingCone.map (ContinuousMap.subtypeVal A)
      (ContinuousMap.subtypeVal B) ⟨hf.restrict, f.continuous.restrict hf⟩ f rfl)) k n,
    relConeEmb_naturality f hf n y, ← relConeEmb_relSq hSys]

/-- Compatibility of relative Steenrod squares with restriction to absolute cohomology
$\pi \colon H^n(X, A; \mathbb{Z}/2\mathbb{Z}) \to H^n(X; \mathbb{Z}/2\mathbb{Z})$. -/
theorem relSq_singularCohomologyπ {sqInst : ∀ X : TopCat.{0}, SteenrodSquares X.modTwoCohomology}
    {dualInst : ∀ X : TopCat.{0}, DualSteenrodOps (ZMod 2) X.ModTwoHomology}
    (hSys : TopCat.IsNaturalModTwoSteenrodSystem sqInst dualInst) {X : Type} [TopologicalSpace X]
    (A : Set X) (k n : ℕ) (x : relModTwoCohomology (TopPair.ofSubset (X := TopCat.of X) A) n) :
    (TopPair.ofSubset (X := TopCat.of X) A).singularCohomologyπ
        (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) (n + k)
        (relSq sqInst A k n x) =
      (sqInst (TopCat.of X)).sq k n
        ((TopPair.ofSubset (X := TopCat.of X) A).singularCohomologyπ
          (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) n x) := by
  let i := subVal A
  have _ : IsIso (cohMap₂ (TopCat.ofHom (MappingCylinder.proj i)) (n + k)) := by
    rw [← MappingCylinder.homotopyEquiv_toFun]
    exact (MappingCylinder.homotopyEquiv i).isIso_singularCohomologyMap R₂ (ZMod 2) R₂ (n + k)
  apply (ModuleCat.mono_iff_injective (cohMap₂ (TopCat.ofHom (MappingCylinder.proj i))
    (n + k))).1 inferInstance
  have h1 := singularCohomologyMap_fromMappingCylinder_relConeEmb A (n + k) (relSq sqInst A k n x)
  have h2 := singularCohomologyMap_fromMappingCylinder_relConeEmb A n x
  have hn1 := hSys.cohomology_naturality (TopCat.ofHom (fromCyl A)) k n (relConeEmb A n x)
  have hn2 := hSys.cohomology_naturality (TopCat.ofHom (MappingCylinder.proj i)) k n
    ((pTop A).singularCohomologyπ R₂ (ZMod 2) R₂ n x)
  rw [← h1, relConeEmb_relSq hSys A k n x]
  exact (hn1.trans (congrArg ((sqInst (cylObj A)).sq k n) h2)).trans hn2.symm

private lemma eqRec_relConeEmb {X : Type} [TopologicalSpace X] (A : Set X) {m₁ m₂ : ℕ}
    (hm : m₁ = m₂) (z : relModTwoCohomology (pTop A) m₁) :
    relConeEmb A m₂ (hm ▸ z) = hm ▸ relConeEmb A m₁ z := by cases hm; rfl

private lemma eqRec_castTarget {A : ℕ → Type*} [∀ n, AddCommGroup (A n)]
    [∀ n, Module (ZMod 2) (A n)] {n m m' : ℕ} (hm : m = m') (f : A n →ₗ[ZMod 2] A m)
    (z : A n) : GradedSqModule.castTarget hm f z = hm ▸ f z := by cases hm; rfl

/-- Graded mod-$2$ Adem relations for relative Steenrod squares: for $a < 2b$,
$\mathrm{Sq}^a_{n+b}(\mathrm{Sq}^b_n(x)) = \sum_{c=0}^{\lfloor a/2 \rfloor}
c_{\mathrm{Adem}}(a, b, c)\,\mathrm{Sq}^{a+b-c}_{n+c}(\mathrm{Sq}^c_n(x))$. -/
theorem relSq_adem {sqInst : ∀ X : TopCat.{0}, SteenrodSquares X.modTwoCohomology}
    {dualInst : ∀ X : TopCat.{0}, DualSteenrodOps (ZMod 2) X.ModTwoHomology}
    (hSys : TopCat.IsNaturalModTwoSteenrodSystem sqInst dualInst) {X : Type} [TopologicalSpace X]
    (A : Set X) {a b : ℕ} (hab : a < 2 * b) (n : ℕ)
    (x : relModTwoCohomology (TopPair.ofSubset (X := TopCat.of X) A) n) :
    relSq sqInst A a (n + b) (relSq sqInst A b n x) =
      ∑ c : Fin (a / 2 + 1), ademCoeff a b c.1 •
        ((by omega : n + c.1 + (a + b - c.1) = n + b + a) ▸
          relSq sqInst A (a + b - c.1) (n + c.1) (relSq sqInst A c.1 n x)) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [show (Finset.univ : Finset (Fin (0 / 2 + 1))) = {0} from by decide, Finset.sum_singleton,
      relSq_zero hSys]
    have h0 : ∀ c m, c = 0 → m = b → ∀ he : n + c + m = n + b + 0, relSq sqInst A b n x =
        ademCoeff 0 b c • (he ▸ relSq sqInst A m (n + c) (relSq sqInst A c n x)) := by
      rintro c m rfl rfl he
      rw [ademCoeff_of_le_two_mul _ (Nat.zero_le _), one_smul, relSq_zero hSys]; rfl
    exact h0 (0 : Fin 1).1 (0 + b - (0 : Fin 1).1) rfl (by simp) _
  · apply relConeEmb_injective A (n + b + a)
    rw [relConeEmb_relSq hSys A a (n + b), relConeEmb_relSq hSys A b n x]
    have hadem := LinearMap.congr_fun ((hSys.satisfiesGradedAdem (coneObj A)).adem ha hab n)
      (relConeEmb A n x)
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      TopCat.modTwoGradedSqModule_sq_apply] at hadem
    rw [hadem, map_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [map_smul, eqRec_relConeEmb A _, relConeEmb_relSq hSys A (a + b - c.1) (n + c.1),
      relConeEmb_relSq hSys A c.1 n x, eqRec_castTarget, TopCat.modTwoGradedSqModule_sq_apply]

end RelativeSteenrodSquares

/-! ### Part 3: Module Cartan Formula -/

section ModuleCartan

private lemma ofSubset_singularCup_r0_eq_r2 {X : Type} [TopologicalSpace X] (A : Set X)
    (p q n : ℕ) (h : p + q = n) (a : (TopCat.of X).modTwoCohomology p)
    (b : relModTwoCohomology (pTop A) q) :
    (pTop A).singularCup (ZMod 2) (λ_ R₀).inv (λ_ R₀).hom p q n h a b =
      (pTop A).singularCup (ZMod 2) r2Inv r2Hom p q n h a b := rfl

private lemma mono_prod_univ_singleton_pi (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (y₀ : Y) (n : ℕ) : Mono (pairπ₂ (TopPair.ofSubset (X := TopCat.of (X × Y))
      (Set.univ ×ˢ ({y₀} : Set Y))) n) := by
  let P := TopPair.ofSubset (X := TopCat.of (X × Y)) (Set.univ ×ˢ ({y₀} : Set Y))
  cases n with | zero => exact inferInstance | succ m =>
    let r : P.fst ⟶ P.snd := TopCat.ofHom ⟨fun p ↦ ⟨(p.1, y₀), Set.mem_prod.mpr ⟨trivial, rfl⟩⟩,
      (continuous_fst.prodMk continuous_const).subtype_mk _⟩
    have hsec : P.map ≫ r = 𝟙 P.snd := by
      ext q; exact Subtype.ext (Prod.ext rfl (Set.mem_singleton_iff.mp q.2.2).symm)
    have : Epi (cohMap₂ P.map m) := epi_of_epi_fac <| by
      rw [← TopCat.singularCohomologyMap_comp, hsec, TopCat.singularCohomologyMap_id]
    exact mono_pi_of_epi_map P m

private lemma relSq_prod_apex_cartan {sqInst : ∀ X : TopCat.{0}, SteenrodSquares X.modTwoCohomology}
    {dualInst : ∀ X : TopCat.{0}, DualSteenrodOps (ZMod 2) X.ModTwoHomology}
    (hSys : TopCat.IsNaturalModTwoSteenrodSystem sqInst dualInst) (X Y : Type)
    [TopologicalSpace X] [TopologicalSpace Y] (Z : Set (X × Y)) (y₀ : Y)
    (hZ : Z = Set.univ ×ˢ ({y₀} : Set Y)) (p q k : ℕ)
    (aProd : (TopCat.of (X × Y)).modTwoCohomology p) (bProd : relModTwoCohomology (pTop Z) q) :
    relSq sqInst Z k (p + q) ((pTop Z).singularCup (ZMod 2) r2Inv r2Hom p q (p + q) rfl aProd
        bProd) =
      ∑ j : Fin (k + 1), (by omega : (p + j.1) + (q + (k - j.1)) = (p + q) + k) ▸
        (pTop Z).singularCup (ZMod 2) r2Inv r2Hom (p + j.1) (q + (k - j.1))
          ((p + j.1) + (q + (k - j.1))) rfl ((sqInst (TopCat.of (X × Y))).sq j.1 p aProd)
          (relSq sqInst Z (k - j.1) q bProd) := by
  let Pp := pTop Z
  have hmono : Mono (pairπ₂ Pp ((p + q) + k)) := by
    subst hZ; exact mono_prod_univ_singleton_pi X Y y₀ ((p + q) + k)
  apply (ModuleCat.mono_iff_injective (pairπ₂ Pp ((p + q) + k))).1 hmono
  let bπ : (TopCat.of (X × Y)).modTwoCohomology q := pairπ₂ Pp q bProd
  have hL : pairπ₂ Pp (p + q) (Pp.singularCup (ZMod 2) r2Inv r2Hom p q (p + q) rfl aProd bProd) =
      GradedMonoid.GMul.mul aProd bπ :=
    (Pp.singularCohomologyπ_singularCup (ZMod 2) r2Inv r2Hom p q (p + q) rfl aProd bProd).trans
      (top_singularCup_eq_gmul _ aProd bπ)
  rw [relSq_singularCohomologyπ hSys Z k (p + q), hL,
    @IsSteenrodAlgebra.sq_mul_fin (TopCat.of (X × Y)).modTwoCohomology
      _ _ (sqInst _) (hSys.isSteenrodAlgebra _) p q k aProd bπ, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [SteenrodSquares.cartanTermIdx_apply, eqRec_singularCohomologyπ (by omega)]; congr 1
  rw [← top_singularCup_eq_gmul (TopCat.of (X × Y)), ← relSq_singularCohomologyπ hSys Z _ q bProd]
  exact (Pp.singularCohomologyπ_singularCup (ZMod 2) r2Inv r2Hom (p + j.1) (q + (k - j.1))
    ((p + j.1) + (q + (k - j.1))) rfl ((sqInst (TopCat.of (X × Y))).sq j.1 p aProd)
    (relSq sqInst Z (k - j.1) q bProd)).symm

private lemma relSq_module_cartan_step
    {sqInst : ∀ X : TopCat.{0}, SteenrodSquares X.modTwoCohomology}
    {dualInst : ∀ X : TopCat.{0}, DualSteenrodOps (ZMod 2) X.ModTwoHomology}
    (hSys : TopCat.IsNaturalModTwoSteenrodSystem sqInst dualInst)
    {X Y M : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace M]
    (A : Set X) {S : Set M} {Z : Set (X × Y)} (p q k : ℕ) (a : (TopCat.of X).modTwoCohomology p)
    (b : relModTwoCohomology (pTop A) q) (g : C(M, X)) (hg : Set.MapsTo (TopCat.ofHom g) S A)
    (φ : C(M, X × Y)) (hφ : Set.MapsTo (TopCat.ofHom φ) S Z)
    (aProd : (TopCat.of (X × Y)).modTwoCohomology p) (bProd : relModTwoCohomology (pTop Z) q)
    (haPull : cohMap₂ (TopPair.Hom.fst (TopPair.ofSubsetMap (TopCat.ofHom φ) hφ)) p aProd =
      cohMap₂ (TopPair.Hom.fst (TopPair.ofSubsetMap (TopCat.ofHom g) hg)) p a)
    (hbPull : pairMap₂ (TopPair.ofSubsetMap (TopCat.ofHom φ) hφ) q bProd =
      pairMap₂ (TopPair.ofSubsetMap (TopCat.ofHom g) hg) q b) (j : Fin (k + 1))
    (hjk : (p + j.1) + (q + (k - j.1)) = (p + q) + k) :
    pairMap₂ (TopPair.ofSubsetMap (TopCat.ofHom φ) hφ) ((p + q) + k)
        (hjk ▸ (pTop Z).singularCup (ZMod 2) r2Inv r2Hom (p + j.1) (q + (k - j.1))
          ((p + j.1) + (q + (k - j.1))) rfl ((sqInst (TopCat.of (X × Y))).sq j.1 p aProd)
          (relSq sqInst Z (k - j.1) q bProd)) =
      pairMap₂ (TopPair.ofSubsetMap (TopCat.ofHom g) hg) ((p + q) + k)
        (hjk ▸ (pTop A).singularCup (ZMod 2) r2Inv r2Hom (p + j.1) (q + (k - j.1))
          ((p + j.1) + (q + (k - j.1))) rfl ((sqInst (TopCat.of X)).sq j.1 p a)
          (relSq sqInst A (k - j.1) q b)) := by
  let Φ := TopPair.ofSubsetMap (TopCat.ofHom φ) hφ; let Ψ := TopPair.ofSubsetMap (TopCat.ofHom g) hg
  rw [eqRec_singularCohomologyMap_pair Φ, eqRec_singularCohomologyMap_pair Ψ]; congr 1
  have h1 := (TopPair.singularCup_naturality (ZMod 2) Φ r2Inv r2Hom (p + j.1) (q + (k - j.1))
    ((p + j.1) + (q + (k - j.1))) rfl ((sqInst (TopCat.of (X × Y))).sq j.1 p aProd)
    (relSq sqInst Z (k - j.1) q bProd)).symm
  have h2 := (TopPair.singularCup_naturality (ZMod 2) Ψ r2Inv r2Hom (p + j.1) (q + (k - j.1))
    ((p + j.1) + (q + (k - j.1))) rfl ((sqInst (TopCat.of X)).sq j.1 p a)
    (relSq sqInst A (k - j.1) q b)).symm
  have ha' : cohMap₂ (TopPair.Hom.fst Φ) (p + j.1) ((sqInst _).sq j.1 p aProd) =
      cohMap₂ (TopPair.Hom.fst Ψ) (p + j.1) ((sqInst _).sq j.1 p a) :=
    (hSys.cohomology_naturality (TopPair.Hom.fst Φ) j.1 p aProd).trans <|
      (congrArg ((sqInst (TopCat.of M)).sq j.1 p) haPull).trans
        (hSys.cohomology_naturality (TopPair.Hom.fst Ψ) j.1 p a).symm
  have hb' : pairMap₂ Φ (q + (k - j.1)) (relSq sqInst Z (k - j.1) q bProd) =
      pairMap₂ Ψ (q + (k - j.1)) (relSq sqInst A (k - j.1) q b) := by
    rw [relSq_naturality hSys φ hφ (k - j.1) q bProd, hbPull,
      ← relSq_naturality hSys g hg (k - j.1) q b]
  let cupM := (pTop S).singularCup (ZMod 2) r2Inv r2Hom (p + j.1) (q + (k - j.1))
    ((p + j.1) + (q + (k - j.1))) rfl
  have hm : cupM (cohMap₂ (TopPair.Hom.fst Φ) _ ((sqInst _).sq j.1 p aProd))
        (pairMap₂ Φ _ (relSq sqInst Z (k - j.1) q bProd)) =
      cupM (cohMap₂ (TopPair.Hom.fst Ψ) _ ((sqInst _).sq j.1 p a))
        (pairMap₂ Ψ _ (relSq sqInst A (k - j.1) q b)) := by rw [ha', hb']
  exact h1.trans (hm.trans h2.symm)

private lemma relSq_module_cartan_cyl
    {sqInst : ∀ X : TopCat.{0}, SteenrodSquares X.modTwoCohomology}
    {dualInst : ∀ X : TopCat.{0}, DualSteenrodOps (ZMod 2) X.ModTwoHomology}
    (hSys : TopCat.IsNaturalModTwoSteenrodSystem sqInst dualInst)
    {X : Type} [TopologicalSpace X] (A : Set X) (p q k : ℕ) (a : (TopCat.of X).modTwoCohomology p)
    (b : relModTwoCohomology (pTop A) q) :
    pairMap₂ (cylProjPair A) ((p + q) + k) (relSq sqInst A k (p + q)
        ((pTop A).singularCup (ZMod 2) r2Inv r2Hom p q _ rfl a b)) =
      pairMap₂ (cylProjPair A) ((p + q) + k) (∑ i : Fin (k + 1),
        (by omega : (p + i.1) + (q + (k - i.1)) = (p + q) + k) ▸ (pTop A).singularCup (ZMod 2)
          r2Inv r2Hom (p + i.1) (q + (k - i.1)) ((p + i.1) + (q + (k - i.1))) rfl
          ((sqInst (TopCat.of X)).sq i.1 p a) (relSq sqInst A (k - i.1) q b)) := by
  let i := subVal A; let Zp : Set (X × MappingCone i) := Set.univ ×ˢ {MappingCone.apex i}
  let P_prod := pTop Zp
  let pr₁ : TopCat.of (X × MappingCone i) ⟶ TopCat.of X := TopCat.ofHom ContinuousMap.fst
  let pr₂ : P_prod ⟶ mappingConeApexPair i :=
    TopPair.ofSubsetMap (TopCat.ofHom ContinuousMap.snd) fun _ hp ↦ hp.2
  let cupP := P_prod.singularCup (ZMod 2) r2Inv r2Hom
  let cupA := (pTop A).singularCup (ZMod 2) r2Inv r2Hom
  let aProd := cohMap₂ pr₁ p a; let bProd := pairMap₂ pr₂ q (relConeApexIso A q b)
  let φ : C(MappingCylinder i, X × MappingCone i) :=
    ⟨fun m ↦ (MappingCylinder.proj i m, fromCyl A m),
      (MappingCylinder.proj i).continuous.prodMk (fromCyl A).continuous⟩
  have hφ : Set.MapsTo (TopCat.ofHom φ) (Set.range (MappingCylinder.incl i)) Zp := by
    rintro _ ⟨x, rfl⟩
    exact Set.mem_prod.mpr
      ⟨trivial, Set.mem_singleton_iff.2 (MappingCone.fromMappingCylinder_incl x)⟩
  let Φ : mappingCylinderSourcePair i ⟶ P_prod := TopPair.ofSubsetMap (TopCat.ofHom φ) hφ
  have hΦ₁ : TopPair.Hom.fst Φ ≫ pr₁ = TopPair.Hom.fst (cylProjPair A) := by
    rw [TopPair.ofSubsetMap_fst, cylProjPair_fst]; ext m; rfl
  have hΦ₂ : Φ ≫ pr₂ = mappingConeFromCylinderPairMap i := by
    rw [mappingConeFromCylinderPairMap_def]
    exact TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (TopCat.ext fun _ ↦ rfl)
  have haPull : cohMap₂ (TopPair.Hom.fst Φ) p aProd =
      cohMap₂ (TopPair.Hom.fst (cylProjPair A)) p a := by
    have hc := ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp (R := R₂) (k := ZMod 2)
      (M := R₂) (TopPair.Hom.fst Φ) pr₁ p).symm a; rwa [hΦ₁] at hc
  have hbPull : pairMap₂ Φ q bProd = pairMap₂ (cylProjPair A) q b := by
    dsimp only [bProd]; rw [← TopPair.singularCohomologyMap_comp_apply, hΦ₂]
    exact singularCohomologyMap_fromCyl_relConeApexIso A q b
  have hcupEq : pairMap₂ (cylProjPair A) (p + q) (cupA p q (p + q) rfl a b) =
      pairMap₂ Φ (p + q) (cupP p q (p + q) rfl aProd bProd) := by
    rw [← TopPair.singularCup_naturality (ZMod 2) (cylProjPair A) r2Inv r2Hom p q _ rfl a b,
      ← TopPair.singularCup_naturality (ZMod 2) Φ r2Inv r2Hom p q _ rfl aProd bProd, haPull, hbPull]
  have hprod := relSq_prod_apex_cartan hSys X (MappingCone i) Zp (MappingCone.apex i) rfl p q k
    aProd bProd
  have hpull : pairMap₂ (cylProjPair A) ((p + q) + k) (relSq sqInst A k (p + q)
        (cupA p q (p + q) rfl a b)) =
      pairMap₂ Φ ((p + q) + k) (∑ j : Fin (k + 1),
        (by omega : (p + j.1) + (q + (k - j.1)) = (p + q) + k) ▸ cupP (p + j.1) (q + (k - j.1))
          _ rfl ((sqInst _).sq j.1 p aProd) (relSq sqInst Zp (k - j.1) q bProd)) := by
    dsimp only [pairMap₂, cylProjPair, Φ, cupA, cupP]
    rw [relSq_naturality hSys (MappingCylinder.proj i) (mapsTo_cylProjPair A) k (p + q),
      show TopPair.singularCohomologyMap (TopPair.ofSubsetMap (TopCat.ofHom
        (MappingCylinder.proj i)) (mapsTo_cylProjPair A)) (p + q) _ =
        pairMap₂ Φ (p + q) (cupP p q (p + q) rfl aProd bProd) from hcupEq,
      ← relSq_naturality hSys φ hφ k (p + q) (cupP p q _ rfl aProd bProd), hprod]
    dsimp only [P_prod]; rfl
  refine hpull.trans ?_; rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ relSq_module_cartan_step hSys A p q k a b
    (MappingCylinder.proj i) (mapsTo_cylProjPair A) φ hφ aProd bProd haPull hbPull j _

/-- Module Cartan formula for relative mod-$2$ Steenrod squares under the action of $H^*(X)$ on
$H^*(X, A)$: for $a \in H^p(X; \mathbb{Z}/2\mathbb{Z})$ and
$b \in H^q(X, A; \mathbb{Z}/2\mathbb{Z})$,
$\mathrm{Sq}^k_{p+q}(a \smile b) = \sum_{i=0}^k \mathrm{Sq}^i_p(a) \smile \mathrm{Sq}^{k-i}_q(b)$.
-/
theorem relSq_module_cartan {sqInst : ∀ X : TopCat.{0}, SteenrodSquares X.modTwoCohomology}
    {dualInst : ∀ X : TopCat.{0}, DualSteenrodOps (ZMod 2) X.ModTwoHomology}
    (hSys : TopCat.IsNaturalModTwoSteenrodSystem sqInst dualInst)
    {X : Type} [TopologicalSpace X] (A : Set X) (p q k : ℕ)
    (a : (TopCat.of X).modTwoCohomology p)
    (b : relModTwoCohomology (TopPair.ofSubset (X := TopCat.of X) A) q) :
    relSq sqInst A k (p + q) ((TopPair.ofSubset (X := TopCat.of X) A).singularCup (ZMod 2)
        (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom
        p q (p + q) rfl a b) =
      ∑ i : Fin (k + 1), (by omega : (p + i.1) + (q + (k - i.1)) = (p + q) + k) ▸
        (TopPair.ofSubset (X := TopCat.of X) A).singularCup (ZMod 2)
          (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom
          (p + i.1) (q + (k - i.1)) ((p + i.1) + (q + (k - i.1))) rfl
          ((sqInst (TopCat.of X)).sq i.1 p a) (relSq sqInst A (k - i.1) q b) := by
  have _ := isIso_cylProjPair_cohomology A ((p + q) + k)
  rw [ofSubset_singularCup_r0_eq_r2 A p q (p + q) rfl a b]
  refine (ModuleCat.mono_iff_injective (pairMap₂ (cylProjPair A) ((p + q) + k))).1 inferInstance ?_
  exact (relSq_module_cartan_cyl hSys A p q k a b).trans (congrArg _ (Finset.sum_congr rfl
    fun j _ ↦ by congr 1))

end ModuleCartan

/-! ### Part 4: Non-Trivial Boolean-Pair Witnesses -/

section Witnesses

private theorem exists_nonzero_bool_relModTwoCohomology :
    ∃ x : relModTwoCohomology (TopPair.ofSubset (X := TopCat.of Bool) ({false} : Set Bool)) 0,
      x ≠ 0 ∧ (TopPair.ofSubset (X := TopCat.of Bool) ({false} : Set Bool)).singularCup (ZMod 2)
        (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom 0 0 0 rfl
        ((TopPair.ofSubset (X := TopCat.of Bool) ({false} : Set Bool)).singularCohomologyπ
          (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 0 x) x =
        x := by
  let B := TopCat.of Bool; let P₀ := TopPair.ofSubset (X := B) ({false} : Set Bool)
  have hjoin (a b : Bool) : Joined a b → a = b := fun ⟨γ⟩ ↦ by
    rcases preconnectedSpace_iff_clopen.1 inferInstance _
        ((isClopen_discrete {a}).preimage γ.continuous) with he | hu
    · exact False.elim ((he ▸ Set.mem_preimage.2 (Set.mem_singleton_iff.2 γ.source) :
        (0 : unitInterval) ∈ ∅))
    · exact (Set.mem_singleton_iff.1 (by simpa [γ.target] using (hu ▸ Set.mem_univ 1 :
        (1 : unitInterval) ∈ γ ⁻¹' ({a} : Set Bool)))).symm
  obtain ⟨u, hu⟩ := TauCeti.exists_singularCohomologyZeroEval_eq (X := B) (k := ZMod 2)
    (fun b ↦ if b then 1 else 0) fun a b hab ↦ by rw [hjoin a b hab]
  let u' : P₀.fst.singularCohomology R₀ (ZMod 2) R₀ 0 := u
  have hu' (b : Bool) : singularCohomologyZeroEval b u' = if b then 1 else 0 := hu b
  have hmap : cohMap₀ P₀.map 0 u' = 0 := TauCeti.singularCohomologyZero_ext fun y ↦ by
    rw [TauCeti.singularCohomologyZeroEval_naturality,
      (Set.mem_singleton_iff.1 y.2 : P₀.map y = false), hu', map_zero]; decide
  obtain ⟨x, hx⟩ := (CategoryTheory.ShortComplex.moduleCat_exact_iff _).1
    (P₀.singularCohomology_exact_space R₀ (ZMod 2) R₀ 0) u' hmap
  refine ⟨x, fun hx0 ↦ (by decide : (0 : ZMod 2) ≠ 1) ?_, ?_⟩
  · have h1 := hu' true; rwa [← hx, hx0, map_zero, map_zero] at h1
  · apply (ModuleCat.mono_iff_injective (P₀.singularCohomologyπ R₀ (ZMod 2) R₀ 0)).1 inferInstance
    let π₀ := P₀.singularCohomologyπ R₀ (ZMod 2) R₀ 0; have hπ : π₀ x = u' := hx
    have hbu : B.singularCup (ZMod 2) (λ_ R₀).inv (λ_ R₀).hom 0 0 0 rfl u u = u :=
      TauCeti.singularCohomologyZero_ext fun b ↦ by
        rw [TauCeti.singularCohomologyZeroEval_singularCup, hu b]; cases b <;> decide
    exact ((P₀.singularCohomologyπ_singularCup (ZMod 2) (λ_ R₀).inv (λ_ R₀).hom 0 0 0 rfl
      (π₀ x) x).trans (by rw [hπ]; exact hbu)).trans hπ.symm

private theorem bool_relSq_witness {sqInst : ∀ X : TopCat.{0}, SteenrodSquares X.modTwoCohomology}
    {dualInst : ∀ X : TopCat.{0}, DualSteenrodOps (ZMod 2) X.ModTwoHomology}
    (hSys : TopCat.IsNaturalModTwoSteenrodSystem sqInst dualInst) :
    ∃ x₀ : relModTwoCohomology (TopPair.ofSubset (X := TopCat.of Bool) ({false} : Set Bool)) 0,
      x₀ ≠ 0 ∧ relSq sqInst ({false} : Set Bool) 0 0 x₀ = x₀ ∧
        relSq sqInst ({false} : Set Bool) 1 0 x₀ = 0 := by
  obtain ⟨x, hx, _⟩ := exists_nonzero_bool_relModTwoCohomology
  exact ⟨x, hx, relSq_zero hSys _ 0 x, relSq_of_gt hSys _ (by decide : 0 < 1) x⟩

end Witnesses

end PaperLib.AlgebraicTopology
