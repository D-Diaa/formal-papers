module

public import PaperLib.AlgebraicTopology.CellComplex.TwistedFoxLoops
public import PaperLib.GroupTheory.Quotient.BlanchfieldLyndon
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicTopology.ClassifyingSpace.PresentationComplex
public import TauCeti.AlgebraicTopology.LocalCoefficient.Representation
public import TauCeti.AlgebraicTopology.Singular.Twisted.Basic
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

import PaperLib.AlgebraicTopology.Cellular.Twisted
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.AlgebraicTopology.Cellular.Boundary
import TauCeti.AlgebraicTopology.Singular.DiskSphere
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.AlgebraicTopology.Singular.Twisted.ConstantNaturality
import TauCeti.AlgebraicTopology.Singular.Twisted.Zero
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.Geometry.Convex.ConvexSpace.Defs
import TauCeti.Topology.Circle.Loop
import TauCeti.Topology.UnitInterval.OpenSquare

/-!
# Twisted Second Homology of Presentation Complexes and Fox Matrix Kernels

This module connects the second twisted singular homology
$H_2(\mathrm{PresentationComplex}\ R; \mathbb{C}_\rho)$ of a finite presentation $2$-complex
`Y = TauCeti.PresentationComplex R` to the kernel of the evaluated Fox matrix from
`PaperLib.GroupTheory.Quotient.BlanchfieldLyndon`, building on the circle homology and Fox loop
chains constructed in `PaperLib.AlgebraicTopology.CellComplex.TwistedFoxLoops`.

## Main declarations

* `AlgebraicTopology.not_isZero_twistedHomology_two_presentationComplex_of_exists_foxKernel`:
  nonvanishing of $H_2(\mathrm{PresentationComplex}\ R; \mathbb{C}_\rho)$ from a nonzero vector in
  the kernel of the evaluated Fox matrix.
* `AlgebraicTopology.not_isZero_twistedHomology_two_presentationComplex_zmodTwo`,
  `AlgebraicTopology.not_isZero_twistedHomology_two_presentationComplex_zmodThree`:
  concrete nonvanishing witnesses on $\langle x \mid x^2 \rangle$ and $\langle x \mid x^3 \rangle$.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Convexity Metric Set Simplicial TauCeti
  Topology Topology.RelCWComplex unitInterval
open CategoryTheory.Limits (IsZero Cofan)
open TauCeti.LocalCoefficientSystem (constantFunctor constantFunctor_obj_map pullback
  pullback_obj_obj pullbackCompIso pullbackConstantIso twistedHomologyConstantIso
  twistedHomologyConstantIso_hom_space_naturality twistedHomologyCoefficientMap
  twistedHomologyCoefficientMap_comp twistedHomologyCoefficientMap_id twistedHomologyMap
  twistedHomologyMap_comp twistedHomologyMap_naturality twistedChainComplexConstantIso
  twistedChainComplexCoefficientMap twistedChainComplexCoefficientMap_f_ι_apply
  twistedChainComplexMap twistedChainComplexMap_f_ι_apply ι_twistedChainComplexConstantIso_inv_f
  ιTwistedChainComplex ιTwistedChainComplex_congr simplyConnectedTrivializationIso)
open scoped ContinuousMap

namespace AlgebraicTopology

/-! ### 1. Twisted Second Homology Nonvanishing from Fox Matrix Kernels -/

section MainTheorem

private abbrev presUniv {S : Type} (R : Set (FreeGroup S)) : Set (PresentationComplex R) := univ

private lemma map_eqToHom_heq {X : TopCat.{0}} (L : LocalCoefficientSystem.{0, 0, 0} ℂ X)
    {a b : FundamentalGroupoid X} (p : a = b) (x : L.obj a) :
    (L.map (eqToHom p)).hom x ≍ x := by subst p; simp

private def twistedPairHomologyCoeffIso {R : Type} [Ring R] (P : TopPair.{0})
    {L₁ L₂ : LocalCoefficientSystem.{0, 0, 0} R P.fst} (e : L₁ ≅ L₂) (k : ℕ) :
    P.twistedHomology L₁ k ≅ P.twistedHomology L₂ k where
  hom := P.twistedHomologyCoefficientMap e.hom k
  inv := P.twistedHomologyCoefficientMap e.inv k
  hom_inv_id := by
    rw [← P.twistedHomologyCoefficientMap_comp, Iso.hom_inv_id, P.twistedHomologyCoefficientMap_id]
  inv_hom_id := by
    rw [← P.twistedHomologyCoefficientMap_comp, Iso.inv_hom_id, P.twistedHomologyCoefficientMap_id]

private def twistedHomologyCoeffIso {X : TopCat.{0}}
    {L₁ L₂ : LocalCoefficientSystem.{0, 0, 0} ℂ X} (e : L₁ ≅ L₂) (k : ℕ) :
    L₁.twistedHomology k ≅ L₂.twistedHomology k where
  hom := twistedHomologyCoefficientMap e.hom k
  inv := twistedHomologyCoefficientMap e.inv k
  hom_inv_id := by
    rw [← twistedHomologyCoefficientMap_comp, Iso.hom_inv_id, twistedHomologyCoefficientMap_id]
  inv_hom_id := by
    rw [← twistedHomologyCoefficientMap_comp, Iso.inv_hom_id, twistedHomologyCoefficientMap_id]

private lemma twistedHomologyMap_congr {X Y : TopCat.{0}} {f g : X ⟶ Y} (h : f = g)
    (L : LocalCoefficientSystem.{0, 0, 0} ℂ Y) (k : ℕ) :
    twistedHomologyMap f L k =
      twistedHomologyCoefficientMap (eqToIso (congrArg
        (fun p : X ⟶ Y ↦ (pullback p.hom).obj L) h)).hom k ≫ twistedHomologyMap g L k := by
  subst h; simp

private lemma topPair_twistedHomologyMap_congr {P Q : TopPair.{0}} {f g : P ⟶ Q} (h : f = g)
    (L : LocalCoefficientSystem.{0, 0, 0} ℂ Q.fst) (k : ℕ) :
    TopPair.twistedHomologyMap f L k = P.twistedHomologyCoefficientMap
      (eqToIso (congrArg (fun m : P ⟶ Q ↦
        (pullback (TopPair.Hom.fst m).hom).obj L) h)).hom k ≫ TopPair.twistedHomologyMap g L k := by
  subst h; simp

private lemma twistedHomologyCoefficientMap_smul_eq {X : TopCat.{0}}
    (L : LocalCoefficientSystem.{0, 0, 0} ℂ X) (a : ℂ) (θ : L ⟶ L)
    (hθ : ∀ y (v : L.obj y), (θ.app y).hom v = a • v) (x : L.twistedHomology 1) :
    (twistedHomologyCoefficientMap θ 1).hom x = a • x := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (L.twistedChainComplex.homologyπ 1)).mp
    inferInstance x
  rw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply,
    ← map_smul]
  congr 1; apply L.twistedChainComplex.moduleCat_iCycles_injective
  rw [← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i, ModuleCat.comp_apply, map_smul]
  have hlin : (twistedChainComplexCoefficientMap θ).f 1 =
      ModuleCat.ofHom (a • (LinearMap.id : L.twistedChainComplex.X 1 →ₗ[ℂ] _)) := by
    apply LocalCoefficientSystem.twistedChainComplex_hom_ext; intro s
    rw [LocalCoefficientSystem.ιTwistedChainComplex_twistedChainComplexCoefficientMap_f]
    ext v; simp [hθ]
  rw [hlin]; rfl

private lemma constantFunctor_hom_eq_map_app {Z : TopCat.{0}} [PathConnectedSpace Z]
    (M : ModuleCat.{0} ℂ) (z₀ : Z)
    (Φ : (constantFunctor (R := ℂ) Z).obj M ⟶ (constantFunctor (R := ℂ) Z).obj M) :
    Φ = (constantFunctor (R := ℂ) Z).map (Φ.app (FundamentalGroupoid.mk z₀)) := by
  ext y v; obtain ⟨p⟩ := PathConnectedSpace.joined z₀ y.as
  have hnat := Φ.naturality (Path.Homotopic.Quotient.mk p)
  erw [constantFunctor_obj_map, Category.comp_id, Category.id_comp] at hnat
  rw [LocalCoefficientSystem.constantFunctor_map_app]
  exact congrArg (fun f ↦ f.hom v) hnat

private def universalBoundaryToCircle : TopCat.diskBoundary.{0} 2 ⟶ TopCat.of Circle :=
  TwoCellAttachment.attachingMap (fun _ : PUnit.{1} ↦ Circle.expLoop) PUnit.unit

private lemma universalBoundaryToCircle_eq (z : TopCat.diskBoundary.{0} 2) :
    let q : I × I := Homeomorph.piFinTwo (fun _ ↦ I)
      (diskHomeomorphCube 2 (TopCat.diskBoundaryInclusion 2 z))
    universalBoundaryToCircle z = if q.1 = 0 then unitToCircle q.2 else 1 := by
  intro q; let γ : PUnit.{1} → Path (1 : Circle) 1 := fun _ ↦ Circle.expLoop
  apply TwoCellAttachment.incl_injective (γ := γ)
  rw [universalBoundaryToCircle, TwoCellAttachment.incl_attachingMap_apply,
    TwoCellAttachment.diskCell_apply]
  have hq : (diskHomeomorphCube 2 (TopCat.diskBoundaryInclusion 2 z) 0,
      diskHomeomorphCube 2 (TopCat.diskBoundaryInclusion 2 z) 1) = q := rfl
  have hmem : q ∉ Ioo (0 : I) 1 ×ˢ Ioo (0 : I) 1 :=
    (piFinTwo_diskHomeomorphCube_notMem_iff _).2 ⟨z, rfl⟩
  rw [hq]; split_ifs with h0
  · rcases q with ⟨q1, q2⟩; have : q1 = 0 := h0; subst this; rw [TwoCellAttachment.cell_apply_zero]
    exact congrArg (TwoCellAttachment.incl γ)
      ((Circle.expLoop_apply q2).trans (unitToCircle_apply q2).symm)
  · rcases q with ⟨q1, q2⟩
    rcases unitInterval.notMem_Ioo_prod_Ioo_iff.1 hmem with hq10 | hq11 | hq20 | hq21
    · exact absurd hq10 h0
    · have : q1 = 1 := hq11; subst this; exact TwoCellAttachment.cell_apply_one PUnit.unit q2
    · have : q2 = 0 := hq20; subst this; exact TwoCellAttachment.cell_source PUnit.unit q1
    · have : q2 = 1 := hq21; subst this; exact TwoCellAttachment.cell_target PUnit.unit q1

private lemma cellAttachingMap_two {S : Type} (R : Set (FreeGroup S)) (r : R) :
    cellAttachingMap (C := presUniv R) ((PresentationComplex.cellTwoEquiv R).symm r) =
      universalBoundaryToCircle ≫ TopCat.ofHom (skelLoop R r.1).toCircle := by
  refine ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
  change (cellAttachingMap (C := presUniv R) ((PresentationComplex.cellTwoEquiv R).symm r) z :
      PresentationComplex R) =
    ((skelLoop R r.1).toCircle (universalBoundaryToCircle z) : PresentationComplex R)
  rw [coe_cellAttachingMap_apply, PresentationComplex.map_cellTwoEquiv_symm,
    TwoCellAttachment.diskCell_apply, Homeomorph.symm_apply_apply]
  let q : I × I := Homeomorph.piFinTwo (fun _ ↦ I)
    (diskHomeomorphCube 2 (TopCat.diskBoundaryInclusion 2 z))
  have hmem : q ∉ Ioo (0 : I) 1 ×ˢ Ioo (0 : I) 1 :=
    (piFinTwo_diskHomeomorphCube_notMem_iff _).2 ⟨z, rfl⟩
  have hub : universalBoundaryToCircle z = if q.1 = 0 then unitToCircle q.2 else 1 :=
    universalBoundaryToCircle_eq z
  rw [hub]; split_ifs with h0
  · rw [show (diskHomeomorphCube 2 (TopCat.diskBoundaryInclusion 2 z) 0,
        diskHomeomorphCube 2 (TopCat.diskBoundaryInclusion 2 z) 1) = (0, q.2) from Prod.ext h0 rfl,
      TwoCellAttachment.cell_apply_zero, Path.toCircle_unitToCircle, coe_skelLoop_apply]
  · rw [Path.toCircle_one, baseSkel_coe]
    rcases unitInterval.notMem_Ioo_prod_Ioo_iff.1 hmem with hq10 | hq11 | hq20 | hq21
    · exact absurd hq10 h0
    · rw [show (diskHomeomorphCube 2 (TopCat.diskBoundaryInclusion 2 z) 0,
          diskHomeomorphCube 2 (TopCat.diskBoundaryInclusion 2 z) 1) = (1, q.2) from
        Prod.ext hq11 rfl, TwoCellAttachment.cell_apply_one]
    · rw [show (diskHomeomorphCube 2 (TopCat.diskBoundaryInclusion 2 z) 0,
          diskHomeomorphCube 2 (TopCat.diskBoundaryInclusion 2 z) 1) = (q.1, 0) from
        Prod.ext rfl hq20, TwoCellAttachment.cell_source]
    · rw [show (diskHomeomorphCube 2 (TopCat.diskBoundaryInclusion 2 z) 0,
          diskHomeomorphCube 2 (TopCat.diskBoundaryInclusion 2 z) 1) = (q.1, 1) from
        Prod.ext rfl hq21, TwoCellAttachment.cell_target]

private def sphBoundaryClass :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℂ) 1).obj
      (ModuleCat.of ℂ ℂ)).obj (TopCat.diskBoundary.{0} 2) :=
  ((reducedSingularHomologyι (ModuleCat.of ℂ ℂ) 1).app (TopCat.diskBoundary.{0} 2)).hom
    ((reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℂ ℂ) 1).inv.hom (1 : ℂ))

private def univCircleCoeff : ℂ :=
  (exists_eq_smul_circleExpClass
    ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℂ) 1).obj
      (ModuleCat.of ℂ ℂ)).map universalBoundaryToCircle).hom sphBoundaryClass)).choose

private lemma univCircleCoeff_spec :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℂ) 1).obj
      (ModuleCat.of ℂ ℂ)).map universalBoundaryToCircle).hom sphBoundaryClass =
      univCircleCoeff • circleExpClass :=
  (exists_eq_smul_circleExpClass _).choose_spec

private lemma pullback_skelTwo_obj_eq {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ)
    {Z : TopCat.{0}} (f : Z ⟶ skeletonObj (presUniv R) 2) (z : FundamentalGroupoid Z) :
    ((pullback f.hom).obj (skelTwoLocalSystem R ρ)).obj z = ModuleCat.of ℂ ℂ :=
  (pullback_obj_obj f.hom (skelTwoLocalSystem R ρ) z).trans (skelTwoLocalSystem_obj R ρ _)

private lemma eqToIso_hom_apply_heq {A B : ModuleCat.{0} ℂ} (h : A = B) (x : A) :
    (eqToIso h).hom.hom x ≍ x := by subst h; simp

private lemma exists_circleRelatorTrivialization {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ)
    (r : R) :
    let f : TopCat.of Circle ⟶ skeletonObj (presUniv R) 2 :=
      TopCat.ofHom (skelLoop R r.1).toCircle
    Nonempty ((constantFunctor (R := ℂ) (TopCat.of Circle)).obj (ModuleCat.of ℂ ℂ) ≅
      (pullback f.hom).obj (skelTwoLocalSystem R ρ)) := by
  intro f
  let Lc := (pullback f.hom).obj (skelTwoLocalSystem R ρ)
  let gen : FundamentalGroup (TopCat.of Circle) (1 : Circle) :=
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop)
  have h1 : f (1 : Circle) = baseSkel R := Path.toCircle_one (skelLoop R r.1)
  have hmap_id :
      (skelTwoLocalSystem R ρ).map (Path.Homotopic.Quotient.mk (skelLoop R r.1)) = 𝟙 _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun (w : ℂ) ↦ ?_)
    erw [skelTwoLocalSystem_map_skelLoop, PresentedGroup.one_of_mem r.2, map_one, map_one,
      Units.val_one, one_mul]; rfl
  have hgen : Lc.monodromyRepresentation (1 : Circle) gen = (1 : Module.End ℂ _) := by
    refine LinearMap.ext fun v ↦ ?_
    have hp : (Circle.expLoop.map (skelLoop R r.1).toCircle.continuous).cast h1.symm h1.symm =
        skelLoop R r.1 := Path.ext (funext fun t ↦ by
      change (skelLoop R r.1).toCircle (Circle.expLoop t) = skelLoop R r.1 t
      rw [Circle.expLoop_apply, Path.toCircle_exp])
    have hc := FundamentalGroupoid.conj_eqToHom
      (p := Path.Homotopic.Quotient.mk (Circle.expLoop.map (skelLoop R r.1).toCircle.continuous))
      h1.symm h1.symm
    rw [← Path.Homotopic.Quotient.mk_cast, hp] at hc
    have hgen_eq := congrArg (fun m ↦ eqToHom (congrArg FundamentalGroupoid.mk h1) ≫ m ≫
      eqToHom (congrArg FundamentalGroupoid.mk h1.symm)) hc
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hgen_eq
    rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] at hgen_eq
    change ((skelTwoLocalSystem R ρ).map (Path.Homotopic.Quotient.mk
      (Circle.expLoop.map (skelLoop R r.1).toCircle.continuous))).hom v = v
    rw [hgen_eq]
    erw [(skelTwoLocalSystem R ρ).map_comp, (skelTwoLocalSystem R ρ).map_comp, hmap_id,
      Category.id_comp, ← (skelTwoLocalSystem R ρ).map_comp, eqToHom_trans, eqToHom_refl,
      (skelTwoLocalSystem R ρ).map_id, ModuleCat.id_apply]
  have hpow (k : ℤ) : Lc.monodromyRepresentation (1 : Circle) (gen ^ k) = 1 := by
    have hinv : Lc.monodromyRepresentation (1 : Circle) gen⁻¹ = 1 := by
      have h := congrArg (Lc.monodromyRepresentation (1 : Circle)) (mul_inv_cancel gen)
      rwa [map_mul, map_one, hgen, one_mul] at h
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih => rw [zpow_add_one, map_mul, ih, hgen, mul_one]
    | pred k ih => rw [zpow_sub_one, map_mul, ih, hinv, mul_one]
  have htriv : (Lc.monodromyRepresentation (1 : Circle)).IsTrivial := by
    refine ⟨fun g ↦ ?_⟩
    let n : ℤ := Multiplicative.toAdd (Circle.fundamentalGroupMulEquiv (1 : Circle) g)
    have hg : g = gen ^ n := by
      apply (Circle.fundamentalGroupMulEquiv (1 : Circle)).injective
      rw [map_zpow, Circle.fundamentalGroupMulEquiv_expLoop]
      change _ = Multiplicative.ofAdd (n • (1 : ℤ)); rw [zsmul_one]; exact (ofAdd_toAdd _).symm
    rw [hg, hpow n]; rfl
  obtain ⟨e⟩ := ((LocalCoefficientSystem.isConstant_tfae Lc (1 : Circle)).out 4 2).mp htriv
  exact ⟨(constantFunctor (R := ℂ) (TopCat.of Circle)).mapIso
    (eqToIso (pullback_skelTwo_obj_eq R ρ f (FundamentalGroupoid.mk (1 : Circle)))).symm ≪≫
    e.symm⟩

private lemma circleExpClass_pushforward {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ)
    (r : R)
    (triv : (constantFunctor (R := ℂ) (TopCat.of Circle)).obj (ModuleCat.of ℂ ℂ) ≅
      (pullback (TopCat.ofHom (skelLoop R r.1).toCircle).hom).obj (skelTwoLocalSystem R ρ)) :
    let f : TopCat.of Circle ⟶ skeletonObj (presUniv R) 2 :=
      TopCat.ofHom (skelLoop R r.1).toCircle
    let hfib := pullback_skelTwo_obj_eq R ρ f (FundamentalGroupoid.mk (1 : Circle))
    let ν : ℂ :=
      (eqToIso hfib).hom.hom ((triv.hom.app (FundamentalGroupoid.mk (1 : Circle))).hom (1 : ℂ))
    (((skeletonPair (presUniv R) 1).twistedHomologyπ (skelTwoLocalSystem R ρ) 1).hom
      ((twistedHomologyMap f (skelTwoLocalSystem R ρ) 1).hom
        ((twistedHomologyCoefficientMap triv.hom 1).hom
          ((twistedHomologyConstantIso (TopCat.of Circle)
            (ModuleCat.of ℂ ℂ) 1).inv.hom circleExpClass)))) =
      ν • relLoopClass R ρ (skelLoop R r.1) 1 := by
  intro f hfib ν; let L₂ := skelTwoLocalSystem R ρ; let Lc := (pullback f.hom).obj L₂
  let Q := skeletonPair (presUniv R) 1
  let L₂' : LocalCoefficientSystem.{0, 0, 0} ℂ Q.fst := L₂
  let φ := (twistedChainComplexConstantIso (TopCat.of Circle) (ModuleCat.of ℂ ℂ)).inv ≫
    twistedChainComplexCoefficientMap triv.hom ≫ twistedChainComplexMap f L₂ ≫
    Q.twistedChainComplexπ L₂'
  let C₀ := ((singularChainComplexFunctor (ModuleCat.{0} ℂ)).obj (ModuleCat.of ℂ ℂ)).obj
    (TopCat.of Circle)
  let z₀ := C₀.moduleCatCyclesMk (pathChain ℂ Circle.expLoop.toContinuousMap) 0 (by simp)
    (by rw [singularChains_d_pathChain]; simp)
  have hmap : (((skeletonPair (presUniv R) 1).twistedHomologyπ L₂ 1).hom
      ((twistedHomologyMap f L₂ 1).hom ((twistedHomologyCoefficientMap triv.hom 1).hom
        ((twistedHomologyConstantIso (TopCat.of Circle) (ModuleCat.of ℂ ℂ) 1).inv.hom
          circleExpClass)))) = (HomologicalComplex.homologyMap φ 1).hom circleExpClass := by
    have h12 : HomologicalComplex.homologyMap (twistedChainComplexMap f L₂ ≫
        Q.twistedChainComplexπ L₂') 1 =
        twistedHomologyMap f L₂ 1 ≫ Q.twistedHomologyπ L₂' 1 :=
      HomologicalComplex.homologyMap_comp _ _ 1
    have hcomp : (twistedHomologyConstantIso (TopCat.of Circle) (ModuleCat.of ℂ ℂ) 1).inv ≫
        twistedHomologyCoefficientMap triv.hom 1 ≫ twistedHomologyMap f L₂ 1 ≫
        Q.twistedHomologyπ L₂' 1 = HomologicalComplex.homologyMap φ 1 := by
      have h2 : HomologicalComplex.homologyMap (twistedChainComplexCoefficientMap triv.hom ≫
          (twistedChainComplexMap f L₂ ≫ Q.twistedChainComplexπ L₂')) 1 =
          twistedHomologyCoefficientMap triv.hom 1 ≫ twistedHomologyMap f L₂ 1 ≫
          Q.twistedHomologyπ L₂' 1 :=
        (HomologicalComplex.homologyMap_comp _ _ 1).trans (congrArg _ h12)
      have h3 : HomologicalComplex.homologyMap φ 1 =
          HomologicalComplex.homologyMap (twistedChainComplexConstantIso (TopCat.of Circle)
            (ModuleCat.of ℂ ℂ)).inv 1 ≫
          twistedHomologyCoefficientMap triv.hom 1 ≫ twistedHomologyMap f L₂ 1 ≫
          Q.twistedHomologyπ L₂' 1 :=
        (HomologicalComplex.homologyMap_comp _ _ 1).trans (congrArg _ h2)
      exact (congrArg (· ≫ _) (LocalCoefficientSystem.twistedHomologyConstantIso_inv
        (TopCat.of Circle) (ModuleCat.of ℂ ℂ) 1)).trans h3.symm
    rw [← hcomp]; rfl
  rw [hmap, circleExpClass_eq]
  change (HomologicalComplex.homologyMap φ 1).hom (C₀.homologyπ 1 z₀) = _
  rw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply]
  let Crel := Q.twistedChainComplex L₂'
  have hcyc : (HomologicalComplex.cyclesMap φ 1).hom z₀ =
      Crel.moduleCatCyclesMk (loopChain R ρ (skelLoop R r.1) ν) 0 (by simp)
        (loopChain_d_eq_zero R ρ (skelLoop R r.1) ν) := by
    apply Crel.moduleCat_iCycles_injective
    dsimp only [z₀]
    rw [← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i, ModuleCat.comp_apply,
      HomologicalComplex.iCycles_moduleCatCyclesMk, HomologicalComplex.iCycles_moduleCatCyclesMk]
    let σ₀ := TauCeti.TopCat.simplex₁ (X := TopCat.of Circle) Circle.expLoop.toContinuousMap
    have h1 : ((twistedChainComplexConstantIso (TopCat.of Circle)
          (ModuleCat.of ℂ ℂ)).inv.f 1).hom (pathChain ℂ Circle.expLoop.toContinuousMap) =
        (ιTwistedChainComplex ((constantFunctor (TopCat.of Circle)).obj (ModuleCat.of ℂ ℂ))
          1 σ₀).hom (1 : ℂ) := by
      have hpe : pathChain ℂ Circle.expLoop.toContinuousMap =
          (CategoryTheory.Limits.Sigma.ι (fun _ : (TopCat.toSSet.obj (TopCat.of Circle)) _⦋1⦌ ↦
            ModuleCat.of ℂ ℂ) σ₀).hom (1 : ℂ) := rfl
      erw [hpe, ← ModuleCat.comp_apply, ι_twistedChainComplexConstantIso_inv_f]; rfl
    let ν₀ := (triv.hom.app (FundamentalGroupoid.mk (1 : Circle))).hom (1 : ℂ)
    have h2 : ((twistedChainComplexCoefficientMap triv.hom).f 1).hom
        ((ιTwistedChainComplex _ 1 σ₀).hom (1 : ℂ)) =
        (Lc.ιTwistedChainComplex 1 σ₀).hom ((Lc.map (eqToHom
          (LocalCoefficientSystem.initialVertex_simplex₁ Circle.expLoop).symm)).hom ν₀) := by
      erw [twistedChainComplexCoefficientMap_f_ι_apply]; congr 1
      have hnat := congrArg (fun m ↦ m.hom (1 : ℂ)) (triv.hom.naturality
        (eqToHom (LocalCoefficientSystem.initialVertex_simplex₁ Circle.expLoop).symm))
      erw [constantFunctor_obj_map, Category.id_comp] at hnat; exact hnat
    have hσ : (TopCat.toSSet.map f).app _ σ₀ =
        TauCeti.TopCat.simplex₁ (skelLoop R r.1).toContinuousMap := by
      apply ((skeletonObj (presUniv R) 2).toSSetObjEquiv (.op ⦋1⦌)).injective; ext s
      have hs1 : ((skeletonObj (presUniv R) 2).toSSetObjEquiv (.op ⦋1⦌))
          ((TopCat.toSSet.map f).app _ σ₀) s =
          f (((TopCat.of Circle).toSSetObjEquiv (.op ⦋1⦌)) σ₀ s) := rfl
      rw [hs1, TauCeti.TopCat.toSSetObjEquiv_simplex₁, TauCeti.TopCat.toSSetObjEquiv_simplex₁]
      exact congrArg Subtype.val (by
        change (skelLoop R r.1).toCircle (Circle.expLoop (StdSimplex.homeomorphI s)) =
          skelLoop R r.1 (StdSimplex.homeomorphI s)
        rw [Circle.expLoop_apply, Path.toCircle_exp])
    have h3 : ((twistedChainComplexMap f L₂).f 1).hom ((Lc.ιTwistedChainComplex 1 σ₀).hom
        ((Lc.map (eqToHom (LocalCoefficientSystem.initialVertex_simplex₁
          Circle.expLoop).symm)).hom ν₀)) = loopAbsChain R ρ (skelLoop R r.1) ν := by
      rw [twistedChainComplexMap_f_ι_apply, loopAbsChain_eq]
      refine ιTwistedChainComplex_congr L₂ hσ ?_
      exact ((map_eqToHom_heq Lc _ ν₀).trans
        (eqToIso_hom_apply_heq hfib ν₀).symm).trans (map_eqToHom_heq L₂ _ ν).symm
    have hφ : (φ.f 1).hom (pathChain ℂ Circle.expLoop.toContinuousMap) =
        (Q.twistedChainComplexπ L₂' |>.f 1).hom (((twistedChainComplexMap f L₂).f 1).hom
          (((twistedChainComplexCoefficientMap triv.hom).f 1).hom
            (((twistedChainComplexConstantIso (TopCat.of Circle) (ModuleCat.of ℂ ℂ)).inv.f 1).hom
              (pathChain ℂ Circle.expLoop.toContinuousMap)))) := rfl
    rw [hφ, h1, h2, h3, ← loopChain_eq]
  rw [hcyc, ← relLoopClass_smul, smul_eq_mul, mul_one, ← relLoopClass_eq]

private def presESub {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ) :
    (skeletonPair (presUniv R) 2).subspaceSystem
        (skeletonLocalSystem (presUniv R) (presUnivLocalSystem R ρ) 3) ≅
      skelTwoLocalSystem R ρ :=
  ((pullbackCompIso (skeletonPair (presUniv R) 2).map.hom
      (skeletonInclusion (presUniv R) 3).hom).app (presUnivLocalSystem R ρ)).symm ≪≫
    eqToIso (congrArg (fun g : skeletonObj (presUniv R) 2 ⟶ TopCat.of (presUniv R) ↦
      (pullback g.hom).obj (presUnivLocalSystem R ρ)) (by ext; rfl)) ≪≫
    (eqToIso (skelTwoLocalSystem_eq R ρ)).symm

private def presIsoK {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ)
    (j : cell (presUniv R) 2) :
    (diskBoundaryPair.{0} 2).twistedHomology ((pullback (TopPair.Hom.fst
        (characteristicCellPairMap (presUniv R) j)).hom).obj
        (skeletonLocalSystem (presUniv R) (presUnivLocalSystem R ρ) 3 :
          LocalCoefficientSystem.{0, 0, 0} ℂ (skeletonPair (presUniv R) 2).fst)) 2 ≅
      ModuleCat.of ℂ ℂ :=
  let L₃' : LocalCoefficientSystem.{0, 0, 0} ℂ (skeletonPair (presUniv R) 2).fst :=
    skeletonLocalSystem (presUniv R) (presUnivLocalSystem R ρ) 3
  let K := (pullback (TopPair.Hom.fst (characteristicCellPairMap (presUniv R) j)).hom).obj L₃'
  twistedPairHomologyCoeffIso (diskBoundaryPair.{0} 2)
      (simplyConnectedTrivializationIso K (diskCenter.{0} 2)) 2 ≪≫
    (diskBoundaryPair.{0} 2).twistedHomologyConstantIso (ModuleCat.of ℂ ℂ) 2 ≪≫
    singularHomologyDiskBoundaryPairIso (ModuleCat.of ℂ ℂ) 2

private lemma diskBoundaryPair_const_δ (M : ModuleCat.{0} ℂ) :
    ((diskBoundaryPair.{0} 2).twistedHomologyConstantIso M 2).inv ≫
        (diskBoundaryPair.{0} 2).twistedHomologyδ
          ((constantFunctor (diskBoundaryPair.{0} 2).fst).obj M) 2 1 rfl =
      (diskBoundaryPair.{0} 2).singularHomologyδ M 2 1 ≫
      (twistedHomologyConstantIso (diskBoundaryPair.{0} 2).snd M 1).inv ≫
      twistedHomologyCoefficientMap
        (pullbackConstantIso (diskBoundaryPair.{0} 2).map.hom M).inv 1 := by
  let DP := diskBoundaryPair.{0} 2
  have h0 := TopPair.twistedHomologyδ_comp_twistedHomologyConstantIso_hom DP M 2 1 rfl
  calc (DP.twistedHomologyConstantIso M 2).inv ≫
        DP.twistedHomologyδ ((constantFunctor DP.fst).obj M) 2 1 rfl
      = (DP.twistedHomologyConstantIso M 2).inv ≫
          (DP.twistedHomologyδ ((constantFunctor DP.fst).obj M) 2 1 rfl ≫
            twistedHomologyCoefficientMap (pullbackConstantIso DP.map.hom M).hom 1 ≫
            (twistedHomologyConstantIso DP.snd M 1).hom) ≫
          ((twistedHomologyConstantIso DP.snd M 1).inv ≫
            twistedHomologyCoefficientMap (pullbackConstantIso DP.map.hom M).inv 1) := by
        rw [Category.assoc (DP.twistedHomologyδ _ 2 1 rfl),
          Category.assoc (twistedHomologyCoefficientMap _ 1), Iso.hom_inv_id_assoc,
          ← twistedHomologyCoefficientMap_comp, Iso.hom_inv_id, twistedHomologyCoefficientMap_id,
          Category.comp_id]
    _ = (DP.twistedHomologyConstantIso M 2).inv ≫
          ((DP.twistedHomologyConstantIso M 2).hom ≫ DP.singularHomologyδ M 2 1) ≫
          ((twistedHomologyConstantIso DP.snd M 1).inv ≫
            twistedHomologyCoefficientMap (pullbackConstantIso DP.map.hom M).inv 1) := by
        rw [h0]; rfl
    _ = ((DP.twistedHomologyConstantIso M 2).inv ≫ (DP.twistedHomologyConstantIso M 2).hom) ≫
          DP.singularHomologyδ M 2 1 ≫
          (twistedHomologyConstantIso DP.snd M 1).inv ≫
          twistedHomologyCoefficientMap (pullbackConstantIso DP.map.hom M).inv 1 := by
        rw [Category.assoc (DP.twistedHomologyConstantIso M 2).hom, Category.assoc]
    _ = DP.singularHomologyδ M 2 1 ≫
          (twistedHomologyConstantIso DP.snd M 1).inv ≫
          twistedHomologyCoefficientMap (pullbackConstantIso DP.map.hom M).inv 1 := by
        rw [Iso.inv_hom_id, Category.id_comp]

private lemma boundary_cellTwo_step1 {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ)
    (j : cell (presUniv R) 2) :
    let P := skeletonPair (presUniv R) 2
    let L₃' : LocalCoefficientSystem.{0, 0, 0} ℂ P.fst :=
      skeletonLocalSystem (presUniv R) (presUnivLocalSystem R ρ) 3
    let cMap := characteristicCellPairMap (presUniv R) j
    let M := ModuleCat.of ℂ ℂ
    let K := (pullback (TopPair.Hom.fst cMap).hom).obj L₃'
    let ηDisk := simplyConnectedTrivializationIso K (diskCenter.{0} 2)
    (presIsoK R ρ j).inv ≫ TopPair.twistedHomologyMap cMap L₃' 2 ≫ P.twistedHomologyδ L₃' 2 1 rfl =
      (reducedSingularHomologyTopCatSphereIso M 1).inv ≫
      (reducedSingularHomologyι M 1).app (TopCat.diskBoundary.{0} 2) ≫
      (twistedHomologyConstantIso (TopCat.diskBoundary.{0} 2) M 1).inv ≫
      twistedHomologyCoefficientMap
        (pullbackConstantIso (TopCat.diskBoundaryInclusion 2).hom M).inv 1 ≫
      twistedHomologyCoefficientMap
        ((pullback (TopCat.diskBoundaryInclusion 2).hom).map ηDisk.inv) 1 ≫
      twistedHomologyCoefficientMap (TopPair.subspaceSystemPullbackIso cMap L₃').hom 1 ≫
      twistedHomologyMap (TopPair.Hom.snd cMap) (P.subspaceSystem L₃') 1 := by
  intro P L₃' cMap M K ηDisk
  let DP := diskBoundaryPair.{0} 2
  have hnat_c : TopPair.twistedHomologyMap cMap L₃' 2 ≫ P.twistedHomologyδ L₃' 2 1 rfl =
      DP.twistedHomologyδ K 2 1 rfl ≫
        twistedHomologyCoefficientMap (TopPair.subspaceSystemPullbackIso cMap L₃').hom 1 ≫
        twistedHomologyMap (TopPair.Hom.snd cMap) (P.subspaceSystem L₃') 1 :=
    (TopPair.twistedHomologyδ_naturality cMap L₃' 2 1 rfl).symm
  have hnat_η : DP.twistedHomologyCoefficientMap ηDisk.inv 2 ≫ DP.twistedHomologyδ K 2 1 rfl =
      DP.twistedHomologyδ ((constantFunctor DP.fst).obj (K.obj ⟨diskCenter.{0} 2⟩)) 2 1 rfl ≫
        twistedHomologyCoefficientMap ((pullback DP.map.hom).map ηDisk.inv) 1 :=
    (TopPair.twistedHomologyδ_naturality_coefficient DP ηDisk.inv 2 1 rfl).symm
  have hconst_δ := diskBoundaryPair_const_δ M
  have hstep0 : (singularHomologyDiskBoundaryPairIso M 2).inv ≫ DP.singularHomologyδ M 2 1 =
      (reducedSingularHomologyTopCatSphereIso M 1).inv ≫
      (reducedSingularHomologyι M 1).app (TopCat.diskBoundary.{0} 2) :=
    singularHomologyDiskBoundaryPairIso_inv_comp_singularHomologyδ M 1
  have hpres : (presIsoK R ρ j).inv = (singularHomologyDiskBoundaryPairIso M 2).inv ≫
      (DP.twistedHomologyConstantIso M 2).inv ≫ DP.twistedHomologyCoefficientMap ηDisk.inv 2 := rfl
  have h1 : (presIsoK R ρ j).inv ≫ TopPair.twistedHomologyMap cMap L₃' 2 ≫
      P.twistedHomologyδ L₃' 2 1 rfl =
      (singularHomologyDiskBoundaryPairIso M 2).inv ≫ DP.singularHomologyδ M 2 1 ≫
      (twistedHomologyConstantIso DP.snd M 1).inv ≫
      twistedHomologyCoefficientMap (pullbackConstantIso DP.map.hom M).inv 1 ≫
      twistedHomologyCoefficientMap ((pullback DP.map.hom).map ηDisk.inv) 1 ≫
      twistedHomologyCoefficientMap (TopPair.subspaceSystemPullbackIso cMap L₃').hom 1 ≫
      twistedHomologyMap (TopPair.Hom.snd cMap) (P.subspaceSystem L₃') 1 := by
    erw [hpres, Category.assoc (singularHomologyDiskBoundaryPairIso M 2).inv,
      Category.assoc (DP.twistedHomologyConstantIso M 2).inv, hnat_c,
      ← Category.assoc (DP.twistedHomologyCoefficientMap ηDisk.inv 2), hnat_η,
      Category.assoc (DP.twistedHomologyδ _ 2 1 rfl),
      ← Category.assoc (DP.twistedHomologyConstantIso M 2).inv, hconst_δ,
      Category.assoc (DP.singularHomologyδ M 2 1),
      Category.assoc (twistedHomologyConstantIso DP.snd M 1).inv]
  erw [h1, ← Category.assoc (singularHomologyDiskBoundaryPairIso M 2).inv, hstep0, Category.assoc]

private lemma boundary_cellTwo_tail {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ)
    (r : R)
    (triv : (constantFunctor (R := ℂ) (TopCat.of Circle)).obj (ModuleCat.of ℂ ℂ) ≅
      (pullback (TopCat.ofHom (skelLoop R r.1).toCircle).hom).obj (skelTwoLocalSystem R ρ)) :
    let P := skeletonPair (presUniv R) 2
    let L₃' : LocalCoefficientSystem.{0, 0, 0} ℂ P.fst :=
      skeletonLocalSystem (presUniv R) (presUnivLocalSystem R ρ) 3
    let L₂ := skelTwoLocalSystem R ρ
    let M := ModuleCat.of ℂ ℂ
    let cMap := characteristicCellPairMap (presUniv R) ((PresentationComplex.cellTwoEquiv R).symm r)
    let K := (pullback (TopPair.Hom.fst cMap).hom).obj L₃'
    let ηDisk := simplyConnectedTrivializationIso K (diskCenter.{0} 2)
    let f : TopCat.of Circle ⟶ skeletonObj (presUniv R) 2 := TopCat.ofHom (skelLoop R r.1).toCircle
    let Lc := (pullback f.hom).obj L₂
    let hsnd : TopPair.Hom.snd cMap = universalBoundaryToCircle ≫ f :=
      (characteristicCellPairMap_snd (presUniv R) _).trans (cellAttachingMap_two R r)
    let eFac : (pullback (TopPair.Hom.snd cMap).hom).obj L₂ ≅
        (pullback universalBoundaryToCircle.hom).obj Lc :=
      eqToIso (congrArg (fun p : TopCat.diskBoundary.{0} 2 ⟶ skeletonObj (presUniv R) 2 ↦
          (pullback p.hom).obj L₂) hsnd) ≪≫
        ((pullbackCompIso universalBoundaryToCircle.hom f.hom).app L₂)
    let τ : (constantFunctor (R := ℂ) (TopCat.diskBoundary.{0} 2)).obj M ≅
        (pullback universalBoundaryToCircle.hom).obj Lc :=
      (pullbackConstantIso (TopCat.diskBoundaryInclusion 2).hom M).symm ≪≫
        (pullback (TopCat.diskBoundaryInclusion 2).hom).mapIso ηDisk.symm ≪≫
        TopPair.subspaceSystemPullbackIso cMap L₃' ≪≫
        (pullback (TopPair.Hom.snd cMap).hom).mapIso (presESub R ρ) ≪≫ eFac
    let τTriv : (constantFunctor (R := ℂ) (TopCat.diskBoundary.{0} 2)).obj M ≅
        (pullback universalBoundaryToCircle.hom).obj Lc :=
      (pullbackConstantIso universalBoundaryToCircle.hom M).symm ≪≫
        (pullback universalBoundaryToCircle.hom).mapIso triv
    let Φ := τ ≪≫ τTriv.symm
    twistedHomologyCoefficientMap
        (pullbackConstantIso (TopCat.diskBoundaryInclusion 2).hom M).inv 1 ≫
      twistedHomologyCoefficientMap
        ((pullback (TopCat.diskBoundaryInclusion 2).hom).map ηDisk.inv) 1 ≫
      twistedHomologyCoefficientMap (TopPair.subspaceSystemPullbackIso cMap L₃').hom 1 ≫
      twistedHomologyMap (TopPair.Hom.snd cMap) (P.subspaceSystem L₃') 1 ≫
      twistedHomologyCoefficientMap (presESub R ρ).hom 1 =
      twistedHomologyCoefficientMap Φ.hom 1 ≫
      twistedHomologyCoefficientMap (pullbackConstantIso universalBoundaryToCircle.hom M).inv 1 ≫
      twistedHomologyMap universalBoundaryToCircle
        ((constantFunctor (R := ℂ) (TopCat.of Circle)).obj M) 1 ≫
      twistedHomologyCoefficientMap triv.hom 1 ≫ twistedHomologyMap f L₂ 1 := by
  intro P L₃' L₂ M cMap K ηDisk f Lc hsnd eFac τ τTriv Φ
  have hnat_sub : twistedHomologyMap (TopPair.Hom.snd cMap) (P.subspaceSystem L₃') 1 ≫
      twistedHomologyCoefficientMap (presESub R ρ).hom 1 =
      twistedHomologyCoefficientMap
        ((pullback (TopPair.Hom.snd cMap).hom).map (presESub R ρ).hom) 1 ≫
      twistedHomologyMap (TopPair.Hom.snd cMap) L₂ 1 := by
    erw [twistedHomologyMap_naturality]
  have hfac : twistedHomologyMap (TopPair.Hom.snd cMap) L₂ 1 =
      twistedHomologyCoefficientMap eFac.hom 1 ≫
      twistedHomologyMap universalBoundaryToCircle Lc 1 ≫ twistedHomologyMap f L₂ 1 := by
    rw [twistedHomologyMap_congr hsnd L₂ 1]
    erw [twistedHomologyMap_comp, ← Category.assoc, ← twistedHomologyCoefficientMap_comp]; rfl
  have hτ_hom : (pullbackConstantIso (TopCat.diskBoundaryInclusion 2).hom M).inv ≫
      (pullback (TopCat.diskBoundaryInclusion 2).hom).map ηDisk.inv ≫
      (TopPair.subspaceSystemPullbackIso cMap L₃').hom ≫
      (pullback (TopPair.Hom.snd cMap).hom).map (presESub R ρ).hom ≫ eFac.hom = τ.hom := rfl
  have hcoef : twistedHomologyCoefficientMap
        (pullbackConstantIso (TopCat.diskBoundaryInclusion 2).hom M).inv 1 ≫
      twistedHomologyCoefficientMap
        ((pullback (TopCat.diskBoundaryInclusion 2).hom).map ηDisk.inv) 1 ≫
      twistedHomologyCoefficientMap (TopPair.subspaceSystemPullbackIso cMap L₃').hom 1 ≫
      twistedHomologyCoefficientMap
        ((pullback (TopPair.Hom.snd cMap).hom).map (presESub R ρ).hom) 1 ≫
      twistedHomologyCoefficientMap eFac.hom 1 =
      twistedHomologyCoefficientMap τ.hom 1 := by
    erw [← twistedHomologyCoefficientMap_comp, ← twistedHomologyCoefficientMap_comp,
      ← twistedHomologyCoefficientMap_comp, ← twistedHomologyCoefficientMap_comp, hτ_hom]
  have hτ_split : twistedHomologyCoefficientMap τ.hom 1 =
      twistedHomologyCoefficientMap Φ.hom 1 ≫
      twistedHomologyCoefficientMap (pullbackConstantIso universalBoundaryToCircle.hom M).inv 1 ≫
      twistedHomologyCoefficientMap ((pullback universalBoundaryToCircle.hom).map triv.hom) 1 := by
    have heq : τ.hom = Φ.hom ≫ (pullbackConstantIso universalBoundaryToCircle.hom M).inv ≫
        (pullback universalBoundaryToCircle.hom).map triv.hom := by
      dsimp only [Φ, τTriv]; simp [Category.assoc]
    erw [heq, twistedHomologyCoefficientMap_comp Φ.hom _ 1]
    congr 1; exact twistedHomologyCoefficientMap_comp _ _ 1
  have hnat_triv : twistedHomologyCoefficientMap
        ((pullback universalBoundaryToCircle.hom).map triv.hom) 1 ≫
      twistedHomologyMap universalBoundaryToCircle Lc 1 =
      twistedHomologyMap universalBoundaryToCircle
        ((constantFunctor (R := ℂ) (TopCat.of Circle)).obj M) 1 ≫
      twistedHomologyCoefficientMap triv.hom 1 :=
    (twistedHomologyMap_naturality universalBoundaryToCircle triv.hom 1).symm
  rw [hnat_sub, hfac]
  calc twistedHomologyCoefficientMap
          (pullbackConstantIso (TopCat.diskBoundaryInclusion 2).hom M).inv 1 ≫
        twistedHomologyCoefficientMap
          ((pullback (TopCat.diskBoundaryInclusion 2).hom).map ηDisk.inv) 1 ≫
        twistedHomologyCoefficientMap (TopPair.subspaceSystemPullbackIso cMap L₃').hom 1 ≫
        twistedHomologyCoefficientMap
          ((pullback (TopPair.Hom.snd cMap).hom).map (presESub R ρ).hom) 1 ≫
        twistedHomologyCoefficientMap eFac.hom 1 ≫
        twistedHomologyMap universalBoundaryToCircle Lc 1 ≫ twistedHomologyMap f L₂ 1
      = (twistedHomologyCoefficientMap
            (pullbackConstantIso (TopCat.diskBoundaryInclusion 2).hom M).inv 1 ≫
          twistedHomologyCoefficientMap
            ((pullback (TopCat.diskBoundaryInclusion 2).hom).map ηDisk.inv) 1 ≫
          twistedHomologyCoefficientMap (TopPair.subspaceSystemPullbackIso cMap L₃').hom 1 ≫
          twistedHomologyCoefficientMap
            ((pullback (TopPair.Hom.snd cMap).hom).map (presESub R ρ).hom) 1 ≫
          twistedHomologyCoefficientMap eFac.hom 1) ≫
          twistedHomologyMap universalBoundaryToCircle Lc 1 ≫ twistedHomologyMap f L₂ 1 := by
        erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]
    _ = twistedHomologyCoefficientMap Φ.hom 1 ≫
          twistedHomologyCoefficientMap
            (pullbackConstantIso universalBoundaryToCircle.hom M).inv 1 ≫
          (twistedHomologyCoefficientMap
              ((pullback universalBoundaryToCircle.hom).map triv.hom) 1 ≫
            twistedHomologyMap universalBoundaryToCircle Lc 1) ≫
          twistedHomologyMap f L₂ 1 := by
        erw [hcoef, hτ_split, Category.assoc, Category.assoc,
          ← Category.assoc (twistedHomologyCoefficientMap
            ((pullback universalBoundaryToCircle.hom).map triv.hom) 1)]
    _ = twistedHomologyCoefficientMap Φ.hom 1 ≫
          twistedHomologyCoefficientMap
            (pullbackConstantIso universalBoundaryToCircle.hom M).inv 1 ≫
          twistedHomologyMap universalBoundaryToCircle
            ((constantFunctor (R := ℂ) (TopCat.of Circle)).obj M) 1 ≫
          twistedHomologyCoefficientMap triv.hom 1 ≫ twistedHomologyMap f L₂ 1 := by
        erw [hnat_triv]; rfl

private lemma boundary_cellTwo_eq {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ)
    (r : R) :
    let P := skeletonPair (presUniv R) 2
    let Q := skeletonPair (presUniv R) 1
    let L₃' : LocalCoefficientSystem.{0, 0, 0} ℂ P.fst :=
      skeletonLocalSystem (presUniv R) (presUnivLocalSystem R ρ) 3
    let j := (PresentationComplex.cellTwoEquiv R).symm r
    let cMap := characteristicCellPairMap (presUniv R) j
    ∃ κ : ℂ, κ ≠ 0 ∧
      ((Q.twistedHomologyπ (skelTwoLocalSystem R ρ) 1).hom
        ((twistedHomologyCoefficientMap (presESub R ρ).hom 1).hom
          ((P.twistedHomologyδ L₃' 2 1 rfl).hom
            ((TopPair.twistedHomologyMap cMap L₃' 2).hom ((presIsoK R ρ j).inv.hom (1 : ℂ)))))) =
        (κ * univCircleCoeff) • relLoopClass R ρ (skelLoop R r.1) 1 := by
  intro P Q L₃' j cMap; let L₂ := skelTwoLocalSystem R ρ; let M := ModuleCat.of ℂ ℂ
  let K := (pullback (TopPair.Hom.fst cMap).hom).obj L₃'
  let ηDisk := simplyConnectedTrivializationIso K (diskCenter.{0} 2)
  let f : TopCat.of Circle ⟶ skeletonObj (presUniv R) 2 := TopCat.ofHom (skelLoop R r.1).toCircle
  let Lc := (pullback f.hom).obj L₂
  obtain ⟨triv⟩ := exists_circleRelatorTrivialization R ρ r
  have hsnd : TopPair.Hom.snd cMap = universalBoundaryToCircle ≫ f :=
    (characteristicCellPairMap_snd (presUniv R) _).trans (cellAttachingMap_two R r)
  let eFac : (pullback (TopPair.Hom.snd cMap).hom).obj L₂ ≅
      (pullback universalBoundaryToCircle.hom).obj Lc :=
    eqToIso (congrArg (fun p : TopCat.diskBoundary.{0} 2 ⟶ skeletonObj (presUniv R) 2 ↦
        (pullback p.hom).obj L₂) hsnd) ≪≫
      ((pullbackCompIso universalBoundaryToCircle.hom f.hom).app L₂)
  let τ : (constantFunctor (R := ℂ) (TopCat.diskBoundary.{0} 2)).obj M ≅
      (pullback universalBoundaryToCircle.hom).obj Lc :=
    (pullbackConstantIso (TopCat.diskBoundaryInclusion 2).hom M).symm ≪≫
      (pullback (TopCat.diskBoundaryInclusion 2).hom).mapIso ηDisk.symm ≪≫
      TopPair.subspaceSystemPullbackIso cMap L₃' ≪≫
      (pullback (TopPair.Hom.snd cMap).hom).mapIso (presESub R ρ) ≪≫ eFac
  let τTriv : (constantFunctor (R := ℂ) (TopCat.diskBoundary.{0} 2)).obj M ≅
      (pullback universalBoundaryToCircle.hom).obj Lc :=
    (pullbackConstantIso universalBoundaryToCircle.hom M).symm ≪≫
      (pullback universalBoundaryToCircle.hom).mapIso triv
  let Φ := τ ≪≫ τTriv.symm
  have _ : PathConnectedSpace (TopCat.diskBoundary.{0} 2) :=
    TauCeti.TopCat.pathConnectedSpace_diskBoundary (by decide : 2 ≤ 2)
  let z₀ : TopCat.diskBoundary.{0} 2 := Classical.arbitrary _
  let oneZ : ((constantFunctor (R := ℂ) (TopCat.diskBoundary.{0} 2)).obj M).obj
      (FundamentalGroupoid.mk z₀) := (1 : ℂ)
  let κ₀ : ℂ := (Φ.hom.app (FundamentalGroupoid.mk z₀)).hom oneZ
  have hκ₀_ne : κ₀ ≠ 0 := fun h0 ↦ zero_ne_one (α := ℂ) <| by
    have h1 := congrArg (fun m ↦ m.hom oneZ)
      (NatTrans.congr_app Φ.hom_inv_id (FundamentalGroupoid.mk z₀))
    change (Φ.inv.app (FundamentalGroupoid.mk z₀)).hom κ₀ = (1 : ℂ) at h1
    erw [h0, LinearMap.map_zero] at h1; exact h1
  have hΦ : ∀ y (v : M), (Φ.hom.app y).hom v = κ₀ • v := fun y v ↦ by
    have hnat := congrArg (fun (η : _ ⟶ _) ↦ (η.app y).hom v)
      (constantFunctor_hom_eq_map_app M z₀ Φ.hom)
    rw [LocalCoefficientSystem.constantFunctor_map_app] at hnat
    have hsmul : (Φ.hom.app (FundamentalGroupoid.mk z₀)).hom ((v : ℂ) • oneZ) =
        (v : ℂ) • κ₀ := map_smul _ _ _
    have hv : (v : ℂ) • oneZ = v := by change (v : ℂ) * 1 = v; simp
    rw [hv] at hsmul
    erw [hnat, hsmul]; rw [smul_eq_mul, smul_eq_mul, mul_comm]
  have hstep1 := boundary_cellTwo_step1 R ρ j
  have htail := boundary_cellTwo_tail R ρ r triv
  dsimp only at hstep1 htail
  have hmain : (presIsoK R ρ j).inv ≫ TopPair.twistedHomologyMap cMap L₃' 2 ≫
      P.twistedHomologyδ L₃' 2 1 rfl ≫ twistedHomologyCoefficientMap (presESub R ρ).hom 1 =
      (reducedSingularHomologyTopCatSphereIso M 1).inv ≫
      (reducedSingularHomologyι M 1).app (TopCat.diskBoundary.{0} 2) ≫
      (twistedHomologyConstantIso (TopCat.diskBoundary.{0} 2) M 1).inv ≫
      twistedHomologyCoefficientMap Φ.hom 1 ≫
      twistedHomologyCoefficientMap
        (pullbackConstantIso universalBoundaryToCircle.hom M).inv 1 ≫
      twistedHomologyMap universalBoundaryToCircle
        ((constantFunctor (R := ℂ) (TopCat.of Circle)).obj M) 1 ≫
      twistedHomologyCoefficientMap triv.hom 1 ≫ twistedHomologyMap f L₂ 1 := by
    calc (presIsoK R ρ j).inv ≫ TopPair.twistedHomologyMap cMap L₃' 2 ≫
          P.twistedHomologyδ L₃' 2 1 rfl ≫ twistedHomologyCoefficientMap (presESub R ρ).hom 1
        = ((presIsoK R ρ j).inv ≫ TopPair.twistedHomologyMap cMap L₃' 2 ≫
            P.twistedHomologyδ L₃' 2 1 rfl) ≫
            twistedHomologyCoefficientMap (presESub R ρ).hom 1 := by
          erw [← Category.assoc (TopPair.twistedHomologyMap cMap L₃' 2),
            ← Category.assoc (presIsoK R ρ j).inv]
      _ = (reducedSingularHomologyTopCatSphereIso M 1).inv ≫
            (reducedSingularHomologyι M 1).app (TopCat.diskBoundary.{0} 2) ≫
            (twistedHomologyConstantIso (TopCat.diskBoundary.{0} 2) M 1).inv ≫
            (twistedHomologyCoefficientMap
              (pullbackConstantIso (TopCat.diskBoundaryInclusion 2).hom M).inv 1 ≫
            twistedHomologyCoefficientMap
              ((pullback (TopCat.diskBoundaryInclusion 2).hom).map ηDisk.inv) 1 ≫
            twistedHomologyCoefficientMap (TopPair.subspaceSystemPullbackIso cMap L₃').hom 1 ≫
            twistedHomologyMap (TopPair.Hom.snd cMap) (P.subspaceSystem L₃') 1 ≫
            twistedHomologyCoefficientMap (presESub R ρ).hom 1) := by
          erw [hstep1, Category.assoc (reducedSingularHomologyTopCatSphereIso M 1).inv,
            Category.assoc ((reducedSingularHomologyι M 1).app (TopCat.diskBoundary.{0} 2)),
            Category.assoc (twistedHomologyConstantIso (TopCat.diskBoundary.{0} 2) M 1).inv,
            Category.assoc, Category.assoc, Category.assoc]
      _ = _ := by rw [htail]; rfl
  have hspace : twistedHomologyCoefficientMap
        (pullbackConstantIso universalBoundaryToCircle.hom M).inv 1 ≫
      twistedHomologyMap universalBoundaryToCircle
        ((constantFunctor (R := ℂ) (TopCat.of Circle)).obj M) 1 =
      (twistedHomologyConstantIso (TopCat.diskBoundary.{0} 2) M 1).hom ≫
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℂ) 1).obj M).map
        universalBoundaryToCircle ≫
      (twistedHomologyConstantIso (TopCat.of Circle) M 1).inv := by
    have hs' := congrArg (fun g ↦ twistedHomologyCoefficientMap
        (pullbackConstantIso universalBoundaryToCircle.hom M).inv 1 ≫
      g ≫ (twistedHomologyConstantIso (TopCat.of Circle) M 1).inv)
      (twistedHomologyConstantIso_hom_space_naturality universalBoundaryToCircle M 1)
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hs'
    rw [← Category.assoc _ (twistedHomologyCoefficientMap _ 1),
      ← twistedHomologyCoefficientMap_comp, Iso.inv_hom_id, twistedHomologyCoefficientMap_id,
      Category.id_comp] at hs'
    exact hs'
  let hfib := pullback_skelTwo_obj_eq R ρ f (FundamentalGroupoid.mk (1 : Circle))
  let ν : ℂ :=
    (eqToIso hfib).hom.hom ((triv.hom.app (FundamentalGroupoid.mk (1 : Circle))).hom (1 : ℂ))
  have hν_ne : ν ≠ 0 := fun h0 ↦ zero_ne_one (α := ℂ) <| by
    have h1 := congrArg (fun m ↦ m.hom (1 : ℂ))
      (NatTrans.congr_app triv.hom_inv_id (FundamentalGroupoid.mk (1 : Circle)))
    change (triv.inv.app (FundamentalGroupoid.mk (1 : Circle))).hom
      ((triv.hom.app (FundamentalGroupoid.mk (1 : Circle))).hom (1 : ℂ)) = (1 : ℂ) at h1
    have h2 := congrArg (fun m ↦ m.hom
      ((triv.hom.app (FundamentalGroupoid.mk (1 : Circle))).hom (1 : ℂ))) (eqToIso hfib).hom_inv_id
    change (eqToIso hfib).inv.hom ν =
      (triv.hom.app (FundamentalGroupoid.mk (1 : Circle))).hom (1 : ℂ) at h2
    erw [h0, LinearMap.map_zero] at h2; rw [← h2] at h1; erw [LinearMap.map_zero] at h1; exact h1
  refine ⟨κ₀ * ν, mul_ne_zero hκ₀_ne hν_ne, ?_⟩
  have hmove : (twistedHomologyMap universalBoundaryToCircle
        ((constantFunctor (R := ℂ) (TopCat.of Circle)).obj M) 1).hom
      ((twistedHomologyCoefficientMap
          (pullbackConstantIso universalBoundaryToCircle.hom M).inv 1).hom
        ((twistedHomologyConstantIso (TopCat.diskBoundary.{0} 2) M 1).inv.hom
          sphBoundaryClass)) =
      (twistedHomologyConstantIso (TopCat.of Circle) M 1).inv.hom
        ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℂ) 1).obj M).map
          universalBoundaryToCircle).hom sphBoundaryClass) := by
    have hsp := congrArg (fun g ↦ g.hom ((twistedHomologyConstantIso
      (TopCat.diskBoundary.{0} 2) M 1).inv.hom sphBoundaryClass)) hspace
    have hcancel_bd : (twistedHomologyConstantIso (TopCat.diskBoundary.{0} 2) M 1).hom.hom
        ((twistedHomologyConstantIso (TopCat.diskBoundary.{0} 2) M 1).inv.hom
          sphBoundaryClass) = sphBoundaryClass :=
      congrArg (fun m ↦ m.hom sphBoundaryClass)
        (twistedHomologyConstantIso (TopCat.diskBoundary.{0} 2) M 1).inv_hom_id
    simpa [ModuleCat.hom_comp, LinearMap.comp_apply, hcancel_bd] using hsp
  have hres : ((presIsoK R ρ j).inv ≫ TopPair.twistedHomologyMap cMap L₃' 2 ≫
      P.twistedHomologyδ L₃' 2 1 rfl ≫ twistedHomologyCoefficientMap (presESub R ρ).hom 1).hom
        (1 : ℂ) =
      (κ₀ * univCircleCoeff) • ((twistedHomologyMap f L₂ 1).hom
        ((twistedHomologyCoefficientMap triv.hom 1).hom
          ((twistedHomologyConstantIso (TopCat.of Circle) M 1).inv.hom circleExpClass))) := by
    have heval := congrArg (fun g ↦ g.hom (1 : ℂ)) hmain
    have hrhs : ((reducedSingularHomologyTopCatSphereIso M 1).inv ≫
        (reducedSingularHomologyι M 1).app (TopCat.diskBoundary.{0} 2) ≫
        (twistedHomologyConstantIso (TopCat.diskBoundary.{0} 2) M 1).inv ≫
        twistedHomologyCoefficientMap Φ.hom 1 ≫
        twistedHomologyCoefficientMap (pullbackConstantIso universalBoundaryToCircle.hom M).inv 1 ≫
        twistedHomologyMap universalBoundaryToCircle
          ((constantFunctor (R := ℂ) (TopCat.of Circle)).obj M) 1 ≫
        twistedHomologyCoefficientMap triv.hom 1 ≫ twistedHomologyMap f L₂ 1).hom (1 : ℂ) =
        (twistedHomologyMap f L₂ 1).hom ((twistedHomologyCoefficientMap triv.hom 1).hom
          ((twistedHomologyMap universalBoundaryToCircle
              ((constantFunctor (R := ℂ) (TopCat.of Circle)).obj M) 1).hom
            ((twistedHomologyCoefficientMap
                (pullbackConstantIso universalBoundaryToCircle.hom M).inv 1).hom
              ((twistedHomologyCoefficientMap Φ.hom 1).hom
                ((twistedHomologyConstantIso (TopCat.diskBoundary.{0} 2) M 1).inv.hom
                  sphBoundaryClass))))) := by
      simp only [ModuleCat.comp_apply]; rfl
    rw [heval.trans hrhs, twistedHomologyCoefficientMap_smul_eq _ κ₀ Φ.hom hΦ, map_smul, map_smul,
      map_smul, map_smul, hmove, univCircleCoeff_spec]
    erw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, smul_smul]
  have hπ := congrArg (Q.twistedHomologyπ (skelTwoLocalSystem R ρ) 1).hom hres
  erw [LinearMap.map_smul, circleExpClass_pushforward R ρ r triv, smul_smul] at hπ
  have hlhs : (Q.twistedHomologyπ (skelTwoLocalSystem R ρ) 1).hom
      (((presIsoK R ρ j).inv ≫ TopPair.twistedHomologyMap cMap L₃' 2 ≫
        P.twistedHomologyδ L₃' 2 1 rfl ≫
        twistedHomologyCoefficientMap (presESub R ρ).hom 1).hom (1 : ℂ)) =
      (Q.twistedHomologyπ (skelTwoLocalSystem R ρ) 1).hom
        ((twistedHomologyCoefficientMap (presESub R ρ).hom 1).hom
          ((P.twistedHomologyδ L₃' 2 1 rfl).hom ((TopPair.twistedHomologyMap cMap L₃' 2).hom
            ((presIsoK R ρ j).inv.hom (1 : ℂ))))) := rfl
  rw [← hlhs, hπ]; congr 1; ring

private lemma isZero_skeletonOne_twistedHomology {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ) :
    IsZero (((skeletonPair (presUniv R) 1).subspaceSystem (skelTwoLocalSystem R ρ)).twistedHomology
      1) := by
  let Q := skeletonPair (presUniv R) 1; let L_sub := Q.subspaceSystem (skelTwoLocalSystem R ρ)
  have _ : Subsingleton Q.snd := ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext <| by
    have hx' : x ∈ (skeletonLT (presUniv R) ((1 : ℕ) : ℕ∞) : Set (PresentationComplex R)) := hx
    have hy' : y ∈ (skeletonLT (presUniv R) ((1 : ℕ) : ℕ∞) : Set (PresentationComplex R)) := hy
    dsimp only [presUniv] at hx' hy'
    rw [Nat.cast_one, PresentationComplex.skeletonLT_one] at hx' hy'; exact hx'.trans hy'.symm⟩
  have _ : Nonempty Q.snd := ⟨⟨PresentationComplex.basepoint R, by
    dsimp only [presUniv]; rw [Nat.cast_one, PresentationComplex.skeletonLT_one]; rfl⟩⟩
  have _ : Unique Q.snd := uniqueOfSubsingleton (Classical.arbitrary Q.snd)
  have _ : ContractibleSpace Q.snd := inferInstance
  let x₀ : Q.snd := default
  let eH : L_sub.twistedHomology 1 ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℂ) 1).obj
        (L_sub.obj (FundamentalGroupoid.mk x₀))).obj Q.snd :=
    twistedHomologyCoeffIso (simplyConnectedTrivializationIso L_sub x₀) 1 ≪≫
      twistedHomologyConstantIso Q.snd _ 1
  exact (isZero_singularHomologyFunctor_of_contractibleSpace
    (L_sub.obj (FundamentalGroupoid.mk x₀)) Q.snd (by decide : 1 ≠ 0)).of_iso eH

private lemma sigmaι_fSig_eq {S : Type} (R : Set (FreeGroup S)) (j : cell (presUniv R) 2) :
    TopPair.sigmaι (fun _ : cell (presUniv R) 2 ↦ diskBoundaryPair.{0} 2) j ≫
        ((sigmaDiskBoundaryPairIso (cell (presUniv R) 2) 2).hom ≫
          characteristicPairMap (presUniv R) 2) =
      characteristicCellPairMap (presUniv R) j := by
  refine TopPair.hom_ext_of_fst _ (ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_)
  erw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, characteristicPairMap_fst_apply,
    sigmaDiskBoundaryPairIso_hom_fst_apply_fst, coe_sigmaDiskBoundaryPairIso_hom_fst_apply_snd,
    coe_characteristicCellPairMap_fst_apply]; rfl

private lemma sum_sigmaι_smul_ne_zero {α β : Type} [Fintype β] (F : α → TopPair.{0})
    (L : LocalCoefficientSystem.{0, 0, 0} ℂ (TopPair.sigma F).fst) (k : ℕ)
    (ι : β → α) (hι : Function.Injective ι)
    (g : ∀ b : β, (F (ι b)).twistedHomology
      ((pullback (TopPair.Hom.fst (TopPair.sigmaι F (ι b))).hom).obj L) k ≅ ModuleCat.of ℂ ℂ)
    (u : β → ℂ) (b₀ : β) (hu₀ : u b₀ ≠ 0) :
    (∑ b : β, (TopPair.twistedHomologyMap (TopPair.sigmaι F (ι b)) L k).hom
      (u b • (g b).inv.hom (1 : ℂ))) ≠ 0 := by
  classical
  intro hz
  let hc := TopPair.isColimitCofanTwistedHomology F L k
  let coc : Cofan (fun j : α ↦ (F j).twistedHomology
      ((pullback (TopPair.Hom.fst (TopPair.sigmaι F j)).hom).obj L) k) :=
    Cofan.mk (ModuleCat.of ℂ ℂ) (fun j ↦
      if h : j = ι b₀ then (eqToIso (by subst h; rfl)).hom ≫ (g b₀).hom else 0)
  let proj := hc.desc coc
  have hproj := congrArg proj.hom hz; rw [map_zero, map_sum] at hproj
  have ht0 : proj.hom ((TopPair.twistedHomologyMap (TopPair.sigmaι F (ι b₀)) L k).hom
      (u b₀ • (g b₀).inv.hom (1 : ℂ))) = u b₀ := by
    rw [← ModuleCat.comp_apply]
    change (TopPair.twistedHomologyMap (TopPair.sigmaι F (ι b₀)) L k ≫ proj).hom _ = _
    erw [hc.fac coc ⟨ι b₀⟩]; dsimp only [coc, Cofan.mk_ι_app]; split_ifs with h0
    · simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp, map_smul]
      rw [← ModuleCat.comp_apply, (g b₀).inv_hom_id]; simp
    · exact absurd rfl h0
  have htne {b : β} (hb : b ≠ b₀) : proj.hom ((TopPair.twistedHomologyMap
      (TopPair.sigmaι F (ι b)) L k).hom (u b • (g b).inv.hom (1 : ℂ))) = 0 := by
    rw [← ModuleCat.comp_apply]
    change (TopPair.twistedHomologyMap (TopPair.sigmaι F (ι b)) L k ≫ proj).hom _ = _
    erw [hc.fac coc ⟨ι b⟩]; dsimp only [coc, Cofan.mk_ι_app]; split_ifs with h0
    · exact absurd (hι h0) hb
    · rfl
  rw [Finset.sum_eq_single b₀ (fun _ _ hb ↦ htne hb)
    (fun h ↦ absurd (Finset.mem_univ b₀) h)] at hproj
  exact hu₀ (ht0.symm.trans hproj)

private def skelThreeTwistedHomologyIso {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ) :
    ((skeletonLocalSystem (presUniv R) (presUnivLocalSystem R ρ) 3 :
        LocalCoefficientSystem.{0, 0, 0} ℂ (skeletonPair (presUniv R) 2).fst).twistedHomology
        2) ≅
      (presLocalSystem R ρ).twistedHomology 2 := by
  have h3 : (skeletonLT (presUniv R) ((3 : ℕ) : ℕ∞) : Set (PresentationComplex R)) = presUniv R :=
    skeletonLT_eq_complex_of_isEmpty_cell (presUniv R) 3
      (fun _ hm ↦ PresentationComplex.isEmpty_cell R hm)
  let e3 : skeletonObj (presUniv R) 3 ≃ₜ PresentationComplex R :=
    { toFun := fun x ↦ x.1, invFun := fun y ↦ ⟨y, h3.symm ▸ mem_univ y⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk fun y ↦ h3.symm ▸ mem_univ y }
  let f3 : skeletonObj (presUniv R) 3 ⟶ TopCat.of (PresentationComplex R) :=
    TopCat.ofHom e3.toHomotopyEquiv.toFun
  let i3 : C(skeletonObj (presUniv R) 3, TopCat.of (presUniv R)) :=
    (skeletonInclusion (presUniv R) 3).hom
  let u3 : C(TopCat.of (presUniv R), TopCat.of (PresentationComplex R)) :=
    (TopCat.isoOfHomeo (Homeomorph.Set.univ (PresentationComplex R))).hom.hom
  have hf3 : f3.hom = u3.comp i3 := ContinuousMap.ext fun _ ↦ rfl
  let L₃' : LocalCoefficientSystem.{0, 0, 0} ℂ (skeletonPair (presUniv R) 2).fst :=
    skeletonLocalSystem (presUniv R) (presUnivLocalSystem R ρ) 3
  have heq : (pullback u3 ⋙ pullback i3).obj (presLocalSystem R ρ) = L₃' :=
    congrArg (pullback i3).obj (presUnivLocalSystem_eq R ρ).symm
  let eL3 : (pullback f3.hom).obj (presLocalSystem R ρ) ≅ L₃' :=
    eqToIso (congrArg (fun m : C(skeletonObj (presUniv R) 3, TopCat.of (PresentationComplex R)) ↦
        (pullback m).obj (presLocalSystem R ρ)) hf3) ≪≫
      (pullbackCompIso i3 u3).app (presLocalSystem R ρ) ≪≫ eqToIso heq
  exact twistedHomologyCoeffIso eL3.symm 2 ≪≫
    @asIso _ _ _ _ (twistedHomologyMap f3 (presLocalSystem R ρ) 2)
      (e3.toHomotopyEquiv.isIso_twistedHomologyMap (presLocalSystem R ρ) 2)

/-- **Nonvanishing of $H_2(\mathrm{PresentationComplex}\ R; \mathbb{C}_\rho)$ from a Fox-matrix
kernel vector**:
Let `S` be a finite generating type, `R : Set (FreeGroup S)` a finite relator set, and
`ρ : FundamentalGroup (PresentationComplex R) (basepoint R) →* ℂˣ`. If there exists a nonzero
vector `c : R → ℂ` in the kernel of the `presentationTwistedChar R ρ`-evaluated Fox matrix, then
the second twisted singular homology of `PresentationComplex R` with coefficients in
`Representation.ofLinearCharacter ρ` is nonzero. -/
theorem not_isZero_twistedHomology_two_presentationComplex_of_exists_foxKernel
    {S : Type} [Finite S] (R : Set (FreeGroup S)) (hR : R.Finite)
    (ρ : FundamentalGroup (TauCeti.PresentationComplex R)
      (TauCeti.PresentationComplex.basepoint R) →* ℂˣ)
    (hker :
      let _ : Fintype R := hR.fintype
      ∃ c : R → ℂ, c ≠ 0 ∧
        ∀ s : S, ∑ r : R, c r *
          (MonoidAlgebra.lift ℤ ℂ (PresentedGroup R)
            ((Units.coeHom ℂ).comp (presentationTwistedChar R ρ)))
            (PresentedGroup.foxDerivVec R r.1 s) = 0) :
    ¬ IsZero ((TauCeti.LocalCoefficientSystem.ofRepresentation
      (X := TopCat.of (TauCeti.PresentationComplex R))
      (TauCeti.PresentationComplex.basepoint R)
      (Representation.ofLinearCharacter ρ)).twistedHomology 2) := by
  let _ : Fintype R := hR.fintype
  obtain ⟨c, hc_ne, hc_ker⟩ := hker
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : R, c r₀ ≠ 0 := by
    by_contra h; push Not at h; exact hc_ne (funext h)
  let C := presUniv R; let P := skeletonPair C 2; let Q := skeletonPair C 1
  let L₃' : LocalCoefficientSystem.{0, 0, 0} ℂ P.fst :=
    skeletonLocalSystem C (presUnivLocalSystem R ρ) 3
  let L₂' : LocalCoefficientSystem.{0, 0, 0} ℂ Q.fst := skelTwoLocalSystem R ρ
  let fSig : TopPair.sigma (fun _ : cell C 2 ↦ diskBoundaryPair.{0} 2) ⟶ P :=
    (sigmaDiskBoundaryPairIso (cell C 2) 2).hom ≫ characteristicPairMap C 2
  have hfSig : IsIso (TopPair.twistedHomologyMap fSig L₃' 2) := by
    dsimp only [fSig]; rw [TopPair.twistedHomologyMap_comp]; infer_instance
  let L_f := (pullback (TopPair.Hom.fst fSig).hom).obj L₃'
  let gen_r (r : R) :=
    let j := (PresentationComplex.cellTwoEquiv R).symm r
    let eJ := (TopPair.fstPullbackCompIso (TopPair.sigmaι _ j) fSig L₃').symm ≪≫
      eqToIso (congrArg (fun m : diskBoundaryPair.{0} 2 ⟶ P ↦
        (pullback (TopPair.Hom.fst m).hom).obj L₃') (sigmaι_fSig_eq R j))
    twistedPairHomologyCoeffIso (diskBoundaryPair.{0} 2) eJ 2 ≪≫ presIsoK R ρ j
  let Ψ : (TopPair.sigma (fun _ : cell C 2 ↦ diskBoundaryPair.{0} 2)).twistedHomology L_f 2 ⟶
      Q.twistedHomology L₂' 1 :=
    TopPair.twistedHomologyMap fSig L₃' 2 ≫ P.twistedHomologyδ L₃' 2 1 rfl ≫
      twistedHomologyCoefficientMap (presESub R ρ).hom 1 ≫ Q.twistedHomologyπ L₂' 1
  let relCls (r : R) : Q.twistedHomology L₂' 1 := relLoopClass R ρ (skelLoop R r.1) 1
  have hκ (r : R) : ∃ κ : ℂ, κ ≠ 0 ∧
      Ψ.hom ((TopPair.twistedHomologyMap (TopPair.sigmaι _
          ((PresentationComplex.cellTwoEquiv R).symm r)) L_f 2).hom
        ((gen_r r).inv.hom (1 : ℂ))) =
        (κ * univCircleCoeff) • relCls r := by
    obtain ⟨κ, hκ_ne, hκ_eq⟩ := boundary_cellTwo_eq R ρ r; refine ⟨κ, hκ_ne, ?_⟩
    let j := (PresentationComplex.cellTwoEquiv R).symm r
    let eEq := eqToIso (congrArg (fun m : diskBoundaryPair.{0} 2 ⟶ P ↦
      (pullback (TopPair.Hom.fst m).hom).obj L₃') (sigmaι_fSig_eq R j))
    have hcomp : (diskBoundaryPair.{0} 2).twistedHomologyCoefficientMap
          (eEq.inv ≫ (TopPair.fstPullbackCompIso (TopPair.sigmaι _ j) fSig L₃').hom) 2 ≫
          TopPair.twistedHomologyMap (TopPair.sigmaι _ j) L_f 2 ≫
          TopPair.twistedHomologyMap fSig L₃' 2 =
        TopPair.twistedHomologyMap (characteristicCellPairMap C j) L₃' 2 := by
      rw [(diskBoundaryPair.{0} 2).twistedHomologyCoefficientMap_comp, Category.assoc,
        ← TopPair.twistedHomologyMap_comp (TopPair.sigmaι _ j) fSig L₃' 2,
        topPair_twistedHomologyMap_congr (sigmaι_fSig_eq R j) L₃' 2, ← Category.assoc,
        ← (diskBoundaryPair.{0} 2).twistedHomologyCoefficientMap_comp, Iso.inv_hom_id,
        (diskBoundaryPair.{0} 2).twistedHomologyCoefficientMap_id, Category.id_comp]
    have heval := congrArg (fun g ↦ (Q.twistedHomologyπ L₂' 1).hom
      ((twistedHomologyCoefficientMap (presESub R ρ).hom 1).hom
        ((P.twistedHomologyδ L₃' 2 1 rfl).hom (g.hom ((presIsoK R ρ j).inv.hom (1 : ℂ)))))) hcomp
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at heval
    have hgen : (gen_r r).inv.hom (1 : ℂ) = ((diskBoundaryPair.{0} 2).twistedHomologyCoefficientMap
        (eEq.inv ≫ (TopPair.fstPullbackCompIso (TopPair.sigmaι _ j) fSig L₃').hom) 2).hom
        ((presIsoK R ρ j).inv.hom (1 : ℂ)) := rfl
    change (Q.twistedHomologyπ L₂' 1).hom ((twistedHomologyCoefficientMap (presESub R ρ).hom 1).hom
      ((P.twistedHomologyδ L₃' 2 1 rfl).hom ((TopPair.twistedHomologyMap fSig L₃' 2).hom
        ((TopPair.twistedHomologyMap (TopPair.sigmaι _ j) L_f 2).hom
          ((gen_r r).inv.hom (1 : ℂ)))))) = _
    rw [hgen, heval]; exact hκ_eq
  choose κ hκ_ne hκ_eq using hκ
  let z_sum : (TopPair.sigma (fun _ : cell C 2 ↦ diskBoundaryPair.{0} 2)).twistedHomology L_f 2 :=
    ∑ r : R, (TopPair.twistedHomologyMap
      (TopPair.sigmaι _ ((PresentationComplex.cellTwoEquiv R).symm r)) L_f 2).hom
      ((c r / κ r) • (gen_r r).inv.hom (1 : ℂ))
  let z : P.twistedHomology L₃' 2 := (TopPair.twistedHomologyMap fSig L₃' 2).hom z_sum
  have hz_ne : z ≠ 0 := fun hz0 ↦
    sum_sigmaι_smul_ne_zero (fun _ : cell C 2 ↦ diskBoundaryPair.{0} 2) L_f 2
      (PresentationComplex.cellTwoEquiv R).symm (PresentationComplex.cellTwoEquiv R).symm.injective
      gen_r (fun r ↦ c r / κ r) r₀ (div_ne_zero hr₀ (hκ_ne r₀))
      ((ModuleCat.mono_iff_injective (TopPair.twistedHomologyMap fSig L₃' 2)).mp inferInstance
        (hz0.trans (map_zero _).symm))
  have hδz : (P.twistedHomologyδ L₃' 2 1 rfl).hom z = 0 := by
    have hmono1 : Mono (Q.twistedHomologyπ L₂' 1) :=
      (Q.twistedHomology_exact_space L₂' 1).mono_g
        ((isZero_skeletonOne_twistedHomology R ρ).eq_of_src _ _)
    have hmono2 : Mono (twistedHomologyCoefficientMap (presESub R ρ).hom 1) :=
      show Mono (twistedHomologyCoeffIso (presESub R ρ) 1).hom from inferInstance
    apply (injective_iff_map_eq_zero _).mp
      ((ModuleCat.mono_iff_injective (twistedHomologyCoefficientMap (presESub R ρ).hom 1)).mp
        hmono2)
    apply (injective_iff_map_eq_zero _).mp
      ((ModuleCat.mono_iff_injective (Q.twistedHomologyπ L₂' 1)).mp hmono1)
    have hΨz : (Q.twistedHomologyπ L₂' 1).hom
        ((twistedHomologyCoefficientMap (presESub R ρ).hom 1).hom
          ((P.twistedHomologyδ L₃' 2 1 rfl).hom z)) = Ψ.hom z_sum := rfl
    rw [hΨz]; dsimp only [z_sum]; rw [map_sum]
    have hterm_δ (r : R) : Ψ.hom ((TopPair.twistedHomologyMap (TopPair.sigmaι _
          ((PresentationComplex.cellTwoEquiv R).symm r)) L_f 2).hom
          ((c r / κ r) • (gen_r r).inv.hom (1 : ℂ))) =
        (univCircleCoeff * c r) • relCls r := by
      erw [map_smul, map_smul, hκ_eq]
      rw [smul_smul, ← mul_assoc, div_mul_cancel₀ _ (hκ_ne r), mul_comm]
    have hsum_rel : ∑ r : R, c r • relCls r = 0 :=
      sum_smul_relLoopClass_relator_eq_zero R ρ c hc_ker
    rw [Finset.sum_congr rfl fun r _ ↦ hterm_δ r]
    simp_rw [← smul_smul]
    rw [← Finset.smul_sum, hsum_rel, smul_zero]
  obtain ⟨a, ha⟩ := ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (P.twistedHomology_exact_relative L₃' 2 1 rfl) z).1 hδz
  have ha_ne : a ≠ 0 := fun h0 ↦ hz_ne (by rw [h0, map_zero] at ha; exact ha.symm)
  intro hzero
  rw [← presLocalSystem_eq] at hzero
  exact ha_ne <|
    (ModuleCat.isZero_iff_subsingleton.mp (hzero.of_iso (skelThreeTwistedHomologyIso R ρ))).elim
      (a : L₃'.twistedHomology 2) 0

end MainTheorem

/-! ### 2. Concrete Witnesses on $\langle x \mid x^2 \rangle$ and $\langle x \mid x^3 \rangle$ -/

section Witnesses

private lemma foxDerivVec_unit_pow_eval {n : ℕ} (R : Set (FreeGroup Unit))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ) :
    (MonoidAlgebra.lift ℤ ℂ (PresentedGroup R)
        ((Units.coeHom ℂ).comp (presentationTwistedChar R ρ)))
      (PresentedGroup.foxDerivVec R (FreeGroup.of () ^ n) ()) =
      ∑ i ∈ Finset.range n,
        (presentationTwistedChar R ρ (PresentedGroup.of ()) : ℂ) ^ i := by
  let evalχ := MonoidAlgebra.lift ℤ ℂ (PresentedGroup R)
    ((Units.coeHom ℂ).comp (presentationTwistedChar R ρ))
  induction n with
  | zero => simp [Finset.range_zero]
  | succ n ih =>
    rw [pow_succ', PresentedGroup.foxDerivVec_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      map_add, map_mul, MonoidAlgebra.lift_single, MonoidHom.comp_apply, Units.coeHom_apply]
    have h1 : evalχ (PresentedGroup.foxDerivVec R (FreeGroup.of ()) ()) = 1 := by simp [evalχ]
    rw [show PresentedGroup.mk R (FreeGroup.of ()) = PresentedGroup.of () from rfl, h1, ih,
      Finset.sum_range_succ', pow_zero, one_smul, Finset.mul_sum, add_comm (1 : ℂ)]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ (pow_succ' _ _).symm

private lemma not_isZero_twistedH2_of_singleton_pow (n : ℕ)
    (χ : PresentedGroup ({FreeGroup.of () ^ n} : Set (FreeGroup Unit)) →* ℂˣ) (u : ℂˣ)
    (hu : χ (PresentedGroup.of ()) = u)
    (hsum : ∑ i ∈ Finset.range n, (u : ℂ)⁻¹ ^ i = 0) :
    let R : Set (FreeGroup Unit) := {FreeGroup.of () ^ n}
    let ρ := χ.comp (TauCeti.PresentationComplex.fundamentalGroupMulEquiv R).toMonoidHom
    ¬ IsZero ((TauCeti.LocalCoefficientSystem.ofRepresentation
      (X := TopCat.of (TauCeti.PresentationComplex R))
      (TauCeti.PresentationComplex.basepoint R)
      (Representation.ofLinearCharacter ρ)).twistedHomology 2) := by
  intro R ρ
  have hR : R.Finite := Set.finite_singleton _
  refine not_isZero_twistedHomology_two_presentationComplex_of_exists_foxKernel R hR ρ ?_
  let _ : Fintype R := hR.fintype
  refine ⟨fun _ ↦ (1 : ℂ), fun h ↦ by
    have h0 := congrFun h ⟨FreeGroup.of () ^ n, Set.mem_singleton _⟩; norm_num at h0, fun () ↦ ?_⟩
  have hsub : Subsingleton R := Set.subsingleton_singleton.coe_sort
  let r₀ : R := ⟨FreeGroup.of () ^ n, Set.mem_singleton _⟩
  rw [Finset.sum_eq_single r₀ (fun r _ hr ↦ absurd (hsub.elim r r₀) hr)
    (fun hr ↦ absurd (Finset.mem_univ r₀) hr), show r₀.1 = FreeGroup.of () ^ n from rfl,
    one_mul, foxDerivVec_unit_pow_eval]
  have hof : presentationTwistedChar R ρ (PresentedGroup.of ()) = u⁻¹ := by
    rw [presentationTwistedChar_apply]
    have hρ : ρ ((PresentationComplex.fundamentalGroupMulEquiv R).symm (PresentedGroup.of ())) =
        u := by
      change χ (PresentationComplex.fundamentalGroupMulEquiv R
        ((PresentationComplex.fundamentalGroupMulEquiv R).symm (PresentedGroup.of ()))) = u
      rw [MulEquiv.apply_symm_apply, hu]
    rw [hρ]
  simpa [hof] using hsum

/-- Concrete witness: the presentation $2$-complex of
$\mathbb{Z}/2\mathbb{Z} = \langle x \mid x^2 \rangle$ with the sign character $\rho(x) = -1$ has
nonzero second twisted singular homology. -/
theorem not_isZero_twistedHomology_two_presentationComplex_zmodTwo :
    let R : Set (FreeGroup Unit) := {FreeGroup.of () ^ 2}
    let χ : PresentedGroup R →* ℂˣ :=
      PresentedGroup.toGroup (f := fun _ : Unit ↦ (-1 : ℂˣ)) (by rintro _ rfl; simp)
    let ρ : FundamentalGroup (TauCeti.PresentationComplex R)
        (TauCeti.PresentationComplex.basepoint R) →* ℂˣ :=
      χ.comp (TauCeti.PresentationComplex.fundamentalGroupMulEquiv R).toMonoidHom
    ¬ IsZero ((TauCeti.LocalCoefficientSystem.ofRepresentation
      (X := TopCat.of (TauCeti.PresentationComplex R))
      (TauCeti.PresentationComplex.basepoint R)
      (Representation.ofLinearCharacter ρ)).twistedHomology 2) :=
  not_isZero_twistedH2_of_singleton_pow 2 _ (-1) (PresentedGroup.toGroup.of _)
    (by simp [Finset.sum_range_succ])

/-- Concrete witness: the presentation $2$-complex of
$\mathbb{Z}/3\mathbb{Z} = \langle x \mid x^3 \rangle$ with a primitive cube-root character
$\rho(x) = e^{2\pi i/3}$ has nonzero second twisted singular homology. -/
theorem not_isZero_twistedHomology_two_presentationComplex_zmodThree :
    let R : Set (FreeGroup Unit) := {FreeGroup.of () ^ 3}
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    have hζ : ζ ≠ 0 := Complex.exp_ne_zero _
    have hζ3 : ζ ^ 3 = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_two_pi_mul_I]
    let uζ : ℂˣ := Units.mk0 ζ hζ
    let χ : PresentedGroup R →* ℂˣ :=
      PresentedGroup.toGroup (f := fun _ : Unit ↦ uζ)
        (by rintro _ rfl; apply Units.ext; simpa [uζ] using hζ3)
    let ρ : FundamentalGroup (TauCeti.PresentationComplex R)
        (TauCeti.PresentationComplex.basepoint R) →* ℂˣ :=
      χ.comp (TauCeti.PresentationComplex.fundamentalGroupMulEquiv R).toMonoidHom
    ¬ IsZero ((TauCeti.LocalCoefficientSystem.ofRepresentation
      (X := TopCat.of (TauCeti.PresentationComplex R))
      (TauCeti.PresentationComplex.basepoint R)
      (Representation.ofLinearCharacter ρ)).twistedHomology 2) := by
  intro R ζ hζ hζ3 uζ χ ρ
  refine not_isZero_twistedH2_of_singleton_pow 3 χ uζ (PresentedGroup.toGroup.of _) ?_
  have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hdiv : (1 : ℂ) / 3 = (k : ℂ) := mul_right_cancel₀ hpi (by linear_combination hk)
    have hre := congrArg Complex.re hdiv
    simp only [Complex.div_ofNat_re, Complex.one_re, Complex.intCast_re] at hre
    have hk_int : (1 : ℤ) = 3 * k := by exact_mod_cast (by linarith : (1 : ℝ) = 3 * (k : ℝ))
    omega
  apply mul_left_cancel₀ (fun h0 ↦ hζ_ne (inv_eq_one.mp (sub_eq_zero.mp h0).symm) :
    (1 : ℂ) - (uζ : ℂ)⁻¹ ≠ 0)
  rw [mul_zero, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  change (1 - ζ⁻¹) * ((ζ⁻¹ ^ 0 + ζ⁻¹ ^ 1) + ζ⁻¹ ^ 2) = 0
  have hinv3 : ζ⁻¹ ^ 3 = 1 := by rw [inv_pow, hζ3, inv_one]
  linear_combination -hinv3

end Witnesses

end AlgebraicTopology

end
