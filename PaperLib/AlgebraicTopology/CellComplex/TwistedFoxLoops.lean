module

public import PaperLib.AlgebraicTopology.Cellular.Twisted
public import PaperLib.GroupTheory.Quotient.BlanchfieldLyndon
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicTopology.ClassifyingSpace.PresentationComplex
public import TauCeti.AlgebraicTopology.LocalCoefficient.Representation
public import TauCeti.AlgebraicTopology.Singular.Twisted.Basic
public import TauCeti.AlgebraicTopology.Singular.Twisted.Zero
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.AlgebraicTopology.Cellular.Boundary
import TauCeti.AlgebraicTopology.Singular.DiskSphere
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.AlgebraicTopology.Singular.Twisted.ConstantNaturality
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.Geometry.Convex.ConvexSpace.Defs
import TauCeti.Topology.Circle.Degree
import TauCeti.Topology.Circle.Loop
import TauCeti.Topology.Homotopy.Covering
import TauCeti.Topology.UnitInterval.OpenSquare

/-!
# Circle Homology and Fox Loop Chains on Presentation Complexes

This module constructs the twisted presentation character, the fundamental generator of
$H_1(S^1; \mathbb{C})$, and the relative cellular $1$-chains on the $1$-skeleton
(`skeletonObj univ 2`) of `TauCeti.PresentationComplex R` representing loops and Fox
derivatives.

## Main declarations

* `AlgebraicTopology.presentationTwistedChar`,
  `AlgebraicTopology.presentationTwistedChar_apply`,
  `AlgebraicTopology.presentationTwistedChar_ne_one_iff`:
  dualized character `PresentedGroup R →* ℂˣ` paired with `ρ` under the Fox cocycle identity.
* `AlgebraicTopology.circleExpClass`, `AlgebraicTopology.circleExpClass_eq`,
  `AlgebraicTopology.circleExpClass_ne_zero`,
  `AlgebraicTopology.exists_eq_smul_circleExpClass`:
  nonvanishing generator of $H_1(S^1; \mathbb{C})$ represented by `Circle.expLoop`.
* `AlgebraicTopology.presLocalSystem`, `AlgebraicTopology.presLocalSystem_eq`,
  `AlgebraicTopology.presUnivLocalSystem`, `AlgebraicTopology.presUnivLocalSystem_eq`,
  `AlgebraicTopology.baseSkel`, `AlgebraicTopology.baseSkel_coe`,
  `AlgebraicTopology.skelLoop`, `AlgebraicTopology.coe_skelLoop_apply`,
  `AlgebraicTopology.skelTwoLocalSystem`, `AlgebraicTopology.skelTwoLocalSystem_eq`,
  `AlgebraicTopology.skelTwoLocalSystem_obj`,
  `AlgebraicTopology.skelTwoLocalSystem_map_skelLoop`:
  local coefficient system on `PresentationComplex R`, its restriction to the $1$-skeleton
  (`skeletonObj univ 2`), and monodromy along attaching word loops.
* `AlgebraicTopology.loopAbsChain`, `AlgebraicTopology.loopAbsChain_eq`,
  `AlgebraicTopology.loopChain`, `AlgebraicTopology.loopChain_eq`,
  `AlgebraicTopology.loopChain_d_eq_zero`,
  `AlgebraicTopology.relLoopClass`, `AlgebraicTopology.relLoopClass_eq`,
  `AlgebraicTopology.relLoopClass_add`, `AlgebraicTopology.relLoopClass_smul`,
  `AlgebraicTopology.sum_smul_relLoopClass_relator_eq_zero`:
  relative $1$-cycle classes of based loops in $H_1(Y_R^{(1)}, Y_R^{(0)}; L_1)$ (via
  `skeletonPair univ 1`, where $Y_R^{(0)} = \{y_0\}$ is `skeletonObj univ 1` and $L_1$ is the
  restriction of $L_\rho^{\mathrm{univ}}$ to $Y_R^{(1)}$) and the Fox kernel vanishing identity
  for relator sums.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Convexity Metric Set Simplicial TauCeti
  Topology Topology.RelCWComplex unitInterval
open TauCeti.LocalCoefficientSystem (pullback pullback_obj_obj pullback_obj_map
  ιTwistedChainComplex ιTwistedChainComplex_congr)
open scoped ContinuousMap

namespace AlgebraicTopology

/-! ### 1. Twisted Presentation Character -/

section Character

/-- The character `PresentedGroup R →* ℂˣ` paired with `ρ` in the twisted cellular differential
via `g ↦ (ρ ((PresentationComplex.fundamentalGroupMulEquiv R).symm g))⁻¹`. -/
@[expose] def presentationTwistedChar {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (TauCeti.PresentationComplex R)
      (TauCeti.PresentationComplex.basepoint R) →* ℂˣ) :
    PresentedGroup R →* ℂˣ where
  toFun g := (ρ ((TauCeti.PresentationComplex.fundamentalGroupMulEquiv R).symm g))⁻¹
  map_one' := by simp
  map_mul' g h := by simp only [map_mul, mul_inv]

/-- Evaluation formula for `AlgebraicTopology.presentationTwistedChar`. -/
@[simp]
theorem presentationTwistedChar_apply {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (TauCeti.PresentationComplex R)
      (TauCeti.PresentationComplex.basepoint R) →* ℂˣ)
    (g : PresentedGroup R) :
    presentationTwistedChar R ρ g =
      (ρ ((TauCeti.PresentationComplex.fundamentalGroupMulEquiv R).symm g))⁻¹ := rfl

/-- Nontriviality equivalence for `AlgebraicTopology.presentationTwistedChar`. -/
theorem presentationTwistedChar_ne_one_iff {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (TauCeti.PresentationComplex R)
      (TauCeti.PresentationComplex.basepoint R) →* ℂˣ)
    (g : FundamentalGroup (TauCeti.PresentationComplex R)
      (TauCeti.PresentationComplex.basepoint R)) :
    presentationTwistedChar R ρ (TauCeti.PresentationComplex.fundamentalGroupMulEquiv R g) ≠ 1 ↔
      ρ g ≠ 1 := by
  rw [presentationTwistedChar_apply, MulEquiv.symm_apply_apply, ne_eq, inv_eq_one]

end Character

/-! ### 2. First Singular Homology of the Circle over `ℂ` -/

section CircleH1

/-- Fundamental class in $H_1(S^1; \mathbb{C})$ represented by the exponential loop
`Circle.expLoop`. -/
def circleExpClass : ((singularChains ℂ).obj (TopCat.of Circle)).homology 1 :=
  ((singularChains ℂ).obj (TopCat.of Circle)).homologyπ 1
    (((singularChains ℂ).obj (TopCat.of Circle)).moduleCatCyclesMk
      (pathChain ℂ Circle.expLoop.toContinuousMap) 0 (by simp)
      (by rw [singularChains_d_pathChain]; simp))

/-- Definitional unfolding of `AlgebraicTopology.circleExpClass`. -/
theorem circleExpClass_eq :
    circleExpClass =
      ((singularChains ℂ).obj (TopCat.of Circle)).homologyπ 1
        (((singularChains ℂ).obj (TopCat.of Circle)).moduleCatCyclesMk
          (pathChain ℂ Circle.expLoop.toContinuousMap) 0 (by simp)
          (by rw [singularChains_d_pathChain]; simp)) := by rfl

/-- The fundamental exponential loop represents a nonzero class in $H_1(S^1; \mathbb{C})$. -/
theorem circleExpClass_ne_zero : circleExpClass ≠ 0 := by
  let ψ : ((singularChains ℂ).obj (TopCat.of Circle)).X 1 →ₗ[ℂ] ℂ :=
    chainsDesc fun s ↦ (Circle.angleChange (TauCeti.TopCat.path₁ s) : ℂ)
  have hψd : ∀ y : ((singularChains ℂ).obj (TopCat.of Circle)).X 2,
      ψ (((singularChains ℂ).obj (TopCat.of Circle)).d 2 1 y) = 0 := by
    intro y
    refine LinearMap.congr_fun (singularChains_linearMap_ext
      (L := ψ ∘ₗ (((singularChains ℂ).obj (TopCat.of Circle)).d 2 1).hom) (L' := 0) fun τ ↦ ?_) y
    rw [LinearMap.comp_apply, LinearMap.zero_apply, singularChains_d_simplexChain (n := 1),
      map_sum, Fin.sum_univ_three]
    let v0 := SimplexCategory.toTopInitialVertex.{0} ⦋2⦌
    let liftEx :=
      Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts_of_subsingleton_fundamentalGroup
        (f := TauCeti.TopCat.simplexMap τ) (a₀ := v0)
        (e₀ := Complex.arg (TauCeti.TopCat.simplexMap τ v0)) (Circle.exp_arg _)
    let Θ : C(SimplexCategory.toTop.{0}.obj ⦋2⦌, ℝ) := liftEx.exists.choose
    have hΘ : Circle.exp ∘ Θ = TauCeti.TopCat.simplexMap τ := liftEx.exists.choose_spec.2
    have hvert (i : Fin 3) (j : Fin 2) :
        SimplexCategory.toTop.{0}.map (SimplexCategory.δ i) (ULift.up (StdSimplex.single j)) =
          ULift.up (StdSimplex.single (i.succAbove j)) :=
      ULift.ext (by rw [SimplexCategory.toTop_map]; exact StdSimplex.map_single _ _)
    have hface (i : Fin 3) :
        Circle.angleChange (TauCeti.TopCat.path₁ ((TopCat.toSSet.obj (TopCat.of Circle)).δ i τ)) =
          Θ (ULift.up (StdSimplex.single (i.succAbove 1))) -
            Θ (ULift.up (StdSimplex.single (i.succAbove 0))) := by
      let jMap : C(I, SimplexCategory.toTop.{0}.obj ⦋1⦌) :=
        ⟨fun t ↦ ULift.up (StdSimplex.homeomorphI.symm t),
          continuous_uliftUp.comp StdSimplex.homeomorphI.symm.continuous⟩
      let θMap : C(I, ℝ) :=
        Θ.comp ((SimplexCategory.toTop.{0}.map (SimplexCategory.δ i)).hom.comp jMap)
      have hθ0 : θMap 0 = Θ (ULift.up (StdSimplex.single (i.succAbove 0))) := by
        change Θ (SimplexCategory.toTop.{0}.map (SimplexCategory.δ i) (jMap 0)) = _
        rw [show jMap 0 = ULift.up (StdSimplex.single 0) from
          ULift.ext StdSimplex.homeomorphI_symm_zero, hvert]
      have hθ1 : θMap 1 = Θ (ULift.up (StdSimplex.single (i.succAbove 1))) := by
        change Θ (SimplexCategory.toTop.{0}.map (SimplexCategory.δ i) (jMap 1)) = _
        rw [show jMap 1 = ULift.up (StdSimplex.single 1) from
          ULift.ext StdSimplex.homeomorphI_symm_one, hvert]
      rw [← hθ0, ← hθ1]
      refine Circle.angleChange_eq_sub _ θMap.continuous fun t ↦ ?_
      change Circle.exp (Θ _) = _
      refine (congr_fun hΘ (SimplexCategory.toTop.{0}.map (SimplexCategory.δ i) (jMap t))).trans ?_
      rw [TauCeti.TopCat.path₁_apply]
      change TauCeti.TopCat.simplexMap τ (SimplexCategory.toTop.{0}.map (SimplexCategory.δ i)
          (ULift.up (StdSimplex.homeomorphI.symm t))) =
        (TopCat.of Circle).toSSetObjEquiv _ ((TopCat.toSSet.obj (TopCat.of Circle)).δ i τ)
          (StdSimplex.homeomorphI.symm t)
      rw [TopCat.toSSetObjEquiv_δ_apply]; rfl
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two,
      show (-1 : ℤ) ^ 2 = 1 by decide, map_neg, ψ, chainsDesc_simplexChain_one, hface]
    change ((Θ (ULift.up (StdSimplex.single 2)) - Θ (ULift.up (StdSimplex.single 1)) : ℝ) : ℂ) +
        -((Θ (ULift.up (StdSimplex.single 2)) - Θ (ULift.up (StdSimplex.single 0)) : ℝ) : ℂ) +
        ((Θ (ULift.up (StdSimplex.single 1)) - Θ (ULift.up (StdSimplex.single 0)) : ℝ) : ℂ) = 0
    push_cast; ring
  intro hzero; rw [circleExpClass] at hzero
  obtain ⟨y, hy⟩ := (HomologicalComplex.moduleCat_homologyπ_eq_zero_iff
    ((singularChains ℂ).obj (TopCat.of Circle)) (m := 2) (by simp) _).mp hzero
  have hy' := congrArg (((singularChains ℂ).obj (TopCat.of Circle)).iCycles 1) hy
  rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk] at hy'
  have heval := congrArg ψ hy'
  rw [hψd y, pathChain, chainsDesc_simplexChain_one] at heval
  have hpath : ∀ t, TauCeti.TopCat.path₁
      (TauCeti.TopCat.simplex₁ (X := TopCat.of Circle) Circle.expLoop.toContinuousMap) t =
      Circle.expLoop t := fun t ↦
    TauCeti.TopCat.path₁_simplex₁_apply (X := TopCat.of Circle) Circle.expLoop.toContinuousMap t
  rw [Circle.angleChange_congr _ Circle.expLoop hpath, Circle.angleChange_eq_degree_mul,
    Circle.degree_expLoop, Int.cast_one, one_mul] at heval
  exact (Complex.ofReal_ne_zero.mpr (by positivity) : ((2 * Real.pi : ℝ) : ℂ) ≠ 0) heval.symm

/-- Every class in $H_1(S^1; \mathbb{C})$ is a complex scalar multiple of `circleExpClass`. -/
theorem exists_eq_smul_circleExpClass
    (u : ((singularChains ℂ).obj (TopCat.of Circle)).homology 1) :
    ∃ c : ℂ, u = c • circleExpClass := by
  let Hfun := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℂ) 1).obj
    (ModuleCat.of ℂ ℂ)
  let eH := Hfun.mapIso (sphereOneIsoCircle.{0} ≪≫
    (TopCat.isoOfHomeo Homeomorph.ulift : TopCat.of (ULift.{0} Circle) ≅ TopCat.of Circle))
  have hspan (v : ((singularChains ℂ).obj (TopCat.of Circle)).homology 1) :
      ∃ r : ℂ, v = r • eH.hom (singularHomologyTopCatSphereGenerator ℂ 0) := by
    let v' : Hfun.obj (TopCat.of Circle) := v
    obtain ⟨r, hr⟩ := exists_eq_smul_singularHomologyTopCatSphereGenerator ℂ 0 (eH.inv v')
    have hv := congrArg eH.hom hr
    change eH.hom (eH.inv v') = eH.hom (r • singularHomologyTopCatSphereGenerator ℂ 0) at hv
    rw [Iso.inv_hom_id_apply, map_smul] at hv; exact ⟨r, hv⟩
  obtain ⟨a, ha⟩ := hspan circleExpClass
  have ha_ne : a ≠ 0 := fun h0 ↦
    circleExpClass_ne_zero (by rw [h0, zero_smul] at ha; exact ha)
  obtain ⟨r, hr⟩ := hspan u
  exact ⟨r / a, by rw [hr, ha]; erw [smul_smul, div_mul_cancel₀ _ ha_ne]; rfl⟩

end CircleH1

/-! ### 3. Twisted Cellular 1-Chains from Loops and the Fox Cocycle Identity -/

section FoxChains

private abbrev presUniv {S : Type} (R : Set (FreeGroup S)) : Set (PresentationComplex R) := univ

/-- The rank-one complex local coefficient system on `PresentationComplex R` induced by `ρ`. -/
@[expose] def presLocalSystem {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ) :
    LocalCoefficientSystem.{0, 0, 0} ℂ (TopCat.of (PresentationComplex R)) :=
  LocalCoefficientSystem.ofRepresentation (X := TopCat.of (PresentationComplex R))
    (PresentationComplex.basepoint R) (Representation.ofLinearCharacter ρ)

/-- Definitional unfolding of `AlgebraicTopology.presLocalSystem`. -/
theorem presLocalSystem_eq {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ) :
    presLocalSystem R ρ =
      LocalCoefficientSystem.ofRepresentation (X := TopCat.of (PresentationComplex R))
        (PresentationComplex.basepoint R) (Representation.ofLinearCharacter ρ) := rfl

/-- Pullback of `presLocalSystem R ρ` to `(univ : Set (PresentationComplex R))`. -/
@[expose] def presUnivLocalSystem {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ) :
    LocalCoefficientSystem.{0, 0, 0} ℂ (TopCat.of (univ : Set (PresentationComplex R))) :=
  (pullback (TopCat.isoOfHomeo (Homeomorph.Set.univ (PresentationComplex R))).hom.hom).obj
    (presLocalSystem R ρ)

/-- Definitional unfolding of `AlgebraicTopology.presUnivLocalSystem`. -/
theorem presUnivLocalSystem_eq {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ) :
    presUnivLocalSystem R ρ =
      (pullback (TopCat.isoOfHomeo (Homeomorph.Set.univ (PresentationComplex R))).hom.hom).obj
        (presLocalSystem R ρ) := rfl

private lemma incl_mem_skeletonLT_two {S : Type} (R : Set (FreeGroup S))
    (w : WedgeSum fun _ : S ↦ (1 : Circle)) :
    PresentationComplex.incl R w ∈
      (skeletonLT (presUniv R) ((2 : ℕ) : ℕ∞) : Set (PresentationComplex R)) := by
  have huniv : w ∈ (univ : Set (WedgeSum fun _ : S ↦ (1 : Circle))) := mem_univ w
  rw [← skeletonLT_eq_complex_of_isEmpty_cell
    (univ : Set (WedgeSum fun _ : S ↦ (1 : Circle))) 2
    (fun _ hm ↦ WedgeSum.isEmpty_cell_circleCWComplex hm)] at huniv
  simp only [SetLike.mem_coe, CWComplex.mem_skeletonLT_iff] at huniv ⊢
  obtain ⟨m, hm, j, y, hy, rfl⟩ := huniv
  have hm_lt : m < 2 := by exact_mod_cast hm
  refine ⟨m, hm, (TwoCellAttachment.cwComplexCellEquiv _
    (fun _ h ↦ WedgeSum.isEmpty_cell_circleCWComplex h) hm_lt.ne).symm j, y, hy, ?_⟩
  rw [TwoCellAttachment.coe_map_cwComplexCellEquiv_symm]; rfl

/-- Basepoint of the $1$-skeleton (`skeletonObj univ 2`) of `PresentationComplex R`. -/
def baseSkel {S : Type} (R : Set (FreeGroup S)) :
    skeletonObj (univ : Set (PresentationComplex R)) 2 :=
  ⟨PresentationComplex.basepoint R, incl_mem_skeletonLT_two R (WedgeSum.base _)⟩

/-- The underlying point of `baseSkel R` is `PresentationComplex.basepoint R`. -/
theorem baseSkel_coe {S : Type} (R : Set (FreeGroup S)) :
    (baseSkel R : PresentationComplex R) = PresentationComplex.basepoint R := by rfl

private lemma baseSkel_mem_range_skeletonPairOne {S : Type} (R : Set (FreeGroup S)) :
    baseSkel R ∈ Set.range (ConcreteCategory.hom (skeletonPair (presUniv R) 1).map) := by
  refine ⟨⟨PresentationComplex.basepoint R, ?_⟩, Subtype.ext (baseSkel_coe R).symm⟩
  dsimp only [presUniv]; rw [Nat.cast_one, PresentationComplex.skeletonLT_one]; rfl

private def skelIncl {S : Type} (R : Set (FreeGroup S)) :
    C(WedgeSum fun _ : S ↦ (1 : Circle), skeletonObj (presUniv R) 2) where
  toFun w := ⟨PresentationComplex.incl R w, incl_mem_skeletonLT_two R w⟩
  continuous_toFun := (PresentationComplex.incl R).continuous.subtype_mk _

/-- Attaching loop in the $1$-skeleton (`skeletonObj univ 2`) of `PresentationComplex R`
associated to `w : FreeGroup S`. -/
def skelLoop {S : Type} (R : Set (FreeGroup S)) (w : FreeGroup S) :
    Path (baseSkel R) (baseSkel R) :=
  (PresentationComplex.attachingLoop w).map (skelIncl R).continuous

/-- Pointwise evaluation formula for `AlgebraicTopology.skelLoop`. -/
theorem coe_skelLoop_apply {S : Type} (R : Set (FreeGroup S)) (w : FreeGroup S) (t : I) :
    (skelLoop R w t : PresentationComplex R) =
      PresentationComplex.incl R (PresentationComplex.attachingLoop w t) := by rfl

/-- Restriction of `presUnivLocalSystem R ρ` to the $1$-skeleton (`skeletonObj univ 2`) of
`PresentationComplex R`. -/
@[expose] def skelTwoLocalSystem {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ) :
    LocalCoefficientSystem.{0, 0, 0} ℂ (skeletonObj (univ : Set (PresentationComplex R)) 2) :=
  skeletonLocalSystem (univ : Set (PresentationComplex R)) (presUnivLocalSystem R ρ) 2

/-- Definitional unfolding of `AlgebraicTopology.skelTwoLocalSystem`. -/
theorem skelTwoLocalSystem_eq {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ) :
    skelTwoLocalSystem R ρ =
      skeletonLocalSystem (univ : Set (PresentationComplex R)) (presUnivLocalSystem R ρ) 2 := rfl

/-- Fiber of `skelTwoLocalSystem R ρ` at any point of the $1$-skeleton (`skeletonObj univ 2`)
is `ModuleCat.of ℂ ℂ`. -/
theorem skelTwoLocalSystem_obj {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ)
    (z : FundamentalGroupoid (skeletonObj (univ : Set (PresentationComplex R)) 2)) :
    (skelTwoLocalSystem R ρ).obj z = ModuleCat.of ℂ ℂ := by
  rw [skelTwoLocalSystem_eq, presUnivLocalSystem_eq, presLocalSystem_eq]
  simp only [pullback_obj_obj, LocalCoefficientSystem.ofRepresentation_obj]

private lemma skelTwoLocalSystem_map_loop {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ)
    (γ : Path (baseSkel R) (baseSkel R)) (v : ℂ) :
    ((skelTwoLocalSystem R ρ).map (Path.Homotopic.Quotient.mk γ)).hom v =
      (ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((γ.map continuous_subtype_val).cast (baseSkel_coe R) (baseSkel_coe R)))) : ℂ) * v := by
  let L := presLocalSystem R ρ; let y₀ := PresentationComplex.basepoint R
  let g : FundamentalGroup (PresentationComplex R) y₀ := FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk ((γ.map continuous_subtype_val).cast (baseSkel_coe R)
      (baseSkel_coe R)))
  let e : TopCat.of (presUniv R) ≅ TopCat.of (PresentationComplex R) :=
    TopCat.isoOfHomeo (Homeomorph.Set.univ (PresentationComplex R))
  let incl₂ : skeletonObj (presUniv R) 2 ⟶ TopCat.of (presUniv R) :=
    TopCat.ofHom (ContinuousMap.inclusion
      (skeletonLT (presUniv R) ((2 : ℕ) : ℕ∞)).subset_complex)
  have h0 : ((FundamentalGroupoid.map e.hom.hom).obj ((FundamentalGroupoid.map incl₂.hom).obj
      (FundamentalGroupoid.mk (baseSkel R)))) = FundamentalGroupoid.mk y₀ :=
    congrArg FundamentalGroupoid.mk (baseSkel_coe R)
  have hcast : (γ.map incl₂.hom.continuous).map e.hom.hom.continuous =
      ((γ.map continuous_subtype_val).cast (baseSkel_coe R) (baseSkel_coe R)).cast
        (baseSkel_coe R).symm (baseSkel_coe R).symm := Path.ext rfl
  have hp : (FundamentalGroupoid.map e.hom.hom).map ((FundamentalGroupoid.map incl₂.hom).map
      (Path.Homotopic.Quotient.mk γ)) = eqToHom h0 ≫ g.asHom ≫ eqToHom h0.symm := by
    change Path.Homotopic.Quotient.mk ((γ.map incl₂.hom.continuous).map e.hom.hom.continuous) = _
    rw [hcast]; erw [Path.Homotopic.Quotient.mk_cast]
    exact (FundamentalGroupoid.conj_eqToHom (baseSkel_coe R).symm (baseSkel_coe R).symm).symm
  dsimp only [skelTwoLocalSystem, presUnivLocalSystem]
  erw [pullback_obj_map, pullback_obj_map, hp]
  change (L.map (eqToHom h0 ≫ g.asHom ≫ eqToHom h0.symm)).hom v = _
  have hid : ∀ {a b : FundamentalGroupoid (PresentationComplex R)} (h : a = b) (q : b ⟶ b) (w : ℂ),
      (L.map (eqToHom h ≫ q ≫ eqToHom h.symm)).hom w = (L.map q).hom w := by
    rintro a b rfl q w; simp
  rw [hid h0 g.asHom v]; change (LocalCoefficientSystem.monodromyRepresentation L y₀ g) v = _
  dsimp only [L, presLocalSystem]
  rw [LocalCoefficientSystem.monodromyRepresentation_ofRepresentation]
  exact Representation.ofLinearCharacter_apply ρ g v

/-- Monodromy action of `skelTwoLocalSystem R ρ` along `skelLoop R w`. -/
theorem skelTwoLocalSystem_map_skelLoop {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ)
    (w : FreeGroup S) (v : ℂ) :
    ((skelTwoLocalSystem R ρ).map (Path.Homotopic.Quotient.mk (skelLoop R w))).hom v =
      (ρ ((PresentationComplex.fundamentalGroupMulEquiv R).symm
        (PresentedGroup.mk R w)) : ℂ) * v := by
  erw [skelTwoLocalSystem_map_loop]
  have hpi : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (((skelLoop R w).map continuous_subtype_val).cast (baseSkel_coe R) (baseSkel_coe R))) =
      (PresentationComplex.fundamentalGroupMulEquiv R).symm (PresentedGroup.mk R w) := by
    apply (PresentationComplex.fundamentalGroupMulEquiv R).injective; rw [MulEquiv.apply_symm_apply]
    have hpath : ((skelLoop R w).map continuous_subtype_val).cast
          (baseSkel_coe R) (baseSkel_coe R) =
        (PresentationComplex.attachingLoop w).map (PresentationComplex.incl R).continuous :=
      Path.ext rfl
    erw [hpath, ← FundamentalGroup.map_fromPath (PresentationComplex.incl R) _
        (PresentationComplex.attachingLoop w),
      PresentationComplex.fundamentalGroupMulEquiv_map_incl,
      PresentationComplex.circleFundamentalGroupMulEquiv_attachingLoop]
  erw [hpi]

private lemma skelTwoLocalSystem_map_skelLoop_inv {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ)
    (w : FreeGroup S) (v : ℂ) :
    ((skelTwoLocalSystem R ρ).map (Path.Homotopic.Quotient.mk (skelLoop R w⁻¹))).hom v =
      (presentationTwistedChar R ρ (PresentedGroup.mk R w) : ℂ) * v := by
  erw [skelTwoLocalSystem_map_skelLoop, map_inv, map_inv, map_inv, presentationTwistedChar_apply]

/-- Absolute singular $1$-chain on the $1$-skeleton (`skeletonObj univ 2`) of
`PresentationComplex R` induced by a loop `γ` based at `baseSkel R` with initial fiber
scalar `v`. -/
def loopAbsChain {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ)
    (γ : Path (baseSkel R) (baseSkel R)) (v : ℂ) :
    (skelTwoLocalSystem R ρ).twistedChainComplex.X 1 :=
  let L₂ := skelTwoLocalSystem R ρ
  (L₂.ιTwistedChainComplex 1 (TauCeti.TopCat.simplex₁ γ.toContinuousMap)).hom
    ((L₂.map (eqToHom (LocalCoefficientSystem.initialVertex_simplex₁ γ).symm)).hom v)

/-- Definitional unfolding of `AlgebraicTopology.loopAbsChain`. -/
theorem loopAbsChain_eq {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ)
    (γ : Path (baseSkel R) (baseSkel R)) (v : ℂ) :
    loopAbsChain R ρ γ v =
      let L₂ := skelTwoLocalSystem R ρ
      (L₂.ιTwistedChainComplex 1 (TauCeti.TopCat.simplex₁ γ.toContinuousMap)).hom
        ((L₂.map (eqToHom (LocalCoefficientSystem.initialVertex_simplex₁ γ).symm)).hom v) :=
  by rfl

/-- Relative singular $1$-chain in `(skeletonPair univ 1).twistedChainComplex` (on the pair
$(Y_R^{(1)}, Y_R^{(0)})$) induced by `γ` and `v`. -/
def loopChain {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ)
    (γ : Path (baseSkel R) (baseSkel R)) (v : ℂ) :
    ((skeletonPair (univ : Set (PresentationComplex R)) 1).twistedChainComplex
      (skelTwoLocalSystem R ρ)).X 1 :=
  (((skeletonPair (univ : Set (PresentationComplex R)) 1).twistedChainComplexπ
    (skelTwoLocalSystem R ρ)).f 1).hom (loopAbsChain R ρ γ v)

/-- Definitional unfolding of `AlgebraicTopology.loopChain`. -/
theorem loopChain_eq {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ)
    (γ : Path (baseSkel R) (baseSkel R)) (v : ℂ) :
    loopChain R ρ γ v =
      (((skeletonPair (univ : Set (PresentationComplex R)) 1).twistedChainComplexπ
        (skelTwoLocalSystem R ρ)).f 1).hom (loopAbsChain R ρ γ v) := by rfl

/-- The relative $1$-chain `loopChain R ρ γ v` is a relative $1$-cycle. -/
theorem loopChain_d_eq_zero {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ)
    (γ : Path (baseSkel R) (baseSkel R)) (v : ℂ) :
    (((skeletonPair (univ : Set (PresentationComplex R)) 1).twistedChainComplex
      (skelTwoLocalSystem R ρ)).d 1 0).hom (loopChain R ρ γ v) = 0 := by
  dsimp only [loopChain]
  erw [HomologicalComplex.Hom.comm_apply
    ((skeletonPair (presUniv R) 1).twistedChainComplexπ (skelTwoLocalSystem R ρ))
    1 0 (loopAbsChain R ρ γ v)]
  dsimp only [loopAbsChain]
  erw [LocalCoefficientSystem.d_ιTwistedChainComplex_simplex₁_apply
    (skelTwoLocalSystem R ρ) γ v, map_sub]
  have hzero (w : ℂ) :
      ((((skeletonPair (presUniv R) 1).twistedChainComplexπ (skelTwoLocalSystem R ρ)).f 0).hom
        (((skelTwoLocalSystem R ρ).ιTwistedChainComplex 0
          (TopCat.toSSetObj₀Equiv.symm (baseSkel R))).hom w)) = 0 := by
    have hsub : Set.range (TauCeti.TopCat.simplexMap
          (TopCat.toSSetObj₀Equiv.symm (baseSkel R))) ⊆
        Set.range (ConcreteCategory.hom (skeletonPair (presUniv R) 1).map) := by
      rintro _ ⟨p, rfl⟩; rw [TauCeti.TopCat.simplexMap_toSSetObj₀Equiv_symm_apply]
      exact baseSkel_mem_range_skeletonPairOne R
    exact congrArg (fun f ↦ f.hom w)
      (TopPair.ιTwistedChainComplex_twistedChainComplexπ_f_of_range_subset
        (P := skeletonPair (presUniv R) 1) (skelTwoLocalSystem R ρ) _ hsub)
  erw [hzero, hzero, sub_self]

/-- Relative cellular $1$-homology class in `twistedCellularChainGroup`
($H_1(Y_R^{(1)}, Y_R^{(0)}; L_1)$) represented by a based loop `γ` and fiber scalar `v`. -/
def relLoopClass {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ)
    (γ : Path (baseSkel R) (baseSkel R)) (v : ℂ) :
    twistedCellularChainGroup (univ : Set (PresentationComplex R))
      (presUnivLocalSystem R ρ) 1 :=
  (((skeletonPair (univ : Set (PresentationComplex R)) 1).twistedChainComplex
    (skelTwoLocalSystem R ρ)).homologyπ 1).hom
    (((skeletonPair (univ : Set (PresentationComplex R)) 1).twistedChainComplex
      (skelTwoLocalSystem R ρ)).moduleCatCyclesMk (loopChain R ρ γ v) 0 (by simp)
      (loopChain_d_eq_zero R ρ γ v))

/-- Definitional unfolding of `AlgebraicTopology.relLoopClass`. -/
theorem relLoopClass_eq {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ)
    (γ : Path (baseSkel R) (baseSkel R)) (v : ℂ) :
    relLoopClass R ρ γ v =
      (((skeletonPair (univ : Set (PresentationComplex R)) 1).twistedChainComplex
        (skelTwoLocalSystem R ρ)).homologyπ 1).hom
        (((skeletonPair (univ : Set (PresentationComplex R)) 1).twistedChainComplex
          (skelTwoLocalSystem R ρ)).moduleCatCyclesMk (loopChain R ρ γ v) 0 (by simp)
          (loopChain_d_eq_zero R ρ γ v)) := by rfl

/-- Additivity of `relLoopClass` in the fiber coefficient. -/
theorem relLoopClass_add {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ)
    (γ : Path (baseSkel R) (baseSkel R)) (v₁ v₂ : ℂ) :
    relLoopClass R ρ γ (v₁ + v₂) = relLoopClass R ρ γ v₁ + relLoopClass R ρ γ v₂ := by
  dsimp only [relLoopClass]; erw [← map_add]; congr 1
  apply ((skeletonPair (presUniv R) 1).twistedChainComplex
    (skelTwoLocalSystem R ρ)).moduleCat_iCycles_injective
  simp only [map_add, HomologicalComplex.iCycles_moduleCatCyclesMk]
  dsimp only [loopChain, loopAbsChain]; erw [map_add, map_add, map_add]

/-- Scalar homogeneity of `relLoopClass` in the fiber coefficient. -/
theorem relLoopClass_smul {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ)
    (γ : Path (baseSkel R) (baseSkel R)) (a v : ℂ) :
    relLoopClass R ρ γ (a • v) = a • relLoopClass R ρ γ v := by
  dsimp only [relLoopClass]; erw [← map_smul]; congr 1
  apply ((skeletonPair (presUniv R) 1).twistedChainComplex
    (skelTwoLocalSystem R ρ)).moduleCat_iCycles_injective
  simp only [map_smul, HomologicalComplex.iCycles_moduleCatCyclesMk]
  dsimp only [loopChain, loopAbsChain]; erw [map_smul, map_smul, map_smul]

private lemma map_eqToHom_heq {X : TopCat.{0}} (L : LocalCoefficientSystem.{0, 0, 0} ℂ X)
    {a b : FundamentalGroupoid X} (p : a = b) (x : L.obj a) :
    (L.map (eqToHom p)).hom x ≍ x := by subst p; simp

private def edge01 :
    Path (SimplexCategory.toTopInitialVertex.{0} ⦋2⦌)
      (SimplexCategory.toTop.{0}.map (SimplexCategory.δ 0)
        (SimplexCategory.toTopInitialVertex.{0} ⦋1⦌)) where
  toFun t := ULift.up ((StdSimplex.homeomorphI.symm t).map (SimplexCategory.δ 2).toOrderHom)
  continuous_toFun := continuous_uliftUp.comp
    ((StdSimplex.continuous_map ℝ _).comp StdSimplex.homeomorphI.symm.continuous)
  source' := ULift.ext (by
    rw [StdSimplex.homeomorphI_symm_zero, StdSimplex.map_single,
      SimplexCategory.toTopInitialVertex_down]
    exact congrArg (StdSimplex.single (R := ℝ))
      (SimplexCategory.δ_toOrderHom_zero (n := 1) (i := 2) (by decide)))
  target' := ULift.ext (by
    rw [StdSimplex.homeomorphI_symm_one, StdSimplex.map_single,
      SimplexCategory.toTop_map_toTopInitialVertex_down]
    exact congrArg (StdSimplex.single (R := ℝ)) (by decide))

private lemma face_eq_simplex₁ {X : TopCat.{0}} (f : C(StdSimplex ℝ (Fin 3), X))
    (i : Fin 3) {x : X} (γ : Path x x)
    (h : ∀ s : StdSimplex ℝ (Fin 2), f (s.map i.succAbove) = γ (StdSimplex.homeomorphI s)) :
    (TopCat.toSSet.obj X).map (SimplexCategory.δ i).op ((X.toSSetObjEquiv (.op ⦋2⦌)).symm f) =
      TauCeti.TopCat.simplex₁ γ.toContinuousMap := by
  apply (X.toSSetObjEquiv (.op ⦋1⦌)).injective; ext s
  change (X.toSSetObjEquiv (.op ⦋1⦌))
      ((TopCat.toSSet.obj X).δ i ((X.toSSetObjEquiv (.op ⦋2⦌)).symm f)) s = _
  rw [TopCat.toSSetObjEquiv_δ_apply, TauCeti.TopCat.toSSetObjEquiv_simplex₁]; exact h s

private lemma relLoopClass_triangle {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ)
    (τ : (TopCat.toSSet.obj (skeletonObj (presUniv R) 2)) _⦋2⦌)
    {γ₀ γ₁ γ₂ : Path (baseSkel R) (baseSkel R)}
    (hf0 : (TopCat.toSSet.obj (skeletonObj (presUniv R) 2)).map
        (SimplexCategory.δ 0).op τ = TauCeti.TopCat.simplex₁ γ₀.toContinuousMap)
    (hf1 : (TopCat.toSSet.obj (skeletonObj (presUniv R) 2)).map
        (SimplexCategory.δ 1).op τ = TauCeti.TopCat.simplex₁ γ₁.toContinuousMap)
    (hf2 : (TopCat.toSSet.obj (skeletonObj (presUniv R) 2)).map
        (SimplexCategory.δ 2).op τ = TauCeti.TopCat.simplex₁ γ₂.toContinuousMap)
    (v : ℂ) :
    relLoopClass R ρ γ₀ (((skelTwoLocalSystem R ρ).map (Path.Homotopic.Quotient.mk γ₂)).hom v) -
      relLoopClass R ρ γ₁ v + relLoopClass R ρ γ₂ v = 0 := by
  let L₂ := skelTwoLocalSystem R ρ
  have hinit : LocalCoefficientSystem.initialVertex τ = FundamentalGroupoid.mk (baseSkel R) := by
    rw [LocalCoefficientSystem.initialVertex_eq_initialVertex_map (SimplexCategory.δ 2).op τ
      (SimplexCategory.δ_toOrderHom_zero (n := 1) (i := 2) (by decide)), hf2,
      LocalCoefficientSystem.initialVertex_simplex₁ γ₂]
  have hedge (t : I) : TauCeti.TopCat.simplexMap τ (edge01 t) = γ₂ t := by
    have hmap := congrArg (fun f ↦ f (ULift.up (StdSimplex.homeomorphI.symm t)))
      (TauCeti.TopCat.simplexMap_map.{0} (SimplexCategory.δ 2).op τ)
    change TauCeti.TopCat.simplexMap ((TopCat.toSSet.obj (skeletonObj (presUniv R) 2)).map
        (SimplexCategory.δ 2).op τ) (ULift.up (StdSimplex.homeomorphI.symm t)) =
      TauCeti.TopCat.simplexMap τ (edge01 t) at hmap
    rw [← hmap, hf2]
    change ((skeletonObj (presUniv R) 2).toSSetObjEquiv (.op ⦋1⦌))
        (TauCeti.TopCat.simplex₁ γ₂.toContinuousMap) (StdSimplex.homeomorphI.symm t) = γ₂ t
    rw [TauCeti.TopCat.toSSetObjEquiv_simplex₁, ContinuousMap.comp_apply]
    erw [Homeomorph.apply_symm_apply]; rfl
  have htgt : TauCeti.TopCat.simplexMap τ (SimplexCategory.toTop.{0}.map (SimplexCategory.δ 0)
      (SimplexCategory.toTopInitialVertex.{0} ⦋1⦌)) = baseSkel R := by
    simpa [edge01.target] using (hedge 1).trans γ₂.target
  have h_end : FundamentalGroupoid.mk (baseSkel R) = LocalCoefficientSystem.initialVertex
      ((TopCat.toSSet.obj (skeletonObj (presUniv R) 2)).map (SimplexCategory.δ 0).op τ) :=
    (LocalCoefficientSystem.initialVertex_simplex₁ γ₀).symm.trans
      (congrArg LocalCoefficientSystem.initialVertex hf0.symm)
  have hv0 : LocalCoefficientSystem.vertexTransport (SimplexCategory.δ 0).op τ =
      eqToHom hinit ≫ Path.Homotopic.Quotient.mk γ₂ ≫ eqToHom h_end := by
    rw [LocalCoefficientSystem.vertexTransport_eq_mk (SimplexCategory.δ 0).op τ edge01]
    have hx := (congrArg FundamentalGroupoid.as hinit).symm; have hy := htgt.symm
    have hconj := FundamentalGroupoid.conj_eqToHom
      (p := Path.Homotopic.Quotient.mk (edge01.map (TauCeti.TopCat.simplexMap τ).continuous)) hx hy
    rw [← Path.Homotopic.Quotient.mk_cast,
      show (edge01.map (TauCeti.TopCat.simplexMap τ).continuous).cast hx hy = γ₂ from
        Path.ext (funext hedge)] at hconj
    have heq := congrArg (fun z ↦ eqToHom hinit ≫ z ≫ eqToHom h_end) hconj
    have hL : eqToHom hinit ≫ eqToHom (congrArg FundamentalGroupoid.mk hx) = 𝟙 _ := by
      rw [eqToHom_trans, eqToHom_refl]
    have hR : eqToHom (congrArg FundamentalGroupoid.mk hy.symm) ≫ eqToHom h_end = 𝟙 _ := by
      rw [eqToHom_trans]; exact eqToHom_refl _ _
    rw [Category.assoc, Category.assoc, ← Category.assoc (eqToHom hinit), hL, Category.id_comp, hR]
      at heq
    erw [Category.comp_id] at heq; exact heq
  let y₂ : ((skeletonPair (presUniv R) 1).twistedChainComplex L₂).X 2 :=
    (((skeletonPair (presUniv R) 1).twistedChainComplexπ L₂).f 2).hom
      ((L₂.ιTwistedChainComplex 2 τ).hom ((L₂.map (eqToHom hinit.symm)).hom v))
  have ht0 : (L₂.ιTwistedChainComplex 1 ((TopCat.toSSet.obj (skeletonObj (presUniv R) 2)).map
        (SimplexCategory.δ 0).op τ)).hom
      ((L₂.map (LocalCoefficientSystem.vertexTransport (SimplexCategory.δ 0).op τ)).hom
        ((L₂.map (eqToHom hinit.symm)).hom v)) =
      loopAbsChain R ρ γ₀ ((L₂.map (Path.Homotopic.Quotient.mk γ₂)).hom v) := by
    refine ιTwistedChainComplex_congr L₂ hf0 ?_
    have hcomp : eqToHom hinit.symm ≫ LocalCoefficientSystem.vertexTransport
        (SimplexCategory.δ 0).op τ = Path.Homotopic.Quotient.mk γ₂ ≫ eqToHom h_end := by
      rw [hv0, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]; rfl
    erw [← ModuleCat.comp_apply, ← L₂.map_comp, hcomp, L₂.map_comp, ModuleCat.comp_apply]
    exact (map_eqToHom_heq L₂ h_end _).trans
      (map_eqToHom_heq L₂ (LocalCoefficientSystem.initialVertex_simplex₁ γ₀).symm _).symm
  have hface_zero {i : Fin 3} (hi : (SimplexCategory.δ i).toOrderHom 0 = 0)
      {γ : Path (baseSkel R) (baseSkel R)}
      (hf : (TopCat.toSSet.obj (skeletonObj (presUniv R) 2)).map
        (SimplexCategory.δ i).op τ = TauCeti.TopCat.simplex₁ γ.toContinuousMap) :
      (L₂.ιTwistedChainComplex 1 ((TopCat.toSSet.obj (skeletonObj (presUniv R) 2)).map
          (SimplexCategory.δ i).op τ)).hom
        ((L₂.map (LocalCoefficientSystem.vertexTransport (SimplexCategory.δ i).op τ)).hom
          ((L₂.map (eqToHom hinit.symm)).hom v)) = loopAbsChain R ρ γ v := by
    refine ιTwistedChainComplex_congr L₂ hf ?_
    rw [LocalCoefficientSystem.vertexTransport_eq_eqToHom (SimplexCategory.δ i).op τ hi]
    exact ((map_eqToHom_heq L₂ _ _).trans (map_eqToHom_heq L₂ hinit.symm v)).trans
      (map_eqToHom_heq L₂ (LocalCoefficientSystem.initialVertex_simplex₁ γ).symm v).symm
  have hd : (((skeletonPair (presUniv R) 1).twistedChainComplex L₂).d 2 1).hom y₂ =
      loopChain R ρ γ₀ ((L₂.map (Path.Homotopic.Quotient.mk γ₂)).hom v) -
        loopChain R ρ γ₁ v + loopChain R ρ γ₂ v := by
    dsimp only [y₂]
    erw [HomologicalComplex.Hom.comm_apply ((skeletonPair (presUniv R) 1).twistedChainComplexπ L₂)
      2 1, LocalCoefficientSystem.d_ιTwistedChainComplex_apply L₂ τ]
    rw [Fin.sum_univ_three, ht0,
      hface_zero (SimplexCategory.δ_toOrderHom_zero (n := 1) (i := 1) (by decide)) hf1,
      hface_zero (SimplexCategory.δ_toOrderHom_zero (n := 1) (i := 2) (by decide)) hf2]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two,
      show (-1 : ℤ) ^ 2 = 1 by decide, ← sub_eq_add_neg]
    erw [map_add, map_sub]; rfl
  dsimp only [relLoopClass, L₂] at hd ⊢; erw [← map_sub, ← map_add]
  refine (((skeletonPair (presUniv R) 1).twistedChainComplex
      (skelTwoLocalSystem R ρ)).moduleCat_homologyπ_eq_zero_iff (m := 2) (by simp) _).2 ⟨y₂, ?_⟩
  apply ((skeletonPair (presUniv R) 1).twistedChainComplex
    (skelTwoLocalSystem R ρ)).moduleCat_iCycles_injective
  rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply, hd]
  simp only [map_add, map_sub, HomologicalComplex.iCycles_moduleCatCyclesMk]

private lemma relLoopClass_refl {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ)
    (v : ℂ) : relLoopClass R ρ (Path.refl (baseSkel R)) v = 0 := by
  let τ := ((skeletonObj (presUniv R) 2).toSSetObjEquiv (.op ⦋2⦌)).symm
    (ContinuousMap.const _ (baseSkel R))
  have hf (i : Fin 3) : (TopCat.toSSet.obj (skeletonObj (presUniv R) 2)).map
      (SimplexCategory.δ i).op τ =
      TauCeti.TopCat.simplex₁ (Path.refl (baseSkel R)).toContinuousMap :=
    face_eq_simplex₁ _ i _ fun _ ↦ rfl
  have h := relLoopClass_triangle R ρ τ (hf 0) (hf 1) (hf 2) v
  erw [Path.Homotopic.Quotient.mk_refl, (skelTwoLocalSystem R ρ).map_id, ModuleCat.id_apply,
    sub_self, zero_add] at h
  exact h

private lemma relLoopClass_trans {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ)
    (γ₁ γ₂ : Path (baseSkel R) (baseSkel R)) (v : ℂ) :
    relLoopClass R ρ (γ₁.trans γ₂) v = relLoopClass R ρ γ₁ v +
      relLoopClass R ρ γ₂
        (((skelTwoLocalSystem R ρ).map (Path.Homotopic.Quotient.mk γ₁)).hom v) := by
  let concatProj : C(StdSimplex ℝ (Fin 3), I) :=
    { toFun := fun w ↦ ⟨(1 / 2 : ℝ) * w.weights 1 + w.weights 2,
        add_nonneg (mul_nonneg (by norm_num) (w.weights_nonneg 1)) (w.weights_nonneg 2),
        le_trans (add_le_add (mul_le_of_le_one_left (w.weights_nonneg 1) (by norm_num)) le_rfl)
          (StdSimplex.weights_one_add_weights_two_le_one w)⟩
      continuous_toFun := ((continuous_const.mul (StdSimplex.continuous_weights_apply ℝ 1)).add
        (StdSimplex.continuous_weights_apply ℝ 2)).subtype_mk _ }
  let τ := ((skeletonObj (presUniv R) 2).toSSetObjEquiv (.op ⦋2⦌)).symm
    (((γ₁.trans γ₂).toContinuousMap).comp concatProj)
  have hf2 : (TopCat.toSSet.obj (skeletonObj (presUniv R) 2)).map
      (SimplexCategory.δ 2).op τ = TauCeti.TopCat.simplex₁ γ₁.toContinuousMap := by
    refine face_eq_simplex₁ _ 2 γ₁ fun s ↦ ?_
    have h1 : (s.map (2 : Fin 3).succAbove).weights 1 = s.weights 1 :=
      StdSimplex.weights_map_apply_of_injective Fin.succAbove_right_injective s 1
    have h2 : (s.map (2 : Fin 3).succAbove).weights 2 = 0 :=
      StdSimplex.weights_map_succAbove_self 2 s
    have hc : (concatProj (s.map (2 : Fin 3).succAbove) : ℝ) =
        (1 / 2 : ℝ) * (StdSimplex.homeomorphI s : ℝ) := by
      change (1 / 2 : ℝ) * _ + _ = _; rw [h1, h2, add_zero, StdSimplex.homeomorphI_apply_coe]
    have hle : (concatProj (s.map (2 : Fin 3).succAbove) : ℝ) ≤ 1 / 2 := by
      linarith [(Set.mem_Icc.mp (StdSimplex.homeomorphI s).2).2]
    change (γ₁.trans γ₂) _ = γ₁ (StdSimplex.homeomorphI s)
    rw [Path.trans_apply]; split_ifs
    · congr 1; exact Subtype.ext (by change 2 * (concatProj _ : ℝ) = _; rw [hc]; ring)
    · exact absurd hle ‹_›
  have hf1 : (TopCat.toSSet.obj (skeletonObj (presUniv R) 2)).map
      (SimplexCategory.δ 1).op τ = TauCeti.TopCat.simplex₁ (γ₁.trans γ₂).toContinuousMap := by
    refine face_eq_simplex₁ _ 1 (γ₁.trans γ₂) fun s ↦ ?_
    change (γ₁.trans γ₂) (concatProj (s.map (1 : Fin 3).succAbove)) = _; congr 1; apply Subtype.ext
    have h2 : (s.map (1 : Fin 3).succAbove).weights 2 = s.weights 1 :=
      StdSimplex.weights_map_succAbove_of_eq (by decide) s
    change (1 / 2 : ℝ) * (s.map (1 : Fin 3).succAbove).weights 1 + _ = _
    rw [StdSimplex.weights_map_succAbove_self 1 s, h2, mul_zero, zero_add,
      StdSimplex.homeomorphI_apply_coe]
  have hf0 : (TopCat.toSSet.obj (skeletonObj (presUniv R) 2)).map
      (SimplexCategory.δ 0).op τ = TauCeti.TopCat.simplex₁ γ₂.toContinuousMap := by
    refine face_eq_simplex₁ _ 0 γ₂ fun s ↦ ?_
    have h1 : (s.map (0 : Fin 3).succAbove).weights 1 = 1 - s.weights 1 := by
      have htot : s.weights 0 + s.weights 1 = 1 := by simp
      have hw : (s.map (0 : Fin 3).succAbove).weights 1 = s.weights 0 :=
        StdSimplex.weights_map_succAbove_of_eq (by decide) s
      linarith
    have h2 : (s.map (0 : Fin 3).succAbove).weights 2 = s.weights 1 :=
      StdSimplex.weights_map_succAbove_of_eq (by decide) s
    have hc : (concatProj (s.map (0 : Fin 3).succAbove) : ℝ) =
        (1 + (StdSimplex.homeomorphI s : ℝ)) / 2 := by
      change (1 / 2 : ℝ) * _ + _ = _; rw [h1, h2, StdSimplex.homeomorphI_apply_coe]; ring
    change (γ₁.trans γ₂) (concatProj (s.map (0 : Fin 3).succAbove)) = _; rw [Path.trans_apply]
    split_ifs with hle
    · have hs0 : (StdSimplex.homeomorphI s : ℝ) = 0 := by
        linarith [(Set.mem_Icc.mp (StdSimplex.homeomorphI s).2).1]
      have harg : (⟨2 * (concatProj (s.map (0 : Fin 3).succAbove) : ℝ),
          by constructor <;> linarith [hc, hs0]⟩ : I) = 1 :=
        Subtype.ext (by change 2 * (concatProj _ : ℝ) = 1; rw [hc, hs0]; ring)
      rw [harg, show StdSimplex.homeomorphI s = 0 from Subtype.ext hs0, γ₁.target, γ₂.source]
    · congr 1; exact Subtype.ext (by change 2 * (concatProj _ : ℝ) - 1 = _; rw [hc]; ring)
  have h := relLoopClass_triangle R ρ τ hf0 hf1 hf2 v
  exact (sub_eq_zero.mp (by rw [sub_add_eq_add_sub, add_comm] at h; exact h)).symm

private lemma relLoopClass_eq_of_homotopic {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ)
    {γ₀ γ₁ : Path (baseSkel R) (baseSkel R)} (h : γ₀.Homotopic γ₁) (v : ℂ) :
    relLoopClass R ρ γ₀ v = relLoopClass R ρ γ₁ v := by
  obtain ⟨F⟩ := h
  let diag : Path (baseSkel R) (baseSkel R) :=
    { toFun := fun t ↦ F (t, t)
      continuous_toFun := F.continuous.comp (continuous_id.prodMk continuous_id)
      source' := by simp, target' := by simp }
  let proj₁ : C(StdSimplex ℝ (Fin 3), I × I) :=
    { toFun := fun w ↦ (⟨w.weights 2, w.weights_nonneg 2, w.weights_apply_le_one 2⟩,
        ⟨w.weights 1 + w.weights 2, add_nonneg (w.weights_nonneg 1) (w.weights_nonneg 2),
          StdSimplex.weights_one_add_weights_two_le_one w⟩)
      continuous_toFun := (StdSimplex.continuous_weights_apply ℝ 2).subtype_mk _ |>.prodMk
        (((StdSimplex.continuous_weights_apply ℝ 1).add
          (StdSimplex.continuous_weights_apply ℝ 2)).subtype_mk _) }
  let proj₂ : C(StdSimplex ℝ (Fin 3), I × I) :=
    ⟨fun w ↦ ((proj₁ w).2, (proj₁ w).1),
      (continuous_snd.comp proj₁.continuous).prodMk (continuous_fst.comp proj₁.continuous)⟩
  let τ₁ := ((skeletonObj (presUniv R) 2).toSSetObjEquiv (.op ⦋2⦌)).symm
    (F.toContinuousMap.comp proj₁)
  let τ₂ := ((skeletonObj (presUniv R) 2).toSSetObjEquiv (.op ⦋2⦌)).symm
    (F.toContinuousMap.comp proj₂)
  have hp2 (s : StdSimplex ℝ (Fin 2)) :
      proj₁ (s.map (2 : Fin 3).succAbove) = (0, StdSimplex.homeomorphI s) := by
    have h1 : (s.map (2 : Fin 3).succAbove).weights 1 = s.weights 1 :=
      StdSimplex.weights_map_apply_of_injective Fin.succAbove_right_injective s 1
    have h2 : (s.map (2 : Fin 3).succAbove).weights 2 = 0 :=
      StdSimplex.weights_map_succAbove_self 2 s
    exact Prod.ext (Subtype.ext h2) (Subtype.ext (by
      change _ + _ = (StdSimplex.homeomorphI s : ℝ)
      rw [h1, h2, add_zero, StdSimplex.homeomorphI_apply_coe]))
  have hp1 (s : StdSimplex ℝ (Fin 2)) :
      proj₁ (s.map (1 : Fin 3).succAbove) =
        (StdSimplex.homeomorphI s, StdSimplex.homeomorphI s) := by
    have h1 := StdSimplex.weights_map_succAbove_self 1 s
    have h2 : (s.map (1 : Fin 3).succAbove).weights 2 = s.weights 1 :=
      StdSimplex.weights_map_succAbove_of_eq (by decide) s
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (s.map (1 : Fin 3).succAbove).weights 2 = (StdSimplex.homeomorphI s : ℝ)
      rw [h2, StdSimplex.homeomorphI_apply_coe]
    · change _ + _ = (StdSimplex.homeomorphI s : ℝ)
      rw [h1, h2, zero_add, StdSimplex.homeomorphI_apply_coe]
  have hp0 (s : StdSimplex ℝ (Fin 2)) : (proj₁ (s.map (0 : Fin 3).succAbove)).2 = 1 :=
    Subtype.ext (by
      have h0 := StdSimplex.weights_map_succAbove_self 0 s
      have htot := StdSimplex.total_fin_three (s.map (0 : Fin 3).succAbove)
      change _ + _ = (1 : ℝ); linarith)
  have h₁f2 := face_eq_simplex₁ (F.toContinuousMap.comp proj₁) 2 γ₀ fun s ↦ by
    change F (proj₁ (s.map (2 : Fin 3).succAbove)) = _; rw [hp2]; exact F.apply_zero _
  have h₁f1 := face_eq_simplex₁ (F.toContinuousMap.comp proj₁) 1 diag fun s ↦ by
    change F (proj₁ (s.map (1 : Fin 3).succAbove)) = _; rw [hp1]; rfl
  have h₁f0 := face_eq_simplex₁ (F.toContinuousMap.comp proj₁) 0 (Path.refl (baseSkel R))
    fun s ↦ by
      change F ((proj₁ _).1, (proj₁ _).2) = baseSkel R
      rw [hp0]; exact (F.prop' _ 1 (Or.inr rfl)).trans γ₀.target
  have h₂f2 := face_eq_simplex₁ (F.toContinuousMap.comp proj₂) 2 (Path.refl (baseSkel R))
    fun s ↦ by
      change F ((proj₁ (s.map (2 : Fin 3).succAbove)).2, (proj₁ _).1) = baseSkel R
      rw [hp2]; exact (F.prop' _ 0 (Or.inl rfl)).trans γ₀.source
  have h₂f1 := face_eq_simplex₁ (F.toContinuousMap.comp proj₂) 1 diag fun s ↦ by
    change F ((proj₁ (s.map (1 : Fin 3).succAbove)).2, (proj₁ _).1) = _; rw [hp1]; rfl
  have h₂f0 := face_eq_simplex₁ (F.toContinuousMap.comp proj₂) 0 γ₁ fun s ↦ by
    have h2 : (proj₁ (s.map (0 : Fin 3).succAbove)).1 = StdSimplex.homeomorphI s :=
      Subtype.ext (by
        have hw : (s.map (0 : Fin 3).succAbove).weights 2 = s.weights 1 :=
          StdSimplex.weights_map_succAbove_of_eq (by decide) s
        change (s.map (0 : Fin 3).succAbove).weights 2 = (StdSimplex.homeomorphI s : ℝ)
        rw [hw, StdSimplex.homeomorphI_apply_coe])
    change F ((proj₁ (s.map (0 : Fin 3).succAbove)).2, (proj₁ _).1) = _
    rw [hp0, h2]; exact F.apply_one _
  have ht1 := relLoopClass_triangle R ρ τ₁ h₁f0 h₁f1 h₁f2 v
  have ht2 := relLoopClass_triangle R ρ τ₂ h₂f0 h₂f1 h₂f2 v
  erw [relLoopClass_refl, zero_sub, neg_add_eq_zero] at ht1
  erw [Path.Homotopic.Quotient.mk_refl, (skelTwoLocalSystem R ρ).map_id, ModuleCat.id_apply,
    relLoopClass_refl, add_zero, sub_eq_zero] at ht2
  exact ht1.symm.trans ht2.symm

private def foxRelClass {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ)
    (w : FreeGroup S) : twistedCellularChainGroup (presUniv R) (presUnivLocalSystem R ρ) 1 :=
  relLoopClass R ρ (skelLoop R w⁻¹) 1

private lemma foxRelClass_one {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ) :
    foxRelClass R ρ 1 = 0 := by
  dsimp only [foxRelClass]; rw [inv_one]
  have hhom : (skelLoop R (1 : FreeGroup S)).Homotopic (Path.refl (baseSkel R)) := by
    have ha : (PresentationComplex.attachingLoop (1 : FreeGroup S)).Homotopic
        (Path.refl (WedgeSum.base fun _ : S ↦ (1 : Circle))) := by
      refine Quotient.exact (congrArg FundamentalGroup.toPath ?_)
      apply (WedgeSum.circleFundamentalGroupMulEquiv S).injective
      change WedgeSum.circleFundamentalGroupMulEquiv S (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (PresentationComplex.attachingLoop 1))) =
        WedgeSum.circleFundamentalGroupMulEquiv S 1
      rw [PresentationComplex.circleFundamentalGroupMulEquiv_attachingLoop, map_one]
    have hm := ha.map (skelIncl R)
    rwa [show (Path.refl (WedgeSum.base fun _ : S ↦ (1 : Circle))).map (skelIncl R).continuous =
      Path.refl (baseSkel R) from Path.ext rfl] at hm
  rw [relLoopClass_eq_of_homotopic R ρ hhom, relLoopClass_refl]

private lemma foxRelClass_mul {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ)
    (u v : FreeGroup S) :
    foxRelClass R ρ (u * v) = foxRelClass R ρ u +
      (presentationTwistedChar R ρ (PresentedGroup.mk R u) : ℂ) • foxRelClass R ρ v := by
  dsimp only [foxRelClass]
  have ha : (PresentationComplex.attachingLoop (u * v)⁻¹).Homotopic
      ((PresentationComplex.attachingLoop u⁻¹).trans (PresentationComplex.attachingLoop v⁻¹)) := by
    refine Quotient.exact (congrArg FundamentalGroup.toPath ?_)
    apply (WedgeSum.circleFundamentalGroupMulEquiv S).injective
    have hmul : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((PresentationComplex.attachingLoop u⁻¹).trans (PresentationComplex.attachingLoop v⁻¹))) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (PresentationComplex.attachingLoop v⁻¹)) * FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (PresentationComplex.attachingLoop u⁻¹)) := End.ext rfl
    change WedgeSum.circleFundamentalGroupMulEquiv S (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (PresentationComplex.attachingLoop (u * v)⁻¹))) =
      WedgeSum.circleFundamentalGroupMulEquiv S (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((PresentationComplex.attachingLoop u⁻¹).trans
          (PresentationComplex.attachingLoop v⁻¹))))
    rw [PresentationComplex.circleFundamentalGroupMulEquiv_attachingLoop, hmul, map_mul,
      PresentationComplex.circleFundamentalGroupMulEquiv_attachingLoop,
      PresentationComplex.circleFundamentalGroupMulEquiv_attachingLoop, mul_inv_rev]
  have hm : (skelLoop R (u * v)⁻¹).Homotopic ((skelLoop R u⁻¹).trans (skelLoop R v⁻¹)) := by
    have hm0 := ha.map (skelIncl R)
    rwa [show ((PresentationComplex.attachingLoop u⁻¹).trans
        (PresentationComplex.attachingLoop v⁻¹)).map (skelIncl R).continuous =
        (skelLoop R u⁻¹).trans (skelLoop R v⁻¹) from Path.ext (funext fun t ↦ by
      change skelIncl R (((PresentationComplex.attachingLoop u⁻¹).trans
        (PresentationComplex.attachingLoop v⁻¹)) t) = ((skelLoop R u⁻¹).trans (skelLoop R v⁻¹)) t
      simp only [Path.trans_apply]; split_ifs <;> rfl)] at hm0
  rw [relLoopClass_eq_of_homotopic R ρ hm, relLoopClass_trans,
    skelTwoLocalSystem_map_skelLoop_inv, ← smul_eq_mul, relLoopClass_smul]

private lemma foxRelClass_inv {S : Type} (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ)
    (w : FreeGroup S) :
    foxRelClass R ρ w⁻¹ =
      -((presentationTwistedChar R ρ (PresentedGroup.mk R w⁻¹) : ℂ) • foxRelClass R ρ w) := by
  have h := foxRelClass_mul R ρ w⁻¹ w; rw [inv_mul_cancel, foxRelClass_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

private lemma foxRelClass_eq_sum {S : Type} [Fintype S] (R : Set (FreeGroup S))
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ)
    (w : FreeGroup S) :
    foxRelClass R ρ w = ∑ s : S,
      (MonoidAlgebra.lift ℤ ℂ (PresentedGroup R)
        ((Units.coeHom ℂ).comp (presentationTwistedChar R ρ)))
        (PresentedGroup.foxDerivVec R w s) • foxRelClass R ρ (FreeGroup.of s) := by
  let evalχ := MonoidAlgebra.lift ℤ ℂ (PresentedGroup R)
    ((Units.coeHom ℂ).comp (presentationTwistedChar R ρ))
  have heval_single (g : PresentedGroup R) :
      evalχ (MonoidAlgebra.single g (1 : ℤ)) = (presentationTwistedChar R ρ g : ℂ) := by
    simp [evalχ]
  induction w using FreeGroup.induction_on with
  | one => simp [foxRelClass_one]
  | of t =>
    rw [Finset.sum_eq_single t]
    · simp
    · intro s _ hst; rw [PresentedGroup.foxDerivVec_of_ne R hst.symm, map_zero, zero_smul]
    · intro ht; exact (ht (Finset.mem_univ t)).elim
  | inv_of t ht =>
    rw [foxRelClass_inv, ht, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [PresentedGroup.foxDerivVec_inv, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, map_neg,
      map_mul, heval_single, neg_smul, smul_smul]
  | mul u v hu hv =>
    rw [foxRelClass_mul, hu, hv, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [PresentedGroup.foxDerivVec_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add,
      map_mul, heval_single, add_smul, smul_smul]

/-- Vanishing of the weighted relator loop sum in $H_1(Y_R^{(1)}, Y_R^{(0)}; L_1)$ for any
vector `c : R → ℂ` in the kernel of the `presentationTwistedChar R ρ`-evaluated Fox matrix. -/
theorem sum_smul_relLoopClass_relator_eq_zero {S : Type} [Finite S]
    (R : Set (FreeGroup S)) [Fintype R]
    (ρ : FundamentalGroup (PresentationComplex R) (PresentationComplex.basepoint R) →* ℂˣ)
    (c : R → ℂ)
    (hc : ∀ s : S, ∑ r : R, c r *
      (MonoidAlgebra.lift ℤ ℂ (PresentedGroup R)
        ((Units.coeHom ℂ).comp (presentationTwistedChar R ρ)))
        (PresentedGroup.foxDerivVec R r.1 s) = 0) :
    ∑ r : R, c r • relLoopClass R ρ (skelLoop R r.1) 1 = 0 := by
  let _ : Fintype S := Fintype.ofFinite S
  have hrel (r : R) : relLoopClass R ρ (skelLoop R r.1) 1 = -foxRelClass R ρ r.1 := by
    rw [← inv_inv r.1]; change foxRelClass R ρ r.1⁻¹ = _
    rw [inv_inv, foxRelClass_inv, map_inv, PresentedGroup.one_of_mem r.2, inv_one, map_one,
      Units.val_one, one_smul]
  simp_rw [hrel, smul_neg, Finset.sum_neg_distrib, neg_eq_zero,
    fun r : R ↦ foxRelClass_eq_sum R ρ r.1, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [← Finset.sum_smul, hc s, zero_smul]

end FoxChains

end AlgebraicTopology

end
