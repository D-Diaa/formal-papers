module

public import PaperLib.AlgebraicTopology.Cohomology.AlexanderSpanierHomotopy
public import Mathlib.Topology.LocallyConstant.Algebra
public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Separation.Basic
import TauCeti.Algebra.Homology.LinearYoneda
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj
import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Chains

/-!
# Relative Singular–Alexander–Spanier Cohomology Bridge

Bridges singular cochain complexes and cohomology of spaces and pairs (`TopCat.singularCohomology`,
`TopPair.singularCochainComplex`) with integral Alexander–Spanier cochains, cohomology, relative
cohomology, and simplicial prism homotopies under standard Lean axioms.

## Main declarations

- `rawASCochainComplex`, `alexanderSpanierToSingularCochainMap`,
  `relAlexanderSpanierToSingularCochainMap`, `alexanderSpanierToSingularCohomology`:
  raw Alexander–Spanier complexes, natural vertex-evaluation maps, and small-singular comparison.
- `alexanderSpanierDegreeZeroEquiv`: degree-zero isomorphism to locally constant
  functions, compatible with coaugmentation and singular degree zero.
- `rawASCochainComplexPrismHomotopy`, `asCohomology_map_eq_of_homotopy`,
  `alexanderSpanierToSingularCohomology_homotopy_compat`: prism homotopy and homotopy invariance.
- `relASCochainExcisionOfIsOpen`, `relASCochainExcisionOfIsClosed`,
  `relativeAlexanderSpanierExcision`, `relativeAlexanderSpanierExcisionOpenCover`, and witnesses.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Set Topology Simplicial Convexity AlgebraicTopology

namespace AlgebraicTopology.CoveringSpanierInterop

universe u v w

/-! ### 1. Raw Alexander–Spanier Cochain Complex and Simplex-Vertex Evaluation -/

section RawComplexAndVertexEval

/-- Universe-polymorphic integral coefficient module `ModuleCat.of ℤ (ULift.{w} ℤ)`. -/
abbrev rawASCochainCoeff : ModuleCat.{w} ℤ := ModuleCat.of ℤ (ULift.{w} ℤ)

private abbrev Rw : ModuleCat.{w} ℤ := rawASCochainCoeff.{w}

private def rawASCoboundaryULiftLinear (X : TopCat.{w}) (n : ℕ) :
    ((Fin (n + 1) → X) → ULift.{w} ℤ) →ₗ[ℤ] ((Fin (n + 2) → X) → ULift.{w} ℤ) where
  toFun φ x := ULift.up (rawASCoboundary n (fun y ↦ (φ y).down) x)
  map_add' φ ψ := funext fun x ↦ ULift.ext <|
    congrFun (map_add (rawASCoboundaryHom X n) (fun y ↦ (φ y).down) (fun y ↦ (ψ y).down)) x
  map_smul' r φ := funext fun x ↦ ULift.ext <| by
    change rawASCoboundary n (fun y ↦ r * (φ y).down) x =
      r * rawASCoboundary n (fun y ↦ (φ y).down) x
    simp only [rawASCoboundary_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The raw integral Alexander–Spanier cochain complex of `X : TopCat.{w}`. -/
def rawASCochainComplex (X : TopCat.{w}) : CochainComplex (ModuleCat.{w} ℤ) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of ℤ ((Fin (n + 1) → X) → ULift.{w} ℤ))
    (fun n ↦ ModuleCat.ofHom (rawASCoboundaryULiftLinear X n)) fun n ↦ by
      ext φ; change rawASCoboundary (n + 1) (rawASCoboundary n (fun y ↦ (φ y).down)) _ = 0
      rw [rawASCoboundary_comp_rawASCoboundary]; rfl

private lemma rawASCochainComplex_d (X : TopCat.{w}) (n : ℕ) :
    (rawASCochainComplex X).d n (n + 1) = ModuleCat.ofHom (rawASCoboundaryULiftLinear X n) := by
  dsimp only [rawASCochainComplex]; exact CochainComplex.of_d _ _ n

/-- Linear equivalence identifying `(rawASCochainComplex X).X n` with raw cochains. -/
def rawASCochainComplexXEquiv (X : TopCat.{w}) (n : ℕ) :
    (rawASCochainComplex X).X n ≃ₗ[ℤ] ((Fin (n + 1) → X) → ULift.{w} ℤ) := LinearEquiv.refl ℤ _

/-- Explicit formula for the degree-`n` differential of `rawASCochainComplex X`. -/
@[simp]
theorem rawASCochainComplex_d_apply (X : TopCat.{w}) (n : ℕ)
    (φ : (rawASCochainComplex X).X n) (x : Fin (n + 2) → X) :
    rawASCochainComplexXEquiv X (n + 1) ((rawASCochainComplex X).d n (n + 1) φ) x =
      ULift.up (rawASCoboundary n (fun y ↦ (rawASCochainComplexXEquiv X n φ y).down) x) := by
  rw [rawASCochainComplex_d]; rfl

/-- Lift an ordinary `ℤ`-valued raw `n`-cochain into `(rawASCochainComplex X).X n`. -/
def rawASCochainOfInt (X : TopCat.{w}) (n : ℕ) :
    ((Fin (n + 1) → X) → ℤ) →+ (rawASCochainComplex X).X n where
  toFun φ := (rawASCochainComplexXEquiv X n).symm (fun x ↦ ULift.up (φ x))
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Evaluation of `rawASCochainOfInt` under `rawASCochainComplexXEquiv`. -/
@[simp]
theorem rawASCochainOfInt_apply (X : TopCat.{w}) (n : ℕ)
    (φ : (Fin (n + 1) → X) → ℤ) (x : Fin (n + 1) → X) :
    rawASCochainComplexXEquiv X n (rawASCochainOfInt X n φ) x = ULift.up (φ x) := (rfl)

/-- The differential on `rawASCochainComplex X` agrees with `rawASCoboundary` on lifted cochains. -/
@[simp]
theorem rawASCochainComplex_d_ofInt (X : TopCat.{w}) (n : ℕ) (φ : (Fin (n + 1) → X) → ℤ) :
    (rawASCochainComplex X).d n (n + 1) (rawASCochainOfInt X n φ) =
      rawASCochainOfInt X (n + 1) (rawASCoboundary n φ) := by
  apply (rawASCochainComplexXEquiv X (n + 1)).injective; funext x; simp

private def rawASCochainPullbackLinear {X Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ) :
    ((Fin (n + 1) → Y) → ULift.{w} ℤ) →ₗ[ℤ] ((Fin (n + 1) → X) → ULift.{w} ℤ) where
  toFun φ x := φ (f ∘ x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Contravariant cochain map on `rawASCochainComplex` induced by `f : X ⟶ Y`. -/
def rawASCochainComplexMap {X Y : TopCat.{w}} (f : X ⟶ Y) :
    rawASCochainComplex Y ⟶ rawASCochainComplex X where
  f n := ModuleCat.ofHom (rawASCochainPullbackLinear f n)
  comm' i j h := by
    have hij : i + 1 = j := h; subst hij; rw [rawASCochainComplex_d, rawASCochainComplex_d]
    ext φ; funext x; apply ULift.ext
    change rawASCoboundary i (fun y ↦ (φ (f ∘ y)).down) x =
      rawASCoboundary i (fun y ↦ (φ y).down) (f ∘ x)
    simp [rawASCoboundary_def, Function.comp_def]

/-- Evaluation of `rawASCochainComplexMap f` under `rawASCochainComplexXEquiv`. -/
@[simp]
theorem rawASCochainComplexMap_apply {X Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ)
    (φ : (rawASCochainComplex Y).X n) (x : Fin (n + 1) → X) :
    rawASCochainComplexXEquiv X n ((rawASCochainComplexMap f).f n φ) x =
      rawASCochainComplexXEquiv Y n φ (f ∘ x) := (rfl)

/-- Compatibility of `rawASCochainComplexMap` with `rawASCochainOfInt`. -/
@[simp]
theorem rawASCochainComplexMap_ofInt {X Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ)
    (φ : (Fin (n + 1) → Y) → ℤ) :
    (rawASCochainComplexMap f).f n (rawASCochainOfInt Y n φ) =
      rawASCochainOfInt X n (fun x ↦ φ (f ∘ x)) := (rfl)

/-- Identity functoriality for `rawASCochainComplexMap`. -/
@[simp]
theorem rawASCochainComplexMap_id (X : TopCat.{w}) :
    rawASCochainComplexMap (𝟙 X) = 𝟙 (rawASCochainComplex X) := by ext n φ; rfl

/-- Composition functoriality for `rawASCochainComplexMap`. -/
@[reassoc]
theorem rawASCochainComplexMap_comp {X Y Z : TopCat.{w}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    rawASCochainComplexMap (f ≫ g) = rawASCochainComplexMap g ≫ rawASCochainComplexMap f := by
  ext n φ; rfl

private def simplexVertices (X : TopCat.{w}) {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    Fin (n + 1) → X := fun i ↦ X.toSSetObjEquiv (.op ⦋n⦌) σ (StdSimplex.single i)

private lemma simplexVertices_δ (X : TopCat.{w}) {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌) (i : Fin (n + 2)) :
    simplexVertices X ((TopCat.toSSet.obj X).δ i σ) = simplexVertices X σ ∘ i.succAbove := by
  ext j; simp only [simplexVertices, Function.comp_apply, TopCat.toSSetObjEquiv_δ_apply]
  exact congrArg (X.toSSetObjEquiv (.op ⦋n + 1⦌) σ) (StdSimplex.map_single j i.succAbove)

private lemma simplexVertices_map {X Y : TopCat.{w}} (f : X ⟶ Y) {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    simplexVertices Y ((TopCat.toSSet.map f).app (.op ⦋n⦌) σ) = f ∘ simplexVertices X σ := by
  ext j; simp only [simplexVertices, Function.comp_apply,
    TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app, ContinuousMap.comp_apply]

private def vertexEvalHom (X : TopCat.{w}) (n : ℕ) (φ : (Fin (n + 1) → X) → ULift.{w} ℤ) :
    ((TopCat.toSSet.obj X).chainComplex Rw.{w}).X n ⟶ Rw.{w} :=
  Cofan.IsColimit.desc ((TopCat.toSSet.obj X).isColimitChainComplexXCofan Rw.{w} n)
    (fun σ ↦ (φ (simplexVertices X σ)).down • 𝟙 Rw.{w})

private lemma ιChainComplex_vertexEvalHom (X : TopCat.{w}) (n : ℕ)
    (φ : (Fin (n + 1) → X) → ULift.{w} ℤ) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.obj X).ιChainComplex (R := Rw.{w}) σ ≫ vertexEvalHom X n φ =
      (φ (simplexVertices X σ)).down • 𝟙 Rw.{w} := Cofan.IsColimit.fac _ _ σ

private def vertexEvalLinear (X : TopCat.{w}) (n : ℕ) :
    ((Fin (n + 1) → X) → ULift.{w} ℤ) →ₗ[ℤ]
      ((X.singularCochainComplex Rw.{w} ℤ Rw.{w}).X n) where
  toFun := vertexEvalHom X n
  map_add' φ ψ := SSet.chainComplex_hom_ext fun σ ↦ by
    change (TopCat.toSSet.obj X).ιChainComplex σ ≫ vertexEvalHom X n (φ + ψ) =
      (TopCat.toSSet.obj X).ιChainComplex σ ≫ (vertexEvalHom X n φ + vertexEvalHom X n ψ)
    rw [Preadditive.comp_add, ιChainComplex_vertexEvalHom, ιChainComplex_vertexEvalHom,
      ιChainComplex_vertexEvalHom, ← add_smul]; rfl
  map_smul' r φ := SSet.chainComplex_hom_ext fun σ ↦ by
    change (TopCat.toSSet.obj X).ιChainComplex σ ≫ vertexEvalHom X n (r • φ) =
      (TopCat.toSSet.obj X).ιChainComplex σ ≫ (r • vertexEvalHom X n φ)
    rw [Linear.comp_smul, ιChainComplex_vertexEvalHom, ιChainComplex_vertexEvalHom, smul_smul]; rfl

/-- Natural simplex-vertex evaluation map from raw Alexander–Spanier to singular cochains. -/
def alexanderSpanierToSingularCochainMap (X : TopCat.{w}) :
    rawASCochainComplex X ⟶ X.singularCochainComplex rawASCochainCoeff.{w} ℤ rawASCochainCoeff.{w}
    where
  f n := ModuleCat.ofHom (vertexEvalLinear X n)
  comm' i j h := by
    have hij : i + 1 = j := h; subst hij; rw [rawASCochainComplex_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun φ ↦ ?_)
    let ψ : (Fin (i + 1) → X) → ULift.{w} ℤ := rawASCochainComplexXEquiv X i φ
    symm; change vertexEvalHom X (i + 1) (rawASCoboundaryULiftLinear X i ψ) =
      (X.singularCochainComplex Rw.{w} ℤ Rw.{w}).d i (i + 1) (vertexEvalHom X i ψ)
    refine Eq.trans ?_
      (TauCeti.ChainComplex.linearYonedaObj_d_apply (X := (TopCat.toSSet.obj X).chainComplex Rw.{w})
        (k := ℤ) (Y := Rw.{w}) i (i + 1) (vertexEvalHom X i ψ)).symm
    refine SSet.chainComplex_hom_ext fun σ ↦ ?_
    rw [ιChainComplex_vertexEvalHom, ← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
    have hterm : ∀ k : Fin (i + 2),
        (((-1 : ℤ) ^ (k : ℕ)) • (TopCat.toSSet.obj X).ιChainComplex (R := Rw.{w})
          ((TopCat.toSSet.obj X).δ k σ)) ≫ vertexEvalHom X i ψ =
          (((-1 : ℤ) ^ (k : ℕ)) * (ψ (simplexVertices X σ ∘ k.succAbove)).down) • 𝟙 Rw.{w} :=
      fun k ↦ by rw [Preadditive.zsmul_comp, ιChainComplex_vertexEvalHom, simplexVertices_δ,
        smul_smul]
    simp_rw [hterm, ← Finset.sum_smul]; rfl

/-- Evaluating `alexanderSpanierToSingularCochainMap X` on a singular `n`-simplex `σ`. -/
@[simp]
theorem alexanderSpanierToSingularCochainMap_ιChainComplex (X : TopCat.{w}) (n : ℕ)
    (φ : (rawASCochainComplex X).X n) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.obj X).ιChainComplex (R := rawASCochainCoeff.{w}) σ ≫
        (alexanderSpanierToSingularCochainMap X).f n φ =
      (rawASCochainComplexXEquiv X n φ
        (fun i ↦ X.toSSetObjEquiv (.op ⦋n⦌) σ (StdSimplex.single i))).down •
        𝟙 rawASCochainCoeff.{w} := ιChainComplex_vertexEvalHom X n φ σ

/-- Naturality of `alexanderSpanierToSingularCochainMap` with respect to continuous maps. -/
@[reassoc]
theorem alexanderSpanierToSingularCochainMap_naturality {X Y : TopCat.{w}} (f : X ⟶ Y) :
    rawASCochainComplexMap f ≫ alexanderSpanierToSingularCochainMap X =
      alexanderSpanierToSingularCochainMap Y ≫
        TopCat.singularCochainComplexMap (R := rawASCochainCoeff.{w})
          (k := ℤ) (M := rawASCochainCoeff.{w}) f := by
  ext n : 1; refine ModuleCat.hom_ext (LinearMap.ext fun φ ↦ ?_)
  let ψ : (Fin (n + 1) → Y) → ULift.{w} ℤ := rawASCochainComplexXEquiv Y n φ
  change vertexEvalHom X n (rawASCochainPullbackLinear f n ψ) =
    (SSet.chainComplexMap (TopCat.toSSet.map f) Rw.{w}).f n ≫ vertexEvalHom Y n ψ
  refine SSet.chainComplex_hom_ext fun σ ↦ ?_
  rw [ιChainComplex_vertexEvalHom, ← Category.assoc, SSet.ι_chainComplexMap_f,
    ιChainComplex_vertexEvalHom, simplexVertices_map]; rfl

end RawComplexAndVertexEval

/-! ### 2. Relative Raw Cochain Complex and Pair Bridge -/

section RelativeRawBridge

private def relRawASSubmodule (P : TopPair.{w}) (n : ℕ) :
    Submodule ℤ ((Fin (n + 1) → P.fst) → ULift.{w} ℤ) where
  carrier := {φ | ∀ x : Fin (n + 1) → P.snd, φ (P.map ∘ x) = 0}
  add_mem' hφ hψ x := by simp [hφ x, hψ x]
  zero_mem' _ := rfl
  smul_mem' _ _ hφ x := by simp [hφ x]

private def relRawASCoboundaryLinear (P : TopPair.{w}) (n : ℕ) :
    relRawASSubmodule P n →ₗ[ℤ] relRawASSubmodule P (n + 1) :=
  ((rawASCoboundaryULiftLinear P.fst n).comp (relRawASSubmodule P n).subtype).codRestrict
    (relRawASSubmodule P (n + 1)) fun φ x ↦ by
      apply ULift.ext; change rawASCoboundary n (fun y ↦ (φ.1 y).down) (P.map ∘ x) = 0
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      change (-1 : ℤ) ^ (i : ℕ) * (φ.1 (P.map ∘ (x ∘ i.succAbove))).down = 0
      rw [φ.2 (x ∘ i.succAbove)]; simp

/-- The relative raw Alexander–Spanier cochain complex of a topological pair `P : TopPair.{w}`. -/
def relAlexanderSpanierRawComplex (P : TopPair.{w}) : CochainComplex (ModuleCat.{w} ℤ) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of ℤ (relRawASSubmodule P n))
    (fun n ↦ ModuleCat.ofHom (relRawASCoboundaryLinear P n)) fun n ↦ by
      ext φ; change rawASCoboundary (n + 1) (rawASCoboundary n (fun y ↦ (φ.1 y).down)) _ = 0
      rw [rawASCoboundary_comp_rawASCoboundary]; rfl

private lemma relAlexanderSpanierRawComplex_d (P : TopPair.{w}) (n : ℕ) :
    (relAlexanderSpanierRawComplex P).d n (n + 1) =
      ModuleCat.ofHom (relRawASCoboundaryLinear P n) := by
  dsimp only [relAlexanderSpanierRawComplex]; exact CochainComplex.of_d _ _ n

/-- Inclusion of relative raw Alexander–Spanier cochains into ambient raw cochains. -/
def relAlexanderSpanierRawInclusion (P : TopPair.{w}) :
    relAlexanderSpanierRawComplex P ⟶ rawASCochainComplex P.fst where
  f n := ModuleCat.ofHom (relRawASSubmodule P n).subtype
  comm' i j h := by
    have hij : i + 1 = j := h; subst hij
    rw [relAlexanderSpanierRawComplex_d, rawASCochainComplex_d]; ext φ; rfl

/-- Composing the relative raw inclusion with restriction to `P.snd` is zero. -/
@[reassoc (attr := simp)]
theorem relAlexanderSpanierRawInclusion_comp_map (P : TopPair.{w}) :
    relAlexanderSpanierRawInclusion P ≫ rawASCochainComplexMap P.map = 0 := by
  ext n φ; funext x; exact φ.2 x

private def relRawASMapLinear {P P' : TopPair.{w}} (f : P ⟶ P') (n : ℕ) :
    relRawASSubmodule P' n →ₗ[ℤ] relRawASSubmodule P n :=
  ((rawASCochainPullbackLinear (TopPair.Hom.fst f) n).comp
      (relRawASSubmodule P' n).subtype).codRestrict
    (relRawASSubmodule P n) fun φ x ↦ by
      have hcomm : (TopPair.Hom.fst f) ∘ (P.map ∘ x) = P'.map ∘ ((TopPair.Hom.snd f) ∘ x) :=
        funext fun i ↦ (ConcreteCategory.congr_hom f.w (x i)).symm
      change φ.1 ((TopPair.Hom.fst f) ∘ (P.map ∘ x)) = 0; rw [hcomm]; exact φ.2 _

/-- Contravariant cochain map on `relAlexanderSpanierRawComplex` induced by `f : P ⟶ P'`. -/
def relAlexanderSpanierRawComplexMap {P P' : TopPair.{w}} (f : P ⟶ P') :
    relAlexanderSpanierRawComplex P' ⟶ relAlexanderSpanierRawComplex P where
  f n := ModuleCat.ofHom (relRawASMapLinear f n)
  comm' i j h := by
    have hij : i + 1 = j := h; subst hij
    rw [relAlexanderSpanierRawComplex_d, relAlexanderSpanierRawComplex_d]
    ext φ; apply Subtype.ext; funext x; apply ULift.ext
    change rawASCoboundary i (fun y ↦ (φ.1 ((TopPair.Hom.fst f) ∘ y)).down) x =
      rawASCoboundary i (fun y ↦ (φ.1 y).down) ((TopPair.Hom.fst f) ∘ x)
    simp [rawASCoboundary_def, Function.comp_def]

/-- Naturality of the relative raw inclusion with respect to pair maps. -/
@[reassoc]
theorem relAlexanderSpanierRawInclusion_naturality {P P' : TopPair.{w}} (f : P ⟶ P') :
    relAlexanderSpanierRawComplexMap f ≫ relAlexanderSpanierRawInclusion P =
      relAlexanderSpanierRawInclusion P' ≫ rawASCochainComplexMap (TopPair.Hom.fst f) := by
  ext n φ; rfl

/-- Short complex `relAlexanderSpanierRawComplex P ⟶ rawASCochainComplex P.fst ⟶ P.snd`. -/
def relAlexanderSpanierRawShortComplex (P : TopPair.{w}) :
    ShortComplex (CochainComplex (ModuleCat.{w} ℤ) ℕ) :=
  ShortComplex.mk (relAlexanderSpanierRawInclusion P) (rawASCochainComplexMap P.map)
    (relAlexanderSpanierRawInclusion_comp_map P)

/-- Relative simplex-vertex evaluation cochain map for a topological pair `P`. -/
def relAlexanderSpanierToSingularCochainMap (P : TopPair.{w}) :
    relAlexanderSpanierRawComplex P ⟶
      P.singularCochainComplex rawASCochainCoeff.{w} ℤ rawASCochainCoeff.{w} :=
  have := (P.shortExact_singularCochainComplexShortComplex Rw.{w} ℤ Rw.{w}).mono_f
  (P.shortExact_singularCochainComplexShortComplex Rw.{w} ℤ Rw.{w}).exact.lift
    (relAlexanderSpanierRawInclusion P ≫ alexanderSpanierToSingularCochainMap P.fst) (by
      rw [TopPair.singularCochainComplexShortComplex_g_eq, Category.assoc,
        ← alexanderSpanierToSingularCochainMap_naturality,
        relAlexanderSpanierRawInclusion_comp_map_assoc, zero_comp])

/-- Compatibility of `relAlexanderSpanierToSingularCochainMap` with singular short complexes. -/
@[reassoc (attr := simp)]
theorem relAlexanderSpanierToSingularCochainMap_comp_f (P : TopPair.{w}) :
    relAlexanderSpanierToSingularCochainMap P ≫
        (P.singularCochainComplexShortComplex rawASCochainCoeff.{w} ℤ rawASCochainCoeff.{w}).f =
      relAlexanderSpanierRawInclusion P ≫ alexanderSpanierToSingularCochainMap P.fst := by
  have := (P.shortExact_singularCochainComplexShortComplex Rw.{w} ℤ Rw.{w}).mono_f
  exact ShortComplex.Exact.lift_f _ _ _

/-- Short complex morphism from relative raw Alexander–Spanier to singular cochains. -/
def relAlexanderSpanierToSingularShortComplexHom (P : TopPair.{w}) :
    relAlexanderSpanierRawShortComplex P ⟶
      P.singularCochainComplexShortComplex rawASCochainCoeff.{w} ℤ rawASCochainCoeff.{w} where
  τ₁ := relAlexanderSpanierToSingularCochainMap P
  τ₂ := alexanderSpanierToSingularCochainMap P.fst
  τ₃ := alexanderSpanierToSingularCochainMap P.snd
  comm₁₂ := relAlexanderSpanierToSingularCochainMap_comp_f P
  comm₂₃ := (alexanderSpanierToSingularCochainMap_naturality P.map).symm

/-- Naturality of `relAlexanderSpanierToSingularCochainMap` with respect to pair maps. -/
@[reassoc]
theorem relAlexanderSpanierToSingularCochainMap_naturality {P P' : TopPair.{w}} (f : P ⟶ P') :
    relAlexanderSpanierRawComplexMap f ≫ relAlexanderSpanierToSingularCochainMap P =
      relAlexanderSpanierToSingularCochainMap P' ≫
        TopPair.singularCochainComplexMap (R := rawASCochainCoeff.{w})
          (k := ℤ) (M := rawASCochainCoeff.{w}) f := by
  have : Mono (P.singularCochainComplexShortComplex Rw.{w} ℤ Rw.{w}).f :=
    (P.shortExact_singularCochainComplexShortComplex _ _ _).mono_f
  rw [← cancel_mono (P.singularCochainComplexShortComplex Rw.{w} ℤ Rw.{w}).f]
  have hcomm := (TopPair.singularCochainComplexShortComplexMap
    (R := Rw.{w}) (k := ℤ) (M := Rw.{w}) f).comm₁₂
  rw [TopPair.singularCochainComplexShortComplexMap_τ₁,
    TopPair.singularCochainComplexShortComplexMap_τ₂] at hcomm
  rw [Category.assoc, relAlexanderSpanierToSingularCochainMap_comp_f,
    relAlexanderSpanierRawInclusion_naturality_assoc,
      alexanderSpanierToSingularCochainMap_naturality,
    Category.assoc, hcomm, ← Category.assoc, ← relAlexanderSpanierToSingularCochainMap_comp_f,
    Category.assoc]

end RelativeRawBridge

/-! ### 3. Cohomology-Level Comparison via Small Singular Cochains -/

section SmallSingularBridge

open HomologicalComplex

/-- Small singular cochain complex subordinate to `U` with `ULift.{w} ℤ` coefficients. -/
abbrev alexanderSpanierToSingularSmallComplex {X : TopCat.{w}} {ι : Type*} (U : ι → Set X) :
    CochainComplex (ModuleCat.{w} ℤ) ℕ :=
  ((X.smallSingularSubcomplex U : SSet).chainComplex rawASCochainCoeff.{w}).linearYonedaObj
    ℤ rawASCochainCoeff.{w}

private abbrev smallι {X : TopCat.{w}} {ι : Type*} (U : ι → Set X) :=
  SSet.cochainComplexMap (R := Rw.{w}) (k := ℤ) (M := Rw.{w}) (X.smallSingularSubcomplex U).ι

private abbrev smallIso {X : TopCat.{w}} {ι : Type*} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) (n : ℕ) :=
  TauCeti.smallSingularCohomologyIso Rw.{w} ℤ Rw.{w} U hU hcov n

/-- A raw `n`-cochain vanishing on `U`-small tuples maps to `0` on `X.smallSingularSubcomplex U`. -/
theorem alexanderSpanierToSingularCohomology_smallVanish {X : TopCat.{w}} {ι : Type*}
    (U : ι → Set X) {n : ℕ} (φ : (Fin (n + 1) → X) → ℤ)
    (hφ : ∀ i, ∀ x : Fin (n + 1) → X, range x ⊆ U i → φ x = 0) :
    (SSet.cochainComplexMap (R := rawASCochainCoeff.{w}) (k := ℤ)
      (M := rawASCochainCoeff.{w}) (X.smallSingularSubcomplex U).ι).f n
        ((alexanderSpanierToSingularCochainMap X).f n (rawASCochainOfInt X n φ)) = 0 := by
  change (SSet.chainComplexMap (X.smallSingularSubcomplex U).ι Rw.{w}).f n ≫
      vertexEvalHom X n (fun x ↦ ULift.up (φ x)) = 0
  refine SSet.chainComplex_hom_ext fun σ ↦ ?_
  rw [comp_zero, ← Category.assoc, SSet.ι_chainComplexMap_f, ιChainComplex_vertexEvalHom]
  obtain ⟨i, hi⟩ := (TopCat.mem_smallSingularSubcomplex_iff X U σ.1).mp σ.2
  have hrange : range (simplexVertices X σ.1) ⊆ U i := by
    rintro _ ⟨j, rfl⟩; exact hi ⟨StdSimplex.single j, rfl⟩
  change (φ (simplexVertices X σ.1)) • 𝟙 Rw.{w} = 0; rw [hφ i _ hrange, zero_smul]

/-- A raw `n`-cochain with `U`-small-vanishing coboundary restricts to a small singular cocycle. -/
theorem alexanderSpanierToSingularCohomology_smallEval_d_eq_zero {X : TopCat.{w}} {ι : Type*}
    (U : ι → Set X) {n : ℕ} (φ : (Fin (n + 1) → X) → ℤ)
    (hφ : ∀ i, ∀ x : Fin (n + 2) → X, range x ⊆ U i → rawASCoboundary n φ x = 0) :
    (alexanderSpanierToSingularSmallComplex U).d n (n + 1)
      ((SSet.cochainComplexMap (R := rawASCochainCoeff.{w}) (k := ℤ)
        (M := rawASCochainCoeff.{w}) (X.smallSingularSubcomplex U).ι).f n
        ((alexanderSpanierToSingularCochainMap X).f n (rawASCochainOfInt X n φ))) = 0 := by
  rw [Hom.comm_apply (smallι U) n (n + 1), Hom.comm_apply (alexanderSpanierToSingularCochainMap X),
    rawASCochainComplex_d_ofInt]
  exact alexanderSpanierToSingularCohomology_smallVanish U (rawASCoboundary n φ) hφ

private abbrev SmallCobVanish {X : TopCat.{w}} {ι : Type*} (U : ι → Set X) {n : ℕ}
    (φ : (Fin (n + 1) → X) → ℤ) : Prop :=
  ∀ i, ∀ x : Fin (n + 2) → X, range x ⊆ U i → rawASCoboundary n φ x = 0

private def smallEvalCocycle {X : TopCat.{w}} {ι : Type*} (U : ι → Set X) {n : ℕ}
    (φ : (Fin (n + 1) → X) → ℤ) (hφ : SmallCobVanish U φ) :
    (alexanderSpanierToSingularSmallComplex U).cycles n :=
  (alexanderSpanierToSingularSmallComplex U).moduleCatCyclesMk
    ((smallι U).f n ((alexanderSpanierToSingularCochainMap X).f n (rawASCochainOfInt X n φ)))
    (n + 1) (by simp) (alexanderSpanierToSingularCohomology_smallEval_d_eq_zero U φ hφ)

private def smallEvalClass {X : TopCat.{w}} {ι : Type*} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) {n : ℕ}
    (φ : (Fin (n + 1) → X) → ℤ) (hφ : SmallCobVanish U φ) :
    X.singularCohomology Rw.{w} ℤ Rw.{w} n :=
  (smallIso U hU hcov n).inv
    ((alexanderSpanierToSingularSmallComplex U).homologyπ n (smallEvalCocycle U φ hφ))

private lemma smallEvalClass_hom {X : TopCat.{w}} {ι : Type*} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) {n : ℕ}
    (φ : (Fin (n + 1) → X) → ℤ) (hφ : SmallCobVanish U φ) :
    (smallIso U hU hcov n).hom (smallEvalClass U hU hcov φ hφ) =
      (alexanderSpanierToSingularSmallComplex U).homologyπ n (smallEvalCocycle U φ hφ) := by
  dsimp only [smallEvalClass]; rw [← ModuleCat.comp_apply, Iso.inv_hom_id]; rfl

private lemma smallEvalClass_refine {X : TopCat.{w}} {ι κ : Type*}
    (U : ι → Set X) (V : κ → Set X) (r : ι → κ) (hr : ∀ i, U i ⊆ V (r i))
    (hU : ∀ i, IsOpen (U i)) (hcovU : ⋃ i, U i = univ)
    (hV : ∀ j, IsOpen (V j)) (hcovV : ⋃ j, V j = univ) {n : ℕ}
    (φ : (Fin (n + 1) → X) → ℤ) (hφV : SmallCobVanish V φ) :
    smallEvalClass U hU hcovU φ (fun i x hx ↦ hφV (r i) x (hx.trans (hr i))) =
      smallEvalClass V hV hcovV φ hφV := by
  have hmaps : ∀ i, MapsTo (𝟙 X) (U i) (V (r i)) := fun i _ hx ↦ hr i hx
  have hnat := TauCeti.smallSingularCohomologyIso_naturality
    Rw.{w} ℤ Rw.{w} U hU hcovU V (𝟙 X) r hmaps hV hcovV n
  rw [TopCat.singularCohomologyMap_id, Category.id_comp] at hnat
  apply (ModuleCat.mono_iff_injective (smallIso U hU hcovU n).hom).mp inferInstance
  rw [smallEvalClass_hom, hnat, ModuleCat.comp_apply, smallEvalClass_hom,
    moduleCat_homologyMap_homologyπ]
  congr 1; apply (alexanderSpanierToSingularSmallComplex U).moduleCat_iCycles_injective n
  rw [moduleCat_iCycles_cyclesMap_apply]; dsimp only [smallEvalCocycle]
  rw [iCycles_moduleCatCyclesMk, iCycles_moduleCatCyclesMk]; symm
  change ((smallι V ≫ SSet.cochainComplexMap (R := Rw.{w}) (k := ℤ) (M := Rw.{w})
    (X.smallSingularSubcomplexMap U V (𝟙 X) r hmaps)).f n) _ = _
  rw [← SSet.cochainComplexMap_comp, TopCat.smallSingularSubcomplexMap_ι,
    CategoryTheory.Functor.map_id, Category.comp_id]

private lemma smallEvalClass_indep {X : TopCat.{w}} {ι κ : Type*}
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcovU : ⋃ i, U i = univ)
    (V : κ → Set X) (hV : ∀ j, IsOpen (V j)) (hcovV : ⋃ j, V j = univ) {n : ℕ}
    (φ : (Fin (n + 1) → X) → ℤ) (hφU : SmallCobVanish U φ) (hφV : SmallCobVanish V φ) :
    smallEvalClass U hU hcovU φ hφU = smallEvalClass V hV hcovV φ hφV := by
  let W : ι × κ → Set X := fun p ↦ U p.1 ∩ V p.2
  have hW : ∀ p, IsOpen (W p) := fun p ↦ (hU p.1).inter (hV p.2)
  have hcovW : ⋃ p, W p = univ := eq_univ_of_forall fun x ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcovU ▸ mem_univ x)
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcovV ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨(i, j), ⟨hi, hj⟩⟩
  exact (smallEvalClass_refine W U Prod.fst (fun _ ↦ inter_subset_left) hW hcovW hU hcovU φ
    hφU).symm.trans (smallEvalClass_refine W V Prod.snd (fun _ ↦ inter_subset_right)
    hW hcovW hV hcovV φ hφV)

private def rawCocycleToSingular {X : TopCat.{w}} {n : ℕ} (φ : (Fin (n + 1) → X) → ℤ)
    (hloc : IsLocallyZeroASCochain (n + 1) (rawASCoboundary n φ)) :
    X.singularCohomology Rw.{w} ℤ Rw.{w} n :=
  smallEvalClass (Subtype.val : hloc.choose → Set X) (fun j ↦ hloc.choose_spec.1 j.1 j.2)
    (by rw [← sUnion_eq_iUnion]; exact hloc.choose_spec.2.1) φ
    (fun j x hx ↦ hloc.choose_spec.2.2 j.1 j.2 x hx)

private lemma rawCocycleToSingular_eq {X : TopCat.{w}} {n : ℕ} (φ : (Fin (n + 1) → X) → ℤ)
    (hloc : IsLocallyZeroASCochain (n + 1) (rawASCoboundary n φ))
    {ι : Type*} (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ)
    (hdφ : SmallCobVanish U φ) :
    rawCocycleToSingular φ hloc = smallEvalClass U hU hcov φ hdφ :=
  smallEvalClass_indep _ _ _ U hU hcov φ _ hdφ

private lemma rawCocycleToSingular_of_locallyZero {X : TopCat.{w}} {n : ℕ}
    (φ : (Fin (n + 1) → X) → ℤ) (hφ : IsLocallyZeroASCochain n φ) :
    rawCocycleToSingular φ hφ.rawASCoboundary = 0 := by
  obtain ⟨𝒰, h𝒰o, h𝒰cov, h𝒰z⟩ := hφ
  let V : 𝒰 → Set X := Subtype.val
  have hdV : SmallCobVanish V φ := fun j x hx ↦ Finset.sum_eq_zero fun i _ ↦ by
    rw [h𝒰z j.1 j.2 (x ∘ i.succAbove) (by rintro _ ⟨t, rfl⟩; exact hx ⟨i.succAbove t, rfl⟩),
      mul_zero]
  rw [rawCocycleToSingular_eq φ _ V (fun j ↦ h𝒰o j.1 j.2) (by rwa [← sUnion_eq_iUnion]) hdV]
  have hcyc0 : smallEvalCocycle V φ hdV = 0 := by
    apply (alexanderSpanierToSingularSmallComplex V).moduleCat_iCycles_injective n
    rw [map_zero]; dsimp only [smallEvalCocycle]; rw [iCycles_moduleCatCyclesMk]
    exact alexanderSpanierToSingularCohomology_smallVanish V φ (fun j x hx ↦ h𝒰z j.1 j.2 x hx)
  simp [smallEvalClass, hcyc0]

private lemma rawCocycleToSingular_add {X : TopCat.{w}} {n : ℕ} {φ₁ φ₂ : (Fin (n + 1) → X) → ℤ}
    (h₁ : IsLocallyZeroASCochain (n + 1) (rawASCoboundary n φ₁))
    (h₂ : IsLocallyZeroASCochain (n + 1) (rawASCoboundary n φ₂))
    (h₁₂ : IsLocallyZeroASCochain (n + 1) (rawASCoboundary n (φ₁ + φ₂))) :
    rawCocycleToSingular (φ₁ + φ₂) h₁₂ =
      rawCocycleToSingular φ₁ h₁ + rawCocycleToSingular φ₂ h₂ := by
  have ⟨𝒰₁, h1o, h1cov, h1z⟩ := h₁; have ⟨𝒰₂, h2o, h2cov, h2z⟩ := h₂
  let W : 𝒰₁ × 𝒰₂ → Set X := fun p ↦ p.1.1 ∩ p.2.1
  have hW : ∀ p, IsOpen (W p) := fun p ↦ (h1o p.1.1 p.1.2).inter (h2o p.2.1 p.2.2)
  have hcovW : ⋃ p, W p = univ := eq_univ_of_forall fun x ↦ by
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp (h1cov ▸ mem_univ x)
    obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp (h2cov ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨(⟨A, hA⟩, ⟨B, hB⟩), ⟨hxA, hxB⟩⟩
  have h1W : SmallCobVanish W φ₁ := fun p x hx ↦ h1z p.1.1 p.1.2 x (hx.trans inter_subset_left)
  have h2W : SmallCobVanish W φ₂ := fun p x hx ↦ h2z p.2.1 p.2.2 x (hx.trans inter_subset_right)
  have h12W : SmallCobVanish W (φ₁ + φ₂) := fun p x hx ↦ by
    have hadd := congrFun (map_add (rawASCoboundaryHom X n) φ₁ φ₂) x
    change rawASCoboundary n (φ₁ + φ₂) x = rawASCoboundary n φ₁ x + rawASCoboundary n φ₂ x at hadd
    rw [hadd, h1W p x hx, h2W p x hx, add_zero]
  rw [rawCocycleToSingular_eq (φ₁ + φ₂) h₁₂ W hW hcovW h12W,
    rawCocycleToSingular_eq φ₁ h₁ W hW hcovW h1W, rawCocycleToSingular_eq φ₂ h₂ W hW hcovW h2W]
  have hcyc : smallEvalCocycle W (φ₁ + φ₂) h12W =
      smallEvalCocycle W φ₁ h1W + smallEvalCocycle W φ₂ h2W := by
    apply (alexanderSpanierToSingularSmallComplex W).moduleCat_iCycles_injective n
    rw [map_add]; dsimp only [smallEvalCocycle]
    rw [iCycles_moduleCatCyclesMk, iCycles_moduleCatCyclesMk, iCycles_moduleCatCyclesMk,
      map_add, map_add, map_add]
  simp only [smallEvalClass, hcyc, map_add]

private lemma rawCocycleToSingular_congr {X : TopCat.{w}} {n : ℕ} {φ ψ : (Fin (n + 1) → X) → ℤ}
    (hφ : IsLocallyZeroASCochain (n + 1) (rawASCoboundary n φ))
    (hψ : IsLocallyZeroASCochain (n + 1) (rawASCoboundary n ψ))
    (heq : asCochainMk φ = asCochainMk ψ) :
    rawCocycleToSingular φ hφ = rawCocycleToSingular ψ hψ := by
  have hdiff : IsLocallyZeroASCochain n (φ - ψ) := by
    rw [← asCochainMk_eq_zero_iff, map_sub, heq, sub_self]
  have hsum : φ = ψ + (φ - ψ) := by abel
  have hsum_loc : IsLocallyZeroASCochain (n + 1) (rawASCoboundary n (ψ + (φ - ψ))) := hsum ▸ hφ
  have hrew : rawCocycleToSingular φ hφ = rawCocycleToSingular (ψ + (φ - ψ)) hsum_loc := by
    revert hsum_loc; rw [← hsum]; intro _; rfl
  rw [hrew, rawCocycleToSingular_add hψ hdiff.rawASCoboundary hsum_loc,
    rawCocycleToSingular_of_locallyZero (φ - ψ) hdiff, add_zero]

private lemma rawCocycleToSingular_coboundary {X : TopCat.{w}} {k : ℕ} (ψ : (Fin (k + 1) → X) → ℤ)
    (hd : IsLocallyZeroASCochain (k + 2) (rawASCoboundary (k + 1) (rawASCoboundary k ψ))) :
    rawCocycleToSingular (rawASCoboundary k ψ) hd = 0 := by
  let U : Unit → Set X := fun _ ↦ univ
  have hdU : SmallCobVanish U (rawASCoboundary k ψ) := fun _ x _ ↦ by
    rw [rawASCoboundary_comp_rawASCoboundary]; rfl
  rw [rawCocycleToSingular_eq _ hd U (fun _ ↦ isOpen_univ) (iUnion_const univ) hdU]
  have hπ0 : (alexanderSpanierToSingularSmallComplex U).homologyπ (k + 1)
      (smallEvalCocycle U (rawASCoboundary k ψ) hdU) = 0 := by
    rw [(alexanderSpanierToSingularSmallComplex U).moduleCat_homologyπ_eq_zero_iff (m := k)
      (by simp)]
    refine ⟨(smallι U).f k ((alexanderSpanierToSingularCochainMap X).f k
      (rawASCochainOfInt X k ψ)), ?_⟩
    apply (alexanderSpanierToSingularSmallComplex U).moduleCat_iCycles_injective (k + 1)
    rw [moduleCat_iCycles_toCycles_apply]; dsimp only [smallEvalCocycle]
    rw [iCycles_moduleCatCyclesMk, Hom.comm_apply (smallι U),
      Hom.comm_apply (alexanderSpanierToSingularCochainMap X), rawASCochainComplex_d_ofInt]
  simp [smallEvalClass, hπ0]

private lemma isLocallyZero_cob_of_mk {Z : Type u} [TopologicalSpace Z] {n : ℕ}
    (c : asCocycleSubgroup Z n) {φ : (Fin (n + 1) → Z) → ℤ} (h : asCochainMk φ = c.1) :
    IsLocallyZeroASCochain (n + 1) (rawASCoboundary n φ) := by
  rw [← asCochainMk_eq_zero_iff, ← asCoboundary_asCochainMk, h]; exact c.2

private def asCocycleToSingularHom (X : TopCat.{w}) (n : ℕ) :
    asCocycleSubgroup X n →+ X.singularCohomology Rw.{w} ℤ Rw.{w} n where
  toFun c :=
    let h := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup X n) c.1
    rawCocycleToSingular h.choose (isLocallyZero_cob_of_mk c h.choose_spec)
  map_zero' := by
    have h := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup X n)
      (0 : asCocycleSubgroup X n).1
    have h0 : IsLocallyZeroASCochain n h.choose := by
      rw [← asCochainMk_eq_zero_iff]; exact h.choose_spec
    exact (rawCocycleToSingular_congr _ h0.rawASCoboundary rfl).trans
      (rawCocycleToSingular_of_locallyZero h.choose h0)
  map_add' c₁ c₂ := by
    let h12 := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup X n) (c₁ + c₂).1
    let h1 := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup X n) c₁.1
    let h2 := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup X n) c₂.1
    have hd1 := isLocallyZero_cob_of_mk c₁ h1.choose_spec
    have hd2 := isLocallyZero_cob_of_mk c₂ h2.choose_spec
    have hdsum : IsLocallyZeroASCochain (n + 1) (rawASCoboundary n (h1.choose + h2.choose)) := by
      rw [show rawASCoboundary n (h1.choose + h2.choose) =
        rawASCoboundary n h1.choose + rawASCoboundary n h2.choose from
        map_add (rawASCoboundaryHom X n) _ _]; exact hd1.add hd2
    have heq : asCochainMk h12.choose = asCochainMk (h1.choose + h2.choose) := by
      rw [map_add, show asCochainMk h1.choose = c₁.1 from h1.choose_spec,
        show asCochainMk h2.choose = c₂.1 from h2.choose_spec]; exact h12.choose_spec
    exact (rawCocycleToSingular_congr _ hdsum heq).trans (rawCocycleToSingular_add hd1 hd2 hdsum)

/-- Canonical comparison homomorphism from Alexander–Spanier to singular cohomology. -/
def alexanderSpanierToSingularCohomology (X : TopCat.{w}) (n : ℕ) :
    ASCohomology X n →+
      X.singularCohomology rawASCochainCoeff.{w} ℤ rawASCochainCoeff.{w} n :=
  QuotientAddGroup.lift (asCoboundarySubgroup X n) (asCocycleToSingularHom X n) (by
    cases n with
    | zero => intro c hc; rw [mem_asCoboundarySubgroup_zero_iff] at hc; subst hc; exact map_zero _
    | succ k =>
      intro c hc; rw [mem_asCoboundarySubgroup_succ_iff] at hc; obtain ⟨b, hb⟩ := hc
      obtain ⟨ψ, rfl⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup X k) b
      change asCoboundary X k (asCochainMk ψ) = c.1 at hb
      have hhd : IsLocallyZeroASCochain (k + 2) (rawASCoboundary (k + 1) (rawASCoboundary k ψ)) :=
        by rw [rawASCoboundary_comp_rawASCoboundary]; exact isLocallyZeroASCochain_zero _
      have h := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup X (k + 1)) c.1
      exact (rawCocycleToSingular_congr _ hhd
          (h.choose_spec.trans (hb.symm.trans (asCoboundary_asCochainMk k ψ)))).trans
        (rawCocycleToSingular_coboundary ψ hhd))

/-- Characterization of `alexanderSpanierToSingularCohomology` via small singular cohomology. -/
theorem alexanderSpanierToSingularCohomology_apply_smallIso {X : TopCat.{w}} {n : ℕ}
    (c : asCocycleSubgroup X n) (φ : (Fin (n + 1) → X) → ℤ) (hcφ : asCochainMk φ = c.1)
    {ι : Type*} (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ)
    (hdφ : ∀ i, ∀ x : Fin (n + 2) → X, range x ⊆ U i → rawASCoboundary n φ x = 0) :
    (TauCeti.smallSingularCohomologyIso rawASCochainCoeff.{w} ℤ
      rawASCochainCoeff.{w} U hU hcov n).hom
      (alexanderSpanierToSingularCohomology X n
        (QuotientAddGroup.mk' (asCoboundarySubgroup X n) c)) =
      (alexanderSpanierToSingularSmallComplex U).homologyπ n
        ((alexanderSpanierToSingularSmallComplex U).moduleCatCyclesMk
          ((SSet.cochainComplexMap (R := rawASCochainCoeff.{w}) (k := ℤ)
            (M := rawASCochainCoeff.{w}) (X.smallSingularSubcomplex U).ι).f n
            ((alexanderSpanierToSingularCochainMap X).f n (rawASCochainOfInt X n φ)))
          (n + 1) (by simp)
          (alexanderSpanierToSingularCohomology_smallEval_d_eq_zero U φ hdφ)) := by
  have hd := isLocallyZero_cob_of_mk c hcφ
  have h := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup X n) c.1
  have heq : asCocycleToSingularHom X n c = smallEvalClass U hU hcov φ hdφ :=
    (rawCocycleToSingular_congr _ hd (h.choose_spec.trans hcφ.symm)).trans
      (rawCocycleToSingular_eq φ hd U hU hcov hdφ)
  change (smallIso U hU hcov n).hom (asCocycleToSingularHom X n c) = _
  rw [heq]; exact smallEvalClass_hom U hU hcov φ hdφ

/-- Naturality of `alexanderSpanierToSingularCohomology` with respect to continuous maps. -/
theorem alexanderSpanierToSingularCohomology_naturality {X Y : TopCat.{w}} (f : X ⟶ Y)
    (n : ℕ) (x : ASCohomology Y n) :
    TopCat.singularCohomologyMap (R := rawASCochainCoeff.{w}) (k := ℤ)
      (M := rawASCochainCoeff.{w}) f n (alexanderSpanierToSingularCohomology Y n x) =
      alexanderSpanierToSingularCohomology X n (asCohomologyMap f.hom n x) := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (asCoboundarySubgroup Y n) x
  obtain ⟨φ, hcφ⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup Y n) c.1
  obtain ⟨𝒱, h𝒱o, h𝒱cov, h𝒱z⟩ := isLocallyZero_cob_of_mk c hcφ
  let V : 𝒱 → Set Y := Subtype.val; let U : 𝒱 → Set X := fun j ↦ f ⁻¹' V j
  have hV : ∀ j, IsOpen (V j) := fun j ↦ h𝒱o j.1 j.2
  have hcovV : ⋃ j, V j = univ := by rw [← sUnion_eq_iUnion]; exact h𝒱cov
  have hU : ∀ j, IsOpen (U j) := fun j ↦ (hV j).preimage f.hom.continuous
  have hcovU : ⋃ j, U j = univ := by rw [← preimage_iUnion, hcovV, preimage_univ]
  have hdV : SmallCobVanish V φ := fun j y hy ↦ h𝒱z j.1 j.2 y hy
  have hdU : SmallCobVanish U (fun z ↦ φ (f ∘ z)) := fun j y hy ↦ by
    rw [show rawASCoboundary n (fun z ↦ φ (f ∘ z)) y = rawASCoboundary n φ (f ∘ y) by
      simp [rawASCoboundary_def, Function.comp_def]]
    exact hdV j (f ∘ y) (by rintro _ ⟨i, rfl⟩; exact hy ⟨i, rfl⟩)
  have hmaps : ∀ j, MapsTo f (U j) (V j) := fun _ _ hx ↦ hx
  apply (ModuleCat.mono_iff_injective (smallIso U hU hcovU n).hom).mp inferInstance
  have hnat := TauCeti.smallSingularCohomologyIso_naturality
    Rw.{w} ℤ Rw.{w} U hU hcovU V f id hmaps hV hcovV n
  have hcf : asCochainMk (fun z ↦ φ (f ∘ z)) = asCochainMap f.hom n c.1 := by rw [← hcφ]; rfl
  rw [← ModuleCat.comp_apply, hnat, ModuleCat.comp_apply,
    alexanderSpanierToSingularCohomology_apply_smallIso c φ hcφ V hV hcovV hdV, asCohomologyMap_mk,
    alexanderSpanierToSingularCohomology_apply_smallIso _ (fun z ↦ φ (f ∘ z)) hcf U hU hcovU hdU,
    moduleCat_homologyMap_homologyπ]
  congr 1; apply (alexanderSpanierToSingularSmallComplex U).moduleCat_iCycles_injective n
  rw [moduleCat_iCycles_cyclesMap_apply, iCycles_moduleCatCyclesMk, iCycles_moduleCatCyclesMk]
  change ((alexanderSpanierToSingularCochainMap Y ≫ smallι V ≫
    SSet.cochainComplexMap (R := Rw.{w}) (k := ℤ) (M := Rw.{w})
      (X.smallSingularSubcomplexMap U V f id hmaps)).f n) (rawASCochainOfInt Y n φ) =
    ((rawASCochainComplexMap f ≫ alexanderSpanierToSingularCochainMap X ≫ smallι U).f n)
      (rawASCochainOfInt Y n φ)
  rw [← SSet.cochainComplexMap_comp, TopCat.smallSingularSubcomplexMap_ι,
    SSet.cochainComplexMap_comp, ← Category.assoc,
    ← alexanderSpanierToSingularCochainMap_naturality f]; rfl

/-- Identity compatibility of `alexanderSpanierToSingularCohomology`. -/
theorem alexanderSpanierToSingularCohomology_id (X : TopCat.{w}) (n : ℕ) (x : ASCohomology X n) :
    alexanderSpanierToSingularCohomology X n (asCohomologyMap (ContinuousMap.id X) n x) =
      alexanderSpanierToSingularCohomology X n x := by rw [asCohomologyMap_id]; rfl

end SmallSingularBridge

/-! ### 4. Degree-Zero Isomorphism onto Locally Constant Functions -/

section DegreeZero

open HomologicalComplex

/-- In degree zero, the subgroup of locally zero raw Alexander–Spanier cochains is trivial. -/
@[simp]
theorem alexanderSpanier_locallyZeroSubgroup_zero_eq_bot (Z : Type u) [TopologicalSpace Z] :
    asLocallyZeroSubgroup Z 0 = ⊥ := by
  rw [AddSubgroup.eq_bot_iff_forall]; intro φ hφ
  rw [mem_asLocallyZeroSubgroup_iff, isLocallyZeroASCochain_iff_forall] at hφ
  ext x; obtain ⟨V, _, hxV, hVz⟩ := hφ (x 0)
  exact hVz x (by rintro _ ⟨i, rfl⟩; fin_cases i; exact hxV)

/-- A raw `0`-cochain has locally zero coboundary iff `z ↦ φ (fun _ ↦ z)` is locally constant. -/
theorem alexanderSpanier_isLocallyZero_rawASCoboundary_zero_iff {Z : Type u} [TopologicalSpace Z]
    (φ : (Fin 1 → Z) → ℤ) :
    IsLocallyZeroASCochain 1 (rawASCoboundary 0 φ) ↔ IsLocallyConstant (fun z ↦ φ (fun _ ↦ z)) := by
  have hraw : ∀ x : Fin 2 → Z,
      rawASCoboundary 0 φ x = φ (fun _ ↦ x 1) - φ (fun _ ↦ x 0) := fun x ↦ by
    rw [rawASCoboundary_def, Fin.sum_univ_two]
    have h0 : x ∘ (0 : Fin 2).succAbove = fun _ ↦ x 1 := by ext i; fin_cases i; rfl
    have h1 : x ∘ (1 : Fin 2).succAbove = fun _ ↦ x 0 := by ext i; fin_cases i; rfl
    rw [h0, h1]; simp [sub_eq_add_neg]
  rw [isLocallyZeroASCochain_iff_forall, IsLocallyConstant.iff_eventually_eq]
  refine ⟨fun h z ↦ ?_, fun h z ↦ ?_⟩
  · obtain ⟨V, hVo, hzV, hVz⟩ := h z
    refine Filter.eventually_of_mem (hVo.mem_nhds hzV) fun y hy ↦ sub_eq_zero.mp ?_
    have h0 := hVz ![z, y] (by rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption)
    rwa [hraw] at h0
  · obtain ⟨V, hVmem, hVo, hVeq⟩ := mem_nhds_iff.mp (h z)
    exact ⟨V, hVo, hVeq, fun x hx ↦ by rw [hraw, hVmem (hx ⟨1, rfl⟩), hVmem (hx ⟨0, rfl⟩),
      sub_self]⟩

private def locallyConstantToASCohomologyZero (Z : Type u) [TopologicalSpace Z] :
    LocallyConstant Z ℤ →+ ASCohomology Z 0 where
  toFun g := QuotientAddGroup.mk' (asCoboundarySubgroup Z 0)
    ⟨asCochainMk (fun x : Fin 1 → Z ↦ g (x 0)), by
      rw [mem_asCocycleSubgroup_iff, asCoboundary_asCochainMk, asCochainMk_eq_zero_iff,
        alexanderSpanier_isLocallyZero_rawASCoboundary_zero_iff]
      exact g.isLocallyConstant⟩
  map_zero' := by rw [← map_zero (QuotientAddGroup.mk' (asCoboundarySubgroup Z 0))]; rfl
  map_add' _ _ := by rw [← map_add]; rfl

private lemma locallyConstantToASCohomologyZero_bijective (Z : Type u) [TopologicalSpace Z] :
    Function.Bijective (locallyConstantToASCohomologyZero Z) := by
  refine ⟨fun g₁ g₂ h ↦ ?_, fun y ↦ ?_⟩
  · have hdiff := QuotientAddGroup.eq_iff_sub_mem.mp h
    rw [mem_asCoboundarySubgroup_zero_iff, sub_eq_zero] at hdiff
    have hmk : asCochainMk (fun x : Fin 1 → Z ↦ g₁ (x 0)) =
        asCochainMk (fun x : Fin 1 → Z ↦ g₂ (x 0)) := congrArg Subtype.val hdiff
    rw [← sub_eq_zero, ← map_sub, asCochainMk_eq_zero_iff, ← mem_asLocallyZeroSubgroup_iff,
      alexanderSpanier_locallyZeroSubgroup_zero_eq_bot, AddSubgroup.mem_bot] at hmk
    ext z; exact sub_eq_zero.mp (congrFun hmk (fun _ ↦ z))
  · obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (asCoboundarySubgroup Z 0) y
    obtain ⟨φ, hcφ⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup Z 0) c.1
    change asCochainMk φ = c.1 at hcφ
    refine ⟨⟨fun z ↦ φ (fun _ ↦ z),
      (alexanderSpanier_isLocallyZero_rawASCoboundary_zero_iff φ).mp
        (isLocallyZero_cob_of_mk c hcφ)⟩, ?_⟩
    dsimp only [locallyConstantToASCohomologyZero, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    congr 1; apply Subtype.ext; rw [← hcφ]
    exact congrArg asCochainMk (by ext x; exact congrArg φ (by ext i; fin_cases i; rfl))

/-- Canonical additive equivalence `ASCohomology Z 0 ≃+ LocallyConstant Z ℤ`. -/
def alexanderSpanierDegreeZeroEquiv (Z : Type u) [TopologicalSpace Z] :
    ASCohomology Z 0 ≃+ LocallyConstant Z ℤ :=
  (AddEquiv.ofBijective (locallyConstantToASCohomologyZero Z)
    (locallyConstantToASCohomologyZero_bijective Z)).symm

/-- Inverse evaluation of `alexanderSpanierDegreeZeroEquiv`. -/
theorem alexanderSpanier_degreeZero_eq_locallyConstant_symm_apply
    (Z : Type u) [TopologicalSpace Z] (g : LocallyConstant Z ℤ) :
    (alexanderSpanierDegreeZeroEquiv Z).symm g =
      QuotientAddGroup.mk' (asCoboundarySubgroup Z 0)
        ⟨asCochainMk (fun x : Fin 1 → Z ↦ g (x 0)), by
          rw [mem_asCocycleSubgroup_iff, asCoboundary_asCochainMk, asCochainMk_eq_zero_iff,
            alexanderSpanier_isLocallyZero_rawASCoboundary_zero_iff]
          exact g.isLocallyConstant⟩ := (rfl)

/-- Forward evaluation of `alexanderSpanierDegreeZeroEquiv` on a `0`-cocycle. -/
theorem alexanderSpanier_degreeZero_eq_locallyConstant_mk
    {Z : Type u} [TopologicalSpace Z] (φ : (Fin 1 → Z) → ℤ)
    (hφ : asCochainMk φ ∈ asCocycleSubgroup Z 0) (z : Z) :
    alexanderSpanierDegreeZeroEquiv Z
        (QuotientAddGroup.mk' (asCoboundarySubgroup Z 0) ⟨asCochainMk φ, hφ⟩) z =
      φ (fun _ ↦ z) := by
  have hloc : IsLocallyZeroASCochain 1 (rawASCoboundary 0 φ) := by
    rwa [mem_asCocycleSubgroup_iff, asCoboundary_asCochainMk, asCochainMk_eq_zero_iff] at hφ
  let g : LocallyConstant Z ℤ :=
    ⟨fun w ↦ φ (fun _ ↦ w), (alexanderSpanier_isLocallyZero_rawASCoboundary_zero_iff φ).mp hloc⟩
  have hsymm : (alexanderSpanierDegreeZeroEquiv Z).symm g =
      QuotientAddGroup.mk' (asCoboundarySubgroup Z 0) ⟨asCochainMk φ, hφ⟩ := by
    rw [alexanderSpanier_degreeZero_eq_locallyConstant_symm_apply]; congr 1; apply Subtype.ext
    exact congrArg asCochainMk (by ext x; exact congrArg φ (by ext i; fin_cases i; rfl))
  rw [← hsymm, AddEquiv.apply_symm_apply]; rfl

/-- Naturality of `alexanderSpanierDegreeZeroEquiv` under continuous maps. -/
theorem alexanderSpanier_degreeZero_eq_locallyConstant_naturality
    {Z' : Type v} {Z : Type u} [TopologicalSpace Z'] [TopologicalSpace Z]
    (f : C(Z', Z)) (x : ASCohomology Z 0) :
    alexanderSpanierDegreeZeroEquiv Z' (asCohomologyMap f 0 x) =
      (alexanderSpanierDegreeZeroEquiv Z x).comap f := by
  obtain ⟨g, rfl⟩ := (alexanderSpanierDegreeZeroEquiv Z).symm.surjective x
  rw [AddEquiv.apply_symm_apply]
  apply (alexanderSpanierDegreeZeroEquiv Z').symm.injective
  rw [AddEquiv.symm_apply_apply, alexanderSpanier_degreeZero_eq_locallyConstant_symm_apply,
    alexanderSpanier_degreeZero_eq_locallyConstant_symm_apply, asCohomologyMap_mk]; rfl

/-- Compatibility of `alexanderSpanierDegreeZeroEquiv` with `asCohomologyZeroAug`. -/
theorem alexanderSpanier_degreeZero_eq_locallyConstant_zeroAug
    (Z : Type u) [TopologicalSpace Z] (n : ℤ) :
    alexanderSpanierDegreeZeroEquiv Z (asCohomologyZeroAug Z n) =
      LocallyConstant.const Z n := by
  ext z; rw [asCohomologyZeroAug_apply, alexanderSpanier_degreeZero_eq_locallyConstant_mk]; rfl

private def locallyConstantToSingularCocycle (X : TopCat.{w}) (g : LocallyConstant X ℤ) :
    (X.singularCochainComplex Rw.{w} ℤ Rw.{w}).cycles 0 :=
  (X.singularCochainComplex Rw.{w} ℤ Rw.{w}).moduleCatCyclesMk
    ((alexanderSpanierToSingularCochainMap X).f 0
      (rawASCochainOfInt X 0 (fun x : Fin 1 → X ↦ g (x 0))))
    1 (by simp) (by
      rw [Hom.comm_apply (alexanderSpanierToSingularCochainMap X) 0 1, rawASCochainComplex_d_ofInt]
      change vertexEvalHom X 1
        (fun x ↦ ULift.up (rawASCoboundary 0 (fun y : Fin 1 → X ↦ g (y 0)) x)) = 0
      refine SSet.chainComplex_hom_ext fun σ ↦ ?_
      rw [comp_zero, ιChainComplex_vertexEvalHom]
      have hraw : rawASCoboundary 0 (fun x : Fin 1 → X ↦ g (x 0)) (simplexVertices X σ) = 0 := by
        rw [rawASCoboundary_def, Fin.sum_univ_two]
        have heq := (g.isLocallyConstant.comp_continuous
            (X.toSSetObjEquiv (.op ⦋1⦌) σ).continuous).apply_eq_of_isPreconnected
          isPreconnected_univ (mem_univ (StdSimplex.single (R := ℝ) (1 : Fin 2)))
          (mem_univ (StdSimplex.single (R := ℝ) (0 : Fin 2)))
        change g (X.toSSetObjEquiv (.op ⦋1⦌) σ (StdSimplex.single 1)) =
          g (X.toSSetObjEquiv (.op ⦋1⦌) σ (StdSimplex.single 0)) at heq
        simp [simplexVertices, heq]
      change (rawASCoboundary 0 (fun x : Fin 1 → X ↦ g (x 0)) (simplexVertices X σ)) • 𝟙 Rw.{w} = 0
      rw [hraw, zero_smul])

/-- Degree-zero evaluation of `alexanderSpanierToSingularCohomology` on `0`-simplices. -/
theorem alexanderSpanierToSingularCohomology_zero_eval (X : TopCat.{w}) (c : ASCohomology X 0) :
    ∃ z : (X.singularCochainComplex rawASCochainCoeff.{w} ℤ rawASCochainCoeff.{w}).cycles 0,
      (X.singularCochainComplex rawASCochainCoeff.{w} ℤ rawASCochainCoeff.{w}).homologyπ 0 z =
        alexanderSpanierToSingularCohomology X 0 c ∧
      ∀ σ : (TopCat.toSSet.obj X) _⦋0⦌,
        (TopCat.toSSet.obj X).ιChainComplex (R := rawASCochainCoeff.{w}) σ ≫
            (X.singularCochainComplex rawASCochainCoeff.{w} ℤ rawASCochainCoeff.{w}).iCycles 0 z =
          (alexanderSpanierDegreeZeroEquiv X c (TopCat.toSSetObj₀Equiv σ)) •
            𝟙 rawASCochainCoeff.{w} := by
  obtain ⟨g, rfl⟩ := (alexanderSpanierDegreeZeroEquiv X).symm.surjective c
  refine ⟨locallyConstantToSingularCocycle X g, ?_, fun σ ↦ ?_⟩
  · obtain ⟨𝒰, h𝒰o, h𝒰cov, h𝒰z⟩ := (alexanderSpanier_isLocallyZero_rawASCoboundary_zero_iff
      (fun x : Fin 1 → X ↦ g (x 0))).mpr g.isLocallyConstant
    let U : 𝒰 → Set X := Subtype.val
    have hU : ∀ j, IsOpen (U j) := fun j ↦ h𝒰o j.1 j.2
    have hcov : ⋃ j, U j = univ := by rw [← sUnion_eq_iUnion]; exact h𝒰cov
    apply (ModuleCat.mono_iff_injective (smallIso U hU hcov 0).hom).mp inferInstance
    rw [alexanderSpanier_degreeZero_eq_locallyConstant_symm_apply,
      alexanderSpanierToSingularCohomology_apply_smallIso _ _ rfl U hU hcov
        (fun j x hx ↦ h𝒰z j.1 j.2 x hx),
      TauCeti.smallSingularCohomologyIso_hom, moduleCat_homologyMap_homologyπ]
    congr 1; apply (alexanderSpanierToSingularSmallComplex U).moduleCat_iCycles_injective 0
    rw [moduleCat_iCycles_cyclesMap_apply]; dsimp only [locallyConstantToSingularCocycle]
    rw [iCycles_moduleCatCyclesMk, iCycles_moduleCatCyclesMk]
  · rw [AddEquiv.apply_symm_apply]; dsimp only [locallyConstantToSingularCocycle]
    rw [iCycles_moduleCatCyclesMk, alexanderSpanierToSingularCochainMap_ιChainComplex,
      rawASCochainOfInt_apply]
    dsimp only; rw [Subsingleton.elim (StdSimplex.single (R := ℝ) (0 : Fin 1)) default]; rfl

/-- Degree-zero compatibility of `alexanderSpanierToSingularCohomology` with coaugmentation. -/
theorem alexanderSpanierToSingularCohomology_zero_zeroAug (X : TopCat.{w}) (n : ℤ) :
    alexanderSpanierToSingularCohomology X 0 (asCohomologyZeroAug X n) =
      (X.singularCochainComplex rawASCochainCoeff.{w} ℤ rawASCochainCoeff.{w}).homologyπ 0
        (X.constSingularCocycle (R := rawASCochainCoeff.{w})
          (M := rawASCochainCoeff.{w}) ℤ (n • 𝟙 rawASCochainCoeff.{w})) := by
  obtain ⟨z, hzπ, hzeval⟩ :=
    alexanderSpanierToSingularCohomology_zero_eval X (asCohomologyZeroAug X n)
  rw [← hzπ]; congr 1
  apply (X.singularCochainComplex Rw.{w} ℤ Rw.{w}).moduleCat_iCycles_injective 0
  rw [TopCat.iCycles_constSingularCocycle]
  exact SSet.chainComplex_hom_ext fun σ ↦ by
    rw [hzeval σ, alexanderSpanier_degreeZero_eq_locallyConstant_zeroAug,
      LocallyConstant.coe_const, Function.const_apply, SSet.ιChainComplex_constCochain]

end DegreeZero

/-! ### 5. Functorial Homotopy Compatibility -/

section HomotopyCompatibility

private def rawASPrismULiftLinear {X Y : TopCat.{w}} (f g : X ⟶ Y) (k : ℕ) :
    ((Fin (k + 2) → Y) → ULift.{w} ℤ) →ₗ[ℤ] ((Fin (k + 1) → X) → ULift.{w} ℤ) where
  toFun φ x := ULift.up (rawASPrism k (⇑f) (⇑g) (fun y ↦ (φ y).down) x)
  map_add' φ ψ := funext fun x ↦ ULift.ext <| by
    change ∑ p : Fin (k + 1), (-1 : ℤ) ^ (p : ℕ) * ((φ _).down + (ψ _).down) =
      (∑ p : Fin (k + 1), (-1 : ℤ) ^ (p : ℕ) * (φ _).down) +
      (∑ p : Fin (k + 1), (-1 : ℤ) ^ (p : ℕ) * (ψ _).down)
    simp only [mul_add, Finset.sum_add_distrib]
  map_smul' r φ := funext fun x ↦ ULift.ext <| by
    change ∑ p : Fin (k + 1), (-1 : ℤ) ^ (p : ℕ) * (r * (φ _).down) =
      r * ∑ p : Fin (k + 1), (-1 : ℤ) ^ (p : ℕ) * (φ _).down
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Cochain homotopy from `rawASCochainComplexMap g` to `rawASCochainComplexMap f` via prisms. -/
def rawASCochainComplexPrismHomotopy {X Y : TopCat.{w}} (f g : X ⟶ Y) :
    _root_.Homotopy (rawASCochainComplexMap g) (rawASCochainComplexMap f) where
  hom i j :=
    if h : j + 1 = i then eqToHom (by subst h; rfl) ≫ ModuleCat.ofHom (rawASPrismULiftLinear f g j)
    else 0
  zero i j h := by have h' : ¬ j + 1 = i := h; simp [h']
  comm i := by
    cases i with
    | zero =>
      rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel 0 1 by simp), prevD_eq_zero _ 0 (by simp),
        rawASCochainComplex_d]
      refine ModuleCat.hom_ext (LinearMap.ext fun φ ↦ funext fun x ↦ ULift.ext ?_)
      change (φ (g ∘ x)).down =
        rawASPrism 0 (⇑f) (⇑g) (rawASCoboundary 0 (fun y ↦ (φ y).down)) x + 0 + (φ (f ∘ x)).down
      rw [rawASPrism_zero_rawASCoboundary]; ring
    | succ k =>
      rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel (k + 1) (k + 2) by simp),
        prevD_eq _ (show (ComplexShape.up ℕ).Rel k (k + 1) by simp),
        rawASCochainComplex_d, rawASCochainComplex_d]
      simp only [↓reduceDIte]
      refine ModuleCat.hom_ext (LinearMap.ext fun φ ↦ funext fun x ↦ ULift.ext ?_)
      change (φ (g ∘ x)).down =
        rawASPrism (k + 1) (⇑f) (⇑g) (rawASCoboundary (k + 1) (fun y ↦ (φ y).down)) x +
          rawASCoboundary k (rawASPrism k (⇑f) (⇑g) (fun y ↦ (φ y).down)) x + (φ (f ∘ x)).down
      linarith [rawASCoboundary_rawASPrism_add k (⇑f) (⇑g) (fun y ↦ (φ y).down) x]

/-- Degree-zero homotopy invariance of Alexander–Spanier cohomology for arbitrary spaces. -/
theorem asCohomology_map_zero_eq_of_homotopy {W : Type v} {Z : Type u}
    [TopologicalSpace W] [TopologicalSpace Z] {f g : C(W, Z)} (H : ContinuousMap.Homotopy f g) :
    asCohomologyMap f 0 = asCohomologyMap g 0 := by
  refine AddMonoidHom.ext fun x ↦ (alexanderSpanierDegreeZeroEquiv W).injective ?_
  rw [alexanderSpanier_degreeZero_eq_locallyConstant_naturality,
    alexanderSpanier_degreeZero_eq_locallyConstant_naturality]; ext w
  let γ : C(unitInterval, Z) := ⟨fun t ↦ H (t, w),
    H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  simpa [γ, H.apply_zero, H.apply_one] using
    ((alexanderSpanierDegreeZeroEquiv Z x).isLocallyConstant.comp_continuous
      γ.continuous).apply_eq_of_isPreconnected isPreconnected_univ
      (mem_univ (0 : unitInterval)) (mem_univ (1 : unitInterval))

/-- Unreduced homotopy invariance of integral Alexander–Spanier cohomology in all degrees. -/
theorem asCohomology_map_eq_of_homotopy {W : Type v} {Z : Type u} [TopologicalSpace W]
    [CompactSpace W] [PseudoMetricSpace Z] [CompactSpace Z] {f g : C(W, Z)}
    (H : ContinuousMap.Homotopy f g) (k : ℕ) :
    asCohomologyMap f k = asCohomologyMap g k := by
  cases k with
  | zero => exact asCohomology_map_zero_eq_of_homotopy H
  | succ k => exact reducedASCohomologyMap_eq_of_homotopy H (k + 1)

/-- Degree-zero homotopy compatibility of `alexanderSpanierToSingularCohomology`. -/
theorem alexanderSpanierToSingularCohomology_homotopy_compat_zero {X Y : TopCat.{w}}
    {f g : X ⟶ Y} (H : TopCat.Homotopy f g) (x : ASCohomology Y 0) :
    TopCat.singularCohomologyMap (R := rawASCochainCoeff.{w}) (k := ℤ)
        (M := rawASCochainCoeff.{w}) f 0 (alexanderSpanierToSingularCohomology Y 0 x) =
      alexanderSpanierToSingularCohomology X 0 (asCohomologyMap g.hom 0 x) := by
  rw [H.congr_singularCohomologyMap Rw.{w} ℤ Rw.{w} 0,
    alexanderSpanierToSingularCohomology_naturality]

/-- Homotopy compatibility of `alexanderSpanierToSingularCohomology` in all degrees `n : ℕ`. -/
theorem alexanderSpanierToSingularCohomology_homotopy_compat {W Z : Type w}
    [TopologicalSpace W] [CompactSpace W] [PseudoMetricSpace Z] [CompactSpace Z]
    {f g : TopCat.of W ⟶ TopCat.of Z} (H : TopCat.Homotopy f g) (n : ℕ)
    (x : ASCohomology (TopCat.of Z) n) :
    TopCat.singularCohomologyMap (R := rawASCochainCoeff.{w}) (k := ℤ)
        (M := rawASCochainCoeff.{w}) f n
        (alexanderSpanierToSingularCohomology (TopCat.of Z) n x) =
      alexanderSpanierToSingularCohomology (TopCat.of W) n (asCohomologyMap g.hom n x) ∧
    alexanderSpanierToSingularCohomology (TopCat.of W) n (asCohomologyMap f.hom n x) =
      TopCat.singularCohomologyMap (R := rawASCochainCoeff.{w}) (k := ℤ)
        (M := rawASCochainCoeff.{w}) g n
        (alexanderSpanierToSingularCohomology (TopCat.of Z) n x) :=
  ⟨by rw [H.congr_singularCohomologyMap Rw.{w} ℤ Rw.{w} n,
      alexanderSpanierToSingularCohomology_naturality],
   by rw [asCohomology_map_eq_of_homotopy (W := W) (Z := Z) H n,
      alexanderSpanierToSingularCohomology_naturality]⟩

end HomotopyCompatibility

/-! ### 6. Relative Open-Cover and Closed-Subspace Excision -/

section Excision

variable {Z : Type u} [TopologicalSpace Z]

/-- Pullback homomorphism on relative Alexander–Spanier cochains induced by `F : C(Z', Z)`. -/
def relAlexanderSpanierCochainMap {Z' : Type v} [TopologicalSpace Z'] {A' : Set Z'} {A : Set Z}
    (F : C(Z', Z)) (hF : F '' A' ⊆ A) (k : ℕ) : RelASCochain Z A k →+ RelASCochain Z' A' k where
  toFun c := ⟨asCochainMap F k c.1, asCochainMap_mem_relASCochainSubgroup F hF k c.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- Underlying value of `relAlexanderSpanierCochainMap`. -/
@[simp]
theorem relAlexanderSpanierCochainMap_coe {Z' : Type v} [TopologicalSpace Z'] {A' : Set Z'}
    {A : Set Z} (F : C(Z', Z)) (hF : F '' A' ⊆ A) (k : ℕ) (c : RelASCochain Z A k) :
    (relAlexanderSpanierCochainMap F hF k c).1 = asCochainMap F k c.1 := (rfl)

/-- `relAlexanderSpanierCochainMap` commutes with `relASCoboundary`. -/
theorem relAlexanderSpanierCochainMap_comm_coboundary {Z' : Type v} [TopologicalSpace Z']
    {A' : Set Z'} {A : Set Z} (F : C(Z', Z)) (hF : F '' A' ⊆ A) (k : ℕ) (c : RelASCochain Z A k) :
    relASCoboundary Z' A' k (relAlexanderSpanierCochainMap F hF k c) =
      relAlexanderSpanierCochainMap F hF (k + 1) (relASCoboundary Z A k c) := by
  ext1; exact asCoboundary_asCochainMap F k c.1

/-- Image of `Subtype.val ⁻¹' A` under `ContinuousMap.subtypeVal B` lies in `A`. -/
theorem relAlexanderSpanier_mapsTo_subtypeVal (B A : Set Z) :
    (ContinuousMap.subtypeVal B) '' (Subtype.val ⁻¹' A) ⊆ A := image_preimage_subset Subtype.val A

/-- Image of `Subtype.val ⁻¹' (U ∩ V)` under `ContinuousMap.subtypeVal U` lies in `V`. -/
theorem relAlexanderSpanier_mapsTo_subtypeVal_inter (U V : Set Z) :
    (ContinuousMap.subtypeVal U) '' (Subtype.val ⁻¹' (U ∩ V)) ⊆ V := by
  rintro _ ⟨x, hx, rfl⟩; exact hx.2

private lemma exists_open_of_locallyZero_sub {B C : Set Z} {k : ℕ} {ψ : (Fin (k + 1) → ↥B) → ℤ}
    (hψ : IsLocallyZeroASCochain k
      (fun x : Fin (k + 1) → ↥(Subtype.val ⁻¹' C : Set (↥B)) ↦ ψ (Subtype.val ∘ x)))
    {z : Z} (hzB : z ∈ B) (hzC : z ∈ C) :
    ∃ V : Set Z, IsOpen V ∧ z ∈ V ∧
      ∀ x : Fin (k + 1) → ↥B, (∀ i, (x i : Z) ∈ V ∧ (x i : Z) ∈ C) → ψ x = 0 := by
  rw [isLocallyZeroASCochain_iff_forall] at hψ
  obtain ⟨W, hWo, hzW, hWz⟩ := hψ ⟨⟨z, hzB⟩, hzC⟩
  obtain ⟨W', hW'o, rfl⟩ := isOpen_induced_iff.mp hWo
  obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hW'o
  exact ⟨V, hVo, hzW, fun x hx ↦
    hWz (fun i ↦ ⟨x i, (hx i).2⟩) (by rintro _ ⟨i, rfl⟩; exact (hx i).1)⟩

private lemma ext_mem_relASCochainSubgroup {A B T : Set Z} (hTo : IsOpen T) (hTcB : Tᶜ ⊆ B)
    {k : ℕ} (ψ : (Fin (k + 1) → ↥B) → ℤ) (φ : (Fin (k + 1) → Z) → ℤ)
    (hφ_eq : ∀ x (hx : ∀ i, x i ∈ Tᶜ), φ x = ψ (fun i ↦ ⟨x i, hTcB (hx i)⟩))
    (hφ_zero : ∀ x, ¬ (∀ i, x i ∈ Tᶜ) → φ x = 0)
    (hψA : IsLocallyZeroASCochain k
      (fun x : Fin (k + 1) → ↥(Subtype.val ⁻¹' A : Set (↥B)) ↦ ψ (Subtype.val ∘ x))) :
    asCochainMk φ ∈ relASCochainSubgroup Z A k := by
  rw [mem_relASCochainSubgroup_iff, isLocallyZeroASCochain_iff_forall]; intro a
  by_cases haT : (a : Z) ∈ T
  · exact ⟨Subtype.val ⁻¹' T, hTo.preimage continuous_subtype_val, haT, fun x hx ↦
      hφ_zero _ fun hall ↦ hall 0 (hx ⟨0, rfl⟩)⟩
  · obtain ⟨V, hVo, haV, hVz⟩ := exists_open_of_locallyZero_sub hψA (hTcB haT) a.2
    refine ⟨Subtype.val ⁻¹' V, hVo.preimage continuous_subtype_val, haV, fun x hx ↦ ?_⟩
    by_cases hxTc : ∀ i, (Subtype.val ∘ x) i ∈ Tᶜ
    · rw [hφ_eq _ hxTc]; exact hVz _ fun i ↦ ⟨hx ⟨i, rfl⟩, (x i).2⟩
    · exact hφ_zero _ hxTc

private lemma relASCochain_res_injective_of_cover {A B : Set Z}
    (hcov : interior A ∪ interior B = univ) (k : ℕ) :
    Function.Injective (relAlexanderSpanierCochainMap (ContinuousMap.subtypeVal B)
      (relAlexanderSpanier_mapsTo_subtypeVal B A) k) := by
  rw [injective_iff_map_eq_zero]; intro c hc
  obtain ⟨φ, hcφ⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup Z k) c.1
  change asCochainMk φ = c.1 at hcφ
  have hloc : ∀ {S : Set Z},
      IsLocallyZeroASCochain k (fun x : Fin (k + 1) → S ↦ φ (Subtype.val ∘ x)) →
      ∀ z ∈ interior S, ∃ V, IsOpen V ∧ z ∈ V ∧ ∀ x : Fin (k + 1) → Z, range x ⊆ V → φ x = 0 := by
    intro S hS z hzS
    obtain ⟨W, hWo, hzW, hWz⟩ := isLocallyZeroASCochain_iff_forall.mp hS ⟨z, interior_subset hzS⟩
    obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hWo
    exact ⟨V ∩ interior S, hVo.inter isOpen_interior, ⟨hzW, hzS⟩, fun x hx ↦
      hWz (fun i ↦ ⟨x i, interior_subset (hx ⟨i, rfl⟩).2⟩)
        (by rintro _ ⟨i, rfl⟩; exact (hx ⟨i, rfl⟩).1)⟩
  have hlocA : IsLocallyZeroASCochain k (fun x : Fin (k + 1) → A ↦ φ (Subtype.val ∘ x)) :=
    mem_relASCochainSubgroup_iff.mp (hcφ ▸ c.2)
  have hlocB : IsLocallyZeroASCochain k (fun x : Fin (k + 1) → B ↦ φ (Subtype.val ∘ x)) := by
    have h0 : asCochainMap (ContinuousMap.subtypeVal B) k (asCochainMk φ) = 0 := by
      rw [hcφ]; exact congrArg Subtype.val hc
    rwa [asCochainMap_asCochainMk, asCochainMk_eq_zero_iff] at h0
  apply Subtype.ext; rw [← hcφ]; change asCochainMk φ = 0
  rw [asCochainMk_eq_zero_iff, isLocallyZeroASCochain_iff_forall]; intro z
  rcases (mem_union _ _ _).mp (hcov ▸ mem_univ z) with hzA | hzB
  exacts [hloc hlocA z hzA, hloc hlocB z hzB]

/-- Injectivity of excision restriction on relative cochains when `closure U ⊆ interior A`. -/
theorem relASCochain_excision_injective {A U : Set Z} (hUA : closure U ⊆ interior A) (k : ℕ) :
    Function.Injective (relAlexanderSpanierCochainMap (ContinuousMap.subtypeVal Uᶜ)
      (relAlexanderSpanier_mapsTo_subtypeVal Uᶜ A) k) := by
  refine relASCochain_res_injective_of_cover (B := Uᶜ) (eq_univ_of_forall fun z ↦ ?_) k
  by_cases hz : z ∈ interior A
  · exact Or.inl hz
  · exact Or.inr (interior_maximal (compl_subset_compl.mpr subset_closure)
      isClosed_closure.isOpen_compl fun h ↦ hz (hUA h))

/-- Cochain-level excision isomorphism for an open subset `U` with `closure U ⊆ interior A`. -/
def relASCochainExcisionOfIsOpen {A U : Set Z} (hU : IsOpen U) (hUA : closure U ⊆ interior A)
    (k : ℕ) : RelASCochain Z A k ≃+ RelASCochain (↥(Uᶜ : Set Z)) (Subtype.val ⁻¹' A) k :=
  AddEquiv.ofBijective
    (relAlexanderSpanierCochainMap (ContinuousMap.subtypeVal Uᶜ)
      (relAlexanderSpanier_mapsTo_subtypeVal Uᶜ A) k)
    ⟨relASCochain_excision_injective hUA k, by
      classical
      intro d
      obtain ⟨ψ, hdψ⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup (↥Uᶜ) k) d.1
      change asCochainMk ψ = d.1 at hdψ
      let φ : (Fin (k + 1) → Z) → ℤ :=
        fun x ↦ if hx : ∀ i, x i ∈ Uᶜ then ψ (fun i ↦ ⟨x i, hx i⟩) else 0
      refine ⟨⟨asCochainMk φ, ext_mem_relASCochainSubgroup hU Subset.rfl ψ φ
        (fun _ hx ↦ by dsimp only [φ]; split_ifs; rfl)
        (fun _ hx ↦ by dsimp only [φ]; split_ifs; rfl)
        (mem_relASCochainSubgroup_iff.mp (hdψ ▸ d.2))⟩, Subtype.ext ?_⟩
      change asCochainMk (fun x : Fin (k + 1) → ↥Uᶜ ↦ φ (Subtype.val ∘ x)) = d.1
      rw [← hdψ]; exact congrArg asCochainMk (by
        ext x; dsimp only [φ]; split_ifs with hxUc; exacts [rfl, absurd (fun i ↦ (x i).2) hxUc])⟩

/-- Forward evaluation of `relASCochainExcisionOfIsOpen`. -/
@[simp]
theorem relASCochain_excision_of_isOpen_apply {A U : Set Z} (hU : IsOpen U)
    (hUA : closure U ⊆ interior A) (k : ℕ) (c : RelASCochain Z A k) :
    relASCochainExcisionOfIsOpen hU hUA k c =
      relAlexanderSpanierCochainMap (ContinuousMap.subtypeVal Uᶜ)
        (relAlexanderSpanier_mapsTo_subtypeVal Uᶜ A) k c := (rfl)

/-- Cochain-level excision isomorphism for a closed `A` and `closure U ⊆ interior A`. -/
def relASCochainExcisionOfIsClosed {A U : Set Z} (hA : IsClosed A)
    (hUA : closure U ⊆ interior A) (k : ℕ) :
    RelASCochain Z A k ≃+ RelASCochain (↥(Uᶜ : Set Z)) (Subtype.val ⁻¹' A) k :=
  AddEquiv.ofBijective
    (relAlexanderSpanierCochainMap (ContinuousMap.subtypeVal Uᶜ)
      (relAlexanderSpanier_mapsTo_subtypeVal Uᶜ A) k)
    ⟨relASCochain_excision_injective hUA k, by
      classical
      intro d
      obtain ⟨ψ, hdψ⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup (↥Uᶜ) k) d.1
      change asCochainMk ψ = d.1 at hdψ; have hψA := mem_relASCochainSubgroup_iff.mp (hdψ ▸ d.2)
      let φ : (Fin (k + 1) → Z) → ℤ := fun x ↦
        if hx : (∀ i, x i ∈ (closure U)ᶜ) ∧ ¬ (∀ i, x i ∈ interior A) then
          ψ (fun i ↦ ⟨x i, fun hu ↦ hx.1 i (subset_closure hu)⟩) else 0
      have hφA : asCochainMk φ ∈ relASCochainSubgroup Z A k := by
        rw [mem_relASCochainSubgroup_iff, isLocallyZeroASCochain_iff_forall]; intro a
        by_cases haInt : (a : Z) ∈ interior A
        · refine ⟨Subtype.val ⁻¹' interior A, isOpen_interior.preimage continuous_subtype_val,
            haInt, fun x hx ↦ ?_⟩
          dsimp only [φ]; split_ifs with hcond; exacts [absurd (fun i ↦ hx ⟨i, rfl⟩) hcond.2, rfl]
        · obtain ⟨V, hVo, haV, hVz⟩ := exists_open_of_locallyZero_sub hψA
            (fun hu ↦ haInt (hUA (subset_closure hu))) a.2
          refine ⟨Subtype.val ⁻¹' V, hVo.preimage continuous_subtype_val, haV, fun x hx ↦ ?_⟩
          dsimp only [φ]; split_ifs with hcond
          exacts [hVz _ fun i ↦ ⟨hx ⟨i, rfl⟩, (x i).2⟩, rfl]
      refine ⟨⟨asCochainMk φ, hφA⟩, Subtype.ext ?_⟩
      change asCochainMk (fun x : Fin (k + 1) → ↥Uᶜ ↦ φ (Subtype.val ∘ x)) = d.1
      rw [← hdψ, ← sub_eq_zero, ← map_sub, asCochainMk_eq_zero_iff,
        isLocallyZeroASCochain_iff_forall]; intro z
      by_cases hzInt : (z : Z) ∈ interior A
      · obtain ⟨V, hVo, hzV, hVz⟩ := exists_open_of_locallyZero_sub hψA z.2 (interior_subset hzInt)
        refine ⟨Subtype.val ⁻¹' (V ∩ interior A),
          (hVo.inter isOpen_interior).preimage continuous_subtype_val, ⟨hzV, hzInt⟩, fun x hx ↦ ?_⟩
        have hψ0 : ψ x = 0 := hVz x fun i ↦ ⟨(hx ⟨i, rfl⟩).1, interior_subset (hx ⟨i, rfl⟩).2⟩
        simp only [Pi.sub_apply, φ]; split_ifs with hcond
        exacts [absurd (fun i ↦ (hx ⟨i, rfl⟩).2) hcond.2, by simp [hψ0]]
      · have hzcl : (z : Z) ∈ (closure U)ᶜ := fun h ↦ hzInt (hUA h)
        by_cases hzA : (z : Z) ∈ A
        · obtain ⟨V, hVo, hzV, hVz⟩ := exists_open_of_locallyZero_sub hψA z.2 hzA
          refine ⟨Subtype.val ⁻¹' (V ∩ (closure U)ᶜ),
            (hVo.inter isClosed_closure.isOpen_compl).preimage continuous_subtype_val,
            ⟨hzV, hzcl⟩, fun x hx ↦ ?_⟩
          simp only [Pi.sub_apply, φ]; split_ifs with hcond
          · exact sub_self _
          · have hall : ∀ i, (Subtype.val ∘ x) i ∈ interior A := by
              by_contra hnot; exact hcond ⟨fun i ↦ (hx ⟨i, rfl⟩).2, hnot⟩
            simp [hVz x fun i ↦ ⟨(hx ⟨i, rfl⟩).1, interior_subset (hall i)⟩]
        · refine ⟨Subtype.val ⁻¹' (Aᶜ ∩ (closure U)ᶜ),
            (hA.isOpen_compl.inter isClosed_closure.isOpen_compl).preimage continuous_subtype_val,
            ⟨hzA, hzcl⟩, fun x hx ↦ ?_⟩
          simp only [Pi.sub_apply, φ]; split_ifs with hcond
          exacts [sub_self _, absurd ⟨fun i ↦ (hx ⟨i, rfl⟩).2,
            fun hall ↦ (hx ⟨0, rfl⟩).1 (interior_subset (hall 0))⟩ hcond]⟩

/-- Forward evaluation of `relASCochainExcisionOfIsClosed`. -/
@[simp]
theorem relASCochain_excision_of_isClosed_apply {A U : Set Z} (hA : IsClosed A)
    (hUA : closure U ⊆ interior A) (k : ℕ) (c : RelASCochain Z A k) :
    relASCochainExcisionOfIsClosed hA hUA k c =
      relAlexanderSpanierCochainMap (ContinuousMap.subtypeVal Uᶜ)
        (relAlexanderSpanier_mapsTo_subtypeVal Uᶜ A) k c := (rfl)

private def relASCohomologyEquivOfCochainBijective {Z' : Type v} [TopologicalSpace Z']
    {A' : Set Z'} {A : Set Z} (F : C(Z', Z)) (hF : F '' A' ⊆ A)
    (hbij : ∀ k, Function.Bijective (relAlexanderSpanierCochainMap F hF k)) (k : ℕ) :
    RelASCohomology Z A k ≃+ RelASCohomology Z' A' k :=
  AddEquiv.ofBijective (relASCohomologyMap F hF k) ⟨by
    rw [injective_iff_map_eq_zero]; intro x hx
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup Z A k) x
    rw [relASCohomologyMap_mk] at hx; have hxmem := (QuotientAddGroup.eq_zero_iff _).mp hx
    refine (QuotientAddGroup.eq_zero_iff _).mpr ?_
    cases k with
    | zero => exact Subtype.ext ((hbij 0).1 ((congrArg Subtype.val hxmem).trans (map_zero _).symm))
    | succ m =>
      rw [mem_relASCoboundarySubgroup_succ_iff] at hxmem ⊢
      obtain ⟨b', hb'⟩ := hxmem; obtain ⟨b, rfl⟩ := (hbij m).2 b'
      exact ⟨b, (hbij _).1 (by rw [← relAlexanderSpanierCochainMap_comm_coboundary]; exact hb')⟩,
    fun y ↦ by
    obtain ⟨c', rfl⟩ := QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup Z' A' k) y
    obtain ⟨c, hc⟩ := (hbij k).2 c'.1
    have hcocyc : c ∈ relASCocycleSubgroup Z A k := by
      rw [mem_relASCocycleSubgroup_iff]; apply (hbij (k + 1)).1
      rw [← relAlexanderSpanierCochainMap_comm_coboundary, hc, map_zero]; exact c'.2
    exact ⟨QuotientAddGroup.mk' (relASCoboundarySubgroup Z A k) ⟨c, hcocyc⟩, by
      rw [relASCohomologyMap_mk]; exact congrArg _ (Subtype.ext hc)⟩⟩

/-- Relative Alexander–Spanier excision isomorphism for open `U` with `closure U ⊆ interior A`. -/
def relativeAlexanderSpanierExcision {A U : Set Z} (hU : IsOpen U) (hUA : closure U ⊆ interior A)
    (k : ℕ) : RelASCohomology Z A k ≃+ RelASCohomology (↥(Uᶜ : Set Z)) (Subtype.val ⁻¹' A) k :=
  relASCohomologyEquivOfCochainBijective (ContinuousMap.subtypeVal Uᶜ)
    (relAlexanderSpanier_mapsTo_subtypeVal Uᶜ A)
    (fun m ↦ (relASCochainExcisionOfIsOpen hU hUA m).bijective) k

/-- Forward evaluation of `relativeAlexanderSpanierExcision`. -/
@[simp]
theorem relativeAlexanderSpanier_excision_apply {A U : Set Z} (hU : IsOpen U)
    (hUA : closure U ⊆ interior A) (k : ℕ) (x : RelASCohomology Z A k) :
    relativeAlexanderSpanierExcision hU hUA k x =
      relASCohomologyMap (ContinuousMap.subtypeVal Uᶜ)
        (relAlexanderSpanier_mapsTo_subtypeVal Uᶜ A) k x := (rfl)

/-- Naturality of `relativeAlexanderSpanierExcision` under continuous pair maps. -/
theorem relativeAlexanderSpanier_excision_naturality {Z' : Type v} [TopologicalSpace Z']
    {A' U' : Set Z'} {A U : Set Z} (hU' : IsOpen U') (hUA' : closure U' ⊆ interior A')
    (hU : IsOpen U) (hUA : closure U ⊆ interior A)
    (F : C(Z', Z)) (hFA : F '' A' ⊆ A) (hFU : F '' U'ᶜ ⊆ Uᶜ) (k : ℕ) (x : RelASCohomology Z A k) :
    relativeAlexanderSpanierExcision hU' hUA' k (relASCohomologyMap F hFA k x) =
      relASCohomologyMap (restrictSubsetMap F hFU)
        (by rintro _ ⟨⟨y, hyU⟩, hyA, rfl⟩; exact hFA ⟨y, hyA, rfl⟩) k
        (relativeAlexanderSpanierExcision hU hUA k x) := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup Z A k) x
  rw [relativeAlexanderSpanier_excision_apply, relativeAlexanderSpanier_excision_apply,
    relASCohomologyMap_mk, relASCohomologyMap_mk, relASCohomologyMap_mk, relASCohomologyMap_mk]
  congr 1; apply Subtype.ext; apply Subtype.ext
  change asCochainMap (ContinuousMap.subtypeVal U'ᶜ) k (asCochainMap F k c.1) =
    asCochainMap (restrictSubsetMap F hFU) k (asCochainMap (ContinuousMap.subtypeVal Uᶜ) k c.1)
  rw [← AddMonoidHom.comp_apply, ← asCochainMap_comp, ← AddMonoidHom.comp_apply,
    ← asCochainMap_comp]; rfl

/-- Closed-subspace relative Alexander–Spanier excision isomorphism for `closure U ⊆ interior A`. -/
def relativeAlexanderSpanierExcisionOfIsClosed {A U : Set Z} (hA : IsClosed A)
    (hUA : closure U ⊆ interior A) (k : ℕ) :
    RelASCohomology Z A k ≃+ RelASCohomology (↥(Uᶜ : Set Z)) (Subtype.val ⁻¹' A) k :=
  relASCohomologyEquivOfCochainBijective (ContinuousMap.subtypeVal Uᶜ)
    (relAlexanderSpanier_mapsTo_subtypeVal Uᶜ A)
    (fun m ↦ (relASCochainExcisionOfIsClosed hA hUA m).bijective) k

/-- Forward evaluation of `relativeAlexanderSpanierExcisionOfIsClosed`. -/
@[simp]
theorem relativeAlexanderSpanier_excision_of_isClosed_apply {A U : Set Z} (hA : IsClosed A)
    (hUA : closure U ⊆ interior A) (k : ℕ) (x : RelASCohomology Z A k) :
    relativeAlexanderSpanierExcisionOfIsClosed hA hUA k x =
      relASCohomologyMap (ContinuousMap.subtypeVal Uᶜ)
        (relAlexanderSpanier_mapsTo_subtypeVal Uᶜ A) k x := (rfl)

private lemma relASCochain_openCover_bijective [NormalSpace Z] {U V : Set Z} (hU : IsOpen U)
    (hV : IsOpen V) (hcov : U ∪ V = univ) (k : ℕ) :
    Function.Bijective (relAlexanderSpanierCochainMap (ContinuousMap.subtypeVal U)
      (relAlexanderSpanier_mapsTo_subtypeVal_inter U V) k) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun c hc ↦ ?_, ?_⟩
  · have h0 : asCochainMap (ContinuousMap.subtypeVal U) k c.1 = 0 := congrArg Subtype.val hc
    exact relASCochain_res_injective_of_cover (Z := Z) (A := V) (B := U)
      (by rw [hV.interior_eq, hU.interior_eq, union_comm]; exact hcov) k (Subtype.ext h0)
  classical
  intro d
  obtain ⟨ψ, hdψ⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup (↥U) k) d.1
  change asCochainMk ψ = d.1 at hdψ
  have hψUV : IsLocallyZeroASCochain k
      (fun x : Fin (k + 1) → ↥(Subtype.val ⁻¹' V : Set (↥U)) ↦ ψ (Subtype.val ∘ x)) := by
    have h := mem_relASCochainSubgroup_iff.mp (hdψ ▸ d.2)
    have hpre : (Subtype.val ⁻¹' (U ∩ V) : Set (↥U)) = Subtype.val ⁻¹' V := by ext u; simp
    rwa [hpre] at h
  have hdisj : Disjoint (Vᶜ) (Uᶜ) := disjoint_left.mpr fun z hzV hzU ↦
    ((mem_union _ _ _).mp (hcov ▸ mem_univ z)).elim hzU hzV
  obtain ⟨S, T, hSo, hTo, hVS, hUT, hST⟩ :=
    normal_separation hV.isClosed_compl hU.isClosed_compl hdisj
  have hTcU : Tᶜ ⊆ U := fun z hz ↦ by by_contra hnot; exact hz (hUT hnot)
  have hSTc : S ⊆ Tᶜ := Disjoint.subset_compl_right hST
  let φ : (Fin (k + 1) → Z) → ℤ :=
    fun x ↦ if hx : ∀ i, x i ∈ Tᶜ then ψ (fun i ↦ ⟨x i, hTcU (hx i)⟩) else 0
  refine ⟨⟨asCochainMk φ, ext_mem_relASCochainSubgroup hTo hTcU ψ φ
    (fun _ hx ↦ by dsimp only [φ]; split_ifs; rfl)
    (fun _ hx ↦ by dsimp only [φ]; split_ifs; rfl) hψUV⟩, Subtype.ext ?_⟩
  change asCochainMk (fun x : Fin (k + 1) → ↥U ↦ φ (Subtype.val ∘ x)) = d.1
  rw [← hdψ, ← sub_eq_zero, ← map_sub, asCochainMk_eq_zero_iff,
    isLocallyZeroASCochain_iff_forall]; intro u
  by_cases huS : (u : Z) ∈ S
  · refine ⟨Subtype.val ⁻¹' S, hSo.preimage continuous_subtype_val, huS, fun x hx ↦ ?_⟩
    simp only [Pi.sub_apply, φ]; split_ifs with hxTc
    exacts [sub_self _, absurd (fun i ↦ hSTc (hx ⟨i, rfl⟩)) hxTc]
  · have huV : (u : Z) ∈ V := by by_contra hnot; exact huS (hVS hnot)
    obtain ⟨O, hOo, huO, hOz⟩ := exists_open_of_locallyZero_sub hψUV u.2 huV
    refine ⟨Subtype.val ⁻¹' (O ∩ V), (hOo.inter hV).preimage continuous_subtype_val,
      ⟨huO, huV⟩, fun x hx ↦ ?_⟩
    have hψ0 : ψ x = 0 := hOz x fun i ↦ ⟨(hx ⟨i, rfl⟩).1, (hx ⟨i, rfl⟩).2⟩
    simp only [Pi.sub_apply, φ]; split_ifs <;> simp [hψ0]

/-- Open-cover `{U, V}` excision isomorphism on a normal space `Z`. -/
def relativeAlexanderSpanierExcisionOpenCover [NormalSpace Z] {U V : Set Z} (hU : IsOpen U)
    (hV : IsOpen V) (hcov : U ∪ V = univ) (k : ℕ) :
    RelASCohomology Z V k ≃+ RelASCohomology (↥U) (Subtype.val ⁻¹' (U ∩ V)) k :=
  relASCohomologyEquivOfCochainBijective (ContinuousMap.subtypeVal U)
    (relAlexanderSpanier_mapsTo_subtypeVal_inter U V)
    (fun m ↦ relASCochain_openCover_bijective hU hV hcov m) k

/-- Forward evaluation of `relativeAlexanderSpanierExcisionOpenCover`. -/
theorem relativeAlexanderSpanier_excision_openCover_apply [NormalSpace Z] {U V : Set Z}
    (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = univ) (k : ℕ) (x : RelASCohomology Z V k) :
    relativeAlexanderSpanierExcisionOpenCover hU hV hcov k x =
      relASCohomologyMap (ContinuousMap.subtypeVal U)
        (relAlexanderSpanier_mapsTo_subtypeVal_inter U V) k x := (rfl)

end Excision

/-! ### 7. Non-Vacuity Witnesses -/

section Witnesses

/-- Non-degenerate witness for `alexanderSpanierDegreeZeroEquiv` on `Bool`. -/
theorem alexanderSpanier_degreeZero_bool_witness :
    ∃ x : ASCohomology Bool 0,
      alexanderSpanierDegreeZeroEquiv Bool x true = 1 ∧
      alexanderSpanierDegreeZeroEquiv Bool x false = 0 ∧ x ≠ 0 := by
  let g : LocallyConstant Bool ℤ := ⟨fun b ↦ if b then 1 else 0, IsLocallyConstant.of_discrete _⟩
  refine ⟨(alexanderSpanierDegreeZeroEquiv Bool).symm g,
    by rw [AddEquiv.apply_symm_apply]; rfl, by rw [AddEquiv.apply_symm_apply]; rfl, fun h0 ↦ ?_⟩
  have h1 := congrArg (fun u ↦ alexanderSpanierDegreeZeroEquiv Bool u true) h0
  rw [AddEquiv.apply_symm_apply, map_zero] at h1; simp [g] at h1

/-- Non-degenerate witness for `relativeAlexanderSpanierExcision` on `Bool`. -/
theorem relativeAlexanderSpanier_excision_bool_witness :
    let U : Set Bool := {false}
    let A : Set Bool := {false}
    ∃ (hU : IsOpen U) (hUA : closure U ⊆ interior A) (x : RelASCohomology Bool A 0),
      x ≠ 0 ∧ relativeAlexanderSpanierExcision hU hUA 0 x ≠ 0 := by
  intro U A
  have hU : IsOpen U := isOpen_discrete U
  have hUA : closure U ⊆ interior A := by
    rw [(isClosed_discrete U).closure_eq, (isOpen_discrete A).interior_eq]
  let φ : (Fin 1 → Bool) → ℤ := fun t ↦ if t 0 then 1 else 0
  have hφA : asCochainMk φ ∈ relASCochainSubgroup Bool A 0 := by
    rw [mem_relASCochainSubgroup_iff, isLocallyZeroASCochain_iff_forall]
    exact fun _ ↦ ⟨univ, isOpen_univ, mem_univ _, fun t _ ↦ by
      have ha : (t 0).1 = false := (t 0).2; simp [φ, ha]⟩
  have hcocyc : (⟨asCochainMk φ, hφA⟩ : RelASCochain Bool A 0) ∈ relASCocycleSubgroup Bool A 0 := by
    rw [mem_relASCocycleSubgroup_iff]; ext1; change asCoboundary Bool 0 (asCochainMk φ) = 0
    rw [asCoboundary_asCochainMk, asCochainMk_eq_zero_iff,
      alexanderSpanier_isLocallyZero_rawASCoboundary_zero_iff]
    exact IsLocallyConstant.of_discrete _
  let x : RelASCohomology Bool A 0 :=
    QuotientAddGroup.mk' (relASCoboundarySubgroup Bool A 0) ⟨⟨asCochainMk φ, hφA⟩, hcocyc⟩
  have hx0 : x ≠ 0 := fun h ↦ by
    have hmk : asCochainMk φ = 0 := congrArg (fun u : relASCocycleSubgroup Bool A 0 ↦ u.1.1)
      ((QuotientAddGroup.eq_zero_iff _).mp h)
    rw [asCochainMk_eq_zero_iff, ← mem_asLocallyZeroSubgroup_iff,
      alexanderSpanier_locallyZeroSubgroup_zero_eq_bot, AddSubgroup.mem_bot] at hmk
    have h1 := congrFun hmk (fun _ ↦ true); simp [φ] at h1
  exact ⟨hU, hUA, x, hx0, fun h ↦
    hx0 ((relativeAlexanderSpanierExcision hU hUA 0).injective (h.trans (map_zero _).symm))⟩

/-- Non-degenerate witness for `alexanderSpanierToSingularCochainMap` on `TopCat.of Bool`. -/
theorem alexanderSpanierToSingularCochainMap_bool_witness :
    let X : TopCat.{0} := TopCat.of Bool
    let φ : (rawASCochainComplex X).X 0 :=
      rawASCochainOfInt X 0 (fun t : Fin 1 → X ↦ if t 0 then 1 else 0)
    (TopCat.toSSet.obj X).ιChainComplex (R := rawASCochainCoeff.{0})
        (TopCat.toSSetObj₀Equiv.symm (true : X)) ≫
        (alexanderSpanierToSingularCochainMap X).f 0 φ = 𝟙 rawASCochainCoeff.{0} ∧
    (TopCat.toSSet.obj X).ιChainComplex (R := rawASCochainCoeff.{0})
        (TopCat.toSSetObj₀Equiv.symm (false : X)) ≫
        (alexanderSpanierToSingularCochainMap X).f 0 φ = 0 := by
  intro X φ
  have hpt : ∀ b : X,
      X.toSSetObjEquiv (.op ⦋0⦌) (TopCat.toSSetObj₀Equiv.symm b) (StdSimplex.single 0) = b := by
    intro b; rw [Subsingleton.elim (StdSimplex.single (R := ℝ) (0 : Fin 1)) default]
    exact (TopCat.toSSetObj₀Equiv (X := X)).apply_symm_apply b
  constructor
  · rw [alexanderSpanierToSingularCochainMap_ιChainComplex, rawASCochainOfInt_apply]
    dsimp only; simp [hpt true]
  · rw [alexanderSpanierToSingularCochainMap_ιChainComplex, rawASCochainOfInt_apply]
    dsimp only; simp [hpt false]

end Witnesses

end AlgebraicTopology.CoveringSpanierInterop
