module

public import PaperLib.Topology.Surface.EulerGenus
public import PaperLib.Topology.SurfaceMappingClass.DehnNielsenBaer
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicRealization
public import PaperLib.Topology.SurfaceMappingClass.SurfaceGroupSymplectic

import PaperLib.AlgebraicTopology.Singular.SimplicialVolume
import PaperLib.Topology.SurfaceMappingClass.DnbSurfaceClassification
import PaperLib.Topology.SurfaceMappingClass.PolygonQuotientModel
import TauCeti.AlgebraicTopology.Cohomology.CrossProduct
import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import TauCeti.AlgebraicTopology.FundamentalGroup.Product
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality
import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.Geometry.Manifold.Instances.Torus
import TauCeti.GroupTheory.SurfaceGroup.LowGenus
import TauCeti.Topology.Circle.AddCircle

/-!
# Canonical Integral Symplectic Representation of Surface Mapping Class Groups

This module constructs the canonical surjective integral symplectic representation
$\Phi : \mathrm{Mod}^+(S) \twoheadrightarrow \mathrm{Sp}_{2g}(\mathbb{Z})$ in Lean with standard
axioms
for every closed, connected, oriented topological $2$-manifold $S$ of genus $g \ge 1$:

1. **Nonzero cup product on closed oriented surfaces of positive genus**:
   On $S^1 \times S^1$, the cohomology cross-product pairing (`CrossProduct`) evaluates a cup
   product of degree-$1$ integral classes nontrivially on $[S^1 \times S^1]$. For every genus
   $g \ge 2$, an explicit continuous radial-angle pinch map
   $\mathrm{PolygonQuotient}(\mathrm{orientableWord}\, g) \to
     \mathrm{PolygonQuotient}(\mathrm{orientableWord}\, 1) \simeq S^1 \times S^1$
   collapsing handles $2, \dots, g$ to the basepoint is a local homeomorphism on a neighborhood of
   the disk center with a one-point fiber, hence has homological degree $\pm 1$
   (`degree_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn`); pulling back the torus cup product
   gives a nonzero cup product on `HyperbolicSurface hg2`, and by surface classification on every
   closed oriented surface of genus $g \ge 1$.
2. **Unipotent rigidity and orientation-character identification**:
   Combining Hurewicz (`hurewiczHomologyAddEquiv`), the universal coefficient theorem
   (`singularKronecker_bijective_of_projective_homology_lt`), and (under standard Lean axioms)
   Dehn--Nielsen--Baer
   surjectivity, the cup-product alternating form $\Omega$ on
   $H^1(S; \mathbb{Z}) \simeq \mathbb{Z}^{2g}$
   satisfies $\Omega(M^{\mathsf{T}} u, M^{\mathsf{T}} v) = \deg_{\mathfrak{o}}(f)\,\Omega(u, v)$.
   Evaluating on transvections $\tau_{v, 1}$ and $\tau_{v, 1}^2$ forces $\Omega = c \cdot \omega_0$
   with $c \ne 0$, identifying the homological mapping degree with `surfaceGroupSymplecticSign`
   (`mappingClassOrientationHom_eq_surfaceGroupSymplecticSign`).
3. **Canonical surjective representation**:
   Exported as `symplecticRepOfMarking`, `surjective_symplecticRepOfMarking`,
   `symplecticRepOfSurface`, and `surjective_symplecticRepOfSurface`, together with concrete
   witnesses in genera $g = 1$ (`Circle × Circle`) and $g = 3$ (`HyperbolicSurface`).

## Main declarations

- `TauCeti.HomologicalOrientation.mappingClassOrientationHom_eq_surfaceGroupSymplecticSign`
- `TauCeti.HomologicalOrientation.symplecticRepOfMarking`,
  `TauCeti.HomologicalOrientation.coe_symplecticRepOfMarking`,
  `TauCeti.HomologicalOrientation.surjective_symplecticRepOfMarking`
- `TauCeti.HomologicalOrientation.exists_fundamentalGroupMulEquiv_orientable`
- `TauCeti.HomologicalOrientation.symplecticRepOfSurface`,
  `TauCeti.HomologicalOrientation.symplecticRepOfSurface_def`,
  `TauCeti.HomologicalOrientation.surjective_symplecticRepOfSurface`,
  `TauCeti.HomologicalOrientation.nontrivial_orientedMappingClassSubgroup_of_surfaceGenus_pos`
- `TauCeti.HomologicalOrientation.exists_surjective_symplecticRep_torus`,
  `TauCeti.HomologicalOrientation.exists_surjective_symplecticRep_genus_three`

## Source correspondence

(`\label{subsec:smc-symplectic-rep}`, `\label{thm:smc-surface-symplectic-rep}`).
-/

public section

open CategoryTheory Limits AlgebraicTopology Matrix Metric Set Topology
open scoped MonoidalCategory TensorProduct

local instance : MonoidalLinear ℤ (ModuleCat.{0} ℤ) where
  whiskerLeft_smul X _ _ r f := whiskerLeft_zsmul r X f
  smul_whiskerRight r _ _ f X := zsmul_whiskerRight r f X

namespace TauCeti.HomologicalOrientation

/-! ### 1. Nonzero Integral Cup Product on `Circle × Circle` -/

section TorusCupProduct

private lemma isIso_integralCoeffComul : IsIso TauCeti.integralCoeffComul := by
  let invLin : (ULift.{0} ℤ) ⊗[ℤ] (ULift.{0} ℤ) →ₗ[ℤ] ULift.{0} ℤ :=
    TensorProduct.lift
      { toFun := fun a ↦
          { toFun := fun b ↦ ⟨a.down * b.down⟩
            map_add' := fun _ _ ↦ ULift.ext (mul_add _ _ _)
            map_smul' := fun _ _ ↦ ULift.ext (by simp [mul_left_comm]) }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ ULift.ext (add_mul _ _ _)
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ ULift.ext (by simp [mul_assoc]) }
  refine ⟨ModuleCat.ofHom invLin, ?_, ?_⟩
  · ext a
    change (invLin (TauCeti.integralCoeffComul.hom a)).down = a.down
    rw [TauCeti.integralCoeffComul_apply, map_smul,
      show invLin ((⟨1⟩ : ULift ℤ) ⊗ₜ ⟨1⟩) = ⟨1⟩ by change (⟨1 * 1⟩ : ULift ℤ) = ⟨1⟩; simp]
    simp
  · refine ModuleCat.MonoidalCategory.tensor_ext fun a b ↦ ?_
    change TauCeti.integralCoeffComul.hom (invLin (a ⊗ₜ b)) = a ⊗ₜ b
    rw [show invLin (a ⊗ₜ b) = ⟨a.down * b.down⟩ from rfl, TauCeti.integralCoeffComul_apply]
    have ha : a = a.down • (⟨1⟩ : ULift ℤ) := ULift.ext (by simp)
    have hb : b = b.down • (⟨1⟩ : ULift ℤ) := ULift.ext (by simp)
    rw [mul_smul, ← TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← ha, ← hb]

private def topProdIso (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    TopCat.of (X × Y) ≅ TopCat.of X ⊗ TopCat.of Y where
  hom := CartesianMonoidalCategory.lift
    (TopCat.ofHom ContinuousMap.fst) (TopCat.ofHom ContinuousMap.snd)
  inv := ConcreteCategory.ofHom (C := TopCat)
    ⟨fun p ↦ (CartesianMonoidalCategory.fst (TopCat.of X) (TopCat.of Y) p,
        CartesianMonoidalCategory.snd (TopCat.of X) (TopCat.of Y) p),
      (CartesianMonoidalCategory.fst (TopCat.of X) (TopCat.of Y)).hom.continuous.prodMk
        (CartesianMonoidalCategory.snd (TopCat.of X) (TopCat.of Y)).hom.continuous⟩
  hom_inv_id := TopCat.ext fun p ↦ Prod.ext
    (ConcreteCategory.congr_hom (CartesianMonoidalCategory.lift_fst
      (TopCat.ofHom (ContinuousMap.fst : C(X × Y, X)))
      (TopCat.ofHom (ContinuousMap.snd : C(X × Y, Y)))) p)
    (ConcreteCategory.congr_hom (CartesianMonoidalCategory.lift_snd
      (TopCat.ofHom (ContinuousMap.fst : C(X × Y, X)))
      (TopCat.ofHom (ContinuousMap.snd : C(X × Y, Y)))) p)
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext <;>
      [rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp];
       rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]] <;> rfl

private lemma exists_singularKronecker_integralCup_fst_snd_eq_mul
    (X Y : TopCat.{0}) (a : X.integralCohomology 1) (b : Y.integralCohomology 1)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X)
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj Y) :
    ∃ z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (X ⊗ Y),
      ((X ⊗ Y).singularKronecker ℤ 2 ((X ⊗ Y).integralCup 1 1 2 rfl
        (TopCat.singularCohomologyMap (CartesianMonoidalCategory.fst X Y) 1 a)
        (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd X Y) 1 b))).hom z =
      (X.singularKronecker ℤ 1 a).hom x * (Y.singularKronecker ℤ 1 b).hom y := by
  let _ : IsIso TauCeti.integralCoeffComul := isIso_integralCoeffComul
  let e := ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map TauCeti.integralCoeffComul).app
    (TopCat.toSSet.obj (X ⊗ Y))
  have hcup := TauCeti.ChainComplex.cup_precomp (k := ℤ)
    ((X ⊗ Y).alexanderWhitneyDiagonal
      (𝟙 (ModuleCat.of ℤ (ULift.{0} ℤ) ⊗ ModuleCat.of ℤ (ULift.{0} ℤ))))
    TauCeti.integralCoeffMul e 1 1 2 rfl
    (TopCat.singularCohomologyMap (CartesianMonoidalCategory.fst X Y) 1 a)
    (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd X Y) 1 b)
  rw [show e ≫ (X ⊗ Y).alexanderWhitneyDiagonal
      (𝟙 (ModuleCat.of ℤ (ULift.{0} ℤ) ⊗ ModuleCat.of ℤ (ULift.{0} ℤ))) =
      (X ⊗ Y).alexanderWhitneyDiagonal TauCeti.integralCoeffComul by
        simp [e, TauCeti.alexanderWhitneyDiagonal_def],
    ← TauCeti.singularCup_def, ← TauCeti.singularCup_def,
    ← TauCeti.singularCross_eq_singularCup] at hcup
  have hxy := ConcreteCategory.congr_hom
    (TopCat.singularHomologyCross_comp_singularKronecker_singularCross
      (μ := TauCeti.integralCoeffMul) (k := ℤ) X Y 1 1 2 rfl a b) (x ⊗ₜ y)
  simp only [ConcreteCategory.comp_apply, TopCat.singularKronecker_def] at hxy
  obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso (HomologicalComplex.homologyMap e 2)).2
    (TopCat.singularHomologyCross X Y (ModuleCat.of ℤ (ULift.{0} ℤ))
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 1 2 rfl (x ⊗ₜ y))
  refine ⟨z, ?_⟩
  rw [TopCat.integralCup_def, hcup, TopCat.singularKronecker_def]
  refine (ConcreteCategory.congr_hom (TauCeti.ChainComplex.kronecker_naturality e 2
    (TauCeti.singularCross ℤ X Y TauCeti.integralCoeffMul 1 1 2 rfl a b)) z).trans ?_
  rw [ConcreteCategory.comp_apply, hz]
  refine hxy.trans ?_
  rw [ModuleCat.MonoidalCategory.tensorHom_tmul, TopCat.singularKronecker_def,
    TopCat.singularKronecker_def]
  exact TauCeti.integralCoeffMul_apply _ _

private def uliftIntModuleIso : ModuleCat.of ℤ (ULift.{0} ℤ) ≅ ModuleCat.of ℤ ℤ where
  hom := ModuleCat.ofHom ULift.moduleEquiv.toLinearMap
  inv := ModuleCat.ofHom ULift.moduleEquiv.symm.toLinearMap
  hom_inv_id := by ext; rfl
  inv_hom_id := by ext; rfl

private noncomputable def singularHomologyOneIso (X : TopCat.{0}) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X ≅
      ((TauCeti.singularChains ℤ).obj X).homology 1 :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).mapIso uliftIntModuleIso).app X

private lemma singularKronecker_one_bijective (X : TopCat.{0}) :
    Function.Bijective (X.singularKronecker (R := ModuleCat.of ℤ (ULift.{0} ℤ))
      (M := ModuleCat.of ℤ ℤ) ℤ 1) := by
  have : Module.Free ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) :=
    Module.Free.of_equiv ULift.moduleEquiv.symm
  have : Module.Projective ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) := inferInstance
  have hbij := X.singularKronecker_bijective_of_projective_homology_lt
    (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (ModuleCat.of ℤ ℤ) 1 fun j hj ↦ by
      obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
      have : Module.Free ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X) :=
        ModuleCat.free_singularHomology_zero (ModuleCat.of ℤ (ULift.{0} ℤ))
      infer_instance
  have hL : (Linear.preadditiveIntLinear : Linear ℤ (ModuleCat.{0} ℤ)) = ModuleCat.instLinear := by
    cases h1 : (Linear.preadditiveIntLinear : Linear ℤ (ModuleCat.{0} ℤ))
    cases h2 : (ModuleCat.instLinear : Linear ℤ (ModuleCat.{0} ℤ))
    congr 1; funext _ _; exact Subsingleton.elim _ _
  have hcast : ∀ (L₁ L₂ : Linear ℤ (ModuleCat.{0} ℤ)), L₁ = L₂ →
      Function.Bijective (let _ := L₁; X.singularKronecker
        (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (M := ModuleCat.of ℤ ℤ) ℤ 1) →
      Function.Bijective (let _ := L₂; X.singularKronecker
        (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (M := ModuleCat.of ℤ ℤ) ℤ 1) := by
    rintro L _ rfl hb; exact hb
  exact hcast ModuleCat.instLinear Linear.preadditiveIntLinear hL.symm hbij

private def intLinearOfAdd {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [mM : Module ℤ M] [mN : Module ℤ N] (f : M →+ N) : M →ₗ[ℤ] N where
  toFun := f
  map_add' := f.map_add
  map_smul' r x := by
    cases Subsingleton.elim mM (AddCommGroup.toIntModule M)
    cases Subsingleton.elim mN (AddCommGroup.toIntModule N)
    exact f.map_zsmul r x

private lemma exists_evalFundamentalClass_integralCup_ne_zero_torus
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E (Circle × Circle)]
    (oT : TauCeti.HomologicalOrientation (Circle × Circle) E 2) (hE : Module.finrank ℝ E = 2) :
    ∃ α β : (TopCat.of (Circle × Circle)).integralCohomology 1,
      oT.evalFundamentalClass hE (ModuleCat.of ℤ ℤ) (ContinuousMap.id (Circle × Circle))
        ((TopCat.of (Circle × Circle)).integralCup 1 1 2 rfl α β) ≠ 0 := by
  let S1 := TopCat.of Circle
  let φFun : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj S1 → ℤ := fun z ↦
    (Group.Abelianization.lift (Circle.fundamentalGroupMulEquiv (1 : Circle)).toMonoidHom
      (((TauCeti.HurewiczOne.hurewiczHomologyAddEquiv (1 : Circle)).symm
        ((singularHomologyOneIso S1).hom z)).toMul)).toAdd
  let φAdd : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj S1 →+ ℤ :=
    { toFun := φFun, map_zero' := by simp [φFun], map_add' := fun _ _ ↦ by simp [φFun] }
  let φH1 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj S1 ⟶ ModuleCat.of ℤ ℤ :=
    ModuleCat.ofHom (intLinearOfAdd φAdd)
  let x1 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj S1 :=
    (singularHomologyOneIso S1).inv
      (TauCeti.HurewiczOne.hurewiczHomologyAddEquiv (1 : Circle)
        (Additive.ofMul (Group.Abelianization.of ((Circle.fundamentalGroupMulEquiv 1).symm
          (Multiplicative.ofAdd 1)))))
  have hx1 : φH1.hom x1 = 1 := by
    change φFun x1 = 1; dsimp only [φFun, x1]
    have hinv := ConcreteCategory.congr_hom (singularHomologyOneIso S1).inv_hom_id
      (TauCeti.HurewiczOne.hurewiczHomologyAddEquiv (1 : Circle)
        (Additive.ofMul (Group.Abelianization.of ((Circle.fundamentalGroupMulEquiv 1).symm
          (Multiplicative.ofAdd 1)))))
    simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hinv
    rw [hinv, AddEquiv.symm_apply_apply, toMul_ofMul, Group.Abelianization.lift_apply_of]; simp
  obtain ⟨a, ha⟩ := (singularKronecker_one_bijective S1).2 φH1
  obtain ⟨z, hz⟩ := exists_singularKronecker_integralCup_fst_snd_eq_mul S1 S1 a a x1 x1
  rw [ha, hx1, mul_one] at hz
  let eProd := topProdIso Circle Circle
  let F2 := (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))
  let z' : F2.obj (TopCat.of (Circle × Circle)) := (F2.map eProd.inv) z
  let α := TopCat.singularCohomologyMap eProd.hom 1
    (TopCat.singularCohomologyMap (CartesianMonoidalCategory.fst S1 S1) 1 a)
  let β := TopCat.singularCohomologyMap eProd.hom 1
    (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd S1 S1) 1 a)
  have hpair : ((TopCat.of (Circle × Circle)).singularKronecker ℤ 2
      ((TopCat.of (Circle × Circle)).integralCup 1 1 2 rfl α β)).hom z' = 1 := by
    rw [TopCat.integralCup_naturality, TopCat.singularKronecker_naturality]
    change (((S1 ⊗ S1).singularKronecker (R := ModuleCat.of ℤ (ULift.{0} ℤ))
      (M := ModuleCat.of ℤ ℤ) ℤ 2 _).hom ((F2.map eProd.hom) z')) = 1
    have hcomp : (F2.map eProd.hom) z' = z := by
      have h := ConcreteCategory.congr_hom
        (show F2.map eProd.inv ≫ F2.map eProd.hom = 𝟙 _ by
          rw [← CategoryTheory.Functor.map_comp, eProd.inv_hom_id,
            CategoryTheory.Functor.map_id]) z
      rw [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h
      exact h
    rw [hcomp, hz]
  obtain ⟨k, hk⟩ := (oT.fundamentalClassEquiv hE).surjective z'
  refine ⟨α, β, fun hzero ↦ ?_⟩
  have h1 : k * oT.evalFundamentalClass hE (ModuleCat.of ℤ ℤ) (ContinuousMap.id (Circle × Circle))
      ((TopCat.of (Circle × Circle)).integralCup 1 1 2 rfl α β) = 1 := by
    rw [oT.evalFundamentalClass_apply, oT.mapFundamentalClass_id]
    let κ := ((TopCat.of (Circle × Circle)).singularKronecker (R := ModuleCat.of ℤ (ULift.{0} ℤ))
      (M := ModuleCat.of ℤ ℤ) ℤ 2
      ((TopCat.of (Circle × Circle)).integralCup 1 1 2 rfl α β)).hom
    have hpair' : κ (k • oT.fundamentalClass hE) = 1 := by
      rw [← oT.fundamentalClassEquiv_apply hE k, hk]; exact hpair
    simpa [zsmul_eq_mul] using (κ.toAddMonoidHom.map_zsmul k (oT.fundamentalClass hE)).symm.trans
      hpair'
  rw [hzero, mul_zero] at h1; exact zero_ne_one h1

end TorusCupProduct

/-! ### 2. Degree-`±1` Polygonal Pinch Map and Nonzero Cup Product for `g ≥ 2` -/

section PolygonalPinch

open Homeomorph.MappingClassGroup

private noncomputable def pinchShiftBase (g : ℕ) (t : ℝ) : ℝ :=
  min (((g : ℝ) - 1) * t) (1 - t)

private noncomputable def pinchShiftCircle (g : ℕ) : Circle → ℝ := fun u ↦
  AddCircle.liftIco 1 0 (pinchShiftBase g)
    ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm u)

private lemma continuous_pinchShiftCircle {g : ℕ} (hg : 1 ≤ g) :
    Continuous (pinchShiftCircle g) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  refine (AddCircle.liftIco_zero_continuous (p := (1 : ℝ)) (f := pinchShiftBase g) ?_ ?_).comp
    (AddCircle.homeomorphCircle one_ne_zero).symm.continuous
  · have hg' : (0 : ℝ) ≤ (g : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
      linarith
    simp [pinchShiftBase, min_eq_right hg']
  · exact ((continuous_const.mul continuous_id).min
      (continuous_const.sub continuous_id)).continuousOn

private lemma pinchShiftCircle_exp {g : ℕ} {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) :
    pinchShiftCircle g (Circle.exp (2 * Real.pi * θ)) = pinchShiftBase g θ := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hexp : (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm
      (Circle.exp (2 * Real.pi * θ)) = (θ : AddCircle (1 : ℝ)) := by
    simpa [div_one] using AddCircle.homeomorphCircle_symm_exp (T := (1 : ℝ)) one_ne_zero θ
  simp only [pinchShiftCircle, hexp]
  exact AddCircle.liftIco_zero_coe_apply ⟨h0, h1⟩

private noncomputable def unitDir (z : closedBall (0 : ℂ) 1) : Circle :=
  if h : (z : ℂ) = 0 then (1 : Circle)
  else (⟨(z : ℂ) / (‖(z : ℂ)‖ : ℂ), by
    change (z : ℂ) / (‖(z : ℂ)‖ : ℂ) ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h)]⟩ : Circle)

private lemma unitDir_val_of_ne_zero (z : closedBall (0 : ℂ) 1) (hz : (z : ℂ) ≠ 0) :
    (unitDir z : ℂ) = (z : ℂ) / (‖(z : ℂ)‖ : ℂ) := by
  simp only [unitDir, hz, ↓reduceDIte]

private lemma continuousOn_unitDir :
    ContinuousOn unitDir {z : closedBall (0 : ℂ) 1 | (1 / 2 : ℝ) ≤ ‖(z : ℂ)‖} := by
  let S : Set (closedBall (0 : ℂ) 1) := {z | (1 / 2 : ℝ) ≤ ‖(z : ℂ)‖}
  rw [continuousOn_iff_continuous_domRestrict]
  have hcont : ContinuousOn (fun z : closedBall (0 : ℂ) 1 ↦ (z : ℂ) / (‖(z : ℂ)‖ : ℂ)) S :=
    ContinuousOn.div continuous_subtype_val.continuousOn
      (Complex.continuous_ofReal.comp continuous_subtype_val.norm).continuousOn fun z hz ↦
        Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le (by norm_num) hz).ne'
  refine ((continuousOn_iff_continuous_domRestrict.mp hcont).congr fun z ↦ ?_).subtype_mk _
  have hz0 : (z.1 : ℂ) ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le (by norm_num) z.2).ne'
  exact (unitDir_val_of_ne_zero z.1 hz0).symm

private noncomputable def pinchDiskFun (g : ℕ) (z : closedBall (0 : ℂ) 1) : ℂ :=
  if ‖(z : ℂ)‖ ≤ (1 / 2 : ℝ) then (z : ℂ)
  else (z : ℂ) * Complex.exp (↑(2 * Real.pi * (2 * ‖(z : ℂ)‖ - 1) *
    pinchShiftCircle g (unitDir z)) * Complex.I)

private lemma norm_pinchDiskFun (g : ℕ) (z : closedBall (0 : ℂ) 1) :
    ‖pinchDiskFun g z‖ = ‖(z : ℂ)‖ := by
  unfold pinchDiskFun; split_ifs
  · rfl
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

private noncomputable def pinchDisk (g : ℕ) (z : closedBall (0 : ℂ) 1) : closedBall (0 : ℂ) 1 :=
  ⟨pinchDiskFun g z, by
    rw [mem_closedBall_zero_iff, norm_pinchDiskFun]; exact mem_closedBall_zero_iff.mp z.2⟩

private lemma continuous_pinchDisk {g : ℕ} (hg : 1 ≤ g) : Continuous (pinchDisk g) := by
  refine Continuous.subtype_mk ?_ _
  let S₁ : Set (closedBall (0 : ℂ) 1) := {z | ‖(z : ℂ)‖ ≤ (1 / 2 : ℝ)}
  let S₂ : Set (closedBall (0 : ℂ) 1) := {z | (1 / 2 : ℝ) ≤ ‖(z : ℂ)‖}
  have hc₁ : ContinuousOn (pinchDiskFun g) S₁ :=
    continuous_subtype_val.continuousOn.congr fun z hz ↦ by
      have hz' : ‖(z : ℂ)‖ ≤ (1 / 2 : ℝ) := hz; simp only [pinchDiskFun, hz', ↓reduceIte]
  have hg₂ : ContinuousOn (fun z : closedBall (0 : ℂ) 1 ↦
      (z : ℂ) * Complex.exp (↑(2 * Real.pi * (2 * ‖(z : ℂ)‖ - 1) *
        pinchShiftCircle g (unitDir z)) * Complex.I)) S₂ :=
    continuous_subtype_val.continuousOn.mul (Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.mul
        ((continuousOn_const.mul continuous_subtype_val.norm.continuousOn).sub
          continuousOn_const)).mul
        ((continuous_pinchShiftCircle hg).comp_continuousOn continuousOn_unitDir))).mul
        continuousOn_const))
  have hc₂ : ContinuousOn (pinchDiskFun g) S₂ := hg₂.congr fun z hz ↦ by
    unfold pinchDiskFun; split_ifs with hle
    · simp [le_antisymm hle hz]
    · rfl
  have huniv : S₁ ∪ S₂ = Set.univ := Set.eq_univ_of_forall fun z ↦ le_total ‖(z : ℂ)‖ (1 / 2 : ℝ)
  rw [← continuousOn_univ, ← huniv]
  exact hc₁.union_of_isClosed hc₂ (isClosed_le continuous_subtype_val.norm continuous_const)
    (isClosed_le continuous_const continuous_subtype_val.norm)

private lemma pinchDisk_of_norm_lt_half (g : ℕ) (z : closedBall (0 : ℂ) 1)
    (hz : ‖(z : ℂ)‖ < (1 / 2 : ℝ)) : pinchDisk g z = z :=
  Subtype.ext (by change pinchDiskFun g z = (z : ℂ); simp only [pinchDiskFun, hz.le, ↓reduceIte])

private lemma pinchDisk_polygonCirclePt {g : ℕ} {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) :
    pinchDisk g (polygonCirclePt θ) = polygonCirclePt (θ + pinchShiftBase g θ) := by
  apply Subtype.ext
  change pinchDiskFun g (polygonCirclePt θ) = (polygonCirclePt (θ + pinchShiftBase g θ) : ℂ)
  have hnorm : ‖(polygonCirclePt θ : ℂ)‖ = 1 := by
    rw [polygonCirclePt_val, Complex.norm_exp_ofReal_mul_I]
  have hnot : ¬ (‖(polygonCirclePt θ : ℂ)‖ ≤ (1 / 2 : ℝ)) := by rw [hnorm]; norm_num
  have hne : (polygonCirclePt θ : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
  have hunit : unitDir (polygonCirclePt θ) = Circle.exp (2 * Real.pi * θ) := Subtype.ext <| by
    rw [unitDir_val_of_ne_zero _ hne, hnorm, Complex.ofReal_one, div_one, polygonCirclePt_val,
      Circle.coe_exp]
  simp only [pinchDiskFun, hnot, ↓reduceIte]
  rw [hnorm, hunit, pinchShiftCircle_exp h0 h1, polygonCirclePt_val, polygonCirclePt_val,
    ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma pinchDisk_polygonArc {g : ℕ} (hg2 : 2 ≤ g) (k : Fin (4 * g)) (t : Icc (0 : ℝ) 1) :
    pinchDisk g (polygonArc (4 * g) k t) =
      if hk : k.val < 4 then polygonArc 4 ⟨k.val, hk⟩ t else polygonCirclePt 0 := by
  rw [polygonArc_eq_circlePt]
  have h4g : (0 : ℝ) < (4 * g : ℕ) := by positivity
  set θ : ℝ := ((k.val : ℝ) + t.1) / (4 * g : ℕ)
  have hθ0 : 0 ≤ θ := div_nonneg (add_nonneg (Nat.cast_nonneg _) t.2.1) h4g.le
  by_cases hθ1 : θ = 1
  · have hk4 : ¬ k.val < 4 := by
      have hkt : (k.val : ℝ) + t.1 = (4 * g : ℕ) := (div_eq_one_iff_eq h4g.ne').mp hθ1
      push_cast at hkt; have : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg2
      exact not_lt.mpr (by exact_mod_cast (show (4 : ℝ) ≤ (k.val : ℝ) by linarith [t.2.2]))
    simp only [hk4, ↓reduceDIte, hθ1, show polygonCirclePt 1 = polygonCirclePt 0 by
      simpa using polygonCirclePt_add_one 0, pinchDisk_polygonCirclePt le_rfl zero_lt_one]
    simp [pinchShiftBase]
  · have hθlt : θ < 1 := lt_of_le_of_ne (by
      rw [div_le_one h4g]
      have : (k.val : ℝ) + 1 ≤ (4 * g : ℕ) := by exact_mod_cast k.isLt
      linarith [t.2.2]) hθ1
    rw [pinchDisk_polygonCirclePt hθ0 hθlt]
    split_ifs with hk
    · have hle : ((g : ℝ) - 1) * θ ≤ 1 - θ := by
        have : (k.val : ℝ) + 1 ≤ 4 := by exact_mod_cast hk
        have hgt : (g : ℝ) * θ ≤ 1 := by
          dsimp only [θ]; rw [mul_div_assoc', div_le_one h4g]; push_cast; nlinarith [t.2.2]
        linarith
      rw [show θ + pinchShiftBase g θ = ((k.val : ℝ) + t.1) / (4 : ℕ) by
        rw [pinchShiftBase, min_eq_left hle]; dsimp only [θ]; push_cast; field_simp; ring,
        polygonArc_eq_circlePt]
    · have hge : 1 - θ ≤ ((g : ℝ) - 1) * θ := by
        have : (4 : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast not_lt.mp hk
        have hgt : 1 ≤ (g : ℝ) * θ := by
          dsimp only [θ]; rw [mul_div_assoc', one_le_div h4g]; push_cast; nlinarith [t.2.1]
        linarith
      rw [show θ + pinchShiftBase g θ = 1 by rw [pinchShiftBase, min_eq_right hge]; ring]
      simpa using polygonCirclePt_add_one 0

private lemma orientableWord_getElem_lt_four {g : ℕ} (hg : 1 ≤ g) {k : ℕ} (hk : k < 4) :
    (orientableWord g)[k]'(by simp; omega) = (orientableWord 1)[k]'(by simp; omega) := by
  have hsplit : orientableWord g =
      orientableWord 1 ++ ((List.range' 1 (g - 1)).flatMap fun i ↦
        [(2 * i, true), (2 * i + 1, true), (2 * i, false), (2 * i + 1, false)]) := by
    rw [orientableWord_def, orientableWord_def,
      show List.range g = 0 :: List.range' 1 (g - 1) by
        cases g with
        | zero => omega
        | succ m => rw [List.range_eq_range', Nat.add_sub_cancel, List.range'_succ],
      List.flatMap_cons]
    simp [List.range_one]
  simp only [hsplit, List.getElem_append_left (by simp; omega : k < (orientableWord 1).length)]

private lemma orientableWord_label_lt_two_iff {g : ℕ} {k : ℕ} (hk : k < (orientableWord g).length) :
    ((orientableWord g)[k]'hk).1 < 2 ↔ k < 4 := by
  have hidx : ∀ m (j : ℕ) (hj : j < 4 * m),
      ((orientableWord m)[j]'(by simpa using hj)).1 = 2 * (j / 4) + (j % 4) % 2 := by
    intro m; induction m with
    | zero => intro j hj; omega
    | succ m ih =>
      intro j hj
      have hstep : orientableWord (m + 1) = orientableWord m ++
          [(2 * m, true), (2 * m + 1, true), (2 * m, false), (2 * m + 1, false)] := by
        rw [orientableWord_def, orientableWord_def, List.range_succ, List.flatMap_append]; simp
      by_cases hjm : j < 4 * m
      · simp only [hstep, List.getElem_append_left (by simp; omega : j < (orientableWord m).length)]
        exact ih j hjm
      · simp only [hstep,
          List.getElem_append_right (by simp; omega : (orientableWord m).length ≤ j),
          orientableWord_length, show j / 4 = m by omega]
        rcases (show j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 by omega) with
          h | h | h | h <;> simp [show j - 4 * m = j % 4 by omega, h]
  rw [hidx g k (by simpa using hk)]; omega

private lemma polygonRel_pinchDisk {g : ℕ} (hg2 : 2 ≤ g) {x y : closedBall (0 : ℂ) 1}
    (h : polygonRel (orientableWord g) x y) :
    Relation.EqvGen (polygonRel (orientableWord 1)) (pinchDisk g x) (pinchDisk g y) := by
  rw [polygonRel_def] at h; rcases h with ⟨k₁, k₂, t, hne, hlab, rfl, rfl⟩
  have hlen := orientableWord_length g; have hlen1 := orientableWord_length 1
  by_cases hk1 : k₁.val < 4
  · have hk2 : k₂.val < 4 := by
      rw [← orientableWord_label_lt_two_iff k₂.isLt, ← hlab,
        orientableWord_label_lt_two_iff k₁.isLt]; exact hk1
    have h1 := orientableWord_getElem_lt_four (by omega : 1 ≤ g) hk1
    have h2 := orientableWord_getElem_lt_four (by omega : 1 ≤ g) hk2
    let j₁ : Fin (orientableWord 1).length := ⟨k₁.val, by rw [hlen1]; exact hk1⟩
    let j₂ : Fin (orientableWord 1).length := ⟨k₂.val, by rw [hlen1]; exact hk2⟩
    refine Relation.EqvGen.rel _ _ ((polygonRel_def _ _ _).mpr ⟨j₁, j₂, t,
      fun heq ↦ hne (Fin.ext (by simpa [j₁, j₂] using congrArg Fin.val heq)),
      by rw [← h1, ← h2]; exact hlab, ?_, ?_⟩)
    · rw [polygonArc_cast hlen, pinchDisk_polygonArc hg2]
      simp only [Fin.val_cast, hk1, ↓reduceDIte]
      exact (polygonArc_cast hlen1 j₁ t).symm
    · rw [← h1, ← h2]; split_ifs <;>
        (rw [polygonArc_cast hlen, pinchDisk_polygonArc hg2]
         simp only [Fin.val_cast, hk2, ↓reduceDIte]; exact (polygonArc_cast hlen1 j₂ _).symm)
  · have hk2 : ¬ k₂.val < 4 := fun hlt ↦ hk1 <| by
      rw [← orientableWord_label_lt_two_iff k₁.isLt, hlab,
        orientableWord_label_lt_two_iff k₂.isLt]; exact hlt
    rw [polygonArc_cast hlen, pinchDisk_polygonArc hg2]; simp only [Fin.val_cast, hk1, ↓reduceDIte]
    split_ifs <;>
      (rw [polygonArc_cast hlen, pinchDisk_polygonArc hg2]
       simp only [Fin.val_cast, hk2, ↓reduceDIte]; exact Relation.EqvGen.refl _)

private lemma polygonQuotientMk_eq_of_norm_lt_one {w : List (ℕ × Bool)}
    {x y : closedBall (0 : ℂ) 1} (hx : ‖(x : ℂ)‖ < 1)
    (heq : polygonQuotientMk w x = polygonQuotientMk w y) : x = y := by
  have hrel : ∀ {a b}, Relation.EqvGen (polygonRel w) a b →
      a = b ∨ (‖(a : ℂ)‖ = 1 ∧ ‖(b : ℂ)‖ = 1) := by
    intro a b h; induction h with
    | rel _ _ hab =>
      right; rw [polygonRel_def] at hab; rcases hab with ⟨_, _, _, -, -, rfl, rfl⟩
      refine ⟨by rw [polygonArc_eq_circlePt, polygonCirclePt_val, Complex.norm_exp_ofReal_mul_I],
        by split_ifs <;>
          rw [polygonArc_eq_circlePt, polygonCirclePt_val, Complex.norm_exp_ofReal_mul_I]⟩
    | refl _ => exact Or.inl rfl
    | symm _ _ _ ih => rcases ih with rfl | ⟨h1, h2⟩ <;> [exact Or.inl rfl; exact Or.inr ⟨h2, h1⟩]
    | trans _ _ _ _ _ ih1 ih2 =>
      rcases ih1 with rfl | ⟨h1, _⟩
      · exact ih2
      · rcases ih2 with rfl | ⟨_, h2⟩ <;> exact Or.inr ⟨h1, by assumption⟩
  rcases hrel ((polygonQuotientMk_eq_iff w x y).mp heq) with rfl | ⟨h1, _⟩
  · rfl
  · linarith

private lemma isOpenEmbedding_polygonQuotientMk_openHalf (w : List (ℕ × Bool)) :
    IsOpenEmbedding (fun z : {z : closedBall (0 : ℂ) 1 // ‖(z : ℂ)‖ < (1 / 2 : ℝ)} ↦
      polygonQuotientMk w z.1) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((isQuotientMap_polygonQuotientMk w).continuous.comp continuous_subtype_val)
    (fun a b hab ↦
      Subtype.ext (polygonQuotientMk_eq_of_norm_lt_one (lt_trans a.2 (by norm_num)) hab))
    fun V hV ↦ ?_
  rw [← (isQuotientMap_polygonQuotientMk w).isOpen_preimage]
  have hpre : polygonQuotientMk w ⁻¹'
      ((fun z : {z : closedBall (0 : ℂ) 1 // ‖(z : ℂ)‖ < (1 / 2 : ℝ)} ↦
        polygonQuotientMk w z.1) '' V) = Subtype.val '' V := by
    ext y; constructor
    · rintro ⟨z, hzV, hzeq⟩
      exact ⟨z, hzV, polygonQuotientMk_eq_of_norm_lt_one (lt_trans z.2 (by norm_num)) hzeq⟩
    · rintro ⟨z, hzV, rfl⟩; exact ⟨z, hzV, rfl⟩
  rw [hpre]
  exact (isOpen_lt continuous_subtype_val.norm continuous_const).isOpenEmbedding_subtypeVal
    |>.isOpenMap V hV

private lemma pinchDisk_factors {g : ℕ} (hg2 : 2 ≤ g) :
    Function.FactorsThrough (fun z ↦ polygonQuotientMk (orientableWord 1) (pinchDisk g z))
      (polygonQuotientMk (orientableWord g)) := by
  intro x y hxy
  have hrel := (polygonQuotientMk_eq_iff (orientableWord g) x y).mp hxy
  clear hxy; rw [polygonQuotientMk_eq_iff]
  induction hrel with
  | rel _ _ hab => exact polygonRel_pinchDisk hg2 hab
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private lemma exists_evalFundamentalClass_integralCup_ne_zero_hyperbolicSurface
    {g : ℕ} (hg2 : 2 ≤ g)
    (oH : TauCeti.HomologicalOrientation (TauCeti.UpperHalfPlane.HyperbolicSurface hg2) ℂ 2) :
    ∃ α β : (TopCat.of (TauCeti.UpperHalfPlane.HyperbolicSurface hg2)).integralCohomology 1,
      oH.evalFundamentalClass Complex.finrank_real_complex (ModuleCat.of ℤ ℤ)
        (ContinuousMap.id (TauCeti.UpperHalfPlane.HyperbolicSurface hg2))
        ((TopCat.of (TauCeti.UpperHalfPlane.HyperbolicSurface hg2)).integralCup
          1 1 2 rfl α β) ≠ 0 := by
  have : NeZero g := ⟨by omega⟩
  let qG : C(closedBall (0 : ℂ) 1, PolygonQuotient (orientableWord g)) :=
    ⟨polygonQuotientMk (orientableWord g), (isQuotientMap_polygonQuotientMk _).continuous⟩
  have hqG : IsQuotientMap qG := isQuotientMap_polygonQuotientMk (orientableWord g)
  let f1 : C(closedBall (0 : ℂ) 1, PolygonQuotient (orientableWord 1)) :=
    ⟨fun z ↦ polygonQuotientMk (orientableWord 1) (pinchDisk g z),
      (isQuotientMap_polygonQuotientMk (orientableWord 1)).continuous.comp
        (continuous_pinchDisk (by omega : 1 ≤ g))⟩
  let pinchQuot : C(PolygonQuotient (orientableWord g), PolygonQuotient (orientableWord 1)) :=
    hqG.lift f1 (pinchDisk_factors hg2)
  have hpinchQuot (z : closedBall (0 : ℂ) 1) :
      pinchQuot (polygonQuotientMk (orientableWord g) z) =
        polygonQuotientMk (orientableWord 1) (pinchDisk g z) :=
    DFunLike.congr_fun (hqG.lift_comp f1 (pinchDisk_factors hg2)) z
  let eH : PolygonQuotient (orientableWord g) ≃ₜ TauCeti.UpperHalfPlane.HyperbolicSurface hg2 :=
    TauCeti.UpperHalfPlane.polygonQuotientOrientableHomeomorphHyperbolicSurface hg2
  obtain ⟨eT⟩ := polygonQuotient_orientableWord_one_homeomorph
  let pinchSurf : C(TauCeti.UpperHalfPlane.HyperbolicSurface hg2, Circle × Circle) :=
    (eT : C(PolygonQuotient (orientableWord 1), Circle × Circle)).comp
      (pinchQuot.comp (eH.symm : C(TauCeti.UpperHalfPlane.HyperbolicSurface hg2,
        PolygonQuotient (orientableWord g))))
  let z0 : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  let x0 := eH (polygonQuotientMk (orientableWord g) z0)
  have hfib : pinchSurf ⁻¹' {pinchSurf x0} = {x0} := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ rfl⟩
    obtain ⟨z, hz⟩ := (isQuotientMap_polygonQuotientMk (orientableWord g)).surjective (eH.symm x)
    have h2 : pinchQuot (eH.symm x) = pinchQuot (eH.symm x0) := eT.injective hx
    rw [← hz, hpinchQuot, show eH.symm x0 = polygonQuotientMk (orientableWord g) z0 by simp [x0],
      hpinchQuot, pinchDisk_of_norm_lt_half g z0 (by simp [z0])] at h2
    have hdz : z0 = pinchDisk g z := polygonQuotientMk_eq_of_norm_lt_one (by simp [z0]) h2.symm
    have hnormz : ‖(z : ℂ)‖ = 0 := by
      rw [← norm_pinchDiskFun g z]
      simpa [pinchDisk, z0] using congrArg (fun w : closedBall (0 : ℂ) 1 ↦ ‖(w : ℂ)‖) hdz.symm
    have hz0 : z = z0 := Subtype.ext (norm_eq_zero.mp hnormz)
    subst hz0; simpa [x0] using (congrArg eH hz).symm
  let U := {z : closedBall (0 : ℂ) 1 // ‖(z : ℂ)‖ < (1 / 2 : ℝ)}
  let embG : U → TauCeti.UpperHalfPlane.HyperbolicSurface hg2 :=
    fun u ↦ eH (polygonQuotientMk (orientableWord g) u.1)
  let emb1 : U → Circle × Circle := fun u ↦ eT (polygonQuotientMk (orientableWord 1) u.1)
  have hEmbG : IsOpenEmbedding embG :=
    eH.isOpenEmbedding.comp (isOpenEmbedding_polygonQuotientMk_openHalf (orientableWord g))
  have hEmb1 : IsOpenEmbedding emb1 :=
    eT.isOpenEmbedding.comp (isOpenEmbedding_polygonQuotientMk_openHalf (orientableWord 1))
  have hloc : IsLocalHomeomorphOn pinchSurf (Set.range embG) := by
    rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
    intro x hx; refine ⟨Set.range embG, hEmbG.isOpen_range.mem_nhds hx, ?_⟩
    let eR : Set.range embG ≃ₜ U := hEmbG.isEmbedding.toHomeomorph.symm
    have hcomp : (Set.range embG).domRestrict pinchSurf = emb1 ∘ eR := by
      funext ⟨_, u, rfl⟩
      change eT (pinchQuot (eH.symm (embG u))) = emb1 (eR ⟨embG u, ⟨u, rfl⟩⟩)
      rw [show eR ⟨embG u, ⟨u, rfl⟩⟩ = u from hEmbG.isEmbedding.toHomeomorph.symm_apply_apply u]
      simp only [embG, emb1, Homeomorph.symm_apply_apply, hpinchQuot,
        pinchDisk_of_norm_lt_half g u.1 u.2]
    rw [hcomp]; exact hEmb1.comp eR.isOpenEmbedding
  let eU : (Circle × Circle) ≃ₜ (Fin 2 → AddCircle (1 : ℝ)) :=
    TauCeti.circleProdHomeomorphUnitAddTorus
  have : Fact ((1 : ℝ) ≠ 0) := ⟨one_ne_zero⟩
  obtain ⟨csU, ⟨oU⟩⟩ :=
    TauCeti.HomologicalOrientation.exists_chartedSpace_homologicalOrientation_pi_addCircle_of_pos
      1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
  let _ : ChartedSpace (Fin 2 → ℝ) (Fin 2 → AddCircle (1 : ℝ)) := csU
  let _ : ChartedSpace (Fin 2 → ℝ) (Circle × Circle) := eU.symm.chartedSpace
  let oT : TauCeti.HomologicalOrientation (Circle × Circle) (Fin 2 → ℝ) 2 :=
    oU.comap eU.isOpenEmbedding
  have hE_T : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
  have hdeg := oH.degree_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn oT
    Complex.finrank_real_complex hE_T pinchSurf.continuous.isProperMap hfib hloc
    ⟨⟨z0, by simp [z0]⟩, rfl⟩
  obtain ⟨α, β, hne⟩ := exists_evalFundamentalClass_integralCup_ne_zero_torus oT hE_T
  refine ⟨TopCat.singularCohomologyMap (TopCat.ofHom pinchSurf) 1 α,
    TopCat.singularCohomologyMap (TopCat.ofHom pinchSurf) 1 β, ?_⟩
  rw [TopCat.integralCup_naturality,
    oH.evalFundamentalClass_id_singularCohomologyMap_eq_degree_smul Complex.finrank_real_complex
      (ModuleCat.of ℤ ℤ) oT hE_T pinchSurf]
  rcases hdeg with hd | hd <;> simp [hd, hne]

end PolygonalPinch

/-! ### 3. Unipotent Rigidity and Orientation-Character Identification -/

section OrientationIdentification

open Homeomorph.MappingClassGroup TauCeti TauCeti.SurfaceGroup.Orientable

private lemma exists_evalFundamentalClass_integralCup_ne_zero_of_homeomorph
    {S T E F : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [TopologicalSpace T] [T2Space T] [CompactSpace T] [PathConnectedSpace T]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F T]
    (oS : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    (oT : TauCeti.HomologicalOrientation T F 2) (hF : Module.finrank ℝ F = 2) (e : S ≃ₜ T)
    (hT : ∃ α β : (TopCat.of T).integralCohomology 1,
      oT.evalFundamentalClass hF (ModuleCat.of ℤ ℤ) (ContinuousMap.id T)
        ((TopCat.of T).integralCup 1 1 2 rfl α β) ≠ 0) :
    ∃ α β : (TopCat.of S).integralCohomology 1,
      oS.evalFundamentalClass hE (ModuleCat.of ℤ ℤ) (ContinuousMap.id S)
        ((TopCat.of S).integralCup 1 1 2 rfl α β) ≠ 0 := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty S)
  let f : C(S, T) := (e : C(S, T))
  have hloc : IsLocalHomeomorphOn f Set.univ := by
    rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
    exact fun _ _ ↦ ⟨Set.univ, Filter.univ_mem,
      e.isOpenEmbedding.comp (Homeomorph.Set.univ S).isOpenEmbedding⟩
  have hdeg := oS.degree_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn oT hE hF
    f.continuous.isProperMap (by ext y; simp [f, e.injective.eq_iff]) hloc (Set.mem_univ x₀)
  obtain ⟨α, β, hne⟩ := hT
  refine ⟨TopCat.singularCohomologyMap (TopCat.ofHom f) 1 α,
    TopCat.singularCohomologyMap (TopCat.ofHom f) 1 β, ?_⟩
  rw [TopCat.integralCup_naturality,
    oS.evalFundamentalClass_id_singularCohomologyMap_eq_degree_smul hE (ModuleCat.of ℤ ℤ) oT hF f]
  rcases hdeg with hd | hd <;> simp [hd, hne]

private lemma exists_evalFundamentalClass_integralCup_ne_zero_of_surface
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    (hg : 1 ≤ TauCeti.surfaceGenus S) :
    ∃ α β : (TopCat.of S).integralCohomology 1,
      o.evalFundamentalClass hE (ModuleCat.of ℤ ℤ) (ContinuousMap.id S)
        ((TopCat.of S).integralCup 1 1 2 rfl α β) ≠ 0 := by
  rcases exists_torus_or_hyperbolicSurface_homeomorph hE ⟨o⟩ hg with ⟨⟨e⟩⟩ | ⟨g, hg2, ⟨e⟩⟩
  · let _ : ChartedSpace E (Circle × Circle) := e.chartedSpace
    let oT : TauCeti.HomologicalOrientation (Circle × Circle) E 2 := o.comap e.symm.isOpenEmbedding
    exact exists_evalFundamentalClass_integralCup_ne_zero_of_homeomorph o hE oT hE e
      (exists_evalFundamentalClass_integralCup_ne_zero_torus oT hE)
  · obtain ⟨oH⟩ := TauCeti.UpperHalfPlane.nonempty_homologicalOrientation_hyperbolicSurface hg2
    exact exists_evalFundamentalClass_integralCup_ne_zero_of_homeomorph o hE oH
      Complex.finrank_real_complex e
      (exists_evalFundamentalClass_integralCup_ne_zero_hyperbolicSurface hg2 oH)

private noncomputable def h1AddEquiv {S : Type} [TopologicalSpace S] [PathConnectedSpace S]
    {g : ℕ} (x₀ : S) (eπ : FundamentalGroup S x₀ ≃* TauCeti.SurfaceGroup.Orientable g 0) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S) ≃+ (Fin (g + g) → ℤ) :=
  let iso1 := singularHomologyOneIso (TopCat.of S)
  let eIso : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S) ≃+
      ((TauCeti.singularChains ℤ).obj (TopCat.of S)).homology 1 :=
    { toFun := iso1.hom.hom, invFun := iso1.inv.hom
      left_inv := fun z ↦ ConcreteCategory.congr_hom iso1.hom_inv_id z
      right_inv := fun z ↦ ConcreteCategory.congr_hom iso1.inv_hom_id z
      map_add' := map_add iso1.hom.hom }
  (eIso.trans (TauCeti.HurewiczOne.hurewiczHomologyAddEquiv x₀).symm).trans
    (eπ.abelianizationCongr.toAdditive.trans (abelianizationFinAddEquiv g))

private lemma h1AddEquiv_map_homeomorph {S : Type} [TopologicalSpace S] [PathConnectedSpace S]
    {g : ℕ} (x₀ : S) (eπ : FundamentalGroup S x₀ ≃* TauCeti.SurfaceGroup.Orientable g 0)
    (f : S ≃ₜ S)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)) :
    h1AddEquiv x₀ eπ ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (f : C(S, S)))) z) =
      (surfaceGroupAbMatrixHom g
        (MulAut.OutAut.congr eπ
          (toOutFundamentalGroup x₀ (Homeomorph.MappingClassGroup.mk f)))).val *ᵥ
        h1AddEquiv x₀ eπ z := by
  let γ := PathConnectedSpace.somePath x₀ (f x₀)
  let φS := Homeomorph.fundamentalGroupAutOfPath f γ
  let φ : MulAut (TauCeti.SurfaceGroup.Orientable g 0) := eπ.symm.trans (φS.trans eπ)
  have hout :
      MulAut.OutAut.congr eπ (toOutFundamentalGroup x₀ (Homeomorph.MappingClassGroup.mk f)) =
        MulAut.outAutMk (TauCeti.SurfaceGroup.Orientable g 0) φ := by
    rw [toOutFundamentalGroup_mk_eq_outAutMk f γ, MulAut.outAutMk_apply, MulAut.OutAut.congr_mk]
    rfl
  rw [hout, surfaceGroupAbMatrixHom_outAutMk_mulVec]
  let iso1 := singularHomologyOneIso (TopCat.of S)
  let F1 := (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))
  have hnat_iso := ConcreteCategory.congr_hom
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).map uliftIntModuleIso.hom).naturality
      (TopCat.ofHom (f : C(S, S)))) z
  let a : Group.Abelianization (FundamentalGroup S x₀) :=
    ((TauCeti.HurewiczOne.hurewiczHomologyAddEquiv x₀).symm (iso1.hom.hom z)).toMul
  have hmap_hur : (HomologicalComplex.homologyMap ((TauCeti.singularChains ℤ).map
        (TopCat.ofHom (f : C(S, S)))) 1).hom (iso1.hom.hom z) =
      TauCeti.HurewiczOne.hurewiczHomologyAddEquiv x₀
        (Additive.ofMul (Group.Abelianization.map φS.toMonoidHom a)) := by
    rw [((TauCeti.HurewiczOne.hurewiczHomologyAddEquiv x₀).apply_symm_apply (iso1.hom.hom z)).symm]
    change (HomologicalComplex.homologyMap ((TauCeti.singularChains ℤ).map
          (TopCat.ofHom (f : C(S, S)))) 1).hom
        (TauCeti.HurewiczOne.hurewiczHomologyAddEquiv x₀ (Additive.ofMul a)) = _
    rw [TauCeti.HurewiczOne.homologyMap_hurewiczHomologyAddEquiv]
    induction a using QuotientGroup.induction_on with | H α =>
    change TauCeti.HurewiczOne.hurewiczHomologyAddEquiv (f x₀)
        (Additive.ofMul (Group.Abelianization.map (FundamentalGroup.map (f : C(S, S)) x₀)
          (Group.Abelianization.of α))) =
      TauCeti.HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of S) x₀
        (Additive.ofMul (Group.Abelianization.map φS.toMonoidHom (Group.Abelianization.of α)))
    rw [Group.Abelianization.map_of, Group.Abelianization.map_of,
      ← TauCeti.HurewiczOne.hurewiczHomologyAddEquiv_fundamentalGroupMulEquivOfPath
        (X := TopCat.of S) γ.symm (FundamentalGroup.map (f : C(S, S)) x₀ α)]
    simp [φS, Homeomorph.fundamentalGroupAutOfPath_apply]
  have h1 : h1AddEquiv x₀ eπ ((F1.map (TopCat.ofHom (f : C(S, S)))) z) =
      abelianizationFinAddEquiv g (Additive.ofMul (Group.Abelianization.map eπ.toMonoidHom
        (Group.Abelianization.map φS.toMonoidHom a))) := by
    change abelianizationFinAddEquiv g (Additive.ofMul (Group.Abelianization.map eπ.toMonoidHom
      (((TauCeti.HurewiczOne.hurewiczHomologyAddEquiv x₀).symm
        (iso1.hom.hom ((F1.map (TopCat.ofHom (f : C(S, S)))) z))).toMul))) = _
    rw [show iso1.hom.hom ((F1.map (TopCat.ofHom (f : C(S, S)))) z) =
      (HomologicalComplex.homologyMap ((TauCeti.singularChains ℤ).map
        (TopCat.ofHom (f : C(S, S)))) 1).hom (iso1.hom.hom z) from hnat_iso,
      hmap_hur, AddEquiv.symm_apply_apply, toMul_ofMul]
  change h1AddEquiv x₀ eπ ((F1.map (TopCat.ofHom (f : C(S, S)))) z) =
    abEnd g φ (abelianizationFinAddEquiv g
      (Additive.ofMul (Group.Abelianization.map eπ.toMonoidHom a)))
  rw [h1]
  induction a using QuotientGroup.induction_on with | H α =>
  change abelianizationFinAddEquiv g (Additive.ofMul (Group.Abelianization.map eπ.toMonoidHom
      (Group.Abelianization.map φS.toMonoidHom (Group.Abelianization.of α)))) =
    abEnd g φ (abelianizationFinAddEquiv g (Additive.ofMul
      (Group.Abelianization.map eπ.toMonoidHom (Group.Abelianization.of α))))
  rw [Group.Abelianization.map_of, Group.Abelianization.map_of, Group.Abelianization.map_of,
    abelianizationFinAddEquiv_ofMul_of, abelianizationFinAddEquiv_ofMul_of, abEnd_apply_toAdd]
  simp [φ]

private noncomputable def cohomMap {S : Type} [TopologicalSpace S] [PathConnectedSpace S]
    {g : ℕ} (x₀ : S) (eπ : FundamentalGroup S x₀ ≃* TauCeti.SurfaceGroup.Orientable g 0) :
    (Fin (g + g) → ℤ) → (TopCat.of S).integralCohomology 1 := fun u ↦
  let fAdd : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S) →+ ℤ :=
    { toFun := fun z ↦ u ⬝ᵥ h1AddEquiv x₀ eπ z
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp [dotProduct_add] }
  (Equiv.ofBijective _ (singularKronecker_one_bijective (TopCat.of S))).symm
    (ModuleCat.ofHom (intLinearOfAdd fAdd))

private lemma singularKronecker_cohomMap {S : Type} [TopologicalSpace S] [PathConnectedSpace S]
    {g : ℕ} (x₀ : S) (eπ : FundamentalGroup S x₀ ≃* TauCeti.SurfaceGroup.Orientable g 0)
    (u : Fin (g + g) → ℤ)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)) :
    ((TopCat.of S).singularKronecker (R := ModuleCat.of ℤ (ULift.{0} ℤ))
      (M := ModuleCat.of ℤ ℤ) ℤ 1 (cohomMap x₀ eπ u)).hom z = u ⬝ᵥ h1AddEquiv x₀ eπ z :=
  ConcreteCategory.congr_hom
    ((Equiv.ofBijective _ (singularKronecker_one_bijective (TopCat.of S))).apply_symm_apply _) z

private lemma cohomMap_add {S : Type} [TopologicalSpace S] [PathConnectedSpace S]
    {g : ℕ} (x₀ : S) (eπ : FundamentalGroup S x₀ ≃* TauCeti.SurfaceGroup.Orientable g 0)
    (u v : Fin (g + g) → ℤ) :
    cohomMap x₀ eπ (u + v) = cohomMap x₀ eπ u + cohomMap x₀ eπ v := by
  apply (singularKronecker_one_bijective (TopCat.of S)).1; ext z
  rw [singularKronecker_cohomMap, ConcreteCategory.congr_hom
    (((TopCat.of S).singularKronecker (R := ModuleCat.of ℤ (ULift.{0} ℤ))
      (M := ModuleCat.of ℤ ℤ) ℤ 1).map_add (cohomMap x₀ eπ u) (cohomMap x₀ eπ v)) z]
  simp only [ModuleCat.hom_add, LinearMap.add_apply, add_dotProduct]
  rw [singularKronecker_cohomMap, singularKronecker_cohomMap]

private lemma cohomMap_zero {S : Type} [TopologicalSpace S] [PathConnectedSpace S]
    {g : ℕ} (x₀ : S) (eπ : FundamentalGroup S x₀ ≃* TauCeti.SurfaceGroup.Orientable g 0) :
    cohomMap x₀ eπ 0 = 0 := by
  apply (singularKronecker_one_bijective (TopCat.of S)).1; ext z
  rw [singularKronecker_cohomMap, map_zero]; simp

private lemma cohomMap_surjective {S : Type} [TopologicalSpace S] [PathConnectedSpace S]
    {g : ℕ} (x₀ : S) (eπ : FundamentalGroup S x₀ ≃* TauCeti.SurfaceGroup.Orientable g 0) :
    Function.Surjective (cohomMap x₀ eπ) := by
  intro α
  let u : Fin (g + g) → ℤ := fun i ↦
    ((TopCat.of S).singularKronecker ℤ 1 α).hom ((h1AddEquiv x₀ eπ).symm (Pi.single i 1))
  refine ⟨u, (singularKronecker_one_bijective (TopCat.of S)).1 ?_⟩; ext z
  rw [singularKronecker_cohomMap]
  let w := h1AddEquiv x₀ eπ z
  have hz : z = ∑ i : Fin (g + g), w i • (h1AddEquiv x₀ eπ).symm (Pi.single i 1) := by
    apply (h1AddEquiv x₀ eπ).injective
    rw [map_sum]; simp only [map_zsmul, AddEquiv.apply_symm_apply]
    ext j; simp [w, Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hz]
  rw [map_sum]; simp only [dotProduct, w, mul_comm (u _)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [u]

private lemma singularCohomologyMap_cohomMap {S : Type} [TopologicalSpace S] [PathConnectedSpace S]
    {g : ℕ} (x₀ : S) (eπ : FundamentalGroup S x₀ ≃* TauCeti.SurfaceGroup.Orientable g 0)
    (f : S ≃ₜ S) (u : Fin (g + g) → ℤ) :
    TopCat.singularCohomologyMap (TopCat.ofHom (f : C(S, S))) 1 (cohomMap x₀ eπ u) =
      cohomMap x₀ eπ
        ((surfaceGroupAbMatrixHom g
          (MulAut.OutAut.congr eπ (toOutFundamentalGroup x₀
            (Homeomorph.MappingClassGroup.mk f)))).valᵀ *ᵥ u) := by
  apply (singularKronecker_one_bijective (TopCat.of S)).1
  rw [TopCat.singularKronecker_naturality]; ext z
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [singularKronecker_cohomMap, singularKronecker_cohomMap,
    h1AddEquiv_map_homeomorph x₀ eπ f z, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma transpose_symplecticTransvection_JFin (g : ℕ) (v : Fin (g + g) → ℤ) :
    (((GLSymplecticFin.symplecticTransvection (JFin g ℤ *ᵥ v) (-1) :
        GLSymplecticFin g ℤ) : GL (Fin (g + g)) ℤ) :
        Matrix (Fin (g + g)) (Fin (g + g)) ℤ)ᵀ =
      (((GLSymplecticFin.symplecticTransvection v 1 :
        GLSymplecticFin g ℤ) : GL (Fin (g + g)) ℤ) :
        Matrix (Fin (g + g)) (Fin (g + g)) ℤ) := by
  rw [GLSymplecticFin.coe_symplecticTransvection, GLSymplecticFin.coe_symplecticTransvection]
  ext i j
  simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, neg_one_mul, one_mul, eq_comm (a := j) (b := i)]
  have h1 : ((JFin g ℤ *ᵥ v) ᵥ* JFin g ℤ) i = v i := by
    rw [← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, JFin_transpose, Matrix.neg_mul,
      JFin_mul_self, neg_neg, Matrix.vecMul_one]
  have h2 : (JFin g ℤ *ᵥ v) j = -(v ᵥ* JFin g ℤ) j := by
    have h := congrFun (Matrix.vecMul_transpose (JFin g ℤ) v) j
    rw [JFin_transpose, Matrix.vecMul_neg] at h; simpa [Pi.neg_apply] using h.symm
  rw [h1, h2]; ring

private lemma jFin_castAdd_natAdd (g : ℕ) (i j : Fin g) :
    JFin g ℤ (Fin.castAdd g i) (Fin.natAdd g j) = if i = j then -1 else 0 := by
  rw [JFin_eq_submatrix, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd]
  by_cases h : i = j <;> simp [Matrix.J, h]

private lemma alternating_rigidity_of_transvection_invariant {g : ℕ} (hg : 1 ≤ g)
    (Ω : (Fin (g + g) → ℤ) →ₗ[ℤ] (Fin (g + g) → ℤ) →ₗ[ℤ] ℤ)
    (hAlt : ∀ x, Ω x x = 0)
    (hB : ∀ v x y,
      (v ⬝ᵥ (JFin g ℤ *ᵥ y)) * Ω x v + (v ⬝ᵥ (JFin g ℤ *ᵥ x)) * Ω v y = 0) :
    ∃ c : ℤ, ∀ x y, Ω x y = c * (x ⬝ᵥ (JFin g ℤ *ᵥ y)) := by
  have hSkew : ∀ x y, Ω x y = -Ω y x := fun x y ↦ by
    have h := hAlt (x + y)
    simp only [map_add, LinearMap.add_apply, hAlt, zero_add, add_zero] at h; linarith
  let e : Fin g → Fin (g + g) → ℤ := fun i ↦ Pi.single (Fin.castAdd g i) 1
  let f : Fin g → Fin (g + g) → ℤ := fun i ↦ Pi.single (Fin.natAdd g i) 1
  have hdot (p q : Fin (g + g)) :
      Pi.single p (1 : ℤ) ⬝ᵥ (JFin g ℤ *ᵥ Pi.single q 1) = JFin g ℤ p q := by simp [mulVec_single]
  have hω_ee (i j : Fin g) : e i ⬝ᵥ (JFin g ℤ *ᵥ e j) = 0 := by
    rw [hdot, JFin_eq_submatrix, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_castAdd]; simp [Matrix.J]
  have hω_ff (i j : Fin g) : f i ⬝ᵥ (JFin g ℤ *ᵥ f j) = 0 := by
    rw [hdot, JFin_eq_submatrix, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_natAdd,
      finSumFinEquiv_symm_apply_natAdd]; simp [Matrix.J]
  have hω_ef (i j : Fin g) : e i ⬝ᵥ (JFin g ℤ *ᵥ f j) = if i = j then -1 else 0 :=
    (hdot _ _).trans (jFin_castAdd_natAdd g i j)
  have hω_fe (i j : Fin g) : f i ⬝ᵥ (JFin g ℤ *ᵥ e j) = if i = j then 1 else 0 := by
    rw [hdot, JFin_eq_submatrix, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_natAdd,
      finSumFinEquiv_symm_apply_castAdd]; simp [Matrix.J, Matrix.one_apply]
  have hvanish : ∀ a b y, (b ⬝ᵥ (JFin g ℤ *ᵥ a)) = 0 →
      (b ⬝ᵥ (JFin g ℤ *ᵥ y) = 1 ∨ b ⬝ᵥ (JFin g ℤ *ᵥ y) = -1) → Ω a b = 0 := by
    intro a b y hba hby; have h := hB b a y; rw [hba, zero_mul, add_zero] at h
    rcases hby with h1 | h1 <;> rw [h1] at h <;> linarith
  have hΩ_ee (i j : Fin g) : Ω (e i) (e j) = 0 :=
    hvanish (e i) (e j) (f j) (hω_ee j i) (Or.inr (by simp [hω_ef]))
  have hΩ_ff (i j : Fin g) : Ω (f i) (f j) = 0 :=
    hvanish (f i) (f j) (e j) (hω_ff j i) (Or.inl (by simp [hω_fe]))
  have hΩ_ef_ne (i j : Fin g) (hij : i ≠ j) : Ω (e i) (f j) = 0 :=
    hvanish (e i) (f j) (e j) (by simp [hω_fe, hij.symm]) (Or.inl (by simp [hω_fe]))
  let i0 : Fin g := ⟨0, hg⟩
  have hΩ_diag (i : Fin g) : Ω (e i) (f i) = Ω (e i0) (f i0) := by
    by_cases hi : i = i0
    · rw [hi]
    · have h := hB (e i + e i0) (f i) (f i0)
      rw [show (e i + e i0) ⬝ᵥ (JFin g ℤ *ᵥ f i0) = -1 by
          rw [add_dotProduct, hω_ef, hω_ef]; simp [hi],
        show (e i + e i0) ⬝ᵥ (JFin g ℤ *ᵥ f i) = -1 by
          rw [add_dotProduct, hω_ef, hω_ef]; simp [Ne.symm hi],
        show Ω (f i) (e i + e i0) = -Ω (e i) (f i) by
          rw [map_add, hSkew (f i) (e i), hSkew (f i) (e i0), hΩ_ef_ne i0 i (Ne.symm hi),
            neg_zero, add_zero],
        show Ω (e i + e i0) (f i0) = Ω (e i0) (f i0) by
          rw [map_add, LinearMap.add_apply, hΩ_ef_ne i i0 hi, zero_add]] at h
      linarith
  refine ⟨-Ω (e i0) (f i0), fun x y ↦ ?_⟩
  have hexp (z : Fin (g + g) → ℤ) : z = ∑ k : Fin (g + g), z k • Pi.single k (1 : ℤ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hbasis : ∀ p q : Fin (g + g),
      Ω (Pi.single p 1) (Pi.single q 1) =
        (-Ω (e i0) (f i0)) * (Pi.single p (1 : ℤ) ⬝ᵥ (JFin g ℤ *ᵥ Pi.single q 1)) := by
    intro p q
    refine Fin.addCases (fun i ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) q)
      (fun i ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) q) p
    · change Ω (e i) (e j) = _; rw [hΩ_ee, hω_ee, mul_zero]
    · change Ω (e i) (f j) = _; rw [hω_ef]
      by_cases hij : i = j <;> [ (subst hij; simp [hΩ_diag]); simp [hΩ_ef_ne i j hij, hij] ]
    · change Ω (f i) (e j) = _; rw [hω_fe, hSkew]
      by_cases hij : i = j <;> [ (subst hij; simp [hΩ_diag]);
        simp [hΩ_ef_ne j i (Ne.symm hij), hij] ]
    · change Ω (f i) (f j) = _; rw [hΩ_ff, hω_ff, mul_zero]
  conv_lhs => rw [hexp x, hexp y]
  conv_rhs => rw [hexp x, hexp y]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Matrix.mulVec_sum, Matrix.mulVec_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct,
    dotProduct_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [hbasis q p]; ring

/-- **Topological identification of mapping degree with algebraic symplectic sign**:
for every closed, connected, oriented topological $2$-manifold $S$ of genus $g \ge 1$ and every
fundamental-group marking $e_\pi : \pi_1(S, x_0) \simeq^* S^+(g, 0)$, the homological orientation
character `mappingClassOrientationHom` agrees with `surfaceGroupSymplecticSign` pulled back along
`toOutFundamentalGroup x₀` and `MulAut.OutAut.congr eπ`. -/
theorem mappingClassOrientationHom_eq_surfaceGroupSymplecticSign
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    {g : ℕ} (hgS : TauCeti.surfaceGenus S = g) (hg : 1 ≤ g)
    (x₀ : S) (eπ : FundamentalGroup S x₀ ≃* TauCeti.SurfaceGroup.Orientable g 0)
    (x : Homeomorph.MappingClassGroup S) :
    o.mappingClassOrientationHom hE x =
      surfaceGroupSymplecticSign g hg
        (MulAut.OutAut.congr eπ (toOutFundamentalGroup x₀ x)) := by
  have hgS1 : 1 ≤ TauCeti.surfaceGenus S := hgS.symm ▸ hg
  let ev : (TopCat.of S).integralCohomology 2 →ₗ[ℤ] ℤ :=
    o.evalFundamentalClass hE (ModuleCat.of ℤ ℤ) (ContinuousMap.id S)
  let cupAdd (a b : (TopCat.of S).integralCohomology 1) : (TopCat.of S).integralCohomology 2 :=
    (TopCat.of S).integralCup 1 1 2 rfl a b
  let ΩFun (u v : Fin (g + g) → ℤ) : ℤ := ev (cupAdd (cohomMap x₀ eπ u) (cohomMap x₀ eπ v))
  let Ω : (Fin (g + g) → ℤ) →ₗ[ℤ] (Fin (g + g) → ℤ) →ₗ[ℤ] ℤ :=
    intLinearOfAdd
      { toFun := fun u ↦ intLinearOfAdd
          { toFun := ΩFun u
            map_zero' := by simp [ΩFun, cupAdd, cohomMap_zero]
            map_add' := fun _ _ ↦ by simp [ΩFun, cupAdd, cohomMap_add, map_add] }
        map_zero' := LinearMap.ext fun _ ↦ by simp [ΩFun, cupAdd, cohomMap_zero, intLinearOfAdd]
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
          simp [ΩFun, cupAdd, cohomMap_add, map_add, intLinearOfAdd] }
  have hAlt : ∀ u, Ω u u = 0 := fun u ↦ by
    have h2 := congrArg ev
      ((TopCat.of S).integralCup_self_add_self_eq_zero odd_one rfl (cohomMap x₀ eπ u))
    rw [map_add, map_zero] at h2; change Ω u u + Ω u u = 0 at h2; omega
  have hNonzero : ∃ u v, Ω u v ≠ 0 := by
    obtain ⟨α, β, hne⟩ := exists_evalFundamentalClass_integralCup_ne_zero_of_surface o hE hgS1
    obtain ⟨u, rfl⟩ := cohomMap_surjective x₀ eπ α
    obtain ⟨v, rfl⟩ := cohomMap_surjective x₀ eπ β
    exact ⟨u, v, hne⟩
  have hNat : ∀ (f : S ≃ₜ S) (u v : Fin (g + g) → ℤ),
      Ω ((surfaceGroupAbMatrixHom g
            (MulAut.OutAut.congr eπ
              (toOutFundamentalGroup x₀ (Homeomorph.MappingClassGroup.mk f)))).valᵀ *ᵥ u)
        ((surfaceGroupAbMatrixHom g
            (MulAut.OutAut.congr eπ
              (toOutFundamentalGroup x₀ (Homeomorph.MappingClassGroup.mk f)))).valᵀ *ᵥ v) =
        (o.mappingClassOrientationHom hE (Homeomorph.MappingClassGroup.mk f) : ℤ) * Ω u v := by
    intro f u v
    change ev ((TopCat.of S).integralCup 1 1 2 rfl (cohomMap x₀ eπ _) (cohomMap x₀ eπ _)) = _
    rw [← singularCohomologyMap_cohomMap x₀ eπ f u, ← singularCohomologyMap_cohomMap x₀ eπ f v,
      TopCat.integralCup_naturality]
    have hdeg := o.evalFundamentalClass_id_singularCohomologyMap_eq_degree_smul hE
      (ModuleCat.of ℤ ℤ) o hE (f : C(S, S))
      ((TopCat.of S).integralCup 1 1 2 rfl (cohomMap x₀ eπ u) (cohomMap x₀ eπ v))
    change ev _ = (o.mappingClassOrientationHom hE (Homeomorph.MappingClassGroup.mk f) : ℤ) *
      ev ((TopCat.of S).integralCup 1 1 2 rfl (cohomMap x₀ eπ u) (cohomMap x₀ eπ v))
    simpa [ev, mappingClassOrientationHom_mk, coe_homeomorphOrientationHom_apply, zsmul_eq_mul]
      using hdeg
  have hB : ∀ v a b,
      (v ⬝ᵥ (JFin g ℤ *ᵥ b)) * Ω a v + (v ⬝ᵥ (JFin g ℤ *ᵥ a)) * Ω v b = 0 := by
    intro v a b
    obtain ⟨y, hy⟩ := surjective_surfaceGroupSymplecticRep g hg
      (GLSymplecticFin.symplecticTransvection (JFin g ℤ *ᵥ v) (-1))
    obtain ⟨m, hm⟩ := (dehn_nielsen_baer_bijective_toOutFundamentalGroup hE ⟨o⟩ hgS1 x₀).2
      ((MulAut.OutAut.congr eπ).symm y.1)
    obtain ⟨f, rfl⟩ := Homeomorph.MappingClassGroup.mk_surjective S m
    have hMT : (surfaceGroupAbMatrixHom g
        (MulAut.OutAut.congr eπ
          (toOutFundamentalGroup x₀ (Homeomorph.MappingClassGroup.mk f)))).valᵀ =
        (((GLSymplecticFin.symplecticTransvection v 1 :
            GLSymplecticFin g ℤ) : GL (Fin (g + g)) ℤ) :
            Matrix (Fin (g + g)) (Fin (g + g)) ℤ) := by
      rw [hm, MulEquiv.apply_symm_apply, ← coe_surfaceGroupSymplecticRep g hg y, hy,
        transpose_symplecticTransvection_JFin]
    have hM2T : (surfaceGroupAbMatrixHom g
        (MulAut.OutAut.congr eπ
          (toOutFundamentalGroup x₀ (Homeomorph.MappingClassGroup.mk (f * f))))).valᵀ =
        (((GLSymplecticFin.symplecticTransvection v 2 :
            GLSymplecticFin g ℤ) : GL (Fin (g + g)) ℤ) :
            Matrix (Fin (g + g)) (Fin (g + g)) ℤ) := by
      rw [map_mul, map_mul, map_mul, map_mul, Units.val_mul, Matrix.transpose_mul, hMT]
      simpa using (congrArg (fun A : GLSymplecticFin g ℤ ↦
        ((A : GL (Fin (g + g)) ℤ) : Matrix (Fin (g + g)) (Fin (g + g)) ℤ))
        (GLSymplecticFin.symplecticTransvection_add v (1 : ℤ) (1 : ℤ))).symm
    have hd2 :
        (o.mappingClassOrientationHom hE (Homeomorph.MappingClassGroup.mk (f * f)) : ℤ) = 1 := by
      rw [map_mul, map_mul, Units.val_mul]
      rcases Int.units_eq_one_or
          (o.mappingClassOrientationHom hE (Homeomorph.MappingClassGroup.mk f)) with
        h | h <;> simp [h]
    have hinv := hNat (f * f) a b
    rw [hM2T, hd2, one_mul, GLSymplecticFin.coe_symplecticTransvection_mulVec,
      GLSymplecticFin.coe_symplecticTransvection_mulVec] at hinv
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hAlt,
      mul_zero, add_zero] at hinv
    linarith
  obtain ⟨c, hc⟩ := alternating_rigidity_of_transvection_invariant hg Ω hAlt hB
  have hc0 : c ≠ 0 := fun h0 ↦ by
    obtain ⟨u, v, hne⟩ := hNonzero; exact hne (by rw [hc u v, h0, zero_mul])
  obtain ⟨f, rfl⟩ := Homeomorph.MappingClassGroup.mk_surjective S x
  let i0 : Fin g := ⟨0, hg⟩
  let e0 : Fin (g + g) → ℤ := Pi.single (Fin.castAdd g i0) 1
  let f0 : Fin (g + g) → ℤ := Pi.single (Fin.natAdd g i0) 1
  have hω0 : e0 ⬝ᵥ (JFin g ℤ *ᵥ f0) = -1 := by
    rw [show e0 ⬝ᵥ (JFin g ℤ *ᵥ f0) = JFin g ℤ (Fin.castAdd g i0) (Fin.natAdd g i0) by
      simp [e0, f0, mulVec_single], jFin_castAdd_natAdd]; simp
  let y := MulAut.OutAut.congr eπ (toOutFundamentalGroup x₀ (Homeomorph.MappingClassGroup.mk f))
  let M := (surfaceGroupAbMatrixHom g y).val
  have hlhs := hNat f e0 f0
  change Ω (Mᵀ *ᵥ e0) (Mᵀ *ᵥ f0) =
    (o.mappingClassOrientationHom hE (Homeomorph.MappingClassGroup.mk f) : ℤ) * Ω e0 f0 at hlhs
  rw [hc, hc, hω0] at hlhs
  have hdot : (Mᵀ *ᵥ e0) ⬝ᵥ (JFin g ℤ *ᵥ (Mᵀ *ᵥ f0)) =
      -(surfaceGroupSymplecticSign g hg y : ℤ) := by
    calc (Mᵀ *ᵥ e0) ⬝ᵥ (JFin g ℤ *ᵥ (Mᵀ *ᵥ f0))
        = e0 ⬝ᵥ ((M * JFin g ℤ * Mᵀ) *ᵥ f0) := by
          rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = -(surfaceGroupSymplecticSign g hg y : ℤ) := by
          rw [surfaceGroupAbMatrixHom_mul_JFin_mul_transpose hg y, Matrix.smul_mulVec,
            dotProduct_smul, hω0, smul_eq_mul, mul_neg_one]
  rw [hdot] at hlhs
  exact Units.ext (mul_left_cancel₀ hc0 (by linarith))

end OrientationIdentification

/-! ### 4. Canonical Surjective Symplectic Representation and Concrete Witnesses -/

section SurfaceSymplecticRep

open Homeomorph.MappingClassGroup TauCeti TauCeti.SurfaceGroup.Orientable

/-- **Canonical integral symplectic representation with respect to a fundamental-group marking**:
given a closed, connected, oriented topological $2$-manifold $S$ of genus $g \ge 1$ and a marking
$e_\pi : \pi_1(S, x_0) \simeq^* S^+(g, 0)$, returns the group homomorphism
$\Phi_{e_\pi} : \mathrm{Mod}^+(S) \to^* \mathrm{Sp}_{2g}(\mathbb{Z})$. -/
noncomputable def symplecticRepOfMarking
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    {g : ℕ} (hgS : TauCeti.surfaceGenus S = g) (hg : 1 ≤ g)
    (x₀ : S) (eπ : FundamentalGroup S x₀ ≃* TauCeti.SurfaceGroup.Orientable g 0) :
    o.orientedMappingClassSubgroup hE →* TauCeti.GLSymplecticFin g ℤ where
  toFun x :=
    surfaceGroupSymplecticRep g hg
      ⟨MulAut.OutAut.congr eπ (toOutFundamentalGroup x₀ x.1), by
        rw [mem_surfaceGroupOrientedOutSubgroup_iff,
          ← o.mappingClassOrientationHom_eq_surfaceGroupSymplecticSign hE hgS hg x₀ eπ x.1]
        exact (mem_orientedMappingClassSubgroup_iff _ _).mp x.2⟩
  map_one' := Subtype.ext <| by
    change ((surfaceGroupSymplecticRep g hg _ : TauCeti.GLSymplecticFin g ℤ) :
      GL (Fin (g + g)) ℤ) = 1
    rw [coe_surfaceGroupSymplecticRep]; simp
  map_mul' x y := Subtype.ext <| by simp [coe_surfaceGroupSymplecticRep]

/-- Underlying `GL (Fin (g + g)) ℤ` matrix of `symplecticRepOfMarking`. -/
@[simp, grind =]
theorem coe_symplecticRepOfMarking
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    {g : ℕ} (hgS : TauCeti.surfaceGenus S = g) (hg : 1 ≤ g)
    (x₀ : S) (eπ : FundamentalGroup S x₀ ≃* TauCeti.SurfaceGroup.Orientable g 0)
    (x : o.orientedMappingClassSubgroup hE) :
    (o.symplecticRepOfMarking hE hgS hg x₀ eπ x : GL (Fin (g + g)) ℤ) =
      surfaceGroupAbMatrixHom g
        (MulAut.OutAut.congr eπ (toOutFundamentalGroup x₀ x.1)) :=
  coe_surfaceGroupSymplecticRep g hg _

/-- **Surjectivity of the symplectic representation with respect to any marking**:
$\Phi_{e_\pi} : \mathrm{Mod}^+(S) \twoheadrightarrow \mathrm{Sp}_{2g}(\mathbb{Z})$ is surjective
under standard Lean axioms. -/
theorem surjective_symplecticRepOfMarking
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    {g : ℕ} (hgS : TauCeti.surfaceGenus S = g) (hg : 1 ≤ g)
    (x₀ : S) (eπ : FundamentalGroup S x₀ ≃* TauCeti.SurfaceGroup.Orientable g 0) :
    Function.Surjective (o.symplecticRepOfMarking hE hgS hg x₀ eπ) := by
  intro A
  obtain ⟨y, hy⟩ := surjective_surfaceGroupSymplecticRep g hg A
  obtain ⟨m, hm⟩ := (dehn_nielsen_baer_bijective_toOutFundamentalGroup hE ⟨o⟩
    (hgS.symm ▸ hg) x₀).2 ((MulAut.OutAut.congr eπ).symm y.1)
  have hm_mem : m ∈ o.orientedMappingClassSubgroup hE := by
    rw [mem_orientedMappingClassSubgroup_iff,
      o.mappingClassOrientationHom_eq_surfaceGroupSymplecticSign hE hgS hg x₀ eπ m,
      hm, MulEquiv.apply_symm_apply]
    exact (mem_surfaceGroupOrientedOutSubgroup_iff hg).mp y.2
  refine ⟨⟨m, hm_mem⟩, Subtype.ext ?_⟩
  rw [coe_symplecticRepOfMarking, hm, MulEquiv.apply_symm_apply,
    ← coe_surfaceGroupSymplecticRep g hg y, hy]

/-- Every closed, connected, oriented topological $2$-manifold $S$ of genus $g \ge 1$ admits a
fundamental-group isomorphism $\pi_1(S, x_0) \simeq^* S^+(g, 0)$. -/
theorem exists_fundamentalGroupMulEquiv_orientable
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2) (ho : Nonempty (TauCeti.HomologicalOrientation S E 2))
    {g : ℕ} (hgS : TauCeti.surfaceGenus S = g) (hg : 1 ≤ g) (x₀ : S) :
    Nonempty (FundamentalGroup S x₀ ≃* TauCeti.SurfaceGroup.Orientable g 0) := by
  rcases exists_torus_or_hyperbolicSurface_homeomorph hE ho (hgS.symm ▸ hg) with
    ⟨⟨e⟩⟩ | ⟨g', hg2, ⟨e⟩⟩
  · have hg1 : g = 1 := by
      rw [← hgS, e.surfaceGenus_eq, TauCeti.surfaceGenus_circle_prod_circle]
    subst hg1
    let ePath := FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath (e x₀) ((1 : Circle), (1 : Circle)))
    let eProd := (FundamentalGroup.prodMulEquiv (1 : Circle) (1 : Circle)).trans
      ((Circle.fundamentalGroupMulEquiv 1).prodCongr (Circle.fundamentalGroupMulEquiv 1))
    let eFin2 : Multiplicative ℤ × Multiplicative ℤ ≃* Multiplicative (Fin 2 → ℤ) :=
      { toFun := fun p ↦ Multiplicative.ofAdd (Fin.cons p.1.toAdd (Fin.cons p.2.toAdd Fin.elim0))
        invFun := fun v ↦ (Multiplicative.ofAdd (v.toAdd 0), Multiplicative.ofAdd (v.toAdd 1))
        left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
        right_inv := fun _ ↦ Multiplicative.toAdd.injective (by ext i; fin_cases i <;> simp)
        map_mul' := fun _ _ ↦ Multiplicative.toAdd.injective (by ext i; fin_cases i <;> simp) }
    exact ⟨(((FundamentalGroup.homeomorphMulEquiv e x₀).trans ePath).trans eProd).trans
      (eFin2.trans TauCeti.SurfaceGroup.Orientable.torusEquiv.symm)⟩
  · have hgg' : g' = g := by
      rw [← hgS, e.surfaceGenus_eq, TauCeti.UpperHalfPlane.surfaceGenus_hyperbolicSurface hg2]
    subst hgg'
    exact ⟨(FundamentalGroup.homeomorphMulEquiv e x₀).trans
      (TauCeti.UpperHalfPlane.hyperbolicSurfaceFundamentalGroupMulEquiv hg2 (e x₀))⟩

/-- **Canonical integral symplectic representation of a closed oriented surface**:
for every closed, connected, oriented topological $2$-manifold $S$ of genus $g \ge 1$, returns a
group homomorphism $\Phi : \mathrm{Mod}^+(S) \to^* \mathrm{Sp}_{2g}(\mathbb{Z})$ induced on
$H_1(S; \mathbb{Z}) \simeq \mathbb{Z}^{2g}$. -/
noncomputable def symplecticRepOfSurface
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    {g : ℕ} (hgS : TauCeti.surfaceGenus S = g) (hg : 1 ≤ g) :
    o.orientedMappingClassSubgroup hE →* TauCeti.GLSymplecticFin g ℤ :=
  let x₀ : S := Classical.arbitrary S
  let eπ := Classical.choice (exists_fundamentalGroupMulEquiv_orientable hE ⟨o⟩ hgS hg x₀)
  o.symplecticRepOfMarking hE hgS hg x₀ eπ

/-- Definitional unfolding of `symplecticRepOfSurface` in terms of `symplecticRepOfMarking`. -/
theorem symplecticRepOfSurface_def
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    {g : ℕ} (hgS : TauCeti.surfaceGenus S = g) (hg : 1 ≤ g) :
    o.symplecticRepOfSurface hE hgS hg =
      o.symplecticRepOfMarking hE hgS hg (Classical.arbitrary S)
        (Classical.choice (exists_fundamentalGroupMulEquiv_orientable hE ⟨o⟩ hgS hg
          (Classical.arbitrary S))) := by rfl

/-- **Surjectivity of the integral symplectic representation of a closed oriented surface**:
$\Phi : \mathrm{Mod}^+(S) \twoheadrightarrow \mathrm{Sp}_{2g}(\mathbb{Z})$ is surjective for every
closed, connected, oriented topological $2$-manifold $S$ of genus $g \ge 1$, proved in Lean with
standard axioms
 without megatheorem axioms. -/
theorem surjective_symplecticRepOfSurface
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    {g : ℕ} (hgS : TauCeti.surfaceGenus S = g) (hg : 1 ≤ g) :
    Function.Surjective (o.symplecticRepOfSurface hE hgS hg) :=
  o.surjective_symplecticRepOfMarking hE hgS hg (Classical.arbitrary S)
    (Classical.choice (exists_fundamentalGroupMulEquiv_orientable hE ⟨o⟩ hgS hg
      (Classical.arbitrary S)))

/-- Non-vacuity witness: for every closed, connected, oriented topological $2$-manifold $S$ of
genus $g \ge 1$, the oriented mapping class group $\mathrm{Mod}^+(S)$ is nontrivial. -/
theorem nontrivial_orientedMappingClassSubgroup_of_surfaceGenus_pos
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (o : TauCeti.HomologicalOrientation S E 2) (hE : Module.finrank ℝ E = 2)
    {g : ℕ} (hgS : TauCeti.surfaceGenus S = g) (hg : 1 ≤ g) :
    Nontrivial (o.orientedMappingClassSubgroup hE) := by
  let i0 : Fin g := ⟨0, hg⟩
  let e0 : Fin (g + g) → ℤ := Pi.single (Fin.castAdd g i0) 1
  let f0 : Fin (g + g) → ℤ := Pi.single (Fin.natAdd g i0) 1
  obtain ⟨x, hx⟩ := o.surjective_symplecticRepOfSurface hE hgS hg
    (GLSymplecticFin.symplecticTransvection e0 1)
  refine ⟨⟨x, 1, fun h ↦ ?_⟩⟩
  have h1 :
      (GLSymplecticFin.symplecticTransvection e0 1).1.val *ᵥ f0 = (1 : Matrix _ _ ℤ) *ᵥ f0 := by
    rw [← hx, h, map_one]; rfl
  rw [GLSymplecticFin.coe_symplecticTransvection_mulVec, Matrix.one_mulVec] at h1
  have hdot : e0 ⬝ᵥ (JFin g ℤ *ᵥ f0) = -1 := by
    rw [show e0 ⬝ᵥ (JFin g ℤ *ᵥ f0) = JFin g ℤ (Fin.castAdd g i0) (Fin.natAdd g i0) by
      simp [e0, f0, mulVec_single], jFin_castAdd_natAdd]
    simp
  rw [hdot] at h1
  have hval := congrFun h1 (Fin.castAdd g i0)
  simp [e0, f0] at hval

/-- Concrete non-vacuity witness in genus $g = 1$: the $2$-torus `Circle × Circle` admits a
homological orientation whose canonical symplectic representation
$\mathrm{Mod}^+(S^1 \times S^1) \to^* \mathrm{Sp}_2(\mathbb{Z})$ is surjective. -/
theorem exists_surjective_symplecticRep_torus :
    ∃ (cs : ChartedSpace (Fin 2 → ℝ) (Circle × Circle)),
      let _ := cs
      ∃ o : TauCeti.HomologicalOrientation (Circle × Circle) (Fin 2 → ℝ) 2,
        Function.Surjective (o.symplecticRepOfSurface (Module.finrank_fin_fun ℝ)
          TauCeti.surfaceGenus_circle_prod_circle le_rfl) := by
  let eU : (Circle × Circle) ≃ₜ (Fin 2 → AddCircle (1 : ℝ)) :=
    TauCeti.circleProdHomeomorphUnitAddTorus
  have : Fact ((1 : ℝ) ≠ 0) := ⟨one_ne_zero⟩
  obtain ⟨csU, ⟨oU⟩⟩ :=
    TauCeti.HomologicalOrientation.exists_chartedSpace_homologicalOrientation_pi_addCircle_of_pos
      1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
  let _ : ChartedSpace (Fin 2 → ℝ) (Fin 2 → AddCircle (1 : ℝ)) := csU
  let csT : ChartedSpace (Fin 2 → ℝ) (Circle × Circle) := eU.symm.chartedSpace
  let _ : ChartedSpace (Fin 2 → ℝ) (Circle × Circle) := csT
  let oT : TauCeti.HomologicalOrientation (Circle × Circle) (Fin 2 → ℝ) 2 :=
    oU.comap eU.isOpenEmbedding
  exact ⟨csT, oT, oT.surjective_symplecticRepOfSurface (Module.finrank_fin_fun ℝ)
    TauCeti.surfaceGenus_circle_prod_circle le_rfl⟩

/-- Concrete non-vacuity witness in genus $g = 3$: the closed hyperbolic surface
`TauCeti.UpperHalfPlane.HyperbolicSurface (by norm_num : 2 ≤ 3)` admits a homological orientation
whose canonical symplectic representation
$\mathrm{Mod}^+(\Sigma_3) \to^* \mathrm{Sp}_6(\mathbb{Z})$ is surjective. -/
theorem exists_surjective_symplecticRep_genus_three :
    ∃ o : TauCeti.HomologicalOrientation
      (TauCeti.UpperHalfPlane.HyperbolicSurface (by norm_num : 2 ≤ 3)) ℂ 2,
      Function.Surjective (o.symplecticRepOfSurface Complex.finrank_real_complex
        (TauCeti.UpperHalfPlane.surfaceGenus_hyperbolicSurface (by norm_num : 2 ≤ 3))
        (by norm_num : 1 ≤ 3)) := by
  obtain ⟨o⟩ := TauCeti.UpperHalfPlane.nonempty_homologicalOrientation_hyperbolicSurface
    (by norm_num : 2 ≤ 3)
  exact ⟨o, o.surjective_symplecticRepOfSurface Complex.finrank_real_complex
    (TauCeti.UpperHalfPlane.surfaceGenus_hyperbolicSurface (by norm_num : 2 ≤ 3))
    (by norm_num : 1 ≤ 3)⟩

end SurfaceSymplecticRep

end TauCeti.HomologicalOrientation
