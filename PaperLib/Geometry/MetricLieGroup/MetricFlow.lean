module

public import PaperLib.Analysis.FixedPoint.Defs
public import PaperLib.Geometry.MetricLieGroup.BianchiClassification
public import PaperLib.Geometry.MetricLieGroup.QuadraticCurvature

/-!
# Metric-Form Curvature, Geometric Metric Flows, Bracket Flows, and Algebraic Solitons

Reusable algebraic Riemannian geometry for varying inner-product forms on a finite-dimensional real
Lie algebra, geometric metric flows $\frac{d}{dt} g(t) = Q(g(t))$, moving-frame bracket-flow ODEs
for diagonal metrics on three-dimensional unimodular Lie algebras, and Lafuente--Lauret
characterizations of algebraic solitons.

## Main declarations

* `LieAlgebra.WithMetricForm`, `LieAlgebra.toWithMetricForm`, `LieAlgebra.ofWithMetricForm`,
  `LieAlgebra.withMetricFormEquiv`, `LieAlgebra.withMetricForm_inner`.
* `LieAlgebra.ricciOfForm`, `LieAlgebra.quadRiemannOfForm`, `LieAlgebra.einsteinOfForm`,
  `LieAlgebra.scalarCurvOfForm`, `LieAlgebra.sectionalNumOfForm`, `LieAlgebra.areaFormOfForm`,
  `LieAlgebra.sectionalCurvOfForm`, together with bridges to `innerₗ`, symmetry, `pullbackBilin`
  equivariance, and homothetic scaling (`*_smul`).
* `LieAlgebra.pullbackBilin`, `LieAlgebra.IsAutomorphismEquivariant`, `LieAlgebra.IsMetricFlowOn`,
  `LieAlgebra.IsSteadyAlgebraicSoliton`, `LieAlgebra.isSteadyAlgebraicSoliton_iff`,
  `LieAlgebra.IsAlgebraicSolitonDeriv`, `LieAlgebra.isAlgebraicSolitonDeriv_iff`,
  `LieAlgebra.IsSteadyAlgebraicSoliton.isAlgebraicSolitonDeriv_zero`.
* `LieAlgebra.diagBilin`, `LieAlgebra.isInnerProductForm_diagBilin_iff`,
  `LieAlgebra.movingMilnorConst`, `LieAlgebra.movingFrame`, `LieAlgebra.isMilnorBasis_movingFrame`,
  `LieAlgebra.isMetricFlowOn_diagBilin_iff`,
  `LieAlgebra.hasDerivAt_movingMilnorConst_of_isMetricFlowOn`,
  `LieAlgebra.IsMilnorBasis.pullbackBilin_expDiagLieEquiv`,
  `LieAlgebra.IsMilnorBasis.isMetricFlowOn_expDiagLieEquiv`.
* `LieAlgebra.IsMilnorBasis.isAlgebraicSolitonDeriv_milnor_iff`,
  `LieAlgebra.IsMilnorBasis.steadyAlgebraicSoliton_milnor_tfae`,
  `LieAlgebra.exists_isSteadyAlgebraicSoliton`, `LieAlgebra.exists_not_isSteadyAlgebraicSoliton`,
  `LieAlgebra.exists_isAlgebraicSolitonDeriv`, `LieAlgebra.exists_not_isAlgebraicSolitonDeriv`,
  `LieAlgebra.exists_not_isAutomorphismEquivariant`, `LieAlgebra.exists_not_isMetricFlowOn`.
-/

@[expose] public section

open scoped RealInnerProductSpace

noncomputable section

namespace LieAlgebra

/-! ### Metric-Form Carrier `WithMetricForm` -/

/-- Type synonym equipping a real vector space (or Lie algebra) `L` with the inner-product space
structure induced by an arbitrary inner-product form `g`, avoiding norm diamonds on `L`. -/
def WithMetricForm (L : Type*) [AddCommGroup L] [Module ℝ L]
    (g : LinearMap.BilinForm ℝ L) (_hg : IsInnerProductForm g) : Type _ := L

section WithMetricFormBasic

variable {L : Type*} [AddCommGroup L] [Module ℝ L]
  (g : LinearMap.BilinForm ℝ L) (hg : IsInnerProductForm g)

/-- Canonical map into `WithMetricForm L g hg`. -/
def toWithMetricForm (u : L) : WithMetricForm L g hg := u

/-- Canonical map out of `WithMetricForm L g hg`. -/
def ofWithMetricForm (x : WithMetricForm L g hg) : L := x

@[simp] theorem ofWithMetricForm_toWithMetricForm (u : L) :
    ofWithMetricForm g hg (toWithMetricForm g hg u) = u := rfl

@[simp] theorem toWithMetricForm_ofWithMetricForm (x : WithMetricForm L g hg) :
    toWithMetricForm g hg (ofWithMetricForm g hg x) = x := rfl

theorem toWithMetricForm_injective : Function.Injective (toWithMetricForm g hg) :=
  Function.LeftInverse.injective (ofWithMetricForm_toWithMetricForm g hg)

theorem ofWithMetricForm_injective : Function.Injective (ofWithMetricForm g hg) :=
  Function.LeftInverse.injective (toWithMetricForm_ofWithMetricForm g hg)

instance (priority := low) instNormedAddCommGroupWithMetricForm :
    NormedAddCommGroup (WithMetricForm L g hg) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ L _ _ _ hg.toCore

instance (priority := low) instInnerProductSpaceWithMetricForm :
    InnerProductSpace ℝ (WithMetricForm L g hg) :=
  @InnerProductSpace.ofCore ℝ L _ _ _ hg.toCore.toCore

instance instFiniteDimensionalWithMetricForm [FiniteDimensional ℝ L] :
    FiniteDimensional ℝ (WithMetricForm L g hg) :=
  ({ toFun := toWithMetricForm g hg, invFun := ofWithMetricForm g hg,
     left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
     map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
    L ≃ₗ[ℝ] WithMetricForm L g hg).finiteDimensional

@[simp] theorem toWithMetricForm_zero : toWithMetricForm g hg 0 = 0 := rfl

@[simp] theorem toWithMetricForm_add (u v : L) :
    toWithMetricForm g hg (u + v) = toWithMetricForm g hg u + toWithMetricForm g hg v := rfl

@[simp] theorem toWithMetricForm_sub (u v : L) :
    toWithMetricForm g hg (u - v) = toWithMetricForm g hg u - toWithMetricForm g hg v := rfl

@[simp] theorem toWithMetricForm_neg (u : L) :
    toWithMetricForm g hg (-u) = -toWithMetricForm g hg u := rfl

@[simp] theorem toWithMetricForm_smul (c : ℝ) (u : L) :
    toWithMetricForm g hg (c • u) = c • toWithMetricForm g hg u := rfl

@[simp] theorem ofWithMetricForm_zero : ofWithMetricForm g hg 0 = 0 := rfl

@[simp] theorem ofWithMetricForm_add (x y : WithMetricForm L g hg) :
    ofWithMetricForm g hg (x + y) = ofWithMetricForm g hg x + ofWithMetricForm g hg y := rfl

@[simp] theorem ofWithMetricForm_sub (x y : WithMetricForm L g hg) :
    ofWithMetricForm g hg (x - y) = ofWithMetricForm g hg x - ofWithMetricForm g hg y := rfl

@[simp] theorem ofWithMetricForm_neg (x : WithMetricForm L g hg) :
    ofWithMetricForm g hg (-x) = -ofWithMetricForm g hg x := rfl

@[simp] theorem ofWithMetricForm_smul (c : ℝ) (x : WithMetricForm L g hg) :
    ofWithMetricForm g hg (c • x) = c • ofWithMetricForm g hg x := rfl

/-- The inner product on `WithMetricForm L g hg` is given by `g`. -/
@[simp] theorem withMetricForm_inner (u v : L) :
    ⟪toWithMetricForm g hg u, toWithMetricForm g hg v⟫ = g u v := rfl

/-- Squared parallelogram area form associated to an inner-product form `g`. -/
def areaFormOfForm (X Y : L) : ℝ :=
  metricAreaForm (toWithMetricForm g hg X) (toWithMetricForm g hg Y)

theorem areaFormOfForm_def (X Y : L) :
    areaFormOfForm g hg X Y = metricAreaForm (toWithMetricForm g hg X) (toWithMetricForm g hg Y) :=
  rfl

/-- Explicit bilinear-form formula for `areaFormOfForm`. -/
theorem areaFormOfForm_eq (X Y : L) :
    areaFormOfForm g hg X Y = g X X * g Y Y - g X Y ^ 2 := by
  rw [areaFormOfForm_def, metricAreaForm_def, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, withMetricForm_inner, withMetricForm_inner,
    withMetricForm_inner]

end WithMetricFormBasic

section WithMetricFormLie

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

instance instNormedLieRingWithMetricForm [FiniteDimensional ℝ L]
    (g : LinearMap.BilinForm ℝ L) (hg : IsInnerProductForm g) :
    PaperLib.NormedLieRing (WithMetricForm L g hg) :=
  let B : WithMetricForm L g hg →ₗ[ℝ] WithMetricForm L g hg →ₗ[ℝ] WithMetricForm L g hg :=
    { toFun := fun x ↦
        { toFun := fun y ↦
            toWithMetricForm g hg ⁅ofWithMetricForm g hg x, ofWithMetricForm g hg y⁆
          map_add' := fun y₁ y₂ ↦ lie_add (ofWithMetricForm g hg x)
            (ofWithMetricForm g hg y₁) (ofWithMetricForm g hg y₂)
          map_smul' := fun c y ↦ lie_smul (R := ℝ) c (ofWithMetricForm g hg x)
            (ofWithMetricForm g hg y) }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦
        add_lie (ofWithMetricForm g hg x₁) (ofWithMetricForm g hg x₂) (ofWithMetricForm g hg y)
      map_smul' := fun c x ↦ LinearMap.ext fun y ↦
        smul_lie (R := ℝ) c (ofWithMetricForm g hg x) (ofWithMetricForm g hg y) }
  { toNormedAddCommGroup := instNormedAddCommGroupWithMetricForm g hg
    bracket := fun x y ↦
      toWithMetricForm g hg ⁅ofWithMetricForm g hg x, ofWithMetricForm g hg y⁆
    add_lie := fun x y z ↦ add_lie (ofWithMetricForm g hg x) (ofWithMetricForm g hg y)
      (ofWithMetricForm g hg z)
    lie_add := fun x y z ↦ lie_add (ofWithMetricForm g hg x) (ofWithMetricForm g hg y)
      (ofWithMetricForm g hg z)
    lie_self := fun x ↦ lie_self (ofWithMetricForm g hg x)
    leibniz_lie := fun x y z ↦ leibniz_lie (ofWithMetricForm g hg x)
      (ofWithMetricForm g hg y) (ofWithMetricForm g hg z)
    exists_norm_lie_le :=
      PaperLib.NormedLieRing.exists_norm_bilinear_le_of_finiteDimensional B }

instance instInnerProductLieAlgebraWithMetricForm [FiniteDimensional ℝ L]
    (g : LinearMap.BilinForm ℝ L) (hg : IsInnerProductForm g) :
    InnerProductLieAlgebra ℝ (WithMetricForm L g hg) :=
  { toInnerProductSpace := instInnerProductSpaceWithMetricForm g hg
    lie_smul := fun c x y ↦ lie_smul (R := ℝ) (L := L) (M := L) c (ofWithMetricForm g hg x)
      (ofWithMetricForm g hg y) }

@[simp] theorem toWithMetricForm_lie [FiniteDimensional ℝ L]
    (g : LinearMap.BilinForm ℝ L) (hg : IsInnerProductForm g) (u v : L) :
    toWithMetricForm g hg ⁅u, v⁆ = ⁅toWithMetricForm g hg u, toWithMetricForm g hg v⁆ := rfl

@[simp] theorem ofWithMetricForm_lie [FiniteDimensional ℝ L]
    (g : LinearMap.BilinForm ℝ L) (hg : IsInnerProductForm g)
    (x y : WithMetricForm L g hg) :
    ofWithMetricForm g hg ⁅x, y⁆ = ⁅ofWithMetricForm g hg x, ofWithMetricForm g hg y⁆ := rfl

/-- Canonical Lie algebra isomorphism `WithMetricForm L g hg ≃ₗ⁅ℝ⁆ L`. -/
def withMetricFormEquiv [FiniteDimensional ℝ L]
    (g : LinearMap.BilinForm ℝ L) (hg : IsInnerProductForm g) :
    WithMetricForm L g hg ≃ₗ⁅ℝ⁆ L where
  toFun := ofWithMetricForm g hg
  invFun := toWithMetricForm g hg
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

@[simp] theorem withMetricFormEquiv_apply [FiniteDimensional ℝ L]
    (g : LinearMap.BilinForm ℝ L) (hg : IsInnerProductForm g)
    (x : WithMetricForm L g hg) :
    withMetricFormEquiv g hg x = ofWithMetricForm g hg x := rfl

@[simp] theorem withMetricFormEquiv_symm_apply [FiniteDimensional ℝ L]
    (g : LinearMap.BilinForm ℝ L) (hg : IsInnerProductForm g) (u : L) :
    (withMetricFormEquiv g hg).symm u = toWithMetricForm g hg u := rfl

/-! ### Pullback of Bilinear Forms by Lie Algebra Automorphisms -/

/-- Pullback $(\varphi^* g)(u, v) = g(\varphi(u), \varphi(v))$ of a bilinear form by a Lie
algebra automorphism $\varphi \in \mathrm{Aut}(L)$. -/
def pullbackBilin (φ : L ≃ₗ⁅ℝ⁆ L) (g : LinearMap.BilinForm ℝ L) :
    LinearMap.BilinForm ℝ L :=
  g.compl₁₂ φ.toLinearMap φ.toLinearMap

theorem pullbackBilin_def (φ : L ≃ₗ⁅ℝ⁆ L) (g : LinearMap.BilinForm ℝ L) :
    pullbackBilin φ g = g.compl₁₂ φ.toLinearMap φ.toLinearMap := rfl

@[simp, grind =] theorem pullbackBilin_apply (φ : L ≃ₗ⁅ℝ⁆ L)
    (g : LinearMap.BilinForm ℝ L) (u v : L) : pullbackBilin φ g u v = g (φ u) (φ v) := rfl

@[simp] theorem pullbackBilin_refl (g : LinearMap.BilinForm ℝ L) :
    pullbackBilin (LieEquiv.refl (R := ℝ) (L₁ := L)) g = g := by ext u v; rfl

@[simp] theorem pullbackBilin_trans (φ ψ : L ≃ₗ⁅ℝ⁆ L) (g : LinearMap.BilinForm ℝ L) :
    pullbackBilin (φ.trans ψ) g = pullbackBilin φ (pullbackBilin ψ g) := by ext u v; rfl

@[simp] theorem pullbackBilin_smul (φ : L ≃ₗ⁅ℝ⁆ L) (c : ℝ)
    (g : LinearMap.BilinForm ℝ L) :
    pullbackBilin φ (c • g) = c • pullbackBilin φ g := by ext u v; rfl

@[simp] theorem pullbackBilin_add (φ : L ≃ₗ⁅ℝ⁆ L)
    (g₁ g₂ : LinearMap.BilinForm ℝ L) :
    pullbackBilin φ (g₁ + g₂) = pullbackBilin φ g₁ + pullbackBilin φ g₂ := by
  ext u v; rfl

@[simp] theorem pullbackBilin_neg (φ : L ≃ₗ⁅ℝ⁆ L) (g : LinearMap.BilinForm ℝ L) :
    pullbackBilin φ (-g) = -pullbackBilin φ g := by ext u v; rfl

@[simp] theorem pullbackBilin_zero (φ : L ≃ₗ⁅ℝ⁆ L) :
    pullbackBilin φ (0 : LinearMap.BilinForm ℝ L) = 0 := by ext u v; rfl

/-- Pulling back an inner-product form along a Lie algebra automorphism preserves
`IsInnerProductForm`. -/
theorem _root_.IsInnerProductForm.pullbackBilin {g : LinearMap.BilinForm ℝ L}
    (hg : IsInnerProductForm g) (φ : L ≃ₗ⁅ℝ⁆ L) :
    IsInnerProductForm (pullbackBilin φ g) :=
  hg.compl₁₂ φ.injective

end WithMetricFormLie

/-! ### Curvature Tensors of an Arbitrary Inner-Product Form -/

section CurvatureOfForm

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  (g : LinearMap.BilinForm ℝ L) (hg : IsInnerProductForm g)

/-- Ricci bilinear form $\mathrm{Ric}_g$ of an arbitrary inner-product form `g` on `L`. -/
def ricciOfForm : LinearMap.BilinForm ℝ L :=
  (metricRicciBilin (L := WithMetricForm L g hg)).compl₁₂
    (withMetricFormEquiv g hg).symm.toLinearMap (withMetricFormEquiv g hg).symm.toLinearMap

theorem ricciOfForm_def : ricciOfForm g hg =
    (metricRicciBilin (L := WithMetricForm L g hg)).compl₁₂
      (withMetricFormEquiv g hg).symm.toLinearMap (withMetricFormEquiv g hg).symm.toLinearMap :=
  rfl

@[simp, grind =] theorem ricciOfForm_apply (u v : L) :
    ricciOfForm g hg u v = metricRicci (toWithMetricForm g hg u) (toWithMetricForm g hg v) := rfl

theorem ricciOfForm_symm (u v : L) : ricciOfForm g hg u v = ricciOfForm g hg v u :=
  metricRicci_symm (toWithMetricForm g hg u) (toWithMetricForm g hg v)

/-- Quadratic Riemann contraction $\mathrm{Rm}^2_g$ of an arbitrary inner-product form `g`. -/
def quadRiemannOfForm : LinearMap.BilinForm ℝ L :=
  (metricQuadRiemannBilin (L := WithMetricForm L g hg)).compl₁₂
    (withMetricFormEquiv g hg).symm.toLinearMap (withMetricFormEquiv g hg).symm.toLinearMap

theorem quadRiemannOfForm_def : quadRiemannOfForm g hg =
    (metricQuadRiemannBilin (L := WithMetricForm L g hg)).compl₁₂
      (withMetricFormEquiv g hg).symm.toLinearMap (withMetricFormEquiv g hg).symm.toLinearMap :=
  rfl

@[simp, grind =] theorem quadRiemannOfForm_apply (u v : L) :
    quadRiemannOfForm g hg u v =
      metricQuadRiemann (toWithMetricForm g hg u) (toWithMetricForm g hg v) := rfl

theorem quadRiemannOfForm_symm (u v : L) :
    quadRiemannOfForm g hg u v = quadRiemannOfForm g hg v u :=
  metricQuadRiemann_symm (toWithMetricForm g hg u) (toWithMetricForm g hg v)

/-- Einstein bilinear form $G_g = \mathrm{Ric}_g - \frac{1}{2} \mathrm{Scal}_g \, g$ of `g`. -/
def einsteinOfForm : LinearMap.BilinForm ℝ L :=
  (metricEinsteinBilin (L := WithMetricForm L g hg)).compl₁₂
    (withMetricFormEquiv g hg).symm.toLinearMap (withMetricFormEquiv g hg).symm.toLinearMap

theorem einsteinOfForm_def : einsteinOfForm g hg =
    (metricEinsteinBilin (L := WithMetricForm L g hg)).compl₁₂
      (withMetricFormEquiv g hg).symm.toLinearMap (withMetricFormEquiv g hg).symm.toLinearMap :=
  rfl

@[simp, grind =] theorem einsteinOfForm_apply (u v : L) :
    einsteinOfForm g hg u v =
      metricEinstein (toWithMetricForm g hg u) (toWithMetricForm g hg v) := rfl

theorem einsteinOfForm_symm (u v : L) : einsteinOfForm g hg u v = einsteinOfForm g hg v u :=
  metricEinstein_symm (toWithMetricForm g hg u) (toWithMetricForm g hg v)

/-- Scalar curvature $\mathrm{Scal}_g$ of an arbitrary inner-product form `g` on `L`. -/
def scalarCurvOfForm : ℝ := metricScalarCurv (WithMetricForm L g hg)

theorem scalarCurvOfForm_def : scalarCurvOfForm g hg = metricScalarCurv (WithMetricForm L g hg) :=
  rfl

/-- Sectional curvature numerator $g(R_g(X, Y) Y, X)$ of an inner-product form `g`. -/
def sectionalNumOfForm (X Y : L) : ℝ :=
  metricSectionalNum (toWithMetricForm g hg X) (toWithMetricForm g hg Y)

theorem sectionalNumOfForm_def (X Y : L) :
    sectionalNumOfForm g hg X Y =
      metricSectionalNum (toWithMetricForm g hg X) (toWithMetricForm g hg Y) := rfl

/-- Sectional curvature $K_g(X, Y)$ of `g`, meaningful when `areaFormOfForm g hg X Y ≠ 0`. -/
def sectionalCurvOfForm (X Y : L) : ℝ :=
  metricSectionalCurv (toWithMetricForm g hg X) (toWithMetricForm g hg Y)

theorem sectionalCurvOfForm_def (X Y : L) :
    sectionalCurvOfForm g hg X Y =
      metricSectionalCurv (toWithMetricForm g hg X) (toWithMetricForm g hg Y) := rfl

/-! #### Automorphism Equivariance -/

private def pullbackLinearIsometryEquiv (φ : L ≃ₗ⁅ℝ⁆ L) :
    WithMetricForm L (pullbackBilin φ g) (hg.pullbackBilin φ) ≃ₗᵢ[ℝ]
      WithMetricForm L g hg :=
  (((withMetricFormEquiv (pullbackBilin φ g) (hg.pullbackBilin φ)).trans φ).trans
    (withMetricFormEquiv g hg).symm).toLinearEquiv.isometryOfInner fun _ _ ↦ rfl

private theorem pullbackLinearIsometryEquiv_lie (φ : L ≃ₗ⁅ℝ⁆ L)
    (x y : WithMetricForm L (pullbackBilin φ g) (hg.pullbackBilin φ)) :
    pullbackLinearIsometryEquiv g hg φ ⁅x, y⁆ =
      ⁅pullbackLinearIsometryEquiv g hg φ x, pullbackLinearIsometryEquiv g hg φ y⁆ :=
  congrArg (toWithMetricForm g hg) (φ.map_lie _ _)

/-- Automorphism equivariance of `ricciOfForm`. -/
theorem ricciOfForm_pullbackBilin (φ : L ≃ₗ⁅ℝ⁆ L) :
    ricciOfForm (pullbackBilin φ g) (hg.pullbackBilin φ) =
      pullbackBilin φ (ricciOfForm g hg) := by
  ext u v
  exact (map_metricRicci (pullbackLinearIsometryEquiv g hg φ)
    (pullbackLinearIsometryEquiv_lie g hg φ)
    (toWithMetricForm (pullbackBilin φ g) (hg.pullbackBilin φ) u)
    (toWithMetricForm (pullbackBilin φ g) (hg.pullbackBilin φ) v)).symm

/-- Automorphism equivariance of `quadRiemannOfForm`. -/
theorem quadRiemannOfForm_pullbackBilin (φ : L ≃ₗ⁅ℝ⁆ L) :
    quadRiemannOfForm (pullbackBilin φ g) (hg.pullbackBilin φ) =
      pullbackBilin φ (quadRiemannOfForm g hg) := by
  ext u v
  exact (map_metricQuadRiemann (pullbackLinearIsometryEquiv g hg φ)
    (pullbackLinearIsometryEquiv_lie g hg φ)
    (toWithMetricForm (pullbackBilin φ g) (hg.pullbackBilin φ) u)
    (toWithMetricForm (pullbackBilin φ g) (hg.pullbackBilin φ) v)).symm

/-- Automorphism equivariance of `einsteinOfForm`. -/
theorem einsteinOfForm_pullbackBilin (φ : L ≃ₗ⁅ℝ⁆ L) :
    einsteinOfForm (pullbackBilin φ g) (hg.pullbackBilin φ) =
      pullbackBilin φ (einsteinOfForm g hg) := by
  ext u v
  exact (map_metricEinstein (pullbackLinearIsometryEquiv g hg φ)
    (pullbackLinearIsometryEquiv_lie g hg φ)
    (toWithMetricForm (pullbackBilin φ g) (hg.pullbackBilin φ) u)
    (toWithMetricForm (pullbackBilin φ g) (hg.pullbackBilin φ) v)).symm

/-- Automorphism invariance of `scalarCurvOfForm`. -/
theorem scalarCurvOfForm_pullbackBilin (φ : L ≃ₗ⁅ℝ⁆ L) :
    scalarCurvOfForm (pullbackBilin φ g) (hg.pullbackBilin φ) = scalarCurvOfForm g hg :=
  (map_metricScalarCurv (pullbackLinearIsometryEquiv g hg φ)
    (pullbackLinearIsometryEquiv_lie g hg φ)).symm

/-- Automorphism equivariance of `sectionalCurvOfForm`. -/
theorem sectionalCurvOfForm_pullbackBilin (φ : L ≃ₗ⁅ℝ⁆ L) (X Y : L) :
    sectionalCurvOfForm (pullbackBilin φ g) (hg.pullbackBilin φ) X Y =
      sectionalCurvOfForm g hg (φ X) (φ Y) :=
  (map_metricSectionalCurv (pullbackLinearIsometryEquiv g hg φ)
    (pullbackLinearIsometryEquiv_lie g hg φ)
    (toWithMetricForm (pullbackBilin φ g) (hg.pullbackBilin φ) X)
    (toWithMetricForm (pullbackBilin φ g) (hg.pullbackBilin φ) Y)).symm

/-! #### Homothetic Scaling Laws -/

private def smulLinearIsometryEquiv {c : ℝ} (hc : 0 < c) :
    WithMetricForm L g hg ≃ₗᵢ[ℝ] WithMetricForm L (c • g) (hg.smul hc) :=
  let s := Real.sqrt c
  have hs : s ≠ 0 := Real.sqrt_ne_zero'.mpr hc
  ({ toFun := fun x ↦ toWithMetricForm (c • g) (hg.smul hc) (s⁻¹ • ofWithMetricForm g hg x)
     invFun := fun y ↦ toWithMetricForm g hg (s • ofWithMetricForm (c • g) (hg.smul hc) y)
     left_inv := fun x ↦ by
       change toWithMetricForm g hg (s • (s⁻¹ • ofWithMetricForm g hg x)) = x
       rw [smul_smul, mul_inv_cancel₀ hs, one_smul, toWithMetricForm_ofWithMetricForm]
     right_inv := fun y ↦ by
       change toWithMetricForm (c • g) (hg.smul hc)
         (s⁻¹ • (s • ofWithMetricForm (c • g) (hg.smul hc) y)) = y
       rw [smul_smul, inv_mul_cancel₀ hs, one_smul, toWithMetricForm_ofWithMetricForm]
     map_add' := fun x y ↦ by rw [ofWithMetricForm_add, smul_add, toWithMetricForm_add]
     map_smul' := fun r x ↦ by
       rw [ofWithMetricForm_smul, smul_comm, toWithMetricForm_smul]; rfl } :
    WithMetricForm L g hg ≃ₗ[ℝ] WithMetricForm L (c • g) (hg.smul hc)).isometryOfInner
    fun x y ↦ by
      change c * g (s⁻¹ • ofWithMetricForm g hg x) (s⁻¹ • ofWithMetricForm g hg y) =
        g (ofWithMetricForm g hg x) (ofWithMetricForm g hg y)
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      have hsq : c * (s⁻¹ * s⁻¹) = 1 := by
        rw [← mul_inv, Real.mul_self_sqrt hc.le, mul_inv_cancel₀ hc.ne']
      linear_combination g (ofWithMetricForm g hg x) (ofWithMetricForm g hg y) * hsq

private theorem smul_metricLeviCivita {c : ℝ} (hc : 0 < c) (u v : L) :
    metricLeviCivita (toWithMetricForm (c • g) (hg.smul hc) u)
        (toWithMetricForm (c • g) (hg.smul hc) v) =
      toWithMetricForm (c • g) (hg.smul hc)
        (ofWithMetricForm g hg (metricLeviCivita (toWithMetricForm g hg u)
          (toWithMetricForm g hg v))) := by
  symm; rw [eq_metricLeviCivita_iff]; intro z
  set w := ofWithMetricForm (c • g) (hg.smul hc) z
  have hz : z = toWithMetricForm (c • g) (hg.smul hc) w := rfl
  rw [hz]
  have h1 := two_mul_inner_metricLeviCivita (toWithMetricForm g hg u) (toWithMetricForm g hg v)
    (toWithMetricForm g hg w)
  have hinner (a b : L) :
      ⟪toWithMetricForm (c • g) (hg.smul hc) a, toWithMetricForm (c • g) (hg.smul hc) b⟫ =
        c * ⟪toWithMetricForm g hg a, toWithMetricForm g hg b⟫ := rfl
  rw [← toWithMetricForm_lie, ← toWithMetricForm_lie, ← toWithMetricForm_lie] at h1
  rw [← toWithMetricForm_lie, ← toWithMetricForm_lie, ← toWithMetricForm_lie,
    hinner, hinner, hinner, hinner]
  change 2 * (c * ⟪metricLeviCivita (toWithMetricForm g hg u) (toWithMetricForm g hg v),
      toWithMetricForm g hg w⟫) = _
  linear_combination c * h1

private theorem smul_metricCurvature {c : ℝ} (hc : 0 < c) (u v w : L) :
    metricCurvature (toWithMetricForm (c • g) (hg.smul hc) u)
        (toWithMetricForm (c • g) (hg.smul hc) v)
        (toWithMetricForm (c • g) (hg.smul hc) w) =
      toWithMetricForm (c • g) (hg.smul hc)
        (ofWithMetricForm g hg (metricCurvature (toWithMetricForm g hg u)
          (toWithMetricForm g hg v) (toWithMetricForm g hg w))) := by
  simp only [metricCurvature_def, ← toWithMetricForm_lie, smul_metricLeviCivita g hg hc,
    toWithMetricForm_ofWithMetricForm, ← toWithMetricForm_sub, ← ofWithMetricForm_sub]

private theorem smul_metricRiemann4 {c : ℝ} (hc : 0 < c) (u v w z : L) :
    metricRiemann4 (toWithMetricForm (c • g) (hg.smul hc) u)
        (toWithMetricForm (c • g) (hg.smul hc) v)
        (toWithMetricForm (c • g) (hg.smul hc) w)
        (toWithMetricForm (c • g) (hg.smul hc) z) =
      c * metricRiemann4 (toWithMetricForm g hg u) (toWithMetricForm g hg v)
        (toWithMetricForm g hg w) (toWithMetricForm g hg z) := by
  rw [metricRiemann4_def, metricRiemann4_def, smul_metricCurvature g hg hc]; rfl

/-- Scale invariance of the Ricci tensor under homothetic metric rescaling $g \mapsto c g$. -/
theorem ricciOfForm_smul {c : ℝ} (hc : 0 < c) :
    ricciOfForm (c • g) (hg.smul hc) = ricciOfForm g hg := by
  ext u v
  let b := stdOrthonormalBasis ℝ (WithMetricForm L g hg)
  let ψ := smulLinearIsometryEquiv g hg hc
  rw [ricciOfForm_apply, ricciOfForm_apply, metricRicci_eq_sum_inner (b.map ψ),
    metricRicci_eq_sum_inner b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbi : (b.map ψ) i =
      (Real.sqrt c)⁻¹ •
        toWithMetricForm (c • g) (hg.smul hc) (ofWithMetricForm g hg (b i)) := rfl
  rw [hbi, metricCurvature_smul_first, real_inner_smul_left, real_inner_smul_right,
    smul_metricCurvature g hg hc, toWithMetricForm_ofWithMetricForm]
  change (Real.sqrt c)⁻¹ * ((Real.sqrt c)⁻¹ *
    (c * ⟪b i, metricCurvature (b i) (toWithMetricForm g hg u) (toWithMetricForm g hg v)⟫)) = _
  have hsq : (Real.sqrt c)⁻¹ * ((Real.sqrt c)⁻¹ * c) = 1 := by
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hc.le, inv_mul_cancel₀ hc.ne']
  linear_combination ⟪b i, metricCurvature (b i) (toWithMetricForm g hg u)
    (toWithMetricForm g hg v)⟫ * hsq

/-- Scaling of the quadratic Riemann contraction: $\mathrm{Rm}^2_{c g} = c^{-1} \mathrm{Rm}^2_g$. -/
theorem quadRiemannOfForm_smul {c : ℝ} (hc : 0 < c) :
    quadRiemannOfForm (c • g) (hg.smul hc) = c⁻¹ • quadRiemannOfForm g hg := by
  ext u v
  let b := stdOrthonormalBasis ℝ (WithMetricForm L g hg)
  let ψ := smulLinearIsometryEquiv g hg hc
  rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, quadRiemannOfForm_apply,
    quadRiemannOfForm_apply, metricQuadRiemann_eq_sum (b.map ψ), metricQuadRiemann_eq_sum b,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hbm (m) : (b.map ψ) m =
      (Real.sqrt c)⁻¹ •
        toWithMetricForm (c • g) (hg.smul hc) (ofWithMetricForm g hg (b m)) := rfl
  simp only [hbm, metricRiemann4_smul_second, metricRiemann4_smul_third, metricRiemann4_smul_fourth,
    smul_metricRiemann4 g hg hc, toWithMetricForm_ofWithMetricForm]
  have h1 : (Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹ = c⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hc.le]
  have h2 : c * c⁻¹ = 1 := mul_inv_cancel₀ hc.ne'
  have hcoef : ((Real.sqrt c)⁻¹ * ((Real.sqrt c)⁻¹ * ((Real.sqrt c)⁻¹ * c))) *
      ((Real.sqrt c)⁻¹ * ((Real.sqrt c)⁻¹ * ((Real.sqrt c)⁻¹ * c))) = c⁻¹ := by
    calc _ = ((Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹) * ((Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹) *
              ((Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹) * (c * c) := by ring
      _ = c⁻¹ * (c * c⁻¹) * (c * c⁻¹) := by rw [h1]; ring
      _ = c⁻¹ := by rw [h2, mul_one, mul_one]
  linear_combination (metricRiemann4 (toWithMetricForm g hg u) (b i) (b j) (b k) *
    metricRiemann4 (toWithMetricForm g hg v) (b i) (b j) (b k)) * hcoef

/-- Scaling of scalar curvature: $\mathrm{Scal}_{c g} = c^{-1} \mathrm{Scal}_g$. -/
theorem scalarCurvOfForm_smul {c : ℝ} (hc : 0 < c) :
    scalarCurvOfForm (c • g) (hg.smul hc) = c⁻¹ * scalarCurvOfForm g hg := by
  let b := stdOrthonormalBasis ℝ (WithMetricForm L g hg)
  let ψ := smulLinearIsometryEquiv g hg hc
  rw [scalarCurvOfForm_def, scalarCurvOfForm_def, metricScalarCurv_eq_sum (b.map ψ),
    metricScalarCurv_eq_sum b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbi : (b.map ψ) i =
      (Real.sqrt c)⁻¹ •
        toWithMetricForm (c • g) (hg.smul hc) (ofWithMetricForm g hg (b i)) := rfl
  rw [hbi, metricRicci_smul_left, metricRicci_smul_right]
  have hric : metricRicci (toWithMetricForm (c • g) (hg.smul hc) (ofWithMetricForm g hg (b i)))
      (toWithMetricForm (c • g) (hg.smul hc) (ofWithMetricForm g hg (b i))) =
      metricRicci (b i) (b i) := by
    simpa only [ricciOfForm_apply, toWithMetricForm_ofWithMetricForm] using
      congrArg (fun B : LinearMap.BilinForm ℝ L ↦
        B (ofWithMetricForm g hg (b i)) (ofWithMetricForm g hg (b i))) (ricciOfForm_smul g hg hc)
  rw [hric, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hc.le]

/-- Scale invariance of the Einstein tensor under homothetic metric rescaling $g \mapsto c g$. -/
theorem einsteinOfForm_smul {c : ℝ} (hc : 0 < c) :
    einsteinOfForm (c • g) (hg.smul hc) = einsteinOfForm g hg := by
  ext u v
  rw [einsteinOfForm_apply, einsteinOfForm_apply, metricEinstein_def, metricEinstein_def]
  have hric := congrArg (fun B : LinearMap.BilinForm ℝ L ↦ B u v) (ricciOfForm_smul g hg hc)
  simp only [ricciOfForm_apply] at hric
  rw [hric, show metricScalarCurv (WithMetricForm L (c • g) (hg.smul hc)) =
      c⁻¹ * metricScalarCurv (WithMetricForm L g hg) from scalarCurvOfForm_smul g hg hc,
    withMetricForm_inner, withMetricForm_inner, LinearMap.smul_apply, LinearMap.smul_apply,
    smul_eq_mul]
  field_simp [hc.ne']

/-- Scaling of sectional curvature: $K_{c g}(X, Y) = c^{-1} K_g(X, Y)$. -/
theorem sectionalCurvOfForm_smul {c : ℝ} (hc : 0 < c) (X Y : L) :
    sectionalCurvOfForm (c • g) (hg.smul hc) X Y = c⁻¹ * sectionalCurvOfForm g hg X Y := by
  rw [sectionalCurvOfForm_def, sectionalCurvOfForm_def, metricSectionalCurv_def,
    metricSectionalCurv_def, metricSectionalNum_def, metricSectionalNum_def,
    ← metricRiemann4_def, ← metricRiemann4_def, smul_metricRiemann4 g hg hc,
    metricAreaForm_def, metricAreaForm_def, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    withMetricForm_inner, withMetricForm_inner, withMetricForm_inner,
    withMetricForm_inner, withMetricForm_inner, withMetricForm_inner]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  have harea : c * g X X * (c * g Y Y) - (c * g X Y) ^ 2 = c ^ 2 * (g X X * g Y Y - g X Y ^ 2) := by
    ring
  rw [harea]
  by_cases hA : g X X * g Y Y - g X Y ^ 2 = 0
  · simp [hA]
  · field_simp [hc.ne', hA]

/-! #### Isometric Lie-Equivalence Transport -/

private def isoOfLieIsometry {L₂ : Type*} [PaperLib.NormedLieRing L₂]
    [InnerProductLieAlgebra ℝ L₂] (φ : L ≃ₗ⁅ℝ⁆ L₂)
    (hφ : ∀ u v : L, ⟪φ u, φ v⟫ = g u v) :
    WithMetricForm L g hg ≃ₗᵢ[ℝ] L₂ :=
  ((withMetricFormEquiv g hg).trans φ).toLinearEquiv.isometryOfInner fun _ _ ↦ hφ _ _

private theorem isoOfLieIsometry_lie {L₂ : Type*} [PaperLib.NormedLieRing L₂]
    [InnerProductLieAlgebra ℝ L₂] (φ : L ≃ₗ⁅ℝ⁆ L₂)
    (hφ : ∀ u v : L, ⟪φ u, φ v⟫ = g u v)
    (x y : WithMetricForm L g hg) :
    isoOfLieIsometry g hg φ hφ ⁅x, y⁆ =
      ⁅isoOfLieIsometry g hg φ hφ x, isoOfLieIsometry g hg φ hφ y⁆ :=
  φ.map_lie _ _

private theorem ricciOfForm_eq_of_lieIsometry {L₂ : Type*} [PaperLib.NormedLieRing L₂]
    [InnerProductLieAlgebra ℝ L₂] [FiniteDimensional ℝ L₂] (φ : L ≃ₗ⁅ℝ⁆ L₂)
    (hφ : ∀ u v : L, ⟪φ u, φ v⟫ = g u v) (u v : L) :
    ricciOfForm g hg u v = metricRicci (φ u) (φ v) :=
  (map_metricRicci (isoOfLieIsometry g hg φ hφ) (isoOfLieIsometry_lie g hg φ hφ)
    (toWithMetricForm g hg u) (toWithMetricForm g hg v)).symm

private theorem quadRiemannOfForm_eq_of_lieIsometry {L₂ : Type*} [PaperLib.NormedLieRing L₂]
    [InnerProductLieAlgebra ℝ L₂] [FiniteDimensional ℝ L₂] (φ : L ≃ₗ⁅ℝ⁆ L₂)
    (hφ : ∀ u v : L, ⟪φ u, φ v⟫ = g u v) (u v : L) :
    quadRiemannOfForm g hg u v = metricQuadRiemann (φ u) (φ v) :=
  (map_metricQuadRiemann (isoOfLieIsometry g hg φ hφ) (isoOfLieIsometry_lie g hg φ hφ)
    (toWithMetricForm g hg u) (toWithMetricForm g hg v)).symm

private theorem einsteinOfForm_eq_of_lieIsometry {L₂ : Type*} [PaperLib.NormedLieRing L₂]
    [InnerProductLieAlgebra ℝ L₂] [FiniteDimensional ℝ L₂] (φ : L ≃ₗ⁅ℝ⁆ L₂)
    (hφ : ∀ u v : L, ⟪φ u, φ v⟫ = g u v) (u v : L) :
    einsteinOfForm g hg u v = metricEinstein (φ u) (φ v) :=
  (map_metricEinstein (isoOfLieIsometry g hg φ hφ) (isoOfLieIsometry_lie g hg φ hφ)
    (toWithMetricForm g hg u) (toWithMetricForm g hg v)).symm

private theorem scalarCurvOfForm_eq_of_lieIsometry {L₂ : Type*} [PaperLib.NormedLieRing L₂]
    [InnerProductLieAlgebra ℝ L₂] [FiniteDimensional ℝ L₂] (φ : L ≃ₗ⁅ℝ⁆ L₂)
    (hφ : ∀ u v : L, ⟪φ u, φ v⟫ = g u v) :
    scalarCurvOfForm g hg = metricScalarCurv L₂ :=
  (map_metricScalarCurv (isoOfLieIsometry g hg φ hφ) (isoOfLieIsometry_lie g hg φ hφ)).symm

private theorem sectionalNumOfForm_eq_of_lieIsometry {L₂ : Type*} [PaperLib.NormedLieRing L₂]
    [InnerProductLieAlgebra ℝ L₂] [FiniteDimensional ℝ L₂] (φ : L ≃ₗ⁅ℝ⁆ L₂)
    (hφ : ∀ u v : L, ⟪φ u, φ v⟫ = g u v) (X Y : L) :
    sectionalNumOfForm g hg X Y = metricSectionalNum (φ X) (φ Y) :=
  (map_metricRiemann4 (isoOfLieIsometry g hg φ hφ) (isoOfLieIsometry_lie g hg φ hφ)
    (toWithMetricForm g hg X) (toWithMetricForm g hg Y)
    (toWithMetricForm g hg Y) (toWithMetricForm g hg X)).symm

private theorem sectionalCurvOfForm_eq_of_lieIsometry {L₂ : Type*} [PaperLib.NormedLieRing L₂]
    [InnerProductLieAlgebra ℝ L₂] [FiniteDimensional ℝ L₂] (φ : L ≃ₗ⁅ℝ⁆ L₂)
    (hφ : ∀ u v : L, ⟪φ u, φ v⟫ = g u v) (X Y : L) :
    sectionalCurvOfForm g hg X Y = metricSectionalCurv (φ X) (φ Y) :=
  (map_metricSectionalCurv (isoOfLieIsometry g hg φ hφ) (isoOfLieIsometry_lie g hg φ hφ)
    (toWithMetricForm g hg X) (toWithMetricForm g hg Y)).symm

end CurvatureOfForm

/-! #### Bridges to `innerₗ` on an `InnerProductLieAlgebra` -/

section InnerBridge

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L]

@[simp] theorem ricciOfForm_innerₗ :
    ricciOfForm (innerₗ L) (isInnerProductForm_innerₗ L) = metricRicciBilin := by
  ext u v
  exact ricciOfForm_eq_of_lieIsometry (innerₗ L) (isInnerProductForm_innerₗ L)
    (LieEquiv.refl (R := ℝ) (L₁ := L)) (fun _ _ ↦ rfl) u v

@[simp] theorem quadRiemannOfForm_innerₗ :
    quadRiemannOfForm (innerₗ L) (isInnerProductForm_innerₗ L) = metricQuadRiemannBilin := by
  ext u v
  exact quadRiemannOfForm_eq_of_lieIsometry (innerₗ L) (isInnerProductForm_innerₗ L)
    (LieEquiv.refl (R := ℝ) (L₁ := L)) (fun _ _ ↦ rfl) u v

@[simp] theorem einsteinOfForm_innerₗ :
    einsteinOfForm (innerₗ L) (isInnerProductForm_innerₗ L) = metricEinsteinBilin := by
  ext u v
  exact einsteinOfForm_eq_of_lieIsometry (innerₗ L) (isInnerProductForm_innerₗ L)
    (LieEquiv.refl (R := ℝ) (L₁ := L)) (fun _ _ ↦ rfl) u v

@[simp] theorem scalarCurvOfForm_innerₗ :
    scalarCurvOfForm (innerₗ L) (isInnerProductForm_innerₗ L) = metricScalarCurv L :=
  scalarCurvOfForm_eq_of_lieIsometry (innerₗ L) (isInnerProductForm_innerₗ L)
    (LieEquiv.refl (R := ℝ) (L₁ := L)) (fun _ _ ↦ rfl)

@[simp] theorem sectionalNumOfForm_innerₗ (X Y : L) :
    sectionalNumOfForm (innerₗ L) (isInnerProductForm_innerₗ L) X Y = metricSectionalNum X Y :=
  sectionalNumOfForm_eq_of_lieIsometry (innerₗ L) (isInnerProductForm_innerₗ L)
    (LieEquiv.refl (R := ℝ) (L₁ := L)) (fun _ _ ↦ rfl) X Y

omit [FiniteDimensional ℝ L] in
@[simp] theorem areaFormOfForm_innerₗ (X Y : L) :
    areaFormOfForm (innerₗ L) (isInnerProductForm_innerₗ L) X Y = metricAreaForm X Y := by
  rw [areaFormOfForm_eq, metricAreaForm_def, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]; rfl

@[simp] theorem sectionalCurvOfForm_innerₗ (X Y : L) :
    sectionalCurvOfForm (innerₗ L) (isInnerProductForm_innerₗ L) X Y =
      metricSectionalCurv X Y :=
  sectionalCurvOfForm_eq_of_lieIsometry (innerₗ L) (isInnerProductForm_innerₗ L)
    (LieEquiv.refl (R := ℝ) (L₁ := L)) (fun _ _ ↦ rfl) X Y

end InnerBridge

/-! ### Geometric Metric Flows and Algebraic Solitons -/

section MetricFlows

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Congruence helper for dependent metric-form operators `Q g hg`. -/
theorem congr_metricFormOp
    (Q : ∀ g : LinearMap.BilinForm ℝ L, IsInnerProductForm g → LinearMap.BilinForm ℝ L)
    {g₁ g₂ : LinearMap.BilinForm ℝ L} (h : g₁ = g₂)
    (hg₁ : IsInnerProductForm g₁) (hg₂ : IsInnerProductForm g₂) :
    Q g₁ hg₁ = Q g₂ hg₂ := by subst h; rfl

/-- Automorphism equivariance of a metric-form operator `Q`:
$Q(\varphi^* g) = \varphi^* Q(g)$ for every $\varphi \in \mathrm{Aut}(L)$. -/
def IsAutomorphismEquivariant
    (Q : ∀ g : LinearMap.BilinForm ℝ L, IsInnerProductForm g → LinearMap.BilinForm ℝ L) :
    Prop :=
  ∀ (φ : L ≃ₗ⁅ℝ⁆ L) (g : LinearMap.BilinForm ℝ L) (hg : IsInnerProductForm g),
    Q (pullbackBilin φ g) (hg.pullbackBilin φ) = pullbackBilin φ (Q g hg)

@[simp, grind =] theorem isAutomorphismEquivariant_iff
    (Q : ∀ g : LinearMap.BilinForm ℝ L, IsInnerProductForm g → LinearMap.BilinForm ℝ L) :
    IsAutomorphismEquivariant Q ↔
      ∀ (φ : L ≃ₗ⁅ℝ⁆ L) (g : LinearMap.BilinForm ℝ L) (hg : IsInnerProductForm g),
        Q (pullbackBilin φ g) (hg.pullbackBilin φ) = pullbackBilin φ (Q g hg) := Iff.rfl

theorem isAutomorphismEquivariant_ricciOfForm [FiniteDimensional ℝ L] :
    IsAutomorphismEquivariant (ricciOfForm (L := L)) :=
  fun φ g hg ↦ ricciOfForm_pullbackBilin g hg φ

theorem isAutomorphismEquivariant_quadRiemannOfForm [FiniteDimensional ℝ L] :
    IsAutomorphismEquivariant (quadRiemannOfForm (L := L)) :=
  fun φ g hg ↦ quadRiemannOfForm_pullbackBilin g hg φ

theorem isAutomorphismEquivariant_einsteinOfForm [FiniteDimensional ℝ L] :
    IsAutomorphismEquivariant (einsteinOfForm (L := L)) :=
  fun φ g hg ↦ einsteinOfForm_pullbackBilin g hg φ

theorem isAutomorphismEquivariant_self :
    IsAutomorphismEquivariant (fun (g : LinearMap.BilinForm ℝ L) _ ↦ g) := fun _ _ _ ↦ rfl

theorem isAutomorphismEquivariant_zero :
    IsAutomorphismEquivariant (fun (_ : LinearMap.BilinForm ℝ L) _ ↦ 0) :=
  fun φ _ _ ↦ (pullbackBilin_zero φ).symm

theorem isAutomorphismEquivariant_add
    {Q₁ Q₂ : ∀ g : LinearMap.BilinForm ℝ L,
      IsInnerProductForm g → LinearMap.BilinForm ℝ L}
    (h₁ : IsAutomorphismEquivariant Q₁) (h₂ : IsAutomorphismEquivariant Q₂) :
    IsAutomorphismEquivariant (fun g hg ↦ Q₁ g hg + Q₂ g hg) :=
  fun φ g hg ↦ by dsimp only; rw [h₁ φ g hg, h₂ φ g hg, pullbackBilin_add]

theorem isAutomorphismEquivariant_smul
    {Q : ∀ g : LinearMap.BilinForm ℝ L, IsInnerProductForm g → LinearMap.BilinForm ℝ L}
    (c : ℝ) (hQ : IsAutomorphismEquivariant Q) :
    IsAutomorphismEquivariant (fun g hg ↦ c • Q g hg) :=
  fun φ g hg ↦ by dsimp only; rw [hQ φ g hg, pullbackBilin_smul]

theorem isAutomorphismEquivariant_neg
    {Q : ∀ g : LinearMap.BilinForm ℝ L, IsInnerProductForm g → LinearMap.BilinForm ℝ L}
    (hQ : IsAutomorphismEquivariant Q) :
    IsAutomorphismEquivariant (fun g hg ↦ -Q g hg) :=
  fun φ g hg ↦ by dsimp only; rw [hQ φ g hg, pullbackBilin_neg]

/-- A family $t \mapsto g(t)$ of inner-product forms on $L$ solves the geometric metric flow
$\frac{d}{dt} g(t) = Q(g(t))$ on $S \subseteq \mathbb{R}$. -/
def IsMetricFlowOn
    (Q : ∀ g : LinearMap.BilinForm ℝ L, IsInnerProductForm g → LinearMap.BilinForm ℝ L)
    (g : ℝ → LinearMap.BilinForm ℝ L) (S : Set ℝ)
    (hg : ∀ t ∈ S, IsInnerProductForm (g t)) : Prop :=
  ∀ t (ht : t ∈ S), ∀ u v : L, HasDerivAt (fun s ↦ g s u v) (Q (g t) (hg t ht) u v) t

@[simp, grind =] theorem isMetricFlowOn_iff
    (Q : ∀ g : LinearMap.BilinForm ℝ L, IsInnerProductForm g → LinearMap.BilinForm ℝ L)
    (g : ℝ → LinearMap.BilinForm ℝ L) (S : Set ℝ)
    (hg : ∀ t ∈ S, IsInnerProductForm (g t)) :
    IsMetricFlowOn Q g S hg ↔
      ∀ t (ht : t ∈ S), ∀ u v : L, HasDerivAt (fun s ↦ g s u v) (Q (g t) (hg t ht) u v) t :=
  Iff.rfl

/-- An inner-product form $g_0$ is a *steady algebraic soliton* for `Q` if there exists a curve
$\varphi \colon \mathbb{R} \to \mathrm{Aut}(L)$ with $\varphi(0) = \mathrm{id}$, differentiable at
$0$, whose pullback $g(t) = \varphi(t)^* g_0$ solves $\dot{g} = Q(g)$ on $\mathbb{R}$. -/
def IsSteadyAlgebraicSoliton
    (Q : ∀ g : LinearMap.BilinForm ℝ L, IsInnerProductForm g → LinearMap.BilinForm ℝ L)
    (g₀ : LinearMap.BilinForm ℝ L) (hg₀ : IsInnerProductForm g₀) : Prop :=
  ∃ φ : ℝ → L ≃ₗ⁅ℝ⁆ L,
    φ 0 = LieEquiv.refl ∧
    (∀ u : L, DifferentiableAt ℝ (fun t ↦ toWithMetricForm g₀ hg₀ (φ t u)) 0) ∧
    IsMetricFlowOn Q (fun t ↦ pullbackBilin (φ t) g₀) Set.univ
      (fun t _ ↦ hg₀.pullbackBilin (φ t))

/-- Definitional characterization of `IsSteadyAlgebraicSoliton`. -/
theorem isSteadyAlgebraicSoliton_iff
    {Q : ∀ g : LinearMap.BilinForm ℝ L, IsInnerProductForm g → LinearMap.BilinForm ℝ L}
    {g₀ : LinearMap.BilinForm ℝ L} {hg₀ : IsInnerProductForm g₀} :
    IsSteadyAlgebraicSoliton Q g₀ hg₀ ↔
      ∃ φ : ℝ → L ≃ₗ⁅ℝ⁆ L,
        φ 0 = LieEquiv.refl ∧
        (∀ u : L, DifferentiableAt ℝ (fun t ↦ toWithMetricForm g₀ hg₀ (φ t u)) 0) ∧
        IsMetricFlowOn Q (fun t ↦ pullbackBilin (φ t) g₀) Set.univ
          (fun t _ ↦ hg₀.pullbackBilin (φ t)) :=
  Iff.rfl

/-- Algebraic soliton derivation equation $Q(g_0)(u, v) = c\, g_0(u, v) + g_0(D u, v) + g_0(u, D v)$
for some Lie derivation $D \in \mathrm{Der}(L)$ and cosmological constant $c \in \mathbb{R}$. -/
def IsAlgebraicSolitonDeriv
    (Q : ∀ g : LinearMap.BilinForm ℝ L, IsInnerProductForm g → LinearMap.BilinForm ℝ L)
    (g₀ : LinearMap.BilinForm ℝ L) (hg₀ : IsInnerProductForm g₀) (c : ℝ) : Prop :=
  ∃ D : LieDerivation ℝ L L,
    ∀ u v : L, Q g₀ hg₀ u v = c * g₀ u v + (g₀ (D u) v + g₀ u (D v))

/-- Definitional characterization of `IsAlgebraicSolitonDeriv`. -/
theorem isAlgebraicSolitonDeriv_iff
    {Q : ∀ g : LinearMap.BilinForm ℝ L, IsInnerProductForm g → LinearMap.BilinForm ℝ L}
    {g₀ : LinearMap.BilinForm ℝ L} {hg₀ : IsInnerProductForm g₀} {c : ℝ} :
    IsAlgebraicSolitonDeriv Q g₀ hg₀ c ↔
      ∃ D : LieDerivation ℝ L L,
        ∀ u v : L, Q g₀ hg₀ u v = c * g₀ u v + (g₀ (D u) v + g₀ u (D v)) :=
  Iff.rfl

/-- Every steady algebraic soliton on a finite-dimensional real Lie algebra satisfies the steady
($c = 0$) algebraic soliton derivation equation. -/
theorem IsSteadyAlgebraicSoliton.isAlgebraicSolitonDeriv_zero [FiniteDimensional ℝ L]
    {Q : ∀ g : LinearMap.BilinForm ℝ L, IsInnerProductForm g → LinearMap.BilinForm ℝ L}
    {g₀ : LinearMap.BilinForm ℝ L} {hg₀ : IsInnerProductForm g₀}
    (hsol : IsSteadyAlgebraicSoliton Q g₀ hg₀) :
    IsAlgebraicSolitonDeriv Q g₀ hg₀ 0 := by
  obtain ⟨φ, hφ0, hdiff, hflow⟩ := hsol
  let V := WithMetricForm L g₀ hg₀
  let f : L → ℝ → V := fun u t ↦ toWithMetricForm g₀ hg₀ (φ t u)
  have hf0 (u : L) : f u 0 = toWithMetricForm g₀ hg₀ u := by
    simp only [f, hφ0, LieEquiv.refl_apply]
  have hfd (u : L) : HasDerivAt (f u) (deriv (f u) 0) 0 := (hdiff u).hasDerivAt
  let brCLM : V →L[ℝ] (V →L[ℝ] V) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ V x)
        map_add' := fun x y ↦ by ext z; exact add_lie x y z
        map_smul' := fun c x ↦ by ext z; exact smul_lie c x z }
  have hleib (u v : L) :
      deriv (f ⁅u, v⁆) 0 = ⁅f u 0, deriv (f v) 0⁆ + ⁅deriv (f u) 0, f v 0⁆ := by
    have heq : f ⁅u, v⁆ = fun t ↦ ((⇑brCLM ∘ f u) t) (f v t) := funext fun t ↦ by
      change toWithMetricForm g₀ hg₀ (φ t ⁅u, v⁆) = ⁅f u t, f v t⁆
      rw [LieEquiv.map_lie]; rfl
    have h1 := brCLM.hasFDerivAt.comp_hasDerivAt 0 (hfd u)
    rw [heq, (h1.clm_apply (hfd v)).deriv, add_comm]; rfl
  let D : LieDerivation ℝ L L :=
    { toFun := fun u ↦ ofWithMetricForm g₀ hg₀ (deriv (f u) 0)
      map_add' := fun u v ↦ by
        have heq : f (u + v) = fun t ↦ f u t + f v t := funext fun t ↦ by simp [f]
        have h : deriv (f (u + v)) 0 = deriv (f u) 0 + deriv (f v) 0 :=
          heq ▸ ((hfd u).add (hfd v)).deriv
        rw [h]; rfl
      map_smul' := fun c u ↦ by
        have heq : f (c • u) = fun t ↦ c • f u t := funext fun t ↦ by simp [f]
        have h : deriv (f (c • u)) 0 = c • deriv (f u) 0 := heq ▸ ((hfd u).const_smul c).deriv
        rw [h]; rfl
      leibniz' := fun u v ↦ by
        have h := congrArg (ofWithMetricForm g₀ hg₀) (hleib u v)
        rw [ofWithMetricForm_add, ofWithMetricForm_lie, ofWithMetricForm_lie, hf0 u, hf0 v,
          ofWithMetricForm_toWithMetricForm, ofWithMetricForm_toWithMetricForm] at h
        change ofWithMetricForm g₀ hg₀ (deriv (f ⁅u, v⁆) 0) =
          ⁅u, ofWithMetricForm g₀ hg₀ (deriv (f v) 0)⁆ -
            ⁅v, ofWithMetricForm g₀ hg₀ (deriv (f u) 0)⁆
        rw [h, ← lie_skew v]; abel }
  refine ⟨D, fun u v ↦ ?_⟩
  have h1 : HasDerivAt (fun s ↦ pullbackBilin (φ s) g₀ u v)
      (⟪f u 0, deriv (f v) 0⟫ + ⟪deriv (f u) 0, f v 0⟫) 0 := (hfd u).inner ℝ (hfd v)
  have h2 := hflow 0 (Set.mem_univ 0) u v
  have hq : Q (pullbackBilin (φ 0) g₀) (hg₀.pullbackBilin (φ 0)) u v = Q g₀ hg₀ u v :=
    congrArg (fun B : LinearMap.BilinForm ℝ L ↦ B u v)
      (congr_metricFormOp Q (by rw [hφ0, pullbackBilin_refl]) (hg₀.pullbackBilin (φ 0)) hg₀)
  rw [hq] at h2
  have heq := h2.unique h1
  rw [hf0 u, hf0 v, ← toWithMetricForm_ofWithMetricForm g₀ hg₀ (deriv (f v) 0),
    ← toWithMetricForm_ofWithMetricForm g₀ hg₀ (deriv (f u) 0),
    withMetricForm_inner, withMetricForm_inner] at heq
  change Q g₀ hg₀ u v = 0 * g₀ u v + (g₀ (ofWithMetricForm g₀ hg₀ (deriv (f u) 0)) v +
    g₀ u (ofWithMetricForm g₀ hg₀ (deriv (f v) 0)))
  linarith

end MetricFlows

/-! ### Diagonal Metrics, Moving Frame, and Bracket Flow in Dimension 3 -/

section DiagonalMetrics

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]

/-- Diagonal bilinear form $\sum_{i=0}^2 x_i \langle u, e_i \rangle \langle v, e_i \rangle$
relative to an orthonormal basis `e : OrthonormalBasis (Fin 3) ℝ L`. -/
def diagBilin (e : OrthonormalBasis (Fin 3) ℝ L) (x : Fin 3 → ℝ) :
    LinearMap.BilinForm ℝ L :=
  LinearMap.mk₂ ℝ (fun u v ↦ ∑ i : Fin 3, x i * ⟪u, e i⟫ * ⟪v, e i⟫)
    (fun u₁ u₂ v ↦ by simp only [inner_add_left, mul_add, add_mul, Finset.sum_add_distrib])
    (fun c u v ↦ by
      simp only [real_inner_smul_left, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring)
    (fun u v₁ v₂ ↦ by simp only [inner_add_left, mul_add, Finset.sum_add_distrib])
    (fun c u v ↦ by
      simp only [real_inner_smul_left, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring)

theorem diagBilin_def (e : OrthonormalBasis (Fin 3) ℝ L) (x : Fin 3 → ℝ) (u v : L) :
    diagBilin e x u v = ∑ i : Fin 3, x i * ⟪u, e i⟫ * ⟪v, e i⟫ := rfl

theorem diagBilin_apply (e : OrthonormalBasis (Fin 3) ℝ L) (x : Fin 3 → ℝ)
    (u v : L) : diagBilin e x u v = ∑ i : Fin 3, x i * ⟪u, e i⟫ * ⟪v, e i⟫ := rfl

@[simp, grind =] theorem diagBilin_basis (e : OrthonormalBasis (Fin 3) ℝ L) (x : Fin 3 → ℝ)
    (i j : Fin 3) : diagBilin e x (e i) (e j) = if i = j then x i else 0 := by
  rw [diagBilin_apply, Finset.sum_eq_single i]
  · rw [e.inner_eq_one, mul_one, e.inner_eq_ite]; by_cases h : i = j <;> simp [h, eq_comm]
  · intro k _ hki; rw [e.inner_eq_zero (Ne.symm hki), mul_zero, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- The constant-ones diagonal bilinear form recovers the ambient inner product `innerₗ L`. -/
@[simp] theorem diagBilin_ones (e : OrthonormalBasis (Fin 3) ℝ L) :
    diagBilin e (fun _ ↦ 1) = innerₗ L := by
  ext u v; rw [diagBilin_apply, innerₗ_apply_apply]
  simpa only [one_mul, real_inner_comm (e _)] using e.sum_inner_mul_inner u v

/-- A diagonal bilinear form `diagBilin e x` is an inner-product form if and only if every weight
`x i` is strictly positive. -/
theorem isInnerProductForm_diagBilin_iff (e : OrthonormalBasis (Fin 3) ℝ L) (x : Fin 3 → ℝ) :
    IsInnerProductForm (diagBilin e x) ↔ ∀ i : Fin 3, 0 < x i := by
  refine ⟨fun h i ↦ ?_, fun hx ↦ ⟨fun u v ↦ ?_, fun u hu ↦ ?_⟩⟩
  · have hne : e i ≠ 0 := fun hz ↦ by
      have h1 := e.orthonormal.1 i; rw [hz, norm_zero] at h1; norm_num at h1
    simpa only [diagBilin_basis, ↓reduceIte] using h.apply_self_pos hne
  · simp only [diagBilin_apply]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  · have hnz : ∃ i : Fin 3, ⟪u, e i⟫ ≠ 0 := by
      by_contra hall
      have h0 : ∀ i : Fin 3, ⟪u, e i⟫ = 0 := fun i ↦ by by_contra hi; exact hall ⟨i, hi⟩
      apply hu; rw [← e.sum_repr' u]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [real_inner_comm, h0 i, zero_smul]
    obtain ⟨i₀, hi₀⟩ := hnz
    rw [diagBilin_apply]
    have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ x i * ⟪u, e i⟫ * ⟪u, e i⟫ := fun i _ ↦ by
      rw [mul_assoc]; exact mul_nonneg (hx i).le (mul_self_nonneg _)
    have hpos : 0 < x i₀ * ⟪u, e i₀⟫ * ⟪u, e i₀⟫ := by
      rw [mul_assoc]; exact mul_pos (hx i₀) (mul_self_pos.mpr hi₀)
    exact lt_of_lt_of_le hpos (Finset.single_le_sum hnonneg (Finset.mem_univ i₀))

theorem isInnerProductForm_diagBilin (e : OrthonormalBasis (Fin 3) ℝ L) {x : Fin 3 → ℝ}
    (hx : ∀ i : Fin 3, 0 < x i) : IsInnerProductForm (diagBilin e x) :=
  (isInnerProductForm_diagBilin_iff e x).mpr hx

/-- Moving-frame Milnor structure constants
$\tilde{a}_i(x) = a_i \sqrt{\frac{x_i}{x_{i+1} x_{i+2}}}$. -/
def movingMilnorConst (a x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  a i * Real.sqrt (x i / (x (i + 1) * x (i + 2)))

theorem movingMilnorConst_def (a x : Fin 3 → ℝ) (i : Fin 3) :
    movingMilnorConst a x i = a i * Real.sqrt (x i / (x (i + 1) * x (i + 2))) := rfl

@[simp, grind =] theorem movingMilnorConst_zero (a x : Fin 3 → ℝ) :
    movingMilnorConst a x 0 = a 0 * Real.sqrt (x 0 / (x 1 * x 2)) := rfl

@[simp, grind =] theorem movingMilnorConst_one (a x : Fin 3 → ℝ) :
    movingMilnorConst a x 1 = a 1 * Real.sqrt (x 1 / (x 2 * x 0)) := rfl

@[simp, grind =] theorem movingMilnorConst_two (a x : Fin 3 → ℝ) :
    movingMilnorConst a x 2 = a 2 * Real.sqrt (x 2 / (x 0 * x 1)) := rfl

@[simp] theorem movingMilnorConst_ones (a : Fin 3 → ℝ) :
    movingMilnorConst a (fun _ ↦ 1) = a := by ext i; simp [movingMilnorConst]

/-- The $g_x$-orthonormal moving frame $\tilde{e}_i = x_i^{-1/2} e_i$ in
`WithMetricForm L (diagBilin e x) _`. -/
def movingFrame (e : OrthonormalBasis (Fin 3) ℝ L) (x : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) :
    OrthonormalBasis (Fin 3) ℝ
      (WithMetricForm L (diagBilin e x) (isInnerProductForm_diagBilin e hx)) :=
  let hg := isInnerProductForm_diagBilin e hx
  let v : Fin 3 → WithMetricForm L (diagBilin e x) hg :=
    fun i ↦ toWithMetricForm (diagBilin e x) hg ((Real.sqrt (x i))⁻¹ • e i)
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro i j
    simp only [v, withMetricForm_inner, map_smul, LinearMap.smul_apply, smul_eq_mul,
      diagBilin_basis]
    split_ifs with hij
    · subst hij
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hx i).le, inv_mul_cancel₀ (hx i).ne']
    · simp
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    intro y _
    have hexp : y = ∑ i : Fin 3, (⟪e i, ofWithMetricForm (diagBilin e x) hg y⟫ *
        Real.sqrt (x i)) • v i := by
      apply ofWithMetricForm_injective (diagBilin e x) hg
      let f : Fin 3 → WithMetricForm L (diagBilin e x) hg :=
        fun i ↦ (⟪e i, ofWithMetricForm (diagBilin e x) hg y⟫ * Real.sqrt (x i)) • v i
      let eL : WithMetricForm L (diagBilin e x) hg ≃ₗ[ℝ] L :=
        { toFun := ofWithMetricForm (diagBilin e x) hg
          invFun := toWithMetricForm (diagBilin e x) hg
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      rw [show ofWithMetricForm (diagBilin e x) hg (∑ i : Fin 3, f i) =
          ∑ i : Fin 3, ofWithMetricForm (diagBilin e x) hg (f i) from
        map_sum eL.toLinearMap f Finset.univ]
      conv_lhs => rw [← e.sum_repr' (ofWithMetricForm (diagBilin e x) hg y)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change _ = (⟪e i, ofWithMetricForm (diagBilin e x) hg y⟫ * Real.sqrt (x i)) •
        ((Real.sqrt (x i))⁻¹ • e i)
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hx i)), mul_one]
    rw [hexp]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  OrthonormalBasis.mk hon hsp

theorem movingFrame_apply (e : OrthonormalBasis (Fin 3) ℝ L) (x : Fin 3 → ℝ)
    (hx : ∀ i, 0 < x i) (i : Fin 3) :
    movingFrame e x hx i =
      toWithMetricForm (diagBilin e x) (isInnerProductForm_diagBilin e hx)
        ((Real.sqrt (x i))⁻¹ • e i) := by simp [movingFrame]

/-- If `e` is a Milnor basis with constants `a`, then `movingFrame e x hx` is a Milnor basis of
`WithMetricForm L (diagBilin e x) _` with constants `movingMilnorConst a x`. -/
theorem isMilnorBasis_movingFrame [FiniteDimensional ℝ L]
    {e : OrthonormalBasis (Fin 3) ℝ L} {a : Fin 3 → ℝ}
    (h : IsMilnorBasis e (a 0) (a 1) (a 2)) (x : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) :
    IsMilnorBasis (movingFrame e x hx)
      (movingMilnorConst a x 0) (movingMilnorConst a x 1) (movingMilnorConst a x 2) := by
  have hcyc (i : Fin 3) :
      ⁅movingFrame e x hx (i + 1), movingFrame e x hx (i + 2)⁆ =
        movingMilnorConst a x i • movingFrame e x hx i := by
    rw [movingFrame_apply, movingFrame_apply, movingFrame_apply, ← toWithMetricForm_lie,
      smul_lie, lie_smul, h.lie_cyclic i, smul_smul, smul_smul,
      ← toWithMetricForm_smul, smul_smul]
    congr 2
    rw [movingMilnorConst_def, Real.sqrt_div (hx i).le, Real.sqrt_mul (hx (i + 1)).le]
    have hs : Real.sqrt (x i) ≠ 0 := Real.sqrt_ne_zero'.mpr (hx i)
    have hs1 : Real.sqrt (x (i + 1)) ≠ 0 := Real.sqrt_ne_zero'.mpr (hx (i + 1))
    have hs2 : Real.sqrt (x (i + 2)) ≠ 0 := Real.sqrt_ne_zero'.mpr (hx (i + 2))
    field_simp [hs, hs1, hs2]
  exact ⟨hcyc 0, hcyc 1, hcyc 2⟩

private theorem bilin_eq_diag_sum_fin3 (e : OrthonormalBasis (Fin 3) ℝ L)
    (B : LinearMap.BilinForm ℝ L) (hdiag : ∀ {i j : Fin 3}, i ≠ j → B (e i) (e j) = 0)
    (u v : L) : B u v = ∑ i : Fin 3, B (e i) (e i) * ⟪u, e i⟫ * ⟪v, e i⟫ := by
  conv_lhs => rw [← e.sum_repr' u, ← e.sum_repr' v]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [real_inner_comm (e i) u, real_inner_comm (e i) v]; ring
  · intro j _ hji; rw [hdiag hji, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Equivalence between `IsMetricFlowOn` for a diagonal metric family `t ↦ diagBilin e (x t)` and
the three scalar ODEs $\dot{x}_i(t) = Q(g(t))(e_i, e_i)$, assuming `Q(g(t))` is diagonal in `e`. -/
theorem isMetricFlowOn_diagBilin_iff (e : OrthonormalBasis (Fin 3) ℝ L)
    (Q : ∀ g : LinearMap.BilinForm ℝ L, IsInnerProductForm g → LinearMap.BilinForm ℝ L)
    (x : ℝ → Fin 3 → ℝ) (S : Set ℝ)
    (hg : ∀ t ∈ S, IsInnerProductForm (diagBilin e (x t)))
    (hdiag : ∀ t (ht : t ∈ S), ∀ {i j : Fin 3}, i ≠ j →
      Q (diagBilin e (x t)) (hg t ht) (e i) (e j) = 0) :
    IsMetricFlowOn Q (fun t ↦ diagBilin e (x t)) S hg ↔
      ∀ t (ht : t ∈ S), ∀ i : Fin 3,
        HasDerivAt (fun s ↦ x s i) (Q (diagBilin e (x t)) (hg t ht) (e i) (e i)) t := by
  refine ⟨fun hflow t ht i ↦ ?_, fun hode t ht u v ↦ ?_⟩
  · simpa only [diagBilin_basis, ↓reduceIte] using hflow t ht (e i) (e i)
  · have heq : (fun s ↦ diagBilin e (x s) u v) =
        fun s ↦ ∑ i : Fin 3, x s i * (⟪u, e i⟫ * ⟪v, e i⟫) := funext fun s ↦ by
      rw [diagBilin_apply]; exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
    rw [heq, bilin_eq_diag_sum_fin3 e (Q (diagBilin e (x t)) (hg t ht)) (hdiag t ht) u v]
    exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      (hode t ht i).mul_const (⟪u, e i⟫ * ⟪v, e i⟫)).congr_deriv
      (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- **Diagonal Moving-Frame Bracket Flow.** Along any diagonal metric flow
$t \mapsto g(t) = \mathrm{diag}_e(x(t))$ solving $\dot{g} = Q(g)$ on $S$, the moving-frame Milnor
structure constants $\tilde{a}_i(t) = a_i \sqrt{x_i(t) / (x_{i+1}(t) x_{i+2}(t))}$ satisfy
$$\dot{\tilde{a}}_i(t) = \frac{1}{2} \tilde{a}_i(t)\bigl(q_i(t) - q_{i+1}(t) - q_{i+2}(t)\bigr),$$
where $q_j(t) = Q(g(t))(x_j(t)^{-1/2} e_j, x_j(t)^{-1/2} e_j)$. -/
theorem hasDerivAt_movingMilnorConst_of_isMetricFlowOn (e : OrthonormalBasis (Fin 3) ℝ L)
    (Q : ∀ g : LinearMap.BilinForm ℝ L, IsInnerProductForm g → LinearMap.BilinForm ℝ L)
    (a : Fin 3 → ℝ) (x : ℝ → Fin 3 → ℝ) (S : Set ℝ)
    (hx : ∀ t ∈ S, ∀ i : Fin 3, 0 < x t i)
    (hflow : IsMetricFlowOn Q (fun t ↦ diagBilin e (x t)) S
      (fun t ht ↦ isInnerProductForm_diagBilin e (hx t ht)))
    {t : ℝ} (ht : t ∈ S) (i : Fin 3) :
    let q : Fin 3 → ℝ := fun j ↦
      Q (diagBilin e (x t)) (isInnerProductForm_diagBilin e (hx t ht))
        ((Real.sqrt (x t j))⁻¹ • e j) ((Real.sqrt (x t j))⁻¹ • e j)
    HasDerivAt (fun s ↦ movingMilnorConst a (x s) i)
      ((1 / 2) * movingMilnorConst a (x t) i * (q i - q (i + 1) - q (i + 2))) t := by
  intro q
  have hxj (j : Fin 3) : HasDerivAt (fun s ↦ x s j) (x t j * q j) t := by
    have hd := hflow t ht (e j) (e j)
    simp only [diagBilin_basis, ↓reduceIte] at hd
    have hqj : x t j * q j =
        Q (diagBilin e (x t)) (isInnerProductForm_diagBilin e (hx t ht)) (e j) (e j) := by
      simp only [q, map_smul, LinearMap.smul_apply, smul_eq_mul]
      have hsq : x t j * ((Real.sqrt (x t j))⁻¹ * (Real.sqrt (x t j))⁻¹) = 1 := by
        rw [← mul_inv, Real.mul_self_sqrt (hx t ht j).le, mul_inv_cancel₀ (hx t ht j).ne']
      linear_combination Q (diagBilin e (x t)) (isInnerProductForm_diagBilin e (hx t ht))
        (e j) (e j) * hsq
    rwa [hqj]
  have hp1 : 0 < x t (i + 1) := hx t ht (i + 1)
  have hp2 : 0 < x t (i + 2) := hx t ht (i + 2)
  have hprod_pos : 0 < x t (i + 1) * x t (i + 2) := mul_pos hp1 hp2
  have hquot_pos : 0 < x t i / (x t (i + 1) * x t (i + 2)) := div_pos (hx t ht i) hprod_pos
  have hmul := (((hxj i).div ((hxj (i + 1)).mul (hxj (i + 2))) hprod_pos.ne').sqrt
    hquot_pos.ne').const_mul (a i)
  refine hmul.congr_deriv ?_
  rw [movingMilnorConst_def]
  simp only [Pi.div_apply, Pi.mul_apply]
  have hsne : Real.sqrt (x t i / (x t (i + 1) * x t (i + 2))) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr hquot_pos
  field_simp [hp1.ne', hp2.ne', hsne]
  rw [Real.sq_sqrt hquot_pos.le]; field_simp [hp1.ne', hp2.ne']; ring

end DiagonalMetrics

/-! ### Lafuente--Lauret Soliton Characterizations in a Milnor Basis -/

namespace IsMilnorBasis

section SolitonTFAE

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  {e : OrthonormalBasis (Fin 3) ℝ L} {a : Fin 3 → ℝ}

/-- Pulling back `innerₗ L` along `h.expDiagLieEquiv d hd t` yields
`diagBilin e (fun i ↦ exp (2 * t * d i))`. -/
theorem pullbackBilin_expDiagLieEquiv (h : IsMilnorBasis e (a 0) (a 1) (a 2)) (d : Fin 3 → ℝ)
    (hd : ∀ i : Fin 3, a i * (d (i + 1) + d (i + 2) - d i) = 0) (t : ℝ) :
    pullbackBilin (h.expDiagLieEquiv d hd t) (innerₗ L) =
      diagBilin e (fun i ↦ Real.exp (2 * t * d i)) := by
  ext u v
  rw [pullbackBilin_apply, innerₗ_apply_apply, diagBilin_apply,
    h.expDiagLieEquiv_apply, h.expDiagLieEquiv_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_smul_right, e.inner_eq_one, mul_one,
      real_inner_comm (e i) u, real_inner_comm (e i) v,
      show 2 * t * d i = t * d i + t * d i by ring, Real.exp_add]; ring
  · intro j _ hji
    rw [real_inner_smul_left, real_inner_smul_right, e.inner_eq_zero (Ne.symm hji),
      mul_zero, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- If `Q` is automorphism-equivariant and diagonal on `innerₗ L` with diagonal entries `2 * d i`,
then `t ↦ pullbackBilin (h.expDiagLieEquiv d hd t) (innerₗ L)` solves $\dot{g} = Q(g)$ on
$\mathbb{R}$. -/
theorem isMetricFlowOn_expDiagLieEquiv (h : IsMilnorBasis e (a 0) (a 1) (a 2))
    {Q : ∀ g : LinearMap.BilinForm ℝ L, IsInnerProductForm g → LinearMap.BilinForm ℝ L}
    (hQ : IsAutomorphismEquivariant Q)
    (hdiag : ∀ {i j : Fin 3}, i ≠ j →
      Q (innerₗ L) (isInnerProductForm_innerₗ L) (e i) (e j) = 0)
    (d : Fin 3 → ℝ) (hd : ∀ i : Fin 3, a i * (d (i + 1) + d (i + 2) - d i) = 0)
    (hval : ∀ i : Fin 3, Q (innerₗ L) (isInnerProductForm_innerₗ L) (e i) (e i) = 2 * d i) :
    IsMetricFlowOn Q (fun t ↦ pullbackBilin (h.expDiagLieEquiv d hd t) (innerₗ L)) Set.univ
      (fun t _ ↦ (isInnerProductForm_innerₗ L).pullbackBilin (h.expDiagLieEquiv d hd t)) := by
  intro t _ u v
  have hfun : (fun s ↦ pullbackBilin (h.expDiagLieEquiv d hd s) (innerₗ L) u v) =
      fun s ↦ ∑ i : Fin 3, Real.exp (2 * s * d i) * (⟪u, e i⟫ * ⟪v, e i⟫) :=
    funext fun s ↦ by
      rw [h.pullbackBilin_expDiagLieEquiv d hd s, diagBilin_apply]
      exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
  rw [hfun, hQ (h.expDiagLieEquiv d hd t) (innerₗ L) (isInnerProductForm_innerₗ L),
    pullbackBilin_apply,
    bilin_eq_diag_sum_fin3 e (Q (innerₗ L) (isInnerProductForm_innerₗ L)) hdiag]
  have hinner (w : L) (i : Fin 3) :
      ⟪h.expDiagLieEquiv d hd t w, e i⟫ = Real.exp (t * d i) * ⟪w, e i⟫ := by
    rw [h.expDiagLieEquiv_apply, sum_inner, Finset.sum_eq_single i]
    · rw [real_inner_smul_left, e.inner_eq_one, mul_one, real_inner_comm]
    · intro j _ hji; rw [real_inner_smul_left, e.inner_eq_zero hji, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s * d i) (2 * d i) t := by
      have heq : (fun s : ℝ ↦ 2 * s * d i) = fun s : ℝ ↦ (2 * d i) * s :=
        funext fun s ↦ by ring
      rw [heq]; simpa only [mul_one] using (hasDerivAt_id' t).const_mul (2 * d i)
    exact hlin.exp.mul_const (⟪u, e i⟫ * ⟪v, e i⟫)
  refine hsum.congr_deriv (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [hval i, hinner u i, hinner v i, show 2 * t * d i = t * d i + t * d i by ring, Real.exp_add]
  ring

/-- **Milnor-basis algebraic soliton criterion.** When `Q(innerₗ L)` is diagonal in a Milnor basis
`e` with diagonal entries `q i = Q(innerₗ L)(e i, e i)`, the algebraic soliton derivation equation
with constant `c` holds if and only if $a_i (q_{i+1} + q_{i+2} - q_i - c) = 0$ for every
$i \in \mathrm{Fin}\,3$. -/
theorem isAlgebraicSolitonDeriv_milnor_iff (h : IsMilnorBasis e (a 0) (a 1) (a 2))
    {Q : ∀ g : LinearMap.BilinForm ℝ L, IsInnerProductForm g → LinearMap.BilinForm ℝ L}
    (hdiag : ∀ {i j : Fin 3}, i ≠ j →
      Q (innerₗ L) (isInnerProductForm_innerₗ L) (e i) (e j) = 0) (c : ℝ) :
    IsAlgebraicSolitonDeriv Q (innerₗ L) (isInnerProductForm_innerₗ L) c ↔
      ∀ i : Fin 3,
        a i * (Q (innerₗ L) (isInnerProductForm_innerₗ L) (e (i + 1)) (e (i + 1)) +
          Q (innerₗ L) (isInnerProductForm_innerₗ L) (e (i + 2)) (e (i + 2)) -
          Q (innerₗ L) (isInnerProductForm_innerₗ L) (e i) (e i) - c) = 0 := by
  let q : Fin 3 → ℝ := fun i ↦ Q (innerₗ L) (isInnerProductForm_innerₗ L) (e i) (e i)
  refine ⟨fun ⟨D, hD⟩ i ↦ ?_, fun hrel ↦ ?_⟩
  · have hDj (j : Fin 3) : 2 * ⟪D (e j), e j⟫ = q j - c := by
      have hj := hD (e j) (e j)
      simp only [innerₗ_apply_apply, e.inner_eq_one, mul_one] at hj
      rw [real_inner_comm (D (e j)) (e j)] at hj; dsimp only [q]; linarith
    linear_combination 2 * h.lieDerivation_diag_relation D i -
      a i * (hDj (i + 1) + hDj (i + 2) - hDj i)
  · let d : Fin 3 → ℝ := fun i ↦ (q i - c) / 2
    have hd : ∀ i : Fin 3, a i * (d (i + 1) + d (i + 2) - d i) = 0 := fun i ↦ by
      simp only [d]; linear_combination (1 / 2) * hrel i
    refine ⟨h.diagLieDerivation d hd, fun u v ↦ ?_⟩
    rw [bilin_eq_diag_sum_fin3 e (Q (innerₗ L) (isInnerProductForm_innerₗ L)) hdiag u v,
      innerₗ_apply_apply, innerₗ_apply_apply, innerₗ_apply_apply,
      show ⟪u, v⟫ = ∑ i : Fin 3, 1 * ⟪u, e i⟫ * ⟪v, e i⟫ by
        simpa only [diagBilin_apply, innerₗ_apply_apply] using
          congrArg (fun B : LinearMap.BilinForm ℝ L ↦ B u v) (diagBilin_ones e).symm,
      h.diagLieDerivation_apply, h.diagLieDerivation_apply, sum_inner, inner_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (e i) u,
      real_inner_comm (e i) v, real_inner_comm u (e i), real_inner_comm v (e i)]
    simp only [d, q]; ring

/-- **Lafuente--Lauret Equivalence for Steady Algebraic Solitons.** On a three-dimensional
unimodular metric Lie algebra with Milnor basis `e` and an automorphism-equivariant flow operator
`Q` diagonalized by `e` at `innerₗ L`, the following four conditions are equivalent:
1. `innerₗ L` is a steady algebraic soliton for `Q`;
2. `innerₗ L` satisfies the steady ($c = 0$) algebraic soliton derivation equation;
3. $a_i (q_{i+1} + q_{i+2} - q_i) = 0$ for all $i \in \mathrm{Fin}\,3$, where
   $q_i = Q(\langle \cdot, \cdot \rangle)(e_i, e_i)$;
4. the explicit exponential diagonal pullback family
   $t \mapsto \exp(t\,\mathrm{diag}(q/2))^* \langle \cdot, \cdot \rangle$ is a global metric flow
   of `Q` on $\mathbb{R}$. -/
theorem steadyAlgebraicSoliton_milnor_tfae [FiniteDimensional ℝ L]
    (h : IsMilnorBasis e (a 0) (a 1) (a 2))
    {Q : ∀ g : LinearMap.BilinForm ℝ L, IsInnerProductForm g → LinearMap.BilinForm ℝ L}
    (hQ : IsAutomorphismEquivariant Q)
    (hdiag : ∀ {i j : Fin 3}, i ≠ j →
      Q (innerₗ L) (isInnerProductForm_innerₗ L) (e i) (e j) = 0) :
    let q : Fin 3 → ℝ := fun i ↦ Q (innerₗ L) (isInnerProductForm_innerₗ L) (e i) (e i)
    List.TFAE
      [ IsSteadyAlgebraicSoliton Q (innerₗ L) (isInnerProductForm_innerₗ L),
        IsAlgebraicSolitonDeriv Q (innerₗ L) (isInnerProductForm_innerₗ L) 0,
        ∀ i : Fin 3, a i * (q (i + 1) + q (i + 2) - q i) = 0,
        ∃ hd : ∀ i : Fin 3, a i * (q (i + 1) / 2 + q (i + 2) / 2 - q i / 2) = 0,
          IsMetricFlowOn Q (fun t ↦ pullbackBilin (h.expDiagLieEquiv (fun i ↦ q i / 2) hd t)
            (innerₗ L)) Set.univ
            (fun _ _ ↦ (isInnerProductForm_innerₗ L).pullbackBilin _) ] := by
  intro q
  tfae_have 1 → 2 := fun h1 ↦ h1.isAlgebraicSolitonDeriv_zero
  tfae_have 2 → 3 := by
    rw [h.isAlgebraicSolitonDeriv_milnor_iff hdiag 0]
    intro h2 i; simpa only [sub_zero] using h2 i
  tfae_have 3 → 4 := fun h3 ↦ by
    have hd : ∀ i : Fin 3, a i * (q (i + 1) / 2 + q (i + 2) / 2 - q i / 2) = 0 := fun i ↦ by
      linear_combination (1 / 2) * h3 i
    exact ⟨hd, h.isMetricFlowOn_expDiagLieEquiv hQ hdiag (fun i ↦ q i / 2) hd
      (fun i ↦ by ring)⟩
  tfae_have 4 → 1 := fun ⟨hd, hflow⟩ ↦ by
    refine ⟨h.expDiagLieEquiv (fun i ↦ q i / 2) hd, h.expDiagLieEquiv_zero _ _,
      fun u ↦ ?_, hflow⟩
    have hfun : (fun t ↦ toWithMetricForm (innerₗ L) (isInnerProductForm_innerₗ L)
        (h.expDiagLieEquiv (fun i ↦ q i / 2) hd t u)) =
        fun t ↦ ∑ i : Fin 3, (Real.exp (t * (q i / 2)) * ⟪e i, u⟫) •
          toWithMetricForm (innerₗ L) (isInnerProductForm_innerₗ L) (e i) :=
      funext fun t ↦ by
        rw [h.expDiagLieEquiv_apply]
        exact map_sum
          (withMetricFormEquiv (innerₗ L) (isInnerProductForm_innerₗ L)).symm.toLinearMap
          (fun i ↦ (Real.exp (t * (q i / 2)) * ⟪e i, u⟫) • e i) Finset.univ
    rw [hfun]
    exact DifferentiableAt.fun_sum fun i _ ↦
      ((((differentiableAt_id.mul_const (q i / 2)).exp).mul_const ⟪e i, u⟫).smul_const _)
  tfae_finish

end SolitonTFAE

end IsMilnorBasis

/-! ### Non-Vacuity Witnesses on `Milnor3` -/

section NonVacuityWitnesses

/-- Non-vacuity witness: on the 3D Heisenberg Lie algebra `Milnor3 1 0 0`, the normalized Ricci
operator $Q(g) = \mathrm{Ric}_g + \frac{3}{2} g$ admits the standard inner product as a nontrivial
steady algebraic soliton. -/
theorem exists_isSteadyAlgebraicSoliton :
    let Q : ∀ g : LinearMap.BilinForm ℝ (Milnor3 1 0 0), IsInnerProductForm g →
        LinearMap.BilinForm ℝ (Milnor3 1 0 0) :=
      fun g hg ↦ ricciOfForm g hg + (3 / 2 : ℝ) • g
    IsSteadyAlgebraicSoliton Q (innerₗ (Milnor3 1 0 0)) (isInnerProductForm_innerₗ _) := by
  intro Q
  have hQ : IsAutomorphismEquivariant Q :=
    isAutomorphismEquivariant_add isAutomorphismEquivariant_ricciOfForm
      (isAutomorphismEquivariant_smul (3 / 2 : ℝ) isAutomorphismEquivariant_self)
  let e := Milnor3.orthonormalBasis 1 0 0
  have hM : IsMilnorBasis e ((![1, 0, 0] : Fin 3 → ℝ) 0) ((![1, 0, 0] : Fin 3 → ℝ) 1)
      ((![1, 0, 0] : Fin 3 → ℝ) 2) := Milnor3.isMilnorBasis 1 0 0
  have hdiag : ∀ {i j : Fin 3}, i ≠ j →
      Q (innerₗ (Milnor3 1 0 0)) (isInnerProductForm_innerₗ _) (e i) (e j) = 0 := fun hij ↦ by
    simp only [Q, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, ricciOfForm_innerₗ,
      metricRicciBilin_apply, innerₗ_apply_apply, hM.metricRicci_eq_zero_of_ne hij,
      e.inner_eq_zero hij, mul_zero, add_zero]
  refine ((hM.steadyAlgebraicSoliton_milnor_tfae hQ hdiag).out 1 3).mpr fun i ↦ ?_
  fin_cases i
  · simp only [Q, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, ricciOfForm_innerₗ,
      metricRicciBilin_apply, innerₗ_apply_apply, e.inner_eq_one, mul_one,
      Fin.zero_eta, Fin.reduceAdd, Matrix.cons_val_zero]
    rw [hM.metricRicci_zero_zero, hM.metricRicci_one_one, hM.metricRicci_two_two]
    norm_num [milnorMu_zero, milnorMu_one, milnorMu_two]
  · simp
  · simp

/-- Positive witness: on the 3D Heisenberg Lie algebra `Milnor3 1 0 0`, the normalized Ricci
operator $Q(g) = \mathrm{Ric}_g + \frac{3}{2} g$ satisfies the steady algebraic soliton derivation
equation (`c = 0`). -/
theorem exists_isAlgebraicSolitonDeriv :
    let Q : ∀ g : LinearMap.BilinForm ℝ (Milnor3 1 0 0), IsInnerProductForm g →
        LinearMap.BilinForm ℝ (Milnor3 1 0 0) :=
      fun g hg ↦ ricciOfForm g hg + (3 / 2 : ℝ) • g
    IsAlgebraicSolitonDeriv Q (innerₗ (Milnor3 1 0 0)) (isInnerProductForm_innerₗ _) 0 :=
  exists_isSteadyAlgebraicSoliton.isAlgebraicSolitonDeriv_zero

/-- Counterexample witness: on bi-invariant $\mathrm{SU}(2)$ (`Milnor3 2 2 2`), the unnormalized
Ricci operator `ricciOfForm` does not satisfy the steady (`c = 0`) algebraic soliton derivation
equation. -/
theorem exists_not_isAlgebraicSolitonDeriv :
    ¬ IsAlgebraicSolitonDeriv (ricciOfForm (L := Milnor3 2 2 2))
        (innerₗ (Milnor3 2 2 2)) (isInnerProductForm_innerₗ _) 0 := by
  let e := Milnor3.orthonormalBasis 2 2 2
  have hM : IsMilnorBasis e ((![2, 2, 2] : Fin 3 → ℝ) 0) ((![2, 2, 2] : Fin 3 → ℝ) 1)
      ((![2, 2, 2] : Fin 3 → ℝ) 2) := Milnor3.isMilnorBasis 2 2 2
  have hdiag : ∀ {i j : Fin 3}, i ≠ j →
      ricciOfForm (innerₗ (Milnor3 2 2 2)) (isInnerProductForm_innerₗ _) (e i) (e j) = 0 :=
    fun hij ↦ by
      simp only [ricciOfForm_innerₗ, metricRicciBilin_apply, hM.metricRicci_eq_zero_of_ne hij]
  intro hsol
  have h0 := ((hM.isAlgebraicSolitonDeriv_milnor_iff hdiag 0).mp hsol) 0
  simp only [ricciOfForm_innerₗ, metricRicciBilin_apply, Fin.reduceAdd,
    Matrix.cons_val_zero] at h0
  rw [hM.metricRicci_zero_zero, hM.metricRicci_one_one, hM.metricRicci_two_two] at h0
  norm_num [milnorMu_zero, milnorMu_one, milnorMu_two] at h0

/-- Counterexample witness: on bi-invariant $\mathrm{SU}(2)$ (`Milnor3 2 2 2`), the unnormalized
Ricci operator `ricciOfForm` does not admit the standard inner product as a steady algebraic
soliton. -/
theorem exists_not_isSteadyAlgebraicSoliton :
    ¬ IsSteadyAlgebraicSoliton (ricciOfForm (L := Milnor3 2 2 2))
        (innerₗ (Milnor3 2 2 2)) (isInnerProductForm_innerₗ _) :=
  fun hsol ↦ exists_not_isAlgebraicSolitonDeriv hsol.isAlgebraicSolitonDeriv_zero

/-- Counterexample witness: on abelian $\mathbb{R}^3$ (`Milnor3 0 0 0`), the constant operator
returning `innerₗ (Milnor3 0 0 0)` is not automorphism-equivariant (disproved by the scaling
automorphism $v \mapsto 2 v$). -/
theorem exists_not_isAutomorphismEquivariant :
    ¬ IsAutomorphismEquivariant
        (fun (_ : LinearMap.BilinForm ℝ (Milnor3 0 0 0)) _ ↦ innerₗ (Milnor3 0 0 0)) := by
  intro heq
  let e := Milnor3.orthonormalBasis 0 0 0
  let a : Fin 3 → ℝ := fun _ ↦ 0
  have hM : IsMilnorBasis e (a 0) (a 1) (a 2) := Milnor3.isMilnorBasis 0 0 0
  let φ : Milnor3 0 0 0 ≃ₗ⁅ℝ⁆ Milnor3 0 0 0 :=
    hM.diagLieEquiv (a := a) (fun _ ↦ 2) (fun _ ↦ by norm_num) (fun _ ↦ zero_mul _)
  have h := LinearMap.congr_fun (LinearMap.congr_fun
    (heq φ (innerₗ (Milnor3 0 0 0)) (isInnerProductForm_innerₗ _)) (e 0)) (e 0)
  simp only [pullbackBilin_apply, φ, hM.diagLieEquiv_apply_basis, innerₗ_apply_apply,
    real_inner_smul_left, real_inner_smul_right, e.inner_eq_one] at h
  norm_num at h

/-- Counterexample witness: on abelian $\mathbb{R}^3$ (`Milnor3 0 0 0`), the constant metric curve
$g(t) = \langle \cdot, \cdot \rangle$ does not solve `IsMetricFlowOn` for the constant operator
$Q(g) = \langle \cdot, \cdot \rangle$. -/
theorem exists_not_isMetricFlowOn :
    ¬ IsMetricFlowOn
        (fun (_ : LinearMap.BilinForm ℝ (Milnor3 0 0 0)) _ ↦ innerₗ (Milnor3 0 0 0))
        (fun _ ↦ innerₗ (Milnor3 0 0 0)) Set.univ
        (fun _ _ ↦ isInnerProductForm_innerₗ _) := by
  intro hflow
  let e := Milnor3.orthonormalBasis 0 0 0
  have h0 := hflow 0 (Set.mem_univ 0) (e 0) (e 0)
  have hzero : HasDerivAt (fun _ : ℝ ↦ innerₗ (Milnor3 0 0 0) (e 0) (e 0)) 0 0 :=
    hasDerivAt_const 0 _
  have heq := hzero.unique h0
  simp only [innerₗ_apply_apply, e.inner_eq_one] at heq
  norm_num at heq

end NonVacuityWitnesses

end LieAlgebra
