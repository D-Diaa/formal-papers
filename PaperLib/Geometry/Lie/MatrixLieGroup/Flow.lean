module

public import PaperLib.Geometry.Lie.MatrixLieGroup.Basic
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow

import TauCeti.Geometry.Lie.Exponential.OneParameter
import TauCeti.Geometry.Manifold.Flow.Eulerian
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Smooth Global Flows and Complete Vector Fields on Matrix Lie Groups

This module equips every matrix Lie group $G \le \mathrm{GL}_\iota(\mathbb{K})$ (`[IsMatrixLieGroup
G]`) with Cartan's embedded $C^\infty$ real Lie-group structure modelled on its Lie subalgebra,
proves the equivalence between intrinsic manifold smoothness into $G$ and ambient $C^\infty$ matrix
smoothness into `Matrix ι ι 𝕂`, and develops smooth global flows
`PaperLib.Matrix.MatrixGlobalFlow G`, associated complete matrix and intrinsic vector fields,
the global integral-curve ODE, uniqueness of global flows with a prescribed vector field, left- and
right-invariant global flows, and a concrete non-invariant global flow on upper-unitriangular
$2 \times 2$ real matrices whose flow line from the identity is not a group homomorphism.

## Main declarations

* `PaperLib.Matrix.matrixLieModel`, `PaperLib.Matrix.matrixEmbeddedLieData`,
  `PaperLib.Matrix.matrixGroupChartedSpace`, `PaperLib.Matrix.matrixGroupLieGroup`,
  `PaperLib.Matrix.isSmoothEmbedding_subtypeVal_matrixLieGroup`,
  `PaperLib.Matrix.contMDiff_coe_matrixLieGroup`,
  `PaperLib.Matrix.contMDiff_iff_contMDiff_coe_matrix`,
  `PaperLib.Matrix.contMDiff_curve_iff_contDiff_coe_matrix`,
  `PaperLib.Matrix.contMDiff_prod_iff_contMDiff_coe_matrix`:
  Cartan's embedded smooth Lie-group structure on `G` and ambient matrix smoothness equivalences.
* `PaperLib.Matrix.MatrixGlobalFlow`, `PaperLib.Matrix.MatrixGlobalFlow.flowLine`,
  `PaperLib.Matrix.MatrixGlobalFlow.contDiff_coe_flowLine`,
  `PaperLib.Matrix.MatrixGlobalFlow.differentiable_coe_flowLine`,
  `PaperLib.Matrix.MatrixGlobalFlow.ofSmoothAmbient`,
  `PaperLib.Matrix.MatrixGlobalFlow.mkOfSmoothAmbient`,
  `PaperLib.Matrix.MatrixGlobalFlow.ofCompleteVectorField`,
  `PaperLib.Matrix.MatrixGlobalFlow.toDiffeomorph`:
  smooth global flows $\Phi \colon \mathbb{R} \times G \to G$, flow lines, ambient constructors, and
  bridge to `TauCeti.globalFlow`.
* `PaperLib.Matrix.MatrixGlobalFlow.matrixVectorField`,
  `PaperLib.Matrix.MatrixGlobalFlow.hasDerivAt_coe_flowLine_zero`,
  `PaperLib.Matrix.MatrixGlobalFlow.matrixVectorField_mem_matrixTangentSpace`,
  `PaperLib.Matrix.MatrixGlobalFlow.tangentSection`,
  `PaperLib.Matrix.MatrixGlobalFlow.hasDerivAt_coe_flowLine`,
  `PaperLib.Matrix.MatrixGlobalFlow.intrinsicVectorField`,
  `PaperLib.Matrix.MatrixGlobalFlow.isMIntegralCurve_flowLine`,
  `PaperLib.Matrix.MatrixGlobalFlow.isCompleteVectorField_intrinsicVectorField`,
  `PaperLib.Matrix.MatrixGlobalFlow.globalFlow_intrinsicVectorField`,
  `PaperLib.Matrix.MatrixGlobalFlow.eq_of_matrixVectorField_eq`,
  `PaperLib.Matrix.MatrixGlobalFlow.eq_one_of_flowLine_mul_eq`:
  complete vector field $\mathcal{X}^\Phi(A) = \tilde{\Phi}_A'(0) \in T_A G$, global integral-curve
  ODE $\tilde{\Phi}_A'(t) = \mathcal{X}^\Phi(\Phi_A(t))$, uniqueness of global flows from their
  vector field, and identity criterion for multiplicative flow lines.
* `PaperLib.Matrix.leftInvariantGlobalFlow`, `PaperLib.Matrix.rightInvariantGlobalFlow`,
  `PaperLib.Matrix.upperUnitriangularTwoSubgroup`, `PaperLib.Matrix.affineShearGlobalFlow`,
  `PaperLib.Matrix.affineShearGlobalFlow_flowLine_one_not_mul`:
  canonical left- and right-invariant global flows and a concrete non-invariant global flow on
  upper-unitriangular $2 \times 2$ real matrices.
-/

public section

noncomputable section

open Bundle Filter Function Manifold Set Topology
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Cartan Smooth Lie-Group Structure and Ambient Smoothness Equivalence -/

section CartanManifold

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] _root_.Matrix.linftyOpTopologicalSpace

variable {ι 𝕂 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕂]

/-- The real Banach subspace model `(TauCeti.Lie.lieSubalgebraOfSubgroup G).toSubmodule` underlying
Cartan's smooth manifold structure on a matrix Lie group `G ≤ GL ι 𝕂`. -/
abbrev matrixLieModel (G : Subgroup (GL ι 𝕂)) : Type _ :=
  (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, _root_.Matrix ι ι 𝕂)) G).toSubmodule

/-- The canonical Cartan embedded-Lie-subgroup data on a matrix Lie group `G ≤ GL ι 𝕂`, modelled on
its Lie subalgebra `PaperLib.Matrix.matrixLieModel G`. -/
@[expose] def matrixEmbeddedLieData (G : Subgroup (GL ι 𝕂)) [IsMatrixLieGroup G] :
    TauCeti.Lie.EmbeddedLieSubgroupData 𝓘(ℝ, _root_.Matrix ι ι 𝕂) G (matrixLieModel G) :=
  TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed (I := 𝓘(ℝ, _root_.Matrix ι ι 𝕂))
    (IsMatrixLieGroup.isClosed (G := G))

/-- The canonical Cartan `ChartedSpace` structure on a matrix Lie group `G ≤ GL ι 𝕂`. -/
@[expose, instance_reducible]
def matrixGroupChartedSpace (G : Subgroup (GL ι 𝕂)) [IsMatrixLieGroup G] :
    ChartedSpace (matrixLieModel G) G :=
  (matrixEmbeddedLieData G).chartedSpace

attribute [local instance] matrixGroupChartedSpace

/-- The canonical `C^∞` real Lie-group structure on a matrix Lie group `G ≤ GL ι 𝕂`. -/
theorem matrixGroupLieGroup (G : Subgroup (GL ι 𝕂)) [IsMatrixLieGroup G] :
    LieGroup 𝓘(ℝ, matrixLieModel G) ∞ G :=
  (matrixEmbeddedLieData G).lieGroup

attribute [local instance] matrixGroupLieGroup

local instance instIsManifoldMatrixGroup {G : Subgroup (GL ι 𝕂)} [IsMatrixLieGroup G] (n : ℕ∞) :
    IsManifold 𝓘(ℝ, matrixLieModel G) n G :=
  IsManifold.of_le (m := (n : ℕ∞ω)) (n := ∞) (WithTop.coe_le_coe.mpr le_top)

/-- The subgroup inclusion `G → GL ι 𝕂` of a matrix Lie group is a `C^∞` smooth embedding. -/
theorem isSmoothEmbedding_subtypeVal_matrixLieGroup (G : Subgroup (GL ι 𝕂))
    [IsMatrixLieGroup G] :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, matrixLieModel G) 𝓘(ℝ, _root_.Matrix ι ι 𝕂) ∞
      (Subtype.val : G → GL ι 𝕂) :=
  (matrixEmbeddedLieData G).isSmoothEmbedding_subtypeVal

/-- The ambient matrix coercion `G → Matrix ι ι 𝕂` is `C^∞` with respect to Cartan's manifold
structure on `G`. -/
theorem contMDiff_coe_matrixLieGroup (G : Subgroup (GL ι 𝕂)) [IsMatrixLieGroup G] {n : ℕ∞} :
    ContMDiff 𝓘(ℝ, matrixLieModel G) 𝓘(ℝ, _root_.Matrix ι ι 𝕂) n
      (fun x : G ↦ (x.1 : _root_.Matrix ι ι 𝕂)) :=
  ((Units.contMDiff_val (𝕜 := ℝ) (R := _root_.Matrix ι ι 𝕂) (n := ∞)).comp
    (matrixEmbeddedLieData G).contMDiff_subtypeVal).of_le (WithTop.coe_le_coe.mpr le_top)

/-- **Ambient smoothness characterization for maps into a matrix Lie group.** A map `f : M → G` from
any manifold `M` into `G` is `C^∞` iff `x ↦ ((f x).1 : Matrix ι ι 𝕂)` is `C^∞`. -/
theorem contMDiff_iff_contMDiff_coe_matrix {G : Subgroup (GL ι 𝕂)} [IsMatrixLieGroup G]
    {E₀ H₀ M : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
    {J : ModelWithCorners ℝ E₀ H₀} [TopologicalSpace M] [ChartedSpace H₀ M] (f : M → G) :
    ContMDiff J 𝓘(ℝ, matrixLieModel G) ∞ f ↔
      ContMDiff J 𝓘(ℝ, _root_.Matrix ι ι 𝕂) ∞ (fun x : M ↦ ((f x).1 : _root_.Matrix ι ι 𝕂)) := by
  rw [(isSmoothEmbedding_subtypeVal_matrixLieGroup G).contMDiff_iff_comp]
  exact ⟨fun h ↦ (Units.contMDiff_val (𝕜 := ℝ) (R := _root_.Matrix ι ι 𝕂)).comp h,
    fun h ↦ ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val h⟩

/-- **Ambient smoothness characterization for curves in a matrix Lie group.** A curve `γ : ℝ → G` is
`C^∞` into `G` iff `t ↦ ((γ t).1 : Matrix ι ι 𝕂)` is `ContDiff ℝ ∞`. -/
theorem contMDiff_curve_iff_contDiff_coe_matrix {G : Subgroup (GL ι 𝕂)} [IsMatrixLieGroup G]
    (γ : ℝ → G) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, matrixLieModel G) ∞ γ ↔
      ContDiff ℝ ∞ (fun t : ℝ ↦ ((γ t).1 : _root_.Matrix ι ι 𝕂)) :=
  (contMDiff_iff_contMDiff_coe_matrix γ).trans contMDiff_iff_contDiff

/-- **Ambient smoothness characterization on `ℝ × G`.** A map `Φ : ℝ × G → G` is `C^∞` into `G` iff
`p ↦ ((Φ p).1 : Matrix ι ι 𝕂)` is `C^∞` into `Matrix ι ι 𝕂`. -/
theorem contMDiff_prod_iff_contMDiff_coe_matrix {G : Subgroup (GL ι 𝕂)} [IsMatrixLieGroup G]
    (Φ : ℝ × G → G) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, matrixLieModel G)) 𝓘(ℝ, matrixLieModel G) ∞ Φ ↔
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, matrixLieModel G)) 𝓘(ℝ, _root_.Matrix ι ι 𝕂) ∞
        (fun p : ℝ × G ↦ ((Φ p).1 : _root_.Matrix ι ι 𝕂)) :=
  contMDiff_iff_contMDiff_coe_matrix Φ

end CartanManifold

/-! ### 2. Smooth Global Flows on a Matrix Lie Group -/

section GlobalFlowDefs

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] _root_.Matrix.linftyOpTopologicalSpace
attribute [local instance] matrixGroupChartedSpace matrixGroupLieGroup instIsManifoldMatrixGroup

/-- Local `NormedAddCommGroup` shortcut on `matrixLieModel G` for tangent-bundle synthesis. -/
local instance instNormedAddCommGroupMatrixLieModelDefs
    {ι 𝕂 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕂] (G : Subgroup (GL ι 𝕂)) :
    NormedAddCommGroup (matrixLieModel G) :=
  inferInstance

/-- Local `NormedSpace ℝ` shortcut on `matrixLieModel G` for tangent-bundle synthesis. -/
local instance instNormedSpaceMatrixLieModelDefs
    {ι 𝕂 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕂] (G : Subgroup (GL ι 𝕂)) :
    NormedSpace ℝ (matrixLieModel G) :=
  inferInstance

variable {ι 𝕂 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕂]

/-- A **smooth global flow** on a matrix Lie group `G ≤ GL ι 𝕂`: a continuous additive-group action
`Flow ℝ G` whose uncurried map `ℝ × G → G` is `C^∞` with respect to Cartan's smooth manifold
structure `(matrixEmbeddedLieData G).chartedSpace`. -/
structure MatrixGlobalFlow (G : Subgroup (GL ι 𝕂)) [IsMatrixLieGroup G]
    extends Flow ℝ G where
  /-- Joint `C^∞` smoothness of `(t, A) ↦ toFun t A` on `ℝ × G`. -/
  contMDiff_uncurry :
    let _ := (matrixEmbeddedLieData G).chartedSpace
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, matrixLieModel G)) 𝓘(ℝ, matrixLieModel G) ∞
      (fun p : ℝ × G ↦ toFun p.1 p.2)

namespace MatrixGlobalFlow

variable {G : Subgroup (GL ι 𝕂)} [IsMatrixLieGroup G]

instance instFunLike : FunLike (MatrixGlobalFlow G) ℝ (G → G) where
  coe Φ := Φ.toFun
  coe_injective Φ₁ Φ₂ h := by
    cases Φ₁ with | mk f₁ _ => cases Φ₂ with | mk f₂ _ =>
      have hf : f₁ = f₂ := Flow.ext fun t A ↦ congrFun (congrFun h t) A
      subst hf; rfl

/-- Coercion from `PaperLib.Matrix.MatrixGlobalFlow G` to Mathlib's `Flow ℝ G`. -/
instance instCoeToFlow : CoeOut (MatrixGlobalFlow G) (Flow ℝ G) :=
  ⟨MatrixGlobalFlow.toFlow⟩

@[simp, grind =]
theorem coe_toFlow (Φ : MatrixGlobalFlow G) : (Φ.toFlow : ℝ → G → G) = Φ := rfl

/-- Two smooth global flows on `G` coincide iff they agree at every `t : ℝ` and `A : G`. -/
@[ext]
theorem ext {Φ₁ Φ₂ : MatrixGlobalFlow G} (h : ∀ t A, Φ₁ t A = Φ₂ t A) : Φ₁ = Φ₂ :=
  DFunLike.ext Φ₁ Φ₂ fun t ↦ funext (h t)

@[simp, grind =]
theorem map_zero_apply (Φ : MatrixGlobalFlow G) (A : G) : Φ 0 A = A :=
  Φ.toFlow.map_zero_apply A

/-- Group-action law `Φ (s + t) A = Φ s (Φ t A)` for a smooth global flow. -/
theorem map_add_apply (Φ : MatrixGlobalFlow G) (s t : ℝ) (A : G) :
    Φ (s + t) A = Φ s (Φ t A) := Φ.toFlow.map_add s t A

/-- The **flow line** (orbit curve) `t ↦ Φ t A` starting at `A : G`. -/
@[expose] def flowLine (Φ : MatrixGlobalFlow G) (A : G) (t : ℝ) : G := Φ t A

/-- Unfolding definition of `PaperLib.Matrix.MatrixGlobalFlow.flowLine`. -/
theorem flowLine_def (Φ : MatrixGlobalFlow G) (A : G) (t : ℝ) : Φ.flowLine A t = Φ t A := rfl

@[simp, grind =]
theorem flowLine_zero (Φ : MatrixGlobalFlow G) (A : G) : Φ.flowLine A 0 = A :=
  Φ.map_zero_apply A

/-- Action composition law `Φ.flowLine A (s + t) = Φ s (Φ.flowLine A t)` along a flow line. -/
theorem flowLine_add (Φ : MatrixGlobalFlow G) (A : G) (s t : ℝ) :
    Φ.flowLine A (s + t) = Φ s (Φ.flowLine A t) := Φ.map_add_apply s t A

/-- Iterated flow-line identity `Φ.flowLine (Φ.flowLine A t) s = Φ.flowLine A (s + t)`. -/
theorem flowLine_flowLine (Φ : MatrixGlobalFlow G) (A : G) (s t : ℝ) :
    Φ.flowLine (Φ.flowLine A t) s = Φ.flowLine A (s + t) := (Φ.flowLine_add A s t).symm

/-- Every flow line `Φ.flowLine A : ℝ → G` is `C^∞` into `G`. -/
theorem contMDiff_flowLine (Φ : MatrixGlobalFlow G) (A : G) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, matrixLieModel G) ∞ (Φ.flowLine A) :=
  Φ.contMDiff_uncurry.comp (contMDiff_id.prodMk contMDiff_const)

private lemma contDiff_coe_flowLine_aux (Φ : MatrixGlobalFlow G) (A : G) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ ((Φ.flowLine A t).1 : _root_.Matrix ι ι 𝕂)) :=
  (contMDiff_curve_iff_contDiff_coe_matrix (Φ.flowLine A)).mp (Φ.contMDiff_flowLine A)

/-- For each fixed `t : ℝ`, the time-`t` map `A ↦ Φ t A` is `C^∞` on `G`. -/
theorem contMDiff_apply (Φ : MatrixGlobalFlow G) (t : ℝ) :
    ContMDiff 𝓘(ℝ, matrixLieModel G) 𝓘(ℝ, matrixLieModel G) ∞ (Φ t) :=
  Φ.contMDiff_uncurry.comp (contMDiff_const.prodMk contMDiff_id)

/-- Each fixed-time map `Φ t` of a smooth global flow is a `C^∞` diffeomorphism of `G` with inverse
`Φ (-t)`. -/
@[expose] def toDiffeomorph (Φ : MatrixGlobalFlow G) (t : ℝ) :
    G ≃ₘ^∞⟮𝓘(ℝ, matrixLieModel G), 𝓘(ℝ, matrixLieModel G)⟯ G where
  toEquiv := (Φ.toFlow.toHomeomorph t).toEquiv
  contMDiff_toFun := Φ.contMDiff_apply t
  contMDiff_invFun := Φ.contMDiff_apply (-t)

@[simp, grind =]
theorem toDiffeomorph_apply (Φ : MatrixGlobalFlow G) (t : ℝ) (A : G) :
    Φ.toDiffeomorph t A = Φ t A := rfl

@[simp, grind =]
theorem toDiffeomorph_symm_apply (Φ : MatrixGlobalFlow G) (t : ℝ) (A : G) :
    (Φ.toDiffeomorph t).symm A = Φ (-t) A := rfl

/-- Construct a `PaperLib.Matrix.MatrixGlobalFlow G` from a `Flow ℝ G` whose ambient matrix values
agree with a `ContDiff ℝ ∞` map `F : ℝ × Matrix ι ι 𝕂 → Matrix ι ι 𝕂`. -/
@[expose] def ofSmoothAmbient (φ : Flow ℝ G)
    (F : ℝ × _root_.Matrix ι ι 𝕂 → _root_.Matrix ι ι 𝕂) (hF : ContDiff ℝ ∞ F)
    (hval : ∀ (t : ℝ) (A : G),
      ((φ t A).1 : _root_.Matrix ι ι 𝕂) = F (t, (A.1 : _root_.Matrix ι ι 𝕂))) :
    MatrixGlobalFlow G where
  toFlow := φ
  contMDiff_uncurry := by
    dsimp only
    rw [contMDiff_prod_iff_contMDiff_coe_matrix]
    have hcomp : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, matrixLieModel G))
        𝓘(ℝ, _root_.Matrix ι ι 𝕂) ∞
        (fun p : ℝ × G ↦ F (p.1, (p.2.1 : _root_.Matrix ι ι 𝕂))) :=
      hF.contMDiff.comp (contMDiff_fst.prodMk_space
        ((contMDiff_coe_matrixLieGroup G (n := ⊤)).comp contMDiff_snd))
    exact hcomp.congr fun p ↦ hval p.1 p.2

@[simp, grind =]
theorem ofSmoothAmbient_apply (φ : Flow ℝ G)
    (F : ℝ × _root_.Matrix ι ι 𝕂 → _root_.Matrix ι ι 𝕂) (hF : ContDiff ℝ ∞ F)
    (hval : ∀ (t : ℝ) (A : G),
      ((φ t A).1 : _root_.Matrix ι ι 𝕂) = F (t, (A.1 : _root_.Matrix ι ι 𝕂)))
    (t : ℝ) (A : G) : ofSmoothAmbient φ F hF hval t A = φ t A := rfl

/-- Construct a `PaperLib.Matrix.MatrixGlobalFlow G` directly from an action `f : ℝ → G → G` and
a smooth ambient matrix representation `F : ℝ × Matrix ι ι 𝕂 → Matrix ι ι 𝕂`. -/
@[expose] def mkOfSmoothAmbient (f : ℝ → G → G)
    (hadd : ∀ s t A, f (s + t) A = f s (f t A)) (hzero : ∀ A, f 0 A = A)
    (F : ℝ × _root_.Matrix ι ι 𝕂 → _root_.Matrix ι ι 𝕂) (hF : ContDiff ℝ ∞ F)
    (hval : ∀ (t : ℝ) (A : G),
      ((f t A).1 : _root_.Matrix ι ι 𝕂) = F (t, (A.1 : _root_.Matrix ι ι 𝕂))) :
    MatrixGlobalFlow G :=
  have hcont : Continuous (uncurry f) := by
    have hemb : Topology.IsEmbedding (fun x : G ↦ (x.1 : _root_.Matrix ι ι 𝕂)) :=
      (Units.isOpenEmbedding_val (R := _root_.Matrix ι ι 𝕂)).isEmbedding.comp
        Topology.IsEmbedding.subtypeVal
    rw [hemb.continuous_iff]
    have hc : Continuous (fun p : ℝ × G ↦ F (p.1, (p.2.1 : _root_.Matrix ι ι 𝕂))) :=
      hF.continuous.comp (continuous_fst.prodMk
        (Units.continuous_val.comp (continuous_subtype_val.comp continuous_snd)))
    exact hc.congr fun p ↦ (hval p.1 p.2).symm
  ofSmoothAmbient ⟨f, hcont, hadd, hzero⟩ F hF hval

@[simp, grind =]
theorem mkOfSmoothAmbient_apply (f : ℝ → G → G)
    (hadd : ∀ s t A, f (s + t) A = f s (f t A)) (hzero : ∀ A, f 0 A = A)
    (F : ℝ × _root_.Matrix ι ι 𝕂 → _root_.Matrix ι ι 𝕂) (hF : ContDiff ℝ ∞ F)
    (hval : ∀ (t : ℝ) (A : G),
      ((f t A).1 : _root_.Matrix ι ι 𝕂) = F (t, (A.1 : _root_.Matrix ι ι 𝕂)))
    (t : ℝ) (A : G) : mkOfSmoothAmbient f hadd hzero F hF hval t A = f t A := rfl

/-- Package `TauCeti.globalFlow` of a `C^∞` complete intrinsic vector field `v` on `G` as a
`PaperLib.Matrix.MatrixGlobalFlow G`. -/
@[expose] def ofCompleteVectorField (v : (x : G) → TangentSpace 𝓘(ℝ, matrixLieModel G) x)
    (hv : ContMDiff 𝓘(ℝ, matrixLieModel G) (𝓘(ℝ, matrixLieModel G)).tangent ∞
      (fun y : G ↦ (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, matrixLieModel G) G)))
    (hcomplete : TauCeti.IsCompleteVectorField v) : MatrixGlobalFlow G where
  toFlow := TauCeti.globalFlow v (hv.of_le (by simp)) hcomplete
  contMDiff_uncurry := TauCeti.contMDiff_globalFlow_uncurry hcomplete (n := (⊤ : ℕ∞)) le_top hv

@[simp, grind =]
theorem ofCompleteVectorField_apply (v : (x : G) → TangentSpace 𝓘(ℝ, matrixLieModel G) x)
    (hv : ContMDiff 𝓘(ℝ, matrixLieModel G) (𝓘(ℝ, matrixLieModel G)).tangent ∞
      (fun y : G ↦ (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, matrixLieModel G) G)))
    (hcomplete : TauCeti.IsCompleteVectorField v) (t : ℝ) (A : G) :
    ofCompleteVectorField v hv hcomplete t A =
      TauCeti.globalFlow v (hv.of_le (by simp)) hcomplete t A := rfl

end MatrixGlobalFlow
end GlobalFlowDefs

/-! ### 3. Complete Vector Field of a Global Flow, Integral-Curve ODE, and Uniqueness -/

namespace MatrixGlobalFlow

section AmbientCalculus

variable {ι 𝕂 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕂]
  {G : Subgroup (GL ι 𝕂)} [IsMatrixLieGroup G]

/-- Every flow line `t ↦ ((Φ.flowLine A t).1 : Matrix ι ι 𝕂)` of a smooth global flow is `C^∞` in
the ambient matrix space. -/
theorem contDiff_coe_flowLine (Φ : MatrixGlobalFlow G) (A : G) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ ((Φ.flowLine A t).1 : _root_.Matrix ι ι 𝕂)) :=
  contDiff_coe_flowLine_aux Φ A

/-- Every flow line `t ↦ ((Φ.flowLine A t).1 : Matrix ι ι 𝕂)` is differentiable on `ℝ`. -/
theorem differentiable_coe_flowLine (Φ : MatrixGlobalFlow G) (A : G) :
    Differentiable ℝ (fun t : ℝ ↦ ((Φ.flowLine A t).1 : _root_.Matrix ι ι 𝕂)) :=
  (Φ.contDiff_coe_flowLine A).differentiable (by simp)

/-- The ambient **matrix vector field** $\mathcal{X}^\Phi(A) = \tilde{\Phi}_A'(0) \in
M_\iota(\mathbb{K})$ associated to a smooth global flow `Φ` on `G`. -/
@[expose] def matrixVectorField (Φ : MatrixGlobalFlow G) (A : G) : _root_.Matrix ι ι 𝕂 :=
  deriv (fun t : ℝ ↦ ((Φ.flowLine A t).1 : _root_.Matrix ι ι 𝕂)) 0

/-- Unfolding definition of `PaperLib.Matrix.MatrixGlobalFlow.matrixVectorField`. -/
theorem matrixVectorField_def (Φ : MatrixGlobalFlow G) (A : G) :
    Φ.matrixVectorField A =
      deriv (fun t : ℝ ↦ ((Φ.flowLine A t).1 : _root_.Matrix ι ι 𝕂)) 0 := rfl

/-- At `t = 0`, `t ↦ ((Φ.flowLine A t).1 : Matrix ι ι 𝕂)` has derivative
`Φ.matrixVectorField A`. -/
theorem hasDerivAt_coe_flowLine_zero (Φ : MatrixGlobalFlow G) (A : G) :
    HasDerivAt (fun t : ℝ ↦ ((Φ.flowLine A t).1 : _root_.Matrix ι ι 𝕂))
      (Φ.matrixVectorField A) 0 :=
  (Φ.differentiable_coe_flowLine A 0).hasDerivAt

section PrivateAmbientDerivAux
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] _root_.Matrix.linftyOpTopologicalSpace

private lemma matrixVectorField_mem_matrixTangentSpace_aux (Φ : MatrixGlobalFlow G) (A : G) :
    Φ.matrixVectorField A ∈ matrixTangentSpace G A.1 := by
  rw [mem_matrixTangentSpace_iff, mem_matrixLieSubmodule_iff_exists_hasDerivAt]
  exact ⟨fun t ↦ Units.val A.1⁻¹ * ((Φ.flowLine A t).1 : _root_.Matrix ι ι 𝕂),
    (Φ.differentiable_coe_flowLine A).const_mul (Units.val A.1⁻¹),
    fun t ↦ ⟨A.1⁻¹ * (Φ.flowLine A t).1, G.mul_mem (G.inv_mem A.2) (Φ.flowLine A t).2, rfl⟩,
    by simp, (Φ.hasDerivAt_coe_flowLine_zero A).const_mul (Units.val A.1⁻¹)⟩

private lemma hasDerivAt_coe_flowLine_aux (Φ : MatrixGlobalFlow G) (A : G) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((Φ.flowLine A s).1 : _root_.Matrix ι ι 𝕂))
      (Φ.matrixVectorField (Φ.flowLine A t)) t := by
  let g : ℝ → ℝ := fun s ↦ s - t
  have hg : HasDerivAt g 1 t := (hasDerivAt_id' t).sub_const t
  have hshift : (fun s : ℝ ↦ ((Φ.flowLine A s).1 : _root_.Matrix ι ι 𝕂)) =
      (fun u : ℝ ↦ ((Φ.flowLine (Φ.flowLine A t) u).1 : _root_.Matrix ι ι 𝕂)) ∘ g := by
    funext s; dsimp only [Function.comp_def, g]
    rw [Φ.flowLine_flowLine A (s - t) t, sub_add_cancel]
  have hd0 : HasDerivAt
      (fun u : ℝ ↦ ((Φ.flowLine (Φ.flowLine A t) u).1 : _root_.Matrix ι ι 𝕂))
      (Φ.matrixVectorField (Φ.flowLine A t)) (g t) := by
    dsimp only [g]; rw [sub_self]; exact Φ.hasDerivAt_coe_flowLine_zero (Φ.flowLine A t)
  have hcomp := hd0.scomp t hg
  rwa [one_smul, ← hshift] at hcomp
end PrivateAmbientDerivAux

/-- For every `A : G`, `Φ.matrixVectorField A` belongs to `matrixTangentSpace G A.1`. -/
theorem matrixVectorField_mem_matrixTangentSpace (Φ : MatrixGlobalFlow G) (A : G) :
    Φ.matrixVectorField A ∈ matrixTangentSpace G A.1 :=
  matrixVectorField_mem_matrixTangentSpace_aux Φ A

/-- The bundled section `A ↦ ⟨A, Φ.matrixVectorField A⟩` of
`PaperLib.Matrix.MatrixTangentBundle G`. -/
@[expose] def tangentSection (Φ : MatrixGlobalFlow G) (A : G) : MatrixTangentBundle G :=
  ⟨A, ⟨Φ.matrixVectorField A, Φ.matrixVectorField_mem_matrixTangentSpace A⟩⟩

@[simp, grind =]
theorem tangentSection_fst (Φ : MatrixGlobalFlow G) (A : G) : (Φ.tangentSection A).1 = A := rfl

/-- Coercing the fibre component of `Φ.tangentSection A` recovers `Φ.matrixVectorField A`. -/
@[grind =]
theorem tangentSection_snd_coe (Φ : MatrixGlobalFlow G) (A : G) :
    ((Φ.tangentSection A).2 : _root_.Matrix ι ι 𝕂) = Φ.matrixVectorField A := rfl

/-- **Global integral-curve ODE.** Every flow line `t ↦ Φ.flowLine A t` satisfies
$\tilde{\Phi}_A'(t) = \mathcal{X}^\Phi(\Phi_A(t))$ for all `t : ℝ`. -/
theorem hasDerivAt_coe_flowLine (Φ : MatrixGlobalFlow G) (A : G) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((Φ.flowLine A s).1 : _root_.Matrix ι ι 𝕂))
      (Φ.matrixVectorField (Φ.flowLine A t)) t :=
  hasDerivAt_coe_flowLine_aux Φ A t

/-- If a flow line `t ↦ Φ.flowLine A t` satisfies the multiplicative homomorphism law
`(Φ.flowLine A s).1 * (Φ.flowLine A t).1 = (Φ.flowLine A (s + t)).1` for all `s, t : ℝ`, then
`A = 1`. -/
theorem eq_one_of_flowLine_mul_eq {Φ : MatrixGlobalFlow G} {A : G}
    (hmul : ∀ s t : ℝ, (Φ.flowLine A s).1 * (Φ.flowLine A t).1 = (Φ.flowLine A (s + t)).1) :
    A = 1 := by
  have h0 := hmul 0 0
  rw [add_zero, Φ.flowLine_zero A] at h0
  exact Subtype.ext (mul_eq_left.mp h0)

end AmbientCalculus

section IntrinsicVectorFieldAndUniqueness

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] _root_.Matrix.linftyOpTopologicalSpace
attribute [local instance] matrixGroupChartedSpace matrixGroupLieGroup instIsManifoldMatrixGroup

/-- Local `NormedAddCommGroup` shortcut on `matrixLieModel G` for vector-field synthesis. -/
local instance instNormedAddCommGroupMatrixLieModelVec
    {ι 𝕂 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕂] (G : Subgroup (GL ι 𝕂)) :
    NormedAddCommGroup (matrixLieModel G) :=
  inferInstance

/-- Local `NormedSpace ℝ` shortcut on `matrixLieModel G` for vector-field synthesis. -/
local instance instNormedSpaceMatrixLieModelVec
    {ι 𝕂 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕂] (G : Subgroup (GL ι 𝕂)) :
    NormedSpace ℝ (matrixLieModel G) :=
  inferInstance

variable {ι 𝕂 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕂]
  {G : Subgroup (GL ι 𝕂)} [IsMatrixLieGroup G]

/-- The intrinsic tangent vector field on `G` generating a smooth global flow `Φ`. -/
@[expose] def intrinsicVectorField (Φ : MatrixGlobalFlow G) (A : G) :
    TangentSpace 𝓘(ℝ, matrixLieModel G) A :=
  TauCeti.Manifold.curveVelocity 𝓘(ℝ, matrixLieModel G) (Φ.flowLine A) 0

private lemma eulerianField_eq_intrinsicVectorField (Φ : MatrixGlobalFlow G) (t : ℝ) (B : G) :
    TauCeti.eulerianField 𝓘(ℝ, matrixLieModel G)
      (fun s ↦ (Φ.toFlow.toHomeomorph s).toEquiv) t B = Φ.intrinsicVectorField B := by
  rw [TauCeti.eulerianField_def]
  have hfun : (fun u : ℝ ↦ (Φ.toFlow.toHomeomorph u).toEquiv
      ((Φ.toFlow.toHomeomorph t).toEquiv.symm B)) = (Φ.flowLine B) ∘ fun u : ℝ ↦ u - t := by
    funext u
    change Φ u (Φ (-t) B) = Φ.flowLine B (u - t)
    rw [← Φ.map_add_apply u (-t) B, ← sub_eq_add_neg, Φ.flowLine_def]
  have hdiff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, matrixLieModel G) (Φ.flowLine B)
      ((fun u : ℝ ↦ u - t) t) :=
    ((Φ.contMDiff_flowLine B) (t - t)).mdifferentiableAt (by simp)
  have hcomp : (show matrixLieModel G from
      TauCeti.Manifold.curveVelocity 𝓘(ℝ, matrixLieModel G)
        ((Φ.flowLine B) ∘ fun u : ℝ ↦ u - t) t) =
      (show matrixLieModel G from
        (1 : ℝ) • TauCeti.Manifold.curveVelocity 𝓘(ℝ, matrixLieModel G) (Φ.flowLine B)
          (t - t)) :=
    TauCeti.Manifold.curveVelocity_comp ((hasDerivAt_id' t).sub_const t) hdiff
  change (show matrixLieModel G from _) = (show matrixLieModel G from Φ.intrinsicVectorField B)
  rw [hfun, hcomp, sub_self, one_smul]
  rfl

/-- Every flow line `Φ.flowLine A` is a global integral curve of `Φ.intrinsicVectorField`. -/
theorem isMIntegralCurve_flowLine (Φ : MatrixGlobalFlow G) (A : G) :
    IsMIntegralCurve (Φ.flowLine A) Φ.intrinsicVectorField := by
  intro t
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, matrixLieModel G)
      (fun u ↦ (Φ.toFlow.toHomeomorph u).toEquiv A) t :=
    ((Φ.contMDiff_flowLine A) t).mdifferentiableAt (by simp)
  have heul := TauCeti.hasMFDerivAt_eulerianField (I := 𝓘(ℝ, matrixLieModel G))
    (φ := fun s ↦ (Φ.toFlow.toHomeomorph s).toEquiv) (t := t) hmd
  rwa [eulerianField_eq_intrinsicVectorField Φ t] at heul

/-- `Φ.intrinsicVectorField` is `C^∞` as a section of `TangentBundle 𝓘(ℝ, matrixLieModel G) G`. -/
theorem contMDiff_intrinsicVectorField (Φ : MatrixGlobalFlow G) :
    ContMDiff 𝓘(ℝ, matrixLieModel G) (𝓘(ℝ, matrixLieModel G)).tangent ∞
      (fun A : G ↦ (⟨A, Φ.intrinsicVectorField A⟩ : TangentBundle 𝓘(ℝ, matrixLieModel G) G)) := by
  have hinv : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, matrixLieModel G)) 𝓘(ℝ, matrixLieModel G) ∞
      (fun p : ℝ × G ↦ ((Φ.toFlow.toHomeomorph p.1).toEquiv.symm p.2)) :=
    Φ.contMDiff_uncurry.comp ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have heul := TauCeti.contMDiff_eulerianField (I := 𝓘(ℝ, matrixLieModel G))
    (φ := fun s ↦ (Φ.toFlow.toHomeomorph s).toEquiv) (m := ∞) (n := ∞) (by simp)
    Φ.contMDiff_uncurry hinv
  refine (heul.comp (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_id)).congr fun A ↦ ?_
  dsimp only [Function.comp_def, id_eq]
  rw [eulerianField_eq_intrinsicVectorField Φ 0 A]

/-- The intrinsic vector field of any smooth global flow `Φ` on `G` is complete. -/
theorem isCompleteVectorField_intrinsicVectorField (Φ : MatrixGlobalFlow G) :
    TauCeti.IsCompleteVectorField Φ.intrinsicVectorField :=
  TauCeti.isCompleteVectorField_of_forall_exists_isMIntegralCurve fun A ↦
    ⟨Φ.flowLine A, Φ.flowLine_zero A, Φ.isMIntegralCurve_flowLine A⟩

/-- The `TauCeti.globalFlow` generated by `Φ.intrinsicVectorField` recovers `Φ.toFlow`. -/
theorem globalFlow_intrinsicVectorField (Φ : MatrixGlobalFlow G) :
    TauCeti.globalFlow Φ.intrinsicVectorField (Φ.contMDiff_intrinsicVectorField.of_le (by simp))
      Φ.isCompleteVectorField_intrinsicVectorField = Φ.toFlow := by
  apply Flow.ext; intro t A
  have h := TauCeti.globalFlow_eq_of_isMIntegralCurve
    (Φ.contMDiff_intrinsicVectorField.of_le (by simp))
    Φ.isCompleteVectorField_intrinsicVectorField (Φ.isMIntegralCurve_flowLine A) t
  rwa [Φ.flowLine_zero A] at h

/-- Pushing `Φ.intrinsicVectorField A` forward along `G → Matrix ι ι 𝕂` recovers
`Φ.matrixVectorField A`. -/
theorem mvfderiv_coe_intrinsicVectorField (Φ : MatrixGlobalFlow G) (A : G) :
    mvfderiv 𝓘(ℝ, matrixLieModel G) (fun x : G ↦ (x.1 : _root_.Matrix ι ι 𝕂)) A
        (Φ.intrinsicVectorField A) = Φ.matrixVectorField A := by
  let ιG : G → _root_.Matrix ι ι 𝕂 := fun x ↦ (x.1 : _root_.Matrix ι ι 𝕂)
  have hι : MDifferentiableAt 𝓘(ℝ, matrixLieModel G) 𝓘(ℝ, _root_.Matrix ι ι 𝕂) ιG
      (Φ.flowLine A 0) :=
    ((contMDiff_coe_matrixLieGroup G (n := ⊤)) (Φ.flowLine A 0)).mdifferentiableAt (by simp)
  have hd : HasDerivAt (ιG ∘ Φ.flowLine A)
      ((fun y : G ↦ mvfderiv 𝓘(ℝ, matrixLieModel G) ιG y (Φ.intrinsicVectorField y))
        (Φ.flowLine A 0)) 0 :=
    TauCeti.Manifold.hasDerivAt_comp_curve hι (Φ.isMIntegralCurve_flowLine A 0)
  rw [Φ.flowLine_zero A] at hd
  exact hd.unique (Φ.hasDerivAt_coe_flowLine_zero A)

private lemma injective_mvfderiv_coe_matrixLieGroup (A : G) :
    Function.Injective
      (mvfderiv 𝓘(ℝ, matrixLieModel G) (fun x : G ↦ (x.1 : _root_.Matrix ι ι 𝕂)) A) := by
  rw [TauCeti.injective_mvfderiv_iff]
  have hcomp : mfderiv 𝓘(ℝ, matrixLieModel G) 𝓘(ℝ, _root_.Matrix ι ι 𝕂)
      ((Units.val : GL ι 𝕂 → _root_.Matrix ι ι 𝕂) ∘ (Subtype.val : G → GL ι 𝕂)) A =
      (mfderiv 𝓘(ℝ, _root_.Matrix ι ι 𝕂) 𝓘(ℝ, _root_.Matrix ι ι 𝕂) Units.val A.1).comp
        (mfderiv 𝓘(ℝ, matrixLieModel G) 𝓘(ℝ, _root_.Matrix ι ι 𝕂)
          (Subtype.val : G → GL ι 𝕂) A) :=
    mfderiv_comp A
      ((Units.contMDiff_val (𝕜 := ℝ) (R := _root_.Matrix ι ι 𝕂) (n := ∞) A.1).mdifferentiableAt
        (by simp))
      (((matrixEmbeddedLieData G).contMDiff_subtypeVal A).mdifferentiableAt (by simp))
  change Function.Injective (mfderiv 𝓘(ℝ, matrixLieModel G) 𝓘(ℝ, _root_.Matrix ι ι 𝕂)
    ((Units.val : GL ι 𝕂 → _root_.Matrix ι ι 𝕂) ∘ (Subtype.val : G → GL ι 𝕂)) A)
  rw [hcomp, ContinuousLinearMap.coe_comp]
  refine Function.Injective.comp ?_ ((matrixEmbeddedLieData G).injective_mfderiv_subtypeVal A)
  have hext : (Units.val : GL ι 𝕂 → _root_.Matrix ι ι 𝕂) =
      extChartAt 𝓘(ℝ, _root_.Matrix ι ι 𝕂) A.1 := by
    funext u; simp [extChartAt]
  rw [hext, mfderiv_extChartAt_self]
  exact fun _ _ h ↦ h

/-- **Uniqueness of global flows with a given vector field.** Two smooth global flows on `G` with
the same ambient matrix vector field coincide everywhere. -/
theorem eq_of_matrixVectorField_eq {Φ₁ Φ₂ : MatrixGlobalFlow G}
    (h : Φ₁.matrixVectorField = Φ₂.matrixVectorField) : Φ₁ = Φ₂ := by
  have hint : Φ₁.intrinsicVectorField = Φ₂.intrinsicVectorField := by
    funext A
    apply injective_mvfderiv_coe_matrixLieGroup A
    rw [Φ₁.mvfderiv_coe_intrinsicVectorField A, Φ₂.mvfderiv_coe_intrinsicVectorField A, h]
  have hflow : Φ₁.toFlow = Φ₂.toFlow := by
    rw [← Φ₁.globalFlow_intrinsicVectorField, ← Φ₂.globalFlow_intrinsicVectorField]
    congr 1
  exact ext fun t A ↦ congrFun (congrFun (congrArg Flow.toFun hflow) t) A

end IntrinsicVectorFieldAndUniqueness
end MatrixGlobalFlow

/-! ### 4. Canonical Invariant Flows and Concrete Non-Invariant Global Flow -/

section CanonicalAndConcreteFlows

section InvariantFlows
variable {ι 𝕂 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕂]

section InvariantAux
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] _root_.Matrix.linftyOpTopologicalSpace

private lemma contDiff_mul_exp_smul_right_aux (X : _root_.Matrix ι ι 𝕂) :
    ContDiff ℝ ∞ (fun p : ℝ × _root_.Matrix ι ι 𝕂 ↦ p.2 * NormedSpace.exp (p.1 • X)) :=
  contDiff_snd.mul (((TauCeti.contDiff_exp_smul X).of_le (by simp)).comp contDiff_fst)

private lemma contDiff_exp_smul_mul_left_aux (X : _root_.Matrix ι ι 𝕂) :
    ContDiff ℝ ∞ (fun p : ℝ × _root_.Matrix ι ι 𝕂 ↦ NormedSpace.exp (p.1 • X) * p.2) :=
  (((TauCeti.contDiff_exp_smul X).of_le (by simp)).comp contDiff_fst).mul contDiff_snd

private lemma hasDerivAt_mul_exp_smul_zero_right (M X : _root_.Matrix ι ι 𝕂) :
    HasDerivAt (fun t : ℝ ↦ M * NormedSpace.exp (t • X)) (M * X) 0 := by
  simpa using (hasDerivAt_exp_smul_const X (0 : ℝ)).const_mul M

private lemma hasDerivAt_exp_smul_mul_zero_left (M X : _root_.Matrix ι ι 𝕂) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • X) * M) (X * M) 0 := by
  simpa using (hasDerivAt_exp_smul_const X (0 : ℝ)).mul_const M
end InvariantAux

/-- Joint smoothness of `(t, M) ↦ M * exp (t • X)`. -/
theorem contDiff_mul_exp_smul_right (X : _root_.Matrix ι ι 𝕂) :
    ContDiff ℝ ∞ (fun p : ℝ × _root_.Matrix ι ι 𝕂 ↦ p.2 * NormedSpace.exp (p.1 • X)) :=
  contDiff_mul_exp_smul_right_aux X

/-- Joint smoothness of `(t, M) ↦ exp (t • X) * M`. -/
theorem contDiff_exp_smul_mul_left (X : _root_.Matrix ι ι 𝕂) :
    ContDiff ℝ ∞ (fun p : ℝ × _root_.Matrix ι ι 𝕂 ↦ NormedSpace.exp (p.1 • X) * p.2) :=
  contDiff_exp_smul_mul_left_aux X

/-- The **left-invariant global flow** `(t, A) ↦ A * expGL (t • X)` on `G` generated by
`X : matrixLieSubmodule G`. -/
@[expose] def leftInvariantGlobalFlow (G : Subgroup (GL ι 𝕂)) [IsMatrixLieGroup G]
    (X : matrixLieSubmodule G) : MatrixGlobalFlow G :=
  MatrixGlobalFlow.mkOfSmoothAmbient
    (fun t A ↦ ⟨A.1 * expGL (t • X.1), G.mul_mem A.2 (mem_matrixLieSubmodule_iff.mp X.2 t)⟩)
    (fun s t A ↦ Subtype.ext (by simp [add_comm s t, expGL_add_smul, mul_assoc]))
    (fun A ↦ Subtype.ext (by simp))
    (fun p ↦ p.2 * NormedSpace.exp (p.1 • X.1))
    (contDiff_mul_exp_smul_right X.1) (fun _ _ ↦ rfl)

@[simp, grind =]
theorem leftInvariantGlobalFlow_apply (G : Subgroup (GL ι 𝕂)) [IsMatrixLieGroup G]
    (X : matrixLieSubmodule G) (t : ℝ) (A : G) :
    leftInvariantGlobalFlow G X t A =
      ⟨A.1 * expGL (t • X.1), G.mul_mem A.2 (mem_matrixLieSubmodule_iff.mp X.2 t)⟩ := rfl

/-- Flow-line formula for `PaperLib.Matrix.leftInvariantGlobalFlow`. -/
@[grind =]
theorem flowLine_leftInvariantGlobalFlow (G : Subgroup (GL ι 𝕂)) [IsMatrixLieGroup G]
    (X : matrixLieSubmodule G) (A : G) (t : ℝ) :
    (leftInvariantGlobalFlow G X).flowLine A t =
      ⟨A.1 * expGL (t • X.1), G.mul_mem A.2 (mem_matrixLieSubmodule_iff.mp X.2 t)⟩ := rfl

/-- The matrix vector field of `leftInvariantGlobalFlow G X` is `A ↦ A * X`. -/
@[simp, grind =]
theorem matrixVectorField_leftInvariantGlobalFlow (G : Subgroup (GL ι 𝕂)) [IsMatrixLieGroup G]
    (X : matrixLieSubmodule G) (A : G) :
    (leftInvariantGlobalFlow G X).matrixVectorField A = (A.1 : _root_.Matrix ι ι 𝕂) * X.1 :=
  ((leftInvariantGlobalFlow G X).hasDerivAt_coe_flowLine_zero A).unique
    (hasDerivAt_mul_exp_smul_zero_right (A.1 : _root_.Matrix ι ι 𝕂) X.1)

/-- At `1 : G`, the vector field of `leftInvariantGlobalFlow G X` equals `X`. -/
@[grind =]
theorem matrixVectorField_leftInvariantGlobalFlow_one (G : Subgroup (GL ι 𝕂)) [IsMatrixLieGroup G]
    (X : matrixLieSubmodule G) :
    (leftInvariantGlobalFlow G X).matrixVectorField 1 = X.1 := by simp

/-- The **right-invariant global flow** `(t, A) ↦ expGL (t • X) * A` on `G` generated by
`X : matrixLieSubmodule G`. -/
@[expose] def rightInvariantGlobalFlow (G : Subgroup (GL ι 𝕂)) [IsMatrixLieGroup G]
    (X : matrixLieSubmodule G) : MatrixGlobalFlow G :=
  MatrixGlobalFlow.mkOfSmoothAmbient
    (fun t A ↦ ⟨expGL (t • X.1) * A.1, G.mul_mem (mem_matrixLieSubmodule_iff.mp X.2 t) A.2⟩)
    (fun s t A ↦ Subtype.ext (by simp [expGL_add_smul, mul_assoc]))
    (fun A ↦ Subtype.ext (by simp))
    (fun p ↦ NormedSpace.exp (p.1 • X.1) * p.2)
    (contDiff_exp_smul_mul_left X.1) (fun _ _ ↦ rfl)

@[simp, grind =]
theorem rightInvariantGlobalFlow_apply (G : Subgroup (GL ι 𝕂)) [IsMatrixLieGroup G]
    (X : matrixLieSubmodule G) (t : ℝ) (A : G) :
    rightInvariantGlobalFlow G X t A =
      ⟨expGL (t • X.1) * A.1, G.mul_mem (mem_matrixLieSubmodule_iff.mp X.2 t) A.2⟩ := rfl

/-- Flow-line formula for `PaperLib.Matrix.rightInvariantGlobalFlow`. -/
@[grind =]
theorem flowLine_rightInvariantGlobalFlow (G : Subgroup (GL ι 𝕂)) [IsMatrixLieGroup G]
    (X : matrixLieSubmodule G) (A : G) (t : ℝ) :
    (rightInvariantGlobalFlow G X).flowLine A t =
      ⟨expGL (t • X.1) * A.1, G.mul_mem (mem_matrixLieSubmodule_iff.mp X.2 t) A.2⟩ := rfl

/-- The matrix vector field of `rightInvariantGlobalFlow G X` is `A ↦ X * A`. -/
@[simp, grind =]
theorem matrixVectorField_rightInvariantGlobalFlow (G : Subgroup (GL ι 𝕂)) [IsMatrixLieGroup G]
    (X : matrixLieSubmodule G) (A : G) :
    (rightInvariantGlobalFlow G X).matrixVectorField A = X.1 * (A.1 : _root_.Matrix ι ι 𝕂) :=
  ((rightInvariantGlobalFlow G X).hasDerivAt_coe_flowLine_zero A).unique
    (hasDerivAt_exp_smul_mul_zero_left (A.1 : _root_.Matrix ι ι 𝕂) X.1)

end InvariantFlows

section AffineShearWitness

/-- The closed subgroup of upper-unitriangular `2 × 2` real matrices
$\left\{\begin{pmatrix} 1 & x \\ 0 & 1 \end{pmatrix} : x \in \mathbb{R}\right\} \le
\mathrm{GL}_2(\mathbb{R})$. -/
@[expose] def upperUnitriangularTwoSubgroup : Subgroup (GL (Fin 2) ℝ) where
  carrier := {g : GL (Fin 2) ℝ |
    (g : _root_.Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 ∧
      (g : _root_.Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 ∧
      (g : _root_.Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    rcases ha with ⟨ha00, ha10, ha11⟩; rcases hb with ⟨hb00, hb10, hb11⟩
    change ((a : _root_.Matrix (Fin 2) (Fin 2) ℝ) *
        (b : _root_.Matrix (Fin 2) (Fin 2) ℝ)) 0 0 = 1 ∧
      ((a : _root_.Matrix (Fin 2) (Fin 2) ℝ) * (b : _root_.Matrix (Fin 2) (Fin 2) ℝ)) 1 0 = 0 ∧
      ((a : _root_.Matrix (Fin 2) (Fin 2) ℝ) * (b : _root_.Matrix (Fin 2) (Fin 2) ℝ)) 1 1 = 1
    simp [_root_.Matrix.mul_apply, Fin.sum_univ_two, ha00, ha10, ha11, hb00, hb10, hb11]
  inv_mem' {a} ha := by
    rcases ha with ⟨ha00, ha10, ha11⟩
    have hmul : (a : _root_.Matrix (Fin 2) (Fin 2) ℝ) * Units.val a⁻¹ = 1 := a.mul_inv
    have h10 := congrArg (fun M : _root_.Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hmul
    have h11 := congrArg (fun M : _root_.Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hmul
    have h00 := congrArg (fun M : _root_.Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hmul
    simp only [_root_.Matrix.mul_apply, Fin.sum_univ_two, ha00, ha10, ha11,
      _root_.Matrix.one_apply, Fin.isValue, one_ne_zero, ↓reduceIte, zero_mul, one_mul,
      zero_add] at h10 h11 h00
    rw [h10, mul_zero, add_zero] at h00
    exact ⟨h00, h10, h11⟩

/-- Unfolding characterization of `PaperLib.Matrix.upperUnitriangularTwoSubgroup`. -/
theorem upperUnitriangularTwoSubgroup_def :
    (upperUnitriangularTwoSubgroup : Set (GL (Fin 2) ℝ)) =
      {g : GL (Fin 2) ℝ |
        (g : _root_.Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 ∧
          (g : _root_.Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 ∧
          (g : _root_.Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1} := rfl

@[grind =]
theorem mem_upperUnitriangularTwoSubgroup_iff {g : GL (Fin 2) ℝ} :
    g ∈ upperUnitriangularTwoSubgroup ↔
      (g : _root_.Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 ∧
        (g : _root_.Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 ∧
        (g : _root_.Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 := Iff.rfl

/-- `PaperLib.Matrix.upperUnitriangularTwoSubgroup` is a matrix Lie group. -/
instance instIsMatrixLieGroupUpperUnitriangularTwo :
    IsMatrixLieGroup upperUnitriangularTwoSubgroup := by
  refine ⟨?_⟩
  have hset : (upperUnitriangularTwoSubgroup : Set (GL (Fin 2) ℝ)) =
      {g : GL (Fin 2) ℝ | (g : _root_.Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1} ∩
        ({g : GL (Fin 2) ℝ | (g : _root_.Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0} ∩
          {g : GL (Fin 2) ℝ | (g : _root_.Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1}) := by
    ext g; simp [mem_upperUnitriangularTwoSubgroup_iff]
  rw [hset]
  have hc (i j : Fin 2) :
      Continuous fun g : GL (Fin 2) ℝ ↦ (g : _root_.Matrix (Fin 2) (Fin 2) ℝ) i j :=
    Units.continuous_val.matrix_elem i j
  exact (isClosed_eq (hc 0 0) continuous_const).inter
    ((isClosed_eq (hc 1 0) continuous_const).inter (isClosed_eq (hc 1 1) continuous_const))

/-- The `2 × 2` real upper-unitriangular shear matrix with upper-right entry `x`. -/
@[expose] def upperUnitriangularTwoShearMatrix (x : ℝ) : _root_.Matrix (Fin 2) (Fin 2) ℝ :=
  _root_.Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then x else if i = j then 1 else 0

@[simp, grind =]
theorem upperUnitriangularTwoShearMatrix_apply (x : ℝ) (i j : Fin 2) :
    upperUnitriangularTwoShearMatrix x i j =
      if i = 0 ∧ j = 1 then x else if i = j then 1 else 0 := rfl

/-- Multiplication of `2 × 2` upper-unitriangular shear matrices adds their shear parameters. -/
theorem upperUnitriangularTwoShearMatrix_mul (x y : ℝ) :
    upperUnitriangularTwoShearMatrix x * upperUnitriangularTwoShearMatrix y =
      upperUnitriangularTwoShearMatrix (x + y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [_root_.Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- `PaperLib.Matrix.upperUnitriangularTwoShearMatrix x` packaged as an element of
`GL (Fin 2) ℝ`. -/
@[expose] def upperUnitriangularTwoShearGL (x : ℝ) : GL (Fin 2) ℝ :=
  Units.mkOfMulEqOne (upperUnitriangularTwoShearMatrix x)
    (upperUnitriangularTwoShearMatrix (-x)) <| by
      rw [upperUnitriangularTwoShearMatrix_mul, add_neg_cancel]
      ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =]
theorem coe_upperUnitriangularTwoShearGL (x : ℝ) :
    (upperUnitriangularTwoShearGL x : _root_.Matrix (Fin 2) (Fin 2) ℝ) =
      upperUnitriangularTwoShearMatrix x := rfl

/-- Every `upperUnitriangularTwoShearGL x` belongs to `upperUnitriangularTwoSubgroup`. -/
theorem upperUnitriangularTwoShearGL_mem (x : ℝ) :
    upperUnitriangularTwoShearGL x ∈ upperUnitriangularTwoSubgroup := by
  simp [mem_upperUnitriangularTwoSubgroup_iff]

section AffineShearSmoothAux
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] _root_.Matrix.linftyOpTopologicalSpace

private lemma contDiff_affineShearAmbient_aux :
    ContDiff ℝ ∞ (fun p : ℝ × _root_.Matrix (Fin 2) (Fin 2) ℝ ↦
      _root_.Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 1 then Real.exp p.1 * (p.2 0 1 + 1) - 1 else if i = j then 1 else 0) := by
  let e : _root_.Matrix (Fin 2) (Fin 2) ℝ ≃L[ℝ] (Fin 2 → Fin 2 → ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun M i j ↦ M i j, invFun := _root_.Matrix.of, left_inv := fun _ ↦ rfl,
        right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hentry : ContDiff ℝ ∞ (fun p : ℝ × _root_.Matrix (Fin 2) (Fin 2) ℝ ↦ p.2 0 1) :=
    ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp e.toContinuousLinearMap)).contDiff.comp
      contDiff_snd
  have hpi : ContDiff ℝ ∞ (fun p : ℝ × _root_.Matrix (Fin 2) (Fin 2) ℝ ↦ fun i j : Fin 2 ↦
      if i = 0 ∧ j = 1 then Real.exp p.1 * (p.2 0 1 + 1) - 1 else if i = j then 1 else 0) :=
    contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ by
      by_cases hij : i = 0 ∧ j = 1
      · simp only [hij, and_self, ↓reduceIte]
        exact ((Real.contDiff_exp.comp contDiff_fst).mul
          (hentry.add contDiff_const)).sub contDiff_const
      · simp only [hij, ↓reduceIte]; exact contDiff_const
  exact e.symm.contDiff.comp hpi
end AffineShearSmoothAux

/-- Smoothness of the ambient matrix formula defining `PaperLib.Matrix.affineShearGlobalFlow`. -/
theorem contDiff_affineShearAmbient :
    ContDiff ℝ ∞ (fun p : ℝ × _root_.Matrix (Fin 2) (Fin 2) ℝ ↦
      _root_.Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 1 then Real.exp p.1 * (p.2 0 1 + 1) - 1 else if i = j then 1 else 0) :=
  contDiff_affineShearAmbient_aux

/-- Concrete non-invariant smooth global flow on `PaperLib.Matrix.upperUnitriangularTwoSubgroup`
sending $\begin{pmatrix} 1 & x \\ 0 & 1 \end{pmatrix}$ at time $t$ to
$\begin{pmatrix} 1 & e^t(x + 1) - 1 \\ 0 & 1 \end{pmatrix}$. -/
@[expose] def affineShearGlobalFlow : MatrixGlobalFlow upperUnitriangularTwoSubgroup :=
  MatrixGlobalFlow.mkOfSmoothAmbient
    (fun t A ↦ ⟨upperUnitriangularTwoShearGL
      (Real.exp t * ((A.1 : _root_.Matrix (Fin 2) (Fin 2) ℝ) 0 1 + 1) - 1),
      upperUnitriangularTwoShearGL_mem _⟩)
    (fun s t A ↦ Subtype.ext <| Units.ext <| by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Real.exp_add]; ring)
    (fun A ↦ Subtype.ext <| Units.ext <| by
      obtain ⟨h00, h10, h11⟩ := mem_upperUnitriangularTwoSubgroup_iff.mp A.2
      ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h10, h11])
    (fun p ↦ _root_.Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 1 then Real.exp p.1 * (p.2 0 1 + 1) - 1 else if i = j then 1 else 0)
    contDiff_affineShearAmbient (fun _ _ ↦ rfl)

@[simp, grind =]
theorem affineShearGlobalFlow_apply (t : ℝ) (A : upperUnitriangularTwoSubgroup) :
    affineShearGlobalFlow t A =
      ⟨upperUnitriangularTwoShearGL
        (Real.exp t * ((A.1 : _root_.Matrix (Fin 2) (Fin 2) ℝ) 0 1 + 1) - 1),
        upperUnitriangularTwoShearGL_mem _⟩ := rfl

/-- **Non-multiplicativity of a non-invariant global flow line from the identity.** Even starting
at `1 : upperUnitriangularTwoSubgroup`, the flow line of `PaperLib.Matrix.affineShearGlobalFlow`
does not satisfy `γ(1) * γ(1) = γ(1 + 1)`. -/
theorem affineShearGlobalFlow_flowLine_one_not_mul :
    (affineShearGlobalFlow.flowLine 1 1).1 * (affineShearGlobalFlow.flowLine 1 1).1 ≠
      (affineShearGlobalFlow.flowLine 1 (1 + 1)).1 := by
  intro hmul
  have h01 := congrArg (fun g : GL (Fin 2) ℝ ↦ (g : _root_.Matrix (Fin 2) (Fin 2) ℝ) 0 1) hmul
  simp only [MatrixGlobalFlow.flowLine_def, affineShearGlobalFlow_apply, Subgroup.coe_one,
    Units.val_one, _root_.Matrix.one_apply, Fin.isValue, zero_ne_one, ↓reduceIte, zero_add,
    mul_one, Units.val_mul, coe_upperUnitriangularTwoShearGL, upperUnitriangularTwoShearMatrix_mul,
    upperUnitriangularTwoShearMatrix_apply, and_self, Real.exp_add] at h01
  have hsq : (Real.exp 1 - 1) ^ 2 = 0 := by linear_combination -h01
  have hexp1 : Real.exp 1 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  linarith [Real.add_one_le_exp (1 : ℝ)]

end AffineShearWitness
end CanonicalAndConcreteFlows

end PaperLib.Matrix
