module

public import PaperLib.Geometry.Lie.LeftInvariantForm
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Geometry.Manifold.GroupLieAlgebra
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Lie.Adjoint.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic

import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import TauCeti.Analysis.Calculus.ContDiff.ContinuousAlternatingMap
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Geometry.Lie.Adjoint.Infinitesimal
import TauCeti.Geometry.Lie.Adjoint.Smooth
import TauCeti.Geometry.Lie.Adjoint.Units.Basic
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap

/-!
# The Maurer--Cartan Form, Curvature, and Gauge Coupling on Lie Groups

This module develops the left-invariant Maurer--Cartan `1`-form `θ_G` on a finite-dimensional
smooth real Lie group `G`, the Lie-algebra-valued curvature two-form `F(A) = dA + (1/2)[A ∧ A]`,
the Maurer--Cartan structural equation `dθ_G + (1/2)[θ_G ∧ θ_G] = 0`, smooth pullbacks `g^* θ_G`,
adjoint conjugation on `𝔤`-valued forms, minimal coupling `gaugeCouple g φ = g^* θ_G + Ad_{g⁻¹} φ`,
gauge invariance under left multiplication `g ↦ h⁻¹ g`, and the curvature transformation law
`F(g^* θ_G + Ad_{g⁻¹} φ) = Ad_{g⁻¹} F(φ)`.

## Main declarations

* `GroupLieAlgebra.lieContinuousBilin`: continuous bilinear Lie bracket on `GroupLieAlgebra I G`.
* `GroupLieAlgebra.maurerCartanForm`: the left-invariant `𝔤`-valued Maurer--Cartan `1`-form.
* `GroupLieAlgebra.maurerCartanCurvature`: curvature `dA + (1/2)[A ∧ A]` of a `𝔤`-valued `1`-form.
* `GroupLieAlgebra.maurerCartanCurvature_maurerCartanForm`: the Maurer--Cartan structural equation.
* `GroupLieAlgebra.pullbackMaurerCartan`: pullback `g^* θ_G` along a smooth map `g : M → G`, with
  flatness, left/right translation equivariance, and product law
  `(gh)^* θ = Ad_{h⁻¹}(g^* θ) + h^* θ`.
* `GroupLieAlgebra.adjointMapForm`: pointwise adjoint conjugation `Ad_{g x}` on `𝔤`-valued forms.
* `GroupLieAlgebra.gaugeCouple`, `GroupLieAlgebra.leftGaugeTransform`: minimal coupling
  `g^* θ_G + Ad_{g⁻¹} ω` and gauge transformation `Ad_{h⁻¹} ω + h^* θ_G`.
* `GroupLieAlgebra.gaugeCouple_left_mul`: invariance of minimal coupling under
  `(g, ω) ↦ (h⁻¹ g, ω^h)`.
* `GroupLieAlgebra.maurerCartanCurvature_adjointMapForm_inv`,
  `GroupLieAlgebra.maurerCartanCurvature_gaugeCouple`: curvature identity
  `F(g^* θ + Ad_{g⁻¹} ω) = Ad_{g⁻¹} F(ω)`.
-/

public section

noncomputable section

open Bundle Manifold Set Filter
open scoped ContDiff Manifold Topology

namespace GroupLieAlgebra

private lemma map_vec1 {α β : Type*} (f : α → β) (a : α) :
    (fun i ↦ f (![a] i)) = ![f a] :=
  funext fun i ↦ by fin_cases i; rfl

private lemma map_vec2 {α β : Type*} (f : α → β) (a b : α) :
    (fun i ↦ f (![a, b] i)) = ![f a, f b] :=
  funext fun i ↦ by fin_cases i <;> rfl

section GeneralGroup

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- Normed additive group structure on `GroupLieAlgebra I G` inherited from the model space `E`. -/
@[instance_reducible]
scoped instance instNormedAddCommGroupGroupLieAlgebra :
    NormedAddCommGroup (GroupLieAlgebra I G) :=
  let nE : NormedAddCommGroup E := inferInstance
  let u : UniformSpace (GroupLieAlgebra I G) :=
    @UniformSpace.mk (GroupLieAlgebra I G) inferInstance
      nE.toMetricSpace.toUniformSpace.uniformity nE.toMetricSpace.toUniformSpace.symm
      nE.toMetricSpace.toUniformSpace.comp
      nE.toMetricSpace.toUniformSpace.nhds_eq_comap_uniformity
  let pm : PseudoMetricSpace (GroupLieAlgebra I G) :=
    { dist := nE.dist
      dist_self := nE.dist_self
      dist_comm := nE.dist_comm
      dist_triangle := nE.dist_triangle
      edist := nE.edist
      edist_dist := nE.edist_dist
      toUniformSpace := u
      uniformity_dist := nE.uniformity_dist
      toBornology := nE.toBornology
      cobounded_sets := nE.cobounded_sets }
  @NormedAddCommGroup.mk (GroupLieAlgebra I G)
    (inferInstanceAs (Norm E)) inferInstance
    (@MetricSpace.mk (GroupLieAlgebra I G) pm (fun h ↦ nE.eq_of_dist_eq_zero h))
    (fun x y ↦ nE.dist_eq x y)

/-- Normed real vector space structure on `GroupLieAlgebra I G` inherited from `E`. -/
@[instance_reducible]
scoped instance instNormedSpaceGroupLieAlgebra :
    NormedSpace ℝ (GroupLieAlgebra I G) :=
  let nsE : NormedSpace ℝ E := inferInstance
  @NormedSpace.mk ℝ (GroupLieAlgebra I G) _ _ inferInstance
    (fun a b ↦ nsE.norm_smul_le a b)

/-! ### 1. Continuous Bilinear Lie Bracket -/

section LieBracket

variable (I G) in
/-- The Lie bracket on `GroupLieAlgebra I G` packaged as a continuous bilinear map. -/
def lieContinuousBilin :
    GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G :=
  LinearMap.toContinuousBilinearMap
    (show GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G from
      LieAlgebra.ad ℝ (GroupLieAlgebra I G))

/-- Defining formula for `GroupLieAlgebra.lieContinuousBilin`. -/
theorem lieContinuousBilin_def :
    lieContinuousBilin I G =
      LinearMap.toContinuousBilinearMap
        (show GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G from
          LieAlgebra.ad ℝ (GroupLieAlgebra I G)) := by
  rw [lieContinuousBilin]

/-- Evaluation of `GroupLieAlgebra.lieContinuousBilin` recovers the Lie bracket. -/
@[simp, grind =]
theorem lieContinuousBilin_apply (X Y : GroupLieAlgebra I G) :
    lieContinuousBilin I G X Y = ⁅X, Y⁆ := by
  rw [lieContinuousBilin_def, LinearMap.toContinuousBilinearMap_apply]
  exact LieAlgebra.ad_apply ℝ (GroupLieAlgebra I G) X Y

end LieBracket

/-! ### 2. The Left-Invariant Maurer--Cartan Form -/

section MaurerCartanForm

variable (I G) in
/-- The left-invariant `GroupLieAlgebra I G`-valued Maurer--Cartan `1`-form on `G`,
satisfying `θ_g(v) = d(L_{g⁻¹})_g(v)`. -/
def maurerCartanForm : TauCeti.SmoothForm I G (GroupLieAlgebra I G) 1 :=
  TauCeti.leftInvariantForm
    (ContinuousAlternatingMap.ofSubsingleton ℝ (GroupLieAlgebra I G) (GroupLieAlgebra I G) 0
      (ContinuousLinearMap.id ℝ (GroupLieAlgebra I G)))

/-- Defining formula for `GroupLieAlgebra.maurerCartanForm`. -/
theorem maurerCartanForm_def :
    maurerCartanForm I G =
      TauCeti.leftInvariantForm
        (ContinuousAlternatingMap.ofSubsingleton ℝ (GroupLieAlgebra I G) (GroupLieAlgebra I G) 0
          (ContinuousLinearMap.id ℝ (GroupLieAlgebra I G))) := by
  rw [maurerCartanForm]

/-- Pointwise evaluation of `GroupLieAlgebra.maurerCartanForm` at `g` on a single tangent vector. -/
@[simp, grind =]
theorem maurerCartanForm_apply (g : G) (v : TangentSpace I g) :
    (maurerCartanForm I G).1 g ![v] = mfderiv I I (g⁻¹ * ·) g v := by
  rw [maurerCartanForm_def, TauCeti.leftInvariantForm_apply]
  rfl

/-- Pointwise evaluation of `GroupLieAlgebra.maurerCartanForm` on a `Fin 1`-indexed tuple. -/
theorem maurerCartanForm_apply_eval (g : G) (v : Fin 1 → TangentSpace I g) :
    (maurerCartanForm I G).1 g v = mfderiv I I (g⁻¹ * ·) g (v 0) := by
  conv_lhs => rw [show v = ![v 0] from funext fun i ↦ by fin_cases i; rfl]
  rw [maurerCartanForm_apply]

/-- At the identity element, `GroupLieAlgebra.maurerCartanForm` is the identity on `𝔤`. -/
@[grind =]
theorem maurerCartanForm_one (X : GroupLieAlgebra I G) :
    (maurerCartanForm I G).1 1 ![X] = X := by
  rw [maurerCartanForm_apply, show ((1 : G)⁻¹ * ·) = id by funext y; simp, mfderiv_id]
  rfl

/-- Evaluating `GroupLieAlgebra.maurerCartanForm` on a left-invariant vector field is constant. -/
@[grind =]
theorem maurerCartanForm_mulInvariantVectorField (g : G) (X : GroupLieAlgebra I G) :
    (maurerCartanForm I G).1 g ![mulInvariantVectorField X g] = X := by
  rw [maurerCartanForm_apply, TauCeti.mfderiv_inv_mul_mulInvariantVectorField]

/-- The Maurer--Cartan form `GroupLieAlgebra.maurerCartanForm` is left-invariant. -/
theorem isLeftInvariant_maurerCartanForm :
    (maurerCartanForm I G).IsLeftInvariant :=
  TauCeti.isLeftInvariant_leftInvariantForm _

end MaurerCartanForm

/-! ### 3. Maurer--Cartan Curvature and Structural Equation -/

section Curvature

variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M]

variable (I G) in
/-- The Maurer--Cartan curvature two-form `F(A) = dA + (1/2) [A ∧ A]` of a
`GroupLieAlgebra I G`-valued smooth `1`-form `A`. -/
def maurerCartanCurvature (A : TauCeti.SmoothForm I' M (GroupLieAlgebra I G) 1) :
    TauCeti.SmoothForm I' M (GroupLieAlgebra I G) 2 :=
  TauCeti.mextDerivₗ I' 1 A +
    (1 / 2 : ℝ) • TauCeti.SmoothForm.wedgeWith (lieContinuousBilin I G) A A

/-- Defining formula for `GroupLieAlgebra.maurerCartanCurvature`. -/
theorem maurerCartanCurvature_def (A : TauCeti.SmoothForm I' M (GroupLieAlgebra I G) 1) :
    maurerCartanCurvature I G A =
      TauCeti.mextDerivₗ I' 1 A +
        (1 / 2 : ℝ) • TauCeti.SmoothForm.wedgeWith (lieContinuousBilin I G) A A := by
  rw [maurerCartanCurvature]

/-- Evaluation of `GroupLieAlgebra.maurerCartanCurvature` at `x` on `(v, w)`. -/
@[simp, grind =]
theorem maurerCartanCurvature_apply (A : TauCeti.SmoothForm I' M (GroupLieAlgebra I G) 1) (x : M)
    (v w : TangentSpace I' x) :
    (maurerCartanCurvature I G A).1 x ![v, w] =
      TauCeti.mextDeriv A.1 x ![v, w] + ⁅A.1 x ![v], A.1 x ![w]⁆ := by
  rw [maurerCartanCurvature_def]
  simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    TauCeti.mextDerivₗ_apply, TauCeti.SmoothForm.wedgeWith_apply_one_one,
    lieContinuousBilin_apply]
  have hhalf : (1 / 2 : ℝ) • (⁅A.1 x ![v], A.1 x ![w]⁆ - ⁅A.1 x ![w], A.1 x ![v]⁆) =
      ⁅A.1 x ![v], A.1 x ![w]⁆ := by
    rw [sub_eq_add_neg, lie_skew, ← two_smul ℝ, smul_smul]
    norm_num
  rw [hhalf]

/-- Smooth pullback commutes with `GroupLieAlgebra.maurerCartanCurvature`. -/
@[simp]
theorem mpullback_maurerCartanCurvature {E'' H'' N : Type*} [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
    [TopologicalSpace N] [ChartedSpace H'' N] [IsManifold I'' ∞ N]
    (f : N → M) (hf : ContMDiff I'' I' ∞ f)
    (A : TauCeti.SmoothForm I' M (GroupLieAlgebra I G) 1) :
    TauCeti.SmoothForm.mpullback f hf (maurerCartanCurvature I G A) =
      maurerCartanCurvature I G (TauCeti.SmoothForm.mpullback f hf A) := by
  rw [maurerCartanCurvature_def, maurerCartanCurvature_def, map_add, map_smul,
    TauCeti.SmoothForm.mextDerivₗ_mpullback,
    TauCeti.SmoothForm.mpullback_wedgeWith (k := 1) (l := 1)]

private lemma mlieBracket_mulInvariant_apply (g : G) (X Y : GroupLieAlgebra I G) :
    VectorField.mlieBracket I (mulInvariantVectorField X) (mulInvariantVectorField Y) g =
      mulInvariantVectorField ⁅X, Y⁆ g := by
  rw [GroupLieAlgebra.bracket_def, ← mulInvariantVector_mlieBracket, mulInvariantVectorField_one]

/-- **Maurer--Cartan structural equation**: `dθ_G + (1/2) [θ_G ∧ θ_G] = 0`. -/
@[simp]
theorem maurerCartanCurvature_maurerCartanForm :
    maurerCartanCurvature I G (maurerCartanForm I G) = 0 := by
  refine TauCeti.SmoothBundleForm.ext fun g v ↦ ?_
  have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  obtain ⟨X, hX⟩ := TauCeti.exists_mulInvariantVectorField_eq (I := I) (G := G) (v 0)
  obtain ⟨Y, hY⟩ := TauCeti.exists_mulInvariantVectorField_eq (I := I) (G := G) (v 1)
  rw [hv, ← hX, ← hY, maurerCartanCurvature_apply]
  have hconst (Z : GroupLieAlgebra I G) :
      (fun y : G ↦ (maurerCartanForm I G).1 y ![mulInvariantVectorField Z y]) = fun _ ↦ Z :=
    funext fun y ↦ maurerCartanForm_mulInvariantVectorField y Z
  rw [TauCeti.SmoothForm.mextDeriv_apply_one
    ((contMDiff_mulInvariantVectorField_infty X).mdifferentiable (by simp) g)
    ((contMDiff_mulInvariantVectorField_infty Y).mdifferentiable (by simp) g),
    hconst Y, hconst X, mvfderiv_const, mvfderiv_const, zero_apply, zero_apply, sub_zero,
    zero_sub, mlieBracket_mulInvariant_apply, maurerCartanForm_mulInvariantVectorField,
    maurerCartanForm_mulInvariantVectorField, maurerCartanForm_mulInvariantVectorField,
    neg_add_cancel]
  rfl

end Curvature

/-! ### 4. Adjoint Conjugation on Lie-Algebra-Valued Forms -/

section AdjointMapForm

variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M]

private def modelEndToLieEnd :
    (E →L[ℝ] E) →L[ℝ] (GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun L ↦
        { toFun := fun x ↦ L x
          map_add' := fun x y ↦ L.map_add x y
          map_smul' := fun c x ↦ L.map_smul c x
          cont := L.continuous }
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma modelEndToLieEnd_adj (g : G) :
    modelEndToLieEnd (I := I) (G := G)
        (show E →L[ℝ] E from TauCeti.Lie.adjointContinuousLinearMap (I := I) g) =
      TauCeti.Lie.adjointContinuousLinearMap (I := I) g :=
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I' ∞ M] in
private lemma contDiffWithinAt_adjoint_chart (f : M → G) (hf : ContMDiff I' I ∞ f) (x₀ : M) :
    ContDiffWithinAt ℝ ∞ (fun z ↦ show E →L[ℝ] E from
        TauCeti.Lie.adjointContinuousLinearMap (I := I) (f ((extChartAt I' x₀).symm z)))
      (range I') (extChartAt I' x₀ x₀) := by
  have hadj : ContMDiff I' 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun y ↦ show E →L[ℝ] E from TauCeti.Lie.adjointContinuousLinearMap (I := I) (f y)) :=
    (TauCeti.Lie.contMDiff_adjointContinuousLinearMap (I := I) (G := G)).comp hf
  exact ((hadj x₀).comp_contMDiffWithinAt_of_eq
    (contMDiffWithinAt_extChartAt_symm_range_self x₀) (extChartAt_to_inv x₀)).contDiffWithinAt

private lemma adjointMapForm_isSmoothForm {k : ℕ} (g : M → G) (hg : ContMDiff I' I ∞ g)
    (φ : TauCeti.SmoothForm I' M (GroupLieAlgebra I G) k) :
    TauCeti.IsSmoothForm I' ∞ (fun x ↦
      (TauCeti.Lie.adjointContinuousLinearMap (I := I) (g x)).compContinuousAlternatingMap
        (φ.1 x)) := by
  refine TauCeti.IsSmoothForm.of_contDiffWithinAt_inChartAt_self fun x₀ ↦ ?_
  have hchart :
      (TauCeti.RoughForm.inChartAt (I := I') (fun x ↦
        (TauCeti.Lie.adjointContinuousLinearMap (I := I) (g x)).compContinuousAlternatingMap
          (φ.1 x)) x₀) =
        fun z ↦ (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E'
          (GroupLieAlgebra I G) (GroupLieAlgebra I G) (Fin k))
            (TauCeti.Lie.adjointContinuousLinearMap (I := I) (g ((extChartAt I' x₀).symm z)))
            (TauCeti.RoughForm.inChartAt (I := I') φ.1 x₀ z) := by
    ext z v
    simp only [TauCeti.RoughForm.inChartAt_apply,
      ContinuousLinearMap.compContinuousAlternatingMapCLM_apply_apply,
      ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply]
  rw [hchart]
  have hA : ContDiffWithinAt ℝ ∞
      (fun z ↦ TauCeti.Lie.adjointContinuousLinearMap (I := I) (g ((extChartAt I' x₀).symm z)))
      (range I') (extChartAt I' x₀ x₀) :=
    ((modelEndToLieEnd (I := I) (G := G)).contDiff (n := ∞)).comp_contDiffWithinAt
      (contDiffWithinAt_adjoint_chart g hg x₀)
  have hΦ := (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E'
    (GroupLieAlgebra I G) (GroupLieAlgebra I G) (Fin k)).contDiff
      (n := ∞) |>.comp_contDiffWithinAt hA
  exact hΦ.clm_apply (φ.isSmoothForm.contDiffWithinAt_inChartAt_self x₀)

/-- Apply `Ad_{g x}` pointwise to a `GroupLieAlgebra I G`-valued smooth `k`-form. -/
def adjointMapForm {k : ℕ} (g : M → G) (hg : ContMDiff I' I ∞ g)
    (φ : TauCeti.SmoothForm I' M (GroupLieAlgebra I G) k) :
    TauCeti.SmoothForm I' M (GroupLieAlgebra I G) k :=
  ⟨fun x ↦
    (TauCeti.Lie.adjointContinuousLinearMap (I := I) (g x)).compContinuousAlternatingMap (φ.1 x),
    (adjointMapForm_isSmoothForm g hg φ).mem_smoothBundleForms⟩

/-- Evaluation of `GroupLieAlgebra.adjointMapForm` at `x` on tangent vectors `v`. -/
@[simp, grind =]
theorem adjointMapForm_apply {k : ℕ} (g : M → G) (hg : ContMDiff I' I ∞ g)
    (φ : TauCeti.SmoothForm I' M (GroupLieAlgebra I G) k) (x : M)
    (v : Fin k → TangentSpace I' x) :
    (adjointMapForm g hg φ).1 x v =
      TauCeti.Lie.adjointContinuousLinearMap (I := I) (g x) (φ.1 x v) := by
  rw [adjointMapForm]
  rfl

/-- Applying `Ad_1` acts as the identity on `𝔤`-valued forms. -/
@[simp]
theorem adjointMapForm_one {k : ℕ} (φ : TauCeti.SmoothForm I' M (GroupLieAlgebra I G) k) :
    adjointMapForm (fun _ : M ↦ (1 : G)) contMDiff_const φ = φ := by
  ext x v
  simp [-TauCeti.Lie.adjointContinuousLinearMap_apply]

/-- Pointwise multiplication of group-valued maps composes `GroupLieAlgebra.adjointMapForm`. -/
theorem adjointMapForm_mul {k : ℕ} (g h : M → G) (hg : ContMDiff I' I ∞ g)
    (hh : ContMDiff I' I ∞ h) (φ : TauCeti.SmoothForm I' M (GroupLieAlgebra I G) k) :
    adjointMapForm (fun x ↦ g x * h x) (hg.mul hh) φ =
      adjointMapForm g hg (adjointMapForm h hh φ) := by
  ext x v
  simp [-TauCeti.Lie.adjointContinuousLinearMap_apply, TauCeti.Lie.adjointContinuousLinearMap_mul]

/-- Cancellation `Ad_{g⁻¹} ∘ Ad_g = id` on `𝔤`-valued forms. -/
@[simp]
theorem adjointMapForm_inv_mul_cancel {k : ℕ} (g : M → G) (hg : ContMDiff I' I ∞ g)
    (φ : TauCeti.SmoothForm I' M (GroupLieAlgebra I G) k) :
    adjointMapForm (fun x ↦ (g x)⁻¹) ((contMDiff_inv I ∞).comp hg) (adjointMapForm g hg φ) =
      φ := by
  ext x v
  simp only [adjointMapForm_apply, ← ContinuousLinearMap.comp_apply,
    ← TauCeti.Lie.adjointContinuousLinearMap_mul, inv_mul_cancel,
    TauCeti.Lie.adjointContinuousLinearMap_one, ContinuousLinearMap.id_apply]

/-- Cancellation `Ad_g ∘ Ad_{g⁻¹} = id` on `𝔤`-valued forms. -/
@[simp]
theorem adjointMapForm_mul_inv_cancel {k : ℕ} (g : M → G) (hg : ContMDiff I' I ∞ g)
    (φ : TauCeti.SmoothForm I' M (GroupLieAlgebra I G) k) :
    adjointMapForm g hg (adjointMapForm (fun x ↦ (g x)⁻¹) ((contMDiff_inv I ∞).comp hg) φ) =
      φ := by
  ext x v
  simp only [adjointMapForm_apply, ← ContinuousLinearMap.comp_apply,
    ← TauCeti.Lie.adjointContinuousLinearMap_mul, mul_inv_cancel,
    TauCeti.Lie.adjointContinuousLinearMap_one, ContinuousLinearMap.id_apply]

@[simp]
theorem adjointMapForm_zero {k : ℕ} (g : M → G) (hg : ContMDiff I' I ∞ g) :
    adjointMapForm g hg (0 : TauCeti.SmoothForm I' M (GroupLieAlgebra I G) k) = 0 := by
  ext x v
  simp [-TauCeti.Lie.adjointContinuousLinearMap_apply]

@[simp]
theorem adjointMapForm_add {k : ℕ} (g : M → G) (hg : ContMDiff I' I ∞ g)
    (φ ψ : TauCeti.SmoothForm I' M (GroupLieAlgebra I G) k) :
    adjointMapForm g hg (φ + ψ) = adjointMapForm g hg φ + adjointMapForm g hg ψ := by
  ext x v
  simp [-TauCeti.Lie.adjointContinuousLinearMap_apply]

@[simp]
theorem adjointMapForm_neg {k : ℕ} (g : M → G) (hg : ContMDiff I' I ∞ g)
    (φ : TauCeti.SmoothForm I' M (GroupLieAlgebra I G) k) :
    adjointMapForm g hg (-φ) = -adjointMapForm g hg φ := by
  ext x v
  simp [-TauCeti.Lie.adjointContinuousLinearMap_apply]

@[simp]
theorem adjointMapForm_sub {k : ℕ} (g : M → G) (hg : ContMDiff I' I ∞ g)
    (φ ψ : TauCeti.SmoothForm I' M (GroupLieAlgebra I G) k) :
    adjointMapForm g hg (φ - ψ) = adjointMapForm g hg φ - adjointMapForm g hg ψ := by
  ext x v
  simp [-TauCeti.Lie.adjointContinuousLinearMap_apply]

@[simp]
theorem adjointMapForm_smul {k : ℕ} (g : M → G) (hg : ContMDiff I' I ∞ g) (c : ℝ)
    (φ : TauCeti.SmoothForm I' M (GroupLieAlgebra I G) k) :
    adjointMapForm g hg (c • φ) = c • adjointMapForm g hg φ := by
  ext x v
  simp [-TauCeti.Lie.adjointContinuousLinearMap_apply]

/-- Constant `GroupLieAlgebra.adjointMapForm` reduces to `TauCeti.SmoothForm.mapCoeff`. -/
theorem adjointMapForm_const {k : ℕ} (c : G)
    (φ : TauCeti.SmoothForm I' M (GroupLieAlgebra I G) k) :
    adjointMapForm (fun _ : M ↦ c) contMDiff_const φ =
      TauCeti.SmoothForm.mapCoeff (TauCeti.Lie.adjointContinuousLinearMap (I := I) c) φ := by
  ext x v
  simp [-TauCeti.Lie.adjointContinuousLinearMap_apply]

/-- Pointwise `Ad_{g x}` preserves the Lie-bracket wedge pairing of `𝔤`-valued forms. -/
theorem adjointMapForm_wedgeWith_lieContinuousBilin {k l : ℕ} (g : M → G)
    (hg : ContMDiff I' I ∞ g) (φ : TauCeti.SmoothForm I' M (GroupLieAlgebra I G) k)
    (ψ : TauCeti.SmoothForm I' M (GroupLieAlgebra I G) l) :
    adjointMapForm g hg (TauCeti.SmoothForm.wedgeWith (lieContinuousBilin I G) φ ψ) =
      TauCeti.SmoothForm.wedgeWith (lieContinuousBilin I G) (adjointMapForm g hg φ)
        (adjointMapForm g hg ψ) := by
  ext x v
  simp only [adjointMapForm_apply, TauCeti.SmoothForm.wedgeWith_apply, map_smul, map_sum,
    lieContinuousBilin_apply]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ ↦ ?_)
  rw [Units.smul_def, map_zsmul, Units.smul_def, TauCeti.Lie.adjointContinuousLinearMap_lie]

/-- Smooth pullback commutes with `GroupLieAlgebra.adjointMapForm`. -/
@[simp]
theorem mpullback_adjointMapForm {E'' H'' N : Type*} [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
    [TopologicalSpace N] [ChartedSpace H'' N] [IsManifold I'' ∞ N]
    {k : ℕ} (f : N → M) (hf : ContMDiff I'' I' ∞ f) (g : M → G) (hg : ContMDiff I' I ∞ g)
    (φ : TauCeti.SmoothForm I' M (GroupLieAlgebra I G) k) :
    TauCeti.SmoothForm.mpullback f hf (adjointMapForm g hg φ) =
      adjointMapForm (g ∘ f) (hg.comp hf) (TauCeti.SmoothForm.mpullback f hf φ) := by
  ext x v
  simp [-TauCeti.Lie.adjointContinuousLinearMap_apply]

end AdjointMapForm

/-! ### 5. Pullback Maurer--Cartan Form, Flatness, and Equivariance -/

section PullbackMaurerCartan

variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M]

/-- The pullback `g^* θ_G` of the Maurer--Cartan `1`-form along a smooth map `g : M → G`. -/
def pullbackMaurerCartan (g : M → G) (hg : ContMDiff I' I ∞ g) :
    TauCeti.SmoothForm I' M (GroupLieAlgebra I G) 1 :=
  TauCeti.SmoothForm.mpullback g hg (maurerCartanForm I G)

/-- Defining formula for `GroupLieAlgebra.pullbackMaurerCartan`. -/
theorem pullbackMaurerCartan_def (g : M → G) (hg : ContMDiff I' I ∞ g) :
    pullbackMaurerCartan g hg = TauCeti.SmoothForm.mpullback g hg (maurerCartanForm I G) := by
  rw [pullbackMaurerCartan]

/-- Pointwise evaluation of `GroupLieAlgebra.pullbackMaurerCartan`. -/
@[simp, grind =]
theorem pullbackMaurerCartan_apply (g : M → G) (hg : ContMDiff I' I ∞ g) (x : M)
    (v : TangentSpace I' x) :
    (pullbackMaurerCartan g hg).1 x ![v] =
      mfderiv I I ((g x)⁻¹ * ·) (g x) (mfderiv I' I g x v) := by
  rw [pullbackMaurerCartan_def, TauCeti.SmoothForm.mpullback_apply, map_vec1,
    maurerCartanForm_apply]

/-- Pullback of the Maurer--Cartan form along a constant map vanishes. -/
@[simp]
theorem pullbackMaurerCartan_const (c : G) :
    pullbackMaurerCartan (I := I) (I' := I') (M := M) (fun _ : M ↦ c) contMDiff_const = 0 := by
  refine TauCeti.SmoothBundleForm.ext fun x v ↦ ?_
  have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  rw [hv, pullbackMaurerCartan_apply, mfderiv_const, zero_apply, map_zero]
  rfl

/-- Pullbacks of the Maurer--Cartan form have zero curvature: `F(g^* θ_G) = 0`. -/
@[simp]
theorem maurerCartanCurvature_pullbackMaurerCartan (g : M → G) (hg : ContMDiff I' I ∞ g) :
    maurerCartanCurvature I G (pullbackMaurerCartan g hg) = 0 := by
  rw [pullbackMaurerCartan_def, ← mpullback_maurerCartanCurvature,
    maurerCartanCurvature_maurerCartanForm, map_zero]

/-- Pullback along a smooth map composes with `GroupLieAlgebra.pullbackMaurerCartan`. -/
@[simp]
theorem mpullback_pullbackMaurerCartan {E'' H'' N : Type*} [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
    [TopologicalSpace N] [ChartedSpace H'' N] [IsManifold I'' ∞ N]
    (f : N → M) (hf : ContMDiff I'' I' ∞ f) (g : M → G) (hg : ContMDiff I' I ∞ g) :
    TauCeti.SmoothForm.mpullback f hf (pullbackMaurerCartan g hg) =
      pullbackMaurerCartan (g ∘ f) (hg.comp hf) := by
  rw [pullbackMaurerCartan_def, pullbackMaurerCartan_def, TauCeti.SmoothForm.mpullback_mpullback]

/-- Left multiplication by a constant preserves `GroupLieAlgebra.pullbackMaurerCartan`. -/
theorem pullbackMaurerCartan_mul_left_const (gL : G) (g : M → G) (hg : ContMDiff I' I ∞ g) :
    pullbackMaurerCartan (fun x ↦ gL * g x) (contMDiff_const.mul hg) =
      pullbackMaurerCartan g hg := by
  refine Subtype.ext ?_
  calc (pullbackMaurerCartan (fun x ↦ gL * g x) (contMDiff_const.mul hg)).1
      = (TauCeti.SmoothForm.mpullback g hg
          (TauCeti.SmoothForm.mpullback (gL * ·) contMDiff_mul_left (maurerCartanForm I G))).1 := by
        rw [pullbackMaurerCartan_def, TauCeti.SmoothForm.mpullback_mpullback]
        rfl
    _ = (pullbackMaurerCartan g hg).1 := by
        rw [isLeftInvariant_maurerCartanForm gL, ← pullbackMaurerCartan_def]

omit [FiniteDimensional ℝ E] [IsManifold I' ∞ M] in
private lemma mfderiv_mul_apply_pt (g h : M → G) (hg : ContMDiff I' I ∞ g)
    (hh : ContMDiff I' I ∞ h) (x : M) (v : TangentSpace I' x) :
    mfderiv I' I (fun y ↦ g y * h y) x v =
      mfderiv I I (· * h x) (g x) (mfderiv I' I g x v) +
        mfderiv I I (g x * ·) (h x) (mfderiv I' I h x v) := by
  have hmul : MDifferentiableAt (I.prod I) I (fun p : G × G ↦ p.1 * p.2) (g x, h x) :=
    (contMDiff_mul I ∞).mdifferentiable (by simp) _
  have hpair : MDifferentiableAt I' (I.prod I) (fun y ↦ (g y, h y)) x :=
    (hg.mdifferentiable (by simp) x).prodMk (hh.mdifferentiable (by simp) x)
  rw [show (fun y ↦ g y * h y) = (fun p : G × G ↦ p.1 * p.2) ∘ (fun y ↦ (g y, h y)) from rfl,
    mfderiv_comp_apply x hmul hpair v,
    mfderiv_prodMk (hg.mdifferentiable (by simp) x) (hh.mdifferentiable (by simp) x),
    mfderiv_prod_eq_add_comp hmul]
  rfl

/-- Product rule for the pullback Maurer--Cartan form:
`(g * h)^* θ_G = Ad_{h⁻¹} (g^* θ_G) + h^* θ_G`. -/
theorem pullbackMaurerCartan_mul (g h : M → G) (hg : ContMDiff I' I ∞ g)
    (hh : ContMDiff I' I ∞ h) :
    pullbackMaurerCartan (fun x ↦ g x * h x) (hg.mul hh) =
      adjointMapForm (fun x ↦ (h x)⁻¹) ((contMDiff_inv I ∞).comp hh)
          (pullbackMaurerCartan g hg) +
        pullbackMaurerCartan h hh := by
  refine TauCeti.SmoothBundleForm.ext fun x v ↦ ?_
  have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  rw [hv]
  simp only [Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    pullbackMaurerCartan_apply, adjointMapForm_apply]
  rw [mfderiv_mul_apply_pt g h hg hh x (v 0), map_add]
  congr 1
  · let X : GroupLieAlgebra I G := mfderiv I I ((g x)⁻¹ * ·) (g x) (mfderiv I' I g x (v 0))
    have hX : mfderiv I' I g x (v 0) = mulInvariantVectorField X (g x) :=
      (TauCeti.mulInvariantVectorField_mfderiv_inv_mul _).symm
    change mfderiv I I ((g x * h x)⁻¹ * ·) (g x * h x)
        (mfderiv I I (· * h x) (g x) (mfderiv I' I g x (v 0))) =
      TauCeti.Lie.adjointContinuousLinearMap (I := I) (h x)⁻¹ X
    rw [hX, TauCeti.Lie.mfderiv_mul_right_mulInvariantVectorField,
      TauCeti.mfderiv_inv_mul_mulInvariantVectorField]
  · have hcomp : ((g x * h x)⁻¹ * ·) ∘ (g x * ·) = ((h x)⁻¹ * ·) := by
      funext y
      simp [mul_inv_rev, mul_assoc]
    rw [← mfderiv_comp_apply_of_eq (h x) mdifferentiableAt_mul_left mdifferentiableAt_mul_left
      rfl, hcomp]

/-- Right multiplication by a constant `gR` transforms `pullbackMaurerCartan` by `Ad_{gR⁻¹}`. -/
theorem pullbackMaurerCartan_mul_right_const (g : M → G) (hg : ContMDiff I' I ∞ g) (gR : G) :
    pullbackMaurerCartan (fun x ↦ g x * gR) (hg.mul contMDiff_const) =
      TauCeti.SmoothForm.mapCoeff (TauCeti.Lie.adjointContinuousLinearMap (I := I) gR⁻¹)
        (pullbackMaurerCartan g hg) := by
  rw [pullbackMaurerCartan_mul g (fun _ ↦ gR) hg contMDiff_const,
    pullbackMaurerCartan_const, add_zero, adjointMapForm_const]

/-- Inversion formula for the pullback Maurer--Cartan form:
`(g⁻¹)^* θ_G = -Ad_g (g^* θ_G)`. -/
@[simp]
theorem pullbackMaurerCartan_inv (g : M → G) (hg : ContMDiff I' I ∞ g) :
    pullbackMaurerCartan (fun x ↦ (g x)⁻¹) ((contMDiff_inv I ∞).comp hg) =
      -adjointMapForm g hg (pullbackMaurerCartan g hg) := by
  have hmul := pullbackMaurerCartan_mul g (fun x ↦ (g x)⁻¹) hg ((contMDiff_inv I ∞).comp hg)
  have hzero : pullbackMaurerCartan (fun x ↦ g x * (g x)⁻¹)
      (hg.mul ((contMDiff_inv I ∞).comp hg)) = 0 := by
    convert pullbackMaurerCartan_const (I := I) (I' := I') (M := M) (1 : G)
    simp [mul_inv_cancel]
  have hinv_inv :
      adjointMapForm (fun x ↦ ((g x)⁻¹)⁻¹)
          ((contMDiff_inv I ∞).comp ((contMDiff_inv I ∞).comp hg))
          (pullbackMaurerCartan g hg) =
        adjointMapForm g hg (pullbackMaurerCartan g hg) := by
    ext x v
    simp [-TauCeti.Lie.adjointContinuousLinearMap_apply]
  rw [hzero, hinv_inv] at hmul
  exact eq_neg_of_add_eq_zero_right hmul.symm

end PullbackMaurerCartan

/-! ### 6. Minimal Coupling, Gauge Transformation, and Curvature Identity -/

section GaugeCoupling

variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M]

/-- Minimal gauge coupling `j^φ = g^* θ_G + Ad_{g⁻¹} φ`. -/
def gaugeCouple (g : M → G) (hg : ContMDiff I' I ∞ g)
    (φ : TauCeti.SmoothForm I' M (GroupLieAlgebra I G) 1) :
    TauCeti.SmoothForm I' M (GroupLieAlgebra I G) 1 :=
  pullbackMaurerCartan g hg +
    adjointMapForm (fun x ↦ (g x)⁻¹) ((contMDiff_inv I ∞).comp hg) φ

/-- Defining formula for `GroupLieAlgebra.gaugeCouple`. -/
theorem gaugeCouple_def (g : M → G) (hg : ContMDiff I' I ∞ g)
    (φ : TauCeti.SmoothForm I' M (GroupLieAlgebra I G) 1) :
    gaugeCouple g hg φ =
      pullbackMaurerCartan g hg +
        adjointMapForm (fun x ↦ (g x)⁻¹) ((contMDiff_inv I ∞).comp hg) φ := by
  rw [gaugeCouple]

/-- Pointwise evaluation of `GroupLieAlgebra.gaugeCouple`. -/
@[simp, grind =]
theorem gaugeCouple_apply (g : M → G) (hg : ContMDiff I' I ∞ g)
    (φ : TauCeti.SmoothForm I' M (GroupLieAlgebra I G) 1) (x : M) (v : TangentSpace I' x) :
    (gaugeCouple g hg φ).1 x ![v] =
      (pullbackMaurerCartan g hg).1 x ![v] +
        TauCeti.Lie.adjointContinuousLinearMap (I := I) (g x)⁻¹ (φ.1 x ![v]) := by
  rw [gaugeCouple_def]
  simp

/-- Left gauge transformation `φ^h = Ad_{h⁻¹} φ + h^* θ_G`. -/
def leftGaugeTransform (h : M → G) (hh : ContMDiff I' I ∞ h)
    (φ : TauCeti.SmoothForm I' M (GroupLieAlgebra I G) 1) :
    TauCeti.SmoothForm I' M (GroupLieAlgebra I G) 1 :=
  adjointMapForm (fun x ↦ (h x)⁻¹) ((contMDiff_inv I ∞).comp hh) φ +
    pullbackMaurerCartan h hh

/-- Defining formula for `GroupLieAlgebra.leftGaugeTransform`. -/
theorem leftGaugeTransform_def (h : M → G) (hh : ContMDiff I' I ∞ h)
    (φ : TauCeti.SmoothForm I' M (GroupLieAlgebra I G) 1) :
    leftGaugeTransform h hh φ =
      adjointMapForm (fun x ↦ (h x)⁻¹) ((contMDiff_inv I ∞).comp hh) φ +
        pullbackMaurerCartan h hh := by
  rw [leftGaugeTransform]

/-- Pointwise evaluation of `GroupLieAlgebra.leftGaugeTransform`. -/
@[simp, grind =]
theorem leftGaugeTransform_apply (h : M → G) (hh : ContMDiff I' I ∞ h)
    (φ : TauCeti.SmoothForm I' M (GroupLieAlgebra I G) 1) (x : M) (v : TangentSpace I' x) :
    (leftGaugeTransform h hh φ).1 x ![v] =
      TauCeti.Lie.adjointContinuousLinearMap (I := I) (h x)⁻¹ (φ.1 x ![v]) +
        (pullbackMaurerCartan h hh).1 x ![v] := by
  rw [leftGaugeTransform_def]
  simp

/-- **Gauge invariance of minimal coupling**: replacing `(g, φ)` by
`(h⁻¹ * g, leftGaugeTransform h hh φ)` leaves `gaugeCouple` invariant. -/
theorem gaugeCouple_left_mul (h g : M → G) (hh : ContMDiff I' I ∞ h) (hg : ContMDiff I' I ∞ g)
    (φ : TauCeti.SmoothForm I' M (GroupLieAlgebra I G) 1) :
    gaugeCouple (fun x ↦ (h x)⁻¹ * g x) (((contMDiff_inv I ∞).comp hh).mul hg)
        (leftGaugeTransform h hh φ) =
      gaugeCouple g hg φ := by
  have hg_inv := (contMDiff_inv I ∞).comp hg
  have hh_inv := (contMDiff_inv I ∞).comp hh
  have hmul_inv : ContMDiff I' I ∞ (fun x ↦ ((h x)⁻¹ * g x)⁻¹) :=
    (contMDiff_inv I ∞).comp (hh_inv.mul hg)
  rw [gaugeCouple_def, leftGaugeTransform_def, gaugeCouple_def]
  rw [pullbackMaurerCartan_mul (fun x ↦ (h x)⁻¹) g hh_inv hg, pullbackMaurerCartan_inv h hh]
  rw [adjointMapForm_add, adjointMapForm_neg]
  have hinv_eq (ψ : TauCeti.SmoothForm I' M (GroupLieAlgebra I G) 1) :
      adjointMapForm (fun x ↦ ((h x)⁻¹ * g x)⁻¹) hmul_inv ψ =
        adjointMapForm (fun x ↦ (g x)⁻¹ * h x) (hg_inv.mul hh) ψ := by
    ext x v
    simp [-TauCeti.Lie.adjointContinuousLinearMap_apply, mul_inv_rev]
  rw [hinv_eq, hinv_eq]
  have h1 :
      adjointMapForm (fun x ↦ (g x)⁻¹ * h x) (hg_inv.mul hh)
          (adjointMapForm (fun x ↦ (h x)⁻¹) hh_inv φ) =
        adjointMapForm (fun x ↦ (g x)⁻¹) hg_inv φ := by
    rw [adjointMapForm_mul (fun x ↦ (g x)⁻¹) h hg_inv hh, adjointMapForm_mul_inv_cancel h hh φ]
  have h2 :
      adjointMapForm (fun x ↦ (g x)⁻¹ * h x) (hg_inv.mul hh) (pullbackMaurerCartan h hh) =
        adjointMapForm (fun x ↦ (g x)⁻¹) hg_inv
          (adjointMapForm h hh (pullbackMaurerCartan h hh)) :=
    adjointMapForm_mul _ _ hg_inv hh _
  rw [h1, h2]
  abel

private lemma mvfderiv_adjointContinuousLinearMap_comp_apply (f : M → G)
    (hf : ContMDiff I' I ∞ f) (Z : GroupLieAlgebra I G) (x : M) (v : TangentSpace I' x) :
    mvfderiv I' (fun y ↦ (show E →L[ℝ] E from
        TauCeti.Lie.adjointContinuousLinearMap (I := I) (f y)) (Z : E)) x v =
      show E from TauCeti.Lie.adjointContinuousLinearMap (I := I) (f x)
        ⁅(pullbackMaurerCartan f hf).1 x ![v], Z⁆ := by
  let L₀ : E →L[ℝ] E := TauCeti.Lie.adjointContinuousLinearMap (I := I) (f x)
  let q : M → G := fun y ↦ (f x)⁻¹ * f y
  have hq : ContMDiff I' I ∞ q := contMDiff_const.mul hf
  have hfac :
      (fun y ↦ (show E →L[ℝ] E from
        TauCeti.Lie.adjointContinuousLinearMap (I := I) (f y)) (Z : E)) =
      (fun w : E ↦ L₀ w) ∘
        (fun y ↦ show E from TauCeti.Lie.tangentAd (I := I) (q y) Z) := by
    funext y
    change TauCeti.Lie.adjointContinuousLinearMap (I := I) (f y) Z =
      TauCeti.Lie.adjointContinuousLinearMap (I := I) (f x)
        (TauCeti.Lie.tangentAd (I := I) (q y) Z)
    rw [TauCeti.Lie.tangentAd_apply, ← ContinuousLinearMap.comp_apply,
      ← TauCeti.Lie.adjointContinuousLinearMap_mul, mul_inv_cancel_left]
  have hinner_diff : MDifferentiableAt I' 𝓘(ℝ, E)
      (fun y ↦ show E from TauCeti.Lie.tangentAd (I := I) (q y) Z) x :=
    ((TauCeti.Lie.contMDiff_tangentAd_apply_const (I := I) (G := G) Z).comp hq).mdifferentiable
      (by simp) x
  have hG_diff : MDifferentiableAt I 𝓘(ℝ, E)
      (fun h : G ↦ show E from TauCeti.Lie.tangentAd (I := I) h Z) 1 :=
    (TauCeti.Lie.contMDiff_tangentAd_apply_const (I := I) (G := G) Z).mdifferentiable (by simp) 1
  have hcomp_apply :
      mvfderiv I' (fun y ↦ show E from TauCeti.Lie.tangentAd (I := I) (q y) Z) x v =
        mvfderiv I (fun h : G ↦ show E from TauCeti.Lie.tangentAd (I := I) h Z)
          1 (mfderiv I' I q x v) :=
    mvfderiv_comp_apply_of_eq x hG_diff (hq.mdifferentiable (by simp) x) (by simp [q]) v
  have hq_deriv : mfderiv I' I q x v = (pullbackMaurerCartan f hf).1 x ![v] := by
    rw [pullbackMaurerCartan_apply]
    exact mfderiv_comp_apply x mdifferentiableAt_mul_left (hf.mdifferentiable (by simp) x) v
  have hmv := TauCeti.Lie.mvfderiv_tangentAd_apply_one (I := I) (G := G)
    ((pullbackMaurerCartan f hf).1 x ![v]) Z
  dsimp only at hmv
  calc mvfderiv I' (fun y ↦ (show E →L[ℝ] E from
        TauCeti.Lie.adjointContinuousLinearMap (I := I) (f y)) (Z : E)) x v
      = L₀ (mvfderiv I' (fun y ↦ show E from TauCeti.Lie.tangentAd (I := I) (q y) Z) x v) := by
        rw [hfac, ContinuousLinearMap.mvfderiv_comp_apply L₀ hinner_diff v]
    _ = L₀ (mvfderiv I (fun h : G ↦ show E from TauCeti.Lie.tangentAd (I := I) h Z)
          1 (mfderiv I' I q x v)) := congrArg L₀ hcomp_apply
    _ = L₀ (mvfderiv I (fun h : G ↦ show E from TauCeti.Lie.tangentAd (I := I) h Z)
          1 ((pullbackMaurerCartan f hf).1 x ![v])) :=
        congrArg (fun ξ ↦ L₀ (mvfderiv I
          (fun h : G ↦ show E from TauCeti.Lie.tangentAd (I := I) h Z) 1 ξ)) hq_deriv
    _ = L₀ (show E from LieAlgebra.ad ℝ (GroupLieAlgebra I G)
          ((pullbackMaurerCartan f hf).1 x ![v]) Z) := congrArg L₀ hmv
    _ = show E from TauCeti.Lie.adjointContinuousLinearMap (I := I) (f x)
          ⁅(pullbackMaurerCartan f hf).1 x ![v], Z⁆ := by
        rw [LieAlgebra.ad_apply]
        rfl

/-- Exterior derivative of `Ad_f φ` for an arbitrary smooth map `f : M → G`. -/
theorem mextDeriv_adjointMapForm_apply (f : M → G) (hf : ContMDiff I' I ∞ f)
    (φ : TauCeti.SmoothForm I' M (GroupLieAlgebra I G) 1) (x : M) (v w : TangentSpace I' x) :
    TauCeti.mextDeriv (adjointMapForm f hf φ).1 x ![v, w] =
      ⁅TauCeti.Lie.adjointContinuousLinearMap (I := I) (f x)
          ((pullbackMaurerCartan f hf).1 x ![v]),
        TauCeti.Lie.adjointContinuousLinearMap (I := I) (f x) (φ.1 x ![w])⁆ -
      ⁅TauCeti.Lie.adjointContinuousLinearMap (I := I) (f x)
          ((pullbackMaurerCartan f hf).1 x ![w]),
        TauCeti.Lie.adjointContinuousLinearMap (I := I) (f x) (φ.1 x ![v])⁆ +
      TauCeti.Lie.adjointContinuousLinearMap (I := I) (f x) (TauCeti.mextDeriv φ.1 x ![v, w]) := by
  let z₀ : E' := extChartAt I' x x
  let A_E : E' → (E →L[ℝ] E) := fun z ↦
    TauCeti.Lie.adjointContinuousLinearMap (I := I) (f ((extChartAt I' x).symm z))
  let A : E' → (GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G) :=
    fun z ↦ modelEndToLieEnd (I := I) (G := G) (A_E z)
  let η : E' → (E' [⋀^Fin 1]→L[ℝ] GroupLieAlgebra I G) := TauCeti.RoughForm.inChartAt φ.1 x
  let Φ : (GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G) →L[ℝ]
      (E' [⋀^Fin 1]→L[ℝ] GroupLieAlgebra I G) →L[ℝ] (E' [⋀^Fin 1]→L[ℝ] GroupLieAlgebra I G) :=
    ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E'
      (GroupLieAlgebra I G) (GroupLieAlgebra I G) (Fin 1)
  have hchart :
      TauCeti.RoughForm.inChartAt (adjointMapForm f hf φ).1 x = fun z ↦ Φ (A z) (η z) := by
    ext z u
    simp only [TauCeti.RoughForm.inChartAt_apply, adjointMapForm_apply, Φ,
      ContinuousLinearMap.compContinuousAlternatingMapCLM_apply_apply,
      ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply, A, A_E, η]
    rfl
  have hA_E : ContDiffWithinAt ℝ ∞ A_E (range I') z₀ :=
    contDiffWithinAt_adjoint_chart f hf x
  have hAE_diff : DifferentiableWithinAt ℝ A_E (range I') z₀ :=
    hA_E.differentiableWithinAt (by simp)
  have hA_diff : DifferentiableWithinAt ℝ A (range I') z₀ :=
    (((modelEndToLieEnd (I := I) (G := G)).contDiff (n := ∞)).comp_contDiffWithinAt hA_E
      |>.differentiableWithinAt (by simp))
  have hη_diff : DifferentiableWithinAt ℝ η (range I') z₀ := by
    simpa [η, z₀] using (φ.isSmoothForm.contDiffWithinAt_inChartAt_self x).differentiableWithinAt
      (by simp)
  have hprod : HasFDerivWithinAt (fun z ↦ Φ (A z) (η z))
      ((Φ (A z₀)).comp (fderivWithin ℝ η (range I') z₀) +
        ((Φ.comp (fderivWithin ℝ A (range I') z₀)).flip (η z₀)))
      (range I') z₀ :=
    (Φ.hasFDerivAt.comp_hasFDerivWithinAt z₀ hA_diff.hasFDerivWithinAt).clm_apply
      hη_diff.hasFDerivWithinAt
  have hfderiv : fderivWithin ℝ (fun z ↦ Φ (A z) (η z)) (range I') z₀ =
      (Φ (A z₀)).comp (fderivWithin ℝ η (range I') z₀) +
        ((Φ.comp (fderivWithin ℝ A (range I') z₀)).flip (η z₀)) :=
    hprod.fderivWithin I'.uniqueDiffWithinAt_image
  let v' : E' := v
  let w' : E' := w
  let φx : E' [⋀^Fin 1]→L[ℝ] GroupLieAlgebra I G := φ.1 x
  rw [TauCeti.mextDeriv_def, hchart, extDerivWithin]
  change (ContinuousAlternatingMap.alternatizeUncurryFin
      (fderivWithin ℝ (fun z ↦ Φ (A z) (η z)) (range I') z₀)) ![v', w'] = _
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply_pair, hfderiv]
  have hAz₀ : A z₀ = TauCeti.Lie.adjointContinuousLinearMap (I := I) (f x) := by
    simp [A, A_E, z₀, modelEndToLieEnd_adj]
  have hηz₀ : η z₀ = φx := by
    simpa [η, z₀] using TauCeti.RoughForm.inChartAt_extChartAt_self φ.1 x
  have hfderivA : fderivWithin ℝ A (range I') z₀ =
      (modelEndToLieEnd (I := I) (G := G)).comp (fderivWithin ℝ A_E (range I') z₀) :=
    ((modelEndToLieEnd (I := I) (G := G)).hasFDerivAt.comp_hasFDerivWithinAt z₀
      hAE_diff.hasFDerivWithinAt).fderivWithin I'.uniqueDiffWithinAt_image
  have hF_mdiff : MDifferentiableAt I' 𝓘(ℝ, E →L[ℝ] E)
      (fun y ↦ show E →L[ℝ] E from TauCeti.Lie.adjointContinuousLinearMap (I := I) (f y)) x :=
    ((TauCeti.Lie.contMDiff_adjointContinuousLinearMap (I := I) (G := G)).comp
      hf).mdifferentiable (by simp) x
  have hDA (u : TangentSpace I' x) (Z : GroupLieAlgebra I G) :
      (fderivWithin ℝ A (range I') z₀ u) Z =
        TauCeti.Lie.adjointContinuousLinearMap (I := I) (f x)
          ⁅(pullbackMaurerCartan f hf).1 x ![u], Z⁆ := by
    have hcompA : fderivWithin ℝ A (range I') z₀ u =
        modelEndToLieEnd (I := I) (G := G) (fderivWithin ℝ A_E (range I') z₀ u) := by
      rw [hfderivA]
      rfl
    rw [hcompA]
    change ((fderivWithin ℝ A_E (range I') z₀ u) (Z : E) : GroupLieAlgebra I G) = _
    have h1 : fderivWithin ℝ A_E (range I') z₀ u =
        mvfderiv I' (fun y ↦ show E →L[ℝ] E from
          TauCeti.Lie.adjointContinuousLinearMap (I := I) (f y)) x u := by
      have hsymm_d : MDifferentiableWithinAt 𝓘(ℝ, E') I' (extChartAt I' x).symm (range I') z₀ :=
        mdifferentiableWithinAt_extChartAt_symm (mem_extChartAt_target x)
      have hcomp := mvfderivWithin_comp_of_eq (u := univ)
        (hg := hF_mdiff.mdifferentiableWithinAt) (hf := hsymm_d)
        (fun _ _ ↦ mem_univ _)
        (I'.uniqueDiffOn.uniqueDiffWithinAt (mem_range_self _)).uniqueMDiffWithinAt
        (extChartAt_to_inv x)
      have hAE : A_E = (fun y ↦ show E →L[ℝ] E from
          TauCeti.Lie.adjointContinuousLinearMap (I := I) (f y)) ∘ (extChartAt I' x).symm := rfl
      let u_t : TangentSpace 𝓘(ℝ, E') z₀ := (u : E')
      have hm := congrArg (fun L : TangentSpace 𝓘(ℝ, E') z₀ →L[ℝ] (E →L[ℝ] E) ↦ L u_t) hcomp
      rw [← hAE, mvfderivWithin_eq_fderivWithin, mvfderivWithin_univ] at hm
      simp only [ContinuousLinearMap.comp_apply, z₀, mfderivWithin_range_extChartAt_symm] at hm
      exact hm
    rw [h1, ← TauCeti.mvfderiv_clm_apply_const hF_mdiff (Z : E) u]
    exact mvfderiv_adjointContinuousLinearMap_comp_apply f hf Z x u
  have h1w : (fun _ : Fin 1 ↦ w') = ![w'] := funext fun i ↦ by fin_cases i; rfl
  have h1v : (fun _ : Fin 1 ↦ v') = ![v'] := funext fun i ↦ by fin_cases i; rfl
  have hdφ :
      (fderivWithin ℝ η (range I') z₀ v') ![w'] -
        (fderivWithin ℝ η (range I') z₀ w') ![v'] =
      TauCeti.mextDeriv φ.1 x ![v, w] := by
    symm
    rw [TauCeti.mextDeriv_def, extDerivWithin]
    change (ContinuousAlternatingMap.alternatizeUncurryFin
        (fderivWithin ℝ η (range I') z₀)) ![v', w'] = _
    rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply_pair, h1w, h1v]
  have hA_vw : (fderivWithin ℝ A (range I') z₀ v') (φx ![w']) =
      ⁅TauCeti.Lie.adjointContinuousLinearMap (I := I) (f x)
          ((pullbackMaurerCartan f hf).1 x ![v]),
        TauCeti.Lie.adjointContinuousLinearMap (I := I) (f x) (φ.1 x ![w])⁆ := by
    change (fderivWithin ℝ A (range I') z₀ v) (φ.1 x ![w]) = _
    rw [hDA v (φ.1 x ![w]), TauCeti.Lie.adjointContinuousLinearMap_lie]
  have hA_wv : (fderivWithin ℝ A (range I') z₀ w') (φx ![v']) =
      ⁅TauCeti.Lie.adjointContinuousLinearMap (I := I) (f x)
          ((pullbackMaurerCartan f hf).1 x ![w]),
        TauCeti.Lie.adjointContinuousLinearMap (I := I) (f x) (φ.1 x ![v])⁆ := by
    change (fderivWithin ℝ A (range I') z₀ w) (φ.1 x ![v]) = _
    rw [hDA w (φ.1 x ![v]), TauCeti.Lie.adjointContinuousLinearMap_lie]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, Φ,
    ContinuousLinearMap.compContinuousAlternatingMapCLM_apply_apply, hAz₀, hηz₀]
  simp only [ContinuousAlternatingMap.add_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply]
  rw [h1w, h1v, hA_vw, hA_wv]
  calc (TauCeti.Lie.adjointContinuousLinearMap (I := I) (f x)
          ((fderivWithin ℝ η (range I') z₀ v') ![w']) +
        ⁅TauCeti.Lie.adjointContinuousLinearMap (I := I) (f x)
            ((pullbackMaurerCartan f hf).1 x ![v]),
          TauCeti.Lie.adjointContinuousLinearMap (I := I) (f x) (φ.1 x ![w])⁆) -
      (TauCeti.Lie.adjointContinuousLinearMap (I := I) (f x)
          ((fderivWithin ℝ η (range I') z₀ w') ![v']) +
        ⁅TauCeti.Lie.adjointContinuousLinearMap (I := I) (f x)
            ((pullbackMaurerCartan f hf).1 x ![w]),
          TauCeti.Lie.adjointContinuousLinearMap (I := I) (f x) (φ.1 x ![v])⁆)
      = ⁅TauCeti.Lie.adjointContinuousLinearMap (I := I) (f x)
            ((pullbackMaurerCartan f hf).1 x ![v]),
          TauCeti.Lie.adjointContinuousLinearMap (I := I) (f x) (φ.1 x ![w])⁆ -
        ⁅TauCeti.Lie.adjointContinuousLinearMap (I := I) (f x)
            ((pullbackMaurerCartan f hf).1 x ![w]),
          TauCeti.Lie.adjointContinuousLinearMap (I := I) (f x) (φ.1 x ![v])⁆ +
        (TauCeti.Lie.adjointContinuousLinearMap (I := I) (f x)
            ((fderivWithin ℝ η (range I') z₀ v') ![w']) -
          TauCeti.Lie.adjointContinuousLinearMap (I := I) (f x)
            ((fderivWithin ℝ η (range I') z₀ w') ![v'])) := by
        abel
    _ = _ := by
        rw [← map_sub, hdφ]

/-- Exterior derivative of `Ad_{g⁻¹} φ`:
`d(Ad_{g⁻¹} φ) = -[g^* θ_G ∧ Ad_{g⁻¹} φ] + Ad_{g⁻¹}(dφ)`. -/
theorem mextDerivₗ_adjointMapForm_inv (g : M → G) (hg : ContMDiff I' I ∞ g)
    (φ : TauCeti.SmoothForm I' M (GroupLieAlgebra I G) 1) :
    TauCeti.mextDerivₗ I' 1
        (adjointMapForm (fun x ↦ (g x)⁻¹) ((contMDiff_inv I ∞).comp hg) φ) =
      -TauCeti.SmoothForm.wedgeWith (lieContinuousBilin I G) (pullbackMaurerCartan g hg)
          (adjointMapForm (fun x ↦ (g x)⁻¹) ((contMDiff_inv I ∞).comp hg) φ) +
        adjointMapForm (fun x ↦ (g x)⁻¹) ((contMDiff_inv I ∞).comp hg)
          (TauCeti.mextDerivₗ I' 1 φ) := by
  refine TauCeti.SmoothBundleForm.ext fun x u ↦ ?_
  have hu : u = ![u 0, u 1] := (FinVec.etaExpand_eq u).symm
  rw [hu]
  simp only [TauCeti.mextDerivₗ_apply, Submodule.coe_add, Submodule.coe_neg, Pi.add_apply,
    Pi.neg_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
    TauCeti.SmoothForm.wedgeWith_apply_one_one, lieContinuousBilin_apply, adjointMapForm_apply]
  rw [mextDeriv_adjointMapForm_apply (fun x ↦ (g x)⁻¹) ((contMDiff_inv I ∞).comp hg) φ x]
  have hinv_pt (z : TangentSpace I' x) :
      TauCeti.Lie.adjointContinuousLinearMap (I := I) (g x)⁻¹
          ((pullbackMaurerCartan (fun y ↦ (g y)⁻¹) ((contMDiff_inv I ∞).comp hg)).1 x ![z]) =
        -((pullbackMaurerCartan g hg).1 x ![z]) := by
    have h := congrArg (fun ψ : TauCeti.SmoothForm I' M (GroupLieAlgebra I G) 1 ↦
      TauCeti.Lie.adjointContinuousLinearMap (I := I) (g x)⁻¹ (ψ.1 x ![z]))
      (pullbackMaurerCartan_inv g hg)
    simp only [Submodule.coe_neg, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
      adjointMapForm_apply, ← ContinuousLinearMap.comp_apply,
      ← TauCeti.Lie.adjointContinuousLinearMap_mul, inv_mul_cancel,
      TauCeti.Lie.adjointContinuousLinearMap_one, ContinuousLinearMap.id_apply, map_neg] at h
    exact h
  rw [hinv_pt (u 0), hinv_pt (u 1), neg_lie, neg_lie]
  abel

/-- Curvature of `Ad_{g⁻¹} φ`:
`F(Ad_{g⁻¹} φ) = -[g^* θ_G ∧ Ad_{g⁻¹} φ] + Ad_{g⁻¹} F(φ)`. -/
theorem maurerCartanCurvature_adjointMapForm_inv (g : M → G) (hg : ContMDiff I' I ∞ g)
    (φ : TauCeti.SmoothForm I' M (GroupLieAlgebra I G) 1) :
    maurerCartanCurvature I G
        (adjointMapForm (fun x ↦ (g x)⁻¹) ((contMDiff_inv I ∞).comp hg) φ) =
      -TauCeti.SmoothForm.wedgeWith (lieContinuousBilin I G) (pullbackMaurerCartan g hg)
          (adjointMapForm (fun x ↦ (g x)⁻¹) ((contMDiff_inv I ∞).comp hg) φ) +
        adjointMapForm (fun x ↦ (g x)⁻¹) ((contMDiff_inv I ∞).comp hg)
          (maurerCartanCurvature I G φ) := by
  rw [maurerCartanCurvature_def, mextDerivₗ_adjointMapForm_inv g hg φ, maurerCartanCurvature_def,
    adjointMapForm_add, adjointMapForm_smul, adjointMapForm_wedgeWith_lieContinuousBilin]
  abel

/-- **Curvature identity for minimal coupling**:
`F(g^* θ_G + Ad_{g⁻¹} φ) = Ad_{g⁻¹} F(φ)`. -/
theorem maurerCartanCurvature_gaugeCouple (g : M → G) (hg : ContMDiff I' I ∞ g)
    (φ : TauCeti.SmoothForm I' M (GroupLieAlgebra I G) 1) :
    maurerCartanCurvature I G (gaugeCouple g hg φ) =
      adjointMapForm (fun x ↦ (g x)⁻¹) ((contMDiff_inv I ∞).comp hg)
        (maurerCartanCurvature I G φ) := by
  let j := pullbackMaurerCartan g hg
  let φ' := adjointMapForm (fun x ↦ (g x)⁻¹) ((contMDiff_inv I ∞).comp hg) φ
  have hsymm :
      TauCeti.SmoothForm.wedgeWith (lieContinuousBilin I G) φ' j =
        TauCeti.SmoothForm.wedgeWith (lieContinuousBilin I G) j φ' := by
    refine TauCeti.SmoothBundleForm.ext fun x u ↦ ?_
    have hu : u = ![u 0, u 1] := (FinVec.etaExpand_eq u).symm
    rw [hu, TauCeti.SmoothForm.wedgeWith_apply_one_one,
      TauCeti.SmoothForm.wedgeWith_apply_one_one]
    simp only [lieContinuousBilin_apply]
    rw [← lie_skew (j.1 x ![u 1]) (φ'.1 x ![u 0]),
      ← lie_skew (j.1 x ![u 0]) (φ'.1 x ![u 1])]
    abel
  rw [gaugeCouple_def]
  change maurerCartanCurvature I G (j + φ') =
    adjointMapForm (fun x ↦ (g x)⁻¹) ((contMDiff_inv I ∞).comp hg)
      (maurerCartanCurvature I G φ)
  rw [maurerCartanCurvature_def, map_add, map_add, map_add, LinearMap.add_apply,
    LinearMap.add_apply, hsymm, smul_add, smul_add, smul_add]
  have hflat : TauCeti.mextDerivₗ I' 1 j +
      (1 / 2 : ℝ) • TauCeti.SmoothForm.wedgeWith (lieContinuousBilin I G) j j = 0 := by
    rw [← maurerCartanCurvature_def]
    exact maurerCartanCurvature_pullbackMaurerCartan g hg
  have hcross : (1 / 2 : ℝ) • TauCeti.SmoothForm.wedgeWith (lieContinuousBilin I G) j φ' +
      (1 / 2 : ℝ) • TauCeti.SmoothForm.wedgeWith (lieContinuousBilin I G) j φ' =
      TauCeti.SmoothForm.wedgeWith (lieContinuousBilin I G) j φ' := by
    rw [← add_smul]
    norm_num
  have hφ' : TauCeti.mextDerivₗ I' 1 φ' +
      (1 / 2 : ℝ) • TauCeti.SmoothForm.wedgeWith (lieContinuousBilin I G) φ' φ' =
      maurerCartanCurvature I G φ' := (maurerCartanCurvature_def φ').symm
  calc TauCeti.mextDerivₗ I' 1 j + TauCeti.mextDerivₗ I' 1 φ' +
        ((1 / 2 : ℝ) • TauCeti.SmoothForm.wedgeWith (lieContinuousBilin I G) j j +
          (1 / 2 : ℝ) • TauCeti.SmoothForm.wedgeWith (lieContinuousBilin I G) j φ' +
          ((1 / 2 : ℝ) • TauCeti.SmoothForm.wedgeWith (lieContinuousBilin I G) j φ' +
            (1 / 2 : ℝ) • TauCeti.SmoothForm.wedgeWith (lieContinuousBilin I G) φ' φ'))
      = (TauCeti.mextDerivₗ I' 1 j +
            (1 / 2 : ℝ) • TauCeti.SmoothForm.wedgeWith (lieContinuousBilin I G) j j) +
          ((1 / 2 : ℝ) • TauCeti.SmoothForm.wedgeWith (lieContinuousBilin I G) j φ' +
            (1 / 2 : ℝ) • TauCeti.SmoothForm.wedgeWith (lieContinuousBilin I G) j φ') +
          (TauCeti.mextDerivₗ I' 1 φ' +
            (1 / 2 : ℝ) • TauCeti.SmoothForm.wedgeWith (lieContinuousBilin I G) φ' φ') := by
        abel
    _ = 0 + TauCeti.SmoothForm.wedgeWith (lieContinuousBilin I G) j φ' +
          maurerCartanCurvature I G φ' := by
        rw [hflat, hcross, hφ']
    _ = adjointMapForm (fun x ↦ (g x)⁻¹) ((contMDiff_inv I ∞).comp hg)
          (maurerCartanCurvature I G φ) := by
        rw [zero_add, maurerCartanCurvature_adjointMapForm_inv g hg φ]
        abel

end GaugeCoupling

end GeneralGroup

/-! ### 7. Concrete Non-Abelian Witness on `GL(2, ℝ)` -/

section ConcreteWitness

open scoped Matrix Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

private def glTwoE01 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 1 1

private def glTwoE10 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 1 0 1

/-- The Lie bracket on `GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ`
is non-abelian: `[E₀₁, E₁₀] ≠ 0`. -/
theorem glTwo_groupLieAlgebra_bracket_ne_zero :
    ∃ X Y : GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ,
      ⁅X, Y⁆ ≠ 0 := by
  let X : GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
    glTwoE01
  let Y : GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
    glTwoE10
  refine ⟨X, Y, fun h ↦ ?_⟩
  have hbr : (show Matrix (Fin 2) (Fin 2) ℝ from LieAlgebra.ad ℝ
      (GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ) X Y) =
      glTwoE01 * glTwoE10 - glTwoE10 * glTwoE01 :=
    TauCeti.Lie.groupLieAlgebra_units_ad_apply (R := Matrix (Fin 2) (Fin 2) ℝ) glTwoE01 glTwoE10
  have h00 : (show Matrix (Fin 2) (Fin 2) ℝ from LieAlgebra.ad ℝ
      (GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ) X Y) 0 0 =
      0 := by
    have hZ : LieAlgebra.ad ℝ
        (GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ) X Y = 0 := by
      rw [LieAlgebra.ad_apply]
      exact h
    rw [hZ]
    rfl
  rw [hbr] at h00
  simp [glTwoE01, glTwoE10, Matrix.mul_apply, Matrix.single] at h00

/-- On `GL(2, ℝ)`, the Maurer--Cartan form is not closed (`dθ ≠ 0`) even though its curvature
`dθ + (1/2)[θ ∧ θ]` vanishes identically. -/
theorem glTwo_maurerCartanForm_nonclosed_and_flat :
    (∃ (v w : GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ),
      TauCeti.mextDeriv
        (maurerCartanForm 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ).1 1
        ![v, w] ≠ 0) ∧
    maurerCartanCurvature 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ
      (maurerCartanForm 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ) = 0 := by
  refine ⟨?_, maurerCartanCurvature_maurerCartanForm⟩
  obtain ⟨X, Y, hXY⟩ := glTwo_groupLieAlgebra_bracket_ne_zero
  refine ⟨X, Y, fun hd ↦ hXY ?_⟩
  have h0 : (maurerCartanCurvature 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix (Fin 2) (Fin 2) ℝ)ˣ (maurerCartanForm 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
        (Matrix (Fin 2) (Fin 2) ℝ)ˣ)).1 1 ![X, Y] = 0 := by
    rw [maurerCartanCurvature_maurerCartanForm]
    rfl
  rw [maurerCartanCurvature_apply, hd, zero_add, maurerCartanForm_one, maurerCartanForm_one] at h0
  exact h0

private def glTwoShear (t : ℝ) : (Matrix (Fin 2) (Fin 2) ℝ)ˣ where
  val := 1 + t • glTwoE01
  inv := 1 - t • glTwoE01
  val_inv := by
    have hsq : glTwoE01 * glTwoE01 = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [glTwoE01, Matrix.mul_apply, Matrix.single]
    simp [mul_sub, add_mul, hsq]
  inv_val := by
    have hsq : glTwoE01 * glTwoE01 = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [glTwoE01, Matrix.mul_apply, Matrix.single]
    simp [sub_mul, mul_add, hsq]

/-- Non-trivial gauge coupling witness on `ℝ × ℝ` with structure group `GL(2, ℝ)`:
there exist a non-constant smooth gauge map `g` and a non-flat `𝔤`-valued `1`-form `φ`
satisfying `maurerCartanCurvature_gaugeCouple` with nonzero curvature everywhere. -/
theorem exists_nonabelian_gaugeCouple_curvature_witness :
    ∃ (g : ℝ × ℝ → (Matrix (Fin 2) (Fin 2) ℝ)ˣ)
      (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) ∞ g)
      (φ : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)
        (GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ) 1),
      g (0, 0) ≠ g (1, 0) ∧
      maurerCartanCurvature 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ
        (gaugeCouple g hg φ) =
          adjointMapForm (fun p ↦ (g p)⁻¹) ((contMDiff_inv _ ∞).comp hg)
            (maurerCartanCurvature 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ φ) ∧
      (maurerCartanCurvature 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ φ).1
        (0, 0) ![(1, 0), (0, 1)] ≠ 0 ∧
      (maurerCartanCurvature 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ
        (gaugeCouple g hg φ)).1 (1, 0) ![(1, 0), (0, 1)] ≠ 0 := by
  let g : ℝ × ℝ → (Matrix (Fin 2) (Fin 2) ℝ)ˣ := fun p ↦ glTwoShear p.1
  have hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) ∞ g := by
    refine ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val ?_
    have hval : (Units.val : (Matrix (Fin 2) (Fin 2) ℝ)ˣ → Matrix (Fin 2) (Fin 2) ℝ) ∘ g =
        fun p : ℝ × ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) + p.1 • glTwoE01 := rfl
    rw [hval]
    exact (contDiff_const.add (contDiff_fst.smul contDiff_const)).contMDiff
  obtain ⟨X, Y, hXY⟩ := glTwo_groupLieAlgebra_bracket_ne_zero
  let L : (ℝ × ℝ) →L[ℝ]
      GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight X + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Y
  let A : (ℝ × ℝ) [⋀^Fin 1]→L[ℝ]
      GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ)
      (GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ) 0 L
  let φ : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)
      (GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ) 1 :=
    TauCeti.SmoothForm.const A
  have hφ_eval (p : ℝ × ℝ) (u : ℝ × ℝ) : φ.1 p ![u] = L u := by
    simp [φ, TauCeti.SmoothForm.const_apply, A]
    rfl
  have hdφ : TauCeti.mextDeriv φ.1 = 0 :=
    (TauCeti.SmoothForm.isClosed_def _).mp (TauCeti.SmoothForm.isClosed_const A)
  let v₀ : TangentSpace 𝓘(ℝ, ℝ × ℝ) ((0 : ℝ), (0 : ℝ)) := ((1 : ℝ), (0 : ℝ))
  let w₀ : TangentSpace 𝓘(ℝ, ℝ × ℝ) ((0 : ℝ), (0 : ℝ)) := ((0 : ℝ), (1 : ℝ))
  let v₁ : TangentSpace 𝓘(ℝ, ℝ × ℝ) ((1 : ℝ), (0 : ℝ)) := ((1 : ℝ), (0 : ℝ))
  let w₁ : TangentSpace 𝓘(ℝ, ℝ × ℝ) ((1 : ℝ), (0 : ℝ)) := ((0 : ℝ), (1 : ℝ))
  have hcurv : (maurerCartanCurvature 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix (Fin 2) (Fin 2) ℝ)ˣ φ).1 ((0 : ℝ), (0 : ℝ)) ![v₀, w₀] = ⁅X, Y⁆ := by
    rw [maurerCartanCurvature_apply, hdφ, Pi.zero_apply, ContinuousAlternatingMap.coe_zero,
      Pi.zero_apply, zero_add, hφ_eval, hφ_eval]
    simp [L]
  have hcurv1 : (maurerCartanCurvature 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix (Fin 2) (Fin 2) ℝ)ˣ φ).1 ((1 : ℝ), (0 : ℝ)) ![v₁, w₁] = ⁅X, Y⁆ := by
    rw [maurerCartanCurvature_apply, hdφ, Pi.zero_apply, ContinuousAlternatingMap.coe_zero,
      Pi.zero_apply, zero_add, hφ_eval, hφ_eval]
    simp [L]
  refine ⟨g, hg, φ, ?_, maurerCartanCurvature_gaugeCouple g hg φ, ?_, ?_⟩
  · intro heq
    have hv := congrArg
      (fun u : (Matrix (Fin 2) (Fin 2) ℝ)ˣ ↦ (u : Matrix (Fin 2) (Fin 2) ℝ) 0 1) heq
    simp [g, glTwoShear, glTwoE01, Matrix.single] at hv
  · change (maurerCartanCurvature 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix (Fin 2) (Fin 2) ℝ)ˣ φ).1 ((0 : ℝ), (0 : ℝ)) ![v₀, w₀] ≠ 0
    exact hcurv ▸ hXY
  · change (maurerCartanCurvature 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ
      (gaugeCouple g hg φ)).1 ((1 : ℝ), (0 : ℝ)) ![v₁, w₁] ≠ 0
    rw [maurerCartanCurvature_gaugeCouple, adjointMapForm_apply, hcurv1]
    intro hzero
    apply hXY
    have h2 := congrArg (TauCeti.Lie.adjointContinuousLinearMap
      (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)) (g ((1 : ℝ), (0 : ℝ)))) hzero
    rw [← ContinuousLinearMap.comp_apply, ← TauCeti.Lie.adjointContinuousLinearMap_mul,
      mul_inv_cancel, TauCeti.Lie.adjointContinuousLinearMap_one, ContinuousLinearMap.id_apply,
      map_zero] at h2
    exact h2

end ConcreteWitness

end GroupLieAlgebra
