module

public import PaperLib.Geometry.Contact.KahlerCone
public import PaperLib.Geometry.Contact.SasakianCurvature
public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.TensionField
public import PaperLib.Geometry.Riemannian.SecondFundamentalForm
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic
public import TauCeti.Geometry.Symplectic.Lagrangian.Manifold

import PaperLib.Geometry.Riemannian.BiharmonicMap
import PaperLib.Geometry.Riemannian.SubmanifoldGeometry
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Legendrian Immersions, Lagrangian Cones, Normal-Bundle Identities, and Sasaki Space Forms

Intrinsic Riemannian and contact geometry of Legendrian immersions into almost contact metric and
Sasakian manifolds:

1. **Legendrian maps and immersions**: `IsLegendrianMap` (`φ^* η = 0`), `IsLegendrianImmersion`
   (`C^r` immersion `M^m → N^{2m+1}`), and contact-metric isotropy `⟪dφ u, S.φ (dφ v)⟫ = 0`.
2. **Legendrian ↔ Lagrangian cone correspondence**: orthogonal splittings of `(dφ(T_x M))ᗮ` and
   `T_{φ x} N`, and the Legendrian–Lagrangian cone equivalence
   (`isLegendrianImmersion_iff_isLagrangianImmersion_coneMap`,
   `AlmostContactMetricStructure.IsSasakian.isLegendrianImmersion_iff_isLagrangian_coneMap`).
3. **Second fundamental form, tension field, and Weingarten symmetry**: `η(II_φ) = 0`,
   `η(τ(φ)) = 0`, normal-to-tangent `φ`-correspondence, canonical `J_τ`, and
   `⟪φ(B(u, v)), dφ w⟫ = ⟪φ(B(u, w)), dφ v⟫`.
4. **Sasaki space forms and `[Nontrivial]` witnesses**: `IsSasakiSpaceForm`, `φ`-sectional curvature
   `c`, `(stdSphereSasakianStructure n).IsSasakiSpaceForm 1`, and equator vs. Hopf immersions
   `ℝ → S³`.

## Main declarations (in `TauCeti.Manifold`)

- `IsLegendrianMap`, `isLegendrianMap_iff`, `IsLegendrianMap.inner_ξ_eq_zero`,
  `IsLegendrianImmersion`, `isLegendrianImmersion_iff`,
  `IsLegendrianMap.inner_mfderiv_φ_mfderiv_eq_zero`, `AlmostContactMetricStructure.etaSmoothForm`.
- `isLegendrianMap_iff_isIsotropicMap_coneMap`,
  `isLegendrianImmersion_iff_isLagrangianImmersion_coneMap`,
  `AlmostContactMetricStructure.IsSasakian.isLegendrianImmersion_iff_isLagrangian_coneMap`,
  `IsLegendrianImmersion.φ_mem_range_mfderiv_of_mem_orthogonal_of_η_eq_zero`,
  `IsLegendrianImmersion.normalSpace_eq_sup_span_ξ`,
  `IsLegendrianImmersion.tangentSpace_eq_sup_sup_span_ξ`.
- `η_manifoldSecondFundamentalForm_eq_zero`, `η_mapSecondFundamentalForm_eq_zero`,
  `inner_mapSecondFundamentalForm_ξ_eq_zero`, `η_tensionField_eq_zero`,
  `φ_tensionField_mem_range_mfderiv`, `legendrianMeanCurvatureDual`,
  `mfderiv_legendrianMeanCurvatureDual`, `inner_φ_manifoldSecondFundamentalForm_comm`,
  `inner_φ_mapSecondFundamentalForm_comm`.
- `AlmostContactMetricStructure.IsSasakiSpaceForm`,
  `AlmostContactMetricStructure.isSasakiSpaceForm_iff`,
  `AlmostContactMetricStructure.IsSasakiSpaceForm.inner_curvatureTensor_φ_self`,
  `isSasakiSpaceForm_stdSphere`, `isLegendrianImmersion_stdSphere3_equator`,
  `not_isLegendrianImmersion_stdSphere3_hopf`.
-/

public section

open Bundle CovariantDerivative FiberBundle Function Manifold Metric Module Set VectorField
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### Section 1: Legendrian Maps and Immersions -/

section LegendrianDefinitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] (J : ModelWithCorners ℝ F G)
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- A map `φ : M → N` into `(N, S)` is a **Legendrian map** if `φ^* η = 0`. -/
@[expose] def IsLegendrianMap (S : AlmostContactMetricStructure J N) (φ : M → N) : Prop :=
  ∀ (x : M) (v : TangentSpace I x), S.η (φ x) (mfderiv I J φ x v) = 0

/-- A `C^r` map `φ : M^m → N^{2m+1}` into `(N, S)` is a **Legendrian immersion** if it is a `C^r`
immersion, satisfies `φ^* η = 0`, and has `dim N = 2 * dim M + 1`. -/
@[expose] def IsLegendrianImmersion (S : AlmostContactMetricStructure J N) (r : ℕ∞ω)
    (φ : M → N) : Prop :=
  IsImmersion I J r φ ∧ IsLegendrianMap I J S φ ∧
    Module.finrank ℝ F = 2 * Module.finrank ℝ E + 1

variable {I J}

/-- Pointwise characterization of `IsLegendrianMap`. -/
@[simp, grind =]
theorem isLegendrianMap_iff {S : AlmostContactMetricStructure J N} {φ : M → N} :
    IsLegendrianMap I J S φ ↔
      ∀ (x : M) (v : TangentSpace I x), S.η (φ x) (mfderiv I J φ x v) = 0 := Iff.rfl

/-- Unfolding characterization of `IsLegendrianImmersion`. -/
@[simp, grind =]
theorem isLegendrianImmersion_iff {S : AlmostContactMetricStructure J N} {r : ℕ∞ω} {φ : M → N} :
    IsLegendrianImmersion I J S r φ ↔
      IsImmersion I J r φ ∧ IsLegendrianMap I J S φ ∧
        Module.finrank ℝ F = 2 * Module.finrank ℝ E + 1 := Iff.rfl

/-- Along a Legendrian map, every pushed-forward tangent vector is orthogonal to `ξ`. -/
theorem IsLegendrianMap.inner_ξ_eq_zero {S : AlmostContactMetricStructure J N} {φ : M → N}
    (hφ : IsLegendrianMap I J S φ) (x : M) (v : TangentSpace I x) :
    inner ℝ (mfderiv I J φ x v) (S.ξ (φ x)) = 0 := by rw [S.inner_ξ_right, hφ x v]

/-- Along a Legendrian map, `S.φ` preserves inner products on pushed-forward tangent vectors. -/
theorem IsLegendrianMap.inner_φ_mfderiv_φ_mfderiv {S : AlmostContactMetricStructure J N}
    {φ : M → N} (hφ : IsLegendrianMap I J S φ) (x : M) (u v : TangentSpace I x) :
    inner ℝ (S.φ (φ x) (mfderiv I J φ x u)) (S.φ (φ x) (mfderiv I J φ x v)) =
      inner ℝ (mfderiv I J φ x u) (mfderiv I J φ x v) := by
  rw [S.inner_φ_φ', hφ x u, hφ x v, mul_zero, sub_zero]

/-- Along a Legendrian map, `φ²` acts as `-id` on pushed-forward tangent vectors. -/
theorem IsLegendrianMap.φ_φ_mfderiv {S : AlmostContactMetricStructure J N} {φ : M → N}
    (hφ : IsLegendrianMap I J S φ) (x : M) (u : TangentSpace I x) :
    S.φ (φ x) (S.φ (φ x) (mfderiv I J φ x u)) = -mfderiv I J φ x u := by
  rw [S.φ_apply_φ, hφ x u, zero_smul, add_zero]

/-- The Reeb vector `ξ` lies in the normal space `(range dφ_x)ᗮ` of a Legendrian map. -/
theorem IsLegendrianMap.ξ_mem_orthogonal_range_mfderiv {S : AlmostContactMetricStructure J N}
    {φ : M → N} (hφ : IsLegendrianMap I J S φ) (x : M) :
    S.ξ (φ x) ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ := by
  rw [Submodule.mem_orthogonal]; rintro _ ⟨v, rfl⟩; exact hφ.inner_ξ_eq_zero x v

/-- Every Legendrian immersion is a `C^r` immersion. -/
theorem IsLegendrianImmersion.isImmersion {S : AlmostContactMetricStructure J N} {r : ℕ∞ω}
    {φ : M → N} (hφ : IsLegendrianImmersion I J S r φ) : IsImmersion I J r φ := hφ.1

/-- Every Legendrian immersion is a Legendrian map. -/
theorem IsLegendrianImmersion.isLegendrianMap {S : AlmostContactMetricStructure J N} {r : ℕ∞ω}
    {φ : M → N} (hφ : IsLegendrianImmersion I J S r φ) : IsLegendrianMap I J S φ := hφ.2.1

/-- Dimension relation `dim N = 2 * dim M + 1` of a Legendrian immersion. -/
theorem IsLegendrianImmersion.finrank_eq {S : AlmostContactMetricStructure J N} {r : ℕ∞ω}
    {φ : M → N} (hφ : IsLegendrianImmersion I J S r φ) :
    Module.finrank ℝ F = 2 * Module.finrank ℝ E + 1 := hφ.2.2

/-- Monotonicity of `IsLegendrianImmersion` under lowering regularity `r' ≤ r`. -/
theorem IsLegendrianImmersion.of_le {S : AlmostContactMetricStructure J N} {r r' : ℕ∞ω}
    {φ : M → N} (hφ : IsLegendrianImmersion I J S r φ) (h : r' ≤ r) :
    IsLegendrianImmersion I J S r' φ := ⟨hφ.1.of_le h, hφ.2.1, hφ.2.2⟩

end LegendrianDefinitions

/-! ### Section 2: Bundled Smooth Contact `1`-Form `η` and Contact-Metric Isotropy -/

section EtaSmoothForm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

namespace AlmostContactMetricStructure

private theorem isSmoothForm_eta (S : AlmostContactMetricStructure J N) :
    IsSmoothForm J ∞ (fun y : N ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace J y) ℝ (0 : Fin 1)
        (S.η y).toContinuousLinearMap) := by
  refine isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mpr fun y v ↦ ?_
  have hext : CMDiffAt ∞ (T% (fun z ↦ (trivializationAt F (TangentSpace J) y).symm z (v 0) :
      Π z : N, TangentSpace J z)) y := by
    have h := FiberBundle.contMDiffAt_extend (I := J) (k := ∞) (V := TangentSpace J) (x := y)
      F (v 0)
    rwa [TauCeti.Manifold.extend_eq_trivializationAt_symm (I := J) (x := y) (v 0)] at h
  have hinner : ContMDiffAt J 𝓘(ℝ, ℝ) ∞
      (fun z ↦ inner ℝ ((trivializationAt F (TangentSpace J) y).symm z (v 0)) (S.ξ z)) y :=
    ContMDiffAt.inner_bundle (IB := J) (F := F) (E := fun z : N ↦ TangentSpace J z) (b := id)
      hext (S.contMDiff_ξ y)
  refine hinner.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt F (TangentSpace J) y).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' y)] with z hz
  change (S.η z).toContinuousLinearMap
      ((trivializationAt F (TangentSpace J) y).symmL ℝ z (v 0)) = _
  rw [(trivializationAt F (TangentSpace J) y).symmL_apply (R := ℝ) hz,
    LinearMap.coe_toContinuousLinearMap', S.inner_ξ_right]

/-- The contact `1`-form `η` of `S` bundled as a `TauCeti.SmoothForm J N ℝ 1`. -/
def etaSmoothForm (S : AlmostContactMetricStructure J N) : SmoothForm J N ℝ 1 :=
  ⟨fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace J y) ℝ (0 : Fin 1)
      (S.η y).toContinuousLinearMap,
    (isSmoothForm_eta S).mem_smoothBundleForms⟩

/-- Evaluation of `S.etaSmoothForm` on a `1`-tuple of tangent vectors. -/
@[simp, grind =]
theorem etaSmoothForm_apply (S : AlmostContactMetricStructure J N) (y : N)
    (v : Fin 1 → TangentSpace J y) :
    S.etaSmoothForm.1 y v = S.η y (v 0) := by rw [etaSmoothForm]; rfl

/-- The exterior derivative of `S.etaSmoothForm` agrees with `S.twoDEta` (in `TauCeti`'s
unnormalized Cartan convention `mextDeriv α (X, Y) = X(α Y) - Y(α X) - α([X, Y])`). -/
theorem mextDeriv_etaSmoothForm_eq_twoDEta (S : AlmostContactMetricStructure J N)
    {X Y : Π y : N, TangentSpace J y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (y : N) :
    mextDeriv S.etaSmoothForm.1 y ![X y, Y y] = S.twoDEta X Y y := by
  have : IsManifold J (minSmoothness ℝ 2) N := .of_le (n := ∞) (by simp)
  rw [SmoothForm.mextDeriv_apply_one (hX.contMDiffAt.mdifferentiableAt (by simp))
    (hY.contMDiffAt.mdifferentiableAt (by simp))]
  simp only [etaSmoothForm_apply, Matrix.cons_val_zero]; rfl

/-- On a contact metric manifold `(N, S)`, `mextDeriv S.etaSmoothForm.1 y ![u, v] = 2 ⟪u, φ v⟫`. -/
theorem IsContactMetric.mextDeriv_etaSmoothForm_eq [T2Space N]
    {S : AlmostContactMetricStructure J N} (hS : S.IsContactMetric)
    (y : N) (u v : TangentSpace J y) :
    mextDeriv S.etaSmoothForm.1 y ![u, v] = 2 * inner ℝ u (S.φ y v) := by
  obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ u
  obtain ⟨Y, hY, hYv⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ v
  rw [← hXu, ← hYv, S.mextDeriv_etaSmoothForm_eq_twoDEta hX hY y,
    (S.isContactMetric_iff_twoDEta.mp hS) hX hY y, fundamentalForm_def]

end AlmostContactMetricStructure

end EtaSmoothForm

section ContactMetricIsotropy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- **Legendrian isotropy vanishing lemma**: if `(N, S)` is contact metric and `φ : M → N` is a
`C²` Legendrian map, then `⟪dφ_x u, S.φ (φ x) (dφ_x v)⟫ = 0` for all `x, u, v`. -/
theorem IsLegendrianMap.inner_mfderiv_φ_mfderiv_eq_zero {S : AlmostContactMetricStructure J N}
    (hS : S.IsContactMetric) {φ : M → N} (hφ2 : ContMDiff I J 2 φ)
    (hLeg : IsLegendrianMap I J S φ) (x : M) (u v : TangentSpace I x) :
    inner ℝ (mfderiv I J φ x u) (S.φ (φ x) (mfderiv I J φ x v)) = 0 := by
  have hpull0 : TauCeti.mpullback I J φ S.etaSmoothForm.1 = 0 := by
    funext z; ext w
    rw [TauCeti.mpullback_apply, Pi.zero_apply, ContinuousAlternatingMap.coe_zero,
      AlmostContactMetricStructure.etaSmoothForm_apply]
    exact hLeg z (w 0)
  have hnat := TauCeti.mpullback_mextDeriv hφ2
    ((isSmoothBundleForm_def 1 S.etaSmoothForm.1).mpr
      (S.etaSmoothForm.contMDiff.of_le (by simp)))
  have h0 : TauCeti.mpullback I J φ (mextDeriv S.etaSmoothForm.1) x ![u, v] = 0 := by
    rw [hnat, hpull0, mextDeriv_zero]; rfl
  rw [TauCeti.mpullback_apply] at h0
  have hvec : (fun i : Fin 2 ↦ mfderiv I J φ x (![u, v] i)) =
      ![mfderiv I J φ x u, mfderiv I J φ x v] := by funext i; fin_cases i <;> rfl
  rw [hvec, hS.mextDeriv_etaSmoothForm_eq (φ x)] at h0; linarith

/-- Skew-adjoint form of Legendrian isotropy: `⟪S.φ (φ x) (dφ_x u), dφ_x v⟫ = 0`. -/
theorem IsLegendrianMap.inner_φ_mfderiv_mfderiv_eq_zero {S : AlmostContactMetricStructure J N}
    (hS : S.IsContactMetric) {φ : M → N} (hφ2 : ContMDiff I J 2 φ)
    (hLeg : IsLegendrianMap I J S φ) (x : M) (u v : TangentSpace I x) :
    inner ℝ (S.φ (φ x) (mfderiv I J φ x u)) (mfderiv I J φ x v) = 0 := by
  rw [S.inner_φ_left, hLeg.inner_mfderiv_φ_mfderiv_eq_zero hS hφ2 x u v, neg_zero]

/-- On a contact metric manifold, `S.φ` maps `range dφ_x` into `(range dφ_x)ᗮ`. -/
theorem IsLegendrianMap.φ_mfderiv_mem_orthogonal_range_mfderiv
    {S : AlmostContactMetricStructure J N} (hS : S.IsContactMetric) {φ : M → N}
    (hφ2 : ContMDiff I J 2 φ) (hLeg : IsLegendrianMap I J S φ) (x : M) (u : TangentSpace I x) :
    S.φ (φ x) (mfderiv I J φ x u) ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ := by
  rw [Submodule.mem_orthogonal]; rintro _ ⟨v, rfl⟩
  exact hLeg.inner_mfderiv_φ_mfderiv_eq_zero hS hφ2 x v u

end ContactMetricIsotropy

/-! ### Section 3: Orthogonal Splitting and Legendrian ↔ Lagrangian Cone Correspondence -/

section OrthogonalSplitting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- For a `C^r` (`2 ≤ r`) Legendrian immersion `φ : M^m → N^{2m+1}` into a contact metric manifold
`(N, S)`, the normal space splits orthogonally as `(range dφ_x)ᗮ = φ(range dφ_x) ⊔ ℝ · ξ`. -/
theorem IsLegendrianImmersion.normalSpace_eq_sup_span_ξ
    {S : AlmostContactMetricStructure J N} (hS : S.IsContactMetric)
    {r : ℕ∞ω} (hr : 2 ≤ r) {φ : M → N} (hφ : IsLegendrianImmersion I J S r φ) (x : M) :
    (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ =
      (LinearMap.range (mfderiv I J φ x).toLinearMap).map (S.φ (φ x)) ⊔
        Submodule.span ℝ {S.ξ (φ x)} := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  have hφ2 : ContMDiff I J 2 φ := hφ.isImmersion.contMDiff.of_le hr
  have hinj : Injective (mfderiv I J φ x) := hφ.isImmersion.mfderiv_injective hr0 x
  let T := LinearMap.range (mfderiv I J φ x).toLinearMap
  let φT := T.map (S.φ (φ x))
  let Lξ := Submodule.span ℝ {S.ξ (φ x)}
  have hle : φT ⊔ Lξ ≤ Tᗮ := by
    refine sup_le ?_ ?_
    · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      exact hφ.isLegendrianMap.φ_mfderiv_mem_orthogonal_range_mfderiv hS hφ2 x u
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hφ.isLegendrianMap.ξ_mem_orthogonal_range_mfderiv x
  have hdisj : Disjoint φT Lξ := by
    rw [Submodule.disjoint_def]; rintro w ⟨_, ⟨u, rfl⟩, rfl⟩ hwξ
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hwξ
    have hη := congrArg (S.η (φ x)) hc
    simp only [map_smul, S.η_ξ, smul_eq_mul, mul_one, S.η_φ] at hη
    rw [← hc, hη, zero_smul]
  have hT_dim : Module.finrank ℝ T = Module.finrank ℝ E := by
    rw [LinearMap.finrank_range_of_inj hinj, TauCeti.finrank_tangentSpace]
  have hφ_inj : InjOn (S.φ (φ x)) T := by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ huv
    have h2 := congrArg (S.φ (φ x)) huv
    simp only [ContinuousLinearMap.coe_coe] at h2 ⊢
    rw [hφ.isLegendrianMap.φ_φ_mfderiv x u, hφ.isLegendrianMap.φ_φ_mfderiv x v] at h2
    exact neg_injective h2
  have hφT_dim : Module.finrank ℝ φT = Module.finrank ℝ E := by
    have hker : LinearMap.ker ((S.φ (φ x)).domRestrict T) = ⊥ :=
      LinearMap.ker_eq_bot.mpr fun a b hab ↦ Subtype.ext (hφ_inj a.2 b.2 hab)
    have hrange : LinearMap.range ((S.φ (φ x)).domRestrict T) = φT := by
      ext w; simp [φT, Submodule.mem_map]
    rw [← hrange, LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hker), hT_dim]
  have hξ_ne : S.ξ (φ x) ≠ 0 := fun h0 ↦ by
    have := S.η_ξ (φ x); rw [h0, map_zero] at this; exact zero_ne_one this
  have hsup_dim : Module.finrank ℝ ↥(φT ⊔ Lξ) = Module.finrank ℝ E + 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq φT Lξ
    rw [hdisj.eq_bot, finrank_bot, add_zero, hφT_dim, finrank_span_singleton hξ_ne] at h; exact h
  have hTorth_dim : Module.finrank ℝ ↥Tᗮ = Module.finrank ℝ E + 1 := by
    have h := Submodule.finrank_add_finrank_orthogonal T
    rw [TauCeti.finrank_tangentSpace, hφ.finrank_eq, hT_dim] at h; omega
  exact (Submodule.eq_of_le_of_finrank_eq hle (hsup_dim.trans hTorth_dim.symm)).symm

/-- **Full orthogonal tangent-space splitting** along a Legendrian immersion into a contact metric
manifold: `T_{φ x} N = range dφ_x ⊔ φ(range dφ_x) ⊔ ℝ · ξ`. -/
theorem IsLegendrianImmersion.tangentSpace_eq_sup_sup_span_ξ
    {S : AlmostContactMetricStructure J N} (hS : S.IsContactMetric)
    {r : ℕ∞ω} (hr : 2 ≤ r) {φ : M → N} (hφ : IsLegendrianImmersion I J S r φ) (x : M) :
    (LinearMap.range (mfderiv I J φ x).toLinearMap) ⊔
        (LinearMap.range (mfderiv I J φ x).toLinearMap).map (S.φ (φ x)) ⊔
        Submodule.span ℝ {S.ξ (φ x)} = ⊤ := by
  rw [sup_assoc, ← hφ.normalSpace_eq_sup_span_ξ hS hr x,
    Submodule.sup_orthogonal_of_hasOrthogonalProjection]

/-- **Normal-to-tangent `φ`-correspondence**: for a `C^r` (`2 ≤ r`) Legendrian immersion
`φ : M^m → N^{2m+1}` into a contact metric manifold `(N, S)`, every normal vector
`ν ∈ (range dφ_x)ᗮ` satisfying `S.η (φ x) ν = 0` maps under `S.φ (φ x)` into `range dφ_x`. -/
theorem IsLegendrianImmersion.φ_mem_range_mfderiv_of_mem_orthogonal_of_η_eq_zero
    {S : AlmostContactMetricStructure J N} (hS : S.IsContactMetric)
    {r : ℕ∞ω} (hr : 2 ≤ r) {φ : M → N} (hφ : IsLegendrianImmersion I J S r φ)
    {x : M} {ν : TangentSpace J (φ x)}
    (hν : ν ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ) (hη : S.η (φ x) ν = 0) :
    S.φ (φ x) ν ∈ LinearMap.range (mfderiv I J φ x).toLinearMap := by
  rw [hφ.normalSpace_eq_sup_span_ξ hS hr x, Submodule.mem_sup] at hν
  rcases hν with ⟨_, ⟨_, ⟨u, rfl⟩, rfl⟩, w, hwξ, rfl⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hwξ
  have hc : c = 0 := by
    simp only [map_add, map_smul, S.η_φ, S.η_ξ, zero_add, smul_eq_mul, mul_one] at hη; exact hη
  subst hc
  simp only [ContinuousLinearMap.coe_coe, zero_smul, add_zero]
  rw [hφ.isLegendrianMap.φ_φ_mfderiv x u]; exact ⟨-u, by simp⟩

/-- Equivalently, a normal vector `ν ∈ (range dφ_x)ᗮ` with `S.η (φ x) ν = 0` is of the form
`S.φ (φ x) (dφ_x u)` for some `u : T_x M`. -/
theorem IsLegendrianImmersion.exists_φ_mfderiv_eq_of_mem_orthogonal_of_η_eq_zero
    {S : AlmostContactMetricStructure J N} (hS : S.IsContactMetric)
    {r : ℕ∞ω} (hr : 2 ≤ r) {φ : M → N} (hφ : IsLegendrianImmersion I J S r φ)
    {x : M} {ν : TangentSpace J (φ x)}
    (hν : ν ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ) (hη : S.η (φ x) ν = 0) :
    ∃ u : TangentSpace I x, S.φ (φ x) (mfderiv I J φ x u) = ν := by
  obtain ⟨w, hw⟩ := hφ.φ_mem_range_mfderiv_of_mem_orthogonal_of_η_eq_zero hS hr hν hη
  refine ⟨-w, ?_⟩
  rw [map_neg, map_neg, show mfderiv I J φ x w = S.φ (φ x) ν from hw, S.φ_apply_φ, hη,
    zero_smul, add_zero, neg_neg]

end OrthogonalSplitting

section LegendrianLagrangianCorrespondence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [J.Boundaryless] in
/-- **Isotropy equivalence for cone maps**: on a contact metric manifold `(N, S)`, a `C²` map
`φ : M → N` is Legendrian iff `coneMap φ : C(M) → C(N)` is isotropic for the cone `2`-form. -/
theorem isLegendrianMap_iff_isIsotropicMap_coneMap
    {S : AlmostContactMetricStructure J N} (hS : S.IsContactMetric)
    {φ : M → N} (hφ : ContMDiff I J 2 φ) :
    IsLegendrianMap I J S φ ↔
      (S.isRiemannianHermitian_coneComplexStructure.isNondegenerate_fundamentalTwoForm
        ).IsIsotropicMap (𝓘(ℝ).prod I) (coneMap (I := I) (J := J) φ) := by
  rw [SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff]
  constructor
  · intro hLeg p v w
    have hdiff : MDifferentiableAt I J φ (coneBase p) := hφ.mdifferentiableAt (by simp)
    rw [S.fundamentalTwoForm_coneComplexStructure_eval₂,
      coneTangentEquiv_mfderiv_coneMap hdiff, coneTangentEquiv_mfderiv_coneMap hdiff]
    dsimp only
    rw [hLeg (coneBase p) (coneTangentEquiv p v).2, hLeg (coneBase p) (coneTangentEquiv p w).2,
      hLeg.inner_φ_mfderiv_mfderiv_eq_zero hS hφ (coneBase p)]
    ring
  · intro hiso x u
    let p : RiemannianCone I M := coneMk ⟨1, zero_lt_one⟩ x
    have hdiff : MDifferentiableAt I J φ x := hφ.mdifferentiableAt (by simp)
    have h := hiso p ((coneTangentEquiv p).symm (0, u)) ((coneTangentEquiv p).symm (1, 0))
    rw [S.fundamentalTwoForm_coneComplexStructure_eval₂,
      coneTangentEquiv_mfderiv_coneMap hdiff, coneTangentEquiv_mfderiv_coneMap hdiff,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at h
    dsimp only [p, coneRadius_coneMk, coneBase_coneMk] at h
    simp only [map_zero, inner_zero_right, mul_zero, mul_one, one_mul, sub_zero, add_zero] at h
    exact h

/-- **Legendrian ↔ Lagrangian cone correspondence**: on a contact metric (in particular Sasakian)
manifold `(N, S)`, `φ : M → N` is a smooth Legendrian immersion iff `coneMap φ : C(M) → C(N)` is a
Lagrangian immersion for `S.coneComplexStructure.fundamentalTwoForm`. -/
theorem isLegendrianImmersion_iff_isLagrangianImmersion_coneMap
    {S : AlmostContactMetricStructure J N} (hS : S.IsContactMetric) {φ : M → N} :
    IsLegendrianImmersion I J S ∞ φ ↔
      (S.isRiemannianHermitian_coneComplexStructure.isNondegenerate_fundamentalTwoForm
        ).IsLagrangianImmersion (𝓘(ℝ).prod I) (coneMap (I := I) (J := J) φ) := by
  have hdim : Module.finrank ℝ F = 2 * Module.finrank ℝ E + 1 ↔
      2 * Module.finrank ℝ (ℝ × E) = Module.finrank ℝ (ℝ × F) := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self]; omega
  constructor
  · intro hφ
    refine ⟨(isImmersion_coneMap_iff (by simp) le_rfl).mpr hφ.isImmersion,
      (isLegendrianMap_iff_isIsotropicMap_coneMap hS
        (hφ.isImmersion.contMDiff.of_le (by simp))).mp hφ.isLegendrianMap,
      hdim.mp hφ.finrank_eq⟩
  · intro hL
    have himm : IsImmersion I J ∞ φ :=
      (isImmersion_coneMap_iff (by simp) le_rfl).mp hL.isImmersion
    exact ⟨himm,
      (isLegendrianMap_iff_isIsotropicMap_coneMap hS
        (himm.contMDiff.of_le (by simp))).mpr hL.isIsotropicMap,
      hdim.mpr hL.two_mul_finrank⟩

namespace AlmostContactMetricStructure.IsSasakian

/-- Sasakian Legendrian ↔ Lagrangian cone correspondence: on a Sasakian manifold `(N, S)`,
`φ : M → N` is a smooth Legendrian immersion iff `coneMap φ : C(M) → C(N)` is a Lagrangian
immersion for the Kähler cone form `S.coneComplexStructure.fundamentalTwoForm`. -/
theorem isLegendrianImmersion_iff_isLagrangian_coneMap
    {S : AlmostContactMetricStructure J N} (hS : S.IsSasakian) {φ : M → N} :
    IsLegendrianImmersion I J S ∞ φ ↔
      (S.isRiemannianHermitian_coneComplexStructure.isNondegenerate_fundamentalTwoForm
        ).IsLagrangianImmersion (𝓘(ℝ).prod I) (coneMap (I := I) (J := J) φ) :=
  _root_.TauCeti.Manifold.isLegendrianImmersion_iff_isLagrangianImmersion_coneMap hS.1

end AlmostContactMetricStructure.IsSasakian

end LegendrianLagrangianCorrespondence

/-! ### Section 4: Second Fundamental Form, Tension Field, and Weingarten Symmetry -/

section MeanCurvatureDualDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- The canonical tangent vector field `J_τ` on `M` associated to a Legendrian isometric immersion
`φ : M^m → N^{2m+1}` into `(N, S)`, uniquely characterized by
`dφ_x (J_τ x) = S.φ (φ x) (tensionField I J φ x)` via Riesz duality. -/
def legendrianMeanCurvatureDual (S : AlmostContactMetricStructure J N) (φ : M → N) (x : M) :
    TangentSpace I x :=
  (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm
    { toFun := fun w ↦ inner ℝ (S.φ (φ x) (tensionField I J φ x)) (mfderiv I J φ x w)
      map_add' := fun w₁ w₂ ↦ by rw [map_add, inner_add_right]
      map_smul' := fun c w ↦ by rw [map_smul, real_inner_smul_right]; rfl }

/-- Inner-product characterization: `⟪J_τ x, w⟫ = ⟪S.φ (φ x) (τ(φ)(x)), dφ_x w⟫`. -/
@[simp]
theorem inner_legendrianMeanCurvatureDual (S : AlmostContactMetricStructure J N) (φ : M → N)
    (x : M) (w : TangentSpace I x) :
    inner ℝ (legendrianMeanCurvatureDual (I := I) (J := J) S φ x) w =
      inner ℝ (S.φ (φ x) (tensionField I J φ x)) (mfderiv I J φ x w) := by
  change InnerProductSpace.toDual ℝ (TangentSpace I x)
      (legendrianMeanCurvatureDual (I := I) (J := J) S φ x) w = _
  rw [legendrianMeanCurvatureDual, LinearIsometryEquiv.apply_symm_apply]; rfl

end MeanCurvatureDualDef

section SecondFundamentalFormIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- **Second fundamental form takes values in `ker η` (`manifoldSecondFundamentalForm`)**:
for a `C²` Legendrian isometric immersion `φ : M → N` into a Sasakian manifold `(N, S)`,
`S.η (φ x) (manifoldSecondFundamentalForm I J φ x u v) = 0`. -/
theorem η_manifoldSecondFundamentalForm_eq_zero {S : AlmostContactMetricStructure J N}
    (hS : S.IsSasakian) {φ : M → N} (hφ : IsIsometricImmersion I J 2 φ)
    (hLeg : IsLegendrianMap I J S φ) (x : M) (u v : TangentSpace I x) :
    S.η (φ x) (manifoldSecondFundamentalForm I J φ x u v) = 0 := by
  let _ : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  let _ : IsManifold J 2 N := .of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y) :=
    .of_le (n := ∞) (by simp)
  let V : Π y : M, TangentSpace I y := FiberBundle.extend E v
  set γ := maximalGeodesic I M x u
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic x u
  have hs_nhds : geodesicInterval I M x u ∈ 𝓝 (0 : ℝ) :=
    isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
  have hγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0 :=
    (hgeo.hasMFDerivAt_zero hs_nhds).mdifferentiableAt
  have hγ0 : γ 0 = x := maximalGeodesic_zero x u
  have hφ_diff : MDifferentiableAt I J φ (γ 0) := (hφ.mdifferentiable (by norm_num)) (γ 0)
  have hφγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) J (φ ∘ γ) 0 := hφ_diff.comp 0 hγ_diff
  have hV0 : MDiffAt (T% V) (γ 0) := by rw [hγ0]; exact FiberBundle.mdifferentiableAt_extend I E v
  have hVc : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (fun r ↦ V (γ r)) (γ 0)) 0 :=
    differentiableAt_sectionCoord γ _ (hV0.comp 0 hγ_diff)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
  have hVNc : DifferentiableAt ℝ (sectionCoord ℝ (F := F) (φ ∘ γ)
      (fun r ↦ mfderiv I J φ (γ r) (V (γ r))) ((φ ∘ γ) 0)) 0 :=
    (hφ.contMDiff.contMDiffAt (x := γ 0)).differentiableAt_sectionCoord_mfderiv le_rfl hγ_diff hVc
  have hξc : DifferentiableAt ℝ (sectionCoord ℝ (F := F) (φ ∘ γ)
      (fun r ↦ S.ξ ((φ ∘ γ) r)) ((φ ∘ γ) 0)) 0 :=
    differentiableAt_sectionCoord (φ ∘ γ) _
      ((S.mdifferentiableAt_ξ (φ (γ 0))).comp 0 hφγ_diff)
      (FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) _)
  have hd_inner := IsMetricCompatible.hasDerivAt_inner_alongCurve (I := J)
    (isMetricCompatible_leviCivitaConnection (I := J) (M := N)) hφγ_diff hVNc hξc
  have hzero : (fun r ↦ inner ℝ (mfderiv I J φ (γ r) (V (γ r))) (S.ξ ((φ ∘ γ) r))) =
      fun _ ↦ (0 : ℝ) := funext fun r ↦ hLeg.inner_ξ_eq_zero (γ r) (V (γ r))
  rw [hzero] at hd_inner
  have h0_eq := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).unique hd_inner
  rw [alongCurve_mfderiv_comp_eq_ambientCovDerivAlong (hφ.contMDiff.contMDiffAt (x := γ 0))
      hV0 hγ_diff,
    alongCurve_pullback (leviCivitaConnection J N) (φ ∘ γ) S.ξ
      (hasMFDerivAt_curveVelocity hφγ_diff) (S.mdifferentiableAt_ξ (φ (γ 0))),
    show curveVelocity J (φ ∘ γ) 0 = mfderiv I J φ (γ 0) (curveVelocity I γ 0) by
      rw [curveVelocity_apply, curveVelocity_apply]
      exact mfderiv_comp_apply 0 hφ_diff hγ_diff (1 : ℝ),
    ambientCovDerivAlong_eq_mfderiv_add_secondFundamentalForm (I_M := I) (I_N := J) hφ hV0,
    hS.covDeriv_ξ] at h0_eq
  have hcast : ∀ (y : M) (hy : y = x) (u' : TangentSpace I y), HEq u' u →
      (0 : ℝ) =
        inner ℝ (mfderiv I J φ y (leviCivitaConnection I M V y u') +
            manifoldSecondFundamentalForm I J φ y u' (V y)) (S.ξ (φ y)) +
          inner ℝ (mfderiv I J φ y (V y)) (-S.φ (φ y) (mfderiv I J φ y u')) →
      S.η (φ x) (manifoldSecondFundamentalForm I J φ x u v) = 0 := by
    rintro y rfl u' hu' h; rcases heq_iff_eq.mp hu' with rfl
    simp only [V, FiberBundle.extend_apply_self, inner_neg_right, S.inner_ξ_right, map_add,
      hLeg.inner_mfderiv_φ_mfderiv_eq_zero hS.1 hφ.contMDiff, neg_zero, add_zero] at h
    rw [hLeg y _, zero_add] at h; exact h.symm
  exact hcast (γ 0) hγ0 (curveVelocity I γ 0)
    (by rw [← curveVelocityWithin_of_mem_nhds hs_nhds]; exact hgeo.velocity_heq) h0_eq

/-- **Second fundamental form takes values in `ker η` (`mapSecondFundamentalForm`)**:
`S.η (φ x) (mapSecondFundamentalForm I J φ x u v) = 0`. -/
theorem η_mapSecondFundamentalForm_eq_zero [J.Boundaryless] {S : AlmostContactMetricStructure J N}
    (hS : S.IsSasakian) {φ : M → N} (hφ : IsIsometricImmersion I J 2 φ)
    (hLeg : IsLegendrianMap I J S φ) (x : M) (u v : TangentSpace I x) :
    S.η (φ x) (mapSecondFundamentalForm I J φ x u v) = 0 := by
  rw [mapSecondFundamentalForm_eq_manifoldSecondFundamentalForm hφ x u v]
  exact η_manifoldSecondFundamentalForm_eq_zero hS hφ hLeg x u v

/-- Metric-pairing form: `⟪mapSecondFundamentalForm I J φ x u v, S.ξ (φ x)⟫ = 0`. -/
theorem inner_mapSecondFundamentalForm_ξ_eq_zero [J.Boundaryless]
    {S : AlmostContactMetricStructure J N} (hS : S.IsSasakian) {φ : M → N}
    (hφ : IsIsometricImmersion I J 2 φ) (hLeg : IsLegendrianMap I J S φ)
    (x : M) (u v : TangentSpace I x) :
    inner ℝ (mapSecondFundamentalForm I J φ x u v) (S.ξ (φ x)) = 0 := by
  rw [S.inner_ξ_right]; exact η_mapSecondFundamentalForm_eq_zero hS hφ hLeg x u v

/-- **Tension field takes values in `ker η`**: `S.η (φ x) (tensionField I J φ x) = 0`. -/
theorem η_tensionField_eq_zero [J.Boundaryless] {S : AlmostContactMetricStructure J N}
    (hS : S.IsSasakian) {φ : M → N} (hφ : IsIsometricImmersion I J 2 φ)
    (hLeg : IsLegendrianMap I J S φ) (x : M) :
    S.η (φ x) (tensionField I J φ x) = 0 := by
  rw [tensionField_eq_sum_secondFundamentalForm hφ x
    (stdOrthonormalBasis ℝ (TangentSpace I x)), map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ η_manifoldSecondFundamentalForm_eq_zero hS hφ hLeg x _ _

/-- For a Legendrian isometric immersion `φ : M^m → N^{2m+1}` into a Sasakian manifold `(N, S)`,
`S.φ (φ x) (tensionField I J φ x)` belongs to `range dφ_x`. -/
theorem φ_tensionField_mem_range_mfderiv [J.Boundaryless] {S : AlmostContactMetricStructure J N}
    (hS : S.IsSasakian) {φ : M → N} (hφ : IsIsometricImmersion I J 2 φ)
    (hLeg : IsLegendrianImmersion I J S 2 φ) (x : M) :
    S.φ (φ x) (tensionField I J φ x) ∈ LinearMap.range (mfderiv I J φ x).toLinearMap :=
  hLeg.φ_mem_range_mfderiv_of_mem_orthogonal_of_η_eq_zero hS.1 le_rfl
    (tensionField_mem_orthogonal hφ x)
    (η_tensionField_eq_zero hS hφ hLeg.isLegendrianMap x)

/-- For a Legendrian isometric immersion `φ : M^m → N^{2m+1}` into a Sasakian manifold `(N, S)`,
`dφ_x (legendrianMeanCurvatureDual S φ x) = S.φ (φ x) (tensionField I J φ x)`. -/
theorem mfderiv_legendrianMeanCurvatureDual [J.Boundaryless] {S : AlmostContactMetricStructure J N}
    (hS : S.IsSasakian) {φ : M → N} (hφ : IsIsometricImmersion I J 2 φ)
    (hLeg : IsLegendrianImmersion I J S 2 φ) (x : M) :
    mfderiv I J φ x (legendrianMeanCurvatureDual (I := I) (J := J) S φ x) =
      S.φ (φ x) (tensionField I J φ x) := by
  obtain ⟨u, hu⟩ := φ_tensionField_mem_range_mfderiv hS hφ hLeg x
  have hu_eq : legendrianMeanCurvatureDual (I := I) (J := J) S φ x = u := by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_legendrianMeanCurvatureDual, ← hu]; exact hφ.inner_mfderiv x u w
  rw [hu_eq]; exact hu

private theorem alongCurve_φ_apply_sasakian {S : AlmostContactMetricStructure J N}
    (hS : S.IsSasakian) {c : ℝ → N} (hc : MDifferentiableAt 𝓘(ℝ, ℝ) J c 0)
    {W : ∀ r, TangentSpace J (c r)}
    (hW : DifferentiableAt ℝ (sectionCoord ℝ (F := F) c W (c 0)) 0) :
    DifferentiableAt ℝ (sectionCoord ℝ (F := F) c (fun r ↦ S.φ (c r) (W r)) (c 0)) 0 ∧
      alongCurve (leviCivitaConnection J N) c (fun r ↦ S.φ (c r) (W r)) 0 =
        S.φ (c 0) (alongCurve (leviCivitaConnection J N) c W 0) +
          inner ℝ (curveVelocity J c 0) (W 0) • S.ξ (c 0) -
          S.η (c 0) (W 0) • curveVelocity J c 0 := by
  let _ : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle 1 F (fun y : N ↦ TangentSpace J y) J :=
    ContMDiffVectorBundle.of_le (F := F) (E := fun y : N ↦ TangentSpace J y) (IB := J) (n := ∞)
      (by simp)
  let A : ∀ y : N, TangentSpace J y →L[ℝ] TangentSpace J y := fun y ↦ (S.φ y).toContinuousLinearMap
  have hA_cmd : ContMDiff J (J.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y : N ↦ TotalSpace.mk' (F →L[ℝ] F) y (A y)) :=
    (contMDiff_hom_iff (I := J) A).mpr fun X hX ↦ S.contMDiff_φ_apply hX
  have hA : MDiffAt (fun y : N ↦ TotalSpace.mk' (F →L[ℝ] F)
      (E := fun z ↦ TangentSpace J z →L[ℝ] TangentSpace J z) y (A y)) (c 0) :=
    hA_cmd.contMDiffAt.mdifferentiableAt (by simp)
  have hbase : c 0 ∈ (trivializationAt F (TangentSpace J) (c 0)).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (c 0)
  have hWm : MDifferentiableAt 𝓘(ℝ, ℝ) J.tangent (fun r ↦ TotalSpace.mk' F (c r) (W r)) 0 :=
    (differentiableAt_sectionCoord_iff c W hc hbase).mp hW
  refine ⟨differentiableAt_sectionCoord c _ ((hA.comp 0 hc).clm_bundle_apply hWm) hbase, ?_⟩
  have hclm := alongCurve_clm_apply (leviCivitaConnection J N) c W A hA hWm
  obtain ⟨U, hU, hUeq⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ (curveVelocity J c 0)
  obtain ⟨Z, hZ, hZeq⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ (W 0)
  have hhom := (leviCivitaConnection J N).hom_apply (leviCivitaConnection J N) hA
    (hZ.contMDiffAt.mdifferentiableAt (by simp)) (curveVelocity J c 0)
  have hSas := hS.covDerivPhi_eq hU hZ (c 0)
  rw [AlmostContactMetricStructure.covDerivPhi_def, hUeq] at hSas
  change alongCurve (leviCivitaConnection J N) c (fun r ↦ A (c r) (W r)) 0 = _
  rw [hclm, ← hZeq, hhom, show A = fun y ↦ (S.φ y).toContinuousLinearMap from rfl]
  simp only [LinearMap.coe_toContinuousLinearMap']; rw [hSas]; abel

/-- **Weingarten / cubic symmetry for Legendrian submanifolds**: for a `C²` Legendrian isometric
immersion `φ : M → N` into a Sasakian manifold `(N, S)`,
`⟪S.φ (II_φ(u, v)), dφ w⟫ = ⟪S.φ (II_φ(u, w)), dφ v⟫`. -/
theorem inner_φ_manifoldSecondFundamentalForm_comm {S : AlmostContactMetricStructure J N}
    (hS : S.IsSasakian) {φ : M → N} (hφ : IsIsometricImmersion I J 2 φ)
    (hLeg : IsLegendrianMap I J S φ) (x : M) (u v w : TangentSpace I x) :
    inner ℝ (S.φ (φ x) (manifoldSecondFundamentalForm I J φ x u v)) (mfderiv I J φ x w) =
      inner ℝ (S.φ (φ x) (manifoldSecondFundamentalForm I J φ x u w)) (mfderiv I J φ x v) := by
  let _ : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  let _ : IsManifold J 2 N := .of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y) :=
    .of_le (n := ∞) (by simp)
  let V : Π y : M, TangentSpace I y := FiberBundle.extend E v
  let W : Π y : M, TangentSpace I y := FiberBundle.extend E w
  set γ := maximalGeodesic I M x u
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic x u
  have hs_nhds : geodesicInterval I M x u ∈ 𝓝 (0 : ℝ) :=
    isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
  have hγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0 :=
    (hgeo.hasMFDerivAt_zero hs_nhds).mdifferentiableAt
  have hγ0 : γ 0 = x := maximalGeodesic_zero x u
  have hφ_diff : MDifferentiableAt I J φ (γ 0) := (hφ.mdifferentiable (by simp)) (γ 0)
  have hφγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) J (φ ∘ γ) 0 := hφ_diff.comp 0 hγ_diff
  have hV0 : MDiffAt (T% V) (γ 0) := by rw [hγ0]; exact FiberBundle.mdifferentiableAt_extend I E v
  have hW0 : MDiffAt (T% W) (γ 0) := by rw [hγ0]; exact FiberBundle.mdifferentiableAt_extend I E w
  have hVc : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (fun r ↦ V (γ r)) (γ 0)) 0 :=
    differentiableAt_sectionCoord γ _ (hV0.comp 0 hγ_diff)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
  have hWc : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (fun r ↦ W (γ r)) (γ 0)) 0 :=
    differentiableAt_sectionCoord γ _ (hW0.comp 0 hγ_diff)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
  have hVNc : DifferentiableAt ℝ (sectionCoord ℝ (F := F) (φ ∘ γ)
      (fun r ↦ mfderiv I J φ (γ r) (V (γ r))) ((φ ∘ γ) 0)) 0 :=
    (hφ.contMDiff.contMDiffAt (x := γ 0)).differentiableAt_sectionCoord_mfderiv le_rfl hγ_diff hVc
  have hWNc : DifferentiableAt ℝ (sectionCoord ℝ (F := F) (φ ∘ γ)
      (fun r ↦ mfderiv I J φ (γ r) (W (γ r))) ((φ ∘ γ) 0)) 0 :=
    (hφ.contMDiff.contMDiffAt (x := γ 0)).differentiableAt_sectionCoord_mfderiv le_rfl hγ_diff hWc
  obtain ⟨hφWNc, hDφW⟩ := alongCurve_φ_apply_sasakian hS hφγ_diff hWNc
  have hd0 := IsMetricCompatible.hasDerivAt_inner_alongCurve (I := J)
    (isMetricCompatible_leviCivitaConnection (I := J) (M := N)) hφγ_diff hVNc hφWNc
  have hzero_fun : (fun r ↦ inner ℝ (mfderiv I J φ (γ r) (V (γ r)))
      (S.φ ((φ ∘ γ) r) (mfderiv I J φ (γ r) (W (γ r))))) = fun _ ↦ (0 : ℝ) :=
    funext fun r ↦ hLeg.inner_mfderiv_φ_mfderiv_eq_zero hS.1 hφ.contMDiff (γ r) (V (γ r)) (W (γ r))
  rw [hzero_fun] at hd0
  have h0_eq := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).unique hd0
  rw [hDφW,
    alongCurve_mfderiv_comp_eq_ambientCovDerivAlong (hφ.contMDiff.contMDiffAt (x := γ 0))
      hV0 hγ_diff,
    alongCurve_mfderiv_comp_eq_ambientCovDerivAlong (hφ.contMDiff.contMDiffAt (x := γ 0))
      hW0 hγ_diff,
    ambientCovDerivAlong_eq_mfderiv_add_secondFundamentalForm (I_M := I) (I_N := J) hφ hV0,
    ambientCovDerivAlong_eq_mfderiv_add_secondFundamentalForm (I_M := I) (I_N := J) hφ hW0]
    at h0_eq
  dsimp only [Function.comp_apply] at h0_eq
  rw [hLeg (γ 0) (W (γ 0)), zero_smul, sub_zero] at h0_eq
  have hkill : ∀ (y : M) (hy : y = x) (u' : TangentSpace I y) (c0 : ℝ), HEq u' u →
      (0 : ℝ) =
        inner ℝ (mfderiv I J φ y (leviCivitaConnection I M V y u') +
            manifoldSecondFundamentalForm I J φ y u' (V y))
          (S.φ (φ y) (mfderiv I J φ y (W y))) +
        inner ℝ (mfderiv I J φ y (V y))
          (S.φ (φ y) (mfderiv I J φ y (leviCivitaConnection I M W y u') +
              manifoldSecondFundamentalForm I J φ y u' (W y)) +
            c0 • S.ξ (φ y)) →
      inner ℝ (S.φ (φ x) (manifoldSecondFundamentalForm I J φ x u v)) (mfderiv I J φ x w) =
        inner ℝ (S.φ (φ x) (manifoldSecondFundamentalForm I J φ x u w)) (mfderiv I J φ x v) := by
    rintro y rfl u' c0 hu' h; rcases heq_iff_eq.mp hu' with rfl
    simp only [V, W, FiberBundle.extend_apply_self, map_add, inner_add_left, inner_add_right,
      real_inner_smul_right, hLeg.inner_mfderiv_φ_mfderiv_eq_zero hS.1 hφ.contMDiff,
      hLeg.inner_ξ_eq_zero, mul_zero, zero_add, add_zero] at h
    have h1 := S.inner_φ_left (φ y) (manifoldSecondFundamentalForm I J φ y u' v) (mfderiv I J φ y w)
    have h2 := real_inner_comm (mfderiv I J φ y v)
      (S.φ (φ y) (manifoldSecondFundamentalForm I J φ y u' w))
    linarith
  exact hkill (γ 0) hγ0 (curveVelocity I γ 0) _
    (by rw [← curveVelocityWithin_of_mem_nhds hs_nhds]; exact hgeo.velocity_heq) h0_eq

/-- Cubic symmetry for `mapSecondFundamentalForm` on a Legendrian isometric immersion into a
Sasakian manifold: `⟪S.φ (∇ dφ (u, v)), dφ w⟫ = ⟪S.φ (∇ dφ (u, w)), dφ v⟫`. -/
theorem inner_φ_mapSecondFundamentalForm_comm [J.Boundaryless]
    {S : AlmostContactMetricStructure J N} (hS : S.IsSasakian) {φ : M → N}
    (hφ : IsIsometricImmersion I J 2 φ) (hLeg : IsLegendrianMap I J S φ)
    (x : M) (u v w : TangentSpace I x) :
    inner ℝ (S.φ (φ x) (mapSecondFundamentalForm I J φ x u v)) (mfderiv I J φ x w) =
      inner ℝ (S.φ (φ x) (mapSecondFundamentalForm I J φ x u w)) (mfderiv I J φ x v) := by
  rw [mapSecondFundamentalForm_eq_manifoldSecondFundamentalForm hφ x u v,
    mapSecondFundamentalForm_eq_manifoldSecondFundamentalForm hφ x u w]
  exact inner_φ_manifoldSecondFundamentalForm_comm hS hφ hLeg x u v w

end SecondFundamentalFormIdentities

/-! ### Section 5: Sasaki Space Forms and Concrete `[Nontrivial]` Witnesses -/

section SasakiSpaceForm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

namespace AlmostContactMetricStructure

/-- A **Sasaki space form** of constant `φ`-sectional curvature `c : ℝ` is a Sasakian manifold
`(N, S)` whose Levi-Civita curvature tensor satisfies the canonical constant `φ`-sectional
curvature identity (`R(u, v) w = ⟪v, w⟫ u - ⟪u, w⟫ v` on `Sⁿ` at `c = 1`). -/
@[expose] def IsSasakiSpaceForm (S : AlmostContactMetricStructure J N) (c : ℝ) : Prop :=
  S.IsSasakian ∧
    ∀ (y : N) (u v w : TangentSpace J y),
      (leviCivitaConnection J N).curvatureTensor y u v w =
        ((c + 3) / 4 : ℝ) • (inner ℝ v w • u - inner ℝ u w • v) +
        ((c - 1) / 4 : ℝ) •
          ((S.η y u * S.η y w) • v - (S.η y v * S.η y w) • u +
            (inner ℝ u w * S.η y v) • S.ξ y - (inner ℝ v w * S.η y u) • S.ξ y +
            inner ℝ w (S.φ y v) • S.φ y u - inner ℝ w (S.φ y u) • S.φ y v +
            (2 * inner ℝ u (S.φ y v)) • S.φ y w)

/-- Unfolding characterization of `AlmostContactMetricStructure.IsSasakiSpaceForm`. -/
@[grind =]
theorem isSasakiSpaceForm_iff (S : AlmostContactMetricStructure J N) (c : ℝ) :
    S.IsSasakiSpaceForm c ↔
      S.IsSasakian ∧
        ∀ (y : N) (u v w : TangentSpace J y),
          (leviCivitaConnection J N).curvatureTensor y u v w =
            ((c + 3) / 4 : ℝ) • (inner ℝ v w • u - inner ℝ u w • v) +
            ((c - 1) / 4 : ℝ) •
              ((S.η y u * S.η y w) • v - (S.η y v * S.η y w) • u +
                (inner ℝ u w * S.η y v) • S.ξ y - (inner ℝ v w * S.η y u) • S.ξ y +
                inner ℝ w (S.φ y v) • S.φ y u - inner ℝ w (S.φ y u) • S.φ y v +
                (2 * inner ℝ u (S.φ y v)) • S.φ y w) := Iff.rfl

/-- Every Sasaki space form is Sasakian. -/
theorem IsSasakiSpaceForm.isSasakian {S : AlmostContactMetricStructure J N} {c : ℝ}
    (h : S.IsSasakiSpaceForm c) : S.IsSasakian := h.1

/-- Curvature tensor formula on a Sasaki space form of constant `φ`-sectional curvature `c`. -/
theorem IsSasakiSpaceForm.curvatureTensor_eq {S : AlmostContactMetricStructure J N} {c : ℝ}
    (h : S.IsSasakiSpaceForm c) (y : N) (u v w : TangentSpace J y) :
    (leviCivitaConnection J N).curvatureTensor y u v w =
      ((c + 3) / 4 : ℝ) • (inner ℝ v w • u - inner ℝ u w • v) +
      ((c - 1) / 4 : ℝ) •
        ((S.η y u * S.η y w) • v - (S.η y v * S.η y w) • u +
          (inner ℝ u w * S.η y v) • S.ξ y - (inner ℝ v w * S.η y u) • S.ξ y +
          inner ℝ w (S.φ y v) • S.φ y u - inner ℝ w (S.φ y u) • S.φ y v +
          (2 * inner ℝ u (S.φ y v)) • S.φ y w) := h.2 y u v w

/-- **Constant `φ`-sectional curvature verification**: on a Sasaki space form of parameter `c`,
for every unit vector `u` orthogonal to `ξ`, `⟪R(u, φ u)(φ u), u⟫ = c`. -/
theorem IsSasakiSpaceForm.inner_curvatureTensor_φ_self {S : AlmostContactMetricStructure J N}
    {c : ℝ} (h : S.IsSasakiSpaceForm c) (y : N) {u : TangentSpace J y}
    (hu : ‖u‖ = 1) (hη : S.η y u = 0) :
    inner ℝ ((leviCivitaConnection J N).curvatureTensor y u (S.φ y u) (S.φ y u)) u = c := by
  have hu2 : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hφu2 : inner ℝ (S.φ y u) (S.φ y u) = 1 := by
    rw [S.inner_φ_φ', hu2, hη, mul_zero, sub_zero]
  have hφ2u : S.φ y (S.φ y u) = -u := by rw [S.φ_apply_φ, hη, zero_smul, add_zero]
  rw [h.curvatureTensor_eq y u (S.φ y u) (S.φ y u), hφ2u]
  simp only [hφu2, hη, S.η_φ, S.inner_φ_self, S.inner_φ_right, inner_neg_right, inner_neg_left,
    hu2, mul_zero, zero_smul, sub_zero, add_zero, zero_add, one_smul, inner_add_left,
    inner_sub_left, real_inner_smul_left]
  ring

end AlmostContactMetricStructure

/-- **Standard Sasakian sphere witness**: for every `n : ℕ`, the canonical Sasakian odd sphere
`(S²ⁿ⁺¹, stdSphereSasakianStructure n)` is a Sasaki space form of constant `φ`-sectional curvature
`c = 1`. -/
theorem isSasakiSpaceForm_stdSphere (n : ℕ) :
    (stdSphereSasakianStructure n).IsSasakiSpaceForm 1 := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * n + 2))) = (2 * n + 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]⟩
  refine ⟨isSasakian_stdSphereSasakianStructure n, fun y u v w ↦ ?_⟩
  rw [TauCeti.curvatureTensor_sphere y u v w]; norm_num

end SasakiSpaceForm

section LegendrianWitnesses

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- Standard coordinate unit vector `e_k` in the unit `3`-sphere `S³ ⊂ ℝ⁴`. -/
def stdSphere3BasisPoint (k : Fin 4) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * 1 + 2))) 1 :=
  ⟨EuclideanSpace.single k (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.single, PiLp.norm_single, norm_one]⟩

/-- Distinct coordinate unit vectors on `S³ ⊂ ℝ⁴` are orthogonal. -/
theorem stdSphere3BasisPoint_orth {j k : Fin 4} (hjk : j ≠ k) :
    inner ℝ (stdSphere3BasisPoint j : EuclideanSpace ℝ (Fin (2 * 1 + 2)))
      (stdSphere3BasisPoint k : EuclideanSpace ℝ (Fin (2 * 1 + 2))) = 0 := by
  simp [stdSphere3BasisPoint, EuclideanSpace.inner_single_left, hjk]

private theorem mfderiv_real_curve_eq_smul_curveVelocity
    (γ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * 1 + 2))) 1)
    (t : ℝ) (v : TangentSpace 𝓘(ℝ) t) :
    mfderiv 𝓘(ℝ) (𝓡 (2 * 1 + 1)) γ t v =
      (show ℝ from v) • curveVelocity (𝓡 (2 * 1 + 1)) γ t := by
  let L : TangentSpace 𝓘(ℝ) t →ₗ[ℝ] TangentSpace (𝓡 (2 * 1 + 1)) (γ t) :=
    (mfderiv 𝓘(ℝ) (𝓡 (2 * 1 + 1)) γ t).toLinearMap
  have hv : v = (show ℝ from v) • (1 : TangentSpace 𝓘(ℝ) t) := by
    change (show ℝ from v) = (show ℝ from v) * 1; exact (mul_one _).symm
  calc
    mfderiv 𝓘(ℝ) (𝓡 (2 * 1 + 1)) γ t v = L v := rfl
    _ = L ((show ℝ from v) • (1 : TangentSpace 𝓘(ℝ) t)) := congrArg L hv
    _ = (show ℝ from v) • L (1 : TangentSpace 𝓘(ℝ) t) := L.map_smul _ _
    _ = (show ℝ from v) • curveVelocity (𝓡 (2 * 1 + 1)) γ t :=
      congrArg ((show ℝ from v) • ·) (curveVelocity_apply (I := 𝓡 (2 * 1 + 1)) (γ := γ)).symm

private theorem isImmersion_sphereGreatCircle_S3
    (p q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * 1 + 2))) 1)
    (hpq : inner ℝ (p : EuclideanSpace ℝ (Fin (2 * 1 + 2)))
      (q : EuclideanSpace ℝ (Fin (2 * 1 + 2))) = 0) :
    IsImmersion 𝓘(ℝ) (𝓡 (2 * 1 + 1)) ∞ (sphereGreatCircle p q hpq) := by
  have hcmd : ContMDiff 𝓘(ℝ) (𝓡 (2 * 1 + 1)) ∞ (sphereGreatCircle p q hpq) :=
    (contMDiff_sphereGreatCircle (n := 2 * 1 + 1) p q hpq).of_le le_top
  refine ContMDiff.isImmersion_of_injective_mfderiv hcmd (by simp) fun t u v huv ↦ ?_
  have hnorm : ‖curveVelocity (𝓡 (2 * 1 + 1)) (sphereGreatCircle p q hpq) t‖ = 1 :=
    norm_curveVelocity_sphereGreatCircle (n := 2 * 1 + 1) p q hpq t
  have hne : curveVelocity (𝓡 (2 * 1 + 1)) (sphereGreatCircle p q hpq) t ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnorm; exact zero_ne_one hnorm
  rw [mfderiv_real_curve_eq_smul_curveVelocity,
    mfderiv_real_curve_eq_smul_curveVelocity] at huv
  exact smul_left_injective ℝ hne huv

/-- Positive `[Nontrivial]` witness: the real equator great circle
`t ↦ (cos t, 0, sin t, 0)` in `S³ ⊂ ℝ⁴` is a smooth Legendrian immersion into the standard
Sasakian sphere `(S³, stdSphereSasakianStructure 1)`. -/
theorem isLegendrianImmersion_stdSphere3_equator :
    IsLegendrianImmersion 𝓘(ℝ) (𝓡 (2 * 1 + 1)) (stdSphereSasakianStructure 1) ∞
      (sphereGreatCircle (stdSphere3BasisPoint 0) (stdSphere3BasisPoint 2)
        (stdSphere3BasisPoint_orth (by decide))) := by
  refine ⟨isImmersion_sphereGreatCircle_S3 _ _ _, fun t v ↦ ?_,
    by rw [finrank_euclideanSpace_fin, Module.finrank_self]⟩
  rw [mfderiv_real_curve_eq_smul_curveVelocity, map_smul, smul_eq_mul,
    stdSphereSasakianStructure_def, sphereSasakianStructure_η_apply,
    mvfderiv_coe_curveVelocity_sphereGreatCircle (n := 2 * 1 + 1), coe_sphereGreatCircle]
  have hinner : inner ℝ (standardComplexStructure 1
      (-Real.sin t • (stdSphere3BasisPoint 0 : EuclideanSpace ℝ (Fin (2 * 1 + 2))) +
        Real.cos t • (stdSphere3BasisPoint 2 : EuclideanSpace ℝ (Fin (2 * 1 + 2)))))
      (Real.cos t • (stdSphere3BasisPoint 0 : EuclideanSpace ℝ (Fin (2 * 1 + 2))) +
        Real.sin t • (stdSphere3BasisPoint 2 : EuclideanSpace ℝ (Fin (2 * 1 + 2)))) = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
    simp [stdSphere3BasisPoint, standardComplexStructure_apply, EuclideanSpace.single]
  rw [hinner, mul_zero]

/-- Negative `[Nontrivial]` witness: the Hopf fiber (Reeb orbit)
`t ↦ (cos t, sin t, 0, 0)` in `S³ ⊂ ℝ⁴` is a smooth immersion into `S³` that is **not** a
Legendrian immersion for `stdSphereSasakianStructure 1`. -/
theorem not_isLegendrianImmersion_stdSphere3_hopf :
    IsImmersion 𝓘(ℝ) (𝓡 (2 * 1 + 1)) ∞
        (sphereGreatCircle (stdSphere3BasisPoint 0) (stdSphere3BasisPoint 1)
          (stdSphere3BasisPoint_orth (by decide))) ∧
      ¬ IsLegendrianImmersion 𝓘(ℝ) (𝓡 (2 * 1 + 1)) (stdSphereSasakianStructure 1) ∞
        (sphereGreatCircle (stdSphere3BasisPoint 0) (stdSphere3BasisPoint 1)
          (stdSphere3BasisPoint_orth (by decide))) := by
  refine ⟨isImmersion_sphereGreatCircle_S3 _ _ _, fun hLeg ↦ ?_⟩
  have h0 := hLeg.isLegendrianMap 0 (1 : TangentSpace 𝓘(ℝ) (0 : ℝ))
  rw [mfderiv_real_curve_eq_smul_curveVelocity,
    show (show ℝ from (1 : TangentSpace 𝓘(ℝ) (0 : ℝ))) = 1 from rfl, one_smul,
    stdSphereSasakianStructure_def, sphereSasakianStructure_η_apply,
    mvfderiv_coe_curveVelocity_sphereGreatCircle (n := 2 * 1 + 1),
    sphereGreatCircle_zero] at h0
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four] at h0
  simp [stdSphere3BasisPoint, standardComplexStructure_apply, EuclideanSpace.single] at h0

end LegendrianWitnesses

end TauCeti.Manifold
