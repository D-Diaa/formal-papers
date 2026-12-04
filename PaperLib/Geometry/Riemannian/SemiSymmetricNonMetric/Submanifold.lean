module

public import PaperLib.Geometry.Riemannian.BiharmonicMap
public import PaperLib.Geometry.Riemannian.SemiSymmetricNonMetric.Basic

import TauCeti.Geometry.Manifold.Riemannian.Adjoint

/-!
# Submanifolds with Semi-Symmetric Non-Metric Connections: Gauss and Weingarten Formulas

Tangential/normal splitting of the generator field `P`, pullback Agashe–Chafle covariant
derivative, induced shape operator, and the Gauss and Weingarten formulas (including the
along-curve Gauss formula) for isometric immersions `φ : (M, g) → (N, ḡ)` into Riemannian
manifolds carrying an Agashe–Chafle semi-symmetric non-metric connection
`∇̃_Z W = ∇̊_Z W + ⟪W, P⟫ Z`.

## Main declarations

* **Tangential/normal splitting of `P`**:
  `CovariantDerivative.ssnmTangentialProj`, `CovariantDerivative.ssnmNormalProj`,
  `CovariantDerivative.inner_ssnmTangentialProj`,
  `CovariantDerivative.mfderiv_ssnmTangentialProj_eq_starProjection`,
  `CovariantDerivative.mfderiv_ssnmTangentialProj_add_ssnmNormalProj`,
  `CovariantDerivative.contMDiff_ssnmTangentialProj`,
  `CovariantDerivative.contMDiff_ssnmNormalProj`,
  `CovariantDerivative.contMDiffCovariantDerivative_ssnmTangentialProj`.
* **Pullback derivative, shape operator, Gauss & Weingarten formulas**:
  `CovariantDerivative.pullbackSSNMGrad`,
  `CovariantDerivative.pullback_semiSymmetricNonMetricConnection_apply`,
  `CovariantDerivative.ssnmShapeOperator`,
  `CovariantDerivative.inner_ssnmShapeOperator_apply`,
  `CovariantDerivative.inner_ssnmShapeOperator_comm`,
  `CovariantDerivative.pullbackSSNMGrad_mfderiv_eq_add_secondFundamentalForm`,
  `CovariantDerivative.semiSymmetricNonMetricConnection_ssnmTangentialProj_eq_leviCivita_iff`,
  `CovariantDerivative.pullbackSSNMGrad_normal_eq_weingarten`,
  `CovariantDerivative.alongCurve_semiSymmetricNonMetricConnection_eq`,
  `CovariantDerivative.alongCurve_semiSymmetricNonMetricConnection_mfderiv_eq`.

## References

* N. S. Agashe and M. R. Chafle, *On submanifolds of a Riemannian manifold with a semi-symmetric
  non-metric connection*, Tensor (N.S.) 55 (1994), no. 2, 120–130.
* N. S. Agashe and M. R. Chafle, *A semi-symmetric non-metric connection on a Riemannian manifold*,
  Indian J. Pure Appl. Math. 23 (1992), 399–409.
-/

public section

open Bundle FiberBundle Function Metric Module Set TauCeti.Manifold VectorField
open PaperLib.Geometry.Riemannian (IsIsometricImmersion)
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace CovariantDerivative

/-! ### Section 1: Tangential and normal decomposition of the generator field `P` -/

section GeneratorSplitting

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] (I_N : ModelWithCorners ℝ E_N H_N)
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]

/-- The normal component `P^⊥(x) ∈ (dφ_x(T_x M))ᗮ` of an ambient vector field `P` along `φ`,
defined by orthogonal projection of `P(φ x)` onto `(dφ_x(T_x M))ᗮ`. -/
def ssnmNormalProj (φ : M → N) (P : Π y : N, TangentSpace I_N y) (x : M) :
    TangentSpace I_N (φ x) :=
  (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ.starProjection (P (φ x))

section TangentialDef

variable [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)] [FiniteDimensional ℝ E_N]

/-- The tangential component `P^⊤(x) ∈ T_x M` of an ambient vector field `P` along `φ`,
defined via the metric adjoint `(dφ_x)^*(P(φ x))`. -/
def ssnmTangentialProj (φ : M → N) (P : Π y : N, TangentSpace I_N y) (x : M) :
    TangentSpace I_M x :=
  (mfderiv I_M I_N φ x).adjoint (P (φ x))

variable {I_M I_N}

theorem ssnmTangentialProj_def (φ : M → N) (P : Π y : N, TangentSpace I_N y) (x : M) :
    ssnmTangentialProj I_M I_N φ P x = (mfderiv I_M I_N φ x).adjoint (P (φ x)) := by rfl

/-- Adjoint identity for `ssnmTangentialProj`: `⟪u, P^⊤ x⟫ = ⟪dφ_x u, P(φ x)⟫`. -/
theorem inner_ssnmTangentialProj (φ : M → N) (P : Π y : N, TangentSpace I_N y) (x : M)
    (u : TangentSpace I_M x) :
    ⟪u, ssnmTangentialProj I_M I_N φ P x⟫_ℝ = ⟪mfderiv I_M I_N φ x u, P (φ x)⟫_ℝ := by
  rw [ssnmTangentialProj_def, ContinuousLinearMap.adjoint_inner_right]

@[simp] theorem ssnmTangentialProj_zero (φ : M → N) (x : M) :
    ssnmTangentialProj I_M I_N φ (0 : Π y : N, TangentSpace I_N y) x = 0 := by
  simp [ssnmTangentialProj_def]

@[simp] theorem ssnmTangentialProj_add (φ : M → N) (P Q : Π y : N, TangentSpace I_N y) (x : M) :
    ssnmTangentialProj I_M I_N φ (P + Q) x =
      ssnmTangentialProj I_M I_N φ P x + ssnmTangentialProj I_M I_N φ Q x := by
  simp [ssnmTangentialProj_def]

@[simp] theorem ssnmTangentialProj_neg (φ : M → N) (P : Π y : N, TangentSpace I_N y) (x : M) :
    ssnmTangentialProj I_M I_N φ (-P) x = -ssnmTangentialProj I_M I_N φ P x := by
  simp [ssnmTangentialProj_def]

@[simp] theorem ssnmTangentialProj_sub (φ : M → N) (P Q : Π y : N, TangentSpace I_N y) (x : M) :
    ssnmTangentialProj I_M I_N φ (P - Q) x =
      ssnmTangentialProj I_M I_N φ P x - ssnmTangentialProj I_M I_N φ Q x := by
  simp [ssnmTangentialProj_def]

@[simp] theorem ssnmTangentialProj_smul (φ : M → N) (c : ℝ) (P : Π y : N, TangentSpace I_N y)
    (x : M) : ssnmTangentialProj I_M I_N φ (c • P) x = c • ssnmTangentialProj I_M I_N φ P x := by
  simp [ssnmTangentialProj_def]

/-- Vanishing of `P^⊤(x)` is equivalent to `P(φ x) ∈ (dφ_x(T_x M))ᗮ`. -/
theorem ssnmTangentialProj_eq_zero_iff (φ : M → N) (P : Π y : N, TangentSpace I_N y) (x : M) :
    ssnmTangentialProj I_M I_N φ P x = 0 ↔
      P (φ x) ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ := by
  rw [Submodule.mem_orthogonal]
  constructor
  · rintro h _ ⟨u, rfl⟩
    change ⟪mfderiv I_M I_N φ x u, P (φ x)⟫_ℝ = 0
    rw [← inner_ssnmTangentialProj, h, inner_zero_right]
  · intro h
    refine ext_inner_right ℝ fun u ↦ ?_
    rw [inner_zero_left]
    conv_lhs => rw [real_inner_comm, inner_ssnmTangentialProj]
    exact h (mfderiv I_M I_N φ x u) (LinearMap.mem_range_self _ u)

end TangentialDef

variable {I_M I_N}

theorem ssnmNormalProj_def (φ : M → N) (P : Π y : N, TangentSpace I_N y) (x : M) :
    ssnmNormalProj I_M I_N φ P x =
      (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ.starProjection (P (φ x)) := by rfl

@[simp] theorem ssnmNormalProj_zero (φ : M → N) (x : M) :
    ssnmNormalProj I_M I_N φ (0 : Π y : N, TangentSpace I_N y) x = 0 := by simp [ssnmNormalProj_def]

@[simp] theorem ssnmNormalProj_add (φ : M → N) (P Q : Π y : N, TangentSpace I_N y) (x : M) :
    ssnmNormalProj I_M I_N φ (P + Q) x =
      ssnmNormalProj I_M I_N φ P x + ssnmNormalProj I_M I_N φ Q x := by
  simp only [ssnmNormalProj_def, Pi.add_apply, map_add]

@[simp] theorem ssnmNormalProj_neg (φ : M → N) (P : Π y : N, TangentSpace I_N y) (x : M) :
    ssnmNormalProj I_M I_N φ (-P) x = -ssnmNormalProj I_M I_N φ P x := by
  simp only [ssnmNormalProj_def, Pi.neg_apply, map_neg]

@[simp] theorem ssnmNormalProj_sub (φ : M → N) (P Q : Π y : N, TangentSpace I_N y) (x : M) :
    ssnmNormalProj I_M I_N φ (P - Q) x =
      ssnmNormalProj I_M I_N φ P x - ssnmNormalProj I_M I_N φ Q x := by
  simp only [ssnmNormalProj_def, Pi.sub_apply, map_sub]

@[simp] theorem ssnmNormalProj_smul (φ : M → N) (c : ℝ) (P : Π y : N, TangentSpace I_N y)
    (x : M) : ssnmNormalProj I_M I_N φ (c • P) x = c • ssnmNormalProj I_M I_N φ P x := by
  simp only [ssnmNormalProj_def, Pi.smul_apply, map_smul]

/-- `ssnmNormalProj` takes values in the normal space `(dφ_x(T_x M))ᗮ`. -/
theorem ssnmNormalProj_mem_orthogonal (φ : M → N) (P : Π y : N, TangentSpace I_N y) (x : M) :
    ssnmNormalProj I_M I_N φ P x ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ :=
  Submodule.starProjection_apply_mem _ _

@[simp] theorem inner_ssnmNormalProj_mfderiv_eq_zero (φ : M → N) (P : Π y : N, TangentSpace I_N y)
    (x : M) (w : TangentSpace I_M x) :
    ⟪ssnmNormalProj I_M I_N φ P x, mfderiv I_M I_N φ x w⟫_ℝ = 0 := by
  rw [real_inner_comm]
  exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ w)
    (ssnmNormalProj_mem_orthogonal φ P x)

/-- Pairing any normal vector `ν ∈ (dφ_x(T_x M))ᗮ` with `P^⊥(x)` equals `⟪ν, P(φ x)⟫`. -/
theorem inner_ssnmNormalProj_eq_inner (φ : M → N) (P : Π y : N, TangentSpace I_N y) {x : M}
    {ν : TangentSpace I_N (φ x)}
    (hν : ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ) :
    ⟪ν, ssnmNormalProj I_M I_N φ P x⟫_ℝ = ⟪ν, P (φ x)⟫_ℝ := by
  conv_lhs =>
    rw [ssnmNormalProj_def, real_inner_comm, Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hν, real_inner_comm]

/-- If `P(φ x)` is already normal to `dφ_x(T_x M)`, then `P^⊥(x) = P(φ x)`. -/
theorem ssnmNormalProj_eq_self_of_mem_orthogonal (φ : M → N) (P : Π y : N, TangentSpace I_N y)
    {x : M} (hP : P (φ x) ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ) :
    ssnmNormalProj I_M I_N φ P x = P (φ x) := Submodule.starProjection_eq_self_iff.mpr hP

/-- If `P(φ x)` lies in `dφ_x(T_x M)`, then `P^⊥(x) = 0`. -/
theorem ssnmNormalProj_of_mem_range (φ : M → N) (P : Π y : N, TangentSpace I_N y) {x : M}
    (hP : P (φ x) ∈ LinearMap.range (mfderiv I_M I_N φ x).toLinearMap) :
    ssnmNormalProj I_M I_N φ P x = 0 := Submodule.starProjection_orthogonal_apply_eq_zero hP

section IsometricSplitting

variable [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)] [FiniteDimensional ℝ E_N]

/-- For an isometric immersion `φ : M → N`, `dφ_x(P^⊤ x)` is the orthogonal projection of
`P(φ x)` onto `dφ_x(T_x M)`. -/
theorem mfderiv_ssnmTangentialProj_eq_starProjection {r : ℕ∞ω} {φ : M → N}
    (hφ : IsIsometricImmersion I_M I_N r φ) (P : Π y : N, TangentSpace I_N y) (x : M) :
    mfderiv I_M I_N φ x (ssnmTangentialProj I_M I_N φ P x) =
      (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap).starProjection (P (φ x)) := by
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (K := LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)
    (LinearMap.mem_range_self _ _) ?_).symm
  rintro _ ⟨u, rfl⟩
  change ⟪P (φ x) - mfderiv I_M I_N φ x (ssnmTangentialProj I_M I_N φ P x),
    mfderiv I_M I_N φ x u⟫_ℝ = 0
  rw [inner_sub_left, hφ.inner_mfderiv, real_inner_comm (mfderiv I_M I_N φ x u) (P (φ x)),
    ← inner_ssnmTangentialProj, real_inner_comm (ssnmTangentialProj I_M I_N φ P x) u, sub_self]

/-- **Tangential–normal generator splitting**: `dφ_x(P^⊤ x) + P^⊥(x) = P(φ x)`. -/
theorem mfderiv_ssnmTangentialProj_add_ssnmNormalProj {r : ℕ∞ω} {φ : M → N}
    (hφ : IsIsometricImmersion I_M I_N r φ) (P : Π y : N, TangentSpace I_N y) (x : M) :
    mfderiv I_M I_N φ x (ssnmTangentialProj I_M I_N φ P x) + ssnmNormalProj I_M I_N φ P x =
      P (φ x) := by
  rw [mfderiv_ssnmTangentialProj_eq_starProjection hφ, ssnmNormalProj_def,
    Submodule.starProjection_add_starProjection_orthogonal]

/-- Uniqueness of the orthogonal splitting `P(φ x) = dφ_x u + ν` with `ν ∈ (dφ_x(T_x M))ᗮ`. -/
theorem eq_ssnmTangentialProj_and_ssnmNormalProj_of_add {r : ℕ∞ω} {φ : M → N}
    (hφ : IsIsometricImmersion I_M I_N r φ) {P : Π y : N, TangentSpace I_N y} {x : M}
    {u : TangentSpace I_M x} {ν : TangentSpace I_N (φ x)}
    (hν : ν ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ)
    (hsum : mfderiv I_M I_N φ x u + ν = P (φ x)) :
    u = ssnmTangentialProj I_M I_N φ P x ∧ ν = ssnmNormalProj I_M I_N φ P x := by
  have hu : u = ssnmTangentialProj I_M I_N φ P x := by
    refine ext_inner_right ℝ fun w ↦ ?_
    conv_rhs => rw [real_inner_comm, inner_ssnmTangentialProj]
    have hmem : mfderiv I_M I_N φ x w ∈ LinearMap.range (mfderiv I_M I_N φ x).toLinearMap :=
      ⟨w, rfl⟩
    rw [← hφ.inner_mfderiv x, ← hsum, inner_add_right,
      Submodule.inner_right_of_mem_orthogonal hmem hν, add_zero,
      real_inner_comm (mfderiv I_M I_N φ x u)]
  refine ⟨hu, ?_⟩
  have hsplit := mfderiv_ssnmTangentialProj_add_ssnmNormalProj hφ P x
  rw [← hu] at hsplit
  exact add_left_cancel (hsum.trans hsplit.symm)

/-- **Pythagorean norm identity**: `‖P(φ x)‖² = ‖P^⊤(x)‖² + ‖P^⊥(x)‖²`. -/
theorem norm_sq_eq_norm_sq_ssnmTangentialProj_add_ssnmNormalProj {r : ℕ∞ω} {φ : M → N}
    (hφ : IsIsometricImmersion I_M I_N r φ) (P : Π y : N, TangentSpace I_N y) (x : M) :
    ‖P (φ x)‖ ^ 2 =
      ‖ssnmTangentialProj I_M I_N φ P x‖ ^ 2 + ‖ssnmNormalProj I_M I_N φ P x‖ ^ 2 := by
  have horth : ⟪mfderiv I_M I_N φ x (ssnmTangentialProj I_M I_N φ P x),
      ssnmNormalProj I_M I_N φ P x⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_ssnmNormalProj_mfderiv_eq_zero]
  conv_lhs => rw [← mfderiv_ssnmTangentialProj_add_ssnmNormalProj hφ P x]
  rw [norm_add_sq_real, horth, mul_zero, add_zero, hφ.norm_mfderiv]

/-- Smoothness (`C^n`) of the tangential projection `P^⊤`. -/
theorem contMDiff_ssnmTangentialProj {n : ℕ∞ω} [IsManifold I_M 1 M] [IsManifold I_N 1 N]
    [IsManifold I_M (n + 1) M]
    [IsContMDiffRiemannianBundle I_M n E_M (fun x : M ↦ TangentSpace I_M x)]
    [IsContMDiffRiemannianBundle I_N n E_N (fun y : N ↦ TangentSpace I_N y)]
    {φ : M → N} (hφ : ContMDiff I_M I_N (n + 1) φ)
    {P : Π y : N, TangentSpace I_N y} (hP : CMDiff n (T% P)) :
    CMDiff n (T% (ssnmTangentialProj I_M I_N φ P)) :=
  hφ.mfderiv_adjoint_apply (hP.comp (hφ.of_le le_self_add))

/-- Smoothness (`C^n`) of the normal projection `P^⊥` in the pullback bundle `φ *ᵖ TN`. -/
theorem contMDiff_ssnmNormalProj {n : ℕ∞ω} [IsManifold I_M 1 M] [IsManifold I_N 1 N]
    [IsManifold I_M (n + 1) M] [IsManifold I_N (n + 1) N]
    [IsContMDiffRiemannianBundle I_M n E_M (fun x : M ↦ TangentSpace I_M x)]
    [IsContMDiffRiemannianBundle I_N n E_N (fun y : N ↦ TangentSpace I_N y)]
    {K : Type*} [FunLike K M N] [ContinuousMapClass K M N] {φ : K}
    (hφ : IsIsometricImmersion I_M I_N (n + 1) φ)
    {P : Π y : N, TangentSpace I_N y} (hP : CMDiff n (T% P)) :
    ContMDiff I_M (I_M.prod 𝓘(ℝ, E_N)) n
      (fun x ↦ TotalSpace.mk' E_N (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) x
        (ssnmNormalProj I_M I_N φ P x)) := by
  have : IsManifold I_M n M := IsManifold.of_le (n := n + 1) le_self_add
  have : IsManifold I_N n N := IsManifold.of_le (n := n + 1) le_self_add
  have : ContMDiffVectorBundle n E_M (TangentSpace I_M : M → Type _) I_M :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle n E_N (TangentSpace I_N : N → Type _) I_N :=
    TangentBundle.contMDiffVectorBundle
  have hPpb : ContMDiff I_M (I_M.prod 𝓘(ℝ, E_N)) n
      (fun x ↦ TotalSpace.mk' E_N (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) x
        (P (φ x))) :=
    (Bundle.Pullback.contMDiff_iff φ (hφ.contMDiff.of_le le_self_add)).mpr
      ⟨contMDiff_id, hP.comp (hφ.contMDiff.of_le le_self_add)⟩
  have hPtop : CMDiff n (T% (ssnmTangentialProj I_M I_N φ P)) :=
    contMDiff_ssnmTangentialProj hφ.contMDiff hP
  have hdφPtop : ContMDiff I_M (I_M.prod 𝓘(ℝ, E_N)) n
      (fun x ↦ TotalSpace.mk' E_N (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) x
        (mfderiv I_M I_N φ x (ssnmTangentialProj I_M I_N φ P x))) :=
    (Bundle.Pullback.contMDiff_iff φ (hφ.contMDiff.of_le le_self_add)).mpr
      ⟨contMDiff_id, (hφ.contMDiff.contMDiff_tangentMap (m := n) le_rfl).comp hPtop⟩
  refine (hPpb.sub_section hdφPtop).congr fun x ↦ ?_
  have hsub : P (φ x) - mfderiv I_M I_N φ x (ssnmTangentialProj I_M I_N φ P x) =
      ssnmNormalProj I_M I_N φ P x :=
    sub_eq_of_eq_add' (mfderiv_ssnmTangentialProj_add_ssnmNormalProj hφ P x).symm
  exact congrArg (TotalSpace.mk' E_N (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) x)
    hsub.symm

/-- Smoothness (`C^∞`) of the induced Agashe–Chafle connection generated by `P^⊤` on `M`. -/
theorem contMDiffCovariantDerivative_ssnmTangentialProj [T2Space M] [IsManifold I_M ∞ M]
    [IsManifold I_N 1 N]
    [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
    [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]
    {φ : M → N} (hφ : ContMDiff I_M I_N ∞ φ)
    {P : Π y : N, TangentSpace I_N y} (hP : CMDiff ∞ (T% P)) :
    ContMDiffCovariantDerivative
      (semiSymmetricNonMetricConnection I_M M (ssnmTangentialProj I_M I_N φ P)) ∞ := by
  have : IsManifold I_M (∞ + 1) M := by simpa using ‹IsManifold I_M ∞ M›
  exact contMDiffCovariantDerivative_semiSymmetricNonMetricConnection
    (contMDiff_ssnmTangentialProj (n := ∞) (by simpa using hφ) hP)

end IsometricSplitting

end GeneratorSplitting

/-! ### Section 2: Pullback SSNM derivative, induced shape operator, Gauss & Weingarten -/

private lemma christoffelForm_semiSymmetricNonMetricConnection
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
    (P : Π x : M, TangentSpace I x) {y : M}
    (e : Trivialization E (TotalSpace.proj : TangentBundle I M → M)) [MemTrivializationAtlas e]
    (hy : y ∈ e.baseSet) (v : TangentSpace I y) :
    christoffelForm (Module.finBasis ℝ E)
        ((semiSymmetricNonMetricConnection I M P).isCovariantDerivativeOn (s := e.baseSet)) y v =
      christoffelForm (Module.finBasis ℝ E)
        ((leviCivitaConnection I M).isCovariantDerivativeOn (s := e.baseSet)) y v +
        semiSymmetricNonMetricOneForm I P y v := by
  set b := Module.finBasis ℝ E
  rw [christoffelForm_apply b _ hy, christoffelForm_apply b _ hy]
  have hpt (i) : semiSymmetricNonMetricConnection I M P (e.localFrame b i) y =
      leviCivitaConnection I M (e.localFrame b i) y +
        semiSymmetricNonMetricOneForm I P y (e.localFrame b i y) := by
    ext w
    rw [semiSymmetricNonMetricConnection_apply, add_apply, semiSymmetricNonMetricOneForm_apply]
  simp_rw [hpt, smul_add, Finset.sum_add_distrib, ← map_smul]
  congr 1
  rw [← map_sum]
  have hexp := e.eq_sum_localFrameCoeff_smul (I := I) (b := b) (s := FiberBundle.extend E v) hy
  rw [FiberBundle.extend_apply_self] at hexp
  rw [← hexp]

section PullbackSSNM

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] (I_N : ModelWithCorners ℝ E_N H_N)
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]

/-- The **pullback Agashe–Chafle covariant derivative** along `φ : M → N`:
`∇̃^φ_u V = ∇̄^φ_u V + ⟪V x, P(φ x)⟫ • dφ_x u`. -/
def pullbackSSNMGrad {K : Type*} [FunLike K M N] [ContinuousMapClass K M N] (φ : K)
    (P : Π y : N, TangentSpace I_N y) (V : Π y : M, TangentSpace I_N (φ y)) (x : M)
    (u : TangentSpace I_M x) : TangentSpace I_N (φ x) :=
  pullbackCovDeriv I_M I_N φ V x u + ⟪V x, P (φ x)⟫_ℝ • mfderiv I_M I_N φ x u

variable {I_M I_N}

theorem pullbackSSNMGrad_def {K : Type*} [FunLike K M N] [ContinuousMapClass K M N] (φ : K)
    (P : Π y : N, TangentSpace I_N y) (V : Π y : M, TangentSpace I_N (φ y)) (x : M)
    (u : TangentSpace I_M x) :
    pullbackSSNMGrad I_M I_N φ P V x u =
      pullbackCovDeriv I_M I_N φ V x u + ⟪V x, P (φ x)⟫_ℝ • mfderiv I_M I_N φ x u := by rfl

@[simp] theorem pullbackSSNMGrad_zero_generator {K : Type*} [FunLike K M N]
    [ContinuousMapClass K M N] (φ : K) (V : Π y : M, TangentSpace I_N (φ y)) (x : M)
    (u : TangentSpace I_M x) :
    pullbackSSNMGrad I_M I_N φ (0 : Π y : N, TangentSpace I_N y) V x u =
      pullbackCovDeriv I_M I_N φ V x u := by simp [pullbackSSNMGrad_def]

@[simp] theorem pullbackSSNMGrad_add_dir {K : Type*} [FunLike K M N] [ContinuousMapClass K M N]
    (φ : K) (P : Π y : N, TangentSpace I_N y) (V : Π y : M, TangentSpace I_N (φ y)) (x : M)
    (u₁ u₂ : TangentSpace I_M x) :
    pullbackSSNMGrad I_M I_N φ P V x (u₁ + u₂) =
      pullbackSSNMGrad I_M I_N φ P V x u₁ + pullbackSSNMGrad I_M I_N φ P V x u₂ := by
  simp only [pullbackSSNMGrad_def, pullbackCovDeriv_add_dir, map_add, smul_add]; abel

@[simp] theorem pullbackSSNMGrad_smul_dir {K : Type*} [FunLike K M N] [ContinuousMapClass K M N]
    (φ : K) (P : Π y : N, TangentSpace I_N y) (V : Π y : M, TangentSpace I_N (φ y)) (x : M)
    (c : ℝ) (u : TangentSpace I_M x) :
    pullbackSSNMGrad I_M I_N φ P V x (c • u) = c • pullbackSSNMGrad I_M I_N φ P V x u := by
  simp only [pullbackSSNMGrad_def, pullbackCovDeriv_smul_dir, map_smul, smul_add, smul_comm c]

@[simp] theorem pullbackSSNMGrad_zero_dir {K : Type*} [FunLike K M N] [ContinuousMapClass K M N]
    (φ : K) (P : Π y : N, TangentSpace I_N y) (V : Π y : M, TangentSpace I_N (φ y)) (x : M) :
    pullbackSSNMGrad I_M I_N φ P V x 0 = 0 := by simp [pullbackSSNMGrad_def]

/-- `pullbackSSNMGrad` agrees with `(semiSymmetricNonMetricConnection I_N N P).pullback I_M φ`
on every differentiable section of `φ *ᵖ TangentSpace I_N`. -/
theorem pullback_semiSymmetricNonMetricConnection_apply {K : Type*} [FunLike K M N]
    [ContinuousMapClass K M N] (φ : K) (P : Π y : N, TangentSpace I_N y) {x : M}
    (hf : MDifferentiableAt I_M I_N φ x)
    {V : Π y : M, ((φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y}
    (hV : MDifferentiableAt I_M (I_M.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (V y))
      x)
    (u : TangentSpace I_M x) :
    ((semiSymmetricNonMetricConnection I_N N P).pullback I_M φ) V x u =
      pullbackSSNMGrad I_M I_N φ P V x u := by
  let _ : IsManifold I_N 2 N := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold I_N (1 + 1) N := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle 1 E_N (TangentSpace I_N : N → Type _) I_N :=
    TangentBundle.contMDiffVectorBundle
  set e := trivializationAt E_N (TangentSpace I_N : N → Type _) (φ x)
  have hx : φ x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace I_N) _
  let V' : Π y : M, TangentSpace I_N (φ y) := V
  have hframe := christoffelForm_semiSymmetricNonMetricConnection P e hx (V' x)
  have hAC := continuousLinearMapAt_pullback_apply
    (semiSymmetricNonMetricConnection I_N N P) φ e hx hf hV u
  have hLC := continuousLinearMapAt_pullback_apply (leviCivitaConnection I_N N) φ e hx hf hV u
  have hclm : e.continuousLinearMapAt ℝ (φ x)
        (((semiSymmetricNonMetricConnection I_N N P).pullback I_M φ) V x u) =
      e.continuousLinearMapAt ℝ (φ x) (pullbackSSNMGrad I_M I_N φ P V' x u) := by
    let lhs_LC : TangentSpace I_N (φ x) := ((leviCivitaConnection I_N N).pullback I_M φ) V x u
    rw [pullbackSSNMGrad_def, pullbackCovDeriv_def]
    change _ = e.continuousLinearMapAt ℝ (φ x)
      (lhs_LC + ⟪V' x, P (φ x)⟫_ℝ • mfderiv I_M I_N φ x u)
    rw [map_add, hAC, show e.continuousLinearMapAt ℝ (φ x) lhs_LC = _ from hLC, hframe,
      add_apply, map_add, semiSymmetricNonMetricOneForm_apply, map_smul]
    abel
  apply (e.continuousLinearEquivAt ℝ (φ x) hx).injective
  simpa only [Bundle.Trivialization.coe_continuousLinearEquivAt_eq _ hx] using hclm

end PullbackSSNM

section GaussAndWeingarten

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]

/-- The induced connection on `(M, g)` is semi-symmetric with generator `P^⊤`. -/
theorem isSemiSymmetric_ssnmTangentialProj [IsManifold I_M 2 M]
    [IsContMDiffRiemannianBundle I_M 1 E_M (fun x : M ↦ TangentSpace I_M x)]
    (φ : M → N) (P : Π y : N, TangentSpace I_N y) :
    (semiSymmetricNonMetricConnection I_M M (ssnmTangentialProj I_M I_N φ P)).IsSemiSymmetric
      (ssnmTangentialProj I_M I_N φ P) :=
  semiSymmetricNonMetricConnection_isSemiSymmetric (ssnmTangentialProj I_M I_N φ P)

/-- The induced connection on `(M, g)` coincides with the Levi-Civita connection `∇̊^M` iff
`P^⊤ = 0`, equivalently `P` is everywhere normal along `φ`. -/
theorem semiSymmetricNonMetricConnection_ssnmTangentialProj_eq_leviCivita_iff
    [IsManifold I_M 2 M]
    [IsContMDiffRiemannianBundle I_M 1 E_M (fun x : M ↦ TangentSpace I_M x)]
    (φ : M → N) (P : Π y : N, TangentSpace I_N y) :
    semiSymmetricNonMetricConnection I_M M (ssnmTangentialProj I_M I_N φ P) =
        leviCivitaConnection I_M M ↔
      ssnmTangentialProj I_M I_N φ P = 0 := by
  refine ⟨fun heq ↦ funext fun x ↦ ?_, fun h0 ↦ by rw [h0, semiSymmetricNonMetricConnection_zero]⟩
  by_cases hdim : Module.finrank ℝ (TangentSpace I_M x) = 0
  · have : Subsingleton (TangentSpace I_M x) := Module.finrank_zero_iff.mp hdim
    exact Subsingleton.elim _ _
  · have hpos : 0 < Module.finrank ℝ (TangentSpace I_M x) := Nat.pos_of_ne_zero hdim
    let e : TangentSpace I_M x := stdOrthonormalBasis ℝ (TangentSpace I_M x) ⟨0, hpos⟩
    have he_norm : ‖e‖ = 1 := (stdOrthonormalBasis ℝ (TangentSpace I_M x)).orthonormal.1 ⟨0, hpos⟩
    have h0 := congrArg (fun C ↦ C (FiberBundle.extend E_M (ssnmTangentialProj I_M I_N φ P x)) x e)
      heq
    rw [semiSymmetricNonMetricConnection_apply, FiberBundle.extend_apply_self, add_eq_left,
      real_inner_self_eq_norm_sq, smul_eq_zero] at h0
    rcases h0 with hnorm | he0
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    · rw [he0, norm_zero] at he_norm; norm_num at he_norm

variable (I_M I_N)
variable [IsManifold I_N ∞ N]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]
  [I_M.Boundaryless] [T2Space M] [IsManifold I_M ∞ M]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]

/-- The **induced shape operator** `Ã_ν : T_x M →ₗ[ℝ] T_x M` at `ν ∈ T_{φ x} N`:
`Ã_ν = A_ν - ⟪ν, P^⊥(x)⟫ • id`. -/
def ssnmShapeOperator (φ : M → N) (P : Π y : N, TangentSpace I_N y) (x : M)
    (ν : TangentSpace I_N (φ x)) : TangentSpace I_M x →ₗ[ℝ] TangentSpace I_M x :=
  immersionShapeOperator I_M I_N φ x ν -
    ⟪ν, ssnmNormalProj I_M I_N φ P x⟫_ℝ • LinearMap.id

variable {I_M I_N}

theorem ssnmShapeOperator_def (φ : M → N) (P : Π y : N, TangentSpace I_N y) (x : M)
    (ν : TangentSpace I_N (φ x)) :
    ssnmShapeOperator I_M I_N φ P x ν =
      immersionShapeOperator I_M I_N φ x ν -
        ⟪ν, ssnmNormalProj I_M I_N φ P x⟫_ℝ • LinearMap.id := by rfl

@[simp] theorem ssnmShapeOperator_apply (φ : M → N) (P : Π y : N, TangentSpace I_N y) (x : M)
    (ν : TangentSpace I_N (φ x)) (u : TangentSpace I_M x) :
    ssnmShapeOperator I_M I_N φ P x ν u =
      immersionShapeOperator I_M I_N φ x ν u -
        ⟪ν, ssnmNormalProj I_M I_N φ P x⟫_ℝ • u := by simp [ssnmShapeOperator_def]

@[simp] theorem ssnmShapeOperator_zero_generator (φ : M → N) (x : M) (ν : TangentSpace I_N (φ x)) :
    ssnmShapeOperator I_M I_N φ (0 : Π y : N, TangentSpace I_N y) x ν =
      immersionShapeOperator I_M I_N φ x ν := by simp [ssnmShapeOperator_def]

/-- Metric-pairing formula: `⟪Ã_ν u, w⟫ = ⟪II_φ(x)(u, w), ν⟫ - ⟪ν, P^⊥(x)⟫ ⟪u, w⟫`. -/
theorem inner_ssnmShapeOperator_apply {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x)
    (P : Π y : N, TangentSpace I_N y) (ν : TangentSpace I_N (φ x)) (u w : TangentSpace I_M x) :
    ⟪ssnmShapeOperator I_M I_N φ P x ν u, w⟫_ℝ =
      ⟪TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x u w, ν⟫_ℝ -
        ⟪ν, ssnmNormalProj I_M I_N φ P x⟫_ℝ * ⟪u, w⟫_ℝ := by
  rw [ssnmShapeOperator_apply, inner_sub_left, real_inner_smul_left,
    inner_immersionShapeOperator_apply hφ]

/-- Self-adjointness of `ssnmShapeOperator`: `⟪Ã_ν u, w⟫ = ⟪u, Ã_ν w⟫`. -/
theorem inner_ssnmShapeOperator_comm {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x)
    (P : Π y : N, TangentSpace I_N y) (ν : TangentSpace I_N (φ x)) (u w : TangentSpace I_M x) :
    ⟪ssnmShapeOperator I_M I_N φ P x ν u, w⟫_ℝ =
      ⟪u, ssnmShapeOperator I_M I_N φ P x ν w⟫_ℝ := by
  rw [inner_ssnmShapeOperator_apply hφ]
  conv_rhs => rw [real_inner_comm, inner_ssnmShapeOperator_apply hφ]
  rw [TauCeti.Manifold.manifoldSecondFundamentalForm_symm hφ, real_inner_comm w u]

@[simp] theorem ssnmShapeOperator_add (φ : M → N) (P : Π y : N, TangentSpace I_N y) (x : M)
    (ν₁ ν₂ : TangentSpace I_N (φ x)) :
    ssnmShapeOperator I_M I_N φ P x (ν₁ + ν₂) =
      ssnmShapeOperator I_M I_N φ P x ν₁ + ssnmShapeOperator I_M I_N φ P x ν₂ := by
  ext u
  simp only [LinearMap.add_apply, ssnmShapeOperator_apply, immersionShapeOperator_add,
    inner_add_left, add_smul]
  abel

@[simp] theorem ssnmShapeOperator_smul (φ : M → N) (P : Π y : N, TangentSpace I_N y) (x : M)
    (c : ℝ) (ν : TangentSpace I_N (φ x)) :
    ssnmShapeOperator I_M I_N φ P x (c • ν) = c • ssnmShapeOperator I_M I_N φ P x ν := by
  ext u
  simp only [LinearMap.smul_apply, ssnmShapeOperator_apply, immersionShapeOperator_smul,
    real_inner_smul_left, smul_sub, smul_smul]

@[simp] theorem ssnmShapeOperator_zero (φ : M → N) (P : Π y : N, TangentSpace I_N y) (x : M) :
    ssnmShapeOperator I_M I_N φ P x 0 = 0 := by
  simpa using ssnmShapeOperator_smul (I_M := I_M) (I_N := I_N) φ P x 0 0

@[simp] theorem ssnmShapeOperator_neg (φ : M → N) (P : Π y : N, TangentSpace I_N y) (x : M)
    (ν : TangentSpace I_N (φ x)) :
    ssnmShapeOperator I_M I_N φ P x (-ν) = -ssnmShapeOperator I_M I_N φ P x ν := by
  simpa using ssnmShapeOperator_smul (I_M := I_M) (I_N := I_N) φ P x (-1) ν

@[simp] theorem ssnmShapeOperator_sub (φ : M → N) (P : Π y : N, TangentSpace I_N y) (x : M)
    (ν₁ ν₂ : TangentSpace I_N (φ x)) :
    ssnmShapeOperator I_M I_N φ P x (ν₁ - ν₂) =
      ssnmShapeOperator I_M I_N φ P x ν₁ - ssnmShapeOperator I_M I_N φ P x ν₂ := by
  rw [sub_eq_add_neg, ssnmShapeOperator_add, ssnmShapeOperator_neg, sub_eq_add_neg]

/-- Tangential vectors lie in the kernel of `ν ↦ Ã_ν`. -/
theorem ssnmShapeOperator_of_mem_range {φ : M → N} (P : Π y : N, TangentSpace I_N y) {x : M}
    {ν : TangentSpace I_N (φ x)} (hν : ν ∈ LinearMap.range (mfderiv I_M I_N φ x).toLinearMap) :
    ssnmShapeOperator I_M I_N φ P x ν = 0 := by
  rcases hν with ⟨w, rfl⟩
  rw [ssnmShapeOperator_def, immersionShapeOperator_of_mem_range (LinearMap.mem_range_self _ w),
    real_inner_comm]
  simp only [ContinuousLinearMap.coe_coe, inner_ssnmNormalProj_mfderiv_eq_zero, zero_smul, sub_zero]

/-- **Gauss formula for Agashe–Chafle semi-symmetric non-metric connections**:
`∇̃^φ_u (dφ(W)) = dφ_x(∇̃^M_u W) + II_φ(x)(u, W x)`. -/
theorem pullbackSSNMGrad_mfderiv_eq_add_secondFundamentalForm
    {K : Type*} [FunLike K M N] [ContinuousMapClass K M N] {φ : K}
    (hφ : IsIsometricImmersion I_M I_N 2 φ) (P : Π y : N, TangentSpace I_N y) {x : M}
    {W : Π y : M, TangentSpace I_M y} (hW : MDiffAt (T% W) x) (u : TangentSpace I_M x) :
    pullbackSSNMGrad I_M I_N φ P (fun y ↦ mfderiv I_M I_N φ y (W y)) x u =
      mfderiv I_M I_N φ x
          (semiSymmetricNonMetricConnection I_M M (ssnmTangentialProj I_M I_N φ P) W x u) +
        TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x u (W x) := by
  let _ : IsManifold I_M 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I_M 1 E_M (fun y : M ↦ TangentSpace I_M y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rw [pullbackSSNMGrad_def,
    pullback_leviCivitaConnection_mfderiv_eq_add_manifoldSecondFundamentalForm hφ hW u,
    semiSymmetricNonMetricConnection_apply, map_add, map_smul, inner_ssnmTangentialProj]
  abel

/-- The tangential component of `pullbackSSNMGrad` on `dφ(W)` is `dφ_x(∇̃^M_u W)`. -/
theorem starProjection_pullbackSSNMGrad_mfderiv
    {K : Type*} [FunLike K M N] [ContinuousMapClass K M N] {φ : K}
    (hφ : IsIsometricImmersion I_M I_N 2 φ) (P : Π y : N, TangentSpace I_N y) {x : M}
    {W : Π y : M, TangentSpace I_M y} (hW : MDiffAt (T% W) x) (u : TangentSpace I_M x) :
    (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap).starProjection
        (pullbackSSNMGrad I_M I_N φ P (fun y ↦ mfderiv I_M I_N φ y (W y)) x u) =
      mfderiv I_M I_N φ x
        (semiSymmetricNonMetricConnection I_M M (ssnmTangentialProj I_M I_N φ P) W x u) := by
  have hnorm0 : (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap).starProjection
      (TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x u (W x)) = 0 :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem _) fun w hw ↦ by
      rw [sub_zero]
      exact (Submodule.mem_orthogonal' _ _).mp
        (TauCeti.Manifold.manifoldSecondFundamentalForm_mem_orthogonal φ x u _) w hw
  have hmem : mfderiv I_M I_N φ x
        (semiSymmetricNonMetricConnection I_M M (ssnmTangentialProj I_M I_N φ P) W x u) ∈
      LinearMap.range (mfderiv I_M I_N φ x).toLinearMap := ⟨_, rfl⟩
  rw [pullbackSSNMGrad_mfderiv_eq_add_secondFundamentalForm hφ P hW u, map_add, hnorm0, add_zero,
    Submodule.starProjection_eq_self_iff.mpr hmem]

/-- **Invariance of the second fundamental form**: the normal component of `pullbackSSNMGrad` on
`dφ(W)` agrees with `II_φ(x)(u, W x)`. -/
theorem starProjection_orthogonal_pullbackSSNMGrad_mfderiv
    {K : Type*} [FunLike K M N] [ContinuousMapClass K M N] {φ : K}
    (hφ : IsIsometricImmersion I_M I_N 2 φ) (P : Π y : N, TangentSpace I_N y) {x : M}
    {W : Π y : M, TangentSpace I_M y} (hW : MDiffAt (T% W) x) (u : TangentSpace I_M x) :
    (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ.starProjection
        (pullbackSSNMGrad I_M I_N φ P (fun y ↦ mfderiv I_M I_N φ y (W y)) x u) =
      TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ x u (W x) := by
  have hmem : mfderiv I_M I_N φ x
        (semiSymmetricNonMetricConnection I_M M (ssnmTangentialProj I_M I_N φ P) W x u) ∈
      LinearMap.range (mfderiv I_M I_N φ x).toLinearMap := ⟨_, rfl⟩
  rw [pullbackSSNMGrad_mfderiv_eq_add_secondFundamentalForm hφ P hW u, map_add,
    Submodule.starProjection_orthogonal_apply_eq_zero hmem, zero_add,
    Submodule.starProjection_eq_self_iff.mpr
      (TauCeti.Manifold.manifoldSecondFundamentalForm_mem_orthogonal _ _ _ _)]

/-- **Weingarten formula for Agashe–Chafle semi-symmetric non-metric connections**:
`∇̃^φ_u V = -dφ_x(Ã_{V x} u) + ∇^⊥_u V` for a differentiable normal section `V`. -/
theorem pullbackSSNMGrad_normal_eq_weingarten
    {φ : C^∞⟮I_M, M; I_N, N⟯} (hφ : IsIsometricImmersion I_M I_N ∞ φ)
    (P : Π y : N, TangentSpace I_N y) {x : M} {V : Π y : M, TangentSpace I_N (φ y)}
    (hV : MDifferentiableAt I_M (I_M.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (V y))
      x)
    (hV_norm : ∀ᶠ y in 𝓝 x, V y ∈ (LinearMap.range (mfderiv I_M I_N φ y).toLinearMap)ᗮ)
    (u : TangentSpace I_M x) :
    pullbackSSNMGrad I_M I_N φ P V x u =
      -mfderiv I_M I_N φ x (ssnmShapeOperator I_M I_N φ P x (V x) u) +
        normalCovDeriv I_M I_N φ V x u := by
  have hwein := pullback_leviCivitaConnection_normal_eq_weingarten hφ hV hV_norm u
  have hinner : ⟪V x, P (φ x)⟫_ℝ = ⟪V x, ssnmNormalProj I_M I_N φ P x⟫_ℝ :=
    (inner_ssnmNormalProj_eq_inner φ P hV_norm.self_of_nhds).symm
  rw [pullbackSSNMGrad_def, hwein, hinner, ssnmShapeOperator_apply, map_sub, map_smul]
  abel

/-- The tangential component of `pullbackSSNMGrad` on a normal section `V` is
`-dφ_x(Ã_{V x} u)`. -/
theorem starProjection_pullbackSSNMGrad_normal
    {φ : C^∞⟮I_M, M; I_N, N⟯} (hφ : IsIsometricImmersion I_M I_N ∞ φ)
    (P : Π y : N, TangentSpace I_N y) {x : M} {V : Π y : M, TangentSpace I_N (φ y)}
    (hV : MDifferentiableAt I_M (I_M.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (V y))
      x)
    (hV_norm : ∀ᶠ y in 𝓝 x, V y ∈ (LinearMap.range (mfderiv I_M I_N φ y).toLinearMap)ᗮ)
    (u : TangentSpace I_M x) :
    (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap).starProjection
        (pullbackSSNMGrad I_M I_N φ P V x u) =
      -mfderiv I_M I_N φ x (ssnmShapeOperator I_M I_N φ P x (V x) u) := by
  have hnorm0 : (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap).starProjection
      (normalCovDeriv I_M I_N φ V x u) = 0 :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem _) fun w hw ↦ by
      rw [sub_zero]
      exact (Submodule.mem_orthogonal' _ _).mp (normalCovDeriv_mem_orthogonal φ V x u) w hw
  have hmem : -mfderiv I_M I_N φ x (ssnmShapeOperator I_M I_N φ P x (V x) u) ∈
      LinearMap.range (mfderiv I_M I_N φ x).toLinearMap :=
    ⟨-(ssnmShapeOperator I_M I_N φ P x (V x) u), by simp⟩
  rw [pullbackSSNMGrad_normal_eq_weingarten hφ P hV hV_norm u, map_add, hnorm0, add_zero,
    Submodule.starProjection_eq_self_iff.mpr hmem]

/-- The normal component of `pullbackSSNMGrad` on a normal section `V` equals `∇^⊥_u V`. -/
theorem starProjection_orthogonal_pullbackSSNMGrad_normal
    {φ : C^∞⟮I_M, M; I_N, N⟯} (hφ : IsIsometricImmersion I_M I_N ∞ φ)
    (P : Π y : N, TangentSpace I_N y) {x : M} {V : Π y : M, TangentSpace I_N (φ y)}
    (hV : MDifferentiableAt I_M (I_M.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N (E := (φ : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (V y))
      x)
    (hV_norm : ∀ᶠ y in 𝓝 x, V y ∈ (LinearMap.range (mfderiv I_M I_N φ y).toLinearMap)ᗮ)
    (u : TangentSpace I_M x) :
    (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ.starProjection
        (pullbackSSNMGrad I_M I_N φ P V x u) =
      normalCovDeriv I_M I_N φ V x u := by
  have hmem : mfderiv I_M I_N φ x (ssnmShapeOperator I_M I_N φ P x (V x) u) ∈
      LinearMap.range (mfderiv I_M I_N φ x).toLinearMap := ⟨_, rfl⟩
  rw [pullbackSSNMGrad_normal_eq_weingarten hφ P hV hV_norm u, map_add, map_neg,
    Submodule.starProjection_orthogonal_apply_eq_zero hmem, neg_zero,
    zero_add, Submodule.starProjection_eq_self_iff.mpr (normalCovDeriv_mem_orthogonal _ _ _ _)]

omit [I_M.Boundaryless] [T2Space M] in
/-- Along a differentiable curve `γ : ℝ → M`, differentiating `W` by `∇̃^Q` adds
`⟪W t, Q (γ t)⟫ • γ'(t)` to the Levi-Civita along-curve derivative. -/
theorem alongCurve_semiSymmetricNonMetricConnection_eq
    (Q : Π y : M, TangentSpace I_M y) {γ : ℝ → M} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I_M γ t) (W : ∀ r, TangentSpace I_M (γ r)) :
    alongCurve (semiSymmetricNonMetricConnection I_M M Q) γ W t =
      alongCurve (leviCivitaConnection I_M M) γ W t +
        ⟪W t, Q (γ t)⟫_ℝ • curveVelocity I_M γ t := by
  let _ : IsManifold I_M 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold I_M (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I_M 1 E_M (fun y : M ↦ TangentSpace I_M y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle 1 E_M (TangentSpace I_M : M → Type _) I_M :=
    TangentBundle.contMDiffVectorBundle
  set e := trivializationAt E_M (TangentSpace I_M) (γ t)
  set b := Module.finBasis ℝ E_M
  have hmem : γ t ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E_M (TangentSpace I_M) _
  have hframe := christoffelForm_semiSymmetricNonMetricConnection Q e hmem (W t)
  have hvel : deriv (extChartAt I_M (γ t) ∘ γ) t =
      e.continuousLinearMapAt ℝ (γ t) (curveVelocity I_M γ t) := by
    rw [← derivWithin_univ, ← curveVelocityWithin_univ]
    exact derivWithin_extChartAt_comp γ hmem uniqueDiffWithinAt_univ
      (hasMFDerivWithinAt_curveVelocityWithin hγ.mdifferentiableWithinAt)
  apply (e.continuousLinearEquivAt ℝ (γ t) hmem).injective
  rw [Bundle.Trivialization.coe_continuousLinearEquivAt_eq _ hmem]
  change e.continuousLinearMapAt ℝ (γ t)
      (alongCurve (semiSymmetricNonMetricConnection I_M M Q) γ W t) =
    e.continuousLinearMapAt ℝ (γ t)
      (alongCurve (leviCivitaConnection I_M M) γ W t + ⟪W t, Q (γ t)⟫_ℝ • curveVelocity I_M γ t)
  rw [← alongCurveWithin_univ, ← alongCurveWithin_univ,
    continuousLinearMapAt_alongCurveWithin _ rfl W, map_add,
    continuousLinearMapAt_alongCurveWithin _ rfl W, derivWithin_univ, derivWithin_univ,
    christoffelMap_apply b _, christoffelMap_apply b _, hvel,
    e.symmL_continuousLinearMapAt (R := ℝ) hmem, e.symmL_continuousLinearMapAt (R := ℝ) hmem,
    hframe, add_apply, map_add, semiSymmetricNonMetricOneForm_apply, map_smul]
  abel

/-- **Gauss formula along curves** for Agashe–Chafle semi-symmetric non-metric connections:
`(D̃^N / dt)(dφ(W)) = dφ(D̃^M W / dt) + II_φ(γ t)(γ'(t), W(t))`. -/
theorem alongCurve_semiSymmetricNonMetricConnection_mfderiv_eq
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ) (P : Π y : N, TangentSpace I_N y)
    {γ : ℝ → M} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I_M γ t)
    {W : ∀ r, TangentSpace I_M (γ r)}
    (hW : DifferentiableAt ℝ (sectionCoord ℝ (F := E_M) γ W (γ t)) t) :
    alongCurve (semiSymmetricNonMetricConnection I_N N P) (φ ∘ γ)
        (fun r ↦ mfderiv I_M I_N φ (γ r) (W r)) t =
      mfderiv I_M I_N φ (γ t)
          (alongCurve (semiSymmetricNonMetricConnection I_M M (ssnmTangentialProj I_M I_N φ P))
            γ W t) +
        TauCeti.Manifold.manifoldSecondFundamentalForm I_M I_N φ (γ t)
          (curveVelocity I_M γ t) (W t) := by
  have hφd : MDifferentiableAt I_M I_N φ (γ t) := hφ.mdifferentiableAt (by norm_num) (γ t)
  have hvel : curveVelocity I_N (φ ∘ γ) t = mfderiv I_M I_N φ (γ t) (curveVelocity I_M γ t) := by
    rw [← curveVelocityWithin_univ, ← curveVelocityWithin_univ]
    exact curveVelocityWithin_map hφd uniqueDiffWithinAt_univ hγ.mdifferentiableWithinAt
  rw [alongCurve_semiSymmetricNonMetricConnection_eq P (hφd.comp t hγ) _,
    alongCurve_semiSymmetricNonMetricConnection_eq (ssnmTangentialProj I_M I_N φ P) hγ W,
    alongCurve_mfderiv_eq_mfderiv_alongCurve_add_secondFundamentalForm hφ hγ hW,
    hvel, inner_ssnmTangentialProj, map_add, map_smul]
  abel

end GaussAndWeingarten

end CovariantDerivative

end
