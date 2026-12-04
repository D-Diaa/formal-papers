module

public import PaperLib.Geometry.DifferentialGeometry.MeanCurvature
public import PaperLib.Geometry.MinimalSurface.SubmanifoldMeanCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Immersion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Self-Shrinkers, Drift Laplacian, and Spherical Mean Curvature Bridge

standard Lean axioms Riemannian geometry of Euclidean isometric immersions and self-shrinkers:
tangential and
normal decompositions of the position vector, the drift Laplacian, fundamental Euclidean immersion
and self-shrinker differential identities, the mean-curvature bridge for submanifolds of a round
sphere of radius $R$, and flat Euclidean positive and negative witnesses.

## Main declarations

- `TauCeti.Manifold.positionNormal`, `TauCeti.Manifold.positionTangential`,
  `TauCeti.Manifold.IsSelfShrinker`, `TauCeti.Manifold.driftLaplacian`.
- `TauCeti.Manifold.hessian_inner_const_eq_inner_secondFundamentalForm`,
  `TauCeti.Manifold.laplaceBeltrami_inner_const_eq_inner_meanCurvature`,
  `TauCeti.Manifold.hessian_norm_sq_comp_eq`,
  `TauCeti.Manifold.inner_leviCivitaConnection_positionTangential`,
  `TauCeti.Manifold.laplaceBeltrami_norm_sq_comp`,
  `TauCeti.Manifold.laplaceBeltrami_norm_sq_of_isSelfShrinker`,
  `TauCeti.Manifold.inner_leviCivitaConnection_positionTangential_of_isSelfShrinker`,
  `TauCeti.Manifold.mvfderiv_meanCurvature_of_isSelfShrinker`.
- `TauCeti.Manifold.toRadiusSphere`, `TauCeti.Manifold.isIsometricImmersion_toRadiusSphere`,
  `TauCeti.Manifold.manifoldMeanCurvature_eq_sphere_sub`,
  `TauCeti.Manifold.immersionMeanCurvature_toRadiusSphere_eq_zero_of_isSelfShrinker`.
- `TauCeti.Manifold.isSelfShrinker_euclideanSpaceIncl`,
  `TauCeti.Manifold.not_isSelfShrinker_euclideanSpaceIncl_add_single`.
-/

public section

open Bundle CovariantDerivative FiberBundle Function Manifold Metric Set Topology
open PaperLib.Geometry.MinimalSurface
open PaperLib.Geometry.Riemannian
open scoped Bundle ContDiff InnerProductSpace Manifold TauCeti Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Tangential/normal position decomposition, self-shrinkers, and drift Laplacian -/

section PositionNormal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The normal component `x^⊥(p)` of the ambient position vector `x p : F`, defined as the
orthogonal projection onto `(dx_p(T_p M))ᗮ`. -/
def positionNormal (x : M → F) (p : M) : F :=
  (LinearMap.range (mvfderiv I x p).toLinearMap)ᗮ.starProjection (x p)

/-- Definitional formula for `positionNormal`. -/
theorem positionNormal_def (x : M → F) (p : M) :
    positionNormal I x p =
      (LinearMap.range (mvfderiv I x p).toLinearMap)ᗮ.starProjection (x p) := by rfl

/-- The normal position vector lies in the normal space `(dx_p(T_p M))ᗮ`. -/
theorem positionNormal_mem_orthogonal (x : M → F) (p : M) :
    positionNormal I x p ∈ (LinearMap.range (mvfderiv I x p).toLinearMap)ᗮ :=
  Submodule.starProjection_apply_mem _ _

/-- The normal position vector is orthogonal to every tangent image `dx_p(v)`. -/
theorem inner_positionNormal_mvfderiv_eq_zero (x : M → F) (p : M) (v : TangentSpace I p) :
    inner ℝ (positionNormal I x p) (mvfderiv I x p v) = 0 := by
  rw [real_inner_comm]
  exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ v)
    (positionNormal_mem_orthogonal I x p)

end PositionNormal

section PositionTangential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {F : Type*} [NormedAddCommGroup F]

/-- The tangential component `x^⊤(p) ∈ T_p M` of the ambient position vector `x : M → F`, defined
intrinsically as `(1 / 2) • grad (‖x ·‖ ^ 2)`. -/
def positionTangential (x : M → F) (p : M) : TangentSpace I p :=
  (2 : ℝ)⁻¹ • mgradient I (fun y ↦ ‖x y‖ ^ 2) p

/-- Definitional formula for `positionTangential`. -/
theorem positionTangential_def (x : M → F) (p : M) :
    positionTangential I x p = (2 : ℝ)⁻¹ • mgradient I (fun y ↦ ‖x y‖ ^ 2) p := by rfl

end PositionTangential

section PositionHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem mvfderiv_norm_sq_comp {x : M → F} {p : M}
    (hx : MDifferentiableAt I 𝓘(ℝ, F) x p) (v : TangentSpace I p) :
    mvfderiv I (fun y ↦ ‖x y‖ ^ 2) p v = 2 * inner ℝ (x p) (mvfderiv I x p v) := by
  have hfun : (fun y ↦ ‖x y‖ ^ 2) = fun y ↦ inner ℝ (x y) (x y) :=
    funext fun y ↦ (real_inner_self_eq_norm_sq (x y)).symm
  rw [hfun, TauCeti.mvfderiv_inner_apply hx hx, real_inner_comm (mvfderiv I x p v) (x p)]
  ring

private theorem inner_mvfderiv_eq [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {x : M → F}
    (hx : IsIsometricImmersion I 𝓘(ℝ, F) ∞ x) (p : M) (u v : TangentSpace I p) :
    inner ℝ (mvfderiv I x p u) (mvfderiv I x p v) = inner ℝ u v := by
  rw [← inner_mfderiv_eq_inner_mvfderiv, hx.inner_mfderiv]

private theorem norm_mvfderiv_eq [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {x : M → F}
    (hx : IsIsometricImmersion I 𝓘(ℝ, F) ∞ x) (p : M) (u : TangentSpace I p) :
    ‖mvfderiv I x p u‖ = ‖u‖ := by
  rw [← norm_mfderiv_eq_norm_mvfderiv, hx.norm_mfderiv]

private theorem contMDiff_norm_sq_comp {x : M → F} (hx : ContMDiff I 𝓘(ℝ, F) ∞ x) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ‖x y‖ ^ 2) :=
  (contDiff_norm_sq ℝ).contMDiff.comp hx

end PositionHelpers

section PositionDecomposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Pairing the tangential position vector field with any tangent vector `v` computes
`⟪x p, dx_p v⟫`. -/
theorem inner_positionTangential {x : M → F}
    (hx : IsIsometricImmersion I 𝓘(ℝ, F) ∞ x) (p : M) (v : TangentSpace I p) :
    inner ℝ (positionTangential I x p) v = inner ℝ (x p) (mvfderiv I x p v) := by
  rw [positionTangential_def, real_inner_smul_left, inner_mgradient,
    mvfderiv_norm_sq_comp (hx.mdifferentiableAt (by simp) p) v]
  ring

/-- The tangential position vector field of a smooth isometric immersion is `C^∞`. -/
theorem contMDiff_positionTangential
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {x : M → F}
    (hx : IsIsometricImmersion I 𝓘(ℝ, F) ∞ x) :
    ContMDiff I I.tangent ∞ (T% (positionTangential I x)) := by
  have heq : positionTangential I x = mgradient I ((2 : ℝ)⁻¹ • fun y ↦ ‖x y‖ ^ 2) :=
    funext fun p ↦ by rw [mgradient_smul, Pi.smul_apply, positionTangential_def]
  rw [heq]
  have hinf : ((∞ : ℕ∞ω) + 1) = (∞ : ℕ∞ω) := by simp
  have hf : ContMDiff I 𝓘(ℝ) ((∞ : ℕ∞ω) + 1) ((2 : ℝ)⁻¹ • fun y ↦ ‖x y‖ ^ 2) := by
    rw [hinf]; exact contMDiff_const.mul (contMDiff_norm_sq_comp hx.contMDiff)
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by rw [hinf]; infer_instance
  exact contMDiff_mgradient (I := I) (n := ∞) hf

/-- The pushforward of the tangential position vector is the orthogonal projection of `x p` onto
the tangent space `dx_p(T_p M)`. -/
theorem mvfderiv_positionTangential {x : M → F}
    (hx : IsIsometricImmersion I 𝓘(ℝ, F) ∞ x) (p : M) :
    mvfderiv I x p (positionTangential I x p) =
      (LinearMap.range (mvfderiv I x p).toLinearMap).starProjection (x p) := by
  let K := LinearMap.range (mvfderiv I x p).toLinearMap
  have hmem : mvfderiv I x p (positionTangential I x p) ∈ K := LinearMap.mem_range_self _ _
  have horth : x p - mvfderiv I x p (positionTangential I x p) ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]; rintro _ ⟨v, rfl⟩
    change inner ℝ (mvfderiv I x p v) (x p - mvfderiv I x p (positionTangential I x p)) = 0
    rw [inner_sub_right, inner_mvfderiv_eq hx, real_inner_comm (x p) (mvfderiv I x p v),
      real_inner_comm (positionTangential I x p) v, inner_positionTangential hx, sub_self]
  conv_rhs => rw [show x p = mvfderiv I x p (positionTangential I x p) +
    (x p - mvfderiv I x p (positionTangential I x p)) by abel, map_add]
  rw [Submodule.starProjection_eq_self_iff.mpr hmem,
    (Submodule.starProjection_apply_eq_zero_iff K).mpr horth, add_zero]

variable [FiniteDimensional ℝ F]

/-- Orthogonal decomposition `dx_p(x^⊤(p)) + x^⊥(p) = x p` of the position vector along an
isometric immersion. -/
theorem mvfderiv_positionTangential_add_positionNormal {x : M → F}
    (hx : IsIsometricImmersion I 𝓘(ℝ, F) ∞ x) (p : M) :
    mvfderiv I x p (positionTangential I x p) + positionNormal I x p = x p := by
  rw [mvfderiv_positionTangential hx, positionNormal_def]
  exact Submodule.starProjection_add_starProjection_orthogonal (x p)

/-- Pythagorean identity `‖x p‖² = ‖x^⊤(p)‖² + ‖x^⊥(p)‖²` for an isometric immersion. -/
theorem norm_sq_eq_norm_sq_positionTangential_add_positionNormal {x : M → F}
    (hx : IsIsometricImmersion I 𝓘(ℝ, F) ∞ x) (p : M) :
    ‖x p‖ ^ 2 = ‖positionTangential I x p‖ ^ 2 + ‖positionNormal I x p‖ ^ 2 := by
  conv_lhs => rw [← mvfderiv_positionTangential_add_positionNormal hx p]
  rw [norm_add_sq_real, real_inner_comm (positionNormal I x p),
    inner_positionNormal_mvfderiv_eq_zero, mul_zero, add_zero, norm_mvfderiv_eq hx]

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- A smooth isometric immersion `x : M → F` is a **self-shrinker** if its mean curvature vector
satisfies the shrinker equation `H(p) + x^⊥(p) = 0` at every point `p : M`. -/
def IsSelfShrinker (x : M → F) : Prop :=
  IsIsometricImmersion I 𝓘(ℝ, F) ∞ x ∧
    ∀ p : M, CovariantDerivative.manifoldMeanCurvature I x p + positionNormal I x p = 0

/-- Characterization of a self-shrinker as a smooth isometric immersion satisfying
`H(p) + x^⊥(p) = 0` everywhere. -/
@[simp, grind =]
theorem isSelfShrinker_iff {x : M → F} :
    IsSelfShrinker I x ↔
      IsIsometricImmersion I 𝓘(ℝ, F) ∞ x ∧
        ∀ p : M, CovariantDerivative.manifoldMeanCurvature I x p + positionNormal I x p = 0 :=
  Iff.rfl

namespace IsSelfShrinker

variable {x : M → F}

/-- Every self-shrinker is a `C^∞` isometric immersion. -/
theorem isIsometricImmersion (hs : IsSelfShrinker I x) :
    IsIsometricImmersion I 𝓘(ℝ, F) ∞ x := hs.1

/-- On a self-shrinker, the mean curvature vector equals minus the normal position vector. -/
theorem meanCurvature_eq_neg_positionNormal (hs : IsSelfShrinker I x) (p : M) :
    CovariantDerivative.manifoldMeanCurvature I x p = -positionNormal I x p :=
  eq_neg_of_add_eq_zero_left (hs.2 p)

/-- Pythagorean position identity `‖x p‖² = ‖x^⊤(p)‖² + ‖H(p)‖²` on a self-shrinker. -/
theorem norm_sq_eq_norm_sq_positionTangential_add_norm_sq_meanCurvature
    (hs : IsSelfShrinker I x) (p : M) :
    ‖x p‖ ^ 2 =
      ‖positionTangential I x p‖ ^ 2 + ‖CovariantDerivative.manifoldMeanCurvature I x p‖ ^ 2 := by
  rw [hs.meanCurvature_eq_neg_positionNormal p, norm_neg]
  exact norm_sq_eq_norm_sq_positionTangential_add_positionNormal hs.isIsometricImmersion p

/-- On a self-shrinker, the mean curvature vector is given by `H(p) = dx_p(x^⊤(p)) - x p`. -/
theorem meanCurvature_eq_mvfderiv_positionTangential_sub (hs : IsSelfShrinker I x) (p : M) :
    CovariantDerivative.manifoldMeanCurvature I x p =
      mvfderiv I x p (positionTangential I x p) - x p := by
  have hdecomp := mvfderiv_positionTangential_add_positionNormal hs.isIsometricImmersion p
  rw [hs.meanCurvature_eq_neg_positionNormal p, ← hdecomp]
  abel

/-- The mean curvature vector field of a self-shrinker is `C^∞`. -/
theorem contMDiff_meanCurvature (hs : IsSelfShrinker I x) :
    ContMDiff I 𝓘(ℝ, F) ∞ (CovariantDerivative.manifoldMeanCurvature I x) := by
  rw [funext hs.meanCurvature_eq_mvfderiv_positionTangential_sub]
  exact ((hs.isIsometricImmersion.contMDiff.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp
    (contMDiff_positionTangential hs.isIsometricImmersion)).sub hs.isIsometricImmersion.contMDiff

end IsSelfShrinker

end PositionDecomposition

section DriftLaplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F]

/-- The **drift Laplacian** `L f = Δ f - ⟪x^⊤, ∇ f⟫` associated to an immersion `x : M → F`. -/
def driftLaplacian (x : M → F) (f : M → ℝ) (p : M) : ℝ :=
  laplaceBeltrami I f p - inner ℝ (positionTangential I x p) (mgradient I f p)

/-- Definitional formula for `driftLaplacian`. -/
theorem driftLaplacian_def (x : M → F) (f : M → ℝ) (p : M) :
    driftLaplacian I x f p =
      laplaceBeltrami I f p - inner ℝ (positionTangential I x p) (mgradient I f p) := by rfl

/-- The drift Laplacian vanishes on constant functions. -/
@[simp]
theorem driftLaplacian_const (x : M → F) (c : ℝ) (p : M) :
    driftLaplacian I x (fun _ : M ↦ c) p = 0 := by
  simp [driftLaplacian_def]

/-- The drift Laplacian is additive on `C²` functions. -/
theorem driftLaplacian_add (x : M → F) {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hg : ContMDiff I 𝓘(ℝ) 2 g) (p : M) :
    driftLaplacian I x (f + g) p = driftLaplacian I x f p + driftLaplacian I x g p := by
  rw [driftLaplacian_def, driftLaplacian_def, driftLaplacian_def, laplaceBeltrami_add I hf hg p,
    mgradient_add (hf.mdifferentiable (by simp)) (hg.mdifferentiable (by simp)),
    Pi.add_apply, inner_add_right]
  ring

/-- The drift Laplacian commutes with scalar multiplication on `C²` functions. -/
theorem driftLaplacian_smul (x : M → F) (c : ℝ) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (p : M) :
    driftLaplacian I x (c • f) p = c * driftLaplacian I x f p := by
  rw [driftLaplacian_def, driftLaplacian_def, laplaceBeltrami_smul I c hf p,
    mgradient_smul, Pi.smul_apply, real_inner_smul_right]
  ring

end DriftLaplacian

/-! ### 2. Fundamental Euclidean immersion and self-shrinker differential identities -/

section DifferentialIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The Hessian of the coordinate function `y ↦ ⟪x y, a⟫` is the normal pairing of the second
fundamental form with `a`. -/
theorem hessian_inner_const_eq_inner_secondFundamentalForm {x : M → F}
    (hx : IsIsometricImmersion I 𝓘(ℝ, F) ∞ x) (a : F) (p : M) (u v : TangentSpace I p) :
    hessian I (fun y ↦ inner ℝ (x y) a) p u v =
      inner ℝ (CovariantDerivative.manifoldSecondFundamentalForm I x p u v) a := by
  have hx2 : ContMDiff I 𝓘(ℝ, F) 2 x := hx.contMDiff.of_le (by simp)
  have hf2 : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ inner ℝ (x y) a) p :=
    ((ContinuousLinearMap.flip (innerSL ℝ) a).contDiff.contMDiff.comp hx2).contMDiffAt
  let U : Π y : M, TangentSpace I y := FiberBundle.extend E u
  let V : Π y : M, TangentSpace I y := FiberBundle.extend E v
  have hV : MDiffAt (T% V) p := FiberBundle.mdifferentiableAt_extend I E v
  have hmvf (y : M) (w : TangentSpace I y) :
      mvfderiv I (fun z ↦ inner ℝ (x z) a) y w = inner ℝ (mvfderiv I x y w) a := by
    rw [TauCeti.mvfderiv_inner_apply (hx.mdifferentiableAt (by simp) y) mdifferentiableAt_const,
      mvfderiv_const, zero_apply, inner_zero_right, add_zero]
  have hdxV : MDiffAt (fun y ↦ mvfderiv I x y (V y)) p := by
    have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
    exact TauCeti.mdifferentiableAt_mvfderiv_apply (n := 2) (hx2 p) (by simp) hV
  rw [← FiberBundle.extend_apply_self E u, ← FiberBundle.extend_apply_self E v,
    hessian_apply_eq_mvfderiv_sub p hf2 U V hV, funext fun y ↦ hmvf y (V y), hmvf,
    TauCeti.mvfderiv_inner_apply hdxV mdifferentiableAt_const, mvfderiv_const, zero_apply,
    inner_zero_right, add_zero, ← inner_sub_left,
    ← CovariantDerivative.manifoldSecondFundamentalForm_apply_of_mdifferentiableAt (hx2 p) _ hV]

/-- **Coordinate Laplacian identity** (`Δ x = H`): the Laplace–Beltrami operator of `y ↦ ⟪x y, a⟫`
equals `⟪H(p), a⟫`. -/
theorem laplaceBeltrami_inner_const_eq_inner_meanCurvature {x : M → F}
    (hx : IsIsometricImmersion I 𝓘(ℝ, F) ∞ x) (a : F) (p : M) :
    laplaceBeltrami I (fun y ↦ inner ℝ (x y) a) p =
      inner ℝ (CovariantDerivative.manifoldMeanCurvature I x p) a := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I p)
  rw [laplaceBeltrami_eq_sum_hessian I _ p b, CovariantDerivative.manifoldMeanCurvature_def,
    sum_inner]
  exact Finset.sum_congr rfl fun k _ ↦
    hessian_inner_const_eq_inner_secondFundamentalForm hx a p (b k) (b k)

/-- The Hessian of the squared ambient norm `‖x‖²` is `2 ⟪u, v⟫ + 2 ⟪x p, II_p(u, v)⟫`. -/
theorem hessian_norm_sq_comp_eq {x : M → F}
    (hx : IsIsometricImmersion I 𝓘(ℝ, F) ∞ x) (p : M) (u v : TangentSpace I p) :
    hessian I (fun y ↦ ‖x y‖ ^ 2) p u v =
      2 * inner ℝ u v +
        2 * inner ℝ (x p) (CovariantDerivative.manifoldSecondFundamentalForm I x p u v) := by
  have hx2 : ContMDiff I 𝓘(ℝ, F) 2 x := hx.contMDiff.of_le (by simp)
  have hf2 : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ‖x y‖ ^ 2) p :=
    ((contMDiff_norm_sq_comp hx.contMDiff).of_le (by simp)).contMDiffAt
  let U : Π y : M, TangentSpace I y := FiberBundle.extend E u
  let V : Π y : M, TangentSpace I y := FiberBundle.extend E v
  have hV : MDiffAt (T% V) p := FiberBundle.mdifferentiableAt_extend I E v
  have hdxV : MDiffAt (fun y ↦ mvfderiv I x y (V y)) p := by
    have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
    exact TauCeti.mdifferentiableAt_mvfderiv_apply (n := 2) (hx2 p) (by simp) hV
  have hfun : (fun y ↦ mvfderiv I (fun z ↦ ‖x z‖ ^ 2) y (V y)) =
      (2 : ℝ) • fun y ↦ inner ℝ (x y) (mvfderiv I x y (V y)) :=
    funext fun y ↦ mvfderiv_norm_sq_comp (hx.mdifferentiableAt (by simp) y) (V y)
  rw [← FiberBundle.extend_apply_self E u, ← FiberBundle.extend_apply_self E v,
    hessian_apply_eq_mvfderiv_sub p hf2 U V hV, hfun, mvfderiv_const_smul_field, smul_apply,
    smul_eq_mul, TauCeti.mvfderiv_inner_apply (hx.mdifferentiableAt (by simp) p) hdxV,
    mvfderiv_norm_sq_comp (hx.mdifferentiableAt (by simp) p), inner_mvfderiv_eq hx,
    CovariantDerivative.manifoldSecondFundamentalForm_apply_of_mdifferentiableAt (hx2 p) _ hV,
    inner_sub_right]
  ring

/-- **Tangential position covariant derivative identity.** For an isometric immersion `x : M → F`,
`⟪∇_u x^⊤, v⟫ = ⟪u, v⟫ + ⟪x p, II_p(u, v)⟫`. -/
theorem inner_leviCivitaConnection_positionTangential {x : M → F}
    (hx : IsIsometricImmersion I 𝓘(ℝ, F) ∞ x) (p : M) (u v : TangentSpace I p) :
    inner ℝ (CovariantDerivative.leviCivitaConnection I M (positionTangential I x) p u) v =
      inner ℝ u v +
        inner ℝ (x p) (CovariantDerivative.manifoldSecondFundamentalForm I x p u v) := by
  have hf2 : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ ‖x y‖ ^ 2) :=
    (contMDiff_norm_sq_comp hx.contMDiff).of_le (by simp)
  rw [show positionTangential I x = (2 : ℝ)⁻¹ • mgradient I (fun y ↦ ‖x y‖ ^ 2) from rfl,
    (CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOnUniv.smul_const
      (2 : ℝ)⁻¹ (mdifferentiable_mgradient (I := I) hf2 p),
    smul_apply, real_inner_smul_left, ← hessian_def, hessian_norm_sq_comp_eq hx p u v]
  ring

/-- **Laplacian of the squared ambient norm.** For an isometric immersion `x : M → F`,
`Δ (‖x‖²) = 2 n + 2 ⟪x, H⟫`, where `n = dim M`. -/
theorem laplaceBeltrami_norm_sq_comp {x : M → F}
    (hx : IsIsometricImmersion I 𝓘(ℝ, F) ∞ x) (p : M) :
    laplaceBeltrami I (fun y ↦ ‖x y‖ ^ 2) p =
      2 * (Module.finrank ℝ E : ℝ) +
        2 * inner ℝ (x p) (CovariantDerivative.manifoldMeanCurvature I x p) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I p)
  rw [laplaceBeltrami_eq_sum_hessian I _ p b, CovariantDerivative.manifoldMeanCurvature_def,
    inner_sum]
  simp only [hessian_norm_sq_comp_eq hx p, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [b.sum_inner_self, Fintype.card_fin]
  rfl

section SelfShrinkerIdentities

variable [FiniteDimensional ℝ F]

private theorem inner_pos_of_mem_orthogonal_of_isSelfShrinker {x : M → F}
    (hs : IsSelfShrinker I x) {p : M} {w : F} (hw : w ∈ (mvfderiv I x p).rangeᗮ) :
    inner ℝ (x p) w = -inner ℝ (CovariantDerivative.manifoldMeanCurvature I x p) w := by
  have horth0 : inner ℝ (mvfderiv I x p (positionTangential I x p)) w = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (LinearMap.mem_range_self (mvfderiv I x p).toLinearMap _) hw
  conv_lhs => rw [← mvfderiv_positionTangential_add_positionNormal hs.isIsometricImmersion p]
  rw [inner_add_left, horth0, zero_add,
    ← neg_eq_iff_eq_neg.mpr (hs.meanCurvature_eq_neg_positionNormal p), inner_neg_left]

/-- On a self-shrinker, `Δ (‖x‖²) = 2 n - 2 ‖H‖²`. -/
theorem laplaceBeltrami_norm_sq_of_isSelfShrinker {x : M → F}
    (hs : IsSelfShrinker I x) (p : M) :
    laplaceBeltrami I (fun y ↦ ‖x y‖ ^ 2) p =
      2 * (Module.finrank ℝ E : ℝ) -
        2 * ‖CovariantDerivative.manifoldMeanCurvature I x p‖ ^ 2 := by
  have hx := hs.isIsometricImmersion
  have hH_orth : CovariantDerivative.manifoldMeanCurvature I x p ∈ (mvfderiv I x p).rangeᗮ :=
    CovariantDerivative.manifoldMeanCurvature_mem_orthogonal
      ((hx.contMDiff.of_le (by simp)).contMDiffAt)
      (fun y a b ↦ (inner_mvfderiv_eq hx y a b).symm)
  rw [laplaceBeltrami_norm_sq_comp hx p,
    inner_pos_of_mem_orthogonal_of_isSelfShrinker hs hH_orth, real_inner_self_eq_norm_sq]
  ring

/-- On a self-shrinker, `⟪∇_u x^⊤, v⟫ = ⟪u, v⟫ - ⟪H(p), II_p(u, v)⟫`. -/
theorem inner_leviCivitaConnection_positionTangential_of_isSelfShrinker {x : M → F}
    (hs : IsSelfShrinker I x) (p : M) (u v : TangentSpace I p) :
    inner ℝ (CovariantDerivative.leviCivitaConnection I M (positionTangential I x) p u) v =
      inner ℝ u v -
        inner ℝ (CovariantDerivative.manifoldMeanCurvature I x p)
          (CovariantDerivative.manifoldSecondFundamentalForm I x p u v) := by
  have hx := hs.isIsometricImmersion
  have hII_orth : CovariantDerivative.manifoldSecondFundamentalForm I x p u v ∈
      (mvfderiv I x p).rangeᗮ :=
    CovariantDerivative.manifoldSecondFundamentalForm_mem_orthogonal
      ((hx.contMDiff.of_le (by simp)).contMDiffAt)
      (fun y a b ↦ (inner_mvfderiv_eq hx y a b).symm) u v
  rw [inner_leviCivitaConnection_positionTangential hx p u v,
    inner_pos_of_mem_orthogonal_of_isSelfShrinker hs hII_orth, sub_eq_add_neg]

/-- On a self-shrinker, the ambient derivative of the mean curvature vector decomposes as
`dH_p(u) = dx_p(∇_u x^⊤ - u) + II_p(u, x^⊤(p))`. -/
theorem mvfderiv_meanCurvature_of_isSelfShrinker {x : M → F}
    (hs : IsSelfShrinker I x) (p : M) (u : TangentSpace I p) :
    mvfderiv I (CovariantDerivative.manifoldMeanCurvature I x) p u =
      mvfderiv I x p
          (CovariantDerivative.leviCivitaConnection I M (positionTangential I x) p u - u) +
        CovariantDerivative.manifoldSecondFundamentalForm I x p u (positionTangential I x p) := by
  have hx := hs.isIsometricImmersion
  have hx2 : ContMDiffAt I 𝓘(ℝ, F) 2 x p := (hx.contMDiff.of_le (by simp)).contMDiffAt
  have hT : MDiffAt (T% (positionTangential I x)) p :=
    (contMDiff_positionTangential hx).mdifferentiableAt (by simp)
  have hdxT : MDiffAt (fun y ↦ mvfderiv I x y (positionTangential I x y)) p := by
    have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
    exact TauCeti.mdifferentiableAt_mvfderiv_apply (n := 2) hx2 (by simp) hT
  have heq : CovariantDerivative.manifoldMeanCurvature I x =
      (fun y ↦ mvfderiv I x y (positionTangential I x y)) - x :=
    funext hs.meanCurvature_eq_mvfderiv_positionTangential_sub
  have hgauss := CovariantDerivative.mvfderiv_mvfderiv_eq_add_manifoldSecondFundamentalForm
    hx2 (FiberBundle.extend E u) hT
  rw [FiberBundle.extend_apply_self E u] at hgauss
  rw [heq, mvfderiv_sub hdxT (hx.mdifferentiableAt (by simp) p), sub_apply, hgauss, map_sub]
  abel

end SelfShrinkerIdentities

end DifferentialIdentities

/-! ### 3. Spherical submanifold mean curvature bridge -/

section ToRadiusSphereDef

variable {M : Type*} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Lift of a map `x : M → F` of constant norm `R > 0` to the round sphere of radius `R` in `F`. -/
def toRadiusSphere {d : ℕ} [Fact (Module.finrank ℝ F = d + 1)]
    (x : M → F) {R : ℝ} (hR : 0 < R) (hnorm : ∀ p : M, ‖x p‖ = R) :
    M → WithMetric (sphereRoundMetricOfRadius (E := F) (n := d) R hR) :=
  fun p ↦ WithMetric.toWithMetric _
    ⟨R⁻¹ • x p, by simp [norm_smul, abs_of_pos hR, hnorm p, hR.ne']⟩

/-- Definitional formula for `toRadiusSphere`. -/
theorem toRadiusSphere_def {d : ℕ} [Fact (Module.finrank ℝ F = d + 1)]
    (x : M → F) {R : ℝ} (hR : 0 < R) (hnorm : ∀ p : M, ‖x p‖ = R) (p : M) :
    toRadiusSphere (d := d) x hR hnorm p =
      WithMetric.toWithMetric _
        ⟨R⁻¹ • x p, by simp [norm_smul, abs_of_pos hR, hnorm p, hR.ne']⟩ := by rfl

/-- Ambient coordinate of `toRadiusSphere`. -/
@[simp, grind =]
theorem coe_ofWithMetric_toRadiusSphere {d : ℕ} [Fact (Module.finrank ℝ F = d + 1)]
    (x : M → F) {R : ℝ} (hR : 0 < R) (hnorm : ∀ p : M, ‖x p‖ = R) (p : M) :
    ((toRadiusSphere (d := d) x hR hnorm p).ofWithMetric : F) = R⁻¹ • x p := by rfl

private theorem contMDiff_radiusSphereIncl {d : ℕ} [Fact (Module.finrank ℝ F = d + 1)]
    {R : ℝ} (hR : 0 < R) :
    ContMDiff (𝓡 d) 𝓘(ℝ, F) ∞
      (fun q : WithMetric (sphereRoundMetricOfRadius (E := F) (n := d) R hR) ↦
        R • (q.ofWithMetric : F)) :=
  (((contDiff_const.smul contDiff_id : ContDiff ℝ ∞ fun w : F ↦ R • w).contMDiff.comp
    (contMDiff_coe_sphere.of_le le_top)).comp WithMetric.contMDiff_ofWithMetric)

private theorem inner_mvfderiv_radiusSphereIncl {d : ℕ} [Fact (Module.finrank ℝ F = d + 1)]
    {R : ℝ} (hR : 0 < R)
    (q : WithMetric (sphereRoundMetricOfRadius (E := F) (n := d) R hR))
    (v w : TangentSpace (𝓡 d) q) :
    inner ℝ v w = inner ℝ
      (mvfderiv (𝓡 d) (fun q : WithMetric (sphereRoundMetricOfRadius (E := F) (n := d) R hR) ↦
        R • (q.ofWithMetric : F)) q v)
      (mvfderiv (𝓡 d) (fun q : WithMetric (sphereRoundMetricOfRadius (E := F) (n := d) R hR) ↦
        R • (q.ofWithMetric : F)) q w) := by
  rw [WithMetric.inner_def, sphereRoundMetricOfRadius_inner_eq_inner_mvfderiv_smul hR]
  change inner ℝ
      (mvfderiv (𝓡 d) (fun u : Metric.sphere (0 : F) 1 ↦ R • (u : F)) q.ofWithMetric
        (mfderiv (𝓡 d) (𝓡 d) WithMetric.ofWithMetric q v))
      (mvfderiv (𝓡 d) (fun u : Metric.sphere (0 : F) 1 ↦ R • (u : F)) q.ofWithMetric
        (mfderiv (𝓡 d) (𝓡 d) WithMetric.ofWithMetric q w)) = _
  rw [← WithMetric.mvfderiv_comp_ofWithMetric_apply
        (u := fun u : Metric.sphere (0 : F) 1 ↦ R • (u : F)),
      ← WithMetric.mvfderiv_comp_ofWithMetric_apply
        (u := fun u : Metric.sphere (0 : F) 1 ↦ R • (u : F))]
  rfl

private theorem inner_pos_mvfderiv_radiusSphereIncl {d : ℕ} [Fact (Module.finrank ℝ F = d + 1)]
    {R : ℝ} (hR : 0 < R)
    (q : WithMetric (sphereRoundMetricOfRadius (E := F) (n := d) R hR))
    (v : TangentSpace (𝓡 d) q) :
    inner ℝ (R • (q.ofWithMetric : F))
      (mvfderiv (𝓡 d) (fun q : WithMetric (sphereRoundMetricOfRadius (E := F) (n := d) R hR) ↦
        R • (q.ofWithMetric : F)) q v) = 0 := by
  have h1 : mvfderiv (𝓡 d)
      (fun q : WithMetric (sphereRoundMetricOfRadius (E := F) (n := d) R hR) ↦
        R • (q.ofWithMetric : F)) q v =
      R • mvfderiv (𝓡 d) ((↑) : Metric.sphere (0 : F) 1 → F) q.ofWithMetric
        (mfderiv (𝓡 d) (𝓡 d) WithMetric.ofWithMetric q v) := by
    rw [show (fun q : WithMetric (sphereRoundMetricOfRadius (E := F) (n := d) R hR) ↦
          R • (q.ofWithMetric : F)) =
        (fun u : Metric.sphere (0 : F) 1 ↦ R • (u : F)) ∘ WithMetric.ofWithMetric from rfl,
      WithMetric.mvfderiv_comp_ofWithMetric_apply]
    have hι := (contMDiff_coe_sphere (E := F) (n := d) (m := 1) q.ofWithMetric).mdifferentiableAt
      one_ne_zero
    simp [mvfderiv_fun_smul mdifferentiableAt_const hι, mvfderiv_const,
      -mvfderiv_apply_eq_mfderiv_apply]
  rw [h1, real_inner_smul_left, real_inner_smul_right, inner_coe_mvfderiv_subtypeVal_sphere,
    mul_zero, mul_zero]

private theorem contMDiff_toRadiusSphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {d : ℕ} [Fact (Module.finrank ℝ F = d + 1)] {x : M → F} {R : ℝ} (hR : 0 < R)
    (hx : ContMDiff I 𝓘(ℝ, F) ∞ x) (hnorm : ∀ p : M, ‖x p‖ = R) :
    ContMDiff I (𝓡 d) ∞ (toRadiusSphere (d := d) x hR hnorm) :=
  WithMetric.contMDiff_toWithMetric.comp
    ((((contDiff_const.smul contDiff_id : ContDiff ℝ ∞ fun w : F ↦ R⁻¹ • w).contMDiff.comp
      hx).codRestrict_sphere fun p ↦ by simp [norm_smul, abs_of_pos hR, hnorm p, hR.ne']))

private theorem mvfderiv_radiusSphereIncl_comp_toRadiusSphere
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {d : ℕ} [Fact (Module.finrank ℝ F = d + 1)] {x : M → F} {R : ℝ} (hR : 0 < R)
    (hx : ContMDiff I 𝓘(ℝ, F) ∞ x) (hnorm : ∀ p : M, ‖x p‖ = R) (p : M) (v : TangentSpace I p) :
    mvfderiv (𝓡 d) (fun q : WithMetric (sphereRoundMetricOfRadius (E := F) (n := d) R hR) ↦
        R • (q.ofWithMetric : F)) (toRadiusSphere (d := d) x hR hnorm p)
        (mfderiv I (𝓡 d) (toRadiusSphere (d := d) x hR hnorm) p v) = mvfderiv I x p v := by
  have hcomp_fun :
      (fun q : WithMetric (sphereRoundMetricOfRadius (E := F) (n := d) R hR) ↦
          R • (q.ofWithMetric : F)) ∘ toRadiusSphere (d := d) x hR hnorm = x :=
    funext fun y ↦ by simp [smul_inv_smul₀ hR.ne']
  rw [← mvfderiv_comp_apply p ((contMDiff_radiusSphereIncl (d := d) hR).mdifferentiableAt (by simp))
    ((contMDiff_toRadiusSphere (d := d) hR hx hnorm).mdifferentiableAt (by simp)) v, hcomp_fun]

/-- An isometric immersion `x : M → F` taking values in the sphere of radius `R > 0` lifts to a
`C^∞` isometric immersion into the round sphere of radius `R`. -/
theorem isIsometricImmersion_toRadiusSphere
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {d : ℕ} [Fact (Module.finrank ℝ F = d + 1)]
    {x : M → F} {R : ℝ} (hR : 0 < R) (hx : IsIsometricImmersion I 𝓘(ℝ, F) ∞ x)
    (hnorm : ∀ p : M, ‖x p‖ = R) :
    IsIsometricImmersion I (𝓡 d) ∞ (toRadiusSphere (d := d) x hR hnorm) := by
  have : FiniteDimensional ℝ F :=
    Module.finite_of_finrank_pos (by rw [Fact.out (p := Module.finrank ℝ F = d + 1)]; omega)
  rw [isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
  refine ⟨contMDiff_toRadiusSphere (d := d) hR hx.contMDiff hnorm, fun p v w ↦ ?_⟩
  rw [inner_mvfderiv_radiusSphereIncl hR,
    mvfderiv_radiusSphereIncl_comp_toRadiusSphere hR hx.contMDiff hnorm p v,
    mvfderiv_radiusSphereIncl_comp_toRadiusSphere hR hx.contMDiff hnorm p w,
    inner_mvfderiv_eq hx]

end ToRadiusSphereDef

section SphericalBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem deriv_deriv_comp_maximalGeodesic_eq_hessian
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (p : M) (u : TangentSpace I p) :
    deriv (deriv (f ∘ maximalGeodesic I M p u)) 0 = hessian I f p u u := by
  set γ := maximalGeodesic I M p u
  set s := geodesicInterval I M p u
  have hs_nhds : s ∈ 𝓝 (0 : ℝ) := isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic p u
  have hγ_C2 : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s := hgeo.isGeodesicCurveOn.contMDiffOn
  have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0 :=
    (hgeo.hasMFDerivAt_zero hs_nhds).mdifferentiableAt
  have hderiv_ev : deriv (f ∘ γ) =ᶠ[𝓝 (0 : ℝ)]
      fun r ↦ inner ℝ (mgradient I f (γ r)) (curveVelocity I γ r) := by
    filter_upwards [hs_nhds] with r hr
    have hrd := ((hγ_C2.mdifferentiableOn (by norm_num)) r hr).mdifferentiableAt
      (isOpen_geodesicInterval.mem_nhds hr)
    rw [(hasDerivAt_comp_curve (hf.mdifferentiableAt (by norm_num))
      (hasMFDerivAt_curveVelocity hrd)).deriv, inner_mgradient]
  have hG_md : MDiffAt (T% (mgradient I f)) (γ 0) := mdifferentiable_mgradient (I := I) hf (γ 0)
  have hG_coord : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) γ (fun r ↦ mgradient I f (γ r)) (γ 0)) 0 :=
    differentiableAt_sectionCoord γ (fun r ↦ mgradient I f (γ r)) (hG_md.comp 0 hγ_md)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ 0))
  have hV_coord : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (curveVelocity I γ) (γ 0)) 0 :=
    differentiableAt_sectionCoord_curveVelocity γ hγ_C2 isOpen_geodesicInterval
      zero_mem_geodesicInterval
  have hd2 := ((isMetricCompatible_leviCivitaConnection I).hasDerivAt_inner_alongCurve
    hγ_md hG_coord hV_coord).congr_of_eventuallyEq hderiv_ev
  have hacc0 : alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) 0 = 0 := by
    rw [← acceleration_def, ← accelerationWithin_of_mem_nhds _ _ hs_nhds]
    exact hgeo.isGeodesicCurveOn.accelerationWithin_eq_zero 0 zero_mem_geodesicInterval
  rw [hd2.deriv, alongCurve_pullback (leviCivitaConnection I M) γ (mgradient I f)
    (hasMFDerivAt_curveVelocity hγ_md) hG_md, hacc0, inner_zero_right, add_zero]
  have hv0 : curveVelocity I γ 0 = curveVelocityWithin I γ s 0 :=
    (curveVelocityWithin_of_mem_nhds hs_nhds).symm
  have hcast : ∀ (y : M) (hy : y = p) (v : TangentSpace I y), HEq v u →
      inner ℝ (leviCivitaConnection I M (mgradient I f) y v) v = hessian I f p u u := by
    rintro y rfl v hv; rcases heq_iff_eq.mp hv with rfl; exact (hessian_def I f y v v).symm
  exact hcast (γ 0) (maximalGeodesic_zero p u) (curveVelocity I γ 0) (hv0 ▸ hgeo.velocity_heq)

private theorem secondFundamentalForm_self_eq_deriv_deriv_maximalGeodesic {x : M → F}
    (hx : IsIsometricImmersion I 𝓘(ℝ, F) ∞ x) (p : M) (u : TangentSpace I p) :
    CovariantDerivative.manifoldSecondFundamentalForm I x p u u =
      deriv (deriv (x ∘ maximalGeodesic I M p u)) 0 := by
  set γ := maximalGeodesic I M p u
  set s := geodesicInterval I M p u
  have hs_nhds : s ∈ 𝓝 (0 : ℝ) := isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
  have hc_C2 : ContDiffOn ℝ 2 (x ∘ γ) s :=
    contMDiffOn_iff_contDiffOn.mp ((hx.contMDiff.of_le (by simp)).comp_contMDiffOn
      (isGeodesicCurveOnFrom_maximalGeodesic p u).isGeodesicCurveOn.contMDiffOn)
  have hc_diff_ev : ∀ᶠ r in 𝓝 (0 : ℝ), DifferentiableAt ℝ (x ∘ γ) r :=
    Filter.eventually_of_mem hs_nhds fun r hr ↦
      (hc_C2.differentiableOn (by norm_num)).differentiableAt (isOpen_geodesicInterval.mem_nhds hr)
  have hc'_diff : DifferentiableAt ℝ (deriv (x ∘ γ)) 0 :=
    (((hc_C2.derivWithin isOpen_geodesicInterval.uniqueDiffOn (m := 1)
      (by norm_num)).differentiableOn one_ne_zero).differentiableAt hs_nhds).congr_of_eventuallyEq
      (Filter.eventually_of_mem hs_nhds fun _ hr ↦
        (derivWithin_of_isOpen isOpen_geodesicInterval hr).symm)
  refine ext_inner_right ℝ fun a ↦ ?_
  have hf2 : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ inner ℝ (x y) a) :=
    (ContinuousLinearMap.flip (innerSL ℝ) a).contDiff.contMDiff.comp (hx.contMDiff.of_le (by simp))
  rw [← hessian_inner_const_eq_inner_secondFundamentalForm hx a p u u,
    ← deriv_deriv_comp_maximalGeodesic_eq_hessian hf2 p u]
  have h1 : deriv ((fun y ↦ inner ℝ (x y) a) ∘ γ) =ᶠ[𝓝 (0 : ℝ)]
      fun r ↦ inner ℝ (deriv (x ∘ γ) r) a :=
    hc_diff_ev.mono fun r hr ↦
      ((ContinuousLinearMap.flip (innerSL ℝ) a).hasFDerivAt.comp_hasDerivAt r hr.hasDerivAt).deriv
  exact (((ContinuousLinearMap.flip (innerSL ℝ) a).hasFDerivAt.comp_hasDerivAt 0
    hc'_diff.hasDerivAt).congr_of_eventuallyEq h1).deriv

variable [FiniteDimensional ℝ F]

private theorem secondFundamentalForm_self_eq_sphere_sub
    {d : ℕ} [Fact (Module.finrank ℝ F = d + 1)]
    {x : M → F} {R : ℝ} (hR : 0 < R) (hx : IsIsometricImmersion I 𝓘(ℝ, F) ∞ x)
    (hnorm : ∀ p : M, ‖x p‖ = R) (p : M) (u : TangentSpace I p) :
    CovariantDerivative.manifoldSecondFundamentalForm I x p u u =
      mvfderiv (𝓡 d)
          (fun q : WithMetric (sphereRoundMetricOfRadius (E := F) (n := d) R hR) ↦
            R • (q.ofWithMetric : F))
          (toRadiusSphere (d := d) x hR hnorm p)
          (immersionSecondFundamentalFormDiag I (𝓡 d) (toRadiusSphere (d := d) x hR hnorm) p u) -
        (‖u‖ ^ 2 / R ^ 2) • x p := by
  let S := WithMetric (sphereRoundMetricOfRadius (E := F) (n := d) R hR)
  let φ : M → S := toRadiusSphere (d := d) x hR hnorm
  let ι : S → F := fun q ↦ R • (q.ofWithMetric : F)
  have hιφ : ι ∘ φ = x := funext fun y ↦ by simp [ι, φ, smul_inv_smul₀ hR.ne']
  have hιφp : R • ((φ p).ofWithMetric : F) = x p := by simp [φ, smul_inv_smul₀ hR.ne']
  have hφ_cmd : ContMDiff I (𝓡 d) ∞ φ := contMDiff_toRadiusSphere (d := d) hR hx.contMDiff hnorm
  have hι_cmd : ContMDiff (𝓡 d) 𝓘(ℝ, F) ∞ ι := contMDiff_radiusSphereIncl (d := d) hR
  set γ := maximalGeodesic I M p u
  set s := geodesicInterval I M p u
  have hs_nhds : s ∈ 𝓝 (0 : ℝ) := isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
  have hγ_C2 : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s :=
    (isGeodesicCurveOnFrom_maximalGeodesic p u).isGeodesicCurveOn.contMDiffOn
  have hη_C2 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 d) 2 (φ ∘ γ) s :=
    (hφ_cmd.of_le (by simp)).comp_contMDiffOn hγ_C2
  have hη_md : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 d) (φ ∘ γ) 0 :=
    ((hη_C2.mdifferentiableOn (by norm_num)) 0 zero_mem_geodesicInterval).mdifferentiableAt hs_nhds
  have hc_C2 : ContDiffOn ℝ 2 (x ∘ γ) s :=
    contMDiffOn_iff_contDiffOn.mp ((hx.contMDiff.of_le (by simp)).comp_contMDiffOn hγ_C2)
  have hc'_diff : DifferentiableAt ℝ (deriv (x ∘ γ)) 0 :=
    (((hc_C2.derivWithin isOpen_geodesicInterval.uniqueDiffOn (m := 1)
      (by norm_num)).differentiableOn one_ne_zero).differentiableAt hs_nhds).congr_of_eventuallyEq
      (Filter.eventually_of_mem hs_nhds fun _ hr ↦
        (derivWithin_of_isOpen isOpen_geodesicInterval hr).symm)
  set a : F := deriv (deriv (x ∘ γ)) 0
  have ha_eq : CovariantDerivative.manifoldSecondFundamentalForm I x p u u = a :=
    secondFundamentalForm_self_eq_deriv_deriv_maximalGeodesic hx p u
  have hvel_ev : (fun r ↦ mvfderiv (𝓡 d) ι ((φ ∘ γ) r) (curveVelocity (𝓡 d) (φ ∘ γ) r)) =ᶠ[𝓝 0]
      deriv (x ∘ γ) := by
    filter_upwards [hs_nhds] with r hr
    have hrd := ((hη_C2.mdifferentiableOn (by norm_num)) r hr).mdifferentiableAt
      (isOpen_geodesicInterval.mem_nhds hr)
    have hd := hasDerivAt_comp_curve (hι_cmd.mdifferentiableAt (by simp))
      (hasMFDerivAt_curveVelocity hrd)
    rw [show ι ∘ (φ ∘ γ) = x ∘ γ by rw [← Function.comp_assoc, hιφ]] at hd
    exact hd.deriv.symm
  have ha_deriv : HasDerivAt
      (fun r ↦ mvfderiv (𝓡 d) ι ((φ ∘ γ) r) (curveVelocity (𝓡 d) (φ ∘ γ) r)) a 0 :=
    hc'_diff.hasDerivAt.congr_of_eventuallyEq hvel_ev
  have hV_coord : DifferentiableAt ℝ
      (sectionCoord ℝ (F := EuclideanSpace ℝ (Fin d)) (φ ∘ γ)
        (curveVelocity (𝓡 d) (φ ∘ γ)) ((φ ∘ γ) 0)) 0 :=
    differentiableAt_sectionCoord_curveVelocity (φ ∘ γ) hη_C2 isOpen_geodesicInterval
      zero_mem_geodesicInterval
  have h0 : (φ ∘ γ) 0 = φ p := congrArg φ (maximalGeodesic_zero p u)
  let A_S : TangentSpace (𝓡 d) (φ p) :=
    cast (congrArg (TangentSpace (𝓡 d)) h0) (acceleration (leviCivitaConnection (𝓡 d) S) (φ ∘ γ) 0)
  have hAS_inner (w : TangentSpace (𝓡 d) (φ p)) :
      inner ℝ A_S w = inner ℝ a (mvfderiv (𝓡 d) ι (φ p) w) := by
    have hinner0 := (isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 d) (M := S)
      ).inner_alongCurve_eq_inner ((hι_cmd.of_le (by simp)).contMDiffAt)
      (inner_mvfderiv_radiusSphereIncl hR) hη_md hV_coord ha_deriv
    have hcast : ∀ (q : S) (hq : q = φ p) (A' : TangentSpace (𝓡 d) q),
        (∀ w' : TangentSpace (𝓡 d) q, inner ℝ A' w' = inner ℝ a (mvfderiv (𝓡 d) ι q w')) →
        inner ℝ (cast (congrArg (TangentSpace (𝓡 d)) hq) A') w =
          inner ℝ a (mvfderiv (𝓡 d) ι (φ p) w) := by rintro q rfl A' h; exact h w
    exact hcast ((φ ∘ γ) 0) h0 _ fun w' ↦ by rw [acceleration_def]; exact hinner0 w'
  have hAS_orth : A_S ∈ (LinearMap.range (mfderiv I (𝓡 d) φ p).toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal']; rintro _ ⟨v, rfl⟩
    change inner ℝ A_S (mfderiv I (𝓡 d) φ p v) = 0
    rw [hAS_inner, mvfderiv_radiusSphereIncl_comp_toRadiusSphere hR hx.contMDiff hnorm p v,
      ← ha_eq, real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ v)
      (CovariantDerivative.manifoldSecondFundamentalForm_mem_orthogonal
        ((hx.contMDiff.of_le (by simp)).contMDiffAt)
        (fun y a' b' ↦ (inner_mvfderiv_eq hx y a' b').symm) u u)
  have hdiag : immersionSecondFundamentalFormDiag I (𝓡 d) φ p u = A_S := by
    rw [immersionSecondFundamentalFormDiag_def]
    have hA_eq :
        (acceleration (leviCivitaConnection (𝓡 d) S) (φ ∘ γ) 0 : TangentSpace (𝓡 d) (φ p)) =
          A_S := by
      have hc : ∀ (q : S) (hq : q = φ p) (A' : TangentSpace (𝓡 d) q)
          (B : TangentSpace (𝓡 d) (φ p)),
          HEq A' B → B = cast (congrArg (TangentSpace (𝓡 d)) hq) A' := by
        rintro q rfl A' B hAB; exact (eq_of_heq hAB).symm
      exact hc ((φ ∘ γ) 0) h0 _ _ HEq.rfl
    rw [hA_eq, Submodule.starProjection_eq_self_iff.mpr hAS_orth]
  rw [hdiag, ha_eq]
  have hax : inner ℝ a (x p) = -‖u‖ ^ 2 := by
    have hhess := hessian_norm_sq_comp_eq hx p u u
    rw [show (fun y : M ↦ ‖x y‖ ^ 2) = fun _ : M ↦ R ^ 2 from funext fun y ↦ by rw [hnorm y],
      hessian_const, real_inner_self_eq_norm_sq, ha_eq, real_inner_comm a (x p)] at hhess
    linarith
  let diff : F := a - (mvfderiv (𝓡 d) ι (φ p) A_S - (‖u‖ ^ 2 / R ^ 2) • x p)
  have hx_orth_S (w : TangentSpace (𝓡 d) (φ p)) : inner ℝ (x p) (mvfderiv (𝓡 d) ι (φ p) w) = 0 :=
    hιφp ▸ inner_pos_mvfderiv_radiusSphereIncl hR (φ p) w
  have hdiff_orth_S (w : TangentSpace (𝓡 d) (φ p)) :
      inner ℝ diff (mvfderiv (𝓡 d) ι (φ p) w) = 0 := by
    have hASw : inner ℝ (mvfderiv (𝓡 d) ι (φ p) A_S) (mvfderiv (𝓡 d) ι (φ p) w) =
        inner ℝ a (mvfderiv (𝓡 d) ι (φ p) w) := by
      rw [← inner_mvfderiv_radiusSphereIncl hR (φ p) A_S w, hAS_inner w]
    simp only [diff, inner_sub_left, real_inner_smul_left, hx_orth_S w, mul_zero, sub_zero, hASw,
      sub_self]
  have hdiff_orth_x : inner ℝ diff (x p) = 0 := by
    have hAS_x : inner ℝ (mvfderiv (𝓡 d) ι (φ p) A_S) (x p) = 0 := by
      rw [real_inner_comm]; exact hx_orth_S A_S
    simp only [diff, inner_sub_left, real_inner_smul_left, hAS_x, zero_sub,
      real_inner_self_eq_norm_sq, hnorm p, hax]
    field_simp [pow_ne_zero 2 hR.ne']; ring
  have hK_eq : LinearMap.range (mvfderiv (𝓡 d) ι (φ p)).toLinearMap = (ℝ ∙ x p)ᗮ := by
    have hle : LinearMap.range (mvfderiv (𝓡 d) ι (φ p)).toLinearMap ≤ (ℝ ∙ x p)ᗮ := by
      rintro _ ⟨w, rfl⟩; exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hx_orth_S w)
    have hinj : Injective (mvfderiv (𝓡 d) ι (φ p)).toLinearMap := fun v w hvw ↦
      sub_eq_zero.mp <| norm_eq_zero.mp <| by
        have hvw' : mvfderiv (𝓡 d) ι (φ p) (v - w) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hvw
        rw [norm_eq_sqrt_real_inner, inner_mvfderiv_radiusSphereIncl hR (φ p) (v - w) (v - w),
          hvw', inner_zero_left, Real.sqrt_zero]
    have hx_ne : x p ≠ 0 := fun h0 ↦ by have := hnorm p; rw [h0, norm_zero] at this; linarith
    have hdim_orth : Module.finrank ℝ (ℝ ∙ x p)ᗮ = d := by
      have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ x p)
      rw [finrank_span_singleton hx_ne, Fact.out (p := Module.finrank ℝ F = d + 1)] at hsum; omega
    have hfinS : Module.finrank ℝ (TangentSpace (𝓡 d) (φ p)) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := rfl
    exact Submodule.eq_of_le_of_finrank_eq hle
      ((LinearMap.finrank_range_of_inj hinj).trans
        (by rw [hfinS, finrank_euclideanSpace_fin, hdim_orth]))
  have hmem_orth : diff ∈ (LinearMap.range (mvfderiv (𝓡 d) ι (φ p)).toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal']; rintro _ ⟨w, rfl⟩; exact hdiff_orth_S w
  rw [hK_eq, Submodule.orthogonal_orthogonal] at hmem_orth
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem_orth
  have hcx : inner ℝ (c • x p) (x p) = 0 := hc.symm ▸ hdiff_orth_x
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm p] at hcx
  have hc0 : c = 0 := (mul_eq_zero.mp hcx).resolve_right (pow_ne_zero 2 hR.ne')
  exact sub_eq_zero.mp (show diff = 0 by rw [← hc, hc0, zero_smul])

/-- **Spherical submanifold mean curvature bridge** (`H = dι(H^S) - (n / R²) x`). For a smooth
isometric immersion `x : M → F` lying in the sphere of radius `R > 0`, the Euclidean mean
curvature vector decomposes as the pushforward of the spherical ambient mean curvature vector
minus `(dim M / R²) • x`. -/
theorem manifoldMeanCurvature_eq_sphere_sub {d : ℕ} [Fact (Module.finrank ℝ F = d + 1)]
    {x : M → F} {R : ℝ} (hR : 0 < R) (hx : IsIsometricImmersion I 𝓘(ℝ, F) ∞ x)
    (hnorm : ∀ p : M, ‖x p‖ = R) (p : M) :
    CovariantDerivative.manifoldMeanCurvature I x p =
      mvfderiv (𝓡 d)
          (fun q : WithMetric (sphereRoundMetricOfRadius (E := F) (n := d) R hR) ↦
            R • (q.ofWithMetric : F))
          (toRadiusSphere (d := d) x hR hnorm p)
          (immersionMeanCurvature I (𝓡 d) (toRadiusSphere (d := d) x hR hnorm) p) -
        ((Module.finrank ℝ E : ℝ) / R ^ 2) • x p := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I p)
  rw [CovariantDerivative.manifoldMeanCurvature_def, immersionMeanCurvature_def, map_sum]
  have hsum :
      ∑ k, CovariantDerivative.manifoldSecondFundamentalForm I x p (b k) (b k) =
        ∑ k,
          (mvfderiv (𝓡 d)
              (fun q : WithMetric (sphereRoundMetricOfRadius (E := F) (n := d) R hR) ↦
                R • (q.ofWithMetric : F))
              (toRadiusSphere (d := d) x hR hnorm p)
              (immersionSecondFundamentalFormDiag I (𝓡 d)
                (toRadiusSphere (d := d) x hR hnorm) p (b k)) -
            (1 / R ^ 2) • x p) :=
    Finset.sum_congr rfl fun k _ ↦ by
      simpa only [b.orthonormal.1 k, one_pow] using
        secondFundamentalForm_self_eq_sphere_sub (d := d) hR hx hnorm p (b k)
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_one_div]
  rfl

/-- A `2`-dimensional self-shrinker lying in the sphere of radius `√2` is minimal as an immersion
into that sphere (`H^S = 0`). -/
theorem immersionMeanCurvature_toRadiusSphere_eq_zero_of_isSelfShrinker
    {d : ℕ} [Fact (Module.finrank ℝ F = d + 1)]
    {x : M → F} (hs : IsSelfShrinker I x) (hdim : Module.finrank ℝ E = 2)
    (hnorm : ∀ p : M, ‖x p‖ = Real.sqrt 2) :
    ∀ p : M,
      immersionMeanCurvature I (𝓡 d)
        (toRadiusSphere (d := d) x (Real.sqrt_pos.mpr two_pos) hnorm) p = 0 := by
  intro p
  let hR : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hR2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hT0 : positionTangential I x p = 0 := by
    rw [positionTangential_def,
      show (fun y : M ↦ ‖x y‖ ^ 2) = fun _ : M ↦ (2 : ℝ) from funext fun y ↦ by rw [hnorm y, hR2],
      mgradient_const, Pi.zero_apply, smul_zero]
  have hH_neg : CovariantDerivative.manifoldMeanCurvature I x p = -x p := by
    rw [hs.meanCurvature_eq_mvfderiv_positionTangential_sub p, hT0, map_zero, zero_sub]
  have hbridge :=
    manifoldMeanCurvature_eq_sphere_sub (d := d) hR hs.isIsometricImmersion hnorm p
  rw [hH_neg, hdim, hR2, Nat.cast_ofNat, div_self two_ne_zero, one_smul] at hbridge
  have hmvf0 :
      mvfderiv (𝓡 d)
        (fun q : WithMetric (sphereRoundMetricOfRadius (E := F) (n := d) (Real.sqrt 2) hR) ↦
          Real.sqrt 2 • (q.ofWithMetric : F))
        (toRadiusSphere (d := d) x hR hnorm p)
        (immersionMeanCurvature I (𝓡 d) (toRadiusSphere (d := d) x hR hnorm) p) = 0 := by
    simpa only [neg_add_cancel, sub_add_cancel] using (congrArg (fun v : F ↦ v + x p) hbridge).symm
  exact norm_eq_zero.mp <| by
    rw [norm_eq_sqrt_real_inner, inner_mvfderiv_radiusSphereIncl hR, hmvf0, inner_zero_left,
      Real.sqrt_zero]

end SphericalBridge

/-! ### 4. Non-vacuity witnesses -/

section NonVacuityWitnesses

private theorem mvfderiv_euclideanSpaceIncl_add_const (c : EuclideanSpace ℝ (Fin 4))
    (p : EuclideanSpace ℝ (Fin 2)) (v : TangentSpace (𝓡 2) p) :
    mvfderiv (𝓡 2) (fun y ↦ euclideanSpaceIncl 2 4 y + c) p v =
      euclideanSpaceIncl 2 4 (NormedSpace.fromTangentSpace p v) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight (EuclideanSpace.single 0 1) +
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight (EuclideanSpace.single 1 1)
  have hL (y : EuclideanSpace ℝ (Fin 2)) : euclideanSpaceIncl 2 4 y = L y := by
    ext k; fin_cases k <;> simp [L, euclideanSpaceIncl_apply, EuclideanSpace.single]
  have hfun : (fun y ↦ euclideanSpaceIncl 2 4 y + c) = (fun y ↦ L y + c) ∘ id :=
    funext fun y ↦ by simp [hL]
  rw [hfun, mvfderiv_comp_hasFDerivAt (L.hasFDerivAt.add_const c) mdifferentiableAt_id v, hL]
  simp only [mvfderiv_apply_eq_mfderiv_apply, mfderiv_id, ContinuousLinearMap.id_apply]
  rfl

private theorem manifoldMeanCurvature_euclideanSpaceIncl_add_const_eq_zero
    (c : EuclideanSpace ℝ (Fin 4)) (p : EuclideanSpace ℝ (Fin 2)) :
    CovariantDerivative.manifoldMeanCurvature (𝓡 2)
      (fun y ↦ euclideanSpaceIncl 2 4 y + c) p = 0 := by
  have hII (u v : TangentSpace (𝓡 2) p) :
      CovariantDerivative.manifoldSecondFundamentalForm (𝓡 2)
        (fun y ↦ euclideanSpaceIncl 2 4 y + c) p u v = 0 := by
    let V : Π y : EuclideanSpace ℝ (Fin 2), TangentSpace (𝓡 2) y :=
      fun _ ↦ (NormedSpace.fromTangentSpace p v : EuclideanSpace ℝ (Fin 2))
    have hV_diff : DifferentiableAt ℝ V p := differentiableAt_const _
    have hV_md : MDiffAt (T% V) p := mdifferentiableAt_vectorSpace_iff_differentiableAt.mpr hV_diff
    have hcmd : ContMDiffAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 2
        (fun y ↦ euclideanSpaceIncl 2 4 y + c) p :=
      (((isIsometricEmbedding_euclideanSpaceIncl (n := 2) (N := 4) (by norm_num)).contMDiff.of_le
        (by simp)).add contMDiff_const).contMDiffAt
    have hlc : CovariantDerivative.leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2)) V p u =
        0 := by
      have hconn := leviCivitaConnection_eq_fderiv_model_space (V := V) hV_diff
        (NormedSpace.fromTangentSpace p u)
      rw [fderiv_const_apply, zero_apply] at hconn
      apply (tangentSpaceCastModel (𝓡 2) p).injective
      simpa only [map_zero, NormedSpace.fromTangentSpace,
        ContinuousLinearEquiv.symm_apply_apply] using hconn
    have hconst : (fun y ↦ euclideanSpaceIncl 2 4 (NormedSpace.fromTangentSpace y (V y))) =
        fun _ ↦ euclideanSpaceIncl 2 4 (NormedSpace.fromTangentSpace p v) := rfl
    rw [show v = V p from rfl,
      CovariantDerivative.manifoldSecondFundamentalForm_apply_of_mdifferentiableAt hcmd u hV_md,
      funext fun y ↦ mvfderiv_euclideanSpaceIncl_add_const c y (V y), hconst,
      mvfderiv_const, hlc, map_zero, zero_apply, sub_zero]
  rw [CovariantDerivative.manifoldMeanCurvature_def]
  exact Finset.sum_eq_zero fun k _ ↦ hII _ _

/-- **Positive self-shrinker witness.** The coordinate linear isometric inclusion
`ℝ² ↪ ℝ⁴` is a self-shrinker (with identically vanishing mean curvature and normal position). -/
theorem isSelfShrinker_euclideanSpaceIncl :
    IsSelfShrinker (𝓡 2) (euclideanSpaceIncl 2 4) := by
  refine ⟨(isIsometricEmbedding_euclideanSpaceIncl (n := 2) (N := 4)
    (by norm_num)).isIsometricImmersion, fun p ↦ ?_⟩
  have hH : CovariantDerivative.manifoldMeanCurvature (𝓡 2) (euclideanSpaceIncl 2 4) p = 0 := by
    simpa only [add_zero] using manifoldMeanCurvature_euclideanSpaceIncl_add_const_eq_zero 0 p
  have hmem : euclideanSpaceIncl 2 4 p ∈
      LinearMap.range (mvfderiv (𝓡 2) (euclideanSpaceIncl 2 4) p).toLinearMap := by
    refine ⟨(NormedSpace.fromTangentSpace p).symm p, ?_⟩
    change mvfderiv (𝓡 2) (euclideanSpaceIncl 2 4) p ((NormedSpace.fromTangentSpace p).symm p) =
      euclideanSpaceIncl 2 4 p
    simpa only [add_zero, ContinuousLinearEquiv.apply_symm_apply] using
      mvfderiv_euclideanSpaceIncl_add_const 0 p ((NormedSpace.fromTangentSpace p).symm p)
  rw [hH, zero_add, positionNormal_def, Submodule.starProjection_orthogonal_apply_eq_zero hmem]

/-- **Negative self-shrinker witness.** The translated flat plane
`v ↦ euclideanSpaceIncl 2 4 v + e₂` is not a self-shrinker: it has vanishing mean curvature
everywhere but nonzero normal position `e₂` at the origin. -/
theorem not_isSelfShrinker_euclideanSpaceIncl_add_single :
    ¬ IsSelfShrinker (𝓡 2)
      (fun v : EuclideanSpace ℝ (Fin 2) ↦
        euclideanSpaceIncl 2 4 v + EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) := by
  intro hs
  let c : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single (2 : Fin 4) (1 : ℝ)
  have hH := hs.2 0
  rw [manifoldMeanCurvature_euclideanSpaceIncl_add_const_eq_zero c 0, zero_add,
    positionNormal_def] at hH
  have hc_orth : c ∈ (LinearMap.range
      (mvfderiv (𝓡 2) (fun y ↦ euclideanSpaceIncl 2 4 y + c) 0).toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal']; rintro _ ⟨v, rfl⟩
    change inner ℝ c (mvfderiv (𝓡 2) (fun y ↦ euclideanSpaceIncl 2 4 y + c) 0 v) = 0
    rw [mvfderiv_euclideanSpaceIncl_add_const c 0 v, EuclideanSpace.inner_single_left]
    simp [euclideanSpaceIncl_apply]
  have h0 : euclideanSpaceIncl 2 4 0 = 0 := by
    ext k; fin_cases k <;> simp [euclideanSpaceIncl_apply]
  rw [h0, zero_add, Submodule.starProjection_eq_self_iff.mpr hc_orth] at hH
  have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 2) hH
  simp [c, EuclideanSpace.single] at h2

end NonVacuityWitnesses

end TauCeti.Manifold

end
end
