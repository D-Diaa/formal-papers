module

public import PaperLib.Geometry.Lorentzian.DeSitterHypersurface
public import PaperLib.Geometry.Riemannian.ChengYauOperator
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trace
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Topology.Covering.Clopen

/-!
# Rigidity of Compact Spacelike Hypersurfaces in de Sitter Space

Global rigidity and sphere-isometry theorems for compact connected smooth spacelike hypersurfaces
$\varphi \colon M^m \to \mathbb{S}_1^{m+1}(c) \subset \mathbb{R} \times F$ in scaled de Sitter
space of constant sectional curvature $c > 0$.

## Main declarations

* `Lorentzian.IsIsometricToRoundSphere`: predicate expressing that `(M, I)` is globally isometric
  as a Riemannian manifold to the round `m`-sphere of constant sectional curvature `c₁ > 0`
  (radius `c₁⁻¹/²`), with `Lorentzian.isIsometricToRoundSphere_iff`,
  `Lorentzian.isIsometricToRoundSphere_pos`, and `Lorentzian.isIsometricToRoundSphere_self`.
* `Lorentzian.hessian_fst_eq` and `Lorentzian.laplaceBeltrami_fst_eq`: Riemannian Hessian and
  Laplace–Beltrami operator of the ambient height function `x ↦ (φ x).1`.
* `Lorentzian.sq_fst_normal_at_critical`: identity `((η x).1)² = 1 + c ((φ x).1)²` at any
  critical point of the ambient height function.
* `Lorentzian.sq_meanCurv_lt_of_const_meanCurv`: on a compact connected boundaryless spacelike
  hypersurface of constant mean curvature `f₀`, one has `f₀² < c`.
* `Lorentzian.isTotallyUmbilical_of_endoCovDeriv_eq_zero`: a compact connected spacelike
  hypersurface with parallel shape operator (`∇A = 0`) is totally umbilical with constant mean
  curvature `f₀` satisfying `f₀² < c`.
* `Lorentzian.const_meanCurv_of_isTotallyUmbilical`: a connected totally umbilical spacelike
  hypersurface of dimension `m ≥ 2` has constant mean curvature.
* `Lorentzian.isIsometricToRoundSphere_of_isTotallyUmbilical`: a compact connected totally
  umbilical spacelike hypersurface of dimension `m ≥ 2` and mean curvature `f₀` is globally
  isometric to the round `m`-sphere of constant curvature `c - f₀² > 0`.
* `Lorentzian.exists_isIsometricToRoundSphere_of_endoCovDeriv_eq_zero`: compact connected
  hypersurfaces of dimension `m ≥ 2` with parallel shape operator are globally isometric to a
  round sphere of curvature `c₁ ∈ (0, c]`, with `c₁ < c` unless minimal.
* `Lorentzian.isTotallyUmbilical_of_const_meanCurv_surface` and
  `Lorentzian.isIsometricToRoundSphere_of_const_meanCurv_surface`: Akutagawa's rigidity theorem
  for compact connected constant-mean-curvature spacelike surfaces in 3-dimensional de Sitter
  space.
* `Lorentzian.witness_sphericalSlice_rigidity`: concrete non-vacuity witness instantiating the
  CMC surface and sphere-isometry rigidity theorems on a non-minimal spherical slice.

## References

* K. Akutagawa, *On spacelike hypersurfaces with constant mean curvature in the de Sitter space*,
  Math. Z. 196 (1987), 13–19.
* S. Montiel, *An integral inequality for compact spacelike hypersurfaces in de Sitter space and
  applications to the case of constant mean curvature*, Indiana Univ. Math. J. 37 (1988), 909–917.
* J. Ramanathan, *Complete spacelike hypersurfaces of constant mean curvature in de Sitter space*,
  Indiana Univ. Math. J. 36 (1987), 349–359.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Manifold MeasureTheory Metric Module Polynomial Set
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Lorentzian

/-! ### 1. Canonical round sphere isometry predicate -/

section RoundSpherePredicate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- A Riemannian manifold `(M, I)` is **isometric to a round sphere of constant sectional curvature
`c₁`** if `0 < c₁` and `M` admits a global Riemannian isometry onto the round sphere of radius
`(√c₁)⁻¹` in `EuclideanSpace ℝ (Fin (dim E + 1))`. -/
def IsIsometricToRoundSphere (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (c₁ : ℝ) : Prop :=
  ∃ hc₁ : 0 < c₁,
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) =
      Module.finrank ℝ E + 1) :=
      TauCeti.finrank_euclideanSpace_fin_succ_fact (Module.finrank ℝ E)
    Nonempty (TauCeti.RiemannianIsometry I (𝓡 (Module.finrank ℝ E)) M
      (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1)))
        (n := Module.finrank ℝ E) (Real.sqrt c₁)⁻¹
        (inv_pos.mpr (Real.sqrt_pos.mpr hc₁)))))

theorem isIsometricToRoundSphere_iff (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (c₁ : ℝ) :
    IsIsometricToRoundSphere I M c₁ ↔
      ∃ hc₁ : 0 < c₁,
        let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) =
          Module.finrank ℝ E + 1) :=
          TauCeti.finrank_euclideanSpace_fin_succ_fact (Module.finrank ℝ E)
        Nonempty (TauCeti.RiemannianIsometry I (𝓡 (Module.finrank ℝ E)) M
          (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
            (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1)))
            (n := Module.finrank ℝ E) (Real.sqrt c₁)⁻¹
            (inv_pos.mpr (Real.sqrt_pos.mpr hc₁))))) := by
  rw [IsIsometricToRoundSphere]

/-- Any manifold isometric to a round sphere of curvature `c₁` has `0 < c₁`. -/
theorem isIsometricToRoundSphere_pos {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {c₁ : ℝ}
    (h : IsIsometricToRoundSphere I M c₁) : 0 < c₁ :=
  ((isIsometricToRoundSphere_iff I M c₁).mp h).1

private lemma riemannianIsometry_sphere_congr {m n : ℕ} (h : m = n) {r : ℝ} (hr : 0 < r)
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1)]
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1)] :
    Nonempty (TauCeti.RiemannianIsometry (𝓡 m) (𝓡 n)
      (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin (m + 1))) (n := m) r hr))
      (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) r hr))) := by
  subst h
  exact ⟨TauCeti.RiemannianIsometry.refl (𝓡 m) _⟩

/-- Non-vacuity witness: the round sphere of radius `(√c₁)⁻¹` (`0 < c₁`) in `ℝ^{m+1}` is
isometric to the round `m`-sphere of constant curvature `c₁`. -/
theorem isIsometricToRoundSphere_self {m : ℕ} {c₁ : ℝ} (hc₁ : 0 < c₁) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
      TauCeti.finrank_euclideanSpace_fin_succ_fact m
    IsIsometricToRoundSphere (𝓡 m)
      (TauCeti.WithMetric (TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin (m + 1))) (n := m) (Real.sqrt c₁)⁻¹
        (inv_pos.mpr (Real.sqrt_pos.mpr hc₁)))) c₁ := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact m
  rw [isIsometricToRoundSphere_iff]
  refine ⟨hc₁, ?_⟩
  let _ : Fact (Module.finrank ℝ
      (EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1))) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))
  exact riemannianIsometry_sphere_congr finrank_euclideanSpace_fin.symm
    (inv_pos.mpr (Real.sqrt_pos.mpr hc₁))

end RoundSpherePredicate

/-! ### 2. Ambient height function calculus and compact CMC mean-curvature bound -/

section HeightFunctionCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {c : ℝ} {φ η : M → ℝ × F}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [FiniteDimensional ℝ F] in
/-- The first coordinate of `mvfderiv I g x v` is the derivative of `y ↦ (g y).1`. -/
private lemma mvfderiv_fst_apply {g : M → ℝ × F} {x : M}
    (hg : MDifferentiableAt I 𝓘(ℝ, ℝ × F) g x) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ (g y).1) x v = (mvfderiv I g x v).1 := by
  let pr : ℝ × F →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ F
  have hcomp : (fun y ↦ (g y).1) = pr ∘ g := rfl
  rw [hcomp, TauCeti.mvfderiv_comp_apply_of_differentiableAt pr.differentiableAt hg,
    ContinuousLinearMap.fderiv]
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- At every point `x` of a spacelike de Sitter hypersurface, the time coordinate `(η x).1` of the
unit timelike normal satisfies `1 ≤ ((η x).1)²` and hence `(η x).1 ≠ 0`. -/
private lemma one_le_sq_fst_normal (h : IsSpacelikeDeSitterHypersurface I c φ η) (x : M) :
    1 ≤ (η x).1 ^ 2 := by
  have hη := h.lorentzForm_η_self x
  rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq] at hη
  nlinarith [sq_nonneg ‖(η x).2‖]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- On a connected spacelike de Sitter hypersurface, the time coordinate `(η x).1` has constant
strict sign on `M`. -/
private lemma fst_normal_const_sign [ConnectedSpace M]
    (h : IsSpacelikeDeSitterHypersurface I c φ η) :
    (∀ x, 0 < (η x).1) ∨ (∀ x, (η x).1 < 0) := by
  have hne : ∀ x, (η x).1 ≠ 0 := fun x h0 ↦ by
    have h1 := one_le_sq_fst_normal h x
    rw [h0] at h1
    norm_num at h1
  have hcont : Continuous (fun x : M ↦ (η x).1) :=
    continuous_fst.comp h.contMDiff_η.continuous
  let U : Set M := {x | 0 < (η x).1}
  have hUopen : IsOpen U := isOpen_lt continuous_const hcont
  have hUcompl : Uᶜ = {x | (η x).1 < 0} := by
    ext x
    simp only [U, mem_compl_iff, mem_ofPred_eq, not_lt]
    exact ⟨fun hle ↦ lt_of_le_of_ne hle (hne x), fun hlt ↦ hlt.le⟩
  have hUclosed : IsClosed U := isOpen_compl_iff.mp (hUcompl ▸ isOpen_lt hcont continuous_const)
  have hclopen : IsClopen U := ⟨hUclosed, hUopen⟩
  rcases isClopen_iff.mp hclopen with hEmpty | hUniv
  · right
    intro x
    have hx : x ∈ Uᶜ := by simp [hEmpty]
    rwa [hUcompl] at hx
  · left
    intro x
    have hx : x ∈ U := by simp [hUniv]
    exact hx

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- On a connected spacelike de Sitter hypersurface, `(η x).1` and `(η y).1` always have the same
strict sign: `0 < (η x).1 * (η y).1`. -/
private lemma mul_fst_normal_pos [ConnectedSpace M]
    (h : IsSpacelikeDeSitterHypersurface I c φ η) (x y : M) :
    0 < (η x).1 * (η y).1 := by
  rcases fst_normal_const_sign h with hpos | hneg
  · exact mul_pos (hpos x) (hpos y)
  · exact mul_pos_of_neg_of_neg (hneg x) (hneg y)

/-- Elementary algebraic consequence of the extremal height-function bounds at the global maximum
and minimum: if `η_max` and `η_min` have the same strict sign, satisfy `η² = 1 + c φ²`, and
`η_max * a ≤ c * φ_max` while `c * φ_min ≤ η_min * a`, then `a² < c`. -/
private lemma sq_lt_of_extremal_bounds {c η_max φ_max η_min φ_min a : ℝ}
    (hc : 0 < c) (hsign : 0 < η_max * η_min)
    (hsq_max : η_max ^ 2 = 1 + c * φ_max ^ 2)
    (hsq_min : η_min ^ 2 = 1 + c * φ_min ^ 2)
    (hmax : η_max * a ≤ c * φ_max)
    (hmin : c * φ_min ≤ η_min * a) :
    a ^ 2 < c := by
  by_cases hnonneg : 0 ≤ η_max * a
  · have hsq : (η_max * a) ^ 2 ≤ (c * φ_max) ^ 2 := by nlinarith
    have hpos : 0 < 1 + c * φ_max ^ 2 := by positivity
    have hlt : a ^ 2 * (1 + c * φ_max ^ 2) < c * (1 + c * φ_max ^ 2) := by
      calc a ^ 2 * (1 + c * φ_max ^ 2) = (η_max * a) ^ 2 := by rw [← hsq_max]; ring
        _ ≤ (c * φ_max) ^ 2 := hsq
        _ < c * (1 + c * φ_max ^ 2) := by nlinarith
    exact lt_of_mul_lt_mul_right hlt hpos.le
  · push Not at hnonneg
    have hneg_min : η_min * a < 0 := by
      have hprod : (η_max * η_min) * (η_min * a) = η_min ^ 2 * (η_max * a) := by ring
      have hmin_pos : 0 < η_min ^ 2 := by nlinarith [sq_nonneg φ_min]
      nlinarith
    have hsq : (η_min * a) ^ 2 ≤ (c * φ_min) ^ 2 := by nlinarith
    have hpos : 0 < 1 + c * φ_min ^ 2 := by positivity
    have hlt : a ^ 2 * (1 + c * φ_min ^ 2) < c * (1 + c * φ_min ^ 2) := by
      calc a ^ 2 * (1 + c * φ_min ^ 2) = (η_min * a) ^ 2 := by rw [← hsq_min]; ring
        _ ≤ (c * φ_min) ^ 2 := hsq
        _ < c * (1 + c * φ_min ^ 2) := by nlinarith
    exact lt_of_mul_lt_mul_right hlt hpos.le

/-- **Hessian of the ambient height function** `h₀(x) = (φ x).1` on a spacelike de Sitter
hypersurface: `Hess h₀(v, w) = -(η x).1 ⟪A_x v, w⟫ - c (φ x).1 ⟪v, w⟫`. -/
theorem hessian_fst_eq
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (h : IsSpacelikeDeSitterHypersurface I c φ η) (x : M) (v w : TangentSpace I x) :
    TauCeti.Manifold.hessian I (fun y ↦ (φ y).1) x v w =
      -(η x).1 * inner ℝ (shapeOp I φ η x v) w - c * (φ x).1 * inner ℝ v w := by
  have hmin : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by simp
  let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le hmin
  let V : Π y : M, TangentSpace I y := FiberBundle.extend E v
  let W : Π y : M, TangentSpace I y := FiberBundle.extend E w
  have hV : MDiffAt (T% V) x := FiberBundle.mdifferentiableAt_extend I E v
  have hW : MDiffAt (T% W) x := FiberBundle.mdifferentiableAt_extend I E w
  have hVx : V x = v := FiberBundle.extend_apply_self E v
  have hWx : W x = w := FiberBundle.extend_apply_self E w
  have hfst : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ (φ y).1) :=
    (ContinuousLinearMap.fst ℝ ℝ F).contMDiff.comp h.contMDiff_φ
  have hfst2 : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ (φ y).1) x :=
    (hfst.of_le (by simp)).contMDiffAt
  have hderiv_eq : (fun y ↦ mvfderiv I (fun z ↦ (φ z).1) y (W y)) =
      fun y ↦ (mvfderiv I φ y (W y)).1 :=
    funext fun y ↦ mvfderiv_fst_apply ((h.contMDiff_φ y).mdifferentiableAt (by simp)) (W y)
  have hdφW : MDifferentiableAt I 𝓘(ℝ, ℝ × F) (fun y ↦ mvfderiv I φ y (W y)) x :=
    TauCeti.mdifferentiableAt_mvfderiv_apply (h.contMDiff_φ x) (by simp) hW
  have hgauss := congrArg Prod.fst (h.gauss hV hW)
  simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul, hVx, hWx] at hgauss
  rw [← hVx, ← hWx, TauCeti.Manifold.hessian_apply_eq_mvfderiv_sub x hfst2 V W hW,
    hderiv_eq, mvfderiv_fst_apply hdφW (V x),
    mvfderiv_fst_apply ((h.contMDiff_φ x).mdifferentiableAt (by simp)), hVx, hWx, hgauss]
  ring

/-- **Laplace–Beltrami operator of the ambient height function** `h₀(x) = (φ x).1`:
`Δ h₀(x) = m ((η x).1 f(x) - c (φ x).1)`. -/
theorem laplaceBeltrami_fst_eq
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (h : IsSpacelikeDeSitterHypersurface I c φ η) (x : M) :
    TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (φ y).1) x =
      (Module.finrank ℝ E : ℝ) * ((η x).1 * meanCurv I φ η x - c * (φ x).1) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian I (fun y ↦ (φ y).1) x b]
  have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      TauCeti.Manifold.hessian I (fun y ↦ (φ y).1) x (b i) (b i) =
        -(η x).1 * inner ℝ (shapeOp I φ η x (b i)) (b i) - c * (φ x).1 := by
    rw [hessian_fst_eq h x (b i) (b i), b.inner_eq_one i, mul_one]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, TauCeti.finrank_tangentSpace x]
  have htr : ∑ i, inner ℝ (shapeOp I φ η x (b i)) (b i) =
      -(Module.finrank ℝ E : ℝ) * meanCurv I φ η x := by
    by_cases hdim : 0 < Module.finrank ℝ E
    · rw [← trace_shapeOp_eq I φ η hdim x,
        LinearMap.trace_eq_sum_inner (shapeOp I φ η x).toLinearMap b]
      exact Finset.sum_congr rfl fun i _ ↦ real_inner_comm (b i) _
    · have hm0 : Module.finrank ℝ E = 0 := Nat.eq_zero_of_not_pos hdim
      have hcard0 : Fintype.card (Fin (Module.finrank ℝ (TangentSpace I x))) = 0 := by
        rw [Fintype.card_fin, TauCeti.finrank_tangentSpace x, hm0]
      have : IsEmpty (Fin (Module.finrank ℝ (TangentSpace I x))) :=
        Fintype.card_eq_zero_iff.mp hcard0
      simp [hm0]
  rw [htr]
  ring

/-- At a critical point of the ambient height function `x ↦ (φ x).1`, the ambient orthogonal
splitting yields `((η x).1)² = 1 + c ((φ x).1)²`. -/
theorem sq_fst_normal_at_critical (h : IsSpacelikeDeSitterHypersurface I c φ η) (x : M)
    (hcrit : ∀ v : TangentSpace I x, (mvfderiv I φ x v).1 = 0) :
    (η x).1 ^ 2 = 1 + c * (φ x).1 ^ 2 := by
  have hdec := h.ambient_decomp x ((1 : ℝ), (0 : F))
  dsimp only at hdec
  have hv0 : Riemannian.Tensor.rieszDual (I := I) x
      ((TauCeti.lorentzForm ((1 : ℝ), (0 : F))).comp (mvfderiv I φ x)) = 0 := by
    refine ext_inner_right ℝ fun u ↦ ?_
    rw [Riemannian.Tensor.inner_rieszDual, ContinuousLinearMap.comp_apply,
      TauCeti.lorentzForm_apply, inner_zero_left, inner_zero_left, one_mul, zero_sub,
      hcrit u, neg_zero]
  have hφe : TauCeti.lorentzForm (φ x) ((1 : ℝ), (0 : F)) = -(φ x).1 := by
    simp [TauCeti.lorentzForm_apply]
  have hηe : TauCeti.lorentzForm (η x) ((1 : ℝ), (0 : F)) = -(η x).1 := by
    simp [TauCeti.lorentzForm_apply]
  rw [hv0, map_zero, zero_add, hφe, hηe] at hdec
  have hfst := congrArg Prod.fst hdec
  simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul] at hfst
  linarith

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Helper: at any local extremum of `y ↦ (φ y).1`, the differential of `φ` has zero first
component. -/
private lemma mvfderiv_fst_eq_zero_of_isLocalExtr [I.Boundaryless]
    (h : IsSpacelikeDeSitterHypersurface I c φ η) {x : M}
    (hextr : IsLocalExtr (fun y ↦ (φ y).1) x) (v : TangentSpace I x) :
    (mvfderiv I φ x v).1 = 0 := by
  have hmem : x ∈ TauCeti.criticalPoints I (fun y ↦ (φ y).1) := hextr.mem_criticalPoints
  have h0 : mvfderiv I (fun y ↦ (φ y).1) x = 0 := TauCeti.mem_criticalPoints.1 hmem
  rw [← mvfderiv_fst_apply ((h.contMDiff_φ x).mdifferentiableAt (by simp)), h0]
  rfl

/-- **Compact CMC mean-curvature bound**: on a compact connected boundaryless spacelike
hypersurface of positive dimension in `deSitterSpaceWith F c`, constant mean curvature `f₀`
necessarily satisfies `f₀² < c`. -/
theorem sq_meanCurv_lt_of_const_meanCurv [I.Boundaryless] [CompactSpace M] [ConnectedSpace M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hm : 0 < Module.finrank ℝ E)
    (h : IsSpacelikeDeSitterHypersurface I c φ η) {f₀ : ℝ}
    (hf : ∀ x, meanCurv I φ η x = f₀) :
    f₀ ^ 2 < c := by
  have hfst : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ (φ y).1) :=
    (ContinuousLinearMap.fst ℝ ℝ F).contMDiff.comp h.contMDiff_φ
  have hfst2 : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ (φ y).1) := hfst.of_le (by simp)
  obtain ⟨x_max, -, hmax_on⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    hfst.continuous.continuousOn
  obtain ⟨x_min, -, hmin_on⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    hfst.continuous.continuousOn
  have hmax : IsLocalMax (fun y ↦ (φ y).1) x_max := hmax_on.isLocalMax Filter.univ_mem
  have hmin : IsLocalMin (fun y ↦ (φ y).1) x_min := hmin_on.isLocalMin Filter.univ_mem
  have hsq_max : (η x_max).1 ^ 2 = 1 + c * (φ x_max).1 ^ 2 :=
    sq_fst_normal_at_critical h x_max (mvfderiv_fst_eq_zero_of_isLocalExtr h (Or.inr hmax))
  have hsq_min : (η x_min).1 ^ 2 = 1 + c * (φ x_min).1 ^ 2 :=
    sq_fst_normal_at_critical h x_min (mvfderiv_fst_eq_zero_of_isLocalExtr h (Or.inl hmin))
  have hΔmax := TauCeti.Manifold.laplaceBeltrami_nonpos_of_isLocalMax (hfst2 x_max) hmax
  have hΔmin := TauCeti.Manifold.laplaceBeltrami_nonneg_of_isLocalMin (hfst2 x_min) hmin
  rw [laplaceBeltrami_fst_eq h x_max, hf x_max] at hΔmax
  rw [laplaceBeltrami_fst_eq h x_min, hf x_min] at hΔmin
  have hm_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr hm
  have hle_max : (η x_max).1 * f₀ ≤ c * (φ x_max).1 := by
    have hsub : (η x_max).1 * f₀ - c * (φ x_max).1 ≤ 0 :=
      nonpos_of_mul_nonpos_right hΔmax hm_pos
    linarith
  have hle_min : c * (φ x_min).1 ≤ (η x_min).1 * f₀ := by
    have hsub : 0 ≤ (η x_min).1 * f₀ - c * (φ x_min).1 :=
      nonneg_of_mul_nonneg_right hΔmin hm_pos
    linarith
  exact sq_lt_of_extremal_bounds h.hc (mul_fst_normal_pos h x_max x_min)
    hsq_max hsq_min hle_max hle_min

end HeightFunctionCalculus

/-! ### 3. Parallel shape operator rigidity (`∇A = 0` implies totally umbilical) -/

section ParallelRigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The `k`-fold composition power `S^k` of a tangent endomorphism field `S`. -/
private def endoPow (S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) :
    ℕ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x
  | 0 => fun y ↦ ContinuousLinearMap.id ℝ (TangentSpace I y)
  | k + 1 => fun y ↦ (S y).comp (endoPow S k y)

omit [FiniteDimensional ℝ E] in
/-- Powers of a smooth endomorphism field are smooth. -/
private lemma isSmoothEndo_endoPow {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hS : Riemannian.IsSmoothEndo I S) : ∀ k : ℕ, Riemannian.IsSmoothEndo I (endoPow S k)
  | 0 => Riemannian.isSmoothEndo_id
  | k + 1 => by
    rw [Riemannian.isSmoothEndo_def]
    exact ((Riemannian.isSmoothEndo_def I S).mp hS).clm_bundle_comp
      ((Riemannian.isSmoothEndo_def I (endoPow S k)).mp (isSmoothEndo_endoPow hS k))

/-- Product rule for `Riemannian.endoCovDeriv` of a composition of smooth endomorphism fields. -/
private lemma endoCovDeriv_comp_apply
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {S T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hS : Riemannian.IsSmoothEndo I S) (hT : Riemannian.IsSmoothEndo I T)
    (x : M) (u v : TangentSpace I x) :
    Riemannian.endoCovDeriv I (fun y ↦ (S y).comp (T y)) x u v =
      Riemannian.endoCovDeriv I S x u (T x v) + S x (Riemannian.endoCovDeriv I T x u v) := by
  let cov := CovariantDerivative.leviCivitaConnection I M
  have hSd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (S y)) x :=
    (((Riemannian.isSmoothEndo_def I S).mp hS) x).mdifferentiableAt (by simp)
  have hTd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (T y)) x :=
    (((Riemannian.isSmoothEndo_def I T).mp hT) x).mdifferentiableAt (by simp)
  have hSTd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y ((S y).comp (T y))) x :=
    hSd.clm_bundle_comp hTd
  let V : Π y : M, TangentSpace I y := FiberBundle.extend E v
  have hV : MDiffAt (T% V) x := FiberBundle.mdifferentiableAt_extend I E v
  have hTV : MDiffAt (T% (fun y ↦ T y (V y))) x := hTd.clm_bundle_apply hV
  have h1 := CovariantDerivative.hom_apply cov cov hSTd hV u
  have h2 := CovariantDerivative.hom_apply cov cov hSd hTV u
  have h3 := CovariantDerivative.hom_apply cov cov hTd hV u
  simp only [V, FiberBundle.extend_apply_self, ContinuousLinearMap.comp_apply] at h1 h2 h3
  rw [Riemannian.endoCovDeriv_def, Riemannian.endoCovDeriv_def, Riemannian.endoCovDeriv_def,
    h1, h2, h3, map_sub]
  abel

/-- All powers of a smooth parallel endomorphism field are parallel. -/
private lemma endoCovDeriv_endoPow_eq_zero
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hS : Riemannian.IsSmoothEndo I S) (hpar : ∀ x, Riemannian.endoCovDeriv I S x = 0) :
    ∀ k x, Riemannian.endoCovDeriv I (endoPow S k) x = 0
  | 0, x => by
    rw [Riemannian.endoCovDeriv_def]
    exact CovariantDerivative.hom_id _ x
  | k + 1, x => by
    ext u v
    change Riemannian.endoCovDeriv I (fun y ↦ (S y).comp (endoPow S k y)) x u v = 0
    rw [endoCovDeriv_comp_apply hS (isSmoothEndo_endoPow hS k) x u v,
      hpar x, endoCovDeriv_endoPow_eq_zero hS hpar k x]
    simp

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Eigenvalue action of `endoPow S k`. -/
private lemma endoPow_apply_eigenvector
    {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x} {x : M}
    {v : TangentSpace I x} {μ : ℝ} (hv : S x v = μ • v) :
    ∀ k : ℕ, endoPow S k x v = (μ ^ k) • v
  | 0 => by simp [endoPow]
  | k + 1 => by
    simp only [endoPow, ContinuousLinearMap.comp_apply,
      endoPow_apply_eigenvector hv k, map_smul, hv, smul_smul, pow_succ]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Trace of `endoPow S k` expressed as the `k`-th power sum of eigenvalues. -/
private lemma endoTrace_endoPow_eq_sum_pow
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    {ι : Type*} [Fintype ι] {x : M}
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (μ : ι → ℝ)
    (heig : ∀ i, S x (b i) = μ i • b i) (k : ℕ) :
    Riemannian.endoTrace I (endoPow S k) x = ∑ i, μ i ^ k := by
  rw [Riemannian.endoTrace_eq_sum _ x b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [endoPow_apply_eigenvector (heig i) k, real_inner_smul_left, b.inner_eq_one i, mul_one]

/-- A smooth parallel endomorphism field on a connected Riemannian manifold has constant trace. -/
private lemma endoTrace_eq_of_endoCovDeriv_eq_zero [PreconnectedSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hS : Riemannian.IsSmoothEndo I S) (hpar : ∀ x, Riemannian.endoCovDeriv I S x = 0)
    (x y : M) :
    Riemannian.endoTrace I S x = Riemannian.endoTrace I S y := by
  have htr_diff : MDifferentiable I 𝓘(ℝ) (Riemannian.endoTrace I S) :=
    (Riemannian.contMDiff_endoTrace hS).mdifferentiable (by simp)
  refine htr_diff.apply_eq_of_mfderiv_eq_zero (fun z ↦ ?_) x y
  rw [← TauCeti.mvfderiv_eq_zero_iff]
  ext w
  rw [zero_apply]
  let cov := CovariantDerivative.leviCivitaConnection I M
  have hcov := CovariantDerivative.isMetricCompatible_leviCivitaConnection I (M := M)
  have hSd : MDiffAt (fun p ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun q ↦ TangentSpace I q →L[ℝ] TangentSpace I q) p (S p)) z :=
    (((Riemannian.isSmoothEndo_def I S).mp hS) z).mdifferentiableAt (by simp)
  let B : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ :=
    fun p ↦ (innerSL ℝ : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ).comp (S p)
  have hB : ∀ ⦃σ τ : Π p : M, TangentSpace I p⦄, MDiffAt (T% σ) z → MDiffAt (T% τ) z →
      MDiffAt (fun p ↦ B p (σ p) (τ p)) z := fun σ τ hσ hτ ↦ by
    simpa [B] using TauCeti.Manifold.mdifferentiableAt_inner (hSd.clm_bundle_apply hσ) hτ
  have htr_fun : (fun p ↦ TauCeti.bilinFormTrace (B p).toLinearMap₁₂) =
      Riemannian.endoTrace I S := by
    funext p
    rw [TauCeti.bilinFormTrace_eq_sum _ (stdOrthonormalBasis ℝ (TangentSpace I p)),
      Riemannian.endoTrace_eq_sum S p (stdOrthonormalBasis ℝ (TangentSpace I p))]
    rfl
  let b := stdOrthonormalBasis ℝ (TangentSpace I z)
  rw [← htr_fun, hcov.mvfderiv_bilinFormTrace hB b w]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hbi : MDiffAt (T% (FiberBundle.extend E (b i))) z :=
    FiberBundle.mdifferentiableAt_extend I E (b i)
  have hderiv := cov.derivBilinearTensor_apply hB hbi hbi w
  have hmet := hcov.mvfderiv_inner_eq (fun _ ↦ w) (hSd.clm_bundle_apply hbi) hbi
  have hhom := CovariantDerivative.hom_apply cov cov hSd hbi w
  simp only [FiberBundle.extend_apply_self, B, ContinuousLinearMap.coe_comp,
    Function.comp_apply, innerSL_apply_apply] at hderiv hmet hhom
  have h0 : (cov.hom cov S z) w (b i) = 0 := by
    rw [← Riemannian.endoCovDeriv_def, hpar z]
    simp
  rw [h0] at hhom
  have hcovS : cov (fun p ↦ S p (FiberBundle.extend E (b i) p)) z w =
      S z (cov (FiberBundle.extend E (b i)) z w) := sub_eq_zero.mp hhom.symm
  rw [hderiv, hmet, hcovS]
  ring

/-- **Power-sum spectrum inclusion**: if two finite families of real numbers have equal `k`-th
power sums for all `k : ℕ`, then every value in the first family occurs in the second. -/
private lemma exists_eq_of_sum_pow_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {lam : ι₁ → ℝ} {μ : ι₂ → ℝ}
    (hpow : ∀ k : ℕ, ∑ i, lam i ^ k = ∑ j, μ j ^ k) (i₀ : ι₁) :
    ∃ j : ι₂, lam i₀ = μ j := by
  have heval : ∀ P : ℝ[X], ∑ i, P.eval (lam i) = ∑ j, P.eval (μ j) := by
    intro P
    simp_rw [Polynomial.eval_eq_sum_range]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, hpow k]
  let P : ℝ[X] := ∏ j : ι₂, (Polynomial.X - Polynomial.C (μ j)) ^ 2
  have hP_eval (t : ℝ) : P.eval t = ∏ j : ι₂, (t - μ j) ^ 2 := by
    simp [P, Polynomial.eval_prod]
  have hP_nonneg (t : ℝ) : 0 ≤ P.eval t := by
    rw [hP_eval]
    exact Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
  have hP_zero (j₀ : ι₂) : P.eval (μ j₀) = 0 := by
    rw [hP_eval]
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by ring)
  have hsum_zero : ∑ i, P.eval (lam i) = 0 := by
    rw [heval P]
    exact Finset.sum_eq_zero fun j _ ↦ hP_zero j
  have hi₀ : P.eval (lam i₀) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hP_nonneg (lam i)).mp hsum_zero i₀
      (Finset.mem_univ i₀)
  rw [hP_eval, Finset.prod_eq_zero_iff] at hi₀
  obtain ⟨j, -, hj⟩ := hi₀
  exact ⟨j, sub_eq_zero.mp (sq_eq_zero_iff.mp hj)⟩

/-- Helper: curvature tensor pairing `⟪R(b i, b j) b j, b i⟫` in an orthonormal eigenbasis of the
shape operator for distinct indices `i ≠ j`. -/
private lemma inner_curvatureTensor_eigenbasis_eq [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {c : ℝ} {φ η : M → ℝ × F} (h : IsSpacelikeDeSitterHypersurface I c φ η)
    {ι : Type*} [Fintype ι] {x : M}
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (μ : ι → ℝ)
    (heig : ∀ i, shapeOp I φ η x (b i) = μ i • b i) {i j : ι} (hij : i ≠ j) :
    inner ℝ ((CovariantDerivative.leviCivitaConnection I M).curvatureTensor x (b i) (b j) (b j))
        (b i) = c - μ i * μ j := by
  have hij0 : inner ℝ (b i) (b j) = 0 := b.inner_eq_zero hij
  rw [h.curvatureTensor_eq x (b i) (b j) (b j), heig i, heig j,
    b.inner_eq_one j, hij0, zero_smul, sub_zero, one_smul,
    real_inner_smul_left, real_inner_smul_left, b.inner_eq_one j, hij0,
    mul_one, mul_zero, zero_smul, sub_zero, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, b.inner_eq_one i]
  ring

/-- **Parallel shape operator rigidity**: a compact connected boundaryless spacelike hypersurface
of positive dimension in `deSitterSpaceWith F c` with parallel shape operator (`∇A = 0`) is
totally umbilical and has constant mean curvature `f₀` satisfying `f₀² < c`. -/
theorem isTotallyUmbilical_of_endoCovDeriv_eq_zero [I.Boundaryless] [T2Space M]
    [CompactSpace M] [ConnectedSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {c : ℝ} {φ η : M → ℝ × F} (hm : 0 < Module.finrank ℝ E)
    (h : IsSpacelikeDeSitterHypersurface I c φ η)
    (hpar : ∀ x, Riemannian.endoCovDeriv I (shapeOp I φ η) x = 0) :
    IsTotallyUmbilical I φ η ∧ ∃ f₀ : ℝ, (∀ x, meanCurv I φ η x = f₀) ∧ f₀ ^ 2 < c := by
  let A := shapeOp I φ η
  have hA_smooth : Riemannian.IsSmoothEndo I A :=
    (Riemannian.isSmoothEndo_def I A).mpr h.contMDiff_shapeOp
  have hA_symm : Riemannian.IsSymmetricEndo A :=
    (Riemannian.isSymmetricEndo_iff A).mpr h.inner_shapeOp_symm
  have hA_cod : Riemannian.IsCodazziEndo I A :=
    (Riemannian.isCodazziEndo_iff I A).mpr fun x u v ↦ by
      rw [Riemannian.endoCovDeriv_def]
      exact h.codazzi x u v
  have hpow_const : ∀ (k : ℕ) (x y : M),
      Riemannian.endoTrace I (endoPow A k) x = Riemannian.endoTrace I (endoPow A k) y :=
    fun k x y ↦ endoTrace_eq_of_endoCovDeriv_eq_zero (isSmoothEndo_endoPow hA_smooth k)
      (endoCovDeriv_endoPow_eq_zero hA_smooth hpar k) x y
  -- Global maximum and minimum of the height function `h₀(y) = (φ y).1`.
  have hfst : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ (φ y).1) :=
    (ContinuousLinearMap.fst ℝ ℝ F).contMDiff.comp h.contMDiff_φ
  have hfst2 : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ (φ y).1) := hfst.of_le (by simp)
  obtain ⟨x_max, -, hmax_on⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    hfst.continuous.continuousOn
  obtain ⟨x_min, -, hmin_on⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    hfst.continuous.continuousOn
  have hmax : IsLocalMax (fun y ↦ (φ y).1) x_max := hmax_on.isLocalMax Filter.univ_mem
  have hmin : IsLocalMin (fun y ↦ (φ y).1) x_min := hmin_on.isLocalMin Filter.univ_mem
  have hsq_max : (η x_max).1 ^ 2 = 1 + c * (φ x_max).1 ^ 2 :=
    sq_fst_normal_at_critical h x_max (mvfderiv_fst_eq_zero_of_isLocalExtr h (Or.inr hmax))
  have hsq_min : (η x_min).1 ^ 2 = 1 + c * (φ x_min).1 ^ 2 :=
    sq_fst_normal_at_critical h x_min (mvfderiv_fst_eq_zero_of_isLocalExtr h (Or.inl hmin))
  obtain ⟨b_max, μ_max, heig_max⟩ := Riemannian.exists_eigenbasis_of_isSymmetricEndo hA_symm x_max
  obtain ⟨b_min, μ_min, heig_min⟩ := Riemannian.exists_eigenbasis_of_isSymmetricEndo hA_symm x_min
  -- Mean curvature is constant `f₀` and `f₀² < c`.
  have htr_const : ∀ x, Riemannian.endoTrace I A x = Riemannian.endoTrace I A x_max := fun x ↦
    endoTrace_eq_of_endoCovDeriv_eq_zero hA_smooth hpar x x_max
  let f₀ : ℝ := meanCurv I φ η x_max
  have hf_const : ∀ x, meanCurv I φ η x = f₀ := by
    intro x
    have hm0 : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have h1 := htr_const x
    rw [Riemannian.endoTrace_def, Riemannian.endoTrace_def,
      trace_shapeOp_eq I φ η hm x, trace_shapeOp_eq I φ η hm x_max] at h1
    have h2 : (Module.finrank ℝ E : ℝ) * meanCurv I φ η x =
        (Module.finrank ℝ E : ℝ) * f₀ := by linarith
    exact mul_left_cancel₀ hm0 h2
  have hf₀_lt : f₀ ^ 2 < c := sq_meanCurv_lt_of_const_meanCurv hm h hf_const
  -- `|A|²` is constant, since `|A|² = tr(A²)`.
  have hHS_const : ∀ x, Riemannian.hilbertSchmidtNormSq I A x =
      Riemannian.hilbertSchmidtNormSq I A x_max := by
    intro x
    have h2 (y : M) : Riemannian.hilbertSchmidtNormSq I A y =
        Riemannian.endoTrace I (endoPow A 2) y := by
      rw [Riemannian.hilbertSchmidtNormSq_eq_trace_comp hA_symm y, Riemannian.endoTrace_def]
      rfl
    rw [h2 x, h2 x_max]
    exact hpow_const 2 x x_max
  -- Prove total umbilicity at every point `x : M`.
  have humb : IsTotallyUmbilical I φ η := by
    rw [isTotallyUmbilical_iff_exists_smul I φ η hm]
    intro x
    obtain ⟨b, μ, heig⟩ := Riemannian.exists_eigenbasis_of_isSymmetricEndo hA_symm x
    -- Every eigenvalue `μ i` at `x` satisfies `(μ i)² < c`.
    have hμ_sq_lt : ∀ i, μ i ^ 2 < c := by
      intro i
      have hpow_max : ∀ k : ℕ, ∑ p, μ p ^ k = ∑ q, μ_max q ^ k := fun k ↦ by
        rw [← endoTrace_endoPow_eq_sum_pow b μ heig k,
          ← endoTrace_endoPow_eq_sum_pow b_max μ_max heig_max k]
        exact hpow_const k x x_max
      have hpow_min : ∀ k : ℕ, ∑ p, μ p ^ k = ∑ q, μ_min q ^ k := fun k ↦ by
        rw [← endoTrace_endoPow_eq_sum_pow b μ heig k,
          ← endoTrace_endoPow_eq_sum_pow b_min μ_min heig_min k]
        exact hpow_const k x x_min
      obtain ⟨j₁, hj₁⟩ := exists_eq_of_sum_pow_eq hpow_max i
      obtain ⟨j₂, hj₂⟩ := exists_eq_of_sum_pow_eq hpow_min i
      have hHmax := TauCeti.Manifold.hessian_self_nonpos_of_isLocalMax (hfst2 x_max) hmax
        (b_max j₁)
      have hHmin := TauCeti.Manifold.hessian_self_nonneg_of_isLocalMin (hfst2 x_min) hmin
        (b_min j₂)
      rw [hessian_fst_eq h x_max (b_max j₁) (b_max j₁), heig_max j₁,
        real_inner_smul_left, b_max.inner_eq_one j₁, mul_one, ← hj₁] at hHmax
      rw [hessian_fst_eq h x_min (b_min j₂) (b_min j₂), heig_min j₂,
        real_inner_smul_left, b_min.inner_eq_one j₂, mul_one, ← hj₂] at hHmin
      have hbound := sq_lt_of_extremal_bounds (a := -μ i) h.hc (mul_fst_normal_pos h x_max x_min)
        hsq_max hsq_min (by linarith) (by linarith)
      simpa [neg_sq] using hbound
    -- Apply Cheng–Yau Bochner identity at `x`: the curvature sum vanishes.
    have hboch := Riemannian.chengYau_bochner_identity hA_smooth hA_symm hA_cod x b μ heig
    have hlap0 :
        TauCeti.Manifold.laplaceBeltrami I (Riemannian.hilbertSchmidtNormSq I A) x = 0 := by
      have hfun : Riemannian.hilbertSchmidtNormSq I A =
          fun _ ↦ Riemannian.hilbertSchmidtNormSq I A x_max := funext hHS_const
      rw [hfun, TauCeti.Manifold.laplaceBeltrami_const]
    have hcy0 : Riemannian.chengYauOp I A (Riemannian.endoTrace I A) x = 0 := by
      have hfun : Riemannian.endoTrace I A = fun _ ↦ Riemannian.endoTrace I A x_max :=
        funext htr_const
      rw [Riemannian.chengYauOp_def, hfun]
      simp [TauCeti.Manifold.hessian_const]
    have hcov0 : Riemannian.covDerivNormSq I A x = 0 :=
      (Riemannian.covDerivNormSq_eq_zero_iff A x).mpr (hpar x)
    rw [hlap0, hcy0, hcov0] at hboch
    have hsum0 : ∑ i, ∑ j,
        inner ℝ ((CovariantDerivative.leviCivitaConnection I M).curvatureTensor x
          (b i) (b j) (b j)) (b i) * (μ i - μ j) ^ 2 = 0 := by linarith
    have hterm_nonneg : ∀ i j,
        0 ≤ inner ℝ ((CovariantDerivative.leviCivitaConnection I M).curvatureTensor x
          (b i) (b j) (b j)) (b i) * (μ i - μ j) ^ 2 := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp
      · rw [inner_curvatureTensor_eigenbasis_eq h b μ heig hij]
        have hpos : 0 < c - μ i * μ j := by
          have hi := hμ_sq_lt i
          have hj := hμ_sq_lt j
          nlinarith [sq_nonneg (μ i - μ j)]
        exact mul_nonneg hpos.le (sq_nonneg _)
    have hall_eq : ∀ i j, μ i = μ j := by
      intro i j
      by_cases hij : i = j
      · exact congrArg μ hij
      · have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦
          Finset.sum_nonneg fun q _ ↦ hterm_nonneg p q).mp hsum0 i (Finset.mem_univ i)
        have hij0 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦
          hterm_nonneg i q).mp hi0 j (Finset.mem_univ j)
        rw [inner_curvatureTensor_eigenbasis_eq h b μ heig hij] at hij0
        have hpos : 0 < c - μ i * μ j := by
          have hi := hμ_sq_lt i
          have hj := hμ_sq_lt j
          nlinarith [sq_nonneg (μ i - μ j)]
        have hsq0 : (μ i - μ j) ^ 2 = 0 := (mul_eq_zero.mp hij0).resolve_left hpos.ne'
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hfin_pos : 0 < Module.finrank ℝ (TangentSpace I x) := by
      rwa [TauCeti.finrank_tangentSpace x]
    let i₀ : Fin (Module.finrank ℝ (TangentSpace I x)) := ⟨0, hfin_pos⟩
    refine ⟨μ i₀, ?_⟩
    ext v
    rw [← b.sum_repr' v, map_sum, smul_apply, ContinuousLinearMap.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, heig i, hall_eq i i₀, smul_comm]
  exact ⟨humb, f₀, hf_const, hf₀_lt⟩

end ParallelRigidity

/-! ### 4. Totally umbilical compact hypersurfaces are isometric to round spheres -/

section TotallyUmbilicalRigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {c : ℝ} {φ η : M → ℝ × F}

/-- **Constancy of mean curvature for totally umbilical hypersurfaces**: on a connected
Hausdorff spacelike hypersurface of dimension `m ≥ 2` in `deSitterSpaceWith F c`, total
umbilicity implies that the mean curvature is constant. -/
theorem const_meanCurv_of_isTotallyUmbilical [T2Space M] [ConnectedSpace M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hm : 2 ≤ Module.finrank ℝ E)
    (h : IsSpacelikeDeSitterHypersurface I c φ η)
    (humb : IsTotallyUmbilical I φ η) :
    ∃ f₀ : ℝ, ∀ x, meanCurv I φ η x = f₀ := by
  have hA_eq : shapeOp I φ η =
      fun y ↦ (-meanCurv I φ η y) • ContinuousLinearMap.id ℝ (TangentSpace I y) :=
    funext ((isTotallyUmbilical_iff I φ η).mp humb)
  have hf_smooth : ContMDiff I 𝓘(ℝ) ∞ (meanCurv I φ η) := h.contMDiff_meanCurv
  have hf_diff : MDifferentiable I 𝓘(ℝ) (meanCurv I φ η) := hf_smooth.mdifferentiable (by simp)
  have hmf0 : ∀ x, mfderiv I 𝓘(ℝ) (meanCurv I φ η) x = 0 := by
    intro x
    rw [← TauCeti.mvfderiv_eq_zero_iff]
    ext v
    rw [zero_apply]
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    have hdiv1 : inner ℝ (Riemannian.endoDiv I (shapeOp I φ η) x) v =
        -(Module.finrank ℝ E : ℝ) * mvfderiv I (meanCurv I φ η) x v := by
      rw [Riemannian.endoDiv_def, sum_inner]
      simpa only [Riemannian.endoCovDeriv_def] using h.divergence_shapeOp_apply x b v
    have hdiv2 : inner ℝ (Riemannian.endoDiv I (shapeOp I φ η) x) v =
        -mvfderiv I (meanCurv I φ η) x v := by
      have hneg_d : mvfderiv I (fun y ↦ -meanCurv I φ η y) x v =
          -mvfderiv I (meanCurv I φ η) x v := by
        change mvfderiv I (-meanCurv I φ η) x v = _
        rw [mvfderiv_neg]
        rfl
      rw [hA_eq, Riemannian.endoDiv_smul_fun (hf_smooth.neg.of_le (by simp))
        Riemannian.isSmoothEndo_id x, Riemannian.endoDiv_id x, smul_zero, zero_add,
        ContinuousLinearMap.id_apply, TauCeti.Manifold.inner_mgradient, hneg_d]
    have hsub : ((Module.finrank ℝ E : ℝ) - 1) * mvfderiv I (meanCurv I φ η) x v = 0 := by
      linarith
    have hm1 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.ofNat_le_cast.mpr hm
      linarith
    exact (mul_eq_zero.mp hsub).resolve_left hm1
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  exact ⟨meanCurv I φ η x₀, fun x ↦ hf_diff.apply_eq_of_mfderiv_eq_zero hmf0 x x₀⟩

/-- A covering map from a path-connected space to a simply connected space is bijective. -/
private lemma bijective_of_isCoveringMap_simplyConnected {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X] [SimplyConnectedSpace Y]
    {p : X → Y} (hp : IsCoveringMap p) : Function.Bijective p := by
  refine ⟨?_, hp.surjective⟩
  intro x₁ x₂ hEq
  let γ : Path x₁ x₂ := PathConnectedSpace.somePath x₁ x₂
  let γ' : Path (p x₁) (p x₁) := (γ.map hp.continuous).cast rfl hEq
  have h0 : γ'.toContinuousMap 0 = p x₁ := γ'.source
  have hhom : γ'.toContinuousMap.HomotopicRel (Path.refl (p x₁)).toContinuousMap {0, 1} :=
    SimplyConnectedSpace.paths_homotopic γ' (Path.refl (p x₁))
  have hlift1 : γ.toContinuousMap = hp.liftPath γ'.toContinuousMap x₁ h0 :=
    (hp.eq_liftPath_iff' h0).mpr ⟨by ext t; rfl, γ.source⟩
  have hlift2 : ContinuousMap.const unitInterval x₁ =
      hp.liftPath (Path.refl (p x₁)).toContinuousMap x₁ rfl :=
    (hp.eq_liftPath_iff' rfl).mpr ⟨by ext t; rfl, rfl⟩
  have h1 := hp.liftPath_apply_one_eq_of_homotopicRel hhom x₁ h0 rfl
  rw [← hlift1, ← hlift2] at h1
  simpa [γ] using h1.symm

omit [FiniteDimensional ℝ F] in
/-- Explicit Lorentz-boost projection `L (t, z) = z - (t / (a + 1)) • b` preserves inner products
on the Lorentz-orthogonal complement of `u₀ = (a, b)` when `⟨u₀, u₀⟩_L = -1` and `1 ≤ a`. -/
private lemma inner_lorentzBoostProj_eq {u₀ : ℝ × F} (hu₀ : TauCeti.lorentzForm u₀ u₀ = -1)
    (ha : 1 ≤ u₀.1) {w₁ w₂ : ℝ × F}
    (hw₁ : TauCeti.lorentzForm u₀ w₁ = 0) (hw₂ : TauCeti.lorentzForm u₀ w₂ = 0) :
    let L : ℝ × F →L[ℝ] F :=
      ContinuousLinearMap.snd ℝ ℝ F -
        ((u₀.1 + 1)⁻¹ • ContinuousLinearMap.fst ℝ ℝ F).smulRight u₀.2
    inner ℝ (L w₁) (L w₂) = TauCeti.lorentzForm w₁ w₂ := by
  intro L
  have ha1 : u₀.1 + 1 ≠ 0 := by linarith
  have hb_sq : inner ℝ u₀.2 u₀.2 = u₀.1 ^ 2 - 1 := by
    rw [TauCeti.lorentzForm_apply] at hu₀
    linarith
  have h1 : inner ℝ u₀.2 w₁.2 = u₀.1 * w₁.1 := by
    rw [TauCeti.lorentzForm_apply] at hw₁
    linarith
  have h2 : inner ℝ u₀.2 w₂.2 = u₀.1 * w₂.1 := by
    rw [TauCeti.lorentzForm_apply] at hw₂
    linarith
  have h1' : inner ℝ w₁.2 u₀.2 = u₀.1 * w₁.1 := by rw [real_inner_comm, h1]
  have h2' : inner ℝ w₂.2 u₀.2 = u₀.1 * w₂.1 := by rw [real_inner_comm, h2]
  change inner ℝ (w₁.2 - ((u₀.1 + 1)⁻¹ * w₁.1) • u₀.2)
      (w₂.2 - ((u₀.1 + 1)⁻¹ * w₂.1) • u₀.2) = TauCeti.lorentzForm w₁ w₂
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, hb_sq, h1', h2, TauCeti.lorentzForm_apply]
  field_simp [ha1]
  ring

/-- **Totally umbilical sphere-isometry rigidity**: a compact connected boundaryless totally
umbilical spacelike hypersurface of dimension `m ≥ 2` and constant mean curvature `f₀` in
`deSitterSpaceWith F c` satisfies `0 < c - f₀²` and is globally isometric to the round `m`-sphere
of constant sectional curvature `c - f₀²`. -/
theorem isIsometricToRoundSphere_of_isTotallyUmbilical [I.Boundaryless] [T2Space M]
    [CompactSpace M] [ConnectedSpace M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hm : 2 ≤ Module.finrank ℝ E)
    (h : IsSpacelikeDeSitterHypersurface I c φ η)
    (humb : IsTotallyUmbilical I φ η) {f₀ : ℝ} (hf : ∀ x, meanCurv I φ η x = f₀) :
    0 < c - f₀ ^ 2 ∧ IsIsometricToRoundSphere I M (c - f₀ ^ 2) := by
  have hm0 : 0 < Module.finrank ℝ E := by omega
  have hf₀_lt : f₀ ^ 2 < c := sq_meanCurv_lt_of_const_meanCurv hm0 h hf
  set c₁ : ℝ := c - f₀ ^ 2 with hc₁_def
  have hc₁ : 0 < c₁ := sub_pos.mpr hf₀_lt
  refine ⟨hc₁, ?_⟩
  -- Step 1: `w₀(x) = η x - f₀ • φ x` has zero derivative, hence is constant `v₀`.
  let w₀ : M → ℝ × F := fun x ↦ η x - f₀ • φ x
  have hw₀_smooth : ContMDiff I 𝓘(ℝ, ℝ × F) ∞ w₀ :=
    h.contMDiff_η.sub ((f₀ • ContinuousLinearMap.id ℝ (ℝ × F)).contMDiff.comp h.contMDiff_φ)
  have hw₀_diff : MDifferentiable I 𝓘(ℝ, ℝ × F) w₀ := hw₀_smooth.mdifferentiable (by simp)
  have hw₀_mf0 : ∀ x, mfderiv I 𝓘(ℝ, ℝ × F) w₀ x = 0 := by
    intro x
    rw [← TauCeti.mvfderiv_eq_zero_iff]
    apply ContinuousLinearMap.ext
    intro v
    have hηd := (h.contMDiff_η x).mdifferentiableAt (by simp)
    have hsc_d : MDifferentiableAt I 𝓘(ℝ, ℝ × F) (fun y ↦ f₀ • φ y) x :=
      (((f₀ • ContinuousLinearMap.id ℝ (ℝ × F)).contMDiff.comp h.contMDiff_φ) x).mdifferentiableAt
        (by simp)
    have hsc : mvfderiv I (fun y ↦ f₀ • φ y) x v = f₀ • mvfderiv I φ x v := by
      have hfun : (fun y ↦ f₀ • φ y) = f₀ • φ := rfl
      rw [hfun, TauCeti.mvfderiv_const_smul_field]
      rfl
    have hsub : mvfderiv I w₀ x v = mvfderiv I η x v - mvfderiv I (fun y ↦ f₀ • φ y) x v := by
      change mvfderiv I (η - fun y ↦ f₀ • φ y) x v = _
      rw [mvfderiv_sub hηd hsc_d]
      rfl
    have hA : shapeOp I φ η x v = (-f₀) • v := by
      have hu := (isTotallyUmbilical_iff I φ η).mp humb x
      rw [hu, hf x]
      rfl
    rw [hsub, hsc, h.weingarten x v, hA, map_smul, neg_smul, neg_neg, sub_self]
    rfl
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  set v₀ : ℝ × F := w₀ x₀
  have hv₀_eq : ∀ x, η x - f₀ • φ x = v₀ := fun x ↦
    hw₀_diff.apply_eq_of_mfderiv_eq_zero hw₀_mf0 x x₀
  -- Step 2: Lorentz pairings of `v₀` and normalization to future-directed unit timelike `u₀`.
  have hv₀_self : TauCeti.lorentzForm v₀ v₀ = -c₁ / c := by
    have hv : v₀ = η x₀ - f₀ • φ x₀ := rfl
    rw [hv]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
      h.lorentzForm_η_self x₀, h.lorentzForm_η_φ x₀,
      TauCeti.lorentzForm_comm (φ x₀) (η x₀), h.lorentzForm_φ_self x₀]
    have hc0 : c ≠ 0 := h.hc.ne'
    rw [hc₁_def]
    field_simp [hc0]
    ring
  have hv₀_φ : ∀ x, TauCeti.lorentzForm v₀ (φ x) = -f₀ / c := by
    intro x
    rw [← hv₀_eq x]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
      h.lorentzForm_η_φ x, h.lorentzForm_φ_self x]
    ring
  have hv₀_dφ : ∀ x (v : TangentSpace I x), TauCeti.lorentzForm v₀ (mvfderiv I φ x v) = 0 := by
    intro x v
    rw [← hv₀_eq x]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
      h.lorentzForm_η_mvfderiv x v, h.lorentzForm_φ_mvfderiv x v]
    ring
  set s : ℝ := Real.sqrt (c / c₁)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos h.hc hc₁)
  have hs_sq : s ^ 2 = c / c₁ := Real.sq_sqrt (div_pos h.hc hc₁).le
  set σ : ℝ := if 0 ≤ (s • v₀).1 then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
  set u₀ : ℝ × F := (σ * s) • v₀
  have hu₀_self : TauCeti.lorentzForm u₀ u₀ = -1 := by
    simp only [u₀, map_smul, smul_apply, smul_eq_mul, hv₀_self]
    have hmul : σ * s * (σ * s) = σ ^ 2 * s ^ 2 := by ring
    rw [← mul_assoc, hmul, hσ_sq, one_mul, hs_sq]
    have hc0 : c ≠ 0 := h.hc.ne'
    have hc₁0 : c₁ ≠ 0 := hc₁.ne'
    field_simp [hc0, hc₁0]
  have hu₀_nonneg : 0 ≤ u₀.1 := by
    change 0 ≤ (σ * s) * v₀.1
    have hrew : (σ * s) * v₀.1 = σ * (s • v₀).1 := by simp [mul_assoc]
    rw [hrew]
    dsimp [σ]
    split_ifs with hge
    · linarith
    · linarith
  have hu₀_ge_one : 1 ≤ u₀.1 := by
    have hsq : 1 ≤ u₀.1 ^ 2 := by
      rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq] at hu₀_self
      nlinarith [sq_nonneg ‖u₀.2‖]
    nlinarith
  -- Step 3: Shift `φ` to the hyperplane `u₀^⊥`: `ψ x = φ x + α • u₀`.
  set α : ℝ := (σ * s) * (-f₀ / c)
  have hu₀_φ : ∀ x, TauCeti.lorentzForm u₀ (φ x) = α := fun x ↦ by
    simp only [u₀, α, map_smul, smul_apply, smul_eq_mul, hv₀_φ x]
  have hu₀_dφ : ∀ x (v : TangentSpace I x), TauCeti.lorentzForm u₀ (mvfderiv I φ x v) = 0 :=
    fun x v ↦ by
      simp only [u₀, map_smul, smul_apply, smul_eq_mul, hv₀_dφ x v, mul_zero]
  let ψ : M → ℝ × F := fun x ↦ φ x + α • u₀
  have hψ_smooth : ContMDiff I 𝓘(ℝ, ℝ × F) ∞ ψ := h.contMDiff_φ.add contMDiff_const
  have hψ_orth : ∀ x, TauCeti.lorentzForm u₀ (ψ x) = 0 := fun x ↦ by
    simp only [ψ, map_add, map_smul, smul_eq_mul, hu₀_φ x, hu₀_self]
    ring
  have hψ_self : ∀ x, TauCeti.lorentzForm (ψ x) (ψ x) = c₁⁻¹ := fun x ↦ by
    simp only [ψ, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      h.lorentzForm_φ_self x, TauCeti.lorentzForm_comm (φ x) u₀, hu₀_φ x, hu₀_self]
    have hα_sq : α ^ 2 = f₀ ^ 2 / (c * c₁) := by
      have h1 : α ^ 2 = (σ ^ 2 * s ^ 2) * (f₀ ^ 2 / c ^ 2) := by dsimp [α]; ring
      rw [h1, hσ_sq, one_mul, hs_sq]
      have hc0 : c ≠ 0 := h.hc.ne'
      have hc₁0 : c₁ ≠ 0 := hc₁.ne'
      field_simp [hc0, hc₁0]
    have hcalc : c⁻¹ + α * α + α * (α + α * -1) = c⁻¹ + α ^ 2 := by ring
    rw [hcalc, hα_sq]
    have hc0 : c ≠ 0 := h.hc.ne'
    have hc₁0 : c₁ ≠ 0 := hc₁.ne'
    have hsum : c₁ + f₀ ^ 2 = c := by linarith [hc₁_def]
    field_simp [hc0, hc₁0]
    linarith
  have hmv_ψ : ∀ x (v : TangentSpace I x), mvfderiv I ψ x v = mvfderiv I φ x v := fun x v ↦ by
    have hfun : ψ = φ + fun _ ↦ α • u₀ := rfl
    rw [hfun, mvfderiv_add ((h.contMDiff_φ x).mdifferentiableAt (by simp))
      mdifferentiableAt_const, mvfderiv_const, add_zero]
  -- Step 4: Lorentz boost `L : ℝ × F →L[ℝ] F` and linear isometry `e : F ≃ₗᵢ[ℝ] ℝ^{m+1}`.
  let L : ℝ × F →L[ℝ] F :=
    ContinuousLinearMap.snd ℝ ℝ F -
      ((u₀.1 + 1)⁻¹ • ContinuousLinearMap.fst ℝ ℝ F).smulRight u₀.2
  set m : ℕ := Module.finrank ℝ E
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact m
  let e : F ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    ((stdOrthonormalBasis ℝ F).reindex (finCongr h.hdim)).repr
  let T : ℝ × F →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    e.toLinearIsometry.toContinuousLinearMap.comp L
  have hT_apply (w : ℝ × F) : T w = e (L w) := rfl
  let q : M → EuclideanSpace ℝ (Fin (m + 1)) := fun x ↦ Real.sqrt c₁ • T (ψ x)
  have hq_norm : ∀ x, ‖q x‖ = 1 := by
    intro x
    have hsq : ‖q x‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
        hT_apply, e.inner_map_map,
        inner_lorentzBoostProj_eq hu₀_self hu₀_ge_one (hψ_orth x) (hψ_orth x), hψ_self x]
      have hmul : Real.sqrt c₁ * (Real.sqrt c₁ * c₁⁻¹) = Real.sqrt c₁ ^ 2 * c₁⁻¹ := by ring
      rw [hmul, Real.sq_sqrt hc₁.le, mul_inv_cancel₀ hc₁.ne']
    nlinarith [norm_nonneg (q x)]
  have hq_smooth : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ q :=
    (Real.sqrt c₁ • T).contMDiff.comp hψ_smooth
  let Φ₀ : M → sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
    fun x ↦ ⟨q x, mem_sphere_zero_iff_norm.mpr (hq_norm x)⟩
  have hΦ₀_smooth : ContMDiff I (𝓡 m) ∞ Φ₀ := hq_smooth.codRestrict_sphere _
  set r : ℝ := (Real.sqrt c₁)⁻¹
  have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hc₁)
  let g := TauCeti.sphereRoundMetricOfRadius
    (E := EuclideanSpace ℝ (Fin (m + 1))) (n := m) r hr
  let Φ : M → TauCeti.WithMetric g := TauCeti.WithMetric.toWithMetric g ∘ Φ₀
  have hΦ_smooth : ContMDiff I (𝓡 m) ∞ Φ :=
    TauCeti.WithMetric.contMDiff_toWithMetric.comp hΦ₀_smooth
  -- Step 5: `Φ` is a local Riemannian isometry (`inner (mfderiv Φ v) (mfderiv Φ w) = inner v w`).
  have hΦ_inner : ∀ x (v w : TangentSpace I x),
      inner ℝ (mfderiv I (𝓡 m) Φ x v) (mfderiv I (𝓡 m) Φ x w) = inner ℝ v w := by
    intro x v w
    have hΦ₀d : MDifferentiableAt I (𝓡 m) Φ₀ x := (hΦ₀_smooth x).mdifferentiableAt (by simp)
    have hΦd : MDifferentiableAt I (𝓡 m) Φ x := (hΦ_smooth x).mdifferentiableAt (by simp)
    have hof_Φ (u : TangentSpace I x) :
        mfderiv (𝓡 m) (𝓡 m) TauCeti.WithMetric.ofWithMetric (Φ x)
          (mfderiv I (𝓡 m) Φ x u) = mfderiv I (𝓡 m) Φ₀ x u := by
      have h1 : mfderiv I (𝓡 m) (TauCeti.WithMetric.ofWithMetric ∘ Φ) x =
          (mfderiv (𝓡 m) (𝓡 m) TauCeti.WithMetric.ofWithMetric (Φ x)).comp
            (mfderiv I (𝓡 m) Φ x) :=
        mfderiv_comp x (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric (Φ x)).mdifferentiableAt hΦd
      exact (ContinuousLinearMap.ext_iff.mp h1 u).symm
    have hsmul_d (u : TangentSpace I x) :
        mvfderiv (𝓡 m)
            (fun p : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
              r • (p : EuclideanSpace ℝ (Fin (m + 1))))
            (Φ₀ x) (mfderiv I (𝓡 m) Φ₀ x u) = T (mvfderiv I φ x u) := by
      have hsc_md : MDifferentiableAt (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))
          (fun p : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
            r • (p : EuclideanSpace ℝ (Fin (m + 1)))) (Φ₀ x) :=
        (((r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 1)))).contMDiff.comp
          (contMDiff_coe_sphere (m := 1))) (Φ₀ x)).mdifferentiableAt one_ne_zero
      have hcomp_eq :
          (fun p : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
            r • (p : EuclideanSpace ℝ (Fin (m + 1)))) ∘ Φ₀ = T ∘ ψ := by
        funext y
        simp only [Function.comp_apply, Φ₀, q, r, smul_smul,
          inv_mul_cancel₀ (Real.sqrt_pos.mpr hc₁).ne', one_smul]
      have hchain : mvfderiv I (T ∘ ψ) x u =
          mvfderiv (𝓡 m)
            (fun p : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
              r • (p : EuclideanSpace ℝ (Fin (m + 1))))
            (Φ₀ x) (mfderiv I (𝓡 m) Φ₀ x u) := by
        rw [← hcomp_eq, mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply,
          mfderiv_comp x hsc_md hΦ₀d, ContinuousLinearMap.comp_apply]
      rw [← hchain, TauCeti.mvfderiv_comp_apply_of_differentiableAt T.differentiableAt
        ((hψ_smooth x).mdifferentiableAt (by simp)), ContinuousLinearMap.fderiv, hmv_ψ x u]
    rw [TauCeti.WithMetric.inner_def, hof_Φ v, hof_Φ w,
      TauCeti.sphereRoundMetricOfRadius_inner_eq_inner_mvfderiv_smul]
    simp only [Φ, Function.comp_apply]
    rw [hsmul_d v, hsmul_d w, hT_apply, hT_apply, e.inner_map_map,
      inner_lorentzBoostProj_eq hu₀_self hu₀_ge_one (hu₀_dφ x v) (hu₀_dφ x w),
      h.lorentzForm_mvfderiv x v w]
  -- Step 6: Local diffeomorphism → covering map → bijective → `RiemannianIsometry`.
  have hΦ_locDiff : IsLocalDiffeomorph I (𝓡 m) ∞ Φ := by
    rw [isLocalDiffeomorph_iff]
    intro x
    have hinj : Function.Injective (mfderiv I (𝓡 m) Φ x) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have h0 : inner ℝ v v = 0 := by
        rw [← hΦ_inner x v v, hv, inner_zero_left]
      exact inner_self_eq_zero.mp h0
    have hdim_eq : Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) :=
      finrank_euclideanSpace_fin.symm
    exact TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hΦ_smooth.contMDiffOn isOpen_univ
      (Set.mem_univ x) BoundarylessManifold.isInteriorPoint (by simp) hinj hdim_eq
  have hΦ₀_locHomeo : IsLocalHomeomorph Φ₀ := by
    have hcomp : Φ₀ = TauCeti.WithMetric.homeomorph g ∘ Φ := by
      funext x
      simp only [Function.comp_apply, Φ, TauCeti.WithMetric.coe_homeomorph,
        TauCeti.WithMetric.ofWithMetric_toWithMetric]
    rw [hcomp]
    exact (TauCeti.WithMetric.homeomorph g).isLocalHomeomorph.comp hΦ_locDiff.isLocalHomeomorph
  have hΦ₀_cov : IsCoveringMap Φ₀ := isLocalHomeomorph_iff_isCoveringMap.mp hΦ₀_locHomeo
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace hm
  have : PathConnectedSpace M := ModelWithCorners.pathConnectedSpace I M
  have hΦ₀_bij : Function.Bijective Φ₀ := bijective_of_isCoveringMap_simplyConnected hΦ₀_cov
  have hΦ_bij : Function.Bijective Φ := by
    simpa only [TauCeti.WithMetric.coe_homeomorph_symm] using
      (TauCeti.WithMetric.homeomorph g).symm.bijective.comp hΦ₀_bij
  rw [isIsometricToRoundSphere_iff]
  refine ⟨hc₁, ⟨{
    toDiffeomorph := hΦ_locDiff.diffeomorphOfBijective hΦ_bij
    inner_mfderiv' := fun x v w ↦ by
      rw [IsLocalDiffeomorph.coe_diffeomorphOfBijective]
      exact hΦ_inner x v w
  }⟩⟩

/-- **Sphere-isometry corollary for parallel shape operator**: a compact connected boundaryless
spacelike hypersurface of dimension `m ≥ 2` in `deSitterSpaceWith F c` with parallel shape
operator (`∇A = 0`) is globally isometric to a round `m`-sphere of curvature `c₁ ∈ (0, c]`, with
`c₁ < c` whenever the hypersurface is not minimal. -/
theorem exists_isIsometricToRoundSphere_of_endoCovDeriv_eq_zero [I.Boundaryless] [T2Space M]
    [CompactSpace M] [ConnectedSpace M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hm : 2 ≤ Module.finrank ℝ E)
    (h : IsSpacelikeDeSitterHypersurface I c φ η)
    (hpar : ∀ x, Riemannian.endoCovDeriv I (shapeOp I φ η) x = 0) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ c ∧ IsIsometricToRoundSphere I M c₁ ∧
      ((∃ x, meanCurv I φ η x ≠ 0) → c₁ < c) := by
  obtain ⟨humb, f₀, hf, hf_lt⟩ :=
    isTotallyUmbilical_of_endoCovDeriv_eq_zero (by omega) h hpar
  obtain ⟨hc₁, hiso⟩ := isIsometricToRoundSphere_of_isTotallyUmbilical hm h humb hf
  refine ⟨c - f₀ ^ 2, hc₁, by nlinarith [sq_nonneg f₀], hiso, ?_⟩
  rintro ⟨x, hx⟩
  rw [hf x] at hx
  have hpos : 0 < f₀ ^ 2 := sq_pos_of_ne_zero hx
  linarith

end TotallyUmbilicalRigidity

/-! ### 5. Compact CMC surface rigidity in 3-dimensional de Sitter space (Akutagawa) -/

section SurfaceRigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {c : ℝ} {φ η : M → ℝ × F}

omit [IsManifold I ∞ M] in
/-- Helper: on a 2-dimensional Riemannian manifold, a symmetric endomorphism admits an orthonormal
eigenbasis indexed by `Fin 2`, with trace `λ₀ + λ₁` and squared Hilbert–Schmidt norm `λ₀² + λ₁²`.
-/
private lemma exists_fin2_eigenbasis
    {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hm : Module.finrank ℝ E = 2) (hS : Riemannian.IsSymmetricEndo S) (x : M) :
    ∃ (b : OrthonormalBasis (Fin 2) ℝ (TangentSpace I x)) (lam : Fin 2 → ℝ),
      (∀ i, S x (b i) = lam i • b i) ∧
      lam 0 + lam 1 = Riemannian.endoTrace I S x ∧
      lam 0 ^ 2 + lam 1 ^ 2 = Riemannian.hilbertSchmidtNormSq I S x := by
  obtain ⟨b₀, μ₀, heig₀⟩ := Riemannian.exists_eigenbasis_of_isSymmetricEndo hS x
  have hfin2 : Module.finrank ℝ (TangentSpace I x) = 2 := by
    rw [TauCeti.finrank_tangentSpace x, hm]
  let e2 : Fin (Module.finrank ℝ (TangentSpace I x)) ≃ Fin 2 := finCongr hfin2
  let b : OrthonormalBasis (Fin 2) ℝ (TangentSpace I x) := b₀.reindex e2
  let lam : Fin 2 → ℝ := fun i ↦ μ₀ (e2.symm i)
  have heig : ∀ i : Fin 2, S x (b i) = lam i • b i := fun i ↦ by
    simpa [b, lam] using heig₀ (e2.symm i)
  refine ⟨b, lam, heig, ?_, ?_⟩
  · rw [Riemannian.endoTrace_eq_sum S x b, Fin.sum_univ_two]
    have h0 : inner ℝ (S x (b 0)) (b 0) = lam 0 := by
      rw [heig 0, real_inner_smul_left, b.inner_eq_one 0, mul_one]
    have h1 : inner ℝ (S x (b 1)) (b 1) = lam 1 := by
      rw [heig 1, real_inner_smul_left, b.inner_eq_one 1, mul_one]
    linarith
  · rw [Riemannian.hilbertSchmidtNormSq_eq_sum S x b, Fin.sum_univ_two]
    have h0 : ‖S x (b 0)‖ ^ 2 = lam 0 ^ 2 := by
      rw [heig 0, norm_smul, Real.norm_eq_abs, b.norm_eq_one 0, mul_one, sq_abs]
    have h1 : ‖S x (b 1)‖ ^ 2 = lam 1 ^ 2 := by
      rw [heig 1, norm_smul, Real.norm_eq_abs, b.norm_eq_one 1, mul_one, sq_abs]
    linarith

/-- **Akutagawa's theorem for compact CMC surfaces in 3-dimensional de Sitter space**: every
compact connected boundaryless smooth spacelike surface (`dim M = 2`) of constant mean curvature
in `deSitterSpaceWith F c` is totally umbilical. -/
theorem isTotallyUmbilical_of_const_meanCurv_surface [I.Boundaryless] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hm : Module.finrank ℝ E = 2)
    (h : IsSpacelikeDeSitterHypersurface I c φ η) {f₀ : ℝ}
    (hf : ∀ x, meanCurv I φ η x = f₀) :
    IsTotallyUmbilical I φ η := by
  have hm_pos : 0 < Module.finrank ℝ E := by omega
  have hf₀_lt : f₀ ^ 2 < c := sq_meanCurv_lt_of_const_meanCurv hm_pos h hf
  let A := shapeOp I φ η
  have hA_smooth : Riemannian.IsSmoothEndo I A :=
    (Riemannian.isSmoothEndo_def I A).mpr h.contMDiff_shapeOp
  have hA_symm : Riemannian.IsSymmetricEndo A :=
    (Riemannian.isSymmetricEndo_iff A).mpr h.inner_shapeOp_symm
  have hA_cod : Riemannian.IsCodazziEndo I A :=
    (Riemannian.isCodazziEndo_iff I A).mpr fun x u v ↦ by
      rw [Riemannian.endoCovDeriv_def]
      exact h.codazzi x u v
  have htr_const : Riemannian.endoTrace I A = fun _ ↦ -2 * f₀ := by
    funext x
    rw [Riemannian.endoTrace_def, trace_shapeOp_eq I φ η hm_pos x, hf x, hm]
    norm_num
  -- Smooth nonnegative integrand `g x = 2 (c - f₀²) (|A|²(x) - 2 f₀²)`.
  let g : M → ℝ := fun x ↦
    2 * (c - f₀ ^ 2) * (Riemannian.hilbertSchmidtNormSq I A x - 2 * f₀ ^ 2)
  have hHS_smooth : ContMDiff I 𝓘(ℝ) ∞ (Riemannian.hilbertSchmidtNormSq I A) :=
    Riemannian.contMDiff_hilbertSchmidtNormSq hA_smooth
  have hg_cont : Continuous g :=
    continuous_const.mul (hHS_smooth.continuous.sub continuous_const)
  -- Pointwise spectral analysis in dimension 2: `0 ≤ g x ≤ (1 / 2) * Δ(|A|²)(x)`.
  have hpt : ∀ x, 0 ≤ g x ∧
      g x ≤ (1 / 2 : ℝ) *
        TauCeti.Manifold.laplaceBeltrami I (Riemannian.hilbertSchmidtNormSq I A) x := by
    intro x
    obtain ⟨b, lam, heig, hsum_lam, hsq_lam⟩ := exists_fin2_eigenbasis hm hA_symm x
    rw [congrFun htr_const x] at hsum_lam
    have hdiff_sq : (lam 0 - lam 1) ^ 2 =
        2 * (Riemannian.hilbertSchmidtNormSq I A x - 2 * f₀ ^ 2) := by
      calc (lam 0 - lam 1) ^ 2
          = 2 * (lam 0 ^ 2 + lam 1 ^ 2) - (lam 0 + lam 1) ^ 2 := by ring
        _ = 2 * (Riemannian.hilbertSchmidtNormSq I A x - 2 * f₀ ^ 2) := by
          rw [hsq_lam, hsum_lam]; ring
    have hg_eq : g x = (c - f₀ ^ 2) * (lam 0 - lam 1) ^ 2 := by
      dsimp only [g]
      rw [hdiff_sq]
      ring
    have hg_nonneg : 0 ≤ g x := by
      rw [hg_eq]
      exact mul_nonneg (sub_pos.mpr hf₀_lt).le (sq_nonneg _)
    have hprod_le : lam 0 * lam 1 ≤ f₀ ^ 2 := by
      have h4 : 4 * lam 0 * lam 1 = (lam 0 + lam 1) ^ 2 - (lam 0 - lam 1) ^ 2 := by ring
      rw [hsum_lam] at h4
      nlinarith [sq_nonneg (lam 0 - lam 1)]
    have hboch := Riemannian.chengYau_bochner_identity hA_smooth hA_symm hA_cod x b lam heig
    have hcy0 : Riemannian.chengYauOp I A (Riemannian.endoTrace I A) x = 0 := by
      rw [Riemannian.chengYauOp_def, htr_const]
      simp [TauCeti.Manifold.hessian_const]
    have hcurv_eq :
        (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2,
          inner ℝ ((CovariantDerivative.leviCivitaConnection I M).curvatureTensor x
            (b i) (b j) (b j)) (b i) * (lam i - lam j) ^ 2 =
        (c - lam 0 * lam 1) * (lam 0 - lam 1) ^ 2 := by
      simp only [Fin.sum_univ_two, sub_self, sq, mul_zero, add_zero, zero_add]
      have h01 : inner ℝ ((CovariantDerivative.leviCivitaConnection I M).curvatureTensor x
          (b 0) (b 1) (b 1)) (b 0) = c - lam 0 * lam 1 :=
        inner_curvatureTensor_eigenbasis_eq h b lam heig (by decide)
      have h10 : inner ℝ ((CovariantDerivative.leviCivitaConnection I M).curvatureTensor x
          (b 1) (b 0) (b 0)) (b 1) = c - lam 1 * lam 0 :=
        inner_curvatureTensor_eigenbasis_eq h b lam heig (by decide)
      rw [h01, h10]
      ring
    have hcov_nonneg : 0 ≤ Riemannian.covDerivNormSq I A x := Riemannian.covDerivNormSq_nonneg A x
    refine ⟨hg_nonneg, ?_⟩
    rw [hboch, hcy0, add_zero, hcurv_eq, hg_eq]
    nlinarith [sq_nonneg (lam 0 - lam 1)]
  -- Integrate `0 ≤ g ≤ (1 / 2) * Δ(|A|²)` against Riemannian volume.
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hHS2 : ContMDiff I 𝓘(ℝ) 2 (Riemannian.hilbertSchmidtNormSq I A) := hHS_smooth.of_le (by simp)
  have hlap_cont : Continuous
      (fun x ↦ (1 / 2 : ℝ) *
        TauCeti.Manifold.laplaceBeltrami I (Riemannian.hilbertSchmidtNormSq I A) x) :=
    continuous_const.mul (TauCeti.Manifold.continuous_laplaceBeltrami hHS2)
  have hg_int : Integrable g (TauCeti.riemannianVolume I M) :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have hlap_int : Integrable
      (fun x ↦ (1 / 2 : ℝ) *
        TauCeti.Manifold.laplaceBeltrami I (Riemannian.hilbertSchmidtNormSq I A) x)
      (TauCeti.riemannianVolume I M) :=
    hlap_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_le : ∫ x, g x ∂TauCeti.riemannianVolume I M ≤ 0 := by
    calc ∫ x, g x ∂TauCeti.riemannianVolume I M
        ≤ ∫ x, (1 / 2 : ℝ) *
            TauCeti.Manifold.laplaceBeltrami I (Riemannian.hilbertSchmidtNormSq I A) x
            ∂TauCeti.riemannianVolume I M :=
          integral_mono hg_int hlap_int (fun x ↦ (hpt x).2)
      _ = (1 / 2 : ℝ) *
            ∫ x, TauCeti.Manifold.laplaceBeltrami I (Riemannian.hilbertSchmidtNormSq I A) x
              ∂TauCeti.riemannianVolume I M :=
          integral_const_mul _ _
      _ = 0 := by
          rw [TauCeti.Manifold.integral_laplaceBeltrami_eq_zero hHS2
            (HasCompactSupport.of_compactSpace _), mul_zero]
  have hint_nonneg : 0 ≤ ∫ x, g x ∂TauCeti.riemannianVolume I M :=
    integral_nonneg fun x ↦ (hpt x).1
  have hint_zero : ∫ x, g x ∂TauCeti.riemannianVolume I M = 0 := le_antisymm hint_le hint_nonneg
  have hae : g =ᵐ[TauCeti.riemannianVolume I M] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ (hpt x).1) hg_int).mp hint_zero
  have hg_zero : ∀ x, g x = 0 := fun x ↦
    congrFun ((hg_cont.ae_eq_iff_eq _ continuous_zero).mp hae) x
  -- Conclude `A_x = (-f₀) • id` at every `x : M`.
  rw [isTotallyUmbilical_iff]
  intro x
  have hHS_eq : Riemannian.hilbertSchmidtNormSq I A x = 2 * f₀ ^ 2 := by
    have hx := hg_zero x
    have hpos : 2 * (c - f₀ ^ 2) ≠ 0 := by linarith
    have hsub : Riemannian.hilbertSchmidtNormSq I A x - 2 * f₀ ^ 2 = 0 :=
      (mul_eq_zero.mp hx).resolve_left hpos
    linarith
  obtain ⟨b, lam, heig, hsum_lam, hsq_lam⟩ := exists_fin2_eigenbasis hm hA_symm x
  rw [congrFun htr_const x] at hsum_lam
  rw [hHS_eq] at hsq_lam
  have hlam_eq : ∀ i : Fin 2, lam i = -f₀ := by
    have h0 : (lam 0 + f₀) ^ 2 + (lam 1 + f₀) ^ 2 = 0 := by
      calc (lam 0 + f₀) ^ 2 + (lam 1 + f₀) ^ 2
          = (lam 0 ^ 2 + lam 1 ^ 2) + 2 * f₀ * (lam 0 + lam 1) + 2 * f₀ ^ 2 := by ring
        _ = 0 := by rw [hsq_lam, hsum_lam]; ring
    have hl0 : lam 0 = -f₀ := by nlinarith [sq_nonneg (lam 1 + f₀)]
    have hl1 : lam 1 = -f₀ := by linarith
    intro i
    fin_cases i
    · exact hl0
    · exact hl1
  ext v
  rw [hf x, ← b.sum_repr' v, map_sum, smul_apply, ContinuousLinearMap.id_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, heig i, hlam_eq i, smul_comm]

/-- **Akutagawa sphere-isometry corollary**: every compact connected boundaryless smooth spacelike
surface (`dim M = 2`) of constant mean curvature `f₀` in `deSitterSpaceWith F c` satisfies
`0 < c - f₀²` and is globally isometric to the round 2-sphere of curvature `c - f₀²`. -/
theorem isIsometricToRoundSphere_of_const_meanCurv_surface [I.Boundaryless] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hm : Module.finrank ℝ E = 2)
    (h : IsSpacelikeDeSitterHypersurface I c φ η) {f₀ : ℝ}
    (hf : ∀ x, meanCurv I φ η x = f₀) :
    0 < c - f₀ ^ 2 ∧ IsIsometricToRoundSphere I M (c - f₀ ^ 2) :=
  isIsometricToRoundSphere_of_isTotallyUmbilical (by omega) h
    (isTotallyUmbilical_of_const_meanCurv_surface hm h hf) hf

/-- Concrete non-vacuity witness: applying the CMC surface rigidity and round-sphere isometry
theorems to the non-minimal spherical slice at `t = 1` in 3-dimensional de Sitter space
`deSitterSpaceWith (EuclideanSpace ℝ (Fin 3)) c` (`0 < c`). -/
theorem witness_sphericalSlice_rigidity {c : ℝ} (hc : 0 < c) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      TauCeti.finrank_euclideanSpace_fin_succ_fact 2
    let r : ℝ := Real.cosh 1 / Real.sqrt c
    let hr : 0 < r := div_pos (Real.cosh_pos 1) (Real.sqrt_pos.mpr hc)
    let g := TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 3)) (n := 2) r hr
    let f₀ : ℝ := Real.sqrt c * Real.tanh 1
    0 < c - f₀ ^ 2 ∧
      IsTotallyUmbilical (𝓡 2)
        (fun q : TauCeti.WithMetric g ↦ sphericalSliceImmersion c 1 q.ofWithMetric)
        (fun q : TauCeti.WithMetric g ↦ sphericalSliceNormal 1 q.ofWithMetric) ∧
      IsIsometricToRoundSphere (𝓡 2) (TauCeti.WithMetric g) (c - f₀ ^ 2) := by
  intro _ r hr g f₀
  have hhs := isSpacelikeDeSitterHypersurface_sphericalSlice (E := EuclideanSpace ℝ (Fin 3))
    (m := 2) hc 1
  have hmc := meanCurv_sphericalSlice (E := EuclideanSpace ℝ (Fin 3)) (m := 2) hc (by norm_num) 1
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (by norm_num)
  have : ConnectedSpace (TauCeti.WithMetric g) :=
    (TauCeti.WithMetric.homeomorph g).symm.surjective.connectedSpace
      (TauCeti.WithMetric.homeomorph g).symm.continuous
  have : T2Space (TauCeti.WithMetric g) :=
    (TauCeti.WithMetric.homeomorph g).isEmbedding.t2Space
  have humb := isTotallyUmbilical_of_const_meanCurv_surface
    (I := 𝓡 2) finrank_euclideanSpace_fin hhs hmc
  have ⟨hc₁, hiso⟩ := isIsometricToRoundSphere_of_const_meanCurv_surface
    (I := 𝓡 2) finrank_euclideanSpace_fin hhs hmc
  exact ⟨hc₁, humb, hiso⟩

end SurfaceRigidity

end Lorentzian
