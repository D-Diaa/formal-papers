module

public import PaperLib.Geometry.Contact.LegendrianSphere
public import PaperLib.Geometry.MinimalSurface.SubmanifoldMeanCurvature
public import PaperLib.Geometry.Riemannian.PolarAction
public import PaperLib.Geometry.Riemannian.BiharmonicMap
public import PaperLib.Geometry.Riemannian.BoundaryCodimOne

import PaperLib.Geometry.Riemannian.SecondFundamentalForm
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Geometry.Manifold.Boundary.Derivative
import TauCeti.Geometry.Manifold.Boundary.Orientation
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Riemannian.Induced
import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

/-!
# Minimal, Constant Mean Curvature, and Free-Boundary Submanifolds

Theory under standard Lean axioms of minimal, totally geodesic, constant mean curvature (CMC),
parallel mean curvature, free-boundary, and capillary isometric immersions between smooth
finite-dimensional Riemannian manifolds.

## Main declarations

* `CurvatureFlows.meanCurvatureNormSq`, `CurvatureFlows.secondFundamentalFormNormSq_nonneg`,
  `CurvatureFlows.secondFundamentalFormNormSq_eq_zero_iff`,
  `CurvatureFlows.meanCurvatureNormSq_le_finrank_mul_secondFundamentalFormNormSq`: squared norm of
  the ambient mean curvature vector and properties (nonnegativity, vanishing characterization,
  Cauchy–Schwarz bound, and local isometry invariance) paired with the canonical
  `TauCeti.Manifold.secondFundamentalFormNormSq`.
* `CurvatureFlows.IsMinimalImmersion`,
  `CurvatureFlows.isMinimalImmersion_of_isTotallyGeodesicImmersion`: $C^2$ minimal isometric
  immersions, bridges to `TauCeti.Manifold.tensionField`,
  `TauCeti.Manifold.meanCurvatureVector`, `TauCeti.Manifold.immersionShapeOperator`, and
  `PaperLib.Geometry.Riemannian.IsTotallyGeodesicImmersion`.
* `CurvatureFlows.IsConstantMeanCurvatureImmersion`,
  `CurvatureFlows.IsParallelMeanCurvatureImmersion`: constant and parallel mean curvature
  immersions, with constancy of `‖H‖` under normal parallelism on connected manifolds and positive
  witnesses from minimal and totally geodesic immersions.
* `CurvatureFlows.scalarCurvature_sub_traced_ambient_eq_meanCurvature_sub_secondFundamentalForm`,
  `CurvatureFlows.scalarCurvature_le_traced_ambient_of_isMinimalImmersion`: traced Gauss scalar
  curvature identity $R_N - \sum_{i \neq j} K_M(df(e_i), df(e_j)) = |H|^2 - |A|^2$ and minimal
  scalar curvature upper bound.
* `CurvatureFlows.IsFreeBoundaryImmersion`, `CurvatureFlows.IsFreeBoundaryMinimalHypersurface`,
  `CurvatureFlows.IsCapillaryImmersion`: free-boundary and capillary immersions between
  `𝓡∂`-manifolds with boundary, equivalence at contact angle $\pi / 2$ in codimension one, and
  concrete half-space witnesses (`halfSpaceInclusion`, `halfSpaceNormal`,
  `halfSpaceInclusion_isFreeBoundary_and_minimal`,
  `exists_freeBoundaryMinimalHypersurface_halfSpace`).
-/

public section

open Bundle CovariantDerivative FiberBundle Function Manifold Module Set TauCeti
open PaperLib.Geometry.MinimalSurface
  TauCeti.Manifold
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace PaperLib.CurvatureFlows

/-! ### 1. Minimal, Totally Geodesic, and Constant Mean Curvature Immersions -/

section MinimalAndCMC

variable {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] (I_N : ModelWithCorners ℝ E_N H_N)
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  [RiemannianBundle (fun x : N ↦ TangentSpace I_N x)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun x : N ↦ TangentSpace I_N x)]
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M 2 M]
  [RiemannianBundle (fun y : M ↦ TangentSpace I_M y)]
  [IsContMDiffRiemannianBundle I_M 1 E_M (fun y : M ↦ TangentSpace I_M y)]

/-- Squared Riemannian norm $|H_f(x)|^2$ of the ambient mean curvature vector at `x : N`. -/
def meanCurvatureNormSq (f : N → M) (x : N) : ℝ :=
  ‖immersionMeanCurvature I_N I_M f x‖ ^ 2

theorem meanCurvatureNormSq_def (f : N → M) (x : N) :
    meanCurvatureNormSq I_N I_M f x = ‖immersionMeanCurvature I_N I_M f x‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem meanCurvatureNormSq_apply (f : N → M) (x : N) :
    meanCurvatureNormSq I_N I_M f x = ‖immersionMeanCurvature I_N I_M f x‖ ^ 2 := by
  rfl

/-- Nonnegativity of `meanCurvatureNormSq`. -/
theorem meanCurvatureNormSq_nonneg (f : N → M) (x : N) :
    0 ≤ meanCurvatureNormSq I_N I_M f x := by
  rw [meanCurvatureNormSq_apply]; positivity

/-- `meanCurvatureNormSq` vanishes at `x` if and only if `immersionMeanCurvature` vanishes. -/
theorem meanCurvatureNormSq_eq_zero_iff (f : N → M) (x : N) :
    meanCurvatureNormSq I_N I_M f x = 0 ↔ immersionMeanCurvature I_N I_M f x = 0 := by
  rw [meanCurvatureNormSq_apply, sq_eq_zero_iff, norm_eq_zero]

/-- Nonnegativity of `TauCeti.Manifold.secondFundamentalFormNormSq`. -/
theorem secondFundamentalFormNormSq_nonneg (f : N → M) (x : N) :
    0 ≤ TauCeti.Manifold.secondFundamentalFormNormSq I_N I_M f x := by
  rw [TauCeti.Manifold.secondFundamentalFormNormSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Local Riemannian isometry invariance of `meanCurvatureNormSq`. -/
theorem meanCurvatureNormSq_comp_isometry [I_N.Boundaryless] [T2Space N]
    {E_M' : Type*} [NormedAddCommGroup E_M'] [NormedSpace ℝ E_M'] [FiniteDimensional ℝ E_M']
    {H_M' : Type*} [TopologicalSpace H_M'] (I_M' : ModelWithCorners ℝ E_M' H_M')
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H_M' M'] [IsManifold I_M' 2 M']
    [RiemannianBundle (fun z : M' ↦ TangentSpace I_M' z)]
    [IsContMDiffRiemannianBundle I_M' 1 E_M' (fun z : M' ↦ TangentSpace I_M' z)]
    {Φ : M → M'} (hΦ : IsLocalRiemannianIsometry I_M I_M' Φ) {f : N → M}
    (hf : ContMDiff I_N I_M 2 f) (x : N) :
    meanCurvatureNormSq I_N I_M' (Φ ∘ f) x = meanCurvatureNormSq I_N I_M f x := by
  rw [meanCurvatureNormSq_apply, meanCurvatureNormSq_apply,
    immersionMeanCurvature_comp_isometry I_N I_M I_M' hΦ hf x,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hΦ.inner_mfderiv]

/-- Vanishing of `TauCeti.Manifold.secondFundamentalFormNormSq` at `x` is equivalent to vanishing
of the bilinear second fundamental form on all tangent pairs at `x`. -/
theorem secondFundamentalFormNormSq_eq_zero_iff [I_N.Boundaryless] [T2Space N]
    {f : N → M} {x : N} (hf : ContMDiffAt I_N I_M 2 f x) :
    TauCeti.Manifold.secondFundamentalFormNormSq I_N I_M f x = 0 ↔
      ∀ u v : TangentSpace I_N x, manifoldSecondFundamentalForm I_N I_M f x u v = 0 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I_N x)
  constructor
  · intro h0 u v
    rw [TauCeti.Manifold.secondFundamentalFormNormSq_def] at h0
    have hsum1 : ∀ i, ∑ j, ‖manifoldSecondFundamentalForm I_N I_M f x (b i) (b j)‖ ^ 2 = 0 :=
      fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        sq_nonneg _)).mp h0 i (Finset.mem_univ i)
    have hbasis : ∀ i j, manifoldSecondFundamentalForm I_N I_M f x (b i) (b j) = 0 := fun i j ↦ by
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
        (hsum1 i) j (Finset.mem_univ j)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    let B := manifoldSecondFundamentalFormBilin I_N I_M hf
    rw [← b.sum_repr' u, ← b.sum_repr' v, ← manifoldSecondFundamentalFormBilin_apply hf]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_eq_zero fun i _ ↦ smul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun j _ ↦ ?_))
    rw [manifoldSecondFundamentalFormBilin_apply]
    exact smul_eq_zero.mpr (Or.inr (hbasis j i))
  · intro h0
    rw [TauCeti.Manifold.secondFundamentalFormNormSq_def]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [h0, norm_zero, zero_pow two_ne_zero]

/-- **Cauchy–Schwarz mean curvature bound**:
$|H_f(x)|^2 \le (\dim N)\, |\mathrm{II}_f(x)|^2$. -/
theorem meanCurvatureNormSq_le_finrank_mul_secondFundamentalFormNormSq
    [I_N.Boundaryless] [T2Space N] {f : N → M} {x : N} (hf : ContMDiffAt I_N I_M 2 f x) :
    meanCurvatureNormSq I_N I_M f x ≤
      (Module.finrank ℝ E_N : ℝ) *
        TauCeti.Manifold.secondFundamentalFormNormSq I_N I_M f x := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I_N x)
  have hH : immersionMeanCurvature I_N I_M f x =
      ∑ i, manifoldSecondFundamentalForm I_N I_M f x (b i) (b i) := by
    rw [immersionMeanCurvature_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [immersionSecondFundamentalFormDiag_def]
    exact (manifoldSecondFundamentalForm_self_eq_starProjection_acceleration hf (b i)).symm
  have hnorm_sum : ‖∑ i, manifoldSecondFundamentalForm I_N I_M f x (b i) (b i)‖ ^ 2 ≤
      (Fintype.card (Fin (Module.finrank ℝ (TangentSpace I_N x))) : ℝ) *
        ∑ i, ‖manifoldSecondFundamentalForm I_N I_M f x (b i) (b i)‖ ^ 2 := by
    calc
      ‖∑ i, manifoldSecondFundamentalForm I_N I_M f x (b i) (b i)‖ ^ 2
          ≤ (∑ i, ‖manifoldSecondFundamentalForm I_N I_M f x (b i) (b i)‖) ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg (∑ i, manifoldSecondFundamentalForm I_N I_M f x
              (b i) (b i)), Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) ↦
                norm_nonneg (manifoldSecondFundamentalForm I_N I_M f x (b i) (b i)))])
              (norm_sum_le _ _)
      _ ≤ (Finset.univ : Finset (Fin (Module.finrank ℝ (TangentSpace I_N x)))).card *
            ∑ i, ‖manifoldSecondFundamentalForm I_N I_M f x (b i) (b i)‖ ^ 2 :=
            sq_sum_le_card_mul_sum_sq
      _ = _ := by rw [Finset.card_univ]
  have hdiag : ∑ i, ‖manifoldSecondFundamentalForm I_N I_M f x (b i) (b i)‖ ^ 2 ≤
      TauCeti.Manifold.secondFundamentalFormNormSq I_N I_M f x := by
    rw [TauCeti.Manifold.secondFundamentalFormNormSq_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact Finset.single_le_sum
      (f := fun j ↦ ‖manifoldSecondFundamentalForm I_N I_M f x
        (stdOrthonormalBasis ℝ (TangentSpace I_N x) i)
        (stdOrthonormalBasis ℝ (TangentSpace I_N x) j)‖ ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hdim : (Fintype.card (Fin (Module.finrank ℝ (TangentSpace I_N x))) : ℝ) =
      (Module.finrank ℝ E_N : ℝ) := by
    rw [Fintype.card_fin, TauCeti.finrank_tangentSpace]
  rw [meanCurvatureNormSq_apply, hH, ← hdim]
  exact hnorm_sum.trans (mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg _))

variable {I_N I_M} in
/-- An immersion `f : N → M` is **minimal** if it is a $C^2$ isometric immersion with identically
vanishing ambient mean curvature vector `immersionMeanCurvature I_N I_M f x = 0`. -/
def IsMinimalImmersion (f : N → M) : Prop :=
  IsIsometricImmersion I_N I_M 2 f ∧ ∀ x : N, immersionMeanCurvature I_N I_M f x = 0

@[grind =]
theorem isMinimalImmersion_iff {f : N → M} :
    IsMinimalImmersion (I_N := I_N) (I_M := I_M) f ↔
      IsIsometricImmersion I_N I_M 2 f ∧ ∀ x : N, immersionMeanCurvature I_N I_M f x = 0 :=
  Iff.rfl

/-- Every minimal immersion is a $C^2$ isometric immersion. -/
theorem IsMinimalImmersion.isIsometricImmersion {f : N → M}
    (hf : IsMinimalImmersion (I_N := I_N) (I_M := I_M) f) :
    IsIsometricImmersion I_N I_M 2 f := hf.1

/-- The ambient mean curvature vector of a minimal immersion vanishes at every point. -/
theorem IsMinimalImmersion.immersionMeanCurvature_eq_zero {f : N → M}
    (hf : IsMinimalImmersion (I_N := I_N) (I_M := I_M) f) (x : N) :
    immersionMeanCurvature I_N I_M f x = 0 := hf.2 x

/-- Every totally geodesic immersion is minimal. -/
theorem isMinimalImmersion_of_isTotallyGeodesicImmersion [I_N.Boundaryless] [T2Space N]
    {f : N → M} (hf : PaperLib.Geometry.Riemannian.IsTotallyGeodesicImmersion I_N I_M f) :
    IsMinimalImmersion (I_N := I_N) (I_M := I_M) f := by
  refine ⟨hf.isIsometricImmersion, fun x ↦ ?_⟩
  rw [immersionMeanCurvature_def]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [immersionSecondFundamentalFormDiag_def,
      ← manifoldSecondFundamentalForm_self_eq_starProjection_acceleration
        (hf.isIsometricImmersion.contMDiff.contMDiffAt)
        (stdOrthonormalBasis ℝ (TangentSpace I_N x) i),
      hf.secondFundamentalForm_eq_zero]

/-- Local Riemannian isometry invariance of minimality for immersions. -/
theorem IsMinimalImmersion.comp_isometry [I_N.Boundaryless] [T2Space N]
    {E_M' : Type*} [NormedAddCommGroup E_M'] [NormedSpace ℝ E_M'] [FiniteDimensional ℝ E_M']
    {H_M' : Type*} [TopologicalSpace H_M'] (I_M' : ModelWithCorners ℝ E_M' H_M')
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H_M' M'] [I_M'.Boundaryless]
    [IsManifold I_M' 2 M'] [RiemannianBundle (fun z : M' ↦ TangentSpace I_M' z)]
    [IsContMDiffRiemannianBundle I_M' 1 E_M' (fun z : M' ↦ TangentSpace I_M' z)]
    {Φ : M → M'} (hΦ : IsLocalRiemannianIsometry I_M I_M' Φ) {f : N → M}
    (hf : IsMinimalImmersion (I_N := I_N) (I_M := I_M) f) :
    IsMinimalImmersion (I_N := I_N) (I_M := I_M') (Φ ∘ f) := by
  refine ⟨isIsometricImmersion_iff.mpr ⟨(hΦ.contMDiff.of_le (by simp) |>.comp
    hf.1.contMDiff).isImmersion_of_injective_mfderiv (by norm_num) fun x ↦ ?_, fun x u v ↦ ?_⟩,
    fun x ↦ ?_⟩
  · have hcomp := mfderiv_comp x (hΦ.mdifferentiableAt (f x))
      (hf.1.contMDiff.mdifferentiable (by norm_num) x)
    rw [hcomp]
    exact (hΦ.mfderiv_injective (f x)).comp (hf.1.mfderiv_injective x)
  · rw [mfderiv_comp_apply x (hΦ.mdifferentiableAt (f x)) (hf.1.contMDiff.mdifferentiable
      (by norm_num) x) u, mfderiv_comp_apply x (hΦ.mdifferentiableAt (f x))
      (hf.1.contMDiff.mdifferentiable (by norm_num) x) v, hΦ.inner_mfderiv, hf.1.inner_mfderiv]
  · rw [immersionMeanCurvature_comp_isometry I_N I_M I_M' hΦ hf.1.contMDiff x, hf.2 x, map_zero]

/-- An immersion `f : N → M` has **constant mean curvature** `H₀ ≥ 0` if it is a $C^2$ isometric
immersion with `‖immersionMeanCurvature I_N I_M f x‖ = H₀` for every `x : N`. -/
def IsConstantMeanCurvatureImmersion (f : N → M) (H₀ : ℝ) : Prop :=
  0 ≤ H₀ ∧ IsIsometricImmersion I_N I_M 2 f ∧
    ∀ x : N, ‖immersionMeanCurvature I_N I_M f x‖ = H₀

@[grind =]
theorem isConstantMeanCurvatureImmersion_iff {f : N → M} {H₀ : ℝ} :
    IsConstantMeanCurvatureImmersion I_N I_M f H₀ ↔
      0 ≤ H₀ ∧ IsIsometricImmersion I_N I_M 2 f ∧
        ∀ x : N, ‖immersionMeanCurvature I_N I_M f x‖ = H₀ :=
  Iff.rfl

/-- An immersion `f : N → M` is minimal if and only if it has constant mean curvature `0`. -/
theorem isMinimalImmersion_iff_isConstantMeanCurvatureImmersion_zero {f : N → M} :
    IsMinimalImmersion (I_N := I_N) (I_M := I_M) f ↔
      IsConstantMeanCurvatureImmersion I_N I_M f 0 := by
  simp only [isMinimalImmersion_iff, isConstantMeanCurvatureImmersion_iff, norm_eq_zero,
    le_refl, true_and]

end MinimalAndCMC

section SmoothTargetBridges

variable {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] (I_N : ModelWithCorners ℝ E_N H_N)
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [I_N.Boundaryless] [T2Space N]
  [IsManifold I_N ∞ N]
  [RiemannianBundle (fun x : N ↦ TangentSpace I_N x)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun x : N ↦ TangentSpace I_N x)]
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [I_M.Boundaryless] [IsManifold I_M ∞ M]
  [RiemannianBundle (fun y : M ↦ TangentSpace I_M y)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun y : M ↦ TangentSpace I_M y)]

/-- For a $C^2$ isometric immersion between boundaryless manifolds, `immersionMeanCurvature` equals
`TauCeti.Manifold.tensionField`. -/
theorem immersionMeanCurvature_eq_tensionField {f : N → M}
    (hf : IsIsometricImmersion I_N I_M 2 f) (x : N) :
    immersionMeanCurvature I_N I_M f x = tensionField I_N I_M f x := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I_N x)
  rw [immersionMeanCurvature_def, tensionField_eq_sum_secondFundamentalForm hf x b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [immersionSecondFundamentalFormDiag_def]
  exact (manifoldSecondFundamentalForm_self_eq_starProjection_acceleration
    hf.contMDiff.contMDiffAt _).symm

/-- A $C^2$ isometric immersion is minimal if and only if its tension field vanishes identically. -/
theorem isMinimalImmersion_iff_tensionField_eq_zero {f : N → M} :
    IsMinimalImmersion (I_N := I_N) (I_M := I_M) f ↔
      IsIsometricImmersion I_N I_M 2 f ∧ ∀ x : N, tensionField I_N I_M f x = 0 := by
  refine ⟨fun ⟨hf, hH⟩ ↦ ⟨hf, fun x ↦ ?_⟩, fun ⟨hf, hτ⟩ ↦ ⟨hf, fun x ↦ ?_⟩⟩
  · rw [← immersionMeanCurvature_eq_tensionField I_N I_M hf x]; exact hH x
  · rw [immersionMeanCurvature_eq_tensionField I_N I_M hf x]; exact hτ x

/-- A $C^2$ isometric immersion is minimal if and only if `meanCurvatureVector` vanishes. -/
theorem isMinimalImmersion_iff_meanCurvatureVector_eq_zero {f : N → M} :
    IsMinimalImmersion (I_N := I_N) (I_M := I_M) f ↔
      IsIsometricImmersion I_N I_M 2 f ∧ ∀ x : N, meanCurvatureVector I_N I_M f x = 0 := by
  rw [isMinimalImmersion_iff_tensionField_eq_zero]
  constructor <;> rintro ⟨hf, h⟩ <;> refine ⟨hf, fun x ↦ ?_⟩
  · rw [TauCeti.Manifold.meanCurvatureVector_def, h x, smul_zero]
  · have hmv := h x
    rw [TauCeti.Manifold.meanCurvatureVector_def] at hmv
    rcases smul_eq_zero.mp hmv with hfin | hτ
    · have hdim : Module.finrank ℝ (TangentSpace I_N x) = 0 := by
        rw [TauCeti.finrank_tangentSpace]
        exact Nat.cast_eq_zero.mp (inv_eq_zero.mp hfin)
      have hemp : IsEmpty (Fin (Module.finrank ℝ (TangentSpace I_N x))) := by
        rw [hdim]; exact Fin.isEmpty
      rw [tensionField_eq_sum_secondFundamentalForm hf x
        (stdOrthonormalBasis ℝ (TangentSpace I_N x)),
        @Finset.univ_eq_empty _ _ hemp, Finset.sum_empty]
    · exact hτ

omit [I_M.Boundaryless] in
/-- A totally geodesic immersion is characterized by identical vanishing of the shape operator. -/
theorem isTotallyGeodesicImmersion_iff_immersionShapeOperator_eq_zero {f : N → M} :
    PaperLib.Geometry.Riemannian.IsTotallyGeodesicImmersion I_N I_M f ↔
      IsIsometricImmersion I_N I_M 2 f ∧
        ∀ (x : N) (ν : TangentSpace I_M (f x)), immersionShapeOperator I_N I_M f x ν = 0 := by
  rw [PaperLib.Geometry.Riemannian.isTotallyGeodesicImmersion_iff]
  constructor
  · rintro ⟨hf, hII⟩
    refine ⟨hf, fun x ν ↦ ?_⟩
    refine ((eq_immersionShapeOperator_iff hf.contMDiff.contMDiffAt).2 fun u w ↦ ?_).symm
    rw [LinearMap.zero_apply, inner_zero_left, hII x u w, inner_zero_left]
  · rintro ⟨hf, hA⟩
    refine ⟨hf, fun x u v ↦ ?_⟩
    have hself : inner ℝ (manifoldSecondFundamentalForm I_N I_M f x u v)
        (manifoldSecondFundamentalForm I_N I_M f x u v) = 0 := by
      rw [← inner_immersionShapeOperator_apply hf.contMDiff.contMDiffAt, hA,
        LinearMap.zero_apply, inner_zero_left]
    exact inner_self_eq_zero.mp hself

/-- An immersion `f : N → M` has **parallel mean curvature** if it is a $C^2$ isometric immersion
whose ambient mean curvature vector field is parallel for the normal connection `normalCovDeriv`. -/
def IsParallelMeanCurvatureImmersion (f : N → M) : Prop :=
  IsIsometricImmersion I_N I_M 2 f ∧
    ∀ (hc : Continuous f) (x : N) (u : TangentSpace I_N x),
      normalCovDeriv I_N I_M (ContinuousMap.mk f hc) (immersionMeanCurvature I_N I_M f) x u = 0

omit [I_N.Boundaryless] [T2Space N] [I_M.Boundaryless] in
@[grind =]
theorem isParallelMeanCurvatureImmersion_iff {f : N → M} :
    IsParallelMeanCurvatureImmersion I_N I_M f ↔
      IsIsometricImmersion I_N I_M 2 f ∧
        ∀ (hc : Continuous f) (x : N) (u : TangentSpace I_N x),
          normalCovDeriv I_N I_M (ContinuousMap.mk f hc)
            (immersionMeanCurvature I_N I_M f) x u = 0 :=
  Iff.rfl

omit [I_N.Boundaryless] [T2Space N] [I_M.Boundaryless] in
/-- Every minimal immersion has parallel mean curvature vector. -/
theorem IsMinimalImmersion.isParallelMeanCurvatureImmersion {f : N → M}
    (hf : IsMinimalImmersion (I_N := I_N) (I_M := I_M) f) :
    IsParallelMeanCurvatureImmersion I_N I_M f := by
  refine ⟨hf.1, fun hc x u ↦ ?_⟩
  let fc : C(N, M) := ⟨f, hc⟩
  have hpb : ((leviCivitaConnection I_M M).pullback I_N fc)
      (immersionMeanCurvature I_N I_M f) x u = 0 := by
    have h0 : ((leviCivitaConnection I_M M).pullback I_N fc)
        (0 : ∀ y : N, ((fc : N → M) *ᵖ (TangentSpace I_M : M → Type _)) y) = 0 :=
      CovariantDerivative.zero _
    have hfun : ((leviCivitaConnection I_M M).pullback I_N fc)
        (immersionMeanCurvature I_N I_M f) = 0 :=
      (congrArg ((leviCivitaConnection I_M M).pullback I_N fc) (funext hf.2)).trans h0
    rw [hfun, Pi.zero_apply, zero_apply]
  rw [normalCovDeriv_def, pullbackCovDeriv_def, hpb]
  exact map_zero _

omit [I_M.Boundaryless] in
/-- Every totally geodesic immersion has parallel mean curvature vector. -/
theorem isParallelMeanCurvatureImmersion_of_isTotallyGeodesicImmersion {f : N → M}
    (hf : PaperLib.Geometry.Riemannian.IsTotallyGeodesicImmersion I_N I_M f) :
    IsParallelMeanCurvatureImmersion I_N I_M f :=
  (isMinimalImmersion_of_isTotallyGeodesicImmersion I_N I_M hf).isParallelMeanCurvatureImmersion

/-- Positive witness: every linear isometry between finite-dimensional Euclidean spaces has
parallel mean curvature. -/
theorem isParallelMeanCurvatureImmersion_linearIsometry
    {E₁ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (L : E₁ →ₗᵢ[ℝ] E₂) :
    IsParallelMeanCurvatureImmersion 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) L :=
  isParallelMeanCurvatureImmersion_of_isTotallyGeodesicImmersion 𝓘(ℝ, E₁) 𝓘(ℝ, E₂)
    (PaperLib.Geometry.Riemannian.isTotallyGeodesicImmersion_linearIsometry L)

/-- Any $C^\infty$ isometric immersion on a connected manifold with parallel mean curvature vector
has constant mean curvature norm `‖H_f‖ = H₀`. -/
theorem IsParallelMeanCurvatureImmersion.isConstantMeanCurvatureImmersion [ConnectedSpace N]
    {f : N → M} (hf_par : IsParallelMeanCurvatureImmersion I_N I_M f)
    (hf_inf : ContMDiff I_N I_M ∞ f) :
    ∃ H₀ : ℝ, IsConstantMeanCurvatureImmersion I_N I_M f H₀ := by
  let fc : C(N, M) := ⟨f, hf_inf.continuous⟩
  let fs : C^∞⟮I_N, N; I_M, M⟯ := ⟨f, hf_inf⟩
  have hmc_eq : immersionMeanCurvature I_N I_M f = tensionField I_N I_M fc :=
    funext fun x ↦ immersionMeanCurvature_eq_tensionField I_N I_M hf_par.1 x
  have : IsManifold I_M ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle (∞ : ℕ∞ω) E_M (TangentSpace I_M : M → Type _) I_M :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle ∞ E_M ((fc : N → M) *ᵖ (TangentSpace I_M : M → Type _)) I_N :=
    ContMDiffVectorBundle.pullback E_M (TangentSpace I_M : M → Type _) I_N fs
  have : ContMDiffVectorBundle 1 E_M ((fc : N → M) *ᵖ (TangentSpace I_M : M → Type _)) I_N :=
    ContMDiffVectorBundle.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I_N ∞ E_M
      ((fc : N → M) *ᵖ (TangentSpace I_M : M → Type _)) :=
    Bundle.Pullback.isContMDiffRiemannianBundle fc hf_inf
  have : IsContMDiffRiemannianBundle I_N 1 E_M
      ((fc : N → M) *ᵖ (TangentSpace I_M : M → Type _)) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hH_smooth : ContMDiff I_N (I_N.prod 𝓘(ℝ, E_M)) ∞
      (fun x : N ↦ TotalSpace.mk' E_M (E := (fc : N → M) *ᵖ (TangentSpace I_M : M → Type _)) x
        (immersionMeanCurvature I_N I_M f x)) := by
    simpa only [hmc_eq] using contMDiff_tensionField fc hf_inf
  have hH_diff (x : N) : MDifferentiableAt I_N (I_N.prod 𝓘(ℝ, E_M))
      (fun y : N ↦ TotalSpace.mk' E_M (E := (fc : N → M) *ᵖ (TangentSpace I_M : M → Type _)) y
        (immersionMeanCurvature I_N I_M f y)) x :=
    (hH_smooth x).mdifferentiableAt (by simp)
  have hmet := (isMetricCompatible_leviCivitaConnection (M := M) I_M).pullback fc
    (hf_inf.mdifferentiable (by simp))
  have hnorm_diff : MDifferentiable I_N 𝓘(ℝ) (fun y : N ↦ meanCurvatureNormSq I_N I_M f y) := by
    intro x
    have : (fun y : N ↦ meanCurvatureNormSq I_N I_M f y) =
        fun y ↦ inner ℝ (immersionMeanCurvature I_N I_M f y)
          (immersionMeanCurvature I_N I_M f y) := by
      ext y; rw [meanCurvatureNormSq_apply, real_inner_self_eq_norm_sq]
    rw [this]
    have hinner := ContMDiffAt.inner_bundle (IB := I_M) (F := E_M)
      (E := fun z : M ↦ TangentSpace I_M z)
      ((Bundle.Pullback.contMDiff_lift fc hf_inf).contMDiffAt.comp x (hH_smooth x))
      ((Bundle.Pullback.contMDiff_lift fc hf_inf).contMDiffAt.comp x (hH_smooth x))
    exact hinner.mdifferentiableAt (by simp)
  have hzero : ∀ x : N, mfderiv I_N 𝓘(ℝ) (fun y : N ↦ meanCurvatureNormSq I_N I_M f y) x = 0 := by
    intro x
    ext u
    change mvfderiv I_N (fun y : N ↦ meanCurvatureNormSq I_N I_M f y) x u = 0
    have hsq : (fun y : N ↦ meanCurvatureNormSq I_N I_M f y) =
        fun y ↦ inner ℝ (immersionMeanCurvature I_N I_M f y)
          (immersionMeanCurvature I_N I_M f y) := by
      ext y; rw [meanCurvatureNormSq_apply, real_inner_self_eq_norm_sq]
    have hmv_pb : mvfderiv I_N (fun y ↦ inner ℝ (immersionMeanCurvature I_N I_M f y)
          (immersionMeanCurvature I_N I_M f y)) x u =
        inner ℝ (pullbackCovDeriv I_N I_M fc (immersionMeanCurvature I_N I_M f) x u)
          (immersionMeanCurvature I_N I_M f x) +
        inner ℝ (immersionMeanCurvature I_N I_M f x)
          (pullbackCovDeriv I_N I_M fc (immersionMeanCurvature I_N I_M f) x u) := by
      have hmv := hmet.mvfderiv_inner_eq (fun _ ↦ u) (hH_diff x) (hH_diff x)
      beta_reduce at hmv
      rw [pullbackCovDeriv_def]
      exact hmv
    rw [hsq, hmv_pb]
    have hsplit : pullbackCovDeriv I_N I_M fc (immersionMeanCurvature I_N I_M f) x u =
        (LinearMap.range (mfderiv I_N I_M f x).toLinearMap).starProjection
          (pullbackCovDeriv I_N I_M fc (immersionMeanCurvature I_N I_M f) x u) +
        normalCovDeriv I_N I_M fc (immersionMeanCurvature I_N I_M f) x u := by
      rw [normalCovDeriv_def]
      exact (Submodule.starProjection_add_starProjection_orthogonal _).symm
    rw [hsplit, hf_par.2 hf_inf.continuous x u, add_zero]
    have htan : inner ℝ ((LinearMap.range (mfderiv I_N I_M f x).toLinearMap).starProjection
          (pullbackCovDeriv I_N I_M fc (immersionMeanCurvature I_N I_M f) x u))
        (immersionMeanCurvature I_N I_M f x) = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem _ _)
        (immersionMeanCurvature_mem_orthogonal I_N I_M f x)
    rw [htan, zero_add, real_inner_comm, htan]
  obtain x₀ : N := Classical.arbitrary N
  refine ⟨‖immersionMeanCurvature I_N I_M f x₀‖, norm_nonneg _, hf_par.1, fun x ↦ ?_⟩
  have heq := hnorm_diff.apply_eq_of_mfderiv_eq_zero hzero x x₀
  rw [meanCurvatureNormSq_apply, meanCurvatureNormSq_apply] at heq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp heq

/-- **Traced Gauss scalar curvature equation** for a $C^3$ isometric immersion `f : N → M` in
arbitrary codimension: for any orthonormal basis `b` of $T_x N$,
$$R_N(x) - \sum_{i \neq j} K_M(df_x(b_i), df_x(b_j)) = |H_f(x)|^2 - |\mathrm{II}_f(x)|^2.$$ -/
theorem scalarCurvature_sub_traced_ambient_eq_meanCurvature_sub_secondFundamentalForm
    [T2Space M] {f : N → M} (hf : IsIsometricImmersion I_N I_M 3 f) (x : N)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I_N x)) :
    (leviCivitaConnection I_N N).scalarCurvature x -
        ∑ i, ∑ j ∈ Finset.univ.erase i,
          (leviCivitaConnection I_M M).sectionalCurvature
            (isMetricCompatible_leviCivitaConnection I_M) (f x)
            (mfderiv I_N I_M f x (b i)) (mfderiv I_N I_M f x (b j)) =
      meanCurvatureNormSq I_N I_M f x - secondFundamentalFormNormSq I_N I_M f x := by
  have hf2 : IsIsometricImmersion I_N I_M 2 f := hf.of_le (by norm_num)
  have hf2At : ContMDiffAt I_N I_M 2 f x := hf2.contMDiff.contMDiffAt
  have hdiag (i : ι) : inner ℝ ((leviCivitaConnection I_M M).curvatureTensor (f x)
      (mfderiv I_N I_M f x (b i)) (mfderiv I_N I_M f x (b i)) (mfderiv I_N I_M f x (b i)))
      (mfderiv I_N I_M f x (b i)) = 0 := by
    rw [(leviCivitaConnection I_M M).curvatureTensor_self, LinearMap.zero_apply, inner_zero_left]
  have hon_off (i j : ι) (hij : j ∈ Finset.univ.erase i) :
      (leviCivitaConnection I_M M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I_M) (f x)
          (mfderiv I_N I_M f x (b i)) (mfderiv I_N I_M f x (b j)) =
        inner ℝ ((leviCivitaConnection I_M M).curvatureTensor (f x)
          (mfderiv I_N I_M f x (b i)) (mfderiv I_N I_M f x (b j)) (mfderiv I_N I_M f x (b j)))
          (mfderiv I_N I_M f x (b i)) := by
    have hne : i ≠ j := (Finset.mem_erase.mp hij).1.symm
    have horth : Orthonormal ℝ ![mfderiv I_N I_M f x (b i), mfderiv I_N I_M f x (b j)] := by
      refine ⟨fun k ↦ ?_, fun k l hkl ↦ ?_⟩
      · fin_cases k
        · change ‖mfderiv I_N I_M f x (b i)‖ = 1
          rw [hf.norm_mfderiv, b.orthonormal.1]
        · change ‖mfderiv I_N I_M f x (b j)‖ = 1
          rw [hf.norm_mfderiv, b.orthonormal.1]
      · fin_cases k <;> fin_cases l
        · exact (hkl rfl).elim
        · change inner ℝ (mfderiv I_N I_M f x (b i)) (mfderiv I_N I_M f x (b j)) = 0
          rw [hf.inner_mfderiv]; exact b.orthonormal.2 hne
        · change inner ℝ (mfderiv I_N I_M f x (b j)) (mfderiv I_N I_M f x (b i)) = 0
          rw [hf.inner_mfderiv]; exact b.orthonormal.2 hne.symm
        · exact (hkl rfl).elim
    exact (leviCivitaConnection I_M M).sectionalCurvature_eq_of_orthonormal
      (isMetricCompatible_leviCivitaConnection I_M) (f x) _ _ horth
  have hSc_amb : ∑ i, ∑ j ∈ Finset.univ.erase i,
      (leviCivitaConnection I_M M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I_M) (f x)
        (mfderiv I_N I_M f x (b i)) (mfderiv I_N I_M f x (b j)) =
      ∑ j, ∑ i, inner ℝ ((leviCivitaConnection I_M M).curvatureTensor (f x)
        (mfderiv I_N I_M f x (b i)) (mfderiv I_N I_M f x (b j)) (mfderiv I_N I_M f x (b j)))
        (mfderiv I_N I_M f x (b i)) := by
    calc
      ∑ i, ∑ j ∈ Finset.univ.erase i,
          (leviCivitaConnection I_M M).sectionalCurvature
            (isMetricCompatible_leviCivitaConnection I_M) (f x)
            (mfderiv I_N I_M f x (b i)) (mfderiv I_N I_M f x (b j))
          = ∑ i, ∑ j ∈ Finset.univ.erase i,
              inner ℝ ((leviCivitaConnection I_M M).curvatureTensor (f x)
                (mfderiv I_N I_M f x (b i)) (mfderiv I_N I_M f x (b j))
                (mfderiv I_N I_M f x (b j))) (mfderiv I_N I_M f x (b i)) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hij ↦ hon_off i j hij
      _ = ∑ i, ∑ j, inner ℝ ((leviCivitaConnection I_M M).curvatureTensor (f x)
              (mfderiv I_N I_M f x (b i)) (mfderiv I_N I_M f x (b j))
              (mfderiv I_N I_M f x (b j))) (mfderiv I_N I_M f x (b i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hadd := Finset.add_sum_erase (Finset.univ : Finset ι)
              (fun j ↦ inner ℝ ((leviCivitaConnection I_M M).curvatureTensor (f x)
                (mfderiv I_N I_M f x (b i)) (mfderiv I_N I_M f x (b j))
                (mfderiv I_N I_M f x (b j))) (mfderiv I_N I_M f x (b i)))
              (Finset.mem_univ i)
            rw [hdiag i, zero_add] at hadd
            exact hadd
      _ = _ := Finset.sum_comm
  have hH_eq : immersionMeanCurvature I_N I_M f x =
      ∑ i, manifoldSecondFundamentalForm I_N I_M f x (b i) (b i) := by
    rw [immersionMeanCurvature_eq_tensionField I_N I_M hf2 x,
      tensionField_eq_sum_secondFundamentalForm hf2 x b]
  have hHsq : meanCurvatureNormSq I_N I_M f x =
      ∑ j, ∑ i, inner ℝ (manifoldSecondFundamentalForm I_N I_M f x (b j) (b j))
        (manifoldSecondFundamentalForm I_N I_M f x (b i) (b i)) := by
    rw [meanCurvatureNormSq_apply, ← real_inner_self_eq_norm_sq, hH_eq, sum_inner]
    exact Finset.sum_congr rfl fun j _ ↦ inner_sum _ _ _
  have hAsq : secondFundamentalFormNormSq I_N I_M f x =
      ∑ j, ∑ i, inner ℝ (manifoldSecondFundamentalForm I_N I_M f x (b i) (b j))
        (manifoldSecondFundamentalForm I_N I_M f x (b j) (b i)) := by
    rw [TauCeti.Manifold.secondFundamentalFormNormSq_eq_sum_orthonormalBasis I_N I_M hf2At b,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [manifoldSecondFundamentalForm_symm hf2At (b i) (b j), real_inner_self_eq_norm_sq]
  rw [(leviCivitaConnection I_N N).scalarCurvature_eq_sum_inner_curvatureTensor x b, hSc_amb,
    hHsq, hAsq, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => arg 1; rw [real_inner_comm]
  rw [inner_curvatureTensor_eq_ambient_add_secondFundamentalForm hf x (b i) (b j) (b j) (b i)]
  ring

/-- For a $C^3$ minimal immersion `f : N → M`, the intrinsic scalar curvature is bounded above
by the sum of ambient sectional curvatures along tangent 2-planes:
$R_N(x) \le \sum_{i \neq j} K_M(df_x(b_i), df_x(b_j))$. -/
theorem scalarCurvature_le_traced_ambient_of_isMinimalImmersion [T2Space M] {f : N → M}
    (hf : IsMinimalImmersion (I_N := I_N) (I_M := I_M) f)
    (hf3 : IsIsometricImmersion I_N I_M 3 f) (x : N)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I_N x)) :
    (leviCivitaConnection I_N N).scalarCurvature x ≤
      ∑ i, ∑ j ∈ Finset.univ.erase i,
        (leviCivitaConnection I_M M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I_M) (f x)
          (mfderiv I_N I_M f x (b i)) (mfderiv I_N I_M f x (b j)) := by
  have heq := scalarCurvature_sub_traced_ambient_eq_meanCurvature_sub_secondFundamentalForm
    I_N I_M hf3 x b
  have hH0 : meanCurvatureNormSq I_N I_M f x = 0 :=
    (meanCurvatureNormSq_eq_zero_iff I_N I_M f x).mpr (hf.2 x)
  have hA0 : 0 ≤ secondFundamentalFormNormSq I_N I_M f x :=
    secondFundamentalFormNormSq_nonneg I_N I_M f x
  linarith

end SmoothTargetBridges

/-! ### 2. Free-Boundary Minimal and Capillary Hypersurfaces -/

section FreeBoundaryAndCapillary

section GeneralCodim

variable {k n : ℕ}
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace (k + 1)) S]
  [RiemannianBundle (fun x : S ↦ TangentSpace (𝓡∂ (k + 1)) x)]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) 1 M]
  [RiemannianBundle (fun y : M ↦ TangentSpace (𝓡∂ (n + 1)) y)]

/-- A $C^2$ isometric immersion `f : S → M` between Riemannian manifolds with boundary satisfies
the **free-boundary condition** if it maps $\partial S$ into $\partial M$ and at every boundary
point $x \in \partial S$, the ambient unit outward normal $\nu_{\partial M}(f(x))$ lies in
$df_x(T_x S)$ (orthogonality of $f(S)$ and $\partial M$ along $\partial S$). -/
def IsFreeBoundaryImmersion (f : S → M) : Prop :=
  IsIsometricImmersion (𝓡∂ (k + 1)) (𝓡∂ (n + 1)) 2 f ∧
    MapsTo f ((𝓡∂ (k + 1)).boundary S) ((𝓡∂ (n + 1)).boundary M) ∧
    ∀ (x : S), x ∈ (𝓡∂ (k + 1)).boundary S →
      ∀ (hfx : f x ∈ (𝓡∂ (n + 1)).boundary M),
        unitOutwardNormal hfx ∈
          LinearMap.range (mfderiv (𝓡∂ (k + 1)) (𝓡∂ (n + 1)) f x).toLinearMap

@[grind =]
theorem isFreeBoundaryImmersion_iff {f : S → M} :
    IsFreeBoundaryImmersion (k := k) (n := n) f ↔
      IsIsometricImmersion (𝓡∂ (k + 1)) (𝓡∂ (n + 1)) 2 f ∧
        MapsTo f ((𝓡∂ (k + 1)).boundary S) ((𝓡∂ (n + 1)).boundary M) ∧
        ∀ (x : S), x ∈ (𝓡∂ (k + 1)).boundary S →
          ∀ (hfx : f x ∈ (𝓡∂ (n + 1)).boundary M),
            unitOutwardNormal hfx ∈
              LinearMap.range (mfderiv (𝓡∂ (k + 1)) (𝓡∂ (n + 1)) f x).toLinearMap :=
  Iff.rfl

/-- Every free-boundary immersion is a $C^2$ isometric immersion. -/
theorem IsFreeBoundaryImmersion.isIsometricImmersion {f : S → M}
    (hf : IsFreeBoundaryImmersion (k := k) (n := n) f) :
    IsIsometricImmersion (𝓡∂ (k + 1)) (𝓡∂ (n + 1)) 2 f := hf.1

/-- Every free-boundary immersion maps the manifold boundary of `S` into that of `M`. -/
theorem IsFreeBoundaryImmersion.mapsTo_boundary {f : S → M}
    (hf : IsFreeBoundaryImmersion (k := k) (n := n) f) :
    MapsTo f ((𝓡∂ (k + 1)).boundary S) ((𝓡∂ (n + 1)).boundary M) := hf.2.1

/-- Along the boundary of `S`, the ambient unit outward normal of `M` lies in the pushforward
tangent space of a free-boundary immersion. -/
theorem IsFreeBoundaryImmersion.unitOutwardNormal_mem_range {f : S → M}
    (hf : IsFreeBoundaryImmersion (k := k) (n := n) f) {x : S}
    (hx : x ∈ (𝓡∂ (k + 1)).boundary S) :
    unitOutwardNormal (hf.mapsTo_boundary hx) ∈
      LinearMap.range (mfderiv (𝓡∂ (k + 1)) (𝓡∂ (n + 1)) f x).toLinearMap :=
  hf.2.2 x hx (hf.mapsTo_boundary hx)

/-- An immersion `f : S → M` with $C^1$ unit normal vector field `ν` along `f` is a
**capillary immersion with contact angle `θ`** if it maps $\partial S$ into $\partial M$ and along
$\partial S$ satisfies $\langle \nu(x), \nu_{\partial M}(f(x)) \rangle = \cos \theta$. -/
def IsCapillaryImmersion (f : S → M)
    (ν : Π x : S, TangentSpace (𝓡∂ (n + 1)) (f x)) (θ : ℝ) : Prop :=
  IsIsometricImmersion (𝓡∂ (k + 1)) (𝓡∂ (n + 1)) 2 f ∧
    MapsTo f ((𝓡∂ (k + 1)).boundary S) ((𝓡∂ (n + 1)).boundary M) ∧
    (∀ hc : Continuous f,
      ContMDiff (𝓡∂ (k + 1))
        ((𝓡∂ (k + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) 1
        (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1)))
          (E := (ContinuousMap.mk f hc : C(S, M)) *ᵖ
            (TangentSpace (𝓡∂ (n + 1)) : M → Type _)) x (ν x))) ∧
    (∀ x : S, ‖ν x‖ = 1) ∧
    (∀ x : S,
      ν x ∈ (LinearMap.range (mfderiv (𝓡∂ (k + 1)) (𝓡∂ (n + 1)) f x).toLinearMap)ᗮ) ∧
    ∀ (x : S), x ∈ (𝓡∂ (k + 1)).boundary S →
      ∀ (hfx : f x ∈ (𝓡∂ (n + 1)).boundary M),
        inner ℝ (ν x) (unitOutwardNormal hfx) = Real.cos θ

@[grind =]
theorem isCapillaryImmersion_iff {f : S → M}
    {ν : Π x : S, TangentSpace (𝓡∂ (n + 1)) (f x)} {θ : ℝ} :
    IsCapillaryImmersion (k := k) (n := n) f ν θ ↔
      IsIsometricImmersion (𝓡∂ (k + 1)) (𝓡∂ (n + 1)) 2 f ∧
        MapsTo f ((𝓡∂ (k + 1)).boundary S) ((𝓡∂ (n + 1)).boundary M) ∧
        (∀ hc : Continuous f,
          ContMDiff (𝓡∂ (k + 1))
            ((𝓡∂ (k + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) 1
            (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1)))
              (E := (ContinuousMap.mk f hc : C(S, M)) *ᵖ
                (TangentSpace (𝓡∂ (n + 1)) : M → Type _)) x (ν x))) ∧
        (∀ x : S, ‖ν x‖ = 1) ∧
        (∀ x : S,
          ν x ∈ (LinearMap.range (mfderiv (𝓡∂ (k + 1)) (𝓡∂ (n + 1)) f x).toLinearMap)ᗮ) ∧
        ∀ (x : S), x ∈ (𝓡∂ (k + 1)).boundary S →
          ∀ (hfx : f x ∈ (𝓡∂ (n + 1)).boundary M),
            inner ℝ (ν x) (unitOutwardNormal hfx) = Real.cos θ :=
  Iff.rfl

end GeneralCodim

section CodimOneFreeBoundary

variable {n : ℕ}
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace (n + 1)) S]
  [IsManifold (𝓡∂ (n + 1)) ∞ S]
  [RiemannianBundle (fun x : S ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : S ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 2)) M]
  [IsManifold (𝓡∂ (n + 2)) 2 M]
  [RiemannianBundle (fun y : M ↦ TangentSpace (𝓡∂ (n + 2)) y)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 2)) 1 (EuclideanSpace ℝ (Fin (n + 2)))
    (fun y : M ↦ TangentSpace (𝓡∂ (n + 2)) y)]

/-- A codimension-one immersion `f : S → M` between Riemannian manifolds with boundary is a
**free-boundary minimal hypersurface** if it satisfies the free-boundary condition along
$\partial S$ and has vanishing ambient mean curvature vector at every interior point of `S`. -/
def IsFreeBoundaryMinimalHypersurface (f : S → M) : Prop :=
  IsFreeBoundaryImmersion (k := n) (n := n + 1) f ∧
    ∀ x ∈ (𝓡∂ (n + 1)).interior S,
      immersionMeanCurvature (𝓡∂ (n + 1)) (𝓡∂ (n + 2)) f x = 0

@[grind =]
theorem isFreeBoundaryMinimalHypersurface_iff {f : S → M} :
    IsFreeBoundaryMinimalHypersurface (n := n) f ↔
      IsFreeBoundaryImmersion (k := n) (n := n + 1) f ∧
        ∀ x ∈ (𝓡∂ (n + 1)).interior S,
          immersionMeanCurvature (𝓡∂ (n + 1)) (𝓡∂ (n + 2)) f x = 0 :=
  Iff.rfl

/-- Every free-boundary minimal hypersurface satisfies `IsFreeBoundaryImmersion`. -/
theorem IsFreeBoundaryMinimalHypersurface.isFreeBoundaryImmersion {f : S → M}
    (hf : IsFreeBoundaryMinimalHypersurface (n := n) f) :
    IsFreeBoundaryImmersion (k := n) (n := n + 1) f := hf.1

/-- Every free-boundary minimal hypersurface is a $C^2$ isometric immersion. -/
theorem IsFreeBoundaryMinimalHypersurface.isIsometricImmersion {f : S → M}
    (hf : IsFreeBoundaryMinimalHypersurface (n := n) f) :
    IsIsometricImmersion (𝓡∂ (n + 1)) (𝓡∂ (n + 2)) 2 f := hf.1.1

/-- The ambient mean curvature vector of a free-boundary minimal hypersurface vanishes at every
interior point of `S`. -/
theorem IsFreeBoundaryMinimalHypersurface.immersionMeanCurvature_eq_zero_interior {f : S → M}
    (hf : IsFreeBoundaryMinimalHypersurface (n := n) f) {x : S}
    (hx : x ∈ (𝓡∂ (n + 1)).interior S) :
    immersionMeanCurvature (𝓡∂ (n + 1)) (𝓡∂ (n + 2)) f x = 0 := hf.2 x hx

omit [IsManifold (𝓡∂ (n + 1)) ∞ S]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : S ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 2)) 1 (EuclideanSpace ℝ (Fin (n + 2)))
    (fun y : M ↦ TangentSpace (𝓡∂ (n + 2)) y)] in
/-- In codimension one, a $C^2$ isometric immersion with a $C^1$ unit normal vector field `ν` is a
free-boundary immersion if and only if it is a capillary immersion with contact angle $\pi / 2$. -/
theorem isFreeBoundaryImmersion_iff_isCapillaryImmersion_pi_div_two {f : S → M}
    {ν : Π x : S, TangentSpace (𝓡∂ (n + 2)) (f x)}
    (hν_smooth : ∀ hc : Continuous f,
      ContMDiff (𝓡∂ (n + 1))
        ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 2)))) 1
        (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 2)))
          (E := (ContinuousMap.mk f hc : C(S, M)) *ᵖ
            (TangentSpace (𝓡∂ (n + 2)) : M → Type _)) x (ν x)))
    (hν_norm : ∀ x : S, ‖ν x‖ = 1)
    (hν_orth : ∀ x : S,
      ν x ∈ (LinearMap.range (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 2)) f x).toLinearMap)ᗮ) :
    IsFreeBoundaryImmersion (k := n) (n := n + 1) f ↔
      IsCapillaryImmersion (k := n) (n := n + 1) f ν (Real.pi / 2) := by
  simp only [isFreeBoundaryImmersion_iff, isCapillaryImmersion_iff, Real.cos_pi_div_two]
  constructor
  · rintro ⟨hf_iso, hbd, horth⟩
    refine ⟨hf_iso, hbd, hν_smooth, hν_norm, hν_orth, fun x hx hfx ↦ ?_⟩
    rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal (horth x hx hfx) (hν_orth x)
  · rintro ⟨hf_iso, hbd, -, -, -, hcap⟩
    refine ⟨hf_iso, hbd, fun x hx hfx ↦ ?_⟩
    set K := LinearMap.range (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 2)) f x).toLinearMap
    have hdim : Module.finrank ℝ Kᗮ = 1 :=
      (finrank_orthogonal_range_mfderiv_eq_one_iff hf_iso x).mpr (by simp)
    rw [← Submodule.orthogonal_orthogonal K, Submodule.mem_orthogonal]
    intro u hu
    rw [eq_inner_smul_of_finrank_orthogonal_eq_one hdim (hν_orth x) (hν_norm x) hu,
      real_inner_smul_left, real_inner_comm (ν x), hcap x hx hfx, mul_zero]

end CodimOneFreeBoundary

section HalfSpaceWitnesses

/-- Canonical isometric linear inclusion $\mathbb{R}^{n+1} \hookrightarrow \mathbb{R}^{n+2}$
appending a zero final coordinate. -/
private def halfSpaceLinearIncl (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)) where
  toLinearMap :=
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin (n + 2) ↦
        if h : i.val < n + 1 then x ⟨i.val, h⟩ else 0
      map_add' := fun x y ↦ by
        ext i; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c x ↦ by
        ext i; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
  norm_map' := fun x ↦ by
    have hsq : ‖WithLp.toLp 2 (fun i : Fin (n + 2) ↦
        if h : i.val < n + 1 then x ⟨i.val, h⟩ else 0)‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.is_lt,
        ↓reduceDIte, Fin.val_last, lt_self_iff_false, Real.norm_eq_abs, sq_abs,
        zero_pow two_ne_zero, add_zero]
      rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Canonical inclusion of the Euclidean half-space
$\mathbb{H}^{n+1} \hookrightarrow \mathbb{H}^{n+2}$ sending $(x_0, \dots, x_n)$ to
$(x_0, \dots, x_n, 0)$. -/
def halfSpaceInclusion (n : ℕ) (x : EuclideanHalfSpace (n + 1)) : EuclideanHalfSpace (n + 2) :=
  ⟨halfSpaceLinearIncl n x.1, by
    change 0 ≤ (if h : (0 : Fin (n + 2)).val < n + 1 then x.1 ⟨(0 : Fin (n + 2)).val, h⟩ else 0)
    simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte]
    exact x.2⟩

theorem halfSpaceInclusion_val (n : ℕ) (x : EuclideanHalfSpace (n + 1)) :
    (halfSpaceInclusion n x).1 =
      WithLp.toLp 2 fun i : Fin (n + 2) ↦ if h : i.val < n + 1 then x.1 ⟨i.val, h⟩ else 0 := by
  rfl

/-- Constant unit normal vector field $e_{n+2}$ along `halfSpaceInclusion n`. -/
def halfSpaceNormal (n : ℕ) (x : EuclideanHalfSpace (n + 1)) :
    TangentSpace (𝓡∂ (n + 2)) (halfSpaceInclusion n x) :=
  (tangentSpaceCastModel (𝓡∂ (n + 2)) (halfSpaceInclusion n x)).symm
    (EuclideanSpace.single (Fin.last (n + 1)) 1)

theorem halfSpaceNormal_def (n : ℕ) (x : EuclideanHalfSpace (n + 1)) :
    halfSpaceNormal n x =
      (tangentSpaceCastModel (𝓡∂ (n + 2)) (halfSpaceInclusion n x)).symm
        (EuclideanSpace.single (Fin.last (n + 1)) 1) := by
  rfl

private lemma hasMFDerivAt_modelHalfSpace (m : ℕ) (x : EuclideanHalfSpace (m + 1)) :
    HasMFDerivAt (𝓡∂ (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (𝓡∂ (m + 1)) x
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 1)))) := by
  refine ⟨(𝓡∂ (m + 1)).continuous.continuousAt, ?_⟩
  have hwrite : writtenInExtChartAt (𝓡∂ (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) x
      (𝓡∂ (m + 1)) =ᶠ[nhdsWithin (extChartAt (𝓡∂ (m + 1)) x x) (range (𝓡∂ (m + 1)))] id := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp only [writtenInExtChartAt, Function.comp_def, id_eq, extChartAt,
      OpenPartialHomeomorph.extend_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_symm]
    exact (𝓡∂ (m + 1)).right_inv hz
  exact (hasFDerivAt_id _).hasFDerivWithinAt.congr_of_eventuallyEq hwrite
    ((𝓡∂ (m + 1)).right_inv (mem_range_self x))

private lemma contMDiff_halfSpaceInclusion (n : ℕ) :
    ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 2)) ∞ (halfSpaceInclusion n) := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨?_, ?_⟩
  · have hcont : Continuous (fun z : EuclideanHalfSpace (n + 1) ↦ halfSpaceLinearIncl n z.1) :=
      (halfSpaceLinearIncl n).continuous.comp continuous_subtype_val
    exact (hcont.subtype_mk _).continuousAt
  · have hwrite : EqOn (writtenInExtChartAt (𝓡∂ (n + 1)) (𝓡∂ (n + 2)) x (halfSpaceInclusion n))
        (halfSpaceLinearIncl n).toContinuousLinearMap (range (𝓡∂ (n + 1))) := by
      intro z hz
      simp only [writtenInExtChartAt, Function.comp_def, extChartAt,
        OpenPartialHomeomorph.extend_coe_symm, OpenPartialHomeomorph.extend_coe,
        chartAt_self_eq, OpenPartialHomeomorph.refl_symm]
      change halfSpaceLinearIncl n ((𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).symm z)) = halfSpaceLinearIncl n z
      rw [(𝓡∂ (n + 1)).right_inv hz]
    have hcd := (halfSpaceLinearIncl n).toContinuousLinearMap.contDiff (n := ∞)
    exact (hcd.contDiffWithinAt (s := range (𝓡∂ (n + 1)))).congr
      (fun z hz ↦ hwrite hz) (hwrite (mem_range_self x))

private lemma mfderiv_halfSpaceInclusion (n : ℕ) (x : EuclideanHalfSpace (n + 1)) :
    mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 2)) (halfSpaceInclusion n) x =
      (halfSpaceLinearIncl n).toContinuousLinearMap := by
  have hmf : HasMFDerivAt (𝓡∂ (n + 1)) (𝓡∂ (n + 2)) (halfSpaceInclusion n) x
      (halfSpaceLinearIncl n).toContinuousLinearMap := by
    refine ⟨(contMDiff_halfSpaceInclusion n).continuous.continuousAt, ?_⟩
    have hwrite : writtenInExtChartAt (𝓡∂ (n + 1)) (𝓡∂ (n + 2)) x (halfSpaceInclusion n) =ᶠ[
        nhdsWithin (extChartAt (𝓡∂ (n + 1)) x x) (range (𝓡∂ (n + 1)))]
        (halfSpaceLinearIncl n).toContinuousLinearMap := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      simp only [writtenInExtChartAt, Function.comp_def, extChartAt,
        OpenPartialHomeomorph.extend_coe_symm, OpenPartialHomeomorph.extend_coe,
        chartAt_self_eq, OpenPartialHomeomorph.refl_symm]
      change halfSpaceLinearIncl n ((𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).symm z)) = halfSpaceLinearIncl n z
      rw [(𝓡∂ (n + 1)).right_inv hz]
    exact ((halfSpaceLinearIncl n).toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt
      ).congr_of_eventuallyEq hwrite (by
        simp only [writtenInExtChartAt, Function.comp_def, extChartAt,
          OpenPartialHomeomorph.extend_coe_symm, OpenPartialHomeomorph.extend_coe,
          chartAt_self_eq, OpenPartialHomeomorph.refl_symm]
        change halfSpaceLinearIncl n ((𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).symm ((𝓡∂ (n + 1)) x))) =
          halfSpaceLinearIncl n ((𝓡∂ (n + 1)) x)
        rw [(𝓡∂ (n + 1)).left_inv])
  exact hmf.mfderiv

private def flatHalfSpaceMetric (m : ℕ) (k : WithTop ℕ∞) (hk : k + 1 ≤ ∞) :
    ContMDiffRiemannianMetric (𝓡∂ (m + 1)) k (EuclideanSpace ℝ (Fin (m + 1)))
      (fun x : EuclideanHalfSpace (m + 1) ↦ TangentSpace (𝓡∂ (m + 1)) x) :=
  TauCeti.inducedRiemannianMetric (I := 𝓡∂ (m + 1)) (M := EuclideanHalfSpace (m + 1)) (n := k)
    (𝓡∂ (m + 1) : EuclideanHalfSpace (m + 1) → EuclideanSpace ℝ (Fin (m + 1)))
    ((𝓡∂ (m + 1)).contMDiff.of_le hk)
    (fun x ↦ by
      have hmf : mvfderiv (𝓡∂ (m + 1))
          (𝓡∂ (m + 1) : EuclideanHalfSpace (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) x =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 1))) := by
        ext v
        rw [mvfderiv_apply_eq_mfderiv_apply, (hasMFDerivAt_modelHalfSpace m x).mfderiv]
        rfl
      rw [hmf]; exact fun _ _ h ↦ h)

private lemma flatHalfSpaceMetric_inner (m : ℕ) (k : WithTop ℕ∞) (hk : k + 1 ≤ ∞)
    (x : EuclideanHalfSpace (m + 1)) (u v : TangentSpace (𝓡∂ (m + 1)) x) :
    (flatHalfSpaceMetric m k hk).inner x u v =
      inner ℝ (tangentSpaceCastModel (𝓡∂ (m + 1)) x u)
        (tangentSpaceCastModel (𝓡∂ (m + 1)) x v) := by
  rw [flatHalfSpaceMetric, TauCeti.inducedRiemannianMetric_inner]
  have hmf : ∀ w : TangentSpace (𝓡∂ (m + 1)) x,
      mvfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) x w = tangentSpaceCastModel (𝓡∂ (m + 1)) x w := fun w ↦ by
    rw [mvfderiv_apply_eq_mfderiv_apply, (hasMFDerivAt_modelHalfSpace m x).mfderiv]; rfl
  rw [hmf u, hmf v]

private lemma isLocalRiemannianIsometry_modelHalfSpace (m : ℕ)
    [RiemannianBundle (fun y : EuclideanHalfSpace (m + 1) ↦ TangentSpace (𝓡∂ (m + 1)) y)]
    (hM : ∀ (y : EuclideanHalfSpace (m + 1)) (u v : TangentSpace (𝓡∂ (m + 1)) y),
      inner ℝ u v =
        inner ℝ (tangentSpaceCastModel (𝓡∂ (m + 1)) y u)
          (tangentSpaceCastModel (𝓡∂ (m + 1)) y v)) :
    IsLocalRiemannianIsometry (𝓡∂ (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))
      (𝓡∂ (m + 1) : EuclideanHalfSpace (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) := by
  refine ⟨(𝓡∂ (m + 1)).contMDiff, fun y ↦ ?_, fun y u v ↦ ?_⟩
  · rw [(hasMFDerivAt_modelHalfSpace m y).mfderiv]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  · rw [(hasMFDerivAt_modelHalfSpace m y).mfderiv]
    exact (hM y u v).symm

private lemma halfSpace_trivializationAt_eq (m : ℕ) (y z : EuclideanHalfSpace (m + 1)) :
    trivializationAt (EuclideanSpace ℝ (Fin (m + 1))) (TangentSpace (𝓡∂ (m + 1))) y =
      trivializationAt (EuclideanSpace ℝ (Fin (m + 1))) (TangentSpace (𝓡∂ (m + 1))) z := by
  have h : achart (EuclideanHalfSpace (m + 1)) y = achart (EuclideanHalfSpace (m + 1)) z :=
    Subtype.ext (by simp [achart, chartAt_self_eq])
  change (tangentBundleCore (𝓡∂ (m + 1)) (EuclideanHalfSpace (m + 1))).localTriv
      (achart (EuclideanHalfSpace (m + 1)) y) =
    (tangentBundleCore (𝓡∂ (m + 1)) (EuclideanHalfSpace (m + 1))).localTriv
      (achart (EuclideanHalfSpace (m + 1)) z)
  rw [h]

private def halfSpaceProdEquiv (n : ℕ) :
    (EuclideanSpace ℝ (Fin (n + 1)) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
  (LinearEquiv.ofLinearMap
    { toFun := fun p ↦ WithLp.toLp 2 fun i : Fin (n + 2) ↦
        if h : i.val < n + 1 then p.1 ⟨i.val, h⟩ else p.2
      map_add' := fun p q ↦ by
        ext i; simp only [WithLp.ofLp_add, Pi.add_apply, Prod.fst_add, Prod.snd_add]
        split_ifs <;> simp
      map_smul' := fun c p ↦ by
        ext i; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Prod.smul_fst, Prod.smul_snd]
        split_ifs <;> simp }
    { toFun := fun v ↦ (WithLp.toLp 2 fun j : Fin (n + 1) ↦ v j.castSucc, v (Fin.last (n + 1)))
      map_add' := fun u v ↦ by ext <;> simp
      map_smul' := fun c v ↦ by ext <;> simp }
    (by
      ext v j
      by_cases hj : j.val < n + 1
      · simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
          WithLp.ofLp_toLp, hj, ↓reduceDIte]
        have heq_j : (⟨j.val, hj⟩ : Fin (n + 1)).castSucc = j := Fin.ext rfl
        rw [heq_j]
      · have hjlast : j = Fin.last (n + 1) := Fin.ext (by have := j.isLt; simp; omega)
        subst hjlast
        simp)
    (by
      refine LinearMap.ext fun p ↦ Prod.ext ?_ ?_
      · ext i
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
          WithLp.ofLp_toLp, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte]
      · simp)).toContinuousLinearEquiv

private lemma halfSpaceInclusion_isIsometricImmersion (n : ℕ)
    [RiemannianBundle (fun x : EuclideanHalfSpace (n + 1) ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [RiemannianBundle (fun y : EuclideanHalfSpace (n + 2) ↦ TangentSpace (𝓡∂ (n + 2)) y)]
    (hS : ∀ (x : EuclideanHalfSpace (n + 1)) (u v : TangentSpace (𝓡∂ (n + 1)) x),
      inner ℝ u v =
        inner ℝ (tangentSpaceCastModel (𝓡∂ (n + 1)) x u)
          (tangentSpaceCastModel (𝓡∂ (n + 1)) x v))
    (hM : ∀ (y : EuclideanHalfSpace (n + 2)) (u v : TangentSpace (𝓡∂ (n + 2)) y),
      inner ℝ u v =
        inner ℝ (tangentSpaceCastModel (𝓡∂ (n + 2)) y u)
          (tangentSpaceCastModel (𝓡∂ (n + 2)) y v)) :
    IsIsometricImmersion (𝓡∂ (n + 1)) (𝓡∂ (n + 2)) 2 (halfSpaceInclusion n) := by
  have himm : IsImmersion (𝓡∂ (n + 1)) (𝓡∂ (n + 2)) 2 (halfSpaceInclusion n) := by
    rw [TauCeti.isImmersion_iff_forall_isImmersionAt]
    intro x
    refine IsImmersionAt.mk_of_charts (halfSpaceProdEquiv n)
      (chartAt (EuclideanHalfSpace (n + 1)) x)
      (chartAt (EuclideanHalfSpace (n + 2)) (halfSpaceInclusion n x))
      (mem_chart_source _ x) (mem_chart_source _ _)
      (IsManifold.subset_maximalAtlas (chart_mem_atlas _ x))
      (IsManifold.subset_maximalAtlas (chart_mem_atlas _ _))
      (fun _ _ ↦ by simp [chartAt_self_eq]) ?_
    intro z hz
    simp only [Function.comp_apply, chartAt_self_eq, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply]
    have hz' : z ∈ range (𝓡∂ (n + 1)) := by
      simpa [chartAt_self_eq, OpenPartialHomeomorph.extend_target] using hz
    change halfSpaceLinearIncl n ((𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).symm z)) =
      halfSpaceProdEquiv n (z, 0)
    rw [(𝓡∂ (n + 1)).right_inv hz']
    ext i
    simp [halfSpaceLinearIncl, halfSpaceProdEquiv]
  refine isIsometricImmersion_iff.mpr ⟨himm, fun x u v ↦ ?_⟩
  rw [mfderiv_halfSpaceInclusion, hM, hS]
  exact (halfSpaceLinearIncl n).inner_map_map
    (tangentSpaceCastModel (𝓡∂ (n + 1)) x u) (tangentSpaceCastModel (𝓡∂ (n + 1)) x v)

private lemma halfSpaceInclusion_isFreeBoundary (n : ℕ)
    [RiemannianBundle (fun x : EuclideanHalfSpace (n + 1) ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [RiemannianBundle (fun y : EuclideanHalfSpace (n + 2) ↦ TangentSpace (𝓡∂ (n + 2)) y)]
    (hS : ∀ (x : EuclideanHalfSpace (n + 1)) (u v : TangentSpace (𝓡∂ (n + 1)) x),
      inner ℝ u v =
        inner ℝ (tangentSpaceCastModel (𝓡∂ (n + 1)) x u)
          (tangentSpaceCastModel (𝓡∂ (n + 1)) x v))
    (hM : ∀ (y : EuclideanHalfSpace (n + 2)) (u v : TangentSpace (𝓡∂ (n + 2)) y),
      inner ℝ u v =
        inner ℝ (tangentSpaceCastModel (𝓡∂ (n + 2)) y u)
          (tangentSpaceCastModel (𝓡∂ (n + 2)) y v)) :
    IsFreeBoundaryImmersion (k := n) (n := n + 1) (halfSpaceInclusion n) := by
  have hiso := halfSpaceInclusion_isIsometricImmersion n hS hM
  have hmaps : MapsTo (halfSpaceInclusion n)
      ((𝓡∂ (n + 1)).boundary (EuclideanHalfSpace (n + 1)))
      ((𝓡∂ (n + 2)).boundary (EuclideanHalfSpace (n + 2))) := by
    intro x hx
    change extChartAt (𝓡∂ (n + 2)) (halfSpaceInclusion n x) (halfSpaceInclusion n x) ∈
      frontier (range (𝓡∂ (n + 2)))
    change extChartAt (𝓡∂ (n + 1)) x x ∈ frontier (range (𝓡∂ (n + 1))) at hx
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at hx ⊢
    change 0 = (halfSpaceInclusion n x).1 0
    change 0 = x.1 0 at hx
    simpa [halfSpaceInclusion_val] using hx
  refine ⟨hiso, hmaps, fun x _ hfx ↦ ?_⟩
  have hout : IsUnitOutwardNormal hfx
      ((tangentSpaceCastModel (𝓡∂ (n + 2)) (halfSpaceInclusion n x)).symm
        (-EuclideanSpace.single (0 : Fin (n + 2)) (1 : ℝ))) := by
    rw [isUnitOutwardNormal_iff]
    refine ⟨?_, TauCeti.isOutwardPointing_standard_halfSpace hfx, fun v ↦ ?_⟩
    · rw [norm_eq_sqrt_real_inner, hM, ContinuousLinearEquiv.apply_symm_apply]
      simp
    · rw [hM, ContinuousLinearEquiv.apply_symm_apply, TauCeti.mfderiv_subtypeVal_boundary]
      simp only [inner_neg_left, EuclideanSpace.inner_single_left, one_mul, starRingEnd_apply,
        star_trivial, neg_eq_zero]
      exact TauCeti.euclideanHalfSpaceBoundaryParam_apply_zero _
  rw [← eq_unitOutwardNormal_of_isUnitOutwardNormal hfx hout]
  refine ⟨(tangentSpaceCastModel (𝓡∂ (n + 1)) x).symm
      (-EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)), ?_⟩
  rw [mfderiv_halfSpaceInclusion]
  apply (tangentSpaceCastModel (𝓡∂ (n + 2)) (halfSpaceInclusion n x)).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  ext i
  change (halfSpaceLinearIncl n (-EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))) i =
    (-EuclideanSpace.single (0 : Fin (n + 2)) (1 : ℝ)) i
  by_cases hi : i.val < n + 1
  · simp only [halfSpaceLinearIncl, LinearIsometry.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, WithLp.ofLp_toLp, hi, ↓reduceDIte, PiLp.neg_apply,
      EuclideanSpace.single, PiLp.single_apply]
    by_cases h0 : i = 0
    · subst h0; simp
    · have h0' : (⟨i.val, hi⟩ : Fin (n + 1)) ≠ 0 := fun h ↦
        h0 (Fin.ext (by simpa using congrArg Fin.val h))
      simp [h0, h0']
  · have h0 : i ≠ 0 := by intro h; subst h; simp at hi
    simp [halfSpaceLinearIncl, h0]

private lemma halfSpaceInclusion_isCapillary (n : ℕ)
    [RiemannianBundle (fun x : EuclideanHalfSpace (n + 1) ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [RiemannianBundle (fun y : EuclideanHalfSpace (n + 2) ↦ TangentSpace (𝓡∂ (n + 2)) y)]
    (hS : ∀ (x : EuclideanHalfSpace (n + 1)) (u v : TangentSpace (𝓡∂ (n + 1)) x),
      inner ℝ u v =
        inner ℝ (tangentSpaceCastModel (𝓡∂ (n + 1)) x u)
          (tangentSpaceCastModel (𝓡∂ (n + 1)) x v))
    (hM : ∀ (y : EuclideanHalfSpace (n + 2)) (u v : TangentSpace (𝓡∂ (n + 2)) y),
      inner ℝ u v =
        inner ℝ (tangentSpaceCastModel (𝓡∂ (n + 2)) y u)
          (tangentSpaceCastModel (𝓡∂ (n + 2)) y v)) :
    IsCapillaryImmersion (k := n) (n := n + 1) (halfSpaceInclusion n)
      (halfSpaceNormal n) (Real.pi / 2) := by
  have hfb := halfSpaceInclusion_isFreeBoundary n hS hM
  have hν_smooth : ∀ hc : Continuous (halfSpaceInclusion n),
      ContMDiff (𝓡∂ (n + 1))
        ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 2)))) 1
        (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 2)))
          (E := (ContinuousMap.mk (halfSpaceInclusion n) hc :
              C(EuclideanHalfSpace (n + 1), EuclideanHalfSpace (n + 2))) *ᵖ
            (TangentSpace (𝓡∂ (n + 2)) : EuclideanHalfSpace (n + 2) → Type _))
          x (halfSpaceNormal n x)) := by
    intro hc x₀
    let fc : C(EuclideanHalfSpace (n + 1), EuclideanHalfSpace (n + 2)) :=
      ⟨halfSpaceInclusion n, hc⟩
    let s : ∀ x : EuclideanHalfSpace (n + 1),
        ((fc : _ → _) *ᵖ (TangentSpace (𝓡∂ (n + 2)) : _ → Type _)) x :=
      fun x ↦ halfSpaceNormal n x
    refine (contMDiffAt_section_iff (s := s) (x₀ := x₀)).mpr ?_
    have hconst : (fun x : EuclideanHalfSpace (n + 1) ↦
        (trivializationAt (EuclideanSpace ℝ (Fin (n + 2)))
          ((fc : _ → _) *ᵖ (TangentSpace (𝓡∂ (n + 2)) : _ → Type _)) x₀
          (TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 2))) x (s x))).2) =
        fun _ ↦ EuclideanSpace.single (Fin.last (n + 1)) 1 := by
      funext x
      change (trivializationAt (EuclideanSpace ℝ (Fin (n + 2))) (TangentSpace (𝓡∂ (n + 2)))
          (halfSpaceInclusion n x₀) ⟨halfSpaceInclusion n x, halfSpaceNormal n x⟩).2 = _
      rw [halfSpace_trivializationAt_eq (n + 1) (halfSpaceInclusion n x₀) (halfSpaceInclusion n x),
        ← (trivializationAt (EuclideanSpace ℝ (Fin (n + 2))) (TangentSpace (𝓡∂ (n + 2)))
          (halfSpaceInclusion n x)).continuousLinearMapAt_apply_of_mem (R := ℝ)
          (FiberBundle.mem_baseSet_trivializationAt' _),
        continuousLinearMapAt_trivializationAt_self, halfSpaceNormal_def]
      rfl
    rw [hconst]
    exact contMDiffAt_const
  have hν_norm : ∀ x : EuclideanHalfSpace (n + 1), ‖halfSpaceNormal n x‖ = 1 := fun x ↦ by
    rw [norm_eq_sqrt_real_inner, hM, halfSpaceNormal_def, ContinuousLinearEquiv.apply_symm_apply]
    simp
  have hν_orth : ∀ x : EuclideanHalfSpace (n + 1),
      halfSpaceNormal n x ∈
        (LinearMap.range (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 2))
          (halfSpaceInclusion n) x).toLinearMap)ᗮ := by
    intro x
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨u, rfl⟩
    change inner ℝ (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 2)) (halfSpaceInclusion n) x u)
      (halfSpaceNormal n x) = 0
    rw [mfderiv_halfSpaceInclusion, hM, halfSpaceNormal_def, ContinuousLinearEquiv.apply_symm_apply,
      EuclideanSpace.inner_single_right]
    simp only [one_mul, starRingEnd_apply, star_trivial]
    change (halfSpaceLinearIncl n (tangentSpaceCastModel (𝓡∂ (n + 1)) x u)) (Fin.last (n + 1)) = 0
    simp [halfSpaceLinearIncl]
  exact (isFreeBoundaryImmersion_iff_isCapillaryImmersion_pi_div_two
    hν_smooth hν_norm hν_orth).mp hfb

private lemma halfSpace_christoffelMap_eq_zero (m : ℕ)
    (gM : ContMDiffRiemannianMetric (𝓡∂ (m + 1)) 1 (EuclideanSpace ℝ (Fin (m + 1)))
      (fun y : EuclideanHalfSpace (m + 1) ↦ TangentSpace (𝓡∂ (m + 1)) y))
    (hM : ∀ (y : EuclideanHalfSpace (m + 1)) (u v : TangentSpace (𝓡∂ (m + 1)) y),
      gM.inner y u v =
        inner ℝ (tangentSpaceCastModel (𝓡∂ (m + 1)) y u)
          (tangentSpaceCastModel (𝓡∂ (m + 1)) y v))
    (y : EuclideanHalfSpace (m + 1)) (v u : EuclideanSpace ℝ (Fin (m + 1))) :
    let _ : RiemannianBundle
        (fun z : EuclideanHalfSpace (m + 1) ↦ TangentSpace (𝓡∂ (m + 1)) z) :=
      ⟨gM.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (𝓡∂ (m + 1)) 1 (EuclideanSpace ℝ (Fin (m + 1)))
        (fun z : EuclideanHalfSpace (m + 1) ↦ TangentSpace (𝓡∂ (m + 1)) z) :=
      Bundle.instIsContMDiffRiemannianBundle gM
    christoffelMap (Module.finBasis ℝ (EuclideanSpace ℝ (Fin (m + 1))))
      ((leviCivitaConnection (𝓡∂ (m + 1)) (EuclideanHalfSpace (m + 1))).isCovariantDerivativeOn
        (s := (trivializationAt (EuclideanSpace ℝ (Fin (m + 1)))
          (TangentSpace (𝓡∂ (m + 1))) y).baseSet)) y v u = 0 := by
  intro _ _
  have hisomM := isLocalRiemannianIsometry_modelHalfSpace m hM
  let e := trivializationAt (EuclideanSpace ℝ (Fin (m + 1))) (TangentSpace (𝓡∂ (m + 1))) y
  have hsymm : ∀ z w, e.symm z w = (tangentSpaceCastModel (𝓡∂ (m + 1)) z).symm w := fun z w ↦ by
    change (trivializationAt (EuclideanSpace ℝ (Fin (m + 1))) (TangentSpace (𝓡∂ (m + 1))) y).symm
      z w = _
    rw [halfSpace_trivializationAt_eq m y z, TangentBundle.trivializationAt_symm_apply_self]
    rfl
  have hcov_eq := covariantDerivative_symm_apply_symm
    (b := Module.finBasis ℝ (EuclideanSpace ℝ (Fin (m + 1))))
    (cov := leviCivitaConnection (𝓡∂ (m + 1)) (EuclideanHalfSpace (m + 1)))
    (e := e)
    ((leviCivitaConnection (𝓡∂ (m + 1)) (EuclideanHalfSpace (m + 1))).isCovariantDerivativeOn
      (s := e.baseSet))
    (FiberBundle.mem_baseSet_trivializationAt _ _ y) v u
  let Y : Π q : EuclideanSpace ℝ (Fin (m + 1)),
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) q := fun _ ↦ v
  have hconst_field : (fun z : EuclideanHalfSpace (m + 1) ↦ e.symm z v) =
      VectorField.mpullback (𝓡∂ (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (𝓡∂ (m + 1))
        Y := by
    funext z
    symm
    rw [hisomM.mpullback_apply_eq_iff, (hasMFDerivAt_modelHalfSpace m z).mfderiv, hsymm]
    rfl
  have hzero_cov : leviCivitaConnection (𝓡∂ (m + 1)) (EuclideanHalfSpace (m + 1))
      (fun z ↦ e.symm z v) y (e.symm y u) = 0 := by
    apply hisomM.mfderiv_injective y
    rw [map_zero, hconst_field]
    have hY : MDiffAt (T% Y) (y.1) :=
      mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const v)
    rw [hisomM.mfderiv_leviCivitaConnection_mpullback hY]
    apply (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ((𝓡∂ (m + 1)) y)).injective
    rw [map_zero]
    have hlc := leviCivitaConnection_eq_fderiv_model_space (V := Y) (x := (𝓡∂ (m + 1)) y)
      (differentiableAt_const v) u
    dsimp only [Y] at hlc
    rw [fderiv_const_apply, zero_apply] at hlc
    rw [(hasMFDerivAt_modelHalfSpace m y).mfderiv, hsymm]
    exact hlc
  rw [hzero_cov, hsymm] at hcov_eq
  exact (tangentSpaceCastModel (𝓡∂ (m + 1)) y).symm.injective
    (hcov_eq.symm.trans (map_zero _).symm)

private lemma halfSpaceInclusion_curveVelocity_last_eq_zero (n : ℕ)
    (γ : ℝ → EuclideanHalfSpace (n + 1)) (t : ℝ) :
    tangentSpaceCastModel (𝓡∂ (n + 2)) (halfSpaceInclusion n (γ t))
        (curveVelocity (𝓡∂ (n + 2)) (halfSpaceInclusion n ∘ γ) t) (Fin.last (n + 1)) = 0 := by
  set c := halfSpaceInclusion n ∘ γ
  by_cases hmd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (n + 2)) c t
  · have hcomp := (hasMFDerivAt_modelHalfSpace (n + 1) (c t)).comp t hmd.hasMFDerivAt
    let p : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last (n + 1))
    have hproj := p.hasFDerivAt.comp t hcomp.hasFDerivAt
    have h0fun : (p ∘ ((𝓡∂ (n + 2) : EuclideanHalfSpace (n + 2) → EuclideanSpace ℝ (Fin (n + 2))) ∘
        c)) = fun _ : ℝ ↦ (0 : ℝ) := by
      funext s
      change (halfSpaceInclusion n (γ s)).1 (Fin.last (n + 1)) = 0
      simp only [halfSpaceInclusion_val, WithLp.ofLp_toLp, Fin.val_last, lt_self_iff_false,
        ↓reduceDIte]
    rw [h0fun] at hproj
    have heval := DFunLike.congr_fun (hproj.unique (hasFDerivAt_const (0 : ℝ) t)) (1 : ℝ)
    rw [curveVelocity_apply]
    exact heval
  · rw [curveVelocity_apply, mfderiv_zero_of_not_mdifferentiableAt hmd]
    change (tangentSpaceCastModel (𝓡∂ (n + 2)) (c t) 0) (Fin.last (n + 1)) = 0
    simp

private lemma halfSpaceInclusion_acceleration_last_eq_zero (n : ℕ)
    (gM : ContMDiffRiemannianMetric (𝓡∂ (n + 2)) 1 (EuclideanSpace ℝ (Fin (n + 2)))
      (fun y : EuclideanHalfSpace (n + 2) ↦ TangentSpace (𝓡∂ (n + 2)) y))
    (hM : ∀ (y : EuclideanHalfSpace (n + 2)) (u v : TangentSpace (𝓡∂ (n + 2)) y),
      gM.inner y u v =
        inner ℝ (tangentSpaceCastModel (𝓡∂ (n + 2)) y u)
          (tangentSpaceCastModel (𝓡∂ (n + 2)) y v))
    (γ : ℝ → EuclideanHalfSpace (n + 1)) :
    let _ : RiemannianBundle
        (fun y : EuclideanHalfSpace (n + 2) ↦ TangentSpace (𝓡∂ (n + 2)) y) :=
      ⟨gM.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (𝓡∂ (n + 2)) 1 (EuclideanSpace ℝ (Fin (n + 2)))
        (fun y : EuclideanHalfSpace (n + 2) ↦ TangentSpace (𝓡∂ (n + 2)) y) :=
      Bundle.instIsContMDiffRiemannianBundle gM
    tangentSpaceCastModel (𝓡∂ (n + 2)) (halfSpaceInclusion n (γ 0))
        (acceleration (leviCivitaConnection (𝓡∂ (n + 2)) (EuclideanHalfSpace (n + 2)))
          (halfSpaceInclusion n ∘ γ) 0) (Fin.last (n + 1)) = 0 := by
  intro _ _
  set c := halfSpaceInclusion n ∘ γ
  have hsec : sectionCoord ℝ (F := EuclideanSpace ℝ (Fin (n + 2))) c
      (curveVelocity (𝓡∂ (n + 2)) c) (c 0) =
      fun t ↦ tangentSpaceCastModel (𝓡∂ (n + 2)) (c t) (curveVelocity (𝓡∂ (n + 2)) c t) := by
    funext t
    rw [sectionCoord_apply]
    have hmem : c t ∈ (trivializationAt (EuclideanSpace ℝ (Fin (n + 2)))
        (TangentSpace (𝓡∂ (n + 2))) (c 0)).baseSet := by
      rw [halfSpace_trivializationAt_eq (n + 1) (c 0) (c t)]
      exact FiberBundle.mem_baseSet_trivializationAt' (c t)
    rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hmem,
      halfSpace_trivializationAt_eq (n + 1) (c 0) (c t),
      ← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _
        (FiberBundle.mem_baseSet_trivializationAt' (c t)),
      continuousLinearMapAt_trivializationAt_self]
    rfl
  change tangentSpaceCastModel (𝓡∂ (n + 2)) (c 0)
    (acceleration (leviCivitaConnection (𝓡∂ (n + 2)) (EuclideanHalfSpace (n + 2))) c 0)
    (Fin.last (n + 1)) = 0
  rw [acceleration_def, ← alongCurveWithin_univ, alongCurveWithin_apply,
    alongCurveInChartWithin_apply, halfSpace_christoffelMap_eq_zero (n + 1) gM hM, add_zero,
    derivWithin_univ, hsec]
  rw [show (trivializationAt (EuclideanSpace ℝ (Fin (n + 2))) (TangentSpace (𝓡∂ (n + 2)))
      (c 0)).symmL ℝ (c 0)
      (deriv (fun t ↦ tangentSpaceCastModel (𝓡∂ (n + 2)) (c t) (curveVelocity (𝓡∂ (n + 2)) c t))
        0) =
      (tangentSpaceCastModel (𝓡∂ (n + 2)) (c 0)).symm
        (deriv (fun t ↦ tangentSpaceCastModel (𝓡∂ (n + 2)) (c t) (curveVelocity (𝓡∂ (n + 2)) c t))
          0) from by
        rw [symmL_trivializationAt_self]; rfl]
  rw [ContinuousLinearEquiv.apply_symm_apply]
  by_cases hdiff : DifferentiableAt ℝ
      (fun t ↦ tangentSpaceCastModel (𝓡∂ (n + 2)) (c t) (curveVelocity (𝓡∂ (n + 2)) c t)) 0
  · let p : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last (n + 1))
    have hproj : deriv (fun t ↦ p (tangentSpaceCastModel (𝓡∂ (n + 2)) (c t)
        (curveVelocity (𝓡∂ (n + 2)) c t))) 0 =
        p (deriv (fun t ↦ tangentSpaceCastModel (𝓡∂ (n + 2)) (c t)
            (curveVelocity (𝓡∂ (n + 2)) c t)) 0) :=
      (p.hasFDerivAt.comp_hasDerivAt 0 hdiff.hasDerivAt).deriv
    have hconst0 : (fun t ↦ p (tangentSpaceCastModel (𝓡∂ (n + 2)) (c t)
        (curveVelocity (𝓡∂ (n + 2)) c t))) = fun _ ↦ (0 : ℝ) :=
      funext (halfSpaceInclusion_curveVelocity_last_eq_zero n γ)
    rw [hconst0, deriv_const] at hproj
    exact hproj.symm
  · rw [deriv_zero_of_not_differentiableAt hdiff]; rfl

private lemma halfSpaceInclusion_immersionSecondFundamentalFormDiag_eq_zero (n : ℕ)
    (gS : ContMDiffRiemannianMetric (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : EuclideanHalfSpace (n + 1) ↦ TangentSpace (𝓡∂ (n + 1)) x))
    (gM : ContMDiffRiemannianMetric (𝓡∂ (n + 2)) 1 (EuclideanSpace ℝ (Fin (n + 2)))
      (fun y : EuclideanHalfSpace (n + 2) ↦ TangentSpace (𝓡∂ (n + 2)) y))
    (hM : ∀ (y : EuclideanHalfSpace (n + 2)) (u v : TangentSpace (𝓡∂ (n + 2)) y),
      gM.inner y u v =
        inner ℝ (tangentSpaceCastModel (𝓡∂ (n + 2)) y u)
          (tangentSpaceCastModel (𝓡∂ (n + 2)) y v))
    (x : EuclideanHalfSpace (n + 1)) (u : TangentSpace (𝓡∂ (n + 1)) x) :
    let _ : RiemannianBundle
        (fun z : EuclideanHalfSpace (n + 1) ↦ TangentSpace (𝓡∂ (n + 1)) z) :=
      ⟨gS.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
        (fun z : EuclideanHalfSpace (n + 1) ↦ TangentSpace (𝓡∂ (n + 1)) z) :=
      Bundle.instIsContMDiffRiemannianBundle gS
    let _ : RiemannianBundle
        (fun y : EuclideanHalfSpace (n + 2) ↦ TangentSpace (𝓡∂ (n + 2)) y) :=
      ⟨gM.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (𝓡∂ (n + 2)) 1 (EuclideanSpace ℝ (Fin (n + 2)))
        (fun y : EuclideanHalfSpace (n + 2) ↦ TangentSpace (𝓡∂ (n + 2)) y) :=
      Bundle.instIsContMDiffRiemannianBundle gM
    immersionSecondFundamentalFormDiag (𝓡∂ (n + 1)) (𝓡∂ (n + 2))
      (halfSpaceInclusion n) x u = 0 := by
  intro _ _ _ _
  rw [immersionSecondFundamentalFormDiag_def]
  set γ := maximalGeodesic (𝓡∂ (n + 1)) (EuclideanHalfSpace (n + 1)) x u
  have hlast_acc := halfSpaceInclusion_acceleration_last_eq_zero n gM hM γ
  have hacc_mem :
      acceleration (leviCivitaConnection (𝓡∂ (n + 2)) (EuclideanHalfSpace (n + 2)))
        (halfSpaceInclusion n ∘ γ) 0 ∈
      LinearMap.range (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 2))
        (halfSpaceInclusion n) x).toLinearMap := by
    refine ⟨(tangentSpaceCastModel (𝓡∂ (n + 1)) x).symm (WithLp.toLp 2 fun j : Fin (n + 1) ↦
        tangentSpaceCastModel (𝓡∂ (n + 2)) (halfSpaceInclusion n (γ 0))
          (acceleration (leviCivitaConnection (𝓡∂ (n + 2)) (EuclideanHalfSpace (n + 2)))
            (halfSpaceInclusion n ∘ γ) 0) j.castSucc), ?_⟩
    rw [mfderiv_halfSpaceInclusion]
    apply (tangentSpaceCastModel (𝓡∂ (n + 2)) (halfSpaceInclusion n x)).injective
    ext j
    have hcast : ∀ w : TangentSpace (𝓡∂ (n + 2)) (halfSpaceInclusion n (γ 0)),
        tangentSpaceCastModel (𝓡∂ (n + 2)) (halfSpaceInclusion n x) w =
          tangentSpaceCastModel (𝓡∂ (n + 2)) (halfSpaceInclusion n (γ 0)) w := fun _ ↦ rfl
    rw [hcast]
    change (halfSpaceLinearIncl n (WithLp.toLp 2 fun k : Fin (n + 1) ↦
        tangentSpaceCastModel (𝓡∂ (n + 2)) (halfSpaceInclusion n (γ 0))
          (acceleration (leviCivitaConnection (𝓡∂ (n + 2)) (EuclideanHalfSpace (n + 2)))
            (halfSpaceInclusion n ∘ γ) 0) k.castSucc)) j =
      tangentSpaceCastModel (𝓡∂ (n + 2)) (halfSpaceInclusion n (γ 0))
        (acceleration (leviCivitaConnection (𝓡∂ (n + 2)) (EuclideanHalfSpace (n + 2)))
          (halfSpaceInclusion n ∘ γ) 0) j
    by_cases hj : j.val < n + 1
    · simp only [halfSpaceLinearIncl, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        WithLp.ofLp_toLp, hj, ↓reduceDIte]
      have heq_j : (⟨j.val, hj⟩ : Fin (n + 1)).castSucc = j := Fin.ext rfl
      rw [heq_j]
    · have hjlast : j = Fin.last (n + 1) := Fin.ext (by have := j.isLt; simp; omega)
      subst hjlast
      simp only [halfSpaceLinearIncl, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        WithLp.ofLp_toLp, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
      exact hlast_acc.symm
  exact (Submodule.starProjection_apply_eq_zero_iff _).mpr <| by
    rwa [Submodule.orthogonal_orthogonal]

/-- **Positive free-boundary, capillary, and minimal hypersurface witness on flat half-spaces.**
For any flat Euclidean Riemannian metrics on $\mathbb{H}^{n+1}$ and $\mathbb{H}^{n+2}$, the
canonical inclusion `halfSpaceInclusion n` is a free-boundary immersion, a capillary immersion at
contact angle $\pi / 2$ with normal field `halfSpaceNormal n`, and a free-boundary minimal
hypersurface. -/
theorem halfSpaceInclusion_isFreeBoundary_and_minimal (n : ℕ)
    (gS : ContMDiffRiemannianMetric (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : EuclideanHalfSpace (n + 1) ↦ TangentSpace (𝓡∂ (n + 1)) x))
    (gM : ContMDiffRiemannianMetric (𝓡∂ (n + 2)) 1 (EuclideanSpace ℝ (Fin (n + 2)))
      (fun y : EuclideanHalfSpace (n + 2) ↦ TangentSpace (𝓡∂ (n + 2)) y))
    (hS : ∀ (x : EuclideanHalfSpace (n + 1)) (u v : TangentSpace (𝓡∂ (n + 1)) x),
      gS.inner x u v =
        inner ℝ (tangentSpaceCastModel (𝓡∂ (n + 1)) x u)
          (tangentSpaceCastModel (𝓡∂ (n + 1)) x v))
    (hM : ∀ (y : EuclideanHalfSpace (n + 2)) (u v : TangentSpace (𝓡∂ (n + 2)) y),
      gM.inner y u v =
        inner ℝ (tangentSpaceCastModel (𝓡∂ (n + 2)) y u)
          (tangentSpaceCastModel (𝓡∂ (n + 2)) y v)) :
    let _ : RiemannianBundle
        (fun x : EuclideanHalfSpace (n + 1) ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      ⟨gS.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : EuclideanHalfSpace (n + 1) ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      Bundle.instIsContMDiffRiemannianBundle gS
    let _ : RiemannianBundle
        (fun y : EuclideanHalfSpace (n + 2) ↦ TangentSpace (𝓡∂ (n + 2)) y) :=
      ⟨gM.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (𝓡∂ (n + 2)) 1 (EuclideanSpace ℝ (Fin (n + 2)))
        (fun y : EuclideanHalfSpace (n + 2) ↦ TangentSpace (𝓡∂ (n + 2)) y) :=
      Bundle.instIsContMDiffRiemannianBundle gM
    IsFreeBoundaryImmersion (k := n) (n := n + 1) (halfSpaceInclusion n) ∧
      IsCapillaryImmersion (k := n) (n := n + 1) (halfSpaceInclusion n)
        (halfSpaceNormal n) (Real.pi / 2) ∧
      IsFreeBoundaryMinimalHypersurface (n := n) (halfSpaceInclusion n) := by
  intro _ _ _ _
  have hfb := halfSpaceInclusion_isFreeBoundary n hS hM
  have hcap := halfSpaceInclusion_isCapillary n hS hM
  refine ⟨hfb, hcap, hfb, fun x _ ↦ ?_⟩
  rw [immersionMeanCurvature_def]
  exact Finset.sum_eq_zero fun i _ ↦
    halfSpaceInclusion_immersionSecondFundamentalFormDiag_eq_zero n gS gM hM x _

/-- **Unconditional non-vacuity witness for free-boundary, capillary, and minimal hypersurfaces.**
For every `n : ℕ`, equipping $\mathbb{H}^{n+1}$ and $\mathbb{H}^{n+2}$ with their canonical flat
Euclidean metrics makes `halfSpaceInclusion n` simultaneously a free-boundary immersion, a
capillary immersion at contact angle $\pi / 2$, and a free-boundary minimal hypersurface. -/
theorem exists_freeBoundaryMinimalHypersurface_halfSpace (n : ℕ) :
    ∃ (_ : RiemannianBundle
        (fun x : EuclideanHalfSpace (n + 1) ↦ TangentSpace (𝓡∂ (n + 1)) x))
      (_ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : EuclideanHalfSpace (n + 1) ↦ TangentSpace (𝓡∂ (n + 1)) x))
      (_ : RiemannianBundle
        (fun y : EuclideanHalfSpace (n + 2) ↦ TangentSpace (𝓡∂ (n + 2)) y))
      (_ : IsContMDiffRiemannianBundle (𝓡∂ (n + 2)) 1 (EuclideanSpace ℝ (Fin (n + 2)))
        (fun y : EuclideanHalfSpace (n + 2) ↦ TangentSpace (𝓡∂ (n + 2)) y)),
      IsFreeBoundaryImmersion (k := n) (n := n + 1) (halfSpaceInclusion n) ∧
        IsCapillaryImmersion (k := n) (n := n + 1) (halfSpaceInclusion n)
          (halfSpaceNormal n) (Real.pi / 2) ∧
        IsFreeBoundaryMinimalHypersurface (n := n) (halfSpaceInclusion n) := by
  exact ⟨⟨(flatHalfSpaceMetric n ∞ (by simp)).toRiemannianMetric⟩,
    Bundle.instIsContMDiffRiemannianBundle (flatHalfSpaceMetric n ∞ (by simp)),
    ⟨(flatHalfSpaceMetric (n + 1) 1 (by simp)).toRiemannianMetric⟩,
    Bundle.instIsContMDiffRiemannianBundle (flatHalfSpaceMetric (n + 1) 1 (by simp)),
    halfSpaceInclusion_isFreeBoundary_and_minimal n (flatHalfSpaceMetric n ∞ (by simp))
      (flatHalfSpaceMetric (n + 1) 1 (by simp))
      (fun x u v ↦ flatHalfSpaceMetric_inner n ∞ (by simp) x u v)
      (fun y u v ↦ flatHalfSpaceMetric_inner (n + 1) 1 (by simp) y u v)⟩

end HalfSpaceWitnesses

end FreeBoundaryAndCapillary

end PaperLib.CurvatureFlows

end
