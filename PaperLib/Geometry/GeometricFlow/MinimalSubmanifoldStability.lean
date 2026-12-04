module

public import PaperLib.Geometry.GeometricFlow.MinimalCMCSubmanifolds
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Positivity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Stability, Jacobi Operator, and Morse Index for Minimal Hypersurfaces

Theory under standard Lean axioms of the second variation of area, scalar Jacobi stability
operator, Morse index, positive-Ricci instability, and concrete stability/instability witnesses
for two-sided minimal hypersurfaces.

## Main declarations

* `PaperLib.Geometry.GeometricFlow.jacobiPotential`,
  `PaperLib.Geometry.GeometricFlow.hypersurfaceJacobiOp`,
  `PaperLib.Geometry.GeometricFlow.minimalIndexForm`,
  `PaperLib.Geometry.GeometricFlow.minimalIndexBilinForm`: Jacobi potential
  $|A|^2 + \mathrm{Ric}_M(\nu, \nu)$, scalar Jacobi stability operator $L = -\Delta_N - q$,
  second-variation quadratic index form $Q(u)$, polarized bilinear index form $B(u, v)$, and
  Green's integration-by-parts identity $Q(u) = \int_N u\,L u\,dV_N$.
* `PaperLib.Geometry.GeometricFlow.IsTwoSidedMinimalHypersurface`,
  `PaperLib.Geometry.GeometricFlow.IsStableMinimalHypersurface`,
  `PaperLib.Geometry.GeometricFlow.IsUnstableMinimalHypersurface`,
  `PaperLib.Geometry.GeometricFlow.minimalMorseIndex`: two-sided minimal hypersurface immersions
  in codimension one with unit normal field, stability, instability, Morse index (`ℕ∞`),
  non-unit-normal anti-degeneracy lemmas, equivalence
  `IsStableMinimalHypersurface ↔ minimalMorseIndex = 0`, positivity of the Morse index from a
  negative variation, and the positive-Ricci / positive-potential instability criterion on compact
  boundaryless hypersurfaces.
* `PaperLib.Geometry.GeometricFlow.hyperplaneInclusion`,
  `PaperLib.Geometry.GeometricFlow.hyperplaneNormal`,
  `PaperLib.Geometry.GeometricFlow.isStableMinimalHypersurface_hyperplaneInclusion`,
  `PaperLib.Geometry.GeometricFlow.equatorialSphereInclusion`,
  `PaperLib.Geometry.GeometricFlow.equatorialSphereNormal`,
  `PaperLib.Geometry.GeometricFlow.isTotallyGeodesicImmersion_equatorialSphereInclusion`,
  `PaperLib.Geometry.GeometricFlow.isUnstableMinimalHypersurface_equatorialSphereInclusion`:
  non-degenerate Euclidean hyperplane stability and equatorial sphere instability witnesses.

## References

* J. Simons, *Minimal varieties in Riemannian manifolds*, Ann. of Math. (2) **88** (1968),
  62–105.
* D. Fischer-Colbrie and R. Schoen, *The structure of complete stable minimal surfaces in
  3-manifolds of non-negative scalar curvature*, Comm. Pure Appl. Math. **33** (1980), 199–211.
* T. H. Colding and W. P. Minicozzi II, *A Course in Minimal Surfaces*, Grad. Stud. Math. **121**,
  Amer. Math. Soc., Providence, RI, 2011.
-/

open Bundle CovariantDerivative FiberBundle Function Manifold MeasureTheory Module
open PaperLib.Geometry.MinimalSurface
  PaperLib.CurvatureFlows PaperLib.Geometry.Riemannian Set TauCeti TauCeti.Manifold
open scoped Bundle ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace PaperLib.Geometry.GeometricFlow

/-! ### 1. Second Variation, Jacobi Stability Operator, and Morse Index -/

section SecondVariation

public section

variable {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] (I_N : ModelWithCorners ℝ E_N H_N)
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  [RiemannianBundle (fun x : N ↦ TangentSpace I_N x)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun x : N ↦ TangentSpace I_N x)]
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [T2Space M] [IsManifold I_M ∞ M]
  [RiemannianBundle (fun y : M ↦ TangentSpace I_M y)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun y : M ↦ TangentSpace I_M y)]

/-- The **Jacobi stability potential**
$q_{f,\nu}(x) = |\mathrm{II}_f(x)|^2 + \mathrm{Ric}_M(\nu(x), \nu(x))$
along a map `f : N → M` with normal field `ν`. -/
def jacobiPotential (f : N → M) (ν : ∀ x : N, TangentSpace I_M (f x)) (x : N) : ℝ :=
  secondFundamentalFormNormSq I_N I_M f x +
    (leviCivitaConnection I_M M).ricciTensor (f x) (ν x) (ν x)

theorem jacobiPotential_def (f : N → M) (ν : ∀ x : N, TangentSpace I_M (f x)) :
    jacobiPotential I_N I_M f ν = fun x ↦
      secondFundamentalFormNormSq I_N I_M f x +
        (leviCivitaConnection I_M M).ricciTensor (f x) (ν x) (ν x) := by rfl

@[simp, grind =]
theorem jacobiPotential_apply (f : N → M) (ν : ∀ x : N, TangentSpace I_M (f x)) (x : N) :
    jacobiPotential I_N I_M f ν x =
      secondFundamentalFormNormSq I_N I_M f x +
        (leviCivitaConnection I_M M).ricciTensor (f x) (ν x) (ν x) := by rfl

/-- Negating the normal field leaves the Jacobi potential invariant. -/
theorem jacobiPotential_neg_normal (f : N → M) (ν : ∀ x : N, TangentSpace I_M (f x)) (x : N) :
    jacobiPotential I_N I_M f (fun y ↦ -ν y) x = jacobiPotential I_N I_M f ν x := by
  simp only [jacobiPotential_apply, map_neg, LinearMap.neg_apply, neg_neg]

/-- On a totally geodesic immersion, the Jacobi potential reduces to the ambient normal Ricci
curvature $\mathrm{Ric}_M(\nu(x), \nu(x))$. -/
theorem jacobiPotential_of_isTotallyGeodesicImmersion [I_N.Boundaryless] [T2Space N]
    {f : N → M} (hf : PaperLib.Geometry.Riemannian.IsTotallyGeodesicImmersion I_N I_M f)
    (ν : ∀ x : N, TangentSpace I_M (f x)) (x : N) :
    jacobiPotential I_N I_M f ν x =
      (leviCivitaConnection I_M M).ricciTensor (f x) (ν x) (ν x) := by
  rw [jacobiPotential_apply,
    (secondFundamentalFormNormSq_eq_zero_iff I_N I_M
      hf.isIsometricImmersion.contMDiff.contMDiffAt).mpr (hf.secondFundamentalForm_eq_zero x),
    zero_add]

/-- Nonnegative normal Ricci curvature implies a nonnegative Jacobi potential. -/
theorem jacobiPotential_nonneg_of_ricci_nonneg {f : N → M}
    {ν : ∀ x : N, TangentSpace I_M (f x)} {x : N}
    (hric : 0 ≤ (leviCivitaConnection I_M M).ricciTensor (f x) (ν x) (ν x)) :
    0 ≤ jacobiPotential I_N I_M f ν x :=
  add_nonneg (secondFundamentalFormNormSq_nonneg I_N I_M f x) hric

/-- Strictly positive normal Ricci curvature implies a strictly positive Jacobi potential. -/
theorem jacobiPotential_pos_of_ricci_pos {f : N → M}
    {ν : ∀ x : N, TangentSpace I_M (f x)} {x : N}
    (hric : 0 < (leviCivitaConnection I_M M).ricciTensor (f x) (ν x) (ν x)) :
    0 < jacobiPotential I_N I_M f ν x :=
  add_pos_of_nonneg_of_pos (secondFundamentalFormNormSq_nonneg I_N I_M f x) hric

/-- The scalar **Jacobi stability operator**
$(L_{f,\nu} u)(x) = -\Delta_N u(x) - q_{f,\nu}(x)\,u(x)$
for normal variations $u\,\nu$ of a two-sided minimal hypersurface. -/
def hypersurfaceJacobiOp (f : N → M) (ν : ∀ x : N, TangentSpace I_M (f x))
    (u : N → ℝ) (x : N) : ℝ :=
  -laplaceBeltrami I_N u x - jacobiPotential I_N I_M f ν x * u x

theorem hypersurfaceJacobiOp_def (f : N → M) (ν : ∀ x : N, TangentSpace I_M (f x)) (u : N → ℝ) :
    hypersurfaceJacobiOp I_N I_M f ν u = fun x ↦
      -laplaceBeltrami I_N u x - jacobiPotential I_N I_M f ν x * u x := by rfl

@[simp, grind =]
theorem hypersurfaceJacobiOp_apply (f : N → M) (ν : ∀ x : N, TangentSpace I_M (f x))
    (u : N → ℝ) (x : N) :
    hypersurfaceJacobiOp I_N I_M f ν u x =
      -laplaceBeltrami I_N u x - jacobiPotential I_N I_M f ν x * u x := by rfl

/-- Negating the normal field leaves the scalar Jacobi operator invariant. -/
theorem hypersurfaceJacobiOp_neg_normal (f : N → M) (ν : ∀ x : N, TangentSpace I_M (f x))
    (u : N → ℝ) (x : N) :
    hypersurfaceJacobiOp I_N I_M f (fun y ↦ -ν y) u x =
      hypersurfaceJacobiOp I_N I_M f ν u x := by
  simp only [hypersurfaceJacobiOp_apply, jacobiPotential_neg_normal]

/-- The scalar Jacobi operator vanishes on the zero function. -/
theorem hypersurfaceJacobiOp_zero (f : N → M)
    (ν : ∀ x : N, TangentSpace I_M (f x)) (x : N) :
    hypersurfaceJacobiOp I_N I_M f ν 0 x = 0 := by
  simp [hypersurfaceJacobiOp_apply, laplaceBeltrami_zero]

/-- On a constant function `c`, `L(c) = -q * c`. -/
theorem hypersurfaceJacobiOp_const (f : N → M)
    (ν : ∀ x : N, TangentSpace I_M (f x)) (c : ℝ) (x : N) :
    hypersurfaceJacobiOp I_N I_M f ν (fun _ ↦ c) x = -jacobiPotential I_N I_M f ν x * c := by
  rw [hypersurfaceJacobiOp_apply, laplaceBeltrami_const]
  ring

/-- Additivity of the scalar Jacobi operator on $C^2$ functions. -/
theorem hypersurfaceJacobiOp_add (f : N → M)
    (ν : ∀ x : N, TangentSpace I_M (f x)) {u v : N → ℝ}
    (hu : ContMDiff I_N 𝓘(ℝ) 2 u) (hv : ContMDiff I_N 𝓘(ℝ) 2 v) (x : N) :
    hypersurfaceJacobiOp I_N I_M f ν (u + v) x =
      hypersurfaceJacobiOp I_N I_M f ν u x + hypersurfaceJacobiOp I_N I_M f ν v x := by
  simp only [hypersurfaceJacobiOp_apply, Pi.add_apply, laplaceBeltrami_add I_N hu hv]
  ring

/-- Scalar homogeneity of the scalar Jacobi operator on $C^2$ functions. -/
theorem hypersurfaceJacobiOp_smul (f : N → M)
    (ν : ∀ x : N, TangentSpace I_M (f x)) (c : ℝ) {u : N → ℝ}
    (hu : ContMDiff I_N 𝓘(ℝ) 2 u) (x : N) :
    hypersurfaceJacobiOp I_N I_M f ν (c • u) x = c * hypersurfaceJacobiOp I_N I_M f ν u x := by
  simp only [hypersurfaceJacobiOp_apply, Pi.smul_apply, smul_eq_mul, laplaceBeltrami_smul I_N c hu]
  ring

/-- Negation equivariance of the scalar Jacobi operator on $C^2$ functions. -/
theorem hypersurfaceJacobiOp_neg (f : N → M)
    (ν : ∀ x : N, TangentSpace I_M (f x)) {u : N → ℝ}
    (hu : ContMDiff I_N 𝓘(ℝ) 2 u) (x : N) :
    hypersurfaceJacobiOp I_N I_M f ν (-u) x = -hypersurfaceJacobiOp I_N I_M f ν u x := by
  simp only [hypersurfaceJacobiOp_apply, Pi.neg_apply, laplaceBeltrami_neg I_N hu]
  ring

/-- Subtractivity of the scalar Jacobi operator on $C^2$ functions. -/
theorem hypersurfaceJacobiOp_sub (f : N → M)
    (ν : ∀ x : N, TangentSpace I_M (f x)) {u v : N → ℝ}
    (hu : ContMDiff I_N 𝓘(ℝ) 2 u) (hv : ContMDiff I_N 𝓘(ℝ) 2 v) (x : N) :
    hypersurfaceJacobiOp I_N I_M f ν (u - v) x =
      hypersurfaceJacobiOp I_N I_M f ν u x - hypersurfaceJacobiOp I_N I_M f ν v x := by
  simp only [hypersurfaceJacobiOp_apply, Pi.sub_apply, laplaceBeltrami_sub I_N hu hv]
  ring

omit [T2Space M] in
/-- A pair `(f, ν)` is a **two-sided minimal hypersurface** if `f : N → M` is a minimal isometric
immersion of codimension one (`dim M = dim N + 1`) and `ν` is an everywhere unit normal vector
field along `f`. -/
def IsTwoSidedMinimalHypersurface (f : N → M) (ν : ∀ x : N, TangentSpace I_M (f x)) : Prop :=
  IsMinimalImmersion (I_N := I_N) (I_M := I_M) f ∧
    Module.finrank ℝ E_M = Module.finrank ℝ E_N + 1 ∧
    (∀ x : N, ‖ν x‖ = 1) ∧
    (∀ x : N, ν x ∈ (LinearMap.range (mfderiv I_N I_M f x).toLinearMap)ᗮ)

omit [T2Space M] in
@[grind =]
theorem isTwoSidedMinimalHypersurface_iff {f : N → M} {ν : ∀ x : N, TangentSpace I_M (f x)} :
    IsTwoSidedMinimalHypersurface I_N I_M f ν ↔
      IsMinimalImmersion (I_N := I_N) (I_M := I_M) f ∧
        Module.finrank ℝ E_M = Module.finrank ℝ E_N + 1 ∧
        (∀ x : N, ‖ν x‖ = 1) ∧
        (∀ x : N, ν x ∈ (LinearMap.range (mfderiv I_N I_M f x).toLinearMap)ᗮ) :=
  Iff.rfl

omit [T2Space M] in
theorem IsTwoSidedMinimalHypersurface.isMinimalImmersion {f : N → M}
    {ν : ∀ x : N, TangentSpace I_M (f x)} (h : IsTwoSidedMinimalHypersurface I_N I_M f ν) :
    IsMinimalImmersion (I_N := I_N) (I_M := I_M) f := h.1

omit [T2Space M] in
theorem IsTwoSidedMinimalHypersurface.norm_eq_one {f : N → M}
    {ν : ∀ x : N, TangentSpace I_M (f x)} (h : IsTwoSidedMinimalHypersurface I_N I_M f ν)
    (x : N) : ‖ν x‖ = 1 := h.2.2.1 x

omit [T2Space M] in
theorem IsTwoSidedMinimalHypersurface.mem_orthogonal_range {f : N → M}
    {ν : ∀ x : N, TangentSpace I_M (f x)} (h : IsTwoSidedMinimalHypersurface I_N I_M f ν)
    (x : N) : ν x ∈ (LinearMap.range (mfderiv I_N I_M f x).toLinearMap)ᗮ := h.2.2.2 x

omit [T2Space M] in
/-- A normal vector field failing unit norm at some point cannot define a two-sided minimal
hypersurface. -/
theorem not_isTwoSidedMinimalHypersurface_of_norm_ne_one {f : N → M}
    {ν : ∀ x : N, TangentSpace I_M (f x)} {x : N} (hν : ‖ν x‖ ≠ 1) :
    ¬IsTwoSidedMinimalHypersurface I_N I_M f ν :=
  fun h ↦ hν (IsTwoSidedMinimalHypersurface.norm_eq_one I_N I_M h x)

variable [LindelofSpace N] [MeasurableSpace N] [BorelSpace N]
  [IsContinuousRiemannianBundle E_N (fun x : N ↦ TangentSpace I_N x)]

/-- The **second-variation index quadratic form**
$Q_{f,\nu}(u) = \int_N \bigl(\|\nabla_N u\|^2 - q_{f,\nu}\,u^2\bigr)\,dV_N$
for a normal variation $u\,\nu$. -/
def minimalIndexForm (f : N → M) (ν : ∀ x : N, TangentSpace I_M (f x)) (u : N → ℝ) : ℝ :=
  ∫ x, (‖mgradient I_N u x‖ ^ 2 - jacobiPotential I_N I_M f ν x * u x ^ 2)
    ∂riemannianVolume I_N N

theorem minimalIndexForm_def (f : N → M) (ν : ∀ x : N, TangentSpace I_M (f x)) :
    minimalIndexForm I_N I_M f ν = fun u ↦
      ∫ x, (‖mgradient I_N u x‖ ^ 2 - jacobiPotential I_N I_M f ν x * u x ^ 2)
        ∂riemannianVolume I_N N := by rfl

@[simp, grind =]
theorem minimalIndexForm_apply (f : N → M) (ν : ∀ x : N, TangentSpace I_M (f x)) (u : N → ℝ) :
    minimalIndexForm I_N I_M f ν u =
      ∫ x, (‖mgradient I_N u x‖ ^ 2 - jacobiPotential I_N I_M f ν x * u x ^ 2)
        ∂riemannianVolume I_N N := by rfl

/-- The polarized **bilinear second-variation index form**
$B_{f,\nu}(u, v) = \int_N \bigl(\langle \nabla_N u, \nabla_N v \rangle -
q_{f,\nu}\,u\,v\bigr)\,dV_N$. -/
def minimalIndexBilinForm (f : N → M) (ν : ∀ x : N, TangentSpace I_M (f x))
    (u v : N → ℝ) : ℝ :=
  ∫ x, (inner ℝ (mgradient I_N u x) (mgradient I_N v x) -
    jacobiPotential I_N I_M f ν x * (u x * v x)) ∂riemannianVolume I_N N

theorem minimalIndexBilinForm_def (f : N → M) (ν : ∀ x : N, TangentSpace I_M (f x)) :
    minimalIndexBilinForm I_N I_M f ν = fun u v ↦
      ∫ x, (inner ℝ (mgradient I_N u x) (mgradient I_N v x) -
        jacobiPotential I_N I_M f ν x * (u x * v x)) ∂riemannianVolume I_N N := by rfl

@[simp, grind =]
theorem minimalIndexBilinForm_apply (f : N → M) (ν : ∀ x : N, TangentSpace I_M (f x))
    (u v : N → ℝ) :
    minimalIndexBilinForm I_N I_M f ν u v =
      ∫ x, (inner ℝ (mgradient I_N u x) (mgradient I_N v x) -
        jacobiPotential I_N I_M f ν x * (u x * v x)) ∂riemannianVolume I_N N := by rfl

/-- The diagonal of `minimalIndexBilinForm` recovers `minimalIndexForm`. -/
theorem minimalIndexBilinForm_self (f : N → M) (ν : ∀ x : N, TangentSpace I_M (f x))
    (u : N → ℝ) :
    minimalIndexBilinForm I_N I_M f ν u u = minimalIndexForm I_N I_M f ν u := by
  simp only [minimalIndexBilinForm_apply, minimalIndexForm_apply, real_inner_self_eq_norm_sq, sq]

/-- Symmetry of the polarized bilinear index form. -/
theorem minimalIndexBilinForm_symm (f : N → M) (ν : ∀ x : N, TangentSpace I_M (f x))
    (u v : N → ℝ) :
    minimalIndexBilinForm I_N I_M f ν u v = minimalIndexBilinForm I_N I_M f ν v u := by
  simp only [minimalIndexBilinForm_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [real_inner_comm, mul_comm (u x)]

/-- Negating the normal field leaves the index quadratic form invariant. -/
theorem minimalIndexForm_neg_normal (f : N → M) (ν : ∀ x : N, TangentSpace I_M (f x))
    (u : N → ℝ) :
    minimalIndexForm I_N I_M f (fun y ↦ -ν y) u = minimalIndexForm I_N I_M f ν u := by
  simp only [minimalIndexForm_apply, jacobiPotential_neg_normal]

/-- The index quadratic form vanishes on the zero function. -/
theorem minimalIndexForm_zero (f : N → M) (ν : ∀ x : N, TangentSpace I_M (f x)) :
    minimalIndexForm I_N I_M f ν 0 = 0 := by
  have h0 : mgradient I_N (0 : N → ℝ) = 0 := mgradient_const (I := I_N) 0
  simp [minimalIndexForm_apply, h0]

/-- Quadratic homogeneity of the index form: $Q(c\,u) = c^2 Q(u)$. -/
theorem minimalIndexForm_smul (f : N → M) (ν : ∀ x : N, TangentSpace I_M (f x))
    (c : ℝ) (u : N → ℝ) :
    minimalIndexForm I_N I_M f ν (c • u) = c ^ 2 * minimalIndexForm I_N I_M f ν u := by
  simp only [minimalIndexForm_apply, mgradient_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  ring

/-- Evenness of the index form: $Q(-u) = Q(u)$. -/
theorem minimalIndexForm_neg (f : N → M) (ν : ∀ x : N, TangentSpace I_M (f x)) (u : N → ℝ) :
    minimalIndexForm I_N I_M f ν (-u) = minimalIndexForm I_N I_M f ν u := by
  have hneg : (-u : N → ℝ) = (-1 : ℝ) • u := by ext x; simp
  rw [hneg, minimalIndexForm_smul]
  norm_num

/-- On a constant test function `c`, the index form evaluates to
$-c^2 \int_N q_{f,\nu}\,dV_N$. -/
theorem minimalIndexForm_const (f : N → M) (ν : ∀ x : N, TangentSpace I_M (f x)) (c : ℝ) :
    minimalIndexForm I_N I_M f ν (fun _ ↦ c) =
      -(c ^ 2) * ∫ x, jacobiPotential I_N I_M f ν x ∂riemannianVolume I_N N := by
  simp only [minimalIndexForm_apply, mgradient_const, Pi.zero_apply, norm_zero,
    zero_pow two_ne_zero, zero_sub, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  ring

/-- On the constant function `1`, $Q(1) = -\int_N q_{f,\nu}\,dV_N$. -/
theorem minimalIndexForm_const_one (f : N → M) (ν : ∀ x : N, TangentSpace I_M (f x)) :
    minimalIndexForm I_N I_M f ν (fun _ ↦ 1) =
      -∫ x, jacobiPotential I_N I_M f ν x ∂riemannianVolume I_N N := by
  simpa using minimalIndexForm_const I_N I_M f ν 1

/-- If the Jacobi potential is everywhere nonpositive, then `minimalIndexForm` is nonnegative on
every test function. -/
theorem minimalIndexForm_nonneg_of_jacobiPotential_nonpos {f : N → M}
    {ν : ∀ x : N, TangentSpace I_M (f x)}
    (hq : ∀ x : N, jacobiPotential I_N I_M f ν x ≤ 0) (u : N → ℝ) :
    0 ≤ minimalIndexForm I_N I_M f ν u := by
  rw [minimalIndexForm_apply]
  refine integral_nonneg fun x ↦ ?_
  have h1 : 0 ≤ ‖mgradient I_N u x‖ ^ 2 := sq_nonneg _
  have h2 : jacobiPotential I_N I_M f ν x * u x ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (hq x) (sq_nonneg _)
  exact sub_nonneg.mpr (h2.trans h1)

/-- Polarization identity for the index form on differentiable test functions with integrable
energy densities. -/
theorem minimalIndexForm_add {f : N → M} {ν : ∀ x : N, TangentSpace I_M (f x)} {u v : N → ℝ}
    (hu : MDifferentiable I_N 𝓘(ℝ) u) (hv : MDifferentiable I_N 𝓘(ℝ) v)
    (hIuu : Integrable (fun x ↦ ‖mgradient I_N u x‖ ^ 2 - jacobiPotential I_N I_M f ν x * u x ^ 2)
      (riemannianVolume I_N N))
    (hIuv : Integrable (fun x ↦ inner ℝ (mgradient I_N u x) (mgradient I_N v x) -
      jacobiPotential I_N I_M f ν x * (u x * v x)) (riemannianVolume I_N N))
    (hIvv : Integrable (fun x ↦ ‖mgradient I_N v x‖ ^ 2 - jacobiPotential I_N I_M f ν x * v x ^ 2)
      (riemannianVolume I_N N)) :
    minimalIndexForm I_N I_M f ν (u + v) =
      minimalIndexForm I_N I_M f ν u + 2 * minimalIndexBilinForm I_N I_M f ν u v +
        minimalIndexForm I_N I_M f ν v := by
  let g₁ : N → ℝ := fun x ↦ ‖mgradient I_N u x‖ ^ 2 - jacobiPotential I_N I_M f ν x * u x ^ 2
  let g₂ : N → ℝ := fun x ↦
    inner ℝ (mgradient I_N u x) (mgradient I_N v x) - jacobiPotential I_N I_M f ν x * (u x * v x)
  let g₃ : N → ℝ := fun x ↦ ‖mgradient I_N v x‖ ^ 2 - jacobiPotential I_N I_M f ν x * v x ^ 2
  have hpt (x : N) :
      ‖mgradient I_N (u + v) x‖ ^ 2 - jacobiPotential I_N I_M f ν x * (u + v) x ^ 2 =
        g₁ x + (2 * g₂ x + g₃ x) := by
    dsimp only [g₁, g₂, g₃]
    rw [mgradient_add hu hv, Pi.add_apply, Pi.add_apply, norm_add_sq_real]
    ring
  have hadd₁ := integral_add hIuu ((hIuv.const_mul 2).add hIvv)
  have hadd₂ := integral_add (hIuv.const_mul 2) hIvv
  rw [minimalIndexForm_apply, integral_congr_ae (Filter.Eventually.of_forall hpt)]
  calc ∫ x, (g₁ x + (2 * g₂ x + g₃ x)) ∂riemannianVolume I_N N
      = ∫ x, g₁ x ∂riemannianVolume I_N N +
          ∫ x, (2 * g₂ x + g₃ x) ∂riemannianVolume I_N N := hadd₁
    _ = ∫ x, g₁ x ∂riemannianVolume I_N N +
          (∫ x, 2 * g₂ x ∂riemannianVolume I_N N + ∫ x, g₃ x ∂riemannianVolume I_N N) := by
            rw [hadd₂]
    _ = minimalIndexForm I_N I_M f ν u + 2 * minimalIndexBilinForm I_N I_M f ν u v +
          minimalIndexForm I_N I_M f ν v := by
            rw [integral_const_mul]
            simp only [g₁, g₂, g₃, minimalIndexForm_apply, minimalIndexBilinForm_apply]
            ring

/-- **Integration-by-parts identity** for the polarized bilinear index form on a boundaryless
manifold:
$B_{f,\nu}(u, v) = \int_N u\,L_{f,\nu} v\,dV_N$
for compactly supported $C^1$ `u` and $C^2$ `v` whenever $q_{f,\nu}\,u\,v$ is integrable. -/
theorem minimalIndexBilinForm_eq_integral_mul_hypersurfaceJacobiOp [I_N.Boundaryless]
    [T2Space N] [SigmaCompactSpace N] {f : N → M}
    {ν : ∀ x : N, TangentSpace I_M (f x)} {u v : N → ℝ} (hu : ContMDiff I_N 𝓘(ℝ) 1 u)
    (huc : HasCompactSupport u) (hv : ContMDiff I_N 𝓘(ℝ) 2 v)
    (hquv : Integrable (fun x ↦ jacobiPotential I_N I_M f ν x * (u x * v x))
      (riemannianVolume I_N N)) :
    minimalIndexBilinForm I_N I_M f ν u v =
      ∫ x, u x * hypersurfaceJacobiOp I_N I_M f ν v x ∂riemannianVolume I_N N := by
  have : IsManifold I_N (0 + 1) N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I_N 2 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I_N 1 E_N (fun x : N ↦ TangentSpace I_N x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hgu_cont : Continuous (fun x ↦ TotalSpace.mk' E_N (E := TangentSpace I_N) x
      (mgradient I_N u x)) :=
    (contMDiff_mgradient (I := I_N) (n := 0) (by simpa using hu)).continuous
  have hgv_cont : Continuous (fun x ↦ TotalSpace.mk' E_N (E := TangentSpace I_N) x
      (mgradient I_N v x)) :=
    (contMDiff_mgradient (I := I_N) (n := 0)
      (by simpa using hv.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2))).continuous
  have hinner_cont : Continuous (fun x ↦ inner ℝ (mgradient I_N u x) (mgradient I_N v x)) :=
    Continuous.inner_bundle hgu_cont hgv_cont
  have hinner_cs : HasCompactSupport (fun x ↦ inner ℝ (mgradient I_N u x) (mgradient I_N v x)) := by
    refine (huc.mgradient I_N).of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
    intro y hy
    simp only [Function.mem_support, ne_eq] at hy ⊢
    intro h0
    have h0' : mgradient I_N u y = (0 : TangentSpace I_N y) := h0
    exact hy (by rw [h0', inner_zero_left])
  have hint_inner : Integrable (fun x ↦ inner ℝ (mgradient I_N u x) (mgradient I_N v x))
      (riemannianVolume I_N N) :=
    hinner_cont.integrable_of_hasCompactSupport hinner_cs
  have hlap_cont : Continuous (laplaceBeltrami I_N v) := continuous_laplaceBeltrami hv
  have hint_lap : Integrable (fun x ↦ -(u x * laplaceBeltrami I_N v x))
      (riemannianVolume I_N N) :=
    ((hu.continuous.mul hlap_cont).neg).integrable_of_hasCompactSupport (huc.mul_right.neg)
  have hibp := integral_mul_laplaceBeltrami hu huc hv
  have hsplit : ∫ x, u x * hypersurfaceJacobiOp I_N I_M f ν v x ∂riemannianVolume I_N N =
      ∫ x, -(u x * laplaceBeltrami I_N v x) ∂riemannianVolume I_N N -
        ∫ x, jacobiPotential I_N I_M f ν x * (u x * v x) ∂riemannianVolume I_N N := by
    rw [← integral_sub hint_lap hquv]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [hypersurfaceJacobiOp_apply]
    ring
  rw [minimalIndexBilinForm_apply, integral_sub hint_inner hquv, hsplit, integral_neg, hibp,
    neg_neg]

/-- **Integration-by-parts identity** for the index quadratic form on a boundaryless manifold:
$Q_{f,\nu}(u) = \int_N u\,L_{f,\nu} u\,dV_N$. -/
theorem minimalIndexForm_eq_integral_mul_hypersurfaceJacobiOp [I_N.Boundaryless]
    [T2Space N] [SigmaCompactSpace N] {f : N → M}
    {ν : ∀ x : N, TangentSpace I_M (f x)} {u : N → ℝ} (hu : ContMDiff I_N 𝓘(ℝ) 2 u)
    (huc : HasCompactSupport u)
    (hqu : Integrable (fun x ↦ jacobiPotential I_N I_M f ν x * u x ^ 2)
      (riemannianVolume I_N N)) :
    minimalIndexForm I_N I_M f ν u =
      ∫ x, u x * hypersurfaceJacobiOp I_N I_M f ν u x ∂riemannianVolume I_N N := by
  rw [← minimalIndexBilinForm_self]
  exact minimalIndexBilinForm_eq_integral_mul_hypersurfaceJacobiOp I_N I_M
    (hu.of_le (by norm_num)) huc hu (by simpa only [sq] using hqu)

/-- On a compact boundaryless manifold with continuous Jacobi potential, integration by parts holds
for every $C^2$ variation `u` without separate compact-support or integrability hypotheses. -/
theorem minimalIndexForm_eq_integral_mul_hypersurfaceJacobiOp_of_compact [I_N.Boundaryless]
    [T2Space N] [CompactSpace N] {f : N → M}
    {ν : ∀ x : N, TangentSpace I_M (f x)} (hq : Continuous (jacobiPotential I_N I_M f ν))
    {u : N → ℝ} (hu : ContMDiff I_N 𝓘(ℝ) 2 u) :
    minimalIndexForm I_N I_M f ν u =
      ∫ x, u x * hypersurfaceJacobiOp I_N I_M f ν u x ∂riemannianVolume I_N N :=
  minimalIndexForm_eq_integral_mul_hypersurfaceJacobiOp I_N I_M hu
    (HasCompactSupport.of_compactSpace u)
    ((hq.mul (hu.continuous.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

/-- Formal $L^2$-self-adjointness of the scalar Jacobi stability operator on a boundaryless
manifold. -/
theorem integral_mul_hypersurfaceJacobiOp_symm [I_N.Boundaryless] [T2Space N]
    [SigmaCompactSpace N] {f : N → M}
    {ν : ∀ x : N, TangentSpace I_M (f x)} {u v : N → ℝ} (hu : ContMDiff I_N 𝓘(ℝ) 2 u)
    (huc : HasCompactSupport u) (hv : ContMDiff I_N 𝓘(ℝ) 2 v) (hvc : HasCompactSupport v)
    (hquv : Integrable (fun x ↦ jacobiPotential I_N I_M f ν x * (u x * v x))
      (riemannianVolume I_N N)) :
    ∫ x, u x * hypersurfaceJacobiOp I_N I_M f ν v x ∂riemannianVolume I_N N =
      ∫ x, hypersurfaceJacobiOp I_N I_M f ν u x * v x ∂riemannianVolume I_N N := by
  have h1 := minimalIndexBilinForm_eq_integral_mul_hypersurfaceJacobiOp I_N I_M
    (hu.of_le (by norm_num)) huc hv hquv
  have hqvu : Integrable (fun x ↦ jacobiPotential I_N I_M f ν x * (v x * u x))
      (riemannianVolume I_N N) :=
    hquv.congr (Filter.Eventually.of_forall fun x ↦ by ring)
  have h2 := minimalIndexBilinForm_eq_integral_mul_hypersurfaceJacobiOp I_N I_M
    (hv.of_le (by norm_num)) hvc hu hqvu
  rw [← h1, minimalIndexBilinForm_symm, h2]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)

/-- A two-sided minimal hypersurface `(f, ν)` is **stable** if `f` is a two-sided minimal
hypersurface immersion with unit normal `ν` and its second-variation index quadratic form is
nonnegative on all smooth compactly supported scalar variations `u : N → ℝ`. -/
def IsStableMinimalHypersurface (f : N → M) (ν : ∀ x : N, TangentSpace I_M (f x)) : Prop :=
  IsTwoSidedMinimalHypersurface I_N I_M f ν ∧
    ∀ u : N → ℝ, ContMDiff I_N 𝓘(ℝ) ∞ u → HasCompactSupport u →
      0 ≤ minimalIndexForm I_N I_M f ν u

@[grind =]
theorem isStableMinimalHypersurface_iff {f : N → M} {ν : ∀ x : N, TangentSpace I_M (f x)} :
    IsStableMinimalHypersurface I_N I_M f ν ↔
      IsTwoSidedMinimalHypersurface I_N I_M f ν ∧
        ∀ u : N → ℝ, ContMDiff I_N 𝓘(ℝ) ∞ u → HasCompactSupport u →
          0 ≤ minimalIndexForm I_N I_M f ν u := by rfl

theorem IsStableMinimalHypersurface.isTwoSidedMinimalHypersurface {f : N → M}
    {ν : ∀ x : N, TangentSpace I_M (f x)} (h : IsStableMinimalHypersurface I_N I_M f ν) :
    IsTwoSidedMinimalHypersurface I_N I_M f ν := h.1

/-- A vector field failing unit norm at some point cannot satisfy `IsStableMinimalHypersurface`. -/
theorem not_isStableMinimalHypersurface_of_norm_ne_one {f : N → M}
    {ν : ∀ x : N, TangentSpace I_M (f x)} {x : N} (hν : ‖ν x‖ ≠ 1) :
    ¬IsStableMinimalHypersurface I_N I_M f ν :=
  fun h ↦ not_isTwoSidedMinimalHypersurface_of_norm_ne_one I_N I_M hν
    h.isTwoSidedMinimalHypersurface

/-- A two-sided minimal hypersurface `(f, ν)` is **unstable** if `f` is a two-sided minimal
hypersurface immersion with unit normal `ν` that is not stable. -/
def IsUnstableMinimalHypersurface (f : N → M) (ν : ∀ x : N, TangentSpace I_M (f x)) : Prop :=
  IsTwoSidedMinimalHypersurface I_N I_M f ν ∧
    ¬IsStableMinimalHypersurface I_N I_M f ν

@[grind =]
theorem isUnstableMinimalHypersurface_iff {f : N → M} {ν : ∀ x : N, TangentSpace I_M (f x)} :
    IsUnstableMinimalHypersurface I_N I_M f ν ↔
      IsTwoSidedMinimalHypersurface I_N I_M f ν ∧
        ¬IsStableMinimalHypersurface I_N I_M f ν := by rfl

theorem IsUnstableMinimalHypersurface.isTwoSidedMinimalHypersurface {f : N → M}
    {ν : ∀ x : N, TangentSpace I_M (f x)} (h : IsUnstableMinimalHypersurface I_N I_M f ν) :
    IsTwoSidedMinimalHypersurface I_N I_M f ν := h.1

/-- A vector field failing unit norm at some point cannot satisfy
`IsUnstableMinimalHypersurface`. -/
theorem not_isUnstableMinimalHypersurface_of_norm_ne_one {f : N → M}
    {ν : ∀ x : N, TangentSpace I_M (f x)} {x : N} (hν : ‖ν x‖ ≠ 1) :
    ¬IsUnstableMinimalHypersurface I_N I_M f ν :=
  fun h ↦ not_isTwoSidedMinimalHypersurface_of_norm_ne_one I_N I_M hν
    h.isTwoSidedMinimalHypersurface

/-- Instability is equivalent to being a two-sided minimal hypersurface admitting a smooth
compactly supported variation with strictly negative second variation. -/
theorem isUnstableMinimalHypersurface_iff_exists {f : N → M}
    {ν : ∀ x : N, TangentSpace I_M (f x)} :
    IsUnstableMinimalHypersurface I_N I_M f ν ↔
      IsTwoSidedMinimalHypersurface I_N I_M f ν ∧
        ∃ u : N → ℝ, ContMDiff I_N 𝓘(ℝ) ∞ u ∧ HasCompactSupport u ∧
          minimalIndexForm I_N I_M f ν u < 0 := by
  rw [isUnstableMinimalHypersurface_iff, isStableMinimalHypersurface_iff]
  constructor
  · rintro ⟨hmin, hnot⟩
    refine ⟨hmin, ?_⟩
    by_contra hex
    push Not at hex
    exact hnot ⟨hmin, hex⟩
  · rintro ⟨hmin, u, hu, huc, hneg⟩
    exact ⟨hmin, fun ⟨_, hnonneg⟩ ↦ not_lt_of_ge (hnonneg u hu huc) hneg⟩

/-- The **Morse index** $\mathrm{ind}(f, \nu) \in \mathbb{N}\cup\{\infty\}$ of `(f, ν)`, defined as
the supremum of dimensions of finite-dimensional subspaces spanned by linearly independent smooth
compactly supported functions on which `minimalIndexForm` is strictly negative definite. -/
def minimalMorseIndex (f : N → M) (ν : ∀ x : N, TangentSpace I_M (f x)) : ℕ∞ :=
  sSup {(k : ℕ∞) | ∃ (n : ℕ), (n : ℕ∞) = k ∧
    ∃ u : Fin n → N → ℝ,
      (∀ i, ContMDiff I_N 𝓘(ℝ) ∞ (u i)) ∧
      (∀ i, HasCompactSupport (u i)) ∧
      LinearIndependent ℝ u ∧
      ∀ c : Fin n → ℝ, c ≠ 0 →
        minimalIndexForm I_N I_M f ν (fun x ↦ ∑ i, c i * u i x) < 0}

theorem minimalMorseIndex_def (f : N → M) (ν : ∀ x : N, TangentSpace I_M (f x)) :
    minimalMorseIndex I_N I_M f ν =
      sSup {(k : ℕ∞) | ∃ (n : ℕ), (n : ℕ∞) = k ∧
        ∃ u : Fin n → N → ℝ,
          (∀ i, ContMDiff I_N 𝓘(ℝ) ∞ (u i)) ∧
          (∀ i, HasCompactSupport (u i)) ∧
          LinearIndependent ℝ u ∧
          ∀ c : Fin n → ℝ, c ≠ 0 →
            minimalIndexForm I_N I_M f ν (fun x ↦ ∑ i, c i * u i x) < 0} := by
  rfl

/-- Any `n`-element linearly independent smooth compactly supported family on which the index form
is strictly negative definite yields a lower bound `n ≤ minimalMorseIndex`. -/
theorem le_minimalMorseIndex_of_negDef {f : N → M} {ν : ∀ x : N, TangentSpace I_M (f x)}
    {n : ℕ} (u : Fin n → N → ℝ) (hcmd : ∀ i, ContMDiff I_N 𝓘(ℝ) ∞ (u i))
    (hcs : ∀ i, HasCompactSupport (u i)) (hli : LinearIndependent ℝ u)
    (hneg : ∀ c : Fin n → ℝ, c ≠ 0 →
      minimalIndexForm I_N I_M f ν (fun x ↦ ∑ i, c i * u i x) < 0) :
    (n : ℕ∞) ≤ minimalMorseIndex I_N I_M f ν :=
  le_sSup ⟨n, rfl, u, hcmd, hcs, hli, hneg⟩

/-- Existence of a single smooth compactly supported negative variation implies Morse index at
least `1`. -/
theorem one_le_minimalMorseIndex_of_neg {f : N → M} {ν : ∀ x : N, TangentSpace I_M (f x)}
    {u : N → ℝ} (hu : ContMDiff I_N 𝓘(ℝ) ∞ u) (huc : HasCompactSupport u)
    (hneg : minimalIndexForm I_N I_M f ν u < 0) :
    1 ≤ minimalMorseIndex I_N I_M f ν := by
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    subst h0
    rw [minimalIndexForm_zero] at hneg
    exact lt_irrefl _ hneg
  refine le_minimalMorseIndex_of_negDef I_N I_M (n := 1) (fun _ ↦ u) (fun _ ↦ hu)
    (fun _ ↦ huc) (linearIndependent_unique_iff.mpr hu_ne) fun c hc ↦ ?_
  have hc0 : c 0 ≠ 0 := fun h0 ↦ hc (funext fun i ↦ by fin_cases i; exact h0)
  rw [show (fun x ↦ ∑ i : Fin 1, c i * u x) = c 0 • u by ext x; simp, minimalIndexForm_smul]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hc0) hneg

/-- Strict positivity of the Morse index from a single negative variation. -/
theorem minimalMorseIndex_pos_of_neg {f : N → M} {ν : ∀ x : N, TangentSpace I_M (f x)}
    {u : N → ℝ} (hu : ContMDiff I_N 𝓘(ℝ) ∞ u) (huc : HasCompactSupport u)
    (hneg : minimalIndexForm I_N I_M f ν u < 0) :
    0 < minimalMorseIndex I_N I_M f ν :=
  lt_of_lt_of_le (by norm_num) (one_le_minimalMorseIndex_of_neg I_N I_M hu huc hneg)

/-- Stability of a two-sided minimal hypersurface is equivalent to vanishing of its Morse index. -/
theorem isStableMinimalHypersurface_iff_minimalMorseIndex_eq_zero {f : N → M}
    {ν : ∀ x : N, TangentSpace I_M (f x)}
    (hmin : IsTwoSidedMinimalHypersurface I_N I_M f ν) :
    IsStableMinimalHypersurface I_N I_M f ν ↔ minimalMorseIndex I_N I_M f ν = 0 := by
  constructor
  · intro ⟨_, hstab⟩
    change minimalMorseIndex I_N I_M f ν = ⊥
    rw [minimalMorseIndex_def, sSup_eq_bot]
    rintro k ⟨n, rfl, u, hcmd, hcs, _, hneg⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    · exfalso
      let i₀ : Fin n := ⟨0, hn⟩
      let c : Fin n → ℝ := Pi.single i₀ 1
      have hc : c ≠ 0 := fun h0 ↦ by have h1 := congrFun h0 i₀; simp [c] at h1
      have hsum : (fun x ↦ ∑ i : Fin n, c i * u i x) = u i₀ := by
        ext x
        rw [Finset.sum_eq_single i₀]
        · simp [c]
        · intro i _ hi
          simp [c, Pi.single_eq_of_ne hi]
        · intro hi
          exact absurd (Finset.mem_univ i₀) hi
      have hlt := hneg c hc
      rw [hsum] at hlt
      exact not_lt_of_ge (hstab (u i₀) (hcmd i₀) (hcs i₀)) hlt
  · refine fun h0 ↦ ⟨hmin, fun u hu huc ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have h1 := one_le_minimalMorseIndex_of_neg I_N I_M hu huc hlt
    rw [h0] at h1
    exact absurd h1 (by decide)

/-- Instability of a two-sided minimal hypersurface is equivalent to strict positivity of its Morse
index. -/
theorem isUnstableMinimalHypersurface_iff_minimalMorseIndex_pos {f : N → M}
    {ν : ∀ x : N, TangentSpace I_M (f x)}
    (hmin : IsTwoSidedMinimalHypersurface I_N I_M f ν) :
    IsUnstableMinimalHypersurface I_N I_M f ν ↔ 0 < minimalMorseIndex I_N I_M f ν := by
  rw [isUnstableMinimalHypersurface_iff,
    isStableMinimalHypersurface_iff_minimalMorseIndex_eq_zero I_N I_M hmin, pos_iff_ne_zero]
  exact and_iff_right hmin

/-- If a two-sided minimal hypersurface has everywhere nonpositive Jacobi potential, then it is
stable and has Morse index zero. -/
theorem isStableMinimalHypersurface_of_jacobiPotential_nonpos {f : N → M}
    {ν : ∀ x : N, TangentSpace I_M (f x)}
    (hmin : IsTwoSidedMinimalHypersurface I_N I_M f ν)
    (hq : ∀ x : N, jacobiPotential I_N I_M f ν x ≤ 0) :
    IsStableMinimalHypersurface I_N I_M f ν ∧ minimalMorseIndex I_N I_M f ν = 0 := by
  have hstab : IsStableMinimalHypersurface I_N I_M f ν :=
    ⟨hmin, fun u _ _ ↦ minimalIndexForm_nonneg_of_jacobiPotential_nonpos I_N I_M hq u⟩
  exact ⟨hstab, (isStableMinimalHypersurface_iff_minimalMorseIndex_eq_zero I_N I_M hmin).mp hstab⟩

/-- **Positive-potential instability criterion** on a compact two-sided minimal hypersurface: if
$\int_N q_{f,\nu}\,dV_N > 0$, then testing with $u \equiv 1$ gives $Q_{f,\nu}(1) < 0$, hence
`(f, ν)` is unstable with Morse index at least `1`. -/
theorem isUnstableMinimalHypersurface_of_integral_jacobiPotential_pos [CompactSpace N]
    {f : N → M} {ν : ∀ x : N, TangentSpace I_M (f x)}
    (hmin : IsTwoSidedMinimalHypersurface I_N I_M f ν)
    (hpos : 0 < ∫ x, jacobiPotential I_N I_M f ν x ∂riemannianVolume I_N N) :
    IsUnstableMinimalHypersurface I_N I_M f ν ∧ 1 ≤ minimalMorseIndex I_N I_M f ν := by
  have hneg : minimalIndexForm I_N I_M f ν (fun _ ↦ 1) < 0 := by
    rw [minimalIndexForm_const_one]; linarith
  have h1 : 1 ≤ minimalMorseIndex I_N I_M f ν :=
    one_le_minimalMorseIndex_of_neg I_N I_M contMDiff_const
      (HasCompactSupport.of_compactSpace _) hneg
  refine ⟨?_, h1⟩
  rw [isUnstableMinimalHypersurface_iff_minimalMorseIndex_pos I_N I_M hmin]
  exact lt_of_lt_of_le (by norm_num) h1

/-- **Simons / Schoen–Yau positive-Ricci instability theorem** for compact two-sided minimal
hypersurfaces: if the ambient normal Ricci curvature is everywhere positive on a compact nonempty
two-sided minimal hypersurface with continuous Jacobi potential, then it is unstable with Morse
index at least `1`. -/
theorem isUnstableMinimalHypersurface_of_ricci_pos [CompactSpace N] [Nonempty N]
    {f : N → M} {ν : ∀ x : N, TangentSpace I_M (f x)}
    (hmin : IsTwoSidedMinimalHypersurface I_N I_M f ν)
    (hq_cont : Continuous (jacobiPotential I_N I_M f ν))
    (hric : ∀ x : N, 0 < (leviCivitaConnection I_M M).ricciTensor (f x) (ν x) (ν x)) :
    IsUnstableMinimalHypersurface I_N I_M f ν ∧ 1 ≤ minimalMorseIndex I_N I_M f ν := by
  have hq_pos : ∀ x : N, 0 < jacobiPotential I_N I_M f ν x :=
    fun x ↦ jacobiPotential_pos_of_ricci_pos I_N I_M (hric x)
  have hq_int : Integrable (jacobiPotential I_N I_M f ν) (riemannianVolume I_N N) :=
    hq_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlint : 0 < ∫⁻ x, ENNReal.ofReal (jacobiPotential I_N I_M f ν x)
      ∂riemannianVolume I_N N :=
    lintegral_riemannianVolume_pos hq_cont ⟨Classical.arbitrary N, hq_pos _⟩
  have hofReal : ENNReal.ofReal (∫ x, jacobiPotential I_N I_M f ν x ∂riemannianVolume I_N N) =
      ∫⁻ x, ENNReal.ofReal (jacobiPotential I_N I_M f ν x) ∂riemannianVolume I_N N :=
    ofReal_integral_eq_lintegral_ofReal hq_int
      (Filter.Eventually.of_forall fun x ↦ (hq_pos x).le)
  have hint_pos : 0 < ∫ x, jacobiPotential I_N I_M f ν x ∂riemannianVolume I_N N :=
    ENNReal.ofReal_pos.mp (hofReal.symm ▸ hlint)
  exact isUnstableMinimalHypersurface_of_integral_jacobiPotential_pos I_N I_M hmin hint_pos

end

end SecondVariation

/-! ### 2. Non-Degenerate Positive and Negative Witnesses -/

section ConcreteWitnesses

public section

/-- Canonical isometric linear inclusion of the hyperplane $\mathbb{R}^n \hookrightarrow
\mathbb{R}^{n+1}$ sending $x$ to $(x_0, \dots, x_{n-1}, 0)$. -/
def hyperplaneInclusion (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toLinearMap :=
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin (n + 1) ↦
        if h : i.val < n then x ⟨i.val, h⟩ else 0
      map_add' := fun x y ↦ by
        ext i; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c x ↦ by
        ext i; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
  norm_map' := fun x ↦ by
    have hsq : ‖WithLp.toLp 2 (fun i : Fin (n + 1) ↦
        if h : i.val < n then x ⟨i.val, h⟩ else 0)‖ ^ 2 = ‖x‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp]
theorem hyperplaneInclusion_apply_castSucc (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    hyperplaneInclusion n x j.castSucc = x j := by
  change (if h : j.castSucc.val < n then x ⟨j.castSucc.val, h⟩ else 0) = x j
  simp

@[simp]
theorem hyperplaneInclusion_apply_last (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    hyperplaneInclusion n x (Fin.last n) = 0 := by
  change (if h : (Fin.last n).val < n then x ⟨(Fin.last n).val, h⟩ else 0) = 0
  simp

/-- Constant unit normal field $e_{n+1}$ along `hyperplaneInclusion n`. -/
def hyperplaneNormal (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (hyperplaneInclusion n x) :=
  EuclideanSpace.single (Fin.last n) 1

theorem hyperplaneNormal_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    hyperplaneNormal n x = EuclideanSpace.single (Fin.last n) 1 := by rfl

/-- **Positive stability witness.** The totally geodesic hyperplane $\mathbb{R}^n \hookrightarrow
\mathbb{R}^{n+1}$ is totally geodesic and minimal, has identically vanishing Jacobi potential,
satisfies $Q(u) = \int_{\mathbb{R}^n} \|\nabla u\|^2\,dV$, and is stable with Morse index `0`. -/
theorem isStableMinimalHypersurface_hyperplaneInclusion (n : ℕ) :
    let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (B := EuclideanSpace ℝ (Fin n)) (n := ω)
    PaperLib.Geometry.Riemannian.IsTotallyGeodesicImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (hyperplaneInclusion n) ∧
      IsMinimalImmersion (I_N := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
        (I_M := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) (hyperplaneInclusion n) ∧
      (∀ x, jacobiPotential 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (hyperplaneInclusion n)
        (hyperplaneNormal n) x = 0) ∧
      (∀ u, minimalIndexForm 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (hyperplaneInclusion n)
        (hyperplaneNormal n) u =
          ∫ x, ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u x‖ ^ 2
            ∂riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) ∧
      IsStableMinimalHypersurface 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (hyperplaneInclusion n) (hyperplaneNormal n) ∧
      minimalMorseIndex 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (hyperplaneInclusion n) (hyperplaneNormal n) = 0 := by
  have : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (B := EuclideanSpace ℝ (Fin n)) (n := ω)
  have htg : PaperLib.Geometry.Riemannian.IsTotallyGeodesicImmersion
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (hyperplaneInclusion n) :=
    PaperLib.Geometry.Riemannian.isTotallyGeodesicImmersion_linearIsometry
      (hyperplaneInclusion n)
  have hmin := isMinimalImmersion_of_isTotallyGeodesicImmersion _ _ htg
  have hts : IsTwoSidedMinimalHypersurface 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (hyperplaneInclusion n) (hyperplaneNormal n) := by
    refine ⟨hmin, by simp, fun x ↦ ?_, fun x ↦ ?_⟩
    · have hsq : ‖hyperplaneNormal n x‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, hyperplaneNormal_def]
        change inner ℝ (EuclideanSpace.single (Fin.last n) (1 : ℝ))
          (EuclideanSpace.single (Fin.last n) (1 : ℝ)) = 1
        simp
      nlinarith [norm_nonneg (hyperplaneNormal n x)]
    · rw [Submodule.mem_orthogonal]
      rintro _ ⟨v, rfl⟩
      have hmf : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
          (hyperplaneInclusion n) x = (hyperplaneInclusion n).toContinuousLinearMap :=
        (hyperplaneInclusion n).toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.mfderiv
      change inner ℝ (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (hyperplaneInclusion n) x v) (hyperplaneNormal n x) = 0
      rw [hmf, hyperplaneNormal_def]
      change inner ℝ (hyperplaneInclusion n v : EuclideanSpace ℝ (Fin (n + 1)))
        (EuclideanSpace.single (Fin.last n) (1 : ℝ)) = 0
      simp only [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]
      exact hyperplaneInclusion_apply_last n v
  have hq : ∀ x, jacobiPotential 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (hyperplaneInclusion n)
      (hyperplaneNormal n) x = 0 := fun x ↦ by
    rw [jacobiPotential_of_isTotallyGeodesicImmersion _ _ htg,
      ricciTensor_leviCivitaConnection_model_space]
    rfl
  have hQ : ∀ u, minimalIndexForm 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (hyperplaneInclusion n)
      (hyperplaneNormal n) u =
        ∫ x, ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u x‖ ^ 2
          ∂riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) := fun u ↦ by
    simp only [minimalIndexForm_apply, hq, zero_mul, sub_zero]
  have hstab := isStableMinimalHypersurface_of_jacobiPotential_nonpos
    𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) hts
    (fun x ↦ (hq x).le)
  exact ⟨htg, hmin, hq, hQ, hstab.1, hstab.2⟩

/-- Canonical equatorial sphere embedding $S^n \hookrightarrow S^{n+1}$ induced by
`hyperplaneInclusion (n + 1)`. -/
def equatorialSphereInclusion (n : ℕ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 :=
  fun p ↦ ⟨hyperplaneInclusion (n + 1) p.1, by
    rw [mem_sphere_zero_iff_norm, (hyperplaneInclusion (n + 1)).norm_map,
      mem_sphere_zero_iff_norm.mp p.2]⟩

theorem equatorialSphereInclusion_apply (n : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    equatorialSphereInclusion n p =
      ⟨hyperplaneInclusion (n + 1) p.1, by
        rw [mem_sphere_zero_iff_norm, (hyperplaneInclusion (n + 1)).norm_map,
          mem_sphere_zero_iff_norm.mp p.2]⟩ := by
  rfl

theorem coe_equatorialSphereInclusion (n : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (equatorialSphereInclusion n p : EuclideanSpace ℝ (Fin (n + 2))) =
      hyperplaneInclusion (n + 1) p.1 := by
  rfl

/-- Unit normal vector field to the equatorial sphere $S^n \hookrightarrow S^{n+1}$,
corresponding to the ambient polar unit vector $e_{n+2} \in \mathbb{R}^{n+2}$. -/
def equatorialSphereNormal (n : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = (n + 1) + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    TangentSpace (𝓡 (n + 1)) (equatorialSphereInclusion n p) :=
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = (n + 1) + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  (TauCeti.sphereTangentEquiv (equatorialSphereInclusion n p)).symm
    ⟨EuclideanSpace.single (Fin.last (n + 1)) 1, by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      change inner ℝ (hyperplaneInclusion (n + 1) p.1)
        (EuclideanSpace.single (Fin.last (n + 1)) (1 : ℝ)) = 0
      simp [EuclideanSpace.inner_single_right]⟩

theorem equatorialSphereNormal_def (n : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = (n + 1) + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    equatorialSphereNormal n p =
      (TauCeti.sphereTangentEquiv (equatorialSphereInclusion n p)).symm
        ⟨EuclideanSpace.single (Fin.last (n + 1)) 1, by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
          change inner ℝ (hyperplaneInclusion (n + 1) p.1)
            (EuclideanSpace.single (Fin.last (n + 1)) (1 : ℝ)) = 0
          simp [EuclideanSpace.inner_single_right]⟩ := by
  rfl

end

private lemma equatorialSphereNormal_mvfderiv (n : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = (n + 1) + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    mvfderiv (𝓡 (n + 1)) Subtype.val (equatorialSphereInclusion n p)
        (equatorialSphereNormal n p) =
      EuclideanSpace.single (Fin.last (n + 1)) 1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = (n + 1) + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h1 := TauCeti.coe_sphereTangentEquiv_apply (equatorialSphereInclusion n p)
    (equatorialSphereNormal n p)
  have h2 : TauCeti.sphereTangentEquiv (equatorialSphereInclusion n p)
      (equatorialSphereNormal n p) =
      ⟨EuclideanSpace.single (Fin.last (n + 1)) 1, by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
        change inner ℝ (hyperplaneInclusion (n + 1) p.1)
          (EuclideanSpace.single (Fin.last (n + 1)) (1 : ℝ)) = 0
        simp [EuclideanSpace.inner_single_right]⟩ :=
    LinearIsometryEquiv.apply_symm_apply _ _
  rw [h2] at h1
  rw [mvfderiv_apply_eq_mfderiv_apply, ← h1]

private lemma norm_equatorialSphereNormal (n : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = (n + 1) + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    ‖equatorialSphereNormal n p‖ = 1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = (n + 1) + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  rw [TauCeti.norm_tangentSpace_sphere, equatorialSphereNormal_mvfderiv]
  simp

private lemma equatorialSphereInclusion_contMDiff (n : ℕ) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = (n + 1) + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ (equatorialSphereInclusion n) :=
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = (n + 1) + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  (((hyperplaneInclusion (n + 1)).toContinuousLinearMap.contDiff.comp_contMDiff
    contMDiff_coe_sphere).codRestrict_sphere (n := n + 1)
    fun p ↦ (equatorialSphereInclusion n p).2).of_le le_top

private lemma equatorialSphereInclusion_mvfderiv (n : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = (n + 1) + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    ∀ w : TangentSpace (𝓡 n) p,
      mvfderiv (𝓡 (n + 1)) Subtype.val (equatorialSphereInclusion n p)
          (mfderiv (𝓡 n) (𝓡 (n + 1)) (equatorialSphereInclusion n) p w) =
        hyperplaneInclusion (n + 1) (mvfderiv (𝓡 n) Subtype.val p w) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = (n + 1) + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  dsimp only
  intro w
  rw [← mvfderiv_comp_apply p (contMDiff_coe_sphere.mdifferentiableAt one_ne_zero)
    ((equatorialSphereInclusion_contMDiff n).mdifferentiableAt (by simp))]
  change mvfderiv (𝓡 n)
    ((hyperplaneInclusion (n + 1)).toContinuousLinearMap ∘ Subtype.val) p w = _
  rw [mvfderiv_comp_hasFDerivAt (hyperplaneInclusion (n + 1)).toContinuousLinearMap.hasFDerivAt
    (contMDiff_coe_sphere.mdifferentiableAt one_ne_zero) w]
  rfl

private lemma equatorialSphereNormal_mem_orthogonal (n : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = (n + 1) + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    equatorialSphereNormal n p ∈
      (LinearMap.range (mfderiv (𝓡 n) (𝓡 (n + 1))
        (equatorialSphereInclusion n) p).toLinearMap)ᗮ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = (n + 1) + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨w, rfl⟩
  change inner ℝ (mfderiv (𝓡 n) (𝓡 (n + 1)) (equatorialSphereInclusion n) p w)
    (equatorialSphereNormal n p) = 0
  rw [TauCeti.inner_tangentSpace_sphere, equatorialSphereInclusion_mvfderiv n p w,
    equatorialSphereNormal_mvfderiv, EuclideanSpace.inner_single_right]
  simpa only [one_mul, starRingEnd_apply, star_trivial] using
    hyperplaneInclusion_apply_last (n + 1) (mvfderiv (𝓡 n) Subtype.val p w)

private lemma isTotallyGeodesicImmersion_of_diag_eq_zero
    {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
    {H_N : Type*} [TopologicalSpace H_N] (I_N : ModelWithCorners ℝ E_N H_N)
    {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [I_N.Boundaryless] [T2Space N]
    [IsManifold I_N ∞ N] [RiemannianBundle (fun x : N ↦ TangentSpace I_N x)]
    [IsContMDiffRiemannianBundle I_N ∞ E_N (fun x : N ↦ TangentSpace I_N x)]
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]
    [IsManifold I_M ∞ M] [RiemannianBundle (fun y : M ↦ TangentSpace I_M y)]
    [IsContMDiffRiemannianBundle I_M ∞ E_M (fun y : M ↦ TangentSpace I_M y)]
    {f : N → M} (hf : IsIsometricImmersion I_N I_M 2 f)
    (hdiag : ∀ p (u : TangentSpace I_N p),
      TauCeti.Manifold.manifoldSecondFundamentalForm I_N I_M f p u u = 0) :
    PaperLib.Geometry.Riemannian.IsTotallyGeodesicImmersion I_N I_M f := by
  rw [PaperLib.Geometry.Riemannian.isTotallyGeodesicImmersion_iff]
  refine ⟨hf, fun p u v ↦ ?_⟩
  have hf2 : ContMDiffAt I_N I_M 2 f p := hf.contMDiff.contMDiffAt
  have hsum : (0 : TangentSpace I_M (f p)) =
      (2 : ℝ) • TauCeti.Manifold.manifoldSecondFundamentalForm I_N I_M f p u v := by
    rw [← hdiag p (u + v), manifoldSecondFundamentalForm_add_left hf2,
      manifoldSecondFundamentalForm_add_right hf2, manifoldSecondFundamentalForm_add_right hf2,
      hdiag p u, hdiag p v, zero_add, add_zero, manifoldSecondFundamentalForm_symm hf2 v u,
      two_smul]
  exact (smul_eq_zero.mp hsum.symm).resolve_left two_ne_zero

public section

/-- The equatorial sphere inclusion $S^n \hookrightarrow S^{n+1}$ is totally geodesic. -/
theorem isTotallyGeodesicImmersion_equatorialSphereInclusion (n : ℕ) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = (n + 1) + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    PaperLib.Geometry.Riemannian.IsTotallyGeodesicImmersion (𝓡 n) (𝓡 (n + 1))
      (equatorialSphereInclusion n) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = (n + 1) + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hf_iso : IsIsometricImmersion (𝓡 n) (𝓡 (n + 1)) 2 (equatorialSphereInclusion n) := by
    rw [isIsometricImmersion_iff_contMDiff_inner_mfderiv (by norm_num)]
    refine ⟨(equatorialSphereInclusion_contMDiff n).of_le (by simp), fun p w₁ w₂ ↦ ?_⟩
    rw [TauCeti.inner_tangentSpace_sphere, TauCeti.inner_tangentSpace_sphere,
      equatorialSphereInclusion_mvfderiv n p w₁, equatorialSphereInclusion_mvfderiv n p w₂,
      (hyperplaneInclusion (n + 1)).inner_map_map]
  set eLast : EuclideanSpace ℝ (Fin (n + 2)) := EuclideanSpace.single (Fin.last (n + 1)) 1
  set K : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 2))) := (ℝ ∙ eLast)ᗮ
  set R := K.reflection
  set Φ := LinearIsometryEquiv.unitSphereRiemannianIsometry (n := n + 1) (k := n + 1) R
  have hfp_mem (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
      (equatorialSphereInclusion n p).1 ∈ K := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    change inner ℝ (hyperplaneInclusion (n + 1) p.1) eLast = 0
    simp [eLast, EuclideanSpace.inner_single_right]
  have hΦ_fix (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
      Φ (equatorialSphereInclusion n p) = equatorialSphereInclusion n p :=
    Subtype.ext <| by
      rw [LinearIsometryEquiv.coe_unitSphereRiemannianIsometry_apply]
      exact Submodule.reflection_mem_subspace_eq_self (hfp_mem p)
  refine isTotallyGeodesicImmersion_of_diag_eq_zero (𝓡 n) (𝓡 (n + 1)) hf_iso fun p u ↦ ?_
  rw [manifoldSecondFundamentalForm_self_eq_starProjection_acceleration
    hf_iso.contMDiff.contMDiffAt u, ← immersionSecondFundamentalFormDiag_def]
  have hν_ne : equatorialSphereNormal n p ≠ 0 := fun h0 ↦ by
    have h1 := norm_equatorialSphereNormal n p
    rw [h0, norm_zero] at h1
    norm_num at h1
  have hν_neg : mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) Φ (equatorialSphereInclusion n p)
      (equatorialSphereNormal n p) = -equatorialSphereNormal n p := by
    have hinj : Function.Injective
        (mvfderiv (𝓡 (n + 1)) Subtype.val (equatorialSphereInclusion n p)) := fun v₁ v₂ h ↦ by
      apply (TauCeti.sphereTangentEquiv (equatorialSphereInclusion n p)).injective
      apply Subtype.ext
      rw [TauCeti.coe_sphereTangentEquiv_apply, TauCeti.coe_sphereTangentEquiv_apply,
        ← mvfderiv_apply_eq_mfderiv_apply, ← mvfderiv_apply_eq_mfderiv_apply, h]
    apply hinj
    have hstep := LinearIsometryEquiv.mvfderiv_coe_sphere_unitSphereEquiv
      (n := n + 1) (k := n + 1) R (equatorialSphereInclusion n p) (equatorialSphereNormal n p)
    rw [← LinearIsometryEquiv.coe_unitSphereRiemannianIsometry (n := n + 1) (k := n + 1) R,
      hΦ_fix p, equatorialSphereNormal_mvfderiv] at hstep
    have hRe : R eLast = -eLast :=
      Submodule.reflection_mem_subspace_orthogonal_precomplement_eq_neg
        (Submodule.mem_span_singleton_self eLast)
    exact hstep.trans (by rw [hRe, map_neg, equatorialSphereNormal_mvfderiv])
  exact immersionSecondFundamentalFormDiag_eq_zero_of_reflection_codim_one (𝓡 n) (𝓡 (n + 1))
    Φ.isLocalRiemannianIsometry hf_iso.contMDiff hΦ_fix
    (hf_iso.mfderiv_injective p) (by simp) (equatorialSphereNormal_mem_orthogonal n p) hν_ne
    hν_neg u

/-- **Positive instability witness.** For every `n ≥ 1`, the equatorial sphere
$S^n \hookrightarrow S^{n+1}$ is totally geodesic and minimal, has constant positive Jacobi
potential $q \equiv n$, evaluates on $u \equiv 1$ to $-n \cdot \mathrm{Vol}(S^n) < 0$, and is
therefore unstable with Morse index at least `1`. -/
theorem isUnstableMinimalHypersurface_equatorialSphereInclusion {n : ℕ} (hn : 1 ≤ n) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = (n + 1) + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    PaperLib.Geometry.Riemannian.IsTotallyGeodesicImmersion (𝓡 n) (𝓡 (n + 1))
        (equatorialSphereInclusion n) ∧
      IsMinimalImmersion (I_N := 𝓡 n) (I_M := 𝓡 (n + 1)) (equatorialSphereInclusion n) ∧
      (∀ p, jacobiPotential (𝓡 n) (𝓡 (n + 1)) (equatorialSphereInclusion n)
        (equatorialSphereNormal n) p = (n : ℝ)) ∧
      minimalIndexForm (𝓡 n) (𝓡 (n + 1)) (equatorialSphereInclusion n)
        (equatorialSphereNormal n) (fun _ ↦ 1) =
          -(n : ℝ) * riemannianTotalVolume (𝓡 n)
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∧
      IsUnstableMinimalHypersurface (𝓡 n) (𝓡 (n + 1)) (equatorialSphereInclusion n)
        (equatorialSphereNormal n) ∧
      1 ≤ minimalMorseIndex (𝓡 n) (𝓡 (n + 1)) (equatorialSphereInclusion n)
        (equatorialSphereNormal n) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = (n + 1) + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have htg := isTotallyGeodesicImmersion_equatorialSphereInclusion n
  have hmin := isMinimalImmersion_of_isTotallyGeodesicImmersion _ _ htg
  have hts : IsTwoSidedMinimalHypersurface (𝓡 n) (𝓡 (n + 1))
      (equatorialSphereInclusion n) (equatorialSphereNormal n) :=
    ⟨hmin, by simp, norm_equatorialSphereNormal n,
      equatorialSphereNormal_mem_orthogonal n⟩
  have hq : ∀ p, jacobiPotential (𝓡 n) (𝓡 (n + 1)) (equatorialSphereInclusion n)
      (equatorialSphereNormal n) p = (n : ℝ) := fun p ↦ by
    rw [jacobiPotential_of_isTotallyGeodesicImmersion (𝓡 n) (𝓡 (n + 1)) htg,
      TauCeti.ricciTensor_sphere, real_inner_self_eq_norm_sq, norm_equatorialSphereNormal]
    push_cast
    ring
  have hQ1 : minimalIndexForm (𝓡 n) (𝓡 (n + 1)) (equatorialSphereInclusion n)
      (equatorialSphereNormal n) (fun _ ↦ 1) =
      -(n : ℝ) * riemannianTotalVolume (𝓡 n)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
    rw [minimalIndexForm_const_one]
    simp only [hq, integral_const, smul_eq_mul, ← riemannianTotalVolume_def]
    ring
  have hne : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have hvol_pos : 0 < riemannianTotalVolume (𝓡 n)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    riemannianTotalVolume_pos
  have hint_pos : 0 < ∫ p, jacobiPotential (𝓡 n) (𝓡 (n + 1)) (equatorialSphereInclusion n)
      (equatorialSphereNormal n) p
      ∂riemannianVolume (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
    simp only [hq, integral_const, smul_eq_mul, ← riemannianTotalVolume_def]
    exact mul_pos hvol_pos (by exact_mod_cast (by omega : 0 < n))
  have hunst := isUnstableMinimalHypersurface_of_integral_jacobiPotential_pos (𝓡 n) (𝓡 (n + 1))
    hts hint_pos
  exact ⟨htg, hmin, hq, hQ1, hunst.1, hunst.2⟩

end

end ConcreteWitnesses

end PaperLib.Geometry.GeometricFlow

end
