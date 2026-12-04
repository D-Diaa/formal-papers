module
public import PaperLib.Geometry.SpaceForm.Quermassintegral.BallCurvatures
public import PaperLib.Geometry.SpaceForm.Quermassintegral.BeltramiBoost
public import PaperLib.Geometry.SpaceForm.Quermassintegral.BeltramiBoostVol
public import PaperLib.Geometry.SpaceForm.Quermassintegral.Defs
public import PaperLib.Geometry.SpaceForm.Quermassintegral.DualBalls
public import PaperLib.Geometry.SpaceForm.Quermassintegral.HyperbolicProfiles
public import PaperLib.Geometry.SpaceForm.Quermassintegral.ModelBalls
public import PaperLib.Geometry.SpaceForm.Quermassintegral.SliceCurvatures
public import PaperLib.Geometry.SpaceForm.Quermassintegral.SphereProfiles
public import PaperLib.Geometry.SpaceForm.Quermassintegral.VariationalAlgebra
public import PaperLib.Meta.Megatheorem
import PaperLib.Geometry.GeometricFlow.DeSitterVariation
import PaperLib.Geometry.GeometricFlow.HypDualFlow
import PaperLib.Geometry.GeometricFlow.HypGaussMap
import PaperLib.Geometry.GeometricFlow.SphereDualFlow
import PaperLib.Geometry.SpaceForm.Quermassintegral.SphereContractionLimits
import PaperLib.Geometry.SpaceForm.Quermassintegral.SphereGnomonicDuality
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Integral.Bochner.Set
/-!
# Space-Form Quermassintegrals: Gauss-Map Duality, Variations, and Dual Curvature Flows

Universally sound canonical `megatheorem` pillars and `@[megatheorem_corollary]` consequences,
paired with base-case (under standard Lean axioms) and convexity-preservation theorems, for:
- Gauss-map polar duality in $\mathbb{S}^{n+1}$ (do Carmo–Warner, Gerhardt) and
  $\mathbb{H}^{n+1} / \mathbb{S}_+^{n,1}$ (Gerhardt);
- First variation formulas of Reilly, Barbosa–do Carmo–Eschenburg, and Solanes–Teufel for
  smooth domain families in $\mathbb{R}^{n+1}$, $\mathbb{S}^{n+1}$, $\mathbb{H}^{n+1}$, and
  $\mathbb{S}_+^{n,1}$ (with de Sitter volume, curvature-integral, and quermassintegral variations
  proved under standard Lean axioms);
- Dual curvature flow variation, variational conservation laws, Beltrami-boost quermassintegral
  invariance (`PaperLib.SpaceForm.beltramiBoost_preserves_quermass`, proved from
  `hypDeSitterDual_duality` and under standard Lean axioms boost invariance), projective gnomonic
  contraction for the spherical Hu–Li identity, hyperbolic harmonic mean curvature flow convergence
  (Andrews–Hu–Li, Grayson, Gage, Gerhardt), and Hu–Li dual identities.

## Main declarations

* **Base cases, de Sitter variations, and geodesic-ball regularity (under standard Lean axioms)**:
  `PaperLib.SpaceForm.tan_sphereBallMeanRadius_mul_dual_geodesicBall`,
  `PaperLib.SpaceForm.coth_hypBallMeanRadius_mul_tanh_dual_geodesicBall`,
  `PaperLib.SpaceForm.hasDerivWithinAt_deSitterQuermass`,
  `PaperLib.SpaceForm.isHypStrictConvex_geodesicBall`,
  `PaperLib.SpaceForm.isConnected_frontier_hypGeodesicBall`.
* **Gauss-map polar duality**: `PaperLib.SpaceForm.sphere_polar_duality`,
  `PaperLib.SpaceForm.isSphereStrictConvex_sphereDual`,
  `PaperLib.SpaceForm.isConnected_frontier_sphereDual`,
  `PaperLib.SpaceForm.sphereDual_involutive`, `PaperLib.SpaceForm.sphereCurvIntegral_sphereDual`,
  `PaperLib.SpaceForm.hypDeSitterDual_duality`, `PaperLib.SpaceForm.deSitterHypDual_duality`,
  `PaperLib.SpaceForm.isHypHConvex_deSitterHypDual_of_subUnitConvex`,
  `PaperLib.SpaceForm.isDeSitterSubUnitConvex_hypDeSitterDual_of_hConvex`.
* **Variational formulas**: `PaperLib.SpaceForm.reilly_euclidean_variation`,
  `PaperLib.SpaceForm.reilly_sphere_variation`, `PaperLib.SpaceForm.reilly_hyp_variation`,
  `PaperLib.SpaceForm.hasDerivWithinAt_euclideanQuermass`,
  `PaperLib.SpaceForm.hasDerivWithinAt_sphereQuermass`,
  `PaperLib.SpaceForm.hasDerivWithinAt_hypQuermass`,
  `PaperLib.SpaceForm.hasDerivWithinAt_deSitterQuermass`.
* **Dual curvature flows, Hu–Li identities, and mean-radius duality**:
  `PaperLib.SpaceForm.sphere_dual_flow_variation`,
  `PaperLib.SpaceForm.hyp_dual_flow_variation`,
  `PaperLib.SpaceForm.hasDerivWithinAt_sphereQuermass_dual_combo_zero`,
  `PaperLib.SpaceForm.hasDerivWithinAt_hypQuermass_dual_combo_zero`,
  `PaperLib.SpaceForm.beltramiBoost_preserves_quermass`,
  `PaperLib.SpaceForm.hyp_hmcf_convergence`,
  `PaperLib.SpaceForm.hyp_hmcf_step_of_dual`,
  `PaperLib.SpaceForm.sphereQuermass_dual_linear_combo`,
  `PaperLib.SpaceForm.hypQuermass_dual_linear_combo`,
  `PaperLib.SpaceForm.deSitterQuermass_dual_linear_combo`,
  `PaperLib.SpaceForm.sphereMeanRadius_mem_Ioo_of_strictConvex`,
  `PaperLib.SpaceForm.sphereMeanRadius_mem_Icc_of_strictConvex`,
  `PaperLib.SpaceForm.apply_sphereBallProfile_meanRadius`,
  `PaperLib.SpaceForm.tan_sphereMeanRadius_mul_sphereDual`,
  `PaperLib.SpaceForm.coth_hypMeanRadius_mul_tanh_deSitterMeanRadius`,
  `PaperLib.SpaceForm.coth_deSitterMeanRadius_mul_tanh_hypDual`.

## References

* B. Andrews, Y. Hu, and H. Li, *Harmonic mean curvature flow and geometric inequalities*,
  Adv. Math. **375** (2020), 107393.
* J. L. Barbosa, M. do Carmo, and J. Eschenburg, *Stability of hypersurfaces of constant mean
  curvature in Riemannian manifolds*, Math. Z. **197** (1988), 123–138.
* P. Bryan, M. N. Ivaki, and J. Scheuer, *Harnack inequalities for curvatures in Riemannian and
  Lorentzian manifolds*, J. Reine Angew. Math. **764** (2020), 71–109.
* M. P. do Carmo and F. W. Warner, *Rigidity and convexity of hypersurfaces in spheres*,
  J. Differential Geom. **4** (1970), 133–144.
* M. E. Gage, *Curve shortening on surfaces*, Ann. Sci. Éc. Norm. Supér. (4) **23** (1990),
  229–256.
* C. Gerhardt, *Curvature Problems*, Series in Geometry and Topology, vol. 39, International Press,
  Somerville, MA, 2006.
* C. Gerhardt, *Curvature flows in the sphere*, J. Differential Geom. **100** (2015), 301–347.
* M. A. Grayson, *Shortening embedded curves*, Ann. of Math. (2) **129** (1989), 71–111.
* M. Makowski, *Volume preserving curvature flows in Lorentzian manifolds*, Calc. Var. Partial
  Differ. Equ. **46** (2013), no. 1–2, 213–252.
* R. C. Reilly, *Variational properties of functions of the mean curvatures for hypersurfaces in
  space forms*, J. Differential Geom. **8** (1973), 465–477.
* G. Solanes and E. Teufel, *Integral geometry in constant curvature Lorentz spaces*, Manuscripta
  Math. **118** (2005), 411–423.
-/

public section
open PaperLib.Geometry.GeometricFlow
open PaperLib.Geometry.Hyperbolic
noncomputable section

open Filter Function MeasureTheory Metric Set SpaceForm TauCeti
open scoped Nat RealInnerProductSpace Topology

namespace PaperLib.SpaceForm

/-! ### 1. Under standard Lean axioms Geodesic-Ball Mean-Radius Duality Base Cases -/

section StandardAxiomsBallBaseCases

/-- Under standard Lean axioms spherical geodesic-ball base case of mean-radius polar duality:
for every $n \ge 1$, $0 \le k \le n$, $z \in \mathbb{S}^{n+1}$, and $r \in (0, \pi / 2)$,
$\tan\zeta_{n-k}(B_r(z)) \cdot \tan\zeta_k(B_r(z)^*) = 1$. -/
theorem tan_sphereBallMeanRadius_mul_dual_geodesicBall {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    (z : SphereAmbient n) {r : ℝ} (hr0 : 0 < r) (hr : r < Real.pi / 2) :
    Real.tan (sphereMeanRadius n (n - k) (sphereGeodesicBall z r)) *
      Real.tan (sphereMeanRadius n k (sphereDual (sphereGeodesicBall z r))) = 1 := by
  rw [sphereMeanRadius_geodesicBall hn (Nat.sub_le n k) z hr0.le hr,
    sphereDual_geodesicBall z hr0 hr,
    sphereMeanRadius_geodesicBall hn hk (-z) (by linarith) (by linarith),
    Real.tan_pi_div_two_sub, mul_inv_cancel₀ (Real.tan_pos_of_pos_of_lt_pi_div_two hr0 hr).ne']

/-- Under standard Lean axioms hyperbolic geodesic-ball base case of mean-radius polar duality:
for every $n \ge 1$, $0 \le k \le n$, and $r > 0$,
$\coth\zeta_k(B_r(e_0)) \cdot \tanh\zeta_{n-k}(B_r(e_0)^*) = 1$. -/
theorem coth_hypBallMeanRadius_mul_tanh_dual_geodesicBall {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    {r : ℝ} (hr : 0 < r) :
    (Real.cosh (hypMeanRadius n k (hypGeodesicBall HyperbolicSpace.origin r)) /
        Real.sinh (hypMeanRadius n k (hypGeodesicBall HyperbolicSpace.origin r))) *
      Real.tanh (deSitterMeanRadius n (n - k)
        (hypDeSitterDual (hypGeodesicBall HyperbolicSpace.origin r))) = 1 := by
  rw [hypMeanRadius_geodesicBall hn hk HyperbolicSpace.origin hr.le,
    hypDeSitterDual_geodesicBall_origin n hr.le,
    deSitterMeanRadius_coordSlabConst hn (Nat.sub_le n k) hr.le,
    Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.sinh_pos_iff.mpr hr).ne', (Real.cosh_pos r).ne']

end StandardAxiomsBallBaseCases

/-! ### 2. Gauss-Map Polar Duality in $\mathbb{S}^{n+1}$ and $\mathbb{H}^{n+1}/\mathbb{S}_+^{n,1}$
-/

section PolarDuality

/-- **Spherical Hadamard & Gauss-map polar duality** (do Carmo–Warner, 1970; Gerhardt, 2006,
Theorems 9.2.5 and 9.2.9): every closed, connected, smooth strictly convex domain
$K \subset \mathbb{S}^{n+1}$ ($n \ge 1$) lies in an open hemisphere $\mathcal{H}(z)$; its polar
dual $K^* \subset \mathcal{H}(-z)$ is smooth, strictly convex, with connected boundary, satisfies
$(K^*)^* = K$, swaps curvature integrals $I_{n-k}(K^*) = I_k(K)$, and identifies the Gauss map
$\nu \colon \partial K \to \partial K^*$ with $\kappa_i^* = \kappa_{\sigma(i)}^{-1}$.
Justification: irreducible published geometric-analysis pillar requiring the spherical Hadamard
hemisphere theorem, global Legendre/support-function duality on $\mathbb{S}^{n+1}$, and smooth
Weingarten eigenvalue inversion (>5,000 LOC of missing Riemannian hypersurface infrastructure). -/
megatheorem sphere_polar_duality {n : ℕ} (hn : 1 ≤ n) {K : Set (SphereAmbient n)}
    (hK : IsSphereStrictConvex K) (hconn : IsConnected (frontier K)) :
    (∃ z : SphereAmbient n,
      K ⊆ sphereOpenHemisphere z ∧ sphereDual K ⊆ sphereOpenHemisphere (-z)) ∧
    IsSphereStrictConvex (sphereDual K) ∧
    sphereDual (sphereDual K) = K ∧
    (∀ k : ℕ, k ≤ n →
      sphereCurvIntegral (n - k) (sphereDual K) = sphereCurvIntegral k K) ∧
    (∀ p ∈ frontier K, ∃ pStar ∈ frontier (sphereDual K),
      (pStar.val : EuclideanSpace ℝ (Fin (n + 2))) = sphereUnitNormal K p ∧
      ∃ σ : Equiv.Perm (Fin n), ∀ i, spherePrincipalCurvatures (sphereDual K) pStar i =
        (spherePrincipalCurvatures K p (σ i))⁻¹)

@[megatheorem_corollary] theorem isSphereStrictConvex_sphereDual {n : ℕ} (hn : 1 ≤ n)
    {K : Set (SphereAmbient n)} (hK : IsSphereStrictConvex K) (hconn : IsConnected (frontier K)) :
    IsSphereStrictConvex (sphereDual K) := (sphere_polar_duality hn hK hconn).2.1

@[megatheorem_corollary] theorem isConnected_frontier_sphereDual {n : ℕ} (hn : 1 ≤ n)
    {K : Set (SphereAmbient n)} (hK : IsSphereStrictConvex K) (hconn : IsConnected (frontier K)) :
    IsConnected (frontier (sphereDual K)) := by
  obtain ⟨z, hzK, hzDual⟩ := (sphere_polar_duality hn hK hconn).1
  exact isConnected_frontier_sphereDual_of_hemisphere hn hK.1.1 hK.1.2.1 hzK hzDual

@[megatheorem_corollary] theorem sphereDual_involutive {n : ℕ} (hn : 1 ≤ n)
    {K : Set (SphereAmbient n)} (hK : IsSphereStrictConvex K) (hconn : IsConnected (frontier K)) :
    sphereDual (sphereDual K) = K := (sphere_polar_duality hn hK hconn).2.2.1

@[megatheorem_corollary] theorem sphereCurvIntegral_sphereDual {n k : ℕ} (hn : 1 ≤ n)
    (hk : k ≤ n) {K : Set (SphereAmbient n)} (hK : IsSphereStrictConvex K)
    (hconn : IsConnected (frontier K)) :
    sphereCurvIntegral (n - k) (sphereDual K) = sphereCurvIntegral k K :=
  (sphere_polar_duality hn hK hconn).2.2.2.1 k hk

/-- **Forward hyperbolic/de Sitter Gauss-map polar duality** (Gerhardt, 2006, Theorems 10.3.1,
10.4.4, 10.4.5, and 10.4.9): for a closed, connected, smooth strictly convex domain
$K \subset \mathbb{H}^{n+1}$ ($n \ge 1$) with $e_0 \in \mathrm{int}(K)$, the bounded de Sitter
dual $K^* = \mathrm{hypDeSitterDual}(K) \subset \overline{\mathbb{S}_+^{n,1}}$ is smooth,
spacelike, strictly convex, satisfies $(K^*)^* = K$, $I_{n-k}^*(K^*) = I_k(K)$, and identifies
$\partial K \to \partial^+ K^*$ with $\kappa_i^* = \kappa_{\sigma(i)}^{-1}$.
Justification: irreducible published geometric-analysis pillar requiring global spacelike-graph
regularity of the hyperbolic Legendre dual, Gauss-map diffeomorphism pushforward, and Lorentzian
Weingarten inversion (>5,000 LOC of missing Lorentzian hypersurface infrastructure). -/
megatheorem hypDeSitterDual_duality {n : ℕ} (hn : 1 ≤ n) {K : Set (HypAmbient n)}
    (hK : IsHypStrictConvex K) (hconn : IsConnected (frontier K))
    (horig : (HyperbolicSpace.origin : HypAmbient n) ∈ interior K) :
    IsDeSitterStrictConvex (hypDeSitterDual K) ∧ deSitterHypDual (hypDeSitterDual K) = K ∧
    (∀ k : ℕ, k ≤ n →
      deSitterCurvIntegral (n - k) (hypDeSitterDual K) = hypCurvIntegral k K) ∧
    (∀ p ∈ frontier K, ∃ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      deSitterCoordPt (deSitterRadialHeight (hypDeSitterDual K) θ) θ = hypUnitNormal K p ∧
      ∃ σ : Equiv.Perm (Fin n), ∀ i, deSitterPrincipalCurvatures (hypDeSitterDual K) θ i =
        (hypPrincipalCurvatures K p (σ i))⁻¹)

/-- **Backward de Sitter/hyperbolic Gauss-map polar duality** (Gerhardt, 2006, Theorem 10.4.9):
every smooth bounded spacelike strictly convex domain
$K' \subset \overline{\mathbb{S}_+^{n,1}}$ ($n \ge 1$) has hyperbolic dual
$K = \mathrm{deSitterHypDual}(K') \subset \mathbb{H}^{n+1}$ that is smooth, strictly convex,
with connected boundary and $e_0 \in \mathrm{int}(K)$, satisfying $(K)^* = K'$,
$I_{n-k}(K) = I_k^*(K')$, and $\kappa_i = (\kappa^*_{\sigma(i)})^{-1}$.
Justification: irreducible published geometric-analysis pillar requiring global inverse Legendre
duality from de Sitter spacelike graphs to strictly convex hyperbolic domains with connected
boundary and Weingarten reciprocity (>5,000 LOC). -/
megatheorem deSitterHypDual_duality {n : ℕ} (hn : 1 ≤ n) {K' : Set (DeSitterAmbient n)}
    (hK' : IsDeSitterStrictConvex K') :
    IsHypStrictConvex (deSitterHypDual K') ∧ IsConnected (frontier (deSitterHypDual K')) ∧
    (HyperbolicSpace.origin : HypAmbient n) ∈ interior (deSitterHypDual K') ∧
    hypDeSitterDual (deSitterHypDual K') = K' ∧
    (∀ k : ℕ, k ≤ n →
      hypCurvIntegral (n - k) (deSitterHypDual K') = deSitterCurvIntegral k K') ∧
    (∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ∃ p ∈ frontier (deSitterHypDual K'),
        (p.toHyperboloid : DeSitterAmbient n) = deSitterUnitNormal K' θ ∧
        ∃ σ : Equiv.Perm (Fin n), ∀ i, hypPrincipalCurvatures (deSitterHypDual K') p i =
          (deSitterPrincipalCurvatures K' θ (σ i))⁻¹)

@[megatheorem_corollary] theorem isDeSitterStrictConvex_hypDeSitterDual {n : ℕ} (hn : 1 ≤ n)
    {K : Set (HypAmbient n)} (hK : IsHypStrictConvex K) (hconn : IsConnected (frontier K))
    (horig : (HyperbolicSpace.origin : HypAmbient n) ∈ interior K) :
    IsDeSitterStrictConvex (hypDeSitterDual K) := (hypDeSitterDual_duality hn hK hconn horig).1

@[megatheorem_corollary] theorem deSitterHypDual_hypDeSitterDual {n : ℕ} (hn : 1 ≤ n)
    {K : Set (HypAmbient n)} (hK : IsHypStrictConvex K) (hconn : IsConnected (frontier K))
    (horig : (HyperbolicSpace.origin : HypAmbient n) ∈ interior K) :
    deSitterHypDual (hypDeSitterDual K) = K := (hypDeSitterDual_duality hn hK hconn horig).2.1

@[megatheorem_corollary] theorem deSitterCurvIntegral_hypDeSitterDual {n k : ℕ} (hn : 1 ≤ n)
    (hk : k ≤ n) {K : Set (HypAmbient n)} (hK : IsHypStrictConvex K)
    (hconn : IsConnected (frontier K))
    (horig : (HyperbolicSpace.origin : HypAmbient n) ∈ interior K) :
    deSitterCurvIntegral (n - k) (hypDeSitterDual K) = hypCurvIntegral k K :=
  (hypDeSitterDual_duality hn hK hconn horig).2.2.1 k hk

@[megatheorem_corollary] theorem isHypStrictConvex_deSitterHypDual {n : ℕ} (hn : 1 ≤ n)
    {K' : Set (DeSitterAmbient n)} (hK' : IsDeSitterStrictConvex K') :
    IsHypStrictConvex (deSitterHypDual K') := (deSitterHypDual_duality hn hK').1

@[megatheorem_corollary] theorem hypDeSitterDual_deSitterHypDual {n : ℕ} (hn : 1 ≤ n)
    {K' : Set (DeSitterAmbient n)} (hK' : IsDeSitterStrictConvex K') :
    hypDeSitterDual (deSitterHypDual K') = K' := (deSitterHypDual_duality hn hK').2.2.2.1

@[megatheorem_corollary] theorem hypCurvIntegral_deSitterHypDual {n k : ℕ} (hn : 1 ≤ n)
    (hk : k ≤ n) {K' : Set (DeSitterAmbient n)} (hK' : IsDeSitterStrictConvex K') :
    hypCurvIntegral (n - k) (deSitterHypDual K') = deSitterCurvIntegral k K' :=
  (deSitterHypDual_duality hn hK').2.2.2.2.1 k hk

/-- Polar duality sends subunit-convex spacelike domains ($0 < \kappa_i^* \le 1$) to $h$-convex
hyperbolic domains ($\kappa_i \ge 1$). -/
@[megatheorem_corollary] theorem isHypHConvex_deSitterHypDual_of_subUnitConvex {n : ℕ}
    (hn : 1 ≤ n) {K' : Set (DeSitterAmbient n)} (hK' : IsDeSitterSubUnitConvex K') :
    IsHypHConvex (deSitterHypDual K') := by
  have hstrict : IsDeSitterStrictConvex K' := ⟨hK'.1, fun θ i ↦ (hK'.2 θ i).1⟩
  rcases deSitterHypDual_duality hn hstrict with ⟨hK, hconn, horig, hdual, _⟩
  refine ⟨hK.1, fun p hp j ↦ ?_⟩
  rcases (hypDeSitterDual_duality hn hK hconn horig).2.2.2 p hp with ⟨θ, _, σ, hσ⟩
  have hEq := hσ (σ.symm j); rw [hdual, Equiv.apply_symm_apply] at hEq
  have hle : (hypPrincipalCurvatures (deSitterHypDual K') p j)⁻¹ ≤ 1 :=
    hEq ▸ (hK'.2 θ (σ.symm j)).2
  exact (inv_le_one₀ (hK.2 p hp j)).mp hle

/-- Polar duality sends $h$-convex hyperbolic domains ($\kappa_i \ge 1$) with
$e_0 \in \mathrm{int}(K)$ to subunit-convex spacelike domains ($0 < \kappa_i^* \le 1$). -/
@[megatheorem_corollary] theorem isDeSitterSubUnitConvex_hypDeSitterDual_of_hConvex {n : ℕ}
    (hn : 1 ≤ n) {K : Set (HypAmbient n)} (hK : IsHypHConvex K) (hconn : IsConnected (frontier K))
    (horig : (HyperbolicSpace.origin : HypAmbient n) ∈ interior K) :
    IsDeSitterSubUnitConvex (hypDeSitterDual K) := by
  have hstrict : IsHypStrictConvex K :=
    ⟨hK.1, fun p hp i ↦ lt_of_lt_of_le zero_lt_one (hK.2 p hp i)⟩
  rcases hypDeSitterDual_duality hn hstrict hconn horig with ⟨hK', hdual, _⟩
  refine ⟨hK'.1, fun θ j ↦ ⟨hK'.2 θ j, ?_⟩⟩
  rcases (deSitterHypDual_duality hn hK').2.2.2.2.2 θ with ⟨p, hp, _, σ, hσ⟩
  have hEq := hσ (σ.symm j); rw [hdual, Equiv.apply_symm_apply] at hEq; rw [hdual] at hp
  exact (one_le_inv₀ (hK'.2 θ j)).mp (by simpa [hEq] using hK.2 p hp (σ.symm j))

end PolarDuality

/-! ### 3. Variational Formulas of Reilly, Barbosa–do Carmo–Eschenburg, and Solanes–Teufel -/

section VariationalFormulas

/-- **Euclidean first variation of volume and curvature integrals**
(Barbosa–do Carmo–Eschenburg, 1988; Reilly, 1973, Theorem A).
Justification: irreducible published variational pillar requiring Riemannian shape-operator
variation, divergence-free Newton tensor identities on $\partial K_t \subset \mathbb{R}^{n+1}$,
and smooth domain-family Reynolds transport (>5,000 LOC). -/
megatheorem reilly_euclidean_variation {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ} {t₀ : ℝ}
    {K : ℝ → Set (EuclideanAmbient n)} {X : ℝ → EuclideanAmbient n → EuclideanAmbient n}
    (hfam : IsSmoothEuclideanFamily I t₀ K X)
    (hcont : (∀ x ∈ interior (K t₀), ∀ᶠ t in 𝓝[I] t₀, x ∈ K t) ∧
      (∀ x ∈ (K t₀)ᶜ, ∀ᶠ t in 𝓝[I] t₀, x ∉ K t)) :
    HasDerivWithinAt (fun t ↦ euclideanVol (K t))
      (∫ p in frontier (K t₀),
        ⟪derivWithin (fun t ↦ X t p) I t₀, euclideanUnitNormal (K t₀) p⟫
        ∂(μHE[n] : Measure (EuclideanAmbient n))) I t₀ ∧
    ∀ k : ℕ, k ≤ n → HasDerivWithinAt (fun t ↦ euclideanCurvIntegral k (K t))
      ((n - k : ℝ) * ∫ p in frontier (K t₀),
        normElemSymm (k + 1) (euclideanPrincipalCurvatures (K t₀) p) *
          ⟪derivWithin (fun t ↦ X t p) I t₀, euclideanUnitNormal (K t₀) p⟫
        ∂(μHE[n] : Measure (EuclideanAmbient n))) I t₀

/-- **Spherical first variation of volume and curvature integrals**
(Barbosa–do Carmo–Eschenburg, 1988; Reilly, 1973, Theorem A).
Justification: irreducible published variational pillar requiring ambient spherical
second-fundamental-form variation, Codazzi–Newton divergence identities on
$\partial K_t \subset \mathbb{S}^{n+1}$, and Hausdorff surface-measure differentiation
(>5,000 LOC). -/
megatheorem reilly_sphere_variation {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ} {t₀ : ℝ}
    {K : ℝ → Set (SphereAmbient n)}
    {X : ℝ → EuclideanSpace ℝ (Fin (n + 2)) → EuclideanSpace ℝ (Fin (n + 2))}
    (hfam : IsSmoothSphereFamily I t₀ K X)
    (hcont : (∀ x ∈ interior (K t₀), ∀ᶠ t in 𝓝[I] t₀, x ∈ K t) ∧
      (∀ x ∈ (K t₀)ᶜ, ∀ᶠ t in 𝓝[I] t₀, x ∉ K t)) :
    HasDerivWithinAt (fun t ↦ sphereVol (K t))
      (∫ p in frontier (K t₀),
        ⟪derivWithin (fun t ↦ X t p.val) I t₀, sphereUnitNormal (K t₀) p⟫
        ∂(μHE[n] : Measure (SphereAmbient n))) I t₀ ∧
    ∀ k : ℕ, k ≤ n → HasDerivWithinAt (fun t ↦ sphereCurvIntegral k (K t))
      ((n - k : ℝ) * ∫ p in frontier (K t₀),
          normElemSymm (k + 1) (spherePrincipalCurvatures (K t₀) p) *
            ⟪derivWithin (fun t ↦ X t p.val) I t₀, sphereUnitNormal (K t₀) p⟫
          ∂(μHE[n] : Measure (SphereAmbient n)) -
        (k : ℝ) * ∫ p in frontier (K t₀),
          normElemSymm (k - 1) (spherePrincipalCurvatures (K t₀) p) *
            ⟪derivWithin (fun t ↦ X t p.val) I t₀, sphereUnitNormal (K t₀) p⟫
          ∂(μHE[n] : Measure (SphereAmbient n))) I t₀

/-- **Hyperbolic first variation of volume and curvature integrals**
(Barbosa–do Carmo–Eschenburg, 1988; Reilly, 1973, Theorem A).
Justification: irreducible published variational pillar requiring Lorentzian hyperbolic
shape-operator variation, Codazzi–Newton tensor divergence identities on
$\partial K_t \subset \mathbb{H}^{n+1}$, and Hausdorff surface-measure differentiation
(>5,000 LOC). -/
megatheorem reilly_hyp_variation {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ} {t₀ : ℝ}
    {K : ℝ → Set (HypAmbient n)} {X : ℝ → DeSitterAmbient n → DeSitterAmbient n}
    (hfam : IsSmoothHypFamily I t₀ K X)
    (hcont : (∀ x ∈ interior (K t₀), ∀ᶠ t in 𝓝[I] t₀, x ∈ K t) ∧
      (∀ x ∈ (K t₀)ᶜ, ∀ᶠ t in 𝓝[I] t₀, x ∉ K t)) :
    HasDerivWithinAt (fun t ↦ hypVol (K t))
      (∫ p in frontier (K t₀),
        TauCeti.lorentzForm (derivWithin (fun t ↦ X t p.toHyperboloid) I t₀)
          (hypUnitNormal (K t₀) p)
        ∂(μHE[n] : Measure (HypAmbient n))) I t₀ ∧
    ∀ k : ℕ, k ≤ n → HasDerivWithinAt (fun t ↦ hypCurvIntegral k (K t))
      ((n - k : ℝ) * ∫ p in frontier (K t₀),
          normElemSymm (k + 1) (hypPrincipalCurvatures (K t₀) p) *
            TauCeti.lorentzForm (derivWithin (fun t ↦ X t p.toHyperboloid) I t₀)
              (hypUnitNormal (K t₀) p)
          ∂(μHE[n] : Measure (HypAmbient n)) +
        (k : ℝ) * ∫ p in frontier (K t₀),
          normElemSymm (k - 1) (hypPrincipalCurvatures (K t₀) p) *
            TauCeti.lorentzForm (derivWithin (fun t ↦ X t p.toHyperboloid) I t₀)
              (hypUnitNormal (K t₀) p)
          ∂(μHE[n] : Measure (HypAmbient n))) I t₀

/-- Non-degenerate witness for `PaperLib.SpaceForm.solanes_teufel_deSitter_variation` on
$\rho(t, \theta) = r_0 + t$ ($n \ge 1$, $r_0 > 0$, $0 \le k \le n$, standard Lean axioms). -/
private theorem solanes_teufel_deSitter_variation_witness {n : ℕ} (_hn : 1 ≤ n) {r₀ : ℝ}
    (hr₀ : 0 < r₀) :
    let I : Set ℝ := Ioo (-(r₀ / 2)) (r₀ / 2)
    let ρ : ℝ → Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ := fun t _ ↦ r₀ + t
    let J (m : ℕ) : ℝ := ∫ θ : Metric.sphere (0 : EuclideanAmbient n) 1,
      normElemSymm m (deSitterPrincipalCurvatures (deSitterCoordSlab (ρ 0)) θ) *
        (derivWithin (fun t ↦ ρ t θ) I 0 * Real.cosh (ρ 0 θ) ^ n)
      ∂(volume : Measure (EuclideanAmbient n)).toSphere
    Convex ℝ I ∧ (0 : ℝ) ∈ I ∧ IsSmoothDeSitterFamily I ρ ∧
    ∀ k : ℕ, k ≤ n → HasDerivWithinAt (fun t ↦ deSitterCurvIntegral k (deSitterCoordSlab (ρ t)))
      ((n - k : ℝ) * J (k + 1) + (k : ℝ) * J (k - 1)) I 0 := by
  intro I ρ J
  have h0I : (0 : ℝ) ∈ I := ⟨by linarith, by linarith⟩
  refine ⟨convex_Ioo _ _, h0I, ⟨((contDiffOn_const (c := r₀)).add contDiffOn_fst).congr fun q hq ↦
    by simp [sphereRadialExt_def, show q.2 ≠ 0 from hq.2, ρ],
    fun t ht ↦ isSmoothDeSitterGraph_const (show 0 < r₀ + t by linarith [ht.1])⟩, fun k hk ↦ ?_⟩
  have hadd : HasDerivAt (fun t : ℝ ↦ r₀ + t) 1 0 :=
    ((hasDerivAt_const (0 : ℝ) r₀).add (hasDerivAt_id (0 : ℝ))).congr_deriv (zero_add 1)
  have hdρ : ∀ θ, derivWithin (fun t ↦ ρ t θ) I 0 = 1 :=
    fun θ ↦ hadd.hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffWithinAt h0I)
  have hJ : ∀ m ≤ n, J m =
      TauCeti.roundSphereVolume n * (Real.sinh r₀ ^ m * Real.cosh r₀ ^ (n - m)) := fun m hm ↦ by
    have hconst : (fun θ : Metric.sphere (0 : EuclideanAmbient n) 1 ↦
        normElemSymm m (deSitterPrincipalCurvatures (deSitterCoordSlab (ρ 0)) θ) *
          (derivWithin (fun t ↦ ρ t θ) I 0 * Real.cosh (ρ 0 θ) ^ n)) =
        fun _ ↦ Real.sinh r₀ ^ m * Real.cosh r₀ ^ (n - m) := funext fun θ ↦ by
      have hκ : deSitterPrincipalCurvatures (deSitterCoordSlab (ρ 0)) θ = fun _ ↦ Real.tanh r₀ :=
        funext fun i ↦ by simpa [ρ, ← deSitterCoordSlabConst_def] using
          deSitterPrincipalCurvatures_coordSlabConst n hr₀.le θ i
      rw [hκ, hdρ θ, one_mul, normElemSymm_const hm, Real.tanh_eq_sinh_div_cosh, div_pow,
        show ρ 0 θ = r₀ by simp [ρ], show Real.cosh r₀ ^ n = Real.cosh r₀ ^ m *
          Real.cosh r₀ ^ (n - m) by rw [← pow_add, Nat.add_sub_of_le hm]]
      field_simp [(Real.cosh_pos r₀).ne']
    dsimp only [J]
    rw [hconst, MeasureTheory.integral_const, Measure.real_def, toSphere_volume_univ_toReal,
      smul_eq_mul]
  have hd_c : HasDerivAt (fun t ↦ Real.cosh (r₀ + t) ^ (n - k))
      (((n - k : ℕ) : ℝ) * Real.cosh r₀ ^ (n - k - 1) * Real.sinh r₀) 0 := by
    simpa only [Function.comp_def, add_zero, mul_one] using
      (((Real.hasDerivAt_cosh (r₀ + 0)).comp 0 hadd).fun_pow (n - k))
  have hd_s : HasDerivAt (fun t ↦ Real.sinh (r₀ + t) ^ k)
      ((k : ℝ) * Real.sinh r₀ ^ (k - 1) * Real.cosh r₀) 0 := by
    simpa only [Function.comp_def, add_zero, mul_one] using
      (((Real.hasDerivAt_sinh (r₀ + 0)).comp 0 hadd).fun_pow k)
  have hfn : ∀ t ∈ I, deSitterCurvIntegral k (deSitterCoordSlab (ρ t)) =
      TauCeti.roundSphereVolume n * (Real.cosh (r₀ + t) ^ (n - k) * Real.sinh (r₀ + t) ^ k) :=
    fun t ht ↦ deSitterCurvIntegral_coordSlabConst n k hk (by dsimp only [I] at ht; linarith [ht.1])
  refine (((hd_c.mul hd_s).const_mul _).hasDerivWithinAt.congr hfn (hfn 0 h0I)).congr_deriv ?_
  have h1 : (n - k : ℝ) * J (k + 1) = TauCeti.roundSphereVolume n *
      ((((n - k : ℕ) : ℝ) * Real.cosh r₀ ^ (n - k - 1) * Real.sinh r₀) * Real.sinh r₀ ^ k) := by
    rcases eq_or_ne k n with rfl | hkn
    · simp
    · rw [hJ (k + 1) (by omega), Nat.cast_sub hk, show n - (k + 1) = n - k - 1 by omega, pow_succ]
      ring
  have h2 : (k : ℝ) * J (k - 1) = TauCeti.roundSphereVolume n *
      (Real.cosh r₀ ^ (n - k) * ((k : ℝ) * Real.sinh r₀ ^ (k - 1) * Real.cosh r₀)) := by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · rw [hJ (k - 1) (by omega), show n - (k - 1) = (n - k) + 1 by omega, pow_succ]; ring
  rw [h1, h2, add_zero]; ring

/-- First variation of Euclidean quermassintegrals ($0 \le k \le n$). -/
@[megatheorem_corollary] theorem hasDerivWithinAt_euclideanQuermass {n k : ℕ} (hn : 1 ≤ n)
    (hk : k ≤ n) {I : Set ℝ} {t₀ : ℝ} {K : ℝ → Set (EuclideanAmbient n)}
    {X : ℝ → EuclideanAmbient n → EuclideanAmbient n}
    (hfam : IsSmoothEuclideanFamily I t₀ K X)
    (hcont : (∀ x ∈ interior (K t₀), ∀ᶠ t in 𝓝[I] t₀, x ∈ K t) ∧
      (∀ x ∈ (K t₀)ᶜ, ∀ᶠ t in 𝓝[I] t₀, x ∉ K t)) :
    HasDerivWithinAt (fun t ↦ euclideanQuermass n k (K t))
      ((((n + 1 - k : ℕ) : ℝ) / ((n : ℝ) + 1)) * ∫ p in frontier (K t₀),
        normElemSymm k (euclideanPrincipalCurvatures (K t₀) p) *
          ⟪derivWithin (fun t ↦ X t p) I t₀, euclideanUnitNormal (K t₀) p⟫
        ∂(μHE[n] : Measure (EuclideanAmbient n))) I t₀ := by
  rcases reilly_euclidean_variation hn hfam hcont with ⟨hV, hI⟩
  exact hasDerivWithinAt_quermassRec hk 0 I t₀ (V := fun t ↦ euclideanVol (K t))
    (Ival := fun t j ↦ euclideanCurvIntegral j (K t)) (W := fun t j ↦ euclideanQuermass n j (K t))
    (J := fun j ↦ ∫ p in frontier (K t₀),
      normElemSymm j (euclideanPrincipalCurvatures (K t₀) p) *
        ⟪derivWithin (fun t ↦ X t p) I t₀, euclideanUnitNormal (K t₀) p⟫
      ∂(μHE[n] : Measure (EuclideanAmbient n)))
    (fun t ↦ euclideanQuermass_zero n (K t))
    (fun t ↦ by rw [euclideanQuermass_one, euclideanCurvIntegral_zero])
    (fun t m _ ↦ by rw [euclideanQuermass_add_two]; ring)
    (by simpa [normElemSymm_zero] using hV)
    (fun j hj ↦ by simpa [zero_mul, sub_zero] using hI j hj.le)

/-- First variation of spherical quermassintegrals ($0 \le k \le n$). -/
@[megatheorem_corollary] theorem hasDerivWithinAt_sphereQuermass {n k : ℕ} (hn : 1 ≤ n)
    (hk : k ≤ n) {I : Set ℝ} {t₀ : ℝ} {K : ℝ → Set (SphereAmbient n)}
    {X : ℝ → EuclideanSpace ℝ (Fin (n + 2)) → EuclideanSpace ℝ (Fin (n + 2))}
    (hfam : IsSmoothSphereFamily I t₀ K X)
    (hcont : (∀ x ∈ interior (K t₀), ∀ᶠ t in 𝓝[I] t₀, x ∈ K t) ∧
      (∀ x ∈ (K t₀)ᶜ, ∀ᶠ t in 𝓝[I] t₀, x ∉ K t)) :
    HasDerivWithinAt (fun t ↦ sphereQuermass n k (K t))
      ((((n + 1 - k : ℕ) : ℝ) / ((n : ℝ) + 1)) * ∫ p in frontier (K t₀),
        normElemSymm k (spherePrincipalCurvatures (K t₀) p) *
          ⟪derivWithin (fun t ↦ X t p.val) I t₀, sphereUnitNormal (K t₀) p⟫
        ∂(μHE[n] : Measure (SphereAmbient n))) I t₀ := by
  rcases reilly_sphere_variation hn hfam hcont with ⟨hV, hI⟩
  exact hasDerivWithinAt_quermassRec hk 1 I t₀ (V := fun t ↦ sphereVol (K t))
    (Ival := fun t j ↦ sphereCurvIntegral j (K t)) (W := fun t j ↦ sphereQuermass n j (K t))
    (J := fun j ↦ ∫ p in frontier (K t₀),
      normElemSymm j (spherePrincipalCurvatures (K t₀) p) *
        ⟪derivWithin (fun t ↦ X t p.val) I t₀, sphereUnitNormal (K t₀) p⟫
      ∂(μHE[n] : Measure (SphereAmbient n)))
    (fun t ↦ sphereQuermass_zero n (K t))
    (fun t ↦ by rw [sphereQuermass_one, sphereCurvIntegral_zero])
    (fun t m _ ↦ by rw [sphereQuermass_add_two, one_mul])
    (by simpa [normElemSymm_zero] using hV)
    (fun j hj ↦ by simpa [one_mul] using hI j hj.le)

/-- First variation of hyperbolic quermassintegrals ($0 \le k \le n$). -/
@[megatheorem_corollary] theorem hasDerivWithinAt_hypQuermass {n k : ℕ} (hn : 1 ≤ n)
    (hk : k ≤ n) {I : Set ℝ} {t₀ : ℝ} {K : ℝ → Set (HypAmbient n)}
    {X : ℝ → DeSitterAmbient n → DeSitterAmbient n}
    (hfam : IsSmoothHypFamily I t₀ K X)
    (hcont : (∀ x ∈ interior (K t₀), ∀ᶠ t in 𝓝[I] t₀, x ∈ K t) ∧
      (∀ x ∈ (K t₀)ᶜ, ∀ᶠ t in 𝓝[I] t₀, x ∉ K t)) :
    HasDerivWithinAt (fun t ↦ hypQuermass n k (K t))
      ((((n + 1 - k : ℕ) : ℝ) / ((n : ℝ) + 1)) * ∫ p in frontier (K t₀),
        normElemSymm k (hypPrincipalCurvatures (K t₀) p) *
          TauCeti.lorentzForm (derivWithin (fun t ↦ X t p.toHyperboloid) I t₀)
            (hypUnitNormal (K t₀) p)
        ∂(μHE[n] : Measure (HypAmbient n))) I t₀ := by
  rcases reilly_hyp_variation hn hfam hcont with ⟨hV, hI⟩
  exact hasDerivWithinAt_quermassRec hk (-1) I t₀ (V := fun t ↦ hypVol (K t))
    (Ival := fun t j ↦ hypCurvIntegral j (K t)) (W := fun t j ↦ hypQuermass n j (K t))
    (J := fun j ↦ ∫ p in frontier (K t₀),
      normElemSymm j (hypPrincipalCurvatures (K t₀) p) *
        TauCeti.lorentzForm (derivWithin (fun t ↦ X t p.toHyperboloid) I t₀)
          (hypUnitNormal (K t₀) p)
      ∂(μHE[n] : Measure (HypAmbient n)))
    (fun t ↦ hypQuermass_zero n (K t)) (fun t ↦ by rw [hypQuermass_one, hypCurvIntegral_zero])
    (fun t m _ ↦ by rw [hypQuermass_add_two]; ring)
    (by simpa [normElemSymm_zero] using hV)
    (fun j hj ↦ by convert hI j hj.le using 1; ring)

/-- First variation of de Sitter quermassintegrals ($0 \le k \le n$), proved under standard Lean
axioms. -/
theorem hasDerivWithinAt_deSitterQuermass {n k : ℕ} (hn : 1 ≤ n)
    (hk : k ≤ n) {I : Set ℝ} {t₀ : ℝ} (hI : Convex ℝ I) (ht₀ : t₀ ∈ I)
    {ρ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hfam : IsSmoothDeSitterFamily I ρ) :
    HasDerivWithinAt (fun t ↦ deSitterQuermass n k (deSitterCoordSlab (ρ t)))
      ((((n + 1 - k : ℕ) : ℝ) / ((n : ℝ) + 1)) *
        ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          normElemSymm k
            (deSitterPrincipalCurvatures (deSitterCoordSlab (ρ t₀)) θ) *
            (derivWithin (fun t ↦ ρ t θ) I t₀ * Real.cosh (ρ t₀ θ) ^ n)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) I t₀ := by
  have hV := hasDerivWithinAt_deSitterVol hI ht₀ hfam
  have hcurv := solanes_teufel_deSitter_variation hn hI ht₀ hfam
  exact hasDerivWithinAt_quermassRec hk (-1) I t₀
    (V := fun t ↦ deSitterVol (deSitterCoordSlab (ρ t)))
    (Ival := fun t j ↦ deSitterCurvIntegral j (deSitterCoordSlab (ρ t)))
    (W := fun t j ↦ deSitterQuermass n j (deSitterCoordSlab (ρ t)))
    (J := fun j ↦ ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      normElemSymm j (deSitterPrincipalCurvatures (deSitterCoordSlab (ρ t₀)) θ) *
        (derivWithin (fun t ↦ ρ t θ) I t₀ * Real.cosh (ρ t₀ θ) ^ n)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere)
    (fun t ↦ deSitterQuermass_zero n _)
    (fun t ↦ by rw [deSitterQuermass_one, deSitterCurvIntegral_zero])
    (fun t m _ ↦ by rw [deSitterQuermass_add_two]; ring)
    (by simpa [normElemSymm_zero] using hV)
    (fun j hj ↦ by convert hcurv j hj.le using 1; ring)

end VariationalFormulas

/-! ### 4. Dual Curvature Flows, Conservation Laws, and HMFC Identities -/

section DualFlowAndHMCF

/-- **Spherical dual variation equation** (Gerhardt, 2015; Bryan–Ivaki–Scheuer, 2020):
along any smooth strictly convex spherical variation `K t`, the dual family `t ↦ sphereDual (K t)`
admits a smooth boundary parametrization `XStar` with opposite normal-speed pairing against
$E_{n-k}(\kappa^*)\,\mathrm{d}\mu^*$ and $E_k(\kappa)\,\mathrm{d}\mu$. Proved from
`sphere_polar_duality` and `PaperLib.SpaceForm.sphereDualFlowVariation_of_dual`. -/
@[megatheorem_corollary] theorem sphere_dual_flow_variation {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ}
    {t₀ : ℝ} {K : ℝ → Set (SphereAmbient n)}
    {X : ℝ → EuclideanSpace ℝ (Fin (n + 2)) → EuclideanSpace ℝ (Fin (n + 2))}
    (hfam : IsSmoothSphereFamily I t₀ K X)
    (hcont : (∀ x ∈ interior (K t₀), ∀ᶠ t in 𝓝[I] t₀, x ∈ K t) ∧
      (∀ x ∈ (K t₀)ᶜ, ∀ᶠ t in 𝓝[I] t₀, x ∉ K t))
    (hconv : ∀ t ∈ I, IsSphereStrictConvex (K t) ∧ IsConnected (frontier (K t))) :
    ∃ XStar : ℝ → EuclideanSpace ℝ (Fin (n + 2)) → EuclideanSpace ℝ (Fin (n + 2)),
      IsSmoothSphereFamily I t₀ (fun t ↦ sphereDual (K t)) XStar ∧
      ((∀ x ∈ interior (sphereDual (K t₀)),
          ∀ᶠ t in 𝓝[I] t₀, x ∈ sphereDual (K t)) ∧
        (∀ x ∈ (sphereDual (K t₀))ᶜ, ∀ᶠ t in 𝓝[I] t₀, x ∉ sphereDual (K t))) ∧
      ∀ k : ℕ, k ≤ n →
        ∫ p in frontier (sphereDual (K t₀)),
          normElemSymm (n - k) (spherePrincipalCurvatures (sphereDual (K t₀)) p) *
            ⟪derivWithin (fun t ↦ XStar t p.val) I t₀,
              sphereUnitNormal (sphereDual (K t₀)) p⟫
          ∂(μHE[n] : Measure (SphereAmbient n)) =
        -(∫ p in frontier (K t₀),
          normElemSymm k (spherePrincipalCurvatures (K t₀) p) *
            ⟪derivWithin (fun t ↦ X t p.val) I t₀, sphereUnitNormal (K t₀) p⟫
          ∂(μHE[n] : Measure (SphereAmbient n))) := by
  refine PaperLib.SpaceForm.sphereDualFlowVariation_of_dual hn hfam hcont
    (fun t ht ↦ (hconv t ht).1)
    (fun t ht ↦ let ⟨z, hz, _⟩ :=
      (sphere_polar_duality hn (hconv t ht).1 (hconv t ht).2).1; ⟨z, hz⟩)
    (fun t ht ↦ by
      rcases sphere_polar_duality hn (hconv t ht).1 (hconv t ht).2 with
        ⟨⟨z, hz, _⟩, _, hinv, _, _⟩
      exact isSphereConvex_of_hemisphere_dual_hemisphere hz hinv.symm)
    (fun t ht ↦ (sphere_polar_duality hn (hconv t ht).1 (hconv t ht).2).2.1)
    (fun t ht ↦ (sphere_polar_duality hn (hconv t ht).1 (hconv t ht).2).2.2.2.2)
    (fun t ht pStar hpStar ↦ by
      rcases sphere_polar_duality hn (hconv t ht).1 (hconv t ht).2 with
        ⟨_, hsd, hinv, _, _⟩
      have hconn_d := isConnected_frontier_sphereDual hn (hconv t ht).1 (hconv t ht).2
      obtain ⟨p, hp, hpeq, _⟩ := (sphere_polar_duality hn hsd hconn_d).2.2.2.2 pStar hpStar
      exact ⟨p, hinv ▸ hp, hpeq⟩)

/-- **Hyperbolic/de Sitter dual variation equation** (Gerhardt, 2006, Ch. 10; Makowski, 2013,
Sec. 4; Bryan–Ivaki–Scheuer, 2020, Sec. 4, (4.3)–(4.4)): along any smooth strictly convex
hyperbolic variation `K t` containing $e_0 \in \mathrm{int}(K_t)$, the dual radial heights
`ρ t θ := deSitterRadialHeight (hypDeSitterDual (K t)) θ` form a smooth de Sitter family with
equal normal-speed pairing against $E_{n-k}(\kappa^*)\,\mathrm{d}\mu^*$ and
$E_k(\kappa)\,\mathrm{d}\mu$. Proved from `hypDeSitterDual_duality`, `deSitterHypDual_duality`,
and `PaperLib.SpaceForm.hypDualFlowVariation_of_dual`. -/
@[megatheorem_corollary] theorem hyp_dual_flow_variation {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ} {t₀ : ℝ}
    {K : ℝ → Set (HypAmbient n)} {X : ℝ → DeSitterAmbient n → DeSitterAmbient n}
    (hfam : IsSmoothHypFamily I t₀ K X)
    (_hcont : (∀ x ∈ interior (K t₀), ∀ᶠ t in 𝓝[I] t₀, x ∈ K t) ∧
      (∀ x ∈ (K t₀)ᶜ, ∀ᶠ t in 𝓝[I] t₀, x ∉ K t))
    (hconv : ∀ t ∈ I, IsHypStrictConvex (K t) ∧ IsConnected (frontier (K t)) ∧
      (HyperbolicSpace.origin : HypAmbient n) ∈ interior (K t)) :
    let ρ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ :=
      fun t θ ↦ deSitterRadialHeight (hypDeSitterDual (K t)) θ
    IsSmoothDeSitterFamily I ρ ∧
    ∀ k : ℕ, k ≤ n →
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        normElemSymm (n - k) (deSitterPrincipalCurvatures (hypDeSitterDual (K t₀)) θ) *
          (derivWithin (fun t ↦ ρ t θ) I t₀ * Real.cosh (ρ t₀ θ) ^ n)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere =
      ∫ p in frontier (K t₀),
        normElemSymm k (hypPrincipalCurvatures (K t₀) p) *
          TauCeti.lorentzForm (derivWithin (fun t ↦ X t p.toHyperboloid) I t₀)
            (hypUnitNormal (K t₀) p)
        ∂(μHE[n] : Measure (HypAmbient n)) := by
  let ρ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ :=
    fun t θ ↦ deSitterRadialHeight (hypDeSitterDual (K t)) θ
  have hslab_eq : ∀ t ∈ I,
      IsSmoothDeSitterGraph (ρ t) ∧ hypDeSitterDual (K t) = deSitterCoordSlab (ρ t) := by
    intro t ht
    obtain ⟨ρ', hρ', hKeq⟩ :=
      (hypDeSitterDual_duality hn (hconv t ht).1 (hconv t ht).2.1 (hconv t ht).2.2).1.1
    have hρeq : ρ t = ρ' := funext fun θ ↦ by
      dsimp only [ρ]; rw [hKeq, deSitterRadialHeight_coordSlab (fun ψ ↦ (hρ'.2 ψ).1.le)]
    exact ⟨hρeq ▸ hρ', hρeq ▸ hKeq⟩
  refine PaperLib.SpaceForm.hypDualFlowVariation_of_dual hfam
    (fun t ht ↦ ⟨(hconv t ht).1, by
      have hinv := (hypDeSitterDual_duality hn (hconv t ht).1 (hconv t ht).2.1 (hconv t ht).2.2).2.1
      exact hinv ▸ PaperLib.SpaceForm.isHyperbolicConvex_deSitterHypDual _⟩)
    (fun t ht ↦ (hslab_eq t ht).1)
    (fun t ht x hx θ ↦ by
      have hinv := (hypDeSitterDual_duality hn (hconv t ht).1 (hconv t ht).2.1 (hconv t ht).2.2).2.1
      exact (mem_deSitterHypDual_iff.mp (hinv.symm ▸ hx)) _ ⟨θ, rfl⟩)
    (fun t ht ↦ ⟨fun p hp ↦ by
      obtain ⟨θ, hθ, _⟩ :=
        (hypDeSitterDual_duality hn (hconv t ht).1 (hconv t ht).2.1 (hconv t ht).2.2).2.2.2 p hp
      exact ⟨θ, hθ⟩, fun θ ↦ by
      rcases hypDeSitterDual_duality hn (hconv t ht).1 (hconv t ht).2.1 (hconv t ht).2.2 with
        ⟨hds, hinv, _, _⟩
      obtain ⟨p, hp, hpeq, _⟩ := (deSitterHypDual_duality hn hds).2.2.2.2.2 θ
      exact ⟨p, hinv ▸ hp, hpeq⟩⟩)
    (fun p hp θ hθ ↦ by
      obtain ⟨θ', hθ', σ, hσ⟩ :=
        (hypDeSitterDual_duality hn (hconv t₀ hfam.1).1 (hconv t₀ hfam.1).2.1
          (hconv t₀ hfam.1).2.2).2.2.2 p hp
      have hθeq : θ = θ' :=
        (PaperLib.SpaceForm.gaussSphereMap_eq_of_deSitterCoordPt hθ).symm.trans
          (PaperLib.SpaceForm.gaussSphereMap_eq_of_deSitterCoordPt hθ')
      exact ⟨σ, hθeq ▸ hσ⟩)

/-- Spherical variational conservation law:
$\frac{\mathrm{d}}{\mathrm{d}t}\bigl[(k + 1) W_k(K_t) + (n + 1 - k) W_{n-k}(K_t^*)\bigr] = 0$. -/
@[megatheorem_corollary] theorem hasDerivWithinAt_sphereQuermass_dual_combo_zero {n k : ℕ}
    (hn : 1 ≤ n) (hk : k ≤ n) {I : Set ℝ} {t₀ : ℝ}
    {K : ℝ → Set (SphereAmbient n)}
    {X : ℝ → EuclideanSpace ℝ (Fin (n + 2)) → EuclideanSpace ℝ (Fin (n + 2))}
    (hfam : IsSmoothSphereFamily I t₀ K X)
    (hcont : (∀ x ∈ interior (K t₀), ∀ᶠ t in 𝓝[I] t₀, x ∈ K t) ∧
      (∀ x ∈ (K t₀)ᶜ, ∀ᶠ t in 𝓝[I] t₀, x ∉ K t))
    (hconv : ∀ t ∈ I, IsSphereStrictConvex (K t) ∧ IsConnected (frontier (K t))) :
    HasDerivWithinAt (fun t ↦ ((k : ℝ) + 1) * sphereQuermass n k (K t) +
        ((n + 1 - k : ℕ) : ℝ) * sphereQuermass n (n - k) (sphereDual (K t))) 0 I t₀ := by
  rcases sphere_dual_flow_variation hn hfam hcont hconv with ⟨XStar, hfam', hcont', hpair⟩
  have hW := hasDerivWithinAt_sphereQuermass hn hk hfam hcont
  have hWStar := hasDerivWithinAt_sphereQuermass hn (Nat.sub_le n k) hfam' hcont'
  let A : ℝ := ∫ p in frontier (K t₀),
    normElemSymm k (spherePrincipalCurvatures (K t₀) p) *
      ⟪derivWithin (fun t ↦ X t p.val) I t₀, sphereUnitNormal (K t₀) p⟫
    ∂(μHE[n] : Measure (SphereAmbient n))
  rw [hpair k hk, show n + 1 - (n - k) = k + 1 by omega, Nat.cast_add, Nat.cast_one] at hWStar
  have hWStar' : HasDerivWithinAt (fun t ↦ sphereQuermass n (n - k) (sphereDual (K t)))
      ((-1 : ℝ) * (((k : ℝ) + 1) / ((n : ℝ) + 1)) * A) I t₀ := by
    rw [show (-1 : ℝ) * (((k : ℝ) + 1) / ((n : ℝ) + 1)) * A =
      (((k : ℝ) + 1) / ((n : ℝ) + 1)) * (-A) by ring]
    exact hWStar
  simpa [neg_one_mul, sub_neg_eq_add] using
    hasDerivWithinAt_quermass_dual_combo n k (sgn := -1) (by norm_num) I t₀ hW hWStar'

/-- Hyperbolic/de Sitter variational conservation law:
$\frac{\mathrm{d}}{\mathrm{d}t}\bigl[(k + 1) W_k(K_t) - (n + 1 - k) W_{n-k}(K_t^*)\bigr] = 0$. -/
@[megatheorem_corollary] theorem hasDerivWithinAt_hypQuermass_dual_combo_zero {n k : ℕ}
    (hn : 1 ≤ n) (hk : k ≤ n) {I : Set ℝ} {t₀ : ℝ} (hI : Convex ℝ I)
    {K : ℝ → Set (HypAmbient n)} {X : ℝ → DeSitterAmbient n → DeSitterAmbient n}
    (hfam : IsSmoothHypFamily I t₀ K X)
    (hcont : (∀ x ∈ interior (K t₀), ∀ᶠ t in 𝓝[I] t₀, x ∈ K t) ∧
      (∀ x ∈ (K t₀)ᶜ, ∀ᶠ t in 𝓝[I] t₀, x ∉ K t))
    (hconv : ∀ t ∈ I, IsHypStrictConvex (K t) ∧ IsConnected (frontier (K t)) ∧
      (HyperbolicSpace.origin : HypAmbient n) ∈ interior (K t)) :
    HasDerivWithinAt (fun t ↦ ((k : ℝ) + 1) * hypQuermass n k (K t) -
        ((n + 1 - k : ℕ) : ℝ) * deSitterQuermass n (n - k) (hypDeSitterDual (K t)))
      0 I t₀ := by
  have ht₀ : t₀ ∈ I := hfam.1
  rcases hyp_dual_flow_variation hn hfam hcont hconv with ⟨hfam', hpair⟩
  let ρ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ :=
    fun t θ ↦ deSitterRadialHeight (hypDeSitterDual (K t)) θ
  have hslab : ∀ t ∈ I, hypDeSitterDual (K t) = deSitterCoordSlab (ρ t) := fun t ht ↦
    (deSitterCoordSlab_radialHeight_eq_self
      (isDeSitterStrictConvex_hypDeSitterDual hn (hconv t ht).1 (hconv t ht).2.1
        (hconv t ht).2.2).1).symm
  have hW := hasDerivWithinAt_hypQuermass hn hk hfam hcont
  have hWStar := hasDerivWithinAt_deSitterQuermass hn (Nat.sub_le n k) hI ht₀ hfam'
  let A : ℝ := ∫ p in frontier (K t₀),
    normElemSymm k (hypPrincipalCurvatures (K t₀) p) *
      TauCeti.lorentzForm (derivWithin (fun t ↦ X t p.toHyperboloid) I t₀)
        (hypUnitNormal (K t₀) p)
    ∂(μHE[n] : Measure (HypAmbient n))
  rw [← hslab t₀ ht₀, hpair k hk, show n + 1 - (n - k) = k + 1 by omega,
    Nat.cast_add, Nat.cast_one] at hWStar
  have hWStar' : HasDerivWithinAt (fun t ↦ deSitterQuermass n (n - k) (hypDeSitterDual (K t)))
      ((1 : ℝ) * (((k : ℝ) + 1) / ((n : ℝ) + 1)) * A) I t₀ := by
    rw [one_mul]
    exact hWStar.congr (fun t ht ↦ congrArg (deSitterQuermass n (n - k)) (hslab t ht))
      (congrArg (deSitterQuermass n (n - k)) (hslab t₀ ht₀))
  simpa [one_mul] using
    hasDerivWithinAt_quermass_dual_combo n k (sgn := 1) (by norm_num) I t₀ hW hWStar'

/-- **Beltrami-boost invariance of hyperbolic and de Sitter quermassintegrals**
(Hu–Li, 2022, Proposition 2.4): for any closed connected strictly convex
$K \subset \mathbb{H}^{n+1}$ and $z \in \mathbb{H}^{n+1}$, `beltramiBoostHyp (hypReflect z)`
preserves $W_m(K)$ for all $m \le n$; moreover, whenever $e_0, z \in \mathrm{int}(K)$, it also
preserves $W_m(K^*)$ for all $m \le n$. -/
@[megatheorem_corollary] theorem beltramiBoost_preserves_quermass {n : ℕ} (hn : 1 ≤ n)
    {K : Set (HypAmbient n)} (hK : IsHypStrictConvex K) (hconn : IsConnected (frontier K))
    (z : HypAmbient n) :
    let Ktilde : Set (HypAmbient n) := beltramiBoostHyp (hypReflect z) '' K
    IsHypStrictConvex Ktilde ∧ IsConnected (frontier Ktilde) ∧
    (∀ m : ℕ, m ≤ n → hypQuermass n m Ktilde = hypQuermass n m K) ∧
    ((HyperbolicSpace.origin : HypAmbient n) ∈ interior K → z ∈ interior K →
      (HyperbolicSpace.origin : HypAmbient n) ∈ interior Ktilde ∧
      ∀ m : ℕ, m ≤ n →
        deSitterQuermass n m (hypDeSitterDual Ktilde) =
          deSitterQuermass n m (hypDeSitterDual K)) := by
  intro Ktilde
  have hKt_strict : IsHypStrictConvex Ktilde :=
    isHypStrictConvex_beltramiBoostHyp_image (hypReflect z) hK
  have hKt_conn : IsConnected (frontier Ktilde) := by
    rw [show frontier Ktilde = (beltramiBoostHyp (hypReflect z)).toHomeomorph '' frontier K from
      ((beltramiBoostHyp (hypReflect z)).toHomeomorph.image_frontier K).symm]
    exact hconn.image _ (beltramiBoostHyp (hypReflect z)).continuous.continuousOn
  refine ⟨hKt_strict, hKt_conn,
    fun m _ ↦ hypQuermass_beltramiBoostHyp_image (hypReflect z) m hK.1, ?_⟩
  intro horig hz
  have horig_Kt : (HyperbolicSpace.origin : HypAmbient n) ∈ interior Ktilde := by
    rw [show interior Ktilde = (beltramiBoostHyp (hypReflect z)).toHomeomorph '' interior K from
      ((beltramiBoostHyp (hypReflect z)).toHomeomorph.image_interior K).symm]
    refine ⟨z, hz, hypAmbient_ext_toHyperboloid ?_⟩
    change ((beltramiBoostHyp (hypReflect z) z).toHyperboloid : DeSitterAmbient n) = _
    rw [coe_toHyperboloid_beltramiBoostHyp, ← beltramiBoost_origin_pt z,
      beltramiBoost_hypReflect_apply]
  refine ⟨horig_Kt, ?_⟩
  have hd_K := isDeSitterStrictConvex_hypDeSitterDual hn hK hconn horig
  have hd_Kt := isDeSitterStrictConvex_hypDeSitterDual hn hKt_strict hKt_conn horig_Kt
  intro m hm
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 =>
      rcases isSmoothDeSitterDomain_iff.mp hd_K.1 with ⟨ρ, hρ, hslab⟩
      rcases isSmoothDeSitterDomain_iff.mp hd_Kt.1 with ⟨ρt, hρt, hslab_t⟩
      have hgraph := deSitterUpperGraph_hypDeSitterDual_beltramiBoostHyp horig hz hd_K.1 hd_Kt.1
      have hrad : deSitterRadialHeight (hypDeSitterDual K) = ρ :=
        funext fun θ ↦ by rw [hslab, deSitterRadialHeight_coordSlab (fun ψ ↦ (hρ.2 ψ).1.le)]
      have hrad_t : deSitterRadialHeight (hypDeSitterDual Ktilde) = ρt :=
        funext fun θ ↦ by rw [hslab_t, deSitterRadialHeight_coordSlab (fun ψ ↦ (hρt.2 ψ).1.le)]
      rw [hrad, hrad_t] at hgraph
      rw [deSitterQuermass_zero, deSitterQuermass_zero, hslab, hslab_t]
      exact deSitterVol_eq_of_upperGraph_beltramiBoost hn hρ hρt (hypReflect z) hgraph
    | 1 =>
      have hc0 := deSitterCurvIntegral_hypDeSitterDual hn le_rfl hK hconn horig
      have hct0 := deSitterCurvIntegral_hypDeSitterDual hn le_rfl hKt_strict hKt_conn horig_Kt
      rw [Nat.sub_self] at hc0 hct0
      rw [deSitterQuermass_one, deSitterQuermass_one, ← deSitterCurvIntegral_zero,
        ← deSitterCurvIntegral_zero, hc0, hct0,
        hypCurvIntegral_beltramiBoostHyp_image (hypReflect z) n hK.1]
    | r + 2 =>
      have hcr := deSitterCurvIntegral_hypDeSitterDual hn (Nat.sub_le n (r + 1)) hK hconn horig
      have hctr := deSitterCurvIntegral_hypDeSitterDual hn (Nat.sub_le n (r + 1))
        hKt_strict hKt_conn horig_Kt
      rw [show n - (n - (r + 1)) = r + 1 by omega] at hcr hctr
      rw [deSitterQuermass_add_two, deSitterQuermass_add_two, hcr, hctr,
        hypCurvIntegral_beltramiBoostHyp_image (hypReflect z) (n - (r + 1)) hK.1,
        ih r (by omega) (by omega)]

/-- **Hyperbolic harmonic mean curvature flow convergence**
(for $n \ge 2$: B. Andrews, Y. Hu, and H. Li, *Adv. Math.* 375 (2020), 107393,
Theorems 1.1–1.2; for $n = 1$, curve shortening flow in $\mathbb{H}^2$ where
$E_1 / E_0 = \kappa$: M. A. Grayson, *Ann. of Math.* (2) 129 (1989), 71–111, and
M. E. Gage, *Ann. Sci. Éc. Norm. Supér.* (4) 23 (1990), 229–256; for hyperbolic/de Sitter
polar dual convergence: C. Gerhardt, *Curvature Problems*, International Press (2006),
Ch. 10): starting from any closed connected smooth strictly convex $K_0 \subset \mathbb{H}^{n+1}$
($n \ge 1$), the harmonic mean curvature flow exists on $[0, T^*)$ and shrinks $K_t$ to a point
$x_0 \in \mathrm{int}(K_0)$; after the Beltrami boost sending $x_0 \mapsto e_0$, the boosted flow
$\tilde{K}_t$ stays strictly convex with $e_0 \in \mathrm{int}(\tilde{K}_t)$, shrinks to $e_0$,
and drives its bounded de Sitter dual $\tilde{K}_t^*$ to $\Sigma_0$.
Justification: irreducible published geometric-PDE pillar combining long-time parabolic existence,
pinching/Harnack estimates, and round-point convergence of hyperbolic harmonic mean curvature flow
($n \ge 2$) and curve shortening flow ($n = 1$) with dual equator convergence (>10,000 LOC). -/
megatheorem hyp_hmcf_convergence {n : ℕ} (hn : 1 ≤ n) {K₀ : Set (HypAmbient n)}
    (hK₀ : IsHypStrictConvex K₀) (hconn₀ : IsConnected (frontier K₀)) :
    ∃ T : ℝ, 0 < T ∧ ∃ x₀ ∈ interior K₀, ∃ K' : ℝ → Set (DeSitterAmbient n),
      deSitterHypDual (K' 0) = beltramiBoostHyp (hypReflect x₀) '' K₀ ∧
      (∀ t ∈ Ico 0 T, IsDeSitterStrictConvex (K' t) ∧
        ∃ X : ℝ → DeSitterAmbient n → DeSitterAmbient n,
          IsSmoothHypFamily (Ico 0 T) t (fun s ↦ deSitterHypDual (K' s)) X ∧
          ∀ p ∈ frontier (deSitterHypDual (K' t)),
            derivWithin (fun s ↦ X s p.toHyperboloid) (Ico 0 T) t =
              -(normElemSymm n
                  (hypPrincipalCurvatures (deSitterHypDual (K' t)) p) /
                normElemSymm (n - 1)
                  (hypPrincipalCurvatures (deSitterHypDual (K' t)) p)) •
                hypUnitNormal (deSitterHypDual (K' t)) p) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] T,
        deSitterHypDual (K' t) ⊆ hypGeodesicBall HyperbolicSpace.origin ε) ∧
      (∀ j ≤ n, Tendsto (fun t ↦ hypCurvIntegral j (deSitterHypDual (K' t))) (𝓝[<] T)
        (𝓝 (if j = n then unitSphereArea n else 0)))

/-- Pointwise hyperbolic HMCF regularity, interior/exterior persistence, and negative
curvature-weighted speed integrals deduced from `hyp_hmcf_convergence` via
`deSitterHypDual_duality`, `hypDualFlowVariation_of_dual`,
`nhdsWithin_mem_and_notMem_of_smoothDeSitterFamily`, and `hyp_hmcf_integrand_neg`. -/
@[megatheorem_corollary] theorem hyp_hmcf_step_of_dual {n : ℕ} (hn : 1 ≤ n) {T : ℝ}
    {K' : ℝ → Set (DeSitterAmbient n)}
    (hstep' : ∀ t ∈ Ico 0 T, IsDeSitterStrictConvex (K' t) ∧
      ∃ X : ℝ → DeSitterAmbient n → DeSitterAmbient n,
        IsSmoothHypFamily (Ico 0 T) t (fun s ↦ deSitterHypDual (K' s)) X ∧
        ∀ p ∈ frontier (deSitterHypDual (K' t)),
          derivWithin (fun s ↦ X s p.toHyperboloid) (Ico 0 T) t =
            -(normElemSymm n
                (hypPrincipalCurvatures (deSitterHypDual (K' t)) p) /
              normElemSymm (n - 1)
                (hypPrincipalCurvatures (deSitterHypDual (K' t)) p)) •
              hypUnitNormal (deSitterHypDual (K' t)) p) :
    let K : ℝ → Set (HypAmbient n) := fun s ↦ deSitterHypDual (K' s)
    ∀ t ∈ Ico 0 T, IsHypStrictConvex (K t) ∧ IsConnected (frontier (K t)) ∧
      (HyperbolicSpace.origin : HypAmbient n) ∈ interior (K t) ∧
      (∃ X : ℝ → DeSitterAmbient n → DeSitterAmbient n,
        IsSmoothHypFamily (Ico 0 T) t K X ∧
        ((∀ x ∈ interior (K t), ∀ᶠ s in 𝓝[Ico 0 T] t, x ∈ K s) ∧
          (∀ x ∈ (K t)ᶜ, ∀ᶠ s in 𝓝[Ico 0 T] t, x ∉ K s)) ∧
        ∀ p ∈ frontier (K t), derivWithin (fun s ↦ X s p.toHyperboloid) (Ico 0 T) t =
          -(normElemSymm n (hypPrincipalCurvatures (K t) p) /
            normElemSymm (n - 1) (hypPrincipalCurvatures (K t) p)) •
            hypUnitNormal (K t) p) ∧
      ∀ m : ℕ, m ≤ n → (∫ p in frontier (K t),
        normElemSymm m (hypPrincipalCurvatures (K t) p) *
          (-(normElemSymm n (hypPrincipalCurvatures (K t) p) /
            normElemSymm (n - 1) (hypPrincipalCurvatures (K t) p)) *
            TauCeti.lorentzForm (hypUnitNormal (K t) p) (hypUnitNormal (K t) p))
        ∂(μHE[n] : Measure (HypAmbient n))) < 0 := by
  intro K t ht
  have hdual : ∀ s ∈ Ico 0 T, IsHypStrictConvex (K s) ∧ IsConnected (frontier (K s)) ∧
      (HyperbolicSpace.origin : HypAmbient n) ∈ interior (K s) ∧
      hypDeSitterDual (K s) = K' s := fun s hs ↦
    let ⟨h1, h2, h3, h4, _⟩ := deSitterHypDual_duality hn (hstep' s hs).1; ⟨h1, h2, h3, h4⟩
  have hKt := (hdual t ht).1
  obtain ⟨X, hfam, hvel⟩ := (hstep' t ht).2
  let ρ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ :=
    fun s θ ↦ deSitterRadialHeight (K' s) θ
  have hfam_ds : IsSmoothDeSitterFamily (Ico 0 T) ρ :=
    (PaperLib.SpaceForm.hypDualFlowVariation_of_dual hfam
      (fun s hs ↦ ⟨(hdual s hs).1, PaperLib.SpaceForm.isHyperbolicConvex_deSitterHypDual _⟩)
      (fun s hs ↦ by
        obtain ⟨ρ', hρ', hKeq⟩ := (hstep' s hs).1.1
        have hρeq : deSitterRadialHeight (K' s) = ρ' := funext fun θ ↦ by
          rw [hKeq, deSitterRadialHeight_coordSlab (fun ψ ↦ (hρ'.2 ψ).1.le)]
        exact hρeq ▸ hρ')
      (fun s hs x hx θ ↦ (mem_deSitterHypDual_iff.mp hx) _ ⟨θ, rfl⟩)
      (fun s hs ↦ ⟨fun p hp ↦ by
        obtain ⟨θ, hθ, _⟩ := (hypDeSitterDual_duality hn (hdual s hs).1 (hdual s hs).2.1
          (hdual s hs).2.2.1).2.2.2 p hp
        rw [(hdual s hs).2.2.2] at hθ; exact ⟨θ, hθ⟩, fun θ ↦ by
        obtain ⟨p, hp, hpeq, _⟩ := (deSitterHypDual_duality hn (hstep' s hs).1).2.2.2.2.2 θ
        exact ⟨p, hp, hpeq⟩⟩)
      (fun p hp θ hθ ↦ by
        obtain ⟨θ', hθ', σ, hσ⟩ := (hypDeSitterDual_duality hn hKt (hdual t ht).2.1
          (hdual t ht).2.2.1).2.2.2 p hp
        rw [(hdual t ht).2.2.2] at hθ'
        have hθeq : θ = θ' :=
          (PaperLib.SpaceForm.gaussSphereMap_eq_of_deSitterCoordPt hθ).symm.trans
            (PaperLib.SpaceForm.gaussSphereMap_eq_of_deSitterCoordPt hθ')
        rw [(hdual t ht).2.2.2, ← hθeq] at hσ; exact ⟨σ, hσ⟩)).1
  have hcont_ds := nhdsWithin_mem_and_notMem_of_smoothDeSitterFamily ht hfam_ds
  have heq_I : ∀ s ∈ Ico 0 T, deSitterHypDual (deSitterCoordSlab (ρ s)) = K s :=
    fun s hs ↦ congrArg deSitterHypDual (deSitterCoordSlab_radialHeight_eq_self (hstep' s hs).1.1)
  refine ⟨hKt, (hdual t ht).2.1, (hdual t ht).2.2.1, ⟨X, hfam, ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩,
    hvel⟩, fun m hm ↦ hyp_hmcf_integrand_neg hn hm hKt⟩
  · have hx' : x ∈ interior (deSitterHypDual (deSitterCoordSlab (ρ t))) := by rwa [heq_I t ht]
    filter_upwards [self_mem_nhdsWithin, hcont_ds.1 x hx'] with s hs h; rwa [← heq_I s hs]
  · have hx' : x ∈ (deSitterHypDual (deSitterCoordSlab (ρ t)))ᶜ := by rwa [heq_I t ht]
    filter_upwards [self_mem_nhdsWithin, hcont_ds.2 x hx'] with s hs h; rwa [← heq_I s hs]

/-- Every hyperbolic geodesic ball `hypGeodesicBall z r` ($r > 0$) is smooth and strictly convex
(proved under standard Lean axioms). -/
theorem isHypStrictConvex_geodesicBall {n : ℕ} (z : HypAmbient n) {r : ℝ} (hr : 0 < r) :
    IsHypStrictConvex (hypGeodesicBall z r) :=
  ⟨isSmoothHypDomain_geodesicBall z hr, fun _ hp i ↦ by
    rw [hypPrincipalCurvatures_geodesicBall z hr hp i]
    exact div_pos (Real.cosh_pos r) (Real.sinh_pos_iff.mpr hr)⟩

/-- Every hyperbolic geodesic ball `hypGeodesicBall z r` ($n \ge 1$, $r > 0$) has connected
boundary (proved under standard Lean axioms). -/
theorem isConnected_frontier_hypGeodesicBall {n : ℕ} (hn : 1 ≤ n) (z : HypAmbient n) {r : ℝ}
    (hr : 0 < r) : IsConnected (frontier (hypGeodesicBall z r)) := by
  let H := HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)
  have hsinh : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  have himg : H.symm '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (Real.sinh r) =
      hypGeodesicBall HyperbolicSpace.origin r := by
    ext p
    rw [H.image_symm, mem_preimage, mem_closedBall, dist_zero_right, hypGeodesicBall_def,
      mem_closedBall]
    have hcosh : Real.cosh (dist p HyperbolicSpace.origin) = Real.sqrt (1 + ‖H p‖ ^ 2) := by
      have hc := HyperbolicSpace.cosh_sqrt_neg_mul_dist (by norm_num : (-1 : ℝ) < 0)
        p HyperbolicSpace.origin
      simp only [neg_neg, Real.sqrt_one, one_mul, HyperbolicSpace.coe_toHyperboloid_origin,
        TauCeti.lorentzForm_apply, inner_zero_right, mul_one, zero_sub, neg_neg] at hc
      have hsymm := @HyperbolicSpace.coe_homeomorphEuclidean_symm_apply (n + 1) (-1) (H p)
      rw [H.symm_apply_apply] at hsymm; rw [hc, hsymm]
    rw [show dist p HyperbolicSpace.origin ≤ r ↔
        Real.cosh (dist p HyperbolicSpace.origin) ≤ Real.cosh r by
      rw [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg hr.le], hcosh,
      Real.sqrt_le_iff]
    exact ⟨fun hle ↦ ⟨(Real.cosh_pos r).le, by
        linarith [(sq_le_sq₀ (norm_nonneg _) hsinh.le).mpr hle, Real.cosh_sq_sub_sinh_sq r]⟩,
      fun hle ↦ (sq_le_sq₀ (norm_nonneg _) hsinh.le).mp (by linarith [Real.cosh_sq_sub_sinh_sq r])⟩
  have hfr₀ : frontier (hypGeodesicBall (HyperbolicSpace.origin : HypAmbient n) r) =
      H.symm '' Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) (Real.sinh r) := by
    rw [← himg, ← H.symm.image_frontier, frontier_closedBall 0 hsinh.ne']
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast (by omega : 1 < n + 1)
  have hconn₀ :
      IsConnected (frontier (hypGeodesicBall (HyperbolicSpace.origin : HypAmbient n) r)) :=
    hfr₀ ▸ (isConnected_sphere hrank 0 hsinh.le).image _ H.symm.continuous.continuousOn
  have hfrz : frontier (hypGeodesicBall z r) =
      (beltramiBoostHyp z).toHomeomorph ''
        frontier (hypGeodesicBall (HyperbolicSpace.origin : HypAmbient n) r) := by
    rw [← beltramiBoostHyp_image_geodesicBall_origin z r]
    exact ((beltramiBoostHyp z).toHomeomorph.image_frontier _).symm
  exact hfrz ▸ hconn₀.image _ (beltramiBoostHyp z).continuous.continuousOn

/-- Non-degenerate joint-hypothesis witness for `PaperLib.SpaceForm.hyp_hmcf_convergence` across
all dimensions $n \ge 1$, centers $z \in \mathbb{H}^{n+1}$, and radii $r > 0$ (proved under standard
Lean axioms). -/
private theorem hyp_hmcf_convergence_witness {n : ℕ} (hn : 1 ≤ n) (z : HypAmbient n) {r : ℝ}
    (hr : 0 < r) :
    IsHypStrictConvex (hypGeodesicBall z r) ∧ IsConnected (frontier (hypGeodesicBall z r)) :=
  ⟨isHypStrictConvex_geodesicBall z hr, isConnected_frontier_hypGeodesicBall hn z hr⟩

theorem tendsto_sphereQuermass_zero {n m : ℕ} (hm : m ≤ n) {T : ℝ}
    {K : ℝ → Set (SphereAmbient n)} (hV : Tendsto (fun t ↦ sphereVol (K t)) (𝓝[<] T) (𝓝 0))
    (hI : ∀ j, j < n → Tendsto (fun t ↦ sphereCurvIntegral j (K t)) (𝓝[<] T) (𝓝 0)) :
    Tendsto (fun t ↦ sphereQuermass n m (K t)) (𝓝[<] T) (𝓝 0) := by
  simpa using tendsto_quermassRec hm 1 T 0 (V := fun t ↦ sphereVol (K t))
    (Ival := fun t j ↦ sphereCurvIntegral j (K t)) (W := fun t j ↦ sphereQuermass n j (K t))
    (Ilim := fun _ ↦ 0) (Wlim := fun _ ↦ 0) (fun t ↦ sphereQuermass_zero n (K t))
    (fun t ↦ by rw [sphereQuermass_one, sphereCurvIntegral_zero])
    (fun t r _ ↦ by rw [sphereQuermass_add_two, one_mul]) rfl (by simp) (fun _ _ ↦ by simp) hV hI

theorem tendsto_hypQuermass_zero {n m : ℕ} (hm : m ≤ n) {T : ℝ}
    {K : ℝ → Set (HypAmbient n)} (hV : Tendsto (fun t ↦ hypVol (K t)) (𝓝[<] T) (𝓝 0))
    (hI : ∀ j, j < n → Tendsto (fun t ↦ hypCurvIntegral j (K t)) (𝓝[<] T) (𝓝 0)) :
    Tendsto (fun t ↦ hypQuermass n m (K t)) (𝓝[<] T) (𝓝 0) := by
  simpa using tendsto_quermassRec hm (-1) T 0 (V := fun t ↦ hypVol (K t))
    (Ival := fun t j ↦ hypCurvIntegral j (K t)) (W := fun t j ↦ hypQuermass n j (K t))
    (Ilim := fun _ ↦ 0) (Wlim := fun _ ↦ 0) (fun t ↦ hypQuermass_zero n (K t))
    (fun t ↦ by rw [hypQuermass_one, hypCurvIntegral_zero])
    (fun t r _ ↦ by rw [hypQuermass_add_two]; ring) rfl (by simp) (fun _ _ ↦ by simp) hV hI

private def sphereWlim (n : ℕ) : ℕ → ℝ
  | 0 => unitSphereArea (n + 1) / 2
  | 1 => ((n : ℝ) + 1)⁻¹ * unitSphereArea n
  | r + 2 => (((r : ℝ) + 1) / ((n : ℝ) + 1 - (r : ℝ))) * sphereWlim n r

private def deSitterWlim (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => ((n : ℝ) + 1)⁻¹ * unitSphereArea n
  | r + 2 => -(((r : ℝ) + 1) / ((n : ℝ) + 1 - (r : ℝ))) * deSitterWlim n r

private lemma sphereWlim_mul_eq_dualConst {n k : ℕ} (hk : k ≤ n) :
    ((n + 1 - k : ℕ) : ℝ) * sphereWlim n (n - k) = sphereDualConst n k :=
  sphereDualConst_eq hk (I := fun j ↦ if j = 0 then unitSphereArea n else 0)
    (W := sphereWlim n) rfl (fun j hj1 _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)) rfl
    (by simp [sphereWlim, div_eq_inv_mul]) fun j hj1 hjn ↦ by
      rcases j with _ | r; · omega
      simp only [sphereWlim, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, zero_div, zero_add, show n + 2 - (r + 1) = n + 1 - r by omega]
      rw [Nat.cast_sub (by omega)]; push_cast; ring

private lemma deSitterWlim_mul_eq_neg_hypDualConst {n k : ℕ} (hk : k ≤ n) :
    -(((n + 1 - k : ℕ) : ℝ) * deSitterWlim n (n - k)) = hypDualConst n k :=
  hypDualConst_eq hk (I := fun j ↦ if j = 0 then unitSphereArea n else 0)
    (W := deSitterWlim n) rfl (fun j hj1 _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)) rfl
    (by simp [deSitterWlim, div_eq_inv_mul]) fun j hj1 hjn ↦ by
      rcases j with _ | r; · omega
      simp only [deSitterWlim, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, zero_div, zero_add, show n + 2 - (r + 1) = n + 1 - r by omega]
      rw [Nat.cast_sub (by omega)]; push_cast; ring

private lemma sphereQuermass_image_linearIsometry {n : ℕ}
    (U : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)))
    {K : Set (SphereAmbient n)} (hK : IsSmoothSphereDomain K) (m : ℕ) :
    sphereQuermass n m ((SphereSpace.ofLinearIsometryEquiv U) '' K) = sphereQuermass n m K := by
  have hinv := sphereCurvIntegral_image_linearIsometry U hK
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => rw [sphereQuermass_zero, sphereQuermass_zero]; exact hinv.1
    | 1 => rw [sphereQuermass_one, sphereQuermass_one, hinv.2.1]
    | r + 2 =>
      rw [sphereQuermass_add_two, sphereQuermass_add_two, hinv.2.2 (r + 1), ih r (by omega)]

@[megatheorem_corollary] private lemma sphereNorthRotateSetup {n : ℕ} (hn : 1 ≤ n)
    {K₀ : Set (SphereAmbient n)} (hK₀ : IsSphereStrictConvex K₀)
    (hconn₀ : IsConnected (frontier K₀)) :
    ∃ (U : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2))),
      let K₁ : Set (SphereAmbient n) := SphereSpace.ofLinearIsometryEquiv U.symm '' K₀
      K₁ ⊆ sphereOpenHemisphere (SphereSpace.northPole : SphereAmbient n) ∧
      IsSphereStrictConvex K₁ ∧ IsConnected (frontier K₁) ∧ IsSphereConvex K₁ := by
  have hdual₀ := sphere_polar_duality hn hK₀ hconn₀
  rcases hdual₀.1 with ⟨z, hzK, _⟩
  obtain ⟨U, hU⟩ := exists_sphereLinearIsometryEquiv_northPole z
  let f : SphereAmbient n ≃ᵢ SphereAmbient n := SphereSpace.ofLinearIsometryEquiv U.symm
  have hhemi : f '' K₀ ⊆ sphereOpenHemisphere (SphereSpace.northPole : SphereAmbient n) := by
    rintro _ ⟨x, hx, rfl⟩
    have hxz := hzK hx
    rw [sphereOpenHemisphere_def, mem_ofPred_eq] at hxz ⊢
    dsimp only [f]
    rw [SphereSpace.coe_val_ofLinearIsometryEquiv,
      ← U.inner_map_map (U.symm x.val) (SphereSpace.northPole : SphereAmbient n).val,
      U.apply_symm_apply, hU]
    exact hxz
  refine ⟨U, hhemi, isSphereStrictConvex_image_linearIsometry U.symm hK₀, ?_, ?_⟩
  · rw [show frontier (f '' K₀) = f '' frontier K₀ from (f.toHomeomorph.image_frontier K₀).symm]
    exact hconn₀.image f f.continuous.continuousOn
  · exact isSphereConvex_of_hemisphere_dual_hemisphere (L := f '' sphereDual K₀) hhemi
      (by dsimp only [f]; rw [sphereDual_image_linearIsometry U.symm, hdual₀.2.2.1])

/-- **Hu–Li spherical quermassintegral conservation identity**:
$(k + 1) W_k(K) + (n + 1 - k) W_{n-k}(K^*) = C_{n,k}^{\mathbb{S}}$ for every closed, connected,
smooth strictly convex $K \subset \mathbb{S}^{n+1}$ ($n \ge 1$, $0 \le k \le n$). Proved via
projective gnomonic contraction (`SphereContractionLimits`) without requiring spherical HMCF. -/
@[megatheorem_corollary] theorem sphereQuermass_dual_linear_combo {n k : ℕ} (hn : 1 ≤ n)
    (hk : k ≤ n) {K₀ : Set (SphereAmbient n)} (hK₀ : IsSphereStrictConvex K₀)
    (hconn₀ : IsConnected (frontier K₀)) :
    ((k : ℝ) + 1) * sphereQuermass n k K₀ +
        ((n + 1 - k : ℕ) : ℝ) * sphereQuermass n (n - k) (sphereDual K₀) =
      sphereDualConst n k := by
  have hdual₀ := sphere_polar_duality hn hK₀ hconn₀
  obtain ⟨U, hK₁_hemi, hK₁_strict, hK₁_conn, hK₁_conv⟩ := sphereNorthRotateSetup hn hK₀ hconn₀
  let f : SphereAmbient n ≃ᵢ SphereAmbient n := SphereSpace.ofLinearIsometryEquiv U.symm
  let K₁ : Set (SphereAmbient n) := f '' K₀
  have hW_eq : ∀ m, sphereQuermass n m K₁ = sphereQuermass n m K₀ :=
    sphereQuermass_image_linearIsometry U.symm hK₀.1
  have hWstar_eq :
      ∀ m, sphereQuermass n m (sphereDual K₁) = sphereQuermass n m (sphereDual K₀) := by
    intro m
    rw [show sphereDual K₁ = f '' sphereDual K₀ from sphereDual_image_linearIsometry U.symm K₀]
    exact sphereQuermass_image_linearIsometry U.symm hdual₀.2.1.1 m
  rcases hK₁_strict.1.2.1 with ⟨x₀, hx₀⟩
  let y₀ : EuclideanAmbient n := sphereGnomonicNorth x₀
  let K : ℝ → Set (SphereAmbient n) := fun t ↦ sphereProjectiveContract (1 - t) y₀ '' K₁
  have hKinit : K 0 = K₁ := by
    ext x; simp only [K, sub_zero, mem_image]; constructor
    · rintro ⟨y, hy, rfl⟩; rwa [sphereProjectiveContract_one y₀ (hK₁_hemi hy)]
    · intro hx; exact ⟨x, hx, sphereProjectiveContract_one y₀ (hK₁_hemi hx)⟩
  have hK_strict : ∀ t ∈ Ico (0 : ℝ) 1, IsSphereStrictConvex (K t) := fun t ht ↦
    isSphereStrictConvex_image_sphereProjectiveContract (sub_pos.mpr ht.2) (sub_le_self 1 ht.1)
      y₀ hK₁_strict hK₁_hemi
  have hK_conn : ∀ t ∈ Ico (0 : ℝ) 1, IsConnected (frontier (K t)) := fun t ht ↦ by
    rw [show K t = sphereProjectiveContract (1 - t) y₀ '' K₁ from rfl,
      frontier_image_sphereProjectiveContract (sub_pos.mpr ht.2).ne' y₀ hK₁_strict.1.1 hK₁_hemi]
    exact hK₁_conn.image _ ((continuousOn_sphereProjectiveContract (1 - t) y₀).mono fun p hp ↦
      hK₁_hemi (hK₁_strict.1.1.isClosed.closure_eq ▸ hp.1))
  let g : ℝ → ℝ := fun t ↦ ((k : ℝ) + 1) * sphereQuermass n k (K t) +
    ((n + 1 - k : ℕ) : ℝ) * sphereQuermass n (n - k) (sphereDual (K t))
  have hg_tend_const : Tendsto g (𝓝[<] (1 : ℝ)) (𝓝 (g 0)) := (tendsto_const_nhds (x := g 0)).congr'
    (by filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
        exact (eq_of_hasDerivWithinAt_zero_Ico (fun s hs ↦ by
          obtain ⟨X, hfam, hcont_int, hcont_compl⟩ :=
            isSmoothSphereFamily_sphereProjectiveContract hK₁_strict hK₁_hemi y₀ hs
          exact hasDerivWithinAt_sphereQuermass_dual_combo_zero hn hk hfam
            ⟨hcont_int, hcont_compl⟩ fun r hr ↦ ⟨hK_strict r hr, hK_conn r hr⟩) ht).symm)
  obtain ⟨hV, hI, hVstar, hAstar⟩ :=
    tendsto_sphereProjectiveContract_limits hn hK₁_strict hK₁_conv hK₁_hemi hx₀
  let Ilim : ℕ → ℝ := fun j ↦ if j = 0 then unitSphereArea n else 0
  have hIstar_lim : ∀ j < n,
      Tendsto (fun t ↦ sphereCurvIntegral j (sphereDual (K t))) (𝓝[<] (1 : ℝ)) (𝓝 (Ilim j)) := by
    intro j hj; rcases Nat.eq_zero_or_pos j with rfl | hj1
    · simpa [Ilim, sphereCurvIntegral_zero] using hAstar
    · simp only [Ilim, hj1.ne', ↓reduceIte]
      refine (hI (n - j) (by omega)).congr' ?_
      filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      have hdual_t := sphereCurvIntegral_sphereDual hn (Nat.sub_le n j)
        (hK_strict t ht) (hK_conn t ht)
      rw [Nat.sub_sub_self hj.le] at hdual_t
      exact hdual_t.symm
  have hWstar_tend := tendsto_quermassRec (Nat.sub_le n k) 1 1
    (unitSphereArea (n + 1) / 2)
    (V := fun t ↦ sphereVol (sphereDual (K t)))
    (Ival := fun t j ↦ sphereCurvIntegral j (sphereDual (K t)))
    (W := fun t j ↦ sphereQuermass n j (sphereDual (K t))) (Ilim := Ilim) (Wlim := sphereWlim n)
    (fun t ↦ sphereQuermass_zero n _) (fun t ↦ by rw [sphereQuermass_one, sphereCurvIntegral_zero])
    (fun t r _ ↦ by rw [sphereQuermass_add_two, one_mul]) rfl rfl
    (fun r _ ↦ by simp [sphereWlim, Ilim]) hVstar hIstar_lim
  have hg_tend_lim : Tendsto g (𝓝[<] (1 : ℝ)) (𝓝 (sphereDualConst n k)) := by
    simpa [g, sphereWlim_mul_eq_dualConst hk] using
      ((tendsto_sphereQuermass_zero hk hV hI).const_mul ((k : ℝ) + 1)).add
        (hWstar_tend.const_mul ((n + 1 - k : ℕ) : ℝ))
  have hres := tendsto_nhds_unique hg_tend_const hg_tend_lim
  simpa [g, hKinit, hW_eq, hWstar_eq] using hres

/-- Strict positivity $W_m(K_0) > 0$ for every closed, connected, smooth strictly convex
$K_0 \subset \mathbb{S}^{n+1}$ ($n \ge 1$, $0 \le m \le n$). -/
@[megatheorem_corollary] theorem sphereQuermass_pos_of_strictConvex {n m : ℕ} (hn : 1 ≤ n)
    (hm : m ≤ n) {K₀ : Set (SphereAmbient n)} (hK₀ : IsSphereStrictConvex K₀)
    (hconn₀ : IsConnected (frontier K₀)) : 0 < sphereQuermass n m K₀ := by
  obtain ⟨U, hK₁_hemi, hK₁_strict, _, hK₁_conv⟩ := sphereNorthRotateSetup hn hK₀ hconn₀
  let K₁ : Set (SphereAmbient n) := SphereSpace.ofLinearIsometryEquiv U.symm '' K₀
  rw [← sphereQuermass_image_linearIsometry U.symm hK₀.1 m]
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 =>
      rw [sphereQuermass_zero]
      exact sphereVol_pos_of_nonempty_interior hn hK₁_strict.1.2.1
    | 1 =>
      rw [sphereQuermass_one]
      exact mul_pos (by positivity)
        (sphereArea_pos_of_hemisphere hn hK₁_strict.1.1 hK₁_conv hK₁_strict.1.2.1 hK₁_hemi)
    | r + 2 =>
      rw [sphereQuermass_add_two]
      have hcurv_nn : 0 ≤ sphereCurvIntegral (r + 1) K₁ := by
        rw [sphereCurvIntegral_def]
        exact setIntegral_nonneg measurableSet_frontier fun p hp ↦
          normElemSymm_nonneg (r + 1) fun i ↦ (hK₁_strict.2 p hp i).le
      have hcoeff_pos : 0 < ((r : ℝ) + 1) / ((n : ℝ) + 1 - (r : ℝ)) := by
        have hr_lt : (r : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (show r < n + 1 by omega)
        exact div_pos (by positivity) (sub_pos.mpr hr_lt)
      have hrec_pos : 0 < sphereQuermass n r K₁ := ih r (by omega) (by omega)
      nlinarith [mul_nonneg (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)) hcurv_nn,
        mul_pos hcoeff_pos hrec_pos]

/-- Strict hemisphere upper bound $(m + 1) W_m(K_0) < C_{n, n - m}^{\mathbb{S}}$ for every
closed, connected, smooth strictly convex $K_0 \subset \mathbb{S}^{n+1}$ ($n \ge 1$, $m \le n$). -/
@[megatheorem_corollary] theorem sphereQuermass_lt_half_limit_of_strictConvex {n m : ℕ}
    (hn : 1 ≤ n) (hm : m ≤ n) {K₀ : Set (SphereAmbient n)} (hK₀ : IsSphereStrictConvex K₀)
    (hconn₀ : IsConnected (frontier K₀)) :
    ((m : ℝ) + 1) * sphereQuermass n m K₀ < sphereDualConst n (n - m) := by
  have hdual := sphere_polar_duality hn hK₀ hconn₀
  have hconn_d := isConnected_frontier_sphereDual hn hK₀ hconn₀
  have hcombo := sphereQuermass_dual_linear_combo hn (Nat.sub_le n m) hdual.2.1 hconn_d
  have hpos := sphereQuermass_pos_of_strictConvex hn (Nat.sub_le n m) hdual.2.1 hconn_d
  rw [hdual.2.2.1, show n - (n - m) = m by omega,
    show n + 1 - (n - m) = m + 1 by omega, Nat.cast_add, Nat.cast_one] at hcombo
  nlinarith [mul_pos (by positivity : (0 : ℝ) < ((n - m : ℕ) : ℝ) + 1) hpos]

/-- **Hu–Li hyperbolic quermassintegral conservation identity**:
$(k + 1) W_k(K_0) - (n + 1 - k) W_{n-k}(K_0^*) = C_{n,k}^{\mathbb{H}}$ for every closed,
connected, smooth strictly convex $K_0 \subset \mathbb{H}^{n+1}$ with
$e_0 \in \mathrm{int}(K_0)$. -/
@[megatheorem_corollary] theorem hypQuermass_dual_linear_combo {n k : ℕ} (hn : 1 ≤ n)
    (hk : k ≤ n) {K₀ : Set (HypAmbient n)} (hK₀ : IsHypStrictConvex K₀)
    (hconn₀ : IsConnected (frontier K₀))
    (horig₀ : (HyperbolicSpace.origin : HypAmbient n) ∈ interior K₀) :
    ((k : ℝ) + 1) * hypQuermass n k K₀ -
        ((n + 1 - k : ℕ) : ℝ) * deSitterQuermass n (n - k) (hypDeSitterDual K₀) =
      hypDualConst n k := by
  rcases hyp_hmcf_convergence hn hK₀ hconn₀ with
    ⟨T, hT, x₀, hx₀, K', hKinit, hstep', hsub, hI_lim⟩
  let K : ℝ → Set (HypAmbient n) := fun s ↦ deSitterHypDual (K' s)
  have hstep := hyp_hmcf_step_of_dual hn hstep'
  obtain ⟨hV, hVstar⟩ := tendsto_hypVol_and_deSitterVol_zero_of_subset_ball hn hsub
  have hI : ∀ j, j < n → Tendsto (fun t ↦ hypCurvIntegral j (K t)) (𝓝[<] T) (𝓝 0) :=
    fun j hj ↦ by simpa [K, hj.ne] using hI_lim j hj.le
  let g : ℝ → ℝ := fun t ↦ ((k : ℝ) + 1) * hypQuermass n k (K t) -
    ((n + 1 - k : ℕ) : ℝ) * deSitterQuermass n (n - k) (hypDeSitterDual (K t))
  have hg_tend_const : Tendsto g (𝓝[<] T) (𝓝 (g 0)) := (tendsto_const_nhds (x := g 0)).congr'
    (by filter_upwards [Ico_mem_nhdsLT hT] with t ht
        exact (eq_of_hasDerivWithinAt_zero_Ico (fun s hs ↦ by
          rcases hstep s hs with ⟨_, _, _, ⟨X, hfam, hcont, _⟩, _⟩
          exact hasDerivWithinAt_hypQuermass_dual_combo_zero hn hk (convex_Ico 0 T) hfam hcont
            fun r hr ↦ ⟨(hstep r hr).1, (hstep r hr).2.1, (hstep r hr).2.2.1⟩) ht).symm)
  let Ilim : ℕ → ℝ := fun j ↦ if j = 0 then unitSphereArea n else 0
  have hIstar_lim : ∀ j < n,
      Tendsto (fun t ↦ deSitterCurvIntegral j (hypDeSitterDual (K t))) (𝓝[<] T) (𝓝 (Ilim j)) := by
    intro j hj
    have hev : ∀ᶠ t in 𝓝[<] T,
        deSitterCurvIntegral j (hypDeSitterDual (K t)) = hypCurvIntegral (n - j) (K t) := by
      filter_upwards [Ico_mem_nhdsLT hT] with t ht
      have heq := deSitterCurvIntegral_hypDeSitterDual hn (Nat.sub_le n j)
        (hstep t ht).1 (hstep t ht).2.1 (hstep t ht).2.2.1
      rwa [Nat.sub_sub_self hj.le] at heq
    refine Tendsto.congr' (EventuallyEq.symm hev) ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · simpa [Ilim, K] using hI_lim n le_rfl
    · simpa [Ilim, K, hj1.ne', show n - j ≠ n by omega] using hI_lim (n - j) (Nat.sub_le n j)
  have hWstar_tend := tendsto_quermassRec (Nat.sub_le n k) (-1) T 0
    (V := fun t ↦ deSitterVol (hypDeSitterDual (K t)))
    (Ival := fun t j ↦ deSitterCurvIntegral j (hypDeSitterDual (K t)))
    (W := fun t j ↦ deSitterQuermass n j (hypDeSitterDual (K t))) (Ilim := Ilim)
    (Wlim := deSitterWlim n) (fun t ↦ deSitterQuermass_zero n _)
    (fun t ↦ by rw [deSitterQuermass_one, deSitterCurvIntegral_zero])
    (fun t r _ ↦ by rw [deSitterQuermass_add_two]; ring) rfl rfl
    (fun r _ ↦ by simp only [deSitterWlim, Ilim, Nat.succ_ne_zero, ↓reduceIte]; ring)
    hVstar hIstar_lim
  have hg_tend_lim : Tendsto g (𝓝[<] T) (𝓝 (hypDualConst n k)) := by
    simpa [g, deSitterWlim_mul_eq_neg_hypDualConst hk, mul_zero, zero_sub] using
      ((tendsto_hypQuermass_zero hk hV hI).const_mul ((k : ℝ) + 1)).sub
        (hWstar_tend.const_mul ((n + 1 - k : ℕ) : ℝ))
  have hboost := beltramiBoost_preserves_quermass hn hK₀ hconn₀ x₀
  simpa [g, K, hKinit, hboost.2.2.1 k hk, (hboost.2.2.2 horig₀ hx₀).2 (n - k) (Nat.sub_le n k)]
    using tendsto_nhds_unique hg_tend_const hg_tend_lim

/-- **Hu–Li de Sitter quermassintegral conservation identity**:
$(k + 1) W_k(\mathrm{deSitterHypDual}(K')) - (n + 1 - k) W_{n-k}(K') = C_{n,k}^{\mathbb{H}}$
for every smooth bounded spacelike strictly convex $K' \subset \overline{\mathbb{S}_+^{n,1}}$. -/
@[megatheorem_corollary] theorem deSitterQuermass_dual_linear_combo {n k : ℕ} (hn : 1 ≤ n)
    (hk : k ≤ n) {K' : Set (DeSitterAmbient n)} (hK' : IsDeSitterStrictConvex K') :
    ((k : ℝ) + 1) * hypQuermass n k (deSitterHypDual K') -
        ((n + 1 - k : ℕ) : ℝ) * deSitterQuermass n (n - k) K' = hypDualConst n k := by
  rcases deSitterHypDual_duality hn hK' with ⟨hK, hconn, horig, hdual, _⟩
  simpa [hdual] using hypQuermass_dual_linear_combo hn hk hK hconn horig

/-- Strict positivity $W_m(K_0) > 0$ for every closed, connected, smooth strictly convex
$K_0 \subset \mathbb{H}^{n+1}$ ($n \ge 1$, $m \le n$). -/
@[megatheorem_corollary] theorem hypQuermass_pos_of_strictConvex {n m : ℕ} (hn : 1 ≤ n)
    (hm : m ≤ n) {K₀ : Set (HypAmbient n)} (hK₀ : IsHypStrictConvex K₀)
    (hconn₀ : IsConnected (frontier K₀)) : 0 < hypQuermass n m K₀ := by
  rcases hyp_hmcf_convergence hn hK₀ hconn₀ with ⟨T, hT, x₀, _, K', hKinit, hstep', hsub, hI_lim⟩
  let K : ℝ → Set (HypAmbient n) := fun s ↦ deSitterHypDual (K' s)
  have hstep := hyp_hmcf_step_of_dual hn hstep'
  obtain ⟨hV, _⟩ := tendsto_hypVol_and_deSitterVol_zero_of_subset_ball hn hsub
  have hI : ∀ j, j < n → Tendsto (fun t ↦ hypCurvIntegral j (K t)) (𝓝[<] T) (𝓝 0) :=
    fun j hj ↦ by simpa [K, hj.ne] using hI_lim j hj.le
  have hderiv : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun s ↦ hypQuermass n m (K s))
      ((((n + 1 - m : ℕ) : ℝ) / ((n : ℝ) + 1)) * ∫ p in frontier (K t),
        normElemSymm m (hypPrincipalCurvatures (K t) p) *
          (-(normElemSymm n (hypPrincipalCurvatures (K t) p) /
            normElemSymm (n - 1) (hypPrincipalCurvatures (K t) p)) *
            TauCeti.lorentzForm (hypUnitNormal (K t) p) (hypUnitNormal (K t) p))
        ∂(μHE[n] : Measure (HypAmbient n))) (Ico 0 T) t := fun t ht ↦ by
    rcases hstep t ht with ⟨_, _, _, ⟨X, hfam, hcont, hvel⟩, _⟩
    convert hasDerivWithinAt_hypQuermass hn hm hfam hcont using 1
    congr 1; refine setIntegral_congr_fun measurableSet_frontier fun p hp ↦ ?_
    rw [hvel p hp, map_smul]; rfl
  have hanti : StrictAntiOn (fun t ↦ hypQuermass n m (K t)) (Ico 0 T) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Ico 0 T)
      (fun t ht ↦ (hderiv t ht).continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).mono interior_subset) fun t ht ↦
      mul_neg_of_pos_of_neg (div_pos (Nat.cast_pos.mpr (by omega)) (by positivity))
        ((hstep t (interior_subset ht)).2.2.2.2 m hm)
  have hlt := strictAntiOn_tendsto_lt hT hanti (tendsto_hypQuermass_zero hm hV hI)
  rw [show K 0 = deSitterHypDual (K' 0) from rfl, hKinit] at hlt
  rwa [(beltramiBoost_preserves_quermass hn hK₀ hconn₀ x₀).2.2.1 m hm] at hlt

private lemma deSitterZeroLimit_mul_eq_neg_hypDualConst {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    ((n + 1 - k : ℕ) : ℝ) * deSitterZeroLimit n (n - k) = -hypDualConst n k := by
  have heq : ∀ m ≤ n, deSitterZeroLimit n m = deSitterWlim n m := fun m hm ↦ by
    rw [deSitterZeroLimit_eq_profile hn hm]
    induction m using Nat.strongRecOn with
    | ind m ih =>
      rcases m with _ | _ | r
      · simp [deSitterWlim]
      · simp [deSitterWlim, roundSphereVolume_eq_unitSphereArea]
      · rw [deSitterSliceProfile_def, deSitterQuermass_add_two,
          deSitterCurvIntegral_coordSlabConst n (r + 1) (by omega) le_rfl,
          Real.sinh_zero, zero_pow (by omega), mul_zero, mul_zero, mul_zero, zero_sub,
          ← deSitterSliceProfile_def, ih r (by omega) (by omega), deSitterWlim]; ring
  rw [heq (n - k) (Nat.sub_le n k), ← deSitterWlim_mul_eq_neg_hypDualConst hk, neg_neg]

/-- Strict lower bound $W_{n-k}(K') > \mathrm{deSitterZeroLimit}(n, n - k) = f_{n-k}(0)$
for every smooth bounded spacelike strictly convex $K' \subset \overline{\mathbb{S}_+^{n,1}}$
($n \ge 1$, $k \le n$). -/
@[megatheorem_corollary] theorem deSitterQuermass_gt_zero_limit_of_strictConvex {n k : ℕ}
    (hn : 1 ≤ n) (hk : k ≤ n) {K' : Set (DeSitterAmbient n)} (hK' : IsDeSitterStrictConvex K') :
    deSitterZeroLimit n (n - k) < deSitterQuermass n (n - k) K' := by
  rcases deSitterHypDual_duality hn hK' with ⟨hK, hconn, _, _, _⟩
  have hcombo := deSitterQuermass_dual_linear_combo hn hk hK'
  have hpos := hypQuermass_pos_of_strictConvex hn hk hK hconn
  have hmul : -hypDualConst n k <
      ((n + 1 - k : ℕ) : ℝ) * deSitterQuermass n (n - k) K' := by
    linarith [mul_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1) hpos]
  rw [← deSitterZeroLimit_mul_eq_neg_hypDualConst hn hk] at hmul
  exact lt_of_mul_lt_mul_left hmul (Nat.cast_nonneg _)

private lemma sphereHalfLimit_mul_eq_dualConst {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    ((k : ℝ) + 1) * sphereHalfLimit n k = sphereDualConst n (n - k) := by
  have heq : ∀ m ≤ n, sphereHalfLimit n m = sphereWlim n m := fun m hm ↦ by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      have ht := tendsto_sphereBallProfile_nhdsLT_pi_div_two hn hm
      have hev : ∀ᶠ t in 𝓝[<] (Real.pi / 2), 0 < t ∧ t < Real.pi / 2 :=
        Ioo_mem_nhdsLT Real.pi_div_two_pos
      rcases m with _ | _ | r
      · have hc : Continuous fun t ↦ TauCeti.roundSphereVolume n *
            ∫ u in (0 : ℝ)..t, Real.sin u ^ n := continuous_const.mul
          (intervalIntegral.continuous_primitive
            (fun a b ↦ (by fun_prop : Continuous _).intervalIntegrable a b) 0)
        have hval := tendsto_nhds_unique ht ((hc.continuousAt (x := Real.pi / 2)).tendsto.mono_left
          nhdsWithin_le_nhds |>.congr'
            (hev.mono fun t ht ↦ (sphereVol_geodesicBall hn _ ht.1 ht.2).symm))
        have hdiv := (div_eq_iff (TauCeti.roundSphereVolume_pos n).ne').mp
          (roundSphereVolume_succ_div n)
        rw [hval, integral_sin_pow_zero_pi_div_two, sphereWlim,
          ← roundSphereVolume_eq_unitSphereArea, hdiv]
        split_ifs <;> ring
      · have hlim : Tendsto (sphereBallProfile n 1) (𝓝[<] (Real.pi / 2))
            (𝓝 (((n : ℝ) + 1)⁻¹ * (TauCeti.roundSphereVolume n * Real.sin (Real.pi / 2) ^ n))) :=
          (((by fun_prop : Continuous fun t ↦ ((n : ℝ) + 1)⁻¹ *
              (TauCeti.roundSphereVolume n * Real.sin t ^ n)).continuousAt
            (x := Real.pi / 2)).tendsto.mono_left nhdsWithin_le_nhds).congr'
            (hev.mono fun t ht ↦ by
              rw [sphereBallProfile_def, sphereQuermass_one,
                sphereArea_geodesicBall hn _ ht.1 ht.2])
        simpa [sphereWlim, roundSphereVolume_eq_unitSphereArea] using tendsto_nhds_unique ht hlim
      · have hcurv : Tendsto (fun t ↦ ((n : ℝ) + 1)⁻¹ * (TauCeti.roundSphereVolume n *
            (Real.sin t ^ (n - (r + 1)) * Real.cos t ^ (r + 1)))) (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
          simpa [Real.cos_pi_div_two, zero_pow (Nat.succ_ne_zero r)] using
            ((by fun_prop : Continuous fun t ↦ ((n : ℝ) + 1)⁻¹ * (TauCeti.roundSphereVolume n *
              (Real.sin t ^ (n - (r + 1)) * Real.cos t ^ (r + 1)))).continuousAt
              (x := Real.pi / 2)).tendsto.mono_left nhdsWithin_le_nhds
        have hlim : Tendsto (sphereBallProfile n (r + 2)) (𝓝[<] (Real.pi / 2))
            (𝓝 (0 + (((r : ℝ) + 1) / ((n : ℝ) + 1 - (r : ℝ))) * sphereHalfLimit n r)) :=
          (hcurv.add ((tendsto_sphereBallProfile_nhdsLT_pi_div_two hn
              (by omega)).const_mul _)).congr' (hev.mono fun t ht ↦ by
            rw [sphereBallProfile_def n (r + 2), sphereQuermass_add_two,
              sphereCurvIntegral_geodesicBall hn (by omega) _ ht.1 ht.2, ← sphereBallProfile_def])
        simpa [sphereWlim, ih r (by omega) (by omega)] using tendsto_nhds_unique ht hlim
  have h := sphereWlim_mul_eq_dualConst (Nat.sub_le n k)
  rw [show n - (n - k) = k by omega, show n + 1 - (n - k) = k + 1 by omega, Nat.cast_add,
    Nat.cast_one, ← heq k hk] at h; exact h

@[megatheorem_corollary] lemma exists_sphereBallProfile_ge_of_strictConvex {n k : ℕ}
    (hn : 1 ≤ n) (hk : k ≤ n) {K : Set (SphereAmbient n)} (hK : IsSphereStrictConvex K)
    (hconn : IsConnected (frontier K)) :
    ∃ r ∈ Ico (0 : ℝ) (Real.pi / 2), sphereQuermass n k K ≤ sphereBallProfile n k r := by
  have hlt := sphereQuermass_lt_half_limit_of_strictConvex hn hk hK hconn
  rw [← sphereHalfLimit_mul_eq_dualConst hn hk] at hlt
  have hev := (tendsto_sphereBallProfile_nhdsLT_pi_div_two hn hk).eventually
    (lt_mem_nhds (lt_of_mul_lt_mul_left hlt (by positivity)))
  obtain ⟨r, hr_lt, hr_ioo⟩ := (hev.and (Ioo_mem_nhdsLT Real.pi_div_two_pos)).exists
  exact ⟨r, ⟨hr_ioo.1.le, hr_ioo.2⟩, hr_lt.le⟩

/-- Strict interior membership `ζ_k(K) ∈ (0, π / 2)` for strictly convex spherical domains. -/
@[megatheorem_corollary] theorem sphereMeanRadius_mem_Ioo_of_strictConvex {n k : ℕ} (hn : 1 ≤ n)
    (hk : k ≤ n) {K : Set (SphereAmbient n)} (hK : IsSphereStrictConvex K)
    (hconn : IsConnected (frontier K)) :
    sphereMeanRadius n k K ∈ Ioo (0 : ℝ) (Real.pi / 2) :=
  sphereMeanRadius_mem_Ioo_of_exists hn hk K (sphereQuermass_pos_of_strictConvex hn hk hK hconn)
    (exists_sphereBallProfile_ge_of_strictConvex hn hk hK hconn)

/-- Closed membership `ζ_k(K) ∈ [0, π / 2]` for strictly convex spherical domains. -/
@[megatheorem_corollary] theorem sphereMeanRadius_mem_Icc_of_strictConvex {n k : ℕ} (hn : 1 ≤ n)
    (hk : k ≤ n) {K : Set (SphereAmbient n)} (hK : IsSphereStrictConvex K)
    (hconn : IsConnected (frontier K)) : sphereMeanRadius n k K ∈ Icc (0 : ℝ) (Real.pi / 2) :=
  Ioo_subset_Icc_self (sphereMeanRadius_mem_Ioo_of_strictConvex hn hk hK hconn)

/-- Profile inverse identity `f_k(ζ_k(K)) = W_k(K)` for strictly convex spherical domains. -/
@[megatheorem_corollary] theorem apply_sphereBallProfile_meanRadius {n k : ℕ} (hn : 1 ≤ n)
    (hk : k ≤ n) {K : Set (SphereAmbient n)} (hK : IsSphereStrictConvex K)
    (hconn : IsConnected (frontier K)) :
    sphereBallProfile n k (sphereMeanRadius n k K) = sphereQuermass n k K :=
  apply_sphereBallProfile_meanRadius_of_exists hn hk K
    (sphereQuermass_pos_of_strictConvex hn hk hK hconn).le
    (exists_sphereBallProfile_ge_of_strictConvex hn hk hK hconn)

private lemma eq_of_hasDerivAt_zero_convex {s : Set ℝ} (hs : Convex ℝ s) {f : ℝ → ℝ}
    (hf : ∀ x ∈ s, HasDerivAt f 0 x) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : f x = f y := by
  have hc : ContinuousOn f s := fun z hz ↦ (hf z hz).continuousAt.continuousWithinAt
  have hd : ∀ z ∈ interior s, HasDerivWithinAt f 0 (interior s) z :=
    fun z hz ↦ (hf z (interior_subset hz)).hasDerivWithinAt
  rcases le_total x y with hxy | hyx
  · exact le_antisymm (monotoneOn_of_hasDerivWithinAt_nonneg hs hc hd (fun _ _ ↦ le_rfl) hx hy hxy)
      (antitoneOn_of_hasDerivWithinAt_nonpos hs hc hd (fun _ _ ↦ le_rfl) hx hy hxy)
  · exact le_antisymm (antitoneOn_of_hasDerivWithinAt_nonpos hs hc hd (fun _ _ ↦ le_rfl) hy hx hyx)
      (monotoneOn_of_hasDerivWithinAt_nonneg hs hc hd (fun _ _ ↦ le_rfl) hy hx hyx)

/-- **Spherical mean-radius duality**: $\tan\zeta_{n-k}(K)\,\tan\zeta_k(K^*) = 1$ for closed,
connected, smooth strictly convex $K \subset \mathbb{S}^{n+1}$ ($n \ge 1$, $0 \le k \le n$). -/
@[megatheorem_corollary] theorem tan_sphereMeanRadius_mul_sphereDual {n k : ℕ} (hn : 1 ≤ n)
    (hk : k ≤ n) {K : Set (SphereAmbient n)} (hK : IsSphereStrictConvex K)
    (hconn : IsConnected (frontier K)) :
    Real.tan (sphereMeanRadius n (n - k) K) *
      Real.tan (sphereMeanRadius n k (sphereDual K)) = 1 := by
  let g : ℝ → ℝ := fun s ↦ (((n - k : ℕ) : ℝ) + 1) * sphereBallProfile n (n - k) s +
    ((k : ℝ) + 1) * sphereBallProfile n k (Real.pi / 2 - s)
  have hg_deriv : ∀ s ∈ Ioo (0 : ℝ) (Real.pi / 2), HasDerivAt g 0 s := fun s hs ↦ by
    have h1 := (hasDerivAt_sphereBallProfile hn (Nat.sub_le n k) hs.1 hs.2).const_mul
      (((n - k : ℕ) : ℝ) + 1)
    have hsub : HasDerivAt (fun x : ℝ ↦ Real.pi / 2 - x) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub (Real.pi / 2)
    have h2 := ((hasDerivAt_sphereBallProfile hn hk (by linarith [hs.2])
      (by linarith [hs.1])).comp s hsub).const_mul ((k : ℝ) + 1)
    refine (h1.add h2).congr_deriv ?_
    rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, show n - (n - k) = k by omega,
      Nat.cast_sub hk]; ring
  have hprof : ∀ r ∈ Ioo (0 : ℝ) (Real.pi / 2), g r = sphereDualConst n (n - k) := fun r hr ↦ by
    have hconst : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g r)) := (tendsto_const_nhds (x := g r)).congr'
      (by filter_upwards [Ioo_mem_nhdsGT Real.pi_div_two_pos] with s hs
          exact eq_of_hasDerivAt_zero_convex (convex_Ioo 0 (Real.pi / 2)) hg_deriv hr hs)
    have h1 : Tendsto (sphereBallProfile n (n - k)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := ((continuousOn_sphereBallProfile hn (Nat.sub_le n k) 0
        ⟨le_rfl, Real.pi_div_two_pos⟩).tendsto).mono_left (nhdsWithin_le_iff.mpr (mem_of_superset
          (Ioo_mem_nhdsGT Real.pi_div_two_pos) fun _ (hx : _ ∈ Ioo 0 (Real.pi / 2)) ↦
            ⟨hx.1.le, hx.2⟩))
      rwa [sphereBallProfile_zero hn (Nat.sub_le n k)] at h
    have hmap : Tendsto (fun s : ℝ ↦ Real.pi / 2 - s) (𝓝[>] (0 : ℝ)) (𝓝[<] (Real.pi / 2)) := by
      have ht : Tendsto (fun s : ℝ ↦ Real.pi / 2 - s) (𝓝 (0 : ℝ)) (𝓝 (Real.pi / 2)) := by
        have hc : Continuous fun s : ℝ ↦ Real.pi / 2 - s := by fun_prop
        simpa only [sub_zero] using (hc.continuousAt (x := (0 : ℝ))).tendsto
      exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (ht.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s); exact sub_lt_self _ hs)
    have hlim : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (sphereDualConst n (n - k))) := by
      simpa [g, sphereHalfLimit_mul_eq_dualConst hn hk] using
        (h1.const_mul (((n - k : ℕ) : ℝ) + 1)).add
          (((tendsto_sphereBallProfile_nhdsLT_pi_div_two hn hk).comp hmap).const_mul ((k : ℝ) + 1))
    exact tendsto_nhds_unique hconst hlim
  have hdual := sphere_polar_duality hn hK hconn
  have hconn_d := isConnected_frontier_sphereDual hn hK hconn
  have hr := sphereMeanRadius_mem_Ioo_of_strictConvex hn (Nat.sub_le n k) hK hconn
  have hs := sphereMeanRadius_mem_Ioo_of_strictConvex hn hk hdual.2.1 hconn_d
  have hcombo := sphereQuermass_dual_linear_combo hn (Nat.sub_le n k) hK hconn
  rw [show n - (n - k) = k by omega, show n + 1 - (n - k) = k + 1 by omega, Nat.cast_add,
    Nat.cast_one, ← apply_sphereBallProfile_meanRadius hn (Nat.sub_le n k) hK hconn,
    ← apply_sphereBallProfile_meanRadius hn hk hdual.2.1 hconn_d] at hcombo
  have hpr := hprof _ hr; dsimp only [g] at hpr
  have hfeq : sphereBallProfile n k (sphereMeanRadius n k (sphereDual K)) =
      sphereBallProfile n k (Real.pi / 2 - sphereMeanRadius n (n - k) K) := by
    nlinarith [(by positivity : (0 : ℝ) < (k : ℝ) + 1)]
  have hsum := (strictMonoOn_sphereBallProfile hn hk).injOn ⟨hs.1.le, hs.2⟩
    ⟨by linarith [hr.2], by linarith [hr.1]⟩ hfeq
  rw [hsum, Real.tan_pi_div_two_sub,
    mul_inv_cancel₀ (Real.tan_pos_of_pos_of_lt_pi_div_two hr.1 hr.2).ne']

/-- **Hyperbolic/de Sitter mean-radius duality**: $\coth\zeta_k(K)\,\tanh\zeta_{n-k}(K^*) = 1$
for closed, connected, smooth strictly convex $K \subset \mathbb{H}^{n+1}$ with
$e_0 \in \mathrm{int}(K)$ ($n \ge 1$, $0 \le k \le n$). -/
@[megatheorem_corollary] theorem coth_hypMeanRadius_mul_tanh_deSitterMeanRadius {n : ℕ}
    (hn : 1 ≤ n) {k : ℕ} (hk : k ≤ n) {K : Set (HypAmbient n)} (hK : IsHypStrictConvex K)
    (hconn : IsConnected (frontier K))
    (horig : (HyperbolicSpace.origin : HypAmbient n) ∈ interior K) :
    (Real.cosh (hypMeanRadius n k K) / Real.sinh (hypMeanRadius n k K)) *
      Real.tanh (deSitterMeanRadius n (n - k) (hypDeSitterDual K)) = 1 := by
  let g : ℝ → ℝ := fun s ↦ ((k : ℝ) + 1) * hypBallProfile n k s -
    ((n + 1 - k : ℕ) : ℝ) * deSitterSliceProfile n (n - k) s
  have hg_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt g 0 s := fun s hs ↦ by
    refine (((hasDerivAt_hypBallProfile hn hk hs).const_mul ((k : ℝ) + 1)).sub
      ((hasDerivAt_deSitterSliceProfile hn (Nat.sub_le n k) hs).const_mul
        ((n + 1 - k : ℕ) : ℝ))).congr_deriv ?_
    rw [show n - (n - k) = k by omega, Nat.cast_sub hk, Nat.cast_sub (by omega : k ≤ n + 1),
      Nat.cast_add, Nat.cast_one]; ring
  have hprof : ∀ r ∈ Ioi (0 : ℝ), g r = hypDualConst n k := fun r hr ↦ by
    have hconst : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g r)) := (tendsto_const_nhds (x := g r)).congr'
      (by filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
          exact eq_of_hasDerivAt_zero_convex (convex_Ioi 0) hg_deriv hr hs)
    have h1 : Tendsto (hypBallProfile n k) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := (continuousOn_hypBallProfile hn hk 0 le_rfl).tendsto.mono_left
        (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      rwa [hypBallProfile_zero hn hk] at h
    have hlim : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (hypDualConst n k)) := by
      simpa [g, deSitterZeroLimit_mul_eq_neg_hypDualConst hn hk] using
        (h1.const_mul ((k : ℝ) + 1)).sub
          ((tendsto_deSitterSliceProfile_nhdsGT_zero hn (Nat.sub_le n k)).const_mul
            ((n + 1 - k : ℕ) : ℝ))
    exact tendsto_nhds_unique hconst hlim
  have hpos := hypQuermass_pos_of_strictConvex hn hk hK hconn
  have hr := hypMeanRadius_pos_of_pos hn hk K hpos
  have hgt := deSitterQuermass_gt_zero_limit_of_strictConvex hn hk
    (isDeSitterStrictConvex_hypDeSitterDual hn hK hconn horig)
  rw [deSitterZeroLimit_eq_profile hn (Nat.sub_le n k)] at hgt
  have hs := deSitterMeanRadius_pos_of_gt hn (Nat.sub_le n k) (hypDeSitterDual K) hgt
  have hcombo := hypQuermass_dual_linear_combo hn hk hK hconn horig
  rw [← apply_hypBallProfile_meanRadius hn hk K hpos.le, ← apply_deSitterSliceProfile_meanRadius
    hn (Nat.sub_le n k) (hypDeSitterDual K) hgt.le] at hcombo
  have hpr := hprof _ hr; dsimp only [g] at hpr
  have hfeq : deSitterSliceProfile n (n - k) (deSitterMeanRadius n (n - k) (hypDeSitterDual K)) =
      deSitterSliceProfile n (n - k) (hypMeanRadius n k K) := by
    nlinarith [(Nat.cast_pos.mpr (by omega : 0 < n + 1 - k) : (0 : ℝ) < ((n + 1 - k : ℕ) : ℝ))]
  have heq := (strictMonoOn_deSitterSliceProfile hn (Nat.sub_le n k)).injOn hs.le hr.le hfeq
  rw [heq, Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.sinh_pos_iff.mpr hr).ne', (Real.cosh_pos _).ne']

/-- **De Sitter/hyperbolic mean-radius duality**:
$\coth\zeta_k(\mathrm{deSitterHypDual}(K'))\,\tanh\zeta_{n-k}(K') = 1$ for smooth bounded
spacelike strictly convex $K' \subset \overline{\mathbb{S}_+^{n,1}}$ ($n \ge 1$, $k \le n$). -/
@[megatheorem_corollary] theorem coth_deSitterMeanRadius_mul_tanh_hypDual {n k : ℕ} (hn : 1 ≤ n)
    (hk : k ≤ n) {K' : Set (DeSitterAmbient n)} (hK' : IsDeSitterStrictConvex K') :
    (Real.cosh (hypMeanRadius n k (deSitterHypDual K')) /
        Real.sinh (hypMeanRadius n k (deSitterHypDual K'))) *
      Real.tanh (deSitterMeanRadius n (n - k) K') = 1 := by
  rcases deSitterHypDual_duality hn hK' with ⟨hK, hconn, horig, hdual, _⟩
  simpa [hdual] using coth_hypMeanRadius_mul_tanh_deSitterMeanRadius hn hk hK hconn horig
end DualFlowAndHMCF
end PaperLib.SpaceForm
