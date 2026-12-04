module

public import PaperLib.Optimization.BoxProjection.ExtendedBox
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Elliptic PDE-Constrained Lagrangians, Error Identities, Critical Cones, and Box Admissibility

Foundational functional-analytic framework for elliptic PDE-constrained optimization over convex
and finite box-constrained admissible parameter sets in real Banach and Hilbert spaces:

1. **Elliptic Lagrangian**: `Optimization.ellipticLagrangian` pairing an output functional
   `J : V → P → ℝ` with a weak-form bilinear state operator `a : P → V →L[ℝ] V →L[ℝ] ℝ` and
   right-hand side `l : P → StrongDual ℝ V`, reducing to `J u μ` at exact state solutions.
2. **Linear-quadratic output functionals**: `Optimization.linearQuadraticFunctional` and its
   exact Fréchet state gradient `Optimization.linearQuadraticStateGrad`, together with the exact
   second-order Taylor expansion `Optimization.linearQuadraticFunctional_sub_eq` and Fréchet
   differentiability `Optimization.hasFDerivAt_linearQuadraticFunctional_state`.
3. **Non-conforming dual-corrected (NCD) functionals and error identities**:
   `Optimization.ncdCorrectedFunctional`, the dual-residual representation
   `Optimization.ncdCorrected_error_identity_dual`, and the primal-residual representation
   `Optimization.ncdCorrected_error_identity_primal`.
4. **Critical cone**: `Optimization.criticalCone` defined as the orthogonal slice of
   `Optimization.bouligandTangentCone`, proving closedness, zero membership, nonnegative scaling,
   additivity, and convexity for convex constraint sets.
5. **First-order stationarity**: `Optimization.firstOrderStationarity_iff_metricProj_eq`
   characterizing variational-inequality stationarity via fixed points of `metricProj Ω (x - α • g)`
   for arbitrary positive step sizes `α > 0`, together with normal-cone and projected-gradient
   equivalences.
6. **Finite box-constrained admissible sets**: `Optimization.boxAdmissibleSet` on
   `EuclideanSpace ℝ ι`, bridging directly to `BoxProjection.extendedBox` and
   `BoxProjection.extendedEuclideanBoxProj` to prove nonemptiness, closedness, convexity,
   compactness, coordinatewise projection clamping, and box stationarity.
7. **Non-degenerate two-dimensional witness**: `Optimization.exists_ellipticLagrangian_box_witness`
   realizing a compact `[0, 2] × [1, 3]` box with active and inactive coordinates,
   projected-gradient stationarity, critical-cone separation, and non-trivial dual and primal NCD
   error identities.

All declarations are proved under standard Lean axioms.

## Main declarations

- `Optimization.ellipticLagrangian`, `Optimization.ellipticLagrangian_def`,
  `Optimization.ellipticLagrangian_eq_of_stateSol`.
- `Optimization.linearQuadraticFunctional`, `Optimization.linearQuadraticFunctional_def`,
  `Optimization.linearQuadraticStateGrad`, `Optimization.linearQuadraticStateGrad_def`,
  `Optimization.linearQuadraticStateGrad_apply`, `Optimization.linearQuadraticFunctional_sub_eq`,
  `Optimization.hasFDerivAt_linearQuadraticFunctional_state`.
- `Optimization.ncdCorrectedFunctional`, `Optimization.ncdCorrectedFunctional_def`,
  `Optimization.ncdCorrectedFunctional_eq_of_stateSol`,
  `Optimization.ncdCorrected_error_identity_dual`,
  `Optimization.ncdCorrected_error_identity_primal`.
- `Optimization.criticalCone`, `Optimization.criticalCone_def`,
  `Optimization.mem_criticalCone_iff`, `Optimization.zero_mem_criticalCone`,
  `Optimization.smul_mem_criticalCone`, `Optimization.add_mem_criticalCone`,
  `Optimization.convex_criticalCone`, `Optimization.isClosed_criticalCone`.
- `Optimization.firstOrderStationarity_iff_metricProj_eq`,
  `Optimization.firstOrderStationarity_iff_neg_mem_normalCone`,
  `Optimization.firstOrderStationarity_iff_projectedGradient_eq_zero`.
- `Optimization.boxAdmissibleSet`, `Optimization.boxAdmissibleSet_def`,
  `Optimization.mem_boxAdmissibleSet_iff`, `Optimization.boxAdmissibleSet_eq_extendedBox`,
  `Optimization.nonempty_boxAdmissibleSet_iff`, `Optimization.isClosed_boxAdmissibleSet`,
  `Optimization.convex_boxAdmissibleSet`, `Optimization.isCompact_boxAdmissibleSet`,
  `Optimization.metricProj_boxAdmissibleSet_eq_extendedEuclideanBoxProj`,
  `Optimization.metricProj_boxAdmissibleSet_apply`,
  `Optimization.firstOrderStationarity_boxAdmissibleSet_iff`.
- `Optimization.exists_ellipticLagrangian_box_witness`.
-/

public section

noncomputable section

namespace Optimization

/-! ### Elliptic Lagrangian -/

section EllipticLagrangian

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : Type*}

/-- The Lagrangian `L(u, μ, p) = J(u, μ) + (l(μ)(p) - a(μ)(u, p))` associated with an output
functional `J`, a parameter-dependent continuous bilinear state form `a`, and a parameter-dependent
continuous linear right-hand side `l`. -/
def ellipticLagrangian (J : V → P → ℝ) (a : P → V →L[ℝ] V →L[ℝ] ℝ)
    (l : P → StrongDual ℝ V) (u : V) (μ : P) (p : V) : ℝ :=
  J u μ + (l μ p - a μ u p)

/-- Definitional unfolding of `Optimization.ellipticLagrangian`. -/
theorem ellipticLagrangian_def (J : V → P → ℝ) (a : P → V →L[ℝ] V →L[ℝ] ℝ)
    (l : P → StrongDual ℝ V) (u : V) (μ : P) (p : V) :
    ellipticLagrangian J a l u μ p = J u μ + (l μ p - a μ u p) := by
  rfl

/-- At any state-multiplier pair `(u, p)` satisfying the weak state equation `a μ u p = l μ p`,
the elliptic Lagrangian coincides with the output functional `J u μ`. -/
theorem ellipticLagrangian_eq_of_stateSol {J : V → P → ℝ} {a : P → V →L[ℝ] V →L[ℝ] ℝ}
    {l : P → StrongDual ℝ V} {u : V} {μ : P} {p : V} (hstate : a μ u p = l μ p) :
    ellipticLagrangian J a l u μ p = J u μ := by
  rw [ellipticLagrangian_def, hstate, sub_self, add_zero]

end EllipticLagrangian

/-! ### Linear-Quadratic Output Functionals -/

section LinearQuadratic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : Type*}

/-- A parameter-dependent linear-quadratic output functional
`J(u, μ) = Θ(μ) + j(μ)(u) + k(μ)(u, u)` on a real normed space `V`. -/
def linearQuadraticFunctional (Θ : P → ℝ) (j : P → StrongDual ℝ V)
    (k : P → V →L[ℝ] V →L[ℝ] ℝ) (u : V) (μ : P) : ℝ :=
  Θ μ + j μ u + k μ u u

/-- Definitional unfolding of `Optimization.linearQuadraticFunctional`. -/
theorem linearQuadraticFunctional_def (Θ : P → ℝ) (j : P → StrongDual ℝ V)
    (k : P → V →L[ℝ] V →L[ℝ] ℝ) (u : V) (μ : P) :
    linearQuadraticFunctional Θ j k u μ = Θ μ + j μ u + k μ u u := by
  rfl

/-- The Fréchet state derivative `j + 2 • k.flip u` of a symmetric linear-quadratic output
functional at state `u`. -/
def linearQuadraticStateGrad (j : StrongDual ℝ V) (k : V →L[ℝ] V →L[ℝ] ℝ) (u : V) :
    StrongDual ℝ V :=
  j + (2 : ℝ) • k.flip u

/-- Definitional unfolding of `Optimization.linearQuadraticStateGrad`. -/
theorem linearQuadraticStateGrad_def (j : StrongDual ℝ V) (k : V →L[ℝ] V →L[ℝ] ℝ) (u : V) :
    linearQuadraticStateGrad j k u = j + (2 : ℝ) • k.flip u := by
  rfl

/-- Evaluation of `Optimization.linearQuadraticStateGrad` on a direction `q`. -/
@[simp] theorem linearQuadraticStateGrad_apply (j : StrongDual ℝ V)
    (k : V →L[ℝ] V →L[ℝ] ℝ) (u q : V) :
    linearQuadraticStateGrad j k u q = j q + 2 * k q u := by
  rw [linearQuadraticStateGrad_def]
  simp

/-- Exact second-order Taylor increment identity for a symmetric linear-quadratic functional. -/
theorem linearQuadraticFunctional_sub_eq {Θ : P → ℝ} {j : P → StrongDual ℝ V}
    {k : P → V →L[ℝ] V →L[ℝ] ℝ} {μ : P} (hk : ∀ v w, k μ v w = k μ w v) (u₁ u₂ : V) :
    linearQuadraticFunctional Θ j k u₁ μ - linearQuadraticFunctional Θ j k u₂ μ =
      j μ (u₁ - u₂) + 2 * k μ (u₁ - u₂) u₂ + k μ (u₁ - u₂) (u₁ - u₂) := by
  have hu₁ : u₁ = u₂ + (u₁ - u₂) := by abel
  rw [linearQuadraticFunctional_def, linearQuadraticFunctional_def, map_sub]
  have hquad : k μ u₁ u₁ - k μ u₂ u₂ =
      2 * k μ (u₁ - u₂) u₂ + k μ (u₁ - u₂) (u₁ - u₂) := by
    conv_lhs => rw [hu₁]
    simp only [map_add, FunLike.coe_add, Pi.add_apply]
    rw [hk u₂ (u₁ - u₂)]
    ring
  linarith

/-- Fréchet differentiability with respect to the state variable of a symmetric linear-quadratic
output functional, with derivative `Optimization.linearQuadraticStateGrad (j μ) (k μ) u`. -/
theorem hasFDerivAt_linearQuadraticFunctional_state {Θ : P → ℝ} {j : P → StrongDual ℝ V}
    {k : P → V →L[ℝ] V →L[ℝ] ℝ} {μ : P} (hk : ∀ v w, k μ v w = k μ w v) (u : V) :
    HasFDerivAt (fun v ↦ linearQuadraticFunctional Θ j k v μ)
      (linearQuadraticStateGrad (j μ) (k μ) u) u := by
  have hconst : HasFDerivAt (fun _ : V ↦ Θ μ) (0 : StrongDual ℝ V) u := hasFDerivAt_const _ _
  have hlin : HasFDerivAt (fun v : V ↦ j μ v) (j μ) u := (j μ).hasFDerivAt
  have hquad := (k μ).hasFDerivAt_of_bilinear (hasFDerivAt_id u) (hasFDerivAt_id u)
  have hsum := (hconst.add hlin).add hquad
  have hderiv :
      (0 + j μ) +
        (((ContinuousLinearMap.precompR V (k μ)) (id u)) (ContinuousLinearMap.id ℝ V) +
          ((ContinuousLinearMap.precompL V (k μ)) (ContinuousLinearMap.id ℝ V)) (id u)) =
        linearQuadraticStateGrad (j μ) (k μ) u := by
    ext q
    simp only [zero_add, FunLike.coe_add, Pi.add_apply, id_eq,
      ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, linearQuadraticStateGrad_apply]
    rw [hk u q]
    ring
  rw [hderiv] at hsum
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ by
    simp only [linearQuadraticFunctional_def, Pi.add_apply, id_eq])

end LinearQuadratic

/-! ### Non-Conforming Dual-Corrected Functionals and Error Identities -/

section NCDCorrected

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : Type*}

/-- The non-conforming dual-corrected (NCD) reduced output functional obtained by evaluating
`Optimization.ellipticLagrangian` along parameter-dependent primal and dual approximations
`u_r` and `p_r`. -/
def ncdCorrectedFunctional (J : V → P → ℝ) (a : P → V →L[ℝ] V →L[ℝ] ℝ)
    (l : P → StrongDual ℝ V) (u_r p_r : P → V) (μ : P) : ℝ :=
  ellipticLagrangian J a l (u_r μ) μ (p_r μ)

/-- Definitional unfolding of `Optimization.ncdCorrectedFunctional`. -/
theorem ncdCorrectedFunctional_def (J : V → P → ℝ) (a : P → V →L[ℝ] V →L[ℝ] ℝ)
    (l : P → StrongDual ℝ V) (u_r p_r : P → V) (μ : P) :
    ncdCorrectedFunctional J a l u_r p_r μ = ellipticLagrangian J a l (u_r μ) μ (p_r μ) := by
  rfl

/-- If the primal approximation `u_r μ` satisfies the weak state equation tested against `p_r μ`,
then the NCD-corrected functional coincides with `J (u_r μ) μ`. -/
theorem ncdCorrectedFunctional_eq_of_stateSol {J : V → P → ℝ} {a : P → V →L[ℝ] V →L[ℝ] ℝ}
    {l : P → StrongDual ℝ V} {u_r p_r : P → V} {μ : P}
    (hstate : a μ (u_r μ) (p_r μ) = l μ (p_r μ)) :
    ncdCorrectedFunctional J a l u_r p_r μ = J (u_r μ) μ := by
  rw [ncdCorrectedFunctional_def, ellipticLagrangian_eq_of_stateSol hstate]

/-- Dual-residual error identity for the NCD-corrected linear-quadratic functional: if `k μ` is
symmetric and `u_h` solves the weak state equation tested against `p_r`, the output error splits
into the dual residual evaluated on `u_h - u_r` plus the quadratic error term
`k μ (u_h - u_r) (u_h - u_r)`. -/
theorem ncdCorrected_error_identity_dual {Θ : P → ℝ} {j : P → StrongDual ℝ V}
    {k : P → V →L[ℝ] V →L[ℝ] ℝ} {a : P → V →L[ℝ] V →L[ℝ] ℝ} {l : P → StrongDual ℝ V}
    {μ : P} {u_h u_r p_r : V} (hk : ∀ v w, k μ v w = k μ w v)
    (hstate : a μ u_h p_r = l μ p_r) :
    linearQuadraticFunctional Θ j k u_h μ -
        ellipticLagrangian (linearQuadraticFunctional Θ j k) a l u_r μ p_r =
      (linearQuadraticStateGrad (j μ) (k μ) u_r (u_h - u_r) - a μ (u_h - u_r) p_r) +
        k μ (u_h - u_r) (u_h - u_r) := by
  rw [ellipticLagrangian_def]
  have hsub := linearQuadraticFunctional_sub_eq (Θ := Θ) (j := j) hk u_h u_r
  have ha_sub : a μ (u_h - u_r) p_r = a μ u_h p_r - a μ u_r p_r := by
    simp [map_sub]
  rw [linearQuadraticStateGrad_apply, ha_sub, hstate]
  linarith

/-- Primal-residual error identity for the NCD-corrected linear-quadratic functional: under
symmetry of `k μ`, the exact state equation tested against `p_r` and `p_h`, and the exact adjoint
equation tested against `u_h - u_r`, the output error equals the primal residual evaluated on
`p_h - p_r` minus `k μ (u_h - u_r) (u_h - u_r)`. -/
theorem ncdCorrected_error_identity_primal {Θ : P → ℝ} {j : P → StrongDual ℝ V}
    {k : P → V →L[ℝ] V →L[ℝ] ℝ} {a : P → V →L[ℝ] V →L[ℝ] ℝ} {l : P → StrongDual ℝ V}
    {μ : P} {u_h u_r p_h p_r : V} (hk : ∀ v w, k μ v w = k μ w v)
    (hstate_r : a μ u_h p_r = l μ p_r) (hstate_h : a μ u_h p_h = l μ p_h)
    (hadj : a μ (u_h - u_r) p_h = linearQuadraticStateGrad (j μ) (k μ) u_h (u_h - u_r)) :
    linearQuadraticFunctional Θ j k u_h μ -
        ellipticLagrangian (linearQuadraticFunctional Θ j k) a l u_r μ p_r =
      (l μ (p_h - p_r) - a μ u_r (p_h - p_r)) - k μ (u_h - u_r) (u_h - u_r) := by
  rw [ncdCorrected_error_identity_dual hk hstate_r]
  have hgrad_diff :
      linearQuadraticStateGrad (j μ) (k μ) u_h (u_h - u_r) -
          linearQuadraticStateGrad (j μ) (k μ) u_r (u_h - u_r) =
        2 * k μ (u_h - u_r) (u_h - u_r) := by
    simp only [linearQuadraticStateGrad_apply, map_sub, FunLike.coe_sub, Pi.sub_apply]
    ring
  have ha_diff :
      a μ (u_h - u_r) p_h - a μ (u_h - u_r) p_r =
        l μ (p_h - p_r) - a μ u_r (p_h - p_r) := by
    simp only [map_sub, FunLike.coe_sub, Pi.sub_apply]
    linarith [hstate_h, hstate_r]
  linarith

end NCDCorrected

/-! ### Critical Cone -/

section CriticalCone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The critical cone `{d ∈ T_Ω(x) | ⟪g, d⟫_ℝ = 0}` to a constraint set `Ω` at `x` with respect
to a gradient vector `g`. -/
def criticalCone (Ω : Set H) (g x : H) : Set H :=
  {d ∈ bouligandTangentCone Ω x | inner ℝ g d = 0}

/-- Definitional unfolding of `Optimization.criticalCone`. -/
theorem criticalCone_def (Ω : Set H) (g x : H) :
    criticalCone Ω g x = {d ∈ bouligandTangentCone Ω x | inner ℝ g d = 0} := by
  rfl

/-- Membership characterization for `Optimization.criticalCone`. -/
@[simp] theorem mem_criticalCone_iff {Ω : Set H} {g x d : H} :
    d ∈ criticalCone Ω g x ↔ d ∈ bouligandTangentCone Ω x ∧ inner ℝ g d = 0 := by
  rfl

/-- The critical cone is contained in the Bouligand tangent cone. -/
theorem criticalCone_subset_bouligandTangentCone (Ω : Set H) (g x : H) :
    criticalCone Ω g x ⊆ bouligandTangentCone Ω x :=
  fun _ hd ↦ hd.1

/-- Zero belongs to `Optimization.criticalCone Ω g x` whenever `x ∈ Ω`. -/
theorem zero_mem_criticalCone {Ω : Set H} {g x : H} (hx : x ∈ Ω) :
    (0 : H) ∈ criticalCone Ω g x :=
  ⟨zero_mem_bouligandTangentCone hx, inner_zero_right g⟩

/-- For convex `Ω` and `x ∈ Ω`, `Optimization.criticalCone Ω g x` is closed under nonnegative
scalar multiplication. -/
theorem smul_mem_criticalCone {Ω : Set H} (hconv : Convex ℝ Ω) {g x d : H} (hx : x ∈ Ω)
    {c : ℝ} (hc : 0 ≤ c) (hd : d ∈ criticalCone Ω g x) :
    c • d ∈ criticalCone Ω g x := by
  refine ⟨smul_mem_bouligandTangentCone hconv hx hc hd.1, ?_⟩
  rw [inner_smul_right, hd.2, mul_zero]

/-- For convex `Ω` and `x ∈ Ω`, `Optimization.criticalCone Ω g x` is closed under addition. -/
theorem add_mem_criticalCone {Ω : Set H} (hconv : Convex ℝ Ω) {g x u v : H} (hx : x ∈ Ω)
    (hu : u ∈ criticalCone Ω g x) (hv : v ∈ criticalCone Ω g x) :
    u + v ∈ criticalCone Ω g x := by
  refine ⟨add_mem_bouligandTangentCone hconv hx hu.1 hv.1, ?_⟩
  rw [inner_add_right, hu.2, hv.2, add_zero]

/-- For convex `Ω` and `x ∈ Ω`, `Optimization.criticalCone Ω g x` is convex. -/
theorem convex_criticalCone {Ω : Set H} (hconv : Convex ℝ Ω) {g x : H} (hx : x ∈ Ω) :
    Convex ℝ (criticalCone Ω g x) := by
  intro u hu v hv a b ha hb _
  exact add_mem_criticalCone hconv hx
    (smul_mem_criticalCone hconv hx ha hu)
    (smul_mem_criticalCone hconv hx hb hv)

/-- The critical cone `Optimization.criticalCone Ω g x` is always closed. -/
theorem isClosed_criticalCone (Ω : Set H) (g x : H) :
    IsClosed (criticalCone Ω g x) := by
  have heq : criticalCone Ω g x =
      bouligandTangentCone Ω x ∩ (fun d : H ↦ inner ℝ g d) ⁻¹' {0} := by
    ext d
    simp [mem_criticalCone_iff]
  rw [heq]
  exact (isClosed_bouligandTangentCone Ω x).inter
    (isClosed_singleton.preimage (continuous_const.inner continuous_id))

end CriticalCone

/-! ### First-Order Stationarity and Metric Projection -/

section FirstOrderStationarity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- First-order variational-inequality stationarity on a closed convex set `Ω` at `x ∈ Ω` is
equivalent to `x` being a fixed point of the projected-gradient step `metricProj Ω (x - α • g)`
for any positive step size `α > 0`. -/
theorem firstOrderStationarity_iff_metricProj_eq {Ω : Set H} (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {x : H} (hx : x ∈ Ω) (g : H) {α : ℝ} (hα : 0 < α) :
    (∀ y ∈ Ω, 0 ≤ inner ℝ g (y - x)) ↔ metricProj Ω (x - α • g) = x := by
  have hne : Ω.Nonempty := ⟨x, hx⟩
  rw [eq_comm, eq_metricProj_iff hne hclosed hconv]
  constructor
  · intro hstat
    refine ⟨hx, fun y hy ↦ ?_⟩
    have hsub : x - α • g - x = -(α • g) := by abel
    rw [hsub, inner_neg_left, real_inner_smul_left]
    exact neg_nonpos.mpr (mul_nonneg hα.le (hstat y hy))
  · rintro ⟨_, hvi⟩ y hy
    have hle := hvi y hy
    have hsub : x - α • g - x = -(α • g) := by abel
    rw [hsub, inner_neg_left, real_inner_smul_left, neg_nonpos] at hle
    exact (mul_nonneg_iff_right_nonneg_of_pos hα).mp hle

omit [CompleteSpace H] in
/-- First-order variational-inequality stationarity at `x ∈ Ω` is equivalent to
`-g ∈ normalCone Ω x`. -/
theorem firstOrderStationarity_iff_neg_mem_normalCone {Ω : Set H} {x : H} (hx : x ∈ Ω) (g : H) :
    (∀ y ∈ Ω, 0 ≤ inner ℝ g (y - x)) ↔ -g ∈ normalCone Ω x := by
  rw [mem_normalCone_iff]
  constructor
  · intro h
    refine ⟨hx, fun y hy ↦ ?_⟩
    rw [inner_neg_left]
    exact neg_nonpos.mpr (h y hy)
  · rintro ⟨_, h⟩ y hy
    have hle := h y hy
    rwa [inner_neg_left, neg_nonpos] at hle

/-- On a convex set `Ω` at `x ∈ Ω`, first-order stationarity is equivalent to vanishing of the
projected gradient `Optimization.projectedGradient Ω g x`. -/
theorem firstOrderStationarity_iff_projectedGradient_eq_zero {Ω : Set H} (hconv : Convex ℝ Ω)
    {x : H} (hx : x ∈ Ω) (g : H) :
    (∀ y ∈ Ω, 0 ≤ inner ℝ g (y - x)) ↔ projectedGradient Ω g x = 0 := by
  rw [firstOrderStationarity_iff_neg_mem_normalCone hx g, projectedGradient_eq_zero_iff hconv hx g]

end FirstOrderStationarity

/-! ### Finite Box-Constrained Admissible Sets -/

section BoxAdmissibleSet

/-- The finite coordinate box `{μ | ∀ i, a i ≤ μ i ∧ μ i ≤ b i}` in `EuclideanSpace ℝ ι`. -/
def boxAdmissibleSet {ι : Type*} (a b : ι → ℝ) : Set (EuclideanSpace ℝ ι) :=
  {μ | ∀ i, a i ≤ μ i ∧ μ i ≤ b i}

/-- Definitional unfolding of `Optimization.boxAdmissibleSet`. -/
theorem boxAdmissibleSet_def {ι : Type*} (a b : ι → ℝ) :
    boxAdmissibleSet a b = {μ | ∀ i, a i ≤ μ i ∧ μ i ≤ b i} := by
  rfl

/-- Membership characterization for `Optimization.boxAdmissibleSet`. -/
@[simp] theorem mem_boxAdmissibleSet_iff {ι : Type*} {a b : ι → ℝ} {μ : EuclideanSpace ℝ ι} :
    μ ∈ boxAdmissibleSet a b ↔ ∀ i, a i ≤ μ i ∧ μ i ≤ b i := by
  rfl

/-- `Optimization.boxAdmissibleSet a b` coincides with `BoxProjection.extendedBox` for the
coerced real bounds `a, b : ι → EReal`. -/
theorem boxAdmissibleSet_eq_extendedBox {ι : Type*} (a b : ι → ℝ) :
    boxAdmissibleSet a b =
      BoxProjection.extendedBox (fun i ↦ (a i : EReal)) (fun i ↦ (b i : EReal)) := by
  ext μ
  simp [BoxProjection.mem_extendedBox_iff]

/-- `Optimization.boxAdmissibleSet a b` is nonempty if and only if `a i ≤ b i` coordinatewise. -/
theorem nonempty_boxAdmissibleSet_iff {ι : Type*} (a b : ι → ℝ) :
    (boxAdmissibleSet a b).Nonempty ↔ ∀ i, a i ≤ b i := by
  rw [boxAdmissibleSet_eq_extendedBox, BoxProjection.nonempty_extendedBox_iff,
    BoxProjection.isExtendedBox_iff]
  simp

/-- `Optimization.boxAdmissibleSet a b` is closed for any finite index type `ι`. -/
theorem isClosed_boxAdmissibleSet {ι : Type*} [Finite ι] (a b : ι → ℝ) :
    IsClosed (boxAdmissibleSet a b) := by
  rw [boxAdmissibleSet_eq_extendedBox]
  exact BoxProjection.isClosed_extendedBox _ _

/-- `Optimization.boxAdmissibleSet a b` is convex. -/
theorem convex_boxAdmissibleSet {ι : Type*} (a b : ι → ℝ) :
    Convex ℝ (boxAdmissibleSet a b) := by
  rw [boxAdmissibleSet_eq_extendedBox]
  exact BoxProjection.convex_extendedBox _ _

/-- `Optimization.boxAdmissibleSet a b` is compact in `EuclideanSpace ℝ ι` for `[Finite ι]`. -/
theorem isCompact_boxAdmissibleSet {ι : Type*} [Finite ι] (a b : ι → ℝ) :
    IsCompact (boxAdmissibleSet a b) := by
  have := Fintype.ofFinite ι
  have heq : boxAdmissibleSet a b =
      (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) ''
        (Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) := by
    ext μ
    constructor
    · intro hμ
      exact ⟨WithLp.ofLp μ, fun i _ ↦ hμ i, rfl⟩
    · rintro ⟨x, hx, rfl⟩ i
      exact hx i (Set.mem_univ i)
  rw [heq]
  exact (isCompact_univ_pi fun i ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ))

/-- On a nonempty finite box `Optimization.boxAdmissibleSet a b`, the Hilbert metric projection
agrees with `BoxProjection.extendedEuclideanBoxProj`. -/
theorem metricProj_boxAdmissibleSet_eq_extendedEuclideanBoxProj {ι : Type*} [Fintype ι]
    {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i) (μ : EuclideanSpace ℝ ι) :
    metricProj (boxAdmissibleSet a b) μ =
      BoxProjection.extendedEuclideanBoxProj
        (fun i ↦ (a i : EReal)) (fun i ↦ (b i : EReal)) μ := by
  have hext : BoxProjection.IsExtendedBox (fun i ↦ (a i : EReal)) (fun i ↦ (b i : EReal)) := by
    rw [BoxProjection.isExtendedBox_iff]
    intro i
    exact ⟨EReal.coe_le_coe_iff.mpr (hab i), EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  rw [boxAdmissibleSet_eq_extendedBox,
    metricProj_eq_hilbertProjection (BoxProjection.nonempty_extendedBox_iff.mpr hext)
      (BoxProjection.isClosed_extendedBox _ _) (BoxProjection.convex_extendedBox _ _),
    BoxProjection.extendedEuclideanBoxProj_eq_hilbertProjection hext]

/-- Coordinatewise clamping formula for the metric projection onto a nonempty finite box. -/
theorem metricProj_boxAdmissibleSet_apply {ι : Type*} [Fintype ι]
    {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i) (μ : EuclideanSpace ℝ ι) (i : ι) :
    metricProj (boxAdmissibleSet a b) μ i = max (a i) (min (μ i) (b i)) := by
  rw [metricProj_boxAdmissibleSet_eq_extendedEuclideanBoxProj hab,
    BoxProjection.extendedEuclideanBoxProj_apply,
    BoxProjection.extendedScalarBoxProj_coe_coe, max_comm]

/-- Coordinatewise projected-gradient characterization of first-order stationarity on a nonempty
finite box for any positive step size `α > 0`. -/
theorem firstOrderStationarity_boxAdmissibleSet_iff {ι : Type*} [Fintype ι]
    {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i) {μ : EuclideanSpace ℝ ι}
    (hμ : μ ∈ boxAdmissibleSet a b) (g : EuclideanSpace ℝ ι) {α : ℝ} (hα : 0 < α) :
    (∀ y ∈ boxAdmissibleSet a b, 0 ≤ inner ℝ g (y - μ)) ↔
      ∀ i, max (a i) (min (μ i - α * g i) (b i)) = μ i := by
  rw [firstOrderStationarity_iff_metricProj_eq (isClosed_boxAdmissibleSet a b)
    (convex_boxAdmissibleSet a b) hμ g hα, PiLp.ext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [metricProj_boxAdmissibleSet_apply hab]
  simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]

end BoxAdmissibleSet

/-! ### Non-Degenerate Two-Dimensional Witness -/

section Witness

private def coordLinear (c₀ c₁ : ℝ) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  c₀ • EuclideanSpace.proj (0 : Fin 2) + c₁ • EuclideanSpace.proj (1 : Fin 2)

private lemma coordLinear_apply (c₀ c₁ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    coordLinear c₀ c₁ v = c₀ * v 0 + c₁ * v 1 := by
  simp [coordLinear]

private def diagBilinear (c₀ c₁ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (coordLinear c₀ 0) +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (coordLinear 0 c₁)

private lemma diagBilinear_apply (c₀ c₁ : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    diagBilinear c₀ c₁ u v = c₀ * u 0 * v 0 + c₁ * u 1 * v 1 := by
  simp only [diagBilinear, FunLike.coe_add, Pi.add_apply,
    ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj,
    FunLike.coe_smul, Pi.smul_apply, coordLinear_apply, smul_eq_mul]
  ring

private lemma diagBilinear_symm (c₀ c₁ : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    diagBilinear c₀ c₁ u v = diagBilinear c₀ c₁ v u := by
  rw [diagBilinear_apply, diagBilinear_apply]
  ring

private def witnessVec (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

private lemma witnessVec_zero (x y : ℝ) : witnessVec x y 0 = x := rfl

private lemma witnessVec_one (x y : ℝ) : witnessVec x y 1 = y := rfl

/-- Non-degenerate two-dimensional witness on `EuclideanSpace ℝ (Fin 2)` over the compact box
`[0, 2] × [1, 3]` with an active lower bound on coordinate `0` and an inactive interior value on
coordinate `1`, verifying compactness, projected-gradient stationarity, critical-cone separation,
and non-trivial dual and primal NCD error identities with nonzero state and dual errors. -/
theorem exists_ellipticLagrangian_box_witness :
    let a : Fin 2 → ℝ := ![0, 1]
    let b : Fin 2 → ℝ := ![2, 3]
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := boxAdmissibleSet a b
    let μ₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, 2]
    let g : EuclideanSpace ℝ (Fin 2) := !₂[3, 0]
    let α : ℝ := 1 / 2
    ∃ (Θ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (j l : EuclideanSpace ℝ (Fin 2) → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (k aForm : EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (u_h u_r p_h p_r : EuclideanSpace ℝ (Fin 2)),
      IsCompact Ω ∧
      μ₀ ∈ Ω ∧
      μ₀ 0 = a 0 ∧
      a 1 < μ₀ 1 ∧ μ₀ 1 < b 1 ∧
      (∀ y ∈ Ω, 0 ≤ inner ℝ g (y - μ₀)) ∧
      metricProj Ω (μ₀ - α • g) = μ₀ ∧
      (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∈ criticalCone Ω g μ₀ ∧
      (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∉ criticalCone Ω g μ₀ ∧
      u_h ≠ u_r ∧ p_h ≠ p_r ∧
      (∀ v w, k μ₀ v w = k μ₀ w v) ∧
      aForm μ₀ u_h p_r = l μ₀ p_r ∧
      aForm μ₀ u_h p_h = l μ₀ p_h ∧
      aForm μ₀ (u_h - u_r) p_h =
        linearQuadraticStateGrad (j μ₀) (k μ₀) u_h (u_h - u_r) ∧
      linearQuadraticFunctional Θ j k u_h μ₀ -
          ellipticLagrangian (linearQuadraticFunctional Θ j k) aForm l u_r μ₀ p_r =
        (linearQuadraticStateGrad (j μ₀) (k μ₀) u_r (u_h - u_r) -
          aForm μ₀ (u_h - u_r) p_r) + k μ₀ (u_h - u_r) (u_h - u_r) ∧
      linearQuadraticFunctional Θ j k u_h μ₀ -
          ellipticLagrangian (linearQuadraticFunctional Θ j k) aForm l u_r μ₀ p_r =
        (l μ₀ (p_h - p_r) - aForm μ₀ u_r (p_h - p_r)) -
          k μ₀ (u_h - u_r) (u_h - u_r) ∧
      linearQuadraticFunctional Θ j k u_h μ₀ -
          ellipticLagrangian (linearQuadraticFunctional Θ j k) aForm l u_r μ₀ p_r = -2 := by
  intro a b Ω μ₀ g α
  let Θ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
  let j : EuclideanSpace ℝ (Fin 2) → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    fun _ ↦ coordLinear (-2) 1
  let l : EuclideanSpace ℝ (Fin 2) → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    fun _ ↦ coordLinear 4 6
  let k : EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    fun _ ↦ diagBilinear 1 2
  let aForm : EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    fun μ ↦ diagBilinear (2 + μ 0) (1 + μ 1)
  let u_h : EuclideanSpace ℝ (Fin 2) := witnessVec 2 2
  let u_r : EuclideanSpace ℝ (Fin 2) := witnessVec 1 2
  let p_h : EuclideanSpace ℝ (Fin 2) := witnessVec 1 3
  let p_r : EuclideanSpace ℝ (Fin 2) := witnessVec (3 / 2) 1
  have hμ₀_0 : μ₀ 0 = 0 := rfl
  have hμ₀_1 : μ₀ 1 = 2 := rfl
  have hg_0 : g 0 = 3 := rfl
  have hg_1 : g 1 = 0 := rfl
  have ha_0 : a 0 = 0 := rfl
  have ha_1 : a 1 = 1 := rfl
  have hb_0 : b 0 = 2 := rfl
  have hb_1 : b 1 = 3 := rfl
  have hμ₀ : μ₀ ∈ Ω := by
    intro i; fin_cases i <;> dsimp
    · change a 0 ≤ μ₀ 0 ∧ μ₀ 0 ≤ b 0
      rw [hμ₀_0, ha_0, hb_0]; norm_num
    · change a 1 ≤ μ₀ 1 ∧ μ₀ 1 ≤ b 1
      rw [hμ₀_1, ha_1, hb_1]; norm_num
  have hstat : ∀ y ∈ Ω, 0 ≤ inner ℝ g (y - μ₀) := by
    intro y hy
    have h0 : 0 ≤ y 0 := (hy 0).1
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    rw [hg_0, hg_1, hμ₀_0, hμ₀_1]
    linarith
  have hproj : metricProj Ω (μ₀ - α • g) = μ₀ :=
    (firstOrderStationarity_iff_metricProj_eq (isClosed_boxAdmissibleSet a b)
      (convex_boxAdmissibleSet a b) hμ₀ g (by norm_num [α])).mp hstat
  have hcrit_in : (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∈ criticalCone Ω g μ₀ := by
    refine ⟨?_, ?_⟩
    · have hsub_mem : witnessVec 0 3 ∈ Ω := by
        intro i; fin_cases i <;> dsimp
        · change a 0 ≤ witnessVec 0 3 0 ∧ witnessVec 0 3 0 ≤ b 0
          rw [witnessVec_zero, ha_0, hb_0]; norm_num
        · change a 1 ≤ witnessVec 0 3 1 ∧ witnessVec 0 3 1 ≤ b 1
          rw [witnessVec_one, ha_1, hb_1]; norm_num
      have hdir : (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) = witnessVec 0 3 - μ₀ := by
        ext i; fin_cases i <;> dsimp
        · change (0 : ℝ) = witnessVec 0 3 0 - μ₀ 0
          rw [witnessVec_zero, hμ₀_0]; norm_num
        · change (1 : ℝ) = witnessVec 0 3 1 - μ₀ 1
          rw [witnessVec_one, hμ₀_1]; norm_num
      rw [hdir]
      exact radialCone_subset_bouligandTangentCone (convex_boxAdmissibleSet a b) hμ₀
        (sub_mem_radialCone hμ₀ hsub_mem)
    · rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]
      change (0 : ℝ) * g 0 + 1 * g 1 = 0
      rw [hg_0, hg_1]; norm_num
  have hcrit_out : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∉ criticalCone Ω g μ₀ := by
    intro hmem
    have hzero := hmem.2
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hzero
    simp only [RCLike.inner_apply, conj_trivial] at hzero
    change (1 : ℝ) * g 0 + 0 * g 1 = 0 at hzero
    rw [hg_0, hg_1] at hzero
    norm_num at hzero
  have hsymm : ∀ v w, k μ₀ v w = k μ₀ w v := diagBilinear_symm 1 2
  have hstate_r : aForm μ₀ u_h p_r = l μ₀ p_r := by
    change diagBilinear (2 + μ₀ 0) (1 + μ₀ 1) u_h p_r = coordLinear 4 6 p_r
    rw [diagBilinear_apply, coordLinear_apply, hμ₀_0, hμ₀_1,
      witnessVec_zero, witnessVec_one, witnessVec_zero, witnessVec_one]
    norm_num
  have hstate_h : aForm μ₀ u_h p_h = l μ₀ p_h := by
    change diagBilinear (2 + μ₀ 0) (1 + μ₀ 1) u_h p_h = coordLinear 4 6 p_h
    rw [diagBilinear_apply, coordLinear_apply, hμ₀_0, hμ₀_1,
      witnessVec_zero, witnessVec_one, witnessVec_zero, witnessVec_one]
    norm_num
  have hdiff_0 : (u_h - u_r) 0 = 1 := by
    rw [PiLp.sub_apply, witnessVec_zero, witnessVec_zero]; norm_num
  have hdiff_1 : (u_h - u_r) 1 = 0 := by
    rw [PiLp.sub_apply, witnessVec_one, witnessVec_one]; norm_num
  have hadj : aForm μ₀ (u_h - u_r) p_h =
      linearQuadraticStateGrad (j μ₀) (k μ₀) u_h (u_h - u_r) := by
    rw [linearQuadraticStateGrad_apply]
    change diagBilinear (2 + μ₀ 0) (1 + μ₀ 1) (u_h - u_r) p_h =
      coordLinear (-2) 1 (u_h - u_r) + 2 * diagBilinear 1 2 (u_h - u_r) u_h
    rw [diagBilinear_apply, coordLinear_apply, diagBilinear_apply, hμ₀_0, hμ₀_1,
      hdiff_0, hdiff_1, witnessVec_zero, witnessVec_one, witnessVec_zero, witnessVec_one]
    norm_num
  have hdual := ncdCorrected_error_identity_dual (Θ := Θ) (j := j) (k := k) (a := aForm) (l := l)
    (u_r := u_r) hsymm hstate_r
  have hprimal := ncdCorrected_error_identity_primal (Θ := Θ) (j := j) (k := k) (a := aForm)
    (l := l) hsymm hstate_r hstate_h hadj
  have hval :
      linearQuadraticFunctional Θ j k u_h μ₀ -
        ellipticLagrangian (linearQuadraticFunctional Θ j k) aForm l u_r μ₀ p_r = -2 := by
    rw [hdual, linearQuadraticStateGrad_apply]
    change coordLinear (-2) 1 (u_h - u_r) + 2 * diagBilinear 1 2 (u_h - u_r) u_r -
        diagBilinear (2 + μ₀ 0) (1 + μ₀ 1) (u_h - u_r) p_r +
        diagBilinear 1 2 (u_h - u_r) (u_h - u_r) = -2
    rw [coordLinear_apply, diagBilinear_apply, diagBilinear_apply, diagBilinear_apply,
      hμ₀_0, hμ₀_1, hdiff_0, hdiff_1,
      witnessVec_zero, witnessVec_one, witnessVec_zero, witnessVec_one]
    norm_num
  have hu_ne : u_h ≠ u_r := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    rw [witnessVec_zero, witnessVec_zero] at h0
    norm_num at h0
  have hp_ne : p_h ≠ p_r := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    rw [witnessVec_zero, witnessVec_zero] at h0
    norm_num at h0
  refine ⟨Θ, j, l, k, aForm, u_h, u_r, p_h, p_r, isCompact_boxAdmissibleSet a b, hμ₀,
    by rw [hμ₀_0, ha_0], by rw [ha_1, hμ₀_1]; norm_num, by rw [hμ₀_1, hb_1]; norm_num,
    hstat, hproj, hcrit_in, hcrit_out, hu_ne, hp_ne, hsymm, hstate_r, hstate_h, hadj,
    hdual, hprimal, hval⟩

end Witness

end Optimization
