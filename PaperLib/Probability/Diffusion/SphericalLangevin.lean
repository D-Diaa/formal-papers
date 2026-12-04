module

public import PaperLib.Geometry.Sphere.ScaledSphereCalculus
public import PaperLib.Probability.StochasticDifferentialEquation.MultidimLipschitz
public import PaperLib.Probability.StochasticCalculus.MultiIto
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Probability.BrownianMotion.BesselProcess

/-!
# Spherical Langevin Dynamics, Generators, and Ergodic Statistics

This module formalizes overdamped Langevin diffusions and Brownian motion on the `√N`-scaled
Euclidean sphere `Metric.scaledSphere N` in `EuclideanSpace ℝ (Fin N)` via ambient Itô
stochastic differential equations with Stratonovich-to-Itô radial drift correction, together with
the associated Markov generator, carré du champ, Dynkin process, and augmented ergodic trajectory
statistics. Every result in this module is proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.sphericalLangevinDrift`, `ProbabilityTheory.sphericalLangevinDiff`:
  overdamped spherical Langevin drift `β • ∇_{S_N} V(x) - (κ_N / 2) • x` and tangent-projected
  dispersion columns `Q_x e_j`, with radial orthogonality, trace-norm-squared identity
  `∑ j, ‖σ_j(x)‖^2 = N - 1`, and exact Itô radial drift cancellation
  `2 ⟪x, b(x)⟫ + ∑ j, ‖σ_j(x)‖^2 = 0` on `Metric.scaledSphere N`.
* `ProbabilityTheory.IsSphericalLangevinDynamics`, `ProbabilityTheory.IsSphericalBrownianMotion`:
  strong `L²` Itô SDE predicates constrained almost surely to `Metric.scaledSphere N`, with
  continuity, initial-value identification, and specialization to `V = 0`, `β = 0`.
* `ProbabilityTheory.sphericalLangevinGenerator`, `ProbabilityTheory.sphericalBrownianGenerator`,
  `ProbabilityTheory.sphericalCarreDuChamp`, `ProbabilityTheory.sphericalDynkinProcess`:
  intrinsic generator `(1 / 2) Δ_{S_N} f + β ⟪∇_{S_N} V, ∇_{S_N} f⟫`, carré du champ
  `Γ(f, g) = (1 / 2) ⟪∇_{S_N} f, ∇_{S_N} g⟫`, coordinate eigenfunction action, and Dynkin
  additive functional.
* `ProbabilityTheory.ergodicTimeAverage`, `ProbabilityTheory.ergodicSecondMoment`,
  `ProbabilityTheory.augmentOne`, `ProbabilityTheory.augmentedErgodicSecondMoment`:
  finite-horizon trajectory time averages, empirical second-moment matrices, unit-augmented
  embeddings `x ↦ (x, 1) ∈ ℝ^{N+1}`, symmetry, and block decomposition of the augmented second
  moment matrix.
* Concrete `N = 3` positive and negative witnesses on `Metric.scaledSphere 3`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix
open scoped NNReal ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

/-! ### Section 1: Spherical Langevin SDE Drift and Diffusion Coefficients -/

section SDEPatterns

/-- Overdamped spherical Langevin drift vector field
`b(x) = β • ∇_{S_N} V(x) - (κ_N / 2) • x` on `EuclideanSpace ℝ (Fin N)`. -/
def sphericalLangevinDrift {N : ℕ} (V : EuclideanSpace ℝ (Fin N) → ℝ) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  β • Metric.sphericalGrad V x - (Metric.kappaDim N / 2) • x

/-- Definitional unfolding of `ProbabilityTheory.sphericalLangevinDrift`. -/
theorem sphericalLangevinDrift_def {N : ℕ} (V : EuclideanSpace ℝ (Fin N) → ℝ) (β : ℝ) :
    sphericalLangevinDrift V β =
      fun x ↦ β • Metric.sphericalGrad V x - (Metric.kappaDim N / 2) • x := by
  ext x
  rw [sphericalLangevinDrift]

/-- Pointwise evaluation of `ProbabilityTheory.sphericalLangevinDrift`. -/
@[simp, grind =]
theorem sphericalLangevinDrift_apply {N : ℕ} (V : EuclideanSpace ℝ (Fin N) → ℝ) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    sphericalLangevinDrift V β x =
      β • Metric.sphericalGrad V x - (Metric.kappaDim N / 2) • x := by
  rw [sphericalLangevinDrift]

/-- Zero-inverse-temperature specialization (`β = 0`) of
`ProbabilityTheory.sphericalLangevinDrift`. -/
theorem sphericalLangevinDrift_zero_beta {N : ℕ} (V : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    sphericalLangevinDrift V 0 x = -(Metric.kappaDim N / 2) • x := by
  simp [sphericalLangevinDrift_apply]

/-- Constant-potential specialization of `ProbabilityTheory.sphericalLangevinDrift`. -/
theorem sphericalLangevinDrift_const {N : ℕ} (c β : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    sphericalLangevinDrift (fun _ ↦ c) β x = -(Metric.kappaDim N / 2) • x := by
  simp [sphericalLangevinDrift_apply]

/-- Zero-potential specialization (`V = 0`) of `ProbabilityTheory.sphericalLangevinDrift`. -/
theorem sphericalLangevinDrift_zero_potential {N : ℕ} (β : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    sphericalLangevinDrift (0 : EuclideanSpace ℝ (Fin N) → ℝ) β x =
      -(Metric.kappaDim N / 2) • x := by
  rw [show (0 : EuclideanSpace ℝ (Fin N) → ℝ) = fun _ ↦ 0 from rfl]
  exact sphericalLangevinDrift_const 0 β x

/-- Radial inner product of `ProbabilityTheory.sphericalLangevinDrift` away from the origin. -/
theorem inner_self_sphericalLangevinDrift {N : ℕ} (V : EuclideanSpace ℝ (Fin N) → ℝ) (β : ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    ⟪x, sphericalLangevinDrift V β x⟫_ℝ = -(Metric.kappaDim N / 2) * ‖x‖ ^ 2 := by
  rw [sphericalLangevinDrift_apply, inner_sub_right, inner_smul_right, inner_smul_right,
    Metric.inner_self_sphericalGrad hx, mul_zero, zero_sub, real_inner_self_eq_norm_sq]
  ring

/-- The `j`-th diffusion column `σ_j(x) = Q_x e_j` of the spherical Langevin SDE. -/
def sphericalLangevinDiff {N : ℕ} (j : Fin N)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  Metric.tangentProjCLM x (EuclideanSpace.single j 1)

/-- Definitional unfolding of `ProbabilityTheory.sphericalLangevinDiff`. -/
theorem sphericalLangevinDiff_def {N : ℕ} (j : Fin N) :
    sphericalLangevinDiff j =
      fun x ↦ Metric.tangentProjCLM x (EuclideanSpace.single j 1) := by
  ext x
  rw [sphericalLangevinDiff]

/-- Pointwise evaluation of `ProbabilityTheory.sphericalLangevinDiff`. -/
@[simp, grind =]
theorem sphericalLangevinDiff_apply {N : ℕ} (j : Fin N) (x : EuclideanSpace ℝ (Fin N)) :
    sphericalLangevinDiff j x = Metric.tangentProjCLM x (EuclideanSpace.single j 1) := by
  rw [sphericalLangevinDiff]

/-- Radial orthogonality of each diffusion column `σ_j(x)` away from the origin. -/
theorem inner_self_sphericalLangevinDiff {N : ℕ} (j : Fin N)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    ⟪x, sphericalLangevinDiff j x⟫_ℝ = 0 := by
  rw [sphericalLangevinDiff_apply]
  exact Metric.inner_self_tangentProjCLM hx _

/-- Coordinate covariance matrix identity
`∑ j, σ_j(x)_a σ_j(x)_b = (tangentProj x)_{a, b}`. -/
theorem sum_sphericalLangevinDiff_mul_self {N : ℕ} (x : EuclideanSpace ℝ (Fin N))
    (a b : Fin N) :
    ∑ j : Fin N, (sphericalLangevinDiff j x).ofLp a * (sphericalLangevinDiff j x).ofLp b =
      Metric.tangentProj x a b := by
  have hcoord : ∀ j c : Fin N,
      (sphericalLangevinDiff j x).ofLp c = Metric.tangentProj x c j := by
    intro j c
    rw [sphericalLangevinDiff_apply, Metric.tangentProjCLM_apply_ofLp, Matrix.mulVec,
      dotProduct]
    simp
  simp_rw [hcoord]
  have hsymm : ∀ j : Fin N, Metric.tangentProj x b j = Metric.tangentProj x j b := by
    intro j
    exact congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M b j)
      (Metric.tangentProj_transpose x).symm
  simp_rw [hsymm]
  change (Metric.tangentProj x * Metric.tangentProj x) a b = Metric.tangentProj x a b
  rw [Metric.tangentProj_mul_self]

/-- Sum of squared norms of the diffusion columns equals `N - 1` away from the origin. -/
theorem sum_norm_sq_sphericalLangevinDiff {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ≠ 0) :
    ∑ j : Fin N, ‖sphericalLangevinDiff j x‖ ^ 2 = (N : ℝ) - 1 := by
  have hnorm : ∀ j : Fin N,
      ‖sphericalLangevinDiff j x‖ ^ 2 = Metric.tangentProj x j j := by
    intro j
    rw [sphericalLangevinDiff_apply, ← real_inner_self_eq_norm_sq,
      Metric.inner_tangentProjCLM_left, Metric.tangentProjCLM_idem,
      EuclideanSpace.inner_single_left, conj_trivial, one_mul,
      Metric.tangentProjCLM_apply_ofLp, Matrix.mulVec, dotProduct]
    simp
  simp_rw [hnorm]
  exact Metric.trace_tangentProj hx

/-- Exact Itô radial drift cancellation on `Metric.scaledSphere N`:
`2 ⟪x, b(x)⟫ + ∑ j, ‖σ_j(x)‖^2 = 0` whenever `x ∈ Metric.scaledSphere N` and `0 < N`. -/
theorem ito_radial_drift_cancel {N : ℕ} (V : EuclideanSpace ℝ (Fin N) → ℝ) (β : ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.scaledSphere N) (hN : 0 < N) :
    2 * ⟪x, sphericalLangevinDrift V β x⟫_ℝ +
      ∑ j : Fin N, ‖sphericalLangevinDiff j x‖ ^ 2 = 0 := by
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, Metric.mem_scaledSphere_iff, norm_zero] at hx
    exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne hx
  rw [inner_self_sphericalLangevinDrift V β hx0, Metric.norm_sq_eq_of_mem_scaledSphere hx,
    Metric.kappaDim_def, sum_norm_sq_sphericalLangevinDiff hx0]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp
  ring

end SDEPatterns

/-! ### Section 2: Spherical Langevin Dynamics and Spherical Brownian Motion -/

section DynamicsPredicates

/-- A strong `L²` solution to the overdamped spherical Langevin SDE on `Metric.scaledSphere N`,
requiring `X` to solve the ambient multivariate Itô SDE with drift `sphericalLangevinDrift V β`
and dispersion `sphericalLangevinDiff`, and to remain on `Metric.scaledSphere N` almost surely
for all times `t : ℝ≥0`. -/
def IsSphericalLangevinDynamics {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (B : Fin N → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (V : EuclideanSpace ℝ (Fin N) → ℝ) (β : ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (X₀ : Ω → EuclideanSpace ℝ (Fin N)) : Prop :=
  IsMultidimItoSDESolution ℱ B P hB.coord_isFilteredPreBrownianReal
    (sphericalLangevinDrift V β) sphericalLangevinDiff X X₀ ∧
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ Metric.scaledSphere N

/-- Definitional unfolding of `ProbabilityTheory.IsSphericalLangevinDynamics`. -/
theorem isSphericalLangevinDynamics_def {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (B : Fin N → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (V : EuclideanSpace ℝ (Fin N) → ℝ) (β : ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (X₀ : Ω → EuclideanSpace ℝ (Fin N)) :
    IsSphericalLangevinDynamics ℱ B P hB V β X X₀ =
      (IsMultidimItoSDESolution ℱ B P hB.coord_isFilteredPreBrownianReal
        (sphericalLangevinDrift V β) sphericalLangevinDiff X X₀ ∧
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ Metric.scaledSphere N) := by
  rw [IsSphericalLangevinDynamics]

/-- Characterization of `ProbabilityTheory.IsSphericalLangevinDynamics`. -/
@[simp, grind =]
theorem isSphericalLangevinDynamics_iff {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (B : Fin N → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (V : EuclideanSpace ℝ (Fin N) → ℝ) (β : ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (X₀ : Ω → EuclideanSpace ℝ (Fin N)) :
    IsSphericalLangevinDynamics ℱ B P hB V β X X₀ ↔
      IsMultidimItoSDESolution ℱ B P hB.coord_isFilteredPreBrownianReal
        (sphericalLangevinDrift V β) sphericalLangevinDiff X X₀ ∧
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ Metric.scaledSphere N := by
  rw [isSphericalLangevinDynamics_def]

section LangevinProjections

variable {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin N → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {hB : IsFilteredIndepPreBrownian ℱ B P}
  {V : EuclideanSpace ℝ (Fin N) → ℝ} {β : ℝ}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)} {X₀ : Ω → EuclideanSpace ℝ (Fin N)}

/-- Extract the underlying `IsMultidimItoSDESolution` from `IsSphericalLangevinDynamics`. -/
theorem IsSphericalLangevinDynamics.toIsMultidimItoSDESolution
    (hX : IsSphericalLangevinDynamics ℱ B P hB V β X X₀) :
    IsMultidimItoSDESolution ℱ B P hB.coord_isFilteredPreBrownianReal
      (sphericalLangevinDrift V β) sphericalLangevinDiff X X₀ :=
  (isSphericalLangevinDynamics_iff ℱ B P hB V β X X₀).mp hX |>.1

/-- Almost every trajectory of `IsSphericalLangevinDynamics` remains on `Metric.scaledSphere N`
at all times. -/
theorem IsSphericalLangevinDynamics.ae_mem_scaledSphere
    (hX : IsSphericalLangevinDynamics ℱ B P hB V β X X₀) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ Metric.scaledSphere N :=
  (isSphericalLangevinDynamics_iff ℱ B P hB V β X X₀).mp hX |>.2

/-- Almost every sample path `t ↦ X t ω` of `IsSphericalLangevinDynamics` is continuous. -/
theorem IsSphericalLangevinDynamics.ae_continuous
    (hX : IsSphericalLangevinDynamics ℱ B P hB V β X X₀) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) :=
  hX.toIsMultidimItoSDESolution.ae_continuous

/-- At `t = 0`, `X 0 =ᵐ[P] X₀` for `IsSphericalLangevinDynamics`. -/
theorem IsSphericalLangevinDynamics.zero_ae_eq
    (hX : IsSphericalLangevinDynamics ℱ B P hB V β X X₀)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) :
    X 0 =ᵐ[P] X₀ :=
  hX.toIsMultidimItoSDESolution.zero_ae_eq hB_cont

/-- Almost every trajectory of `IsSphericalLangevinDynamics` satisfies `‖X t ω‖ ^ 2 = N`
for all times `t : ℝ≥0`. -/
theorem IsSphericalLangevinDynamics.ae_norm_sq_eq
    (hX : IsSphericalLangevinDynamics ℱ B P hB V β X X₀) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ‖X t ω‖ ^ 2 = (N : ℝ) :=
  hX.ae_mem_scaledSphere.mono fun _ hω t ↦ Metric.norm_sq_eq_of_mem_scaledSphere (hω t)

/-- At every time `t : ℝ≥0`, `X t` belongs to `L²(P; EuclideanSpace ℝ (Fin N))`. -/
theorem IsSphericalLangevinDynamics.memLp
    (hX : IsSphericalLangevinDynamics ℱ B P hB V β X X₀) (t : ℝ≥0) :
    MemLp (X t) 2 P :=
  hX.toIsMultidimItoSDESolution.memLp t

/-- Solution process `X` of `IsSphericalLangevinDynamics` is strongly predictable. -/
theorem IsSphericalLangevinDynamics.isStronglyPredictable
    (hX : IsSphericalLangevinDynamics ℱ B P hB V β X X₀) :
    IsStronglyPredictable ℱ X :=
  hX.toIsMultidimItoSDESolution.isStronglyPredictable

end LangevinProjections

/-- Spherical Brownian motion on `Metric.scaledSphere N`, defined as zero-potential (`V = 0`),
zero-inverse-temperature (`β = 0`) spherical Langevin dynamics. -/
def IsSphericalBrownianMotion {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (B : Fin N → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (X₀ : Ω → EuclideanSpace ℝ (Fin N)) : Prop :=
  IsSphericalLangevinDynamics ℱ B P hB 0 0 X X₀

/-- Definitional unfolding of `ProbabilityTheory.IsSphericalBrownianMotion`. -/
theorem isSphericalBrownianMotion_def {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (B : Fin N → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (X₀ : Ω → EuclideanSpace ℝ (Fin N)) :
    IsSphericalBrownianMotion ℱ B P hB X X₀ =
      IsSphericalLangevinDynamics ℱ B P hB 0 0 X X₀ := by
  rw [IsSphericalBrownianMotion]

/-- Characterization of `ProbabilityTheory.IsSphericalBrownianMotion`. -/
@[simp, grind =]
theorem isSphericalBrownianMotion_iff {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (B : Fin N → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (X₀ : Ω → EuclideanSpace ℝ (Fin N)) :
    IsSphericalBrownianMotion ℱ B P hB X X₀ ↔
      IsSphericalLangevinDynamics ℱ B P hB 0 0 X X₀ := by
  rw [isSphericalBrownianMotion_def]

section BrownianProjections

variable {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : Fin N → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {hB : IsFilteredIndepPreBrownian ℱ B P}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)} {X₀ : Ω → EuclideanSpace ℝ (Fin N)}

/-- View `IsSphericalBrownianMotion` as `IsSphericalLangevinDynamics` with `V = 0` and `β = 0`. -/
theorem IsSphericalBrownianMotion.toIsSphericalLangevinDynamics
    (hX : IsSphericalBrownianMotion ℱ B P hB X X₀) :
    IsSphericalLangevinDynamics ℱ B P hB 0 0 X X₀ :=
  (isSphericalBrownianMotion_iff ℱ B P hB X X₀).mp hX

/-- Extract the underlying `IsMultidimItoSDESolution` from `IsSphericalBrownianMotion`. -/
theorem IsSphericalBrownianMotion.toIsMultidimItoSDESolution
    (hX : IsSphericalBrownianMotion ℱ B P hB X X₀) :
    IsMultidimItoSDESolution ℱ B P hB.coord_isFilteredPreBrownianReal
      (sphericalLangevinDrift 0 0) sphericalLangevinDiff X X₀ :=
  hX.toIsSphericalLangevinDynamics.toIsMultidimItoSDESolution

/-- Almost every trajectory of `IsSphericalBrownianMotion` remains on `Metric.scaledSphere N`
at all times. -/
theorem IsSphericalBrownianMotion.ae_mem_scaledSphere
    (hX : IsSphericalBrownianMotion ℱ B P hB X X₀) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ Metric.scaledSphere N :=
  hX.toIsSphericalLangevinDynamics.ae_mem_scaledSphere

/-- Almost every sample path `t ↦ X t ω` of `IsSphericalBrownianMotion` is continuous. -/
theorem IsSphericalBrownianMotion.ae_continuous
    (hX : IsSphericalBrownianMotion ℱ B P hB X X₀) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) :=
  hX.toIsSphericalLangevinDynamics.ae_continuous

/-- At `t = 0`, `X 0 =ᵐ[P] X₀` for `IsSphericalBrownianMotion`. -/
theorem IsSphericalBrownianMotion.zero_ae_eq
    (hX : IsSphericalBrownianMotion ℱ B P hB X X₀)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) :
    X 0 =ᵐ[P] X₀ :=
  hX.toIsSphericalLangevinDynamics.zero_ae_eq hB_cont

end BrownianProjections

end DynamicsPredicates

/-! ### Section 3: Generator, Carré du Champ, and Dynkin Process -/

section GeneratorAndDynkin

/-- Markov generator of overdamped spherical Langevin dynamics:
`L_{V, β} f(x) = (1 / 2) Δ_{S_N} f(x) + β ⟪∇_{S_N} V(x), ∇_{S_N} f(x)⟫`. -/
def sphericalLangevinGenerator {N : ℕ} (V : EuclideanSpace ℝ (Fin N) → ℝ) (β : ℝ)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (1 / 2 : ℝ) * Metric.sphericalLaplacian f x +
    β * ⟪Metric.sphericalGrad V x, Metric.sphericalGrad f x⟫_ℝ

/-- Definitional unfolding of `ProbabilityTheory.sphericalLangevinGenerator`. -/
theorem sphericalLangevinGenerator_def {N : ℕ} (V : EuclideanSpace ℝ (Fin N) → ℝ) (β : ℝ)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    sphericalLangevinGenerator V β f = fun x ↦
      (1 / 2 : ℝ) * Metric.sphericalLaplacian f x +
        β * ⟪Metric.sphericalGrad V x, Metric.sphericalGrad f x⟫_ℝ := by
  ext x
  rw [sphericalLangevinGenerator]

/-- Pointwise evaluation of `ProbabilityTheory.sphericalLangevinGenerator`. -/
@[simp, grind =]
theorem sphericalLangevinGenerator_apply {N : ℕ} (V : EuclideanSpace ℝ (Fin N) → ℝ) (β : ℝ)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    sphericalLangevinGenerator V β f x =
      (1 / 2 : ℝ) * Metric.sphericalLaplacian f x +
        β * ⟪Metric.sphericalGrad V x, Metric.sphericalGrad f x⟫_ℝ := by
  rw [sphericalLangevinGenerator]

/-- Markov generator of spherical Brownian motion:
`L_0 f(x) = (1 / 2) Δ_{S_N} f(x)`. -/
def sphericalBrownianGenerator {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (1 / 2 : ℝ) * Metric.sphericalLaplacian f x

/-- Definitional unfolding of `ProbabilityTheory.sphericalBrownianGenerator`. -/
theorem sphericalBrownianGenerator_def {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    sphericalBrownianGenerator f =
      fun x ↦ (1 / 2 : ℝ) * Metric.sphericalLaplacian f x := by
  ext x
  rw [sphericalBrownianGenerator]

/-- Pointwise evaluation of `ProbabilityTheory.sphericalBrownianGenerator`. -/
@[simp, grind =]
theorem sphericalBrownianGenerator_apply {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    sphericalBrownianGenerator f x = (1 / 2 : ℝ) * Metric.sphericalLaplacian f x := by
  rw [sphericalBrownianGenerator]

/-- Carré du champ operator on `Metric.scaledSphere N`:
`Γ(f, g)(x) = (1 / 2) ⟪∇_{S_N} f(x), ∇_{S_N} g(x)⟫`. -/
def sphericalCarreDuChamp {N : ℕ} (f g : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (1 / 2 : ℝ) * ⟪Metric.sphericalGrad f x, Metric.sphericalGrad g x⟫_ℝ

/-- Definitional unfolding of `ProbabilityTheory.sphericalCarreDuChamp`. -/
theorem sphericalCarreDuChamp_def {N : ℕ} (f g : EuclideanSpace ℝ (Fin N) → ℝ) :
    sphericalCarreDuChamp f g = fun x ↦
      (1 / 2 : ℝ) * ⟪Metric.sphericalGrad f x, Metric.sphericalGrad g x⟫_ℝ := by
  ext x
  rw [sphericalCarreDuChamp]

/-- Pointwise evaluation of `ProbabilityTheory.sphericalCarreDuChamp`. -/
@[simp, grind =]
theorem sphericalCarreDuChamp_apply {N : ℕ} (f g : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    sphericalCarreDuChamp f g x =
      (1 / 2 : ℝ) * ⟪Metric.sphericalGrad f x, Metric.sphericalGrad g x⟫_ℝ := by
  rw [sphericalCarreDuChamp]

/-- Dynkin additive functional associated with `sphericalLangevinGenerator V β`:
`M_t^f = f(X_t) - f(X_0) - ∫₀^t L_{V, β} f(X_s) ds`. -/
def sphericalDynkinProcess {N : ℕ} {Ω : Type*} (V : EuclideanSpace ℝ (Fin N) → ℝ) (β : ℝ)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N))
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  f (X t ω) - f (X 0 ω) -
    ∫ s in (0 : ℝ)..(t : ℝ), sphericalLangevinGenerator V β f (X s.toNNReal ω)

/-- Definitional unfolding of `ProbabilityTheory.sphericalDynkinProcess`. -/
theorem sphericalDynkinProcess_def {N : ℕ} {Ω : Type*} (V : EuclideanSpace ℝ (Fin N) → ℝ)
    (β : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) :
    sphericalDynkinProcess V β f X = fun t ω ↦
      f (X t ω) - f (X 0 ω) -
        ∫ s in (0 : ℝ)..(t : ℝ), sphericalLangevinGenerator V β f (X s.toNNReal ω) := by
  ext t ω
  rw [sphericalDynkinProcess]

/-- Pointwise evaluation of `ProbabilityTheory.sphericalDynkinProcess`. -/
@[simp, grind =]
theorem sphericalDynkinProcess_apply {N : ℕ} {Ω : Type*} (V : EuclideanSpace ℝ (Fin N) → ℝ)
    (β : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (t : ℝ≥0) (ω : Ω) :
    sphericalDynkinProcess V β f X t ω =
      f (X t ω) - f (X 0 ω) -
        ∫ s in (0 : ℝ)..(t : ℝ), sphericalLangevinGenerator V β f (X s.toNNReal ω) := by
  rw [sphericalDynkinProcess]

/-- At `β = 0`, `sphericalLangevinGenerator` reduces to `sphericalBrownianGenerator`. -/
theorem sphericalLangevinGenerator_zero_beta {N : ℕ} (V : EuclideanSpace ℝ (Fin N) → ℝ)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    sphericalLangevinGenerator V 0 f x = sphericalBrownianGenerator f x := by
  simp [sphericalLangevinGenerator_apply, sphericalBrownianGenerator_apply]

/-- `sphericalLangevinGenerator` annihilates constant observables. -/
theorem sphericalLangevinGenerator_const {N : ℕ} (V : EuclideanSpace ℝ (Fin N) → ℝ) (β c : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    sphericalLangevinGenerator V β (fun _ ↦ c) x = 0 := by
  simp [sphericalLangevinGenerator_apply]

/-- `sphericalBrownianGenerator` annihilates constant observables. -/
theorem sphericalBrownianGenerator_const {N : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    sphericalBrownianGenerator (fun _ ↦ c) x = 0 := by
  simp [sphericalBrownianGenerator_apply]

/-- Coordinate eigenfunction-gradient identity on `Metric.scaledSphere N`:
`L_{V, β}(y ↦ y_i)(x) = -(κ_N / 2) * x_i + β * (∇_{S_N} V(x))_i`. -/
theorem sphericalLangevinGenerator_coord {N : ℕ} (V : EuclideanSpace ℝ (Fin N) → ℝ) (β : ℝ)
    (i : Fin N) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.scaledSphere N) :
    sphericalLangevinGenerator V β (fun y ↦ y.ofLp i) x =
      -(Metric.kappaDim N / 2) * x.ofLp i + β * (Metric.sphericalGrad V x).ofLp i := by
  rw [sphericalLangevinGenerator_apply, Metric.sphericalLaplacian_coord i hx,
    Metric.sphericalGrad_coord, ← Metric.inner_tangentProjCLM_left,
    Metric.sphericalGrad_def, Metric.tangentProjCLM_idem, ← Metric.sphericalGrad_def,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  ring

/-- Coordinate eigenfunction identity for `sphericalBrownianGenerator` on
`Metric.scaledSphere N`. -/
theorem sphericalBrownianGenerator_coord {N : ℕ} (i : Fin N)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.scaledSphere N) :
    sphericalBrownianGenerator (fun y ↦ y.ofLp i) x =
      -(Metric.kappaDim N / 2) * x.ofLp i := by
  rw [← sphericalLangevinGenerator_zero_beta (fun _ ↦ (0 : ℝ)),
    sphericalLangevinGenerator_coord _ 0 i hx, zero_mul, add_zero]

/-- Ambient Itô generator identification on `Metric.scaledSphere N`:
`L_{V, β} f(x) = ⟪∇ f(x), b(x)⟫ + (1 / 2) tr(Q_x ∇² f(x) Q_x)`. -/
theorem sphericalLangevinGenerator_eq_ambient_ito {N : ℕ}
    (V : EuclideanSpace ℝ (Fin N) → ℝ) (β : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.scaledSphere N) (hN : 0 < N) :
    sphericalLangevinGenerator V β f x =
      ⟪Metric.ambientGrad f x, sphericalLangevinDrift V β x⟫_ℝ +
        (1 / 2 : ℝ) * Matrix.trace
          (Metric.tangentProj x * Metric.ambientHess f x * Metric.tangentProj x) := by
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, Metric.mem_scaledSphere_iff, norm_zero] at hx
    exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne hx
  rw [sphericalLangevinGenerator_apply, Metric.sphericalLaplacian_def, Metric.sphericalHess_def,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Metric.trace_tangentProj hx0,
    Metric.sphericalGrad_def, Metric.sphericalGrad_def, Metric.inner_tangentProjCLM_left,
    Metric.tangentProjCLM_idem, sphericalLangevinDrift_apply, inner_sub_right,
    inner_smul_right, inner_smul_right, Metric.sphericalGrad_def,
    ← Metric.inner_tangentProjCLM_left, real_inner_comm (Metric.tangentProjCLM x _),
    Metric.kappaDim_def, real_inner_comm x]
  ring

/-- Symmetry of `ProbabilityTheory.sphericalCarreDuChamp`. -/
theorem sphericalCarreDuChamp_comm {N : ℕ} (f g : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    sphericalCarreDuChamp f g x = sphericalCarreDuChamp g f x := by
  rw [sphericalCarreDuChamp_apply, sphericalCarreDuChamp_apply, real_inner_comm]

/-- Nonnegativity of `ProbabilityTheory.sphericalCarreDuChamp` on the diagonal. -/
theorem sphericalCarreDuChamp_self_nonneg {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    0 ≤ sphericalCarreDuChamp f f x := by
  rw [sphericalCarreDuChamp_apply]
  exact mul_nonneg (by norm_num) (real_inner_self_nonneg)

/-- Diagonal identity `Γ(f, f)(x) = (1 / 2) * ‖∇_{S_N} f(x)‖^2`. -/
theorem sphericalCarreDuChamp_self_eq {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    sphericalCarreDuChamp f f x = (1 / 2 : ℝ) * ‖Metric.sphericalGrad f x‖ ^ 2 := by
  rw [sphericalCarreDuChamp_apply, real_inner_self_eq_norm_sq]

/-- Left vanishing of `ProbabilityTheory.sphericalCarreDuChamp` on constants. -/
theorem sphericalCarreDuChamp_const_left {N : ℕ} (c : ℝ) (g : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    sphericalCarreDuChamp (fun _ ↦ c) g x = 0 := by
  simp [sphericalCarreDuChamp_apply]

/-- Right vanishing of `ProbabilityTheory.sphericalCarreDuChamp` on constants. -/
theorem sphericalCarreDuChamp_const_right {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    sphericalCarreDuChamp f (fun _ ↦ c) x = 0 := by
  simp [sphericalCarreDuChamp_apply]

/-- `sphericalDynkinProcess` vanishes at `t = 0`. -/
theorem sphericalDynkinProcess_zero {N : ℕ} {Ω : Type*} (V : EuclideanSpace ℝ (Fin N) → ℝ)
    (β : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (ω : Ω) :
    sphericalDynkinProcess V β f X 0 ω = 0 := by
  rw [sphericalDynkinProcess_apply, NNReal.coe_zero, intervalIntegral.integral_same,
    sub_self, sub_zero]

/-- `sphericalDynkinProcess` vanishes identically for constant observables. -/
theorem sphericalDynkinProcess_const {N : ℕ} {Ω : Type*} (V : EuclideanSpace ℝ (Fin N) → ℝ)
    (β c : ℝ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (t : ℝ≥0) (ω : Ω) :
    sphericalDynkinProcess V β (fun _ ↦ c) X t ω = 0 := by
  simp_rw [sphericalDynkinProcess_apply, sphericalLangevinGenerator_const,
    intervalIntegral.integral_zero, sub_self]

end GeneratorAndDynkin

/-! ### Section 4: Ergodic Statistics along Trajectories -/

section ErgodicStatistics

/-- Finite-horizon time average `T⁻¹ • ∫₀^T X_s ds` along a trajectory `X`. -/
def ergodicTimeAverage {N : ℕ} {Ω : Type*}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (T : ℝ) (ω : Ω) :
    EuclideanSpace ℝ (Fin N) :=
  T⁻¹ • ∫ s in (0 : ℝ)..T, X s.toNNReal ω

/-- Definitional unfolding of `ProbabilityTheory.ergodicTimeAverage`. -/
theorem ergodicTimeAverage_def {N : ℕ} {Ω : Type*}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (T : ℝ) :
    ergodicTimeAverage X T = fun ω ↦ T⁻¹ • ∫ s in (0 : ℝ)..T, X s.toNNReal ω := by
  ext ω
  rw [ergodicTimeAverage]

/-- Pointwise evaluation of `ProbabilityTheory.ergodicTimeAverage`. -/
@[simp, grind =]
theorem ergodicTimeAverage_apply {N : ℕ} {Ω : Type*}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (T : ℝ) (ω : Ω) :
    ergodicTimeAverage X T ω = T⁻¹ • ∫ s in (0 : ℝ)..T, X s.toNNReal ω := by
  rw [ergodicTimeAverage]

/-- Coordinatewise evaluation of `ProbabilityTheory.ergodicTimeAverage` under interval
integrability. -/
theorem ergodicTimeAverage_ofLp {N : ℕ} {Ω : Type*}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (T : ℝ) (ω : Ω) (i : Fin N)
    (hInt : IntervalIntegrable (fun s ↦ X s.toNNReal ω) volume 0 T) :
    (ergodicTimeAverage X T ω).ofLp i =
      T⁻¹ * ∫ s in (0 : ℝ)..T, (X s.toNNReal ω).ofLp i := by
  rw [ergodicTimeAverage_apply, PiLp.smul_apply, smul_eq_mul]
  congr 1
  let L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
  have hL : ∀ v : EuclideanSpace ℝ (Fin N), L v = v.ofLp i := fun v ↦ by
    simp [L, EuclideanSpace.inner_single_left]
  rw [← hL (∫ s in (0 : ℝ)..T, X s.toNNReal ω), ← L.intervalIntegral_comp_comm hInt]
  exact intervalIntegral.integral_congr fun s _ ↦ hL (X s.toNNReal ω)

/-- Coordinatewise evaluation of `ProbabilityTheory.ergodicTimeAverage` for continuous
sample paths. -/
theorem ergodicTimeAverage_ofLp_of_continuous {N : ℕ} {Ω : Type*}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (T : ℝ) (ω : Ω) (i : Fin N)
    (hcont : Continuous (fun t ↦ X t ω)) :
    (ergodicTimeAverage X T ω).ofLp i =
      T⁻¹ * ∫ s in (0 : ℝ)..T, (X s.toNNReal ω).ofLp i :=
  ergodicTimeAverage_ofLp X T ω i
    ((hcont.comp continuous_real_toNNReal).intervalIntegrable 0 T)

/-- Time average of a constant trajectory equals that constant vector when `T ≠ 0`. -/
theorem ergodicTimeAverage_const {N : ℕ} {Ω : Type*}
    (x : EuclideanSpace ℝ (Fin N)) {T : ℝ} (hT : T ≠ 0) (ω : Ω) :
    ergodicTimeAverage (fun (_ : ℝ≥0) (_ : Ω) ↦ x) T ω = x := by
  rw [ergodicTimeAverage_apply, intervalIntegral.integral_const, sub_zero, smul_smul,
    inv_mul_cancel₀ hT, one_smul]

/-- Finite-horizon empirical second-moment matrix
`T⁻¹ • (∫₀^T X_{s, i} X_{s, j} ds)_{i, j}` along a trajectory `X`. -/
def ergodicSecondMoment {N : ℕ} {Ω : Type*}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (T : ℝ) (ω : Ω) :
    Matrix (Fin N) (Fin N) ℝ :=
  T⁻¹ • Matrix.of fun i j ↦
    ∫ s in (0 : ℝ)..T, (X s.toNNReal ω).ofLp i * (X s.toNNReal ω).ofLp j

/-- Definitional unfolding of `ProbabilityTheory.ergodicSecondMoment`. -/
theorem ergodicSecondMoment_def {N : ℕ} {Ω : Type*}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (T : ℝ) :
    ergodicSecondMoment X T = fun ω ↦
      T⁻¹ • Matrix.of fun i j ↦
        ∫ s in (0 : ℝ)..T, (X s.toNNReal ω).ofLp i * (X s.toNNReal ω).ofLp j := by
  ext ω
  rw [ergodicSecondMoment]

/-- Entrywise evaluation of `ProbabilityTheory.ergodicSecondMoment`. -/
@[simp, grind =]
theorem ergodicSecondMoment_apply {N : ℕ} {Ω : Type*}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (T : ℝ) (ω : Ω) (i j : Fin N) :
    ergodicSecondMoment X T ω i j =
      T⁻¹ * ∫ s in (0 : ℝ)..T, (X s.toNNReal ω).ofLp i * (X s.toNNReal ω).ofLp j := by
  rw [ergodicSecondMoment, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]

/-- Transpose invariance of `ProbabilityTheory.ergodicSecondMoment`. -/
theorem ergodicSecondMoment_transpose {N : ℕ} {Ω : Type*}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (T : ℝ) (ω : Ω) :
    (ergodicSecondMoment X T ω)ᵀ = ergodicSecondMoment X T ω := by
  ext i j
  simp only [Matrix.transpose_apply, ergodicSecondMoment_apply, mul_comm]

/-- Symmetry of `ProbabilityTheory.ergodicSecondMoment`. -/
theorem ergodicSecondMoment_isSymm {N : ℕ} {Ω : Type*}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (T : ℝ) (ω : Ω) :
    (ergodicSecondMoment X T ω).IsSymm :=
  ergodicSecondMoment_transpose X T ω

/-- Empirical second-moment matrix of a constant trajectory equals `Matrix.vecMulVec x.ofLp x.ofLp`
when `T ≠ 0`. -/
theorem ergodicSecondMoment_const {N : ℕ} {Ω : Type*}
    (x : EuclideanSpace ℝ (Fin N)) {T : ℝ} (hT : T ≠ 0) (ω : Ω) :
    ergodicSecondMoment (fun (_ : ℝ≥0) (_ : Ω) ↦ x) T ω =
      Matrix.vecMulVec x.ofLp x.ofLp := by
  ext i j
  rw [ergodicSecondMoment_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hT, one_mul, Matrix.vecMulVec_apply]

/-- Homogeneous embedding `x ↦ (x, 1)` from `EuclideanSpace ℝ (Fin N)` into
`EuclideanSpace ℝ (Fin (N + 1))`. -/
def augmentOne {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin (N + 1)) :=
  WithLp.toLp 2 (Fin.snoc x.ofLp (1 : ℝ))

/-- Definitional unfolding of `ProbabilityTheory.augmentOne`. -/
theorem augmentOne_def {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    augmentOne x = WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x.ofLp (1 : ℝ)) := by
  rw [augmentOne]

/-- Coordinatewise evaluation of `ProbabilityTheory.augmentOne`. -/
@[simp, grind =]
theorem augmentOne_apply {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (i : Fin (N + 1)) :
    (augmentOne x).ofLp i = Fin.snoc (α := fun _ ↦ ℝ) x.ofLp (1 : ℝ) i := by
  rw [augmentOne_def]

/-- Leading coordinates of `ProbabilityTheory.augmentOne x`. -/
theorem augmentOne_castSucc {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    (augmentOne x).ofLp i.castSucc = x.ofLp i := by
  rw [augmentOne_apply, Fin.snoc_castSucc]

/-- Appended unit coordinate of `ProbabilityTheory.augmentOne x`. -/
theorem augmentOne_last {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    (augmentOne x).ofLp (Fin.last N) = 1 := by
  rw [augmentOne_apply, Fin.snoc_last]

/-- Squared Euclidean norm of `ProbabilityTheory.augmentOne x`: `‖augmentOne x‖^2 = ‖x‖^2 + 1`. -/
theorem norm_sq_augmentOne {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    ‖augmentOne x‖ ^ 2 = ‖x‖ ^ 2 + 1 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp

/-- `ProbabilityTheory.augmentOne` maps `Metric.scaledSphere N` into
`Metric.scaledSphere (N + 1)`. -/
theorem augmentOne_mem_scaledSphere {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Metric.scaledSphere N) :
    augmentOne x ∈ Metric.scaledSphere (N + 1) := by
  rw [Metric.mem_scaledSphere_iff_norm_sq, norm_sq_augmentOne,
    Metric.norm_sq_eq_of_mem_scaledSphere hx, Nat.cast_add, Nat.cast_one]

/-- Augmented `(N + 1) × (N + 1)` empirical second-moment matrix along a trajectory `X`. -/
def augmentedErgodicSecondMoment {N : ℕ} {Ω : Type*}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (T : ℝ) (ω : Ω) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  T⁻¹ • Matrix.of fun i j ↦
    ∫ s in (0 : ℝ)..T, (augmentOne (X s.toNNReal ω)).ofLp i *
      (augmentOne (X s.toNNReal ω)).ofLp j

/-- Definitional unfolding of `ProbabilityTheory.augmentedErgodicSecondMoment`. -/
theorem augmentedErgodicSecondMoment_def {N : ℕ} {Ω : Type*}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (T : ℝ) :
    augmentedErgodicSecondMoment X T = fun ω ↦
      T⁻¹ • Matrix.of fun i j ↦
        ∫ s in (0 : ℝ)..T, (augmentOne (X s.toNNReal ω)).ofLp i *
          (augmentOne (X s.toNNReal ω)).ofLp j := by
  ext ω
  rw [augmentedErgodicSecondMoment]

/-- Entrywise evaluation of `ProbabilityTheory.augmentedErgodicSecondMoment`. -/
@[simp, grind =]
theorem augmentedErgodicSecondMoment_apply {N : ℕ} {Ω : Type*}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (T : ℝ) (ω : Ω) (i j : Fin (N + 1)) :
    augmentedErgodicSecondMoment X T ω i j =
      T⁻¹ * ∫ s in (0 : ℝ)..T, (augmentOne (X s.toNNReal ω)).ofLp i *
        (augmentOne (X s.toNNReal ω)).ofLp j := by
  rw [augmentedErgodicSecondMoment, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]

/-- Transpose invariance of `ProbabilityTheory.augmentedErgodicSecondMoment`. -/
theorem augmentedErgodicSecondMoment_transpose {N : ℕ} {Ω : Type*}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (T : ℝ) (ω : Ω) :
    (augmentedErgodicSecondMoment X T ω)ᵀ = augmentedErgodicSecondMoment X T ω := by
  ext i j
  simp only [Matrix.transpose_apply, augmentedErgodicSecondMoment_apply, mul_comm]

/-- Symmetry of `ProbabilityTheory.augmentedErgodicSecondMoment`. -/
theorem augmentedErgodicSecondMoment_isSymm {N : ℕ} {Ω : Type*}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (T : ℝ) (ω : Ω) :
    (augmentedErgodicSecondMoment X T ω).IsSymm :=
  augmentedErgodicSecondMoment_transpose X T ω

/-- Top-left `N × N` block of `ProbabilityTheory.augmentedErgodicSecondMoment` equals
`ProbabilityTheory.ergodicSecondMoment`. -/
theorem augmentedErgodicSecondMoment_castSucc_castSucc {N : ℕ} {Ω : Type*}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (T : ℝ) (ω : Ω) (i j : Fin N) :
    augmentedErgodicSecondMoment X T ω i.castSucc j.castSucc =
      ergodicSecondMoment X T ω i j := by
  simp only [augmentedErgodicSecondMoment_apply, ergodicSecondMoment_apply,
    augmentOne_castSucc]

/-- Top-right column block of `ProbabilityTheory.augmentedErgodicSecondMoment` equals
`ProbabilityTheory.ergodicTimeAverage` under interval integrability. -/
theorem augmentedErgodicSecondMoment_castSucc_last {N : ℕ} {Ω : Type*}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (T : ℝ) (ω : Ω) (i : Fin N)
    (hInt : IntervalIntegrable (fun s ↦ X s.toNNReal ω) volume 0 T) :
    augmentedErgodicSecondMoment X T ω i.castSucc (Fin.last N) =
      (ergodicTimeAverage X T ω).ofLp i := by
  simp only [augmentedErgodicSecondMoment_apply, augmentOne_castSucc, augmentOne_last,
    mul_one]
  exact (ergodicTimeAverage_ofLp X T ω i hInt).symm

/-- Top-right column block of `ProbabilityTheory.augmentedErgodicSecondMoment` equals
`ProbabilityTheory.ergodicTimeAverage` for continuous sample paths. -/
theorem augmentedErgodicSecondMoment_castSucc_last_of_continuous {N : ℕ} {Ω : Type*}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (T : ℝ) (ω : Ω) (i : Fin N)
    (hcont : Continuous (fun t ↦ X t ω)) :
    augmentedErgodicSecondMoment X T ω i.castSucc (Fin.last N) =
      (ergodicTimeAverage X T ω).ofLp i :=
  augmentedErgodicSecondMoment_castSucc_last X T ω i
    ((hcont.comp continuous_real_toNNReal).intervalIntegrable 0 T)

/-- Bottom-left row block of `ProbabilityTheory.augmentedErgodicSecondMoment` equals
`ProbabilityTheory.ergodicTimeAverage` under interval integrability. -/
theorem augmentedErgodicSecondMoment_last_castSucc {N : ℕ} {Ω : Type*}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (T : ℝ) (ω : Ω) (j : Fin N)
    (hInt : IntervalIntegrable (fun s ↦ X s.toNNReal ω) volume 0 T) :
    augmentedErgodicSecondMoment X T ω (Fin.last N) j.castSucc =
      (ergodicTimeAverage X T ω).ofLp j := by
  simp only [augmentedErgodicSecondMoment_apply, augmentOne_last, augmentOne_castSucc,
    one_mul]
  exact (ergodicTimeAverage_ofLp X T ω j hInt).symm

/-- Bottom-left row block of `ProbabilityTheory.augmentedErgodicSecondMoment` equals
`ProbabilityTheory.ergodicTimeAverage` for continuous sample paths. -/
theorem augmentedErgodicSecondMoment_last_castSucc_of_continuous {N : ℕ} {Ω : Type*}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (T : ℝ) (ω : Ω) (j : Fin N)
    (hcont : Continuous (fun t ↦ X t ω)) :
    augmentedErgodicSecondMoment X T ω (Fin.last N) j.castSucc =
      (ergodicTimeAverage X T ω).ofLp j :=
  augmentedErgodicSecondMoment_last_castSucc X T ω j
    ((hcont.comp continuous_real_toNNReal).intervalIntegrable 0 T)

/-- Bottom-right diagonal entry of `ProbabilityTheory.augmentedErgodicSecondMoment` equals `1`
whenever `T ≠ 0`. -/
theorem augmentedErgodicSecondMoment_last_last {N : ℕ} {Ω : Type*}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) {T : ℝ} (hT : T ≠ 0) (ω : Ω) :
    augmentedErgodicSecondMoment X T ω (Fin.last N) (Fin.last N) = 1 := by
  simp only [augmentedErgodicSecondMoment_apply, augmentOne_last, mul_one,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  exact inv_mul_cancel₀ hT

/-- Augmented empirical second-moment matrix of a constant trajectory equals
`Matrix.vecMulVec (augmentOne x).ofLp (augmentOne x).ofLp` when `T ≠ 0`. -/
theorem augmentedErgodicSecondMoment_const {N : ℕ} {Ω : Type*}
    (x : EuclideanSpace ℝ (Fin N)) {T : ℝ} (hT : T ≠ 0) (ω : Ω) :
    augmentedErgodicSecondMoment (fun (_ : ℝ≥0) (_ : Ω) ↦ x) T ω =
      Matrix.vecMulVec (augmentOne x).ofLp (augmentOne x).ofLp := by
  ext i j
  rw [augmentedErgodicSecondMoment_apply, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hT, one_mul, Matrix.vecMulVec_apply]

end ErgodicStatistics

/-! ### Section 5: Positive and Negative Witnesses (`N = 3`) -/

section Witnesses

/-- Positive witness (`N = 3`): exact Itô radial drift cancellation at
`x = √3 • e₀ ∈ Metric.scaledSphere 3`. -/
theorem ito_radial_drift_cancel_witness_three
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) (β : ℝ) :
    let x : EuclideanSpace ℝ (Fin 3) := Real.sqrt 3 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    2 * ⟪x, sphericalLangevinDrift V β x⟫_ℝ +
      ∑ j : Fin 3, ‖sphericalLangevinDiff j x‖ ^ 2 = 0 :=
  ito_radial_drift_cancel V β Metric.sqrt_three_smul_single_mem_scaledSphere (by norm_num)

/-- Positive witness (`N = 3`): at `x = √3 • e₀`, `L_{y ↦ y₁, 2}(y ↦ y₁)(x) = 2`. -/
theorem sphericalLangevinGenerator_witness_three :
    let x : EuclideanSpace ℝ (Fin 3) := Real.sqrt 3 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    sphericalLangevinGenerator (fun y : EuclideanSpace ℝ (Fin 3) ↦ y.ofLp 1) 2
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ y.ofLp 1) x = 2 := by
  intro x
  rw [sphericalLangevinGenerator_coord _ 2 1 Metric.sqrt_three_smul_single_mem_scaledSphere]
  have hgrad : Metric.sphericalGrad (fun y : EuclideanSpace ℝ (Fin 3) ↦ y.ofLp 1) x =
      EuclideanSpace.single (1 : Fin 3) (1 : ℝ) :=
    Metric.sphericalGrad_coord_one_sqrt_three_smul_single
  have hx1 : x.ofLp 1 = 0 := by simp [x]
  rw [hgrad, hx1]
  simp

/-- Positive witness (`N = 3`): at `x = √3 • e₀`, `Γ(y ↦ y₁, y ↦ y₁)(x) = 1 / 2`. -/
theorem sphericalCarreDuChamp_witness_three :
    let x : EuclideanSpace ℝ (Fin 3) := Real.sqrt 3 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    sphericalCarreDuChamp (fun y : EuclideanSpace ℝ (Fin 3) ↦ y.ofLp 1)
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ y.ofLp 1) x = 1 / 2 := by
  intro x
  rw [sphericalCarreDuChamp_self_eq, Metric.sphericalGrad_coord_one_sqrt_three_smul_single,
    PiLp.norm_single, norm_one, one_pow, mul_one]

/-- Positive witness (`N = 3`): top-left `3 × 3` block of `augmentedErgodicSecondMoment`
for the constant trajectory `X t ω = √3 • e₀` equals `x xᵀ`. -/
theorem augmentedErgodicSecondMoment_witness_three_castSucc_castSucc {Ω : Type*}
    {T : ℝ} (hT : T ≠ 0) (ω : Ω) (i j : Fin 3) :
    let x : EuclideanSpace ℝ (Fin 3) := Real.sqrt 3 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    augmentedErgodicSecondMoment (fun (_ : ℝ≥0) (_ : Ω) ↦ x) T ω i.castSucc j.castSucc =
      x.ofLp i * x.ofLp j := by
  intro x
  rw [augmentedErgodicSecondMoment_castSucc_castSucc, ergodicSecondMoment_const x hT ω,
    Matrix.vecMulVec_apply]

/-- Positive witness (`N = 3`): top-right column of `augmentedErgodicSecondMoment`
for the constant trajectory `X t ω = √3 • e₀` equals `x`. -/
theorem augmentedErgodicSecondMoment_witness_three_castSucc_last {Ω : Type*}
    {T : ℝ} (hT : T ≠ 0) (ω : Ω) (i : Fin 3) :
    let x : EuclideanSpace ℝ (Fin 3) := Real.sqrt 3 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    augmentedErgodicSecondMoment (fun (_ : ℝ≥0) (_ : Ω) ↦ x) T ω i.castSucc (Fin.last 3) =
      x.ofLp i := by
  intro x
  rw [augmentedErgodicSecondMoment_castSucc_last_of_continuous _ T ω i continuous_const,
    ergodicTimeAverage_const x hT ω]

/-- Positive witness (`N = 3`): bottom-left row of `augmentedErgodicSecondMoment`
for the constant trajectory `X t ω = √3 • e₀` equals `x`. -/
theorem augmentedErgodicSecondMoment_witness_three_last_castSucc {Ω : Type*}
    {T : ℝ} (hT : T ≠ 0) (ω : Ω) (j : Fin 3) :
    let x : EuclideanSpace ℝ (Fin 3) := Real.sqrt 3 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    augmentedErgodicSecondMoment (fun (_ : ℝ≥0) (_ : Ω) ↦ x) T ω (Fin.last 3) j.castSucc =
      x.ofLp j := by
  intro x
  rw [augmentedErgodicSecondMoment_last_castSucc_of_continuous _ T ω j continuous_const,
    ergodicTimeAverage_const x hT ω]

/-- Positive witness (`N = 3`): bottom-right entry of `augmentedErgodicSecondMoment`
for the constant trajectory `X t ω = √3 • e₀` equals `1`. -/
theorem augmentedErgodicSecondMoment_witness_three_last_last {Ω : Type*}
    {T : ℝ} (hT : T ≠ 0) (ω : Ω) :
    let x : EuclideanSpace ℝ (Fin 3) := Real.sqrt 3 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    augmentedErgodicSecondMoment (fun (_ : ℝ≥0) (_ : Ω) ↦ x) T ω (Fin.last 3) (Fin.last 3) =
      1 :=
  augmentedErgodicSecondMoment_last_last _ hT ω

/-- Negative witness (`N = 3`): the constant zero process `X = 0` in `ℝ³` cannot satisfy
`IsSphericalLangevinDynamics` on any filtered independent pre-Brownian space. -/
theorem not_isSphericalLangevinDynamics_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (B : Fin 3 → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) (β : ℝ)
    (X₀ : Ω → EuclideanSpace ℝ (Fin 3)) :
    ¬ IsSphericalLangevinDynamics ℱ B P hB V β 0 X₀ := by
  intro hX
  have := hB.isProbabilityMeasure
  obtain ⟨ω, hω⟩ := hX.ae_mem_scaledSphere.exists
  exact Metric.zero_notMem_scaledSphere_three (hω 0)

/-- Negative witness (`N = 3`): the constant zero process `X = 0` in `ℝ³` is not a
`IsSphericalBrownianMotion` on any filtered independent pre-Brownian space. -/
theorem not_isSphericalBrownianMotion_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (B : Fin 3 → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (X₀ : Ω → EuclideanSpace ℝ (Fin 3)) :
    ¬ IsSphericalBrownianMotion ℱ B P hB 0 X₀ :=
  not_isSphericalLangevinDynamics_zero ℱ B P hB 0 0 X₀

/-- Concrete probability-space negative witness (`N = 3`): on the canonical 3D glued Wiener
filtered space, `IsSphericalLangevinDynamics` fails for `X = 0`, `X₀ = 0`. -/
theorem exists_filteredIndepPreBrownian_not_isSphericalLangevinDynamics_zero :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (B : Fin 3 → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
      (hB : IsFilteredIndepPreBrownian ℱ B P),
      ¬ IsSphericalLangevinDynamics ℱ B P hB 0 0 0 0 :=
  ⟨Fin 3 → ℕ → C(unitInterval, ℝ), inferInstance, _,
    piGluedWienerProcess (Fin 3), piGluedWienerMeasure (Fin 3),
    isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 3),
    not_isSphericalLangevinDynamics_zero _ _ _ _ 0 0 0⟩

end Witnesses

end ProbabilityTheory

end

end
