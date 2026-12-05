module

public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Domain
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Cylindrical Drift Operators, Reaction-Diffusion Predicates, and Structural Bridges

Elliptic drift operator `stationaryDriftOp` on Euclidean cylinders `D(Ω) = ℝ × Ω ⊆ ℝⁿ`,
stationary/entire/interface/active-locus cylindrical PDE predicates, admissible invading bistable
nonlinearities and traveling waves, wave radiation/convergence/trapping predicates, localized
cylindrical drift, weak mixed-boundary critical points, invading slab stationary sequences, and
(under standard Lean axioms) structural bridges (including asymptotic phase-shift uniqueness).

## Main declarations

* `TauCeti.PDE.stationaryDriftOp`, `TauCeti.PDE.IsStationaryCylSol`,
  `TauCeti.PDE.IsStationaryCylSupersol`, `TauCeti.PDE.IsEntireCylSol`,
  `TauCeti.PDE.IsEntireCylSupersol`, `TauCeti.PDE.IsEntireCylSubsol`,
  `TauCeti.PDE.IsPositiveLocusCylSubsol`, `TauCeti.PDE.IsSubUnitLocusCylSupersol`,
  `TauCeti.PDE.IsInterfaceStationarySupersol`.
* `TauCeti.PDE.IsAdmissibleInvadingBistable`, `TauCeti.PDE.IsPosInvadingBistableWave`,
  `TauCeti.PDE.RadiatesFromWaveAtBot`, `TauCeti.PDE.ConvergesToShiftedWaveAtTop`,
  `TauCeti.PDE.AsymptoticallyDominatesWave`, `TauCeti.PDE.AsymptoticallyDominatedByWave`,
  `TauCeti.PDE.IsTrappedBetweenShiftedWaves`, `TauCeti.PDE.IsAsymptoticallyTrappedBetweenWaves`,
  `TauCeti.PDE.HasLocalizedCylDrift`, `TauCeti.PDE.IsWeakMixedCylCriticalPoint`,
  `TauCeti.PDE.IsClassicalSlabStationarySeq`.
* `TauCeti.PDE.IsAdmissibleInvadingBistable.zero_at_theta`,
  `TauCeti.PDE.isEntireCylSubsol_of_isEntireCylSol`,
  `TauCeti.PDE.isEntireCylSupersol_of_isEntireCylSol`,
  `TauCeti.PDE.IsEntireCylSubsol.isPositiveLocusCylSubsol`,
  `TauCeti.PDE.IsEntireCylSupersol.isSubUnitLocusCylSupersol`,
  `TauCeti.PDE.asymptoticallyDominatedByWave_of_radiatesFromWaveAtBot`,
  `TauCeti.PDE.asymptoticallyDominatesWave_of_radiatesFromWaveAtBot`,
  `TauCeti.PDE.isAsymptoticallyTrappedBetweenWaves_zero`,
  `TauCeti.PDE.phaseShift_unique_of_convergesToShiftedWaveAtTop`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set Topology
open scoped ContDiff

/-! ### Drift-reaction operators, cylindrical PDE predicates, and invading bistable waves -/
section CylindricalOperatorsAndPredicates
variable {n : ℕ}

/-- Stationary elliptic drift operator `L_k w(x) := -Δ w(x) + ⟪k(x), ∇ w(x)⟫` on `ℝⁿ`. -/
def stationaryDriftOp (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -Laplacian.laplacian w x + inner ℝ (k x) (gradient w x)

/-- Definitional equation for `stationaryDriftOp`. -/
theorem stationaryDriftOp_def (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n) → ℝ) :
    stationaryDriftOp k w = fun x ↦ -Laplacian.laplacian w x + inner ℝ (k x) (gradient w x) := by
  ext x; rw [stationaryDriftOp]

/-- Pointwise evaluation formula for `stationaryDriftOp k w x`. -/
@[simp, grind =] theorem stationaryDriftOp_apply
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    stationaryDriftOp k w x = -Laplacian.laplacian w x + inner ℝ (k x) (gradient w x) := by
  rw [stationaryDriftOp]

section StationaryCylDefs
variable (Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))) (I : Set ℝ)
  (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (f : ℝ → ℝ)
  (w : EuclideanSpace ℝ (Fin n) → ℝ)

/-- Classical stationary cylindrical solution of `L_k w = f(w)` on `cylSlice Ω I` with
homogeneous lateral Neumann condition on `cylLateralSlice Ω I`. -/
def IsStationaryCylSol : Prop :=
  (∀ x ∈ cylSlice Ω I, ContDiffAt ℝ 2 w x) ∧ (∀ x ∈ cylLateralSlice Ω I, ContDiffAt ℝ 1 w x) ∧
  (∀ x ∈ cylSlice Ω I, stationaryDriftOp k w x = f (w x)) ∧
  ∀ x ∈ cylLateralSlice Ω I, ∀ ν' : EuclideanSpace ℝ (Fin (n - 1)),
    HasInwardUnitNormalAt Ω ν' (cylCrossProj x) → inner ℝ (gradient w x) (cylLiftNormal ν') = 0

/-- Classical stationary cylindrical supersolution of `L_k w ≥ f(w)` on `cylSlice Ω I` with
inward-normal inequality `⟪∇ w, cylLiftNormal ν'⟫ ≤ 0` on `cylLateralSlice Ω I`. -/
def IsStationaryCylSupersol : Prop :=
  (∀ x ∈ cylSlice Ω I, ContDiffAt ℝ 2 w x) ∧ (∀ x ∈ cylLateralSlice Ω I, ContDiffAt ℝ 1 w x) ∧
  (∀ x ∈ cylSlice Ω I, f (w x) ≤ stationaryDriftOp k w x) ∧
  ∀ x ∈ cylLateralSlice Ω I, ∀ ν' : EuclideanSpace ℝ (Fin (n - 1)),
    HasInwardUnitNormalAt Ω ν' (cylCrossProj x) → inner ℝ (gradient w x) (cylLiftNormal ν') ≤ 0
end StationaryCylDefs

section StationaryCylIff
variable {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} {I : Set ℝ}
  {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {f : ℝ → ℝ}
  {w : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Unfolding equivalence for `IsStationaryCylSol`. -/
@[grind =] theorem isStationaryCylSol_iff : IsStationaryCylSol Ω I k f w ↔
    (∀ x ∈ cylSlice Ω I, ContDiffAt ℝ 2 w x) ∧ (∀ x ∈ cylLateralSlice Ω I, ContDiffAt ℝ 1 w x) ∧
    (∀ x ∈ cylSlice Ω I, stationaryDriftOp k w x = f (w x)) ∧
    ∀ x ∈ cylLateralSlice Ω I, ∀ ν' : EuclideanSpace ℝ (Fin (n - 1)),
      HasInwardUnitNormalAt Ω ν' (cylCrossProj x) →
        inner ℝ (gradient w x) (cylLiftNormal ν') = 0 := by rw [IsStationaryCylSol]

/-- Unfolding equivalence for `IsStationaryCylSupersol`. -/
@[grind =] theorem isStationaryCylSupersol_iff : IsStationaryCylSupersol Ω I k f w ↔
    (∀ x ∈ cylSlice Ω I, ContDiffAt ℝ 2 w x) ∧ (∀ x ∈ cylLateralSlice Ω I, ContDiffAt ℝ 1 w x) ∧
    (∀ x ∈ cylSlice Ω I, f (w x) ≤ stationaryDriftOp k w x) ∧
    ∀ x ∈ cylLateralSlice Ω I, ∀ ν' : EuclideanSpace ℝ (Fin (n - 1)),
      HasInwardUnitNormalAt Ω ν' (cylCrossProj x) →
        inner ℝ (gradient w x) (cylLiftNormal ν') ≤ 0 := by rw [IsStationaryCylSupersol]
end StationaryCylIff

section EntireCylDefs
variable (Ω : Set (EuclideanSpace ℝ (Fin (n - 1))))
  (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (f : ℝ → ℝ)
  (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)

/-- Classical entire cylindrical `C^{1,2}` solution of `∂_t u + L_k u = f(u)` on `ℝ × D(Ω)` with
joint continuity on `ℝ × closure (D(Ω))` and homogeneous lateral Neumann BC on `ℝ × Γ(Ω)`. -/
def IsEntireCylSol : Prop :=
  ContinuousOn (Function.uncurry u) (univ ×ˢ closure (cylDomain Ω)) ∧
  (∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
  (∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), ContDiffAt ℝ 1 (u t) x) ∧
  (∀ t : ℝ, ∀ x ∈ cylDomain Ω, ContDiffAt ℝ 2 (u t) x) ∧
  (∀ t : ℝ, ∀ x ∈ cylDomain Ω,
    deriv (fun s ↦ u s x) t + stationaryDriftOp k (u t) x = f (u t x)) ∧
  ∀ t : ℝ, ∀ x ∈ cylLateralBoundary Ω, ∀ ν' : EuclideanSpace ℝ (Fin (n - 1)),
    HasInwardUnitNormalAt Ω ν' (cylCrossProj x) → inner ℝ (gradient (u t) x) (cylLiftNormal ν') = 0

/-- Classical entire cylindrical `C^{1,2}` supersolution of `∂_t u + L_k u ≥ f(u)` on `ℝ × D(Ω)`
with joint continuity on `ℝ × closure (D(Ω))` and `⟪∇ u, cylLiftNormal ν'⟫ ≤ 0` on `ℝ × Γ(Ω)`. -/
def IsEntireCylSupersol : Prop :=
  ContinuousOn (Function.uncurry u) (univ ×ˢ closure (cylDomain Ω)) ∧
  (∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
  (∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), ContDiffAt ℝ 1 (u t) x) ∧
  (∀ t : ℝ, ∀ x ∈ cylDomain Ω, ContDiffAt ℝ 2 (u t) x) ∧
  (∀ t : ℝ, ∀ x ∈ cylDomain Ω,
    f (u t x) ≤ deriv (fun s ↦ u s x) t + stationaryDriftOp k (u t) x) ∧
  ∀ t : ℝ, ∀ x ∈ cylLateralBoundary Ω, ∀ ν' : EuclideanSpace ℝ (Fin (n - 1)),
    HasInwardUnitNormalAt Ω ν' (cylCrossProj x) → inner ℝ (gradient (u t) x) (cylLiftNormal ν') ≤ 0

/-- Classical entire cylindrical `C^{1,2}` subsolution of `∂_t u + L_k u ≤ f(u)` on `ℝ × D(Ω)`
with joint continuity on `ℝ × closure (D(Ω))` and `0 ≤ ⟪∇ u, cylLiftNormal ν'⟫` on `ℝ × Γ(Ω)`. -/
def IsEntireCylSubsol : Prop :=
  ContinuousOn (Function.uncurry u) (univ ×ˢ closure (cylDomain Ω)) ∧
  (∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
  (∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), ContDiffAt ℝ 1 (u t) x) ∧
  (∀ t : ℝ, ∀ x ∈ cylDomain Ω, ContDiffAt ℝ 2 (u t) x) ∧
  (∀ t : ℝ, ∀ x ∈ cylDomain Ω,
    deriv (fun s ↦ u s x) t + stationaryDriftOp k (u t) x ≤ f (u t x)) ∧
  ∀ t : ℝ, ∀ x ∈ cylLateralBoundary Ω, ∀ ν' : EuclideanSpace ℝ (Fin (n - 1)),
    HasInwardUnitNormalAt Ω ν' (cylCrossProj x) → 0 ≤ inner ℝ (gradient (u t) x) (cylLiftNormal ν')

/-- Classical cylindrical subsolution on the active positive locus `{u > 0}` with joint continuity
on `ℝ × closure (D(Ω))` and upper bound `u ≤ 1`. -/
def IsPositiveLocusCylSubsol : Prop :=
  ContinuousOn (Function.uncurry u) (univ ×ˢ closure (cylDomain Ω)) ∧
  (∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
  (∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), ContDiffAt ℝ 1 (u t) x) ∧
  (∀ t : ℝ, ∀ x ∈ cylDomain Ω, ContDiffAt ℝ 2 (u t) x) ∧
  (∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u t x ≤ 1) ∧
  (∀ t : ℝ, ∀ x ∈ cylDomain Ω, 0 < u t x →
    deriv (fun s ↦ u s x) t + stationaryDriftOp k (u t) x ≤ f (u t x)) ∧
  ∀ t : ℝ, ∀ x ∈ cylLateralBoundary Ω, 0 < u t x → ∀ ν' : EuclideanSpace ℝ (Fin (n - 1)),
    HasInwardUnitNormalAt Ω ν' (cylCrossProj x) → 0 ≤ inner ℝ (gradient (u t) x) (cylLiftNormal ν')

/-- Classical cylindrical supersolution on the active sub-unit locus `{u < 1}` with joint
continuity on `ℝ × closure (D(Ω))` and lower bound `0 ≤ u`. -/
def IsSubUnitLocusCylSupersol : Prop :=
  ContinuousOn (Function.uncurry u) (univ ×ˢ closure (cylDomain Ω)) ∧
  (∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
  (∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), ContDiffAt ℝ 1 (u t) x) ∧
  (∀ t : ℝ, ∀ x ∈ cylDomain Ω, ContDiffAt ℝ 2 (u t) x) ∧
  (∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), 0 ≤ u t x) ∧
  (∀ t : ℝ, ∀ x ∈ cylDomain Ω, u t x < 1 →
    f (u t x) ≤ deriv (fun s ↦ u s x) t + stationaryDriftOp k (u t) x) ∧
  ∀ t : ℝ, ∀ x ∈ cylLateralBoundary Ω, u t x < 1 → ∀ ν' : EuclideanSpace ℝ (Fin (n - 1)),
    HasInwardUnitNormalAt Ω ν' (cylCrossProj x) → inner ℝ (gradient (u t) x) (cylLiftNormal ν') ≤ 0
end EntireCylDefs

section EntireCylIff
variable {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}
  {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {f : ℝ → ℝ}
  {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}

/-- Unfolding equivalence for `IsEntireCylSol`. -/
@[grind =] theorem isEntireCylSol_iff : IsEntireCylSol Ω k f u ↔
    ContinuousOn (Function.uncurry u) (univ ×ˢ closure (cylDomain Ω)) ∧
    (∀ t, ∀ x ∈ closure (cylDomain Ω), DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
    (∀ t, ∀ x ∈ closure (cylDomain Ω), ContDiffAt ℝ 1 (u t) x) ∧
    (∀ t, ∀ x ∈ cylDomain Ω, ContDiffAt ℝ 2 (u t) x) ∧
    (∀ t, ∀ x ∈ cylDomain Ω,
      deriv (fun s ↦ u s x) t + stationaryDriftOp k (u t) x = f (u t x)) ∧
    ∀ t, ∀ x ∈ cylLateralBoundary Ω, ∀ ν' : EuclideanSpace ℝ (Fin (n - 1)),
      HasInwardUnitNormalAt Ω ν' (cylCrossProj x) →
        inner ℝ (gradient (u t) x) (cylLiftNormal ν') = 0 := by rw [IsEntireCylSol]

/-- Unfolding equivalence for `IsEntireCylSupersol`. -/
@[grind =] theorem isEntireCylSupersol_iff : IsEntireCylSupersol Ω k f u ↔
    ContinuousOn (Function.uncurry u) (univ ×ˢ closure (cylDomain Ω)) ∧
    (∀ t, ∀ x ∈ closure (cylDomain Ω), DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
    (∀ t, ∀ x ∈ closure (cylDomain Ω), ContDiffAt ℝ 1 (u t) x) ∧
    (∀ t, ∀ x ∈ cylDomain Ω, ContDiffAt ℝ 2 (u t) x) ∧
    (∀ t, ∀ x ∈ cylDomain Ω,
      f (u t x) ≤ deriv (fun s ↦ u s x) t + stationaryDriftOp k (u t) x) ∧
    ∀ t, ∀ x ∈ cylLateralBoundary Ω, ∀ ν' : EuclideanSpace ℝ (Fin (n - 1)),
      HasInwardUnitNormalAt Ω ν' (cylCrossProj x) →
        inner ℝ (gradient (u t) x) (cylLiftNormal ν') ≤ 0 := by rw [IsEntireCylSupersol]

/-- Unfolding equivalence for `IsEntireCylSubsol`. -/
@[grind =] theorem isEntireCylSubsol_iff : IsEntireCylSubsol Ω k f u ↔
    ContinuousOn (Function.uncurry u) (univ ×ˢ closure (cylDomain Ω)) ∧
    (∀ t, ∀ x ∈ closure (cylDomain Ω), DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
    (∀ t, ∀ x ∈ closure (cylDomain Ω), ContDiffAt ℝ 1 (u t) x) ∧
    (∀ t, ∀ x ∈ cylDomain Ω, ContDiffAt ℝ 2 (u t) x) ∧
    (∀ t, ∀ x ∈ cylDomain Ω,
      deriv (fun s ↦ u s x) t + stationaryDriftOp k (u t) x ≤ f (u t x)) ∧
    ∀ t, ∀ x ∈ cylLateralBoundary Ω, ∀ ν' : EuclideanSpace ℝ (Fin (n - 1)),
      HasInwardUnitNormalAt Ω ν' (cylCrossProj x) →
        0 ≤ inner ℝ (gradient (u t) x) (cylLiftNormal ν') := by rw [IsEntireCylSubsol]

/-- Unfolding equivalence for `IsPositiveLocusCylSubsol`. -/
@[grind =] theorem isPositiveLocusCylSubsol_iff : IsPositiveLocusCylSubsol Ω k f u ↔
    ContinuousOn (Function.uncurry u) (univ ×ˢ closure (cylDomain Ω)) ∧
    (∀ t, ∀ x ∈ closure (cylDomain Ω), DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
    (∀ t, ∀ x ∈ closure (cylDomain Ω), ContDiffAt ℝ 1 (u t) x) ∧
    (∀ t, ∀ x ∈ cylDomain Ω, ContDiffAt ℝ 2 (u t) x) ∧
    (∀ t, ∀ x ∈ closure (cylDomain Ω), u t x ≤ 1) ∧
    (∀ t, ∀ x ∈ cylDomain Ω, 0 < u t x →
      deriv (fun s ↦ u s x) t + stationaryDriftOp k (u t) x ≤ f (u t x)) ∧
    ∀ t, ∀ x ∈ cylLateralBoundary Ω, 0 < u t x → ∀ ν' : EuclideanSpace ℝ (Fin (n - 1)),
      HasInwardUnitNormalAt Ω ν' (cylCrossProj x) →
        0 ≤ inner ℝ (gradient (u t) x) (cylLiftNormal ν') := by rw [IsPositiveLocusCylSubsol]

/-- Unfolding equivalence for `IsSubUnitLocusCylSupersol`. -/
@[grind =] theorem isSubUnitLocusCylSupersol_iff : IsSubUnitLocusCylSupersol Ω k f u ↔
    ContinuousOn (Function.uncurry u) (univ ×ˢ closure (cylDomain Ω)) ∧
    (∀ t, ∀ x ∈ closure (cylDomain Ω), DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
    (∀ t, ∀ x ∈ closure (cylDomain Ω), ContDiffAt ℝ 1 (u t) x) ∧
    (∀ t, ∀ x ∈ cylDomain Ω, ContDiffAt ℝ 2 (u t) x) ∧
    (∀ t, ∀ x ∈ closure (cylDomain Ω), 0 ≤ u t x) ∧
    (∀ t, ∀ x ∈ cylDomain Ω, u t x < 1 →
      f (u t x) ≤ deriv (fun s ↦ u s x) t + stationaryDriftOp k (u t) x) ∧
    ∀ t, ∀ x ∈ cylLateralBoundary Ω, u t x < 1 → ∀ ν' : EuclideanSpace ℝ (Fin (n - 1)),
      HasInwardUnitNormalAt Ω ν' (cylCrossProj x) →
        inner ℝ (gradient (u t) x) (cylLiftNormal ν') ≤ 0 := by rw [IsSubUnitLocusCylSupersol]
end EntireCylIff

/-- Admissible `a`-interface stationary supersolution `W` on `closure (cylDomain Ω)`: continuous
on `closure (cylDomain Ω)`, stationary supersolution over `Iio a` and `Ioi a`, with one-sided
axial derivatives `d_plus ≤ d_minus` along `{axialCoord x = a}`. -/
def IsInterfaceStationarySupersol (Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))) (a : ℝ)
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (f : ℝ → ℝ)
    (W : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContinuousOn W (closure (cylDomain Ω)) ∧
  IsStationaryCylSupersol Ω (Iio a) k f W ∧ IsStationaryCylSupersol Ω (Ioi a) k f W ∧
  ∀ x ∈ cylDomain Ω, axialCoord x = a → ∃ d_minus d_plus : ℝ,
    HasDerivWithinAt (fun s ↦ W (x + cylCoordInsert 0 s)) d_minus (Iic 0) 0 ∧
    HasDerivWithinAt (fun s ↦ W (x + cylCoordInsert 0 s)) d_plus (Ici 0) 0 ∧ d_plus ≤ d_minus

/-- Unfolding equivalence for `IsInterfaceStationarySupersol`. -/
@[grind =] theorem isInterfaceStationarySupersol_iff
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} {a : ℝ}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {f : ℝ → ℝ}
    {W : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsInterfaceStationarySupersol Ω a k f W ↔ ContinuousOn W (closure (cylDomain Ω)) ∧
      IsStationaryCylSupersol Ω (Iio a) k f W ∧ IsStationaryCylSupersol Ω (Ioi a) k f W ∧
      ∀ x ∈ cylDomain Ω, axialCoord x = a → ∃ d_minus d_plus : ℝ,
        HasDerivWithinAt (fun s ↦ W (x + cylCoordInsert 0 s)) d_minus (Iic 0) 0 ∧
        HasDerivWithinAt (fun s ↦ W (x + cylCoordInsert 0 s)) d_plus (Ici 0) 0 ∧
        d_plus ≤ d_minus := by rw [IsInterfaceStationarySupersol]

/-- Admissible `C²([0, 1])` invading bistable nonlinearity `(f, θ)` with `0 < θ < 1`,
`f(0) = f(1) = 0`, `f'|_{[0, 1]}(0) < 0`, `f'|_{[0, 1]}(1) < 0`, `f < 0` on `(0, θ)`,
`f > 0` on `(θ, 1)`, and `∫ s in (0 : ℝ)..1, f s > 0`. -/
def IsAdmissibleInvadingBistable (f : ℝ → ℝ) (θ : ℝ) : Prop :=
  0 < θ ∧ θ < 1 ∧ ContDiffOn ℝ 2 f (Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 0 ∧
  derivWithin f (Icc 0 1) 0 < 0 ∧ derivWithin f (Icc 0 1) 1 < 0 ∧
  (∀ u ∈ Ioo 0 θ, f u < 0) ∧ (∀ u ∈ Ioo θ 1, 0 < f u) ∧ 0 < ∫ s in (0 : ℝ)..1, f s

/-- Unfolding equivalence for `IsAdmissibleInvadingBistable`. -/
@[grind =] theorem isAdmissibleInvadingBistable_iff {f : ℝ → ℝ} {θ : ℝ} :
    IsAdmissibleInvadingBistable f θ ↔
      0 < θ ∧ θ < 1 ∧ ContDiffOn ℝ 2 f (Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 0 ∧
      derivWithin f (Icc 0 1) 0 < 0 ∧ derivWithin f (Icc 0 1) 1 < 0 ∧
      (∀ u ∈ Ioo 0 θ, f u < 0) ∧ (∀ u ∈ Ioo θ 1, 0 < f u) ∧ 0 < ∫ s in (0 : ℝ)..1, f s := by
  rw [IsAdmissibleInvadingBistable]

/-- Positively invading bistable traveling wave `(φ, c)` for `f`: `c > 0`, `φ` and `φ'`
differentiable, `φ''(z) - c * φ'(z) + f(φ(z)) = 0`, `φ(z) ∈ (0, 1)`, `φ'(z) > 0`,
`φ(-∞) = 0`, and `φ(+∞) = 1`. -/
def IsPosInvadingBistableWave (f : ℝ → ℝ) (φ : ℝ → ℝ) (c : ℝ) : Prop :=
  0 < c ∧ Differentiable ℝ φ ∧ Differentiable ℝ (deriv φ) ∧
  (∀ z : ℝ, deriv (deriv φ) z - c * deriv φ z + f (φ z) = 0) ∧
  (∀ z : ℝ, φ z ∈ Ioo 0 1) ∧ (∀ z : ℝ, 0 < deriv φ z) ∧
  Tendsto φ atBot (𝓝 0) ∧ Tendsto φ atTop (𝓝 1)

/-- Unfolding equivalence for `IsPosInvadingBistableWave`. -/
@[grind =] theorem isPosInvadingBistableWave_iff {f φ : ℝ → ℝ} {c : ℝ} :
    IsPosInvadingBistableWave f φ c ↔
      0 < c ∧ Differentiable ℝ φ ∧ Differentiable ℝ (deriv φ) ∧
      (∀ z : ℝ, deriv (deriv φ) z - c * deriv φ z + f (φ z) = 0) ∧
      (∀ z : ℝ, φ z ∈ Ioo 0 1) ∧ (∀ z : ℝ, 0 < deriv φ z) ∧
      Tendsto φ atBot (𝓝 0) ∧ Tendsto φ atTop (𝓝 1) := by rw [IsPosInvadingBistableWave]

section WaveAsymptoticDefs
variable (Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))) (φ : ℝ → ℝ) (c : ℝ)
/-- Uniform backward asymptotic radiation from `(φ, c)` on `closure (cylDomain Ω)` as `t → -∞`. -/
def RadiatesFromWaveAtBot (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T_ε : ℝ, ∀ t ≤ T_ε, ∀ x ∈ closure (cylDomain Ω),
    |u t x - φ (axialCoord x + c * t)| < ε

/-- Uniform forward asymptotic convergence to `φ(x₁ + c t + β)` on `closure (cylDomain Ω)`. -/
def ConvergesToShiftedWaveAtTop (β : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T_ε : ℝ, ∀ t ≥ T_ε, ∀ x ∈ closure (cylDomain Ω),
    |u t x - φ (axialCoord x + c * t + β)| < ε

/-- Asymptotic dominance of `(φ, c)` by `v` on `closure (cylDomain Ω)` as `t → -∞`. -/
def AsymptoticallyDominatesWave (v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T_ε : ℝ, ∀ t ≤ T_ε, ∀ x ∈ closure (cylDomain Ω),
    φ (axialCoord x + c * t) - ε ≤ v t x

/-- Asymptotic domination of `u` by `(φ, c)` on `closure (cylDomain Ω)` as `t → -∞`. -/
def AsymptoticallyDominatedByWave (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T_ε : ℝ, ∀ t ≤ T_ε, ∀ x ∈ closure (cylDomain Ω),
    u t x ≤ φ (axialCoord x + c * t) + ε

/-- Forward trapping of `u` between `φ(x₁ + c t + z_low)` and `φ(x₁ + c t + z_high)`. -/
def IsTrappedBetweenShiftedWaves (t₀ z_low z_high : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ t ≥ t₀, ∀ x ∈ closure (cylDomain Ω),
    φ (axialCoord x + c * t + z_low) ≤ u t x ∧ u t x ≤ φ (axialCoord x + c * t + z_high)

/-- Asymptotic Fife–McLeod trapping of `u` between shifted waves with `q_low, q_high → 0`. -/
def IsAsymptoticallyTrappedBetweenWaves (t₀ z_low z_high : ℝ) (q_low q_high : ℝ → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Tendsto q_low atTop (𝓝 0) ∧ Tendsto q_high atTop (𝓝 0) ∧
  ∀ t ≥ t₀, ∀ x ∈ closure (cylDomain Ω),
    φ (axialCoord x + c * t + z_low) - q_low t ≤ u t x ∧
    u t x ≤ φ (axialCoord x + c * t + z_high) + q_high t
end WaveAsymptoticDefs

section WaveAsymptoticIff
variable {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} {φ : ℝ → ℝ} {c β t₀ z_low z_high : ℝ}
  {q_low q_high : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
/-- Unfolding equivalence for `RadiatesFromWaveAtBot`. -/
@[grind =] theorem radiatesFromWaveAtBot_iff : RadiatesFromWaveAtBot Ω φ c u ↔
    ∀ ε : ℝ, 0 < ε → ∃ T_ε : ℝ, ∀ t ≤ T_ε, ∀ x ∈ closure (cylDomain Ω),
      |u t x - φ (axialCoord x + c * t)| < ε := by rw [RadiatesFromWaveAtBot]

/-- Unfolding equivalence for `ConvergesToShiftedWaveAtTop`. -/
@[grind =] theorem convergesToShiftedWaveAtTop_iff : ConvergesToShiftedWaveAtTop Ω φ c β u ↔
    ∀ ε : ℝ, 0 < ε → ∃ T_ε : ℝ, ∀ t ≥ T_ε, ∀ x ∈ closure (cylDomain Ω),
      |u t x - φ (axialCoord x + c * t + β)| < ε := by rw [ConvergesToShiftedWaveAtTop]

/-- Unfolding equivalence for `AsymptoticallyDominatesWave`. -/
@[grind =] theorem asymptoticallyDominatesWave_iff : AsymptoticallyDominatesWave Ω φ c u ↔
    ∀ ε : ℝ, 0 < ε → ∃ T_ε : ℝ, ∀ t ≤ T_ε, ∀ x ∈ closure (cylDomain Ω),
      φ (axialCoord x + c * t) - ε ≤ u t x := by rw [AsymptoticallyDominatesWave]

/-- Unfolding equivalence for `AsymptoticallyDominatedByWave`. -/
@[grind =] theorem asymptoticallyDominatedByWave_iff : AsymptoticallyDominatedByWave Ω φ c u ↔
    ∀ ε : ℝ, 0 < ε → ∃ T_ε : ℝ, ∀ t ≤ T_ε, ∀ x ∈ closure (cylDomain Ω),
      u t x ≤ φ (axialCoord x + c * t) + ε := by rw [AsymptoticallyDominatedByWave]

/-- Unfolding equivalence for `IsTrappedBetweenShiftedWaves`. -/
@[grind =] theorem isTrappedBetweenShiftedWaves_iff :
    IsTrappedBetweenShiftedWaves Ω φ c t₀ z_low z_high u ↔
      ∀ t ≥ t₀, ∀ x ∈ closure (cylDomain Ω),
        φ (axialCoord x + c * t + z_low) ≤ u t x ∧ u t x ≤ φ (axialCoord x + c * t + z_high) := by
  rw [IsTrappedBetweenShiftedWaves]

/-- Unfolding equivalence for `IsAsymptoticallyTrappedBetweenWaves`. -/
@[grind =] theorem isAsymptoticallyTrappedBetweenWaves_iff :
    IsAsymptoticallyTrappedBetweenWaves Ω φ c t₀ z_low z_high q_low q_high u ↔
      Tendsto q_low atTop (𝓝 0) ∧ Tendsto q_high atTop (𝓝 0) ∧
      ∀ t ≥ t₀, ∀ x ∈ closure (cylDomain Ω),
        φ (axialCoord x + c * t + z_low) - q_low t ≤ u t x ∧
        u t x ≤ φ (axialCoord x + c * t + z_high) + q_high t := by
  rw [IsAsymptoticallyTrappedBetweenWaves]
end WaveAsymptoticIff

/-- Spatial `C¹` drift field `k` on `ℝⁿ` supported in `[-x₀, 0]` along `closure (cylDomain Ω)`. -/
def HasLocalizedCylDrift (Ω : Set (EuclideanSpace ℝ (Fin (n - 1))))
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x₀ : ℝ) : Prop :=
  0 < x₀ ∧ ContDiff ℝ 1 k ∧
  ∀ x ∈ closure (cylDomain Ω), (axialCoord x < -x₀ ∨ 0 < axialCoord x) → k x = 0

/-- Unfolding equivalence for `HasLocalizedCylDrift`. -/
@[grind =] theorem hasLocalizedCylDrift_iff {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ} :
    HasLocalizedCylDrift Ω k x₀ ↔ 0 < x₀ ∧ ContDiff ℝ 1 k ∧
      ∀ x ∈ closure (cylDomain Ω), (axialCoord x < -x₀ ∨ 0 < axialCoord x) → k x = 0 := by
  rw [HasLocalizedCylDrift]

/-- Weak mixed-boundary critical point `(w, G)` on `cylSlab Ω R a` with weight `exp(-H(x))`,
weak gradient `G`, confinement `0 ≤ w ≤ 1` a.e., weighted Euler–Lagrange identity, and `L²` cap
trace limits `0` at `x₁ = R` and `1` at `x₁ = a`. -/
def IsWeakMixedCylCriticalPoint (Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))) (R a : ℝ)
    (H : EuclideanSpace ℝ (Fin n) → ℝ) (f : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  MemLp w 2 (volume.restrict (cylSlab Ω R a)) ∧ MemLp G 2 (volume.restrict (cylSlab Ω R a)) ∧
  (∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ cylSlab Ω R a → ∀ i : Fin n,
      ∫ x in cylSlab Ω R a, w x * fderiv ℝ φ x (EuclideanSpace.single i 1) =
        -∫ x in cylSlab Ω R a, G x i * φ x) ∧
  (∀ᵐ x ∂(volume.restrict (cylSlab Ω R a)), w x ∈ Icc 0 1) ∧
  (∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ →
    (∃ ε, 0 < ε ∧ ∀ x ∈ cylSlab Ω R a, (axialCoord x ≤ R + ε ∨ a - ε ≤ axialCoord x) → φ x = 0) →
    ∫ x in cylSlab Ω R a, (inner ℝ (G x) (gradient φ x) - f (w x) * φ x) * Real.exp (-H x) = 0) ∧
  Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ x in cylSlab Ω R (R + h), w x ^ 2) (𝓝[>] 0) (𝓝 0) ∧
  Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ x in cylSlab Ω (a - h) a, (w x - 1) ^ 2) (𝓝[>] 0) (𝓝 0)

/-- Unfolding equivalence for `IsWeakMixedCylCriticalPoint`. -/
@[grind =] theorem isWeakMixedCylCriticalPoint_iff
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} {R a : ℝ}
    {H : EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsWeakMixedCylCriticalPoint Ω R a H f w G ↔
      MemLp w 2 (volume.restrict (cylSlab Ω R a)) ∧ MemLp G 2 (volume.restrict (cylSlab Ω R a)) ∧
      (∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ cylSlab Ω R a → ∀ i : Fin n,
          ∫ x in cylSlab Ω R a, w x * fderiv ℝ φ x (EuclideanSpace.single i 1) =
            -∫ x in cylSlab Ω R a, G x i * φ x) ∧
      (∀ᵐ x ∂(volume.restrict (cylSlab Ω R a)), w x ∈ Icc 0 1) ∧
      (∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ →
        (∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ cylSlab Ω R a,
          (axialCoord x ≤ R + ε ∨ a - ε ≤ axialCoord x) → φ x = 0) →
        ∫ x in cylSlab Ω R a,
          (inner ℝ (G x) (gradient φ x) - f (w x) * φ x) * Real.exp (-H x) = 0) ∧
      Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ x in cylSlab Ω R (R + h), w x ^ 2) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ x in cylSlab Ω (a - h) a, (w x - 1) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  rw [IsWeakMixedCylCriticalPoint]

/-- Sequence of `[0, 1]`-valued classical stationary cylindrical solutions on invading slabs
`cylSlab Ω (R_seq m) a` (`R_seq m < a`, `R_seq m → -∞`) with right-cap value `1` at `x₁ = a`. -/
def IsClassicalSlabStationarySeq (Ω : Set (EuclideanSpace ℝ (Fin (n - 1))))
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (f : ℝ → ℝ)
    (a : ℝ) (R_seq : ℕ → ℝ) (w_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ m : ℕ, R_seq m < a) ∧ Tendsto R_seq atTop atBot ∧ ∀ m : ℕ,
    ContinuousOn (w_seq m) (closure (cylSlab Ω (R_seq m) a)) ∧
    (∀ x ∈ closure (cylSlab Ω (R_seq m) a), ContDiffAt ℝ 1 (w_seq m) x) ∧
    (∀ x ∈ closure (cylSlab Ω (R_seq m) a), w_seq m x ∈ Icc 0 1) ∧
    (∀ x ∈ closure (cylDomain Ω), axialCoord x = a → w_seq m x = 1) ∧
    IsStationaryCylSol Ω (Ioo (R_seq m) a) k f (w_seq m)

/-- Unfolding equivalence for `IsClassicalSlabStationarySeq`. -/
@[grind =] theorem isClassicalSlabStationarySeq_iff
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {f : ℝ → ℝ}
    {a : ℝ} {R_seq : ℕ → ℝ} {w_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} :
    IsClassicalSlabStationarySeq Ω k f a R_seq w_seq ↔
      (∀ m : ℕ, R_seq m < a) ∧ Tendsto R_seq atTop atBot ∧ ∀ m : ℕ,
        ContinuousOn (w_seq m) (closure (cylSlab Ω (R_seq m) a)) ∧
        (∀ x ∈ closure (cylSlab Ω (R_seq m) a), ContDiffAt ℝ 1 (w_seq m) x) ∧
        (∀ x ∈ closure (cylSlab Ω (R_seq m) a), w_seq m x ∈ Icc 0 1) ∧
        (∀ x ∈ closure (cylDomain Ω), axialCoord x = a → w_seq m x = 1) ∧
        IsStationaryCylSol Ω (Ioo (R_seq m) a) k f (w_seq m) := by
  rw [IsClassicalSlabStationarySeq]
end CylindricalOperatorsAndPredicates

/-! ### Under standard Lean axioms, structural bridges and asymptotic phase-shift uniqueness -/
section StructuralBridges
variable {n : ℕ}

/-- Continuity on `[0, 1]` and opposite strict signs on `(0, θ)` and `(θ, 1)` force `f θ = 0`. -/
theorem IsAdmissibleInvadingBistable.zero_at_theta {f : ℝ → ℝ} {θ : ℝ}
    (hf : IsAdmissibleInvadingBistable f θ) : f θ = 0 := by
  obtain ⟨hθ0, hθ1, hc2, -, -, -, -, hneg, hpos, -⟩ := isAdmissibleInvadingBistable_iff.mp hf
  have hle : f θ ≤ 0 := by
    have hne : (𝓝[Ioo 0 θ] θ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo hθ0.ne]; exact ⟨hθ0.le, le_rfl⟩)
    exact le_of_tendsto ((hc2.continuousOn θ ⟨hθ0.le, hθ1.le⟩).mono
        (show Ioo (0 : ℝ) θ ⊆ Icc 0 1 from fun u hu ↦ ⟨hu.1.le, (hu.2.trans hθ1).le⟩))
      (eventually_nhdsWithin_of_forall fun u hu ↦ (hneg u hu).le)
  have hge : 0 ≤ f θ := by
    have hne : (𝓝[Ioo θ 1] θ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo hθ1.ne]; exact ⟨le_rfl, hθ1.le⟩)
    exact ge_of_tendsto ((hc2.continuousOn θ ⟨hθ0.le, hθ1.le⟩).mono
        (show Ioo θ 1 ⊆ Icc 0 1 from fun u hu ↦ ⟨(hθ0.trans hu.1).le, hu.2.le⟩))
      (eventually_nhdsWithin_of_forall fun u hu ↦ (hpos u hu).le)
  exact le_antisymm hle hge

section SolutionEmbeddings
variable {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}
  {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {f : ℝ → ℝ}
  {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
/-- Every classical entire cylindrical solution is an entire cylindrical subsolution. -/
theorem isEntireCylSubsol_of_isEntireCylSol (hu : IsEntireCylSol Ω k f u) :
    IsEntireCylSubsol Ω k f u := by
  obtain ⟨hcont, hdt, hc1, hc2, hpde, hbc⟩ := isEntireCylSol_iff.mp hu
  exact isEntireCylSubsol_iff.mpr ⟨hcont, hdt, hc1, hc2, fun t x hx ↦ (hpde t x hx).le,
    fun t x hx ν' hν' ↦ (hbc t x hx ν' hν').symm.le⟩

/-- Every classical entire cylindrical solution is an entire cylindrical supersolution. -/
theorem isEntireCylSupersol_of_isEntireCylSol (hu : IsEntireCylSol Ω k f u) :
    IsEntireCylSupersol Ω k f u := by
  obtain ⟨hcont, hdt, hc1, hc2, hpde, hbc⟩ := isEntireCylSol_iff.mp hu
  exact isEntireCylSupersol_iff.mpr ⟨hcont, hdt, hc1, hc2, fun t x hx ↦ (hpde t x hx).ge,
    fun t x hx ν' hν' ↦ (hbc t x hx ν' hν').le⟩

/-- Every entire cylindrical subsolution with `u ≤ 1` satisfies `IsPositiveLocusCylSubsol`. -/
theorem IsEntireCylSubsol.isPositiveLocusCylSubsol (hv : IsEntireCylSubsol Ω k f u)
    (hle1 : ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), u t x ≤ 1) :
    IsPositiveLocusCylSubsol Ω k f u := by
  obtain ⟨hcont, hdt, hc1, hc2, hpde, hbc⟩ := isEntireCylSubsol_iff.mp hv
  exact isPositiveLocusCylSubsol_iff.mpr
    ⟨hcont, hdt, hc1, hc2, hle1, fun t x hx _ ↦ hpde t x hx, fun t x hx _ ↦ hbc t x hx⟩

/-- Every entire cylindrical supersolution with `0 ≤ u` satisfies `IsSubUnitLocusCylSupersol`. -/
theorem IsEntireCylSupersol.isSubUnitLocusCylSupersol (hv : IsEntireCylSupersol Ω k f u)
    (hge0 : ∀ t : ℝ, ∀ x ∈ closure (cylDomain Ω), 0 ≤ u t x) :
    IsSubUnitLocusCylSupersol Ω k f u := by
  obtain ⟨hcont, hdt, hc1, hc2, hpde, hbc⟩ := isEntireCylSupersol_iff.mp hv
  exact isSubUnitLocusCylSupersol_iff.mpr
    ⟨hcont, hdt, hc1, hc2, hge0, fun t x hx _ ↦ hpde t x hx, fun t x hx _ ↦ hbc t x hx⟩
end SolutionEmbeddings

section WaveAsymptoticBridges
variable {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} {φ : ℝ → ℝ} {c t₀ z_low z_high : ℝ}
  {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
/-- Backward radiation from `(φ, c)` implies asymptotic domination by `(φ, c)` as `t → -∞`. -/
theorem asymptoticallyDominatedByWave_of_radiatesFromWaveAtBot
    (hu : RadiatesFromWaveAtBot Ω φ c u) : AsymptoticallyDominatedByWave Ω φ c u :=
  asymptoticallyDominatedByWave_iff.mpr fun ε hε ↦
    let ⟨T_ε, hT⟩ := radiatesFromWaveAtBot_iff.mp hu ε hε
    ⟨T_ε, fun t ht x hx ↦ by linarith [(abs_lt.mp (hT t ht x hx)).2]⟩

/-- Backward radiation from `(φ, c)` implies asymptotic dominance of `(φ, c)` as `t → -∞`. -/
theorem asymptoticallyDominatesWave_of_radiatesFromWaveAtBot
    (hu : RadiatesFromWaveAtBot Ω φ c u) : AsymptoticallyDominatesWave Ω φ c u :=
  asymptoticallyDominatesWave_iff.mpr fun ε hε ↦
    let ⟨T_ε, hT⟩ := radiatesFromWaveAtBot_iff.mp hu ε hε
    ⟨T_ε, fun t ht x hx ↦ by linarith [(abs_lt.mp (hT t ht x hx)).1]⟩

/-- Zero-defect wave trapping implies `IsAsymptoticallyTrappedBetweenWaves` with zero defects. -/
theorem isAsymptoticallyTrappedBetweenWaves_zero
    (htrap : IsTrappedBetweenShiftedWaves Ω φ c t₀ z_low z_high u) :
    IsAsymptoticallyTrappedBetweenWaves Ω φ c t₀ z_low z_high (fun _ ↦ 0) (fun _ ↦ 0) u :=
  isAsymptoticallyTrappedBetweenWaves_iff.mpr
    ⟨tendsto_const_nhds, tendsto_const_nhds, fun t ht x hx ↦ by
      obtain ⟨h1, h2⟩ := isTrappedBetweenShiftedWaves_iff.mp htrap t ht x hx
      exact ⟨by linarith, by linarith⟩⟩
end WaveAsymptoticBridges

/-- Uniqueness of the forward asymptotic phase shift `β₁ = β₂` on any nonempty cylinder
(`0 < n`, `Ω.Nonempty`) for a positively invading bistable wave `(φ, c)`. -/
theorem phaseShift_unique_of_convergesToShiftedWaveAtTop (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hne : Ω.Nonempty)
    {f φ : ℝ → ℝ} {c β₁ β₂ : ℝ} (hφ : IsPosInvadingBistableWave f φ c)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hc₁ : ConvergesToShiftedWaveAtTop Ω φ c β₁ u)
    (hc₂ : ConvergesToShiftedWaveAtTop Ω φ c β₂ u) : β₁ = β₂ := by
  by_contra hne_β
  have hsm : StrictMono φ :=
    strictMono_of_deriv_pos (isPosInvadingBistableWave_iff.mp hφ).2.2.2.2.2.1
  let δ : ℝ := |φ 0 - φ (β₂ - β₁)| / 2
  have hδ_pos : 0 < δ := half_pos (abs_pos.mpr (sub_ne_zero.mpr
    (hsm.injective.ne (sub_ne_zero.mpr (Ne.symm hne_β)).symm)))
  obtain ⟨T₁, hT₁⟩ := convergesToShiftedWaveAtTop_iff.mp hc₁ δ hδ_pos
  obtain ⟨T₂, hT₂⟩ := convergesToShiftedWaveAtTop_iff.mp hc₂ δ hδ_pos
  let t : ℝ := max T₁ T₂; obtain ⟨y₀, hy₀⟩ := hne
  let x : EuclideanSpace ℝ (Fin n) := cylCoordInsert y₀ (-c * t - β₁)
  have hx_cl : x ∈ closure (cylDomain Ω) := subset_closure (mem_cylDomain_iff.mpr ⟨hn, by
    rw [cylCrossProj_cylCoordInsert hn]; exact hy₀⟩)
  have hax : axialCoord x = -c * t - β₁ := axialCoord_cylCoordInsert hn y₀ (-c * t - β₁)
  have hd1 := hT₁ t (le_max_left T₁ T₂) x hx_cl; have hd2 := hT₂ t (le_max_right T₁ T₂) x hx_cl
  rw [show axialCoord x + c * t + β₁ = 0 by rw [hax]; ring] at hd1
  rw [show axialCoord x + c * t + β₂ = β₂ - β₁ by rw [hax]; ring] at hd2
  have htri : |φ 0 - φ (β₂ - β₁)| ≤ |u t x - φ 0| + |u t x - φ (β₂ - β₁)| := by
    have h := abs_sub_le (φ 0) (u t x) (φ (β₂ - β₁)); rwa [abs_sub_comm (φ 0) (u t x)] at h
  linarith [show 2 * δ = |φ 0 - φ (β₂ - β₁)| by dsimp [δ]; ring]
end StructuralBridges

end TauCeti.PDE

end
