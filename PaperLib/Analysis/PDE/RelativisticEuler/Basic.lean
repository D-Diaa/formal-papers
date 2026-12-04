module

public import PaperLib.Analysis.CompressibleEuler.RadialEquations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Infsep

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Basic Definitions for the Relativistic Euler Equations

This module develops foundational definitions and algebraic identities for the $3+1$-dimensional
relativistic Euler equations with polytropic equation of state $p(\rho) = \rho^{1+\kappa}$ on
Minkowski spacetime $\mathbb{R}^{1+3}$ with signature $(-,+,+,+)$.

## Main Definitions and Results

* **Minkowski Geometry**: `minkowskiSign`, `minkowskiInner`, `minkowskiNormSq`,
  `IsUnitTimelike`, `lorentzFactorSq`, `lorentzFactor`, and `fourVelocityOfSpatial`, together
  with unit-timelike verification (`fourVelocityOfSpatial_isUnitTimelike`).
* **Polytropic Equation of State**: `polytropicPressure`, `polytropicSoundSpeedSq`,
  `IsSubluminalSoundSpeed`, `SatisfiesDominantEnergy`, `hasDerivAt_polytropicPressure`, and
  `satisfiesDominantEnergy_of_le_one`.
* **Energy-Momentum Tensor and Projected System**: `energyMomentumTensor`, `massResidual`,
  `momentumResidual`, and `energyMomentumDivResidual`, together with the orthogonal projection
  decomposition `energyMomentumDivResidual_eq`, `massResidual_eq_neg_minkowskiInner_div`, and
  `energyMomentumDivResidual_eq_zero_iff`.
* **Classical Solutions and Physical Vacuum**: `fluidDomain`, `HasPhysicalVacuumBoundary`,
  `spacetimePartial`, `IsRelativisticEulerSolution`, and constant-state non-vacuity
  `isRelativisticEulerSolution_const`.
* **Spherical Symmetry and State Variables**: `IsSphericallySymmetricState`,
  `radialLorentzFactor`, `radialMassResidual`, `radialMomentumResidual`, `ditSoundSpeedSq`,
  `ditVelocity`, `densityOfDitSoundSpeedSq`, `velocityOfDit`, and their exact inversion laws.
-/

public section

namespace RelativisticEuler

/-! ### Minkowski Geometry on $\mathbb{R}^{1+3}$ -/

/-- The diagonal entry $\eta_{\mu\mu}$ of the Minkowski metric on $\mathbb{R}^{1+3}$ with
signature $(-,+,+,+)$. -/
def minkowskiSign (μ : Fin 4) : ℝ :=
  if μ = 0 then -1 else 1

/-- Unfolding formula for `minkowskiSign`. -/
theorem minkowskiSign_def (μ : Fin 4) :
    minkowskiSign μ = if μ = 0 then -1 else 1 := by
  rfl

/-- The temporal component of the Minkowski metric signature is `-1`. -/
@[simp]
theorem minkowskiSign_zero : minkowskiSign 0 = -1 := by
  rfl

/-- Every spatial component of the Minkowski metric signature is `1`. -/
@[simp]
theorem minkowskiSign_succ (i : Fin 3) : minkowskiSign i.succ = 1 := by
  rw [minkowskiSign_def, ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succ_ne_zero i)]

/-- Squaring any diagonal entry of the Minkowski metric yields `1`. -/
@[simp]
theorem minkowskiSign_mul_self (μ : Fin 4) :
    minkowskiSign μ * minkowskiSign μ = 1 := by
  refine Fin.cases ?_ ?_ μ <;> simp

/-- The Minkowski bilinear pairing $\eta(u, v) = -u^0 v^0 + \sum_{i=1}^3 u^i v^i$ on
$\mathbb{R}^{1+3}$. -/
def minkowskiInner (u v : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, minkowskiSign μ * u μ * v μ

/-- Unfolding formula for `minkowskiInner`. -/
theorem minkowskiInner_def (u v : Fin 4 → ℝ) :
    minkowskiInner u v = ∑ μ : Fin 4, minkowskiSign μ * u μ * v μ := by
  rfl

/-- The Minkowski bilinear pairing is symmetric. -/
theorem minkowskiInner_symm (u v : Fin 4 → ℝ) :
    minkowskiInner u v = minkowskiInner v u := by
  rw [minkowskiInner_def, minkowskiInner_def]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  ring

/-- Expansion of `minkowskiInner` into temporal and spatial parts. -/
theorem minkowskiInner_eq_sum_succ (u v : Fin 4 → ℝ) :
    minkowskiInner u v = -(u 0 * v 0) + ∑ i : Fin 3, u i.succ * v i.succ := by
  rw [minkowskiInner_def, Fin.sum_univ_succ]
  simp

/-- The Minkowski squared norm $\eta(u, u)$ on $\mathbb{R}^{1+3}$. -/
def minkowskiNormSq (u : Fin 4 → ℝ) : ℝ :=
  minkowskiInner u u

/-- Unfolding formula for `minkowskiNormSq`. -/
theorem minkowskiNormSq_def (u : Fin 4 → ℝ) :
    minkowskiNormSq u = minkowskiInner u u := by
  rfl

/-- Expansion of `minkowskiNormSq` into temporal and spatial parts. -/
theorem minkowskiNormSq_eq_sum_succ (u : Fin 4 → ℝ) :
    minkowskiNormSq u = -(u 0) ^ 2 + ∑ i : Fin 3, (u i.succ) ^ 2 := by
  rw [minkowskiNormSq_def, minkowskiInner_eq_sum_succ]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- A $4$-vector is future-directed unit timelike if $\eta(u, u) = -1$ and $u^0 > 0$. -/
def IsUnitTimelike (u : Fin 4 → ℝ) : Prop :=
  minkowskiNormSq u = -1 ∧ 0 < u 0

/-- Characterization of `IsUnitTimelike`. -/
theorem isUnitTimelike_iff (u : Fin 4 → ℝ) :
    IsUnitTimelike u ↔ minkowskiNormSq u = -1 ∧ 0 < u 0 :=
  Iff.rfl

/-- The squared Lorentz factor $1 + \|v\|^2$ associated with spatial four-velocity components
$v \in \mathbb{R}^3$. -/
noncomputable def lorentzFactorSq (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 + ‖v‖ ^ 2

/-- Unfolding formula for `lorentzFactorSq`. -/
theorem lorentzFactorSq_def (v : EuclideanSpace ℝ (Fin 3)) :
    lorentzFactorSq v = 1 + ‖v‖ ^ 2 := by
  rfl

/-- The squared Lorentz factor is always at least `1`. -/
theorem one_le_lorentzFactorSq (v : EuclideanSpace ℝ (Fin 3)) :
    1 ≤ lorentzFactorSq v := by
  rw [lorentzFactorSq_def]
  nlinarith [sq_nonneg ‖v‖]

/-- The squared Lorentz factor is strictly positive. -/
theorem lorentzFactorSq_pos (v : EuclideanSpace ℝ (Fin 3)) :
    0 < lorentzFactorSq v :=
  lt_of_lt_of_le zero_lt_one (one_le_lorentzFactorSq v)

/-- The Lorentz factor $\sqrt{1 + \|v\|^2}$ associated with spatial four-velocity components
$v \in \mathbb{R}^3$. -/
noncomputable def lorentzFactor (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (1 + ‖v‖ ^ 2)

/-- Unfolding formula for `lorentzFactor`. -/
theorem lorentzFactor_def (v : EuclideanSpace ℝ (Fin 3)) :
    lorentzFactor v = Real.sqrt (1 + ‖v‖ ^ 2) := by
  rfl

/-- The square of `lorentzFactor v` equals `1 + ‖v‖ ^ 2`. -/
theorem lorentzFactor_sq (v : EuclideanSpace ℝ (Fin 3)) :
    (lorentzFactor v) ^ 2 = 1 + ‖v‖ ^ 2 := by
  rw [lorentzFactor_def]
  exact Real.sq_sqrt (by positivity)

/-- The Lorentz factor is always at least `1`. -/
theorem one_le_lorentzFactor (v : EuclideanSpace ℝ (Fin 3)) :
    1 ≤ lorentzFactor v := by
  rw [lorentzFactor_def]
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + ‖v‖ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖v‖])

/-- The Lorentz factor is strictly positive. -/
theorem lorentzFactor_pos (v : EuclideanSpace ℝ (Fin 3)) :
    0 < lorentzFactor v :=
  lt_of_lt_of_le zero_lt_one (one_le_lorentzFactor v)

/-- The future-directed unit timelike $4$-velocity $(\sqrt{1 + \|u\|^2}, u^1, u^2, u^3)$
determined by its spatial components $u \in \mathbb{R}^3$. -/
noncomputable def fourVelocityOfSpatial (u : EuclideanSpace ℝ (Fin 3)) : Fin 4 → ℝ :=
  Fin.cases (lorentzFactor u) (fun i ↦ u.ofLp i)

/-- Unfolding formula for `fourVelocityOfSpatial`. -/
theorem fourVelocityOfSpatial_def (u : EuclideanSpace ℝ (Fin 3)) :
    fourVelocityOfSpatial u = Fin.cases (lorentzFactor u) (fun i ↦ u.ofLp i) := by
  rfl

/-- The temporal component of `fourVelocityOfSpatial u` is `lorentzFactor u`. -/
@[simp]
theorem fourVelocityOfSpatial_zero (u : EuclideanSpace ℝ (Fin 3)) :
    fourVelocityOfSpatial u 0 = lorentzFactor u := by
  rfl

/-- The spatial components of `fourVelocityOfSpatial u` are `u.ofLp i`. -/
@[simp]
theorem fourVelocityOfSpatial_succ (u : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    fourVelocityOfSpatial u i.succ = u.ofLp i := by
  rfl

/-- The $4$-velocity reconstructed from spatial components has Minkowski squared norm `-1`. -/
theorem minkowskiNormSq_fourVelocityOfSpatial (u : EuclideanSpace ℝ (Fin 3)) :
    minkowskiNormSq (fourVelocityOfSpatial u) = -1 := by
  rw [minkowskiNormSq_eq_sum_succ]
  simp only [fourVelocityOfSpatial_zero, fourVelocityOfSpatial_succ]
  rw [lorentzFactor_sq]
  have hnorm : ∑ i : Fin 3, (u.ofLp i) ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  ring

/-- The $4$-velocity reconstructed from spatial components is future-directed unit timelike. -/
theorem fourVelocityOfSpatial_isUnitTimelike (u : EuclideanSpace ℝ (Fin 3)) :
    IsUnitTimelike (fourVelocityOfSpatial u) := by
  rw [isUnitTimelike_iff]
  exact ⟨minkowskiNormSq_fourVelocityOfSpatial u, lorentzFactor_pos u⟩

/-! ### Polytropic Equation of State and Sound Speed -/

/-- The barotropic polytropic pressure law $p(\rho) = \rho^{1 + \kappa}$. -/
noncomputable def polytropicPressure (κ ρ : ℝ) : ℝ :=
  ρ ^ (1 + κ)

/-- Unfolding formula for `polytropicPressure`. -/
theorem polytropicPressure_def (κ ρ : ℝ) :
    polytropicPressure κ ρ = ρ ^ (1 + κ) := by
  rfl

/-- The polytropic pressure is nonnegative for nonnegative density. -/
theorem polytropicPressure_nonneg {κ ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ polytropicPressure κ ρ := by
  rw [polytropicPressure_def]
  exact Real.rpow_nonneg hρ (1 + κ)

/-- The polytropic pressure is strictly positive for strictly positive density. -/
theorem polytropicPressure_pos {κ ρ : ℝ} (hρ : 0 < ρ) :
    0 < polytropicPressure κ ρ := by
  rw [polytropicPressure_def]
  exact Real.rpow_pos_of_pos hρ (1 + κ)

/-- The squared sound speed $c_s^2(\rho) = p'(\rho) = (1 + \kappa) \rho^\kappa$ for the
polytropic pressure law $p(\rho) = \rho^{1 + \kappa}$. -/
noncomputable def polytropicSoundSpeedSq (κ ρ : ℝ) : ℝ :=
  (1 + κ) * ρ ^ κ

/-- Unfolding formula for `polytropicSoundSpeedSq`. -/
theorem polytropicSoundSpeedSq_def (κ ρ : ℝ) :
    polytropicSoundSpeedSq κ ρ = (1 + κ) * ρ ^ κ := by
  rfl

/-- The squared sound speed is nonnegative when `-1 ≤ κ` and `0 ≤ ρ`. -/
theorem polytropicSoundSpeedSq_nonneg {κ ρ : ℝ} (hκ : -1 ≤ κ) (hρ : 0 ≤ ρ) :
    0 ≤ polytropicSoundSpeedSq κ ρ := by
  rw [polytropicSoundSpeedSq_def]
  exact mul_nonneg (by linarith) (Real.rpow_nonneg hρ κ)

/-- The squared sound speed is strictly positive when `-1 < κ` and `0 < ρ`. -/
theorem polytropicSoundSpeedSq_pos {κ ρ : ℝ} (hκ : -1 < κ) (hρ : 0 < ρ) :
    0 < polytropicSoundSpeedSq κ ρ := by
  rw [polytropicSoundSpeedSq_def]
  exact mul_pos (by linarith) (Real.rpow_pos_of_pos hρ κ)

/-- For strictly positive density, the derivative of `polytropicPressure κ` with respect to
density equals `polytropicSoundSpeedSq κ ρ`. -/
theorem hasDerivAt_polytropicPressure {κ ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (polytropicPressure κ) (polytropicSoundSpeedSq κ ρ) ρ := by
  have hfn : polytropicPressure κ = fun r : ℝ ↦ r ^ (1 + κ) := by
    funext r
    exact polytropicPressure_def κ r
  rw [hfn, polytropicSoundSpeedSq_def]
  have hd := Real.hasDerivAt_rpow_const (p := 1 + κ) (Or.inl hρ.ne')
  simpa [add_sub_cancel_left] using hd

/-- Subluminality of the polytropic sound speed: $\kappa > 0$, $\rho \ge 0$, and
$0 \le c_s^2(\rho) < 1$. -/
def IsSubluminalSoundSpeed (κ ρ : ℝ) : Prop :=
  0 < κ ∧ 0 ≤ ρ ∧ 0 ≤ polytropicSoundSpeedSq κ ρ ∧ polytropicSoundSpeedSq κ ρ < 1

/-- Characterization of `IsSubluminalSoundSpeed`. -/
theorem isSubluminalSoundSpeed_iff (κ ρ : ℝ) :
    IsSubluminalSoundSpeed κ ρ ↔
      0 < κ ∧ 0 ≤ ρ ∧ 0 ≤ polytropicSoundSpeedSq κ ρ ∧ polytropicSoundSpeedSq κ ρ < 1 :=
  Iff.rfl

/-- The dominant energy condition for a barotropic polytropic fluid: $0 \le p(\rho) \le \rho$
with $0 \le \rho$. -/
def SatisfiesDominantEnergy (κ ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ polytropicPressure κ ρ ≤ ρ

/-- Characterization of `SatisfiesDominantEnergy`. -/
theorem satisfiesDominantEnergy_iff (κ ρ : ℝ) :
    SatisfiesDominantEnergy κ ρ ↔ 0 ≤ ρ ∧ polytropicPressure κ ρ ≤ ρ :=
  Iff.rfl

/-- Every polytropic fluid state with `0 ≤ ρ ≤ 1` and `0 < κ` satisfies the dominant energy
condition. -/
theorem satisfiesDominantEnergy_of_le_one {κ ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hκ : 0 < κ) :
    SatisfiesDominantEnergy κ ρ := by
  rw [satisfiesDominantEnergy_iff, polytropicPressure_def]
  refine ⟨hρ0, ?_⟩
  rcases eq_or_lt_of_le hρ0 with rfl | hρpos
  · rw [Real.zero_rpow (by linarith)]
  · calc
      ρ ^ (1 + κ) = ρ ^ (1 : ℝ) * ρ ^ κ := Real.rpow_add hρpos 1 κ
      _ = ρ * ρ ^ κ := by rw [Real.rpow_one]
      _ ≤ ρ * 1 := by
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_one hρ0 hρ1 hκ.le) hρ0
      _ = ρ := mul_one ρ

/-! ### Energy-Momentum Tensor and Projected Relativistic Euler System -/

/-- The perfect-fluid energy-momentum tensor
$T^{\alpha\beta} = (p + \rho) u^\alpha u^\beta + p \eta^{\alpha\beta}$. -/
noncomputable def energyMomentumTensor (κ ρ : ℝ) (u : Fin 4 → ℝ) (α β : Fin 4) : ℝ :=
  (polytropicPressure κ ρ + ρ) * u α * u β +
    polytropicPressure κ ρ * (if α = β then minkowskiSign α else 0)

/-- Unfolding formula for `energyMomentumTensor`. -/
theorem energyMomentumTensor_def (κ ρ : ℝ) (u : Fin 4 → ℝ) (α β : Fin 4) :
    energyMomentumTensor κ ρ u α β =
      (polytropicPressure κ ρ + ρ) * u α * u β +
        polytropicPressure κ ρ * (if α = β then minkowskiSign α else 0) := by
  rfl

/-- The perfect-fluid energy-momentum tensor is symmetric in its spacetime indices. -/
theorem energyMomentumTensor_symm (κ ρ : ℝ) (u : Fin 4 → ℝ) (α β : Fin 4) :
    energyMomentumTensor κ ρ u α β = energyMomentumTensor κ ρ u β α := by
  rw [energyMomentumTensor_def, energyMomentumTensor_def]
  by_cases h : α = β
  · subst h
    ring
  · have h' : β ≠ α := Ne.symm h
    rw [ite_eq_right_iff.mpr fun h1 ↦ absurd h1 h,
      ite_eq_right_iff.mpr fun h2 ↦ absurd h2 h']
    ring

/-- The mass-energy conservation residual
$u^\mu \partial_\mu \rho + (p + \rho) \partial_\mu u^\mu$ obtained by contracting
$\partial_\mu T^{\mu\alpha}$ with $-u_\alpha$. -/
noncomputable def massResidual (κ ρ : ℝ) (u : Fin 4 → ℝ)
    (dρ : Fin 4 → ℝ) (du : Fin 4 → Fin 4 → ℝ) : ℝ :=
  (∑ μ : Fin 4, u μ * dρ μ) + (polytropicPressure κ ρ + ρ) * (∑ μ : Fin 4, du μ μ)

/-- Unfolding formula for `massResidual`. -/
theorem massResidual_def (κ ρ : ℝ) (u : Fin 4 → ℝ)
    (dρ : Fin 4 → ℝ) (du : Fin 4 → Fin 4 → ℝ) :
    massResidual κ ρ u dρ du =
      (∑ μ : Fin 4, u μ * dρ μ) + (polytropicPressure κ ρ + ρ) * (∑ μ : Fin 4, du μ μ) := by
  rfl

/-- The projected momentum residual
$(\rho + p) u^\mu \partial_\mu u^\alpha + (\eta^{\mu\alpha} + u^\mu u^\alpha) \partial_\mu p$.
-/
noncomputable def momentumResidual (κ ρ : ℝ) (u : Fin 4 → ℝ)
    (dp : Fin 4 → ℝ) (du : Fin 4 → Fin 4 → ℝ) (α : Fin 4) : ℝ :=
  (ρ + polytropicPressure κ ρ) * (∑ μ : Fin 4, u μ * du μ α) +
    ∑ μ : Fin 4, ((if μ = α then minkowskiSign α else 0) + u μ * u α) * dp μ

/-- Unfolding formula for `momentumResidual`. -/
theorem momentumResidual_def (κ ρ : ℝ) (u : Fin 4 → ℝ)
    (dp : Fin 4 → ℝ) (du : Fin 4 → Fin 4 → ℝ) (α : Fin 4) :
    momentumResidual κ ρ u dp du α =
      (ρ + polytropicPressure κ ρ) * (∑ μ : Fin 4, u μ * du μ α) +
        ∑ μ : Fin 4, ((if μ = α then minkowskiSign α else 0) + u μ * u α) * dp μ := by
  rfl

/-- The divergence residual $\partial_\mu T^{\mu\alpha}$ expanded in terms of first spacetime
derivatives `dρ`, `dp`, and `du`. -/
noncomputable def energyMomentumDivResidual (κ ρ : ℝ) (u : Fin 4 → ℝ)
    (dρ dp : Fin 4 → ℝ) (du : Fin 4 → Fin 4 → ℝ) (α : Fin 4) : ℝ :=
  (∑ μ : Fin 4, (dp μ + dρ μ) * u μ) * u α +
    (polytropicPressure κ ρ + ρ) *
      ((∑ μ : Fin 4, du μ μ) * u α + ∑ μ : Fin 4, u μ * du μ α) +
    minkowskiSign α * dp α

/-- Unfolding formula for `energyMomentumDivResidual`. -/
theorem energyMomentumDivResidual_def (κ ρ : ℝ) (u : Fin 4 → ℝ)
    (dρ dp : Fin 4 → ℝ) (du : Fin 4 → Fin 4 → ℝ) (α : Fin 4) :
    energyMomentumDivResidual κ ρ u dρ dp du α =
      (∑ μ : Fin 4, (dp μ + dρ μ) * u μ) * u α +
        (polytropicPressure κ ρ + ρ) *
          ((∑ μ : Fin 4, du μ μ) * u α + ∑ μ : Fin 4, u μ * du μ α) +
        minkowskiSign α * dp α := by
  rfl

/-- Exact algebraic decomposition of the energy-momentum divergence into the mass residual along
`u` and the projected momentum residual. -/
theorem energyMomentumDivResidual_eq (κ ρ : ℝ) (u : Fin 4 → ℝ)
    (dρ dp : Fin 4 → ℝ) (du : Fin 4 → Fin 4 → ℝ) (α : Fin 4) :
    energyMomentumDivResidual κ ρ u dρ dp du α =
      u α * massResidual κ ρ u dρ du + momentumResidual κ ρ u dp du α := by
  rw [energyMomentumDivResidual_def, massResidual_def, momentumResidual_def]
  have hdp :
      ∑ μ : Fin 4, ((if μ = α then minkowskiSign α else 0) + u μ * u α) * dp μ =
        minkowskiSign α * dp α + (∑ μ : Fin 4, dp μ * u μ) * u α := by
    have hsplit :
        ∀ μ : Fin 4,
          ((if μ = α then minkowskiSign α else 0) + u μ * u α) * dp μ =
            (if μ = α then minkowskiSign α * dp α else 0) + (dp μ * u μ) * u α := by
      intro μ
      split_ifs with h
      · subst h
        ring
      · ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ α,
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ α) h, ← Finset.sum_mul]
  have hsum :
      (∑ μ : Fin 4, (dp μ + dρ μ) * u μ) * u α =
        (∑ μ : Fin 4, dp μ * u μ) * u α + u α * ∑ μ : Fin 4, u μ * dρ μ := by
    have hadd : ∀ μ : Fin 4, (dp μ + dρ μ) * u μ = dp μ * u μ + u μ * dρ μ := fun μ ↦ by ring
    simp_rw [hadd]
    rw [Finset.sum_add_distrib]
    ring
  rw [hdp, hsum]
  ring

/-- The projected momentum residual is Minkowski-orthogonal to any unit timelike velocity whose
derivatives are orthogonal to `u`. -/
theorem minkowskiInner_momentumResidual_eq_zero {κ ρ : ℝ} {u : Fin 4 → ℝ}
    {dp : Fin 4 → ℝ} {du : Fin 4 → Fin 4 → ℝ}
    (hu : minkowskiNormSq u = -1)
    (hdu : ∀ μ : Fin 4, ∑ α : Fin 4, minkowskiSign α * u α * du μ α = 0) :
    minkowskiInner u (momentumResidual κ ρ u dp du) = 0 := by
  rw [minkowskiInner_def]
  simp_rw [momentumResidual_def, mul_add]
  rw [Finset.sum_add_distrib]
  have hterm1 :
      ∑ α : Fin 4,
          minkowskiSign α * u α *
            ((ρ + polytropicPressure κ ρ) * ∑ μ : Fin 4, u μ * du μ α) = 0 := by
    have hswap :
        ∑ α : Fin 4,
            minkowskiSign α * u α *
              ((ρ + polytropicPressure κ ρ) * ∑ μ : Fin 4, u μ * du μ α) =
          (ρ + polytropicPressure κ ρ) *
            ∑ α : Fin 4, ∑ μ : Fin 4, u μ * (minkowskiSign α * u α * du μ α) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      ring
    rw [hswap, Finset.sum_comm]
    have hzero :
        ∑ μ : Fin 4, ∑ α : Fin 4, u μ * (minkowskiSign α * u α * du μ α) = 0 := by
      refine Finset.sum_eq_zero fun μ _ ↦ ?_
      rw [← Finset.mul_sum, hdu μ, mul_zero]
    rw [hzero, mul_zero]
  have hterm2 :
      ∑ α : Fin 4,
          minkowskiSign α * u α *
            ∑ μ : Fin 4, ((if μ = α then minkowskiSign α else 0) + u μ * u α) * dp μ = 0 := by
    have hswap :
        ∑ α : Fin 4,
            minkowskiSign α * u α *
              ∑ μ : Fin 4, ((if μ = α then minkowskiSign α else 0) + u μ * u α) * dp μ =
          ∑ μ : Fin 4, dp μ *
            ∑ α : Fin 4,
              minkowskiSign α * u α *
                ((if μ = α then minkowskiSign α else 0) + u μ * u α) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      ring
    rw [hswap]
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    have hinner :
        ∀ α : Fin 4,
          minkowskiSign α * u α *
              ((if μ = α then minkowskiSign α else 0) + u μ * u α) =
            (if α = μ then minkowskiSign μ * minkowskiSign μ * u μ else 0) +
              u μ * (minkowskiSign α * u α * u α) := by
      intro α
      by_cases h : α = μ
      · subst h
        simp only [↓reduceIte]
        ring
      · have h' : μ ≠ α := Ne.symm h
        rw [ite_eq_right_iff.mpr fun h1 ↦ absurd h1 h',
          ite_eq_right_iff.mpr fun h2 ↦ absurd h2 h]
        ring
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ μ,
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ μ) h,
      minkowskiSign_mul_self, ← Finset.mul_sum]
    have hnorm : ∑ α : Fin 4, minkowskiSign α * u α * u α = -1 := by
      simpa [minkowskiNormSq_def, minkowskiInner_def] using hu
    rw [hnorm]
    ring
  rw [hterm1, hterm2, add_zero]

/-- Contracting the energy-momentum divergence with `-u` recovers the mass residual when
`minkowskiNormSq u = -1` and `du` is Minkowski-orthogonal to `u`. -/
theorem massResidual_eq_neg_minkowskiInner_div {κ ρ : ℝ} {u : Fin 4 → ℝ}
    {dρ dp : Fin 4 → ℝ} {du : Fin 4 → Fin 4 → ℝ}
    (hu : minkowskiNormSq u = -1)
    (hdu : ∀ μ : Fin 4, ∑ α : Fin 4, minkowskiSign α * u α * du μ α = 0) :
    -minkowskiInner u (energyMomentumDivResidual κ ρ u dρ dp du) =
      massResidual κ ρ u dρ du := by
  have hlin :
      minkowskiInner u (energyMomentumDivResidual κ ρ u dρ dp du) =
        minkowskiNormSq u * massResidual κ ρ u dρ du +
          minkowskiInner u (momentumResidual κ ρ u dp du) := by
    rw [minkowskiInner_def, minkowskiNormSq_def, minkowskiInner_def, minkowskiInner_def]
    simp_rw [energyMomentumDivResidual_eq, mul_add]
    rw [Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    ring
  rw [hlin, hu, minkowskiInner_momentumResidual_eq_zero hu hdu]
  ring

/-- Vanishing of the divergence $\partial_\mu T^{\mu\alpha} = 0$ is equivalent to the projected
relativistic Euler mass and momentum equations under the unit-timelike normalization and its
differentiated orthogonality constraint. -/
theorem energyMomentumDivResidual_eq_zero_iff {κ ρ : ℝ} {u : Fin 4 → ℝ}
    {dρ dp : Fin 4 → ℝ} {du : Fin 4 → Fin 4 → ℝ}
    (hu : minkowskiNormSq u = -1)
    (hdu : ∀ μ : Fin 4, ∑ α : Fin 4, minkowskiSign α * u α * du μ α = 0) :
    (∀ α : Fin 4, energyMomentumDivResidual κ ρ u dρ dp du α = 0) ↔
      massResidual κ ρ u dρ du = 0 ∧
        ∀ α : Fin 4, momentumResidual κ ρ u dp du α = 0 := by
  constructor
  · intro hdiv
    have hinner : minkowskiInner u (energyMomentumDivResidual κ ρ u dρ dp du) = 0 := by
      rw [minkowskiInner_def]
      simp [hdiv]
    have hmass : massResidual κ ρ u dρ du = 0 := by
      rw [← massResidual_eq_neg_minkowskiInner_div hu hdu, hinner, neg_zero]
    refine ⟨hmass, fun α ↦ ?_⟩
    have hα := hdiv α
    rw [energyMomentumDivResidual_eq, hmass, mul_zero, zero_add] at hα
    exact hα
  · rintro ⟨hmass, hmom⟩ α
    rw [energyMomentumDivResidual_eq, hmass, hmom α, mul_zero, add_zero]

/-! ### Classical Solutions, Moving Vacuum Domain, and Physical Vacuum Boundary -/

/-- The instantaneous fluid support $\Omega(t) = \{x \in \mathbb{R}^3 \mid \rho(t, x) > 0\}$. -/
def fluidDomain (ρ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | 0 < ρ t x}

/-- Unfolding formula for `fluidDomain`. -/
theorem fluidDomain_def (ρ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ) :
    fluidDomain ρ t = {x | 0 < ρ t x} := by
  rfl

/-- Membership characterization for `fluidDomain`. -/
@[simp]
theorem mem_fluidDomain_iff (ρ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ fluidDomain ρ t ↔ 0 < ρ t x :=
  Iff.rfl

/-- The physical vacuum boundary condition at time `t`: $\kappa > 0$, the moving fluid domain
$\Omega(t)$ and its boundary $\partial \Omega(t)$ are nonempty, density vanishes on
$\partial \Omega(t)$, and the squared sound speed $c_s^2(\rho(t, x))$ is comparable to the
distance to $\partial \Omega(t)$ throughout $\Omega(t)$. -/
def HasPhysicalVacuumBoundary (κ : ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ) : Prop :=
  0 < κ ∧
    (fluidDomain ρ t).Nonempty ∧
    (frontier (fluidDomain ρ t)).Nonempty ∧
    (∀ x ∈ frontier (fluidDomain ρ t), ρ t x = 0) ∧
    ∃ C > 0, ∀ x ∈ fluidDomain ρ t,
      C⁻¹ * Metric.infDist x (frontier (fluidDomain ρ t)) ≤ polytropicSoundSpeedSq κ (ρ t x) ∧
        polytropicSoundSpeedSq κ (ρ t x) ≤ C * Metric.infDist x (frontier (fluidDomain ρ t))

/-- Characterization of `HasPhysicalVacuumBoundary`. -/
theorem hasPhysicalVacuumBoundary_iff (κ : ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ) :
    HasPhysicalVacuumBoundary κ ρ t ↔
      0 < κ ∧
        (fluidDomain ρ t).Nonempty ∧
        (frontier (fluidDomain ρ t)).Nonempty ∧
        (∀ x ∈ frontier (fluidDomain ρ t), ρ t x = 0) ∧
        ∃ C > 0, ∀ x ∈ fluidDomain ρ t,
          C⁻¹ * Metric.infDist x (frontier (fluidDomain ρ t)) ≤
              polytropicSoundSpeedSq κ (ρ t x) ∧
            polytropicSoundSpeedSq κ (ρ t x) ≤
              C * Metric.infDist x (frontier (fluidDomain ρ t)) :=
  Iff.rfl

/-- First spacetime partial derivatives $\partial_\mu f(t, x)$ for a scalar field on
$\mathbb{R} \times \mathbb{R}^3$. -/
noncomputable def spacetimePartial (f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (μ : Fin 4) : ℝ :=
  Fin.cases (deriv (fun s ↦ f s x) t)
    (fun i ↦ fderiv ℝ (f t) x (EuclideanSpace.single i 1)) μ

/-- Unfolding formula for `spacetimePartial`. -/
theorem spacetimePartial_def (f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (μ : Fin 4) :
    spacetimePartial f t x μ =
      Fin.cases (deriv (fun s ↦ f s x) t)
        (fun i ↦ fderiv ℝ (f t) x (EuclideanSpace.single i 1)) μ := by
  rfl

/-- The temporal component of `spacetimePartial` is the time derivative. -/
@[simp]
theorem spacetimePartial_zero (f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    spacetimePartial f t x 0 = deriv (fun s ↦ f s x) t := by
  rfl

/-- Each spatial component of `spacetimePartial` is the corresponding coordinate partial
derivative. -/
@[simp]
theorem spacetimePartial_succ (f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    spacetimePartial f t x i.succ = fderiv ℝ (f t) x (EuclideanSpace.single i 1) := by
  rfl

/-- All spacetime partial derivatives of a constant scalar field vanish. -/
theorem spacetimePartial_const (c t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (μ : Fin 4) :
    spacetimePartial (fun _ _ ↦ c) t x μ = 0 := by
  refine Fin.cases ?_ ?_ μ
  · simp [deriv_const]
  · intro i
    simp

/-- A pair `(ρ, u)` is a classical solution of the projected polytropic relativistic Euler
system on a time set `I` if at every spacetime point `(t, x)` with `t ∈ I` and
`x ∈ fluidDomain ρ t`, both `ρ` and `u` are differentiable in time and space and the mass and
momentum residuals vanish. -/
def IsRelativisticEulerSolution (κ : ℝ) (I : Set ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ t ∈ I, ∀ x ∈ fluidDomain ρ t,
    DifferentiableAt ℝ (fun s ↦ ρ s x) t ∧
      DifferentiableAt ℝ (ρ t) x ∧
      DifferentiableAt ℝ (fun s ↦ u s x) t ∧
      DifferentiableAt ℝ (u t) x ∧
      massResidual κ (ρ t x) (fourVelocityOfSpatial (u t x))
          (spacetimePartial ρ t x)
          (fun μ α ↦ spacetimePartial (fun s y ↦ fourVelocityOfSpatial (u s y) α) t x μ) = 0 ∧
        ∀ α : Fin 4,
          momentumResidual κ (ρ t x) (fourVelocityOfSpatial (u t x))
            (spacetimePartial (fun s y ↦ polytropicPressure κ (ρ s y)) t x)
            (fun μ β ↦ spacetimePartial (fun s y ↦ fourVelocityOfSpatial (u s y) β) t x μ) α = 0

/-- Characterization of `IsRelativisticEulerSolution`. -/
theorem isRelativisticEulerSolution_iff (κ : ℝ) (I : Set ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsRelativisticEulerSolution κ I ρ u ↔
      ∀ t ∈ I, ∀ x ∈ fluidDomain ρ t,
        DifferentiableAt ℝ (fun s ↦ ρ s x) t ∧
          DifferentiableAt ℝ (ρ t) x ∧
          DifferentiableAt ℝ (fun s ↦ u s x) t ∧
          DifferentiableAt ℝ (u t) x ∧
          massResidual κ (ρ t x) (fourVelocityOfSpatial (u t x))
              (spacetimePartial ρ t x)
              (fun μ α ↦ spacetimePartial (fun s y ↦ fourVelocityOfSpatial (u s y) α) t x μ) = 0 ∧
            ∀ α : Fin 4,
              momentumResidual κ (ρ t x) (fourVelocityOfSpatial (u t x))
                (spacetimePartial (fun s y ↦ polytropicPressure κ (ρ s y)) t x)
                (fun μ β ↦ spacetimePartial (fun s y ↦ fourVelocityOfSpatial (u s y) β) t x μ)
                α = 0 :=
  Iff.rfl

/-- Every spatially and temporally constant state `(ρ₀, u₀)` is a classical solution of the
relativistic Euler equations on any time set `I`. -/
theorem isRelativisticEulerSolution_const (κ : ℝ) (I : Set ℝ)
    (ρ₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin 3)) :
    IsRelativisticEulerSolution κ I (fun _ _ ↦ ρ₀) (fun _ _ ↦ u₀) := by
  rw [isRelativisticEulerSolution_iff]
  intro t _ x _
  refine ⟨differentiableAt_const ρ₀, differentiableAt_const ρ₀,
    differentiableAt_const u₀, differentiableAt_const u₀, ?_, fun α ↦ ?_⟩
  · rw [massResidual_def]
    simp [spacetimePartial_const]
  · rw [momentumResidual_def]
    simp [spacetimePartial_const]

/-! ### Spherical Symmetry and Disconzi–Ifrim–Tataru State Variables -/

/-- A spatial fluid state `(ρ, u)` on $\mathbb{R}^3$ is spherically symmetric if `ρ` is a radial
scalar field and `u` is a radial vector field. -/
def IsSphericallySymmetricState (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ ρRad vRad : ℝ → ℝ,
    ρ = PaperLib.CompressibleEuler.radialScalarField ρRad ∧
      u = PaperLib.CompressibleEuler.radialVectorField vRad

/-- Characterization of `IsSphericallySymmetricState`. -/
theorem isSphericallySymmetricState_iff (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsSphericallySymmetricState ρ u ↔
      ∃ ρRad vRad : ℝ → ℝ,
        ρ = PaperLib.CompressibleEuler.radialScalarField ρRad ∧
          u = PaperLib.CompressibleEuler.radialVectorField vRad :=
  Iff.rfl

/-- The radial Lorentz factor $\sqrt{1 + v^2}$ for a scalar radial velocity component `v`. -/
noncomputable def radialLorentzFactor (v : ℝ) : ℝ :=
  Real.sqrt (1 + v ^ 2)

/-- Unfolding formula for `radialLorentzFactor`. -/
theorem radialLorentzFactor_def (v : ℝ) :
    radialLorentzFactor v = Real.sqrt (1 + v ^ 2) := by
  rfl

/-- The square of `radialLorentzFactor v` equals `1 + v ^ 2`. -/
theorem radialLorentzFactor_sq (v : ℝ) :
    (radialLorentzFactor v) ^ 2 = 1 + v ^ 2 := by
  rw [radialLorentzFactor_def]
  exact Real.sq_sqrt (by positivity)

/-- The radial Lorentz factor is always at least `1`. -/
theorem one_le_radialLorentzFactor (v : ℝ) :
    1 ≤ radialLorentzFactor v := by
  rw [radialLorentzFactor_def]
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + v ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg v])

/-- The radial Lorentz factor is strictly positive. -/
theorem radialLorentzFactor_pos (v : ℝ) :
    0 < radialLorentzFactor v :=
  lt_of_lt_of_le zero_lt_one (one_le_radialLorentzFactor v)

/-- Away from the origin, the $3$-dimensional Lorentz factor of a radial vector field equals
the radial Lorentz factor of its scalar profile. -/
theorem lorentzFactor_radialVectorField {vRad : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    lorentzFactor (PaperLib.CompressibleEuler.radialVectorField vRad x) =
      radialLorentzFactor (vRad ‖x‖) := by
  rw [lorentzFactor_def, radialLorentzFactor_def,
    PaperLib.CompressibleEuler.radialVectorField_def,
    norm_smul, PaperLib.CompressibleEuler.norm_radialUnitDir hx,
    mul_one, Real.norm_eq_abs, sq_abs]

/-- The spherically symmetric $3$-dimensional relativistic Euler mass residual at radius `r`,
density `ρ`, radial velocity `v`, and partial derivatives `ρt`, `ρr`, `vt`, `vr`. -/
noncomputable def radialMassResidual (κ r ρ v ρt ρr vt vr : ℝ) : ℝ :=
  radialLorentzFactor v * ρt +
    (v * ρr + ρ * (vr + 2 / r * v)) +
    (polytropicPressure κ ρ + ρ) * (v / radialLorentzFactor v * vt) +
    polytropicPressure κ ρ * (vr + 2 / r * v)

/-- Unfolding formula for `radialMassResidual`. -/
theorem radialMassResidual_def (κ r ρ v ρt ρr vt vr : ℝ) :
    radialMassResidual κ r ρ v ρt ρr vt vr =
      radialLorentzFactor v * ρt +
        (v * ρr + ρ * (vr + 2 / r * v)) +
        (polytropicPressure κ ρ + ρ) * (v / radialLorentzFactor v * vt) +
        polytropicPressure κ ρ * (vr + 2 / r * v) := by
  rfl

/-- The spherically symmetric $3$-dimensional relativistic Euler radial momentum residual at
density `ρ`, radial velocity `v`, and partial derivatives `ρt`, `ρr`, `vt`, `vr`. -/
noncomputable def radialMomentumResidual (κ ρ v ρt ρr vt vr : ℝ) : ℝ :=
  (ρ + polytropicPressure κ ρ) * (radialLorentzFactor v * vt + v * vr) +
    (1 + v ^ 2) * (polytropicSoundSpeedSq κ ρ * ρr) +
    v * radialLorentzFactor v * (polytropicSoundSpeedSq κ ρ * ρt)

/-- Unfolding formula for `radialMomentumResidual`. -/
theorem radialMomentumResidual_def (κ ρ v ρt ρr vt vr : ℝ) :
    radialMomentumResidual κ ρ v ρt ρr vt vr =
      (ρ + polytropicPressure κ ρ) * (radialLorentzFactor v * vt + v * vr) +
        (1 + v ^ 2) * (polytropicSoundSpeedSq κ ρ * ρr) +
        v * radialLorentzFactor v * (polytropicSoundSpeedSq κ ρ * ρt) := by
  rfl

/-- The rescaled squared sound-speed variable $\mathsf{r} = \frac{\kappa + 1}{\kappa} \rho^\kappa$
in the Disconzi–Ifrim–Tataru formulation. -/
noncomputable def ditSoundSpeedSq (κ ρ : ℝ) : ℝ :=
  ((κ + 1) / κ) * ρ ^ κ

/-- Unfolding formula for `ditSoundSpeedSq`. -/
theorem ditSoundSpeedSq_def (κ ρ : ℝ) :
    ditSoundSpeedSq κ ρ = ((κ + 1) / κ) * ρ ^ κ := by
  rfl

/-- The rescaled velocity variable $\mathsf{v} = (1 + \rho^\kappa)^{1 + 1/\kappa} u$ in the
Disconzi–Ifrim–Tataru formulation. -/
noncomputable def ditVelocity (κ ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 + ρ ^ κ) ^ (1 + 1 / κ) • u

/-- Unfolding formula for `ditVelocity`. -/
theorem ditVelocity_def (κ ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    ditVelocity κ ρ u = (1 + ρ ^ κ) ^ (1 + 1 / κ) • u := by
  rfl

/-- Recovery of the density $\rho = (\frac{\kappa}{\kappa + 1} \mathsf{r})^{1/\kappa}$ from the
Disconzi–Ifrim–Tataru sound-speed variable $\mathsf{r}$. -/
noncomputable def densityOfDitSoundSpeedSq (κ r : ℝ) : ℝ :=
  ((κ / (κ + 1)) * r) ^ (1 / κ)

/-- Unfolding formula for `densityOfDitSoundSpeedSq`. -/
theorem densityOfDitSoundSpeedSq_def (κ r : ℝ) :
    densityOfDitSoundSpeedSq κ r = ((κ / (κ + 1)) * r) ^ (1 / κ) := by
  rfl

/-- Recovery of the spatial velocity
$u = (1 + \frac{\kappa}{\kappa + 1} \mathsf{r})^{-(1 + 1/\kappa)} \mathsf{v}$ from the
Disconzi–Ifrim–Tataru state variables $(\mathsf{r}, \mathsf{v})$. -/
noncomputable def velocityOfDit (κ r : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 + (κ / (κ + 1)) * r) ^ (-(1 + 1 / κ)) • v

/-- Unfolding formula for `velocityOfDit`. -/
theorem velocityOfDit_def (κ r : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    velocityOfDit κ r v = (1 + (κ / (κ + 1)) * r) ^ (-(1 + 1 / κ)) • v := by
  rfl

/-- For `0 < κ` and `0 ≤ ρ`, the rescaled sound-speed variable `ditSoundSpeedSq κ ρ` is strictly
positive if and only if `0 < ρ`. -/
theorem ditSoundSpeedSq_pos_iff {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 ≤ ρ) :
    0 < ditSoundSpeedSq κ ρ ↔ 0 < ρ := by
  rw [ditSoundSpeedSq_def]
  have hc : 0 < (κ + 1) / κ := div_pos (by linarith) hκ
  constructor
  · intro hpos
    rcases eq_or_lt_of_le hρ with rfl | hρpos
    · rw [Real.zero_rpow hκ.ne', mul_zero] at hpos
      exact False.elim (lt_irrefl 0 hpos)
    · exact hρpos
  · intro hρpos
    exact mul_pos hc (Real.rpow_pos_of_pos hρpos κ)

/-- Exact left inverse of `ditSoundSpeedSq` on nonnegative densities for `0 < κ`. -/
theorem densityOfDitSoundSpeedSq_ditSoundSpeedSq {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 ≤ ρ) :
    densityOfDitSoundSpeedSq κ (ditSoundSpeedSq κ ρ) = ρ := by
  rw [densityOfDitSoundSpeedSq_def, ditSoundSpeedSq_def]
  have hcancel : (κ / (κ + 1)) * (((κ + 1) / κ) * ρ ^ κ) = ρ ^ κ := by
    have hκ0 : κ ≠ 0 := hκ.ne'
    have hκ1 : κ + 1 ≠ 0 := by linarith
    field_simp [hκ0, hκ1]
  rw [hcancel, ← Real.rpow_mul hρ, mul_one_div_cancel hκ.ne', Real.rpow_one]

/-- Exact right inverse of `ditSoundSpeedSq` on nonnegative rescaled sound speeds for `0 < κ`. -/
theorem ditSoundSpeedSq_densityOfDitSoundSpeedSq {κ r : ℝ} (hκ : 0 < κ) (hr : 0 ≤ r) :
    ditSoundSpeedSq κ (densityOfDitSoundSpeedSq κ r) = r := by
  rw [ditSoundSpeedSq_def, densityOfDitSoundSpeedSq_def]
  have hnonneg : 0 ≤ (κ / (κ + 1)) * r :=
    mul_nonneg (div_nonneg hκ.le (by linarith)) hr
  rw [← Real.rpow_mul hnonneg, one_div_mul_cancel hκ.ne', Real.rpow_one]
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hκ1 : κ + 1 ≠ 0 := by linarith
  field_simp [hκ0, hκ1]

/-- Exact left inverse of `ditVelocity` on nonnegative densities for `0 < κ`. -/
theorem velocityOfDit_ditVelocity {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 ≤ ρ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    velocityOfDit κ (ditSoundSpeedSq κ ρ) (ditVelocity κ ρ u) = u := by
  rw [velocityOfDit_def, ditVelocity_def, ditSoundSpeedSq_def, smul_smul]
  have hcancel : (κ / (κ + 1)) * (((κ + 1) / κ) * ρ ^ κ) = ρ ^ κ := by
    have hκ0 : κ ≠ 0 := hκ.ne'
    have hκ1 : κ + 1 ≠ 0 := by linarith
    field_simp [hκ0, hκ1]
  rw [hcancel]
  have hbase : 0 < 1 + ρ ^ κ := by
    linarith [Real.rpow_nonneg hρ κ]
  rw [← Real.rpow_add hbase, neg_add_cancel, Real.rpow_zero, one_smul]

/-- Exact right inverse of `ditVelocity` on nonnegative rescaled sound speeds for `0 < κ`. -/
theorem ditVelocity_velocityOfDit {κ r : ℝ} (hκ : 0 < κ) (hr : 0 ≤ r)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ditVelocity κ (densityOfDitSoundSpeedSq κ r) (velocityOfDit κ r v) = v := by
  rw [ditVelocity_def, velocityOfDit_def, densityOfDitSoundSpeedSq_def, smul_smul]
  have hnonneg : 0 ≤ (κ / (κ + 1)) * r :=
    mul_nonneg (div_nonneg hκ.le (by linarith)) hr
  rw [← Real.rpow_mul hnonneg, one_div_mul_cancel hκ.ne', Real.rpow_one]
  have hbase : 0 < 1 + (κ / (κ + 1)) * r := by linarith
  rw [← Real.rpow_add hbase, add_neg_cancel, Real.rpow_zero, one_smul]

end RelativisticEuler
