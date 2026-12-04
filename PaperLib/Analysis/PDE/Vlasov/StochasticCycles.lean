module

public import PaperLib.Analysis.PDE.Vlasov.WallMaxwellian
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stochastic Cycles and Iterated Boundary Integral Expansions for Kinetic Transport

This module develops the general stochastic-cycle framework for Vlasov transport equations in the
three-dimensional horizontally-periodic half-space `𝕋² × (0, ∞)` with diffuse-reflection boundary
conditions:

- non-autonomous backward boundary-hit maps `cycleXbAt`, `cycleVbAt`, their autonomous
  reference-time-`0` specializations `cycleXb`, `cycleVb`, and recursive stochastic cycle sequences
  `cyclePos`, `cycleTime`, `cycleExitVel`, `cycleExitTime`;
- outgoing boundary flux `outgoingFlux`, `dynamicalOutgoingFlux`, diffuse reflection
  `SatisfiesDiffusiveReflection`, and mild characteristic solutions
  `IsStationaryVlasovSolOnDomain`, `IsDynamicalVlasovSolOnDomain` (along with the global-domain
  predicates `IsStationaryVlasovSol`, `IsDynamicalVlasovSol`);
- iterated stochastic cycle integrals `cycleKernelIter` and their exact multi-bounce expansions
  (`stationary_stochasticCycle_expansion_onDomain`, `dynamical_stochasticCycle_expansion_onDomain`,
  `stationary_stochasticCycle_expansion`, and `dynamical_stochasticCycle_expansion`);
- radial speed-conservation invariance and non-isothermal cycle-measure sandwich estimates;
- magnetic phase-separated velocity sets `magGoodVelSet`, `magBadVelSet`, the iterated residual
  measure `residualMeasureIter`, and the exponential weight `expWeight`.

## Main declarations

- `KineticTransport.cycleXbAt`, `KineticTransport.cycleVbAt`,
  `KineticTransport.cycleXb`, `KineticTransport.cycleVb`,
  `KineticTransport.cyclePos`, `KineticTransport.cycleTime`,
  `KineticTransport.cycleExitVel`, `KineticTransport.cycleExitTime`
- `KineticTransport.outgoingFlux`, `KineticTransport.dynamicalOutgoingFlux`,
  `KineticTransport.SatisfiesDiffusiveReflection`,
  `KineticTransport.IsStationaryVlasovSolOnDomain`, `KineticTransport.IsDynamicalVlasovSolOnDomain`,
  `KineticTransport.IsStationaryVlasovSol`, `KineticTransport.IsDynamicalVlasovSol`
- `KineticTransport.cycleKernelIter`, `KineticTransport.CycleKernelIntegrable`,
  `KineticTransport.stationary_stochasticCycle_expansion_onDomain`,
  `KineticTransport.dynamical_stochasticCycle_expansion_onDomain`,
  `KineticTransport.stationary_stochasticCycle_expansion`,
  `KineticTransport.dynamical_stochasticCycle_expansion`
- `KineticTransport.wallMaxwellian_cycleVb_eq`,
  `KineticTransport.integral_outgoingVelSet_wallMaxwellian_cycleVb_const`,
  `KineticTransport.integrableOn_outgoingVelSet_cycleSigma`,
  `KineticTransport.integral_outgoingVelSet_cycleSigma_le`,
  `KineticTransport.integral_outgoingVelSet_cycleSigma_le_two`,
  `KineticTransport.integral_outgoingVelSet_cycleSigma_ge`
- `KineticTransport.magGoodVelSet`, `KineticTransport.magBadVelSet`,
  `KineticTransport.outgoingVelSet_subset_magGood_union_magBad`,
  `KineticTransport.residualMeasureIter`, `KineticTransport.residualMeasureIter_le_pow`,
  `KineticTransport.expWeight`
-/

public section

open MeasureTheory Set Filter
open scoped Topology Real

namespace KineticTransport

/-! ### 1. Boundary Hit Maps and Stochastic Cycle Sequences -/

section CycleDefs

variable (X : ℝ → ℝ → PeriodicHalfSpace → Vel3 → PeriodicHalfSpace)
  (V : ℝ → ℝ → PeriodicHalfSpace → Vel3 → Vel3)
  (tb : PeriodicHalfSpace → Vel3 → ℝ)

/-- Backward boundary-hit horizontal position `x_b(x, v) = (X(0 - t_b(x, v), 0, x, v))₁ ∈ 𝕋²`. -/
public def cycleXb (x : PeriodicHalfSpace) (v : Vel3) : PeriodicBoundary :=
  (X (0 - tb x v) 0 x v).1

/-- Definitional characterization of `cycleXb`. -/
theorem cycleXb_def : cycleXb X tb = fun x v ↦ (X (0 - tb x v) 0 x v).1 := by rfl

/-- Pointwise evaluation of `cycleXb`. -/
theorem cycleXb_apply (x : PeriodicHalfSpace) (v : Vel3) :
    cycleXb X tb x v = (X (0 - tb x v) 0 x v).1 := by rfl

/-- Simplified evaluation of `cycleXb` using `-tb x v`. -/
theorem cycleXb_apply_neg (x : PeriodicHalfSpace) (v : Vel3) :
    cycleXb X tb x v = (X (-tb x v) 0 x v).1 := by simp [cycleXb_apply]

/-- Backward boundary-hit velocity `v_b(x, v) = V(0 - t_b(x, v), 0, x, v) ∈ ℝ³`. -/
public def cycleVb (x : PeriodicHalfSpace) (v : Vel3) : Vel3 :=
  V (0 - tb x v) 0 x v

/-- Definitional characterization of `cycleVb`. -/
theorem cycleVb_def : cycleVb V tb = fun x v ↦ V (0 - tb x v) 0 x v := by rfl

/-- Pointwise evaluation of `cycleVb`. -/
theorem cycleVb_apply (x : PeriodicHalfSpace) (v : Vel3) :
    cycleVb V tb x v = V (0 - tb x v) 0 x v := by rfl

/-- Simplified evaluation of `cycleVb` using `-tb x v`. -/
theorem cycleVb_apply_neg (x : PeriodicHalfSpace) (v : Vel3) :
    cycleVb V tb x v = V (-tb x v) 0 x v := by simp [cycleVb_apply]

/-- Recursive boundary positions along a stochastic cycle (`0 ↦ x¹`, `k ↦ x^{k+1}`) driven by
outgoing bounce velocities `vs 0 = v¹`, `vs 1 = v²`, etc. -/
public def cyclePos (x : PeriodicHalfSpace) (v : Vel3) (vs : ℕ → Vel3) : ℕ → PeriodicBoundary
  | 0 => cycleXb X tb x v
  | k + 1 => cycleXb X tb (cyclePos x v vs k, 0) (vs k)

/-- First boundary-hit position `x¹ = x_b(x, v)`. -/
@[simp]
theorem cyclePos_zero (x : PeriodicHalfSpace) (v : Vel3) (vs : ℕ → Vel3) :
    cyclePos X tb x v vs 0 = cycleXb X tb x v := by rfl

/-- Recursive step for boundary positions along a stochastic cycle. -/
@[simp]
theorem cyclePos_succ (x : PeriodicHalfSpace) (v : Vel3) (vs : ℕ → Vel3) (k : ℕ) :
    cyclePos X tb x v vs (k + 1) = cycleXb X tb (cyclePos X tb x v vs k, 0) (vs k) := by rfl

/-- Recursive boundary-hit times along a stochastic cycle (`0 ↦ t¹ = t - t_b(x, v)`). -/
public def cycleTime (t : ℝ) (x : PeriodicHalfSpace) (v : Vel3) (vs : ℕ → Vel3) : ℕ → ℝ
  | 0 => t - tb x v
  | k + 1 => cycleTime t x v vs k - tb (cyclePos X tb x v vs k, 0) (vs k)

/-- First boundary-hit time `t¹ = t - t_b(x, v)`. -/
@[simp]
theorem cycleTime_zero (t : ℝ) (x : PeriodicHalfSpace) (v : Vel3) (vs : ℕ → Vel3) :
    cycleTime X tb t x v vs 0 = t - tb x v := by rfl

/-- Recursive step for boundary-hit times along a stochastic cycle. -/
@[simp]
theorem cycleTime_succ (t : ℝ) (x : PeriodicHalfSpace) (v : Vel3) (vs : ℕ → Vel3) (k : ℕ) :
    cycleTime X tb t x v vs (k + 1) =
      cycleTime X tb t x v vs k - tb (cyclePos X tb x v vs k, 0) (vs k) := by rfl

/-- Recursive boundary-hit velocities along a stochastic cycle (`0 ↦ v_b(x, v)`). -/
public def cycleExitVel (x : PeriodicHalfSpace) (v : Vel3) (vs : ℕ → Vel3) : ℕ → Vel3
  | 0 => cycleVb V tb x v
  | k + 1 => cycleVb V tb (cyclePos X tb x v vs k, 0) (vs k)

/-- First boundary-hit velocity `v_b(x, v)`. -/
@[simp]
theorem cycleExitVel_zero (x : PeriodicHalfSpace) (v : Vel3) (vs : ℕ → Vel3) :
    cycleExitVel X V tb x v vs 0 = cycleVb V tb x v := by rfl

/-- Recursive step for boundary-hit velocities along a stochastic cycle. -/
@[simp]
theorem cycleExitVel_succ (x : PeriodicHalfSpace) (v : Vel3) (vs : ℕ → Vel3) (k : ℕ) :
    cycleExitVel X V tb x v vs (k + 1) =
      cycleVb V tb (cyclePos X tb x v vs k, 0) (vs k) := by rfl

/-- Recursive flight durations along a stochastic cycle (`0 ↦ t_b(x, v)`). -/
public def cycleExitTime (x : PeriodicHalfSpace) (v : Vel3) (vs : ℕ → Vel3) : ℕ → ℝ
  | 0 => tb x v
  | k + 1 => tb (cyclePos X tb x v vs k, 0) (vs k)

/-- First flight duration `t_b(x, v)`. -/
@[simp]
theorem cycleExitTime_zero (x : PeriodicHalfSpace) (v : Vel3) (vs : ℕ → Vel3) :
    cycleExitTime X tb x v vs 0 = tb x v := by rfl

/-- Recursive step for flight durations along a stochastic cycle. -/
@[simp]
theorem cycleExitTime_succ (x : PeriodicHalfSpace) (v : Vel3) (vs : ℕ → Vel3) (k : ℕ) :
    cycleExitTime X tb x v vs (k + 1) = tb (cyclePos X tb x v vs k, 0) (vs k) := by rfl

/-- Successive boundary-hit times differ by the corresponding cycle exit time. -/
theorem cycleTime_sub_succ (t : ℝ) (x : PeriodicHalfSpace) (v : Vel3) (vs : ℕ → Vel3) (k : ℕ) :
    cycleTime X tb t x v vs k - cycleTime X tb t x v vs (k + 1) =
      cycleExitTime X tb x v vs (k + 1) := by
  simp only [cycleTime_succ, cycleExitTime_succ]; ring

/-- The `k`-th cycle time equals `t` minus the sum of the first `k + 1` flight durations. -/
theorem cycleTime_eq_sub_sum (t : ℝ) (x : PeriodicHalfSpace) (v : Vel3) (vs : ℕ → Vel3) (k : ℕ) :
    cycleTime X tb t x v vs k =
      t - ∑ j ∈ Finset.range (k + 1), cycleExitTime X tb x v vs j := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [cycleTime_succ, ih, Finset.sum_range_succ (cycleExitTime X tb x v vs) (k + 1),
        cycleExitTime_succ]; ring

/-- Cycle times are nonincreasing along a cycle when boundary flight times are nonnegative. -/
theorem cycleTime_antitone (t : ℝ) (x : PeriodicHalfSpace) (v : Vel3) (vs : ℕ → Vel3)
    (htb : ∀ k : ℕ, 0 ≤ cycleExitTime X tb x v vs (k + 1)) :
    Antitone (cycleTime X tb t x v vs) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have h := htb k; rw [← cycleTime_sub_succ X tb t x v vs k] at h; linarith

/-- The `k`-th cycle position depends only on the first `k` bounce velocities
`vs 0, ..., vs (k - 1)`. -/
theorem cyclePos_eq_of_eqOn (x : PeriodicHalfSpace) (v : Vel3) {vs₁ vs₂ : ℕ → Vel3} {k : ℕ}
    (h : ∀ j < k, vs₁ j = vs₂ j) :
    cyclePos X tb x v vs₁ k = cyclePos X tb x v vs₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [cyclePos_succ]
      rw [ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

/-- The `k`-th cycle time depends only on `vs 0, ..., vs (k-1)`. -/
theorem cycleTime_eq_of_eqOn (t : ℝ) (x : PeriodicHalfSpace) (v : Vel3) {vs₁ vs₂ : ℕ → Vel3}
    {k : ℕ} (h : ∀ j < k, vs₁ j = vs₂ j) :
    cycleTime X tb t x v vs₁ k = cycleTime X tb t x v vs₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [cycleTime_succ]
      rw [ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)),
        cyclePos_eq_of_eqOn X tb x v (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)),
        h k (Nat.lt_succ_self k)]

/-- The `k`-th cycle exit velocity depends only on `vs 0, ..., vs (k-1)`. -/
theorem cycleExitVel_eq_of_eqOn (x : PeriodicHalfSpace) (v : Vel3) {vs₁ vs₂ : ℕ → Vel3} {k : ℕ}
    (h : ∀ j < k, vs₁ j = vs₂ j) :
    cycleExitVel X V tb x v vs₁ k = cycleExitVel X V tb x v vs₂ k := by
  cases k with
  | zero => rfl
  | succ k =>
      simp only [cycleExitVel_succ]
      rw [cyclePos_eq_of_eqOn X tb x v (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)),
        h k (Nat.lt_succ_self k)]

/-- The `k`-th cycle flight time depends only on `vs 0, ..., vs (k-1)`. -/
theorem cycleExitTime_eq_of_eqOn (x : PeriodicHalfSpace) (v : Vel3) {vs₁ vs₂ : ℕ → Vel3} {k : ℕ}
    (h : ∀ j < k, vs₁ j = vs₂ j) :
    cycleExitTime X tb x v vs₁ k = cycleExitTime X tb x v vs₂ k := by
  cases k with
  | zero => rfl
  | succ k =>
      simp only [cycleExitTime_succ]
      rw [cyclePos_eq_of_eqOn X tb x v (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)),
        h k (Nat.lt_succ_self k)]

end CycleDefs

/-! ### 2. Outgoing Flux, Diffusive Reflection, and Mild Characteristic Vlasov Solutions -/

/-- Outgoing boundary flux `∫_{v : n·v > 0} F(x, 0, v) (n · v) dv` at `x ∈ 𝕋²`. -/
public noncomputable def outgoingFlux (F : PeriodicHalfSpace → Vel3 → ℝ)
    (x : PeriodicBoundary) : ℝ :=
  ∫ v in outgoingVelSet, F (x, 0) v * inner ℝ outwardNormal3 v

/-- Definitional characterization of `outgoingFlux`. -/
theorem outgoingFlux_def (F : PeriodicHalfSpace → Vel3 → ℝ) :
    outgoingFlux F = fun x : PeriodicBoundary ↦
      ∫ v in outgoingVelSet, F (x, 0) v * inner ℝ outwardNormal3 v := by rfl

/-- Pointwise evaluation of `outgoingFlux`. -/
theorem outgoingFlux_apply (F : PeriodicHalfSpace → Vel3 → ℝ) (x : PeriodicBoundary) :
    outgoingFlux F x = ∫ v in outgoingVelSet, F (x, 0) v * inner ℝ outwardNormal3 v := by rfl

/-- Outgoing boundary flux is nonnegative for a nonnegative boundary trace. -/
theorem outgoingFlux_nonneg {F : PeriodicHalfSpace → Vel3 → ℝ} {x : PeriodicBoundary}
    (hF : ∀ v ∈ outgoingVelSet, 0 ≤ F (x, 0) v) : 0 ≤ outgoingFlux F x := by
  rw [outgoingFlux_apply]
  refine setIntegral_nonneg measurableSet_outgoingVelSet fun v hv ↦ ?_
  have hnv : 0 < inner ℝ outwardNormal3 v := by simpa [outgoingVelSet_def] using hv
  exact mul_nonneg (hF v hv) (le_of_lt hnv)

/-- Time-dependent outgoing boundary flux at time `t` and boundary position `x ∈ 𝕋²`. -/
public noncomputable def dynamicalOutgoingFlux (F : ℝ → PeriodicHalfSpace → Vel3 → ℝ)
    (t : ℝ) (x : PeriodicBoundary) : ℝ :=
  outgoingFlux (F t) x

/-- Definitional characterization of `dynamicalOutgoingFlux`. -/
theorem dynamicalOutgoingFlux_def (F : ℝ → PeriodicHalfSpace → Vel3 → ℝ) :
    dynamicalOutgoingFlux F = fun t x ↦ outgoingFlux (F t) x := by rfl

/-- Pointwise evaluation of `dynamicalOutgoingFlux`. -/
@[simp]
theorem dynamicalOutgoingFlux_apply (F : ℝ → PeriodicHalfSpace → Vel3 → ℝ)
    (t : ℝ) (x : PeriodicBoundary) :
    dynamicalOutgoingFlux F t x = outgoingFlux (F t) x := by rfl

/-- Diffuse-reflection boundary condition with wall temperature `Θ : 𝕋² → ℝ`:
the outgoing flux integrand is integrable on `outgoingVelSet` at every `x ∈ 𝕋²`, and
every incoming velocity satisfies `F(x, 0, v) = μ_{Θ(x)}(v) * outgoingFlux F x`. -/
public def SatisfiesDiffusiveReflection (Θ : PeriodicBoundary → ℝ)
    (F : PeriodicHalfSpace → Vel3 → ℝ) : Prop :=
  (∀ x : PeriodicBoundary,
    IntegrableOn (fun v ↦ F (x, 0) v * inner ℝ outwardNormal3 v) outgoingVelSet) ∧
  (∀ (x : PeriodicBoundary) (v : Vel3), v ∈ incomingVelSet →
    F (x, 0) v = wallMaxwellian (Θ x) v * outgoingFlux F x)

/-- Characterization of `SatisfiesDiffusiveReflection` as a conjunction. -/
theorem satisfiesDiffusiveReflection_iff (Θ : PeriodicBoundary → ℝ)
    (F : PeriodicHalfSpace → Vel3 → ℝ) :
    SatisfiesDiffusiveReflection Θ F ↔
      (∀ x : PeriodicBoundary,
        IntegrableOn (fun v ↦ F (x, 0) v * inner ℝ outwardNormal3 v) outgoingVelSet) ∧
      (∀ (x : PeriodicBoundary) (v : Vel3), v ∈ incomingVelSet →
        F (x, 0) v = wallMaxwellian (Θ x) v * outgoingFlux F x) := Iff.rfl

/-- Integrability of the outgoing flux integrand under diffuse reflection. -/
theorem SatisfiesDiffusiveReflection.integrableOn {Θ : PeriodicBoundary → ℝ}
    {F : PeriodicHalfSpace → Vel3 → ℝ} (hF : SatisfiesDiffusiveReflection Θ F)
    (x : PeriodicBoundary) :
    IntegrableOn (fun v ↦ F (x, 0) v * inner ℝ outwardNormal3 v) outgoingVelSet := hF.1 x

/-- Incoming boundary trace formula under diffuse reflection. -/
theorem SatisfiesDiffusiveReflection.eq_wallMaxwellian_mul {Θ : PeriodicBoundary → ℝ}
    {F : PeriodicHalfSpace → Vel3 → ℝ} (hF : SatisfiesDiffusiveReflection Θ F)
    {x : PeriodicBoundary} {v : Vel3} (hv : v ∈ incomingVelSet) :
    F (x, 0) v = wallMaxwellian (Θ x) v * outgoingFlux F x := hF.2 x v hv

/-- A spatially uniform wall Maxwellian at positive temperature `θ > 0` satisfies diffuse
reflection with constant wall temperature `Θ ≡ θ`. -/
theorem satisfiesDiffusiveReflection_wallMaxwellian {θ : ℝ} (hθ : 0 < θ) :
    SatisfiesDiffusiveReflection (fun _ ↦ θ) (fun _ v ↦ wallMaxwellian θ v) := by
  refine ⟨fun _ ↦ integrableOn_outgoingVelSet_wallMaxwellian_mul hθ, fun _ _ _ ↦ ?_⟩
  rw [outgoingFlux_apply, integral_outgoingVelSet_wallMaxwellian_mul hθ, mul_one]

section VlasovSolDefs

variable (X : ℝ → ℝ → PeriodicHalfSpace → Vel3 → PeriodicHalfSpace)
  (V : ℝ → ℝ → PeriodicHalfSpace → Vel3 → Vel3)
  (tb : PeriodicHalfSpace → Vel3 → ℝ)
  (Θ : PeriodicBoundary → ℝ)

/-- Mild characteristic solution of a stationary Vlasov equation with flow `(X, V)`, backward
exit time `tb`, and diffuse reflection at wall temperature `Θ`. -/
public def IsStationaryVlasovSol (F : PeriodicHalfSpace → Vel3 → ℝ) : Prop :=
  SatisfiesDiffusiveReflection Θ F ∧
  (∀ (t t₀ : ℝ) (x : PeriodicHalfSpace) (v : Vel3),
    t - tb x v < t₀ → t₀ ≤ t → F x v = F (X t₀ t x v) (V t₀ t x v)) ∧
  (∀ (x : PeriodicHalfSpace) (v : Vel3),
    x ∈ halfSpaceInterior ∨ (x.2 = 0 ∧ v ∈ outgoingVelSet) →
    F x v = F (cycleXb X tb x v, 0) (cycleVb V tb x v))

/-- Characterization of `IsStationaryVlasovSol` as a conjunction. -/
theorem isStationaryVlasovSol_iff (F : PeriodicHalfSpace → Vel3 → ℝ) :
    IsStationaryVlasovSol X V tb Θ F ↔
      SatisfiesDiffusiveReflection Θ F ∧
      (∀ (t t₀ : ℝ) (x : PeriodicHalfSpace) (v : Vel3),
        t - tb x v < t₀ → t₀ ≤ t → F x v = F (X t₀ t x v) (V t₀ t x v)) ∧
      (∀ (x : PeriodicHalfSpace) (v : Vel3),
        x ∈ halfSpaceInterior ∨ (x.2 = 0 ∧ v ∈ outgoingVelSet) →
        F x v = F (cycleXb X tb x v, 0) (cycleVb V tb x v)) := Iff.rfl

/-- Mild characteristic solution of a time-dependent Vlasov equation for `t ≥ 0` with flow `(X, V)`,
backward exit time `tb`, and diffuse reflection at wall temperature `Θ`. -/
public def IsDynamicalVlasovSol (F : ℝ → PeriodicHalfSpace → Vel3 → ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ t → SatisfiesDiffusiveReflection Θ (F t)) ∧
  (∀ (t t₀ : ℝ) (x : PeriodicHalfSpace) (v : Vel3),
    0 ≤ t₀ → t - tb x v < t₀ → t₀ ≤ t →
    F t x v = F t₀ (X t₀ t x v) (V t₀ t x v)) ∧
  (∀ (t : ℝ) (x : PeriodicHalfSpace) (v : Vel3),
    0 ≤ t - tb x v → (x ∈ halfSpaceInterior ∨ (x.2 = 0 ∧ v ∈ outgoingVelSet)) →
    F t x v = F (t - tb x v) (cycleXb X tb x v, 0) (cycleVb V tb x v))

/-- Characterization of `IsDynamicalVlasovSol` as a conjunction. -/
theorem isDynamicalVlasovSol_iff (F : ℝ → PeriodicHalfSpace → Vel3 → ℝ) :
    IsDynamicalVlasovSol X V tb Θ F ↔
      (∀ t : ℝ, 0 ≤ t → SatisfiesDiffusiveReflection Θ (F t)) ∧
      (∀ (t t₀ : ℝ) (x : PeriodicHalfSpace) (v : Vel3),
        0 ≤ t₀ → t - tb x v < t₀ → t₀ ≤ t →
        F t x v = F t₀ (X t₀ t x v) (V t₀ t x v)) ∧
      (∀ (t : ℝ) (x : PeriodicHalfSpace) (v : Vel3),
        0 ≤ t - tb x v → (x ∈ halfSpaceInterior ∨ (x.2 = 0 ∧ v ∈ outgoingVelSet)) →
        F t x v = F (t - tb x v) (cycleXb X tb x v, 0) (cycleVb V tb x v)) := Iff.rfl

end VlasovSolDefs

section VlasovSolProj

variable {X : ℝ → ℝ → PeriodicHalfSpace → Vel3 → PeriodicHalfSpace}
  {V : ℝ → ℝ → PeriodicHalfSpace → Vel3 → Vel3}
  {tb : PeriodicHalfSpace → Vel3 → ℝ}
  {Θ : PeriodicBoundary → ℝ}

/-- Diffuse reflection component of `IsStationaryVlasovSol`. -/
theorem IsStationaryVlasovSol.diffusive {F : PeriodicHalfSpace → Vel3 → ℝ}
    (hF : IsStationaryVlasovSol X V tb Θ F) : SatisfiesDiffusiveReflection Θ F := hF.1

/-- Characteristic invariance component of `IsStationaryVlasovSol`. -/
theorem IsStationaryVlasovSol.char_inv {F : PeriodicHalfSpace → Vel3 → ℝ}
    (hF : IsStationaryVlasovSol X V tb Θ F) {t t₀ : ℝ} {x : PeriodicHalfSpace} {v : Vel3}
    (hlt : t - tb x v < t₀) (hle : t₀ ≤ t) :
    F x v = F (X t₀ t x v) (V t₀ t x v) := hF.2.1 t t₀ x v hlt hle

/-- Boundary-hit invariance component of `IsStationaryVlasovSol`. -/
theorem IsStationaryVlasovSol.bdry_hit {F : PeriodicHalfSpace → Vel3 → ℝ}
    (hF : IsStationaryVlasovSol X V tb Θ F) {x : PeriodicHalfSpace} {v : Vel3}
    (hdom : x ∈ halfSpaceInterior ∨ (x.2 = 0 ∧ v ∈ outgoingVelSet)) :
    F x v = F (cycleXb X tb x v, 0) (cycleVb V tb x v) := hF.2.2 x v hdom

/-- Combining backward boundary hitting and diffuse reflection for a stationary solution. -/
theorem IsStationaryVlasovSol.eq_wallMaxwellian_mul_outgoingFlux
    {F : PeriodicHalfSpace → Vel3 → ℝ} (hF : IsStationaryVlasovSol X V tb Θ F)
    {x : PeriodicHalfSpace} {v : Vel3}
    (hdom : x ∈ halfSpaceInterior ∨ (x.2 = 0 ∧ v ∈ outgoingVelSet))
    (hvb : cycleVb V tb x v ∈ incomingVelSet) :
    F x v = wallMaxwellian (Θ (cycleXb X tb x v)) (cycleVb V tb x v) *
      outgoingFlux F (cycleXb X tb x v) := by
  rw [hF.bdry_hit hdom, hF.diffusive.eq_wallMaxwellian_mul hvb]

/-- Diffuse reflection component of `IsDynamicalVlasovSol`. -/
theorem IsDynamicalVlasovSol.diffusive {F : ℝ → PeriodicHalfSpace → Vel3 → ℝ}
    (hF : IsDynamicalVlasovSol X V tb Θ F) {t : ℝ} (ht : 0 ≤ t) :
    SatisfiesDiffusiveReflection Θ (F t) := hF.1 t ht

/-- Characteristic invariance component of `IsDynamicalVlasovSol`. -/
theorem IsDynamicalVlasovSol.char_inv {F : ℝ → PeriodicHalfSpace → Vel3 → ℝ}
    (hF : IsDynamicalVlasovSol X V tb Θ F) {t t₀ : ℝ} {x : PeriodicHalfSpace} {v : Vel3}
    (ht₀ : 0 ≤ t₀) (hlt : t - tb x v < t₀) (hle : t₀ ≤ t) :
    F t x v = F t₀ (X t₀ t x v) (V t₀ t x v) := hF.2.1 t t₀ x v ht₀ hlt hle

/-- Boundary-hit invariance component of `IsDynamicalVlasovSol`. -/
theorem IsDynamicalVlasovSol.bdry_hit {F : ℝ → PeriodicHalfSpace → Vel3 → ℝ}
    (hF : IsDynamicalVlasovSol X V tb Θ F) {t : ℝ} {x : PeriodicHalfSpace} {v : Vel3}
    (htb : 0 ≤ t - tb x v) (hdom : x ∈ halfSpaceInterior ∨ (x.2 = 0 ∧ v ∈ outgoingVelSet)) :
    F t x v = F (t - tb x v) (cycleXb X tb x v, 0) (cycleVb V tb x v) := hF.2.2 t x v htb hdom

/-- Combining backward boundary hitting and diffuse reflection for a dynamical solution. -/
theorem IsDynamicalVlasovSol.eq_wallMaxwellian_mul_outgoingFlux
    {F : ℝ → PeriodicHalfSpace → Vel3 → ℝ} (hF : IsDynamicalVlasovSol X V tb Θ F)
    {t : ℝ} {x : PeriodicHalfSpace} {v : Vel3}
    (htb : 0 ≤ t - tb x v) (hdom : x ∈ halfSpaceInterior ∨ (x.2 = 0 ∧ v ∈ outgoingVelSet))
    (hvb : cycleVb V tb x v ∈ incomingVelSet) :
    F t x v = wallMaxwellian (Θ (cycleXb X tb x v)) (cycleVb V tb x v) *
      dynamicalOutgoingFlux F (t - tb x v) (cycleXb X tb x v) := by
  rw [hF.bdry_hit htb hdom, (hF.diffusive htb).eq_wallMaxwellian_mul hvb,
    dynamicalOutgoingFlux_apply]

end VlasovSolProj

/-! ### 3. Iterated Stochastic Cycle Integrals and Bounce Expansions -/

section CycleKernel

variable (X : ℝ → ℝ → PeriodicHalfSpace → Vel3 → PeriodicHalfSpace)
  (V : ℝ → ℝ → PeriodicHalfSpace → Vel3 → Vel3)
  (tb : PeriodicHalfSpace → Vel3 → ℝ)
  (Θ : PeriodicBoundary → ℝ)

/-- Iterated stochastic cycle integral starting from boundary state `(t₁, x₁)`.
At `m = 0` this integrates `g t₁ x₁ v₁ (n · v₁)` over `outgoingVelSet`; at `m + 1` it integrates
against the diffuse-reflection transition kernel `μ_{Θ(x₂)}(v_b¹) (n · v₁) dv₁`. -/
public noncomputable def cycleKernelIter :
    ℕ → (ℝ → PeriodicBoundary → Vel3 → ℝ) → ℝ → PeriodicBoundary → ℝ
  | 0, g, t₁, x₁ =>
      ∫ v₁ in outgoingVelSet, g t₁ x₁ v₁ * inner ℝ outwardNormal3 v₁
  | m + 1, g, t₁, x₁ =>
      ∫ v₁ in outgoingVelSet,
        (wallMaxwellian (Θ (cycleXb X tb (x₁, 0) v₁)) (cycleVb V tb (x₁, 0) v₁) *
          inner ℝ outwardNormal3 v₁) *
        cycleKernelIter m g (t₁ - tb (x₁, 0) v₁) (cycleXb X tb (x₁, 0) v₁)

/-- Base case `m = 0` of `cycleKernelIter`. -/
theorem cycleKernelIter_zero (g : ℝ → PeriodicBoundary → Vel3 → ℝ) (t₁ : ℝ)
    (x₁ : PeriodicBoundary) :
    cycleKernelIter X V tb Θ 0 g t₁ x₁ =
      ∫ v₁ in outgoingVelSet, g t₁ x₁ v₁ * inner ℝ outwardNormal3 v₁ := by rfl

/-- Recursive step `m + 1` of `cycleKernelIter`. -/
theorem cycleKernelIter_succ (m : ℕ) (g : ℝ → PeriodicBoundary → Vel3 → ℝ) (t₁ : ℝ)
    (x₁ : PeriodicBoundary) :
    cycleKernelIter X V tb Θ (m + 1) g t₁ x₁ =
      ∫ v₁ in outgoingVelSet,
        (wallMaxwellian (Θ (cycleXb X tb (x₁, 0) v₁)) (cycleVb V tb (x₁, 0) v₁) *
          inner ℝ outwardNormal3 v₁) *
        cycleKernelIter X V tb Θ m g (t₁ - tb (x₁, 0) v₁) (cycleXb X tb (x₁, 0) v₁) := by rfl

/-- Recursive integrability predicate ensuring that every nested bounce integral in
`cycleKernelIter X V tb Θ m g t₁ x₁` is Bochner integrable on `outgoingVelSet`. -/
@[expose] public def CycleKernelIntegrable :
    ℕ → (ℝ → PeriodicBoundary → Vel3 → ℝ) → ℝ → PeriodicBoundary → Prop
  | 0, g, t₁, x₁ =>
      IntegrableOn (fun v₁ ↦ g t₁ x₁ v₁ * inner ℝ outwardNormal3 v₁) outgoingVelSet
  | m + 1, g, t₁, x₁ =>
      (∀ v₁ ∈ outgoingVelSet,
        CycleKernelIntegrable m g (t₁ - tb (x₁, 0) v₁) (cycleXb X tb (x₁, 0) v₁)) ∧
      IntegrableOn
        (fun v₁ ↦
          (wallMaxwellian (Θ (cycleXb X tb (x₁, 0) v₁)) (cycleVb V tb (x₁, 0) v₁) *
            inner ℝ outwardNormal3 v₁) *
          cycleKernelIter X V tb Θ m g (t₁ - tb (x₁, 0) v₁) (cycleXb X tb (x₁, 0) v₁))
        outgoingVelSet

/-- Base case `m = 0` of `CycleKernelIntegrable`. -/
@[simp] theorem cycleKernelIntegrable_zero_iff (g : ℝ → PeriodicBoundary → Vel3 → ℝ) (t₁ : ℝ)
    (x₁ : PeriodicBoundary) :
    CycleKernelIntegrable X V tb Θ 0 g t₁ x₁ ↔
      IntegrableOn (fun v₁ ↦ g t₁ x₁ v₁ * inner ℝ outwardNormal3 v₁) outgoingVelSet := Iff.rfl

/-- Recursive step `m + 1` of `CycleKernelIntegrable`. -/
@[simp] theorem cycleKernelIntegrable_succ_iff (m : ℕ)
    (g : ℝ → PeriodicBoundary → Vel3 → ℝ) (t₁ : ℝ) (x₁ : PeriodicBoundary) :
    CycleKernelIntegrable X V tb Θ (m + 1) g t₁ x₁ ↔
      (∀ v₁ ∈ outgoingVelSet,
        CycleKernelIntegrable X V tb Θ m g (t₁ - tb (x₁, 0) v₁) (cycleXb X tb (x₁, 0) v₁)) ∧
      IntegrableOn
        (fun v₁ ↦
          (wallMaxwellian (Θ (cycleXb X tb (x₁, 0) v₁)) (cycleVb V tb (x₁, 0) v₁) *
            inner ℝ outwardNormal3 v₁) *
          cycleKernelIter X V tb Θ m g (t₁ - tb (x₁, 0) v₁) (cycleXb X tb (x₁, 0) v₁))
        outgoingVelSet := Iff.rfl

private noncomputable def cycleOneStep (g : ℝ → PeriodicBoundary → Vel3 → ℝ)
    (t : ℝ) (x : PeriodicBoundary) (v : Vel3) : ℝ :=
  wallMaxwellian (Θ (cycleXb X tb (x, 0) v)) (cycleVb V tb (x, 0) v) *
    cycleKernelIter X V tb Θ 0 g (t - tb (x, 0) v) (cycleXb X tb (x, 0) v)

private theorem cycleKernelIter_succ_eq_cycleOneStep (m : ℕ)
    (g : ℝ → PeriodicBoundary → Vel3 → ℝ) (t₁ : ℝ) (x₁ : PeriodicBoundary) :
    cycleKernelIter X V tb Θ (m + 1) g t₁ x₁ =
      cycleKernelIter X V tb Θ m (cycleOneStep X V tb Θ g) t₁ x₁ := by
  induction m generalizing t₁ x₁ with
  | zero =>
      rw [cycleKernelIter_succ, cycleKernelIter_zero]
      refine setIntegral_congr_fun measurableSet_outgoingVelSet fun v₁ _ ↦ ?_
      simp only [cycleOneStep]; ring
  | succ m ih =>
      rw [cycleKernelIter_succ, cycleKernelIter_succ]
      exact setIntegral_congr_fun measurableSet_outgoingVelSet fun _ _ ↦ by rw [ih]

private theorem cycleKernelIntegrable_cycleOneStep {m : ℕ}
    {g : ℝ → PeriodicBoundary → Vel3 → ℝ} {t₁ : ℝ} {x₁ : PeriodicBoundary}
    (hg : CycleKernelIntegrable X V tb Θ (m + 1) g t₁ x₁) :
    CycleKernelIntegrable X V tb Θ m (cycleOneStep X V tb Θ g) t₁ x₁ := by
  induction m generalizing t₁ x₁ with
  | zero =>
      rw [cycleKernelIntegrable_zero_iff]; rw [cycleKernelIntegrable_succ_iff] at hg
      refine hg.2.congr_fun (fun v₁ _ ↦ ?_) measurableSet_outgoingVelSet
      dsimp only [cycleOneStep]; ring
  | succ m ih =>
      rw [cycleKernelIntegrable_succ_iff] at hg ⊢
      refine ⟨fun v₁ hv₁ ↦ ih (hg.1 v₁ hv₁),
        hg.2.congr_fun (fun _ _ ↦ ?_) measurableSet_outgoingVelSet⟩
      dsimp only; rw [cycleKernelIter_succ_eq_cycleOneStep]

/-- Congruence of `cycleKernelIter` for integrands agreeing on `outgoingVelSet`. -/
theorem cycleKernelIter_congr (m : ℕ) {g₁ g₂ : ℝ → PeriodicBoundary → Vel3 → ℝ}
    (h : ∀ t x v, v ∈ outgoingVelSet → g₁ t x v = g₂ t x v) (t₁ : ℝ) (x₁ : PeriodicBoundary) :
    cycleKernelIter X V tb Θ m g₁ t₁ x₁ = cycleKernelIter X V tb Θ m g₂ t₁ x₁ := by
  induction m generalizing t₁ x₁ with
  | zero =>
      rw [cycleKernelIter_zero, cycleKernelIter_zero]
      exact setIntegral_congr_fun measurableSet_outgoingVelSet fun v₁ hv₁ ↦ by rw [h t₁ x₁ v₁ hv₁]
  | succ m ih =>
      rw [cycleKernelIter_succ, cycleKernelIter_succ]
      exact setIntegral_congr_fun measurableSet_outgoingVelSet fun _ _ ↦ by rw [ih]

/-- Additivity of `cycleKernelIter` under nested integrability. -/
theorem cycleKernelIter_add (m : ℕ) {g₁ g₂ : ℝ → PeriodicBoundary → Vel3 → ℝ}
    {t₁ : ℝ} {x₁ : PeriodicBoundary}
    (hg₁ : CycleKernelIntegrable X V tb Θ m g₁ t₁ x₁)
    (hg₂ : CycleKernelIntegrable X V tb Θ m g₂ t₁ x₁) :
    cycleKernelIter X V tb Θ m (fun t x v ↦ g₁ t x v + g₂ t x v) t₁ x₁ =
      cycleKernelIter X V tb Θ m g₁ t₁ x₁ + cycleKernelIter X V tb Θ m g₂ t₁ x₁ := by
  induction m generalizing t₁ x₁ with
  | zero =>
      rw [cycleKernelIter_zero, cycleKernelIter_zero, cycleKernelIter_zero]
      rw [cycleKernelIntegrable_zero_iff] at hg₁ hg₂
      simpa only [add_mul] using integral_add hg₁ hg₂
  | succ m ih =>
      rw [cycleKernelIter_succ, cycleKernelIter_succ, cycleKernelIter_succ]
      rw [cycleKernelIntegrable_succ_iff] at hg₁ hg₂
      rw [setIntegral_congr_fun measurableSet_outgoingVelSet (fun v₁ hv₁ ↦ by
        rw [ih (hg₁.1 v₁ hv₁) (hg₂.1 v₁ hv₁), mul_add])]
      exact integral_add hg₁.2 hg₂.2

/-- Scalar homogeneity of `cycleKernelIter`. -/
theorem cycleKernelIter_const_mul (m : ℕ) (c : ℝ) (g : ℝ → PeriodicBoundary → Vel3 → ℝ)
    (t₁ : ℝ) (x₁ : PeriodicBoundary) :
    cycleKernelIter X V tb Θ m (fun t x v ↦ c * g t x v) t₁ x₁ =
      c * cycleKernelIter X V tb Θ m g t₁ x₁ := by
  induction m generalizing t₁ x₁ with
  | zero =>
      rw [cycleKernelIter_zero, cycleKernelIter_zero, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_outgoingVelSet fun _ _ ↦ by ring
  | succ m ih =>
      rw [cycleKernelIter_succ, cycleKernelIter_succ, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_outgoingVelSet fun _ _ ↦ by rw [ih]; ring

/-- The iterated cycle integral of the identically zero function is zero. -/
theorem cycleKernelIter_zero_fun (m : ℕ) (t₁ : ℝ) (x₁ : PeriodicBoundary) :
    cycleKernelIter X V tb Θ m (fun _ _ _ ↦ 0) t₁ x₁ = 0 := by
  simpa using cycleKernelIter_const_mul X V tb Θ m 0 (fun _ _ _ ↦ 0) t₁ x₁

/-- Nonnegativity of `cycleKernelIter` for integrands nonnegative on `outgoingVelSet`. -/
theorem cycleKernelIter_nonneg (m : ℕ) {g : ℝ → PeriodicBoundary → Vel3 → ℝ}
    (hg : ∀ t x v, v ∈ outgoingVelSet → 0 ≤ g t x v) (t₁ : ℝ) (x₁ : PeriodicBoundary) :
    0 ≤ cycleKernelIter X V tb Θ m g t₁ x₁ := by
  induction m generalizing t₁ x₁ with
  | zero =>
      rw [cycleKernelIter_zero]
      refine setIntegral_nonneg measurableSet_outgoingVelSet fun v₁ hv₁ ↦ ?_
      have hnv : 0 < inner ℝ outwardNormal3 v₁ := by simpa [outgoingVelSet_def] using hv₁
      exact mul_nonneg (hg t₁ x₁ v₁ hv₁) (le_of_lt hnv)
  | succ m ih =>
      rw [cycleKernelIter_succ]
      refine setIntegral_nonneg measurableSet_outgoingVelSet fun v₁ hv₁ ↦ ?_
      have hnv : 0 < inner ℝ outwardNormal3 v₁ := by simpa [outgoingVelSet_def] using hv₁
      exact mul_nonneg (mul_nonneg (wallMaxwellian_nonneg _ _) (le_of_lt hnv)) (ih _ _)

/-- Monotonicity of `cycleKernelIter` under nested integrability. -/
theorem cycleKernelIter_mono (m : ℕ) {g₁ g₂ : ℝ → PeriodicBoundary → Vel3 → ℝ}
    {t₁ : ℝ} {x₁ : PeriodicBoundary}
    (hg₁ : CycleKernelIntegrable X V tb Θ m g₁ t₁ x₁)
    (hg₂ : CycleKernelIntegrable X V tb Θ m g₂ t₁ x₁)
    (hle : ∀ t x v, v ∈ outgoingVelSet → g₁ t x v ≤ g₂ t x v) :
    cycleKernelIter X V tb Θ m g₁ t₁ x₁ ≤ cycleKernelIter X V tb Θ m g₂ t₁ x₁ := by
  induction m generalizing t₁ x₁ with
  | zero =>
      rw [cycleKernelIter_zero, cycleKernelIter_zero]
      rw [cycleKernelIntegrable_zero_iff] at hg₁ hg₂
      refine setIntegral_mono_on hg₁ hg₂ measurableSet_outgoingVelSet fun v₁ hv₁ ↦ ?_
      have hnv : 0 < inner ℝ outwardNormal3 v₁ := by simpa [outgoingVelSet_def] using hv₁
      exact mul_le_mul_of_nonneg_right (hle t₁ x₁ v₁ hv₁) (le_of_lt hnv)
  | succ m ih =>
      rw [cycleKernelIter_succ, cycleKernelIter_succ]
      rw [cycleKernelIntegrable_succ_iff] at hg₁ hg₂
      refine setIntegral_mono_on hg₁.2 hg₂.2 measurableSet_outgoingVelSet fun v₁ hv₁ ↦ ?_
      have hnv : 0 < inner ℝ outwardNormal3 v₁ := by simpa [outgoingVelSet_def] using hv₁
      exact mul_le_mul_of_nonneg_left (ih (hg₁.1 v₁ hv₁) (hg₂.1 v₁ hv₁))
        (mul_nonneg (wallMaxwellian_nonneg _ _) (le_of_lt hnv))

private theorem cycleKernelIter_expand_of_split {g_term g_tail : ℝ → PeriodicBoundary → Vel3 → ℝ}
    (hstep : ∀ tk xk vk, vk ∈ outgoingVelSet →
      g_tail tk xk vk = g_term tk xk vk + cycleOneStep X V tb Θ g_tail tk xk vk)
    (t₁ : ℝ) (x₁ : PeriodicBoundary) (m : ℕ)
    (hint_term : ∀ i < m, CycleKernelIntegrable X V tb Θ i g_term t₁ x₁)
    (hint_tail : ∀ i < m, CycleKernelIntegrable X V tb Θ (i + 1) g_tail t₁ x₁) :
    cycleKernelIter X V tb Θ 0 g_tail t₁ x₁ =
      ∑ i ∈ Finset.range m, cycleKernelIter X V tb Θ i g_term t₁ x₁ +
        cycleKernelIter X V tb Θ m g_tail t₁ x₁ := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hprev := ih (fun i hi ↦ hint_term i (Nat.lt_succ_of_lt hi))
        (fun i hi ↦ hint_tail i (Nat.lt_succ_of_lt hi))
      have hsplit : cycleKernelIter X V tb Θ m g_tail t₁ x₁ =
          cycleKernelIter X V tb Θ m g_term t₁ x₁ +
            cycleKernelIter X V tb Θ (m + 1) g_tail t₁ x₁ := by
        rw [cycleKernelIter_congr X V tb Θ m hstep,
          cycleKernelIter_add X V tb Θ m (hint_term m (Nat.lt_succ_self m))
            (cycleKernelIntegrable_cycleOneStep X V tb Θ (hint_tail m (Nat.lt_succ_self m))),
          cycleKernelIter_succ_eq_cycleOneStep]
      rw [hprev, hsplit, Finset.sum_range_succ]; ring

end CycleKernel

section BounceExpansion

variable {X : ℝ → ℝ → PeriodicHalfSpace → Vel3 → PeriodicHalfSpace}
  {V : ℝ → ℝ → PeriodicHalfSpace → Vel3 → Vel3}
  {tb : PeriodicHalfSpace → Vel3 → ℝ}
  {Θ : PeriodicBoundary → ℝ}

private theorem stationary_tail_pointwise_split {F : PeriodicHalfSpace → Vel3 → ℝ}
    (hF : IsStationaryVlasovSol X V tb Θ F)
    (hvb_in : ∀ (y : PeriodicHalfSpace) (w : Vel3),
      y ∈ halfSpaceInterior ∨ (y.2 = 0 ∧ w ∈ outgoingVelSet) →
      cycleVb V tb y w ∈ incomingVelSet)
    (htb_nonneg : ∀ (y : PeriodicBoundary) (w : Vel3), w ∈ outgoingVelSet → 0 ≤ tb (y, 0) w)
    (t₀ tk : ℝ) (xk : PeriodicBoundary) {vk : Vel3} (hvk : vk ∈ outgoingVelSet) :
    (if t₀ ≤ tk then F (xk, 0) vk else 0) =
      (if tk - tb (xk, 0) vk < t₀ ∧ t₀ ≤ tk then
        F (X t₀ tk (xk, 0) vk) (V t₀ tk (xk, 0) vk) else 0) +
      cycleOneStep X V tb Θ (fun t' x' v' ↦ if t₀ ≤ t' then F (x', 0) v' else 0) tk xk vk := by
  by_cases h1 : t₀ ≤ tk
  · by_cases h2 : tk - tb (xk, 0) vk < t₀
    · have hnot : ¬ (t₀ ≤ tk - tb (xk, 0) vk) := not_le.mpr h2
      simp only [cycleOneStep, cycleKernelIter_zero, h1, h2, hnot, and_self, ↓reduceIte,
        zero_mul, integral_zero, mul_zero, add_zero]
      exact hF.char_inv h2 h1
    · have hge : t₀ ≤ tk - tb (xk, 0) vk := not_lt.mp h2
      simp only [cycleOneStep, cycleKernelIter_zero, h1, h2, hge, false_and, ↓reduceIte, zero_add]
      rw [← outgoingFlux_apply]
      have hdom : (xk, (0 : ℝ)) ∈ halfSpaceInterior ∨
          ((xk, (0 : ℝ)).2 = 0 ∧ vk ∈ outgoingVelSet) := Or.inr ⟨rfl, hvk⟩
      exact hF.eq_wallMaxwellian_mul_outgoingFlux hdom (hvb_in (xk, 0) vk hdom)
  · have hnot : ¬ (t₀ ≤ tk - tb (xk, 0) vk) :=
      not_le.mpr (by linarith [not_le.mp h1, htb_nonneg xk vk hvk])
    simp only [cycleOneStep, cycleKernelIter_zero, h1, hnot, and_false, ↓reduceIte,
      zero_mul, integral_zero, mul_zero, add_zero]

/-- Exact `k`-step stochastic-cycle expansion for stationary mild Vlasov solutions. -/
theorem stationary_stochasticCycle_expansion {F : PeriodicHalfSpace → Vel3 → ℝ}
    (hF : IsStationaryVlasovSol X V tb Θ F)
    (hvb_in : ∀ (y : PeriodicHalfSpace) (w : Vel3),
      y ∈ halfSpaceInterior ∨ (y.2 = 0 ∧ w ∈ outgoingVelSet) →
      cycleVb V tb y w ∈ incomingVelSet)
    (htb_nonneg : ∀ (y : PeriodicBoundary) (w : Vel3), w ∈ outgoingVelSet → 0 ≤ tb (y, 0) w)
    {t t₀ : ℝ} (ht₀_le : t₀ ≤ t)
    {x : PeriodicHalfSpace} {v : Vel3}
    (hdom : x ∈ halfSpaceInterior ∨ (x.2 = 0 ∧ v ∈ outgoingVelSet))
    (k : ℕ)
    (hint_term : ∀ i < k - 1,
      CycleKernelIntegrable X V tb Θ i
        (fun ti xi vi ↦ if ti - tb (xi, 0) vi < t₀ ∧ t₀ ≤ ti then
          F (X t₀ ti (xi, 0) vi) (V t₀ ti (xi, 0) vi) else 0)
        (t - tb x v) (cycleXb X tb x v))
    (hint_tail : ∀ i < k - 1,
      CycleKernelIntegrable X V tb Θ (i + 1)
        (fun tk xk vk ↦ if t₀ ≤ tk then F (xk, 0) vk else 0)
        (t - tb x v) (cycleXb X tb x v)) :
    F x v =
      (if t - tb x v < t₀ then F (X t₀ t x v) (V t₀ t x v) else 0) +
      wallMaxwellian (Θ (cycleXb X tb x v)) (cycleVb V tb x v) *
        (∑ i ∈ Finset.range (k - 1),
          cycleKernelIter X V tb Θ i
            (fun ti xi vi ↦ if ti - tb (xi, 0) vi < t₀ ∧ t₀ ≤ ti then
              F (X t₀ ti (xi, 0) vi) (V t₀ ti (xi, 0) vi) else 0)
            (t - tb x v) (cycleXb X tb x v) +
          cycleKernelIter X V tb Θ (k - 1)
            (fun tk xk vk ↦ if t₀ ≤ tk then F (xk, 0) vk else 0)
            (t - tb x v) (cycleXb X tb x v)) := by
  have hexp := cycleKernelIter_expand_of_split X V tb Θ
    (fun tk xk vk hvk ↦ stationary_tail_pointwise_split hF hvb_in htb_nonneg t₀ tk xk hvk)
    (t - tb x v) (cycleXb X tb x v) (k - 1) hint_term hint_tail
  rw [← hexp, cycleKernelIter_zero]
  by_cases hlt : t - tb x v < t₀
  · have hnot : ¬ (t₀ ≤ t - tb x v) := not_le.mpr hlt
    simp only [hlt, hnot, ↓reduceIte, zero_mul, integral_zero, mul_zero, add_zero]
    exact hF.char_inv hlt ht₀_le
  · have hge : t₀ ≤ t - tb x v := not_lt.mp hlt
    simp only [hlt, hge, ↓reduceIte, zero_add]
    rw [← outgoingFlux_apply]
    exact hF.eq_wallMaxwellian_mul_outgoingFlux hdom (hvb_in x v hdom)

private theorem dynamical_tail_pointwise_split {F : ℝ → PeriodicHalfSpace → Vel3 → ℝ}
    (hF : IsDynamicalVlasovSol X V tb Θ F)
    (hvb_in : ∀ (y : PeriodicHalfSpace) (w : Vel3),
      y ∈ halfSpaceInterior ∨ (y.2 = 0 ∧ w ∈ outgoingVelSet) →
      cycleVb V tb y w ∈ incomingVelSet)
    (htb_nonneg : ∀ (y : PeriodicBoundary) (w : Vel3), w ∈ outgoingVelSet → 0 ≤ tb (y, 0) w)
    {t₀ : ℝ} (ht₀_nonneg : 0 ≤ t₀)
    (tk : ℝ) (xk : PeriodicBoundary) {vk : Vel3} (hvk : vk ∈ outgoingVelSet) :
    (if t₀ ≤ tk then F tk (xk, 0) vk else 0) =
      (if tk - tb (xk, 0) vk < t₀ ∧ t₀ ≤ tk then
        F t₀ (X t₀ tk (xk, 0) vk) (V t₀ tk (xk, 0) vk) else 0) +
      cycleOneStep X V tb Θ (fun t' x' v' ↦ if t₀ ≤ t' then F t' (x', 0) v' else 0) tk xk vk := by
  by_cases h1 : t₀ ≤ tk
  · by_cases h2 : tk - tb (xk, 0) vk < t₀
    · have hnot : ¬ (t₀ ≤ tk - tb (xk, 0) vk) := not_le.mpr h2
      simp only [cycleOneStep, cycleKernelIter_zero, h1, h2, hnot, and_self, ↓reduceIte,
        zero_mul, integral_zero, mul_zero, add_zero]
      exact hF.char_inv ht₀_nonneg h2 h1
    · have hge : t₀ ≤ tk - tb (xk, 0) vk := not_lt.mp h2
      have hnonneg : 0 ≤ tk - tb (xk, 0) vk := le_trans ht₀_nonneg hge
      simp only [cycleOneStep, cycleKernelIter_zero, h1, h2, hge, false_and, ↓reduceIte, zero_add]
      rw [← outgoingFlux_apply, ← dynamicalOutgoingFlux_apply]
      have hdom : (xk, (0 : ℝ)) ∈ halfSpaceInterior ∨
          ((xk, (0 : ℝ)).2 = 0 ∧ vk ∈ outgoingVelSet) := Or.inr ⟨rfl, hvk⟩
      exact hF.eq_wallMaxwellian_mul_outgoingFlux hnonneg hdom (hvb_in (xk, 0) vk hdom)
  · have hnot : ¬ (t₀ ≤ tk - tb (xk, 0) vk) :=
      not_le.mpr (by linarith [not_le.mp h1, htb_nonneg xk vk hvk])
    simp only [cycleOneStep, cycleKernelIter_zero, h1, hnot, and_false, ↓reduceIte,
      zero_mul, integral_zero, mul_zero, add_zero]

/-- Exact `k`-step stochastic-cycle expansion for dynamical mild Vlasov solutions. -/
theorem dynamical_stochasticCycle_expansion {F : ℝ → PeriodicHalfSpace → Vel3 → ℝ}
    (hF : IsDynamicalVlasovSol X V tb Θ F)
    (hvb_in : ∀ (y : PeriodicHalfSpace) (w : Vel3),
      y ∈ halfSpaceInterior ∨ (y.2 = 0 ∧ w ∈ outgoingVelSet) →
      cycleVb V tb y w ∈ incomingVelSet)
    (htb_nonneg : ∀ (y : PeriodicBoundary) (w : Vel3), w ∈ outgoingVelSet → 0 ≤ tb (y, 0) w)
    {t t₀ : ℝ} (ht₀_nonneg : 0 ≤ t₀) (ht₀_le : t₀ ≤ t)
    {x : PeriodicHalfSpace} {v : Vel3}
    (hdom : x ∈ halfSpaceInterior ∨ (x.2 = 0 ∧ v ∈ outgoingVelSet))
    (k : ℕ)
    (hint_term : ∀ i < k - 1,
      CycleKernelIntegrable X V tb Θ i
        (fun ti xi vi ↦ if ti - tb (xi, 0) vi < t₀ ∧ t₀ ≤ ti then
          F t₀ (X t₀ ti (xi, 0) vi) (V t₀ ti (xi, 0) vi) else 0)
        (t - tb x v) (cycleXb X tb x v))
    (hint_tail : ∀ i < k - 1,
      CycleKernelIntegrable X V tb Θ (i + 1)
        (fun tk xk vk ↦ if t₀ ≤ tk then F tk (xk, 0) vk else 0)
        (t - tb x v) (cycleXb X tb x v)) :
    F t x v =
      (if t - tb x v < t₀ then F t₀ (X t₀ t x v) (V t₀ t x v) else 0) +
      wallMaxwellian (Θ (cycleXb X tb x v)) (cycleVb V tb x v) *
        (∑ i ∈ Finset.range (k - 1),
          cycleKernelIter X V tb Θ i
            (fun ti xi vi ↦ if ti - tb (xi, 0) vi < t₀ ∧ t₀ ≤ ti then
              F t₀ (X t₀ ti (xi, 0) vi) (V t₀ ti (xi, 0) vi) else 0)
            (t - tb x v) (cycleXb X tb x v) +
          cycleKernelIter X V tb Θ (k - 1)
            (fun tk xk vk ↦ if t₀ ≤ tk then F tk (xk, 0) vk else 0)
            (t - tb x v) (cycleXb X tb x v)) := by
  have hexp := cycleKernelIter_expand_of_split X V tb Θ
    (fun tk xk vk hvk ↦
      dynamical_tail_pointwise_split hF hvb_in htb_nonneg ht₀_nonneg tk xk hvk)
    (t - tb x v) (cycleXb X tb x v) (k - 1) hint_term hint_tail
  rw [← hexp, cycleKernelIter_zero]
  by_cases hlt : t - tb x v < t₀
  · have hnot : ¬ (t₀ ≤ t - tb x v) := not_le.mpr hlt
    simp only [hlt, hnot, ↓reduceIte, zero_mul, integral_zero, mul_zero, add_zero]
    exact hF.char_inv ht₀_nonneg hlt ht₀_le
  · have hge : t₀ ≤ t - tb x v := not_lt.mp hlt
    have hnonneg : 0 ≤ t - tb x v := le_trans ht₀_nonneg hge
    simp only [hlt, hge, ↓reduceIte, zero_add]
    rw [← outgoingFlux_apply, ← dynamicalOutgoingFlux_apply]
    exact hF.eq_wallMaxwellian_mul_outgoingFlux hnonneg hdom (hvb_in x v hdom)

end BounceExpansion

/-! ### 4. Speed Conservation and Cycle-Measure Sandwich Estimates -/

section CycleMeasureBounds

variable {X : ℝ → ℝ → PeriodicHalfSpace → Vel3 → PeriodicHalfSpace}
  {V : ℝ → ℝ → PeriodicHalfSpace → Vel3 → Vel3}
  {tb : PeriodicHalfSpace → Vel3 → ℝ}

/-- Under speed conservation along boundary-to-boundary characteristics, the wall Maxwellian
evaluated at `cycleVb` equals the wall Maxwellian evaluated at `v`. -/
theorem wallMaxwellian_cycleVb_eq (Θ : PeriodicBoundary → ℝ) (x₁ : PeriodicBoundary) {v : Vel3}
    (hnorm : ‖cycleVb V tb (x₁, 0) v‖ = ‖v‖) :
    wallMaxwellian (Θ (cycleXb X tb (x₁, 0) v)) (cycleVb V tb (x₁, 0) v) =
      wallMaxwellian (Θ (cycleXb X tb (x₁, 0) v)) v :=
  wallMaxwellian_eq_of_norm_eq (Θ (cycleXb X tb (x₁, 0) v)) hnorm

/-- In the isothermal regime `Θ ≡ θ > 0` with boundary speed conservation, the cycle transition
kernel defines a probability density on `outgoingVelSet`. -/
theorem integral_outgoingVelSet_wallMaxwellian_cycleVb_const {θ : ℝ} (hθ : 0 < θ)
    (x₁ : PeriodicBoundary)
    (hnorm : ∀ v ∈ outgoingVelSet, ‖cycleVb V tb (x₁, 0) v‖ = ‖v‖) :
    ∫ v in outgoingVelSet,
      wallMaxwellian θ (cycleVb V tb (x₁, 0) v) * inner ℝ outwardNormal3 v = 1 := by
  rw [setIntegral_congr_fun measurableSet_outgoingVelSet
    (fun v hv ↦ by rw [wallMaxwellian_eq_of_norm_eq θ (hnorm v hv)])]
  exact integral_outgoingVelSet_wallMaxwellian_mul hθ

/-- Integrability of the non-isothermal stochastic-cycle measure density on `outgoingVelSet` under
speed conservation and measurability of `cycleXb`. -/
theorem integrableOn_outgoingVelSet_cycleSigma {Θ : PeriodicBoundary → ℝ} {a b : ℝ}
    (hΘ : IsWallTemperature Θ a b) (x₁ : PeriodicBoundary)
    (hnorm : ∀ v ∈ outgoingVelSet, ‖cycleVb V tb (x₁, 0) v‖ = ‖v‖)
    (hmeas : Measurable (cycleXb X tb (x₁, 0))) :
    IntegrableOn
      (fun v ↦
        wallMaxwellian (Θ (cycleXb X tb (x₁, 0) v)) (cycleVb V tb (x₁, 0) v) *
          inner ℝ outwardNormal3 v)
      outgoingVelSet := by
  refine (integrableOn_outgoingVelSet_wallMaxwellian_comp hΘ hmeas).congr_fun
    (fun v hv ↦ ?_) measurableSet_outgoingVelSet
  dsimp only; rw [wallMaxwellian_cycleVb_eq Θ x₁ (hnorm v hv)]

/-- Upper bound `b² / a²` on the total non-isothermal stochastic-cycle measure over
`outgoingVelSet`. -/
theorem integral_outgoingVelSet_cycleSigma_le {Θ : PeriodicBoundary → ℝ} {a b : ℝ}
    (hΘ : IsWallTemperature Θ a b) (x₁ : PeriodicBoundary)
    (hnorm : ∀ v ∈ outgoingVelSet, ‖cycleVb V tb (x₁, 0) v‖ = ‖v‖)
    (hmeas : Measurable (cycleXb X tb (x₁, 0))) :
    ∫ v in outgoingVelSet,
      wallMaxwellian (Θ (cycleXb X tb (x₁, 0) v)) (cycleVb V tb (x₁, 0) v) *
        inner ℝ outwardNormal3 v ≤
      b ^ 2 / a ^ 2 := by
  rw [setIntegral_congr_fun measurableSet_outgoingVelSet
    (fun v hv ↦ by rw [wallMaxwellian_cycleVb_eq Θ x₁ (hnorm v hv)])]
  exact integral_outgoingVelSet_wallMaxwellian_comp_le hΘ hmeas

/-- Specialization of `integral_outgoingVelSet_cycleSigma_le` to `b² ≤ 2 a²`, yielding `≤ 2`. -/
theorem integral_outgoingVelSet_cycleSigma_le_two {Θ : PeriodicBoundary → ℝ} {a b : ℝ}
    (hΘ : IsWallTemperature Θ a b) (hab : b ^ 2 ≤ 2 * a ^ 2) (x₁ : PeriodicBoundary)
    (hnorm : ∀ v ∈ outgoingVelSet, ‖cycleVb V tb (x₁, 0) v‖ = ‖v‖)
    (hmeas : Measurable (cycleXb X tb (x₁, 0))) :
    ∫ v in outgoingVelSet,
      wallMaxwellian (Θ (cycleXb X tb (x₁, 0) v)) (cycleVb V tb (x₁, 0) v) *
        inner ℝ outwardNormal3 v ≤
      2 :=
  (integral_outgoingVelSet_cycleSigma_le hΘ x₁ hnorm hmeas).trans
    ((div_le_iff₀ (sq_pos_of_pos hΘ.lower_pos)).mpr hab)

/-- Lower bound `a² / b²` on the total non-isothermal stochastic-cycle measure over
`outgoingVelSet`. -/
theorem integral_outgoingVelSet_cycleSigma_ge {Θ : PeriodicBoundary → ℝ} {a b : ℝ}
    (hΘ : IsWallTemperature Θ a b) (x₁ : PeriodicBoundary)
    (hnorm : ∀ v ∈ outgoingVelSet, ‖cycleVb V tb (x₁, 0) v‖ = ‖v‖)
    (hmeas : Measurable (cycleXb X tb (x₁, 0))) :
    a ^ 2 / b ^ 2 ≤
      ∫ v in outgoingVelSet,
        wallMaxwellian (Θ (cycleXb X tb (x₁, 0) v)) (cycleVb V tb (x₁, 0) v) *
          inner ℝ outwardNormal3 v := by
  rw [setIntegral_congr_fun measurableSet_outgoingVelSet
    (fun v hv ↦ by rw [wallMaxwellian_cycleVb_eq Θ x₁ (hnorm v hv)])]
  exact integral_outgoingVelSet_wallMaxwellian_comp_ge hΘ hmeas

end CycleMeasureBounds

/-! ### 5. Magnetic Phase-Separated Velocity Sets, Residual Measure, and Exponential Weight -/

/-- Outgoing velocities whose magnetic cyclotron phase `B₃ t_b(v)` stays `ε`-bounded away from
integer multiples of `2 π`. -/
public def magGoodVelSet (B₃ ε : ℝ) (tb : Vel3 → ℝ) : Set Vel3 :=
  {v ∈ outgoingVelSet |
    ∃ k : ℕ, (ε + 2 * k * Real.pi) / B₃ ≤ tb v ∧
      tb v ≤ (2 * Real.pi - ε + 2 * k * Real.pi) / B₃}

/-- Definitional characterization of `magGoodVelSet`. -/
theorem magGoodVelSet_def (B₃ ε : ℝ) (tb : Vel3 → ℝ) :
    magGoodVelSet B₃ ε tb =
      {v ∈ outgoingVelSet |
        ∃ k : ℕ, (ε + 2 * k * Real.pi) / B₃ ≤ tb v ∧
          tb v ≤ (2 * Real.pi - ε + 2 * k * Real.pi) / B₃} := by rfl

/-- Membership characterization of `magGoodVelSet`. -/
@[simp]
theorem mem_magGoodVelSet_iff (B₃ ε : ℝ) (tb : Vel3 → ℝ) (v : Vel3) :
    v ∈ magGoodVelSet B₃ ε tb ↔
      v 2 < 0 ∧
      ∃ k : ℕ, (ε + 2 * k * Real.pi) / B₃ ≤ tb v ∧
        tb v ≤ (2 * Real.pi - ε + 2 * k * Real.pi) / B₃ := by
  simp [magGoodVelSet_def]

/-- `magGoodVelSet` is contained in `outgoingVelSet`. -/
theorem magGoodVelSet_subset_outgoingVelSet (B₃ ε : ℝ) (tb : Vel3 → ℝ) :
    magGoodVelSet B₃ ε tb ⊆ outgoingVelSet := fun _ hv ↦ hv.1

/-- Measurability of `magGoodVelSet` for measurable exit time `tb`. -/
theorem measurableSet_magGoodVelSet {B₃ ε : ℝ} {tb : Vel3 → ℝ} (htb : Measurable tb) :
    MeasurableSet (magGoodVelSet B₃ ε tb) := by
  have hset : magGoodVelSet B₃ ε tb = outgoingVelSet ∩
      ⋃ k : ℕ, tb ⁻¹' Set.Icc ((ε + 2 * k * Real.pi) / B₃)
        ((2 * Real.pi - ε + 2 * k * Real.pi) / B₃) := by
    ext v; simp [magGoodVelSet_def, Set.mem_Icc]
  rw [hset]
  exact measurableSet_outgoingVelSet.inter
    (MeasurableSet.iUnion fun _ ↦ measurableSet_Icc.preimage htb)

/-- Outgoing velocities whose magnetic cyclotron phase `B₃ t_b(v)` lies within `ε` of an integer
multiple of `2 π`. -/
public def magBadVelSet (B₃ ε : ℝ) (tb : Vel3 → ℝ) : Set Vel3 :=
  {v ∈ outgoingVelSet |
    ∃ k : ℕ, (-ε + 2 * k * Real.pi) / B₃ ≤ tb v ∧
      tb v ≤ (ε + 2 * k * Real.pi) / B₃}

/-- Definitional characterization of `magBadVelSet`. -/
theorem magBadVelSet_def (B₃ ε : ℝ) (tb : Vel3 → ℝ) :
    magBadVelSet B₃ ε tb =
      {v ∈ outgoingVelSet |
        ∃ k : ℕ, (-ε + 2 * k * Real.pi) / B₃ ≤ tb v ∧
          tb v ≤ (ε + 2 * k * Real.pi) / B₃} := by rfl

/-- Membership characterization of `magBadVelSet`. -/
@[simp]
theorem mem_magBadVelSet_iff (B₃ ε : ℝ) (tb : Vel3 → ℝ) (v : Vel3) :
    v ∈ magBadVelSet B₃ ε tb ↔
      v 2 < 0 ∧
      ∃ k : ℕ, (-ε + 2 * k * Real.pi) / B₃ ≤ tb v ∧
        tb v ≤ (ε + 2 * k * Real.pi) / B₃ := by
  simp [magBadVelSet_def]

/-- `magBadVelSet` is contained in `outgoingVelSet`. -/
theorem magBadVelSet_subset_outgoingVelSet (B₃ ε : ℝ) (tb : Vel3 → ℝ) :
    magBadVelSet B₃ ε tb ⊆ outgoingVelSet := fun _ hv ↦ hv.1

/-- Measurability of `magBadVelSet` for measurable exit time `tb`. -/
theorem measurableSet_magBadVelSet {B₃ ε : ℝ} {tb : Vel3 → ℝ} (htb : Measurable tb) :
    MeasurableSet (magBadVelSet B₃ ε tb) := by
  have hset : magBadVelSet B₃ ε tb = outgoingVelSet ∩
      ⋃ k : ℕ, tb ⁻¹' Set.Icc ((-ε + 2 * k * Real.pi) / B₃)
        ((ε + 2 * k * Real.pi) / B₃) := by
    ext v; simp [magBadVelSet_def, Set.mem_Icc]
  rw [hset]
  exact measurableSet_outgoingVelSet.inter
    (MeasurableSet.iUnion fun _ ↦ measurableSet_Icc.preimage htb)

/-- Every outgoing velocity with nonnegative exit time belongs to `magGoodVelSet ∪ magBadVelSet`
whenever `0 < B₃` and `0 ≤ ε`. -/
theorem outgoingVelSet_subset_magGood_union_magBad
    {B₃ ε : ℝ} {tb : Vel3 → ℝ} (hB₃ : 0 < B₃) (hε : 0 ≤ ε)
    (htb : ∀ v ∈ outgoingVelSet, 0 ≤ tb v) :
    outgoingVelSet ⊆ magGoodVelSet B₃ ε tb ∪ magBadVelSet B₃ ε tb := by
  intro v hv
  have h2pi : 0 < 2 * Real.pi := by positivity
  set θ : ℝ := B₃ * tb v
  set k : ℕ := ⌊θ / (2 * Real.pi)⌋₊
  have hlo : 2 * (k : ℝ) * Real.pi ≤ θ := by
    have h := (le_div_iff₀ h2pi).mp (Nat.floor_le (div_nonneg
      (mul_nonneg (le_of_lt hB₃) (htb v hv)) (le_of_lt h2pi)))
    linarith
  have hhi : θ < 2 * Real.pi + 2 * (k : ℝ) * Real.pi := by
    have h := (div_lt_iff₀ h2pi).mp (Nat.lt_floor_add_one (θ / (2 * Real.pi)))
    linarith
  by_cases h1 : θ ≤ ε + 2 * (k : ℝ) * Real.pi
  · exact Or.inr ⟨hv, k, (div_le_iff₀ hB₃).mpr (by linarith), (le_div_iff₀ hB₃).mpr (by linarith)⟩
  · by_cases h2 : θ ≤ 2 * Real.pi - ε + 2 * (k : ℝ) * Real.pi
    · exact Or.inl ⟨hv, k, (div_le_iff₀ hB₃).mpr (by linarith),
        (le_div_iff₀ hB₃).mpr (by linarith)⟩
    · refine Or.inr ⟨hv, k + 1, ?_, ?_⟩
      · rw [Nat.cast_succ]; exact (div_le_iff₀ hB₃).mpr (by linarith)
      · rw [Nat.cast_succ]; exact (le_div_iff₀ hB₃).mpr (by linarith)

section ResidualMeasure

variable (X : ℝ → ℝ → PeriodicHalfSpace → Vel3 → PeriodicHalfSpace)
  (V : ℝ → ℝ → PeriodicHalfSpace → Vel3 → Vel3)
  (tb : PeriodicHalfSpace → Vel3 → ℝ)
  (Θ : PeriodicBoundary → ℝ)

/-- Iterated `i`-bounce residual stochastic-cycle measure
`∫_{∏_{j=0}^{i-1} V_j} 1_{0 < t_i ≤ t} dσ_{i-1} ⋯ dσ_0`, expressed via `cycleKernelIter`. -/
public noncomputable def residualMeasureIter : ℕ → ℝ → PeriodicBoundary → ℝ
  | 0, t, _ => if 0 < t then 1 else 0
  | i + 1, t, x =>
      cycleKernelIter X V tb Θ i
        (fun t' x' v' ↦
          wallMaxwellian (Θ (cycleXb X tb (x', 0) v')) (cycleVb V tb (x', 0) v') *
            if 0 < t' - tb (x', 0) v' ∧ t' - tb (x', 0) v' ≤ t then 1 else 0)
        t x

/-- Base case `i = 0` of `residualMeasureIter`. -/
@[simp]
theorem residualMeasureIter_zero (t : ℝ) (x : PeriodicBoundary) :
    residualMeasureIter X V tb Θ 0 t x = if 0 < t then 1 else 0 := by rfl

/-- Recursive definition at `i + 1` of `residualMeasureIter`. -/
theorem residualMeasureIter_succ (i : ℕ) (t : ℝ) (x : PeriodicBoundary) :
    residualMeasureIter X V tb Θ (i + 1) t x =
      cycleKernelIter X V tb Θ i
        (fun t' x' v' ↦
          wallMaxwellian (Θ (cycleXb X tb (x', 0) v')) (cycleVb V tb (x', 0) v') *
            if 0 < t' - tb (x', 0) v' ∧ t' - tb (x', 0) v' ≤ t then 1 else 0)
        t x := by rfl

/-- Nonnegativity of `residualMeasureIter`. -/
theorem residualMeasureIter_nonneg (i : ℕ) (t : ℝ) (x : PeriodicBoundary) :
    0 ≤ residualMeasureIter X V tb Θ i t x := by
  cases i with
  | zero => rw [residualMeasureIter_zero]; split_ifs <;> norm_num
  | succ i =>
      rw [residualMeasureIter_succ]
      refine cycleKernelIter_nonneg X V tb Θ i (fun _ _ _ _ ↦ ?_) t x
      exact mul_nonneg (wallMaxwellian_nonneg _ _) (by split_ifs <;> norm_num)

end ResidualMeasure

section ResidualMeasureProps

variable {X : ℝ → ℝ → PeriodicHalfSpace → Vel3 → PeriodicHalfSpace}
  {V : ℝ → ℝ → PeriodicHalfSpace → Vel3 → Vel3}
  {tb : PeriodicHalfSpace → Vel3 → ℝ}

private theorem cycleKernelIter_residual_drop_upper (Θ : PeriodicBoundary → ℝ)
    (htb_nonneg : ∀ (y : PeriodicBoundary) (w : Vel3), w ∈ outgoingVelSet → 0 ≤ tb (y, 0) w)
    (m : ℕ) {t₀ T : ℝ} (ht₀ : t₀ ≤ T) (x₀ : PeriodicBoundary) :
    cycleKernelIter X V tb Θ m
      (fun t' x' v' ↦
        wallMaxwellian (Θ (cycleXb X tb (x', 0) v')) (cycleVb V tb (x', 0) v') *
          if 0 < t' - tb (x', 0) v' ∧ t' - tb (x', 0) v' ≤ T then 1 else 0)
      t₀ x₀ =
    cycleKernelIter X V tb Θ m
      (fun t' x' v' ↦
        wallMaxwellian (Θ (cycleXb X tb (x', 0) v')) (cycleVb V tb (x', 0) v') *
          if 0 < t' - tb (x', 0) v' then 1 else 0)
      t₀ x₀ := by
  induction m generalizing t₀ x₀ with
  | zero =>
      rw [cycleKernelIter_zero, cycleKernelIter_zero]
      refine setIntegral_congr_fun measurableSet_outgoingVelSet fun v₀ hv₀ ↦ ?_
      have hle : t₀ - tb (x₀, 0) v₀ ≤ T := by linarith [htb_nonneg x₀ v₀ hv₀]
      simp [hle]
  | succ m ih =>
      rw [cycleKernelIter_succ, cycleKernelIter_succ]
      refine setIntegral_congr_fun measurableSet_outgoingVelSet fun v₀ hv₀ ↦ ?_
      rw [ih (by linarith [htb_nonneg x₀ v₀ hv₀])]

/-- Under nonnegative boundary exit times, `residualMeasureIter` satisfies the one-step Markov
integral recurrence. -/
theorem residualMeasureIter_succ_eq_integral (Θ : PeriodicBoundary → ℝ)
    (htb_nonneg : ∀ (y : PeriodicBoundary) (w : Vel3), w ∈ outgoingVelSet → 0 ≤ tb (y, 0) w)
    (i : ℕ) (t : ℝ) (x : PeriodicBoundary) :
    residualMeasureIter X V tb Θ (i + 1) t x =
      ∫ v in outgoingVelSet,
        (wallMaxwellian (Θ (cycleXb X tb (x, 0) v)) (cycleVb V tb (x, 0) v) *
          inner ℝ outwardNormal3 v) *
        residualMeasureIter X V tb Θ i (t - tb (x, 0) v) (cycleXb X tb (x, 0) v) := by
  cases i with
  | zero =>
      rw [residualMeasureIter_succ, cycleKernelIter_zero]
      refine setIntegral_congr_fun measurableSet_outgoingVelSet fun v hv ↦ ?_
      have hle : t - tb (x, 0) v ≤ t := by linarith [htb_nonneg x v hv]
      simp only [residualMeasureIter_zero, hle, and_true]; ring
  | succ i =>
      rw [residualMeasureIter_succ,
        cycleKernelIter_residual_drop_upper Θ htb_nonneg (i + 1) le_rfl x,
        cycleKernelIter_succ]
      refine setIntegral_congr_fun measurableSet_outgoingVelSet fun v _ ↦ ?_
      rw [residualMeasureIter_succ,
        cycleKernelIter_residual_drop_upper Θ htb_nonneg i le_rfl (cycleXb X tb (x, 0) v)]

/-- The residual measure vanishes identically for `t ≤ 0` when exit times are nonnegative. -/
theorem residualMeasureIter_eq_zero_of_nonpos (Θ : PeriodicBoundary → ℝ)
    (htb_nonneg : ∀ (y : PeriodicBoundary) (w : Vel3), w ∈ outgoingVelSet → 0 ≤ tb (y, 0) w)
    (i : ℕ) {t : ℝ} (ht : t ≤ 0) (x : PeriodicBoundary) :
    residualMeasureIter X V tb Θ i t x = 0 := by
  induction i generalizing t x with
  | zero =>
      rw [residualMeasureIter_zero]
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr ht h)
  | succ i ih =>
      rw [residualMeasureIter_succ_eq_integral Θ htb_nonneg,
        setIntegral_congr_fun measurableSet_outgoingVelSet fun v hv ↦ by
          rw [ih (by linarith [htb_nonneg x v hv]), mul_zero],
        integral_zero]

/-- Joint strong measurability of `(t, x) ↦ residualMeasureIter X V tb Θ i t x` under speed
conservation and joint measurability of the boundary-hit maps. -/
theorem stronglyMeasurable_residualMeasureIter {Θ : PeriodicBoundary → ℝ} {a b : ℝ}
    (hΘ : IsWallTemperature Θ a b)
    (htb_nonneg : ∀ (y : PeriodicBoundary) (w : Vel3), w ∈ outgoingVelSet → 0 ≤ tb (y, 0) w)
    (hnorm : ∀ (y : PeriodicBoundary) (w : Vel3), w ∈ outgoingVelSet →
      ‖cycleVb V tb (y, 0) w‖ = ‖w‖)
    (htb_meas : Measurable (fun p : PeriodicBoundary × Vel3 ↦ tb (p.1, 0) p.2))
    (hxb_meas : Measurable (fun p : PeriodicBoundary × Vel3 ↦ cycleXb X tb (p.1, 0) p.2))
    (i : ℕ) :
    StronglyMeasurable (fun p : ℝ × PeriodicBoundary ↦ residualMeasureIter X V tb Θ i p.1 p.2) := by
  induction i with
  | zero =>
      have hmeas : Measurable (fun p : ℝ × PeriodicBoundary ↦ if 0 < p.1 then (1 : ℝ) else 0) :=
        Measurable.ite (measurableSet_Ioi.preimage measurable_fst) measurable_const measurable_const
      simpa only [residualMeasureIter_zero] using hmeas.stronglyMeasurable
  | succ i ih =>
      have heq : (fun p : ℝ × PeriodicBoundary ↦ residualMeasureIter X V tb Θ (i + 1) p.1 p.2) =
          fun p ↦ ∫ v in outgoingVelSet,
            (wallMaxwellian (Θ (cycleXb X tb (p.2, 0) v)) v * inner ℝ outwardNormal3 v) *
            residualMeasureIter X V tb Θ i (p.1 - tb (p.2, 0) v) (cycleXb X tb (p.2, 0) v) := by
        ext p; rw [residualMeasureIter_succ_eq_integral Θ htb_nonneg]
        exact setIntegral_congr_fun measurableSet_outgoingVelSet fun v hv ↦ by
          rw [wallMaxwellian_cycleVb_eq Θ p.2 (hnorm p.2 v hv)]
      rw [heq]
      have hproj : Measurable (fun q : (ℝ × PeriodicBoundary) × Vel3 ↦ (q.1.2, q.2)) :=
        (measurable_snd.comp measurable_fst).prodMk measurable_snd
      have hxb := hxb_meas.comp hproj
      have htb := htb_meas.comp hproj
      have hθ := hΘ.measurable.comp hxb
      have hμ : Measurable (fun q : (ℝ × PeriodicBoundary) × Vel3 ↦
          wallMaxwellian (Θ (cycleXb X tb (q.1.2, 0) q.2)) q.2) := by
        simp only [wallMaxwellian_apply]
        exact ((measurable_const.mul (hθ.pow_const 2)).inv).mul
          (Real.measurable_exp.comp
            ((((continuous_norm.measurable.comp measurable_snd).pow_const 2).div
              (measurable_const.mul hθ)).neg))
      have hin : Measurable (fun q : (ℝ × PeriodicBoundary) × Vel3 ↦
          inner ℝ outwardNormal3 q.2) :=
        (continuous_const.inner continuous_id).measurable.comp measurable_snd
      have hrec := ih.measurable.comp (((measurable_fst.comp measurable_fst).sub htb).prodMk hxb)
      exact ((hμ.mul hin).mul hrec).stronglyMeasurable.integral_prod_right'

/-- Uniform geometric upper bound `residualMeasureIter X V tb Θ i t x ≤ (b² / a²)ⁱ` for the
`i`-bounce residual stochastic-cycle measure. -/
theorem residualMeasureIter_le_pow {Θ : PeriodicBoundary → ℝ} {a b : ℝ}
    (hΘ : IsWallTemperature Θ a b)
    (htb_nonneg : ∀ (y : PeriodicBoundary) (w : Vel3), w ∈ outgoingVelSet → 0 ≤ tb (y, 0) w)
    (hnorm : ∀ (y : PeriodicBoundary) (w : Vel3), w ∈ outgoingVelSet →
      ‖cycleVb V tb (y, 0) w‖ = ‖w‖)
    (htb_meas : Measurable (fun p : PeriodicBoundary × Vel3 ↦ tb (p.1, 0) p.2))
    (hxb_meas : Measurable (fun p : PeriodicBoundary × Vel3 ↦ cycleXb X tb (p.1, 0) p.2))
    (i : ℕ) (t : ℝ) (x : PeriodicBoundary) :
    residualMeasureIter X V tb Θ i t x ≤ (b ^ 2 / a ^ 2) ^ i := by
  induction i generalizing t x with
  | zero => rw [residualMeasureIter_zero, pow_zero]; split_ifs <;> norm_num
  | succ i ih =>
      rw [residualMeasureIter_succ_eq_integral Θ htb_nonneg]
      let σ : Vel3 → ℝ := fun v ↦
        wallMaxwellian (Θ (cycleXb X tb (x, 0) v)) (cycleVb V tb (x, 0) v) *
          inner ℝ outwardNormal3 v
      let r : Vel3 → ℝ := fun v ↦
        residualMeasureIter X V tb Θ i (t - tb (x, 0) v) (cycleXb X tb (x, 0) v)
      have hxb_x : Measurable (cycleXb X tb (x, 0)) :=
        hxb_meas.comp (measurable_const.prodMk measurable_id)
      have htb_x : Measurable (fun v : Vel3 ↦ tb (x, 0) v) :=
        htb_meas.comp (measurable_const.prodMk measurable_id)
      have hσ_int : IntegrableOn σ outgoingVelSet :=
        integrableOn_outgoingVelSet_cycleSigma hΘ x (hnorm x) hxb_x
      have hdom_int : IntegrableOn (fun v ↦ (b ^ 2 / a ^ 2) ^ i * σ v) outgoingVelSet :=
        hσ_int.const_mul _
      have hr_meas : Measurable r :=
        (stronglyMeasurable_residualMeasureIter hΘ htb_nonneg hnorm htb_meas hxb_meas
          i).measurable.comp ((measurable_const.sub htb_x).prodMk hxb_x)
      have hσ_nn : ∀ v ∈ outgoingVelSet, 0 ≤ σ v := fun v hv ↦
        mul_nonneg (wallMaxwellian_nonneg _ _) (le_of_lt (by simpa [outgoingVelSet_def] using hv))
      have hlhs_int : IntegrableOn (fun v ↦ σ v * r v) outgoingVelSet := by
        refine hdom_int.mono' (hσ_int.aestronglyMeasurable.mul hr_meas.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_outgoingVelSet] with v hv
        have hnn : 0 ≤ σ v * r v :=
          mul_nonneg (hσ_nn v hv) (residualMeasureIter_nonneg X V tb Θ i _ _)
        rw [Real.norm_of_nonneg hnn, mul_comm]
        exact mul_le_mul_of_nonneg_right (ih _ _) (hσ_nn v hv)
      have hpow_nn : 0 ≤ (b ^ 2 / a ^ 2) ^ i := by
        have ha := hΘ.lower_pos; have hb := hΘ.upper_pos; positivity
      calc
        ∫ v in outgoingVelSet, σ v * r v
            ≤ ∫ v in outgoingVelSet, (b ^ 2 / a ^ 2) ^ i * σ v :=
              setIntegral_mono_on hlhs_int hdom_int measurableSet_outgoingVelSet fun v hv ↦ by
                rw [mul_comm ((b ^ 2 / a ^ 2) ^ i)]
                exact mul_le_mul_of_nonneg_left (ih _ _) (hσ_nn v hv)
        _ = (b ^ 2 / a ^ 2) ^ i * ∫ v in outgoingVelSet, σ v := integral_const_mul _ _
        _ ≤ (b ^ 2 / a ^ 2) ^ i * (b ^ 2 / a ^ 2) :=
              mul_le_mul_of_nonneg_left
                (integral_outgoingVelSet_cycleSigma_le hΘ x (hnorm x) hxb_x) hpow_nn
        _ = (b ^ 2 / a ^ 2) ^ (i + 1) := (pow_succ _ _).symm

end ResidualMeasureProps

/-- Exponential time or energy weight `exp(δ τ)`. -/
public noncomputable def expWeight (δ τ : ℝ) : ℝ :=
  Real.exp (δ * τ)

/-- Definitional characterization of `expWeight`. -/
theorem expWeight_def (δ : ℝ) : expWeight δ = fun τ : ℝ ↦ Real.exp (δ * τ) := by rfl

/-- Pointwise evaluation of `expWeight`. -/
@[simp]
theorem expWeight_apply (δ τ : ℝ) : expWeight δ τ = Real.exp (δ * τ) := by rfl

/-- Value of `expWeight` at `τ = 0`. -/
theorem expWeight_zero (δ : ℝ) : expWeight δ 0 = 1 := by simp [expWeight_apply]

/-- Value of `expWeight` at rate `δ = 0`. -/
theorem expWeight_zero_left (τ : ℝ) : expWeight 0 τ = 1 := by simp [expWeight_apply]

/-- Strict positivity of `expWeight`. -/
theorem expWeight_pos (δ τ : ℝ) : 0 < expWeight δ τ := Real.exp_pos _

/-- Nonnegativity of `expWeight`. -/
theorem expWeight_nonneg (δ τ : ℝ) : 0 ≤ expWeight δ τ := Real.exp_nonneg _

/-- Multiplicativity of `expWeight` in its second argument. -/
theorem expWeight_add (δ τ₁ τ₂ : ℝ) :
    expWeight δ (τ₁ + τ₂) = expWeight δ τ₁ * expWeight δ τ₂ := by
  rw [expWeight_apply, expWeight_apply, expWeight_apply, mul_add, Real.exp_add]

/-- Quotient law of `expWeight` for differences. -/
theorem expWeight_sub (δ τ₁ τ₂ : ℝ) :
    expWeight δ (τ₁ - τ₂) = expWeight δ τ₁ / expWeight δ τ₂ := by
  rw [expWeight_apply, expWeight_apply, expWeight_apply, mul_sub, Real.exp_sub]

/-- Derivative of `τ ↦ expWeight δ τ`. -/
theorem hasDerivAt_expWeight (δ τ : ℝ) :
    HasDerivAt (expWeight δ) (δ * expWeight δ τ) τ := by
  rw [expWeight_def]
  have h1 : HasDerivAt (fun s : ℝ ↦ δ * s) δ τ := by
    simpa using (hasDerivAt_id τ).const_mul δ
  simpa [mul_comm] using h1.exp

/-- Continuity of `τ ↦ expWeight δ τ`. -/
theorem continuous_expWeight (δ : ℝ) : Continuous (expWeight δ) := by
  rw [expWeight_def]; fun_prop

/-- Measurability of `τ ↦ expWeight δ τ`. -/
theorem measurable_expWeight (δ : ℝ) : Measurable (expWeight δ) :=
  (continuous_expWeight δ).measurable

end KineticTransport
