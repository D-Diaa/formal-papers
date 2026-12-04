module

public import PaperLib.Analysis.PDE.Vlasov.MagneticPhaseCOV
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Magnetic Velocity-to-Boundary Change of Variables

Velocity-to-boundary-and-time maps, explicit inverses away from `Real.cos (B₃ * t) = 1`, Fréchet
derivatives, exact Jacobian determinants, local bijectivity, and Lebesgue and Bochner
change-of-variables formulas on lattice-indexed and cycle-truncated velocity branches for
three-dimensional kinetic transport under a constant vertical magnetic field `B = (0, 0, B₃)` and
downward gravity `(0, 0, -g)`.

## Main declarations

- Velocity-to-boundary-and-time maps, branches, and inverses:
  `KineticTransport.magVelToBdryTime`, `KineticTransport.magVelToFwdBdryTime`,
  `KineticTransport.magVelBranch`, `KineticTransport.magFwdVelBranch`,
  `KineticTransport.magBdryTimeToVel`, `KineticTransport.magFwdBdryTimeToVel`,
  `KineticTransport.magVelToBdryTimeDeriv`.
- Inverse identities, derivatives, Jacobians, and local bijectivity:
  `KineticTransport.magBdryTimeToVel_leftInv`, `KineticTransport.magBdryTimeToVel_mem_outgoing`,
  `KineticTransport.magBdryTimeToVel_rightInv`, `KineticTransport.magFwdBdryTimeToVel_leftInv`,
  `KineticTransport.magFwdBdryTimeToVel_mem_incoming`,
  `KineticTransport.magFwdBdryTimeToVel_rightInv`,
  `KineticTransport.hasFDerivAt_magVelToBdryTime`,
  `KineticTransport.abs_det_fderiv_magVelToBdryTime`,
  `KineticTransport.abs_det_fderiv_magVelToBdryTime_ten`,
  `KineticTransport.abs_det_fderiv_magVelToFwdBdryTime`,
  `KineticTransport.abs_det_fderiv_magVelToFwdBdryTime_ten`,
  `KineticTransport.magVelToBdryTime_local_bijective`,
  `KineticTransport.magVelToFwdBdryTime_local_bijective`.
- Lattice-branch and cycle COV (`g > 0` and `g = 10`):
  `KineticTransport.magCycleVelBranch_cov_lintegral`,
  `KineticTransport.magCycleVelBranch_cov_lintegral_ten`,
  `KineticTransport.magCycleVelBranch_cov_integral`,
  `KineticTransport.magCycleVelBranch_cov_integral_ten`,
  `KineticTransport.magVelBranch_cov_lintegral`,
  `KineticTransport.magVelBranch_cov_lintegral_ten`,
  `KineticTransport.magVelBranch_cov_integral`,
  `KineticTransport.magVelBranch_cov_integral_ten`,
  `KineticTransport.magFwdVelBranch_cov_lintegral`,
  `KineticTransport.magFwdVelBranch_cov_lintegral_ten`,
  `KineticTransport.magFwdVelBranch_cov_integral`,
  `KineticTransport.magFwdVelBranch_cov_integral_ten`.
-/

public section

open MeasureTheory Set Filter
open scoped Topology Real

namespace KineticTransport

/-! ### 1. Auxiliary Coordinate Equivalences and Measure-Theoretic Helpers -/

private noncomputable def vel3ToProdEquiv : Vel3 ≃ᵐ (ℝ × ℝ) × ℝ :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2)).trans
    (MeasurableEquiv.prodComm.trans
      (MeasurableEquiv.finTwoArrow.prodCongr (MeasurableEquiv.refl ℝ)))

private theorem measurePreserving_vel3ToProdEquiv :
    MeasurePreserving vel3ToProdEquiv volume volume :=
  ((volume_preserving_finTwoArrow ℝ).prod (MeasurePreserving.id volume)).comp
    (Measure.measurePreserving_swap.comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))))

private theorem vel3ToProdEquiv_apply (v : Vel3) : vel3ToProdEquiv v = ((v 0, v 1), v 2) := rfl

private noncomputable def reflVertVelCLM : Vel3 →L[ℝ] Vel3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![v 0, v 1, -v 2]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

private theorem integral_mul_of_lintegral_cov {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {S : Set α} (hS : MeasurableSet S)
    {Φ : α → β} (hΦ : Measurable Φ) {w : α → ℝ} (hw : Measurable w) (hw_nn : ∀ a, 0 ≤ w a)
    (hcov : ∀ {h : β → ENNReal}, Measurable h →
      ∫⁻ a in S, h (Φ a) * ENNReal.ofReal (w a) ∂μ = ∫⁻ b, h b ∂ν)
    {f : β → ℝ} (hf : Integrable f ν) :
    IntegrableOn (fun a ↦ f (Φ a) * w a) S μ ∧ ∫ a in S, f (Φ a) * w a ∂μ = ∫ b, f b ∂ν := by
  have hwm : Measurable (fun a ↦ ENNReal.ofReal (w a)) := ENNReal.measurable_ofReal.comp hw
  have hfin : ∀ᵐ a ∂(μ.restrict S), ENNReal.ofReal (w a) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hmap : Measure.map Φ ((μ.restrict S).withDensity fun a ↦ ENNReal.ofReal (w a)) = ν := by
    ext s hs
    rw [Measure.map_apply hΦ hs, withDensity_apply _ (hΦ hs), ← lintegral_indicator (hΦ hs),
      show ∫⁻ a in S, (Φ ⁻¹' s).indicator (fun a ↦ ENNReal.ofReal (w a)) a ∂μ =
        ∫⁻ a in S, s.indicator (fun _ ↦ (1 : ENNReal)) (Φ a) * ENNReal.ofReal (w a) ∂μ from
        setLIntegral_congr_fun hS fun a _ ↦ by by_cases h : Φ a ∈ s <;> simp [h],
      hcov (measurable_const.indicator hs), lintegral_indicator hs, setLIntegral_one]
  refine ⟨((integrable_withDensity_iff hwm hfin).mp
      ((integrable_map_measure (hmap.symm ▸ hf.aestronglyMeasurable) hΦ.aemeasurable).mp
        (hmap.symm ▸ hf))).congr (Filter.Eventually.of_forall fun a ↦ by
      dsimp only [Function.comp_apply]; rw [ENNReal.toReal_ofReal (hw_nn a)]), ?_⟩
  rw [← hmap, integral_map hΦ.aemeasurable (hmap.symm ▸ hf.aestronglyMeasurable),
    integral_withDensity_eq_integral_toReal_smul hwm hfin]
  exact integral_congr_ae (Filter.Eventually.of_forall fun a ↦ by
    dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hw_nn a), mul_comm])

/-! ### 2. Velocity-to-Boundary-and-Time Maps and Lattice Branches -/

/-- Backward velocity-to-boundary-and-time map `(magXbCover, magBackwardExitTime)` from `x₃ = 0`. -/
public noncomputable def magVelToBdryTime (g B₃ : ℝ) (x : Pos3) (v : Vel3) : (Fin 2 → ℝ) × ℝ :=
  (fun i ↦ magXbCover g B₃ x v ⟨i.1, by omega⟩, magBackwardExitTime g 0 v)

/-- Definitional characterization of `magVelToBdryTime`. -/
theorem magVelToBdryTime_def (g B₃ : ℝ) (x : Pos3) :
    magVelToBdryTime g B₃ x =
      fun v ↦ (fun i ↦ magXbCover g B₃ x v ⟨i.1, by omega⟩, magBackwardExitTime g 0 v) := by rfl

@[simp]
theorem magVelToBdryTime_apply (g B₃ : ℝ) (x : Pos3) (v : Vel3) :
    magVelToBdryTime g B₃ x v =
      (fun i ↦ magXbCover g B₃ x v ⟨i.1, by omega⟩, magBackwardExitTime g 0 v) := by rfl

/-- Forward velocity-to-boundary-and-time map `(magXfCover, magForwardExitTime)` from `x₃ = 0`. -/
public noncomputable def magVelToFwdBdryTime (g B₃ : ℝ) (x : Pos3) (v : Vel3) :
    (Fin 2 → ℝ) × ℝ :=
  (fun i ↦ magXfCover g B₃ x v ⟨i.1, by omega⟩, magForwardExitTime g 0 v)

/-- Definitional characterization of `magVelToFwdBdryTime`. -/
theorem magVelToFwdBdryTime_def (g B₃ : ℝ) (x : Pos3) :
    magVelToFwdBdryTime g B₃ x =
      fun v ↦ (fun i ↦ magXfCover g B₃ x v ⟨i.1, by omega⟩, magForwardExitTime g 0 v) := by rfl

@[simp]
theorem magVelToFwdBdryTime_apply (g B₃ : ℝ) (x : Pos3) (v : Vel3) :
    magVelToFwdBdryTime g B₃ x v =
      (fun i ↦ magXfCover g B₃ x v ⟨i.1, by omega⟩, magForwardExitTime g 0 v) := by rfl

/-- Outgoing velocities whose backward boundary landing point lies in `[m, m + 1) × [n, n + 1)`. -/
public def magVelBranch (g B₃ : ℝ) (x : Pos3) (m n : ℤ) : Set Vel3 :=
  {v ∈ outgoingVelSet |
    (fun i : Fin 2 ↦ magXbCover g B₃ x v ⟨i.1, by omega⟩ - ![(m : ℝ), (n : ℝ)] i) ∈ unitSquare}

/-- Definitional characterization of `magVelBranch`. -/
theorem magVelBranch_def (g B₃ : ℝ) (x : Pos3) (m n : ℤ) :
    magVelBranch g B₃ x m n = {v ∈ outgoingVelSet |
      (fun i : Fin 2 ↦ magXbCover g B₃ x v ⟨i.1, by omega⟩ - ![(m : ℝ), (n : ℝ)] i) ∈
        unitSquare} := by rfl

@[simp]
theorem mem_magVelBranch_iff (g B₃ : ℝ) (x : Pos3) (m n : ℤ) (v : Vel3) :
    v ∈ magVelBranch g B₃ x m n ↔ v ∈ outgoingVelSet ∧
      (fun i : Fin 2 ↦ magXbCover g B₃ x v ⟨i.1, by omega⟩ - ![(m : ℝ), (n : ℝ)] i) ∈
        unitSquare := by exact Iff.rfl

/-- Incoming velocities whose forward boundary landing point lies in `[m, m + 1) × [n, n + 1)`. -/
public def magFwdVelBranch (g B₃ : ℝ) (x : Pos3) (m n : ℤ) : Set Vel3 :=
  {v ∈ incomingVelSet |
    (fun i : Fin 2 ↦ magXfCover g B₃ x v ⟨i.1, by omega⟩ - ![(m : ℝ), (n : ℝ)] i) ∈ unitSquare}

/-- Definitional characterization of `magFwdVelBranch`. -/
theorem magFwdVelBranch_def (g B₃ : ℝ) (x : Pos3) (m n : ℤ) :
    magFwdVelBranch g B₃ x m n = {v ∈ incomingVelSet |
      (fun i : Fin 2 ↦ magXfCover g B₃ x v ⟨i.1, by omega⟩ - ![(m : ℝ), (n : ℝ)] i) ∈
        unitSquare} := by rfl

@[simp]
theorem mem_magFwdVelBranch_iff (g B₃ : ℝ) (x : Pos3) (m n : ℤ) (v : Vel3) :
    v ∈ magFwdVelBranch g B₃ x m n ↔ v ∈ incomingVelSet ∧
      (fun i : Fin 2 ↦ magXfCover g B₃ x v ⟨i.1, by omega⟩ - ![(m : ℝ), (n : ℝ)] i) ∈
        unitSquare := by exact Iff.rfl

/-- Explicit inverse of `magVelToBdryTime g B₃ x` away from `Real.cos (B₃ * p.2) = 1`. -/
public noncomputable def magBdryTimeToVel (g B₃ : ℝ) (x : Pos3) (p : (Fin 2 → ℝ) × ℝ) : Vel3 :=
  WithLp.toLp 2 ![
    (B₃ / (2 - 2 * Real.cos (B₃ * p.2))) *
      (-Real.sin (B₃ * p.2) * (p.1 0 - x 0) - (1 - Real.cos (B₃ * p.2)) * (p.1 1 - x 1)),
    (B₃ / (2 - 2 * Real.cos (B₃ * p.2))) *
      ((1 - Real.cos (B₃ * p.2)) * (p.1 0 - x 0) - Real.sin (B₃ * p.2) * (p.1 1 - x 1)),
    -(g / 2) * p.2]

/-- Definitional characterization of `magBdryTimeToVel`. -/
theorem magBdryTimeToVel_def (g B₃ : ℝ) (x : Pos3) :
    magBdryTimeToVel g B₃ x = fun p ↦ WithLp.toLp 2 ![
      (B₃ / (2 - 2 * Real.cos (B₃ * p.2))) *
        (-Real.sin (B₃ * p.2) * (p.1 0 - x 0) - (1 - Real.cos (B₃ * p.2)) * (p.1 1 - x 1)),
      (B₃ / (2 - 2 * Real.cos (B₃ * p.2))) *
        ((1 - Real.cos (B₃ * p.2)) * (p.1 0 - x 0) - Real.sin (B₃ * p.2) * (p.1 1 - x 1)),
      -(g / 2) * p.2] := by rfl

@[simp]
theorem magBdryTimeToVel_apply (g B₃ : ℝ) (x : Pos3) (p : (Fin 2 → ℝ) × ℝ) (i : Fin 3) :
    magBdryTimeToVel g B₃ x p i = (![
      (B₃ / (2 - 2 * Real.cos (B₃ * p.2))) *
        (-Real.sin (B₃ * p.2) * (p.1 0 - x 0) - (1 - Real.cos (B₃ * p.2)) * (p.1 1 - x 1)),
      (B₃ / (2 - 2 * Real.cos (B₃ * p.2))) *
        ((1 - Real.cos (B₃ * p.2)) * (p.1 0 - x 0) - Real.sin (B₃ * p.2) * (p.1 1 - x 1)),
      -(g / 2) * p.2] : Fin 3 → ℝ) i := by rfl

/-- Explicit inverse of `magVelToFwdBdryTime g B₃ x` away from `Real.cos (B₃ * p.2) = 1`. -/
public noncomputable def magFwdBdryTimeToVel (g B₃ : ℝ) (x : Pos3) (p : (Fin 2 → ℝ) × ℝ) : Vel3 :=
  WithLp.toLp 2 ![
    (B₃ / (2 - 2 * Real.cos (B₃ * p.2))) *
      (Real.sin (B₃ * p.2) * (p.1 0 - x 0) - (1 - Real.cos (B₃ * p.2)) * (p.1 1 - x 1)),
    (B₃ / (2 - 2 * Real.cos (B₃ * p.2))) *
      ((1 - Real.cos (B₃ * p.2)) * (p.1 0 - x 0) + Real.sin (B₃ * p.2) * (p.1 1 - x 1)),
    (g / 2) * p.2]

/-- Definitional characterization of `magFwdBdryTimeToVel`. -/
theorem magFwdBdryTimeToVel_def (g B₃ : ℝ) (x : Pos3) :
    magFwdBdryTimeToVel g B₃ x = fun p ↦ WithLp.toLp 2 ![
      (B₃ / (2 - 2 * Real.cos (B₃ * p.2))) *
        (Real.sin (B₃ * p.2) * (p.1 0 - x 0) - (1 - Real.cos (B₃ * p.2)) * (p.1 1 - x 1)),
      (B₃ / (2 - 2 * Real.cos (B₃ * p.2))) *
        ((1 - Real.cos (B₃ * p.2)) * (p.1 0 - x 0) + Real.sin (B₃ * p.2) * (p.1 1 - x 1)),
      (g / 2) * p.2] := by rfl

@[simp]
theorem magFwdBdryTimeToVel_apply (g B₃ : ℝ) (x : Pos3) (p : (Fin 2 → ℝ) × ℝ) (i : Fin 3) :
    magFwdBdryTimeToVel g B₃ x p i = (![
      (B₃ / (2 - 2 * Real.cos (B₃ * p.2))) *
        (Real.sin (B₃ * p.2) * (p.1 0 - x 0) - (1 - Real.cos (B₃ * p.2)) * (p.1 1 - x 1)),
      (B₃ / (2 - 2 * Real.cos (B₃ * p.2))) *
        ((1 - Real.cos (B₃ * p.2)) * (p.1 0 - x 0) + Real.sin (B₃ * p.2) * (p.1 1 - x 1)),
      (g / 2) * p.2] : Fin 3 → ℝ) i := by rfl

/-- Explicit Fréchet derivative of `magVelToBdryTime g B₃ x` at an outgoing velocity `v`. -/
public noncomputable def magVelToBdryTimeDeriv (g B₃ : ℝ) (v : Vel3) :
    Vel3 →L[ℝ] ((Fin 2 → ℝ) × ℝ) :=
  let θ := B₃ * (-2 * v 2 / g)
  LinearMap.toContinuousLinearMap
    { toFun := fun d ↦
        (![(-Real.sin θ / B₃) * d 0 + ((1 - Real.cos θ) / B₃) * d 1 +
            ((-2 / g) * (v 1 * Real.sin θ - v 0 * Real.cos θ)) * d 2,
          (-(1 - Real.cos θ) / B₃) * d 0 + (-Real.sin θ / B₃) * d 1 +
            ((2 / g) * (v 0 * Real.sin θ + v 1 * Real.cos θ)) * d 2], (-2 / g) * d 2)
      map_add' := fun _ _ ↦ Prod.ext (by ext i; fin_cases i <;> simp <;> ring) (by simp; ring)
      map_smul' := fun _ _ ↦ Prod.ext (by ext i; fin_cases i <;> simp <;> ring) (by simp; ring) }

/-- Definitional characterization of `magVelToBdryTimeDeriv`. -/
theorem magVelToBdryTimeDeriv_def (g B₃ : ℝ) (v : Vel3) :
    (magVelToBdryTimeDeriv g B₃ v : Vel3 → ((Fin 2 → ℝ) × ℝ)) = fun d ↦
      let θ := B₃ * (-2 * v 2 / g)
      (![(-Real.sin θ / B₃) * d 0 + ((1 - Real.cos θ) / B₃) * d 1 +
          ((-2 / g) * (v 1 * Real.sin θ - v 0 * Real.cos θ)) * d 2,
        (-(1 - Real.cos θ) / B₃) * d 0 + (-Real.sin θ / B₃) * d 1 +
          ((2 / g) * (v 0 * Real.sin θ + v 1 * Real.cos θ)) * d 2], (-2 / g) * d 2) := by rfl

@[simp]
theorem magVelToBdryTimeDeriv_apply_fst (g B₃ : ℝ) (v d : Vel3) (i : Fin 2) :
    (magVelToBdryTimeDeriv g B₃ v d).1 i =
      (![(-Real.sin (B₃ * (-2 * v 2 / g)) / B₃) * d 0 +
          ((1 - Real.cos (B₃ * (-2 * v 2 / g))) / B₃) * d 1 +
          ((-2 / g) * (v 1 * Real.sin (B₃ * (-2 * v 2 / g)) -
            v 0 * Real.cos (B₃ * (-2 * v 2 / g)))) * d 2,
        (-(1 - Real.cos (B₃ * (-2 * v 2 / g))) / B₃) * d 0 +
          (-Real.sin (B₃ * (-2 * v 2 / g)) / B₃) * d 1 +
          ((2 / g) * (v 0 * Real.sin (B₃ * (-2 * v 2 / g)) +
            v 1 * Real.cos (B₃ * (-2 * v 2 / g)))) * d 2] : Fin 2 → ℝ) i := by rfl

@[simp]
theorem magVelToBdryTimeDeriv_apply_snd (g B₃ : ℝ) (v d : Vel3) :
    (magVelToBdryTimeDeriv g B₃ v d).2 = (-2 / g) * d 2 := by rfl

/-! ### 3. Inverse Identities, Fréchet Derivative, Jacobian, and Local Bijectivity -/

private noncomputable def reflHorizPos (x : Pos3) : Pos3 := WithLp.toLp 2 ![-x 0, -x 1, x 2]

private noncomputable def negHorizPairCLM : ((Fin 2 → ℝ) × ℝ) →L[ℝ] ((Fin 2 → ℝ) × ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ (-p.1, p.2)
      map_add' := fun _ _ ↦ Prod.ext (by ext i; simp; ring) rfl
      map_smul' := fun _ _ ↦ Prod.ext (by ext i; simp) rfl }

private theorem magVelToFwdBdryTime_eq_rev (g B₃ : ℝ) {x : Pos3} (hx : x 2 = 0) (v : Vel3) :
    magVelToFwdBdryTime g B₃ x v =
      negHorizPairCLM (magVelToBdryTime g (-B₃) (reflHorizPos x) (reflVertVelCLM v)) := by
  have hrx : (reflHorizPos x) 2 = 0 := hx
  have ht : magBackwardExitTime g 0 (reflVertVelCLM v) = magForwardExitTime g 0 v := by
    rw [magBackwardExitTime_apply, magForwardExitTime_apply]; simp [reflVertVelCLM]
  refine Prod.ext ?_ ht.symm
  ext i; fin_cases i
  · change magXfCover g B₃ x v 0 = -magXbCover g (-B₃) (reflHorizPos x) (reflVertVelCLM v) 0
    rw [magXfCover_apply, magCharPos_apply, hx, magXbCover_bdry_zero g (-B₃) hrx, ht]
    simp [reflHorizPos, reflVertVelCLM]; ring
  · change magXfCover g B₃ x v 1 = -magXbCover g (-B₃) (reflHorizPos x) (reflVertVelCLM v) 1
    rw [magXfCover_apply, magCharPos_apply, hx, magXbCover_bdry_one g (-B₃) hrx, ht]
    simp [reflHorizPos, reflVertVelCLM]; ring

private theorem magFwdBdryTimeToVel_eq_rev (g B₃ : ℝ) (x : Pos3) (p : (Fin 2 → ℝ) × ℝ) :
    magFwdBdryTimeToVel g B₃ x p =
      reflVertVelCLM (magBdryTimeToVel g (-B₃) (reflHorizPos x) (negHorizPairCLM p)) := by
  ext i; fin_cases i
  · change magFwdBdryTimeToVel g B₃ x p 0 = _
    simp [reflVertVelCLM, reflHorizPos, negHorizPairCLM]; ring
  · change magFwdBdryTimeToVel g B₃ x p 1 = _
    simp [reflVertVelCLM, reflHorizPos, negHorizPairCLM]; ring
  · change magFwdBdryTimeToVel g B₃ x p 2 = _; simp [reflVertVelCLM, negHorizPairCLM]

/-- `magBdryTimeToVel` is a left inverse of `magVelToBdryTime` on outgoing velocities away from
`Real.cos (B₃ * magBackwardExitTime g 0 v) = 1`. -/
theorem magBdryTimeToVel_leftInv {g B₃ : ℝ} (hg : 0 < g) (hB₃ : B₃ ≠ 0)
    {x : Pos3} (hx : x 2 = 0) {v : Vel3} (hv : v ∈ outgoingVelSet)
    (hcos : Real.cos (B₃ * magBackwardExitTime g 0 v) ≠ 1) :
    magBdryTimeToVel g B₃ x (magVelToBdryTime g B₃ x v) = v := by
  set tb := magBackwardExitTime g 0 v
  have hden : 2 - 2 * Real.cos (B₃ * tb) ≠ 0 := fun h ↦ hcos (by linarith)
  have h0 : magXbCover g B₃ x v 0 - x 0 =
      (v 1 / B₃) * (1 - Real.cos (B₃ * tb)) - (v 0 / B₃) * Real.sin (B₃ * tb) := by
    rw [magXbCover_bdry_zero g B₃ hx v]; ring
  have h1 : magXbCover g B₃ x v 1 - x 1 =
      -(v 0 / B₃) * (1 - Real.cos (B₃ * tb)) - (v 1 / B₃) * Real.sin (B₃ * tb) := by
    rw [magXbCover_bdry_one g B₃ hx v]; ring
  have htb : tb = -2 * v 2 / g := by
    simp only [tb]
    rw [magBackwardExitTime_bdry g hv, abs_of_neg ((mem_outgoingVelSet_iff v).mp hv)]; ring
  have hsc := Real.sin_sq_add_cos_sq (B₃ * tb)
  ext i; fin_cases i
  · change (B₃ / (2 - 2 * Real.cos (B₃ * tb))) * (-Real.sin (B₃ * tb) *
      (magXbCover g B₃ x v 0 - x 0) - (1 - Real.cos (B₃ * tb)) *
      (magXbCover g B₃ x v 1 - x 1)) = v 0
    rw [h0, h1]; field_simp [hB₃, hden]; linear_combination v 0 * hsc
  · change (B₃ / (2 - 2 * Real.cos (B₃ * tb))) * ((1 - Real.cos (B₃ * tb)) *
      (magXbCover g B₃ x v 0 - x 0) - Real.sin (B₃ * tb) * (magXbCover g B₃ x v 1 - x 1)) = v 1
    rw [h0, h1]; field_simp [hB₃, hden]; linear_combination v 1 * hsc
  · change -(g / 2) * tb = v 2; rw [htb]; field_simp [hg.ne']

/-- For `p.2 > 0` and `g > 0`, `magBdryTimeToVel g B₃ x p` is an outgoing velocity. -/
theorem magBdryTimeToVel_mem_outgoing {g : ℝ} (hg : 0 < g) (B₃ : ℝ) (x : Pos3)
    {p : (Fin 2 → ℝ) × ℝ} (hp : 0 < p.2) : magBdryTimeToVel g B₃ x p ∈ outgoingVelSet := by
  rw [mem_outgoingVelSet_iff, magBdryTimeToVel_apply]; simp; nlinarith

/-- `magBdryTimeToVel` is a right inverse of `magVelToBdryTime` for `p.2 > 0` away from
`Real.cos (B₃ * p.2) = 1`. -/
theorem magBdryTimeToVel_rightInv {g B₃ : ℝ} (hg : 0 < g) (hB₃ : B₃ ≠ 0)
    {x : Pos3} (hx : x 2 = 0) {p : (Fin 2 → ℝ) × ℝ} (hp : 0 < p.2)
    (hcos : Real.cos (B₃ * p.2) ≠ 1) :
    magVelToBdryTime g B₃ x (magBdryTimeToVel g B₃ x p) = p := by
  have htb : magBackwardExitTime g 0 (magBdryTimeToVel g B₃ x p) = p.2 := by
    rw [magBackwardExitTime_bdry g (magBdryTimeToVel_mem_outgoing hg B₃ x hp),
      magBdryTimeToVel_apply]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [abs_of_neg (by nlinarith)]; field_simp [hg.ne']
  have hden : 2 - 2 * Real.cos (B₃ * p.2) ≠ 0 := fun h ↦ hcos (by linarith)
  have hsc := Real.sin_sq_add_cos_sq (B₃ * p.2)
  refine Prod.ext ?_ htb
  ext i; fin_cases i
  · change magXbCover g B₃ x (magBdryTimeToVel g B₃ x p) 0 = p.1 0
    rw [magXbCover_bdry_zero g B₃ hx, htb]
    simp only [magBdryTimeToVel_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hB₃, hden]; linear_combination (p.1 0 - x 0) * hsc
  · change magXbCover g B₃ x (magBdryTimeToVel g B₃ x p) 1 = p.1 1
    rw [magXbCover_bdry_one g B₃ hx, htb]
    simp only [magBdryTimeToVel_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hB₃, hden]; linear_combination (p.1 1 - x 1) * hsc

/-- `magFwdBdryTimeToVel` is a left inverse of `magVelToFwdBdryTime` on incoming velocities away
from `Real.cos (B₃ * magForwardExitTime g 0 v) = 1`. -/
theorem magFwdBdryTimeToVel_leftInv {g B₃ : ℝ} (hg : 0 < g) (hB₃ : B₃ ≠ 0)
    {x : Pos3} (hx : x 2 = 0) {v : Vel3} (hv : v ∈ incomingVelSet)
    (hcos : Real.cos (B₃ * magForwardExitTime g 0 v) ≠ 1) :
    magFwdBdryTimeToVel g B₃ x (magVelToFwdBdryTime g B₃ x v) = v := by
  have hrx : (reflHorizPos x) 2 = 0 := hx
  have hv' : reflVertVelCLM v ∈ outgoingVelSet := by
    rw [mem_outgoingVelSet_iff]; simp [reflVertVelCLM, (mem_incomingVelSet_iff v).mp hv]
  have hcos' : Real.cos ((-B₃) * magBackwardExitTime g 0 (reflVertVelCLM v)) ≠ 1 := by
    rw [show magBackwardExitTime g 0 (reflVertVelCLM v) = magForwardExitTime g 0 v by
      rw [magBackwardExitTime_apply, magForwardExitTime_apply]; simp [reflVertVelCLM],
      neg_mul, Real.cos_neg]; exact hcos
  rw [magVelToFwdBdryTime_eq_rev g B₃ hx v, magFwdBdryTimeToVel_eq_rev,
    show negHorizPairCLM (negHorizPairCLM _) = _ from Prod.ext (neg_neg _) rfl,
    magBdryTimeToVel_leftInv hg (neg_ne_zero.mpr hB₃) hrx hv' hcos']
  ext i; fin_cases i <;> simp [reflVertVelCLM]

/-- For `p.2 > 0` and `g > 0`, `magFwdBdryTimeToVel g B₃ x p` is an incoming velocity. -/
theorem magFwdBdryTimeToVel_mem_incoming {g : ℝ} (hg : 0 < g) (B₃ : ℝ) (x : Pos3)
    {p : (Fin 2 → ℝ) × ℝ} (hp : 0 < p.2) : magFwdBdryTimeToVel g B₃ x p ∈ incomingVelSet := by
  rw [mem_incomingVelSet_iff, magFwdBdryTimeToVel_apply]; simp; nlinarith

/-- `magFwdBdryTimeToVel` is a right inverse of `magVelToFwdBdryTime` for `p.2 > 0` away from
`Real.cos (B₃ * p.2) = 1`. -/
theorem magFwdBdryTimeToVel_rightInv {g B₃ : ℝ} (hg : 0 < g) (hB₃ : B₃ ≠ 0)
    {x : Pos3} (hx : x 2 = 0) {p : (Fin 2 → ℝ) × ℝ} (hp : 0 < p.2)
    (hcos : Real.cos (B₃ * p.2) ≠ 1) :
    magVelToFwdBdryTime g B₃ x (magFwdBdryTimeToVel g B₃ x p) = p := by
  have hrx : (reflHorizPos x) 2 = 0 := hx
  rw [magVelToFwdBdryTime_eq_rev g B₃ hx, magFwdBdryTimeToVel_eq_rev]
  have hinv : reflVertVelCLM (reflVertVelCLM
      (magBdryTimeToVel g (-B₃) (reflHorizPos x) (negHorizPairCLM p))) =
      magBdryTimeToVel g (-B₃) (reflHorizPos x) (negHorizPairCLM p) := by
    ext i; fin_cases i <;> simp [reflVertVelCLM]
  rw [hinv, magBdryTimeToVel_rightInv hg (neg_ne_zero.mpr hB₃) hrx (p := negHorizPairCLM p) hp
    (by change Real.cos ((-B₃) * p.2) ≠ 1; rw [neg_mul, Real.cos_neg]; exact hcos)]
  exact Prod.ext (neg_neg _) rfl

private noncomputable def lin3DUpperCLM (a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₂ : ℝ) : Vel3 →L[ℝ] Vel3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun d ↦ WithLp.toLp 2
        ![a₀₀ * d 0 + a₀₁ * d 1 + a₀₂ * d 2, a₁₀ * d 0 + a₁₁ * d 1 + a₁₂ * d 2, a₂₂ * d 2]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }

private theorem det_lin3DUpperCLM (a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₂ : ℝ) :
    (lin3DUpperCLM a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₂).det = (a₀₀ * a₁₁ - a₀₁ * a₁₀) * a₂₂ := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  change LinearMap.det (lin3DUpperCLM a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₂ : Vel3 →ₗ[ℝ] Vel3) = _
  rw [← LinearMap.det_toMatrix b,
    show LinearMap.toMatrix b b (lin3DUpperCLM a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₂ : Vel3 →ₗ[ℝ] Vel3) =
      !![a₀₀, a₀₁, a₀₂; a₁₀, a₁₁, a₁₂; 0, 0, a₂₂] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [b, LinearMap.toMatrix_apply, lin3DUpperCLM],
    Matrix.det_fin_three]; simp; ring

/-- `magVelToBdryTime g B₃ x` is Fréchet differentiable at every outgoing velocity `v` with
derivative `magVelToBdryTimeDeriv g B₃ v`. -/
theorem hasFDerivAt_magVelToBdryTime {g B₃ : ℝ} (hg : 0 < g) (hB₃ : B₃ ≠ 0)
    {x : Pos3} (hx : x 2 = 0) {v : Vel3} (hv : v ∈ outgoingVelSet) :
    HasFDerivAt (magVelToBdryTime g B₃ x) (magVelToBdryTimeDeriv g B₃ v) v := by
  let p₀ : Vel3 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  let p₁ : Vel3 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 3)
  let p₂ : Vel3 →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  let θ : Vel3 → ℝ := fun w ↦ (-2 * B₃ / g) * p₂ w
  let f₀ : Vel3 → ℝ := ((fun w ↦ x 0 + B₃⁻¹ * p₁ w) - (fun w ↦ B₃⁻¹ * p₁ w) *
    fun w ↦ Real.cos (θ w)) - (fun w ↦ B₃⁻¹ * p₀ w) * fun w ↦ Real.sin (θ w)
  let f₁ : Vel3 → ℝ := (((fun _ ↦ x 1) - fun w ↦ B₃⁻¹ * p₀ w) + (fun w ↦ B₃⁻¹ * p₀ w) *
    fun w ↦ Real.cos (θ w)) - (fun w ↦ B₃⁻¹ * p₁ w) * fun w ↦ Real.sin (θ w)
  let F : Vel3 → (Fin 2 → ℝ) × ℝ :=
    fun w ↦ (fun i : Fin 2 ↦ if i = 0 then f₀ w else f₁ w, (-2 / g) * p₂ w)
  have heq : magVelToBdryTime g B₃ x =ᶠ[𝓝 v] F := by
    filter_upwards [isOpen_outgoingVelSet.mem_nhds hv] with w hw
    have htb : magBackwardExitTime g 0 w = -2 * w 2 / g := by
      rw [magBackwardExitTime_bdry g hw, abs_of_neg ((mem_outgoingVelSet_iff w).mp hw)]; ring
    have hθw : B₃ * magBackwardExitTime g 0 w = θ w := by
      rw [htb]; change _ = (-2 * B₃ / g) * w 2; ring
    refine Prod.ext ?_ (by change magBackwardExitTime g 0 w = (-2 / g) * w 2; rw [htb]; ring)
    ext i; fin_cases i
    · change magXbCover g B₃ x w 0 = f₀ w; rw [magXbCover_bdry_zero g B₃ hx w, hθw]
      change _ = x 0 + B₃⁻¹ * w 1 - B₃⁻¹ * w 1 * Real.cos (θ w) - B₃⁻¹ * w 0 * Real.sin (θ w); ring
    · change magXbCover g B₃ x w 1 = f₁ w; rw [magXbCover_bdry_one g B₃ hx w, hθw]
      change _ = x 1 - B₃⁻¹ * w 0 + B₃⁻¹ * w 0 * Real.cos (θ w) - B₃⁻¹ * w 1 * Real.sin (θ w); ring
  have hθ : HasFDerivAt θ ((-2 * B₃ / g) • p₂) v :=
    (p₂.hasFDerivAt (x := v)).const_mul (-2 * B₃ / g)
  have hcos := (Real.hasDerivAt_cos (θ v)).comp_hasFDerivAt v hθ
  have hsin := (Real.hasDerivAt_sin (θ v)).comp_hasFDerivAt v hθ
  have hp₀d : HasFDerivAt (fun w ↦ B₃⁻¹ * p₀ w) (B₃⁻¹ • p₀) v :=
    (p₀.hasFDerivAt (x := v)).const_mul B₃⁻¹
  have hp₁d : HasFDerivAt (fun w ↦ B₃⁻¹ * p₁ w) (B₃⁻¹ • p₁) v :=
    (p₁.hasFDerivAt (x := v)).const_mul B₃⁻¹
  have hF0 : HasFDerivAt f₀ _ v := ((hp₁d.const_add (x 0)).sub (hp₁d.mul hcos)).sub (hp₀d.mul hsin)
  have hF1 : HasFDerivAt f₁ _ v :=
    (((hasFDerivAt_const (x 1) v).sub hp₀d).add (hp₀d.mul hcos)).sub (hp₁d.mul hsin)
  let L₀ := B₃⁻¹ • p₁ - ((B₃⁻¹ * p₁ v) • (-Real.sin (θ v)) • (-2 * B₃ / g) • p₂ +
    Real.cos (θ v) • B₃⁻¹ • p₁) - ((B₃⁻¹ * p₀ v) • Real.cos (θ v) • (-2 * B₃ / g) • p₂ +
    Real.sin (θ v) • B₃⁻¹ • p₀)
  let L₁ := 0 - B₃⁻¹ • p₀ + ((B₃⁻¹ * p₀ v) • (-Real.sin (θ v)) • (-2 * B₃ / g) • p₂ +
    Real.cos (θ v) • B₃⁻¹ • p₀) - ((B₃⁻¹ * p₁ v) • Real.cos (θ v) • (-2 * B₃ / g) • p₂ +
    Real.sin (θ v) • B₃⁻¹ • p₁)
  have hF : HasFDerivAt F ((ContinuousLinearMap.pi fun i : Fin 2 ↦ if i = 0 then L₀ else L₁).prod
      ((-2 / g) • p₂)) v :=
    (hasFDerivAt_pi.mpr fun i : Fin 2 ↦ match i with | 0 => hF0 | 1 => hF1).prodMk
      ((p₂.hasFDerivAt (x := v)).const_mul (-2 / g))
  refine (hF.congr_of_eventuallyEq heq).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro d
  have hθv : θ v = B₃ * (-2 * v 2 / g) := by change (-2 * B₃ / g) * v 2 = _; ring
  refine Prod.ext ?_ (by simp [p₂])
  ext i; fin_cases i
  · change L₀ d = (magVelToBdryTimeDeriv g B₃ v d).1 0
    simp only [L₀, magVelToBdryTimeDeriv_apply_fst, Matrix.cons_val_zero, hθv, FunLike.coe_sub,
      FunLike.coe_add, FunLike.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change B₃⁻¹ * d 1 - (B₃⁻¹ * v 1 * (-Real.sin _ * (-2 * B₃ / g * d 2)) + Real.cos _ *
      (B₃⁻¹ * d 1)) - (B₃⁻¹ * v 0 * (Real.cos _ * (-2 * B₃ / g * d 2)) +
      Real.sin _ * (B₃⁻¹ * d 0)) = _
    field_simp [hg.ne', hB₃]; ring
  · change L₁ d = (magVelToBdryTimeDeriv g B₃ v d).1 1
    simp only [L₁, magVelToBdryTimeDeriv_apply_fst, Matrix.cons_val_one, Matrix.cons_val_zero, hθv,
      FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    change 0 - B₃⁻¹ * d 0 + (B₃⁻¹ * v 0 * (-Real.sin _ * (-2 * B₃ / g * d 2)) + Real.cos _ *
      (B₃⁻¹ * d 0)) - (B₃⁻¹ * v 1 * (Real.cos _ * (-2 * B₃ / g * d 2)) +
      Real.sin _ * (B₃⁻¹ * d 1)) = _
    field_simp [hg.ne', hB₃]; ring

/-- Explicit Jacobian determinant of `bdryTimeToVel3 ∘ magVelToBdryTime g B₃ x` on outgoing
velocities. -/
theorem abs_det_fderiv_magVelToBdryTime {g B₃ : ℝ} (hg : 0 < g) (hB₃ : B₃ ≠ 0)
    {x : Pos3} (hx : x 2 = 0) {v : Vel3} (hv : v ∈ outgoingVelSet) :
    |(fderiv ℝ (bdryTimeToVel3 ∘ magVelToBdryTime g B₃ x) v).det| =
      (2 - 2 * Real.cos (B₃ * magBackwardExitTime g 0 v)) / ((g / 2) * B₃ ^ 2) := by
  rw [(bdryTimeToVel3.hasFDerivAt.comp v (hasFDerivAt_magVelToBdryTime hg hB₃ hx hv)).fderiv]
  set θ := B₃ * (-2 * v 2 / g)
  have hθ : B₃ * magBackwardExitTime g 0 v = θ := by
    rw [magBackwardExitTime_bdry g hv, abs_of_neg ((mem_outgoingVelSet_iff v).mp hv)]
    simp only [θ]; ring
  have hclm : bdryTimeToVel3.toContinuousLinearMap.comp (magVelToBdryTimeDeriv g B₃ v) =
      lin3DUpperCLM (-Real.sin θ / B₃) ((1 - Real.cos θ) / B₃)
        ((-2 / g) * (v 1 * Real.sin θ - v 0 * Real.cos θ)) (-(1 - Real.cos θ) / B₃)
        (-Real.sin θ / B₃) ((2 / g) * (v 0 * Real.sin θ + v 1 * Real.cos θ)) (-2 / g) := by
    apply ContinuousLinearMap.ext; intro d; ext i; fin_cases i <;> simp [lin3DUpperCLM, θ]
  rw [hclm, det_lin3DUpperCLM, hθ]
  have hsc := Real.sin_sq_add_cos_sq θ
  have hval : ((-Real.sin θ / B₃) * (-Real.sin θ / B₃) -
      (1 - Real.cos θ) / B₃ * (-(1 - Real.cos θ) / B₃)) * (-2 / g) =
      -((2 - 2 * Real.cos θ) / ((g / 2) * B₃ ^ 2)) := by field_simp [hg.ne', hB₃]; nlinarith
  rw [hval, abs_neg, abs_of_nonneg (div_nonneg (by linarith [Real.cos_le_one θ]) (by positivity))]

/-- Specialization of `abs_det_fderiv_magVelToBdryTime` to `g = 10`. -/
theorem abs_det_fderiv_magVelToBdryTime_ten {B₃ : ℝ} (hB₃ : B₃ ≠ 0)
    {x : Pos3} (hx : x 2 = 0) {v : Vel3} (hv : v ∈ outgoingVelSet) :
    |(fderiv ℝ (bdryTimeToVel3 ∘ magVelToBdryTime 10 B₃ x) v).det| =
      (2 - 2 * Real.cos (B₃ * magBackwardExitTime 10 0 v)) / (5 * B₃ ^ 2) := by
  simpa [show (10 : ℝ) / 2 = 5 by norm_num] using
    abs_det_fderiv_magVelToBdryTime (g := 10) (by norm_num) hB₃ hx hv

private theorem hasFDerivAt_magVelToFwdBdryTime {g B₃ : ℝ} (hg : 0 < g) (hB₃ : B₃ ≠ 0)
    {x : Pos3} (hx : x 2 = 0) {v : Vel3} (hv : v ∈ incomingVelSet) :
    HasFDerivAt (magVelToFwdBdryTime g B₃ x) (negHorizPairCLM.comp
      ((magVelToBdryTimeDeriv g (-B₃) (reflVertVelCLM v)).comp reflVertVelCLM)) v := by
  have hrx : (reflHorizPos x) 2 = 0 := hx
  have hv' : reflVertVelCLM v ∈ outgoingVelSet := by
    rw [mem_outgoingVelSet_iff]; simp [reflVertVelCLM, (mem_incomingVelSet_iff v).mp hv]
  exact (negHorizPairCLM.hasFDerivAt.comp v ((hasFDerivAt_magVelToBdryTime hg
    (neg_ne_zero.mpr hB₃) hrx hv').comp v reflVertVelCLM.hasFDerivAt)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ magVelToFwdBdryTime_eq_rev g B₃ hx w)

/-- Explicit Jacobian determinant of `bdryTimeToVel3 ∘ magVelToFwdBdryTime g B₃ x` on incoming
velocities. -/
theorem abs_det_fderiv_magVelToFwdBdryTime {g B₃ : ℝ} (hg : 0 < g) (hB₃ : B₃ ≠ 0)
    {x : Pos3} (hx : x 2 = 0) {v : Vel3} (hv : v ∈ incomingVelSet) :
    |(fderiv ℝ (bdryTimeToVel3 ∘ magVelToFwdBdryTime g B₃ x) v).det| =
      (2 - 2 * Real.cos (B₃ * magForwardExitTime g 0 v)) / ((g / 2) * B₃ ^ 2) := by
  have hrx : (reflHorizPos x) 2 = 0 := hx
  have hv' : reflVertVelCLM v ∈ outgoingVelSet := by
    rw [mem_outgoingVelSet_iff]; simp [reflVertVelCLM, (mem_incomingVelSet_iff v).mp hv]
  rw [(bdryTimeToVel3.hasFDerivAt.comp v (hasFDerivAt_magVelToFwdBdryTime hg hB₃ hx hv)).fderiv]
  have hcomp : bdryTimeToVel3.toContinuousLinearMap.comp (negHorizPairCLM.comp
      ((magVelToBdryTimeDeriv g (-B₃) (reflVertVelCLM v)).comp reflVertVelCLM)) =
      (lin3DUpperCLM (-1) 0 0 0 (-1) 0 1).comp ((bdryTimeToVel3.toContinuousLinearMap.comp
        (magVelToBdryTimeDeriv g (-B₃) (reflVertVelCLM v))).comp
          (lin3DUpperCLM 1 0 0 0 1 0 (-1))) := by
    apply ContinuousLinearMap.ext; intro d; ext i
    fin_cases i <;> simp [lin3DUpperCLM, negHorizPairCLM, reflVertVelCLM]
  have hdm : ∀ A B : Vel3 →L[ℝ] Vel3, (A.comp B).det = A.det * B.det := fun A B ↦
    LinearMap.det_comp (A : Vel3 →ₗ[ℝ] Vel3) (B : Vel3 →ₗ[ℝ] Vel3)
  rw [hcomp, hdm, hdm, det_lin3DUpperCLM, det_lin3DUpperCLM]
  have hd_b := (bdryTimeToVel3.hasFDerivAt.comp (reflVertVelCLM v)
    (hasFDerivAt_magVelToBdryTime hg (neg_ne_zero.mpr hB₃) hrx hv')).fderiv
  have h1 : |(((-1 : ℝ) * (-1) - 0 * 0) * 1) * ((bdryTimeToVel3.toContinuousLinearMap.comp
      (magVelToBdryTimeDeriv g (-B₃) (reflVertVelCLM v))).det * ((1 * 1 - 0 * 0) * (-1)))| =
      |(fderiv ℝ (bdryTimeToVel3 ∘ magVelToBdryTime g (-B₃) (reflHorizPos x))
        (reflVertVelCLM v)).det| := by rw [hd_b]; simp [abs_neg]
  rw [h1, abs_det_fderiv_magVelToBdryTime hg (neg_ne_zero.mpr hB₃) hrx hv',
    show magBackwardExitTime g 0 (reflVertVelCLM v) = magForwardExitTime g 0 v by
      rw [magBackwardExitTime_apply, magForwardExitTime_apply]; simp [reflVertVelCLM],
    neg_mul, Real.cos_neg, neg_sq]

/-- Specialization of `abs_det_fderiv_magVelToFwdBdryTime` to `g = 10`. -/
theorem abs_det_fderiv_magVelToFwdBdryTime_ten {B₃ : ℝ} (hB₃ : B₃ ≠ 0)
    {x : Pos3} (hx : x 2 = 0) {v : Vel3} (hv : v ∈ incomingVelSet) :
    |(fderiv ℝ (bdryTimeToVel3 ∘ magVelToFwdBdryTime 10 B₃ x) v).det| =
      (2 - 2 * Real.cos (B₃ * magForwardExitTime 10 0 v)) / (5 * B₃ ^ 2) := by
  simpa [show (10 : ℝ) / 2 = 5 by norm_num] using
    abs_det_fderiv_magVelToFwdBdryTime (g := 10) (by norm_num) hB₃ hx hv

private theorem local_bijOn_of_inv {B₃ : ℝ} {Vdom : Set Vel3} (hVdom : IsOpen Vdom)
    {Ψ : Vel3 → (Fin 2 → ℝ) × ℝ} {Ψinv : (Fin 2 → ℝ) × ℝ → Vel3}
    (hτ_cont : Continuous (fun w : Vel3 ↦ (Ψ w).2)) (hτ_pos : ∀ w ∈ Vdom, 0 < (Ψ w).2)
    (hleft : ∀ w ∈ Vdom, Real.cos (B₃ * (Ψ w).2) ≠ 1 → Ψinv (Ψ w) = w)
    (hrmem : ∀ p : (Fin 2 → ℝ) × ℝ, 0 < p.2 → Real.cos (B₃ * p.2) ≠ 1 → Ψinv p ∈ Vdom)
    (hright : ∀ p : (Fin 2 → ℝ) × ℝ, 0 < p.2 → Real.cos (B₃ * p.2) ≠ 1 → Ψ (Ψinv p) = p)
    {v : Vel3} (hv : v ∈ Vdom) (hcos : Real.cos (B₃ * (Ψ v).2) ≠ 1) :
    ∃ U : Set Vel3, ∃ V : Set ((Fin 2 → ℝ) × ℝ), IsOpen U ∧ IsOpen V ∧ v ∈ U ∧
      Set.BijOn Ψ U V := by
  refine ⟨{w ∈ Vdom | Real.cos (B₃ * (Ψ w).2) ≠ 1},
    {p : (Fin 2 → ℝ) × ℝ | 0 < p.2 ∧ Real.cos (B₃ * p.2) ≠ 1},
    hVdom.inter (isClosed_singleton.preimage
      (Real.continuous_cos.comp (continuous_const.mul hτ_cont))).isOpen_compl,
    (isOpen_lt continuous_const continuous_snd).inter (isClosed_singleton.preimage
      (Real.continuous_cos.comp (continuous_const.mul continuous_snd))).isOpen_compl,
    ⟨hv, hcos⟩, fun w hw ↦ ⟨hτ_pos w hw.1, hw.2⟩,
    fun w₁ hw₁ w₂ hw₂ h ↦ by
      have := congrArg Ψinv h; rwa [hleft w₁ hw₁.1 hw₁.2, hleft w₂ hw₂.1 hw₂.2] at this,
    fun p hp ↦ ⟨Ψinv p, ⟨hrmem p hp.1 hp.2, by
      rw [congrArg Prod.snd (hright p hp.1 hp.2)]; exact hp.2⟩, hright p hp.1 hp.2⟩⟩

/-- Away from `Real.cos (B₃ * magBackwardExitTime g 0 v) = 1`, `magVelToBdryTime` is locally
bijective between open neighborhoods. -/
theorem magVelToBdryTime_local_bijective {g B₃ : ℝ} (hg : 0 < g) (hB₃ : B₃ ≠ 0)
    {x : Pos3} (hx : x 2 = 0) {v : Vel3} (hv : v ∈ outgoingVelSet)
    (hcos : Real.cos (B₃ * magBackwardExitTime g 0 v) ≠ 1) :
    ∃ U : Set Vel3, ∃ V : Set ((Fin 2 → ℝ) × ℝ), IsOpen U ∧ IsOpen V ∧ v ∈ U ∧
      Set.BijOn (magVelToBdryTime g B₃ x) U V :=
  local_bijOn_of_inv isOpen_outgoingVelSet
    ((continuous_magBackwardExitTime g).comp (continuous_const.prodMk continuous_id))
    (fun _ hw ↦ magBackwardExitTime_pos_of_outgoing hg hw)
    (fun _ hw hc ↦ magBdryTimeToVel_leftInv hg hB₃ hx hw hc)
    (fun _ hp _ ↦ magBdryTimeToVel_mem_outgoing hg B₃ x hp)
    (fun _ hp hc ↦ magBdryTimeToVel_rightInv hg hB₃ hx hp hc) hv hcos

/-- Away from `Real.cos (B₃ * magForwardExitTime g 0 v) = 1`, `magVelToFwdBdryTime` is locally
bijective between open neighborhoods. -/
theorem magVelToFwdBdryTime_local_bijective {g B₃ : ℝ} (hg : 0 < g) (hB₃ : B₃ ≠ 0)
    {x : Pos3} (hx : x 2 = 0) {v : Vel3} (hv : v ∈ incomingVelSet)
    (hcos : Real.cos (B₃ * magForwardExitTime g 0 v) ≠ 1) :
    ∃ U : Set Vel3, ∃ V : Set ((Fin 2 → ℝ) × ℝ), IsOpen U ∧ IsOpen V ∧ v ∈ U ∧
      Set.BijOn (magVelToFwdBdryTime g B₃ x) U V :=
  local_bijOn_of_inv isOpen_incomingVelSet
    ((continuous_magForwardExitTime g).comp (continuous_const.prodMk continuous_id))
    (fun _ hw ↦ magForwardExitTime_pos_of_incoming hg hw)
    (fun _ hw hc ↦ magFwdBdryTimeToVel_leftInv hg hB₃ hx hw hc)
    (fun _ hp _ ↦ magFwdBdryTimeToVel_mem_incoming hg B₃ x hp)
    (fun _ hp hc ↦ magFwdBdryTimeToVel_rightInv hg hB₃ hx hp hc) hv hcos

/-! ### 4. Lattice-Branch and Cycle Change-of-Variables Formulas -/

private theorem volume_cos_mul_eq_one {c : ℝ} (hc : c ≠ 0) :
    volume {t : ℝ | Real.cos (c * t) = 1} = 0 := by
  refine measure_mono_null (fun t ht ↦ ?_)
    ((Set.countable_range (fun k : ℤ ↦ (k : ℝ) * (2 * Real.pi) / c)).measure_zero volume)
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (c * t)).mp ht
  exact ⟨k, by change (k : ℝ) * (2 * Real.pi) / c = t; rw [hk, mul_div_cancel_left₀ _ hc]⟩

private theorem velBranch_cov_lintegral_gen {g B₃ : ℝ} (hg : 0 < g) (hB₃ : B₃ ≠ 0)
    {Vdom : Set Vel3} (hVdom : MeasurableSet Vdom)
    {Ψ : Vel3 → (Fin 2 → ℝ) × ℝ} (hΨ_meas : Measurable Ψ) {Ψinv : (Fin 2 → ℝ) × ℝ → Vel3}
    (hleft : ∀ v ∈ Vdom, Real.cos (B₃ * (Ψ v).2) ≠ 1 → Ψinv (Ψ v) = v)
    (hrmem : ∀ p : (Fin 2 → ℝ) × ℝ, 0 < p.2 → Real.cos (B₃ * p.2) ≠ 1 → Ψinv p ∈ Vdom)
    (hright : ∀ p : (Fin 2 → ℝ) × ℝ, 0 < p.2 → Real.cos (B₃ * p.2) ≠ 1 → Ψ (Ψinv p) = p)
    (hdiff : ∀ v ∈ Vdom, DifferentiableAt ℝ (bdryTimeToVel3 ∘ Ψ) v)
    (hdet : ∀ v ∈ Vdom, |(fderiv ℝ (bdryTimeToVel3 ∘ Ψ) v).det| =
      (2 - 2 * Real.cos (B₃ * (Ψ v).2)) / ((g / 2) * B₃ ^ 2))
    (hnullV : volume {v ∈ Vdom | Real.cos (B₃ * (Ψ v).2) = 1} = 0)
    (m n : ℤ) {I : Set ℝ} (hI_meas : MeasurableSet I) (hI_pos : I ⊆ Set.Ioi (0 : ℝ))
    (φ : Vel3 → ENNReal) :
    ∫⁻ v in {v ∈ Vdom |
        (fun i : Fin 2 ↦ (Ψ v).1 i - ![(m : ℝ), (n : ℝ)] i) ∈ unitSquare ∧ (Ψ v).2 ∈ I}, φ v =
      ∫⁻ p in unitSquare ×ˢ I,
        φ (Ψinv (fun i ↦ p.1 i + ![(m : ℝ), (n : ℝ)] i, p.2)) *
          ENNReal.ofReal ((g / 2) * B₃ ^ 2 / (2 - 2 * Real.cos (B₃ * p.2))) := by
  let shift : (Fin 2 → ℝ) × ℝ → (Fin 2 → ℝ) × ℝ :=
    fun p ↦ (fun i ↦ p.1 i + ![(m : ℝ), (n : ℝ)] i, p.2)
  let cShift : Vel3 := bdryTimeToVel3 (fun i ↦ ![(m : ℝ), (n : ℝ)] i, 0)
  let Φ : Vel3 → Vel3 := fun v ↦ bdryTimeToVel3 (Ψ v) - cShift
  let B : Set Vel3 := {v ∈ Vdom |
    (fun i : Fin 2 ↦ (Ψ v).1 i - ![(m : ℝ), (n : ℝ)] i) ∈ unitSquare ∧ (Ψ v).2 ∈ I}
  let Bgood : Set Vel3 := {v ∈ B | Real.cos (B₃ * (Ψ v).2) ≠ 1}
  let Q : Set ((Fin 2 → ℝ) × ℝ) := unitSquare ×ˢ I
  let Qgood : Set ((Fin 2 → ℝ) × ℝ) := {p ∈ Q | Real.cos (B₃ * p.2) ≠ 1}
  have hBgood_meas : MeasurableSet Bgood :=
    (hVdom.inter (((Measurable.of_eval fun i : Fin 2 ↦ ((measurable_pi_apply i).comp
      (measurable_fst.comp hΨ_meas)).sub measurable_const) measurableSet_unitSquare).inter
        ((measurable_snd.comp hΨ_meas) hI_meas))).inter
      ((isClosed_singleton.preimage (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).measurableSet.compl.preimage
          (measurable_snd.comp hΨ_meas))
  have hB_ae : (Bgood : Set Vel3) =ᵐ[volume] B := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun _ hv ↦ hv.2 hv.1.1) measure_empty, measure_mono_null
      (t := {v ∈ Vdom | Real.cos (B₃ * (Ψ v).2) = 1})
      (fun v hv ↦ ⟨hv.1.1, Classical.byContradiction fun hne ↦ hv.2 ⟨hv.1, hne⟩⟩) hnullV⟩
  have hQ_ae : (Qgood : Set ((Fin 2 → ℝ) × ℝ)) =ᵐ[volume] Q := by
    rw [ae_eq_set]
    have hnullQ : volume ((Set.univ : Set (Fin 2 → ℝ)) ×ˢ {t : ℝ | Real.cos (B₃ * t) = 1}) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, volume_cos_mul_eq_one hB₃, mul_zero]
    refine ⟨measure_mono_null (fun _ hp ↦ hp.2 hp.1.1) measure_empty, measure_mono_null
      (t := (Set.univ : Set (Fin 2 → ℝ)) ×ˢ {t : ℝ | Real.cos (B₃ * t) = 1})
      (fun p hp ↦ ⟨trivial, Classical.byContradiction fun hne ↦ hp.2 ⟨hp.1, hne⟩⟩) hnullQ⟩
  have hΦ_symm : ∀ v : Vel3,
      bdryTimeToVel3.symm (Φ v) = (fun i ↦ (Ψ v).1 i - ![(m : ℝ), (n : ℝ)] i, (Ψ v).2) := fun v ↦
    Prod.ext (by ext i; fin_cases i <;> simp [Φ, cShift]) (by simp [Φ, cShift])
  have himg : Φ '' Bgood = bdryTimeToVel3 '' Qgood := by
    ext q; constructor
    · rintro ⟨v, ⟨⟨_, hU, hI⟩, hcos⟩, rfl⟩
      exact ⟨bdryTimeToVel3.symm (Φ v), ⟨⟨by rwa [hΦ_symm], by rwa [hΦ_symm]⟩,
        by simpa [hΦ_symm] using hcos⟩, bdryTimeToVel3.apply_symm_apply _⟩
    · rintro ⟨p, ⟨⟨hpU, hpI⟩, hcos⟩, rfl⟩
      have hp0 := hI_pos hpI
      refine ⟨Ψinv (shift p), ⟨⟨hrmem (shift p) hp0 hcos,
        by simpa [hright (shift p) hp0 hcos, shift] using hpU,
        by simpa [hright (shift p) hp0 hcos, shift] using hpI⟩,
        by simpa [hright (shift p) hp0 hcos, shift] using hcos⟩, ?_⟩
      apply bdryTimeToVel3.symm.injective; rw [hΦ_symm, hright (shift p) hp0 hcos]
      exact Prod.ext (by ext i; simp [shift]) (by simp [shift])
  have hinj : Set.InjOn Φ Bgood := fun v₁ hv₁ v₂ hv₂ h ↦ by
    have h1 := congrArg bdryTimeToVel3.symm h; rw [hΦ_symm, hΦ_symm] at h1
    have hΨeq : Ψ v₁ = Ψ v₂ := Prod.ext
      (by ext i; have hi := congrFun (Prod.mk.inj h1).1 i; linarith) (Prod.mk.inj h1).2
    have := congrArg Ψinv hΨeq; rwa [hleft v₁ hv₁.1.1 hv₁.2, hleft v₂ hv₂.1.1 hv₂.2] at this
  let H : Vel3 → ENNReal := fun q ↦ φ (Ψinv (shift (bdryTimeToVel3.symm q))) *
    ENNReal.ofReal ((g / 2) * B₃ ^ 2 / (2 - 2 * Real.cos (B₃ * (bdryTimeToVel3.symm q).2)))
  have hcov : ∫⁻ q in Φ '' Bgood, H q =
      ∫⁻ v in Bgood, ENNReal.ofReal |(fderiv ℝ (bdryTimeToVel3 ∘ Ψ) v).det| * H (Φ v) :=
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hBgood_meas
      (fun v hv ↦ ((hdiff v hv.1.1).hasFDerivAt.sub_const cShift).hasFDerivWithinAt) hinj H
  rw [← setLIntegral_congr hB_ae, ← setLIntegral_congr hQ_ae]
  have hRHS : ∫⁻ v in Bgood, ENNReal.ofReal |(fderiv ℝ (bdryTimeToVel3 ∘ Ψ) v).det| * H (Φ v) =
      ∫⁻ v in Bgood, φ v := by
    refine setLIntegral_congr_fun hBgood_meas (fun v hv ↦ ?_)
    have hsh : shift (bdryTimeToVel3.symm (Φ v)) = Ψ v :=
      Prod.ext (by ext i; simp [hΦ_symm, shift]) (by simp [hΦ_symm, shift])
    have h1m : 0 < 1 - Real.cos (B₃ * (Ψ v).2) := by
      linarith [lt_of_le_of_ne (Real.cos_le_one (B₃ * (Ψ v).2)) hv.2]
    have hprod : ENNReal.ofReal ((2 - 2 * Real.cos (B₃ * (Ψ v).2)) / ((g / 2) * B₃ ^ 2)) *
        ENNReal.ofReal ((g / 2) * B₃ ^ 2 / (2 - 2 * Real.cos (B₃ * (Ψ v).2))) = 1 := by
      rw [← ENNReal.ofReal_mul (div_nonneg (by linarith) (by positivity)),
        show (2 - 2 * Real.cos (B₃ * (Ψ v).2)) / ((g / 2) * B₃ ^ 2) *
          ((g / 2) * B₃ ^ 2 / (2 - 2 * Real.cos (B₃ * (Ψ v).2))) = 1 by
          field_simp [hg.ne', hB₃, h1m.ne'], ENNReal.ofReal_one]
    change ENNReal.ofReal |(fderiv ℝ (bdryTimeToVel3 ∘ Ψ) v).det| *
      (φ (Ψinv (shift (bdryTimeToVel3.symm (Φ v)))) * ENNReal.ofReal ((g / 2) * B₃ ^ 2 /
        (2 - 2 * Real.cos (B₃ * (bdryTimeToVel3.symm (Φ v)).2)))) = φ v
    rw [hdet v hv.1.1, hsh, hleft v hv.1.1 hv.2, hΦ_symm, mul_left_comm, hprod, mul_one]
  have hLHS : ∫⁻ q in Φ '' Bgood, H q = ∫⁻ p in Qgood, φ (Ψinv (shift p)) *
      ENNReal.ofReal ((g / 2) * B₃ ^ 2 / (2 - 2 * Real.cos (B₃ * p.2))) := by
    rw [himg, ← measurePreserving_bdryTimeToVel3.setLIntegral_comp_preimage_emb
      bdryTimeToVel3.toHomeomorph.toMeasurableEquiv.measurableEmbedding H,
      bdryTimeToVel3.injective.preimage_image Qgood]
    simp only [H, ContinuousLinearEquiv.symm_apply_apply]
  rw [← hRHS, ← hcov, hLHS]

private theorem velBranch_cov_integral_gen {g B₃ : ℝ} (hg : 0 < g) (hB₃ : B₃ ≠ 0)
    {B : Set Vel3} {Q : Set ((Fin 2 → ℝ) × ℝ)} (hQ : MeasurableSet Q)
    {T : (Fin 2 → ℝ) × ℝ → Vel3} (hT : Measurable T)
    (hcov : ∀ φ : Vel3 → ENNReal, ∫⁻ v in B, φ v =
      ∫⁻ p in Q, φ (T p) * ENNReal.ofReal ((g / 2) * B₃ ^ 2 / (2 - 2 * Real.cos (B₃ * p.2))))
    {φ : Vel3 → ℝ} (hφ : IntegrableOn φ B) :
    ∫ v in B, φ v = ∫ p in Q, φ (T p) * ((g / 2) * B₃ ^ 2 / (2 - 2 * Real.cos (B₃ * p.2))) :=
  (integral_mul_of_lintegral_cov (μ := volume) (ν := volume.restrict B) hQ hT (by fun_prop)
    (fun p ↦ div_nonneg (by positivity) (by linarith [Real.cos_le_one (B₃ * p.2)]))
    (fun {h} _ ↦ (hcov h).symm) hφ).2.symm

private theorem measurable_magVelToBdryTime (g B₃ : ℝ) (x : Pos3) :
    Measurable (magVelToBdryTime g B₃ x) := by
  have hxc : Measurable (fun v : Vel3 ↦ magXbCover g B₃ x v) := by
    rw [show (fun v : Vel3 ↦ magXbCover g B₃ x v) =
      fun v ↦ magCharPos g B₃ (-magBackwardExitTime g (x 2) v) 0 x v by
        ext v i; exact magXbCover_apply g B₃ x v i]
    exact (continuous_magCharPos g B₃).measurable.comp
      ((((continuous_magBackwardExitTime g).measurable.comp
        (measurable_const.prodMk measurable_id)).neg.prodMk measurable_const).prodMk
        (measurable_const.prodMk measurable_id))
  exact (Measurable.of_eval fun i : Fin 2 ↦
    (EuclideanSpace.proj ⟨i.1, by omega⟩).continuous.measurable.comp hxc).prodMk
    ((continuous_magBackwardExitTime g).measurable.comp (measurable_const.prodMk measurable_id))

private theorem measurable_magVelToFwdBdryTime (g B₃ : ℝ) (x : Pos3) :
    Measurable (magVelToFwdBdryTime g B₃ x) := by
  have hxc : Measurable (fun v : Vel3 ↦ magXfCover g B₃ x v) := by
    rw [show (fun v : Vel3 ↦ magXfCover g B₃ x v) =
      fun v ↦ magCharPos g B₃ (magForwardExitTime g (x 2) v) 0 x v by
        ext v i; exact magXfCover_apply g B₃ x v i]
    exact (continuous_magCharPos g B₃).measurable.comp
      ((((continuous_magForwardExitTime g).measurable.comp
        (measurable_const.prodMk measurable_id)).prodMk measurable_const).prodMk
        (measurable_const.prodMk measurable_id))
  exact (Measurable.of_eval fun i : Fin 2 ↦
    (EuclideanSpace.proj ⟨i.1, by omega⟩).continuous.measurable.comp hxc).prodMk
    ((continuous_magForwardExitTime g).measurable.comp (measurable_const.prodMk measurable_id))

private theorem measurable_magBdryTimeToVel (g B₃ : ℝ) (x : Pos3) :
    Measurable (magBdryTimeToVel g B₃ x) := by
  have h0 : Measurable (fun p : (Fin 2 → ℝ) × ℝ ↦ p.1 0) :=
    (measurable_pi_apply (0 : Fin 2)).comp measurable_fst
  have h1 : Measurable (fun p : (Fin 2 → ℝ) × ℝ ↦ p.1 1) :=
    (measurable_pi_apply (1 : Fin 2)).comp measurable_fst
  rw [show magBdryTimeToVel g B₃ x = fun p ↦ (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
    (fun i : Fin 3 ↦ magBdryTimeToVel g B₃ x p i) by ext p i; rfl]
  refine (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp
    (Measurable.of_eval fun i : Fin 3 ↦ ?_)
  fin_cases i
  · simp only [Fin.zero_eta, magBdryTimeToVel_apply, Matrix.cons_val_zero]; fun_prop
  · simp only [Fin.mk_one, magBdryTimeToVel_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    fun_prop
  · change Measurable (fun p : (Fin 2 → ℝ) × ℝ ↦ magBdryTimeToVel g B₃ x p 2)
    simp only [magBdryTimeToVel_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    fun_prop

private theorem measurable_shift_inv {F : (Fin 2 → ℝ) × ℝ → Vel3} (hF : Measurable F) (m n : ℤ) :
    Measurable (fun p : (Fin 2 → ℝ) × ℝ ↦ F (fun i ↦ p.1 i + ![(m : ℝ), (n : ℝ)] i, p.2)) :=
  hF.comp ((Measurable.of_eval fun i : Fin 2 ↦
    ((measurable_pi_apply i).comp measurable_fst).add measurable_const).prodMk measurable_snd)

private theorem null_cos_vel {c : ℝ} (hc : c ≠ 0) {S : Set Vel3} {τ : Vel3 → ℝ} (B₃ : ℝ)
    (hτ : ∀ v ∈ S, B₃ * τ v = c * v 2) : volume {v ∈ S | Real.cos (B₃ * τ v) = 1} = 0 := by
  have hms : MeasurableSet {w : ℝ | Real.cos (c * w) = 1} :=
    (isClosed_singleton.preimage (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).measurableSet
  refine measure_mono_null (t := vel3ToProdEquiv ⁻¹'
      ((Set.univ : Set (ℝ × ℝ)) ×ˢ {w : ℝ | Real.cos (c * w) = 1}))
    (fun v ⟨hv, hcos⟩ ↦ ⟨trivial, by
      change Real.cos (c * (vel3ToProdEquiv v).2) = 1
      rw [vel3ToProdEquiv_apply, ← hτ v hv]; exact hcos⟩) ?_
  rw [measurePreserving_vel3ToProdEquiv.measure_preimage
    (MeasurableSet.univ.prod hms).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, volume_cos_mul_eq_one hc, mul_zero]

private theorem magVelBranch_cov_lintegral_I {g B₃ : ℝ} (hg : 0 < g) (hB₃ : B₃ ≠ 0)
    {x : Pos3} (hx : x 2 = 0) (m n : ℤ) {I : Set ℝ} (hI : MeasurableSet I)
    (hI_pos : I ⊆ Set.Ioi (0 : ℝ)) (φ : Vel3 → ENNReal) :
    ∫⁻ v in {v ∈ magVelBranch g B₃ x m n | magBackwardExitTime g 0 v ∈ I}, φ v =
      ∫⁻ p in unitSquare ×ˢ I,
        φ (magBdryTimeToVel g B₃ x (fun i ↦ p.1 i + ![(m : ℝ), (n : ℝ)] i, p.2)) *
          ENNReal.ofReal ((g / 2) * B₃ ^ 2 / (2 - 2 * Real.cos (B₃ * p.2))) := by
  rw [show {v ∈ magVelBranch g B₃ x m n | magBackwardExitTime g 0 v ∈ I} =
    {v ∈ outgoingVelSet | (fun i : Fin 2 ↦ (magVelToBdryTime g B₃ x v).1 i -
      ![(m : ℝ), (n : ℝ)] i) ∈ unitSquare ∧ (magVelToBdryTime g B₃ x v).2 ∈ I} by
    ext v; simp [mem_magVelBranch_iff, and_assoc]]
  exact velBranch_cov_lintegral_gen hg hB₃ measurableSet_outgoingVelSet
    (measurable_magVelToBdryTime g B₃ x)
    (fun _ hv hc ↦ magBdryTimeToVel_leftInv hg hB₃ hx hv hc)
    (fun _ hp _ ↦ magBdryTimeToVel_mem_outgoing hg B₃ x hp)
    (fun _ hp hc ↦ magBdryTimeToVel_rightInv hg hB₃ hx hp hc)
    (fun v hv ↦ (bdryTimeToVel3.hasFDerivAt.comp v
      (hasFDerivAt_magVelToBdryTime hg hB₃ hx hv)).differentiableAt)
    (fun _ hv ↦ abs_det_fderiv_magVelToBdryTime hg hB₃ hx hv)
    (null_cos_vel (c := -2 * B₃ / g) (div_ne_zero (mul_ne_zero (by norm_num) hB₃) hg.ne') B₃
      fun v hv ↦ by
        simp only [magVelToBdryTime_apply]
        rw [magBackwardExitTime_bdry g hv, abs_of_neg ((mem_outgoingVelSet_iff v).mp hv)]; ring)
    m n hI hI_pos φ

/-- Cycle-indexed backward lattice-branch COV restricting exit time to `(0, tⱼ)` (`ENNReal`). -/
theorem magCycleVelBranch_cov_lintegral {g B₃ : ℝ} (hg : 0 < g) (hB₃ : B₃ ≠ 0)
    {x : Pos3} (hx : x 2 = 0) (tⱼ : ℝ) (m n : ℤ) (φ : Vel3 → ENNReal) :
    ∫⁻ v in {v ∈ magVelBranch g B₃ x m n | magBackwardExitTime g 0 v < tⱼ}, φ v =
      ∫⁻ p in unitSquare ×ˢ Set.Ioo (0 : ℝ) tⱼ,
        φ (magBdryTimeToVel g B₃ x (fun i ↦ p.1 i + ![(m : ℝ), (n : ℝ)] i, p.2)) *
          ENNReal.ofReal ((g / 2) * B₃ ^ 2 / (2 - 2 * Real.cos (B₃ * p.2))) := by
  rw [show {v ∈ magVelBranch g B₃ x m n | magBackwardExitTime g 0 v < tⱼ} =
    {v ∈ magVelBranch g B₃ x m n | magBackwardExitTime g 0 v ∈ Set.Ioo (0 : ℝ) tⱼ} by
    ext v; exact ⟨fun ⟨hb, hlt⟩ ↦ ⟨hb, magBackwardExitTime_pos_of_outgoing hg hb.1, hlt⟩,
      fun ⟨hb, h⟩ ↦ ⟨hb, h.2⟩⟩]
  exact magVelBranch_cov_lintegral_I hg hB₃ hx m n measurableSet_Ioo (fun _ h ↦ h.1) φ

/-- Specialization of `magCycleVelBranch_cov_lintegral` to `g = 10`. -/
theorem magCycleVelBranch_cov_lintegral_ten {B₃ : ℝ} (hB₃ : B₃ ≠ 0)
    {x : Pos3} (hx : x 2 = 0) (tⱼ : ℝ) (m n : ℤ) (φ : Vel3 → ENNReal) :
    ∫⁻ v in {v ∈ magVelBranch 10 B₃ x m n | magBackwardExitTime 10 0 v < tⱼ}, φ v =
      ∫⁻ p in unitSquare ×ˢ Set.Ioo (0 : ℝ) tⱼ,
        φ (magBdryTimeToVel 10 B₃ x (fun i ↦ p.1 i + ![(m : ℝ), (n : ℝ)] i, p.2)) *
          ENNReal.ofReal (5 * B₃ ^ 2 / (2 - 2 * Real.cos (B₃ * p.2))) := by
  simpa [show (10 : ℝ) / 2 = 5 by norm_num] using
    magCycleVelBranch_cov_lintegral (g := 10) (by norm_num) hB₃ hx tⱼ m n φ

/-- Cycle-indexed backward lattice-branch COV restricting exit time to `(0, tⱼ)` (Bochner). -/
theorem magCycleVelBranch_cov_integral {g B₃ : ℝ} (hg : 0 < g) (hB₃ : B₃ ≠ 0)
    {x : Pos3} (hx : x 2 = 0) (tⱼ : ℝ) (m n : ℤ) {φ : Vel3 → ℝ}
    (hφ : IntegrableOn φ {v ∈ magVelBranch g B₃ x m n | magBackwardExitTime g 0 v < tⱼ}) :
    ∫ v in {v ∈ magVelBranch g B₃ x m n | magBackwardExitTime g 0 v < tⱼ}, φ v =
      ∫ p in unitSquare ×ˢ Set.Ioo (0 : ℝ) tⱼ,
        φ (magBdryTimeToVel g B₃ x (fun i ↦ p.1 i + ![(m : ℝ), (n : ℝ)] i, p.2)) *
          ((g / 2) * B₃ ^ 2 / (2 - 2 * Real.cos (B₃ * p.2))) :=
  velBranch_cov_integral_gen hg hB₃ (measurableSet_unitSquare.prod measurableSet_Ioo)
    (measurable_shift_inv (measurable_magBdryTimeToVel g B₃ x) m n)
    (magCycleVelBranch_cov_lintegral hg hB₃ hx tⱼ m n) hφ

/-- Specialization of `magCycleVelBranch_cov_integral` to `g = 10`. -/
theorem magCycleVelBranch_cov_integral_ten {B₃ : ℝ} (hB₃ : B₃ ≠ 0)
    {x : Pos3} (hx : x 2 = 0) (tⱼ : ℝ) (m n : ℤ) {φ : Vel3 → ℝ}
    (hφ : IntegrableOn φ {v ∈ magVelBranch 10 B₃ x m n | magBackwardExitTime 10 0 v < tⱼ}) :
    ∫ v in {v ∈ magVelBranch 10 B₃ x m n | magBackwardExitTime 10 0 v < tⱼ}, φ v =
      ∫ p in unitSquare ×ˢ Set.Ioo (0 : ℝ) tⱼ,
        φ (magBdryTimeToVel 10 B₃ x (fun i ↦ p.1 i + ![(m : ℝ), (n : ℝ)] i, p.2)) *
          (5 * B₃ ^ 2 / (2 - 2 * Real.cos (B₃ * p.2))) := by
  simpa [show (10 : ℝ) / 2 = 5 by norm_num] using
    magCycleVelBranch_cov_integral (g := 10) (by norm_num) hB₃ hx tⱼ m n hφ

/-- Backward lattice-branch change of variables over `magVelBranch g B₃ x m n` (`ENNReal`). -/
theorem magVelBranch_cov_lintegral {g B₃ : ℝ} (hg : 0 < g) (hB₃ : B₃ ≠ 0)
    {x : Pos3} (hx : x 2 = 0) (m n : ℤ) (φ : Vel3 → ENNReal) :
    ∫⁻ v in magVelBranch g B₃ x m n, φ v =
      ∫⁻ p in unitSquare ×ˢ Set.Ioi (0 : ℝ),
        φ (magBdryTimeToVel g B₃ x (fun i ↦ p.1 i + ![(m : ℝ), (n : ℝ)] i, p.2)) *
          ENNReal.ofReal ((g / 2) * B₃ ^ 2 / (2 - 2 * Real.cos (B₃ * p.2))) := by
  rw [show magVelBranch g B₃ x m n = {v ∈ magVelBranch g B₃ x m n |
    magBackwardExitTime g 0 v ∈ Set.Ioi (0 : ℝ)} by
    ext v; exact ⟨fun hb ↦ ⟨hb, magBackwardExitTime_pos_of_outgoing hg hb.1⟩, fun h ↦ h.1⟩]
  exact magVelBranch_cov_lintegral_I hg hB₃ hx m n measurableSet_Ioi (fun _ h ↦ h) φ

/-- Specialization of `magVelBranch_cov_lintegral` to `g = 10`. -/
theorem magVelBranch_cov_lintegral_ten {B₃ : ℝ} (hB₃ : B₃ ≠ 0)
    {x : Pos3} (hx : x 2 = 0) (m n : ℤ) (φ : Vel3 → ENNReal) :
    ∫⁻ v in magVelBranch 10 B₃ x m n, φ v =
      ∫⁻ p in unitSquare ×ˢ Set.Ioi (0 : ℝ),
        φ (magBdryTimeToVel 10 B₃ x (fun i ↦ p.1 i + ![(m : ℝ), (n : ℝ)] i, p.2)) *
          ENNReal.ofReal (5 * B₃ ^ 2 / (2 - 2 * Real.cos (B₃ * p.2))) := by
  simpa [show (10 : ℝ) / 2 = 5 by norm_num] using
    magVelBranch_cov_lintegral (g := 10) (by norm_num) hB₃ hx m n φ

/-- Backward lattice-branch change of variables over `magVelBranch g B₃ x m n` (Bochner). -/
theorem magVelBranch_cov_integral {g B₃ : ℝ} (hg : 0 < g) (hB₃ : B₃ ≠ 0)
    {x : Pos3} (hx : x 2 = 0) (m n : ℤ) {φ : Vel3 → ℝ}
    (hφ : IntegrableOn φ (magVelBranch g B₃ x m n)) :
    ∫ v in magVelBranch g B₃ x m n, φ v =
      ∫ p in unitSquare ×ˢ Set.Ioi (0 : ℝ),
        φ (magBdryTimeToVel g B₃ x (fun i ↦ p.1 i + ![(m : ℝ), (n : ℝ)] i, p.2)) *
          ((g / 2) * B₃ ^ 2 / (2 - 2 * Real.cos (B₃ * p.2))) :=
  velBranch_cov_integral_gen hg hB₃ (measurableSet_unitSquare.prod measurableSet_Ioi)
    (measurable_shift_inv (measurable_magBdryTimeToVel g B₃ x) m n)
    (magVelBranch_cov_lintegral hg hB₃ hx m n) hφ

/-- Specialization of `magVelBranch_cov_integral` to `g = 10`. -/
theorem magVelBranch_cov_integral_ten {B₃ : ℝ} (hB₃ : B₃ ≠ 0)
    {x : Pos3} (hx : x 2 = 0) (m n : ℤ) {φ : Vel3 → ℝ}
    (hφ : IntegrableOn φ (magVelBranch 10 B₃ x m n)) :
    ∫ v in magVelBranch 10 B₃ x m n, φ v =
      ∫ p in unitSquare ×ˢ Set.Ioi (0 : ℝ),
        φ (magBdryTimeToVel 10 B₃ x (fun i ↦ p.1 i + ![(m : ℝ), (n : ℝ)] i, p.2)) *
          (5 * B₃ ^ 2 / (2 - 2 * Real.cos (B₃ * p.2))) := by
  simpa [show (10 : ℝ) / 2 = 5 by norm_num] using
    magVelBranch_cov_integral (g := 10) (by norm_num) hB₃ hx m n hφ

/-- Forward lattice-branch change of variables over `magFwdVelBranch g B₃ x m n` (`ENNReal`). -/
theorem magFwdVelBranch_cov_lintegral {g B₃ : ℝ} (hg : 0 < g) (hB₃ : B₃ ≠ 0)
    {x : Pos3} (hx : x 2 = 0) (m n : ℤ) (φ : Vel3 → ENNReal) :
    ∫⁻ v in magFwdVelBranch g B₃ x m n, φ v =
      ∫⁻ p in unitSquare ×ˢ Set.Ioi (0 : ℝ),
        φ (magFwdBdryTimeToVel g B₃ x (fun i ↦ p.1 i + ![(m : ℝ), (n : ℝ)] i, p.2)) *
          ENNReal.ofReal ((g / 2) * B₃ ^ 2 / (2 - 2 * Real.cos (B₃ * p.2))) := by
  rw [show magFwdVelBranch g B₃ x m n = {v ∈ incomingVelSet |
    (fun i : Fin 2 ↦ (magVelToFwdBdryTime g B₃ x v).1 i - ![(m : ℝ), (n : ℝ)] i) ∈ unitSquare ∧
      (magVelToFwdBdryTime g B₃ x v).2 ∈ Set.Ioi (0 : ℝ)} by
    ext v; exact ⟨fun ⟨hv, hU⟩ ↦ ⟨hv, hU, magForwardExitTime_pos_of_incoming hg hv⟩,
      fun ⟨hv, hU, _⟩ ↦ ⟨hv, hU⟩⟩]
  exact velBranch_cov_lintegral_gen hg hB₃ measurableSet_incomingVelSet
    (measurable_magVelToFwdBdryTime g B₃ x)
    (fun _ hv hc ↦ magFwdBdryTimeToVel_leftInv hg hB₃ hx hv hc)
    (fun _ hp _ ↦ magFwdBdryTimeToVel_mem_incoming hg B₃ x hp)
    (fun _ hp hc ↦ magFwdBdryTimeToVel_rightInv hg hB₃ hx hp hc)
    (fun v hv ↦ (bdryTimeToVel3.hasFDerivAt.comp v
      (hasFDerivAt_magVelToFwdBdryTime hg hB₃ hx hv)).differentiableAt)
    (fun _ hv ↦ abs_det_fderiv_magVelToFwdBdryTime hg hB₃ hx hv)
    (null_cos_vel (c := 2 * B₃ / g) (div_ne_zero (mul_ne_zero (by norm_num) hB₃) hg.ne') B₃
      fun v hv ↦ by simp only [magVelToFwdBdryTime_apply]; rw [magForwardExitTime_bdry g hv]; ring)
    m n measurableSet_Ioi (fun _ h ↦ h) φ

/-- Specialization of `magFwdVelBranch_cov_lintegral` to `g = 10`. -/
theorem magFwdVelBranch_cov_lintegral_ten {B₃ : ℝ} (hB₃ : B₃ ≠ 0)
    {x : Pos3} (hx : x 2 = 0) (m n : ℤ) (φ : Vel3 → ENNReal) :
    ∫⁻ v in magFwdVelBranch 10 B₃ x m n, φ v =
      ∫⁻ p in unitSquare ×ˢ Set.Ioi (0 : ℝ),
        φ (magFwdBdryTimeToVel 10 B₃ x (fun i ↦ p.1 i + ![(m : ℝ), (n : ℝ)] i, p.2)) *
          ENNReal.ofReal (5 * B₃ ^ 2 / (2 - 2 * Real.cos (B₃ * p.2))) := by
  simpa [show (10 : ℝ) / 2 = 5 by norm_num] using
    magFwdVelBranch_cov_lintegral (g := 10) (by norm_num) hB₃ hx m n φ

/-- Forward lattice-branch change of variables over `magFwdVelBranch g B₃ x m n` (Bochner). -/
theorem magFwdVelBranch_cov_integral {g B₃ : ℝ} (hg : 0 < g) (hB₃ : B₃ ≠ 0)
    {x : Pos3} (hx : x 2 = 0) (m n : ℤ) {φ : Vel3 → ℝ}
    (hφ : IntegrableOn φ (magFwdVelBranch g B₃ x m n)) :
    ∫ v in magFwdVelBranch g B₃ x m n, φ v =
      ∫ p in unitSquare ×ˢ Set.Ioi (0 : ℝ),
        φ (magFwdBdryTimeToVel g B₃ x (fun i ↦ p.1 i + ![(m : ℝ), (n : ℝ)] i, p.2)) *
          ((g / 2) * B₃ ^ 2 / (2 - 2 * Real.cos (B₃ * p.2))) := by
  have hm : Measurable (magFwdBdryTimeToVel g B₃ x) := by
    rw [show magFwdBdryTimeToVel g B₃ x = fun p ↦ reflVertVelCLM
      (magBdryTimeToVel g (-B₃) (reflHorizPos x) (negHorizPairCLM p)) from
      funext (magFwdBdryTimeToVel_eq_rev g B₃ x)]
    exact reflVertVelCLM.continuous.measurable.comp
      ((measurable_magBdryTimeToVel g (-B₃) (reflHorizPos x)).comp
        negHorizPairCLM.continuous.measurable)
  exact velBranch_cov_integral_gen hg hB₃ (measurableSet_unitSquare.prod measurableSet_Ioi)
    (measurable_shift_inv hm m n) (magFwdVelBranch_cov_lintegral hg hB₃ hx m n) hφ

/-- Specialization of `magFwdVelBranch_cov_integral` to `g = 10`. -/
theorem magFwdVelBranch_cov_integral_ten {B₃ : ℝ} (hB₃ : B₃ ≠ 0)
    {x : Pos3} (hx : x 2 = 0) (m n : ℤ) {φ : Vel3 → ℝ}
    (hφ : IntegrableOn φ (magFwdVelBranch 10 B₃ x m n)) :
    ∫ v in magFwdVelBranch 10 B₃ x m n, φ v =
      ∫ p in unitSquare ×ˢ Set.Ioi (0 : ℝ),
        φ (magFwdBdryTimeToVel 10 B₃ x (fun i ↦ p.1 i + ![(m : ℝ), (n : ℝ)] i, p.2)) *
          (5 * B₃ ^ 2 / (2 - 2 * Real.cos (B₃ * p.2))) := by
  simpa [show (10 : ℝ) / 2 = 5 by norm_num] using
    magFwdVelBranch_cov_integral (g := 10) (by norm_num) hB₃ hx m n hφ

end KineticTransport
