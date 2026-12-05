/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.TimeIntegration.ScalarAuxiliaryVariable.Basic

/-!
# SAV Time-Stepping Schemes, Sherman–Morrison Decoupling, and Commuting Symmetry

Discrete time-integration theory for Shen–Xu–Yang's Scalar Auxiliary Variable (SAV) gradient-flow
schemes on general real inner product spaces (`[NormedAddCommGroup H] [InnerProductSpace ℝ H]`):

* **SAV-BDF1 (`IsSAVBDF1Step`)**: exact three-point discrete energy dissipation identity
  `savBDF1_energy_sub_eq`, unconditional single-step energy stability `savBDF1_energy_le` for all
  `0 ≤ dt`, and variable-step multi-step telescoping energy bounds `savBDF1_chain_energy_sub_eq`
  and `savBDF1_chain_energy_le`.
* **SAV Crank–Nicolson (`IsSAVCNStep`)**: exact second-order discrete energy balance
  `savCN_energy_sub_eq` (with arbitrary explicit or implicit midpoint predictor `ϕ_star`), exact
  skew-symmetric energy conservation `savCN_energy_eq_of_skew`, and unconditional energy stability
  `savCN_energy_le` and `savCN_chain_energy_le`.
* **Constant-Coefficient Two-Solve Decoupling (`savStepOperator`)**: automatic Sherman–Morrison
  denominator positivity `one_le_shermanMorrison_denom` (`1 ≤ 1 - (1 / 2) * ⟪b, x₂⟫_ℝ`) for every
  positive semidefinite `L` and negative semidefinite `G` without symmetry or commutation, exact
  two-solve reconstruction and uniqueness for SAV-BDF1 (`isSAVBDF1Step_of_two_solves`,
  `savBDF1_unique_of_injective`) and SAV-CN (`isSAVCNStep_of_two_solves`,
  `savCN_unique_of_injective`).
* **Commuting Symmetry, Injectivity, and Coercivity**: characterization
  `isSymmetricLinear_savStepOperator_iff` (`IsSymmetricLinear (savStepOperator L G c₀ dt) ↔
  G.comp L = L.comp G` for symmetric `L, G` and `c₀ * dt ≠ 0`), unconditional injectivity when
  either `L` or `G` is symmetric, coercivity `‖x‖ ^ 2 ≤ ⟪x, savStepOperator L G c₀ dt x⟫_ℝ` for
  both $L^2$ (`G = (-c) • id`) and $H^{-1}$ (`G = -(M.comp M)`) gradient flows, and concrete
  `EuclideanSpace ℝ (Fin 2)` benchmarks.

## Main declarations

* `PaperLib.ScalarAuxiliaryVariable.savNonlinearVec`,
  `PaperLib.ScalarAuxiliaryVariable.IsSAVBDF1Step`,
  `PaperLib.ScalarAuxiliaryVariable.savBDF1_energy_sub_eq`,
  `PaperLib.ScalarAuxiliaryVariable.savBDF1_energy_le`,
  `PaperLib.ScalarAuxiliaryVariable.savBDF1_chain_energy_sub_eq`,
  `PaperLib.ScalarAuxiliaryVariable.savBDF1_chain_energy_le`.
* `PaperLib.ScalarAuxiliaryVariable.IsSAVCNStep`,
  `PaperLib.ScalarAuxiliaryVariable.savCN_energy_sub_eq`,
  `PaperLib.ScalarAuxiliaryVariable.savCN_energy_eq_of_skew`,
  `PaperLib.ScalarAuxiliaryVariable.savCN_energy_le`,
  `PaperLib.ScalarAuxiliaryVariable.savCN_chain_energy_sub_eq`,
  `PaperLib.ScalarAuxiliaryVariable.savCN_chain_energy_le`.
* `PaperLib.ScalarAuxiliaryVariable.savStepOperator`,
  `PaperLib.ScalarAuxiliaryVariable.inner_sol_savStepOperator_nonpos`,
  `PaperLib.ScalarAuxiliaryVariable.one_le_shermanMorrison_denom`,
  `PaperLib.ScalarAuxiliaryVariable.savBDF1Denom`,
  `PaperLib.ScalarAuxiliaryVariable.savBDF1AuxUpdate`,
  `PaperLib.ScalarAuxiliaryVariable.isSAVBDF1Step_of_two_solves`,
  `PaperLib.ScalarAuxiliaryVariable.savBDF1_unique_of_injective`,
  `PaperLib.ScalarAuxiliaryVariable.savCNAuxSum`,
  `PaperLib.ScalarAuxiliaryVariable.isSAVCNStep_of_two_solves`,
  `PaperLib.ScalarAuxiliaryVariable.savCN_unique_of_injective`.
* `PaperLib.ScalarAuxiliaryVariable.isSymmetricLinear_comp_iff`,
  `PaperLib.ScalarAuxiliaryVariable.isSymmetricLinear_savStepOperator_iff`,
  `PaperLib.ScalarAuxiliaryVariable.injective_savStepOperator_of_isSymmetricLinear_right`,
  `PaperLib.ScalarAuxiliaryVariable.injective_savStepOperator_of_isSymmetricLinear_left`,
  `PaperLib.ScalarAuxiliaryVariable.norm_sq_le_inner_savStepOperator_neg_smul_id`,
  `PaperLib.ScalarAuxiliaryVariable.norm_sq_le_inner_savStepOperator_neg_sq`,
  `PaperLib.ScalarAuxiliaryVariable.exists_noncommuting_savStepOperator_not_symmetric`,
  `PaperLib.ScalarAuxiliaryVariable.exists_strictly_dissipative_savBDF1Step`.
-/

public section

open scoped InnerProductSpace

namespace PaperLib.ScalarAuxiliaryVariable

/-! ### 1. First-Order SAV-BDF1 Scheme and Unconditional Energy Stability -/

section SAVBDF1
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Normalized nonlinear direction vector
$b(\phi) = \frac{1}{\sqrt{\mathcal{E}_1(\phi)}} U(\phi)$ appearing in decoupled SAV time steps. -/
@[expose] noncomputable def savNonlinearVec (E₁ : H → ℝ) (U : H → H) (ϕ : H) : H :=
  (1 / Real.sqrt (E₁ ϕ)) • U ϕ

/-- Definitional unfolding of `PaperLib.ScalarAuxiliaryVariable.savNonlinearVec`. -/
theorem savNonlinearVec_def (E₁ : H → ℝ) (U : H → H) (ϕ : H) :
    savNonlinearVec E₁ U ϕ = (1 / Real.sqrt (E₁ ϕ)) • U ϕ := rfl

@[simp, grind =] theorem savNonlinearVec_zero_right (E₁ : H → ℝ) (ϕ : H) :
    savNonlinearVec E₁ (fun _ ↦ (0 : H)) ϕ = 0 := by simp [savNonlinearVec_def]

/-- Scalar multiple identity `r • savNonlinearVec E₁ U ϕ = (r / √(E₁ ϕ)) • U ϕ`. -/
theorem smul_savNonlinearVec (E₁ : H → ℝ) (U : H → H) (ϕ : H) (r : ℝ) :
    r • savNonlinearVec E₁ U ϕ = (r / Real.sqrt (E₁ ϕ)) • U ϕ := by
  rw [savNonlinearVec_def, smul_smul]; congr 1; ring

/-- Inner-product representation `savAuxRHS E₁ U ϕ ψ = (1 / 2) * ⟪savNonlinearVec E₁ U ϕ, ψ⟫_ℝ`. -/
theorem savAuxRHS_eq_half_inner_savNonlinearVec (E₁ : H → ℝ) (U : H → H) (ϕ ψ : H) :
    savAuxRHS E₁ U ϕ ψ = (1 / 2 : ℝ) * ⟪savNonlinearVec E₁ U ϕ, ψ⟫_ℝ := by
  rw [savAuxRHS_def, savNonlinearVec_def, real_inner_smul_left]; ring

/-- First-order semi-implicit SAV-BDF1 step from `(ϕ₀, r₀)` to `(ϕ₁, μ₁, r₁)` with step size `dt`:
$$\phi_1 - \phi_0 = \Delta t \, \mathcal{G}\mu_1, \qquad
  \mu_1 = \mathcal{L}\phi_1 + \frac{r_1}{\sqrt{\mathcal{E}_1(\phi_0)}} U(\phi_0), \qquad
  r_1 - r_0 = \frac{1}{2\sqrt{\mathcal{E}_1(\phi_0)}} \langle U(\phi_0), \phi_1 - \phi_0 \rangle.$$
-/
@[expose] def IsSAVBDF1Step (L G : H →ₗ[ℝ] H) (E₁ : H → ℝ) (U : H → H)
    (dt : ℝ) (ϕ₀ : H) (r₀ : ℝ) (ϕ₁ μ₁ : H) (r₁ : ℝ) : Prop :=
  ϕ₁ - ϕ₀ = dt • G μ₁ ∧
  μ₁ = L ϕ₁ + (r₁ / Real.sqrt (E₁ ϕ₀)) • U ϕ₀ ∧
  r₁ - r₀ = savAuxRHS E₁ U ϕ₀ (ϕ₁ - ϕ₀)

/-- Definitional unfolding of `PaperLib.ScalarAuxiliaryVariable.IsSAVBDF1Step`. -/
theorem isSAVBDF1Step_def (L G : H →ₗ[ℝ] H) (E₁ : H → ℝ) (U : H → H)
    (dt : ℝ) (ϕ₀ : H) (r₀ : ℝ) (ϕ₁ μ₁ : H) (r₁ : ℝ) :
    IsSAVBDF1Step L G E₁ U dt ϕ₀ r₀ ϕ₁ μ₁ r₁ =
      (ϕ₁ - ϕ₀ = dt • G μ₁ ∧ μ₁ = L ϕ₁ + (r₁ / Real.sqrt (E₁ ϕ₀)) • U ϕ₀ ∧
       r₁ - r₀ = savAuxRHS E₁ U ϕ₀ (ϕ₁ - ϕ₀)) := rfl

@[grind =] theorem isSAVBDF1Step_iff {L G : H →ₗ[ℝ] H} {E₁ : H → ℝ} {U : H → H}
    {dt : ℝ} {ϕ₀ : H} {r₀ : ℝ} {ϕ₁ μ₁ : H} {r₁ : ℝ} :
    IsSAVBDF1Step L G E₁ U dt ϕ₀ r₀ ϕ₁ μ₁ r₁ ↔
      ϕ₁ - ϕ₀ = dt • G μ₁ ∧ μ₁ = L ϕ₁ + (r₁ / Real.sqrt (E₁ ϕ₀)) • U ϕ₀ ∧
      r₁ - r₀ = savAuxRHS E₁ U ϕ₀ (ϕ₁ - ϕ₀) := Iff.rfl

/-- Equivalence between `IsSAVBDF1Step` and the divided finite-difference quotient formulation
whenever `dt ≠ 0`. -/
theorem isSAVBDF1Step_iff_div_dt {L G : H →ₗ[ℝ] H} {E₁ : H → ℝ} {U : H → H}
    {dt : ℝ} {ϕ₀ : H} {r₀ : ℝ} {ϕ₁ μ₁ : H} {r₁ : ℝ} (hdt : dt ≠ 0) :
    IsSAVBDF1Step L G E₁ U dt ϕ₀ r₀ ϕ₁ μ₁ r₁ ↔
      (1 / dt) • (ϕ₁ - ϕ₀) = G μ₁ ∧
      μ₁ = L ϕ₁ + (r₁ / Real.sqrt (E₁ ϕ₀)) • U ϕ₀ ∧
      (r₁ - r₀) / dt = savAuxRHS E₁ U ϕ₀ ((1 / dt) • (ϕ₁ - ϕ₀)) := by
  rw [isSAVBDF1Step_iff]
  refine and_congr ?_ (and_congr_right fun _ ↦ ?_)
  · exact ⟨fun h ↦ by rw [h, smul_smul, one_div_mul_cancel hdt, one_smul],
           fun h ↦ by rw [← h, smul_smul, mul_one_div_cancel hdt, one_smul]⟩
  · rw [savAuxRHS_def, savAuxRHS_def, real_inner_smul_right]
    refine ⟨fun h ↦ by rw [h]; ring, fun h ↦ ?_⟩
    have hmul := congrArg (fun z : ℝ ↦ z * dt) h
    rw [div_mul_cancel₀ _ hdt] at hmul
    linear_combination (norm := (field_simp [hdt]; ring)) hmul

/-- Exact discrete SAV-BDF1 energy dissipation identity: for any symmetric operator `L`,
`savModifiedEnergy L ϕ₁ r₁ - savModifiedEnergy L ϕ₀ r₀ +
  ((1 / 2) * ⟪ϕ₁ - ϕ₀, L (ϕ₁ - ϕ₀)⟫_ℝ + (r₁ - r₀) ^ 2) = dt * ⟪μ₁, G μ₁⟫_ℝ`. -/
theorem savBDF1_energy_sub_eq {L G : H →ₗ[ℝ] H} {E₁ : H → ℝ} {U : H → H}
    {dt : ℝ} {ϕ₀ : H} {r₀ : ℝ} {ϕ₁ μ₁ : H} {r₁ : ℝ}
    (hL : IsSymmetricLinear L) (hstep : IsSAVBDF1Step L G E₁ U dt ϕ₀ r₀ ϕ₁ μ₁ r₁) :
    savModifiedEnergy L ϕ₁ r₁ - savModifiedEnergy L ϕ₀ r₀ +
        ((1 / 2 : ℝ) * ⟪ϕ₁ - ϕ₀, L (ϕ₁ - ϕ₀)⟫_ℝ + (r₁ - r₀) ^ 2) =
      dt * ⟪μ₁, G μ₁⟫_ℝ := by
  rcases hstep with ⟨hϕ, hμ, hr⟩
  have hpair_G : ⟪ϕ₁ - ϕ₀, μ₁⟫_ℝ = dt * ⟪μ₁, G μ₁⟫_ℝ := by
    rw [hϕ, real_inner_smul_left, real_inner_comm]
  have hpair_μ : ⟪ϕ₁ - ϕ₀, μ₁⟫_ℝ =
      ⟪ϕ₁ - ϕ₀, L ϕ₁⟫_ℝ + r₁ * ⟪savNonlinearVec E₁ U ϕ₀, ϕ₁ - ϕ₀⟫_ℝ := by
    rw [hμ, ← smul_savNonlinearVec, inner_add_right, real_inner_smul_right,
      real_inner_comm (ϕ₁ - ϕ₀) (savNonlinearVec E₁ U ϕ₀)]
  have hr_inner : r₁ * ⟪savNonlinearVec E₁ U ϕ₀, ϕ₁ - ϕ₀⟫_ℝ = 2 * r₁ * (r₁ - r₀) := by
    rw [hr, savAuxRHS_eq_half_inner_savNonlinearVec]; ring
  rw [hL.inner_sub_left_eq, hr_inner, hpair_G] at hpair_μ
  rw [savModifiedEnergy_def, savModifiedEnergy_def]; linarith

/-- Unconditional SAV-BDF1 energy + numerical-dissipation bound for all `0 ≤ dt`. -/
theorem savBDF1_energy_add_dissipation_le {L G : H →ₗ[ℝ] H} {E₁ : H → ℝ} {U : H → H}
    {dt : ℝ} {ϕ₀ : H} {r₀ : ℝ} {ϕ₁ μ₁ : H} {r₁ : ℝ}
    (hL_sym : IsSymmetricLinear L) (hG : IsNegSemidefLinear G) (hdt : 0 ≤ dt)
    (hstep : IsSAVBDF1Step L G E₁ U dt ϕ₀ r₀ ϕ₁ μ₁ r₁) :
    savModifiedEnergy L ϕ₁ r₁ +
        ((1 / 2 : ℝ) * ⟪ϕ₁ - ϕ₀, L (ϕ₁ - ϕ₀)⟫_ℝ + (r₁ - r₀) ^ 2) ≤
      savModifiedEnergy L ϕ₀ r₀ := by
  linarith [savBDF1_energy_sub_eq hL_sym hstep,
    mul_nonpos_of_nonneg_of_nonpos hdt (hG.inner_nonpos μ₁)]

/-- Unconditional SAV-BDF1 modified energy stability: for symmetric positive semidefinite `L`,
negative semidefinite `G`, and any step size `0 ≤ dt` (in particular every `0 < dt`),
`savModifiedEnergy L ϕ₁ r₁ ≤ savModifiedEnergy L ϕ₀ r₀`. -/
theorem savBDF1_energy_le {L G : H →ₗ[ℝ] H} {E₁ : H → ℝ} {U : H → H}
    {dt : ℝ} {ϕ₀ : H} {r₀ : ℝ} {ϕ₁ μ₁ : H} {r₁ : ℝ}
    (hL_sym : IsSymmetricLinear L) (hL_pos : IsPosSemidefLinear L)
    (hG : IsNegSemidefLinear G) (hdt : 0 ≤ dt)
    (hstep : IsSAVBDF1Step L G E₁ U dt ϕ₀ r₀ ϕ₁ μ₁ r₁) :
    savModifiedEnergy L ϕ₁ r₁ ≤ savModifiedEnergy L ϕ₀ r₀ := by
  have hnum : 0 ≤ (1 / 2 : ℝ) * ⟪ϕ₁ - ϕ₀, L (ϕ₁ - ϕ₀)⟫_ℝ + (r₁ - r₀) ^ 2 :=
    add_nonneg (mul_nonneg (by positivity) (hL_pos.inner_nonneg (ϕ₁ - ϕ₀))) (sq_nonneg (r₁ - r₀))
  linarith [savBDF1_energy_add_dissipation_le hL_sym hG hdt hstep]

/-- Exact multi-step telescoping energy identity for a variable-step SAV-BDF1 trajectory over `N`
steps. -/
theorem savBDF1_chain_energy_sub_eq {L G : H →ₗ[ℝ] H} {E₁ : H → ℝ} {U : H → H}
    {dt : ℕ → ℝ} {ϕ μ : ℕ → H} {r : ℕ → ℝ} (hL_sym : IsSymmetricLinear L) (N : ℕ)
    (hsteps : ∀ k < N,
      IsSAVBDF1Step L G E₁ U (dt k) (ϕ k) (r k) (ϕ (k + 1)) (μ (k + 1)) (r (k + 1))) :
    savModifiedEnergy L (ϕ N) (r N) - savModifiedEnergy L (ϕ 0) (r 0) +
        ∑ k ∈ Finset.range N,
          ((1 / 2 : ℝ) * ⟪ϕ (k + 1) - ϕ k, L (ϕ (k + 1) - ϕ k)⟫_ℝ + (r (k + 1) - r k) ^ 2) =
      ∑ k ∈ Finset.range N, dt k * ⟪μ (k + 1), G (μ (k + 1))⟫_ℝ := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith [ih (fun k hk ↦ hsteps k (Nat.lt_succ_of_lt hk)),
      savBDF1_energy_sub_eq hL_sym (hsteps n (Nat.lt_succ_self n))]

/-- Unconditional multi-step energy stability for variable-step SAV-BDF1 trajectories. -/
theorem savBDF1_chain_energy_le {L G : H →ₗ[ℝ] H} {E₁ : H → ℝ} {U : H → H}
    {dt : ℕ → ℝ} {ϕ μ : ℕ → H} {r : ℕ → ℝ}
    (hL_sym : IsSymmetricLinear L) (hL_pos : IsPosSemidefLinear L)
    (hG : IsNegSemidefLinear G) (N : ℕ) (hdt : ∀ k < N, 0 ≤ dt k)
    (hsteps : ∀ k < N,
      IsSAVBDF1Step L G E₁ U (dt k) (ϕ k) (r k) (ϕ (k + 1)) (μ (k + 1)) (r (k + 1))) :
    savModifiedEnergy L (ϕ N) (r N) ≤ savModifiedEnergy L (ϕ 0) (r 0) := by
  induction N with
  | zero => exact le_rfl
  | succ n ih =>
    exact (savBDF1_energy_le hL_sym hL_pos hG (hdt n (Nat.lt_succ_self n))
      (hsteps n (Nat.lt_succ_self n))).trans
      (ih (fun k hk ↦ hdt k (Nat.lt_succ_of_lt hk))
        (fun k hk ↦ hsteps k (Nat.lt_succ_of_lt hk)))

/-- Uniform multi-step bound `|r N| ≤ √(savModifiedEnergy L (ϕ 0) (r 0))` along any SAV-BDF1
trajectory. -/
theorem savBDF1_chain_abs_aux_le {L G : H →ₗ[ℝ] H} {E₁ : H → ℝ} {U : H → H}
    {dt : ℕ → ℝ} {ϕ μ : ℕ → H} {r : ℕ → ℝ}
    (hL_sym : IsSymmetricLinear L) (hL_pos : IsPosSemidefLinear L)
    (hG : IsNegSemidefLinear G) (N : ℕ) (hdt : ∀ k < N, 0 ≤ dt k)
    (hsteps : ∀ k < N,
      IsSAVBDF1Step L G E₁ U (dt k) (ϕ k) (r k) (ϕ (k + 1)) (μ (k + 1)) (r (k + 1))) :
    |r N| ≤ Real.sqrt (savModifiedEnergy L (ϕ 0) (r 0)) :=
  (abs_le_sqrt_savModifiedEnergy hL_pos (ϕ N) (r N)).trans
    (Real.sqrt_le_sqrt (savBDF1_chain_energy_le hL_sym hL_pos hG N hdt hsteps))

end SAVBDF1

/-! ### 2. Second-Order SAV Crank–Nicolson Scheme and Unconditional Stability -/

section SAVCrankNicolson
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Second-order SAV Crank–Nicolson step from `(ϕ₀, r₀)` to `(ϕ₁, μ_mid, r₁)` with step size `dt`
and midpoint predictor `ϕ_star : H`:
$$\phi_1 - \phi_0 = \Delta t \, \mathcal{G}\mu_{n+1/2}, \qquad
  \mu_{n+1/2} = \frac{1}{2}\mathcal{L}(\phi_1 + \phi_0) +
    \frac{r_1 + r_0}{2\sqrt{\mathcal{E}_1(\phi_*)}} U(\phi_*), \qquad
  r_1 - r_0 = \frac{1}{2\sqrt{\mathcal{E}_1(\phi_*)}} \langle U(\phi_*), \phi_1 - \phi_0 \rangle.$$
-/
@[expose] def IsSAVCNStep (L G : H →ₗ[ℝ] H) (E₁ : H → ℝ) (U : H → H)
    (dt : ℝ) (ϕ₀ : H) (r₀ : ℝ) (ϕ_star ϕ₁ μ_mid : H) (r₁ : ℝ) : Prop :=
  ϕ₁ - ϕ₀ = dt • G μ_mid ∧
  μ_mid = (1 / 2 : ℝ) • L (ϕ₁ + ϕ₀) + (((r₁ + r₀) / 2) / Real.sqrt (E₁ ϕ_star)) • U ϕ_star ∧
  r₁ - r₀ = savAuxRHS E₁ U ϕ_star (ϕ₁ - ϕ₀)

/-- Definitional unfolding of `PaperLib.ScalarAuxiliaryVariable.IsSAVCNStep`. -/
theorem isSAVCNStep_def (L G : H →ₗ[ℝ] H) (E₁ : H → ℝ) (U : H → H)
    (dt : ℝ) (ϕ₀ : H) (r₀ : ℝ) (ϕ_star ϕ₁ μ_mid : H) (r₁ : ℝ) :
    IsSAVCNStep L G E₁ U dt ϕ₀ r₀ ϕ_star ϕ₁ μ_mid r₁ =
      (ϕ₁ - ϕ₀ = dt • G μ_mid ∧
       μ_mid = (1 / 2 : ℝ) • L (ϕ₁ + ϕ₀) + (((r₁ + r₀) / 2) / Real.sqrt (E₁ ϕ_star)) • U ϕ_star ∧
       r₁ - r₀ = savAuxRHS E₁ U ϕ_star (ϕ₁ - ϕ₀)) := rfl

@[grind =] theorem isSAVCNStep_iff {L G : H →ₗ[ℝ] H} {E₁ : H → ℝ} {U : H → H}
    {dt : ℝ} {ϕ₀ : H} {r₀ : ℝ} {ϕ_star ϕ₁ μ_mid : H} {r₁ : ℝ} :
    IsSAVCNStep L G E₁ U dt ϕ₀ r₀ ϕ_star ϕ₁ μ_mid r₁ ↔
      ϕ₁ - ϕ₀ = dt • G μ_mid ∧
      μ_mid = (1 / 2 : ℝ) • L (ϕ₁ + ϕ₀) + (((r₁ + r₀) / 2) / Real.sqrt (E₁ ϕ_star)) • U ϕ_star ∧
      r₁ - r₀ = savAuxRHS E₁ U ϕ_star (ϕ₁ - ϕ₀) := Iff.rfl

/-- Exact discrete SAV Crank–Nicolson energy identity (free of artificial numerical dissipation):
for any symmetric operator `L` and any midpoint predictor `ϕ_star`,
`savModifiedEnergy L ϕ₁ r₁ - savModifiedEnergy L ϕ₀ r₀ = dt * ⟪μ_mid, G μ_mid⟫_ℝ`. -/
theorem savCN_energy_sub_eq {L G : H →ₗ[ℝ] H} {E₁ : H → ℝ} {U : H → H}
    {dt : ℝ} {ϕ₀ : H} {r₀ : ℝ} {ϕ_star ϕ₁ μ_mid : H} {r₁ : ℝ}
    (hL : IsSymmetricLinear L) (hstep : IsSAVCNStep L G E₁ U dt ϕ₀ r₀ ϕ_star ϕ₁ μ_mid r₁) :
    savModifiedEnergy L ϕ₁ r₁ - savModifiedEnergy L ϕ₀ r₀ = dt * ⟪μ_mid, G μ_mid⟫_ℝ := by
  rcases hstep with ⟨hϕ, hμ, hr⟩
  have hpair_G : ⟪ϕ₁ - ϕ₀, μ_mid⟫_ℝ = dt * ⟪μ_mid, G μ_mid⟫_ℝ := by
    rw [hϕ, real_inner_smul_left, real_inner_comm]
  have hpair_μ : ⟪ϕ₁ - ϕ₀, μ_mid⟫_ℝ = (1 / 2 : ℝ) * ⟪ϕ₁ - ϕ₀, L (ϕ₁ + ϕ₀)⟫_ℝ +
      ((r₁ + r₀) / 2) * ⟪savNonlinearVec E₁ U ϕ_star, ϕ₁ - ϕ₀⟫_ℝ := by
    rw [hμ, ← smul_savNonlinearVec, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (ϕ₁ - ϕ₀) (savNonlinearVec E₁ U ϕ_star)]
  have hr_diff : ((r₁ + r₀) / 2) * ⟪savNonlinearVec E₁ U ϕ_star, ϕ₁ - ϕ₀⟫_ℝ = r₁ ^ 2 - r₀ ^ 2 := by
    have hr' : ⟪savNonlinearVec E₁ U ϕ_star, ϕ₁ - ϕ₀⟫_ℝ = 2 * (r₁ - r₀) := by
      rw [hr, savAuxRHS_eq_half_inner_savNonlinearVec]; ring
    rw [hr']; ring
  rw [hL.inner_sub_add_eq, hr_diff, hpair_G] at hpair_μ
  rw [savModifiedEnergy_def, savModifiedEnergy_def]; linarith

/-- Exact discrete SAV Crank–Nicolson energy conservation when `G` is skew-symmetric
(`∀ x, ⟪x, G x⟫_ℝ = 0`). -/
theorem savCN_energy_eq_of_skew {L G : H →ₗ[ℝ] H} {E₁ : H → ℝ} {U : H → H}
    {dt : ℝ} {ϕ₀ : H} {r₀ : ℝ} {ϕ_star ϕ₁ μ_mid : H} {r₁ : ℝ}
    (hL : IsSymmetricLinear L) (hskew : ∀ x : H, ⟪x, G x⟫_ℝ = 0)
    (hstep : IsSAVCNStep L G E₁ U dt ϕ₀ r₀ ϕ_star ϕ₁ μ_mid r₁) :
    savModifiedEnergy L ϕ₁ r₁ = savModifiedEnergy L ϕ₀ r₀ := by
  have hident := savCN_energy_sub_eq hL hstep
  rw [hskew μ_mid, mul_zero] at hident; linarith

/-- Unconditional SAV Crank–Nicolson modified energy stability: for symmetric `L`, dissipative `G`,
and any step size `0 ≤ dt` (in particular every `0 < dt`),
`savModifiedEnergy L ϕ₁ r₁ ≤ savModifiedEnergy L ϕ₀ r₀`. -/
theorem savCN_energy_le {L G : H →ₗ[ℝ] H} {E₁ : H → ℝ} {U : H → H}
    {dt : ℝ} {ϕ₀ : H} {r₀ : ℝ} {ϕ_star ϕ₁ μ_mid : H} {r₁ : ℝ}
    (hL : IsSymmetricLinear L) (hG : IsNegSemidefLinear G) (hdt : 0 ≤ dt)
    (hstep : IsSAVCNStep L G E₁ U dt ϕ₀ r₀ ϕ_star ϕ₁ μ_mid r₁) :
    savModifiedEnergy L ϕ₁ r₁ ≤ savModifiedEnergy L ϕ₀ r₀ := by
  linarith [savCN_energy_sub_eq hL hstep,
    mul_nonpos_of_nonneg_of_nonpos hdt (hG.inner_nonpos μ_mid)]

/-- Exact multi-step telescoping energy identity for SAV Crank–Nicolson trajectories. -/
theorem savCN_chain_energy_sub_eq {L G : H →ₗ[ℝ] H} {E₁ : H → ℝ} {U : H → H}
    {dt : ℕ → ℝ} {ϕ ϕ_star μ_mid : ℕ → H} {r : ℕ → ℝ} (hL : IsSymmetricLinear L) (N : ℕ)
    (hsteps : ∀ k < N,
      IsSAVCNStep L G E₁ U (dt k) (ϕ k) (r k) (ϕ_star k) (ϕ (k + 1)) (μ_mid k) (r (k + 1))) :
    savModifiedEnergy L (ϕ N) (r N) - savModifiedEnergy L (ϕ 0) (r 0) =
      ∑ k ∈ Finset.range N, dt k * ⟪μ_mid k, G (μ_mid k)⟫_ℝ := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith [ih (fun k hk ↦ hsteps k (Nat.lt_succ_of_lt hk)),
      savCN_energy_sub_eq hL (hsteps n (Nat.lt_succ_self n))]

/-- Unconditional multi-step energy stability for variable-step SAV Crank–Nicolson trajectories. -/
theorem savCN_chain_energy_le {L G : H →ₗ[ℝ] H} {E₁ : H → ℝ} {U : H → H}
    {dt : ℕ → ℝ} {ϕ ϕ_star μ_mid : ℕ → H} {r : ℕ → ℝ}
    (hL : IsSymmetricLinear L) (hG : IsNegSemidefLinear G) (N : ℕ) (hdt : ∀ k < N, 0 ≤ dt k)
    (hsteps : ∀ k < N,
      IsSAVCNStep L G E₁ U (dt k) (ϕ k) (r k) (ϕ_star k) (ϕ (k + 1)) (μ_mid k) (r (k + 1))) :
    savModifiedEnergy L (ϕ N) (r N) ≤ savModifiedEnergy L (ϕ 0) (r 0) := by
  have hsum : ∑ k ∈ Finset.range N, dt k * ⟪μ_mid k, G (μ_mid k)⟫_ℝ ≤ 0 :=
    Finset.sum_nonpos fun k hk ↦
      mul_nonpos_of_nonneg_of_nonpos (hdt k (Finset.mem_range.mp hk)) (hG.inner_nonpos (μ_mid k))
  linarith [savCN_chain_energy_sub_eq hL N hsteps]

end SAVCrankNicolson

/-! ### 3. Constant-Coefficient Two-Solve Sherman–Morrison Decoupling -/

section ShermanMorrisonDecoupling
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Constant-coefficient SAV linear step operator
$\mathcal{A}(c_0, \Delta t) = I - c_0 \Delta t \, \mathcal{G}\mathcal{L}$, specialized at
$c_0 = 1$ for SAV-BDF1 and $c_0 = 1 / 2$ for SAV Crank–Nicolson. -/
@[expose] noncomputable def savStepOperator (L G : H →ₗ[ℝ] H) (c₀ dt : ℝ) : H →ₗ[ℝ] H :=
  LinearMap.id - (c₀ * dt) • (G.comp L)

/-- Definitional unfolding of `PaperLib.ScalarAuxiliaryVariable.savStepOperator`. -/
theorem savStepOperator_def (L G : H →ₗ[ℝ] H) (c₀ dt : ℝ) :
    savStepOperator L G c₀ dt = LinearMap.id - (c₀ * dt) • (G.comp L) := rfl

@[simp, grind =] theorem savStepOperator_apply (L G : H →ₗ[ℝ] H) (c₀ dt : ℝ) (x : H) :
    savStepOperator L G c₀ dt x = x - (c₀ * dt) • G (L x) := rfl

@[simp] theorem savStepOperator_zero_dt (L G : H →ₗ[ℝ] H) (c₀ : ℝ) :
    savStepOperator L G c₀ 0 = LinearMap.id := by ext x; simp

@[simp] theorem savStepOperator_zero_c₀ (L G : H →ₗ[ℝ] H) (dt : ℝ) :
    savStepOperator L G 0 dt = LinearMap.id := by ext x; simp

/-- Exact quadratic identity for any solution `x₂` of `(I - α • (G ∘ L)) x₂ = α • G b`: setting
`w = L x₂ + b` gives `⟪b, x₂⟫_ℝ = α * ⟪w, G w⟫_ℝ - α ^ 2 * ⟪G w, L (G w)⟫_ℝ`. -/
theorem inner_sol_savStepOperator_eq {L G : H →ₗ[ℝ] H} {α : ℝ} {b x₂ : H}
    (hx₂ : ((LinearMap.id : H →ₗ[ℝ] H) - α • (G.comp L)) x₂ = α • G b) :
    ⟪b, x₂⟫_ℝ =
      α * ⟪L x₂ + b, G (L x₂ + b)⟫_ℝ - α ^ 2 * ⟪G (L x₂ + b), L (G (L x₂ + b))⟫_ℝ := by
  set w : H := L x₂ + b
  have hx₂_eq : x₂ = α • G w := by
    have hsub : x₂ - α • G (L x₂) = α • G b := hx₂
    calc
      x₂ = α • G b + α • G (L x₂) := sub_eq_iff_eq_add.mp hsub
      _ = α • (G (L x₂) + G b) := by rw [← smul_add, add_comm]
      _ = α • G w := by rw [← map_add]
  have hb_eq : b = w - α • L (G w) := by
    calc
      b = w - L x₂ := (add_sub_cancel_left (L x₂) b).symm
      _ = w - L (α • G w) := by rw [← hx₂_eq]
      _ = w - α • L (G w) := by rw [map_smul]
  calc
    ⟪b, x₂⟫_ℝ = ⟪w - α • L (G w), α • G w⟫_ℝ := by rw [hb_eq, hx₂_eq]
    _ = α * ⟪w, G w⟫_ℝ - α ^ 2 * ⟪L (G w), G w⟫_ℝ := by
      rw [inner_sub_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]; ring
    _ = α * ⟪w, G w⟫_ℝ - α ^ 2 * ⟪G w, L (G w)⟫_ℝ := by rw [real_inner_comm (L (G w)) (G w)]

/-- Nonpositivity `⟪b, x₂⟫_ℝ ≤ 0` for any solution `x₂` of `(I - α • (G ∘ L)) x₂ = α • G b` when
`IsPosSemidefLinear L`, `IsNegSemidefLinear G`, and `0 ≤ α` (requiring neither symmetry nor
commutation of `L` and `G`). -/
theorem inner_sol_savStepOperator_nonpos {L G : H →ₗ[ℝ] H} {α : ℝ} {b x₂ : H}
    (hL : IsPosSemidefLinear L) (hG : IsNegSemidefLinear G) (hα : 0 ≤ α)
    (hx₂ : ((LinearMap.id : H →ₗ[ℝ] H) - α • (G.comp L)) x₂ = α • G b) :
    ⟪b, x₂⟫_ℝ ≤ 0 := by
  rw [inner_sol_savStepOperator_eq hx₂]
  linarith [mul_nonpos_of_nonneg_of_nonpos hα (hG.inner_nonpos (L x₂ + b)),
    mul_nonneg (sq_nonneg α) (hL.inner_nonneg (G (L x₂ + b)))]

/-- Automatic Sherman–Morrison denominator bound `1 ≤ 1 - (1 / 2) * ⟪b, x₂⟫_ℝ` (hence strict
positivity `> 0`) for any solution of `(I - α • (G ∘ L)) x₂ = α • G b` with positive semidefinite
`L`, negative semidefinite `G`, and `0 ≤ α`. -/
theorem one_le_shermanMorrison_denom {L G : H →ₗ[ℝ] H} {α : ℝ} {b x₂ : H}
    (hL : IsPosSemidefLinear L) (hG : IsNegSemidefLinear G) (hα : 0 ≤ α)
    (hx₂ : ((LinearMap.id : H →ₗ[ℝ] H) - α • (G.comp L)) x₂ = α • G b) :
    1 ≤ 1 - (1 / 2 : ℝ) * ⟪b, x₂⟫_ℝ := by
  linarith [inner_sol_savStepOperator_nonpos hL hG hα hx₂]

/-- Sherman–Morrison scalar denominator `1 - (1 / 2) * ⟪savNonlinearVec E₁ U ϕ, ψ₂⟫_ℝ` for
decoupled SAV time-stepping. -/
@[expose] noncomputable def savBDF1Denom (E₁ : H → ℝ) (U : H → H) (ϕ ψ₂ : H) : ℝ :=
  1 - (1 / 2 : ℝ) * ⟪savNonlinearVec E₁ U ϕ, ψ₂⟫_ℝ

/-- Definitional unfolding of `PaperLib.ScalarAuxiliaryVariable.savBDF1Denom`. -/
theorem savBDF1Denom_def (E₁ : H → ℝ) (U : H → H) (ϕ ψ₂ : H) :
    savBDF1Denom E₁ U ϕ ψ₂ = 1 - (1 / 2 : ℝ) * ⟪savNonlinearVec E₁ U ϕ, ψ₂⟫_ℝ := rfl

@[simp, grind =] theorem savBDF1Denom_zero_right (E₁ : H → ℝ) (U : H → H) (ϕ : H) :
    savBDF1Denom E₁ U ϕ 0 = 1 := by simp [savBDF1Denom_def]

/-- Explicit Sherman–Morrison scalar auxiliary update `r₁` for SAV-BDF1 constructed from the two
decoupled linear solves `ψ₁` and `ψ₂`. -/
@[expose] noncomputable def savBDF1AuxUpdate (E₁ : H → ℝ) (U : H → H)
    (ϕ₀ : H) (r₀ : ℝ) (ψ₁ ψ₂ : H) : ℝ :=
  (r₀ + (1 / 2 : ℝ) * ⟪savNonlinearVec E₁ U ϕ₀, ψ₁ - ϕ₀⟫_ℝ) / savBDF1Denom E₁ U ϕ₀ ψ₂

/-- Definitional unfolding of `PaperLib.ScalarAuxiliaryVariable.savBDF1AuxUpdate`. -/
theorem savBDF1AuxUpdate_def (E₁ : H → ℝ) (U : H → H) (ϕ₀ : H) (r₀ : ℝ) (ψ₁ ψ₂ : H) :
    savBDF1AuxUpdate E₁ U ϕ₀ r₀ ψ₁ ψ₂ =
      (r₀ + (1 / 2 : ℝ) * ⟪savNonlinearVec E₁ U ϕ₀, ψ₁ - ϕ₀⟫_ℝ) / savBDF1Denom E₁ U ϕ₀ ψ₂ := rfl

/-- Automatic bound `1 ≤ savBDF1Denom E₁ U ϕ₀ ψ₂` when `ψ₂` solves the second SAV-BDF1 linear
system `savStepOperator L G 1 dt ψ₂ = dt • G (savNonlinearVec E₁ U ϕ₀)`. -/
theorem one_le_savBDF1Denom {L G : H →ₗ[ℝ] H} {E₁ : H → ℝ} {U : H → H} {dt : ℝ} {ϕ₀ ψ₂ : H}
    (hL : IsPosSemidefLinear L) (hG : IsNegSemidefLinear G) (hdt : 0 ≤ dt)
    (hψ₂ : savStepOperator L G 1 dt ψ₂ = dt • G (savNonlinearVec E₁ U ϕ₀)) :
    1 ≤ savBDF1Denom E₁ U ϕ₀ ψ₂ := by
  rw [savBDF1Denom_def]
  have hψ₂' : ((LinearMap.id : H →ₗ[ℝ] H) - dt • (G.comp L)) ψ₂ =
      dt • G (savNonlinearVec E₁ U ϕ₀) := by simpa [savStepOperator_def] using hψ₂
  exact one_le_shermanMorrison_denom hL hG hdt hψ₂'

/-- Two-solve linear decoupling theorem for SAV-BDF1: given solutions `ψ₁, ψ₂` of the two
constant-coefficient linear systems `savStepOperator L G 1 dt ψ₁ = ϕ₀` and
`savStepOperator L G 1 dt ψ₂ = dt • G (savNonlinearVec E₁ U ϕ₀)` with `0 ≤ dt`,
`r₁ = savBDF1AuxUpdate E₁ U ϕ₀ r₀ ψ₁ ψ₂` and `ϕ₁ = ψ₁ + r₁ • ψ₂` solve the full nonlinearly
coupled `IsSAVBDF1Step` system. -/
theorem isSAVBDF1Step_of_two_solves {L G : H →ₗ[ℝ] H} {E₁ : H → ℝ} {U : H → H}
    {dt : ℝ} {ϕ₀ ψ₁ ψ₂ : H} (hL : IsPosSemidefLinear L) (hG : IsNegSemidefLinear G)
    (hdt : 0 ≤ dt) (r₀ : ℝ) (hψ₁ : savStepOperator L G 1 dt ψ₁ = ϕ₀)
    (hψ₂ : savStepOperator L G 1 dt ψ₂ = dt • G (savNonlinearVec E₁ U ϕ₀)) :
    let r₁ := savBDF1AuxUpdate E₁ U ϕ₀ r₀ ψ₁ ψ₂
    let ϕ₁ := ψ₁ + r₁ • ψ₂
    let μ₁ := L ϕ₁ + (r₁ / Real.sqrt (E₁ ϕ₀)) • U ϕ₀
    IsSAVBDF1Step L G E₁ U dt ϕ₀ r₀ ϕ₁ μ₁ r₁ := by
  intro r₁ ϕ₁ μ₁
  have hden_ne : savBDF1Denom E₁ U ϕ₀ ψ₂ ≠ 0 := by linarith [one_le_savBDF1Denom hL hG hdt hψ₂]
  refine ⟨?_, rfl, ?_⟩
  · have hlin : savStepOperator L G 1 dt ϕ₁ =
        ϕ₀ + r₁ • (dt • G (savNonlinearVec E₁ U ϕ₀)) := by
      change savStepOperator L G 1 dt (ψ₁ + r₁ • ψ₂) = _; rw [map_add, map_smul, hψ₁, hψ₂]
    rw [savStepOperator_apply, one_mul] at hlin
    calc
      ϕ₁ - ϕ₀ = (ϕ₁ - dt • G (L ϕ₁)) + dt • G (L ϕ₁) - ϕ₀ := by abel
      _ = (ϕ₀ + r₁ • (dt • G (savNonlinearVec E₁ U ϕ₀))) + dt • G (L ϕ₁) - ϕ₀ := by rw [hlin]
      _ = dt • G (L ϕ₁) + r₁ • (dt • G (savNonlinearVec E₁ U ϕ₀)) := by abel
      _ = dt • (G (L ϕ₁) + G (r₁ • savNonlinearVec E₁ U ϕ₀)) := by
        rw [map_smul, smul_comm r₁ dt, ← smul_add]
      _ = dt • G μ₁ := by rw [← map_add, smul_savNonlinearVec]
  · have hr₁_mul : r₁ * savBDF1Denom E₁ U ϕ₀ ψ₂ =
        r₀ + (1 / 2 : ℝ) * ⟪savNonlinearVec E₁ U ϕ₀, ψ₁ - ϕ₀⟫_ℝ := by
      dsimp only [r₁]; rw [savBDF1AuxUpdate_def, div_mul_cancel₀ _ hden_ne]
    rw [savBDF1Denom_def] at hr₁_mul
    rw [savAuxRHS_eq_half_inner_savNonlinearVec,
      show ϕ₁ - ϕ₀ = (ψ₁ - ϕ₀) + r₁ • ψ₂ by dsimp only [ϕ₁]; abel,
      inner_add_right, real_inner_smul_right]
    linarith

/-- Uniqueness of the SAV-BDF1 step: when `savStepOperator L G 1 dt` is injective, any solution
`(ϕ₁', μ₁', r₁')` of `IsSAVBDF1Step` coincides with the two-solve Sherman–Morrison reconstruction.
-/
theorem savBDF1_unique_of_injective {L G : H →ₗ[ℝ] H} {E₁ : H → ℝ} {U : H → H}
    {dt : ℝ} {ϕ₀ : H} {r₀ : ℝ} {ψ₁ ψ₂ ϕ₁' μ₁' : H} {r₁' : ℝ}
    (hL : IsPosSemidefLinear L) (hG : IsNegSemidefLinear G) (hdt : 0 ≤ dt)
    (hinj : Function.Injective (savStepOperator L G 1 dt))
    (hψ₁ : savStepOperator L G 1 dt ψ₁ = ϕ₀)
    (hψ₂ : savStepOperator L G 1 dt ψ₂ = dt • G (savNonlinearVec E₁ U ϕ₀))
    (hstep : IsSAVBDF1Step L G E₁ U dt ϕ₀ r₀ ϕ₁' μ₁' r₁') :
    r₁' = savBDF1AuxUpdate E₁ U ϕ₀ r₀ ψ₁ ψ₂ ∧
    ϕ₁' = ψ₁ + r₁' • ψ₂ ∧
    μ₁' = L ϕ₁' + (r₁' / Real.sqrt (E₁ ϕ₀)) • U ϕ₀ := by
  rcases hstep with ⟨hϕ', hμ', hr'⟩
  have hA_eq : savStepOperator L G 1 dt ϕ₁' = savStepOperator L G 1 dt (ψ₁ + r₁' • ψ₂) := by
    rw [map_add, map_smul, hψ₁, hψ₂, savStepOperator_apply, one_mul]
    have hdtμ : dt • G μ₁' = dt • G (L ϕ₁') + r₁' • (dt • G (savNonlinearVec E₁ U ϕ₀)) := by
      rw [hμ', ← smul_savNonlinearVec, map_add, map_smul, smul_add, smul_comm dt r₁']
    calc
      ϕ₁' - dt • G (L ϕ₁') = (ϕ₁' - ϕ₀) + ϕ₀ - dt • G (L ϕ₁') := by abel
      _ = dt • G μ₁' + ϕ₀ - dt • G (L ϕ₁') := by rw [hϕ']
      _ = (dt • G (L ϕ₁') + r₁' • (dt • G (savNonlinearVec E₁ U ϕ₀))) + ϕ₀ - dt • G (L ϕ₁') := by
        rw [hdtμ]
      _ = ϕ₀ + r₁' • (dt • G (savNonlinearVec E₁ U ϕ₀)) := by abel
  have hϕ₁'_eq : ϕ₁' = ψ₁ + r₁' • ψ₂ := hinj hA_eq
  have hden_ne : savBDF1Denom E₁ U ϕ₀ ψ₂ ≠ 0 := by linarith [one_le_savBDF1Denom hL hG hdt hψ₂]
  refine ⟨?_, hϕ₁'_eq, hμ'⟩
  rw [savAuxRHS_eq_half_inner_savNonlinearVec, hϕ₁'_eq,
    show ψ₁ + r₁' • ψ₂ - ϕ₀ = (ψ₁ - ϕ₀) + r₁' • ψ₂ by abel,
    inner_add_right, real_inner_smul_right] at hr'
  have hmul : r₁' * savBDF1Denom E₁ U ϕ₀ ψ₂ =
      r₀ + (1 / 2 : ℝ) * ⟪savNonlinearVec E₁ U ϕ₀, ψ₁ - ϕ₀⟫_ℝ := by
    rw [savBDF1Denom_def]; linarith
  rw [savBDF1AuxUpdate_def, ← hmul, mul_div_cancel_right₀ _ hden_ne]

/-- Explicit Sherman–Morrison midpoint scalar sum `r₁ + r₀` for second-order SAV Crank–Nicolson
constructed from the two decoupled `savStepOperator L G (1 / 2) dt` linear solves `ψ₁` and `ψ₂`. -/
@[expose] noncomputable def savCNAuxSum (E₁ : H → ℝ) (U : H → H)
    (ϕ₀ : H) (r₀ : ℝ) (ϕ_star ψ₁ ψ₂ : H) : ℝ :=
  (2 * r₀ + (1 / 2 : ℝ) * ⟪savNonlinearVec E₁ U ϕ_star, ψ₁ - ϕ₀⟫_ℝ) / savBDF1Denom E₁ U ϕ_star ψ₂

/-- Definitional unfolding of `PaperLib.ScalarAuxiliaryVariable.savCNAuxSum`. -/
theorem savCNAuxSum_def (E₁ : H → ℝ) (U : H → H) (ϕ₀ : H) (r₀ : ℝ) (ϕ_star ψ₁ ψ₂ : H) :
    savCNAuxSum E₁ U ϕ₀ r₀ ϕ_star ψ₁ ψ₂ =
      (2 * r₀ + (1 / 2 : ℝ) * ⟪savNonlinearVec E₁ U ϕ_star, ψ₁ - ϕ₀⟫_ℝ) /
        savBDF1Denom E₁ U ϕ_star ψ₂ := rfl

private theorem smul_savCN_chemPotential (L G : H →ₗ[ℝ] H) (E₁ : H → ℝ) (U : H → H)
    (dt s : ℝ) (ϕ₁ ϕ₀ ϕ_star : H) :
    dt • G ((1 / 2 : ℝ) • L (ϕ₁ + ϕ₀) + ((s / 2) / Real.sqrt (E₁ ϕ_star)) • U ϕ_star) =
      ((1 / 2 : ℝ) * dt) • G (L ϕ₁) + ((1 / 2 : ℝ) * dt) • G (L ϕ₀) +
        s • (((1 / 2 : ℝ) * dt) • G (savNonlinearVec E₁ U ϕ_star)) := by
  rw [← smul_savNonlinearVec, map_add, map_smul, map_add, map_add, map_smul,
    smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  · congr 1 <;> congr 1 <;> ring
  · congr 1; ring

/-- Two-solve linear decoupling theorem for second-order SAV Crank–Nicolson (`c₀ = 1 / 2`): given
solutions `ψ₁, ψ₂` of `savStepOperator L G (1 / 2) dt ψ₁ = ϕ₀ + ((1 / 2) * dt) • G (L ϕ₀)` and
`savStepOperator L G (1 / 2) dt ψ₂ = ((1 / 2) * dt) • G (savNonlinearVec E₁ U ϕ_star)` with
`0 ≤ dt`, the Sherman–Morrison reconstruction solves `IsSAVCNStep`. -/
theorem isSAVCNStep_of_two_solves {L G : H →ₗ[ℝ] H} {E₁ : H → ℝ} {U : H → H}
    {dt : ℝ} {ϕ₀ ϕ_star ψ₁ ψ₂ : H} (hL : IsPosSemidefLinear L) (hG : IsNegSemidefLinear G)
    (hdt : 0 ≤ dt) (r₀ : ℝ)
    (hψ₁ : savStepOperator L G (1 / 2) dt ψ₁ = ϕ₀ + ((1 / 2 : ℝ) * dt) • G (L ϕ₀))
    (hψ₂ : savStepOperator L G (1 / 2) dt ψ₂ =
      ((1 / 2 : ℝ) * dt) • G (savNonlinearVec E₁ U ϕ_star)) :
    let r_sum := savCNAuxSum E₁ U ϕ₀ r₀ ϕ_star ψ₁ ψ₂
    let r₁ := r_sum - r₀
    let ϕ₁ := ψ₁ + r_sum • ψ₂
    let μ_mid := (1 / 2 : ℝ) • L (ϕ₁ + ϕ₀) +
      (((r₁ + r₀) / 2) / Real.sqrt (E₁ ϕ_star)) • U ϕ_star
    IsSAVCNStep L G E₁ U dt ϕ₀ r₀ ϕ_star ϕ₁ μ_mid r₁ := by
  intro r_sum r₁ ϕ₁ μ_mid
  have hα : 0 ≤ (1 / 2 : ℝ) * dt := mul_nonneg (by positivity) hdt
  have hψ₂' : ((LinearMap.id : H →ₗ[ℝ] H) - ((1 / 2 : ℝ) * dt) • (G.comp L)) ψ₂ =
      ((1 / 2 : ℝ) * dt) • G (savNonlinearVec E₁ U ϕ_star) := hψ₂
  have hden_ne : savBDF1Denom E₁ U ϕ_star ψ₂ ≠ 0 := by
    rw [savBDF1Denom_def]; linarith [one_le_shermanMorrison_denom hL hG hα hψ₂']
  refine ⟨?_, rfl, ?_⟩
  · have hlin : savStepOperator L G (1 / 2) dt ϕ₁ = (ϕ₀ + ((1 / 2 : ℝ) * dt) • G (L ϕ₀)) +
        r_sum • (((1 / 2 : ℝ) * dt) • G (savNonlinearVec E₁ U ϕ_star)) := by
      change savStepOperator L G (1 / 2) dt (ψ₁ + r_sum • ψ₂) = _; rw [map_add, map_smul, hψ₁, hψ₂]
    rw [savStepOperator_apply] at hlin
    have hdtμ : dt • G μ_mid = ((1 / 2 : ℝ) * dt) • G (L ϕ₁) + ((1 / 2 : ℝ) * dt) • G (L ϕ₀) +
        r_sum • (((1 / 2 : ℝ) * dt) • G (savNonlinearVec E₁ U ϕ_star)) := by
      change dt • G ((1 / 2 : ℝ) • L (ϕ₁ + ϕ₀) +
        (((r₁ + r₀) / 2) / Real.sqrt (E₁ ϕ_star)) • U ϕ_star) = _
      rw [sub_add_cancel r_sum r₀]; exact smul_savCN_chemPotential L G E₁ U dt r_sum ϕ₁ ϕ₀ ϕ_star
    calc
      ϕ₁ - ϕ₀ = (ϕ₁ - ((1 / 2 : ℝ) * dt) • G (L ϕ₁)) + ((1 / 2 : ℝ) * dt) • G (L ϕ₁) - ϕ₀ := by
        abel
      _ = ((ϕ₀ + ((1 / 2 : ℝ) * dt) • G (L ϕ₀)) +
          r_sum • (((1 / 2 : ℝ) * dt) • G (savNonlinearVec E₁ U ϕ_star))) +
          ((1 / 2 : ℝ) * dt) • G (L ϕ₁) - ϕ₀ := by rw [hlin]
      _ = ((1 / 2 : ℝ) * dt) • G (L ϕ₁) + ((1 / 2 : ℝ) * dt) • G (L ϕ₀) +
          r_sum • (((1 / 2 : ℝ) * dt) • G (savNonlinearVec E₁ U ϕ_star)) := by abel
      _ = dt • G μ_mid := hdtμ.symm
  · have hmul : r_sum * savBDF1Denom E₁ U ϕ_star ψ₂ =
        2 * r₀ + (1 / 2 : ℝ) * ⟪savNonlinearVec E₁ U ϕ_star, ψ₁ - ϕ₀⟫_ℝ := by
      dsimp only [r_sum]; rw [savCNAuxSum_def, div_mul_cancel₀ _ hden_ne]
    rw [savBDF1Denom_def] at hmul
    rw [savAuxRHS_eq_half_inner_savNonlinearVec,
      show ϕ₁ - ϕ₀ = (ψ₁ - ϕ₀) + r_sum • ψ₂ by dsimp only [ϕ₁]; abel,
      inner_add_right, real_inner_smul_right]
    have hr₁_def : r₁ = r_sum - r₀ := rfl
    linarith

/-- Uniqueness of the second-order SAV Crank–Nicolson step when `savStepOperator L G (1 / 2) dt`
is injective. -/
theorem savCN_unique_of_injective {L G : H →ₗ[ℝ] H} {E₁ : H → ℝ} {U : H → H}
    {dt : ℝ} {ϕ₀ : H} {r₀ : ℝ} {ϕ_star ψ₁ ψ₂ ϕ₁' μ_mid' : H} {r₁' : ℝ}
    (hL : IsPosSemidefLinear L) (hG : IsNegSemidefLinear G) (hdt : 0 ≤ dt)
    (hinj : Function.Injective (savStepOperator L G (1 / 2) dt))
    (hψ₁ : savStepOperator L G (1 / 2) dt ψ₁ = ϕ₀ + ((1 / 2 : ℝ) * dt) • G (L ϕ₀))
    (hψ₂ : savStepOperator L G (1 / 2) dt ψ₂ =
      ((1 / 2 : ℝ) * dt) • G (savNonlinearVec E₁ U ϕ_star))
    (hstep : IsSAVCNStep L G E₁ U dt ϕ₀ r₀ ϕ_star ϕ₁' μ_mid' r₁') :
    r₁' + r₀ = savCNAuxSum E₁ U ϕ₀ r₀ ϕ_star ψ₁ ψ₂ ∧ ϕ₁' = ψ₁ + (r₁' + r₀) • ψ₂ := by
  rcases hstep with ⟨hϕ', hμ', hr'⟩
  have hA_eq : savStepOperator L G (1 / 2) dt ϕ₁' =
      savStepOperator L G (1 / 2) dt (ψ₁ + (r₁' + r₀) • ψ₂) := by
    rw [map_add, map_smul, hψ₁, hψ₂, savStepOperator_apply]
    have hdtμ : dt • G μ_mid' = ((1 / 2 : ℝ) * dt) • G (L ϕ₁') + ((1 / 2 : ℝ) * dt) • G (L ϕ₀) +
        (r₁' + r₀) • (((1 / 2 : ℝ) * dt) • G (savNonlinearVec E₁ U ϕ_star)) := by
      rw [hμ']; exact smul_savCN_chemPotential L G E₁ U dt (r₁' + r₀) ϕ₁' ϕ₀ ϕ_star
    calc
      ϕ₁' - ((1 / 2 : ℝ) * dt) • G (L ϕ₁') =
          (ϕ₁' - ϕ₀) + ϕ₀ - ((1 / 2 : ℝ) * dt) • G (L ϕ₁') := by abel
      _ = dt • G μ_mid' + ϕ₀ - ((1 / 2 : ℝ) * dt) • G (L ϕ₁') := by rw [hϕ']
      _ = (((1 / 2 : ℝ) * dt) • G (L ϕ₁') + ((1 / 2 : ℝ) * dt) • G (L ϕ₀) +
            (r₁' + r₀) • (((1 / 2 : ℝ) * dt) • G (savNonlinearVec E₁ U ϕ_star))) + ϕ₀ -
          ((1 / 2 : ℝ) * dt) • G (L ϕ₁') := by rw [hdtμ]
      _ = (ϕ₀ + ((1 / 2 : ℝ) * dt) • G (L ϕ₀)) +
          (r₁' + r₀) • (((1 / 2 : ℝ) * dt) • G (savNonlinearVec E₁ U ϕ_star)) := by abel
  have hϕ₁'_eq : ϕ₁' = ψ₁ + (r₁' + r₀) • ψ₂ := hinj hA_eq
  have hα : 0 ≤ (1 / 2 : ℝ) * dt := mul_nonneg (by positivity) hdt
  have hψ₂' : ((LinearMap.id : H →ₗ[ℝ] H) - ((1 / 2 : ℝ) * dt) • (G.comp L)) ψ₂ =
      ((1 / 2 : ℝ) * dt) • G (savNonlinearVec E₁ U ϕ_star) := hψ₂
  have hden_ne : savBDF1Denom E₁ U ϕ_star ψ₂ ≠ 0 := by
    rw [savBDF1Denom_def]; linarith [one_le_shermanMorrison_denom hL hG hα hψ₂']
  refine ⟨?_, hϕ₁'_eq⟩
  rw [savAuxRHS_eq_half_inner_savNonlinearVec, hϕ₁'_eq,
    show ψ₁ + (r₁' + r₀) • ψ₂ - ϕ₀ = (ψ₁ - ϕ₀) + (r₁' + r₀) • ψ₂ by abel,
    inner_add_right, real_inner_smul_right] at hr'
  have hmul : (r₁' + r₀) * savBDF1Denom E₁ U ϕ_star ψ₂ =
      2 * r₀ + (1 / 2 : ℝ) * ⟪savNonlinearVec E₁ U ϕ_star, ψ₁ - ϕ₀⟫_ℝ := by
    rw [savBDF1Denom_def]; linarith
  rw [savCNAuxSum_def, ← hmul, mul_div_cancel_right₀ _ hden_ne]

end ShermanMorrisonDecoupling

/-! ### 4. Commuting Symmetry, Unconditional Injectivity, and Coercivity -/

section CommutingSymmetryAndCoercivity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For symmetric linear operators `L, G : H →ₗ[ℝ] H`, their composition `G.comp L` is symmetric
if and only if `G` and `L` commute (`G.comp L = L.comp G`). -/
theorem isSymmetricLinear_comp_iff {L G : H →ₗ[ℝ] H}
    (hL : IsSymmetricLinear L) (hG : IsSymmetricLinear G) :
    IsSymmetricLinear (G.comp L) ↔ G.comp L = L.comp G := by
  refine ⟨fun hGL ↦ ?_, fun hcomm x y ↦ ?_⟩
  · ext x
    have hortho : ∀ y : H, ⟪G (L x) - L (G x), y⟫_ℝ = 0 := fun y ↦ by
      rw [inner_sub_left, ← LinearMap.comp_apply, hGL x y, LinearMap.comp_apply,
        hL (G x) y, hG x (L y), sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hortho (G (L x) - L (G x))))
  · rw [LinearMap.comp_apply, hG (L x) y, hL x (G y), ← LinearMap.comp_apply, ← hcomm,
      LinearMap.comp_apply]

/-- When symmetric operators `L` and `G` commute, `savStepOperator L G c₀ dt` is symmetric for
all `c₀, dt : ℝ`. -/
theorem isSymmetricLinear_savStepOperator_of_comm {L G : H →ₗ[ℝ] H}
    (hL : IsSymmetricLinear L) (hG : IsSymmetricLinear G)
    (hcomm : G.comp L = L.comp G) (c₀ dt : ℝ) :
    IsSymmetricLinear (savStepOperator L G c₀ dt) := by
  rw [savStepOperator_def]
  exact isSymmetricLinear_id.sub (((isSymmetricLinear_comp_iff hL hG).mpr hcomm).smul (c₀ * dt))

/-- Exact commuting symmetry characterization: for symmetric `L, G` and `c₀ * dt ≠ 0`,
`savStepOperator L G c₀ dt` is symmetric if and only if `G.comp L = L.comp G`. -/
theorem isSymmetricLinear_savStepOperator_iff {L G : H →ₗ[ℝ] H} {c₀ dt : ℝ}
    (hL : IsSymmetricLinear L) (hG : IsSymmetricLinear G) (hcdt : c₀ * dt ≠ 0) :
    IsSymmetricLinear (savStepOperator L G c₀ dt) ↔ G.comp L = L.comp G := by
  refine ⟨fun hsym ↦ (isSymmetricLinear_comp_iff hL hG).mp ?_, fun hcomm ↦
    isSymmetricLinear_savStepOperator_of_comm hL hG hcomm c₀ dt⟩
  have hdiff : IsSymmetricLinear (LinearMap.id - savStepOperator L G c₀ dt) :=
    isSymmetricLinear_id.sub hsym
  rw [savStepOperator_def, sub_sub_cancel] at hdiff
  have hinv := hdiff.smul (c₀ * dt)⁻¹
  rwa [smul_smul, inv_mul_cancel₀ hcdt, one_smul] at hinv

private theorem savStepOperator_ker_inner_zero {L G : H →ₗ[ℝ] H} {c₀ dt : ℝ} {z : H}
    (hL_pos : IsPosSemidefLinear L) (hG_neg : IsNegSemidefLinear G)
    (hcdt : 0 ≤ c₀ * dt) (hz : savStepOperator L G c₀ dt z = 0) :
    z = (c₀ * dt) • G (L z) ∧ ⟪z, L z⟫_ℝ = 0 ∧ (c₀ * dt) * ⟪L z, G (L z)⟫_ℝ = 0 := by
  have hz_eq : z = (c₀ * dt) • G (L z) := sub_eq_zero.mp (savStepOperator_apply L G c₀ dt z ▸ hz)
  have hpair : ⟪z, L z⟫_ℝ = (c₀ * dt) * ⟪L z, G (L z)⟫_ℝ := by
    nth_rw 1 [hz_eq]; rw [real_inner_smul_left, real_inner_comm]
  have hLz : 0 ≤ ⟪z, L z⟫_ℝ := hL_pos.inner_nonneg z
  have hGLz : (c₀ * dt) * ⟪L z, G (L z)⟫_ℝ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hcdt (hG_neg.inner_nonpos (L z))
  exact ⟨hz_eq, by linarith, by linarith⟩

/-- Unconditional injectivity of `savStepOperator L G c₀ dt` whenever `IsPosSemidefLinear L`,
`IsSymmetricLinear G`, `IsNegSemidefLinear G`, and `0 ≤ c₀ * dt` (without requiring symmetry of
`L` or commutation of `L` and `G`). -/
theorem injective_savStepOperator_of_isSymmetricLinear_right {L G : H →ₗ[ℝ] H} {c₀ dt : ℝ}
    (hL_pos : IsPosSemidefLinear L) (hG_sym : IsSymmetricLinear G)
    (hG_neg : IsNegSemidefLinear G) (hcdt : 0 ≤ c₀ * dt) :
    Function.Injective (savStepOperator L G c₀ dt) := by
  intro x y hxy
  have hker : savStepOperator L G c₀ dt (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  obtain ⟨hz_eq, _, hprod_zero⟩ := savStepOperator_ker_inner_zero hL_pos hG_neg hcdt hker
  rcases hcdt.eq_or_lt with hzero | hpos
  · rw [← hzero, zero_smul] at hz_eq; exact sub_eq_zero.mp hz_eq
  · rw [hG_neg.eq_zero_of_inner_eq_zero hG_sym ((mul_eq_zero.mp hprod_zero).resolve_left hpos.ne'),
      smul_zero] at hz_eq
    exact sub_eq_zero.mp hz_eq

/-- Unconditional injectivity of `savStepOperator L G c₀ dt` whenever `IsSymmetricLinear L`,
`IsPosSemidefLinear L`, `IsNegSemidefLinear G`, and `0 ≤ c₀ * dt` (without requiring symmetry of
`G` or commutation of `L` and `G`). -/
theorem injective_savStepOperator_of_isSymmetricLinear_left {L G : H →ₗ[ℝ] H} {c₀ dt : ℝ}
    (hL_sym : IsSymmetricLinear L) (hL_pos : IsPosSemidefLinear L)
    (hG_neg : IsNegSemidefLinear G) (hcdt : 0 ≤ c₀ * dt) :
    Function.Injective (savStepOperator L G c₀ dt) := by
  intro x y hxy
  have hker : savStepOperator L G c₀ dt (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  obtain ⟨hz_eq, hLz_zero, _⟩ := savStepOperator_ker_inner_zero hL_pos hG_neg hcdt hker
  rw [hL_pos.eq_zero_of_inner_eq_zero hL_sym hLz_zero, map_zero, smul_zero] at hz_eq
  exact sub_eq_zero.mp hz_eq

/-- Coercivity lower bound `‖x‖ ^ 2 ≤ ⟪x, savStepOperator L G c₀ dt x⟫_ℝ` whenever
`∀ x, ⟪x, G (L x)⟫_ℝ ≤ 0` and `0 ≤ c₀ * dt`. -/
theorem norm_sq_le_inner_savStepOperator {L G : H →ₗ[ℝ] H} {c₀ dt : ℝ}
    (hdiss : ∀ x : H, ⟪x, G (L x)⟫_ℝ ≤ 0) (hcdt : 0 ≤ c₀ * dt) (x : H) :
    ‖x‖ ^ 2 ≤ ⟪x, savStepOperator L G c₀ dt x⟫_ℝ := by
  rw [savStepOperator_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  linarith [mul_nonpos_of_nonneg_of_nonpos hcdt (hdiss x)]

/-- Coercivity `‖x‖ ^ 2 ≤ ⟪x, savStepOperator L ((-c) • id) c₀ dt x⟫_ℝ` for standard $L^2$
gradient flows ($\mathcal{G} = -c I$, $c \ge 0$, e.g. Allen–Cahn). -/
theorem norm_sq_le_inner_savStepOperator_neg_smul_id {L : H →ₗ[ℝ] H} {c c₀ dt : ℝ}
    (hL : IsPosSemidefLinear L) (hc : 0 ≤ c) (hcdt : 0 ≤ c₀ * dt) (x : H) :
    ‖x‖ ^ 2 ≤ ⟪x, savStepOperator L ((-c) • LinearMap.id) c₀ dt x⟫_ℝ := by
  refine norm_sq_le_inner_savStepOperator (fun y ↦ ?_) hcdt x
  rw [LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_right]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (hL.inner_nonneg y)

/-- Coercivity `‖x‖ ^ 2 ≤ ⟪x, savStepOperator L (-(M ∘ M)) c₀ dt x⟫_ℝ` for $H^{-1}$ gradient flows
($\mathcal{G} = -M^2$ with symmetric $M$ commuting with positive semidefinite $L$, e.g. periodic
Cahn–Hilliard with $\mathcal{G} = \Delta = -\nabla^* \nabla$ and $\mathcal{L} = -\varepsilon^2
\Delta$). -/
theorem norm_sq_le_inner_savStepOperator_neg_sq {L M : H →ₗ[ℝ] H} {c₀ dt : ℝ}
    (hL : IsPosSemidefLinear L) (hM : IsSymmetricLinear M)
    (hcomm : M.comp L = L.comp M) (hcdt : 0 ≤ c₀ * dt) (x : H) :
    ‖x‖ ^ 2 ≤ ⟪x, savStepOperator L (-(M.comp M)) c₀ dt x⟫_ℝ := by
  refine norm_sq_le_inner_savStepOperator (fun y ↦ ?_) hcdt x
  have hML : M (L y) = L (M y) := LinearMap.congr_fun hcomm y
  rw [LinearMap.neg_apply, LinearMap.comp_apply, inner_neg_right, ← hM y (M (L y)), hML]
  exact neg_nonpos.mpr (hL.inner_nonneg (M y))

end CommutingSymmetryAndCoercivity

/-! ### 5. Multi-Dimensional Benchmarks on `EuclideanSpace ℝ (Fin 2)` -/

section PlaneBenchmarks

private noncomputable def rankOneLinear {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : H) : H →ₗ[ℝ] H where
  toFun x := ⟪v, x⟫_ℝ • v
  map_add' x y := by rw [inner_add_right, add_smul]
  map_smul' c x := by rw [real_inner_smul_right, RingHom.id_apply, mul_smul]

private theorem isSymmetricLinear_rankOneLinear {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (v : H) : IsSymmetricLinear (rankOneLinear v) := fun x y ↦ by
  dsimp only [rankOneLinear, LinearMap.coe_mk, AddHom.coe_mk]
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm x v]; ring

private theorem isPosSemidefLinear_rankOneLinear {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (v : H) : IsPosSemidefLinear (rankOneLinear v) := fun x ↦ by
  dsimp only [rankOneLinear, LinearMap.coe_mk, AddHom.coe_mk]
  rw [real_inner_smul_right, real_inner_comm x v]; exact mul_self_nonneg ⟪x, v⟫_ℝ

/-- Non-commuting benchmark on `EuclideanSpace ℝ (Fin 2)`: there exist symmetric positive
semidefinite `L` and symmetric negative semidefinite `G` that do not commute, so
`savStepOperator L G 1 1` is NOT symmetric, yet `savStepOperator L G 1 1` remains injective. -/
theorem exists_noncommuting_savStepOperator_not_symmetric :
    ∃ L G : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      IsSymmetricLinear L ∧ IsPosSemidefLinear L ∧
      IsSymmetricLinear G ∧ IsNegSemidefLinear G ∧
      G.comp L ≠ L.comp G ∧
      ¬ IsSymmetricLinear (savStepOperator L G 1 1) ∧
      Function.Injective (savStepOperator L G 1 1) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let L := rankOneLinear e₀
  let G := -(rankOneLinear (e₀ + e₁))
  have hLs : IsSymmetricLinear L := isSymmetricLinear_rankOneLinear e₀
  have hLp : IsPosSemidefLinear L := isPosSemidefLinear_rankOneLinear e₀
  have hGs : IsSymmetricLinear G := (isSymmetricLinear_rankOneLinear (e₀ + e₁)).neg
  have hGn : IsNegSemidefLinear G :=
    isNegSemidefLinear_neg_iff.mpr (isPosSemidefLinear_rankOneLinear (e₀ + e₁))
  have he₀0 : ⟪e₀, e₀⟫_ℝ = 1 := by dsimp only [e₀]; rw [EuclideanSpace.inner_single_left]; simp
  have he₁1 : ⟪e₁, e₁⟫_ℝ = 1 := by dsimp only [e₁]; rw [EuclideanSpace.inner_single_left]; simp
  have he₁0 : ⟪e₁, e₀⟫_ℝ = 0 := by dsimp only [e₀, e₁]; rw [EuclideanSpace.inner_single_left]; simp
  have hne : G.comp L ≠ L.comp G := by
    intro hcomm
    have hpair := congrArg (fun u ↦ ⟪e₁, u⟫_ℝ) (LinearMap.congr_fun hcomm e₀)
    dsimp only [LinearMap.comp_apply, G, L, LinearMap.neg_apply, rankOneLinear,
      LinearMap.coe_mk, AddHom.coe_mk] at hpair
    rw [he₀0, one_smul, inner_neg_right, real_inner_smul_right, inner_add_left, inner_add_right,
      he₀0, he₁0, he₁1, real_inner_smul_right, he₁0, mul_zero] at hpair
    norm_num at hpair
  exact ⟨L, G, hLs, hLp, hGs, hGn, hne,
    mt (isSymmetricLinear_savStepOperator_iff hLs hGs (by norm_num)).mp hne,
    injective_savStepOperator_of_isSymmetricLinear_right hLp hGs hGn (by norm_num)⟩

/-- Concrete SAV-BDF1 two-solve execution witness on `EuclideanSpace ℝ (Fin 2)` exhibiting strict
modified-energy dissipation `savModifiedEnergy L ϕ₁ r₁ < savModifiedEnergy L ϕ₀ r₀` in a single
time step `dt = 1`. -/
theorem exists_strictly_dissipative_savBDF1Step :
    ∃ (L G : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (E₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (ϕ₀ ϕ₁ μ₁ : EuclideanSpace ℝ (Fin 2)) (r₀ r₁ : ℝ),
      IsSymmetricLinear L ∧ IsPosSemidefLinear L ∧ IsNegSemidefLinear G ∧
      (∀ v, 1 ≤ E₁ v) ∧ r₀ = Real.sqrt (E₁ ϕ₀) ∧
      IsSAVBDF1Step L G E₁ U 1 ϕ₀ r₀ ϕ₁ μ₁ r₁ ∧
      savModifiedEnergy L ϕ₁ r₁ < savModifiedEnergy L ϕ₀ r₀ := by
  let H := EuclideanSpace ℝ (Fin 2)
  let L : H →ₗ[ℝ] H := LinearMap.id
  let G : H →ₗ[ℝ] H := -LinearMap.id
  let E₁ : H → ℝ := fun v ↦ ‖v‖ ^ 2 + 1
  let U : H → H := fun v ↦ (2 : ℝ) • v
  let e₀ : H := EuclideanSpace.single 0 1
  let ϕ₀ : H := e₀
  let r₀ : ℝ := Real.sqrt (E₁ ϕ₀)
  let b : H := savNonlinearVec E₁ U ϕ₀
  let ψ₁ : H := (1 / 2 : ℝ) • ϕ₀
  let ψ₂ : H := (-1 / 2 : ℝ) • b
  have hE_ge : ∀ v : H, 1 ≤ E₁ v := fun v ↦ by dsimp only [E₁]; linarith [sq_nonneg ‖v‖]
  have hψ₁ : savStepOperator L G 1 1 ψ₁ = ϕ₀ := by
    rw [savStepOperator_apply, one_mul, one_smul]; dsimp only [L, G, ψ₁]
    rw [LinearMap.id_apply, LinearMap.neg_apply, LinearMap.id_apply, sub_neg_eq_add, ← add_smul]
    norm_num
  have hψ₂ : savStepOperator L G 1 1 ψ₂ = (1 : ℝ) • G b := by
    rw [savStepOperator_apply, one_mul, one_smul, one_smul]; dsimp only [L, G, ψ₂]
    rw [LinearMap.id_apply, LinearMap.neg_apply, LinearMap.id_apply, sub_neg_eq_add, ← add_smul,
      show ((-1 / 2 : ℝ) + -1 / 2) = -(1 : ℝ) by norm_num, neg_one_smul]; rfl
  let r₁ : ℝ := savBDF1AuxUpdate E₁ U ϕ₀ r₀ ψ₁ ψ₂
  let ϕ₁ : H := ψ₁ + r₁ • ψ₂
  let μ₁ : H := L ϕ₁ + (r₁ / Real.sqrt (E₁ ϕ₀)) • U ϕ₀
  have hstep : IsSAVBDF1Step L G E₁ U 1 ϕ₀ r₀ ϕ₁ μ₁ r₁ :=
    isSAVBDF1Step_of_two_solves isPosSemidefLinear_id isNegSemidefLinear_neg_id zero_le_one
      r₀ hψ₁ hψ₂
  refine ⟨L, G, E₁, U, ϕ₀, ϕ₁, μ₁, r₀, r₁, isSymmetricLinear_id, isPosSemidefLinear_id,
    isNegSemidefLinear_neg_id, hE_ge, rfl, hstep, ?_⟩
  have hident := savBDF1_energy_sub_eq isSymmetricLinear_id hstep
  have he₀_norm_sq : ‖e₀‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]; dsimp only [e₀]; rw [EuclideanSpace.inner_single_left]; simp
  have hEϕ₀ : E₁ ϕ₀ = 2 := by dsimp only [E₁, ϕ₀]; linarith
  have hsqrt_ne : Real.sqrt (E₁ ϕ₀) ≠ 0 := by rw [hEϕ₀]; positivity
  have hϕ₁_ne : ϕ₁ - ϕ₀ ≠ 0 := by
    intro hdiff_zero
    have hϕ₁_eq : ϕ₁ = ϕ₀ := sub_eq_zero.mp hdiff_zero
    rcases hstep with ⟨hϕ_step, hμ_step, hr_step⟩
    rw [hdiff_zero, savAuxRHS_zero_right] at hr_step
    have hr₁_eq : r₁ = r₀ := sub_eq_zero.mp hr_step
    have hGμ_zero : G μ₁ = 0 := by simpa [hdiff_zero] using hϕ_step.symm
    have hμ_zero : μ₁ = 0 := by simpa [G] using hGμ_zero
    have hr₁_div : r₁ / Real.sqrt (E₁ ϕ₀) = 1 := hr₁_eq ▸ div_self hsqrt_ne
    rw [hϕ₁_eq, hr₁_div, one_smul] at hμ_step
    have hμ_inner : ⟪e₀, μ₁⟫_ℝ = 3 := by
      rw [hμ_step]; dsimp only [L, U, ϕ₀]
      rw [LinearMap.id_apply, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        he₀_norm_sq]; norm_num
    rw [hμ_zero, inner_zero_right] at hμ_inner; norm_num at hμ_inner
  have hnorm_pos : 0 < ⟪ϕ₁ - ϕ₀, L (ϕ₁ - ϕ₀)⟫_ℝ := by
    dsimp only [L]; rw [LinearMap.id_apply, real_inner_self_eq_norm_sq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hϕ₁_ne)
  linarith [mul_nonpos_of_nonneg_of_nonpos zero_le_one (isNegSemidefLinear_neg_id.inner_nonpos μ₁),
    sq_nonneg (r₁ - r₀)]

end PlaneBenchmarks

end PaperLib.ScalarAuxiliaryVariable
