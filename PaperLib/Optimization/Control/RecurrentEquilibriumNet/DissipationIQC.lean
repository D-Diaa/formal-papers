module

public import PaperLib.Optimization.Conic.SProcedure
public import PaperLib.Optimization.Control.StateRollout
public import PaperLib.Optimization.Control.RecurrentEquilibriumNet.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Incremental $(Q, S, R)$-IQCs, REN Dissipation LMIs, and Feedback Contraction

Reusable optimization and robust-control infrastructure for quadratic $(Q, S, R)$-supply rates,
discrete-time incremental integral quadratic constraints (IQCs), strict dissipation linear matrix
inequality (LMI) certificates for Recurrent Equilibrium Networks (RENs), incremental $\ell_2$-gain
and passivity corollaries, and global exponential contraction plus finite incremental $\ell_2$-gain
for IQC-certified feedback interconnections.

## Main declarations

- **Quadratic $(Q, S, R)$-supply rates and incremental IQCs**:
  `PaperLib.Optimization.qsrSupplyRate`, `PaperLib.Optimization.qsrSupplyRate_def`,
  `PaperLib.Optimization.qsrSupplyRate_apply`,
  `PaperLib.Optimization.qsrSupplyRate_eq_dotProduct_fromBlocks`,
  `PaperLib.Optimization.qsrSupplyRate_l2Gain`, `PaperLib.Optimization.qsrSupplyRate_passivity`,
  `PaperLib.Optimization.qsrSupplyRate_zero_right`,
  `PaperLib.Optimization.SatisfiesTrajectoryQSRIQC`,
  `PaperLib.Optimization.satisfiesTrajectoryQSRIQC_def`,
  `PaperLib.Optimization.satisfiesTrajectoryQSRIQC_iff`,
  `PaperLib.Optimization.SatisfiesIncrementalQSRIQC`,
  `PaperLib.Optimization.satisfiesIncrementalQSRIQC_def`,
  `PaperLib.Optimization.satisfiesIncrementalQSRIQC_iff`,
  `PaperLib.Optimization.exists_qsrSupplyRate_le_neg_dotProduct_add`.
- **REN dissipation LMI and storage-decay theorems** (in
  `PaperLib.Optimization.RecurrentEquilibriumNet`): `.dissipationLMIMatrix`,
  `.dissipationLMIMatrix_def`, `.isSymm_dissipationLMIMatrix`,
  `.isWellPosed_of_dissipationLMIMatrix_posDef`, `.dissipation_identity`,
  `.storage_decay_of_dissipationLMIMatrix_posDef`,
  `.satisfiesIncrementalQSRIQC_of_dissipationLMIMatrix_posDef`,
  `.contraction_of_dissipationLMIMatrix_posDef`,
  `.incrementalL2Gain_of_dissipationLMIMatrix_posDef`,
  `.incrementalPassivity_of_dissipationLMIMatrix_posDef`.
- **Feedback interconnection contraction and $\ell_2$-gain**:
  `PaperLib.Optimization.feedback_composite_storage_step`,
  `PaperLib.Optimization.feedback_contraction_of_storage`,
  `PaperLib.Optimization.feedback_l2Gain_of_storage`.
-/

public section

open Matrix
open scoped NNReal

namespace PaperLib.Optimization

/-! ### 1. Quadratic `(Q, S, R)`-Supply Rates and Incremental IQCs -/

section SupplyRate

variable {ι_x ι_y ι_u : Type*}

private lemma dotProduct_elim {α β : Type*} [Fintype α] [Fintype β]
    (a c : α → ℝ) (b d : β → ℝ) :
    Sum.elim a b ⬝ᵥ Sum.elim c d = a ⬝ᵥ c + b ⬝ᵥ d := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma dotProduct_transpose_mulVec {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) (u : β → ℝ) (v : α → ℝ) :
    u ⬝ᵥ (Aᵀ *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  rw [dotProduct_mulVec, ← vecMul_transpose, dotProduct_comm]

/-- Quadratic `(Q, S, R)`-supply rate `dy ⬝ᵥ (Q *ᵥ dy) + 2 * (du ⬝ᵥ (S *ᵥ dy)) + du ⬝ᵥ (R *ᵥ du)`
on output and input increments `dy : ι_y → ℝ` and `du : ι_u → ℝ`. -/
@[expose] def qsrSupplyRate [Fintype ι_y] [Fintype ι_u]
    (Q : Matrix ι_y ι_y ℝ) (S : Matrix ι_u ι_y ℝ) (R : Matrix ι_u ι_u ℝ)
    (dy : ι_y → ℝ) (du : ι_u → ℝ) : ℝ :=
  dy ⬝ᵥ (Q *ᵥ dy) + 2 * (du ⬝ᵥ (S *ᵥ dy)) + du ⬝ᵥ (R *ᵥ du)

/-- Definitional unfolding of `Optimization.qsrSupplyRate`. -/
theorem qsrSupplyRate_def [Fintype ι_y] [Fintype ι_u]
    (Q : Matrix ι_y ι_y ℝ) (S : Matrix ι_u ι_y ℝ) (R : Matrix ι_u ι_u ℝ)
    (dy : ι_y → ℝ) (du : ι_u → ℝ) :
    qsrSupplyRate Q S R dy du =
      dy ⬝ᵥ (Q *ᵥ dy) + 2 * (du ⬝ᵥ (S *ᵥ dy)) + du ⬝ᵥ (R *ᵥ du) := rfl

/-- Evaluation equation for `Optimization.qsrSupplyRate`. -/
@[simp, grind =]
theorem qsrSupplyRate_apply [Fintype ι_y] [Fintype ι_u]
    (Q : Matrix ι_y ι_y ℝ) (S : Matrix ι_u ι_y ℝ) (R : Matrix ι_u ι_u ℝ)
    (dy : ι_y → ℝ) (du : ι_u → ℝ) :
    qsrSupplyRate Q S R dy du =
      dy ⬝ᵥ (Q *ᵥ dy) + 2 * (du ⬝ᵥ (S *ᵥ dy)) + du ⬝ᵥ (R *ᵥ du) := rfl

/-- Block quadratic-form identity expressing `qsrSupplyRate Q S R dy du` as
`[dy; du]ᵀ [Q, Sᵀ; S, R] [dy; du]`. -/
theorem qsrSupplyRate_eq_dotProduct_fromBlocks [Fintype ι_y] [Fintype ι_u]
    (Q : Matrix ι_y ι_y ℝ) (S : Matrix ι_u ι_y ℝ) (R : Matrix ι_u ι_u ℝ)
    (dy : ι_y → ℝ) (du : ι_u → ℝ) :
    (Sum.elim dy du) ⬝ᵥ ((Matrix.fromBlocks Q Sᵀ S R) *ᵥ Sum.elim dy du) =
      qsrSupplyRate Q S R dy du := by
  have hcross : dy ⬝ᵥ (Sᵀ *ᵥ du) = du ⬝ᵥ (S *ᵥ dy) := dotProduct_transpose_mulVec S dy du
  rw [Matrix.fromBlocks_mulVec, dotProduct_elim, dotProduct_add, dotProduct_add]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, hcross, qsrSupplyRate_apply]
  ring

/-- Evaluation of `qsrSupplyRate` at the `ℓ₂`-gain supply triple
`(-γ⁻¹ • 1, 0, γ • 1)`. -/
theorem qsrSupplyRate_l2Gain [Fintype ι_y] [Fintype ι_u] [DecidableEq ι_y] [DecidableEq ι_u]
    (γ : ℝ) (dy : ι_y → ℝ) (du : ι_u → ℝ) :
    qsrSupplyRate (-γ⁻¹ • (1 : Matrix ι_y ι_y ℝ)) 0 (γ • (1 : Matrix ι_u ι_u ℝ)) dy du =
      γ * (du ⬝ᵥ du) - γ⁻¹ * (dy ⬝ᵥ dy) := by
  simp only [qsrSupplyRate_apply, Matrix.zero_mulVec, dotProduct_zero, mul_zero, add_zero,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, neg_mul]
  ring

/-- Evaluation of `qsrSupplyRate` at the passivity supply triple `(0, 1, 0)`. -/
theorem qsrSupplyRate_passivity [Fintype ι_u] [DecidableEq ι_u] (dy du : ι_u → ℝ) :
    qsrSupplyRate (0 : Matrix ι_u ι_u ℝ) 1 0 dy du = 2 * (du ⬝ᵥ dy) := by
  simp [qsrSupplyRate_apply]

/-- Supply-rate identity at zero input increment `du = 0`. -/
@[grind =]
theorem qsrSupplyRate_zero_right [Fintype ι_y] [Fintype ι_u]
    (Q : Matrix ι_y ι_y ℝ) (S : Matrix ι_u ι_y ℝ) (R : Matrix ι_u ι_u ℝ) (dy : ι_y → ℝ) :
    qsrSupplyRate Q S R dy 0 = dy ⬝ᵥ (Q *ᵥ dy) := by
  simp [qsrSupplyRate_apply]

/-- A pair of output/input sequences `(y₁, y₂)` and `(u₁, u₂)` satisfies the discrete-time
incremental `(Q, S, R)`-IQC if every finite-horizon sum of the supply rate from `0` to `T` is
nonnegative. -/
@[expose] def SatisfiesTrajectoryQSRIQC [Fintype ι_y] [Fintype ι_u]
    (Q : Matrix ι_y ι_y ℝ) (S : Matrix ι_u ι_y ℝ) (R : Matrix ι_u ι_u ℝ)
    (y₁ y₂ : ℕ → ι_y → ℝ) (u₁ u₂ : ℕ → ι_u → ℝ) : Prop :=
  ∀ T : ℕ, 0 ≤ ∑ t ∈ Finset.range (T + 1), qsrSupplyRate Q S R (y₁ t - y₂ t) (u₁ t - u₂ t)

/-- Definitional unfolding of `PaperLib.Optimization.SatisfiesTrajectoryQSRIQC`. -/
theorem satisfiesTrajectoryQSRIQC_def [Fintype ι_y] [Fintype ι_u]
    (Q : Matrix ι_y ι_y ℝ) (S : Matrix ι_u ι_y ℝ) (R : Matrix ι_u ι_u ℝ)
    (y₁ y₂ : ℕ → ι_y → ℝ) (u₁ u₂ : ℕ → ι_u → ℝ) :
    SatisfiesTrajectoryQSRIQC Q S R y₁ y₂ u₁ u₂ =
      (∀ T : ℕ, 0 ≤ ∑ t ∈ Finset.range (T + 1),
        qsrSupplyRate Q S R (y₁ t - y₂ t) (u₁ t - u₂ t)) := rfl

/-- Characterization of `PaperLib.Optimization.SatisfiesTrajectoryQSRIQC`. -/
@[grind =]
theorem satisfiesTrajectoryQSRIQC_iff [Fintype ι_y] [Fintype ι_u]
    (Q : Matrix ι_y ι_y ℝ) (S : Matrix ι_u ι_y ℝ) (R : Matrix ι_u ι_u ℝ)
    (y₁ y₂ : ℕ → ι_y → ℝ) (u₁ u₂ : ℕ → ι_u → ℝ) :
    SatisfiesTrajectoryQSRIQC Q S R y₁ y₂ u₁ u₂ ↔
      ∀ T : ℕ, 0 ≤ ∑ t ∈ Finset.range (T + 1),
        qsrSupplyRate Q S R (y₁ t - y₂ t) (u₁ t - u₂ t) := Iff.rfl

/-- A time-invariant discrete-time system `(step, out)` satisfies the incremental `(Q, S, R)`-IQC
if every pair of rolled-out trajectories starting from a common initial state satisfies
`SatisfiesTrajectoryQSRIQC`. -/
@[expose] def SatisfiesIncrementalQSRIQC [Fintype ι_y] [Fintype ι_u]
    (step : (ι_x → ℝ) → (ι_u → ℝ) → (ι_x → ℝ))
    (out : (ι_x → ℝ) → (ι_u → ℝ) → (ι_y → ℝ))
    (Q : Matrix ι_y ι_y ℝ) (S : Matrix ι_u ι_y ℝ) (R : Matrix ι_u ι_u ℝ) : Prop :=
  ∀ (x₀ : ι_x → ℝ) (u₁ u₂ : ℕ → ι_u → ℝ),
    SatisfiesTrajectoryQSRIQC Q S R
      (fun t ↦ out (PaperLib.Dynamics.stateRollout (fun _ ↦ step) x₀ u₁ t) (u₁ t))
      (fun t ↦ out (PaperLib.Dynamics.stateRollout (fun _ ↦ step) x₀ u₂ t) (u₂ t))
      u₁ u₂

/-- Definitional unfolding of `PaperLib.Optimization.SatisfiesIncrementalQSRIQC`. -/
theorem satisfiesIncrementalQSRIQC_def [Fintype ι_y] [Fintype ι_u]
    (step : (ι_x → ℝ) → (ι_u → ℝ) → (ι_x → ℝ))
    (out : (ι_x → ℝ) → (ι_u → ℝ) → (ι_y → ℝ))
    (Q : Matrix ι_y ι_y ℝ) (S : Matrix ι_u ι_y ℝ) (R : Matrix ι_u ι_u ℝ) :
    SatisfiesIncrementalQSRIQC step out Q S R =
      (∀ (x₀ : ι_x → ℝ) (u₁ u₂ : ℕ → ι_u → ℝ),
        SatisfiesTrajectoryQSRIQC Q S R
          (fun t ↦ out (PaperLib.Dynamics.stateRollout (fun _ ↦ step) x₀ u₁ t) (u₁ t))
          (fun t ↦ out (PaperLib.Dynamics.stateRollout (fun _ ↦ step) x₀ u₂ t) (u₂ t))
          u₁ u₂) := rfl

/-- Characterization of `PaperLib.Optimization.SatisfiesIncrementalQSRIQC`. -/
@[grind =]
theorem satisfiesIncrementalQSRIQC_iff [Fintype ι_y] [Fintype ι_u]
    (step : (ι_x → ℝ) → (ι_u → ℝ) → (ι_x → ℝ))
    (out : (ι_x → ℝ) → (ι_u → ℝ) → (ι_y → ℝ))
    (Q : Matrix ι_y ι_y ℝ) (S : Matrix ι_u ι_y ℝ) (R : Matrix ι_u ι_u ℝ) :
    SatisfiesIncrementalQSRIQC step out Q S R ↔
      ∀ (x₀ : ι_x → ℝ) (u₁ u₂ : ℕ → ι_u → ℝ),
        SatisfiesTrajectoryQSRIQC Q S R
          (fun t ↦ out (PaperLib.Dynamics.stateRollout (fun _ ↦ step) x₀ u₁ t) (u₁ t))
          (fun t ↦ out (PaperLib.Dynamics.stateRollout (fun _ ↦ step) x₀ u₂ t) (u₂ t))
          u₁ u₂ := Iff.rfl

private lemma exists_pos_mul_dotProduct_le_of_posDef_gen {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ x : ι → ℝ, μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    simp [dotProduct]
  · let μ : ℝ := Finset.univ.inf' Finset.univ_nonempty hM.1.eigenvalues
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hM.1.eigenvalues
    have hμ_pos : 0 < μ := by
      change 0 < Finset.univ.inf' Finset.univ_nonempty hM.1.eigenvalues
      rw [hi₀]
      exact hM.eigenvalues_pos i₀
    refine ⟨μ, hμ_pos, fun x ↦ ?_⟩
    let U := hM.1.eigenvectorUnitary
    let Ddiff : Matrix ι ι ℝ := Matrix.diagonal (fun i ↦ hM.1.eigenvalues i - μ)
    have hDdiff_psd : Ddiff.PosSemidef :=
      Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ i))
    have hspec : M - μ • (1 : Matrix ι ι ℝ) =
        Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U Ddiff := by
      have hm : M = Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U
          (Matrix.diagonal hM.1.eigenvalues) := hM.1.spectral_theorem
      have hd : Matrix.diagonal hM.1.eigenvalues - μ • (1 : Matrix ι ι ℝ) = Ddiff := by
        ext i j
        by_cases hij : i = j <;> simp [Ddiff, hij]
      calc M - μ • (1 : Matrix ι ι ℝ)
          = Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U
              (Matrix.diagonal hM.1.eigenvalues) - μ • 1 := by rw [← hm]
        _ = Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U
              (Matrix.diagonal hM.1.eigenvalues - μ • 1) := by rw [map_sub, map_smul, map_one]
        _ = Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U Ddiff := by rw [hd]
    have hpsd : (M - μ • (1 : Matrix ι ι ℝ)).PosSemidef := by
      rw [hspec, Unitary.conjStarAlgAut_apply]
      exact hDdiff_psd.mul_mul_conjTranspose_same (U : Matrix ι ι ℝ)
    have hnonneg := hpsd.dotProduct_mulVec_nonneg x
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      sub_nonneg] at hnonneg
    simpa [dotProduct_smul, smul_eq_mul] using hnonneg

private lemma exists_dotProduct_mulVec_le_pos_gen {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ x : ι → ℝ, x ⬝ᵥ (M *ᵥ x) ≤ μ * (x ⬝ᵥ x) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    simp [dotProduct]
  · let μ : ℝ := Finset.univ.sup' Finset.univ_nonempty hM.1.eigenvalues
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hM.1.eigenvalues
    have hμ_pos : 0 < μ := by
      change 0 < Finset.univ.sup' Finset.univ_nonempty hM.1.eigenvalues
      rw [hi₀]
      exact hM.eigenvalues_pos i₀
    refine ⟨μ, hμ_pos, fun x ↦ ?_⟩
    let U := hM.1.eigenvectorUnitary
    let Ddiff : Matrix ι ι ℝ := Matrix.diagonal (fun i ↦ μ - hM.1.eigenvalues i)
    have hDdiff_psd : Ddiff.PosSemidef :=
      Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (Finset.le_sup' _ (Finset.mem_univ i))
    have hspec : μ • (1 : Matrix ι ι ℝ) - M =
        Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U Ddiff := by
      have hm : M = Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U
          (Matrix.diagonal hM.1.eigenvalues) := hM.1.spectral_theorem
      have hd : μ • (1 : Matrix ι ι ℝ) - Matrix.diagonal hM.1.eigenvalues = Ddiff := by
        ext i j
        by_cases hij : i = j <;> simp [Ddiff, hij]
      calc μ • (1 : Matrix ι ι ℝ) - M
          = μ • 1 - Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U
              (Matrix.diagonal hM.1.eigenvalues) := by rw [← hm]
        _ = Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U
              (μ • 1 - Matrix.diagonal hM.1.eigenvalues) := by rw [map_sub, map_smul, map_one]
        _ = Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U Ddiff := by rw [hd]
    have hpsd : (μ • (1 : Matrix ι ι ℝ) - M).PosSemidef := by
      rw [hspec, Unitary.conjStarAlgAut_apply]
      exact hDdiff_psd.mul_mul_conjTranspose_same (U : Matrix ι ι ℝ)
    have hnonneg := hpsd.dotProduct_mulVec_nonneg x
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      sub_nonneg] at hnonneg
    simpa [dotProduct_smul, smul_eq_mul] using hnonneg

private lemma dotProduct_mulVec_le_frob {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (M *ᵥ x) ≤ Real.sqrt (∑ i : ι, ∑ j : ι, M i j ^ 2) * (x ⬝ᵥ x) := by
  have hxx_nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  let c : ℝ := ∑ i : ι, ∑ j : ι, M i j ^ 2
  have hc_nn : 0 ≤ c := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hMv : (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ c * (x ⬝ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp_rw [← sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) x
  have hcs : (x ⬝ᵥ (M *ᵥ x)) ^ 2 ≤ (x ⬝ᵥ x) * ((M *ᵥ x) ⬝ᵥ (M *ᵥ x)) := by
    simpa [dotProduct, ← sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (M *ᵥ x)
  have hsq : (x ⬝ᵥ (M *ᵥ x)) ^ 2 ≤ (Real.sqrt c * (x ⬝ᵥ x)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc_nn]
    calc (x ⬝ᵥ (M *ᵥ x)) ^ 2
        ≤ (x ⬝ᵥ x) * ((M *ᵥ x) ⬝ᵥ (M *ᵥ x)) := hcs
      _ ≤ (x ⬝ᵥ x) * (c * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left hMv hxx_nn
      _ = c * (x ⬝ᵥ x) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg c) hxx_nn)

/-- Completing-the-square dissipation estimate: when `(-Q).PosDef`, there exist `qmin > 0` and
`rmax ≥ 0` such that `qsrSupplyRate Q S R dy du ≤ -(qmin / 2) * (dy ⬝ᵥ dy) + rmax * (du ⬝ᵥ du)`
for all `dy` and `du`. -/
theorem exists_qsrSupplyRate_le_neg_dotProduct_add [Fintype ι_y] [Fintype ι_u]
    {Q : Matrix ι_y ι_y ℝ} (S : Matrix ι_u ι_y ℝ) (R : Matrix ι_u ι_u ℝ)
    (hQ : (-Q).PosDef) :
    ∃ qmin rmax : ℝ, 0 < qmin ∧ 0 ≤ rmax ∧
      ∀ (dy : ι_y → ℝ) (du : ι_u → ℝ),
        qsrSupplyRate Q S R dy du ≤ -(qmin / 2) * (dy ⬝ᵥ dy) + rmax * (du ⬝ᵥ du) := by
  classical
  obtain ⟨qmin, hqmin_pos, hqmin⟩ := exists_pos_mul_dotProduct_le_of_posDef_gen hQ
  have hQ_symm : Q.IsSymm := by
    rw [Matrix.IsSymm]
    have hs : (-Q)ᵀ = -Q := hQ.isHermitian.isSymm.eq
    simpa using congrArg Neg.neg hs
  have hQ_unit : IsUnit Q := by simpa using hQ.isUnit.neg
  have hQ_mul_inv : Q * Q⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ_unit)
  let M : Matrix ι_u ι_u ℝ := R - (2 : ℝ) • (S * Q⁻¹ * Sᵀ)
  let rmax : ℝ := Real.sqrt (∑ i : ι_u, ∑ j : ι_u, M i j ^ 2)
  refine ⟨qmin, rmax, hqmin_pos, Real.sqrt_nonneg _, fun dy du ↦ ?_⟩
  let z : ι_y → ℝ := dy + (2 : ℝ) • (Q⁻¹ *ᵥ (Sᵀ *ᵥ du))
  have hz_nonpos : z ⬝ᵥ (Q *ᵥ z) ≤ 0 := by
    have hpos : 0 ≤ z ⬝ᵥ ((-Q) *ᵥ z) := hQ.posSemidef.dotProduct_mulVec_nonneg z
    simpa [Matrix.neg_mulVec, dotProduct_neg] using hpos
  have hdy_nonpos : qmin * (dy ⬝ᵥ dy) ≤ -(dy ⬝ᵥ (Q *ᵥ dy)) := by
    simpa [Matrix.neg_mulVec, dotProduct_neg] using hqmin dy
  have hcross2 : dy ⬝ᵥ (Q *ᵥ (Q⁻¹ *ᵥ (Sᵀ *ᵥ du))) = du ⬝ᵥ (S *ᵥ dy) := by
    rw [mulVec_mulVec, hQ_mul_inv, one_mulVec, dotProduct_transpose_mulVec]
  have hcross1 : (Q⁻¹ *ᵥ (Sᵀ *ᵥ du)) ⬝ᵥ (Q *ᵥ dy) = du ⬝ᵥ (S *ᵥ dy) := by
    calc
      (Q⁻¹ *ᵥ (Sᵀ *ᵥ du)) ⬝ᵥ (Q *ᵥ dy) = (Q⁻¹ *ᵥ (Sᵀ *ᵥ du)) ⬝ᵥ (Qᵀ *ᵥ dy) := by
        rw [hQ_symm.eq]
      _ = dy ⬝ᵥ (Q *ᵥ (Q⁻¹ *ᵥ (Sᵀ *ᵥ du))) := dotProduct_transpose_mulVec Q _ _
      _ = du ⬝ᵥ (S *ᵥ dy) := hcross2
  have hquad : (Q⁻¹ *ᵥ (Sᵀ *ᵥ du)) ⬝ᵥ (Q *ᵥ (Q⁻¹ *ᵥ (Sᵀ *ᵥ du))) =
      du ⬝ᵥ ((S * Q⁻¹ * Sᵀ) *ᵥ du) := by
    calc
      (Q⁻¹ *ᵥ (Sᵀ *ᵥ du)) ⬝ᵥ (Q *ᵥ (Q⁻¹ *ᵥ (Sᵀ *ᵥ du))) =
          (Q⁻¹ *ᵥ (Sᵀ *ᵥ du)) ⬝ᵥ ((Q * Q⁻¹) *ᵥ (Sᵀ *ᵥ du)) := by
        rw [← Matrix.mulVec_mulVec (Sᵀ *ᵥ du) Q Q⁻¹]
      _ = (Q⁻¹ *ᵥ (Sᵀ *ᵥ du)) ⬝ᵥ (Sᵀ *ᵥ du) := by rw [hQ_mul_inv, one_mulVec]
      _ = du ⬝ᵥ (S *ᵥ (Q⁻¹ *ᵥ (Sᵀ *ᵥ du))) := dotProduct_transpose_mulVec S _ _
      _ = du ⬝ᵥ ((S * Q⁻¹ * Sᵀ) *ᵥ du) := by rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have hhalf_eq : qsrSupplyRate Q S R dy du =
      (1 / 2 : ℝ) * (dy ⬝ᵥ (Q *ᵥ dy)) + (1 / 2 : ℝ) * (z ⬝ᵥ (Q *ᵥ z)) +
        du ⬝ᵥ (M *ᵥ du) := by
    have hz_expand : z ⬝ᵥ (Q *ᵥ z) =
        dy ⬝ᵥ (Q *ᵥ dy) + 4 * (du ⬝ᵥ (S *ᵥ dy)) + 4 * (du ⬝ᵥ ((S * Q⁻¹ * Sᵀ) *ᵥ du)) := by
      simp only [z, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, hcross1, hcross2, hquad]
      ring
    have hM_expand : du ⬝ᵥ (M *ᵥ du) =
        du ⬝ᵥ (R *ᵥ du) - 2 * (du ⬝ᵥ ((S * Q⁻¹ * Sᵀ) *ᵥ du)) := by
      simp [M, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [qsrSupplyRate_apply, hz_expand, hM_expand]
    ring
  have hM_le : du ⬝ᵥ (M *ᵥ du) ≤ rmax * (du ⬝ᵥ du) := dotProduct_mulVec_le_frob M du
  linarith

end SupplyRate

namespace RecurrentEquilibriumNet

/-! ### 2. REN Dissipation LMI and Quadratic Incremental Storage -/

section DissipationLMI

variable {n_x n_v n_u n_y : ℕ}

private lemma dotProduct_elim2 {α β : Type*} [Fintype α] [Fintype β]
    (a c : α → ℝ) (b d : β → ℝ) :
    Sum.elim a b ⬝ᵥ Sum.elim c d = a ⬝ᵥ c + b ⬝ᵥ d := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma dotProduct_transpose_mulVec2 {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) (u : β → ℝ) (v : α → ℝ) :
    u ⬝ᵥ (Aᵀ *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  rw [dotProduct_mulVec, ← vecMul_transpose, dotProduct_comm]

private lemma fromCols_lift_mulVec {m : Type*}
    (M₁ : Matrix m (Fin n_x) ℝ) (M₂ : Matrix m (Fin n_v) ℝ) (M₃ : Matrix m (Fin n_u) ℝ)
    (dx : Fin n_x → ℝ) (dw : Fin n_v → ℝ) (du : Fin n_u → ℝ) :
    Matrix.fromCols M₁ (Matrix.fromCols M₂ M₃) *ᵥ Sum.elim dx (Sum.elim dw du) =
      M₁ *ᵥ dx + M₂ *ᵥ dw + M₃ *ᵥ du := by
  rw [Matrix.fromCols_mulVec_sumElim, Matrix.fromCols_mulVec_sumElim]
  abel

/-- The `(n_x + n_v + n_u) × (n_x + n_v + n_u)` symmetric REN dissipation LMI matrix
$\mathcal{L}(P, \Lambda; Q, S, R)$ with `2 • diag Λ - diag Λ * D₁₁ - D₁₁ᵀ * diag Λ` in the
`(2, 2)` block and `+ [C₂ᵀ; D₂₁ᵀ; D₂₂ᵀ] * Q * [C₂ D₂₁ D₂₂]` for the output quadratic form. -/
@[expose] def dissipationLMIMatrix (net : RecurrentEquilibriumNet n_x n_v n_u n_y)
    (P : Matrix (Fin n_x) (Fin n_x) ℝ) (Λ : Fin n_v → ℝ)
    (Q : Matrix (Fin n_y) (Fin n_y) ℝ) (S : Matrix (Fin n_u) (Fin n_y) ℝ)
    (R : Matrix (Fin n_u) (Fin n_u) ℝ) :
    Matrix (Fin n_x ⊕ (Fin n_v ⊕ Fin n_u)) (Fin n_x ⊕ (Fin n_v ⊕ Fin n_u)) ℝ :=
  let diagΛ := Matrix.diagonal Λ
  let base22 := Matrix.fromBlocks
    ((2 : ℝ) • diagΛ - diagΛ * net.D₁₁ - net.D₁₁ᵀ * diagΛ)
    (net.D₂₁ᵀ * Sᵀ - diagΛ * net.D₁₂)
    (S * net.D₂₁ - net.D₁₂ᵀ * diagΛ)
    (R + S * net.D₂₂ + net.D₂₂ᵀ * Sᵀ)
  let base := Matrix.fromBlocks
    P
    (Matrix.fromCols (-(net.C₁ᵀ * diagΛ)) (net.C₂ᵀ * Sᵀ))
    (Matrix.fromRows (-(diagΛ * net.C₁)) (S * net.C₂))
    base22
  let Ablk := Matrix.fromCols net.A (Matrix.fromCols net.B₁ net.B₂)
  let Cblk := Matrix.fromCols net.C₂ (Matrix.fromCols net.D₂₁ net.D₂₂)
  base - Ablkᵀ * P * Ablk + Cblkᵀ * Q * Cblk

/-- Definitional unfolding of `RecurrentEquilibriumNet.dissipationLMIMatrix`. -/
theorem dissipationLMIMatrix_def (net : RecurrentEquilibriumNet n_x n_v n_u n_y)
    (P : Matrix (Fin n_x) (Fin n_x) ℝ) (Λ : Fin n_v → ℝ)
    (Q : Matrix (Fin n_y) (Fin n_y) ℝ) (S : Matrix (Fin n_u) (Fin n_y) ℝ)
    (R : Matrix (Fin n_u) (Fin n_u) ℝ) :
    net.dissipationLMIMatrix P Λ Q S R =
      Matrix.fromBlocks
        P
        (Matrix.fromCols (-(net.C₁ᵀ * Matrix.diagonal Λ)) (net.C₂ᵀ * Sᵀ))
        (Matrix.fromRows (-(Matrix.diagonal Λ * net.C₁)) (S * net.C₂))
        (Matrix.fromBlocks
          ((2 : ℝ) • Matrix.diagonal Λ - Matrix.diagonal Λ * net.D₁₁ -
            net.D₁₁ᵀ * Matrix.diagonal Λ)
          (net.D₂₁ᵀ * Sᵀ - Matrix.diagonal Λ * net.D₁₂)
          (S * net.D₂₁ - net.D₁₂ᵀ * Matrix.diagonal Λ)
          (R + S * net.D₂₂ + net.D₂₂ᵀ * Sᵀ)) -
      (Matrix.fromCols net.A (Matrix.fromCols net.B₁ net.B₂))ᵀ * P *
        (Matrix.fromCols net.A (Matrix.fromCols net.B₁ net.B₂)) +
      (Matrix.fromCols net.C₂ (Matrix.fromCols net.D₂₁ net.D₂₂))ᵀ * Q *
        (Matrix.fromCols net.C₂ (Matrix.fromCols net.D₂₁ net.D₂₂)) := rfl

private def dissipationLMIBase (net : RecurrentEquilibriumNet n_x n_v n_u n_y)
    (P : Matrix (Fin n_x) (Fin n_x) ℝ) (Λ : Fin n_v → ℝ)
    (S : Matrix (Fin n_u) (Fin n_y) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ) :
    Matrix (Fin n_x ⊕ (Fin n_v ⊕ Fin n_u)) (Fin n_x ⊕ (Fin n_v ⊕ Fin n_u)) ℝ :=
  Matrix.fromBlocks
    P
    (Matrix.fromCols (-(net.C₁ᵀ * Matrix.diagonal Λ)) (net.C₂ᵀ * Sᵀ))
    (Matrix.fromRows (-(Matrix.diagonal Λ * net.C₁)) (S * net.C₂))
    (Matrix.fromBlocks
      ((2 : ℝ) • Matrix.diagonal Λ - Matrix.diagonal Λ * net.D₁₁ -
        net.D₁₁ᵀ * Matrix.diagonal Λ)
      (net.D₂₁ᵀ * Sᵀ - Matrix.diagonal Λ * net.D₁₂)
      (S * net.D₂₁ - net.D₁₂ᵀ * Matrix.diagonal Λ)
      (R + S * net.D₂₂ + net.D₂₂ᵀ * Sᵀ))

private lemma dissipationLMIMatrix_eq_base (net : RecurrentEquilibriumNet n_x n_v n_u n_y)
    (P : Matrix (Fin n_x) (Fin n_x) ℝ) (Λ : Fin n_v → ℝ)
    (Q : Matrix (Fin n_y) (Fin n_y) ℝ) (S : Matrix (Fin n_u) (Fin n_y) ℝ)
    (R : Matrix (Fin n_u) (Fin n_u) ℝ) :
    net.dissipationLMIMatrix P Λ Q S R =
      dissipationLMIBase net P Λ S R -
        (Matrix.fromCols net.A (Matrix.fromCols net.B₁ net.B₂))ᵀ * P *
          (Matrix.fromCols net.A (Matrix.fromCols net.B₁ net.B₂)) +
        (Matrix.fromCols net.C₂ (Matrix.fromCols net.D₂₁ net.D₂₂))ᵀ * Q *
          (Matrix.fromCols net.C₂ (Matrix.fromCols net.D₂₁ net.D₂₂)) := rfl

/-- Symmetry of `net.dissipationLMIMatrix P Λ Q S R` when `P`, `Q`, and `R` are symmetric. -/
theorem isSymm_dissipationLMIMatrix (net : RecurrentEquilibriumNet n_x n_v n_u n_y)
    {P : Matrix (Fin n_x) (Fin n_x) ℝ} (hP : P.IsSymm) (Λ : Fin n_v → ℝ)
    {Q : Matrix (Fin n_y) (Fin n_y) ℝ} (hQ : Q.IsSymm) (S : Matrix (Fin n_u) (Fin n_y) ℝ)
    {R : Matrix (Fin n_u) (Fin n_u) ℝ} (hR : R.IsSymm) :
    (net.dissipationLMIMatrix P Λ Q S R).IsSymm := by
  rw [dissipationLMIMatrix_eq_base]
  have hbase22 : (Matrix.fromBlocks
      ((2 : ℝ) • Matrix.diagonal Λ - Matrix.diagonal Λ * net.D₁₁ -
        net.D₁₁ᵀ * Matrix.diagonal Λ)
      (net.D₂₁ᵀ * Sᵀ - Matrix.diagonal Λ * net.D₁₂)
      (S * net.D₂₁ - net.D₁₂ᵀ * Matrix.diagonal Λ)
      (R + S * net.D₂₂ + net.D₂₂ᵀ * Sᵀ)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.fromBlocks_transpose]
    congr 1
    · simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
        Matrix.diagonal_transpose, Matrix.transpose_transpose]
      abel
    · simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.diagonal_transpose,
        Matrix.transpose_transpose]
    · simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.diagonal_transpose,
        Matrix.transpose_transpose]
    · simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, hR.eq]
      abel
  have hbase : (dissipationLMIBase net P Λ S R).IsSymm := by
    rw [dissipationLMIBase, Matrix.IsSymm, Matrix.fromBlocks_transpose, hP.eq, hbase22.eq]
    congr 1
    · simp only [Matrix.transpose_fromRows, Matrix.transpose_neg, Matrix.transpose_mul,
        Matrix.diagonal_transpose]
    · simp only [Matrix.transpose_fromCols, Matrix.transpose_neg, Matrix.transpose_mul,
        Matrix.diagonal_transpose, Matrix.transpose_transpose]
  have hA : ((Matrix.fromCols net.A (Matrix.fromCols net.B₁ net.B₂))ᵀ * P *
      (Matrix.fromCols net.A (Matrix.fromCols net.B₁ net.B₂))).IsSymm := by
    rw [Matrix.IsSymm, Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hP.eq, Matrix.mul_assoc]
  have hC : ((Matrix.fromCols net.C₂ (Matrix.fromCols net.D₂₁ net.D₂₂))ᵀ * Q *
      (Matrix.fromCols net.C₂ (Matrix.fromCols net.D₂₁ net.D₂₂))).IsSymm := by
    rw [Matrix.IsSymm, Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hQ.eq, Matrix.mul_assoc]
  exact (hbase.sub hA).add hC

private lemma dotProduct_dissipationLMIMatrix_zero_diag
    (net : RecurrentEquilibriumNet n_x n_v n_u n_y)
    (P : Matrix (Fin n_x) (Fin n_x) ℝ) (Λ : Fin n_v → ℝ)
    (Q : Matrix (Fin n_y) (Fin n_y) ℝ) (S : Matrix (Fin n_u) (Fin n_y) ℝ)
    (R : Matrix (Fin n_u) (Fin n_u) ℝ) (dw : Fin n_v → ℝ) :
    (Sum.elim 0 (Sum.elim dw 0)) ⬝ᵥ
        (net.dissipationLMIMatrix P Λ Q S R *ᵥ Sum.elim 0 (Sum.elim dw 0)) =
      dw ⬝ᵥ (((2 : ℝ) • Matrix.diagonal Λ - Matrix.diagonal Λ * net.D₁₁ -
        net.D₁₁ᵀ * Matrix.diagonal Λ) *ᵥ dw) -
        (net.B₁ *ᵥ dw) ⬝ᵥ (P *ᵥ (net.B₁ *ᵥ dw)) +
        (net.D₂₁ *ᵥ dw) ⬝ᵥ (Q *ᵥ (net.D₂₁ *ᵥ dw)) := by
  have hξA : Matrix.fromCols net.A (Matrix.fromCols net.B₁ net.B₂) *ᵥ
      Sum.elim 0 (Sum.elim dw 0) = net.B₁ *ᵥ dw := by
    rw [fromCols_lift_mulVec]
    simp
  have hξC : Matrix.fromCols net.C₂ (Matrix.fromCols net.D₂₁ net.D₂₂) *ᵥ
      Sum.elim 0 (Sum.elim dw 0) = net.D₂₁ *ᵥ dw := by
    rw [fromCols_lift_mulVec]
    simp
  rw [dissipationLMIMatrix_eq_base]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_add, dotProduct_sub]
  have hA : Sum.elim (0 : Fin n_x → ℝ) (Sum.elim dw (0 : Fin n_u → ℝ)) ⬝ᵥ
      (((Matrix.fromCols net.A (Matrix.fromCols net.B₁ net.B₂))ᵀ * P *
        (Matrix.fromCols net.A (Matrix.fromCols net.B₁ net.B₂))) *ᵥ
        Sum.elim 0 (Sum.elim dw 0)) = (net.B₁ *ᵥ dw) ⬝ᵥ (P *ᵥ (net.B₁ *ᵥ dw)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hξA,
      dotProduct_transpose_mulVec2, hξA, dotProduct_comm]
  have hC : Sum.elim (0 : Fin n_x → ℝ) (Sum.elim dw (0 : Fin n_u → ℝ)) ⬝ᵥ
      (((Matrix.fromCols net.C₂ (Matrix.fromCols net.D₂₁ net.D₂₂))ᵀ * Q *
        (Matrix.fromCols net.C₂ (Matrix.fromCols net.D₂₁ net.D₂₂))) *ᵥ
        Sum.elim 0 (Sum.elim dw 0)) = (net.D₂₁ *ᵥ dw) ⬝ᵥ (Q *ᵥ (net.D₂₁ *ᵥ dw)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hξC,
      dotProduct_transpose_mulVec2, hξC, dotProduct_comm]
  have hbase : Sum.elim (0 : Fin n_x → ℝ) (Sum.elim dw (0 : Fin n_u → ℝ)) ⬝ᵥ
      (dissipationLMIBase net P Λ S R *ᵥ Sum.elim 0 (Sum.elim dw 0)) =
      dw ⬝ᵥ (((2 : ℝ) • Matrix.diagonal Λ - Matrix.diagonal Λ * net.D₁₁ -
        net.D₁₁ᵀ * Matrix.diagonal Λ) *ᵥ dw) := by
    rw [dissipationLMIBase, Matrix.fromBlocks_mulVec, dotProduct_elim2, zero_dotProduct, zero_add]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_zero,
      Matrix.fromBlocks_mulVec, zero_add, add_zero, dotProduct_elim2, zero_dotProduct]
  rw [hA, hC, hbase]
  simp only [Matrix.sub_mulVec, dotProduct_sub]

/-- **Well-posedness from strict REN dissipation LMI.** Whenever `P` is positive semidefinite,
`-Q` is positive semidefinite, `Λ` is strictly positive, and `net.dissipationLMIMatrix P Λ Q S R`
is positive definite, the `(2, 2)` block `2 • diag Λ - diag Λ * D₁₁ - D₁₁ᵀ * diag Λ` is positive
definite and hence `net` is well-posed. -/
theorem isWellPosed_of_dissipationLMIMatrix_posDef
    (net : RecurrentEquilibriumNet n_x n_v n_u n_y)
    {P : Matrix (Fin n_x) (Fin n_x) ℝ} (hP : P.PosSemidef)
    {Λ : Fin n_v → ℝ} (hΛ : ∀ i, 0 < Λ i)
    {Q : Matrix (Fin n_y) (Fin n_y) ℝ} (hQ : (-Q).PosSemidef)
    (S : Matrix (Fin n_u) (Fin n_y) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (hL : (net.dissipationLMIMatrix P Λ Q S R).PosDef) :
    net.IsWellPosed := by
  let M : Matrix (Fin n_v) (Fin n_v) ℝ :=
    (2 : ℝ) • Matrix.diagonal Λ - Matrix.diagonal Λ * net.D₁₁ - net.D₁₁ᵀ * Matrix.diagonal Λ
  have hM_symm : M.IsSymm := by
    rw [Matrix.IsSymm]
    simp only [M, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.diagonal_transpose, Matrix.transpose_transpose]
    abel
  have hM_pd : M.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_iff_isSymm.mpr hM_symm, ?_⟩
    intro dw hdw
    have hξ : Sum.elim (0 : Fin n_x → ℝ) (Sum.elim dw (0 : Fin n_u → ℝ)) ≠ 0 := by
      intro h0
      exact hdw (funext fun i ↦ congrFun h0 (Sum.inr (Sum.inl i)))
    have hpos := hL.dotProduct_mulVec_pos hξ
    rw [star_trivial, dotProduct_dissipationLMIMatrix_zero_diag] at hpos
    have hB : 0 ≤ (net.B₁ *ᵥ dw) ⬝ᵥ (P *ᵥ (net.B₁ *ᵥ dw)) :=
      hP.dotProduct_mulVec_nonneg (net.B₁ *ᵥ dw)
    have hD : (net.D₂₁ *ᵥ dw) ⬝ᵥ (Q *ᵥ (net.D₂₁ *ᵥ dw)) ≤ 0 := by
      have h1 := hQ.dotProduct_mulVec_nonneg (net.D₂₁ *ᵥ dw)
      simpa [Matrix.neg_mulVec, dotProduct_neg] using h1
    rw [star_trivial]
    linarith
  exact net.isWellPosed_of_posDef_diagSub Λ hΛ hM_pd

/-- **Exact algebraic incremental dissipation identity** for any REN increment `(dx, dw, du)`
with `dx_next = A dx + B₁ dw + B₂ du`, `dv = C₁ dx + D₁₁ dw + D₁₂ du`, and
`dy = C₂ dx + D₂₁ dw + D₂₂ du`. -/
theorem dissipation_identity (net : RecurrentEquilibriumNet n_x n_v n_u n_y)
    (P : Matrix (Fin n_x) (Fin n_x) ℝ) (Λ : Fin n_v → ℝ)
    (Q : Matrix (Fin n_y) (Fin n_y) ℝ) (S : Matrix (Fin n_u) (Fin n_y) ℝ)
    (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (dx : Fin n_x → ℝ) (dw : Fin n_v → ℝ) (du : Fin n_u → ℝ) :
    let dx_next := net.A *ᵥ dx + net.B₁ *ᵥ dw + net.B₂ *ᵥ du
    let dv := net.C₁ *ᵥ dx + net.D₁₁ *ᵥ dw + net.D₁₂ *ᵥ du
    let dy := net.C₂ *ᵥ dx + net.D₂₁ *ᵥ dw + net.D₂₂ *ᵥ du
    let ξ := Sum.elim dx (Sum.elim dw du)
    dx_next ⬝ᵥ (P *ᵥ dx_next) - dx ⬝ᵥ (P *ᵥ dx) =
      qsrSupplyRate Q S R dy du -
        (Sum.elim dv dw) ⬝ᵥ
          ((Matrix.fromBlocks 0 (Matrix.diagonal Λ) (Matrix.diagonal Λ)
            ((-2 : ℝ) • Matrix.diagonal Λ)) *ᵥ Sum.elim dv dw) -
        ξ ⬝ᵥ (net.dissipationLMIMatrix P Λ Q S R *ᵥ ξ) := by
  intro dx_next dv dy ξ
  have hξA : Matrix.fromCols net.A (Matrix.fromCols net.B₁ net.B₂) *ᵥ ξ = dx_next :=
    fromCols_lift_mulVec net.A net.B₁ net.B₂ dx dw du
  have hξC : Matrix.fromCols net.C₂ (Matrix.fromCols net.D₂₁ net.D₂₂) *ᵥ ξ = dy :=
    fromCols_lift_mulVec net.C₂ net.D₂₁ net.D₂₂ dx dw du
  have hA : ξ ⬝ᵥ (((Matrix.fromCols net.A (Matrix.fromCols net.B₁ net.B₂))ᵀ * P *
      (Matrix.fromCols net.A (Matrix.fromCols net.B₁ net.B₂))) *ᵥ ξ) =
      dx_next ⬝ᵥ (P *ᵥ dx_next) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hξA,
      dotProduct_transpose_mulVec2, hξA, dotProduct_comm]
  have hC : ξ ⬝ᵥ (((Matrix.fromCols net.C₂ (Matrix.fromCols net.D₂₁ net.D₂₂))ᵀ * Q *
      (Matrix.fromCols net.C₂ (Matrix.fromCols net.D₂₁ net.D₂₂))) *ᵥ ξ) =
      dy ⬝ᵥ (Q *ᵥ dy) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hξC,
      dotProduct_transpose_mulVec2, hξC, dotProduct_comm]
  have hdiag_sym : (Matrix.diagonal Λ).IsSymm := Matrix.diagonal_transpose Λ
  have hd1 : dx ⬝ᵥ ((net.C₁ᵀ * Matrix.diagonal Λ) *ᵥ dw) =
      dw ⬝ᵥ ((Matrix.diagonal Λ * net.C₁) *ᵥ dx) := by
    have ht : (Matrix.diagonal Λ * net.C₁)ᵀ = net.C₁ᵀ * Matrix.diagonal Λ := by
      rw [Matrix.transpose_mul, hdiag_sym.eq]
    rw [← ht, dotProduct_transpose_mulVec2]
  have hd2 : dx ⬝ᵥ ((net.C₂ᵀ * Sᵀ) *ᵥ du) = du ⬝ᵥ ((S * net.C₂) *ᵥ dx) := by
    have ht : (S * net.C₂)ᵀ = net.C₂ᵀ * Sᵀ := Matrix.transpose_mul S net.C₂
    rw [← ht, dotProduct_transpose_mulVec2]
  have hd3 : dw ⬝ᵥ ((net.D₁₁ᵀ * Matrix.diagonal Λ) *ᵥ dw) =
      dw ⬝ᵥ ((Matrix.diagonal Λ * net.D₁₁) *ᵥ dw) := by
    have ht : (Matrix.diagonal Λ * net.D₁₁)ᵀ = net.D₁₁ᵀ * Matrix.diagonal Λ := by
      rw [Matrix.transpose_mul, hdiag_sym.eq]
    rw [← ht, dotProduct_transpose_mulVec2]
  have hd4 : dw ⬝ᵥ ((net.D₂₁ᵀ * Sᵀ) *ᵥ du) = du ⬝ᵥ ((S * net.D₂₁) *ᵥ dw) := by
    have ht : (S * net.D₂₁)ᵀ = net.D₂₁ᵀ * Sᵀ := Matrix.transpose_mul S net.D₂₁
    rw [← ht, dotProduct_transpose_mulVec2]
  have hd5 : du ⬝ᵥ ((net.D₁₂ᵀ * Matrix.diagonal Λ) *ᵥ dw) =
      dw ⬝ᵥ ((Matrix.diagonal Λ * net.D₁₂) *ᵥ du) := by
    have ht : (Matrix.diagonal Λ * net.D₁₂)ᵀ = net.D₁₂ᵀ * Matrix.diagonal Λ := by
      rw [Matrix.transpose_mul, hdiag_sym.eq]
    rw [← ht, dotProduct_transpose_mulVec2]
  have hd6 : du ⬝ᵥ ((net.D₂₂ᵀ * Sᵀ) *ᵥ du) = du ⬝ᵥ ((S * net.D₂₂) *ᵥ du) := by
    have ht : (S * net.D₂₂)ᵀ = net.D₂₂ᵀ * Sᵀ := Matrix.transpose_mul S net.D₂₂
    rw [← ht, dotProduct_transpose_mulVec2]
  have hbase : ξ ⬝ᵥ (dissipationLMIBase net P Λ S R *ᵥ ξ) =
      dx ⬝ᵥ (P *ᵥ dx) -
        2 * (dw ⬝ᵥ ((Matrix.diagonal Λ * net.C₁) *ᵥ dx)) +
        2 * (du ⬝ᵥ ((S * net.C₂) *ᵥ dx)) +
        2 * (dw ⬝ᵥ (Matrix.diagonal Λ *ᵥ dw)) -
        2 * (dw ⬝ᵥ ((Matrix.diagonal Λ * net.D₁₁) *ᵥ dw)) +
        2 * (du ⬝ᵥ ((S * net.D₂₁) *ᵥ dw)) -
        2 * (dw ⬝ᵥ ((Matrix.diagonal Λ * net.D₁₂) *ᵥ du)) +
        du ⬝ᵥ (R *ᵥ du) + 2 * (du ⬝ᵥ ((S * net.D₂₂) *ᵥ du)) := by
    simp only [ξ, dissipationLMIBase]
    rw [Matrix.fromBlocks_mulVec, dotProduct_elim2]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.fromCols_mulVec_sumElim,
      Matrix.fromRows_mulVec, Matrix.fromBlocks_mulVec]
    simp only [dotProduct_add, dotProduct_elim2,
      Matrix.neg_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_neg, dotProduct_smul, smul_eq_mul,
      hd1, hd2, hd3, hd4, hd5, hd6]
    ring
  have hSdy : du ⬝ᵥ (S *ᵥ dy) =
      du ⬝ᵥ ((S * net.C₂) *ᵥ dx) + du ⬝ᵥ ((S * net.D₂₁) *ᵥ dw) +
        du ⬝ᵥ ((S * net.D₂₂) *ᵥ du) := by
    simp only [dy, Matrix.mulVec_add, dotProduct_add, Matrix.mulVec_mulVec]
  have hiqc : (Sum.elim dv dw) ⬝ᵥ
      ((Matrix.fromBlocks 0 (Matrix.diagonal Λ) (Matrix.diagonal Λ)
        ((-2 : ℝ) • Matrix.diagonal Λ)) *ᵥ Sum.elim dv dw) =
      2 * (dw ⬝ᵥ ((Matrix.diagonal Λ * net.C₁) *ᵥ dx)) +
        2 * (dw ⬝ᵥ ((Matrix.diagonal Λ * net.D₁₁) *ᵥ dw)) +
        2 * (dw ⬝ᵥ ((Matrix.diagonal Λ * net.D₁₂) *ᵥ du)) -
        2 * (dw ⬝ᵥ (Matrix.diagonal Λ *ᵥ dw)) := by
    rw [Matrix.fromBlocks_mulVec, dotProduct_elim2]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, zero_add,
      Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hdv_swap : dv ⬝ᵥ (Matrix.diagonal Λ *ᵥ dw) = dw ⬝ᵥ (Matrix.diagonal Λ *ᵥ dv) := by
      simpa [hdiag_sym.eq] using dotProduct_transpose_mulVec2 (Matrix.diagonal Λ) dv dw
    have hLdv : dw ⬝ᵥ (Matrix.diagonal Λ *ᵥ dv) =
        dw ⬝ᵥ ((Matrix.diagonal Λ * net.C₁) *ᵥ dx) +
          dw ⬝ᵥ ((Matrix.diagonal Λ * net.D₁₁) *ᵥ dw) +
          dw ⬝ᵥ ((Matrix.diagonal Λ * net.D₁₂) *ᵥ du) := by
      simp only [dv, Matrix.mulVec_add, dotProduct_add, Matrix.mulVec_mulVec]
    rw [hdv_swap, hLdv]
    ring
  have hL_eval : ξ ⬝ᵥ (net.dissipationLMIMatrix P Λ Q S R *ᵥ ξ) =
      ξ ⬝ᵥ (dissipationLMIBase net P Λ S R *ᵥ ξ) -
        dx_next ⬝ᵥ (P *ᵥ dx_next) + dy ⬝ᵥ (Q *ᵥ dy) := by
    rw [dissipationLMIMatrix_eq_base]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_add, dotProduct_sub, hA, hC]
  rw [qsrSupplyRate_apply, hSdy, hiqc, hL_eval, hbase]
  ring

/-- **Strict quadratic storage-decay inequality** for a well-posed REN satisfying
`net.dissipationLMIMatrix P Λ Q S R` positive definite and `Λ ≥ 0`. -/
theorem storage_decay_of_dissipationLMIMatrix_posDef
    (net : RecurrentEquilibriumNet n_x n_v n_u n_y)
    (P : Matrix (Fin n_x) (Fin n_x) ℝ)
    {Λ : Fin n_v → ℝ} (hΛ : ∀ i, 0 ≤ Λ i)
    (Q : Matrix (Fin n_y) (Fin n_y) ℝ) (S : Matrix (Fin n_u) (Fin n_y) ℝ)
    (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (hL : (net.dissipationLMIMatrix P Λ Q S R).PosDef)
    (hwp : net.IsWellPosed) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (x₁ x₂ : Fin n_x → ℝ) (u₁ u₂ : Fin n_u → ℝ),
      let dx := x₁ - x₂
      let dw := net.equilibrium hwp x₁ u₁ - net.equilibrium hwp x₂ u₂
      let du := u₁ - u₂
      let dx_next := net.nextState hwp x₁ u₁ - net.nextState hwp x₂ u₂
      let dy := net.output hwp x₁ u₁ - net.output hwp x₂ u₂
      dx_next ⬝ᵥ (P *ᵥ dx_next) - dx ⬝ᵥ (P *ᵥ dx) ≤
        qsrSupplyRate Q S R dy du - ε * (dx ⬝ᵥ dx + dw ⬝ᵥ dw + du ⬝ᵥ du) := by
  obtain ⟨ε, hε_pos, hε_le⟩ := exists_pos_mul_dotProduct_le_of_posDef_gen hL
  refine ⟨ε, hε_pos, fun x₁ x₂ u₁ u₂ ↦ ?_⟩
  intro dx dw du dx_next dy
  let v₁ : Fin n_v → ℝ :=
    net.D₁₁ *ᵥ net.equilibrium hwp x₁ u₁ + net.C₁ *ᵥ x₁ + net.D₁₂ *ᵥ u₁ + net.bv
  let v₂ : Fin n_v → ℝ :=
    net.D₁₁ *ᵥ net.equilibrium hwp x₂ u₂ + net.C₁ *ᵥ x₂ + net.D₁₂ *ᵥ u₂ + net.bv
  let dv : Fin n_v → ℝ := net.C₁ *ᵥ dx + net.D₁₁ *ᵥ dw + net.D₁₂ *ᵥ du
  have hdv_eq : dv = v₁ - v₂ := by
    simp only [dv, v₁, v₂, dx, dw, du, Matrix.mulVec_sub]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hdw_eq : dw = net.act ∘ v₁ - net.act ∘ v₂ := by
    ext i
    simp only [dw, Pi.sub_apply, Function.comp_apply,
      (net.isEquilibrium_iff _ _ _).mp (net.isEquilibrium_equilibrium hwp x₁ u₁) i,
      (net.isEquilibrium_iff _ _ _).mp (net.isEquilibrium_equilibrium hwp x₂ u₂) i, v₁, v₂]
  have hiqc_nn : 0 ≤ (Sum.elim dv dw) ⬝ᵥ
      ((Matrix.fromBlocks 0 (Matrix.diagonal Λ) (Matrix.diagonal Λ)
        ((-2 : ℝ) • Matrix.diagonal Λ)) *ᵥ Sum.elim dv dw) := by
    rw [hdv_eq, hdw_eq]
    exact neuronLayer_block_iqc net.hact hΛ v₁ v₂
  have hdx_next_eq : dx_next = net.A *ᵥ dx + net.B₁ *ᵥ dw + net.B₂ *ᵥ du := by
    simp only [dx_next, nextState_apply, dx, dw, du, Matrix.mulVec_sub]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hdy_eq : dy = net.C₂ *ᵥ dx + net.D₂₁ *ᵥ dw + net.D₂₂ *ᵥ du := by
    simp only [dy, output_apply, dx, dw, du, Matrix.mulVec_sub]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hid := net.dissipation_identity P Λ Q S R dx dw du
  dsimp only at hid
  rw [← hdx_next_eq, ← hdy_eq] at hid
  have hL_bound : ε * (dx ⬝ᵥ dx + dw ⬝ᵥ dw + du ⬝ᵥ du) ≤
      Sum.elim dx (Sum.elim dw du) ⬝ᵥ
        (net.dissipationLMIMatrix P Λ Q S R *ᵥ Sum.elim dx (Sum.elim dw du)) := by
    have hsum : Sum.elim dx (Sum.elim dw du) ⬝ᵥ Sum.elim dx (Sum.elim dw du) =
        dx ⬝ᵥ dx + dw ⬝ᵥ dw + du ⬝ᵥ du := by
      rw [dotProduct_elim2, dotProduct_elim2, add_assoc]
    simpa [hsum] using hε_le (Sum.elim dx (Sum.elim dw du))
  linarith

/-- **Incremental `(Q, S, R)`-IQC from strict REN dissipation LMI.** Under `P.PosSemidef`,
`Λ ≥ 0`, well-posedness, and `net.dissipationLMIMatrix P Λ Q S R` positive definite, `net`
satisfies the discrete-time incremental `(Q, S, R)`-IQC. -/
theorem satisfiesIncrementalQSRIQC_of_dissipationLMIMatrix_posDef
    (net : RecurrentEquilibriumNet n_x n_v n_u n_y)
    {P : Matrix (Fin n_x) (Fin n_x) ℝ} (hP : P.PosSemidef)
    {Λ : Fin n_v → ℝ} (hΛ : ∀ i, 0 ≤ Λ i)
    (Q : Matrix (Fin n_y) (Fin n_y) ℝ) (S : Matrix (Fin n_u) (Fin n_y) ℝ)
    (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (hL : (net.dissipationLMIMatrix P Λ Q S R).PosDef)
    (hwp : net.IsWellPosed) :
    SatisfiesIncrementalQSRIQC (net.nextState hwp) (net.output hwp) Q S R := by
  obtain ⟨ε, hε_pos, hstep⟩ := net.storage_decay_of_dissipationLMIMatrix_posDef P hΛ Q S R hL hwp
  intro x₀ u₁ u₂ T
  let x₁ := PaperLib.Dynamics.stateRollout (fun _ ↦ net.nextState hwp) x₀ u₁
  let x₂ := PaperLib.Dynamics.stateRollout (fun _ ↦ net.nextState hwp) x₀ u₂
  let V (t : ℕ) : ℝ := (x₁ t - x₂ t) ⬝ᵥ (P *ᵥ (x₁ t - x₂ t))
  have htele : V (T + 1) - V 0 = ∑ t ∈ Finset.range (T + 1), (V (t + 1) - V t) := by
    simpa using (Finset.sum_range_sub V (T + 1)).symm
  have hsum_le : V (T + 1) - V 0 ≤ ∑ t ∈ Finset.range (T + 1),
      qsrSupplyRate Q S R
        (net.output hwp (x₁ t) (u₁ t) - net.output hwp (x₂ t) (u₂ t)) (u₁ t - u₂ t) := by
    rw [htele]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have ht := hstep (x₁ t) (x₂ t) (u₁ t) (u₂ t)
    dsimp only at ht
    have hx₁ : net.nextState hwp (x₁ t) (u₁ t) = x₁ (t + 1) := rfl
    have hx₂ : net.nextState hwp (x₂ t) (u₂ t) = x₂ (t + 1) := rfl
    rw [hx₁, hx₂] at ht
    have hnn : 0 ≤ ε * ((x₁ t - x₂ t) ⬝ᵥ (x₁ t - x₂ t) +
        (net.equilibrium hwp (x₁ t) (u₁ t) - net.equilibrium hwp (x₂ t) (u₂ t)) ⬝ᵥ
          (net.equilibrium hwp (x₁ t) (u₁ t) - net.equilibrium hwp (x₂ t) (u₂ t)) +
        (u₁ t - u₂ t) ⬝ᵥ (u₁ t - u₂ t)) := by
      have h1 : 0 ≤ (x₁ t - x₂ t) ⬝ᵥ (x₁ t - x₂ t) :=
        Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
      have h2 : 0 ≤ (net.equilibrium hwp (x₁ t) (u₁ t) - net.equilibrium hwp (x₂ t) (u₂ t)) ⬝ᵥ
          (net.equilibrium hwp (x₁ t) (u₁ t) - net.equilibrium hwp (x₂ t) (u₂ t)) :=
        Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
      have h3 : 0 ≤ (u₁ t - u₂ t) ⬝ᵥ (u₁ t - u₂ t) :=
        Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
      exact mul_nonneg hε_pos.le (add_nonneg (add_nonneg h1 h2) h3)
    exact ht.trans (sub_le_self _ hnn)
  have hV0 : V 0 = 0 := by simp [V, x₁, x₂]
  have hVT : 0 ≤ V (T + 1) := hP.dotProduct_mulVec_nonneg _
  linarith

/-- **Global exponential state contraction under identical inputs** when `P.PosDef`,
`(-Q).PosSemidef`, `Λ ≥ 0`, well-posedness, and strict dissipation LMI hold. -/
theorem contraction_of_dissipationLMIMatrix_posDef
    (net : RecurrentEquilibriumNet n_x n_v n_u n_y)
    {P : Matrix (Fin n_x) (Fin n_x) ℝ} (hP : P.PosDef)
    {Λ : Fin n_v → ℝ} (hΛ : ∀ i, 0 ≤ Λ i)
    {Q : Matrix (Fin n_y) (Fin n_y) ℝ} (hQ : (-Q).PosSemidef)
    (S : Matrix (Fin n_u) (Fin n_y) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (hL : (net.dissipationLMIMatrix P Λ Q S R).PosDef)
    (hwp : net.IsWellPosed) :
    ∃ (κ ρ : ℝ), 1 ≤ κ ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (x₀₁ x₀₂ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ) (t : ℕ),
        let x₁ := PaperLib.Dynamics.stateRollout (fun _ ↦ net.nextState hwp) x₀₁ u t
        let x₂ := PaperLib.Dynamics.stateRollout (fun _ ↦ net.nextState hwp) x₀₂ u t
        ‖(WithLp.toLp 2 (x₁ - x₂) : EuclideanSpace ℝ (Fin n_x))‖ ≤
          κ * ρ ^ t * ‖(WithLp.toLp 2 (x₀₁ - x₀₂) : EuclideanSpace ℝ (Fin n_x))‖ := by
  obtain ⟨ε, hε_pos, hstep⟩ := net.storage_decay_of_dissipationLMIMatrix_posDef P hΛ Q S R hL hwp
  obtain ⟨lmin, hlmin_pos, hlmin⟩ := exists_pos_mul_dotProduct_le_of_posDef_gen hP
  obtain ⟨lmax, hlmax_pos, hlmax⟩ := exists_dotProduct_mulVec_le_pos_gen hP
  let α : ℝ := min (1 / 2 : ℝ) (ε / lmax)
  have hα_pos : 0 < α := lt_min (by norm_num) (div_pos hε_pos hlmax_pos)
  have hα_le_half : α ≤ 1 / 2 := min_le_left _ _
  have hα_le_ratio : α ≤ ε / lmax := min_le_right _ _
  let κ : ℝ := Real.sqrt (max 1 (lmax / lmin))
  let ρ : ℝ := Real.sqrt (1 - α)
  have hκ_ge : 1 ≤ κ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (le_max_left _ _)
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ_lt : ρ < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
  refine ⟨κ, ρ, hκ_ge, hρ_nn, hρ_lt, fun x₀₁ x₀₂ u t ↦ ?_⟩
  let x₁ := PaperLib.Dynamics.stateRollout (fun _ ↦ net.nextState hwp) x₀₁ u
  let x₂ := PaperLib.Dynamics.stateRollout (fun _ ↦ net.nextState hwp) x₀₂ u
  let V (s : ℕ) : ℝ := (x₁ s - x₂ s) ⬝ᵥ (P *ᵥ (x₁ s - x₂ s))
  have hV_step : ∀ s : ℕ, V (s + 1) ≤ (1 - α) * V s := by
    intro s
    have ht := hstep (x₁ s) (x₂ s) (u s) (u s)
    dsimp only at ht
    have hx₁ : net.nextState hwp (x₁ s) (u s) = x₁ (s + 1) := rfl
    have hx₂ : net.nextState hwp (x₂ s) (u s) = x₂ (s + 1) := rfl
    rw [hx₁, hx₂, sub_self, qsrSupplyRate_zero_right, dotProduct_zero, add_zero] at ht
    have hQ_nonpos : (net.output hwp (x₁ s) (u s) - net.output hwp (x₂ s) (u s)) ⬝ᵥ
        (Q *ᵥ (net.output hwp (x₁ s) (u s) - net.output hwp (x₂ s) (u s))) ≤ 0 := by
      have h1 := hQ.dotProduct_mulVec_nonneg
        (net.output hwp (x₁ s) (u s) - net.output hwp (x₂ s) (u s))
      simpa [Matrix.neg_mulVec, dotProduct_neg] using h1
    have hdw_nn : 0 ≤ ε * ((net.equilibrium hwp (x₁ s) (u s) - net.equilibrium hwp (x₂ s) (u s)) ⬝ᵥ
        (net.equilibrium hwp (x₁ s) (u s) - net.equilibrium hwp (x₂ s) (u s))) :=
      mul_nonneg hε_pos.le (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
    have hV_le : V s ≤ lmax * ((x₁ s - x₂ s) ⬝ᵥ (x₁ s - x₂ s)) := hlmax (x₁ s - x₂ s)
    have hαV : α * V s ≤ ε * ((x₁ s - x₂ s) ⬝ᵥ (x₁ s - x₂ s)) := by
      calc α * V s
          ≤ (ε / lmax) * V s := mul_le_mul_of_nonneg_right hα_le_ratio
            (hP.posSemidef.dotProduct_mulVec_nonneg _)
        _ ≤ (ε / lmax) * (lmax * ((x₁ s - x₂ s) ⬝ᵥ (x₁ s - x₂ s))) :=
          mul_le_mul_of_nonneg_left hV_le (div_pos hε_pos hlmax_pos).le
        _ = ε * ((x₁ s - x₂ s) ⬝ᵥ (x₁ s - x₂ s)) := by field_simp [hlmax_pos.ne']
    change V (s + 1) - V s ≤ _ at ht
    rw [mul_add] at ht
    linarith
  have hV_pow : ∀ s : ℕ, V s ≤ (1 - α) ^ s * V 0 := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      calc V (s + 1) ≤ (1 - α) * V s := hV_step s
        _ ≤ (1 - α) * ((1 - α) ^ s * V 0) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (1 - α) ^ (s + 1) * V 0 := by ring
  have hnorm_sq : ∀ v : Fin n_x → ℝ,
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n_x))‖ ^ 2 = v ⬝ᵥ v := by
    intro v
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq]
  have hρ_pow_sq : (ρ ^ t) ^ 2 = (1 - α) ^ t := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by linarith)]
  have hsq : ‖(WithLp.toLp 2 (x₁ t - x₂ t) : EuclideanSpace ℝ (Fin n_x))‖ ^ 2 ≤
      (κ * ρ ^ t * ‖(WithLp.toLp 2 (x₀₁ - x₀₂) : EuclideanSpace ℝ (Fin n_x))‖) ^ 2 := by
    rw [hnorm_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), hρ_pow_sq, hnorm_sq]
    have h1 := hlmin (x₁ t - x₂ t)
    have h2 : V 0 ≤ lmax * ((x₀₁ - x₀₂) ⬝ᵥ (x₀₁ - x₀₂)) := hlmax (x₀₁ - x₀₂)
    have hV_bound : V t ≤ (1 - α) ^ t * V 0 := hV_pow t
    have hlmax_lmin : lmax / lmin ≤ max 1 (lmax / lmin) := le_max_right _ _
    have hpow_nn : 0 ≤ (1 - α) ^ t := pow_nonneg (by linarith) t
    have hdx0_nn : 0 ≤ (x₀₁ - x₀₂) ⬝ᵥ (x₀₁ - x₀₂) :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have hstep1 : lmin * ((x₁ t - x₂ t) ⬝ᵥ (x₁ t - x₂ t)) ≤
        (1 - α) ^ t * (lmax * ((x₀₁ - x₀₂) ⬝ᵥ (x₀₁ - x₀₂))) :=
      h1.trans (hV_bound.trans (mul_le_mul_of_nonneg_left h2 hpow_nn))
    have hstep2 : (x₁ t - x₂ t) ⬝ᵥ (x₁ t - x₂ t) ≤
        (lmax / lmin) * (1 - α) ^ t * ((x₀₁ - x₀₂) ⬝ᵥ (x₀₁ - x₀₂)) := by
      have hdiv : (x₁ t - x₂ t) ⬝ᵥ (x₁ t - x₂ t) ≤
          (lmax * (1 - α) ^ t * ((x₀₁ - x₀₂) ⬝ᵥ (x₀₁ - x₀₂))) / lmin :=
        (le_div_iff₀ hlmin_pos).mpr (by linarith [hstep1])
      linarith [show lmax * (1 - α) ^ t * ((x₀₁ - x₀₂) ⬝ᵥ (x₀₁ - x₀₂)) / lmin =
        (lmax / lmin) * (1 - α) ^ t * ((x₀₁ - x₀₂) ⬝ᵥ (x₀₁ - x₀₂)) by ring]
    exact hstep2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hlmax_lmin hpow_nn) hdx0_nn)
  exact le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hρ_nn _))
    (norm_nonneg _))

/-- **Incremental `ℓ₂`-gain bound and exponential contraction** for a REN satisfying the strict
dissipation LMI at `(-γ⁻¹ • 1, 0, γ • 1)` (`γ > 0`). -/
theorem incrementalL2Gain_of_dissipationLMIMatrix_posDef
    (net : RecurrentEquilibriumNet n_x n_v n_u n_y)
    {P : Matrix (Fin n_x) (Fin n_x) ℝ} (hP : P.PosDef)
    {Λ : Fin n_v → ℝ} (hΛ : ∀ i, 0 ≤ Λ i)
    {γ : ℝ} (hγ : 0 < γ)
    (hL : (net.dissipationLMIMatrix P Λ (-γ⁻¹ • (1 : Matrix (Fin n_y) (Fin n_y) ℝ))
      0 (γ • (1 : Matrix (Fin n_u) (Fin n_u) ℝ))).PosDef)
    (hwp : net.IsWellPosed) :
    (∀ (x₀ : Fin n_x → ℝ) (u₁ u₂ : ℕ → Fin n_u → ℝ) (T : ℕ),
      let x₁ := PaperLib.Dynamics.stateRollout (fun _ ↦ net.nextState hwp) x₀ u₁
      let x₂ := PaperLib.Dynamics.stateRollout (fun _ ↦ net.nextState hwp) x₀ u₂
      ∑ t ∈ Finset.range (T + 1),
        (net.output hwp (x₁ t) (u₁ t) - net.output hwp (x₂ t) (u₂ t)) ⬝ᵥ
          (net.output hwp (x₁ t) (u₁ t) - net.output hwp (x₂ t) (u₂ t)) ≤
        γ ^ 2 * ∑ t ∈ Finset.range (T + 1), (u₁ t - u₂ t) ⬝ᵥ (u₁ t - u₂ t)) ∧
    (∀ (x₀₁ x₀₂ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ) (T : ℕ),
      let x₁ := PaperLib.Dynamics.stateRollout (fun _ ↦ net.nextState hwp) x₀₁ u
      let x₂ := PaperLib.Dynamics.stateRollout (fun _ ↦ net.nextState hwp) x₀₂ u
      ∑ t ∈ Finset.range (T + 1),
        (net.output hwp (x₁ t) (u t) - net.output hwp (x₂ t) (u t)) ⬝ᵥ
          (net.output hwp (x₁ t) (u t) - net.output hwp (x₂ t) (u t)) ≤
        γ * ((x₀₁ - x₀₂) ⬝ᵥ (P *ᵥ (x₀₁ - x₀₂)))) ∧
    (∃ (κ ρ : ℝ), 1 ≤ κ ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (x₀₁ x₀₂ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ) (t : ℕ),
        let x₁ := PaperLib.Dynamics.stateRollout (fun _ ↦ net.nextState hwp) x₀₁ u t
        let x₂ := PaperLib.Dynamics.stateRollout (fun _ ↦ net.nextState hwp) x₀₂ u t
        ‖(WithLp.toLp 2 (x₁ - x₂) : EuclideanSpace ℝ (Fin n_x))‖ ≤
          κ * ρ ^ t * ‖(WithLp.toLp 2 (x₀₁ - x₀₂) : EuclideanSpace ℝ (Fin n_x))‖) := by
  have hQ_psd : (-(-γ⁻¹ • (1 : Matrix (Fin n_y) (Fin n_y) ℝ))).PosSemidef := by
    have hneg : -(-γ⁻¹ • (1 : Matrix (Fin n_y) (Fin n_y) ℝ)) =
        γ⁻¹ • (1 : Matrix (Fin n_y) (Fin n_y) ℝ) := by simp
    rw [hneg]
    exact Matrix.PosSemidef.one.smul (inv_nonneg.mpr hγ.le)
  have hiqc := net.satisfiesIncrementalQSRIQC_of_dissipationLMIMatrix_posDef
    hP.posSemidef hΛ (-γ⁻¹ • 1) 0 (γ • 1) hL hwp
  obtain ⟨ε, hε_pos, hstep⟩ := net.storage_decay_of_dissipationLMIMatrix_posDef
    P hΛ (-γ⁻¹ • 1) 0 (γ • 1) hL hwp
  refine ⟨fun x₀ u₁ u₂ T ↦ ?_, fun x₀₁ x₀₂ u T ↦ ?_,
    net.contraction_of_dissipationLMIMatrix_posDef hP hΛ hQ_psd 0 (γ • 1) hL hwp⟩
  · have hsum := hiqc x₀ u₁ u₂ T
    simp_rw [qsrSupplyRate_l2Gain, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    have hmul : 0 ≤ γ * (γ * ∑ t ∈ Finset.range (T + 1), (u₁ t - u₂ t) ⬝ᵥ (u₁ t - u₂ t) -
        γ⁻¹ * ∑ t ∈ Finset.range (T + 1),
          (net.output hwp
              (PaperLib.Dynamics.stateRollout (fun _ ↦ net.nextState hwp) x₀ u₁ t) (u₁ t) -
            net.output hwp
              (PaperLib.Dynamics.stateRollout (fun _ ↦ net.nextState hwp) x₀ u₂ t) (u₂ t)) ⬝ᵥ
          (net.output hwp
              (PaperLib.Dynamics.stateRollout (fun _ ↦ net.nextState hwp) x₀ u₁ t) (u₁ t) -
            net.output hwp
              (PaperLib.Dynamics.stateRollout (fun _ ↦ net.nextState hwp) x₀ u₂ t) (u₂ t))) :=
      mul_nonneg hγ.le hsum
    have hcancel : γ * (γ⁻¹ * ∑ t ∈ Finset.range (T + 1),
        (net.output hwp
            (PaperLib.Dynamics.stateRollout (fun _ ↦ net.nextState hwp) x₀ u₁ t) (u₁ t) -
          net.output hwp
            (PaperLib.Dynamics.stateRollout (fun _ ↦ net.nextState hwp) x₀ u₂ t) (u₂ t)) ⬝ᵥ
        (net.output hwp
            (PaperLib.Dynamics.stateRollout (fun _ ↦ net.nextState hwp) x₀ u₁ t) (u₁ t) -
          net.output hwp
            (PaperLib.Dynamics.stateRollout (fun _ ↦ net.nextState hwp) x₀ u₂ t) (u₂ t))) =
        ∑ t ∈ Finset.range (T + 1),
          (net.output hwp
              (PaperLib.Dynamics.stateRollout (fun _ ↦ net.nextState hwp) x₀ u₁ t) (u₁ t) -
            net.output hwp
              (PaperLib.Dynamics.stateRollout (fun _ ↦ net.nextState hwp) x₀ u₂ t) (u₂ t)) ⬝ᵥ
          (net.output hwp
              (PaperLib.Dynamics.stateRollout (fun _ ↦ net.nextState hwp) x₀ u₁ t) (u₁ t) -
            net.output hwp
              (PaperLib.Dynamics.stateRollout (fun _ ↦ net.nextState hwp) x₀ u₂ t) (u₂ t)) := by
      rw [← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul]
    rw [mul_sub, hcancel] at hmul
    linarith [show γ * (γ * ∑ t ∈ Finset.range (T + 1), (u₁ t - u₂ t) ⬝ᵥ (u₁ t - u₂ t)) =
      γ ^ 2 * ∑ t ∈ Finset.range (T + 1), (u₁ t - u₂ t) ⬝ᵥ (u₁ t - u₂ t) by ring]
  · let x₁ := PaperLib.Dynamics.stateRollout (fun _ ↦ net.nextState hwp) x₀₁ u
    let x₂ := PaperLib.Dynamics.stateRollout (fun _ ↦ net.nextState hwp) x₀₂ u
    let V (t : ℕ) : ℝ := (x₁ t - x₂ t) ⬝ᵥ (P *ᵥ (x₁ t - x₂ t))
    have htele : V (T + 1) - V 0 = ∑ t ∈ Finset.range (T + 1), (V (t + 1) - V t) := by
      simpa using (Finset.sum_range_sub V (T + 1)).symm
    have hsum_le : V (T + 1) - V 0 ≤ ∑ t ∈ Finset.range (T + 1),
        (-γ⁻¹ * ((net.output hwp (x₁ t) (u t) - net.output hwp (x₂ t) (u t)) ⬝ᵥ
          (net.output hwp (x₁ t) (u t) - net.output hwp (x₂ t) (u t)))) := by
      rw [htele]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      have ht := hstep (x₁ t) (x₂ t) (u t) (u t)
      dsimp only at ht
      have hx₁ : net.nextState hwp (x₁ t) (u t) = x₁ (t + 1) := rfl
      have hx₂ : net.nextState hwp (x₂ t) (u t) = x₂ (t + 1) := rfl
      rw [hx₁, hx₂, sub_self, qsrSupplyRate_zero_right, dotProduct_zero, add_zero] at ht
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at ht
      have hnn : 0 ≤ ε * ((x₁ t - x₂ t) ⬝ᵥ (x₁ t - x₂ t) +
          (net.equilibrium hwp (x₁ t) (u t) - net.equilibrium hwp (x₂ t) (u t)) ⬝ᵥ
            (net.equilibrium hwp (x₁ t) (u t) - net.equilibrium hwp (x₂ t) (u t))) := by
        have h1 : 0 ≤ (x₁ t - x₂ t) ⬝ᵥ (x₁ t - x₂ t) :=
          Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
        have h2 : 0 ≤ (net.equilibrium hwp (x₁ t) (u t) - net.equilibrium hwp (x₂ t) (u t)) ⬝ᵥ
            (net.equilibrium hwp (x₁ t) (u t) - net.equilibrium hwp (x₂ t) (u t)) :=
          Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
        exact mul_nonneg hε_pos.le (add_nonneg h1 h2)
      change V (t + 1) - V t ≤ _
      linarith
    have hVT : 0 ≤ V (T + 1) := hP.posSemidef.dotProduct_mulVec_nonneg _
    rw [← Finset.mul_sum] at hsum_le
    have hbound : γ⁻¹ * ∑ t ∈ Finset.range (T + 1),
        (net.output hwp (x₁ t) (u t) - net.output hwp (x₂ t) (u t)) ⬝ᵥ
          (net.output hwp (x₁ t) (u t) - net.output hwp (x₂ t) (u t)) ≤ V 0 := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hbound hγ.le
    rw [← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul] at hmul
    simpa [V, x₁, x₂] using hmul

/-- **Incremental passivity and exponential contraction** for a square REN (`n_y = n_u`) satisfying
the strict dissipation LMI at `(0, 1, 0)`. -/
theorem incrementalPassivity_of_dissipationLMIMatrix_posDef
    (net : RecurrentEquilibriumNet n_x n_v n_u n_u)
    {P : Matrix (Fin n_x) (Fin n_x) ℝ} (hP : P.PosDef)
    {Λ : Fin n_v → ℝ} (hΛ : ∀ i, 0 ≤ Λ i)
    (hL : (net.dissipationLMIMatrix P Λ 0 1 0).PosDef)
    (hwp : net.IsWellPosed) :
    (∀ (x₀ : Fin n_x → ℝ) (u₁ u₂ : ℕ → Fin n_u → ℝ) (T : ℕ),
      let x₁ := PaperLib.Dynamics.stateRollout (fun _ ↦ net.nextState hwp) x₀ u₁
      let x₂ := PaperLib.Dynamics.stateRollout (fun _ ↦ net.nextState hwp) x₀ u₂
      0 ≤ ∑ t ∈ Finset.range (T + 1),
        (u₁ t - u₂ t) ⬝ᵥ (net.output hwp (x₁ t) (u₁ t) - net.output hwp (x₂ t) (u₂ t))) ∧
    (∃ (κ ρ : ℝ), 1 ≤ κ ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (x₀₁ x₀₂ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ) (t : ℕ),
        let x₁ := PaperLib.Dynamics.stateRollout (fun _ ↦ net.nextState hwp) x₀₁ u t
        let x₂ := PaperLib.Dynamics.stateRollout (fun _ ↦ net.nextState hwp) x₀₂ u t
        ‖(WithLp.toLp 2 (x₁ - x₂) : EuclideanSpace ℝ (Fin n_x))‖ ≤
          κ * ρ ^ t * ‖(WithLp.toLp 2 (x₀₁ - x₀₂) : EuclideanSpace ℝ (Fin n_x))‖) := by
  have hiqc := net.satisfiesIncrementalQSRIQC_of_dissipationLMIMatrix_posDef
    hP.posSemidef hΛ 0 1 0 hL hwp
  have hQ_psd : (-(0 : Matrix (Fin n_u) (Fin n_u) ℝ)).PosSemidef := by
    rw [neg_zero]
    exact Matrix.PosSemidef.zero
  refine ⟨fun x₀ u₁ u₂ T ↦ ?_,
    net.contraction_of_dissipationLMIMatrix_posDef hP hΛ hQ_psd 1 0 hL hwp⟩
  have hsum := hiqc x₀ u₁ u₂ T
  simp_rw [qsrSupplyRate_passivity, ← Finset.mul_sum] at hsum
  linarith

end DissipationLMI

end RecurrentEquilibriumNet

/-! ### 3. IQC Feedback Interconnection Contraction and Incremental `ℓ₂`-Gain -/

section FeedbackInterconnection

variable {ι_x₁ ι_x₂ ι_y ι_v ι_z ι_d : Type*}
variable [Fintype ι_x₁] [Fintype ι_x₂] [Fintype ι_y] [Fintype ι_v] [Fintype ι_z] [Fintype ι_d]

private lemma dotProduct_elim3 {α β : Type*} [Fintype α] [Fintype β]
    (a c : α → ℝ) (b d : β → ℝ) :
    Sum.elim a b ⬝ᵥ Sum.elim c d = a ⬝ᵥ c + b ⬝ᵥ d := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma dotProduct_transpose_mulVec3 {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) (u : β → ℝ) (v : α → ℝ) :
    u ⬝ᵥ (Aᵀ *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  rw [dotProduct_mulVec, ← vecMul_transpose, dotProduct_comm]

/-- **Single-step composite storage dissipation inequality** for two feedback-coupled systems
satisfying the negative-semidefinite coupling condition
`(-(fromBlocks (Q₁₁ + R₂) (S₁₂ᵀ + S₂) (S₁₂ + S₂ᵀ) (R₁₁ + Q₂))).PosSemidef`. -/
theorem feedback_composite_storage_step
    {P₁ : Matrix ι_x₁ ι_x₁ ℝ} {P₂ : Matrix ι_x₂ ι_x₂ ℝ}
    {ε₁ ε₂ : ℝ}
    {Q₁₁ : Matrix ι_y ι_y ℝ} {S₁₂ : Matrix ι_v ι_y ℝ} {R₁₁ : Matrix ι_v ι_v ℝ}
    {Q₁z : Matrix ι_z ι_z ℝ} {S₁z : Matrix ι_d ι_z ℝ} {R₁d : Matrix ι_d ι_d ℝ}
    {Q₂ : Matrix ι_v ι_v ℝ} {S₂ : Matrix ι_y ι_v ℝ} {R₂ : Matrix ι_y ι_y ℝ}
    (hCoup : (-Matrix.fromBlocks (Q₁₁ + R₂) (S₁₂ᵀ + S₂) (S₁₂ + S₂ᵀ) (R₁₁ + Q₂)).PosSemidef)
    {dx₁ dx₁_next : ι_x₁ → ℝ} {dx₂ dx₂_next : ι_x₂ → ℝ}
    {dy : ι_y → ℝ} {dv : ι_v → ℝ} {dz : ι_z → ℝ} {dd : ι_d → ℝ}
    (h1 : dx₁_next ⬝ᵥ (P₁ *ᵥ dx₁_next) - dx₁ ⬝ᵥ (P₁ *ᵥ dx₁) ≤
      qsrSupplyRate Q₁₁ S₁₂ R₁₁ dy dv + qsrSupplyRate Q₁z S₁z R₁d dz dd -
        ε₁ * (dx₁ ⬝ᵥ dx₁))
    (h2 : dx₂_next ⬝ᵥ (P₂ *ᵥ dx₂_next) - dx₂ ⬝ᵥ (P₂ *ᵥ dx₂) ≤
      qsrSupplyRate Q₂ S₂ R₂ dv dy - ε₂ * (dx₂ ⬝ᵥ dx₂)) :
    (dx₁_next ⬝ᵥ (P₁ *ᵥ dx₁_next) + dx₂_next ⬝ᵥ (P₂ *ᵥ dx₂_next)) -
      (dx₁ ⬝ᵥ (P₁ *ᵥ dx₁) + dx₂ ⬝ᵥ (P₂ *ᵥ dx₂)) ≤
      qsrSupplyRate Q₁z S₁z R₁d dz dd -
        min ε₁ ε₂ * (dx₁ ⬝ᵥ dx₁ + dx₂ ⬝ᵥ dx₂) := by
  have hmc : Sum.elim dy dv ⬝ᵥ
      (Matrix.fromBlocks (Q₁₁ + R₂) (S₁₂ᵀ + S₂) (S₁₂ + S₂ᵀ) (R₁₁ + Q₂) *ᵥ
        Sum.elim dy dv) ≤ 0 := by
    have hnn := hCoup.dotProduct_mulVec_nonneg (Sum.elim dy dv)
    simpa [Matrix.neg_mulVec, dotProduct_neg] using hnn
  have hswap : dy ⬝ᵥ (S₁₂ᵀ *ᵥ dv) = dv ⬝ᵥ (S₁₂ *ᵥ dy) := dotProduct_transpose_mulVec3 S₁₂ dy dv
  have hswap2 : dv ⬝ᵥ (S₂ᵀ *ᵥ dy) = dy ⬝ᵥ (S₂ *ᵥ dv) := dotProduct_transpose_mulVec3 S₂ dv dy
  have hswap3 : dy ⬝ᵥ (S₂ *ᵥ dv) = dv ⬝ᵥ (S₂ᵀ *ᵥ dy) := hswap2.symm
  have hsum_qsr : qsrSupplyRate Q₁₁ S₁₂ R₁₁ dy dv + qsrSupplyRate Q₂ S₂ R₂ dv dy =
      Sum.elim dy dv ⬝ᵥ
        (Matrix.fromBlocks (Q₁₁ + R₂) (S₁₂ᵀ + S₂) (S₁₂ + S₂ᵀ) (R₁₁ + Q₂) *ᵥ
          Sum.elim dy dv) := by
    rw [Matrix.fromBlocks_mulVec, dotProduct_elim3]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.add_mulVec, dotProduct_add, hswap,
      hswap3, qsrSupplyRate_apply]
    ring
  have hdx₁_nn : 0 ≤ dx₁ ⬝ᵥ dx₁ := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hdx₂_nn : 0 ≤ dx₂ ⬝ᵥ dx₂ := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hmin : min ε₁ ε₂ * (dx₁ ⬝ᵥ dx₁ + dx₂ ⬝ᵥ dx₂) ≤
      ε₁ * (dx₁ ⬝ᵥ dx₁) + ε₂ * (dx₂ ⬝ᵥ dx₂) := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hdx₁_nn)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hdx₂_nn)
  linarith

/-- **Global exponential state contraction of IQC feedback interconnections** under uniform
quadratic incremental storage inequalities, `(-Q₁z).PosSemidef`, and the coupling LMI. -/
theorem feedback_contraction_of_storage
    {P₁ : Matrix ι_x₁ ι_x₁ ℝ} (hP₁ : P₁.PosDef)
    {P₂ : Matrix ι_x₂ ι_x₂ ℝ} (hP₂ : P₂.PosDef)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    {Q₁₁ : Matrix ι_y ι_y ℝ} {S₁₂ : Matrix ι_v ι_y ℝ} {R₁₁ : Matrix ι_v ι_v ℝ}
    {Q₁z : Matrix ι_z ι_z ℝ} (hQ₁z : (-Q₁z).PosSemidef)
    (S₁z : Matrix ι_d ι_z ℝ) (R₁d : Matrix ι_d ι_d ℝ)
    {Q₂ : Matrix ι_v ι_v ℝ} {S₂ : Matrix ι_y ι_v ℝ} {R₂ : Matrix ι_y ι_y ℝ}
    (hCoup : (-Matrix.fromBlocks (Q₁₁ + R₂) (S₁₂ᵀ + S₂) (S₁₂ + S₂ᵀ) (R₁₁ + Q₂)).PosSemidef) :
    ∃ (κ ρ : ℝ), 1 ≤ κ ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (x₁ x₁_alt : ℕ → ι_x₁ → ℝ) (x₂ x₂_alt : ℕ → ι_x₂ → ℝ)
        (y y_alt : ℕ → ι_y → ℝ) (v v_alt : ℕ → ι_v → ℝ) (z z_alt : ℕ → ι_z → ℝ),
        (∀ t, (x₁ (t + 1) - x₁_alt (t + 1)) ⬝ᵥ (P₁ *ᵥ (x₁ (t + 1) - x₁_alt (t + 1))) -
            (x₁ t - x₁_alt t) ⬝ᵥ (P₁ *ᵥ (x₁ t - x₁_alt t)) ≤
          qsrSupplyRate Q₁₁ S₁₂ R₁₁ (y t - y_alt t) (v t - v_alt t) +
            qsrSupplyRate Q₁z S₁z R₁d (z t - z_alt t) 0 -
            ε₁ * ((x₁ t - x₁_alt t) ⬝ᵥ (x₁ t - x₁_alt t))) →
        (∀ t, (x₂ (t + 1) - x₂_alt (t + 1)) ⬝ᵥ (P₂ *ᵥ (x₂ (t + 1) - x₂_alt (t + 1))) -
            (x₂ t - x₂_alt t) ⬝ᵥ (P₂ *ᵥ (x₂ t - x₂_alt t)) ≤
          qsrSupplyRate Q₂ S₂ R₂ (v t - v_alt t) (y t - y_alt t) -
            ε₂ * ((x₂ t - x₂_alt t) ⬝ᵥ (x₂ t - x₂_alt t))) →
        ∀ t : ℕ,
          (x₁ t - x₁_alt t) ⬝ᵥ (x₁ t - x₁_alt t) + (x₂ t - x₂_alt t) ⬝ᵥ (x₂ t - x₂_alt t) ≤
            κ ^ 2 * ρ ^ (2 * t) *
              ((x₁ 0 - x₁_alt 0) ⬝ᵥ (x₁ 0 - x₁_alt 0) +
                (x₂ 0 - x₂_alt 0) ⬝ᵥ (x₂ 0 - x₂_alt 0)) := by
  obtain ⟨lmin₁, hlmin₁_pos, hlmin₁⟩ := exists_pos_mul_dotProduct_le_of_posDef_gen hP₁
  obtain ⟨lmax₁, hlmax₁_pos, hlmax₁⟩ := exists_dotProduct_mulVec_le_pos_gen hP₁
  obtain ⟨lmin₂, hlmin₂_pos, hlmin₂⟩ := exists_pos_mul_dotProduct_le_of_posDef_gen hP₂
  obtain ⟨lmax₂, _, hlmax₂⟩ := exists_dotProduct_mulVec_le_pos_gen hP₂
  let lmin : ℝ := min lmin₁ lmin₂
  let lmax : ℝ := max lmax₁ lmax₂
  let ε : ℝ := min ε₁ ε₂
  have hlmin_pos : 0 < lmin := lt_min hlmin₁_pos hlmin₂_pos
  have hlmax_pos : 0 < lmax := lt_max_of_lt_left hlmax₁_pos
  have hε_pos : 0 < ε := lt_min hε₁ hε₂
  let α : ℝ := min (1 / 2 : ℝ) (ε / lmax)
  have hα_pos : 0 < α := lt_min (by norm_num) (div_pos hε_pos hlmax_pos)
  have hα_le_half : α ≤ 1 / 2 := min_le_left _ _
  have hα_le_ratio : α ≤ ε / lmax := min_le_right _ _
  let κ : ℝ := Real.sqrt (max 1 (lmax / lmin))
  let ρ : ℝ := Real.sqrt (1 - α)
  have hκ_ge : 1 ≤ κ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (le_max_left _ _)
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ_lt : ρ < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
  refine ⟨κ, ρ, hκ_ge, hρ_nn, hρ_lt, fun x₁ x₁_alt x₂ x₂_alt y y_alt v v_alt z z_alt h1 h2 t ↦ ?_⟩
  let V (s : ℕ) : ℝ :=
    (x₁ s - x₁_alt s) ⬝ᵥ (P₁ *ᵥ (x₁ s - x₁_alt s)) +
      (x₂ s - x₂_alt s) ⬝ᵥ (P₂ *ᵥ (x₂ s - x₂_alt s))
  have hV_step : ∀ s : ℕ, V (s + 1) ≤ (1 - α) * V s := by
    intro s
    have hcomp := feedback_composite_storage_step hCoup (h1 s) (h2 s)
    rw [qsrSupplyRate_zero_right] at hcomp
    have hQ_nonpos : (z s - z_alt s) ⬝ᵥ (Q₁z *ᵥ (z s - z_alt s)) ≤ 0 := by
      have h1q := hQ₁z.dotProduct_mulVec_nonneg (z s - z_alt s)
      simpa [Matrix.neg_mulVec, dotProduct_neg] using h1q
    have hV_le : V s ≤ lmax * ((x₁ s - x₁_alt s) ⬝ᵥ (x₁ s - x₁_alt s) +
        (x₂ s - x₂_alt s) ⬝ᵥ (x₂ s - x₂_alt s)) := by
      have hdx₁_nn : 0 ≤ (x₁ s - x₁_alt s) ⬝ᵥ (x₁ s - x₁_alt s) :=
        Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
      have hdx₂_nn : 0 ≤ (x₂ s - x₂_alt s) ⬝ᵥ (x₂ s - x₂_alt s) :=
        Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
      rw [mul_add]
      exact add_le_add
        ((hlmax₁ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hdx₁_nn))
        ((hlmax₂ _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hdx₂_nn))
    have hV_nn : 0 ≤ V s := add_nonneg
      (hP₁.posSemidef.dotProduct_mulVec_nonneg _) (hP₂.posSemidef.dotProduct_mulVec_nonneg _)
    have hαV : α * V s ≤ ε * ((x₁ s - x₁_alt s) ⬝ᵥ (x₁ s - x₁_alt s) +
        (x₂ s - x₂_alt s) ⬝ᵥ (x₂ s - x₂_alt s)) := by
      calc α * V s
          ≤ (ε / lmax) * V s := mul_le_mul_of_nonneg_right hα_le_ratio hV_nn
        _ ≤ (ε / lmax) * (lmax * ((x₁ s - x₁_alt s) ⬝ᵥ (x₁ s - x₁_alt s) +
            (x₂ s - x₂_alt s) ⬝ᵥ (x₂ s - x₂_alt s))) :=
          mul_le_mul_of_nonneg_left hV_le (div_pos hε_pos hlmax_pos).le
        _ = ε * ((x₁ s - x₁_alt s) ⬝ᵥ (x₁ s - x₁_alt s) +
            (x₂ s - x₂_alt s) ⬝ᵥ (x₂ s - x₂_alt s)) := by
          field_simp [hlmax_pos.ne']
    change V (s + 1) - V s ≤ _ at hcomp
    linarith
  have hV_pow : V t ≤ (1 - α) ^ t * V 0 := by
    induction t with
    | zero => simp
    | succ t ih =>
      calc V (t + 1) ≤ (1 - α) * V t := hV_step t
        _ ≤ (1 - α) * ((1 - α) ^ t * V 0) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (1 - α) ^ (t + 1) * V 0 := by ring
  have hlmin_le : lmin * ((x₁ t - x₁_alt t) ⬝ᵥ (x₁ t - x₁_alt t) +
      (x₂ t - x₂_alt t) ⬝ᵥ (x₂ t - x₂_alt t)) ≤ V t := by
    have hdx₁_nn : 0 ≤ (x₁ t - x₁_alt t) ⬝ᵥ (x₁ t - x₁_alt t) :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have hdx₂_nn : 0 ≤ (x₂ t - x₂_alt t) ⬝ᵥ (x₂ t - x₂_alt t) :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    rw [mul_add]
    exact add_le_add
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) hdx₁_nn).trans (hlmin₁ _))
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) hdx₂_nn).trans (hlmin₂ _))
  have hV0_le : V 0 ≤ lmax * ((x₁ 0 - x₁_alt 0) ⬝ᵥ (x₁ 0 - x₁_alt 0) +
      (x₂ 0 - x₂_alt 0) ⬝ᵥ (x₂ 0 - x₂_alt 0)) := by
    have hdx₁_nn : 0 ≤ (x₁ 0 - x₁_alt 0) ⬝ᵥ (x₁ 0 - x₁_alt 0) :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have hdx₂_nn : 0 ≤ (x₂ 0 - x₂_alt 0) ⬝ᵥ (x₂ 0 - x₂_alt 0) :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    rw [mul_add]
    exact add_le_add
      ((hlmax₁ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hdx₁_nn))
      ((hlmax₂ _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hdx₂_nn))
  have hpow_nn : 0 ≤ (1 - α) ^ t := pow_nonneg (by linarith) t
  have hstep_sq : (x₁ t - x₁_alt t) ⬝ᵥ (x₁ t - x₁_alt t) +
      (x₂ t - x₂_alt t) ⬝ᵥ (x₂ t - x₂_alt t) ≤
      (lmax / lmin) * (1 - α) ^ t *
        ((x₁ 0 - x₁_alt 0) ⬝ᵥ (x₁ 0 - x₁_alt 0) + (x₂ 0 - x₂_alt 0) ⬝ᵥ (x₂ 0 - x₂_alt 0)) := by
    have h1 := hlmin_le.trans (hV_pow.trans (mul_le_mul_of_nonneg_left hV0_le hpow_nn))
    have hdiv : (x₁ t - x₁_alt t) ⬝ᵥ (x₁ t - x₁_alt t) +
        (x₂ t - x₂_alt t) ⬝ᵥ (x₂ t - x₂_alt t) ≤
        (lmax * (1 - α) ^ t *
          ((x₁ 0 - x₁_alt 0) ⬝ᵥ (x₁ 0 - x₁_alt 0) +
            (x₂ 0 - x₂_alt 0) ⬝ᵥ (x₂ 0 - x₂_alt 0))) / lmin :=
      (le_div_iff₀ hlmin_pos).mpr (by linarith [h1])
    linarith [show lmax * (1 - α) ^ t *
      ((x₁ 0 - x₁_alt 0) ⬝ᵥ (x₁ 0 - x₁_alt 0) + (x₂ 0 - x₂_alt 0) ⬝ᵥ (x₂ 0 - x₂_alt 0)) / lmin =
      (lmax / lmin) * (1 - α) ^ t *
        ((x₁ 0 - x₁_alt 0) ⬝ᵥ (x₁ 0 - x₁_alt 0) + (x₂ 0 - x₂_alt 0) ⬝ᵥ (x₂ 0 - x₂_alt 0)) by ring]
  have hdx0_nn : 0 ≤ (x₁ 0 - x₁_alt 0) ⬝ᵥ (x₁ 0 - x₁_alt 0) +
      (x₂ 0 - x₂_alt 0) ⬝ᵥ (x₂ 0 - x₂_alt 0) :=
    add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
      (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
  rw [Real.sq_sqrt (by positivity), pow_mul, Real.sq_sqrt (by linarith)]
  exact hstep_sq.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow_nn) hdx0_nn)

/-- **Finite incremental `ℓ₂`-gain of IQC feedback interconnections** from disturbance `d` to
performance output `z` whenever `(-Q₁z).PosDef` and the coupling LMI holds. -/
theorem feedback_l2Gain_of_storage
    {P₁ : Matrix ι_x₁ ι_x₁ ℝ} (hP₁ : P₁.PosSemidef)
    {P₂ : Matrix ι_x₂ ι_x₂ ℝ} (hP₂ : P₂.PosSemidef)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    {Q₁₁ : Matrix ι_y ι_y ℝ} {S₁₂ : Matrix ι_v ι_y ℝ} {R₁₁ : Matrix ι_v ι_v ℝ}
    {Q₁z : Matrix ι_z ι_z ℝ} (hQ₁z : (-Q₁z).PosDef)
    (S₁z : Matrix ι_d ι_z ℝ) (R₁d : Matrix ι_d ι_d ℝ)
    {Q₂ : Matrix ι_v ι_v ℝ} {S₂ : Matrix ι_y ι_v ℝ} {R₂ : Matrix ι_y ι_y ℝ}
    (hCoup : (-Matrix.fromBlocks (Q₁₁ + R₂) (S₁₂ᵀ + S₂) (S₁₂ + S₂ᵀ) (R₁₁ + Q₂)).PosSemidef) :
    ∃ (c₀ γ_cl : ℝ), 0 < c₀ ∧ 0 ≤ γ_cl ∧
      ∀ (x₁ x₁_alt : ℕ → ι_x₁ → ℝ) (x₂ x₂_alt : ℕ → ι_x₂ → ℝ)
        (y y_alt : ℕ → ι_y → ℝ) (v v_alt : ℕ → ι_v → ℝ)
        (z z_alt : ℕ → ι_z → ℝ) (d d_alt : ℕ → ι_d → ℝ),
        (∀ t, (x₁ (t + 1) - x₁_alt (t + 1)) ⬝ᵥ (P₁ *ᵥ (x₁ (t + 1) - x₁_alt (t + 1))) -
            (x₁ t - x₁_alt t) ⬝ᵥ (P₁ *ᵥ (x₁ t - x₁_alt t)) ≤
          qsrSupplyRate Q₁₁ S₁₂ R₁₁ (y t - y_alt t) (v t - v_alt t) +
            qsrSupplyRate Q₁z S₁z R₁d (z t - z_alt t) (d t - d_alt t) -
            ε₁ * ((x₁ t - x₁_alt t) ⬝ᵥ (x₁ t - x₁_alt t))) →
        (∀ t, (x₂ (t + 1) - x₂_alt (t + 1)) ⬝ᵥ (P₂ *ᵥ (x₂ (t + 1) - x₂_alt (t + 1))) -
            (x₂ t - x₂_alt t) ⬝ᵥ (P₂ *ᵥ (x₂ t - x₂_alt t)) ≤
          qsrSupplyRate Q₂ S₂ R₂ (v t - v_alt t) (y t - y_alt t) -
            ε₂ * ((x₂ t - x₂_alt t) ⬝ᵥ (x₂ t - x₂_alt t))) →
        ∀ T : ℕ,
          ∑ t ∈ Finset.range (T + 1), (z t - z_alt t) ⬝ᵥ (z t - z_alt t) ≤
            c₀ * ((x₁ 0 - x₁_alt 0) ⬝ᵥ (P₁ *ᵥ (x₁ 0 - x₁_alt 0)) +
              (x₂ 0 - x₂_alt 0) ⬝ᵥ (P₂ *ᵥ (x₂ 0 - x₂_alt 0))) +
            γ_cl ^ 2 * ∑ t ∈ Finset.range (T + 1), (d t - d_alt t) ⬝ᵥ (d t - d_alt t) := by
  obtain ⟨qmin, rmax, hqmin_pos, hrmax_nn, hqsr⟩ :=
    exists_qsrSupplyRate_le_neg_dotProduct_add S₁z R₁d hQ₁z
  let c₀ : ℝ := 2 / qmin
  let γ_cl : ℝ := Real.sqrt (2 * rmax / qmin)
  have hc₀_pos : 0 < c₀ := div_pos zero_lt_two hqmin_pos
  have hγ_nn : 0 ≤ γ_cl := Real.sqrt_nonneg _
  refine ⟨c₀, γ_cl, hc₀_pos, hγ_nn,
    fun x₁ x₁_alt x₂ x₂_alt y y_alt v v_alt z z_alt d d_alt h1 h2 T ↦ ?_⟩
  let V (t : ℕ) : ℝ :=
    (x₁ t - x₁_alt t) ⬝ᵥ (P₁ *ᵥ (x₁ t - x₁_alt t)) +
      (x₂ t - x₂_alt t) ⬝ᵥ (P₂ *ᵥ (x₂ t - x₂_alt t))
  have htele : V (T + 1) - V 0 = ∑ t ∈ Finset.range (T + 1), (V (t + 1) - V t) := by
    simpa using (Finset.sum_range_sub V (T + 1)).symm
  have hsum_le : V (T + 1) - V 0 ≤
      -(qmin / 2) * (∑ t ∈ Finset.range (T + 1), (z t - z_alt t) ⬝ᵥ (z t - z_alt t)) +
        rmax * (∑ t ∈ Finset.range (T + 1), (d t - d_alt t) ⬝ᵥ (d t - d_alt t)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, htele]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hcomp := feedback_composite_storage_step hCoup (h1 t) (h2 t)
    have hq_t := hqsr (z t - z_alt t) (d t - d_alt t)
    have hmin_nn : 0 ≤ min ε₁ ε₂ *
        ((x₁ t - x₁_alt t) ⬝ᵥ (x₁ t - x₁_alt t) + (x₂ t - x₂_alt t) ⬝ᵥ (x₂ t - x₂_alt t)) := by
      have hmin_e : 0 ≤ min ε₁ ε₂ := le_min hε₁ hε₂
      have hdx_nn : 0 ≤ (x₁ t - x₁_alt t) ⬝ᵥ (x₁ t - x₁_alt t) +
          (x₂ t - x₂_alt t) ⬝ᵥ (x₂ t - x₂_alt t) :=
        add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
          (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
      exact mul_nonneg hmin_e hdx_nn
    change V (t + 1) - V t ≤ _ at hcomp
    linarith
  have hVT_nn : 0 ≤ V (T + 1) :=
    add_nonneg (hP₁.dotProduct_mulVec_nonneg _) (hP₂.dotProduct_mulVec_nonneg _)
  have hq_bound : (qmin / 2) * ∑ t ∈ Finset.range (T + 1), (z t - z_alt t) ⬝ᵥ (z t - z_alt t) ≤
      V 0 + rmax * ∑ t ∈ Finset.range (T + 1), (d t - d_alt t) ⬝ᵥ (d t - d_alt t) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hq_bound hc₀_pos.le
  have hc_cancel : c₀ * (qmin / 2) = 1 := by
    dsimp only [c₀]
    field_simp [hqmin_pos.ne']
  have hγ_sq : γ_cl ^ 2 = c₀ * rmax := by
    dsimp only [γ_cl, c₀]
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hrmax_nn) hqmin_pos.le)]
    ring
  rw [← mul_assoc, hc_cancel, one_mul, mul_add, ← mul_assoc, ← hγ_sq] at hmul
  exact hmul

end FeedbackInterconnection

/-! ### 4. Concrete Scalar `ℓ₂`-Gain Dissipation Certificate -/

section Witness

/-- Explicit `1`-state, `1`-neuron scalar ReLU REN satisfying the strict dissipation LMI for
incremental `ℓ₂`-gain `γ = 2` (`P = 1`, `Λ = 1`), hence well-posed and contracting. -/
private theorem exists_ren_scalar_l2Gain_dissipationLMI_witness :
    ∃ net : RecurrentEquilibriumNet 1 1 1 1,
      net.act = Real.relu ∧ net.IsAcyclic ∧ net.IsWellPosed ∧
      (net.dissipationLMIMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1)
        (-(1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0
        ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))).PosDef := by
  let net : RecurrentEquilibriumNet 1 1 1 1 :=
    { A := Matrix.of fun _ _ ↦ (1 / 4 : ℝ)
      B₁ := Matrix.of fun _ _ ↦ (1 / 4 : ℝ)
      B₂ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
      C₁ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
      D₁₁ := 0
      D₁₂ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
      C₂ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
      D₂₁ := Matrix.of fun _ _ ↦ (1 / 4 : ℝ)
      D₂₂ := 0
      bx := 0
      bv := 0
      by_ := 0
      act := Real.relu
      hact := isSlopeRestrictedOnZeroOne_relu }
  have hacyc : net.IsAcyclic := net.isAcyclic_iff.mpr fun _ _ _ ↦ rfl
  have hwp : net.IsWellPosed := net.isWellPosed_of_isAcyclic hacyc
  let L := net.dissipationLMIMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1)
    (-(1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
  have hsymm : L.IsSymm := net.isSymm_dissipationLMIMatrix Matrix.isSymm_one _
    (Matrix.isSymm_one.smul _) 0 (Matrix.isSymm_one.smul _)
  have hL_pos : L.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_iff_isSymm.mpr hsymm, ?_⟩
    intro ξ hξ
    rw [star_trivial]
    let dx : Fin 1 → ℝ := fun _ ↦ ξ (Sum.inl 0)
    let dw : Fin 1 → ℝ := fun _ ↦ ξ (Sum.inr (Sum.inl 0))
    let du : Fin 1 → ℝ := fun _ ↦ ξ (Sum.inr (Sum.inr 0))
    have hξ_eq : ξ = Sum.elim dx (Sum.elim dw du) := by
      ext k
      rcases k with i | j
      · fin_cases i; rfl
      · rcases j with i | i <;> fin_cases i <;> rfl
    let x0 : ℝ := dx 0
    let w0 : ℝ := dw 0
    let u0 : ℝ := du 0
    have hneq : x0 ≠ 0 ∨ w0 ≠ 0 ∨ u0 ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hξ
      rw [hξ_eq]
      ext k
      rcases k with i | j
      · fin_cases i; exact h0.1
      · rcases j with i | i <;> fin_cases i
        · exact h0.2.1
        · exact h0.2.2
    have hid := net.dissipation_identity (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1)
      (-(1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0
      ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) dx dw du
    dsimp only at hid
    rw [← hξ_eq] at hid
    have hquad : ξ ⬝ᵥ (L *ᵥ ξ) =
        (13 / 16 : ℝ) * x0 ^ 2 + (61 / 32 : ℝ) * w0 ^ 2 + (7 / 4 : ℝ) * u0 ^ 2 -
          (5 / 4 : ℝ) * x0 * w0 - (1 / 4 : ℝ) * x0 * u0 - (5 / 4 : ℝ) * w0 * u0 := by
      have hL_from_id : ξ ⬝ᵥ (L *ᵥ ξ) =
          qsrSupplyRate (-(1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0
            ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
            (net.C₂ *ᵥ dx + net.D₂₁ *ᵥ dw + net.D₂₂ *ᵥ du) du -
          Sum.elim (net.C₁ *ᵥ dx + net.D₁₁ *ᵥ dw + net.D₁₂ *ᵥ du) dw ⬝ᵥ
            (Matrix.fromBlocks 0 (Matrix.diagonal fun _ ↦ 1) (Matrix.diagonal fun _ ↦ 1)
              ((-2 : ℝ) • Matrix.diagonal fun _ ↦ 1) *ᵥ
              Sum.elim (net.C₁ *ᵥ dx + net.D₁₁ *ᵥ dw + net.D₁₂ *ᵥ du) dw) -
          ((net.A *ᵥ dx + net.B₁ *ᵥ dw + net.B₂ *ᵥ du) ⬝ᵥ
            ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (net.A *ᵥ dx + net.B₁ *ᵥ dw + net.B₂ *ᵥ du)) -
            dx ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ dx)) := by
        dsimp only [L]
        linarith
      have hhalf : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
      rw [hL_from_id, hhalf, qsrSupplyRate_l2Gain, dotProduct_iqcBlock_mulVec]
      simp only [net, Matrix.zero_mulVec, add_zero, dotProduct, Matrix.mulVec, Fin.sum_univ_one,
        Fin.isValue, Matrix.of_apply, Pi.add_apply, Matrix.one_apply_eq, Pi.zero_apply]
      change _ = (13 / 16 : ℝ) * (dx 0) ^ 2 + (61 / 32 : ℝ) * (dw 0) ^ 2 +
        (7 / 4 : ℝ) * (du 0) ^ 2 - (5 / 4 : ℝ) * (dx 0) * (dw 0) -
        (1 / 4 : ℝ) * (dx 0) * (du 0) - (5 / 4 : ℝ) * (dw 0) * (du 0)
      ring
    have hpos_form : (13 / 16 : ℝ) * x0 ^ 2 + (61 / 32 : ℝ) * w0 ^ 2 + (7 / 4 : ℝ) * u0 ^ 2 -
        (5 / 4 : ℝ) * x0 * w0 - (1 / 4 : ℝ) * x0 * u0 - (5 / 4 : ℝ) * w0 * u0 =
        (13 / 16 : ℝ) * (x0 - (10 / 13 : ℝ) * w0 - (2 / 13 : ℝ) * u0) ^ 2 +
          (593 / 416 : ℝ) * (w0 - (300 / 593 : ℝ) * u0) ^ 2 + (810 / 593 : ℝ) * u0 ^ 2 := by
      ring
    rw [hquad, hpos_form]
    rcases hneq with hx | hw | hu
    · by_cases hwu : w0 = 0 ∧ u0 = 0
      · rw [hwu.1, hwu.2]
        have hpos1 : 0 < (13 / 16 : ℝ) * (x0 - (10 / 13 : ℝ) * 0 - (2 / 13 : ℝ) * 0) ^ 2 := by
          have hx' : x0 - (10 / 13 : ℝ) * 0 - (2 / 13 : ℝ) * 0 ≠ 0 := by simpa using hx
          positivity
        nlinarith
      · have h1 : 0 ≤ (13 / 16 : ℝ) * (x0 - (10 / 13 : ℝ) * w0 - (2 / 13 : ℝ) * u0) ^ 2 := by
          positivity
        have h23 : 0 < (593 / 416 : ℝ) * (w0 - (300 / 593 : ℝ) * u0) ^ 2 +
            (810 / 593 : ℝ) * u0 ^ 2 := by
          by_cases hu0 : u0 = 0
          · have hw0 : w0 ≠ 0 := fun hw0 ↦ hwu ⟨hw0, hu0⟩
            rw [hu0]
            have hw' : w0 - (300 / 593 : ℝ) * 0 ≠ 0 := by simpa using hw0
            have hpos2 : 0 < (593 / 416 : ℝ) * (w0 - (300 / 593 : ℝ) * 0) ^ 2 := by positivity
            nlinarith
          · positivity
        linarith
    · by_cases hu0 : u0 = 0
      · have h1 : 0 ≤ (13 / 16 : ℝ) * (x0 - (10 / 13 : ℝ) * w0 - (2 / 13 : ℝ) * u0) ^ 2 := by
          positivity
        have h2 : 0 < (593 / 416 : ℝ) * (w0 - (300 / 593 : ℝ) * u0) ^ 2 := by
          rw [hu0]
          have hw' : w0 - (300 / 593 : ℝ) * 0 ≠ 0 := by simpa using hw
          positivity
        have h3 : 0 ≤ (810 / 593 : ℝ) * u0 ^ 2 := by positivity
        linarith
      · positivity
    · positivity
  exact ⟨net, rfl, hacyc, hwp, hL_pos⟩

end Witness

end PaperLib.Optimization
