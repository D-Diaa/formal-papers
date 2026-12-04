/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SymmetricFock.PhotonStatistics

import Mathlib.Tactic.FieldSimp

/-!
# Total Photon-Number Threshold Projections and Purification Fidelity of Displaced Thermal States

Total photon-number threshold projections and purification fidelity lower bounds for $k$-mode
displaced thermal states $S_N^k(\alpha)$ on $\Gamma_{\mathrm{sym}}(\mathbb{C}^k)$:

1. **Total photon-number threshold projections**: orthogonal projections
   $\Pi_\xi = \sum_{\sum_j n_j \le \xi} |n\rangle\langle n|$, Weyl-displaced projections
   $W(\alpha)\Pi_\xi W(\alpha)^*$, unitary Weyl covariance
   $W(-\alpha) S_N^k(\beta) W(\alpha) = S_N^k(\beta - \alpha)$, and exact trace acceptance and
   rejection probabilities against $S_N^k(\beta)$.
2. **Displaced thermal purification fidelity lower bound**: explicit purification
   $X_\alpha = W(\alpha) S_N^k(0)^{1/2} W(-c\alpha)$ with $c = 2\sqrt{N(N+1)}/(2N+1)$,
   satisfying $X_\alpha X_\alpha^* = S_N^k(\alpha)$ and
   $\exp(-\|\alpha - \beta\|^2 / (2N + 1)) = |\mathrm{tr}(X_\alpha^* X_\beta)|^2
   \le F_{\mathrm{sq}}(S_N^k(\alpha), S_N^k(\beta))$, together with concrete non-vacuity
   witnesses on $\Gamma_{\mathrm{sym}}(\mathbb{C})$.

## Main declarations

- `SymmetricFock.numberThresholdProj`, `SymmetricFock.weyl_conj_numberThresholdProj_nonneg`,
  `SymmetricFock.weyl_conj_numberThresholdProj_le_one`,
  `SymmetricFock.weyl_conj_displacedThermalState`,
  `SymmetricFock.re_operatorTrace_weyl_conj_numberThresholdProj_comp_displacedThermalState`,
  `SymmetricFock.one_sub_re_operatorTrace_weyl_conj_numberThresholdProj_comp_displacedThermalState`:
  total photon-number threshold projections and displaced thermal tail probabilities.
- `SymmetricFock.purificationShiftCoeff`, `SymmetricFock.displacedThermalPurification`,
  `SymmetricFock.displacedThermalPurification_comp_adjoint`,
  `SymmetricFock.norm_sq_operatorTrace_adjoint_displacedThermalPurification_comp`,
  `SymmetricFock.exp_le_squaredQuantumFidelity_displacedThermalState`,
  `SymmetricFock.exists_displacedThermalState_witnesses`: purification fidelity lower bound and
  concrete non-vacuity witnesses.
-/

@[expose] public section

open PaperLib.Polynomial

noncomputable section

open Complex Filter Set Submodule ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate ENNReal InnerProductSpace lp Topology

namespace SymmetricFock

open PaperLib.SymmetricFock

/-! ### 1. Total Photon-Number Threshold Projections -/

section NumberThreshold

/-- Orthogonal projection
$\Pi_\xi = \sum_{n \in \mathbb{N}^k : \sum_j n_j \le \xi} |n\rangle\langle n|$
onto total photon number at most $\xi$. -/
def numberThresholdProj (k : ℕ) (ξ : ℝ) :
    SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin k)) :=
  fockDiagOp k (fun n ↦ if ((∑ j : Fin k, n j : ℕ) : ℝ) ≤ ξ then 1 else 0) 1
    (fun n ↦ by split_ifs <;> norm_num)

/-- Definitional unfolding of `SymmetricFock.numberThresholdProj`. -/
theorem numberThresholdProj_def (k : ℕ) (ξ : ℝ) :
    numberThresholdProj k ξ =
      fockDiagOp k (fun n ↦ if ((∑ j : Fin k, n j : ℕ) : ℝ) ≤ ξ then 1 else 0) 1
        (fun n ↦ by split_ifs <;> norm_num) := rfl

/-- Action of `SymmetricFock.numberThresholdProj` on Fock occupation basis vectors. -/
@[simp]
theorem numberThresholdProj_apply_basis (k : ℕ) (ξ : ℝ) (n : Fin k → ℕ) :
    numberThresholdProj k ξ (fockOccupationBasis k n) =
      (if ((∑ j : Fin k, n j : ℕ) : ℝ) ≤ ξ then (1 : ℂ) else 0) •
        fockOccupationBasis k n := by
  rw [numberThresholdProj_def, fockDiagOp_apply_basis]

/-- Positivity of `SymmetricFock.numberThresholdProj`. -/
theorem numberThresholdProj_nonneg (k : ℕ) (ξ : ℝ) :
    (numberThresholdProj k ξ).IsPositive := by
  rw [← nonneg_iff_isPositive]
  have heq : numberThresholdProj k ξ =
      fockDiagOp k (fun n ↦ ((if ((∑ j : Fin k, n j : ℕ) : ℝ) ≤ ξ then (1 : ℝ) else 0 : ℝ) : ℂ))
        1 (fun n ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs]
          split_ifs <;> norm_num) :=
    fockDiagOp_congr k (fun n ↦ by split_ifs <;> simp) _ _ _ _
  rw [heq]
  exact fockDiagOp_nonneg_of_real k
    (fun n ↦ if ((∑ j : Fin k, n j : ℕ) : ℝ) ≤ ξ then (1 : ℝ) else 0)
    (fun n ↦ by split_ifs <;> norm_num) 1 _

/-- Operator upper bound `numberThresholdProj k ξ ≤ 1`. -/
theorem numberThresholdProj_le_one (k : ℕ) (ξ : ℝ) :
    numberThresholdProj k ξ ≤ 1 := by
  have heq : numberThresholdProj k ξ =
      fockDiagOp k (fun n ↦ ((if ((∑ j : Fin k, n j : ℕ) : ℝ) ≤ ξ then (1 : ℝ) else 0 : ℝ) : ℂ))
        1 (fun n ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs]
          split_ifs <;> norm_num) :=
    fockDiagOp_congr k (fun n ↦ by split_ifs <;> simp) _ _ _ _
  rw [heq]
  exact fockDiagOp_le_one_of_real k
    (fun n ↦ if ((∑ j : Fin k, n j : ℕ) : ℝ) ≤ ξ then (1 : ℝ) else 0)
    (fun n ↦ by split_ifs <;> norm_num) 1 _

private lemma adjoint_weylOp (k : ℕ) (α : EuclideanSpace ℂ (Fin k)) :
    ContinuousLinearMap.adjoint
      ((weylOp α) : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ]
        SymFock (EuclideanSpace ℂ (Fin k))) =
      ((weylOp (-α)) : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ]
        SymFock (EuclideanSpace ℂ (Fin k))) := by
  rw [LinearIsometryEquiv.adjoint_eq_symm, weylOp_symm]

/-- Positivity of the Weyl-displaced threshold projector $W(\alpha) \Pi_\xi W(\alpha)^*$. -/
theorem weyl_conj_numberThresholdProj_nonneg (k : ℕ) (ξ : ℝ)
    (α : EuclideanSpace ℂ (Fin k)) :
    (((weylOp α) : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ]
        SymFock (EuclideanSpace ℂ (Fin k))) ∘L
      numberThresholdProj k ξ ∘L
      ((weylOp (-α)) : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ]
        SymFock (EuclideanSpace ℂ (Fin k)))).IsPositive := by
  rw [← adjoint_weylOp]
  exact (numberThresholdProj_nonneg k ξ).conj_adjoint _

/-- Operator upper bound $W(\alpha) \Pi_\xi W(\alpha)^* \le 1$. -/
theorem weyl_conj_numberThresholdProj_le_one (k : ℕ) (ξ : ℝ)
    (α : EuclideanSpace ℂ (Fin k)) :
    (((weylOp α) : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ]
        SymFock (EuclideanSpace ℂ (Fin k))) ∘L
      numberThresholdProj k ξ ∘L
      ((weylOp (-α)) : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ]
        SymFock (EuclideanSpace ℂ (Fin k)))) ≤ 1 := by
  rw [← sub_nonneg, nonneg_iff_isPositive]
  have h1 : (1 : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ]
      SymFock (EuclideanSpace ℂ (Fin k))) =
      ((weylOp α) : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ]
          SymFock (EuclideanSpace ℂ (Fin k))) ∘L
        (1 : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ]
          SymFock (EuclideanSpace ℂ (Fin k))) ∘L
        ((weylOp (-α)) : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ]
          SymFock (EuclideanSpace ℂ (Fin k))) := by
    refine ContinuousLinearMap.ext fun ψ ↦ ?_
    change ψ = weylOp α (weylOp (-α) ψ)
    rw [← weylOp_symm, LinearIsometryEquiv.apply_symm_apply]
  have hsub : (1 : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ]
      SymFock (EuclideanSpace ℂ (Fin k))) -
      (((weylOp α) : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ]
          SymFock (EuclideanSpace ℂ (Fin k))) ∘L
        numberThresholdProj k ξ ∘L
        ((weylOp (-α)) : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ]
          SymFock (EuclideanSpace ℂ (Fin k)))) =
      ((weylOp α) : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ]
          SymFock (EuclideanSpace ℂ (Fin k))) ∘L
        (1 - numberThresholdProj k ξ) ∘L
        ((weylOp (-α)) : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ]
          SymFock (EuclideanSpace ℂ (Fin k))) := by
    conv_lhs => rw [h1]
    refine ContinuousLinearMap.ext fun ψ ↦ ?_
    simp [sub_apply]
  rw [hsub, ← adjoint_weylOp]
  exact (nonneg_iff_isPositive.mp (sub_nonneg.mpr (numberThresholdProj_le_one k ξ))).conj_adjoint _

/-- Unitary Weyl covariance of displaced thermal states:
$W(-\alpha) S_N^k(\beta) W(\alpha) = S_N^k(\beta - \alpha)$. -/
theorem weyl_conj_displacedThermalState (k : ℕ) (N : ℝ)
    (α β : EuclideanSpace ℂ (Fin k)) :
    ((weylOp (-α)) : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ]
        SymFock (EuclideanSpace ℂ (Fin k))) ∘L
      displacedThermalState k N β ∘L
      ((weylOp α) : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ]
        SymFock (EuclideanSpace ℂ (Fin k))) =
      displacedThermalState k N (β - α) := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  rw [displacedThermalState_def, displacedThermalState_def]
  change weylOp (-α) (weylOp β (thermalState k N (weylOp (-β) (weylOp α ψ)))) =
    weylOp (β - α) (thermalState k N (weylOp (-(β - α)) ψ))
  rw [weylOp_comp_apply, weylOp_comp_apply, map_smul, map_smul, smul_smul, ← Complex.exp_add]
  have h1 : -α + β = β - α := by abel
  have h2 : -β + α = -(β - α) := by abel
  have hzero : -Complex.I * ((⟪-α, β⟫_ℂ).im : ℂ) +
      (-Complex.I * ((⟪-β, α⟫_ℂ).im : ℂ)) = 0 := by
    have him1 : (⟪-α, β⟫_ℂ).im = -(⟪α, β⟫_ℂ).im := by
      rw [inner_neg_left, Complex.neg_im]
    have him2 : (⟪-β, α⟫_ℂ).im = (⟪α, β⟫_ℂ).im := by
      rw [inner_neg_left, ← inner_conj_symm, Complex.neg_im, Complex.conj_im, neg_neg]
    rw [him1, him2]
    push_cast
    ring
  rw [h1, h2, hzero, Complex.exp_zero, one_smul]

/-- Exact acceptance probability of the displaced threshold projector:
$\mathrm{Re}\,\mathrm{tr}\bigl((W(\alpha)\Pi_\xi W(\alpha)^*) S_N^k(\beta)\bigr)
= \sum_{\sum_j n_j \le \xi} p_N^k(n \mid \beta - \alpha)$. -/
theorem re_operatorTrace_weyl_conj_numberThresholdProj_comp_displacedThermalState
    (k : ℕ) (N ξ : ℝ) (α β : EuclideanSpace ℂ (Fin k)) :
    RCLike.re ((((weylOp α) : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ]
          SymFock (EuclideanSpace ℂ (Fin k))) ∘L
        numberThresholdProj k ξ ∘L
        ((weylOp (-α)) : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ]
          SymFock (EuclideanSpace ℂ (Fin k)))) ∘L
      displacedThermalState k N β).operatorTrace =
      ∑' n : Fin k → ℕ,
        if ((∑ j : Fin k, n j : ℕ) : ℝ) ≤ ξ then photonNumberProb k N (β - α) n else 0 := by
  let U : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin k)) :=
    (weylOp α : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin k)))
  let Uinv : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin k)) :=
    (weylOp (-α) : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin k)))
  let P := numberThresholdProj k ξ
  let ρ := displacedThermalState k N β
  let T := (P ∘L Uinv) ∘L ρ ∘L ContinuousLinearMap.id ℂ _
  have hT_lt : T.nuclearENorm < ∞ :=
    (nuclearENorm_comp_comp_le (P ∘L Uinv) ρ (ContinuousLinearMap.id ℂ _)).trans_lt
      (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top eNorm_lt_top
          (isDensityOperator_displacedThermalState k N β).nuclearENorm_lt_top)
        eNorm_lt_top)
  have hassoc : (U ∘L P ∘L Uinv) ∘L ρ = U ∘L T := by
    refine ContinuousLinearMap.ext fun ψ ↦ ?_; simp [T]
  have hcomm : T ∘L U = P ∘L displacedThermalState k N (β - α) := by
    rw [← weyl_conj_displacedThermalState k N α β]
    refine ContinuousLinearMap.ext fun ψ ↦ ?_; simp [T, U, Uinv, ρ]
  have htc : P ∘L displacedThermalState k N (β - α) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (SymFock (EuclideanSpace ℂ (Fin k)))
        (SymFock (EuclideanSpace ℂ (Fin k)))).finiteSubmodule := by
    rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
    rw [← hcomm]
    have hU_lt : (T ∘L U).nuclearENorm < ∞ := by
      have hid : T ∘L U = (P ∘L Uinv) ∘L ρ ∘L U := by
        refine ContinuousLinearMap.ext fun ψ ↦ ?_; simp [T]
      rw [hid]
      exact (nuclearENorm_comp_comp_le (P ∘L Uinv) ρ U).trans_lt
        (ENNReal.mul_lt_top
          (ENNReal.mul_lt_top eNorm_lt_top
            (isDensityOperator_displacedThermalState k N β).nuclearENorm_lt_top)
          eNorm_lt_top)
    exact hU_lt
  rw [hassoc, operatorTrace_comp_comm hT_lt U, hcomm,
    ← tsum_re_inner_eq_re_operatorTrace_of_mem_traceClass htc (fockOccupationBasis k)]
  refine tsum_congr fun n ↦ ?_
  have hPadj : ContinuousLinearMap.adjoint P = P := by
    dsimp only [P]
    rw [numberThresholdProj_def, fockDiagOp_adjoint]
    exact fockDiagOp_congr k (fun m ↦ by split_ifs <;> simp) _ _ _ _
  have hip : ⟪fockOccupationBasis k n,
      (P ∘L displacedThermalState k N (β - α)) (fockOccupationBasis k n)⟫_ℂ =
      ⟪P (fockOccupationBasis k n),
        displacedThermalState k N (β - α) (fockOccupationBasis k n)⟫_ℂ := by
    rw [comp_apply, ← adjoint_inner_left, hPadj]
  rw [hip]
  dsimp only [P]
  rw [numberThresholdProj_def, fockDiagOp_apply_basis, inner_smul_left]
  split_ifs with hle
  · simp [photonNumberProb_def]
  · simp

/-- Exact rejection probability of the displaced threshold projector:
$1 - \mathrm{Re}\,\mathrm{tr}\bigl((W(\alpha)\Pi_\xi W(\alpha)^*) S_N^k(\beta)\bigr)
= \sum_{\sum_j n_j > \xi} p_N^k(n \mid \beta - \alpha)$. -/
theorem one_sub_re_operatorTrace_weyl_conj_numberThresholdProj_comp_displacedThermalState
    (k : ℕ) (N ξ : ℝ) (α β : EuclideanSpace ℂ (Fin k)) :
    1 - RCLike.re ((((weylOp α) : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ]
          SymFock (EuclideanSpace ℂ (Fin k))) ∘L
        numberThresholdProj k ξ ∘L
        ((weylOp (-α)) : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ]
          SymFock (EuclideanSpace ℂ (Fin k)))) ∘L
      displacedThermalState k N β).operatorTrace =
      ∑' n : Fin k → ℕ,
        if ξ < ((∑ j : Fin k, n j : ℕ) : ℝ) then photonNumberProb k N (β - α) n else 0 := by
  rw [re_operatorTrace_weyl_conj_numberThresholdProj_comp_displacedThermalState,
    ← tsum_photonNumberProb k N (β - α)]
  have hsum_le : Summable (fun n : Fin k → ℕ ↦
      if ((∑ j : Fin k, n j : ℕ) : ℝ) ≤ ξ then photonNumberProb k N (β - α) n else 0) :=
    Summable.of_nonneg_of_le
      (fun n ↦ by
        split_ifs
        · exact photonNumberProb_nonneg k N _ n
        · exact le_rfl)
      (fun n ↦ by
        split_ifs
        · exact le_rfl
        · exact photonNumberProb_nonneg k N _ n)
      (summable_photonNumberProb k N (β - α))
  rw [← (summable_photonNumberProb k N (β - α)).tsum_sub hsum_le]
  refine tsum_congr fun n ↦ ?_
  split_ifs with h1 h2 <;> linarith

end NumberThreshold

/-! ### 2. Displaced Thermal Purification Fidelity Lower Bound and Witnesses -/

section PurificationFidelity

/-- Purification displacement scaling factor $c = \frac{2\sqrt{N(N+1)}}{2N+1}$. -/
def purificationShiftCoeff (N : ℝ) : ℝ :=
  2 * Real.sqrt (N * (N + 1)) / (2 * N + 1)

/-- Nonnegativity of `SymmetricFock.purificationShiftCoeff` for `0 ≤ N`. -/
theorem purificationShiftCoeff_nonneg {N : ℝ} (hN : 0 ≤ N) :
    0 ≤ purificationShiftCoeff N := by
  unfold purificationShiftCoeff
  positivity

/-- Canonical purification operator $X_\alpha \coloneqq W(\alpha) S_N^k(0)^{1/2} W(-c\alpha)$
satisfying $X_\alpha X_\alpha^* = S_N^k(\alpha)$. -/
def displacedThermalPurification (k : ℕ) (N : ℝ) (α : EuclideanSpace ℂ (Fin k)) :
    SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin k)) :=
  ((weylOp α) : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ]
      SymFock (EuclideanSpace ℂ (Fin k))) ∘L
    (thermalState k N).posSqrt ∘L
    ((weylOp (-(purificationShiftCoeff N • α))) : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ]
      SymFock (EuclideanSpace ℂ (Fin k)))

/-- Purification identity $X_\alpha X_\alpha^* = S_N^k(\alpha)$. -/
theorem displacedThermalPurification_comp_adjoint (k : ℕ) (N : ℝ)
    (α : EuclideanSpace ℂ (Fin k)) :
    displacedThermalPurification k N α ∘L
      ContinuousLinearMap.adjoint (displacedThermalPurification k N α) =
      displacedThermalState k N α := by
  have hadj : ContinuousLinearMap.adjoint (displacedThermalPurification k N α) =
      ((weylOp (purificationShiftCoeff N • α)) : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ]
          SymFock (EuclideanSpace ℂ (Fin k))) ∘L
        (thermalState k N).posSqrt ∘L
        ((weylOp (-α)) : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ]
          SymFock (EuclideanSpace ℂ (Fin k))) := by
    simp only [displacedThermalPurification, adjoint_comp, adjoint_weylOp, adjoint_posSqrt,
      neg_neg, comp_assoc]
  rw [hadj]
  have hsqrt : (thermalState k N).posSqrt ∘L (thermalState k N).posSqrt = thermalState k N :=
    posSqrt_comp_posSqrt (isDensityOperator_thermalState k N).nonneg
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  have h2 := congrFun (congrArg DFunLike.coe hsqrt) (weylOp (-α) ψ)
  simp only [comp_apply] at h2
  dsimp only [displacedThermalPurification]
  simp only [displacedThermalState_def, comp_apply]
  change weylOp α ((thermalState k N).posSqrt
    (weylOp (-(purificationShiftCoeff N • α))
      (weylOp (purificationShiftCoeff N • α) ((thermalState k N).posSqrt (weylOp (-α) ψ))))) =
    weylOp α ((thermalState k N) (weylOp (-α) ψ))
  rw [← weylOp_symm, LinearIsometryEquiv.symm_apply_apply, h2]

private lemma thermalState_posSqrt_eq_fockDiagOp (k : ℕ) {N : ℝ} (hN : 0 ≤ N) :
    (thermalState k N).posSqrt =
      fockDiagOp k (fun n ↦
        ((Real.sqrt (1 / (N + 1)) ^ k *
          ∏ j : Fin k, Real.sqrt (N / (N + 1)) ^ (n j) : ℝ) : ℂ)) 1
        (fun n ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have h1 : Real.sqrt (1 / (N + 1)) ^ k ≤ 1 := pow_le_one₀ (by positivity)
            (Real.sqrt_le_one.mpr (div_le_one_of_le₀ (by linarith) (by positivity)))
          have h2 : (∏ j : Fin k, Real.sqrt (N / (N + 1)) ^ (n j)) ≤ 1 := by
            have hle1 : ∀ j : Fin k, Real.sqrt (N / (N + 1)) ^ (n j) ≤ 1 := fun j ↦
              pow_le_one₀ (by positivity)
                (Real.sqrt_le_one.mpr (div_le_one_of_le₀ (by linarith) (by positivity)))
            classical
            induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih =>
              rw [Finset.prod_insert ha]
              exact (mul_le_mul (hle1 a) ih (Finset.prod_nonneg fun j _ ↦ by positivity)
                zero_le_one).trans_eq (one_mul 1)
          exact (mul_le_mul h1 h2 (by positivity) zero_le_one).trans_eq (one_mul 1)) := by
  rw [thermalState_def, fockDiagOp_posSqrt_of_real k _ (multiThermalWeight_nonneg k N) 1 _]
  refine fockDiagOp_congr k (fun n ↦ ?_) _ _ _ _
  congr 1
  rw [multiThermalWeight_def]
  have hsqrt_pow : ∀ {x : ℝ}, 0 ≤ x → ∀ m : ℕ, Real.sqrt (x ^ m) = Real.sqrt x ^ m :=
    fun {x} hx m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx m), ih]
  have hprod_eq : (∏ j : Fin k, thermalWeight N (n j)) =
      (1 / (N + 1)) ^ k * ∏ j : Fin k, (N / (N + 1)) ^ (n j) := by
    simp_rw [thermalWeight_eq_of_nonneg hN, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  rw [hprod_eq, Real.sqrt_mul (by positivity), hsqrt_pow (by positivity)]
  congr 1
  have hsqrt_prod : ∀ (s : Finset (Fin k)) (g : Fin k → ℝ),
      (∀ j ∈ s, 0 ≤ g j) → Real.sqrt (∏ j ∈ s, g j) = ∏ j ∈ s, Real.sqrt (g j) := by
    intro s g hg
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.sqrt_mul (hg a (Finset.mem_insert_self a s)),
        ih (fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))]
  rw [hsqrt_prod Finset.univ _ (fun j _ ↦ by positivity)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [hsqrt_pow (by positivity)]

private lemma thermalState_posSqrt_expVec (k : ℕ) {N : ℝ} (hN : 0 ≤ N)
    (y : EuclideanSpace ℂ (Fin k)) :
    (thermalState k N).posSqrt (expVec y) =
      ((Real.sqrt (1 / (N + 1)) ^ k : ℝ) : ℂ) •
        expVec (((Real.sqrt (N / (N + 1)) : ℝ) : ℂ) • y) := by
  apply (fockOccupationBasis k).repr.injective
  refine lp.ext (funext fun n ↦ ?_)
  rw [(fockOccupationBasis k).repr_apply_apply, (fockOccupationBasis k).repr_apply_apply]
  have hadj : ⟪fockOccupationBasis k n, (thermalState k N).posSqrt (expVec y)⟫_ℂ =
      ⟪(thermalState k N).posSqrt (fockOccupationBasis k n), expVec y⟫_ℂ := by
    rw [← adjoint_inner_left, adjoint_posSqrt]
  rw [hadj, thermalState_posSqrt_eq_fockDiagOp k hN, fockDiagOp_apply_basis, inner_smul_left,
    inner_smul_right, inner_fockOccupationBasis_expVec, inner_fockOccupationBasis_expVec,
    Complex.conj_ofReal, bargmannCoeff_def, bargmannCoeff_def]
  have hcast : ((Real.sqrt (1 / (N + 1)) ^ k *
        ∏ j : Fin k, Real.sqrt (N / (N + 1)) ^ (n j) : ℝ) : ℂ) =
      ((Real.sqrt (1 / (N + 1)) ^ k : ℝ) : ℂ) *
        ∏ j : Fin k, ((Real.sqrt (N / (N + 1)) : ℝ) : ℂ) ^ (n j) := by
    rw [Complex.ofReal_mul, Complex.ofReal_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Complex.ofReal_pow]
  rw [hcast, mul_assoc]
  congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul, mul_pow]
  ring

/-- Exact squared Hilbert--Schmidt inner product of the displaced thermal purifications:
$\|\mathrm{tr}(X_\alpha^* X_\beta)\|^2 = \exp\bigl(-\frac{\|\alpha - \beta\|^2}{2N + 1}\bigr)$. -/
theorem norm_sq_operatorTrace_adjoint_displacedThermalPurification_comp
    (k : ℕ) {N : ℝ} (hN : 0 ≤ N) (α β : EuclideanSpace ℂ (Fin k)) :
    ‖(ContinuousLinearMap.adjoint (displacedThermalPurification k N α) ∘L
        displacedThermalPurification k N β).operatorTrace‖ ^ 2 =
      Real.exp (-‖α - β‖ ^ 2 / (2 * N + 1)) := by
  let c : ℝ := purificationShiftCoeff N
  let δ : EuclideanSpace ℂ (Fin k) := β - α
  let S_half := (thermalState k N).posSqrt
  let W (v : EuclideanSpace ℂ (Fin k)) :
      SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin k)) := weylOp v
  let W₁ (z : ℂ) :
      SymFock (EuclideanSpace ℂ (Fin 1)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin 1)) :=
    weylOp (singleModeVec z)
  have hS_hs : S_half.IsHilbertSchmidt :=
    (isDensityOperator_thermalState k N).isHilbertSchmidt_posSqrt
  have hadj_eq : ContinuousLinearMap.adjoint (displacedThermalPurification k N α) =
      W (c • α) ∘L S_half ∘L W (-α) := by
    simp only [displacedThermalPurification, adjoint_comp, adjoint_weylOp, adjoint_posSqrt,
      neg_neg, comp_assoc, c, S_half, W]
  let T : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin k)) :=
    S_half ∘L W (-α) ∘L W β ∘L S_half ∘L W (-(c • β))
  have hT_hs2 : (W (-α) ∘L W β ∘L S_half ∘L W (-(c • β))).IsHilbertSchmidt :=
    ((hS_hs.comp_right _).comp_left _).comp_left _
  have hT_lt : T.nuclearENorm < ∞ := hS_hs.nuclearENorm_comp_lt_top hT_hs2
  have hassoc : ContinuousLinearMap.adjoint (displacedThermalPurification k N α) ∘L
      displacedThermalPurification k N β = W (c • α) ∘L T := by
    rw [hadj_eq]
    refine ContinuousLinearMap.ext fun ψ ↦ ?_; simp [displacedThermalPurification, T, c, S_half, W]
  let K : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin k)) :=
    S_half ∘L W δ ∘L S_half ∘L W (-(c • δ))
  have hTU_eq : T ∘L W (c • α) =
      Complex.exp (-Complex.I * ((⟪-α, β⟫_ℂ).im : ℂ) +
        (-Complex.I * ((⟪-(c • β), c • α⟫_ℂ).im : ℂ))) • K := by
    refine ContinuousLinearMap.ext fun ψ ↦ ?_
    change S_half (weylOp (-α) (weylOp β (S_half (weylOp (-(c • β)) (weylOp (c • α) ψ))))) =
      Complex.exp (-Complex.I * ((⟪-α, β⟫_ℂ).im : ℂ) +
        (-Complex.I * ((⟪-(c • β), c • α⟫_ℂ).im : ℂ))) •
        S_half (weylOp δ (S_half (weylOp (-(c • δ)) ψ)))
    rw [weylOp_comp_apply, map_smul, weylOp_comp_apply, map_smul, map_smul, map_smul, smul_smul,
      ← Complex.exp_add]
    have h1 : -α + β = δ := by dsimp [δ]; abel
    have h2 : -(c • β) + c • α = -(c • δ) := by dsimp [δ]; rw [smul_sub]; abel
    rw [h1, h2]
  have hK_lt : K.nuclearENorm < ∞ := by
    have hK_hs2 : (W δ ∘L S_half ∘L W (-(c • δ))).IsHilbertSchmidt :=
      (hS_hs.comp_right _).comp_left _
    exact hS_hs.nuclearENorm_comp_lt_top hK_hs2
  have hK_tc : K ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (SymFock (EuclideanSpace ℂ (Fin k)))
        (SymFock (EuclideanSpace ℂ (Fin k)))).finiteSubmodule := by
    rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
    exact hK_lt
  rw [hassoc, operatorTrace_comp_comm hT_lt _, hTU_eq, operatorTrace_smul, norm_mul]
  have hexp_norm : ‖Complex.exp (-Complex.I * ((⟪-α, β⟫_ℂ).im : ℂ) +
      (-Complex.I * ((⟪-(c • β), c • α⟫_ℂ).im : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [hexp_norm, one_mul, ← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hK_tc
    (fockOccupationBasis k)]
  let q : ℝ := Real.sqrt (N / (N + 1))
  have hq_nonneg : 0 ≤ q := Real.sqrt_nonneg _
  have hq_sq : q ^ 2 = N / (N + 1) := Real.sq_sqrt (by positivity)
  have hq_lt1 : q < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by positivity) ((div_lt_one (by positivity)).mpr (by linarith))
  have hq_norm : ‖(q : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hq_nonneg]
    exact hq_lt1.le
  let Tj : Fin k → (SymFock (EuclideanSpace ℂ (Fin 1)) →L[ℂ] SymFock (EuclideanSpace ℂ (Fin 1))) :=
    fun j ↦
      singleContraction (q : ℂ) hq_norm ∘L W₁ (δ.ofLp j) ∘L
        singleContraction (q : ℂ) hq_norm ∘L W₁ ((-c : ℂ) * δ.ofLp j)
  have hker : ∀ s t : Fin k → ℝ,
      ⟪expVec (realModeVec k s), K (expVec (realModeVec k t))⟫_ℂ =
        ∏ j : Fin k,
          (((1 / (N + 1) : ℝ) : ℂ) *
            ⟪expVec (singleModeVec (s j : ℂ)), Tj j (expVec (singleModeVec (t j : ℂ)))⟫_ℂ) := by
    intro s t
    let x : EuclideanSpace ℂ (Fin k) := realModeVec k t
    let y : EuclideanSpace ℂ (Fin k) := (q : ℂ) • (x - c • δ) + δ
    have h1 : W (-(c • δ)) (expVec x) =
        Complex.exp (-((‖-(c • δ)‖ ^ 2 : ℝ) : ℂ) / 2 - ⟪-(c • δ), x⟫_ℂ) •
          expVec (x - c • δ) := by
      have hadd : x + -(c • δ) = x - c • δ := by abel
      change (weylOp (-(c • δ))) (expVec x) = _
      rw [weylOp_expVec, hadd]
      congr 2; ring
    have h2 : S_half (expVec (x - c • δ)) =
        ((Real.sqrt (1 / (N + 1)) ^ k : ℝ) : ℂ) • expVec ((q : ℂ) • (x - c • δ)) :=
      thermalState_posSqrt_expVec k hN (x - c • δ)
    have h3 : W δ (expVec ((q : ℂ) • (x - c • δ))) =
        Complex.exp (-((‖δ‖ ^ 2 : ℝ) : ℂ) / 2 - ⟪δ, (q : ℂ) • (x - c • δ)⟫_ℂ) • expVec y := by
      change (weylOp δ) (expVec ((q : ℂ) • (x - c • δ))) = _
      dsimp only [y]
      rw [weylOp_expVec]
      congr 2; ring
    have h4 : S_half (expVec y) =
        ((Real.sqrt (1 / (N + 1)) ^ k : ℝ) : ℂ) • expVec ((q : ℂ) • y) :=
      thermalState_posSqrt_expVec k hN y
    have hK_x : K (expVec x) =
        (((1 / (N + 1) ^ k : ℝ) : ℂ) *
          Complex.exp (-((‖-(c • δ)‖ ^ 2 : ℝ) : ℂ) / 2 - ⟪-(c • δ), x⟫_ℂ -
            ((‖δ‖ ^ 2 : ℝ) : ℂ) / 2 - ⟪δ, (q : ℂ) • (x - c • δ)⟫_ℂ)) •
          expVec ((q : ℂ) • y) := by
      dsimp only [K]
      rw [comp_apply, comp_apply, comp_apply, h1, map_smul, h2, smul_smul, map_smul, h3,
        smul_smul, map_smul, h4, smul_smul]
      congr 1
      have hsq_k : ((Real.sqrt (1 / (N + 1)) ^ k : ℝ) : ℂ) *
          ((Real.sqrt (1 / (N + 1)) ^ k : ℝ) : ℂ) = ((1 / (N + 1) ^ k : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← mul_pow, Real.mul_self_sqrt (by positivity), one_div_pow]
      calc Complex.exp (-((‖-(c • δ)‖ ^ 2 : ℝ) : ℂ) / 2 - ⟪-(c • δ), x⟫_ℂ) *
            ((Real.sqrt (1 / (N + 1)) ^ k : ℝ) : ℂ) *
            Complex.exp (-((‖δ‖ ^ 2 : ℝ) : ℂ) / 2 - ⟪δ, (q : ℂ) • (x - c • δ)⟫_ℂ) *
            ((Real.sqrt (1 / (N + 1)) ^ k : ℝ) : ℂ)
          = (((Real.sqrt (1 / (N + 1)) ^ k : ℝ) : ℂ) *
              ((Real.sqrt (1 / (N + 1)) ^ k : ℝ) : ℂ)) *
              (Complex.exp (-((‖-(c • δ)‖ ^ 2 : ℝ) : ℂ) / 2 - ⟪-(c • δ), x⟫_ℂ) *
                Complex.exp (-((‖δ‖ ^ 2 : ℝ) : ℂ) / 2 - ⟪δ, (q : ℂ) • (x - c • δ)⟫_ℂ)) := by ring
        _ = ((1 / (N + 1) ^ k : ℝ) : ℂ) *
              Complex.exp (-((‖-(c • δ)‖ ^ 2 : ℝ) : ℂ) / 2 - ⟪-(c • δ), x⟫_ℂ -
                ((‖δ‖ ^ 2 : ℝ) : ℂ) / 2 - ⟪δ, (q : ℂ) • (x - c • δ)⟫_ℂ) := by
            rw [hsq_k, ← Complex.exp_add]
            congr 2
            ring
    rw [hK_x, inner_smul_right, inner_expVec, mul_assoc, ← Complex.exp_add]
    have hrhs_j : ∀ j : Fin k,
        ((1 / (N + 1) : ℝ) : ℂ) *
          ⟪expVec (singleModeVec (s j : ℂ)), Tj j (expVec (singleModeVec (t j : ℂ)))⟫_ℂ =
        ((1 / (N + 1) : ℝ) : ℂ) *
          Complex.exp
            ((-((‖δ.ofLp j‖ ^ 2 : ℝ) : ℂ) / 2 -
                ((‖(-c : ℂ) * δ.ofLp j‖ ^ 2 : ℝ) : ℂ) / 2 -
                (q : ℂ) * star (δ.ofLp j) * ((-c : ℂ) * δ.ofLp j)) +
              ((q : ℂ) * ((q : ℂ) * ((-c : ℂ) * δ.ofLp j) + δ.ofLp j)) * (s j : ℂ) +
              (-(star ((-c : ℂ) * δ.ofLp j) + (q : ℂ) * star (δ.ofLp j))) * (t j : ℂ) +
              ((q : ℂ) * (q : ℂ)) * (s j : ℂ) * (t j : ℂ)) := by
      intro j
      dsimp only [Tj, W₁]
      rw [comp_apply, comp_apply, comp_apply]
      change ((1 / (N + 1) : ℝ) : ℂ) *
          ⟪expVec (singleModeVec (s j : ℂ)),
            (singleContraction (q : ℂ) hq_norm)
              ((weylOp (singleModeVec (δ.ofLp j)))
                ((singleContraction (q : ℂ) hq_norm)
                  ((weylOp (singleModeVec ((-c : ℂ) * δ.ofLp j)))
                    (expVec (singleModeVec (t j : ℂ))))))⟫_ℂ = _
      rw [inner_expVec_singleContraction_weyl_kernel (q : ℂ) (q : ℂ) hq_norm hq_norm
        (δ.ofLp j) ((-c : ℂ) * δ.ofLp j) (s j) (t j)]
    simp_rw [hrhs_j, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Complex.exp_sum]
    have hpow : (((1 / (N + 1) : ℝ) : ℂ) ^ k) = ((1 / (N + 1) ^ k : ℝ) : ℂ) := by
      push_cast; ring
    rw [hpow]
    congr 2
    have hnorm1 : ((‖δ‖ ^ 2 : ℝ) : ℂ) = ∑ j : Fin k, ((‖δ.ofLp j‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    have hnorm2 : ((‖-(c • δ)‖ ^ 2 : ℝ) : ℂ) =
        ∑ j : Fin k, ((‖(-c : ℂ) * δ.ofLp j‖ ^ 2 : ℝ) : ℂ) := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, EuclideanSpace.norm_sq_eq,
        Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hip1 : ⟪-(c • δ), x⟫_ℂ = ∑ j : Fin k, (-((c : ℂ) * star (δ.ofLp j))) * (t j : ℂ) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [x, RCLike.inner_apply]
      ring
    have hip2 : ⟪δ, (q : ℂ) • (x - c • δ)⟫_ℂ =
        ∑ j : Fin k, (q : ℂ) * star (δ.ofLp j) * ((t j : ℂ) - (c : ℂ) * δ.ofLp j) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [x, RCLike.inner_apply]
      ring
    have hip3 : ⟪realModeVec k s, (q : ℂ) • y⟫_ℂ =
        ∑ j : Fin k, (s j : ℂ) *
          ((q : ℂ) * ((q : ℂ) * ((t j : ℂ) - (c : ℂ) * δ.ofLp j) + δ.ofLp j)) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [y, x, RCLike.inner_apply]
      ring
    rw [hnorm1, hnorm2, hip1, hip2, hip3]
    simp only [Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Complex.star_def, map_mul, map_neg, Complex.conj_ofReal]
    ring
  let S : Fin k → ℂ := fun j ↦
    ((Real.exp (-‖δ.ofLp j‖ ^ 2 / (2 * (2 * N + 1))) : ℝ) : ℂ)
  have hN1_pos : 0 < N + 1 := by linarith
  have hN1_ne : N + 1 ≠ 0 := hN1_pos.ne'
  have h2N1_pos : 0 < 2 * N + 1 := by linarith
  have h2N1_ne : 2 * N + 1 ≠ 0 := h2N1_pos.ne'
  have hq_s_lt : ‖((q : ℂ) * (q : ℂ))‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq_nonneg, ← sq, hq_sq]
    exact (div_lt_one hN1_pos).mpr (by linarith)
  have hf_single : ∀ j : Fin k,
      Summable (fun m : ℕ ↦ ‖⟪singleModeKet m,
          (((1 / (N + 1) : ℝ) : ℂ) • Tj j) (singleModeKet m)⟫_ℂ‖) ∧
        HasSum (fun m : ℕ ↦ ⟪singleModeKet m,
          (((1 / (N + 1) : ℝ) : ℂ) • Tj j) (singleModeKet m)⟫_ℂ) (S j) := by
    intro j
    let γ : ℂ := δ.ofLp j
    let A_j : ℂ := -((‖γ‖ ^ 2 : ℝ) : ℂ) / 2 -
      ((‖(-c : ℂ) * γ‖ ^ 2 : ℝ) : ℂ) / 2 - (q : ℂ) * star γ * ((-c : ℂ) * γ)
    let x_j : ℂ := ((q : ℂ) * ((q : ℂ) * ((-c : ℂ) * γ) + γ)) *
      (-(star ((-c : ℂ) * γ) + (q : ℂ) * star γ))
    have hker_j := hasSum_inner_singleModeKet_kernel (q : ℂ) (q : ℂ) hq_norm hq_norm
      hq_s_lt γ ((-c : ℂ) * γ)
    have hnorm_j : Summable (fun m : ℕ ↦
        ‖⟪singleModeKet m, (((1 / (N + 1) : ℝ) : ℂ) • Tj j) (singleModeKet m)⟫_ℂ‖) := by
      refine (hker_j.1.mul_left ‖((1 / (N + 1) : ℝ) : ℂ)‖).congr fun m ↦ ?_
      rw [smul_apply, inner_smul_right, norm_mul]
      rfl
    refine ⟨hnorm_j, ?_⟩
    suffices hlim : ((1 / (N + 1) : ℝ) : ℂ) *
        (Complex.exp A_j * ((1 - (q : ℂ) * (q : ℂ))⁻¹ *
          Complex.exp (x_j / (1 - (q : ℂ) * (q : ℂ))))) = S j by
      rw [← hlim]
      refine (hker_j.2.mul_left ((1 / (N + 1) : ℝ) : ℂ)).congr_fun fun m ↦ ?_
      rw [smul_apply, inner_smul_right]
      rfl
    have h1q_c : 1 - (q : ℂ) * (q : ℂ) = ((1 / (N + 1) : ℝ) : ℂ) := by
      have hr : 1 - q ^ 2 = 1 / (N + 1) := by
        rw [hq_sq]; field_simp [hN1_ne]; ring
      calc 1 - (q : ℂ) * (q : ℂ) = ((1 - q ^ 2 : ℝ) : ℂ) := by push_cast; ring
        _ = ((1 / (N + 1) : ℝ) : ℂ) := by rw [hr]
    have hpref : (((1 / (N + 1) : ℝ) : ℂ) * Complex.exp A_j) * (1 - (q : ℂ) * (q : ℂ))⁻¹ =
        Complex.exp A_j := by
      rw [h1q_c, mul_comm ((1 / (N + 1) : ℝ) : ℂ), mul_assoc, mul_inv_cancel₀
        (by exact_mod_cast (one_div_ne_zero hN1_ne)), mul_one]
    have hgrp : ((1 / (N + 1) : ℝ) : ℂ) *
        (Complex.exp A_j * ((1 - (q : ℂ) * (q : ℂ))⁻¹ *
          Complex.exp (x_j / (1 - (q : ℂ) * (q : ℂ))))) =
        ((((1 / (N + 1) : ℝ) : ℂ) * Complex.exp A_j) * (1 - (q : ℂ) * (q : ℂ))⁻¹) *
          Complex.exp (x_j / (1 - (q : ℂ) * (q : ℂ))) := by ring
    rw [hgrp, hpref, ← Complex.exp_add]
    dsimp only [S]
    rw [Complex.ofReal_exp]
    congr 1
    have hnorm_c : ‖(-c : ℂ) * γ‖ ^ 2 = c ^ 2 * ‖γ‖ ^ 2 := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hgamma_star : γ * star γ = ((‖γ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hstar_mul : star γ * γ = ((‖γ‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, hgamma_star]
    have hA_real : A_j =
        (((-(1 + c ^ 2 - 2 * q * c) / 2) * ‖γ‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [A_j]
      rw [hnorm_c]
      have hterm : (q : ℂ) * star γ * ((-c : ℂ) * γ) =
          ((-q * c * ‖γ‖ ^ 2 : ℝ) : ℂ) := by
        calc (q : ℂ) * star γ * ((-c : ℂ) * γ)
            = ((q : ℂ) * (-c : ℂ)) * (star γ * γ) := by ring
          _ = ((-q * c * ‖γ‖ ^ 2 : ℝ) : ℂ) := by rw [hstar_mul]; push_cast; ring
      rw [hterm]
      push_cast
      ring
    have hx_real : x_j =
        ((q * (1 - q * c) * (c - q) * ‖γ‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [x_j]
      rw [star_mul, star_neg, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
      calc ((q : ℂ) * ((q : ℂ) * (-(c : ℂ) * γ) + γ)) *
            (-(star γ * -(c : ℂ) + (q : ℂ) * star γ))
          = ((q : ℂ) * (1 - (q : ℂ) * (c : ℂ)) * ((c : ℂ) - (q : ℂ))) * (γ * star γ) := by ring
        _ = ((q * (1 - q * c) * (c - q) * ‖γ‖ ^ 2 : ℝ) : ℂ) := by
            rw [hgamma_star]; push_cast; ring
    have h1q_r : 1 - (q : ℂ) * (q : ℂ) = ((1 - q ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hA_real, hx_real, h1q_r, ← Complex.ofReal_div, ← Complex.ofReal_add]
    congr 1
    have h1q_ne : 1 - q ^ 2 ≠ 0 := by
      rw [hq_sq]
      have : 1 - N / (N + 1) = 1 / (N + 1) := by field_simp [hN1_ne]; ring
      rw [this]
      exact one_div_ne_zero hN1_ne
    have hqc : q * c = 2 * N / (2 * N + 1) := by
      dsimp only [q, c, purificationShiftCoeff]
      have hsqrt_mul : Real.sqrt (N / (N + 1)) * Real.sqrt (N * (N + 1)) = N := by
        rw [← Real.sqrt_mul (by positivity),
          show N / (N + 1) * (N * (N + 1)) = N ^ 2 by field_simp [hN1_ne],
          Real.sqrt_sq hN]
      calc Real.sqrt (N / (N + 1)) * (2 * Real.sqrt (N * (N + 1)) / (2 * N + 1))
          = 2 * (Real.sqrt (N / (N + 1)) * Real.sqrt (N * (N + 1))) / (2 * N + 1) := by ring
        _ = 2 * N / (2 * N + 1) := by rw [hsqrt_mul]
    have hc_sq : c ^ 2 = 4 * N * (N + 1) / (2 * N + 1) ^ 2 := by
      dsimp only [c, purificationShiftCoeff]
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    have hcoeff : -(1 + c ^ 2 - 2 * q * c) / 2 + q * (1 - q * c) * (c - q) / (1 - q ^ 2) =
        -1 / (2 * (2 * N + 1)) := by
      have hid1 : -(1 + c ^ 2 - 2 * q * c) / 2 + q * (1 - q * c) * (c - q) / (1 - q ^ 2) =
          -((1 + q ^ 2) * (1 + c ^ 2) - 4 * (q * c)) / (2 * (1 - q ^ 2)) := by
        field_simp [h1q_ne]
        ring
      rw [hid1, hq_sq, hc_sq, hqc]
      field_simp [hN1_ne, h2N1_ne]
      ring
    calc (-(1 + c ^ 2 - 2 * q * c) / 2) * ‖γ‖ ^ 2 +
          q * (1 - q * c) * (c - q) * ‖γ‖ ^ 2 / (1 - q ^ 2)
        = (-(1 + c ^ 2 - 2 * q * c) / 2 + q * (1 - q * c) * (c - q) / (1 - q ^ 2)) *
            ‖γ‖ ^ 2 := by ring
      _ = (-1 / (2 * (2 * N + 1))) * ‖γ‖ ^ 2 := by rw [hcoeff]
      _ = -‖γ‖ ^ 2 / (2 * (2 * N + 1)) := by ring
  have hprod_has := (hasSum_fockOccupationBasis_prod_of_expVec k K
    (fun j ↦ ((1 / (N + 1) : ℝ) : ℂ) • Tj j)
    (fun s t ↦ by
      rw [hker s t]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [smul_apply, inner_smul_right])
    S (fun j ↦ (hf_single j).1) (fun j ↦ (hf_single j).2)).2
  rw [hprod_has.tsum_eq]
  have hprod_S : (∏ j : Fin k, S j) =
      ((Real.exp (-‖δ‖ ^ 2 / (2 * (2 * N + 1))) : ℝ) : ℂ) := by
    have hreal : (∏ j : Fin k, Real.exp (-‖δ.ofLp j‖ ^ 2 / (2 * (2 * N + 1)))) =
        Real.exp (-‖δ‖ ^ 2 / (2 * (2 * N + 1))) := by
      rw [← Real.exp_sum]
      congr 1
      rw [EuclideanSpace.norm_sq_eq, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [← hreal, Complex.ofReal_prod]
  rw [hprod_S, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_nat_mul]
  congr 1
  have hnorm_symm : ‖δ‖ = ‖α - β‖ := norm_sub_rev β α
  rw [hnorm_symm]
  push_cast
  field_simp [h2N1_ne]

/-- **Displaced thermal purification fidelity lower bound**: for $N \ge 0$ and
$\alpha, \beta \in \mathbb{C}^k$,
$\exp\bigl(-\frac{\|\alpha - \beta\|^2}{2N + 1}\bigr)
\le F_{\mathrm{sq}}\bigl(S_N^k(\alpha), S_N^k(\beta)\bigr)$. -/
theorem exp_le_squaredQuantumFidelity_displacedThermalState
    (k : ℕ) {N : ℝ} (hN : 0 ≤ N) (α β : EuclideanSpace ℂ (Fin k)) :
    Real.exp (-‖α - β‖ ^ 2 / (2 * N + 1)) ≤
      squaredQuantumFidelity (displacedThermalState k N α) (displacedThermalState k N β) := by
  let X := displacedThermalPurification k N α
  let Y := displacedThermalPurification k N β
  let ρ := displacedThermalState k N α
  let σ := displacedThermalState k N β
  have hρ : IsDensityOperator ρ := isDensityOperator_displacedThermalState k N α
  have hσ : IsDensityOperator σ := isDensityOperator_displacedThermalState k N β
  have hXρ : X ∘L ContinuousLinearMap.adjoint X = ρ :=
    displacedThermalPurification_comp_adjoint k N α
  have hYσ : Y ∘L ContinuousLinearMap.adjoint Y = σ :=
    displacedThermalPurification_comp_adjoint k N β
  let z : ℂ := (ContinuousLinearMap.adjoint X ∘L Y).operatorTrace
  have hnorm_le : ‖z‖ ≤ quantumFidelity ρ σ := by
    by_cases hz : z = 0
    · rw [hz, norm_zero]
      exact (abs_nonneg _).trans
        (abs_re_operatorTrace_adjoint_comp_le_quantumFidelity hρ hσ hXρ hYσ)
    · let u : ℂ := star z / (‖z‖ : ℂ)
      let Y' : SymFock (EuclideanSpace ℂ (Fin k)) →L[ℂ]
          SymFock (EuclideanSpace ℂ (Fin k)) := u • Y
      have hu_norm : u * star u = 1 := by
        dsimp only [u]
        rw [star_div₀, star_star, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm,
          mul_comm ((starRingEnd ℂ) z), Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow, sq]
        exact div_self (mul_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
          (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)))
      have hY'σ : Y' ∘L ContinuousLinearMap.adjoint Y' = σ := by
        have hadj_smul : ContinuousLinearMap.adjoint Y' = star u • ContinuousLinearMap.adjoint Y :=
          map_smulₛₗ ContinuousLinearMap.adjoint u Y
        rw [hadj_smul]
        have hcomp_smul : (u • Y) ∘L (star u • ContinuousLinearMap.adjoint Y) =
            (u * star u) • (Y ∘L ContinuousLinearMap.adjoint Y) := by
          refine ContinuousLinearMap.ext fun ψ ↦ ?_
          simp only [comp_apply, smul_apply, map_smul, smul_smul]
          rw [mul_comm]
        rw [hcomp_smul, hu_norm, one_smul, hYσ]
      have htr_eq : (ContinuousLinearMap.adjoint X ∘L Y').operatorTrace = ((‖z‖ : ℝ) : ℂ) := by
        have hcomp_smul : ContinuousLinearMap.adjoint X ∘L (u • Y) =
            u • (ContinuousLinearMap.adjoint X ∘L Y) := by
          refine ContinuousLinearMap.ext fun ψ ↦ ?_
          simp
        rw [hcomp_smul, operatorTrace_smul]
        change u * z = ((‖z‖ : ℝ) : ℂ)
        dsimp only [u]
        rw [div_mul_eq_mul_div, mul_comm (star z), Complex.star_def, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq,
          mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]
      have hbound := abs_re_operatorTrace_adjoint_comp_le_quantumFidelity hρ hσ hXρ hY'σ
      rw [htr_eq, RCLike.re_to_complex, Complex.ofReal_re, abs_of_nonneg (norm_nonneg z)] at hbound
      exact hbound
  rw [← norm_sq_operatorTrace_adjoint_displacedThermalPurification_comp k hN α β,
    squaredQuantumFidelity_def]
  exact pow_le_pow_left₀ (norm_nonneg z) hnorm_le 2

/-- Concrete non-vacuity witnesses on $\Gamma_{\mathrm{sym}}(\mathbb{C})$ at $N = 1$,
$\alpha = 0$, $\beta = e_0$, verifying both the Laguerre photon-number formula and strict
positivity of the displaced thermal fidelity bound. -/
theorem exists_displacedThermalState_witnesses :
    ∃ (α β : EuclideanSpace ℂ (Fin 1)),
      photonNumberProb 1 1 β (fun _ ↦ 1) = (3 / 8) * Real.exp (-1 / 2) ∧
      Real.exp (-1 / 3) ≤
        squaredQuantumFidelity (displacedThermalState 1 1 α) (displacedThermalState 1 1 β) ∧
      0 < squaredQuantumFidelity (displacedThermalState 1 1 α) (displacedThermalState 1 1 β) := by
  let α : EuclideanSpace ℂ (Fin 1) := 0
  let β : EuclideanSpace ℂ (Fin 1) := singleModeVec 1
  refine ⟨α, β, ?_, ?_, ?_⟩
  · rw [photonNumberProb_single_laguerre (by norm_num : (0 : ℝ) < 1) 1 1]
    have hnorm : ‖(1 : ℂ)‖ ^ 2 = 1 := by simp
    have harg : -(‖(1 : ℂ)‖ ^ 2 / ((1 : ℝ) * (1 + 1))) = -1 / 2 := by
      rw [hnorm]; norm_num
    rw [harg, PaperLib.Polynomial.aeval_laguerre_one, thermalWeight_def]
    simp only [not_le.mpr (by norm_num : (0 : ℝ) < 1), ↓reduceIte, hnorm]
    calc (1 / (1 + 1 : ℝ)) * (1 / (1 + 1)) ^ 1 * Real.exp (-1 / (1 + 1)) * (1 - -1 / 2)
        = ((1 / (1 + 1 : ℝ)) * (1 / (1 + 1)) ^ 1 * (1 - -1 / 2)) * Real.exp (-1 / (1 + 1)) := by
            ring
      _ = (3 / 8) * Real.exp (-1 / 2) := by norm_num
  · have hbound := exp_le_squaredQuantumFidelity_displacedThermalState 1
      (by norm_num : (0 : ℝ) ≤ 1) α β
    have hnorm : ‖α - β‖ ^ 2 = 1 := by
      dsimp only [α, β]
      rw [zero_sub, norm_neg, norm_sq_singleModeVec]
      simp
    rw [hnorm] at hbound
    simpa only [show (2 : ℝ) * 1 + 1 = 3 by norm_num] using hbound
  · have hbound := exp_le_squaredQuantumFidelity_displacedThermalState 1
      (by norm_num : (0 : ℝ) ≤ 1) α β
    exact (Real.exp_pos _).trans_le hbound

end PurificationFidelity

end SymmetricFock

end
