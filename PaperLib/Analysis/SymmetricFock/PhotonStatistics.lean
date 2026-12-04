/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SymmetricFock.WeylKernel
public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.FieldSimp

/-!
# Photon-Number Distributions, Laguerre Formulas, and Moment Generating Functions

Photon-number distributions, Laguerre polynomial representations, and moment generating functions
for $k$-mode displaced thermal states $S_N^k(\alpha)$ on $\Gamma_{\mathrm{sym}}(\mathbb{C}^k)$:

1. **Photon-number distribution and product factorization**:
   $p_N^k(n \mid \alpha) = \mathrm{Re}\,\langle |n\rangle, S_N^k(\alpha)|n\rangle \rangle$
   and mode-wise factorization $p_N^k(n \mid \alpha) = \prod_{j=0}^{k-1} p_N^1(n_j \mid \alpha_j)$,
   together with the explicit binomial-sum formula on a single mode.
2. **Laguerre polynomial representation**:
   $p_N^1(m \mid \gamma) = w_N(m) e^{-|\gamma|^2 / (N + 1)} L_m(-|\gamma|^2 / (N(N + 1)))$
   for $N > 0$.
3. **Moment generating functions**: single-mode and $k$-mode generating functions
   $\sum_{n \in \mathbb{N}^k} p_N^k(n \mid \alpha) z^{\sum_j n_j}
   = (N + 1 - N z)^{-k} \exp(-\|\alpha\|^2 (1 - z) / (N + 1 - N z))$ for $N |z| < N + 1$.

## Main declarations

- `SymmetricFock.photonNumberProb`, `SymmetricFock.photonNumberProb_def`,
  `SymmetricFock.photonNumberProb_nonneg`, `SymmetricFock.summable_photonNumberProb`,
  `SymmetricFock.tsum_photonNumberProb`, `SymmetricFock.photonNumberProb_zero_disp`:
  multi-mode photon-number distribution and basic probability properties.
- `SymmetricFock.photonNumberProb_single`, `SymmetricFock.photonNumberProb_eq_prod`,
  `SymmetricFock.photonNumberProb_single_laguerre`: single-mode binomial sum, multi-mode product
  factorization, and Laguerre polynomial representation.
- `SymmetricFock.hasSum_photonNumberProb_single_mul_pow`,
  `SymmetricFock.hasSum_photonNumberProb_mul_pow`: single-mode and multi-mode moment generating
  functions.
-/

@[expose] public section

open PaperLib.Polynomial

noncomputable section

open Complex Filter Set Submodule ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate ENNReal InnerProductSpace lp Topology

namespace SymmetricFock

open PaperLib.SymmetricFock

/-! ### 1. Photon-Number Distribution, Laguerre Formula, and Moment Generating Function -/

section PhotonStatistics

/-- Photon-number distribution $p_N^k(n \mid \alpha) \coloneqq \mathrm{Re}\,\langle |n\rangle,
S_N^k(\alpha) |n\rangle \rangle$ on `Fin k → ℕ`. -/
def photonNumberProb (k : ℕ) (N : ℝ) (α : EuclideanSpace ℂ (Fin k)) (n : Fin k → ℕ) : ℝ :=
  RCLike.re ⟪fockOccupationBasis k n, displacedThermalState k N α (fockOccupationBasis k n)⟫_ℂ

/-- Definitional unfolding of `SymmetricFock.photonNumberProb`. -/
theorem photonNumberProb_def (k : ℕ) (N : ℝ) (α : EuclideanSpace ℂ (Fin k)) (n : Fin k → ℕ) :
    photonNumberProb k N α n =
      RCLike.re ⟪fockOccupationBasis k n,
        displacedThermalState k N α (fockOccupationBasis k n)⟫_ℂ := rfl

/-- Nonnegativity of `SymmetricFock.photonNumberProb`. -/
theorem photonNumberProb_nonneg (k : ℕ) (N : ℝ) (α : EuclideanSpace ℂ (Fin k)) (n : Fin k → ℕ) :
    0 ≤ photonNumberProb k N α n := by
  rw [photonNumberProb_def]
  exact (isDensityOperator_displacedThermalState k N α).isPositive.re_inner_self_nonneg _

/-- Summability of `SymmetricFock.photonNumberProb k N α` over `Fin k → ℕ`. -/
theorem summable_photonNumberProb (k : ℕ) (N : ℝ) (α : EuclideanSpace ℂ (Fin k)) :
    Summable (photonNumberProb k N α) :=
  summable_re_inner_of_mem_traceClass
    (isDensityOperator_displacedThermalState k N α).mem_traceClass (fockOccupationBasis k)

/-- Total probability $\sum_{n \in \mathbb{N}^k} p_N^k(n \mid \alpha) = 1$. -/
theorem tsum_photonNumberProb (k : ℕ) (N : ℝ) (α : EuclideanSpace ℂ (Fin k)) :
    (∑' n : Fin k → ℕ, photonNumberProb k N α n) = 1 := by
  rw [← (isDensityOperator_displacedThermalState k N α).re_operatorTrace_eq_one,
    ← tsum_re_inner_eq_re_operatorTrace_of_mem_traceClass
      (isDensityOperator_displacedThermalState k N α).mem_traceClass (fockOccupationBasis k)]
  rfl

/-- At $\alpha = 0$, $p_N^k(n \mid 0) = \prod_{j=0}^{k-1} w_N(n_j)$. -/
theorem photonNumberProb_zero_disp (k : ℕ) (N : ℝ) (n : Fin k → ℕ) :
    photonNumberProb k N 0 n = multiThermalWeight k N n := by
  rw [photonNumberProb_def, displacedThermalState_def, neg_zero, weylOp_zero]
  simp [thermalState_apply_basis, inner_self_eq_norm_sq_to_K,
    (fockOccupationBasis k).orthonormal.1 n]

private lemma thermalState_expVec (k : ℕ) {N : ℝ} (hN : 0 ≤ N)
    (y : EuclideanSpace ℂ (Fin k)) :
    thermalState k N (expVec y) =
      ((1 / (N + 1) ^ k : ℝ) : ℂ) • expVec (((N / (N + 1) : ℝ) : ℂ) • y) := by
  apply (fockOccupationBasis k).repr.injective
  refine lp.ext (funext fun n ↦ ?_)
  rw [(fockOccupationBasis k).repr_apply_apply, (fockOccupationBasis k).repr_apply_apply,
    ← adjoint_inner_left]
  have hadj : ContinuousLinearMap.adjoint (thermalState k N) = thermalState k N :=
    (isDensityOperator_thermalState k N).isSelfAdjoint.adjoint_eq
  rw [hadj, thermalState_apply_basis, inner_smul_left, inner_smul_right,
    inner_fockOccupationBasis_expVec, inner_fockOccupationBasis_expVec,
    Complex.conj_ofReal, bargmannCoeff_def, bargmannCoeff_def, multiThermalWeight_def]
  have hprod : (∏ j : Fin k, ((thermalWeight N (n j) : ℝ) : ℂ) *
        (y.ofLp j ^ n j / (Real.sqrt ((n j).factorial : ℝ) : ℂ))) =
      ∏ j : Fin k, ((1 / (N + 1) : ℝ) : ℂ) *
        (((((N / (N + 1) : ℝ) : ℂ) • y).ofLp j) ^ n j /
          (Real.sqrt ((n j).factorial : ℝ) : ℂ)) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, thermalWeight_eq_of_nonneg hN]
    push_cast
    ring
  have hcast : ((∏ j : Fin k, thermalWeight N (n j) : ℝ) : ℂ) =
      ∏ j : Fin k, ((thermalWeight N (n j) : ℝ) : ℂ) := Complex.ofReal_prod _ _
  rw [hcast, ← Finset.prod_mul_distrib, hprod, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  push_cast
  ring

private lemma displacedThermalState_expVec (k : ℕ) {N : ℝ} (hN : 0 ≤ N)
    (α y : EuclideanSpace ℂ (Fin k)) :
    displacedThermalState k N α (expVec y) =
      (Complex.exp (-((‖α‖ ^ 2 : ℝ) : ℂ) + ⟪α, y⟫_ℂ -
          ((N / (N + 1) : ℝ) : ℂ) * ⟪α, y - α⟫_ℂ) *
        ((1 / (N + 1) ^ k : ℝ) : ℂ)) •
        expVec (((N / (N + 1) : ℝ) : ℂ) • (y - α) + α) := by
  rw [displacedThermalState_def]
  change weylOp α (thermalState k N (weylOp (-α) (expVec y))) = _
  rw [weylOp_expVec, map_smul, thermalState_expVec k hN, map_smul, map_smul, weylOp_expVec,
    smul_smul, smul_smul, ← sub_eq_add_neg y α]
  congr 1
  rw [norm_neg, inner_neg_left, inner_smul_right, mul_right_comm, ← Complex.exp_add]
  congr 2
  ring

private def singleModePhotonProb (N : ℝ) (γ : ℂ) (m : ℕ) : ℝ :=
  (1 / (N + 1)) * Real.exp (-‖γ‖ ^ 2 / (N + 1)) *
    ∑ r ∈ Finset.range (m + 1),
      (m.choose r : ℝ) * (‖γ‖ ^ 2 / (N + 1) ^ 2) ^ r / (r.factorial : ℝ) *
        (N / (N + 1)) ^ (m - r)

private lemma inner_singleModeKet_displacedThermalState_eq_ofReal (N : ℝ) (hN : 0 ≤ N)
    (γ : ℂ) (m : ℕ) :
    ⟪singleModeKet m, displacedThermalState 1 N (singleModeVec γ) (singleModeKet m)⟫_ℂ =
      ((singleModePhotonProb N γ m : ℝ) : ℂ) := by
  have hq_norm : ‖((N / (N + 1) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have h1_norm : ‖(1 : ℂ)‖ ≤ 1 := by simp
  have hop : displacedThermalState 1 N (singleModeVec γ) =
      ((1 / (N + 1) : ℝ) : ℂ) •
        (singleContraction 1 h1_norm ∘L
          (weylOp (singleModeVec γ) : SymFock _ →L[ℂ] SymFock _) ∘L
          singleContraction ((N / (N + 1) : ℝ) : ℂ) hq_norm ∘L
          (weylOp (singleModeVec (-γ)) : SymFock _ →L[ℂ] SymFock _)) := by
    refine clm_ext_fockBasis 1 fun n ↦ ?_
    rw [displacedThermalState_def, singleModeVec_neg]
    change weylOp (singleModeVec γ)
        (thermalState 1 N (weylOp (singleModeVec (-γ)) (fockOccupationBasis 1 n))) =
      ((1 / (N + 1) : ℝ) : ℂ) • singleContraction 1 h1_norm
        (weylOp (singleModeVec γ) (singleContraction ((N / (N + 1) : ℝ) : ℂ) hq_norm
          (weylOp (singleModeVec (-γ)) (fockOccupationBasis 1 n))))
    let φ := weylOp (singleModeVec (-γ)) (fockOccupationBasis 1 n)
    have hth : thermalState 1 N φ =
        ((1 / (N + 1) : ℝ) : ℂ) • singleContraction ((N / (N + 1) : ℝ) : ℂ) hq_norm φ := by
      have heq : thermalState 1 N =
          ((1 / (N + 1) : ℝ) : ℂ) • singleContraction ((N / (N + 1) : ℝ) : ℂ) hq_norm := by
        refine clm_ext_fockBasis 1 fun l ↦ ?_
        rw [thermalState_apply_basis, smul_apply, singleContraction_apply_basis,
          smul_smul, multiThermalWeight_def, Fin.prod_univ_one, thermalWeight_eq_of_nonneg hN]
        push_cast; rfl
      rw [heq]; rfl
    have hid : singleContraction 1 h1_norm = ContinuousLinearMap.id ℂ _ := by
      refine clm_ext_fockBasis 1 fun l ↦ ?_
      rw [singleContraction_apply_basis]
      simp
    change (weylOp (singleModeVec γ)) (thermalState 1 N φ) = _
    rw [hth, map_smul, hid, ContinuousLinearMap.id_apply]
  rw [hop, smul_apply, inner_smul_right, comp_apply, comp_apply, comp_apply]
  change ((1 / (N + 1) : ℝ) : ℂ) *
      ⟪singleModeKet m,
        singleContraction 1 h1_norm
          (weylOp (singleModeVec γ)
            (singleContraction ((N / (N + 1) : ℝ) : ℂ) hq_norm
              (weylOp (singleModeVec (-γ)) (singleModeKet m))))⟫_ℂ = _
  rw [inner_singleModeKet_kernel]
  have hne : N + 1 ≠ 0 := by linarith
  have hne_c : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast hne
  have hexp_eq : Complex.exp (-((‖γ‖ ^ 2 : ℝ) : ℂ) / 2 - ((‖-γ‖ ^ 2 : ℝ) : ℂ) / 2 -
      ((N / (N + 1) : ℝ) : ℂ) * star γ * (-γ)) =
      ((Real.exp (-‖γ‖ ^ 2 / (N + 1)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    rw [norm_neg]
    have hmul : star γ * γ = ((‖γ‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [mul_assoc, mul_neg, hmul]
    push_cast
    field_simp [hne_c]
    ring
  have hbc_eq : (1 : ℂ) * (((N / (N + 1) : ℝ) : ℂ) * (-γ) + γ) *
      (-(star (-γ) + ((N / (N + 1) : ℝ) : ℂ) * star γ)) =
      ((‖γ‖ ^ 2 / (N + 1) ^ 2 : ℝ) : ℂ) := by
    have h1 : (1 : ℂ) * (((N / (N + 1) : ℝ) : ℂ) * (-γ) + γ) =
        ((1 / (N + 1) : ℝ) : ℂ) * γ := by
      push_cast; field_simp [hne_c]; ring
    have h2 : -(star (-γ) + ((N / (N + 1) : ℝ) : ℂ) * star γ) =
        ((1 / (N + 1) : ℝ) : ℂ) * star γ := by
      rw [star_neg]; push_cast; field_simp [hne_c]; ring
    have hmul : γ * star γ = ((‖γ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1, h2]
    calc ((1 / (N + 1) : ℝ) : ℂ) * γ * (((1 / (N + 1) : ℝ) : ℂ) * star γ)
        = (((1 / (N + 1) : ℝ) : ℂ) * ((1 / (N + 1) : ℝ) : ℂ)) * (γ * star γ) := by ring
      _ = ((‖γ‖ ^ 2 / (N + 1) ^ 2 : ℝ) : ℂ) := by
          rw [hmul]; push_cast; field_simp [hne_c]
  rw [hexp_eq, hbc_eq, one_mul, ← mul_assoc]
  dsimp only [singleModePhotonProb]
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  push_cast
  rfl

/-- Single-mode photon-number probability formula for $N \ge 0$. -/
theorem photonNumberProb_single (N : ℝ) (hN : 0 ≤ N) (γ : ℂ) (m : ℕ) :
    photonNumberProb 1 N (singleModeVec γ) (fun _ ↦ m) =
      (1 / (N + 1)) * Real.exp (-‖γ‖ ^ 2 / (N + 1)) *
        ∑ r ∈ Finset.range (m + 1),
          (m.choose r : ℝ) * (‖γ‖ ^ 2 / (N + 1) ^ 2) ^ r / (r.factorial : ℝ) *
            (N / (N + 1)) ^ (m - r) := by
  rw [photonNumberProb_def]
  change RCLike.re ⟪singleModeKet m,
    displacedThermalState 1 N (singleModeVec γ) (singleModeKet m)⟫_ℂ = _
  rw [inner_singleModeKet_displacedThermalState_eq_ofReal N hN γ m, RCLike.re_to_complex,
    Complex.ofReal_re]
  rfl

/-- **Product factorization of the multi-mode photon-number distribution**:
$p_N^k(n \mid \alpha) = \prod_{j=0}^{k-1} p_N^1(n_j \mid \alpha_j)$. -/
theorem photonNumberProb_eq_prod (k : ℕ) {N : ℝ} (hN : 0 ≤ N)
    (α : EuclideanSpace ℂ (Fin k)) (n : Fin k → ℕ) :
    photonNumberProb k N α n =
      ∏ j : Fin k, photonNumberProb 1 N (singleModeVec (α.ofLp j)) (fun _ ↦ n j) := by
  have hker : ∀ s t : Fin k → ℝ,
      ⟪expVec (realModeVec k s),
          displacedThermalState k N α (expVec (realModeVec k t))⟫_ℂ =
        ∏ j : Fin k, ⟪expVec (singleModeVec (s j : ℂ)),
          displacedThermalState 1 N (singleModeVec (α.ofLp j))
            (expVec (singleModeVec (t j : ℂ)))⟫_ℂ := by
    intro s t
    rw [displacedThermalState_expVec k hN α (realModeVec k t), inner_smul_right, inner_expVec]
    have h1d : ∀ j : Fin k, ⟪expVec (singleModeVec (s j : ℂ)),
        displacedThermalState 1 N (singleModeVec (α.ofLp j))
          (expVec (singleModeVec (t j : ℂ)))⟫_ℂ =
        Complex.exp (-((‖α.ofLp j‖ ^ 2 : ℝ) : ℂ) +
            star (α.ofLp j) * (t j : ℂ) -
            ((N / (N + 1) : ℝ) : ℂ) * star (α.ofLp j) * ((t j : ℂ) - α.ofLp j) +
            (s j : ℂ) * (((N / (N + 1) : ℝ) : ℂ) * ((t j : ℂ) - α.ofLp j) + α.ofLp j)) *
          ((1 / (N + 1) : ℝ) : ℂ) := by
      intro j
      rw [displacedThermalState_expVec 1 hN (singleModeVec (α.ofLp j))
        (singleModeVec (t j : ℂ)), inner_smul_right, inner_expVec]
      rw [singleModeVec_sub, singleModeVec_smul, singleModeVec_add, norm_sq_singleModeVec,
        inner_singleModeVec, inner_singleModeVec, inner_singleModeVec, Complex.star_def,
        Complex.conj_ofReal, pow_one, mul_right_comm, ← Complex.exp_add]
      congr 2
      ring
    simp_rw [h1d, Finset.prod_mul_distrib, ← Complex.exp_sum, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    have hpow : (((1 / (N + 1) : ℝ) : ℂ) ^ k) = ((1 / (N + 1) ^ k : ℝ) : ℂ) := by
      push_cast; ring
    rw [hpow, mul_right_comm, ← Complex.exp_add]
    congr 2
    have hnorm : ((‖α‖ ^ 2 : ℝ) : ℂ) = ∑ j : Fin k, ((‖α.ofLp j‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    have hip1 : ⟪α, realModeVec k t⟫_ℂ = ∑ j : Fin k, star (α.ofLp j) * (t j : ℂ) := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [RCLike.inner_apply]; ring
    have hip2 : ⟪α, realModeVec k t - α⟫_ℂ =
        ∑ j : Fin k, star (α.ofLp j) * ((t j : ℂ) - α.ofLp j) := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [RCLike.inner_apply]; ring
    have hip3 : ⟪realModeVec k s, ((N / (N + 1) : ℝ) : ℂ) • (realModeVec k t - α) + α⟫_ℂ =
        ∑ j : Fin k, (s j : ℂ) *
          (((N / (N + 1) : ℝ) : ℂ) * ((t j : ℂ) - α.ofLp j) + α.ofLp j) := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [RCLike.inner_apply]; ring
    rw [hnorm, hip1, hip2, hip3, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hdiag := eq_prod_inner_fockOccupationBasis_of_expVec k
    (displacedThermalState k N α)
    (fun j ↦ displacedThermalState 1 N (singleModeVec (α.ofLp j))) hker n n
  rw [photonNumberProb_def, hdiag]
  have hprod_real : (∏ j : Fin k, ⟪singleModeKet (n j),
      displacedThermalState 1 N (singleModeVec (α.ofLp j)) (singleModeKet (n j))⟫_ℂ) =
      ((∏ j : Fin k, singleModePhotonProb N (α.ofLp j) (n j) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact inner_singleModeKet_displacedThermalState_eq_ofReal N hN (α.ofLp j) (n j)
  rw [hprod_real, RCLike.re_to_complex, Complex.ofReal_re]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [photonNumberProb_single N hN]
  rfl

/-- **Laguerre polynomial formula** for the single-mode displaced thermal photon-number
distribution ($N > 0$):
$p_N^1(m \mid \gamma) = w_N(m) \exp(-|\gamma|^2 / (N + 1)) L_m(-|\gamma|^2 / (N(N + 1)))$. -/
theorem photonNumberProb_single_laguerre {N : ℝ} (hN : 0 < N) (γ : ℂ) (m : ℕ) :
    photonNumberProb 1 N (singleModeVec γ) (fun _ ↦ m) =
      thermalWeight N m * Real.exp (-‖γ‖ ^ 2 / (N + 1)) *
        Polynomial.aeval (-(‖γ‖ ^ 2 / (N * (N + 1)))) (PaperLib.Polynomial.laguerre m) := by
  rw [photonNumberProb_single N hN.le γ m, thermalWeight_eq_of_nonneg hN.le]
  have hN_ne : N ≠ 0 := hN.ne'
  have hN1_ne : N + 1 ≠ 0 := by linarith
  have haeval : Polynomial.aeval (-(‖γ‖ ^ 2 / (N * (N + 1)))) (PaperLib.Polynomial.laguerre m) =
      ∑ r ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ r * (m.choose r : ℝ) / (r.factorial : ℝ)) *
          (-(‖γ‖ ^ 2 / (N * (N + 1)))) ^ r := by
    rw [PaperLib.Polynomial.laguerre_def, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    simp only [map_div₀, map_mul, map_pow, map_neg, map_one, map_natCast]
  rw [haeval]
  have hfront : (1 / (N + 1)) * (N / (N + 1)) ^ m * Real.exp (-‖γ‖ ^ 2 / (N + 1)) =
      (1 / (N + 1)) * Real.exp (-‖γ‖ ^ 2 / (N + 1)) * (N / (N + 1)) ^ m := by ring
  rw [hfront, mul_assoc ((1 / (N + 1)) * Real.exp (-‖γ‖ ^ 2 / (N + 1))),
    Finset.mul_sum (a := (N / (N + 1)) ^ m)]
  refine congrArg (((1 / (N + 1)) * Real.exp (-‖γ‖ ^ 2 / (N + 1))) * ·)
    (Finset.sum_congr rfl fun r hr ↦ ?_)
  have hle : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hpow_split : (N / (N + 1)) ^ m = (N / (N + 1)) ^ r * (N / (N + 1)) ^ (m - r) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  have hneg_pow : (-(‖γ‖ ^ 2 / (N * (N + 1)))) ^ r =
      (-1 : ℝ) ^ r * (‖γ‖ ^ 2 / (N * (N + 1))) ^ r := by
    rw [show -(‖γ‖ ^ 2 / (N * (N + 1))) = (-1 : ℝ) * (‖γ‖ ^ 2 / (N * (N + 1))) by ring, mul_pow]
  have hterm_eq : (N / (N + 1)) ^ r * (‖γ‖ ^ 2 / (N * (N + 1))) ^ r =
      (‖γ‖ ^ 2 / (N + 1) ^ 2) ^ r := by
    rw [← mul_pow]; congr 1; field_simp [hN_ne, hN1_ne]
  have hsign : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by rw [← mul_pow]; norm_num
  rw [hpow_split, hneg_pow, ← hterm_eq]
  have h1 : (N / (N + 1)) ^ r * (N / (N + 1)) ^ (m - r) *
      ((-1 : ℝ) ^ r * (m.choose r : ℝ) / (r.factorial : ℝ) *
        ((-1 : ℝ) ^ r * (‖γ‖ ^ 2 / (N * (N + 1))) ^ r)) =
      ((-1 : ℝ) ^ r * (-1 : ℝ) ^ r) *
        ((m.choose r : ℝ) * ((N / (N + 1)) ^ r * (‖γ‖ ^ 2 / (N * (N + 1))) ^ r) /
          (r.factorial : ℝ) * (N / (N + 1)) ^ (m - r)) := by ring
  rw [h1, hsign, one_mul]

/-- **Single-mode moment generating function** for $N \ge 0$ and $N |z| < N + 1$:
$\sum_{m=0}^\infty p_N^1(m \mid \gamma) z^m
= \frac{1}{N + 1 - N z} \exp\bigl(-|\gamma|^2 \frac{1 - z}{N + 1 - N z}\bigr)$. -/
theorem hasSum_photonNumberProb_single_mul_pow {N : ℝ} (hN : 0 ≤ N) (γ : ℂ)
    {z : ℝ} (hz : N * |z| < N + 1) :
    HasSum (fun m : ℕ ↦ photonNumberProb 1 N (singleModeVec γ) (fun _ ↦ m) * z ^ m)
      ((1 / (N + 1 - N * z)) * Real.exp (-‖γ‖ ^ 2 * (1 - z) / (N + 1 - N * z))) := by
  have hN1_pos : 0 < N + 1 := by linarith
  have hN1_ne : N + 1 ≠ 0 := hN1_pos.ne'
  have hdenom_pos : 0 < N + 1 - N * z := by
    have habs : N * z ≤ N * |z| := mul_le_mul_of_nonneg_left (le_abs_self z) hN
    linarith
  have hdenom_ne : N + 1 - N * z ≠ 0 := hdenom_pos.ne'
  let b₀ : ℝ := N / (N + 1) * z
  have hb₀_abs : |b₀| < 1 := by
    dsimp only [b₀]
    rw [abs_mul, abs_of_nonneg (by positivity), div_mul_eq_mul_div]
    exact (div_lt_one hN1_pos).mpr hz
  have hb₀_norm_lt : ‖(b₀ : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hb₀_abs
  have hb₀_norm_le : ‖(b₀ : ℂ)‖ ≤ 1 := hb₀_norm_lt.le
  have ha_norm_le : ‖(1 : ℂ)‖ ≤ 1 := by simp
  have hab_lt : ‖(1 : ℂ) * (b₀ : ℂ)‖ < 1 := by simpa only [one_mul] using hb₀_norm_lt
  have h1b_ne : 1 - b₀ ^ 2 ≠ 0 := by
    have hsq : b₀ ^ 2 < 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg b₀]
    linarith
  let x₀ : ℝ := ‖γ‖ ^ 2 / (N + 1) ^ 2 * z
  let g₁ : ℂ := (((x₀ + b₀) / (1 - b₀ ^ 2) : ℝ) : ℂ)
  let g₂ : ℂ := ((-(1 + b₀ * x₀) / (1 - b₀ ^ 2) : ℝ) : ℂ)
  have hker := (hasSum_inner_singleModeKet_kernel (1 : ℂ) (b₀ : ℂ) ha_norm_le hb₀_norm_le
    hab_lt g₁ g₂).2
  let A : ℂ := -((‖g₁‖ ^ 2 : ℝ) : ℂ) / 2 - ((‖g₂‖ ^ 2 : ℝ) : ℂ) / 2 -
    (b₀ : ℂ) * star g₁ * g₂
  have hB : (1 : ℂ) * ((b₀ : ℂ) * g₂ + g₁) = (x₀ : ℂ) := by
    dsimp only [g₁, g₂]
    have h1b_c : (1 : ℂ) - (b₀ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h1b_ne
    push_cast
    field_simp [h1b_c]
    ring
  have hC : -(star g₂ + (b₀ : ℂ) * star g₁) = 1 := by
    dsimp only [g₁, g₂]
    have h1b_c : (1 : ℂ) - (b₀ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h1b_ne
    simp only [Complex.star_def, Complex.conj_ofReal]
    push_cast
    field_simp [h1b_c]
    ring
  have hs : HasSum (fun m : ℕ ↦
      ∑ r ∈ Finset.range (m + 1),
        (m.choose r : ℂ) * (x₀ : ℂ) ^ r / (r.factorial : ℂ) * (b₀ : ℂ) ^ (m - r))
      ((1 - (b₀ : ℂ))⁻¹ * Complex.exp ((x₀ : ℂ) / (1 - (b₀ : ℂ)))) := by
    have hmul := hker.mul_left (Complex.exp A)⁻¹
    have hlim : (Complex.exp A)⁻¹ *
        (Complex.exp A * ((1 - (1 : ℂ) * (b₀ : ℂ))⁻¹ *
          Complex.exp (((1 : ℂ) * ((b₀ : ℂ) * g₂ + g₁) *
            (-(star g₂ + (b₀ : ℂ) * star g₁))) / (1 - (1 : ℂ) * (b₀ : ℂ))))) =
        (1 - (b₀ : ℂ))⁻¹ * Complex.exp ((x₀ : ℂ) / (1 - (b₀ : ℂ))) := by
      simp only [hB, hC, mul_one, one_mul]
      rw [← mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero A), one_mul]
    rw [hlim] at hmul
    refine hmul.congr_fun fun m ↦ ?_
    rw [inner_singleModeKet_kernel]
    simp only [hB, hC, mul_one, one_mul]
    symm
    change (Complex.exp A)⁻¹ * (Complex.exp A * _) = _
    rw [← mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero A), one_mul]
  have hmul := hs.mul_left (((1 / (N + 1)) * Real.exp (-‖γ‖ ^ 2 / (N + 1)) : ℝ) : ℂ)
  have hre := Complex.reCLM.hasSum hmul
  have hlim_c : (((1 / (N + 1)) * Real.exp (-‖γ‖ ^ 2 / (N + 1)) : ℝ) : ℂ) *
      ((1 - (b₀ : ℂ))⁻¹ * Complex.exp ((x₀ : ℂ) / (1 - (b₀ : ℂ)))) =
      (((1 / (N + 1 - N * z)) * Real.exp (-‖γ‖ ^ 2 * (1 - z) / (N + 1 - N * z)) : ℝ) : ℂ) := by
    have h1 : (1 - (b₀ : ℂ))⁻¹ = (((N + 1) / (N + 1 - N * z) : ℝ) : ℂ) := by
      have hr : (1 - b₀)⁻¹ = (N + 1) / (N + 1 - N * z) := by
        dsimp only [b₀]; field_simp [hN1_ne, hdenom_ne]
      exact_mod_cast hr
    have h2 : (x₀ : ℂ) / (1 - (b₀ : ℂ)) =
        ((‖γ‖ ^ 2 * z / ((N + 1) * (N + 1 - N * z)) : ℝ) : ℂ) := by
      have hr : x₀ / (1 - b₀) = ‖γ‖ ^ 2 * z / ((N + 1) * (N + 1 - N * z)) := by
        dsimp only [x₀, b₀]; field_simp [hN1_ne, hdenom_ne]
      exact_mod_cast hr
    have hregroup : (1 / (N + 1)) * Real.exp (-‖γ‖ ^ 2 / (N + 1)) *
        ((N + 1) / (N + 1 - N * z) * Real.exp (‖γ‖ ^ 2 * z / ((N + 1) * (N + 1 - N * z)))) =
        ((1 / (N + 1)) * ((N + 1) / (N + 1 - N * z))) *
          Real.exp (-‖γ‖ ^ 2 / (N + 1) + ‖γ‖ ^ 2 * z / ((N + 1) * (N + 1 - N * z))) := by
      rw [Real.exp_add]; ring
    rw [h1, h2, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hregroup]
    refine congrArg Complex.ofReal (congrArg₂ (· * ·) ?_ (congrArg Real.exp ?_))
    · field_simp [hN1_ne, hdenom_ne]
    · field_simp [hN1_ne, hdenom_ne]; ring
  have hlim_re : Complex.reCLM
      ((((1 / (N + 1)) * Real.exp (-‖γ‖ ^ 2 / (N + 1)) : ℝ) : ℂ) *
        ((1 - (b₀ : ℂ))⁻¹ * Complex.exp ((x₀ : ℂ) / (1 - (b₀ : ℂ))))) =
      (1 / (N + 1 - N * z)) * Real.exp (-‖γ‖ ^ 2 * (1 - z) / (N + 1 - N * z)) := by
    rw [hlim_c, Complex.reCLM_apply, Complex.ofReal_re]
  rw [← hlim_re]
  refine hre.congr_fun fun m ↦ ?_
  rw [Complex.reCLM_apply, photonNumberProb_single N hN γ m, mul_right_comm]
  have hterm_c : (((1 / (N + 1)) * Real.exp (-‖γ‖ ^ 2 / (N + 1)) : ℝ) : ℂ) *
      ∑ r ∈ Finset.range (m + 1),
        (m.choose r : ℂ) * (x₀ : ℂ) ^ r / (r.factorial : ℂ) * (b₀ : ℂ) ^ (m - r) =
      (((1 / (N + 1)) * Real.exp (-‖γ‖ ^ 2 / (N + 1)) * z ^ m *
        ∑ r ∈ Finset.range (m + 1),
          (m.choose r : ℝ) * (‖γ‖ ^ 2 / (N + 1) ^ 2) ^ r / (r.factorial : ℝ) *
            (N / (N + 1)) ^ (m - r) : ℝ) : ℂ) := by
    dsimp only [x₀, b₀]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hle : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hz_pow : (z : ℂ) ^ m = (z : ℂ) ^ r * (z : ℂ) ^ (m - r) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [mul_pow, mul_pow, hz_pow]
    ring
  rw [hterm_c, Complex.ofReal_re]

private def finFunSuccEquiv (k : ℕ) : (Fin (k + 1) → ℕ) ≃ ℕ × (Fin k → ℕ) where
  toFun n := (n 0, fun j ↦ n j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv n := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  right_inv p := by
    ext <;> simp

private lemma hasSum_prod_fintype_fin (k : ℕ) (f : Fin k → ℕ → ℂ) (S : Fin k → ℂ)
    (hnorm : ∀ j : Fin k, Summable (fun m : ℕ ↦ ‖f j m‖))
    (hhas : ∀ j : Fin k, HasSum (f j) (S j)) :
    Summable (fun n : Fin k → ℕ ↦ ‖∏ j : Fin k, f j (n j)‖) ∧
      HasSum (fun n : Fin k → ℕ ↦ ∏ j : Fin k, f j (n j)) (∏ j : Fin k, S j) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · exact (hasSum_single (f := fun n : Fin 0 → ℕ ↦ ‖∏ j : Fin 0, f j (n j)‖)
        (0 : Fin 0 → ℕ) fun n hn ↦ False.elim (hn (funext fun i ↦ Fin.elim0 i))).summable
    · have h1 : HasSum (fun n : Fin 0 → ℕ ↦ ∏ j : Fin 0, f j (n j))
          (∏ j : Fin 0, f j ((0 : Fin 0 → ℕ) j)) :=
        hasSum_single (0 : Fin 0 → ℕ) fun n hn ↦ False.elim (hn (funext fun i ↦ Fin.elim0 i))
      simpa only [Fin.prod_univ_zero] using h1
  | succ k ih =>
    rcases ih (fun j ↦ f j.succ) (fun j ↦ S j.succ) (fun j ↦ hnorm j.succ)
      (fun j ↦ hhas j.succ) with ⟨hnorm_tail, hhas_tail⟩
    have hprod_norm : Summable (fun p : ℕ × (Fin k → ℕ) ↦
        ‖f 0 p.1 * ∏ j : Fin k, f j.succ (p.2 j)‖) :=
      (summable_mul_of_summable_norm (hnorm 0) hnorm_tail).norm
    have hnorm_succ : Summable (fun n : Fin (k + 1) → ℕ ↦ ‖∏ j : Fin (k + 1), f j (n j)‖) := by
      rw [← (finFunSuccEquiv k).symm.summable_iff]
      refine hprod_norm.congr fun ⟨m, n'⟩ ↦ ?_
      change ‖f 0 m * ∏ j : Fin k, f j.succ (n' j)‖ =
        ‖∏ j : Fin (k + 1), f j (Fin.cons (α := fun _ ↦ ℕ) m n' j)‖
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    refine ⟨hnorm_succ, ?_⟩
    have htsum_eq : (∑' n : Fin (k + 1) → ℕ, ∏ j : Fin (k + 1), f j (n j)) =
        ∏ j : Fin (k + 1), S j := by
      rw [← (finFunSuccEquiv k).symm.tsum_eq]
      have hcongr : (fun p : ℕ × (Fin k → ℕ) ↦
          ∏ j : Fin (k + 1), f j ((finFunSuccEquiv k).symm p j)) =
          fun p : ℕ × (Fin k → ℕ) ↦ f 0 p.1 * ∏ j : Fin k, f j.succ (p.2 j) := by
        ext ⟨m, n'⟩
        change (∏ j : Fin (k + 1), f j (Fin.cons (α := fun _ ↦ ℕ) m n' j)) = _
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hcongr, ← tsum_mul_tsum_of_summable_norm (hnorm 0) hnorm_tail,
        (hhas 0).tsum_eq, hhas_tail.tsum_eq, Fin.prod_univ_succ]
    rw [← htsum_eq]
    exact (Summable.of_norm hnorm_succ).hasSum

/-- **Multi-mode moment generating function** for $N \ge 0$ and $N |z| < N + 1$:
$\sum_{n \in \mathbb{N}^k} p_N^k(n \mid \alpha) z^{\sum_j n_j}
= \frac{1}{(N + 1 - N z)^k} \exp\bigl(-\|\alpha\|^2 \frac{1 - z}{N + 1 - N z}\bigr)$. -/
theorem hasSum_photonNumberProb_mul_pow (k : ℕ) {N : ℝ} (hN : 0 ≤ N)
    (α : EuclideanSpace ℂ (Fin k)) {z : ℝ} (hz : N * |z| < N + 1) :
    HasSum (fun n : Fin k → ℕ ↦ photonNumberProb k N α n * z ^ (∑ j : Fin k, n j))
      ((1 / (N + 1 - N * z) ^ k) * Real.exp (-‖α‖ ^ 2 * (1 - z) / (N + 1 - N * z))) := by
  let f : Fin k → ℕ → ℂ := fun j m ↦
    ((photonNumberProb 1 N (singleModeVec (α.ofLp j)) (fun _ ↦ m) * z ^ m : ℝ) : ℂ)
  let S : Fin k → ℂ := fun j ↦
    (((1 / (N + 1 - N * z)) * Real.exp (-‖α.ofLp j‖ ^ 2 * (1 - z) / (N + 1 - N * z)) : ℝ) : ℂ)
  have hnorm : ∀ j : Fin k, Summable (fun m : ℕ ↦ ‖f j m‖) := by
    intro j
    have hz_abs : N * |(|z|)| < N + 1 := by rwa [abs_abs]
    have hs := (hasSum_photonNumberProb_single_mul_pow hN (α.ofLp j) hz_abs).summable
    refine hs.congr fun m ↦ ?_
    dsimp only [f]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (photonNumberProb_nonneg 1 N _ _), abs_pow]
  have hhas : ∀ j : Fin k, HasSum (f j) (S j) := fun j ↦ by
    have hs := hasSum_photonNumberProb_single_mul_pow hN (α.ofLp j) hz
    simpa only [f, S, Complex.ofRealCLM_apply] using Complex.ofRealCLM.hasSum hs
  have hprod := (hasSum_prod_fintype_fin k f S hnorm hhas).2
  have hre := Complex.reCLM.hasSum hprod
  have hprod_S : Complex.reCLM (∏ j : Fin k, S j) =
      (1 / (N + 1 - N * z) ^ k) * Real.exp (-‖α‖ ^ 2 * (1 - z) / (N + 1 - N * z)) := by
    have hreal : (∏ j : Fin k, ((1 / (N + 1 - N * z)) *
          Real.exp (-‖α.ofLp j‖ ^ 2 * (1 - z) / (N + 1 - N * z)))) =
        (1 / (N + 1 - N * z) ^ k) * Real.exp (-‖α‖ ^ 2 * (1 - z) / (N + 1 - N * z)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum, EuclideanSpace.norm_sq_eq]
      refine congrArg₂ (· * ·) (by ring) (congrArg Real.exp ?_)
      have hterm : ∀ j : Fin k, -‖α.ofLp j‖ ^ 2 * (1 - z) / (N + 1 - N * z) =
          ‖α.ofLp j‖ ^ 2 * (-(1 - z) / (N + 1 - N * z)) := fun j ↦ by ring
      simp_rw [hterm, ← Finset.sum_mul]
      ring
    have hcast : (∏ j : Fin k, S j) =
        (((1 / (N + 1 - N * z) ^ k) *
          Real.exp (-‖α‖ ^ 2 * (1 - z) / (N + 1 - N * z)) : ℝ) : ℂ) := by
      rw [← hreal, Complex.ofReal_prod]
    rw [hcast, Complex.reCLM_apply, Complex.ofReal_re]
  rw [← hprod_S]
  refine hre.congr_fun fun n ↦ ?_
  have hpow_sum : z ^ (∑ j : Fin k, n j) = ∏ j : Fin k, z ^ n j := by
    induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, pow_add, ih]
  rw [Complex.reCLM_apply, photonNumberProb_eq_prod k hN α n, hpow_sum, ← Finset.prod_mul_distrib]
  have hprod_c : (∏ j : Fin k, f j (n j)) =
      ((∏ j : Fin k, photonNumberProb 1 N (singleModeVec (α.ofLp j)) (fun _ ↦ n j) *
        z ^ n j : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
  rw [hprod_c, Complex.ofReal_re]

end PhotonStatistics

end SymmetricFock

end
