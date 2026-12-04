/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorTheory.UltrametricOperator.Basic
public import PaperLib.Analysis.OperatorTheory.UltrametricOperator.Resolvent
public import Mathlib.NumberTheory.Padics.Complex

import Mathlib.Analysis.Normed.Field.Ultra

/-!
# Ultrametric Discrete Contraction Semigroups

Characterization of discrete contraction semigroups `(A ^ m)_{m ≥ 1}` (`‖A ^ m‖ ≤ 1`) on
complete ultrametric Banach spaces over nontrivially valued ultrametric fields via inverse-parameter
resolvent bounds `‖(invResolvent A μ - 1) ^ k‖ ≤ ‖μ‖ ^ k` on open neighborhoods `Metric.ball 0 r`
(`0 < r ≤ 1`), local-to-global propagation of the resolvent bound from any positive radius
`0 < r ≤ 1` to the entire open unit ball `Metric.ball 0 1`, and concrete `C₀(ℕ, ℂ_[p])` model
contraction witnesses.

## Main results

- `PaperLib.ContinuousLinearMap.opNorm_pow_le_one_iff_ball_invResolvent`: characterization of
  `∀ m ≥ 1, ‖A ^ m‖ ≤ 1` in terms of `Metric.ball 0 r ⊆ invResolventDomain A` and
  `‖(invResolvent A μ - 1) ^ k‖ ≤ ‖μ‖ ^ k` for `0 < r ≤ 1`.
- `PaperLib.ContinuousLinearMap.opNorm_pow_le_one_iff_ball_one_invResolvent`: the open unit ball
  specialization (`r = 1`).
- `PaperLib.ContinuousLinearMap.ball_invResolvent_sub_one_pow_propagate`: local-to-global
  propagation from any `0 < r ≤ 1` to `Metric.ball 0 1`.
- `PaperLib.ContinuousLinearMap.padic_diagModelOp_ball_invResolvent`: concrete diagonal contraction
  semigroup witness on `C₀(ℕ, ℂ_[p])`.
- `PaperLib.ContinuousLinearMap.padic_shiftModelOp_ball_invResolvent`: unilateral right-shift
  isometric contraction semigroup witness on `C₀(ℕ, ℂ_[p])`.

## References

* J.-P. Serre, *Endomorphismes complètement continus des espaces de Banach p-adiques*,
  Publ. Math. IHÉS 12 (1962), 69–85. DOI: `10.1007/BF02684276`.
* C. Perez-Garcia and W. H. Schikhof, *Locally Convex Spaces over Non-Archimedean Valued Fields*,
  Cambridge University Press, 2010. DOI: `10.1017/CBO9780511729959`.
* P. Schneider, *Nonarchimedean Functional Analysis*, Springer, 2002.
  DOI: `10.1007/978-3-662-04728-6`.
-/

public section

open ContinuousLinearMap Filter Metric Topology
open scoped PaperLib.ContinuousLinearMap ZeroAtInfty

namespace PaperLib.ContinuousLinearMap

section ContractionCriterion

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [IsUltrametricDist 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [IsUltrametricDist E]

/-- **Ultrametric discrete contraction semigroup characterization**: for a continuous linear
operator `A : E →L[𝕜] E` on a complete ultrametric Banach space over a nontrivially normed
ultrametric field `𝕜`, and any radius `0 < r ≤ 1`, one has `‖A ^ m‖ ≤ 1` for all `m ≥ 1` iff
every `μ ∈ Metric.ball 0 r` lies in `invResolventDomain A` and satisfies
`‖(invResolvent A μ - 1) ^ k‖ ≤ ‖μ‖ ^ k` for all `k ≥ 1`. -/
theorem opNorm_pow_le_one_iff_ball_invResolvent {A : E →L[𝕜] E} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (∀ m : ℕ, 1 ≤ m → ‖A ^ m‖ ≤ 1) ↔
      (∀ μ ∈ Metric.ball (0 : 𝕜) r, μ ∈ invResolventDomain A ∧
        ∀ k : ℕ, 1 ≤ k → ‖(invResolvent A μ - 1) ^ k‖ ≤ ‖μ‖ ^ k) := by
  constructor
  · intro hA μ hμ
    have hμ1 : μ ∈ Metric.ball (0 : 𝕜) 1 := Metric.ball_subset_ball hr1 hμ
    refine ⟨ball_zero_one_subset_invResolventDomain hA hμ1, fun k _ ↦ ?_⟩
    exact (norm_pow_le' _ (by omega : 1 ≤ k)).trans <|
      pow_le_pow_left₀ (norm_nonneg _) (opNorm_invResolvent_sub_one_le hA hμ1) k
  · intro hball m hm
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
    have hbound : ∀ μ : 𝕜, μ ≠ 0 → μ ∈ Metric.ball (0 : 𝕜) r →
        ‖A ^ (k + 1)‖ ≤ max 1 (Finset.sup' (Finset.Icc 1 (k + 1))
          ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos k⟩⟩ fun j ↦ ‖μ ^ j • A ^ j‖) := by
      intro μ hμ0 hμr
      have hμdom := (hball μ hμr).1
      have hμpow := (hball μ hμr).2 (k + 1) (Nat.succ_pos k)
      set S : E →L[𝕜] E := μ⁻¹ ^ (k + 1) • (invResolvent A μ - 1) ^ (k + 1)
      have hS_norm : ‖S‖ ≤ 1 := by
        rw [norm_smul, norm_pow, norm_inv, inv_pow]
        calc
          (‖μ‖ ^ (k + 1))⁻¹ * ‖(invResolvent A μ - 1) ^ (k + 1)‖
            ≤ (‖μ‖ ^ (k + 1))⁻¹ * ‖μ‖ ^ (k + 1) :=
              mul_le_mul_of_nonneg_left hμpow (inv_nonneg.mpr (pow_nonneg (norm_nonneg μ) _))
          _ = 1 := inv_mul_cancel₀ (pow_ne_zero (k + 1) (norm_ne_zero_iff.mpr hμ0))
      have hS_eq : S = A ^ (k + 1) * invResolvent A μ ^ (k + 1) := by
        dsimp [S]
        rw [invResolvent_sub_one_pow_succ hμdom k, smul_smul, ← mul_pow, inv_mul_cancel₀ hμ0,
          one_pow, one_smul]
      have hA_eq : A ^ (k + 1) = (1 - μ • A) ^ (k + 1) * S := by
        rw [hS_eq]
        have hcr : Commute (1 - μ • A) (invResolvent A μ) := by
          rw [Commute, SemiconjBy, one_sub_smul_mul_invResolvent hμdom,
            invResolvent_mul_one_sub_smul hμdom]
        calc
          A ^ (k + 1) = ((1 - μ • A) * invResolvent A μ) ^ (k + 1) * A ^ (k + 1) := by
            rw [one_sub_smul_mul_invResolvent hμdom, one_pow, one_mul]
          _ = (1 - μ • A) ^ (k + 1) * (invResolvent A μ ^ (k + 1) * A ^ (k + 1)) := by
            rw [hcr.mul_pow, mul_assoc]
          _ = (1 - μ • A) ^ (k + 1) * (A ^ (k + 1) * invResolvent A μ ^ (k + 1)) := by
            rw [((commute_invResolvent hμdom).pow_pow (k + 1) (k + 1)).eq]
      let C : ℝ := max 1 (Finset.sup' (Finset.Icc 1 (k + 1))
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos k⟩⟩ fun j ↦ ‖μ ^ j • A ^ j‖)
      have hC1 : 1 ≤ C := le_max_left _ _
      have hCj : ∀ j ∈ Finset.Icc 1 (k + 1), ‖μ ^ j • A ^ j‖ ≤ C := fun j hj ↦
        (Finset.le_sup' (fun j ↦ ‖μ ^ j • A ^ j‖) hj).trans (le_max_right _ _)
      have hpoly : ‖(1 - μ • A) ^ (k + 1)‖ ≤ C := opNorm_one_sub_smul_pow_le_of_forall hC1 hCj
      calc
        ‖A ^ (k + 1)‖ = ‖(1 - μ • A) ^ (k + 1) * S‖ := by rw [hA_eq]
        _ ≤ ‖(1 - μ • A) ^ (k + 1)‖ * ‖S‖ := norm_mul_le _ _
        _ ≤ C * 1 := mul_le_mul hpoly hS_norm (norm_nonneg _) (zero_le_one.trans hC1)
        _ = C := mul_one C
    have hδ : 0 < min r (1 + ‖A‖)⁻¹ := lt_min hr0 (inv_pos.mpr (by positivity))
    obtain ⟨μ, hμ_pos, hμ_lt⟩ := NormedField.exists_norm_lt 𝕜 hδ
    have hμ0 : μ ≠ 0 := norm_ne_zero_iff.mp hμ_pos.ne'
    have hμr : μ ∈ Metric.ball (0 : 𝕜) r := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hμ_lt.trans_le (min_le_left _ _)
    have hμA : ‖μ‖ * ‖A‖ ≤ 1 := by
      have h1 : ‖μ‖ ≤ (1 + ‖A‖)⁻¹ := (hμ_lt.trans_le (min_le_right _ _)).le
      have hpos : 0 < 1 + ‖A‖ := by positivity
      calc
        ‖μ‖ * ‖A‖ ≤ (1 + ‖A‖)⁻¹ * ‖A‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg A)
        _ ≤ (1 + ‖A‖)⁻¹ * (1 + ‖A‖) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hpos.le)
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    have hmax1 :
        max 1 (Finset.sup' (Finset.Icc 1 (k + 1))
          ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos k⟩⟩ fun j ↦ ‖μ ^ j • A ^ j‖) = 1 := by
      refine max_eq_left (Finset.sup'_le _ _ fun j hj ↦ ?_)
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [norm_smul, norm_pow]
      calc
        ‖μ‖ ^ j * ‖A ^ j‖ ≤ ‖μ‖ ^ j * ‖A‖ ^ j :=
          mul_le_mul_of_nonneg_left (norm_pow_le' A hj1) (pow_nonneg (norm_nonneg μ) j)
        _ = (‖μ‖ * ‖A‖) ^ j := by rw [← mul_pow]
        _ ≤ 1 := pow_le_one₀ (by positivity) hμA
    exact (hbound μ hμ0 hμr).trans_eq hmax1

/-- Open unit ball specialization (`r = 1`) of the ultrametric discrete contraction semigroup
characterization. -/
theorem opNorm_pow_le_one_iff_ball_one_invResolvent {A : E →L[𝕜] E} :
    (∀ m : ℕ, 1 ≤ m → ‖A ^ m‖ ≤ 1) ↔
      (∀ μ ∈ Metric.ball (0 : 𝕜) 1, μ ∈ invResolventDomain A ∧
        ∀ k : ℕ, 1 ≤ k → ‖(invResolvent A μ - 1) ^ k‖ ≤ ‖μ‖ ^ k) :=
  opNorm_pow_le_one_iff_ball_invResolvent zero_lt_one le_rfl

/-- **Local-to-global propagation**: if `1 - μ • A` is invertible on `Metric.ball 0 r`
(`0 < r ≤ 1`) and `‖(invResolvent A μ - 1) ^ k‖ ≤ ‖μ‖ ^ k` holds for all `μ ∈ Metric.ball 0 r`
and `k ≥ 1`, then invertibility and the same bound automatically hold on the entire open unit
ball `Metric.ball 0 1`. -/
theorem ball_invResolvent_sub_one_pow_propagate {A : E →L[𝕜] E} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hball : ∀ μ ∈ Metric.ball (0 : 𝕜) r, μ ∈ invResolventDomain A ∧
      ∀ k : ℕ, 1 ≤ k → ‖(invResolvent A μ - 1) ^ k‖ ≤ ‖μ‖ ^ k) :
    ∀ μ ∈ Metric.ball (0 : 𝕜) 1, μ ∈ invResolventDomain A ∧
      ∀ k : ℕ, 1 ≤ k → ‖(invResolvent A μ - 1) ^ k‖ ≤ ‖μ‖ ^ k :=
  opNorm_pow_le_one_iff_ball_one_invResolvent.mp
    ((opNorm_pow_le_one_iff_ball_invResolvent hr0 hr1).mpr hball)

end ContractionCriterion

section ModelWitnesses

/-- Positive witness on `C₀(ℕ, ℂ_[p])`: every diagonal multiplication operator `diagModelOp c hc`
with `∀ i, ‖c i‖ ≤ 1` is power-contractive (`‖A ^ m‖ ≤ 1`) and satisfies the unit-ball resolvent
bounds `μ ∈ invResolventDomain A` and `‖(invResolvent A μ - 1) ^ k‖ ≤ ‖μ‖ ^ k`. -/
theorem padic_diagModelOp_ball_invResolvent (p : ℕ) [Fact p.Prime] (c : ℕ → ℂ_[p])
    (hc : BddAbove (Set.range fun i ↦ ‖c i‖)) (hc1 : ∀ i, ‖c i‖ ≤ 1) :
    ∀ μ ∈ Metric.ball (0 : ℂ_[p]) 1,
      μ ∈ invResolventDomain (diagModelOp c hc) ∧
        ∀ k : ℕ, 1 ≤ k → ‖(invResolvent (diagModelOp c hc) μ - 1) ^ k‖ ≤ ‖μ‖ ^ k :=
  opNorm_pow_le_one_iff_ball_one_invResolvent.mp fun m _ ↦
    (opNorm_diagModelOp_pow_le_of_forall c hc hc1 m).trans_eq (one_pow m)

/-- Positive witness on `C₀(ℕ, ℂ_[p])`: the unilateral right-shift operator `shiftModelOp ℂ_[p]`
has `‖A ^ m‖ = 1` for all `m ≥ 1` and satisfies the unit-ball resolvent bounds
`μ ∈ invResolventDomain A` and `‖(invResolvent A μ - 1) ^ k‖ ≤ ‖μ‖ ^ k`. -/
theorem padic_shiftModelOp_ball_invResolvent (p : ℕ) [Fact p.Prime] :
    ∀ μ ∈ Metric.ball (0 : ℂ_[p]) 1,
      μ ∈ invResolventDomain (shiftModelOp ℂ_[p]) ∧
        ∀ k : ℕ, 1 ≤ k → ‖(invResolvent (shiftModelOp ℂ_[p]) μ - 1) ^ k‖ ≤ ‖μ‖ ^ k :=
  opNorm_pow_le_one_iff_ball_one_invResolvent.mp fun m _ ↦
    (opNorm_shiftModelOp_pow_eq_one m).le

end ModelWitnesses

end PaperLib.ContinuousLinearMap
