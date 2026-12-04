module

public import PaperLib.Analysis.PotentialTheory.BalayageSpace.Basic
public import PaperLib.Combinatorics.DenseGraphLimits.BlockModelSampling
public import PaperLib.Combinatorics.DenseGraphLimits.BlockModelUpper

import Mathlib.Data.Fintype.BigOperators

/-!
# Large Deviation Principle for Stochastic Block Models

This module combines the open-set large deviation lower bound (`hasLDP_lowerBound_sbmQuotLaw`) and
closed-set large deviation upper bound (`hasLDP_upperBound_sbmQuotLaw`) to establish the full
large deviation principle for the stochastic block model graphon laws
`sbmQuotLaw (fun i ↦ n * α i) p` on `GraphonSpaceI` at inverse speed
`invSpeed (fun n ↦ (n * ∑ i, α i) ^ 2)` with rate functional
`PaperLib.MeasureTheory.lscRegularization (stepMatrixRate αNN hαNN p)`.

## Main declarations

- `DenseGraphLimits.borgsChayesGaudioPettiSen_speed_tendsto`: divergence of the SBM speed sequence
  `(n * ∑ i, α i) ^ 2` to `+∞` and eventual positivity.
- `DenseGraphLimits.borgsChayesGaudioPettiSen_ldp`: full `HasLDP` theorem for stochastic block
  models `sbmQuotLaw (fun i ↦ n * α i) p` on `GraphonSpaceI`.
- `DenseGraphLimits.borgsChayesGaudioPettiSen_ldp_fin_one`: the `k = 1` specialization recovering
  the Chatterjee–Varadhan rate `graphonRateENNReal (p 0 0)`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open TauCeti.DenseGraphLimits TauCeti.Probability
open scoped ENNReal NNReal Topology unitInterval

namespace DenseGraphLimits

private theorem sum_natCast_pos_of_ne_zero {k : ℕ} {α : Fin k → ℕ} (hα : α ≠ 0) :
    (0 : ℝ) < ∑ i : Fin k, (α i : ℝ) := by
  rcases Function.ne_iff.1 hα with ⟨i₀, hi₀⟩
  exact lt_of_lt_of_le (Nat.cast_pos.2 (Nat.pos_of_ne_zero hi₀))
    (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i₀))

/-- Divergence to `+∞` and eventual positivity of the SBM speed `(n * ∑ i, α i) ^ 2`. -/
theorem borgsChayesGaudioPettiSen_speed_tendsto {k : ℕ} {α : Fin k → ℕ} (hα : α ≠ 0) :
    (∀ᶠ n : ℕ in Filter.atTop, 0 < ((n : ℝ) * ∑ i : Fin k, (α i : ℝ)) ^ 2) ∧
      Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) * ∑ i : Fin k, (α i : ℝ)) ^ 2)
        Filter.atTop Filter.atTop := by
  have hA : (0 : ℝ) < ∑ i : Fin k, (α i : ℝ) := sum_natCast_pos_of_ne_zero hα
  have htend : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) * ∑ i : Fin k, (α i : ℝ)) ^ 2)
      Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (Filter.Tendsto.atTop_mul_const hA tendsto_natCast_atTop_atTop)
  exact ⟨htend.eventually_gt_atTop 0, htend⟩

/-- **Stochastic block model large deviation principle** (Borgs–Chayes–Gaudio–Petti–Sen):
for every `k : ℕ`, nonzero integer weight vector `α : Fin k → ℕ`, and symmetric probability matrix
`p : Fin k → Fin k → [0, 1]`, the laws `sbmQuotLaw (fun i ↦ n * α i) p` satisfy a large deviation
principle on `GraphonSpaceI` at inverse speed `invSpeed (fun n ↦ (n * ∑ i, α i) ^ 2)` with rate
function `PaperLib.MeasureTheory.lscRegularization (stepMatrixRate αNN hαNN p)`. -/
theorem borgsChayesGaudioPettiSen_ldp {k : ℕ} (α : Fin k → ℕ) (hα : α ≠ 0)
    (p : Fin k → Fin k → I) (hp : ∀ i j : Fin k, p i j = p j i) :
    HasLDP Filter.atTop
      (invSpeed (fun n : ℕ ↦ ((n : ℝ) * ∑ i : Fin k, (α i : ℝ)) ^ 2))
      (fun n : ℕ ↦ sbmQuotLaw (fun i ↦ n * α i) p)
      (PaperLib.MeasureTheory.lscRegularization (stepMatrixRate (fun i ↦ (α i : ℝ≥0))
        (fun h ↦ hα (funext fun i ↦ Nat.cast_eq_zero.1 (congrFun h i))) p)) := by
  let αNN : Fin k → ℝ≥0 := fun i ↦ (α i : ℝ≥0)
  have hαNN : αNN ≠ 0 := fun h ↦ hα (funext fun i ↦ Nat.cast_eq_zero.1 (congrFun h i))
  have hs := (borgsChayesGaudioPettiSen_speed_tendsto hα).2
  have hpos := (borgsChayesGaudioPettiSen_speed_tendsto hα).1
  have hcongr (S : Set GraphonSpaceI) :
      (fun n : ℕ ↦ ((invSpeed (fun n : ℕ ↦ ((n : ℝ) * ∑ i : Fin k, (α i : ℝ)) ^ 2) n : ℝ) :
        EReal) * ENNReal.log (sbmQuotLaw (fun i ↦ n * α i) p S)) =ᶠ[Filter.atTop]
        fun n : ℕ ↦ (((((n : ℝ) * ∑ i : Fin k, (α i : ℝ)) ^ 2)⁻¹ : ℝ) : EReal) *
          ENNReal.log (sbmQuotLaw (fun i ↦ n * α i) p S) :=
    hpos.mono fun n hn ↦
      @invSpeed_mul_log_eq_of_pos (fun m : ℕ ↦ ((m : ℝ) * ∑ i : Fin k, (α i : ℝ)) ^ 2) n hn _
  refine (hasLDP_invSpeed_iff hs).2
    ⟨PaperLib.MeasureTheory.lowerSemicontinuous_lscRegularization _,
    fun G hG ↦ ?_, fun F hF ↦ ?_⟩
  · rw [sInf_image, ← Filter.liminf_congr (hcongr G)]
    exact hasLDP_lowerBound_sbmQuotLaw α hα hp hG
  · rw [sInf_image, ← Filter.limsup_congr (hcongr F)]
    exact hasLDP_upperBound_sbmQuotLaw α hα p hp hF

/-- For `k = 1` and `α = 1`, `borgsChayesGaudioPettiSen_ldp` reduces to the Chatterjee–Varadhan
rate `graphonRateENNReal (p 0 0)` on `binomialRandomGraphonLaw (p 0 0)`. -/
theorem borgsChayesGaudioPettiSen_ldp_fin_one (p : Fin 1 → Fin 1 → I) :
    HasLDP Filter.atTop
      (invSpeed (fun n : ℕ ↦ (n : ℝ) ^ 2))
      (binomialRandomGraphonLaw (p 0 0))
      (graphonRateENNReal (p 0 0)) := by
  let α : Fin 1 → ℕ := fun _ ↦ 1
  have hα : α ≠ 0 := fun h ↦ by simpa [α] using congrFun h 0
  have hp : ∀ i j : Fin 1, p i j = p j i := fun i j ↦ by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  have hldp := borgsChayesGaudioPettiSen_ldp α hα p hp
  have hspd : (fun n : ℕ ↦ ((n : ℝ) * ∑ i : Fin 1, (α i : ℝ)) ^ 2) = fun n : ℕ ↦ (n : ℝ) ^ 2 := by
    funext n; simp [α]
  have hlaw : (fun n : ℕ ↦ sbmQuotLaw (fun i ↦ n * α i) p) = binomialRandomGraphonLaw (p 0 0) := by
    funext n; simp [sbmQuotLaw_one_eq_binomial, α]
  have hrate : PaperLib.MeasureTheory.lscRegularization (stepMatrixRate (fun i ↦ (α i : ℝ≥0))
      (fun h ↦ hα (funext fun i ↦ Nat.cast_eq_zero.1 (congrFun h i))) p) =
      graphonRateENNReal (p 0 0) := by
    have heq : stepMatrixRate (fun i ↦ (α i : ℝ≥0))
        (fun h ↦ hα (funext fun i ↦ Nat.cast_eq_zero.1 (congrFun h i))) p =
        graphonRateENNReal (p 0 0) := by
      funext U; exact stepMatrixRate_one_eq_graphonRate _ _ p U
    rw [heq]
    exact PaperLib.MeasureTheory.LowerSemicontinuous.lscRegularization_eq
      (lowerSemicontinuous_graphonRateENNReal (p 0 0))
  rwa [hspd, hlaw, hrate] at hldp

end DenseGraphLimits
end
end
