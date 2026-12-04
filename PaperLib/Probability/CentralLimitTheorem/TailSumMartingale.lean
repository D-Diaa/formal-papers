module

public import PaperLib.Probability.CentralLimitTheorem.InfiniteMartingale

import Mathlib.Probability.Martingale.Convergence

/-!
# Tail-Sum Martingale Difference Sequences, Lindeberg Bridges, and Stopped Truncations

For an `L²`-bounded martingale `S` with respect to a discrete-time filtration `ℱ : Filtration ℕ m₀`
on a probability space `(Ω, P)`, its increments `X j = S (j + 1) - S j` form a square-integrable
martingale difference sequence (`ProbabilityTheory.IsTailSumMartingaleDiffSeq`) whose tail sums
`∑' j, X (N + j)` recover the remaining uncertainty `S_∞ - S N`. This module develops:

1. **Definitions and infinite-array bridges**: `ProbabilityTheory.IsTailSumMartingaleDiffSeq`,
   `ProbabilityTheory.tailShiftFiltration`, `ProbabilityTheory.tailPredictableQuadVar`,
   `ProbabilityTheory.tailUncondVar`, `ProbabilityTheory.IsCondLindebergTail`, and
   `ProbabilityTheory.IsUncondLindebergTail`.
2. **Unconditional-to-conditional tail Lindeberg bridge and `L²`/a.s. tail identity**:
   `ProbabilityTheory.IsUncondLindebergTail.isCondLindebergTail` (`app:lem:uncondit_lind`) and
   `ProbabilityTheory.IsTailSumMartingaleDiffSeq.tendsto_tail_limitProcess`.
3. **Predictable-stopped bounded martingale array approximation**:
   `ProbabilityTheory.IsTailSumMartingaleDiffSeq.exists_bounded_stopped_mda_approx`, reducing a
   tail-sum martingale difference sequence under `IsCondLindebergTail` on `{ω | v ω ≤ K}` to a
   row-finite uniformly bounded martingale difference array with predictable variance bounded by
   `K + 2`.

## Main declarations

* `ProbabilityTheory.IsTailSumMartingaleDiffSeq`,
  `ProbabilityTheory.tailShiftFiltration`,
  `ProbabilityTheory.tailPredictableQuadVar`,
  `ProbabilityTheory.tailUncondVar`,
  `ProbabilityTheory.IsCondLindebergTail`,
  `ProbabilityTheory.IsUncondLindebergTail`: square-integrable tail-sum martingale difference
  sequences, predictable/unconditional tail variances, and conditional/unconditional tail Lindeberg
  conditions.
* `ProbabilityTheory.IsUncondLindebergTail.isCondLindebergTail`: Markov–Tonelli bridge from
  `IsUncondLindebergTail` to `IsCondLindebergTail`.
* `ProbabilityTheory.IsTailSumMartingaleDiffSeq.tendsto_tail_limitProcess`: `P`-a.e. and `L²(P)`
  convergence of finite tail sums to `ℱ.limitProcess S P - S N` with second moment
  `tailUncondVar X P N`.
* `ProbabilityTheory.IsTailSumMartingaleDiffSeq.exists_bounded_stopped_mda_approx`: bounded
  predictable-stopped martingale array approximation on `{ω | v ω ≤ K}`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Tail-Sum Martingale Difference Sequences and Tail Lindeberg Conditions -/

section TailSumDefs

variable {Ω : Type*} {m₀ : MeasurableSpace Ω}

/-- A **square-integrable tail-sum martingale difference sequence** `(X j)_{j : ℕ}` adapted to
`ℱ : Filtration ℕ m₀` on `(Ω, P)`: each `X j` is strongly `ℱ (j + 1)`-measurable, belongs to
`L²(P) ∩ L¹(P)` with `P[X j | ℱ j] =ᵐ[P] 0`, and `∑' j, ∫ ω, X j ω ^ 2 ∂P` converges. -/
def IsTailSumMartingaleDiffSeq (X : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m₀) (P : Measure Ω) : Prop :=
  (∀ j, StronglyMeasurable[ℱ (j + 1)] (X j) ∧ MemLp (X j) 2 P ∧
    Integrable (X j) P ∧ P[X j | ℱ j] =ᵐ[P] 0) ∧
    Summable (fun j ↦ ∫ ω, X j ω ^ 2 ∂P)

/-- Definitional unfolding of `ProbabilityTheory.IsTailSumMartingaleDiffSeq`. -/
theorem isTailSumMartingaleDiffSeq_def (X : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m₀) (P : Measure Ω) :
    IsTailSumMartingaleDiffSeq X ℱ P =
      ((∀ j, StronglyMeasurable[ℱ (j + 1)] (X j) ∧ MemLp (X j) 2 P ∧
        Integrable (X j) P ∧ P[X j | ℱ j] =ᵐ[P] 0) ∧
        Summable (fun j ↦ ∫ ω, X j ω ^ 2 ∂P)) := by rfl

/-- Equivalence characterization of `ProbabilityTheory.IsTailSumMartingaleDiffSeq`. -/
@[simp, grind =]
theorem isTailSumMartingaleDiffSeq_iff {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m₀} {P : Measure Ω} :
    IsTailSumMartingaleDiffSeq X ℱ P ↔
      (∀ j, StronglyMeasurable[ℱ (j + 1)] (X j) ∧ MemLp (X j) 2 P ∧
        Integrable (X j) P ∧ P[X j | ℱ j] =ᵐ[P] 0) ∧
        Summable (fun j ↦ ∫ ω, X j ω ^ 2 ∂P) := by rfl

/-- Viewing the shifted tails `(X (N + j))_{j : ℕ}` as rows of an infinite martingale difference
array with respect to shifted filtrations `j ↦ ℱ (N + j)`. -/
def tailShiftFiltration (ℱ : Filtration ℕ m₀) (N : ℕ) : Filtration ℕ m₀ :=
  ⟨fun j ↦ ℱ (N + j), fun _ _ hij ↦ ℱ.mono (Nat.add_le_add_left hij N), fun j ↦ ℱ.le (N + j)⟩

/-- Evaluation of `tailShiftFiltration ℱ N` at step `j` equals `ℱ (N + j)`. -/
@[simp]
theorem tailShiftFiltration_apply (ℱ : Filtration ℕ m₀) (N j : ℕ) :
    tailShiftFiltration ℱ N j = ℱ (N + j) := by rfl

/-- Every `IsTailSumMartingaleDiffSeq` induces an `IsInfiniteMartingaleDiffArray` of tail rows
`(N, j) ↦ X (N + j)` with respect to `tailShiftFiltration ℱ`. -/
theorem IsTailSumMartingaleDiffSeq.infiniteArray {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m₀}
    {P : Measure Ω} (hX : IsTailSumMartingaleDiffSeq X ℱ P) :
    IsInfiniteMartingaleDiffArray (fun N j ↦ X (N + j)) (tailShiftFiltration ℱ) (fun _ ↦ P) := by
  rw [isInfiniteMartingaleDiffArray_iff]
  refine ⟨fun N j ↦ ?_, fun N ↦ hX.2.comp_injective (add_right_injective N)⟩
  obtain ⟨hsm, hmem, hint, hce⟩ := hX.1 (N + j)
  refine ⟨?_, hmem, hint, hce⟩
  change StronglyMeasurable[ℱ (N + (j + 1))] (X (N + j))
  rwa [← Nat.add_assoc]

/-- **Tail predictable quadratic variation**:
`V_N^2(ω) = ∑' j, (P[fun ω' ↦ X (N + j) ω' ^ 2 | ℱ (N + j)]) ω`. -/
noncomputable def tailPredictableQuadVar (X : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m₀) (P : Measure Ω)
    (N : ℕ) (ω : Ω) : ℝ :=
  ∑' j, (P[fun ω' ↦ X (N + j) ω' ^ 2 | ℱ (N + j)]) ω

/-- Definitional unfolding of `ProbabilityTheory.tailPredictableQuadVar`. -/
theorem tailPredictableQuadVar_def (X : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m₀) (P : Measure Ω)
    (N : ℕ) (ω : Ω) :
    tailPredictableQuadVar X ℱ P N ω =
      ∑' j, (P[fun ω' ↦ X (N + j) ω' ^ 2 | ℱ (N + j)]) ω := by rfl

/-- Identification of `tailPredictableQuadVar` with `infiniteRowPredictableQuadVar` on
`tailShiftFiltration ℱ`. -/
theorem tailPredictableQuadVar_eq_infiniteRowPredictableQuadVar (X : ℕ → Ω → ℝ)
    (ℱ : Filtration ℕ m₀) (P : Measure Ω) (N : ℕ) :
    tailPredictableQuadVar X ℱ P N =
      infiniteRowPredictableQuadVar (fun N' j ↦ X (N' + j)) (tailShiftFiltration ℱ)
        (fun _ ↦ P) N := by
  ext ω; rw [tailPredictableQuadVar_def, infiniteRowPredictableQuadVar_def]; rfl

/-- **Tail unconditional variance**:
`s_N^2 = ∑' j, ∫ ω, X (N + j) ω ^ 2 ∂P`. -/
noncomputable def tailUncondVar (X : ℕ → Ω → ℝ) (P : Measure Ω) (N : ℕ) : ℝ :=
  ∑' j, ∫ ω, X (N + j) ω ^ 2 ∂P

/-- Definitional unfolding of `ProbabilityTheory.tailUncondVar`. -/
theorem tailUncondVar_def (X : ℕ → Ω → ℝ) (P : Measure Ω) (N : ℕ) :
    tailUncondVar X P N = ∑' j, ∫ ω, X (N + j) ω ^ 2 ∂P := by rfl

/-- Identification of `tailUncondVar` with `infiniteRowUncondVar` on shifted tails. -/
theorem tailUncondVar_eq_infiniteRowUncondVar (X : ℕ → Ω → ℝ) (P : Measure Ω) (N : ℕ) :
    tailUncondVar X P N =
      infiniteRowUncondVar (fun N' j ↦ X (N' + j)) (fun _ ↦ P) N := by
  rw [tailUncondVar_def, infiniteRowUncondVar_def]

/-- `tailUncondVar` is always nonnegative. -/
theorem tailUncondVar_nonneg (X : ℕ → Ω → ℝ) (P : Measure Ω) (N : ℕ) :
    0 ≤ tailUncondVar X P N :=
  tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- **Conditional tail Lindeberg condition** (`app:tailsum_as1`): for every `ε > 0` and `δ > 0`,
`P.real {ω | δ ≤ s_N^{-2} ∑'_j E[X_{N+j}^2 1_{|X_{N+j}| > ε s_N} | ℱ_{N+j}](ω)} → 0`. -/
def IsCondLindebergTail (X : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m₀) (P : Measure Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
    Tendsto (fun N ↦ P.real {ω | δ ≤ (tailUncondVar X P N)⁻¹ *
      ∑' j, (P[fun ω' ↦ X (N + j) ω' ^ 2 *
        Set.indicator {ω'' | ε * Real.sqrt (tailUncondVar X P N) < |X (N + j) ω''|} 1 ω' |
          ℱ (N + j)]) ω}) atTop (𝓝 0)

/-- Definitional unfolding of `ProbabilityTheory.IsCondLindebergTail`. -/
theorem isCondLindebergTail_def (X : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m₀) (P : Measure Ω) :
    IsCondLindebergTail X ℱ P =
      (∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
        Tendsto (fun N ↦ P.real {ω | δ ≤ (tailUncondVar X P N)⁻¹ *
          ∑' j, (P[fun ω' ↦ X (N + j) ω' ^ 2 *
            Set.indicator {ω'' | ε * Real.sqrt (tailUncondVar X P N) < |X (N + j) ω''|} 1 ω' |
              ℱ (N + j)]) ω}) atTop (𝓝 0)) := by rfl

/-- Equivalence characterization of `ProbabilityTheory.IsCondLindebergTail`. -/
@[simp, grind =]
theorem isCondLindebergTail_iff {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m₀} {P : Measure Ω} :
    IsCondLindebergTail X ℱ P ↔
      ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
        Tendsto (fun N ↦ P.real {ω | δ ≤ (tailUncondVar X P N)⁻¹ *
          ∑' j, (P[fun ω' ↦ X (N + j) ω' ^ 2 *
            Set.indicator {ω'' | ε * Real.sqrt (tailUncondVar X P N) < |X (N + j) ω''|} 1 ω' |
              ℱ (N + j)]) ω}) atTop (𝓝 0) := by rfl

/-- **Unconditional tail Lindeberg condition** (`app:tailsum_as3`): for every `ε > 0`,
`s_N^{-2} ∑'_j ∫_{|X_{N+j}| > ε s_N} X_{N+j}^2 dP → 0` as `N → ∞`. -/
def IsUncondLindebergTail (X : ℕ → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun N ↦ (tailUncondVar X P N)⁻¹ *
      ∑' j, ∫ ω in {ω | ε * Real.sqrt (tailUncondVar X P N) < |X (N + j) ω|},
        X (N + j) ω ^ 2 ∂P) atTop (𝓝 0)

/-- Definitional unfolding of `ProbabilityTheory.IsUncondLindebergTail`. -/
theorem isUncondLindebergTail_def (X : ℕ → Ω → ℝ) (P : Measure Ω) :
    IsUncondLindebergTail X P =
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun N ↦ (tailUncondVar X P N)⁻¹ *
          ∑' j, ∫ ω in {ω | ε * Real.sqrt (tailUncondVar X P N) < |X (N + j) ω|},
            X (N + j) ω ^ 2 ∂P) atTop (𝓝 0)) := by rfl

/-- Equivalence characterization of `ProbabilityTheory.IsUncondLindebergTail`. -/
@[simp, grind =]
theorem isUncondLindebergTail_iff {X : ℕ → Ω → ℝ} {P : Measure Ω} :
    IsUncondLindebergTail X P ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun N ↦ (tailUncondVar X P N)⁻¹ *
          ∑' j, ∫ ω in {ω | ε * Real.sqrt (tailUncondVar X P N) < |X (N + j) ω|},
            X (N + j) ω ^ 2 ∂P) atTop (𝓝 0) := by rfl

end TailSumDefs

/-! ### 2. Unconditional-to-Conditional Bridge and Convergence Properties -/

section TailSumProperties

variable {Ω : Type*} {m₀ : MeasurableSpace Ω}

private lemma summable_and_integrable_of_tsum_enorm_ne_top {μ : Measure Ω}
    {g : ℕ → Ω → ℝ} (hg_m : ∀ j, AEStronglyMeasurable (g j) μ)
    (hne : ∑' j, ∫⁻ ω, ‖g j ω‖ₑ ∂μ ≠ ⊤) :
    (∀ᵐ ω ∂μ, Summable (fun j ↦ g j ω)) ∧ Integrable (fun ω ↦ ∑' j, g j ω) μ := by
  have hlin : ∫⁻ ω, ∑' j, ‖g j ω‖ₑ ∂μ ≠ ⊤ := by rwa [lintegral_tsum fun j ↦ (hg_m j).eNorm]
  have hae_fin : ∀ᵐ ω ∂μ, ∑' j, ‖g j ω‖ₑ ≠ ⊤ :=
    (ae_lt_top' (AEMeasurable.tsum fun j ↦ (hg_m j).eNorm) hlin).mono fun _ h ↦ h.ne
  have hae_sum : ∀ᵐ ω ∂μ, Summable (fun j ↦ g j ω) :=
    hae_fin.mono fun ω hω ↦ by
      have hnn : Summable (fun j ↦ ‖g j ω‖₊) :=
        ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa [eNorm_eq_nnNorm] using hω)
      exact Summable.of_norm (by simpa [Real.norm_eq_abs] using NNReal.summable_coe.mpr hnn)
  have htsum_m : AEStronglyMeasurable (fun ω ↦ ∑' j, g j ω) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun k ↦ Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ hg_m j)
      (hae_sum.mono fun ω hω ↦ hω.hasSum.tendsto_sum_nat)
  have htsum_fin : HasFiniteIntegral (fun ω ↦ ∑' j, g j ω) μ := by
    rw [HasFiniteIntegral]
    calc ∫⁻ ω, ‖∑' j, g j ω‖ₑ ∂μ ≤ ∫⁻ ω, ∑' j, ‖g j ω‖ₑ ∂μ := by
          refine lintegral_mono_ae (hae_sum.mono fun ω hω ↦ ?_)
          have hnorm : ‖∑' j, g j ω‖ ≤ ∑' j, ‖g j ω‖ := norm_tsum_le_tsum_norm hω.norm
          calc ‖∑' j, g j ω‖ₑ = ENNReal.ofReal ‖∑' j, g j ω‖ := (ofReal_norm _).symm
            _ ≤ ENNReal.ofReal (∑' j, ‖g j ω‖) := ENNReal.ofReal_le_ofReal hnorm
            _ = ∑' j, ‖g j ω‖ₑ := by
                rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hω.norm]
                exact tsum_congr fun j ↦ ofReal_norm (g j ω)
      _ < ∞ := by
          rw [lintegral_tsum fun j ↦ (hg_m j).eNorm]
          exact lt_top_iff_ne_top.mpr hne
  exact ⟨hae_sum, ⟨htsum_m, htsum_fin⟩⟩

/-- **Unconditional-to-conditional tail Lindeberg lemma (`app:lem:uncondit_lind`)**: for a
square-integrable tail-sum martingale difference sequence `X` on a probability space `(Ω, P)`,
`IsUncondLindebergTail X P` implies `IsCondLindebergTail X ℱ P`. -/
theorem IsUncondLindebergTail.isCondLindebergTail {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m₀}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : IsTailSumMartingaleDiffSeq X ℱ P)
    (hL : IsUncondLindebergTail X P) :
    IsCondLindebergTail X ℱ P := by
  rw [isCondLindebergTail_iff]
  intro ε hε δ hδ
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_)
    (by simpa only [mul_zero] using (hL ε hε).const_mul δ⁻¹)
  let s := tailUncondVar X P N
  have hs_nn : 0 ≤ s := tailUncondVar_nonneg X P N
  rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
  · have hemp : {ω : Ω | δ ≤ (tailUncondVar X P N)⁻¹ * ∑' j, (P[fun ω' ↦ X (N + j) ω' ^ 2 *
        Set.indicator {ω'' | ε * Real.sqrt (tailUncondVar X P N) < |X (N + j) ω''|} 1 ω' |
          ℱ (N + j)]) ω} = ∅ := by
      ext ω; simp [show tailUncondVar X P N = 0 from hs0.symm, not_le_of_gt hδ]
    rw [hemp, measureReal_empty]
    positivity
  · let g : ℕ → Ω → ℝ := fun j ω' ↦
      X (N + j) ω' ^ 2 * Set.indicator {ω'' | ε * Real.sqrt s < |X (N + j) ω''|} 1 ω'
    have hg_int (j : ℕ) : Integrable (g j) P := by
      have hsm := ((hX.1 (N + j)).1).mono (ℱ.le (N + j + 1))
      refine ((hX.1 (N + j)).2.1).integrable_sq.mono'
        ((hsm.pow 2).aestronglyMeasurable.mul
          ((stronglyMeasurable_const (b := (1 : ℝ))).indicator
            ((continuous_abs.comp_stronglyMeasurable hsm).measurable
              measurableSet_Ioi)).aestronglyMeasurable)
        (.of_forall fun ω ↦ ?_)
      dsimp only [g]
      by_cases hω : ε * Real.sqrt s < |X (N + j) ω| <;> simp [hω, Real.norm_eq_abs, sq_nonneg]
    have hg_le (j : ℕ) : ∀ ω', g j ω' ≤ X (N + j) ω' ^ 2 := fun ω' ↦ by
      by_cases hω : ε * Real.sqrt s < |X (N + j) ω'| <;> simp [g, hω, sq_nonneg]
    have hsum_N : Summable (fun j ↦ ∫ ω, X (N + j) ω ^ 2 ∂P) :=
      hX.2.comp_injective (add_right_injective N)
    have hne : ∑' j, ∫⁻ ω, ‖(P[g j | ℱ (N + j)]) ω‖ₑ ∂P ≠ ⊤ := by
      have hbd (j : ℕ) : ∫⁻ ω, ‖(P[g j | ℱ (N + j)]) ω‖ₑ ∂P ≤
          ENNReal.ofReal (∫ ω, X (N + j) ω ^ 2 ∂P) := by
        have hnn : 0 ≤ᵐ[P] P[g j | ℱ (N + j)] := condExp_nonneg (ae_of_all _ fun ω' ↦
          mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
        rw [← ofReal_integral_norm_eq_lintegral_eNorm integrable_condExp]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ∫ ω, ‖(P[g j | ℱ (N + j)]) ω‖ ∂P = ∫ ω, (P[g j | ℱ (N + j)]) ω ∂P :=
              integral_congr_ae (hnn.mono fun _ hω ↦ Real.norm_of_nonneg hω)
          _ = ∫ ω, g j ω ∂P := integral_condExp (ℱ.le (N + j))
          _ ≤ ∫ ω, X (N + j) ω ^ 2 ∂P :=
              integral_mono (hg_int j) ((hX.1 (N + j)).2.1).integrable_sq (hg_le j)
      have hsum_top : ∑' j, ENNReal.ofReal (∫ ω, X (N + j) ω ^ 2 ∂P) ≠ ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hsum_N]
        exact ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top hsum_top (tsum_le_tsum hbd)
    obtain ⟨_, hY_int⟩ := summable_and_integrable_of_tsum_enorm_ne_top
      (fun j ↦ (integrable_condExp : Integrable (P[g j | ℱ (N + j)]) P).aestronglyMeasurable) hne
    let Y : Ω → ℝ := fun ω ↦ s⁻¹ * ∑' j, (P[g j | ℱ (N + j)]) ω
    have hY_int' : Integrable Y P := hY_int.const_mul s⁻¹
    have hY_nn : 0 ≤ᵐ[P] Y := by
      have hall : ∀ᵐ ω ∂P, ∀ j, 0 ≤ (P[g j | ℱ (N + j)]) ω :=
        ae_all_iff.mpr fun j ↦ condExp_nonneg (ae_of_all _ fun ω' ↦
          mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
      exact hall.mono fun ω hω ↦ mul_nonneg (inv_nonneg.mpr hs_nn) (tsum_nonneg hω)
    have hEm : NullMeasurableSet {ω | δ ≤ Y ω} P :=
      nullMeasurableSet_le aemeasurable_const hY_int'.aemeasurable
    have hterm_eq (j : ℕ) : ∫ ω, g j ω ∂P =
        ∫ ω in {ω | ε * Real.sqrt s < |X (N + j) ω|}, X (N + j) ω ^ 2 ∂P := by
      have hsm_set : NullMeasurableSet {ω'' | ε * Real.sqrt s < |X (N + j) ω''|} P :=
        nullMeasurableSet_lt aemeasurable_const ((hX.1 (N + j)).2.1).aemeasurable.norm
      have hg_eq : g j = {ω'' | ε * Real.sqrt s < |X (N + j) ω''|}.indicator
          (fun ω ↦ X (N + j) ω ^ 2) := by
        ext ω; by_cases hω : ε * Real.sqrt s < |X (N + j) ω| <;> simp [g, hω]
      rw [hg_eq, integral_indicator₀ hsm_set]
    refine (le_inv_mul_iff₀ hδ).mpr ?_
    calc δ * P.real {ω | δ ≤ Y ω} = ∫ _ in {ω | δ ≤ Y ω}, δ ∂P := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in {ω | δ ≤ Y ω}, Y ω ∂P :=
          setIntegral_mono_on₀ (integrable_const δ) hY_int'.integrableOn hEm fun _ hω ↦ hω
      _ ≤ ∫ ω, Y ω ∂P := setIntegral_le_integral hY_int' hY_nn
      _ = s⁻¹ * ∫ ω, (∑' j, (P[g j | ℱ (N + j)]) ω) ∂P := integral_const_mul _ _
      _ = s⁻¹ * ∑' j, ∫ ω, (P[g j | ℱ (N + j)]) ω ∂P := by
          rw [integral_tsum (fun j ↦ integrable_condExp.aestronglyMeasurable) hne]
      _ = s⁻¹ * ∑' j, ∫ ω, g j ω ∂P := by
          congr 1; exact tsum_congr fun j ↦ integral_condExp (ℱ.le (N + j))
      _ = s⁻¹ * ∑' j, ∫ ω in {ω | ε * Real.sqrt s < |X (N + j) ω|}, X (N + j) ω ^ 2 ∂P := by
          simp_rw [hterm_eq]

/-- For a square-integrable tail-sum martingale difference sequence `X`, the partial sums
`S m = ∑ j ∈ Finset.range m, X j` converge `P`-a.e. and in `L²(P)` to `ℱ.limitProcess S P`, and for
every `N : ℕ` the tail differences `ℱ.limitProcess S P - S N` are the `L²(P)` and `P`-a.e. limits
of `∑ j ∈ Finset.range k, X (N + j)`, with second moment `tailUncondVar X P N`. -/
theorem IsTailSumMartingaleDiffSeq.tendsto_tail_limitProcess {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m₀}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : IsTailSumMartingaleDiffSeq X ℱ P) (N : ℕ) :
    let S : ℕ → Ω → ℝ := fun m ω ↦ ∑ j ∈ Finset.range m, X j ω
    let S_inf : Ω → ℝ := ℱ.limitProcess S P
    (∀ᵐ ω ∂P, Tendsto (fun k ↦ ∑ j ∈ Finset.range k, X (N + j) ω) atTop
      (𝓝 (S_inf ω - S N ω))) ∧
      Tendsto (fun k ↦ eLpNorm ((fun ω ↦ ∑ j ∈ Finset.range k, X (N + j) ω) -
        fun ω ↦ S_inf ω - S N ω) 2 P) atTop (𝓝 0) ∧
      ∫ ω, (S_inf ω - S N ω) ^ 2 ∂P = tailUncondVar X P N := by
  intro S S_inf
  have hℱ0 : tailShiftFiltration ℱ 0 = ℱ := by
    ext j s; change MeasurableSet[ℱ (0 + j)] s ↔ MeasurableSet[ℱ j] s; rw [Nat.zero_add]
  have hS0 : (fun m ω ↦ ∑ j ∈ Finset.range m, X (0 + j) ω) = S := by
    ext m ω; simp [S]
  have hfull := hX.infiniteArray.tendsto_and_ae_limitProcess 0
  have hfull_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ S k ω) atTop (𝓝 (S_inf ω)) := by
    refine hfull.1.mono fun ω hω ↦ ?_
    rw [hℱ0, hS0] at hω
    exact hω.congr fun k ↦ congrFun (congrFun hS0 k) ω
  have hfull_l2 : Tendsto (fun k ↦ eLpNorm (S k - S_inf) 2 P) atTop (𝓝 0) := by
    have h0 := hfull.2
    rw [hℱ0, hS0] at h0
    exact h0.congr fun k ↦ by rw [congrFun hS0 k]
  have h_shift_eq (k : ℕ) :
      (fun ω ↦ ∑ j ∈ Finset.range k, X (N + j) ω) - (fun ω ↦ S_inf ω - S N ω) =
        S (k + N) - S_inf := by
    ext ω; simp only [Pi.sub_apply, S]
    rw [add_comm k N, Finset.sum_range_add]; ring
  have hae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ ∑ j ∈ Finset.range k, X (N + j) ω) atTop
      (𝓝 (S_inf ω - S N ω)) := by
    filter_upwards [hfull_ae] with ω hω
    have hcomp : Tendsto (fun k ↦ S (k + N) ω - S N ω) atTop (𝓝 (S_inf ω - S N ω)) :=
      (hω.comp (tendsto_add_atTop_nat N)).sub_const (S N ω)
    refine hcomp.congr fun k ↦ ?_
    dsimp only [Function.comp_def, S]
    rw [add_comm k N, Finset.sum_range_add, add_sub_cancel_left]
  have hl2 : Tendsto (fun k ↦ eLpNorm ((fun ω ↦ ∑ j ∈ Finset.range k, X (N + j) ω) -
      fun ω ↦ S_inf ω - S N ω) 2 P) atTop (𝓝 0) :=
    (hfull_l2.comp (tendsto_add_atTop_nat N)).congr fun k ↦ by
      dsimp only [Function.comp_def]
      rw [h_shift_eq]
  refine ⟨hae, hl2, ?_⟩
  have hSinf_meas : AEMeasurable (fun ω ↦ S_inf ω - S N ω) P :=
    ((Filtration.stronglyMeasurable_limitProcess.mono (iSup_le ℱ.le)).sub
      (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
        (hX.1 j).1.mono (ℱ.le (j + 1)))).aemeasurable
  have hsq_k (k : ℕ) : ∫ ω, (∑ j ∈ Finset.range k, X (N + j) ω) ^ 2 ∂P =
      ∑ j ∈ Finset.range k, ∫ ω, X (N + j) ω ^ 2 ∂P := by
    have h0 := (hX.infiniteArray.restrict (fun _ ↦ k)).integral_sum_sq_eq N
    simp only [rowPredictableQuadVar_def] at h0
    rw [integral_finsetSum _ fun _ _ ↦ integrable_condExp] at h0
    rw [h0]
    exact Finset.sum_congr rfl fun j _ ↦ integral_condExp (ℱ.le (N + j))
  have hsum_N : Summable (fun j ↦ ∫ ω, X (N + j) ω ^ 2 ∂P) :=
    hX.2.comp_injective (add_right_injective N)
  have hdiff_lim : Tendsto (fun k ↦ ∫ ω,
      ((S_inf ω - S N ω) - ∑ j ∈ Finset.range k, X (N + j) ω) ^ 2 ∂P) atTop (𝓝 0) := by
    have htail_zero : Tendsto (fun k : ℕ ↦ ∑' j, ∫ ω, X (N + (k + j)) ω ^ 2 ∂P) atTop (𝓝 0) := by
      let f_N : ℕ → ℝ := fun j ↦ ∫ ω, X (N + j) ω ^ 2 ∂P
      have hsum_f : Summable f_N := hsum_N
      have h1 : Tendsto (fun k : ℕ ↦ (∑' j, f_N j) - ∑ j ∈ Finset.range k, f_N j) atTop (𝓝 0) := by
        simpa only [sub_self] using (tendsto_const_nhds (x := ∑' j, f_N j)).sub
          hsum_f.hasSum.tendsto_sum_nat
      refine h1.congr fun k ↦ ?_
      have hs := hsum_f.sum_add_tsum_nat_add k
      have hc : (∑' i, f_N (i + k)) = ∑' j, f_N (k + j) := tsum_congr fun i ↦ by rw [add_comm i k]
      rw [hc] at hs
      exact (eq_sub_of_add_eq' hs).symm
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun k ↦ hX.infiniteArray.integral_sub_partialSum_sq_le hSinf_meas hl2 k) htail_zero
  let C : ℝ≥0 := ⟨Real.sqrt (infiniteRowUncondVar (fun N' j ↦ X (N' + j)) (fun _ ↦ P) 0),
    Real.sqrt_nonneg _⟩
  have hM : Martingale S ℱ P := by
    simpa only [hℱ0, hS0] using hX.infiniteArray.martingale_partialSum 0
  have hbdd : ∀ m, eLpNorm (S m) 2 P ≤ C := fun m ↦ by
    have h0 := hX.infiniteArray.eLpNorm_partialSum_le 0 m
    rw [congrFun hS0 m] at h0
    exact h0.trans_eq (ENNReal.ofReal_eq_coe_nnreal (Real.sqrt_nonneg _))
  have hSinf_mem : MemLp S_inf 2 P := hM.memLp_limitProcess_of_eLpNorm_bdd hbdd
  have horth (k : ℕ) : ∫ ω, (S_inf ω - S N ω) ^ 2 ∂P =
      (∑ j ∈ Finset.range k, ∫ ω, X (N + j) ω ^ 2 ∂P) +
        ∫ ω, ((S_inf ω - S N ω) - ∑ j ∈ Finset.range k, X (N + j) ω) ^ 2 ∂P := by
    let Tk : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range k, X (N + j) ω
    let Rk : Ω → ℝ := fun ω ↦ (S_inf ω - S N ω) - Tk ω
    have hTk_mem : MemLp Tk 2 P := memLp_finsetSum _ fun j _ ↦ (hX.1 (N + j)).2.1
    have hSN_mem : MemLp (S N) 2 P := memLp_finsetSum _ fun j _ ↦ (hX.1 j).2.1
    have hRk_mem : MemLp Rk 2 P := (hSinf_mem.sub hSN_mem).sub hTk_mem
    have hclosed : S (N + k) =ᵐ[P] P[S_inf | ℱ (N + k)] :=
      hM.ae_eq_condExp_limitProcess_of_eLpNorm_bdd (p := 2) (by norm_num) ENNReal.ofNat_ne_top
        hbdd (N + k)
    have hRk_eq : Rk = fun ω ↦ S_inf ω - S (N + k) ω := by
      ext ω; simp only [Rk, Tk, S, Finset.sum_range_add]; ring
    have hRk_cond : P[Rk | ℱ (N + k)] =ᵐ[P] 0 := by
      rw [hRk_eq]
      have hSNk_sm : StronglyMeasurable[ℱ (N + k)] (S (N + k)) :=
        Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
          (hX.1 j).1.mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))
      refine (condExp_sub (hSinf_mem.integrable one_le_two)
        (integrable_finsetSum _ fun j _ ↦ (hX.1 j).2.2.1) (ℱ (N + k))).trans ?_
      rw [condExp_of_stronglyMeasurable (ℱ.le (N + k)) hSNk_sm
        (integrable_finsetSum _ fun j _ ↦ (hX.1 j).2.2.1)]
      filter_upwards [hclosed] with ω hω
      simp [Pi.sub_apply, hω]
    have hcross : ∫ ω, Tk ω * Rk ω ∂P = 0 := by
      have hTk_sm : StronglyMeasurable[ℱ (N + k)] Tk :=
        Finset.stronglyMeasurable_fun_sum _ fun j hj ↦ by
          have hj_lt : j < k := Finset.mem_range.mp hj
          exact (hX.1 (N + j)).1.mono (ℱ.mono (by omega))
      have hprod_int : Integrable (fun ω ↦ Tk ω * Rk ω) P := hTk_mem.integrable_mul hRk_mem
      have hpull : P[fun ω ↦ Tk ω * Rk ω | ℱ (N + k)] =ᵐ[P]
          fun ω ↦ Tk ω * (P[Rk | ℱ (N + k)]) ω :=
        condExp_mul_of_stronglyMeasurable_left hTk_sm hprod_int (hRk_mem.integrable one_le_two)
      rw [← integral_condExp (ℱ.le (N + k)), integral_congr_ae hpull]
      refine (integral_congr_ae (hRk_cond.mono fun ω hω ↦ ?_)).trans (integral_zero Ω ℝ)
      simp [hω]
    have hid : (fun ω ↦ (S_inf ω - S N ω) ^ 2) =
        fun ω ↦ (Tk ω ^ 2 + Rk ω ^ 2) + 2 * (Tk ω * Rk ω) := by
      ext ω; dsimp only [Rk]; ring
    rw [hid, integral_add (f := fun ω ↦ Tk ω ^ 2 + Rk ω ^ 2)
      (g := fun ω ↦ 2 * (Tk ω * Rk ω))
      (hTk_mem.integrable_sq.add hRk_mem.integrable_sq)
      ((hTk_mem.integrable_mul hRk_mem).const_mul 2),
      integral_add (f := fun ω ↦ Tk ω ^ 2) (g := fun ω ↦ Rk ω ^ 2)
        hTk_mem.integrable_sq hRk_mem.integrable_sq,
      integral_const_mul, hcross, mul_zero, add_zero, hsq_k k]
  have hrhs_lim : Tendsto (fun k ↦ (∑ j ∈ Finset.range k, ∫ ω, X (N + j) ω ^ 2 ∂P) +
      ∫ ω, ((S_inf ω - S N ω) - ∑ j ∈ Finset.range k, X (N + j) ω) ^ 2 ∂P) atTop
      (𝓝 (tailUncondVar X P N)) := by
    have hsum_lim : Tendsto (fun k ↦ ∑ j ∈ Finset.range k, ∫ ω, X (N + j) ω ^ 2 ∂P) atTop
        (𝓝 (tailUncondVar X P N)) := by
      rw [tailUncondVar_def]
      exact hsum_N.hasSum.tendsto_sum_nat
    simpa only [add_zero] using hsum_lim.add hdiff_lim
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ horth k) hrhs_lim

end TailSumProperties

/-! ### 3. $\mathcal{F}_\infty$-Stable and $\mathcal{F}_\infty$-Mixing Tail-Sum Martingale CLTs -/

section TailSumTruncation

variable {Ω : Type*} {m₀ : MeasurableSpace Ω}

private lemma exists_seq_pos_tendsto_zero_of_condLindeberg_tail {P : Measure Ω}
    [IsProbabilityMeasure P] (L : ℝ → ℕ → Ω → ℝ)
    (hL : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
      Tendsto (fun N ↦ P.real {ω | δ ≤ L ε N ω}) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, (∀ N, 0 < ε N) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ δ : ℝ, 0 < δ → Tendsto (fun N ↦ P.real {ω | δ ≤ L (ε N) N ω}) atTop (𝓝 0) := by
  have hN : ∀ m : ℕ, ∃ M₀ : ℕ, ∀ N ≥ M₀,
      P.real {ω | 1 / ((m : ℝ) + 1) ≤ L (1 / ((m : ℝ) + 1)) N ω} < 1 / ((m : ℝ) + 1) := by
    intro m; have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    exact eventually_atTop.mp ((hL _ hm _ hm).eventually (gt_mem_nhds hm))
  choose M₀ hM₀ using hN
  let N' : ℕ → ℕ := Nat.rec (M₀ 0) (fun m r ↦ max (M₀ (m + 1)) (r + 1))
  have hN'_strict : StrictMono N' := strictMono_nat_of_lt_succ fun m ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have hM₀_le : ∀ m, M₀ m ≤ N' m := fun m ↦ by
    cases m with | zero => exact le_rfl | succ m => exact le_max_left _ _
  have hm_le_N' : ∀ m, m ≤ N' m := fun m ↦ by
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih => exact (Nat.succ_le_succ ih).trans (le_max_right _ _)
  let f : ℕ → ℕ → ℕ := fun n m ↦ @ite ℕ (N' m ≤ n) (Nat.decLe (N' m) n) m 0
  let idx : ℕ → ℕ := fun n ↦ (Finset.range (n + 1)).sup (f n)
  have hle_idx : ∀ {m n}, N' m ≤ n → m ≤ idx n := fun {m n} hmn ↦
    (show m ≤ f n m by simp [f, hmn]).trans
      (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le ((hm_le_N' m).trans hmn))))
  have hN'_idx_le : ∀ {n}, N' 0 ≤ n → N' (idx n) ≤ n := fun {n} hn0 ↦ by
    rcases eq_or_ne (idx n) 0 with h0 | hpos
    · rwa [h0]
    · obtain ⟨m, _, hm_eq⟩ := Finset.exists_mem_eq_sup (Finset.range (n + 1))
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ (f n)
      change idx n = f n m at hm_eq; dsimp only [f] at hm_eq
      split_ifs at hm_eq with hmN
      · rwa [hm_eq]
      · exact absurd hm_eq hpos
  let ε : ℕ → ℝ := fun n ↦ 1 / ((idx n : ℝ) + 1)
  refine ⟨ε, fun _ ↦ by positivity, ?_, fun δ hδ ↦ ?_⟩
  · rw [Metric.tendsto_nhds]; intro η hη
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη
    filter_upwards [eventually_ge_atTop (N' m)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < ε n)]
    exact (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ (hle_idx hn))).trans_lt hm
  · rw [Metric.tendsto_nhds]; intro η hη
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min hδ hη)
    filter_upwards [eventually_ge_atTop (N' m)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    have hMn : M₀ (idx n) ≤ n :=
      (hM₀_le _).trans (hN'_idx_le ((hN'_strict.monotone (Nat.zero_le m)).trans hn))
    have h_small : 1 / ((idx n : ℝ) + 1) < min δ η :=
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ (hle_idx hn))).trans_lt hm
    exact (measureReal_mono fun _ hω ↦
      (h_small.trans_le (min_le_left _ _)).le.trans hω).trans_lt
      ((hM₀ (idx n) n hMn).trans (h_small.trans_le (min_le_right _ _)))

private lemma condExp_sub_condExp_sq_le_tail {ℱ : Filtration ℕ m₀} (i : ℕ) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    μ[fun ω ↦ (Y ω - μ[Y | ℱ i] ω) ^ 2 | ℱ i] ≤ᵐ[μ] μ[fun ω ↦ Y ω ^ 2 | ℱ i] := by
  let mY : Ω → ℝ := μ[Y | ℱ i]
  have hmY2 : MemLp mY 2 μ := hY.condExp one_le_two
  have hY2 : Integrable (fun ω ↦ Y ω ^ 2) μ := hY.integrable_sq
  have hmY_sq : Integrable (fun ω ↦ mY ω ^ 2) μ := hmY2.integrable_sq
  have hprod : Integrable (fun ω ↦ mY ω * Y ω) μ := hmY2.integrable_mul hY
  have hpull : μ[fun ω ↦ mY ω * Y ω | ℱ i] =ᵐ[μ] fun ω ↦ mY ω ^ 2 :=
    (condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp hprod
      (hY.integrable one_le_two)).trans (.of_forall fun _ ↦ by simp [mY, sq])
  have hself : μ[fun ω ↦ mY ω ^ 2 | ℱ i] = fun ω ↦ mY ω ^ 2 :=
    condExp_of_stronglyMeasurable (μ := μ) (f := fun ω ↦ mY ω ^ 2) (ℱ.le i)
      ((stronglyMeasurable_condExp : StronglyMeasurable[ℱ i] mY).pow 2) hmY_sq
  have hsub_eq : (fun ω ↦ (Y ω - mY ω) ^ 2) =
      ((fun ω ↦ Y ω ^ 2) - (2 : ℝ) • fun ω ↦ mY ω * Y ω) + fun ω ↦ mY ω ^ 2 := by
    ext ω; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hsub_eq]
  filter_upwards [condExp_add (hY2.sub (hprod.smul (2 : ℝ))) hmY_sq (ℱ i),
    condExp_sub hY2 (hprod.smul (2 : ℝ)) (ℱ i),
    condExp_smul (μ := μ) (2 : ℝ) (fun ω ↦ mY ω * Y ω) (ℱ i), hpull] with ω ha hs hsm hp
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ha hs hsm hp
  rw [ha, hs, hsm, hp, hself]
  nlinarith [sq_nonneg (mY ω)]

private lemma abs_condExp_sq_sub_le_tail (ℱ : Filtration ℕ m₀) (i : ℕ) {μ : Measure Ω}
    {X X' : Ω → ℝ} (hX : MemLp X 2 μ) (hX' : MemLp X' 2 μ) {c : ℝ} (hc : 0 < c) :
    ∀ᵐ ω ∂μ, |μ[fun ω' ↦ X' ω' ^ 2 | ℱ i] ω - μ[fun ω' ↦ X ω' ^ 2 | ℱ i] ω| ≤
      c * μ[fun ω' ↦ X ω' ^ 2 | ℱ i] ω +
        (1 + c⁻¹) * μ[fun ω' ↦ (X ω' - X' ω') ^ 2 | ℱ i] ω := by
  let R : Ω → ℝ := fun ω ↦ X ω - X' ω
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) μ := hX.integrable_sq
  have hX'2 : Integrable (fun ω ↦ X' ω ^ 2) μ := hX'.integrable_sq
  have hR2 : Integrable (fun ω ↦ R ω ^ 2) μ := (hX.sub hX').integrable_sq
  have hpt (ω : Ω) : |X' ω ^ 2 - X ω ^ 2| ≤ c * X ω ^ 2 + (1 + c⁻¹) * R ω ^ 2 := by
    have hsq : 0 ≤ (√c * |X ω| - (√c)⁻¹ * |R ω|) ^ 2 := sq_nonneg _
    rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hc.le, inv_pow, Real.sq_sqrt hc.le,
      sq_abs, sq_abs] at hsq
    have hsc : √c * (√c)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hc).ne'
    have hyoung : 2 * |X ω * R ω| ≤ c * X ω ^ 2 + c⁻¹ * R ω ^ 2 := by
      rw [abs_mul]
      calc 2 * (|X ω| * |R ω|) = 2 * (√c * |X ω|) * ((√c)⁻¹ * |R ω|) := by
            rw [show 2 * (√c * |X ω|) * ((√c)⁻¹ * |R ω|) =
              2 * (√c * (√c)⁻¹) * (|X ω| * |R ω|) by ring, hsc, mul_one]
        _ ≤ c * X ω ^ 2 + c⁻¹ * R ω ^ 2 := by linarith
    have hid : X' ω ^ 2 - X ω ^ 2 = R ω ^ 2 - 2 * (X ω * R ω) := by dsimp only [R]; ring
    calc |X' ω ^ 2 - X ω ^ 2| ≤ |R ω ^ 2| + |2 * (X ω * R ω)| := hid ▸ abs_sub _ _
      _ = R ω ^ 2 + 2 * |X ω * R ω| := by rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_two]
      _ ≤ c * X ω ^ 2 + (1 + c⁻¹) * R ω ^ 2 := by linarith
  have hmono := condExp_mono (m := ℱ i) (hX'2.sub hX2).abs
    ((hX2.smul c).add (hR2.smul (1 + c⁻¹))) (.of_forall hpt)
  filter_upwards [condExp_sub hX'2 hX2 (ℱ i),
    abs_condExp_ae_le_condExp_abs (μ := μ) (m := ℱ i)
      ((fun ω ↦ X' ω ^ 2) - fun ω ↦ X ω ^ 2), hmono,
    condExp_add (hX2.smul c) (hR2.smul (1 + c⁻¹)) (ℱ i),
    condExp_smul (μ := μ) c (fun ω ↦ X ω ^ 2) (ℱ i),
    condExp_smul (μ := μ) (1 + c⁻¹) (fun ω ↦ R ω ^ 2) (ℱ i)] with ω hs ha hm ha' hs1 hs2
  simp only [Pi.sub_apply, Pi.abs_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    at hs ha hm ha' hs1 hs2
  exact (congrArg abs hs).symm.trans_le (ha.trans (hm.trans (by rw [ha', hs1, hs2])))

/-- **Bounded predictable-stopped martingale array approximation for tail-sum martingales**: under
`IsCondLindebergTail X ℱ P` and `tailPredictableQuadVar X ℱ P N / tailUncondVar X P N → v` in
`P`-probability, for every cutoff `K > 0` there exist finite row horizons `k N`, vanishing uniform
amplitude bounds `M N → 0`, a shifted martingale difference array `ξ_t` on `tailShiftFiltration ℱ`,
and predictable conditional variances `v_t` bounded by `K + 2` whose row sums and quadratic
variations approximate `T_tail N / √(s_N^2)` and `v` in `P`-probability on `{ω | v ω ≤ K}`. -/
theorem IsTailSumMartingaleDiffSeq.exists_bounded_stopped_mda_approx
    {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m₀} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsTailSumMartingaleDiffSeq X ℱ P)
    {T_tail : ℕ → Ω → ℝ} (hT_meas : ∀ N, AEMeasurable (T_tail N) P)
    (hT_lim : ∀ N, Tendsto (fun k ↦ eLpNorm
      ((fun ω ↦ ∑ j ∈ Finset.range k, X (N + j) ω) - T_tail N) 2 P) atTop (𝓝 0))
    (hs_pos : ∀ᶠ N in atTop, 0 < tailUncondVar X P N)
    {v : Ω → ℝ} (hV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N ↦ P.real {ω | ε ≤ |tailPredictableQuadVar X ℱ P N ω /
        tailUncondVar X P N - v ω|}) atTop (𝓝 0))
    (hL : IsCondLindebergTail X ℱ P) {K : ℝ} (hK_pos : 0 < K) :
    ∃ (k : ℕ → ℕ) (M : ℕ → ℝ) (ξ_t v_t : ℕ → ℕ → Ω → ℝ),
      (∀ N, 0 ≤ M N) ∧ Tendsto M atTop (𝓝 0) ∧
      IsMartingaleDiffArray ξ_t (tailShiftFiltration ℱ) k (fun _ ↦ P) ∧
      (∀ N j, StronglyMeasurable[ℱ (N + j)] (v_t N j)) ∧
      (∀ N, ∀ j < k N, v_t N j =ᵐ[P] P[fun ω' ↦ ξ_t N j ω' ^ 2 | ℱ (N + j)]) ∧
      (∀ N, ∀ j < k N, ∀ᵐ ω ∂P, |ξ_t N j ω| ≤ M N) ∧
      (∀ N ω, 0 ≤ ∑ j ∈ Finset.range (k N), v_t N j ω ∧
        ∑ j ∈ Finset.range (k N), v_t N j ω ≤ K + 2) ∧
      (∀ η : ℝ, 0 < η → Tendsto (fun N ↦ P.real
        {ω | v ω ≤ K ∧ η ≤ |(∑ j ∈ Finset.range (k N), ξ_t N j ω) -
          T_tail N ω / Real.sqrt (tailUncondVar X P N)|}) atTop (𝓝 0)) ∧
      (∀ η : ℝ, 0 < η → Tendsto (fun N ↦ P.real
        {ω | v ω ≤ K ∧ η ≤ |(∑ j ∈ Finset.range (k N), v_t N j ω) - v ω|}) atTop (𝓝 0)) := by
  have hk_ex : ∀ N : ℕ, ∃ k : ℕ,
      (tailUncondVar X P N)⁻¹ * ∑' j, ∫ ω, X (N + (k + j)) ω ^ 2 ∂P ≤ ((N : ℝ) + 1)⁻¹ := by
    intro N
    by_cases hs0 : tailUncondVar X P N ≤ 0
    · refine ⟨0, ?_⟩
      rw [le_antisymm hs0 (tailUncondVar_nonneg X P N), inv_zero, zero_mul]; positivity
    · have hsum_N : Summable (fun j ↦ ∫ ω, X (N + j) ω ^ 2 ∂P) :=
        hX.2.comp_injective (add_right_injective N)
      let f_N : ℕ → ℝ := fun j ↦ ∫ ω, X (N + j) ω ^ 2 ∂P
      have hsum_f : Summable f_N := hsum_N
      have h1 : Tendsto (fun k : ℕ ↦ (∑' j, f_N j) - ∑ j ∈ Finset.range k, f_N j) atTop (𝓝 0) := by
        simpa only [sub_self] using (tendsto_const_nhds (x := ∑' j, f_N j)).sub
          hsum_f.hasSum.tendsto_sum_nat
      have h2 : Tendsto (fun k : ℕ ↦ ∑' j, ∫ ω, X (N + (k + j)) ω ^ 2 ∂P) atTop (𝓝 0) := by
        refine h1.congr fun k ↦ ?_
        have hs := hsum_f.sum_add_tsum_nat_add k
        have hc : (∑' i, f_N (i + k)) = ∑' j, f_N (k + j) :=
          tsum_congr fun i ↦ by rw [add_comm i k]
        rw [hc] at hs; exact (eq_sub_of_add_eq' hs).symm
      have htail0 : Tendsto (fun k : ℕ ↦ (tailUncondVar X P N)⁻¹ *
          ∑' j, ∫ ω, X (N + (k + j)) ω ^ 2 ∂P) atTop (𝓝 0) := by
        simpa only [mul_zero] using h2.const_mul (tailUncondVar X P N)⁻¹
      exact ((tendsto_order.mp htail0).2 ((N : ℝ) + 1)⁻¹ (by positivity)).exists.imp fun _ h ↦ h.le
  classical
  let k : ℕ → ℕ := fun N ↦ Classical.choose (hk_ex N)
  have hk_bd (N : ℕ) :
      (tailUncondVar X P N)⁻¹ * ∑' j, ∫ ω, X (N + (k N + j)) ω ^ 2 ∂P ≤ ((N : ℝ) + 1)⁻¹ :=
    Classical.choose_spec (hk_ex N)
  have hinv_lim : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let c : ℕ → ℝ := fun N ↦ (Real.sqrt (tailUncondVar X P N))⁻¹
  let ξ : ℕ → ℕ → Ω → ℝ := fun N j ω ↦ c N * X (N + j) ω
  let ℱ_sh : ℕ → Filtration ℕ m₀ := tailShiftFiltration ℱ
  have hξ_mda : IsMartingaleDiffArray ξ ℱ_sh k (fun _ ↦ P) :=
    isMartingaleDiffArray_iff.mpr fun N j _ ↦ by
      have h1 : StronglyMeasurable[ℱ (N + j + 1)] (X (N + j)) ∧ MemLp (X (N + j)) 2 P ∧
          Integrable (X (N + j)) P ∧ P[X (N + j) | ℱ (N + j)] =ᵐ[P] 0 := hX.1 (N + j)
      have hsm : StronglyMeasurable[ℱ_sh N (j + 1)] (ξ N j) := by
        change StronglyMeasurable[ℱ (N + (j + 1))] (fun x ↦ c N * X (N + j) x)
        rw [← Nat.add_assoc]
        exact h1.1.const_mul (c N)
      refine ⟨hsm, h1.2.1.const_mul (c N), h1.2.2.1.const_mul (c N), ?_⟩
      filter_upwards [condExp_smul (μ := P) (c N) (X (N + j)) (ℱ (N + j)), h1.2.2.2] with ω ha hb
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha hb
      change P[c N • X (N + j) | ℱ (N + j)] ω = 0
      rw [ha, hb, mul_zero]
  have hV_k_prob : ∀ η : ℝ, 0 < η →
      Tendsto (fun N ↦ P.real {ω | η ≤ |rowPredictableQuadVar ξ ℱ_sh k (fun _ ↦ P) N ω - v ω|})
        atTop (𝓝 0) := by
    intro η hη
    have htail_q : Tendsto (fun N ↦ P.real
        {ω | η / 2 ≤ |tailPredictableQuadVar X ℱ P N ω / tailUncondVar X P N -
          rowPredictableQuadVar ξ ℱ_sh k (fun _ ↦ P) N ω|}) atTop (𝓝 0) := by
      refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_
        (by simpa only [mul_zero] using hinv_lim.const_mul (η / 2)⁻¹)
      filter_upwards [hs_pos] with N hN_pos
      have hc2 : c N ^ 2 = (tailUncondVar X P N)⁻¹ := by
        dsimp only [c]; rw [inv_pow, Real.sq_sqrt hN_pos.le]
      have hrow_ae : rowPredictableQuadVar ξ ℱ_sh k (fun _ ↦ P) N =ᵐ[P]
          fun ω ↦ (tailUncondVar X P N)⁻¹ *
            rowPredictableQuadVar (fun N' j ↦ X (N' + j)) ℱ_sh k (fun _ ↦ P) N ω := by
        have hall : ∀ j : Fin (k N), ∀ᵐ ω ∂P,
            (P[fun ω' ↦ ξ N j.1 ω' ^ 2 | ℱ_sh N j.1]) ω =
              (tailUncondVar X P N)⁻¹ * (P[fun ω' ↦ X (N + j.1) ω' ^ 2 | ℱ_sh N j.1]) ω :=
          fun j ↦ by
            have hfn : (fun ω' ↦ ξ N j.1 ω' ^ 2) = c N ^ 2 • fun ω' ↦ X (N + j.1) ω' ^ 2 := by
              ext ω'; simp [ξ, mul_pow]
            rw [hfn]
            filter_upwards [condExp_smul (c N ^ 2) (fun ω' ↦ X (N + j.1) ω' ^ 2) (ℱ_sh N j.1)]
              with ω hω
            simpa [Pi.smul_apply, smul_eq_mul, hc2] using hω
        filter_upwards [eventually_all.mpr hall] with ω hω
        rw [rowPredictableQuadVar_def, rowPredictableQuadVar_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
      have hset_le : P.real {ω | η / 2 ≤ |tailPredictableQuadVar X ℱ P N ω / tailUncondVar X P N -
          rowPredictableQuadVar ξ ℱ_sh k (fun _ ↦ P) N ω|} ≤
          P.real {ω | (η / 2) * tailUncondVar X P N ≤
            |infiniteRowPredictableQuadVar (fun N' j ↦ X (N' + j)) ℱ_sh (fun _ ↦ P) N ω -
              rowPredictableQuadVar (fun N' j ↦ X (N' + j)) ℱ_sh k (fun _ ↦ P) N ω|} := by
        refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
        filter_upwards [hrow_ae] with ω hω hle
        have hle' : η / 2 ≤ |(tailUncondVar X P N)⁻¹ *
            (infiniteRowPredictableQuadVar (fun N' j ↦ X (N' + j)) ℱ_sh (fun _ ↦ P) N ω -
              rowPredictableQuadVar (fun N' j ↦ X (N' + j)) ℱ_sh k (fun _ ↦ P) N ω)| := by
          refine hle.trans_eq ?_
          rw [tailPredictableQuadVar_eq_infiniteRowPredictableQuadVar, hω]
          dsimp only [ℱ_sh]; rw [div_eq_inv_mul, ← mul_sub]
        rw [abs_mul, abs_of_pos (inv_pos.mpr hN_pos)] at hle'
        have h1 := (le_inv_mul_iff₀ hN_pos).mp hle'
        rwa [mul_comm] at h1
      refine hset_le.trans ?_
      have hq := hX.infiniteArray.tendsto_measureReal_quadVar_sub_le (k := k) N
        (mul_pos (half_pos hη) hN_pos)
      have heq_inv : ((η / 2) * tailUncondVar X P N)⁻¹ *
          ∑' j, ∫ ω, X (N + (k N + j)) ω ^ 2 ∂P =
          (η / 2)⁻¹ * ((tailUncondVar X P N)⁻¹ * ∑' j, ∫ ω, X (N + (k N + j)) ω ^ 2 ∂P) := by
        rw [mul_inv, mul_assoc]
      refine (hq.trans_eq (by simpa only [Nat.add_assoc] using heq_inv)).trans ?_
      exact mul_le_mul_of_nonneg_left (hk_bd N) (by positivity)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_)
      (by simpa only [add_zero] using htail_q.add (hV_prob (η / 2) (half_pos hη)))
    refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_contra hnot; push Not at hnot
    have htri := abs_sub_le (rowPredictableQuadVar ξ ℱ_sh k (fun _ ↦ P) N ω)
      (tailPredictableQuadVar X ℱ P N ω / tailUncondVar X P N) (v ω)
    rw [abs_sub_comm (rowPredictableQuadVar ξ ℱ_sh k (fun _ ↦ P) N ω)
      (tailPredictableQuadVar X ℱ P N ω / tailUncondVar X P N)] at htri
    linarith [hnot.1, hnot.2]
  have hS_k_prob : ∀ η : ℝ, 0 < η →
      Tendsto (fun N ↦ P.real {ω | η ≤ |(∑ j ∈ Finset.range (k N), ξ N j ω) -
        T_tail N ω / Real.sqrt (tailUncondVar X P N)|}) atTop (𝓝 0) := by
    intro η hη
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_
      (by simpa only [mul_zero] using hinv_lim.const_mul (η ^ 2)⁻¹)
    filter_upwards [hs_pos] with N hN_pos
    let s := tailUncondVar X P N
    have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hN_pos
    have hsub_eq (ω : Ω) : (∑ j ∈ Finset.range (k N), ξ N j ω) - T_tail N ω / Real.sqrt s =
        (Real.sqrt s)⁻¹ * ((∑ j ∈ Finset.range (k N), X (N + j) ω) - T_tail N ω) := by
      dsimp only [ξ, c, s]; rw [← Finset.mul_sum, div_eq_inv_mul, mul_sub]
    have hT_mem : MemLp (T_tail N) 2 P := by
      let S_part : ℕ → Ω → ℝ := fun m ω ↦ ∑ j ∈ Finset.range m, X (N + j) ω
      obtain ⟨m, hm⟩ := ((ENNReal.tendsto_nhds ENNReal.zero_ne_top).mp (hT_lim N) 1
        zero_lt_one).exists
      have hm_top : eLpNorm (S_part m - T_tail N) 2 P < ⊤ := hm.2.trans_lt (by norm_num)
      have heq : T_tail N = S_part m - (S_part m - T_tail N) := by ext ω; simp
      change eLpNorm (T_tail N) 2 P < ⊤; rw [heq]
      exact (eLpNorm_sub_le (f := S_part m) (g := S_part m - T_tail N) (by norm_num)).trans_lt
        (ENNReal.add_lt_top.mpr
          ⟨(memLp_finsetSum _ fun j _ ↦ (hX.1 (N + j)).2.1).eLpNorm_lt_top, hm_top⟩)
    have hdiff_int : Integrable (fun ω ↦
        (T_tail N ω - ∑ j ∈ Finset.range (k N), X (N + j) ω) ^ 2) P :=
      (hT_mem.sub (memLp_finsetSum _ fun j _ ↦ (hX.1 (N + j)).2.1)).integrable_sq
    let E_bad : Set Ω := {ω | η ≤ |(∑ j ∈ Finset.range (k N), ξ N j ω) -
      T_tail N ω / Real.sqrt s|}
    have hEm : NullMeasurableSet E_bad P :=
      nullMeasurableSet_le aemeasurable_const
        (((Finset.aemeasurable_fun_sum _ fun j hj ↦
          (hξ_mda.memLp N (Finset.mem_range.mp hj)).aemeasurable).sub
            ((hT_meas N).div_const _)).norm)
    have hmark : (η ^ 2 * s) * P.real E_bad ≤
        ∫ ω, (T_tail N ω - ∑ j ∈ Finset.range (k N), X (N + j) ω) ^ 2 ∂P := by
      calc (η ^ 2 * s) * P.real E_bad = ∫ _ in E_bad, (η ^ 2 * s) ∂P := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω in E_bad, (T_tail N ω - ∑ j ∈ Finset.range (k N), X (N + j) ω) ^ 2 ∂P :=
            setIntegral_mono_on₀ (integrable_const _) hdiff_int.integrableOn hEm fun ω hω ↦ by
              have h1 : η ≤ |(∑ j ∈ Finset.range (k N), ξ N j ω) - T_tail N ω / Real.sqrt s| := hω
              rw [hsub_eq, abs_mul, abs_of_pos (inv_pos.mpr hsqrt_pos),
                abs_sub_comm] at h1
              have h2 : η * Real.sqrt s ≤ |T_tail N ω - ∑ j ∈ Finset.range (k N), X (N + j) ω| := by
                have h2' := (le_inv_mul_iff₀ hsqrt_pos).mp h1
                rwa [mul_comm] at h2'
              have h3 := pow_le_pow_left₀ (by positivity) h2 2
              rwa [mul_pow, Real.sq_sqrt hN_pos.le, sq_abs] at h3
        _ ≤ ∫ ω, (T_tail N ω - ∑ j ∈ Finset.range (k N), X (N + j) ω) ^ 2 ∂P :=
            setIntegral_le_integral hdiff_int (.of_forall fun _ ↦ sq_nonneg _)
    have htail_bd : ∫ ω, (T_tail N ω - ∑ j ∈ Finset.range (k N), X (N + j) ω) ^ 2 ∂P ≤
        ∑' j, ∫ ω, X (N + (k N + j)) ω ^ 2 ∂P := by
      simpa only [Nat.add_assoc] using
        hX.infiniteArray.integral_sub_partialSum_sq_le (hT_meas N) (hT_lim N) (k N)
    have hdiv1 : P.real E_bad ≤ (η ^ 2)⁻¹ * (s⁻¹ * ∑' j, ∫ ω, X (N + (k N + j)) ω ^ 2 ∂P) := by
      have hp : 0 < η ^ 2 * s := mul_pos (sq_pos_of_pos hη) hN_pos
      calc P.real E_bad ≤ (η ^ 2 * s)⁻¹ * ∑' j, ∫ ω, X (N + (k N + j)) ω ^ 2 ∂P :=
            (le_inv_mul_iff₀ hp).mpr (hmark.trans htail_bd)
        _ = (η ^ 2)⁻¹ * (s⁻¹ * ∑' j, ∫ ω, X (N + (k N + j)) ω ^ 2 ∂P) := by rw [mul_inv, mul_assoc]
    exact hdiv1.trans (mul_le_mul_of_nonneg_left (hk_bd N) (by positivity))
  have hL_trunc : IsCondLindebergArray ξ ℱ_sh k (fun _ ↦ P) := by
    rw [isCondLindebergArray_iff]
    intro ε hε δ hδ
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ (hL ε hε δ hδ)
    filter_upwards [hs_pos] with N hN_pos
    let s := tailUncondVar X P N
    have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hN_pos
    have hc_pos : 0 < c N := inv_pos.mpr hsqrt_pos
    have hc2 : c N ^ 2 = s⁻¹ := by dsimp only [c, s]; rw [inv_pow, Real.sq_sqrt hN_pos.le]
    let gX : ℕ → Ω → ℝ := fun j ω' ↦
      X (N + j) ω' ^ 2 * Set.indicator {ω'' | ε * Real.sqrt s < |X (N + j) ω''|} 1 ω'
    have hgX_int (j : ℕ) : Integrable (gX j) P := by
      have hsm := ((hX.1 (N + j)).1).mono (ℱ.le (N + j + 1))
      refine ((hX.1 (N + j)).2.1).integrable_sq.mono'
        ((hsm.pow 2).aestronglyMeasurable.mul
          ((stronglyMeasurable_const (b := (1 : ℝ))).indicator
            ((continuous_abs.comp_stronglyMeasurable hsm).measurable
              measurableSet_Ioi)).aestronglyMeasurable)
        (.of_forall fun ω ↦ ?_)
      dsimp only [gX]
      by_cases hω : ε * Real.sqrt s < |X (N + j) ω| <;> simp [hω, Real.norm_eq_abs, sq_nonneg]
    have hne : ∑' j, ∫⁻ ω, ‖(P[gX j | ℱ (N + j)]) ω‖ₑ ∂P ≠ ⊤ := by
      have hbd (j : ℕ) : ∫⁻ ω, ‖(P[gX j | ℱ (N + j)]) ω‖ₑ ∂P ≤
          ENNReal.ofReal (∫ ω, X (N + j) ω ^ 2 ∂P) := by
        have hnn : 0 ≤ᵐ[P] P[gX j | ℱ (N + j)] := condExp_nonneg (ae_of_all _ fun ω' ↦
          mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
        rw [← ofReal_integral_norm_eq_lintegral_eNorm integrable_condExp]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ∫ ω, ‖(P[gX j | ℱ (N + j)]) ω‖ ∂P = ∫ ω, (P[gX j | ℱ (N + j)]) ω ∂P :=
              integral_congr_ae (hnn.mono fun _ hω ↦ Real.norm_of_nonneg hω)
          _ = ∫ ω, gX j ω ∂P := integral_condExp (ℱ.le (N + j))
          _ ≤ ∫ ω, X (N + j) ω ^ 2 ∂P :=
              integral_mono (hgX_int j) ((hX.1 (N + j)).2.1).integrable_sq fun ω' ↦ by
                by_cases hω : ε * Real.sqrt s < |X (N + j) ω'| <;> simp [gX, hω, sq_nonneg]
      have hsum_N := hX.2.comp_injective (add_right_injective N)
      have hsum_top : ∑' j, ENNReal.ofReal (∫ ω, X (N + j) ω ^ 2 ∂P) ≠ ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hsum_N]
        exact ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top hsum_top (tsum_le_tsum hbd)
    obtain ⟨hsum_ae, _⟩ := summable_and_integrable_of_tsum_enorm_ne_top
      (fun j ↦ (integrable_condExp : Integrable (P[gX j | ℱ (N + j)]) P).aestronglyMeasurable) hne
    have hall_nn : ∀ᵐ ω ∂P, ∀ j, 0 ≤ (P[gX j | ℱ (N + j)]) ω :=
      ae_all_iff.mpr fun j ↦ condExp_nonneg (ae_of_all _ fun ω' ↦
        mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
    have hall_scale : ∀ j : Fin (k N), ∀ᵐ ω ∂P,
        (P[fun ω' ↦ ξ N j.1 ω' ^ 2 * Set.indicator {ω'' | ε < |ξ N j.1 ω''|} 1 ω' |
          ℱ_sh N j.1]) ω = s⁻¹ * (P[gX j.1 | ℱ (N + j.1)]) ω := fun j ↦ by
      have hset_eq :
          {ω'' : Ω | ε < |ξ N j.1 ω''|} = {ω'' | ε * Real.sqrt s < |X (N + j.1) ω''|} := by
        ext ω''; simp only [Set.mem_ofPred_eq, ξ, abs_mul, abs_of_pos hc_pos, c]
        rw [lt_inv_mul_iff₀ hsqrt_pos, mul_comm]
      have hfn : (fun ω' ↦ ξ N j.1 ω' ^ 2 * Set.indicator {ω'' | ε < |ξ N j.1 ω''|} 1 ω') =
          s⁻¹ • gX j.1 := by
        ext ω'; dsimp only [gX, Pi.smul_apply, smul_eq_mul]; rw [hset_eq]
        by_cases hω : ε * Real.sqrt s < |X (N + j.1) ω'|
        · simp [hω, ξ, mul_pow, hc2]
        · simp [hω]
      change (P[fun ω' ↦ ξ N j.1 ω' ^ 2 * Set.indicator {ω'' | ε < |ξ N j.1 ω''|} 1 ω' |
        ℱ (N + j.1)]) =ᵐ[P] _
      rw [hfn]
      filter_upwards [condExp_smul s⁻¹ (gX j.1) (ℱ (N + j.1))] with ω hω
      simpa [Pi.smul_apply, smul_eq_mul] using hω
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hsum_ae, hall_nn, eventually_all.mpr hall_scale] with ω hω_sum hω_nn hω_sc hle
    have hsum_eq : (∑ j ∈ Finset.range (k N),
        (P[fun ω' ↦ ξ N j ω' ^ 2 * Set.indicator {ω'' | ε < |ξ N j ω''|} 1 ω' | ℱ_sh N j]) ω) =
        s⁻¹ * ∑ j ∈ Finset.range (k N), (P[gX j | ℱ (N + j)]) ω := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj ↦ hω_sc ⟨j, Finset.mem_range.mp hj⟩
    rw [hsum_eq] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left
      (hω_sum.sum_le_tsum (Finset.range (k N)) fun j _ ↦ hω_nn j) (inv_nonneg.mpr hN_pos.le))
  let L_arr : ℝ → ℕ → Ω → ℝ := fun ε N ω ↦ ∑ j ∈ Finset.range (k N),
    (P[fun ω' ↦ ξ N j ω' ^ 2 * Set.indicator {ω'' | ε < |ξ N j ω''|} 1 ω' | ℱ_sh N j]) ω
  obtain ⟨ε_seq, hε_pos, hε_lim, hL_diag⟩ :=
    exists_seq_pos_tendsto_zero_of_condLindeberg_tail L_arr
      (fun ε hε δ hδ ↦ isCondLindebergArray_iff.mp hL_trunc ε hε δ hδ)
  let u_tr : ℕ → ℕ → Ω → ℝ := fun N j ↦ {ω | |ξ N j ω| ≤ ε_seq N}.indicator (ξ N j)
  let r_tr : ℕ → ℕ → Ω → ℝ := fun N j ↦ {ω | ε_seq N < |ξ N j ω|}.indicator (ξ N j)
  let ξ' : ℕ → ℕ → Ω → ℝ := fun N j ω ↦ u_tr N j ω - (P[u_tr N j | ℱ_sh N j]) ω
  let r' : ℕ → ℕ → Ω → ℝ := fun N j ω ↦ ξ N j ω - ξ' N j ω
  have hu_sm (N : ℕ) {j : ℕ} (hj : j < k N) : StronglyMeasurable[ℱ_sh N (j + 1)] (u_tr N j) :=
    (hξ_mda.stronglyMeasurable N hj).indicator
      ((continuous_abs.comp_stronglyMeasurable (hξ_mda.stronglyMeasurable N hj)).measurable
        measurableSet_Iic)
  have hr_sm (N : ℕ) {j : ℕ} (hj : j < k N) : StronglyMeasurable[ℱ_sh N (j + 1)] (r_tr N j) :=
    (hξ_mda.stronglyMeasurable N hj).indicator
      ((continuous_abs.comp_stronglyMeasurable (hξ_mda.stronglyMeasurable N hj)).measurable
        measurableSet_Ioi)
  have hu_mem (N : ℕ) {j : ℕ} (hj : j < k N) : MemLp (u_tr N j) 2 P :=
    (hξ_mda.memLp N hj).mono ((hu_sm N hj).mono ((ℱ_sh N).le (j + 1))).aestronglyMeasurable
      (.of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
  have hr_mem (N : ℕ) {j : ℕ} (hj : j < k N) : MemLp (r_tr N j) 2 P :=
    (hξ_mda.memLp N hj).mono ((hr_sm N hj).mono ((ℱ_sh N).le (j + 1))).aestronglyMeasurable
      (.of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
  have hξ'_mda : IsMartingaleDiffArray ξ' ℱ_sh k (fun _ ↦ P) :=
    isMartingaleDiffArray_iff.mpr fun N j hj ↦ by
      have hm := hu_mem N hj
      have hsm : StronglyMeasurable[ℱ_sh N (j + 1)] (ξ' N j) :=
        (hu_sm N hj).sub (stronglyMeasurable_condExp.mono ((ℱ_sh N).mono (Nat.le_succ j)))
      refine ⟨hsm, hm.sub (hm.condExp one_le_two),
        (hm.integrable one_le_two).sub integrable_condExp, ?_⟩
      refine (condExp_sub (hm.integrable one_le_two) integrable_condExp (ℱ_sh N j)).trans ?_
      filter_upwards [condExp_condExp_of_le (μ := P) (f := u_tr N j) le_rfl ((ℱ_sh N).le j)]
        with ω hω
      simp [Pi.sub_apply, hω]
  have hr'_mda : IsMartingaleDiffArray r' ℱ_sh k (fun _ ↦ P) :=
    isMartingaleDiffArray_iff.mpr fun N j hj ↦ by
      refine ⟨(hξ_mda.stronglyMeasurable N hj).sub (hξ'_mda.stronglyMeasurable N hj),
        (hξ_mda.memLp N hj).sub (hξ'_mda.memLp N hj),
        (hξ_mda.integrable N hj).sub (hξ'_mda.integrable N hj), ?_⟩
      refine (condExp_sub (hξ_mda.integrable N hj) (hξ'_mda.integrable N hj) (ℱ_sh N j)).trans ?_
      filter_upwards [hξ_mda.condExp_ae_eq_zero N hj, hξ'_mda.condExp_ae_eq_zero N hj]
        with ω h1 h2
      simp [Pi.sub_apply, h1, h2]
  have hur_sum (N j : ℕ) : ξ N j = u_tr N j + r_tr N j := by
    ext ω; dsimp only [u_tr, r_tr, Pi.add_apply]
    by_cases hω : |ξ N j ω| ≤ ε_seq N
    · simp [hω, not_lt.mpr hω]
    · simp [hω, lt_of_not_ge hω]
  have hr'_ae (N : ℕ) {j : ℕ} (hj : j < k N) :
      r' N j =ᵐ[P] fun ω ↦ r_tr N j ω - (P[r_tr N j | ℱ_sh N j]) ω := by
    have hadd : P[ξ N j | ℱ_sh N j] =ᵐ[P] P[u_tr N j | ℱ_sh N j] + P[r_tr N j | ℱ_sh N j] := by
      rw [hur_sum N j]
      exact condExp_add ((hu_mem N hj).integrable one_le_two)
        ((hr_mem N hj).integrable one_le_two) (ℱ_sh N j)
    filter_upwards [hξ_mda.condExp_ae_eq_zero N hj, hadd] with ω h0 ha
    have h0' : (P[u_tr N j | ℱ_sh N j]) ω + (P[r_tr N j | ℱ_sh N j]) ω = 0 := ha.symm.trans h0
    dsimp only [r', ξ']; rw [congrFun (hur_sum N j) ω]; dsimp only [Pi.add_apply]; linarith
  have hr'_V_ae (N : ℕ) :
      rowPredictableQuadVar r' ℱ_sh k (fun _ ↦ P) N ≤ᵐ[P] L_arr (ε_seq N) N := by
    have hall : ∀ j : Fin (k N), ∀ᵐ ω ∂P,
        (P[fun ω' ↦ r' N j.1 ω' ^ 2 | ℱ_sh N j.1]) ω ≤
          (P[fun ω' ↦ ξ N j.1 ω' ^ 2 *
            Set.indicator {ω'' | ε_seq N < |ξ N j.1 ω''|} 1 ω' | ℱ_sh N j.1]) ω := fun j ↦ by
      have hsq_eq : P[fun ω' ↦ r' N j.1 ω' ^ 2 | ℱ_sh N j.1] =ᵐ[P]
          P[fun ω' ↦ (r_tr N j.1 ω' - (P[r_tr N j.1 | ℱ_sh N j.1]) ω') ^ 2 | ℱ_sh N j.1] :=
        condExp_congr_ae ((hr'_ae N j.2).mono fun _ hω ↦ by dsimp only; rw [hω])
      have hr_sq : (fun ω' ↦ r_tr N j.1 ω' ^ 2) =
          fun ω' ↦ ξ N j.1 ω' ^ 2 * Set.indicator {ω'' | ε_seq N < |ξ N j.1 ω''|} 1 ω' := by
        ext ω'; by_cases hω' : ε_seq N < |ξ N j.1 ω'| <;> simp [r_tr, hω']
      have hle_ce := condExp_sub_condExp_sq_le_tail (ℱ := ℱ_sh N) j.1 (hr_mem N j.2)
      filter_upwards [hsq_eq, hle_ce] with ω h1 h2
      rw [h1]; exact hr_sq ▸ h2
    filter_upwards [eventually_all.mpr hall] with ω hω
    rw [rowPredictableQuadVar_def]
    exact Finset.sum_le_sum fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
  have hr'_V_prob : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun N ↦ P.real {ω | δ ≤ rowPredictableQuadVar r' ℱ_sh k (fun _ ↦ P) N ω})
        atTop (𝓝 0) := fun δ hδ ↦
    squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun N ↦ ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae
        ((hr'_V_ae N).mono fun _ hω hle ↦ hle.trans hω))) (hL_diag δ hδ)
  have hr'_sum_prob := hr'_mda.tendsto_measureReal_abs_sum_ge_zero hr'_V_prob
  have hξ'_bdd (N : ℕ) (j : ℕ) (_ : j < k N) : ∀ᵐ ω ∂P, |ξ' N j ω| ≤ 2 * ε_seq N := by
    have hub (ω : Ω) : |u_tr N j ω| ≤ ε_seq N := by
      by_cases hω : |ξ N j ω| ≤ ε_seq N <;> simp [u_tr, hω, (hε_pos N).le]
    filter_upwards [ae_bdd_abs_condExp_of_ae_bdd_abs (m := ℱ_sh N j) (.of_forall hub)] with ω hω
    calc |ξ' N j ω| ≤ |u_tr N j ω| + |(P[u_tr N j | ℱ_sh N j]) ω| := abs_sub _ _
      _ ≤ ε_seq N + ε_seq N := add_le_add (hub ω) hω
      _ = 2 * ε_seq N := by ring
  have hξ'_V_prob_on_K : ∀ η : ℝ, 0 < η →
      Tendsto (fun N ↦ P.real {ω | v ω ≤ K ∧
        η ≤ |rowPredictableQuadVar ξ' ℱ_sh k (fun _ ↦ P) N ω - v ω|}) atTop (𝓝 0) := by
    intro η hη
    let c₀ : ℝ := η / (4 * (K + 2))
    have hc₀ : 0 < c₀ := by positivity
    have hV_diff_ae (N : ℕ) : ∀ᵐ ω ∂P,
        |rowPredictableQuadVar ξ' ℱ_sh k (fun _ ↦ P) N ω -
            rowPredictableQuadVar ξ ℱ_sh k (fun _ ↦ P) N ω| ≤
          c₀ * rowPredictableQuadVar ξ ℱ_sh k (fun _ ↦ P) N ω +
            (1 + c₀⁻¹) * rowPredictableQuadVar r' ℱ_sh k (fun _ ↦ P) N ω := by
      have hall : ∀ j : Fin (k N), ∀ᵐ ω ∂P,
          |(P[fun ω' ↦ ξ' N j.1 ω' ^ 2 | ℱ_sh N j.1]) ω -
              (P[fun ω' ↦ ξ N j.1 ω' ^ 2 | ℱ_sh N j.1]) ω| ≤
            c₀ * (P[fun ω' ↦ ξ N j.1 ω' ^ 2 | ℱ_sh N j.1]) ω +
              (1 + c₀⁻¹) * (P[fun ω' ↦ r' N j.1 ω' ^ 2 | ℱ_sh N j.1]) ω :=
        fun j ↦ abs_condExp_sq_sub_le_tail (ℱ_sh N) j.1
          (hξ_mda.memLp N j.2) (hξ'_mda.memLp N j.2) hc₀
      filter_upwards [eventually_all.mpr hall] with ω hω
      rw [rowPredictableQuadVar_def, rowPredictableQuadVar_def, rowPredictableQuadVar_def,
        ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩)
    have hsum_lim : Tendsto (fun N ↦
        P.real {ω | min 1 (η / 4) ≤ |rowPredictableQuadVar ξ ℱ_sh k (fun _ ↦ P) N ω - v ω|} +
          P.real {ω | η / (4 * (1 + c₀⁻¹)) ≤ rowPredictableQuadVar r' ℱ_sh k (fun _ ↦ P) N ω})
        atTop (𝓝 0) := by
      simpa only [add_zero] using
        (hV_k_prob (min 1 (η / 4)) (lt_min zero_lt_one (by positivity))).add
          (hr'_V_prob (η / (4 * (1 + c₀⁻¹))) (by positivity))
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_) hsum_lim
    have hsub_ae : {ω | v ω ≤ K ∧
        η ≤ |rowPredictableQuadVar ξ' ℱ_sh k (fun _ ↦ P) N ω - v ω|} ≤ᵐ[P]
        ({ω | min 1 (η / 4) ≤ |rowPredictableQuadVar ξ ℱ_sh k (fun _ ↦ P) N ω - v ω|} ∪
          {ω | η / (4 * (1 + c₀⁻¹)) ≤ rowPredictableQuadVar r' ℱ_sh k (fun _ ↦ P) N ω}) := by
      filter_upwards [hV_diff_ae N] with ω hdiff ⟨hvK, hω⟩
      by_contra hnot
      rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq] at hnot
      push Not at hnot
      have h1 : |rowPredictableQuadVar ξ ℱ_sh k (fun _ ↦ P) N ω - v ω| < 1 :=
        hnot.1.trans_le (min_le_left _ _)
      have h2 : |rowPredictableQuadVar ξ ℱ_sh k (fun _ ↦ P) N ω - v ω| < η / 4 :=
        hnot.1.trans_le (min_le_right _ _)
      have hV_le : rowPredictableQuadVar ξ ℱ_sh k (fun _ ↦ P) N ω ≤ K + 1 := by
        linarith [(abs_lt.mp h1).2]
      have hcV : c₀ * rowPredictableQuadVar ξ ℱ_sh k (fun _ ↦ P) N ω ≤ η / 4 := by
        calc c₀ * rowPredictableQuadVar ξ ℱ_sh k (fun _ ↦ P) N ω ≤ c₀ * (K + 2) :=
              mul_le_mul_of_nonneg_left (by linarith) hc₀.le
          _ = η / 4 := by dsimp [c₀]; field_simp
      have hcr' : (1 + c₀⁻¹) * rowPredictableQuadVar r' ℱ_sh k (fun _ ↦ P) N ω ≤ η / 4 := by
        have hp : 0 < 1 + c₀⁻¹ := by positivity
        calc (1 + c₀⁻¹) * rowPredictableQuadVar r' ℱ_sh k (fun _ ↦ P) N ω
            ≤ (1 + c₀⁻¹) * (η / (4 * (1 + c₀⁻¹))) := mul_le_mul_of_nonneg_left hnot.2.le hp.le
          _ = η / 4 := by field_simp [hp.ne']
      have htri := abs_sub_le (rowPredictableQuadVar ξ' ℱ_sh k (fun _ ↦ P) N ω)
        (rowPredictableQuadVar ξ ℱ_sh k (fun _ ↦ P) N ω) (v ω)
      linarith [hdiff]
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)).trans
      (measureReal_union_le _ _)
  let v₀ : ℕ → ℕ → Ω → ℝ := fun N j ω ↦
    max 0 ((P[fun ω' ↦ ξ' N j ω' ^ 2 | ℱ_sh N j]) ω)
  have hv₀_sm (N j : ℕ) : StronglyMeasurable[ℱ_sh N j] (v₀ N j) :=
    (continuous_const.max continuous_id).comp_stronglyMeasurable stronglyMeasurable_condExp
  have hv₀_nn (N j : ℕ) (ω : Ω) : 0 ≤ v₀ N j ω := le_max_left _ _
  have hv₀_ae (N j : ℕ) : v₀ N j =ᵐ[P] P[fun ω' ↦ ξ' N j ω' ^ 2 | ℱ_sh N j] :=
    (condExp_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)).mono fun _ hω ↦ max_eq_right hω
  let H : ℕ → ℕ → Ω → ℝ := fun N j ω ↦
    if ∑ r ∈ Finset.range (j + 1), v₀ N r ω ≤ K + 2 then 1 else 0
  have hH_sm (N j : ℕ) : StronglyMeasurable[ℱ_sh N j] (H N j) := by
    have hs : MeasurableSet[ℱ_sh N j] {ω | ∑ r ∈ Finset.range (j + 1), v₀ N r ω ≤ K + 2} :=
      (Finset.stronglyMeasurable_fun_sum _ fun r hr ↦
        (hv₀_sm N r).mono ((ℱ_sh N).mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))).measurable
        measurableSet_Iic
    have heq : H N j =
        {ω | ∑ r ∈ Finset.range (j + 1), v₀ N r ω ≤ K + 2}.indicator (fun _ ↦ 1) := by
      ext ω; by_cases hω : ∑ r ∈ Finset.range (j + 1), v₀ N r ω ≤ K + 2 <;> simp [H, hω]
    rw [heq]; exact (@stronglyMeasurable_const _ _ (ℱ_sh N j) _ _).indicator hs
  have hH_abs (N j : ℕ) (ω : Ω) : |H N j ω| ≤ 1 := by
    by_cases hω : ∑ r ∈ Finset.range (j + 1), v₀ N r ω ≤ K + 2 <;> simp [H, hω]
  have hH_sq (N j : ℕ) (ω : Ω) : H N j ω ^ 2 = H N j ω := by
    by_cases hω : ∑ r ∈ Finset.range (j + 1), v₀ N r ω ≤ K + 2 <;> simp [H, hω]
  let ξ_t : ℕ → ℕ → Ω → ℝ := fun N j ω ↦ H N j ω * ξ' N j ω
  let v_t : ℕ → ℕ → Ω → ℝ := fun N j ω ↦ H N j ω * v₀ N j ω
  have hξt_mda : IsMartingaleDiffArray ξ_t ℱ_sh k (fun _ ↦ P) :=
    hξ'_mda.bdd_mul (fun N j _ ↦ hH_sm N j) (fun N j _ ↦ ⟨1, hH_abs N j⟩)
  have hvt_sm (N j : ℕ) : StronglyMeasurable[ℱ_sh N j] (v_t N j) :=
    (hH_sm N j).mul (hv₀_sm N j)
  have hvt_ae (N : ℕ) (j : ℕ) (hj : j < k N) :
      v_t N j =ᵐ[P] P[fun ω' ↦ ξ_t N j ω' ^ 2 | ℱ_sh N j] := by
    filter_upwards [hξ'_mda.condExp_bdd_mul_sq_ae_eq hj (hH_sm N j) (hH_abs N j),
      hv₀_ae N j] with ω h1 h2
    dsimp only [v_t, ξ_t] at h1 ⊢; rw [h1, hH_sq, h2]
  have hVt_bounds (N : ℕ) (ω : Ω) :
      0 ≤ ∑ j ∈ Finset.range (k N), v_t N j ω ∧
        ∑ j ∈ Finset.range (k N), v_t N j ω ≤ K + 2 := by
    refine ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (hv₀_nn N j ω), ?_⟩
    · by_cases hω : ∑ r ∈ Finset.range (j + 1), v₀ N r ω ≤ K + 2 <;> simp [H, hω]
    · have hrec : ∀ m : ℕ, ∑ j ∈ Finset.range m, H N j ω * v₀ N j ω ≤ K + 2 := by
        intro m; induction m with
        | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
        | succ m ih =>
          by_cases hlast : ∑ r ∈ Finset.range (m + 1), v₀ N r ω ≤ K + 2
          · refine (Finset.sum_le_sum fun j hj ↦ ?_).trans hlast
            have hsub : ∑ r ∈ Finset.range (j + 1), v₀ N r ω ≤ K + 2 :=
              (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))
                fun r _ _ ↦ hv₀_nn N r ω).trans hlast
            simp [H, hsub]
          · rw [Finset.sum_range_succ]
            have hHm : H N m ω = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hlast
            rw [hHm, zero_mul, add_zero]
            exact ih
      exact hrec (k N)
  have hξt_bdd (N : ℕ) (j : ℕ) (hj : j < k N) : ∀ᵐ ω ∂P, |ξ_t N j ω| ≤ 2 * ε_seq N := by
    filter_upwards [hξ'_bdd N j hj] with ω hω
    calc |H N j ω * ξ' N j ω| = |H N j ω| * |ξ' N j ω| := abs_mul _ _
      _ ≤ 1 * (2 * ε_seq N) := mul_le_mul (hH_abs N j ω) hω (abs_nonneg _) zero_le_one
      _ = 2 * ε_seq N := one_mul _
  have hstop_compl_prob : Tendsto (fun N ↦ P.real
      {ω | v ω ≤ K ∧ K + 2 < ∑ r ∈ Finset.range (k N), v₀ N r ω}) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_) (hξ'_V_prob_on_K 1 zero_lt_one)
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    have hall : ∀ j : Fin (k N), ∀ᵐ ω ∂P,
        v₀ N j.1 ω = (P[fun ω' ↦ ξ' N j.1 ω' ^ 2 | ℱ_sh N j.1]) ω := fun j ↦ hv₀_ae N j.1
    filter_upwards [eventually_all.mpr hall] with ω hω ⟨hvK, hgt⟩
    refine ⟨hvK, ?_⟩
    have hsum_eq : ∑ r ∈ Finset.range (k N), v₀ N r ω =
        rowPredictableQuadVar ξ' ℱ_sh k (fun _ ↦ P) N ω := by
      rw [rowPredictableQuadVar_def]
      exact Finset.sum_congr rfl fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
    rw [← hsum_eq]; exact le_abs.mpr (Or.inl (by linarith))
  refine ⟨k, fun N ↦ 2 * ε_seq N, ξ_t, v_t, fun N ↦ mul_nonneg zero_le_two (hε_pos N).le,
    by simpa only [mul_zero] using hε_lim.const_mul 2,
    hξt_mda, hvt_sm, hvt_ae, hξt_bdd, hVt_bounds, fun η hη ↦ ?_, fun η hη ↦ ?_⟩
  · have h3_lim : Tendsto (fun N ↦
        P.real {ω | v ω ≤ K ∧ K + 2 < ∑ r ∈ Finset.range (k N), v₀ N r ω} +
          (P.real {ω | η / 2 ≤ |∑ j ∈ Finset.range (k N), r' N j ω|} +
            P.real {ω | η / 2 ≤ |(∑ j ∈ Finset.range (k N), ξ N j ω) -
              T_tail N ω / Real.sqrt (tailUncondVar X P N)|})) atTop (𝓝 0) := by
      simpa only [add_zero] using hstop_compl_prob.add
        ((hr'_sum_prob (η / 2) (half_pos hη)).add (hS_k_prob (η / 2) (half_pos hη)))
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_) h3_lim
    have hsub : {ω | v ω ≤ K ∧ η ≤ |(∑ j ∈ Finset.range (k N), ξ_t N j ω) -
        T_tail N ω / Real.sqrt (tailUncondVar X P N)|} ⊆
        {ω | v ω ≤ K ∧ K + 2 < ∑ r ∈ Finset.range (k N), v₀ N r ω} ∪
          ({ω | η / 2 ≤ |∑ j ∈ Finset.range (k N), r' N j ω|} ∪
            {ω | η / 2 ≤ |(∑ j ∈ Finset.range (k N), ξ N j ω) -
              T_tail N ω / Real.sqrt (tailUncondVar X P N)|}) := by
      intro ω ⟨hvK, hω⟩
      by_cases hA : ∑ r ∈ Finset.range (k N), v₀ N r ω ≤ K + 2
      · right
        have hSt : ∑ j ∈ Finset.range (k N), ξ_t N j ω = ∑ j ∈ Finset.range (k N), ξ' N j ω :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hle : ∑ r ∈ Finset.range (j + 1), v₀ N r ω ≤ K + 2 :=
              (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))
                fun _ _ _ ↦ hv₀_nn N _ ω).trans hA
            simp [ξ_t, H, hle]
        have hr_sum : (∑ j ∈ Finset.range (k N), ξ N j ω) -
            ∑ j ∈ Finset.range (k N), ξ' N j ω = ∑ j ∈ Finset.range (k N), r' N j ω := by
          rw [← Finset.sum_sub_distrib]
        rw [hSt] at hω
        by_contra hnot
        rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq] at hnot
        push Not at hnot
        have htri := abs_sub_le (∑ j ∈ Finset.range (k N), ξ' N j ω)
          (∑ j ∈ Finset.range (k N), ξ N j ω)
          (T_tail N ω / Real.sqrt (tailUncondVar X P N))
        rw [abs_sub_comm (∑ j ∈ Finset.range (k N), ξ' N j ω)
          (∑ j ∈ Finset.range (k N), ξ N j ω), hr_sum] at htri
        linarith [hnot.1, hnot.2]
      · exact Or.inl ⟨hvK, lt_of_not_ge hA⟩
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      (add_le_add_right (measureReal_union_le _ _) _))
  · have h2_lim : Tendsto (fun N ↦
        P.real {ω | v ω ≤ K ∧ K + 2 < ∑ r ∈ Finset.range (k N), v₀ N r ω} +
          P.real {ω | v ω ≤ K ∧ η ≤ |rowPredictableQuadVar ξ' ℱ_sh k (fun _ ↦ P) N ω - v ω|})
        atTop (𝓝 0) := by
      simpa only [add_zero] using hstop_compl_prob.add (hξ'_V_prob_on_K η hη)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_) h2_lim
    have hall (N : ℕ) : ∀ j : Fin (k N), ∀ᵐ ω ∂P,
        v₀ N j.1 ω = (P[fun ω' ↦ ξ' N j.1 ω' ^ 2 | ℱ_sh N j.1]) ω := fun j ↦ hv₀_ae N j.1
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans
      (measureReal_union_le _ _)
    filter_upwards [eventually_all.mpr (hall N)] with ω hω ⟨hvK, hge⟩
    by_cases hA : ∑ r ∈ Finset.range (k N), v₀ N r ω ≤ K + 2
    · right; refine ⟨hvK, ?_⟩
      have hVt_eq : ∑ j ∈ Finset.range (k N), v_t N j ω =
          rowPredictableQuadVar ξ' ℱ_sh k (fun _ ↦ P) N ω := by
        rw [rowPredictableQuadVar_def]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hle : ∑ r ∈ Finset.range (j + 1), v₀ N r ω ≤ K + 2 :=
          (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))
            fun _ _ _ ↦ hv₀_nn N _ ω).trans hA
        simp [v_t, H, hle, hω ⟨j, Finset.mem_range.mp hj⟩]
      rwa [← hVt_eq]
    · exact Or.inl ⟨hvK, lt_of_not_ge hA⟩

end TailSumTruncation
end ProbabilityTheory

