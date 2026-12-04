module

public import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg
public import PaperLib.Probability.Martingale.ConvexComposition

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Infinite-Horizon Martingale Difference Arrays and Central Limit Theorems

This module develops square-integrable one-sided infinite martingale difference arrays across
row-dependent probability spaces `(Ω n, P n)`:

1. **Infinite martingale difference arrays and `L²`/a.s. convergence**:
   `ProbabilityTheory.IsInfiniteMartingaleDiffArray`, predictable and unconditional infinite row
   variances (`ProbabilityTheory.infiniteRowPredictableQuadVar`,
   `ProbabilityTheory.infiniteRowUncondVar`), `P n`-a.e. summability and `L¹`-integrability of
   `infiniteRowPredictableQuadVar`, partial-sum martingales and uniform `L²` bounds, almost-sure
   and `L²` convergence to `ℱ.limitProcess` via
   `MeasureTheory.Martingale.tendsto_eLpNorm_limitProcess_of_eLpNorm_bdd`, and quantitative tail
   `L²` and probability bounds (`integral_sub_partialSum_sq_le`,
   `tendsto_measureReal_quadVar_sub_le`).
2. **Conditional and unconditional Lindeberg infinite-array CLTs**: truncation reduction to
   `ProbabilityTheory.IsMartingaleDiffArray.tendstoInDistribution_sum_of_condLindeberg` yields the
   **conditional-Lindeberg infinite martingale array CLT** (`app:th:infinite_array_clt`:
   `tendstoInDistribution_of_condLindeberg` and
   `tendstoInDistribution_limitProcess_of_condLindeberg`), and row normalization + Markov–Tonelli +
   Slutsky scaling give the **unconditional-Lindeberg normalized and self-normalized infinite array
   CLTs** (`app:th:array_clt_final`: `tendstoInDistribution_div_sqrt_of_uncondLindeberg` and
   `tendstoInDistribution_div_sqrt_quadVar_of_uncondLindeberg`).
3. **Non-vacuity witness**: an explicit geometrically weighted independent Rademacher infinite-sum
   martingale array witness on `(ℕ → ℝ)`.

## Main declarations

* `ProbabilityTheory.IsInfiniteMartingaleDiffArray`,
  `ProbabilityTheory.isInfiniteMartingaleDiffArray_def`,
  `ProbabilityTheory.isInfiniteMartingaleDiffArray_iff`,
  `ProbabilityTheory.infiniteRowPredictableQuadVar`,
  `ProbabilityTheory.infiniteRowUncondVar`: definitions and unfolding/projection API.
* `IsInfiniteMartingaleDiffArray.summable_and_integrable_infiniteRowPredictableQuadVar`,
  `IsInfiniteMartingaleDiffArray.tendsto_measureReal_quadVar_sub_le`,
  `IsInfiniteMartingaleDiffArray.martingale_partialSum`,
  `IsInfiniteMartingaleDiffArray.eLpNorm_partialSum_le`,
  `IsInfiniteMartingaleDiffArray.tendsto_and_ae_limitProcess`,
  `IsInfiniteMartingaleDiffArray.integral_sub_partialSum_sq_le`:
  quadratic-variation integrability, martingale partial sums, `L²`/a.s. limits, and tail bounds.
* `IsInfiniteMartingaleDiffArray.tendstoInDistribution_of_condLindeberg`,
  `IsInfiniteMartingaleDiffArray.tendstoInDistribution_limitProcess_of_condLindeberg`,
  `IsInfiniteMartingaleDiffArray.tendstoInDistribution_div_sqrt_of_uncondLindeberg`,
  `IsInfiniteMartingaleDiffArray.tendstoInDistribution_div_sqrt_quadVar_of_uncondLindeberg`:
  infinite martingale difference array central limit theorems (conditional and unconditional
  Lindeberg, deterministic and predictable quadratic-variation normalization).
* `ProbabilityTheory.exists_infiniteMartingaleDiffArray_rademacher_witness`: non-vacuity witness
  on `(ℕ → ℝ)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section InfiniteMartingaleDef

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}

/-- A **square-integrable one-sided infinite martingale difference array**: for each row `n : ℕ`
and step `j : ℕ`, `ξ n j` is strongly `ℱ n (j + 1)`-measurable, belongs to `L²(P n) ∩ L¹(P n)`,
satisfies `(P n)[ξ n j | ℱ n j] =ᵐ[P n] 0`, and the infinite series of unconditional second moments
`∑' j, ∫ ω, ξ n j ω ^ 2 ∂P n` converges for every `n`. -/
def IsInfiniteMartingaleDiffArray (ξ : (n : ℕ) → ℕ → Ω n → ℝ)
    (ℱ : (n : ℕ) → Filtration ℕ (mΩ n)) (P : (n : ℕ) → Measure (Ω n)) : Prop :=
  (∀ n j, StronglyMeasurable[ℱ n (j + 1)] (ξ n j) ∧ MemLp (ξ n j) 2 (P n) ∧
    Integrable (ξ n j) (P n) ∧ (P n)[ξ n j | ℱ n j] =ᵐ[P n] 0) ∧
    (∀ n, Summable (fun j ↦ ∫ ω, ξ n j ω ^ 2 ∂P n))

/-- Definitional unfolding of `ProbabilityTheory.IsInfiniteMartingaleDiffArray`. -/
theorem isInfiniteMartingaleDiffArray_def (ξ : (n : ℕ) → ℕ → Ω n → ℝ)
    (ℱ : (n : ℕ) → Filtration ℕ (mΩ n)) (P : (n : ℕ) → Measure (Ω n)) :
    IsInfiniteMartingaleDiffArray ξ ℱ P =
      ((∀ n j, StronglyMeasurable[ℱ n (j + 1)] (ξ n j) ∧ MemLp (ξ n j) 2 (P n) ∧
        Integrable (ξ n j) (P n) ∧ (P n)[ξ n j | ℱ n j] =ᵐ[P n] 0) ∧
        (∀ n, Summable (fun j ↦ ∫ ω, ξ n j ω ^ 2 ∂P n))) := by rfl

/-- Equivalence characterization of `ProbabilityTheory.IsInfiniteMartingaleDiffArray`. -/
@[simp, grind =]
theorem isInfiniteMartingaleDiffArray_iff {ξ : (n : ℕ) → ℕ → Ω n → ℝ}
    {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {P : (n : ℕ) → Measure (Ω n)} :
    IsInfiniteMartingaleDiffArray ξ ℱ P ↔
      (∀ n j, StronglyMeasurable[ℱ n (j + 1)] (ξ n j) ∧ MemLp (ξ n j) 2 (P n) ∧
        Integrable (ξ n j) (P n) ∧ (P n)[ξ n j | ℱ n j] =ᵐ[P n] 0) ∧
        (∀ n, Summable (fun j ↦ ∫ ω, ξ n j ω ^ 2 ∂P n)) := by rfl

/-- Restricting an infinite martingale difference array to any finite row horizon `k : ℕ → ℕ`
produces a finite-horizon `IsMartingaleDiffArray`. -/
theorem IsInfiniteMartingaleDiffArray.restrict {ξ : (n : ℕ) → ℕ → Ω n → ℝ}
    {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {P : (n : ℕ) → Measure (Ω n)}
    (hξ : IsInfiniteMartingaleDiffArray ξ ℱ P) (k : ℕ → ℕ) :
    IsMartingaleDiffArray ξ ℱ k P :=
  isMartingaleDiffArray_iff.mpr fun n j _ ↦ hξ.1 n j

/-- Every entry `ξ n j` of an infinite martingale difference array is strongly
`ℱ n (j + 1)`-measurable. -/
theorem IsInfiniteMartingaleDiffArray.stronglyMeasurable {ξ : (n : ℕ) → ℕ → Ω n → ℝ}
    {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {P : (n : ℕ) → Measure (Ω n)}
    (hξ : IsInfiniteMartingaleDiffArray ξ ℱ P) (n j : ℕ) :
    StronglyMeasurable[ℱ n (j + 1)] (ξ n j) := (hξ.1 n j).1

/-- Every entry `ξ n j` of an infinite martingale difference array belongs to `L²(P n)`. -/
theorem IsInfiniteMartingaleDiffArray.memLp {ξ : (n : ℕ) → ℕ → Ω n → ℝ}
    {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {P : (n : ℕ) → Measure (Ω n)}
    (hξ : IsInfiniteMartingaleDiffArray ξ ℱ P) (n j : ℕ) : MemLp (ξ n j) 2 (P n) := (hξ.1 n j).2.1

/-- Every entry `ξ n j` of an infinite martingale difference array is `(P n)`-integrable. -/
theorem IsInfiniteMartingaleDiffArray.integrable {ξ : (n : ℕ) → ℕ → Ω n → ℝ}
    {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {P : (n : ℕ) → Measure (Ω n)}
    (hξ : IsInfiniteMartingaleDiffArray ξ ℱ P) (n j : ℕ) : Integrable (ξ n j) (P n) :=
  (hξ.1 n j).2.2.1

/-- Every entry `ξ n j` of an infinite martingale difference array has `ℱ n j`-conditional
expectation zero a.e. -/
theorem IsInfiniteMartingaleDiffArray.condExp_ae_eq_zero {ξ : (n : ℕ) → ℕ → Ω n → ℝ}
    {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {P : (n : ℕ) → Measure (Ω n)}
    (hξ : IsInfiniteMartingaleDiffArray ξ ℱ P) (n j : ℕ) : (P n)[ξ n j | ℱ n j] =ᵐ[P n] 0 :=
  (hξ.1 n j).2.2.2

/-- Every row of an infinite martingale difference array has summable second moments. -/
theorem IsInfiniteMartingaleDiffArray.summable_integral_sq {ξ : (n : ℕ) → ℕ → Ω n → ℝ}
    {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {P : (n : ℕ) → Measure (Ω n)}
    (hξ : IsInfiniteMartingaleDiffArray ξ ℱ P) (n : ℕ) :
    Summable (fun j ↦ ∫ ω, ξ n j ω ^ 2 ∂P n) := hξ.2 n

/-- **Infinite row predictable quadratic variation**:
`V_n^2(ω) = ∑' j, ((P n)[fun ω' ↦ ξ n j ω' ^ 2 | ℱ n j]) ω`. -/
noncomputable def infiniteRowPredictableQuadVar (ξ : (n : ℕ) → ℕ → Ω n → ℝ)
    (ℱ : (n : ℕ) → Filtration ℕ (mΩ n)) (P : (n : ℕ) → Measure (Ω n)) (n : ℕ) (ω : Ω n) : ℝ :=
  ∑' j, ((P n)[fun ω' ↦ ξ n j ω' ^ 2 | ℱ n j]) ω

/-- Definitional unfolding of `ProbabilityTheory.infiniteRowPredictableQuadVar`. -/
theorem infiniteRowPredictableQuadVar_def (ξ : (n : ℕ) → ℕ → Ω n → ℝ)
    (ℱ : (n : ℕ) → Filtration ℕ (mΩ n)) (P : (n : ℕ) → Measure (Ω n)) (n : ℕ) (ω : Ω n) :
    infiniteRowPredictableQuadVar ξ ℱ P n ω =
      ∑' j, ((P n)[fun ω' ↦ ξ n j ω' ^ 2 | ℱ n j]) ω := by rfl

/-- **Infinite row unconditional variance**:
`s_n^2 = ∑' j, ∫ ω, ξ n j ω ^ 2 ∂P n`. -/
noncomputable def infiniteRowUncondVar (ξ : (n : ℕ) → ℕ → Ω n → ℝ)
    (P : (n : ℕ) → Measure (Ω n)) (n : ℕ) : ℝ :=
  ∑' j, ∫ ω, ξ n j ω ^ 2 ∂P n

/-- Definitional unfolding of `ProbabilityTheory.infiniteRowUncondVar`. -/
theorem infiniteRowUncondVar_def (ξ : (n : ℕ) → ℕ → Ω n → ℝ)
    (P : (n : ℕ) → Measure (Ω n)) (n : ℕ) :
    infiniteRowUncondVar ξ P n = ∑' j, ∫ ω, ξ n j ω ^ 2 ∂P n := by rfl

/-- `infiniteRowUncondVar` is always nonnegative. -/
theorem infiniteRowUncondVar_nonneg (ξ : (n : ℕ) → ℕ → Ω n → ℝ)
    (P : (n : ℕ) → Measure (Ω n)) (n : ℕ) : 0 ≤ infiniteRowUncondVar ξ P n :=
  tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

end InfiniteMartingaleDef

section InfiniteMartingaleConvergence

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}

private lemma lintegral_tsum_enorm_ne_top_of_condExp_sq {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀}
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {ξ : ℕ → Ω₀ → ℝ} (hsum : Summable (fun j ↦ ∫ ω, ξ j ω ^ 2 ∂μ)) :
    ∑' j : ℕ, ∫⁻ ω, ‖((μ)[fun ω' ↦ ξ j ω' ^ 2 | ℱ j]) ω‖ₑ ∂μ ≠ ⊤ := by
  have heq (j : ℕ) : ∫⁻ ω, ‖((μ)[fun ω' ↦ ξ j ω' ^ 2 | ℱ j]) ω‖ₑ ∂μ =
      ENNReal.ofReal (∫ ω, ξ j ω ^ 2 ∂μ) := by
    have hint : Integrable ((μ)[fun ω' ↦ ξ j ω' ^ 2 | ℱ j]) μ := integrable_condExp
    have hnn : 0 ≤ᵐ[μ] ((μ)[fun ω' ↦ ξ j ω' ^ 2 | ℱ j]) :=
      condExp_nonneg (.of_forall fun _ ↦ sq_nonneg _)
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hint]
    have habs : (fun ω ↦ ‖((μ)[fun ω' ↦ ξ j ω' ^ 2 | ℱ j]) ω‖) =ᵐ[μ]
        ((μ)[fun ω' ↦ ξ j ω' ^ 2 | ℱ j]) :=
      hnn.mono fun ω hω ↦ Real.norm_of_nonneg hω
    rw [integral_congr_ae habs, integral_condExp (ℱ.le j)]
  simp_rw [heq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hsum]
  exact ENNReal.ofReal_ne_top

private lemma summable_of_tsum_enorm_ne_top {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀}
    {μ : Measure Ω₀} {g : ℕ → Ω₀ → ℝ} (hg_m : ∀ j, AEStronglyMeasurable (g j) μ)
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

private lemma eLpNorm_two_eq_ofReal_integral_sq {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀}
    {μ : Measure Ω₀} {f : Ω₀ → ℝ} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (Real.sqrt (∫ ω, f ω ^ 2 ∂μ)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  have hsq : ∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ ω, f ω ^ 2 ∂μ) := by
    have h1 : (fun ω ↦ ‖f ω‖ₑ ^ (2 : ℝ)) = fun ω ↦ ‖f ω ^ 2‖ₑ := by
      ext ω; rw [ENNReal.rpow_two, eNorm_pow]
    rw [h1, ← ofReal_integral_norm_eq_lintegral_eNorm hf.integrable_sq]
    congr 1; exact integral_congr_ae (.of_forall fun ω ↦ Real.norm_of_nonneg (sq_nonneg _))
  have hnn : 0 ≤ ∫ ω, f ω ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  rw [hsq, one_div, Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hnn (by positivity)]
  norm_num

/-- For an infinite martingale difference array, the conditional variance series
`∑' j, ((P n)[ξ n j ^ 2 | ℱ n j]) ω` is `P n`-a.e. summable and integrable, with expectation
`infiniteRowUncondVar ξ P n`. -/
theorem IsInfiniteMartingaleDiffArray.summable_and_integrable_infiniteRowPredictableQuadVar
    {ξ : (n : ℕ) → ℕ → Ω n → ℝ} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (hξ : IsInfiniteMartingaleDiffArray ξ ℱ P) (n : ℕ) :
    (∀ᵐ ω ∂P n, Summable (fun j ↦ ((P n)[fun ω' ↦ ξ n j ω' ^ 2 | ℱ n j]) ω)) ∧
      Integrable (infiniteRowPredictableQuadVar ξ ℱ P n) (P n) ∧
      ∫ ω, infiniteRowPredictableQuadVar ξ ℱ P n ω ∂P n = infiniteRowUncondVar ξ P n := by
  have hne := lintegral_tsum_enorm_ne_top_of_condExp_sq (ℱ := ℱ n) (hξ.2 n)
  obtain ⟨hsum, hint⟩ := summable_of_tsum_enorm_ne_top
    (fun j ↦ (integrable_condExp :
      Integrable ((P n)[fun ω' ↦ ξ n j ω' ^ 2 | ℱ n j]) (P n)).aestronglyMeasurable)
    hne
  refine ⟨hsum, hint, ?_⟩
  change ∫ ω, ∑' j, ((P n)[fun ω' ↦ ξ n j ω' ^ 2 | ℱ n j]) ω ∂P n = infiniteRowUncondVar ξ P n
  rw [integral_tsum (fun j ↦ integrable_condExp.aestronglyMeasurable) hne, infiniteRowUncondVar_def]
  exact tsum_congr fun j ↦ integral_condExp ((ℱ n).le j)

/-- Tail-sum convergence in probability of `rowPredictableQuadVar` to
`infiniteRowPredictableQuadVar` for an infinite martingale difference array under any truncation
`k : ℕ → ℕ` whose tail energy tends to zero. -/
theorem IsInfiniteMartingaleDiffArray.tendsto_measureReal_quadVar_sub_le
    {ξ : (n : ℕ) → ℕ → Ω n → ℝ} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (hξ : IsInfiniteMartingaleDiffArray ξ ℱ P) {k : ℕ → ℕ} (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (P n).real {ω | δ ≤ |infiniteRowPredictableQuadVar ξ ℱ P n ω -
        rowPredictableQuadVar ξ ℱ k P n ω|} ≤
      δ⁻¹ * ∑' j, ∫ ω, ξ n (k n + j) ω ^ 2 ∂P n := by
  let g : ℕ → Ω n → ℝ := fun j ω ↦ ((P n)[fun ω' ↦ ξ n j ω' ^ 2 | ℱ n j]) ω
  have hg_nn (j : ℕ) : ∀ᵐ ω ∂P n, 0 ≤ g j ω :=
    condExp_nonneg (.of_forall fun _ ↦ sq_nonneg _)
  have hsum_full := (hξ.summable_and_integrable_infiniteRowPredictableQuadVar n).1
  have htail_sum : Summable (fun j ↦ ∫ ω, ξ n (k n + j) ω ^ 2 ∂P n) :=
    (hξ.2 n).comp_injective (add_right_injective (k n))
  let ℱ_shift : Filtration ℕ (mΩ n) :=
    ⟨fun j ↦ ℱ n (k n + j), fun _ _ hij ↦ (ℱ n).mono (Nat.add_le_add_left hij _),
      fun j ↦ (ℱ n).le _⟩
  have htail_hne : ∑' j, ∫⁻ ω, ‖g (k n + j) ω‖ₑ ∂P n ≠ ⊤ :=
    lintegral_tsum_enorm_ne_top_of_condExp_sq (ℱ := ℱ_shift) htail_sum
  have hdiff_ae : (fun ω ↦ |infiniteRowPredictableQuadVar ξ ℱ P n ω -
        rowPredictableQuadVar ξ ℱ k P n ω|) =ᵐ[P n] fun ω ↦ ∑' j, g (k n + j) ω := by
    have hall : ∀ᵐ ω ∂P n, ∀ j, 0 ≤ g j ω := ae_all_iff.mpr hg_nn
    filter_upwards [hsum_full, hall] with ω hω hnn
    have hsplit : ∑' j, g j ω = (∑ j ∈ Finset.range (k n), g j ω) + ∑' j, g (k n + j) ω := by
      have hs := hω.sum_add_tsum_nat_add (k n)
      have hcomm : (∑' i, g (i + k n) ω) = ∑' j, g (k n + j) ω :=
        tsum_congr fun i ↦ by rw [add_comm]
      rw [hcomm] at hs
      exact hs.symm
    have hrem_nn : 0 ≤ ∑' j, g (k n + j) ω := tsum_nonneg fun j ↦ hnn (k n + j)
    rw [infiniteRowPredictableQuadVar_def, rowPredictableQuadVar_def, hsplit, add_sub_cancel_left,
      abs_of_nonneg hrem_nn]
  have htail_integral : ∫ ω, (∑' j, g (k n + j) ω) ∂P n =
      ∑' j, ∫ ω, ξ n (k n + j) ω ^ 2 ∂P n := by
    rw [integral_tsum (fun j ↦ integrable_condExp.aestronglyMeasurable) htail_hne]
    exact tsum_congr fun j ↦ integral_condExp ((ℱ n).le (k n + j))
  let E_bad : Set (Ω n) := {ω | δ ≤ |infiniteRowPredictableQuadVar ξ ℱ P n ω -
    rowPredictableQuadVar ξ ℱ k P n ω|}
  have hdiff_int : Integrable (fun ω ↦ |infiniteRowPredictableQuadVar ξ ℱ P n ω -
      rowPredictableQuadVar ξ ℱ k P n ω|) (P n) :=
    ((hξ.summable_and_integrable_infiniteRowPredictableQuadVar n).2.1.sub
      (integrable_rowPredictableQuadVar ξ ℱ k P n)).abs
  have hEm : NullMeasurableSet E_bad (P n) :=
    nullMeasurableSet_le aemeasurable_const hdiff_int.aemeasurable
  refine (le_inv_mul_iff₀ hδ).mpr ?_
  calc δ * (P n).real E_bad = ∫ _ in E_bad, δ ∂P n := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω in E_bad, |infiniteRowPredictableQuadVar ξ ℱ P n ω -
          rowPredictableQuadVar ξ ℱ k P n ω| ∂P n :=
        setIntegral_mono_on₀ (integrable_const δ) hdiff_int.integrableOn hEm fun _ hω ↦ hω
    _ ≤ ∫ ω, |infiniteRowPredictableQuadVar ξ ℱ P n ω -
          rowPredictableQuadVar ξ ℱ k P n ω| ∂P n :=
        setIntegral_le_integral hdiff_int (.of_forall fun _ ↦ abs_nonneg _)
    _ = ∫ ω, (∑' j, g (k n + j) ω) ∂P n := integral_congr_ae hdiff_ae
    _ = ∑' j, ∫ ω, ξ n (k n + j) ω ^ 2 ∂P n := htail_integral

/-- The finite partial-sum process `k ↦ ∑ j ∈ Finset.range k, ξ n j` of an infinite martingale
difference array is a martingale with respect to `ℱ n`. -/
theorem IsInfiniteMartingaleDiffArray.martingale_partialSum
    {ξ : (n : ℕ) → ℕ → Ω n → ℝ} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (hξ : IsInfiniteMartingaleDiffArray ξ ℱ P) (n : ℕ) :
    Martingale (fun k ω ↦ ∑ j ∈ Finset.range k, ξ n j ω) (ℱ n) (P n) := by
  refine martingale_of_setIntegral_eq_succ
    (fun k ↦ Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
      (hξ.stronglyMeasurable n j).mono ((ℱ n).mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj))))
    (fun k ↦ integrable_finsetSum _ fun j _ ↦ hξ.integrable n j) fun k s hs ↦ ?_
  have hdiff : ∫ ω in s, ξ n k ω ∂P n = 0 := by
    rw [← setIntegral_condExp ((ℱ n).le k) (hξ.integrable n k) hs]
    exact (setIntegral_congr_ae ((ℱ n).le k s hs)
      ((hξ.condExp_ae_eq_zero n k).mono fun _ hω _ ↦ by simpa using hω)).trans
      (integral_zero (Ω n) ℝ)
  simp_rw [Finset.sum_range_succ]
  rw [integral_add (integrable_finsetSum _ fun _ _ ↦ hξ.integrable n _).integrableOn
    (hξ.integrable n k).integrableOn, hdiff, add_zero]

/-- Uniform `L²`-norm bound on partial sums of an infinite martingale difference array:
`eLpNorm (∑ j < k, ξ n j) 2 (P n) ≤ ENNReal.ofReal (Real.sqrt (infiniteRowUncondVar ξ P n))`. -/
theorem IsInfiniteMartingaleDiffArray.eLpNorm_partialSum_le
    {ξ : (n : ℕ) → ℕ → Ω n → ℝ} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (hξ : IsInfiniteMartingaleDiffArray ξ ℱ P) (n k : ℕ) :
    eLpNorm (fun ω ↦ ∑ j ∈ Finset.range k, ξ n j ω) 2 (P n) ≤
      ENNReal.ofReal (Real.sqrt (infiniteRowUncondVar ξ P n)) := by
  have hmem : MemLp (fun ω ↦ ∑ j ∈ Finset.range k, ξ n j ω) 2 (P n) :=
    memLp_finsetSum _ fun j _ ↦ hξ.memLp n j
  have hsq_eq : ∫ ω, (∑ j ∈ Finset.range k, ξ n j ω) ^ 2 ∂P n =
      ∑ j ∈ Finset.range k, ∫ ω, ξ n j ω ^ 2 ∂P n := by
    rw [(hξ.restrict (fun _ ↦ k)).integral_sum_sq_eq n]
    simp_rw [rowPredictableQuadVar_def]
    rw [integral_finsetSum _ fun _ _ ↦ integrable_condExp]
    exact Finset.sum_congr rfl fun j _ ↦ integral_condExp ((ℱ n).le j)
  have hsq_le : ∫ ω, (∑ j ∈ Finset.range k, ξ n j ω) ^ 2 ∂P n ≤ infiniteRowUncondVar ξ P n := by
    rw [hsq_eq, infiniteRowUncondVar_def]
    exact (hξ.2 n).sum_le_tsum (Finset.range k) fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  rw [eLpNorm_two_eq_ofReal_integral_sq hmem]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hsq_le)

/-- Every row of an infinite martingale difference array converges `P n`-almost everywhere and in
`L²(P n)` to its canonical martingale limit process
`(ℱ n).limitProcess (fun k ω ↦ ∑ j ∈ Finset.range k, ξ n j ω) (P n)`. -/
theorem IsInfiniteMartingaleDiffArray.tendsto_and_ae_limitProcess
    {ξ : (n : ℕ) → ℕ → Ω n → ℝ} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (hξ : IsInfiniteMartingaleDiffArray ξ ℱ P) (n : ℕ) :
    (∀ᵐ ω ∂P n, Tendsto (fun k ↦ ∑ j ∈ Finset.range k, ξ n j ω) atTop
      (𝓝 ((ℱ n).limitProcess (fun m ω ↦ ∑ j ∈ Finset.range m, ξ n j ω) (P n) ω))) ∧
      Tendsto (fun k ↦ eLpNorm
        ((fun ω ↦ ∑ j ∈ Finset.range k, ξ n j ω) -
          (ℱ n).limitProcess (fun m ω ↦ ∑ j ∈ Finset.range m, ξ n j ω) (P n)) 2 (P n))
        atTop (𝓝 0) := by
  let C : ℝ≥0 := ⟨Real.sqrt (infiniteRowUncondVar ξ P n), Real.sqrt_nonneg _⟩
  have hbdd : ∀ k, eLpNorm (fun ω ↦ ∑ j ∈ Finset.range k, ξ n j ω) 2 (P n) ≤ C := fun k ↦ by
    refine (hξ.eLpNorm_partialSum_le n k).trans_eq ?_
    exact ENNReal.ofReal_eq_coe_nnreal (Real.sqrt_nonneg _)
  have hM := hξ.martingale_partialSum n
  exact ⟨hM.ae_tendsto_limitProcess_of_eLpNorm_bdd one_le_two hbdd,
    hM.tendsto_eLpNorm_limitProcess_of_eLpNorm_bdd (by norm_num) ENNReal.ofNat_ne_top hbdd⟩

private lemma memLp_of_tendsto_eLpNorm_partialSum {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀}
    {P₀ : Measure Ω₀} {ξ₀ : ℕ → Ω₀ → ℝ} {S_inf : Ω₀ → ℝ}
    (hξ_mem : ∀ j, MemLp (ξ₀ j) 2 P₀)
    (hS_lim : Tendsto (fun k ↦ eLpNorm ((fun ω ↦ ∑ j ∈ Finset.range k, ξ₀ j ω) - S_inf) 2 P₀)
      atTop (𝓝 0)) :
    MemLp S_inf 2 P₀ := by
  let S : ℕ → Ω₀ → ℝ := fun m ω ↦ ∑ j ∈ Finset.range m, ξ₀ j ω
  have hS_mem (m : ℕ) : MemLp (S m) 2 P₀ := memLp_finsetSum _ fun j _ ↦ hξ_mem j
  obtain ⟨m, hm⟩ := ((ENNReal.tendsto_nhds ENNReal.zero_ne_top).mp hS_lim 1 zero_lt_one).exists
  have hm_top : eLpNorm (S m - S_inf) 2 P₀ < ⊤ := hm.2.trans_lt (by norm_num)
  have heq : S_inf = S m - (S m - S_inf) := by ext ω; simp
  change eLpNorm S_inf 2 P₀ < ⊤
  rw [heq]
  exact (eLpNorm_sub_le (f := S m) (g := S m - S_inf) (by norm_num)).trans_lt
    (ENNReal.add_lt_top.mpr ⟨(hS_mem m).eLpNorm_lt_top, hm_top⟩)

/-- **Tail `L²`-error bound**: if `S_inf` is the `L²(P n)` limit of the partial sums
`∑ j ∈ Finset.range k, ξ n j`, then for every truncation horizon `k : ℕ`,
`∫ ω, (S_inf ω - ∑ j ∈ Finset.range k, ξ n j ω) ^ 2 ∂P n ≤ ∑' j, ∫ ω, ξ n (k + j) ω ^ 2 ∂P n`. -/
theorem IsInfiniteMartingaleDiffArray.integral_sub_partialSum_sq_le
    {ξ : (n : ℕ) → ℕ → Ω n → ℝ} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (hξ : IsInfiniteMartingaleDiffArray ξ ℱ P) {n : ℕ} {S_inf : Ω n → ℝ}
    (_ : AEMeasurable S_inf (P n))
    (hS_lim : Tendsto (fun k ↦ eLpNorm ((fun ω ↦ ∑ j ∈ Finset.range k, ξ n j ω) - S_inf) 2 (P n))
      atTop (𝓝 0))
    (k : ℕ) :
    ∫ ω, (S_inf ω - ∑ j ∈ Finset.range k, ξ n j ω) ^ 2 ∂P n ≤
      ∑' j, ∫ ω, ξ n (k + j) ω ^ 2 ∂P n := by
  let S : ℕ → Ω n → ℝ := fun m ω ↦ ∑ j ∈ Finset.range m, ξ n j ω
  have hS_mem (m : ℕ) : MemLp (S m) 2 (P n) := memLp_finsetSum _ fun j _ ↦ hξ.memLp n j
  have hSinf_mem : MemLp S_inf 2 (P n) :=
    memLp_of_tendsto_eLpNorm_partialSum (fun j ↦ hξ.memLp n j) hS_lim
  have htail_sum : Summable (fun j ↦ ∫ ω, ξ n (k + j) ω ^ 2 ∂P n) :=
    (hξ.2 n).comp_injective (add_right_injective k)
  let T : ℝ := ∑' j, ∫ ω, ξ n (k + j) ω ^ 2 ∂P n
  have hT_nn : 0 ≤ T := tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hshift_mda (m : ℕ) :
      IsMartingaleDiffArray (fun (_ : ℕ) j ω ↦ ξ n (k + j) ω)
        (fun _ ↦ ⟨fun j ↦ ℱ n (k + j), fun _ _ hij ↦ (ℱ n).mono (Nat.add_le_add_left hij k),
          fun j ↦ (ℱ n).le (k + j)⟩) (fun _ ↦ m) (fun _ ↦ P n) :=
    isMartingaleDiffArray_iff.mpr fun _ j _ ↦ by simpa only [Nat.add_assoc] using hξ.1 n (k + j)
  have hdiff_le (m : ℕ) (hkm : k ≤ m) :
      eLpNorm (S m - S k) 2 (P n) ≤ ENNReal.ofReal (Real.sqrt T) := by
    have hsub_eq : S m - S k = fun ω ↦ ∑ j ∈ Finset.range (m - k), ξ n (k + j) ω := by
      ext ω; simp only [Pi.sub_apply, S]
      have hm_eq : m = k + (m - k) := (Nat.add_sub_cancel' hkm).symm
      conv_lhs => rw [hm_eq, Finset.sum_range_add]
      ring
    have hsq_eq : ∫ ω, (S m ω - S k ω) ^ 2 ∂P n =
        ∑ j ∈ Finset.range (m - k), ∫ ω, ξ n (k + j) ω ^ 2 ∂P n := by
      have h0 := (hshift_mda (m - k)).integral_sum_sq_eq 0
      simp only [rowPredictableQuadVar_def] at h0
      rw [integral_finsetSum _ fun _ _ ↦ integrable_condExp] at h0
      have h1 : (fun ω ↦ (∑ j ∈ Finset.range (m - k), ξ n (k + j) ω) ^ 2) =
          fun ω ↦ (S m ω - S k ω) ^ 2 := by
        ext ω; rw [← congrFun hsub_eq ω]; rfl
      rw [← h1, h0]
      exact Finset.sum_congr rfl fun j _ ↦ integral_condExp ((ℱ n).le (k + j))
    have hsq_le : ∫ ω, (S m ω - S k ω) ^ 2 ∂P n ≤ T := by
      rw [hsq_eq]
      exact htail_sum.sum_le_tsum (Finset.range (m - k)) fun _ _ ↦
        integral_nonneg fun _ ↦ sq_nonneg _
    rw [eLpNorm_two_eq_ofReal_integral_sq ((hS_mem m).sub (hS_mem k))]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hsq_le)
  have hlim_el : eLpNorm (S_inf - S k) 2 (P n) ≤ ENNReal.ofReal (Real.sqrt T) := by
    have htri (m : ℕ) : eLpNorm (S_inf - S k) 2 (P n) ≤
        eLpNorm (S m - S_inf) 2 (P n) + eLpNorm (S m - S k) 2 (P n) := by
      have heq : S_inf - S k = (S m - S k) - (S m - S_inf) := by ext ω; simp
      rw [heq, add_comm]
      exact eLpNorm_sub_le (f := S m - S k) (g := S m - S_inf) (by norm_num)
    have hlim_rhs : Tendsto (fun m ↦ eLpNorm (S m - S_inf) 2 (P n) + ENNReal.ofReal (Real.sqrt T))
        atTop (𝓝 (ENNReal.ofReal (Real.sqrt T))) := by
      simpa only [zero_add] using hS_lim.add tendsto_const_nhds
    exact ge_of_tendsto hlim_rhs (eventually_atTop.mpr ⟨k, fun m hm ↦ (htri m).trans
      (add_le_add_right (hdiff_le m hm) _)⟩)
  rw [eLpNorm_two_eq_ofReal_integral_sq (hSinf_mem.sub (hS_mem k))] at hlim_el
  have hsqrt_le := (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp hlim_el
  calc ∫ ω, (S_inf ω - S k ω) ^ 2 ∂P n = (Real.sqrt (∫ ω, (S_inf ω - S k ω) ^ 2 ∂P n)) ^ 2 :=
        (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm
    _ ≤ (Real.sqrt T) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    _ = T := Real.sq_sqrt hT_nn

end InfiniteMartingaleConvergence

section InfiniteMartingaleCLT

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}

private lemma tendsto_tsum_nat_add_zero {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun k : ℕ ↦ ∑' j, f (k + j)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ ↦ (∑' j, f j) - ∑ j ∈ Finset.range k, f j) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := ∑' j, f j)).sub hf.hasSum.tendsto_sum_nat
  refine h1.congr fun k ↦ ?_
  have hsum := hf.sum_add_tsum_nat_add k
  have hcomm : (∑' i, f (i + k)) = ∑' j, f (k + j) := tsum_congr fun i ↦ by rw [add_comm]
  rw [hcomm] at hsum
  exact (eq_sub_of_add_eq' hsum).symm

private lemma tendstoInDistribution_of_ae_eq {ι Ω' : Type*} {Ω : ι → Type*}
    {mΩ₀ : ∀ i, MeasurableSpace (Ω i)} {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {X Y : (i : ι) → Ω i → E} {l : Filter ι}
    {Z : Ω' → E} (hX : TendstoInDistribution X l Z P P') (hY : ∀ i, AEMeasurable (Y i) (P i))
    (hae : ∀ᶠ i in l, X i =ᵐ[P i] Y i) :
    TendstoInDistribution Y l Z P P' := by
  refine ⟨hY, hX.aemeasurable_limit, hX.tendsto.congr' (hae.mono fun i hi ↦ ?_)⟩
  congr 1; exact Measure.map_congr hi

/-- **Infinite martingale difference array central limit theorem (`app:th:infinite_array_clt`,
conditional Lindeberg form)**: let `ξ` be a square-integrable infinite martingale difference array
with `L²(P n)` row sums `S_inf n`. If the infinite conditional Lindeberg sum vanishes in
`P n`-probability and `infiniteRowPredictableQuadVar ξ ℱ P n → v` in `P n`-probability for a
constant `v : ℝ≥0`, then `S_inf n` converges in distribution to `gaussianReal 0 v`. -/
theorem IsInfiniteMartingaleDiffArray.tendstoInDistribution_of_condLindeberg
    {ξ : (n : ℕ) → ℕ → Ω n → ℝ} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} {v : ℝ≥0} (hξ : IsInfiniteMartingaleDiffArray ξ ℱ P)
    {S_inf : (n : ℕ) → Ω n → ℝ} (hS_meas : ∀ n, AEMeasurable (S_inf n) (P n))
    (hS_lim : ∀ n, Tendsto (fun k ↦ eLpNorm ((fun ω ↦ ∑ j ∈ Finset.range k, ξ n j ω) - S_inf n)
      2 (P n)) atTop (𝓝 0))
    (hV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |infiniteRowPredictableQuadVar ξ ℱ P n ω - (v : ℝ)|})
        atTop (𝓝 0))
    (hL : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ (P n).real {ω | δ ≤ ∑' j, ((P n)[fun ω' ↦ ξ n j ω' ^ 2 *
        Set.indicator {ω'' | ε < |ξ n j ω''|} 1 ω' | ℱ n j]) ω}) atTop (𝓝 0))
    (hZ : HasLaw Z (gaussianReal 0 v) P') :
    TendstoInDistribution S_inf atTop Z P P' := by
  have hk_ex : ∀ n : ℕ, ∃ k : ℕ, ∑' j, ∫ ω, ξ n (k + j) ω ^ 2 ∂P n ≤ ((n : ℝ) + 1)⁻¹ := by
    intro n
    have htail_lim := tendsto_tsum_nat_add_zero (hξ.2 n)
    exact ((tendsto_order.mp htail_lim).2 ((n : ℝ) + 1)⁻¹ (by positivity)).exists.imp
      fun _ hk ↦ hk.le
  classical
  let k : ℕ → ℕ := fun n ↦ Classical.choose (hk_ex n)
  have hk_bd (n : ℕ) : ∑' j, ∫ ω, ξ n (k n + j) ω ^ 2 ∂P n ≤ ((n : ℝ) + 1)⁻¹ :=
    Classical.choose_spec (hk_ex n)
  have hinv_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let S_trunc : (n : ℕ) → Ω n → ℝ := fun n ω ↦ ∑ j ∈ Finset.range (k n), ξ n j ω
  have hV_trunc : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |rowPredictableQuadVar ξ ℱ k P n ω - (v : ℝ)|})
        atTop (𝓝 0) := by
    intro ε hε
    have hquad_lim : Tendsto (fun n ↦ (P n).real
        {ω | ε / 2 ≤ |infiniteRowPredictableQuadVar ξ ℱ P n ω -
          rowPredictableQuadVar ξ ℱ k P n ω|}) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
        (by simpa only [mul_zero] using hinv_lim.const_mul (ε / 2)⁻¹)
      exact (hξ.tendsto_measureReal_quadVar_sub_le (k := k) n (half_pos hε)).trans
        (mul_le_mul_of_nonneg_left (hk_bd n) (by positivity))
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      (by simpa only [add_zero] using hquad_lim.add (hV_prob (ε / 2) (half_pos hε)))
    refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_contra hnot; push Not at hnot
    have htri := abs_sub_le (rowPredictableQuadVar ξ ℱ k P n ω)
      (infiniteRowPredictableQuadVar ξ ℱ P n ω) (v : ℝ)
    rw [abs_sub_comm (rowPredictableQuadVar ξ ℱ k P n ω)
      (infiniteRowPredictableQuadVar ξ ℱ P n ω)] at htri
    linarith [hnot.1, hnot.2]
  have hL_trunc : IsCondLindebergArray ξ ℱ k P := by
    rw [isCondLindebergArray_iff]
    intro ε hε δ hδ
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (hL ε hε δ hδ)
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    let g : ℕ → Ω n → ℝ := fun j ω' ↦
      ξ n j ω' ^ 2 * Set.indicator {ω'' | ε < |ξ n j ω''|} 1 ω'
    have hg_int (j : ℕ) : Integrable (g j) (P n) := by
      have hg_sm : AEStronglyMeasurable (g j) (P n) := by
        have hsm := (hξ.stronglyMeasurable n j).mono ((ℱ n).le (j + 1))
        refine (hsm.pow 2).aestronglyMeasurable.mul ?_
        exact ((stronglyMeasurable_const (b := (1 : ℝ))).indicator
          ((continuous_abs.comp_stronglyMeasurable hsm).measurable
            measurableSet_Ioi)).aestronglyMeasurable
      refine (hξ.memLp n j).integrable_sq.mono' hg_sm (.of_forall fun ω ↦ ?_)
      dsimp only [g]
      by_cases hω : ε < |ξ n j ω| <;> simp [hω, Real.norm_eq_abs, sq_nonneg]
    have hg_le (j : ℕ) : ∀ ω', g j ω' ≤ ξ n j ω' ^ 2 := fun ω' ↦ by
      by_cases hω : ε < |ξ n j ω'| <;> simp [g, hω, sq_nonneg]
    have hne : ∑' j, ∫⁻ ω, ‖((P n)[g j | ℱ n j]) ω‖ₑ ∂P n ≠ ⊤ := by
      have hbd (j : ℕ) : ∫⁻ ω, ‖((P n)[g j | ℱ n j]) ω‖ₑ ∂P n ≤
          ENNReal.ofReal (∫ ω, ξ n j ω ^ 2 ∂P n) := by
        have hnn : 0 ≤ᵐ[P n] (P n)[g j | ℱ n j] := condExp_nonneg (.of_forall fun ω' ↦
          mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
        rw [← ofReal_integral_norm_eq_lintegral_eNorm integrable_condExp]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ∫ ω, ‖((P n)[g j | ℱ n j]) ω‖ ∂P n = ∫ ω, ((P n)[g j | ℱ n j]) ω ∂P n :=
              integral_congr_ae (hnn.mono fun _ hω ↦ Real.norm_of_nonneg hω)
          _ = ∫ ω, g j ω ∂P n := integral_condExp ((ℱ n).le j)
          _ ≤ ∫ ω, ξ n j ω ^ 2 ∂P n :=
              integral_mono (hg_int j) (hξ.memLp n j).integrable_sq (hg_le j)
      have hsum_top : ∑' j, ENNReal.ofReal (∫ ω, ξ n j ω ^ 2 ∂P n) ≠ ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (hξ.2 n)]
        exact ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top hsum_top (tsum_le_tsum hbd)
    obtain ⟨hsum_ae, _⟩ := summable_of_tsum_enorm_ne_top
      (fun j ↦ (integrable_condExp : Integrable ((P n)[g j | ℱ n j]) (P n)).aestronglyMeasurable)
      hne
    have hall_nn : ∀ᵐ ω ∂P n, ∀ j, 0 ≤ ((P n)[g j | ℱ n j]) ω :=
      ae_all_iff.mpr fun j ↦ condExp_nonneg (.of_forall fun ω' ↦
        mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
    filter_upwards [hsum_ae, hall_nn] with ω hω_sum hω_nn hδ_le
    exact hδ_le.trans (hω_sum.sum_le_tsum (Finset.range (k n)) fun j _ ↦ hω_nn j)
  have hclt_trunc : TendstoInDistribution S_trunc atTop Z P P' :=
    (hξ.restrict k).tendstoInDistribution_sum_of_condLindeberg hV_trunc hL_trunc hZ
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt_trunc hS_meas fun η hη ↦ ?_
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa only [mul_zero] using hinv_lim.const_mul (η ^ 2)⁻¹)
  have hS_mem : MemLp (S_inf n) 2 (P n) :=
    memLp_of_tendsto_eLpNorm_partialSum (fun j ↦ hξ.memLp n j) (hS_lim n)
  have hT_mem : MemLp (S_trunc n) 2 (P n) := memLp_finsetSum _ fun j _ ↦ hξ.memLp n j
  have hdiff_int : Integrable (fun ω ↦ (S_inf n ω - S_trunc n ω) ^ 2) (P n) :=
    (hS_mem.sub hT_mem).integrable_sq
  let E_bad : Set (Ω n) := {ω | η ≤ dist (S_inf n ω) (S_trunc n ω)}
  have hEm : NullMeasurableSet E_bad (P n) :=
    nullMeasurableSet_le aemeasurable_const ((hS_meas n).sub hT_mem.aemeasurable).norm
  have hmark : η ^ 2 * (P n).real E_bad ≤ ∫ ω, (S_inf n ω - S_trunc n ω) ^ 2 ∂P n := by
    calc η ^ 2 * (P n).real E_bad = ∫ _ in E_bad, η ^ 2 ∂P n := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in E_bad, (S_inf n ω - S_trunc n ω) ^ 2 ∂P n :=
          setIntegral_mono_on₀ (integrable_const _) hdiff_int.integrableOn hEm fun ω hω ↦ by
            rw [← sq_abs (S_inf n ω - S_trunc n ω)]
            exact pow_le_pow_left₀ hη.le (by simpa only [E_bad, Set.mem_ofPred_eq, Real.dist_eq]
              using hω) 2
      _ ≤ ∫ ω, (S_inf n ω - S_trunc n ω) ^ 2 ∂P n :=
          setIntegral_le_integral hdiff_int (.of_forall fun _ ↦ sq_nonneg _)
  have hL2_bd : ∫ ω, (S_inf n ω - S_trunc n ω) ^ 2 ∂P n ≤ ((n : ℝ) + 1)⁻¹ :=
    (hξ.integral_sub_partialSum_sq_le (hS_meas n) (hS_lim n) (k n)).trans (hk_bd n)
  calc (P n).real E_bad ≤ (η ^ 2)⁻¹ * ∫ ω, (S_inf n ω - S_trunc n ω) ^ 2 ∂P n :=
        (le_inv_mul_iff₀ (sq_pos_of_pos hη)).mpr hmark
    _ ≤ (η ^ 2)⁻¹ * ((n : ℝ) + 1)⁻¹ := mul_le_mul_of_nonneg_left hL2_bd (by positivity)

/-- **Infinite martingale difference array CLT for the canonical martingale limit process**:
specializes `IsInfiniteMartingaleDiffArray.tendstoInDistribution_of_condLindeberg` directly to
`(ℱ n).limitProcess (fun m ω ↦ ∑ j ∈ Finset.range m, ξ n j ω) (P n)`. -/
theorem IsInfiniteMartingaleDiffArray.tendstoInDistribution_limitProcess_of_condLindeberg
    {ξ : (n : ℕ) → ℕ → Ω n → ℝ} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} {v : ℝ≥0} (hξ : IsInfiniteMartingaleDiffArray ξ ℱ P)
    (hV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |infiniteRowPredictableQuadVar ξ ℱ P n ω - (v : ℝ)|})
        atTop (𝓝 0))
    (hL : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ (P n).real {ω | δ ≤ ∑' j, ((P n)[fun ω' ↦ ξ n j ω' ^ 2 *
        Set.indicator {ω'' | ε < |ξ n j ω''|} 1 ω' | ℱ n j]) ω}) atTop (𝓝 0))
    (hZ : HasLaw Z (gaussianReal 0 v) P') :
    TendstoInDistribution
      (fun n ↦ (ℱ n).limitProcess (fun m ω ↦ ∑ j ∈ Finset.range m, ξ n j ω) (P n))
      atTop Z P P' :=
  hξ.tendstoInDistribution_of_condLindeberg
    (fun n ↦ (Filtration.stronglyMeasurable_limitProcess.mono
      (iSup_le fun t ↦ (ℱ n).le t)).aemeasurable)
    (fun n ↦ (hξ.tendsto_and_ae_limitProcess n).2) hV_prob hL hZ

/-- **Normalized infinite martingale difference array CLT (`app:th:array_clt_final`, unconditional
Lindeberg form)**: if `s_n^2 = infiniteRowUncondVar ξ P n` is eventually positive,
`V_n^2 / s_n^2 → η` in `P n`-probability, and the unconditional Lindeberg sum
`s_n^{-2} ∑'_j ∫_{|ξ_{n,j}| > ε s_n} ξ_{n,j}^2 dP_n → 0`, then
`S_inf n / √(s_n^2) → gaussianReal 0 η` in distribution. -/
theorem IsInfiniteMartingaleDiffArray.tendstoInDistribution_div_sqrt_of_uncondLindeberg
    {ξ : (n : ℕ) → ℕ → Ω n → ℝ} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} {η : ℝ≥0} (hξ : IsInfiniteMartingaleDiffArray ξ ℱ P)
    {S_inf : (n : ℕ) → Ω n → ℝ} (hS_meas : ∀ n, AEMeasurable (S_inf n) (P n))
    (hS_lim : ∀ n, Tendsto (fun k ↦ eLpNorm ((fun ω ↦ ∑ j ∈ Finset.range k, ξ n j ω) - S_inf n)
      2 (P n)) atTop (𝓝 0))
    (hs_pos : ∀ᶠ n in atTop, 0 < infiniteRowUncondVar ξ P n)
    (hV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |infiniteRowPredictableQuadVar ξ ℱ P n ω /
        infiniteRowUncondVar ξ P n - (η : ℝ)|}) atTop (𝓝 0))
    (hL : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (infiniteRowUncondVar ξ P n)⁻¹ *
        ∑' j, ∫ ω in {ω | ε * Real.sqrt (infiniteRowUncondVar ξ P n) < |ξ n j ω|},
          ξ n j ω ^ 2 ∂P n) atTop (𝓝 0))
    (hZ : HasLaw Z (gaussianReal 0 η) P') :
    TendstoInDistribution (fun n ω ↦ S_inf n ω / Real.sqrt (infiniteRowUncondVar ξ P n))
      atTop Z P P' := by
  let c : ℕ → ℝ := fun n ↦ (Real.sqrt (infiniteRowUncondVar ξ P n))⁻¹
  let T : (n : ℕ) → ℕ → Ω n → ℝ := fun n j ω ↦ c n * ξ n j ω
  let S_T : (n : ℕ) → Ω n → ℝ := fun n ω ↦ S_inf n ω / Real.sqrt (infiniteRowUncondVar ξ P n)
  have hT_mda : IsInfiniteMartingaleDiffArray T ℱ P := by
    refine ⟨fun n j ↦ ⟨(hξ.stronglyMeasurable n j).const_mul (c n),
      (hξ.memLp n j).const_mul (c n), (hξ.integrable n j).const_mul (c n), ?_⟩, fun n ↦ ?_⟩
    · filter_upwards [condExp_smul (μ := P n) (c n) (ξ n j) (ℱ n j),
        hξ.condExp_ae_eq_zero n j] with ω h1 h2
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2
      change ((P n)[c n • ξ n j | ℱ n j]) ω = 0
      rw [h1, h2, mul_zero]
    · simp only [T, mul_pow]
      have heq (j : ℕ) : ∫ ω, c n ^ 2 * ξ n j ω ^ 2 ∂P n = c n ^ 2 * ∫ ω, ξ n j ω ^ 2 ∂P n :=
        integral_const_mul _ _
      simp_rw [heq]
      exact (hξ.2 n).mul_left (c n ^ 2)
  have hST_meas (n : ℕ) : AEMeasurable (S_T n) (P n) := (hS_meas n).div_const _
  have hST_lim (n : ℕ) :
      Tendsto (fun k ↦ eLpNorm ((fun ω ↦ ∑ j ∈ Finset.range k, T n j ω) - S_T n) 2 (P n))
        atTop (𝓝 0) := by
    have heq (k : ℕ) : (fun ω ↦ ∑ j ∈ Finset.range k, T n j ω) - S_T n =
        c n • ((fun ω ↦ ∑ j ∈ Finset.range k, ξ n j ω) - S_inf n) := by
      ext ω; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, T, S_T]
      rw [← Finset.mul_sum, div_eq_inv_mul, mul_sub]
    have hnorm (k : ℕ) :
        eLpNorm ((fun ω ↦ ∑ j ∈ Finset.range k, T n j ω) - S_T n) 2 (P n) =
          ENNReal.ofReal |c n| *
            eLpNorm ((fun ω ↦ ∑ j ∈ Finset.range k, ξ n j ω) - S_inf n) 2 (P n) := by
      rw [heq k, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]
    simp_rw [hnorm]
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (hS_lim n) (Or.inr ENNReal.ofReal_ne_top)
  have hVT_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {ω | ε ≤ |infiniteRowPredictableQuadVar T ℱ P n ω - (η : ℝ)|}) atTop (𝓝 0) := by
    intro ε hε
    refine (hV_prob ε hε).congr' (hs_pos.mono fun n hn ↦ ?_)
    refine measureReal_congr ?_
    have hc2 : c n ^ 2 = (infiniteRowUncondVar ξ P n)⁻¹ := by
      dsimp only [c]; rw [inv_pow, Real.sq_sqrt hn.le]
    have hall : ∀ᵐ ω ∂P n, ∀ j,
        ((P n)[fun ω' ↦ T n j ω' ^ 2 | ℱ n j]) ω =
          (infiniteRowUncondVar ξ P n)⁻¹ * ((P n)[fun ω' ↦ ξ n j ω' ^ 2 | ℱ n j]) ω :=
      ae_all_iff.mpr fun j ↦ by
        have hfn : (fun ω' ↦ T n j ω' ^ 2) = c n ^ 2 • fun ω' ↦ ξ n j ω' ^ 2 := by
          ext ω'; simp [T, mul_pow]
        rw [hfn]
        filter_upwards [condExp_smul (c n ^ 2) (fun ω' ↦ ξ n j ω' ^ 2) (ℱ n j)] with ω hω
        simpa [Pi.smul_apply, smul_eq_mul, hc2] using hω
    filter_upwards [hall] with ω hω
    have hV_eq : infiniteRowPredictableQuadVar T ℱ P n ω =
        infiniteRowPredictableQuadVar ξ ℱ P n ω / infiniteRowUncondVar ξ P n := by
      rw [infiniteRowPredictableQuadVar_def, infiniteRowPredictableQuadVar_def]
      simp_rw [hω, tsum_mul_left, div_eq_inv_mul]
    rw [hV_eq]
  have hLT_cond : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ (P n).real {ω | δ ≤ ∑' j, ((P n)[fun ω' ↦ T n j ω' ^ 2 *
        Set.indicator {ω'' | ε < |T n j ω''|} 1 ω' | ℱ n j]) ω}) atTop (𝓝 0) := by
    intro ε hε δ hδ
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_
      (by simpa using (hL ε hε).const_mul δ⁻¹)
    filter_upwards [hs_pos] with n hn
    let s := infiniteRowUncondVar ξ P n
    have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hn
    have hc_pos : 0 < c n := inv_pos.mpr hsqrt_pos
    have hc2 : c n ^ 2 = s⁻¹ := by dsimp only [c, s]; rw [inv_pow, Real.sq_sqrt hn.le]
    let g : ℕ → Ω n → ℝ := fun j ω' ↦
      T n j ω' ^ 2 * Set.indicator {ω'' | ε < |T n j ω''|} 1 ω'
    have hg_int (j : ℕ) : Integrable (g j) (P n) := by
      have hsm := (hT_mda.stronglyMeasurable n j).mono ((ℱ n).le (j + 1))
      refine (hT_mda.memLp n j).integrable_sq.mono'
        ((hsm.pow 2).aestronglyMeasurable.mul
          ((stronglyMeasurable_const (b := (1 : ℝ))).indicator
            ((continuous_abs.comp_stronglyMeasurable hsm).measurable
              measurableSet_Ioi)).aestronglyMeasurable)
        (.of_forall fun ω ↦ ?_)
      dsimp only [g]
      by_cases hω : ε < |T n j ω| <;> simp [hω, Real.norm_eq_abs, sq_nonneg]
    have hg_le (j : ℕ) : ∀ ω', g j ω' ≤ T n j ω' ^ 2 := fun ω' ↦ by
      by_cases hω : ε < |T n j ω'| <;> simp [g, hω, sq_nonneg]
    have hne : ∑' j, ∫⁻ ω, ‖((P n)[g j | ℱ n j]) ω‖ₑ ∂P n ≠ ⊤ := by
      have hbd (j : ℕ) : ∫⁻ ω, ‖((P n)[g j | ℱ n j]) ω‖ₑ ∂P n ≤
          ENNReal.ofReal (∫ ω, T n j ω ^ 2 ∂P n) := by
        have hnn : 0 ≤ᵐ[P n] (P n)[g j | ℱ n j] := condExp_nonneg (.of_forall fun ω' ↦
          mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
        rw [← ofReal_integral_norm_eq_lintegral_eNorm integrable_condExp]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ∫ ω, ‖((P n)[g j | ℱ n j]) ω‖ ∂P n = ∫ ω, ((P n)[g j | ℱ n j]) ω ∂P n :=
              integral_congr_ae (hnn.mono fun _ hω ↦ Real.norm_of_nonneg hω)
          _ = ∫ ω, g j ω ∂P n := integral_condExp ((ℱ n).le j)
          _ ≤ ∫ ω, T n j ω ^ 2 ∂P n :=
              integral_mono (hg_int j) (hT_mda.memLp n j).integrable_sq (hg_le j)
      have hsum_top : ∑' j, ENNReal.ofReal (∫ ω, T n j ω ^ 2 ∂P n) ≠ ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
          (hT_mda.2 n)]
        exact ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top hsum_top (tsum_le_tsum hbd)
    obtain ⟨_, hY_int⟩ := summable_of_tsum_enorm_ne_top
      (fun j ↦ (integrable_condExp : Integrable ((P n)[g j | ℱ n j]) (P n)).aestronglyMeasurable)
      hne
    let Y : Ω n → ℝ := fun ω ↦ ∑' j, ((P n)[g j | ℱ n j]) ω
    have hY_nn : 0 ≤ᵐ[P n] Y := by
      have hall : ∀ᵐ ω ∂P n, ∀ j, 0 ≤ ((P n)[g j | ℱ n j]) ω :=
        ae_all_iff.mpr fun j ↦ condExp_nonneg (ae_of_all _ fun ω' ↦
          mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
      exact hall.mono fun ω hω ↦ tsum_nonneg hω
    have hEm : NullMeasurableSet {ω | δ ≤ Y ω} (P n) :=
      nullMeasurableSet_le aemeasurable_const hY_int.aemeasurable
    have hterm_eq (j : ℕ) : ∫ ω, g j ω ∂P n =
        s⁻¹ * ∫ ω in {ω | ε * Real.sqrt s < |ξ n j ω|}, ξ n j ω ^ 2 ∂P n := by
      have hset_eq : {ω'' : Ω n | ε < |T n j ω''|} = {ω'' | ε * Real.sqrt s < |ξ n j ω''|} := by
        ext ω; simp only [Set.mem_ofPred_eq, T, abs_mul, abs_of_pos hc_pos, c]
        rw [lt_inv_mul_iff₀ hsqrt_pos, mul_comm]
      have hsm_set : NullMeasurableSet {ω'' : Ω n | ε * Real.sqrt s < |ξ n j ω''|} (P n) :=
        nullMeasurableSet_lt aemeasurable_const (hξ.memLp n j).aemeasurable.norm
      have hg_eq : g j = {ω'' | ε * Real.sqrt s < |ξ n j ω''|}.indicator
          (fun ω ↦ s⁻¹ * ξ n j ω ^ 2) := by
        ext ω; dsimp only [g]; rw [hset_eq]
        by_cases hω : ε * Real.sqrt s < |ξ n j ω|
        · simp [hω, T, mul_pow, hc2]
        · simp [hω]
      rw [hg_eq, integral_indicator₀ hsm_set, integral_const_mul]
    refine (le_inv_mul_iff₀ hδ).mpr ?_
    calc δ * (P n).real {ω | δ ≤ Y ω} = ∫ _ in {ω | δ ≤ Y ω}, δ ∂P n := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in {ω | δ ≤ Y ω}, Y ω ∂P n :=
          setIntegral_mono_on₀ (integrable_const δ) hY_int.integrableOn hEm fun _ hω ↦ hω
      _ ≤ ∫ ω, Y ω ∂P n := setIntegral_le_integral hY_int hY_nn
      _ = ∑' j, ∫ ω, ((P n)[g j | ℱ n j]) ω ∂P n :=
          integral_tsum (fun j ↦ integrable_condExp.aestronglyMeasurable) hne
      _ = ∑' j, ∫ ω, g j ω ∂P n := tsum_congr fun j ↦ integral_condExp ((ℱ n).le j)
      _ = s⁻¹ * ∑' j, ∫ ω in {ω | ε * Real.sqrt s < |ξ n j ω|}, ξ n j ω ^ 2 ∂P n := by
          simp_rw [hterm_eq, tsum_mul_left]
  exact hT_mda.tendstoInDistribution_of_condLindeberg hST_meas hST_lim hVT_prob hLT_cond hZ

/-- **Self-normalized infinite martingale difference array CLT (`app:th:array_clt_final`,
unconditional Lindeberg form)**: if `s_n^2 = infiniteRowUncondVar ξ P n` is eventually positive,
`V_n^2 / s_n^2 → η` in `P n`-probability for a positive constant `η > 0`, and the unconditional
Lindeberg condition holds, then `S_inf n / √(V_n^2)` converges in distribution to `N(0, 1)`. -/
theorem IsInfiniteMartingaleDiffArray.tendstoInDistribution_div_sqrt_quadVar_of_uncondLindeberg
    {ξ : (n : ℕ) → ℕ → Ω n → ℝ} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Ω'' : Type*} {mΩ'' : MeasurableSpace Ω''} {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {Z : Ω' → ℝ} {W : Ω'' → ℝ} {η : ℝ≥0} (hη : 0 < η)
    (hξ : IsInfiniteMartingaleDiffArray ξ ℱ P)
    {S_inf : (n : ℕ) → Ω n → ℝ} (hS_meas : ∀ n, AEMeasurable (S_inf n) (P n))
    (hS_lim : ∀ n, Tendsto (fun k ↦ eLpNorm ((fun ω ↦ ∑ j ∈ Finset.range k, ξ n j ω) - S_inf n)
      2 (P n)) atTop (𝓝 0))
    (hs_pos : ∀ᶠ n in atTop, 0 < infiniteRowUncondVar ξ P n)
    (hV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |infiniteRowPredictableQuadVar ξ ℱ P n ω /
        infiniteRowUncondVar ξ P n - (η : ℝ)|}) atTop (𝓝 0))
    (hL : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (infiniteRowUncondVar ξ P n)⁻¹ *
        ∑' j, ∫ ω in {ω | ε * Real.sqrt (infiniteRowUncondVar ξ P n) < |ξ n j ω|},
          ξ n j ω ^ 2 ∂P n) atTop (𝓝 0))
    (hZ : HasLaw Z (gaussianReal 0 η) P') (hW : HasLaw W (gaussianReal 0 1) P'') :
    TendstoInDistribution
      (fun n ω ↦ S_inf n ω / Real.sqrt (infiniteRowPredictableQuadVar ξ ℱ P n ω))
      atTop W P P'' := by
  have hclt_det := hξ.tendstoInDistribution_div_sqrt_of_uncondLindeberg hS_meas hS_lim hs_pos
    hV_prob hL hZ
  let r : (n : ℕ) → Ω n → ℝ := fun n ω ↦
    Real.sqrt (infiniteRowPredictableQuadVar ξ ℱ P n ω / infiniteRowUncondVar ξ P n)
  have hV_aem (n : ℕ) : AEMeasurable (infiniteRowPredictableQuadVar ξ ℱ P n) (P n) :=
    (hξ.summable_and_integrable_infiniteRowPredictableQuadVar n).2.1.aemeasurable
  have hr_aem (n : ℕ) : AEMeasurable (r n) (P n) :=
    ((hV_aem n).div_const _).sqrt
  have hr_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |r n ω - Real.sqrt (η : ℝ)|}) atTop (𝓝 0) := by
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
      (Real.continuous_sqrt.continuousAt (x := (η : ℝ))) ε hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
      (hV_prob δ hδ_pos)
    simp only [Set.mem_ofPred_eq, r] at hω ⊢
    by_contra hlt; push Not at hlt
    exact absurd (hδ (by simpa [Real.dist_eq] using hlt)) (not_lt_of_ge hω)
  have hη_sq : (⟨(Real.sqrt (η : ℝ)) ^ 2, sq_nonneg _⟩ : ℝ≥0) = η := by
    ext; simp [Real.sq_sqrt η.coe_nonneg]
  have hdiv := @tendstoInDistribution_div_gaussianReal_std ℕ Ω' Ω'' Ω mΩ P _ mΩ' P' _ mΩ'' P'' _
    (fun n ω ↦ S_inf n ω / Real.sqrt (infiniteRowUncondVar ξ P n)) r Z W atTop _
    (Real.sqrt (η : ℝ)) (Real.sqrt_pos.mpr hη) hclt_det (hη_sq.symm ▸ hZ) hW hr_aem hr_prob
  refine tendstoInDistribution_of_ae_eq (mΩ₀ := mΩ) hdiv
    (fun n ↦ (hS_meas n).div (hV_aem n).sqrt) (hs_pos.mono fun n hn ↦ ?_)
  have hV_nn : 0 ≤ᵐ[P n] infiniteRowPredictableQuadVar ξ ℱ P n := by
    have hall : ∀ᵐ ω ∂P n, ∀ j, 0 ≤ ((P n)[fun ω' ↦ ξ n j ω' ^ 2 | ℱ n j]) ω :=
      ae_all_iff.mpr fun j ↦ condExp_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
    exact hall.mono fun ω hω ↦ tsum_nonneg hω
  filter_upwards [hV_nn] with ω hω
  have hsqrt_mul : Real.sqrt (infiniteRowPredictableQuadVar ξ ℱ P n ω /
      infiniteRowUncondVar ξ P n) * Real.sqrt (infiniteRowUncondVar ξ P n) =
      Real.sqrt (infiniteRowPredictableQuadVar ξ ℱ P n ω) := by
    rw [Real.sqrt_div hω, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hn).ne']
  dsimp only [r]
  rw [div_div, mul_comm (Real.sqrt (infiniteRowUncondVar ξ P n)), hsqrt_mul]

end InfiniteMartingaleCLT

/-! ### 3. `[Nontrivial]` Non-Vacuity Witness -/

section Witnesses

private lemma rademacher_coord_sq_ae (j : ℕ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure),
      (ω j) ^ 2 = 1 :=
  (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) j).map_eq).mono
    fun _ hω ↦ by rcases hω with h | h <;> simp [h]

/-- **Non-vacuity Rademacher infinite-sum martingale witness on `(ℕ → ℝ)`**: geometrically weighted
independent Rademacher steps `ξ n j ω = √((n + 2)⁻¹ * ((n + 1) / (n + 2)) ^ j) * ω j` satisfy
`IsInfiniteMartingaleDiffArray` with `V_n^2 = 1` a.e. and `s_n^2 = 1`, and their `limitProcess`
and self-normalized `limitProcess / √(V_n^2)` both converge in distribution to
`gaussianReal 0 1`. -/
theorem exists_infiniteMartingaleDiffArray_rademacher_witness :
    Nontrivial (ℕ → ℝ) ∧ Nontrivial ℝ ∧
      ∃ (P : ProbabilityMeasure (ℕ → ℝ)) (ℱ : Filtration ℕ inferInstance)
        (ξ : ℕ → ℕ → (ℕ → ℝ) → ℝ),
        (∀ n j, ∃ ω₁ ω₂ : ℕ → ℝ, ξ n j ω₁ ≠ ξ n j ω₂) ∧
        IsInfiniteMartingaleDiffArray ξ (fun _ ↦ ℱ) (fun _ ↦ (P : Measure (ℕ → ℝ))) ∧
        (∀ n, infiniteRowUncondVar ξ (fun _ ↦ (P : Measure (ℕ → ℝ))) n = 1) ∧
        (∀ n, infiniteRowPredictableQuadVar ξ (fun _ ↦ ℱ) (fun _ ↦ (P : Measure (ℕ → ℝ))) n =ᵐ[
          (P : Measure (ℕ → ℝ))] fun _ ↦ 1) ∧
        TendstoInDistribution
          (fun n ↦ ℱ.limitProcess (fun m ω ↦ ∑ j ∈ Finset.range m, ξ n j ω)
            (P : Measure (ℕ → ℝ)))
          atTop (id : ℝ → ℝ) (fun _ ↦ (P : Measure (ℕ → ℝ))) (gaussianReal 0 1) ∧
        TendstoInDistribution
          (fun n ω ↦ ℱ.limitProcess (fun m ω' ↦ ∑ j ∈ Finset.range m, ξ n j ω')
            (P : Measure (ℕ → ℝ)) ω /
              Real.sqrt (infiniteRowPredictableQuadVar ξ (fun _ ↦ ℱ)
                (fun _ ↦ (P : Measure (ℕ → ℝ))) n ω))
          atTop (id : ℝ → ℝ) (fun _ ↦ (P : Measure (ℕ → ℝ))) (gaussianReal 0 1) := by
  let ρ : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let P : ProbabilityMeasure (ℕ → ℝ) := ⟨Measure.infinitePi fun _ : ℕ ↦ ρ, inferInstance⟩
  let P₀ : Measure (ℕ → ℝ) := (P : Measure (ℕ → ℝ))
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have hX_sm (j : ℕ) : StronglyMeasurable (X j) := (measurable_pi_apply j).stronglyMeasurable
  have hind : iIndepFun X P₀ :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ρ) (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hmp (j : ℕ) : MeasurePreserving (X j) P₀ ρ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ) j
  let ℱnat : Filtration ℕ inferInstance := Filtration.natural X hX_sm
  let ℱ : Filtration ℕ inferInstance :=
    { seq := fun j ↦ match j with | 0 => ⊥ | j + 1 => ℱnat j
      mono' := fun i j hij ↦ by
        cases i with
        | zero => exact bot_le
        | succ i =>
          cases j with
          | zero => omega
          | succ j => exact ℱnat.mono (Nat.le_of_succ_le_succ hij)
      le' := fun j ↦ by cases j with | zero => exact bot_le | succ j => exact ℱnat.le j }
  let r : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)
  let w : ℕ → ℕ → ℝ := fun n j ↦ Real.sqrt (((n : ℝ) + 2)⁻¹ * r n ^ j)
  let ξ : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun n j ω ↦ w n j * X j ω
  have hr_nn (n : ℕ) : 0 ≤ r n := by dsimp only [r]; positivity
  have hr_lt (n : ℕ) : r n < 1 := by
    dsimp only [r]; rw [div_lt_one (by positivity)]; linarith
  have hw_pos (n j : ℕ) : 0 < w n j :=
    Real.sqrt_pos.mpr (mul_pos (by positivity) (pow_pos (by dsimp [r]; positivity) j))
  have hw_sq (n j : ℕ) : w n j ^ 2 = ((n : ℝ) + 2)⁻¹ * r n ^ j :=
    Real.sq_sqrt (mul_nonneg (by positivity) (pow_nonneg (hr_nn n) j))
  have hw_sum (n : ℕ) : HasSum (fun j ↦ w n j ^ 2) 1 := by
    simp_rw [hw_sq]
    have hg := hasSum_geometric_of_lt_one (hr_nn n) (hr_lt n) |>.mul_left ((n : ℝ) + 2)⁻¹
    convert hg using 1
    dsimp only [r]
    have hne : ((n : ℝ) + 2) ≠ 0 := by positivity
    rw [show 1 - ((n : ℝ) + 1) / ((n : ℝ) + 2) = ((n : ℝ) + 2)⁻¹ by field_simp; ring,
      inv_inv, inv_mul_cancel₀ hne]
  have hX_int (j : ℕ) : Integrable (X j) P₀ :=
    (integrable_map_measure measurable_id.aestronglyMeasurable
      (measurable_pi_apply j).aemeasurable).mp
      ((hmp j).map_eq ▸ TauCeti.Probability.integrable_rademacherMeasure _)
  have hX_mean (j : ℕ) : ∫ ω, X j ω ∂P₀ = 0 := by
    have hm := integral_map (μ := P₀) (φ := X j) (measurable_pi_apply j).aemeasurable
      (f := fun u : ℝ ↦ u) measurable_id.aestronglyMeasurable
    rw [(hmp j).map_eq] at hm; exact hm.symm.trans TauCeti.Probability.integral_id_rademacherMeasure
  have hX_sq (j : ℕ) : ∀ᵐ ω ∂P₀, X j ω ^ 2 = 1 := rademacher_coord_sq_ae j
  have hξ_int_sq (n j : ℕ) : ∫ ω, ξ n j ω ^ 2 ∂P₀ = w n j ^ 2 := by
    have hae : (fun ω ↦ ξ n j ω ^ 2) =ᵐ[P₀] fun _ ↦ w n j ^ 2 :=
      (hX_sq j).mono fun ω hω ↦ by simp only [ξ, mul_pow, hω, mul_one]
    rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hmda : IsInfiniteMartingaleDiffArray ξ (fun _ ↦ ℱ) (fun _ ↦ P₀) := by
    refine ⟨fun n j ↦ ?_, fun n ↦ by simpa only [hξ_int_sq] using (hw_sum n).summable⟩
    have hsm1 : StronglyMeasurable[ℱ (j + 1)] (X j) :=
      ((comap_measurable (X j)).mono (le_iSup₂ (f := fun i (_ : i ≤ j) ↦
        MeasurableSpace.comap (X i) inferInstance) j le_rfl) le_rfl).stronglyMeasurable
    have hX_mem : MemLp (X j) 2 P₀ :=
      (memLp_two_iff_integrable_sq (hX_sm j).aestronglyMeasurable).mpr
        ((integrable_const (1 : ℝ)).congr ((hX_sq j).mono fun _ h ↦ h.symm))
    have hcondX : P₀[X j | ℱ j] =ᵐ[P₀] 0 := by
      cases j with
      | zero => change P₀[X 0 | ⊥] =ᵐ[P₀] 0; rw [condExp_bot, hX_mean 0]; rfl
      | succ j =>
        change P₀[X (j + 1) | ℱnat j] =ᵐ[P₀] 0
        refine (iIndepFun.condExp_natural_ae_eq_of_lt hX_sm hind
          (Nat.lt_succ_self j)).trans ?_
        simp only [hX_mean (j + 1)]; rfl
    refine ⟨hsm1.const_mul _, hX_mem.const_mul _, (hX_int j).const_mul _, ?_⟩
    filter_upwards [condExp_smul (μ := P₀) (w n j) (X j) (ℱ j), hcondX] with ω h1 h2
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2
    change P₀[w n j • X j | ℱ j] ω = 0; rw [h1, h2, mul_zero]
  have hs_eq (n : ℕ) : infiniteRowUncondVar ξ (fun _ ↦ P₀) n = 1 := by
    rw [infiniteRowUncondVar_def]; simp_rw [hξ_int_sq]; exact (hw_sum n).tsum_eq
  have hV_ae (n : ℕ) :
      infiniteRowPredictableQuadVar ξ (fun _ ↦ ℱ) (fun _ ↦ P₀) n =ᵐ[P₀] fun _ ↦ 1 := by
    have hall : ∀ᵐ ω ∂P₀, ∀ j,
        (P₀[fun ω' ↦ ξ n j ω' ^ 2 | ℱ j]) ω = w n j ^ 2 := ae_all_iff.mpr fun j ↦ by
      have hsq : (fun ω' ↦ ξ n j ω' ^ 2) =ᵐ[P₀] fun _ ↦ w n j ^ 2 :=
        (hX_sq j).mono fun ω hω ↦ by simp only [ξ, mul_pow, hω, mul_one]
      filter_upwards [condExp_congr_ae (m := ℱ j) hsq] with ω hω
      rwa [condExp_const (ℱ.le j)] at hω
    filter_upwards [hall] with ω hω
    rw [infiniteRowPredictableQuadVar_def]; simp_rw [hω]; exact (hw_sum n).tsum_eq
  have hL_uncond : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (infiniteRowUncondVar ξ (fun _ ↦ P₀) n)⁻¹ *
        ∑' j, ∫ ω in {ω | ε * Real.sqrt (infiniteRowUncondVar ξ (fun _ ↦ P₀) n) < |ξ n j ω|},
          ξ n j ω ^ 2 ∂P₀) atTop (𝓝 0) := by
    intro ε hε
    have hw_bound (n j : ℕ) : w n j ≤ Real.sqrt ((n : ℝ) + 2)⁻¹ := by
      apply Real.sqrt_le_sqrt
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (hr_nn n) (hr_lt n).le)
    have hsqrt_lim : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    refine tendsto_const_nhds.congr' ((hsqrt_lim.eventually (gt_mem_nhds hε)).mono fun n hn ↦ ?_)
    have hset_zero (j : ℕ) :
        P₀ {ω | ε * Real.sqrt (infiniteRowUncondVar ξ (fun _ ↦ P₀) n) < |ξ n j ω|} = 0 := by
      rw [hs_eq n, Real.sqrt_one, mul_one,
        show {ω | ε < |ξ n j ω|} = {ω | ¬ |ξ n j ω| ≤ ε} by ext; simp [not_le]]
      refine ae_iff.mp ?_
      filter_upwards [hX_sq j] with ω hω
      have h1 : |X j ω| = 1 :=
        (sq_eq_one_iff.mp hω).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
      simpa [ξ, abs_mul, abs_of_pos (hw_pos n j), h1] using (hw_bound n j).trans hn.le
    simp [setIntegral_measure_zero _ (hset_zero _)]
  have hV_prob_1 : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P₀.real
        {ω | ε ≤ |infiniteRowPredictableQuadVar ξ (fun _ ↦ ℱ) (fun _ ↦ P₀) n ω - 1|})
        atTop (𝓝 0) := fun ε hε ↦ tendsto_const_nhds.congr fun n ↦ by
    have hcongr : P₀.real
        {ω | ε ≤ |infiniteRowPredictableQuadVar ξ (fun _ ↦ ℱ) (fun _ ↦ P₀) n ω - 1|} =
        P₀.real (∅ : Set (ℕ → ℝ)) :=
      measureReal_congr ((hV_ae n).mono fun ω hω ↦ by simp [hω, not_le_of_gt hε])
    rw [hcongr, measureReal_empty]
  have hV_prob_div : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P₀.real {ω | ε ≤ |infiniteRowPredictableQuadVar ξ (fun _ ↦ ℱ) (fun _ ↦ P₀)
        n ω / infiniteRowUncondVar ξ (fun _ ↦ P₀) n - 1|}) atTop (𝓝 0) := by
    intro ε hε
    simpa only [hs_eq, div_one] using hV_prob_1 ε hε
  have hlp_meas (n : ℕ) : AEMeasurable
      (ℱ.limitProcess (fun m ω ↦ ∑ j ∈ Finset.range m, ξ n j ω) P₀) P₀ :=
    (Filtration.stronglyMeasurable_limitProcess.mono (iSup_le fun t ↦ ℱ.le t)).aemeasurable
  have hclt_lp := hmda.tendstoInDistribution_div_sqrt_of_uncondLindeberg hlp_meas
    (fun n ↦ (hmda.tendsto_and_ae_limitProcess n).2)
    (.of_forall fun n ↦ by rw [hs_eq]; exact one_pos)
    (by simpa using hV_prob_div) hL_uncond (HasLaw.id (μ := gaussianReal 0 1))
  have hclt_lp' : TendstoInDistribution
      (fun n ↦ ℱ.limitProcess (fun m ω ↦ ∑ j ∈ Finset.range m, ξ n j ω) P₀)
      atTop (id : ℝ → ℝ) (fun _ ↦ P₀) (gaussianReal 0 1) := by
    simpa only [hs_eq, Real.sqrt_one, div_one] using hclt_lp
  have hclt_qv := hmda.tendstoInDistribution_div_sqrt_quadVar_of_uncondLindeberg (η := 1) one_pos
    hlp_meas (fun n ↦ (hmda.tendsto_and_ae_limitProcess n).2)
    (.of_forall fun n ↦ by rw [hs_eq]; exact one_pos)
    (by simpa using hV_prob_div) hL_uncond (HasLaw.id (μ := gaussianReal 0 1))
    (HasLaw.id (μ := gaussianReal 0 1))
  refine ⟨inferInstance, inferInstance, P, ℱ, ξ, fun n j ↦ ⟨fun _ ↦ 1, fun _ ↦ -1, ?_⟩,
    hmda, hs_eq, hV_ae, hclt_lp', hclt_qv⟩
  intro heq; dsimp only [ξ, X] at heq; linarith [hw_pos n j]

end Witnesses

end ProbabilityTheory
