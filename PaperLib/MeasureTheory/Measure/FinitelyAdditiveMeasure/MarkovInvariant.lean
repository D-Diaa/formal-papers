module

public import PaperLib.MeasureTheory.Measure.FinitelyAdditiveMeasure.Basic
public import PaperLib.MeasureTheory.Measure.FinitelyAdditiveMeasure.Duality
public import PaperLib.MeasureTheory.Measure.FinitelyAdditiveMeasure.YosidaHewitt
public import Mathlib.Probability.Kernel.Defs

import PaperLib.MeasureTheory.VectorMeasure.Nikodym
import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Invariant Finitely Additive Measures, Nikodým Convergence, and Kernel Restrictions

Establishes Šidak's decomposition theorem for invariant bounded finitely additive signed measures
and higher-order Markov iterates, the positive Nikodým convergence theorem on `ba(X, Σ)`, Zhdanok's
countable-additivity theorem for unique invariant finitely additive probability measures, and
restrictions of Markov transition kernels to stochastically closed measurable sets.

## Main declarations

- **Markov iterates**: `PaperLib.MeasureTheory.BoundedAddContent.markovContentOp_pow_nonneg`,
  `PaperLib.MeasureTheory.BoundedAddContent.markovContentOp_pow_apply_univ`,
  `PaperLib.MeasureTheory.BoundedAddContent.mem_probSimplex_markovContentOp_pow`,
  `PaperLib.MeasureTheory.BoundedAddContent.isCountablyAdditive_markovContentOp_pow`,
  `PaperLib.MeasureTheory.BoundedAddContent.baIntegral_markovFuncOp_pow`.
- **Šidak's decomposition theorem**:
  `PaperLib.MeasureTheory.BoundedAddContent.markovContentOp_caPart_of_invariant`,
  `PaperLib.MeasureTheory.BoundedAddContent.markovContentOp_pfaPart_of_invariant`,
  `PaperLib.MeasureTheory.BoundedAddContent.markovContentOp_pow_caPart_of_invariant`,
  `PaperLib.MeasureTheory.BoundedAddContent.markovContentOp_pow_pfaPart_of_invariant`,
  `PaperLib.MeasureTheory.BoundedAddContent.norm_inv_smul_caPart_mem_markovProbInvariantSet`,
  `PaperLib.MeasureTheory.BoundedAddContent.norm_inv_smul_pfaPart_mem_markovProbInvariantSet`.
- **Nikodým convergence and Zhdanok's unique-invariant theorem**:
  `PaperLib.MeasureTheory.BoundedAddContent.isCountablyAdditive_of_tendsto_of_nonneg`,
  `BoundedAddContent.isCountablyAdditive_of_markovProbInvariantSet_eq_singleton`.
- **Stochastically closed kernel restriction**:
  `PaperLib.MeasureTheory.BoundedAddContent.restrictKernel`,
  `PaperLib.MeasureTheory.BoundedAddContent.isMarkovKernel_restrictKernel`,
  `PaperLib.MeasureTheory.BoundedAddContent.restrictKernel_apply_real`,
  `PaperLib.MeasureTheory.BoundedAddContent.markovContentOp_extendSubtype`,
  `PaperLib.MeasureTheory.BoundedAddContent.markovContentOp_restrictSubtype_of_apply_compl_eq_zero`.

## References

- Z. Šidák, *Integral representations for transition probabilities of Markov chains with a general
  state space*, Czechoslovak Math. J. **12** (1962), 492–522,
  `doi:10.21136/cmj.1962.100535`.
- R. G. Bartle, N. Dunford, and J. Schwartz, *Weak compactness and vector measures*, Canad. J. Math.
  **7** (1955), 289–305, `doi:10.4153/cjm-1955-032-1`.
- O. Hernández-Lerma and J. B. Lasserre, *Markov Chains and Invariant Probabilities*, Birkhäuser,
  2003, `doi:10.1007/978-3-0348-8024-4`.
- K. P. S. Bhaskara Rao and M. Bhaskara Rao, *Theory of Charges*, Academic Press, 1983,
  `doi:10.1016/s0079-8169(09)x6004-6`.
- N. Dunford and J. T. Schwartz, *Linear Operators, Part I: General Theory*, John Wiley & Sons,
  1988, `ISBN:0-471-60848-3`.
- J. Diestel and J. J. Uhl, *Vector Measures*, Mathematical Surveys **15**, Amer. Math. Soc., 1977,
  `doi:10.1090/surv/015`.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal Function

namespace PaperLib.MeasureTheory

namespace BoundedAddContent

/-! ### 1. Markov Iterates and Šidak's Decomposition Theorem -/

section SidakDecomposition

variable {X : Type*} [MeasurableSpace X]

private lemma clm_pow_succ_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Op : E →L[ℝ] E) (m : ℕ) (x : E) :
    ((Op ^ (m + 1)) x) = Op (((Op ^ m) x)) := by
  rw [pow_succ']
  rfl

private lemma clm_pow_succ_apply' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Op : E →L[ℝ] E) (m : ℕ) (x : E) :
    ((Op ^ (m + 1)) x) = ((Op ^ m) (Op x)) := by
  rw [pow_succ]
  rfl

/-- Iterates of the dual Markov operator preserve nonnegativity. -/
theorem markovContentOp_pow_nonneg (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] {μ : BoundedAddContent X} (hμ : 0 ≤ μ) :
    ∀ m : ℕ, 0 ≤ ((markovContentOp κ) ^ m) μ
  | 0 => hμ
  | m + 1 => by
      rw [clm_pow_succ_apply]
      exact markovContentOp_nonneg κ (markovContentOp_pow_nonneg κ hμ m)

/-- Iterates of the dual Markov operator preserve total value on `Set.univ`. -/
theorem markovContentOp_pow_apply_univ (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] (μ : BoundedAddContent X) :
    ∀ m : ℕ, ((markovContentOp κ) ^ m) μ Set.univ = μ Set.univ
  | 0 => rfl
  | m + 1 => by
      rw [clm_pow_succ_apply, markovContentOp_apply_univ, markovContentOp_pow_apply_univ κ μ m]

/-- Iterates of the dual Markov operator map `probSimplex X` into itself. -/
theorem mem_probSimplex_markovContentOp_pow (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] {μ : BoundedAddContent X} (hμ : μ ∈ probSimplex X)
    (m : ℕ) :
    ((markovContentOp κ) ^ m) μ ∈ probSimplex X := by
  have hμ' := mem_probSimplex_iff.mp hμ
  exact mem_probSimplex_iff.mpr
    ⟨markovContentOp_pow_nonneg κ hμ'.1 m,
      (markovContentOp_pow_apply_univ κ μ m).trans hμ'.2⟩

/-- Iterates of the dual Markov operator preserve countable additivity. -/
theorem isCountablyAdditive_markovContentOp_pow (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] {μ : BoundedAddContent X} (hμ : μ.IsCountablyAdditive) :
    ∀ m : ℕ, (((markovContentOp κ) ^ m) μ).IsCountablyAdditive
  | 0 => hμ
  | m + 1 => by
      rw [clm_pow_succ_apply]
      exact IsCountablyAdditive.markovContentOp κ
        (isCountablyAdditive_markovContentOp_pow κ hμ m)

/-- Iterated duality identity $\int_X T^m f \, d\mu = \int_X f \, d(A^m \mu)$. -/
theorem baIntegral_markovFuncOp_pow (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] (μ : BoundedAddContent X)
    (f : BoundedMeasurableFun X) :
    ∀ m : ℕ,
      baIntegral μ (((markovFuncOp κ) ^ m) f) = baIntegral (((markovContentOp κ) ^ m) μ) f
  | 0 => rfl
  | m + 1 => by
      rw [clm_pow_succ_apply, clm_pow_succ_apply',
        baIntegral_markovFuncOp κ μ (((markovFuncOp κ) ^ m) f),
        baIntegral_markovFuncOp_pow κ (markovContentOp κ μ) f m]

private theorem markovContentOp_pow_caPart_of_invariant_of_nonneg
    (κ : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel κ]
    {μ : BoundedAddContent X} (hμ : 0 ≤ μ) (m : ℕ)
    (hinv : ((markovContentOp κ) ^ m) μ = μ) :
    ((markovContentOp κ) ^ m) μ.caPart = μ.caPart := by
  have hmono : ∀ k : ℕ, ((markovContentOp κ) ^ k) μ.caPart ≤ ((markovContentOp κ) ^ k) μ := by
    intro k
    induction k with
    | zero => exact caPart_le_of_nonneg hμ
    | succ k ih =>
        rw [clm_pow_succ_apply, clm_pow_succ_apply]
        exact sub_nonneg.mp
          (by rw [← map_sub]; exact markovContentOp_nonneg κ (sub_nonneg.mpr ih))
  have hca_le : ((markovContentOp κ) ^ m) μ.caPart ≤ μ := (hmono m).trans_eq hinv
  have hca_le_part : ((markovContentOp κ) ^ m) μ.caPart ≤ μ.caPart :=
    le_caPart_of_le_of_ca hμ
      (markovContentOp_pow_nonneg κ (caPart_nonneg hμ) m)
      hca_le
      (isCountablyAdditive_markovContentOp_pow κ (isCountablyAdditive_caPart μ) m)
  have hdiff0 : 0 ≤ μ.caPart - ((markovContentOp κ) ^ m) μ.caPart := sub_nonneg.mpr hca_le_part
  have huniv : (μ.caPart - ((markovContentOp κ) ^ m) μ.caPart) Set.univ = 0 := by
    rw [sub_apply, markovContentOp_pow_apply_univ κ μ.caPart m, sub_self]
  exact (sub_eq_zero.mp ((eq_zero_iff_univ_eq_zero_of_nonneg hdiff0).mpr huniv)).symm

private theorem markovContentOp_pow_totalVar_of_invariant
    (κ : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel κ]
    {μ : BoundedAddContent X} (m : ℕ) (hinv : ((markovContentOp κ) ^ m) μ = μ) :
    ((markovContentOp κ) ^ m) μ.totalVar = μ.totalVar := by
  have hmono : ∀ {α β : BoundedAddContent X}, α ≤ β →
      ((markovContentOp κ) ^ m) α ≤ ((markovContentOp κ) ^ m) β := by
    intro α β hαβ
    have hnn := markovContentOp_pow_nonneg κ (sub_nonneg.mpr hαβ) m
    rw [map_sub] at hnn
    exact sub_nonneg.mp hnn
  have h1 : μ ≤ ((markovContentOp κ) ^ m) μ.totalVar := by
    have hle : μ ≤ μ.totalVar := by
      rw [← abs_eq_totalVar]
      exact le_sup_left
    exact hinv.symm.trans_le (hmono hle)
  have h2 : -μ ≤ ((markovContentOp κ) ^ m) μ.totalVar := by
    have hle : -μ ≤ μ.totalVar := by
      rw [← abs_eq_totalVar]
      exact le_sup_right
    have hneg : -μ = ((markovContentOp κ) ^ m) (-μ) := by rw [map_neg, hinv]
    exact hneg.trans_le (hmono hle)
  have habs_le : μ.totalVar ≤ ((markovContentOp κ) ^ m) μ.totalVar := by
    rw [← abs_eq_totalVar] at h1 h2 ⊢
    exact sup_le h1 h2
  have hdiff0 : 0 ≤ ((markovContentOp κ) ^ m) μ.totalVar - μ.totalVar :=
    sub_nonneg.mpr habs_le
  have huniv : (((markovContentOp κ) ^ m) μ.totalVar - μ.totalVar) Set.univ = 0 := by
    rw [sub_apply, markovContentOp_pow_apply_univ κ μ.totalVar m, sub_self]
  exact sub_eq_zero.mp ((eq_zero_iff_univ_eq_zero_of_nonneg hdiff0).mpr huniv)

/-- **Šidak's decomposition theorem for iterates**: if $A^m \mu = \mu$, then the countably
additive part $\mu_c$ in the Alexandroff–Yosida–Hewitt decomposition also satisfies
$A^m \mu_c = \mu_c$. -/
theorem markovContentOp_pow_caPart_of_invariant
    (κ : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel κ]
    {μ : BoundedAddContent X} (m : ℕ) (hinv : ((markovContentOp κ) ^ m) μ = μ) :
    ((markovContentOp κ) ^ m) μ.caPart = μ.caPart := by
  have htv := markovContentOp_pow_totalVar_of_invariant κ m hinv
  have hpos_eq : (2 : ℝ) • μ.posPart = μ.totalVar + μ := by
    ext s _
    have hsub := DFunLike.congr_fun (posPart_sub_negPart μ) s
    rw [sub_apply] at hsub
    rw [smul_apply, totalVar_def, add_apply, add_apply]
    linarith
  have hneg_eq : (2 : ℝ) • μ.negPart = μ.totalVar - μ := by
    ext s _
    have hsub := DFunLike.congr_fun (posPart_sub_negPart μ) s
    rw [sub_apply] at hsub
    rw [smul_apply, totalVar_def, sub_apply, add_apply]
    linarith
  have hpos_inv : ((markovContentOp κ) ^ m) μ.posPart = μ.posPart := by
    apply smul_right_injective (BoundedAddContent X) (two_ne_zero : (2 : ℝ) ≠ 0)
    change (2 : ℝ) • ((markovContentOp κ) ^ m) μ.posPart = (2 : ℝ) • μ.posPart
    rw [← map_smul, hpos_eq, map_add, htv, hinv]
  have hneg_inv : ((markovContentOp κ) ^ m) μ.negPart = μ.negPart := by
    apply smul_right_injective (BoundedAddContent X) (two_ne_zero : (2 : ℝ) ≠ 0)
    change (2 : ℝ) • ((markovContentOp κ) ^ m) μ.negPart = (2 : ℝ) • μ.negPart
    rw [← map_smul, hneg_eq, map_sub, htv, hinv]
  have hca_split : μ.caPart = μ.posPart.caPart - μ.negPart.caPart := by
    have hsum :
        (μ.posPart.caPart - μ.negPart.caPart) + (μ.posPart.pfaPart - μ.negPart.pfaPart) = μ := by
      calc (μ.posPart.caPart - μ.negPart.caPart) + (μ.posPart.pfaPart - μ.negPart.pfaPart)
        _ = (μ.posPart.caPart + μ.posPart.pfaPart) - (μ.negPart.caPart + μ.negPart.pfaPart) := by
            abel
        _ = μ.posPart - μ.negPart := by rw [caPart_add_pfaPart, caPart_add_pfaPart]
        _ = μ := posPart_sub_negPart μ
    rw [← (eq_caPart_and_pfaPart_of_add
      ((isCountablyAdditive_caPart μ.posPart).sub (isCountablyAdditive_caPart μ.negPart))
      ((isPurelyFinitelyAdditive_pfaPart μ.posPart).sub
        (isPurelyFinitelyAdditive_pfaPart μ.negPart))
      hsum).1]
  rw [hca_split, map_sub,
    markovContentOp_pow_caPart_of_invariant_of_nonneg κ μ.posPart_nonneg m hpos_inv,
    markovContentOp_pow_caPart_of_invariant_of_nonneg κ μ.negPart_nonneg m hneg_inv]

/-- **Šidak's decomposition theorem for iterates (purely finitely additive part)**: if
$A^m \mu = \mu$, then $A^m \mu_p = \mu_p$. -/
theorem markovContentOp_pow_pfaPart_of_invariant
    (κ : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel κ]
    {μ : BoundedAddContent X} (m : ℕ) (hinv : ((markovContentOp κ) ^ m) μ = μ) :
    ((markovContentOp κ) ^ m) μ.pfaPart = μ.pfaPart := by
  rw [pfaPart_def, map_sub, hinv, markovContentOp_pow_caPart_of_invariant κ m hinv]

/-- **Šidak's decomposition theorem (countably additive part)**: if $A\mu = \mu$, then
$A\mu_c = \mu_c$. -/
theorem markovContentOp_caPart_of_invariant
    (κ : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel κ]
    {μ : BoundedAddContent X} (hinv : markovContentOp κ μ = μ) :
    markovContentOp κ μ.caPart = μ.caPart := by
  simpa using markovContentOp_pow_caPart_of_invariant κ 1 (by simpa using hinv)

/-- **Šidak's decomposition theorem (purely finitely additive part)**: if $A\mu = \mu$, then
$A\mu_p = \mu_p$. -/
theorem markovContentOp_pfaPart_of_invariant
    (κ : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel κ]
    {μ : BoundedAddContent X} (hinv : markovContentOp κ μ = μ) :
    markovContentOp κ μ.pfaPart = μ.pfaPart := by
  simpa using markovContentOp_pow_pfaPart_of_invariant κ 1 (by simpa using hinv)

/-- Normalizing a nonzero countably additive part of an $A$-invariant probability charge yields an
$A$-invariant countably additive probability measure. -/
theorem norm_inv_smul_caPart_mem_markovProbInvariantSet
    (κ : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel κ]
    {μ : BoundedAddContent X} (hμ : μ ∈ markovProbInvariantSet κ) (hca : μ.caPart ≠ 0) :
    (‖μ.caPart‖⁻¹ • μ.caPart) ∈ markovProbInvariantSet κ := by
  obtain ⟨hprob, hinv⟩ := (mem_markovProbInvariantSet_iff κ).mp hμ
  have hnn : 0 ≤ μ.caPart := caPart_nonneg (mem_probSimplex_iff.mp hprob).1
  have hpos : 0 < ‖μ.caPart‖ := norm_pos_iff.mpr hca
  have huniv : μ.caPart Set.univ = ‖μ.caPart‖ := (norm_eq_univ_of_nonneg hnn).symm
  rw [mem_markovProbInvariantSet_iff, mem_probSimplex_iff]
  refine ⟨⟨smul_nonneg (inv_nonneg.mpr hpos.le) hnn, ?_⟩, ?_⟩
  · rw [smul_apply, huniv, inv_mul_cancel₀ hpos.ne']
  · rw [map_smul, markovContentOp_caPart_of_invariant κ hinv]

/-- Normalizing a nonzero purely finitely additive part of an $A$-invariant probability charge
yields an $A$-invariant purely finitely additive probability measure. -/
theorem norm_inv_smul_pfaPart_mem_markovProbInvariantSet
    (κ : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel κ]
    {μ : BoundedAddContent X} (hμ : μ ∈ markovProbInvariantSet κ) (hpfa : μ.pfaPart ≠ 0) :
    (‖μ.pfaPart‖⁻¹ • μ.pfaPart) ∈ markovProbInvariantSet κ := by
  obtain ⟨hprob, hinv⟩ := (mem_markovProbInvariantSet_iff κ).mp hμ
  have hnn : 0 ≤ μ.pfaPart := pfaPart_nonneg (mem_probSimplex_iff.mp hprob).1
  have hpos : 0 < ‖μ.pfaPart‖ := norm_pos_iff.mpr hpfa
  have huniv : μ.pfaPart Set.univ = ‖μ.pfaPart‖ := (norm_eq_univ_of_nonneg hnn).symm
  rw [mem_markovProbInvariantSet_iff, mem_probSimplex_iff]
  refine ⟨⟨smul_nonneg (inv_nonneg.mpr hpos.le) hnn, ?_⟩, ?_⟩
  · rw [smul_apply, huniv, inv_mul_cancel₀ hpos.ne']
  · rw [map_smul, markovContentOp_pfaPart_of_invariant κ hinv]

end SidakDecomposition

/-! ### 2. Nikodým Convergence and Zhdanok's Unique-Invariant Theorem -/

section NikodymZhdanok

variable {X : Type*} [MeasurableSpace X]

/-- **Nikodým convergence theorem for `BoundedAddContent`**: if a sequence of countably
additive bounded contents converges setwise on every measurable set to `μ : BoundedAddContent X`,
then `μ` is countably additive. -/
theorem isCountablyAdditive_of_tendsto_of_nonneg {u : ℕ → BoundedAddContent X}
    (hu_ca : ∀ n, (u n).IsCountablyAdditive) {μ : BoundedAddContent X}
    (h_tendsto : ∀ s, MeasurableSet s → Tendsto (fun n ↦ u n s) atTop (𝓝 (μ s))) :
    μ.IsCountablyAdditive := by
  rw [isCountablyAdditive_def]
  intro A hA_meas hA_disj
  exact VectorMeasure.hasSum_limit_of_tendsto
    (μ := fun n ↦ (u n).toSignedMeasure (hu_ca n))
    (fun s hs ↦ by simpa only [toSignedMeasure_apply] using h_tendsto s hs) hA_meas hA_disj

private lemma finset_sum_apply_content {ι : Type*} (I : Finset ι)
    (f : ι → BoundedAddContent X) (s : Set X) :
    (∑ i ∈ I, f i) s = ∑ i ∈ I, f i s := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | @insert a I ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private def cesaro (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] (x₀ : X) (n : ℕ) : BoundedAddContent X :=
  ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ k ∈ Finset.range (n + 1), ((markovContentOp κ) ^ k) (dirac x₀)

private lemma dirac_nonneg (x : X) : 0 ≤ (dirac x : BoundedAddContent X) := by
  rw [nonneg_iff]
  intro s hs
  rw [dirac_apply x hs]
  by_cases hx : x ∈ s <;> simp [hx]

private lemma dirac_isCountablyAdditive (x : X) :
    (dirac x : BoundedAddContent X).IsCountablyAdditive := by
  rw [isCountablyAdditive_iff_exists_signedMeasure]
  refine ⟨(Measure.dirac x).toSignedMeasure, fun A hA ↦ ?_⟩
  rw [Measure.toSignedMeasure_apply_measurable hA, measureReal_def, Measure.dirac_apply' x hA,
    dirac_apply x hA]
  by_cases hx : x ∈ A <;> simp [hx]

private lemma cesaro_mem_caProbSimplex (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] (x₀ : X) (n : ℕ) :
    cesaro κ x₀ n ∈ caProbSimplex X := by
  let μ₀ : BoundedAddContent X := dirac x₀
  have hμ₀_prob : μ₀ ∈ probSimplex X :=
    mem_probSimplex_iff.mpr ⟨dirac_nonneg x₀, by simp [μ₀, dirac_apply]⟩
  have hμ₀_ca : μ₀.IsCountablyAdditive := dirac_isCountablyAdditive x₀
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  refine mem_caProbSimplex_iff.mpr ⟨?_, ?_, ?_⟩
  · refine smul_nonneg (inv_nonneg.mpr hpos.le) ?_
    intro s hs
    rw [finset_sum_apply_content]
    exact Finset.sum_nonneg fun k _ ↦
      (mem_probSimplex_iff.mp (mem_probSimplex_markovContentOp_pow κ hμ₀_prob k)).1 s hs
  · rw [cesaro, smul_apply, finset_sum_apply_content]
    have hsum : ∑ k ∈ Finset.range (n + 1), ((markovContentOp κ) ^ k) μ₀ Set.univ =
        ((n + 1 : ℕ) : ℝ) := by
      simp_rw [(mem_probSimplex_iff.mp (mem_probSimplex_markovContentOp_pow κ hμ₀_prob _)).2]
      simp
    rw [hsum, inv_mul_cancel₀ hpos.ne']
  · rw [← mem_caSubmodule_iff, cesaro]
    exact (caSubmodule X).smul_mem _
      ((caSubmodule X).sum_mem fun k _ ↦
        mem_caSubmodule_iff.mpr (isCountablyAdditive_markovContentOp_pow κ hμ₀_ca k))

private lemma abs_baIntegral_sub_markovFuncOp_cesaro_le (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] (x₀ : X)
    (f : BoundedMeasurableFun X) (n : ℕ) :
    |baIntegral (cesaro κ x₀ n) (markovFuncOp κ f - f)| ≤
      (2 * ‖f‖) / ((n + 1 : ℕ) : ℝ) := by
  let μ₀ : BoundedAddContent X := dirac x₀
  have hμ₀ : μ₀ ∈ probSimplex X :=
    mem_probSimplex_iff.mpr ⟨dirac_nonneg x₀, by simp [μ₀, dirac_apply]⟩
  let T := markovFuncOp κ
  let A := markovContentOp κ
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hμ₀' := mem_probSimplex_iff.mp hμ₀
  have hnorm_μ₀ : ‖μ₀‖ = 1 := (norm_eq_univ_of_nonneg hμ₀'.1).trans hμ₀'.2
  have hsum :
      ∑ k ∈ Finset.range (n + 1), baIntegral ((A ^ k) μ₀) (T f - f) =
        baIntegral μ₀ ((T ^ (n + 1)) f - f) := by
    have hterm (k : ℕ) :
        baIntegral ((A ^ k) μ₀) (T f - f) =
          baIntegral μ₀ ((T ^ (k + 1)) f) - baIntegral μ₀ ((T ^ k) f) := by
      rw [← baIntegral_markovFuncOp_pow κ μ₀ (T f - f) k, map_sub, baIntegral_sub_right,
        clm_pow_succ_apply']
    simp_rw [hterm]
    rw [Finset.sum_range_sub (fun k ↦ baIntegral μ₀ ((T ^ k) f)) (n + 1),
      baIntegral_sub_right]
    rfl
  have hnorm_Tf : ∀ k : ℕ, ‖(T ^ k) f‖ ≤ ‖f‖ := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
        rw [clm_pow_succ_apply]
        exact ((T.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (norm_markovFuncOp_le_one κ) (norm_nonneg _))).trans
          (by simpa using ih)
  have hnorm_diff : ‖(T ^ (n + 1)) f - f‖ ≤ 2 * ‖f‖ := by
    calc ‖(T ^ (n + 1)) f - f‖
      _ ≤ ‖(T ^ (n + 1)) f‖ + ‖f‖ := norm_sub_le _ _
      _ ≤ ‖f‖ + ‖f‖ := add_le_add_left (hnorm_Tf (n + 1)) _
      _ = 2 * ‖f‖ := by ring
  have hlin :
      baIntegral (cesaro κ x₀ n) (T f - f) =
        ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), baIntegral ((A ^ k) μ₀) (T f - f) := by
    rw [cesaro, baIntegral_smul_left]
    congr 1
    induction (Finset.range (n + 1)) using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, baIntegral_add_left, ih]
  rw [hlin, hsum, abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le), div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hpos.le)
  calc |baIntegral μ₀ ((T ^ (n + 1)) f - f)|
    _ ≤ ‖μ₀‖ * ‖(T ^ (n + 1)) f - f‖ := abs_baIntegral_le μ₀ _
    _ ≤ 1 * (2 * ‖f‖) := mul_le_mul hnorm_μ₀.le hnorm_diff (norm_nonneg _) zero_le_one
    _ = 2 * ‖f‖ := one_mul _

/-- **Zhdanok's theorem on countable additivity of a unique invariant measure**: if a Markov
transition kernel on a nonempty measurable space admits a unique invariant finitely additive
probability measure `μ`, then `μ` is countably additive. -/
theorem isCountablyAdditive_of_markovProbInvariantSet_eq_singleton [Nonempty X]
    (κ : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel κ]
    {μ : BoundedAddContent X} (huniq : markovProbInvariantSet κ = {μ}) :
    μ.IsCountablyAdditive := by
  let x₀ : X := Classical.arbitrary X
  have hν_ca : ∀ n, (cesaro κ x₀ n).IsCountablyAdditive :=
    fun n ↦ (mem_caProbSimplex_iff.mp (cesaro_mem_caProbSimplex κ x₀ n)).2.2
  have hν_prob : ∀ n, cesaro κ x₀ n ∈ probSimplex X := fun n ↦
    mem_probSimplex_iff.mpr
      ⟨(mem_caProbSimplex_iff.mp (cesaro_mem_caProbSimplex κ x₀ n)).1,
        (mem_caProbSimplex_iff.mp (cesaro_mem_caProbSimplex κ x₀ n)).2.1⟩
  refine isCountablyAdditive_of_tendsto_of_nonneg hν_ca fun s hs ↦ ?_
  by_contra hnot
  rw [Metric.tendsto_atTop, not_forall] at hnot
  obtain ⟨ε, hnot⟩ := hnot
  push Not at hnot
  obtain ⟨hε, hfreq⟩ := hnot
  let φ : ℕ → ℕ := Nat.rec (hfreq 0).choose fun k prev ↦ (hfreq (prev + 1)).choose
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hfreq (φ k + 1)).choose_spec.1
  have hφ_far : ∀ k, ε ≤ dist (cesaro κ x₀ (φ k) s) (μ s) := fun k ↦ by
    cases k with
    | zero => exact (hfreq 0).choose_spec.2
    | succ k => exact (hfreq (φ k + 1)).choose_spec.2
  let wseq : ℕ → WeakDual ℝ (BoundedMeasurableFun X) :=
    fun n ↦ StrongDual.toWeakDual (toDual (cesaro κ x₀ (φ n)))
  have hw_mem : ∀ n, wseq n ∈
      WeakDual.toStrongDual ⁻¹'
        Metric.closedBall (0 : StrongDual ℝ (BoundedMeasurableFun X)) 1 := by
    intro n
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    change ‖toDual (cesaro κ x₀ (φ n))‖ ≤ 1
    have hprob_n := mem_probSimplex_iff.mp (hν_prob (φ n))
    rw [norm_toDual, norm_eq_univ_of_nonneg hprob_n.1, hprob_n.2]
  obtain ⟨Λ₀, -, hΛ₀_cl⟩ :=
    (WeakDual.isCompact_closedBall (0 : StrongDual ℝ (BoundedMeasurableFun X)) 1).exists_clusterPt
      (Filter.tendsto_principal.mpr (Eventually.of_forall (f := (Filter.atTop : Filter ℕ)) hw_mem))
  let η : BoundedAddContent X := ofDual (WeakDual.toStrongDual Λ₀)
  have heval_cl (f : BoundedMeasurableFun X) :
      ClusterPt (baIntegral η f) (map (fun n ↦ baIntegral (cesaro κ x₀ (φ n)) f) atTop) := by
    have hcont : Continuous (fun Λ : WeakDual ℝ (BoundedMeasurableFun X) ↦ Λ f) :=
      WeakDual.eval_continuous f
    have hcl1 : ClusterPt (Λ₀ f)
        (map (fun n ↦ (fun Λ : WeakDual ℝ (BoundedMeasurableFun X) ↦ Λ f) (wseq n)) atTop) :=
      hΛ₀_cl.map (f := fun Λ : WeakDual ℝ (BoundedMeasurableFun X) ↦ Λ f)
        hcont.continuousAt tendsto_map
    have hΛ₀_eq : Λ₀ f = baIntegral η f := by
      have h := DFunLike.congr_fun (toDual_ofDual (WeakDual.toStrongDual Λ₀)) f
      rw [toDual_apply] at h
      exact h.symm
    simpa [wseq, toDual_apply, hΛ₀_eq] using hcl1
  have hη_prob : η ∈ probSimplex X := by
    rw [mem_probSimplex_iff]
    refine ⟨baIntegral_nonneg_iff_forall.mpr fun f hf ↦ ?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      obtain ⟨N, hN⟩ :=
        (Filter.frequently_map.mp
          ((clusterPt_iff_frequently.mp (heval_cl f)) _ (Iio_mem_nhds hlt))).exists
      exact not_lt_of_ge
        (baIntegral_nonneg (mem_probSimplex_iff.mp (hν_prob (φ N))).1 hf) hN
    · rw [← baIntegral_one]
      by_contra hne
      have hpos_dist : 0 < |baIntegral η 1 - 1| := abs_pos.mpr (sub_ne_zero.mpr hne)
      obtain ⟨N, hN⟩ :=
        (Filter.frequently_map.mp
          ((clusterPt_iff_frequently.mp (heval_cl 1)) _
            (Metric.ball_mem_nhds (baIntegral η 1) hpos_dist))).exists
      rw [Metric.mem_ball, Real.dist_eq, baIntegral_one,
        (mem_probSimplex_iff.mp (hν_prob (φ N))).2, abs_sub_comm] at hN
      exact lt_irrefl _ hN
  have hη_inv : markovContentOp κ η = η := by
    rw [← sub_eq_zero]
    refine (rieszDualEquiv (X := X)).injective ?_
    ext f
    simp only [rieszDualEquiv_apply, toDual_apply, baIntegral_sub_left,
      ← baIntegral_markovFuncOp κ η f, ← baIntegral_sub_right, map_zero,
      _root_.zero_apply]
    have h0_seq :
        Tendsto (fun n ↦ baIntegral (cesaro κ x₀ (φ n)) (markovFuncOp κ f - f)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero (g := fun n : ℕ ↦ (2 * ‖f‖) / ((φ n + 1 : ℕ) : ℝ))
        (fun _ ↦ norm_nonneg _)
        (fun n ↦ by
          rw [Real.norm_eq_abs]
          exact abs_baIntegral_sub_markovFuncOp_cesaro_le κ x₀ f (φ n)) ?_
      have hgrow : Tendsto (fun n : ℕ ↦ ((φ n + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp
          ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
      simpa using tendsto_const_nhds.div_atTop hgrow
    by_contra hne0
    let c : ℝ := baIntegral η (markovFuncOp κ f - f)
    have hc_pos : 0 < |c| / 2 := half_pos (abs_pos.mpr hne0)
    have hev : ∀ᶠ n in atTop,
        |baIntegral (cesaro κ x₀ (φ n)) (markovFuncOp κ f - f)| < |c| / 2 := by
      have hb := (Metric.tendsto_atTop.mp h0_seq) (|c| / 2) hc_pos
      obtain ⟨M, hM⟩ := hb
      exact Filter.eventually_atTop.mpr ⟨M, fun n hn ↦ by
        simpa [Real.dist_eq] using hM n hn⟩
    have hfr := Filter.frequently_map.mp
      ((clusterPt_iff_frequently.mp (heval_cl (markovFuncOp κ f - f))) _
        (Metric.ball_mem_nhds c hc_pos))
    obtain ⟨N, hN_fr, hN_ev⟩ := (hfr.and_eventually hev).exists
    rw [Metric.mem_ball, Real.dist_eq] at hN_fr
    have htri : |c| ≤ |baIntegral (cesaro κ x₀ (φ N)) (markovFuncOp κ f - f) - c| +
        |baIntegral (cesaro κ x₀ (φ N)) (markovFuncOp κ f - f)| := by
      calc |c| = |(c - baIntegral (cesaro κ x₀ (φ N)) (markovFuncOp κ f - f)) +
              baIntegral (cesaro κ x₀ (φ N)) (markovFuncOp κ f - f)| := by ring_nf
        _ ≤ |c - baIntegral (cesaro κ x₀ (φ N)) (markovFuncOp κ f - f)| +
              |baIntegral (cesaro κ x₀ (φ N)) (markovFuncOp κ f - f)| := abs_add_le _ _
        _ = |baIntegral (cesaro κ x₀ (φ N)) (markovFuncOp κ f - f) - c| +
              |baIntegral (cesaro κ x₀ (φ N)) (markovFuncOp κ f - f)| := by rw [abs_sub_comm]
    linarith
  have hη_eq : η = μ := by
    have hmem : η ∈ markovProbInvariantSet κ :=
      (mem_markovProbInvariantSet_iff κ).mpr ⟨hη_prob, hη_inv⟩
    rw [huniq, mem_singleton_iff] at hmem
    exact hmem
  have h_ind := heval_cl (BoundedMeasurableFun.indicator s hs)
  simp_rw [baIntegral_indicator _ hs, hη_eq] at h_ind
  obtain ⟨N, hN⟩ :=
    (Filter.frequently_map.mp
      ((clusterPt_iff_frequently.mp h_ind) _ (Metric.ball_mem_nhds (μ s) hε))).exists
  exact not_lt_of_ge (hφ_far N) hN

end NikodymZhdanok

/-! ### 3. Markov Kernel Restriction to a Stochastically Closed Measurable Subset -/

section RestrictKernel

variable {X : Type*} [MeasurableSpace X]

/-- Restrict a Markov transition kernel `κ` on `X` to a measurable set `D : Set X` that is
stochastically closed (`∀ x ∈ D, κ x D = 1`). -/
def restrictKernel (κ : ProbabilityTheory.Kernel X X)
    {D : Set X} (hD : MeasurableSet D) (_hclosed : ∀ x ∈ D, κ x D = 1) :
    ProbabilityTheory.Kernel D D where
  toFun x := (κ x.1).comap Subtype.val
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
    have h_eq : (fun x : D ↦ ((κ x.1).comap Subtype.val) E) =
        fun x : D ↦ κ x.1 (Subtype.val '' E) := by
      ext x
      exact (MeasurableEmbedding.subtype_coe hD).comap_apply (κ x.1) E
    rw [h_eq]
    exact (κ.measurable_coe (hD.subtype_image hE)).comp measurable_subtype_coe

theorem restrictKernel_apply (κ : ProbabilityTheory.Kernel X X)
    {D : Set X} (hD : MeasurableSet D)
    (hclosed : ∀ x ∈ D, κ x D = 1) (x : D) (E : Set D) :
    restrictKernel κ hD hclosed x E = κ x.1 (Subtype.val '' E) :=
  (MeasurableEmbedding.subtype_coe hD).comap_apply (κ x.1) E

theorem restrictKernel_apply_real (κ : ProbabilityTheory.Kernel X X)
    {D : Set X} (hD : MeasurableSet D)
    (hclosed : ∀ x ∈ D, κ x D = 1) (x : D) (E : Set D) :
    (restrictKernel κ hD hclosed x).real E = (κ x.1).real (Subtype.val '' E) := by
  rw [measureReal_def, measureReal_def, restrictKernel_apply]

instance isMarkovKernel_restrictKernel (κ : ProbabilityTheory.Kernel X X)
    {D : Set X} (hD : MeasurableSet D)
    (hclosed : ∀ x ∈ D, κ x D = 1) :
    ProbabilityTheory.IsMarkovKernel (restrictKernel κ hD hclosed) where
  isProbabilityMeasure x := by
    refine ⟨?_⟩
    rw [restrictKernel_apply, Subtype.coe_image_univ, hclosed x.1 x.2]

private noncomputable def restrictFunCLM (D : Set X) :
    BoundedMeasurableFun X →L[ℝ] BoundedMeasurableFun D :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ BoundedMeasurableFun.ofFun (fun x : D ↦ h x.1)
        (h.measurable.comp measurable_subtype_coe)
        ⟨‖h‖, fun x ↦ h.abs_apply_le_norm x.1⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun h ↦ by
      rw [one_mul]
      refine (BoundedMeasurableFun.norm_le (norm_nonneg h)).2 fun x ↦ ?_
      exact h.abs_apply_le_norm x.1

private lemma restrictFunCLM_apply (D : Set X) (h : BoundedMeasurableFun X) (x : D) :
    restrictFunCLM D h x = h x.1 := rfl

private lemma baIntegral_extendSubtype_indicator (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] {D : Set X} (hD : MeasurableSet D)
    (hclosed : ∀ x ∈ D, κ x D = 1) (ν : BoundedAddContent D) {s : Set X} (hs : MeasurableSet s) :
    baIntegral (extendSubtype ν) (markovFuncOp κ (BoundedMeasurableFun.indicator s hs)) =
      baIntegral ν
        (markovFuncOp (restrictKernel κ hD hclosed)
          (BoundedMeasurableFun.indicator (Subtype.val ⁻¹' s)
            (hs.preimage measurable_subtype_coe))) := by
  let κD := restrictKernel κ hD hclosed
  let hpre : MeasurableSet (Subtype.val ⁻¹' s : Set D) := hs.preimage measurable_subtype_coe
  let f : BoundedMeasurableFun X := markovFuncOp κ (BoundedMeasurableFun.indicator s hs)
  let g : BoundedMeasurableFun D := markovFuncOp κD (BoundedMeasurableFun.indicator _ hpre)
  have hfg : ∀ x : D, f x.1 = g x := by
    intro x
    rw [markovFuncOp_indicator κ hs x.1, markovFuncOp_indicator κD hpre x,
      restrictKernel_apply_real κ hD hclosed x (Subtype.val ⁻¹' s),
      Subtype.image_preimage_coe]
    have hsplit : κ x.1 s = κ x.1 (s ∩ D) + κ x.1 (s \ D) := by
      conv_lhs => rw [← Set.inter_union_sdiff s D]
      exact measure_union disjoint_inf_sdiff (hs.diff hD)
    have hzero : κ x.1 (s \ D) = 0 := by
      refine le_antisymm ?_ bot_le
      calc κ x.1 (s \ D) ≤ κ x.1 Dᶜ := measure_mono (Set.sdiff_subset_compl s D)
        _ = 1 - κ x.1 D := prob_compl_eq_one_sub hD
        _ = 0 := by rw [hclosed x.1 x.2]; norm_num
    rw [measureReal_def, measureReal_def, hsplit, hzero, add_zero, inter_comm]
  have hclm : (toDual ν).comp (restrictFunCLM D) = toDual (extendSubtype ν) := by
    refine ContinuousLinearMap.ext fun h ↦
      congrFun (BoundedMeasurableFun.denseRange_ofSimpleFunc.equalizer
        ((toDual ν).comp (restrictFunCLM D)).continuous
        (toDual (extendSubtype ν)).continuous (funext fun q ↦ ?_)) h
    induction q using SimpleFunc.induction with
    | @const c t ht =>
      dsimp only [Function.comp_apply]
      rw [BoundedMeasurableFun.ofSimpleFunc_piecewise_const_zero t ht c, map_smul, map_smul,
        ContinuousLinearMap.comp_apply, toDual_apply, toDual_apply, baIntegral_indicator]
      congr 1
      have hpre_t : MeasurableSet (Subtype.val ⁻¹' t : Set D) :=
        ht.preimage measurable_subtype_coe
      have heq_ind :
          restrictFunCLM D (BoundedMeasurableFun.indicator t ht) =
            BoundedMeasurableFun.indicator (Subtype.val ⁻¹' t) hpre_t := by
        ext x
        rw [restrictFunCLM_apply]
        by_cases hx : x ∈ Subtype.val ⁻¹' t
        · simp [hx, Set.mem_preimage.mp hx]
        · simp [hx, Set.mem_preimage.not.mp hx]
      rw [heq_ind, baIntegral_indicator _ hpre_t, extendSubtype_apply ν ht]
    | @add q₁ q₂ _ hq₁ hq₂ =>
      dsimp only [Function.comp_apply] at hq₁ hq₂ ⊢
      simp only [map_add, hq₁, hq₂]
  have hf_eq : restrictFunCLM D f = g := by
    ext x
    exact hfg x
  have hres := DFunLike.congr_fun hclm f
  simp only [ContinuousLinearMap.comp_apply, toDual_apply, hf_eq] at hres
  exact hres.symm

/-- Zero-extension intertwines the restricted dual Markov operator with the ambient dual Markov
operator: $A(\widetilde{\nu}) = \widetilde{A_D \nu}$. -/
theorem markovContentOp_extendSubtype (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] {D : Set X} (hD : MeasurableSet D)
    (hclosed : ∀ x ∈ D, κ x D = 1) (ν : BoundedAddContent D) :
    markovContentOp κ (extendSubtype ν) =
      extendSubtype (markovContentOp (restrictKernel κ hD hclosed) ν) := by
  ext s hs
  rw [markovContentOp_apply κ (extendSubtype ν) hs,
    extendSubtype_apply _ hs,
    markovContentOp_apply (restrictKernel κ hD hclosed) ν (hs.preimage measurable_subtype_coe),
    baIntegral_extendSubtype_indicator κ hD hclosed ν hs]

/-- If `μ` has zero total variation on `Dᶜ`, then restricting `μ` to `D` intertwines `A` with
`A_D`: `(A μ)|_D = A_D (μ|_D)`. -/
theorem markovContentOp_restrictSubtype_of_totalVar_compl_eq_zero
    (κ : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel κ]
    {D : Set X} (hD : MeasurableSet D) (hclosed : ∀ x ∈ D, κ x D = 1)
    {μ : BoundedAddContent X} (hsupp : μ.totalVar Dᶜ = 0) :
    (markovContentOp κ μ).restrictSubtype hD =
      markovContentOp (restrictKernel κ hD hclosed) (μ.restrictSubtype hD) := by
  have hμ_ext : extendSubtype (μ.restrictSubtype hD) = μ := by
    ext s hs
    rw [extendSubtype_restrictSubtype μ hD, restrictSet_apply μ hD hs]
    have hsplit : μ s = μ (s ∩ D) + μ (s \ D) := by
      conv_lhs => rw [← Set.inter_union_sdiff s D]
      exact μ.apply_union (hs.inter hD) (hs.diff hD) disjoint_inf_sdiff
    have hzero : μ (s \ D) = 0 := by
      have habs : |μ (s \ D)| ≤ μ.totalVar Dᶜ :=
        (abs_apply_le_totalVar μ (s \ D)).trans
          (mono_of_nonneg μ.totalVar_nonneg (hs.diff hD) hD.compl (Set.sdiff_subset_compl s D))
      rw [hsupp] at habs
      exact abs_nonpos_iff.mp habs
    linarith
  conv_lhs => rw [← hμ_ext]
  rw [markovContentOp_extendSubtype κ hD hclosed (μ.restrictSubtype hD),
    restrictSubtype_extendSubtype hD]

/-- Nonnegative specialization: if `0 ≤ μ` and `μ Dᶜ = 0`, then `(A μ)|_D = A_D (μ|_D)`. -/
theorem markovContentOp_restrictSubtype_of_apply_compl_eq_zero
    (κ : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel κ]
    {D : Set X} (hD : MeasurableSet D) (hclosed : ∀ x ∈ D, κ x D = 1)
    {μ : BoundedAddContent X} (hμ : 0 ≤ μ) (hsupp : μ Dᶜ = 0) :
    (markovContentOp κ μ).restrictSubtype hD =
      markovContentOp (restrictKernel κ hD hclosed) (μ.restrictSubtype hD) :=
  markovContentOp_restrictSubtype_of_totalVar_compl_eq_zero κ hD hclosed
    (by rw [totalVar_eq_self_of_nonneg hμ, hsupp])

end RestrictKernel

end BoundedAddContent

end PaperLib.MeasureTheory
