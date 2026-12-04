module

public import PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy

/-!
# Sequential Gibbs Tilting and Radon–Nikodym Chain Rules

This module develops sequential Boltzmann–Gibbs tilting over an arbitrary reference measure $Q$
on a measurable space $(\alpha, \mathcal{B})$: given inverse temperatures $(\beta_k)_{k \in
\mathbb{N}}$ and Hamiltonians $(H_k)_{k \in \mathbb{N}}$, the **sequential Gibbs reference
chain** `PaperLib.MeasureTheory.seqGibbsRef` is defined recursively by $Q_0 = Q$ and
$Q_{k+1} = \gamma_{Q_k, \beta_k, H_k}$, with **sequential Gibbs measures**
`PaperLib.MeasureTheory.seqGibbsMeasure` given by $P_k = Q_{k+1}$.

Assuming step-by-step exponential integrability $e^{-\beta_j H_j} \in L^1(Q_j)$ for $j \le k$,
we establish:
- **Log-additive closed form**: $e^{-S_k} \in L^1(Q)$ and $P_k = \gamma_{Q, 1, S_k}$ for
  $S_k = \sum_{j=0}^k \beta_j H_j$, together with automatic $\sigma$-finiteness of $Q$, the
  explicit Radon–Nikodym derivative $\frac{dP_k}{dQ}$, and probability-measure instances whenever
  $Q \neq 0$;
- **Mutual absolute continuity and telescoping chain rules**: $Q \ll Q_m \ll Q$, the chain-rule
  factorization $\frac{dP_k}{dQ} = \frac{dQ_k}{dQ} \frac{dP_k}{dQ_k}$, and the telescoping product
  $\frac{dQ_m}{dQ} = \prod_{j=0}^{m-1} \frac{dP_j}{dQ_j}$ $Q$-almost everywhere;
- **Single-step reference change**: $\frac{dP_k}{dQ_k} = \frac{d\gamma_{Q,\beta_k,H_k}}{dQ}
  \exp(C_k)$ $Q$-almost everywhere for the scalar shift `PaperLib.MeasureTheory.seqGibbsConst`;
- **Automatic integrability for finite references and nonnegative potentials**: when $Q$ is finite
  and $\beta_j H_j \ge 0$ $Q$-a.e., step exponential integrability holds automatically and each
  $\beta_j H_j$ (hence $S_k$) is integrable against $P_k$.

## Main definitions

- `PaperLib.MeasureTheory.seqGibbsRef`, `PaperLib.MeasureTheory.seqGibbsMeasure`: recursive
  sequential Gibbs reference chain and tilted measures.
- `PaperLib.MeasureTheory.seqGibbsConst`: scalar log-partition shift governing single-step
  reference change relative to `MeasureTheory.gibbsMeasure Q (β k) (H k)`.

## Main results

- `PaperLib.MeasureTheory.integrable_exp_sum_of_seqGibbsRef`,
  `PaperLib.MeasureTheory.seqGibbsMeasure_eq_gibbsMeasure_sum`,
  `PaperLib.MeasureTheory.seqGibbsRef_eq_gibbsMeasure_sum`,
  `PaperLib.MeasureTheory.rnDeriv_seqGibbsMeasure_self`,
  `PaperLib.MeasureTheory.isProbabilityMeasure_seqGibbsMeasure`,
  `PaperLib.MeasureTheory.isProbabilityMeasure_seqGibbsRef`: closed-form sequential tilting and
  Radon–Nikodym formula.
- `PaperLib.MeasureTheory.absolutelyContinuous_seqGibbsRef`,
  `PaperLib.MeasureTheory.absolutelyContinuous_seqGibbsMeasure`,
  `PaperLib.MeasureTheory.rnDeriv_seqGibbsMeasure_eq_mul`,
  `PaperLib.MeasureTheory.rnDeriv_seqGibbsRef_eq_prod`: reverse absolute continuity, chain-rule
  factorization, and telescoping product.
- `PaperLib.MeasureTheory.seqGibbsConst_eq_logPartition_sub`,
  `PaperLib.MeasureTheory.rnDeriv_seqGibbsMeasure_step_eq`: single-step reference change relative
  to `MeasureTheory.gibbsMeasure Q (β k) (H k)`.
- `PaperLib.MeasureTheory.integrable_exp_of_isProbabilityMeasure_nonneg`,
  `PaperLib.MeasureTheory.integrable_exp_seqGibbsRef_of_isFiniteMeasure`,
  `PaperLib.MeasureTheory.integrable_mul_of_seqGibbsMeasure_of_isFiniteMeasure`,
  `PaperLib.MeasureTheory.integrable_sum_of_seqGibbsMeasure_of_isFiniteMeasure`: automatic
  exponential and potential integrability for finite references with nonnegative potentials.

## References

- P. Dupuis and R. S. Ellis, *A Weak Convergence Approach to the Theory of Large Deviations*,
  Wiley, 1997 (`doi:10.1002/9781118165904`).
- O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021
  (`doi:10.1007/978-3-030-61871-1`).
- V. I. Bogachev, *Measure Theory*, Springer, 2007 (`doi:10.1007/978-3-540-34514-5`).
-/

public section

open _root_.MeasureTheory
open scoped ENNReal

namespace PaperLib.MeasureTheory

variable {α : Type*} [MeasurableSpace α]

section DefinitionsAndBasicAPI

/-- The **sequential Gibbs reference chain** $(Q_k)_{k \in \mathbb{N}}$ starting from $Q_0 = Q$
and updating recursively via $Q_{k+1} = \gamma_{Q_k, \beta_k, H_k}$. -/
@[expose] noncomputable def seqGibbsRef (Q : Measure α) (β : ℕ → ℝ) (H : ℕ → α → ℝ) :
    ℕ → Measure α
  | 0 => Q
  | k + 1 => gibbsMeasure (seqGibbsRef Q β H k) (β k) (H k)

/-- The $k$-th **sequential Gibbs measure** $P_k = Q_{k+1} = \gamma_{Q_k, \beta_k, H_k}$. -/
@[expose] noncomputable def seqGibbsMeasure (Q : Measure α) (β : ℕ → ℝ) (H : ℕ → α → ℝ) (k : ℕ) :
    Measure α :=
  seqGibbsRef Q β H (k + 1)

/-- At step `0`, the sequential Gibbs reference chain equals the initial reference measure $Q$. -/
@[simp, grind =]
theorem seqGibbsRef_zero (Q : Measure α) (β : ℕ → ℝ) (H : ℕ → α → ℝ) :
    seqGibbsRef Q β H 0 = Q :=
  rfl

/-- Successor recurrence equation for `PaperLib.MeasureTheory.seqGibbsRef`. -/
theorem seqGibbsRef_succ (Q : Measure α) (β : ℕ → ℝ) (H : ℕ → α → ℝ) (k : ℕ) :
    seqGibbsRef Q β H (k + 1) = gibbsMeasure (seqGibbsRef Q β H k) (β k) (H k) :=
  rfl

/-- Defining formula for `PaperLib.MeasureTheory.seqGibbsMeasure`. -/
theorem seqGibbsMeasure_def (Q : Measure α) (β : ℕ → ℝ) (H : ℕ → α → ℝ) (k : ℕ) :
    seqGibbsMeasure Q β H k = seqGibbsRef Q β H (k + 1) :=
  rfl

/-- At step $k$, `seqGibbsMeasure Q β H k` is the Gibbs tilt of `seqGibbsRef Q β H k` at
inverse temperature $\beta_k$ and Hamiltonian $H_k$. -/
theorem seqGibbsMeasure_succ (Q : Measure α) (β : ℕ → ℝ) (H : ℕ → α → ℝ) (k : ℕ) :
    seqGibbsMeasure Q β H k = gibbsMeasure (seqGibbsRef Q β H k) (β k) (H k) :=
  rfl

/-- At step `0`, `seqGibbsMeasure Q β H 0` is the Gibbs tilt of $Q$ at $(\beta_0, H_0)$. -/
@[simp, grind =]
theorem seqGibbsMeasure_zero (Q : Measure α) (β : ℕ → ℝ) (H : ℕ → α → ℝ) :
    seqGibbsMeasure Q β H 0 = gibbsMeasure Q (β 0) (H 0) :=
  rfl

/-- For the zero reference measure, every stage of `seqGibbsRef` vanishes. -/
@[simp, grind =]
theorem seqGibbsRef_zero_measure (β : ℕ → ℝ) (H : ℕ → α → ℝ) (k : ℕ) :
    seqGibbsRef (0 : Measure α) β H k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [seqGibbsRef_succ, ih, gibbsMeasure_zero_measure]

/-- For the zero reference measure, every `seqGibbsMeasure` vanishes. -/
@[simp, grind =]
theorem seqGibbsMeasure_zero_measure (β : ℕ → ℝ) (H : ℕ → α → ℝ) (k : ℕ) :
    seqGibbsMeasure (0 : Measure α) β H k = 0 := by
  rw [seqGibbsMeasure_def, seqGibbsRef_zero_measure]

/-- Every sequential Gibbs measure is either zero or a probability measure. -/
instance instIsZeroOrProbabilityMeasureSeqGibbsMeasure (Q : Measure α) (β : ℕ → ℝ)
    (H : ℕ → α → ℝ) (k : ℕ) : IsZeroOrProbabilityMeasure (seqGibbsMeasure Q β H k) := by
  rw [seqGibbsMeasure_succ]
  infer_instance

/-- Every sequential Gibbs measure is a finite measure. -/
instance instIsFiniteMeasureSeqGibbsMeasure (Q : Measure α) (β : ℕ → ℝ) (H : ℕ → α → ℝ)
    (k : ℕ) : IsFiniteMeasure (seqGibbsMeasure Q β H k) := by
  rw [seqGibbsMeasure_succ]
  infer_instance

/-- Every positive-index stage `seqGibbsRef Q β H (k + 1)` is a finite measure. -/
instance instIsFiniteMeasureSeqGibbsRefSucc (Q : Measure α) (β : ℕ → ℝ) (H : ℕ → α → ℝ)
    (k : ℕ) : IsFiniteMeasure (seqGibbsRef Q β H (k + 1)) := by
  rw [seqGibbsRef_succ]
  infer_instance

/-- When the initial reference $Q$ is finite, every stage of `seqGibbsRef` is a finite measure. -/
instance instIsFiniteMeasureSeqGibbsRef (Q : Measure α) [IsFiniteMeasure Q] (β : ℕ → ℝ)
    (H : ℕ → α → ℝ) (k : ℕ) : IsFiniteMeasure (seqGibbsRef Q β H k) := by
  cases k with
  | zero => rw [seqGibbsRef_zero]; infer_instance
  | succ k => infer_instance

/-- Each stage of `seqGibbsRef` is absolutely continuous with respect to the previous stage. -/
theorem seqGibbsRef_absolutelyContinuous_prev (Q : Measure α) (β : ℕ → ℝ) (H : ℕ → α → ℝ)
    (k : ℕ) : seqGibbsRef Q β H (k + 1) ≪ seqGibbsRef Q β H k := by
  rw [seqGibbsRef_succ]
  exact gibbsMeasure_absolutelyContinuous _ _ _

/-- Every stage of `seqGibbsRef` is absolutely continuous with respect to the initial measure
$Q$. -/
theorem seqGibbsRef_absolutelyContinuous (Q : Measure α) (β : ℕ → ℝ) (H : ℕ → α → ℝ)
    (k : ℕ) : seqGibbsRef Q β H k ≪ Q := by
  induction k with
  | zero => rw [seqGibbsRef_zero]
  | succ k ih => exact (seqGibbsRef_absolutelyContinuous_prev Q β H k).trans ih

/-- Every sequential Gibbs measure `seqGibbsMeasure Q β H k` is absolutely continuous with respect
to $Q$. -/
theorem seqGibbsMeasure_absolutelyContinuous (Q : Measure α) (β : ℕ → ℝ) (H : ℕ → α → ℝ)
    (k : ℕ) : seqGibbsMeasure Q β H k ≪ Q := by
  rw [seqGibbsMeasure_def]
  exact seqGibbsRef_absolutelyContinuous Q β H (k + 1)

end DefinitionsAndBasicAPI

section ClosedFormAndRadonNikodym

private theorem seqGibbsMeasure_closed_form_aux {Q : Measure α} {β : ℕ → ℝ} {H : ℕ → α → ℝ}
    (k : ℕ)
    (hstep : ∀ j ≤ k,
      Integrable (fun x ↦ Real.exp (-(β j * H j x))) (seqGibbsRef Q β H j)) :
    Integrable (fun x ↦ Real.exp (-(∑ j ∈ Finset.range (k + 1), β j * H j x))) Q ∧
      seqGibbsMeasure Q β H k =
        gibbsMeasure Q 1 (fun x ↦ ∑ j ∈ Finset.range (k + 1), β j * H j x) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · simpa [Finset.sum_range_one] using hstep 0 le_rfl
    · rw [seqGibbsMeasure_zero, ← one_mul (β 0), mul_comm 1 (β 0), gibbsMeasure_smul_temp]
      simp
  | succ k ih =>
    obtain ⟨hZ_k, hμ_k⟩ := ih fun j hj ↦ hstep j (hj.trans (Nat.le_succ k))
    have hZ_k1 : Integrable
        (fun x ↦ Real.exp (-(1 * ∑ j ∈ Finset.range (k + 1), β j * H j x))) Q := by
      simpa only [one_mul] using hZ_k
    have hnext : Integrable (fun x ↦ Real.exp (-(1 * (β (k + 1) * H (k + 1) x))))
        (gibbsMeasure Q 1 (fun x ↦ ∑ j ∈ Finset.range (k + 1), β j * H j x)) := by
      simpa only [one_mul, ← hμ_k, ← seqGibbsMeasure_def] using hstep (k + 1) le_rfl
    have hZ_succ := (integrable_exp_gibbsMeasure_iff hZ_k1).mp hnext
    refine ⟨?_, ?_⟩
    · refine hZ_succ.congr (.of_forall fun x ↦ ?_)
      simp [Finset.sum_range_succ, Pi.add_apply]
    · rw [seqGibbsMeasure_succ, seqGibbsRef_succ, ← seqGibbsMeasure_succ, hμ_k,
        ← one_mul (β (k + 1)), mul_comm 1 (β (k + 1)), gibbsMeasure_smul_temp,
        gibbsMeasure_gibbsMeasure hZ_k1]
      congr 1 with x
      simp [Finset.sum_range_succ, Pi.add_apply]

/-- Under step-by-step exponential integrability up to stage $k$, the cumulative Boltzmann factor
$\exp(-\sum_{j=0}^k \beta_j H_j)$ is $Q$-integrable. -/
theorem integrable_exp_sum_of_seqGibbsRef {Q : Measure α} {β : ℕ → ℝ} {H : ℕ → α → ℝ} (k : ℕ)
    (hstep : ∀ j ≤ k,
      Integrable (fun x ↦ Real.exp (-(β j * H j x))) (seqGibbsRef Q β H j)) :
    Integrable (fun x ↦ Real.exp (-(∑ j ∈ Finset.range (k + 1), β j * H j x))) Q :=
  (seqGibbsMeasure_closed_form_aux k hstep).1

/-- Under step-by-step exponential integrability up to stage $k$, `seqGibbsMeasure Q β H k`
equals the single-step Gibbs tilt of $Q$ at inverse temperature $1$ and cumulative potential
$\sum_{j=0}^k \beta_j H_j$. -/
theorem seqGibbsMeasure_eq_gibbsMeasure_sum {Q : Measure α} {β : ℕ → ℝ} {H : ℕ → α → ℝ} (k : ℕ)
    (hstep : ∀ j ≤ k,
      Integrable (fun x ↦ Real.exp (-(β j * H j x))) (seqGibbsRef Q β H j)) :
    seqGibbsMeasure Q β H k =
      gibbsMeasure Q 1 (fun x ↦ ∑ j ∈ Finset.range (k + 1), β j * H j x) :=
  (seqGibbsMeasure_closed_form_aux k hstep).2

/-- For $0 < k$, under step-by-step exponential integrability for all $j < k$, the reference
stage `seqGibbsRef Q β H k` equals `gibbsMeasure Q 1 (fun x ↦ ∑ j ∈ Finset.range k, β j * H j x)`.
-/
theorem seqGibbsRef_eq_gibbsMeasure_sum {Q : Measure α} {β : ℕ → ℝ} {H : ℕ → α → ℝ} {k : ℕ}
    (hk : 0 < k)
    (hstep : ∀ j < k,
      Integrable (fun x ↦ Real.exp (-(β j * H j x))) (seqGibbsRef Q β H j)) :
    seqGibbsRef Q β H k = gibbsMeasure Q 1 (fun x ↦ ∑ j ∈ Finset.range k, β j * H j x) := by
  cases k with
  | zero => exact absurd hk (Nat.lt_irrefl 0)
  | succ m =>
    exact seqGibbsMeasure_eq_gibbsMeasure_sum m fun j hj ↦ hstep j (Nat.lt_succ_of_le hj)

/-- For $0 < k$, under step-by-step exponential integrability for all $j < k$, the cumulative
Boltzmann factor $\exp(-\sum_{j < k} \beta_j H_j)$ is $Q$-integrable. -/
theorem integrable_exp_sum_of_seqGibbsRef_lt {Q : Measure α} {β : ℕ → ℝ} {H : ℕ → α → ℝ} {k : ℕ}
    (hk : 0 < k)
    (hstep : ∀ j < k,
      Integrable (fun x ↦ Real.exp (-(β j * H j x))) (seqGibbsRef Q β H j)) :
    Integrable (fun x ↦ Real.exp (-(∑ j ∈ Finset.range k, β j * H j x))) Q := by
  cases k with
  | zero => exact absurd hk (Nat.lt_irrefl 0)
  | succ m =>
    exact integrable_exp_sum_of_seqGibbsRef m fun j hj ↦ hstep j (Nat.lt_succ_of_le hj)

/-- For any finite measure $Q$ and any $k \in \mathbb{N}$ (including $k = 0$), under step-by-step
exponential integrability for $j < k$, $\exp(-\sum_{j < k} \beta_j H_j)$ is $Q$-integrable. -/
theorem integrable_exp_sum_of_seqGibbsRef_of_isFiniteMeasure {Q : Measure α} [IsFiniteMeasure Q]
    {β : ℕ → ℝ} {H : ℕ → α → ℝ} (k : ℕ)
    (hstep : ∀ j < k,
      Integrable (fun x ↦ Real.exp (-(β j * H j x))) (seqGibbsRef Q β H j)) :
    Integrable (fun x ↦ Real.exp (-(∑ j ∈ Finset.range k, β j * H j x))) Q := by
  cases k with
  | zero => simp
  | succ m => exact integrable_exp_sum_of_seqGibbsRef_lt (Nat.succ_pos m) hstep

/-- Step-by-step exponential integrability automatically renders the initial reference measure $Q$
$\sigma$-finite. -/
theorem sigmaFinite_of_seqGibbsRef {Q : Measure α} {β : ℕ → ℝ} {H : ℕ → α → ℝ} (k : ℕ)
    (hstep : ∀ j ≤ k,
      Integrable (fun x ↦ Real.exp (-(β j * H j x))) (seqGibbsRef Q β H j)) :
    SigmaFinite Q :=
  sigmaFinite_of_integrable_exp (integrable_exp_sum_of_seqGibbsRef k hstep)

/-- Explicit $Q$-almost everywhere Radon–Nikodym derivative of `seqGibbsMeasure Q β H k` with
respect to $Q$ (without requiring $\sigma$-finiteness upfront). -/
theorem rnDeriv_seqGibbsMeasure_self {Q : Measure α} {β : ℕ → ℝ} {H : ℕ → α → ℝ} (k : ℕ)
    (hstep : ∀ j ≤ k,
      Integrable (fun x ↦ Real.exp (-(β j * H j x))) (seqGibbsRef Q β H j)) :
    (seqGibbsMeasure Q β H k).rnDeriv Q =ᵐ[Q]
      fun x ↦ ENNReal.ofReal
        (Real.exp (-(∑ j ∈ Finset.range (k + 1), β j * H j x)) /
          ∫ ν, Real.exp (-(∑ i ∈ Finset.range (k + 1), β i * H i ν)) ∂Q) := by
  rw [seqGibbsMeasure_eq_gibbsMeasure_sum k hstep]
  filter_upwards [rnDeriv_gibbsMeasure_self Q 1
      (fun x ↦ ∑ j ∈ Finset.range (k + 1), β j * H j x)] with x hx
  simpa only [gibbsPartition_def, one_mul] using hx

/-- Against a nonzero reference measure $Q$, `seqGibbsMeasure Q β H k` is a probability measure
under step-by-step exponential integrability. -/
theorem isProbabilityMeasure_seqGibbsMeasure {Q : Measure α} [NeZero Q] {β : ℕ → ℝ}
    {H : ℕ → α → ℝ} (k : ℕ)
    (hstep : ∀ j ≤ k,
      Integrable (fun x ↦ Real.exp (-(β j * H j x))) (seqGibbsRef Q β H j)) :
    IsProbabilityMeasure (seqGibbsMeasure Q β H k) := by
  rw [seqGibbsMeasure_eq_gibbsMeasure_sum k hstep]
  exact isProbabilityMeasure_gibbsMeasure
    (by simpa only [one_mul] using integrable_exp_sum_of_seqGibbsRef k hstep)

/-- Against a nonzero reference measure $Q$, every positive-index stage `seqGibbsRef Q β H (j + 1)`
for $j \le k$ is a probability measure under step-by-step exponential integrability up to $k$. -/
theorem isProbabilityMeasure_seqGibbsRef {Q : Measure α} [NeZero Q] {β : ℕ → ℝ} {H : ℕ → α → ℝ}
    {k j : ℕ}
    (hstep : ∀ i ≤ k,
      Integrable (fun x ↦ Real.exp (-(β i * H i x))) (seqGibbsRef Q β H i))
    (hj : j ≤ k) :
    IsProbabilityMeasure (seqGibbsRef Q β H (j + 1)) :=
  isProbabilityMeasure_seqGibbsMeasure j fun i hi ↦ hstep i (hi.trans hj)

/-- Log-partition Radon–Nikodym formula for `seqGibbsMeasure Q β H k` relative to a nonzero
reference measure $Q$. -/
theorem rnDeriv_seqGibbsMeasure_eq_exp_sub_logPartition {Q : Measure α} [NeZero Q]
    {β : ℕ → ℝ} {H : ℕ → α → ℝ} (k : ℕ)
    (hstep : ∀ j ≤ k,
      Integrable (fun x ↦ Real.exp (-(β j * H j x))) (seqGibbsRef Q β H j)) :
    (seqGibbsMeasure Q β H k).rnDeriv Q =ᵐ[Q]
      fun x ↦ ENNReal.ofReal
        (Real.exp (-(∑ j ∈ Finset.range (k + 1), β j * H j x) -
          logPartition Q 1 (fun ν ↦ ∑ i ∈ Finset.range (k + 1), β i * H i ν))) := by
  rw [seqGibbsMeasure_eq_gibbsMeasure_sum k hstep]
  have hZ : Integrable
      (fun x ↦ Real.exp (-(1 * ∑ j ∈ Finset.range (k + 1), β j * H j x))) Q := by
    simpa only [one_mul] using integrable_exp_sum_of_seqGibbsRef k hstep
  filter_upwards [rnDeriv_gibbsMeasure_eq_exp_sub_logPartition hZ] with x hx
  simpa only [one_mul] using hx

end ClosedFormAndRadonNikodym

section ChainRuleAndReferenceChange

/-- Under step-by-step exponential integrability for $j < k$, the initial reference measure $Q$ is
absolutely continuous with respect to `seqGibbsRef Q β H k`. -/
theorem absolutelyContinuous_seqGibbsRef {Q : Measure α} {β : ℕ → ℝ} {H : ℕ → α → ℝ} {k : ℕ}
    (hstep : ∀ j < k,
      Integrable (fun x ↦ Real.exp (-(β j * H j x))) (seqGibbsRef Q β H j)) :
    Q ≪ seqGibbsRef Q β H k := by
  induction k with
  | zero => rw [seqGibbsRef_zero]
  | succ k ih =>
    rw [seqGibbsRef_succ]
    exact (ih fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)).trans
      (absolutelyContinuous_gibbsMeasure (hstep k (Nat.lt_succ_self k)))

/-- Under step-by-step exponential integrability up to $k$, $Q$ is absolutely continuous with
respect to `seqGibbsMeasure Q β H k`. -/
theorem absolutelyContinuous_seqGibbsMeasure {Q : Measure α} {β : ℕ → ℝ} {H : ℕ → α → ℝ}
    (k : ℕ)
    (hstep : ∀ j ≤ k,
      Integrable (fun x ↦ Real.exp (-(β j * H j x))) (seqGibbsRef Q β H j)) :
    Q ≪ seqGibbsMeasure Q β H k := by
  rw [seqGibbsMeasure_def]
  exact absolutelyContinuous_seqGibbsRef fun j hj ↦ hstep j (Nat.lt_succ_iff.mp hj)

/-- Against a nonzero reference measure $Q$, every stage `seqGibbsRef Q β H j` ($j \le k + 1$) is
nonzero under step-by-step exponential integrability up to $k$. -/
theorem neZero_seqGibbsRef {Q : Measure α} [NeZero Q] {β : ℕ → ℝ} {H : ℕ → α → ℝ} {k j : ℕ}
    (hstep : ∀ i ≤ k,
      Integrable (fun x ↦ Real.exp (-(β i * H i x))) (seqGibbsRef Q β H i))
    (hj : j ≤ k + 1) :
    NeZero (seqGibbsRef Q β H j) := by
  cases j with
  | zero => rw [seqGibbsRef_zero]; infer_instance
  | succ m =>
    have : IsProbabilityMeasure (seqGibbsRef Q β H (m + 1)) :=
      isProbabilityMeasure_seqGibbsRef hstep (Nat.succ_le_succ_iff.mp hj)
    infer_instance

/-- Every stage `seqGibbsRef Q β H j` ($j \le k + 1$) is $\sigma$-finite under step-by-step
exponential integrability up to $k$. -/
theorem sigmaFinite_seqGibbsRef {Q : Measure α} {β : ℕ → ℝ} {H : ℕ → α → ℝ} {k j : ℕ}
    (hstep : ∀ i ≤ k,
      Integrable (fun x ↦ Real.exp (-(β i * H i x))) (seqGibbsRef Q β H i))
    (hj : j ≤ k + 1) :
    SigmaFinite (seqGibbsRef Q β H j) := by
  cases j with
  | zero => rw [seqGibbsRef_zero]; exact sigmaFinite_of_seqGibbsRef k hstep
  | succ m => infer_instance

private theorem sigmaFinite_seqGibbsRef_of_sigmaFinite (Q : Measure α) [SigmaFinite Q]
    (β : ℕ → ℝ) (H : ℕ → α → ℝ) (k : ℕ) : SigmaFinite (seqGibbsRef Q β H k) := by
  cases k with
  | zero => rw [seqGibbsRef_zero]; infer_instance
  | succ m => infer_instance

/-- Single-step Radon–Nikodym chain rule: for a $\sigma$-finite reference measure $Q$,
$\frac{dP_k}{dQ} = \frac{dQ_k}{dQ} \frac{dP_k}{dQ_k}$ holds $Q$-almost everywhere. -/
theorem rnDeriv_seqGibbsMeasure_eq_mul (Q : Measure α) [SigmaFinite Q] (β : ℕ → ℝ)
    (H : ℕ → α → ℝ) (k : ℕ) :
    (seqGibbsMeasure Q β H k).rnDeriv Q =ᵐ[Q]
      (seqGibbsRef Q β H k).rnDeriv Q *
        (seqGibbsMeasure Q β H k).rnDeriv (seqGibbsRef Q β H k) := by
  have : SigmaFinite (seqGibbsRef Q β H k) := sigmaFinite_seqGibbsRef_of_sigmaFinite Q β H k
  have hac : seqGibbsMeasure Q β H k ≪ seqGibbsRef Q β H k := by
    rw [seqGibbsMeasure_succ]
    exact gibbsMeasure_absolutelyContinuous _ _ _
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := Q) hac] with x hx
  simpa only [Pi.mul_apply, mul_comm] using hx.symm

/-- Single-step Radon–Nikodym chain rule assuming step-by-step exponential integrability in place
of upfront $\sigma$-finiteness. -/
theorem rnDeriv_seqGibbsMeasure_eq_mul_of_integrable {Q : Measure α} {β : ℕ → ℝ} {H : ℕ → α → ℝ}
    (k : ℕ)
    (hstep : ∀ j ≤ k,
      Integrable (fun x ↦ Real.exp (-(β j * H j x))) (seqGibbsRef Q β H j)) :
    (seqGibbsMeasure Q β H k).rnDeriv Q =ᵐ[Q]
      (seqGibbsRef Q β H k).rnDeriv Q *
        (seqGibbsMeasure Q β H k).rnDeriv (seqGibbsRef Q β H k) := by
  have : SigmaFinite Q := sigmaFinite_of_seqGibbsRef k hstep
  exact rnDeriv_seqGibbsMeasure_eq_mul Q β H k

/-- Telescoping Radon–Nikodym product: for a $\sigma$-finite reference measure $Q$,
$\frac{dQ_k}{dQ} = \prod_{j < k} \frac{dP_j}{dQ_j}$ holds $Q$-almost everywhere. -/
theorem rnDeriv_seqGibbsRef_eq_prod (Q : Measure α) [SigmaFinite Q] (β : ℕ → ℝ)
    (H : ℕ → α → ℝ) (k : ℕ) :
    (seqGibbsRef Q β H k).rnDeriv Q =ᵐ[Q]
      fun x ↦ ∏ j ∈ Finset.range k, (seqGibbsMeasure Q β H j).rnDeriv (seqGibbsRef Q β H j) x := by
  induction k with
  | zero =>
    simpa [seqGibbsRef_zero] using Measure.rnDeriv_self Q
  | succ k ih =>
    rw [← seqGibbsMeasure_def]
    filter_upwards [rnDeriv_seqGibbsMeasure_eq_mul Q β H k, ih] with x hmul hprod
    rw [hmul, Pi.mul_apply, hprod, Finset.prod_range_succ]

/-- Telescoping Radon–Nikodym product assuming step-by-step exponential integrability up to $m$ in
place of upfront $\sigma$-finiteness. -/
theorem rnDeriv_seqGibbsRef_eq_prod_of_integrable {Q : Measure α} {β : ℕ → ℝ} {H : ℕ → α → ℝ}
    {m : ℕ}
    (hstep : ∀ i ≤ m,
      Integrable (fun x ↦ Real.exp (-(β i * H i x))) (seqGibbsRef Q β H i))
    (k : ℕ) :
    (seqGibbsRef Q β H k).rnDeriv Q =ᵐ[Q]
      fun x ↦ ∏ j ∈ Finset.range k, (seqGibbsMeasure Q β H j).rnDeriv (seqGibbsRef Q β H j) x := by
  have : SigmaFinite Q := sigmaFinite_of_seqGibbsRef m hstep
  exact rnDeriv_seqGibbsRef_eq_prod Q β H k

/-- Log-ratio normalization constant $C_k = \log \frac{Z_Q(\beta_k, H_k) \int \exp(-S_{k-1})\,dQ}
{\int \exp(-S_k)\,dQ} = \Lambda_Q(\beta_k, H_k) - \Lambda_{Q_k}(\beta_k, H_k)$ governing the
single-step reference change from $Q_k$ to $Q$. -/
@[expose] noncomputable def seqGibbsConst (Q : Measure α) (β : ℕ → ℝ) (H : ℕ → α → ℝ) (k : ℕ) :
    ℝ :=
  Real.log
    ((gibbsPartition Q (β k) (H k) *
        ∫ ν, Real.exp (-(∑ i ∈ Finset.range k, β i * H i ν)) ∂Q) /
      ∫ ν, Real.exp (-(∑ j ∈ Finset.range (k + 1), β j * H j ν)) ∂Q)

/-- Defining formula for `PaperLib.MeasureTheory.seqGibbsConst`. -/
theorem seqGibbsConst_def (Q : Measure α) (β : ℕ → ℝ) (H : ℕ → α → ℝ) (k : ℕ) :
    seqGibbsConst Q β H k =
      Real.log
        ((gibbsPartition Q (β k) (H k) *
            ∫ ν, Real.exp (-(∑ i ∈ Finset.range k, β i * H i ν)) ∂Q) /
          ∫ ν, Real.exp (-(∑ j ∈ Finset.range (k + 1), β j * H j ν)) ∂Q) :=
  rfl

private theorem gibbsPartition_seqGibbsRef_of_pos {Q : Measure α} {β : ℕ → ℝ} {H : ℕ → α → ℝ}
    {k : ℕ} (hk : 0 < k)
    (hstep : ∀ j < k,
      Integrable (fun x ↦ Real.exp (-(β j * H j x))) (seqGibbsRef Q β H j)) :
    gibbsPartition (seqGibbsRef Q β H k) (β k) (H k) =
      (∫ ν, Real.exp (-(∑ j ∈ Finset.range (k + 1), β j * H j ν)) ∂Q) /
        ∫ ν, Real.exp (-(∑ i ∈ Finset.range k, β i * H i ν)) ∂Q := by
  rw [seqGibbsRef_eq_gibbsMeasure_sum hk hstep, ← one_mul (β k), mul_comm 1 (β k),
    gibbsPartition_smul_temp, gibbsPartition_gibbsMeasure, gibbsPartition_def, gibbsPartition_def]
  congr 1
  · refine integral_congr_ae (.of_forall fun ν ↦ ?_)
    simp [Finset.sum_range_succ, Pi.add_apply]
  · refine integral_congr_ae (.of_forall fun ν ↦ ?_)
    simp

/-- When $Q \neq 0$, step-by-step exponential integrability holds up to $k$, $\exp(-\beta_k H_k)$
is $Q$-integrable, and either $k > 0$ or $Q(\mathrm{univ}) = 1$, `seqGibbsConst Q β H k` equals
the log-partition difference $\Lambda_Q(\beta_k, H_k) - \Lambda_{Q_k}(\beta_k, H_k)$. -/
theorem seqGibbsConst_eq_logPartition_sub {Q : Measure α} [NeZero Q] {β : ℕ → ℝ} {H : ℕ → α → ℝ}
    {k : ℕ}
    (hstep : ∀ j ≤ k,
      Integrable (fun x ↦ Real.exp (-(β j * H j x))) (seqGibbsRef Q β H j))
    (hk : Integrable (fun x ↦ Real.exp (-(β k * H k x))) Q)
    (hk0 : 0 < k ∨ Q Set.univ = 1) :
    seqGibbsConst Q β H k =
      logPartition Q (β k) (H k) - logPartition (seqGibbsRef Q β H k) (β k) (H k) := by
  have hZQ : 0 < gibbsPartition Q (β k) (H k) := gibbsPartition_pos hk
  cases k with
  | zero =>
    have hQ1 : Q Set.univ = 1 := hk0.resolve_left (Nat.lt_irrefl 0)
    have hI0 : ∫ ν, Real.exp (-(∑ i ∈ Finset.range 0, β i * H i ν)) ∂Q = 1 := by
      simp [measureReal_def, hQ1]
    have hI1 : ∫ ν, Real.exp (-(∑ j ∈ Finset.range 1, β j * H j ν)) ∂Q =
        gibbsPartition Q (β 0) (H 0) := by
      simp [gibbsPartition_def]
    rw [seqGibbsConst_def, hI0, hI1, mul_one, div_self hZQ.ne', Real.log_one, seqGibbsRef_zero,
      sub_self]
  | succ m =>
    have hk_pos : 0 < m + 1 := Nat.succ_pos m
    have hprev : ∀ j < m + 1,
        Integrable (fun x ↦ Real.exp (-(β j * H j x))) (seqGibbsRef Q β H j) :=
      fun j hj ↦ hstep j hj.le
    have hIprev : 0 < ∫ ν, Real.exp (-(∑ i ∈ Finset.range (m + 1), β i * H i ν)) ∂Q :=
      integral_exp_pos (integrable_exp_sum_of_seqGibbsRef_lt hk_pos hprev)
    have hInext : 0 < ∫ ν, Real.exp (-(∑ j ∈ Finset.range (m + 2), β j * H j ν)) ∂Q :=
      integral_exp_pos (integrable_exp_sum_of_seqGibbsRef (m + 1) hstep)
    have hpart := gibbsPartition_seqGibbsRef_of_pos hk_pos hprev
    have hpart_pos :
        0 < gibbsPartition (seqGibbsRef Q β H (m + 1)) (β (m + 1)) (H (m + 1)) := by
      rw [hpart]
      exact div_pos hInext hIprev
    rw [seqGibbsConst_def, logPartition_def, logPartition_def,
      ← Real.log_div hZQ.ne' hpart_pos.ne', hpart]
    congr 1
    field_simp

/-- Single-step reference change: under $Q \neq 0$, step-by-step exponential integrability up to
$k$, $Q$-integrability of $\exp(-\beta_k H_k)$, and $k > 0 \vee Q(\mathrm{univ}) = 1$,
$\frac{dP_k}{dQ_k} = \frac{d\gamma_{Q,\beta_k,H_k}}{dQ} \exp(C_k)$ holds $Q$-almost everywhere. -/
theorem rnDeriv_seqGibbsMeasure_step_eq {Q : Measure α} [NeZero Q] {β : ℕ → ℝ} {H : ℕ → α → ℝ}
    {k : ℕ}
    (hstep : ∀ j ≤ k,
      Integrable (fun x ↦ Real.exp (-(β j * H j x))) (seqGibbsRef Q β H j))
    (hk : Integrable (fun x ↦ Real.exp (-(β k * H k x))) Q)
    (hk0 : 0 < k ∨ Q Set.univ = 1) :
    (seqGibbsMeasure Q β H k).rnDeriv (seqGibbsRef Q β H k) =ᵐ[Q]
      fun x ↦ (gibbsMeasure Q (β k) (H k)).rnDeriv Q x *
        ENNReal.ofReal (Real.exp (seqGibbsConst Q β H k)) := by
  have : NeZero (seqGibbsRef Q β H k) := neZero_seqGibbsRef hstep (Nat.le_succ k)
  have hQk_ac : Q ≪ seqGibbsRef Q β H k :=
    absolutelyContinuous_seqGibbsRef fun j hj ↦ hstep j hj.le
  have hZQ : 0 < gibbsPartition Q (β k) (H k) := gibbsPartition_pos hk
  have hexpC : Real.exp (seqGibbsConst Q β H k) =
      gibbsPartition Q (β k) (H k) / gibbsPartition (seqGibbsRef Q β H k) (β k) (H k) := by
    rw [seqGibbsConst_eq_logPartition_sub hstep hk hk0, Real.exp_sub, exp_logPartition hk,
      exp_logPartition (hstep k le_rfl)]
  have hlhs := hQk_ac.ae_le (rnDeriv_gibbsMeasure_self (seqGibbsRef Q β H k) (β k) (H k))
  have hrhs := rnDeriv_gibbsMeasure_self Q (β k) (H k)
  filter_upwards [hlhs, hrhs] with x hx1 hx2
  rw [seqGibbsMeasure_succ, hx1, hx2, hexpC,
    ← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hZQ.le)]
  congr 1
  field_simp

/-- Integral characterization of `seqGibbsConst`: under the hypotheses of
`rnDeriv_seqGibbsMeasure_step_eq`, `seqGibbsConst Q β H k` equals
$-\log \int \frac{d\gamma_{Q,\beta_k,H_k}}{dQ}\,dQ_k$. -/
theorem seqGibbsConst_eq_neg_log_integral_rnDeriv {Q : Measure α} [NeZero Q] {β : ℕ → ℝ}
    {H : ℕ → α → ℝ} {k : ℕ}
    (hstep : ∀ j ≤ k,
      Integrable (fun x ↦ Real.exp (-(β j * H j x))) (seqGibbsRef Q β H j))
    (hk : Integrable (fun x ↦ Real.exp (-(β k * H k x))) Q)
    (hk0 : 0 < k ∨ Q Set.univ = 1) :
    seqGibbsConst Q β H k =
      -Real.log (∫ x, ((gibbsMeasure Q (β k) (H k)).rnDeriv Q x).toReal ∂seqGibbsRef Q β H k) := by
  have : NeZero (seqGibbsRef Q β H k) := neZero_seqGibbsRef hstep (Nat.le_succ k)
  have hZQ : 0 < gibbsPartition Q (β k) (H k) := gibbsPartition_pos hk
  have hZQk : 0 < gibbsPartition (seqGibbsRef Q β H k) (β k) (H k) :=
    gibbsPartition_pos (hstep k le_rfl)
  have h_ae : (fun x ↦ ((gibbsMeasure Q (β k) (H k)).rnDeriv Q x).toReal) =ᵐ[seqGibbsRef Q β H k]
      fun x ↦ (gibbsPartition Q (β k) (H k))⁻¹ * Real.exp (-(β k * H k x)) := by
    filter_upwards [(seqGibbsRef_absolutelyContinuous Q β H k).ae_le
        (rnDeriv_gibbsMeasure_self Q (β k) (H k))] with x hx
    rw [hx, ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZQ.le), div_eq_inv_mul]
  rw [integral_congr_ae h_ae, integral_const_mul, ← gibbsPartition_def, mul_comm,
    ← div_eq_mul_inv, ← Real.log_inv, inv_div, Real.log_div hZQ.ne' hZQk.ne', ← logPartition_def,
    ← logPartition_def, seqGibbsConst_eq_logPartition_sub hstep hk hk0]

/-- For a finite measure $Q$ and any $Q$-a.e. nonnegative $Q$-a.e. measurable function $f$,
$\exp(-f)$ is $Q$-integrable. -/
theorem integrable_exp_neg_of_nonneg {Q : Measure α} [IsFiniteMeasure Q] {f : α → ℝ}
    (hf : AEMeasurable f Q) (hnonneg : ∀ᵐ x ∂Q, 0 ≤ f x) :
    Integrable (fun x ↦ Real.exp (-f x)) Q := by
  refine .of_bound hf.neg.exp.aestronglyMeasurable 1 ?_
  filter_upwards [hnonneg] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)

/-- For a probability measure $Q$, if $\beta_k H_k$ is $Q$-a.e. measurable and $Q$-a.e.
nonnegative, then $\exp(-\beta_k H_k)$ is $Q$-integrable. -/
theorem integrable_exp_of_isProbabilityMeasure_nonneg {Q : Measure α} [IsProbabilityMeasure Q]
    {β : ℕ → ℝ} {H : ℕ → α → ℝ} (k : ℕ)
    (hmeas : AEMeasurable (fun x ↦ β k * H k x) Q)
    (hnonneg : ∀ᵐ x ∂Q, 0 ≤ β k * H k x) :
    Integrable (fun x ↦ Real.exp (-(β k * H k x))) Q :=
  integrable_exp_neg_of_nonneg hmeas hnonneg

/-- When $Q$ is finite and $\beta_j H_j$ is $Q$-a.e. measurable and $Q$-a.e. nonnegative for all
$j \le k$, step-by-step exponential integrability $\exp(-\beta_j H_j) \in L^1(Q_j)$ holds
automatically for every $j \le k$. -/
theorem integrable_exp_seqGibbsRef_of_isFiniteMeasure {Q : Measure α} [IsFiniteMeasure Q]
    {β : ℕ → ℝ} {H : ℕ → α → ℝ} (k : ℕ)
    (hmeas : ∀ j ≤ k, AEMeasurable (fun x ↦ β j * H j x) Q)
    (hnonneg : ∀ j ≤ k, ∀ᵐ x ∂Q, 0 ≤ β j * H j x) :
    ∀ j ≤ k, Integrable (fun x ↦ Real.exp (-(β j * H j x))) (seqGibbsRef Q β H j) := by
  intro j hj
  have hac : seqGibbsRef Q β H j ≪ Q := seqGibbsRef_absolutelyContinuous Q β H j
  exact integrable_exp_neg_of_nonneg ((hmeas j hj).mono_ac hac) (hac.ae_le (hnonneg j hj))

/-- When $Q$ is finite and $\beta_j H_j$ is $Q$-a.e. measurable and $Q$-a.e. nonnegative for all
$j \le k$, every potential term $\beta_j H_j$ ($j \le k$) is integrable against
`seqGibbsMeasure Q β H k`. -/
theorem integrable_mul_of_seqGibbsMeasure_of_isFiniteMeasure {Q : Measure α} [IsFiniteMeasure Q]
    {β : ℕ → ℝ} {H : ℕ → α → ℝ} (k : ℕ)
    (hmeas : ∀ j ≤ k, AEMeasurable (fun x ↦ β j * H j x) Q)
    (hnonneg : ∀ j ≤ k, ∀ᵐ x ∂Q, 0 ≤ β j * H j x) :
    ∀ j ≤ k, Integrable (fun x ↦ β j * H j x) (seqGibbsMeasure Q β H k) := by
  intro j hj
  have hstep : ∀ i ≤ k,
      Integrable (fun x ↦ Real.exp (-(β i * H i x))) (seqGibbsRef Q β H i) :=
    integrable_exp_seqGibbsRef_of_isFiniteMeasure k hmeas hnonneg
  have hZ : Integrable
      (fun x ↦ Real.exp (-(1 * ∑ i ∈ Finset.range (k + 1), β i * H i x))) Q := by
    simpa only [one_mul] using integrable_exp_sum_of_seqGibbsRef k hstep
  rw [seqGibbsMeasure_eq_gibbsMeasure_sum k hstep, integrable_gibbsMeasure_iff hZ]
  have hS_meas : AEMeasurable (fun x ↦ ∑ i ∈ Finset.range (k + 1), β i * H i x) Q :=
    Finset.aemeasurable_fun_sum _ fun i hi ↦
      hmeas i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have hprod_meas : AEStronglyMeasurable
      (fun x ↦ Real.exp (-(1 * ∑ i ∈ Finset.range (k + 1), β i * H i x)) •
        (β j * H j x)) Q :=
    ((hS_meas.const_mul 1).neg.exp.mul (hmeas j hj)).aestronglyMeasurable
  refine .of_bound hprod_meas 1 ?_
  have hall : ∀ᵐ x ∂Q, ∀ i ∈ Finset.range (k + 1), 0 ≤ β i * H i x :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun i hi ↦
      hnonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  filter_upwards [hall] with x hx
  have hj_mem : j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  have hu : 0 ≤ β j * H j x := hx j hj_mem
  have hle : β j * H j x ≤ ∑ i ∈ Finset.range (k + 1), β i * H i x :=
    Finset.single_le_sum (fun i hi ↦ hx i hi) hj_mem
  have h_nonneg : 0 ≤ Real.exp (-(1 * ∑ i ∈ Finset.range (k + 1), β i * H i x)) *
      (β j * H j x) :=
    mul_nonneg (Real.exp_pos _).le hu
  have h_exp_le : Real.exp (-(1 * ∑ i ∈ Finset.range (k + 1), β i * H i x)) ≤
      Real.exp (-(β j * H j x)) := by
    rw [one_mul]
    exact Real.exp_le_exp.mpr (neg_le_neg hle)
  have h_self_le : Real.exp (-(β j * H j x)) * (β j * H j x) ≤ 1 := by
    have h1 : β j * H j x ≤ Real.exp (β j * H j x) := by
      linarith [Real.add_one_le_exp (β j * H j x)]
    calc
      Real.exp (-(β j * H j x)) * (β j * H j x)
          ≤ Real.exp (-(β j * H j x)) * Real.exp (β j * H j x) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg h_nonneg]
  exact (mul_le_mul_of_nonneg_right h_exp_le hu).trans h_self_le

/-- When $Q$ is finite and $\beta_j H_j$ is $Q$-a.e. measurable and $Q$-a.e. nonnegative for all
$j \le k$, the cumulative potential $\sum_{j=0}^k \beta_j H_j$ is integrable against
`seqGibbsMeasure Q β H k`. -/
theorem integrable_sum_of_seqGibbsMeasure_of_isFiniteMeasure {Q : Measure α} [IsFiniteMeasure Q]
    {β : ℕ → ℝ} {H : ℕ → α → ℝ} (k : ℕ)
    (hmeas : ∀ j ≤ k, AEMeasurable (fun x ↦ β j * H j x) Q)
    (hnonneg : ∀ j ≤ k, ∀ᵐ x ∂Q, 0 ≤ β j * H j x) :
    Integrable (fun x ↦ ∑ j ∈ Finset.range (k + 1), β j * H j x)
      (seqGibbsMeasure Q β H k) := by
  refine integrable_finsetSum _ fun j hj ↦ ?_
  exact integrable_mul_of_seqGibbsMeasure_of_isFiniteMeasure k hmeas hnonneg j
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

end ChainRuleAndReferenceChange

end PaperLib.MeasureTheory
