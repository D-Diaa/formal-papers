module

public import Mathlib.Probability.Moments.Variance

/-!
# Excursion Events, Importance Mixture, and Adler–Blanchet–Liu Estimator

General (non-Gaussian) foundation for the Adler–Blanchet–Liu importance-sampling estimator of
finite-grid excursion probabilities: discrete marginal and grid excursion events, excursion counts,
scalar relative bias, conditional mixture measure $\mathbb{Q}_T(b)$, estimator $\widehat{w}_T(b)$,
restricted-measure representation, absolute continuity, a.e. bounds, change-of-measure formula,
exact unbiasedness, exact second-moment identity, and $|T|^2 - 1$ relative variance bounds.

## Main declarations

- `ProbabilityTheory.marginalExcursionEvent`, `ProbabilityTheory.gridExcursionEvent`,
  `ProbabilityTheory.excursionCount`, `ProbabilityTheory.relativeBias`,
  `ProbabilityTheory.marginalExcursionProb`, `ProbabilityTheory.gridExcursionProb`,
  `ProbabilityTheory.excursionMarginalSum`, `ProbabilityTheory.excursionSelectionWeight`,
  `ProbabilityTheory.excursionImportanceMeasure`, `ProbabilityTheory.excursionEstimator`.
- `ProbabilityTheory.excursionImportanceMeasure_eq_smul_sum_restrict`,
  `ProbabilityTheory.excursionImportanceMeasure_absolutelyContinuous`,
  `ProbabilityTheory.isProbabilityMeasure_excursionImportanceMeasure`,
  `ProbabilityTheory.ae_excursionCount_bounds_excursionImportanceMeasure`,
  `ProbabilityTheory.ae_excursionEstimator_bounds_excursionImportanceMeasure`,
  `ProbabilityTheory.memLp_excursionEstimator_excursionImportanceMeasure`.
- `ProbabilityTheory.integral_mul_excursionEstimator_excursionImportanceMeasure`,
  `ProbabilityTheory.integral_excursionEstimator_excursionImportanceMeasure`,
  `ProbabilityTheory.integral_sq_excursionEstimator_excursionImportanceMeasure`,
  `ProbabilityTheory.variance_excursionEstimator_le_card_sq_sub_one_mul`,
  `ProbabilityTheory.variance_excursionEstimator_div_sq_le_card_sq_sub_one`,
  `ProbabilityTheory.variance_excursionEstimator_div_sq_le_card_sq`,
  `ProbabilityTheory.variance_excursionEstimator_mul_sup'_sq_le`.
-/

@[expose] public section

open Finset MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

section ExcursionEventsAndCount

variable {Ω ι : Type*}

/-- The *marginal excursion event* $A(X, b) = \{\omega \in \Omega \mid b < X(\omega)\}$ for a
real-valued function $X : \Omega \to \mathbb{R}$ and threshold $b \in \mathbb{R}$. -/
def marginalExcursionEvent (X : Ω → ℝ) (b : ℝ) : Set Ω :=
  {ω | b < X ω}

/-- Definitional expansion of `ProbabilityTheory.marginalExcursionEvent`. -/
theorem marginalExcursionEvent_def (X : Ω → ℝ) (b : ℝ) :
    marginalExcursionEvent X b = {ω | b < X ω} := rfl

/-- Membership characterization for `ProbabilityTheory.marginalExcursionEvent`. -/
@[simp, grind =]
theorem mem_marginalExcursionEvent {X : Ω → ℝ} {b : ℝ} {ω : Ω} :
    ω ∈ marginalExcursionEvent X b ↔ b < X ω := Iff.rfl

/-- Preimage characterization $A(X, b) = X^{-1}((b, \infty))$. -/
theorem marginalExcursionEvent_eq_preimage_Ioi (X : Ω → ℝ) (b : ℝ) :
    marginalExcursionEvent X b = X ⁻¹' Ioi b := rfl

/-- The *grid excursion event* $E_T(b) = \{\omega \in \Omega \mid \exists j \in T,\,
b < X_j(\omega)\}$ over a finite index subset $T \subseteq \iota$. -/
def gridExcursionEvent (T : Finset ι) (X : ι → Ω → ℝ) (b : ℝ) : Set Ω :=
  {ω | ∃ j ∈ T, b < X j ω}

/-- Definitional expansion of `ProbabilityTheory.gridExcursionEvent`. -/
theorem gridExcursionEvent_def (T : Finset ι) (X : ι → Ω → ℝ) (b : ℝ) :
    gridExcursionEvent T X b = {ω | ∃ j ∈ T, b < X j ω} := rfl

/-- Membership characterization for `ProbabilityTheory.gridExcursionEvent`. -/
@[simp, grind =]
theorem mem_gridExcursionEvent {T : Finset ι} {X : ι → Ω → ℝ} {b : ℝ} {ω : Ω} :
    ω ∈ gridExcursionEvent T X b ↔ ∃ j ∈ T, b < X j ω := Iff.rfl

/-- Union representation $E_T(b) = \bigcup_{j \in T} A_j(b)$. -/
theorem gridExcursionEvent_eq_biUnion (T : Finset ι) (X : ι → Ω → ℝ) (b : ℝ) :
    gridExcursionEvent T X b = ⋃ j ∈ T, marginalExcursionEvent (X j) b := by
  ext ω; simp

/-- Over the empty grid $T = \emptyset$, the grid excursion event is empty. -/
@[simp, grind =]
theorem gridExcursionEvent_empty (X : ι → Ω → ℝ) (b : ℝ) :
    gridExcursionEvent (∅ : Finset ι) X b = ∅ := by
  ext ω; simp

/-- Every marginal excursion event $A_j(b)$ ($j \in T$) is contained in $E_T(b)$. -/
theorem marginalExcursionEvent_subset_gridExcursionEvent {T : Finset ι} {X : ι → Ω → ℝ}
    {b : ℝ} {j : ι} (hj : j ∈ T) :
    marginalExcursionEvent (X j) b ⊆ gridExcursionEvent T X b :=
  fun _ hω ↦ ⟨j, hj, hω⟩

/-- The *excursion count* $N_T(b)(\omega) = \sum_{j \in T} \mathbf{1}_{A_j(b)}(\omega)$, counting
how many grid indices $j \in T$ exceed threshold $b$ at $\omega$. -/
noncomputable def excursionCount (T : Finset ι) (X : ι → Ω → ℝ) (b : ℝ) (ω : Ω) : ℝ :=
  ∑ j ∈ T, (marginalExcursionEvent (X j) b).indicator (fun _ ↦ (1 : ℝ)) ω

/-- Definitional evaluation formula for `ProbabilityTheory.excursionCount`. -/
@[simp, grind =]
theorem excursionCount_apply (T : Finset ι) (X : ι → Ω → ℝ) (b : ℝ) (ω : Ω) :
    excursionCount T X b ω =
      ∑ j ∈ T, (marginalExcursionEvent (X j) b).indicator (fun _ ↦ (1 : ℝ)) ω := rfl

/-- Over the empty grid $T = \emptyset$, the excursion count vanishes identically. -/
@[grind =]
theorem excursionCount_empty (X : ι → Ω → ℝ) (b : ℝ) (ω : Ω) :
    excursionCount (∅ : Finset ι) X b ω = 0 := by simp

/-- Pointwise nonnegativity $0 \le N_T(b)(\omega)$. -/
theorem excursionCount_nonneg (T : Finset ι) (X : ι → Ω → ℝ) (b : ℝ) (ω : Ω) :
    0 ≤ excursionCount T X b ω :=
  sum_nonneg fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _

/-- Pointwise upper bound $N_T(b)(\omega) \le |T|$. -/
theorem excursionCount_le_card (T : Finset ι) (X : ι → Ω → ℝ) (b : ℝ) (ω : Ω) :
    excursionCount T X b ω ≤ (#T : ℝ) := by
  rw [excursionCount_apply]
  calc ∑ j ∈ T, (marginalExcursionEvent (X j) b).indicator (fun _ ↦ (1 : ℝ)) ω
    _ ≤ ∑ _j ∈ T, (1 : ℝ) := sum_le_sum fun j _ ↦ by
        by_cases h : ω ∈ marginalExcursionEvent (X j) b <;> simp [h]
    _ = (#T : ℝ) := by simp

/-- On the grid excursion event $E_T(b)$, at least one coordinate exceeds $b$, so
$1 \le N_T(b)(\omega)$. -/
theorem one_le_excursionCount_of_mem {T : Finset ι} {X : ι → Ω → ℝ} {b : ℝ} {ω : Ω}
    (hω : ω ∈ gridExcursionEvent T X b) : 1 ≤ excursionCount T X b ω := by
  obtain ⟨j, hj, hlt⟩ := hω
  rw [excursionCount_apply]
  calc (1 : ℝ) = (marginalExcursionEvent (X j) b).indicator (fun _ ↦ (1 : ℝ)) ω := by
        rw [indicator_of_mem hlt]
    _ ≤ ∑ k ∈ T, (marginalExcursionEvent (X k) b).indicator (fun _ ↦ (1 : ℝ)) ω :=
        single_le_sum (f := fun k ↦ (marginalExcursionEvent (X k) b).indicator (fun _ ↦ (1 : ℝ)) ω)
          (fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _) hj

/-- Outside the grid excursion event $E_T(b)$, $N_T(b)(\omega) = 0$. -/
theorem excursionCount_eq_zero_of_notMem {T : Finset ι} {X : ι → Ω → ℝ} {b : ℝ} {ω : Ω}
    (hω : ω ∉ gridExcursionEvent T X b) : excursionCount T X b ω = 0 := by
  rw [excursionCount_apply]
  refine sum_eq_zero fun j hj ↦ ?_
  have hnot : ω ∉ marginalExcursionEvent (X j) b := fun h ↦ hω ⟨j, hj, h⟩
  exact indicator_of_notMem hnot _

/-- Strict positivity characterization $0 < N_T(b)(\omega) \iff \omega \in E_T(b)$. -/
theorem excursionCount_pos_iff {T : Finset ι} {X : ι → Ω → ℝ} {b : ℝ} {ω : Ω} :
    0 < excursionCount T X b ω ↔ ω ∈ gridExcursionEvent T X b := by
  constructor
  · intro hpos
    by_contra hnot
    linarith [excursionCount_eq_zero_of_notMem hnot]
  · intro hmem
    exact zero_lt_one.trans_le (one_le_excursionCount_of_mem hmem)

/-- The *scalar relative bias* $\beta_{\mathrm{rel}}(w, w_T) = (w - w_T) / w$ of a discrete-grid
approximation $w_T \in \mathbb{R}$ relative to a target value $w \in \mathbb{R}$. -/
noncomputable def relativeBias (w wT : ℝ) : ℝ := (w - wT) / w

/-- Definitional evaluation formula for `ProbabilityTheory.relativeBias`. -/
@[simp, grind =]
theorem relativeBias_apply (w wT : ℝ) : relativeBias w wT = (w - wT) / w := rfl

/-- The relative bias of a target value $w$ against itself vanishes. -/
@[grind =]
theorem relativeBias_self (w : ℝ) : relativeBias w w = 0 := by simp

/-- Nonnegativity $\beta_{\mathrm{rel}}(w, w_T) \ge 0$ when $w_T \le w$ and $w > 0$. -/
theorem relativeBias_nonneg {w wT : ℝ} (hwT : wT ≤ w) (hw : 0 < w) :
    0 ≤ relativeBias w wT :=
  div_nonneg (sub_nonneg.mpr hwT) hw.le

end ExcursionEventsAndCount

section ExcursionMeasureAndEstimator

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- The *marginal excursion probability* $p(X, b) = \mu_{\mathbb{R}}(A(X, b))$. -/
noncomputable def marginalExcursionProb (μ : Measure Ω) (X : Ω → ℝ) (b : ℝ) : ℝ :=
  μ.real (marginalExcursionEvent X b)

/-- Definitional evaluation formula for `ProbabilityTheory.marginalExcursionProb`. -/
@[simp, grind =]
theorem marginalExcursionProb_apply (μ : Measure Ω) (X : Ω → ℝ) (b : ℝ) :
    marginalExcursionProb μ X b = μ.real (marginalExcursionEvent X b) := rfl

/-- Nonnegativity of the marginal excursion probability $0 \le p(X, b)$. -/
theorem marginalExcursionProb_nonneg (μ : Measure Ω) (X : Ω → ℝ) (b : ℝ) :
    0 ≤ marginalExcursionProb μ X b := measureReal_nonneg

/-- The *grid excursion probability* $w_T(b) = \mu_{\mathbb{R}}(E_T(b))$. -/
noncomputable def gridExcursionProb (μ : Measure Ω) (T : Finset ι) (X : ι → Ω → ℝ) (b : ℝ) : ℝ :=
  μ.real (gridExcursionEvent T X b)

/-- Definitional evaluation formula for `ProbabilityTheory.gridExcursionProb`. -/
@[simp, grind =]
theorem gridExcursionProb_apply (μ : Measure Ω) (T : Finset ι) (X : ι → Ω → ℝ) (b : ℝ) :
    gridExcursionProb μ T X b = μ.real (gridExcursionEvent T X b) := rfl

/-- Nonnegativity of the grid excursion probability $0 \le w_T(b)$. -/
theorem gridExcursionProb_nonneg (μ : Measure Ω) (T : Finset ι) (X : ι → Ω → ℝ) (b : ℝ) :
    0 ≤ gridExcursionProb μ T X b := measureReal_nonneg

/-- Over the empty grid $T = \emptyset$, the grid excursion probability vanishes. -/
@[grind =]
theorem gridExcursionProb_empty (μ : Measure Ω) (X : ι → Ω → ℝ) (b : ℝ) :
    gridExcursionProb μ (∅ : Finset ι) X b = 0 := by simp

/-- The *sum of marginal excursion probabilities* $S_T(b) = \sum_{j \in T} p_j(b)$. -/
noncomputable def excursionMarginalSum (μ : Measure Ω) (T : Finset ι) (X : ι → Ω → ℝ)
    (b : ℝ) : ℝ :=
  ∑ j ∈ T, marginalExcursionProb μ (X j) b

/-- Definitional evaluation formula for `ProbabilityTheory.excursionMarginalSum`. -/
@[simp, grind =]
theorem excursionMarginalSum_apply (μ : Measure Ω) (T : Finset ι) (X : ι → Ω → ℝ) (b : ℝ) :
    excursionMarginalSum μ T X b = ∑ j ∈ T, marginalExcursionProb μ (X j) b := rfl

/-- Nonnegativity of the marginal excursion probability sum $0 \le S_T(b)$. -/
theorem excursionMarginalSum_nonneg (μ : Measure Ω) (T : Finset ι) (X : ι → Ω → ℝ) (b : ℝ) :
    0 ≤ excursionMarginalSum μ T X b :=
  sum_nonneg fun _ _ ↦ marginalExcursionProb_nonneg μ _ b

/-- Over the empty grid $T = \emptyset$, the marginal excursion probability sum vanishes. -/
@[grind =]
theorem excursionMarginalSum_empty (μ : Measure Ω) (X : ι → Ω → ℝ) (b : ℝ) :
    excursionMarginalSum μ (∅ : Finset ι) X b = 0 := by simp

/-- Strict positivity $S_T(b) > 0$ implies $T$ is nonempty. -/
theorem nonempty_of_excursionMarginalSum_pos {μ : Measure Ω} {T : Finset ι} {X : ι → Ω → ℝ}
    {b : ℝ} (hS : 0 < excursionMarginalSum μ T X b) : T.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty.mp h, excursionMarginalSum_empty] at hS
  exact lt_irrefl 0 hS

/-- Each marginal excursion probability $p_j(b)$ ($j \in T$) is bounded by the sum $S_T(b)$. -/
theorem marginalExcursionProb_le_excursionMarginalSum (μ : Measure Ω) {T : Finset ι}
    (X : ι → Ω → ℝ) (b : ℝ) {j : ι} (hj : j ∈ T) :
    marginalExcursionProb μ (X j) b ≤ excursionMarginalSum μ T X b :=
  single_le_sum (fun _ _ ↦ marginalExcursionProb_nonneg μ _ b) hj

/-- Each marginal excursion probability $p_j(b)$ ($j \in T$) is bounded by $w_T(b)$ on any finite
measure space. -/
theorem marginalExcursionProb_le_gridExcursionProb (μ : Measure Ω) [IsFiniteMeasure μ]
    {T : Finset ι} (X : ι → Ω → ℝ) (b : ℝ) {j : ι} (hj : j ∈ T) :
    marginalExcursionProb μ (X j) b ≤ gridExcursionProb μ T X b :=
  measureReal_mono (marginalExcursionEvent_subset_gridExcursionEvent hj) (measure_ne_top μ _)

/-- Union bound $w_T(b) \le S_T(b)$ for any measure $\mu$. -/
theorem gridExcursionProb_le_excursionMarginalSum (μ : Measure Ω)
    (T : Finset ι) (X : ι → Ω → ℝ) (b : ℝ) :
    gridExcursionProb μ T X b ≤ excursionMarginalSum μ T X b := by
  rw [gridExcursionProb_apply, gridExcursionEvent_eq_biUnion, excursionMarginalSum_apply]
  exact measureReal_biUnion_finset_le T (fun j ↦ marginalExcursionEvent (X j) b)

/-- Upper bound $S_T(b) \le |T|\,w_T(b)$ on any finite measure space. -/
theorem excursionMarginalSum_le_card_mul_gridExcursionProb (μ : Measure Ω) [IsFiniteMeasure μ]
    (T : Finset ι) (X : ι → Ω → ℝ) (b : ℝ) :
    excursionMarginalSum μ T X b ≤ (#T : ℝ) * gridExcursionProb μ T X b := by
  rw [excursionMarginalSum_apply]
  calc ∑ j ∈ T, marginalExcursionProb μ (X j) b
    _ ≤ ∑ _j ∈ T, gridExcursionProb μ T X b :=
        sum_le_sum fun j hj ↦ marginalExcursionProb_le_gridExcursionProb μ X b hj
    _ = (#T : ℝ) * gridExcursionProb μ T X b := by rw [sum_const, nsmul_eq_mul]

/-- On a finite measure space, $S_T(b) > 0$ implies $w_T(b) > 0$. -/
theorem gridExcursionProb_pos_of_excursionMarginalSum_pos {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : Finset ι} {X : ι → Ω → ℝ} {b : ℝ} (hS : 0 < excursionMarginalSum μ T X b) :
    0 < gridExcursionProb μ T X b := by
  by_contra hle
  have hw0 : gridExcursionProb μ T X b = 0 :=
    le_antisymm (not_lt.mp hle) (gridExcursionProb_nonneg μ T X b)
  have hS0 := excursionMarginalSum_le_card_mul_gridExcursionProb μ T X b
  rw [hw0, mul_zero] at hS0
  linarith

/-- The *excursion selection weight* $q_k(b) = p_k(b) / S_T(b)$ (vanishing when $S_T(b) = 0$). -/
noncomputable def excursionSelectionWeight (μ : Measure Ω) (T : Finset ι) (X : ι → Ω → ℝ)
    (b : ℝ) (k : ι) : ℝ :=
  marginalExcursionProb μ (X k) b / excursionMarginalSum μ T X b

/-- Definitional evaluation formula for `ProbabilityTheory.excursionSelectionWeight`. -/
@[simp, grind =]
theorem excursionSelectionWeight_apply (μ : Measure Ω) (T : Finset ι) (X : ι → Ω → ℝ)
    (b : ℝ) (k : ι) :
    excursionSelectionWeight μ T X b k =
      marginalExcursionProb μ (X k) b / excursionMarginalSum μ T X b := rfl

/-- Nonnegativity of the excursion selection weight $0 \le q_k(b)$. -/
theorem excursionSelectionWeight_nonneg (μ : Measure Ω) (T : Finset ι) (X : ι → Ω → ℝ)
    (b : ℝ) (k : ι) : 0 ≤ excursionSelectionWeight μ T X b k :=
  div_nonneg (marginalExcursionProb_nonneg μ _ b) (excursionMarginalSum_nonneg μ T X b)

/-- Normalization $\sum_{k \in T} q_k(b) = 1$ whenever $S_T(b) > 0$. -/
theorem sum_excursionSelectionWeight {μ : Measure Ω} {T : Finset ι} {X : ι → Ω → ℝ} {b : ℝ}
    (hS : 0 < excursionMarginalSum μ T X b) :
    ∑ k ∈ T, excursionSelectionWeight μ T X b k = 1 := by
  simp only [excursionSelectionWeight_apply, ← sum_div, ← excursionMarginalSum_apply]
  exact div_self hS.ne'

/-- The *excursion importance-sampling mixture measure*
$\mathbb{Q}_T(b) = \sum_{k \in T} \max(q_k(b), 0)\,\mu[\cdot \mid A_k(b)]$, encoded in `ℝ≥0∞` via
`ENNReal.ofReal`. -/
noncomputable def excursionImportanceMeasure (μ : Measure Ω) (T : Finset ι) (X : ι → Ω → ℝ)
    (b : ℝ) : Measure Ω :=
  ∑ k ∈ T, ENNReal.ofReal (excursionSelectionWeight μ T X b k) •
    μ[|marginalExcursionEvent (X k) b]

/-- Definitional expansion of `ProbabilityTheory.excursionImportanceMeasure`. -/
theorem excursionImportanceMeasure_def (μ : Measure Ω) (T : Finset ι) (X : ι → Ω → ℝ) (b : ℝ) :
    excursionImportanceMeasure μ T X b =
      ∑ k ∈ T, ENNReal.ofReal (excursionSelectionWeight μ T X b k) •
        μ[|marginalExcursionEvent (X k) b] := rfl

/-- Over the empty grid $T = \emptyset$, the excursion importance mixture is the zero measure. -/
@[simp, grind =]
theorem excursionImportanceMeasure_empty (μ : Measure Ω) (X : ι → Ω → ℝ) (b : ℝ) :
    excursionImportanceMeasure μ (∅ : Finset ι) X b = 0 := by
  simp [excursionImportanceMeasure_def]

/-- The *Adler–Blanchet–Liu excursion estimator*
$\widehat{w}_T(b)(\omega) = S_T(b) / N_T(b)(\omega)$, taking the value $0$ outside $E_T(b)$. -/
noncomputable def excursionEstimator (μ : Measure Ω) (T : Finset ι) (X : ι → Ω → ℝ)
    (b : ℝ) (ω : Ω) : ℝ :=
  excursionMarginalSum μ T X b / excursionCount T X b ω

/-- Definitional evaluation formula for `ProbabilityTheory.excursionEstimator`. -/
@[simp, grind =]
theorem excursionEstimator_apply (μ : Measure Ω) (T : Finset ι) (X : ι → Ω → ℝ)
    (b : ℝ) (ω : Ω) :
    excursionEstimator μ T X b ω = excursionMarginalSum μ T X b / excursionCount T X b ω := rfl

/-- Outside the grid excursion event $E_T(b)$, $\widehat{w}_T(b)(\omega) = 0$. -/
theorem excursionEstimator_of_notMem (μ : Measure Ω) {T : Finset ι} {X : ι → Ω → ℝ}
    {b : ℝ} {ω : Ω} (hω : ω ∉ gridExcursionEvent T X b) :
    excursionEstimator μ T X b ω = 0 := by
  rw [excursionEstimator_apply, excursionCount_eq_zero_of_notMem hω, div_zero]

/-- When $S_T(b) = 0$, the excursion estimator vanishes identically. -/
theorem excursionEstimator_of_excursionMarginalSum_eq_zero {μ : Measure Ω} {T : Finset ι}
    {X : ι → Ω → ℝ} {b : ℝ} (hS : excursionMarginalSum μ T X b = 0) (ω : Ω) :
    excursionEstimator μ T X b ω = 0 := by
  rw [excursionEstimator_apply, hS, zero_div]

/-- Pointwise nonnegativity $0 \le \widehat{w}_T(b)(\omega)$. -/
theorem excursionEstimator_nonneg (μ : Measure Ω) (T : Finset ι) (X : ι → Ω → ℝ)
    (b : ℝ) (ω : Ω) : 0 ≤ excursionEstimator μ T X b ω :=
  div_nonneg (excursionMarginalSum_nonneg μ T X b) (excursionCount_nonneg T X b ω)

/-- Pointwise upper bound $\widehat{w}_T(b)(\omega) \le S_T(b)$. -/
theorem excursionEstimator_le_excursionMarginalSum (μ : Measure Ω) (T : Finset ι)
    (X : ι → Ω → ℝ) (b : ℝ) (ω : Ω) :
    excursionEstimator μ T X b ω ≤ excursionMarginalSum μ T X b := by
  by_cases hω : ω ∈ gridExcursionEvent T X b
  · rw [excursionEstimator_apply]
    exact div_le_self (excursionMarginalSum_nonneg μ T X b) (one_le_excursionCount_of_mem hω)
  · rw [excursionEstimator_of_notMem μ hω]
    exact excursionMarginalSum_nonneg μ T X b

/-- Pointwise lower bound $S_T(b) / |T| \le \widehat{w}_T(b)(\omega)$ on $E_T(b)$. -/
theorem excursionMarginalSum_div_card_le_excursionEstimator (μ : Measure Ω) {T : Finset ι}
    {X : ι → Ω → ℝ} {b : ℝ} {ω : Ω} (hω : ω ∈ gridExcursionEvent T X b) :
    excursionMarginalSum μ T X b / (#T : ℝ) ≤ excursionEstimator μ T X b ω := by
  rw [excursionEstimator_apply]
  exact div_le_div_of_nonneg_left (excursionMarginalSum_nonneg μ T X b)
    (excursionCount_pos_iff.mpr hω) (excursionCount_le_card T X b ω)

/-! ### Measurability of excursion events, counts, and estimators -/

/-- Measurability of the marginal excursion event $A(X, b)$ for measurable $X$. -/
theorem measurableSet_marginalExcursionEvent {X : Ω → ℝ} (hX : Measurable X) (b : ℝ) :
    MeasurableSet (marginalExcursionEvent X b) :=
  hX measurableSet_Ioi

/-- Null-measurability of the marginal excursion event $A(X, b)$ for $\mu$-a.e. measurable $X$. -/
theorem nullMeasurableSet_marginalExcursionEvent {μ : Measure Ω} {X : Ω → ℝ}
    (hX : AEMeasurable X μ) (b : ℝ) :
    NullMeasurableSet (marginalExcursionEvent X b) μ :=
  hX.nullMeasurable measurableSet_Ioi

/-- Measurability of the grid excursion event $E_T(b)$ when each $X_j$ ($j \in T$) is measurable. -/
theorem measurableSet_gridExcursionEvent {T : Finset ι} {X : ι → Ω → ℝ}
    (hX : ∀ j ∈ T, Measurable (X j)) (b : ℝ) :
    MeasurableSet (gridExcursionEvent T X b) := by
  rw [gridExcursionEvent_eq_biUnion]
  exact T.measurableSet_biUnion fun j hj ↦ measurableSet_marginalExcursionEvent (hX j hj) b

/-- Null-measurability of the grid excursion event $E_T(b)$ when each $X_j$ ($j \in T$) is
$\mu$-a.e. measurable. -/
theorem nullMeasurableSet_gridExcursionEvent {μ : Measure Ω} {T : Finset ι} {X : ι → Ω → ℝ}
    (hX : ∀ j ∈ T, AEMeasurable (X j) μ) (b : ℝ) :
    NullMeasurableSet (gridExcursionEvent T X b) μ := by
  rw [gridExcursionEvent_eq_biUnion]
  exact NullMeasurableSet.biUnion T.countable_toSet fun j hj ↦
    nullMeasurableSet_marginalExcursionEvent (hX j hj) b

/-- Measurability of the excursion count $N_T(b)$ when each $X_j$ ($j \in T$) is measurable. -/
theorem measurable_excursionCount {T : Finset ι} {X : ι → Ω → ℝ}
    (hX : ∀ j ∈ T, Measurable (X j)) (b : ℝ) :
    Measurable (excursionCount T X b) :=
  Finset.measurable_sum T fun j hj ↦
    measurable_const.indicator (measurableSet_marginalExcursionEvent (hX j hj) b)

/-- Almost-everywhere measurability of the excursion count $N_T(b)$ when each $X_j$ ($j \in T$) is
$\mu$-a.e. measurable. -/
theorem aemeasurable_excursionCount {μ : Measure Ω} {T : Finset ι} {X : ι → Ω → ℝ}
    (hX : ∀ j ∈ T, AEMeasurable (X j) μ) (b : ℝ) :
    AEMeasurable (excursionCount T X b) μ :=
  Finset.aemeasurable_fun_sum T fun j hj ↦
    aemeasurable_const.indicator₀ (nullMeasurableSet_marginalExcursionEvent (hX j hj) b)

/-- Measurability of the Adler–Blanchet–Liu estimator $\widehat{w}_T(b)$ when each $X_j$ ($j \in T$)
is measurable. -/
theorem measurable_excursionEstimator (μ : Measure Ω) {T : Finset ι} {X : ι → Ω → ℝ}
    (hX : ∀ j ∈ T, Measurable (X j)) (b : ℝ) :
    Measurable (excursionEstimator μ T X b) :=
  measurable_const.div (measurable_excursionCount hX b)

/-- Almost-everywhere measurability of the Adler–Blanchet–Liu estimator $\widehat{w}_T(b)$ when
each $X_j$ ($j \in T$) is $\mu$-a.e. measurable. -/
theorem aemeasurable_excursionEstimator {μ : Measure Ω} {T : Finset ι} {X : ι → Ω → ℝ}
    (hX : ∀ j ∈ T, AEMeasurable (X j) μ) (b : ℝ) :
    AEMeasurable (excursionEstimator μ T X b) μ :=
  aemeasurable_const.div (aemeasurable_excursionCount hX b)

/-! ### Measure representation and concentration of the excursion mixture -/

/-- Exact restricted-measure representation on any finite measure space:
$\mathbb{Q}_T(b) = \max(S_T(b)^{-1}, 0) \sum_{k \in T} \mu|_{A_k(b)}$. -/
theorem excursionImportanceMeasure_eq_smul_sum_restrict (μ : Measure Ω) [IsFiniteMeasure μ]
    (T : Finset ι) (X : ι → Ω → ℝ) (b : ℝ) :
    excursionImportanceMeasure μ T X b =
      ENNReal.ofReal (excursionMarginalSum μ T X b)⁻¹ •
        ∑ k ∈ T, μ.restrict (marginalExcursionEvent (X k) b) := by
  rw [excursionImportanceMeasure_def, smul_sum]
  rcases eq_or_lt_of_le (excursionMarginalSum_nonneg μ T X b) with hS0 | hSpos
  · simp only [excursionSelectionWeight_apply, ← hS0, div_zero, inv_zero, ENNReal.ofReal_zero,
      zero_smul]
  · refine sum_congr rfl fun k _ ↦ ?_
    set A := marginalExcursionEvent (X k) b
    by_cases hμA : μ A = 0
    · have hp0 : marginalExcursionProb μ (X k) b = 0 := by
        simp [marginalExcursionProb_apply, Measure.real, A, hμA]
      rw [excursionSelectionWeight_apply, hp0, zero_div, ENNReal.ofReal_zero, zero_smul,
        Measure.restrict_eq_zero.mpr hμA, smul_zero]
    · have htop : μ A ≠ ⊤ := measure_ne_top μ A
      have hof : ENNReal.ofReal (marginalExcursionProb μ (X k) b) = μ A := by
        rw [marginalExcursionProb_apply, Measure.real, ENNReal.ofReal_toReal htop]
      rw [excursionSelectionWeight_apply, div_eq_inv_mul,
        ENNReal.ofReal_mul (inv_nonneg.mpr hSpos.le), hof, cond, smul_smul, mul_assoc,
        ENNReal.mul_inv_cancel hμA htop, mul_one]

/-- On any finite measure space, the excursion importance-sampling mixture $\mathbb{Q}_T(b)$ is a
finite measure. -/
instance instIsFiniteMeasureExcursionImportanceMeasure (μ : Measure Ω) [IsFiniteMeasure μ]
    (T : Finset ι) (X : ι → Ω → ℝ) (b : ℝ) :
    IsFiniteMeasure (excursionImportanceMeasure μ T X b) := by
  refine ⟨?_⟩
  rw [excursionImportanceMeasure_eq_smul_sum_restrict, smul_apply, smul_eq_mul]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  rw [sum_apply]
  exact ENNReal.sum_lt_top.mpr fun k _ ↦ by
    rw [Measure.restrict_apply_univ]
    exact measure_lt_top μ _

/-- Absolute continuity $\mathbb{Q}_T(b) \ll \mu$ on any finite measure space. -/
theorem excursionImportanceMeasure_absolutelyContinuous (μ : Measure Ω) [IsFiniteMeasure μ]
    (T : Finset ι) (X : ι → Ω → ℝ) (b : ℝ) :
    excursionImportanceMeasure μ T X b ≪ μ := by
  intro s hs
  rw [excursionImportanceMeasure_eq_smul_sum_restrict, smul_apply, smul_eq_mul, sum_apply]
  have hzero : ∀ k ∈ T, (μ.restrict (marginalExcursionEvent (X k) b)) s = 0 := fun k _ ↦
    nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq hs)
  rw [sum_eq_zero hzero, mul_zero]

/-- When $S_T(b) > 0$ on a finite measure space, $\mathbb{Q}_T(b)$ is a probability measure. -/
theorem isProbabilityMeasure_excursionImportanceMeasure {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : Finset ι} {X : ι → Ω → ℝ} {b : ℝ} (hS : 0 < excursionMarginalSum μ T X b) :
    IsProbabilityMeasure (excursionImportanceMeasure μ T X b) := by
  refine ⟨?_⟩
  rw [excursionImportanceMeasure_eq_smul_sum_restrict, smul_apply, smul_eq_mul, sum_apply]
  have hsum : ∑ k ∈ T, (μ.restrict (marginalExcursionEvent (X k) b)) univ =
      ENNReal.ofReal (excursionMarginalSum μ T X b) := by
    rw [excursionMarginalSum_apply,
      ENNReal.ofReal_sum_of_nonneg fun k _ ↦ marginalExcursionProb_nonneg μ (X k) b]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [Measure.restrict_apply_univ, marginalExcursionProb_apply, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top μ _)]
  rw [hsum, ← ENNReal.ofReal_mul (inv_nonneg.mpr hS.le), inv_mul_cancel₀ hS.ne', ENNReal.ofReal_one]

/-- When every $X_j$ ($j \in T$) is $\mu$-almost everywhere measurable, the excursion mixture
assigns zero mass to the complement $E_T(b)^{\mathrm{c}}$. -/
theorem excursionImportanceMeasure_compl_gridExcursionEvent {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : Finset ι} {X : ι → Ω → ℝ} (hX : ∀ j ∈ T, AEMeasurable (X j) μ) (b : ℝ) :
    excursionImportanceMeasure μ T X b (gridExcursionEvent T X b)ᶜ = 0 := by
  rw [excursionImportanceMeasure_eq_smul_sum_restrict, smul_apply, smul_eq_mul, sum_apply]
  have hzero : ∀ k ∈ T,
      (μ.restrict (marginalExcursionEvent (X k) b)) (gridExcursionEvent T X b)ᶜ = 0 := by
    intro k hk
    rw [Measure.restrict_apply₀' (nullMeasurableSet_marginalExcursionEvent (hX k hk) b)]
    have hemp : (gridExcursionEvent T X b)ᶜ ∩ marginalExcursionEvent (X k) b = ∅ := by
      ext ω
      simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
      intro hnot hmem
      exact hnot (marginalExcursionEvent_subset_gridExcursionEvent hk hmem)
    rw [hemp, measure_empty]
  rw [sum_eq_zero hzero, mul_zero]

/-- Under $\mu$-almost-everywhere measurability of $(X_j)_{j \in T}$, $\mathbb{Q}_T(b)$-almost
every sample $\omega$ belongs to the grid excursion event $E_T(b)$. -/
theorem ae_mem_gridExcursionEvent_excursionImportanceMeasure {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : Finset ι} {X : ι → Ω → ℝ} (hX : ∀ j ∈ T, AEMeasurable (X j) μ) (b : ℝ) :
    ∀ᵐ ω ∂(excursionImportanceMeasure μ T X b), ω ∈ gridExcursionEvent T X b := by
  rw [ae_iff]
  exact excursionImportanceMeasure_compl_gridExcursionEvent hX b

/-- Under $\mu$-almost-everywhere measurability of $(X_j)_{j \in T}$, $1 \le N_T(b)(\omega) \le
|T|$ holds for $\mathbb{Q}_T(b)$-almost every $\omega$. -/
theorem ae_excursionCount_bounds_excursionImportanceMeasure {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : Finset ι} {X : ι → Ω → ℝ} (hX : ∀ j ∈ T, AEMeasurable (X j) μ) (b : ℝ) :
    ∀ᵐ ω ∂(excursionImportanceMeasure μ T X b),
      1 ≤ excursionCount T X b ω ∧ excursionCount T X b ω ≤ (#T : ℝ) :=
  (ae_mem_gridExcursionEvent_excursionImportanceMeasure hX b).mono fun ω hω ↦
    ⟨one_le_excursionCount_of_mem hω, excursionCount_le_card T X b ω⟩

/-- Under $\mu$-almost-everywhere measurability of $(X_j)_{j \in T}$,
$S_T(b) / |T| \le \widehat{w}_T(b)(\omega) \le S_T(b)$ holds for $\mathbb{Q}_T(b)$-almost every
$\omega$. -/
theorem ae_excursionEstimator_bounds_excursionImportanceMeasure {μ : Measure Ω}
    [IsFiniteMeasure μ] {T : Finset ι} {X : ι → Ω → ℝ}
    (hX : ∀ j ∈ T, AEMeasurable (X j) μ) (b : ℝ) :
    ∀ᵐ ω ∂(excursionImportanceMeasure μ T X b),
      excursionMarginalSum μ T X b / (#T : ℝ) ≤ excursionEstimator μ T X b ω ∧
        excursionEstimator μ T X b ω ≤ excursionMarginalSum μ T X b :=
  (ae_mem_gridExcursionEvent_excursionImportanceMeasure hX b).mono fun ω hω ↦
    ⟨excursionMarginalSum_div_card_le_excursionEstimator μ hω,
      excursionEstimator_le_excursionMarginalSum μ T X b ω⟩

/-- The Adler–Blanchet–Liu estimator belongs to $L^2(\mathbb{Q}_T(b))$ on any finite measure space
whenever each $X_j$ ($j \in T$) is $\mu$-almost everywhere measurable. -/
theorem memLp_excursionEstimator_excursionImportanceMeasure {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : Finset ι} {X : ι → Ω → ℝ} (hX : ∀ j ∈ T, AEMeasurable (X j) μ) (b : ℝ) :
    MemLp (excursionEstimator μ T X b) 2 (excursionImportanceMeasure μ T X b) := by
  have hae : AEMeasurable (excursionEstimator μ T X b) (excursionImportanceMeasure μ T X b) :=
    (aemeasurable_excursionEstimator hX b).mono_ac
      (excursionImportanceMeasure_absolutelyContinuous μ T X b)
  exact memLp_of_bounded (a := 0) (b := excursionMarginalSum μ T X b)
    (ae_of_all _ fun ω ↦
      ⟨excursionEstimator_nonneg μ T X b ω, excursionEstimator_le_excursionMarginalSum μ T X b ω⟩)
    hae.aestronglyMeasurable 2

/-! ### Unbiasedness, exact second moment, and relative variance bounds -/

private lemma integrableOn_excursionEstimator {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : Finset ι} {X : ι → Ω → ℝ} (hX : ∀ j ∈ T, AEMeasurable (X j) μ) (b : ℝ) :
    IntegrableOn (excursionEstimator μ T X b) (gridExcursionEvent T X b) μ := by
  refine (integrableOn_const (C := excursionMarginalSum μ T X b)).mono'
    (aemeasurable_excursionEstimator hX b).restrict.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (excursionEstimator_nonneg μ T X b ω)]
  exact excursionEstimator_le_excursionMarginalSum μ T X b ω

/-- Change-of-measure identity for the Adler–Blanchet–Liu importance mixture: whenever
$S_T(b) > 0$ and $f : \Omega \to \mathbb{R}$ is $\mu$-integrable on $E_T(b)$,
$\int_\Omega f(\omega)\,\widehat{w}_T(b)(\omega)\,\mathbb{Q}_T(b)(\mathrm{d}\omega) =
\int_{E_T(b)} f(\omega)\,\mu(\mathrm{d}\omega)$. -/
theorem integral_mul_excursionEstimator_excursionImportanceMeasure {μ : Measure Ω}
    [IsFiniteMeasure μ] {T : Finset ι} {X : ι → Ω → ℝ}
    (hX : ∀ j ∈ T, AEMeasurable (X j) μ) {b : ℝ} (hS : 0 < excursionMarginalSum μ T X b)
    {f : Ω → ℝ} (hf : IntegrableOn f (gridExcursionEvent T X b) μ) :
    ∫ ω, f ω * excursionEstimator μ T X b ω ∂(excursionImportanceMeasure μ T X b) =
      ∫ ω in gridExcursionEvent T X b, f ω ∂μ := by
  set S := excursionMarginalSum μ T X b
  have hS_ne : S ≠ 0 := hS.ne'
  have hfk : ∀ k ∈ T, IntegrableOn f (marginalExcursionEvent (X k) b) μ := fun k hk ↦
    hf.mono_set (marginalExcursionEvent_subset_gridExcursionEvent hk)
  have hfwk : ∀ k ∈ T,
      Integrable (fun ω ↦ f ω * excursionEstimator μ T X b ω)
        (μ.restrict (marginalExcursionEvent (X k) b)) := by
    intro k hk
    have hae : AEStronglyMeasurable (fun ω ↦ f ω * excursionEstimator μ T X b ω)
        (μ.restrict (marginalExcursionEvent (X k) b)) :=
      (hfk k hk).aestronglyMeasurable.mul
        ((aemeasurable_excursionEstimator hX b).restrict.aestronglyMeasurable)
    refine ((hfk k hk).norm.const_mul S).mono' hae (ae_of_all _ fun ω ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (excursionEstimator_nonneg μ T X b ω), mul_comm S]
    exact mul_le_mul_of_nonneg_left (excursionEstimator_le_excursionMarginalSum μ T X b ω)
      (abs_nonneg _)
  have hindk : ∀ k ∈ T,
      Integrable ((marginalExcursionEvent (X k) b).indicator
        (fun ω ↦ f ω / excursionCount T X b ω)) μ := by
    intro k hk
    have hns := nullMeasurableSet_marginalExcursionEvent (hX k hk) b
    refine ((IntegrableOn.integrable_indicator₀ (hfk k hk).norm hns)).mono' ?_
      (ae_of_all _ fun ω ↦ ?_)
    · exact (aestronglyMeasurable_indicator_iff₀ hns).mpr
        ((hfk k hk).aemeasurable.div
          (aemeasurable_excursionCount hX b).restrict).aestronglyMeasurable
    · by_cases hmem : ω ∈ marginalExcursionEvent (X k) b
      · rw [indicator_of_mem hmem, indicator_of_mem hmem, Real.norm_eq_abs, abs_div,
          abs_of_nonneg (excursionCount_nonneg T X b ω), Real.norm_eq_abs]
        exact div_le_self (abs_nonneg _)
          (one_le_excursionCount_of_mem (marginalExcursionEvent_subset_gridExcursionEvent hk hmem))
      · simp [indicator_of_notMem hmem]
  have hpt : (fun ω ↦ ∑ k ∈ T,
      (marginalExcursionEvent (X k) b).indicator (fun ω ↦ f ω / excursionCount T X b ω) ω) =
      (gridExcursionEvent T X b).indicator f := by
    ext ω
    have hsum_eq : ∑ k ∈ T,
        (marginalExcursionEvent (X k) b).indicator (fun ω ↦ f ω / excursionCount T X b ω) ω =
        excursionCount T X b ω * (f ω / excursionCount T X b ω) := by
      rw [excursionCount_apply, sum_mul]
      refine sum_congr rfl fun k _ ↦ ?_
      by_cases hmem : ω ∈ marginalExcursionEvent (X k) b <;> simp [hmem]
    rw [hsum_eq]
    by_cases hmem : ω ∈ gridExcursionEvent T X b
    · have hNne : excursionCount T X b ω ≠ 0 := (excursionCount_pos_iff.mpr hmem).ne'
      rw [indicator_of_mem hmem, mul_div_cancel₀ _ hNne]
    · rw [indicator_of_notMem hmem, excursionCount_eq_zero_of_notMem hmem, zero_mul]
  rw [excursionImportanceMeasure_eq_smul_sum_restrict, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hS.le), integral_finsetSum_measure hfwk, mul_sum]
  have hterm : ∀ k ∈ T,
      S⁻¹ * ∫ ω in marginalExcursionEvent (X k) b, f ω * excursionEstimator μ T X b ω ∂μ =
        ∫ ω, (marginalExcursionEvent (X k) b).indicator
          (fun ω ↦ f ω / excursionCount T X b ω) ω ∂μ := by
    intro k hk
    rw [← integral_const_mul,
      integral_indicator₀ (nullMeasurableSet_marginalExcursionEvent (hX k hk) b)]
    refine setIntegral_congr_ae₀ (nullMeasurableSet_marginalExcursionEvent (hX k hk) b)
      (ae_of_all _ fun ω _ ↦ ?_)
    rw [excursionEstimator_apply]
    change S⁻¹ * (f ω * (S / excursionCount T X b ω)) = f ω / excursionCount T X b ω
    field_simp [hS_ne]
  rw [sum_congr rfl hterm, ← integral_finsetSum T hindk, hpt,
    integral_indicator₀ (nullMeasurableSet_gridExcursionEvent hX b)]

/-- **Exact unbiasedness of the Adler–Blanchet–Liu estimator**: whenever $S_T(b) > 0$ on a finite
measure space and each $X_j$ ($j \in T$) is $\mu$-almost everywhere measurable,
$\int_\Omega \widehat{w}_T(b)(\omega)\,\mathbb{Q}_T(b)(\mathrm{d}\omega) = w_T(b)$. -/
theorem integral_excursionEstimator_excursionImportanceMeasure {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : Finset ι} {X : ι → Ω → ℝ} (hX : ∀ j ∈ T, AEMeasurable (X j) μ) {b : ℝ}
    (hS : 0 < excursionMarginalSum μ T X b) :
    ∫ ω, excursionEstimator μ T X b ω ∂(excursionImportanceMeasure μ T X b) =
      gridExcursionProb μ T X b := by
  have h := integral_mul_excursionEstimator_excursionImportanceMeasure hX hS
    (f := fun _ ↦ (1 : ℝ)) integrableOn_const
  simpa [gridExcursionProb_apply] using h

/-- **Exact second-moment identity**: unconditionally on $S_T(b)$,
$\int_\Omega \widehat{w}_T(b)(\omega)^2\,\mathbb{Q}_T(b)(\mathrm{d}\omega) =
\int_{E_T(b)} \widehat{w}_T(b)(\omega)\,\mu(\mathrm{d}\omega)$. -/
theorem integral_sq_excursionEstimator_excursionImportanceMeasure {μ : Measure Ω}
    [IsFiniteMeasure μ] {T : Finset ι} {X : ι → Ω → ℝ}
    (hX : ∀ j ∈ T, AEMeasurable (X j) μ) (b : ℝ) :
    ∫ ω, (excursionEstimator μ T X b ω) ^ 2 ∂(excursionImportanceMeasure μ T X b) =
      ∫ ω in gridExcursionEvent T X b, excursionEstimator μ T X b ω ∂μ := by
  rcases eq_or_lt_of_le (excursionMarginalSum_nonneg μ T X b) with hS0 | hSpos
  · simp only [excursionEstimator_of_excursionMarginalSum_eq_zero hS0.symm, zero_pow two_ne_zero,
      integral_zero]
  · simpa [sq] using integral_mul_excursionEstimator_excursionImportanceMeasure hX hSpos
      (integrableOn_excursionEstimator hX b)

/-- Upper bound $\int_{E_T(b)} \widehat{w}_T(b)(\omega)\,\mu(\mathrm{d}\omega) \le
S_T(b)\,w_T(b)$. -/
theorem setIntegral_excursionEstimator_le {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : Finset ι} {X : ι → Ω → ℝ} (hX : ∀ j ∈ T, AEMeasurable (X j) μ) (b : ℝ) :
    ∫ ω in gridExcursionEvent T X b, excursionEstimator μ T X b ω ∂μ ≤
      excursionMarginalSum μ T X b * gridExcursionProb μ T X b := by
  calc ∫ ω in gridExcursionEvent T X b, excursionEstimator μ T X b ω ∂μ
    _ ≤ ∫ _ω in gridExcursionEvent T X b, excursionMarginalSum μ T X b ∂μ :=
        integral_mono (integrableOn_excursionEstimator hX b) integrableOn_const
          (excursionEstimator_le_excursionMarginalSum μ T X b)
    _ = excursionMarginalSum μ T X b * gridExcursionProb μ T X b := by
        rw [setIntegral_const, smul_eq_mul, mul_comm, gridExcursionProb_apply]

/-- Second-moment upper bound
$\int_\Omega \widehat{w}_T(b)(\omega)^2\,\mathbb{Q}_T(b)(\mathrm{d}\omega) \le S_T(b)\,w_T(b)$. -/
theorem integral_sq_excursionEstimator_excursionImportanceMeasure_le {μ : Measure Ω}
    [IsFiniteMeasure μ] {T : Finset ι} {X : ι → Ω → ℝ}
    (hX : ∀ j ∈ T, AEMeasurable (X j) μ) (b : ℝ) :
    ∫ ω, (excursionEstimator μ T X b ω) ^ 2 ∂(excursionImportanceMeasure μ T X b) ≤
      excursionMarginalSum μ T X b * gridExcursionProb μ T X b := by
  rw [integral_sq_excursionEstimator_excursionImportanceMeasure hX b]
  exact setIntegral_excursionEstimator_le hX b

private lemma variance_excursionEstimator_le_marginalSum_mul_sub_sq {μ : Measure Ω}
    [IsFiniteMeasure μ] {T : Finset ι} {X : ι → Ω → ℝ}
    (hX : ∀ j ∈ T, AEMeasurable (X j) μ) {b : ℝ} (hS : 0 < excursionMarginalSum μ T X b) :
    variance (excursionEstimator μ T X b) (excursionImportanceMeasure μ T X b) ≤
      excursionMarginalSum μ T X b * gridExcursionProb μ T X b -
        (gridExcursionProb μ T X b) ^ 2 := by
  have : IsProbabilityMeasure (excursionImportanceMeasure μ T X b) :=
    isProbabilityMeasure_excursionImportanceMeasure hS
  rw [variance_eq_sub (memLp_excursionEstimator_excursionImportanceMeasure hX b),
    integral_excursionEstimator_excursionImportanceMeasure hX hS]
  simpa only [Pi.pow_apply] using sub_le_sub_right
    (integral_sq_excursionEstimator_excursionImportanceMeasure_le hX b) _

/-- **Uniform relative-variance bound**: for any nonempty finite grid $T$,
$\mathrm{Var}_{\mathbb{Q}_T(b)}(\widehat{w}_T(b)) \le (|T|^2 - 1)\,w_T(b)^2$. -/
theorem variance_excursionEstimator_le_card_sq_sub_one_mul {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : Finset ι} (hT : T.Nonempty) {X : ι → Ω → ℝ}
    (hX : ∀ j ∈ T, AEMeasurable (X j) μ) (b : ℝ) :
    variance (excursionEstimator μ T X b) (excursionImportanceMeasure μ T X b) ≤
      ((#T : ℝ) ^ 2 - 1) * (gridExcursionProb μ T X b) ^ 2 := by
  have hcard1 : (1 : ℝ) ≤ #T := by exact_mod_cast hT.card_pos
  rcases eq_or_lt_of_le (excursionMarginalSum_nonneg μ T X b) with hS0 | hSpos
  · have hzero : excursionEstimator μ T X b = 0 :=
      funext (excursionEstimator_of_excursionMarginalSum_eq_zero hS0.symm)
    rw [hzero, variance_zero]
    have hcoeff : (0 : ℝ) ≤ (#T : ℝ) ^ 2 - 1 := by nlinarith
    exact mul_nonneg hcoeff (sq_nonneg _)
  · have hw_nonneg : 0 ≤ gridExcursionProb μ T X b := gridExcursionProb_nonneg μ T X b
    have hS_le : excursionMarginalSum μ T X b ≤ (#T : ℝ) * gridExcursionProb μ T X b :=
      excursionMarginalSum_le_card_mul_gridExcursionProb μ T X b
    have hle := variance_excursionEstimator_le_marginalSum_mul_sub_sq hX hSpos
    have hcard_le_sq : (#T : ℝ) ≤ (#T : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (gridExcursionProb μ T X b)]

/-- Ratio form of the relative-variance bound for any nonempty finite grid $T$:
$\mathrm{Var}_{\mathbb{Q}_T(b)}(\widehat{w}_T(b)) / w_T(b)^2 \le |T|^2 - 1$. -/
theorem variance_excursionEstimator_div_sq_le_card_sq_sub_one {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : Finset ι} (hT : T.Nonempty) {X : ι → Ω → ℝ}
    (hX : ∀ j ∈ T, AEMeasurable (X j) μ) (b : ℝ) :
    variance (excursionEstimator μ T X b) (excursionImportanceMeasure μ T X b) /
        (gridExcursionProb μ T X b) ^ 2 ≤ (#T : ℝ) ^ 2 - 1 := by
  rcases eq_or_lt_of_le (gridExcursionProb_nonneg μ T X b) with hw0 | hwpos
  · have hcard1 : (1 : ℝ) ≤ #T := by exact_mod_cast hT.card_pos
    rw [← hw0, zero_pow two_ne_zero, div_zero]
    nlinarith
  · exact (div_le_iff₀ (sq_pos_of_pos hwpos)).mpr
      (variance_excursionEstimator_le_card_sq_sub_one_mul hT hX b)

/-- Unconditional relative-variance bound
$\mathrm{Var}_{\mathbb{Q}_T(b)}(\widehat{w}_T(b)) / w_T(b)^2 \le |T|^2$. -/
theorem variance_excursionEstimator_div_sq_le_card_sq {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : Finset ι} {X : ι → Ω → ℝ} (hX : ∀ j ∈ T, AEMeasurable (X j) μ) (b : ℝ) :
    variance (excursionEstimator μ T X b) (excursionImportanceMeasure μ T X b) /
        (gridExcursionProb μ T X b) ^ 2 ≤ (#T : ℝ) ^ 2 := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have hzero : excursionEstimator μ (∅ : Finset ι) X b = 0 :=
      funext (excursionEstimator_of_excursionMarginalSum_eq_zero (excursionMarginalSum_empty μ X b))
    simp [hzero]
  · exact (variance_excursionEstimator_div_sq_le_card_sq_sub_one hT hX b).trans (by linarith)

/-- Maximum-marginal variance inequality for any nonempty finite grid $T$:
$\mathrm{Var}_{\mathbb{Q}_T(b)}(\widehat{w}_T(b))\,(\max_{j \in T} p_j(b))^2 \le
S_T(b)^2\,w_T(b)^2$. -/
theorem variance_excursionEstimator_mul_sup'_sq_le {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : Finset ι} (hT : T.Nonempty) {X : ι → Ω → ℝ}
    (hX : ∀ j ∈ T, AEMeasurable (X j) μ) (b : ℝ) :
    variance (excursionEstimator μ T X b) (excursionImportanceMeasure μ T X b) *
        (T.sup' hT (fun j ↦ marginalExcursionProb μ (X j) b)) ^ 2 ≤
      (excursionMarginalSum μ T X b) ^ 2 * (gridExcursionProb μ T X b) ^ 2 := by
  rcases eq_or_lt_of_le (excursionMarginalSum_nonneg μ T X b) with hS0 | hSpos
  · have hzero : excursionEstimator μ T X b = 0 :=
      funext (excursionEstimator_of_excursionMarginalSum_eq_zero hS0.symm)
    rw [hzero, variance_zero, zero_mul]
    positivity
  · have hvar_le :
        variance (excursionEstimator μ T X b) (excursionImportanceMeasure μ T X b) ≤
          (excursionMarginalSum μ T X b) ^ 2 := by
      have h1 := variance_excursionEstimator_le_marginalSum_mul_sub_sq hX hSpos
      have hw_le_S := gridExcursionProb_le_excursionMarginalSum μ T X b
      have hw_nonneg := gridExcursionProb_nonneg μ T X b
      nlinarith [sq_nonneg (gridExcursionProb μ T X b)]
    have hsup_nonneg : 0 ≤ T.sup' hT (fun j ↦ marginalExcursionProb μ (X j) b) := by
      obtain ⟨j₀, hj₀⟩ := hT
      exact (marginalExcursionProb_nonneg μ (X j₀) b).trans
        (le_sup' (fun j ↦ marginalExcursionProb μ (X j) b) hj₀)
    have hsup_le : T.sup' hT (fun j ↦ marginalExcursionProb μ (X j) b) ≤
        gridExcursionProb μ T X b :=
      sup'_le hT _ fun j hj ↦ marginalExcursionProb_le_gridExcursionProb μ X b hj
    have hsup_sq : (T.sup' hT (fun j ↦ marginalExcursionProb μ (X j) b)) ^ 2 ≤
        (gridExcursionProb μ T X b) ^ 2 :=
      pow_le_pow_left₀ hsup_nonneg hsup_le 2
    exact mul_le_mul hvar_le hsup_sq (sq_nonneg _) (sq_nonneg _)

end ExcursionMeasureAndEstimator

end ProbabilityTheory
