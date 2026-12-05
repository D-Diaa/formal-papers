module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Process.Stopping

/-!
# Stopping-Time BMO Processes, Almost-Sure Markovian BSDEs, and Doléans–Dade Measures

Under standard Lean axioms, foundational infrastructure for multidimensional Markovian backward
stochastic
differential equations (BSDEs) in stopping-time $\mathrm{BMO}$ spaces, built on Mathlib's canonical
Frobenius norm on real matrices (`Matrix.Norms.Frobenius`):

1. **Matrix Frobenius identities**: entry-sum and trace formulas on `Matrix (Fin m) (Fin n) ℝ`.
2. **Deterministic and stopping-time $\mathrm{BMO}$ energy**: slice energy functionals,
   deterministic $\mathrm{BMO}$ bounds, and stopping-time conditional-expectation $\mathrm{BMO}$
   spaces `ProbabilityTheory.IsStoppingTimeBMOOn` with pathwise and Bochner integrability guards,
   unconditional deterministic-slice bounds, monotonicity, and uniform-bound criteria.
3. **Almost-sure and bounded continuous Markovian BSDE solutions**: $P^{t, x}$-almost-sure
   pathwise integrability and integral equations `ProbabilityTheory.IsMarkovianBSDESolutionAE` and
   stopping-time $\mathrm{BMO}$ bounded continuous solutions
   `ProbabilityTheory.IsBoundedContinuousMarkovianBSDEAE`.
4. **Doléans–Dade exponentials, tilted measures, clamping, and Steinhaus averaging**: exponential
   density values, tilted measures with absolute continuity and probability-measure criteria,
   negative-time clamping, and backward Steinhaus time-averaging operators.
5. **Nontrivial filtered Gaussian witnesses**: two-step Gaussian probability space and filtration
   on $\mathbb{R} \times \mathbb{R}$ yielding positive non-vacuity and negative non-tautology
   witnesses for stopping-time $\mathrm{BMO}$ and Markovian BSDE solution predicates.

## Main declarations

* `ProbabilityTheory.frobeniusNorm_sq_eq_sum`, `ProbabilityTheory.frobeniusNorm_sq_eq_trace`,
  `ProbabilityTheory.frobeniusInner_eq_sum`: Frobenius norm-squared and trace inner-product
  identities on real matrices.
* `ProbabilityTheory.bmoSliceEnergy`, `ProbabilityTheory.bmoSliceEnergy_nonneg`,
  `ProbabilityTheory.IsBMOProcessOn`: deterministic $\mathrm{BMO}$ slice energy and process class.
* `ProbabilityTheory.measurable_untopD_zero`, `ProbabilityTheory.IsStoppingTimeBMOClause`,
  `ProbabilityTheory.IsStoppingTimeBMOOn`, `ProbabilityTheory.IsStoppingTimeBMOOn.slice_integrable`,
  `ProbabilityTheory.IsStoppingTimeBMOOn.bmoSliceEnergy_le`,
  `ProbabilityTheory.IsStoppingTimeBMOOn.isBMOProcessOn`,
  `ProbabilityTheory.IsStoppingTimeBMOOn.mono_bound`,
  `ProbabilityTheory.isStoppingTimeBMOOn_zero`,
  `ProbabilityTheory.isStoppingTimeBMOOn_of_bounded`: stopping-time conditional-expectation
  $\mathrm{BMO}$ processes and structural criteria.
* `ProbabilityTheory.IsMarkovianBSDESolutionAEClause`,
  `ProbabilityTheory.IsMarkovianBSDESolutionAE`,
  `ProbabilityTheory.IsBoundedContinuousMarkovianBSDEAE`: $P^{t, x}$-almost-sure and bounded
  continuous stopping-time $\mathrm{BMO}$ Markovian BSDE solutions.
* `ProbabilityTheory.doleansDadeExpVal`, `ProbabilityTheory.doleansDadeExpVal_zero`,
  `ProbabilityTheory.IsDoleansDadeMartingale`, `ProbabilityTheory.doleansDadeTiltedMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_doleansDadeTiltedMeasure`,
  `ProbabilityTheory.negTimeClamp`, `ProbabilityTheory.steinhausTimeAverage`: Doléans–Dade
  martingale densities, Girsanov-tilted measures, negative-time clamping, and Steinhaus averaging.
* `ProbabilityTheory.twoStepGaussianMeasure`, `ProbabilityTheory.twoStepGaussianFiltration`,
  `ProbabilityTheory.twoStepSinProcess`, `ProbabilityTheory.exists_isBMOProcessOn`,
  `ProbabilityTheory.not_isBMOProcessOn_const`, `ProbabilityTheory.exists_isStoppingTimeBMOOn`,
  `ProbabilityTheory.not_isStoppingTimeBMOOn_const`,
  `ProbabilityTheory.exists_isBoundedContinuousMarkovianBSDEAE`,
  `ProbabilityTheory.exists_isMarkovianBSDESolutionAE`,
  `ProbabilityTheory.not_isMarkovianBSDESolutionAE_terminal_mismatch`,
  `ProbabilityTheory.not_isBoundedContinuousMarkovianBSDEAE_terminal_mismatch`: nontrivial
  filtered Gaussian witnesses.
* `ProbabilityTheory.isDoleansDadeMartingale_gaussianReal`,
  `ProbabilityTheory.doleansDadeTiltedMeasure_eq_self_of_ae_zero`: standard normal Doléans–Dade
  unit-mean martingale density and almost-sure zero-tilt invariance.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Matrix Matrix.Norms.Frobenius

namespace ProbabilityTheory

/-! ### Matrix Frobenius norm and inner product helpers -/

section FrobeniusHelpers

/-- The squared Frobenius norm of a real $m \times n$ matrix equals the sum of squares of its
entries. -/
theorem frobeniusNorm_sq_eq_sum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp

/-- The Frobenius inner product $\mathrm{tr}(A^{\mathsf{T}} B)$ of two real $m \times n$ matrices
equals the sum of entrywise products $\sum_{i, j} A_{ij} B_{ij}$. -/
theorem frobeniusInner_eq_sum {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (Aᵀ * B).trace = ∑ i : Fin m, ∑ j : Fin n, A i j * B i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- The squared Frobenius norm of a real $m \times n$ matrix equals $\mathrm{tr}(A^{\mathsf{T}} A)$.
-/
theorem frobeniusNorm_sq_eq_trace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [frobeniusNorm_sq_eq_sum, frobeniusInner_eq_sum]; simp_rw [sq]

end FrobeniusHelpers

/-! ### BMO slice energy and deterministic BMO processes -/

section DeterministicBMO

/-- The $\mathrm{BMO}$ slice energy $\mathbb{E}^P[\int_s^{s'} \|Z_u\|^2\,\mathrm{d}u]$ of a
process $Z : \mathbb{R} \to \Omega \to F$ on the deterministic interval $[s, s']$. -/
noncomputable def bmoSliceEnergy {Ω F : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup F]
    (P : Measure Ω) (Z : ℝ → Ω → F) (s s' : ℝ) : ℝ :=
  ∫ ω, (∫ u in s..s', ‖Z u ω‖ ^ 2) ∂P

/-- Definitional unfolding of `ProbabilityTheory.bmoSliceEnergy`. -/
lemma bmoSliceEnergy_def {Ω F : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup F]
    (P : Measure Ω) (Z : ℝ → Ω → F) :
    bmoSliceEnergy P Z = fun s s' ↦ ∫ ω, (∫ u in s..s', ‖Z u ω‖ ^ 2) ∂P := rfl

/-- Pointwise evaluation of `ProbabilityTheory.bmoSliceEnergy` on $[s, s']$. -/
@[simp, grind =] lemma bmoSliceEnergy_apply {Ω F : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup F] (P : Measure Ω) (Z : ℝ → Ω → F) (s s' : ℝ) :
    bmoSliceEnergy P Z s s' = ∫ ω, (∫ u in s..s', ‖Z u ω‖ ^ 2) ∂P := rfl

/-- The $\mathrm{BMO}$ slice energy on $[s, s']$ is nonnegative whenever $s \le s'$. -/
theorem bmoSliceEnergy_nonneg {Ω F : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup F]
    (P : Measure Ω) (Z : ℝ → Ω → F) {s s' : ℝ} (hss' : s ≤ s') :
    0 ≤ bmoSliceEnergy P Z s s' :=
  integral_nonneg fun _ ↦ intervalIntegral.integral_nonneg hss' fun _ _ ↦ sq_nonneg _

/-- A process $Z : \mathbb{R} \to \Omega \to F$ satisfies the deterministic $\mathrm{BMO}$ energy
bound $B \ge 0$ on $[0, T]$ ($0 \le T$) under $P$ if
$\mathbb{E}^P[\int_s^{s'} \|Z_u\|^2\,\mathrm{d}u] \le B^2$ for all $0 \le s \le s' \le T$. -/
def IsBMOProcessOn {Ω F : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup F]
    (P : Measure Ω) (T B : ℝ) (Z : ℝ → Ω → F) : Prop :=
  0 ≤ T ∧ 0 ≤ B ∧ ∀ s ∈ Icc 0 T, ∀ s' ∈ Icc s T, bmoSliceEnergy P Z s s' ≤ B ^ 2

/-- Definitional characterization of `ProbabilityTheory.IsBMOProcessOn`. -/
@[simp, grind =] lemma isBMOProcessOn_iff {Ω F : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup F] {P : Measure Ω} {T B : ℝ} {Z : ℝ → Ω → F} :
    IsBMOProcessOn P T B Z ↔
      0 ≤ T ∧ 0 ≤ B ∧ ∀ s ∈ Icc 0 T, ∀ s' ∈ Icc s T, bmoSliceEnergy P Z s s' ≤ B ^ 2 := Iff.rfl

end DeterministicBMO

/-! ### Stopping-time BMO processes -/

section StoppingTimeBMO

/-- The coercion retraction `WithTop.untopD 0 : WithTop ℝ → ℝ` sending $\top \mapsto 0$ is Borel
measurable. -/
theorem measurable_untopD_zero : Measurable (fun x : WithTop ℝ ↦ x.untopD (0 : ℝ)) := by
  refine measurable_of_Iic fun r ↦ ?_
  by_cases hr : 0 ≤ r
  · have hset : (fun x : WithTop ℝ ↦ x.untopD (0 : ℝ)) ⁻¹' Iic r =
        Iic (r : WithTop ℝ) ∪ {⊤} := by
      ext x; cases x with
      | top => simp [hr]
      | coe a => simp
    rw [hset]; exact measurableSet_Iic.union (measurableSet_singleton ⊤)
  · have hset : (fun x : WithTop ℝ ↦ x.untopD (0 : ℝ)) ⁻¹' Iic r = Iic (r : WithTop ℝ) := by
      ext x; cases x with
      | top => simp [hr]
      | coe a => simp
    rw [hset]; exact measurableSet_Iic

/-- Auxiliary stopping-time conditional-expectation clause for
`ProbabilityTheory.IsStoppingTimeBMOOn`: for every $\mathcal{F}$-stopping time $\tau$ valued in
$[t_0, T]$, the remaining energy
$\omega \mapsto \int_{\tau(\omega)}^T \|Z_u(\omega)\|^2\,\mathrm{d}u$ is $P$-almost surely
interval-integrable, $P$-integrable, and satisfies
$\mathbb{E}^P[\int_\tau^T \|Z_u\|^2\,\mathrm{d}u \mid \mathcal{F}_\tau] \le B^2$ $P$-almost
surely. -/
def IsStoppingTimeBMOClause {Ω F : Type*} {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup F]
    (ℱ : Filtration ℝ mΩ) (P : Measure Ω) (t₀ T B : ℝ) (Z : ℝ → Ω → F) : Prop :=
  ∀ (τ : Ω → ℝ) (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ))),
    (∀ ω, τ ω ∈ Icc t₀ T) →
    (∀ᵐ ω ∂P, IntervalIntegrable (fun u ↦ ‖Z u ω‖ ^ 2) volume (τ ω) T) ∧
    Integrable (fun ω ↦ ∫ u in (τ ω)..T, ‖Z u ω‖ ^ 2) P ∧
    ∀ᵐ ω ∂P, P[fun ω' ↦ ∫ u in (τ ω')..T, ‖Z u ω'‖ ^ 2 | hτ.measurableSpace] ω ≤ B ^ 2

/-- Definitional characterization of `ProbabilityTheory.IsStoppingTimeBMOClause`. -/
@[grind =] lemma isStoppingTimeBMOClause_iff {Ω F : Type*} {mΩ : MeasurableSpace Ω}
    [SeminormedAddCommGroup F] {ℱ : Filtration ℝ mΩ} {P : Measure Ω} {t₀ T B : ℝ}
    {Z : ℝ → Ω → F} :
    IsStoppingTimeBMOClause ℱ P t₀ T B Z ↔
      ∀ (τ : Ω → ℝ) (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ))),
        (∀ ω, τ ω ∈ Icc t₀ T) →
        (∀ᵐ ω ∂P, IntervalIntegrable (fun u ↦ ‖Z u ω‖ ^ 2) volume (τ ω) T) ∧
        Integrable (fun ω ↦ ∫ u in (τ ω)..T, ‖Z u ω‖ ^ 2) P ∧
        ∀ᵐ ω ∂P, P[fun ω' ↦ ∫ u in (τ ω')..T, ‖Z u ω'‖ ^ 2 | hτ.measurableSpace] ω ≤ B ^ 2 :=
  Iff.rfl

/-- A process $Z : \mathbb{R} \to \Omega \to F$ belongs to the stopping-time $\mathrm{BMO}$ space
on $[t_0, T]$ under $(\mathcal{F}, P)$ with bound $B \ge 0$ if $t_0 \le T$, $B \ge 0$, and for
every $[t_0, T]$-valued $\mathcal{F}$-stopping time $\tau$, the remaining energy
$\int_{\tau(\omega)}^T \|Z_u(\omega)\|^2\,\mathrm{d}u$ is $P$-almost surely interval-integrable,
$P$-integrable, and satisfies
$\mathbb{E}^P[\int_\tau^T \|Z_u\|^2\,\mathrm{d}u \mid \mathcal{F}_\tau] \le B^2$ $P$-almost
surely. -/
def IsStoppingTimeBMOOn {Ω F : Type*} {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup F]
    (ℱ : Filtration ℝ mΩ) (P : Measure Ω) (t₀ T B : ℝ) (Z : ℝ → Ω → F) : Prop :=
  t₀ ≤ T ∧ 0 ≤ B ∧ IsStoppingTimeBMOClause ℱ P t₀ T B Z

/-- Definitional characterization of `ProbabilityTheory.IsStoppingTimeBMOOn`. -/
@[simp, grind =] lemma isStoppingTimeBMOOn_iff {Ω F : Type*} {mΩ : MeasurableSpace Ω}
    [SeminormedAddCommGroup F] {ℱ : Filtration ℝ mΩ} {P : Measure Ω} {t₀ T B : ℝ}
    {Z : ℝ → Ω → F} :
    IsStoppingTimeBMOOn ℱ P t₀ T B Z ↔
      t₀ ≤ T ∧ 0 ≤ B ∧ IsStoppingTimeBMOClause ℱ P t₀ T B Z := Iff.rfl

namespace IsStoppingTimeBMOOn

variable {Ω F : Type*} {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup F]
  {ℱ : Filtration ℝ mΩ} {P : Measure Ω} {t₀ T B : ℝ} {Z : ℝ → Ω → F}

/-- Interval ordering $t_0 \le T$ from `ProbabilityTheory.IsStoppingTimeBMOOn`. -/
lemma start_le_end (h : IsStoppingTimeBMOOn ℱ P t₀ T B Z) : t₀ ≤ T := h.1

/-- Nonnegativity of the $\mathrm{BMO}$ bound $B \ge 0$. -/
lemma bound_nonneg (h : IsStoppingTimeBMOOn ℱ P t₀ T B Z) : 0 ≤ B := h.2.1

/-- Stopping-time conditional-expectation clause from `ProbabilityTheory.IsStoppingTimeBMOOn`. -/
lemma stopping_clause (h : IsStoppingTimeBMOOn ℱ P t₀ T B Z) :
    IsStoppingTimeBMOClause ℱ P t₀ T B Z := h.2.2

/-- Remaining-energy integrability and conditional-expectation bound for a $[t_0, T]$-valued
stopping time $\tau$. -/
lemma stopping_bound (h : IsStoppingTimeBMOOn ℱ P t₀ T B Z)
    {τ : Ω → ℝ} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ)))
    (hτ_mem : ∀ ω, τ ω ∈ Icc t₀ T) :
    (∀ᵐ ω ∂P, IntervalIntegrable (fun u ↦ ‖Z u ω‖ ^ 2) volume (τ ω) T) ∧
    Integrable (fun ω ↦ ∫ u in (τ ω)..T, ‖Z u ω‖ ^ 2) P ∧
    ∀ᵐ ω ∂P, P[fun ω' ↦ ∫ u in (τ ω')..T, ‖Z u ω'‖ ^ 2 | hτ.measurableSpace] ω ≤ B ^ 2 :=
  h.2.2 τ hτ hτ_mem

/-- Deterministic-slice pathwise almost-sure interval integrability on $[s, s'] \subseteq [t_0, T]$
deduced unconditionally from `ProbabilityTheory.IsStoppingTimeBMOOn`. -/
theorem ae_intervalIntegrable_slice (h : IsStoppingTimeBMOOn ℱ P t₀ T B Z)
    {s s' : ℝ} (hs : s ∈ Icc t₀ T) (hs' : s' ∈ Icc s T) :
    ∀ᵐ ω ∂P, IntervalIntegrable (fun u ↦ ‖Z u ω‖ ^ 2) volume s s' := by
  have hconst := (h.stopping_clause (fun _ ↦ s) (isStoppingTime_const ℱ s) (fun _ ↦ hs)).1
  filter_upwards [hconst] with ω hω
  exact hω.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hs.2]; exact ⟨hs'.1, hs'.2⟩))

/-- Deterministic-slice Bochner integrability of
$\omega \mapsto \int_s^{s'} \|Z_u(\omega)\|^2\,\mathrm{d}u$ under $P$ for
$t_0 \le s \le s' \le T$. -/
theorem slice_integrable (h : IsStoppingTimeBMOOn ℱ P t₀ T B Z)
    {s s' : ℝ} (hs : s ∈ Icc t₀ T) (hs' : s' ∈ Icc s T) :
    Integrable (fun ω ↦ ∫ u in s..s', ‖Z u ω‖ ^ 2) P := by
  obtain ⟨_, hint_s, _⟩ :=
    h.stopping_clause (fun _ ↦ s) (isStoppingTime_const ℱ s) (fun _ ↦ hs)
  obtain ⟨hae_s', hint_s', _⟩ :=
    h.stopping_clause (fun _ ↦ s') (isStoppingTime_const ℱ s')
      (fun _ ↦ ⟨hs.1.trans hs'.1, hs'.2⟩)
  have hae_ss' := h.ae_intervalIntegrable_slice hs hs'
  refine (hint_s.sub hint_s').congr ?_
  filter_upwards [hae_ss', hae_s'] with ω h1 h2
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  dsimp only [Pi.sub_apply]
  linarith

/-- Deterministic-slice energy bound $\mathbb{E}^P[\int_s^{s'} \|Z_u\|^2\,\mathrm{d}u] \le B^2$
deduced unconditionally from `ProbabilityTheory.IsStoppingTimeBMOOn` under any probability
measure $P$. -/
theorem bmoSliceEnergy_le [IsProbabilityMeasure P] (h : IsStoppingTimeBMOOn ℱ P t₀ T B Z)
    {s s' : ℝ} (hs : s ∈ Icc t₀ T) (hs' : s' ∈ Icc s T) :
    bmoSliceEnergy P Z s s' ≤ B ^ 2 := by
  let hτs := isStoppingTime_const ℱ s
  obtain ⟨_, hint_s, hce_s⟩ := h.stopping_clause (fun _ ↦ s) hτs (fun _ ↦ hs)
  obtain ⟨hae_s', _, _⟩ :=
    h.stopping_clause (fun _ ↦ s') (isStoppingTime_const ℱ s')
      (fun _ ↦ ⟨hs.1.trans hs'.1, hs'.2⟩)
  have hae_ss' := h.ae_intervalIntegrable_slice hs hs'
  have hint_ss' := h.slice_integrable hs hs'
  have hle_T : (∫ ω, (∫ u in s..s', ‖Z u ω‖ ^ 2) ∂P) ≤ ∫ ω, (∫ u in s..T, ‖Z u ω‖ ^ 2) ∂P := by
    refine integral_mono_ae hint_ss' hint_s ?_
    filter_upwards [hae_ss', hae_s'] with ω h1 h2
    have hnn : 0 ≤ ∫ u in s'..T, ‖Z u ω‖ ^ 2 :=
      intervalIntegral.integral_nonneg hs'.2 fun _ _ ↦ sq_nonneg _
    linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hce_int : (∫ ω, (∫ u in s..T, ‖Z u ω‖ ^ 2) ∂P) ≤ B ^ 2 := by
    rw [← integral_condExp hτs.measurableSpace_le]
    have hmono := integral_mono_ae integrable_condExp (integrable_const (B ^ 2)) hce_s
    simpa [MeasureTheory.integral_const, probReal_univ] using hmono
  exact hle_T.trans hce_int

/-- Every process in `ProbabilityTheory.IsStoppingTimeBMOOn` on $[0, T]$ under a probability
measure $P$ satisfies `ProbabilityTheory.IsBMOProcessOn`. -/
theorem isBMOProcessOn [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ mΩ} {T B : ℝ} {Z : ℝ → Ω → F}
    (h : IsStoppingTimeBMOOn ℱ P 0 T B Z) : IsBMOProcessOn P T B Z :=
  ⟨h.start_le_end, h.bound_nonneg, fun _ hs _ hs' ↦ h.bmoSliceEnergy_le hs hs'⟩

/-- Monotonicity of `ProbabilityTheory.IsStoppingTimeBMOOn` in the $\mathrm{BMO}$ bound $B$. -/
theorem mono_bound (h : IsStoppingTimeBMOOn ℱ P t₀ T B Z) {B' : ℝ} (hBB' : B ≤ B') :
    IsStoppingTimeBMOOn ℱ P t₀ T B' Z := by
  refine ⟨h.start_le_end, h.bound_nonneg.trans hBB', fun τ hτ hτ_mem ↦ ?_⟩
  obtain ⟨hae, hint, hce⟩ := h.stopping_bound hτ hτ_mem
  have hsq : B ^ 2 ≤ B' ^ 2 := pow_le_pow_left₀ h.bound_nonneg hBB' 2
  exact ⟨hae, hint, hce.mono fun _ hω ↦ hω.trans hsq⟩

end IsStoppingTimeBMOOn

/-- The identically zero process belongs to `ProbabilityTheory.IsStoppingTimeBMOOn` on $[t_0, T]$
($t_0 \le T$) with any nonnegative bound $B \ge 0$ under every measure $P$. -/
theorem isStoppingTimeBMOOn_zero {Ω F : Type*} {mΩ : MeasurableSpace Ω}
    [SeminormedAddCommGroup F] (ℱ : Filtration ℝ mΩ) (P : Measure Ω)
    {t₀ T B : ℝ} (ht₀ : t₀ ≤ T) (hB : 0 ≤ B) :
    IsStoppingTimeBMOOn ℱ P t₀ T B (fun _ _ ↦ (0 : F)) := by
  refine ⟨ht₀, hB, fun _ _ _ ↦ ?_⟩
  simp only [norm_zero, zero_pow two_ne_zero, intervalIntegral.integral_zero]
  exact ⟨.of_forall fun _ ↦ intervalIntegrable_const, integrable_zero _ _ _,
    .of_forall fun _ ↦ by rw [← Pi.zero_def, condExp_zero]; exact sq_nonneg B⟩

/-- Any uniformly bounded process $Z$ ($\|Z_u(\omega)\| \le M$ on $[t_0, T]$) with $P$-a.s.
square-integrability on $[t_0, T]$ and measurable stopping-time slice integrals belongs to
`ProbabilityTheory.IsStoppingTimeBMOOn` with bound $M \sqrt{T - t_0}$. -/
theorem isStoppingTimeBMOOn_of_bounded {Ω F : Type*} {mΩ : MeasurableSpace Ω}
    [SeminormedAddCommGroup F] (ℱ : Filtration ℝ mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    {t₀ T M : ℝ} {Z : ℝ → Ω → F} (ht₀ : t₀ ≤ T) (hM : 0 ≤ M)
    (hbdd : ∀ u ∈ Icc t₀ T, ∀ ω, ‖Z u ω‖ ≤ M)
    (hint : ∀ᵐ ω ∂P, IntervalIntegrable (fun s ↦ ‖Z s ω‖ ^ 2) volume t₀ T)
    (hmeas : ∀ (τ : Ω → ℝ), IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ)) →
      (∀ ω, τ ω ∈ Icc t₀ T) → AEStronglyMeasurable (fun ω ↦ ∫ u in (τ ω)..T, ‖Z u ω‖ ^ 2) P) :
    IsStoppingTimeBMOOn ℱ P t₀ T (M * Real.sqrt (T - t₀)) Z := by
  have hB_nn : 0 ≤ M * Real.sqrt (T - t₀) := mul_nonneg hM (Real.sqrt_nonneg _)
  refine ⟨ht₀, hB_nn, fun τ hτ hτ_mem ↦ ?_⟩
  have hint_τ : ∀ᵐ ω ∂P, IntervalIntegrable (fun s ↦ ‖Z s ω‖ ^ 2) volume (τ ω) T := by
    filter_upwards [hint] with ω hω
    exact hω.mono_set (uIcc_subset_uIcc_iff_le.mpr
      ⟨min_le_min (hτ_mem ω).1 le_rfl,
        (max_le (hτ_mem ω).2 le_rfl).trans (le_max_right _ _)⟩)
  have hpt : ∀ᵐ ω ∂P, (∫ u in (τ ω)..T, ‖Z u ω‖ ^ 2) ≤ (M * Real.sqrt (T - t₀)) ^ 2 := by
    filter_upwards [hint_τ] with ω hω
    have h1 : (∫ u in (τ ω)..T, ‖Z u ω‖ ^ 2) ≤ ∫ _ in (τ ω)..T, M ^ 2 :=
      intervalIntegral.integral_mono_on (hτ_mem ω).2 hω intervalIntegrable_const fun u hu ↦
        pow_le_pow_left₀ (norm_nonneg _) (hbdd u ⟨(hτ_mem ω).1.trans hu.1, hu.2⟩ ω) 2
    have h2 : (∫ _ in (τ ω)..T, M ^ 2) ≤ (M * Real.sqrt (T - t₀)) ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_pow, Real.sq_sqrt (sub_nonneg.mpr ht₀),
        mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [(hτ_mem ω).1]) (sq_nonneg M)
    exact h1.trans h2
  have hint_P : Integrable (fun ω ↦ ∫ u in (τ ω)..T, ‖Z u ω‖ ^ 2) P := by
    refine Integrable.mono' (integrable_const ((M * Real.sqrt (T - t₀)) ^ 2))
      (hmeas τ hτ hτ_mem) ?_
    filter_upwards [hpt] with ω hω
    have hnn : 0 ≤ ∫ u in (τ ω)..T, ‖Z u ω‖ ^ 2 :=
      intervalIntegral.integral_nonneg (hτ_mem ω).2 fun _ _ ↦ sq_nonneg _
    rwa [Real.norm_of_nonneg hnn]
  exact ⟨hint_τ, hint_P, condExp_le_nonneg_const (sq_nonneg _) hpt⟩

end StoppingTimeBMO

/-! ### Almost-sure and bounded continuous Markovian BSDE solutions -/

section AlmostSureMarkovianBSDE

/-- Auxiliary $P^{t, x}$-almost-sure integrability and backward stochastic differential equation
identity clause for `ProbabilityTheory.IsMarkovianBSDESolutionAE`, using Mathlib's canonical
Frobenius norm on `Matrix (Fin N) (Fin d) ℝ`. -/
def IsMarkovianBSDESolutionAEClause {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}
    (P : ℝ → EuclideanSpace ℝ (Fin d) → Measure Ω)
    (X : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (I : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ →
      (ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin N) (Fin d) ℝ) → Ω → EuclideanSpace ℝ (Fin N))
    (T : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N) →
      Matrix (Fin N) (Fin d) ℝ → EuclideanSpace ℝ (Fin N))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
    (w : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin N) (Fin d) ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
    (∀ᵐ ω ∂(P t x), ContinuousOn (fun u ↦ v u (X t x u ω)) (Icc t T)) ∧
    (∀ᵐ ω ∂(P t x), IntervalIntegrable (fun u ↦ ‖w u (X t x u ω)‖ ^ 2) volume t T) ∧
    (∀ᵐ ω ∂(P t x), IntervalIntegrable
      (fun u ↦ f u (X t x u ω) (v u (X t x u ω)) (w u (X t x u ω))) volume t T) ∧
    ∀ t' ∈ Icc t T, ∀ᵐ ω ∂(P t x),
      v t' (X t x t' ω) = g (X t x T ω) +
        (∫ u in t'..T, f u (X t x u ω) (v u (X t x u ω)) (w u (X t x u ω))) - I t x t' T w ω

/-- A pair $(v, w)$ is a $P^{t, x}$-almost-sure Markovian BSDE solution on
$[0, T] \times \mathbb{R}^d$ with values in $\mathbb{R}^N$ and integrands in
$\mathbb{R}^{N \times d}$ for generator $f$ and terminal condition $g$ if $0 \le T$ and for every
$(t, x) \in [0, T] \times \mathbb{R}^d$, under $P^{t, x}$:
1. $u \mapsto v(u, X^{t, x}_u)$ has almost surely continuous paths on $[t, T]$;
2. $u \mapsto \|w(u, X^{t, x}_u)\|_F^2$ is almost surely interval-integrable on $[t, T]$;
3. $u \mapsto f(u, X^{t, x}_u, v(u, X^{t, x}_u), w(u, X^{t, x}_u))$ is almost surely
   interval-integrable on $[t, T]$;
4. for every $t' \in [t, T]$,
   $v(t', X^{t, x}_{t'}) = g(X^{t, x}_T) + \int_{t'}^T f(u, X^{t, x}_u, v(u, X^{t, x}_u),
   w(u, X^{t, x}_u))\,\mathrm{d}u - I^{t, x}_{t', T}(w)$ holds $P^{t, x}$-almost surely. -/
def IsMarkovianBSDESolutionAE {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}
    (P : ℝ → EuclideanSpace ℝ (Fin d) → Measure Ω)
    (X : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (I : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ →
      (ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin N) (Fin d) ℝ) → Ω → EuclideanSpace ℝ (Fin N))
    (T : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N) →
      Matrix (Fin N) (Fin d) ℝ → EuclideanSpace ℝ (Fin N))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
    (w : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin N) (Fin d) ℝ) : Prop :=
  0 ≤ T ∧ IsMarkovianBSDESolutionAEClause P X I T f g v w

section SolutionAEAPI

variable {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}
  {P : ℝ → EuclideanSpace ℝ (Fin d) → Measure Ω}
  {X : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Ω → EuclideanSpace ℝ (Fin d)}
  {I : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ →
    (ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin N) (Fin d) ℝ) → Ω → EuclideanSpace ℝ (Fin N)}
  {T : ℝ}
  {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N) →
    Matrix (Fin N) (Fin d) ℝ → EuclideanSpace ℝ (Fin N)}
  {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
  {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
  {w : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin N) (Fin d) ℝ}

/-- Definitional characterization of `ProbabilityTheory.IsMarkovianBSDESolutionAEClause`. -/
@[grind =] lemma isMarkovianBSDESolutionAEClause_iff :
    IsMarkovianBSDESolutionAEClause P X I T f g v w ↔
      ∀ t ∈ Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
        (∀ᵐ ω ∂(P t x), ContinuousOn (fun u ↦ v u (X t x u ω)) (Icc t T)) ∧
        (∀ᵐ ω ∂(P t x), IntervalIntegrable (fun u ↦ ‖w u (X t x u ω)‖ ^ 2) volume t T) ∧
        (∀ᵐ ω ∂(P t x), IntervalIntegrable
          (fun u ↦ f u (X t x u ω) (v u (X t x u ω)) (w u (X t x u ω))) volume t T) ∧
        ∀ t' ∈ Icc t T, ∀ᵐ ω ∂(P t x),
          v t' (X t x t' ω) = g (X t x T ω) +
            (∫ u in t'..T, f u (X t x u ω) (v u (X t x u ω)) (w u (X t x u ω))) -
            I t x t' T w ω := Iff.rfl

/-- Definitional characterization of `ProbabilityTheory.IsMarkovianBSDESolutionAE`. -/
@[simp, grind =] lemma isMarkovianBSDESolutionAE_iff :
    IsMarkovianBSDESolutionAE P X I T f g v w ↔
      0 ≤ T ∧ IsMarkovianBSDESolutionAEClause P X I T f g v w := Iff.rfl

namespace IsMarkovianBSDESolutionAE

/-- Nonnegativity of the horizon $T \ge 0$. -/
lemma horizon_nonneg (h : IsMarkovianBSDESolutionAE P X I T f g v w) : 0 ≤ T := h.1

/-- Pathwise integrability and integral-equation clause of an a.s. Markovian BSDE solution. -/
lemma ae_clause (h : IsMarkovianBSDESolutionAE P X I T f g v w) :
    IsMarkovianBSDESolutionAEClause P X I T f g v w := h.2

/-- $P^{t, x}$-a.s. path continuity of $u \mapsto v(u, X^{t, x}_u)$ on $[t, T]$. -/
lemma ae_continuousOn (h : IsMarkovianBSDESolutionAE P X I T f g v w)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂(P t x), ContinuousOn (fun u ↦ v u (X t x u ω)) (Icc t T) := (h.2 t ht x).1

/-- $P^{t, x}$-a.s. square-integrability of $u \mapsto w(u, X^{t, x}_u)$ on $[t, T]$. -/
lemma ae_intervalIntegrable_w (h : IsMarkovianBSDESolutionAE P X I T f g v w)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂(P t x), IntervalIntegrable (fun u ↦ ‖w u (X t x u ω)‖ ^ 2) volume t T :=
  (h.2 t ht x).2.1

/-- $P^{t, x}$-a.s. interval-integrability of the generator along $(X^{t, x}, v, w)$ on $[t, T]$.
-/
lemma ae_intervalIntegrable_f (h : IsMarkovianBSDESolutionAE P X I T f g v w)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂(P t x), IntervalIntegrable
      (fun u ↦ f u (X t x u ω) (v u (X t x u ω)) (w u (X t x u ω))) volume t T :=
  (h.2 t ht x).2.2.1

/-- $P^{t, x}$-a.s. backward stochastic integral equation at $t' \in [t, T]$. -/
lemma bsde_eq_ae (h : IsMarkovianBSDESolutionAE P X I T f g v w)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : EuclideanSpace ℝ (Fin d)) {t' : ℝ} (ht' : t' ∈ Icc t T) :
    ∀ᵐ ω ∂(P t x),
      v t' (X t x t' ω) = g (X t x T ω) +
        (∫ u in t'..T, f u (X t x u ω) (v u (X t x u ω)) (w u (X t x u ω))) - I t x t' T w ω :=
  (h.2 t ht x).2.2.2 t' ht'

end IsMarkovianBSDESolutionAE

end SolutionAEAPI

/-- A pair $(v, w)$ is a bounded continuous stopping-time $\mathrm{BMO}$ Markovian BSDE solution
on $[0, T]$ under $(\mathcal{F}, P, X, I)$ with bounds $(B_v, B_w)$ if $v$ is jointly continuous,
each entry of $w$ is Borel measurable, $\|v(t, x)\| \le B_v$ on $[0, T]$, the matrix-valued
process $w(\cdot, X^{t, x}_\cdot)$ belongs to `ProbabilityTheory.IsStoppingTimeBMOOn` on $[t, T]$
under $(\mathcal{F}, P^{t, x})$ with bound $B_w$ in the Frobenius norm, and $(v, w)$ satisfies
`ProbabilityTheory.IsMarkovianBSDESolutionAE`. -/
def IsBoundedContinuousMarkovianBSDEAE {Ω : Type*} {mΩ : MeasurableSpace Ω} {d N : ℕ}
    (ℱ : Filtration ℝ mΩ)
    (P : ℝ → EuclideanSpace ℝ (Fin d) → Measure Ω)
    (X : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (I : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ →
      (ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin N) (Fin d) ℝ) → Ω → EuclideanSpace ℝ (Fin N))
    (T B_v B_w : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N) →
      Matrix (Fin N) (Fin d) ℝ → EuclideanSpace ℝ (Fin N))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
    (w : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin N) (Fin d) ℝ) : Prop :=
  Continuous (Function.uncurry v) ∧
    (∀ i j, Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ w q.1 q.2 i j)) ∧
    0 ≤ B_v ∧ (∀ t ∈ Icc 0 T, ∀ x, ‖v t x‖ ≤ B_v) ∧
    (∀ t ∈ Icc 0 T, ∀ x,
      IsStoppingTimeBMOOn ℱ (P t x) t T B_w (fun u ω ↦ w u (X t x u ω))) ∧
    IsMarkovianBSDESolutionAE P X I T f g v w

section BoundedContinuousAPI

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d N : ℕ}
  {ℱ : Filtration ℝ mΩ}
  {P : ℝ → EuclideanSpace ℝ (Fin d) → Measure Ω}
  {X : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Ω → EuclideanSpace ℝ (Fin d)}
  {I : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ →
    (ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin N) (Fin d) ℝ) → Ω → EuclideanSpace ℝ (Fin N)}
  {T B_v B_w : ℝ}
  {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N) →
    Matrix (Fin N) (Fin d) ℝ → EuclideanSpace ℝ (Fin N)}
  {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
  {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
  {w : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin N) (Fin d) ℝ}

/-- Definitional characterization of `ProbabilityTheory.IsBoundedContinuousMarkovianBSDEAE`. -/
@[simp, grind =] lemma isBoundedContinuousMarkovianBSDEAE_iff :
    IsBoundedContinuousMarkovianBSDEAE ℱ P X I T B_v B_w f g v w ↔
      Continuous (Function.uncurry v) ∧
        (∀ i j, Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ w q.1 q.2 i j)) ∧
        0 ≤ B_v ∧ (∀ t ∈ Icc 0 T, ∀ x, ‖v t x‖ ≤ B_v) ∧
        (∀ t ∈ Icc 0 T, ∀ x,
          IsStoppingTimeBMOOn ℱ (P t x) t T B_w (fun u ω ↦ w u (X t x u ω))) ∧
        IsMarkovianBSDESolutionAE P X I T f g v w := Iff.rfl

namespace IsBoundedContinuousMarkovianBSDEAE

/-- Joint continuity of the value function $v$. -/
lemma continuous_v (h : IsBoundedContinuousMarkovianBSDEAE ℱ P X I T B_v B_w f g v w) :
    Continuous (Function.uncurry v) := h.1

/-- Entrywise joint Borel measurability of the integrand $w$. -/
lemma measurable_w (h : IsBoundedContinuousMarkovianBSDEAE ℱ P X I T B_v B_w f g v w)
    (i : Fin N) (j : Fin d) :
    Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ w q.1 q.2 i j) := h.2.1 i j

/-- Nonnegativity of the value bound $B_v \ge 0$. -/
lemma valBound_nonneg (h : IsBoundedContinuousMarkovianBSDEAE ℱ P X I T B_v B_w f g v w) :
    0 ≤ B_v := h.2.2.1

/-- Uniform value bound $\|v(t, x)\| \le B_v$ on $[0, T] \times \mathbb{R}^d$. -/
lemma norm_v_le (h : IsBoundedContinuousMarkovianBSDEAE ℱ P X I T B_v B_w f g v w)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : EuclideanSpace ℝ (Fin d)) :
    ‖v t x‖ ≤ B_v := h.2.2.2.1 t ht x

/-- Stopping-time $\mathrm{BMO}$ bound $B_w$ for $w(\cdot, X^{t, x})$ on $[t, T]$. -/
lemma bmo_w (h : IsBoundedContinuousMarkovianBSDEAE ℱ P X I T B_v B_w f g v w)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : EuclideanSpace ℝ (Fin d)) :
    IsStoppingTimeBMOOn ℱ (P t x) t T B_w (fun u ω ↦ w u (X t x u ω)) :=
  h.2.2.2.2.1 t ht x

/-- Underlying $P^{t, x}$-almost-sure Markovian BSDE solution property. -/
lemma solution_ae (h : IsBoundedContinuousMarkovianBSDEAE ℱ P X I T B_v B_w f g v w) :
    IsMarkovianBSDESolutionAE P X I T f g v w := h.2.2.2.2.2

end IsBoundedContinuousMarkovianBSDEAE

end BoundedContinuousAPI

end AlmostSureMarkovianBSDE

/-! ### Doléans–Dade exponential, tilted measure, clamping, and Steinhaus averaging -/

section DoleansDadeAndAveraging

/-- Pointwise Doléans–Dade stochastic exponential value $\exp(m - \frac{1}{2} q)$. -/
noncomputable def doleansDadeExpVal (m q : ℝ) : ℝ := Real.exp (m - (1 / 2 : ℝ) * q)

/-- Definitional unfolding of `ProbabilityTheory.doleansDadeExpVal`. -/
lemma doleansDadeExpVal_def :
    doleansDadeExpVal = fun m q ↦ Real.exp (m - (1 / 2 : ℝ) * q) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.doleansDadeExpVal`. -/
@[simp, grind =] lemma doleansDadeExpVal_apply (m q : ℝ) :
    doleansDadeExpVal m q = Real.exp (m - (1 / 2 : ℝ) * q) := rfl

/-- The Doléans–Dade exponential value $\exp(m - \frac{1}{2} q)$ is strictly positive. -/
theorem doleansDadeExpVal_pos (m q : ℝ) : 0 < doleansDadeExpVal m q := Real.exp_pos _

/-- Evaluating `ProbabilityTheory.doleansDadeExpVal` at $(0, 0)$ yields $1$. -/
theorem doleansDadeExpVal_zero : doleansDadeExpVal 0 0 = 1 := by simp [doleansDadeExpVal_apply]

/-- A pair $(M, Q)$ satisfies the Doléans–Dade martingale normalization under $P$ if
$\omega \mapsto \exp(M(\omega) - \frac{1}{2} Q(\omega))$ is $P$-integrable with expectation $1$. -/
def IsDoleansDadeMartingale {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (M Q : Ω → ℝ) : Prop :=
  Integrable (fun ω ↦ doleansDadeExpVal (M ω) (Q ω)) P ∧
    (∫ ω, doleansDadeExpVal (M ω) (Q ω) ∂P) = 1

/-- Definitional characterization of `ProbabilityTheory.IsDoleansDadeMartingale`. -/
@[simp, grind =] lemma isDoleansDadeMartingale_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M Q : Ω → ℝ} :
    IsDoleansDadeMartingale P M Q ↔
      Integrable (fun ω ↦ doleansDadeExpVal (M ω) (Q ω)) P ∧
        (∫ ω, doleansDadeExpVal (M ω) (Q ω) ∂P) = 1 := Iff.rfl

/-- The identically zero pair $(0, 0)$ satisfies `ProbabilityTheory.IsDoleansDadeMartingale` under
any probability measure $P$. -/
theorem isDoleansDadeMartingale_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    IsDoleansDadeMartingale P (fun _ ↦ 0) (fun _ ↦ 0) :=
  ⟨by simp, by simp [MeasureTheory.integral_const, probReal_univ]⟩

/-- For a standard normal random variable $G \sim \mathcal{N}(0, 1)$ and $\theta \in \mathbb{R}$,
$\mathcal{E}(\theta G, \theta^2) = \exp(\theta G - \frac{1}{2}\theta^2)$ is a unit-mean
Doléans–Dade martingale density under `gaussianReal 0 1`. -/
theorem isDoleansDadeMartingale_gaussianReal (θ : ℝ) :
    IsDoleansDadeMartingale (gaussianReal 0 1) (fun x ↦ θ * x) (fun _ ↦ θ ^ 2) := by
  have hfn : (fun x : ℝ ↦ doleansDadeExpVal (θ * x) (θ ^ 2)) =
      fun x ↦ Real.exp (-(1 / 2 : ℝ) * θ ^ 2) * Real.exp (θ * x) := by
    ext x
    rw [doleansDadeExpVal_apply, ← Real.exp_add]
    ring_nf
  rw [isDoleansDadeMartingale_iff, hfn]
  refine ⟨(integrable_exp_mul_gaussianReal θ).const_mul _, ?_⟩
  rw [integral_const_mul]
  have hmgf : (∫ x, Real.exp (θ * x) ∂(gaussianReal 0 1)) = Real.exp ((1 / 2 : ℝ) * θ ^ 2) := by
    have h := congr_fun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) θ
    simpa [mgf, div_eq_inv_mul] using h
  rw [hmgf, ← Real.exp_add]
  ring_nf
  exact Real.exp_zero

/-- Measure tilted by a real-valued density $D : \Omega \to \mathbb{R}$ via
`Measure.withDensity (fun ω ↦ ENNReal.ofReal (D ω))`. -/
noncomputable def doleansDadeTiltedMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D : Ω → ℝ) : Measure Ω :=
  P.withDensity (fun ω ↦ ENNReal.ofReal (D ω))

/-- Definitional unfolding of `ProbabilityTheory.doleansDadeTiltedMeasure`. -/
lemma doleansDadeTiltedMeasure_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D : Ω → ℝ) :
    doleansDadeTiltedMeasure P D = P.withDensity (fun ω ↦ ENNReal.ofReal (D ω)) := rfl

/-- Any Doléans–Dade tilted measure is absolutely continuous with respect to the base measure $P$.
-/
theorem doleansDadeTiltedMeasure_absolutelyContinuous {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D : Ω → ℝ) : doleansDadeTiltedMeasure P D ≪ P :=
  withDensity_absolutelyContinuous P _

/-- Tilting by the constant-$1$ density leaves the base measure $P$ unchanged. -/
@[simp] theorem doleansDadeTiltedMeasure_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    doleansDadeTiltedMeasure P (fun _ ↦ 1) = P := by simp [doleansDadeTiltedMeasure_def]

/-- Tilting by $\mathcal{E}(M, Q)$ leaves $P$ unchanged whenever $M = 0$ and $Q = 0$ $P$-almost
surely. -/
theorem doleansDadeTiltedMeasure_eq_self_of_ae_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M Q : Ω → ℝ} (hM : M =ᵐ[P] 0) (hQ : Q =ᵐ[P] 0) :
    doleansDadeTiltedMeasure P (fun ω ↦ doleansDadeExpVal (M ω) (Q ω)) = P := by
  rw [doleansDadeTiltedMeasure_def]
  have hae : (fun ω ↦ ENNReal.ofReal (doleansDadeExpVal (M ω) (Q ω))) =ᵐ[P] fun _ ↦ 1 := by
    filter_upwards [hM, hQ] with ω hMω hQω
    simp [hMω, hQω, doleansDadeExpVal_apply]
  rw [withDensity_congr_ae hae]
  exact withDensity_one

/-- When $(M, Q)$ satisfies `ProbabilityTheory.IsDoleansDadeMartingale` under $P$, tilting $P$ by
$\omega \mapsto \exp(M(\omega) - \frac{1}{2} Q(\omega))$ yields a probability measure. -/
theorem isProbabilityMeasure_doleansDadeTiltedMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M Q : Ω → ℝ} (h : IsDoleansDadeMartingale P M Q) :
    IsProbabilityMeasure (doleansDadeTiltedMeasure P (fun ω ↦ doleansDadeExpVal (M ω) (Q ω))) := by
  refine ⟨?_⟩
  rw [doleansDadeTiltedMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.1 (.of_forall fun ω ↦ (doleansDadeExpVal_pos _ _).le),
    h.2, ENNReal.ofReal_one]

/-- Clamp a time-indexed function $f : \mathbb{R} \to \alpha \to \beta$ at negative times by
evaluating at $\max(0, t)$. -/
def negTimeClamp {α β : Type*} (f : ℝ → α → β) (t : ℝ) (x : α) : β := f (max 0 t) x

/-- Definitional unfolding of `ProbabilityTheory.negTimeClamp`. -/
lemma negTimeClamp_def {α β : Type*} (f : ℝ → α → β) :
    negTimeClamp f = fun t x ↦ f (max 0 t) x := rfl

/-- Pointwise evaluation of `ProbabilityTheory.negTimeClamp`. -/
@[simp, grind =] lemma negTimeClamp_apply {α β : Type*} (f : ℝ → α → β) (t : ℝ) (x : α) :
    negTimeClamp f t x = f (max 0 t) x := rfl

/-- For nonnegative time $t \ge 0$, `ProbabilityTheory.negTimeClamp` agrees with the original
function. -/
theorem negTimeClamp_of_nonneg {α β : Type*} (f : ℝ → α → β) {t : ℝ} (ht : 0 ≤ t) (x : α) :
    negTimeClamp f t x = f t x := by rw [negTimeClamp_apply, max_eq_right ht]

/-- Backward Steinhaus time-averaging operator
$(S_l v)(t, x) = l \int_t^{t + l^{-1}} \mathbb{E}^{P^{t, x}}[v(u, X^{t, x}_u)]\,\mathrm{d}u$. -/
noncomputable def steinhausTimeAverage {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ℝ → EuclideanSpace ℝ (Fin d) → Measure Ω)
    (X : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (l : ℝ) (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin N) :=
  l • ∫ u in t..(t + l⁻¹), ∫ ω, v u (X t x u ω) ∂(P t x)

/-- Definitional unfolding of `ProbabilityTheory.steinhausTimeAverage`. -/
lemma steinhausTimeAverage_def {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ℝ → EuclideanSpace ℝ (Fin d) → Measure Ω)
    (X : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (l : ℝ) (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)) :
    steinhausTimeAverage P X l v =
      fun t x ↦ l • ∫ u in t..(t + l⁻¹), ∫ ω, v u (X t x u ω) ∂(P t x) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.steinhausTimeAverage`. -/
@[simp, grind =] lemma steinhausTimeAverage_apply {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ℝ → EuclideanSpace ℝ (Fin d) → Measure Ω)
    (X : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (l : ℝ) (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    steinhausTimeAverage P X l v t x =
      l • ∫ u in t..(t + l⁻¹), ∫ ω, v u (X t x u ω) ∂(P t x) := rfl

end DoleansDadeAndAveraging

/-! ### Nontrivial Gaussian probability-space witnesses -/

section GaussianWitnesses

/-- Standard two-dimensional product Gaussian measure $\mathcal{N}(0, 1) \otimes \mathcal{N}(0, 1)$
on $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def twoStepGaussianMeasure : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).prod (gaussianReal 0 1)

/-- Definitional unfolding of `ProbabilityTheory.twoStepGaussianMeasure`. -/
lemma twoStepGaussianMeasure_def :
    twoStepGaussianMeasure = (gaussianReal 0 1).prod (gaussianReal 0 1) := rfl

/-- `ProbabilityTheory.twoStepGaussianMeasure` is a probability measure on
$\mathbb{R} \times \mathbb{R}$. -/
theorem isProbabilityMeasure_twoStepGaussianMeasure :
    IsProbabilityMeasure twoStepGaussianMeasure :=
  Measure.prod.instIsProbabilityMeasure (gaussianReal 0 1) (gaussianReal 0 1)

/-- Piecewise two-step filtration on $\mathbb{R} \times \mathbb{R}$ equal to $\bot$ for $t < 0$,
$\sigma(\pi_1)$ for $0 \le t < 1$, and the full product Borel $\sigma$-algebra for $1 \le t$. -/
noncomputable def twoStepGaussianFiltration :
    Filtration ℝ (inferInstance : MeasurableSpace (ℝ × ℝ)) where
  seq t :=
    if t < 0 then ⊥
    else if t < 1 then MeasurableSpace.comap Prod.fst inferInstance
    else inferInstance
  mono' s t hst := by
    change (if s < 0 then ⊥
      else if s < 1 then MeasurableSpace.comap Prod.fst inferInstance else inferInstance) ≤
      (if t < 0 then ⊥
        else if t < 1 then MeasurableSpace.comap Prod.fst inferInstance else inferInstance)
    split_ifs with hs0 ht0 ht1 hs1 ht1'
    · exact le_rfl
    · exact bot_le
    · exact bot_le
    · linarith
    · exact le_rfl
    · exact measurable_fst.comap_le
    · linarith
    · linarith
    · exact le_rfl
  le' _ := by
    split_ifs
    · exact bot_le
    · exact measurable_fst.comap_le
    · exact le_rfl

/-- Definitional unfolding of the $\sigma$-algebra sequence of
`ProbabilityTheory.twoStepGaussianFiltration`. -/
lemma twoStepGaussianFiltration_def :
    twoStepGaussianFiltration.seq = fun t : ℝ ↦
      if t < 0 then ⊥
      else if t < 1 then MeasurableSpace.comap Prod.fst inferInstance
      else inferInstance := rfl

/-- Pointwise evaluation of `ProbabilityTheory.twoStepGaussianFiltration` at time $t$. -/
@[simp, grind =] lemma twoStepGaussianFiltration_apply (t : ℝ) :
    twoStepGaussianFiltration t =
      if t < 0 then ⊥
      else if t < 1 then MeasurableSpace.comap Prod.fst inferInstance
      else inferInstance := rfl

/-- Time-homogeneous bounded process $(t, (\omega_1, \omega_2)) \mapsto \sin(\omega_1)$ on
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable def twoStepSinProcess (_ : ℝ) (ω : ℝ × ℝ) : ℝ := Real.sin ω.1

/-- Definitional unfolding of `ProbabilityTheory.twoStepSinProcess`. -/
lemma twoStepSinProcess_def : twoStepSinProcess = fun _ ω ↦ Real.sin ω.1 := rfl

/-- Pointwise evaluation of `ProbabilityTheory.twoStepSinProcess`. -/
@[simp, grind =] lemma twoStepSinProcess_apply (t : ℝ) (ω : ℝ × ℝ) :
    twoStepSinProcess t ω = Real.sin ω.1 := rfl

/-- Positive non-vacuity witness for `ProbabilityTheory.IsStoppingTimeBMOOn` on the nontrivial
filtered Gaussian space $(\mathbb{R} \times \mathbb{R}, \mathcal{F}, P)$. -/
theorem exists_isStoppingTimeBMOOn :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (ℱ : Filtration ℝ mΩ)
      (P : Measure Ω) (_ : IsProbabilityMeasure P) (Z : ℝ → Ω → ℝ) (ω₀ : Ω),
      Z 0 ω₀ ≠ 0 ∧ IsStoppingTimeBMOOn ℱ P 0 1 1 Z := by
  have hprob : IsProbabilityMeasure twoStepGaussianMeasure :=
    isProbabilityMeasure_twoStepGaussianMeasure
  refine ⟨ℝ × ℝ, inferInstance, inferInstance, twoStepGaussianFiltration, twoStepGaussianMeasure,
    hprob, twoStepSinProcess, (Real.pi / 2, 0), by simp, ?_⟩
  have hb := isStoppingTimeBMOOn_of_bounded twoStepGaussianFiltration twoStepGaussianMeasure
    zero_le_one zero_le_one (Z := twoStepSinProcess)
    (fun _ _ ω ↦ by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one ω.1)
    (.of_forall fun ω ↦ by simp only [twoStepSinProcess_apply]; exact intervalIntegrable_const)
    (fun τ hτ _ ↦ by
      have hτ_m : Measurable τ := measurable_untopD_zero.comp hτ.measurable'
      have heq : (fun ω : ℝ × ℝ ↦ ∫ u in (τ ω)..1, ‖twoStepSinProcess u ω‖ ^ 2) =
          fun ω ↦ (1 - τ ω) * (Real.sin ω.1) ^ 2 := by
        ext ω; simp [intervalIntegral.integral_const]
      rw [heq]
      exact ((measurable_const.sub hτ_m).mul
        ((Real.continuous_sin.measurable.comp measurable_fst).pow_const 2)).aestronglyMeasurable)
  simpa using hb

/-- Negative non-tautology witness: the constant-$2$ process on $[0, 1]$ fails
`ProbabilityTheory.IsStoppingTimeBMOOn` with bound $B = 1$. -/
theorem not_isStoppingTimeBMOOn_const :
    ¬ IsStoppingTimeBMOOn twoStepGaussianFiltration twoStepGaussianMeasure 0 1 1
        (fun _ (_ : ℝ × ℝ) ↦ (2 : ℝ)) := by
  intro h
  have : IsProbabilityMeasure twoStepGaussianMeasure := isProbabilityMeasure_twoStepGaussianMeasure
  obtain ⟨_, _, hce⟩ :=
    h.stopping_clause (fun _ ↦ 0) (isStoppingTime_const twoStepGaussianFiltration 0)
      (fun _ ↦ ⟨le_rfl, zero_le_one⟩)
  have h1 : (∫ _, (∫ _u in (0 : ℝ)..1, ‖(2 : ℝ)‖ ^ 2) ∂twoStepGaussianMeasure) ≤ 1 ^ 2 := by
    rw [← integral_condExp (isStoppingTime_const twoStepGaussianFiltration 0).measurableSpace_le]
    have hm := integral_mono_ae integrable_condExp (integrable_const (1 ^ 2 : ℝ)) hce
    simpa [MeasureTheory.integral_const, probReal_univ] using hm
  simp [MeasureTheory.integral_const, probReal_univ] at h1

/-- Positive non-vacuity witness for `ProbabilityTheory.IsBMOProcessOn` on the nontrivial
Gaussian probability space $(\mathbb{R} \times \mathbb{R}, P)$. -/
theorem exists_isBMOProcessOn :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P) (Z : ℝ → Ω → ℝ) (ω₀ : Ω),
      Z 0 ω₀ ≠ 0 ∧ IsBMOProcessOn P 1 1 Z := by
  obtain ⟨Ω, mΩ, hnt, _, P, hP, Z, ω₀, hne, hst⟩ := exists_isStoppingTimeBMOOn
  exact ⟨Ω, mΩ, hnt, P, hP, Z, ω₀, hne, hst.isBMOProcessOn⟩

/-- Negative non-tautology witness: the constant-$2$ process on $[0, 1]$ fails
`ProbabilityTheory.IsBMOProcessOn` with bound $B = 1$. -/
theorem not_isBMOProcessOn_const :
    ¬ IsBMOProcessOn twoStepGaussianMeasure 1 1 (fun _ (_ : ℝ × ℝ) ↦ (2 : ℝ)) := by
  intro h
  have : IsProbabilityMeasure twoStepGaussianMeasure := isProbabilityMeasure_twoStepGaussianMeasure
  have hle := h.2.2 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
  simp [bmoSliceEnergy_apply, MeasureTheory.integral_const, probReal_univ] at hle

/-- Positive non-vacuity witness for `ProbabilityTheory.IsBoundedContinuousMarkovianBSDEAE` on
$\mathbb{R}^2$ over a nontrivial Gaussian sample space. -/
theorem exists_isBoundedContinuousMarkovianBSDEAE :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (ℱ : Filtration ℝ mΩ)
      (P : ℝ → EuclideanSpace ℝ (Fin 2) → Measure Ω)
      (_ : ∀ t x, IsProbabilityMeasure (P t x))
      (X : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → Ω → EuclideanSpace ℝ (Fin 2))
      (v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      v 0 0 ≠ v 1 0 ∧
        IsBoundedContinuousMarkovianBSDEAE ℱ P X (fun _ _ _ _ _ _ ↦ 0) 1 1 0
          (fun _ _ _ _ ↦ EuclideanSpace.single 0 1) (fun _ ↦ 0) v (fun _ _ ↦ 0) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hprob : IsProbabilityMeasure twoStepGaussianMeasure :=
    isProbabilityMeasure_twoStepGaussianMeasure
  refine ⟨ℝ × ℝ, inferInstance, inferInstance, twoStepGaussianFiltration,
    fun _ _ ↦ twoStepGaussianMeasure, fun _ _ ↦ hprob, fun _ x _ _ ↦ x,
    fun t _ ↦ (1 - t) • e₀, by simp [e₀], ?_⟩
  refine ⟨by fun_prop, fun _ _ ↦ measurable_const, zero_le_one, fun t ht _ ↦ ?_,
    fun t ht _ ↦ isStoppingTimeBMOOn_zero twoStepGaussianFiltration twoStepGaussianMeasure
      ht.2 le_rfl,
    zero_le_one, fun _ _ _ ↦ ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, he₀, mul_one, abs_of_nonneg (by linarith [ht.2])]
    linarith [ht.1]
  · refine ⟨.of_forall fun _ ↦ ((continuous_const.sub continuous_id).smul
        continuous_const).continuousOn,
      .of_forall fun _ ↦ intervalIntegrable_const,
      .of_forall fun _ ↦ intervalIntegrable_const,
      fun _ _ ↦ .of_forall fun _ ↦ ?_⟩
    simp [intervalIntegral.integral_const, sub_smul, one_smul, e₀]

/-- Positive non-vacuity witness for `ProbabilityTheory.IsMarkovianBSDESolutionAE` on
$\mathbb{R}^2$. -/
theorem exists_isMarkovianBSDESolutionAE :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (P : ℝ → EuclideanSpace ℝ (Fin 2) → Measure Ω)
      (_ : ∀ t x, IsProbabilityMeasure (P t x))
      (X : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → Ω → EuclideanSpace ℝ (Fin 2))
      (v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      v 0 0 ≠ v 1 0 ∧
        IsMarkovianBSDESolutionAE P X (fun _ _ _ _ _ _ ↦ 0) 1
          (fun _ _ _ _ ↦ EuclideanSpace.single 0 1) (fun _ ↦ 0) v
          (fun _ _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  obtain ⟨Ω, mΩ, hnt, _, P, hP, X, v, hne, hsol⟩ := exists_isBoundedContinuousMarkovianBSDEAE
  exact ⟨Ω, mΩ, hnt, P, hP, X, v, hne, hsol.solution_ae⟩

/-- Negative non-tautology witness: terminal value mismatch fails
`ProbabilityTheory.IsMarkovianBSDESolutionAE` under the Gaussian probability family. -/
theorem not_isMarkovianBSDESolutionAE_terminal_mismatch :
    ¬ IsMarkovianBSDESolutionAE
        (fun _ (_ : EuclideanSpace ℝ (Fin 2)) ↦ twoStepGaussianMeasure)
        (fun _ x _ _ ↦ x) (fun _ _ _ _ _ _ ↦ 0) 1
        (fun _ _ _ _ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
        (fun _ ↦ EuclideanSpace.single (0 : Fin 2) 1) (fun _ _ ↦ 0)
        (fun _ _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro h
  have hprob : IsProbabilityMeasure twoStepGaussianMeasure :=
    isProbabilityMeasure_twoStepGaussianMeasure
  have : NeBot (ae twoStepGaussianMeasure) := ae_neBot.mpr hprob.ne_zero
  have hae := (h.2 1 ⟨zero_le_one, le_rfl⟩ 0).2.2.2 1 ⟨le_rfl, le_rfl⟩
  obtain ⟨_, hω⟩ := hae.exists
  have h0 := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) hω
  simp at h0

/-- Negative non-tautology witness for `ProbabilityTheory.IsBoundedContinuousMarkovianBSDEAE`
on $\mathbb{R}^2$. -/
theorem not_isBoundedContinuousMarkovianBSDEAE_terminal_mismatch :
    ¬ IsBoundedContinuousMarkovianBSDEAE (d := 2) (N := 2) twoStepGaussianFiltration
        (fun _ (_ : EuclideanSpace ℝ (Fin 2)) ↦ twoStepGaussianMeasure)
        (fun _ x _ _ ↦ x) (fun _ _ _ _ _ _ ↦ 0) 1 1 0
        (fun _ _ _ _ ↦ 0) (fun _ ↦ EuclideanSpace.single 0 1)
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) :=
  fun h ↦ not_isMarkovianBSDESolutionAE_terminal_mismatch h.solution_ae

end GaussianWitnesses

end ProbabilityTheory
