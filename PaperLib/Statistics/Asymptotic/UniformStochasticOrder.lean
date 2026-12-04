module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Uniform Stochastic Order, Weak Convergence, Equicontinuity, and Integrability

This module develops uniform-in-model asymptotic probability and statistics over an arbitrary
index set `ι` of sample-size-dependent measures `μ : ι → (n : ℕ) → Measure (Ω n)` on measurable
spaces `Ω n`. This unified setup covers both a fixed sample space indexed by a family of
distributions and triangular arrays or product sample spaces varying with the sample size `n`.

## Main definitions

* `ProbabilityTheory.TendstoUniformlyInProb`: uniform convergence in probability of sequences
  `X n` and `Y n` over all models `i : ι`.
* `ProbabilityTheory.IsUniformLittleOp` and `ProbabilityTheory.IsUniformBigOp`: uniform
  stochastic order relations $o_{\mathcal{P}}(a_n)$ and $O_{\mathcal{P}}(a_n)$ on real
  seminormed spaces.
* `ProbabilityTheory.TendstoUniformlyInDist`: uniform weak convergence in distribution along
  arbitrary parameter sequences `seq : ℕ → ι`.
* `ProbabilityTheory.IsUniformlyAsympEquicontinuous`: uniform asymptotic stochastic
  equicontinuity of stochastic processes indexed by a pseudometric space `T`.
* `ProbabilityTheory.IsUniformlyIntegrable`: uniform integrability across both the sample size
  `n` and the model index `i : ι`.

## Main results

* `ProbabilityTheory.tendstoUniformlyInProb_iff_forall_seq` and
  `ProbabilityTheory.tendstoUniformlyInProb_iff_sSup`: sequential and supremum characterizations
  of uniform convergence in probability.
* `ProbabilityTheory.tendstoUniformlyInProb_of_tendsto_integral_norm` and
  `ProbabilityTheory.tendstoUniformlyInProb_of_tendsto_integral_sq`: uniform Markov and
  $L^2$ criteria, together with the singleton bridge to `MeasureTheory.TendstoInMeasure`.
* Uniform stochastic order algebra (`IsUniformLittleOp.isUniformBigOp`,
  `IsUniformLittleOp.smul_isUniformBigOp`, `IsUniformBigOp.smul_isUniformLittleOp`,
  `IsUniformBigOp.smul_isUniformBigOp`, and `isUniformBigOp_of_bdd_integral_norm`).
* Uniform continuous mapping (`TendstoUniformlyInDist.continuous_comp`) and uniform Slutsky
  perturbation (`TendstoUniformlyInDist.add_isUniformLittleOp`).
* Davidson's uniform convergence theorem (`tendstoUniformlyInProb_sup_of_asympEquicontinuous`
  and `tendstoUniformlyInProb_sSup_of_asympEquicontinuous`): uniform stochastic equicontinuity
  and pointwise uniform convergence in probability on a totally bounded pseudometric space imply
  uniform convergence in probability of the supremum.
* Uniform Vitali convergence (`tendsto_integral_abs_zero_of_isUniformlyIntegrable`) and the
  uniform $L^{1+\delta}$ sufficiency criterion (`isUniformlyIntegrable_of_uniform_Lp_bound`).
* Concrete examples illustrating the main notions and a spike counterexample showing that
  convergence in probability without uniform integrability need not yield $L^1$ convergence.
-/

public section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace ProbabilityTheory

/-! ### Uniform convergence in probability -/

section UniformInProb

variable {ι : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
variable {E : Type*} [SeminormedAddCommGroup E]

/-- Uniform convergence in probability of `X n` to `Y n` across an indexed family of measures
`μ : ι → (n : ℕ) → Measure (Ω n)`: for every `ε > 0` and `δ > 0`, there exists `N` such that
for all `n ≥ N` and all `i : ι`, `(μ i n).real {ω | ε < ‖X n ω - Y n ω‖} < δ`.

Intended for families of finite (in particular, probability) measures, since `Measure.real`
assigns `0` to sets of infinite measure. -/
def TendstoUniformlyInProb (μ : ι → (n : ℕ) → Measure (Ω n))
    (X Y : (n : ℕ) → Ω n → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
    ∃ N : ℕ, ∀ n ≥ N, ∀ i : ι, (μ i n).real {ω | ε < ‖X n ω - Y n ω‖} < δ

theorem tendstoUniformlyInProb_def (μ : ι → (n : ℕ) → Measure (Ω n))
    (X Y : (n : ℕ) → Ω n → E) :
    TendstoUniformlyInProb μ X Y =
      (∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
        ∃ N : ℕ, ∀ n ≥ N, ∀ i : ι, (μ i n).real {ω | ε < ‖X n ω - Y n ω‖} < δ) := by
  exact propext Iff.rfl

theorem tendstoUniformlyInProb_iff {μ : ι → (n : ℕ) → Measure (Ω n)}
    {X Y : (n : ℕ) → Ω n → E} :
    TendstoUniformlyInProb μ X Y ↔
      ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
        ∃ N : ℕ, ∀ n ≥ N, ∀ i : ι, (μ i n).real {ω | ε < ‖X n ω - Y n ω‖} < δ :=
  Iff.rfl

/-- Sequential characterization of uniform convergence in probability: `X n` converges uniformly
in probability to `Y n` over `ι` if and only if for every sequence of model indices
`seq : ℕ → ι` and every `ε > 0`, the tail probability along `seq` tends to `0`. -/
theorem tendstoUniformlyInProb_iff_forall_seq {μ : ι → (n : ℕ) → Measure (Ω n)}
    {X Y : (n : ℕ) → Ω n → E} :
    TendstoUniformlyInProb μ X Y ↔
      ∀ (seq : ℕ → ι) (ε : ℝ), 0 < ε →
        Tendsto (fun n ↦ (μ (seq n) n).real {ω | ε < ‖X n ω - Y n ω‖}) atTop (𝓝 0) := by
  constructor
  · intro h seq ε hε
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := h ε hε δ hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact hN n hn (seq n)
  · intro h
    by_contra hnot
    rw [tendstoUniformlyInProb_iff] at hnot
    push Not at hnot
    obtain ⟨ε, hε, δ, hδ, hbad⟩ := hnot
    obtain ⟨_, _, i₀, _⟩ := hbad 0
    classical
    let seq : ℕ → ι := fun n ↦
      if hex : ∃ i : ι, δ ≤ (μ i n).real {ω | ε < ‖X n ω - Y n ω‖} then hex.choose else i₀
    have hlim := h seq ε hε
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N, hN⟩ := hlim δ hδ
    obtain ⟨n, hn, i, hi⟩ := hbad N
    have hex : ∃ j : ι, δ ≤ (μ j n).real {ω | ε < ‖X n ω - Y n ω‖} := ⟨i, hi⟩
    have hseq : δ ≤ (μ (seq n) n).real {ω | ε < ‖X n ω - Y n ω‖} := by
      dsimp only [seq]
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      exact hex.choose_spec
    have hlt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hlt
    linarith

/-- Supremum characterization of uniform convergence in probability for a nonempty family of
probability measures: `X n` converges uniformly in probability to `Y n` if and only if for every
`ε > 0`, the supremum over `i : ι` of the tail probability tends to `0`. -/
theorem tendstoUniformlyInProb_iff_sSup [Nonempty ι]
    {μ : ι → (n : ℕ) → Measure (Ω n)} [∀ i n, IsProbabilityMeasure (μ i n)]
    {X Y : (n : ℕ) → Ω n → E} :
    TendstoUniformlyInProb μ X Y ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n ↦
          sSup ((fun i ↦ (μ i n).real {ω | ε < ‖X n ω - Y n ω‖}) '' Set.univ))
          atTop (𝓝 0) := by
  have hne (n : ℕ) (ε : ℝ) :
      ((fun i ↦ (μ i n).real {ω | ε < ‖X n ω - Y n ω‖}) '' Set.univ).Nonempty :=
    Set.Nonempty.image _ Set.univ_nonempty
  have hbdd (n : ℕ) (ε : ℝ) :
      BddAbove ((fun i ↦ (μ i n).real {ω | ε < ‖X n ω - Y n ω‖}) '' Set.univ) :=
    ⟨1, by rintro _ ⟨i, -, rfl⟩; exact measureReal_le_one⟩
  have hnonneg (n : ℕ) (ε : ℝ) :
      0 ≤ sSup ((fun i ↦ (μ i n).real {ω | ε < ‖X n ω - Y n ω‖}) '' Set.univ) := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact measureReal_nonneg.trans
      (le_csSup (hbdd n ε) ⟨i₀, Set.mem_univ i₀, rfl⟩)
  constructor
  · intro h ε hε
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := h ε hε (δ / 2) (half_pos hδ)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg n ε)]
    have hle :
        sSup ((fun i ↦ (μ i n).real {ω | ε < ‖X n ω - Y n ω‖}) '' Set.univ) ≤ δ / 2 := by
      refine csSup_le (hne n ε) ?_
      rintro _ ⟨i, -, rfl⟩
      exact (hN n hn i).le
    linarith
  · intro h ε hε δ hδ
    have hlim := h ε hε
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N, hN⟩ := hlim δ hδ
    refine ⟨N, fun n hn i ↦ ?_⟩
    have hlt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg n ε)] at hlt
    exact (le_csSup (hbdd n ε) ⟨i, Set.mem_univ i, rfl⟩).trans_lt hlt

/-- Reflexivity of uniform convergence in probability. -/
theorem tendstoUniformlyInProb_refl (μ : ι → (n : ℕ) → Measure (Ω n))
    (X : (n : ℕ) → Ω n → E) :
    TendstoUniformlyInProb μ X X := by
  intro ε hε δ hδ
  refine ⟨0, fun n _ i ↦ ?_⟩
  have hset : {ω : Ω n | ε < ‖X n ω - X n ω‖} = ∅ := by
    ext ω
    simp [not_lt.mpr hε.le]
  rw [hset, measureReal_empty]
  exact hδ

/-- Symmetry of uniform convergence in probability. -/
theorem TendstoUniformlyInProb.symm {μ : ι → (n : ℕ) → Measure (Ω n)}
    {X Y : (n : ℕ) → Ω n → E} (h : TendstoUniformlyInProb μ X Y) :
    TendstoUniformlyInProb μ Y X := by
  intro ε hε δ hδ
  obtain ⟨N, hN⟩ := h ε hε δ hδ
  refine ⟨N, fun n hn i ↦ ?_⟩
  have hset : {ω : Ω n | ε < ‖Y n ω - X n ω‖} = {ω : Ω n | ε < ‖X n ω - Y n ω‖} := by
    ext ω
    simp [norm_sub_rev]
  rw [hset]
  exact hN n hn i

/-- Transitivity of uniform convergence in probability for families of finite measures. -/
theorem TendstoUniformlyInProb.trans {μ : ι → (n : ℕ) → Measure (Ω n)}
    [∀ i n, IsFiniteMeasure (μ i n)] {X Y Z : (n : ℕ) → Ω n → E}
    (hXY : TendstoUniformlyInProb μ X Y) (hYZ : TendstoUniformlyInProb μ Y Z) :
    TendstoUniformlyInProb μ X Z := by
  intro ε hε δ hδ
  obtain ⟨N₁, hN₁⟩ := hXY (ε / 2) (half_pos hε) (δ / 2) (half_pos hδ)
  obtain ⟨N₂, hN₂⟩ := hYZ (ε / 2) (half_pos hε) (δ / 2) (half_pos hδ)
  refine ⟨max N₁ N₂, fun n hn i ↦ ?_⟩
  have hsub : {ω : Ω n | ε < ‖X n ω - Z n ω‖} ⊆
      {ω : Ω n | ε / 2 < ‖X n ω - Y n ω‖} ∪ {ω : Ω n | ε / 2 < ‖Y n ω - Z n ω‖} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    have htri : ‖X n ω - Z n ω‖ ≤ ‖X n ω - Y n ω‖ + ‖Y n ω - Z n ω‖ :=
      norm_sub_le_norm_sub_add_norm_sub (X n ω) (Y n ω) (Z n ω)
    linarith [hω, hnot.1, hnot.2, htri]
  calc
    (μ i n).real {ω | ε < ‖X n ω - Z n ω‖}
        ≤ (μ i n).real ({ω | ε / 2 < ‖X n ω - Y n ω‖} ∪
            {ω | ε / 2 < ‖Y n ω - Z n ω‖}) := measureReal_mono hsub
    _ ≤ (μ i n).real {ω | ε / 2 < ‖X n ω - Y n ω‖} +
          (μ i n).real {ω | ε / 2 < ‖Y n ω - Z n ω‖} := measureReal_union_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add (hN₁ n (le_of_max_le_left hn) i)
          (hN₂ n (le_of_max_le_right hn) i)
    _ = δ := add_halves δ

/-- Addition preserves uniform convergence in probability for families of finite measures. -/
theorem TendstoUniformlyInProb.add {μ : ι → (n : ℕ) → Measure (Ω n)}
    [∀ i n, IsFiniteMeasure (μ i n)] {X₁ Y₁ X₂ Y₂ : (n : ℕ) → Ω n → E}
    (h₁ : TendstoUniformlyInProb μ X₁ Y₁) (h₂ : TendstoUniformlyInProb μ X₂ Y₂) :
    TendstoUniformlyInProb μ (fun n ω ↦ X₁ n ω + X₂ n ω) (fun n ω ↦ Y₁ n ω + Y₂ n ω) := by
  intro ε hε δ hδ
  obtain ⟨N₁, hN₁⟩ := h₁ (ε / 2) (half_pos hε) (δ / 2) (half_pos hδ)
  obtain ⟨N₂, hN₂⟩ := h₂ (ε / 2) (half_pos hε) (δ / 2) (half_pos hδ)
  refine ⟨max N₁ N₂, fun n hn i ↦ ?_⟩
  have hsub : {ω : Ω n | ε < ‖(X₁ n ω + X₂ n ω) - (Y₁ n ω + Y₂ n ω)‖} ⊆
      {ω : Ω n | ε / 2 < ‖X₁ n ω - Y₁ n ω‖} ∪ {ω : Ω n | ε / 2 < ‖X₂ n ω - Y₂ n ω‖} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    have htri : ‖(X₁ n ω + X₂ n ω) - (Y₁ n ω + Y₂ n ω)‖ ≤
        ‖X₁ n ω - Y₁ n ω‖ + ‖X₂ n ω - Y₂ n ω‖ := by
      rw [show (X₁ n ω + X₂ n ω) - (Y₁ n ω + Y₂ n ω) =
        (X₁ n ω - Y₁ n ω) + (X₂ n ω - Y₂ n ω) by abel]
      exact norm_add_le _ _
    linarith [hω, hnot.1, hnot.2, htri]
  calc
    (μ i n).real {ω | ε < ‖(X₁ n ω + X₂ n ω) - (Y₁ n ω + Y₂ n ω)‖}
        ≤ (μ i n).real ({ω | ε / 2 < ‖X₁ n ω - Y₁ n ω‖} ∪
            {ω | ε / 2 < ‖X₂ n ω - Y₂ n ω‖}) := measureReal_mono hsub
    _ ≤ (μ i n).real {ω | ε / 2 < ‖X₁ n ω - Y₁ n ω‖} +
          (μ i n).real {ω | ε / 2 < ‖X₂ n ω - Y₂ n ω‖} := measureReal_union_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add (hN₁ n (le_of_max_le_left hn) i)
          (hN₂ n (le_of_max_le_right hn) i)
    _ = δ := add_halves δ

/-- Subtraction preserves uniform convergence in probability for families of finite measures. -/
theorem TendstoUniformlyInProb.sub {μ : ι → (n : ℕ) → Measure (Ω n)}
    [∀ i n, IsFiniteMeasure (μ i n)] {X₁ Y₁ X₂ Y₂ : (n : ℕ) → Ω n → E}
    (h₁ : TendstoUniformlyInProb μ X₁ Y₁) (h₂ : TendstoUniformlyInProb μ X₂ Y₂) :
    TendstoUniformlyInProb μ (fun n ω ↦ X₁ n ω - X₂ n ω) (fun n ω ↦ Y₁ n ω - Y₂ n ω) := by
  have h₂' : TendstoUniformlyInProb μ (fun n ω ↦ -X₂ n ω) (fun n ω ↦ -Y₂ n ω) := by
    intro ε hε δ hδ
    obtain ⟨N, hN⟩ := h₂ ε hε δ hδ
    refine ⟨N, fun n hn i ↦ ?_⟩
    have hset : {ω : Ω n | ε < ‖-X₂ n ω - -Y₂ n ω‖} = {ω : Ω n | ε < ‖X₂ n ω - Y₂ n ω‖} := by
      ext ω
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
        show -X₂ n ω - -Y₂ n ω = -(X₂ n ω - Y₂ n ω) by abel, norm_neg]
    rw [hset]
    exact hN n hn i
  simpa only [sub_eq_add_neg] using h₁.add h₂'

/-- Constant real scalar multiplication preserves uniform convergence in probability. -/
theorem TendstoUniformlyInProb.smul [NormedSpace ℝ E] {μ : ι → (n : ℕ) → Measure (Ω n)}
    {X Y : (n : ℕ) → Ω n → E} (c : ℝ) (h : TendstoUniformlyInProb μ X Y) :
    TendstoUniformlyInProb μ (fun n ω ↦ c • X n ω) (fun n ω ↦ c • Y n ω) := by
  intro ε hε δ hδ
  rcases eq_or_ne c 0 with rfl | hc
  · refine ⟨0, fun n _ i ↦ ?_⟩
    have hset : {ω : Ω n | ε < ‖(0 : ℝ) • X n ω - (0 : ℝ) • Y n ω‖} = ∅ := by
      ext ω
      simp [not_lt.mpr hε.le]
    rw [hset, measureReal_empty]
    exact hδ
  · have hcpos : 0 < |c| := abs_pos.mpr hc
    obtain ⟨N, hN⟩ := h (ε / |c|) (div_pos hε hcpos) δ hδ
    refine ⟨N, fun n hn i ↦ ?_⟩
    have hset : {ω : Ω n | ε < ‖c • X n ω - c • Y n ω‖} =
        {ω : Ω n | ε / |c| < ‖X n ω - Y n ω‖} := by
      ext ω
      simp only [Set.mem_ofPred_eq, ← smul_sub, norm_smul, Real.norm_eq_abs,
        div_lt_iff₀' hcpos]
    rw [hset]
    exact hN n hn i

/-- Reindexing or restricting the model family preserves uniform convergence in probability. -/
theorem TendstoUniformlyInProb.comp_index {ι' : Type*} {μ : ι → (n : ℕ) → Measure (Ω n)}
    {X Y : (n : ℕ) → Ω n → E} (h : TendstoUniformlyInProb μ X Y) (f : ι' → ι) :
    TendstoUniformlyInProb (fun i' ↦ μ (f i')) X Y := by
  intro ε hε δ hδ
  obtain ⟨N, hN⟩ := h ε hε δ hδ
  exact ⟨N, fun n hn i' ↦ hN n hn (f i')⟩

/-- Private Markov tail bound for nonnegative integrable real functions using `Measure.real`. -/
private lemma measureReal_gt_le_integral_div {α : Type*} [MeasurableSpace α]
    {P : Measure α} {f : α → ℝ} (hint : Integrable f P) (hnn : ∀ x, 0 ≤ f x)
    {ε : ℝ} (hε : 0 < ε) :
    P.real {x | ε < f x} ≤ (∫ x, f x ∂P) / ε := by
  have hge := mul_meas_ge_le_integral_of_nonneg (ae_of_all P hnn) hint ε
  have hlt_top : P {x | ε ≤ f x} ≠ ⊤ := (hint.measure_ge_lt_top hε).ne
  have hsub : {x | ε < f x} ⊆ {x | ε ≤ f x} := fun _ hx ↦
    Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hx))
  have hmono : P.real {x | ε < f x} ≤ P.real {x | ε ≤ f x} :=
    measureReal_mono hsub hlt_top
  rw [le_div_iff₀' hε]
  exact (mul_le_mul_of_nonneg_left hmono hε.le).trans hge

/-- **Uniform Markov inequality**: uniform convergence of the $L^1$ norms
`∫ ω, ‖X n ω - Y n ω‖ ∂(μ i n)` to `0` implies uniform convergence in probability. -/
theorem tendstoUniformlyInProb_of_tendsto_integral_norm
    {μ : ι → (n : ℕ) → Measure (Ω n)} {X Y : (n : ℕ) → Ω n → E}
    (hint : ∀ i n, Integrable (fun ω ↦ ‖X n ω - Y n ω‖) (μ i n))
    (hlim : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, ∀ i : ι,
      ∫ ω, ‖X n ω - Y n ω‖ ∂(μ i n) < δ) :
    TendstoUniformlyInProb μ X Y := by
  intro ε hε δ hδ
  obtain ⟨N, hN⟩ := hlim (ε * δ) (mul_pos hε hδ)
  refine ⟨N, fun n hn i ↦ ?_⟩
  have hmk := measureReal_gt_le_integral_div (hint i n) (fun _ ↦ norm_nonneg _) hε
  calc
    (μ i n).real {ω | ε < ‖X n ω - Y n ω‖}
        ≤ (∫ ω, ‖X n ω - Y n ω‖ ∂(μ i n)) / ε := hmk
    _ < (ε * δ) / ε := div_lt_div_of_pos_right (hN n hn i) hε
    _ = δ := mul_div_cancel_left₀ δ hε.ne'

/-- **Uniform Chebyshev / $L^2$ criterion**: uniform convergence of the squared $L^2$ norms
`∫ ω, ‖X n ω - Y n ω‖ ^ 2 ∂(μ i n)` to `0` implies uniform convergence in probability. -/
theorem tendstoUniformlyInProb_of_tendsto_integral_sq
    {μ : ι → (n : ℕ) → Measure (Ω n)} {X Y : (n : ℕ) → Ω n → E}
    (hint : ∀ i n, Integrable (fun ω ↦ ‖X n ω - Y n ω‖ ^ 2) (μ i n))
    (hlim : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, ∀ i : ι,
      ∫ ω, ‖X n ω - Y n ω‖ ^ 2 ∂(μ i n) < δ) :
    TendstoUniformlyInProb μ X Y := by
  intro ε hε δ hδ
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  obtain ⟨N, hN⟩ := hlim (ε ^ 2 * δ) (mul_pos hε2 hδ)
  refine ⟨N, fun n hn i ↦ ?_⟩
  have hset : {ω : Ω n | ε < ‖X n ω - Y n ω‖} = {ω : Ω n | ε ^ 2 < ‖X n ω - Y n ω‖ ^ 2} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hlt
      exact sq_lt_sq' (by linarith [norm_nonneg (X n ω - Y n ω)]) hlt
    · intro hlt
      by_contra hle
      push Not at hle
      have hsq : ‖X n ω - Y n ω‖ ^ 2 ≤ ε ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (X n ω - Y n ω)]) hle
      linarith
  rw [hset]
  have hmk := measureReal_gt_le_integral_div (hint i n) (fun _ ↦ sq_nonneg _) hε2
  calc
    (μ i n).real {ω | ε ^ 2 < ‖X n ω - Y n ω‖ ^ 2}
        ≤ (∫ ω, ‖X n ω - Y n ω‖ ^ 2 ∂(μ i n)) / ε ^ 2 := hmk
    _ < (ε ^ 2 * δ) / ε ^ 2 := div_lt_div_of_pos_right (hN n hn i) hε2
    _ = δ := mul_div_cancel_left₀ δ hε2.ne'

/-- Singleton bridge from `MeasureTheory.TendstoInMeasure`: classical convergence in measure
implies uniform convergence in probability over the singleton model index `Unit`. -/
theorem tendstoUniformlyInProb_of_tendstoInMeasure {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsFiniteMeasure P] {X : ℕ → Ω₀ → E} {Y : Ω₀ → E}
    (h : TendstoInMeasure P X atTop Y) :
    TendstoUniformlyInProb (fun (_ : Unit) _ ↦ P) X (fun _ ↦ Y) := by
  rw [tendstoInMeasure_iff_norm] at h
  intro ε hε δ hδ
  have hlim : Tendsto (fun n ↦ P.real {ω | ε ≤ ‖X n ω - Y ω‖}) atTop (𝓝 0) := by
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h ε hε)
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim δ hδ
  refine ⟨N, fun n hn _ ↦ ?_⟩
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hlt
  have hsub : {ω | ε < ‖X n ω - Y ω‖} ⊆ {ω | ε ≤ ‖X n ω - Y ω‖} := fun _ hω ↦
    Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hω))
  exact (measureReal_mono hsub).trans_lt hlt

/-- Singleton bridge to `MeasureTheory.TendstoInMeasure`: uniform convergence in probability over
`Unit` with a constant finite measure implies `MeasureTheory.TendstoInMeasure`. -/
theorem tendstoInMeasure_of_tendstoUniformlyInProb {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsFiniteMeasure P] {X : ℕ → Ω₀ → E} {Y : Ω₀ → E}
    (h : TendstoUniformlyInProb (fun (_ : Unit) _ ↦ P) X (fun _ ↦ Y)) :
    TendstoInMeasure P X atTop Y := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  rcases eq_or_ne δ ⊤ with rfl | hδtop
  · exact ⟨0, fun _ _ ↦ le_top⟩
  · have hδpos : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδtop
    obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε) δ.toReal hδpos
    refine ⟨N, fun n hn ↦ ?_⟩
    have hsub : {ω | ε ≤ ‖X n ω - Y ω‖} ⊆ {ω | ε / 2 < ‖X n ω - Y ω‖} := by
      intro ω hω
      rw [Set.mem_ofPred_eq] at hω ⊢
      linarith
    have hlt : P.real {ω | ε ≤ ‖X n ω - Y ω‖} < δ.toReal :=
      (measureReal_mono hsub).trans_lt (hN n hn ())
    exact (ENNReal.toReal_le_toReal (measure_ne_top P _) hδtop).mp hlt.le

end UniformInProb

/-! ### Uniform stochastic order ($o_{\mathcal{P}}$ and $O_{\mathcal{P}}$) -/

section UniformStochasticOrder

variable {ι : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_mul_inv_smul_smul (a b c : ℝ) (x : E) :
    ‖(a * b)⁻¹ • (c • x)‖ = ‖a⁻¹ • c‖ * ‖b⁻¹ • x‖ := by
  rw [smul_smul, show (a * b)⁻¹ * c = (a⁻¹ * c) * b⁻¹ by rw [mul_inv]; ring,
    mul_smul, norm_smul, smul_eq_mul]

/-- Uniform little-$o_P$ stochastic order: `X n = o_P(a n)` uniformly over `i : ι`, meaning
`(a n)⁻¹ • X n` converges uniformly in probability to `0`.

Intended for families of finite measures and scaling sequences with `a n ≠ 0` eventually. -/
def IsUniformLittleOp (μ : ι → (n : ℕ) → Measure (Ω n)) (a : ℕ → ℝ)
    (X : (n : ℕ) → Ω n → E) : Prop :=
  TendstoUniformlyInProb μ (fun n ω ↦ (a n)⁻¹ • X n ω) (fun _ _ ↦ 0)

theorem isUniformLittleOp_def (μ : ι → (n : ℕ) → Measure (Ω n)) (a : ℕ → ℝ)
    (X : (n : ℕ) → Ω n → E) :
    IsUniformLittleOp μ a X =
      TendstoUniformlyInProb μ (fun n ω ↦ (a n)⁻¹ • X n ω) (fun _ _ ↦ 0) := by
  exact propext Iff.rfl

theorem isUniformLittleOp_iff {μ : ι → (n : ℕ) → Measure (Ω n)} {a : ℕ → ℝ}
    {X : (n : ℕ) → Ω n → E} :
    IsUniformLittleOp μ a X ↔
      ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
        ∃ N : ℕ, ∀ n ≥ N, ∀ i : ι, (μ i n).real {ω | ε < ‖(a n)⁻¹ • X n ω‖} < δ := by
  simp [IsUniformLittleOp, TendstoUniformlyInProb]

/-- Uniform big-$O_P$ stochastic order: `X n = O_P(a n)` uniformly over `i : ι`, meaning the
rescaled family `(a n)⁻¹ • X n` is uniformly tight across `i : ι` and large `n`.

Intended for families of finite measures and scaling sequences with `a n ≠ 0` eventually. -/
def IsUniformBigOp (μ : ι → (n : ℕ) → Measure (Ω n)) (a : ℕ → ℝ)
    (X : (n : ℕ) → Ω n → E) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, 0 < M ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ i : ι,
    (μ i n).real {ω | M < ‖(a n)⁻¹ • X n ω‖} < δ

theorem isUniformBigOp_def (μ : ι → (n : ℕ) → Measure (Ω n)) (a : ℕ → ℝ)
    (X : (n : ℕ) → Ω n → E) :
    IsUniformBigOp μ a X =
      (∀ δ : ℝ, 0 < δ → ∃ M : ℝ, 0 < M ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ i : ι,
        (μ i n).real {ω | M < ‖(a n)⁻¹ • X n ω‖} < δ) := by
  exact propext Iff.rfl

theorem isUniformBigOp_iff {μ : ι → (n : ℕ) → Measure (Ω n)} {a : ℕ → ℝ}
    {X : (n : ℕ) → Ω n → E} :
    IsUniformBigOp μ a X ↔
      ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, 0 < M ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ i : ι,
        (μ i n).real {ω | M < ‖(a n)⁻¹ • X n ω‖} < δ :=
  Iff.rfl

/-- Uniform $o_P(a_n)$ implies uniform $O_P(a_n)$. -/
theorem IsUniformLittleOp.isUniformBigOp {μ : ι → (n : ℕ) → Measure (Ω n)} {a : ℕ → ℝ}
    {X : (n : ℕ) → Ω n → E} (h : IsUniformLittleOp μ a X) :
    IsUniformBigOp μ a X := by
  intro δ hδ
  obtain ⟨N, hN⟩ := (isUniformLittleOp_iff.mp h) 1 one_pos δ hδ
  exact ⟨1, one_pos, N, hN⟩

/-- Addition preserves uniform $o_P(a_n)$ for families of finite measures. -/
theorem IsUniformLittleOp.add {μ : ι → (n : ℕ) → Measure (Ω n)}
    [∀ i n, IsFiniteMeasure (μ i n)] {a : ℕ → ℝ} {X Y : (n : ℕ) → Ω n → E}
    (hX : IsUniformLittleOp μ a X) (hY : IsUniformLittleOp μ a Y) :
    IsUniformLittleOp μ a (fun n ω ↦ X n ω + Y n ω) := by
  have hsum := TendstoUniformlyInProb.add hX hY
  simpa only [IsUniformLittleOp, smul_add, add_zero] using hsum

/-- Subtraction preserves uniform $o_P(a_n)$ for families of finite measures. -/
theorem IsUniformLittleOp.sub {μ : ι → (n : ℕ) → Measure (Ω n)}
    [∀ i n, IsFiniteMeasure (μ i n)] {a : ℕ → ℝ} {X Y : (n : ℕ) → Ω n → E}
    (hX : IsUniformLittleOp μ a X) (hY : IsUniformLittleOp μ a Y) :
    IsUniformLittleOp μ a (fun n ω ↦ X n ω - Y n ω) := by
  have hdiff := TendstoUniformlyInProb.sub hX hY
  simpa only [IsUniformLittleOp, smul_sub, sub_zero] using hdiff

/-- Constant real scalar multiplication preserves uniform $o_P(a_n)$. -/
theorem IsUniformLittleOp.const_smul {μ : ι → (n : ℕ) → Measure (Ω n)} {a : ℕ → ℝ}
    {X : (n : ℕ) → Ω n → E} (c : ℝ) (hX : IsUniformLittleOp μ a X) :
    IsUniformLittleOp μ a (fun n ω ↦ c • X n ω) := by
  have hsm := TendstoUniformlyInProb.smul c hX
  simpa only [IsUniformLittleOp, smul_comm c, smul_zero] using hsm

/-- Addition preserves uniform $O_P(a_n)$ for families of finite measures. -/
theorem IsUniformBigOp.add {μ : ι → (n : ℕ) → Measure (Ω n)}
    [∀ i n, IsFiniteMeasure (μ i n)] {a : ℕ → ℝ} {X Y : (n : ℕ) → Ω n → E}
    (hX : IsUniformBigOp μ a X) (hY : IsUniformBigOp μ a Y) :
    IsUniformBigOp μ a (fun n ω ↦ X n ω + Y n ω) := by
  intro δ hδ
  obtain ⟨M₁, hM₁, N₁, hN₁⟩ := hX (δ / 2) (half_pos hδ)
  obtain ⟨M₂, hM₂, N₂, hN₂⟩ := hY (δ / 2) (half_pos hδ)
  refine ⟨M₁ + M₂, add_pos hM₁ hM₂, max N₁ N₂, fun n hn i ↦ ?_⟩
  have hsub : {ω : Ω n | M₁ + M₂ < ‖(a n)⁻¹ • (X n ω + Y n ω)‖} ⊆
      {ω : Ω n | M₁ < ‖(a n)⁻¹ • X n ω‖} ∪ {ω : Ω n | M₂ < ‖(a n)⁻¹ • Y n ω‖} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    have htri : ‖(a n)⁻¹ • (X n ω + Y n ω)‖ ≤
        ‖(a n)⁻¹ • X n ω‖ + ‖(a n)⁻¹ • Y n ω‖ := by
      rw [smul_add]
      exact norm_add_le _ _
    linarith [hω, hnot.1, hnot.2, htri]
  calc
    (μ i n).real {ω | M₁ + M₂ < ‖(a n)⁻¹ • (X n ω + Y n ω)‖}
        ≤ (μ i n).real ({ω | M₁ < ‖(a n)⁻¹ • X n ω‖} ∪
            {ω | M₂ < ‖(a n)⁻¹ • Y n ω‖}) := measureReal_mono hsub
    _ ≤ (μ i n).real {ω | M₁ < ‖(a n)⁻¹ • X n ω‖} +
          (μ i n).real {ω | M₂ < ‖(a n)⁻¹ • Y n ω‖} := measureReal_union_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add (hN₁ n (le_of_max_le_left hn) i)
          (hN₂ n (le_of_max_le_right hn) i)
    _ = δ := add_halves δ

/-- Constant real scalar multiplication preserves uniform $O_P(a_n)$. -/
theorem IsUniformBigOp.const_smul {μ : ι → (n : ℕ) → Measure (Ω n)} {a : ℕ → ℝ}
    {X : (n : ℕ) → Ω n → E} (c : ℝ) (hX : IsUniformBigOp μ a X) :
    IsUniformBigOp μ a (fun n ω ↦ c • X n ω) := by
  intro δ hδ
  rcases eq_or_ne c 0 with rfl | hc
  · refine ⟨1, one_pos, 0, fun n _ i ↦ ?_⟩
    have hset : {ω : Ω n | (1 : ℝ) < ‖(a n)⁻¹ • ((0 : ℝ) • X n ω)‖} = ∅ := by
      ext ω
      simp
    rw [hset, measureReal_empty]
    exact hδ
  · have hcpos : 0 < |c| := abs_pos.mpr hc
    obtain ⟨M, hM, N, hN⟩ := hX δ hδ
    refine ⟨|c| * M, mul_pos hcpos hM, N, fun n hn i ↦ ?_⟩
    have hset : {ω : Ω n | |c| * M < ‖(a n)⁻¹ • (c • X n ω)‖} =
        {ω : Ω n | M < ‖(a n)⁻¹ • X n ω‖} := by
      ext ω
      simp only [Set.mem_ofPred_eq, smul_comm (a n)⁻¹ c, norm_smul, Real.norm_eq_abs,
        mul_lt_mul_iff_right₀ hcpos]
    rw [hset]
    exact hN n hn i

/-- Scalar $o_P(a_n)$ multiplied by vector $O_P(b_n)$ is uniform $o_P(a_n b_n)$. -/
theorem IsUniformLittleOp.smul_isUniformBigOp {μ : ι → (n : ℕ) → Measure (Ω n)}
    [∀ i n, IsFiniteMeasure (μ i n)] {a b : ℕ → ℝ}
    {c : (n : ℕ) → Ω n → ℝ} {X : (n : ℕ) → Ω n → E}
    (hc : IsUniformLittleOp μ a c) (hX : IsUniformBigOp μ b X) :
    IsUniformLittleOp μ (fun n ↦ a n * b n) (fun n ω ↦ c n ω • X n ω) := by
  rw [isUniformLittleOp_iff]
  intro ε hε δ hδ
  obtain ⟨M, hM, N₁, hN₁⟩ := hX (δ / 2) (half_pos hδ)
  obtain ⟨N₂, hN₂⟩ := (isUniformLittleOp_iff.mp hc) (ε / M) (div_pos hε hM) (δ / 2) (half_pos hδ)
  refine ⟨max N₁ N₂, fun n hn i ↦ ?_⟩
  have hsub : {ω : Ω n | ε < ‖(a n * b n)⁻¹ • (c n ω • X n ω)‖} ⊆
      {ω : Ω n | M < ‖(b n)⁻¹ • X n ω‖} ∪ {ω : Ω n | ε / M < ‖(a n)⁻¹ • c n ω‖} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    have hnorm := norm_mul_inv_smul_smul (a n) (b n) (c n ω) (X n ω)
    have hprod : ‖(a n)⁻¹ • c n ω‖ * ‖(b n)⁻¹ • X n ω‖ ≤ (ε / M) * M :=
      mul_le_mul hnot.2 hnot.1 (norm_nonneg _) (div_pos hε hM).le
    rw [div_mul_cancel₀ ε hM.ne'] at hprod
    linarith
  calc
    (μ i n).real {ω | ε < ‖(a n * b n)⁻¹ • (c n ω • X n ω)‖}
        ≤ (μ i n).real ({ω | M < ‖(b n)⁻¹ • X n ω‖} ∪
            {ω | ε / M < ‖(a n)⁻¹ • c n ω‖}) := measureReal_mono hsub
    _ ≤ (μ i n).real {ω | M < ‖(b n)⁻¹ • X n ω‖} +
          (μ i n).real {ω | ε / M < ‖(a n)⁻¹ • c n ω‖} := measureReal_union_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add (hN₁ n (le_of_max_le_left hn) i)
          (hN₂ n (le_of_max_le_right hn) i)
    _ = δ := add_halves δ

/-- Scalar $O_P(a_n)$ multiplied by vector $o_P(b_n)$ is uniform $o_P(a_n b_n)$. -/
theorem IsUniformBigOp.smul_isUniformLittleOp {μ : ι → (n : ℕ) → Measure (Ω n)}
    [∀ i n, IsFiniteMeasure (μ i n)] {a b : ℕ → ℝ}
    {c : (n : ℕ) → Ω n → ℝ} {X : (n : ℕ) → Ω n → E}
    (hc : IsUniformBigOp μ a c) (hX : IsUniformLittleOp μ b X) :
    IsUniformLittleOp μ (fun n ↦ a n * b n) (fun n ω ↦ c n ω • X n ω) := by
  rw [isUniformLittleOp_iff]
  intro ε hε δ hδ
  obtain ⟨M, hM, N₁, hN₁⟩ := hc (δ / 2) (half_pos hδ)
  obtain ⟨N₂, hN₂⟩ := (isUniformLittleOp_iff.mp hX) (ε / M) (div_pos hε hM) (δ / 2) (half_pos hδ)
  refine ⟨max N₁ N₂, fun n hn i ↦ ?_⟩
  have hsub : {ω : Ω n | ε < ‖(a n * b n)⁻¹ • (c n ω • X n ω)‖} ⊆
      {ω : Ω n | M < ‖(a n)⁻¹ • c n ω‖} ∪ {ω : Ω n | ε / M < ‖(b n)⁻¹ • X n ω‖} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    have hnorm := norm_mul_inv_smul_smul (a n) (b n) (c n ω) (X n ω)
    have hprod : ‖(a n)⁻¹ • c n ω‖ * ‖(b n)⁻¹ • X n ω‖ ≤ M * (ε / M) :=
      mul_le_mul hnot.1 hnot.2 (norm_nonneg _) hM.le
    rw [mul_div_cancel₀ ε hM.ne'] at hprod
    linarith
  calc
    (μ i n).real {ω | ε < ‖(a n * b n)⁻¹ • (c n ω • X n ω)‖}
        ≤ (μ i n).real ({ω | M < ‖(a n)⁻¹ • c n ω‖} ∪
            {ω | ε / M < ‖(b n)⁻¹ • X n ω‖}) := measureReal_mono hsub
    _ ≤ (μ i n).real {ω | M < ‖(a n)⁻¹ • c n ω‖} +
          (μ i n).real {ω | ε / M < ‖(b n)⁻¹ • X n ω‖} := measureReal_union_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add (hN₁ n (le_of_max_le_left hn) i)
          (hN₂ n (le_of_max_le_right hn) i)
    _ = δ := add_halves δ

/-- Scalar $O_P(a_n)$ multiplied by vector $O_P(b_n)$ is uniform $O_P(a_n b_n)$. -/
theorem IsUniformBigOp.smul_isUniformBigOp {μ : ι → (n : ℕ) → Measure (Ω n)}
    [∀ i n, IsFiniteMeasure (μ i n)] {a b : ℕ → ℝ}
    {c : (n : ℕ) → Ω n → ℝ} {X : (n : ℕ) → Ω n → E}
    (hc : IsUniformBigOp μ a c) (hX : IsUniformBigOp μ b X) :
    IsUniformBigOp μ (fun n ↦ a n * b n) (fun n ω ↦ c n ω • X n ω) := by
  intro δ hδ
  obtain ⟨M₁, hM₁, N₁, hN₁⟩ := hc (δ / 2) (half_pos hδ)
  obtain ⟨M₂, hM₂, N₂, hN₂⟩ := hX (δ / 2) (half_pos hδ)
  refine ⟨M₁ * M₂, mul_pos hM₁ hM₂, max N₁ N₂, fun n hn i ↦ ?_⟩
  have hsub : {ω : Ω n | M₁ * M₂ < ‖(a n * b n)⁻¹ • (c n ω • X n ω)‖} ⊆
      {ω : Ω n | M₁ < ‖(a n)⁻¹ • c n ω‖} ∪ {ω : Ω n | M₂ < ‖(b n)⁻¹ • X n ω‖} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    have hnorm := norm_mul_inv_smul_smul (a n) (b n) (c n ω) (X n ω)
    have hprod : ‖(a n)⁻¹ • c n ω‖ * ‖(b n)⁻¹ • X n ω‖ ≤ M₁ * M₂ :=
      mul_le_mul hnot.1 hnot.2 (norm_nonneg _) hM₁.le
    linarith
  calc
    (μ i n).real {ω | M₁ * M₂ < ‖(a n * b n)⁻¹ • (c n ω • X n ω)‖}
        ≤ (μ i n).real ({ω | M₁ < ‖(a n)⁻¹ • c n ω‖} ∪
            {ω | M₂ < ‖(b n)⁻¹ • X n ω‖}) := measureReal_mono hsub
    _ ≤ (μ i n).real {ω | M₁ < ‖(a n)⁻¹ • c n ω‖} +
          (μ i n).real {ω | M₂ < ‖(b n)⁻¹ • X n ω‖} := measureReal_union_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add (hN₁ n (le_of_max_le_left hn) i)
          (hN₂ n (le_of_max_le_right hn) i)
    _ = δ := add_halves δ

/-- Uniformly bounded $L^1$ norms imply uniform $O_P(1)$ by Markov's inequality. -/
theorem isUniformBigOp_of_bdd_integral_norm {μ : ι → (n : ℕ) → Measure (Ω n)}
    {X : (n : ℕ) → Ω n → E}
    (hint : ∀ i n, Integrable (fun ω ↦ ‖X n ω‖) (μ i n))
    (hbdd : ∃ C : ℝ, ∀ i n, ∫ ω, ‖X n ω‖ ∂(μ i n) ≤ C) :
    IsUniformBigOp μ (fun _ ↦ 1) X := by
  obtain ⟨C, hC⟩ := hbdd
  intro δ hδ
  let B : ℝ := max C 0 + 1
  have hB : 0 < B := by positivity
  let M : ℝ := B / δ
  have hM : 0 < M := div_pos hB hδ
  refine ⟨M, hM, 0, fun n _ i ↦ ?_⟩
  simp only [inv_one, one_smul]
  have hmk := measureReal_gt_le_integral_div (hint i n) (fun _ ↦ norm_nonneg _) hM
  have hCB : ∫ ω, ‖X n ω‖ ∂(μ i n) < B :=
    (hC i n).trans_lt (by dsimp [B]; linarith [le_max_left C 0])
  calc
    (μ i n).real {ω | M < ‖X n ω‖}
        ≤ (∫ ω, ‖X n ω‖ ∂(μ i n)) / M := hmk
    _ < B / M := div_lt_div_of_pos_right hCB hM
    _ = δ := by dsimp [M]; field_simp [hB.ne', hδ.ne']

end UniformStochasticOrder

/-! ### Uniform convergence in distribution -/

section UniformInDist

variable {ι : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
variable {E Ω' : Type*} [MeasurableSpace Ω']

/-- Uniform convergence in distribution of `X n` to `Z` across an indexed family of probability
measures `μ : ι → (n : ℕ) → Measure (Ω n)`: for every sequence of model indices `seq : ℕ → ι`,
`X n` under `μ (seq n) n` converges in distribution to `Z` under `P'`. -/
def TendstoUniformlyInDist [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : ι → (n : ℕ) → Measure (Ω n)) [∀ i n, IsProbabilityMeasure (μ i n)]
    (X : (n : ℕ) → Ω n → E) (Z : Ω' → E) (P' : Measure Ω') [IsProbabilityMeasure P'] : Prop :=
  ∀ seq : ℕ → ι, TendstoInDistribution X atTop Z (fun n ↦ μ (seq n) n) P'

theorem tendstoUniformlyInDist_def [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ : ι → (n : ℕ) → Measure (Ω n))
    [∀ i n, IsProbabilityMeasure (μ i n)] (X : (n : ℕ) → Ω n → E)
    (Z : Ω' → E) (P' : Measure Ω') [IsProbabilityMeasure P'] :
    TendstoUniformlyInDist μ X Z P' =
      (∀ seq : ℕ → ι, TendstoInDistribution X atTop Z (fun n ↦ μ (seq n) n) P') := by
  exact propext Iff.rfl

theorem tendstoUniformlyInDist_iff [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : ι → (n : ℕ) → Measure (Ω n)}
    [∀ i n, IsProbabilityMeasure (μ i n)] {X : (n : ℕ) → Ω n → E}
    {Z : Ω' → E} {P' : Measure Ω'} [IsProbabilityMeasure P'] :
    TendstoUniformlyInDist μ X Z P' ↔
      ∀ seq : ℕ → ι, TendstoInDistribution X atTop Z (fun n ↦ μ (seq n) n) P' :=
  Iff.rfl

/-- Reindexing or restricting the model family preserves uniform convergence in distribution. -/
theorem TendstoUniformlyInDist.comp_index {ι' : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : ι → (n : ℕ) → Measure (Ω n)}
    [∀ i n, IsProbabilityMeasure (μ i n)] {X : (n : ℕ) → Ω n → E}
    {Z : Ω' → E} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (h : TendstoUniformlyInDist μ X Z P') (f : ι' → ι) :
    TendstoUniformlyInDist (fun i' ↦ μ (f i')) X Z P' :=
  fun seq ↦ h (fun n ↦ f (seq n))

/-- **Uniform continuous mapping theorem**: composing a uniformly weakly convergent sequence with
a continuous map preserves uniform convergence in distribution. -/
theorem TendstoUniformlyInDist.continuous_comp {F : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [TopologicalSpace F] [MeasurableSpace F]
    [BorelSpace F] {μ : ι → (n : ℕ) → Measure (Ω n)} [∀ i n, IsProbabilityMeasure (μ i n)]
    {X : (n : ℕ) → Ω n → E} {Z : Ω' → E} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {g : E → F} (hg : Continuous g) (h : TendstoUniformlyInDist μ X Z P') :
    TendstoUniformlyInDist μ (fun n ↦ g ∘ X n) (g ∘ Z) P' :=
  fun seq ↦ (h seq).continuous_comp hg

/-- **Uniform Slutsky perturbation theorem**: adding a uniform $o_P(1)$ perturbation preserves
uniform convergence in distribution on a second-countable real seminormed Borel space. -/
theorem TendstoUniformlyInDist.add_isUniformLittleOp
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : ι → (n : ℕ) → Measure (Ω n)} [∀ i n, IsProbabilityMeasure (μ i n)]
    {X Y : (n : ℕ) → Ω n → E} {Z : Ω' → E} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hX : TendstoUniformlyInDist μ X Z P')
    (hYmeas : ∀ i n, AEMeasurable (Y n) (μ i n))
    (hY : IsUniformLittleOp μ (fun _ ↦ 1) Y) :
    TendstoUniformlyInDist μ (fun n ω ↦ X n ω + Y n ω) Z P' := by
  intro seq
  have hXseq := hX seq
  have hXYmeas : ∀ n, AEMeasurable (fun ω ↦ X n ω + Y n ω) (μ (seq n) n) :=
    fun n ↦ (hXseq.forall_aemeasurable n).add (hYmeas (seq n) n)
  have hYprob : TendstoUniformlyInProb μ Y (fun _ _ ↦ 0) := by
    simpa only [IsUniformLittleOp, inv_one, one_smul] using hY
  have hseq := (tendstoUniformlyInProb_iff_forall_seq.mp hYprob) seq
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hXseq hXYmeas fun ε hε ↦ ?_
  have hupper := hseq (ε / 2) (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq, dist_eq_norm, add_sub_cancel_left] at hω
  simp only [Set.mem_ofPred_eq, sub_zero]
  linarith

end UniformInDist

/-! ### Uniform asymptotic equicontinuity and Davidson's uniform convergence theorem -/

section AsymptoticEquicontinuity

variable {ι : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
variable {T : Type*} [PseudoMetricSpace T]

/-- Uniform asymptotic stochastic equicontinuity of a sequence of real-valued stochastic
processes `X n : Ω n → T → ℝ` indexed by a pseudometric space `T` across models `μ i n`. -/
def IsUniformlyAsympEquicontinuous (μ : ι → (n : ℕ) → Measure (Ω n))
    (X : (n : ℕ) → Ω n → T → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η →
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ i : ι,
      (μ i n).real {ω | ∃ s t : T, dist s t < δ ∧ ε < |X n ω s - X n ω t|} < η

theorem isUniformlyAsympEquicontinuous_def (μ : ι → (n : ℕ) → Measure (Ω n))
    (X : (n : ℕ) → Ω n → T → ℝ) :
    IsUniformlyAsympEquicontinuous μ X =
      (∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η →
        ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ i : ι,
          (μ i n).real {ω | ∃ s t : T, dist s t < δ ∧ ε < |X n ω s - X n ω t|} < η) := by
  exact propext Iff.rfl

theorem isUniformlyAsympEquicontinuous_iff {μ : ι → (n : ℕ) → Measure (Ω n)}
    {X : (n : ℕ) → Ω n → T → ℝ} :
    IsUniformlyAsympEquicontinuous μ X ↔
      ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η →
        ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ i : ι,
          (μ i n).real {ω | ∃ s t : T, dist s t < δ ∧ ε < |X n ω s - X n ω t|} < η :=
  Iff.rfl

/-- Negation preserves uniform asymptotic stochastic equicontinuity. -/
theorem IsUniformlyAsympEquicontinuous.neg {μ : ι → (n : ℕ) → Measure (Ω n)}
    {X : (n : ℕ) → Ω n → T → ℝ} (h : IsUniformlyAsympEquicontinuous μ X) :
    IsUniformlyAsympEquicontinuous μ (fun n ω t ↦ -X n ω t) := by
  intro ε hε η hη
  obtain ⟨δ, hδ, N, hN⟩ := h ε hε η hη
  refine ⟨δ, hδ, N, fun n hn i ↦ ?_⟩
  have hset : {ω : Ω n | ∃ s t : T, dist s t < δ ∧ ε < |-X n ω s - -X n ω t|} =
      {ω : Ω n | ∃ s t : T, dist s t < δ ∧ ε < |X n ω s - X n ω t|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, show ∀ a b : ℝ, -a - -b = -(a - b) by intros; ring, abs_neg]
  rw [hset]
  exact hN n hn i

/-- Addition preserves uniform asymptotic stochastic equicontinuity for families of finite
measures. -/
theorem IsUniformlyAsympEquicontinuous.add {μ : ι → (n : ℕ) → Measure (Ω n)}
    [∀ i n, IsFiniteMeasure (μ i n)] {X Y : (n : ℕ) → Ω n → T → ℝ}
    (hX : IsUniformlyAsympEquicontinuous μ X) (hY : IsUniformlyAsympEquicontinuous μ Y) :
    IsUniformlyAsympEquicontinuous μ (fun n ω t ↦ X n ω t + Y n ω t) := by
  intro ε hε η hη
  obtain ⟨δ₁, hδ₁, N₁, hN₁⟩ := hX (ε / 2) (half_pos hε) (η / 2) (half_pos hη)
  obtain ⟨δ₂, hδ₂, N₂, hN₂⟩ := hY (ε / 2) (half_pos hε) (η / 2) (half_pos hη)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max N₁ N₂, fun n hn i ↦ ?_⟩
  have hsub :
      {ω : Ω n | ∃ s t : T, dist s t < min δ₁ δ₂ ∧
        ε < |(X n ω s + Y n ω s) - (X n ω t + Y n ω t)|} ⊆
      {ω : Ω n | ∃ s t : T, dist s t < δ₁ ∧ ε / 2 < |X n ω s - X n ω t|} ∪
      {ω : Ω n | ∃ s t : T, dist s t < δ₂ ∧ ε / 2 < |Y n ω s - Y n ω t|} := by
    rintro ω ⟨s, t, hdist, hlt⟩
    have hd₁ : dist s t < δ₁ := hdist.trans_le (min_le_left _ _)
    have hd₂ : dist s t < δ₂ := hdist.trans_le (min_le_right _ _)
    have htri : |(X n ω s + Y n ω s) - (X n ω t + Y n ω t)| ≤
        |X n ω s - X n ω t| + |Y n ω s - Y n ω t| := by
      rw [show (X n ω s + Y n ω s) - (X n ω t + Y n ω t) =
        (X n ω s - X n ω t) + (Y n ω s - Y n ω t) by ring]
      exact abs_add_le _ _
    by_cases h1 : ε / 2 < |X n ω s - X n ω t|
    · exact Or.inl ⟨s, t, hd₁, h1⟩
    · exact Or.inr ⟨s, t, hd₂, by linarith⟩
  calc
    (μ i n).real {ω | ∃ s t : T, dist s t < min δ₁ δ₂ ∧
        ε < |(X n ω s + Y n ω s) - (X n ω t + Y n ω t)|}
        ≤ (μ i n).real ({ω | ∃ s t : T, dist s t < δ₁ ∧ ε / 2 < |X n ω s - X n ω t|} ∪
            {ω | ∃ s t : T, dist s t < δ₂ ∧ ε / 2 < |Y n ω s - Y n ω t|}) :=
          measureReal_mono hsub
    _ ≤ (μ i n).real {ω | ∃ s t : T, dist s t < δ₁ ∧ ε / 2 < |X n ω s - X n ω t|} +
          (μ i n).real {ω | ∃ s t : T, dist s t < δ₂ ∧ ε / 2 < |Y n ω s - Y n ω t|} :=
          measureReal_union_le _ _
    _ < η / 2 + η / 2 := add_lt_add (hN₁ n (le_of_max_le_left hn) i)
          (hN₂ n (le_of_max_le_right hn) i)
    _ = η := add_halves η

/-- Subtraction preserves uniform asymptotic stochastic equicontinuity for families of finite
measures. -/
theorem IsUniformlyAsympEquicontinuous.sub {μ : ι → (n : ℕ) → Measure (Ω n)}
    [∀ i n, IsFiniteMeasure (μ i n)] {X Y : (n : ℕ) → Ω n → T → ℝ}
    (hX : IsUniformlyAsympEquicontinuous μ X) (hY : IsUniformlyAsympEquicontinuous μ Y) :
    IsUniformlyAsympEquicontinuous μ (fun n ω t ↦ X n ω t - Y n ω t) := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

/-- **Davidson's uniform convergence theorem (pointwise + equicontinuity implies uniform)**:
on a totally bounded pseudometric space `T`, if `X n` is uniformly asymptotically
equicontinuous and converges pointwise uniformly in probability to `0`, then the event that
`∃ t : T, ε < |X n ω t|` has uniformly vanishing probability. -/
theorem tendstoUniformlyInProb_sup_of_asympEquicontinuous
    {μ : ι → (n : ℕ) → Measure (Ω n)} [∀ i n, IsFiniteMeasure (μ i n)]
    {X : (n : ℕ) → Ω n → T → ℝ}
    (hT : TotallyBounded (Set.univ : Set T))
    (heq : IsUniformlyAsympEquicontinuous μ X)
    (hpt : ∀ t : T, TendstoUniformlyInProb μ (fun n ω ↦ X n ω t) (fun _ _ ↦ 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η →
      ∃ N : ℕ, ∀ n ≥ N, ∀ i : ι, (μ i n).real {ω | ∃ t : T, ε < |X n ω t|} < η := by
  intro ε hε η hη
  obtain ⟨δ, hδ, N₁, hN₁⟩ := heq (ε / 2) (half_pos hε) (η / 2) (half_pos hη)
  obtain ⟨F, hF_fin, hF_cov⟩ := Metric.totallyBounded_iff.mp hT δ hδ
  classical
  let sF : Finset T := hF_fin.toFinset
  by_cases hEmpty : sF = ∅
  · refine ⟨0, fun n _ i ↦ ?_⟩
    have hset : {ω : Ω n | ∃ t : T, ε < |X n ω t|} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro t
      have ht : t ∈ ⋃ y ∈ F, Metric.ball y δ := hF_cov (Set.mem_univ t)
      rw [Set.mem_iUnion₂] at ht
      obtain ⟨y, hy, -⟩ := ht
      have hy' : y ∈ sF := hF_fin.mem_toFinset.mpr hy
      simp [hEmpty] at hy'
    rw [hset, measureReal_empty]
    exact hη
  · have hsF_ne : sF.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
    have hcard_pos : 0 < (sF.card : ℝ) := Nat.cast_pos.mpr hsF_ne.card_pos
    have hηF : 0 < η / (2 * (sF.card : ℝ)) := div_pos hη (by positivity)
    have hpt_each : ∀ c : T, ∃ Nc : ℕ, ∀ n ≥ Nc, ∀ i : ι,
        (μ i n).real {ω | ε / 2 < |X n ω c|} < η / (2 * (sF.card : ℝ)) := fun c ↦ by
      simpa only [sub_zero, Real.norm_eq_abs] using hpt c (ε / 2) (half_pos hε) _ hηF
    choose Nc hNc using hpt_each
    let N : ℕ := max N₁ (sF.sup Nc)
    refine ⟨N, fun n hn i ↦ ?_⟩
    have hsub : {ω : Ω n | ∃ t : T, ε < |X n ω t|} ⊆
        {ω : Ω n | ∃ s t : T, dist s t < δ ∧ ε / 2 < |X n ω s - X n ω t|} ∪
        ⋃ c ∈ sF, {ω : Ω n | ε / 2 < |X n ω c|} := by
      rintro ω ⟨t, ht⟩
      have htcov : t ∈ ⋃ y ∈ F, Metric.ball y δ := hF_cov (Set.mem_univ t)
      rw [Set.mem_iUnion₂] at htcov
      obtain ⟨c, hcF, hdist⟩ := htcov
      rw [Metric.mem_ball] at hdist
      have hc : c ∈ sF := hF_fin.mem_toFinset.mpr hcF
      have htri : |X n ω t| ≤ |X n ω t - X n ω c| + |X n ω c| := by
        simpa [sub_add_cancel] using abs_add_le (X n ω t - X n ω c) (X n ω c)
      by_cases h1 : ε / 2 < |X n ω t - X n ω c|
      · exact Or.inl ⟨t, c, hdist, h1⟩
      · refine Or.inr ?_
        rw [Set.mem_iUnion₂]
        exact ⟨c, hc, Set.mem_ofPred_eq.mpr (by linarith)⟩
    have hsum_le :
        (μ i n).real (⋃ c ∈ sF, {ω : Ω n | ε / 2 < |X n ω c|}) ≤
          ∑ c ∈ sF, (μ i n).real {ω : Ω n | ε / 2 < |X n ω c|} :=
      measureReal_biUnion_finset_le sF _
    have hsum_lt :
        ∑ c ∈ sF, (μ i n).real {ω : Ω n | ε / 2 < |X n ω c|} ≤ η / 2 := by
      have hle : ∑ c ∈ sF, (μ i n).real {ω : Ω n | ε / 2 < |X n ω c|} ≤
          ∑ _c ∈ sF, (η / (2 * (sF.card : ℝ))) := by
        refine Finset.sum_le_sum fun c hc ↦ (hNc c n ?_ i).le
        exact (Finset.le_sup (f := Nc) hc).trans (le_of_max_le_right hn)
      calc
        ∑ c ∈ sF, (μ i n).real {ω : Ω n | ε / 2 < |X n ω c|}
            ≤ ∑ _c ∈ sF, (η / (2 * (sF.card : ℝ))) := hle
        _ = (sF.card : ℝ) * (η / (2 * (sF.card : ℝ))) := by simp
        _ = η / 2 := by field_simp [hcard_pos.ne']
    calc
      (μ i n).real {ω | ∃ t : T, ε < |X n ω t|}
          ≤ (μ i n).real ({ω | ∃ s t : T, dist s t < δ ∧ ε / 2 < |X n ω s - X n ω t|} ∪
              ⋃ c ∈ sF, {ω | ε / 2 < |X n ω c|}) := measureReal_mono hsub
      _ ≤ (μ i n).real {ω | ∃ s t : T, dist s t < δ ∧ ε / 2 < |X n ω s - X n ω t|} +
            (μ i n).real (⋃ c ∈ sF, {ω | ε / 2 < |X n ω c|}) := measureReal_union_le _ _
      _ < η / 2 + η / 2 := add_lt_add_of_lt_of_le (hN₁ n (le_of_max_le_left hn) i)
            (hsum_le.trans hsum_lt)
      _ = η := add_halves η

/-- **Supremum corollary of Davidson's uniform convergence theorem**: when each sample path
`t ↦ |X n ω t|` is bounded above, uniform asymptotic equicontinuity and pointwise uniform
convergence in probability imply that `sSup (Set.range (fun t ↦ |X n ω t|))` converges
uniformly in probability to `0`. -/
theorem tendstoUniformlyInProb_sSup_of_asympEquicontinuous
    {μ : ι → (n : ℕ) → Measure (Ω n)} [∀ i n, IsFiniteMeasure (μ i n)]
    {X : (n : ℕ) → Ω n → T → ℝ}
    (hT : TotallyBounded (Set.univ : Set T))
    (heq : IsUniformlyAsympEquicontinuous μ X)
    (hpt : ∀ t : T, TendstoUniformlyInProb μ (fun n ω ↦ X n ω t) (fun _ _ ↦ 0))
    (hbdd : ∀ n ω, BddAbove (Set.range (fun t : T ↦ |X n ω t|))) :
    TendstoUniformlyInProb μ (fun n ω ↦ sSup (Set.range (fun t : T ↦ |X n ω t|)))
      (fun _ _ ↦ 0) := by
  have hsup := tendstoUniformlyInProb_sup_of_asympEquicontinuous hT heq hpt
  intro ε hε δ hδ
  obtain ⟨N, hN⟩ := hsup ε hε δ hδ
  refine ⟨N, fun n hn i ↦ ?_⟩
  have hset :
      {ω : Ω n | ε < ‖sSup (Set.range (fun t : T ↦ |X n ω t|)) - 0‖} =
      {ω : Ω n | ∃ t : T, ε < |X n ω t|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs]
    rcases isEmpty_or_nonempty T with hEmp | hNe
    · simp [Set.range_eq_empty, not_lt.mpr hε.le]
    · obtain ⟨t₀⟩ := hNe
      have hnn : 0 ≤ sSup (Set.range (fun t : T ↦ |X n ω t|)) :=
        (abs_nonneg (X n ω t₀)).trans (le_csSup (hbdd n ω) ⟨t₀, rfl⟩)
      rw [abs_of_nonneg hnn, lt_csSup_iff (hbdd n ω) ⟨|X n ω t₀|, t₀, rfl⟩]
      simp
  rw [hset]
  exact hN n hn i

end AsymptoticEquicontinuity

/-! ### Uniform integrability and uniform Vitali convergence -/

section UniformIntegrability

variable {ι : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- Uniform integrability of a sequence of real-valued random variables `Y n` across all sample
sizes `n : ℕ` and all models `i : ι`. -/
def IsUniformlyIntegrable (μ : ι → (n : ℕ) → Measure (Ω n))
    (Y : (n : ℕ) → Ω n → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ∀ i : ι,
    ∫ ω in {ω | B < |Y n ω|}, |Y n ω| ∂(μ i n) < η

theorem isUniformlyIntegrable_def (μ : ι → (n : ℕ) → Measure (Ω n))
    (Y : (n : ℕ) → Ω n → ℝ) :
    IsUniformlyIntegrable μ Y =
      (∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ∀ i : ι,
        ∫ ω in {ω | B < |Y n ω|}, |Y n ω| ∂(μ i n) < η) := by
  exact propext Iff.rfl

theorem isUniformlyIntegrable_iff {μ : ι → (n : ℕ) → Measure (Ω n)}
    {Y : (n : ℕ) → Ω n → ℝ} :
    IsUniformlyIntegrable μ Y ↔
      ∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ∀ i : ι,
        ∫ ω in {ω | B < |Y n ω|}, |Y n ω| ∂(μ i n) < η :=
  Iff.rfl

/-- **Uniform Vitali convergence theorem**: if `Y n` is integrable, uniformly integrable across
`(i, n)`, and converges uniformly in probability to `0`, then `∫ ω, |Y n ω| ∂(μ i n)` converges
uniformly to `0`. -/
theorem tendsto_integral_abs_zero_of_isUniformlyIntegrable
    {μ : ι → (n : ℕ) → Measure (Ω n)} [∀ i n, IsProbabilityMeasure (μ i n)]
    {Y : (n : ℕ) → Ω n → ℝ}
    (hint : ∀ i n, Integrable (Y n) (μ i n))
    (hui : IsUniformlyIntegrable μ Y)
    (hprob : TendstoUniformlyInProb μ Y (fun _ _ ↦ 0)) :
    ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n ≥ N, ∀ i : ι,
      ∫ ω, |Y n ω| ∂(μ i n) < η := by
  intro η hη
  obtain ⟨B, hB, hBint⟩ := hui (η / 3) (by positivity)
  let ε : ℝ := η / 3
  have hε : 0 < ε := by positivity
  obtain ⟨N, hN⟩ := hprob ε hε (η / (3 * B)) (by positivity)
  refine ⟨N, fun n hn i ↦ ?_⟩
  have habs_int : Integrable (fun ω ↦ |Y n ω|) (μ i n) := (hint i n).abs
  have habs_meas : AEMeasurable (fun ω ↦ |Y n ω|) (μ i n) := habs_int.aemeasurable
  let A : Set (Ω n) := {ω | B < |Y n ω|}
  let E : Set (Ω n) := {ω | ε < |Y n ω|}
  have hA_meas : NullMeasurableSet A (μ i n) :=
    nullMeasurableSet_lt aemeasurable_const habs_meas
  have hE_meas : NullMeasurableSet E (μ i n) :=
    nullMeasurableSet_lt aemeasurable_const habs_meas
  have hE_res : NullMeasurableSet E ((μ i n).restrict Aᶜ) :=
    hE_meas.mono_ac Measure.restrict_le_self.absolutelyContinuous
  have hsplit1 :
      ∫ ω, |Y n ω| ∂(μ i n) =
        (∫ ω in A, |Y n ω| ∂(μ i n)) + ∫ ω in Aᶜ, |Y n ω| ∂(μ i n) :=
    (integral_add_compl₀ hA_meas habs_int).symm
  have hsplit2 :
      ∫ ω in Aᶜ, |Y n ω| ∂(μ i n) =
        (∫ ω in E, |Y n ω| ∂((μ i n).restrict Aᶜ)) +
        ∫ ω in Eᶜ, |Y n ω| ∂((μ i n).restrict Aᶜ) :=
    (integral_add_compl₀ hE_res habs_int.integrableOn).symm
  have hres_E : ((μ i n).restrict Aᶜ).restrict E = (μ i n).restrict (Aᶜ ∩ E) := by
    rw [Measure.restrict_restrict₀ hE_res, Set.inter_comm]
  have hres_Ec : ((μ i n).restrict Aᶜ).restrict Eᶜ = (μ i n).restrict (Aᶜ ∩ Eᶜ) := by
    rw [Measure.restrict_restrict₀ hE_res.compl, Set.inter_comm]
  have hbound_E : ∫ ω in Aᶜ ∩ E, |Y n ω| ∂(μ i n) < η / 3 := by
    have hle1 : ∫ ω in Aᶜ ∩ E, |Y n ω| ∂(μ i n) ≤ ∫ _ in Aᶜ ∩ E, B ∂(μ i n) := by
      refine setIntegral_mono_on₀ habs_int.integrableOn integrableOn_const
        (hA_meas.compl.inter hE_meas) fun ω hω ↦ ?_
      exact not_lt.mp hω.1
    have hconst : ∫ _ in Aᶜ ∩ E, B ∂(μ i n) = B * (μ i n).real (Aᶜ ∩ E) := by
      simp [mul_comm]
    have hprobE : (μ i n).real E < η / (3 * B) := by
      simpa only [E, sub_zero, Real.norm_eq_abs] using hN n hn i
    have hmono : (μ i n).real (Aᶜ ∩ E) ≤ (μ i n).real E :=
      measureReal_mono Set.inter_subset_right
    calc
      ∫ ω in Aᶜ ∩ E, |Y n ω| ∂(μ i n)
          ≤ B * (μ i n).real (Aᶜ ∩ E) := hle1.trans_eq hconst
      _ ≤ B * (μ i n).real E := mul_le_mul_of_nonneg_left hmono hB.le
      _ < B * (η / (3 * B)) := mul_lt_mul_of_pos_left hprobE hB
      _ = η / 3 := by field_simp [hB.ne']
  have hbound_Ec : ∫ ω in Aᶜ ∩ Eᶜ, |Y n ω| ∂(μ i n) ≤ η / 3 := by
    have hle1 : ∫ ω in Aᶜ ∩ Eᶜ, |Y n ω| ∂(μ i n) ≤ ∫ _ in Aᶜ ∩ Eᶜ, ε ∂(μ i n) := by
      refine setIntegral_mono_on₀ habs_int.integrableOn integrableOn_const
        (hA_meas.compl.inter hE_meas.compl) fun ω hω ↦ ?_
      exact not_lt.mp hω.2
    have hconst : ∫ _ in Aᶜ ∩ Eᶜ, ε ∂(μ i n) = ε * (μ i n).real (Aᶜ ∩ Eᶜ) := by
      simp [mul_comm]
    have hle2 : ε * (μ i n).real (Aᶜ ∩ Eᶜ) ≤ ε * 1 :=
      mul_le_mul_of_nonneg_left measureReal_le_one hε.le
    simpa [ε] using (hle1.trans_eq hconst).trans hle2
  have hbound_A : ∫ ω in A, |Y n ω| ∂(μ i n) < η / 3 := hBint n i
  rw [hsplit1, hsplit2, hres_E, hres_Ec]
  linarith

/-- **Uniform $L^{1+\delta}$ sufficiency criterion**: a uniform bound on
`∫ ω, |Y n ω| ^ (1 + δ) ∂(μ i n)` for some `δ > 0` implies uniform integrability of `Y`. -/
theorem isUniformlyIntegrable_of_uniform_Lp_bound
    {μ : ι → (n : ℕ) → Measure (Ω n)} {Y : (n : ℕ) → Ω n → ℝ}
    {δ : ℝ} (hδ : 0 < δ)
    (hint : ∀ i n, Integrable (fun ω ↦ |Y n ω| ^ (1 + δ)) (μ i n))
    (hbdd : ∃ C : ℝ, ∀ i n, ∫ ω, |Y n ω| ^ (1 + δ) ∂(μ i n) ≤ C) :
    IsUniformlyIntegrable μ Y := by
  obtain ⟨C, hC⟩ := hbdd
  intro η hη
  let K : ℝ := max C 0 + 1
  have hK : 0 < K := by positivity
  let B : ℝ := (K / η) ^ δ⁻¹
  have hB : 0 < B := Real.rpow_pos_of_pos (div_pos hK hη) _
  have hBpow : B ^ δ = K / η := by
    dsimp [B]
    rw [← Real.rpow_mul (div_pos hK hη).le, inv_mul_cancel₀ hδ.ne', Real.rpow_one]
  refine ⟨B, hB, fun n i ↦ ?_⟩
  let A : Set (Ω n) := {ω | B < |Y n ω|}
  have hp_pos : 0 < 1 + δ := by linarith
  have habs_aem : AEMeasurable (fun ω ↦ |Y n ω|) (μ i n) := by
    have hcont : Continuous (fun x : ℝ ↦ x ^ (1 + δ)⁻¹) :=
      Real.continuous_rpow_const (inv_nonneg.mpr hp_pos.le)
    have hcomp := hcont.measurable.comp_aemeasurable (hint i n).aemeasurable
    have heq : (fun ω ↦ (|Y n ω| ^ (1 + δ)) ^ (1 + δ)⁻¹) = fun ω ↦ |Y n ω| := by
      ext ω
      rw [← Real.rpow_mul (abs_nonneg _), mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]
    simpa only [Function.comp_def, heq] using hcomp
  have hA_meas : NullMeasurableSet A (μ i n) :=
    nullMeasurableSet_lt aemeasurable_const habs_aem
  have hdom : ∀ ω ∈ A, |Y n ω| ≤ B ^ (-δ) * |Y n ω| ^ (1 + δ) := by
    intro ω hω
    have hy : 0 < |Y n ω| := hB.trans hω
    have h1 : B ^ δ ≤ |Y n ω| ^ δ := Real.rpow_le_rpow hB.le (le_of_lt hω) hδ.le
    have h2 : B ^ δ * |Y n ω| ≤ |Y n ω| ^ (1 + δ) := by
      calc
        B ^ δ * |Y n ω| ≤ |Y n ω| ^ δ * |Y n ω| :=
          mul_le_mul_of_nonneg_right h1 hy.le
        _ = |Y n ω| ^ (1 + δ) := by
          rw [Real.rpow_add hy, Real.rpow_one, mul_comm]
    have hBδ_pos : 0 < B ^ δ := Real.rpow_pos_of_pos hB δ
    rw [Real.rpow_neg hB.le, ← div_eq_inv_mul, le_div_iff₀' hBδ_pos]
    exact h2
  have hint_rhs : IntegrableOn (fun ω ↦ B ^ (-δ) * |Y n ω| ^ (1 + δ)) A (μ i n) :=
    ((hint i n).const_mul (B ^ (-δ))).integrableOn
  have hint_lhs : IntegrableOn (fun ω ↦ |Y n ω|) A (μ i n) := by
    refine hint_rhs.mono' habs_aem.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem₀ hA_meas] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    exact hdom ω hω
  have hle1 : ∫ ω in A, |Y n ω| ∂(μ i n) ≤
      ∫ ω in A, B ^ (-δ) * |Y n ω| ^ (1 + δ) ∂(μ i n) :=
    setIntegral_mono_on₀ hint_lhs hint_rhs hA_meas hdom
  have hle2 : ∫ ω in A, |Y n ω| ^ (1 + δ) ∂(μ i n) ≤
      ∫ ω, |Y n ω| ^ (1 + δ) ∂(μ i n) :=
    setIntegral_le_integral (hint i n) (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hCK : C < K := by dsimp [K]; linarith [le_max_left C 0]
  have hBneg : B ^ (-δ) = η / K := by
    rw [Real.rpow_neg hB.le, hBpow, inv_div]
  calc
    ∫ ω in A, |Y n ω| ∂(μ i n)
        ≤ B ^ (-δ) * ∫ ω in A, |Y n ω| ^ (1 + δ) ∂(μ i n) := by
          simpa only [integral_const_mul] using hle1
    _ ≤ B ^ (-δ) * ∫ ω, |Y n ω| ^ (1 + δ) ∂(μ i n) :=
          mul_le_mul_of_nonneg_left hle2 (Real.rpow_nonneg hB.le _)
    _ ≤ B ^ (-δ) * C :=
          mul_le_mul_of_nonneg_left (hC i n) (Real.rpow_nonneg hB.le _)
    _ < B ^ (-δ) * K :=
          mul_lt_mul_of_pos_left hCK (Real.rpow_pos_of_pos hB _)
    _ = η := by rw [hBneg]; field_simp [hK.ne']

end UniformIntegrability

/-! ### Non-degenerate intended-domain witnesses and sharpness -/

section Witnesses

private lemma isProbabilityMeasure_volume_restrict_Icc_unit (θ : ℝ) :
    IsProbabilityMeasure (volume.restrict (Set.Icc θ (θ + 1))) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private lemma volume_restrict_Icc_unit_ne_of_lt {a b : ℝ} (hab : a < b) (hba : b ≤ a + 1) :
    volume.restrict (Set.Icc a (a + 1)) ≠ volume.restrict (Set.Icc b (b + 1)) := by
  intro heq
  have h1 := congr_arg (fun m : Measure ℝ ↦ m (Set.Icc a b)) heq
  have hleft : volume.restrict (Set.Icc a (a + 1)) (Set.Icc a b) = ENNReal.ofReal (b - a) := by
    rw [Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc le_rfl hba), Real.volume_Icc]
  have hright : volume.restrict (Set.Icc b (b + 1)) (Set.Icc a b) = 0 := by
    rw [Measure.restrict_apply measurableSet_Icc]
    have hinter : Set.Icc a b ∩ Set.Icc b (b + 1) = {b} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨_, hx1⟩, ⟨hx2, _⟩⟩; linarith
      · rintro rfl; exact ⟨⟨hab.le, le_rfl⟩, ⟨le_rfl, by linarith⟩⟩
    rw [hinter, Real.volume_singleton]
  rw [hleft, hright] at h1
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' h1

private lemma exists_uniformStochasticOrder_witness_aux
    (μ : Set.Icc (0 : ℝ) 1 → ℕ → Measure ℝ) [∀ θ n, IsProbabilityMeasure (μ θ n)]
    (P' : Measure ℝ) [IsProbabilityMeasure P']
    (hμ : ∀ θ n, μ θ n = volume.restrict (Set.Icc (θ : ℝ) ((θ : ℝ) + 1))) :
    let X : ℕ → ℝ → ℝ := fun n ω ↦ (n + 1 : ℝ)⁻¹ * ω
    (∀ θ₁ θ₂ : Set.Icc (0 : ℝ) 1, θ₁ ≠ θ₂ → μ θ₁ 0 ≠ μ θ₂ 0) ∧
    TendstoUniformlyInProb μ X (fun _ _ ↦ 0) ∧
    IsUniformLittleOp μ (fun _ ↦ 1) X ∧
    IsUniformBigOp μ (fun n ↦ (n + 1 : ℝ)⁻¹) X ∧
    IsUniformlyIntegrable μ X ∧
    TendstoUniformlyInDist μ X (fun _ : ℝ ↦ (0 : ℝ)) P' := by
  intro X
  have hdist : ∀ θ₁ θ₂ : Set.Icc (0 : ℝ) 1, θ₁ ≠ θ₂ → μ θ₁ 0 ≠ μ θ₂ 0 := by
    intro θ₁ θ₂ hne
    rw [hμ θ₁ 0, hμ θ₂ 0]
    have hval : (θ₁ : ℝ) ≠ (θ₂ : ℝ) := fun h ↦ hne (Subtype.ext h)
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · exact volume_restrict_Icc_unit_ne_of_lt hlt (by linarith [θ₁.2.1, θ₂.2.2])
    · exact (volume_restrict_Icc_unit_ne_of_lt hgt (by linarith [θ₂.2.1, θ₁.2.2])).symm
  have hae_bound (θ : Set.Icc (0 : ℝ) 1) (n : ℕ) :
      ∀ᵐ ω ∂(μ θ n), |ω| ≤ 2 := by
    rw [hμ θ n]
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ω hω
    rw [abs_le]
    constructor <;> linarith [hω.1, hω.2, θ.2.1, θ.2.2]
  have hint_norm (θ : Set.Icc (0 : ℝ) 1) (n : ℕ) :
      Integrable (fun ω ↦ ‖X n ω - 0‖) (μ θ n) := by
    refine Integrable.of_bound (by fun_prop) (2 : ℝ) ?_
    filter_upwards [hae_bound θ n] with ω hω
    have hinv : (n + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    simp only [X, sub_zero, Real.norm_eq_abs, abs_abs, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1))]
    nlinarith [abs_nonneg ω]
  have htip : TendstoUniformlyInProb μ X (fun _ _ ↦ 0) := by
    refine tendstoUniformlyInProb_of_tendsto_integral_norm hint_norm fun δ hδ ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
    refine ⟨N, fun n hn θ ↦ ?_⟩
    have hle : ∫ ω, ‖X n ω - 0‖ ∂(μ θ n) ≤ ∫ _ : ℝ, (n + 1 : ℝ)⁻¹ * 2 ∂(μ θ n) := by
      refine integral_mono_ae (hint_norm θ n) (integrable_const _) ?_
      filter_upwards [hae_bound θ n] with ω hω
      simp only [X, sub_zero, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1))]
      exact mul_le_mul_of_nonneg_left hω (inv_nonneg.mpr (by positivity))
    have hconst : ∫ _ : ℝ, (n + 1 : ℝ)⁻¹ * 2 ∂(μ θ n) = 2 / ((n : ℝ) + 1) := by
      simp [integral_const, probReal_univ, div_eq_inv_mul]
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlt : 2 / ((n : ℝ) + 1) < δ := by
      rw [div_lt_iff₀ hn_pos]
      have hN' : 2 / δ < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
      rw [div_lt_iff₀ hδ] at hN'
      linarith
    exact (hle.trans_eq hconst).trans_lt hlt
  have hlo : IsUniformLittleOp μ (fun _ ↦ 1) X := by
    simpa only [IsUniformLittleOp, inv_one, one_smul] using htip
  have hbo : IsUniformBigOp μ (fun n ↦ (n + 1 : ℝ)⁻¹) X := by
    intro δ hδ
    refine ⟨2, by norm_num, 0, fun n _ θ ↦ ?_⟩
    have hne : (n + 1 : ℝ) ≠ 0 := by positivity
    have hzero : μ θ n {ω | 2 < ‖((n + 1 : ℝ)⁻¹)⁻¹ • X n ω‖} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae_bound θ n] with ω hω
      simp only [X, inv_inv, smul_eq_mul, mul_inv_cancel_left₀ hne, Real.norm_eq_abs, not_lt]
      exact hω
    rw [Measure.real, hzero, ENNReal.toReal_zero]
    exact hδ
  have hae_sq (θ : Set.Icc (0 : ℝ) 1) (n : ℕ) :
      ∀ᵐ ω ∂(μ θ n), |X n ω| ^ ((1 : ℝ) + 1) ≤ 4 := by
    filter_upwards [hae_bound θ n] with ω hω
    have hinv : (n + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have habs : |X n ω| ≤ 2 := by
      simp only [X, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1))]
      nlinarith [abs_nonneg ω]
    have hpow : |X n ω| ^ ((1 : ℝ) + 1) = |X n ω| ^ (2 : ℕ) := by norm_num
    rw [hpow]
    nlinarith [abs_nonneg (X n ω)]
  have hint_sq (θ : Set.Icc (0 : ℝ) 1) (n : ℕ) :
      Integrable (fun ω ↦ |X n ω| ^ ((1 : ℝ) + 1)) (μ θ n) := by
    refine Integrable.of_bound (by fun_prop) (4 : ℝ) ?_
    filter_upwards [hae_sq θ n] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hω
  have hui : IsUniformlyIntegrable μ X := by
    refine isUniformlyIntegrable_of_uniform_Lp_bound (δ := 1) one_pos hint_sq ⟨4, fun θ n ↦ ?_⟩
    have hle : ∫ ω, |X n ω| ^ ((1 : ℝ) + 1) ∂(μ θ n) ≤ ∫ _ : ℝ, (4 : ℝ) ∂(μ θ n) :=
      integral_mono_ae (hint_sq θ n) (integrable_const _) (hae_sq θ n)
    simpa [integral_const, probReal_univ] using hle
  have hdist0 : TendstoUniformlyInDist μ (fun _ _ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (0 : ℝ)) P' := by
    intro seq
    refine ⟨fun _ ↦ aemeasurable_const, aemeasurable_const, ?_⟩
    have hmap (n : ℕ) : (μ (seq n) n).map (fun _ : ℝ ↦ (0 : ℝ)) = Measure.dirac 0 := by
      rw [Measure.map_const, measure_univ, one_smul]
    have hmap' : P'.map (fun _ : ℝ ↦ (0 : ℝ)) = Measure.dirac 0 := by
      rw [Measure.map_const, measure_univ, one_smul]
    have heq : (fun n ↦ (⟨(μ (seq n) n).map (fun _ : ℝ ↦ (0 : ℝ)), inferInstance⟩ :
        ProbabilityMeasure ℝ)) = fun _ ↦ ⟨P'.map (fun _ : ℝ ↦ (0 : ℝ)), inferInstance⟩ := by
      funext n
      ext1
      simp [hmap, hmap']
    rw [heq]
    exact tendsto_const_nhds
  have hdistX : TendstoUniformlyInDist μ X (fun _ : ℝ ↦ (0 : ℝ)) P' := by
    have hadd := hdist0.add_isUniformLittleOp (fun _ _ ↦ by fun_prop) hlo
    simpa only [zero_add] using hadd
  exact ⟨hdist, htip, hlo, hbo, hui, hdistX⟩

/-- Non-degenerate intended-domain witness: the uncountable family of continuous uniform
distributions `μ θ n = volume.restrict (Set.Icc θ (θ + 1))` for `θ ∈ [0, 1]` and the rescaled
coordinate process `X n ω = (n + 1 : ℝ)⁻¹ * ω` jointly satisfy uniform convergence in
probability, uniform $o_P(1)$, uniform $O_P((n + 1)^{-1})$, uniform integrability, and uniform
weak convergence to `0`, while the measures `μ θ 0` are pairwise distinct across `θ ∈ [0, 1]`. -/
theorem exists_uniformStochasticOrder_witness :
    ∃ (μ : Set.Icc (0 : ℝ) 1 → ℕ → Measure ℝ) (_ : ∀ θ n, IsProbabilityMeasure (μ θ n))
      (P' : Measure ℝ) (_ : IsProbabilityMeasure P') (X : ℕ → ℝ → ℝ),
      (∀ θ₁ θ₂ : Set.Icc (0 : ℝ) 1, θ₁ ≠ θ₂ → μ θ₁ 0 ≠ μ θ₂ 0) ∧
      TendstoUniformlyInProb μ X (fun _ _ ↦ 0) ∧
      IsUniformLittleOp μ (fun _ ↦ 1) X ∧
      IsUniformBigOp μ (fun n ↦ (n + 1 : ℝ)⁻¹) X ∧
      IsUniformlyIntegrable μ X ∧
      TendstoUniformlyInDist μ X (fun _ : ℝ ↦ (0 : ℝ)) P' := by
  let μ : Set.Icc (0 : ℝ) 1 → ℕ → Measure ℝ :=
    fun θ _ ↦ volume.restrict (Set.Icc (θ : ℝ) ((θ : ℝ) + 1))
  have hprob : ∀ θ n, IsProbabilityMeasure (μ θ n) :=
    fun θ _ ↦ isProbabilityMeasure_volume_restrict_Icc_unit θ.1
  let P' : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hP' : IsProbabilityMeasure P' := by
    simpa [P'] using isProbabilityMeasure_volume_restrict_Icc_unit 0
  exact ⟨μ, hprob, P', hP', fun n ω ↦ (n + 1 : ℝ)⁻¹ * ω,
    @exists_uniformStochasticOrder_witness_aux μ hprob P' hP' (fun _ _ ↦ rfl)⟩

/-- **Sharpness witness for uniform Vitali convergence**: on the unit interval `[0, 1]` with
Lebesgue measure, the spike sequence `Y n = (n + 1) * 1_{[0, (n + 1)⁻¹]}` is integrable and
converges uniformly in probability to `0`, yet has constant $L^1$ norm `1` and fails uniform
integrability. -/
theorem exists_tendstoUniformlyInProb_not_isUniformlyIntegrable_witness :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (Y : ℕ → ℝ → ℝ),
      (∀ n, Integrable (Y n) P) ∧
      TendstoUniformlyInProb (fun (_ : Unit) _ ↦ P) Y (fun _ _ ↦ 0) ∧
      (∀ n, ∫ ω, |Y n ω| ∂P = 1) ∧
      ¬ IsUniformlyIntegrable (fun (_ : Unit) _ ↦ P) Y := by
  let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure P := by
    simpa [P] using isProbabilityMeasure_volume_restrict_Icc_unit 0
  let s : ℕ → Set ℝ := fun n ↦ Set.Icc (0 : ℝ) ((n + 1 : ℝ)⁻¹)
  let Y : ℕ → ℝ → ℝ := fun n ↦ (s n).indicator (fun _ ↦ (n + 1 : ℝ))
  have hs_meas (n : ℕ) : MeasurableSet (s n) := measurableSet_Icc
  have hs_sub (n : ℕ) : s n ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.Icc_subset_Icc le_rfl (inv_le_one_of_one_le₀ (by linarith))
  have hs_vol (n : ℕ) : P.real (s n) = (n + 1 : ℝ)⁻¹ := by
    have hpos : (0 : ℝ) ≤ (n + 1 : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
    simp only [P, Measure.real, Measure.restrict_apply (hs_meas n),
      Set.inter_eq_left.mpr (hs_sub n), s, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal hpos]
  have hint (n : ℕ) : Integrable (Y n) P :=
    (integrable_const ((n : ℝ) + 1)).indicator (hs_meas n)
  have htip : TendstoUniformlyInProb (fun (_ : Unit) _ ↦ P) Y (fun _ _ ↦ 0) := by
    intro ε hε δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine ⟨N, fun n hn _ ↦ ?_⟩
    have hsub : {ω : ℝ | ε < ‖Y n ω - 0‖} ⊆ s n := by
      intro ω hω
      by_contra hnot
      simp only [Y, Set.mem_ofPred_eq, Set.indicator_of_notMem hnot, sub_zero, norm_zero] at hω
      linarith
    have hmono : P.real {ω : ℝ | ε < ‖Y n ω - 0‖} ≤ (n + 1 : ℝ)⁻¹ :=
      (measureReal_mono hsub).trans_eq (hs_vol n)
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlt : (n + 1 : ℝ)⁻¹ < δ := by
      rw [inv_lt_comm₀ hn_pos hδ]
      simpa [one_div] using hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
    exact hmono.trans_lt hlt
  have hint_eq (n : ℕ) : ∫ ω, |Y n ω| ∂P = 1 := by
    have habs : (fun ω ↦ |Y n ω|) = Y n := by
      ext ω
      by_cases hω : ω ∈ s n
      · simp [Y, Set.indicator_of_mem hω, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
      · simp [Y, Set.indicator_of_notMem hω]
    rw [habs]
    simp only [Y, integral_indicator (hs_meas n), integral_const, smul_eq_mul,
      Measure.restrict_apply_univ, Measure.real]
    have hvol : (P (s n)).toReal = (n + 1 : ℝ)⁻¹ := hs_vol n
    rw [hvol]
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    exact inv_mul_cancel₀ hne
  have hnot_ui : ¬ IsUniformlyIntegrable (fun (_ : Unit) _ ↦ P) Y := by
    intro hui
    obtain ⟨N, hN⟩ := tendsto_integral_abs_zero_of_isUniformlyIntegrable
      (fun _ n ↦ hint n) hui htip (1 / 2) (by norm_num)
    have hlt := hN N le_rfl ()
    rw [hint_eq N] at hlt
    linarith
  exact ⟨P, inferInstance, Y, hint, htip, hint_eq, hnot_ui⟩

end Witnesses

end ProbabilityTheory
