module

public import PaperLib.Probability.Decision.MarkovDecisionProcess.AverageCost
public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Kernel.Matrix.Basic
public import TauCeti.Probability.Kernel.Reachability
public import TauCeti.Probability.MarkovChain.ReturnGaps
public import TauCeti.Probability.Process.Excursion.MarkovChain
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.Process.Excursion.Reconstruction

/-!
# Finite-State Jump-Chain CTMCs, Regenerative Excursions, and Renewal Laws

Canonical jump-chain construction of finite-state continuous-time Markov chains (CTMCs), exact
regenerative decomposition into i.i.d. continuous-time excursions, Wald and occupation expectation
identities over a regenerative cycle, discrete renewal strong laws of large numbers, and a
concrete two-state symmetric flip witness.

## Main declarations

* `jumpMatrix`, `jumpMatrix_mem_rowStochastic`, `jumpKernel`,
  `reaches_jumpKernel_of_rate_pos`, `isIrreducible_jumpKernel_of_forall_reaches`:
  embedded jump transition matrix and Markov kernel.
* `JumpCTMCPath`, `jumpCTMCLaw`, `holdingTime`, `jumpEpoch`, `ae_holdingTime_pos`,
  `ae_jumpChain_apply_zero`, `ae_jumpChain_step_rate_pos`, `ae_tendsto_jumpEpoch_atTop`:
  canonical CTMC path law, pathwise positivity, and non-explosion.
* `visitIdx`, `cycleSteps`, `ctmcRegenEpoch`, `cycleDuration`, `excursionDuration`,
  `ctmcExcursion`, `ctmcExcursionLaw`, `measurable_ctmcExcursion`,
  `hasLaw_ctmcExcursion_infinitePi`, `iIndepFun_ctmcExcursion`, `identDistrib_ctmcExcursion`,
  `ae_cycleSteps_eq_excursion_length_add_one`, `ae_cycleDuration_eq_excursion_sum`:
  regenerative excursions and their exact i.i.d. infinite-product law.
* `excursionOccupation`, `excursionOccupation_pos`, `integrable_cycleSteps`,
  `integrable_cycleDuration`, `integral_cycleDuration_eq`, `cycleStepSum`,
  `integrable_cycleStepSum`, `integral_cycleStepSum_eq`, `integral_cycleJumpSum_eq`:
  finite cycle moments and master Wald / occupation expectation formulas.
* `ae_tendsto_div_nat_zero_of_iid`, `discreteRenewalCount`,
  `ae_tendsto_discreteRenewalCount_div`, `ae_tendsto_sandwiched_cycle_sum_div`:
  discrete renewal strong laws of large numbers and tail-element vanishing.
* `symFlipRateFinTwo`, `isIrreducible_jumpKernel_symFlipFinTwo`,
  `excursionOccupation_symFlipFinTwo`, `integral_cycleDuration_symFlipFinTwo`,
  `integral_cycleStepSum_symFlipFinTwo`: nontrivial `Fin 2` symmetric flip CTMC witness.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Part 1: Embedded Jump Matrix and Jump Markov Kernel -/

section EmbeddedJumpKernel
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Embedded discrete-time jump transition matrix of a finite-state CTMC rate kernel $Q$:
zero on the diagonal and $Q(x, y) / \mathrm{outgoingRate}(Q, x)$ off the diagonal. -/
def jumpMatrix (Q : S → S → ℝ) (x y : S) : ℝ := if x = y then 0 else Q x y / outgoingRate Q x

lemma jumpMatrix_def (Q : S → S → ℝ) (x y : S) :
    jumpMatrix Q x y = if x = y then 0 else Q x y / outgoingRate Q x := (rfl)

@[simp, grind =] lemma jumpMatrix_diag (Q : S → S → ℝ) (x : S) : jumpMatrix Q x x = 0 := by
  simp [jumpMatrix_def]

lemma jumpMatrix_of_ne (Q : S → S → ℝ) {x y : S} (hxy : x ≠ y) :
    jumpMatrix Q x y = Q x y / outgoingRate Q x := by simp [jumpMatrix_def, hxy]

lemma jumpMatrix_nonneg {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) (x y : S) : 0 ≤ jumpMatrix Q x y := by
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [jumpMatrix_of_ne Q hxy]; exact div_nonneg (hQ x y hxy) (hpos x).le

/-- Under nonnegative off-diagonal rates and strictly positive outgoing rates, `jumpMatrix Q` is
row-stochastic over `ℝ`. -/
theorem jumpMatrix_mem_rowStochastic {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) : Matrix.of (jumpMatrix Q) ∈ Matrix.rowStochastic ℝ S := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun x y ↦ jumpMatrix_nonneg hQ hpos x y, fun x ↦ ?_⟩
  simp only [Matrix.of_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), jumpMatrix_diag, zero_add]
  have hsum : ∑ y ∈ Finset.univ.erase x, jumpMatrix Q x y =
      outgoingRate Q x / outgoingRate Q x := by
    rw [outgoingRate_def, Finset.sum_div]
    exact Finset.sum_congr rfl fun y hy ↦ jumpMatrix_of_ne Q (Finset.ne_of_mem_erase hy).symm
  rw [hsum, div_self (hpos x).ne']

/-- Nonnegative-real row-stochastic matrix backing `jumpKernel`. -/
def jumpMatrixRowStochastic {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) : Matrix.rowStochastic ℝ≥0 S :=
  ⟨Matrix.of fun x y ↦ ⟨jumpMatrix Q x y, jumpMatrix_nonneg hQ hpos x y⟩,
    Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun _ _ ↦ zero_le, fun x ↦
      NNReal.coe_injective <| by
        rw [NNReal.coe_sum, NNReal.coe_one]
        exact Matrix.sum_row_of_mem_rowStochastic (jumpMatrix_mem_rowStochastic hQ hpos) x⟩⟩

variable [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- Canonical embedded discrete-time jump Markov kernel of a finite-state CTMC rate kernel $Q$. -/
def jumpKernel (Q : S → S → ℝ) (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) : Kernel S S :=
  Matrix.rowStochastic.toKernel (jumpMatrixRowStochastic hQ hpos)

lemma jumpKernel_def (Q : S → S → ℝ) (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) :
    jumpKernel Q hQ hpos = Matrix.rowStochastic.toKernel (jumpMatrixRowStochastic hQ hpos) := (rfl)

/-- The embedded jump kernel is a Markov kernel. -/
instance isMarkovKernel_jumpKernel {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) : IsMarkovKernel (jumpKernel Q hQ hpos) :=
  inferInstanceAs (IsMarkovKernel (Matrix.rowStochastic.toKernel _))

@[simp, grind =] lemma jumpKernel_apply_singleton {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) (x y : S) :
    jumpKernel Q hQ hpos x {y} = ENNReal.ofReal (jumpMatrix Q x y) := by
  rw [jumpKernel_def, Matrix.rowStochastic.toKernel_apply_singleton,
    ENNReal.ofReal_eq_coe_nnreal (jumpMatrix_nonneg hQ hpos x y)]; rfl

lemma jumpKernel_diag_eq_zero {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) (x : S) : jumpKernel Q hQ hpos x {x} = 0 := by simp

/-- Strictly positive off-diagonal transition rates produce strictly positive one-step mass under
`jumpKernel`. -/
lemma jumpKernel_apply_singleton_pos_of_pos {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) {x y : S} (hxy : x ≠ y) (hq : 0 < Q x y) :
    0 < jumpKernel Q hQ hpos x {y} := by
  rw [jumpKernel_apply_singleton, jumpMatrix_of_ne Q hxy, ENNReal.ofReal_pos]
  exact div_pos hq (hpos x)

/-- Strictly positive off-diagonal transition rates imply one-step reachability under
`jumpKernel`. -/
theorem reaches_jumpKernel_of_rate_pos {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) {x y : S} (hxy : x ≠ y) (hq : 0 < Q x y) :
    (jumpKernel Q hQ hpos).Reaches x y :=
  Kernel.reaches_of_pos (jumpKernel_apply_singleton_pos_of_pos hQ hpos hxy hq)

/-- If every state reaches every other state under `jumpKernel`, then `jumpKernel` is irreducible
with respect to the counting measure. -/
theorem isIrreducible_jumpKernel_of_forall_reaches {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x)
    (hreach : ∀ x y : S, (jumpKernel Q hQ hpos).Reaches x y) :
    Kernel.IsIrreducible Measure.count (jumpKernel Q hQ hpos) :=
  Kernel.isIrreducible_count_iff_forall_reaches.mpr hreach
end EmbeddedJumpKernel

/-! ### Part 2: Canonical Finite-State Jump-Chain CTMC Path Law & Observables -/

section JumpCTMCObservables
/-- Canonical path space for a jump-chain CTMC: an embedded discrete-time jump sequence together
with an i.i.d. sequence of standard unit-rate exponential clocks. -/
abbrev JumpCTMCPath (S : Type*) : Type _ := (ℕ → S) × (ℕ → ℝ)
variable {S : Type*} [Fintype S] [DecidableEq S]
/-- Holding time spent in the $m$-th visited state: the $m$-th unit exponential clock divided by
the outgoing rate of the $m$-th state. -/
def holdingTime (Q : S → S → ℝ) (ω : JumpCTMCPath S) (m : ℕ) : ℝ := ω.2 m / outgoingRate Q (ω.1 m)

lemma holdingTime_def (Q : S → S → ℝ) (ω : JumpCTMCPath S) (m : ℕ) :
    holdingTime Q ω m = ω.2 m / outgoingRate Q (ω.1 m) := (rfl)

/-- Cumulative jump epoch after $m$ holding times: $\sum_{j < m} \tau_j$. -/
def jumpEpoch (Q : S → S → ℝ) (ω : JumpCTMCPath S) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, holdingTime Q ω j

lemma jumpEpoch_def (Q : S → S → ℝ) (ω : JumpCTMCPath S) (m : ℕ) :
    jumpEpoch Q ω m = ∑ j ∈ Finset.range m, holdingTime Q ω j := (rfl)

@[simp, grind =] lemma jumpEpoch_zero (Q : S → S → ℝ) (ω : JumpCTMCPath S) :
    jumpEpoch Q ω 0 = 0 := by simp [jumpEpoch_def]

@[simp, grind =] lemma jumpEpoch_succ (Q : S → S → ℝ) (ω : JumpCTMCPath S) (m : ℕ) :
    jumpEpoch Q ω (m + 1) = jumpEpoch Q ω m + holdingTime Q ω m := by
  simp [jumpEpoch_def, Finset.sum_range_succ]
end JumpCTMCObservables

section JumpCTMCLaw
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
private lemma instIsProbExpOne : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
  isProbabilityMeasure_expMeasure one_pos

/-- Canonical path law of the finite-state jump-chain CTMC started at $x_0$: the product of the
embedded Markov chain law started at $x_0$ and an independent sequence of i.i.d. $\mathrm{Exp}(1)$
clocks. -/
def jumpCTMCLaw (Q : S → S → ℝ) (hQ : IsNonnegOffDiag Q) (hpos : ∀ x, 0 < outgoingRate Q x)
    (x₀ : S) : Measure (JumpCTMCPath S) :=
  (markovChainLaw (Measure.dirac x₀) (jumpKernel Q hQ hpos)).prod
    (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)

lemma jumpCTMCLaw_def (Q : S → S → ℝ) (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) (x₀ : S) :
    jumpCTMCLaw Q hQ hpos x₀ =
      (markovChainLaw (Measure.dirac x₀) (jumpKernel Q hQ hpos)).prod
        (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) := (rfl)

/-- The canonical jump-chain CTMC path law is a probability measure. -/
instance isProbabilityMeasure_jumpCTMCLaw {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) (x₀ : S) :
    IsProbabilityMeasure (jumpCTMCLaw Q hQ hpos x₀) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := instIsProbExpOne
  rw [jumpCTMCLaw_def]; infer_instance

/-- Each holding time is a measurable function on `JumpCTMCPath S`. -/
@[fun_prop] lemma measurable_holdingTime (Q : S → S → ℝ) (m : ℕ) :
    Measurable (fun ω : JumpCTMCPath S ↦ holdingTime Q ω m) :=
  ((measurable_pi_apply m).comp measurable_snd).div
    ((Measurable.of_discrete (f := outgoingRate Q)).comp
      ((measurable_pi_apply m).comp measurable_fst))

/-- Each jump epoch is a measurable function on `JumpCTMCPath S`. -/
@[fun_prop] lemma measurable_jumpEpoch (Q : S → S → ℝ) (m : ℕ) :
    Measurable (fun ω : JumpCTMCPath S ↦ jumpEpoch Q ω m) := by
  simpa only [jumpEpoch_def] using
    Finset.measurable_sum (Finset.range m) fun j _ ↦ measurable_holdingTime Q j

private lemma jumpCTMCLaw_map_fst {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) (x₀ : S) :
    (jumpCTMCLaw Q hQ hpos x₀).map Prod.fst =
      markovChainLaw (Measure.dirac x₀) (jumpKernel Q hQ hpos) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := instIsProbExpOne
  rw [jumpCTMCLaw_def, Measure.map_fst_prod, measure_univ, one_smul]

private lemma jumpCTMCLaw_map_snd {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) (x₀ : S) :
    (jumpCTMCLaw Q hQ hpos x₀).map Prod.snd = Measure.infinitePi fun _ : ℕ ↦ expMeasure 1 := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := instIsProbExpOne
  rw [jumpCTMCLaw_def, Measure.map_snd_prod, measure_univ, one_smul]

private lemma hasLaw_clock {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) (x₀ : S) (m : ℕ) :
    HasLaw (fun ω : JumpCTMCPath S ↦ ω.2 m) (expMeasure 1) (jumpCTMCLaw Q hQ hpos x₀) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := instIsProbExpOne
  refine ⟨((measurable_pi_apply m).comp measurable_snd).aemeasurable, ?_⟩
  change (jumpCTMCLaw Q hQ hpos x₀).map ((fun e : ℕ → ℝ ↦ e m) ∘ Prod.snd) = expMeasure 1
  rw [← Measure.map_map (measurable_pi_apply m) measurable_snd, jumpCTMCLaw_map_snd,
    Measure.infinitePi_map_eval]

private lemma ae_clock_pos {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) (x₀ : S) :
    ∀ᵐ ω ∂jumpCTMCLaw Q hQ hpos x₀, ∀ m, 0 < ω.2 m :=
  ae_all_iff.mpr fun m ↦ ae_pos_of_hasLaw_expMeasure (hasLaw_clock hQ hpos x₀ m)

/-- Almost surely under `jumpCTMCLaw`, every holding time is strictly positive. -/
theorem ae_holdingTime_pos {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) (x₀ : S) :
    ∀ᵐ ω ∂jumpCTMCLaw Q hQ hpos x₀, ∀ m, 0 < holdingTime Q ω m :=
  (ae_clock_pos hQ hpos x₀).mono fun ω hω m ↦ div_pos (hω m) (hpos (ω.1 m))

/-- Almost surely under `jumpCTMCLaw`, the embedded jump chain starts at $x_0$. -/
theorem ae_jumpChain_apply_zero {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) (x₀ : S) :
    ∀ᵐ ω ∂jumpCTMCLaw Q hQ hpos x₀, ω.1 0 = x₀ :=
  (ae_map_iff measurable_fst.aemeasurable
    ((measurableSet_singleton x₀).preimage (measurable_pi_apply 0))).mp
    ((jumpCTMCLaw_map_fst hQ hpos x₀).symm ▸
      markovChainLaw_dirac_ae_apply_zero (jumpKernel Q hQ hpos) x₀)

/-- Almost surely under `jumpCTMCLaw`, every embedded transition is a genuine off-diagonal jump
with strictly positive transition rate $Q(X_m, X_{m+1}) > 0$. -/
theorem ae_jumpChain_step_rate_pos {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) (x₀ : S) :
    ∀ᵐ ω ∂jumpCTMCLaw Q hQ hpos x₀,
      ∀ m, ω.1 m ≠ ω.1 (m + 1) ∧ 0 < Q (ω.1 m) (ω.1 (m + 1)) := by
  refine ae_all_iff.mpr fun m ↦ ?_
  let A : Set (S × S) := {p | p.1 ≠ p.2 ∧ 0 < Q p.1 p.2}
  have hpair : (jumpCTMCLaw Q hQ hpos x₀).map (fun ω ↦ (ω.1 m, ω.1 (m + 1))) =
      ((markovChainLaw (Measure.dirac x₀) (jumpKernel Q hQ hpos)).map fun y ↦ y m) ⊗ₘ
        jumpKernel Q hQ hpos := by
    change (jumpCTMCLaw Q hQ hpos x₀).map ((fun y : ℕ → S ↦ (y m, y (m + 1))) ∘ Prod.fst) = _
    rw [← Measure.map_map ((measurable_pi_apply m).prodMk (measurable_pi_apply (m + 1)))
      measurable_fst, jumpCTMCLaw_map_fst, markovChainLaw_map_pair_succ]
  have hae_comp : ∀ᵐ p ∂(((markovChainLaw (Measure.dirac x₀) (jumpKernel Q hQ hpos)).map
      fun y ↦ y m) ⊗ₘ jumpKernel Q hQ hpos), p ∈ A := by
    rw [ae_iff]; change (_ ⊗ₘ jumpKernel Q hQ hpos) Aᶜ = 0
    rw [Measure.compProd_apply MeasurableSet.of_discrete]
    refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left
      MeasurableSet.of_discrete)).mpr (Eventually.of_forall fun x ↦ ?_)
    have hsub : (Prod.mk x ⁻¹' Aᶜ) ⊆ {y : S | jumpKernel Q hQ hpos x {y} = 0} := fun y hy ↦ by
      simp only [Set.mem_preimage, Set.mem_compl_iff, A, Set.mem_ofPred_eq, not_and_or,
        not_ne_iff, not_lt] at hy
      by_cases hxy : x = y
      · subst hxy; simp
      · rcases hy with rfl | hle
        · exact absurd rfl hxy
        · simp [jumpKernel_apply_singleton, jumpMatrix_of_ne Q hxy, le_antisymm hle (hQ x y hxy)]
    refine measure_mono_null hsub ?_
    rw [← Set.biUnion_of_singleton {y : S | jumpKernel Q hQ hpos x {y} = 0}]
    exact (measure_biUnion_null_iff (Set.to_countable _)).mpr fun _ hy ↦ hy
  exact (ae_map_iff (((measurable_pi_apply m).comp measurable_fst).prodMk
    ((measurable_pi_apply (m + 1)).comp measurable_fst)).aemeasurable
    MeasurableSet.of_discrete).mp (hpair ▸ hae_comp)

/-- **Non-explosion of finite-state jump-chain CTMCs.** Almost surely under `jumpCTMCLaw`, the
jump epochs diverge to $+\infty$. -/
theorem ae_tendsto_jumpEpoch_atTop {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) (x₀ : S) :
    ∀ᵐ ω ∂jumpCTMCLaw Q hQ hpos x₀, Tendsto (jumpEpoch Q ω) atTop atTop := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := instIsProbExpOne
  have _ : Nonempty S := ⟨x₀⟩
  set μ := jumpCTMCLaw Q hQ hpos x₀
  let E : ℕ → JumpCTMCPath S → ℝ := fun m ω ↦ ω.2 m
  have hlaw_E (m : ℕ) : HasLaw (E m) (expMeasure 1) μ := hasLaw_clock hQ hpos x₀ m
  have hindep_E : iIndepFun E μ :=
    (iIndepFun_iff_map_fun_eq_infinitePi_map (X := E)
      (fun m ↦ (measurable_pi_apply m).comp measurable_snd)).mpr <| by
      change μ.map Prod.snd = Measure.infinitePi fun m ↦ μ.map (E m)
      rw [jumpCTMCLaw_map_snd]; congr 1; funext m; exact (hlaw_E m).map_eq.symm
  have hint_E0 : Integrable (E 0) μ := by
    have h1 : Integrable (fun x : ℝ ↦ x) (expMeasure 1) := by
      simpa only [pow_one] using integrable_pow_expMeasure (r := (1 : ℝ)) one_pos 1
    rw [← (hlaw_E 0).map_eq] at h1
    exact (integrable_map_measure aestronglyMeasurable_id (hlaw_E 0).aemeasurable).mp h1
  have hmean_E0 : ∫ ω, E 0 ω ∂μ = 1 := by
    simpa only [Function.comp_def, id_eq, integral_id_expMeasure one_pos, inv_one] using
      (hlaw_E 0).integral_comp (f := (id : ℝ → ℝ)) aestronglyMeasurable_id
  have hslln := strong_law_ae_real E hint_E0 (fun _ _ hij ↦ hindep_E.indepFun hij)
    (fun m ↦ (hlaw_E m).identDistrib (hlaw_E 0))
  filter_upwards [hslln, ae_clock_pos hQ hpos x₀] with ω hω hposω
  rw [hmean_E0] at hω
  have hsum_top : Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.range m, ω.2 j) atTop atTop :=
    (Tendsto.pos_mul_atTop zero_lt_one hω tendsto_natCast_atTop_atTop).congr' <|
      (eventually_gt_atTop 0).mono fun m hm ↦ by
        simp only [E, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne' : (m : ℝ) ≠ 0)]
  refine tendsto_atTop_mono (fun m ↦ ?_) (Tendsto.atTop_div_const
    (lt_of_lt_of_le (hpos x₀) (outgoingRate_le_maxOutgoingRate Q x₀)) hsum_top)
  rw [jumpEpoch_def, Finset.sum_div]
  exact Finset.sum_le_sum fun j _ ↦ div_le_div_of_nonneg_left (hposω j).le (hpos (ω.1 j))
    (outgoingRate_le_maxOutgoingRate Q (ω.1 j))
end JumpCTMCLaw

/-! ### Part 3: Continuous-Time Regenerative Excursions & Exact I.I.D. Decomposition -/

section RegenerativeDefs
variable {S : Type*}
/-- Natural-valued index of the $k$-th visit of the embedded chain to $x_0$, using
`TauCeti.visitTime` (which agrees with `TauCeti.Probability.successiveVisit` whenever the visit
exists). -/
def visitIdx (x₀ : S) (ω : JumpCTMCPath S) (k : ℕ) : ℕ := visitTime ω.1 x₀ k

lemma visitIdx_def (x₀ : S) (ω : JumpCTMCPath S) (k : ℕ) :
    visitIdx x₀ ω k = visitTime ω.1 x₀ k := (rfl)

/-- Number of embedded jump steps in the $k$-th regenerative cycle from $x_0$ back to $x_0$. -/
def cycleSteps (x₀ : S) (ω : JumpCTMCPath S) (k : ℕ) : ℕ :=
  returnGap (fun n (y : ℕ → S) ↦ y n) x₀ k ω.1

lemma cycleSteps_def (x₀ : S) (ω : JumpCTMCPath S) (k : ℕ) :
    cycleSteps x₀ ω k = returnGap (fun n (y : ℕ → S) ↦ y n) x₀ k ω.1 := (rfl)

/-- The $k$-th continuous-time regenerative excursion away from $x_0$, bundling the discrete
excursion word with its `length + 1` padded unit-exponential holding clocks. -/
def ctmcExcursion (x₀ : S) (ω : JumpCTMCPath S) (k : ℕ) : List S × (ℕ → ℝ) :=
  (excursion ω.1 x₀ k,
    fun r ↦ if r < (excursion ω.1 x₀ k).length + 1 then ω.2 (visitIdx x₀ ω k + r) else 0)

lemma ctmcExcursion_def (x₀ : S) (ω : JumpCTMCPath S) (k : ℕ) :
    ctmcExcursion x₀ ω k = (excursion ω.1 x₀ k,
      fun r ↦ if r < (excursion ω.1 x₀ k).length + 1 then ω.2 (visitIdx x₀ ω k + r) else 0) :=
  (rfl)
end RegenerativeDefs

section RegenerativeDurations
variable {S : Type*} [Fintype S] [DecidableEq S]
/-- Continuous-time regenerative epoch at the $k$-th visit to $x_0$. -/
def ctmcRegenEpoch (Q : S → S → ℝ) (x₀ : S) (ω : JumpCTMCPath S) (k : ℕ) : ℝ :=
  jumpEpoch Q ω (visitIdx x₀ ω k)

lemma ctmcRegenEpoch_def (Q : S → S → ℝ) (x₀ : S) (ω : JumpCTMCPath S) (k : ℕ) :
    ctmcRegenEpoch Q x₀ ω k = jumpEpoch Q ω (visitIdx x₀ ω k) := (rfl)

/-- Continuous-time duration of the $k$-th regenerative cycle from $x_0$ back to $x_0$. -/
def cycleDuration (Q : S → S → ℝ) (x₀ : S) (ω : JumpCTMCPath S) (k : ℕ) : ℝ :=
  ctmcRegenEpoch Q x₀ ω (k + 1) - ctmcRegenEpoch Q x₀ ω k

lemma cycleDuration_def (Q : S → S → ℝ) (x₀ : S) (ω : JumpCTMCPath S) (k : ℕ) :
    cycleDuration Q x₀ ω k = ctmcRegenEpoch Q x₀ ω (k + 1) - ctmcRegenEpoch Q x₀ ω k := (rfl)

/-- Deterministic holding-time sum computed purely from a single CTMC excursion `(e, u)` based at
$x_0$. -/
def excursionDuration (Q : S → S → ℝ) (x₀ : S) (p : List S × (ℕ → ℝ)) : ℝ :=
  ∑ r ∈ Finset.range (p.1.length + 1), p.2 r / outgoingRate Q (loopPathAt x₀ [p.1] r)

lemma excursionDuration_def (Q : S → S → ℝ) (x₀ : S) (p : List S × (ℕ → ℝ)) :
    excursionDuration Q x₀ p =
      ∑ r ∈ Finset.range (p.1.length + 1), p.2 r / outgoingRate Q (loopPathAt x₀ [p.1] r) := (rfl)

/-- Combined jump-and-holding functional accumulated over the first regenerative cycle starting at
$x_0$. -/
def cycleStepSum (Q : S → S → ℝ) (x₀ : S) (f : S → S → ℝ) (g : S → ℝ) (ω : JumpCTMCPath S) : ℝ :=
  ∑ r ∈ Finset.range (cycleSteps x₀ ω 0),
    (f (ω.1 r) (ω.1 (r + 1)) - g (ω.1 r) * holdingTime Q ω r)

lemma cycleStepSum_def (Q : S → S → ℝ) (x₀ : S) (f : S → S → ℝ) (g : S → ℝ)
    (ω : JumpCTMCPath S) :
    cycleStepSum Q x₀ f g ω =
      ∑ r ∈ Finset.range (cycleSteps x₀ ω 0),
        (f (ω.1 r) (ω.1 (r + 1)) - g (ω.1 r) * holdingTime Q ω r) := (rfl)
end RegenerativeDurations

section RegenerativeCombinatorics
variable {S : Type*}
private def loopOffset (b : ℕ → List S) (k : ℕ) : ℕ := loopSteps ((List.range k).map b)

private lemma loopOffset_succ (b : ℕ → List S) (k : ℕ) :
    loopOffset b (k + 1) = loopOffset b k + ((b k).length + 1) := loopSteps_map_range_succ b k

private lemma loopOffset_strictMono (b : ℕ → List S) : StrictMono (loopOffset b) :=
  strictMono_nat_of_lt_succ fun k ↦ by rw [loopOffset_succ]; omega

private lemma exists_lt_loopOffset (b : ℕ → List S) (m : ℕ) : ∃ k : ℕ, m < loopOffset b (k + 1) :=
  ⟨m, lt_of_lt_of_le (Nat.lt_succ_self m) ((loopOffset_strictMono b).id_le (m + 1))⟩

private def splitIndex (b : ℕ → List S) (m : ℕ) : ℕ × ℕ :=
  let k := Nat.find (exists_lt_loopOffset b m); (k, m - loopOffset b k)

private lemma splitIndex_spec (b : ℕ → List S) (m : ℕ) :
    (splitIndex b m).2 < (b (splitIndex b m).1).length + 1 ∧
      loopOffset b (splitIndex b m).1 + (splitIndex b m).2 = m := by
  dsimp only [splitIndex]
  have hlt := Nat.find_spec (exists_lt_loopOffset b m)
  have hle : loopOffset b (Nat.find (exists_lt_loopOffset b m)) ≤ m := by
    cases hk : Nat.find (exists_lt_loopOffset b m) with
    | zero => simp [loopOffset]
    | succ j => exact not_lt.mp (Nat.find_min (exists_lt_loopOffset b m) (by omega))
  rw [loopOffset_succ] at hlt; omega

private lemma splitIndex_eq_of_spec {b : ℕ → List S} {m k r : ℕ} (hr : r < (b k).length + 1)
    (hsum : loopOffset b k + r = m) : splitIndex b m = (k, r) := by
  have hs := splitIndex_spec b m
  have hkk : (splitIndex b m).1 = k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle := (loopOffset_strictMono b).monotone (Nat.succ_le_of_lt hlt)
      rw [loopOffset_succ] at hle; omega
    · have hle := (loopOffset_strictMono b).monotone (Nat.succ_le_of_lt hgt)
      rw [loopOffset_succ] at hle; omega
  exact Prod.ext hkk (by rw [hkk] at hs; omega)

private lemma splitIndex_injective (b : ℕ → List S) : Function.Injective (splitIndex b) :=
  fun m₁ m₂ h ↦ by
    have h1 := (splitIndex_spec b m₁).2; rw [h] at h1
    exact h1.symm.trans (splitIndex_spec b m₂).2

private lemma splitIndex_congr {b₁ b₂ : ℕ → List S} {m : ℕ}
    (h : ∀ k ≤ m, b₁ k = b₂ k) : splitIndex b₁ m = splitIndex b₂ m := by
  have hs := splitIndex_spec b₁ m
  have hk_le : (splitIndex b₁ m).1 ≤ m := le_trans ((loopOffset_strictMono b₁).id_le _) (by omega)
  have hloop : loopOffset b₁ (splitIndex b₁ m).1 = loopOffset b₂ (splitIndex b₁ m).1 := by
    unfold loopOffset; congr 1
    exact List.map_congr_left fun j hj ↦ h j (by have := List.mem_range.mp hj; omega)
  exact (splitIndex_eq_of_spec (b := b₂) (k := (splitIndex b₁ m).1) (r := (splitIndex b₁ m).2)
    (by rw [← h _ hk_le]; exact hs.1) (by rw [← hloop]; exact hs.2)).symm

private lemma visitIdx_pathOfExcursions (x₀ : S) {b : ℕ → List S}
    (havoid : ∀ j, x₀ ∉ b j) (k : ℕ) :
    visitTime (pathOfExcursions x₀ b) x₀ k = loopOffset b k := by
  have hsteps := loopSteps_excursionPrefix_of_infinite_of_zero
    (infinite_setOf_pathOfExcursions_eq x₀ b) (pathOfExcursions_zero x₀ b) k
  rw [excursionPrefix_pathOfExcursions k (fun j _ ↦ havoid j)] at hsteps; exact hsteps.symm

private lemma tsum_indicator_lt_hitReturn {x₀ : S} {ω : JumpCTMCPath S}
    (hT : (cycleSteps x₀ ω 0 : WithTop ℕ) = hittingAfter (fun k (y : ℕ → S) ↦ y k) {x₀} 1 ω.1)
    (g : ℕ → ℝ) :
    ∑' r : ℕ, {w : ℕ → S | (r : WithTop ℕ) <
        hittingAfter (fun k (y : ℕ → S) ↦ y k) {x₀} 1 w}.indicator (fun _ ↦ g r) ω.1 =
      ∑ r ∈ Finset.range (cycleSteps x₀ ω 0), g r := by
  rw [tsum_eq_sum (s := Finset.range (cycleSteps x₀ ω 0))]
  · refine Finset.sum_congr rfl fun r hr ↦ Set.indicator_of_mem ?_ _
    simp only [Set.mem_ofPred_eq, ← hT]; exact WithTop.coe_lt_coe.mpr (Finset.mem_range.mp hr)
  · intro r hr; refine Set.indicator_of_notMem ?_ _
    simp only [Set.mem_ofPred_eq, ← hT]
    exact fun hlt ↦ hr (Finset.mem_range.mpr (WithTop.coe_lt_coe.mp hlt))
end RegenerativeCombinatorics

section RegenerativeMeasurable
variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
private lemma measurableSet_lt_hitReturn (x₀ : S) (r : ℕ) :
    MeasurableSet[Filtration.piLE r]
      {y : ℕ → S | (r : WithTop ℕ) < hittingAfter (fun k (w : ℕ → S) ↦ w k) {x₀} 1 y} :=
  (Filtration.adapted_piLE.isStoppingTime_hittingAfter
    (measurableSet_singleton x₀)).measurableSet_gt r

private lemma measurableSet_lt_hitReturn_ambient (x₀ : S) (r : ℕ) :
    MeasurableSet
      {y : ℕ → S | (r : WithTop ℕ) < hittingAfter (fun k (w : ℕ → S) ↦ w k) {x₀} 1 y} :=
  Filtration.le _ r _ (measurableSet_lt_hitReturn x₀ r)
variable [Countable S]
private lemma measurable_padExcursion :
    Measurable (fun p : List S × (ℕ → ℝ) ↦
      (p.1, fun r ↦ if r < p.1.length + 1 then p.2 r else 0)) :=
  measurable_fst.prodMk (measurable_pi_iff.mpr fun r ↦ Measurable.ite
    ((MeasurableSet.of_discrete (s := {e : List S | r < e.length + 1})).preimage measurable_fst)
    ((measurable_pi_apply r).comp measurable_snd) measurable_const)

private lemma measurable_splitIndex (m : ℕ) :
    Measurable (fun b : ℕ → List S ↦ splitIndex b m) := by
  let extend : (Fin (m + 1) → List S) → (ℕ → List S) :=
    fun v k ↦ if hk : k < m + 1 then v ⟨k, hk⟩ else []
  have hfac : (fun b : ℕ → List S ↦ splitIndex b m) =
      (fun v : Fin (m + 1) → List S ↦ splitIndex (extend v) m) ∘ (fun b i ↦ b i.1) := by
    funext b; refine splitIndex_congr fun k hk ↦ ?_
    simp only [extend, dite_eq_left (Nat.lt_succ_of_le hk)]
  rw [hfac]
  exact Measurable.of_discrete.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)

/-- Every continuous-time regenerative excursion is measurable on `JumpCTMCPath S`. -/
@[fun_prop] theorem measurable_ctmcExcursion (x₀ : S) (k : ℕ) :
    Measurable (fun ω : JumpCTMCPath S ↦ ctmcExcursion x₀ ω k) := by
  have hexc := (measurable_excursion x₀ k (measurableSet_singleton x₀)).comp
    (measurable_fst : Measurable (Prod.fst : JumpCTMCPath S → ℕ → S))
  have hvis := (measurable_visitTime x₀ k (measurableSet_singleton x₀)).comp
    (measurable_fst : Measurable (Prod.fst : JumpCTMCPath S → ℕ → S))
  have heval : Measurable (fun p : ℕ × (ℕ → ℝ) ↦ p.2 p.1) :=
    measurable_from_prod_countable_right fun n ↦ measurable_pi_apply n
  refine hexc.prodMk (measurable_pi_iff.mpr fun r ↦ Measurable.ite
    ((MeasurableSet.of_discrete (s := {e : List S | r < e.length + 1})).preimage hexc)
    (heval.comp (((Measurable.of_discrete (f := (· + r))).comp hvis).prodMk measurable_snd))
    measurable_const)

private lemma measurable_reconstruct (x₀ : S) :
    Measurable (fun q : (ℕ → List S) × (ℕ → ℕ → ℝ) ↦
      (pathOfExcursions x₀ q.1, fun m ↦ q.2 (splitIndex q.1 m).1 (splitIndex q.1 m).2)) := by
  have heval : Measurable (fun p : (ℕ × ℕ) × (ℕ → ℕ → ℝ) ↦ p.2 p.1.1 p.1.2) :=
    measurable_from_prod_countable_right fun idx : ℕ × ℕ ↦
      (measurable_pi_apply idx.2).comp (measurable_pi_apply idx.1)
  exact ((measurable_pathOfExcursions x₀).comp measurable_fst).prodMk <|
    measurable_pi_iff.mpr fun m ↦
      heval.comp (((measurable_splitIndex m).comp measurable_fst).prodMk measurable_snd)
end RegenerativeMeasurable

section RegenerativeLaw
private lemma map_prod_infinitePi_eq_infinitePi_prod {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ((Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ ν)).map
        (fun p k ↦ (p.1 k, p.2 k)) = Measure.infinitePi fun _ : ℕ ↦ μ.prod ν := by
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  have hm : Measurable (fun p : (ℕ → α) × (ℕ → β) ↦ fun k ↦ (p.1 k, p.2 k)) :=
    measurable_pi_iff.mpr fun k ↦
      ((measurable_pi_apply k).comp measurable_fst).prodMk
        ((measurable_pi_apply k).comp measurable_snd)
  rw [Measure.map_apply hm (.pi s.countable_toSet fun i _ ↦ ht i)]
  let F := (MeasurableEquiv.arrowProdEquivProdArrow α β s).symm ⁻¹' (Set.univ.pi fun i : s ↦ t i.1)
  have hF : MeasurableSet F := (MeasurableSet.univ_pi fun i : s ↦ ht i.1).preimage
    (MeasurableEquiv.arrowProdEquivProdArrow α β s).symm.measurable
  have hpre : (fun p : (ℕ → α) × (ℕ → β) ↦ fun k ↦ (p.1 k, p.2 k)) ⁻¹' ((s : Set ℕ).pi t) =
      (Prod.map s.restrict s.restrict) ⁻¹' F := by
    ext ⟨u, v⟩; simp [F, Set.mem_pi, MeasurableEquiv.arrowProdEquivProdArrow]
  rw [hpre, ← Measure.map_apply
      ((Finset.measurable_restrict s).prodMap (Finset.measurable_restrict s)) hF,
    ← Measure.map_prod_map _ _ (Finset.measurable_restrict s) (Finset.measurable_restrict s),
    Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
  have hmp := measurePreserving_arrowProdEquivProdArrow α β s (fun _ ↦ μ) (fun _ ↦ ν)
  rw [← hmp.map_eq, Measure.map_apply hmp.measurable hF,
    show MeasurableEquiv.arrowProdEquivProdArrow α β s ⁻¹' F = Set.univ.pi fun i : s ↦ t i.1 by
      ext w; simp [F],
    Measure.pi_pi]
  exact Finset.prod_coe_sort s fun i ↦ (μ.prod ν) (t i)

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- Law of a single continuous-time regenerative excursion based at $x_0$: an embedded discrete
excursion paired with an independent padded sequence of unit-exponential clocks. -/
def ctmcExcursionLaw (Q : S → S → ℝ) (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) (x₀ : S) : Measure (List S × (ℕ → ℝ)) :=
  ((excursionLaw (jumpKernel Q hQ hpos) x₀).prod
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)).map
    (fun p ↦ (p.1, fun r ↦ if r < p.1.length + 1 then p.2 r else 0))

lemma ctmcExcursionLaw_def (Q : S → S → ℝ) (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) (x₀ : S) :
    ctmcExcursionLaw Q hQ hpos x₀ =
      ((excursionLaw (jumpKernel Q hQ hpos) x₀).prod
          (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)).map
        (fun p ↦ (p.1, fun r ↦ if r < p.1.length + 1 then p.2 r else 0)) := (rfl)

/-- Each `ctmcExcursionLaw` is a probability measure. -/
instance isProbabilityMeasure_ctmcExcursionLaw {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) (x₀ : S) :
    IsProbabilityMeasure (ctmcExcursionLaw Q hQ hpos x₀) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := instIsProbExpOne
  rw [ctmcExcursionLaw_def]
  exact ⟨by rw [Measure.map_apply measurable_padExcursion MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩

private lemma map_reconstruct_eq_jumpCTMCLaw {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) {x₀ : S} (hrec : (jumpKernel Q hQ hpos).IsRecurrent x₀) :
    ((Measure.infinitePi fun _ : ℕ ↦ excursionLaw (jumpKernel Q hQ hpos) x₀).prod
      (Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)).map
        (fun q ↦ (pathOfExcursions x₀ q.1,
          fun m ↦ q.2 (splitIndex q.1 m).1 (splitIndex q.1 m).2)) =
      jumpCTMCLaw Q hQ hpos x₀ := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := instIsProbExpOne
  set νU : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  let Ψ : (ℕ → List S) × (ℕ → ℕ → ℝ) → JumpCTMCPath S :=
    fun q ↦ (pathOfExcursions x₀ q.1, fun m ↦ q.2 (splitIndex q.1 m).1 (splitIndex q.1 m).2)
  have hchain := markovChainLaw_eq_map_pathOfExcursions
    ((jumpKernel Q hQ hpos).ae_infinite_setOf_eq_markovChainLaw_dirac
      (Kernel.isRecurrent_iff.mp hrec))
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  rw [Measure.map_apply (measurable_reconstruct x₀) (hA.prod hB),
    Measure.prod_apply ((measurable_reconstruct x₀) (hA.prod hB)), jumpCTMCLaw_def,
    Measure.prod_prod, hchain, Measure.map_apply (measurable_pathOfExcursions x₀) hA]
  have hsec (b : ℕ → List S) :
      (Measure.infinitePi fun _ : ℕ ↦ νU) (Prod.mk b ⁻¹' (Ψ ⁻¹' (A ×ˢ B))) =
        ((pathOfExcursions x₀) ⁻¹' A).indicator (fun _ ↦ νU B) b := by
    by_cases hb : b ∈ (pathOfExcursions x₀) ⁻¹' A
    · rw [Set.indicator_of_mem hb]
      have hmb : Measurable (fun u : ℕ → ℕ → ℝ ↦
          fun m ↦ u (splitIndex b m).1 (splitIndex b m).2) :=
        measurable_pi_iff.mpr fun m ↦
          (measurable_pi_apply (splitIndex b m).2).comp (measurable_pi_apply (splitIndex b m).1)
      rw [show Prod.mk b ⁻¹' (Ψ ⁻¹' (A ×ˢ B)) =
            (fun u : ℕ → ℕ → ℝ ↦ fun m ↦ u (splitIndex b m).1 (splitIndex b m).2) ⁻¹' B by
          ext u; simp [Ψ, Set.mem_preimage.mp hb],
        ← Measure.map_apply hmb hB]
      change ((Measure.infinitePi fun _ : ℕ ↦ νU).map
        ((fun w : ℕ × ℕ → ℝ ↦ fun m ↦ w (splitIndex b m)) ∘
          (MeasurableEquiv.curry ℕ ℕ ℝ).symm)) B = _
      rw [← Measure.map_map (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
          (MeasurableEquiv.curry ℕ ℕ ℝ).symm.measurable,
        Measure.infinitePi_map_curry_symm (fun _ _ ↦ expMeasure 1),
        Measure.map_infinitePi_infinitePi_of_inj (splitIndex_injective b)]
    · rw [Set.indicator_of_notMem hb,
        show Prod.mk b ⁻¹' (Ψ ⁻¹' (A ×ˢ B)) = ∅ by ext u; simp [Ψ, Set.mem_preimage.not.mp hb],
        measure_empty]
  rw [lintegral_congr hsec, lintegral_indicator (hA.preimage (measurable_pathOfExcursions x₀)),
    lintegral_const, Measure.restrict_apply_univ, mul_comm]

/-- **Exact i.i.d. product law of continuous-time regenerative excursions.** When $x_0$ is
recurrent for `jumpKernel Q hQ hpos`, the full sequence `(ctmcExcursion x₀ ω k)_{k ∈ ℕ}` under
`jumpCTMCLaw Q hQ hpos x₀` has the infinite product law of `ctmcExcursionLaw Q hQ hpos x₀`. -/
theorem hasLaw_ctmcExcursion_infinitePi {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) {x₀ : S} (hrec : (jumpKernel Q hQ hpos).IsRecurrent x₀) :
    HasLaw (fun ω k ↦ ctmcExcursion x₀ ω k)
      (Measure.infinitePi fun _ : ℕ ↦ ctmcExcursionLaw Q hQ hpos x₀)
      (jumpCTMCLaw Q hQ hpos x₀) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := instIsProbExpOne
  set νE : Measure (List S) := excursionLaw (jumpKernel Q hQ hpos) x₀
  set νU : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  let Ψ : (ℕ → List S) × (ℕ → ℕ → ℝ) → JumpCTMCPath S :=
    fun q ↦ (pathOfExcursions x₀ q.1, fun m ↦ q.2 (splitIndex q.1 m).1 (splitIndex q.1 m).2)
  have hm_exc : Measurable (fun ω : JumpCTMCPath S ↦ fun k ↦ ctmcExcursion x₀ ω k) :=
    measurable_pi_iff.mpr fun k ↦ measurable_ctmcExcursion x₀ k
  refine ⟨hm_exc.aemeasurable, ?_⟩
  rw [← map_reconstruct_eq_jumpCTMCLaw hQ hpos hrec,
    Measure.map_map hm_exc (measurable_reconstruct x₀)]
  set μProd := (Measure.infinitePi fun _ : ℕ ↦ νE).prod (Measure.infinitePi fun _ : ℕ ↦ νU)
  have hae_comp : ((fun ω k ↦ ctmcExcursion x₀ ω k) ∘ Ψ) =ᵐ[μProd]
      (fun q k ↦ (q.1 k, fun r ↦ if r < (q.1 k).length + 1 then q.2 k r else 0)) := by
    have havoid_one : ∀ᵐ e ∂νE, x₀ ∉ e := by
      rw [ae_iff, show {e : List S | ¬ x₀ ∉ e} = ⋃ e ∈ {e : List S | x₀ ∈ e}, ({e} : Set (List S))
        by ext e; simp]
      exact (measure_biUnion_null_iff (Set.to_countable _)).mpr fun _ he ↦
        excursionLaw_apply_singleton_of_mem he
    have hlift : ∀ᵐ q ∂μProd, ∀ j, x₀ ∉ q.1 j :=
      ae_all_iff.mpr fun j ↦
        (ae_map_iff ((measurable_pi_apply j).comp measurable_fst).aemeasurable
          MeasurableSet.of_discrete).mp <| by
          change (μProd.map ((fun b : ℕ → List S ↦ b j) ∘ Prod.fst)) _ = _
          rw [← Measure.map_map (measurable_pi_apply j) measurable_fst, Measure.map_fst_prod,
            measure_univ, one_smul, Measure.infinitePi_map_eval]; exact havoid_one
    filter_upwards [hlift] with q hq
    funext k; simp only [Function.comp_apply, ctmcExcursion_def, Ψ, visitIdx_def]
    have hexc_k := excursion_pathOfExcursions (a := x₀) k (fun j _ ↦ hq j)
    refine Prod.ext hexc_k ?_; dsimp only; funext r
    rw [hexc_k, visitIdx_pathOfExcursions x₀ hq k]
    split_ifs with hr
    · rw [splitIndex_eq_of_spec hr rfl]
    · rfl
  rw [Measure.map_congr hae_comp]
  let g₁ : (ℕ → List S) × (ℕ → ℕ → ℝ) → ℕ → List S × (ℕ → ℝ) := fun q k ↦ (q.1 k, q.2 k)
  let g₂ : (ℕ → List S × (ℕ → ℝ)) → ℕ → List S × (ℕ → ℝ) :=
    fun w k ↦ ((w k).1, fun r ↦ if r < (w k).1.length + 1 then (w k).2 r else 0)
  have hg₁ : Measurable g₁ := measurable_pi_iff.mpr fun k ↦
    ((measurable_pi_apply k).comp measurable_fst).prodMk
      ((measurable_pi_apply k).comp measurable_snd)
  have hg₂ : Measurable g₂ := measurable_pi_iff.mpr fun k ↦
    measurable_padExcursion.comp (measurable_pi_apply k)
  change μProd.map (g₂ ∘ g₁) = _
  rw [← Measure.map_map hg₂ hg₁, map_prod_infinitePi_eq_infinitePi_prod νE νU,
    Measure.infinitePi_map_pi (fun _ : ℕ ↦ νE.prod νU) (fun _ ↦ measurable_padExcursion)]
  rfl

private lemma hasLaw_ctmcExcursion_apply {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) {x₀ : S} (hrec : (jumpKernel Q hQ hpos).IsRecurrent x₀)
    (k : ℕ) :
    HasLaw (fun ω ↦ ctmcExcursion x₀ ω k) (ctmcExcursionLaw Q hQ hpos x₀)
      (jumpCTMCLaw Q hQ hpos x₀) := by
  refine ⟨(measurable_ctmcExcursion x₀ k).aemeasurable, ?_⟩
  change (jumpCTMCLaw Q hQ hpos x₀).map
    ((fun w : ℕ → List S × (ℕ → ℝ) ↦ w k) ∘ fun ω j ↦ ctmcExcursion x₀ ω j) = _
  rw [← Measure.map_map (measurable_pi_apply k)
    (measurable_pi_iff.mpr fun j ↦ measurable_ctmcExcursion x₀ j),
    (hasLaw_ctmcExcursion_infinitePi hQ hpos hrec).map_eq, Measure.infinitePi_map_eval]

/-- Under recurrence of $x_0$, the continuous-time regenerative excursions `ctmcExcursion x₀ ω k`
are mutually independent under `jumpCTMCLaw`. -/
theorem iIndepFun_ctmcExcursion {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) {x₀ : S} (hrec : (jumpKernel Q hQ hpos).IsRecurrent x₀) :
    iIndepFun (fun k ω ↦ ctmcExcursion x₀ ω k) (jumpCTMCLaw Q hQ hpos x₀) :=
  (iIndepFun_iff_hasLaw_Pi_infinitePi (hasLaw_ctmcExcursion_apply hQ hpos hrec)
    (hasLaw_ctmcExcursion_infinitePi hQ hpos hrec).aemeasurable).mpr
    (hasLaw_ctmcExcursion_infinitePi hQ hpos hrec)

/-- Under recurrence of $x_0$, every regenerative excursion `ctmcExcursion x₀ ω k` has the same
distribution as the initial excursion `ctmcExcursion x₀ ω 0`. -/
theorem identDistrib_ctmcExcursion {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) {x₀ : S} (hrec : (jumpKernel Q hQ hpos).IsRecurrent x₀)
    (k : ℕ) :
    IdentDistrib (fun ω ↦ ctmcExcursion x₀ ω k) (fun ω ↦ ctmcExcursion x₀ ω 0)
      (jumpCTMCLaw Q hQ hpos x₀) (jumpCTMCLaw Q hQ hpos x₀) :=
  (hasLaw_ctmcExcursion_apply hQ hpos hrec k).identDistrib
    (hasLaw_ctmcExcursion_apply hQ hpos hrec 0)

private lemma ae_infinite_visits_jumpCTMCLaw {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) {x₀ : S} (hrec : (jumpKernel Q hQ hpos).IsRecurrent x₀) :
    ∀ᵐ ω ∂jumpCTMCLaw Q hQ hpos x₀, {n | ω.1 n = x₀}.Infinite :=
  (ae_map_iff measurable_fst.aemeasurable
    (measurableSet_setOf_infinite_setOf_eq (fun n ↦ measurable_pi_apply n)
      (measurableSet_singleton x₀))).mp
    ((jumpCTMCLaw_map_fst hQ hpos x₀).symm ▸
      (jumpKernel Q hQ hpos).ae_infinite_setOf_eq_markovChainLaw_dirac
        (Kernel.isRecurrent_iff.mp hrec))

/-- Almost surely under recurrence of $x_0$, every cycle step count equals the corresponding
excursion length plus one. -/
theorem ae_cycleSteps_eq_excursion_length_add_one {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) {x₀ : S} (hrec : (jumpKernel Q hQ hpos).IsRecurrent x₀) :
    ∀ᵐ ω ∂jumpCTMCLaw Q hQ hpos x₀,
      ∀ k, cycleSteps x₀ ω k = (ctmcExcursion x₀ ω k).1.length + 1 := by
  filter_upwards [ae_infinite_visits_jumpCTMCLaw hQ hpos hrec] with ω hω k
  simpa only [cycleSteps_def, ctmcExcursion_def] using
    returnGap_eq_length_excursion_add_one (X := fun n (y : ℕ → S) ↦ y n)
      (exists_visitCount_of_infinite hω (k + 1))

/-- Almost surely under recurrence of $x_0$, every continuous-time cycle duration equals the
holding-time sum computed deterministically from `ctmcExcursion x₀ ω k`. -/
theorem ae_cycleDuration_eq_excursion_sum {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) {x₀ : S} (hrec : (jumpKernel Q hQ hpos).IsRecurrent x₀) :
    ∀ᵐ ω ∂jumpCTMCLaw Q hQ hpos x₀,
      ∀ k, cycleDuration Q x₀ ω k = excursionDuration Q x₀ (ctmcExcursion x₀ ω k) := by
  filter_upwards [ae_infinite_visits_jumpCTMCLaw hQ hpos hrec] with ω hω k
  have hlt := visitTime_strictMono_of_infinite hω (Nat.lt_succ_self k)
  have hgap : visitTime ω.1 x₀ (k + 1) - visitTime ω.1 x₀ k = (excursion ω.1 x₀ k).length + 1 := by
    simpa only [returnGap_def] using returnGap_eq_length_excursion_add_one
      (X := fun n (y : ℕ → S) ↦ y n) (exists_visitCount_of_infinite hω (k + 1))
  have hadd : visitTime ω.1 x₀ (k + 1) =
      visitTime ω.1 x₀ k + ((excursion ω.1 x₀ k).length + 1) := by omega
  have hloop := loopPath_singleton_excursion_of_infinite hω k
  rw [cycleDuration_def, ctmcRegenEpoch_def, ctmcRegenEpoch_def, visitIdx_def, visitIdx_def,
    jumpEpoch_def, jumpEpoch_def, hadd, Finset.sum_range_add, add_sub_cancel_left,
    excursionDuration_def, ctmcExcursion_def]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr' : r < (excursion ω.1 x₀ k).length + 1 := Finset.mem_range.mp hr
  simp only [hr', ↓reduceIte, holdingTime_def]; congr 2
  have hlen : (loopPath x₀ [excursion ω.1 x₀ k]).length = (excursion ω.1 x₀ k).length + 2 := by
    rw [length_loopPath, loopSteps_cons, loopSteps_nil, Nat.add_zero]
  rw [loopPathAt_def, List.getD_eq_getElem _ _ (by omega),
    List.getElem_of_eq hloop (i := r) (by omega), List.getElem_map]
  simp only [List.Ico, List.getElem_range', one_mul]
end RegenerativeLaw

/-! ### Part 4: Finite Cycle Moments & Master Wald / Occupation Expectation Formula -/

section CycleMoments
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- Expected number of visits to state $x$ during one regenerative excursion of `jumpKernel Q`
started from $x_0$, as a real number. -/
def excursionOccupation (Q : S → S → ℝ) (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) (x₀ x : S) : ℝ :=
  ((jumpKernel Q hQ hpos).excursionMeasure x₀ {x}).toReal

lemma excursionOccupation_def (Q : S → S → ℝ) (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) (x₀ x : S) :
    excursionOccupation Q hQ hpos x₀ x =
      ((jumpKernel Q hQ hpos).excursionMeasure x₀ {x}).toReal := (rfl)

private lemma excursionMeasure_singleton_ne_top {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) [Kernel.IsIrreducible Measure.count (jumpKernel Q hQ hpos)]
    (x₀ x : S) : (jumpKernel Q hQ hpos).excursionMeasure x₀ {x} ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [Kernel.excursionMeasure_univ]; exact
    ((jumpKernel Q hQ hpos).isPositiveRecurrent_of_finite x₀).meanReturnTime_ne_top)
    (measure_mono (Set.subset_univ _))

/-- Under irreducibility of `jumpKernel Q`, every state $x \in S$ has strictly positive expected
excursion occupation count `excursionOccupation Q hQ hpos x₀ x > 0`. -/
theorem excursionOccupation_pos {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) [Kernel.IsIrreducible Measure.count (jumpKernel Q hQ hpos)]
    (x₀ x : S) : 0 < excursionOccupation Q hQ hpos x₀ x :=
  ENNReal.toReal_pos
    ((Kernel.excursionMeasure_singleton_pos_iff_reaches (κ := jumpKernel Q hQ hpos) x₀ x).mpr
      (Kernel.isIrreducible_count_iff_forall_reaches.mp inferInstance x₀ x)).ne'
    (excursionMeasure_singleton_ne_top hQ hpos x₀ x)

private lemma ae_cycleSteps_zero_eq_hittingAfter {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) [Kernel.IsIrreducible Measure.count (jumpKernel Q hQ hpos)]
    (x₀ : S) :
    ∀ᵐ ω ∂jumpCTMCLaw Q hQ hpos x₀,
      (cycleSteps x₀ ω 0 : WithTop ℕ) = hittingAfter (fun k (y : ℕ → S) ↦ y k) {x₀} 1 ω.1 := by
  filter_upwards [ae_infinite_visits_jumpCTMCLaw hQ hpos
    (Kernel.isRecurrent_of_finite (κ := jumpKernel Q hQ hpos) x₀),
    ae_jumpChain_apply_zero hQ hpos x₀] with ω hinf h0
  have hsum := successiveVisit_eq_sum_returnGap (X := fun k (y : ℕ → S) ↦ y k)
    (exists_visitCount_of_infinite hinf 1) h0
  rw [Finset.sum_range_one, successiveVisit_one_eq_hittingAfter_of_zero h0] at hsum
  exact hsum.symm

/-- Under irreducibility of `jumpKernel Q`, the first cycle step count is integrable under
`jumpCTMCLaw`. -/
theorem integrable_cycleSteps {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) [Kernel.IsIrreducible Measure.count (jumpKernel Q hQ hpos)]
    (x₀ : S) :
    Integrable (fun ω ↦ (cycleSteps x₀ ω 0 : ℝ)) (jumpCTMCLaw Q hQ hpos x₀) := by
  have hposrec := (jumpKernel Q hQ hpos).isPositiveRecurrent_of_finite x₀
  have hm := measurable_returnGap (fun n ↦ measurable_pi_apply n) (measurableSet_singleton x₀) 0
  refine ⟨((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp
    (hm.comp measurable_fst)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral,
    show ∫⁻ ω, ‖(cycleSteps x₀ ω 0 : ℝ)‖ₑ ∂jumpCTMCLaw Q hQ hpos x₀ =
        ∫⁻ y, (returnGap (fun n (w : ℕ → S) ↦ w n) x₀ 0 y : ℝ≥0∞)
          ∂markovChainLaw (Measure.dirac x₀) (jumpKernel Q hQ hpos) by
      rw [← jumpCTMCLaw_map_fst hQ hpos x₀]
      have hcast_m :
          Measurable (fun y : ℕ → S ↦ (returnGap (fun n (w : ℕ → S) ↦ w n) x₀ 0 y : ℝ≥0∞)) :=
        (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ≥0∞))).comp hm
      rw [lintegral_map hcast_m measurable_fst]
      exact lintegral_congr fun _ ↦ by simp [cycleSteps_def],
    hposrec.isRecurrent.lintegral_returnGap 0]
  exact hposrec.meanReturnTime_lt_top

private lemma tsum_markovChainLaw_lt_hitReturn_eq_excursionMeasure {Q : S → S → ℝ}
    (hQ : IsNonnegOffDiag Q) (hpos : ∀ x, 0 < outgoingRate Q x) (x₀ x : S) :
    ∑' r : ℕ, markovChainLaw (Measure.dirac x₀) (jumpKernel Q hQ hpos)
        ({w : ℕ → S | (r : WithTop ℕ) < hittingAfter (fun k (z : ℕ → S) ↦ z k) {x₀} 1 w} ∩
          {w : ℕ → S | w r = x}) =
      (jumpKernel Q hQ hpos).excursionMeasure x₀ {x} := by
  rw [Kernel.excursionMeasure_apply (jumpKernel Q hQ hpos) x₀ (measurableSet_singleton x)]
  exact tsum_congr fun _ ↦ congrArg _ (Set.ext fun _ ↦ by simp)

private lemma markovChainLaw_step_before_return {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) (x₀ x y : S) (r : ℕ) :
    markovChainLaw (Measure.dirac x₀) (jumpKernel Q hQ hpos)
        ({w : ℕ → S | (r : WithTop ℕ) < hittingAfter (fun k (z : ℕ → S) ↦ z k) {x₀} 1 w} ∩
          {w : ℕ → S | w r = x ∧ w (r + 1) = y}) =
      markovChainLaw (Measure.dirac x₀) (jumpKernel Q hQ hpos)
        ({w : ℕ → S | (r : WithTop ℕ) < hittingAfter (fun k (z : ℕ → S) ↦ z k) {x₀} 1 w} ∩
          {w : ℕ → S | w r = x}) * jumpKernel Q hQ hpos x {y} := by
  let B : Set (ℕ → S) :=
    {w | (r : WithTop ℕ) < hittingAfter (fun k (z : ℕ → S) ↦ z k) {x₀} 1 w} ∩ {w | w r = x}
  have hB : MeasurableSet[Filtration.piLE r] B :=
    (measurableSet_lt_hitReturn x₀ r).inter
      ((measurableSet_singleton x).preimage (Filtration.adapted_piLE r))
  rw [show ({w : ℕ → S | (r : WithTop ℕ) < hittingAfter (fun k (z : ℕ → S) ↦ z k) {x₀} 1 w} ∩
        {w : ℕ → S | w r = x ∧ w (r + 1) = y}) = B ∩ (fun w : ℕ → S ↦ w (r + 1)) ⁻¹' {y} by
      ext w; simp [B, and_assoc],
    Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac x₀) (jumpKernel Q hQ hpos) r
      hB (measurableSet_singleton y),
    setLIntegral_congr_fun (Filtration.le _ r _ hB) (fun _ hw ↦ by rw [hw.2]),
    setLIntegral_const, mul_comm]

private lemma integrable_tsum_of_summable_norm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℕ → α → ℝ} (hFm : ∀ r, Measurable (F r)) (hFi : ∀ r, Integrable (F r) μ)
    (hFs : Summable fun r ↦ ∫ a, ‖F r a‖ ∂μ) : Integrable (fun a ↦ ∑' r : ℕ, F r a) μ := by
  refine ⟨(AEMeasurable.tsum fun r ↦ (hFm r).aemeasurable).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt (lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm) ?_
  rw [lintegral_tsum fun r ↦ (hFm r).eNorm.aemeasurable]
  simp_rw [fun r ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hFi r)).symm,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hFs]
  exact ENNReal.ofReal_lt_top

private lemma integrable_and_integral_cycle_general {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) [Kernel.IsIrreducible Measure.count (jumpKernel Q hQ hpos)]
    (x₀ : S) (f : S → S → ℝ) (g : S → ℝ) :
    Integrable (cycleStepSum Q x₀ f g) (jumpCTMCLaw Q hQ hpos x₀) ∧
      ∫ ω, cycleStepSum Q x₀ f g ω ∂jumpCTMCLaw Q hQ hpos x₀ =
        ∑ x : S, (excursionOccupation Q hQ hpos x₀ x / outgoingRate Q x) *
          ((∑ y ∈ Finset.univ.erase x, Q x y * f x y) - g x) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := instIsProbExpOne
  set μ := jumpCTMCLaw Q hQ hpos x₀
  set P := markovChainLaw (Measure.dirac x₀) (jumpKernel Q hQ hpos)
  set ν := Measure.infinitePi fun _ : ℕ ↦ expMeasure (1 : ℝ)
  have hμ_eq : μ = P.prod ν := jumpCTMCLaw_def Q hQ hpos x₀
  let A : ℕ → Set (ℕ → S) :=
    fun r ↦ {w | (r : WithTop ℕ) < hittingAfter (fun k (y : ℕ → S) ↦ y k) {x₀} 1 w}
  let φ : ℕ → (ℕ → S) → ℝ := fun r w ↦ (A r).indicator (fun z ↦ f (z r) (z (r + 1))) w
  let ψ : ℕ → (ℕ → S) → ℝ := fun r w ↦ (A r).indicator (fun z ↦ g (z r) / outgoingRate Q (z r)) w
  let F : ℕ → JumpCTMCPath S → ℝ := fun r ω ↦ φ r ω.1 - ψ r ω.1 * ω.2 r
  have hφ_meas (r : ℕ) : Measurable (φ r) := by
    have hpair : Measurable (fun z : ℕ → S ↦ (z r, z (r + 1))) :=
      (measurable_pi_apply r).prodMk (measurable_pi_apply (r + 1))
    have hstep_m : Measurable (fun z : ℕ → S ↦ f (z r) (z (r + 1))) :=
      (Measurable.of_discrete (f := fun p : S × S ↦ f p.1 p.2)).comp hpair
    exact hstep_m.indicator (measurableSet_lt_hitReturn_ambient x₀ r)
  have hψ_meas (r : ℕ) : Measurable (ψ r) :=
    ((Measurable.of_discrete (f := fun x ↦ g x / outgoingRate Q x)).comp
      (measurable_pi_apply r)).indicator (measurableSet_lt_hitReturn_ambient x₀ r)
  have hF_meas (r : ℕ) : Measurable (F r) :=
    ((hφ_meas r).comp measurable_fst).sub
      (((hψ_meas r).comp measurable_fst).mul ((measurable_pi_apply r).comp measurable_snd))
  let Mf : ℝ := ∑ p : S × S, |f p.1 p.2|
  let Mg : ℝ := ∑ x : S, |g x| / outgoingRate Q x
  have hφ_le (r : ℕ) (w : ℕ → S) : ‖φ r w‖ ≤ (A r).indicator (fun _ ↦ Mf) w := by
    by_cases hw : w ∈ A r
    · rw [Set.indicator_of_mem hw]; simp only [φ, Set.indicator_of_mem hw, Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun p : S × S ↦ |f p.1 p.2|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (w r, w (r + 1)))
    · simp [φ, hw]
  have hψ_le (r : ℕ) (w : ℕ → S) : ‖ψ r w‖ ≤ (A r).indicator (fun _ ↦ Mg) w := by
    by_cases hw : w ∈ A r
    · rw [Set.indicator_of_mem hw]
      simp only [ψ, Set.indicator_of_mem hw, Real.norm_eq_abs, abs_div, abs_of_pos (hpos (w r))]
      exact Finset.single_le_sum (f := fun z ↦ |g z| / outgoingRate Q z)
        (fun z _ ↦ div_nonneg (abs_nonneg _) (hpos z).le) (Finset.mem_univ (w r))
    · simp [ψ, hw]
  have hφ_int (r : ℕ) : Integrable (φ r) P :=
    ((integrable_const Mf).indicator (measurableSet_lt_hitReturn_ambient x₀ r)).mono'
      (hφ_meas r).aestronglyMeasurable (Eventually.of_forall (hφ_le r))
  have hψ_int (r : ℕ) : Integrable (ψ r) P :=
    ((integrable_const Mg).indicator (measurableSet_lt_hitReturn_ambient x₀ r)).mono'
      (hψ_meas r).aestronglyMeasurable (Eventually.of_forall (hψ_le r))
  have hclk_int (r : ℕ) : Integrable (fun u : ℕ → ℝ ↦ u r) ν := by
    have h1 : Integrable (fun x : ℝ ↦ x) (expMeasure 1) := by
      simpa only [pow_one] using integrable_pow_expMeasure (r := (1 : ℝ)) one_pos 1
    rw [← Measure.infinitePi_map_eval (fun _ : ℕ ↦ expMeasure 1) r] at h1
    exact (integrable_map_measure (g := fun x : ℝ ↦ x) aestronglyMeasurable_id
      (measurable_pi_apply r).aemeasurable).mp h1
  have hclk_mean (r : ℕ) : ∫ u, u r ∂ν = 1 := by
    have h := integral_map (μ := ν) (φ := fun u : ℕ → ℝ ↦ u r) (f := fun x : ℝ ↦ x)
      (measurable_pi_apply r).aemeasurable aestronglyMeasurable_id
    rw [Measure.infinitePi_map_eval, integral_id_expMeasure one_pos, inv_one] at h; exact h.symm
  have hF_int (r : ℕ) : Integrable (F r) μ :=
    ((hφ_int r).comp_fst ν).sub ((hψ_int r).mul_prod (hclk_int r))
  have hsum_P : Summable (fun r : ℕ ↦ (P (A r)).toReal) := ENNReal.summable_toReal <| by
    rw [show ∑' r : ℕ, P (A r) = (jumpKernel Q hQ hpos).meanReturnTime x₀ by
      rw [← Kernel.excursionMeasure_univ, Kernel.excursionMeasure_apply _ _ MeasurableSet.univ]
      exact tsum_congr fun r ↦ congrArg P (Set.ext fun w ↦ by simp [A])]
    exact ((jumpKernel Q hQ hpos).isPositiveRecurrent_of_finite x₀).meanReturnTime_ne_top
  have hsum_norm : Summable (fun r : ℕ ↦ ∫ ω, ‖F r ω‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
      (hsum_P.mul_left (Mf + Mg))
    have hpt : ∀ᵐ ω ∂μ, ‖F r ω‖ ≤
        (A r).indicator (fun _ ↦ Mf) ω.1 + (A r).indicator (fun _ ↦ Mg) ω.1 * ω.2 r := by
      filter_upwards [ae_clock_pos hQ hpos x₀] with ω hclk
      calc ‖F r ω‖ ≤ ‖φ r ω.1‖ + ‖ψ r ω.1 * ω.2 r‖ := norm_sub_le _ _
        _ = ‖φ r ω.1‖ + ‖ψ r ω.1‖ * ω.2 r := by
            rw [norm_mul, Real.norm_of_nonneg (hclk r).le]
        _ ≤ _ := add_le_add (hφ_le r ω.1) (mul_le_mul_of_nonneg_right (hψ_le r ω.1) (hclk r).le)
    have hdom1 : Integrable (fun ω : JumpCTMCPath S ↦ (A r).indicator (fun _ ↦ Mf) ω.1) μ :=
      ((integrable_const Mf).indicator (measurableSet_lt_hitReturn_ambient x₀ r)).comp_fst ν
    have hdom2 : Integrable (fun ω : JumpCTMCPath S ↦
        (A r).indicator (fun _ ↦ Mg) ω.1 * ω.2 r) μ :=
      ((integrable_const Mg).indicator (measurableSet_lt_hitReturn_ambient x₀ r)).mul_prod
        (hclk_int r)
    refine (integral_mono_ae (hF_int r).norm (hdom1.add hdom2) hpt).trans_eq ?_
    change ∫ ω, ((A r).indicator (fun _ ↦ Mf) ω.1 + (A r).indicator (fun _ ↦ Mg) ω.1 * ω.2 r) ∂μ = _
    rw [integral_add hdom1 hdom2, hμ_eq]
    have hI1 : ∫ ω : (ℕ → S) × (ℕ → ℝ), (A r).indicator (fun _ ↦ Mf) ω.1 ∂(P.prod ν) =
        (∫ w, (A r).indicator (fun _ ↦ Mf) w ∂P) * ∫ _ : ℕ → ℝ, (1 : ℝ) ∂ν := by
      simpa only [mul_one] using integral_prod_mul (μ := P) (ν := ν)
        ((A r).indicator fun _ ↦ Mf) (fun _ ↦ (1 : ℝ))
    have hI2 : ∫ ω : (ℕ → S) × (ℕ → ℝ),
        (A r).indicator (fun _ ↦ Mg) ω.1 * ω.2 r ∂(P.prod ν) =
        (∫ w, (A r).indicator (fun _ ↦ Mg) w ∂P) * ∫ u, u r ∂ν :=
      integral_prod_mul (μ := P) (ν := ν) ((A r).indicator fun _ ↦ Mg) (fun u ↦ u r)
    rw [hI1, hI2, hclk_mean r, mul_one, integral_const, Measure.real, measure_univ,
      ENNReal.toReal_one, one_smul, mul_one,
      integral_indicator_const _ (measurableSet_lt_hitReturn_ambient x₀ r),
      integral_indicator_const _ (measurableSet_lt_hitReturn_ambient x₀ r),
      smul_eq_mul, smul_eq_mul, Measure.real]
    ring
  have hF_ae : cycleStepSum Q x₀ f g =ᵐ[μ] fun ω ↦ ∑' r : ℕ, F r ω :=
    (ae_cycleSteps_zero_eq_hittingAfter hQ hpos x₀).mono fun ω hT ↦ by
      rw [cycleStepSum_def, ← tsum_indicator_lt_hitReturn hT]
      refine tsum_congr fun r ↦ ?_
      change (A r).indicator (fun _ ↦ f (ω.1 r) (ω.1 (r + 1)) - g (ω.1 r) * holdingTime Q ω r)
          ω.1 = F r ω
      by_cases hr : ω.1 ∈ A r
      · simp only [F, φ, ψ, Set.indicator_of_mem hr, holdingTime_def]; ring
      · simp only [F, φ, ψ, Set.indicator_of_notMem hr, zero_mul, sub_zero]
  refine ⟨(integrable_tsum_of_summable_norm hF_meas hF_int hsum_norm).congr hF_ae.symm, ?_⟩
  have hstep (r : ℕ) : ∫ ω, F r ω ∂μ =
      ∑ x : S, (P (A r ∩ {w : ℕ → S | w r = x})).toReal *
        (((∑ y ∈ Finset.univ.erase x, Q x y * f x y) - g x) / outgoingRate Q x) := by
    rw [show ∫ ω, F r ω ∂μ = (∫ w, φ r w ∂P) - ∫ w, ψ r w ∂P by
      rw [hμ_eq]
      change ∫ ω : (ℕ → S) × (ℕ → ℝ), (φ r ω.1 - ψ r ω.1 * ω.2 r) ∂(P.prod ν) = _
      rw [integral_sub ((hφ_int r).comp_fst ν) ((hψ_int r).mul_prod (hclk_int r))]
      have hI1 : ∫ ω : (ℕ → S) × (ℕ → ℝ), φ r ω.1 ∂(P.prod ν) =
          (∫ w, φ r w ∂P) * ∫ _ : ℕ → ℝ, (1 : ℝ) ∂ν := by
        simpa only [mul_one] using integral_prod_mul (μ := P) (ν := ν) (φ r) (fun _ ↦ (1 : ℝ))
      have hI2 : ∫ ω : (ℕ → S) × (ℕ → ℝ), ψ r ω.1 * ω.2 r ∂(P.prod ν) =
          (∫ w, ψ r w ∂P) * ∫ u, u r ∂ν :=
        integral_prod_mul (μ := P) (ν := ν) (ψ r) (fun u ↦ u r)
      rw [hI1, hI2, hclk_mean r, mul_one, integral_const, Measure.real, measure_univ,
        ENNReal.toReal_one, one_smul, mul_one]]
    have hset_x (x : S) : MeasurableSet (A r ∩ {z : ℕ → S | z r = x}) :=
      (measurableSet_lt_hitReturn_ambient x₀ r).inter
        ((measurableSet_singleton x).preimage (measurable_pi_apply r))
    have hset_xy (x y : S) : MeasurableSet (A r ∩ {z : ℕ → S | z r = x ∧ z (r + 1) = y}) := by
      rw [show A r ∩ {z : ℕ → S | z r = x ∧ z (r + 1) = y} =
          (A r ∩ {z : ℕ → S | z r = x}) ∩ (fun z : ℕ → S ↦ z (r + 1)) ⁻¹' {y} by
        ext z; simp [and_assoc]]
      exact (hset_x x).inter ((measurableSet_singleton y).preimage (measurable_pi_apply (r + 1)))
    have hφ_eq : ∫ w, φ r w ∂P = ∑ x : S, (P (A r ∩ {z : ℕ → S | z r = x})).toReal *
        ((∑ y ∈ Finset.univ.erase x, Q x y * f x y) / outgoingRate Q x) := by
      have hd (w : ℕ → S) : φ r w = ∑ x : S, ∑ y : S,
          (A r ∩ {z : ℕ → S | z r = x ∧ z (r + 1) = y}).indicator (fun _ ↦ f x y) w := by
        rw [Finset.sum_eq_single (w r) (fun x _ hx ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [Ne.symm hx]) (fun h ↦ absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single (w (r + 1)) (fun y _ hy ↦ by simp [Ne.symm hy])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
        by_cases hw : w ∈ A r <;> simp [φ, hw]
      simp_rw [hd]
      rw [integral_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦
        (integrable_const _).indicator (hset_xy x y)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [integral_finsetSum _ fun y _ ↦ (integrable_const _).indicator (hset_xy x y)]
      have hxy (y : S) : ∫ w, (A r ∩ {z : ℕ → S | z r = x ∧ z (r + 1) = y}).indicator
            (fun _ ↦ f x y) w ∂P =
          (P (A r ∩ {z : ℕ → S | z r = x})).toReal * (jumpMatrix Q x y * f x y) := by
        rw [integral_indicator_const _ (hset_xy x y), smul_eq_mul, Measure.real,
          markovChainLaw_step_before_return hQ hpos x₀ x y r, ENNReal.toReal_mul,
          jumpKernel_apply_singleton, ENNReal.toReal_ofReal (jumpMatrix_nonneg hQ hpos x y),
          mul_assoc]
      rw [Finset.sum_congr rfl fun y _ ↦ hxy y, ← Finset.mul_sum,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), jumpMatrix_diag, zero_mul,
        zero_add, Finset.sum_div]
      congr 1; exact Finset.sum_congr rfl fun y hy ↦ by
        rw [jumpMatrix_of_ne Q (Finset.ne_of_mem_erase hy).symm]; ring
    have hψ_eq : ∫ w, ψ r w ∂P = ∑ x : S, (P (A r ∩ {z : ℕ → S | z r = x})).toReal *
        (g x / outgoingRate Q x) := by
      have hd (w : ℕ → S) : ψ r w = ∑ x : S,
          (A r ∩ {z : ℕ → S | z r = x}).indicator (fun _ ↦ g x / outgoingRate Q x) w := by
        rw [Finset.sum_eq_single (w r) (fun x _ hx ↦ by simp [Ne.symm hx])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        by_cases hw : w ∈ A r <;> simp [ψ, hw]
      simp_rw [hd]
      rw [integral_finsetSum _ fun x _ ↦ (integrable_const _).indicator (hset_x x)]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [integral_indicator_const _ (hset_x x), smul_eq_mul, Measure.real]
    rw [hφ_eq, hψ_eq, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [integral_congr_ae hF_ae, ← integral_tsum_of_summable_integral_norm hF_int hsum_norm,
    tsum_congr hstep, Summable.tsum_finsetSum fun x _ ↦
      (ENNReal.summable_toReal (by
        rw [tsum_markovChainLaw_lt_hitReturn_eq_excursionMeasure hQ hpos x₀ x]
        exact excursionMeasure_singleton_ne_top hQ hpos x₀ x)).mul_right _]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [tsum_mul_right, ← ENNReal.tsum_toReal_eq (fun r ↦ measure_ne_top P _),
    tsum_markovChainLaw_lt_hitReturn_eq_excursionMeasure hQ hpos x₀ x, ← excursionOccupation_def]
  ring

/-- Under irreducibility of `jumpKernel Q`, `cycleStepSum Q x₀ f g` is integrable for every
edge functional $f : S \to S \to \mathbb{R}$ and state cost $g : S \to \mathbb{R}$. -/
theorem integrable_cycleStepSum {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) [Kernel.IsIrreducible Measure.count (jumpKernel Q hQ hpos)]
    (x₀ : S) (f : S → S → ℝ) (g : S → ℝ) :
    Integrable (cycleStepSum Q x₀ f g) (jumpCTMCLaw Q hQ hpos x₀) :=
  (integrable_and_integral_cycle_general hQ hpos x₀ f g).1

/-- **Master cycle-sum Wald / occupation expectation formula.** Under irreducibility of
`jumpKernel Q`, for every edge weight $f : S \to S \to \mathbb{R}$ and state rate $g : S \to
\mathbb{R}$,
$\mathbb{E}_{x_0}[\mathrm{cycleStepSum}(Q, x_0, f, g)]
 = \sum_{x \in S} \frac{\gamma_{x_0}(x)}{q(x)}\bigl(\sum_{y \neq x} Q(x, y) f(x, y) - g(x)\bigr)$.
-/
theorem integral_cycleStepSum_eq {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) [Kernel.IsIrreducible Measure.count (jumpKernel Q hQ hpos)]
    (x₀ : S) (f : S → S → ℝ) (g : S → ℝ) :
    ∫ ω, cycleStepSum Q x₀ f g ω ∂jumpCTMCLaw Q hQ hpos x₀ =
      ∑ x : S, (excursionOccupation Q hQ hpos x₀ x / outgoingRate Q x) *
        ((∑ y ∈ Finset.univ.erase x, Q x y * f x y) - g x) :=
  (integrable_and_integral_cycle_general hQ hpos x₀ f g).2

/-- **Pure jump-sum Wald / occupation formula over one regenerative cycle.** For any edge weight
$f : S \to S \to \mathbb{R}$ on an irreducible finite-state CTMC, the expected sum of
$f(X_r, X_{r+1})$ over the first regenerative cycle equals
$\sum_{x \in S} (\gamma_{x_0}(x) / q(x)) \sum_{y \neq x} Q(x, y)\,f(x, y)$. -/
theorem integral_cycleJumpSum_eq {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) [Kernel.IsIrreducible Measure.count (jumpKernel Q hQ hpos)]
    (x₀ : S) (f : S → S → ℝ) :
    ∫ ω, (∑ r ∈ Finset.range (cycleSteps x₀ ω 0), f (ω.1 r) (ω.1 (r + 1)))
        ∂jumpCTMCLaw Q hQ hpos x₀ =
      ∑ x : S, (excursionOccupation Q hQ hpos x₀ x / outgoingRate Q x) *
        ∑ y ∈ Finset.univ.erase x, Q x y * f x y := by
  simpa only [cycleStepSum_def, zero_mul, sub_zero] using
    integral_cycleStepSum_eq hQ hpos x₀ f (fun _ ↦ 0)

private lemma ae_cycleDuration_zero_eq_cycleStepSum {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) (x₀ : S) :
    (fun ω ↦ cycleDuration Q x₀ ω 0) =ᵐ[jumpCTMCLaw Q hQ hpos x₀]
      cycleStepSum Q x₀ (fun _ _ ↦ 0) (fun _ ↦ -1) := by
  filter_upwards [ae_jumpChain_apply_zero hQ hpos x₀] with ω h0
  simp only [cycleStepSum_def, cycleDuration_def, ctmcRegenEpoch_def, visitIdx_def,
    visitTime_zero_of_eq h0, cycleSteps_def, returnGap_def, Nat.sub_zero, jumpEpoch_def,
    Finset.range_zero, Finset.sum_empty, sub_zero, neg_mul, one_mul, zero_sub, neg_neg]

/-- Under irreducibility of `jumpKernel Q`, the first regenerative cycle duration is integrable
under `jumpCTMCLaw`. -/
theorem integrable_cycleDuration {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) [Kernel.IsIrreducible Measure.count (jumpKernel Q hQ hpos)]
    (x₀ : S) :
    Integrable (fun ω ↦ cycleDuration Q x₀ ω 0) (jumpCTMCLaw Q hQ hpos x₀) :=
  (integrable_cycleStepSum hQ hpos x₀ (fun _ _ ↦ 0) (fun _ ↦ -1)).congr
    (ae_cycleDuration_zero_eq_cycleStepSum hQ hpos x₀).symm

/-- **Mean regenerative cycle duration formula.** Under irreducibility of `jumpKernel Q`,
$\mathbb{E}_{x_0}[\tau^{(0)}] = \sum_{x \in S} \gamma_{x_0}(x) / \mathrm{outgoingRate}(Q, x)$. -/
theorem integral_cycleDuration_eq {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q)
    (hpos : ∀ x, 0 < outgoingRate Q x) [Kernel.IsIrreducible Measure.count (jumpKernel Q hQ hpos)]
    (x₀ : S) :
    ∫ ω, cycleDuration Q x₀ ω 0 ∂jumpCTMCLaw Q hQ hpos x₀ =
      ∑ x : S, excursionOccupation Q hQ hpos x₀ x / outgoingRate Q x := by
  rw [integral_congr_ae (ae_cycleDuration_zero_eq_cycleStepSum hQ hpos x₀),
    integral_cycleStepSum_eq]
  simp only [mul_zero, Finset.sum_const_zero, zero_sub, neg_neg, mul_one]
end CycleMoments

/-! ### Part 5: Discrete Renewal SLLN & Tail-Element Vanishing -/

section DiscreteRenewalSLLN

/-- **Tail-element vanishing under the strong law of large numbers.** For any pairwise independent,
identically distributed integrable sequence $X : \mathbb{N} \to \Omega \to \mathbb{R}$,
$X_k / k \to 0$ almost surely. -/
theorem ae_tendsto_div_nat_zero_of_iid {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (hint : Integrable (X 0) μ)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ X k ω / (k : ℝ)) atTop (𝓝 0) := by
  filter_upwards [strong_law_ae_real X hint hindep hident] with ω hω
  have hratio : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_div_atTop_nhds_zero_nat 1)
    rw [add_zero] at h1
    refine h1.congr' <| (eventually_gt_atTop 0).mono fun k hk ↦ ?_
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    push_cast; field_simp [hk0]
  have hleft : Tendsto (fun k : ℕ ↦ (∑ i ∈ Finset.range (k + 1), X i ω) / (k : ℝ)) atTop
      (𝓝 (∫ y, X 0 y ∂μ)) := by
    have hprod := (hω.comp (tendsto_add_atTop_nat 1)).mul hratio; rw [mul_one] at hprod
    exact hprod.congr' <| (eventually_gt_atTop 0).mono fun k _ ↦
      div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
  have hdiff := hleft.sub hω; rw [sub_self] at hdiff
  exact hdiff.congr' <| (eventually_gt_atTop 0).mono fun k _ ↦ by
    rw [Finset.sum_range_succ, add_div, add_sub_cancel_left]

/-- Discrete renewal count `sSup {r | ∑ k < r, C k ≤ n}` for positive integer cycle lengths `C`. -/
def discreteRenewalCount (C : ℕ → ℕ) (n : ℕ) : ℕ :=
  sSup {r : ℕ | ∑ k ∈ Finset.range r, C k ≤ n}

lemma discreteRenewalCount_def (C : ℕ → ℕ) (n : ℕ) :
    discreteRenewalCount C n = sSup {r : ℕ | ∑ k ∈ Finset.range r, C k ≤ n} := (rfl)

private lemma bddAbove_discreteRenewalCount_set {C : ℕ → ℕ} (hC : ∀ k, 1 ≤ C k) (n : ℕ) :
    BddAbove {r : ℕ | ∑ k ∈ Finset.range r, C k ≤ n} :=
  ⟨n, fun r hr ↦ le_trans (by simpa using Finset.sum_le_sum fun k (_ : k ∈ Finset.range r) ↦ hC k)
    hr⟩

/-- Whenever every increment is at least $1$, the cumulative sum up to `discreteRenewalCount C n`
is at most $n$. -/
lemma sum_range_discreteRenewalCount_le {C : ℕ → ℕ} (hC : ∀ k, 1 ≤ C k) (n : ℕ) :
    ∑ k ∈ Finset.range (discreteRenewalCount C n), C k ≤ n :=
  Nat.sSup_mem ⟨0, by simp⟩ (bddAbove_discreteRenewalCount_set hC n)

/-- Whenever every increment is at least $1$, adding one more cycle strictly exceeds $n$. -/
lemma lt_sum_range_discreteRenewalCount_succ {C : ℕ → ℕ} (hC : ∀ k, 1 ≤ C k) (n : ℕ) :
    n < ∑ k ∈ Finset.range (discreteRenewalCount C n + 1), C k := by
  by_contra hle
  have hle' := le_csSup (bddAbove_discreteRenewalCount_set hC n) (not_lt.mp hle)
  rw [← discreteRenewalCount_def] at hle'; omega

private lemma tendsto_discreteRenewalCount_atTop {C : ℕ → ℕ} (hC : ∀ k, 1 ≤ C k) :
    Tendsto (discreteRenewalCount C) atTop atTop :=
  tendsto_atTop.mpr fun r ↦ eventually_atTop.mpr ⟨∑ k ∈ Finset.range r, C k, fun n hn ↦
    le_csSup (bddAbove_discreteRenewalCount_set hC n) hn⟩

/-- **Discrete renewal strong law of large numbers.** For pairwise independent, identically
distributed integrable cycle lengths $C_k \ge 1$ on a probability space, the mean cycle length is
strictly positive and `discreteRenewalCount (C · ω) n / n → (𝔼[C 0])⁻¹` almost surely. -/
theorem ae_tendsto_discreteRenewalCount_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {C : ℕ → Ω → ℕ}
    (hindep : Pairwise fun i j ↦ IndepFun (C i) (C j) μ)
    (hident : ∀ k, IdentDistrib (C k) (C 0) μ μ)
    (hpos : ∀ k ω, 1 ≤ C k ω)
    (hint : Integrable (fun ω ↦ (C 0 ω : ℝ)) μ) :
    0 < ∫ ω, (C 0 ω : ℝ) ∂μ ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (discreteRenewalCount (fun k ↦ C k ω) n : ℝ) / (n : ℝ))
        atTop (𝓝 (∫ ω, (C 0 ω : ℝ) ∂μ)⁻¹) := by
  set m := ∫ ω, (C 0 ω : ℝ) ∂μ
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one <| by
    simpa using integral_mono (integrable_const (1 : ℝ)) hint fun ω ↦ by exact_mod_cast hpos 0 ω
  refine ⟨hm_pos, ?_⟩
  have hcast : Measurable (fun n : ℕ ↦ (n : ℝ)) := Measurable.of_discrete
  filter_upwards [strong_law_ae_real (fun k ω ↦ (C k ω : ℝ)) hint
    (fun _ _ hij ↦ (hindep hij).comp hcast hcast) (fun k ↦ (hident k).comp hcast)] with ω hω
  let N : ℕ → ℕ := discreteRenewalCount (fun k ↦ C k ω)
  have hN_top : Tendsto N atTop atTop := tendsto_discreteRenewalCount_atTop fun k ↦ hpos k ω
  have hinv : Tendsto (fun r : ℕ ↦ (r : ℝ) / (∑ k ∈ Finset.range r, (C k ω : ℝ)))
      atTop (𝓝 m⁻¹) := by simpa only [inv_div] using hω.inv₀ hm_pos.ne'
  have hlower : Tendsto (fun n : ℕ ↦
      (((N n + 1 : ℕ) : ℝ) / (∑ k ∈ Finset.range (N n + 1), (C k ω : ℝ))) *
        ((N n : ℝ) / ((N n + 1 : ℕ) : ℝ))) atTop (𝓝 m⁻¹) := by
    have hprod := (hinv.comp (tendsto_atTop_mono (fun n ↦ Nat.le_succ _) hN_top)).mul
      ((tendsto_natCast_div_add_atTop (1 : ℝ)).comp hN_top)
    rw [mul_one] at hprod
    exact hprod.congr fun n ↦ by simp [Nat.cast_add, Nat.cast_one]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower (hinv.comp hN_top) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_mul_div_cancel₀' (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr hn)
      (by exact_mod_cast (lt_sum_range_discreteRenewalCount_succ (fun k ↦ hpos k ω) n).le)
  · filter_upwards [hN_top.eventually_ge_atTop 1] with n hn
    have hsum_pos : (0 : ℝ) < ∑ k ∈ Finset.range (N n), (C k ω : ℝ) :=
      lt_of_lt_of_le (Nat.cast_pos.mpr hn) <| by
        simpa using Finset.sum_le_sum fun k (_ : k ∈ Finset.range (N n)) ↦
          show (1 : ℝ) ≤ (C k ω : ℝ) by exact_mod_cast hpos k ω
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hsum_pos
      (by exact_mod_cast sum_range_discreteRenewalCount_le (fun k ↦ hpos k ω) n)

/-- **Renewal-reward ratio SLLN for sandwiched cumulative cycle sums.** If $M_n$ is sandwiched
almost surely between the cumulative reward over `discreteRenewalCount (C · ω) n` and
`discreteRenewalCount (C · ω) n + 1` i.i.d. cycles, then $M_n / n \to \mathbb{E}[D_0] /
\mathbb{E}[C_0]$ almost surely. -/
theorem ae_tendsto_sandwiched_cycle_sum_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {C D M : ℕ → Ω → ℕ}
    (hindepC : Pairwise fun i j ↦ IndepFun (C i) (C j) μ)
    (hidentC : ∀ k, IdentDistrib (C k) (C 0) μ μ)
    (hposC : ∀ k ω, 1 ≤ C k ω)
    (hintC : Integrable (fun ω ↦ (C 0 ω : ℝ)) μ)
    (hindepD : Pairwise fun i j ↦ IndepFun (D i) (D j) μ)
    (hidentD : ∀ k, IdentDistrib (D k) (D 0) μ μ)
    (hintD : Integrable (fun ω ↦ (D 0 ω : ℝ)) μ)
    (hsand : ∀ᵐ ω ∂μ, ∀ n,
      ∑ k ∈ Finset.range (discreteRenewalCount (fun k ↦ C k ω) n), D k ω ≤ M n ω ∧
        M n ω ≤ ∑ k ∈ Finset.range (discreteRenewalCount (fun k ↦ C k ω) n + 1), D k ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (M n ω : ℝ) / (n : ℝ)) atTop
      (𝓝 ((∫ ω, (D 0 ω : ℝ) ∂μ) / (∫ ω, (C 0 ω : ℝ) ∂μ))) := by
  have hcast : Measurable (fun n : ℕ ↦ (n : ℝ)) := Measurable.of_discrete
  filter_upwards [(ae_tendsto_discreteRenewalCount_div hindepC hidentC hposC hintC).2,
    strong_law_ae_real (fun k ω ↦ (D k ω : ℝ)) hintD
      (fun _ _ hij ↦ (hindepD hij).comp hcast hcast) (fun k ↦ (hidentD k).comp hcast),
    hsand] with ω hN_div hD_avg hM
  let N : ℕ → ℕ := discreteRenewalCount (fun k ↦ C k ω)
  have hN_top : Tendsto N atTop atTop := tendsto_discreteRenewalCount_atTop fun k ↦ hposC k ω
  have hN_succ_div : Tendsto (fun n : ℕ ↦ ((N n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop
      (𝓝 (∫ ω, (C 0 ω : ℝ) ∂μ)⁻¹) := by
    have hadd := hN_div.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    rw [add_zero] at hadd; exact hadd.congr fun n ↦ by push_cast; rw [add_div]
  have hlow : Tendsto (fun n : ℕ ↦
      ((∑ i ∈ Finset.range (N n), (D i ω : ℝ)) / (N n : ℝ)) * ((N n : ℝ) / (n : ℝ))) atTop
      (𝓝 ((∫ ω, (D 0 ω : ℝ) ∂μ) / (∫ ω, (C 0 ω : ℝ) ∂μ))) := by
    simpa only [Function.comp_def, div_eq_mul_inv] using (hD_avg.comp hN_top).mul hN_div
  have hhigh : Tendsto (fun n : ℕ ↦
      ((∑ i ∈ Finset.range (N n + 1), (D i ω : ℝ)) / ((N n + 1 : ℕ) : ℝ)) *
        (((N n + 1 : ℕ) : ℝ) / (n : ℝ))) atTop
      (𝓝 ((∫ ω, (D 0 ω : ℝ) ∂μ) / (∫ ω, (C 0 ω : ℝ) ∂μ))) := by
    simpa only [Function.comp_def, div_eq_mul_inv] using
      (hD_avg.comp (tendsto_atTop_mono (fun n ↦ Nat.le_succ _) hN_top)).mul hN_succ_div
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [hN_top.eventually_ge_atTop 1] with n hn
    rw [div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (hM n).1) (Nat.cast_nonneg n)
  · filter_upwards with n
    rw [div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (N n)))]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (hM n).2) (Nat.cast_nonneg n)
end DiscreteRenewalSLLN

/-! ### Part 6: Concrete `[Nontrivial]` `Fin 2` CTMC Witness -/

section FinTwoWitness
/-- Symmetric two-state unit-rate flip generator on `Fin 2`: off-diagonal rate $1$ between $0$
and $1$, and $0$ on the diagonal. -/
def symFlipRateFinTwo (x y : Fin 2) : ℝ := if x = y then 0 else 1

lemma symFlipRateFinTwo_def (x y : Fin 2) :
    symFlipRateFinTwo x y = if x = y then 0 else 1 := (rfl)

lemma isNonnegOffDiag_symFlipRateFinTwo : IsNonnegOffDiag symFlipRateFinTwo := fun _ _ hxy ↦ by
  simp [symFlipRateFinTwo_def, hxy]

lemma outgoingRate_symFlipRateFinTwo (x : Fin 2) : outgoingRate symFlipRateFinTwo x = 1 := by
  fin_cases x <;> simp [outgoingRate_def, symFlipRateFinTwo_def, Fin.sum_univ_two]

lemma outgoingRate_pos_symFlipRateFinTwo (x : Fin 2) : 0 < outgoingRate symFlipRateFinTwo x := by
  rw [outgoingRate_symFlipRateFinTwo]; exact zero_lt_one

/-- The embedded jump kernel of the two-state symmetric flip CTMC on `Fin 2` is irreducible. -/
theorem isIrreducible_jumpKernel_symFlipFinTwo :
    Kernel.IsIrreducible Measure.count
      (jumpKernel symFlipRateFinTwo isNonnegOffDiag_symFlipRateFinTwo
        outgoingRate_pos_symFlipRateFinTwo) := by
  refine isIrreducible_jumpKernel_of_forall_reaches _ _ fun x y ↦ ?_
  by_cases hxy : x = y
  · subst hxy; exact Kernel.Reaches.refl x
  · exact reaches_jumpKernel_of_rate_pos _ _ hxy (by simp [symFlipRateFinTwo_def, hxy])

/-- In the two-state symmetric flip CTMC, every state has expected excursion occupation count $1$
per cycle started from $0$. -/
theorem excursionOccupation_symFlipFinTwo (x : Fin 2) :
    excursionOccupation symFlipRateFinTwo isNonnegOffDiag_symFlipRateFinTwo
      outgoingRate_pos_symFlipRateFinTwo 0 x = 1 := by
  have _ := isIrreducible_jumpKernel_symFlipFinTwo
  set κ := jumpKernel symFlipRateFinTwo isNonnegOffDiag_symFlipRateFinTwo
    outgoingRate_pos_symFlipRateFinTwo
  have h01 : κ 0 {1} = 1 := by
    simp [κ, jumpKernel_apply_singleton, jumpMatrix_of_ne _ (show (0 : Fin 2) ≠ 1 by decide),
      symFlipRateFinTwo_def, outgoingRate_symFlipRateFinTwo]
  have hrec0 := Kernel.isRecurrent_of_finite (κ := κ) (0 : Fin 2)
  have hbal := hrec0.tsum_excursionMeasure_singleton_mul_eq (1 : Fin 2)
  rw [tsum_fintype, Fin.sum_univ_two, Kernel.excursionMeasure_singleton_self, one_mul, h01,
    jumpKernel_diag_eq_zero, mul_zero, add_zero] at hbal
  fin_cases x
  · change (κ.excursionMeasure 0 {0}).toReal = 1
    rw [Kernel.excursionMeasure_singleton_self, ENNReal.toReal_one]
  · change (κ.excursionMeasure 0 {1}).toReal = 1
    rw [← hbal, ENNReal.toReal_one]

/-- The mean regenerative cycle duration of the two-state symmetric flip CTMC on `Fin 2` is $2$. -/
theorem integral_cycleDuration_symFlipFinTwo :
    Nontrivial (Fin 2) ∧
      ∫ ω, cycleDuration symFlipRateFinTwo 0 ω 0
        ∂jumpCTMCLaw symFlipRateFinTwo isNonnegOffDiag_symFlipRateFinTwo
          outgoingRate_pos_symFlipRateFinTwo 0 = 2 := by
  have _ := isIrreducible_jumpKernel_symFlipFinTwo
  refine ⟨inferInstance, ?_⟩
  rw [integral_cycleDuration_eq, Fin.sum_univ_two]
  simp only [excursionOccupation_symFlipFinTwo, outgoingRate_symFlipRateFinTwo, div_one]; norm_num

/-- Concrete evaluation of the master cycle-sum Wald formula on the two-state symmetric flip CTMC
with edge weight $f(x, y) = 3$ if $x = 0 \land y = 1$, $5$ otherwise, and state rate
$g(x) = x.1 + 1$: $\mathbb{E}_0[\mathrm{cycleStepSum}] = (3 - 1) + (5 - 2) = 5$. -/
theorem integral_cycleStepSum_symFlipFinTwo :
    ∫ ω, cycleStepSum symFlipRateFinTwo 0
        (fun x y ↦ if x = 0 ∧ y = 1 then (3 : ℝ) else 5) (fun x ↦ (x.1 : ℝ) + 1) ω
        ∂jumpCTMCLaw symFlipRateFinTwo isNonnegOffDiag_symFlipRateFinTwo
          outgoingRate_pos_symFlipRateFinTwo 0 = 5 := by
  have _ := isIrreducible_jumpKernel_symFlipFinTwo
  rw [integral_cycleStepSum_eq, Fin.sum_univ_two]
  have he0 : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by decide
  simp only [excursionOccupation_symFlipFinTwo, outgoingRate_symFlipRateFinTwo, div_one, one_mul,
    he0, he1, Finset.sum_singleton, symFlipRateFinTwo_def]
  norm_num
end FinTwoWitness

end ProbabilityTheory
