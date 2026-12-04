module

public import PaperLib.Analysis.ODE.FixedTimeLyapunov
public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import PaperLib.Statistics.Sequential.Ville
import Mathlib.Probability.Process.HittingTime

/-!
# Discrete-Time Stochastic Lyapunov Stability and LaSalle Convergence

Stochastic Lyapunov stability predicates, finite-horizon and global LaSalle-type almost-sure
convergence theorems, stability in probability, and almost-sure exponential stability for
discrete-time adapted processes on real normed spaces, following Kushner (1971) and
Qin, Cao, and Anderson (2020):

1. **Stochastic stability predicates** (`ProbabilityTheory.IsDiscreteStochStableInProb`,
   `ProbabilityTheory.IsDiscreteStochAsympStableInProb`,
   `ProbabilityTheory.IsDiscreteStochGloballyASExpStable`): stability in probability, local
   asymptotic stability in probability, and global almost-sure exponential stability (together
   with stability in probability), with `_def`, `_iff`, projection, and implication APIs.
2. **Local and global stochastic LaSalle convergence**
   (`ProbabilityTheory.stochasticLyapunov_convergence_measure_ge`,
   `ProbabilityTheory.stochasticLyapunov_ae_tendsto_infDist_zero`): stopping the Lyapunov process
   at first exit from the sublevel set `D = {x | V x < lam}` produces a nonnegative
   supermartingale converging almost surely to `M_∞`; on `{M_∞ < lam}` trajectories remain in
   `D`, dissipation `ψ (X k ω)` is summable and vanishes, and properness plus radial
   unboundedness trap all cluster points inside `D₀ = {x ∈ D | ψ x = 0}`, yielding
   `D₀.Nonempty` and a `1 - E[V(X 0)] / lam` probability lower bound (and global a.s.
   convergence when `0 ≤ ψ` everywhere).
3. **Asymptotic stability in probability**
   (`ProbabilityTheory.stochasticLyapunov_measureReal_sup_ge_le`,
   `ProbabilityTheory.stochasticLyapunov_asympStableInProb`): Ville maximal probability bounds
   via class-$\mathcal{K}$ lower bounds and local asymptotic stability in probability under
   class-$\mathcal{K}$ Lyapunov sandwiches.
4. **Exponential rate and global almost-sure exponential stability**
   (`ProbabilityTheory.stochasticLyapunov_exp_decay_rate`,
   `ProbabilityTheory.stochasticLyapunov_ae_norm_exp_decay`,
   `ProbabilityTheory.stochasticLyapunov_globallyASExpStable`): geometric expectation decay,
   almost-sure sample-path exponential decay via the rescaled nonnegative supermartingale
   `(1 - α)⁻¹ ^ k * V (X k ω)`, polynomial-norm rate transfer, uniform excursion tail bounds,
   and global almost-sure exponential stability.
5. **Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 1)` and `Bool`**
   (`ProbabilityTheory.exists_euclideanOne_geometric_contraction_expStable`,
   `ProbabilityTheory.exists_bool_fairCoin_lyapunov_sharp`,
   `ProbabilityTheory.not_isDiscreteStochAsympStableInProb_two_pow`).

## Main declarations

* `ProbabilityTheory.IsDiscreteStochStableInProb`,
  `ProbabilityTheory.isDiscreteStochStableInProb_def`,
  `ProbabilityTheory.isDiscreteStochStableInProb_iff`: stability in probability at the origin.
* `ProbabilityTheory.IsDiscreteStochAsympStableInProb`,
  `ProbabilityTheory.isDiscreteStochAsympStableInProb_def`,
  `ProbabilityTheory.isDiscreteStochAsympStableInProb_iff`,
  `ProbabilityTheory.IsDiscreteStochAsympStableInProb.stableInProb`,
  `ProbabilityTheory.IsDiscreteStochAsympStableInProb.localAttraction`: local stochastic
  asymptotic stability in probability.
* `ProbabilityTheory.IsDiscreteStochGloballyASExpStable`,
  `ProbabilityTheory.isDiscreteStochGloballyASExpStable_def`,
  `ProbabilityTheory.isDiscreteStochGloballyASExpStable_iff`,
  `ProbabilityTheory.IsDiscreteStochGloballyASExpStable.stableInProb`,
  `ProbabilityTheory.IsDiscreteStochGloballyASExpStable.ae_norm_exp_decay`,
  `ProbabilityTheory.IsDiscreteStochGloballyASExpStable.isDiscreteStochAsympStableInProb`:
  global almost-sure exponential stability and its implication to asymptotic stability in
  probability.
* `ProbabilityTheory.stochasticLyapunov_convergence_measure_ge`,
  `ProbabilityTheory.stochasticLyapunov_ae_tendsto_infDist_zero`: local probabilistic LaSalle
  invariance theorem and global almost-sure corollary.
* `ProbabilityTheory.stochasticLyapunov_measureReal_sup_ge_le`,
  `ProbabilityTheory.stochasticLyapunov_asympStableInProb`: maximal excursion probability bound
  and positive-definite stochastic asymptotic stability in probability.
* `ProbabilityTheory.stochasticLyapunov_exp_decay_rate`,
  `ProbabilityTheory.stochasticLyapunov_ae_norm_exp_decay`,
  `ProbabilityTheory.stochasticLyapunov_globallyASExpStable`: geometric drift exponential decay
  and global almost-sure exponential stability.
* `ProbabilityTheory.exists_euclideanOne_geometric_contraction_expStable`,
  `ProbabilityTheory.exists_bool_fairCoin_lyapunov_sharp`,
  `ProbabilityTheory.not_isDiscreteStochAsympStableInProb_two_pow`: active, sharpness, and
  instability witnesses on `EuclideanSpace ℝ (Fin 1)` and `Bool`.
-/

public section

open MeasureTheory Filter Finset Metric Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Discrete-Time Stochastic Stability Predicates -/

section StabilityPredicates

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]

/-- A family of discrete-time processes `X : E → ℕ → Ω → E` indexed by initial state `x₀ : E`
is **stable in probability** at `0` under `P` if for every `ε > 0` and `η > 0`, there exists
`δ > 0` such that `‖x₀‖ < δ` implies `P.real {ω | ∃ k, ε ≤ ‖X x₀ k ω‖} ≤ η`. -/
def IsDiscreteStochStableInProb (X : E → ℕ → Ω → E) (P : Measure Ω) : Prop :=
  ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ : E, ‖x₀‖ < δ →
    P.real {ω | ∃ k, ε ≤ ‖X x₀ k ω‖} ≤ η

/-- Definitional equality for `ProbabilityTheory.IsDiscreteStochStableInProb`. -/
theorem isDiscreteStochStableInProb_def (X : E → ℕ → Ω → E) (P : Measure Ω) :
    IsDiscreteStochStableInProb X P =
      (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ : E, ‖x₀‖ < δ →
        P.real {ω | ∃ k, ε ≤ ‖X x₀ k ω‖} ≤ η) := by
  unfold IsDiscreteStochStableInProb; rfl

/-- Characterization of `ProbabilityTheory.IsDiscreteStochStableInProb`. -/
@[simp, grind =]
theorem isDiscreteStochStableInProb_iff {X : E → ℕ → Ω → E} {P : Measure Ω} :
    IsDiscreteStochStableInProb X P ↔
      ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ : E, ‖x₀‖ < δ →
        P.real {ω | ∃ k, ε ≤ ‖X x₀ k ω‖} ≤ η := by
  unfold IsDiscreteStochStableInProb; exact Iff.rfl

/-- A family of discrete-time processes `X : E → ℕ → Ω → E` indexed by initial state `x₀ : E`
is **asymptotically stable in probability** at `0` under `P` if it is stable in probability at
`0` and locally attractive in probability: for every `η > 0`, there exists `δ > 0` such that
`‖x₀‖ < δ` implies `1 - η ≤ P.real {ω | Tendsto (fun k ↦ X x₀ k ω) atTop (𝓝 0)}`. -/
def IsDiscreteStochAsympStableInProb (X : E → ℕ → Ω → E) (P : Measure Ω) : Prop :=
  IsDiscreteStochStableInProb X P ∧
    ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ : E, ‖x₀‖ < δ →
      1 - η ≤ P.real {ω | Tendsto (fun k ↦ X x₀ k ω) atTop (𝓝 0)}

/-- Definitional equality for `ProbabilityTheory.IsDiscreteStochAsympStableInProb`. -/
theorem isDiscreteStochAsympStableInProb_def (X : E → ℕ → Ω → E) (P : Measure Ω) :
    IsDiscreteStochAsympStableInProb X P =
      (IsDiscreteStochStableInProb X P ∧
        ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ : E, ‖x₀‖ < δ →
          1 - η ≤ P.real {ω | Tendsto (fun k ↦ X x₀ k ω) atTop (𝓝 0)}) := by
  unfold IsDiscreteStochAsympStableInProb; rfl

/-- Characterization of `ProbabilityTheory.IsDiscreteStochAsympStableInProb`. -/
@[simp, grind =]
theorem isDiscreteStochAsympStableInProb_iff {X : E → ℕ → Ω → E} {P : Measure Ω} :
    IsDiscreteStochAsympStableInProb X P ↔
      (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ : E, ‖x₀‖ < δ →
        P.real {ω | ∃ k, ε ≤ ‖X x₀ k ω‖} ≤ η) ∧
      ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ : E, ‖x₀‖ < δ →
        1 - η ≤ P.real {ω | Tendsto (fun k ↦ X x₀ k ω) atTop (𝓝 0)} := by
  unfold IsDiscreteStochAsympStableInProb IsDiscreteStochStableInProb; exact Iff.rfl

/-- Stability in probability follows from asymptotic stability in probability. -/
theorem IsDiscreteStochAsympStableInProb.stableInProb {X : E → ℕ → Ω → E} {P : Measure Ω}
    (h : IsDiscreteStochAsympStableInProb X P) : IsDiscreteStochStableInProb X P :=
  h.1

/-- Local attraction in probability follows from asymptotic stability in probability. -/
theorem IsDiscreteStochAsympStableInProb.localAttraction {X : E → ℕ → Ω → E} {P : Measure Ω}
    (h : IsDiscreteStochAsympStableInProb X P) :
    ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ : E, ‖x₀‖ < δ →
      1 - η ≤ P.real {ω | Tendsto (fun k ↦ X x₀ k ω) atTop (𝓝 0)} :=
  h.2

/-- A family of discrete-time processes `X : E → ℕ → Ω → E` indexed by initial state `x₀ : E`
is **globally almost surely exponentially stable** at `0` under `P` if it is stable in
probability at `0` and there exists a uniform geometric decay rate `r ∈ (0, 1)` such that for
every `x₀ : E`, almost every sample path satisfies `‖X x₀ k ω‖ ≤ C * r ^ k` for some `C ≥ 0`. -/
def IsDiscreteStochGloballyASExpStable (X : E → ℕ → Ω → E) (P : Measure Ω) : Prop :=
  IsDiscreteStochStableInProb X P ∧
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ x₀ : E, ∀ᵐ ω ∂P, ∃ C ≥ (0 : ℝ), ∀ k, ‖X x₀ k ω‖ ≤ C * r ^ k

/-- Definitional equality for `ProbabilityTheory.IsDiscreteStochGloballyASExpStable`. -/
theorem isDiscreteStochGloballyASExpStable_def (X : E → ℕ → Ω → E) (P : Measure Ω) :
    IsDiscreteStochGloballyASExpStable X P =
      (IsDiscreteStochStableInProb X P ∧
        ∃ r ∈ Set.Ioo (0 : ℝ) 1,
          ∀ x₀ : E, ∀ᵐ ω ∂P, ∃ C ≥ (0 : ℝ), ∀ k, ‖X x₀ k ω‖ ≤ C * r ^ k) := by
  unfold IsDiscreteStochGloballyASExpStable; rfl

/-- Characterization of `ProbabilityTheory.IsDiscreteStochGloballyASExpStable`. -/
@[simp, grind =]
theorem isDiscreteStochGloballyASExpStable_iff {X : E → ℕ → Ω → E} {P : Measure Ω} :
    IsDiscreteStochGloballyASExpStable X P ↔
      (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ : E, ‖x₀‖ < δ →
        P.real {ω | ∃ k, ε ≤ ‖X x₀ k ω‖} ≤ η) ∧
      ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ x₀ : E, ∀ᵐ ω ∂P, ∃ C ≥ (0 : ℝ), ∀ k, ‖X x₀ k ω‖ ≤ C * r ^ k := by
  unfold IsDiscreteStochGloballyASExpStable IsDiscreteStochStableInProb; exact Iff.rfl

/-- Stability in probability follows from global almost-sure exponential stability. -/
theorem IsDiscreteStochGloballyASExpStable.stableInProb {X : E → ℕ → Ω → E} {P : Measure Ω}
    (h : IsDiscreteStochGloballyASExpStable X P) : IsDiscreteStochStableInProb X P :=
  h.1

/-- Global almost-sure exponential decay rate extraction from
`ProbabilityTheory.IsDiscreteStochGloballyASExpStable`. -/
theorem IsDiscreteStochGloballyASExpStable.ae_norm_exp_decay {X : E → ℕ → Ω → E}
    {P : Measure Ω} (h : IsDiscreteStochGloballyASExpStable X P) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ x₀ : E, ∀ᵐ ω ∂P, ∃ C ≥ (0 : ℝ), ∀ k, ‖X x₀ k ω‖ ≤ C * r ^ k :=
  h.2

/-- On a probability space, global almost-sure exponential stability implies asymptotic stability
in probability. -/
theorem IsDiscreteStochGloballyASExpStable.isDiscreteStochAsympStableInProb
    {X : E → ℕ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsDiscreteStochGloballyASExpStable X P) :
    IsDiscreteStochAsympStableInProb X P := by
  refine ⟨h.stableInProb, fun η hη ↦ ⟨1, zero_lt_one, fun x₀ _ ↦ ?_⟩⟩
  obtain ⟨r, hr, hdecay⟩ := h.ae_norm_exp_decay
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun k ↦ X x₀ k ω) atTop (𝓝 0) := by
    filter_upwards [hdecay x₀] with ω ⟨C, _, hC_bound⟩
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hC_bound
      (by simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).const_mul C)
  have hcompl_zero : P {ω | Tendsto (fun k ↦ X x₀ k ω) atTop (𝓝 0)}ᶜ = 0 :=
    ae_iff.mp hconv
  have hmeas_one : P {ω | Tendsto (fun k ↦ X x₀ k ω) atTop (𝓝 0)} = 1 := by
    refine le_antisymm prob_le_one ?_
    let S₀ : Set Ω := {ω | Tendsto (fun k ↦ X x₀ k ω) atTop (𝓝 0)}
    calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ = P (S₀ ∪ S₀ᶜ) := by rw [Set.union_compl_self]
      _ ≤ P S₀ + P S₀ᶜ := measure_union_le S₀ S₀ᶜ
      _ = P S₀ := by rw [hcompl_zero, add_zero]
  rw [measureReal_def, hmeas_one, ENNReal.toReal_one]
  linarith

end StabilityPredicates

/-! ### 2. Stopped Sublevel Supermartingale and LaSalle Convergence -/

section StoppedSublevelTools

variable {Ω E : Type*} [NormedAddCommGroup E]
  {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}

private noncomputable def exitTime {V : E → ℝ} (X : ℕ → Ω → E) (lam : ℝ) : Ω → WithTop ℕ :=
  hittingAfter (fun k ω ↦ V (X k ω)) (Set.Ici lam) 0

private lemma isStoppingTime_exitTime {V : E → ℝ} (hV : Continuous V) {X : ℕ → Ω → E}
    (hX : StronglyAdapted ℱ X) (lam : ℝ) :
    IsStoppingTime ℱ (exitTime (V := V) X lam) :=
  Adapted.isStoppingTime_hittingAfter
    (fun k ↦ (hV.comp_stronglyMeasurable (hX k)).measurable) measurableSet_Ici

omit [NormedAddCommGroup E] in
private lemma stoppedExit_sub_eq_indicator {V : E → ℝ} (X : ℕ → Ω → E) (lam : ℝ) (k : ℕ)
    (ω : Ω) :
    stoppedProcess (fun j ω' ↦ V (X j ω')) (exitTime (V := V) X lam) (k + 1) ω -
      stoppedProcess (fun j ω' ↦ V (X j ω')) (exitTime (V := V) X lam) k ω =
      {ω' | ((k : ℕ) : WithTop ℕ) < exitTime (V := V) X lam ω'}.indicator
        (fun ω' ↦ V (X (k + 1) ω') - V (X k ω')) ω := by
  let τ := exitTime (V := V) X lam
  by_cases hlt : ((k : ℕ) : WithTop ℕ) < τ ω
  · have hle_k : ((k : ℕ) : WithTop ℕ) ≤ τ ω := hlt.le
    have hle_succ : ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω := by
      cases hτ : τ ω with
      | top => exact le_top
      | coe m =>
        rw [hτ] at hlt
        exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (WithTop.coe_lt_coe.mp hlt))
    rw [Set.indicator_of_mem hlt, stoppedProcess_eq_of_le (i := k + 1) hle_succ,
      stoppedProcess_eq_of_le (i := k) hle_k]
  · have hge_k : τ ω ≤ ((k : ℕ) : WithTop ℕ) := not_lt.mp hlt
    have hge_succ : τ ω ≤ ((k + 1 : ℕ) : WithTop ℕ) :=
      hge_k.trans (WithTop.coe_le_coe.mpr k.le_succ)
    rw [Set.indicator_of_notMem hlt, stoppedProcess_eq_of_ge (i := k + 1) hge_succ,
      stoppedProcess_eq_of_ge (i := k) hge_k, sub_self]

omit [NormedAddCommGroup E] in
private lemma lt_exitTime_val_lt {V : E → ℝ} {X : ℕ → Ω → E} {lam : ℝ} {k : ℕ} {ω : Ω}
    (hk : ((k : ℕ) : WithTop ℕ) < exitTime (V := V) X lam ω) :
    V (X k ω) < lam := by
  have hnot := notMem_of_lt_hittingAfter (k := k) hk k.zero_le
  simpa only [Set.mem_Ici, not_le] using hnot

private lemma supermartingale_stoppedExit [IsProbabilityMeasure P]
    {V ψ : E → ℝ} {lam : ℝ} {X : ℕ → Ω → E}
    (hV_cont : Continuous V) (hψ_nonneg : ∀ x, V x < lam → 0 ≤ ψ x)
    (hX_adp : StronglyAdapted ℱ X) (hV_int : ∀ k, Integrable (fun ω ↦ V (X k ω)) P)
    (hdrift : ∀ k,
      P[fun ω ↦ V (X (k + 1) ω) | ℱ k] - (fun ω ↦ V (X k ω)) ≤ᵐ[P] fun ω ↦ -ψ (X k ω)) :
    Supermartingale (stoppedProcess (fun j ω ↦ V (X j ω)) (exitTime (V := V) X lam)) ℱ P := by
  let U : ℕ → Ω → ℝ := fun k ω ↦ V (X k ω)
  let τ := exitTime (V := V) X lam
  let Y := stoppedProcess U τ
  have hU_adp : StronglyAdapted ℱ U := fun k ↦ hV_cont.comp_stronglyMeasurable (hX_adp k)
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_exitTime hV_cont hX_adp lam
  have hY_adp : StronglyAdapted ℱ Y := hU_adp.stoppedProcess_of_discrete hτ
  have hY_int : ∀ k, Integrable (Y k) P := integrable_stoppedProcess hτ hV_int
  refine supermartingale_nat hY_adp hY_int fun k ↦ ?_
  let A : Set Ω := {ω | ((k : ℕ) : WithTop ℕ) < τ ω}
  have hA_meas : MeasurableSet[ℱ k] A := hτ.measurableSet_gt k
  have hA_m0 : MeasurableSet A := ℱ.le k _ hA_meas
  have hY_eq : Y (k + 1) = Y k + A.indicator (U (k + 1) - U k) := by
    ext ω
    have h := stoppedExit_sub_eq_indicator (V := V) X lam k ω
    dsimp only [Y, U, τ, A, Pi.add_apply]
    rw [Pi.sub_def]
    linarith
  have hdiff_int : Integrable (U (k + 1) - U k) P := (hV_int (k + 1)).sub (hV_int k)
  have hind_int : Integrable (A.indicator (U (k + 1) - U k)) P := hdiff_int.indicator hA_m0
  change P[Y (k + 1) | ℱ k] ≤ᵐ[P] Y k
  rw [hY_eq]
  have hYk_cond : P[Y k | ℱ k] = Y k :=
    condExp_of_stronglyMeasurable (ℱ.le k) (hY_adp k) (hY_int k)
  have hUk_cond : P[U k | ℱ k] = U k :=
    condExp_of_stronglyMeasurable (ℱ.le k) (hU_adp k) (hV_int k)
  have hsub_cond : P[U (k + 1) - U k | ℱ k] =ᵐ[P] fun ω ↦ P[U (k + 1) | ℱ k] ω - P[U k | ℱ k] ω :=
    condExp_sub (hV_int (k + 1)) (hV_int k) (ℱ k)
  filter_upwards [condExp_add (hY_int k) hind_int (ℱ k),
    condExp_indicator hdiff_int hA_meas, hsub_cond, hdrift k] with ω hadd hind hsub hle
  simp only [Pi.add_apply, Pi.sub_apply] at hadd hind hsub hle
  rw [hadd, hYk_cond, hind]
  by_cases hω : ω ∈ A
  · rw [Set.indicator_of_mem hω, hsub, hUk_cond]
    have hD : V (X k ω) < lam := lt_exitTime_val_lt hω
    linarith [hψ_nonneg (X k ω) hD]
  · rw [Set.indicator_of_notMem hω, add_zero]

private lemma integrable_indicator_dissipation [IsProbabilityMeasure P]
    {V ψ : E → ℝ} {lam : ℝ} {X : ℕ → Ω → E}
    (hV_cont : Continuous V) (hV_rad : PaperLib.ODE.IsRadiallyUnbounded V)
    (hψ_cont : Continuous ψ) (hψ_nonneg : ∀ x, V x < lam → 0 ≤ ψ x)
    (hX_adp : StronglyAdapted ℱ X) [ProperSpace E] (k : ℕ) :
    Integrable ({ω | ((k : ℕ) : WithTop ℕ) < exitTime (V := V) X lam ω}.indicator
      (fun ω ↦ ψ (X k ω))) P := by
  let τ := exitTime (V := V) X lam
  let A : Set Ω := {ω | ((k : ℕ) : WithTop ℕ) < τ ω}
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_exitTime hV_cont hX_adp lam
  have hA_meas : MeasurableSet[ℱ k] A := hτ.measurableSet_gt k
  have hsm : StronglyMeasurable (A.indicator fun ω ↦ ψ (X k ω)) :=
    (((hψ_cont.comp_stronglyMeasurable (hX_adp k)).indicator hA_meas).mono (ℱ.le k))
  obtain ⟨r, _, hr⟩ := hV_rad lam
  have hcb_ne : (Metric.closedBall (0 : E) r).Nonempty := ⟨0, by simp [le_of_lt ‹_›]⟩
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : E) r).bddAbove_image hψ_cont.continuousOn)
  refine (integrable_const (max M 0)).mono' hsm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  by_cases hω : ω ∈ A
  · have hVlt : V (X k ω) < lam := lt_exitTime_val_lt hω
    have hnorm : ‖X k ω‖ < r := by
      by_contra hge
      exact (not_le_of_gt hVlt) (hr (X k ω) (not_lt.mp hge))
    have hmem : X k ω ∈ Metric.closedBall (0 : E) r := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hnorm.le
    have hψ_nonneg_ω : 0 ≤ ψ (X k ω) := hψ_nonneg (X k ω) hVlt
    have hψ_le : ψ (X k ω) ≤ M := hM ⟨X k ω, hmem, rfl⟩
    rw [Set.indicator_of_mem hω, Real.norm_of_nonneg hψ_nonneg_ω]
    exact hψ_le.trans (le_max_left M 0)
  · rw [Set.indicator_of_notMem hω, norm_zero]
    exact le_max_right M 0

private lemma summable_ae_indicator_dissipation [IsProbabilityMeasure P] [ProperSpace E]
    {V ψ : E → ℝ} {lam : ℝ} {X : ℕ → Ω → E}
    (hV_cont : Continuous V) (hV_nonneg : ∀ x, 0 ≤ V x)
    (hV_rad : PaperLib.ODE.IsRadiallyUnbounded V)
    (hψ_cont : Continuous ψ) (hψ_nonneg : ∀ x, V x < lam → 0 ≤ ψ x)
    (hX_adp : StronglyAdapted ℱ X) (hV_int : ∀ k, Integrable (fun ω ↦ V (X k ω)) P)
    (hdrift : ∀ k,
      P[fun ω ↦ V (X (k + 1) ω) | ℱ k] - (fun ω ↦ V (X k ω)) ≤ᵐ[P] fun ω ↦ -ψ (X k ω)) :
    ∀ᵐ ω ∂P, Summable fun k : ℕ ↦
      {ω' | ((k : ℕ) : WithTop ℕ) < exitTime (V := V) X lam ω'}.indicator
        (fun ω' ↦ ψ (X k ω')) ω := by
  let U : ℕ → Ω → ℝ := fun k ω ↦ V (X k ω)
  let τ := exitTime (V := V) X lam
  let Y := stoppedProcess U τ
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_exitTime hV_cont hX_adp lam
  have hY_int : ∀ k, Integrable (Y k) P := integrable_stoppedProcess hτ hV_int
  have hψ_int : ∀ k : ℕ, Integrable ({ω | ((k : ℕ) : WithTop ℕ) < τ ω}.indicator
      (fun ω ↦ ψ (X k ω))) P :=
    integrable_indicator_dissipation hV_cont hV_rad hψ_cont hψ_nonneg hX_adp
  have hψ_nn : ∀ k : ℕ, 0 ≤ᵐ[P]
      {ω | ((k : ℕ) : WithTop ℕ) < τ ω}.indicator (fun ω ↦ ψ (X k ω)) :=
    fun k ↦ ae_of_all _ fun ω ↦ by
      by_cases hω : ((k : ℕ) : WithTop ℕ) < τ ω
      · rw [Set.indicator_of_mem hω]
        exact hψ_nonneg (X k ω) (lt_exitTime_val_lt hω)
      · rw [Set.indicator_of_notMem hω]
        rfl
  have hstep_int : ∀ k : ℕ,
      ∫ ω, {ω' | ((k : ℕ) : WithTop ℕ) < τ ω'}.indicator (fun ω' ↦ ψ (X k ω')) ω ∂P ≤
        ∫ ω, Y k ω ∂P - ∫ ω, Y (k + 1) ω ∂P := fun k ↦ by
    let A : Set Ω := {ω | ((k : ℕ) : WithTop ℕ) < τ ω}
    have hA_meas : MeasurableSet[ℱ k] A := hτ.measurableSet_gt k
    have hA_m0 : MeasurableSet A := ℱ.le k _ hA_meas
    have hle_ind : A.indicator (fun ω ↦ ψ (X k ω)) ≤ᵐ[P]
        A.indicator (fun ω ↦ U k ω - P[U (k + 1) | ℱ k] ω) := by
      filter_upwards [hdrift k] with ω hω
      simp only [Pi.sub_apply] at hω
      by_cases hmem : ω ∈ A
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
        linarith
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
    have hrhs_int : Integrable (A.indicator (fun ω ↦ U k ω - P[U (k + 1) | ℱ k] ω)) P :=
      ((hV_int k).sub integrable_condExp).indicator hA_m0
    have hmono := integral_mono_ae (hψ_int k) hrhs_int hle_ind
    have hset_rhs : ∫ ω, A.indicator (fun ω' ↦ U k ω' - P[U (k + 1) | ℱ k] ω') ω ∂P =
        ∫ ω, Y k ω ∂P - ∫ ω, Y (k + 1) ω ∂P := by
      rw [integral_indicator hA_m0,
        integral_sub (hV_int k).integrableOn integrable_condExp.integrableOn,
        setIntegral_condExp (ℱ.le k) (hV_int (k + 1)) hA_meas,
        ← integral_sub (hV_int k).integrableOn (hV_int (k + 1)).integrableOn,
        ← integral_indicator hA_m0,
        ← integral_sub (hY_int k) (hY_int (k + 1))]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      have hind := stoppedExit_sub_eq_indicator (V := V) X lam k ω
      by_cases hmem : ω ∈ A
      · have hmem' : ((k : ℕ) : WithTop ℕ) < τ ω := hmem
        rw [Set.indicator_of_mem hmem] at hind ⊢
        linarith
      · have hmem' : ¬ ((k : ℕ) : WithTop ℕ) < τ ω := hmem
        rw [Set.indicator_of_notMem hmem] at hind ⊢
        linarith
    exact hmono.trans_eq hset_rhs
  have hsum_bdd : ∀ n : ℕ,
      ∑ k ∈ Finset.range n,
        ∫ ω, {ω' | ((k : ℕ) : WithTop ℕ) < τ ω'}.indicator (fun ω' ↦ ψ (X k ω')) ω ∂P ≤
        ∫ ω, V (X 0 ω) ∂P := fun n ↦ by
    calc ∑ k ∈ Finset.range n,
          ∫ ω, {ω' | ((k : ℕ) : WithTop ℕ) < τ ω'}.indicator (fun ω' ↦ ψ (X k ω')) ω ∂P
        ≤ ∑ k ∈ Finset.range n, (∫ ω, Y k ω ∂P - ∫ ω, Y (k + 1) ω ∂P) :=
          Finset.sum_le_sum fun k _ ↦ hstep_int k
      _ = ∫ ω, Y 0 ω ∂P - ∫ ω, Y n ω ∂P := Finset.sum_range_sub' (fun k ↦ ∫ ω, Y k ω ∂P) n
      _ ≤ ∫ ω, Y 0 ω ∂P := sub_le_self _ (integral_nonneg fun ω ↦ hV_nonneg _)
      _ = ∫ ω, V (X 0 ω) ∂P := by
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          simp [Y, U, stoppedProcess]
  have hsum_int : Summable fun k : ℕ ↦
      ∫ ω, {ω' | ((k : ℕ) : WithTop ℕ) < τ ω'}.indicator (fun ω' ↦ ψ (X k ω')) ω ∂P :=
    summable_of_sum_range_le
      (fun k ↦ integral_nonneg_of_ae (hψ_nn k)) hsum_bdd
  exact ae_summable_of_nonneg_of_summable_integral hψ_int hψ_nn hsum_int

private lemma limitProcess_stoppedExit_lt_measureReal_ge [IsProbabilityMeasure P]
    {V ψ : E → ℝ} {lam : ℝ} {X : ℕ → Ω → E}
    (hV_cont : Continuous V) (hV_nonneg : ∀ x, 0 ≤ V x) (hlam : 0 < lam)
    (hψ_nonneg : ∀ x, V x < lam → 0 ≤ ψ x)
    (hX_adp : StronglyAdapted ℱ X) (hV_int : ∀ k, Integrable (fun ω ↦ V (X k ω)) P)
    (hdrift : ∀ k,
      P[fun ω ↦ V (X (k + 1) ω) | ℱ k] - (fun ω ↦ V (X k ω)) ≤ᵐ[P] fun ω ↦ -ψ (X k ω)) :
    let Y := stoppedProcess (fun j ω ↦ V (X j ω)) (exitTime (V := V) X lam)
    let M := ℱ.limitProcess Y P
    1 - (∫ ω, V (X 0 ω) ∂P) / lam ≤ P.real {ω | M ω < lam} ∧
      ∀ᵐ ω ∂P, Tendsto (fun k ↦ Y k ω) atTop (𝓝 (M ω)) := by
  let Y := stoppedProcess (fun j ω ↦ V (X j ω)) (exitTime (V := V) X lam)
  let M := ℱ.limitProcess Y P
  have hY_sm := supermartingale_stoppedExit hV_cont hψ_nonneg hX_adp hV_int hdrift
  have hY_nn : ∀ k, 0 ≤ᵐ[P] Y k := fun k ↦ ae_of_all _ fun ω ↦ hV_nonneg _
  obtain ⟨htend, hM_nn⟩ := hY_sm.ae_tendsto_limitProcess_of_nonneg hY_nn
  have hY0_eq : ∫ ω, Y 0 ω ∂P = ∫ ω, V (X 0 ω) ∂P :=
    integral_congr_ae (ae_of_all _ fun ω ↦ by simp [Y, stoppedProcess])
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (M ω) ∂P ≤ ENNReal.ofReal (∫ ω, V (X 0 ω) ∂P) := by
    have hliminf : ∫⁻ ω, ENNReal.ofReal (M ω) ∂P =
        ∫⁻ ω, Filter.liminf (fun k ↦ ENNReal.ofReal (Y k ω)) atTop ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [htend] with ω hω
      exact ((ENNReal.continuous_ofReal.tendsto (M ω)).comp hω).liminf_eq.symm
    have hfatou : ∫⁻ ω, Filter.liminf (fun k ↦ ENNReal.ofReal (Y k ω)) atTop ∂P ≤
        Filter.liminf (fun k ↦ ∫⁻ ω, ENNReal.ofReal (Y k ω) ∂P) atTop :=
      lintegral_liminf_le' fun k ↦ (hY_sm.integrable k).aemeasurable.ennreal_ofReal
    have hbdd : Filter.liminf (fun k ↦ ∫⁻ ω, ENNReal.ofReal (Y k ω) ∂P) atTop ≤
        ENNReal.ofReal (∫ ω, V (X 0 ω) ∂P) := by
      refine (Filter.liminf_le_liminf (Eventually.of_forall fun k ↦ ?_)).trans_eq
        (Filter.liminf_const _)
      rw [← ofReal_integral_eq_lintegral_ofReal (hY_sm.integrable k) (hY_nn k)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hset := hY_sm.setIntegral_le k.zero_le MeasurableSet.univ
      rw [Measure.restrict_univ] at hset
      exact hset.trans_eq hY0_eq
    exact hliminf ▸ hfatou.trans hbdd
  have hM_meas : Measurable M :=
    ((ℱ.stronglyMeasurable_limitProcess (X := Y) (P := P)).mono (iSup_le ℱ.le)).measurable
  have hmarkov : ENNReal.ofReal lam * P {ω | lam ≤ M ω} ≤
      ENNReal.ofReal (∫ ω, V (X 0 ω) ∂P) := by
    have hsub : {ω | lam ≤ M ω} ⊆ {ω | ENNReal.ofReal lam ≤ ENNReal.ofReal (M ω)} :=
      fun _ hω ↦ ENNReal.ofReal_le_ofReal hω
    calc ENNReal.ofReal lam * P {ω | lam ≤ M ω}
        ≤ ENNReal.ofReal lam * P {ω | ENNReal.ofReal lam ≤ ENNReal.ofReal (M ω)} :=
          mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le
      _ ≤ ∫⁻ ω, ENNReal.ofReal (M ω) ∂P :=
          mul_meas_ge_le_lintegral hM_meas.ennreal_ofReal (ENNReal.ofReal lam)
      _ ≤ ENNReal.ofReal (∫ ω, V (X 0 ω) ∂P) := hlint_le
  have hreal_ge : P.real {ω | lam ≤ M ω} ≤ (∫ ω, V (X 0 ω) ∂P) / lam := by
    have hlhs_ne_top : ENNReal.ofReal lam * P {ω | lam ≤ M ω} ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P _)
    have htoReal := (ENNReal.toReal_le_toReal hlhs_ne_top ENNReal.ofReal_ne_top).mpr hmarkov
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam.le, ← measureReal_def,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ hV_nonneg _), mul_comm] at htoReal
    exact (le_div_iff₀ hlam).mpr htoReal
  have hcompl_eq : {ω | lam ≤ M ω}ᶜ = {ω | M ω < lam} := by ext ω; simp
  have hmeas_lt : MeasurableSet {ω | M ω < lam} := measurableSet_lt hM_meas measurable_const
  have hreal_lt : P.real {ω | M ω < lam} = 1 - P.real {ω | lam ≤ M ω} := by
    rw [← hcompl_eq, measureReal_compl (measurableSet_le measurable_const hM_meas), probReal_univ]
  exact ⟨by linarith, htend⟩

private lemma det_cluster_in_sublevel_zero [ProperSpace E]
    {V ψ : E → ℝ} {lam v : ℝ} {x : ℕ → E}
    (hV_cont : Continuous V) (hV_rad : PaperLib.ODE.IsRadiallyUnbounded V)
    (hψ_cont : Continuous ψ)
    (hx_mem : ∀ k, V (x k) < lam)
    (hx_V : Tendsto (fun k ↦ V (x k)) atTop (𝓝 v)) (hv : v < lam)
    (hx_ψ : Tendsto (fun k ↦ ψ (x k)) atTop (𝓝 0)) :
    ({y | V y < lam ∧ ψ y = 0}).Nonempty ∧
      Tendsto (fun k ↦ Metric.infDist (x k) {y | V y < lam ∧ ψ y = 0}) atTop (𝓝 0) := by
  let D₀ : Set E := {y | V y < lam ∧ ψ y = 0}
  obtain ⟨r, hr_pos, hr⟩ := hV_rad lam
  have hx_cb : ∀ k, x k ∈ Metric.closedBall (0 : E) r := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    exact (not_le_of_gt (hx_mem k)) (hr (x k) (not_le.mp hgt).le)
  have hcomp : IsCompact (Metric.closedBall (0 : E) r) := isCompact_closedBall 0 r
  have hcluster_mem : ∀ (φ : ℕ → ℕ), StrictMono φ → ∃ y ∈ D₀,
      ∃ θ : ℕ → ℕ, StrictMono θ ∧ Tendsto (fun j ↦ x (φ (θ j))) atTop (𝓝 y) := fun φ hφ ↦ by
    obtain ⟨y, _, θ, hθ_mono, hθ_lim⟩ := hcomp.tendsto_subseq fun k ↦ hx_cb (φ k)
    have hV_y : V y = v := tendsto_nhds_unique
      ((hV_cont.tendsto y).comp hθ_lim) (hx_V.comp (hφ.comp hθ_mono).tendsto_atTop)
    have hψ_y : ψ y = 0 := tendsto_nhds_unique
      ((hψ_cont.tendsto y).comp hθ_lim) (hx_ψ.comp (hφ.comp hθ_mono).tendsto_atTop)
    exact ⟨y, ⟨hV_y ▸ hv, hψ_y⟩, θ, hθ_mono, hθ_lim⟩
  obtain ⟨y₀, hy₀, _⟩ := hcluster_mem id strictMono_id
  refine ⟨⟨y₀, hy₀⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  by_contra hnot
  have hex : ∀ N : ℕ, ∃ k ≥ N, ε ≤ Metric.infDist (x k) D₀ := by
    intro N
    by_contra hN
    refine hnot ⟨N, fun k hk ↦ ?_⟩
    have hlt : Metric.infDist (x k) D₀ < ε := lt_of_not_ge fun hle ↦ hN ⟨k, hk, hle⟩
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  choose next hnext_ge hnext_dist using hex
  let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next (prev + 1))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ n)) (hnext_ge (φ n + 1))
  have hφ_dist : ∀ n, ε ≤ Metric.infDist (x (φ n)) D₀ := fun n ↦ by
    cases n with
    | zero => exact hnext_dist 0
    | succ m => exact hnext_dist (φ m + 1)
  obtain ⟨y, hy_D₀, θ, _, hθ_lim⟩ := hcluster_mem φ hφ_mono
  have hinf_zero : Tendsto (fun j ↦ Metric.infDist (x (φ (θ j))) D₀) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
      (fun j ↦ Metric.infDist_le_dist_of_mem hy_D₀)
      (tendsto_iff_dist_tendsto_zero.mp hθ_lim)
  have hle : ε ≤ 0 := ge_of_tendsto hinf_zero (Eventually.of_forall fun j ↦ hφ_dist (θ j))
  linarith

private lemma stochasticLyapunov_measure_bound_core [IsProbabilityMeasure P] [ProperSpace E]
    {V ψ : E → ℝ} {lam : ℝ} {X : ℕ → Ω → E}
    (hV_cont : Continuous V) (hV_nonneg : ∀ x, 0 ≤ V x)
    (hV_rad : PaperLib.ODE.IsRadiallyUnbounded V)
    (hlam : 0 < lam) (hψ_cont : Continuous ψ) (hψ_nonneg : ∀ x, V x < lam → 0 ≤ ψ x)
    (hX_adp : StronglyAdapted ℱ X) (hV_int : ∀ k, Integrable (fun ω ↦ V (X k ω)) P)
    (hdrift : ∀ k,
      P[fun ω ↦ V (X (k + 1) ω) | ℱ k] - (fun ω ↦ V (X k ω)) ≤ᵐ[P] fun ω ↦ -ψ (X k ω))
    (hV0_lt : ∫ ω, V (X 0 ω) ∂P < lam) :
    ({x | V x < lam ∧ ψ x = 0}).Nonempty ∧
      1 - (∫ ω, V (X 0 ω) ∂P) / lam ≤
        P.real {ω | (∀ k, V (X k ω) < lam) ∧
          Tendsto (fun k ↦ Metric.infDist (X k ω) {x | V x < lam ∧ ψ x = 0}) atTop (𝓝 0)} := by
  let τ := exitTime (V := V) X lam
  let Y := stoppedProcess (fun j ω ↦ V (X j ω)) τ
  let M := ℱ.limitProcess Y P
  let D₀ : Set E := {x | V x < lam ∧ ψ x = 0}
  obtain ⟨hprob_ge, htend_M⟩ :=
    limitProcess_stoppedExit_lt_measureReal_ge hV_cont hV_nonneg hlam hψ_nonneg hX_adp hV_int
      hdrift
  have hψ_sum := summable_ae_indicator_dissipation hV_cont hV_nonneg hV_rad hψ_cont hψ_nonneg
    hX_adp hV_int hdrift
  let G₁ : Set Ω := {ω | M ω < lam}
  let G₂ : Set Ω := {ω | Tendsto (fun k ↦ Y k ω) atTop (𝓝 (M ω)) ∧
    Summable fun k : ℕ ↦ {ω' | ((k : ℕ) : WithTop ℕ) < τ ω'}.indicator (fun ω' ↦ ψ (X k ω')) ω}
  have hG₂_compl_zero : P G₂ᶜ = 0 := ae_iff.mp (htend_M.and hψ_sum)
  have hG_inter_pos : 0 < P (G₁ ∩ G₂) := by
    have hP_G₁_ge : 1 - (∫ ω, V (X 0 ω) ∂P) / lam ≤ P.real G₁ := hprob_ge
    have hpos_real : 0 < 1 - (∫ ω, V (X 0 ω) ∂P) / lam := by
      have : (∫ ω, V (X 0 ω) ∂P) / lam < 1 := (div_lt_one hlam).mpr hV0_lt
      linarith
    have hG₁_real_pos : 0 < P.real G₁ := hpos_real.trans_le hP_G₁_ge
    have hG₁_pos : 0 < P G₁ := by
      by_contra h0
      have h0' : P G₁ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
      rw [measureReal_def, h0', ENNReal.toReal_zero] at hG₁_real_pos
      exact lt_irrefl 0 hG₁_real_pos
    have hdiff_eq : P (G₁ \ G₂ᶜ) = P G₁ := measure_sdiff_null hG₂_compl_zero
    have heq_set : G₁ \ G₂ᶜ = G₁ ∩ G₂ := by ext ω; simp
    rw [← heq_set, hdiff_eq]
    exact hG₁_pos
  have hG_ne : (G₁ ∩ G₂).Nonempty := nonempty_of_measure_ne_zero hG_inter_pos.ne'
  have hgood : ∀ ω ∈ G₁ ∩ G₂, D₀.Nonempty ∧
      (∀ k, V (X k ω) < lam) ∧
      Tendsto (fun k ↦ Metric.infDist (X k ω) D₀) atTop (𝓝 0) := by
    intro ω ⟨hMω, htendω, hsumω⟩
    have hτ_top : τ ω = ⊤ := by
      by_contra hne
      have hm_ge : lam ≤ V (X (τ ω).untopA ω) := hittingAfter_mem_set_of_ne_top hne
      cases hτ : τ ω with
      | top => exact absurd hτ hne
      | coe m =>
        rw [hτ] at hm_ge
        have hY_ev : ∀ k ≥ m, lam ≤ Y k ω := fun k hk ↦ by
          have hτ_le : τ ω ≤ ((k : ℕ) : WithTop ℕ) := by
            rw [hτ]; exact WithTop.coe_le_coe.mpr hk
          dsimp only [Y]
          rw [stoppedProcess_eq_of_ge (i := k) hτ_le, hτ]
          exact hm_ge
        have hM_ge : lam ≤ M ω := ge_of_tendsto htendω (eventually_atTop.mpr ⟨m, hY_ev⟩)
        exact (not_le_of_gt hMω) hM_ge
    have hV_all : ∀ k, V (X k ω) < lam := fun k ↦ by
      have hnot := hittingAfter_eq_top_iff.mp hτ_top k k.zero_le
      simpa only [Set.mem_Ici, not_le] using hnot
    have hY_eq : ∀ k, Y k ω = V (X k ω) := fun k ↦ by
      dsimp only [Y]
      exact stoppedProcess_eq_of_le (hτ_top ▸ le_top)
    have hV_tend : Tendsto (fun k ↦ V (X k ω)) atTop (𝓝 (M ω)) := by
      simpa only [hY_eq] using htendω
    have hψ_tend : Tendsto (fun k ↦ ψ (X k ω)) atTop (𝓝 0) := by
      have hsum_eq : (fun k : ℕ ↦ ψ (X k ω)) = fun k : ℕ ↦
          {ω' | ((k : ℕ) : WithTop ℕ) < τ ω'}.indicator (fun ω' ↦ ψ (X k ω')) ω := by
        ext k
        rw [Set.indicator_of_mem
          (show ((k : ℕ) : WithTop ℕ) < τ ω from hτ_top ▸ WithTop.coe_lt_top k)]
      exact hsum_eq ▸ hsumω.tendsto_atTop_zero
    obtain ⟨hD₀_ne, hinf_tend⟩ :=
      det_cluster_in_sublevel_zero hV_cont hV_rad hψ_cont hV_all hV_tend hMω hψ_tend
    exact ⟨hD₀_ne, hV_all, hinf_tend⟩
  obtain ⟨ω₀, hω₀⟩ := hG_ne
  refine ⟨(hgood ω₀ hω₀).1, ?_⟩
  have hsub : G₁ ∩ G₂ ⊆ {ω | (∀ k, V (X k ω) < lam) ∧
      Tendsto (fun k ↦ Metric.infDist (X k ω) D₀) atTop (𝓝 0)} :=
    fun ω hω ↦ ⟨(hgood ω hω).2.1, (hgood ω hω).2.2⟩
  have hP_eq : P.real (G₁ ∩ G₂) = P.real G₁ := by
    have heq_set : G₁ \ G₂ᶜ = G₁ ∩ G₂ := by ext ω; simp
    rw [measureReal_def, ← heq_set, measure_sdiff_null hG₂_compl_zero, ← measureReal_def]
  exact hprob_ge.trans (hP_eq ▸ measureReal_mono hsub)

end StoppedSublevelTools

/-! ### 3. Local and Global Stochastic LaSalle Convergence Theorems -/

section LaSalleConvergence

variable {Ω E : Type*} [NormedAddCommGroup E] [ProperSpace E]
  {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Discrete-time local stochastic LaSalle invariance theorem**: let `V, ψ : E → ℝ` be
continuous with `V ≥ 0`, `PaperLib.ODE.IsRadiallyUnbounded V`, `0 < lam`, and `ψ ≥ 0` on
`D = {x | V x < lam}`. If `X` is strongly adapted to `ℱ`, each `V (X k ·)` is `P`-integrable,
`P[V ∘ X (k + 1) | ℱ k] - V ∘ X k ≤ᵐ[P] -ψ ∘ X k` for all `k`, and `V (X 0 ω) < lam` almost
surely, then `D₀ = {x | V x < lam ∧ ψ x = 0}` is nonempty and with probability at least
`1 - (∫ ω, V (X 0 ω) ∂P) / lam`, every iterate `X k ω` remains in `D` and
`Metric.infDist (X k ω) D₀ → 0`. -/
theorem stochasticLyapunov_convergence_measure_ge
    {V ψ : E → ℝ} {lam : ℝ} {X : ℕ → Ω → E}
    (hV_cont : Continuous V) (hV_nonneg : ∀ x, 0 ≤ V x)
    (hV_rad : PaperLib.ODE.IsRadiallyUnbounded V)
    (hlam : 0 < lam) (hψ_cont : Continuous ψ) (hψ_nonneg : ∀ x, V x < lam → 0 ≤ ψ x)
    (hX_adp : StronglyAdapted ℱ X) (hV_int : ∀ k, Integrable (fun ω ↦ V (X k ω)) P)
    (hdrift : ∀ k,
      P[fun ω ↦ V (X (k + 1) ω) | ℱ k] - (fun ω ↦ V (X k ω)) ≤ᵐ[P] fun ω ↦ -ψ (X k ω))
    (hX0 : ∀ᵐ ω ∂P, V (X 0 ω) < lam) :
    ({x | V x < lam ∧ ψ x = 0}).Nonempty ∧
      1 - (∫ ω, V (X 0 ω) ∂P) / lam ≤
        P.real {ω | (∀ k, V (X k ω) < lam) ∧
          Tendsto (fun k ↦ Metric.infDist (X k ω) {x | V x < lam ∧ ψ x = 0}) atTop (𝓝 0)} := by
  have hdiff_nn : 0 ≤ᵐ[P] fun ω ↦ lam - V (X 0 ω) := by
    filter_upwards [hX0] with ω hω
    exact sub_nonneg.mpr hω.le
  have hdiff_int : Integrable (fun ω ↦ lam - V (X 0 ω)) P :=
    (integrable_const lam).sub (hV_int 0)
  have hsupp_pos : 0 < P (Function.support fun ω ↦ lam - V (X 0 ω)) := by
    have hcompl_zero : P (Function.support fun ω ↦ lam - V (X 0 ω))ᶜ = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hX0)
      simp only [Set.mem_compl_iff, Function.mem_support, ne_eq, not_not, Set.mem_ofPred_eq,
        not_lt] at hω ⊢
      linarith
    have hsupp_one : P (Function.support fun ω ↦ lam - V (X 0 ω)) = 1 := by
      refine le_antisymm prob_le_one ?_
      let S₀ : Set Ω := Function.support fun ω ↦ lam - V (X 0 ω)
      calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
        _ = P (S₀ ∪ S₀ᶜ) := by rw [Set.union_compl_self]
        _ ≤ P S₀ + P S₀ᶜ := measure_union_le S₀ S₀ᶜ
        _ = P S₀ := by rw [hcompl_zero, add_zero]
    rw [hsupp_one]
    exact zero_lt_one
  have hint_pos : 0 < ∫ ω, (lam - V (X 0 ω)) ∂P :=
    (integral_pos_iff_support_of_nonneg_ae hdiff_nn hdiff_int).mpr hsupp_pos
  rw [integral_sub (integrable_const lam) (hV_int 0), integral_const, probReal_univ,
    smul_eq_mul, one_mul] at hint_pos
  exact stochasticLyapunov_measure_bound_core hV_cont hV_nonneg hV_rad hlam hψ_cont hψ_nonneg
    hX_adp hV_int hdrift (by linarith)

/-- **Global stochastic LaSalle invariance corollary**: if in addition `0 ≤ ψ x` everywhere on `E`
(without any bound on `V (X 0 ω)` beyond integrability), then `{x | ψ x = 0}` is nonempty and
`Metric.infDist (X k ω) {x | ψ x = 0} → 0` almost surely. -/
theorem stochasticLyapunov_ae_tendsto_infDist_zero
    {V ψ : E → ℝ} {X : ℕ → Ω → E}
    (hV_cont : Continuous V) (hV_nonneg : ∀ x, 0 ≤ V x)
    (hV_rad : PaperLib.ODE.IsRadiallyUnbounded V)
    (hψ_cont : Continuous ψ) (hψ_nonneg : ∀ x, 0 ≤ ψ x)
    (hX_adp : StronglyAdapted ℱ X) (hV_int : ∀ k, Integrable (fun ω ↦ V (X k ω)) P)
    (hdrift : ∀ k,
      P[fun ω ↦ V (X (k + 1) ω) | ℱ k] - (fun ω ↦ V (X k ω)) ≤ᵐ[P] fun ω ↦ -ψ (X k ω)) :
    {x | ψ x = 0}.Nonempty ∧
      ∀ᵐ ω ∂P, Tendsto (fun k ↦ Metric.infDist (X k ω) {x | ψ x = 0}) atTop (𝓝 0) := by
  let lam : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) * (∫ ω, V (X 0 ω) ∂P + 1)
  have hI0_nn : 0 ≤ ∫ ω, V (X 0 ω) ∂P := integral_nonneg fun _ ↦ hV_nonneg _
  have hlam_pos : ∀ n, 0 < lam n := fun n ↦ by dsimp only [lam]; positivity
  have hI0_lt : ∀ n, ∫ ω, V (X 0 ω) ∂P < lam n := fun n ↦ by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    dsimp only [lam]
    nlinarith
  have hcore : ∀ n : ℕ, ({x | V x < lam n ∧ ψ x = 0}).Nonempty ∧
      1 - (∫ ω, V (X 0 ω) ∂P) / lam n ≤
        P.real {ω | (∀ k, V (X k ω) < lam n) ∧
          Tendsto (fun k ↦ Metric.infDist (X k ω) {x | V x < lam n ∧ ψ x = 0}) atTop (𝓝 0)} :=
    fun n ↦ stochasticLyapunov_measure_bound_core hV_cont hV_nonneg hV_rad (hlam_pos n)
      hψ_cont (fun x _ ↦ hψ_nonneg x) hX_adp hV_int hdrift (hI0_lt n)
  obtain ⟨x₀, hx₀⟩ := (hcore 0).1
  refine ⟨⟨x₀, hx₀.2⟩, ?_⟩
  let S : Set Ω := {ω | Tendsto (fun k ↦ Metric.infDist (X k ω) {x | ψ x = 0}) atTop (𝓝 0)}
  have hS_meas : MeasurableSet S :=
    measurableSet_tendsto (nhds 0) fun k ↦
      ((Metric.continuous_infDist_pt {x | ψ x = 0}).comp_stronglyMeasurable
        (hX_adp k)).measurable.mono (ℱ.le k) le_rfl
  have hP_le : ∀ n : ℕ, P Sᶜ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n ↦ by
    let E_n : Set Ω := {ω | (∀ k, V (X k ω) < lam n) ∧
      Tendsto (fun k ↦ Metric.infDist (X k ω) {x | V x < lam n ∧ ψ x = 0}) atTop (𝓝 0)}
    have hE_n_sub : E_n ⊆ S := by
      intro ω hω
      obtain ⟨x_n, hx_n⟩ := (hcore n).1
      have hD_sub : {x | V x < lam n ∧ ψ x = 0} ⊆ {x | ψ x = 0} := fun _ hx ↦ hx.2
      exact squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
        (fun k ↦ Metric.infDist_le_infDist_of_subset hD_sub ⟨x_n, hx_n⟩) hω.2
    have hS_ge_real : 1 - 1 / ((n : ℝ) + 1) ≤ P.real E_n := by
      have hdiv : (∫ ω, V (X 0 ω) ∂P) / lam n ≤ 1 / ((n : ℝ) + 1) := by
        dsimp only [lam]
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hI_le : ∫ ω, V (X 0 ω) ∂P ≤ ∫ ω, V (X 0 ω) ∂P + 1 := by linarith
        rw [div_le_div_iff₀ (mul_pos hn_pos (by linarith)) hn_pos]
        nlinarith
      linarith [(hcore n).2]
    have hS_real_ge : 1 - 1 / ((n : ℝ) + 1) ≤ P.real S :=
      hS_ge_real.trans (measureReal_mono hE_n_sub)
    have hSc_real : P.real Sᶜ ≤ 1 / ((n : ℝ) + 1) := by
      rw [measureReal_compl hS_meas, probReal_univ]
      linarith [hS_real_ge]
    rw [measureReal_def] at hSc_real
    calc P Sᶜ = ENNReal.ofReal (P Sᶜ).toReal := (ENNReal.ofReal_toReal (measure_ne_top P Sᶜ)).symm
      _ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := ENNReal.ofReal_le_ofReal hSc_real
  have hSc_zero : P Sᶜ = 0 := by
    rw [← le_zero_iff]
    refine ge_of_tendsto ?_ (Eventually.of_forall (f := atTop) hP_le)
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.tendsto 0 |>.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact ae_iff.mpr hSc_zero

end LaSalleConvergence

/-! ### 4. Positive-Definite Asymptotic Stability in Probability -/

section AsymptoticStabilityInProb

/-- **Ville maximal bound via class-$\mathcal{K}$ lower bound**: if `h₁ ‖x‖ ≤ V x` with
`ODE.IsClassK h₁` and the sublevel drift condition holds on `{x | V x < lam}`, then for every
`ε > 0`, `P.real {ω | ∃ k, ε ≤ ‖X k ω‖} ≤ (∫ ω, V (X 0 ω) ∂P) / min lam (h₁ ε)`. -/
theorem stochasticLyapunov_measureReal_sup_ge_le
    {Ω E : Type*} [NormedAddCommGroup E]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {V ψ : E → ℝ} {h₁ : ℝ → ℝ} {lam ε : ℝ} {X : ℕ → Ω → E}
    (hV_cont : Continuous V) (hV_nonneg : ∀ x, 0 ≤ V x) (hlam : 0 < lam)
    (hψ_nonneg : ∀ x, V x < lam → 0 ≤ ψ x)
    (hX_adp : StronglyAdapted ℱ X) (hV_int : ∀ k, Integrable (fun ω ↦ V (X k ω)) P)
    (hdrift : ∀ k,
      P[fun ω ↦ V (X (k + 1) ω) | ℱ k] - (fun ω ↦ V (X k ω)) ≤ᵐ[P] fun ω ↦ -ψ (X k ω))
    (hh₁ : ODE.IsClassK h₁) (hlow : ∀ x, h₁ ‖x‖ ≤ V x) (hε : 0 < ε) :
    P.real {ω | ∃ k, ε ≤ ‖X k ω‖} ≤ (∫ ω, V (X 0 ω) ∂P) / min lam (h₁ ε) := by
  let τ := exitTime (V := V) X lam
  let Y := stoppedProcess (fun j ω ↦ V (X j ω)) τ
  have hY_sm := supermartingale_stoppedExit hV_cont hψ_nonneg hX_adp hV_int hdrift
  have hY_nn : ∀ k, 0 ≤ᵐ[P] Y k := fun k ↦ ae_of_all _ fun ω ↦ hV_nonneg _
  have hc_pos : 0 < min lam (h₁ ε) := lt_min hlam (hh₁.pos hε)
  have hville := hY_sm.measureReal_exists_ge_le_div hY_nn hc_pos
  have hY0_eq : ∫ ω, Y 0 ω ∂P = ∫ ω, V (X 0 ω) ∂P :=
    integral_congr_ae (ae_of_all _ fun ω ↦ by simp [Y, stoppedProcess])
  rw [hY0_eq] at hville
  have hsub : {ω | ∃ k, ε ≤ ‖X k ω‖} ⊆ {ω | ∃ k, min lam (h₁ ε) ≤ Y k ω} := by
    rintro ω ⟨k, hk⟩
    by_cases hτ : τ ω = ⊤
    · refine ⟨k, ?_⟩
      dsimp only [Y]
      rw [stoppedProcess_eq_of_le (hτ ▸ le_top)]
      exact (min_le_right lam (h₁ ε)).trans
        ((hh₁.monotoneOn hε.le (norm_nonneg _) hk).trans (hlow (X k ω)))
    · have hm_ge : lam ≤ V (X (τ ω).untopA ω) := hittingAfter_mem_set_of_ne_top hτ
      cases hτ' : τ ω with
      | top => exact absurd hτ' hτ
      | coe m =>
        rw [hτ'] at hm_ge
        refine ⟨m, ?_⟩
        have hτ_le : τ ω ≤ ((m : ℕ) : WithTop ℕ) := hτ'.le
        dsimp only [Y]
        rw [stoppedProcess_eq_of_ge (i := m) hτ_le, hτ']
        exact (min_le_left lam (h₁ ε)).trans hm_ge
  exact (measureReal_mono hsub).trans hville

/-- **Discrete-time stochastic Lyapunov asymptotic stability in probability**: if `V, ψ : E → ℝ`
are continuous, `PaperLib.ODE.IsRadiallyUnbounded V`, `h₁ ‖x‖ ≤ V x ≤ h₂ ‖x‖` for
class-$\mathcal{K}$ functions `h₁, h₂`, and every process `X x₀` starting at `x₀ ∈ {x | V x < lam}`
satisfies the drift condition with `ψ 0 = 0` and `0 < ψ x` on `{x | V x < lam} \ {0}`, then `X`
is asymptotically stable in probability at `0`. -/
theorem stochasticLyapunov_asympStableInProb
    {Ω E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {V ψ : E → ℝ} {h₁ h₂ : ℝ → ℝ} {lam : ℝ} {X : E → ℕ → Ω → E}
    (hV_cont : Continuous V) (hV_rad : PaperLib.ODE.IsRadiallyUnbounded V) (hlam : 0 < lam)
    (hψ_cont : Continuous ψ) (hψ_zero : ψ 0 = 0)
    (hψ_pos : ∀ x, V x < lam → x ≠ 0 → 0 < ψ x)
    (hh₁ : ODE.IsClassK h₁) (hh₂ : ODE.IsClassK h₂)
    (hlow : ∀ x, h₁ ‖x‖ ≤ V x) (hup : ∀ x, V x ≤ h₂ ‖x‖)
    (hX_init : ∀ x₀, V x₀ < lam → ∀ᵐ ω ∂P, X x₀ 0 ω = x₀)
    (hX_adp : ∀ x₀, V x₀ < lam → StronglyAdapted ℱ (X x₀))
    (hV_int : ∀ x₀, V x₀ < lam → ∀ k, Integrable (fun ω ↦ V (X x₀ k ω)) P)
    (hdrift : ∀ x₀, V x₀ < lam → ∀ k,
      P[fun ω ↦ V (X x₀ (k + 1) ω) | ℱ k] - (fun ω ↦ V (X x₀ k ω)) ≤ᵐ[P]
        fun ω ↦ -ψ (X x₀ k ω)) :
    IsDiscreteStochAsympStableInProb X P := by
  have hV_nn : ∀ x, 0 ≤ V x := fun x ↦ (hh₁.nonneg (norm_nonneg x)).trans (hlow x)
  have hψ_nn : ∀ x, V x < lam → 0 ≤ ψ x := fun x hx ↦ by
    rcases eq_or_ne x 0 with rfl | hne
    · exact hψ_zero.ge
    · exact (hψ_pos x hx hne).le
  obtain ⟨δ₀, hδ₀, hball_sub⟩ := hh₂.exists_pos_forall_lt hlam
  have hsub_D : ∀ x₀ : E, ‖x₀‖ < δ₀ → V x₀ < lam := fun x₀ hx₀ ↦
    (hup x₀).trans_lt (hball_sub ‖x₀‖ ⟨norm_nonneg x₀, hx₀⟩)
  have hI0_eq : ∀ x₀, V x₀ < lam → ∫ ω, V (X x₀ 0 ω) ∂P = V x₀ := fun x₀ hx₀ ↦ by
    have hae : (fun ω ↦ V (X x₀ 0 ω)) =ᵐ[P] fun _ ↦ V x₀ := by
      filter_upwards [hX_init x₀ hx₀] with ω hω using congrArg V hω
    rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]
  refine ⟨fun ε hε η hη ↦ ?_, fun η hη ↦ ?_⟩
  · let c := min lam (h₁ ε)
    have hc_pos : 0 < c := lt_min hlam (hh₁.pos hε)
    obtain ⟨δ₁, hδ₁, hδ₁_lt⟩ := hh₂.exists_pos_forall_lt (mul_pos hη hc_pos)
    refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun x₀ hx₀ ↦ ?_⟩
    have hx₀_D : V x₀ < lam := hsub_D x₀ (hx₀.trans_le (min_le_left _ _))
    have hV_bound := stochasticLyapunov_measureReal_sup_ge_le hV_cont hV_nn hlam hψ_nn
      (hX_adp x₀ hx₀_D) (hV_int x₀ hx₀_D) (hdrift x₀ hx₀_D) hh₁ hlow hε
    rw [hI0_eq x₀ hx₀_D] at hV_bound
    have hVx₀_lt : V x₀ ≤ η * c :=
      ((hup x₀).trans_lt (hδ₁_lt ‖x₀‖ ⟨norm_nonneg x₀, hx₀.trans_le (min_le_right _ _)⟩)).le
    exact hV_bound.trans ((div_le_iff₀ hc_pos).mpr hVx₀_lt)
  · obtain ⟨δ₂, hδ₂, hδ₂_lt⟩ := hh₂.exists_pos_forall_lt (mul_pos hη hlam)
    refine ⟨min δ₀ δ₂, lt_min hδ₀ hδ₂, fun x₀ hx₀ ↦ ?_⟩
    have hx₀_D : V x₀ < lam := hsub_D x₀ (hx₀.trans_le (min_le_left _ _))
    have hX0_ae : ∀ᵐ ω ∂P, V (X x₀ 0 ω) < lam := by
      filter_upwards [hX_init x₀ hx₀_D] with ω hω
      rwa [hω]
    have hconv := (stochasticLyapunov_convergence_measure_ge hV_cont hV_nn hV_rad hlam hψ_cont
      hψ_nn (hX_adp x₀ hx₀_D) (hV_int x₀ hx₀_D) (hdrift x₀ hx₀_D) hX0_ae).2
    rw [hI0_eq x₀ hx₀_D] at hconv
    have hD₀_eq : ({x | V x < lam ∧ ψ x = 0} : Set E) = {0} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun ⟨hxV, hxψ⟩ ↦ by_contra fun hne ↦ (hψ_pos x hxV hne).ne' hxψ, ?_⟩
      rintro rfl
      refine ⟨?_, hψ_zero⟩
      calc V 0 ≤ h₂ ‖(0 : E)‖ := hup 0
        _ = 0 := by simp [hh₂.map_zero]
        _ < lam := hlam
    have hsub : {ω | (∀ k, V (X x₀ k ω) < lam) ∧
        Tendsto (fun k ↦ Metric.infDist (X x₀ k ω) {x | V x < lam ∧ ψ x = 0}) atTop (𝓝 0)} ⊆
        {ω | Tendsto (fun k ↦ X x₀ k ω) atTop (𝓝 0)} := by
      intro ω hω
      have hlim := hω.2
      simp only [hD₀_eq, Metric.infDist_singleton, dist_zero_right] at hlim
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hlim
    have hVx₀_lt : V x₀ ≤ η * lam :=
      ((hup x₀).trans_lt (hδ₂_lt ‖x₀‖ ⟨norm_nonneg x₀, hx₀.trans_le (min_le_right _ _)⟩)).le
    have hfrac : V x₀ / lam ≤ η := (div_le_iff₀ hlam).mpr hVx₀_lt
    linarith [hconv.trans (measureReal_mono hsub)]

end AsymptoticStabilityInProb

/-! ### 5. Exponential Rate and Global Almost-Sure Exponential Stability -/

section ExponentialStability

/-- **Stochastic Lyapunov exponential decay theorem**: if `V` is continuous and nonnegative,
`0 < α < 1`, `X` is strongly adapted, each `V (X k ·)` is integrable, and
`P[V ∘ X (k + 1) | ℱ k] - V ∘ X k ≤ᵐ[P] -α * V ∘ X k` for all `k`, then:
(a) `∫ ω, V (X k ω) ∂P ≤ (1 - α) ^ k * ∫ ω, V (X 0 ω) ∂P` for all `k`;
(b) almost surely there exists `C ≥ 0` such that `V (X k ω) ≤ C * (1 - α) ^ k` for all `k`;
(c) `V (X k ω) → 0` almost surely. -/
theorem stochasticLyapunov_exp_decay_rate
    {Ω E : Type*} [TopologicalSpace E]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {V : E → ℝ} {α : ℝ} {X : ℕ → Ω → E}
    (hV_cont : Continuous V) (hV_nonneg : ∀ x, 0 ≤ V x)
    (hα0 : 0 < α) (hα1 : α < 1)
    (hX_adp : StronglyAdapted ℱ X) (hV_int : ∀ k, Integrable (fun ω ↦ V (X k ω)) P)
    (hdrift : ∀ k,
      P[fun ω ↦ V (X (k + 1) ω) | ℱ k] - (fun ω ↦ V (X k ω)) ≤ᵐ[P] fun ω ↦ -α * V (X k ω)) :
    (∀ k, ∫ ω, V (X k ω) ∂P ≤ (1 - α) ^ k * ∫ ω, V (X 0 ω) ∂P) ∧
      (∀ᵐ ω ∂P, ∃ C ≥ (0 : ℝ), ∀ k, V (X k ω) ≤ C * (1 - α) ^ k) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ V (X k ω)) atTop (𝓝 0)) := by
  let r : ℝ := 1 - α
  have hr_pos : 0 < r := sub_pos.mpr hα1
  have hr_lt : r < 1 := sub_lt_self 1 hα0
  let U : ℕ → Ω → ℝ := fun k ω ↦ V (X k ω)
  have hU_adp : StronglyAdapted ℱ U := fun k ↦ hV_cont.comp_stronglyMeasurable (hX_adp k)
  have hU_step : ∀ k, P[U (k + 1) | ℱ k] ≤ᵐ[P] fun ω ↦ r * U k ω := fun k ↦ by
    filter_upwards [hdrift k] with ω hω
    simp only [Pi.sub_apply] at hω
    dsimp only [U, r]
    linarith
  have hexp_decay : ∀ k, ∫ ω, U k ω ∂P ≤ r ^ k * ∫ ω, U 0 ω ∂P := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      calc ∫ ω, U (m + 1) ω ∂P
          = ∫ ω, P[U (m + 1) | ℱ m] ω ∂P := (integral_condExp (ℱ.le m)).symm
        _ ≤ ∫ ω, r * U m ω ∂P :=
            integral_mono_ae integrable_condExp ((hV_int m).const_mul r) (hU_step m)
        _ = r * ∫ ω, U m ω ∂P := integral_const_mul r (U m)
        _ ≤ r * (r ^ m * ∫ ω, U 0 ω ∂P) := mul_le_mul_of_nonneg_left ih hr_pos.le
        _ = r ^ (m + 1) * ∫ ω, U 0 ω ∂P := by rw [pow_succ']; ring
  let Z : ℕ → Ω → ℝ := fun k ω ↦ (r⁻¹) ^ k * U k ω
  have hZ_adp : StronglyAdapted ℱ Z := fun k ↦ (hU_adp k).const_mul ((r⁻¹) ^ k)
  have hZ_int : ∀ k, Integrable (Z k) P := fun k ↦ (hV_int k).const_mul ((r⁻¹) ^ k)
  have hZ_nn : ∀ k, 0 ≤ᵐ[P] Z k := fun k ↦
    ae_of_all _ fun ω ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr hr_pos.le) k) (hV_nonneg _)
  have hZ_sm : Supermartingale Z ℱ P := by
    refine supermartingale_nat hZ_adp hZ_int fun k ↦ ?_
    have hsmul : P[Z (k + 1) | ℱ k] =ᵐ[P] fun ω ↦ (r⁻¹) ^ (k + 1) * P[U (k + 1) | ℱ k] ω :=
      condExp_smul ((r⁻¹) ^ (k + 1)) (U (k + 1)) (ℱ k)
    filter_upwards [hsmul, hU_step k] with ω hω hle
    rw [hω]
    have hpow_nn : 0 ≤ (r⁻¹) ^ (k + 1) := pow_nonneg (inv_nonneg.mpr hr_pos.le) _
    calc (r⁻¹) ^ (k + 1) * P[U (k + 1) | ℱ k] ω
        ≤ (r⁻¹) ^ (k + 1) * (r * U k ω) := mul_le_mul_of_nonneg_left hle hpow_nn
      _ = (r⁻¹) ^ k * U k ω := by
          rw [pow_succ, mul_assoc, ← mul_assoc r⁻¹ r (U k ω), inv_mul_cancel₀ hr_pos.ne', one_mul]
  have hae_C : ∀ᵐ ω ∂P, ∃ C ≥ (0 : ℝ), ∀ k, U k ω ≤ C * r ^ k := by
    filter_upwards [hZ_sm.exists_nonneg_ae_tendsto hZ_nn] with ω ⟨z, _, hz⟩
    obtain ⟨M, hM⟩ := hz.bddAbove_range
    refine ⟨max M 0, le_max_right M 0, fun k ↦ ?_⟩
    have hZk_le : (r⁻¹) ^ k * U k ω ≤ max M 0 :=
      (hM (Set.mem_range_self k)).trans (le_max_left M 0)
    have hrk_nn : 0 ≤ r ^ k := pow_nonneg hr_pos.le k
    calc U k ω = r ^ k * ((r⁻¹) ^ k * U k ω) := by
          rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr_pos.ne', one_pow, one_mul]
      _ ≤ r ^ k * max M 0 := mul_le_mul_of_nonneg_left hZk_le hrk_nn
      _ = max M 0 * r ^ k := mul_comm _ _
  have hae_lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ U k ω) atTop (𝓝 0) := by
    filter_upwards [hae_C] with ω ⟨C, _, hC⟩
    exact squeeze_zero (fun _ ↦ hV_nonneg _) hC
      (by simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt).const_mul C)
  exact ⟨hexp_decay, hae_C, hae_lim⟩

/-- **Sample-path norm exponential decay and uniform excursion tail bound**: if in addition
`c₁ * ‖x‖ ^ a ≤ V x ≤ c₂ * ‖x‖ ^ a` with `0 < c₁`, `0 < c₂`, `0 < a`, then almost surely
`‖X k ω‖ ≤ C * ((1 - α) ^ (1 / a)) ^ k` for some `C ≥ 0`, and for every `ε > 0`,
`P.real {ω | ∃ k, ε ≤ ‖X k ω‖} ≤ (c₂ * ∫ ω, ‖X 0 ω‖ ^ a ∂P) / (c₁ * ε ^ a)`. -/
theorem stochasticLyapunov_ae_norm_exp_decay
    {Ω E : Type*} [NormedAddCommGroup E]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {V : E → ℝ} {c₁ c₂ a α : ℝ} {X : ℕ → Ω → E}
    (hV_cont : Continuous V) (hc₁ : 0 < c₁) (_hc₂ : 0 < c₂) (ha : 0 < a)
    (hlow : ∀ x, c₁ * ‖x‖ ^ a ≤ V x) (hup : ∀ x, V x ≤ c₂ * ‖x‖ ^ a)
    (hα0 : 0 < α) (hα1 : α < 1)
    (hX_adp : StronglyAdapted ℱ X) (hV_int : ∀ k, Integrable (fun ω ↦ V (X k ω)) P)
    (hdrift : ∀ k,
      P[fun ω ↦ V (X (k + 1) ω) | ℱ k] - (fun ω ↦ V (X k ω)) ≤ᵐ[P] fun ω ↦ -α * V (X k ω)) :
    (∀ᵐ ω ∂P, ∃ C ≥ (0 : ℝ), ∀ k, ‖X k ω‖ ≤ C * ((1 - α) ^ (1 / a)) ^ k) ∧
      ∀ ⦃ε : ℝ⦄, 0 < ε →
        P.real {ω | ∃ k, ε ≤ ‖X k ω‖} ≤ (c₂ * ∫ ω, ‖X 0 ω‖ ^ a ∂P) / (c₁ * ε ^ a) := by
  have hV_nn : ∀ x, 0 ≤ V x := fun x ↦
    (mul_nonneg hc₁.le (Real.rpow_nonneg (norm_nonneg x) a)).trans (hlow x)
  have hdec := stochasticLyapunov_exp_decay_rate hV_cont hV_nn hα0 hα1 hX_adp hV_int hdrift
  have hr_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hnorm_decay : ∀ᵐ ω ∂P, ∃ C ≥ (0 : ℝ), ∀ k, ‖X k ω‖ ≤ C * ((1 - α) ^ (1 / a)) ^ k := by
    filter_upwards [hdec.2.1] with ω ⟨C₀, hC₀_nn, hC₀⟩
    refine ⟨(C₀ / c₁) ^ (1 / a), Real.rpow_nonneg (div_nonneg hC₀_nn hc₁.le) _, fun k ↦ ?_⟩
    have hpow_le : ‖X k ω‖ ^ a ≤ (C₀ / c₁) * (1 - α) ^ k := by
      rw [div_mul_eq_mul_div, le_div_iff₀' hc₁]
      exact (hlow (X k ω)).trans (hC₀ k)
    have h1 : (‖X k ω‖ ^ a) ^ (1 / a) = ‖X k ω‖ := by
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel ha.ne', Real.rpow_one]
    have h2 : (((C₀ / c₁) * (1 - α) ^ k) ^ (1 / a)) =
        (C₀ / c₁) ^ (1 / a) * ((1 - α) ^ (1 / a)) ^ k := by
      rw [Real.mul_rpow (div_nonneg hC₀_nn hc₁.le) (pow_nonneg hr_pos.le k),
        ← Real.rpow_natCast (1 - α) k, ← Real.rpow_mul hr_pos.le,
        mul_comm (k : ℝ) (1 / a), Real.rpow_mul hr_pos.le, Real.rpow_natCast]
    calc ‖X k ω‖ = (‖X k ω‖ ^ a) ^ (1 / a) := h1.symm
      _ ≤ ((C₀ / c₁) * (1 - α) ^ k) ^ (1 / a) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) a) hpow_le (one_div_pos.mpr ha).le
      _ = (C₀ / c₁) ^ (1 / a) * ((1 - α) ^ (1 / a)) ^ k := h2
  refine ⟨hnorm_decay, fun ε hε ↦ ?_⟩
  let U : ℕ → Ω → ℝ := fun k ω ↦ V (X k ω)
  have hU_adp : StronglyAdapted ℱ U := fun k ↦ hV_cont.comp_stronglyMeasurable (hX_adp k)
  have hU_sm : Supermartingale U ℱ P := by
    refine supermartingale_nat hU_adp hV_int fun k ↦ ?_
    filter_upwards [hdrift k] with ω hω
    simp only [Pi.sub_apply] at hω
    have : -α * U k ω ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα0.le) (hV_nn _)
    linarith
  have hU_nn : ∀ k, 0 ≤ᵐ[P] U k := fun k ↦ ae_of_all _ fun ω ↦ hV_nn _
  have hthresh : 0 < c₁ * ε ^ a := mul_pos hc₁ (Real.rpow_pos_of_pos hε a)
  have hville := hU_sm.measureReal_exists_ge_le_div hU_nn hthresh
  have hsub : {ω | ∃ k, ε ≤ ‖X k ω‖} ⊆ {ω | ∃ k, c₁ * ε ^ a ≤ U k ω} := fun ω ⟨k, hk⟩ ↦
    ⟨k, (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε.le hk ha.le) hc₁.le).trans
      (hlow (X k ω))⟩
  have hnorm0_int : Integrable (fun ω ↦ ‖X 0 ω‖ ^ a) P := by
    have hsm : StronglyMeasurable fun ω ↦ ‖X 0 ω‖ ^ a :=
      ((continuous_norm.rpow_const fun _ ↦ Or.inr ha.le).comp_stronglyMeasurable
        (hX_adp 0)).mono (ℱ.le 0)
    refine ((hV_int 0).const_mul c₁⁻¹).mono' hsm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) a)]
    calc ‖X 0 ω‖ ^ a = c₁⁻¹ * (c₁ * ‖X 0 ω‖ ^ a) := by
          rw [← mul_assoc, inv_mul_cancel₀ hc₁.ne', one_mul]
      _ ≤ c₁⁻¹ * V (X 0 ω) := mul_le_mul_of_nonneg_left (hlow (X 0 ω)) (inv_nonneg.mpr hc₁.le)
  have hI0_le : ∫ ω, U 0 ω ∂P ≤ c₂ * ∫ ω, ‖X 0 ω‖ ^ a ∂P := by
    rw [← integral_const_mul]
    exact integral_mono (hV_int 0) (hnorm0_int.const_mul c₂) fun ω ↦ hup (X 0 ω)
  exact (measureReal_mono hsub).trans
    (hville.trans (div_le_div_of_nonneg_right hI0_le hthresh.le))

/-- **Global almost-sure exponential stability criterion**: if `V` is continuous with
`c₁ * ‖x‖ ^ a ≤ V x ≤ c₂ * ‖x‖ ^ a` (`0 < c₁, c₂, a`) and every process `X x₀` starting at
`x₀` satisfies `P[V ∘ X x₀ (k + 1) | ℱ k] - V ∘ X x₀ k ≤ᵐ[P] -α * V ∘ X x₀ k` (`0 < α < 1`),
then `X` is globally almost surely exponentially stable at `0`. -/
theorem stochasticLyapunov_globallyASExpStable
    {Ω E : Type*} [NormedAddCommGroup E]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {V : E → ℝ} {c₁ c₂ a α : ℝ} {X : E → ℕ → Ω → E}
    (hV_cont : Continuous V) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (ha : 0 < a)
    (hlow : ∀ x, c₁ * ‖x‖ ^ a ≤ V x) (hup : ∀ x, V x ≤ c₂ * ‖x‖ ^ a)
    (hα0 : 0 < α) (hα1 : α < 1)
    (hX_init : ∀ x₀, ∀ᵐ ω ∂P, X x₀ 0 ω = x₀)
    (hX_adp : ∀ x₀, StronglyAdapted ℱ (X x₀))
    (hV_int : ∀ x₀ k, Integrable (fun ω ↦ V (X x₀ k ω)) P)
    (hdrift : ∀ x₀ k,
      P[fun ω ↦ V (X x₀ (k + 1) ω) | ℱ k] - (fun ω ↦ V (X x₀ k ω)) ≤ᵐ[P]
        fun ω ↦ -α * V (X x₀ k ω)) :
    IsDiscreteStochGloballyASExpStable X P := by
  have hr_mem : (1 - α) ^ (1 / a) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos (sub_pos.mpr hα1) _,
      Real.rpow_lt_one (sub_pos.mpr hα1).le (sub_lt_self 1 hα0) (one_div_pos.mpr ha)⟩
  refine ⟨fun ε hε η hη ↦ ?_, (1 - α) ^ (1 / a), hr_mem, fun x₀ ↦
    (stochasticLyapunov_ae_norm_exp_decay hV_cont hc₁ hc₂ ha hlow hup hα0 hα1 (hX_adp x₀)
      (hV_int x₀) (hdrift x₀)).1⟩
  let M := (η * c₁ * ε ^ a) / c₂
  have hM_pos : 0 < M := div_pos (mul_pos (mul_pos hη hc₁) (Real.rpow_pos_of_pos hε a)) hc₂
  refine ⟨M ^ (1 / a), Real.rpow_pos_of_pos hM_pos _, fun x₀ hx₀ ↦ ?_⟩
  have hbound := (stochasticLyapunov_ae_norm_exp_decay hV_cont hc₁ hc₂ ha hlow hup hα0 hα1
    (hX_adp x₀) (hV_int x₀) (hdrift x₀)).2 hε
  have hI0 : ∫ ω, ‖X x₀ 0 ω‖ ^ a ∂P = ‖x₀‖ ^ a := by
    have hae : (fun ω ↦ ‖X x₀ 0 ω‖ ^ a) =ᵐ[P] fun _ ↦ ‖x₀‖ ^ a := by
      filter_upwards [hX_init x₀] with ω hω using by rw [hω]
    rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [hI0] at hbound
  have hpow_lt : ‖x₀‖ ^ a < M := by
    have hlt := Real.rpow_lt_rpow (norm_nonneg x₀) hx₀ ha
    rwa [← Real.rpow_mul hM_pos.le, one_div_mul_cancel ha.ne', Real.rpow_one] at hlt
  have hnum_le : c₂ * ‖x₀‖ ^ a ≤ η * (c₁ * ε ^ a) := by
    have h1 := mul_le_mul_of_nonneg_left hpow_lt.le hc₂.le
    dsimp only [M] at h1
    rw [mul_div_cancel₀ _ hc₂.ne'] at h1
    linarith
  exact hbound.trans ((div_le_iff₀ (mul_pos hc₁ (Real.rpow_pos_of_pos hε a))).mpr hnum_le)

end ExponentialStability

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section WitnessTools

private noncomputable def fairCoinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

private instance instIsProbabilityMeasureFairCoin :
    IsProbabilityMeasure fairCoinMeasure := by
  constructor
  simp only [fairCoinMeasure, one_div, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply,
    Pi.add_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private lemma integral_fairCoinMeasure (f : Bool → ℝ) :
    ∫ ω, f ω ∂fairCoinMeasure = (1 / 2 : ℝ) * (f false + f true) := by
  have hdirac_f : ∫ ω, f ω ∂Measure.dirac false = f false := integral_dirac f false
  have hdirac_t : ∫ ω, f ω ∂Measure.dirac true = f true := integral_dirac f true
  rw [fairCoinMeasure, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, integral_add_measure Integrable.of_finite Integrable.of_finite,
    hdirac_f, hdirac_t, smul_eq_mul]

end WitnessTools

section Witnesses

/-- Active witness on `EuclideanSpace ℝ (Fin 1)` and `Bool`: the deterministic geometric
contraction `X x₀ k _ = (1 / 2 : ℝ) ^ k • x₀` satisfies `stochasticLyapunov_exp_decay_rate`,
`stochasticLyapunov_globallyASExpStable`, `IsDiscreteStochGloballyASExpStable`, and
`IsDiscreteStochAsympStableInProb`, with exact quadratic expectation decay
`∫ ω, ‖X x₀ k ω‖ ^ 2 ∂μ = (1 / 4 : ℝ) ^ k * ‖x₀‖ ^ 2`. -/
theorem exists_euclideanOne_geometric_contraction_expStable :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool))
      (X : EuclideanSpace ℝ (Fin 1) → ℕ → Bool → EuclideanSpace ℝ (Fin 1)),
      IsProbabilityMeasure μ ∧
      (∀ x₀, StronglyAdapted ℱ (X x₀)) ∧
      IsDiscreteStochGloballyASExpStable X μ ∧
      IsDiscreteStochAsympStableInProb X μ ∧
      (∀ x₀ k, ∫ ω, ‖X x₀ k ω‖ ^ 2 ∂μ = (1 / 4 : ℝ) ^ k * ‖x₀‖ ^ 2) := by
  let μ : Measure Bool := fairCoinMeasure
  let ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool) := Filtration.const ℕ ⊤ le_rfl
  let X : EuclideanSpace ℝ (Fin 1) → ℕ → Bool → EuclideanSpace ℝ (Fin 1) :=
    fun x₀ k _ ↦ (1 / 2 : ℝ) ^ k • x₀
  let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2
  have hV_cont : Continuous V := continuous_norm.pow 2
  have hlow : ∀ x : EuclideanSpace ℝ (Fin 1), (1 : ℝ) * ‖x‖ ^ (2 : ℝ) ≤ V x := fun x ↦ by
    simp [V]
  have hup : ∀ x : EuclideanSpace ℝ (Fin 1), V x ≤ (1 : ℝ) * ‖x‖ ^ (2 : ℝ) := fun x ↦ by
    simp [V]
  have hX_adp : ∀ x₀, StronglyAdapted ℱ (X x₀) := fun _ _ ↦ stronglyMeasurable_const
  have hV_int : ∀ x₀ k, Integrable (fun ω ↦ V (X x₀ k ω)) μ := fun _ _ ↦ Integrable.of_finite
  have hdrift : ∀ x₀ k,
      μ[fun ω ↦ V (X x₀ (k + 1) ω) | ℱ k] - (fun ω ↦ V (X x₀ k ω)) ≤ᵐ[μ]
        fun ω ↦ -(3 / 4 : ℝ) * V (X x₀ k ω) := fun x₀ k ↦ by
    have hV_succ : (fun ω ↦ V (X x₀ (k + 1) ω)) = fun _ ↦ (1 / 4 : ℝ) ^ (k + 1) * ‖x₀‖ ^ 2 := by
      ext ω
      simp only [V, X, norm_smul,
        Real.norm_of_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) _), mul_pow, ← pow_mul]
      rw [show (1 / 2 : ℝ) ^ ((k + 1) * 2) = (1 / 4 : ℝ) ^ (k + 1) by
        rw [mul_comm, pow_mul]; norm_num]
    rw [hV_succ, condExp_const (μ := μ) (ℱ.le k)]
    refine ae_of_all _ fun _ ↦ le_of_eq ?_
    simp only [Pi.sub_apply, V, X, norm_smul,
      Real.norm_of_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) _), mul_pow, ← pow_mul]
    rw [show (1 / 2 : ℝ) ^ (k * 2) = (1 / 4 : ℝ) ^ k by rw [mul_comm, pow_mul]; norm_num]
    rw [pow_succ']
    ring
  have hgas : IsDiscreteStochGloballyASExpStable X μ :=
    stochasticLyapunov_globallyASExpStable hV_cont zero_lt_one zero_lt_one two_pos hlow hup
      (by norm_num) (by norm_num) (fun _ ↦ ae_of_all _ fun _ ↦ by simp [X]) hX_adp hV_int hdrift
  refine ⟨μ, ℱ, X, instIsProbabilityMeasureFairCoin, hX_adp, hgas,
    hgas.isDiscreteStochAsympStableInProb, fun x₀ k ↦ ?_⟩
  have hconst : (fun ω : Bool ↦ ‖X x₀ k ω‖ ^ 2) = fun _ ↦ (1 / 4 : ℝ) ^ k * ‖x₀‖ ^ 2 := by
    ext ω
    simp only [X, norm_smul, Real.norm_of_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) _),
      mul_pow, ← pow_mul]
    rw [show (1 / 2 : ℝ) ^ (k * 2) = (1 / 4 : ℝ) ^ k by
      rw [mul_comm, pow_mul]; norm_num]
  rw [hconst, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Sharpness witness on `EuclideanSpace ℝ (Fin 1)` and `Bool`: under a fair coin flip at
time `1` with `V x = ‖x‖`, `lam = 2`, and nontrivial `ψ x = max (‖x‖ - 1) 0 * max (2 - ‖x‖) 0`,
all hypotheses of `stochasticLyapunov_convergence_measure_ge` hold and the bound is attained
with exact equality `1 / 2 = 1 / 2`. -/
theorem exists_bool_fairCoin_lyapunov_sharp :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool))
      (V ψ : EuclideanSpace ℝ (Fin 1) → ℝ) (X : ℕ → Bool → EuclideanSpace ℝ (Fin 1)),
      IsProbabilityMeasure μ ∧
      Continuous V ∧ (∀ x, 0 ≤ V x) ∧ PaperLib.ODE.IsRadiallyUnbounded V ∧
      Continuous ψ ∧ (∀ x, V x < 2 → 0 ≤ ψ x) ∧ (∃ x, V x < 2 ∧ ψ x ≠ 0) ∧
      StronglyAdapted ℱ X ∧ (∀ k, Integrable (fun ω ↦ V (X k ω)) μ) ∧
      (∀ k, μ[fun ω ↦ V (X (k + 1) ω) | ℱ k] - (fun ω ↦ V (X k ω)) ≤ᵐ[μ]
        fun ω ↦ -ψ (X k ω)) ∧
      (∀ᵐ ω ∂μ, V (X 0 ω) < 2) ∧
      1 - (∫ ω, V (X 0 ω) ∂μ) / 2 =
        μ.real {ω | (∀ k, V (X k ω) < 2) ∧
          Tendsto (fun k ↦ Metric.infDist (X k ω) {x | V x < 2 ∧ ψ x = 0}) atTop (𝓝 0)} ∧
      1 - (∫ ω, V (X 0 ω) ∂μ) / 2 = 1 / 2 := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he_norm : ‖e‖ = 1 := by simp [e]
  let μ : Measure Bool := fairCoinMeasure
  let ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool) :=
    ⟨fun n ↦ if n = 0 then ⊥ else ⊤, fun i j hij ↦ by
      dsimp only
      split_ifs with hi hj hj
      · exact le_rfl
      · exact bot_le
      · exact absurd (Nat.le_zero.mp (hj ▸ hij)) hi
      · exact le_rfl,
    fun n ↦ by split_ifs <;> [exact bot_le; exact le_rfl]⟩
  let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖
  let ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ max (‖x‖ - 1) 0 * max (2 - ‖x‖) 0
  let X : ℕ → Bool → EuclideanSpace ℝ (Fin 1) := fun k ω ↦
    if k = 0 then e else if ω then (2 : ℝ) • e else 0
  have hV_cont : Continuous V := continuous_norm
  have hV_rad : PaperLib.ODE.IsRadiallyUnbounded V := fun R ↦
    ⟨max R 1, by positivity, fun x hx ↦ (le_max_left R 1).trans hx⟩
  have hψ_cont : Continuous ψ := by dsimp only [ψ]; fun_prop
  have hψ_witness : ∃ x, V x < 2 ∧ ψ x ≠ 0 := by
    refine ⟨(3 / 2 : ℝ) • e, ?_, ?_⟩
    · simp [V, norm_smul, he_norm]; norm_num
    · simp [ψ, norm_smul, he_norm]; norm_num
  have hX_adp : StronglyAdapted ℱ X := fun k ↦ by
    cases k with
    | zero =>
      have h0 : X 0 = fun _ ↦ e := funext fun _ ↦ rfl
      exact h0 ▸ stronglyMeasurable_const
    | succ m =>
      let _ : MeasurableSpace (EuclideanSpace ℝ (Fin 1)) := borel _
      have : BorelSpace (EuclideanSpace ℝ (Fin 1)) := ⟨rfl⟩
      change StronglyMeasurable[if m + 1 = 0 then ⊥ else ⊤] (X (m + 1))
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m))]
      exact (@Measurable.of_discrete Bool (EuclideanSpace ℝ (Fin 1)) ⊤ _ _ _).stronglyMeasurable
  have hdrift : ∀ k, μ[fun ω ↦ V (X (k + 1) ω) | ℱ k] - (fun ω ↦ V (X k ω)) ≤ᵐ[μ]
      fun ω ↦ -ψ (X k ω) := fun k ↦ by
    cases k with
    | zero =>
      have hF0 : ℱ 0 = ⊥ := rfl
      rw [hF0, condExp_bot]
      have hI1 : ∫ ω, V (X 1 ω) ∂μ = 1 := by
        dsimp only [μ]
        rw [integral_fairCoinMeasure]
        simp [V, X, norm_smul, he_norm]
      refine ae_of_all _ fun ω ↦ ?_
      simp only [Pi.sub_apply, hI1]
      simp [V, ψ, X, he_norm]
    | succ m =>
      have hFm : ℱ (m + 1) = ⊤ := rfl
      have hsm1 : StronglyMeasurable[(⊤ : MeasurableSpace Bool)]
          (fun ω ↦ V (X (m + 1 + 1) ω)) :=
        (@Measurable.of_discrete Bool ℝ ⊤ _ _ _).stronglyMeasurable
      rw [hFm, condExp_of_stronglyMeasurable le_rfl hsm1 Integrable.of_finite]
      refine ae_of_all _ fun ω ↦ ?_
      cases ω <;> simp [V, ψ, X, norm_smul, he_norm]
  have hI0 : ∫ ω, V (X 0 ω) ∂μ = 1 := by
    have hconst : (fun ω : Bool ↦ V (X 0 ω)) = fun _ ↦ 1 := funext fun _ ↦ by simp [V, X, he_norm]
    rw [hconst, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hset : {ω | (∀ k, V (X k ω) < 2) ∧
      Tendsto (fun k ↦ Metric.infDist (X k ω) {x | V x < 2 ∧ ψ x = 0}) atTop (𝓝 0)} = {false} := by
    ext ω
    cases ω
    · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true]
      refine ⟨fun k ↦ ?_, ?_⟩
      · cases k <;> simp [V, X, he_norm]
      · have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ {x | V x < 2 ∧ ψ x = 0} := by
          simp [V, ψ]
        refine tendsto_atTop_of_eventually_const (i₀ := 1) fun k hk ↦ ?_
        have hk0 : k ≠ 0 := by omega
        have hXk : X k false = 0 := by simp [X, hk0]
        rw [hXk]
        exact Metric.infDist_zero_of_mem h0_mem
    · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Bool.true_eq_false, iff_false, not_and]
      intro hall
      have h1 := hall 1
      simp [V, X, norm_smul, he_norm] at h1
  have hP_false : μ.real {false} = 1 / 2 := by
    rw [measureReal_def]
    simp [μ, fairCoinMeasure]
  refine ⟨μ, ℱ, V, ψ, X, instIsProbabilityMeasureFairCoin, hV_cont, fun _ ↦ norm_nonneg _,
    hV_rad, hψ_cont, fun _ _ ↦ by dsimp only [ψ]; positivity, hψ_witness, hX_adp,
    fun _ ↦ Integrable.of_finite, hdrift, ae_of_all _ fun _ ↦ by simp [V, X, he_norm], ?_,
    by rw [hI0]; norm_num⟩
  rw [hI0, hset, hP_false]
  norm_num

/-- Negative/non-tautology witness on `EuclideanSpace ℝ (Fin 1)` and `Bool`: for any
probability measure `μ` on `(Bool, ⊤)`, the expanding process `X x₀ k _ = (2 : ℝ) ^ k • x₀`
fails `IsDiscreteStochAsympStableInProb` (and hence `IsDiscreteStochGloballyASExpStable`). -/
theorem not_isDiscreteStochAsympStableInProb_two_pow
    {μ : Measure[⊤] Bool} [IsProbabilityMeasure μ] :
    ¬ IsDiscreteStochAsympStableInProb
      (fun (x₀ : EuclideanSpace ℝ (Fin 1)) k (_ : Bool) ↦ (2 : ℝ) ^ k • x₀) μ := by
  intro h
  obtain ⟨δ, hδ_pos, hbound⟩ := h.stableInProb 1 zero_lt_one (1 / 2) (by norm_num)
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he_norm : ‖e‖ = 1 := by simp [e]
  let x₀ : EuclideanSpace ℝ (Fin 1) := (min (δ / 2) (1 / 2)) • e
  have hx₀_pos : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ_pos) (by norm_num)
  have hx₀_norm : ‖x₀‖ = min (δ / 2) (1 / 2) := by
    rw [norm_smul, he_norm, mul_one, Real.norm_of_nonneg hx₀_pos.le]
  have hx₀_lt : ‖x₀‖ < δ := hx₀_norm.symm ▸ (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / ‖x₀‖) (by norm_num : (1 : ℝ) < 2)
  have hnorm_k : 1 ≤ ‖(2 : ℝ) ^ k • x₀‖ := by
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg zero_le_two k)]
    have hx₀_norm_pos : 0 < ‖x₀‖ := hx₀_norm.symm ▸ hx₀_pos
    exact ((div_lt_iff₀ hx₀_norm_pos).mp hk).le
  have huniv : {ω : Bool | ∃ j, (1 : ℝ) ≤ ‖(2 : ℝ) ^ j • x₀‖} = Set.univ := by
    ext ω
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨k, hnorm_k⟩⟩
  have hle := hbound x₀ hx₀_lt
  rw [huniv, probReal_univ] at hle
  norm_num at hle

end Witnesses

end ProbabilityTheory
