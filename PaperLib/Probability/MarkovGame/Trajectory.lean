module

public import PaperLib.Probability.MarkovGame.CirculationFlow
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Single-Controller Stochastic Game Trajectories, Strategies, and Strong Laws

This module defines strategies, Ionescu–Tulcea path laws, and infinite-horizon undiscounted
($\liminf$) payoffs for discrete-time single-controller stochastic games whose state space $J$
tracks Player 2's previous action with deterministic transitions $q(s, i, j) = \delta_j$:

1. **Pair product PMFs and strategy hierarchy**:
   `pairPMF` for independent simultaneous stage randomization, `BehavioralStrategy` for arbitrary
   history-dependent strategies, and embeddings `stationaryToBehavioral`, `staticToStationary`,
   and `staticToBehavioral`.
2. **Ionescu–Tulcea trajectory measures and undiscounted payoffs**:
   deterministic state recursion `singleControllerState`, stage transition kernel
   `singleControllerStepKernel`, trajectory law `singleControllerTrajMeasure`, undiscounted
   expected $\liminf$ payoff `singleControllerPayoff`, measurability/integrability/boundedness of
   pathwise $\liminf$ averages, and invariance under finite-prefix payoff modifications
   (`singleControllerPayoff_eq_of_eventually_eq`).
3. **Orthogonal-increment strong law and stationary chain marginals**:
   martingale-difference Cesàro averaging under stationary Player 1 or Player 2 policies
   (`ae_tendsto_zero_P1_stationary`, `ae_tendsto_zero_P2_stationary`), marginal identification
   `hasLaw_singleControllerState_markovChainLaw` with `TauCeti.Probability.markovChainLaw`, and
   best-response occupation averaging under static Player 2 policies
   (`ae_tendsto_upper_of_static_P2`).

## Main declarations

* `ProbabilityTheory.pairPMF`, `ProbabilityTheory.pairPMF_apply`,
  `ProbabilityTheory.BehavioralStrategy`, `ProbabilityTheory.stationaryToBehavioral`,
  `ProbabilityTheory.staticToStationary`, `ProbabilityTheory.staticToBehavioral`.
* `ProbabilityTheory.singleControllerState`, `ProbabilityTheory.singleControllerStepKernel`,
  `ProbabilityTheory.singleControllerTrajMeasure`,
  `ProbabilityTheory.singleControllerTrajMeasure_map_zero`,
  `ProbabilityTheory.singleControllerPayoff`,
  `ProbabilityTheory.singleControllerPayoff_eq_of_eventually_eq`.
* `ProbabilityTheory.hasLaw_singleControllerState_markovChainLaw`,
  `ProbabilityTheory.ae_tendsto_zero_P1_stationary`,
  `ProbabilityTheory.ae_tendsto_zero_P2_stationary`,
  `ProbabilityTheory.ae_tendsto_upper_of_static_P2`,
  `ProbabilityTheory.abs_singleControllerPayoff_le`.
* `ProbabilityTheory.exists_nontrivial_singleControllerPayoff_diff`.
-/

@[expose] public section

namespace ProbabilityTheory

/-! ### 1. Pair Product PMFs, Behavioral/Stationary/Static Strategies, and Trajectory Laws -/

section StrategiesAndTrajectory

open Filter Finset MeasureTheory Preorder TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

/-- Product probability mass function of independent `p : PMF α` and `q : PMF β`. -/
noncomputable def pairPMF {α β : Type*} (p : PMF α) (q : PMF β) : PMF (α × β) :=
  p.bind fun a ↦ q.map fun b ↦ (a, b)

/-- Unfolding formula for `ProbabilityTheory.pairPMF`. -/
lemma pairPMF_def {α β : Type*} (p : PMF α) (q : PMF β) :
    pairPMF p q = p.bind fun a ↦ q.map fun b ↦ (a, b) :=
  rfl

/-- Pointwise mass evaluation of `ProbabilityTheory.pairPMF`. -/
@[simp, grind =]
theorem pairPMF_apply {α β : Type*} (p : PMF α) (q : PMF β) (x : α × β) :
    pairPMF p q x = p x.1 * q x.2 := by
  classical
  rw [pairPMF_def, PMF.bind_apply]
  have hterm (a : α) :
      p a * (q.map fun b ↦ (a, b)) x = if a = x.1 then p x.1 * q x.2 else 0 := by
    by_cases ha : a = x.1
    · have hmap : (q.map fun b ↦ (a, b)) x = q x.2 := by
        rw [PMF.map_apply]
        trans ∑' b : β, if b = x.2 then q b else 0
        · exact tsum_congr fun b ↦ by
            by_cases hb : b = x.2
            · simp [Prod.ext_iff, ha.symm, hb]
            · simp [Prod.ext_iff, ha.symm, Ne.symm hb, hb]
        · exact tsum_ite_eq x.2 q
      rw [hmap, ha]; simp
    · have hmap : (q.map fun b ↦ (a, b)) x = 0 := by
        rw [PMF.map_apply]
        trans ∑' _ : β, (0 : ℝ≥0∞)
        · exact tsum_congr fun b ↦ by simp [Prod.ext_iff, Ne.symm ha]
        · exact tsum_zero
      rw [hmap, mul_zero]; simp [ha]
  rw [tsum_congr hterm, tsum_ite_eq]

/-- First marginal of `pairPMF p q` is `p`. -/
@[simp]
theorem pairPMF_map_fst {α β : Type*} (p : PMF α) (q : PMF β) :
    (pairPMF p q).map Prod.fst = p := by
  simp only [pairPMF, PMF.map_bind, PMF.map_comp]
  have hconst (a : α) : q.map (Prod.fst ∘ Prod.mk a) = PMF.pure a := by
    change q.map (Function.const β a) = PMF.pure a
    exact PMF.map_const q a
  simp_rw [hconst, PMF.bind_pure]

/-- Second marginal of `pairPMF p q` is `q`. -/
@[simp]
theorem pairPMF_map_snd {α β : Type*} (p : PMF α) (q : PMF β) :
    (pairPMF p q).map Prod.snd = q := by
  simp only [pairPMF, PMF.map_bind, PMF.map_comp]
  have hid (a : α) : q.map (Prod.snd ∘ Prod.mk a) = q := by
    change q.map id = q
    exact PMF.map_id q
  simp_rw [hid, PMF.bind_const]

/-- A history-dependent behavioral strategy choosing mixed actions in `PMF α` at each stage
`t : ℕ` given the initial state `s₀ : J` and the past action pairs `Fin t → I × J`. -/
abbrev BehavioralStrategy (I J α : Type*) : Type _ :=
  (t : ℕ) → J → (Fin t → I × J) → PMF α

/-- Embed a stationary strategy `x : J → PMF α` into `BehavioralStrategy I J α`, depending at stage
`0` on `s₀` and at stage `k + 1` only on Player 2's previous action `(h (Fin.last k)).2`. -/
def stationaryToBehavioral {I J α : Type*} (x : J → PMF α) : BehavioralStrategy I J α
  | 0, s₀, _ => x s₀
  | k + 1, _, h => x (h (Fin.last k)).2

/-- Embed a static strategy `p : PMF α` into stationary strategies `J → PMF α`. -/
def staticToStationary {J α : Type*} (p : PMF α) : J → PMF α :=
  fun _ ↦ p

/-- Embed a static strategy `p : PMF α` into `BehavioralStrategy I J α`. -/
def staticToBehavioral {I J α : Type*} (p : PMF α) : BehavioralStrategy I J α :=
  stationaryToBehavioral (staticToStationary p)

/-- Evaluation of `stationaryToBehavioral` at stage `0`. -/
@[simp, grind =]
lemma stationaryToBehavioral_zero {I J α : Type*} (x : J → PMF α) (s₀ : J)
    (h : Fin 0 → I × J) : stationaryToBehavioral x 0 s₀ h = x s₀ := rfl

/-- Evaluation of `stationaryToBehavioral` at stage `k + 1`. -/
@[simp, grind =]
lemma stationaryToBehavioral_succ {I J α : Type*} (x : J → PMF α) (k : ℕ) (s₀ : J)
    (h : Fin (k + 1) → I × J) :
    stationaryToBehavioral x (k + 1) s₀ h = x (h (Fin.last k)).2 := rfl

/-- Evaluation of `staticToStationary`. -/
@[simp, grind =]
lemma staticToStationary_apply {J α : Type*} (p : PMF α) (s : J) :
    staticToStationary p s = p := rfl

/-- Evaluation of `staticToBehavioral`. -/
@[simp, grind =]
lemma staticToBehavioral_apply {I J α : Type*} (p : PMF α) (t : ℕ) (s₀ : J)
    (h : Fin t → I × J) : staticToBehavioral p t s₀ h = p := by
  cases t <;> rfl

/-- State trajectory of a single-controller game started at `s₀ : J` whose state tracks Player 2's
previous action: state at stage `0` is `s₀`, and state at stage `t + 1` is `(ω t).2`. -/
def singleControllerState {I J : Type*} (s₀ : J) (ω : ℕ → I × J) : ℕ → J
  | 0 => s₀
  | t + 1 => (ω t).2

/-- State at stage `0` is the initial state `s₀`. -/
@[simp, grind =]
lemma singleControllerState_zero {I J : Type*} (s₀ : J) (ω : ℕ → I × J) :
    singleControllerState s₀ ω 0 = s₀ := rfl

/-- State at stage `t + 1` is `(ω t).2`. -/
@[simp, grind =]
lemma singleControllerState_succ {I J : Type*} (s₀ : J) (ω : ℕ → I × J) (t : ℕ) :
    singleControllerState s₀ ω (t + 1) = (ω t).2 := rfl

/-- Stage-`n` transition kernel of a single-controller behavioral strategy pair `(σ, τ)` started
from `s₀ : J`, taking the prefix trajectory up to stage `n` to the joint action distribution at
stage `n + 1`. -/
noncomputable def singleControllerStepKernel {I J : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace I] [DiscreteMeasurableSpace I]
    [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (s₀ : J) (σ : BehavioralStrategy I J I) (τ : BehavioralStrategy I J J) (n : ℕ) :
    Kernel (Π _ : Iic n, I × J) (I × J) :=
  Kernel.ofPMF fun u ↦ pairPMF
    (σ (n + 1) s₀ (fun k : Fin (n + 1) ↦ u ⟨k.1, mem_Iic.mpr (Nat.lt_succ_iff.mp k.2)⟩))
    (τ (n + 1) s₀ (fun k : Fin (n + 1) ↦ u ⟨k.1, mem_Iic.mpr (Nat.lt_succ_iff.mp k.2)⟩))

/-- Unfolding formula for `ProbabilityTheory.singleControllerStepKernel`. -/
lemma singleControllerStepKernel_def {I J : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace I] [DiscreteMeasurableSpace I]
    [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (s₀ : J) (σ : BehavioralStrategy I J I) (τ : BehavioralStrategy I J J) (n : ℕ) :
    singleControllerStepKernel s₀ σ τ n =
      Kernel.ofPMF fun u ↦ pairPMF
        (σ (n + 1) s₀ (fun k : Fin (n + 1) ↦ u ⟨k.1, mem_Iic.mpr (Nat.lt_succ_iff.mp k.2)⟩))
        (τ (n + 1) s₀ (fun k : Fin (n + 1) ↦ u ⟨k.1, mem_Iic.mpr (Nat.lt_succ_iff.mp k.2)⟩)) :=
  rfl

/-- Every transition kernel `singleControllerStepKernel s₀ σ τ n` is a Markov kernel. -/
instance instIsMarkovKernelSingleControllerStepKernel {I J : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace I] [DiscreteMeasurableSpace I]
    [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (s₀ : J) (σ : BehavioralStrategy I J I) (τ : BehavioralStrategy I J J) (n : ℕ) :
    IsMarkovKernel (singleControllerStepKernel s₀ σ τ n) := by
  dsimp only [singleControllerStepKernel]; infer_instance

/-- Ionescu–Tulcea path measure on `ℕ → I × J` induced by initial state `s₀ : J` and behavioral
strategies `σ, τ`. -/
noncomputable def singleControllerTrajMeasure {I J : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace I] [DiscreteMeasurableSpace I]
    [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (s₀ : J) (σ : BehavioralStrategy I J I) (τ : BehavioralStrategy I J J) :
    Measure (ℕ → I × J) :=
  Kernel.trajMeasure (X := fun _ ↦ I × J)
    (pairPMF (σ 0 s₀ Fin.elim0) (τ 0 s₀ Fin.elim0)).toMeasure
    (singleControllerStepKernel s₀ σ τ)

/-- Unfolding formula for `ProbabilityTheory.singleControllerTrajMeasure`. -/
lemma singleControllerTrajMeasure_def {I J : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace I] [DiscreteMeasurableSpace I]
    [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (s₀ : J) (σ : BehavioralStrategy I J I) (τ : BehavioralStrategy I J J) :
    singleControllerTrajMeasure s₀ σ τ =
      Kernel.trajMeasure (X := fun _ ↦ I × J)
        (pairPMF (σ 0 s₀ Fin.elim0) (τ 0 s₀ Fin.elim0)).toMeasure
        (singleControllerStepKernel s₀ σ τ) :=
  rfl

/-- `singleControllerTrajMeasure s₀ σ τ` is a probability measure on `ℕ → I × J`. -/
instance instIsProbabilityMeasureSingleControllerTrajMeasure {I J : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace I] [DiscreteMeasurableSpace I]
    [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (s₀ : J) (σ : BehavioralStrategy I J I) (τ : BehavioralStrategy I J J) :
    IsProbabilityMeasure (singleControllerTrajMeasure s₀ σ τ) := by
  dsimp only [singleControllerTrajMeasure]; infer_instance

/-- Stage-`0` marginal of `singleControllerTrajMeasure s₀ σ τ` equals the product distribution
of the stage-`0` mixed actions `(σ 0 s₀ Fin.elim0, τ 0 s₀ Fin.elim0)`. -/
@[simp]
theorem singleControllerTrajMeasure_map_zero {I J : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace I] [DiscreteMeasurableSpace I]
    [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (s₀ : J) (σ : BehavioralStrategy I J I) (τ : BehavioralStrategy I J J) :
    (singleControllerTrajMeasure s₀ σ τ).map (fun ω : ℕ → I × J ↦ ω 0) =
      (pairPMF (σ 0 s₀ Fin.elim0) (τ 0 s₀ Fin.elim0)).toMeasure := by
  have hcomp : (fun ω : ℕ → I × J ↦ ω 0) =
      (fun u : (Π _ : Iic (0 : ℕ), I × J) ↦ u ⟨0, mem_Iic.mpr le_rfl⟩) ∘ frestrictLe 0 := rfl
  have hm0 : Measurable (fun u : (Π _ : Iic (0 : ℕ), I × J) ↦
      u ⟨0, mem_Iic.mpr le_rfl⟩) := measurable_pi_apply _
  rw [hcomp, ← Measure.map_map hm0 (measurable_frestrictLe 0)]
  have hfre : (singleControllerTrajMeasure s₀ σ τ).map (frestrictLe 0) =
      (pairPMF (σ 0 s₀ Fin.elim0) (τ 0 s₀ Fin.elim0)).toMeasure.map
        (MeasurableEquiv.piUnique fun _ : Iic (0 : ℕ) ↦ I × J).symm := by
    simp only [singleControllerTrajMeasure, Kernel.trajMeasure,
      Measure.map_comp _ _ (measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
      Kernel.partialTraj_self, Measure.id_comp]
  rw [hfre, Measure.map_map hm0 (MeasurableEquiv.measurable _)]
  have hid : ((fun u : (Π _ : Iic (0 : ℕ), I × J) ↦ u ⟨0, mem_Iic.mpr le_rfl⟩) ∘
      (MeasurableEquiv.piUnique fun _ : Iic (0 : ℕ) ↦ I × J).symm) = id := by
    funext a; simp [MeasurableEquiv.piUnique, Equiv.piUnique, uniqueElim_const]
  rw [hid, Measure.map_id]

/-- Expected infinite-horizon undiscounted ($\liminf$) payoff
$\gamma(s_0, \sigma, \tau) = \mathbb{E}_{s_0, \sigma, \tau}[\liminf_{T \to \infty} \frac{1}{T}
\sum_{t=0}^{T-1} r(s_t, i_t, j_t)]$. -/
noncomputable def singleControllerPayoff {I J : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace I] [DiscreteMeasurableSpace I]
    [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (r : J → I → J → ℝ) (s₀ : J) (σ : BehavioralStrategy I J I) (τ : BehavioralStrategy I J J) :
    ℝ :=
  ∫ ω, Filter.liminf (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      r (singleControllerState s₀ ω t) (ω t).1 (ω t).2)
    Filter.atTop ∂singleControllerTrajMeasure s₀ σ τ

/-- Unfolding formula for `ProbabilityTheory.singleControllerPayoff`. -/
lemma singleControllerPayoff_def {I J : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace I] [DiscreteMeasurableSpace I]
    [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (r : J → I → J → ℝ) (s₀ : J) (σ : BehavioralStrategy I J I) (τ : BehavioralStrategy I J J) :
    singleControllerPayoff r s₀ σ τ =
      ∫ ω, Filter.liminf (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          r (singleControllerState s₀ ω t) (ω t).1 (ω t).2)
        Filter.atTop ∂singleControllerTrajMeasure s₀ σ τ :=
  rfl

/-- Shared norm bound on weighted averages under a finite probability distribution. -/
theorem abs_sum_isProbDist_mul_le {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : IsProbDist p)
    {f : ι → ℝ} {B : ℝ} (hf : ∀ i, |f i| ≤ B) : |∑ i, p i * f i| ≤ B := by
  calc |∑ i, p i * f i|
      ≤ ∑ i, |p i * f i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, p i * |f i| :=
        Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_nonneg (hp.nonneg i)]
    _ ≤ ∑ i, p i * B := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hf i) (hp.nonneg i)
    _ = B := by rw [← Finset.sum_mul, hp.sum_eq_one, one_mul]

/-- Uniform bound on Cesàro averages of a bounded sequence. -/
theorem abs_cesaro_le_of_bound {u : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hbu : ∀ t, |u t| ≤ B) (T : ℕ) :
    |(T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, u t| ≤ B := by
  by_cases hT : T = 0
  · simp [hT, hB]
  · have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hTpos.le)]
    calc (T : ℝ)⁻¹ * |∑ t ∈ Finset.range T, u t|
        ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, |u t| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hTpos.le)
      _ ≤ (T : ℝ)⁻¹ * ((T : ℝ) * B) := by
          gcongr
          exact (Finset.sum_le_sum fun t _ ↦ hbu t).trans_eq (by simp [nsmul_eq_mul])
      _ = B := by field_simp [hTpos.ne']

/-- Uniform bound on the `liminf` of Cesàro averages of a bounded sequence. -/
theorem abs_liminf_cesaro_le_of_bound {u : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hbu : ∀ t, |u t| ≤ B) :
    |Filter.liminf (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, u t) Filter.atTop| ≤ B := by
  have hbd : ∀ T : ℕ, |(T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, u t| ≤ B := abs_cesaro_le_of_bound hB hbu
  have hlow : IsBoundedUnder (· ≥ ·) atTop (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, u t) :=
    isBoundedUnder_of ⟨-B, fun T ↦ neg_le_of_abs_le (hbd T)⟩
  have hup : IsBoundedUnder (· ≤ ·) atTop (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, u t) :=
    isBoundedUnder_of ⟨B, fun T ↦ (le_abs_self _).trans (hbd T)⟩
  rw [abs_le]
  exact ⟨le_liminf_of_le hup.isCoboundedUnder_ge
      (Eventually.of_forall fun T ↦ neg_le_of_abs_le (hbd T)),
    liminf_le_of_frequently_le
      ((Eventually.of_forall fun T ↦ (le_abs_self _).trans (hbd T)).frequently) hlow⟩

/-- Shared measurability and integrability of the pathwise $\liminf$ payoff under any
`singleControllerTrajMeasure`. -/
theorem integrable_singleControllerLimInf {I J : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace I] [DiscreteMeasurableSpace I]
    [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (r : J → I → J → ℝ) (s₀ : J) (σ : BehavioralStrategy I J I) (τ : BehavioralStrategy I J J)
    {B : ℝ} (hB : 0 ≤ B) (hbr : ∀ k i j, |r k i j| ≤ B) :
    Integrable (fun ω ↦ Filter.liminf (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      r (singleControllerState s₀ ω t) (ω t).1 (ω t).2) Filter.atTop)
      (singleControllerTrajMeasure s₀ σ τ) := by
  have hm : Measurable (fun ω : ℕ → I × J ↦ Filter.liminf (fun T : ℕ ↦
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, r (singleControllerState s₀ ω t) (ω t).1 (ω t).2) atTop) :=
    Measurable.liminf fun T ↦ measurable_const.mul (Finset.measurable_sum _ fun t _ ↦ by
      cases t with
      | zero =>
        change Measurable ((fun z : I × J ↦ r s₀ z.1 z.2) ∘ fun ω : ℕ → I × J ↦ ω 0)
        exact (measurable_of_countable _).comp (measurable_pi_apply 0)
      | succ k =>
        change Measurable ((fun p : (I × J) × (I × J) ↦ r p.1.2 p.2.1 p.2.2) ∘
          fun ω : ℕ → I × J ↦ (ω k, ω (k + 1)))
        exact (measurable_of_countable _).comp
          ((measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1))))
  refine Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ fun ω ↦ ?_)
  simpa only [Real.norm_eq_abs] using abs_liminf_cesaro_le_of_bound hB
    (fun t ↦ hbr (singleControllerState s₀ ω t) (ω t).1 (ω t).2)

/-- Absolute bound on `singleControllerPayoff r s₀ σ τ`. -/
theorem abs_singleControllerPayoff_le {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J]
    [MeasurableSpace I] [DiscreteMeasurableSpace I]
    [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (r : J → I → J → ℝ) (s₀ : J) (σ : BehavioralStrategy I J I) (τ : BehavioralStrategy I J J) :
    |singleControllerPayoff r s₀ σ τ| ≤
      Finset.univ.sup' Finset.univ_nonempty (fun p : J × I × J ↦ |r p.1 p.2.1 p.2.2|) := by
  let B : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p : J × I × J ↦ |r p.1 p.2.1 p.2.2|)
  have hb_r (k : J) (i : I) (j : J) : |r k i j| ≤ B :=
    Finset.le_sup' (fun p : J × I × J ↦ |r p.1 p.2.1 p.2.2|) (Finset.mem_univ (k, i, j))
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb_r s₀ (Classical.arbitrary I) s₀)
  calc |singleControllerPayoff r s₀ σ τ|
      ≤ ∫ ω, |Filter.liminf (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          r (singleControllerState s₀ ω t) (ω t).1 (ω t).2) atTop|
          ∂singleControllerTrajMeasure s₀ σ τ := abs_integral_le_integral_abs
    _ ≤ ∫ _ : ℕ → I × J, B ∂singleControllerTrajMeasure s₀ σ τ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const B)
          (ae_of_all _ fun ω ↦ abs_liminf_cesaro_le_of_bound hB (fun t ↦ hb_r _ _ _))
    _ = B := by simp

/-- Two bounded sequences agreeing from time `N` onward have Cesàro difference tending to `0`. -/
theorem tendsto_cesaro_sub_zero_of_bounded_diff {u v : ℕ → ℝ} {N : ℕ} {B : ℝ}
    (huv : ∀ t ≥ N, u t = v t) (hbu : ∀ t, |u t| ≤ B) (hbv : ∀ t, |v t| ≤ B) :
    Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, u t -
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, v t) atTop (𝓝 0) := by
  have hB : 0 ≤ B := (abs_nonneg (u 0)).trans (hbu 0)
  have hbound (T : ℕ) (hT : 0 < T) :
      |(T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, u t - (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, v t| ≤
        ((N : ℝ) * (2 * B)) / T := by
    have hdiff : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, u t - (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, v t =
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (u t - v t) := by
      rw [← mul_sub, Finset.sum_sub_distrib]
    rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))]
    have hsplit : ∑ t ∈ Finset.range T, |u t - v t| ≤ (N : ℝ) * (2 * B) := by
      calc ∑ t ∈ Finset.range T, |u t - v t|
          = ∑ t ∈ (Finset.range T).filter (· < N), |u t - v t| +
              ∑ t ∈ (Finset.range T).filter (fun t ↦ ¬ t < N), |u t - v t| := by
            rw [Finset.sum_filter_add_sum_filter_not]
        _ ≤ ∑ t ∈ (Finset.range T).filter (· < N), (2 * B) + 0 := by
            refine add_le_add (Finset.sum_le_sum fun t _ ↦
              (abs_sub _ _).trans (by linarith [hbu t, hbv t])) ?_
            exact (Finset.sum_eq_zero fun t ht ↦ by
              have hge : N ≤ t := not_lt.mp (Finset.mem_filter.mp ht).2
              simp [huv t hge]).le
        _ ≤ (N : ℝ) * (2 * B) := by
            rw [add_zero, Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hsub : (Finset.range T).filter (· < N) ⊆ Finset.range N := fun t ht ↦
              Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
            exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range N)
    calc (T : ℝ)⁻¹ * |∑ t ∈ Finset.range T, (u t - v t)|
        ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, |u t - v t| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
            (inv_nonneg.mpr (Nat.cast_nonneg T))
      _ ≤ (T : ℝ)⁻¹ * ((N : ℝ) * (2 * B)) :=
          mul_le_mul_of_nonneg_left hsplit (inv_nonneg.mpr (Nat.cast_nonneg T))
      _ = ((N : ℝ) * (2 * B)) / T := by ring
  refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat ((N : ℝ) * (2 * B)))
  refine eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using hbound T hT

private lemma liminf_cesaro_eq_of_eventually_eq {u v : ℕ → ℝ} {N : ℕ} {B : ℝ}
    (huv : ∀ t ≥ N, u t = v t) (hbu : ∀ t, |u t| ≤ B) (hbv : ∀ t, |v t| ≤ B) :
    Filter.liminf (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, u t) atTop =
      Filter.liminf (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, v t) atTop := by
  have hB : 0 ≤ B := (abs_nonneg (u 0)).trans (hbu 0)
  let U : ℕ → ℝ := fun T ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, u t
  let V : ℕ → ℝ := fun T ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, v t
  have hbd_U : ∀ T, |U T| ≤ B := abs_cesaro_le_of_bound hB hbu
  have hbd_V : ∀ T, |V T| ≤ B := abs_cesaro_le_of_bound hB hbv
  have hle_UV (x y : ℕ → ℝ) (hbd_x : ∀ T, |x T| ≤ B) (hbd_y : ∀ T, |y T| ≤ B)
      (hd : Tendsto (x - y) atTop (𝓝 0)) : Filter.liminf x atTop ≤ Filter.liminf y atTop := by
    have hlow_y : IsBoundedUnder (· ≥ ·) atTop y :=
      isBoundedUnder_of ⟨-B, fun T ↦ neg_le_of_abs_le (hbd_y T)⟩
    have hup_y : IsBoundedUnder (· ≤ ·) atTop y :=
      isBoundedUnder_of ⟨B, fun T ↦ (le_abs_self (y T)).trans (hbd_y T)⟩
    have h1 := liminf_add_le (f := atTop) (u := x - y) (v := y)
      (isBoundedUnder_of ⟨-(2 * B), fun T ↦ by
        dsimp only [Pi.sub_apply]
        linarith [neg_le_of_abs_le (hbd_x T), (le_abs_self (y T)).trans (hbd_y T)]⟩)
      (isBoundedUnder_of ⟨2 * B, fun T ↦ by
        dsimp only [Pi.sub_apply]
        linarith [(le_abs_self (x T)).trans (hbd_x T), neg_le_of_abs_le (hbd_y T)]⟩)
      hlow_y hup_y.isCoboundedUnder_ge
    rw [sub_add_cancel x y, hd.limsup_eq, zero_add] at h1
    exact h1
  exact le_antisymm
    (hle_UV U V hbd_U hbd_V (tendsto_cesaro_sub_zero_of_bounded_diff huv hbu hbv))
    (hle_UV V U hbd_V hbd_U (tendsto_cesaro_sub_zero_of_bounded_diff
      (fun t ht ↦ (huv t ht).symm) hbv hbu))

/-- Modifying the stage payoff on finitely many initial stages does not change the expected
undiscounted $\liminf$ payoff (for instance, omitting switching costs at stage `0`). -/
theorem singleControllerPayoff_eq_of_eventually_eq {I J : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace I] [DiscreteMeasurableSpace I]
    [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (r : J → I → J → ℝ) (u : (ℕ → I × J) → ℕ → ℝ) (s₀ : J)
    (σ : BehavioralStrategy I J I) (τ : BehavioralStrategy I J J)
    {N : ℕ} {B : ℝ} (hbu : ∀ ω t, |u ω t| ≤ B) (hbr : ∀ k i j, |r k i j| ≤ B)
    (heventually : ∀ ω, ∀ t ≥ N, u ω t = r (singleControllerState s₀ ω t) (ω t).1 (ω t).2) :
    (∫ ω, Filter.liminf (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, u ω t)
      Filter.atTop ∂singleControllerTrajMeasure s₀ σ τ) =
      singleControllerPayoff r s₀ σ τ := by
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  exact liminf_cesaro_eq_of_eventually_eq (heventually ω) (hbu ω)
    (fun t ↦ hbr (singleControllerState s₀ ω t) (ω t).1 (ω t).2)

end StrategiesAndTrajectory

/-! ### 2. Orthogonal-Increment Strong Law, Stationary Chain Marginal, and Static Averaging -/

section OrthogonalAndMarginals

open Filter Finset MeasureTheory Preorder TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

private lemma ae_tendsto_zero_of_orthogonal_bounded {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {D : ℕ → Ω → ℝ}
    (hm : ∀ t, Measurable (D t)) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ t ω, |D t ω| ≤ C)
    (horth : ∀ u t, u < t → ∫ ω, D u ω * D t ω ∂μ = 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, D t ω) atTop (𝓝 0) := by
  let S (n : ℕ) (ω : Ω) : ℝ := ∑ t ∈ Finset.range n, D t ω
  have hS_meas (n : ℕ) : Measurable (S n) := Finset.measurable_sum _ fun t _ ↦ hm t
  have hS_sq_int (n : ℕ) : Integrable (fun ω ↦ (S n ω) ^ 2) μ :=
    Integrable.of_bound ((hS_meas n).pow_const 2).aestronglyMeasurable (((n : ℝ) * C) ^ 2)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow, sq_le_sq, abs_abs,
          abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hC)]
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun t _ ↦ hb t ω).trans_eq (by simp [nsmul_eq_mul])))
  have hl2 (n : ℕ) : ∫ ω, (S n ω) ^ 2 ∂μ ≤ (n : ℝ) * C ^ 2 := by
    induction n with
    | zero => simp [S]
    | succ n ih =>
      have hcross_int : Integrable (fun ω ↦ 2 * (S n ω * D n ω)) μ :=
        (Integrable.of_bound ((hS_meas n).mul (hm n)).aestronglyMeasurable ((n : ℝ) * C * C)
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs]
            change |S n ω * D n ω| ≤ _
            rw [abs_mul]
            refine mul_le_mul ((Finset.abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum fun t _ ↦ hb t ω).trans_eq (by simp [nsmul_eq_mul])))
              (hb n ω) (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg n) hC))).const_mul 2
      have hD_sq_int : Integrable (fun ω ↦ (D n ω) ^ 2) μ :=
        Integrable.of_bound ((hm n).pow_const 2).aestronglyMeasurable (C ^ 2)
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_pow, sq_le_sq, abs_abs, abs_of_nonneg hC]; exact hb n ω)
      have hcross_eq : ∫ ω, 2 * (S n ω * D n ω) ∂μ = 0 := by
        rw [integral_const_mul]
        have hsum_eq : (fun ω ↦ S n ω * D n ω) = fun ω ↦ ∑ u ∈ Finset.range n, (D u ω * D n ω) := by
          ext ω; simp [S, Finset.sum_mul]
        rw [hsum_eq, integral_finsetSum]
        · simp [Finset.sum_eq_zero fun u hu ↦ horth u n (Finset.mem_range.mp hu)]
        · intro u _
          exact Integrable.of_bound ((hm u).mul (hm n)).aestronglyMeasurable (C * C)
            (ae_of_all _ fun ω ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (hb u ω) (hb n ω) (abs_nonneg _) hC)
      have hD_sq_le : ∫ ω, (D n ω) ^ 2 ∂μ ≤ C ^ 2 := by
        refine (integral_mono_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg _)
          (integrable_const (C ^ 2)) (ae_of_all _ fun ω ↦ ?_)).trans_eq (by simp)
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb n ω) 2
      have hadd_eq : ∫ ω, (S (n + 1) ω) ^ 2 ∂μ =
          ∫ ω, ((S n ω ^ 2 + 2 * (S n ω * D n ω)) + D n ω ^ 2) ∂μ := by
        congr 1 with ω; simp only [S, Finset.sum_range_succ]; ring
      have hadd1 : ∫ ω, ((S n ω ^ 2 + 2 * (S n ω * D n ω)) + D n ω ^ 2) ∂μ =
          (∫ ω, (S n ω ^ 2 + 2 * (S n ω * D n ω)) ∂μ) + ∫ ω, D n ω ^ 2 ∂μ :=
        integral_add ((hS_sq_int n).add hcross_int) hD_sq_int
      have hadd2 : ∫ ω, (S n ω ^ 2 + 2 * (S n ω * D n ω)) ∂μ =
          (∫ ω, S n ω ^ 2 ∂μ) + ∫ ω, 2 * (S n ω * D n ω) ∂μ :=
        integral_add (hS_sq_int n) hcross_int
      rw [hadd_eq, hadd1, hadd2, hcross_eq, add_zero]
      push_cast; linarith
  have hsubseq (m : ℕ) : ∀ᵐ ω ∂μ, ∀ᶠ k : ℕ in atTop,
      |(((k + 1) ^ 2 : ℕ) : ℝ)⁻¹ * S ((k + 1) ^ 2) ω| < 1 / ((m : ℝ) + 1) := by
    let ε : ℝ := 1 / ((m : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let E (k : ℕ) : Set Ω := {ω | ε ≤ |(((k + 1) ^ 2 : ℕ) : ℝ)⁻¹ * S ((k + 1) ^ 2) ω|}
    have hE_meas (k : ℕ) : MeasurableSet (E k) :=
      measurableSet_le measurable_const (continuous_abs.measurable.comp
        (measurable_const.mul (hS_meas ((k + 1) ^ 2))))
    have hE_le (k : ℕ) : μ (E k) ≤ ENNReal.ofReal (C ^ 2 / (ε ^ 2 * ((k : ℝ) + 1) ^ 2)) := by
      let T : ℕ := (k + 1) ^ 2
      have hTpos : (0 : ℝ) < T := by positivity
      have hmul : (ε ^ 2 * (T : ℝ) ^ 2) * μ.real (E k) ≤ ∫ ω, (S T ω) ^ 2 ∂μ := by
        have h1 : ∀ ω ∈ E k, ε ^ 2 * (T : ℝ) ^ 2 ≤ (S T ω) ^ 2 := fun ω hω ↦ by
          dsimp only [E, Set.mem_ofPred_eq] at hω
          have habs : ε * (T : ℝ) ≤ |S T ω| := by
            rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hTpos.le), mul_comm] at hω
            exact (le_mul_inv_iff₀ hTpos).mp hω
          simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ (by positivity) habs 2
        calc (ε ^ 2 * (T : ℝ) ^ 2) * μ.real (E k)
            = ∫ _ in E k, (ε ^ 2 * (T : ℝ) ^ 2) ∂μ := by
                rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ ω in E k, (S T ω) ^ 2 ∂μ :=
                setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ (E k)))
                  (hS_sq_int T).integrableOn (hE_meas k) h1
          _ ≤ ∫ ω, (S T ω) ^ 2 ∂μ :=
                setIntegral_le_integral (hS_sq_int T) (ae_of_all _ fun _ ↦ sq_nonneg _)
      have hreal : μ.real (E k) ≤ C ^ 2 / (ε ^ 2 * ((k : ℝ) + 1) ^ 2) := by
        have hT_eq : (T : ℝ) = ((k : ℝ) + 1) ^ 2 := by push_cast [T]; ring
        have hbound : (ε ^ 2 * (T : ℝ) ^ 2) * μ.real (E k) ≤ (T : ℝ) * C ^ 2 :=
          hmul.trans (hl2 T)
        rw [le_div_iff₀ (by positivity)]
        have hmul2 : μ.real (E k) * (ε ^ 2 * ((k : ℝ) + 1) ^ 2) * ((k : ℝ) + 1) ^ 2 ≤
            C ^ 2 * ((k : ℝ) + 1) ^ 2 := by
          calc μ.real (E k) * (ε ^ 2 * ((k : ℝ) + 1) ^ 2) * ((k : ℝ) + 1) ^ 2
              = (ε ^ 2 * (T : ℝ) ^ 2) * μ.real (E k) := by rw [hT_eq]; ring
            _ ≤ (T : ℝ) * C ^ 2 := hbound
            _ = C ^ 2 * ((k : ℝ) + 1) ^ 2 := by rw [hT_eq]; ring
        exact le_of_mul_le_mul_right hmul2 (by positivity)
      calc μ (E k) = ENNReal.ofReal (μ.real (E k)) := (ofReal_measureReal).symm
        _ ≤ ENNReal.ofReal (C ^ 2 / (ε ^ 2 * ((k : ℝ) + 1) ^ 2)) := ENNReal.ofReal_le_ofReal hreal
    have hsum : ∑' k : ℕ, μ (E k) ≠ ⊤ := by
      have hpow : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-2 : ℝ)) := by
        have h := Real.summable_one_div_nat_pow.mpr one_lt_two
        rw [← summable_nat_add_iff 1] at h
        refine h.congr fun k ↦ ?_
        push_cast; simp [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
      have hsumm : Summable (fun k : ℕ ↦ C ^ 2 / (ε ^ 2 * ((k : ℝ) + 1) ^ 2)) := by
        have hpow2 : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) := by
          refine hpow.congr fun k ↦ ?_
          rw [one_div, Real.rpow_neg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1), Real.rpow_two]
        refine (hpow2.mul_left (C ^ 2 / ε ^ 2)).congr fun k ↦ ?_
        field_simp
      have hlt : ∑' k : ℕ, μ (E k) < ⊤ :=
        lt_of_le_of_lt (tsum_le_tsum hE_le) hsumm.tsum_ofReal_lt_top
      exact hlt.ne
    filter_upwards [ae_eventually_notMem hsum] with ω hω
    refine hω.mono fun k hk ↦ ?_
    simpa only [E, Set.mem_ofPred_eq, not_le] using hk
  rw [← ae_all_iff] at hsubseq
  filter_upwards [hsubseq] with ω hω
  have hsq : Tendsto (fun k : ℕ ↦ (((k + 1) ^ 2 : ℕ) : ℝ)⁻¹ * S ((k + 1) ^ 2) ω) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨m, hm_lt⟩ := exists_nat_one_div_lt hδ
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hω m)
    refine ⟨N, fun k hk ↦ ?_⟩
    simpa only [Real.dist_eq, sub_zero] using (hN k hk).trans hm_lt
  have hbound_T (T : ℕ) (hT : 1 ≤ T) :
      |(T : ℝ)⁻¹ * S T ω| ≤
        |(((Nat.sqrt T) ^ 2 : ℕ) : ℝ)⁻¹ * S ((Nat.sqrt T) ^ 2) ω| +
          2 * C / (Nat.sqrt T : ℝ) := by
    let k := Nat.sqrt T
    have hk1 : 1 ≤ k := Nat.sqrt_pos.mpr hT
    have hk_le : k ^ 2 ≤ T := Nat.sqrt_le' T
    have hT_lt : T < (k + 1) ^ 2 := Nat.lt_succ_sqrt' T
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hsplit : S T ω = S (k ^ 2) ω + ∑ t ∈ Finset.Ico (k ^ 2) T, D t ω := by
      simp only [S, ← Finset.sum_range_add_sum_Ico _ hk_le]
    have htail_abs : |∑ t ∈ Finset.Ico (k ^ 2) T, D t ω| ≤ 2 * (k : ℝ) * C := by
      have hsq_exp : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
      have hcard : T - k ^ 2 ≤ 2 * k := by omega
      calc |∑ t ∈ Finset.Ico (k ^ 2) T, D t ω|
          ≤ ∑ t ∈ Finset.Ico (k ^ 2) T, |D t ω| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t ∈ Finset.Ico (k ^ 2) T, C := Finset.sum_le_sum fun t _ ↦ hb t ω
        _ = ((T - k ^ 2 : ℕ) : ℝ) * C := by simp [Nat.card_Ico, nsmul_eq_mul]
        _ ≤ (2 * (k : ℝ)) * C := by gcongr; exact_mod_cast hcard
    have hfrac1 : ((k ^ 2 : ℕ) : ℝ) / (T : ℝ) ≤ 1 := by
      rw [div_le_one hTpos]; exact_mod_cast hk_le
    have hfrac2 : (2 * (k : ℝ) * C) / (T : ℝ) ≤ 2 * C / (k : ℝ) := by
      have hk2_le : ((k : ℝ) ^ 2) ≤ T := by exact_mod_cast hk_le
      rw [div_le_div_iff₀ hTpos hkpos]
      calc 2 * (k : ℝ) * C * (k : ℝ) = 2 * C * (k : ℝ) ^ 2 := by ring
        _ ≤ 2 * C * T := by gcongr
    rw [hsplit, mul_add]
    calc |(T : ℝ)⁻¹ * S (k ^ 2) ω + (T : ℝ)⁻¹ * ∑ t ∈ Finset.Ico (k ^ 2) T, D t ω|
        ≤ |(T : ℝ)⁻¹ * S (k ^ 2) ω| + |(T : ℝ)⁻¹ * ∑ t ∈ Finset.Ico (k ^ 2) T, D t ω| :=
          abs_add_le _ _
      _ ≤ (((k ^ 2 : ℕ) : ℝ) / (T : ℝ)) * |((k ^ 2 : ℕ) : ℝ)⁻¹ * S (k ^ 2) ω| +
            (2 * (k : ℝ) * C) / (T : ℝ) := by
          refine add_le_add ?_ ?_
          · have hk2pos : (0 : ℝ) < ((k ^ 2 : ℕ) : ℝ) := by positivity
            rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hTpos.le),
              abs_of_nonneg (inv_nonneg.mpr hk2pos.le)]
            have heq : (T : ℝ)⁻¹ * |S (k ^ 2) ω| =
                (((k ^ 2 : ℕ) : ℝ) / (T : ℝ)) * (((k ^ 2 : ℕ) : ℝ)⁻¹ * |S (k ^ 2) ω|) := by
              field_simp [hk2pos.ne', hTpos.ne']
            exact le_of_eq heq
          · rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hTpos.le), div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_left htail_abs (inv_nonneg.mpr hTpos.le)
      _ ≤ 1 * |((k ^ 2 : ℕ) : ℝ)⁻¹ * S (k ^ 2) ω| + 2 * C / (k : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_right hfrac1 (abs_nonneg _)) hfrac2
      _ = |((k ^ 2 : ℕ) : ℝ)⁻¹ * S (k ^ 2) ω| + 2 * C / (k : ℝ) := by ring
  have hsqrt_atTop : Tendsto Nat.sqrt atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b; exact ⟨b ^ 2, fun n hn ↦ Nat.le_sqrt.mpr (by simpa only [sq] using hn)⟩
  have hterm1 : Tendsto (fun T : ℕ ↦
      |(((Nat.sqrt T) ^ 2 : ℕ) : ℝ)⁻¹ * S ((Nat.sqrt T) ^ 2) ω|) atTop (𝓝 0) := by
    have hshift : Tendsto (fun k : ℕ ↦ |((k ^ 2 : ℕ) : ℝ)⁻¹ * S (k ^ 2) ω|) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ |(((k + 1) ^ 2 : ℕ) : ℝ)⁻¹ * S ((k + 1) ^ 2) ω|)
          atTop (𝓝 0) := by
        simpa only [abs_zero] using hsq.abs
      exact (tendsto_add_atTop_iff_nat 1).mp h0
    exact hshift.comp hsqrt_atTop
  have hterm2 : Tendsto (fun T : ℕ ↦ 2 * C / (Nat.sqrt T : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hsqrt_atTop)).congr'
      (Eventually.of_forall fun _ ↦ rfl)
  refine squeeze_zero_norm' ?_ (by simpa only [add_zero] using hterm1.add hterm2)
  refine eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using hbound_T T hT

/-- Conditioning at step `a + 1`: any function of `(frestrictLe a ω, ω (a + 1))` whose step-kernel
integral vanishes identically integrates to `0` under `singleControllerTrajMeasure`. -/
theorem integral_trajMeasure_step_zero {I J : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace I] [DiscreteMeasurableSpace I]
    [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (s₀ : J) (σ : BehavioralStrategy I J I) (τ : BehavioralStrategy I J J) (a : ℕ)
    (f : (Π _ : Iic a, I × J) → (I × J) → ℝ)
    (hf_bd : ∃ B : ℝ, ∀ u y, |f u y| ≤ B)
    (hf_zero : ∀ u, ∫ y, f u y ∂singleControllerStepKernel s₀ σ τ a u = 0) :
    ∫ ω, f (frestrictLe a ω) (ω (a + 1)) ∂singleControllerTrajMeasure s₀ σ τ = 0 := by
  let P := singleControllerTrajMeasure s₀ σ τ
  let κ := singleControllerStepKernel s₀ σ τ a
  obtain ⟨B, hB⟩ := hf_bd
  have hmeas_f : Measurable f.uncurry := measurable_of_countable _
  have hint_prod : Integrable f.uncurry ((P.map (frestrictLe a)) ⊗ₘ κ) :=
    Integrable.of_bound hmeas_f.aestronglyMeasurable B (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs]; change |f p.1 p.2| ≤ B; exact hB p.1 p.2)
  have hpair : (P.map (frestrictLe a)) ⊗ₘ κ = P.map (fun ω ↦ (frestrictLe a ω, ω (a + 1))) := by
    simpa only [P, κ, singleControllerTrajMeasure] using
      Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (a := a)
  have hint_map : Integrable f.uncurry (P.map (fun ω ↦ (frestrictLe a ω, ω (a + 1)))) :=
    hpair ▸ hint_prod
  have heq_map : ∫ ω, f (frestrictLe a ω) (ω (a + 1)) ∂P =
      ∫ p, f.uncurry p ∂(P.map (fun ω ↦ (frestrictLe a ω, ω (a + 1)))) := by
    rw [integral_map (by fun_prop) hint_map.aestronglyMeasurable]
    rfl
  rw [heq_map, ← hpair, Measure.integral_compProd hint_prod]
  simp_rw [Function.uncurry_apply_pair, show ∀ u, ∫ b, f u b ∂κ u = 0 from hf_zero, integral_zero]

/-- Almost sure martingale-difference Cesàro convergence when Player 2 uses a stationary policy
`y : J → PMF J` against any behavioral policy `σ` of Player 1. -/
theorem ae_tendsto_zero_P2_stationary {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    [Nonempty J] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (r : J → I → J → ℝ) (s₀ : J) (σ : BehavioralStrategy I J I) (y : J → PMF J) :
    ∀ᵐ ω ∂singleControllerTrajMeasure s₀ σ (stationaryToBehavioral y),
      Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        (r (singleControllerState s₀ ω t) (ω t).1 (ω t).2 -
          ∑ j : J, (y (singleControllerState s₀ ω t)).toProbDist j *
            r (singleControllerState s₀ ω t) (ω t).1 j))
        atTop (𝓝 0) := by
  let D (t : ℕ) (ω : ℕ → I × J) : ℝ :=
    r (singleControllerState s₀ ω t) (ω t).1 (ω t).2 -
      ∑ j : J, (y (singleControllerState s₀ ω t)).toProbDist j *
        r (singleControllerState s₀ ω t) (ω t).1 j
  have hm (t : ℕ) : Measurable (D t) := by
    cases t with
    | zero =>
      change Measurable ((fun z : I × J ↦ r s₀ z.1 z.2 -
        ∑ j : J, (y s₀).toProbDist j * r s₀ z.1 j) ∘ fun ω : ℕ → I × J ↦ ω 0)
      exact (measurable_of_countable _).comp (measurable_pi_apply 0)
    | succ k =>
      change Measurable ((fun p : (I × J) × (I × J) ↦ r p.1.2 p.2.1 p.2.2 -
        ∑ j : J, (y p.1.2).toProbDist j * r p.1.2 p.2.1 j) ∘
          fun ω : ℕ → I × J ↦ (ω k, ω (k + 1)))
      exact (measurable_of_countable _).comp
        ((measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1)))
  let B : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p : J × I × J ↦ |r p.1 p.2.1 p.2.2|)
  have hb_r (k : J) (i : I) (j : J) : |r k i j| ≤ B :=
    Finset.le_sup' (fun p : J × I × J ↦ |r p.1 p.2.1 p.2.2|) (Finset.mem_univ (k, i, j))
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb_r s₀ (Classical.arbitrary I) s₀)
  have hb (t : ℕ) (ω : ℕ → I × J) : |D t ω| ≤ 2 * B :=
    (abs_sub _ _).trans (by
      linarith [hb_r (singleControllerState s₀ ω t) (ω t).1 (ω t).2,
        abs_sum_isProbDist_mul_le (y (singleControllerState s₀ ω t)).isProbDist_toProbDist
          (fun j ↦ hb_r (singleControllerState s₀ ω t) (ω t).1 j)])
  refine ae_tendsto_zero_of_orthogonal_bounded hm (by positivity) hb fun u t hut ↦ ?_
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hua : u ≤ a := Nat.lt_succ_iff.mp hut
  let prefixOf (v : (k : Iic a) → I × J) (m : ℕ) (hm : m ≤ a) : I × J :=
    v ⟨m, mem_Iic.mpr hm⟩
  let g₁ (v : (k : Iic a) → I × J) : ℝ := match u with
    | 0 => r s₀ (prefixOf v 0 (Nat.zero_le a)).1 (prefixOf v 0 (Nat.zero_le a)).2 -
        ∑ j : J, (y s₀).toProbDist j * r s₀ (prefixOf v 0 (Nat.zero_le a)).1 j
    | k + 1 => r (prefixOf v k (by omega)).2 (prefixOf v (k + 1) hua).1
          (prefixOf v (k + 1) hua).2 -
        ∑ j : J, (y (prefixOf v k (by omega)).2).toProbDist j *
          r (prefixOf v k (by omega)).2 (prefixOf v (k + 1) hua).1 j
  let sAt (v : (k : Iic a) → I × J) : J := (v ⟨a, mem_Iic.mpr le_rfl⟩).2
  let g₂ (v : (k : Iic a) → I × J) (z : I × J) : ℝ :=
    r (sAt v) z.1 z.2 - ∑ j : J, (y (sAt v)).toProbDist j * r (sAt v) z.1 j
  have hprod_eq (ω : ℕ → I × J) : D u ω * D (a + 1) ω =
      g₁ (frestrictLe a ω) * g₂ (frestrictLe a ω) (ω (a + 1)) := by
    congr 1; cases u <;> rfl
  rw [show (fun ω ↦ D u ω * D (a + 1) ω) =
      fun ω ↦ g₁ (frestrictLe a ω) * g₂ (frestrictLe a ω) (ω (a + 1)) from funext hprod_eq]
  refine integral_trajMeasure_step_zero s₀ σ (stationaryToBehavioral y) a
    (fun v z ↦ g₁ v * g₂ v z) ⟨2 * B * (2 * B), fun v z ↦ ?_⟩ fun v ↦ ?_
  · have hg₁ : |g₁ v| ≤ 2 * B := by
      let ω₀ : ℕ → I × J := fun n ↦
        if hn : n ≤ a then v ⟨n, mem_Iic.mpr hn⟩ else (Classical.arbitrary I, s₀)
      have hDu : D u ω₀ = g₁ v := by
        cases u with
        | zero => simp [D, g₁, prefixOf, ω₀, Nat.zero_le a]
        | succ k =>
          have hk1 : k ≤ a := by omega
          simp [D, g₁, prefixOf, ω₀, hk1, hua]
      rw [← hDu]; exact hb u ω₀
    have hg₂ : |g₂ v z| ≤ 2 * B :=
      (abs_sub _ _).trans (by
        linarith [hb_r (sAt v) z.1 z.2,
          abs_sum_isProbDist_mul_le (y (sAt v)).isProbDist_toProbDist
            (fun j ↦ hb_r (sAt v) z.1 j)])
    rw [abs_mul]; exact mul_le_mul hg₁ hg₂ (abs_nonneg _) (by positivity)
  · simp_rw [integral_const_mul]
    let p₁ : PMF I := σ (a + 1) s₀ (fun k : Fin (a + 1) ↦
      v ⟨k.1, mem_Iic.mpr (Nat.lt_succ_iff.mp k.2)⟩)
    have hstep_pmf : singleControllerStepKernel s₀ σ (stationaryToBehavioral y) a v =
        (pairPMF p₁ (y (sAt v))).toMeasure := by
      rw [singleControllerStepKernel_def, Kernel.ofPMF_apply]
      congr 2
    rw [hstep_pmf, PMF.integral_eq_sum]
    have hzero_i (i : I) : (∑ j : J, ((y (sAt v) j).toReal * g₂ v (i, j))) = 0 := by
      simp only [g₂, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← PMF.toProbDist_apply,
        (y (sAt v)).isProbDist_toProbDist.sum_eq_one, one_mul, sub_self]
    have hcomm : ∑ z : I × J,
        ((pairPMF p₁ (y (sAt v)) z).toReal) • g₂ v z =
        ∑ i : I, (p₁ i).toReal * ∑ j : J, ((y (sAt v) j).toReal * g₂ v (i, j)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [smul_eq_mul, pairPMF_apply, ENNReal.toReal_mul]; ring
    rw [hcomm]; simp_rw [hzero_i, mul_zero, Finset.sum_const_zero, mul_zero]

/-- Almost sure martingale-difference Cesàro convergence when Player 1 uses a stationary policy
`x : J → PMF I` against any behavioral policy `τ` of Player 2. -/
theorem ae_tendsto_zero_P1_stationary {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    [Nonempty J] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (r : J → I → J → ℝ) (s₀ : J) (x : J → PMF I) (τ : BehavioralStrategy I J J) :
    ∀ᵐ ω ∂singleControllerTrajMeasure s₀ (stationaryToBehavioral x) τ,
      Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        (r (singleControllerState s₀ ω t) (ω t).1 (ω t).2 -
          ∑ i : I, (x (singleControllerState s₀ ω t)).toProbDist i *
            r (singleControllerState s₀ ω t) i (ω t).2))
        atTop (𝓝 0) := by
  let D (t : ℕ) (ω : ℕ → I × J) : ℝ :=
    r (singleControllerState s₀ ω t) (ω t).1 (ω t).2 -
      ∑ i : I, (x (singleControllerState s₀ ω t)).toProbDist i *
        r (singleControllerState s₀ ω t) i (ω t).2
  have hm (t : ℕ) : Measurable (D t) := by
    cases t with
    | zero =>
      change Measurable ((fun z : I × J ↦ r s₀ z.1 z.2 -
        ∑ i : I, (x s₀).toProbDist i * r s₀ i z.2) ∘ fun ω : ℕ → I × J ↦ ω 0)
      exact (measurable_of_countable _).comp (measurable_pi_apply 0)
    | succ k =>
      change Measurable ((fun p : (I × J) × (I × J) ↦ r p.1.2 p.2.1 p.2.2 -
        ∑ i : I, (x p.1.2).toProbDist i * r p.1.2 i p.2.2) ∘
          fun ω : ℕ → I × J ↦ (ω k, ω (k + 1)))
      exact (measurable_of_countable _).comp
        ((measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1)))
  let B : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p : J × I × J ↦ |r p.1 p.2.1 p.2.2|)
  have hb_r (k : J) (i : I) (j : J) : |r k i j| ≤ B :=
    Finset.le_sup' (fun p : J × I × J ↦ |r p.1 p.2.1 p.2.2|) (Finset.mem_univ (k, i, j))
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb_r s₀ (Classical.arbitrary I) s₀)
  have hb (t : ℕ) (ω : ℕ → I × J) : |D t ω| ≤ 2 * B :=
    (abs_sub _ _).trans (by
      linarith [hb_r (singleControllerState s₀ ω t) (ω t).1 (ω t).2,
        abs_sum_isProbDist_mul_le (x (singleControllerState s₀ ω t)).isProbDist_toProbDist
          (fun i ↦ hb_r (singleControllerState s₀ ω t) i (ω t).2)])
  refine ae_tendsto_zero_of_orthogonal_bounded hm (by positivity) hb fun u t hut ↦ ?_
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hua : u ≤ a := Nat.lt_succ_iff.mp hut
  let prefixOf (v : (k : Iic a) → I × J) (m : ℕ) (hm : m ≤ a) : I × J :=
    v ⟨m, mem_Iic.mpr hm⟩
  let g₁ (v : (k : Iic a) → I × J) : ℝ := match u with
    | 0 => r s₀ (prefixOf v 0 (Nat.zero_le a)).1 (prefixOf v 0 (Nat.zero_le a)).2 -
        ∑ i : I, (x s₀).toProbDist i * r s₀ i (prefixOf v 0 (Nat.zero_le a)).2
    | k + 1 => r (prefixOf v k (by omega)).2 (prefixOf v (k + 1) hua).1
          (prefixOf v (k + 1) hua).2 -
        ∑ i : I, (x (prefixOf v k (by omega)).2).toProbDist i *
          r (prefixOf v k (by omega)).2 i (prefixOf v (k + 1) hua).2
  let sAt (v : (k : Iic a) → I × J) : J := (v ⟨a, mem_Iic.mpr le_rfl⟩).2
  let g₂ (v : (k : Iic a) → I × J) (z : I × J) : ℝ :=
    r (sAt v) z.1 z.2 - ∑ i : I, (x (sAt v)).toProbDist i * r (sAt v) i z.2
  have hprod_eq (ω : ℕ → I × J) : D u ω * D (a + 1) ω =
      g₁ (frestrictLe a ω) * g₂ (frestrictLe a ω) (ω (a + 1)) := by
    congr 1; cases u <;> rfl
  rw [show (fun ω ↦ D u ω * D (a + 1) ω) =
      fun ω ↦ g₁ (frestrictLe a ω) * g₂ (frestrictLe a ω) (ω (a + 1)) from funext hprod_eq]
  refine integral_trajMeasure_step_zero s₀ (stationaryToBehavioral x) τ a
    (fun v z ↦ g₁ v * g₂ v z) ⟨2 * B * (2 * B), fun v z ↦ ?_⟩ fun v ↦ ?_
  · have hg₁ : |g₁ v| ≤ 2 * B := by
      let ω₀ : ℕ → I × J := fun n ↦
        if hn : n ≤ a then v ⟨n, mem_Iic.mpr hn⟩ else (Classical.arbitrary I, s₀)
      have hDu : D u ω₀ = g₁ v := by
        cases u with
        | zero => simp [D, g₁, prefixOf, ω₀, Nat.zero_le a]
        | succ k =>
          have hk1 : k ≤ a := by omega
          simp [D, g₁, prefixOf, ω₀, hk1, hua]
      rw [← hDu]; exact hb u ω₀
    have hg₂ : |g₂ v z| ≤ 2 * B :=
      (abs_sub _ _).trans (by
        linarith [hb_r (sAt v) z.1 z.2,
          abs_sum_isProbDist_mul_le (x (sAt v)).isProbDist_toProbDist
            (fun i ↦ hb_r (sAt v) i z.2)])
    rw [abs_mul]; exact mul_le_mul hg₁ hg₂ (abs_nonneg _) (by positivity)
  · simp_rw [integral_const_mul]
    let q₁ : PMF J := τ (a + 1) s₀ (fun k : Fin (a + 1) ↦
      v ⟨k.1, mem_Iic.mpr (Nat.lt_succ_iff.mp k.2)⟩)
    have hstep_pmf : singleControllerStepKernel s₀ (stationaryToBehavioral x) τ a v =
        (pairPMF (x (sAt v)) q₁).toMeasure := by
      rw [singleControllerStepKernel_def, Kernel.ofPMF_apply]
      congr 2
    rw [hstep_pmf, PMF.integral_eq_sum]
    have hzero_j (j : J) : (∑ i : I, ((x (sAt v) i).toReal * g₂ v (i, j))) = 0 := by
      simp only [g₂, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← PMF.toProbDist_apply,
        (x (sAt v)).isProbDist_toProbDist.sum_eq_one, one_mul, sub_self]
    have hcomm : ∑ z : I × J,
        ((pairPMF (x (sAt v)) q₁ z).toReal) • g₂ v z =
        ∑ j : J, (q₁ j).toReal *
          ∑ i : I, ((x (sAt v) i).toReal * g₂ v (i, j)) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [smul_eq_mul, pairPMF_apply, ENNReal.toReal_mul]; ring
    rw [hcomm]; simp_rw [hzero_j, mul_zero, Finset.sum_const_zero, mul_zero]

/-- Under a stationary Player 2 policy `y : J → PMF J` and any behavioral Player 1 policy `σ`, the
state process `singleControllerState s₀` is a homogeneous Markov chain with path law
`markovChainLaw (Measure.dirac s₀) (Kernel.ofPMF y)`. -/
theorem hasLaw_singleControllerState_markovChainLaw {I J : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace I] [DiscreteMeasurableSpace I]
    [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (s₀ : J) (σ : BehavioralStrategy I J I) (y : J → PMF J) :
    HasLaw (fun ω n ↦ singleControllerState s₀ ω n)
      (markovChainLaw (Measure.dirac s₀) (Kernel.ofPMF y))
      (singleControllerTrajMeasure s₀ σ (stationaryToBehavioral y)) := by
  let P := singleControllerTrajMeasure s₀ σ (stationaryToBehavioral y)
  let κ : Kernel J J := Kernel.ofPMF y
  have hmeas_state : Measurable (fun ω : ℕ → I × J ↦ singleControllerState s₀ ω) :=
    measurable_pi_iff.mpr fun t ↦ match t with
      | 0 => measurable_const
      | k + 1 => measurable_snd.comp (measurable_pi_apply k)
  refine ⟨hmeas_state.aemeasurable, ?_⟩
  refine Measure.eq_markovChainLaw (Measure.dirac s₀) κ ?_ ?_
  · rw [Measure.map_map (measurable_pi_apply 0) hmeas_state]
    simp only [Function.comp_def, singleControllerState_zero, Measure.map_const, measure_univ,
      one_smul]
  · intro n
    rw [Measure.map_map (by fun_prop) hmeas_state]
    cases n with
    | zero =>
      have h_fst : ((P.map (singleControllerState s₀)).map fun x (i : Fin 1) ↦ x i.1) =
          Measure.dirac (fun _ : Fin 1 ↦ s₀) := by
        rw [Measure.map_map (by fun_prop) hmeas_state]
        have hconst : (fun x : ℕ → I × J ↦ fun i : Fin 1 ↦ singleControllerState s₀ x i.1) =
            fun _ ↦ (fun _ : Fin 1 ↦ s₀) := by
          ext x i; rw [Fin.fin_one_eq_zero i]; rfl
        have hfun : ((fun (x : ℕ → J) (i : Fin 1) ↦ x i.1) ∘ singleControllerState s₀) =
            fun _ ↦ (fun _ : Fin 1 ↦ s₀) := hconst
        rw [hfun, Measure.map_const, measure_univ, one_smul]
      have h0_eq : ((fun x : ℕ → J ↦ ((fun i : Fin 1 ↦ x i.1), x 1)) ∘
            (fun ω : ℕ → I × J ↦ singleControllerState s₀ ω)) =
          (fun z : I × J ↦ ((fun _ : Fin 1 ↦ s₀), z.2)) ∘ (fun ω ↦ ω 0) := by
        ext ω <;> simp [Fin.fin_one_eq_zero]
      have hm0_map : Measurable (fun z : I × J ↦ ((fun _ : Fin 1 ↦ s₀), z.2)) := by fun_prop
      rw [h_fst, h0_eq, ← Measure.map_map hm0_map (measurable_pi_apply 0)]
      have hmap0 : P.map (fun ω : ℕ → I × J ↦ ω 0) =
          (pairPMF (σ 0 s₀ Fin.elim0) (y s₀)).toMeasure := by
        simpa only [P, stationaryToBehavioral_zero] using
          singleControllerTrajMeasure_map_zero s₀ σ (stationaryToBehavioral y)
      rw [hmap0]
      have hsplit : (fun z : I × J ↦ ((fun _ : Fin 1 ↦ s₀), z.2)) =
          (fun j : J ↦ ((fun _ : Fin 1 ↦ s₀), j)) ∘ Prod.snd := rfl
      rw [hsplit, ← Measure.map_map (by fun_prop) measurable_snd,
        PMF.toMeasure_map Prod.snd _ measurable_snd, pairPMF_map_snd]
      ext s hs
      rw [Measure.map_apply (by fun_prop) hs, Measure.compProd_apply hs, lintegral_dirac]
      simp [Kernel.comap_apply, κ, Kernel.ofPMF_apply]
    | succ a =>
      let g_pre (u : (Π _ : Iic a, I × J)) : Fin (a + 2) → J := fun i ↦
        match i with
        | ⟨0, _⟩ => s₀
        | ⟨k + 1, hk⟩ => (u ⟨k, mem_Iic.mpr (by omega)⟩).2
      have hm_pre : Measurable g_pre := measurable_of_countable g_pre
      have hg_pre_eq (ω : ℕ → I × J) :
          (fun i : Fin (a + 2) ↦ singleControllerState s₀ ω i.1) = g_pre (frestrictLe a ω) := by
        ext ⟨i, hi⟩
        cases i with
        | zero => rfl
        | succ k => simp [g_pre, frestrictLe_apply]
      have hLHS : P.map ((fun x : ℕ → J ↦ ((fun i : Fin (a + 2) ↦ x i.1), x (a + 2))) ∘
            singleControllerState s₀) =
          (P.map (fun ω ↦ (frestrictLe a ω, ω (a + 1)))).map (Prod.map g_pre Prod.snd) := by
        rw [Measure.map_map (hm_pre.prodMap measurable_snd)
          ((measurable_frestrictLe a).prodMk (measurable_pi_apply (a + 1)))]
        congr 1
        funext ω
        rw [Function.comp_apply, Function.comp_apply, Prod.map_apply, hg_pre_eq ω]
        rfl
      have hRHS_fst : (P.map (singleControllerState s₀)).map (fun x (i : Fin (a + 2)) ↦ x i.1) =
          (P.map (frestrictLe a)).map g_pre := by
        rw [Measure.map_map (by fun_prop) hmeas_state, Measure.map_map hm_pre
          (measurable_frestrictLe a)]
        congr 1
        funext ω
        exact hg_pre_eq ω
      have hcomap_eq : (singleControllerStepKernel s₀ σ (stationaryToBehavioral y) a).map Prod.snd =
          (κ.comap (fun w : Fin (a + 2) → J ↦ w (Fin.last (a + 1)))
            (measurable_pi_apply (Fin.last (a + 1)))).comap g_pre hm_pre := by
        ext u s hs
        rw [Kernel.map_apply' _ measurable_snd _ hs, Kernel.comap_apply, Kernel.comap_apply]
        have heq_last : g_pre u (Fin.last (a + 1)) = (u ⟨a, mem_Iic.mpr le_rfl⟩).2 := by
          simp [g_pre, Fin.last]
        rw [heq_last]
        simp only [singleControllerStepKernel, Kernel.ofPMF_apply, stationaryToBehavioral_succ,
          Fin.last, κ]
        rw [← Measure.map_apply measurable_snd hs, PMF.toMeasure_map Prod.snd _ measurable_snd,
          pairPMF_map_snd]
      rw [hLHS, hRHS_fst]
      have htraj : P.map (fun ω ↦ (frestrictLe a ω, ω (a + 1))) =
          (P.map (frestrictLe a)) ⊗ₘ
            (singleControllerStepKernel s₀ σ (stationaryToBehavioral y) a) := by
        simpa only [P, singleControllerTrajMeasure] using
          (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (a := a)).symm
      rw [htraj]
      have hprod_split : Prod.map g_pre (Prod.snd : I × J → J) =
          Prod.map g_pre id ∘ Prod.map id (Prod.snd : I × J → J) := by
        ext ⟨u, z⟩ <;> rfl
      rw [hprod_split, ← Measure.map_map (hm_pre.prodMap measurable_id)
        ((measurable_id).prodMap measurable_snd),
        ← Measure.compProd_map measurable_snd, hcomap_eq,
        Measure.map_prodMap_compProd_comap _ _ hm_pre]

private lemma ae_tendsto_stateFun_static_P2 {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    [MeasurableSpace I] [DiscreteMeasurableSpace I]
    [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (φ : J → ℝ) (s₀ : J) (σ : BehavioralStrategy I J I) (y : PMF J) :
    ∀ᵐ ω ∂singleControllerTrajMeasure s₀ σ (staticToBehavioral y),
      Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        (φ (singleControllerState s₀ ω t) - ∑ k : J, y.toProbDist k * φ k))
        atTop (𝓝 0) := by
  let c₀ : ℝ := ∑ k : J, y.toProbDist k * φ k
  let D (t : ℕ) (ω : ℕ → I × J) : ℝ :=
    match t with
    | 0 => 0
    | m + 1 => φ (ω m).2 - c₀
  have hm (t : ℕ) : Measurable (D t) := by
    cases t with
    | zero => exact measurable_const
    | succ m =>
      change Measurable ((fun z : I × J ↦ φ z.2 - c₀) ∘ fun ω : ℕ → I × J ↦ ω m)
      exact (measurable_of_countable _).comp (measurable_pi_apply m)
  let B : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun k : J ↦ |φ k|)
  have hφ_bd (k : J) : |φ k| ≤ B := Finset.le_sup' (fun k : J ↦ |φ k|) (Finset.mem_univ k)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hφ_bd s₀)
  have hc₀ : |c₀| ≤ B := abs_sum_isProbDist_mul_le y.isProbDist_toProbDist hφ_bd
  have hb (t : ℕ) (ω : ℕ → I × J) : |D t ω| ≤ 2 * B := by
    cases t with
    | zero => simp [D, hB]
    | succ m => exact (abs_sub _ _).trans (by
        linarith [hφ_bd (ω m).2, (le_abs_self c₀).trans hc₀, neg_le_of_abs_le hc₀])
  have hD_orth : ∀ u t, u < t →
      ∫ ω, D u ω * D t ω ∂singleControllerTrajMeasure s₀ σ (staticToBehavioral y) = 0 := by
    intro u t hut
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hu0 : u = 0 := by omega
      subst hu0; simp [D]
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
      have hua : u ≤ a + 1 := Nat.lt_succ_iff.mp hut
      let g₁ (v : (k : Iic a) → I × J) : ℝ := match u with
        | 0 => 0
        | r + 1 => φ (v ⟨r, mem_Iic.mpr (by omega)⟩).2 - c₀
      have hg₁_bd (v : (k : Iic a) → I × J) : |g₁ v| ≤ 2 * B := by
        cases u with
        | zero => simp [g₁, hB]
        | succ r =>
          exact (abs_sub _ _).trans
            (by linarith [hφ_bd (v ⟨r, mem_Iic.mpr (by omega)⟩).2,
              (le_abs_self c₀).trans hc₀, neg_le_of_abs_le hc₀])
      have heq (ω : ℕ → I × J) : D u ω * D (a + 1 + 1) ω =
          g₁ (frestrictLe a ω) * (φ (ω (a + 1)).2 - c₀) := by
        cases u <;> rfl
      rw [show (fun ω ↦ D u ω * D (a + 1 + 1) ω) =
          fun ω ↦ g₁ (frestrictLe a ω) * (φ (ω (a + 1)).2 - c₀) from funext heq]
      refine integral_trajMeasure_step_zero s₀ σ (staticToBehavioral y) a
        (fun v z ↦ g₁ v * (φ z.2 - c₀)) ⟨2 * B * (2 * B), fun v z ↦ ?_⟩ fun v ↦ ?_
      · rw [abs_mul]
        exact mul_le_mul (hg₁_bd v) ((abs_sub _ _).trans (by
          linarith [hφ_bd z.2, (le_abs_self c₀).trans hc₀, neg_le_of_abs_le hc₀]))
          (abs_nonneg _) (by positivity)
      · simp_rw [integral_const_mul]
        let p₁ : PMF I := σ (a + 1) s₀ (fun k : Fin (a + 1) ↦
          v ⟨k.1, mem_Iic.mpr (Nat.lt_succ_iff.mp k.2)⟩)
        have hstep : singleControllerStepKernel s₀ σ (staticToBehavioral y) a v =
            (pairPMF p₁ y).toMeasure := by
          rw [singleControllerStepKernel_def, Kernel.ofPMF_apply]
          congr 2
        rw [hstep, PMF.integral_eq_sum]
        have hy0 : ∑ j : J, (y j).toReal * (φ j - c₀) = 0 := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← PMF.toProbDist_apply,
            y.isProbDist_toProbDist.sum_eq_one, one_mul]
          exact sub_self c₀
        have hzero : ∑ z : I × J,
            (pairPMF p₁ y z).toReal • (φ z.2 - c₀) = 0 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hsum_i : ∑ j : J, (pairPMF p₁ y (i, j)).toReal • (φ j - c₀) =
              (p₁ i).toReal * ∑ j : J, (y j).toReal * (φ j - c₀) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [smul_eq_mul, pairPMF_apply, ENNReal.toReal_mul]; ring
          rw [hsum_i, hy0, mul_zero]
        rw [hzero, mul_zero]
  filter_upwards [ae_tendsto_zero_of_orthogonal_bounded hm (by positivity) hb hD_orth] with ω hω
  have hdiff : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      (φ (singleControllerState s₀ ω t) - c₀) -
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, D t ω) atTop (𝓝 0) := by
    refine tendsto_cesaro_sub_zero_of_bounded_diff (N := 1) (B := 2 * B)
      (fun t ht ↦ by obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0); rfl)
      (fun t ↦ (abs_sub _ _).trans (by
        linarith [hφ_bd (singleControllerState s₀ ω t),
          (le_abs_self c₀).trans hc₀, neg_le_of_abs_le hc₀]))
      (fun t ↦ hb t ω)
  simpa only [zero_add, sub_add_cancel] using hdiff.add hω

/-- Almost sure convergence of state-wise best-response values against a static Player 2 strategy
`y : PMF J`. -/
theorem ae_tendsto_upper_of_static_P2 {I J : Type*} [Fintype I] [Fintype J] [Nonempty I]
    [Nonempty J] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (r : J → I → J → ℝ) (s₀ : J) (σ : BehavioralStrategy I J I) (y : PMF J) :
    ∀ᵐ ω ∂singleControllerTrajMeasure s₀ σ (staticToBehavioral y),
      Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ((Finset.univ.sup' Finset.univ_nonempty fun i ↦
            ∑ j : J, y.toProbDist j * r (singleControllerState s₀ ω t) i j) -
          ∑ k : J, y.toProbDist k * Finset.univ.sup' Finset.univ_nonempty fun i ↦
            ∑ j : J, y.toProbDist j * r k i j))
        atTop (𝓝 0) :=
  ae_tendsto_stateFun_static_P2
    (fun k ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ j : J, y.toProbDist j * r k i j)
    s₀ σ y

/-- Nontrivial separation witness for `singleControllerPayoff` on `Bool`: a zero-sum stage payoff
where Player 2 switching actions incurs cost `0` while repeating an action incurs cost `1`. -/
theorem exists_nontrivial_singleControllerPayoff_diff :
    ∃ (r : Bool → Fin 1 → Bool → ℝ) (x : BehavioralStrategy (Fin 1) Bool (Fin 1))
      (y_alt y_stay : BehavioralStrategy (Fin 1) Bool Bool),
      singleControllerPayoff r false x y_alt = 0 ∧
      singleControllerPayoff r false x y_stay = 1 := by
  let r : Bool → Fin 1 → Bool → ℝ := fun k _ j ↦ if k = j then 1 else 0
  let x : BehavioralStrategy (Fin 1) Bool (Fin 1) := staticToBehavioral (PMF.pure (0 : Fin 1))
  let y_alt : BehavioralStrategy (Fin 1) Bool Bool :=
    stationaryToBehavioral (fun s ↦ PMF.pure (!s))
  let y_stay : BehavioralStrategy (Fin 1) Bool Bool :=
    stationaryToBehavioral (fun s ↦ PMF.pure s)
  have h_eq (τ : BehavioralStrategy (Fin 1) Bool Bool) (c : ℝ)
      (hae : ∀ᵐ ω ∂singleControllerTrajMeasure false x τ,
        Filter.liminf (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          r (singleControllerState false ω t) (ω t).1 (ω t).2) atTop = c) :
      singleControllerPayoff r false x τ = c :=
    (integral_congr_ae hae).trans (by simp)
  have hae_alt : ∀ᵐ ω ∂singleControllerTrajMeasure false x y_alt,
      Filter.liminf (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        r (singleControllerState false ω t) (ω t).1 (ω t).2) atTop = 0 := by
    have hD := ae_tendsto_zero_P2_stationary r false x (fun s ↦ PMF.pure (!s))
    filter_upwards [hD] with ω hω
    have hterm (t : ℕ) :
        ∑ j : Bool, ((PMF.pure (!(singleControllerState false ω t))).toProbDist j *
          r (singleControllerState false ω t) (ω t).1 j) = 0 := by
      cases singleControllerState false ω t <;> simp [r, PMF.toProbDist_apply]
    simpa only [hterm, sub_zero] using hω.liminf_eq
  have hae_stay : ∀ᵐ ω ∂singleControllerTrajMeasure false x y_stay,
      Filter.liminf (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        r (singleControllerState false ω t) (ω t).1 (ω t).2) atTop = 1 := by
    have hD := ae_tendsto_zero_P2_stationary r false x (fun s ↦ PMF.pure s)
    filter_upwards [hD] with ω hω
    have hterm (t : ℕ) :
        ∑ j : Bool, ((PMF.pure (singleControllerState false ω t)).toProbDist j *
          r (singleControllerState false ω t) (ω t).1 j) = 1 := by
      cases singleControllerState false ω t <;> simp [r, PMF.toProbDist_apply]
    have heq : (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        r (singleControllerState false ω t) (ω t).1 (ω t).2) =
        fun T : ℕ ↦ (if T = 0 then (0 : ℝ) else 1) +
          (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
            (r (singleControllerState false ω t) (ω t).1 (ω t).2 - 1) := by
      ext T
      by_cases hT : T = 0
      · simp [hT]
      · have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
        rw [ite_eq_right (fun h ↦ False.elim (hT h))]
        simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_one, mul_sub]
        have hT1 : (T : ℝ)⁻¹ * (T : ℝ) = 1 := inv_mul_cancel₀ hTpos.ne'
        rw [hT1]; ring
    have h1 : Tendsto (fun T : ℕ ↦ if T = 0 then (0 : ℝ) else 1) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun T hT ↦ by
        simp [Nat.one_le_iff_ne_zero.mp hT]⟩)
    have h0 : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        (r (singleControllerState false ω t) (ω t).1 (ω t).2 - 1)) atTop (𝓝 0) := by
      simpa only [hterm] using hω
    rw [heq]
    simpa only [add_zero] using (h1.add h0).liminf_eq
  exact ⟨r, x, y_alt, y_stay, h_eq y_alt 0 hae_alt, h_eq y_stay 1 hae_stay⟩

end OrthogonalAndMarginals

end ProbabilityTheory
