module

public import PaperLib.Probability.PointProcess.ArrivalTimeChange
public import PaperLib.Probability.PointProcess.SimplexUniform
public import TauCeti.Probability.Distributions.OrderStatistic.Joint

import TauCeti.Probability.Distributions.OrderStatistic.Basic
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.OccurrenceTime

/-!
# Conditional Order Statistics and Last Occurrence Times of Homogeneous Poisson Processes

For a homogeneous Poisson random measure $N$ of positive rate $r > 0$ on $\mathbb{R}_+$ with
intensity $r\,\mathrm{Leb}_+$, conditioning on the count event $\{N([0, t]) = k\}$ ($t > 0$)
renders:
1. the first $k$ interarrival times $(\Delta_0(N), \dots, \Delta_{k-1}(N))$ uniformly distributed on
   the closed $k$-simplex $\Delta_k(t) = \{x \in \mathbb{R}^k : x_i \ge 0,\; \sum_i x_i \le t\}$;
2. the first $k$ occurrence times $(\tau_0(N), \dots, \tau_{k-1}(N))$ distributed with constant
   density $k! / t^k$ on the open ordered simplex
   $\mathcal{O}_k(t) = \{y \in \mathbb{R}^k : 0 < y_0 < \dots < y_{k-1} < t\}$ (and, at $t = 1$,
   identically distributed to the order statistics of $k$ i.i.d.\ $\mathrm{Unif}(0, 1)$ random
   variables);
3. the last occurrence time in $[0, t]$, $L_t(N) := \tau_{N_t - 1}(N)\,\mathbf{1}_{\{N_t \ge 1\}}$,
   distributed as $\delta_0$ given $\{N_t = 0\}$, with conditional density
   $k\,\tau^{k-1}/t^k\,\mathbf{1}_{(0, t)}(\tau)$ given $\{N_t = k\}$ ($k \ge 1$, matching the
   maximum of $k$ i.i.d.\ $\mathrm{Unif}(0, 1)$ variables at $t = 1$), and unconditionally with
   mixed atom–density law
   $e^{-rt}\delta_0 + r\,e^{-r(t - \tau)}\mathbf{1}_{(0, t)}(\tau)\,d\tau$.

## Main declarations

- `ProbabilityTheory.poissonCountNat`, `ProbabilityTheory.poissonCountNat_def`,
  `ProbabilityTheory.measurable_poissonCountNat`,
  `TauCeti.Probability.IsPoissonRandomMeasure.ae_poissonCountNat_eq_renewalCountNat`,
  `TauCeti.Probability.IsPoissonRandomMeasure.hasLaw_poissonCountNat`,
  `TauCeti.Probability.IsPoissonRandomMeasure.measure_poissonCountNat_eq`,
  `TauCeti.Probability.IsPoissonRandomMeasure.measure_poissonCountNat_eq_pos`: natural-valued
  cumulative Poisson count in $[0, t]$ and its exact Poisson law.
- `ProbabilityTheory.orderedSimplex`, `ProbabilityTheory.orderedSimplex_def`,
  `ProbabilityTheory.mem_orderedSimplex_iff`, `ProbabilityTheory.measurableSet_orderedSimplex`,
  `ProbabilityTheory.partialSumEquiv`, `ProbabilityTheory.partialSumEquiv_apply`,
  `ProbabilityTheory.partialSumEquiv_symm_apply`,
  `ProbabilityTheory.measurePreserving_partialSumEquiv`: the open ordered simplex and the
  Lebesgue-preserving cumulative-sum measurable equivalence.
- `TauCeti.Probability.IsPoissonRandomMeasure.cond_interarrival_eq_simplexUniform`,
  `TauCeti.Probability.IsPoissonRandomMeasure.cond_occurrenceTime_eq_withDensity`,
  `TauCeti.Probability.IsPoissonRandomMeasure.cond_occurrenceTime_unit_eq_orderStatistic`:
  conditional simplex uniformity and conditional order-statistic laws of Poisson arrivals.
- `ProbabilityTheory.lastOccurrenceBefore`, `ProbabilityTheory.lastOccurrenceBefore_def`,
  `ProbabilityTheory.measurable_lastOccurrenceBefore`,
  `TauCeti.Probability.IsPoissonRandomMeasure.ae_lastOccurrenceBefore_mem_Icc`,
  `TauCeti.Probability.IsPoissonRandomMeasure.cond_lastOccurrenceBefore_zero`,
  `TauCeti.Probability.IsPoissonRandomMeasure.cond_lastOccurrenceBefore_eq_withDensity`,
  `TauCeti.Probability.IsPoissonRandomMeasure.cond_lastOccurrenceBefore_unit_eq_max_uniform`,
  `TauCeti.Probability.IsPoissonRandomMeasure.hasLaw_lastOccurrenceBefore`: conditional and
  unconditional laws of the last occurrence time before $t$.
- `ProbabilityTheory.isLocallyFiniteMeasure_smul_nnvolume`,
  `ProbabilityTheory.isPoissonRandomMeasure_poissonLaw_nnvolume`,
  `ProbabilityTheory.poissonLaw_nnvolume_orderStatistics_and_lastOccurrence`: canonical
  domain-authentic witnesses on `(r • nnvolume).poissonLaw`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Natural-Valued Poisson Counting Process -/

section PoissonCountNat

namespace ProbabilityTheory

/-- Natural-valued cumulative count $\lfloor N(\omega)([0, t]) \rfloor$ of a random measure on
$\mathbb{R}_+$ in the closed interval $[0, t]$. -/
def poissonCountNat {Ω : Type*} (N : Ω → Measure ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℕ :=
  ⌊(N ω (Set.Iic t)).toNNReal⌋₊

/-- Defining equation for `ProbabilityTheory.poissonCountNat`. -/
theorem poissonCountNat_def {Ω : Type*} (N : Ω → Measure ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    poissonCountNat N t ω = ⌊(N ω (Set.Iic t)).toNNReal⌋₊ := (rfl)

/-- For a measurable random measure $N$, the cumulative count `poissonCountNat N t` is
measurable. -/
@[fun_prop]
theorem measurable_poissonCountNat {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Measure ℝ≥0}
    (hN : Measurable N) (t : ℝ≥0) :
    Measurable (poissonCountNat N t) :=
  ((Measure.measurable_coe measurableSet_Iic).comp hN).ennreal_toNNReal.nat_floor

end ProbabilityTheory

namespace TauCeti.Probability.IsPoissonRandomMeasure

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure ℝ≥0} {r : ℝ≥0}

private lemma smul_nnvolume_eq_ofReal (r : ℝ≥0) :
    ((r : ℝ≥0∞) • nnvolume) = ENNReal.ofReal (r : ℝ) • nnvolume := by
  rw [ENNReal.ofReal_coe_nnreal]

private lemma ae_tendsto_arrival_interarrival
    (h : IsPoissonRandomMeasure P N ((r : ℝ≥0∞) • nnvolume)) (hr : 0 < r) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ arrival (fun m ω' ↦ (N ω').interarrivalTime m) n ω) atTop atTop := by
  have h' : IsPoissonRandomMeasure P N (ENNReal.ofReal (r : ℝ) • nnvolume) :=
    smul_nnvolume_eq_ofReal r ▸ h
  exact ae_tendsto_arrival_atTop_of_expMeasure (h'.iIndepFun_interarrivalTime (NNReal.coe_pos.2 hr))
    (h'.hasLaw_coe_interarrivalTime (NNReal.coe_pos.2 hr))

/-- For a positive-rate homogeneous Poisson random measure $N$ on $\mathbb{R}_+$, the closed-window
count `poissonCountNat N t` agrees $P$-almost surely with the renewal count
`renewalCountNat` built from its interarrival times. -/
theorem ae_poissonCountNat_eq_renewalCountNat
    (h : IsPoissonRandomMeasure P N ((r : ℝ≥0∞) • nnvolume)) (hr : 0 < r) (t : ℝ≥0) :
    poissonCountNat N t =ᵐ[P] renewalCountNat (fun n ω ↦ (N ω).interarrivalTime n) t := by
  have h' : IsPoissonRandomMeasure P N (ENNReal.ofReal (r : ℝ) • nnvolume) :=
    smul_nnvolume_eq_ofReal r ▸ h
  filter_upwards [h'.ae_eq_renewalArrivalMeasure_interarrivalTime (NNReal.coe_pos.2 hr),
    ae_tendsto_arrival_interarrival h hr] with ω hω htop
  rw [poissonCountNat_def, hω, renewalArrivalMeasure_Iic, ← natCast_renewalCountNat htop t,
    ENNReal.toNNReal_natCast, Nat.floor_natCast]

/-- The natural-valued cumulative count `poissonCountNat N t` of a homogeneous Poisson random
measure with intensity $r\,\mathrm{Leb}_+$ has the Poisson law $\mathrm{Pois}(r t)$. -/
theorem hasLaw_poissonCountNat
    (h : IsPoissonRandomMeasure P N ((r : ℝ≥0∞) • nnvolume)) (t : ℝ≥0) :
    HasLaw (poissonCountNat N t) (poissonMeasure (r * t)) P := by
  have hfin : ((r : ℝ≥0∞) • nnvolume) (Set.Iic t) < ∞ := by
    simp only [smul_apply, smul_eq_mul, nnvolume_Iic]
    finiteness
  have htoNN : (((r : ℝ≥0∞) • nnvolume) (Set.Iic t)).toNNReal = r * t := by
    simp [smul_apply, nnvolume_Iic]
  have hfun : poissonCountNat N t = fun ω ↦ ⌊(N ω (Set.Iic t)).toNNReal⌋₊ :=
    funext fun ω ↦ poissonCountNat_def N t ω
  rw [hfun]
  simpa only [htoNN] using h.hasLaw_natFloor measurableSet_Iic hfin

/-- Exact probability mass $P(N([0, t]) = k) = e^{-rt}(rt)^k / k!$ of the natural-valued Poisson
count in $[0, t]$. -/
theorem measure_poissonCountNat_eq
    (h : IsPoissonRandomMeasure P N ((r : ℝ≥0∞) • nnvolume)) (t : ℝ≥0) (k : ℕ) :
    P {ω | poissonCountNat N t ω = k} =
      ENNReal.ofReal (Real.exp (-((r : ℝ) * t)) * ((r : ℝ) * t) ^ k / (k.factorial : ℝ)) := by
  have hlaw := h.hasLaw_poissonCountNat t
  have hmeas : Measurable (poissonCountNat N t) := measurable_poissonCountNat h.measurable t
  have heq : {ω | poissonCountNat N t ω = k} = (poissonCountNat N t) ⁻¹' {k} := rfl
  rw [heq, ← Measure.map_apply hmeas (measurableSet_singleton k), hlaw.map_eq,
    poissonMeasure_singleton]
  simp [NNReal.coe_mul]

/-- For $r > 0$ and $t > 0$, every count slice $\{N([0, t]) = k\}$ has strictly positive
probability. -/
theorem measure_poissonCountNat_eq_pos
    (h : IsPoissonRandomMeasure P N ((r : ℝ≥0∞) • nnvolume)) (hr : 0 < r) {t : ℝ≥0}
    (ht : 0 < t) (k : ℕ) :
    0 < P {ω | poissonCountNat N t ω = k} := by
  have hr' : 0 < (r : ℝ) := NNReal.coe_pos.2 hr
  have ht' : 0 < (t : ℝ) := NNReal.coe_pos.2 ht
  rw [h.measure_poissonCountNat_eq t k, ENNReal.ofReal_pos]
  positivity

end TauCeti.Probability.IsPoissonRandomMeasure

end PoissonCountNat

/-! ### Open Ordered Simplex and Cumulative-Sum Equivalence -/

section OrderedSimplexAndPartialSum

namespace ProbabilityTheory

/-- The open ordered $k$-simplex $\mathcal{O}_k(t) = \{y \in \mathbb{R}^k : 0 < y_0 < \dots <
y_{k-1} < t\}$. -/
def orderedSimplex (k : ℕ) (t : ℝ) : Set (Fin k → ℝ) :=
  {y | StrictMono y ∧ ∀ i, y i ∈ Set.Ioo 0 t}

/-- Defining equation for `ProbabilityTheory.orderedSimplex`. -/
theorem orderedSimplex_def (k : ℕ) (t : ℝ) :
    orderedSimplex k t = {y | StrictMono y ∧ ∀ i, y i ∈ Set.Ioo 0 t} := (rfl)

@[simp, grind =]
theorem mem_orderedSimplex_iff {k : ℕ} {t : ℝ} {y : Fin k → ℝ} :
    y ∈ orderedSimplex k t ↔ StrictMono y ∧ ∀ i, y i ∈ Set.Ioo 0 t := (Iff.rfl)

/-- The open ordered simplex `orderedSimplex k t` is Borel measurable in $\mathbb{R}^k$. -/
theorem measurableSet_orderedSimplex (k : ℕ) (t : ℝ) :
    MeasurableSet (orderedSimplex k t) :=
  measurableSet_strictMono_mem_Ioo k 0 t

private def partialSumFun (k : ℕ) (x : Fin k → ℝ) (i : Fin k) : ℝ :=
  ∑ j ∈ Finset.univ.filter (· ≤ i), x j

private def partialDiffFun (k : ℕ) (y : Fin k → ℝ) (i : Fin k) : ℝ :=
  if h : i.1 = 0 then y i else y i - y ⟨i.1 - 1, by omega⟩

private lemma partialDiff_partialSum (k : ℕ) (x : Fin k → ℝ) :
    partialDiffFun k (partialSumFun k x) = x := by
  funext i
  dsimp only [partialDiffFun, partialSumFun]
  split_ifs with h0
  · have hfilt : Finset.univ.filter (· ≤ i) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
        Fin.le_iff_val_le_val]
      omega
    rw [hfilt, Finset.sum_singleton]
  · let prev : Fin k := ⟨i.1 - 1, by omega⟩
    have hsplit : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· ≤ prev)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
        Fin.le_iff_val_le_val, prev]
      omega
    have hnot : i ∉ Finset.univ.filter (· ≤ prev) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val, prev]
      omega
    rw [hsplit, Finset.sum_insert hnot]
    ring

private lemma partialSum_partialDiff (k : ℕ) (y : Fin k → ℝ) :
    partialSumFun k (partialDiffFun k y) = y := by
  funext ⟨m, hm⟩
  induction m with
  | zero =>
    dsimp only [partialSumFun]
    have hfilt : Finset.univ.filter (· ≤ (⟨0, hm⟩ : Fin k)) = {⟨0, hm⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
        Fin.le_iff_val_le_val]
      omega
    rw [hfilt, Finset.sum_singleton, partialDiffFun]
    simp
  | succ m ih =>
    let cur : Fin k := ⟨m + 1, hm⟩
    let prev : Fin k := ⟨m, by omega⟩
    have hsplit : Finset.univ.filter (· ≤ cur) = insert cur (Finset.univ.filter (· ≤ prev)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
        Fin.le_iff_val_le_val, cur, prev]
      omega
    have hnot : cur ∉ Finset.univ.filter (· ≤ prev) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val, cur, prev]
      omega
    have hstep : partialDiffFun k y cur = y cur - y prev := by
      dsimp only [partialDiffFun, cur, prev]
      simp
    dsimp only [partialSumFun] at ih ⊢
    rw [hsplit, Finset.sum_insert hnot, hstep, ih (by omega)]
    ring

/-- The measurable linear equivalence on $\mathbb{R}^k$ taking increments $x$ to cumulative
partial sums $(i \mapsto \sum_{j \le i} x_j)$, with inverse given by consecutive differences. -/
def partialSumEquiv (k : ℕ) : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ) where
  toFun := partialSumFun k
  invFun := partialDiffFun k
  left_inv := partialDiff_partialSum k
  right_inv := partialSum_partialDiff k
  measurable_toFun :=
    measurable_pi_iff.mpr fun i ↦
      Finset.measurable_sum (Finset.univ.filter (· ≤ i)) fun j _ ↦ measurable_pi_apply j
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    change Measurable fun y : Fin k → ℝ ↦
      if h : i.1 = 0 then y i else y i - y ⟨i.1 - 1, by omega⟩
    split_ifs
    · exact measurable_pi_apply i
    · exact (measurable_pi_apply i).sub (measurable_pi_apply (⟨i.1 - 1, by omega⟩ : Fin k))

/-- Forward evaluation formula for `ProbabilityTheory.partialSumEquiv`. -/
@[simp, grind =]
theorem partialSumEquiv_apply (k : ℕ) (x : Fin k → ℝ) (i : Fin k) :
    partialSumEquiv k x i = ∑ j ∈ Finset.univ.filter (· ≤ i), x j := by
  rfl

/-- Inverse evaluation formula for `ProbabilityTheory.partialSumEquiv`. -/
@[simp, grind =]
theorem partialSumEquiv_symm_apply (k : ℕ) (y : Fin k → ℝ) (i : Fin k) :
    (partialSumEquiv k).symm y i =
      if _ : i.1 = 0 then y i else y i - y ⟨i.1 - 1, by omega⟩ := by
  rfl

private lemma measurePreserving_shear {α : Type*} [MeasurableSpace α] {ν : Measure α} [SFinite ν]
    {f : α → ℝ} (hf : Measurable f) :
    MeasurePreserving (fun p : ℝ × α ↦ (p.1 + f p.2, p.2))
      ((volume : Measure ℝ).prod ν) ((volume : Measure ℝ).prod ν) := by
  have hm : Measurable (fun p : ℝ × α ↦ (p.1 + f p.2, p.2)) :=
    (measurable_fst.add (hf.comp measurable_snd)).prodMk measurable_snd
  refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hm hs, Measure.prod_apply_symm (hs.preimage hm), Measure.prod_apply_symm hs]
  refine lintegral_congr fun y ↦ ?_
  have hpre : (fun x ↦ (x, y)) ⁻¹' ((fun p : ℝ × α ↦ (p.1 + f p.2, p.2)) ⁻¹' s) =
      (fun x ↦ x + f y) ⁻¹' ((fun x ↦ (x, y)) ⁻¹' s) := rfl
  rw [hpre, measure_preimage_add_right]

/-- The cumulative-sum equivalence `partialSumEquiv k` preserves $k$-dimensional Lebesgue
measure. -/
theorem measurePreserving_partialSumEquiv (k : ℕ) :
    MeasurePreserving (partialSumEquiv k) volume volume := by
  induction k with
  | zero =>
    have hid : (partialSumEquiv 0 : (Fin 0 → ℝ) → (Fin 0 → ℝ)) = id := by
      funext x i
      exact Fin.elim0 i
    rw [hid]
    exact MeasurePreserving.id _
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)
    have he : MeasurePreserving e volume ((volume : Measure ℝ).prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)
    have hshear : MeasurePreserving
        (fun p : ℝ × (Fin k → ℝ) ↦ (p.1 + ∑ j : Fin k, p.2 j, p.2))
        ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) :=
      measurePreserving_shear (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
    have hprod : MeasurePreserving (Prod.map id (partialSumEquiv k))
        ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) :=
      (MeasurePreserving.id volume).prod ih
    have hcomp : (partialSumEquiv (k + 1) : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)) =
        e.symm ∘ Prod.map id (partialSumEquiv k) ∘
          (fun p : ℝ × (Fin k → ℝ) ↦ (p.1 + ∑ j : Fin k, p.2 j, p.2)) ∘ e := by
      funext w j
      simp only [Function.comp_apply, Prod.map_apply, id_eq, e,
        MeasurableEquiv.piFinSuccAbove_apply, MeasurableEquiv.piFinSuccAbove_symm_apply]
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp only [partialSumEquiv_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
          Equiv.coe_fn_symm_mk, Fin.insertNth_apply_same, Fin.removeNth_apply, Fin.succAbove_last]
        rw [show Finset.univ.filter (· ≤ Fin.last k) = Finset.univ from
          Finset.filter_true_of_mem fun l _ ↦ Fin.le_last l, Fin.sum_univ_castSucc, add_comm]
      · simp only [partialSumEquiv_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
          Equiv.coe_fn_symm_mk]
        have hsucc : (Fin.last k).succAbove i = i.castSucc := by simp
        rw [← hsucc, Fin.insertNth_apply_succAbove, hsucc]
        have hfilt : Finset.univ.filter (· ≤ i.castSucc) =
            (Finset.univ.filter (· ≤ i)).map ⟨Fin.castSucc, Fin.castSucc_injective k⟩ := by
          ext l
          refine Fin.lastCases ?_ (fun m ↦ ?_) l
          · simp [(Fin.castSucc_lt_last i).not_ge]
          · simp [Fin.castSucc_le_castSucc_iff]
        rw [hfilt, Finset.sum_map]
        simp [Fin.init]
    rw [hcomp]
    exact he.symm.comp (hprod.comp (hshear.comp he))

private def openSimplex (k : ℕ) (t : ℝ) : Set (Fin k → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ ∑ i, x i < t}

private lemma measurableSet_openSimplex (k : ℕ) (t : ℝ) :
    MeasurableSet (openSimplex k t) := by
  have h1 : MeasurableSet {x : Fin k → ℝ | ∀ i, 0 < x i} := by
    simpa [Set.ofPred_forall] using
      MeasurableSet.iInter fun i : Fin k ↦ measurableSet_lt measurable_const (measurable_pi_apply i)
  have h2 : MeasurableSet {x : Fin k → ℝ | ∑ i, x i < t} :=
    measurableSet_lt (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) measurable_const
  exact h1.inter h2

private lemma openSimplex_subset_closedSimplex (k : ℕ) (t : ℝ) :
    openSimplex k t ⊆ closedSimplex k t :=
  fun _ hx ↦ mem_closedSimplex_iff.2 ⟨fun i ↦ (hx.1 i).le, hx.2.le⟩

private lemma openSimplex_ae_eq_closedSimplex (k : ℕ) {t : ℝ} (ht : 0 < t) :
    openSimplex k t =ᵐ[volume] closedSimplex k t := by
  have hdiff : closedSimplex k t \ openSimplex k t ⊆
      (⋃ i : Fin k, {x : Fin k → ℝ | x i = 0}) ∪ {x : Fin k → ℝ | ∑ i, x i = t} := by
    intro x hx
    rcases hx with ⟨hcl, hnot⟩
    rcases mem_closedSimplex_iff.1 hcl with ⟨hge, hsum⟩
    by_cases hall : ∀ i, 0 < x i
    · refine Or.inr ?_
      have hnotlt : ¬ ∑ i, x i < t := fun hlt ↦ hnot ⟨hall, hlt⟩
      exact le_antisymm hsum (not_lt.1 hnotlt)
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      exact Or.inl (mem_iUnion.2 ⟨i, le_antisymm hi (hge i)⟩)
  have hnull_coord (i : Fin k) : volume {x : Fin k → ℝ | x i = 0} = 0 := by
    cases k with
    | zero => exact Fin.elim0 i
    | succ k =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i
      have hmp : MeasurePreserving e volume ((volume : Measure ℝ).prod volume) :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i
      have hpre : e ⁻¹' (({0} : Set ℝ) ×ˢ Set.univ) = {x : Fin (k + 1) → ℝ | x i = 0} := by
        ext x
        simp [e]
      have hprod_meas : MeasurableSet (({0} : Set ℝ) ×ˢ (Set.univ : Set (Fin k → ℝ))) :=
        (measurableSet_singleton 0).prod MeasurableSet.univ
      rw [← hpre, hmp.measure_preimage hprod_meas.nullMeasurableSet, Measure.prod_prod,
        Real.volume_singleton, zero_mul]
  have hnull_sum : volume {x : Fin k → ℝ | ∑ i, x i = t} = 0 := by
    cases k with
    | zero =>
      have hempty : {x : Fin 0 → ℝ | ∑ i : Fin 0, x i = t} = ∅ := by
        ext x
        simp [ht.ne]
      rw [hempty, measure_empty]
    | succ k =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
      have hmp : MeasurePreserving e.symm ((volume : Measure ℝ).prod volume) volume :=
        (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm
      have hmeas : MeasurableSet {x : Fin (k + 1) → ℝ | ∑ i, x i = t} :=
        measurableSet_eq_fun (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
          measurable_const
      rw [← hmp.measure_preimage hmeas.nullMeasurableSet,
        Measure.prod_apply_symm (e.symm.measurable hmeas)]
      refine (lintegral_congr fun y ↦ ?_).trans lintegral_zero
      have hsec : (fun u : ℝ ↦ (u, y)) ⁻¹' (e.symm ⁻¹' {x : Fin (k + 1) → ℝ | ∑ i, x i = t}) =
          {t - ∑ i : Fin k, y i} := by
        ext u
        simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff, e,
          MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply, Fin.insertNth_zero,
          Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, cast_eq]
        constructor <;> intro h <;> linarith
      rw [hsec, Real.volume_singleton]
  have hnull : volume (closedSimplex k t \ openSimplex k t) = 0 := by
    refine measure_mono_null hdiff (measure_union_null ?_ hnull_sum)
    exact measure_iUnion_null hnull_coord
  have hzero : volume (openSimplex k t \ closedSimplex k t) = 0 := by
    rw [Set.sdiff_eq_empty.2 (openSimplex_subset_closedSimplex k t), measure_empty]
  exact ae_eq_set.2 ⟨hzero, hnull⟩

private lemma preimage_partialSumEquiv_orderedSimplex (k : ℕ) {t : ℝ} (ht : 0 < t) :
    (partialSumEquiv k) ⁻¹' orderedSimplex k t = openSimplex k t := by
  ext x
  simp only [mem_preimage, mem_orderedSimplex_iff, openSimplex, mem_ofPred_eq]
  constructor
  · rintro ⟨hmono, hIoo⟩
    have hpos : ∀ i : Fin k, 0 < x i := by
      intro i
      have hxi : x i = (partialSumEquiv k).symm (partialSumEquiv k x) i := by
        rw [(partialSumEquiv k).symm_apply_apply]
      rw [hxi, partialSumEquiv_symm_apply]
      split_ifs with h0
      · exact (hIoo i).1
      · have hlt_idx : (⟨i.1 - 1, by omega⟩ : Fin k) < i := by
          change i.1 - 1 < i.1
          omega
        exact sub_pos.2 (hmono hlt_idx)
    refine ⟨hpos, ?_⟩
    cases k with
    | zero => simpa using ht
    | succ k =>
      have hlast := (hIoo (Fin.last k)).2
      rw [partialSumEquiv_apply, show Finset.univ.filter (· ≤ Fin.last k) = Finset.univ from
        Finset.filter_true_of_mem fun j _ ↦ Fin.le_last j] at hlast
      exact hlast
  · rintro ⟨hpos, hsum⟩
    refine ⟨?_, fun i ↦ ?_⟩
    · intro i j hij
      simp only [partialSumEquiv_apply]
      have hsub : Finset.univ.filter (· ≤ i) ⊆ Finset.univ.filter (· ≤ j) := fun l hl ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        exact hl.trans hij.le
      have hj_mem : j ∈ Finset.univ.filter (· ≤ j) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ j, le_rfl⟩
      have hj_not : j ∉ Finset.univ.filter (· ≤ i) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact not_le_of_gt hij
      have hsplit : ∑ l ∈ Finset.univ.filter (· ≤ j), x l =
          ∑ l ∈ Finset.univ.filter (· ≤ i), x l +
            ∑ l ∈ (Finset.univ.filter (· ≤ j)) \ (Finset.univ.filter (· ≤ i)), x l :=
        (Finset.sum_sdiff hsub).symm.trans (add_comm _ _)
      have hpos_diff :
          0 < ∑ l ∈ (Finset.univ.filter (· ≤ j)) \ (Finset.univ.filter (· ≤ i)), x l :=
        lt_of_lt_of_le (hpos j) (Finset.single_le_sum (fun l _ ↦ (hpos l).le)
          (Finset.mem_sdiff.2 ⟨hj_mem, hj_not⟩))
      linarith
    · simp only [partialSumEquiv_apply, mem_Ioo]
      refine ⟨?_, ?_⟩
      · exact lt_of_lt_of_le (hpos i) (Finset.single_le_sum (fun l _ ↦ (hpos l).le)
          (Finset.mem_filter.2 ⟨Finset.mem_univ i, le_rfl⟩))
      · exact lt_of_le_of_lt (Finset.sum_le_univ_sum_of_nonneg fun l ↦ (hpos l).le) hsum

private lemma map_partialSumEquiv_simplexUniformMeasure (k : ℕ) {t : ℝ} (ht : 0 < t) :
    (simplexUniformMeasure k t).map (partialSumEquiv k) =
      volume.withDensity ((orderedSimplex k t).indicator
        fun _ ↦ ENNReal.ofReal ((k.factorial : ℝ) / t ^ k)) := by
  have hmp := measurePreserving_partialSumEquiv k
  have hmeas := (partialSumEquiv k).measurable
  rw [simplexUniformMeasure_def, Measure.map_smul _ hmeas.aemeasurable,
    Measure.restrict_congr_set (openSimplex_ae_eq_closedSimplex k ht).symm,
    ← preimage_partialSumEquiv_orderedSimplex k ht,
    ← Measure.restrict_map hmeas (measurableSet_orderedSimplex k t), hmp.map_eq,
    withDensity_indicator (measurableSet_orderedSimplex k t), withDensity_const]

end ProbabilityTheory

end OrderedSimplexAndPartialSum

/-! ### Conditional Simplex Uniformity and Order-Statistic Laws for Poisson Arrivals -/

section ConditionalOrderStatistics

namespace TauCeti.Probability.IsPoissonRandomMeasure

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure ℝ≥0} {r : ℝ≥0}

private lemma cond_poissonCountNat_eq_cond_renewalCountNat
    (h : IsPoissonRandomMeasure P N ((r : ℝ≥0∞) • nnvolume)) (hr : 0 < r) (t : ℝ≥0) (k : ℕ) :
    P[| {ω | poissonCountNat N t ω = k}] =
      P[| {ω | renewalCountNat (fun n ω' ↦ (N ω').interarrivalTime n) t ω = k}] := by
  have hset : {ω | poissonCountNat N t ω = k} =ᵐ[P]
      {ω | renewalCountNat (fun n ω' ↦ (N ω').interarrivalTime n) t ω = k} := by
    filter_upwards [h.ae_poissonCountNat_eq_renewalCountNat hr t] with ω hω
    simp [hω]
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, measure_congr hset,
    Measure.restrict_congr_set hset]

/-- **Conditional simplex uniformity of Poisson interarrival times.** Given $N([0, t]) = k$
($r > 0$, $t > 0$), the first $k$ interarrival times $(\Delta_0(N), \dots, \Delta_{k-1}(N))$ have
the uniform law `simplexUniformMeasure k t` on the closed $k$-simplex $\Delta_k(t)$. -/
theorem cond_interarrival_eq_simplexUniform
    (h : IsPoissonRandomMeasure P N ((r : ℝ≥0∞) • nnvolume)) (hr : 0 < r) {t : ℝ≥0}
    (ht : 0 < t) (k : ℕ) :
    HasLaw (fun ω (i : Fin k) ↦ ((N ω).interarrivalTime i.1 : ℝ))
      (ProbabilityTheory.simplexUniformMeasure k t)
      (P[| {ω | poissonCountNat N t ω = k}]) := by
  have h' : IsPoissonRandomMeasure P N (ENNReal.ofReal (r : ℝ) • nnvolume) :=
    smul_nnvolume_eq_ofReal r ▸ h
  rw [cond_poissonCountNat_eq_cond_renewalCountNat h hr t k]
  exact TauCeti.Probability.cond_interarrival_eq_simplexUniform
    (fun n ↦ (Measure.measurable_interarrivalTime n).comp h.measurable)
    (h'.iIndepFun_interarrivalTime (NNReal.coe_pos.2 hr))
    (h'.hasLaw_coe_interarrivalTime (NNReal.coe_pos.2 hr)) ht k

/-- **Conditional ordered-simplex density of Poisson occurrence times.** Given $N([0, t]) = k$
($r > 0$, $t > 0$), the first $k$ occurrence times $(\tau_0(N), \dots, \tau_{k-1}(N))$ have
constant Lebesgue density $k! / t^k$ on the open ordered simplex `orderedSimplex k t`. -/
theorem cond_occurrenceTime_eq_withDensity
    (h : IsPoissonRandomMeasure P N ((r : ℝ≥0∞) • nnvolume)) (hr : 0 < r) {t : ℝ≥0}
    (ht : 0 < t) (k : ℕ) :
    HasLaw (fun ω (i : Fin k) ↦ ((N ω).occurrenceTime i.1).toReal)
      (volume.withDensity ((orderedSimplex k t).indicator
        fun _ ↦ ENNReal.ofReal ((k.factorial : ℝ) / (t : ℝ) ^ k)))
      (P[| {ω | poissonCountNat N t ω = k}]) := by
  have hgap := h.cond_interarrival_eq_simplexUniform hr ht k
  have hpush := (hasLaw_map (P := simplexUniformMeasure k t) (X := partialSumEquiv k)
    (partialSumEquiv k).measurable.aemeasurable).comp hgap
  rw [map_partialSumEquiv_simplexUniformMeasure k (NNReal.coe_pos.2 ht)] at hpush
  refine hpush.congr ?_
  have hfin : ∀ᵐ ω ∂(P[| {ω | poissonCountNat N t ω = k}]),
      ∀ n, (N ω).occurrenceTime n < ∞ := by
    rw [ProbabilityTheory.cond]
    exact Measure.ae_smul_measure
      (ae_restrict_of_ae ((h.ae_forall_occurrenceTime_pos_lt_top hr).mono
        fun _ hω n ↦ (hω n).2)) _
  filter_upwards [hfin] with ω hω
  funext i
  simp only [Function.comp_apply, partialSumEquiv_apply]
  have hsum_nn : ∑ j ∈ Finset.univ.filter (· ≤ i), (N ω).interarrivalTime j.1 =
      ((N ω).occurrenceTime i.1).toNNReal := by
    have hsum_eq : ∑ j ∈ Finset.univ.filter (· ≤ i), (N ω).interarrivalTime j.1 =
        ∑ m ∈ Finset.range (i.1 + 1), (N ω).interarrivalTime m := by
      refine Finset.sum_nbij (fun j : Fin k ↦ j.1) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val] at hj
        exact Finset.mem_range.2 (Nat.lt_succ_of_le hj)
      · have hm' : m < i.1 + 1 := Finset.mem_range.1 hm
        refine ⟨⟨m, by omega⟩, ?_, rfl⟩
        exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,
          Fin.le_iff_val_le_val.2 (by dsimp only; omega)⟩)
    rw [hsum_eq]
    exact Measure.sum_range_interarrivalTime (hω i.1).ne
  rw [← NNReal.coe_sum, hsum_nn, ENNReal.coe_toNNReal_eq_toReal]

/-- **Conditional order-statistic representation on $[0, 1]$.** Given $N([0, 1]) = k$ ($r > 0$),
the first $k$ occurrence times $(\tau_0(N), \dots, \tau_{k-1}(N))$ have the same joint law as the
order statistics of $k$ i.i.d.\ $\mathrm{Unif}(0, 1)$ random variables. -/
theorem cond_occurrenceTime_unit_eq_orderStatistic
    (h : IsPoissonRandomMeasure P N ((r : ℝ≥0∞) • nnvolume)) (hr : 0 < r) (k : ℕ) :
    HasLaw (fun ω (i : Fin k) ↦ ((N ω).occurrenceTime i.1).toReal)
      ((Measure.pi fun _ : Fin k ↦ uniformMeasure 0 1).map (fun x i ↦ orderStatistic i x))
      (P[| {ω | poissonCountNat N 1 ω = k}]) := by
  have hdens := h.cond_occurrenceTime_eq_withDensity hr zero_lt_one k
  rw [map_orderStatistics_pi_uniformMeasure k]
  simpa only [orderedSimplex_def, NNReal.coe_one, one_pow, div_one,
    ENNReal.ofReal_natCast] using hdens

end TauCeti.Probability.IsPoissonRandomMeasure

end ConditionalOrderStatistics

/-! ### Last Occurrence Time Before `t` -/

section LastOccurrenceBefore

namespace ProbabilityTheory

/-- The last occurrence time of $N$ in $[0, t]$, equal to $0$ when $N([0, t]) = 0$ and to
$\tau_{N([0, t]) - 1}(N)$ otherwise. -/
def lastOccurrenceBefore {Ω : Type*} (N : Ω → Measure ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if poissonCountNat N t ω = 0 then 0 else ((N ω).occurrenceTime (poissonCountNat N t ω - 1)).toReal

/-- Defining equation for `ProbabilityTheory.lastOccurrenceBefore`. -/
theorem lastOccurrenceBefore_def {Ω : Type*} (N : Ω → Measure ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    lastOccurrenceBefore N t ω =
      if poissonCountNat N t ω = 0 then 0
      else ((N ω).occurrenceTime (poissonCountNat N t ω - 1)).toReal := (rfl)

/-- For a measurable random measure $N$, `lastOccurrenceBefore N t` is measurable. -/
@[fun_prop]
theorem measurable_lastOccurrenceBefore {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Measure ℝ≥0}
    (hN : Measurable N) (t : ℝ≥0) :
    Measurable (lastOccurrenceBefore N t) := by
  have hcount : Measurable (poissonCountNat N t) := measurable_poissonCountNat hN t
  have hzero : MeasurableSet {ω | poissonCountNat N t ω = 0} :=
    hcount (measurableSet_singleton 0)
  have hidx : Measurable fun ω ↦ ((N ω).occurrenceTime (poissonCountNat N t ω - 1)).toReal := by
    have hpair : Measurable fun p : ℕ × Ω ↦ ((N p.2).occurrenceTime p.1).toReal :=
      measurable_from_prod_countable_right fun n ↦
        ((Measure.measurable_occurrenceTime n).comp hN).ennreal_toReal
    exact hpair.comp ((measurable_of_countable (fun n : ℕ ↦ n - 1)).comp hcount |>.prodMk
      measurable_id)
  exact Measurable.ite hzero measurable_const hidx

end ProbabilityTheory

namespace TauCeti.Probability.IsPoissonRandomMeasure

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure ℝ≥0} {r : ℝ≥0}

/-- Almost surely, the last occurrence time in $[0, t]$ belongs to $[0, t]$. -/
theorem ae_lastOccurrenceBefore_mem_Icc
    (h : IsPoissonRandomMeasure P N ((r : ℝ≥0∞) • nnvolume)) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, lastOccurrenceBefore N t ω ∈ Set.Icc (0 : ℝ) (t : ℝ) := by
  have : IsLocallyFiniteMeasure ((r : ℝ≥0∞) • nnvolume) :=
    nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  filter_upwards [h.ae_isLocallyFiniteMeasure,
    h.ae_natCast_natFloor_eq measurableSet_Iic measure_Iic_lt_top] with ω hlf hnat
  have : IsLocallyFiniteMeasure (N ω) := hlf
  rw [lastOccurrenceBefore_def]
  split_ifs with h0
  · exact ⟨le_rfl, t.coe_nonneg⟩
  · have hpos : 1 ≤ poissonCountNat N t ω := Nat.one_le_iff_ne_zero.2 h0
    have hle_cnt : ((poissonCountNat N t ω - 1 + 1 : ℕ) : ℝ≥0∞) ≤ N ω (Set.Iic t) := by
      rw [Nat.sub_add_cancel hpos, poissonCountNat_def, hnat]
    have hle_occ : (N ω).occurrenceTime (poissonCountNat N t ω - 1) ≤ (t : ℝ≥0∞) := by
      rw [Measure.occurrenceTime_le_iff]
      simpa only [Nat.cast_add, Nat.cast_one] using hle_cnt
    exact ⟨ENNReal.toReal_nonneg,
      (ENNReal.toReal_mono ENNReal.coe_ne_top hle_occ).trans_eq (ENNReal.coe_toReal t)⟩

/-- Given $N([0, t]) = 0$ ($r > 0$, $t > 0$), the last occurrence time in $[0, t]$ is
deterministically $0$. -/
theorem cond_lastOccurrenceBefore_zero
    (h : IsPoissonRandomMeasure P N ((r : ℝ≥0∞) • nnvolume)) (hr : 0 < r) {t : ℝ≥0}
    (ht : 0 < t) :
    HasLaw (lastOccurrenceBefore N t) (Measure.dirac 0)
      (P[| {ω | poissonCountNat N t ω = 0}]) := by
  have := h.isProbabilityMeasure
  have := cond_isProbabilityMeasure (h.measure_poissonCountNat_eq_pos hr ht 0).ne'
  refine hasLaw_dirac_of_ae_eq ?_
  filter_upwards [ae_cond_mem ((measurable_poissonCountNat h.measurable t)
    (measurableSet_singleton 0))] with ω hω
  have hω0 : poissonCountNat N t ω = 0 := hω
  simp [lastOccurrenceBefore_def, hω0]

private lemma map_last_orderedSimplex_withDensity {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) :
    (volume.withDensity ((orderedSimplex k t).indicator
      fun _ ↦ ENNReal.ofReal ((k.factorial : ℝ) / t ^ k))).map
        (fun y : Fin k → ℝ ↦ y ⟨k - 1, by omega⟩) =
      volume.withDensity ((Set.Ioo 0 t).indicator
        fun τ ↦ ENNReal.ofReal ((k : ℝ) * τ ^ (k - 1) / t ^ k)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk)
  have hlast_eq : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by
    apply Fin.ext
    change m + 1 - 1 = m
    omega
  have hsub_eq : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  simp_rw [hlast_eq]
  rw [hsub_eq]
  have hmeas_eval : Measurable (fun y : Fin (m + 1) → ℝ ↦ y (Fin.last m)) :=
    measurable_pi_apply (Fin.last m)
  have hdens_meas : Measurable ((Set.Ioo 0 t).indicator
      fun τ ↦ ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * τ ^ m / t ^ (m + 1))) :=
    (by fun_prop : Measurable fun τ : ℝ ↦
      ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * τ ^ m / t ^ (m + 1))).indicator measurableSet_Ioo
  ext B hB
  rw [Measure.map_apply hmeas_eval hB, withDensity_apply _ (hmeas_eval hB),
    withDensity_apply _ hB, lintegral_indicator (measurableSet_orderedSimplex (m + 1) t),
    setLIntegral_const, Measure.restrict_apply (measurableSet_orderedSimplex (m + 1) t)]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)
  have hmp : MeasurePreserving e.symm ((volume : Measure ℝ).prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)).symm
  have hset_meas : MeasurableSet
      (orderedSimplex (m + 1) t ∩ (fun y : Fin (m + 1) → ℝ ↦ y (Fin.last m)) ⁻¹' B) :=
    (measurableSet_orderedSimplex (m + 1) t).inter (hmeas_eval hB)
  rw [← hmp.measure_preimage hset_meas.nullMeasurableSet,
    Measure.prod_apply (e.symm.measurable hset_meas)]
  have hfiber (τ : ℝ) :
      volume (Prod.mk τ ⁻¹' (e.symm ⁻¹' (orderedSimplex (m + 1) t ∩
        (fun y : Fin (m + 1) → ℝ ↦ y (Fin.last m)) ⁻¹' B))) =
      (B ∩ Set.Ioo 0 t).indicator (fun τ ↦ ENNReal.ofReal (τ ^ m / (m.factorial : ℝ))) τ := by
    by_cases hτ : τ ∈ B ∩ Set.Ioo 0 t
    · rw [indicator_of_mem hτ]
      have hsec : Prod.mk τ ⁻¹' (e.symm ⁻¹' (orderedSimplex (m + 1) t ∩
          (fun y : Fin (m + 1) → ℝ ↦ y (Fin.last m)) ⁻¹' B)) = orderedSimplex m τ := by
        ext z
        simp only [mem_preimage, mem_inter_iff, mem_orderedSimplex_iff, e,
          MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
          Fin.insertNth_apply_same, hτ.1, and_true]
        constructor
        · rintro ⟨hmono, hIoo⟩
          refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
          · have h1 := hmono (Fin.castSucc_lt_castSucc_iff.2 hij)
            simpa [Fin.insertNth_apply_succAbove] using h1
          · have hlt := hmono (Fin.castSucc_lt_last i)
            have h0 := (hIoo i.castSucc).1
            simp only [Fin.insertNth_apply_same] at hlt
            have hcs : (Fin.last m).succAbove i = i.castSucc := by simp
            rw [← hcs, Fin.insertNth_apply_succAbove] at hlt h0
            exact ⟨h0, hlt⟩
        · rintro ⟨hmono, hIoo⟩
          refine ⟨?_, ?_⟩
          · intro a b
            refine Fin.lastCases (fun hab ↦ (not_lt_of_ge (Fin.le_last b) hab).elim)
              (fun i ↦ ?_) a
            refine Fin.lastCases (fun _ ↦ ?_) (fun j hab ↦ ?_) b
            · have hcs : (Fin.last m).succAbove i = i.castSucc := by simp
              rw [← hcs, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
              exact (hIoo i).2
            · have hcs_i : (Fin.last m).succAbove i = i.castSucc := by simp
              have hcs_j : (Fin.last m).succAbove j = j.castSucc := by simp
              rw [← hcs_i, ← hcs_j, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
              exact hmono (Fin.castSucc_lt_castSucc_iff.1 hab)
          · intro a
            refine Fin.lastCases ?_ (fun i ↦ ?_) a
            · rw [Fin.insertNth_apply_same]; exact hτ.2
            · have hcs : (Fin.last m).succAbove i = i.castSucc := by simp
              rw [← hcs, Fin.insertNth_apply_succAbove]
              exact ⟨(hIoo i).1, (hIoo i).2.trans hτ.2.2⟩
      rw [hsec]
      have hvol_ord : volume (orderedSimplex m τ) = ENNReal.ofReal (τ ^ m / (m.factorial : ℝ)) := by
        rw [← (measurePreserving_partialSumEquiv m).measure_preimage
          (measurableSet_orderedSimplex m τ).nullMeasurableSet,
          preimage_partialSumEquiv_orderedSimplex m hτ.2.1,
          measure_congr (openSimplex_ae_eq_closedSimplex m hτ.2.1),
          volume_closedSimplex hτ.2.1.le]
      exact hvol_ord
    · rw [indicator_of_notMem hτ]
      have hsec : Prod.mk τ ⁻¹' (e.symm ⁻¹' (orderedSimplex (m + 1) t ∩
          (fun y : Fin (m + 1) → ℝ ↦ y (Fin.last m)) ⁻¹' B)) = ∅ := by
        ext z
        simp only [mem_preimage, mem_inter_iff, mem_orderedSimplex_iff, mem_empty_iff_false,
          iff_false, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
          Fin.insertNth_apply_same]
        rintro ⟨⟨_, hIoo⟩, hBτ⟩
        have hτIoo := hIoo (Fin.last m)
        rw [Fin.insertNth_apply_same] at hτIoo
        exact hτ ⟨hBτ, hτIoo⟩
      rw [hsec, measure_empty]
  simp_rw [hfiber]
  rw [lintegral_indicator (hB.inter measurableSet_Ioo), ← lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top, lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, Set.inter_comm]
  refine setLIntegral_congr_fun (measurableSet_Ioo.inter hB) fun τ hτ ↦ ?_
  have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  rw [← ENNReal.ofReal_mul (div_nonneg (Nat.cast_nonneg _) (pow_nonneg ht.le _))]
  congr 1
  rw [hfac]
  field_simp

/-- **Conditional density of the last occurrence time before $t$.** Given $N([0, t]) = k$ with
$k \ge 1$, $r > 0$, $t > 0$, `lastOccurrenceBefore N t` has Lebesgue density
$\tau \mapsto k\,\tau^{k - 1} / t^k$ on $(0, t)$. -/
theorem cond_lastOccurrenceBefore_eq_withDensity
    (h : IsPoissonRandomMeasure P N ((r : ℝ≥0∞) • nnvolume)) (hr : 0 < r) {t : ℝ≥0}
    (ht : 0 < t) {k : ℕ} (hk : 1 ≤ k) :
    HasLaw (lastOccurrenceBefore N t)
      (volume.withDensity ((Set.Ioo 0 (t : ℝ)).indicator
        fun τ ↦ ENNReal.ofReal ((k : ℝ) * τ ^ (k - 1) / (t : ℝ) ^ k)))
      (P[| {ω | poissonCountNat N t ω = k}]) := by
  have hord := h.cond_occurrenceTime_eq_withDensity hr ht k
  let hidx : Fin k := ⟨k - 1, by omega⟩
  have hpush := (hasLaw_map (X := fun y : Fin k → ℝ ↦ y hidx)
    (measurable_pi_apply hidx).aemeasurable).comp hord
  have hmap := map_last_orderedSimplex_withDensity hk (NNReal.coe_pos.2 ht)
  change (volume.withDensity ((orderedSimplex k (t : ℝ)).indicator
      fun _ ↦ ENNReal.ofReal ((k.factorial : ℝ) / (t : ℝ) ^ k))).map
        (fun y : Fin k → ℝ ↦ y hidx) = _ at hmap
  rw [hmap] at hpush
  refine hpush.congr ?_
  filter_upwards [ae_cond_mem ((measurable_poissonCountNat h.measurable t)
    (measurableSet_singleton k))] with ω hω
  have hωk : poissonCountNat N t ω = k := hω
  have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.1 hk
  simp [Function.comp_apply, lastOccurrenceBefore_def, hωk, hk0, hidx]

/-- **Maximum-of-uniforms identity at $t = 1$.** Given $N([0, 1]) = k$ with $k \ge 1$ and $r > 0$,
`lastOccurrenceBefore N 1` has the same law as the maximum of $k$ i.i.d.\ $\mathrm{Unif}(0, 1)$
random variables. -/
theorem cond_lastOccurrenceBefore_unit_eq_max_uniform
    (h : IsPoissonRandomMeasure P N ((r : ℝ≥0∞) • nnvolume)) (hr : 0 < r) {k : ℕ} (hk : 1 ≤ k) :
    HasLaw (lastOccurrenceBefore N 1)
      ((Measure.pi fun _ : Fin k ↦ uniformMeasure 0 1).map
        (fun x : Fin k → ℝ ↦
          Finset.univ.sup' (by rw [Finset.univ_nonempty_iff]; exact ⟨⟨0, hk⟩⟩) x))
      (P[| {ω | poissonCountNat N 1 ω = k}]) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk)
  have hord := h.cond_occurrenceTime_unit_eq_orderStatistic hr (m + 1)
  have hpush := (hasLaw_map (X := fun y : Fin (m + 1) → ℝ ↦ y (Fin.last m))
    (measurable_pi_apply (Fin.last m)).aemeasurable).comp hord
  have hmap : ((Measure.pi fun _ : Fin (m + 1) ↦ uniformMeasure 0 1).map
      (fun x i ↦ orderStatistic i x)).map (fun y : Fin (m + 1) → ℝ ↦ y (Fin.last m)) =
      (Measure.pi fun _ : Fin (m + 1) ↦ uniformMeasure 0 1).map
        (fun x : Fin (m + 1) → ℝ ↦
          Finset.univ.sup' (by rw [Finset.univ_nonempty_iff]; exact ⟨⟨0, hk⟩⟩) x) := by
    rw [Measure.map_map (measurable_pi_apply (Fin.last m)) (by fun_prop)]
    congr 1
    funext x
    exact orderStatistic_last x
  rw [hmap] at hpush
  refine hpush.congr ?_
  filter_upwards [ae_cond_mem ((measurable_poissonCountNat h.measurable 1)
    (measurableSet_singleton (m + 1)))] with ω hω
  have hωm : poissonCountNat N 1 ω = m + 1 := hω
  simp [Function.comp_apply, lastOccurrenceBefore_def, hωm]

/-- **Unconditional law of the last occurrence time before $t$.** For a homogeneous Poisson random
measure of rate $r > 0$ and horizon $t > 0$, `lastOccurrenceBefore N t` has the mixed atom–density
law $e^{-rt}\,\delta_0 + r\,e^{-r(t - \tau)}\,\mathbf{1}_{(0, t)}(\tau)\,d\tau$. -/
theorem hasLaw_lastOccurrenceBefore
    (h : IsPoissonRandomMeasure P N ((r : ℝ≥0∞) • nnvolume)) (hr : 0 < r) {t : ℝ≥0}
    (ht : 0 < t) :
    HasLaw (lastOccurrenceBefore N t)
      (ENNReal.ofReal (Real.exp (-((r : ℝ) * t))) • Measure.dirac 0 +
        volume.withDensity ((Set.Ioo 0 (t : ℝ)).indicator
          fun τ ↦ ENNReal.ofReal ((r : ℝ) * Real.exp (-((r : ℝ) * ((t : ℝ) - τ)))))) P := by
  have := h.isProbabilityMeasure
  have hL_meas : Measurable (lastOccurrenceBefore N t) :=
    measurable_lastOccurrenceBefore h.measurable t
  have hN_meas : Measurable (poissonCountNat N t) := measurable_poissonCountNat h.measurable t
  refine ⟨hL_meas.aemeasurable, ?_⟩
  let A : ℕ → Set Ω := fun k ↦ {ω | poissonCountNat N t ω = k}
  have hA_meas (k : ℕ) : MeasurableSet (A k) := hN_meas (measurableSet_singleton k)
  have hA_disj : Pairwise (Disjoint on A) := fun i j hij ↦
    disjoint_left.2 fun ω hi hj ↦ hij (hi.symm.trans hj)
  have hA_univ : ⋃ k : ℕ, A k = Set.univ := by
    ext ω; simp [A]
  have hdecomp : P = Measure.sum fun k : ℕ ↦ P.restrict (A k) := by
    rw [← Measure.restrict_iUnion hA_disj hA_meas, hA_univ, Measure.restrict_univ]
  have hpiece (k : ℕ) : (P.restrict (A k)).map (lastOccurrenceBefore N t) =
      P (A k) • (P[| A k]).map (lastOccurrenceBefore N t) := by
    have hpos : P (A k) ≠ 0 := (h.measure_poissonCountNat_eq_pos hr ht k).ne'
    rw [ProbabilityTheory.cond, Measure.map_smul _ hL_meas.aemeasurable, smul_smul,
      ENNReal.mul_inv_cancel hpos (measure_ne_top P _), one_smul]
  have hzero_term : (P.restrict (A 0)).map (lastOccurrenceBefore N t) =
      ENNReal.ofReal (Real.exp (-((r : ℝ) * t))) • Measure.dirac 0 := by
    rw [hpiece 0, (h.cond_lastOccurrenceBefore_zero hr ht).map_eq,
      h.measure_poissonCountNat_eq t 0]
    simp
  have hsucc_term (m : ℕ) : (P.restrict (A (m + 1))).map (lastOccurrenceBefore N t) =
      volume.withDensity ((Set.Ioo 0 (t : ℝ)).indicator fun τ ↦
        ENNReal.ofReal ((r : ℝ) * Real.exp (-((r : ℝ) * (t : ℝ))) *
          (((r : ℝ) * τ) ^ m / (m.factorial : ℝ)))) := by
    rw [hpiece (m + 1),
      (h.cond_lastOccurrenceBefore_eq_withDensity hr ht (Nat.succ_pos m)).map_eq,
      h.measure_poissonCountNat_eq t (m + 1), ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    funext τ
    by_cases hτ : τ ∈ Set.Ioo 0 (t : ℝ)
    · rw [Pi.smul_apply, smul_eq_mul, indicator_of_mem hτ, indicator_of_mem hτ]
      have ht' : 0 < (t : ℝ) := NNReal.coe_pos.2 ht
      have hr' : 0 < (r : ℝ) := NNReal.coe_pos.2 hr
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hpow : ((r : ℝ) * (t : ℝ)) ^ (m + 1) = (r : ℝ) * (r : ℝ) ^ m * (t : ℝ) ^ (m + 1) := by
        rw [mul_pow, pow_succ]; ring
      have hτpow : ((r : ℝ) * τ) ^ m = (r : ℝ) ^ m * τ ^ m := mul_pow _ _ _
      have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
      have hmf_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
      have ht_ne : (t : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero _ ht'.ne'
      have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      rw [hsub, hfac, hpow, hτpow]
      field_simp
    · simp [hτ]
  have hsum_dens : (Measure.sum fun m : ℕ ↦ (P.restrict (A (m + 1))).map
        (lastOccurrenceBefore N t)) =
      volume.withDensity ((Set.Ioo 0 (t : ℝ)).indicator
        fun τ ↦ ENNReal.ofReal ((r : ℝ) * Real.exp (-((r : ℝ) * ((t : ℝ) - τ))))) := by
    simp_rw [hsucc_term]
    ext B hB
    rw [Measure.sum_apply _ hB, withDensity_apply _ hB]
    have hterm_meas (m : ℕ) : Measurable ((Set.Ioo 0 (t : ℝ)).indicator fun τ ↦
        ENNReal.ofReal ((r : ℝ) * Real.exp (-((r : ℝ) * (t : ℝ))) *
          (((r : ℝ) * τ) ^ m / (m.factorial : ℝ)))) :=
      (by fun_prop : Measurable fun τ : ℝ ↦
        ENNReal.ofReal ((r : ℝ) * Real.exp (-((r : ℝ) * (t : ℝ))) *
          (((r : ℝ) * τ) ^ m / (m.factorial : ℝ)))).indicator measurableSet_Ioo
    simp_rw [withDensity_apply _ hB]
    rw [← lintegral_tsum fun m ↦ (hterm_meas m).aemeasurable]
    refine setLIntegral_congr_fun hB fun τ _ ↦ ?_
    by_cases hτ : τ ∈ Set.Ioo 0 (t : ℝ)
    · rw [indicator_of_mem hτ]
      simp_rw [indicator_of_mem hτ]
      have hhasSum : HasSum (fun m : ℕ ↦ (r : ℝ) * Real.exp (-((r : ℝ) * (t : ℝ))) *
          (((r : ℝ) * τ) ^ m / (m.factorial : ℝ)))
          ((r : ℝ) * Real.exp (-((r : ℝ) * ((t : ℝ) - τ)))) := by
        have hexp := (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * τ)).mul_left
          ((r : ℝ) * Real.exp (-((r : ℝ) * (t : ℝ))))
        rw [← Real.exp_eq_exp_ℝ, mul_assoc, ← Real.exp_add] at hexp
        have harg : -((r : ℝ) * (t : ℝ)) + (r : ℝ) * τ = -((r : ℝ) * ((t : ℝ) - τ)) := by ring
        simpa only [harg] using hexp
      have hnn (m : ℕ) : 0 ≤ (r : ℝ) * Real.exp (-((r : ℝ) * (t : ℝ))) *
          (((r : ℝ) * τ) ^ m / (m.factorial : ℝ)) := by
        have hτ0 : 0 ≤ τ := hτ.1.le
        positivity
      rw [← ENNReal.ofReal_tsum_of_nonneg hnn hhasSum.summable, hhasSum.tsum_eq]
    · simp [hτ]
  calc P.map (lastOccurrenceBefore N t)
      = (Measure.sum fun k : ℕ ↦ P.restrict (A k)).map (lastOccurrenceBefore N t) := by
          rw [← hdecomp]
    _ = Measure.sum fun k : ℕ ↦ (P.restrict (A k)).map (lastOccurrenceBefore N t) :=
          Measure.map_sum hL_meas.aemeasurable
    _ = (P.restrict (A 0)).map (lastOccurrenceBefore N t) +
          Measure.sum fun m : ℕ ↦ (P.restrict (A (m + 1))).map (lastOccurrenceBefore N t) := by
          ext B hB
          simp only [Measure.sum_apply _ hB, add_apply]
          exact tsum_eq_zero_add' CompleteLattice.summable
    _ = ENNReal.ofReal (Real.exp (-((r : ℝ) * t))) • Measure.dirac 0 +
          volume.withDensity ((Set.Ioo 0 (t : ℝ)).indicator
            fun τ ↦ ENNReal.ofReal ((r : ℝ) * Real.exp (-((r : ℝ) * ((t : ℝ) - τ))))) := by
          rw [hzero_term, hsum_dens]

end TauCeti.Probability.IsPoissonRandomMeasure

end LastOccurrenceBefore

/-! ### Canonical Domain-Authentic Witness -/

section CanonicalWitness

namespace ProbabilityTheory

/-- The constant-rate Lebesgue intensity $r\,\mathrm{Leb}_+$ on $\mathbb{R}_+$ is locally
finite (and hence $\sigma$-finite) for every $r \in \mathbb{R}_+$. -/
theorem isLocallyFiniteMeasure_smul_nnvolume (r : ℝ≥0) :
    IsLocallyFiniteMeasure ((r : ℝ≥0∞) • nnvolume) :=
  nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top

/-- For every rate $r \in \mathbb{R}_+$, the coordinate identity on the canonical Poisson law
`(r • nnvolume).poissonLaw` is a homogeneous Poisson random measure of intensity
$r\,\mathrm{Leb}_+$. -/
theorem isPoissonRandomMeasure_poissonLaw_nnvolume (r : ℝ≥0) :
    IsPoissonRandomMeasure (r • nnvolume).poissonLaw id ((r : ℝ≥0∞) • nnvolume) := by
  have hsmul : r • nnvolume = (r : ℝ≥0∞) • nnvolume := Measure.ext fun _ _ ↦ rfl
  let P := (r • nnvolume).poissonLaw
  change IsPoissonRandomMeasure P id ((r : ℝ≥0∞) • nnvolume)
  rw [← hsmul]
  exact isPoissonRandomMeasure_poissonLaw (r • nnvolume)

/-- Canonical domain-authentic witness on `(r • nnvolume).poissonLaw` ($r > 0$): the canonical
homogeneous Poisson process satisfies the conditional order-statistic law on $[0, 1]$ and the
mixed atom–density last-occurrence law on every horizon $t > 0$. -/
theorem poissonLaw_nnvolume_orderStatistics_and_lastOccurrence {r : ℝ≥0} (hr : 0 < r)
    {t : ℝ≥0} (ht : 0 < t) (k : ℕ) :
    HasLaw (fun μ (i : Fin k) ↦ (μ.occurrenceTime i.1).toReal)
      ((Measure.pi fun _ : Fin k ↦ uniformMeasure 0 1).map (fun x i ↦ orderStatistic i x))
      ((r • nnvolume).poissonLaw[| {μ | poissonCountNat id 1 μ = k}]) ∧
    HasLaw (lastOccurrenceBefore id t)
      (ENNReal.ofReal (Real.exp (-((r : ℝ) * t))) • Measure.dirac 0 +
        volume.withDensity ((Set.Ioo 0 (t : ℝ)).indicator
          fun τ ↦ ENNReal.ofReal ((r : ℝ) * Real.exp (-((r : ℝ) * ((t : ℝ) - τ))))))
      (r • nnvolume).poissonLaw :=
  ⟨(isPoissonRandomMeasure_poissonLaw_nnvolume r).cond_occurrenceTime_unit_eq_orderStatistic hr k,
    (isPoissonRandomMeasure_poissonLaw_nnvolume r).hasLaw_lastOccurrenceBefore hr ht⟩

end ProbabilityTheory

end CanonicalWitness
