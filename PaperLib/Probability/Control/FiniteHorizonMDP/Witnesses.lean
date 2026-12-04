module

public import PaperLib.Probability.Control.FiniteHorizonMDP.LinearProgramming
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Non-Vacuity and Sharpness Witnesses for Bellman Subharmonic Linear Programs

Concrete finite-state and continuous-state witnesses under standard Lean axioms accompanying
`PaperLib.Probability.Control.FiniteHorizonMDP.LinearProgramming`:

1. **Witness 1 — Unweighted Bellman LP failure and spurious greedy actions off optimal
   trajectories**: a 3-state, 2-action deterministic MDP of horizon $N = 2$ (`witness1MDP`) where
   `witness1Jhat` attains the unweighted Bellman LP optimum $J_0^\star(s_0) = 0$ at $s_0$, yet is
   strictly suboptimal at unreachable $s_2$ ($\widehat{J}_1(s_2) = -1 < 1 = J_1^\star(s_2)$) and
   induces a $\widehat{J}$-greedy policy (`witness1PiBad`) taking action $a_1$ at $(0, s_0)$ and
   $(1, s_2)$ with expected trajectory cost $2 > 0 = J_0^\star(s_0)$.
2. **Witness 2 — Continuous-state non-vacuity and Radon–Nikodym recovery under Lebesgue
   measure**: a horizon $N = 1$ continuous MDP (`witness2MDP`) on $X = [0, 1]$ and $U = [-1, 1]$
   with $\ell_0(x, u) = \frac{1}{2} u^2$, $g(x) = x$, and transition density
   $t(y \mid x, u) = 1 + u(2y - 1)$ wrt $\nu = \mathrm{Leb}|_{[0, 1]}$, giving
   $Q_0^\star(x, u) = \frac{1}{2} u^2 + \frac{1}{2} + \frac{1}{6} u$, unique minimizer
   $u^\star = -1/6$, and $J_0^\star(x) = 35/72$; a Lebesgue-null rational perturbation
   (`witness2Jpert`) remains $\nu$-weighted LP optimal and recovers the exact $Q$-function and
   greedy policies ($u^\star = -1/6$).
3. **Witness 3 — Sharpness of $T(\cdot \mid x, u) \ll \nu$ despite full open support**: a horizon
   $N = 1$ continuous MDP (`witness3MDP`) on $X = [0, 1]$ and $U = [-1, 1]$ with
   $\nu = \mathrm{Leb}|_{[0, 1]}$ (positive on nonempty open sets), $\ell_0(x, u) = u + 1$,
   $g(x) = x$, and mixture kernel $T(\cdot \mid x, u) = \frac{1+u}{2} \delta_0 + \frac{1-u}{2} \nu$.
   Although $Q_0^\star(x, u) = \frac{5}{4} + \frac{3}{4} u$ has unique minimizer $u^\star = -1$ and
   $J_0^\star(x) = 1/2$, the atom at $0$ breaks $T(\cdot \mid x_0, +1) \ll \nu$, letting
   `witness3Jsharp` attain the $\nu$-weighted LP maximum while making the constant $+1$ policy
   `witness3PiSub` greedy yet strictly suboptimal with expected cost $2 > 1/2$.

## Main declarations

- Witness 1: `witness1MDP`, `isRegularMDP_witness1MDP`, `witness1_bellmanValue_two`,
  `witness1_bellmanQ_one`, `witness1_bellmanValue_one`, `witness1_bellmanQ_zero_zero_zero`,
  `witness1_bellmanQ_zero_zero_one`, `witness1_bellmanValue_zero_zero`,
  `witness1_not_greedy_action_one`, `witness1_not_isGreedyPolicy_of_act_zero_zero_eq_one`,
  `witness1Jhat`, `witness1Jhat_isBellmanSubharmonic`, `witness1Jhat_eval_zero_eq`,
  `witness1Jhat_isGreatest_unweightedLP`, `witness1Jhat_one_two_lt`, `witness1PiBad`,
  `witness1PiBad_isGreedy`, `witness1PiBad_expectedTrajCost`, `witness1PiBad_strictly_suboptimal`.
- Unit-interval carrier: `UnitInterval`, `SymUnitInterval`, `unitIntervalZero`,
  `unitIntervalLebesgue`, `isProbabilityMeasure_unitIntervalLebesgue`,
  `unitIntervalLebesgue_pos_of_isOpen`.
- Witness 2: `witness2MDP`, `isRegularMDP_witness2MDP`, `witness2_isProbabilityMeasure`,
  `witness2_kernel_absCont`, `witness2_bellmanQ_eq`, `witness2OptAction`,
  `witness2_bellmanValue_zero`, `witness2_argmin_eq`, `witness2Jpert`,
  `witness2Jpert_isBellmanSubharmonic`, `witness2Jpert_isWeightedLPOptimal`,
  `witness2Jpert_bellmanQ_eq`, `witness2Jpert_isGreedyPolicy_iff`,
  `witness2Jpert_isGreedyPolicy_iff_eq`, `witness2OptPolicy`, `witness2OptPolicy_isGreedy_Jpert`,
  `witness2OptPolicy_expectedTrajCost`.
- Witness 3: `witness3MDP`, `isRegularMDP_witness3MDP`, `witness3_not_absCont`,
  `witness3_not_absCont_one`, `witness3_bellmanQ_eq`, `witness3OptAction`,
  `witness3_bellmanValue_zero`, `witness3_argmin_eq`, `witness3Jsharp`,
  `witness3Jsharp_isBellmanSubharmonic`, `witness3Jsharp_isWeightedLPOptimal`, `witness3PiSub`,
  `witness3PiSub_isGreedy`, `witness3PiSub_expectedTrajCost`, `witness3PiSub_strictly_suboptimal`.
-/

@[expose] public section

open MeasureTheory TopologicalSpace
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Witness 1: Unweighted Bellman LP Failure and Spurious Greedy Actions -/

section Witness1

private lemma fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ k : Fin 2, P k
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ s : Fin 3, P s
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2

/-- Stage costs $\ell_k(s, u)$ for the 3-state, 2-action deterministic witness MDP ($N = 2$). -/
def witness1StageCost : Fin 2 → Fin 3 → Fin 2 → ℝ
  | 0 => fun s u ↦ if s = 0 ∧ u = 1 then 1 else 0
  | 1 => fun s u ↦ if s = 1 ∧ u = 1 then 1 else if s = 2 ∧ u = 0 then 5 else 0

/-- Terminal cost $g = (0, 0, 1)$ for Witness 1. -/
def witness1TerminalCost : Fin 3 → ℝ := fun s ↦ if s = 2 then 1 else 0

/-- Deterministic transition map $T(\cdot \mid s, u) = \delta_{\mathrm{next}(s, u)}$ for
Witness 1. -/
def witness1NextState : Fin 3 × Fin 2 → Fin 3 :=
  fun p ↦ if p.1 = 0 then (if p.2 = 0 then 1 else 2) else p.1

/-- Genuine finite-horizon MDP on `Fin 3` and `Fin 2` ($N = 2$) for Witness 1. -/
noncomputable def witness1MDP : KernelMDP (Fin 3) (Fin 2) 2 where
  kernel := Kernel.deterministic witness1NextState Measurable.of_discrete
  isMarkovKernel := inferInstance
  stageCost := witness1StageCost
  terminalCost := witness1TerminalCost
  measurable_stageCost := fun _ _ ↦ Measurable.of_discrete
  measurable_terminalCost := Measurable.of_discrete

@[simp]
lemma witness1MDP_stageCost : witness1MDP.stageCost = witness1StageCost := rfl

@[simp]
lemma witness1MDP_terminalCost : witness1MDP.terminalCost = witness1TerminalCost := rfl

instance isRegularMDP_witness1MDP : IsRegularMDP witness1MDP where
  stageCost_continuous := fun _ _ ↦ continuous_of_discreteTopology
  kernel_setwise_continuous := fun _ _ _ ↦ continuous_of_discreteTopology
  stageCost_bounded := fun k ↦ ⟨5, fun s u ↦ by
    induction k using fin2_cases <;> induction s using fin3_cases <;>
      induction u using fin2_cases <;> simp [witness1StageCost]⟩
  terminalCost_bounded := ⟨1, fun s ↦ by
    induction s using fin3_cases <;> simp [witness1TerminalCost]⟩

private lemma integral_witness1Kernel (f : Fin 3 → ℝ) (s : Fin 3) (u : Fin 2) :
    ∫ y, f y ∂(witness1MDP.kernel (s, u)) = f (witness1NextState (s, u)) := by
  change ∫ y, f y ∂(Kernel.deterministic witness1NextState Measurable.of_discrete (s, u)) = _
  rw [Kernel.deterministic_apply]
  exact integral_dirac' f _ Measurable.of_discrete.stronglyMeasurable

private lemma sInf_range_fin2 (f : Fin 2 → ℝ) : sInf (Set.range f) = min (f 0) (f 1) := by
  have h_eq : Set.range f = {f 0, f 1} := by
    ext y; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, rfl⟩; induction u using fin2_cases <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [h_eq, csInf_pair]

/-- Exact terminal Bellman value $J_2^\star = (0, 0, 1)$ for Witness 1. -/
theorem witness1_bellmanValue_two (s : Fin 3) :
    bellmanValue witness1MDP (Fin.last 2) s = if s = 2 then 1 else 0 := by
  rw [bellmanValue_last]; rfl

/-- Exact step-1 state-action value $Q_1^\star(s, u)$ for Witness 1. -/
theorem witness1_bellmanQ_one (s : Fin 3) (u : Fin 2) :
    bellmanQ witness1MDP 1 s u =
      if s = 0 then (if u = 0 then 0 else 1)
      else if s = 1 then (if u = 0 then 0 else 1)
      else if u = 0 then 6 else 1 := by
  rw [bellmanQ_def]
  change witness1StageCost 1 s u +
    ∫ y, bellmanValue witness1MDP (Fin.last 2) y ∂(witness1MDP.kernel (s, u)) = _
  rw [integral_witness1Kernel]; simp_rw [witness1_bellmanValue_two]
  induction s using fin3_cases <;> induction u using fin2_cases <;>
    simp [witness1StageCost, witness1NextState, show (5 : ℝ) + 1 = 6 by norm_num]

/-- Exact step-1 Bellman value $J_1^\star = (0, 0, 1)$ for Witness 1. -/
@[simp]
theorem witness1_bellmanValue_one (s : Fin 3) :
    bellmanValue witness1MDP 1 s = if s = 2 then 1 else 0 := by
  rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, bellmanValue_castSucc, sInf_range_fin2]
  simp_rw [witness1_bellmanQ_one]
  induction s using fin3_cases <;> simp

/-- At $(k = 0, s_0 = 0, a_0 = 0)$, $Q_0^\star(s_0, a_0) = 0$. -/
@[simp]
theorem witness1_bellmanQ_zero_zero_zero : bellmanQ witness1MDP 0 0 0 = 0 := by
  rw [bellmanQ_def, show (0 : Fin 2).succ = (1 : Fin 3) from rfl, integral_witness1Kernel]
  simp [witness1StageCost, witness1NextState]

/-- At $(k = 0, s_0 = 0, a_1 = 1)$, $Q_0^\star(s_0, a_1) = 2$. -/
@[simp]
theorem witness1_bellmanQ_zero_zero_one : bellmanQ witness1MDP 0 0 1 = 2 := by
  rw [bellmanQ_def, show (0 : Fin 2).succ = (1 : Fin 3) from rfl, integral_witness1Kernel]
  simp [witness1StageCost, witness1NextState]; norm_num

/-- At $(k = 0, s_0 = 0)$, $J_0^\star(s_0) = 0$. -/
@[simp]
theorem witness1_bellmanValue_zero_zero : bellmanValue witness1MDP 0 0 = 0 := by
  rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, bellmanValue_castSucc, sInf_range_fin2]
  simp

/-- Action $a_1 = 1$ is not greedy for `bellmanValue witness1MDP` at $(0, s_0)$. -/
theorem witness1_not_greedy_action_one :
    (1 : Fin 2) ∉ caratheodoryArgminSet (bellmanQ witness1MDP 0) 0 := by
  rw [mem_caratheodoryArgminSet_iff, ← bellmanValue_castSucc_eq_caratheodoryMinVal]
  simp

/-- Any policy choosing $a_1 = 1$ at $(0, s_0)$ fails to be `bellmanValue`-greedy. -/
theorem witness1_not_isGreedyPolicy_of_act_zero_zero_eq_one
    (π : DetMarkovPolicy (Fin 3) (Fin 2) 2) (hπ : π.act 0 0 = 1) :
    ¬ IsBellmanGreedyPolicy witness1MDP (bellmanValue witness1MDP) π := by
  intro h_greedy
  have h_eq := (isGreedyPolicy_bellmanValue_iff witness1MDP π).mp h_greedy 0 0
  rw [hπ] at h_eq
  simp at h_eq

/-- Subharmonic tuple $\widehat{J}_{0:2}$ with $\widehat{J}_0 = (0, 0, -1)$,
$\widehat{J}_1 = (0, 0, -1)$, and $\widehat{J}_2 = (0, 0, 1)$. -/
def witness1Jhat : Fin 3 → Fin 3 → ℝ
  | 0 => fun s ↦ if s = 2 then -1 else 0
  | 1 => fun s ↦ if s = 2 then -1 else 0
  | 2 => fun s ↦ if s = 2 then 1 else 0

/-- `witness1Jhat` is Bellman subharmonic for `witness1MDP`. -/
theorem witness1Jhat_isBellmanSubharmonic : IsBellmanSubharmonic witness1MDP witness1Jhat := by
  rw [isBellmanSubharmonic_iff]
  refine ⟨fun _ ↦ Measurable.of_discrete, fun k _ _ ↦ ?_, fun s ↦ ?_, fun k s u ↦ ?_⟩
  · exact integrable_of_bounded_measurable _ Measurable.of_discrete ⟨1, fun y ↦ by
      induction k using fin3_cases <;> induction y using fin3_cases <;> simp [witness1Jhat]⟩
  · induction s using fin3_cases <;> simp [witness1Jhat, witness1TerminalCost]
  · change witness1Jhat k.castSucc s ≤ witness1StageCost k s u +
      ∫ y, witness1Jhat k.succ y ∂(witness1MDP.kernel (s, u))
    rw [integral_witness1Kernel]
    induction k using fin2_cases <;> induction s using fin3_cases <;>
      induction u using fin2_cases <;>
      simp [witness1Jhat, witness1StageCost, witness1NextState,
        show (-1 : ℝ) ≤ 5 + 1 by norm_num]

/-- `witness1Jhat` attains $0 = J_0^\star(s_0)$ at initial state $s_0$. -/
theorem witness1Jhat_eval_zero_eq : witness1Jhat 0 0 = bellmanValue witness1MDP 0 0 := by
  simp [witness1Jhat]

/-- `witness1Jhat` attains the global maximum of the unweighted Bellman LP at $s_0$. -/
theorem witness1Jhat_isGreatest_unweightedLP :
    IsGreatest {v : ℝ | ∃ J, IsBellmanSubharmonic witness1MDP J ∧ J 0 0 = v}
      (witness1Jhat 0 0) := by
  rw [witness1Jhat_eval_zero_eq]; exact isGreatest_bellmanSubharmonic_eval witness1MDP 0 0

/-- At $(1, s_2)$, `witness1Jhat` is strictly suboptimal:
$\widehat{J}_1(s_2) = -1 < 1 = J_1^\star(s_2)$. -/
theorem witness1Jhat_one_two_lt : witness1Jhat 1 2 < bellmanValue witness1MDP 1 2 := by
  simp [witness1Jhat]

/-- Policy `witness1PiBad` taking action $1$ at $(0, s_0)$ and $(1, s_2)$, and $0$ at $(1, s_0)$,
$(1, s_1)$. -/
def witness1PiBad : DetMarkovPolicy (Fin 3) (Fin 2) 2 where
  act := fun k s ↦ match k with
    | 0 => 1
    | 1 => if s = 2 then 1 else 0
  measurable_act := fun _ ↦ Measurable.of_discrete

@[simp]
lemma witness1PiBad_act_zero (s : Fin 3) : witness1PiBad.act 0 s = 1 := rfl

@[simp]
lemma witness1PiBad_act_one (s : Fin 3) :
    witness1PiBad.act 1 s = if s = 2 then 1 else 0 := rfl

/-- `witness1PiBad` is greedy with respect to `witness1Jhat`. -/
theorem witness1PiBad_isGreedy : IsBellmanGreedyPolicy witness1MDP witness1Jhat witness1PiBad := by
  rw [isBellmanGreedyPolicy_iff]
  intro k s
  change witness1StageCost k s (witness1PiBad.act k s) +
      ∫ y, witness1Jhat k.succ y ∂(witness1MDP.kernel (s, witness1PiBad.act k s)) =
    sInf (Set.range fun u : Fin 2 ↦
      witness1StageCost k s u + ∫ y, witness1Jhat k.succ y ∂(witness1MDP.kernel (s, u)))
  rw [sInf_range_fin2]; simp_rw [integral_witness1Kernel]
  induction k using fin2_cases <;> induction s using fin3_cases <;>
    simp [witness1StageCost, witness1Jhat, witness1NextState]

/-- `witness1PiBad` incurs actual expected trajectory cost $2$ from $s_0$. -/
@[simp]
theorem witness1PiBad_expectedTrajCost : expectedTrajCost witness1MDP witness1PiBad 0 = 2 := by
  have hReg := isRegularMDP_witness1MDP
  rw [← policyEval_zero_eq_expectedTrajCost witness1MDP hReg.stageCost_continuous
    hReg.stageCost_bounded hReg.terminalCost_bounded witness1PiBad 0,
    show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, policyEval_castSucc,
    show (0 : Fin 2).succ = (1 : Fin 2).castSucc from rfl]
  simp_rw [policyEval_castSucc, show (1 : Fin 2).succ = Fin.last 2 from rfl, policyEval_last]
  change witness1StageCost 0 0 (witness1PiBad.act 0 0) +
    ∫ y, (witness1StageCost 1 y (witness1PiBad.act 1 y) +
      ∫ z, witness1TerminalCost z ∂(witness1MDP.kernel (y, witness1PiBad.act 1 y)))
    ∂(witness1MDP.kernel (0, witness1PiBad.act 0 0)) = 2
  simp_rw [integral_witness1Kernel]
  simp [witness1StageCost, witness1NextState, witness1TerminalCost]; norm_num

/-- `witness1PiBad` is strictly suboptimal:
$J_0^\star(s_0) = 0 < 2 = J_0^{\pi_{\mathrm{bad}}}(s_0)$. -/
theorem witness1PiBad_strictly_suboptimal :
    bellmanValue witness1MDP 0 0 < expectedTrajCost witness1MDP witness1PiBad 0 := by
  simp

end Witness1

/-! ### 2. Shared Unit-Interval Carrier and Restricted Lebesgue Measure -/

section UnitIntervalCarrier

/-- Compact state interval $[0, 1] \subset \mathbb{R}$. -/
abbrev UnitInterval : Type := {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1}

/-- Compact action interval $[-1, 1] \subset \mathbb{R}$. -/
abbrev SymUnitInterval : Type := {u : ℝ // u ∈ Set.Icc (-1 : ℝ) 1}

/-- Initial state $x_0 = 0$ in $[0, 1]$. -/
def unitIntervalZero : UnitInterval := ⟨0, by norm_num⟩

@[simp]
lemma unitIntervalZero_coe : (unitIntervalZero : ℝ) = 0 := rfl

/-- Restricted Lebesgue measure $\nu = \mathrm{Leb}|_{[0, 1]}$ on $X = [0, 1]$. -/
noncomputable def unitIntervalLebesgue : Measure UnitInterval :=
  Measure.comap Subtype.val volume

private lemma integral_unitInterval_quad (a b c : ℝ) :
    ∫ y in (0 : ℝ)..1, (a + b * y + c * y ^ 2) = a + b / 2 + c / 3 := by
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ a * (y ^ 1 / 1) + b * (y ^ 2 / 2) + c * (y ^ 3 / 3))
        (a + b * y + c * y ^ 2) y := fun y _ ↦ by
    have h1 := ((hasDerivAt_pow 1 y).div_const 1).const_mul a
    have h2 := ((hasDerivAt_pow 2 y).div_const 2).const_mul b
    have h3 := ((hasDerivAt_pow 3 y).div_const 3).const_mul c
    convert (h1.add h2).add h3 using 1; norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  ring

private lemma integral_unitIntervalLebesgue (f : ℝ → ℝ) :
    ∫ x : UnitInterval, f x.1 ∂unitIntervalLebesgue = ∫ x in (0 : ℝ)..1, f x := by
  rw [unitIntervalLebesgue, integral_subtype_comap measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

/-- `unitIntervalLebesgue` is a probability measure on $[0, 1]$. -/
instance isProbabilityMeasure_unitIntervalLebesgue :
    IsProbabilityMeasure unitIntervalLebesgue where
  measure_univ := by
    rw [unitIntervalLebesgue, (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
      Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq, Real.volume_Icc]
    norm_num

/-- `unitIntervalLebesgue` assigns strictly positive measure to every nonempty open subset of
$[0, 1]$. -/
theorem unitIntervalLebesgue_pos_of_isOpen (s : Set UnitInterval)
    (hs : IsOpen s) (hne : s.Nonempty) : 0 < unitIntervalLebesgue s := by
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hs
  obtain ⟨x, hxW⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW x.1 hxW
  have hab : max 0 (x.1 - r) < min 1 (x.1 + r) := by
    simp only [lt_min_iff, max_lt_iff]
    refine ⟨⟨by norm_num, by linarith [x.2.2]⟩, ⟨by linarith [x.2.1], by linarith⟩⟩
  let coeIcc : UnitInterval → ℝ := Subtype.val
  have hsub : Set.Ioo (max 0 (x.1 - r)) (min 1 (x.1 + r)) ⊆ coeIcc '' (coeIcc ⁻¹' W) :=
    fun y hy ↦ ⟨⟨y, (le_max_left 0 (x.1 - r)).trans hy.1.le,
      hy.2.le.trans (min_le_left 1 (x.1 + r))⟩, hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [(le_max_right 0 (x.1 - r)).trans_lt hy.1],
        by linarith [hy.2.trans_le (min_le_right 1 (x.1 + r))]⟩), rfl⟩
  rw [unitIntervalLebesgue, (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo, ENNReal.ofReal_pos]; exact sub_pos.mpr hab

private lemma unitIntervalLebesgue_singleton_zero :
    unitIntervalLebesgue {unitIntervalZero} = 0 := by
  rw [unitIntervalLebesgue, (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
    Set.image_singleton, Real.volume_singleton]

private lemma isWeightedBellmanLPOptimal_of_ae_eq_horizon1 {X U : Type*}
    [MeasurableSpace X] [MeasurableSpace U] [TopologicalSpace U] [PolishSpace U]
    [CompactSpace U] [Nonempty U] [BorelSpace U] (M : KernelMDP X U 1)
    [IsRegularMDP M] (ν : Measure X) [IsFiniteMeasure ν] (x₀ : X)
    {J : Fin 2 → X → ℝ} (hJ_sub : IsBellmanSubharmonic M J)
    (hJ_int : ∀ k, Integrable (J k) ν) (h0 : J 0 x₀ = bellmanValue M 0 x₀)
    (h1 : J (Fin.last 1) =ᵐ[ν] bellmanValue M (Fin.last 1)) :
    IsWeightedBellmanLPOptimal M ν x₀ J := by
  have h_opt := bellmanValue_isWeightedBellmanLPOptimal M ν x₀
  rw [isWeightedBellmanLPOptimal_iff]
  refine ⟨hJ_sub, hJ_int, fun J' hJ' hJ'_int ↦ ?_⟩
  have h_obj_eq : weightedBellmanObjective ν x₀ J =
      weightedBellmanObjective ν x₀ (bellmanValue M) := by
    simp only [weightedBellmanObjective_def, Fin.sum_univ_one]
    change J 0 x₀ + ∫ x, J (Fin.last 1) x ∂ν =
      bellmanValue M 0 x₀ + ∫ x, bellmanValue M (Fin.last 1) x ∂ν
    rw [h0, integral_congr_ae h1]
  exact (h_opt.le_objective J' hJ' hJ'_int).trans_eq h_obj_eq.symm

end UnitIntervalCarrier

/-! ### 3. Witness 2: Continuous-State Non-Vacuity and Radon–Nikodym Recovery -/

section Witness2

/-- Radon–Nikodym transition density $t(y \mid x, u) = 1 + u(2y - 1)$ for Witness 2. -/
def witness2Density (u y : ℝ) : ℝ := 1 + u * (2 * y - 1)

private lemma witness2Density_nonneg {u y : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ witness2Density u y := by
  simp only [witness2Density]; nlinarith [hu.1, hu.2, hy.1, hy.2]

/-- Transition measure $T(\cdot \mid x, u) = t(\cdot \mid x, u)\,\nu$ on $[0, 1]$ for Witness 2. -/
noncomputable def witness2KernelMeasure (p : UnitInterval × SymUnitInterval) :
    Measure UnitInterval :=
  unitIntervalLebesgue.withDensity fun y ↦ ENNReal.ofReal (witness2Density p.2.1 y.1)

/-- Every transition measure `witness2KernelMeasure p` is a probability measure on $[0, 1]$. -/
theorem isProbabilityMeasure_witness2KernelMeasure (p : UnitInterval × SymUnitInterval) :
    IsProbabilityMeasure (witness2KernelMeasure p) := by
  refine ⟨?_⟩
  rw [witness2KernelMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hf_int : Integrable (fun y : UnitInterval ↦ witness2Density p.2.1 y.1)
      unitIntervalLebesgue :=
    integrable_of_bounded_measurable unitIntervalLebesgue
      (by simp only [witness2Density]; fun_prop) ⟨3, fun y ↦ by
      rw [abs_le]; simp only [witness2Density]
      constructor <;> nlinarith [p.2.2.1, p.2.2.2, y.2.1, y.2.2]⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int
      (Filter.Eventually.of_forall fun y ↦ witness2Density_nonneg p.2.2 y.2),
    integral_unitIntervalLebesgue (fun y ↦ witness2Density p.2.1 y),
    show (fun y : ℝ ↦ witness2Density p.2.1 y) =
      fun y : ℝ ↦ (1 - p.2.1) + (2 * p.2.1) * y + 0 * y ^ 2 from
      funext fun y ↦ by simp [witness2Density]; ring,
    integral_unitInterval_quad]
  ring_nf; norm_num

private lemma integral_witness2KernelMeasure (p : UnitInterval × SymUnitInterval)
    (f : UnitInterval → ℝ) :
    ∫ y, f y ∂(witness2KernelMeasure p) =
      ∫ y, witness2Density p.2.1 y.1 * f y ∂unitIntervalLebesgue := by
  rw [witness2KernelMeasure, integral_withDensity_eq_integral_toReal_smul
    (by simp only [witness2Density]; fun_prop)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (witness2Density_nonneg p.2.2 y.2)]

private lemma witness2KernelMeasure_real_apply (p : UnitInterval × SymUnitInterval)
    {B : Set UnitInterval} (hB : MeasurableSet B) :
    (witness2KernelMeasure p).real B =
      unitIntervalLebesgue.real B + p.2.1 * ∫ y in B, (2 * y.1 - 1) ∂unitIntervalLebesgue := by
  rw [← mul_one (unitIntervalLebesgue.real B), ← smul_eq_mul, ← setIntegral_const,
    ← integral_const_mul, ← integral_add (integrable_const (1 : ℝ)).integrableOn
      ((integrable_of_bounded_measurable unitIntervalLebesgue (by fun_prop) ⟨2, fun y ↦ by
        rw [abs_le]; constructor <;> nlinarith [p.2.2.1, p.2.2.2, y.2.1, y.2.2]⟩).integrableOn),
    ← integral_indicator hB, ← show (fun y : UnitInterval ↦
      witness2Density p.2.1 y.1 * B.indicator (fun _ ↦ (1 : ℝ)) y) =
      B.indicator (fun y ↦ 1 + p.2.1 * (2 * y.1 - 1)) from
      funext fun y ↦ by by_cases hy : y ∈ B <;> simp [hy, witness2Density],
    ← integral_witness2KernelMeasure, integral_indicator_const 1 hB, smul_eq_mul, mul_one]

/-- Markov transition kernel $T(\cdot \mid x, u)$ with Radon–Nikodym density
$t(y \mid x, u) = 1 + u(2y - 1)$ with respect to `unitIntervalLebesgue`. -/
noncomputable def witness2Kernel : Kernel (UnitInterval × SymUnitInterval) UnitInterval where
  toFun := witness2KernelMeasure
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    have h_eq : (fun p : UnitInterval × SymUnitInterval ↦ witness2KernelMeasure p B) =
        fun p ↦ ENNReal.ofReal (unitIntervalLebesgue.real B +
          p.2.1 * ∫ y in B, (2 * y.1 - 1) ∂unitIntervalLebesgue) := by
      ext p; have _ := isProbabilityMeasure_witness2KernelMeasure p
      rw [← witness2KernelMeasure_real_apply p hB, ofReal_measureReal]
    rw [h_eq]; exact (ENNReal.continuous_ofReal.comp (by fun_prop)).measurable

/-- Genuine finite-horizon MDP on $X = [0, 1]$ and $U = [-1, 1]$ ($N = 1$) with $\ell_0(x, u) =
\frac{1}{2} u^2$, $g(x) = x$, and transition density $t(y \mid x, u) = 1 + u(2y - 1)$. -/
noncomputable def witness2MDP :
    KernelMDP {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1} {u : ℝ // u ∈ Set.Icc (-1 : ℝ) 1} 1 where
  kernel := witness2Kernel
  isMarkovKernel := ⟨fun p ↦ isProbabilityMeasure_witness2KernelMeasure p⟩
  stageCost := fun _ _ u ↦ (1 / 2 : ℝ) * u.1 ^ 2
  terminalCost := fun x ↦ x.1
  measurable_stageCost := fun _ _ ↦ measurable_const
  measurable_terminalCost := measurable_subtype_coe

@[simp]
lemma witness2MDP_stageCost (k : Fin 1) (x : UnitInterval) (u : SymUnitInterval) :
    witness2MDP.stageCost k x u = (1 / 2 : ℝ) * u.1 ^ 2 := rfl

@[simp]
lemma witness2MDP_terminalCost (x : UnitInterval) : witness2MDP.terminalCost x = x.1 := rfl

/-- Every transition measure `witness2MDP.kernel (x, u)` is a probability measure. -/
theorem witness2_isProbabilityMeasure (x : UnitInterval) (u : SymUnitInterval) :
    IsProbabilityMeasure (witness2MDP.kernel (x, u)) :=
  isProbabilityMeasure_witness2KernelMeasure (x, u)

/-- `witness2MDP` is a regular MDP. -/
instance isRegularMDP_witness2MDP : IsRegularMDP witness2MDP where
  stageCost_continuous := fun _ _ ↦ by
    change Continuous fun u : SymUnitInterval ↦ (1 / 2 : ℝ) * u.1 ^ 2; fun_prop
  kernel_setwise_continuous := fun x B hB ↦ by
    have h_eq : (fun u : SymUnitInterval ↦ (witness2MDP.kernel (x, u)).real B) =
        fun u ↦ unitIntervalLebesgue.real B +
          u.1 * ∫ y in B, (2 * y.1 - 1) ∂unitIntervalLebesgue :=
      funext fun u ↦ witness2KernelMeasure_real_apply (x, u) hB
    rw [h_eq]; fun_prop
  stageCost_bounded := fun _ ↦ ⟨1, fun _ u ↦ by
    rw [witness2MDP_stageCost, abs_le]
    constructor <;> nlinarith [u.2.1, u.2.2, sq_nonneg u.1]⟩
  terminalCost_bounded := ⟨1, fun x ↦ by
    rw [witness2MDP_terminalCost, abs_le]; exact ⟨by linarith [x.2.1], x.2.2⟩⟩

/-- Every transition kernel `witness2MDP.kernel (x, u)` is absolutely continuous with respect to
`unitIntervalLebesgue`. -/
theorem witness2_kernel_absCont (x : UnitInterval) (u : SymUnitInterval) :
    witness2MDP.kernel (x, u) ≪ unitIntervalLebesgue :=
  withDensity_absolutelyContinuous unitIntervalLebesgue _

/-- Exact optimal state-action value $Q_0^\star(x, u) = \frac{1}{2} u^2 + \frac{1}{2} +
\frac{1}{6} u$ for Witness 2. -/
@[simp]
theorem witness2_bellmanQ_eq (x : UnitInterval) (u : SymUnitInterval) :
    bellmanQ witness2MDP 0 x u = (1 / 2 : ℝ) * u.1 ^ 2 + 1 / 2 + (1 / 6 : ℝ) * u.1 := by
  rw [bellmanQ_def]
  change (1 / 2 : ℝ) * u.1 ^ 2 +
    ∫ y, bellmanValue witness2MDP (Fin.last 1) y ∂(witness2KernelMeasure (x, u)) = _
  rw [show bellmanValue witness2MDP (Fin.last 1) = Subtype.val from
      funext fun y ↦ bellmanValue_last witness2MDP y,
    integral_witness2KernelMeasure,
    integral_unitIntervalLebesgue (fun y ↦ witness2Density u.1 y * y),
    show (fun y : ℝ ↦ witness2Density u.1 y * y) =
      fun y : ℝ ↦ 0 + (1 - u.1) * y + (2 * u.1) * y ^ 2 from
      funext fun y ↦ by simp [witness2Density]; ring,
    integral_unitInterval_quad]
  ring

/-- Unique optimal action $u^\star = -1/6 \in [-1, 1]$ for Witness 2. -/
noncomputable def witness2OptAction : SymUnitInterval := ⟨-1 / 6, by norm_num⟩

@[simp]
lemma witness2OptAction_coe : (witness2OptAction : ℝ) = -1 / 6 := rfl

private lemma witness2_bellmanQ_sq_form (x : UnitInterval) (u : SymUnitInterval) :
    bellmanQ witness2MDP 0 x u = 35 / 72 + (1 / 2 : ℝ) * (u.1 + 1 / 6) ^ 2 := by
  rw [witness2_bellmanQ_eq]; ring

/-- Exact optimal value $J_0^\star(x) = 35/72$ for Witness 2. -/
@[simp]
theorem witness2_bellmanValue_zero (x : UnitInterval) :
    bellmanValue witness2MDP 0 x = 35 / 72 := by
  rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, bellmanValue_castSucc]
  refine le_antisymm ?_ (le_csInf ⟨_, witness2OptAction, rfl⟩ ?_)
  · refine csInf_le ⟨35 / 72, ?_⟩ ⟨witness2OptAction, ?_⟩
    · rintro _ ⟨u, rfl⟩; rw [witness2_bellmanQ_sq_form]; nlinarith [sq_nonneg (u.1 + 1 / 6)]
    · rw [witness2_bellmanQ_sq_form]; simp; norm_num
  · rintro _ ⟨u, rfl⟩; rw [witness2_bellmanQ_sq_form]; nlinarith [sq_nonneg (u.1 + 1 / 6)]

/-- `witness2OptAction = -1/6` is the unique minimizer of `bellmanQ witness2MDP 0 x`. -/
@[simp]
theorem witness2_argmin_eq (x : UnitInterval) :
    caratheodoryArgminSet (bellmanQ witness2MDP 0) x = {witness2OptAction} := by
  ext u
  rw [mem_caratheodoryArgminSet_iff, ← bellmanValue_castSucc_eq_caratheodoryMinVal,
    show (0 : Fin 1).castSucc = (0 : Fin 2) from rfl,
    witness2_bellmanValue_zero, witness2_bellmanQ_sq_form, Set.mem_singleton_iff]
  refine ⟨fun h_le ↦ ?_, fun h ↦ by subst h; simp; norm_num⟩
  have h_zero : u.1 + 1 / 6 = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  ext; simp; linarith

/-- Lebesgue-null perturbed value tuple for Witness 2: $J_0(x) = 35/72$ and $J_1(y) = -10$ on
$\mathbb{Q} \cap [0, 1]$, $J_1(y) = y$ otherwise. -/
noncomputable def witness2Jpert : Fin 2 → UnitInterval → ℝ
  | 0 => fun _ ↦ 35 / 72
  | 1 => fun y ↦ @ite ℝ ((y.1 : ℝ) ∈ Set.range ((↑) : ℚ → ℝ)) (Classical.propDecidable _) (-10) y.1

private lemma measurable_witness2Jpert (k : Fin 2) : Measurable (witness2Jpert k) := by
  induction k using fin2_cases
  · exact measurable_const
  · exact Measurable.ite
      (measurable_subtype_coe (Set.countable_range ((↑) : ℚ → ℝ)).measurableSet)
      measurable_const measurable_subtype_coe

private lemma integrable_witness2Jpert (μ : Measure UnitInterval) [IsFiniteMeasure μ]
    (k : Fin 2) : Integrable (witness2Jpert k) μ := by
  refine integrable_of_bounded_measurable μ (measurable_witness2Jpert k) ⟨10, fun y ↦ ?_⟩
  induction k using fin2_cases
  · dsimp only [witness2Jpert]; norm_num
  · dsimp only [witness2Jpert]; split_ifs
    · norm_num
    · rw [abs_le]; exact ⟨by linarith [y.2.1], by linarith [y.2.2]⟩

private lemma witness2Jpert_ae_eq :
    witness2Jpert (Fin.last 1) =ᵐ[unitIntervalLebesgue] bellmanValue witness2MDP (Fin.last 1) := by
  rw [show bellmanValue witness2MDP (Fin.last 1) = Subtype.val from
      funext fun y ↦ bellmanValue_last witness2MDP y,
    show (Fin.last 1 : Fin 2) = 1 from rfl, Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (t := {y : UnitInterval | (y.1 : ℝ) ∈ Set.range ((↑) : ℚ → ℝ)})
    (fun y hy ↦ ?_) ?_
  · change ¬ (witness2Jpert 1 y = y.1) at hy; dsimp only [witness2Jpert] at hy
    split_ifs at hy with h_mem <;> [exact h_mem; exact absurd rfl hy]
  · rw [unitIntervalLebesgue, (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]
    exact measure_mono_null (fun r ⟨y, hy, heq⟩ ↦ heq ▸ hy)
      ((Set.countable_range ((↑) : ℚ → ℝ)).measure_zero volume)

/-- `witness2Jpert` is Bellman subharmonic for `witness2MDP`. -/
theorem witness2Jpert_isBellmanSubharmonic : IsBellmanSubharmonic witness2MDP witness2Jpert := by
  rw [isBellmanSubharmonic_iff]
  refine ⟨measurable_witness2Jpert, fun k x u ↦ integrable_witness2Jpert _ k, fun y ↦ ?_,
    fun k x u ↦ ?_⟩
  · change witness2Jpert 1 y ≤ y.1; dsimp only [witness2Jpert]; split_ifs
    · linarith [y.2.1]
    · exact le_rfl
  · obtain rfl : k = 0 := Subsingleton.elim k 0
    have h_last : (0 : Fin 1).succ = Fin.last 1 := rfl
    have h_int_eq := (integral_eq_of_ae_eq_of_absCont (measurable_witness2Jpert (Fin.last 1))
      (by rw [show bellmanValue witness2MDP (Fin.last 1) = Subtype.val from
        funext fun y ↦ bellmanValue_last witness2MDP y]; exact measurable_subtype_coe)
      witness2Jpert_ae_eq (integrable_witness2Jpert _ (Fin.last 1))
      (witness2_kernel_absCont x u)).2
    have h_q : witness2MDP.stageCost 0 x u +
        ∫ y, witness2Jpert (0 : Fin 1).succ y ∂(witness2MDP.kernel (x, u)) =
        bellmanQ witness2MDP 0 x u := by
      rw [h_last, h_int_eq, ← h_last, ← bellmanQ_def]
    rw [h_q, witness2_bellmanQ_sq_form]
    change (35 / 72 : ℝ) ≤ 35 / 72 + (1 / 2 : ℝ) * (u.1 + 1 / 6) ^ 2
    nlinarith [sq_nonneg (u.1 + 1 / 6)]

/-- `witness2Jpert` is optimal for the `unitIntervalLebesgue`-weighted Bellman LP at
`unitIntervalZero`. -/
theorem witness2Jpert_isWeightedLPOptimal :
    IsWeightedBellmanLPOptimal witness2MDP unitIntervalLebesgue unitIntervalZero witness2Jpert := by
  let _ : PolishSpace SymUnitInterval := isClosed_Icc.polishSpace
  let _ : Nonempty SymUnitInterval := ⟨⟨0, by norm_num⟩⟩
  exact isWeightedBellmanLPOptimal_of_ae_eq_horizon1 witness2MDP unitIntervalLebesgue
    unitIntervalZero witness2Jpert_isBellmanSubharmonic (fun k ↦ integrable_witness2Jpert _ k)
    (witness2_bellmanValue_zero unitIntervalZero).symm witness2Jpert_ae_eq

/-- `witness2Jpert` induces the exact same $Q$-function as `bellmanValue witness2MDP`. -/
theorem witness2Jpert_bellmanQ_eq (x : UnitInterval) (u : SymUnitInterval) :
    witness2MDP.stageCost 0 x u +
        ∫ y, witness2Jpert (0 : Fin 1).succ y ∂(witness2MDP.kernel (x, u)) =
      bellmanQ witness2MDP 0 x u := by
  let _ : PolishSpace SymUnitInterval := isClosed_Icc.polishSpace
  let _ : Nonempty SymUnitInterval := ⟨⟨0, by norm_num⟩⟩
  exact bellmanQ_eq_of_isWeightedBellmanLPOptimal witness2MDP witness2_kernel_absCont
    witness2Jpert_isWeightedLPOptimal 0 x u

/-- Greediness wrt `witness2Jpert` coincides with greediness wrt `bellmanValue witness2MDP`. -/
theorem witness2Jpert_isGreedyPolicy_iff (π : DetMarkovPolicy UnitInterval SymUnitInterval 1) :
    IsBellmanGreedyPolicy witness2MDP witness2Jpert π ↔
      IsBellmanGreedyPolicy witness2MDP (bellmanValue witness2MDP) π := by
  let _ : PolishSpace SymUnitInterval := isClosed_Icc.polishSpace
  let _ : Nonempty SymUnitInterval := ⟨⟨0, by norm_num⟩⟩
  exact isGreedyPolicy_iff_of_isWeightedBellmanLPOptimal witness2MDP witness2_kernel_absCont
    witness2Jpert_isWeightedLPOptimal π

/-- A policy is `witness2Jpert`-greedy iff it selects `witness2OptAction = -1/6` everywhere. -/
theorem witness2Jpert_isGreedyPolicy_iff_eq (π : DetMarkovPolicy UnitInterval SymUnitInterval 1) :
    IsBellmanGreedyPolicy witness2MDP witness2Jpert π ↔ ∀ x, π.act 0 x = witness2OptAction := by
  rw [witness2Jpert_isGreedyPolicy_iff, isGreedyPolicy_bellmanValue_iff]
  refine ⟨fun h x ↦ ?_, fun h k x ↦ ?_⟩
  · rw [← Set.mem_singleton_iff, ← witness2_argmin_eq x, mem_caratheodoryArgminSet_iff,
      ← bellmanValue_castSucc_eq_caratheodoryMinVal,
      show (0 : Fin 1).castSucc = (0 : Fin 2) from rfl]
    exact le_of_eq (h 0 x)
  · obtain rfl : k = 0 := Subsingleton.elim k 0
    rw [h x, show (0 : Fin 1).castSucc = (0 : Fin 2) from rfl,
      witness2_bellmanQ_sq_form, witness2_bellmanValue_zero]
    simp; norm_num

/-- Constant optimal policy selecting `witness2OptAction = -1/6` everywhere on $[0, 1]$. -/
noncomputable def witness2OptPolicy : DetMarkovPolicy UnitInterval SymUnitInterval 1 :=
  DetMarkovPolicy.const witness2OptAction

@[simp]
lemma witness2OptPolicy_act (k : Fin 1) (x : UnitInterval) :
    witness2OptPolicy.act k x = witness2OptAction := rfl

/-- `witness2OptPolicy` is greedy with respect to `witness2Jpert`. -/
theorem witness2OptPolicy_isGreedy_Jpert :
    IsBellmanGreedyPolicy witness2MDP witness2Jpert witness2OptPolicy :=
  (witness2Jpert_isGreedyPolicy_iff_eq witness2OptPolicy).mpr fun _ ↦ rfl

/-- `witness2OptPolicy` attains the optimal expected trajectory cost $35/72$ from every $x$. -/
@[simp]
theorem witness2OptPolicy_expectedTrajCost (x : UnitInterval) :
    expectedTrajCost witness2MDP witness2OptPolicy x = 35 / 72 := by
  let _ : PolishSpace SymUnitInterval := isClosed_Icc.polishSpace
  let _ : Nonempty SymUnitInterval := ⟨⟨0, by norm_num⟩⟩
  rw [expectedTrajCost_eq_bellmanValue_of_isWeightedBellmanLPOptimal witness2MDP
    witness2_kernel_absCont witness2Jpert_isWeightedLPOptimal witness2OptPolicy_isGreedy_Jpert x]
  exact witness2_bellmanValue_zero x

end Witness2

/-! ### 4. Witness 3: Sharpness of `T(· | x, u) ≪ ν` Despite Full Open Support -/

section Witness3

/-- Mixture transition measure $T(\cdot \mid x, u) = \frac{1+u}{2} \delta_0 + \frac{1-u}{2} \nu$
on $X = [0, 1]$ for Witness 3. -/
noncomputable def witness3KernelMeasure (p : UnitInterval × SymUnitInterval) :
    Measure UnitInterval :=
  ENNReal.ofReal ((1 + p.2.1) / 2) • Measure.dirac unitIntervalZero +
    ENNReal.ofReal ((1 - p.2.1) / 2) • unitIntervalLebesgue

/-- Every transition measure `witness3KernelMeasure p` is a probability measure on $[0, 1]$. -/
theorem isProbabilityMeasure_witness3KernelMeasure (p : UnitInterval × SymUnitInterval) :
    IsProbabilityMeasure (witness3KernelMeasure p) := by
  refine ⟨?_⟩
  rw [witness3KernelMeasure, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add (by linarith [p.2.2.1]) (by linarith [p.2.2.2])]
  ring_nf; norm_num

private lemma witness3KernelMeasure_real_apply (p : UnitInterval × SymUnitInterval)
    (B : Set UnitInterval) :
    (witness3KernelMeasure p).real B =
      ((1 + p.2.1) / 2) * (Measure.dirac unitIntervalZero).real B +
        ((1 - p.2.1) / 2) * unitIntervalLebesgue.real B := by
  rw [witness3KernelMeasure, Measure.real_def, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ B))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ B)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [p.2.2.1]),
    ENNReal.toReal_ofReal (by linarith [p.2.2.2])]
  rfl

private lemma integral_witness3KernelMeasure (p : UnitInterval × SymUnitInterval)
    {f : UnitInterval → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ C : ℝ, ∀ y, |f y| ≤ C) :
    ∫ y, f y ∂(witness3KernelMeasure p) =
      ((1 + p.2.1) / 2) * f unitIntervalZero +
        ((1 - p.2.1) / 2) * ∫ y, f y ∂unitIntervalLebesgue := by
  rw [witness3KernelMeasure, integral_add_measure
      ((integrable_of_bounded_measurable _ hf_meas hf_bdd).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_of_bounded_measurable _ hf_meas hf_bdd).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (by linarith [p.2.2.1]),
    ENNReal.toReal_ofReal (by linarith [p.2.2.2]), smul_eq_mul, smul_eq_mul,
    integral_dirac' f unitIntervalZero hf_meas.stronglyMeasurable]

/-- Markov transition kernel $T(\cdot \mid x, u) = \frac{1+u}{2} \delta_0 + \frac{1-u}{2} \nu$
for Witness 3. -/
noncomputable def witness3Kernel : Kernel (UnitInterval × SymUnitInterval) UnitInterval where
  toFun := witness3KernelMeasure
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B _ ↦ ?_
    simp_rw [witness3KernelMeasure, add_apply, smul_apply, smul_eq_mul]
    exact ((ENNReal.continuous_ofReal.comp (by fun_prop)).measurable.mul_const _).add
      ((ENNReal.continuous_ofReal.comp (by fun_prop)).measurable.mul_const _)

/-- Genuine finite-horizon MDP on $X = [0, 1]$ and $U = [-1, 1]$ ($N = 1$) with $\ell_0(x, u) =
u + 1$, $g(x) = x$, and mixture kernel $T(\cdot \mid x, u) = \frac{1+u}{2} \delta_0 +
\frac{1-u}{2} \nu$. -/
noncomputable def witness3MDP :
    KernelMDP {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1} {u : ℝ // u ∈ Set.Icc (-1 : ℝ) 1} 1 where
  kernel := witness3Kernel
  isMarkovKernel := ⟨fun p ↦ isProbabilityMeasure_witness3KernelMeasure p⟩
  stageCost := fun _ _ u ↦ u.1 + 1
  terminalCost := fun x ↦ x.1
  measurable_stageCost := fun _ _ ↦ measurable_const
  measurable_terminalCost := measurable_subtype_coe

@[simp]
lemma witness3MDP_stageCost (k : Fin 1) (x : UnitInterval) (u : SymUnitInterval) :
    witness3MDP.stageCost k x u = u.1 + 1 := rfl

@[simp]
lemma witness3MDP_terminalCost (x : UnitInterval) : witness3MDP.terminalCost x = x.1 := rfl

/-- `witness3MDP` is a regular MDP. -/
instance isRegularMDP_witness3MDP : IsRegularMDP witness3MDP where
  stageCost_continuous := fun _ _ ↦ by
    change Continuous fun u : SymUnitInterval ↦ u.1 + 1; fun_prop
  kernel_setwise_continuous := fun x B _ ↦ by
    have h_eq : (fun u : SymUnitInterval ↦ (witness3MDP.kernel (x, u)).real B) =
        fun u ↦ ((1 + u.1) / 2) * (Measure.dirac unitIntervalZero).real B +
          ((1 - u.1) / 2) * unitIntervalLebesgue.real B :=
      funext fun u ↦ witness3KernelMeasure_real_apply (x, u) B
    rw [h_eq]; fun_prop
  stageCost_bounded := fun _ ↦ ⟨2, fun _ u ↦ by
    rw [witness3MDP_stageCost, abs_le]; exact ⟨by linarith [u.2.1], by linarith [u.2.2]⟩⟩
  terminalCost_bounded := ⟨1, fun x ↦ by
    rw [witness3MDP_terminalCost, abs_le]; exact ⟨by linarith [x.2.1], x.2.2⟩⟩

/-- For any $u \in (-1, 1]$, `witness3MDP.kernel (x, u)` charges $\{0\}$ and fails
`≪ unitIntervalLebesgue`. -/
theorem witness3_not_absCont (x : UnitInterval) {u : SymUnitInterval} (hu : -1 < u.1) :
    ¬ (witness3MDP.kernel (x, u) ≪ unitIntervalLebesgue) := by
  intro h_ac
  have h_zero := h_ac unitIntervalLebesgue_singleton_zero
  change witness3KernelMeasure (x, u) {unitIntervalZero} = 0 at h_zero
  rw [witness3KernelMeasure, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_singleton unitIntervalZero), mul_one,
    unitIntervalLebesgue_singleton_zero, mul_zero, add_zero, ENNReal.ofReal_eq_zero] at h_zero
  linarith

/-- At $u = +1$, `witness3MDP.kernel (unitIntervalZero, +1)` fails `≪ unitIntervalLebesgue`. -/
theorem witness3_not_absCont_one :
    ¬ (witness3MDP.kernel (unitIntervalZero, ⟨1, by norm_num⟩) ≪ unitIntervalLebesgue) :=
  witness3_not_absCont unitIntervalZero (by norm_num)

/-- Exact optimal state-action value $Q_0^\star(x, u) = \frac{5}{4} + \frac{3}{4} u$ for
Witness 3. -/
@[simp]
theorem witness3_bellmanQ_eq (x : UnitInterval) (u : SymUnitInterval) :
    bellmanQ witness3MDP 0 x u = 5 / 4 + (3 / 4 : ℝ) * u.1 := by
  rw [bellmanQ_def]
  change (u.1 + 1) +
    ∫ y, bellmanValue witness3MDP (Fin.last 1) y ∂(witness3KernelMeasure (x, u)) = _
  rw [show bellmanValue witness3MDP (Fin.last 1) = Subtype.val from
      funext fun y ↦ bellmanValue_last witness3MDP y,
    integral_witness3KernelMeasure (x, u) measurable_subtype_coe
      ⟨1, fun y ↦ abs_le.mpr ⟨by linarith [y.2.1], y.2.2⟩⟩,
    integral_unitIntervalLebesgue (fun y : ℝ ↦ y),
    show (fun y : ℝ ↦ y) = fun y : ℝ ↦ 0 + 1 * y + 0 * y ^ 2 from funext fun y ↦ by ring,
    integral_unitInterval_quad]
  simp; ring

/-- Unique optimal action $u^\star = -1 \in [-1, 1]$ for Witness 3. -/
noncomputable def witness3OptAction : SymUnitInterval := ⟨-1, by norm_num⟩

@[simp]
lemma witness3OptAction_coe : (witness3OptAction : ℝ) = -1 := rfl

/-- Exact optimal value $J_0^\star(x) = 1/2$ for Witness 3. -/
@[simp]
theorem witness3_bellmanValue_zero (x : UnitInterval) :
    bellmanValue witness3MDP 0 x = 1 / 2 := by
  rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, bellmanValue_castSucc]
  refine le_antisymm ?_ (le_csInf ⟨_, witness3OptAction, rfl⟩ ?_)
  · refine csInf_le ⟨1 / 2, ?_⟩ ⟨witness3OptAction, ?_⟩
    · rintro _ ⟨u, rfl⟩; rw [witness3_bellmanQ_eq]; linarith [u.2.1]
    · simp; norm_num
  · rintro _ ⟨u, rfl⟩; rw [witness3_bellmanQ_eq]; linarith [u.2.1]

/-- `witness3OptAction = -1` is the unique minimizer of `bellmanQ witness3MDP 0 x`. -/
@[simp]
theorem witness3_argmin_eq (x : UnitInterval) :
    caratheodoryArgminSet (bellmanQ witness3MDP 0) x = {witness3OptAction} := by
  ext u
  rw [mem_caratheodoryArgminSet_iff, ← bellmanValue_castSucc_eq_caratheodoryMinVal,
    show (0 : Fin 1).castSucc = (0 : Fin 2) from rfl,
    witness3_bellmanValue_zero, witness3_bellmanQ_eq, Set.mem_singleton_iff]
  refine ⟨fun h_le ↦ ?_, fun h ↦ by subst h; simp; norm_num⟩
  ext; simp; linarith [u.2.1]

/-- Singular-point perturbed value tuple for Witness 3: $J_0(x) = 1/2$, $J_1(0) = -3/2$, and
$J_1(y) = y$ for $y \in (0, 1]$. -/
noncomputable def witness3Jsharp : Fin 2 → UnitInterval → ℝ
  | 0 => fun _ ↦ 1 / 2
  | 1 => fun y ↦ if y.1 = 0 then -3 / 2 else y.1

private lemma measurable_witness3Jsharp (k : Fin 2) : Measurable (witness3Jsharp k) := by
  induction k using fin2_cases
  · exact measurable_const
  · exact Measurable.ite (measurable_subtype_coe (measurableSet_singleton 0))
      measurable_const measurable_subtype_coe

private lemma integrable_witness3Jsharp (μ : Measure UnitInterval) [IsFiniteMeasure μ]
    (k : Fin 2) : Integrable (witness3Jsharp k) μ := by
  refine integrable_of_bounded_measurable μ (measurable_witness3Jsharp k) ⟨3 / 2, fun y ↦ ?_⟩
  induction k using fin2_cases
  · dsimp only [witness3Jsharp]; norm_num
  · dsimp only [witness3Jsharp]; split_ifs
    · norm_num
    · rw [abs_le]; exact ⟨by linarith [y.2.1], by linarith [y.2.2]⟩

private lemma witness3Jsharp_ae_eq :
    witness3Jsharp (Fin.last 1) =ᵐ[unitIntervalLebesgue] bellmanValue witness3MDP (Fin.last 1) := by
  rw [show bellmanValue witness3MDP (Fin.last 1) = Subtype.val from
      funext fun y ↦ bellmanValue_last witness3MDP y,
    show (Fin.last 1 : Fin 2) = 1 from rfl, Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun y hy ↦ ?_) unitIntervalLebesgue_singleton_zero
  rw [Set.mem_singleton_iff, Subtype.ext_iff]
  change ¬ (witness3Jsharp 1 y = y.1) at hy; dsimp only [witness3Jsharp] at hy
  split_ifs at hy with h_zero <;> [exact h_zero; exact absurd rfl hy]

private lemma integral_witness3Jsharp (p : UnitInterval × SymUnitInterval) :
    ∫ y, witness3Jsharp (0 : Fin 1).succ y ∂(witness3KernelMeasure p) = -1 / 2 - p.2.1 := by
  rw [show (0 : Fin 1).succ = (1 : Fin 2) from rfl,
    integral_witness3KernelMeasure p (measurable_witness3Jsharp 1)
      ⟨3 / 2, fun y ↦ by
        dsimp only [witness3Jsharp]; split_ifs
        · norm_num
        · rw [abs_le]; exact ⟨by linarith [y.2.1], by linarith [y.2.2]⟩⟩,
    show ∫ y, witness3Jsharp 1 y ∂unitIntervalLebesgue = 1 / 2 from by
      rw [show (1 : Fin 2) = Fin.last 1 from rfl, integral_congr_ae witness3Jsharp_ae_eq,
        show bellmanValue witness3MDP (Fin.last 1) = Subtype.val from
          funext fun y ↦ bellmanValue_last witness3MDP y,
        integral_unitIntervalLebesgue (fun y : ℝ ↦ y),
        show (fun y : ℝ ↦ y) = fun y : ℝ ↦ 0 + 1 * y + 0 * y ^ 2 from funext fun y ↦ by ring,
        integral_unitInterval_quad]
      norm_num]
  simp [witness3Jsharp]; ring

/-- `witness3Jsharp` is Bellman subharmonic for `witness3MDP`. -/
theorem witness3Jsharp_isBellmanSubharmonic : IsBellmanSubharmonic witness3MDP witness3Jsharp := by
  rw [isBellmanSubharmonic_iff]
  refine ⟨measurable_witness3Jsharp, fun k x u ↦ integrable_witness3Jsharp _ k, fun y ↦ ?_,
    fun k x u ↦ ?_⟩
  · change witness3Jsharp 1 y ≤ y.1; dsimp only [witness3Jsharp]; split_ifs
    · linarith [y.2.1]
    · exact le_rfl
  · obtain rfl : k = 0 := Subsingleton.elim k 0
    change (1 / 2 : ℝ) ≤ (u.1 + 1) +
      ∫ y, witness3Jsharp (0 : Fin 1).succ y ∂(witness3KernelMeasure (x, u))
    rw [integral_witness3Jsharp (x, u)]; linarith

/-- `witness3Jsharp` attains the exact maximum of the `unitIntervalLebesgue`-weighted Bellman LP
at `unitIntervalZero`. -/
theorem witness3Jsharp_isWeightedLPOptimal :
    IsWeightedBellmanLPOptimal witness3MDP unitIntervalLebesgue unitIntervalZero
      witness3Jsharp := by
  let _ : PolishSpace SymUnitInterval := isClosed_Icc.polishSpace
  let _ : Nonempty SymUnitInterval := ⟨⟨0, by norm_num⟩⟩
  exact isWeightedBellmanLPOptimal_of_ae_eq_horizon1 witness3MDP unitIntervalLebesgue
    unitIntervalZero witness3Jsharp_isBellmanSubharmonic (fun k ↦ integrable_witness3Jsharp _ k)
    (witness3_bellmanValue_zero unitIntervalZero).symm witness3Jsharp_ae_eq

/-- Constant $+1$ policy $\mu_0(x) \equiv +1$ for Witness 3. -/
noncomputable def witness3PiSub : DetMarkovPolicy UnitInterval SymUnitInterval 1 :=
  DetMarkovPolicy.const ⟨1, by norm_num⟩

@[simp]
lemma witness3PiSub_act (k : Fin 1) (x : UnitInterval) :
    witness3PiSub.act k x = ⟨1, by norm_num⟩ := rfl

/-- `witness3PiSub` is greedy with respect to `witness3Jsharp`. -/
theorem witness3PiSub_isGreedy :
    IsBellmanGreedyPolicy witness3MDP witness3Jsharp witness3PiSub := by
  rw [isBellmanGreedyPolicy_iff]
  intro k x
  obtain rfl : k = 0 := Subsingleton.elim k 0
  have h_const_q : ∀ u : SymUnitInterval,
      witness3MDP.stageCost 0 x u +
        ∫ y, witness3Jsharp (0 : Fin 1).succ y ∂(witness3MDP.kernel (x, u)) = 1 / 2 := by
    intro u
    change (u.1 + 1) +
      ∫ y, witness3Jsharp (0 : Fin 1).succ y ∂(witness3KernelMeasure (x, u)) = 1 / 2
    rw [integral_witness3Jsharp (x, u)]; ring
  rw [h_const_q (witness3PiSub.act 0 x)]
  refine le_antisymm (le_csInf ⟨1 / 2, witness3OptAction, h_const_q witness3OptAction⟩ ?_)
    (csInf_le ⟨1 / 2, ?_⟩ ⟨witness3OptAction, h_const_q witness3OptAction⟩)
  · rintro _ ⟨u, rfl⟩; dsimp only; rw [h_const_q u]
  · rintro _ ⟨u, rfl⟩; dsimp only; rw [h_const_q u]

/-- Starting from `unitIntervalZero`, `witness3PiSub` incurs expected trajectory cost $2$. -/
@[simp]
theorem witness3PiSub_expectedTrajCost :
    expectedTrajCost witness3MDP witness3PiSub unitIntervalZero = 2 := by
  have hReg := isRegularMDP_witness3MDP
  rw [← policyEval_zero_eq_expectedTrajCost witness3MDP hReg.stageCost_continuous
    hReg.stageCost_bounded hReg.terminalCost_bounded witness3PiSub unitIntervalZero,
    show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, policyEval_castSucc,
    show (0 : Fin 1).succ = Fin.last 1 from rfl]
  simp_rw [policyEval_last]
  change ((witness3PiSub.act 0 unitIntervalZero).1 + 1) + ∫ y, y.1 ∂(witness3KernelMeasure
    (unitIntervalZero, witness3PiSub.act 0 unitIntervalZero)) = 2
  rw [integral_witness3KernelMeasure _ measurable_subtype_coe
      ⟨1, fun y ↦ abs_le.mpr ⟨by linarith [y.2.1], y.2.2⟩⟩,
    integral_unitIntervalLebesgue (fun y : ℝ ↦ y),
    show (fun y : ℝ ↦ y) = fun y : ℝ ↦ 0 + 1 * y + 0 * y ^ 2 from funext fun y ↦ by ring,
    integral_unitInterval_quad]
  simp; norm_num

/-- Without $T(\cdot \mid x, u) \ll \nu$, `witness3PiSub` is strictly suboptimal:
$J_0^\star(x_0) = 1/2 < 2 = J_0^{\pi_{\mathrm{sub}}}(x_0)$. -/
theorem witness3PiSub_strictly_suboptimal :
    bellmanValue witness3MDP 0 unitIntervalZero <
      expectedTrajCost witness3MDP witness3PiSub unitIntervalZero := by
  simp; norm_num

end Witness3

end ProbabilityTheory
