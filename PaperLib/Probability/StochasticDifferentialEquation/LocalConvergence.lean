module

public import PaperLib.Probability.BrownianMotion.EuclideanExit
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Process.Stopping
public import TauCeti.Probability.BrownianMotion.Filtered

import PaperLib.Probability.StochasticDifferentialEquation.EulerMaruyama
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.BrownianMotion.Integral.Elementary

/-!
# Multidimensional Euler--Maruyama Grids, Exit-Ball Stopping, and Local Convergence in Distribution

Develops multidimensional Euler--Maruyama discretizations on $\mathbb{R}^d$, exit-ball stopping
localization via `MeasureTheory.firstExitTime` and `MeasureTheory.stoppedProcess`, and local
convergence in distribution on $[0, T]$ (`ProbabilityTheory.TendstoLocallyInDistributionOn`).

1. **Multidimensional Euler--Maruyama schemes**: defines `multidimEulerStep`, `multidimEulerGrid`,
   and `multidimEulerCont` driven by `m` scalar processes, with telescoping, adaptedness, increment
   independence, $L^2(P)$ moment propagation under quadratic linear growth, and measurability.
2. **Exit-ball localization and local convergence**: defines `exitBallTime`, proves stopping-time
   and Borel measurability and stopped norm bounds, and introduces `TendstoLocallyInDistributionOn`
   with stopped convergence-in-measure and coupled sup-$L^2$ bridges plus witnesses.

## Main declarations

* `multidimEulerStep`, `multidimEulerStep_def`, `multidimEulerStep_apply`,
  `multidimEulerStep_zero_drift`, `multidimEulerStep_zero_volatility`.
* `multidimEulerGrid`, `multidimEulerGrid_def`, `multidimEulerGrid_zero`, `multidimEulerGrid_succ`,
  `multidimEulerGrid_eq_add_sum`, `stronglyMeasurable_multidimEulerGrid`,
  `indepFun_multidimEulerGrid_past_sub`, `indepFun_multidimEulerGrid_coord_past_sub`,
  `memLp_multidimEulerGrid`.
* `multidimEulerCont`, `multidimEulerCont_def`, `multidimEulerCont_apply`, `multidimEulerCont_zero`,
  `multidimEulerCont_grid`, `stronglyAdapted_multidimEulerCont`, `adapted_multidimEulerCont`,
  `measurable_multidimEulerCont`, `memLp_multidimEulerCont`.
* `exitBallTime`, `exitBallTime_def`, `exitBallTime_apply`, `exitBallTime_eq_sInf_norm`,
  `exitBallTime_le_of_norm_ge`, `exitBallTime_eq_zero_of_norm_ge`, `norm_lt_of_lt_exitBallTime`,
  `exitBallTime_pos_of_norm_lt`, `exitBallTime_le_iff_of_continuous`,
  `norm_stoppedProcess_exitBallTime_le`, `isStoppingTime_exitBallTime`, `measurable_exitBallTime`,
  `stronglyMeasurable_stoppedProcess_exitBallTime`, `measurable_stoppedProcess_exitBallTime`.
* `TendstoLocallyInDistributionOn`, `tendstoLocallyInDistributionOn_def`,
  `tendstoLocallyInDistributionOn_iff`,
  `TendstoLocallyInDistributionOn.tendstoInDistribution_finset`,
  `TendstoLocallyInDistributionOn.mono_left`, `TendstoLocallyInDistributionOn.mono_right`,
  `TendstoLocallyInDistributionOn.comp_tendsto`,
  `TendstoLocallyInDistributionOn.tendstoInDistribution_stopped_marginal`,
  `tendstoLocallyInDistributionOn_of_tendstoInMeasure_stopped`,
  `tendstoInDistribution_of_tendstoInL2_sup`,
  `tendstoLocallyInDistributionOn_of_stopped_tendstoInL2_sup`,
  `exists_tendstoLocallyInDistributionOn_witness`,
  `exists_not_tendstoLocallyInDistributionOn_witness`.
-/

public section

open Filter Finset MeasureTheory Metric Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Multidimensional Euler--Maruyama Grid and Continuous Interpolation -/

section MultidimEulerDefs

section
variable {d m : ℕ} (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (σ : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

/-- One-step multidimensional Euler--Maruyama update on `EuclideanSpace ℝ (Fin d)` driven by `m`
scalar increments `dw : Fin m → ℝ`: `x + dt • b x + ∑ j : Fin m, dw j • σ j x`. -/
def multidimEulerStep (x : EuclideanSpace ℝ (Fin d)) (dt : ℝ) (dw : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  x + dt • b x + ∑ j : Fin m, dw j • σ j x

/-- Definitional unfolding of `ProbabilityTheory.multidimEulerStep`. -/
theorem multidimEulerStep_def :
    multidimEulerStep b σ =
      fun x dt dw ↦ x + dt • b x + ∑ j : Fin m, dw j • σ j x := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.multidimEulerStep`. -/
@[simp, grind =]
theorem multidimEulerStep_apply (x : EuclideanSpace ℝ (Fin d)) (dt : ℝ) (dw : Fin m → ℝ) :
    multidimEulerStep b σ x dt dw = x + dt • b x + ∑ j : Fin m, dw j • σ j x := by rfl

end

/-- Under zero drift `b = 0`, `multidimEulerStep` reduces to the diffusive update. -/
theorem multidimEulerStep_zero_drift {d m : ℕ}
    (σ : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (dt : ℝ) (dw : Fin m → ℝ) :
    multidimEulerStep 0 σ x dt dw = x + ∑ j : Fin m, dw j • σ j x := by
  simp [multidimEulerStep_apply]

/-- Under zero dispersion `σ = 0`, `multidimEulerStep` reduces to the deterministic Euler step. -/
theorem multidimEulerStep_zero_volatility {d m : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (dt : ℝ) (dw : Fin m → ℝ) :
    multidimEulerStep b (0 : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      x dt dw = x + dt • b x := by
  simp [multidimEulerStep_apply]

section
variable {Ω : Type*} {d m : ℕ}
  (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (σ : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

/-- Recursive multidimensional Euler--Maruyama grid approximation started at `ξ` along time
partition `τ : ℕ → ℝ≥0` and `m` scalar driving processes `W : Fin m → ℝ≥0 → Ω → ℝ`. -/
def multidimEulerGrid (τ : ℕ → ℝ≥0) (W : Fin m → ℝ≥0 → Ω → ℝ)
    (ξ : Ω → EuclideanSpace ℝ (Fin d)) : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
  Nat.rec ξ fun n X ω ↦
    multidimEulerStep b σ (X ω) ((τ (n + 1) : ℝ) - τ n)
      (fun j ↦ W j (τ (n + 1)) ω - W j (τ n) ω)

/-- Definitional unfolding of `ProbabilityTheory.multidimEulerGrid`. -/
theorem multidimEulerGrid_def (τ : ℕ → ℝ≥0) (W : Fin m → ℝ≥0 → Ω → ℝ)
    (ξ : Ω → EuclideanSpace ℝ (Fin d)) :
    multidimEulerGrid b σ τ W ξ = Nat.rec ξ fun n X ω ↦
      multidimEulerStep b σ (X ω) ((τ (n + 1) : ℝ) - τ n)
        (fun j ↦ W j (τ (n + 1)) ω - W j (τ n) ω) := by rfl

/-- Initial grid value `multidimEulerGrid b σ τ W ξ 0 = ξ`. -/
@[simp, grind =]
theorem multidimEulerGrid_zero (τ : ℕ → ℝ≥0) (W : Fin m → ℝ≥0 → Ω → ℝ)
    (ξ : Ω → EuclideanSpace ℝ (Fin d)) :
    multidimEulerGrid b σ τ W ξ 0 = ξ := by rfl

/-- One-step recursion for `ProbabilityTheory.multidimEulerGrid` at step `n + 1`. -/
@[simp, grind =]
theorem multidimEulerGrid_succ (τ : ℕ → ℝ≥0) (W : Fin m → ℝ≥0 → Ω → ℝ)
    (ξ : Ω → EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) :
    multidimEulerGrid b σ τ W ξ (n + 1) ω =
      multidimEulerStep b σ (multidimEulerGrid b σ τ W ξ n ω) ((τ (n + 1) : ℝ) - τ n)
        (fun j ↦ W j (τ (n + 1)) ω - W j (τ n) ω) := by rfl

/-- Pathwise telescoping decomposition of `multidimEulerGrid` over `Finset.range n`. -/
theorem multidimEulerGrid_eq_add_sum (τ : ℕ → ℝ≥0) (W : Fin m → ℝ≥0 → Ω → ℝ)
    (ξ : Ω → EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) :
    multidimEulerGrid b σ τ W ξ n ω = ξ ω +
      (∑ k ∈ Finset.range n,
        ((τ (k + 1) : ℝ) - τ k) • b (multidimEulerGrid b σ τ W ξ k ω)) +
      ∑ k ∈ Finset.range n, ∑ j : Fin m,
        (W j (τ (k + 1)) ω - W j (τ k) ω) • σ j (multidimEulerGrid b σ τ W ξ k ω) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [multidimEulerGrid_succ, multidimEulerStep_apply, Finset.sum_range_succ,
      Finset.sum_range_succ]
    nth_rw 1 [ih]
    simp only [add_assoc]
    ac_rfl

/-- Piecewise-constant continuous-time multidimensional Euler--Maruyama interpolation with step
size `1 / L` evaluated at index `⌊t * L⌋₊`. -/
noncomputable def multidimEulerCont (L : ℕ) (W : Fin m → ℝ≥0 → Ω → ℝ)
    (ξ : Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  multidimEulerGrid b σ (fun k ↦ (k : ℝ≥0) / (L : ℝ≥0)) W ξ ⌊(t : ℝ) * (L : ℝ)⌋₊ ω

/-- Definitional unfolding of `ProbabilityTheory.multidimEulerCont`. -/
theorem multidimEulerCont_def (L : ℕ) (W : Fin m → ℝ≥0 → Ω → ℝ)
    (ξ : Ω → EuclideanSpace ℝ (Fin d)) :
    multidimEulerCont b σ L W ξ = fun (t : ℝ≥0) ω ↦
      multidimEulerGrid b σ (fun k ↦ (k : ℝ≥0) / (L : ℝ≥0)) W ξ
        ⌊(t : ℝ) * (L : ℝ)⌋₊ ω := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.multidimEulerCont`. -/
@[simp, grind =]
theorem multidimEulerCont_apply (L : ℕ) (W : Fin m → ℝ≥0 → Ω → ℝ)
    (ξ : Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) :
    multidimEulerCont b σ L W ξ t ω =
      multidimEulerGrid b σ (fun k ↦ (k : ℝ≥0) / (L : ℝ≥0)) W ξ
        ⌊(t : ℝ) * (L : ℝ)⌋₊ ω := by rfl

/-- At `t = 0`, `multidimEulerCont` coincides with the initial random vector `ξ`. -/
@[simp]
theorem multidimEulerCont_zero (L : ℕ) (W : Fin m → ℝ≥0 → Ω → ℝ)
    (ξ : Ω → EuclideanSpace ℝ (Fin d)) :
    multidimEulerCont b σ L W ξ 0 = ξ := by
  ext ω i; simp [multidimEulerCont_apply]

/-- For positive `0 < L`, `multidimEulerCont` at grid node `k / L` equals `multidimEulerGrid` at
step `k`. -/
theorem multidimEulerCont_grid {L : ℕ} (hL : 0 < L) (W : Fin m → ℝ≥0 → Ω → ℝ)
    (ξ : Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    multidimEulerCont b σ L W ξ ((k : ℝ≥0) / (L : ℝ≥0)) =
      multidimEulerGrid b σ (fun j ↦ (j : ℝ≥0) / (L : ℝ≥0)) W ξ k := by
  ext ω i
  have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  simp [multidimEulerCont_apply, div_mul_cancel₀ _ hL']

end

end MultidimEulerDefs

section MultidimEulerTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {d m N n : ℕ} {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {σ : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {τ : ℕ → ℝ≥0} {W : Fin m → ℝ≥0 → Ω → ℝ} {ξ : Ω → EuclideanSpace ℝ (Fin d)}

/-- Strong `ℱ (τ n)`-measurability of `multidimEulerGrid` for `n ≤ N` when `b, σ j` are
measurable, `τ` is monotone on `{0, ..., N}`, `W j` is `ℱ`-adapted, and `ξ` is strongly
`ℱ (τ 0)`-measurable. -/
theorem stronglyMeasurable_multidimEulerGrid (hb : Measurable b) (hσ : ∀ j, Measurable (σ j))
    (hτ : MonotoneOn τ (Set.Iic N)) (hW : ∀ j, Adapted ℱ (W j))
    (hξ : StronglyMeasurable[ℱ (τ 0)] ξ) (hn : n ≤ N) :
    StronglyMeasurable[ℱ (τ n)] (multidimEulerGrid b σ τ W ξ n) := by
  induction n with
  | zero => exact hξ
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hn
    have hstep : τ k ≤ τ (k + 1) := hτ hkN.le hkN (Nat.le_succ k)
    have hXk : StronglyMeasurable[ℱ (τ (k + 1))] (multidimEulerGrid b σ τ W ξ k) :=
      (ih hkN.le).mono (ℱ.mono hstep)
    have hc : StronglyMeasurable[ℱ (τ (k + 1))] (fun _ : Ω ↦ (τ (k + 1) : ℝ) - τ k) :=
      stronglyMeasurable_const
    have hdrift : StronglyMeasurable[ℱ (τ (k + 1))]
        (fun ω ↦ ((τ (k + 1) : ℝ) - τ k) • b (multidimEulerGrid b σ τ W ξ k ω)) :=
      hc.smul (hb.stronglyMeasurable.comp_measurable hXk.measurable)
    have hdiff : StronglyMeasurable[ℱ (τ (k + 1))]
        (fun ω ↦ ∑ j : Fin m, (W j (τ (k + 1)) ω - W j (τ k) ω) •
          σ j (multidimEulerGrid b σ τ W ξ k ω)) := by
      refine Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
      have hΔW : StronglyMeasurable[ℱ (τ (k + 1))] (fun ω ↦ W j (τ (k + 1)) ω - W j (τ k) ω) :=
        ((hW j).stronglyAdapted (τ (k + 1))).sub
          (((hW j).stronglyAdapted (τ k)).mono (ℱ.mono hstep))
      exact hΔW.smul ((hσ j).stronglyMeasurable.comp_measurable hXk.measurable)
    convert (hXk.add hdrift).add hdiff using 1
    ext ω i; simp [multidimEulerGrid_succ, multidimEulerStep_apply]

/-- Independence of the `n`-th multidimensional Euler--Maruyama iterate from any channel's
future Brownian increment `W j (τ (n + 1)) - W j (τ n)` for `n < N`. -/
theorem indepFun_multidimEulerGrid_past_sub (hb : Measurable b) (hσ : ∀ j, Measurable (σ j))
    (hτ : MonotoneOn τ (Set.Iic N)) (hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P)
    (hξ : StronglyMeasurable[ℱ (τ 0)] ξ) (hn : n < N) (j : Fin m) :
    IndepFun (multidimEulerGrid b σ τ W ξ n) (W j (τ (n + 1)) - W j (τ n)) P := by
  have hstep : τ n ≤ τ (n + 1) := hτ hn.le hn (Nat.le_succ n)
  have hXn := stronglyMeasurable_multidimEulerGrid hb hσ hτ (fun k ↦ (hW k).adapted) hξ hn.le
  exact (IndepFun_iff_Indep _ _ _).mpr
    (indep_of_indep_of_le_left ((hW j).indep_sub hstep).symm hXn.measurable.comap_le)

/-- Coordinatewise independence of `(multidimEulerGrid b σ τ W ξ n ·).ofLp i` from the future
Brownian increment `W j (τ (n + 1)) - W j (τ n)` for `n < N`. -/
theorem indepFun_multidimEulerGrid_coord_past_sub (hb : Measurable b)
    (hσ : ∀ j, Measurable (σ j)) (hτ : MonotoneOn τ (Set.Iic N))
    (hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P)
    (hξ : StronglyMeasurable[ℱ (τ 0)] ξ) (hn : n < N) (i : Fin d) (j : Fin m) :
    IndepFun (fun ω ↦ (multidimEulerGrid b σ τ W ξ n ω).ofLp i)
      (W j (τ (n + 1)) - W j (τ n)) P := by
  have hstep : τ n ≤ τ (n + 1) := hτ hn.le hn (Nat.le_succ n)
  have hXn := stronglyMeasurable_multidimEulerGrid hb hσ hτ (fun k ↦ (hW k).adapted) hξ hn.le
  exact ProbabilityTheory.indepFun_past_sub (hW j) hstep
    ((EuclideanSpace.proj i).continuous.stronglyMeasurable.comp_measurable hXn.measurable)

private lemma memLp_euclidean_comp_of_norm_sq_le [IsProbabilityMeasure P]
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hg : Measurable g)
    {K : ℝ} (hK : ∀ x, ‖g x‖ ^ 2 ≤ K * (1 + ‖x‖ ^ 2))
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 P) :
    MemLp (fun ω ↦ g (X ω)) 2 P := by
  have hgm : AEStronglyMeasurable (fun ω ↦ g (X ω)) P :=
    hg.stronglyMeasurable.aestronglyMeasurable.comp_aemeasurable hX.aemeasurable
  refine (memLp_two_iff_integrable_sq_norm hgm).mpr ?_
  refine (((integrable_const (1 : ℝ)).add hX.norm.integrable_sq).const_mul |K|).mono'
    (hgm.norm.pow 2) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (hK (X ω)).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))

private lemma memLp_smul_sub_of_filteredPreBrownian {s t : ℝ≥0} {W₀ : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W₀ P) (hst : s ≤ t)
    {Z : Ω → EuclideanSpace ℝ (Fin d)} (hZm : StronglyMeasurable[ℱ s] Z)
    (hZ₂ : MemLp Z 2 P) :
    MemLp (fun ω ↦ (W₀ t ω - W₀ s ω) • Z ω) 2 P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hΔm : StronglyMeasurable (fun ω ↦ W₀ t ω - W₀ s ω) :=
    ((hW.adapted.stronglyAdapted t).mono (ℱ.le t)).sub
      ((hW.adapted.stronglyAdapted s).mono (ℱ.le s))
  have hsm : AEStronglyMeasurable (fun ω ↦ (W₀ t ω - W₀ s ω) • Z ω) P :=
    ((hΔm.smul (hZm.mono (ℱ.le s))).aestronglyMeasurable)
  refine (memLp_two_iff_integrable_sq_norm hsm).mpr ?_
  have hcoord (i : Fin d) : MemLp (fun ω ↦ (Z ω).ofLp i * (W₀ t ω - W₀ s ω)) 2 P := by
    have hZim : StronglyMeasurable[ℱ s] (fun ω ↦ (Z ω).ofLp i) :=
      (EuclideanSpace.proj i).continuous.stronglyMeasurable.comp_measurable hZm.measurable
    have hZi₂ : MemLp (fun ω ↦ (Z ω).ofLp i) 2 P := by
      have hZim' : AEStronglyMeasurable (fun ω ↦ (Z ω).ofLp i) P :=
        (hZim.mono (ℱ.le s)).aestronglyMeasurable
      refine (memLp_two_iff_integrable_sq hZim').mpr ?_
      refine hZ₂.norm.integrable_sq.mono' (hZim'.pow 2) (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hle : |(Z ω).ofLp i| ≤ ‖Z ω‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (Z ω) i
      exact sq_le_sq' (abs_le.mp hle).1 (abs_le.mp hle).2
    exact hW.memLp_mul_sub hst hZim hZi₂
  refine (integrable_finsetSum Finset.univ fun i _ ↦ (hcoord i).integrable_sq).congr
    (Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs, mul_comm]

/-- Uniform $L^2(P)$ moment propagation of `multidimEulerGrid` up to step `N` under quadratic
linear growth of `b` and `σ j` over filtered pre-Brownian drivers. -/
theorem memLp_multidimEulerGrid [IsProbabilityMeasure P] (hb : Measurable b)
    (hσ : ∀ j, Measurable (σ j)) {K : ℝ} (hb_growth : ∀ x, ‖b x‖ ^ 2 ≤ K * (1 + ‖x‖ ^ 2))
    (hσ_growth : ∀ j x, ‖σ j x‖ ^ 2 ≤ K * (1 + ‖x‖ ^ 2))
    (hτ : MonotoneOn τ (Set.Iic N)) (hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P)
    (hξm : StronglyMeasurable[ℱ (τ 0)] ξ) (hξ₂ : MemLp ξ 2 P) (hn : n ≤ N) :
    MemLp (multidimEulerGrid b σ τ W ξ n) 2 P := by
  induction n with
  | zero => exact hξ₂
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hn
    have hstep : τ k ≤ τ (k + 1) := hτ hkN.le hkN (Nat.le_succ k)
    have hXk : MemLp (multidimEulerGrid b σ τ W ξ k) 2 P := ih hkN.le
    have hXkm : StronglyMeasurable[ℱ (τ k)] (multidimEulerGrid b σ τ W ξ k) :=
      stronglyMeasurable_multidimEulerGrid hb hσ hτ (fun j ↦ (hW j).adapted) hξm hkN.le
    have hdrift : MemLp
        (fun ω ↦ ((τ (k + 1) : ℝ) - τ k) • b (multidimEulerGrid b σ τ W ξ k ω)) 2 P :=
      (memLp_euclidean_comp_of_norm_sq_le hb hb_growth hXk).const_smul ((τ (k + 1) : ℝ) - τ k)
    have hdiff : MemLp (fun ω ↦ ∑ j : Fin m, (W j (τ (k + 1)) ω - W j (τ k) ω) •
        σ j (multidimEulerGrid b σ τ W ξ k ω)) 2 P := by
      refine memLp_finsetSum Finset.univ fun j _ ↦ ?_
      exact memLp_smul_sub_of_filteredPreBrownian (hW j) hstep
        ((hσ j).stronglyMeasurable.comp_measurable hXkm.measurable)
        (memLp_euclidean_comp_of_norm_sq_le (hσ j) (hσ_growth j) hXk)
    convert (hXk.add hdrift).add hdiff using 1
    ext ω i; simp [multidimEulerGrid_succ, multidimEulerStep_apply]

private lemma monotone_uniformGrid (L : ℕ) : Monotone (fun k : ℕ ↦ (k : ℝ≥0) / (L : ℝ≥0)) :=
  fun _ _ hab ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) bot_le

private lemma uniformGrid_floor_le (L : ℕ) (t : ℝ≥0) :
    (⌊(t : ℝ) * (L : ℝ)⌋₊ : ℝ≥0) / (L : ℝ≥0) ≤ t := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  · rw [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
    exact (div_le_iff₀ (Nat.cast_pos.mpr hL)).mpr (Nat.floor_le (by positivity))

/-- Strong `ℱ`-adaptedness of `multidimEulerCont b σ L W ξ` for every `L : ℕ`. -/
theorem stronglyAdapted_multidimEulerCont (hb : Measurable b) (hσ : ∀ j, Measurable (σ j))
    (L : ℕ) (hW : ∀ j, Adapted ℱ (W j)) (hξ : StronglyMeasurable[ℱ 0] ξ) :
    StronglyAdapted ℱ (multidimEulerCont b σ L W ξ) := by
  intro t
  let n : ℕ := ⌊(t : ℝ) * (L : ℝ)⌋₊
  have h0 : ((0 : ℕ) : ℝ≥0) / (L : ℝ≥0) = 0 := by simp
  have hξ0 : StronglyMeasurable[ℱ (((0 : ℕ) : ℝ≥0) / (L : ℝ≥0))] ξ := h0.symm ▸ hξ
  exact (stronglyMeasurable_multidimEulerGrid (N := n) hb hσ
    (fun _ _ _ _ hij ↦ monotone_uniformGrid L hij) hW hξ0 le_rfl).mono
    (ℱ.mono (uniformGrid_floor_le L t))

/-- Adaptedness of `multidimEulerCont b σ L W ξ` to `ℱ` for every `L : ℕ`. -/
theorem adapted_multidimEulerCont (hb : Measurable b) (hσ : ∀ j, Measurable (σ j))
    (L : ℕ) (hW : ∀ j, Adapted ℱ (W j)) (hξ : StronglyMeasurable[ℱ 0] ξ) :
    Adapted ℱ (multidimEulerCont b σ L W ξ) :=
  (stronglyAdapted_multidimEulerCont hb hσ L hW hξ).adapted

/-- Measurability of `multidimEulerCont b σ L W ξ t` when coefficients, `W`, and `ξ` are
measurable. -/
@[fun_prop]
theorem measurable_multidimEulerCont (hb : Measurable b) (hσ : ∀ j, Measurable (σ j))
    (L : ℕ) (hW : ∀ j t, Measurable (W j t)) (hξ : Measurable ξ) (t : ℝ≥0) :
    Measurable (multidimEulerCont b σ L W ξ t) := by
  let cℱ : Filtration ℝ≥0 mΩ :=
    { seq := fun _ ↦ mΩ, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ le_rfl }
  exact adapted_multidimEulerCont (ℱ := cℱ) hb hσ L (fun j s ↦ hW j s) hξ.stronglyMeasurable t

/-- Square-integrability of `multidimEulerCont b σ L W ξ t` under quadratic linear growth of
`b` and `σ j` over filtered pre-Brownian drivers. -/
theorem memLp_multidimEulerCont [IsProbabilityMeasure P] (hb : Measurable b)
    (hσ : ∀ j, Measurable (σ j)) {K : ℝ} (hb_growth : ∀ x, ‖b x‖ ^ 2 ≤ K * (1 + ‖x‖ ^ 2))
    (hσ_growth : ∀ j x, ‖σ j x‖ ^ 2 ≤ K * (1 + ‖x‖ ^ 2))
    (L : ℕ) (hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P)
    (hξm : StronglyMeasurable[ℱ 0] ξ) (hξ₂ : MemLp ξ 2 P) (t : ℝ≥0) :
    MemLp (multidimEulerCont b σ L W ξ t) 2 P := by
  rw [multidimEulerCont_def]; dsimp only
  have h0 : ((0 : ℕ) : ℝ≥0) / (L : ℝ≥0) = 0 := by simp
  have hξ0 : StronglyMeasurable[ℱ (((0 : ℕ) : ℝ≥0) / (L : ℝ≥0))] ξ := h0.symm ▸ hξm
  exact memLp_multidimEulerGrid (N := ⌊(t : ℝ) * (L : ℝ)⌋₊) hb hσ hb_growth hσ_growth
    (fun _ _ _ _ hij ↦ monotone_uniformGrid L hij) hW hξ0 hξ₂ le_rfl

end MultidimEulerTheory

/-! ### 2. Exit-Ball Localization and Local Convergence in Distribution -/

section ExitBallTime

variable {Ω E : Type*} [NormedAddCommGroup E]

/-- First exit time of `X : ℝ≥0 → Ω → E` from the open ball `Metric.ball 0 r`. -/
noncomputable def exitBallTime (X : ℝ≥0 → Ω → E) (r : ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  MeasureTheory.firstExitTime X (Metric.ball 0 r) ω

/-- Definitional unfolding of `ProbabilityTheory.exitBallTime`. -/
theorem exitBallTime_def (X : ℝ≥0 → Ω → E) (r : ℝ) :
    exitBallTime X r = MeasureTheory.firstExitTime X (Metric.ball 0 r) := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.exitBallTime`. -/
@[simp, grind =]
theorem exitBallTime_apply (X : ℝ≥0 → Ω → E) (r : ℝ) (ω : Ω) :
    exitBallTime X r ω = MeasureTheory.firstExitTime X (Metric.ball 0 r) ω := by rfl

/-- Norm-threshold characterization of `exitBallTime`:
`exitBallTime X r ω = sInf {(t : WithTop ℝ≥0) | ∃ s : ℝ≥0, t = s ∧ r ≤ ‖X s ω‖}`. -/
theorem exitBallTime_eq_sInf_norm (X : ℝ≥0 → Ω → E) (r : ℝ) (ω : Ω) :
    exitBallTime X r ω = sInf {(t : WithTop ℝ≥0) | ∃ s : ℝ≥0, t = s ∧ r ≤ ‖X s ω‖} := by
  rw [exitBallTime_apply, MeasureTheory.firstExitTime_apply]
  congr 1; ext t; simp [Metric.mem_ball, dist_zero_right]

/-- If `r ≤ ‖X s ω‖` at time `s : ℝ≥0`, then `exitBallTime X r ω ≤ s`. -/
theorem exitBallTime_le_of_norm_ge {X : ℝ≥0 → Ω → E} {r : ℝ} {ω : Ω} {s : ℝ≥0}
    (hs : r ≤ ‖X s ω‖) : exitBallTime X r ω ≤ (s : WithTop ℝ≥0) :=
  (exitBallTime_apply X r ω).symm ▸ MeasureTheory.firstExitTime_le_of_notMem
    (by simpa [Metric.mem_ball, dist_zero_right] using hs)

/-- If `r ≤ ‖X 0 ω‖`, then `exitBallTime X r ω = 0`. -/
theorem exitBallTime_eq_zero_of_norm_ge {X : ℝ≥0 → Ω → E} {r : ℝ} {ω : Ω}
    (h0 : r ≤ ‖X 0 ω‖) : exitBallTime X r ω = 0 :=
  (exitBallTime_apply X r ω).symm ▸ MeasureTheory.firstExitTime_eq_zero_of_notMem
    (by simpa [Metric.mem_ball, dist_zero_right] using h0)

/-- At any finite time `s < exitBallTime X r ω`, one has `‖X s ω‖ < r`. -/
theorem norm_lt_of_lt_exitBallTime {X : ℝ≥0 → Ω → E} {r : ℝ} {ω : Ω} {s : ℝ≥0}
    (hs : (s : WithTop ℝ≥0) < exitBallTime X r ω) : ‖X s ω‖ < r := by
  rw [exitBallTime_apply] at hs
  simpa [Metric.mem_ball, dist_zero_right] using MeasureTheory.mem_of_lt_firstExitTime hs

/-- For continuous sample paths starting inside `Metric.ball 0 r`, `0 < exitBallTime X r ω`. -/
theorem exitBallTime_pos_of_norm_lt {X : ℝ≥0 → Ω → E} {r : ℝ} {ω : Ω}
    (hcont : Continuous (X · ω)) (h0 : ‖X 0 ω‖ < r) : 0 < exitBallTime X r ω :=
  (exitBallTime_apply X r ω).symm ▸ MeasureTheory.firstExitTime_pos_of_mem Metric.isOpen_ball hcont
    (by simpa [Metric.mem_ball, dist_zero_right] using h0)

/-- For continuous sample paths, `exitBallTime X r ω ≤ t` holds iff `∃ u ≤ t, r ≤ ‖X u ω‖`. -/
theorem exitBallTime_le_iff_of_continuous {X : ℝ≥0 → Ω → E} {r : ℝ} {ω : Ω}
    (hcont : Continuous (X · ω)) (t : ℝ≥0) :
    exitBallTime X r ω ≤ (t : WithTop ℝ≥0) ↔ ∃ u : ℝ≥0, u ≤ t ∧ r ≤ ‖X u ω‖ := by
  rw [exitBallTime_apply, MeasureTheory.firstExitTime_le_iff_of_isOpen Metric.isOpen_ball hcont]
  simp [Metric.mem_ball, dist_zero_right]

/-- For continuous paths starting in `Metric.closedBall 0 r`, the stopped process at
`exitBallTime X r` stays in `Metric.closedBall 0 r` at all times. -/
theorem norm_stoppedProcess_exitBallTime_le {X : ℝ≥0 → Ω → E} {r : ℝ} {ω : Ω}
    (hcont : Continuous (X · ω)) (h0 : ‖X 0 ω‖ ≤ r) (t : ℝ≥0) :
    ‖MeasureTheory.stoppedProcess X (exitBallTime X r) t ω‖ ≤ r := by
  have h_le_time : ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ exitBallTime X r ω → ‖X s ω‖ ≤ r := by
    intro s hs; rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ s) with rfl | hs_pos
    · exact h0
    · have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs_pos⟩
      have hmem : X s ω ∈ Metric.closedBall (0 : E) r :=
        Metric.isClosed_closedBall.mem_of_tendsto hcont.continuousAt.continuousWithinAt.tendsto
          (eventually_nhdsWithin_of_forall fun u hu ↦ by
            have hu_lt : (u : WithTop ℝ≥0) < exitBallTime X r ω :=
              (WithTop.coe_lt_coe.mpr (Set.mem_Iio.mp hu)).trans_le hs
            simpa [Metric.mem_closedBall, dist_zero_right] using
              (norm_lt_of_lt_exitBallTime hu_lt).le)
      simpa [Metric.mem_closedBall, dist_zero_right] using hmem
  rcases le_or_gt (t : WithTop ℝ≥0) (exitBallTime X r ω) with ht | ht
  · rw [MeasureTheory.stoppedProcess_eq_of_le ht]; exact h_le_time t ht
  · rw [MeasureTheory.stoppedProcess_eq_of_ge ht.le]
    have hlt_top : exitBallTime X r ω < ⊤ := ht.trans (WithTop.coe_lt_top t)
    cases hτ : exitBallTime X r ω with
    | top => exact absurd hτ hlt_top.ne
    | coe s => rw [WithTop.untopA, WithTop.untopD_coe]; exact h_le_time s (by rw [hτ])

end ExitBallTime

section ExitBallMeasurability

variable {Ω E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {mΩ : MeasurableSpace Ω}

/-- `exitBallTime X r` is an `ℱ`-stopping time for every `ℱ`-adapted continuous-path process `X`. -/
theorem isStoppingTime_exitBallTime [OpensMeasurableSpace E] {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → E} (hX : Adapted ℱ X) (hcont : ∀ ω, Continuous (X · ω)) (r : ℝ) :
    IsStoppingTime ℱ (exitBallTime X r) :=
  (exitBallTime_def X r).symm ▸ hX.isStoppingTime_firstExitTime hcont Metric.isOpen_ball

/-- `exitBallTime X r` is Borel measurable whenever every `X t` is measurable and paths are
continuous. -/
@[fun_prop]
theorem measurable_exitBallTime [OpensMeasurableSpace E] {X : ℝ≥0 → Ω → E}
    (hmeas : ∀ t, Measurable (X t)) (hcont : ∀ ω, Continuous (X · ω)) (r : ℝ) :
    Measurable (exitBallTime X r) := by
  rw [exitBallTime_def]
  exact MeasureTheory.measurable_firstExitTime hmeas hcont Metric.isOpen_ball

/-- The stopped process `stoppedProcess X (exitBallTime X r) t` is strongly measurable whenever
`X` has measurable evaluations and continuous paths in a second-countable Borel space. -/
theorem stronglyMeasurable_stoppedProcess_exitBallTime [SecondCountableTopology E] [BorelSpace E]
    {X : ℝ≥0 → Ω → E} (hmeas : ∀ t, Measurable (X t)) (hcont : ∀ ω, Continuous (X · ω))
    (r : ℝ) (t : ℝ≥0) :
    StronglyMeasurable (MeasureTheory.stoppedProcess X (exitBallTime X r) t) := by
  let cℱ : Filtration ℝ≥0 mΩ :=
    { seq := fun _ ↦ mΩ, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ le_rfl }
  have hX_sa : StronglyAdapted cℱ X := fun s ↦ (hmeas s).stronglyMeasurable
  exact hX_sa.stronglyMeasurable_stoppedProcess hcont
    (isStoppingTime_exitBallTime hX_sa.adapted hcont r) t

/-- Measurability of `stoppedProcess X (exitBallTime X r) t` for measurable continuous-path
processes. -/
@[fun_prop]
theorem measurable_stoppedProcess_exitBallTime [SecondCountableTopology E] [BorelSpace E]
    {X : ℝ≥0 → Ω → E} (hmeas : ∀ t, Measurable (X t)) (hcont : ∀ ω, Continuous (X · ω))
    (r : ℝ) (t : ℝ≥0) :
    Measurable (MeasureTheory.stoppedProcess X (exitBallTime X r) t) :=
  (stronglyMeasurable_stoppedProcess_exitBallTime hmeas hcont r t).measurable

end ExitBallMeasurability

section LocalConvergenceInDistribution

section TendstoLocAPI

variable {ι Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- **Local convergence in distribution on `[0, T]`**: for every radius `r > 0` and finite subset
`I ⊆ [0, T]`, the finite-dimensional marginals of `stoppedProcess (X i) (exitBallTime (X i) r)`
converge in distribution to those of `stoppedProcess Y (exitBallTime Y r)` along `l`. -/
def TendstoLocallyInDistributionOn (X : ι → ℝ≥0 → Ω → E) (l : Filter ι) (Y : ℝ≥0 → Ω' → E)
    (P : ι → Measure Ω) [∀ i, IsProbabilityMeasure (P i)]
    (P' : Measure Ω') [IsProbabilityMeasure P'] (T : ℝ≥0) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ I : Finset ℝ≥0, (↑I : Set ℝ≥0) ⊆ Set.Icc 0 T →
    MeasureTheory.TendstoInDistribution
      (fun i ω (t : I) ↦ MeasureTheory.stoppedProcess (X i) (exitBallTime (X i) r) t ω) l
      (fun ω (t : I) ↦ MeasureTheory.stoppedProcess Y (exitBallTime Y r) t ω) P P'

/-- Definitional unfolding of `ProbabilityTheory.TendstoLocallyInDistributionOn`. -/
theorem tendstoLocallyInDistributionOn_def (X : ι → ℝ≥0 → Ω → E) (l : Filter ι)
    (Y : ℝ≥0 → Ω' → E) (P : ι → Measure Ω) [∀ i, IsProbabilityMeasure (P i)]
    (P' : Measure Ω') [IsProbabilityMeasure P'] (T : ℝ≥0) :
    TendstoLocallyInDistributionOn X l Y P P' T =
      (∀ r : ℝ, 0 < r → ∀ I : Finset ℝ≥0, (↑I : Set ℝ≥0) ⊆ Set.Icc 0 T →
        MeasureTheory.TendstoInDistribution
          (fun i ω (t : I) ↦ MeasureTheory.stoppedProcess (X i) (exitBallTime (X i) r) t ω) l
          (fun ω (t : I) ↦ MeasureTheory.stoppedProcess Y (exitBallTime Y r) t ω) P P') := by rfl

/-- Characterization of `ProbabilityTheory.TendstoLocallyInDistributionOn`. -/
@[simp]
theorem tendstoLocallyInDistributionOn_iff (X : ι → ℝ≥0 → Ω → E) (l : Filter ι)
    (Y : ℝ≥0 → Ω' → E) (P : ι → Measure Ω) [∀ i, IsProbabilityMeasure (P i)]
    (P' : Measure Ω') [IsProbabilityMeasure P'] (T : ℝ≥0) :
    TendstoLocallyInDistributionOn X l Y P P' T ↔
      ∀ r : ℝ, 0 < r → ∀ I : Finset ℝ≥0, (↑I : Set ℝ≥0) ⊆ Set.Icc 0 T →
        MeasureTheory.TendstoInDistribution
          (fun i ω (t : I) ↦ MeasureTheory.stoppedProcess (X i) (exitBallTime (X i) r) t ω) l
          (fun ω (t : I) ↦ MeasureTheory.stoppedProcess Y (exitBallTime Y r) t ω) P P' := by rfl

/-- Extracting finite-dimensional stopped `TendstoInDistribution` from
`TendstoLocallyInDistributionOn`. -/
theorem TendstoLocallyInDistributionOn.tendstoInDistribution_finset
    {X : ι → ℝ≥0 → Ω → E} {l : Filter ι} {Y : ℝ≥0 → Ω' → E}
    {P : ι → Measure Ω} [∀ i, IsProbabilityMeasure (P i)]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {T : ℝ≥0}
    (h : TendstoLocallyInDistributionOn X l Y P P' T)
    {r : ℝ} (hr : 0 < r) {I : Finset ℝ≥0} (hI : (↑I : Set ℝ≥0) ⊆ Set.Icc 0 T) :
    MeasureTheory.TendstoInDistribution
      (fun i ω (t : I) ↦ MeasureTheory.stoppedProcess (X i) (exitBallTime (X i) r) t ω) l
      (fun ω (t : I) ↦ MeasureTheory.stoppedProcess Y (exitBallTime Y r) t ω) P P' :=
  h r hr I hI

/-- Local convergence in distribution is antitone in the filter argument. -/
theorem TendstoLocallyInDistributionOn.mono_left
    {X : ι → ℝ≥0 → Ω → E} {l₁ l₂ : Filter ι} {Y : ℝ≥0 → Ω' → E}
    {P : ι → Measure Ω} [∀ i, IsProbabilityMeasure (P i)]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {T : ℝ≥0}
    (h : TendstoLocallyInDistributionOn X l₂ Y P P' T) (hl : l₁ ≤ l₂) :
    TendstoLocallyInDistributionOn X l₁ Y P P' T := fun r hr I hI ↦
  let hfin := h r hr I hI
  ⟨hfin.forall_aemeasurable, hfin.aemeasurable_limit, hfin.tendsto.mono_left hl⟩

/-- Local convergence in distribution is monotone downwards in the time horizon `T`. -/
theorem TendstoLocallyInDistributionOn.mono_right
    {X : ι → ℝ≥0 → Ω → E} {l : Filter ι} {Y : ℝ≥0 → Ω' → E}
    {P : ι → Measure Ω} [∀ i, IsProbabilityMeasure (P i)]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {T₁ T₂ : ℝ≥0}
    (h : TendstoLocallyInDistributionOn X l Y P P' T₂) (hT : T₁ ≤ T₂) :
    TendstoLocallyInDistributionOn X l Y P P' T₁ := fun r hr I hI ↦
  h r hr I (hI.trans (Set.Icc_subset_Icc_right hT))

/-- Precomposing the index filter preserves `TendstoLocallyInDistributionOn`. -/
theorem TendstoLocallyInDistributionOn.comp_tendsto {κ : Type*}
    {X : ι → ℝ≥0 → Ω → E} {l : Filter ι} {l' : Filter κ} {u : κ → ι} {Y : ℝ≥0 → Ω' → E}
    {P : ι → Measure Ω} [∀ i, IsProbabilityMeasure (P i)]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {T : ℝ≥0}
    (h : TendstoLocallyInDistributionOn X l Y P P' T) (hu : Tendsto u l' l) :
    TendstoLocallyInDistributionOn (fun k ↦ X (u k)) l' Y (fun k ↦ P (u k)) P' T :=
  fun r hr I hI ↦
    let hfin := h r hr I hI
    ⟨fun k ↦ hfin.forall_aemeasurable (u k), hfin.aemeasurable_limit, hfin.tendsto.comp hu⟩

end TendstoLocAPI

/-- **Stopped marginal convergence in distribution**: if `X` converges locally in distribution to
`Y` on `[0, T]`, then for every `r > 0` and `t ≤ T`, the stopped marginal converges in
distribution. -/
theorem TendstoLocallyInDistributionOn.tendstoInDistribution_stopped_marginal {ι Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {X : ι → ℝ≥0 → Ω → E} {l : Filter ι} {Y : ℝ≥0 → Ω' → E}
    {P : ι → Measure Ω} [∀ i, IsProbabilityMeasure (P i)]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {T : ℝ≥0}
    (h : TendstoLocallyInDistributionOn X l Y P P' T)
    {r : ℝ} (hr : 0 < r) {t : ℝ≥0} (ht : t ≤ T) :
    MeasureTheory.TendstoInDistribution
      (fun i ω ↦ MeasureTheory.stoppedProcess (X i) (exitBallTime (X i) r) t ω) l
      (fun ω ↦ MeasureTheory.stoppedProcess Y (exitBallTime Y r) t ω) P P' := by
  let I : Finset ℝ≥0 := {t}
  have hI : (↑I : Set ℝ≥0) ⊆ Set.Icc 0 T := by
    intro s hs; simp only [I, Finset.coe_singleton, Set.mem_singleton_iff] at hs
    rw [hs]; exact ⟨bot_le, ht⟩
  exact (h r hr I hI).continuous_comp (g := fun f : I → E ↦ f ⟨t, Finset.mem_singleton_self t⟩)
    (continuous_apply (⟨t, Finset.mem_singleton_self t⟩ : I))

private lemma tendsto_finset_sum_zero_ennreal {ι α : Type*} {l : Filter ι} (s : Finset α)
    (f : α → ι → ℝ≥0∞) (hf : ∀ a ∈ s, Tendsto (f a) l (𝓝 0)) :
    Tendsto (fun i ↦ ∑ a ∈ s, f a i) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha, zero_add] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- **Local convergence in distribution from stopped convergence in measure**: on a common
probability space `(Ω, P)`, if for every `r > 0` and `t ≤ T` the stopped processes are
`AEMeasurable` and converge in `P`-measure along a countably generated filter `l`, then `X`
converges locally in distribution to `Y` on `[0, T]`. -/
theorem tendstoLocallyInDistributionOn_of_tendstoInMeasure_stopped {ι Ω E : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {X : ι → ℝ≥0 → Ω → E} {l : Filter ι} [l.IsCountablyGenerated] {Y : ℝ≥0 → Ω → E}
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0}
    (hX_meas : ∀ i, ∀ r > 0, ∀ t ≤ T,
      AEMeasurable (MeasureTheory.stoppedProcess (X i) (exitBallTime (X i) r) t) P)
    (hY_meas : ∀ r > 0, ∀ t ≤ T,
      AEMeasurable (MeasureTheory.stoppedProcess Y (exitBallTime Y r) t) P)
    (htend : ∀ r > 0, ∀ t ≤ T,
      TendstoInMeasure P (fun i ↦ MeasureTheory.stoppedProcess (X i) (exitBallTime (X i) r) t)
        l (MeasureTheory.stoppedProcess Y (exitBallTime Y r) t)) :
    TendstoLocallyInDistributionOn X l Y (fun _ ↦ P) P T := by
  intro r hr I hI
  let Xr (i : ι) (t : ℝ≥0) (ω : Ω) := MeasureTheory.stoppedProcess (X i) (exitBallTime (X i) r) t ω
  let Yr (t : ℝ≥0) (ω : Ω) := MeasureTheory.stoppedProcess Y (exitBallTime Y r) t ω
  have hX_pi (i : ι) : AEMeasurable (fun ω (t : I) ↦ Xr i t ω) P :=
    aemeasurable_pi_iff.mpr fun t ↦ hX_meas i r hr t.1 (hI t.2).2
  have hY_pi : AEMeasurable (fun ω (t : I) ↦ Yr t ω) P :=
    aemeasurable_pi_iff.mpr fun t ↦ hY_meas r hr t.1 (hI t.2).2
  refine TendstoInMeasure.tendstoInDistribution_of_aemeasurable (fun ε hε ↦ ?_) hX_pi hY_pi
  have hle (i : ι) :
      P {ω | ε ≤ edist (fun t : I ↦ Xr i t ω) (fun t : I ↦ Yr t ω)} ≤
        ∑ t : I, P {ω | ε ≤ edist (Xr i t.1 ω) (Yr t.1 ω)} := by
    have hsub : {ω | ε ≤ edist (fun t : I ↦ Xr i t ω) (fun t : I ↦ Yr t ω)} ⊆
        ⋃ t : I, {ω | ε ≤ edist (Xr i t.1 ω) (Yr t.1 ω)} := by
      intro ω hω; simp only [Set.mem_ofPred_eq, edist_pi_def] at hω
      by_contra hnot; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
      exact hω.not_gt ((Finset.sup_lt_iff hε).mpr fun t _ ↦ hnot t)
    exact (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
  let g : I → ι → ℝ≥0∞ := fun t i ↦ P {ω | ε ≤ edist (Xr i t.1 ω) (Yr t.1 ω)}
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_finset_sum_zero_ennreal Finset.univ g fun t _ ↦ htend r hr t.1 (hI t.2).2 ε hε)
    (fun _ ↦ bot_le) hle

private lemma bddAbove_range_iSup_mem_finset {α : Type*} (I : Finset α) (f : α → ℝ) :
    BddAbove (Set.range fun t : α ↦ ⨆ (_ : t ∈ I), f t) := by
  classical
  refine ((I.image f).finite_toSet.insert 0).bddAbove.mono ?_
  rintro y ⟨t, ht⟩; rw [← ht]; dsimp only
  by_cases hmem : t ∈ I
  · rw [ciSup_pos (f := fun _ ↦ f t) hmem]
    exact Or.inr (Finset.mem_coe.mpr (Finset.mem_image_of_mem f hmem))
  · simp [hmem]

private lemma nonneg_iSup_mem_finset {α : Type*} (I : Finset α) {f : α → ℝ}
    (hf : ∀ t ∈ I, 0 ≤ f t) : 0 ≤ ⨆ t ∈ I, f t := by
  by_cases hI : I.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hI
    have hle : f t₀ = ⨆ (_ : t₀ ∈ I), f t₀ := (ciSup_pos (f := fun _ ↦ f t₀) ht₀).symm
    exact (hf t₀ ht₀).trans (hle ▸ le_ciSup (bddAbove_range_iSup_mem_finset I f) t₀)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hI]; simp

private lemma le_iSup_mem_finset {α : Type*} (I : Finset α) (f : α → ℝ)
    {t : α} (ht : t ∈ I) : f t ≤ ⨆ s ∈ I, f s := by
  have hle : f t = ⨆ (_ : t ∈ I), f t := (ciSup_pos (f := fun _ ↦ f t) ht).symm
  exact hle ▸ le_ciSup (bddAbove_range_iSup_mem_finset I f) t

/-- **Coupled sup-$L^2$ convergence implies finite-marginal convergence in distribution**:
if `X i` has an identically distributed coupling `Xtilde i` on `(Ω', P')` on `I` with
`∫ ω, (⨆ t ∈ I, ‖Xtilde i t ω - Y t ω‖ ^ 2) ∂P' → 0`, then `(fun t : I ↦ X i t)` converges in
distribution to `(fun t : I ↦ Y t)`. -/
theorem tendstoInDistribution_of_tendstoInL2_sup
    {ι Ω' E : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] [MeasurableSpace Ω']
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {I : Finset ℝ≥0} {X : (i : ι) → ℝ≥0 → Ω i → E}
    {Xtilde : ι → ℝ≥0 → Ω' → E} {Y : ℝ≥0 → Ω' → E}
    {l : Filter ι} [l.IsCountablyGenerated]
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    (h_ident : ∀ i, IdentDistrib
      (fun ω (t : I) ↦ Xtilde i t ω) (fun ω (t : I) ↦ X i t ω) P' (P i))
    (hY_meas : AEMeasurable (fun ω (t : I) ↦ Y t ω) P')
    (h_int : ∀ᶠ i in l, Integrable (fun ω ↦ ⨆ t ∈ I, ‖Xtilde i t ω - Y t ω‖ ^ 2) P')
    (h_tend : Tendsto (fun i ↦ ∫ ω, (⨆ t ∈ I, ‖Xtilde i t ω - Y t ω‖ ^ 2) ∂P') l (𝓝 0)) :
    MeasureTheory.TendstoInDistribution
      (fun i ω (t : I) ↦ X i t ω) l (fun ω (t : I) ↦ Y t ω) P P' := by
  let F : ι → Ω' → (I → E) := fun i ω t ↦ Xtilde i t.1 ω
  let G : Ω' → (I → E) := fun ω t ↦ Y t.1 ω
  let S : ι → Ω' → ℝ := fun i ω ↦ ⨆ t ∈ I, ‖Xtilde i t ω - Y t ω‖ ^ 2
  have hS_nonneg : ∀ i ω, 0 ≤ S i ω := fun i ω ↦ nonneg_iSup_mem_finset I fun _ _ ↦ sq_nonneg _
  have hnorm_le : ∀ i ω, ‖F i ω - G ω‖ ^ 2 ≤ S i ω := fun i ω ↦ by
    have hpi : ‖F i ω - G ω‖ ≤ Real.sqrt (S i ω) :=
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun t ↦
        Real.le_sqrt_of_sq_le (le_iSup_mem_finset I (fun s ↦ ‖Xtilde i s ω - Y s ω‖ ^ 2) t.2)
    calc ‖F i ω - G ω‖ ^ 2 ≤ (Real.sqrt (S i ω)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hpi 2
      _ = S i ω := Real.sq_sqrt (hS_nonneg i ω)
  have h_in_meas : TendstoInMeasure P' F l G := by
    rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    have hbound : ∀ᶠ i in l, P'.real {ω | ε ≤ ‖F i ω - G ω‖} ≤ (ε ^ 2)⁻¹ * ∫ ω, S i ω ∂P' := by
      filter_upwards [h_int] with i hi_int
      have hsub : {ω | ε ≤ ‖F i ω - G ω‖} ⊆ {ω | ε ^ 2 ≤ S i ω} :=
        fun ω hω ↦ (pow_le_pow_left₀ hε.le hω 2).trans (hnorm_le i ω)
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall (hS_nonneg i))
        hi_int (ε ^ 2)
      rw [← le_div_iff₀' hε2, div_eq_inv_mul] at hmarkov
      exact (measureReal_mono hsub).trans hmarkov
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using h_tend.const_mul (ε ^ 2)⁻¹)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound
  have h_dist := h_in_meas.tendstoInDistribution_of_aemeasurable
    (fun i ↦ (h_ident i).aemeasurable_fst) hY_meas
  refine ⟨fun i ↦ (h_ident i).aemeasurable_snd, hY_meas, ?_⟩
  have hmap_eq : (fun i ↦ (⟨(P i).map (fun ω (t : I) ↦ X i t ω), inferInstance⟩ :
      ProbabilityMeasure (I → E))) = fun i ↦ ⟨P'.map (F i), inferInstance⟩ := by
    funext i; exact Subtype.ext (h_ident i).map_eq.symm
  rw [hmap_eq]; exact h_dist.tendsto

/-- **Local convergence in distribution from coupled stopped sup-$L^2$ convergence**:
if for every `r > 0` and finite `I ⊆ [0, T]` the stopped processes of `X i` admit identically
distributed couplings on `(Ω', P')` converging to stopped `Y` in sup-$L^2$, then `X` converges
locally in distribution to `Y` on `[0, T]`. -/
theorem tendstoLocallyInDistributionOn_of_stopped_tendstoInL2_sup
    {ι Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {X : ι → ℝ≥0 → Ω → E} {l : Filter ι} [l.IsCountablyGenerated] {Y : ℝ≥0 → Ω' → E}
    {P : ι → Measure Ω} [∀ i, IsProbabilityMeasure (P i)]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {T : ℝ≥0}
    (h_coup : ∀ r : ℝ, 0 < r → ∀ I : Finset ℝ≥0, (↑I : Set ℝ≥0) ⊆ Set.Icc 0 T →
      ∃ Xtilde : ι → ℝ≥0 → Ω' → E,
        (∀ i, IdentDistrib (fun ω (t : I) ↦ Xtilde i t ω)
          (fun ω (t : I) ↦ MeasureTheory.stoppedProcess (X i) (exitBallTime (X i) r) t ω)
          P' (P i)) ∧
        AEMeasurable (fun ω (t : I) ↦ MeasureTheory.stoppedProcess Y (exitBallTime Y r) t ω) P' ∧
        (∀ᶠ i in l, Integrable (fun ω ↦
          ⨆ t ∈ I, ‖Xtilde i t ω - MeasureTheory.stoppedProcess Y (exitBallTime Y r) t ω‖ ^ 2)
          P') ∧
        Tendsto (fun i ↦ ∫ ω, (⨆ t ∈ I,
          ‖Xtilde i t ω - MeasureTheory.stoppedProcess Y (exitBallTime Y r) t ω‖ ^ 2) ∂P')
          l (𝓝 0)) :
    TendstoLocallyInDistributionOn X l Y P P' T := by
  intro r hr I hI
  obtain ⟨Xtilde, h_ident, hY_meas, h_int, h_tend⟩ := h_coup r hr I hI
  exact tendstoInDistribution_of_tendstoInL2_sup h_ident hY_meas h_int h_tend

/-- **Non-vacuity positive witness** for `TendstoLocallyInDistributionOn`: in any nontrivial
second-countable normed Borel `ℝ`-vector space `E` and any `T : ℝ≥0`, a strictly `n`-dependent
sequence on `(ℝ, gaussianReal 0 1)` converges locally in distribution to a distinct limit. -/
theorem exists_tendstoLocallyInDistributionOn_witness
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (T : ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → ℝ≥0 → Ω → E) (Y : ℝ≥0 → Ω → E),
      (∀ n, ∀ t > 0, ∀ ω, X n t ω ≠ Y t ω) ∧
      TendstoLocallyInDistributionOn X atTop Y (fun _ ↦ P) P T := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  let e₀ : E := ‖x₀‖⁻¹ • x₀
  have he₀_norm : ‖e₀‖ = 1 := by
    simp only [e₀, norm_smul, norm_inv, norm_norm]; exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by simp [h0] at he₀_norm
  let P : Measure ℝ := gaussianReal 0 1
  let X : ℕ → ℝ≥0 → ℝ → E := fun n t ω ↦ (ω + (t : ℝ) / ((n : ℝ) + 1)) • e₀
  let Y : ℝ≥0 → ℝ → E := fun _ ω ↦ ω • e₀
  have hX_ne : ∀ n, ∀ t > 0, ∀ ω, X n t ω ≠ Y t ω := fun n t ht ω hEq ↦ by
    have hzero : ((t : ℝ) / ((n : ℝ) + 1)) • e₀ = 0 := by
      simpa [X, Y, add_smul] using sub_eq_zero.mpr hEq
    rcases smul_eq_zero.mp hzero with hc | he
    · exact (div_pos (NNReal.coe_pos.mpr ht) (by positivity)).ne' hc
    · exact he₀_ne he
  have hX_cont : ∀ n ω, Continuous (fun t ↦ X n t ω) := fun n ω ↦
    (continuous_const.add (NNReal.continuous_coe.div_const ((n : ℝ) + 1))).smul continuous_const
  have hY_cont : ∀ ω, Continuous (fun t ↦ Y t ω) := fun _ ↦ continuous_const
  have hX_meas : ∀ n t, Measurable (X n t) :=
    fun n t ↦ ((continuous_id.add continuous_const).smul continuous_const).measurable
  have hY_meas : ∀ t, Measurable (Y t) := fun _ ↦ (continuous_id.smul continuous_const).measurable
  refine ⟨ℝ, inferInstance, P, inferInstance, X, Y, hX_ne, fun r hr I _ ↦ ?_⟩
  have h_ptwise : ∀ ω t, Tendsto
      (fun n ↦ MeasureTheory.stoppedProcess (X n) (exitBallTime (X n) r) t ω)
      atTop (𝓝 (MeasureTheory.stoppedProcess Y (exitBallTime Y r) t ω)) := by
    intro ω t; rcases le_or_gt r |ω| with hge | hlt
    · have hτY : exitBallTime Y r ω = 0 :=
        exitBallTime_eq_zero_of_norm_ge (by simpa [Y, norm_smul, he₀_norm] using hge)
      have hτX (n : ℕ) : exitBallTime (X n) r ω = 0 :=
        exitBallTime_eq_zero_of_norm_ge (by simpa [X, norm_smul, he₀_norm] using hge)
      have hX_le (n : ℕ) : exitBallTime (X n) r ω ≤ (t : WithTop ℝ≥0) := by rw [hτX n]; exact bot_le
      have hY_le : exitBallTime Y r ω ≤ (t : WithTop ℝ≥0) := by rw [hτY]; exact bot_le
      refine tendsto_const_nhds.congr fun n ↦ ?_
      rw [MeasureTheory.stoppedProcess_eq_of_ge (hX_le n),
        MeasureTheory.stoppedProcess_eq_of_ge hY_le, hτX n, hτY]
      simp [X, Y]
    · have hY_top : exitBallTime Y r ω = ⊤ := by
        rw [exitBallTime_apply, MeasureTheory.firstExitTime_apply]
        have hempty : {(u : WithTop ℝ≥0) | ∃ s : ℝ≥0, u = s ∧ Y s ω ∉ Metric.ball 0 r} = ∅ := by
          ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
            not_and, Metric.mem_ball, dist_zero_right, not_not]
          intro s _; simpa [Y, norm_smul, he₀_norm] using hlt
        rw [hempty, sInf_empty]
      have hY_stop : MeasureTheory.stoppedProcess Y (exitBallTime Y r) t ω = ω • e₀ :=
        MeasureTheory.stoppedProcess_eq_of_le (by rw [hY_top]; exact le_top)
      have hdiv : Tendsto (fun n : ℕ ↦ (t : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hev : ∀ᶠ n : ℕ in atTop,
          MeasureTheory.stoppedProcess (X n) (exitBallTime (X n) r) t ω = X n t ω := by
        filter_upwards [hdiv.eventually (gt_mem_nhds (sub_pos.mpr hlt))] with n hn
        have hgt : (t : WithTop ℝ≥0) < exitBallTime (X n) r ω := by
          rw [← not_le, exitBallTime_le_iff_of_continuous (hX_cont n ω) t]
          rintro ⟨u, hu_le, hu_norm⟩
          have h1 : ‖X n u ω‖ = |ω + (u : ℝ) / ((n : ℝ) + 1)| := by
            simp [X, norm_smul, he₀_norm]
          have h3 : |(u : ℝ) / ((n : ℝ) + 1)| = (u : ℝ) / ((n : ℝ) + 1) :=
            abs_of_nonneg (by positivity)
          have h4 : (u : ℝ) / ((n : ℝ) + 1) ≤ (t : ℝ) / ((n : ℝ) + 1) :=
            div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr hu_le) (by positivity)
          linarith [abs_add_le ω ((u : ℝ) / ((n : ℝ) + 1))]
        exact MeasureTheory.stoppedProcess_eq_of_le hgt.le
      rw [hY_stop]
      have hlin := hdiv.const_add ω
      rw [add_zero] at hlin
      exact (hlin.smul_const e₀).congr' (hev.mono fun _ h ↦ h.symm)
  refine MeasureTheory.tendstoInDistribution_of_ae_tendsto (fun n ↦ ?_) ?_
    (Eventually.of_forall fun ω ↦ tendsto_pi_nhds.mpr fun t ↦ h_ptwise ω t.1)
  · have hm : Measurable (fun ω (t : I) ↦
        MeasureTheory.stoppedProcess (X n) (exitBallTime (X n) r) t.1 ω) :=
      measurable_pi_iff.mpr fun t ↦
        measurable_stoppedProcess_exitBallTime (hX_meas n) (hX_cont n) r t.1
    exact hm.aemeasurable
  · have hm : Measurable (fun ω (t : I) ↦
        MeasureTheory.stoppedProcess Y (exitBallTime Y r) t.1 ω) :=
      measurable_pi_iff.mpr fun t ↦
        measurable_stoppedProcess_exitBallTime hY_meas hY_cont r t.1
    exact hm.aemeasurable

/-- **Non-vacuity negative witness** for `TendstoLocallyInDistributionOn`: in any nontrivial
second-countable normed Borel space `E` and for any `T : ℝ≥0`, constant `0` does not converge
locally in distribution on `[0, T]` to a nonzero element `x₀`. -/
theorem exists_not_tendstoLocallyInDistributionOn_witness
    (E : Type*) [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (T : ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → ℝ≥0 → Ω → E) (Y : ℝ≥0 → Ω → E),
      ¬ TendstoLocallyInDistributionOn X atTop Y (fun _ ↦ P) P T := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  let r : ℝ := ‖x₀‖ + 1
  let P : Measure Unit := Measure.dirac ()
  let X : ℕ → ℝ≥0 → Unit → E := fun _ _ _ ↦ 0
  let Y : ℝ≥0 → Unit → E := fun _ _ ↦ x₀
  refine ⟨Unit, inferInstance, P, inferInstance, X, Y, fun hloc ↦ ?_⟩
  have hm := hloc.tendstoInDistribution_stopped_marginal (by positivity : 0 < r) (zero_le (a := T))
  simp only [X, Y, MeasureTheory.stoppedProcess_const] at hm
  have hmap : P.map (fun _ : Unit ↦ (0 : E)) = P.map (fun _ : Unit ↦ x₀) :=
    MeasureTheory.tendstoInDistribution_unique _
      (MeasureTheory.tendstoInDistribution_const aemeasurable_const) hm
  have hdirac : Measure.dirac (0 : E) = Measure.dirac x₀ := by
    simpa only [P, Measure.map_const, measure_univ, one_smul] using hmap
  have h01 := congrArg (fun μ : Measure E ↦ μ ({0} : Set E)) hdirac
  simp only [Measure.dirac_apply' _ (measurableSet_singleton (0 : E)),
    Set.indicator_of_mem (Set.mem_singleton (0 : E)), Pi.one_apply] at h01
  rw [Set.indicator_of_notMem (by simpa [Set.mem_singleton_iff] using hx₀)] at h01
  exact one_ne_zero h01

end LocalConvergenceInDistribution

end ProbabilityTheory
