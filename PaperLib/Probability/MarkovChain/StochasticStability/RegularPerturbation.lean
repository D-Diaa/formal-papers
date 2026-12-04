module

public import PaperLib.Probability.MarkovChain.OcinneidePerturbation

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Regular Perturbations of Finite Markov Chains and Stochastic Stability

This module formalizes Young's (1993) and Freidlin–Wentzell's framework of **regular perturbations**
of a finite-state Markov chain $P$ on a finite state space $S$, together with the Markov Chain Tree
Theorem asymptotics for the perturbed unique stationary distributions $\mu^\varepsilon$ as
$\varepsilon \downarrow 0$ and the characterization of **stochastically stable states** via minimum
rooted in-arborescence resistance.

A regular perturbation `RegularPerturbation P` of a matrix $P : \mathrm{Matrix}\,S\,S\,\mathbb{R}$
consists of a family $P^\varepsilon$ on $(0, \bar{\varepsilon})$ of irreducible, aperiodic,
row-stochastic matrices whose entries vary continuously on $(0, \bar{\varepsilon})$, converge to $P$
as $\varepsilon \downarrow 0$, and admit an extended nonnegative transition resistance
$c : S \times S \to \mathbb{R}_{\ge 0}^\infty$ such that
$P^\varepsilon(x, y) / \varepsilon^{c(x, y)}$ converges to a strictly positive finite limit when
$c(x, y) < \infty$ and $P^\varepsilon(x, y) = 0$ eventually as $\varepsilon \downarrow 0$ when
$c(x, y) = \infty$.

Using the Markov Chain Tree Theorem (`Matrix.isStationaryMeasure_treeWeightSum`,
`Matrix.treeWeightSum_pos_of_isIrreducible`, `Matrix.stationary_eq_treeWeightSum_div` from
`PaperLib.Probability.MarkovChain.OcinneidePerturbation`), every perturbed chain $P^\varepsilon$
has a unique stationary probability distribution `rp.stationaryDist ε`, whose limit
`rp.limitDist = lim_{ε ↓ 0} rp.stationaryDist ε` exists, is a stationary probability distribution
of $P$, and assigns strictly positive mass to $x \in S$ if and only if $x$ minimizes the state-level
minimum in-arborescence cost `rp.minStateTreeCost x`.

## Main declarations

* `PaperLib.ProbabilityTheory.RegularPerturbation`: regular perturbation of a finite-state Markov
  matrix $P$ with resistance function `cost : S → S → ℝ≥0∞`.
* `PaperLib.ProbabilityTheory.RegularPerturbation.isStochasticMatrix_base`,
  `PaperLib.ProbabilityTheory.RegularPerturbation.cost_eq_zero_iff_base_pos`,
  `PaperLib.ProbabilityTheory.RegularPerturbation.base_eq_zero_of_cost_pos`,
  `PaperLib.ProbabilityTheory.RegularPerturbation.eventually_pos_of_cost_ne_top`: fundamental
  relations between the base chain $P$, perturbed chains $P^\varepsilon$, and resistance `cost`.
* `PaperLib.ProbabilityTheory.RegularPerturbation.stationaryDist`,
  `PaperLib.ProbabilityTheory.RegularPerturbation.isProbDist_stationaryDist`,
  `PaperLib.ProbabilityTheory.RegularPerturbation.isStationaryMeasure_stationaryDist`,
  `PaperLib.ProbabilityTheory.RegularPerturbation.stationaryDist_pos`,
  `PaperLib.ProbabilityTheory.RegularPerturbation.eq_stationaryDist_of_isStationaryMeasure`: unique
  strictly positive stationary distribution of $P^\varepsilon$ via the Markov Chain Tree Theorem.
* `PaperLib.ProbabilityTheory.arborescenceCost`,
  `PaperLib.ProbabilityTheory.RegularPerturbation.minStateTreeCost`,
  `PaperLib.ProbabilityTheory.RegularPerturbation.globalMinTreeCost`,
  `PaperLib.ProbabilityTheory.RegularPerturbation.exists_isInArborescence_finite_cost`,
  `PaperLib.ProbabilityTheory.RegularPerturbation.minStateTreeCost_ne_top`,
  `PaperLib.ProbabilityTheory.RegularPerturbation.exists_isInArborescence_eq_minStateTreeCost`:
  state-level and global minimum rooted in-arborescence resistance.
* `PaperLib.ProbabilityTheory.RegularPerturbation.exists_tendsto_arborescenceWeight_div`,
  `PaperLib.ProbabilityTheory.RegularPerturbation.eventually_arborescenceWeight_eq_zero`,
  `PaperLib.ProbabilityTheory.RegularPerturbation.exists_tendsto_treeWeightSum_div`: exact
  polynomial-order asymptotics of single arborescence weights and total rooted tree weight sums.
* `PaperLib.ProbabilityTheory.RegularPerturbation.limitDist`,
  `PaperLib.ProbabilityTheory.RegularPerturbation.tendsto_stationaryDist`,
  `PaperLib.ProbabilityTheory.RegularPerturbation.isProbDist_limitDist`,
  `PaperLib.ProbabilityTheory.RegularPerturbation.isStationaryMeasure_limitDist`,
  `PaperLib.ProbabilityTheory.RegularPerturbation.limitDist_pos_iff_minStateTreeCost_eq_min`,
  `PaperLib.ProbabilityTheory.RegularPerturbation.limitDist_eq_zero_iff_globalMinTreeCost_lt`:
  existence, stationarity, and minimum-resistance support characterization of the limiting
  distribution.
* `PaperLib.ProbabilityTheory.RegularPerturbation.IsStochasticallyStable`,
  `PaperLib.ProbabilityTheory.RegularPerturbation.IsStochasticallyStableSet`,
  `PaperLib.ProbabilityTheory.RegularPerturbation.maxStochasticallyStableSet`,
  `PaperLib.ProbabilityTheory.RegularPerturbation.maxStochasticallyStableSet_nonempty`,
  and `RegularPerturbation.isStochasticallyStable_iff_minStateTreeCost_eq_min` (stochastic
  stability predicates and characterization).
* `PaperLib.ProbabilityTheory.finTwoRegularPerturbation`,
  `PaperLib.ProbabilityTheory.isStochasticallyStable_finTwoRegularPerturbation_zero`,
  `PaperLib.ProbabilityTheory.not_isStochasticallyStable_finTwoRegularPerturbation_one`: concrete
  positive and negative witnesses on `Fin 2`.

## References

* M. I. Freidlin and A. D. Wentzell, *Random Perturbations of Dynamical Systems*, Springer, 1984,
  doi:10.1007/978-1-4684-0176-9.
* H. P. Young, *The Evolution of Conventions*, Econometrica 61 (1993), 57–84,
  doi:10.2307/2951778.
* M. Kandori, G. J. Mailath, and R. Rob, *Learning, Mutation, and Long Run Equilibria in Games*,
  Econometrica 61 (1993), 29–56, doi:10.2307/2951777.
* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997,
  doi:10.1017/cbo9780511810633.
* E. Olivieri and M. E. Vares, *Large Deviations and Metastability*, Cambridge University Press,
  2005, doi:10.1017/cbo9780511543272.
-/

public section

open scoped BigOperators ENNReal Matrix Topology
open Filter Finset ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Regular perturbations and fundamental consequences -/

private lemma tendsto_finset_sum_filter {ι α : Type*} {F : Filter α}
    (s : Finset ι) (f : ι → α → ℝ) (l : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) F (𝓝 (l i))) :
    Tendsto (fun x : α ↦ ∑ i ∈ s, f i x) F (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_prod_filter {ι α : Type*} {F : Filter α}
    (s : Finset ι) (f : ι → α → ℝ) (l : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) F (𝓝 (l i))) :
    Tendsto (fun x : α ↦ ∏ i ∈ s, f i x) F (𝓝 (∏ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- A **regular perturbation** of a finite-state Markov transition matrix $P$ on $S$ (Young 1993):
a one-parameter family $P^\varepsilon$ on $(0, \bar{\varepsilon})$ of irreducible, aperiodic,
row-stochastic matrices varying continuously in $\varepsilon$, converging entrywise to $P$ as
$\varepsilon \downarrow 0$, and admitting an extended nonnegative resistance function
$c : S \times S \to \mathbb{R}_{\ge 0}^\infty$ governing the exact polynomial decay order of each
transition entry as $\varepsilon \downarrow 0$. -/
structure RegularPerturbation {S : Type*} [Fintype S] (P : Matrix S S ℝ) where
  /-- The perturbed transition matrix family $P^\varepsilon$. -/
  Pε : ℝ → Matrix S S ℝ
  /-- Upper endpoint $\bar{\varepsilon} > 0$ of the perturbation interval
  $(0, \bar{\varepsilon})$. -/
  εBar : ℝ
  /-- Strict positivity of $\bar{\varepsilon}$. -/
  hεBar : 0 < εBar
  /-- Transition resistance (cost) function $c : S \times S \to \mathbb{R}_{\ge 0}^\infty$. -/
  cost : S → S → ℝ≥0∞
  /-- Each perturbed matrix $P^\varepsilon$ on $(0, \bar{\varepsilon})$ is row-stochastic. -/
  stochastic : ∀ ε ∈ Set.Ioo 0 εBar, IsStochasticMatrix (Pε ε)
  /-- Each perturbed matrix $P^\varepsilon$ on $(0, \bar{\varepsilon})$ is irreducible. -/
  irreducible : ∀ ε ∈ Set.Ioo 0 εBar, (Pε ε).IsIrreducible
  /-- Each perturbed matrix $P^\varepsilon$ on $(0, \bar{\varepsilon})$ is aperiodic. -/
  aperiodic : ∀ ε ∈ Set.Ioo 0 εBar, by classical exact (Pε ε).IsAperiodic
  /-- Entrywise continuity of $\varepsilon \mapsto P^\varepsilon(x, y)$ on
  $(0, \bar{\varepsilon})$. -/
  continuousOn : ∀ x y, ContinuousOn (fun ε ↦ Pε ε x y) (Set.Ioo 0 εBar)
  /-- Entrywise convergence $P^\varepsilon(x, y) \to P(x, y)$ as $\varepsilon \downarrow 0$. -/
  tendsto_zero : ∀ x y, Tendsto (fun ε ↦ Pε ε x y) (𝓝[>] 0) (𝓝 (P x y))
  /-- Polynomial asymptotics for finite-cost transitions:
  $P^\varepsilon(x, y) / \varepsilon^{c(x, y)}$ converges to a strictly positive finite limit as
  $\varepsilon \downarrow 0$. -/
  cost_finite : ∀ x y, cost x y ≠ ⊤ →
    ∃ a : ℝ, 0 < a ∧ Tendsto (fun ε ↦ Pε ε x y / ε ^ (cost x y).toReal) (𝓝[>] 0) (𝓝 a)
  /-- Infinite-cost transitions vanish near $\varepsilon = 0$. -/
  cost_top : ∀ x y, cost x y = ⊤ → ∀ᶠ ε in 𝓝[>] 0, Pε ε x y = 0

namespace RegularPerturbation

section BasicProperties

variable {S : Type*} [Fintype S] {P : Matrix S S ℝ}

/-- For $\varepsilon \in (0, \bar{\varepsilon})$, `rp.Pε ε` is aperiodic with respect to any
`DecidableEq S` instance. -/
lemma isAperiodic_perturbed [DecidableEq S] (rp : RegularPerturbation P) {ε : ℝ}
    (hε : ε ∈ Set.Ioo 0 rp.εBar) :
    (rp.Pε ε).IsAperiodic := by
  convert rp.aperiodic ε hε

/-- Membership in $(0, \bar{\varepsilon})$ holds eventually as $\varepsilon \downarrow 0$. -/
lemma eventually_mem_Ioo (rp : RegularPerturbation P) :
    ∀ᶠ ε in 𝓝[>] 0, ε ∈ Set.Ioo 0 rp.εBar :=
  Ioo_mem_nhdsGT rp.hεBar

/-- The unperturbed matrix $P$ of a regular perturbation is row-stochastic. -/
theorem isStochasticMatrix_base (rp : RegularPerturbation P) :
    IsStochasticMatrix P := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · refine ge_of_tendsto (rp.tendsto_zero x y) ?_
    filter_upwards [rp.eventually_mem_Ioo] with ε hε
    exact (rp.stochastic ε hε).nonneg x y
  · have hsum : Tendsto (fun ε ↦ ∑ y : S, rp.Pε ε x y) (𝓝[>] 0) (𝓝 (∑ y : S, P x y)) :=
      tendsto_finset_sum_filter univ _ _ fun y _ ↦ rp.tendsto_zero x y
    have hone : Tendsto (fun ε ↦ ∑ y : S, rp.Pε ε x y) (𝓝[>] 0) (𝓝 (1 : ℝ)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [rp.eventually_mem_Ioo] with ε hε
        exact ((rp.stochastic ε hε).row_sum x).symm)
    exact tendsto_nhds_unique hsum hone

/-- A transition with finite resistance is eventually strictly positive as
$\varepsilon \downarrow 0$. -/
theorem eventually_pos_of_cost_ne_top (rp : RegularPerturbation P) {x y : S}
    (h : rp.cost x y ≠ ⊤) :
    ∀ᶠ ε in 𝓝[>] 0, 0 < rp.Pε ε x y := by
  obtain ⟨a, ha, hlim⟩ := rp.cost_finite x y h
  have hdiv_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < rp.Pε ε x y / ε ^ (rp.cost x y).toReal :=
    hlim.eventually (Ioi_mem_nhds ha)
  filter_upwards [self_mem_nhdsWithin, hdiv_pos] with ε hε hpos
  have hrpow : 0 < ε ^ (rp.cost x y).toReal := Real.rpow_pos_of_pos hε _
  exact (div_pos_iff_of_pos_right hrpow).mp hpos

/-- Every transition with strictly positive resistance has zero probability in the base chain
$P$. -/
theorem base_eq_zero_of_cost_pos (rp : RegularPerturbation P) {x y : S}
    (h : 0 < rp.cost x y) :
    P x y = 0 := by
  by_cases htop : rp.cost x y = ⊤
  · have hzero : Tendsto (fun ε ↦ rp.Pε ε x y) (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [rp.cost_top x y htop] with ε hε
        exact hε.symm)
    exact tendsto_nhds_unique (rp.tendsto_zero x y) hzero
  · obtain ⟨a, _, hlim⟩ := rp.cost_finite x y htop
    have hcpos : 0 < (rp.cost x y).toReal := ENNReal.toReal_pos h.ne' htop
    have hrpow : Tendsto (fun ε : ℝ ↦ ε ^ (rp.cost x y).toReal) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
      have hcont : ContinuousWithinAt (fun ε : ℝ ↦ ε ^ (rp.cost x y).toReal) (Set.Ioi 0) 0 :=
        (Real.continuous_rpow_const hcpos.le).continuousWithinAt
      simpa [ContinuousWithinAt, Real.zero_rpow hcpos.ne'] using hcont
    have hmul : Tendsto (fun ε ↦ (rp.Pε ε x y / ε ^ (rp.cost x y).toReal) *
        ε ^ (rp.cost x y).toReal) (𝓝[>] 0) (𝓝 (a * 0)) :=
      hlim.mul hrpow
    rw [mul_zero] at hmul
    have hzero : Tendsto (fun ε ↦ rp.Pε ε x y) (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
      hmul.congr' (by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hε _).ne')
    exact tendsto_nhds_unique (rp.tendsto_zero x y) hzero

/-- A transition has resistance $0$ if and only if it has strictly positive probability in $P$. -/
theorem cost_eq_zero_iff_base_pos (rp : RegularPerturbation P) (x y : S) :
    rp.cost x y = 0 ↔ 0 < P x y := by
  constructor
  · intro hc0
    obtain ⟨a, ha, hlim⟩ := rp.cost_finite x y (by simp [hc0])
    have hlim' : Tendsto (fun ε ↦ rp.Pε ε x y) (𝓝[>] 0) (𝓝 a) := by
      simpa [hc0] using hlim
    have hPa : P x y = a := tendsto_nhds_unique (rp.tendsto_zero x y) hlim'
    exact hPa ▸ ha
  · intro hpos
    by_contra hne
    have hlt : 0 < rp.cost x y := pos_iff_ne_zero.mpr hne
    exact hpos.ne' (rp.base_eq_zero_of_cost_pos hlt)

end BasicProperties

/-! ### 2. Perturbed unique stationary distribution -/

section StationaryDist

variable {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}

/-- The unique stationary probability distribution of the perturbed chain $P^\varepsilon$, defined
explicitly via the Markov Chain Tree Theorem as
$\mu^\varepsilon(r) = \tau_{P^\varepsilon}(r) / \sum_{s \in S} \tau_{P^\varepsilon}(s)$. -/
noncomputable def stationaryDist (rp : RegularPerturbation P) (ε : ℝ) : S → ℝ :=
  fun r ↦ Matrix.treeWeightSum (rp.Pε ε) r / ∑ s : S, Matrix.treeWeightSum (rp.Pε ε) s

lemma stationaryDist_def (rp : RegularPerturbation P) (ε : ℝ) :
    rp.stationaryDist ε =
      fun r ↦ Matrix.treeWeightSum (rp.Pε ε) r / ∑ s : S, Matrix.treeWeightSum (rp.Pε ε) s :=
  by rfl

@[grind =]
lemma stationaryDist_apply (rp : RegularPerturbation P) (ε : ℝ) (r : S) :
    rp.stationaryDist ε r =
      Matrix.treeWeightSum (rp.Pε ε) r / ∑ s : S, Matrix.treeWeightSum (rp.Pε ε) s :=
  by rfl

/-- For $\varepsilon \in (0, \bar{\varepsilon})$ on a nonempty state space, `rp.stationaryDist ε` is
a probability distribution. -/
theorem isProbDist_stationaryDist [Nonempty S] (rp : RegularPerturbation P) {ε : ℝ}
    (hε : ε ∈ Set.Ioo 0 rp.εBar) :
    IsProbDist (rp.stationaryDist ε) := by
  have hIrr := rp.irreducible ε hε
  have hZpos : 0 < ∑ s : S, Matrix.treeWeightSum (rp.Pε ε) s :=
    Finset.sum_pos (fun s _ ↦ Matrix.treeWeightSum_pos_of_isIrreducible hIrr s) univ_nonempty
  refine ⟨fun r ↦ div_nonneg (Matrix.treeWeightSum_nonneg (rp.stochastic ε hε).nonneg r) hZpos.le,
    ?_⟩
  simp only [stationaryDist_apply, ← sum_div]
  exact div_self hZpos.ne'

/-- For $\varepsilon \in (0, \bar{\varepsilon})$, `rp.stationaryDist ε` is a stationary measure for
$P^\varepsilon$. -/
theorem isStationaryMeasure_stationaryDist (rp : RegularPerturbation P) {ε : ℝ}
    (hε : ε ∈ Set.Ioo 0 rp.εBar) :
    IsStationaryMeasure (rp.Pε ε) (rp.stationaryDist ε) := by
  set Z : ℝ := ∑ s : S, Matrix.treeWeightSum (rp.Pε ε) s
  have hsmul : rp.stationaryDist ε = Z⁻¹ • Matrix.treeWeightSum (rp.Pε ε) := by
    ext r
    simp [stationaryDist_apply, div_eq_inv_mul, Z]
  rw [isStationaryMeasure_iff, hsmul, Matrix.smul_vecMul,
    (isStationaryMeasure_iff (rp.Pε ε) (Matrix.treeWeightSum (rp.Pε ε))).mp
      (Matrix.isStationaryMeasure_treeWeightSum (rp.stochastic ε hε))]

/-- For $\varepsilon \in (0, \bar{\varepsilon})$, every state receives strictly positive probability
under `rp.stationaryDist ε`. -/
theorem stationaryDist_pos (rp : RegularPerturbation P) {ε : ℝ}
    (hε : ε ∈ Set.Ioo 0 rp.εBar) (x : S) :
    0 < rp.stationaryDist ε x := by
  have hIrr := rp.irreducible ε hε
  have hnum : 0 < Matrix.treeWeightSum (rp.Pε ε) x :=
    Matrix.treeWeightSum_pos_of_isIrreducible hIrr x
  have hden : 0 < ∑ s : S, Matrix.treeWeightSum (rp.Pε ε) s :=
    Finset.sum_pos (fun s _ ↦ Matrix.treeWeightSum_pos_of_isIrreducible hIrr s) ⟨x, mem_univ x⟩
  exact div_pos hnum hden

/-- Uniqueness of the perturbed stationary distribution: any stationary probability distribution for
$P^\varepsilon$ with $\varepsilon \in (0, \bar{\varepsilon})$ coincides with
`rp.stationaryDist ε`. -/
theorem eq_stationaryDist_of_isStationaryMeasure [Nonempty S] (rp : RegularPerturbation P)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 rp.εBar) {π : S → ℝ}
    (hstat : IsStationaryMeasure (rp.Pε ε) π) (hprob : IsProbDist π) :
    π = rp.stationaryDist ε :=
  Matrix.eq_of_isIrreducible_isStationaryMeasure_isProbDist (rp.irreducible ε hε) hstat hprob
    (rp.isStationaryMeasure_stationaryDist hε) (rp.isProbDist_stationaryDist hε)

end StationaryDist

end RegularPerturbation

/-! ### 3. State-level arborescence costs and tree weight asymptotics -/

section ArborescenceCost

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Total resistance of a functional map $f : S \to S$ rooted at $r \in S$: the sum of edge costs
$\sum_{x \neq r} c(x, f(x))$ in $\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def arborescenceCost (c : S → S → ℝ≥0∞) (r : S) (f : S → S) : ℝ≥0∞ :=
  ∑ x ∈ univ.erase r, c x (f x)

lemma arborescenceCost_def (c : S → S → ℝ≥0∞) (r : S) (f : S → S) :
    arborescenceCost c r f = ∑ x ∈ univ.erase r, c x (f x) := by rfl

lemma arborescenceCost_eq_top_iff (c : S → S → ℝ≥0∞) (r : S) (f : S → S) :
    arborescenceCost c r f = ⊤ ↔ ∃ x ∈ univ.erase r, c x (f x) = ⊤ := by
  rw [arborescenceCost_def, ENNReal.sum_eq_top]

lemma arborescenceCost_ne_top_iff (c : S → S → ℝ≥0∞) (r : S) (f : S → S) :
    arborescenceCost c r f ≠ ⊤ ↔ ∀ x ∈ univ.erase r, c x (f x) ≠ ⊤ := by
  rw [ne_eq, arborescenceCost_eq_top_iff]
  push Not
  rfl

end ArborescenceCost

namespace RegularPerturbation

section TreeAsymptotics

variable {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}

/-- Minimum resistance among all rooted in-arborescences with root $r \in S$. -/
noncomputable def minStateTreeCost (rp : RegularPerturbation P) (r : S) : ℝ≥0∞ :=
  ⨅ f : {f : S → S // Matrix.IsInArborescence r f}, arborescenceCost rp.cost r f.1

lemma minStateTreeCost_def (rp : RegularPerturbation P) (r : S) :
    rp.minStateTreeCost r =
      ⨅ f : {f : S → S // Matrix.IsInArborescence r f}, arborescenceCost rp.cost r f.1 :=
  by rfl

/-- Every rooted in-arborescence has resistance at least `rp.minStateTreeCost r`. -/
lemma minStateTreeCost_le (rp : RegularPerturbation P) {r : S} {f : S → S}
    (hf : Matrix.IsInArborescence r f) :
    rp.minStateTreeCost r ≤ arborescenceCost rp.cost r f :=
  iInf_le (fun g : {g : S → S // Matrix.IsInArborescence r g} ↦ arborescenceCost rp.cost r g.1)
    ⟨f, hf⟩

/-- Global minimum of `rp.minStateTreeCost r` across all states $r \in S$. -/
noncomputable def globalMinTreeCost (rp : RegularPerturbation P) : ℝ≥0∞ :=
  ⨅ r : S, rp.minStateTreeCost r

lemma globalMinTreeCost_def (rp : RegularPerturbation P) :
    rp.globalMinTreeCost = ⨅ r : S, rp.minStateTreeCost r := by rfl

lemma globalMinTreeCost_le (rp : RegularPerturbation P) (r : S) :
    rp.globalMinTreeCost ≤ rp.minStateTreeCost r :=
  iInf_le (fun s : S ↦ rp.minStateTreeCost s) r

/-- If a single functional map $f$ has finite arborescence cost at root $r$, then
`arborescenceWeight (rp.Pε ε) r f / ε ^ (arborescenceCost rp.cost r f).toReal` converges to a
strictly positive finite limit as $\varepsilon \downarrow 0$. -/
theorem exists_tendsto_arborescenceWeight_div (rp : RegularPerturbation P) {r : S} {f : S → S}
    (hfin : arborescenceCost rp.cost r f ≠ ⊤) :
    ∃ a : ℝ, 0 < a ∧
      Tendsto (fun ε ↦ Matrix.arborescenceWeight (rp.Pε ε) r f /
        ε ^ (arborescenceCost rp.cost r f).toReal) (𝓝[>] 0) (𝓝 a) := by
  have hedge_fin : ∀ x ∈ univ.erase r, rp.cost x (f x) ≠ ⊤ :=
    (arborescenceCost_ne_top_iff rp.cost r f).mp hfin
  choose a ha hlim using fun x : {x : S // x ∈ univ.erase r} ↦
    rp.cost_finite x.1 (f x.1) (hedge_fin x.1 x.2)
  let aExt : S → ℝ := fun x ↦ if hx : x ∈ univ.erase r then a ⟨x, hx⟩ else 1
  refine ⟨∏ x ∈ univ.erase r, aExt x, ?_, ?_⟩
  · refine prod_pos fun x hx ↦ ?_
    simp only [aExt, hx, ↓reduceDIte]
    exact ha ⟨x, hx⟩
  · have hprod : Tendsto
        (fun ε ↦ ∏ x ∈ univ.erase r, rp.Pε ε x (f x) / ε ^ (rp.cost x (f x)).toReal)
        (𝓝[>] 0) (𝓝 (∏ x ∈ univ.erase r, aExt x)) := by
      refine tendsto_finset_prod_filter (univ.erase r) _ _ fun x hx ↦ ?_
      simp only [aExt, hx, ↓reduceDIte]
      exact hlim ⟨x, hx⟩
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [Matrix.arborescenceWeight_def, prod_div_distrib, arborescenceCost_def,
      ENNReal.toReal_sum hedge_fin, Real.rpow_sum_of_pos hε]

/-- If a functional map $f$ has infinite arborescence cost at root $r$, then its transition weight
vanishes eventually as $\varepsilon \downarrow 0$. -/
theorem eventually_arborescenceWeight_eq_zero (rp : RegularPerturbation P) {r : S} {f : S → S}
    (htop : arborescenceCost rp.cost r f = ⊤) :
    ∀ᶠ ε in 𝓝[>] 0, Matrix.arborescenceWeight (rp.Pε ε) r f = 0 := by
  obtain ⟨x, hx, hcx⟩ := (arborescenceCost_eq_top_iff rp.cost r f).mp htop
  filter_upwards [rp.cost_top x (f x) hcx] with ε hε
  rw [Matrix.arborescenceWeight_def]
  exact Finset.prod_eq_zero hx hε

/-- For every state $r \in S$, there exists a rooted in-arborescence at $r$ of finite resistance. -/
theorem exists_isInArborescence_finite_cost (rp : RegularPerturbation P) (r : S) :
    ∃ f : S → S, Matrix.IsInArborescence r f ∧ arborescenceCost rp.cost r f ≠ ⊤ := by
  classical
  by_contra hno
  push Not at hno
  have hall_zero : ∀ᶠ ε in 𝓝[>] 0,
      ∀ f : {f : S → S // Matrix.IsInArborescence r f},
        Matrix.arborescenceWeight (rp.Pε ε) r f.1 = 0 :=
    Filter.eventually_all.mpr fun ⟨f, hf⟩ ↦
      rp.eventually_arborescenceWeight_eq_zero (hno f hf)
  have hboth : ∀ᶠ ε in 𝓝[>] 0,
      ε ∈ Set.Ioo 0 rp.εBar ∧
        ∀ f : {f : S → S // Matrix.IsInArborescence r f},
          Matrix.arborescenceWeight (rp.Pε ε) r f.1 = 0 :=
    rp.eventually_mem_Ioo.and hall_zero
  obtain ⟨ε, hε, hzero⟩ := hboth.exists
  have hpos : 0 < Matrix.treeWeightSum (rp.Pε ε) r :=
    Matrix.treeWeightSum_pos_of_isIrreducible (rp.irreducible ε hε) r
  have hsum0 : Matrix.treeWeightSum (rp.Pε ε) r = 0 := by
    rw [Matrix.treeWeightSum_def]
    exact Finset.sum_eq_zero fun f _ ↦ hzero f
  exact hpos.ne' hsum0

/-- The minimum rooted in-arborescence cost at every state is finite. -/
theorem minStateTreeCost_ne_top (rp : RegularPerturbation P) (r : S) :
    rp.minStateTreeCost r ≠ ⊤ := by
  obtain ⟨f, hf, hfin⟩ := rp.exists_isInArborescence_finite_cost r
  exact ne_top_of_le_ne_top hfin (rp.minStateTreeCost_le hf)

/-- The minimum rooted in-arborescence cost at $r$ is attained by some rooted in-arborescence. -/
theorem exists_isInArborescence_eq_minStateTreeCost (rp : RegularPerturbation P) (r : S) :
    ∃ f : S → S, Matrix.IsInArborescence r f ∧
      arborescenceCost rp.cost r f = rp.minStateTreeCost r := by
  classical
  obtain ⟨f₀, hf₀, _⟩ := rp.exists_isInArborescence_finite_cost r
  have hne : (univ : Finset {f : S → S // Matrix.IsInArborescence r f}).Nonempty :=
    ⟨⟨f₀, hf₀⟩, mem_univ _⟩
  obtain ⟨⟨f, hf⟩, _, hmin⟩ :=
    Finset.exists_min_image univ
      (fun g : {g : S → S // Matrix.IsInArborescence r g} ↦ arborescenceCost rp.cost r g.1) hne
  refine ⟨f, hf, le_antisymm ?_ (rp.minStateTreeCost_le hf)⟩
  exact le_iInf fun g ↦ hmin g (mem_univ g)

/-- On a nonempty finite state space, the global minimum tree cost is finite. -/
theorem globalMinTreeCost_ne_top [Nonempty S] (rp : RegularPerturbation P) :
    rp.globalMinTreeCost ≠ ⊤ := by
  obtain ⟨r⟩ := ‹Nonempty S›
  exact ne_top_of_le_ne_top (rp.minStateTreeCost_ne_top r) (rp.globalMinTreeCost_le r)

/-- On a nonempty finite state space, some state attains `rp.globalMinTreeCost`. -/
theorem exists_eq_globalMinTreeCost [Nonempty S] (rp : RegularPerturbation P) :
    ∃ r : S, rp.minStateTreeCost r = rp.globalMinTreeCost := by
  obtain ⟨r, _, hmin⟩ := Finset.exists_min_image (univ : Finset S) rp.minStateTreeCost univ_nonempty
  exact ⟨r, le_antisymm (le_iInf fun s ↦ hmin s (mem_univ s)) (rp.globalMinTreeCost_le r)⟩

private lemma tendsto_rpow_pos_nhdsGT {d : ℝ} (hd : 0 < d) :
    Tendsto (fun ε : ℝ ↦ ε ^ d) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
  have hcont : ContinuousWithinAt (fun ε : ℝ ↦ ε ^ d) (Set.Ioi 0) 0 :=
    (Real.continuous_rpow_const hd.le).continuousWithinAt
  simpa [ContinuousWithinAt, Real.zero_rpow hd.ne'] using hcont

/-- **Tree-weight asymptotic theorem**: for every state $r \in S$, the normalized total rooted
in-arborescence weight $\tau_{P^\varepsilon}(r) / \varepsilon^{c_{\min}(r)}$ converges as
$\varepsilon \downarrow 0$ to a strictly positive finite constant $a_r > 0$. -/
theorem exists_tendsto_treeWeightSum_div (rp : RegularPerturbation P) (r : S) :
    ∃ a : ℝ, 0 < a ∧
      Tendsto (fun ε ↦ Matrix.treeWeightSum (rp.Pε ε) r / ε ^ (rp.minStateTreeCost r).toReal)
        (𝓝[>] 0) (𝓝 a) := by
  classical
  let Arb := {f : S → S // Matrix.IsInArborescence r f}
  have hmin_fin : rp.minStateTreeCost r ≠ ⊤ := rp.minStateTreeCost_ne_top r
  have hterm : ∀ f : Arb,
      ∃ c : ℝ, 0 ≤ c ∧ (arborescenceCost rp.cost r f.1 = rp.minStateTreeCost r → 0 < c) ∧
        Tendsto (fun ε ↦ Matrix.arborescenceWeight (rp.Pε ε) r f.1 /
          ε ^ (rp.minStateTreeCost r).toReal) (𝓝[>] 0) (𝓝 c) := by
    intro f
    by_cases htop : arborescenceCost rp.cost r f.1 = ⊤
    · refine ⟨0, le_rfl, fun heq ↦ absurd (heq.symm.trans htop) hmin_fin, ?_⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [rp.eventually_arborescenceWeight_eq_zero htop] with ε hε
      simp [hε]
    · obtain ⟨a, ha, hlim⟩ := rp.exists_tendsto_arborescenceWeight_div htop
      by_cases heq : arborescenceCost rp.cost r f.1 = rp.minStateTreeCost r
      · refine ⟨a, ha.le, fun _ ↦ ha, ?_⟩
        simpa [heq] using hlim
      · have hle : rp.minStateTreeCost r ≤ arborescenceCost rp.cost r f.1 :=
          rp.minStateTreeCost_le f.2
        have hlt : rp.minStateTreeCost r < arborescenceCost rp.cost r f.1 :=
          lt_of_le_of_ne hle (Ne.symm heq)
        have hlt_real : (rp.minStateTreeCost r).toReal < (arborescenceCost rp.cost r f.1).toReal :=
          (ENNReal.toReal_lt_toReal hmin_fin htop).mpr hlt
        have hd : 0 < (arborescenceCost rp.cost r f.1).toReal - (rp.minStateTreeCost r).toReal :=
          sub_pos.mpr hlt_real
        have hmul : Tendsto
            (fun ε ↦ (Matrix.arborescenceWeight (rp.Pε ε) r f.1 /
              ε ^ (arborescenceCost rp.cost r f.1).toReal) *
              ε ^ ((arborescenceCost rp.cost r f.1).toReal - (rp.minStateTreeCost r).toReal))
            (𝓝[>] 0) (𝓝 (a * 0)) :=
          hlim.mul (tendsto_rpow_pos_nhdsGT hd)
        rw [mul_zero] at hmul
        refine ⟨0, le_rfl, fun h' ↦ absurd h' heq, hmul.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with ε hε
        have h1 : ε ^ (arborescenceCost rp.cost r f.1).toReal ≠ 0 :=
          (Real.rpow_pos_of_pos hε _).ne'
        have h2 : ε ^ (rp.minStateTreeCost r).toReal ≠ 0 :=
          (Real.rpow_pos_of_pos hε _).ne'
        rw [Real.rpow_sub hε]
        field_simp [h1, h2]
  choose c hc_nn hc_pos hclim using hterm
  obtain ⟨f₀, hf₀, hf₀_min⟩ := rp.exists_isInArborescence_eq_minStateTreeCost r
  refine ⟨∑ f : Arb, c f, ?_, ?_⟩
  · exact Finset.sum_pos' (fun f _ ↦ hc_nn f) ⟨⟨f₀, hf₀⟩, mem_univ _, hc_pos ⟨f₀, hf₀⟩ hf₀_min⟩
  · have hsum := tendsto_finset_sum_filter (univ : Finset Arb) _ _ fun f _ ↦ hclim f
    refine hsum.congr fun ε ↦ ?_
    rw [Matrix.treeWeightSum_def, sum_div]

end TreeAsymptotics

/-! ### 4. Limiting stationary distribution and support characterization -/

section LimitDist

variable {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}

/-- The limiting stationary distribution $\mu^*(x) = \lim_{\varepsilon \downarrow 0}
\mu^\varepsilon(x)$ of a regular perturbation. -/
noncomputable def limitDist (rp : RegularPerturbation P) (x : S) : ℝ :=
  limUnder (𝓝[>] 0) (fun ε ↦ rp.stationaryDist ε x)

lemma limitDist_def (rp : RegularPerturbation P) :
    rp.limitDist = fun x ↦ limUnder (𝓝[>] 0) (fun ε ↦ rp.stationaryDist ε x) := by rfl

@[grind =]
lemma limitDist_apply (rp : RegularPerturbation P) (x : S) :
    rp.limitDist x = limUnder (𝓝[>] 0) (fun ε ↦ rp.stationaryDist ε x) := by rfl

/-- Helper giving the exact normalized asymptotic limit of `treeWeightSum (rp.Pε ε) r` divided by
`ε ^ rp.globalMinTreeCost.toReal`. -/
private lemma exists_tendsto_treeWeightSum_div_globalMin [Nonempty S] (rp : RegularPerturbation P)
    (r : S) :
    ∃ c : ℝ, 0 ≤ c ∧ (0 < c ↔ rp.minStateTreeCost r = rp.globalMinTreeCost) ∧
      Tendsto (fun ε ↦ Matrix.treeWeightSum (rp.Pε ε) r / ε ^ rp.globalMinTreeCost.toReal)
        (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨a, ha, hlim⟩ := rp.exists_tendsto_treeWeightSum_div r
  have hgfin : rp.globalMinTreeCost ≠ ⊤ := rp.globalMinTreeCost_ne_top
  have hrfin : rp.minStateTreeCost r ≠ ⊤ := rp.minStateTreeCost_ne_top r
  by_cases heq : rp.minStateTreeCost r = rp.globalMinTreeCost
  · refine ⟨a, ha.le, ⟨fun _ ↦ heq, fun _ ↦ ha⟩, ?_⟩
    simpa [heq] using hlim
  · have hlt : rp.globalMinTreeCost < rp.minStateTreeCost r :=
      lt_of_le_of_ne (rp.globalMinTreeCost_le r) (Ne.symm heq)
    have hlt_real : rp.globalMinTreeCost.toReal < (rp.minStateTreeCost r).toReal :=
      (ENNReal.toReal_lt_toReal hgfin hrfin).mpr hlt
    have hd : 0 < (rp.minStateTreeCost r).toReal - rp.globalMinTreeCost.toReal :=
      sub_pos.mpr hlt_real
    have hmul : Tendsto
        (fun ε ↦ (Matrix.treeWeightSum (rp.Pε ε) r / ε ^ (rp.minStateTreeCost r).toReal) *
          ε ^ ((rp.minStateTreeCost r).toReal - rp.globalMinTreeCost.toReal))
        (𝓝[>] 0) (𝓝 (a * 0)) :=
      hlim.mul (tendsto_rpow_pos_nhdsGT hd)
    rw [mul_zero] at hmul
    refine ⟨0, le_rfl, ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ absurd h heq⟩, hmul.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have h1 : ε ^ (rp.minStateTreeCost r).toReal ≠ 0 :=
      (Real.rpow_pos_of_pos hε _).ne'
    have h2 : ε ^ rp.globalMinTreeCost.toReal ≠ 0 :=
      (Real.rpow_pos_of_pos hε _).ne'
    rw [Real.rpow_sub hε]
    field_simp [h1, h2]

/-- Joint convergence of `rp.stationaryDist ε` and positivity characterization at the global
minimum tree cost. -/
private lemma exists_limit_stationaryDist [Nonempty S] (rp : RegularPerturbation P) :
    ∃ μ : S → ℝ,
      (∀ x : S, Tendsto (fun ε ↦ rp.stationaryDist ε x) (𝓝[>] 0) (𝓝 (μ x))) ∧
      (∀ x : S, 0 < μ x ↔ rp.minStateTreeCost x = rp.globalMinTreeCost) := by
  choose c hc_nn hc_pos hclim using fun r : S ↦ rp.exists_tendsto_treeWeightSum_div_globalMin r
  obtain ⟨r₀, hr₀⟩ := rp.exists_eq_globalMinTreeCost
  have hZpos : 0 < ∑ s : S, c s :=
    Finset.sum_pos' (fun s _ ↦ hc_nn s) ⟨r₀, mem_univ r₀, (hc_pos r₀).mpr hr₀⟩
  have hZlim : Tendsto
      (fun ε ↦ ∑ s : S, Matrix.treeWeightSum (rp.Pε ε) s / ε ^ rp.globalMinTreeCost.toReal)
      (𝓝[>] 0) (𝓝 (∑ s : S, c s)) :=
    tendsto_finset_sum_filter univ _ _ fun s _ ↦ hclim s
  refine ⟨fun x ↦ c x / ∑ s : S, c s, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hdiv := (hclim x).div hZlim hZpos.ne'
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    dsimp only [Pi.div_apply]
    rw [stationaryDist_apply, ← sum_div,
      div_div_div_cancel_right₀ (Real.rpow_pos_of_pos hε _).ne']
  · rw [div_pos_iff_of_pos_right hZpos, hc_pos x]

/-- For every state $x \in S$, the perturbed stationary probability $\mu^\varepsilon(x)$ converges
to `rp.limitDist x` as $\varepsilon \downarrow 0$. -/
theorem tendsto_stationaryDist [Nonempty S] (rp : RegularPerturbation P) (x : S) :
    Tendsto (fun ε ↦ rp.stationaryDist ε x) (𝓝[>] 0) (𝓝 (rp.limitDist x)) := by
  obtain ⟨μ, hlim, _⟩ := rp.exists_limit_stationaryDist
  rw [limitDist_apply, (hlim x).limUnder_eq]
  exact hlim x

/-- The limiting distribution `rp.limitDist` is a probability distribution on $S$. -/
theorem isProbDist_limitDist [Nonempty S] (rp : RegularPerturbation P) :
    IsProbDist rp.limitDist := by
  refine ⟨fun x ↦ ?_, ?_⟩
  · refine ge_of_tendsto (rp.tendsto_stationaryDist x) ?_
    filter_upwards [rp.eventually_mem_Ioo] with ε hε
    exact (rp.isProbDist_stationaryDist hε).nonneg x
  · have hsum : Tendsto (fun ε ↦ ∑ x : S, rp.stationaryDist ε x) (𝓝[>] 0)
        (𝓝 (∑ x : S, rp.limitDist x)) :=
      tendsto_finset_sum_filter univ _ _ fun x _ ↦ rp.tendsto_stationaryDist x
    have hone : Tendsto (fun ε ↦ ∑ x : S, rp.stationaryDist ε x) (𝓝[>] 0) (𝓝 (1 : ℝ)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [rp.eventually_mem_Ioo] with ε hε
        exact ((rp.isProbDist_stationaryDist hε).sum_eq_one).symm)
    exact tendsto_nhds_unique hsum hone

/-- The limiting distribution `rp.limitDist` is stationary for the unperturbed Markov chain $P$. -/
theorem isStationaryMeasure_limitDist [Nonempty S] (rp : RegularPerturbation P) :
    IsStationaryMeasure P rp.limitDist := by
  rw [isStationaryMeasure_iff]
  ext y
  simp only [Matrix.vecMul, dotProduct]
  have hlhs : Tendsto (fun ε ↦ ∑ x : S, rp.stationaryDist ε x * rp.Pε ε x y) (𝓝[>] 0)
      (𝓝 (∑ x : S, rp.limitDist x * P x y)) :=
    tendsto_finset_sum_filter univ _ _ fun x _ ↦
      (rp.tendsto_stationaryDist x).mul (rp.tendsto_zero x y)
  have hrhs : Tendsto (fun ε ↦ ∑ x : S, rp.stationaryDist ε x * rp.Pε ε x y) (𝓝[>] 0)
      (𝓝 (rp.limitDist y)) :=
    (rp.tendsto_stationaryDist y).congr' (by
      filter_upwards [rp.eventually_mem_Ioo] with ε hε
      have hstat := congrFun
        ((isStationaryMeasure_iff (rp.Pε ε) (rp.stationaryDist ε)).mp
          (rp.isStationaryMeasure_stationaryDist hε)) y
      simpa [Matrix.vecMul, dotProduct] using hstat.symm)
  exact tendsto_nhds_unique hlhs hrhs

/-- **Minimum-resistance characterization of the limiting distribution** (Young 1993 /
Freidlin–Wentzell): a state $x \in S$ receives strictly positive limiting probability
`0 < rp.limitDist x` if and only if its minimum rooted in-arborescence cost attains the global
minimum `rp.globalMinTreeCost`. -/
theorem limitDist_pos_iff_minStateTreeCost_eq_min [Nonempty S] (rp : RegularPerturbation P)
    (x : S) :
    0 < rp.limitDist x ↔ rp.minStateTreeCost x = rp.globalMinTreeCost := by
  obtain ⟨μ, hlim, hpos⟩ := rp.exists_limit_stationaryDist
  have hμx : rp.limitDist x = μ x := (hlim x).limUnder_eq
  rw [hμx, hpos x]

/-- A state $x \in S$ receives zero limiting probability if and only if its minimum rooted
in-arborescence cost is strictly greater than `rp.globalMinTreeCost`. -/
theorem limitDist_eq_zero_iff_globalMinTreeCost_lt [Nonempty S] (rp : RegularPerturbation P)
    (x : S) :
    rp.limitDist x = 0 ↔ rp.globalMinTreeCost < rp.minStateTreeCost x := by
  have hnn : 0 ≤ rp.limitDist x := rp.isProbDist_limitDist.nonneg x
  have hle : rp.globalMinTreeCost ≤ rp.minStateTreeCost x := rp.globalMinTreeCost_le x
  constructor
  · intro h0
    have hnot : ¬ (0 < rp.limitDist x) := by rw [h0]; exact lt_irrefl 0
    have hne : rp.minStateTreeCost x ≠ rp.globalMinTreeCost :=
      mt (rp.limitDist_pos_iff_minStateTreeCost_eq_min x).mpr hnot
    exact lt_of_le_of_ne hle (Ne.symm hne)
  · intro hlt
    have hnot : ¬ (0 < rp.limitDist x) :=
      fun hpos ↦ hlt.ne' ((rp.limitDist_pos_iff_minStateTreeCost_eq_min x).mp hpos)
    exact le_antisymm (not_lt.mp hnot) hnn

end LimitDist

/-! ### 5. Stochastic stability -/

section StochasticStability

variable {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}

/-- A state $x \in S$ is **stochastically stable** for a regular perturbation `rp` if it receives
strictly positive probability under the limiting stationary distribution `rp.limitDist`. -/
def IsStochasticallyStable (rp : RegularPerturbation P) (x : S) : Prop :=
  0 < rp.limitDist x

lemma isStochasticallyStable_def (rp : RegularPerturbation P) (x : S) :
    rp.IsStochasticallyStable x = (0 < rp.limitDist x) := by rfl

@[grind =]
lemma isStochasticallyStable_iff (rp : RegularPerturbation P) (x : S) :
    rp.IsStochasticallyStable x ↔ 0 < rp.limitDist x := Iff.rfl

/-- A subset $A \subseteq S$ is a **stochastically stable set** if it is nonempty and every element
of $A$ is stochastically stable. -/
def IsStochasticallyStableSet (rp : RegularPerturbation P) (A : Set S) : Prop :=
  A.Nonempty ∧ ∀ x ∈ A, rp.IsStochasticallyStable x

lemma isStochasticallyStableSet_def (rp : RegularPerturbation P) (A : Set S) :
    rp.IsStochasticallyStableSet A = (A.Nonempty ∧ ∀ x ∈ A, rp.IsStochasticallyStable x) := by rfl

@[grind =]
lemma isStochasticallyStableSet_iff (rp : RegularPerturbation P) (A : Set S) :
    rp.IsStochasticallyStableSet A ↔ A.Nonempty ∧ ∀ x ∈ A, rp.IsStochasticallyStable x := Iff.rfl

/-- The set of all stochastically stable states of a regular perturbation `rp`. -/
def maxStochasticallyStableSet (rp : RegularPerturbation P) : Set S :=
  {x : S | rp.IsStochasticallyStable x}

lemma maxStochasticallyStableSet_def (rp : RegularPerturbation P) :
    rp.maxStochasticallyStableSet = {x : S | rp.IsStochasticallyStable x} := by rfl

@[grind =]
lemma mem_maxStochasticallyStableSet_iff (rp : RegularPerturbation P) (x : S) :
    x ∈ rp.maxStochasticallyStableSet ↔ rp.IsStochasticallyStable x := Iff.rfl

/-- A state is stochastically stable if and only if its minimum rooted in-arborescence cost attains
the global minimum `rp.globalMinTreeCost`. -/
theorem isStochasticallyStable_iff_minStateTreeCost_eq_min [Nonempty S]
    (rp : RegularPerturbation P) (x : S) :
    rp.IsStochasticallyStable x ↔ rp.minStateTreeCost x = rp.globalMinTreeCost :=
  rp.limitDist_pos_iff_minStateTreeCost_eq_min x

/-- On any nonempty finite state space, the set of stochastically stable states is nonempty. -/
theorem maxStochasticallyStableSet_nonempty [Nonempty S] (rp : RegularPerturbation P) :
    rp.maxStochasticallyStableSet.Nonempty := by
  obtain ⟨r, hr⟩ := rp.exists_eq_globalMinTreeCost
  exact ⟨r, (rp.isStochasticallyStable_iff_minStateTreeCost_eq_min r).mpr hr⟩

/-- On any nonempty finite state space, `rp.maxStochasticallyStableSet` is a stochastically stable
set. -/
theorem isStochasticallyStableSet_maxStochasticallyStableSet [Nonempty S]
    (rp : RegularPerturbation P) :
    rp.IsStochasticallyStableSet rp.maxStochasticallyStableSet :=
  ⟨rp.maxStochasticallyStableSet_nonempty, fun _ hx ↦ hx⟩

end StochasticStability

end RegularPerturbation

/-! ### 6. Concrete positive and negative witnesses on `Fin 2` -/

section Witnesses

/-- Perturbed $2 \times 2$ transition matrix
$P^\varepsilon = \begin{pmatrix} 1 - \varepsilon^2 & \varepsilon^2 \\
\varepsilon & 1 - \varepsilon \end{pmatrix}$
used as a concrete regular perturbation of the identity matrix on `Fin 2`. -/
def finTwoPerturbedMatrix (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 - ε ^ 2 else ε ^ 2)
    else (if j = 0 then ε else 1 - ε)

lemma finTwoPerturbedMatrix_def (ε : ℝ) :
    finTwoPerturbedMatrix ε = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 - ε ^ 2 else ε ^ 2)
      else (if j = 0 then ε else 1 - ε) := by rfl

@[grind =]
lemma finTwoPerturbedMatrix_apply (ε : ℝ) (i j : Fin 2) :
    finTwoPerturbedMatrix ε i j =
      if i = 0 then (if j = 0 then 1 - ε ^ 2 else ε ^ 2)
      else (if j = 0 then ε else 1 - ε) := by rfl

/-- Resistance function on `Fin 2` with $c(0, 1) = 2$, $c(1, 0) = 1$, and $c(i, i) = 0$. -/
def finTwoCost (i j : Fin 2) : ℝ≥0∞ :=
  if i = j then 0 else if i = 0 then 2 else 1

lemma finTwoCost_def (i j : Fin 2) :
    finTwoCost i j = if i = j then 0 else if i = 0 then 2 else 1 := by rfl

@[grind =]
lemma finTwoCost_apply (i j : Fin 2) :
    finTwoCost i j = if i = j then 0 else if i = 0 then 2 else 1 := by rfl

private lemma finTwoPerturbedMatrix_nonneg {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (i j : Fin 2) : 0 ≤ finTwoPerturbedMatrix ε i j := by
  fin_cases i <;> fin_cases j
  · change 0 ≤ 1 - ε ^ 2; nlinarith [hε.1, hε.2]
  · change 0 ≤ ε ^ 2; exact sq_nonneg ε
  · change 0 ≤ ε; exact hε.1.le
  · change 0 ≤ 1 - ε; linarith [hε.2]

private lemma finTwoPerturbedMatrix_pos {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (i j : Fin 2) : 0 < finTwoPerturbedMatrix ε i j := by
  fin_cases i <;> fin_cases j
  · change 0 < 1 - ε ^ 2; nlinarith [hε.1, hε.2]
  · change 0 < ε ^ 2; exact sq_pos_of_pos hε.1
  · change 0 < ε; exact hε.1
  · change 0 < 1 - ε; linarith [hε.2]

private lemma finTwoPerturbedMatrix_pow_pos {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ k : ℕ, 1 ≤ k → ∀ i j : Fin 2, 0 < (finTwoPerturbedMatrix ε ^ k) i j
  | 0, hk, _, _ => by omega
  | k + 1, _, i, j => by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simpa [pow_one] using finTwoPerturbedMatrix_pos hε i j
    · rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_pos
        (fun z _ ↦ mul_pos (finTwoPerturbedMatrix_pow_pos hε k hkpos i z)
          (finTwoPerturbedMatrix_pos hε z j))
        univ_nonempty

/-- Concrete regular perturbation of the $2 \times 2$ identity matrix $I_2$ with
$P^\varepsilon = \begin{pmatrix} 1 - \varepsilon^2 & \varepsilon^2 \\
\varepsilon & 1 - \varepsilon \end{pmatrix}$
on $(0, 1)$, having resistances $c(0, 1) = 2$ and $c(1, 0) = 1$. -/
noncomputable def finTwoRegularPerturbation :
    RegularPerturbation (1 : Matrix (Fin 2) (Fin 2) ℝ) where
  Pε := finTwoPerturbedMatrix
  εBar := 1
  hεBar := zero_lt_one
  cost := finTwoCost
  stochastic := by
    intro ε hε
    refine ⟨finTwoPerturbedMatrix_nonneg hε, fun i ↦ ?_⟩
    fin_cases i <;> simp [Fin.sum_univ_two, finTwoPerturbedMatrix_apply]
  irreducible := by
    intro ε hε
    rw [Matrix.isIrreducible_iff_exists_pow_pos (finTwoPerturbedMatrix_nonneg hε)]
    exact fun i j ↦ ⟨1, Nat.one_pos, by simpa [pow_one] using finTwoPerturbedMatrix_pos hε i j⟩
  aperiodic := by
    intro ε hε x
    exact ⟨1, fun k hk ↦ by convert finTwoPerturbedMatrix_pow_pos hε k hk x x⟩
  continuousOn := by
    intro i j
    fin_cases i <;> fin_cases j
    · change ContinuousOn (fun ε : ℝ ↦ 1 - ε ^ 2) (Set.Ioo 0 1); fun_prop
    · change ContinuousOn (fun ε : ℝ ↦ ε ^ 2) (Set.Ioo 0 1); fun_prop
    · change ContinuousOn (fun ε : ℝ ↦ ε) (Set.Ioo 0 1); fun_prop
    · change ContinuousOn (fun ε : ℝ ↦ 1 - ε) (Set.Ioo 0 1); fun_prop
  tendsto_zero := by
    intro i j
    fin_cases i <;> fin_cases j
    · have h : ContinuousAt (fun ε : ℝ ↦ 1 - ε ^ 2) 0 := by fun_prop
      simpa [finTwoPerturbedMatrix_apply] using h.continuousWithinAt.tendsto
    · have h : ContinuousAt (fun ε : ℝ ↦ ε ^ 2) 0 := by fun_prop
      simpa [finTwoPerturbedMatrix_apply] using h.continuousWithinAt.tendsto
    · have h : ContinuousAt (fun ε : ℝ ↦ ε) 0 := by fun_prop
      exact h.continuousWithinAt.tendsto
    · have h : ContinuousAt (fun ε : ℝ ↦ 1 - ε) 0 := by fun_prop
      simpa [finTwoPerturbedMatrix_apply] using h.continuousWithinAt.tendsto
  cost_finite := by
    intro i j _
    fin_cases i <;> fin_cases j
    · refine ⟨1, zero_lt_one, ?_⟩
      have h : ContinuousAt (fun ε : ℝ ↦ 1 - ε ^ 2) 0 := by fun_prop
      simpa [finTwoCost_apply, finTwoPerturbedMatrix_apply] using h.continuousWithinAt.tendsto
    · refine ⟨1, zero_lt_one, ?_⟩
      change Tendsto (fun ε : ℝ ↦ ε ^ 2 / ε ^ (2 : ℝ≥0∞).toReal) (𝓝[>] 0) (𝓝 (1 : ℝ))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
      rw [h2, Real.rpow_two, div_self (sq_pos_of_pos hε).ne']
    · refine ⟨1, zero_lt_one, ?_⟩
      change Tendsto (fun ε : ℝ ↦ ε / ε ^ (1 : ℝ≥0∞).toReal) (𝓝[>] 0) (𝓝 (1 : ℝ))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      simp [div_self hε.ne']
    · refine ⟨1, zero_lt_one, ?_⟩
      have h : ContinuousAt (fun ε : ℝ ↦ 1 - ε) 0 := by fun_prop
      simpa [finTwoCost_apply, finTwoPerturbedMatrix_apply] using h.continuousWithinAt.tendsto
  cost_top := by
    intro i j htop
    fin_cases i <;> fin_cases j <;> simp [finTwoCost_apply] at htop

@[simp, grind =]
lemma finTwoRegularPerturbation_Pε :
    finTwoRegularPerturbation.Pε = finTwoPerturbedMatrix := by rfl

@[simp, grind =]
lemma finTwoRegularPerturbation_εBar :
    finTwoRegularPerturbation.εBar = 1 := by rfl

@[simp, grind =]
lemma finTwoRegularPerturbation_cost :
    finTwoRegularPerturbation.cost = finTwoCost := by rfl

private lemma finTwoRegularPerturbation_minStateTreeCost_zero :
    finTwoRegularPerturbation.minStateTreeCost 0 = 1 := by
  have herase : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  refine le_antisymm ?_ ?_
  · have harb : Matrix.IsInArborescence (0 : Fin 2) (fun _ ↦ 0) := ⟨rfl, fun _ ↦ ⟨1, rfl⟩⟩
    have hcost : arborescenceCost finTwoRegularPerturbation.cost 0 (fun _ ↦ 0) = 1 := by
      rw [arborescenceCost_def, herase, sum_singleton]; simp [finTwoCost_apply]
    exact hcost ▸ finTwoRegularPerturbation.minStateTreeCost_le harb
  · rw [RegularPerturbation.minStateTreeCost_def]
    refine le_iInf fun ⟨f, hf⟩ ↦ ?_
    have hf1 : f 1 = 0 := by
      have hne : f 1 ≠ 1 := hf.ne_self_of_ne (by decide)
      rcases Fin.eq_zero_or_eq_succ (f 1) with h0 | ⟨k, hk⟩
      · exact h0
      · rw [Fin.eq_zero k] at hk; exact absurd hk hne
    change 1 ≤ arborescenceCost finTwoRegularPerturbation.cost 0 f
    rw [arborescenceCost_def, herase, sum_singleton, hf1]; simp [finTwoCost_apply]

private lemma finTwoRegularPerturbation_minStateTreeCost_one :
    finTwoRegularPerturbation.minStateTreeCost 1 = 2 := by
  have herase : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  refine le_antisymm ?_ ?_
  · have harb : Matrix.IsInArborescence (1 : Fin 2) (fun _ ↦ 1) := ⟨rfl, fun _ ↦ ⟨1, rfl⟩⟩
    have hcost : arborescenceCost finTwoRegularPerturbation.cost 1 (fun _ ↦ 1) = 2 := by
      rw [arborescenceCost_def, herase, sum_singleton]; simp [finTwoCost_apply]
    exact hcost ▸ finTwoRegularPerturbation.minStateTreeCost_le harb
  · rw [RegularPerturbation.minStateTreeCost_def]
    refine le_iInf fun ⟨f, hf⟩ ↦ ?_
    have hf0 : f 0 = 1 := by
      have hne : f 0 ≠ 0 := hf.ne_self_of_ne (by decide)
      rcases Fin.eq_zero_or_eq_succ (f 0) with h0 | ⟨k, hk⟩
      · exact absurd h0 hne
      · rw [Fin.eq_zero k] at hk; exact hk
    change 2 ≤ arborescenceCost finTwoRegularPerturbation.cost 1 f
    rw [arborescenceCost_def, herase, sum_singleton, hf0]; simp [finTwoCost_apply]

private lemma finTwoRegularPerturbation_globalMinTreeCost :
    finTwoRegularPerturbation.globalMinTreeCost = 1 := by
  refine le_antisymm
    (finTwoRegularPerturbation_minStateTreeCost_zero ▸
      finTwoRegularPerturbation.globalMinTreeCost_le 0) ?_
  rw [RegularPerturbation.globalMinTreeCost_def]
  refine le_iInf fun r ↦ ?_
  fin_cases r
  · change 1 ≤ finTwoRegularPerturbation.minStateTreeCost 0
    rw [finTwoRegularPerturbation_minStateTreeCost_zero]
  · change 1 ≤ finTwoRegularPerturbation.minStateTreeCost 1
    rw [finTwoRegularPerturbation_minStateTreeCost_one]
    norm_num

/-- Positive witness on `Fin 2`: in `finTwoRegularPerturbation` ($c(0, 1) = 2$, $c(1, 0) = 1$),
state `0` is stochastically stable. -/
theorem isStochasticallyStable_finTwoRegularPerturbation_zero :
    finTwoRegularPerturbation.IsStochasticallyStable 0 := by
  rw [finTwoRegularPerturbation.isStochasticallyStable_iff_minStateTreeCost_eq_min,
    finTwoRegularPerturbation_minStateTreeCost_zero,
    finTwoRegularPerturbation_globalMinTreeCost]

/-- Negative witness on `Fin 2`: in `finTwoRegularPerturbation` ($c(0, 1) = 2$, $c(1, 0) = 1$),
state `1` is not stochastically stable. -/
theorem not_isStochasticallyStable_finTwoRegularPerturbation_one :
    ¬ finTwoRegularPerturbation.IsStochasticallyStable 1 := by
  rw [finTwoRegularPerturbation.isStochasticallyStable_iff_minStateTreeCost_eq_min,
    finTwoRegularPerturbation_minStateTreeCost_one,
    finTwoRegularPerturbation_globalMinTreeCost]
  norm_num

end Witnesses

end PaperLib.ProbabilityTheory
