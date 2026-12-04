module

public import PaperLib.Combinatorics.Network.MultiCommodity
public import PaperLib.Optimization.PiecewiseLinear.Epigraph

import Mathlib.Topology.Algebra.Monoid

/-!
# Static Traffic Assignment: Feasible Flows, Wardrop Equilibrium, and Congestion Gaps

Reusable infrastructure for static multi-commodity traffic assignment on explicit directed
multigraphs (`TauCeti.SimplePath`, `TauCeti.Assignment`), all proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), covering:

1. **Feasible multi-commodity path flows**: `IsFeasiblePathFlow`, `feasiblePathFlowSet`,
   convexity, closedness, compactness, and exact reachability-and-demand nonemptiness.
2. **Induced link flows**: `inducedLinkFlow` via `TauCeti.totalArcFlow` and
   `TauCeti.pathFlowToArc`, together with nonnegativity, linearity, and continuity.
3. **Travel times and Wardrop user equilibrium**: `linkTravelTime`, `pathTravelTime`,
   `minPathTravelTime`, `IsWardropEquilibrium`, and the shortest-path travel-time equality
   characterization under nonnegative link costs.
4. **System travel time, gaps, and BPR latencies**: `totalSystemTravelTime`,
   `shortestPathTravelTime`, `tapGap`, `relativeGap`, path-sum decomposition, nonnegativity, exact
   zero-gap equilibrium characterizations, and bridge lemmas for `Optimization.bprLatency`.

## Main definitions

* `PaperLib.TrafficAssignment.IsFeasiblePathFlow`,
  `PaperLib.TrafficAssignment.feasiblePathFlowSet`,
  `PaperLib.TrafficAssignment.inducedLinkFlow`,
  `PaperLib.TrafficAssignment.linkTravelTime`,
  `PaperLib.TrafficAssignment.pathTravelTime`,
  `PaperLib.TrafficAssignment.minPathTravelTime`,
  `PaperLib.TrafficAssignment.IsWardropEquilibrium`,
  `PaperLib.TrafficAssignment.shortestPathTravelTime`,
  `PaperLib.TrafficAssignment.totalSystemTravelTime`,
  `PaperLib.TrafficAssignment.tapGap`,
  `PaperLib.TrafficAssignment.relativeGap`.

## Main results

* `PaperLib.TrafficAssignment.nonempty_simplePath_iff_nonempty_arrowWalk`,
  `PaperLib.TrafficAssignment.convex_feasiblePathFlowSet`,
  `PaperLib.TrafficAssignment.isClosed_feasiblePathFlowSet`,
  `PaperLib.TrafficAssignment.isCompact_feasiblePathFlowSet`,
  `PaperLib.TrafficAssignment.nonempty_feasiblePathFlowSet_iff`.
* `PaperLib.TrafficAssignment.inducedLinkFlow_nonneg`,
  `PaperLib.TrafficAssignment.inducedLinkFlow_add`,
  `PaperLib.TrafficAssignment.inducedLinkFlow_smul`,
  `PaperLib.TrafficAssignment.continuous_inducedLinkFlow`.
* `PaperLib.TrafficAssignment.minPathTravelTime_le_pathTravelTime`,
  `PaperLib.TrafficAssignment.exists_simplePath_pathTravelTime_eq_minPathTravelTime`,
  `PaperLib.TrafficAssignment.isWardropEquilibrium_iff_eq_minPathTravelTime`.
* `PaperLib.TrafficAssignment.totalSystemTravelTime_inducedLinkFlow_eq_sum_path`,
  `PaperLib.TrafficAssignment.shortestPathTravelTime_le_totalSystemTravelTime`,
  `PaperLib.TrafficAssignment.tapGap_nonneg`,
  `PaperLib.TrafficAssignment.tapGap_eq_zero_iff_isWardropEquilibrium`,
  `PaperLib.TrafficAssignment.relativeGap_eq_div_sub_one`,
  `PaperLib.TrafficAssignment.relativeGap_nonneg`,
  `PaperLib.TrafficAssignment.relativeGap_eq_zero_iff_isWardropEquilibrium`.
* `PaperLib.TrafficAssignment.bprLatency_nonneg`,
  `PaperLib.TrafficAssignment.bprLatency_pos`,
  `PaperLib.TrafficAssignment.continuous_bprLatency`,
  `PaperLib.TrafficAssignment.strictMonoOn_bprLatency`.

## References

* M. Beckmann, C. B. McGuire, and C. B. Winsten, *Studies in the Economics of Transportation*,
  Yale University Press, New Haven, CT, 1956.
* S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  `doi:10.1017/cbo9780511804441`, ISBN 978-0-521-83378-3.
* G. Carlier, C. Jimenez, and F. Santambrogio, "Optimal Transportation with Traffic Congestion
  and Wardrop Equilibria," *SIAM Journal on Control and Optimization* **47** (2008), 1330–1350,
  `doi:10.1137/060672832`.
* F. Facchinei and J.-S. Pang, *Finite-Dimensional Variational Inequalities and Complementarity
  Problems*, Springer, 2004, `doi:10.1007/b97544`, ISBN 9780387955810.
* D. Paccagnan, B. Gentile, F. Parise, M. Kamgarpour, and J. Lygeros, "Nash and Wardrop
  Equilibria in Aggregative Games With Coupling Constraints," *IEEE Transactions on Automatic
  Control* **64** (2018), 1373–1388, `doi:10.1109/tac.2018.2849946`.
* T. Roughgarden, *Selfish Routing and the Price of Anarchy*, MIT Press, Cambridge, MA, 2005.

## Tags

traffic assignment, Wardrop equilibrium, path flow, congestion gap, BPR latency
-/

public section

namespace PaperLib.TrafficAssignment

open Finset TauCeti

/-! ### Feasible multi-commodity path flows -/

section FeasiblePathFlows

variable {V ι : Type*}

/-- Feasibility predicate for a multi-commodity simple-path flow `h` with origin-destination pairs
`(s k, t k)` and nonnegative demands `d k`: every path flow is nonnegative and the path flows for
each commodity `k` sum to `d k`. -/
@[expose]
def IsFeasiblePathFlow (Q : V → V → Type*) [Finite V] [∀ u v, Finite (Q u v)]
    (s t : ι → V) (d : ι → ℝ) (h : ∀ k, SimplePath Q (s k) (t k) → ℝ) : Prop :=
  (∀ k p, 0 ≤ h k p) ∧ (∀ k, ∑ p ∈ simplePathFinset Q (s k) (t k), h k p = d k)

/-- Definitional unfolding of `PaperLib.TrafficAssignment.IsFeasiblePathFlow`. -/
theorem isFeasiblePathFlow_def (Q : V → V → Type*) [Finite V] [∀ u v, Finite (Q u v)]
    (s t : ι → V) (d : ι → ℝ) (h : ∀ k, SimplePath Q (s k) (t k) → ℝ) :
    IsFeasiblePathFlow Q s t d h =
      ((∀ k p, 0 ≤ h k p) ∧ (∀ k, ∑ p ∈ simplePathFinset Q (s k) (t k), h k p = d k)) := rfl

/-- The set of all feasible multi-commodity simple-path flows for `(s, t, d)`. -/
@[expose]
def feasiblePathFlowSet (Q : V → V → Type*) [Finite V] [∀ u v, Finite (Q u v)]
    (s t : ι → V) (d : ι → ℝ) : Set (∀ k, SimplePath Q (s k) (t k) → ℝ) :=
  {h | IsFeasiblePathFlow Q s t d h}

/-- Definitional unfolding of `PaperLib.TrafficAssignment.feasiblePathFlowSet`. -/
theorem feasiblePathFlowSet_def (Q : V → V → Type*) [Finite V] [∀ u v, Finite (Q u v)]
    (s t : ι → V) (d : ι → ℝ) :
    feasiblePathFlowSet Q s t d = {h | IsFeasiblePathFlow Q s t d h} := rfl

/-- Existence of a simple directed path from `u` to `v` is equivalent to existence of an arbitrary
directed walk from `u` to `v`. -/
theorem nonempty_simplePath_iff_nonempty_arrowWalk {Q : V → V → Type*} (u v : V) :
    Nonempty (SimplePath Q u v) ↔ Nonempty (ArrowWalk Q u v) :=
  ⟨fun ⟨p⟩ ↦ ⟨p.1⟩, fun ⟨w⟩ ↦ let ⟨p, hp, _⟩ := ArrowWalk.exists_isPath_arrows_subset w; ⟨⟨p, hp⟩⟩⟩

section FeasiblePathFlowProps

variable {Q : V → V → Type*} [Finite V] [∀ u v, Finite (Q u v)]

/-- Characterization of `PaperLib.TrafficAssignment.IsFeasiblePathFlow`. -/
@[grind =]
theorem isFeasiblePathFlow_iff {s t : ι → V} {d : ι → ℝ}
    {h : ∀ k, SimplePath Q (s k) (t k) → ℝ} :
    IsFeasiblePathFlow Q s t d h ↔
      (∀ k p, 0 ≤ h k p) ∧ (∀ k, ∑ p ∈ simplePathFinset Q (s k) (t k), h k p = d k) := Iff.rfl

/-- Every component of a feasible path flow is nonnegative. -/
theorem IsFeasiblePathFlow.nonneg {s t : ι → V} {d : ι → ℝ}
    {h : ∀ k, SimplePath Q (s k) (t k) → ℝ} (hf : IsFeasiblePathFlow Q s t d h) (k : ι)
    (p : SimplePath Q (s k) (t k)) : 0 ≤ h k p := hf.1 k p

/-- For each commodity `k`, the path flows of a feasible flow sum to `d k`. -/
theorem IsFeasiblePathFlow.sum_eq {s t : ι → V} {d : ι → ℝ}
    {h : ∀ k, SimplePath Q (s k) (t k) → ℝ} (hf : IsFeasiblePathFlow Q s t d h) (k : ι) :
    ∑ p ∈ simplePathFinset Q (s k) (t k), h k p = d k := hf.2 k

/-- Feasibility implies every commodity demand `d k` is nonnegative. -/
theorem IsFeasiblePathFlow.demand_nonneg {s t : ι → V} {d : ι → ℝ}
    {h : ∀ k, SimplePath Q (s k) (t k) → ℝ} (hf : IsFeasiblePathFlow Q s t d h) (k : ι) :
    0 ≤ d k := by
  rw [← hf.sum_eq k]
  exact Finset.sum_nonneg fun p _ ↦ hf.nonneg k p

/-- Every path flow component in a feasible flow is bounded above by the commodity demand `d k`. -/
theorem IsFeasiblePathFlow.le_demand {s t : ι → V} {d : ι → ℝ}
    {h : ∀ k, SimplePath Q (s k) (t k) → ℝ} (hf : IsFeasiblePathFlow Q s t d h) (k : ι)
    (p : SimplePath Q (s k) (t k)) : h k p ≤ d k := by
  rw [← hf.sum_eq k]
  exact Finset.single_le_sum (fun q _ ↦ hf.nonneg k q) (mem_simplePathFinset p)

/-- Membership characterization for `PaperLib.TrafficAssignment.feasiblePathFlowSet`. -/
@[simp, grind =]
theorem mem_feasiblePathFlowSet_iff {s t : ι → V} {d : ι → ℝ}
    {h : ∀ k, SimplePath Q (s k) (t k) → ℝ} :
    h ∈ feasiblePathFlowSet Q s t d ↔ IsFeasiblePathFlow Q s t d h := Iff.rfl

/-- The set of feasible multi-commodity path flows is convex. -/
theorem convex_feasiblePathFlowSet (s t : ι → V) (d : ι → ℝ) :
    Convex ℝ (feasiblePathFlowSet Q s t d) := by
  intro h₁ hh₁ h₂ hh₂ a b ha hb hab
  rw [mem_feasiblePathFlowSet_iff, isFeasiblePathFlow_iff] at hh₁ hh₂ ⊢
  refine ⟨fun k p ↦ ?_, fun k ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hh₁.1 k p)) (mul_nonneg hb (hh₂.1 k p))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hh₁.2 k, hh₂.2 k, ← add_mul, hab, one_mul]

/-- The set of feasible multi-commodity path flows is closed in the product topology. -/
theorem isClosed_feasiblePathFlowSet (s t : ι → V) (d : ι → ℝ) :
    IsClosed (feasiblePathFlowSet Q s t d) := by
  have hset : feasiblePathFlowSet Q s t d =
      (⋂ (k : ι), ⋂ (p : SimplePath Q (s k) (t k)),
        {h : ∀ j, SimplePath Q (s j) (t j) → ℝ | 0 ≤ h k p}) ∩
      (⋂ (k : ι),
        {h : ∀ j, SimplePath Q (s j) (t j) → ℝ |
          ∑ p ∈ simplePathFinset Q (s k) (t k), h k p = d k}) := by
    ext h
    simp only [mem_feasiblePathFlowSet_iff, isFeasiblePathFlow_iff, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_ofPred_eq]
  rw [hset]
  refine IsClosed.inter (isClosed_iInter fun k ↦ isClosed_iInter fun p ↦ ?_)
    (isClosed_iInter fun k ↦ ?_)
  · exact isClosed_le continuous_const ((continuous_apply p).comp (continuous_apply k))
  · refine isClosed_eq ?_ continuous_const
    exact continuous_finsetSum _ fun p _ ↦ (continuous_apply p).comp (continuous_apply k)

/-- The set of feasible multi-commodity path flows is compact. -/
theorem isCompact_feasiblePathFlowSet (s t : ι → V) (d : ι → ℝ) :
    IsCompact (feasiblePathFlowSet Q s t d) := by
  let box : Set (∀ k, SimplePath Q (s k) (t k) → ℝ) :=
    Set.pi Set.univ fun k ↦ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) (d k)
  have hbox : IsCompact box :=
    isCompact_univ_pi fun k ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : feasiblePathFlowSet Q s t d ⊆ box := fun h hh k _ p _ ↦
    ⟨(mem_feasiblePathFlowSet_iff.mp hh).nonneg k p,
      (mem_feasiblePathFlowSet_iff.mp hh).le_demand k p⟩
  exact IsCompact.of_isClosed_subset hbox (isClosed_feasiblePathFlowSet s t d) hsub

/-- The feasible path-flow set is nonempty if and only if every demand `d k` is nonnegative and
every strictly positive demand `0 < d k` has at least one simple path from `s k` to `t k`. -/
theorem nonempty_feasiblePathFlowSet_iff (s t : ι → V) (d : ι → ℝ) :
    (feasiblePathFlowSet Q s t d).Nonempty ↔
      (∀ k, 0 ≤ d k) ∧ (∀ k, 0 < d k → Nonempty (SimplePath Q (s k) (t k))) := by
  classical
  constructor
  · rintro ⟨h, hh⟩
    have hf := mem_feasiblePathFlowSet_iff.mp hh
    refine ⟨fun k ↦ hf.demand_nonneg k, fun k hdk ↦ ?_⟩
    by_contra hne
    have hempty : simplePathFinset Q (s k) (t k) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      exact fun p _ ↦ hne ⟨p⟩
    have hsum := hf.sum_eq k
    rw [hempty, Finset.sum_empty] at hsum
    linarith
  · rintro ⟨hd, hreach⟩
    refine ⟨fun k ↦ if hk : d k = 0 then fun _ ↦ 0 else
        let p₀ := (hreach k (lt_of_le_of_ne (hd k) (Ne.symm hk))).some
        fun p ↦ if p = p₀ then d k else 0, ?_⟩
    rw [mem_feasiblePathFlowSet_iff, isFeasiblePathFlow_iff]
    refine ⟨fun k p ↦ ?_, fun k ↦ ?_⟩
    · by_cases hk : d k = 0
      · simp [hk]
      · simp only [hk, ↓reduceDIte]
        split_ifs
        · exact hd k
        · exact le_rfl
    · by_cases hk : d k = 0
      · simp [hk]
      · simp only [hk, ↓reduceDIte]
        let p₀ := (hreach k (lt_of_le_of_ne (hd k) (Ne.symm hk))).some
        change ∑ p ∈ simplePathFinset Q (s k) (t k), (if p = p₀ then d k else 0) = d k
        rw [Finset.sum_ite_eq']
        simp [mem_simplePathFinset p₀]

end FeasiblePathFlowProps

end FeasiblePathFlows

/-! ### Induced link flows -/

section PathFlowHelpers

variable {V ι : Type*} {Q : V → V → Type*} [Finite V] [∀ u v, Finite (Q u v)]

private lemma pathFlowToArc_zero {s t : ι → V} :
    pathFlowToArc (0 : ∀ k, SimplePath Q (s k) (t k) → ℝ) = 0 := by
  funext k u v e
  simp [pathFlowToArc_apply]

private lemma pathFlowToArc_add {s t : ι → V} (h₁ h₂ : ∀ k, SimplePath Q (s k) (t k) → ℝ) :
    pathFlowToArc (h₁ + h₂) = pathFlowToArc h₁ + pathFlowToArc h₂ := by
  classical
  funext k u v e
  simp only [Pi.add_apply, pathFlowToArc_apply, walkAssignment_apply, nsmul_eq_mul, mul_add,
    Finset.sum_add_distrib]

private lemma pathFlowToArc_sub {s t : ι → V} (h₁ h₂ : ∀ k, SimplePath Q (s k) (t k) → ℝ) :
    pathFlowToArc (h₁ - h₂) = pathFlowToArc h₁ - pathFlowToArc h₂ := by
  classical
  funext k u v e
  simp only [Pi.sub_apply, pathFlowToArc_apply, walkAssignment_apply, nsmul_eq_mul, mul_sub,
    Finset.sum_sub_distrib]

private lemma pathFlowToArc_smul {s t : ι → V} (c : ℝ)
    (h : ∀ k, SimplePath Q (s k) (t k) → ℝ) :
    pathFlowToArc (c • h) = c • pathFlowToArc h := by
  classical
  funext k u v e
  simp only [Pi.smul_apply, smul_eq_mul, pathFlowToArc_apply, walkAssignment_apply, nsmul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

end PathFlowHelpers

section InducedLinkFlow

variable {V ι : Type*} {Q : V → V → Type*} [Fintype ι] [Finite V] [∀ u v, Finite (Q u v)]

/-- Aggregate link-flow assignment `x(e) = ∑ k, ∑ p ∋ e, h k p` induced by a multi-commodity
simple-path flow `h`. -/
@[expose]
noncomputable def inducedLinkFlow {s t : ι → V}
    (h : ∀ k, SimplePath Q (s k) (t k) → ℝ) : Assignment Q ℝ :=
  totalArcFlow (pathFlowToArc h)

/-- Definitional unfolding of `PaperLib.TrafficAssignment.inducedLinkFlow`. -/
theorem inducedLinkFlow_def {s t : ι → V} (h : ∀ k, SimplePath Q (s k) (t k) → ℝ) :
    inducedLinkFlow h = totalArcFlow (pathFlowToArc h) := rfl

/-- Evaluation of `PaperLib.TrafficAssignment.inducedLinkFlow` on a single arrow `e : Q u v`. -/
@[simp, grind =]
theorem inducedLinkFlow_apply {s t : ι → V} (h : ∀ k, SimplePath Q (s k) (t k) → ℝ)
    {u v : V} (e : Q u v) :
    inducedLinkFlow h e = ∑ k, pathFlowToArc h k e := rfl

/-- Filtered path-sum representation of `PaperLib.TrafficAssignment.inducedLinkFlow`. -/
theorem inducedLinkFlow_eq_sum_filter {s t : ι → V} (h : ∀ k, SimplePath Q (s k) (t k) → ℝ)
    {u v : V} (e : Q u v) :
    inducedLinkFlow h e =
      (by classical
        exact ∑ k, ∑ p ∈ (simplePathFinset Q (s k) (t k)).filter
          (fun p ↦ ⟨u, v, e⟩ ∈ p.1.arrows), h k p) := by
  classical
  rw [inducedLinkFlow_apply]
  exact Finset.sum_congr rfl fun k _ ↦ pathFlowToArc_apply_eq_sum_filter h k e

/-- A nonnegative path flow induces a nonnegative aggregate link flow. -/
theorem inducedLinkFlow_nonneg {s t : ι → V} {h : ∀ k, SimplePath Q (s k) (t k) → ℝ}
    (hh : ∀ k p, 0 ≤ h k p) : 0 ≤ inducedLinkFlow h :=
  totalArcFlow_nonneg (pathFlowToArc_nonneg hh)

/-- The zero path flow induces the zero link assignment. -/
@[simp, grind =]
theorem inducedLinkFlow_zero {s t : ι → V} :
    inducedLinkFlow (0 : ∀ k, SimplePath Q (s k) (t k) → ℝ) = 0 := by
  rw [inducedLinkFlow_def, pathFlowToArc_zero, totalArcFlow_zero]

/-- Additivity of `PaperLib.TrafficAssignment.inducedLinkFlow`. -/
@[simp, grind =]
theorem inducedLinkFlow_add {s t : ι → V} (h₁ h₂ : ∀ k, SimplePath Q (s k) (t k) → ℝ) :
    inducedLinkFlow (h₁ + h₂) = inducedLinkFlow h₁ + inducedLinkFlow h₂ := by
  rw [inducedLinkFlow_def, pathFlowToArc_add, totalArcFlow_add, inducedLinkFlow_def,
    inducedLinkFlow_def]

/-- Subtraction preservation of `PaperLib.TrafficAssignment.inducedLinkFlow`. -/
@[simp, grind =]
theorem inducedLinkFlow_sub {s t : ι → V} (h₁ h₂ : ∀ k, SimplePath Q (s k) (t k) → ℝ) :
    inducedLinkFlow (h₁ - h₂) = inducedLinkFlow h₁ - inducedLinkFlow h₂ := by
  funext u v e
  simp only [inducedLinkFlow_apply, pathFlowToArc_sub, Pi.sub_apply, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `PaperLib.TrafficAssignment.inducedLinkFlow`. -/
@[simp, grind =]
theorem inducedLinkFlow_smul {s t : ι → V} (c : ℝ)
    (h : ∀ k, SimplePath Q (s k) (t k) → ℝ) :
    inducedLinkFlow (c • h) = c • inducedLinkFlow h := by
  funext u v e
  simp only [inducedLinkFlow_apply, pathFlowToArc_smul, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]

/-- Affine/convex-combination linearity of `PaperLib.TrafficAssignment.inducedLinkFlow`. -/
theorem inducedLinkFlow_smul_add_smul {s t : ι → V} (a b : ℝ)
    (h₁ h₂ : ∀ k, SimplePath Q (s k) (t k) → ℝ) :
    inducedLinkFlow (a • h₁ + b • h₂) = a • inducedLinkFlow h₁ + b • inducedLinkFlow h₂ := by
  rw [inducedLinkFlow_add, inducedLinkFlow_smul, inducedLinkFlow_smul]

/-- Continuity of the path-to-link projection `inducedLinkFlow` in the product topology. -/
theorem continuous_inducedLinkFlow {s t : ι → V} :
    Continuous (inducedLinkFlow (Q := Q) (s := s) (t := t)) := by
  classical
  refine continuous_pi fun u ↦ continuous_pi fun v ↦ continuous_pi fun e ↦ ?_
  have hfun : (fun h : ∀ k, SimplePath Q (s k) (t k) → ℝ ↦ inducedLinkFlow h e) =
      fun h ↦ ∑ k, ∑ p ∈ simplePathFinset Q (s k) (t k),
        ((p.1.arrows.count ⟨u, v, e⟩ : ℕ) : ℝ) * h k p := by
    funext h
    rw [inducedLinkFlow_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pathFlowToArc_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [walkAssignment_apply, nsmul_eq_mul]
  rw [hfun]
  refine continuous_finsetSum _ fun k _ ↦ continuous_finsetSum _ fun p _ ↦ ?_
  exact continuous_const.mul ((continuous_apply p).comp (continuous_apply k))

end InducedLinkFlow

/-! ### Travel times and Wardrop user equilibrium -/

section TravelTimes

variable {V ι : Type*} {Q : V → V → Type*}

/-- Link travel-time assignment `e ↦ costFn e (x e)` evaluated at link flow `x`. -/
@[expose]
def linkTravelTime (costFn : Assignment Q (ℝ → ℝ)) (x : Assignment Q ℝ) : Assignment Q ℝ :=
  fun _ _ e ↦ costFn e (x e)

/-- Definitional unfolding of `PaperLib.TrafficAssignment.linkTravelTime`. -/
theorem linkTravelTime_def (costFn : Assignment Q (ℝ → ℝ)) (x : Assignment Q ℝ) :
    linkTravelTime costFn x = fun _ _ e ↦ costFn e (x e) := rfl

/-- Evaluation of `PaperLib.TrafficAssignment.linkTravelTime` on an arrow `e : Q u v`. -/
@[simp, grind =]
theorem linkTravelTime_apply (costFn : Assignment Q (ℝ → ℝ)) (x : Assignment Q ℝ)
    {u v : V} (e : Q u v) : linkTravelTime costFn x e = costFn e (x e) := rfl

/-- Nonnegativity of `linkTravelTime` when `x` is nonnegative and each `costFn e` is nonnegative
on `[0, ∞)`. -/
theorem linkTravelTime_nonneg {costFn : Assignment Q (ℝ → ℝ)} {x : Assignment Q ℝ} (hx : 0 ≤ x)
    (hcost : ∀ u v (e : Q u v) y, 0 ≤ y → 0 ≤ costFn e y) :
    0 ≤ linkTravelTime costFn x :=
  fun u v e ↦ hcost u v e (x e) (hx u v e)

/-- Additive travel time along a simple directed path `p` at link flow `x`. -/
@[expose]
def pathTravelTime (costFn : Assignment Q (ℝ → ℝ)) (x : Assignment Q ℝ)
    {u v : V} (p : SimplePath Q u v) : ℝ :=
  walkCost (linkTravelTime costFn x) p.1

/-- Definitional unfolding of `PaperLib.TrafficAssignment.pathTravelTime`. -/
theorem pathTravelTime_def (costFn : Assignment Q (ℝ → ℝ)) (x : Assignment Q ℝ)
    {u v : V} (p : SimplePath Q u v) :
    pathTravelTime costFn x p = walkCost (linkTravelTime costFn x) p.1 := rfl

/-- The empty simple path has zero travel time. -/
@[simp, grind =]
theorem pathTravelTime_nil (costFn : Assignment Q (ℝ → ℝ)) (x : Assignment Q ℝ) (u : V) :
    pathTravelTime costFn x (SimplePath.nil u : SimplePath Q u u) = 0 := by
  rw [pathTravelTime_def, SimplePath.nil_val, walkCost_nil]

/-- A single-arrow simple path has travel time equal to that arrow's link travel time. -/
@[simp, grind =]
theorem pathTravelTime_single (costFn : Assignment Q (ℝ → ℝ)) (x : Assignment Q ℝ)
    {u v : V} (e : Q u v) (huv : u ≠ v) :
    pathTravelTime costFn x (SimplePath.single e huv) = costFn e (x e) := by
  rw [pathTravelTime_def, SimplePath.single_val, walkCost_cons, walkCost_nil, zero_add,
    linkTravelTime_apply]

/-- A path's travel time is nonnegative whenever `linkTravelTime costFn x` is nonnegative. -/
theorem pathTravelTime_nonneg {costFn : Assignment Q (ℝ → ℝ)} {x : Assignment Q ℝ}
    (hc : 0 ≤ linkTravelTime costFn x) {u v : V} (p : SimplePath Q u v) :
    0 ≤ pathTravelTime costFn x p := by
  rw [pathTravelTime_def, walkCost_def]
  exact List.sum_nonneg (List.forall_mem_map.mpr fun a _ ↦ hc a.1 a.2.1 a.2.2)

/-- Minimum travel time from `u` to `v` at link flow `x` via `TauCeti.shortestPathCost`.
Guarded by reachability `Nonempty (ArrowWalk Q u v)` (or `Nonempty (SimplePath Q u v)`) whenever
relating to path travel times. -/
@[expose]
noncomputable def minPathTravelTime (costFn : Assignment Q (ℝ → ℝ)) (x : Assignment Q ℝ)
    (u v : V) : ℝ :=
  shortestPathCost (linkTravelTime costFn x) u v

/-- Definitional unfolding of `PaperLib.TrafficAssignment.minPathTravelTime`. -/
theorem minPathTravelTime_def (costFn : Assignment Q (ℝ → ℝ)) (x : Assignment Q ℝ) (u v : V) :
    minPathTravelTime costFn x u v = shortestPathCost (linkTravelTime costFn x) u v := rfl

section ShortestPathProps

variable [Finite V] [∀ u v, Finite (Q u v)]

/-- Under nonnegative link travel times, `minPathTravelTime` is nonnegative. -/
theorem minPathTravelTime_nonneg {costFn : Assignment Q (ℝ → ℝ)} {x : Assignment Q ℝ}
    (hc : 0 ≤ linkTravelTime costFn x) (u v : V) :
    0 ≤ minPathTravelTime costFn x u v :=
  shortestPathCost_nonneg hc u v

/-- Under nonnegative link travel times, `minPathTravelTime` lower-bounds the travel time of every
simple directed path from `u` to `v`. -/
theorem minPathTravelTime_le_pathTravelTime {costFn : Assignment Q (ℝ → ℝ)} {x : Assignment Q ℝ}
    (hc : 0 ≤ linkTravelTime costFn x) {u v : V} (p : SimplePath Q u v) :
    minPathTravelTime costFn x u v ≤ pathTravelTime costFn x p := by
  refine WithTop.coe_le_coe.mp ?_
  rw [minPathTravelTime_def, pathTravelTime_def, coe_shortestPathCost_of_nonempty hc ⟨p.1⟩]
  exact shortestPathCompletion_le_walkCost hc p.1

/-- Under nonnegative link travel times, whenever `v` is reachable from `u`, `minPathTravelTime` is
attained by some simple directed path `p : SimplePath Q u v`. -/
theorem exists_simplePath_pathTravelTime_eq_minPathTravelTime {costFn : Assignment Q (ℝ → ℝ)}
    {x : Assignment Q ℝ} (hc : 0 ≤ linkTravelTime costFn x) {u v : V}
    (hreach : Nonempty (SimplePath Q u v)) :
    ∃ p : SimplePath Q u v, pathTravelTime costFn x p = minPathTravelTime costFn x u v := by
  have hw : Nonempty (ArrowWalk Q u v) := (nonempty_simplePath_iff_nonempty_arrowWalk u v).mp hreach
  obtain ⟨p, hp⟩ := exists_simplePath_walkCost_eq_shortestPathCompletion hc hw
  refine ⟨p, WithTop.coe_injective ?_⟩
  rw [pathTravelTime_def, minPathTravelTime_def, coe_shortestPathCost_of_nonempty hc hw, hp]

end ShortestPathProps

section Wardrop

variable [Fintype ι] [Finite V] [∀ u v, Finite (Q u v)]

/-- **Wardrop first principle (user equilibrium).** A multi-commodity path flow `h` is a Wardrop
equilibrium for link cost functions `costFn` and demands `(s, t, d)` if it is feasible and every
positively loaded path `p` for commodity `k` has travel time at most that of any competing simple
path `q` for the same commodity `k`. -/
@[expose]
def IsWardropEquilibrium (costFn : Assignment Q (ℝ → ℝ)) (s t : ι → V) (d : ι → ℝ)
    (h : ∀ k, SimplePath Q (s k) (t k) → ℝ) : Prop :=
  IsFeasiblePathFlow Q s t d h ∧
    ∀ k (p : SimplePath Q (s k) (t k)), 0 < h k p →
      ∀ q : SimplePath Q (s k) (t k),
        pathTravelTime costFn (inducedLinkFlow h) p ≤ pathTravelTime costFn (inducedLinkFlow h) q

/-- Definitional unfolding of `PaperLib.TrafficAssignment.IsWardropEquilibrium`. -/
theorem isWardropEquilibrium_def (costFn : Assignment Q (ℝ → ℝ)) (s t : ι → V) (d : ι → ℝ)
    (h : ∀ k, SimplePath Q (s k) (t k) → ℝ) :
    IsWardropEquilibrium costFn s t d h =
      (IsFeasiblePathFlow Q s t d h ∧
        ∀ k (p : SimplePath Q (s k) (t k)), 0 < h k p →
          ∀ q : SimplePath Q (s k) (t k),
            pathTravelTime costFn (inducedLinkFlow h) p ≤
              pathTravelTime costFn (inducedLinkFlow h) q) := rfl

/-- Logical characterization of `PaperLib.TrafficAssignment.IsWardropEquilibrium`. -/
@[grind =]
theorem isWardropEquilibrium_iff {costFn : Assignment Q (ℝ → ℝ)} {s t : ι → V} {d : ι → ℝ}
    {h : ∀ k, SimplePath Q (s k) (t k) → ℝ} :
    IsWardropEquilibrium costFn s t d h ↔
      IsFeasiblePathFlow Q s t d h ∧
        ∀ k (p : SimplePath Q (s k) (t k)), 0 < h k p →
          ∀ q : SimplePath Q (s k) (t k),
            pathTravelTime costFn (inducedLinkFlow h) p ≤
              pathTravelTime costFn (inducedLinkFlow h) q := Iff.rfl

/-- Every Wardrop equilibrium is a feasible path flow. -/
theorem IsWardropEquilibrium.feasible {costFn : Assignment Q (ℝ → ℝ)} {s t : ι → V} {d : ι → ℝ}
    {h : ∀ k, SimplePath Q (s k) (t k) → ℝ} (hw : IsWardropEquilibrium costFn s t d h) :
    IsFeasiblePathFlow Q s t d h := hw.1

/-- In a Wardrop equilibrium, any positively used path is no slower than any competing path. -/
theorem IsWardropEquilibrium.le_of_pos {costFn : Assignment Q (ℝ → ℝ)} {s t : ι → V} {d : ι → ℝ}
    {h : ∀ k, SimplePath Q (s k) (t k) → ℝ} (hw : IsWardropEquilibrium costFn s t d h)
    {k : ι} {p : SimplePath Q (s k) (t k)} (hp : 0 < h k p) (q : SimplePath Q (s k) (t k)) :
    pathTravelTime costFn (inducedLinkFlow h) p ≤ pathTravelTime costFn (inducedLinkFlow h) q :=
  hw.2 k p hp q

/-- **Shortest-path travel-time characterization of Wardrop equilibrium.** Under link cost functions
nonnegative on `[0, ∞)`, `h` is a Wardrop equilibrium if and only if `h` is feasible and every
positively loaded path attains `minPathTravelTime`. -/
theorem isWardropEquilibrium_iff_eq_minPathTravelTime {costFn : Assignment Q (ℝ → ℝ)}
    (hcost : ∀ u v (e : Q u v) y, 0 ≤ y → 0 ≤ costFn e y)
    {s t : ι → V} {d : ι → ℝ} {h : ∀ k, SimplePath Q (s k) (t k) → ℝ} :
    IsWardropEquilibrium costFn s t d h ↔
      IsFeasiblePathFlow Q s t d h ∧
        ∀ k (p : SimplePath Q (s k) (t k)), 0 < h k p →
          pathTravelTime costFn (inducedLinkFlow h) p =
            minPathTravelTime costFn (inducedLinkFlow h) (s k) (t k) := by
  constructor
  · intro hw
    have hc : 0 ≤ linkTravelTime costFn (inducedLinkFlow h) :=
      linkTravelTime_nonneg (inducedLinkFlow_nonneg hw.feasible.nonneg) hcost
    refine ⟨hw.feasible, fun k p hp ↦ ?_⟩
    obtain ⟨q, hq⟩ := exists_simplePath_pathTravelTime_eq_minPathTravelTime hc ⟨p⟩
    exact le_antisymm ((hw.le_of_pos hp q).trans_eq hq)
      (minPathTravelTime_le_pathTravelTime hc p)
  · rintro ⟨hfeas, heq⟩
    have hc : 0 ≤ linkTravelTime costFn (inducedLinkFlow h) :=
      linkTravelTime_nonneg (inducedLinkFlow_nonneg hfeas.nonneg) hcost
    refine ⟨hfeas, fun k p hp q ↦ ?_⟩
    rw [heq k p hp]
    exact minPathTravelTime_le_pathTravelTime hc q

end Wardrop

end TravelTimes

/-! ### System travel time, TAP gap, and relative gap -/

section ShortestPathTravelTime

variable {V ι : Type*} {Q : V → V → Type*} [Fintype ι]

/-- Shortest-path system travel time `∑ k, minPathTravelTime costFn x (s k) (t k) * d k` obtained
by routing all demand on minimum-cost paths at fixed link flow `x`. -/
@[expose]
noncomputable def shortestPathTravelTime (costFn : Assignment Q (ℝ → ℝ))
    (s t : ι → V) (d : ι → ℝ) (x : Assignment Q ℝ) : ℝ :=
  ∑ k, minPathTravelTime costFn x (s k) (t k) * d k

/-- Definitional unfolding of `PaperLib.TrafficAssignment.shortestPathTravelTime`. -/
theorem shortestPathTravelTime_def (costFn : Assignment Q (ℝ → ℝ))
    (s t : ι → V) (d : ι → ℝ) (x : Assignment Q ℝ) :
    shortestPathTravelTime costFn s t d x =
      ∑ k, minPathTravelTime costFn x (s k) (t k) * d k := rfl

/-- Nonnegativity of `shortestPathTravelTime` when demands, link flows, and link cost functions
are nonnegative. -/
theorem shortestPathTravelTime_nonneg [Finite V] [∀ u v, Finite (Q u v)]
    {costFn : Assignment Q (ℝ → ℝ)}
    (hcost : ∀ u v (e : Q u v) y, 0 ≤ y → 0 ≤ costFn e y)
    {s t : ι → V} {d : ι → ℝ} (hd : ∀ k, 0 ≤ d k) {x : Assignment Q ℝ} (hx : 0 ≤ x) :
    0 ≤ shortestPathTravelTime costFn s t d x := by
  rw [shortestPathTravelTime_def]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  exact mul_nonneg (minPathTravelTime_nonneg (linkTravelTime_nonneg hx hcost) (s k) (t k)) (hd k)

end ShortestPathTravelTime

section SystemGaps

variable {V ι : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]

/-- Total system travel time `∑ u v e, costFn e (x e) * x e` at link flow `x`. -/
@[expose]
def totalSystemTravelTime (costFn : Assignment Q (ℝ → ℝ)) (x : Assignment Q ℝ) : ℝ :=
  ∑ u, ∑ v, ∑ e : Q u v, costFn e (x e) * x e

/-- Definitional unfolding of `PaperLib.TrafficAssignment.totalSystemTravelTime`. -/
theorem totalSystemTravelTime_def (costFn : Assignment Q (ℝ → ℝ)) (x : Assignment Q ℝ) :
    totalSystemTravelTime costFn x = ∑ u, ∑ v, ∑ e : Q u v, costFn e (x e) * x e := rfl

/-- Total system travel time equals the cost pairing `assignmentCost (linkTravelTime costFn x) x`.
-/
theorem totalSystemTravelTime_eq_assignmentCost (costFn : Assignment Q (ℝ → ℝ))
    (x : Assignment Q ℝ) :
    totalSystemTravelTime costFn x = assignmentCost (linkTravelTime costFn x) x := by
  rw [totalSystemTravelTime_def, assignmentCost_def]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
    Finset.sum_congr rfl fun e _ ↦ ?_
  rw [smul_eq_mul, linkTravelTime_apply, mul_comm]

/-- Absolute traffic-assignment gap `totalSystemTravelTime - shortestPathTravelTime`. -/
@[expose]
noncomputable def tapGap [Fintype ι] (costFn : Assignment Q (ℝ → ℝ))
    (s t : ι → V) (d : ι → ℝ) (x : Assignment Q ℝ) : ℝ :=
  totalSystemTravelTime costFn x - shortestPathTravelTime costFn s t d x

/-- Definitional unfolding of `PaperLib.TrafficAssignment.tapGap`. -/
theorem tapGap_def [Fintype ι] (costFn : Assignment Q (ℝ → ℝ))
    (s t : ι → V) (d : ι → ℝ) (x : Assignment Q ℝ) :
    tapGap costFn s t d x =
      totalSystemTravelTime costFn x - shortestPathTravelTime costFn s t d x := rfl

/-- Relative traffic-assignment gap `tapGap / shortestPathTravelTime`. Guarded by
`0 < shortestPathTravelTime` or `shortestPathTravelTime ≠ 0` in theorems. -/
@[expose]
noncomputable def relativeGap [Fintype ι] (costFn : Assignment Q (ℝ → ℝ))
    (s t : ι → V) (d : ι → ℝ) (x : Assignment Q ℝ) : ℝ :=
  tapGap costFn s t d x / shortestPathTravelTime costFn s t d x

/-- Definitional unfolding of `PaperLib.TrafficAssignment.relativeGap`. -/
theorem relativeGap_def [Fintype ι] (costFn : Assignment Q (ℝ → ℝ))
    (s t : ι → V) (d : ι → ℝ) (x : Assignment Q ℝ) :
    relativeGap costFn s t d x =
      tapGap costFn s t d x / shortestPathTravelTime costFn s t d x := rfl

section GapTheorems

variable [Fintype ι]

/-- Bilinear pairing identity: pairing any link-cost assignment `c` with `inducedLinkFlow h`
equals the commodity-and-path sum of `h k p * walkCost c p.1`. -/
theorem assignmentCost_inducedLinkFlow (c : Assignment Q ℝ) {s t : ι → V}
    (h : ∀ k, SimplePath Q (s k) (t k) → ℝ) :
    assignmentCost c (inducedLinkFlow h) =
      ∑ k, ∑ p ∈ simplePathFinset Q (s k) (t k), h k p * walkCost c p.1 := by
  rw [inducedLinkFlow_def]
  have hsum : (totalArcFlow (pathFlowToArc h) : Assignment Q ℝ) = ∑ k, pathFlowToArc h k := by
    funext u v e
    simp only [totalArcFlow_apply, Finset.sum_apply]
  rw [hsum]
  have hadd : ∀ S : Finset ι,
      assignmentCost c (∑ k ∈ S, pathFlowToArc h k) =
        ∑ k ∈ S, assignmentCost c (pathFlowToArc h k) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert k S hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, assignmentCost_add_right, ih]
  rw [hadd Finset.univ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [assignmentCost_pathFlowToArc]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [smul_eq_mul]

/-- Path-sum identity: total system travel time of `inducedLinkFlow h` equals the sum over all
commodities and simple paths of `h k p * pathTravelTime costFn (inducedLinkFlow h) p`. -/
theorem totalSystemTravelTime_inducedLinkFlow_eq_sum_path (costFn : Assignment Q (ℝ → ℝ))
    {s t : ι → V} (h : ∀ k, SimplePath Q (s k) (t k) → ℝ) :
    totalSystemTravelTime costFn (inducedLinkFlow h) =
      ∑ k, ∑ p ∈ simplePathFinset Q (s k) (t k),
        h k p * pathTravelTime costFn (inducedLinkFlow h) p := by
  rw [totalSystemTravelTime_eq_assignmentCost, assignmentCost_inducedLinkFlow]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p _ ↦ by
    rw [pathTravelTime_def]

/-- Excess-cost path-sum formula for `tapGap` at the link flow induced by a feasible path flow. -/
theorem tapGap_inducedLinkFlow_eq_sum (costFn : Assignment Q (ℝ → ℝ)) {s t : ι → V}
    {d : ι → ℝ} {h : ∀ k, SimplePath Q (s k) (t k) → ℝ} (hfeas : IsFeasiblePathFlow Q s t d h) :
    tapGap costFn s t d (inducedLinkFlow h) =
      ∑ k, ∑ p ∈ simplePathFinset Q (s k) (t k),
        h k p * (pathTravelTime costFn (inducedLinkFlow h) p -
          minPathTravelTime costFn (inducedLinkFlow h) (s k) (t k)) := by
  rw [tapGap_def, totalSystemTravelTime_inducedLinkFlow_eq_sum_path, shortestPathTravelTime_def,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsp : minPathTravelTime costFn (inducedLinkFlow h) (s k) (t k) * d k =
      ∑ p ∈ simplePathFinset Q (s k) (t k),
        h k p * minPathTravelTime costFn (inducedLinkFlow h) (s k) (t k) := by
    rw [← hfeas.sum_eq k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
  rw [hsp, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [mul_sub]

/-- Shortest-path system travel time never exceeds total system travel time at a feasible flow
under nonnegative link costs. -/
theorem shortestPathTravelTime_le_totalSystemTravelTime {costFn : Assignment Q (ℝ → ℝ)}
    (hcost : ∀ u v (e : Q u v) y, 0 ≤ y → 0 ≤ costFn e y)
    {s t : ι → V} {d : ι → ℝ} {h : ∀ k, SimplePath Q (s k) (t k) → ℝ}
    (hfeas : IsFeasiblePathFlow Q s t d h) :
    shortestPathTravelTime costFn s t d (inducedLinkFlow h) ≤
      totalSystemTravelTime costFn (inducedLinkFlow h) := by
  rw [← sub_nonneg, ← tapGap_def, tapGap_inducedLinkFlow_eq_sum costFn hfeas]
  have hc := linkTravelTime_nonneg (inducedLinkFlow_nonneg hfeas.nonneg) hcost
  refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun p _ ↦ ?_
  exact mul_nonneg (hfeas.nonneg k p)
    (sub_nonneg.mpr (minPathTravelTime_le_pathTravelTime hc p))

/-- The absolute TAP gap of any feasible path flow is nonnegative under nonnegative link costs. -/
theorem tapGap_nonneg {costFn : Assignment Q (ℝ → ℝ)}
    (hcost : ∀ u v (e : Q u v) y, 0 ≤ y → 0 ≤ costFn e y)
    {s t : ι → V} {d : ι → ℝ} {h : ∀ k, SimplePath Q (s k) (t k) → ℝ}
    (hfeas : IsFeasiblePathFlow Q s t d h) :
    0 ≤ tapGap costFn s t d (inducedLinkFlow h) :=
  sub_nonneg.mpr (shortestPathTravelTime_le_totalSystemTravelTime hcost hfeas)

/-- **Zero-gap characterization of Wardrop equilibrium.** For a feasible path flow `h` and
nonnegative link costs, `tapGap` vanishes if and only if `h` is a Wardrop equilibrium. -/
theorem tapGap_eq_zero_iff_isWardropEquilibrium {costFn : Assignment Q (ℝ → ℝ)}
    (hcost : ∀ u v (e : Q u v) y, 0 ≤ y → 0 ≤ costFn e y)
    {s t : ι → V} {d : ι → ℝ} {h : ∀ k, SimplePath Q (s k) (t k) → ℝ}
    (hfeas : IsFeasiblePathFlow Q s t d h) :
    tapGap costFn s t d (inducedLinkFlow h) = 0 ↔
      IsWardropEquilibrium costFn s t d h := by
  have hc := linkTravelTime_nonneg (inducedLinkFlow_nonneg hfeas.nonneg) hcost
  have hterm_nn : ∀ k ∈ (Finset.univ : Finset ι), ∀ p ∈ simplePathFinset Q (s k) (t k),
      0 ≤ h k p * (pathTravelTime costFn (inducedLinkFlow h) p -
        minPathTravelTime costFn (inducedLinkFlow h) (s k) (t k)) := fun k _ p _ ↦
    mul_nonneg (hfeas.nonneg k p) (sub_nonneg.mpr (minPathTravelTime_le_pathTravelTime hc p))
  rw [tapGap_inducedLinkFlow_eq_sum costFn hfeas, Finset.sum_eq_zero_iff_of_nonneg
    (fun k hk ↦ Finset.sum_nonneg (hterm_nn k hk)),
    isWardropEquilibrium_iff_eq_minPathTravelTime hcost]
  constructor
  · intro hsum
    refine ⟨hfeas, fun k p hp ↦ ?_⟩
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg (hterm_nn k (Finset.mem_univ k))).mp
      (hsum k (Finset.mem_univ k)) p (mem_simplePathFinset p)
    rcases mul_eq_zero.mp hinner with h0 | hdiff
    · exact False.elim (hp.ne' h0)
    · exact sub_eq_zero.mp hdiff
  · rintro ⟨-, heq⟩ k _
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rcases (hfeas.nonneg k p).eq_or_lt with h0 | hp
    · rw [← h0, zero_mul]
    · rw [heq k p hp, sub_self, mul_zero]

/-- Whenever `shortestPathTravelTime` is nonzero, `relativeGap` equals
`totalSystemTravelTime / shortestPathTravelTime - 1`. -/
theorem relativeGap_eq_div_sub_one (costFn : Assignment Q (ℝ → ℝ)) (s t : ι → V) (d : ι → ℝ)
    {x : Assignment Q ℝ} (hsp : shortestPathTravelTime costFn s t d x ≠ 0) :
    relativeGap costFn s t d x =
      totalSystemTravelTime costFn x / shortestPathTravelTime costFn s t d x - 1 := by
  rw [relativeGap_def, tapGap_def, sub_div, div_self hsp]

/-- The relative TAP gap of a feasible path flow is nonnegative under nonnegative link costs. -/
theorem relativeGap_nonneg {costFn : Assignment Q (ℝ → ℝ)}
    (hcost : ∀ u v (e : Q u v) y, 0 ≤ y → 0 ≤ costFn e y)
    {s t : ι → V} {d : ι → ℝ} {h : ∀ k, SimplePath Q (s k) (t k) → ℝ}
    (hfeas : IsFeasiblePathFlow Q s t d h) :
    0 ≤ relativeGap costFn s t d (inducedLinkFlow h) :=
  div_nonneg (tapGap_nonneg hcost hfeas)
    (shortestPathTravelTime_nonneg hcost hfeas.demand_nonneg
      (inducedLinkFlow_nonneg hfeas.nonneg))

/-- **Zero relative-gap characterization of Wardrop equilibrium.** Whenever `h` is feasible, link
costs are nonnegative on `[0, ∞)`, and `shortestPathTravelTime > 0`, `relativeGap` vanishes if and
only if `h` is a Wardrop equilibrium. -/
theorem relativeGap_eq_zero_iff_isWardropEquilibrium {costFn : Assignment Q (ℝ → ℝ)}
    (hcost : ∀ u v (e : Q u v) y, 0 ≤ y → 0 ≤ costFn e y)
    {s t : ι → V} {d : ι → ℝ} {h : ∀ k, SimplePath Q (s k) (t k) → ℝ}
    (hfeas : IsFeasiblePathFlow Q s t d h)
    (hsp : 0 < shortestPathTravelTime costFn s t d (inducedLinkFlow h)) :
    relativeGap costFn s t d (inducedLinkFlow h) = 0 ↔
      IsWardropEquilibrium costFn s t d h := by
  rw [relativeGap_def, div_eq_zero_iff, or_iff_left hsp.ne']
  exact tapGap_eq_zero_iff_isWardropEquilibrium hcost hfeas

end GapTheorems

end SystemGaps

/-! ### Bureau of Public Roads (BPR) link-latency bridge lemmas -/

section BPRBridge

/-- BPR link latency is nonnegative whenever `0 ≤ τ` and `0 ≤ α`. -/
theorem bprLatency_nonneg {τ α : ℝ} (hτ : 0 ≤ τ) (hα : 0 ≤ α) (c u : ℝ) :
    0 ≤ Optimization.bprLatency τ α c u := by
  rw [Optimization.bprLatency_eq_add_bprDelay]
  exact add_nonneg hτ (Optimization.bprDelay_nonneg hτ hα c u)

/-- BPR link latency is strictly positive whenever `0 < τ` and `0 ≤ α`. -/
theorem bprLatency_pos {τ α : ℝ} (hτ : 0 < τ) (hα : 0 ≤ α) (c u : ℝ) :
    0 < Optimization.bprLatency τ α c u := by
  rw [Optimization.bprLatency_eq_add_bprDelay]
  exact add_pos_of_pos_of_nonneg hτ (Optimization.bprDelay_nonneg hτ.le hα c u)

/-- Global continuity of `Optimization.bprLatency τ α c`. -/
theorem continuous_bprLatency (τ α c : ℝ) : Continuous (Optimization.bprLatency τ α c) := by
  have hfun : Optimization.bprLatency τ α c = fun u ↦ τ + Optimization.bprDelay τ α c u :=
    funext fun u ↦ Optimization.bprLatency_eq_add_bprDelay τ α c u
  rw [hfun]
  exact continuous_const.add (Optimization.continuous_bprDelay τ α c)

/-- Strict monotonicity of `Optimization.bprLatency τ α c` on `[0, ∞)` whenever `0 < τ`, `0 < α`,
and `0 < c`. -/
theorem strictMonoOn_bprLatency {τ α c : ℝ} (hτ : 0 < τ) (hα : 0 < α) (hc : 0 < c) :
    StrictMonoOn (Optimization.bprLatency τ α c) (Set.Ici 0) := by
  intro u₁ hu₁ u₂ hu₂ hu
  rw [Optimization.bprLatency_eq_add_bprDelay, Optimization.bprLatency_eq_add_bprDelay]
  exact add_lt_add_right (Optimization.strictMonoOn_bprDelay hτ hα hc hu₁ hu₂ hu) τ

end BPRBridge

end PaperLib.TrafficAssignment
