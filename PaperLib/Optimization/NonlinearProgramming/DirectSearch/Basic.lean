module

public import Mathlib.Data.EReal.BigOperators
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Constrained Direct-Search Problems, Violation Barriers, and Interruptible Evaluation

Foundational theory for constrained direct-search and blackbox optimization problems over an
ambient space `X` with domain $\mathcal{X} \subseteq X$, extended-real objective
$f : X \to \overline{\mathbb{R}}$, and $m$ extended-real inequality constraints
$c_j : X \to \overline{\mathbb{R}}$ ($c_j(x) \le 0$), where $+\infty$ encodes failed or
unavailable simulation evaluations:

1. **Constrained problems, feasibility, and violation**: `PaperLib.DirectSearch.ConstrainedProblem`,
   `IsFeasible` / `feasibleSet`, squared-hinge violation $h(x) = \sum_{j=0}^{m-1} \max(c_j(x), 0)^2$
   on $\mathcal{X}$ (`+∞` outside $\mathcal{X}$), extreme barrier $f_\Omega$, and
   progressive-barrier Pareto dominance `pbDominates`.
2. **Cumulative partial violations and interruptible evaluation**: cumulative prefix sums
   $s_\ell(x) = \sum_{j < \ell} \max(c_j(x), 0)^2$ (`partialViolation`) and domain-guarded
   counterparts $h_\ell(x)$ (`domainPartialViolation`), monotonicity, and exact Phase 1
   interruption equivalences comparing $s_{\ell+1}(x) < v$ against $h(x) < v$.
3. **Prefix feasibility and hierarchical subproblems**: prefix-constrained feasible sets
   `IsPrefixFeasible` / `prefixFeasibleSet`, hierarchical subproblems `prefixSubproblem` minimizing
   $c_j$ subject to $c_0, \dots, c_{j-1} \le 0$, violation identities, and extreme-barrier descent
   and progression equivalences.
4. **Constraint permutations and sequential interruption cost accounting**: invariance under
   `Equiv.Perm (Fin m)`, minimal interruption indices `firstThresholdIdx` and `firstInfeasibleIdx`,
   and Phase 1, Phase 2 (interruptible and extreme-barrier), and hierarchical subproblem cost
   bounds (`phaseOneIntCost`, `phaseTwoIntCost`, `phaseTwoEbCost`, `prefixSubproblemIntCost`).
5. **Concrete `ℝ²` separation witnesses**: explicit examples in `EuclideanSpace ℝ (Fin 2)`
   separating the barrier, dominance, and sequential interruption notions above.

## Main declarations

Within `PaperLib.DirectSearch`:

- `ConstrainedProblem`, `ConstrainedProblem.IsFeasible`, `ConstrainedProblem.feasibleSet`,
  `ConstrainedProblem.violation`, `ConstrainedProblem.extremeBarrier`,
  `ConstrainedProblem.pbDominates`, `ConstrainedProblem.extremeBarrier_lt_extremeBarrier_iff`,
  `ConstrainedProblem.isFeasible_and_forall_obj_le_iff_extremeBarrier`,
  `ConstrainedProblem.isFeasible_and_forall_obj_le_iff_extremeBarrier_of_exists`,
  `ConstrainedProblem.pbDominates_iff_extremeBarrier_lt_of_isFeasible`.
- `ConstrainedProblem.partialViolation`, `ConstrainedProblem.domainPartialViolation`,
  `ConstrainedProblem.forall_partialViolation_lt_iff`,
  `ConstrainedProblem.exists_le_partialViolation_iff`.
- `ConstrainedProblem.IsPrefixFeasible`, `ConstrainedProblem.prefixFeasibleSet`,
  `ConstrainedProblem.prefixSubproblem`, `ConstrainedProblem.prefixSubproblem_violation`,
  `ConstrainedProblem.prefixSubproblem_extremeBarrier_lt_iff`,
  `ConstrainedProblem.prefixSubproblem_extremeBarrier_nonpos_iff`.
- `ConstrainedProblem.permuteConstraints`, `ConstrainedProblem.violation_permuteConstraints`,
  `ConstrainedProblem.extremeBarrier_permuteConstraints`.
- `fullConCost`, `ConstrainedProblem.firstThresholdIdx`, `ConstrainedProblem.firstInfeasibleIdx`,
  `ConstrainedProblem.phaseOneIntCost`, `ConstrainedProblem.phaseTwoIntCost`,
  `ConstrainedProblem.phaseTwoEbCost`, `ConstrainedProblem.prefixSubproblemIntCost`,
  `ConstrainedProblem.phaseOneIntCost_lt_full_iff`, `ConstrainedProblem.phaseTwoIntCost_le_eb`,
  `ConstrainedProblem.phaseTwoIntCost_lt_full_of_not_feasible_of_pos_tail`,
  `ConstrainedProblem.prefixSubproblemIntCost_lt_phaseTwo_full`.
-/

public section

namespace PaperLib.DirectSearch

/-! ### 1. Constrained Direct-Search Problems and Feasibility -/

/-- A constrained direct-search optimization problem over `X` with admissible domain `domain`,
extended-real objective `obj : X → EReal`, and `m` extended-real inequality constraints
`con j x ≤ 0` (`j : Fin m`), where `⊤` encodes failed or unavailable evaluations. -/
@[ext]
structure ConstrainedProblem (X : Type*) (m : ℕ) where
  /-- Admissible domain `𝒳 ⊆ X` where evaluations are attempted. -/
  domain : Set X
  /-- Extended-real objective function `f : X → EReal` to be minimized. -/
  obj : X → EReal
  /-- Extended-real inequality constraints `c_j : X → EReal` (`c_j(x) ≤ 0`). -/
  con : Fin m → X → EReal

private lemma max_coe_zero_sq (r : ℝ) : (max (r : EReal) 0) ^ 2 = ((max r 0 ^ 2 : ℝ) : EReal) := by
  rw [← EReal.coe_zero, ← EReal.coe_strictMono.monotone.map_max, ← EReal.coe_pow]

namespace ConstrainedProblem

section Feasibility

variable {X : Type*} {m : ℕ}

/-- Feasibility predicate: `x ∈ P.domain` and every constraint satisfies `P.con j x ≤ 0`. -/
def IsFeasible (P : ConstrainedProblem X m) (x : X) : Prop :=
  x ∈ P.domain ∧ ∀ j : Fin m, P.con j x ≤ 0
/-- Definitional unfolding of `ConstrainedProblem.IsFeasible`. -/
theorem isFeasible_def (P : ConstrainedProblem X m) (x : X) :
    P.IsFeasible x = (x ∈ P.domain ∧ ∀ j : Fin m, P.con j x ≤ 0) := by rfl
@[grind =] theorem isFeasible_iff (P : ConstrainedProblem X m) (x : X) :
    P.IsFeasible x ↔ x ∈ P.domain ∧ ∀ j : Fin m, P.con j x ≤ 0 := Iff.rfl
/-- Any feasible point lies in the problem domain `P.domain`. -/
theorem IsFeasible.mem_domain {P : ConstrainedProblem X m} {x : X} (hx : P.IsFeasible x) :
    x ∈ P.domain := hx.1
/-- At any feasible point, every inequality constraint is nonpositive. -/
theorem IsFeasible.con_nonpos {P : ConstrainedProblem X m} {x : X} (hx : P.IsFeasible x)
    (j : Fin m) : P.con j x ≤ 0 := hx.2 j
/-- The feasible set `{x : X | P.IsFeasible x}` of `P`. -/
def feasibleSet (P : ConstrainedProblem X m) : Set X := {x | P.IsFeasible x}
/-- Definitional unfolding of `ConstrainedProblem.feasibleSet`. -/
theorem feasibleSet_def (P : ConstrainedProblem X m) :
    P.feasibleSet = {x | P.IsFeasible x} := by rfl
@[simp, grind =] theorem mem_feasibleSet_iff (P : ConstrainedProblem X m) {x : X} :
    x ∈ P.feasibleSet ↔ P.IsFeasible x := Iff.rfl
/-- The feasible set is contained in the problem domain. -/
theorem feasibleSet_subset_domain (P : ConstrainedProblem X m) : P.feasibleSet ⊆ P.domain :=
  fun _ hx ↦ hx.mem_domain

end Feasibility

/-! ### 2. Violation Function, Extreme Barrier, and Progressive Barrier Dominance -/

section ViolationAndBarrier

variable {X : Type*} {m : ℕ}

private lemma max_zero_sq_nonneg (a : EReal) : 0 ≤ (max a 0) ^ 2 := by
  rw [pow_two]; exact EReal.mul_nonneg (le_max_right a 0) (le_max_right a 0)
private lemma max_zero_sq_eq_zero_iff {a : EReal} : (max a 0) ^ 2 = 0 ↔ a ≤ 0 := by
  rw [pow_two, mul_eq_zero, or_self, max_eq_right_iff]
private lemma max_zero_sq_eq_top_iff {a : EReal} : (max a 0) ^ 2 = ⊤ ↔ a = ⊤ := by
  cases a with
  | bot | top => simp [pow_two]
  | coe r =>
    rw [max_coe_zero_sq]
    exact iff_of_false (EReal.coe_ne_top _) (EReal.coe_ne_top _)

private lemma sum_eq_top_iff_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∑ i ∈ s, f i) = ⊤ ↔ ∃ i ∈ s, f i = ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [EReal.zero_ne_top]
  | @insert a s ha ih =>
    have hfa : f a ≠ ⊥ := (EReal.bot_lt_zero.trans_le (hf a (Finset.mem_insert_self a s))).ne'
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsnb : (∑ i ∈ s, f i) ≠ ⊥ :=
      (EReal.bot_lt_zero.trans_le (Finset.sum_nonneg hfs)).ne'
    rw [Finset.sum_insert ha, EReal.add_eq_top_iff]
    simp only [hfa, hsnb, ne_eq, not_false_eq_true, and_true, true_and, Finset.mem_insert,
      exists_eq_or_imp, ih hfs]

/-- Squared-hinge constraint violation function `h(x) = ∑ j, max (P.con j x) 0 ^ 2` for
`x ∈ P.domain`, and `⊤` for `x ∉ P.domain`. -/
noncomputable def violation (P : ConstrainedProblem X m) (x : X) : EReal := by
  classical exact if x ∈ P.domain then ∑ j : Fin m, (max (P.con j x) 0) ^ 2 else ⊤

/-- Definitional unfolding of `ConstrainedProblem.violation`. -/
theorem violation_def (P : ConstrainedProblem X m) (x : X) :
    P.violation x = (by classical
      exact if x ∈ P.domain then ∑ j : Fin m, (max (P.con j x) 0) ^ 2 else ⊤) := by rfl
@[simp] theorem violation_of_not_mem_domain (P : ConstrainedProblem X m) {x : X}
    (hx : x ∉ P.domain) : P.violation x = ⊤ := by classical simp [violation, hx]
/-- On `P.domain`, `P.violation x` equals the sum of squared positive constraint parts. -/
theorem violation_of_mem_domain (P : ConstrainedProblem X m) {x : X} (hx : x ∈ P.domain) :
    P.violation x = ∑ j : Fin m, (max (P.con j x) 0) ^ 2 := by classical simp [violation, hx]
/-- The constraint violation function is everywhere nonnegative. -/
theorem violation_nonneg (P : ConstrainedProblem X m) (x : X) : 0 ≤ P.violation x := by
  by_cases hx : x ∈ P.domain
  · rw [P.violation_of_mem_domain hx]
    exact Finset.sum_nonneg fun j _ ↦ max_zero_sq_nonneg (P.con j x)
  · simp [hx]
/-- The constraint violation function never takes the value `⊥`. -/
@[simp] theorem violation_ne_bot (P : ConstrainedProblem X m) (x : X) : P.violation x ≠ ⊥ :=
  (EReal.bot_lt_zero.trans_le (P.violation_nonneg x)).ne'
/-- Each individual squared constraint violation term is bounded above by `P.violation x`. -/
theorem max_con_sq_le_violation (P : ConstrainedProblem X m) (j : Fin m) (x : X) :
    (max (P.con j x) 0) ^ 2 ≤ P.violation x := by
  by_cases hx : x ∈ P.domain
  · rw [P.violation_of_mem_domain hx]
    exact Finset.single_le_sum (fun i _ ↦ max_zero_sq_nonneg (P.con i x)) (Finset.mem_univ j)
  · simp [hx]
/-- Zero-violation characterization: `P.violation x = 0 ↔ P.IsFeasible x`. -/
theorem violation_eq_zero_iff (P : ConstrainedProblem X m) (x : X) :
    P.violation x = 0 ↔ P.IsFeasible x := by
  by_cases hx : x ∈ P.domain
  · rw [P.violation_of_mem_domain hx, Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ max_zero_sq_nonneg (P.con j x)), isFeasible_iff]
    simp [hx]
  · rw [P.violation_of_not_mem_domain hx]; exact iff_of_false EReal.top_ne_zero fun h ↦ hx h.1
/-- Positive-violation characterization: `0 < P.violation x ↔ ¬ P.IsFeasible x`. -/
theorem violation_pos_iff (P : ConstrainedProblem X m) (x : X) :
    0 < P.violation x ↔ ¬ P.IsFeasible x := by
  rw [← P.violation_eq_zero_iff x, lt_iff_le_and_ne]
  exact ⟨fun h ↦ Ne.symm h.2, fun h ↦ ⟨P.violation_nonneg x, Ne.symm h⟩⟩
/-- Infinite-violation characterization: `P.violation x = ⊤` iff `x ∉ P.domain` or some
constraint evaluates to `⊤`. -/
theorem violation_eq_top_iff (P : ConstrainedProblem X m) (x : X) :
    P.violation x = ⊤ ↔ x ∉ P.domain ∨ ∃ j : Fin m, P.con j x = ⊤ := by
  by_cases hx : x ∈ P.domain
  · rw [P.violation_of_mem_domain hx, sum_eq_top_iff_of_nonneg Finset.univ
      (fun j _ ↦ max_zero_sq_nonneg (P.con j x))]
    simp [hx, max_zero_sq_eq_top_iff]
  · simp [hx]
/-- Finite-violation characterization: `P.violation x < ⊤` iff `x ∈ P.domain` and every
constraint is strictly below `⊤`. -/
theorem violation_lt_top_iff (P : ConstrainedProblem X m) (x : X) :
    P.violation x < ⊤ ↔ x ∈ P.domain ∧ ∀ j : Fin m, P.con j x < ⊤ := by
  rw [lt_top_iff_ne_top, ne_eq, P.violation_eq_top_iff]; push Not; simp [lt_top_iff_ne_top]
/-- Sufficient condition for finite violation: `x ∈ P.domain` and `∀ j, P.con j x < ⊤`. -/
theorem violation_lt_top_of_finite {P : ConstrainedProblem X m} {x : X} (hx : x ∈ P.domain)
    (hcon : ∀ j : Fin m, P.con j x < ⊤) : P.violation x < ⊤ :=
  (P.violation_lt_top_iff x).mpr ⟨hx, hcon⟩

/-- The extreme barrier function `f_Ω(x)`: equals `P.obj x` when `P.IsFeasible x`, and `⊤`
otherwise. -/
noncomputable def extremeBarrier (P : ConstrainedProblem X m) (x : X) : EReal := by
  classical exact if P.IsFeasible x then P.obj x else ⊤
/-- Definitional unfolding of `ConstrainedProblem.extremeBarrier`. -/
theorem extremeBarrier_def (P : ConstrainedProblem X m) (x : X) :
    P.extremeBarrier x = (by classical exact if P.IsFeasible x then P.obj x else ⊤) := by rfl
/-- At a feasible point `x`, `P.extremeBarrier x` equals `P.obj x`. -/
theorem extremeBarrier_of_isFeasible {P : ConstrainedProblem X m} {x : X}
    (hx : P.IsFeasible x) : P.extremeBarrier x = P.obj x := by
  rw [extremeBarrier_def]; classical simp only [hx, ↓reduceIte]
/-- At an infeasible point `x`, `P.extremeBarrier x` equals `⊤`. -/
theorem extremeBarrier_of_not_isFeasible {P : ConstrainedProblem X m} {x : X}
    (hx : ¬ P.IsFeasible x) : P.extremeBarrier x = ⊤ := by
  rw [extremeBarrier_def]; classical simp only [hx, ↓reduceIte]
/-- Strict extreme-barrier improvement: `P.extremeBarrier t < P.extremeBarrier x` iff `t` is
feasible and `P.obj t < P.extremeBarrier x`. -/
theorem extremeBarrier_lt_extremeBarrier_iff (P : ConstrainedProblem X m) (t x : X) :
    P.extremeBarrier t < P.extremeBarrier x ↔ P.IsFeasible t ∧ P.obj t < P.extremeBarrier x := by
  by_cases ht : P.IsFeasible t
  · simp only [P.extremeBarrier_of_isFeasible ht, ht, true_and]
  · simp only [P.extremeBarrier_of_not_isFeasible ht, ht, false_and, not_top_lt]
/-- Against any feasible incumbent `x`, a trial point `t` strictly improves the extreme barrier
if and only if `t` is feasible and `P.obj t < P.obj x`. -/
theorem extremeBarrier_lt_iff {P : ConstrainedProblem X m} {t x : X} (hx : P.IsFeasible x) :
    P.extremeBarrier t < P.extremeBarrier x ↔ P.IsFeasible t ∧ P.obj t < P.obj x := by
  rw [P.extremeBarrier_lt_extremeBarrier_iff, P.extremeBarrier_of_isFeasible hx]
/-- Between two feasible points, comparing `extremeBarrier` reduces to comparing `obj`. -/
theorem extremeBarrier_le_iff_of_isFeasible {P : ConstrainedProblem X m} {t x : X}
    (ht : P.IsFeasible t) (hx : P.IsFeasible x) :
    P.extremeBarrier t ≤ P.extremeBarrier x ↔ P.obj t ≤ P.obj x := by
  rw [P.extremeBarrier_of_isFeasible ht, P.extremeBarrier_of_isFeasible hx]
/-- Global constrained minimization on `P.feasibleSet` is equivalent to global unconstrained
minimization of `P.extremeBarrier` together with feasibility of the minimizer. -/
theorem isFeasible_and_forall_obj_le_iff_extremeBarrier (P : ConstrainedProblem X m) (x : X) :
    (P.IsFeasible x ∧ ∀ y ∈ P.feasibleSet, P.obj x ≤ P.obj y) ↔
      P.IsFeasible x ∧ ∀ y : X, P.extremeBarrier x ≤ P.extremeBarrier y := by
  refine and_congr_right fun hx ↦ ?_
  rw [P.extremeBarrier_of_isFeasible hx]
  refine ⟨fun hmin y ↦ ?_, fun hmin y hy ↦ ?_⟩
  · by_cases hy : P.IsFeasible y
    · rw [P.extremeBarrier_of_isFeasible hy]; exact hmin y hy
    · rw [P.extremeBarrier_of_not_isFeasible hy]; exact le_top
  · have hy' := hmin y; rwa [P.extremeBarrier_of_isFeasible hy] at hy'
/-- Under non-degeneracy (`∃ x₀, P.IsFeasible x₀ ∧ P.obj x₀ < ⊤`), feasible global minimizers of
`P.obj` coincide with unconstrained global minimizers of `P.extremeBarrier`. -/
theorem isFeasible_and_forall_obj_le_iff_extremeBarrier_of_exists {P : ConstrainedProblem X m}
    (h₀ : ∃ x₀ : X, P.IsFeasible x₀ ∧ P.obj x₀ < ⊤) (x : X) :
    (P.IsFeasible x ∧ ∀ y ∈ P.feasibleSet, P.obj x ≤ P.obj y) ↔
      ∀ y : X, P.extremeBarrier x ≤ P.extremeBarrier y := by
  rw [P.isFeasible_and_forall_obj_le_iff_extremeBarrier x]
  refine ⟨fun h ↦ h.2, fun hmin ↦ ⟨?_, hmin⟩⟩
  rcases h₀ with ⟨x₀, hx₀, hlt⟩
  by_contra hx
  have hle := hmin x₀
  rw [P.extremeBarrier_of_not_isFeasible hx, P.extremeBarrier_of_isFeasible hx₀] at hle
  exact (hle.trans_lt hlt).false

/-- Progressive-barrier dominance `x ≺_PB y`: neither objective nor violation increases from `x`
to `y`, and at least one of the two decreases strictly. -/
def pbDominates (P : ConstrainedProblem X m) (x y : X) : Prop :=
  P.obj x ≤ P.obj y ∧ P.violation x ≤ P.violation y ∧
    (P.obj x < P.obj y ∨ P.violation x < P.violation y)
/-- Definitional unfolding of `ConstrainedProblem.pbDominates`. -/
theorem pbDominates_def (P : ConstrainedProblem X m) (x y : X) :
    P.pbDominates x y = (P.obj x ≤ P.obj y ∧ P.violation x ≤ P.violation y ∧
      (P.obj x < P.obj y ∨ P.violation x < P.violation y)) := by rfl
/-- Characterization of progressive-barrier dominance `P.pbDominates x y`. -/
theorem pbDominates_iff (P : ConstrainedProblem X m) (x y : X) :
    P.pbDominates x y ↔ P.obj x ≤ P.obj y ∧ P.violation x ≤ P.violation y ∧
      (P.obj x < P.obj y ∨ P.violation x < P.violation y) := Iff.rfl
/-- Progressive-barrier dominance is irreflexive. -/
theorem pbDominates_irrefl (P : ConstrainedProblem X m) (x : X) : ¬ P.pbDominates x x := by
  rintro ⟨_, _, hlt | hlt⟩ <;> exact lt_irrefl _ hlt
/-- Progressive-barrier dominance is asymmetric. -/
theorem pbDominates_asymm {P : ConstrainedProblem X m} {x y : X} (hxy : P.pbDominates x y) :
    ¬ P.pbDominates y x := by
  rintro ⟨_ho, _hv, hlt | hlt⟩
  · exact (hxy.1.trans_lt hlt).false
  · exact (hxy.2.1.trans_lt hlt).false
/-- Progressive-barrier dominance is transitive. -/
theorem pbDominates_trans {P : ConstrainedProblem X m} {x y z : X}
    (hxy : P.pbDominates x y) (hyz : P.pbDominates y z) : P.pbDominates x z := by
  refine ⟨hxy.1.trans hyz.1, hxy.2.1.trans hyz.2.1, ?_⟩
  rcases hxy.2.2 with hox | hvx
  · exact .inl (hox.trans_le hyz.1)
  · rcases hyz.2.2 with hoy | _hvy
    · exact .inl (hxy.1.trans_lt hoy)
    · exact .inr (hvx.trans_le hyz.2.1)
/-- Any feasible point `x` with strictly better objective value than `y` PB-dominates `y`. -/
theorem pbDominates_of_isFeasible_lt {P : ConstrainedProblem X m} {x y : X}
    (hx : P.IsFeasible x) (hobj : P.obj x < P.obj y) : P.pbDominates x y := by
  refine ⟨hobj.le, ?_, .inl hobj⟩
  rw [(P.violation_eq_zero_iff x).mpr hx]; exact P.violation_nonneg y
/-- A feasible point `x` with objective no worse than an infeasible point `y` PB-dominates `y`. -/
theorem pbDominates_of_isFeasible_of_not_isFeasible {P : ConstrainedProblem X m} {x y : X}
    (hx : P.IsFeasible x) (hy : ¬ P.IsFeasible y) (hobj : P.obj x ≤ P.obj y) :
    P.pbDominates x y := by
  have hv : P.violation x < P.violation y := by
    rw [(P.violation_eq_zero_iff x).mpr hx]; exact (P.violation_pos_iff y).mpr hy
  exact ⟨hobj, hv.le, .inr hv⟩
/-- Against any feasible incumbent `x`, progressive-barrier dominance `P.pbDominates t x`
coincides with strict extreme-barrier improvement `P.extremeBarrier t < P.extremeBarrier x`. -/
theorem pbDominates_iff_extremeBarrier_lt_of_isFeasible {P : ConstrainedProblem X m} {t x : X}
    (hx : P.IsFeasible x) :
    P.pbDominates t x ↔ P.extremeBarrier t < P.extremeBarrier x := by
  rw [P.extremeBarrier_lt_iff hx, P.pbDominates_iff, (P.violation_eq_zero_iff x).mpr hx]
  refine ⟨fun ⟨_ho, hv, hlt⟩ ↦ ?_, fun ⟨ht, ho⟩ ↦ ?_⟩
  · have hvt : P.violation t = 0 := le_antisymm hv (P.violation_nonneg t)
    have ht : P.IsFeasible t := (P.violation_eq_zero_iff t).mp hvt
    rcases hlt with hobj | hvlt
    · exact ⟨ht, hobj⟩
    · exact absurd hvlt (by rw [hvt]; exact lt_irrefl 0)
  · have hvt : P.violation t = 0 := (P.violation_eq_zero_iff t).mpr ht
    exact ⟨ho.le, by rw [hvt], .inl ho⟩

end ViolationAndBarrier

/-! ### 3. Cumulative Partial Violations and Interruptible Acceptance -/

section PartialViolation

variable {X : Type*} {m : ℕ}

/-- Cumulative partial violation `s_ℓ(x) = ∑ j < ℓ, max (P.con j x) 0 ^ 2` across the first `ℓ`
constraints. -/
noncomputable def partialViolation (P : ConstrainedProblem X m) (ℓ : ℕ) (x : X) :
    EReal :=
  ∑ j : Fin m, if j.val < ℓ then (max (P.con j x) 0) ^ 2 else 0

/-- Definitional unfolding of `ConstrainedProblem.partialViolation`. -/
theorem partialViolation_def (P : ConstrainedProblem X m) (ℓ : ℕ) (x : X) :
    P.partialViolation ℓ x =
      ∑ j : Fin m, if j.val < ℓ then (max (P.con j x) 0) ^ 2 else 0 := by rfl
@[simp] theorem partialViolation_zero (P : ConstrainedProblem X m) (x : X) :
    P.partialViolation 0 x = 0 := by simp [partialViolation]
/-- One-step recurrence for `partialViolation` at `ℓ < m`: adding constraint `⟨ℓ, hℓ⟩`. -/
theorem partialViolation_succ (P : ConstrainedProblem X m) {ℓ : ℕ} (hℓ : ℓ < m) (x : X) :
    P.partialViolation (ℓ + 1) x = P.partialViolation ℓ x + (max (P.con ⟨ℓ, hℓ⟩ x) 0) ^ 2 := by
  rw [partialViolation_def, partialViolation_def]
  have hterm : ∀ j : Fin m,
      (if j.val < ℓ + 1 then (max (P.con j x) 0) ^ 2 else 0) =
        (if j.val < ℓ then (max (P.con j x) 0) ^ 2 else 0) +
          (if j = ⟨ℓ, hℓ⟩ then (max (P.con ⟨ℓ, hℓ⟩ x) 0) ^ 2 else 0) := by
    intro j
    by_cases hjeq : j = ⟨ℓ, hℓ⟩
    · subst hjeq; simp
    · have hval : j.val ≠ ℓ := fun h ↦ hjeq (Fin.ext h)
      have hlt : (j.val < ℓ + 1) ↔ (j.val < ℓ) := by
        rw [Nat.lt_succ_iff]; exact ⟨fun h ↦ lt_of_le_of_ne h hval, Nat.le_of_lt⟩
      simp [hjeq, hlt]
  simp_rw [hterm, Finset.sum_add_distrib]; simp
/-- Every cumulative partial violation is nonnegative. -/
theorem partialViolation_nonneg (P : ConstrainedProblem X m) (ℓ : ℕ) (x : X) :
    0 ≤ P.partialViolation ℓ x := by
  rw [partialViolation_def]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs
  · exact max_zero_sq_nonneg (P.con j x)
  · exact le_rfl
/-- No cumulative partial violation takes the value `⊥`. -/
@[simp] theorem partialViolation_ne_bot (P : ConstrainedProblem X m) (ℓ : ℕ) (x : X) :
    P.partialViolation ℓ x ≠ ⊥ :=
  (EReal.bot_lt_zero.trans_le (P.partialViolation_nonneg ℓ x)).ne'
/-- Cumulative partial violations are monotone nondecreasing in the prefix length `ℓ`. -/
theorem partialViolation_mono {P : ConstrainedProblem X m} {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) (x : X) :
    P.partialViolation ℓ₁ x ≤ P.partialViolation ℓ₂ x := by
  rw [partialViolation_def, partialViolation_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h₁ h) h₂
  · exact max_zero_sq_nonneg (P.con j x)
  · exact le_rfl
/-- Every cumulative partial violation is bounded above by the full violation `P.violation x`. -/
theorem partialViolation_le_violation (P : ConstrainedProblem X m) (ℓ : ℕ) (x : X) :
    P.partialViolation ℓ x ≤ P.violation x := by
  by_cases hx : x ∈ P.domain
  · rw [partialViolation_def, P.violation_of_mem_domain hx]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs
    · exact le_rfl
    · exact max_zero_sq_nonneg (P.con j x)
  · simp [hx]
/-- Once all `m` constraints are included (`m ≤ ℓ`), `partialViolation` on `P.domain` equals
`P.violation x`. -/
theorem partialViolation_eq_violation {P : ConstrainedProblem X m} {ℓ : ℕ} {x : X}
    (hℓ : m ≤ ℓ) (hx : x ∈ P.domain) : P.partialViolation ℓ x = P.violation x := by
  rw [partialViolation_def, P.violation_of_mem_domain hx]
  exact Finset.sum_congr rfl fun j _ ↦ ite_eq_left (lt_of_lt_of_le j.isLt hℓ)
/-- Phase 1 interruptible acceptance criterion: on `P.domain` with `0 < m`, every cumulative
partial violation stays strictly below `v` iff `P.violation x < v`. -/
theorem forall_partialViolation_lt_iff {P : ConstrainedProblem X m} (hm : 0 < m)
    {x : X} (hx : x ∈ P.domain) (v : EReal) :
    (∀ ℓ : Fin m, P.partialViolation (ℓ.val + 1) x < v) ↔ P.violation x < v := by
  refine ⟨fun h ↦ ?_, fun h ℓ ↦ (P.partialViolation_le_violation (ℓ.val + 1) x).trans_lt h⟩
  have hspec := h ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  rwa [Nat.sub_add_cancel hm, P.partialViolation_eq_violation le_rfl hx] at hspec
/-- Phase 1 interruptible rejection criterion: on `P.domain` with `0 < m`, some cumulative partial
violation reaches or exceeds `v` iff `v ≤ P.violation x`. -/
theorem exists_le_partialViolation_iff {P : ConstrainedProblem X m} (hm : 0 < m)
    {x : X} (hx : x ∈ P.domain) (v : EReal) :
    (∃ ℓ : Fin m, v ≤ P.partialViolation (ℓ.val + 1) x) ↔ v ≤ P.violation x := by
  have hneg := not_congr (P.forall_partialViolation_lt_iff hm hx v)
  push Not at hneg; exact hneg

/-- Domain-guarded cumulative partial violation `h_ℓ(x)`: equals `P.partialViolation ℓ x` for
`x ∈ P.domain`, and `⊤` for `x ∉ P.domain`. -/
noncomputable def domainPartialViolation (P : ConstrainedProblem X m) (ℓ : ℕ) (x : X) : EReal := by
  classical exact if x ∈ P.domain then P.partialViolation ℓ x else ⊤
/-- On `P.domain`, `P.domainPartialViolation ℓ x` equals `P.partialViolation ℓ x`. -/
theorem domainPartialViolation_of_mem_domain (P : ConstrainedProblem X m) (ℓ : ℕ) {x : X}
    (hx : x ∈ P.domain) : P.domainPartialViolation ℓ x = P.partialViolation ℓ x := by
  classical simp [domainPartialViolation, hx]
/-- Outside `P.domain`, `P.domainPartialViolation ℓ x` equals `⊤`. -/
@[simp] theorem domainPartialViolation_of_not_mem_domain (P : ConstrainedProblem X m) (ℓ : ℕ)
    {x : X} (hx : x ∉ P.domain) : P.domainPartialViolation ℓ x = ⊤ := by
  classical simp [domainPartialViolation, hx]
/-- Every domain-guarded partial violation is nonnegative. -/
theorem domainPartialViolation_nonneg (P : ConstrainedProblem X m) (ℓ : ℕ) (x : X) :
    0 ≤ P.domainPartialViolation ℓ x := by
  by_cases hx : x ∈ P.domain
  · rw [P.domainPartialViolation_of_mem_domain ℓ hx]; exact P.partialViolation_nonneg ℓ x
  · simp [hx]
/-- Domain-guarded partial violations are monotone nondecreasing in the prefix length `ℓ`. -/
theorem domainPartialViolation_mono {P : ConstrainedProblem X m} {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂)
    (x : X) : P.domainPartialViolation ℓ₁ x ≤ P.domainPartialViolation ℓ₂ x := by
  by_cases hx : x ∈ P.domain
  · rw [P.domainPartialViolation_of_mem_domain ℓ₁ hx, P.domainPartialViolation_of_mem_domain ℓ₂ hx]
    exact P.partialViolation_mono h x
  · simp [hx]
/-- Once `m ≤ ℓ`, `P.domainPartialViolation ℓ x` equals `P.violation x` everywhere. -/
theorem domainPartialViolation_eq_violation {P : ConstrainedProblem X m} {ℓ : ℕ} (hℓ : m ≤ ℓ)
    (x : X) : P.domainPartialViolation ℓ x = P.violation x := by
  by_cases hx : x ∈ P.domain
  · rw [P.domainPartialViolation_of_mem_domain ℓ hx, P.partialViolation_eq_violation hℓ hx]
  · rw [P.domainPartialViolation_of_not_mem_domain ℓ hx, P.violation_of_not_mem_domain hx]
/-- Feasibility holds iff `x ∈ P.domain` and the full cumulative partial violation vanishes. -/
theorem isFeasible_iff_mem_domain_and_partialViolation_eq_zero (P : ConstrainedProblem X m)
    (x : X) : P.IsFeasible x ↔ x ∈ P.domain ∧ P.partialViolation m x = 0 := by
  by_cases hx : x ∈ P.domain
  · rw [P.partialViolation_eq_violation le_rfl hx, P.violation_eq_zero_iff]
    simp [hx]
  · exact iff_of_false (fun h ↦ hx h.mem_domain) (fun h ↦ hx h.1)

end PartialViolation

/-! ### 4. Prefix Feasibility and Hierarchical Subproblems -/

section PrefixSubproblem

variable {X : Type*} {m : ℕ}

/-- Prefix feasibility predicate: `x ∈ P.domain` and constraints `j` with `j.val < k` satisfy
`P.con j x ≤ 0`. -/
def IsPrefixFeasible (P : ConstrainedProblem X m) (k : ℕ) (x : X) : Prop :=
  x ∈ P.domain ∧ ∀ j : Fin m, j.val < k → P.con j x ≤ 0
/-- Definitional unfolding of `ConstrainedProblem.IsPrefixFeasible`. -/
theorem isPrefixFeasible_def (P : ConstrainedProblem X m) (k : ℕ) (x : X) :
    P.IsPrefixFeasible k x = (x ∈ P.domain ∧ ∀ j : Fin m, j.val < k → P.con j x ≤ 0) := by rfl
@[grind =] theorem isPrefixFeasible_iff (P : ConstrainedProblem X m) (k : ℕ) (x : X) :
    P.IsPrefixFeasible k x ↔ x ∈ P.domain ∧ ∀ j : Fin m, j.val < k → P.con j x ≤ 0 := Iff.rfl
/-- Any prefix-feasible point lies in `P.domain`. -/
theorem IsPrefixFeasible.mem_domain {P : ConstrainedProblem X m} {k : ℕ} {x : X}
    (hx : P.IsPrefixFeasible k x) : x ∈ P.domain := hx.1
/-- At a `k`-prefix-feasible point, every constraint `j` with `j.val < k` is nonpositive. -/
theorem IsPrefixFeasible.con_nonpos {P : ConstrainedProblem X m} {k : ℕ} {x : X}
    (hx : P.IsPrefixFeasible k x) {j : Fin m} (hj : j.val < k) :
    P.con j x ≤ 0 := hx.2 j hj
/-- The `k`-prefix feasible set `{x : X | P.IsPrefixFeasible k x}`. -/
def prefixFeasibleSet (P : ConstrainedProblem X m) (k : ℕ) : Set X :=
  {x | P.IsPrefixFeasible k x}
/-- Definitional unfolding of `ConstrainedProblem.prefixFeasibleSet`. -/
theorem prefixFeasibleSet_def (P : ConstrainedProblem X m) (k : ℕ) :
    P.prefixFeasibleSet k = {x | P.IsPrefixFeasible k x} := by rfl
@[simp, grind =] theorem mem_prefixFeasibleSet_iff (P : ConstrainedProblem X m) (k : ℕ)
    {x : X} : x ∈ P.prefixFeasibleSet k ↔ P.IsPrefixFeasible k x := Iff.rfl
/-- Zero-prefix feasibility reduces to domain membership `x ∈ P.domain`. -/
theorem isPrefixFeasible_zero_iff (P : ConstrainedProblem X m) (x : X) :
    P.IsPrefixFeasible 0 x ↔ x ∈ P.domain := by simp [isPrefixFeasible_iff]
/-- Prefix feasibility is antitone in the prefix length `k`. -/
theorem isPrefixFeasible_anti {P : ConstrainedProblem X m} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {x : X}
    (hx : P.IsPrefixFeasible k₂ x) : P.IsPrefixFeasible k₁ x :=
  ⟨hx.1, fun j hj ↦ hx.2 j (lt_of_lt_of_le hj h)⟩
/-- Prefix feasible sets shrink monotonically as `k` increases. -/
theorem prefixFeasibleSet_anti (P : ConstrainedProblem X m) : Antitone P.prefixFeasibleSet :=
  fun _ _ h _ hx ↦ P.isPrefixFeasible_anti h hx
/-- Once `m ≤ k`, prefix feasibility coincides with full feasibility `P.IsFeasible x`. -/
theorem isPrefixFeasible_eq_isFeasible (P : ConstrainedProblem X m) {k : ℕ} (hk : m ≤ k)
    (x : X) : P.IsPrefixFeasible k x = P.IsFeasible x :=
  propext ⟨fun hx ↦ ⟨hx.1, fun j ↦ hx.2 j (lt_of_lt_of_le j.isLt hk)⟩,
    fun hx ↦ ⟨hx.1, fun j _ ↦ hx.2 j⟩⟩
/-- Once `m ≤ k`, the prefix feasible set equals `P.feasibleSet`. -/
theorem prefixFeasibleSet_eq_feasibleSet (P : ConstrainedProblem X m) {k : ℕ} (hk : m ≤ k) :
    P.prefixFeasibleSet k = P.feasibleSet := by
  ext x; rw [mem_prefixFeasibleSet_iff, mem_feasibleSet_iff, P.isPrefixFeasible_eq_isFeasible hk x]
/-- One-step characterization of prefix feasibility at `k < m`. -/
theorem isPrefixFeasible_succ_iff (P : ConstrainedProblem X m) {k : ℕ} (hk : k < m) (x : X) :
    P.IsPrefixFeasible (k + 1) x ↔ P.IsPrefixFeasible k x ∧ P.con ⟨k, hk⟩ x ≤ 0 := by
  refine ⟨fun hx ↦ ⟨P.isPrefixFeasible_anti (Nat.le_succ k) hx, hx.2 ⟨k, hk⟩ (Nat.lt_succ_self k)⟩,
    fun ⟨hx, hcon⟩ ↦ ⟨hx.1, fun j hj ↦ ?_⟩⟩
  rw [Nat.lt_succ_iff] at hj
  rcases lt_or_eq_of_le hj with hjlt | hjeq
  · exact hx.2 j hjlt
  · have hfin : j = ⟨k, hk⟩ := Fin.ext hjeq; simpa [hfin] using hcon
/-- On `P.domain`, `P.IsPrefixFeasible k x` holds iff `P.partialViolation k x = 0`. -/
theorem isPrefixFeasible_iff_partialViolation_eq_zero {P : ConstrainedProblem X m} {k : ℕ}
    {x : X} (hx : x ∈ P.domain) : P.IsPrefixFeasible k x ↔ P.partialViolation k x = 0 := by
  rw [partialViolation_def, Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
    split_ifs
    · exact max_zero_sq_nonneg (P.con j x)
    · exact le_rfl]
  refine ⟨fun hpf j _ ↦ ?_, fun hsum ↦ ⟨hx, fun j hj ↦ ?_⟩⟩
  · split_ifs with hj
    · exact max_zero_sq_eq_zero_iff.mpr (hpf.2 j hj)
    · rfl
  · have hterm := hsum j (Finset.mem_univ j)
    rw [ite_eq_left hj, max_zero_sq_eq_zero_iff] at hterm; exact hterm
/-- Prefix feasibility `P.IsPrefixFeasible k x` holds iff `P.domainPartialViolation k x = 0`. -/
theorem isPrefixFeasible_iff_domainPartialViolation_eq_zero (P : ConstrainedProblem X m)
    (k : ℕ) (x : X) : P.IsPrefixFeasible k x ↔ P.domainPartialViolation k x = 0 := by
  by_cases hx : x ∈ P.domain
  · rw [P.domainPartialViolation_of_mem_domain k hx,
      P.isPrefixFeasible_iff_partialViolation_eq_zero hx]
  · rw [P.domainPartialViolation_of_not_mem_domain k hx]
    exact iff_of_false (fun h ↦ hx h.mem_domain) EReal.top_ne_zero

/-- Hierarchical prefix subproblem `(P_j)` minimizing `P.con j` over `P.domain` subject to the
preceding constraints `P.con i x ≤ 0` for `i : Fin j.val`. -/
def prefixSubproblem (P : ConstrainedProblem X m) (j : Fin m) :
    ConstrainedProblem X j.val where
  domain := P.domain
  obj := P.con j
  con i x := P.con ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ x
@[simp] theorem prefixSubproblem_domain (P : ConstrainedProblem X m) (j : Fin m) :
    (P.prefixSubproblem j).domain = P.domain := by rfl
@[simp] theorem prefixSubproblem_obj (P : ConstrainedProblem X m) (j : Fin m) :
    (P.prefixSubproblem j).obj = P.con j := by rfl
@[simp] theorem prefixSubproblem_con (P : ConstrainedProblem X m) (j : Fin m) (i : Fin j.val)
    (x : X) :
    (P.prefixSubproblem j).con i x = P.con ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ x := by rfl
/-- Feasibility for `P.prefixSubproblem j` coincides with `P.IsPrefixFeasible j.val`. -/
theorem prefixSubproblem_isFeasible_iff (P : ConstrainedProblem X m) (j : Fin m) (x : X) :
    (P.prefixSubproblem j).IsFeasible x ↔ P.IsPrefixFeasible j.val x := by
  refine ⟨fun ⟨hx, hcon⟩ ↦ ⟨hx, fun k hk ↦ ?_⟩, fun ⟨hx, hcon⟩ ↦ ⟨hx, fun i ↦ ?_⟩⟩
  · simpa using hcon ⟨k.val, hk⟩
  · exact hcon ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ i.isLt
/-- The feasible set of `P.prefixSubproblem j` equals `P.prefixFeasibleSet j.val`. -/
theorem prefixSubproblem_feasibleSet_eq (P : ConstrainedProblem X m) (j : Fin m) :
    (P.prefixSubproblem j).feasibleSet = P.prefixFeasibleSet j.val := by
  ext x; exact P.prefixSubproblem_isFeasible_iff j x
/-- The constraint violation of `P.prefixSubproblem j` equals `P.domainPartialViolation j.val`. -/
theorem prefixSubproblem_violation (P : ConstrainedProblem X m) (j : Fin m) (x : X) :
    (P.prefixSubproblem j).violation x = P.domainPartialViolation j.val x := by
  by_cases hx : x ∈ P.domain
  · have hx' : x ∈ (P.prefixSubproblem j).domain := hx
    rw [(P.prefixSubproblem j).violation_of_mem_domain hx',
      P.domainPartialViolation_of_mem_domain j.val hx, P.partialViolation_def, ← Finset.sum_filter]
    refine Finset.sum_nbij (fun i : Fin j.val ↦ (⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ : Fin m))
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
      (fun _ _ _ _ hab ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) hab))
      (fun k hk ↦ ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  · have hx' : x ∉ (P.prefixSubproblem j).domain := hx
    rw [(P.prefixSubproblem j).violation_of_not_mem_domain hx',
      P.domainPartialViolation_of_not_mem_domain j.val hx]
/-- Strict extreme-barrier improvement on `P.prefixSubproblem j` for arbitrary `t, x`. -/
theorem prefixSubproblem_extremeBarrier_lt_extremeBarrier_iff (P : ConstrainedProblem X m)
    (j : Fin m) (t x : X) :
    (P.prefixSubproblem j).extremeBarrier t < (P.prefixSubproblem j).extremeBarrier x ↔
      P.IsPrefixFeasible j.val t ∧ P.con j t < (P.prefixSubproblem j).extremeBarrier x := by
  rw [(P.prefixSubproblem j).extremeBarrier_lt_extremeBarrier_iff,
    P.prefixSubproblem_isFeasible_iff j t, P.prefixSubproblem_obj]
/-- Against a `j`-prefix-feasible incumbent `x`, a trial point `t` strictly improves the extreme
barrier of `P.prefixSubproblem j` iff `t` is `j`-prefix-feasible and `P.con j t < P.con j x`. -/
theorem prefixSubproblem_extremeBarrier_lt_iff (P : ConstrainedProblem X m) {j : Fin m}
    {t x : X} (hx : P.IsPrefixFeasible j.val x) :
    (P.prefixSubproblem j).extremeBarrier t < (P.prefixSubproblem j).extremeBarrier x ↔
      P.IsPrefixFeasible j.val t ∧ P.con j t < P.con j x := by
  have hx' : (P.prefixSubproblem j).IsFeasible x :=
    (P.prefixSubproblem_isFeasible_iff j x).mpr hx
  rw [extremeBarrier_lt_iff hx', P.prefixSubproblem_isFeasible_iff j t, P.prefixSubproblem_obj]
/-- Nonpositivity of the extreme barrier of `P.prefixSubproblem j` characterizes
`(j.val + 1)`-prefix feasibility. -/
theorem prefixSubproblem_extremeBarrier_nonpos_iff (P : ConstrainedProblem X m) (j : Fin m)
    (x : X) : (P.prefixSubproblem j).extremeBarrier x ≤ 0 ↔ P.IsPrefixFeasible (j.val + 1) x := by
  rw [P.isPrefixFeasible_succ_iff j.isLt x, ← P.prefixSubproblem_isFeasible_iff j x]
  by_cases h : (P.prefixSubproblem j).IsFeasible x
  · rw [(P.prefixSubproblem j).extremeBarrier_of_isFeasible h, P.prefixSubproblem_obj]
    simp only [h, true_and]
  · rw [(P.prefixSubproblem j).extremeBarrier_of_not_isFeasible h]
    exact iff_of_false (not_le_of_gt (EReal.coe_lt_top 0)) (fun h' ↦ h h'.1)

end PrefixSubproblem

/-! ### 5. Constraint Permutations and Invariance -/

section Permutations

variable {X : Type*} {m : ℕ}

/-- Reorders the constraints of `P` along a permutation `σ : Equiv.Perm (Fin m)`, leaving the
domain and objective unchanged. -/
def permuteConstraints (P : ConstrainedProblem X m) (σ : Equiv.Perm (Fin m)) :
    ConstrainedProblem X m where
  domain := P.domain
  obj := P.obj
  con j x := P.con (σ j) x
@[simp] theorem permuteConstraints_domain (P : ConstrainedProblem X m) (σ : Equiv.Perm (Fin m)) :
    (P.permuteConstraints σ).domain = P.domain := by rfl
@[simp] theorem permuteConstraints_obj (P : ConstrainedProblem X m) (σ : Equiv.Perm (Fin m)) :
    (P.permuteConstraints σ).obj = P.obj := by rfl
@[simp] theorem permuteConstraints_con (P : ConstrainedProblem X m) (σ : Equiv.Perm (Fin m))
    (j : Fin m) (x : X) : (P.permuteConstraints σ).con j x = P.con (σ j) x := by rfl
@[simp] theorem permuteConstraints_refl (P : ConstrainedProblem X m) :
    P.permuteConstraints (Equiv.refl (Fin m)) = P := by ext <;> rfl
/-- Composing two constraint permutations multiplies them in `Equiv.Perm (Fin m)`. -/
theorem permuteConstraints_permuteConstraints (P : ConstrainedProblem X m)
    (σ τ : Equiv.Perm (Fin m)) :
    (P.permuteConstraints σ).permuteConstraints τ = P.permuteConstraints (σ * τ) := by ext <;> rfl
/-- Feasibility is invariant under constraint permutations. -/
theorem isFeasible_permuteConstraints_iff (P : ConstrainedProblem X m)
    (σ : Equiv.Perm (Fin m)) (x : X) :
    (P.permuteConstraints σ).IsFeasible x ↔ P.IsFeasible x := by
  simp only [isFeasible_iff, permuteConstraints_domain, permuteConstraints_con]
  exact and_congr_right fun _ ↦ ⟨fun h j ↦ by simpa using h (σ.symm j), fun h j ↦ h (σ j)⟩
/-- The feasible set is invariant under constraint permutations. -/
theorem feasibleSet_permuteConstraints (P : ConstrainedProblem X m)
    (σ : Equiv.Perm (Fin m)) : (P.permuteConstraints σ).feasibleSet = P.feasibleSet := by
  ext x; exact P.isFeasible_permuteConstraints_iff σ x
/-- The constraint violation function is invariant under constraint permutations. -/
theorem violation_permuteConstraints (P : ConstrainedProblem X m) (σ : Equiv.Perm (Fin m))
    (x : X) : (P.permuteConstraints σ).violation x = P.violation x := by
  by_cases hx : x ∈ P.domain
  · have hx' : x ∈ (P.permuteConstraints σ).domain := hx
    rw [(P.permuteConstraints σ).violation_of_mem_domain hx', P.violation_of_mem_domain hx]
    exact Equiv.sum_comp σ fun j ↦ (max (P.con j x) 0) ^ 2
  · have hx' : x ∉ (P.permuteConstraints σ).domain := hx
    rw [(P.permuteConstraints σ).violation_of_not_mem_domain hx', P.violation_of_not_mem_domain hx]
/-- The extreme barrier function is invariant under constraint permutations. -/
theorem extremeBarrier_permuteConstraints (P : ConstrainedProblem X m)
    (σ : Equiv.Perm (Fin m)) (x : X) :
    (P.permuteConstraints σ).extremeBarrier x = P.extremeBarrier x := by
  by_cases hx : P.IsFeasible x
  · have hx' : (P.permuteConstraints σ).IsFeasible x :=
      (P.isFeasible_permuteConstraints_iff σ x).mpr hx
    rw [(P.permuteConstraints σ).extremeBarrier_of_isFeasible hx',
      P.extremeBarrier_of_isFeasible hx, permuteConstraints_obj]
  · have hx' : ¬ (P.permuteConstraints σ).IsFeasible x := by
      rwa [P.isFeasible_permuteConstraints_iff σ x]
    rw [(P.permuteConstraints σ).extremeBarrier_of_not_isFeasible hx',
      P.extremeBarrier_of_not_isFeasible hx]
/-- Progressive-barrier dominance is invariant under constraint permutations. -/
theorem pbDominates_permuteConstraints_iff (P : ConstrainedProblem X m)
    (σ : Equiv.Perm (Fin m)) (x y : X) :
    (P.permuteConstraints σ).pbDominates x y ↔ P.pbDominates x y := by
  simp [pbDominates_iff, P.violation_permuteConstraints σ]

end Permutations

end ConstrainedProblem

/-! ### 6. Sequential Interruption Indices and Cost Accounting -/

section InterruptionCosts

/-- Total cost `∑ j, cost j` of evaluating all `m` constraints sequentially. -/
def fullConCost {m : ℕ} (cost : Fin m → ℝ) : ℝ := ∑ j : Fin m, cost j

/-- Definitional unfolding of `PaperLib.DirectSearch.fullConCost`. -/
theorem fullConCost_def {m : ℕ} (cost : Fin m → ℝ) :
    fullConCost cost = ∑ j : Fin m, cost j := by rfl
/-- Nonnegativity of `fullConCost` under nonnegative per-constraint costs. -/
theorem fullConCost_nonneg {m : ℕ} {cost : Fin m → ℝ} (hcost : ∀ j : Fin m, 0 ≤ cost j) :
    0 ≤ fullConCost cost := Finset.sum_nonneg fun j _ ↦ hcost j

namespace ConstrainedProblem

variable {X : Type*} {m : ℕ}

/-- Minimal constraint index `j : Fin m` at which the cumulative partial violation reaches or
exceeds threshold `v` (`v ≤ P.partialViolation (j.val + 1) t`), or `none` if all stay `< v`. -/
noncomputable def firstThresholdIdx (P : ConstrainedProblem X m) (v : EReal) (t : X) :
    Option (Fin m) := by
  classical exact if h : ∃ j : Fin m, v ≤ P.partialViolation (j.val + 1) t
    then some (Fin.find (fun j : Fin m ↦ v ≤ P.partialViolation (j.val + 1) t) h) else none
/-- Definitional unfolding of `ConstrainedProblem.firstThresholdIdx`. -/
theorem firstThresholdIdx_def (P : ConstrainedProblem X m) (v : EReal) (t : X) :
    P.firstThresholdIdx v t = (by classical
      exact if h : ∃ j : Fin m, v ≤ P.partialViolation (j.val + 1) t
        then some (Fin.find (fun j : Fin m ↦ v ≤ P.partialViolation (j.val + 1) t) h)
        else none) := by rfl
/-- `firstThresholdIdx` returns `none` iff every prefix partial violation is strictly below `v`. -/
theorem firstThresholdIdx_eq_none_iff (P : ConstrainedProblem X m) (v : EReal) (t : X) :
    P.firstThresholdIdx v t = none ↔ ∀ j : Fin m, P.partialViolation (j.val + 1) t < v := by
  classical
  rw [firstThresholdIdx_def]
  split_ifs with h
  · simp only [false_iff, not_forall, not_lt]; exact h
  · simp only [true_iff]; exact fun j ↦ lt_of_not_ge fun hj ↦ h ⟨j, hj⟩
/-- `firstThresholdIdx` returns `some k` iff `k` is the smallest index with
`v ≤ P.partialViolation (k.val + 1) t`. -/
theorem firstThresholdIdx_eq_some_iff (P : ConstrainedProblem X m) (v : EReal) (t : X)
    (k : Fin m) :
    P.firstThresholdIdx v t = some k ↔
      v ≤ P.partialViolation (k.val + 1) t ∧
        ∀ j : Fin m, j < k → P.partialViolation (j.val + 1) t < v := by
  classical
  rw [firstThresholdIdx_def]
  split_ifs with h
  · simp only [Option.some.injEq, Fin.find_eq_iff, not_le]
  · simp only [false_iff, not_and]; exact fun hk ↦ absurd ⟨k, hk⟩ h
/-- On `P.domain` with `0 < m`, `firstThresholdIdx` is `some _` iff `v ≤ P.violation t`. -/
theorem firstThresholdIdx_ne_none_iff {P : ConstrainedProblem X m} (hm : 0 < m)
    {t : X} (ht : t ∈ P.domain) (v : EReal) :
    P.firstThresholdIdx v t ≠ none ↔ v ≤ P.violation t := by
  rw [ne_eq, P.firstThresholdIdx_eq_none_iff, ← P.exists_le_partialViolation_iff hm ht]
  push Not; rfl
/-- Tail persistence: if `firstThresholdIdx` equals `some k`, every subsequent partial violation
(`k ≤ j`) remains at least `v`. -/
theorem le_partialViolation_of_firstThresholdIdx_eq_some {P : ConstrainedProblem X m}
    {v : EReal} {t : X} {k : Fin m} (hk : P.firstThresholdIdx v t = some k)
    {j : Fin m} (hkj : k ≤ j) : v ≤ P.partialViolation (j.val + 1) t :=
  ((P.firstThresholdIdx_eq_some_iff v t k).mp hk).1.trans
    (P.partialViolation_mono (Nat.succ_le_succ hkj) t)

/-- Minimal constraint index `j : Fin m` at which `0 < P.con j t`, or `none` if all constraints
satisfy `P.con j t ≤ 0`. -/
noncomputable def firstInfeasibleIdx (P : ConstrainedProblem X m) (t : X) :
    Option (Fin m) := by
  classical exact if h : ∃ j : Fin m, 0 < P.con j t
    then some (Fin.find (fun j : Fin m ↦ 0 < P.con j t) h) else none
/-- Definitional unfolding of `ConstrainedProblem.firstInfeasibleIdx`. -/
theorem firstInfeasibleIdx_def (P : ConstrainedProblem X m) (t : X) :
    P.firstInfeasibleIdx t = (by classical
      exact if h : ∃ j : Fin m, 0 < P.con j t
        then some (Fin.find (fun j : Fin m ↦ 0 < P.con j t) h) else none) := by rfl
/-- `firstInfeasibleIdx` returns `none` iff every constraint is nonpositive at `t`. -/
theorem firstInfeasibleIdx_eq_none_iff (P : ConstrainedProblem X m) (t : X) :
    P.firstInfeasibleIdx t = none ↔ ∀ j : Fin m, P.con j t ≤ 0 := by
  classical
  rw [firstInfeasibleIdx_def]
  split_ifs with h
  · simp only [false_iff, not_forall, not_le]; exact h
  · simp only [true_iff]; exact fun j ↦ le_of_not_gt fun hj ↦ h ⟨j, hj⟩
/-- `firstInfeasibleIdx` returns `some k` iff `k` is the smallest index with `0 < P.con k t`. -/
theorem firstInfeasibleIdx_eq_some_iff (P : ConstrainedProblem X m) (t : X) (k : Fin m) :
    P.firstInfeasibleIdx t = some k ↔
      0 < P.con k t ∧ ∀ j : Fin m, j < k → P.con j t ≤ 0 := by
  classical
  rw [firstInfeasibleIdx_def]
  split_ifs with h
  · simp only [Option.some.injEq, Fin.find_eq_iff, not_lt]
  · simp only [false_iff, not_and]; exact fun hk ↦ absurd ⟨k, hk⟩ h
/-- For `t ∈ P.domain`, `firstInfeasibleIdx` returns `none` iff `t` is feasible. -/
theorem firstInfeasibleIdx_eq_none_iff_isFeasible {P : ConstrainedProblem X m} {t : X}
    (ht : t ∈ P.domain) : P.firstInfeasibleIdx t = none ↔ P.IsFeasible t := by
  rw [P.firstInfeasibleIdx_eq_none_iff, P.isFeasible_iff]
  exact ⟨fun h ↦ ⟨ht, h⟩, fun h ↦ h.2⟩

/-- Phase 1 evaluation cost under interruptible threshold `v`: `0` outside `P.domain`, otherwise
the cumulative cost up to `firstThresholdIdx` inclusive, or `fullConCost cost` if `none`. -/
noncomputable def phaseOneIntCost (P : ConstrainedProblem X m) (cost : Fin m → ℝ)
    (v : EReal) (t : X) : ℝ := by
  classical exact if t ∈ P.domain then match P.firstThresholdIdx v t with
    | some k => ∑ j : Fin m, if j ≤ k then cost j else 0
    | none => fullConCost cost else 0
/-- Definitional unfolding of `ConstrainedProblem.phaseOneIntCost`. -/
theorem phaseOneIntCost_def (P : ConstrainedProblem X m) (cost : Fin m → ℝ) (v : EReal)
    (t : X) : P.phaseOneIntCost cost v t = (by classical
      exact if t ∈ P.domain then match P.firstThresholdIdx v t with
        | some k => ∑ j : Fin m, if j ≤ k then cost j else 0
        | none => fullConCost cost else 0) := by rfl
/-- Outside `P.domain`, Phase 1 evaluation cost is `0`. -/
theorem phaseOneIntCost_of_not_mem_domain (P : ConstrainedProblem X m) (cost : Fin m → ℝ)
    (v : EReal) {t : X} (ht : t ∉ P.domain) : P.phaseOneIntCost cost v t = 0 := by
  classical simp [phaseOneIntCost_def, ht]
/-- On `P.domain` when interrupted at `k`, Phase 1 cost sums `cost j` for `j ≤ k`. -/
theorem phaseOneIntCost_of_mem_of_some {P : ConstrainedProblem X m} (cost : Fin m → ℝ)
    {v : EReal} {t : X} (ht : t ∈ P.domain) {k : Fin m}
    (hk : P.firstThresholdIdx v t = some k) :
    P.phaseOneIntCost cost v t = ∑ j : Fin m, if j ≤ k then cost j else 0 := by
  classical simp [phaseOneIntCost_def, ht, hk]
/-- On `P.domain` when uninterrupted, Phase 1 cost equals `fullConCost cost`. -/
theorem phaseOneIntCost_of_mem_of_none {P : ConstrainedProblem X m} (cost : Fin m → ℝ)
    {v : EReal} {t : X} (ht : t ∈ P.domain) (hn : P.firstThresholdIdx v t = none) :
    P.phaseOneIntCost cost v t = fullConCost cost := by
  classical simp [phaseOneIntCost_def, ht, hn]

/-- Phase 2 evaluation cost: `0` outside `P.domain`; if interrupted at
`firstInfeasibleIdx = some k`, the sum of `cost j` for `j ≤ k`; else `fullConCost cost + objCost`.
-/
noncomputable def phaseTwoIntCost (P : ConstrainedProblem X m) (cost : Fin m → ℝ)
    (objCost : ℝ) (t : X) : ℝ := by
  classical exact if t ∈ P.domain then match P.firstInfeasibleIdx t with
    | some k => ∑ j : Fin m, if j ≤ k then cost j else 0
    | none => fullConCost cost + objCost else 0
/-- Definitional unfolding of `ConstrainedProblem.phaseTwoIntCost`. -/
theorem phaseTwoIntCost_def (P : ConstrainedProblem X m) (cost : Fin m → ℝ) (objCost : ℝ)
    (t : X) : P.phaseTwoIntCost cost objCost t = (by classical
      exact if t ∈ P.domain then match P.firstInfeasibleIdx t with
        | some k => ∑ j : Fin m, if j ≤ k then cost j else 0
        | none => fullConCost cost + objCost else 0) := by rfl
/-- Outside `P.domain`, Phase 2 evaluation cost is `0`. -/
theorem phaseTwoIntCost_of_not_mem_domain (P : ConstrainedProblem X m) (cost : Fin m → ℝ)
    (objCost : ℝ) {t : X} (ht : t ∉ P.domain) : P.phaseTwoIntCost cost objCost t = 0 := by
  classical simp [phaseTwoIntCost_def, ht]
/-- On `P.domain` when interrupted at `k`, Phase 2 cost sums `cost j` for `j ≤ k`. -/
theorem phaseTwoIntCost_of_mem_of_some {P : ConstrainedProblem X m} (cost : Fin m → ℝ)
    (objCost : ℝ) {t : X} (ht : t ∈ P.domain) {k : Fin m}
    (hk : P.firstInfeasibleIdx t = some k) :
    P.phaseTwoIntCost cost objCost t = ∑ j : Fin m, if j ≤ k then cost j else 0 := by
  classical simp [phaseTwoIntCost_def, ht, hk]
/-- At any feasible point, Phase 2 evaluates all constraints and the objective. -/
theorem phaseTwoIntCost_of_isFeasible {P : ConstrainedProblem X m} (cost : Fin m → ℝ)
    (objCost : ℝ) {t : X} (ht : P.IsFeasible t) :
    P.phaseTwoIntCost cost objCost t = fullConCost cost + objCost := by
  have hn : P.firstInfeasibleIdx t = none :=
    (P.firstInfeasibleIdx_eq_none_iff_isFeasible ht.mem_domain).mpr ht
  classical simp [phaseTwoIntCost_def, ht.mem_domain, hn]

/-- Non-interruptible Phase 2 extreme-barrier cost `C_{P2}^{EB}`: `0` outside `P.domain`,
otherwise `fullConCost cost` plus `objCost` whenever `P.IsFeasible t`. -/
noncomputable def phaseTwoEbCost (P : ConstrainedProblem X m) (cost : Fin m → ℝ) (objCost : ℝ)
    (t : X) : ℝ := by
  classical exact if t ∈ P.domain then
    fullConCost cost + if P.IsFeasible t then objCost else 0 else 0
/-- Outside `P.domain`, `phaseTwoEbCost` is `0`. -/
theorem phaseTwoEbCost_of_not_mem_domain (P : ConstrainedProblem X m) (cost : Fin m → ℝ)
    (objCost : ℝ) {t : X} (ht : t ∉ P.domain) : P.phaseTwoEbCost cost objCost t = 0 := by
  classical simp [phaseTwoEbCost, ht]
/-- At a feasible point, `phaseTwoEbCost` equals `fullConCost cost + objCost`. -/
theorem phaseTwoEbCost_of_isFeasible {P : ConstrainedProblem X m} (cost : Fin m → ℝ)
    (objCost : ℝ) {t : X} (ht : P.IsFeasible t) :
    P.phaseTwoEbCost cost objCost t = fullConCost cost + objCost := by
  classical simp [phaseTwoEbCost, ht.mem_domain, ht]
/-- At an infeasible point in `P.domain`, `phaseTwoEbCost` equals `fullConCost cost`. -/
theorem phaseTwoEbCost_of_mem_of_not_isFeasible {P : ConstrainedProblem X m} (cost : Fin m → ℝ)
    (objCost : ℝ) {t : X} (hd : t ∈ P.domain) (hn : ¬ P.IsFeasible t) :
    P.phaseTwoEbCost cost objCost t = fullConCost cost := by
  classical simp [phaseTwoEbCost, hd, hn]

/-- Hierarchical subproblem sequential evaluation cost `C_{(P_j)}^{int}` for `P.prefixSubproblem j`,
assigning cost `cost i` to preceding constraints `i < j` and `cost j` to its objective `P.con j`.
-/
noncomputable def prefixSubproblemIntCost (P : ConstrainedProblem X m) (cost : Fin m → ℝ)
    (j : Fin m) (t : X) : ℝ :=
  (P.prefixSubproblem j).phaseTwoIntCost (fun i ↦ cost ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩)
    (cost j) t

private lemma sum_ite_le_nonneg {m : ℕ} {cost : Fin m → ℝ} (hcost : ∀ j : Fin m, 0 ≤ cost j)
    (k : Fin m) : 0 ≤ ∑ j : Fin m, if j ≤ k then cost j else 0 := by
  refine Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs
  · exact hcost j
  · exact le_rfl
private lemma sum_ite_le_le_fullConCost {m : ℕ} {cost : Fin m → ℝ}
    (hcost : ∀ j : Fin m, 0 ≤ cost j) (k : Fin m) :
    (∑ j : Fin m, if j ≤ k then cost j else 0) ≤ fullConCost cost := by
  rw [fullConCost_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact hcost j
private lemma sum_ite_le_lt_fullConCost {m : ℕ} {cost : Fin m → ℝ}
    (hcost : ∀ j : Fin m, 0 ≤ cost j) {k j : Fin m} (hkj : k < j) (hjpos : 0 < cost j) :
    (∑ i : Fin m, if i ≤ k then cost i else 0) < fullConCost cost := by
  rw [fullConCost_def]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨j, Finset.mem_univ j, ?_⟩
  · split_ifs
    · exact le_rfl
    · exact hcost i
  · rw [ite_eq_right (not_le_of_gt hkj)]; exact hjpos
private lemma fullConCost_sub_sum_ite_le {m : ℕ} (cost : Fin m → ℝ) (k : Fin m) :
    fullConCost cost - (∑ j : Fin m, if j ≤ k then cost j else 0) =
      ∑ j : Fin m, if k < j then cost j else 0 := by
  rw [fullConCost_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h1 : j ≤ k
  · have h2 : ¬ k < j := not_lt_of_ge h1
    simp [h1, h2]
  · have h2 : k < j := lt_of_not_ge h1
    simp [h1, h2]

/-- Nonnegativity of `phaseOneIntCost` under nonnegative per-constraint costs. -/
theorem phaseOneIntCost_nonneg {P : ConstrainedProblem X m} {cost : Fin m → ℝ}
    (hcost : ∀ j : Fin m, 0 ≤ cost j) (v : EReal) (t : X) :
    0 ≤ P.phaseOneIntCost cost v t := by
  by_cases ht : t ∈ P.domain
  · cases hidx : P.firstThresholdIdx v t with
    | none => rw [P.phaseOneIntCost_of_mem_of_none cost ht hidx]; exact fullConCost_nonneg hcost
    | some k => rw [P.phaseOneIntCost_of_mem_of_some cost ht hidx]; exact sum_ite_le_nonneg hcost k
  · rw [P.phaseOneIntCost_of_not_mem_domain cost v ht]
/-- Nonnegativity of `phaseTwoIntCost` under nonnegative constraint and objective costs. -/
theorem phaseTwoIntCost_nonneg {P : ConstrainedProblem X m} {cost : Fin m → ℝ}
    (hcost : ∀ j : Fin m, 0 ≤ cost j) {objCost : ℝ} (hobj : 0 ≤ objCost) (t : X) :
    0 ≤ P.phaseTwoIntCost cost objCost t := by
  by_cases ht : t ∈ P.domain
  · cases hidx : P.firstInfeasibleIdx t with
    | none =>
      have hfeas : P.IsFeasible t := (P.firstInfeasibleIdx_eq_none_iff_isFeasible ht).mp hidx
      rw [P.phaseTwoIntCost_of_isFeasible cost objCost hfeas]
      exact add_nonneg (fullConCost_nonneg hcost) hobj
    | some k => rw [P.phaseTwoIntCost_of_mem_of_some cost objCost ht hidx]
                exact sum_ite_le_nonneg hcost k
  · rw [P.phaseTwoIntCost_of_not_mem_domain cost objCost ht]
/-- Phase 1 interruptible evaluation never exceeds the full constraint-evaluation cost. -/
theorem phaseOneIntCost_le_full {P : ConstrainedProblem X m} {cost : Fin m → ℝ}
    (hcost : ∀ j : Fin m, 0 ≤ cost j) (v : EReal) (t : X) :
    P.phaseOneIntCost cost v t ≤ fullConCost cost := by
  by_cases ht : t ∈ P.domain
  · cases hidx : P.firstThresholdIdx v t with
    | none => rw [P.phaseOneIntCost_of_mem_of_none cost ht hidx]
    | some k => rw [P.phaseOneIntCost_of_mem_of_some cost ht hidx]
                exact sum_ite_le_le_fullConCost hcost k
  · rw [P.phaseOneIntCost_of_not_mem_domain cost v ht]; exact fullConCost_nonneg hcost
/-- Exact Phase 1 savings identity on `P.domain` when interrupted at `k`. -/
theorem fullConCost_sub_phaseOneIntCost_of_mem_of_some {P : ConstrainedProblem X m}
    (cost : Fin m → ℝ) {v : EReal} {t : X} (ht : t ∈ P.domain) {k : Fin m}
    (hk : P.firstThresholdIdx v t = some k) :
    fullConCost cost - P.phaseOneIntCost cost v t = ∑ j : Fin m, if k < j then cost j else 0 := by
  rw [P.phaseOneIntCost_of_mem_of_some cost ht hk, fullConCost_sub_sum_ite_le]
/-- Necessary and sufficient condition for strict Phase 1 cost savings on `P.domain` under
nonnegative per-constraint costs. -/
theorem phaseOneIntCost_lt_full_iff {P : ConstrainedProblem X m} {cost : Fin m → ℝ}
    (hcost : ∀ j : Fin m, 0 ≤ cost j) {v : EReal} {t : X} (ht : t ∈ P.domain) :
    P.phaseOneIntCost cost v t < fullConCost cost ↔
      ∃ ℓ : Fin m, ℓ.val + 1 < m ∧ v ≤ P.partialViolation (ℓ.val + 1) t ∧
        0 < ∑ j : Fin m, if ℓ < j then cost j else 0 := by
  constructor
  · intro hlt
    cases hidx : P.firstThresholdIdx v t with
    | none =>
      rw [P.phaseOneIntCost_of_mem_of_none cost ht hidx] at hlt
      exact absurd hlt (lt_irrefl _)
    | some k =>
      have htail : 0 < ∑ j : Fin m, if k < j then cost j else 0 := by
        linarith [P.fullConCost_sub_phaseOneIntCost_of_mem_of_some cost ht hidx]
      have hkm : k.val + 1 < m := by
        by_contra hnot
        have hzero : (∑ j : Fin m, if k < j then cost j else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [ite_eq_right_iff]; intro hkj; omega
        linarith
      exact ⟨k, hkm, ((P.firstThresholdIdx_eq_some_iff v t k).mp hidx).1, htail⟩
  · rintro ⟨ℓ, _, hℓv, htail⟩
    have hne : P.firstThresholdIdx v t ≠ none := by
      rw [ne_eq, P.firstThresholdIdx_eq_none_iff]; push Not; exact ⟨ℓ, hℓv⟩
    cases hidx : P.firstThresholdIdx v t with
    | none => exact absurd hidx hne
    | some k =>
      have hkℓ : k ≤ ℓ := by
        by_contra hnot
        exact (not_le_of_gt (((P.firstThresholdIdx_eq_some_iff v t k).mp hidx).2 ℓ
          (lt_of_not_ge hnot))) hℓv
      have hsum_le : (∑ j : Fin m, if ℓ < j then cost j else 0) ≤
          ∑ j : Fin m, if k < j then cost j else 0 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (lt_of_le_of_lt hkℓ h1) h2
        · exact hcost j
        · exact le_rfl
      linarith [P.fullConCost_sub_phaseOneIntCost_of_mem_of_some cost ht hidx]
/-- Phase 2 interruptible evaluation never exceeds the non-interruptible extreme-barrier cost. -/
theorem phaseTwoIntCost_le_eb {P : ConstrainedProblem X m} {cost : Fin m → ℝ}
    (hcost : ∀ j : Fin m, 0 ≤ cost j) (objCost : ℝ) (t : X) :
    P.phaseTwoIntCost cost objCost t ≤ P.phaseTwoEbCost cost objCost t := by
  by_cases ht : t ∈ P.domain
  · cases hidx : P.firstInfeasibleIdx t with
    | none =>
      have hfeas : P.IsFeasible t := (P.firstInfeasibleIdx_eq_none_iff_isFeasible ht).mp hidx
      rw [P.phaseTwoIntCost_of_isFeasible cost objCost hfeas,
        P.phaseTwoEbCost_of_isFeasible cost objCost hfeas]
    | some k =>
      have hnf : ¬ P.IsFeasible t := by
        rw [← P.firstInfeasibleIdx_eq_none_iff_isFeasible ht, hidx]; exact Option.some_ne_none k
      rw [P.phaseTwoIntCost_of_mem_of_some cost objCost ht hidx,
        P.phaseTwoEbCost_of_mem_of_not_isFeasible cost objCost ht hnf]
      exact sum_ite_le_le_fullConCost hcost k
  · rw [P.phaseTwoIntCost_of_not_mem_domain cost objCost ht,
      P.phaseTwoEbCost_of_not_mem_domain cost objCost ht]
/-- Non-interruptible extreme-barrier cost never exceeds the full Phase 2 evaluation cost. -/
theorem phaseTwoEbCost_le_full {P : ConstrainedProblem X m} {cost : Fin m → ℝ}
    (hcost : ∀ j : Fin m, 0 ≤ cost j) {objCost : ℝ} (hobj : 0 ≤ objCost) (t : X) :
    P.phaseTwoEbCost cost objCost t ≤ fullConCost cost + objCost := by
  by_cases ht : t ∈ P.domain
  · by_cases hfeas : P.IsFeasible t
    · rw [P.phaseTwoEbCost_of_isFeasible cost objCost hfeas]
    · rw [P.phaseTwoEbCost_of_mem_of_not_isFeasible cost objCost ht hfeas]
      exact le_add_of_nonneg_right hobj
  · rw [P.phaseTwoEbCost_of_not_mem_domain cost objCost ht]
    exact add_nonneg (fullConCost_nonneg hcost) hobj
/-- Phase 2 interruptible evaluation never exceeds the full constraint-plus-objective cost. -/
theorem phaseTwoIntCost_le_full {P : ConstrainedProblem X m} {cost : Fin m → ℝ}
    (hcost : ∀ j : Fin m, 0 ≤ cost j) {objCost : ℝ} (hobj : 0 ≤ objCost) (t : X) :
    P.phaseTwoIntCost cost objCost t ≤ fullConCost cost + objCost :=
  (P.phaseTwoIntCost_le_eb hcost objCost t).trans (P.phaseTwoEbCost_le_full hcost hobj t)
/-- Exact Phase 2 savings against `phaseTwoEbCost` on `P.domain` when interrupted at `k`. -/
theorem phaseTwoEbCost_sub_phaseTwoIntCost_of_mem_of_some {P : ConstrainedProblem X m}
    (cost : Fin m → ℝ) (objCost : ℝ) {t : X} (ht : t ∈ P.domain) {k : Fin m}
    (hk : P.firstInfeasibleIdx t = some k) :
    P.phaseTwoEbCost cost objCost t - P.phaseTwoIntCost cost objCost t =
      ∑ j : Fin m, if k < j then cost j else 0 := by
  have hnf : ¬ P.IsFeasible t := by
    rw [← P.firstInfeasibleIdx_eq_none_iff_isFeasible ht, hk]; exact Option.some_ne_none k
  rw [P.phaseTwoEbCost_of_mem_of_not_isFeasible cost objCost ht hnf,
    P.phaseTwoIntCost_of_mem_of_some cost objCost ht hk, fullConCost_sub_sum_ite_le]
/-- Exact Phase 2 savings against `fullConCost + objCost` on `P.domain` when interrupted at `k`. -/
theorem full_sub_phaseTwoIntCost_of_mem_of_some {P : ConstrainedProblem X m}
    (cost : Fin m → ℝ) (objCost : ℝ) {t : X} (ht : t ∈ P.domain) {k : Fin m}
    (hk : P.firstInfeasibleIdx t = some k) :
    fullConCost cost + objCost - P.phaseTwoIntCost cost objCost t =
      (∑ j : Fin m, if k < j then cost j else 0) + objCost := by
  rw [P.phaseTwoIntCost_of_mem_of_some cost objCost ht hk]
  linarith [fullConCost_sub_sum_ite_le cost k]
/-- Strict Phase 1 savings when evaluation interrupts at `k` and at least one skipped constraint
`j > k` has strictly positive cost. -/
theorem phaseOneIntCost_lt_full_of_interrupted {P : ConstrainedProblem X m} {cost : Fin m → ℝ}
    (hcost : ∀ j : Fin m, 0 ≤ cost j) {v : EReal} {t : X} {k : Fin m}
    (hidx : P.firstThresholdIdx v t = some k) (hskip : ∃ j : Fin m, k < j ∧ 0 < cost j) :
    P.phaseOneIntCost cost v t < fullConCost cost := by
  rcases hskip with ⟨j, hkj, hjpos⟩
  by_cases ht : t ∈ P.domain
  · rw [P.phaseOneIntCost_of_mem_of_some cost ht hidx]
    exact sum_ite_le_lt_fullConCost hcost hkj hjpos
  · rw [P.phaseOneIntCost_of_not_mem_domain cost v ht, fullConCost_def]
    exact lt_of_lt_of_le hjpos (Finset.single_le_sum (fun i _ ↦ hcost i) (Finset.mem_univ j))
/-- Under strictly positive constraint costs, interrupting Phase 1 before the final constraint
(`k.val + 1 < m`) yields strictly smaller cost than `fullConCost cost`. -/
theorem phaseOneIntCost_lt_full_of_pos {P : ConstrainedProblem X m} {cost : Fin m → ℝ}
    (hcost : ∀ j : Fin m, 0 < cost j) {v : EReal} {t : X} {k : Fin m}
    (hidx : P.firstThresholdIdx v t = some k) (hk : k.val + 1 < m) :
    P.phaseOneIntCost cost v t < fullConCost cost :=
  P.phaseOneIntCost_lt_full_of_interrupted (fun j ↦ (hcost j).le) hidx
    ⟨⟨k.val + 1, hk⟩, Nat.lt_succ_self k.val, hcost ⟨k.val + 1, hk⟩⟩
/-- Strict Phase 2 savings at any infeasible point when `0 < objCost` and constraint costs are
nonnegative (since the objective evaluation is always avoided). -/
theorem phaseTwoIntCost_lt_full_of_not_feasible {P : ConstrainedProblem X m} {cost : Fin m → ℝ}
    (hcost : ∀ j : Fin m, 0 ≤ cost j) {objCost : ℝ} (hobj : 0 < objCost) {t : X}
    (ht : ¬ P.IsFeasible t) :
    P.phaseTwoIntCost cost objCost t < fullConCost cost + objCost := by
  by_cases hdom : t ∈ P.domain
  · have hnone : P.firstInfeasibleIdx t ≠ none := by
      rwa [ne_eq, P.firstInfeasibleIdx_eq_none_iff_isFeasible hdom]
    cases hidx : P.firstInfeasibleIdx t with
    | none => exact absurd hidx hnone
    | some k =>
      rw [P.phaseTwoIntCost_of_mem_of_some cost objCost hdom hidx]
      exact (sum_ite_le_le_fullConCost hcost k).trans_lt (lt_add_of_pos_right _ hobj)
  · rw [P.phaseTwoIntCost_of_not_mem_domain cost objCost hdom]
    exact add_pos_of_nonneg_of_pos (fullConCost_nonneg hcost) hobj
/-- Strict Phase 2 savings when evaluation interrupts at `k` with nonnegative `objCost` (including
`objCost = 0`) and strictly positive remaining tail constraint cost. -/
theorem phaseTwoIntCost_lt_full_of_not_feasible_of_pos_tail {P : ConstrainedProblem X m}
    {cost : Fin m → ℝ} (hcost : ∀ j : Fin m, 0 ≤ cost j) {objCost : ℝ} (hobj : 0 ≤ objCost)
    {t : X} {k : Fin m} (hk : P.firstInfeasibleIdx t = some k)
    (htail : 0 < ∑ j : Fin m, if k < j then cost j else 0) :
    P.phaseTwoIntCost cost objCost t < fullConCost cost + objCost := by
  by_cases ht : t ∈ P.domain
  · linarith [P.full_sub_phaseTwoIntCost_of_mem_of_some cost objCost ht hk]
  · rw [P.phaseTwoIntCost_of_not_mem_domain cost objCost ht]
    have hle : (∑ j : Fin m, if k < j then cost j else 0) ≤ fullConCost cost := by
      rw [fullConCost_def]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs
      · exact le_rfl
      · exact hcost j
    linarith
/-- Strict Phase 2 savings over `phaseTwoEbCost` on `P.domain` when evaluation interrupts at `k`
with strictly positive remaining tail constraint cost. -/
theorem phaseTwoIntCost_lt_eb_of_interrupted {P : ConstrainedProblem X m} (cost : Fin m → ℝ)
    (objCost : ℝ) {t : X} (ht : t ∈ P.domain) {k : Fin m} (hk : P.firstInfeasibleIdx t = some k)
    (htail : 0 < ∑ j : Fin m, if k < j then cost j else 0) :
    P.phaseTwoIntCost cost objCost t < P.phaseTwoEbCost cost objCost t := by
  linarith [P.phaseTwoEbCost_sub_phaseTwoIntCost_of_mem_of_some cost objCost ht hk]
/-- Hierarchical subproblem cost at index `j` never exceeds the prefix sum of constraint costs
up to `j` inclusive. -/
theorem prefixSubproblemIntCost_le_prefix_sum {P : ConstrainedProblem X m} {cost : Fin m → ℝ}
    (hcost : ∀ i : Fin m, 0 ≤ cost i) (j : Fin m) (t : X) :
    P.prefixSubproblemIntCost cost j t ≤ ∑ i : Fin m, if i ≤ j then cost i else 0 := by
  have hle := (P.prefixSubproblem j).phaseTwoIntCost_le_full
    (fun i ↦ hcost ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩) (hcost j) t
  have hsum : fullConCost (fun i : Fin j.val ↦ cost ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩) +
      cost j = ∑ i : Fin m, if i ≤ j then cost i else 0 := by
    have hlt : fullConCost (fun i : Fin j.val ↦ cost ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩) =
        ∑ i : Fin m, if i < j then cost i else 0 := by
      rw [fullConCost_def, ← Finset.sum_filter]
      refine Finset.sum_nbij (fun i : Fin j.val ↦ (⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ : Fin m))
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
        (fun _ _ _ _ hab ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) hab))
        (fun k hk ↦ ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hlt]
    have hsplit : ∀ i : Fin m, (if i ≤ j then cost i else 0) =
        (if i < j then cost i else 0) + (if i = j then cost j else 0) := by
      intro i
      by_cases hij : i = j
      · subst hij; simp
      · have : (i ≤ j) ↔ (i < j) := ⟨fun h ↦ lt_of_le_of_ne h hij, le_of_lt⟩
        simp [hij, this]
    simp_rw [hsplit, Finset.sum_add_distrib]; simp
  rw [prefixSubproblemIntCost, ← hsum]; exact hle
/-- Hierarchical subproblem cost at index `j` never exceeds `fullConCost cost`. -/
theorem prefixSubproblemIntCost_le_full {P : ConstrainedProblem X m} {cost : Fin m → ℝ}
    (hcost : ∀ i : Fin m, 0 ≤ cost i) (j : Fin m) (t : X) :
    P.prefixSubproblemIntCost cost j t ≤ fullConCost cost :=
  (P.prefixSubproblemIntCost_le_prefix_sum hcost j t).trans (sum_ite_le_le_fullConCost hcost j)
/-- Hierarchical subproblem cost at index `j` never exceeds the full Phase 2 cost. -/
theorem prefixSubproblemIntCost_le_phaseTwo_full {P : ConstrainedProblem X m} {cost : Fin m → ℝ}
    (hcost : ∀ i : Fin m, 0 ≤ cost i) {objCost : ℝ} (hobj : 0 ≤ objCost) (j : Fin m) (t : X) :
    P.prefixSubproblemIntCost cost j t ≤ fullConCost cost + objCost :=
  (P.prefixSubproblemIntCost_le_full hcost j t).trans (le_add_of_nonneg_right hobj)
/-- Strict hierarchical cost savings: `prefixSubproblemIntCost < fullConCost + objCost` whenever
`0 < objCost` or the remaining tail constraint cost after `j` is strictly positive. -/
theorem prefixSubproblemIntCost_lt_phaseTwo_full {P : ConstrainedProblem X m} {cost : Fin m → ℝ}
    (hcost : ∀ i : Fin m, 0 ≤ cost i) {objCost : ℝ} (hobj : 0 ≤ objCost) (j : Fin m) (t : X)
    (hstrict : 0 < objCost ∨ 0 < ∑ i : Fin m, if j < i then cost i else 0) :
    P.prefixSubproblemIntCost cost j t < fullConCost cost + objCost := by
  have h1 := P.prefixSubproblemIntCost_le_prefix_sum hcost j t
  have hdiff := fullConCost_sub_sum_ite_le cost j
  have htail_nonneg : 0 ≤ ∑ i : Fin m, if j < i then cost i else 0 :=
    Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact hcost i; exact le_rfl]
  rcases hstrict with hpos | htail <;> linarith

end ConstrainedProblem

end InterruptionCosts

/-! ### 7. Private `EuclideanSpace ℝ (Fin 2)` Sanity Witnesses -/

section Witnesses

private noncomputable def sampleFin2Problem :
    ConstrainedProblem (EuclideanSpace ℝ (Fin 2)) 2 where
  domain := {x | 0 ≤ x 0 ∧ x 0 ≤ 4 ∧ 0 ≤ x 1 ∧ x 1 ≤ 4}
  obj x := ((x 0 + 2 * x 1 : ℝ) : EReal)
  con := ![fun x ↦ ((1 - x 0 : ℝ) : EReal), fun x ↦ ((2 - x 0 - x 1 : ℝ) : EReal)]

private lemma mem_sampleFin2Problem_domain_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ sampleFin2Problem.domain ↔ 0 ≤ x 0 ∧ x 0 ≤ 4 ∧ 0 ≤ x 1 ∧ x 1 ≤ 4 := Iff.rfl
private lemma sampleFin2Problem_obj_apply (x : EuclideanSpace ℝ (Fin 2)) :
    sampleFin2Problem.obj x = ((x 0 + 2 * x 1 : ℝ) : EReal) := by rfl
private lemma sampleFin2Problem_con_zero (x : EuclideanSpace ℝ (Fin 2)) :
    sampleFin2Problem.con 0 x = ((1 - x 0 : ℝ) : EReal) := by rfl
private lemma sampleFin2Problem_con_one (x : EuclideanSpace ℝ (Fin 2)) :
    sampleFin2Problem.con 1 x = ((2 - x 0 - x 1 : ℝ) : EReal) := by rfl

private lemma sampleFin2Problem_xOpt_feasible : sampleFin2Problem.IsFeasible !₂[2, 0] := by
  refine ⟨by rw [mem_sampleFin2Problem_domain_iff]; norm_num, fun j ↦ ?_⟩
  fin_cases j
  · simp [sampleFin2Problem_con_zero]; norm_cast
  · simp [sampleFin2Problem_con_one]

private lemma sampleFin2Problem_xFeas_feasible : sampleFin2Problem.IsFeasible !₂[1, 1] := by
  refine ⟨by rw [mem_sampleFin2Problem_domain_iff]; norm_num, fun j ↦ ?_⟩
  fin_cases j
  · simp [sampleFin2Problem_con_zero]
  · simp only [Fin.mk_one, sampleFin2Problem_con_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      EReal.coe_nonpos]
    norm_num

private lemma sampleFin2Problem_violation_eval {a b : ℝ} (hdom : (!₂[a, b] :
    EuclideanSpace ℝ (Fin 2)) ∈ sampleFin2Problem.domain) :
    sampleFin2Problem.violation !₂[a, b] =
      (((max (1 - a) 0 ^ 2 + max (2 - a - b) 0 ^ 2 : ℝ) : EReal)) := by
  rw [sampleFin2Problem.violation_of_mem_domain hdom, Fin.sum_univ_two]
  simp only [sampleFin2Problem_con_zero, sampleFin2Problem_con_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, max_coe_zero_sq, EReal.coe_add]

private lemma sampleFin2Problem_p_not_feasible : ¬ sampleFin2Problem.IsFeasible !₂[1, 0] := by
  intro h
  have h1 := h.con_nonpos 1
  simp only [sampleFin2Problem_con_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    EReal.coe_nonpos] at h1
  norm_num at h1

private theorem sampleFin2Problem_prefix_domain_witness :
    let xOpt : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
    let xFeas : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let p : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let q : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let r : EuclideanSpace ℝ (Fin 2) := !₂[0, 2]
    let u : EuclideanSpace ℝ (Fin 2) := !₂[-1, 5]
    u ∉ sampleFin2Problem.prefixFeasibleSet 0 ∧
      sampleFin2Problem.partialViolation 2 u = 4 ∧ sampleFin2Problem.violation u = ⊤ ∧
      q ∈ sampleFin2Problem.prefixFeasibleSet 0 ∧ ¬ sampleFin2Problem.IsPrefixFeasible 1 q ∧
      sampleFin2Problem.violation q = 5 ∧
      r ∈ sampleFin2Problem.prefixFeasibleSet 0 ∧ ¬ sampleFin2Problem.IsPrefixFeasible 1 r ∧
      sampleFin2Problem.violation r = 1 ∧
      sampleFin2Problem.IsPrefixFeasible 1 p ∧ ¬ sampleFin2Problem.IsPrefixFeasible 2 p ∧
      sampleFin2Problem.partialViolation 1 p = 0 ∧ sampleFin2Problem.partialViolation 2 p = 1 ∧
      sampleFin2Problem.violation p = 1 ∧
      sampleFin2Problem.IsFeasible xOpt ∧ sampleFin2Problem.IsFeasible xFeas ∧
      sampleFin2Problem.violation xOpt = 0 ∧ sampleFin2Problem.violation xFeas = 0 := by
  intro xOpt xFeas p q r u
  have hu : u ∉ sampleFin2Problem.domain := by
    simp only [mem_sampleFin2Problem_domain_iff, u, Matrix.cons_val_zero]; norm_num
  have hq : q ∈ sampleFin2Problem.domain := by
    simp only [mem_sampleFin2Problem_domain_iff, q]; norm_num
  have hr : r ∈ sampleFin2Problem.domain := by
    simp only [mem_sampleFin2Problem_domain_iff, r]; norm_num
  have hp : p ∈ sampleFin2Problem.domain := by
    simp only [mem_sampleFin2Problem_domain_iff, p]; norm_num
  have hp1 : sampleFin2Problem.IsPrefixFeasible 1 p := by
    refine ⟨hp, fun j hj ↦ ?_⟩
    fin_cases j
    · simp [sampleFin2Problem_con_zero, p]
    · simp at hj
  have hvq : sampleFin2Problem.violation q = 5 := by
    rw [sampleFin2Problem_violation_eval hq]; norm_cast
  have hvr : sampleFin2Problem.violation r = 1 := by
    rw [sampleFin2Problem_violation_eval hr]; norm_cast
  have hvp : sampleFin2Problem.violation p = 1 := by
    rw [sampleFin2Problem_violation_eval hp]; norm_cast
  refine ⟨by rwa [ConstrainedProblem.mem_prefixFeasibleSet_iff,
      sampleFin2Problem.isPrefixFeasible_zero_iff], ?_,
    sampleFin2Problem.violation_of_not_mem_domain hu,
    (sampleFin2Problem.isPrefixFeasible_zero_iff q).mpr hq, ?_, hvq,
    (sampleFin2Problem.isPrefixFeasible_zero_iff r).mpr hr, ?_, hvr,
    hp1, ?_, ?_, ?_, hvp, sampleFin2Problem_xOpt_feasible, sampleFin2Problem_xFeas_feasible,
    (sampleFin2Problem.violation_eq_zero_iff xOpt).mpr sampleFin2Problem_xOpt_feasible,
    (sampleFin2Problem.violation_eq_zero_iff xFeas).mpr sampleFin2Problem_xFeas_feasible⟩
  · rw [sampleFin2Problem.partialViolation_def, Fin.sum_univ_two]
    simp only [Fin.val_zero, Nat.ofNat_pos, ↓reduceIte, sampleFin2Problem_con_zero, u,
      Matrix.cons_val_zero, Fin.val_one, Nat.one_lt_two, sampleFin2Problem_con_one,
      Matrix.cons_val_one, max_coe_zero_sq]; norm_cast
  · intro h; have h0 := h.con_nonpos (j := 0) (by decide)
    simp only [sampleFin2Problem_con_zero, q, Matrix.cons_val_zero, EReal.coe_nonpos] at h0
    norm_num at h0
  · intro h; have h0 := h.con_nonpos (j := 0) (by decide)
    simp only [sampleFin2Problem_con_zero, r, Matrix.cons_val_zero, EReal.coe_nonpos] at h0
    norm_num at h0
  · rw [sampleFin2Problem.isPrefixFeasible_eq_isFeasible le_rfl]
    exact sampleFin2Problem_p_not_feasible
  · exact (sampleFin2Problem.isPrefixFeasible_iff_partialViolation_eq_zero hp).mp hp1
  · rw [sampleFin2Problem.partialViolation_eq_violation le_rfl hp, hvp]

private theorem sampleFin2Problem_unique_global_min_witness :
    let xOpt : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
    let p : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    sampleFin2Problem.obj p < sampleFin2Problem.obj xOpt ∧
      sampleFin2Problem.extremeBarrier xOpt < sampleFin2Problem.extremeBarrier p ∧
      (∀ y ∈ sampleFin2Problem.feasibleSet,
        sampleFin2Problem.obj xOpt ≤ sampleFin2Problem.obj y) ∧
      (∀ y ∈ sampleFin2Problem.feasibleSet,
        (∀ z ∈ sampleFin2Problem.feasibleSet,
          sampleFin2Problem.obj y ≤ sampleFin2Problem.obj z) → y = xOpt) ∧
      (∀ y : EuclideanSpace ℝ (Fin 2),
        sampleFin2Problem.extremeBarrier xOpt ≤ sampleFin2Problem.extremeBarrier y) ∧
      (∀ y : EuclideanSpace ℝ (Fin 2),
        (∀ z : EuclideanSpace ℝ (Fin 2),
          sampleFin2Problem.extremeBarrier y ≤ sampleFin2Problem.extremeBarrier z) →
        y = xOpt) := by
  intro xOpt p
  have hmin_feas : ∀ y ∈ sampleFin2Problem.feasibleSet,
      sampleFin2Problem.obj xOpt ≤ sampleFin2Problem.obj y := by
    intro y hy
    have hy1 : 0 ≤ y 1 := hy.mem_domain.2.2.1
    have hc1 := hy.con_nonpos 1
    simp only [sampleFin2Problem_con_one, EReal.coe_nonpos] at hc1
    simp only [sampleFin2Problem_obj_apply, xOpt, Matrix.cons_val_zero, Matrix.cons_val_one,
      EReal.coe_le_coe_iff]
    linarith
  have huniq_feas : ∀ y ∈ sampleFin2Problem.feasibleSet,
      (∀ z ∈ sampleFin2Problem.feasibleSet,
        sampleFin2Problem.obj y ≤ sampleFin2Problem.obj z) → y = xOpt := by
    intro y hy hymin
    have hle := hymin xOpt sampleFin2Problem_xOpt_feasible
    have hy1 : 0 ≤ y 1 := hy.mem_domain.2.2.1
    have hc1 := hy.con_nonpos 1
    simp only [sampleFin2Problem_con_one, EReal.coe_nonpos] at hc1
    simp only [sampleFin2Problem_obj_apply, xOpt, Matrix.cons_val_zero, Matrix.cons_val_one,
      EReal.coe_le_coe_iff] at hle
    ext i; fin_cases i
    · simp only [xOpt, Fin.zero_eta, Matrix.cons_val_zero]; linarith
    · simp only [xOpt, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith
  have h0 : ∃ x₀, sampleFin2Problem.IsFeasible x₀ ∧ sampleFin2Problem.obj x₀ < ⊤ :=
    ⟨xOpt, sampleFin2Problem_xOpt_feasible, by
      rw [sampleFin2Problem_obj_apply]; exact EReal.coe_lt_top _⟩
  refine ⟨?_, ?_, hmin_feas, huniq_feas,
    ((sampleFin2Problem.isFeasible_and_forall_obj_le_iff_extremeBarrier_of_exists h0 xOpt).mp
      ⟨sampleFin2Problem_xOpt_feasible, hmin_feas⟩), fun y hy ↦ ?_⟩
  · simp only [sampleFin2Problem_obj_apply, p, xOpt, Matrix.cons_val_zero, Matrix.cons_val_one,
      EReal.coe_lt_coe_iff]; norm_num
  · rw [sampleFin2Problem.extremeBarrier_of_isFeasible sampleFin2Problem_xOpt_feasible,
      sampleFin2Problem.extremeBarrier_of_not_isFeasible sampleFin2Problem_p_not_feasible,
      sampleFin2Problem_obj_apply]
    exact EReal.coe_lt_top _
  · have hy' :=
      (sampleFin2Problem.isFeasible_and_forall_obj_le_iff_extremeBarrier_of_exists h0 y).mpr hy
    exact huniq_feas y hy'.1 hy'.2

private theorem sampleFin2Problem_pbDominates_witness :
    let xOpt : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
    let xFeas : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let p : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let q : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let r : EuclideanSpace ℝ (Fin 2) := !₂[0, 2]
    sampleFin2Problem.pbDominates xOpt xFeas ∧ sampleFin2Problem.pbDominates p r ∧
      ¬ sampleFin2Problem.pbDominates p xOpt ∧ ¬ sampleFin2Problem.pbDominates xOpt p ∧
      ¬ sampleFin2Problem.pbDominates p q ∧ ¬ sampleFin2Problem.pbDominates q p := by
  intro xOpt xFeas p q r
  have hp : p ∈ sampleFin2Problem.domain := by
    simp only [mem_sampleFin2Problem_domain_iff, p]; norm_num
  have hq : q ∈ sampleFin2Problem.domain := by
    simp only [mem_sampleFin2Problem_domain_iff, q]; norm_num
  have hr : r ∈ sampleFin2Problem.domain := by
    simp only [mem_sampleFin2Problem_domain_iff, r]; norm_num
  have hvp : sampleFin2Problem.violation p = 1 := by
    rw [sampleFin2Problem_violation_eval hp]; norm_cast
  have hvq : sampleFin2Problem.violation q = 5 := by
    rw [sampleFin2Problem_violation_eval hq]; norm_cast
  have hvr : sampleFin2Problem.violation r = 1 := by
    rw [sampleFin2Problem_violation_eval hr]; norm_cast
  have hvOpt : sampleFin2Problem.violation xOpt = 0 :=
    (sampleFin2Problem.violation_eq_zero_iff xOpt).mpr sampleFin2Problem_xOpt_feasible
  refine ⟨sampleFin2Problem.pbDominates_of_isFeasible_lt sampleFin2Problem_xOpt_feasible ?_,
    ⟨?_, by rw [hvp, hvr], .inl ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [sampleFin2Problem_obj_apply, xOpt, xFeas, Matrix.cons_val_zero,
      Matrix.cons_val_one, EReal.coe_lt_coe_iff]; norm_num
  · simp only [sampleFin2Problem_obj_apply, p, r, Matrix.cons_val_zero,
      Matrix.cons_val_one, EReal.coe_le_coe_iff]; norm_num
  · simp only [sampleFin2Problem_obj_apply, p, r, Matrix.cons_val_zero,
      Matrix.cons_val_one, EReal.coe_lt_coe_iff]; norm_num
  · rintro ⟨_, hv, _⟩; rw [hvp, hvOpt] at hv; exact absurd hv (by norm_cast)
  · rintro ⟨ho, _, _⟩
    simp only [sampleFin2Problem_obj_apply, xOpt, p, Matrix.cons_val_zero,
      Matrix.cons_val_one, EReal.coe_le_coe_iff] at ho; norm_num at ho
  · rintro ⟨ho, _, _⟩
    simp only [sampleFin2Problem_obj_apply, p, q, Matrix.cons_val_zero,
      Matrix.cons_val_one, EReal.coe_le_coe_iff] at ho; norm_num at ho
  · rintro ⟨_, hv, _⟩; rw [hvq, hvp] at hv; exact absurd hv (by norm_cast)

private theorem sampleFin2Problem_permute_witness :
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let p : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let q : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    (sampleFin2Problem.permuteConstraints σ).feasibleSet = sampleFin2Problem.feasibleSet ∧
      (∀ x, (sampleFin2Problem.permuteConstraints σ).violation x = sampleFin2Problem.violation x) ∧
      (∀ x, (sampleFin2Problem.permuteConstraints σ).extremeBarrier x =
        sampleFin2Problem.extremeBarrier x) ∧
      (sampleFin2Problem.permuteConstraints σ).partialViolation 1 p = 1 ∧
      sampleFin2Problem.partialViolation 1 p = 0 ∧
      (sampleFin2Problem.permuteConstraints σ).partialViolation 1 q = 4 ∧
      sampleFin2Problem.partialViolation 1 q = 1 := by
  intro σ p q
  refine ⟨sampleFin2Problem.feasibleSet_permuteConstraints σ,
    sampleFin2Problem.violation_permuteConstraints σ,
    sampleFin2Problem.extremeBarrier_permuteConstraints σ, ?_, ?_, ?_, ?_⟩
  · rw [ConstrainedProblem.partialViolation_def, Fin.sum_univ_two]
    simp only [Fin.val_zero, Nat.zero_lt_one, ↓reduceIte, ConstrainedProblem.permuteConstraints_con,
      σ, Equiv.swap_apply_left, sampleFin2Problem_con_one, p, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.val_one, lt_self_iff_false, max_coe_zero_sq]; norm_cast
  · rw [ConstrainedProblem.partialViolation_def, Fin.sum_univ_two]
    simp only [Fin.val_zero, Nat.zero_lt_one, ↓reduceIte, sampleFin2Problem_con_zero, p,
      Matrix.cons_val_zero, Fin.val_one, lt_self_iff_false, max_coe_zero_sq]; norm_cast
  · rw [ConstrainedProblem.partialViolation_def, Fin.sum_univ_two]
    simp only [Fin.val_zero, Nat.zero_lt_one, ↓reduceIte, ConstrainedProblem.permuteConstraints_con,
      σ, Equiv.swap_apply_left, sampleFin2Problem_con_one, q, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.val_one, lt_self_iff_false, max_coe_zero_sq]; norm_cast
  · rw [ConstrainedProblem.partialViolation_def, Fin.sum_univ_two]
    simp only [Fin.val_zero, Nat.zero_lt_one, ↓reduceIte, sampleFin2Problem_con_zero, q,
      Matrix.cons_val_zero, Fin.val_one, lt_self_iff_false, max_coe_zero_sq]; norm_cast

private theorem sampleFin2Problem_cost_savings_witness :
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let τ : Fin 2 → ℝ := ![1, 10]
    let p : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let q : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    sampleFin2Problem.firstThresholdIdx 1 q = some 0 ∧
      sampleFin2Problem.phaseOneIntCost τ 1 q = 1 ∧
      fullConCost τ = 11 ∧
      (sampleFin2Problem.permuteConstraints σ).phaseOneIntCost (τ ∘ σ) 1 q = 10 ∧
      sampleFin2Problem.firstInfeasibleIdx q = some 0 ∧
      sampleFin2Problem.firstInfeasibleIdx p = some 1 ∧
      sampleFin2Problem.phaseTwoIntCost τ 5 q = 1 ∧
      sampleFin2Problem.phaseTwoEbCost τ 5 q = 11 ∧
      sampleFin2Problem.phaseTwoIntCost τ 5 p = 11 ∧
      sampleFin2Problem.prefixSubproblemIntCost τ 1 q = 1 := by
  intro σ τ p q
  have hq : q ∈ sampleFin2Problem.domain := by
    simp only [mem_sampleFin2Problem_domain_iff, q]; norm_num
  have hp : p ∈ sampleFin2Problem.domain := by
    simp only [mem_sampleFin2Problem_domain_iff, p]; norm_num
  have hfull : fullConCost τ = 11 := by rw [fullConCost_def, Fin.sum_univ_two]; simp [τ]; norm_num
  have hpq1 : sampleFin2Problem.partialViolation 1 q = 1 :=
    sampleFin2Problem_permute_witness.2.2.2.2.2.2
  have hpq1σ : (sampleFin2Problem.permuteConstraints σ).partialViolation 1 q = 4 :=
    sampleFin2Problem_permute_witness.2.2.2.2.2.1
  have hthr : sampleFin2Problem.firstThresholdIdx 1 q = some 0 := by
    rw [sampleFin2Problem.firstThresholdIdx_eq_some_iff]
    exact ⟨by simp only [Fin.val_zero, hpq1]; rfl, fun j hj ↦ absurd hj (Fin.not_lt_zero j)⟩
  have hthrσ : (sampleFin2Problem.permuteConstraints σ).firstThresholdIdx 1 q = some 0 := by
    rw [(sampleFin2Problem.permuteConstraints σ).firstThresholdIdx_eq_some_iff]
    exact ⟨by simp only [Fin.val_zero, hpq1σ]; norm_cast, fun j hj ↦ absurd hj (Fin.not_lt_zero j)⟩
  have hinfq : sampleFin2Problem.firstInfeasibleIdx q = some 0 := by
    rw [sampleFin2Problem.firstInfeasibleIdx_eq_some_iff]
    refine ⟨?_, fun j hj ↦ absurd hj (Fin.not_lt_zero j)⟩
    simp only [sampleFin2Problem_con_zero, q, Matrix.cons_val_zero, EReal.coe_pos]; norm_num
  have hinfp : sampleFin2Problem.firstInfeasibleIdx p = some 1 := by
    rw [sampleFin2Problem.firstInfeasibleIdx_eq_some_iff]
    refine ⟨?_, fun j hj ↦ ?_⟩
    · simp only [sampleFin2Problem_con_one, p, Matrix.cons_val_zero, Matrix.cons_val_one,
        EReal.coe_pos]; norm_num
    · have hj0 : j = 0 := by omega
      subst hj0
      simp only [sampleFin2Problem_con_zero, p, Matrix.cons_val_zero, EReal.coe_nonpos]; norm_num
  have hnfq : ¬ sampleFin2Problem.IsFeasible q := by
    rw [← sampleFin2Problem.firstInfeasibleIdx_eq_none_iff_isFeasible hq, hinfq]
    exact Option.some_ne_none 0
  let z0 : Fin (1 : Fin 2).val := ⟨0, by decide⟩
  have hinf_sub : (sampleFin2Problem.prefixSubproblem 1).firstInfeasibleIdx q = some z0 := by
    rw [(sampleFin2Problem.prefixSubproblem 1).firstInfeasibleIdx_eq_some_iff]
    refine ⟨?_, fun j hj ↦ absurd hj (by omega)⟩
    change 0 < sampleFin2Problem.con 0 q
    exact ((sampleFin2Problem.firstInfeasibleIdx_eq_some_iff q 0).mp hinfq).1
  refine ⟨hthr, ?_, hfull, ?_, hinfq, hinfp, ?_, ?_, ?_, ?_⟩
  · rw [sampleFin2Problem.phaseOneIntCost_of_mem_of_some τ hq hthr, Fin.sum_univ_two]; simp [τ]
  · have hqσ : q ∈ (sampleFin2Problem.permuteConstraints σ).domain := hq
    rw [(sampleFin2Problem.permuteConstraints σ).phaseOneIntCost_of_mem_of_some (τ ∘ σ) hqσ hthrσ,
      Fin.sum_univ_two]; simp [τ, σ]
  · rw [sampleFin2Problem.phaseTwoIntCost_of_mem_of_some τ 5 hq hinfq, Fin.sum_univ_two]; simp [τ]
  · rw [sampleFin2Problem.phaseTwoEbCost_of_mem_of_not_isFeasible τ 5 hq hnfq, hfull]
  · rw [sampleFin2Problem.phaseTwoIntCost_of_mem_of_some τ 5 hp hinfp, Fin.sum_univ_two]
    simp [τ]; norm_num
  · rw [ConstrainedProblem.prefixSubproblemIntCost,
      (sampleFin2Problem.prefixSubproblem 1).phaseTwoIntCost_of_mem_of_some _ _ hq hinf_sub]
    have hfin : (Finset.univ : Finset (Fin (1 : Fin 2).val)) = {z0} := by decide
    rw [hfin]; simp [z0, τ]

end Witnesses

end PaperLib.DirectSearch
