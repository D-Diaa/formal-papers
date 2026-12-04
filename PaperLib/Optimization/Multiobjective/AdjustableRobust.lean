module

public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import PaperLib.Optimization.Multiobjective.ProperEfficiency
public import PaperLib.Optimization.Robust.AdaptiveRobust.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiobjective Adjustable Robust Optimization (MARO)

This module develops foundational structures and order-theoretic properties for multiobjective
adjustable robust optimization (MARO) over arbitrary here-and-now decision spaces `X`, wait-and-see
recourse spaces `Y`, uncertainty spaces `U`, objective index types `ι`, and inequality constraint
index types `κ`, together with reference box and ellipsoid scenario discretizations:

- **Program carrier and equality-constraint embedding**: `Multiobjective.AdjustableRobustProgram`
  and `Multiobjective.AdjustableRobustProgram.ofEqConstraints`, embedding equality constraints
  `h(x, y, u) = 0` alongside inequality constraints `g(x, y, u) ≤ 0`.
- **Scenario-specific and nominal problems**: feasible sets, objectives, Pareto and weak Pareto
  efficiency, and Pareto fronts for fixed scenarios `u : U` and the nominal scenario `P.nominal`.
- **Continuous MARO**: scenario-wise wait-and-see feasibility `wsvFeasibleAt`, policy feasibility
  `maroPolicyFeasibleOn`, policy worst-case objective `maroPolicyObjOn`, tri-level coordinatewise
  minimax objective `maroMinimaxObjOn`, monotonicity, dominance
  `maroMinimaxObjOn ≤ maroPolicyObjOn`, exact equality under common recourse minimizers and in
  the single-objective regime `[Unique ι]`, and upper-image bounds for parametric decision-rule
  ansätze specialized to `PaperLib.Optimization.affineDecisionRule`.
- **Discretized replicated MARO**: finite-scenario replicated formulation over `S : Finset U` in
  both functional policy (`X × (U → Y)`) and finite tuple (`X × (↥S → Y)`) representations,
  exact efficiency equivalence via `restrictToTuple`, and upper-image/scenario lower bounds.
- **Static MRO embedding and HNV-only criteria**: embedding of non-adjustable multiobjective robust
  optimization (`mroFeasibleOn`, `mroReplicatedObj`, `mroToMaro`) into MARO with upper-image
  inclusion `upperImage_mro_subset_maro`, and scenario-invariance for here-and-now-only criteria
  (`IsHnvOnlyCriterion`).
- **Reference scenario discretizations**: `Optimization.boxRefDiscretization` (3-level grid per
  coordinate) and `Optimization.ellipsoidRefDiscretization` (center, coordinate piercing points,
  and space-diagonal piercing points), with inclusion in
  `PaperLib.Optimization.boxUncertaintySet` and `PaperLib.Optimization.ellipsoidUncertaintySet`.

All results are proved under standard Lean axioms.
-/

public section

namespace Multiobjective

open scoped Matrix

/-! ### MARO program structure and wait-and-see feasibility -/

section ProgramDef

/-- A multiobjective adjustable robust optimization (MARO) program with here-and-now decision
space `X`, wait-and-see recourse space `Y`, uncertainty space `U`, objective index type `ι`,
and inequality constraint index type `κ`. -/
@[ext]
structure AdjustableRobustProgram (X Y U ι κ : Type*) where
  /-- Feasible set for here-and-now decisions `x ∈ X`. -/
  hnvSet : Set X
  /-- Feasible set for wait-and-see recourse decisions `y ∈ Y`. -/
  wsvSet : Set Y
  /-- Uncertainty set `𝒰 ⊆ U`. -/
  uncertaintySet : Set U
  /-- Distinguished nominal scenario `u₀ : U`. -/
  nominal : U
  /-- Vector-valued objective `f(x, y, u) : ι → ℝ` to be minimized componentwise. -/
  obj : X → Y → U → ι → ℝ
  /-- Inequality constraint residuals `g(x, y, u, c) ≤ 0` for `c : κ`. -/
  constraint : X → Y → U → κ → ℝ

namespace AdjustableRobustProgram

variable {X Y U ι κ : Type*} (P : AdjustableRobustProgram X Y U ι κ)

/-- Wait-and-see feasible recourse set `{y ∈ P.wsvSet | ∀ c, P.constraint x y u c ≤ 0}` at
here-and-now decision `x` and scenario `u`. -/
def wsvFeasibleAt (x : X) (u : U) : Set Y :=
  {y | y ∈ P.wsvSet ∧ ∀ c, P.constraint x y u c ≤ 0}

theorem wsvFeasibleAt_def (x : X) (u : U) :
    P.wsvFeasibleAt x u = {y | y ∈ P.wsvSet ∧ ∀ c, P.constraint x y u c ≤ 0} := by
  rfl

@[simp, grind =]
theorem mem_wsvFeasibleAt_iff {P : AdjustableRobustProgram X Y U ι κ}
    {x : X} {u : U} {y : Y} :
    y ∈ P.wsvFeasibleAt x u ↔ y ∈ P.wsvSet ∧ ∀ c, P.constraint x y u c ≤ 0 := by
  rfl

/-- Embed equality constraints `eqConstraint x y u m = 0` (`m : μ`) alongside inequality
constraints `P.constraint x y u c ≤ 0` (`c : κ`) as two-sided inequalities indexed by
`κ ⊕ μ ⊕ μ`. -/
def ofEqConstraints {μ : Type*} (eqConstraint : X → Y → U → μ → ℝ) :
    AdjustableRobustProgram X Y U ι (κ ⊕ μ ⊕ μ) where
  hnvSet := P.hnvSet
  wsvSet := P.wsvSet
  uncertaintySet := P.uncertaintySet
  nominal := P.nominal
  obj := P.obj
  constraint x y u := Sum.elim (P.constraint x y u)
    (Sum.elim (eqConstraint x y u) (fun m ↦ -eqConstraint x y u m))

@[simp, grind =]
theorem ofEqConstraints_hnvSet {μ : Type*} (eqConstraint : X → Y → U → μ → ℝ) :
    (P.ofEqConstraints eqConstraint).hnvSet = P.hnvSet := by
  rfl

@[simp, grind =]
theorem ofEqConstraints_wsvSet {μ : Type*} (eqConstraint : X → Y → U → μ → ℝ) :
    (P.ofEqConstraints eqConstraint).wsvSet = P.wsvSet := by
  rfl

@[simp, grind =]
theorem ofEqConstraints_uncertaintySet {μ : Type*} (eqConstraint : X → Y → U → μ → ℝ) :
    (P.ofEqConstraints eqConstraint).uncertaintySet = P.uncertaintySet := by
  rfl

@[simp, grind =]
theorem ofEqConstraints_nominal {μ : Type*} (eqConstraint : X → Y → U → μ → ℝ) :
    (P.ofEqConstraints eqConstraint).nominal = P.nominal := by
  rfl

@[simp, grind =]
theorem ofEqConstraints_obj {μ : Type*} (eqConstraint : X → Y → U → μ → ℝ) :
    (P.ofEqConstraints eqConstraint).obj = P.obj := by
  rfl

@[simp, grind =]
theorem ofEqConstraints_constraint_inl {μ : Type*} (eqConstraint : X → Y → U → μ → ℝ)
    (x : X) (y : Y) (u : U) (c : κ) :
    (P.ofEqConstraints eqConstraint).constraint x y u (Sum.inl c) =
      P.constraint x y u c := by
  rfl

@[simp, grind =]
theorem ofEqConstraints_constraint_inr_inl {μ : Type*} (eqConstraint : X → Y → U → μ → ℝ)
    (x : X) (y : Y) (u : U) (m : μ) :
    (P.ofEqConstraints eqConstraint).constraint x y u (Sum.inr (Sum.inl m)) =
      eqConstraint x y u m := by
  rfl

@[simp, grind =]
theorem ofEqConstraints_constraint_inr_inr {μ : Type*} (eqConstraint : X → Y → U → μ → ℝ)
    (x : X) (y : Y) (u : U) (m : μ) :
    (P.ofEqConstraints eqConstraint).constraint x y u (Sum.inr (Sum.inr m)) =
      -eqConstraint x y u m := by
  rfl

/-- Wait-and-see feasibility under `ofEqConstraints` holds if and only if original inequality
constraints hold and every equality constraint vanishes. -/
theorem mem_wsvFeasibleAt_ofEqConstraints_iff {μ : Type*}
    {P : AdjustableRobustProgram X Y U ι κ} {eqConstraint : X → Y → U → μ → ℝ}
    {x : X} {u : U} {y : Y} :
    y ∈ (P.ofEqConstraints eqConstraint).wsvFeasibleAt x u ↔
      y ∈ P.wsvFeasibleAt x u ∧ ∀ m, eqConstraint x y u m = 0 := by
  simp only [mem_wsvFeasibleAt_iff, ofEqConstraints_wsvSet, Sum.forall,
    ofEqConstraints_constraint_inl, ofEqConstraints_constraint_inr_inl,
    ofEqConstraints_constraint_inr_inr, neg_nonpos]
  constructor
  · rintro ⟨hy, hκ, hle, hge⟩
    exact ⟨⟨hy, hκ⟩, fun m ↦ le_antisymm (hle m) (hge m)⟩
  · rintro ⟨⟨hy, hκ⟩, heq⟩
    exact ⟨hy, hκ, fun m ↦ (heq m).le, fun m ↦ (heq m).ge⟩

/-! ### Nominal and scenario-specific problems -/

/-- Joint feasible set `{(x, y) | x ∈ P.hnvSet, y ∈ P.wsvSet, ∀ c, P.constraint x y u c ≤ 0}`
for a fixed scenario `u : U`. -/
def scenarioFeasibleSet (u : U) : Set (X × Y) :=
  {xy | xy.1 ∈ P.hnvSet ∧ xy.2 ∈ P.wsvSet ∧ ∀ c, P.constraint xy.1 xy.2 u c ≤ 0}

theorem scenarioFeasibleSet_def (u : U) :
    P.scenarioFeasibleSet u =
      {xy | xy.1 ∈ P.hnvSet ∧ xy.2 ∈ P.wsvSet ∧ ∀ c, P.constraint xy.1 xy.2 u c ≤ 0} := by
  rfl

@[simp, grind =]
theorem mem_scenarioFeasibleSet_iff {P : AdjustableRobustProgram X Y U ι κ}
    {u : U} {xy : X × Y} :
    xy ∈ P.scenarioFeasibleSet u ↔
      xy.1 ∈ P.hnvSet ∧ xy.2 ∈ P.wsvSet ∧ ∀ c, P.constraint xy.1 xy.2 u c ≤ 0 := by
  rfl

/-- Characterization of `scenarioFeasibleSet` in terms of `wsvFeasibleAt`. -/
theorem mem_scenarioFeasibleSet_iff_wsvFeasibleAt {P : AdjustableRobustProgram X Y U ι κ}
    {u : U} {xy : X × Y} :
    xy ∈ P.scenarioFeasibleSet u ↔ xy.1 ∈ P.hnvSet ∧ xy.2 ∈ P.wsvFeasibleAt xy.1 u := by
  rfl

/-- Scenario-specific objective map `(x, y) ↦ P.obj x y u` for a fixed scenario `u : U`. -/
def scenarioObj (u : U) (xy : X × Y) : ι → ℝ :=
  P.obj xy.1 xy.2 u

theorem scenarioObj_def (u : U) :
    P.scenarioObj u = fun xy ↦ P.obj xy.1 xy.2 u := by
  rfl

@[simp, grind =]
theorem scenarioObj_apply (u : U) (xy : X × Y) :
    P.scenarioObj u xy = P.obj xy.1 xy.2 u := by
  rfl

/-- Nominal feasible set `P.scenarioFeasibleSet P.nominal`. -/
def nominalFeasibleSet : Set (X × Y) :=
  P.scenarioFeasibleSet P.nominal

theorem nominalFeasibleSet_def :
    P.nominalFeasibleSet = P.scenarioFeasibleSet P.nominal := by
  rfl

@[simp, grind =]
theorem mem_nominalFeasibleSet_iff {P : AdjustableRobustProgram X Y U ι κ} {xy : X × Y} :
    xy ∈ P.nominalFeasibleSet ↔ xy ∈ P.scenarioFeasibleSet P.nominal := by
  rfl

/-- Nominal objective map `(x, y) ↦ P.obj x y P.nominal`. -/
def nominalObj (xy : X × Y) : ι → ℝ :=
  P.scenarioObj P.nominal xy

theorem nominalObj_def :
    P.nominalObj = P.scenarioObj P.nominal := by
  rfl

@[simp, grind =]
theorem nominalObj_apply (xy : X × Y) :
    P.nominalObj xy = P.obj xy.1 xy.2 P.nominal := by
  rfl

/-- Pareto efficiency of `(x, y)` for the scenario-specific problem at `u : U`. -/
def IsScenarioEfficient (u : U) (xy : X × Y) : Prop :=
  IsEfficient (P.scenarioFeasibleSet u) (P.scenarioObj u) xy

theorem isScenarioEfficient_def (u : U) (xy : X × Y) :
    P.IsScenarioEfficient u xy =
      IsEfficient (P.scenarioFeasibleSet u) (P.scenarioObj u) xy := by
  rfl

@[simp, grind =]
theorem isScenarioEfficient_iff {P : AdjustableRobustProgram X Y U ι κ}
    {u : U} {xy : X × Y} :
    P.IsScenarioEfficient u xy ↔
      IsEfficient (P.scenarioFeasibleSet u) (P.scenarioObj u) xy := by
  rfl

/-- Weak Pareto efficiency of `(x, y)` for the scenario-specific problem at `u : U`. -/
def IsScenarioWeaklyEfficient (u : U) (xy : X × Y) : Prop :=
  IsWeaklyEfficient (P.scenarioFeasibleSet u) (P.scenarioObj u) xy

theorem isScenarioWeaklyEfficient_def (u : U) (xy : X × Y) :
    P.IsScenarioWeaklyEfficient u xy =
      IsWeaklyEfficient (P.scenarioFeasibleSet u) (P.scenarioObj u) xy := by
  rfl

@[simp, grind =]
theorem isScenarioWeaklyEfficient_iff {P : AdjustableRobustProgram X Y U ι κ}
    {u : U} {xy : X × Y} :
    P.IsScenarioWeaklyEfficient u xy ↔
      IsWeaklyEfficient (P.scenarioFeasibleSet u) (P.scenarioObj u) xy := by
  rfl

/-- Pareto front of the scenario-specific problem at `u : U`. -/
def scenarioParetoFront (u : U) : Set (ι → ℝ) :=
  paretoFront (P.scenarioFeasibleSet u) (P.scenarioObj u)

theorem scenarioParetoFront_def (u : U) :
    P.scenarioParetoFront u = paretoFront (P.scenarioFeasibleSet u) (P.scenarioObj u) := by
  rfl

@[simp, grind =]
theorem mem_scenarioParetoFront_iff {P : AdjustableRobustProgram X Y U ι κ}
    {u : U} {z : ι → ℝ} :
    z ∈ P.scenarioParetoFront u ↔
      ∃ xy, P.IsScenarioEfficient u xy ∧ P.scenarioObj u xy = z := by
  simp only [scenarioParetoFront_def, mem_paretoFront_iff, isScenarioEfficient_iff]

/-- Pareto efficiency of `(x, y)` for the nominal problem. -/
def IsNominalEfficient (xy : X × Y) : Prop :=
  P.IsScenarioEfficient P.nominal xy

theorem isNominalEfficient_def (xy : X × Y) :
    P.IsNominalEfficient xy = P.IsScenarioEfficient P.nominal xy := by
  rfl

@[simp, grind =]
theorem isNominalEfficient_iff {P : AdjustableRobustProgram X Y U ι κ} {xy : X × Y} :
    P.IsNominalEfficient xy ↔ P.IsScenarioEfficient P.nominal xy := by
  rfl

/-- Weak Pareto efficiency of `(x, y)` for the nominal problem. -/
def IsNominalWeaklyEfficient (xy : X × Y) : Prop :=
  P.IsScenarioWeaklyEfficient P.nominal xy

theorem isNominalWeaklyEfficient_def (xy : X × Y) :
    P.IsNominalWeaklyEfficient xy = P.IsScenarioWeaklyEfficient P.nominal xy := by
  rfl

@[simp, grind =]
theorem isNominalWeaklyEfficient_iff {P : AdjustableRobustProgram X Y U ι κ} {xy : X × Y} :
    P.IsNominalWeaklyEfficient xy ↔ P.IsScenarioWeaklyEfficient P.nominal xy := by
  rfl

/-- Pareto front of the nominal problem. -/
def nominalParetoFront : Set (ι → ℝ) :=
  P.scenarioParetoFront P.nominal

theorem nominalParetoFront_def :
    P.nominalParetoFront = P.scenarioParetoFront P.nominal := by
  rfl

@[simp, grind =]
theorem mem_nominalParetoFront_iff {P : AdjustableRobustProgram X Y U ι κ} {z : ι → ℝ} :
    z ∈ P.nominalParetoFront ↔
      ∃ xy, P.IsNominalEfficient xy ∧ P.nominalObj xy = z := by
  simp only [nominalParetoFront_def, mem_scenarioParetoFront_iff, isNominalEfficient_iff,
    nominalObj_def]

/-- Weak Pareto front of the nominal problem. -/
def nominalWeakParetoFront : Set (ι → ℝ) :=
  weakParetoFront P.nominalFeasibleSet P.nominalObj

theorem nominalWeakParetoFront_def :
    P.nominalWeakParetoFront = weakParetoFront P.nominalFeasibleSet P.nominalObj := by
  rfl

@[simp, grind =]
theorem mem_nominalWeakParetoFront_iff {P : AdjustableRobustProgram X Y U ι κ} {z : ι → ℝ} :
    z ∈ P.nominalWeakParetoFront ↔
      ∃ xy, P.IsNominalWeaklyEfficient xy ∧ P.nominalObj xy = z := by
  simp only [nominalWeakParetoFront_def, mem_weakParetoFront_iff, isNominalWeaklyEfficient_iff,
    isScenarioWeaklyEfficient_iff, nominalFeasibleSet_def, nominalObj_def]

/-! ### Continuous MARO: policy-level and tri-level minimax formulations -/

/-- Policy-level feasible pairs `(x, y)` on a scenario set `S : Set U`: `x ∈ P.hnvSet` and
`y u ∈ P.wsvFeasibleAt x u` for every `u ∈ S`. -/
def maroPolicyFeasibleOn (S : Set U) : Set (X × (U → Y)) :=
  {xy | xy.1 ∈ P.hnvSet ∧ ∀ u ∈ S, xy.2 u ∈ P.wsvFeasibleAt xy.1 u}

theorem maroPolicyFeasibleOn_def (S : Set U) :
    P.maroPolicyFeasibleOn S =
      {xy | xy.1 ∈ P.hnvSet ∧ ∀ u ∈ S, xy.2 u ∈ P.wsvFeasibleAt xy.1 u} := by
  rfl

@[simp, grind =]
theorem mem_maroPolicyFeasibleOn_iff {P : AdjustableRobustProgram X Y U ι κ}
    {S : Set U} {xy : X × (U → Y)} :
    xy ∈ P.maroPolicyFeasibleOn S ↔
      xy.1 ∈ P.hnvSet ∧ ∀ u ∈ S, xy.2 u ∈ P.wsvFeasibleAt xy.1 u := by
  rfl

/-- Policy-level feasible set over the full uncertainty set `P.uncertaintySet`. -/
def maroPolicyFeasibleSet : Set (X × (U → Y)) :=
  P.maroPolicyFeasibleOn P.uncertaintySet

theorem maroPolicyFeasibleSet_def :
    P.maroPolicyFeasibleSet = P.maroPolicyFeasibleOn P.uncertaintySet := by
  rfl

@[simp, grind =]
theorem mem_maroPolicyFeasibleSet_iff {P : AdjustableRobustProgram X Y U ι κ}
    {xy : X × (U → Y)} :
    xy ∈ P.maroPolicyFeasibleSet ↔ xy ∈ P.maroPolicyFeasibleOn P.uncertaintySet := by
  rfl

/-- Enlarging the scenario set shrinks the policy-level feasible set. -/
theorem maroPolicyFeasibleOn_anti {S₁ S₂ : Set U} (hsub : S₁ ⊆ S₂) :
    P.maroPolicyFeasibleOn S₂ ⊆ P.maroPolicyFeasibleOn S₁ :=
  fun _ ⟨hx, hfeas⟩ ↦ ⟨hx, fun u hu ↦ hfeas u (hsub hu)⟩

/-- Policy-level worst-case objective vector `i ↦ sup_{u ∈ S} P.obj x (y u) u i` on `S : Set U`. -/
noncomputable def maroPolicyObjOn (S : Set U) (xy : X × (U → Y)) (i : ι) : ℝ :=
  sSup ((fun u ↦ P.obj xy.1 (xy.2 u) u i) '' S)

theorem maroPolicyObjOn_def (S : Set U) (xy : X × (U → Y)) :
    P.maroPolicyObjOn S xy = fun i ↦ sSup ((fun u ↦ P.obj xy.1 (xy.2 u) u i) '' S) := by
  rfl

/-- Tri-level coordinatewise minimax objective
`i ↦ sup_{u ∈ S} inf_{y ∈ P.wsvFeasibleAt x u} P.obj x y u i` at here-and-now decision `x`. -/
noncomputable def maroMinimaxObjOn (S : Set U) (x : X) (i : ι) : ℝ :=
  sSup ((fun u ↦ sInf ((fun y ↦ P.obj x y u i) '' P.wsvFeasibleAt x u)) '' S)

theorem maroMinimaxObjOn_def (S : Set U) (x : X) :
    P.maroMinimaxObjOn S x =
      fun i ↦ sSup ((fun u ↦ sInf ((fun y ↦ P.obj x y u i) '' P.wsvFeasibleAt x u)) '' S) := by
  rfl

/-- Enlarging a nonempty scenario set from `S₁` to `S₂` cannot decrease `maroPolicyObjOn`. -/
theorem maroPolicyObjOn_mono_set {S₁ S₂ : Set U} (hS₁ : S₁.Nonempty) (hsub : S₁ ⊆ S₂)
    {xy : X × (U → Y)} (hbdd : ∀ i, BddAbove ((fun u ↦ P.obj xy.1 (xy.2 u) u i) '' S₂)) :
    P.maroPolicyObjOn S₁ xy ≤ P.maroPolicyObjOn S₂ xy := fun i ↦
  csSup_le_csSup (hbdd i) (hS₁.image _) (Set.image_mono hsub)

/-- For any feasible recourse policy `y` on a nonempty scenario set `S`, the coordinatewise
minimax objective `maroMinimaxObjOn` lower-bounds `maroPolicyObjOn`. -/
theorem maroMinimaxObjOn_le_maroPolicyObjOn {S : Set U} {x : X} {y : U → Y}
    (hS : S.Nonempty) (hfeas : ∀ u ∈ S, y u ∈ P.wsvFeasibleAt x u)
    (hbddInf : ∀ u ∈ S, ∀ i, BddBelow ((fun y' ↦ P.obj x y' u i) '' P.wsvFeasibleAt x u))
    (hbddSup : ∀ i, BddAbove ((fun u ↦ P.obj x (y u) u i) '' S)) :
    P.maroMinimaxObjOn S x ≤ P.maroPolicyObjOn S (x, y) := by
  intro i
  refine csSup_le (hS.image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact (csInf_le (hbddInf u hu i) ⟨y u, hfeas u hu, rfl⟩).trans
    (le_csSup (hbddSup i) ⟨u, hu, rfl⟩)

/-- When a single feasible recourse policy `y` simultaneously minimizes every criterion at every
scenario `u ∈ S`, `maroMinimaxObjOn` coincides with `maroPolicyObjOn`. -/
theorem maroMinimaxObjOn_eq_maroPolicyObjOn_of_common_min {S : Set U} {x : X} {y : U → Y}
    (hfeas : ∀ u ∈ S, y u ∈ P.wsvFeasibleAt x u)
    (hmin : ∀ u ∈ S, ∀ i, IsMinOn (fun y' ↦ P.obj x y' u i) (P.wsvFeasibleAt x u) (y u)) :
    P.maroMinimaxObjOn S x = P.maroPolicyObjOn S (x, y) := by
  funext i
  rw [maroMinimaxObjOn_def, maroPolicyObjOn_def]
  have himg :
      (fun u ↦ sInf ((fun y' ↦ P.obj x y' u i) '' P.wsvFeasibleAt x u)) '' S =
        (fun u ↦ P.obj x (y u) u i) '' S := by
    refine Set.image_congr fun u hu ↦ ?_
    have hleast :
        IsLeast ((fun y' ↦ P.obj x y' u i) '' P.wsvFeasibleAt x u) (P.obj x (y u) u i) := by
      refine ⟨⟨y u, hfeas u hu, rfl⟩, ?_⟩
      rintro _ ⟨y', hy', rfl⟩
      exact hmin u hu i hy'
    exact hleast.csInf_eq
  dsimp only
  rw [himg]

/-- Single-objective collapse (`[Unique ι]`): if every scenario `u ∈ S` admits a feasible recourse
minimizer `y u`, then `maroMinimaxObjOn` equals `maroPolicyObjOn`. -/
theorem maroMinimaxObjOn_eq_maroPolicyObjOn_of_unique [Unique ι] {S : Set U} {x : X}
    {y : U → Y} (hfeas : ∀ u ∈ S, y u ∈ P.wsvFeasibleAt x u)
    (hmin : ∀ u ∈ S, IsMinOn (fun y' ↦ P.obj x y' u default) (P.wsvFeasibleAt x u) (y u)) :
    P.maroMinimaxObjOn S x = P.maroPolicyObjOn S (x, y) :=
  P.maroMinimaxObjOn_eq_maroPolicyObjOn_of_common_min hfeas fun u hu i ↦
    Subsingleton.elim i default ▸ hmin u hu

/-- Feasibility of a parametric decision-rule ansatz `ansatz θ : U → Y` in
`maroPolicyFeasibleOn S`. -/
theorem ansatz_mem_maroPolicyFeasibleOn {Θ : Type*} (ansatz : Θ → U → Y) {S : Set U}
    {x : X} {θ : Θ} (hx : x ∈ P.hnvSet)
    (hfeas : ∀ u ∈ S, ansatz θ u ∈ P.wsvFeasibleAt x u) :
    (x, ansatz θ) ∈ P.maroPolicyFeasibleOn S := ⟨hx, hfeas⟩

/-- A feasible parametric decision-rule ansatz yields an upper bound on `maroMinimaxObjOn` and
produces a point in the continuous MARO upper image. -/
theorem maroMinimaxObjOn_le_maroPolicyObjOn_ansatz {Θ : Type*} (ansatz : Θ → U → Y)
    {S : Set U} {x : X} {θ : Θ} (hS : S.Nonempty)
    (hfeas : (x, ansatz θ) ∈ P.maroPolicyFeasibleOn S)
    (hbddInf : ∀ u ∈ S, ∀ i, BddBelow ((fun y' ↦ P.obj x y' u i) '' P.wsvFeasibleAt x u))
    (hbddSup : ∀ i, BddAbove ((fun u ↦ P.obj x (ansatz θ u) u i) '' S)) :
    P.maroMinimaxObjOn S x ≤ P.maroPolicyObjOn S (x, ansatz θ) ∧
      P.maroPolicyObjOn S (x, ansatz θ) ∈
        upperImage (P.maroPolicyFeasibleOn S) (P.maroPolicyObjOn S) :=
  ⟨P.maroMinimaxObjOn_le_maroPolicyObjOn hS hfeas.2 hbddInf hbddSup, mem_upperImage_of_mem hfeas⟩

/-- Specialization of `maroMinimaxObjOn_le_maroPolicyObjOn_ansatz` to an affine decision rule
`PaperLib.Optimization.affineDecisionRule z V` with `Y = n → ℝ` and `U = p → ℝ`. -/
theorem affineDecisionRule_maro_bound {n p : Type*} [Fintype p]
    (Q : AdjustableRobustProgram X (n → ℝ) (p → ℝ) ι κ)
    {S : Set (p → ℝ)} {x : X} {z : n → ℝ} {V : Matrix n p ℝ} (hS : S.Nonempty)
    (hfeas : (x, PaperLib.Optimization.affineDecisionRule z V) ∈ Q.maroPolicyFeasibleOn S)
    (hbddInf : ∀ u ∈ S, ∀ i,
      BddBelow ((fun y' ↦ Q.obj x y' u i) '' Q.wsvFeasibleAt x u))
    (hbddSup : ∀ i,
      BddAbove ((fun u ↦ Q.obj x (PaperLib.Optimization.affineDecisionRule z V u) u i) '' S)) :
    Q.maroMinimaxObjOn S x ≤
        Q.maroPolicyObjOn S (x, PaperLib.Optimization.affineDecisionRule z V) ∧
      Q.maroPolicyObjOn S (x, PaperLib.Optimization.affineDecisionRule z V) ∈
        upperImage (Q.maroPolicyFeasibleOn S) (Q.maroPolicyObjOn S) :=
  Q.maroMinimaxObjOn_le_maroPolicyObjOn_ansatz
    (fun θ : (n → ℝ) × Matrix n p ℝ ↦ PaperLib.Optimization.affineDecisionRule θ.1 θ.2)
    (θ := (z, V)) hS hfeas hbddInf hbddSup

/-- Pareto efficiency of a policy pair `(x, y)` for continuous MARO on `S : Set U`. -/
def IsMaroPolicyEfficient (S : Set U) (xy : X × (U → Y)) : Prop :=
  IsEfficient (P.maroPolicyFeasibleOn S) (P.maroPolicyObjOn S) xy

theorem isMaroPolicyEfficient_def (S : Set U) (xy : X × (U → Y)) :
    P.IsMaroPolicyEfficient S xy =
      IsEfficient (P.maroPolicyFeasibleOn S) (P.maroPolicyObjOn S) xy := by
  rfl

@[simp, grind =]
theorem isMaroPolicyEfficient_iff {P : AdjustableRobustProgram X Y U ι κ}
    {S : Set U} {xy : X × (U → Y)} :
    P.IsMaroPolicyEfficient S xy ↔
      IsEfficient (P.maroPolicyFeasibleOn S) (P.maroPolicyObjOn S) xy := by
  rfl

/-- Weak Pareto efficiency of a policy pair `(x, y)` for continuous MARO on `S : Set U`. -/
def IsMaroPolicyWeaklyEfficient (S : Set U) (xy : X × (U → Y)) : Prop :=
  IsWeaklyEfficient (P.maroPolicyFeasibleOn S) (P.maroPolicyObjOn S) xy

theorem isMaroPolicyWeaklyEfficient_def (S : Set U) (xy : X × (U → Y)) :
    P.IsMaroPolicyWeaklyEfficient S xy =
      IsWeaklyEfficient (P.maroPolicyFeasibleOn S) (P.maroPolicyObjOn S) xy := by
  rfl

@[simp, grind =]
theorem isMaroPolicyWeaklyEfficient_iff {P : AdjustableRobustProgram X Y U ι κ}
    {S : Set U} {xy : X × (U → Y)} :
    P.IsMaroPolicyWeaklyEfficient S xy ↔
      IsWeaklyEfficient (P.maroPolicyFeasibleOn S) (P.maroPolicyObjOn S) xy := by
  rfl

/-! ### Discretized replicated MARO (policy and tuple representations) -/

/-- Feasible set of the replicated MARO problem on a finite scenario set `S : Finset U`. -/
def replicatedFeasible (S : Finset U) : Set (X × (U → Y)) :=
  P.maroPolicyFeasibleOn (S : Set U)

theorem replicatedFeasible_def (S : Finset U) :
    P.replicatedFeasible S = P.maroPolicyFeasibleOn (S : Set U) := by
  rfl

@[simp, grind =]
theorem mem_replicatedFeasible_iff {P : AdjustableRobustProgram X Y U ι κ}
    {S : Finset U} {xy : X × (U → Y)} :
    xy ∈ P.replicatedFeasible S ↔
      xy.1 ∈ P.hnvSet ∧ ∀ u ∈ S, xy.2 u ∈ P.wsvFeasibleAt xy.1 u := by
  rfl

/-- Worst-case objective vector `i ↦ max_{u ∈ S} P.obj x (y u) u i` of the discretized
replicated MARO problem on a nonempty finite scenario set `S : Finset U`. -/
def replicatedObj (S : Finset U) (hS : S.Nonempty) (xy : X × (U → Y)) (i : ι) : ℝ :=
  S.sup' hS (fun u ↦ P.obj xy.1 (xy.2 u) u i)

theorem replicatedObj_def (S : Finset U) (hS : S.Nonempty) (xy : X × (U → Y)) :
    P.replicatedObj S hS xy = fun i ↦ S.sup' hS (fun u ↦ P.obj xy.1 (xy.2 u) u i) := by
  rfl

@[simp, grind =]
theorem replicatedObj_apply (S : Finset U) (hS : S.Nonempty) (xy : X × (U → Y)) (i : ι) :
    P.replicatedObj S hS xy i = S.sup' hS (fun u ↦ P.obj xy.1 (xy.2 u) u i) := by
  rfl

/-- Every scenario `u ∈ S` lower-bounds the replicated objective coordinatewise. -/
theorem le_replicatedObj {S : Finset U} (hS : S.Nonempty) {u : U} (hu : u ∈ S)
    (xy : X × (U → Y)) (i : ι) :
    P.obj xy.1 (xy.2 u) u i ≤ P.replicatedObj S hS xy i :=
  Finset.le_sup' (fun v ↦ P.obj xy.1 (xy.2 v) v i) hu

/-- Upper-bound characterization of `replicatedObj` over all scenarios `u ∈ S`. -/
theorem replicatedObj_le_iff {S : Finset U} (hS : S.Nonempty) {xy : X × (U → Y)}
    {i : ι} {t : ℝ} :
    P.replicatedObj S hS xy i ≤ t ↔ ∀ u ∈ S, P.obj xy.1 (xy.2 u) u i ≤ t := by
  rw [replicatedObj_apply]
  exact Finset.sup'_le_iff hS (fun u ↦ P.obj xy.1 (xy.2 u) u i)

/-- On a singleton scenario set `{u}`, `replicatedObj` reduces to the scenario objective at `u`. -/
@[simp]
theorem replicatedObj_singleton (u : U) (hS : ({u} : Finset U).Nonempty) (xy : X × (U → Y)) :
    P.replicatedObj {u} hS xy = P.obj xy.1 (xy.2 u) u := by
  funext i
  rw [replicatedObj_apply]
  exact Finset.sup'_singleton (f := fun v ↦ P.obj xy.1 (xy.2 v) v i)

/-- On a nonempty finite scenario set `S`, `replicatedObj` coincides with `maroPolicyObjOn`. -/
theorem replicatedObj_eq_maroPolicyObjOn {S : Finset U} (hS : S.Nonempty) (xy : X × (U → Y)) :
    P.replicatedObj S hS xy = P.maroPolicyObjOn (S : Set U) xy := by
  funext i
  rw [replicatedObj_apply, maroPolicyObjOn_def]
  obtain ⟨u₀, hu₀, hmax⟩ := Finset.exists_mem_eq_sup' hS (fun u ↦ P.obj xy.1 (xy.2 u) u i)
  have hgreatest :
      IsGreatest ((fun u ↦ P.obj xy.1 (xy.2 u) u i) '' (S : Set U))
        (S.sup' hS (fun u ↦ P.obj xy.1 (xy.2 u) u i)) := by
    refine ⟨⟨u₀, hu₀, hmax.symm⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact Finset.le_sup' (fun v ↦ P.obj xy.1 (xy.2 v) v i) hu
  exact hgreatest.csSup_eq.symm

/-- Pareto efficiency of `(x, y)` for the discretized replicated MARO problem on `S`. -/
def IsReplicatedEfficient (S : Finset U) (hS : S.Nonempty) (xy : X × (U → Y)) : Prop :=
  IsEfficient (P.replicatedFeasible S) (P.replicatedObj S hS) xy

theorem isReplicatedEfficient_def (S : Finset U) (hS : S.Nonempty) (xy : X × (U → Y)) :
    P.IsReplicatedEfficient S hS xy =
      IsEfficient (P.replicatedFeasible S) (P.replicatedObj S hS) xy := by
  rfl

@[simp, grind =]
theorem isReplicatedEfficient_iff {P : AdjustableRobustProgram X Y U ι κ}
    {S : Finset U} {hS : S.Nonempty} {xy : X × (U → Y)} :
    P.IsReplicatedEfficient S hS xy ↔
      IsEfficient (P.replicatedFeasible S) (P.replicatedObj S hS) xy := by
  rfl

/-- Weak Pareto efficiency of `(x, y)` for the discretized replicated MARO problem on `S`. -/
def IsReplicatedWeaklyEfficient (S : Finset U) (hS : S.Nonempty) (xy : X × (U → Y)) : Prop :=
  IsWeaklyEfficient (P.replicatedFeasible S) (P.replicatedObj S hS) xy

theorem isReplicatedWeaklyEfficient_def (S : Finset U) (hS : S.Nonempty) (xy : X × (U → Y)) :
    P.IsReplicatedWeaklyEfficient S hS xy =
      IsWeaklyEfficient (P.replicatedFeasible S) (P.replicatedObj S hS) xy := by
  rfl

@[simp, grind =]
theorem isReplicatedWeaklyEfficient_iff {P : AdjustableRobustProgram X Y U ι κ}
    {S : Finset U} {hS : S.Nonempty} {xy : X × (U → Y)} :
    P.IsReplicatedWeaklyEfficient S hS xy ↔
      IsWeaklyEfficient (P.replicatedFeasible S) (P.replicatedObj S hS) xy := by
  rfl

/-- Finite-tuple feasible set `X × (↥S → Y)` for replicated MARO on `S : Finset U`. -/
def replicatedTupleFeasible (S : Finset U) : Set (X × (↥S → Y)) :=
  {xy | xy.1 ∈ P.hnvSet ∧ ∀ u : S, xy.2 u ∈ P.wsvFeasibleAt xy.1 u.1}

theorem replicatedTupleFeasible_def (S : Finset U) :
    P.replicatedTupleFeasible S =
      {xy | xy.1 ∈ P.hnvSet ∧ ∀ u : S, xy.2 u ∈ P.wsvFeasibleAt xy.1 u.1} := by
  rfl

@[simp, grind =]
theorem mem_replicatedTupleFeasible_iff {P : AdjustableRobustProgram X Y U ι κ}
    {S : Finset U} {xy : X × (↥S → Y)} :
    xy ∈ P.replicatedTupleFeasible S ↔
      xy.1 ∈ P.hnvSet ∧ ∀ u : S, xy.2 u ∈ P.wsvFeasibleAt xy.1 u.1 := by
  rfl

/-- Worst-case objective on the finite-tuple representation `X × (↥S → Y)`. -/
def replicatedTupleObj (S : Finset U) (hS : S.Nonempty) (xy : X × (↥S → Y)) (i : ι) : ℝ :=
  S.attach.sup' (Finset.attach_nonempty_iff.mpr hS) (fun u ↦ P.obj xy.1 (xy.2 u) u.1 i)

theorem replicatedTupleObj_def (S : Finset U) (hS : S.Nonempty) (xy : X × (↥S → Y)) :
    P.replicatedTupleObj S hS xy =
      fun i ↦ S.attach.sup' (Finset.attach_nonempty_iff.mpr hS)
        (fun u ↦ P.obj xy.1 (xy.2 u) u.1 i) := by
  rfl

@[simp, grind =]
theorem replicatedTupleObj_apply (S : Finset U) (hS : S.Nonempty)
    (xy : X × (↥S → Y)) (i : ι) :
    P.replicatedTupleObj S hS xy i =
      S.attach.sup' (Finset.attach_nonempty_iff.mpr hS)
        (fun u ↦ P.obj xy.1 (xy.2 u) u.1 i) := by
  rfl

/-- Restriction of a policy pair `(x, y) : X × (U → Y)` to a scenario tuple in `X × (↥S → Y)`. -/
def restrictToTuple (S : Finset U) (xy : X × (U → Y)) : X × (↥S → Y) :=
  (xy.1, fun u ↦ xy.2 u.1)

@[simp, grind =]
theorem restrictToTuple_apply (S : Finset U) (xy : X × (U → Y)) :
    restrictToTuple S xy = (xy.1, fun u ↦ xy.2 u.1) := by
  rfl

/-- A policy pair belongs to `replicatedFeasible S` if and only if its tuple restriction belongs
to `replicatedTupleFeasible S`. -/
theorem restrictToTuple_mem_iff {S : Finset U} {xy : X × (U → Y)} :
    restrictToTuple S xy ∈ P.replicatedTupleFeasible S ↔ xy ∈ P.replicatedFeasible S := by
  simp only [mem_replicatedTupleFeasible_iff, mem_replicatedFeasible_iff, restrictToTuple_apply,
    Subtype.forall]

/-- The tuple objective evaluated on `restrictToTuple S xy` equals `replicatedObj S hS xy`. -/
theorem replicatedTupleObj_restrictToTuple {S : Finset U} (hS : S.Nonempty)
    (xy : X × (U → Y)) :
    P.replicatedTupleObj S hS (restrictToTuple S xy) = P.replicatedObj S hS xy := by
  funext i
  rw [replicatedTupleObj_apply, replicatedObj_apply]
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]
    intro u _
    exact Finset.le_sup' (fun v ↦ P.obj xy.1 (xy.2 v) v i) u.2
  · rw [Finset.sup'_le_iff]
    intro u hu
    exact Finset.le_sup' (f := fun v : ↥S ↦ P.obj xy.1 (xy.2 v.1) v.1 i)
      (Finset.mem_attach S ⟨u, hu⟩)

/-- Pareto efficiency in the policy representation `X × (U → Y)` is equivalent to Pareto
efficiency of the restricted tuple in `X × (↥S → Y)`. -/
theorem isReplicatedEfficient_iff_tuple {S : Finset U} (hS : S.Nonempty) {xy : X × (U → Y)} :
    P.IsReplicatedEfficient S hS xy ↔
      IsEfficient (P.replicatedTupleFeasible S) (P.replicatedTupleObj S hS)
        (restrictToTuple S xy) := by
  have hpre : P.replicatedFeasible S = restrictToTuple S ⁻¹' P.replicatedTupleFeasible S := by
    ext z
    exact (P.restrictToTuple_mem_iff).symm
  have hcomp : P.replicatedObj S hS = P.replicatedTupleObj S hS ∘ restrictToTuple S := by
    funext z
    exact (P.replicatedTupleObj_restrictToTuple hS z).symm
  have hrange : P.replicatedTupleFeasible S ⊆ Set.range (restrictToTuple S) := by
    classical
    rintro ⟨x, y⟩ _
    obtain ⟨u₀, hu₀⟩ := hS
    refine ⟨(x, fun u ↦ if h : u ∈ S then y ⟨u, h⟩ else y ⟨u₀, hu₀⟩), ?_⟩
    exact Prod.ext rfl (funext fun ⟨u, hu⟩ ↦ by simp)
  rw [isReplicatedEfficient_iff, hpre, hcomp]
  exact isEfficient_preimage_iff hrange

/-- Enlarging the finite scenario set cannot decrease `replicatedObj`. -/
theorem replicatedObj_mono_set {S₁ S₂ : Finset U} (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty)
    (hsub : S₁ ⊆ S₂) (xy : X × (U → Y)) :
    P.replicatedObj S₁ hS₁ xy ≤ P.replicatedObj S₂ hS₂ xy := fun i ↦
  Finset.sup'_mono (fun u ↦ P.obj xy.1 (xy.2 u) u i) hsub hS₁

/-- For any finite subset `S ⊆ T`, `replicatedObj S` lower-bounds `maroPolicyObjOn T`. -/
theorem replicatedObj_le_maroPolicyObjOn {S : Finset U} {T : Set U} (hS : S.Nonempty)
    (hsub : (S : Set U) ⊆ T) {xy : X × (U → Y)}
    (hbdd : ∀ i, BddAbove ((fun u ↦ P.obj xy.1 (xy.2 u) u i) '' T)) :
    P.replicatedObj S hS xy ≤ P.maroPolicyObjOn T xy := by
  rw [P.replicatedObj_eq_maroPolicyObjOn hS]
  exact P.maroPolicyObjOn_mono_set (Finset.coe_nonempty.mpr hS) hsub hbdd

/-- For every `u ∈ S`, the scenario objective at `(x, y u)` lower-bounds `replicatedObj S`. -/
theorem scenarioObj_le_replicatedObj {S : Finset U} (hS : S.Nonempty) {u : U} (hu : u ∈ S)
    (xy : X × (U → Y)) :
    P.scenarioObj u (xy.1, xy.2 u) ≤ P.replicatedObj S hS xy := fun i ↦
  P.le_replicatedObj hS hu xy i

/-- For any replicated-feasible policy `xy` on `S` and any `u ∈ S`, the replicated objective
belongs to the upper image of the scenario-specific problem at `u`. -/
theorem replicatedObj_mem_upperImage_scenario {S : Finset U} (hS : S.Nonempty)
    {u : U} (hu : u ∈ S) {xy : X × (U → Y)} (hfeas : xy ∈ P.replicatedFeasible S) :
    P.replicatedObj S hS xy ∈ upperImage (P.scenarioFeasibleSet u) (P.scenarioObj u) :=
  ⟨(xy.1, xy.2 u), ⟨hfeas.1, (hfeas.2 u hu).1, (hfeas.2 u hu).2⟩,
    fun i ↦ P.scenarioObj_le_replicatedObj hS hu xy i⟩

/-- In the single-objective regime `[Unique ι]`, any scenario-efficient solution at `u ∈ S`
lower-bounds the replicated objective of every replicated-feasible policy. -/
theorem scenario_obj_le_replicatedObj_of_unique [Unique ι] {S : Finset U} (hS : S.Nonempty)
    {u : U} (hu : u ∈ S) {xyStar : X × Y} (hmin : P.IsScenarioEfficient u xyStar)
    {xy : X × (U → Y)} (hfeas : xy ∈ P.replicatedFeasible S) :
    P.scenarioObj u xyStar ≤ P.replicatedObj S hS xy := by
  have hmin0 : IsMinOn (fun z ↦ P.scenarioObj u z default) (P.scenarioFeasibleSet u) xyStar :=
    (isEfficient_iff_mem_and_isMinOn_unique.mp hmin).2
  have hmem : (xy.1, xy.2 u) ∈ P.scenarioFeasibleSet u :=
    ⟨hfeas.1, (hfeas.2 u hu).1, (hfeas.2 u hu).2⟩
  intro i
  rw [Subsingleton.elim i default]
  exact (hmin0 hmem).trans (P.scenarioObj_le_replicatedObj hS hu xy default)

/-! ### Non-adjustable robust optimization (MRO) embedding -/

/-- Non-adjustable (static) robust feasible set on `S : Set U`: a single wait-and-see vector `y`
must remain feasible across all `u ∈ S`. -/
def mroFeasibleOn (S : Set U) : Set (X × Y) :=
  {xy | xy.1 ∈ P.hnvSet ∧ ∀ u ∈ S, xy.2 ∈ P.wsvFeasibleAt xy.1 u}

theorem mroFeasibleOn_def (S : Set U) :
    P.mroFeasibleOn S =
      {xy | xy.1 ∈ P.hnvSet ∧ ∀ u ∈ S, xy.2 ∈ P.wsvFeasibleAt xy.1 u} := by
  rfl

@[simp, grind =]
theorem mem_mroFeasibleOn_iff {P : AdjustableRobustProgram X Y U ι κ}
    {S : Set U} {xy : X × Y} :
    xy ∈ P.mroFeasibleOn S ↔
      xy.1 ∈ P.hnvSet ∧ ∀ u ∈ S, xy.2 ∈ P.wsvFeasibleAt xy.1 u := by
  rfl

/-- Worst-case objective `i ↦ max_{u ∈ S} P.obj x y u i` of a static MRO decision `(x, y)` over
a nonempty finite scenario set `S : Finset U`. -/
def mroReplicatedObj (S : Finset U) (hS : S.Nonempty) (xy : X × Y) (i : ι) : ℝ :=
  S.sup' hS (fun u ↦ P.obj xy.1 xy.2 u i)

theorem mroReplicatedObj_def (S : Finset U) (hS : S.Nonempty) (xy : X × Y) :
    P.mroReplicatedObj S hS xy = fun i ↦ S.sup' hS (fun u ↦ P.obj xy.1 xy.2 u i) := by
  rfl

@[simp, grind =]
theorem mroReplicatedObj_apply (S : Finset U) (hS : S.Nonempty) (xy : X × Y) (i : ι) :
    P.mroReplicatedObj S hS xy i = S.sup' hS (fun u ↦ P.obj xy.1 xy.2 u i) := by
  rfl

/-- On a singleton scenario set `{u}`, `mroReplicatedObj` equals `P.obj x y u`. -/
@[simp]
theorem mroReplicatedObj_singleton (u : U) (hS : ({u} : Finset U).Nonempty) (xy : X × Y) :
    P.mroReplicatedObj {u} hS xy = P.obj xy.1 xy.2 u := by
  funext i
  rw [mroReplicatedObj_apply]
  exact Finset.sup'_singleton (f := fun v ↦ P.obj xy.1 xy.2 v i)

/-- Canonical embedding of a static MRO pair `(x, y)` into MARO policies via the constant recourse
policy `u ↦ y`. -/
def mroToMaro (xy : X × Y) : X × (U → Y) :=
  (xy.1, fun _ ↦ xy.2)

@[simp, grind =]
theorem mroToMaro_apply (xy : X × Y) :
    mroToMaro (U := U) xy = (xy.1, fun _ ↦ xy.2) := by
  rfl

/-- Every static MRO-feasible pair embeds into a MARO-feasible constant policy. -/
theorem mroToMaro_mem_maroPolicyFeasibleOn {S : Set U} {xy : X × Y}
    (hxy : xy ∈ P.mroFeasibleOn S) :
    mroToMaro xy ∈ P.maroPolicyFeasibleOn S := hxy

/-- A constant policy `mroToMaro xy` is MARO-feasible on `S` if and only if `xy` is MRO-feasible
on `S`. -/
theorem mroToMaro_mem_maroPolicyFeasibleOn_iff {S : Set U} {xy : X × Y} :
    mroToMaro xy ∈ P.maroPolicyFeasibleOn S ↔ xy ∈ P.mroFeasibleOn S := by
  rfl

/-- Evaluating `replicatedObj` on a constant policy `mroToMaro xy` reproduces
`mroReplicatedObj`. -/
theorem replicatedObj_mroToMaro {S : Finset U} (hS : S.Nonempty) (xy : X × Y) :
    P.replicatedObj S hS (mroToMaro xy) = P.mroReplicatedObj S hS xy := by
  rfl

/-- The upper image of static MRO on `S` is contained in the upper image of adjustable replicated
MARO on `S`. -/
theorem upperImage_mro_subset_maro {S : Finset U} (hS : S.Nonempty) :
    upperImage (P.mroFeasibleOn (S : Set U)) (P.mroReplicatedObj S hS) ⊆
      upperImage (P.replicatedFeasible S) (P.replicatedObj S hS) := by
  rintro z ⟨xy, hxy, hle⟩
  exact ⟨mroToMaro xy, P.mroToMaro_mem_maroPolicyFeasibleOn hxy, fun i ↦ by
    rw [P.replicatedObj_mroToMaro hS]; exact hle i⟩

/-! ### Here-and-now-only criteria -/

/-- Criterion `i : ι` is here-and-now-only if `P.obj x y u i` depends solely on `x`, independent
of the recourse decision `y` and scenario `u`. -/
def IsHnvOnlyCriterion (i : ι) : Prop :=
  ∀ x y₁ y₂ u₁ u₂, P.obj x y₁ u₁ i = P.obj x y₂ u₂ i

theorem isHnvOnlyCriterion_def (i : ι) :
    P.IsHnvOnlyCriterion i = (∀ x y₁ y₂ u₁ u₂, P.obj x y₁ u₁ i = P.obj x y₂ u₂ i) := by
  rfl

@[simp, grind =]
theorem isHnvOnlyCriterion_iff {P : AdjustableRobustProgram X Y U ι κ} {i : ι} :
    P.IsHnvOnlyCriterion i ↔ ∀ x y₁ y₂ u₁ u₂, P.obj x y₁ u₁ i = P.obj x y₂ u₂ i := by
  rfl

/-- For a here-and-now-only criterion `i`, the replicated objective is invariant with respect to
the scenario set `S` and recourse policy. -/
theorem replicatedObj_eq_of_isHnvOnly {i : ι} (h : P.IsHnvOnlyCriterion i)
    {S : Finset U} (hS : S.Nonempty) (xy : X × (U → Y)) (y₀ : Y) (u₀ : U) :
    P.replicatedObj S hS xy i = P.obj xy.1 y₀ u₀ i := by
  rw [replicatedObj_apply]
  have hconst : ∀ u ∈ S, P.obj xy.1 (xy.2 u) u i = P.obj xy.1 y₀ u₀ i :=
    fun u _ ↦ h xy.1 (xy.2 u) y₀ u u₀
  rw [Finset.sup'_congr hS rfl hconst, Finset.sup'_const]

end AdjustableRobustProgram

end ProgramDef

end Multiobjective

/-! ### Reference box and ellipsoid scenario discretizations -/

namespace Optimization

open PaperLib.Optimization
open scoped Matrix MatrixOrder

section BoxRefDiscretization

variable {p : Type*}

/-- Reference 3-level box discretization `{u | ∀ k, u k ∈ {L k, (L k + U k) / 2, U k}}`
consisting of all corners, edge midpoints, face centers, and the center of the box `[L, U]`. -/
def boxRefDiscretization (L U : p → ℝ) : Set (p → ℝ) :=
  {u | ∀ k, u k = L k ∨ u k = (L k + U k) / 2 ∨ u k = U k}

theorem boxRefDiscretization_def (L U : p → ℝ) :
    boxRefDiscretization L U =
      {u | ∀ k, u k = L k ∨ u k = (L k + U k) / 2 ∨ u k = U k} := by
  rfl

@[simp, grind =]
theorem mem_boxRefDiscretization_iff {L U u : p → ℝ} :
    u ∈ boxRefDiscretization L U ↔
      ∀ k, u k = L k ∨ u k = (L k + U k) / 2 ∨ u k = U k := by
  rfl

/-- The box midpoint `k ↦ (L k + U k) / 2` belongs to `boxRefDiscretization L U`. -/
theorem midpoint_mem_boxRefDiscretization (L U : p → ℝ) :
    (fun k ↦ (L k + U k) / 2) ∈ boxRefDiscretization L U :=
  fun _ ↦ Or.inr (Or.inl rfl)

/-- Whenever `L k ≤ U k` coordinatewise, `boxRefDiscretization L U` is contained in
`boxUncertaintySet L U`. -/
theorem boxRefDiscretization_subset_boxUncertaintySet {L U : p → ℝ} (hLU : ∀ k, L k ≤ U k) :
    boxRefDiscretization L U ⊆ boxUncertaintySet L U := by
  intro u hu k
  rcases hu k with h | h | h <;> rw [h]
  · exact ⟨le_rfl, hLU k⟩
  · constructor <;> linarith [hLU k]
  · exact ⟨hLU k, le_rfl⟩

end BoxRefDiscretization

section EllipsoidRefDiscretization

variable {p : Type*} [Fintype p] [DecidableEq p]

/-- Reference discretization of `ellipsoidUncertaintySet μ S ρ` containing the center `μ`,
coordinate piercing points `μ + CFC.sqrt S *ᵥ Pi.single k (±ρ)`, and space-diagonal piercing
points `μ + (ρ / √|p|) • (CFC.sqrt S *ᵥ σ)` for sign vectors `σ ∈ {±1}^p`. -/
noncomputable def ellipsoidRefDiscretization (μ : p → ℝ) (S : Matrix p p ℝ) (ρ : ℝ) :
    Set (p → ℝ) :=
  {u | u = μ ∨
    (∃ (k : p) (s : ℝ), (s = ρ ∨ s = -ρ) ∧ u = μ + CFC.sqrt S *ᵥ Pi.single k s) ∨
    (∃ σ : p → ℝ, (∀ k, σ k = 1 ∨ σ k = -1) ∧
      u = μ + (ρ / Real.sqrt (Fintype.card p : ℝ)) • (CFC.sqrt S *ᵥ σ))}

theorem ellipsoidRefDiscretization_def (μ : p → ℝ) (S : Matrix p p ℝ) (ρ : ℝ) :
    ellipsoidRefDiscretization μ S ρ =
      {u | u = μ ∨
        (∃ (k : p) (s : ℝ), (s = ρ ∨ s = -ρ) ∧ u = μ + CFC.sqrt S *ᵥ Pi.single k s) ∨
        (∃ σ : p → ℝ, (∀ k, σ k = 1 ∨ σ k = -1) ∧
          u = μ + (ρ / Real.sqrt (Fintype.card p : ℝ)) • (CFC.sqrt S *ᵥ σ))} := by
  rfl

@[simp, grind =]
theorem mem_ellipsoidRefDiscretization_iff {μ : p → ℝ} {S : Matrix p p ℝ} {ρ : ℝ}
    {u : p → ℝ} :
    u ∈ ellipsoidRefDiscretization μ S ρ ↔
      u = μ ∨
        (∃ (k : p) (s : ℝ), (s = ρ ∨ s = -ρ) ∧ u = μ + CFC.sqrt S *ᵥ Pi.single k s) ∨
        (∃ σ : p → ℝ, (∀ k, σ k = 1 ∨ σ k = -1) ∧
          u = μ + (ρ / Real.sqrt (Fintype.card p : ℝ)) • (CFC.sqrt S *ᵥ σ)) := by
  rfl

/-- The ellipsoid center `μ` always belongs to `ellipsoidRefDiscretization μ S ρ`. -/
theorem center_mem_ellipsoidRefDiscretization (μ : p → ℝ) (S : Matrix p p ℝ) (ρ : ℝ) :
    μ ∈ ellipsoidRefDiscretization μ S ρ := Or.inl rfl

private lemma norm_toLp_two_single_le {k : p} {s ρ : ℝ} (hs : s = ρ ∨ s = -ρ) (hρ : 0 ≤ ρ) :
    ‖WithLp.toLp 2 (Pi.single k s : p → ℝ)‖ ≤ ρ := by
  rw [PiLp.norm_eq_of_L2]
  have hsum :
      ∑ j : p, ‖(Pi.single k s : p → ℝ) j‖ ^ 2 = ρ ^ 2 := by
    rw [Finset.sum_eq_single k]
    · simp only [Pi.single_eq_same, Real.norm_eq_abs, sq_abs]
      rcases hs with rfl | rfl <;> ring
    · intro j _ hjk
      simp [Pi.single_eq_of_ne hjk]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [hsum, Real.sqrt_sq hρ]

omit [DecidableEq p] in
private lemma norm_toLp_two_diag_le {σ : p → ℝ} (hσ : ∀ k, σ k = 1 ∨ σ k = -1) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    ‖WithLp.toLp 2 ((ρ / Real.sqrt (Fintype.card p : ℝ)) • σ)‖ ≤ ρ := by
  by_cases hp : Fintype.card p = 0
  · simp [hp, hρ]
  · have hcard_pos : (0 : ℝ) < (Fintype.card p : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
    rw [PiLp.norm_eq_of_L2]
    have hterm : ∀ k : p,
        ‖((ρ / Real.sqrt (Fintype.card p : ℝ)) • σ) k‖ ^ 2 =
          ρ ^ 2 / (Fintype.card p : ℝ) := by
      intro k
      simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      have hsq : σ k ^ 2 = 1 := by rcases hσ k with h | h <;> rw [h] <;> norm_num
      rw [mul_pow, hsq, mul_one, div_pow, Real.sq_sqrt hcard_pos.le]
    have hsum :
        ∑ k : p, ‖((ρ / Real.sqrt (Fintype.card p : ℝ)) • σ) k‖ ^ 2 = ρ ^ 2 := by
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_div_cancel₀ _ hcard_pos.ne']
    rw [hsum, Real.sqrt_sq hρ]

/-- For a positive-definite shape matrix `S` and nonnegative radius `ρ`,
`ellipsoidRefDiscretization μ S ρ` is contained in `ellipsoidUncertaintySet μ S ρ`. -/
theorem ellipsoidRefDiscretization_subset_ellipsoidUncertaintySet {μ : p → ℝ}
    {S : Matrix p p ℝ} (hS : S.PosDef) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ellipsoidRefDiscretization μ S ρ ⊆ ellipsoidUncertaintySet μ S ρ := by
  intro u hu
  rw [mem_ellipsoidUncertaintySet_iff_exists_l2Ball hS]
  rcases hu with rfl | ⟨k, s, hs, rfl⟩ | ⟨σ, hσ, rfl⟩
  · exact ⟨0, by simp [hρ], by simp⟩
  · exact ⟨Pi.single k s, norm_toLp_two_single_le hs hρ, rfl⟩
  · refine ⟨(ρ / Real.sqrt (Fintype.card p : ℝ)) • σ, norm_toLp_two_diag_le hσ hρ, ?_⟩
    rw [Matrix.mulVec_smul]

end EllipsoidRefDiscretization

end Optimization
