module

public import PaperLib.Optimization.Benders.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

import Mathlib.Tactic.Linarith

/-!
# Finite Bilevel Min-Max Network Interdiction and Partial-Information C&CG

Reusable optimization infrastructure over `ℝ` for finite bilevel min-max problems (such as
network interdiction and defender-recourse models) solved by partial-information column-and-
constraint generation (C&CG):

1. **Finite bilevel min-max formulation**: for a finite upper-level decision space `Y`, finite
   response universe `R`, feasible response family `Z : Y → Set R`, and objective evaluation
   `val : Y → R → ℝ`, defines the lower-level optimal response value
   `defenderValue val Z y = sSup ((fun z ↦ val y z) '' Z y)` and the upper-level optimal value
   `bilevelOptValue val Z = sInf (Set.range (defenderValue val Z))`, together with finite-set
   attainment theorems (`exists_mem_defenderValue_eq`, `exists_isMaxOn_defenderValue`,
   `exists_isMinOn_bilevelOptValue`).
2. **Partial-information cut families, lower bounds, and split feasibility**: given an admissible
   activated sub-plan relation `Allows : Y → R → R → Prop`, defines validity
   (`IsPartialInfoValid`), self-tightness (`IsPartialInfoTight`), the projected optimality cut
   `partialInfoCut val Allows y k`, the master recourse envelope
   `masterVal val Allows K hK y = K.sup' hK (partialInfoCut val Allows y)`, and the master lower
   bound `partialInfoMasterBound val Allows K hK`, proving lower-bounding of `defenderValue` and
   `bilevelOptValue`, monotonicity under cut-pool enlargement (`K₁ ⊆ K₂`), and split
   `y`-independent / `y`-forcing feasibility and monotone sub-plan (`w ≤ z_k`) criteria
   (`splitFeasible`, `mem_split_of_mem_indep_of_forcing`, `mem_split_of_le_of_forcing`,
   `isPartialInfoValid_of_split_subplan`, `isPartialInfoTight_of_monotone_subplan`,
   `isPartialInfoValid_and_tight_of_projection`).
3. **Partial-information C&CG convergence and finite termination**: defines `IsCCGStep` and
   `IsCCGIteration` using `PaperLib.Optimization.bendersUpperBoundUpdate` from
   `PaperLib.Optimization.Benders.Basic`, proving lower-bound monotonicity, upper-bound
   antitonicity, the bound sandwich `L n ≤ bilevelOptValue val Z ≤ U n` (`ccg_bounds_sandwich`),
   absolute and relative $\varepsilon$-optimality guarantees
   (`partialInfo_ccg_eps_optimal_of_gap_le`, `ccg_eps_optimal_of_relativeOptimalityGap_le` via
   `Optimization.relativeOptimalityGap`), non-repetition of suboptimal defender responses
   termination within `Fintype.card R + 1` iterations (`ccg_exact_termination`,
   `ccg_finite_termination`), and universal trajectory existence (`exists_isCCGIteration`).
4. **Non-vacuity and sharpness witnesses**: a concrete `Bool × Bool` interdiction instance with
   strictly positive initial gap `L 0 < bilevelOptValue < U 0` that converges to exact optimality
   `L 1 = U 1 = bilevelOptValue` in one step (`exists_bool_ccg_one_step_exact`), and a sharpness
   counterexample showing that dropping `IsPartialInfoValid` breaks
   `partialInfoMasterBound ≤ bilevelOptValue` even under nonemptiness and `IsPartialInfoTight`
   (`exists_bool_invalid_partialInfo_bound_fails`).

## Main declarations

- **Bilevel min-max values & attainment**: `defenderValue`, `defenderValue_def`,
  `defenderValue_apply`, `le_defenderValue`, `defenderValue_le`, `exists_mem_defenderValue_eq`,
  `exists_isMaxOn_defenderValue`, `bilevelOptValue`, `bilevelOptValue_def`,
  `bilevelOptValue_apply`, `bilevelOptValue_le`, `le_bilevelOptValue`,
  `exists_isMinOn_bilevelOptValue`.
- **Partial-information cuts & split feasibility**: `IsPartialInfoValid`,
  `isPartialInfoValid_def`, `isPartialInfoValid_iff`, `IsPartialInfoTight`,
  `isPartialInfoTight_def`, `isPartialInfoTight_iff`, `partialInfoCut`, `partialInfoCut_def`,
  `partialInfoCut_apply`, `partialInfoCut_le_of_allows`, `le_partialInfoCut_of_mem`,
  `partialInfoCut_le_defenderValue`, `partialInfoCut_eq_defenderValue_of_isMax`, `masterVal`,
  `masterVal_def`, `masterVal_apply`, `le_masterVal`, `masterVal_le_iff`,
  `masterVal_le_defenderValue`, `masterVal_mono`, `partialInfoMasterBound`,
  `partialInfoMasterBound_def`, `partialInfoMasterBound_apply`, `partialInfoMasterBound_le`,
  `le_partialInfoMasterBound`, `exists_isMinOn_partialInfoMasterBound`,
  `partialInfoMasterBound_le_bilevelOptValue`, `partialInfoMasterBound_mono`, `splitFeasible`,
  `splitFeasible_def`, `mem_splitFeasible_iff`, `mem_split_of_mem_indep_of_forcing`,
  `mem_split_of_le_of_forcing`, `isPartialInfoValid_of_split_subplan`,
  `isPartialInfoTight_of_monotone_subplan`, `isPartialInfoValid_and_tight_of_projection`.
- **C&CG algorithm & finite termination**: `IsCCGStep`, `isCCGStep_def`, `isCCGStep_iff`,
  `IsCCGIteration`, `isCCGIteration_def`, `isCCGIteration_iff`, `IsCCGIteration.nonempty`,
  `IsCCGIteration.subset_succ`, `ccg_lowerBound_mono`, `ccg_upperBound_anti`,
  `ccg_bounds_sandwich`, `partialInfo_ccg_eps_optimal_of_gap_le`,
  `ccg_eps_optimal_of_subproblem_gap_le`, `ccg_eps_optimal_of_relativeOptimalityGap_le`,
  `ccg_relativeOptimalityGap_antitone`, `ccg_new_plan_not_mem`, `ccg_exact_termination`,
  `ccg_finite_termination`, `exists_isCCGIteration`.
- **Non-vacuity & sharpness witnesses**: `exists_bool_ccg_one_step_exact`,
  `exists_bool_invalid_partialInfo_bound_fails`.
-/

public section

namespace Optimization.NetworkInterdiction

open PaperLib.Optimization (bendersUpperBoundUpdate bendersUpperBoundUpdate_apply
  eps_optimal_of_relativeOptimalityGap_le)

/-! ### 1. Finite bilevel min-max formulation -/

section BilevelMinMax

variable {Y R : Type*}

/-- Optimal lower-level (defender) objective value `sSup ((fun z ↦ val y z) '' Z y)` at fixed
upper-level decision `y`. -/
noncomputable def defenderValue (val : Y → R → ℝ) (Z : Y → Set R) (y : Y) : ℝ :=
  sSup ((fun z ↦ val y z) '' Z y)

lemma defenderValue_def (val : Y → R → ℝ) (Z : Y → Set R) (y : Y) :
    defenderValue val Z y = sSup ((fun z ↦ val y z) '' Z y) := by rfl

@[simp, grind =] lemma defenderValue_apply (val : Y → R → ℝ) (Z : Y → Set R) (y : Y) :
    defenderValue val Z y = sSup ((fun z ↦ val y z) '' Z y) := by rfl

/-- Over a finite response universe `R`, every feasible response `z ∈ Z y` satisfies
`val y z ≤ defenderValue val Z y`. -/
theorem le_defenderValue [Finite R] {val : Y → R → ℝ} {Z : Y → Set R} {y : Y} {z : R}
    (hz : z ∈ Z y) :
    val y z ≤ defenderValue val Z y :=
  le_csSup ((Set.toFinite (Z y)).image (val y)).bddAbove ⟨z, hz, rfl⟩

/-- If `Z y` is nonempty and `val y z ≤ m` for all `z ∈ Z y`, then `defenderValue val Z y ≤ m`. -/
theorem defenderValue_le {val : Y → R → ℝ} {Z : Y → Set R} {y : Y} {m : ℝ}
    (hZne : (Z y).Nonempty) (hLe : ∀ z ∈ Z y, val y z ≤ m) :
    defenderValue val Z y ≤ m :=
  csSup_le (hZne.image (val y)) (by rintro _ ⟨z, hz, rfl⟩; exact hLe z hz)

/-- Attainment of the lower-level supremum over a finite response universe `R`: whenever `Z y` is
nonempty, there exists `z ∈ Z y` attaining `val y z = defenderValue val Z y`. -/
theorem exists_mem_defenderValue_eq [Finite R] {val : Y → R → ℝ} {Z : Y → Set R} {y : Y}
    (hZne : (Z y).Nonempty) :
    ∃ z ∈ Z y, val y z = defenderValue val Z y := by
  have hMem : defenderValue val Z y ∈ (fun z ↦ val y z) '' Z y :=
    (hZne.image (val y)).csSup_mem ((Set.toFinite (Z y)).image (val y))
  rcases hMem with ⟨z, hz, hEq⟩
  exact ⟨z, hz, hEq⟩

/-- Maximizer attainment for `defenderValue`: over a finite response universe `R`, any nonempty
feasible set `Z y` admits a maximizer `z ∈ Z y` satisfying `IsMaxOn (val y) (Z y) z` and
`val y z = defenderValue val Z y`. -/
theorem exists_isMaxOn_defenderValue [Finite R] {val : Y → R → ℝ} {Z : Y → Set R} {y : Y}
    (hZne : (Z y).Nonempty) :
    ∃ z ∈ Z y, IsMaxOn (val y) (Z y) z ∧ val y z = defenderValue val Z y := by
  rcases exists_mem_defenderValue_eq hZne with ⟨z, hz, hEq⟩
  refine ⟨z, hz, fun z' hz' ↦ ?_, hEq⟩
  rw [hEq]
  exact le_defenderValue hz'

/-- Optimal bilevel min-max objective value `sInf (Set.range (defenderValue val Z))`. -/
noncomputable def bilevelOptValue (val : Y → R → ℝ) (Z : Y → Set R) : ℝ :=
  sInf (Set.range (defenderValue val Z))

lemma bilevelOptValue_def (val : Y → R → ℝ) (Z : Y → Set R) :
    bilevelOptValue val Z = sInf (Set.range (defenderValue val Z)) := by rfl

@[simp, grind =] lemma bilevelOptValue_apply (val : Y → R → ℝ) (Z : Y → Set R) :
    bilevelOptValue val Z = sInf (Set.range (defenderValue val Z)) := by rfl

/-- Over a finite upper-level space `Y`, `bilevelOptValue val Z ≤ defenderValue val Z y` for every
`y : Y`. -/
theorem bilevelOptValue_le [Finite Y] (val : Y → R → ℝ) (Z : Y → Set R) (y : Y) :
    bilevelOptValue val Z ≤ defenderValue val Z y :=
  csInf_le (Set.finite_range (defenderValue val Z)).bddBelow ⟨y, rfl⟩

/-- On a nonempty upper-level space `Y`, any uniform lower bound `∀ y, m ≤ defenderValue val Z y`
gives `m ≤ bilevelOptValue val Z`. -/
theorem le_bilevelOptValue [Nonempty Y] {val : Y → R → ℝ} {Z : Y → Set R} {m : ℝ}
    (hLe : ∀ y : Y, m ≤ defenderValue val Z y) :
    m ≤ bilevelOptValue val Z :=
  le_csInf (Set.range_nonempty (defenderValue val Z)) (by rintro _ ⟨y, rfl⟩; exact hLe y)

/-- Attainment of the upper-level bilevel optimum on a nonempty finite set `Y`: there exists
`y : Y` minimizing `defenderValue val Z` globally and attaining `bilevelOptValue val Z`. -/
theorem exists_isMinOn_bilevelOptValue [Finite Y] [Nonempty Y]
    (val : Y → R → ℝ) (Z : Y → Set R) :
    ∃ y : Y, IsMinOn (defenderValue val Z) Set.univ y ∧
      defenderValue val Z y = bilevelOptValue val Z := by
  have hMem : bilevelOptValue val Z ∈ Set.range (defenderValue val Z) :=
    (Set.range_nonempty (defenderValue val Z)).csInf_mem
      (Set.finite_range (defenderValue val Z))
  rcases hMem with ⟨y, hy⟩
  refine ⟨y, fun y' _ ↦ ?_, hy⟩
  rw [hy]
  exact bilevelOptValue_le val Z y'

end BilevelMinMax

/-! ### 2. Partial-information cut families, lower bounds, and split feasibility -/

section PartialInformationCuts

variable {Y R : Type*}

/-- Validity of a partial-information projection relation `Allows : Y → R → R → Prop` with
respect to objective `val` and feasible response family `Z`:
1. every upper-level decision `y` and stored plan `k` admits at least one activated sub-plan `w`;
2. every activated sub-plan `w` satisfying `Allows y k w` is dominated in objective value by some
   truly feasible response `z ∈ Z y`. -/
def IsPartialInfoValid (val : Y → R → ℝ) (Z : Y → Set R)
    (Allows : Y → R → R → Prop) : Prop :=
  (∀ y : Y, ∀ k : R, ∃ w : R, Allows y k w) ∧
    (∀ y : Y, ∀ k w : R, Allows y k w → ∃ z ∈ Z y, val y w ≤ val y z)

lemma isPartialInfoValid_def (val : Y → R → ℝ) (Z : Y → Set R)
    (Allows : Y → R → R → Prop) :
    IsPartialInfoValid val Z Allows =
      ((∀ y : Y, ∀ k : R, ∃ w : R, Allows y k w) ∧
        (∀ y : Y, ∀ k w : R, Allows y k w → ∃ z ∈ Z y, val y w ≤ val y z)) := by rfl

@[simp, grind =] lemma isPartialInfoValid_iff {val : Y → R → ℝ} {Z : Y → Set R}
    {Allows : Y → R → R → Prop} :
    IsPartialInfoValid val Z Allows ↔
      (∀ y : Y, ∀ k : R, ∃ w : R, Allows y k w) ∧
        (∀ y : Y, ∀ k w : R, Allows y k w → ∃ z ∈ Z y, val y w ≤ val y z) := Iff.rfl

/-- Self-tightness of a partial-information projection relation `Allows`: whenever `z ∈ Z y` is
already feasible for `y`, every admissible activated sub-plan `w` for `(y, z)` achieves at least
the objective value `val y z`. -/
def IsPartialInfoTight (val : Y → R → ℝ) (Z : Y → Set R)
    (Allows : Y → R → R → Prop) : Prop :=
  ∀ y : Y, ∀ z ∈ Z y, ∀ w : R, Allows y z w → val y z ≤ val y w

lemma isPartialInfoTight_def (val : Y → R → ℝ) (Z : Y → Set R)
    (Allows : Y → R → R → Prop) :
    IsPartialInfoTight val Z Allows =
      (∀ y : Y, ∀ z ∈ Z y, ∀ w : R, Allows y z w → val y z ≤ val y w) := by rfl

@[simp, grind =] lemma isPartialInfoTight_iff {val : Y → R → ℝ} {Z : Y → Set R}
    {Allows : Y → R → R → Prop} :
    IsPartialInfoTight val Z Allows ↔
      ∀ y : Y, ∀ z ∈ Z y, ∀ w : R, Allows y z w → val y z ≤ val y w := Iff.rfl

/-- Partial-information optimality cut value generated by stored plan `k` at upper-level
decision `y`: the infimal objective value over all activated sub-plans `w` with `Allows y k w`. -/
noncomputable def partialInfoCut (val : Y → R → ℝ) (Allows : Y → R → R → Prop)
    (y : Y) (k : R) : ℝ :=
  sInf ((fun w ↦ val y w) '' {w | Allows y k w})

lemma partialInfoCut_def (val : Y → R → ℝ) (Allows : Y → R → R → Prop) (y : Y) (k : R) :
    partialInfoCut val Allows y k = sInf ((fun w ↦ val y w) '' {w | Allows y k w}) := by rfl

@[simp, grind =] lemma partialInfoCut_apply (val : Y → R → ℝ) (Allows : Y → R → R → Prop)
    (y : Y) (k : R) :
    partialInfoCut val Allows y k = sInf ((fun w ↦ val y w) '' {w | Allows y k w}) := by rfl

/-- Over a finite universe `R`, any admissible sub-plan `w` for `(y, k)` gives an upper bound
`partialInfoCut val Allows y k ≤ val y w`. -/
theorem partialInfoCut_le_of_allows [Finite R] {val : Y → R → ℝ}
    {Allows : Y → R → R → Prop} {y : Y} {k w : R} (hw : Allows y k w) :
    partialInfoCut val Allows y k ≤ val y w :=
  csInf_le ((Set.toFinite {w' | Allows y k w'}).image (val y)).bddBelow ⟨w, hw, rfl⟩

/-- Under validity and self-tightness, if `z ∈ Z y` then `val y z ≤ partialInfoCut val Allows y z`.
-/
theorem le_partialInfoCut_of_mem {val : Y → R → ℝ} {Z : Y → Set R}
    {Allows : Y → R → R → Prop}
    (hValid : IsPartialInfoValid val Z Allows) (hTight : IsPartialInfoTight val Z Allows)
    {y : Y} {z : R} (hz : z ∈ Z y) :
    val y z ≤ partialInfoCut val Allows y z := by
  rcases hValid.1 y z with ⟨w₀, hw₀⟩
  refine le_csInf ⟨val y w₀, w₀, hw₀, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  exact hTight y z hz w hw

/-- Every valid partial-information cut underestimates the lower-level optimal value:
`partialInfoCut val Allows y k ≤ defenderValue val Z y`. -/
theorem partialInfoCut_le_defenderValue [Finite R] {val : Y → R → ℝ} {Z : Y → Set R}
    {Allows : Y → R → R → Prop}
    (hValid : IsPartialInfoValid val Z Allows) (y : Y) (k : R) :
    partialInfoCut val Allows y k ≤ defenderValue val Z y := by
  rcases hValid.1 y k with ⟨w, hw⟩
  rcases hValid.2 y k w hw with ⟨z, hz, hLe⟩
  exact le_trans (partialInfoCut_le_of_allows hw) (le_trans hLe (le_defenderValue hz))

/-- Under validity and self-tightness, a maximizer `z ∈ Z y` of `val y` on `Z y` makes the
corresponding partial-information cut exact at `y`:
`partialInfoCut val Allows y z = defenderValue val Z y`. -/
theorem partialInfoCut_eq_defenderValue_of_isMax [Finite R] {val : Y → R → ℝ}
    {Z : Y → Set R} {Allows : Y → R → R → Prop}
    (hValid : IsPartialInfoValid val Z Allows) (hTight : IsPartialInfoTight val Z Allows)
    {y : Y} {z : R} (hz : z ∈ Z y) (hMax : val y z = defenderValue val Z y) :
    partialInfoCut val Allows y z = defenderValue val Z y :=
  le_antisymm (partialInfoCut_le_defenderValue hValid y z)
    (hMax ▸ le_partialInfoCut_of_mem hValid hTight hz)

/-- Relaxed master objective at `y : Y` over a nonempty finite cut pool `K : Finset R`:
the pointwise maximum `K.sup' hK (partialInfoCut val Allows y)`. -/
noncomputable def masterVal (val : Y → R → ℝ) (Allows : Y → R → R → Prop)
    (K : Finset R) (hK : K.Nonempty) (y : Y) : ℝ :=
  K.sup' hK (partialInfoCut val Allows y)

lemma masterVal_def (val : Y → R → ℝ) (Allows : Y → R → R → Prop)
    (K : Finset R) (hK : K.Nonempty) (y : Y) :
    masterVal val Allows K hK y = K.sup' hK (partialInfoCut val Allows y) := by rfl

@[simp, grind =] lemma masterVal_apply (val : Y → R → ℝ) (Allows : Y → R → R → Prop)
    (K : Finset R) (hK : K.Nonempty) (y : Y) :
    masterVal val Allows K hK y = K.sup' hK (partialInfoCut val Allows y) := by rfl

/-- Any stored plan `k ∈ K` satisfies
`partialInfoCut val Allows y k ≤ masterVal val Allows K hK y`. -/
theorem le_masterVal {val : Y → R → ℝ} {Allows : Y → R → R → Prop}
    {K : Finset R} (hK : K.Nonempty) (y : Y) {k : R} (hk : k ∈ K) :
    partialInfoCut val Allows y k ≤ masterVal val Allows K hK y :=
  Finset.le_sup' (partialInfoCut val Allows y) hk

/-- Characterization of upper bounds on `masterVal val Allows K hK y`. -/
theorem masterVal_le_iff {val : Y → R → ℝ} {Allows : Y → R → R → Prop}
    {K : Finset R} (hK : K.Nonempty) (y : Y) {m : ℝ} :
    masterVal val Allows K hK y ≤ m ↔ ∀ k ∈ K, partialInfoCut val Allows y k ≤ m :=
  Finset.sup'_le_iff hK (partialInfoCut val Allows y)

/-- Under validity of `Allows`, the master recourse envelope underestimates the defender optimal
value at every `y : Y`: `masterVal val Allows K hK y ≤ defenderValue val Z y`. -/
theorem masterVal_le_defenderValue [Finite R] {val : Y → R → ℝ} {Z : Y → Set R}
    {Allows : Y → R → R → Prop} (hValid : IsPartialInfoValid val Z Allows)
    (K : Finset R) (hK : K.Nonempty) (y : Y) :
    masterVal val Allows K hK y ≤ defenderValue val Z y :=
  (masterVal_le_iff hK y).mpr fun k _ ↦ partialInfoCut_le_defenderValue hValid y k

/-- Enlarging the stored plan pool `K₁ ⊆ K₂` monotonically raises `masterVal`. -/
theorem masterVal_mono {val : Y → R → ℝ} {Allows : Y → R → R → Prop}
    {K₁ K₂ : Finset R} (hSub : K₁ ⊆ K₂) (hK₁ : K₁.Nonempty) (_ : K₂.Nonempty) (y : Y) :
    masterVal val Allows K₁ hK₁ y ≤ masterVal val Allows K₂ ‹K₂.Nonempty› y :=
  Finset.sup'_mono (partialInfoCut val Allows y) hSub hK₁

/-- Optimal value (lower bound) of the partial-information C&CG relaxed master problem over cut
pool `K`: `sInf (Set.range (masterVal val Allows K hK))`. -/
noncomputable def partialInfoMasterBound (val : Y → R → ℝ) (Allows : Y → R → R → Prop)
    (K : Finset R) (hK : K.Nonempty) : ℝ :=
  sInf (Set.range (masterVal val Allows K hK))

lemma partialInfoMasterBound_def (val : Y → R → ℝ) (Allows : Y → R → R → Prop)
    (K : Finset R) (hK : K.Nonempty) :
    partialInfoMasterBound val Allows K hK =
      sInf (Set.range (masterVal val Allows K hK)) := by rfl

@[simp, grind =] lemma partialInfoMasterBound_apply (val : Y → R → ℝ)
    (Allows : Y → R → R → Prop) (K : Finset R) (hK : K.Nonempty) :
    partialInfoMasterBound val Allows K hK =
      sInf (Set.range (masterVal val Allows K hK)) := by rfl

/-- Over a finite upper-level set `Y`, `partialInfoMasterBound` is at most `masterVal` at every
`y : Y`. -/
theorem partialInfoMasterBound_le [Finite Y] (val : Y → R → ℝ)
    (Allows : Y → R → R → Prop) (K : Finset R) (hK : K.Nonempty) (y : Y) :
    partialInfoMasterBound val Allows K hK ≤ masterVal val Allows K hK y :=
  csInf_le (Set.finite_range (masterVal val Allows K hK)).bddBelow ⟨y, rfl⟩

/-- On a nonempty upper-level space `Y`, any uniform lower bound on `masterVal` bounds
`partialInfoMasterBound` from below. -/
theorem le_partialInfoMasterBound [Nonempty Y] {val : Y → R → ℝ}
    {Allows : Y → R → R → Prop} {K : Finset R} (hK : K.Nonempty) {m : ℝ}
    (hLe : ∀ y : Y, m ≤ masterVal val Allows K hK y) :
    m ≤ partialInfoMasterBound val Allows K hK :=
  le_csInf (Set.range_nonempty (masterVal val Allows K hK)) (by rintro _ ⟨y, rfl⟩; exact hLe y)

/-- Attainment of the relaxed master minimum over a nonempty finite set `Y`. -/
theorem exists_isMinOn_partialInfoMasterBound [Finite Y] [Nonempty Y]
    (val : Y → R → ℝ) (Allows : Y → R → R → Prop) (K : Finset R) (hK : K.Nonempty) :
    ∃ y : Y, IsMinOn (masterVal val Allows K hK) Set.univ y ∧
      masterVal val Allows K hK y = partialInfoMasterBound val Allows K hK := by
  have hMem : partialInfoMasterBound val Allows K hK ∈ Set.range (masterVal val Allows K hK) :=
    (Set.range_nonempty (masterVal val Allows K hK)).csInf_mem
      (Set.finite_range (masterVal val Allows K hK))
  rcases hMem with ⟨y, hy⟩
  refine ⟨y, fun y' _ ↦ ?_, hy⟩
  rw [hy]
  exact partialInfoMasterBound_le val Allows K hK y'

/-- Global lower bound: under `IsPartialInfoValid`, the master bound never exceeds the true
bilevel optimal value: `partialInfoMasterBound val Allows K hK ≤ bilevelOptValue val Z`. -/
theorem partialInfoMasterBound_le_bilevelOptValue [Finite Y] [Nonempty Y] [Finite R]
    {val : Y → R → ℝ} {Z : Y → Set R} {Allows : Y → R → R → Prop}
    (hValid : IsPartialInfoValid val Z Allows) (K : Finset R) (hK : K.Nonempty) :
    partialInfoMasterBound val Allows K hK ≤ bilevelOptValue val Z :=
  le_bilevelOptValue fun y ↦
    le_trans (partialInfoMasterBound_le val Allows K hK y)
      (masterVal_le_defenderValue hValid K hK y)

/-- Monotonicity of the master lower bound under cut-pool enlargement `K₁ ⊆ K₂`. -/
theorem partialInfoMasterBound_mono [Finite Y] [Nonempty Y] {val : Y → R → ℝ}
    {Allows : Y → R → R → Prop} {K₁ K₂ : Finset R} (hSub : K₁ ⊆ K₂)
    (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty) :
    partialInfoMasterBound val Allows K₁ hK₁ ≤ partialInfoMasterBound val Allows K₂ hK₂ :=
  le_csInf (Set.range_nonempty (masterVal val Allows K₂ hK₂)) (by
    rintro _ ⟨y, rfl⟩
    exact le_trans (partialInfoMasterBound_le val Allows K₁ hK₁ y)
      (masterVal_mono hSub hK₁ hK₂ y))

/-! #### Split `y`-independent / `y`-forcing feasibility and monotone sub-plans -/

/-- Lower-level feasible response set decomposed into a `y`-independent constraint set `Z_indep`
and a `y`-dependent forcing predicate `Forcing y`. -/
def splitFeasible (Z_indep : Set R) (Forcing : Y → R → Prop) (y : Y) : Set R :=
  {z ∈ Z_indep | Forcing y z}

lemma splitFeasible_def (Z_indep : Set R) (Forcing : Y → R → Prop) (y : Y) :
    splitFeasible Z_indep Forcing y = {z ∈ Z_indep | Forcing y z} := by rfl

@[simp, grind =] lemma mem_splitFeasible_iff {Z_indep : Set R} {Forcing : Y → R → Prop}
    {y : Y} {w : R} :
    w ∈ splitFeasible Z_indep Forcing y ↔ w ∈ Z_indep ∧ Forcing y w := Iff.rfl

/-- Split `y`-independent / `y`-forcing feasibility lemma: when `Z y = {z ∈ Z_indep | Forcing y z}`
for every `y`, any `w ∈ Z_indep` satisfying `Forcing y w` belongs to `Z y`. -/
theorem mem_split_of_mem_indep_of_forcing {Z : Y → Set R} {Z_indep : Set R}
    {Forcing : Y → R → Prop} (hZ : ∀ y, Z y = {z ∈ Z_indep | Forcing y z})
    {y : Y} {w : R} (hwIndep : w ∈ Z_indep) (hwForce : Forcing y w) :
    w ∈ Z y := by
  rw [hZ y]
  exact ⟨hwIndep, hwForce⟩

/-- Monotone sub-plan feasibility lemma: when `Z y = {z ∈ Z_indep | Forcing y z}` and `Z_indep` is
downward closed in a preorder `R`, any sub-plan `w ≤ z_k` of a `y`-independently feasible plan
`z_k ∈ Z_indep` that satisfies `Forcing y w` belongs to `Z y`. -/
theorem mem_split_of_le_of_forcing [Preorder R] {Z : Y → Set R} {Z_indep : Set R}
    {Forcing : Y → R → Prop} (hZ : ∀ y, Z y = {z ∈ Z_indep | Forcing y z})
    (hLower : ∀ ⦃a b : R⦄, a ≤ b → b ∈ Z_indep → a ∈ Z_indep)
    {y : Y} {z_k w : R} (hk : z_k ∈ Z_indep) (hle : w ≤ z_k) (hForce : Forcing y w) :
    w ∈ Z y :=
  mem_split_of_mem_indep_of_forcing hZ (hLower hle hk) hForce

/-- Validity criterion via split feasibility and monotone sub-plans: if
`Z y = {z ∈ Z_indep | Forcing y z}` with `Z_indep` downward closed, `Allows y k` is nonempty, and
every `w` with `Allows y k w` is a sub-plan `w ≤ z_k` of some `z_k ∈ Z_indep` satisfying
`Forcing y w`, then `IsPartialInfoValid val Z Allows` holds. -/
theorem isPartialInfoValid_of_split_subplan [Preorder R] (val : Y → R → ℝ)
    {Z : Y → Set R} {Z_indep : Set R} {Forcing : Y → R → Prop}
    {Allows : Y → R → R → Prop} (hZ : ∀ y, Z y = {z ∈ Z_indep | Forcing y z})
    (hLower : ∀ ⦃a b : R⦄, a ≤ b → b ∈ Z_indep → a ∈ Z_indep)
    (hNonempty : ∀ y k, ∃ w, Allows y k w)
    (hSubplan : ∀ y k w, Allows y k w → (∃ z_k ∈ Z_indep, w ≤ z_k) ∧ Forcing y w) :
    IsPartialInfoValid val Z Allows := by
  refine ⟨hNonempty, fun y k w hw ↦ ?_⟩
  rcases hSubplan y k w hw with ⟨⟨z_k, hkIndep, hwle⟩, hwForce⟩
  exact ⟨w, mem_split_of_le_of_forcing hZ hLower hkIndep hwle hwForce, le_rfl⟩

/-- Self-tightness criterion via monotone objective `val y` and lower-bounding sub-plans: if
`val y` is monotone and every `w` satisfying `Allows y z w` for `z ∈ Z y` dominates `z`
(`z ≤ w`), then `IsPartialInfoTight val Z Allows` holds. -/
theorem isPartialInfoTight_of_monotone_subplan {val : Y → R → ℝ} [Preorder R]
    {Z : Y → Set R} {Allows : Y → R → R → Prop}
    (hMono : ∀ y, Monotone (val y))
    (hSelf : ∀ y, ∀ z ∈ Z y, ∀ w, Allows y z w → z ≤ w) :
    IsPartialInfoTight val Z Allows :=
  fun y z hz w hw ↦ hMono y (hSelf y z hz w hw)

/-- Combined validity and self-tightness for deterministic projection maps `proj : Y → R → R`
on split feasible sets `Z y = {z ∈ Z_indep | Forcing y z}` with downward-closed `Z_indep`. -/
theorem isPartialInfoValid_and_tight_of_projection [Preorder R] (val : Y → R → ℝ)
    {Z : Y → Set R} {Z_indep : Set R} {Forcing : Y → R → Prop} (proj : Y → R → R)
    (hZ : ∀ y, Z y = {z ∈ Z_indep | Forcing y z})
    (hLower : ∀ ⦃a b : R⦄, a ≤ b → b ∈ Z_indep → a ∈ Z_indep)
    (hProjIndep : ∀ y k, ∃ z_k ∈ Z_indep, proj y k ≤ z_k)
    (hProjForce : ∀ y k, Forcing y (proj y k))
    (hProjSelf : ∀ y, ∀ z ∈ Z y, proj y z = z) :
    IsPartialInfoValid val Z (fun y k w ↦ w = proj y k) ∧
      IsPartialInfoTight val Z (fun y k w ↦ w = proj y k) := by
  refine ⟨?_, ?_⟩
  · refine isPartialInfoValid_of_split_subplan val hZ hLower (fun y k ↦ ⟨proj y k, rfl⟩) ?_
    intro y k w rfl
    exact ⟨hProjIndep y k, hProjForce y k⟩
  · intro y z hz w hw
    rw [hw, hProjSelf y z hz]

end PartialInformationCuts

/-! ### 3. C&CG algorithm convergence, `ε`-optimality, and finite termination -/

section CCGAlgorithm

variable {Y R : Type*}

/-- One step of the partial-information C&CG algorithm from cut pool `K` (`hK : K.Nonempty`) and
incumbent upper bound `U` to updated cut pool `K'` and updated upper bound `U'`:
- `L = partialInfoMasterBound val Allows K hK` and `y` minimizes `masterVal val Allows K hK`;
- `z ∈ Z y` maximizes `val y` on `Z y` (`val y z = defenderValue val Z y`);
- `U' = bendersUpperBoundUpdate U (val y z)` and `K' = insert z K`. -/
def IsCCGStep [DecidableEq R] (val : Y → R → ℝ) (Z : Y → Set R)
    (Allows : Y → R → R → Prop)
    (K K' : Finset R) (hK : K.Nonempty) (y : Y) (z : R) (L U U' : ℝ) : Prop :=
  L = partialInfoMasterBound val Allows K hK ∧
  masterVal val Allows K hK y = L ∧
  z ∈ Z y ∧
  val y z = defenderValue val Z y ∧
  U' = bendersUpperBoundUpdate U (val y z) ∧
  K' = insert z K

lemma isCCGStep_def [DecidableEq R] (val : Y → R → ℝ) (Z : Y → Set R)
    (Allows : Y → R → R → Prop)
    (K K' : Finset R) (hK : K.Nonempty) (y : Y) (z : R) (L U U' : ℝ) :
    IsCCGStep val Z Allows K K' hK y z L U U' =
      (L = partialInfoMasterBound val Allows K hK ∧
      masterVal val Allows K hK y = L ∧
      z ∈ Z y ∧
      val y z = defenderValue val Z y ∧
      U' = bendersUpperBoundUpdate U (val y z) ∧
      K' = insert z K) := by rfl

@[simp, grind =] lemma isCCGStep_iff [DecidableEq R] {val : Y → R → ℝ} {Z : Y → Set R}
    {Allows : Y → R → R → Prop}
    {K K' : Finset R} {hK : K.Nonempty} {y : Y} {z : R} {L U U' : ℝ} :
    IsCCGStep val Z Allows K K' hK y z L U U' ↔
      (L = partialInfoMasterBound val Allows K hK ∧
      masterVal val Allows K hK y = L ∧
      z ∈ Z y ∧
      val y z = defenderValue val Z y ∧
      U' = bendersUpperBoundUpdate U (val y z) ∧
      K' = insert z K) := Iff.rfl

/-- An infinite trajectory `(K, y, z, L, U)` generated by the partial-information C&CG algorithm,
starting from a nonempty initial cut pool `K 0` and valid initial upper bound
`bilevelOptValue val Z ≤ U 0`, and executing `IsCCGStep` at every step `n : ℕ`. -/
def IsCCGIteration [DecidableEq R] (val : Y → R → ℝ) (Z : Y → Set R)
    (Allows : Y → R → R → Prop)
    (K : ℕ → Finset R) (y : ℕ → Y) (z : ℕ → R) (L U : ℕ → ℝ) : Prop :=
  (K 0).Nonempty ∧
  bilevelOptValue val Z ≤ U 0 ∧
  ∀ n : ℕ, ∃ hK : (K n).Nonempty,
    IsCCGStep val Z Allows (K n) (K (n + 1)) hK (y n) (z n) (L n) (U n) (U (n + 1))

lemma isCCGIteration_def [DecidableEq R] (val : Y → R → ℝ) (Z : Y → Set R)
    (Allows : Y → R → R → Prop)
    (K : ℕ → Finset R) (y : ℕ → Y) (z : ℕ → R) (L U : ℕ → ℝ) :
    IsCCGIteration val Z Allows K y z L U =
      ((K 0).Nonempty ∧
      bilevelOptValue val Z ≤ U 0 ∧
      ∀ n : ℕ, ∃ hK : (K n).Nonempty,
        IsCCGStep val Z Allows (K n) (K (n + 1)) hK (y n) (z n) (L n) (U n) (U (n + 1))) :=
  by rfl

@[simp, grind =] lemma isCCGIteration_iff [DecidableEq R] {val : Y → R → ℝ}
    {Z : Y → Set R} {Allows : Y → R → R → Prop}
    {K : ℕ → Finset R} {y : ℕ → Y} {z : ℕ → R} {L U : ℕ → ℝ} :
    IsCCGIteration val Z Allows K y z L U ↔
      ((K 0).Nonempty ∧
      bilevelOptValue val Z ≤ U 0 ∧
      ∀ n : ℕ, ∃ hK : (K n).Nonempty,
        IsCCGStep val Z Allows (K n) (K (n + 1)) hK (y n) (z n) (L n) (U n) (U (n + 1))) :=
  Iff.rfl

/-- Every cut pool `K n` along an `IsCCGIteration` trajectory is nonempty. -/
theorem IsCCGIteration.nonempty [DecidableEq R] {val : Y → R → ℝ} {Z : Y → Set R}
    {Allows : Y → R → R → Prop} {K : ℕ → Finset R} {y : ℕ → Y} {z : ℕ → R} {L U : ℕ → ℝ}
    (hIter : IsCCGIteration val Z Allows K y z L U) (n : ℕ) : (K n).Nonempty :=
  (hIter.2.2 n).choose

/-- Each step of `IsCCGIteration` enlarges the cut pool: `K n ⊆ K (n + 1)`. -/
theorem IsCCGIteration.subset_succ [DecidableEq R] {val : Y → R → ℝ} {Z : Y → Set R}
    {Allows : Y → R → R → Prop} {K : ℕ → Finset R} {y : ℕ → Y} {z : ℕ → R} {L U : ℕ → ℝ}
    (hIter : IsCCGIteration val Z Allows K y z L U) (n : ℕ) : K n ⊆ K (n + 1) := by
  rcases hIter.2.2 n with ⟨_, _, _, _, _, _, hKsucc⟩
  rw [hKsucc]
  exact Finset.subset_insert (z n) (K n)

/-- The master lower-bound sequence `L` along an `IsCCGIteration` trajectory is monotone. -/
theorem ccg_lowerBound_mono [Finite Y] [Nonempty Y] [DecidableEq R] {val : Y → R → ℝ}
    {Z : Y → Set R} {Allows : Y → R → R → Prop}
    {K : ℕ → Finset R} {y : ℕ → Y} {z : ℕ → R} {L U : ℕ → ℝ}
    (hIter : IsCCGIteration val Z Allows K y z L U) :
    Monotone L := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rcases hIter.2.2 n with ⟨hKn, hLn, _⟩
  rcases hIter.2.2 (n + 1) with ⟨hKn1, hLn1, _⟩
  rw [hLn, hLn1]
  exact partialInfoMasterBound_mono (hIter.subset_succ n) hKn hKn1

/-- The incumbent upper-bound sequence `U` along an `IsCCGIteration` trajectory is antitone. -/
theorem ccg_upperBound_anti [DecidableEq R] {val : Y → R → ℝ} {Z : Y → Set R}
    {Allows : Y → R → R → Prop} {K : ℕ → Finset R} {y : ℕ → Y} {z : ℕ → R} {L U : ℕ → ℝ}
    (hIter : IsCCGIteration val Z Allows K y z L U) :
    Antitone U := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rcases hIter.2.2 n with ⟨_, _, _, _, _, hUsucc, _⟩
  rw [hUsucc, bendersUpperBoundUpdate_apply]
  exact min_le_left (U n) (val (y n) (z n))

/-- Global bound sandwich for partial-information C&CG: at every step `n`,
`L n ≤ bilevelOptValue val Z ≤ U n`. -/
theorem ccg_bounds_sandwich [Finite Y] [Nonempty Y] [Finite R] [DecidableEq R]
    {val : Y → R → ℝ} {Z : Y → Set R} {Allows : Y → R → R → Prop}
    {K : ℕ → Finset R} {y : ℕ → Y} {z : ℕ → R} {L U : ℕ → ℝ}
    (hValid : IsPartialInfoValid val Z Allows)
    (hIter : IsCCGIteration val Z Allows K y z L U) (n : ℕ) :
    L n ≤ bilevelOptValue val Z ∧ bilevelOptValue val Z ≤ U n := by
  refine ⟨?_, ?_⟩
  · rcases hIter.2.2 n with ⟨hKn, hLn, _⟩
    rw [hLn]
    exact partialInfoMasterBound_le_bilevelOptValue hValid (K n) hKn
  · induction n with
    | zero => exact hIter.2.1
    | succ k ih =>
      rcases hIter.2.2 k with ⟨_, _, _, _, hzVal, hUsucc, _⟩
      rw [hUsucc, bendersUpperBoundUpdate_apply]
      refine le_min ih ?_
      rw [hzVal]
      exact bilevelOptValue_le val Z (y k)

/-- Absolute `ε`-optimality certificate for partial-information C&CG: whenever `U n - L n ≤ ε`,
both `U n` and `L n` are within `ε` of `bilevelOptValue val Z`. -/
theorem partialInfo_ccg_eps_optimal_of_gap_le
    [Finite Y] [Nonempty Y] [Finite R] [DecidableEq R]
    {val : Y → R → ℝ} {Z : Y → Set R} {Allows : Y → R → R → Prop}
    {K : ℕ → Finset R} {y : ℕ → Y} {z : ℕ → R} {L U : ℕ → ℝ}
    (hValid : IsPartialInfoValid val Z Allows)
    (hIter : IsCCGIteration val Z Allows K y z L U)
    {n : ℕ} {ε : ℝ} (hGap : U n - L n ≤ ε) :
    U n - bilevelOptValue val Z ≤ ε ∧
      bilevelOptValue val Z - L n ≤ ε ∧
      0 ≤ U n - bilevelOptValue val Z ∧
      0 ≤ bilevelOptValue val Z - L n := by
  have ⟨hL, hU⟩ := ccg_bounds_sandwich hValid hIter n
  exact ⟨by linarith, by linarith, sub_nonneg.mpr hU, sub_nonneg.mpr hL⟩

/-- Subproblem-gap `ε`-optimality for iterate `y n`: if `defenderValue val Z (y n) - L n ≤ ε`,
then `y n` is `ε`-optimal for the bilevel min-max problem. -/
theorem ccg_eps_optimal_of_subproblem_gap_le [Finite Y] [Nonempty Y] [Finite R] [DecidableEq R]
    {val : Y → R → ℝ} {Z : Y → Set R} {Allows : Y → R → R → Prop}
    {K : ℕ → Finset R} {y : ℕ → Y} {z : ℕ → R} {L U : ℕ → ℝ}
    (hValid : IsPartialInfoValid val Z Allows)
    (hIter : IsCCGIteration val Z Allows K y z L U)
    {n : ℕ} {ε : ℝ} (hGap : defenderValue val Z (y n) - L n ≤ ε) :
    defenderValue val Z (y n) - bilevelOptValue val Z ≤ ε ∧
      0 ≤ defenderValue val Z (y n) - bilevelOptValue val Z := by
  have hL := (ccg_bounds_sandwich hValid hIter n).1
  have hB := bilevelOptValue_le val Z (y n)
  exact ⟨by linarith, sub_nonneg.mpr hB⟩

/-- Relative `ε`-optimality certificate for partial-information C&CG, bridging directly to
`Optimization.relativeOptimalityGap` and
`PaperLib.Optimization.eps_optimal_of_relativeOptimalityGap_le`. -/
theorem ccg_eps_optimal_of_relativeOptimalityGap_le [Finite Y] [Nonempty Y] [Finite R]
    [DecidableEq R] {val : Y → R → ℝ} {Z : Y → Set R} {Allows : Y → R → R → Prop}
    {K : ℕ → Finset R} {y : ℕ → Y} {z : ℕ → R} {L U : ℕ → ℝ}
    (hValid : IsPartialInfoValid val Z Allows)
    (hIter : IsCCGIteration val Z Allows K y z L U)
    {n : ℕ} {ε : ℝ} (hPos : 0 < U n) (hGap : relativeOptimalityGap (U n) (L n) ≤ ε) :
    (1 - ε) * U n ≤ bilevelOptValue val Z ∧
      U n - bilevelOptValue val Z ≤ ε * U n ∧
      0 ≤ U n - bilevelOptValue val Z := by
  have ⟨hLb, hUb⟩ := ccg_bounds_sandwich hValid hIter n
  exact eps_optimal_of_relativeOptimalityGap_le hPos hLb hUb hGap

/-- Monotone decrease of `Optimization.relativeOptimalityGap (U n) (L n)` along any positive-UB,
nonnegative-LB C&CG trajectory. -/
theorem ccg_relativeOptimalityGap_antitone [Finite Y] [Nonempty Y] [DecidableEq R]
    {val : Y → R → ℝ} {Z : Y → Set R} {Allows : Y → R → R → Prop}
    {K : ℕ → Finset R} {y : ℕ → Y} {z : ℕ → R} {L U : ℕ → ℝ}
    (hIter : IsCCGIteration val Z Allows K y z L U)
    (hUPos : ∀ n, 0 < U n) (hLNonneg : ∀ n, 0 ≤ L n) :
    Antitone (fun n ↦ relativeOptimalityGap (U n) (L n)) :=
  antitone_relativeOptimalityGap_of_antitone_monotone
    (ccg_upperBound_anti hIter) (ccg_lowerBound_mono hIter) hUPos hLNonneg

/-- Strictly positive subproblem gap forces a genuinely new defender response: under
`IsPartialInfoValid` and `IsPartialInfoTight`, whenever `L n < defenderValue val Z (y n)`, the
response `z n` was not already in `K n`, and `(K n).card < (K (n + 1)).card`. -/
theorem ccg_new_plan_not_mem [DecidableEq R]
    {val : Y → R → ℝ} {Z : Y → Set R} {Allows : Y → R → R → Prop}
    {K : ℕ → Finset R} {y : ℕ → Y} {z : ℕ → R} {L U : ℕ → ℝ}
    (hValid : IsPartialInfoValid val Z Allows)
    (hTight : IsPartialInfoTight val Z Allows)
    (hIter : IsCCGIteration val Z Allows K y z L U)
    {n : ℕ} (hLt : L n < defenderValue val Z (y n)) :
    z n ∉ K n ∧ (K n).card < (K (n + 1)).card := by
  rcases hIter.2.2 n with ⟨hKn, _, hYn, hzMem, hzVal, _, hKsucc⟩
  have hNotMem : z n ∉ K n := by
    intro hzIn
    have hCutGe : val (y n) (z n) ≤ partialInfoCut val Allows (y n) (z n) :=
      le_partialInfoCut_of_mem hValid hTight hzMem
    have hCutLe : partialInfoCut val Allows (y n) (z n) ≤ masterVal val Allows (K n) hKn (y n) :=
      le_masterVal hKn (y n) hzIn
    linarith
  refine ⟨hNotMem, ?_⟩
  rw [hKsucc, Finset.card_insert_of_notMem hNotMem]
  omega

/-- Exact finite termination of partial-information C&CG: under `IsPartialInfoValid` and
`IsPartialInfoTight`, every trajectory over finite `Y` and `R` reaches zero optimality gap
`L T = U T = bilevelOptValue val Z` at some step `T ≤ Fintype.card R` (and remains optimal for all
`m ≥ T`). -/
theorem ccg_exact_termination [Finite Y] [Nonempty Y] [Fintype R] [DecidableEq R]
    {val : Y → R → ℝ} {Z : Y → Set R} {Allows : Y → R → R → Prop}
    {K : ℕ → Finset R} {y : ℕ → Y} {z : ℕ → R} {L U : ℕ → ℝ}
    (hValid : IsPartialInfoValid val Z Allows)
    (hTight : IsPartialInfoTight val Z Allows)
    (hIter : IsCCGIteration val Z Allows K y z L U) :
    ∃ T ≤ Fintype.card R,
      L T = bilevelOptValue val Z ∧
      U T = bilevelOptValue val Z ∧
      U T - L T = 0 ∧
      ∀ m ≥ T, L m = bilevelOptValue val Z ∧ U m = bilevelOptValue val Z := by
  have hCardGrow : ∀ m : ℕ, (∀ j < m, L j < defenderValue val Z (y j)) →
      (K 0).card + m ≤ (K m).card := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ k ih =>
      intro hAll
      have hk := ih fun j hj ↦ hAll j (Nat.lt_succ_of_lt hj)
      have hStep := (ccg_new_plan_not_mem hValid hTight hIter (hAll k (Nat.lt_succ_self k))).2
      omega
  have hEx : ∃ n < Fintype.card R, ¬ (L n < defenderValue val Z (y n)) := by
    by_contra hNo
    push Not at hNo
    have hGrow := hCardGrow (Fintype.card R) hNo
    have hPos : 0 < (K 0).card := Finset.card_pos.mpr hIter.1
    have hUniv : (K (Fintype.card R)).card ≤ Fintype.card R := Finset.card_le_univ _
    omega
  rcases hEx with ⟨n, hnLt, hNotLt⟩
  have hDefLe : defenderValue val Z (y n) ≤ L n := le_of_not_gt hNotLt
  have hSandN := ccg_bounds_sandwich hValid hIter n
  have hOptLe : bilevelOptValue val Z ≤ defenderValue val Z (y n) :=
    bilevelOptValue_le val Z (y n)
  have hLnEq : L n = bilevelOptValue val Z := le_antisymm hSandN.1 (le_trans hOptLe hDefLe)
  have hDefEq : defenderValue val Z (y n) = bilevelOptValue val Z :=
    le_antisymm (le_trans hDefLe hSandN.1) hOptLe
  rcases hIter.2.2 n with ⟨_, _, _, _, hzVal, hUsucc, _⟩
  have hSandT := ccg_bounds_sandwich hValid hIter (n + 1)
  have hUTLe : U (n + 1) ≤ bilevelOptValue val Z := by
    rw [hUsucc, bendersUpperBoundUpdate_apply]
    exact le_trans (min_le_right (U n) (val (y n) (z n)))
      (by rw [hzVal, hDefEq])
  have hUTEq : U (n + 1) = bilevelOptValue val Z := le_antisymm hUTLe hSandT.2
  have hLTGe : bilevelOptValue val Z ≤ L (n + 1) := by
    rw [← hLnEq]
    exact ccg_lowerBound_mono hIter (Nat.le_succ n)
  have hLTEq : L (n + 1) = bilevelOptValue val Z := le_antisymm hSandT.1 hLTGe
  refine ⟨n + 1, hnLt, hLTEq, hUTEq, by linarith, fun m hm ↦ ?_⟩
  have hSandM := ccg_bounds_sandwich hValid hIter m
  have hLmGe : bilevelOptValue val Z ≤ L m := by
    rw [← hLTEq]
    exact ccg_lowerBound_mono hIter hm
  have hUmLe : U m ≤ bilevelOptValue val Z := by
    rw [← hUTEq]
    exact ccg_upperBound_anti hIter hm
  exact ⟨le_antisymm hSandM.1 hLmGe, le_antisymm hUmLe hSandM.2⟩

/-- Finite `ε`-optimal termination of partial-information C&CG: for any `ε ≥ 0`, under
`IsPartialInfoValid` and `IsPartialInfoTight`, every trajectory attains `U T - L T ≤ ε` (with
`L T = U T = bilevelOptValue val Z`) within at most `Fintype.card R + 1` steps. -/
theorem ccg_finite_termination [Finite Y] [Nonempty Y] [Fintype R] [DecidableEq R]
    {val : Y → R → ℝ} {Z : Y → Set R} {Allows : Y → R → R → Prop}
    {K : ℕ → Finset R} {y : ℕ → Y} {z : ℕ → R} {L U : ℕ → ℝ}
    (hValid : IsPartialInfoValid val Z Allows)
    (hTight : IsPartialInfoTight val Z Allows)
    (hIter : IsCCGIteration val Z Allows K y z L U)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ T ≤ Fintype.card R + 1,
      L T = bilevelOptValue val Z ∧
      U T = bilevelOptValue val Z ∧
      U T - L T ≤ ε := by
  rcases ccg_exact_termination hValid hTight hIter with ⟨T, hTLe, hLT, hUT, hGap, _⟩
  exact ⟨T, Nat.le_succ_of_le hTLe, hLT, hUT, hGap.le.trans hε⟩

/-- Non-vacuous existence of an `IsCCGIteration` trajectory for any finite instance with nonempty
lower-level feasible sets `Z y`, initial nonempty pool `K₀`, and valid initial upper bound `U₀`. -/
theorem exists_isCCGIteration [Finite Y] [Nonempty Y] [Finite R] [DecidableEq R]
    (val : Y → R → ℝ) (Z : Y → Set R) (Allows : Y → R → R → Prop)
    (hZne : ∀ y : Y, (Z y).Nonempty) (K₀ : Finset R) (hK₀ : K₀.Nonempty)
    (U₀ : ℝ) (hU₀ : bilevelOptValue val Z ≤ U₀) :
    ∃ (K : ℕ → Finset R) (y : ℕ → Y) (z : ℕ → R) (L U : ℕ → ℝ),
      K 0 = K₀ ∧ U 0 = U₀ ∧ IsCCGIteration val Z Allows K y z L U := by
  classical
  let State := { K : Finset R // K.Nonempty } × ℝ
  let stepFn : State → State := fun s ↦
    let yCur : Y := (exists_isMinOn_partialInfoMasterBound val Allows s.1.1 s.1.2).choose
    let zCur : R := (exists_mem_defenderValue_eq (val := val) (hZne yCur)).choose
    (⟨insert zCur s.1.1, Finset.insert_nonempty zCur s.1.1⟩,
      bendersUpperBoundUpdate s.2 (val yCur zCur))
  let st : ℕ → State := Nat.rec (⟨K₀, hK₀⟩, U₀) (fun _ s ↦ stepFn s)
  let K : ℕ → Finset R := fun n ↦ (st n).1.1
  let U : ℕ → ℝ := fun n ↦ (st n).2
  let y : ℕ → Y := fun n ↦
    (exists_isMinOn_partialInfoMasterBound val Allows (st n).1.1 (st n).1.2).choose
  let z : ℕ → R := fun n ↦ (exists_mem_defenderValue_eq (val := val) (hZne (y n))).choose
  let L : ℕ → ℝ := fun n ↦ partialInfoMasterBound val Allows (st n).1.1 (st n).1.2
  refine ⟨K, y, z, L, U, rfl, rfl, hK₀, hU₀, fun n ↦ ?_⟩
  refine ⟨(st n).1.2, rfl, ?_, ?_, ?_, rfl, rfl⟩
  · exact (exists_isMinOn_partialInfoMasterBound val Allows (st n).1.1 (st n).1.2).choose_spec.2
  · exact (exists_mem_defenderValue_eq (val := val) (hZne (y n))).choose_spec.1
  · exact (exists_mem_defenderValue_eq (val := val) (hZne (y n))).choose_spec.2

end CCGAlgorithm

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `Bool × Bool` partial-information C&CG witness with `y`-dependent interdiction
feasibility `Z y = {z | y = true → z = false}` and projection `Allows y k w ↔ w = (k && !y)`:
starting from `K 0 = {false}` with strict initial bounds `L 0 = 1 < 4 = bilevelOptValue < 10 = U 0`,
a single C&CG iteration adds `z 0 = true` and attains exact convergence
`L 1 = U 1 = bilevelOptValue val Z = 4`. -/
theorem exists_bool_ccg_one_step_exact :
    let val : Bool → Bool → ℝ := fun y z ↦
      match y, z with
      | false, false => 1
      | false, true => 4
      | true, false => 5
      | true, true => 5
    let Z : Bool → Set Bool := fun y ↦ {z | y = true → z = false}
    let Allows : Bool → Bool → Bool → Prop := fun y k w ↦ w = (k && !y)
    let K : ℕ → Finset Bool := fun n ↦ if n = 0 then {false} else {true, false}
    let y : ℕ → Bool := fun _ ↦ false
    let z : ℕ → Bool := fun _ ↦ true
    let L : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 4
    let U : ℕ → ℝ := fun n ↦ if n = 0 then 10 else 4
    (∀ b : Bool, (Z b).Nonempty) ∧
      IsPartialInfoValid val Z Allows ∧
      IsPartialInfoTight val Z Allows ∧
      IsCCGIteration val Z Allows K y z L U ∧
      L 0 < bilevelOptValue val Z ∧
      bilevelOptValue val Z < U 0 ∧
      L 1 = bilevelOptValue val Z ∧
      U 1 = bilevelOptValue val Z := by
  intro val Z Allows K y z L U
  have hZne : ∀ b : Bool, (Z b).Nonempty := fun b ↦ ⟨false, fun _ ↦ rfl⟩
  have hValidTight : IsPartialInfoValid val Z Allows ∧ IsPartialInfoTight val Z Allows := by
    refine ⟨⟨fun y' k ↦ ⟨k && !y', rfl⟩, fun y' k w hw ↦ ⟨w, ?_, le_rfl⟩⟩,
      fun y' z' hz w hw ↦ ?_⟩
    · rw [hw]
      intro hy
      simp [hy]
    · cases y' with
      | false =>
        have hwz : w = z' := by simpa [Allows] using hw
        rw [hwz]
      | true =>
        have hzF : z' = false := hz rfl
        have hwF : w = false := by simpa [Allows, hzF] using hw
        rw [hzF, hwF]
  have hDefFalse : defenderValue val Z false = 4 := by
    refine le_antisymm (defenderValue_le (hZne false) fun z' _ ↦ ?_) ?_
    · cases z' <;> norm_num [val]
    · exact le_trans (by norm_num [val]) (le_defenderValue (by simp [Z] : (true : Bool) ∈ Z false))
  have hDefTrue : defenderValue val Z true = 5 := by
    refine le_antisymm (defenderValue_le (hZne true) fun z' hz' ↦ ?_) ?_
    · have hzF : z' = false := hz' rfl
      rw [hzF]
    · exact le_trans (by norm_num [val]) (le_defenderValue (by simp [Z] : (false : Bool) ∈ Z true))
  have hOpt : bilevelOptValue val Z = 4 := by
    refine le_antisymm ?_ (le_bilevelOptValue fun b ↦ ?_)
    · rw [← hDefFalse]
      exact bilevelOptValue_le val Z false
    · cases b
      · rw [hDefFalse]
      · rw [hDefTrue]; norm_num
  have hCut : ∀ y' k : Bool, partialInfoCut val Allows y' k = val y' (k && !y') := by
    intro y' k
    have hSet : {w | Allows y' k w} = {k && !y'} := by
      ext w
      simp [Allows]
    rw [partialInfoCut_apply, hSet, Set.image_singleton, csInf_singleton]
  have hMV0 : ∀ y' : Bool, masterVal val Allows (K 0) (by simp [K]) y' = if y' then 5 else 1 := by
    intro y'
    cases y' <;> simp only [K, ite_eq_left, masterVal_apply, Finset.sup'_singleton, hCut, val] <;>
      norm_num
  have hMB0 : partialInfoMasterBound val Allows (K 0) (by simp [K]) = 1 := by
    refine le_antisymm ?_ (le_partialInfoMasterBound (by simp [K]) fun b ↦ ?_)
    · exact le_trans (partialInfoMasterBound_le val Allows (K 0) (by simp [K]) false)
        (le_of_eq (hMV0 false))
    · cases b <;> rw [hMV0] <;> norm_num
  have hMV1 : ∀ n (hn : n ≠ 0) (hKn : (K n).Nonempty) (y' : Bool),
      masterVal val Allows (K n) hKn y' = if y' then 5 else 4 := by
    intro n hn hKn y'
    have hKeq : K n = {true, false} := by simp [K, hn]
    have hSup : (K n).sup' hKn (partialInfoCut val Allows y') =
        max (partialInfoCut val Allows y' true) (partialInfoCut val Allows y' false) := by
      rw [Finset.sup'_congr hKn hKeq (fun _ _ ↦ rfl)]
      rw [Finset.sup'_insert (Finset.singleton_nonempty false)]
      rfl
    rw [masterVal_apply, hSup, hCut, hCut]
    cases y' <;> norm_num [val]
  have hMB1 : ∀ n (hn : n ≠ 0) (hKn : (K n).Nonempty),
      partialInfoMasterBound val Allows (K n) hKn = 4 := by
    intro n hn hKn
    refine le_antisymm ?_ (le_partialInfoMasterBound hKn fun b ↦ ?_)
    · exact le_trans (partialInfoMasterBound_le val Allows (K n) hKn false)
        (le_of_eq (hMV1 n hn hKn false))
    · cases b <;> rw [hMV1 n hn hKn] <;> norm_num
  have hIter : IsCCGIteration val Z Allows K y z L U := by
    refine ⟨by simp [K], ?_, fun n ↦ ?_⟩
    · rw [hOpt]; norm_num [U]
    · by_cases hn : n = 0
      · subst hn
        refine ⟨by simp [K], ?_⟩
        refine ⟨?_, ?_, by simp [y, z, Z], ?_, ?_, ?_⟩
        · rw [hMB0]; simp [L]
        · rw [hMV0 false]; simp [L]
        · rw [hDefFalse]
        · simp only [U, y, z, val, bendersUpperBoundUpdate_apply]; norm_num
        · simp [K, z]
      · have hKn : (K n).Nonempty := by simp [K, hn]
        refine ⟨hKn, ?_⟩
        refine ⟨?_, ?_, by simp [y, z, Z], ?_, ?_, ?_⟩
        · rw [hMB1 n hn hKn]; simp [L, hn]
        · rw [hMV1 n hn hKn false]; simp [L, hn]
        · rw [hDefFalse]
        · simp [U, hn, y, z, val, bendersUpperBoundUpdate_apply]
        · simp [K, hn, z]
  refine ⟨hZne, hValidTight.1, hValidTight.2, hIter, ?_, ?_, ?_, ?_⟩
  · rw [hOpt]; norm_num [L]
  · rw [hOpt]; norm_num [U]
  · rw [hOpt]; simp [L]
  · rw [hOpt]; simp [U]

/-- Sharpness counterexample showing that dropping `IsPartialInfoValid` breaks the lower bound
`partialInfoMasterBound ≤ bilevelOptValue`: on `Bool × Bool` with `Z false = {false, true}`,
`Z true = {false}`, and unprojected cuts `Allows y k w ↔ w = k`, nonemptiness of `Z` and
`{w | Allows y k w}` as well as `IsPartialInfoTight` all hold, yet `IsPartialInfoValid` fails
and `bilevelOptValue val Z = 2 < 10 = partialInfoMasterBound val Allows {true} hK`. -/
theorem exists_bool_invalid_partialInfo_bound_fails :
    ∃ (val : Bool → Bool → ℝ) (Z : Bool → Set Bool) (Allows : Bool → Bool → Bool → Prop)
      (K : Finset Bool) (hK : K.Nonempty),
      (∀ y : Bool, (Z y).Nonempty) ∧
      (∀ y k : Bool, ∃ w : Bool, Allows y k w) ∧
      IsPartialInfoTight val Z Allows ∧
      ¬ IsPartialInfoValid val Z Allows ∧
      bilevelOptValue val Z < partialInfoMasterBound val Allows K hK := by
  let val : Bool → Bool → ℝ := fun y z ↦
    match y, z with
    | false, false => 1
    | false, true => 10
    | true, false => 2
    | true, true => 10
  let Z : Bool → Set Bool := fun y ↦ {z | y = true → z = false}
  let Allows : Bool → Bool → Bool → Prop := fun _ k w ↦ w = k
  let K : Finset Bool := {true}
  have hK : K.Nonempty := ⟨true, Finset.mem_singleton_self true⟩
  have hZne : ∀ y : Bool, (Z y).Nonempty := fun y ↦ ⟨false, fun _ ↦ rfl⟩
  have hAllowsNe : ∀ y k : Bool, ∃ w : Bool, Allows y k w := fun _ k ↦ ⟨k, rfl⟩
  have hTight : IsPartialInfoTight val Z Allows := by
    intro y z _ w hw
    rw [hw]
  have hNotValid : ¬ IsPartialInfoValid val Z Allows := by
    intro hValid
    rcases hValid.2 true true true rfl with ⟨z, hz, hLe⟩
    have hzF : z = false := hz rfl
    rw [hzF] at hLe
    norm_num [val] at hLe
  have hOptLe : bilevelOptValue val Z ≤ 2 := by
    have hDefTrue : defenderValue val Z true ≤ 2 :=
      defenderValue_le (hZne true) fun z hz ↦ by
        have hzF : z = false := hz rfl
        rw [hzF]
    exact le_trans (bilevelOptValue_le val Z true) hDefTrue
  have hCutTrue : ∀ y : Bool, partialInfoCut val Allows y true = 10 := by
    intro y
    have hSet : {w | Allows y true w} = {true} := by
      ext w
      simp [Allows]
    rw [partialInfoCut_apply, hSet, Set.image_singleton, csInf_singleton]
    cases y <;> norm_num [val]
  have hBound : partialInfoMasterBound val Allows K hK = 10 := by
    refine le_antisymm ?_ (le_partialInfoMasterBound hK fun y ↦ ?_)
    · have hLe := partialInfoMasterBound_le val Allows K hK true
      rw [masterVal_apply] at hLe
      simp only [K, Finset.sup'_singleton] at hLe
      rw [hCutTrue true] at hLe
      exact hLe
    · rw [masterVal_apply]
      simp only [K, Finset.sup'_singleton]
      exact le_of_eq (hCutTrue y).symm
  refine ⟨val, Z, Allows, K, hK, hZne, hAllowsNe, hTight, hNotValid, ?_⟩
  linarith

end Witnesses

end Optimization.NetworkInterdiction
