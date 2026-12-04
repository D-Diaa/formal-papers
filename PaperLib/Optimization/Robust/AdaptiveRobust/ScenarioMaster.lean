module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Filter.Extr

import Mathlib.Tactic.FinCases

/-!
# Two-Stage Adaptive Robust Scenario Master and Column-and-Constraint Generation

Primal Column-and-Constraint Generation (CCG) scenario master decomposition for two-stage adaptive
robust optimization over finite scenario sets, together with third-level strong-duality single-level
subproblem merger and outer--inner master approximation bounds:

1. **Adaptive robust objectives and CCG master formulations**: partial and full worst-case recourse
   functions (`PaperLib.Optimization.partialWorstRecourse`,
   `PaperLib.Optimization.fullWorstRecourse`), partial and full adaptive robust objectives
   (`PaperLib.Optimization.partialRobustObj`, `PaperLib.Optimization.adaptiveRobustObj`), epigraph
   CCG master feasible set, objective, and optimal value
   (`PaperLib.Optimization.ccgEpigraphFeasible`, `PaperLib.Optimization.ccgMasterObj`,
   `PaperLib.Optimization.ccgMasterOptVal`), and primal-block CCG master feasible set and objective
   (`PaperLib.Optimization.ccgBlockFeasible`, `PaperLib.Optimization.ccgBlockObj`).
2. **Master equivalence, monotone bounds, exactness, and finite convergence**: equivalence between
   minimizing the epigraph master objective and minimizing the partial robust objective
   (`PaperLib.Optimization.isMinOn_ccgMasterObj_iff`,
   `PaperLib.Optimization.ccgMasterOptVal_eq_sInf_partialRobustObj`), projection and optimal-value
   equivalence with the primal-block master under attained third-level recourse
   (`PaperLib.Optimization.image_fst_ccgBlockFeasible_eq`,
   `PaperLib.Optimization.isMinOn_ccgBlockObj_iff_ccgMasterObj`,
   `PaperLib.Optimization.exists_ccgBlockFeasible_isMinOn_iff`,
   `PaperLib.Optimization.sInf_ccgBlockObj_eq_ccgMasterOptVal`), scenario-subset monotonicity and
   lower/upper bounds (`PaperLib.Optimization.ccgEpigraphFeasible_anti`,
   `PaperLib.Optimization.partialWorstRecourse_mono`,
   `PaperLib.Optimization.partialWorstRecourse_le_fullWorstRecourse`,
   `PaperLib.Optimization.partialRobustObj_mono`,
   `PaperLib.Optimization.partialRobustObj_le_adaptiveRobustObj`,
   `PaperLib.Optimization.ccgMasterOptVal_mono`,
   `PaperLib.Optimization.ccgMasterOptVal_le_sInf_adaptiveRobustObj`,
   `PaperLib.Optimization.sInf_adaptiveRobustObj_le_of_mem`,
   `PaperLib.Optimization.sInf_adaptiveRobustObj_le_min_incumbent`), exact global optimality upon
   scenario repetition (`PaperLib.Optimization.ccg_exact_global_optimal_of_mem`), and finite
   `|I| - |K₀|`-step scenario repetition and global convergence
   (`PaperLib.Optimization.exists_scenario_repeat_le_card_sub`,
   `PaperLib.Optimization.exists_scenario_repeat_le_card`,
   `PaperLib.Optimization.exists_ccg_global_optimal_le_card_sub`).
3. **Tri-level conic-duality merger and outer--inner master approximation**: joint scenario-dual
   feasible set (`PaperLib.Optimization.mergedDualSet`), single-level maximizer characterization
   and attainment under attained third-level strong duality
   (`PaperLib.Optimization.isGreatest_mergedDual_iff`,
   `PaperLib.Optimization.isMaxOn_mergedDual_iff`,
   `PaperLib.Optimization.exists_isGreatest_mergedDual`), supremum equality under unattained
   zero-gap conic strong duality (`PaperLib.Optimization.sSup_mergedDual_eq_fullWorstRecourse`),
   outer--inner master sandwiching and `ε`-optimality
   (`PaperLib.Optimization.partialRobustObj_le_of_forall_le`,
   `PaperLib.Optimization.sInf_partialRobustObj_sandwich`,
   `PaperLib.Optimization.eps_optimal_partialRobustObj_of_gap_le`), an explicit two-scenario
   counterexample showing minimum-over-scenarios fails to upper-bound the multi-scenario master
   value (`PaperLib.Optimization.exists_min_scenario_lt_sInf_partialRobustObj`), and a
   continuous-interval strict CCG tightening benchmark
   (`PaperLib.Optimization.ccg_continuous_interval_strict_tightening`).

## Main declarations

- **Objectives & master formulations**: `PaperLib.Optimization.partialWorstRecourse`,
  `PaperLib.Optimization.partialWorstRecourse_def`,
  `PaperLib.Optimization.partialWorstRecourse_apply`,
  `PaperLib.Optimization.le_partialWorstRecourse`,
  `PaperLib.Optimization.partialWorstRecourse_le_iff`,
  `PaperLib.Optimization.exists_mem_eq_partialWorstRecourse`,
  `PaperLib.Optimization.fullWorstRecourse`, `PaperLib.Optimization.fullWorstRecourse_def`,
  `PaperLib.Optimization.fullWorstRecourse_apply`, `PaperLib.Optimization.le_fullWorstRecourse`,
  `PaperLib.Optimization.fullWorstRecourse_le_iff`,
  `PaperLib.Optimization.exists_eq_fullWorstRecourse`, `PaperLib.Optimization.partialRobustObj`,
  `PaperLib.Optimization.partialRobustObj_def`, `PaperLib.Optimization.partialRobustObj_apply`,
  `PaperLib.Optimization.adaptiveRobustObj`, `PaperLib.Optimization.adaptiveRobustObj_def`,
  `PaperLib.Optimization.adaptiveRobustObj_apply`,
  `PaperLib.Optimization.partialRobustObj_univ_eq_adaptiveRobustObj`,
  `PaperLib.Optimization.ccgEpigraphFeasible`, `PaperLib.Optimization.ccgEpigraphFeasible_def`,
  `PaperLib.Optimization.mem_ccgEpigraphFeasible_iff`, `PaperLib.Optimization.ccgMasterObj`,
  `PaperLib.Optimization.ccgMasterObj_def`, `PaperLib.Optimization.ccgMasterObj_apply`,
  `PaperLib.Optimization.ccgMasterOptVal`, `PaperLib.Optimization.ccgMasterOptVal_def`,
  `PaperLib.Optimization.ccgBlockFeasible`, `PaperLib.Optimization.ccgBlockFeasible_def`,
  `PaperLib.Optimization.mem_ccgBlockFeasible_iff`, `PaperLib.Optimization.ccgBlockObj`,
  `PaperLib.Optimization.ccgBlockObj_def`, `PaperLib.Optimization.ccgBlockObj_apply`.
- **Master equivalence, bounds, exactness & finite convergence**:
  `PaperLib.Optimization.isMinOn_ccgMasterObj_iff`,
  `PaperLib.Optimization.ccgMasterOptVal_eq_sInf_partialRobustObj`,
  `PaperLib.Optimization.image_fst_ccgBlockFeasible_eq`,
  `PaperLib.Optimization.isMinOn_ccgBlockObj_iff_ccgMasterObj`,
  `PaperLib.Optimization.exists_ccgBlockFeasible_isMinOn_iff`,
  `PaperLib.Optimization.sInf_ccgBlockObj_eq_ccgMasterOptVal`,
  `PaperLib.Optimization.sInf_ccgBlockObj_eq_sInf_partialRobustObj`,
  `PaperLib.Optimization.ccgEpigraphFeasible_anti`,
  `PaperLib.Optimization.partialWorstRecourse_mono`,
  `PaperLib.Optimization.partialWorstRecourse_le_fullWorstRecourse`,
  `PaperLib.Optimization.partialRobustObj_mono`,
  `PaperLib.Optimization.partialRobustObj_le_adaptiveRobustObj`,
  `PaperLib.Optimization.ccgMasterOptVal_mono`,
  `PaperLib.Optimization.ccgMasterOptVal_le_sInf_adaptiveRobustObj`,
  `PaperLib.Optimization.sInf_adaptiveRobustObj_le_of_mem`,
  `PaperLib.Optimization.sInf_adaptiveRobustObj_le_min_incumbent`,
  `PaperLib.Optimization.ccg_exact_global_optimal_of_mem`,
  `PaperLib.Optimization.exists_scenario_repeat_le_card_sub`,
  `PaperLib.Optimization.exists_scenario_repeat_le_card`,
  `PaperLib.Optimization.exists_ccg_global_optimal_le_card_sub`.
- **Tri-level duality merger, outer--inner bounds & sharpness witnesses**:
  `PaperLib.Optimization.mergedDualSet`, `PaperLib.Optimization.mergedDualSet_def`,
  `PaperLib.Optimization.mem_mergedDualSet_iff`,
  `PaperLib.Optimization.isGreatest_mergedDual_iff`,
  `PaperLib.Optimization.isMaxOn_mergedDual_iff`,
  `PaperLib.Optimization.exists_isGreatest_mergedDual`,
  `PaperLib.Optimization.sSup_mergedDual_eq_fullWorstRecourse`,
  `PaperLib.Optimization.partialRobustObj_le_of_forall_le`,
  `PaperLib.Optimization.sInf_partialRobustObj_sandwich`,
  `PaperLib.Optimization.eps_optimal_partialRobustObj_of_gap_le`,
  `PaperLib.Optimization.exists_min_scenario_lt_sInf_partialRobustObj`,
  `PaperLib.Optimization.ccg_continuous_interval_strict_tightening`.
-/

public section

namespace PaperLib.Optimization

/-! ### 1. Adaptive robust objectives and epigraph / primal-block CCG masters -/

section Definitions

/-- Partial worst-case second-stage recourse `max_{i ∈ K} Φ(x, i)` at first-stage decision `x`
over a nonempty finite scenario subset `K`. -/
def partialWorstRecourse {X I : Type*} (Φ : X → I → ℝ) (K : Finset I)
    (hK : K.Nonempty) (x : X) : ℝ :=
  K.sup' hK (Φ x)

lemma partialWorstRecourse_def {X I : Type*} (Φ : X → I → ℝ) (K : Finset I)
    (hK : K.Nonempty) (x : X) :
    partialWorstRecourse Φ K hK x = K.sup' hK (Φ x) := by
  rfl

@[simp, grind =]
lemma partialWorstRecourse_apply {X I : Type*} (Φ : X → I → ℝ) (K : Finset I)
    (hK : K.Nonempty) (x : X) :
    partialWorstRecourse Φ K hK x = K.sup' hK (Φ x) := by
  rfl

/-- Every scenario `i ∈ K` has recourse cost bounded above by `partialWorstRecourse Φ K hK x`. -/
theorem le_partialWorstRecourse {X I : Type*} {Φ : X → I → ℝ} {K : Finset I}
    {hK : K.Nonempty} {x : X} {i : I} (hi : i ∈ K) :
    Φ x i ≤ partialWorstRecourse Φ K hK x :=
  Finset.le_sup' (Φ x) hi

/-- `partialWorstRecourse Φ K hK x ≤ η` holds if and only if `Φ x i ≤ η` for every `i ∈ K`. -/
theorem partialWorstRecourse_le_iff {X I : Type*} {Φ : X → I → ℝ} {K : Finset I}
    {hK : K.Nonempty} {x : X} {η : ℝ} :
    partialWorstRecourse Φ K hK x ≤ η ↔ ∀ i ∈ K, Φ x i ≤ η :=
  Finset.sup'_le_iff hK (Φ x)

/-- On any nonempty finite scenario subset `K`, some `i ∈ K` attains
`partialWorstRecourse Φ K hK x`. -/
theorem exists_mem_eq_partialWorstRecourse {X I : Type*} (Φ : X → I → ℝ)
    {K : Finset I} (hK : K.Nonempty) (x : X) :
    ∃ i ∈ K, Φ x i = partialWorstRecourse Φ K hK x := by
  obtain ⟨i, hi, hEq⟩ := Finset.exists_mem_eq_sup' hK (Φ x)
  exact ⟨i, hi, hEq.symm⟩

/-- Full worst-case second-stage recourse `max_{i : I} Φ(x, i)` over a finite nonempty scenario
index type `I`. -/
def fullWorstRecourse {X I : Type*} [Fintype I] [Nonempty I] (Φ : X → I → ℝ) (x : X) : ℝ :=
  partialWorstRecourse Φ Finset.univ Finset.univ_nonempty x

lemma fullWorstRecourse_def {X I : Type*} [Fintype I] [Nonempty I]
    (Φ : X → I → ℝ) (x : X) :
    fullWorstRecourse Φ x = partialWorstRecourse Φ Finset.univ Finset.univ_nonempty x := by
  rfl

@[simp]
lemma fullWorstRecourse_apply {X I : Type*} [Fintype I] [Nonempty I]
    (Φ : X → I → ℝ) (x : X) :
    fullWorstRecourse Φ x = Finset.univ.sup' Finset.univ_nonempty (Φ x) := by
  rfl

/-- Every scenario `i : I` has recourse cost bounded above by `fullWorstRecourse Φ x`. -/
theorem le_fullWorstRecourse {X I : Type*} [Fintype I] [Nonempty I]
    (Φ : X → I → ℝ) (x : X) (i : I) :
    Φ x i ≤ fullWorstRecourse Φ x :=
  le_partialWorstRecourse (Finset.mem_univ i)

/-- `fullWorstRecourse Φ x ≤ η` holds if and only if `Φ x i ≤ η` for every `i : I`. -/
theorem fullWorstRecourse_le_iff {X I : Type*} [Fintype I] [Nonempty I]
    {Φ : X → I → ℝ} {x : X} {η : ℝ} :
    fullWorstRecourse Φ x ≤ η ↔ ∀ i : I, Φ x i ≤ η := by
  rw [fullWorstRecourse_def, partialWorstRecourse_le_iff]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

/-- Over a finite nonempty scenario type `I`, some scenario `i : I` attains
`fullWorstRecourse Φ x`. -/
theorem exists_eq_fullWorstRecourse {X I : Type*} [Fintype I] [Nonempty I]
    (Φ : X → I → ℝ) (x : X) :
    ∃ i : I, Φ x i = fullWorstRecourse Φ x := by
  obtain ⟨i, _, hEq⟩ :=
    exists_mem_eq_partialWorstRecourse Φ Finset.univ_nonempty x
  exact ⟨i, hEq⟩

/-- Partial adaptive robust objective `c₁(x) + max_{i ∈ K} Φ(x, i)` over a nonempty finite
scenario subset `K`. -/
def partialRobustObj {X I : Type*} (c₁ : X → ℝ) (Φ : X → I → ℝ)
    (K : Finset I) (hK : K.Nonempty) (x : X) : ℝ :=
  c₁ x + partialWorstRecourse Φ K hK x

lemma partialRobustObj_def {X I : Type*} (c₁ : X → ℝ) (Φ : X → I → ℝ)
    (K : Finset I) (hK : K.Nonempty) (x : X) :
    partialRobustObj c₁ Φ K hK x = c₁ x + partialWorstRecourse Φ K hK x := by
  rfl

@[simp, grind =]
lemma partialRobustObj_apply {X I : Type*} (c₁ : X → ℝ) (Φ : X → I → ℝ)
    (K : Finset I) (hK : K.Nonempty) (x : X) :
    partialRobustObj c₁ Φ K hK x = c₁ x + K.sup' hK (Φ x) := by
  rfl

/-- True two-stage adaptive robust objective `c₁(x) + max_{i : I} Φ(x, i)` over a finite nonempty
scenario index type `I`. -/
def adaptiveRobustObj {X I : Type*} [Fintype I] [Nonempty I]
    (c₁ : X → ℝ) (Φ : X → I → ℝ) (x : X) : ℝ :=
  c₁ x + fullWorstRecourse Φ x

lemma adaptiveRobustObj_def {X I : Type*} [Fintype I] [Nonempty I]
    (c₁ : X → ℝ) (Φ : X → I → ℝ) (x : X) :
    adaptiveRobustObj c₁ Φ x = c₁ x + fullWorstRecourse Φ x := by
  rfl

@[simp, grind =]
lemma adaptiveRobustObj_apply {X I : Type*} [Fintype I] [Nonempty I]
    (c₁ : X → ℝ) (Φ : X → I → ℝ) (x : X) :
    adaptiveRobustObj c₁ Φ x = c₁ x + Finset.univ.sup' Finset.univ_nonempty (Φ x) := by
  rfl

/-- Over the full scenario set `Finset.univ`, `partialRobustObj` coincides with
`adaptiveRobustObj`. -/
theorem partialRobustObj_univ_eq_adaptiveRobustObj {X I : Type*} [Fintype I] [Nonempty I]
    (c₁ : X → ℝ) (Φ : X → I → ℝ) (x : X) :
    partialRobustObj c₁ Φ Finset.univ Finset.univ_nonempty x = adaptiveRobustObj c₁ Φ x := by
  rfl

/-- Epigraph Column-and-Constraint Generation (CCG) master feasible set
`{(x, η) ∈ X × ℝ | x ∈ X₀ ∧ ∀ i ∈ K, Φ x i ≤ η}`. -/
def ccgEpigraphFeasible {X I : Type*} (X₀ : Set X) (Φ : X → I → ℝ)
    (K : Finset I) : Set (X × ℝ) :=
  {p | p.1 ∈ X₀ ∧ ∀ i ∈ K, Φ p.1 i ≤ p.2}

lemma ccgEpigraphFeasible_def {X I : Type*} (X₀ : Set X) (Φ : X → I → ℝ)
    (K : Finset I) :
    ccgEpigraphFeasible X₀ Φ K = {p | p.1 ∈ X₀ ∧ ∀ i ∈ K, Φ p.1 i ≤ p.2} := by
  rfl

@[grind =]
lemma mem_ccgEpigraphFeasible_iff {X I : Type*} {X₀ : Set X} {Φ : X → I → ℝ}
    {K : Finset I} {p : X × ℝ} :
    p ∈ ccgEpigraphFeasible X₀ Φ K ↔ p.1 ∈ X₀ ∧ ∀ i ∈ K, Φ p.1 i ≤ p.2 :=
  Iff.rfl

/-- Epigraph CCG master objective `(x, η) ↦ c₁ x + η`. -/
def ccgMasterObj {X : Type*} (c₁ : X → ℝ) (p : X × ℝ) : ℝ :=
  c₁ p.1 + p.2

lemma ccgMasterObj_def {X : Type*} (c₁ : X → ℝ) (p : X × ℝ) :
    ccgMasterObj c₁ p = c₁ p.1 + p.2 := by
  rfl

@[simp, grind =]
lemma ccgMasterObj_apply {X : Type*} (c₁ : X → ℝ) (p : X × ℝ) :
    ccgMasterObj c₁ p = c₁ p.1 + p.2 := by
  rfl

/-- Optimal objective value `inf {c₁ x + η | (x, η) ∈ ccgEpigraphFeasible X₀ Φ K}` of the
epigraph CCG scenario master problem. -/
noncomputable def ccgMasterOptVal {X I : Type*} (X₀ : Set X) (c₁ : X → ℝ)
    (Φ : X → I → ℝ) (K : Finset I) : ℝ :=
  sInf (ccgMasterObj c₁ '' ccgEpigraphFeasible X₀ Φ K)

lemma ccgMasterOptVal_def {X I : Type*} (X₀ : Set X) (c₁ : X → ℝ)
    (Φ : X → I → ℝ) (K : Finset I) :
    ccgMasterOptVal X₀ c₁ Φ K = sInf (ccgMasterObj c₁ '' ccgEpigraphFeasible X₀ Φ K) := by
  rfl

/-- Primal-block CCG master feasible set
`{(x, η, y) ∈ X × ℝ × (I → W) | x ∈ X₀ ∧ ∀ i ∈ K, y i ∈ Y x i ∧ c₂ x i (y i) ≤ η}`
introducing explicit recourse variables `y i` for enumerated scenarios `i ∈ K`. -/
def ccgBlockFeasible {X I W : Type*} (X₀ : Set X) (Y : X → I → Set W)
    (c₂ : X → I → W → ℝ) (K : Finset I) : Set (X × ℝ × (I → W)) :=
  {q | q.1 ∈ X₀ ∧ ∀ i ∈ K, q.2.2 i ∈ Y q.1 i ∧ c₂ q.1 i (q.2.2 i) ≤ q.2.1}

lemma ccgBlockFeasible_def {X I W : Type*} (X₀ : Set X) (Y : X → I → Set W)
    (c₂ : X → I → W → ℝ) (K : Finset I) :
    ccgBlockFeasible X₀ Y c₂ K =
      {q | q.1 ∈ X₀ ∧ ∀ i ∈ K, q.2.2 i ∈ Y q.1 i ∧ c₂ q.1 i (q.2.2 i) ≤ q.2.1} := by
  rfl

@[grind =]
lemma mem_ccgBlockFeasible_iff {X I W : Type*} {X₀ : Set X} {Y : X → I → Set W}
    {c₂ : X → I → W → ℝ} {K : Finset I} {q : X × ℝ × (I → W)} :
    q ∈ ccgBlockFeasible X₀ Y c₂ K ↔
      q.1 ∈ X₀ ∧ ∀ i ∈ K, q.2.2 i ∈ Y q.1 i ∧ c₂ q.1 i (q.2.2 i) ≤ q.2.1 :=
  Iff.rfl

/-- Primal-block CCG master objective `(x, η, y) ↦ c₁ x + η`. -/
def ccgBlockObj {X I W : Type*} (c₁ : X → ℝ) (q : X × ℝ × (I → W)) : ℝ :=
  c₁ q.1 + q.2.1

lemma ccgBlockObj_def {X I W : Type*} (c₁ : X → ℝ) (q : X × ℝ × (I → W)) :
    ccgBlockObj c₁ q = c₁ q.1 + q.2.1 := by
  rfl

@[simp, grind =]
lemma ccgBlockObj_apply {X I W : Type*} (c₁ : X → ℝ) (q : X × ℝ × (I → W)) :
    ccgBlockObj c₁ q = c₁ q.1 + q.2.1 := by
  rfl

end Definitions

/-! ### 2. Epigraph and primal-block master equivalence, monotonicity, and finite convergence -/

section MasterEquivalence

/-- Over any nonempty scenario subset `K`, a pair `p = (x, η)` is feasible and minimizes
`ccgMasterObj c₁` on `ccgEpigraphFeasible X₀ Φ K` if and only if `x ∈ X₀`,
`η = partialWorstRecourse Φ K hK x`, and `x` minimizes `partialRobustObj c₁ Φ K hK` on `X₀`. -/
theorem isMinOn_ccgMasterObj_iff {X I : Type*} {X₀ : Set X} {c₁ : X → ℝ}
    {Φ : X → I → ℝ} {K : Finset I} (hK : K.Nonempty) (p : X × ℝ) :
    (p ∈ ccgEpigraphFeasible X₀ Φ K ∧
        IsMinOn (ccgMasterObj c₁) (ccgEpigraphFeasible X₀ Φ K) p) ↔
      (p.1 ∈ X₀ ∧ p.2 = partialWorstRecourse Φ K hK p.1 ∧
        IsMinOn (partialRobustObj c₁ Φ K hK) X₀ p.1) := by
  constructor
  · rintro ⟨hp, hMin⟩
    have hlo : partialWorstRecourse Φ K hK p.1 ≤ p.2 :=
      partialWorstRecourse_le_iff.mpr hp.2
    have htight_mem : (p.1, partialWorstRecourse Φ K hK p.1) ∈ ccgEpigraphFeasible X₀ Φ K :=
      ⟨hp.1, fun i hi ↦ show Φ p.1 i ≤ partialWorstRecourse Φ K hK p.1 from
        le_partialWorstRecourse hi⟩
    have hhi_obj : ccgMasterObj c₁ p ≤ ccgMasterObj c₁ (p.1, partialWorstRecourse Φ K hK p.1) :=
      hMin htight_mem
    rw [ccgMasterObj_apply, ccgMasterObj_apply] at hhi_obj
    have hEq : p.2 = partialWorstRecourse Φ K hK p.1 := by linarith
    refine ⟨hp.1, hEq, fun x hx ↦ ?_⟩
    change partialRobustObj c₁ Φ K hK p.1 ≤ partialRobustObj c₁ Φ K hK x
    have hx_mem : (x, partialWorstRecourse Φ K hK x) ∈ ccgEpigraphFeasible X₀ Φ K :=
      ⟨hx, fun i hi ↦ show Φ x i ≤ partialWorstRecourse Φ K hK x from
        le_partialWorstRecourse hi⟩
    have hle : ccgMasterObj c₁ p ≤ ccgMasterObj c₁ (x, partialWorstRecourse Φ K hK x) :=
      hMin hx_mem
    rw [ccgMasterObj_apply, ccgMasterObj_apply, hEq] at hle
    rw [partialRobustObj_def, partialRobustObj_def]
    exact hle
  · rintro ⟨hx, hEq, hMinX⟩
    refine ⟨⟨hx, fun i hi ↦ (show Φ p.1 i ≤ partialWorstRecourse Φ K hK p.1 from
      le_partialWorstRecourse hi).trans_eq hEq.symm⟩, fun p' hp' ↦ ?_⟩
    change ccgMasterObj c₁ p ≤ ccgMasterObj c₁ p'
    have hlo' : partialWorstRecourse Φ K hK p'.1 ≤ p'.2 :=
      partialWorstRecourse_le_iff.mpr hp'.2
    have hmin_step : partialRobustObj c₁ Φ K hK p.1 ≤ partialRobustObj c₁ Φ K hK p'.1 :=
      hMinX hp'.1
    rw [partialRobustObj_def, partialRobustObj_def] at hmin_step
    rw [ccgMasterObj_apply, ccgMasterObj_apply, hEq]
    linarith

/-- When `K` and `X₀` are nonempty and `partialRobustObj c₁ Φ K hK` is bounded below on `X₀`, the
epigraph CCG master optimal value equals `sInf (partialRobustObj c₁ Φ K hK '' X₀)`. -/
theorem ccgMasterOptVal_eq_sInf_partialRobustObj {X I : Type*} {X₀ : Set X} {c₁ : X → ℝ}
    {Φ : X → I → ℝ} {K : Finset I} (hK : K.Nonempty) (hX₀ : X₀.Nonempty)
    (hBdd : BddBelow (partialRobustObj c₁ Φ K hK '' X₀)) :
    ccgMasterOptVal X₀ c₁ Φ K = sInf (partialRobustObj c₁ Φ K hK '' X₀) := by
  rw [ccgMasterOptVal_def]
  obtain ⟨m, hm⟩ := hBdd
  have hBddEpi : BddBelow (ccgMasterObj c₁ '' ccgEpigraphFeasible X₀ Φ K) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have hlo : partialWorstRecourse Φ K hK p.1 ≤ p.2 :=
      partialWorstRecourse_le_iff.mpr hp.2
    have hm_le : m ≤ partialRobustObj c₁ Φ K hK p.1 := hm ⟨p.1, hp.1, rfl⟩
    rw [partialRobustObj_def] at hm_le
    rw [ccgMasterObj_apply]
    linarith
  obtain ⟨x₀, hx₀⟩ := hX₀
  have hEpiNe : (ccgMasterObj c₁ '' ccgEpigraphFeasible X₀ Φ K).Nonempty :=
    ⟨ccgMasterObj c₁ (x₀, partialWorstRecourse Φ K hK x₀),
      (x₀, partialWorstRecourse Φ K hK x₀),
      ⟨hx₀, fun i hi ↦ show Φ x₀ i ≤ partialWorstRecourse Φ K hK x₀ from
        le_partialWorstRecourse hi⟩, rfl⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨partialRobustObj c₁ Φ K hK x₀, x₀, hx₀, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx_mem : (x, partialWorstRecourse Φ K hK x) ∈ ccgEpigraphFeasible X₀ Φ K :=
      ⟨hx, fun i hi ↦ show Φ x i ≤ partialWorstRecourse Φ K hK x from
        le_partialWorstRecourse hi⟩
    exact csInf_le hBddEpi ⟨(x, partialWorstRecourse Φ K hK x), hx_mem, rfl⟩
  · refine le_csInf hEpiNe ?_
    rintro _ ⟨p, hp, rfl⟩
    have hlo : partialWorstRecourse Φ K hK p.1 ≤ p.2 :=
      partialWorstRecourse_le_iff.mpr hp.2
    have hsInf_le : sInf (partialRobustObj c₁ Φ K hK '' X₀) ≤ partialRobustObj c₁ Φ K hK p.1 :=
      csInf_le ⟨m, hm⟩ ⟨p.1, hp.1, rfl⟩
    rw [partialRobustObj_def] at hsInf_le
    rw [ccgMasterObj_apply]
    linarith

/-- When `K` is nonempty and the third-level recourse infimum `Φ x i` is attained on `Y x i` for
every `x ∈ X₀` and `i ∈ K`, projecting `ccgBlockFeasible X₀ Y c₂ K` onto `(x, η)` recovers
`ccgEpigraphFeasible X₀ Φ K` exactly. -/
theorem image_fst_ccgBlockFeasible_eq {X I W : Type*} {X₀ : Set X} {Φ : X → I → ℝ}
    {Y : X → I → Set W} {c₂ : X → I → W → ℝ} {K : Finset I} (hK : K.Nonempty)
    (hAtt : ∀ x ∈ X₀, ∀ i ∈ K,
      (∃ y ∈ Y x i, c₂ x i y = Φ x i) ∧ ∀ y ∈ Y x i, Φ x i ≤ c₂ x i y) :
    (fun q : X × ℝ × (I → W) ↦ (q.1, q.2.1)) '' ccgBlockFeasible X₀ Y c₂ K =
      ccgEpigraphFeasible X₀ Φ K := by
  classical
  ext ⟨x, η⟩
  simp only [Set.mem_image, mem_ccgBlockFeasible_iff, mem_ccgEpigraphFeasible_iff]
  constructor
  · rintro ⟨⟨x', η', y⟩, ⟨hx', hblk⟩, hEq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq.symm
    exact ⟨hx', fun i hi ↦ ((hAtt x hx' i hi).2 (y i) (hblk i hi).1).trans (hblk i hi).2⟩
  · rintro ⟨hx, hepi⟩
    obtain ⟨i₀, hi₀⟩ := hK
    obtain ⟨y₀, _, _⟩ := (hAtt x hx i₀ hi₀).1
    let y : I → W := fun i ↦
      if hi : i ∈ K then (hAtt x hx i hi).1.choose else y₀
    refine ⟨(x, η, y), ⟨hx, fun i hi ↦ ?_⟩, rfl⟩
    have hy_spec := (hAtt x hx i hi).1.choose_spec
    dsimp
    simp only [y, hi, ↓reduceDIte]
    exact ⟨hy_spec.1, hy_spec.2.le.trans (hepi i hi)⟩

/-- Under attained third-level recourse over a nonempty scenario subset `K`, a tuple
`q = (x, η, y)` minimizes `ccgBlockObj c₁` on `ccgBlockFeasible X₀ Y c₂ K` if and only if `(x, η)`
minimizes `ccgMasterObj c₁` on `ccgEpigraphFeasible X₀ Φ K`. -/
theorem isMinOn_ccgBlockObj_iff_ccgMasterObj {X I W : Type*} {X₀ : Set X} {c₁ : X → ℝ}
    {Φ : X → I → ℝ} {Y : X → I → Set W} {c₂ : X → I → W → ℝ} {K : Finset I}
    (hK : K.Nonempty)
    (hAtt : ∀ x ∈ X₀, ∀ i ∈ K,
      (∃ y ∈ Y x i, c₂ x i y = Φ x i) ∧ ∀ y ∈ Y x i, Φ x i ≤ c₂ x i y)
    (q : X × ℝ × (I → W)) :
    IsMinOn (ccgBlockObj c₁) (ccgBlockFeasible X₀ Y c₂ K) q ↔
      IsMinOn (ccgMasterObj c₁) (ccgEpigraphFeasible X₀ Φ K) (q.1, q.2.1) := by
  have hImg := image_fst_ccgBlockFeasible_eq hK hAtt
  constructor
  · intro hMin p hp
    rw [← hImg] at hp
    obtain ⟨q', hq', rfl⟩ := hp
    exact hMin hq'
  · intro hMin q' hq'
    have hp' : (q'.1, q'.2.1) ∈ ccgEpigraphFeasible X₀ Φ K := by
      rw [← hImg]
      exact ⟨q', hq', rfl⟩
    exact hMin hp'

/-- Under attained third-level recourse over a nonempty scenario subset `K`, a pair `p = (x, η)`
lifts to a feasible minimizer of `ccgBlockObj c₁` on `ccgBlockFeasible X₀ Y c₂ K` if and only if
`p` is a feasible minimizer of `ccgMasterObj c₁` on `ccgEpigraphFeasible X₀ Φ K`. -/
theorem exists_ccgBlockFeasible_isMinOn_iff {X I W : Type*} {X₀ : Set X} {c₁ : X → ℝ}
    {Φ : X → I → ℝ} {Y : X → I → Set W} {c₂ : X → I → W → ℝ} {K : Finset I}
    (hK : K.Nonempty)
    (hAtt : ∀ x ∈ X₀, ∀ i ∈ K,
      (∃ y ∈ Y x i, c₂ x i y = Φ x i) ∧ ∀ y ∈ Y x i, Φ x i ≤ c₂ x i y)
    (p : X × ℝ) :
    (∃ y : I → W, (p.1, p.2, y) ∈ ccgBlockFeasible X₀ Y c₂ K ∧
        IsMinOn (ccgBlockObj c₁) (ccgBlockFeasible X₀ Y c₂ K) (p.1, p.2, y)) ↔
      (p ∈ ccgEpigraphFeasible X₀ Φ K ∧
        IsMinOn (ccgMasterObj c₁) (ccgEpigraphFeasible X₀ Φ K) p) := by
  rcases p with ⟨x, η⟩
  have hImg := image_fst_ccgBlockFeasible_eq hK hAtt
  constructor
  · rintro ⟨y, hy_mem, hy_min⟩
    have hp_mem : (x, η) ∈ ccgEpigraphFeasible X₀ Φ K := by
      rw [← hImg]
      exact ⟨(x, η, y), hy_mem, rfl⟩
    exact ⟨hp_mem, (isMinOn_ccgBlockObj_iff_ccgMasterObj hK hAtt (x, η, y)).mp hy_min⟩
  · rintro ⟨hp_mem, hp_min⟩
    rw [← hImg] at hp_mem
    obtain ⟨⟨x', η', y⟩, hq_mem, hEq⟩ := hp_mem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq.symm
    exact ⟨y, hq_mem, (isMinOn_ccgBlockObj_iff_ccgMasterObj hK hAtt (x, η, y)).mpr hp_min⟩

/-- Under attained third-level recourse over a nonempty scenario subset `K`, the primal-block CCG
master optimal value coincides with `ccgMasterOptVal X₀ c₁ Φ K`. -/
theorem sInf_ccgBlockObj_eq_ccgMasterOptVal {X I W : Type*} {X₀ : Set X} {c₁ : X → ℝ}
    {Φ : X → I → ℝ} {Y : X → I → Set W} {c₂ : X → I → W → ℝ} {K : Finset I}
    (hK : K.Nonempty)
    (hAtt : ∀ x ∈ X₀, ∀ i ∈ K,
      (∃ y ∈ Y x i, c₂ x i y = Φ x i) ∧ ∀ y ∈ Y x i, Φ x i ≤ c₂ x i y) :
    sInf (ccgBlockObj c₁ '' ccgBlockFeasible X₀ Y c₂ K) =
      ccgMasterOptVal X₀ c₁ Φ K := by
  have hImgObj :
      ccgBlockObj c₁ '' ccgBlockFeasible X₀ Y c₂ K =
        ccgMasterObj c₁ '' ccgEpigraphFeasible X₀ Φ K := by
    rw [← image_fst_ccgBlockFeasible_eq hK hAtt, ← Set.image_comp]
    rfl
  rw [hImgObj, ccgMasterOptVal_def]

/-- Under attained third-level recourse over a nonempty scenario subset `K` with nonempty `X₀` and
lower-bounded `partialRobustObj c₁ Φ K hK`, the primal-block CCG master optimal value equals
`sInf (partialRobustObj c₁ Φ K hK '' X₀)`. -/
theorem sInf_ccgBlockObj_eq_sInf_partialRobustObj {X I W : Type*} {X₀ : Set X} {c₁ : X → ℝ}
    {Φ : X → I → ℝ} {Y : X → I → Set W} {c₂ : X → I → W → ℝ} {K : Finset I}
    (hK : K.Nonempty) (hX₀ : X₀.Nonempty)
    (hBdd : BddBelow (partialRobustObj c₁ Φ K hK '' X₀))
    (hAtt : ∀ x ∈ X₀, ∀ i ∈ K,
      (∃ y ∈ Y x i, c₂ x i y = Φ x i) ∧ ∀ y ∈ Y x i, Φ x i ≤ c₂ x i y) :
    sInf (ccgBlockObj c₁ '' ccgBlockFeasible X₀ Y c₂ K) =
      sInf (partialRobustObj c₁ Φ K hK '' X₀) :=
  (sInf_ccgBlockObj_eq_ccgMasterOptVal hK hAtt).trans
    (ccgMasterOptVal_eq_sInf_partialRobustObj hK hX₀ hBdd)

end MasterEquivalence

section MonotonicityAndBounds

/-- Enlarging the enumerated scenario subset from `K₁` to `K₂ ⊇ K₁` shrinks the epigraph CCG
master feasible set. -/
theorem ccgEpigraphFeasible_anti {X I : Type*} {X₀ : Set X} {Φ : X → I → ℝ}
    {K₁ K₂ : Finset I} (hSub : K₁ ⊆ K₂) :
    ccgEpigraphFeasible X₀ Φ K₂ ⊆ ccgEpigraphFeasible X₀ Φ K₁ :=
  fun _ hp ↦ ⟨hp.1, fun i hi ↦ hp.2 i (hSub hi)⟩

/-- Enlarging the scenario subset `K₁ ⊆ K₂` monotonically increases `partialWorstRecourse`. -/
theorem partialWorstRecourse_mono {X I : Type*} {Φ : X → I → ℝ}
    {K₁ K₂ : Finset I} {hK₁ : K₁.Nonempty} {hK₂ : K₂.Nonempty}
    (hSub : K₁ ⊆ K₂) (x : X) :
    partialWorstRecourse Φ K₁ hK₁ x ≤ partialWorstRecourse Φ K₂ hK₂ x :=
  partialWorstRecourse_le_iff.mpr fun _ hi ↦ le_partialWorstRecourse (hSub hi)

/-- Over any nonempty scenario subset `K`, `partialWorstRecourse Φ K hK x` is bounded above by
`fullWorstRecourse Φ x`. -/
theorem partialWorstRecourse_le_fullWorstRecourse {X I : Type*} [Fintype I] [Nonempty I]
    (Φ : X → I → ℝ) {K : Finset I} (hK : K.Nonempty) (x : X) :
    partialWorstRecourse Φ K hK x ≤ fullWorstRecourse Φ x :=
  partialWorstRecourse_mono (Finset.subset_univ K) x

/-- Enlarging the scenario subset `K₁ ⊆ K₂` monotonically increases `partialRobustObj`. -/
theorem partialRobustObj_mono {X I : Type*} {c₁ : X → ℝ} {Φ : X → I → ℝ}
    {K₁ K₂ : Finset I} {hK₁ : K₁.Nonempty} {hK₂ : K₂.Nonempty}
    (hSub : K₁ ⊆ K₂) (x : X) :
    partialRobustObj c₁ Φ K₁ hK₁ x ≤ partialRobustObj c₁ Φ K₂ hK₂ x :=
  add_le_add_right (partialWorstRecourse_mono hSub x) (c₁ x)

/-- Over any nonempty scenario subset `K`, `partialRobustObj c₁ Φ K hK x` is bounded above by the
true adaptive robust objective `adaptiveRobustObj c₁ Φ x`. -/
theorem partialRobustObj_le_adaptiveRobustObj {X I : Type*} [Fintype I] [Nonempty I]
    (c₁ : X → ℝ) (Φ : X → I → ℝ) {K : Finset I} (hK : K.Nonempty) (x : X) :
    partialRobustObj c₁ Φ K hK x ≤ adaptiveRobustObj c₁ Φ x :=
  add_le_add_right (partialWorstRecourse_le_fullWorstRecourse Φ hK x) (c₁ x)

/-- Adding scenarios (`K₁ ⊆ K₂`) monotonically tightens the epigraph CCG master optimal value
`ccgMasterOptVal`. -/
theorem ccgMasterOptVal_mono {X I : Type*} {X₀ : Set X} {c₁ : X → ℝ} {Φ : X → I → ℝ}
    {K₁ K₂ : Finset I} (hX₀ : X₀.Nonempty) (hK₁ : K₁.Nonempty) (hSub : K₁ ⊆ K₂)
    (hBdd : BddBelow (partialRobustObj c₁ Φ K₁ hK₁ '' X₀)) :
    ccgMasterOptVal X₀ c₁ Φ K₁ ≤ ccgMasterOptVal X₀ c₁ Φ K₂ := by
  have hK₂ : K₂.Nonempty := hK₁.mono hSub
  obtain ⟨m, hm⟩ := hBdd
  have hBdd₂ : BddBelow (partialRobustObj c₁ Φ K₂ hK₂ '' X₀) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (hm ⟨x, hx, rfl⟩).trans (partialRobustObj_mono hSub x)
  rw [ccgMasterOptVal_eq_sInf_partialRobustObj hK₁ hX₀ ⟨m, hm⟩,
    ccgMasterOptVal_eq_sInf_partialRobustObj hK₂ hX₀ hBdd₂]
  refine le_csInf (hX₀.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (csInf_le ⟨m, hm⟩ ⟨x, hx, rfl⟩).trans (partialRobustObj_mono hSub x)

/-- For every nonempty scenario subset `K`, `ccgMasterOptVal X₀ c₁ Φ K` is a valid lower bound on
the true adaptive robust optimal value `sInf (adaptiveRobustObj c₁ Φ '' X₀)`. -/
theorem ccgMasterOptVal_le_sInf_adaptiveRobustObj {X I : Type*} [Fintype I] [Nonempty I]
    {X₀ : Set X} {c₁ : X → ℝ} {Φ : X → I → ℝ} {K : Finset I}
    (hX₀ : X₀.Nonempty) (hK : K.Nonempty)
    (hBdd : BddBelow (partialRobustObj c₁ Φ K hK '' X₀)) :
    ccgMasterOptVal X₀ c₁ Φ K ≤ sInf (adaptiveRobustObj c₁ Φ '' X₀) := by
  obtain ⟨m, hm⟩ := hBdd
  have hBddFull : BddBelow (adaptiveRobustObj c₁ Φ '' X₀) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (hm ⟨x, hx, rfl⟩).trans (partialRobustObj_le_adaptiveRobustObj c₁ Φ hK x)
  calc
    ccgMasterOptVal X₀ c₁ Φ K
        ≤ ccgMasterOptVal X₀ c₁ Φ Finset.univ :=
          ccgMasterOptVal_mono hX₀ hK (Finset.subset_univ K) ⟨m, hm⟩
    _ = sInf (partialRobustObj c₁ Φ Finset.univ Finset.univ_nonempty '' X₀) :=
          ccgMasterOptVal_eq_sInf_partialRobustObj Finset.univ_nonempty hX₀ hBddFull
    _ = sInf (adaptiveRobustObj c₁ Φ '' X₀) := rfl

/-- Evaluating `adaptiveRobustObj c₁ Φ` at any feasible first-stage decision `x ∈ X₀` yields a
valid upper bound on `sInf (adaptiveRobustObj c₁ Φ '' X₀)`. -/
theorem sInf_adaptiveRobustObj_le_of_mem {X I : Type*} [Fintype I] [Nonempty I]
    {X₀ : Set X} {c₁ : X → ℝ} {Φ : X → I → ℝ} {x : X}
    (hBdd : BddBelow (adaptiveRobustObj c₁ Φ '' X₀)) (hx : x ∈ X₀) :
    sInf (adaptiveRobustObj c₁ Φ '' X₀) ≤ adaptiveRobustObj c₁ Φ x :=
  csInf_le hBdd ⟨x, hx, rfl⟩

/-- Updating an upper bound `ub` with a newly evaluated feasible candidate `x ∈ X₀` via
`min ub (adaptiveRobustObj c₁ Φ x)` preserves upper-bound validity and improves upon
`adaptiveRobustObj c₁ Φ x`. -/
theorem sInf_adaptiveRobustObj_le_min_incumbent {X I : Type*} [Fintype I] [Nonempty I]
    {X₀ : Set X} {c₁ : X → ℝ} {Φ : X → I → ℝ} {x : X} {ub : ℝ}
    (hBdd : BddBelow (adaptiveRobustObj c₁ Φ '' X₀)) (hx : x ∈ X₀)
    (hub : sInf (adaptiveRobustObj c₁ Φ '' X₀) ≤ ub) :
    sInf (adaptiveRobustObj c₁ Φ '' X₀) ≤ min ub (adaptiveRobustObj c₁ Φ x) ∧
      min ub (adaptiveRobustObj c₁ Φ x) ≤ adaptiveRobustObj c₁ Φ x :=
  ⟨le_min hub (sInf_adaptiveRobustObj_le_of_mem hBdd hx), min_le_right _ _⟩

end MonotonicityAndBounds

section ExactnessAndTermination

/-- **Exact global optimality upon scenario repetition**: if `p = (x*, η*)` is feasible and
minimizes `ccgMasterObj c₁` on `ccgEpigraphFeasible X₀ Φ K`, and a worst-case scenario `iStar`
attaining `Φ x* iStar = fullWorstRecourse Φ x*` already belongs to `K`, then `η*` equals the full
worst-case recourse, the master objective equals `adaptiveRobustObj c₁ Φ x*` (zero optimality gap),
and `x*` globally minimizes `adaptiveRobustObj c₁ Φ` on `X₀`. -/
theorem ccg_exact_global_optimal_of_mem {X I : Type*} [Fintype I] [Nonempty I]
    {X₀ : Set X} {c₁ : X → ℝ} {Φ : X → I → ℝ} {K : Finset I}
    {p : X × ℝ} {iStar : I}
    (hp : p ∈ ccgEpigraphFeasible X₀ Φ K)
    (hMin : IsMinOn (ccgMasterObj c₁) (ccgEpigraphFeasible X₀ Φ K) p)
    (hiStar : Φ p.1 iStar = fullWorstRecourse Φ p.1)
    (hMem : iStar ∈ K) :
    p.2 = fullWorstRecourse Φ p.1 ∧
      ccgMasterObj c₁ p = adaptiveRobustObj c₁ Φ p.1 ∧
      IsMinOn (adaptiveRobustObj c₁ Φ) X₀ p.1 := by
  have hlo : fullWorstRecourse Φ p.1 ≤ p.2 :=
    hiStar ▸ hp.2 iStar hMem
  have hfull_mem : (p.1, fullWorstRecourse Φ p.1) ∈ ccgEpigraphFeasible X₀ Φ K :=
    ⟨hp.1, fun i _ ↦ le_fullWorstRecourse Φ p.1 i⟩
  have hhi_obj : ccgMasterObj c₁ p ≤ ccgMasterObj c₁ (p.1, fullWorstRecourse Φ p.1) :=
    hMin hfull_mem
  rw [ccgMasterObj_apply, ccgMasterObj_apply] at hhi_obj
  have hEq : p.2 = fullWorstRecourse Φ p.1 := by linarith
  have hObjEq : ccgMasterObj c₁ p = adaptiveRobustObj c₁ Φ p.1 := by
    rw [ccgMasterObj_apply, adaptiveRobustObj_def, hEq]
  refine ⟨hEq, hObjEq, fun x hx ↦ ?_⟩
  have hx_mem : (x, fullWorstRecourse Φ x) ∈ ccgEpigraphFeasible X₀ Φ K :=
    ⟨hx, fun i _ ↦ le_fullWorstRecourse Φ x i⟩
  have hle := hMin hx_mem
  rw [hObjEq] at hle
  exact hle

/-- **Finite `|I| - |K₀|`-step scenario repetition**: for any monotone sequence of scenario
subsets `KSeq : ℕ → Finset I` over a finite type `I` satisfying `KSeq t ⊆ KSeq (t + 1)` and
`iSeq t ∈ KSeq (t + 1)` at every iteration `t`, some iterate `t ≤ Fintype.card I - (KSeq 0).card`
repeats an already-enumerated scenario (`iSeq t ∈ KSeq t`). -/
theorem exists_scenario_repeat_le_card_sub {I : Type*} [Fintype I]
    {KSeq : ℕ → Finset I} {iSeq : ℕ → I}
    (hStep : ∀ t, KSeq t ⊆ KSeq (t + 1) ∧ iSeq t ∈ KSeq (t + 1)) :
    ∃ t ≤ Fintype.card I - (KSeq 0).card, iSeq t ∈ KSeq t := by
  classical
  by_contra hNo
  push Not at hNo
  let N : ℕ := Fintype.card I - (KSeq 0).card
  have hCardGrow : ∀ t ≤ N + 1, (KSeq 0).card + t ≤ (KSeq t).card := by
    intro t
    induction t with
    | zero =>
      intro _
      omega
    | succ t ih =>
      intro ht1
      have ht : t ≤ N := by omega
      have hNotMem : iSeq t ∉ KSeq t := hNo t ht
      have hSubIns : insert (iSeq t) (KSeq t) ⊆ KSeq (t + 1) :=
        Finset.insert_subset_iff.mpr ⟨(hStep t).2, (hStep t).1⟩
      have hInsCard : (KSeq t).card + 1 ≤ (KSeq (t + 1)).card := by
        rw [← Finset.card_insert_of_notMem hNotMem]
        exact Finset.card_le_card hSubIns
      have hPrev := ih (by omega)
      omega
  have hAtN1 := hCardGrow (N + 1) le_rfl
  have hBound0 : (KSeq 0).card ≤ Fintype.card I := Finset.card_le_univ (KSeq 0)
  have hBoundN1 : (KSeq (N + 1)).card ≤ Fintype.card I := Finset.card_le_univ (KSeq (N + 1))
  omega

/-- Corollary of `exists_scenario_repeat_le_card_sub`: some iterate `t ≤ Fintype.card I` repeats an
already-enumerated scenario `iSeq t ∈ KSeq t`. -/
theorem exists_scenario_repeat_le_card {I : Type*} [Fintype I]
    {KSeq : ℕ → Finset I} {iSeq : ℕ → I}
    (hStep : ∀ t, KSeq t ⊆ KSeq (t + 1) ∧ iSeq t ∈ KSeq (t + 1)) :
    ∃ t ≤ Fintype.card I, iSeq t ∈ KSeq t := by
  obtain ⟨t, ht, hMem⟩ := exists_scenario_repeat_le_card_sub hStep
  exact ⟨t, ht.trans (Nat.sub_le _ _), hMem⟩

/-- **Finite-step global convergence of Column-and-Constraint Generation**: if at each step `t`
the iterate `pSeq t` is feasible and minimizes `ccgMasterObj c₁` on
`ccgEpigraphFeasible X₀ Φ (KSeq t)`, `iSeq t` maximizes `Φ (pSeq t).1` over `I`, and
`KSeq (t + 1)` retains `KSeq t` while adding `iSeq t`, then within at most
`Fintype.card I - (KSeq 0).card` iterations some iterate `(pSeq t).1` is certified globally
optimal for `adaptiveRobustObj c₁ Φ` on `X₀` with zero optimality gap. -/
theorem exists_ccg_global_optimal_le_card_sub {X I : Type*} [Fintype I] [Nonempty I]
    {X₀ : Set X} {c₁ : X → ℝ} {Φ : X → I → ℝ}
    {KSeq : ℕ → Finset I} {pSeq : ℕ → X × ℝ} {iSeq : ℕ → I}
    (hStep : ∀ t, KSeq t ⊆ KSeq (t + 1) ∧ iSeq t ∈ KSeq (t + 1))
    (hFeas : ∀ t, pSeq t ∈ ccgEpigraphFeasible X₀ Φ (KSeq t))
    (hMin : ∀ t, IsMinOn (ccgMasterObj c₁) (ccgEpigraphFeasible X₀ Φ (KSeq t)) (pSeq t))
    (hSubprob : ∀ t, Φ (pSeq t).1 (iSeq t) = fullWorstRecourse Φ (pSeq t).1) :
    ∃ t ≤ Fintype.card I - (KSeq 0).card,
      iSeq t ∈ KSeq t ∧
        (pSeq t).1 ∈ X₀ ∧
        (pSeq t).2 = fullWorstRecourse Φ (pSeq t).1 ∧
        ccgMasterObj c₁ (pSeq t) = adaptiveRobustObj c₁ Φ (pSeq t).1 ∧
        IsMinOn (adaptiveRobustObj c₁ Φ) X₀ (pSeq t).1 := by
  obtain ⟨t, ht, hRep⟩ := exists_scenario_repeat_le_card_sub hStep
  obtain ⟨hη, hObj, hOpt⟩ :=
    ccg_exact_global_optimal_of_mem (hFeas t) (hMin t) (hSubprob t) hRep
  exact ⟨t, ht, hRep, (hFeas t).1, hη, hObj, hOpt⟩

end ExactnessAndTermination

/-! ### 3. Tri-level conic-duality merger, outer--inner master bounds, and sharpness witnesses -/

section TrilevelDualityAndOuterInner

/-- Joint scenario-and-dual feasible set `{(i, λ) ∈ I × Λ | λ ∈ D x i}` merging the second-level
scenario choice with the third-level dual feasible set at first-stage decision `x`. -/
def mergedDualSet {X I Λ : Type*} (D : X → I → Set Λ) (x : X) : Set (I × Λ) :=
  {p | p.2 ∈ D x p.1}

lemma mergedDualSet_def {X I Λ : Type*} (D : X → I → Set Λ) (x : X) :
    mergedDualSet D x = {p | p.2 ∈ D x p.1} := by
  rfl

@[simp, grind =]
lemma mem_mergedDualSet_iff {X I Λ : Type*} {D : X → I → Set Λ} {x : X} {p : I × Λ} :
    p ∈ mergedDualSet D x ↔ p.2 ∈ D x p.1 :=
  Iff.rfl

/-- **Attained third-level strong-duality merger (`IsGreatest` form)**: when every scenario `i : I`
satisfies weak duality `∀ λ ∈ D x i, d x i λ ≤ Φ x i` and dual attainment
`∃ λ ∈ D x i, d x i λ = Φ x i`, a pair `pStar = (i*, λ*)` belongs to `mergedDualSet D x` and
attains the greatest value of `(i, λ) ↦ d x i λ` on `mergedDualSet D x` if and only if
`λ* ∈ D x i*`, `d x i* λ* = Φ x i*`, and `Φ x i* = fullWorstRecourse Φ x`. -/
theorem isGreatest_mergedDual_iff {X I Λ : Type*} [Fintype I] [Nonempty I]
    {D : X → I → Set Λ} {d : X → I → Λ → ℝ} {Φ : X → I → ℝ} {x : X}
    (hDual : ∀ i : I, (∀ lam ∈ D x i, d x i lam ≤ Φ x i) ∧
      ∃ lam ∈ D x i, d x i lam = Φ x i)
    (pStar : I × Λ) :
    (pStar ∈ mergedDualSet D x ∧
        IsGreatest ((fun p : I × Λ ↦ d x p.1 p.2) '' mergedDualSet D x)
          (d x pStar.1 pStar.2)) ↔
      (pStar.2 ∈ D x pStar.1 ∧ d x pStar.1 pStar.2 = Φ x pStar.1 ∧
        Φ x pStar.1 = fullWorstRecourse Φ x) := by
  constructor
  · rintro ⟨hp, _, hUpper⟩
    have hWeak : d x pStar.1 pStar.2 ≤ Φ x pStar.1 := (hDual pStar.1).1 pStar.2 hp
    have hLeFull : Φ x pStar.1 ≤ fullWorstRecourse Φ x := le_fullWorstRecourse Φ x pStar.1
    obtain ⟨i₀, hi₀⟩ := exists_eq_fullWorstRecourse Φ x
    obtain ⟨lam₀, hlam₀_mem, hlam₀_eq⟩ := (hDual i₀).2
    have hFullLe : fullWorstRecourse Φ x ≤ d x pStar.1 pStar.2 := by
      have hMemImg : d x i₀ lam₀ ∈ (fun p : I × Λ ↦ d x p.1 p.2) '' mergedDualSet D x :=
        ⟨(i₀, lam₀), hlam₀_mem, rfl⟩
      have hle := hUpper hMemImg
      linarith
    exact ⟨hp, by linarith, by linarith⟩
  · rintro ⟨hMem, hdEq, hΦEq⟩
    refine ⟨hMem, ⟨pStar, hMem, rfl⟩, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    calc
      d x p.1 p.2 ≤ Φ x p.1 := (hDual p.1).1 p.2 hp
      _ ≤ fullWorstRecourse Φ x := le_fullWorstRecourse Φ x p.1
      _ = d x pStar.1 pStar.2 := by linarith

/-- **Attained third-level strong-duality merger (`IsMaxOn` form)**: `pStar` is feasible and
maximizes `(i, λ) ↦ d x i λ` on `mergedDualSet D x` if and only if `pStar.2 ∈ D x pStar.1`,
`d x pStar.1 pStar.2 = Φ x pStar.1`, and `Φ x pStar.1 = fullWorstRecourse Φ x`. -/
theorem isMaxOn_mergedDual_iff {X I Λ : Type*} [Fintype I] [Nonempty I]
    {D : X → I → Set Λ} {d : X → I → Λ → ℝ} {Φ : X → I → ℝ} {x : X}
    (hDual : ∀ i : I, (∀ lam ∈ D x i, d x i lam ≤ Φ x i) ∧
      ∃ lam ∈ D x i, d x i lam = Φ x i)
    (pStar : I × Λ) :
    (pStar ∈ mergedDualSet D x ∧
        IsMaxOn (fun p : I × Λ ↦ d x p.1 p.2) (mergedDualSet D x) pStar) ↔
      (pStar.2 ∈ D x pStar.1 ∧ d x pStar.1 pStar.2 = Φ x pStar.1 ∧
        Φ x pStar.1 = fullWorstRecourse Φ x) := by
  rw [← isGreatest_mergedDual_iff hDual pStar]
  refine and_congr_right fun hp ↦ ⟨fun hMax ↦ ⟨⟨pStar, hp, rfl⟩, ?_⟩, fun hGreat q hq ↦ ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact hMax hq
  · exact hGreat.2 ⟨q, hq, rfl⟩

/-- Under attained third-level strong duality across a finite nonempty scenario set `I`, there
exists a joint maximizer `pStar ∈ mergedDualSet D x` attaining `fullWorstRecourse Φ x`. -/
theorem exists_isGreatest_mergedDual {X I Λ : Type*} [Fintype I] [Nonempty I]
    {D : X → I → Set Λ} {d : X → I → Λ → ℝ} {Φ : X → I → ℝ} {x : X}
    (hDual : ∀ i : I, (∀ lam ∈ D x i, d x i lam ≤ Φ x i) ∧
      ∃ lam ∈ D x i, d x i lam = Φ x i) :
    ∃ pStar ∈ mergedDualSet D x,
      d x pStar.1 pStar.2 = fullWorstRecourse Φ x ∧
        IsGreatest ((fun p : I × Λ ↦ d x p.1 p.2) '' mergedDualSet D x)
          (fullWorstRecourse Φ x) := by
  obtain ⟨iStar, hiStar⟩ := exists_eq_fullWorstRecourse Φ x
  obtain ⟨lamStar, hlam_mem, hlam_eq⟩ := (hDual iStar).2
  have hPair :=
    (isGreatest_mergedDual_iff hDual (iStar, lamStar)).mpr ⟨hlam_mem, hlam_eq, hiStar⟩
  have hVal : d x iStar lamStar = fullWorstRecourse Φ x := hlam_eq.trans hiStar
  exact ⟨(iStar, lamStar), hPair.1, hVal, hVal ▸ hPair.2⟩

/-- **Supremum third-level strong-duality merger**: even when third-level dual optima are not
attained, if each scenario `i : I` has a nonempty bounded-above dual feasible set satisfying zero
duality gap `sSup (d x i '' D x i) = Φ x i`, then `mergedDualSet D x` is nonempty, the merged dual
objective is bounded above on `mergedDualSet D x`, and its supremum equals
`fullWorstRecourse Φ x`. -/
theorem sSup_mergedDual_eq_fullWorstRecourse {X I Λ : Type*} [Fintype I] [Nonempty I]
    {D : X → I → Set Λ} {d : X → I → Λ → ℝ} {Φ : X → I → ℝ} {x : X}
    (hSup : ∀ i : I, (D x i).Nonempty ∧ BddAbove (d x i '' D x i) ∧
      sSup (d x i '' D x i) = Φ x i) :
    (mergedDualSet D x).Nonempty ∧
      BddAbove ((fun p : I × Λ ↦ d x p.1 p.2) '' mergedDualSet D x) ∧
      sSup ((fun p : I × Λ ↦ d x p.1 p.2) '' mergedDualSet D x) =
        fullWorstRecourse Φ x := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  obtain ⟨lam₀, hlam₀⟩ := (hSup i₀).1
  have hNe : (mergedDualSet D x).Nonempty := ⟨(i₀, lam₀), hlam₀⟩
  have hUpper : ∀ v ∈ (fun p : I × Λ ↦ d x p.1 p.2) '' mergedDualSet D x,
      v ≤ fullWorstRecourse Φ x := by
    rintro _ ⟨p, hp, rfl⟩
    calc
      d x p.1 p.2 ≤ sSup (d x p.1 '' D x p.1) :=
        le_csSup (hSup p.1).2.1 ⟨p.2, hp, rfl⟩
      _ = Φ x p.1 := (hSup p.1).2.2
      _ ≤ fullWorstRecourse Φ x := le_fullWorstRecourse Φ x p.1
  have hBdd : BddAbove ((fun p : I × Λ ↦ d x p.1 p.2) '' mergedDualSet D x) :=
    ⟨fullWorstRecourse Φ x, hUpper⟩
  refine ⟨hNe, hBdd, le_antisymm (csSup_le (hNe.image _) hUpper) ?_⟩
  refine fullWorstRecourse_le_iff.mpr fun i ↦ ?_
  rw [← (hSup i).2.2]
  refine csSup_le_csSup hBdd ((hSup i).1.image _) ?_
  rintro _ ⟨lam, hlam, rfl⟩
  exact ⟨(i, lam), hlam, rfl⟩

/-- Pointwise outer-approximation recourse lower bounds `Φ_lo x i ≤ Φ x i` across `i ∈ K` preserve
ordering of `partialRobustObj`. -/
theorem partialRobustObj_le_of_forall_le {X I : Type*} {c₁ : X → ℝ}
    {Φ_lo Φ : X → I → ℝ} {K : Finset I} {hK : K.Nonempty} {x : X}
    (hΦ : ∀ i ∈ K, Φ_lo x i ≤ Φ x i) :
    partialRobustObj c₁ Φ_lo K hK x ≤ partialRobustObj c₁ Φ K hK x := by
  refine add_le_add_right ?_ (c₁ x)
  exact partialWorstRecourse_le_iff.mpr fun i hi ↦
    (hΦ i hi).trans (le_partialWorstRecourse hi)

/-- **Outer--inner master sandwiching**: if an outer-approximation recourse model `Φ_lo` satisfies
`Φ_lo x i ≤ Φ x i` for all `x ∈ X₀` and `i ∈ K`, `partialRobustObj c₁ Φ_lo K hK` is bounded below
on `X₀`, and `xHat ∈ X₀` is any inner-feasible candidate, then the true partial master value
`sInf (partialRobustObj c₁ Φ K hK '' X₀)` is sandwiched between the outer master infimum and
`partialRobustObj c₁ Φ K hK xHat`. -/
theorem sInf_partialRobustObj_sandwich {X I : Type*} {X₀ : Set X} {c₁ : X → ℝ}
    {Φ_lo Φ : X → I → ℝ} {K : Finset I} {hK : K.Nonempty} {xHat : X}
    (hΦ : ∀ x ∈ X₀, ∀ i ∈ K, Φ_lo x i ≤ Φ x i)
    (hBdd : BddBelow (partialRobustObj c₁ Φ_lo K hK '' X₀))
    (hxHat : xHat ∈ X₀) :
    sInf (partialRobustObj c₁ Φ_lo K hK '' X₀) ≤
        sInf (partialRobustObj c₁ Φ K hK '' X₀) ∧
      sInf (partialRobustObj c₁ Φ K hK '' X₀) ≤
        partialRobustObj c₁ Φ K hK xHat := by
  obtain ⟨m, hm⟩ := hBdd
  have hBddTrue : BddBelow (partialRobustObj c₁ Φ K hK '' X₀) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (hm ⟨x, hx, rfl⟩).trans (partialRobustObj_le_of_forall_le (hΦ x hx))
  refine ⟨?_, csInf_le hBddTrue ⟨xHat, hxHat, rfl⟩⟩
  refine le_csInf ⟨partialRobustObj c₁ Φ K hK xHat, xHat, hxHat, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (csInf_le ⟨m, hm⟩ ⟨x, hx, rfl⟩).trans (partialRobustObj_le_of_forall_le (hΦ x hx))

/-- **`ε`-optimality from outer--inner master gap**: if `lb` lower-bounds the outer master infimum
`sInf (partialRobustObj c₁ Φ_lo K hK '' X₀)` and an inner-feasible candidate `xHat ∈ X₀` satisfies
`partialRobustObj c₁ Φ K hK xHat - lb ≤ ε`, then `xHat` is `ε`-optimal for
`partialRobustObj c₁ Φ K hK` on `X₀`. -/
theorem eps_optimal_partialRobustObj_of_gap_le {X I : Type*} {X₀ : Set X} {c₁ : X → ℝ}
    {Φ_lo Φ : X → I → ℝ} {K : Finset I} {hK : K.Nonempty} {xHat : X} {lb ε : ℝ}
    (hΦ : ∀ x ∈ X₀, ∀ i ∈ K, Φ_lo x i ≤ Φ x i)
    (hBdd : BddBelow (partialRobustObj c₁ Φ_lo K hK '' X₀))
    (hxHat : xHat ∈ X₀)
    (hlb : lb ≤ sInf (partialRobustObj c₁ Φ_lo K hK '' X₀))
    (hGap : partialRobustObj c₁ Φ K hK xHat - lb ≤ ε) :
    partialRobustObj c₁ Φ K hK xHat ≤
      sInf (partialRobustObj c₁ Φ K hK '' X₀) + ε := by
  have hLo := (sInf_partialRobustObj_sandwich hΦ hBdd hxHat).1
  linarith

/-- **Failure of minimum-over-scenarios upper bounding for `|K| = 2`**: on `X = Unit` and
`I = Fin 2` with `K = Finset.univ`, `c₁ () = 0`, `Φ () 0 = 0`, and `Φ () 1 = 1`, replacing
`max_{i ∈ K} Φ(x, i)` by `min_{i ∈ K} Φ(x, i)` yields `0`, strictly below the true multi-scenario
master value `sInf (partialRobustObj c₁ Φ Finset.univ Finset.univ_nonempty '' Set.univ) = 1`. -/
theorem exists_min_scenario_lt_sInf_partialRobustObj :
    ∃ (c₁ : Unit → ℝ) (Φ : Unit → Fin 2 → ℝ),
      (Finset.univ : Finset (Fin 2)).card = 2 ∧
        c₁ () + (Finset.univ : Finset (Fin 2)).inf' Finset.univ_nonempty (Φ ()) = 0 ∧
        sInf (partialRobustObj c₁ Φ Finset.univ Finset.univ_nonempty ''
          (Set.univ : Set Unit)) = 1 ∧
        c₁ () + (Finset.univ : Finset (Fin 2)).inf' Finset.univ_nonempty (Φ ()) <
          sInf (partialRobustObj c₁ Φ Finset.univ Finset.univ_nonempty ''
            (Set.univ : Set Unit)) := by
  let c₁ : Unit → ℝ := fun _ ↦ 0
  let Φ : Unit → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 0 else 1
  have hInf : (Finset.univ : Finset (Fin 2)).inf' Finset.univ_nonempty (Φ ()) = 0 := by
    refine le_antisymm ?_ ?_
    · exact (Finset.inf'_le (Φ ()) (Finset.mem_univ (0 : Fin 2))).trans_eq (by simp [Φ])
    · exact (Finset.le_inf'_iff Finset.univ_nonempty (Φ ())).mpr fun i _ ↦ by
        fin_cases i <;> simp [Φ]
  have hSup : (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty (Φ ()) = 1 := by
    refine le_antisymm ?_ ?_
    · exact (Finset.sup'_le_iff Finset.univ_nonempty (Φ ())).mpr fun i _ ↦ by
        fin_cases i <;> simp [Φ]
    · exact (le_of_eq (by simp [Φ] : (1 : ℝ) = Φ () 1)).trans
        (Finset.le_sup' (Φ ()) (Finset.mem_univ (1 : Fin 2)))
  have hImg :
      partialRobustObj c₁ Φ Finset.univ Finset.univ_nonempty '' (Set.univ : Set Unit) = {1} := by
    ext v
    simp [c₁, hSup]
  refine ⟨c₁, Φ, by simp, by simp [c₁, hInf], by rw [hImg, csInf_singleton], ?_⟩
  rw [hImg, csInf_singleton]
  simp [c₁, hInf]

/-- **Continuous-interval CCG strict tightening and one-step global convergence benchmark**: on the
continuous first-stage decision interval `X₀ = Set.Icc (0 : ℝ) 1` with `I = Fin 2`, `c₁ x = x`,
`Φ x 0 = 0`, and `Φ x 1 = 2 - 2 * x`, the single-scenario master over `K₀ = {0}` attains optimal
value `0` at `(0, 0)` where scenario `1` has recourse `2`, while adding scenario `1` strictly
raises `ccgMasterOptVal` from `0` to `1` and shifts the global adaptive robust minimizer to
`x* = 1`. -/
theorem ccg_continuous_interval_strict_tightening :
    let X₀ : Set ℝ := Set.Icc 0 1
    let c₁ : ℝ → ℝ := fun x ↦ x
    let Φ : ℝ → Fin 2 → ℝ := fun x i ↦ if i = 0 then 0 else 2 - 2 * x
    ccgMasterOptVal X₀ c₁ Φ {0} = 0 ∧
      ccgMasterOptVal X₀ c₁ Φ Finset.univ = 1 ∧
      ccgMasterOptVal X₀ c₁ Φ {0} < ccgMasterOptVal X₀ c₁ Φ Finset.univ ∧
      IsMinOn (adaptiveRobustObj c₁ Φ) X₀ 1 := by
  intro X₀ c₁ Φ
  have hX₀_ne : X₀.Nonempty := ⟨0, by simp [X₀]⟩
  have hK₀_ne : ({0} : Finset (Fin 2)).Nonempty := Finset.singleton_nonempty 0
  have hObj0 : ∀ x, partialRobustObj c₁ Φ {0} hK₀_ne x = x := by
    intro x
    simp [c₁, Φ]
  have hBdd0 : BddBelow (partialRobustObj c₁ Φ {0} hK₀_ne '' X₀) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [hObj0]
    exact hx.1
  have hVal0 : ccgMasterOptVal X₀ c₁ Φ {0} = 0 := by
    rw [ccgMasterOptVal_eq_sInf_partialRobustObj hK₀_ne hX₀_ne hBdd0]
    refine le_antisymm ?_ ?_
    · exact (csInf_le hBdd0 ⟨0, by simp [X₀], rfl⟩).trans_eq (hObj0 0)
    · refine le_csInf (hX₀_ne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [hObj0]
      exact hx.1
  have hFullOnX₀ : ∀ x ∈ X₀, adaptiveRobustObj c₁ Φ x = 2 - x := by
    intro x hx
    have hSup : (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty (Φ x) = 2 - 2 * x := by
      refine le_antisymm ?_ ?_
      · refine (Finset.sup'_le_iff Finset.univ_nonempty (Φ x)).mpr fun i _ ↦ ?_
        fin_cases i
        · simp only [Φ, Fin.zero_eta, ↓reduceIte]
          linarith [hx.2]
        · simp [Φ]
      · exact (le_of_eq (by simp [Φ] : 2 - 2 * x = Φ x 1)).trans
          (Finset.le_sup' (Φ x) (Finset.mem_univ (1 : Fin 2)))
    rw [adaptiveRobustObj_apply, hSup]
    dsimp [c₁]
    ring
  have hMin1 : IsMinOn (adaptiveRobustObj c₁ Φ) X₀ 1 := by
    intro x hx
    change adaptiveRobustObj c₁ Φ 1 ≤ adaptiveRobustObj c₁ Φ x
    rw [hFullOnX₀ 1 (by simp [X₀]), hFullOnX₀ x hx]
    linarith [hx.2]
  have hBddUniv : BddBelow (partialRobustObj c₁ Φ Finset.univ Finset.univ_nonempty '' X₀) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [partialRobustObj_univ_eq_adaptiveRobustObj, hFullOnX₀ x hx]
    linarith [hx.2]
  have hValUniv : ccgMasterOptVal X₀ c₁ Φ Finset.univ = 1 := by
    rw [ccgMasterOptVal_eq_sInf_partialRobustObj Finset.univ_nonempty hX₀_ne hBddUniv]
    refine le_antisymm ?_ ?_
    · refine (csInf_le hBddUniv ⟨1, by simp [X₀], rfl⟩).trans_eq ?_
      rw [partialRobustObj_univ_eq_adaptiveRobustObj, hFullOnX₀ 1 (by simp [X₀])]
      norm_num
    · refine le_csInf (hX₀_ne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [partialRobustObj_univ_eq_adaptiveRobustObj, hFullOnX₀ x hx]
      linarith [hx.2]
  exact ⟨hVal0, hValUniv, by linarith, hMin1⟩

end TrilevelDualityAndOuterInner

end PaperLib.Optimization
