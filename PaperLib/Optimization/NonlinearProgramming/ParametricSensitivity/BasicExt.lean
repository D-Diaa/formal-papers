module

public import PaperLib.Optimization.NonlinearProgramming.MFCQ
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Parametric Convex Inequality Programs, Constraint Qualifications, and Local Boundedness

Foundational definitions, slice bridges to `Optimization.NonlinearProgram`, partial MFCQ and LICQ
constraint qualifications, KKT multiplier compactness and uniqueness, Solodov's Slater–MFCQ
equivalence for convex programs, and local uniform compact containment of perturbed feasible sets
for parametric inequality programs
$\min_{z \in Z} \{ f(z, x) \mid g_j(z, x) \le 0 \text{ for all } j \in J \}$.

## Main declarations

Under `PaperLib.Optimization.ParametricIneqProgram`:

- `ParametricIneqProgram`, `feasibleSet`, `optValue`, `minimizerSet`, `activeSet`, `sliceProgram`.
- `HasPartialMFCQ`, `HasPartialLICQ`, `kktMultipliers`, `paramDerivLagrangian`.
- `HasPartialLICQ.hasPartialMFCQ`, `subsingleton_kktMultipliers_of_hasPartialLICQ`,
  `isCompact_kktMultipliers_of_hasPartialMFCQ`,
  `nonempty_kktMultipliers_of_isLocalMinOn_hasPartialMFCQ`.
- `hasPartialMFCQ_of_slater`, `exists_slater_of_hasPartialMFCQ`,
  `exists_ball_subset_compact_of_isCompact_feasibleSet`.
-/

public section

open Filter Set Optimization
open scoped Topology BigOperators ContDiff NNReal

namespace PaperLib.Optimization

/-- A parametric inequality-constrained optimization problem over decision space `Z`, parameter
space `X`, and inequality index type `J`, representing
`min { obj (z, x) | ∀ j : J, con j (z, x) ≤ 0 }`. -/
@[ext]
structure ParametricIneqProgram (Z X J : Type*) where
  /-- Joint objective function `(z, x) ↦ obj (z, x)` minimized with respect to `z`. -/
  obj : Z × X → ℝ
  /-- Parametric inequality constraint functions `(z, x) ↦ con j (z, x)` (`con j (z, x) ≤ 0`). -/
  con : J → Z × X → ℝ

namespace ParametricIneqProgram

section Basic
variable {Z X J : Type*}

/-- The feasible set `{z : Z | ∀ j, P.con j (z, x) ≤ 0}` at parameter `x`. -/
@[expose] def feasibleSet (P : ParametricIneqProgram Z X J) (x : X) : Set Z :=
  {z | ∀ j, P.con j (z, x) ≤ 0}

theorem feasibleSet_def (P : ParametricIneqProgram Z X J) (x : X) :
    P.feasibleSet x = {z | ∀ j, P.con j (z, x) ≤ 0} := rfl

@[grind =] theorem mem_feasibleSet_iff (P : ParametricIneqProgram Z X J) {x : X} {z : Z} :
    z ∈ P.feasibleSet x ↔ ∀ j, P.con j (z, x) ≤ 0 := Iff.rfl

/-- Closedness of `P.feasibleSet x` when all constraint slices `z ↦ P.con j (z, x)` are
continuous. -/
theorem isClosed_feasibleSet [TopologicalSpace Z] (P : ParametricIneqProgram Z X J) {x : X}
    (hcont : ∀ j, Continuous fun z ↦ P.con j (z, x)) : IsClosed (P.feasibleSet x) := by
  rw [feasibleSet_def, Set.ofPred_forall]
  exact isClosed_iInter fun j ↦ isClosed_le (hcont j) continuous_const

/-- Convexity of `P.feasibleSet x` when all constraint slices `z ↦ P.con j (z, x)` are convex
on `Set.univ`. -/
theorem convex_feasibleSet [AddCommMonoid Z] [Module ℝ Z] (P : ParametricIneqProgram Z X J) {x : X}
    (hconv : ∀ j, ConvexOn ℝ Set.univ fun z ↦ P.con j (z, x)) : Convex ℝ (P.feasibleSet x) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab j
  calc P.con j (a • z₁ + b • z₂, x)
      ≤ a * P.con j (z₁, x) + b * P.con j (z₂, x) := (hconv j).2 (mem_univ z₁) (mem_univ z₂)
        ha hb hab
    _ ≤ a * 0 + b * 0 := add_le_add (mul_le_mul_of_nonneg_left (hz₁ j) ha)
        (mul_le_mul_of_nonneg_left (hz₂ j) hb)
    _ = 0 := by ring

/-- The optimal value function `optValue P x = sInf ((fun z ↦ P.obj (z, x)) '' P.feasibleSet x)`. -/
@[expose] noncomputable def optValue (P : ParametricIneqProgram Z X J) (x : X) : ℝ :=
  sInf ((fun z ↦ P.obj (z, x)) '' P.feasibleSet x)

theorem optValue_def (P : ParametricIneqProgram Z X J) :
    P.optValue = fun x ↦ sInf ((fun z ↦ P.obj (z, x)) '' P.feasibleSet x) := rfl

@[simp, grind =] theorem optValue_apply (P : ParametricIneqProgram Z X J) (x : X) :
    P.optValue x = sInf ((fun z ↦ P.obj (z, x)) '' P.feasibleSet x) := rfl

/-- The set of global minimizers of `z ↦ P.obj (z, x)` over `P.feasibleSet x`. -/
@[expose] def minimizerSet (P : ParametricIneqProgram Z X J) (x : X) : Set Z :=
  {z ∈ P.feasibleSet x | IsLeast ((fun w ↦ P.obj (w, x)) '' P.feasibleSet x) (P.obj (z, x))}

theorem minimizerSet_def (P : ParametricIneqProgram Z X J) (x : X) :
    P.minimizerSet x = {z ∈ P.feasibleSet x |
      IsLeast ((fun w ↦ P.obj (w, x)) '' P.feasibleSet x) (P.obj (z, x))} := rfl

@[simp, grind =] theorem mem_minimizerSet_iff (P : ParametricIneqProgram Z X J) {x : X} {z : Z} :
    z ∈ P.minimizerSet x ↔ z ∈ P.feasibleSet x ∧
      IsLeast ((fun w ↦ P.obj (w, x)) '' P.feasibleSet x) (P.obj (z, x)) := Iff.rfl

/-- Every minimizer at `x` belongs to `P.feasibleSet x`. -/
theorem minimizerSet_subset_feasibleSet (P : ParametricIneqProgram Z X J) (x : X) :
    P.minimizerSet x ⊆ P.feasibleSet x := fun _ hz ↦ hz.1

/-- Characterization of `P.minimizerSet x` via `IsMinOn`. -/
theorem mem_minimizerSet_iff_isMinOn (P : ParametricIneqProgram Z X J) {x : X} {z : Z} :
    z ∈ P.minimizerSet x ↔
      z ∈ P.feasibleSet x ∧ IsMinOn (fun w ↦ P.obj (w, x)) (P.feasibleSet x) z :=
  ⟨fun ⟨hz, hleast⟩ ↦ ⟨hz, fun w hw ↦ hleast.2 ⟨w, hw, rfl⟩⟩,
   fun ⟨hz, hmin⟩ ↦ ⟨hz, ⟨z, hz, rfl⟩, by rintro _ ⟨w, hw, rfl⟩; exact hmin hw⟩⟩

/-- At any minimizer `z ∈ P.minimizerSet x`, `P.obj (z, x) = P.optValue x`. -/
theorem obj_eq_optValue_of_mem_minimizerSet {P : ParametricIneqProgram Z X J} {x : X} {z : Z}
    (hz : z ∈ P.minimizerSet x) : P.obj (z, x) = P.optValue x :=
  hz.2.csInf_eq.symm

/-- When `P.feasibleSet x` is compact and `z ↦ P.obj (z, x)` is continuous,
`P.minimizerSet x` coincides with `{z ∈ P.feasibleSet x | P.obj (z, x) = P.optValue x}`. -/
theorem minimizerSet_eq_of_isCompact [TopologicalSpace Z] (P : ParametricIneqProgram Z X J)
    {x : X} (hcomp : IsCompact (P.feasibleSet x))
    (hcont : Continuous fun z ↦ P.obj (z, x)) :
    P.minimizerSet x = {z ∈ P.feasibleSet x | P.obj (z, x) = P.optValue x} := by
  have hbdd : BddBelow ((fun w ↦ P.obj (w, x)) '' P.feasibleSet x) :=
    (hcomp.image hcont).bddBelow
  ext z
  refine ⟨fun hz ↦ ⟨hz.1, P.obj_eq_optValue_of_mem_minimizerSet hz⟩, fun ⟨hz, heq⟩ ↦ ⟨hz, ?_⟩⟩
  refine ⟨⟨z, hz, rfl⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact heq.trans_le (csInf_le hbdd ⟨w, hw, rfl⟩)

/-- When `P.feasibleSet x` is nonempty and compact and `z ↦ P.obj (z, x)` is continuous,
`P.minimizerSet x` is nonempty and compact. -/
theorem nonempty_and_isCompact_minimizerSet_of_isCompact [TopologicalSpace Z]
    (P : ParametricIneqProgram Z X J) {x : X} (hne : (P.feasibleSet x).Nonempty)
    (hcomp : IsCompact (P.feasibleSet x)) (hcont : Continuous fun z ↦ P.obj (z, x)) :
    (P.minimizerSet x).Nonempty ∧ IsCompact (P.minimizerSet x) := by
  obtain ⟨_, ⟨z, hz, rfl⟩, hleast⟩ := (hcomp.image hcont).exists_isLeast (hne.image _)
  refine ⟨⟨z, hz, ⟨z, hz, rfl⟩, hleast⟩, ?_⟩
  rw [P.minimizerSet_eq_of_isCompact hcomp hcont]
  exact hcomp.inter_right (isClosed_eq hcont continuous_const)

/-- Active inequality index set `{j : J | P.con j (z, x) = 0}` at `(z, x)`. -/
@[expose] def activeSet (P : ParametricIneqProgram Z X J) (z : Z) (x : X) : Set J :=
  {j | P.con j (z, x) = 0}

theorem activeSet_def (P : ParametricIneqProgram Z X J) (z : Z) (x : X) :
    P.activeSet z x = {j | P.con j (z, x) = 0} := rfl

@[simp, grind =] theorem mem_activeSet_iff (P : ParametricIneqProgram Z X J) {z : Z} {x : X}
    {j : J} : j ∈ P.activeSet z x ↔ P.con j (z, x) = 0 := Iff.rfl

/-- For finitely many jointly continuous constraints, `activeSet` does not expand near `(z, x)`. -/
theorem eventually_activeSet_subset_of_continuousAt [TopologicalSpace Z] [TopologicalSpace X]
    [Finite J] (P : ParametricIneqProgram Z X J) {z : Z} {x : X}
    (hcont : ∀ j, ContinuousAt (P.con j) (z, x)) :
    ∀ᶠ p : Z × X in 𝓝 (z, x), P.activeSet p.1 p.2 ⊆ P.activeSet z x := by
  have hevt : ∀ᶠ p : Z × X in 𝓝 (z, x), ∀ j : J, P.con j p = 0 → P.con j (z, x) = 0 :=
    Filter.eventually_all.2 fun j ↦ by
      by_cases hj : P.con j (z, x) = 0
      · exact Eventually.of_forall fun _ _ ↦ hj
      · filter_upwards [(hcont j).eventually (isOpen_ne.mem_nhds hj)] with p hp hz
        exact absurd hz hp
  filter_upwards [hevt] with p hp j hj using hp j hj

/-- Slice nonlinear program obtained by fixing parameter `x : X` and negating inequalities to match
`Optimization.NonlinearProgram Z Empty J` (`0 ≤ -P.con j (z, x)`). -/
@[expose] def sliceProgram (P : ParametricIneqProgram Z X J) (x : X) :
    NonlinearProgram Z Empty J where
  obj z := P.obj (z, x)
  eqCon := Empty.elim
  ineqCon j z := -P.con j (z, x)

theorem sliceProgram_def (P : ParametricIneqProgram Z X J) (x : X) :
    P.sliceProgram x = ⟨fun z ↦ P.obj (z, x), Empty.elim, fun j z ↦ -P.con j (z, x)⟩ := rfl

@[simp, grind =] theorem sliceProgram_obj (P : ParametricIneqProgram Z X J) (x : X) (z : Z) :
    (P.sliceProgram x).obj z = P.obj (z, x) := rfl

@[simp, grind =] theorem sliceProgram_eqCon (P : ParametricIneqProgram Z X J) (x : X) (i : Empty) :
    (P.sliceProgram x).eqCon i = fun _ ↦ 0 := Empty.elim i

@[simp, grind =] theorem sliceProgram_ineqCon (P : ParametricIneqProgram Z X J) (x : X) (j : J)
    (z : Z) : (P.sliceProgram x).ineqCon j z = -P.con j (z, x) := rfl

@[grind =] theorem isFeasible_sliceProgram_iff (P : ParametricIneqProgram Z X J) {x : X}
    {z : Z} : (P.sliceProgram x).IsFeasible z ↔ z ∈ P.feasibleSet x := by
  simp [NonlinearProgram.isFeasible_iff, mem_feasibleSet_iff]

theorem feasibleSet_sliceProgram (P : ParametricIneqProgram Z X J) (x : X) :
    (P.sliceProgram x).feasibleSet = P.feasibleSet x := by
  ext z; simp [NonlinearProgram.mem_feasibleSet_iff, mem_feasibleSet_iff]

theorem activeSet_sliceProgram (P : ParametricIneqProgram Z X J) (z : Z) (x : X) :
    (P.sliceProgram x).activeSet z = P.activeSet z x := by
  ext j; simp [NonlinearProgram.mem_activeSet_iff]

end Basic

section CQDefs
variable {Z X J : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Partial Mangasarian–Fromovitz constraint qualification (MFCQ) at `(z, x)`: some
direction `ξ : Z` strictly decreases all active constraint slices `w ↦ P.con j (w, x)` at `z`. -/
@[expose] def HasPartialMFCQ (P : ParametricIneqProgram Z X J) (z : Z) (x : X) : Prop :=
  ∃ ξ : Z, ∀ j ∈ P.activeSet z x, fderiv ℝ (fun w ↦ P.con j (w, x)) z ξ < 0

theorem hasPartialMFCQ_def (P : ParametricIneqProgram Z X J) (z : Z) (x : X) :
    P.HasPartialMFCQ z x =
      (∃ ξ : Z, ∀ j ∈ P.activeSet z x, fderiv ℝ (fun w ↦ P.con j (w, x)) z ξ < 0) := rfl

@[grind =] theorem hasPartialMFCQ_iff (P : ParametricIneqProgram Z X J) (z : Z) (x : X) :
    P.HasPartialMFCQ z x ↔
      ∃ ξ : Z, ∀ j ∈ P.activeSet z x, fderiv ℝ (fun w ↦ P.con j (w, x)) z ξ < 0 := Iff.rfl

private lemma fderiv_neg_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (z : E) : fderiv ℝ (fun w ↦ -φ w) z = -fderiv ℝ φ z :=
  fderiv_fun_neg

/-- Exact equivalence between `HasPartialMFCQ` and `NonlinearProgram.HasMFCQ` of the slice
program. -/
theorem hasPartialMFCQ_iff_hasMFCQ_sliceProgram (P : ParametricIneqProgram Z X J) (z : Z) (x : X) :
    P.HasPartialMFCQ z x ↔ (P.sliceProgram x).HasMFCQ z := by
  rw [hasPartialMFCQ_iff, NonlinearProgram.hasMFCQ_iff, activeSet_sliceProgram]
  have hfneg : ∀ j : J, fderiv ℝ (fun w ↦ (P.sliceProgram x).ineqCon j w) z =
      -(fderiv ℝ (fun w ↦ P.con j (w, x)) z) := fun j ↦ fderiv_neg_fun (fun w ↦ P.con j (w, x)) z
  refine ⟨fun ⟨ξ, hξ⟩ ↦ ⟨linearIndependent_empty_type, ξ, fun i ↦ Empty.elim i, fun j hj ↦ ?_⟩,
    fun ⟨_, ξ, _, hξ⟩ ↦ ⟨ξ, fun j hj ↦ ?_⟩⟩
  · rw [hfneg j, neg_apply, neg_pos]; exact hξ j hj
  · have h := hξ j hj; rwa [hfneg j, neg_apply, neg_pos] at h

/-- Partial Linear Independence Constraint Qualification (LICQ) at `(z, x)`: the active partial
derivatives `fderiv ℝ (fun w ↦ P.con j (w, x)) z` (`j ∈ P.activeSet z x`) are linearly
independent in `StrongDual ℝ Z`. -/
@[expose] def HasPartialLICQ (P : ParametricIneqProgram Z X J) (z : Z) (x : X) : Prop :=
  LinearIndependent ℝ (fun j : P.activeSet z x ↦ fderiv ℝ (fun w ↦ P.con j.1 (w, x)) z)

theorem hasPartialLICQ_def (P : ParametricIneqProgram Z X J) (z : Z) (x : X) :
    P.HasPartialLICQ z x =
      LinearIndependent ℝ (fun j : P.activeSet z x ↦ fderiv ℝ (fun w ↦ P.con j.1 (w, x)) z) :=
  rfl

@[simp, grind =] theorem hasPartialLICQ_iff (P : ParametricIneqProgram Z X J) (z : Z) (x : X) :
    P.HasPartialLICQ z x ↔
      LinearIndependent ℝ (fun j : P.activeSet z x ↦ fderiv ℝ (fun w ↦ P.con j.1 (w, x)) z) :=
  Iff.rfl

/-- Exact equivalence between `HasPartialLICQ` and `NonlinearProgram.HasLICQ` of the slice
program. -/
theorem hasPartialLICQ_iff_hasLICQ_sliceProgram (P : ParametricIneqProgram Z X J) (z : Z) (x : X) :
    P.HasPartialLICQ z x ↔ (P.sliceProgram x).HasLICQ z := by
  rw [hasPartialLICQ_iff, NonlinearProgram.hasLICQ_iff]
  let e : {j : J // (P.sliceProgram x).ineqCon j z = 0} ≃ Empty ⊕
      {j : J // (P.sliceProgram x).ineqCon j z = 0} := (Equiv.emptySum Empty _).symm
  let eA : P.activeSet z x ≃ {j : J // (P.sliceProgram x).ineqCon j z = 0} :=
    Equiv.subtypeEquivRight fun j ↦ by simp [mem_activeSet_iff]
  have hcomp : Sum.elim (fun i : Empty ↦ fderiv ℝ ((P.sliceProgram x).eqCon i) z)
      (fun j : {j : J // (P.sliceProgram x).ineqCon j z = 0} ↦
        fderiv ℝ ((P.sliceProgram x).ineqCon j.1) z) ∘ (eA.trans e) =
      fun j : P.activeSet z x ↦ -(fderiv ℝ (fun w ↦ P.con j.1 (w, x)) z) := by
    ext j v
    change fderiv ℝ (fun w ↦ -P.con j.1 (w, x)) z v = _
    rw [fderiv_neg_fun, neg_apply]
  have hneg_iff : LinearIndependent ℝ (fun j : P.activeSet z x ↦
      -(fderiv ℝ (fun w ↦ P.con j.1 (w, x)) z)) ↔
      LinearIndependent ℝ (fun j : P.activeSet z x ↦ fderiv ℝ (fun w ↦ P.con j.1 (w, x)) z) := by
    rw [linearIndependent_iff', linearIndependent_iff']
    constructor <;> intro h s g hg i hi
    · exact h s g (by simp [smul_neg, Finset.sum_neg_distrib, hg]) i hi
    · have hsum : -(∑ j ∈ s, g j • fderiv ℝ (fun w ↦ P.con j.1 (w, x)) z) = 0 := by
        simpa [smul_neg, Finset.sum_neg_distrib] using hg
      exact h s g (neg_eq_zero.1 hsum) i hi
  rw [← hneg_iff, ← hcomp]
  exact linearIndependent_equiv (eA.trans e)

/-- Partial LICQ implies partial MFCQ when the constraint index type is finite. -/
theorem HasPartialLICQ.hasPartialMFCQ [Finite J] {P : ParametricIneqProgram Z X J} {z : Z} {x : X}
    (hlicq : P.HasPartialLICQ z x) : P.HasPartialMFCQ z x :=
  (P.hasPartialMFCQ_iff_hasMFCQ_sliceProgram z x).2
    ((P.hasPartialLICQ_iff_hasLICQ_sliceProgram z x).1 hlicq).hasMFCQ

/-- Set of nonnegative complementary KKT multipliers `μ : J → ℝ` at `(z, x)`. -/
@[expose] def kktMultipliers [Fintype J] (P : ParametricIneqProgram Z X J) (z : Z) (x : X) :
    Set (J → ℝ) :=
  {μ | (∀ j, 0 ≤ μ j) ∧ (∀ j, μ j * P.con j (z, x) = 0) ∧
    fderiv ℝ (fun w ↦ P.obj (w, x)) z + ∑ j, μ j • fderiv ℝ (fun w ↦ P.con j (w, x)) z = 0}

theorem kktMultipliers_def [Fintype J] (P : ParametricIneqProgram Z X J) (z : Z) (x : X) :
    P.kktMultipliers z x = {μ | (∀ j, 0 ≤ μ j) ∧ (∀ j, μ j * P.con j (z, x) = 0) ∧
      fderiv ℝ (fun w ↦ P.obj (w, x)) z + ∑ j, μ j • fderiv ℝ (fun w ↦ P.con j (w, x)) z = 0} :=
  rfl

@[grind =] theorem mem_kktMultipliers_iff [Fintype J] (P : ParametricIneqProgram Z X J)
    {z : Z} {x : X} {μ : J → ℝ} :
    μ ∈ P.kktMultipliers z x ↔ (∀ j, 0 ≤ μ j) ∧ (∀ j, μ j * P.con j (z, x) = 0) ∧
      fderiv ℝ (fun w ↦ P.obj (w, x)) z + ∑ j, μ j • fderiv ℝ (fun w ↦ P.con j (w, x)) z = 0 :=
  Iff.rfl

/-- Every multiplier in `P.kktMultipliers z x` vanishes off `P.activeSet z x`. -/
theorem eq_zero_of_mem_kktMultipliers_of_not_mem_activeSet [Fintype J]
    {P : ParametricIneqProgram Z X J} {z : Z} {x : X} {μ : J → ℝ}
    (hμ : μ ∈ P.kktMultipliers z x) {j : J} (hj : j ∉ P.activeSet z x) : μ j = 0 :=
  (mul_eq_zero.1 (hμ.2.1 j)).resolve_right hj

/-- Exact slice bridge between `P.kktMultipliers z x` and `IsKKTPoint` for `P.sliceProgram x`
whenever `z ∈ P.feasibleSet x`. -/
theorem mem_kktMultipliers_iff_isKKTPoint_sliceProgram [Fintype J]
    (P : ParametricIneqProgram Z X J) {z : Z} {x : X} (hz : z ∈ P.feasibleSet x)
    (μ : J → ℝ) :
    μ ∈ P.kktMultipliers z x ↔ (P.sliceProgram x).IsKKTPoint z Empty.elim μ := by
  rw [mem_kktMultipliers_iff, NonlinearProgram.isKKTPoint_iff, isFeasible_sliceProgram_iff]
  have hobj : fderiv ℝ (P.sliceProgram x).obj z = fderiv ℝ (fun w ↦ P.obj (w, x)) z := rfl
  have hcon : (∑ j : J, μ j • fderiv ℝ (fun w ↦ (P.sliceProgram x).ineqCon j w) z) =
      -(∑ j : J, μ j • fderiv ℝ (fun w ↦ P.con j (w, x)) z) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change μ j • fderiv ℝ (fun w ↦ -P.con j (w, x)) z = _
    rw [fderiv_neg_fun, smul_neg]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, sliceProgram_ineqCon, mul_neg,
    neg_eq_zero, hobj, hcon, sub_neg_eq_add, hz, true_and]

end CQDefs

section ParamDeriv
variable {Z X J : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Directional derivative of the Lagrangian `L(μ, z, x) = obj (z, x) + ∑ j, μ j * con j (z, x)`
with respect to the parameter `x` along direction `d`. -/
@[expose] noncomputable def paramDerivLagrangian [Fintype J] (P : ParametricIneqProgram Z X J)
    (μ : J → ℝ) (z : Z) (x d : X) : ℝ :=
  fderiv ℝ (fun y ↦ P.obj (z, y)) x d + ∑ j, μ j * fderiv ℝ (fun y ↦ P.con j (z, y)) x d

theorem paramDerivLagrangian_def [Fintype J] (P : ParametricIneqProgram Z X J)
    (μ : J → ℝ) (z : Z) (x d : X) :
    P.paramDerivLagrangian μ z x d =
      fderiv ℝ (fun y ↦ P.obj (z, y)) x d + ∑ j, μ j * fderiv ℝ (fun y ↦ P.con j (z, y)) x d :=
  rfl

@[simp, grind =] theorem paramDerivLagrangian_apply [Fintype J]
    (P : ParametricIneqProgram Z X J) (μ : J → ℝ) (z : Z) (x d : X) :
    P.paramDerivLagrangian μ z x d =
      fderiv ℝ (fun y ↦ P.obj (z, y)) x d + ∑ j, μ j * fderiv ℝ (fun y ↦ P.con j (z, y)) x d :=
  rfl

/-- Parameter derivative of the Lagrangian as a continuous linear map on `X`. -/
noncomputable def paramFDerivLagrangian [Fintype J] (P : ParametricIneqProgram Z X J)
    (μ : J → ℝ) (z : Z) (x : X) : StrongDual ℝ X :=
  fderiv ℝ (fun y ↦ P.obj (z, y)) x + ∑ j, μ j • fderiv ℝ (fun y ↦ P.con j (z, y)) x

@[simp, grind =] theorem paramFDerivLagrangian_apply [Fintype J]
    (P : ParametricIneqProgram Z X J) (μ : J → ℝ) (z : Z) (x d : X) :
    P.paramFDerivLagrangian μ z x d = P.paramDerivLagrangian μ z x d := by
  simp [paramFDerivLagrangian, paramDerivLagrangian]

end ParamDeriv

section MultipliersAndSlater
variable {Z X J : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Under partial LICQ at `(z, x)`, the KKT multiplier set `P.kktMultipliers z x` is a
subsingleton (at most one multiplier vector). -/
theorem subsingleton_kktMultipliers_of_hasPartialLICQ [Fintype J]
    (P : ParametricIneqProgram Z X J) {z : Z} {x : X} (hz : z ∈ P.feasibleSet x)
    (hlicq : P.HasPartialLICQ z x) : (P.kktMultipliers z x).Subsingleton := fun μ₁ hμ₁ μ₂ hμ₂ ↦
  ((NonlinearProgram.IsKKTPoint.unique_multipliers_of_hasLICQ
    ((P.hasPartialLICQ_iff_hasLICQ_sliceProgram z x).1 hlicq)
    ((P.mem_kktMultipliers_iff_isKKTPoint_sliceProgram hz μ₁).1 hμ₁)
    ((P.mem_kktMultipliers_iff_isKKTPoint_sliceProgram hz μ₂).1 hμ₂))).2

/-- Under partial MFCQ at `z ∈ P.feasibleSet x`, `P.kktMultipliers z x` is compact in `J → ℝ`. -/
theorem isCompact_kktMultipliers_of_hasPartialMFCQ [Fintype J]
    (P : ParametricIneqProgram Z X J) {z : Z} {x : X} (hz : z ∈ P.feasibleSet x)
    (hmfcq : P.HasPartialMFCQ z x) : IsCompact (P.kktMultipliers z x) := by
  have hc := (P.sliceProgram x).isCompact_kktMultipliers_of_hasMFCQ
    ((P.hasPartialMFCQ_iff_hasMFCQ_sliceProgram z x).1 hmfcq)
  have heq : P.kktMultipliers z x =
      Prod.snd '' ({p : (Empty → ℝ) × (J → ℝ) | (P.sliceProgram x).IsKKTPoint z p.1 p.2}) := by
    ext μ
    refine ⟨fun hμ ↦ ⟨(Empty.elim, μ),
        (P.mem_kktMultipliers_iff_isKKTPoint_sliceProgram hz μ).1 hμ, rfl⟩,
      fun ⟨⟨m, μ'⟩, hm, hμ'⟩ ↦ ?_⟩
    have hm_eq : m = Empty.elim := Subsingleton.elim m Empty.elim
    subst hμ'
    rw [hm_eq] at hm
    exact (P.mem_kktMultipliers_iff_isKKTPoint_sliceProgram hz μ').2 hm
  rw [heq]
  exact hc.image continuous_snd

/-- Under partial MFCQ at a local minimizer `z ∈ P.feasibleSet x` in a complete space `Z`, there
exists at least one KKT multiplier `μ ∈ P.kktMultipliers z x`. -/
theorem nonempty_kktMultipliers_of_isLocalMinOn_hasPartialMFCQ [CompleteSpace Z] [Fintype J]
    (P : ParametricIneqProgram Z X J) {z : Z} {x : X} (hz : z ∈ P.feasibleSet x)
    (hmin : IsLocalMinOn (fun w ↦ P.obj (w, x)) (P.feasibleSet x) z)
    (hObj : DifferentiableAt ℝ (fun w ↦ P.obj (w, x)) z)
    (hCon : ∀ j, DifferentiableAt ℝ (fun w ↦ P.con j (w, x)) z)
    (hmfcq : P.HasPartialMFCQ z x) : (P.kktMultipliers z x).Nonempty := by
  have hmin' : IsLocalMinOn (P.sliceProgram x).obj (P.sliceProgram x).feasibleSet z := by
    rwa [feasibleSet_sliceProgram]
  obtain ⟨m, μ, hm⟩ := (P.sliceProgram x).exists_isKKTPoint_of_isLocalMinOn_hasMFCQ
    ((P.isFeasible_sliceProgram_iff).2 hz) hmin' hObj (fun i ↦ Empty.elim i)
    (fun j ↦ (hCon j).neg) ((P.hasPartialMFCQ_iff_hasMFCQ_sliceProgram z x).1 hmfcq)
  rw [show m = Empty.elim from Subsingleton.elim m Empty.elim] at hm
  exact ⟨μ, (P.mem_kktMultipliers_iff_isKKTPoint_sliceProgram hz μ).2 hm⟩

/-- **Solodov's Slater-to-MFCQ criterion for convex inequality programs**: if each constraint
`w ↦ P.con j (w, x)` is convex on `Set.univ` and differentiable at `z`, and there exists a Slater
point `z₀` with `P.con j (z₀, x) < 0` for all `j`, then `P.HasPartialMFCQ z x` holds. -/
theorem hasPartialMFCQ_of_slater (P : ParametricIneqProgram Z X J) {z : Z} {x : X}
    (hconv : ∀ j, ConvexOn ℝ Set.univ fun w ↦ P.con j (w, x))
    (hdiff : ∀ j, DifferentiableAt ℝ (fun w ↦ P.con j (w, x)) z)
    {z₀ : Z} (hslater : ∀ j, P.con j (z₀, x) < 0) : P.HasPartialMFCQ z x := by
  refine ⟨z₀ - z, fun j hj ↦ ?_⟩
  have hd : HasDerivWithinAt (fun t : ℝ ↦ P.con j (z + t • (z₀ - z), x))
      (fderiv ℝ (fun w ↦ P.con j (w, x)) z (z₀ - z)) (Ioi 0) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ z + t • (z₀ - z)) (z₀ - z) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z₀ - z)).const_add z
    have hcomp := (by simpa using (hdiff j).hasFDerivAt :
      HasFDerivAt (fun w ↦ P.con j (w, x)) _ (z + (0 : ℝ) • (z₀ - z))).comp_hasDerivAt 0 hline
    simpa [Function.comp_def] using hcomp.hasDerivWithinAt
  have hle : ∀ t ∈ Ioo (0 : ℝ) 1,
      (P.con j (z + t • (z₀ - z), x) - P.con j (z, x)) / t ≤ P.con j (z₀, x) := by
    intro t ht
    have hcomb : z + t • (z₀ - z) = (1 - t) • z + t • z₀ := by module
    have hcv := (hconv j).2 (mem_univ z) (mem_univ z₀) (sub_nonneg.2 ht.2.le) ht.1.le (by ring)
    rw [hcomb]
    have hact : P.con j (z, x) = 0 := hj
    dsimp only at hcv
    rw [hact, smul_zero, zero_add] at hcv
    simp only [smul_eq_mul] at hcv
    rw [hact, sub_zero, div_le_iff₀ ht.1]
    linarith [hcv, mul_comm t (P.con j (z₀, x))]
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono 0 fun _ (ht : _ ∈ Ioi 0) ↦ ⟨ht, ne_of_gt ht⟩)
  have htend : Tendsto (fun t : ℝ ↦ (P.con j (z + t • (z₀ - z), x) - P.con j (z, x)) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ (fun w ↦ P.con j (w, x)) z (z₀ - z))) :=
    hslope.congr fun t ↦ by simp [slope_def_field]
  have hle_lim : fderiv ℝ (fun w ↦ P.con j (w, x)) z (z₀ - z) ≤ P.con j (z₀, x) := by
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact hle t ht
  exact hle_lim.trans_lt (hslater j)

/-- Converse of Slater's criterion under MFCQ for finitely many continuous constraints: if
`P.HasPartialMFCQ z x` holds at `z ∈ P.feasibleSet x` and `w ↦ P.con j (w, x)` is differentiable
at `z` for every `j`, then there exists a Slater point `z₀` with `P.con j (z₀, x) < 0` for
all `j`. -/
theorem exists_slater_of_hasPartialMFCQ [Finite J] (P : ParametricIneqProgram Z X J) {z : Z} {x : X}
    (hz : z ∈ P.feasibleSet x) (hmfcq : P.HasPartialMFCQ z x)
    (hdiff : ∀ j, DifferentiableAt ℝ (fun w ↦ P.con j (w, x)) z) :
    ∃ z₀ : Z, ∀ j, P.con j (z₀, x) < 0 := by
  obtain ⟨ξ, hξ⟩ := hmfcq
  have hevt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ j : J, P.con j (z + t • ξ, x) < 0 :=
    Filter.eventually_all.2 fun j ↦ by
      by_cases hj : j ∈ P.activeSet z x
      · have hd : HasDerivAt (fun t : ℝ ↦ P.con j (z + t • ξ, x))
            (fderiv ℝ (fun w ↦ P.con j (w, x)) z ξ) 0 := by
          have hline : HasDerivAt (fun t : ℝ ↦ z + t • ξ) ξ 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add z
          simpa [Function.comp_def] using
            (by simpa using (hdiff j).hasFDerivAt :
              HasFDerivAt (fun w ↦ P.con j (w, x)) _ (z + (0 : ℝ) • ξ)).comp_hasDerivAt 0 hline
        have hslope := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
          (nhdsWithin_mono 0 fun _ (ht : _ ∈ Ioi 0) ↦ ne_of_gt ht)
        have htend : Tendsto (fun t : ℝ ↦ (P.con j (z + t • ξ, x) - P.con j (z, x)) / t)
            (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ (fun w ↦ P.con j (w, x)) z ξ)) :=
          hslope.congr fun t ↦ by simp [slope_def_field]
        filter_upwards [htend.eventually (gt_mem_nhds (hξ j hj)),
          self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht htp
        have hmul := mul_lt_mul_of_pos_right ht htp
        rw [div_mul_cancel₀ _ htp.ne', zero_mul, show P.con j (z, x) = 0 from hj, sub_zero] at hmul
        exact hmul
      · have hlt : P.con j (z, x) < 0 := lt_of_le_of_ne (hz j) hj
        have hline_c : ContinuousAt (fun t : ℝ ↦ z + t • ξ) 0 :=
          continuousAt_const.add (continuousAt_id.smul continuousAt_const)
        have hcont : ContinuousAt (fun t : ℝ ↦ P.con j (z + t • ξ, x)) 0 :=
          ContinuousAt.comp (f := fun t : ℝ ↦ z + t • ξ) (g := fun w : Z ↦ P.con j (w, x))
            (by simpa using (hdiff j).continuousAt) hline_c
        have hcont0 : Tendsto (fun t : ℝ ↦ P.con j (z + t • ξ, x)) (𝓝 0) (𝓝 (P.con j (z, x))) := by
          simpa using hcont.tendsto
        exact nhdsWithin_le_nhds (hcont0.eventually (gt_mem_nhds hlt))
  obtain ⟨t, ht⟩ := hevt.exists
  exact ⟨z + t • ξ, ht⟩

end MultipliersAndSlater

section UniformCompactness
variable {Z X J : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup X] [Finite J]

/-- **Local uniform feasibility and compact containment**: if `P.feasibleSet xBar` is compact, `P`
admits a Slater point at `xBar`, and `T` is an open neighborhood of `xBar` on which each `P.con j`
is jointly continuous and convex in `z`, then there exist `ε₀ > 0` (`ball xBar ε₀ ⊆ T`) and a
compact set `C₀ : Set Z` such that for every `x ∈ Metric.ball xBar ε₀`, `P.feasibleSet x` is
nonempty and contained in `C₀`. -/
theorem exists_ball_subset_compact_of_isCompact_feasibleSet (P : ParametricIneqProgram Z X J)
    {xBar : X} {T : Set X} (hT : IsOpen T) (hxBar : xBar ∈ T)
    (hcomp : IsCompact (P.feasibleSet xBar))
    {z₀ : Z} (hslater : ∀ j, P.con j (z₀, xBar) < 0)
    (hcont : ∀ j, ContinuousOn (P.con j) (Set.univ ×ˢ T))
    (hconv : ∀ x ∈ T, ∀ j, ConvexOn ℝ Set.univ fun z ↦ P.con j (z, x)) :
    ∃ ε₀ > 0, Metric.ball xBar ε₀ ⊆ T ∧ ∃ C₀ : Set Z, IsCompact C₀ ∧
      ∀ x ∈ Metric.ball xBar ε₀, (P.feasibleSet x).Nonempty ∧ P.feasibleSet x ⊆ C₀ := by
  classical
  cases nonempty_fintype J
  obtain ⟨rT, hrT_pos, hrT_sub⟩ := Metric.isOpen_iff.mp hT xBar hxBar
  have hz₀_cont : ∀ j, ContinuousAt (fun x ↦ P.con j (z₀, x)) xBar := fun j ↦
    ((hcont j).continuousAt ((isOpen_univ.prod hT).mem_nhds ⟨mem_univ _, hxBar⟩)).comp
      (continuousAt_const.prodMk continuousAt_id)
  have hev_z₀ : ∀ᶠ x in 𝓝 xBar, ∀ j : J, P.con j (z₀, x) < 0 :=
    Filter.eventually_all.2 fun j ↦ (hz₀_cont j).eventually (gt_mem_nhds (hslater j))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp hev_z₀
  obtain ⟨R₀, hR₀⟩ := hcomp.isBounded.subset_closedBall 0
  let R : ℝ := max (max R₀ 0) ‖z₀‖ + 1
  have hR_pos : 0 < R := by positivity
  have hz₀_lt : ‖z₀‖ < R := by dsimp [R]; linarith [le_max_right (max R₀ 0) ‖z₀‖]
  have hFeas_sub : P.feasibleSet xBar ⊆ Metric.ball (0 : Z) R := fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    have hw0 : ‖w‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hw
    dsimp [R]; linarith [le_max_left R₀ 0, le_max_left (max R₀ 0) ‖z₀‖]
  by_cases hJ_ne : Nonempty J
  · let S : Set Z := Metric.sphere (0 : Z) R
    have hS_comp : IsCompact S := isCompact_sphere 0 R
    have hnhds_S : ∀ w ∈ S, ∃ ρ > 0, ∃ η > 0,
        ∀ w' ∈ Metric.ball w ρ, ∀ x ∈ Metric.ball xBar η, ∃ j : J, 0 < P.con j (w', x) :=
      fun w hw ↦ by
        have hw_not : w ∉ P.feasibleSet xBar := fun hmem ↦ by
          have hlt := hFeas_sub hmem
          rw [Metric.mem_ball, dist_zero_right] at hlt
          rw [Metric.mem_sphere, dist_zero_right] at hw
          linarith
        simp only [mem_feasibleSet_iff, not_forall, not_le] at hw_not
        obtain ⟨j, hj⟩ := hw_not
        have hcj : ContinuousAt (P.con j) (w, xBar) :=
          (hcont j).continuousAt ((isOpen_univ.prod hT).mem_nhds ⟨mem_univ _, hxBar⟩)
        have hev := hcj.eventually (lt_mem_nhds hj)
        rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev
        obtain ⟨p, hp, q, hq, hpq⟩ := hev
        obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.eventually_nhds_iff.mp hp
        obtain ⟨η, hη, hη_sub⟩ := Metric.eventually_nhds_iff.mp hq
        exact ⟨ρ, hρ, η, hη, fun w' hw' x hx ↦ ⟨j, hpq (hρ_sub hw') (hη_sub hx)⟩⟩
    choose ρ hρ η hη hS_ball using hnhds_S
    obtain ⟨t, ht_sub, ht_cov⟩ := hS_comp.elim_nhds_subcover
      (fun w ↦ if hw : w ∈ S then Metric.ball w (ρ w hw) else ∅)
      fun w hw ↦ by
        rw [dite_eq_left hw]; exact Metric.ball_mem_nhds w (hρ w hw)
    rcases t.eq_empty_or_nonempty with rfl | ht_ne
    · refine ⟨min rT δ₁, lt_min hrT_pos hδ₁_pos,
        (Metric.ball_subset_ball (min_le_left _ _)).trans hrT_sub,
        Metric.closedBall (0 : Z) R, isCompact_closedBall 0 R, fun x hx ↦ ?_⟩
      refine ⟨⟨z₀, fun j ↦ (hδ₁ (Metric.mem_ball.1 hx |>.trans_le (min_le_right _ _)) j).le⟩,
        fun w _ ↦ ?_⟩
      by_contra hw_out
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hw_out
      let φ : ℝ → ℝ := fun s ↦ ‖(1 - s) • z₀ + s • w‖
      have hφ_cont : ContinuousOn φ (Icc 0 1) :=
        ((continuous_const.sub continuous_id).smul continuous_const |>.add
          (continuous_id.smul continuous_const)).norm.continuousOn
      have hR_mem : R ∈ Icc (φ 0) (φ 1) := by
        simpa [φ] using ⟨hz₀_lt.le, hw_out.le⟩
      obtain ⟨s, -, hs⟩ := intermediate_value_Icc zero_le_one hφ_cont hR_mem
      have hs_S : (1 - s) • z₀ + s • w ∈ S := by
        simpa [S, Metric.mem_sphere, dist_zero_right, φ] using hs
      have hcov := ht_cov hs_S
      simp at hcov
    · let δ₂ : ℝ := t.inf' ht_ne fun w ↦ if hw : w ∈ S then η w hw else 1
      have hδ₂_pos : 0 < δ₂ := (Finset.lt_inf'_iff ht_ne).2 fun w hw ↦ by
        rw [dite_eq_left (ht_sub w hw)]; exact hη w (ht_sub w hw)
      let ε₀ := min (min rT δ₁) δ₂
      refine ⟨ε₀, lt_min (lt_min hrT_pos hδ₁_pos) hδ₂_pos,
        (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hrT_sub,
        Metric.closedBall (0 : Z) R, isCompact_closedBall 0 R, fun x hx ↦ ?_⟩
      have hxT : x ∈ T := hrT_sub (Metric.ball_subset_ball
        ((min_le_left _ _).trans (min_le_left _ _)) hx)
      have hx_z₀ : ∀ j : J, P.con j (z₀, x) < 0 :=
        hδ₁ (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hx)
      refine ⟨⟨z₀, fun j ↦ (hx_z₀ j).le⟩, fun w hw ↦ ?_⟩
      by_contra hw_out
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hw_out
      let φ : ℝ → ℝ := fun s ↦ ‖(1 - s) • z₀ + s • w‖
      have hφ_cont : ContinuousOn φ (Icc 0 1) :=
        ((continuous_const.sub continuous_id).smul continuous_const |>.add
          (continuous_id.smul continuous_const)).norm.continuousOn
      obtain ⟨s, hs_Icc, hs⟩ := intermediate_value_Icc zero_le_one hφ_cont
        (by simpa [φ] using ⟨hz₀_lt.le, hw_out.le⟩ : R ∈ Icc (φ 0) (φ 1))
      let w_mid : Z := (1 - s) • z₀ + s • w
      have hw_mid_S : w_mid ∈ S := by simpa [S, Metric.mem_sphere, dist_zero_right, φ] using hs
      have hw_mid_feas : w_mid ∈ P.feasibleSet x :=
        P.convex_feasibleSet (hconv x hxT) (fun j ↦ (hx_z₀ j).le) hw
          (sub_nonneg.2 hs_Icc.2) hs_Icc.1 (by ring)
      obtain ⟨u, hu_mem, hu_ball⟩ := mem_iUnion₂.1 (ht_cov hw_mid_S)
      have huS := ht_sub u hu_mem
      rw [dite_eq_left huS] at hu_ball
      have hx_u : x ∈ Metric.ball xBar (η u huS) :=
        Metric.ball_subset_ball ((min_le_right _ _).trans
          (Finset.inf'_le (fun v ↦ if hv : v ∈ S then η v hv else 1) hu_mem |>.trans_eq
            (dite_eq_left huS))) hx
      obtain ⟨j, hj⟩ := hS_ball u huS w_mid hu_ball x hx_u
      have hj_le : P.con j (w_mid, x) ≤ 0 := hw_mid_feas j
      linarith
  · rw [not_nonempty_iff] at hJ_ne
    have huniv_comp : IsCompact (Set.univ : Set Z) := by
      have heq : P.feasibleSet xBar = Set.univ := by ext w; simp [feasibleSet]
      rwa [← heq]
    exact ⟨rT, hrT_pos, hrT_sub, Set.univ, huniv_comp, fun x _ ↦
      ⟨⟨z₀, fun j ↦ isEmptyElim j⟩, Set.subset_univ _⟩⟩

end UniformCompactness

end ParametricIneqProgram

end PaperLib.Optimization
