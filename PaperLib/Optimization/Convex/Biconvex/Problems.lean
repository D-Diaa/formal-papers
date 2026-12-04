module

public import PaperLib.Optimization.Convex.Biconvex.Functions
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Analysis.Convex.Strong

import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Biconvex Optimization Programs, Subproblem Convexity, Stationarity, and Relaxations

This module develops biconvex and extended-real epigraph-biconvex optimization programs over
product spaces `E × F`:

1. **Programs, feasibility, slices, and translations**: `PaperLib.Optimization.BiconvexProgram`,
   `PaperLib.Optimization.EpiBiconvexProgram`, translations `toEpiBiconvexProgram` and
   `toNonlinearProgram`, biconvexity (`IsBiconvex`, `IsEpiBiconvex`), feasibility (`IsFeasible`,
   `feasibleSet`, `feasibleSliceLeft`, `feasibleSliceRight`), partial optimality
   (`IsPartiallyOptimal`), tangent-cone stationarity (`IsFeasibleStationary`), and slack-penalty
   relaxation primitives (`PaperLib.Optimization.slackPenalty`, `IsRelaxFeasible`,
   `penaltyObjective`, `IsPenaltyPartiallyOptimal`).
2. **Subproblem convexity and proximal strong convexity**: biconvexity of feasible sets and
   convexity of coordinate slices and slice objectives/epigraphs for biconvex programs, plus
   `(2 * lam)`-strong convexity, strict convexity, and minimizer uniqueness of quadratic proximal
   perturbations on real inner product spaces (`PaperLib.ConvexOn.strongConvexOn_add_prox`,
   `PaperLib.ConvexOn.strictConvexOn_add_prox`, `PaperLib.ConvexOn.subsingleton_isMinOn_add_prox`).
3. **Stationarity versus partial optimality**: sufficiency of tangent-cone stationarity and KKT
   conditions, full equivalence for uncoupled programs, and coupled linear and biaffine
   counterexamples satisfying LICQ (and Slater's condition in the linear case) where partial
   optimality holds without stationarity, KKT multipliers, or local optimality.
4. **Feasibility and zero-slack penalty exactness**: universal feasibility of the slack
   relaxation, and feasibility and partial optimality recovery at zero slack.

## Main declarations

- `PaperLib.Optimization.BiconvexProgram`, `PaperLib.Optimization.EpiBiconvexProgram`,
  `PaperLib.Optimization.BiconvexProgram.toEpiBiconvexProgram`,
  `PaperLib.Optimization.BiconvexProgram.toNonlinearProgram`,
  `PaperLib.Optimization.BiconvexProgram.toNonlinearProgram_isFeasible_iff`,
  `PaperLib.Optimization.BiconvexProgram.toNonlinearProgram_feasibleSet_eq`.
- `PaperLib.Optimization.BiconvexProgram.IsBiconvex`,
  `PaperLib.Optimization.BiconvexProgram.IsFeasible`,
  `PaperLib.Optimization.BiconvexProgram.feasibleSet`,
  `PaperLib.Optimization.BiconvexProgram.feasibleSliceLeft`,
  `PaperLib.Optimization.BiconvexProgram.feasibleSliceRight`,
  `PaperLib.Optimization.BiconvexProgram.IsPartiallyOptimal`,
  `PaperLib.Optimization.BiconvexProgram.IsFeasibleStationary`.
- `PaperLib.Optimization.EpiBiconvexProgram.IsEpiBiconvex`,
  `PaperLib.Optimization.EpiBiconvexProgram.IsFeasible`,
  `PaperLib.Optimization.EpiBiconvexProgram.feasibleSet`,
  `PaperLib.Optimization.EpiBiconvexProgram.feasibleSliceLeft`,
  `PaperLib.Optimization.EpiBiconvexProgram.feasibleSliceRight`,
  `PaperLib.Optimization.EpiBiconvexProgram.IsPartiallyOptimal`.
- `PaperLib.Optimization.slackPenalty`, `PaperLib.Optimization.BiconvexProgram.IsRelaxFeasible`,
  `PaperLib.Optimization.BiconvexProgram.penaltyObjective`, `IsPenaltyPartiallyOptimal`.
- `PaperLib.Optimization.BiconvexProgram.IsBiconvex.isBiconvexOn_feasibleSet`,
  `PaperLib.Optimization.BiconvexProgram.IsBiconvex.convex_feasibleSliceLeft`,
  `PaperLib.Optimization.BiconvexProgram.IsBiconvex.convex_feasibleSliceRight`,
  `PaperLib.Optimization.BiconvexProgram.IsBiconvex.convexOn_obj_sliceLeft`,
  `PaperLib.Optimization.BiconvexProgram.IsBiconvex.convexOn_obj_sliceRight`.
- `PaperLib.Optimization.EpiBiconvexProgram.IsEpiBiconvex.isBiconvexOn_feasibleSet`,
  `PaperLib.Optimization.EpiBiconvexProgram.IsEpiBiconvex.convex_feasibleSliceLeft`,
  `PaperLib.Optimization.EpiBiconvexProgram.IsEpiBiconvex.convex_feasibleSliceRight`,
  `PaperLib.Optimization.EpiBiconvexProgram.IsEpiBiconvex.convex_epigraph_sliceLeft`,
  `PaperLib.Optimization.EpiBiconvexProgram.IsEpiBiconvex.convex_epigraph_sliceRight`.
- `PaperLib.ConvexOn.strongConvexOn_add_prox`, `PaperLib.ConvexOn.strictConvexOn_add_prox`,
  `PaperLib.ConvexOn.subsingleton_isMinOn_add_prox`,
  `PaperLib.Optimization.BiconvexProgram.IsBiconvex.strongConvexOn_prox_left`,
  `PaperLib.Optimization.BiconvexProgram.IsBiconvex.strongConvexOn_prox_right`,
  `PaperLib.Optimization.BiconvexProgram.IsBiconvex.subsingleton_isMinOn_prox_left`,
  `PaperLib.Optimization.BiconvexProgram.IsBiconvex.subsingleton_isMinOn_prox_right`.
- `PaperLib.Optimization.BiconvexProgram.IsBiconvex.isPartiallyOptimal_of_isFeasibleStationary`,
  `PaperLib.Optimization.BiconvexProgram.IsBiconvex.isPartiallyOptimal_of_isKKTPoint`,
  `BiconvexProgram.IsBiconvex.isPartiallyOptimal_iff_isFeasibleStationary_uncoupled`,
  `BiconvexProgram.IsBiconvex.isPartiallyOptimal_iff_forall_fderiv_nonneg_uncoupled`,
  `PaperLib.Optimization.coupledLinearProgram`, `coupledLinearProgram_counterexample`,
  `PaperLib.Optimization.coupledBiaffineProgram`, `coupledBiaffineProgram_counterexample`.
- `PaperLib.Optimization.BiconvexProgram.exists_isRelaxFeasible`,
  `BiconvexProgram.isFeasible_of_isRelaxFeasible_slack_zero`,
  `BiconvexProgram.isPartiallyOptimal_of_isPenaltyPartiallyOptimal_slack_zero`.

## References

- J. Gorski, F. Pfeuffer, and K. Klamroth, *Biconvex sets and optimization with biconvex
  functions: a survey and extensions*, Mathematical Methods of Operations Research (2007),
  doi:10.1007/s00186-007-0161-1.
- C. A. Floudas and V. Visweswaran, *A global optimization algorithm (GOP) for certain classes of
  nonconvex NLPs—I. Theory*, Computers & Chemical Engineering (1990),
  doi:10.1016/0098-1354(90)80020-c.
- R. E. Wendell and A. P. Hurter, *Minimization of a non-separable objective function subject to
  disjoint constraints*, Operations Research (1976), doi:10.1287/opre.24.4.643.
-/

public section

open Filter
open _root_.Optimization (NonlinearProgram)
open scoped Topology BigOperators InnerProductSpace

namespace PaperLib

/-! ### Proximal strong convexity on real inner product spaces -/

section ProximalStrongConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Adding a quadratic proximal penalty `lam * ‖x - x₀‖ ^ 2` to a convex function `f` on `S`
produces a `(2 * lam)`-strongly convex function on `S`. -/
theorem ConvexOn.strongConvexOn_add_prox {S : Set E} {f : E → ℝ} (hf : ConvexOn ℝ S f)
    (lam : ℝ) (x₀ : E) :
    StrongConvexOn S (2 * lam) (fun x ↦ f x + lam * ‖x - x₀‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun x ↦ f x + lam * ‖x - x₀‖ ^ 2 - 2 * lam / 2 * ‖x‖ ^ 2) =
      fun x ↦ f x + ((-2 * lam) * ⟪x, x₀⟫_ℝ + lam * ‖x₀‖ ^ 2) := by
    ext x; rw [norm_sub_sq_real]; ring
  rw [heq]
  have hlin : ConvexOn ℝ S (fun x ↦ (-2 * lam) * ⟪x, x₀⟫_ℝ + lam * ‖x₀‖ ^ 2) := by
    refine ⟨hf.1, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [smul_eq_mul, inner_add_left, real_inner_smul_left]
    have hconst : lam * ‖x₀‖ ^ 2 = (a + b) * (lam * ‖x₀‖ ^ 2) := by rw [hab, one_mul]
    linarith
  exact hf.add hlin

/-- Adding a strictly positive quadratic proximal penalty `lam * ‖x - x₀‖ ^ 2` (`0 < lam`) to a
convex function `f` on `S` yields a strictly convex function on `S`. -/
theorem ConvexOn.strictConvexOn_add_prox {S : Set E} {f : E → ℝ} (hf : ConvexOn ℝ S f)
    {lam : ℝ} (hlam : 0 < lam) (x₀ : E) :
    StrictConvexOn ℝ S (fun x ↦ f x + lam * ‖x - x₀‖ ^ 2) :=
  (ConvexOn.strongConvexOn_add_prox hf lam x₀).strictConvexOn (by linarith)

/-- A strictly positive quadratic proximal perturbation `f x + lam * ‖x - x₀‖ ^ 2` (`0 < lam`) of
a convex function `f` admits at most one minimizer on `S`. -/
theorem ConvexOn.subsingleton_isMinOn_add_prox {S : Set E} {f : E → ℝ} (hf : ConvexOn ℝ S f)
    {lam : ℝ} (hlam : 0 < lam) (x₀ : E) :
    {x ∈ S | IsMinOn (fun u ↦ f u + lam * ‖u - x₀‖ ^ 2) S x}.Subsingleton := by
  let g : E → ℝ := fun u ↦ f u + lam * ‖u - x₀‖ ^ 2
  have hg : StrictConvexOn ℝ S g := ConvexOn.strictConvexOn_add_prox hf hlam x₀
  rintro x ⟨hxS, hxMin⟩ y ⟨hyS, hyMin⟩
  by_contra hxy
  have hmid_mem : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ S :=
    hf.1 hxS hyS (by norm_num) (by norm_num) (by norm_num)
  have hlt : g ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) < (1 / 2 : ℝ) • g x + (1 / 2 : ℝ) • g y :=
    hg.2 hxS hyS hxy (by norm_num) (by norm_num) (by norm_num)
  have hle1 : g x ≤ g ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := hxMin hmid_mem
  have hxy_eq : g x = g y := le_antisymm (hxMin hyS) (hyMin hxS)
  simp only [smul_eq_mul, ← hxy_eq] at hlt
  linarith

end ProximalStrongConvex

namespace Optimization

/-! ### 1. Biconvex and Epigraph-Biconvex Optimization Programs -/

/-- A biconvex optimization program over `E × F` with domain sets `domainX ⊆ E` and
`domainY ⊆ F`, objective `obj : E × F → ℝ`, inequality constraints `ineqCon i p ≤ 0`, and
equality constraints `eqCon j p = 0`. -/
@[ext]
structure BiconvexProgram (E F ιIneq ιEq : Type*) where
  /-- Constraint set for the first variable block. -/
  domainX : Set E
  /-- Constraint set for the second variable block. -/
  domainY : Set F
  /-- Objective function to be minimized. -/
  obj : E × F → ℝ
  /-- Inequality constraint functions (`ineqCon i p ≤ 0`). -/
  ineqCon : ιIneq → E × F → ℝ
  /-- Equality constraint functions (`eqCon j p = 0`). -/
  eqCon : ιEq → E × F → ℝ

/-- An extended-real biconvex optimization program over `E × F` with domain sets `domainX ⊆ E`
and `domainY ⊆ F`, extended-real objective `obj : E × F → WithTop ℝ`, extended-real inequality
constraints `ineqCon i p ≤ 0`, and real-valued equality constraints `eqCon j p = 0`. -/
@[ext]
structure EpiBiconvexProgram (E F ιIneq ιEq : Type*) where
  /-- Constraint set for the first variable block. -/
  domainX : Set E
  /-- Constraint set for the second variable block. -/
  domainY : Set F
  /-- Extended-real objective function to be minimized. -/
  obj : E × F → WithTop ℝ
  /-- Extended-real inequality constraint functions (`ineqCon i p ≤ 0`). -/
  ineqCon : ιIneq → E × F → WithTop ℝ
  /-- Real-valued equality constraint functions (`eqCon j p = 0`). -/
  eqCon : ιEq → E × F → ℝ

namespace BiconvexProgram

section Conversions
variable {E F ιIneq ιEq : Type*}

/-- Embeds a real-valued `BiconvexProgram` as an `EpiBiconvexProgram` via coercion into
`WithTop ℝ`. -/
@[expose, simps]
def toEpiBiconvexProgram (P : BiconvexProgram E F ιIneq ιEq) :
    EpiBiconvexProgram E F ιIneq ιEq where
  domainX := P.domainX
  domainY := P.domainY
  obj p := (P.obj p : WithTop ℝ)
  ineqCon i p := (P.ineqCon i p : WithTop ℝ)
  eqCon := P.eqCon

/-- Converts a `BiconvexProgram` into a `NonlinearProgram` on `E × F` by negating inequality
constraints (`0 ≤ -P.ineqCon i p`), omitting the ambient product box `domainX ×ˢ domainY`. -/
@[expose, simps]
def toNonlinearProgram (P : BiconvexProgram E F ιIneq ιEq) :
    NonlinearProgram (E × F) ιEq ιIneq where
  obj := P.obj
  eqCon := P.eqCon
  ineqCon i p := -P.ineqCon i p

end Conversions

section Basic
variable {E F ιIneq ιEq : Type*}

/-- Feasibility predicate for `BiconvexProgram`: `p ∈ domainX ×ˢ domainY`, `ineqCon i p ≤ 0`, and
`eqCon j p = 0`. -/
@[expose] def IsFeasible (P : BiconvexProgram E F ιIneq ιEq) (p : E × F) : Prop :=
  p.1 ∈ P.domainX ∧ p.2 ∈ P.domainY ∧ (∀ i, P.ineqCon i p ≤ 0) ∧ (∀ j, P.eqCon j p = 0)

@[grind =] lemma isFeasible_iff (P : BiconvexProgram E F ιIneq ιEq) (p : E × F) :
    P.IsFeasible p ↔ p.1 ∈ P.domainX ∧ p.2 ∈ P.domainY ∧
      (∀ i, P.ineqCon i p ≤ 0) ∧ (∀ j, P.eqCon j p = 0) := .rfl

/-- Extracts `domainX` membership from feasibility. -/
theorem IsFeasible.mem_domainX {P : BiconvexProgram E F ιIneq ιEq} {p : E × F}
    (hp : P.IsFeasible p) : p.1 ∈ P.domainX := hp.1

/-- Extracts `domainY` membership from feasibility. -/
theorem IsFeasible.mem_domainY {P : BiconvexProgram E F ιIneq ιEq} {p : E × F}
    (hp : P.IsFeasible p) : p.2 ∈ P.domainY := hp.2.1

/-- Extracts inequality feasibility from `BiconvexProgram.IsFeasible`. -/
theorem IsFeasible.ineqCon_nonpos {P : BiconvexProgram E F ιIneq ιEq} {p : E × F}
    (hp : P.IsFeasible p) (i : ιIneq) : P.ineqCon i p ≤ 0 := hp.2.2.1 i

/-- Extracts equality feasibility from `BiconvexProgram.IsFeasible`. -/
theorem IsFeasible.eqCon_eq_zero {P : BiconvexProgram E F ιIneq ιEq} {p : E × F}
    (hp : P.IsFeasible p) (j : ιEq) : P.eqCon j p = 0 := hp.2.2.2 j

/-- The feasible set `{p | P.IsFeasible p}` of a `BiconvexProgram`. -/
@[expose] def feasibleSet (P : BiconvexProgram E F ιIneq ιEq) : Set (E × F) := {p | P.IsFeasible p}

lemma feasibleSet_def (P : BiconvexProgram E F ιIneq ιEq) :
    P.feasibleSet = {p | P.IsFeasible p} := rfl

@[simp, grind =] lemma mem_feasibleSet_iff (P : BiconvexProgram E F ιIneq ιEq) {p : E × F} :
    p ∈ P.feasibleSet ↔ P.IsFeasible p := .rfl

/-- Left feasible slice `D_y(P) = {x ∈ domainX | (x, y) ∈ feasibleSet}` at fixed `y`. -/
@[expose] def feasibleSliceLeft (P : BiconvexProgram E F ιIneq ιEq) (y : F) : Set E :=
  Set.biconvexSliceLeft P.feasibleSet P.domainX y

lemma feasibleSliceLeft_def (P : BiconvexProgram E F ιIneq ιEq) (y : F) :
    P.feasibleSliceLeft y = Set.biconvexSliceLeft P.feasibleSet P.domainX y := rfl

@[simp, grind =] lemma mem_feasibleSliceLeft_iff (P : BiconvexProgram E F ιIneq ιEq)
    {y : F} {x : E} : x ∈ P.feasibleSliceLeft y ↔ P.IsFeasible (x, y) := by
  simp only [feasibleSliceLeft_def, Set.mem_biconvexSliceLeft_iff, mem_feasibleSet_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Right feasible slice `D_x(P) = {y ∈ domainY | (x, y) ∈ feasibleSet}` at fixed `x`. -/
@[expose] def feasibleSliceRight (P : BiconvexProgram E F ιIneq ιEq) (x : E) : Set F :=
  Set.biconvexSliceRight P.feasibleSet P.domainY x

lemma feasibleSliceRight_def (P : BiconvexProgram E F ιIneq ιEq) (x : E) :
    P.feasibleSliceRight x = Set.biconvexSliceRight P.feasibleSet P.domainY x := rfl

@[simp, grind =] lemma mem_feasibleSliceRight_iff (P : BiconvexProgram E F ιIneq ιEq)
    {x : E} {y : F} : y ∈ P.feasibleSliceRight x ↔ P.IsFeasible (x, y) := by
  simp only [feasibleSliceRight_def, Set.mem_biconvexSliceRight_iff, mem_feasibleSet_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.1, h⟩⟩

/-- When `domainX = _root_.Set.univ` and `domainY = _root_.Set.univ`, feasibility for
`P.toNonlinearProgram` agrees with feasibility for `P`. -/
theorem toNonlinearProgram_isFeasible_iff (P : BiconvexProgram E F ιIneq ιEq)
    (hX : P.domainX = _root_.Set.univ) (hY : P.domainY = _root_.Set.univ) (p : E × F) :
    P.toNonlinearProgram.IsFeasible p ↔ P.IsFeasible p := by
  simp [NonlinearProgram.isFeasible_iff, isFeasible_iff, hX, hY, and_comm]

/-- When `domainX = _root_.Set.univ` and `domainY = _root_.Set.univ`, the feasible set of
`P.toNonlinearProgram` equals `P.feasibleSet`. -/
theorem toNonlinearProgram_feasibleSet_eq (P : BiconvexProgram E F ιIneq ιEq)
    (hX : P.domainX = _root_.Set.univ) (hY : P.domainY = _root_.Set.univ) :
    P.toNonlinearProgram.feasibleSet = P.feasibleSet := by
  ext p
  rw [NonlinearProgram.mem_feasibleSet_iff, mem_feasibleSet_iff]
  exact P.toNonlinearProgram_isFeasible_iff hX hY p

/-- Partial optimality at `p = (x⋆, y⋆)`: `p` is feasible, `x⋆` minimizes `x ↦ obj (x, y⋆)` on
`feasibleSliceLeft y⋆`, and `y⋆` minimizes `y ↦ obj (x⋆, y)` on `feasibleSliceRight x⋆`. -/
@[expose] def IsPartiallyOptimal (P : BiconvexProgram E F ιIneq ιEq) (p : E × F) : Prop :=
  P.IsFeasible p ∧
    IsMinOn (fun x ↦ P.obj (x, p.2)) (P.feasibleSliceLeft p.2) p.1 ∧
    IsMinOn (fun y ↦ P.obj (p.1, y)) (P.feasibleSliceRight p.1) p.2

@[grind =] lemma isPartiallyOptimal_iff (P : BiconvexProgram E F ιIneq ιEq) (p : E × F) :
    P.IsPartiallyOptimal p ↔ P.IsFeasible p ∧
      IsMinOn (fun x ↦ P.obj (x, p.2)) (P.feasibleSliceLeft p.2) p.1 ∧
      IsMinOn (fun y ↦ P.obj (p.1, y)) (P.feasibleSliceRight p.1) p.2 := .rfl

/-- Extracts feasibility from partial optimality. -/
theorem IsPartiallyOptimal.isFeasible {P : BiconvexProgram E F ιIneq ιEq} {p : E × F}
    (hp : P.IsPartiallyOptimal p) : P.IsFeasible p := hp.1

/-- Extracts left-block slice optimality from partial optimality. -/
theorem IsPartiallyOptimal.isMinOn_left {P : BiconvexProgram E F ιIneq ιEq} {p : E × F}
    (hp : P.IsPartiallyOptimal p) :
    IsMinOn (fun x ↦ P.obj (x, p.2)) (P.feasibleSliceLeft p.2) p.1 := hp.2.1

/-- Extracts right-block slice optimality from partial optimality. -/
theorem IsPartiallyOptimal.isMinOn_right {P : BiconvexProgram E F ιIneq ιEq} {p : E × F}
    (hp : P.IsPartiallyOptimal p) :
    IsMinOn (fun y ↦ P.obj (p.1, y)) (P.feasibleSliceRight p.1) p.2 := hp.2.2

end Basic

section StationarityDef
variable {E F ιIneq ιEq : Type*}
  [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Tangent-cone stationarity at `p` for a `BiconvexProgram`: `p` is feasible, `obj` is Fréchet
differentiable at `p`, and `0 ≤ fderiv ℝ P.obj p v` for every direction `v` in the positive
Bouligand tangent cone `posTangentConeAt P.feasibleSet p`. -/
@[expose] def IsFeasibleStationary (P : BiconvexProgram E F ιIneq ιEq) (p : E × F) : Prop :=
  P.IsFeasible p ∧ DifferentiableAt ℝ P.obj p ∧
    ∀ v ∈ posTangentConeAt P.feasibleSet p, 0 ≤ fderiv ℝ P.obj p v

@[grind =] lemma isFeasibleStationary_iff (P : BiconvexProgram E F ιIneq ιEq) (p : E × F) :
    P.IsFeasibleStationary p ↔ P.IsFeasible p ∧ DifferentiableAt ℝ P.obj p ∧
      ∀ v ∈ posTangentConeAt P.feasibleSet p, 0 ≤ fderiv ℝ P.obj p v := .rfl

end StationarityDef

section BiconvexDef
variable {E F ιIneq ιEq : Type*}
  [AddCommMonoid E] [SMul ℝ E] [AddCommMonoid F] [SMul ℝ F]

/-- A `BiconvexProgram` is *biconvex* if `domainX` and `domainY` are convex, `obj` and every
`ineqCon i` are biconvex on `(domainX, domainY)`, and every `eqCon j` is biaffine on
`(domainX, domainY)`. -/
@[expose] def IsBiconvex (P : BiconvexProgram E F ιIneq ιEq) : Prop :=
  Convex ℝ P.domainX ∧ Convex ℝ P.domainY ∧
    BiconvexOn P.obj P.domainX P.domainY ∧
    (∀ i, BiconvexOn (P.ineqCon i) P.domainX P.domainY) ∧
    (∀ j, BiaffineOn (P.eqCon j) P.domainX P.domainY)

@[grind =] lemma isBiconvex_iff (P : BiconvexProgram E F ιIneq ιEq) :
    P.IsBiconvex ↔ Convex ℝ P.domainX ∧ Convex ℝ P.domainY ∧
      BiconvexOn P.obj P.domainX P.domainY ∧
      (∀ i, BiconvexOn (P.ineqCon i) P.domainX P.domainY) ∧
      (∀ j, BiaffineOn (P.eqCon j) P.domainX P.domainY) := .rfl

/-- Extracts convexity of `domainX` from `BiconvexProgram.IsBiconvex`. -/
theorem IsBiconvex.convex_domainX {P : BiconvexProgram E F ιIneq ιEq} (hP : P.IsBiconvex) :
    Convex ℝ P.domainX := hP.1

/-- Extracts convexity of `domainY` from `BiconvexProgram.IsBiconvex`. -/
theorem IsBiconvex.convex_domainY {P : BiconvexProgram E F ιIneq ιEq} (hP : P.IsBiconvex) :
    Convex ℝ P.domainY := hP.2.1

/-- Extracts biconvexity of `obj` from `BiconvexProgram.IsBiconvex`. -/
theorem IsBiconvex.biconvexOn_obj {P : BiconvexProgram E F ιIneq ιEq} (hP : P.IsBiconvex) :
    BiconvexOn P.obj P.domainX P.domainY := hP.2.2.1

/-- Extracts biconvexity of `ineqCon i` from `BiconvexProgram.IsBiconvex`. -/
theorem IsBiconvex.biconvexOn_ineqCon {P : BiconvexProgram E F ιIneq ιEq} (hP : P.IsBiconvex)
    (i : ιIneq) : BiconvexOn (P.ineqCon i) P.domainX P.domainY := hP.2.2.2.1 i

/-- Extracts biaffinity of `eqCon j` from `BiconvexProgram.IsBiconvex`. -/
theorem IsBiconvex.biaffineOn_eqCon {P : BiconvexProgram E F ιIneq ιEq} (hP : P.IsBiconvex)
    (j : ιEq) : BiaffineOn (P.eqCon j) P.domainX P.domainY := hP.2.2.2.2 j

end BiconvexDef

end BiconvexProgram

namespace EpiBiconvexProgram

section Basic
variable {E F ιIneq ιEq : Type*}

/-- Feasibility predicate for `EpiBiconvexProgram`: `p ∈ domainX ×ˢ domainY`, `obj p < ⊤`,
`ineqCon i p ≤ 0`, and `eqCon j p = 0`. -/
@[expose] def IsFeasible (P : EpiBiconvexProgram E F ιIneq ιEq) (p : E × F) : Prop :=
  p.1 ∈ P.domainX ∧ p.2 ∈ P.domainY ∧ P.obj p < ⊤ ∧
    (∀ i, P.ineqCon i p ≤ (0 : ℝ)) ∧ (∀ j, P.eqCon j p = 0)

@[grind =] lemma isFeasible_iff (P : EpiBiconvexProgram E F ιIneq ιEq) (p : E × F) :
    P.IsFeasible p ↔ p.1 ∈ P.domainX ∧ p.2 ∈ P.domainY ∧ P.obj p < ⊤ ∧
      (∀ i, P.ineqCon i p ≤ (0 : ℝ)) ∧ (∀ j, P.eqCon j p = 0) := .rfl

/-- The feasible set `{p | P.IsFeasible p}` of an `EpiBiconvexProgram`. -/
@[expose] def feasibleSet (P : EpiBiconvexProgram E F ιIneq ιEq) : Set (E × F) :=
  {p | P.IsFeasible p}

@[simp, grind =] lemma mem_feasibleSet_iff (P : EpiBiconvexProgram E F ιIneq ιEq) {p : E × F} :
    p ∈ P.feasibleSet ↔ P.IsFeasible p := .rfl

/-- Left feasible slice `{x ∈ domainX | (x, y) ∈ feasibleSet}` at fixed `y`. -/
@[expose] def feasibleSliceLeft (P : EpiBiconvexProgram E F ιIneq ιEq) (y : F) : Set E :=
  Set.biconvexSliceLeft P.feasibleSet P.domainX y

@[simp, grind =] lemma mem_feasibleSliceLeft_iff (P : EpiBiconvexProgram E F ιIneq ιEq)
    {y : F} {x : E} : x ∈ P.feasibleSliceLeft y ↔ P.IsFeasible (x, y) := by
  simp only [feasibleSliceLeft, Set.mem_biconvexSliceLeft_iff, mem_feasibleSet_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Right feasible slice `{y ∈ domainY | (x, y) ∈ feasibleSet}` at fixed `x`. -/
@[expose] def feasibleSliceRight (P : EpiBiconvexProgram E F ιIneq ιEq) (x : E) : Set F :=
  Set.biconvexSliceRight P.feasibleSet P.domainY x

@[simp, grind =] lemma mem_feasibleSliceRight_iff (P : EpiBiconvexProgram E F ιIneq ιEq)
    {x : E} {y : F} : y ∈ P.feasibleSliceRight x ↔ P.IsFeasible (x, y) := by
  simp only [feasibleSliceRight, Set.mem_biconvexSliceRight_iff, mem_feasibleSet_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.1, h⟩⟩

/-- Partial optimality for an `EpiBiconvexProgram`. -/
@[expose] def IsPartiallyOptimal (P : EpiBiconvexProgram E F ιIneq ιEq) (p : E × F) : Prop :=
  P.IsFeasible p ∧
    IsMinOn (fun x ↦ P.obj (x, p.2)) (P.feasibleSliceLeft p.2) p.1 ∧
    IsMinOn (fun y ↦ P.obj (p.1, y)) (P.feasibleSliceRight p.1) p.2

@[grind =] lemma isPartiallyOptimal_iff (P : EpiBiconvexProgram E F ιIneq ιEq)
    (p : E × F) :
    P.IsPartiallyOptimal p ↔ P.IsFeasible p ∧
      IsMinOn (fun x ↦ P.obj (x, p.2)) (P.feasibleSliceLeft p.2) p.1 ∧
      IsMinOn (fun y ↦ P.obj (p.1, y)) (P.feasibleSliceRight p.1) p.2 := .rfl

end Basic

section EpiBiconvexDef
variable {E F ιIneq ιEq : Type*}
  [AddCommMonoid E] [SMul ℝ E] [AddCommMonoid F] [SMul ℝ F]

/-- An `EpiBiconvexProgram` is *epigraph-biconvex* if `domainX` and `domainY` are convex, `obj`
and every `ineqCon i` are epigraph-biconvex on `(domainX, domainY)`, and every `eqCon j` is
biaffine on `(domainX, domainY)`. -/
@[expose] def IsEpiBiconvex (P : EpiBiconvexProgram E F ιIneq ιEq) : Prop :=
  Convex ℝ P.domainX ∧ Convex ℝ P.domainY ∧
    EpiBiconvexOn P.obj P.domainX P.domainY ∧
    (∀ i, EpiBiconvexOn (P.ineqCon i) P.domainX P.domainY) ∧
    (∀ j, BiaffineOn (P.eqCon j) P.domainX P.domainY)

@[grind =] lemma isEpiBiconvex_iff (P : EpiBiconvexProgram E F ιIneq ιEq) :
    P.IsEpiBiconvex ↔ Convex ℝ P.domainX ∧ Convex ℝ P.domainY ∧
      EpiBiconvexOn P.obj P.domainX P.domainY ∧
      (∀ i, EpiBiconvexOn (P.ineqCon i) P.domainX P.domainY) ∧
      (∀ j, BiaffineOn (P.eqCon j) P.domainX P.domainY) := .rfl

/-- Extracts convexity of `domainX` from `EpiBiconvexProgram.IsEpiBiconvex`. -/
theorem IsEpiBiconvex.convex_domainX {P : EpiBiconvexProgram E F ιIneq ιEq}
    (hP : P.IsEpiBiconvex) : Convex ℝ P.domainX := hP.1

/-- Extracts convexity of `domainY` from `EpiBiconvexProgram.IsEpiBiconvex`. -/
theorem IsEpiBiconvex.convex_domainY {P : EpiBiconvexProgram E F ιIneq ιEq}
    (hP : P.IsEpiBiconvex) : Convex ℝ P.domainY := hP.2.1

/-- Extracts epigraph-biconvexity of `obj` from `EpiBiconvexProgram.IsEpiBiconvex`. -/
theorem IsEpiBiconvex.epiBiconvexOn_obj {P : EpiBiconvexProgram E F ιIneq ιEq}
    (hP : P.IsEpiBiconvex) : EpiBiconvexOn P.obj P.domainX P.domainY := hP.2.2.1

/-- Extracts epigraph-biconvexity of `ineqCon i` from `EpiBiconvexProgram.IsEpiBiconvex`. -/
theorem IsEpiBiconvex.epiBiconvexOn_ineqCon {P : EpiBiconvexProgram E F ιIneq ιEq}
    (hP : P.IsEpiBiconvex) (i : ιIneq) :
    EpiBiconvexOn (P.ineqCon i) P.domainX P.domainY := hP.2.2.2.1 i

/-- Extracts biaffinity of `eqCon j` from `EpiBiconvexProgram.IsEpiBiconvex`. -/
theorem IsEpiBiconvex.biaffineOn_eqCon {P : EpiBiconvexProgram E F ιIneq ιEq}
    (hP : P.IsEpiBiconvex) (j : ιEq) :
    BiaffineOn (P.eqCon j) P.domainX P.domainY := hP.2.2.2.2 j

end EpiBiconvexDef

end EpiBiconvexProgram

section EpiBridge
variable {E F ιIneq ιEq : Type*}

/-- Coercion to `EpiBiconvexProgram` preserves feasibility. -/
theorem BiconvexProgram.toEpiBiconvexProgram_isFeasible_iff (P : BiconvexProgram E F ιIneq ιEq)
    (p : E × F) : P.toEpiBiconvexProgram.IsFeasible p ↔ P.IsFeasible p := by
  simp [EpiBiconvexProgram.isFeasible_iff, BiconvexProgram.isFeasible_iff, WithTop.coe_lt_top]

/-- Coercion to `EpiBiconvexProgram` preserves biconvexity. -/
theorem BiconvexProgram.toEpiBiconvexProgram_isEpiBiconvex_iff
    [AddCommMonoid E] [SMul ℝ E] [AddCommMonoid F] [SMul ℝ F]
    (P : BiconvexProgram E F ιIneq ιEq) : P.toEpiBiconvexProgram.IsEpiBiconvex ↔ P.IsBiconvex := by
  rw [EpiBiconvexProgram.isEpiBiconvex_iff, BiconvexProgram.isBiconvex_iff]
  change Convex ℝ P.domainX ∧ Convex ℝ P.domainY ∧
      EpiBiconvexOn (fun p ↦ (P.obj p : WithTop ℝ)) P.domainX P.domainY ∧
      (∀ i, EpiBiconvexOn (fun p ↦ (P.ineqCon i p : WithTop ℝ)) P.domainX P.domainY) ∧
      (∀ j, BiaffineOn (P.eqCon j) P.domainX P.domainY) ↔ _
  simp_rw [epiBiconvexOn_coe_iff]

end EpiBridge

section RelaxationPrimitives
variable {E F ιIneq ιEq : Type*}

/-- Total slack penalty `(∑ i, s i) + ∑ j, |t j|` for inequality slacks `s` and equality
residuals `t`. -/
@[expose] def slackPenalty [Fintype ιIneq] [Fintype ιEq] (s : ιIneq → ℝ) (t : ιEq → ℝ) : ℝ :=
  (∑ i, s i) + ∑ j, |t j|

lemma slackPenalty_def [Fintype ιIneq] [Fintype ιEq] (s : ιIneq → ℝ) (t : ιEq → ℝ) :
    slackPenalty s t = (∑ i, s i) + ∑ j, |t j| := rfl

@[simp] lemma slackPenalty_zero [Fintype ιIneq] [Fintype ιEq] :
    slackPenalty (0 : ιIneq → ℝ) (0 : ιEq → ℝ) = 0 := by
  simp [slackPenalty]

namespace BiconvexProgram

/-- Feasibility predicate for the slack-relaxed biconvex program: `p ∈ domainX ×ˢ domainY`,
`0 ≤ s i`, `ineqCon i p ≤ s i`, and `eqCon j p = t j`. -/
@[expose] def IsRelaxFeasible (P : BiconvexProgram E F ιIneq ιEq) (p : E × F)
    (s : ιIneq → ℝ) (t : ιEq → ℝ) : Prop :=
  p.1 ∈ P.domainX ∧ p.2 ∈ P.domainY ∧ (∀ i, 0 ≤ s i) ∧
    (∀ i, P.ineqCon i p ≤ s i) ∧ (∀ j, P.eqCon j p = t j)

@[grind =] lemma isRelaxFeasible_iff (P : BiconvexProgram E F ιIneq ιEq) (p : E × F)
    (s : ιIneq → ℝ) (t : ιEq → ℝ) :
    P.IsRelaxFeasible p s t ↔ p.1 ∈ P.domainX ∧ p.2 ∈ P.domainY ∧ (∀ i, 0 ≤ s i) ∧
      (∀ i, P.ineqCon i p ≤ s i) ∧ (∀ j, P.eqCon j p = t j) := .rfl

/-- Penalty relaxation objective `P.obj p + ν * slackPenalty s t`. -/
@[expose] def penaltyObjective [Fintype ιIneq] [Fintype ιEq] (P : BiconvexProgram E F ιIneq ιEq)
    (ν : ℝ) (p : E × F) (s : ιIneq → ℝ) (t : ιEq → ℝ) : ℝ :=
  P.obj p + ν * slackPenalty s t

lemma penaltyObjective_def [Fintype ιIneq] [Fintype ιEq] (P : BiconvexProgram E F ιIneq ιEq)
    (ν : ℝ) (p : E × F) (s : ιIneq → ℝ) (t : ιEq → ℝ) :
    P.penaltyObjective ν p s t = P.obj p + ν * slackPenalty s t := rfl

/-- Partial optimality for the penalty relaxation with joint slack updates `(x, s, t)` (with `y`
fixed) and `(y, s, t)` (with `x` fixed). -/
@[expose] def IsPenaltyPartiallyOptimal [Fintype ιIneq] [Fintype ιEq]
    (P : BiconvexProgram E F ιIneq ιEq) (ν : ℝ) (p : E × F)
    (s : ιIneq → ℝ) (t : ιEq → ℝ) : Prop :=
  P.IsRelaxFeasible p s t ∧
    (∀ x s' t', P.IsRelaxFeasible (x, p.2) s' t' →
      P.penaltyObjective ν p s t ≤ P.penaltyObjective ν (x, p.2) s' t') ∧
    (∀ y s' t', P.IsRelaxFeasible (p.1, y) s' t' →
      P.penaltyObjective ν p s t ≤ P.penaltyObjective ν (p.1, y) s' t')

@[grind =] lemma isPenaltyPartiallyOptimal_iff [Fintype ιIneq] [Fintype ιEq]
    (P : BiconvexProgram E F ιIneq ιEq) (ν : ℝ) (p : E × F)
    (s : ιIneq → ℝ) (t : ιEq → ℝ) :
    P.IsPenaltyPartiallyOptimal ν p s t ↔ P.IsRelaxFeasible p s t ∧
      (∀ x s' t', P.IsRelaxFeasible (x, p.2) s' t' →
        P.penaltyObjective ν p s t ≤ P.penaltyObjective ν (x, p.2) s' t') ∧
      (∀ y s' t', P.IsRelaxFeasible (p.1, y) s' t' →
        P.penaltyObjective ν p s t ≤ P.penaltyObjective ν (p.1, y) s' t') := .rfl

end BiconvexProgram

end RelaxationPrimitives

/-! ### 2. Subproblem Convexity and Proximal Strong Convexity -/

section SubproblemConvexity

namespace BiconvexProgram

section BiconvexSubproblems
variable {E F ιIneq ιEq : Type*}
  [AddCommMonoid E] [SMul ℝ E] [AddCommMonoid F] [SMul ℝ F]

/-- The feasible set `P.feasibleSet` of a biconvex `BiconvexProgram` is biconvex on
`(P.domainX, P.domainY)`. -/
theorem IsBiconvex.isBiconvexOn_feasibleSet {P : BiconvexProgram E F ιIneq ιEq}
    (hP : P.IsBiconvex) : Set.IsBiconvexOn P.feasibleSet P.domainX P.domainY := by
  let B : ιIneq ⊕ (ιEq ⊕ ιEq) → Set (E × F) := Sum.elim
    (fun i ↦ {p ∈ P.domainX ×ˢ P.domainY | P.ineqCon i p ≤ 0})
    (Sum.elim
      (fun j ↦ {p ∈ P.domainX ×ˢ P.domainY | P.eqCon j p ≤ 0})
      (fun j ↦ {p ∈ P.domainX ×ˢ P.domainY | (-P.eqCon j) p ≤ 0}))
  have hB : ∀ k, Set.IsBiconvexOn (B k) P.domainX P.domainY := by
    rintro (i | j | j)
    · exact (hP.biconvexOn_ineqCon i).isBiconvexOn_sublevel 0
    · exact (hP.biaffineOn_eqCon j).biconvexOn.isBiconvexOn_sublevel 0
    · exact (hP.biaffineOn_eqCon j).biconcaveOn.neg.isBiconvexOn_sublevel 0
  have heq : P.feasibleSet = (P.domainX ×ˢ P.domainY) ∩ ⋂ k, B k := by
    ext p
    simp only [mem_feasibleSet_iff, isFeasible_iff, _root_.Set.mem_inter_iff, _root_.Set.mem_prod,
      _root_.Set.mem_iInter, Sum.forall, B]
    constructor
    · rintro ⟨hx, hy, hineq, heq'⟩
      refine ⟨⟨hx, hy⟩, fun i ↦ ⟨⟨hx, hy⟩, hineq i⟩, fun j ↦ ⟨⟨hx, hy⟩, (heq' j).le⟩,
        fun j ↦ ⟨⟨hx, hy⟩, ?_⟩⟩
      simp [heq' j]
    · rintro ⟨⟨hx, hy⟩, hineq, hle, hge⟩
      refine ⟨hx, hy, fun i ↦ (hineq i).2, fun j ↦ le_antisymm (hle j).2 ?_⟩
      have hneg : -P.eqCon j p ≤ 0 := (hge j).2; linarith
  rw [heq]
  exact Set.isBiconvexOn_prod_inter_iInter hP.convex_domainX hP.convex_domainY hB

/-- Every left feasible slice `P.feasibleSliceLeft y` of a biconvex `BiconvexProgram` is convex.
-/
theorem IsBiconvex.convex_feasibleSliceLeft {P : BiconvexProgram E F ιIneq ιEq}
    (hP : P.IsBiconvex) (y : F) : Convex ℝ (P.feasibleSliceLeft y) := by
  by_cases hy : y ∈ P.domainY
  · exact hP.isBiconvexOn_feasibleSet.convex_biconvexSliceLeft hy
  · have hemp : P.feasibleSliceLeft y = ∅ := by
      ext x
      simp only [mem_feasibleSliceLeft_iff, _root_.Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hy h.mem_domainY
    rw [hemp]; exact convex_empty

/-- Every right feasible slice `P.feasibleSliceRight x` of a biconvex `BiconvexProgram` is
convex. -/
theorem IsBiconvex.convex_feasibleSliceRight {P : BiconvexProgram E F ιIneq ιEq}
    (hP : P.IsBiconvex) (x : E) : Convex ℝ (P.feasibleSliceRight x) := by
  by_cases hx : x ∈ P.domainX
  · exact hP.isBiconvexOn_feasibleSet.convex_biconvexSliceRight hx
  · have hemp : P.feasibleSliceRight x = ∅ := by
      ext y
      simp only [mem_feasibleSliceRight_iff, _root_.Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hx h.mem_domainX
    rw [hemp]; exact convex_empty

/-- For every fixed `y`, `u ↦ P.obj (u, y)` is convex on `P.feasibleSliceLeft y`. -/
theorem IsBiconvex.convexOn_obj_sliceLeft {P : BiconvexProgram E F ιIneq ιEq}
    (hP : P.IsBiconvex) (y : F) : ConvexOn ℝ (P.feasibleSliceLeft y) (fun u ↦ P.obj (u, y)) := by
  by_cases hy : y ∈ P.domainY
  · have hsub : P.feasibleSliceLeft y ⊆ P.domainX := fun x hx ↦
      (mem_feasibleSliceLeft_iff P).mp hx |>.mem_domainX
    exact (hP.biconvexOn_obj.convexOn_left hy).subset hsub (hP.convex_feasibleSliceLeft y)
  · have hemp : P.feasibleSliceLeft y = ∅ := by
      ext x
      simp only [mem_feasibleSliceLeft_iff, _root_.Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hy h.mem_domainY
    rw [hemp]; exact ⟨convex_empty, fun _ hx ↦ hx.elim⟩

/-- For every fixed `x`, `v ↦ P.obj (x, v)` is convex on `P.feasibleSliceRight x`. -/
theorem IsBiconvex.convexOn_obj_sliceRight {P : BiconvexProgram E F ιIneq ιEq}
    (hP : P.IsBiconvex) (x : E) :
    ConvexOn ℝ (P.feasibleSliceRight x) (fun v ↦ P.obj (x, v)) := by
  by_cases hx : x ∈ P.domainX
  · have hsub : P.feasibleSliceRight x ⊆ P.domainY := fun y hy ↦
      (mem_feasibleSliceRight_iff P).mp hy |>.mem_domainY
    exact (hP.biconvexOn_obj.convexOn_right hx).subset hsub (hP.convex_feasibleSliceRight x)
  · have hemp : P.feasibleSliceRight x = ∅ := by
      ext y
      simp only [mem_feasibleSliceRight_iff, _root_.Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hx h.mem_domainX
    rw [hemp]; exact ⟨convex_empty, fun _ hy ↦ hy.elim⟩

end BiconvexSubproblems

section ProximalSpecializations
variable {E F ιIneq ιEq : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Left-block proximal subproblem objective `x ↦ P.obj (x, y) + lam * ‖x - x₀‖ ^ 2` is
`(2 * lam)`-strongly convex on `P.feasibleSliceLeft y`. -/
theorem IsBiconvex.strongConvexOn_prox_left {P : BiconvexProgram E F ιIneq ιEq}
    (hP : P.IsBiconvex) (y : F) (lam : ℝ) (x₀ : E) :
    StrongConvexOn (P.feasibleSliceLeft y) (2 * lam)
      (fun x ↦ P.obj (x, y) + lam * ‖x - x₀‖ ^ 2) :=
  ConvexOn.strongConvexOn_add_prox (hP.convexOn_obj_sliceLeft y) lam x₀

/-- Right-block proximal subproblem objective `y ↦ P.obj (x, y) + lam * ‖y - y₀‖ ^ 2` is
`(2 * lam)`-strongly convex on `P.feasibleSliceRight x`. -/
theorem IsBiconvex.strongConvexOn_prox_right {P : BiconvexProgram E F ιIneq ιEq}
    (hP : P.IsBiconvex) (x : E) (lam : ℝ) (y₀ : F) :
    StrongConvexOn (P.feasibleSliceRight x) (2 * lam)
      (fun y ↦ P.obj (x, y) + lam * ‖y - y₀‖ ^ 2) :=
  ConvexOn.strongConvexOn_add_prox (hP.convexOn_obj_sliceRight x) lam y₀

/-- When `0 < lam`, the left-block proximal subproblem admits at most one minimizer on
`P.feasibleSliceLeft y`. -/
theorem IsBiconvex.subsingleton_isMinOn_prox_left {P : BiconvexProgram E F ιIneq ιEq}
    (hP : P.IsBiconvex) (y : F) {lam : ℝ} (hlam : 0 < lam) (x₀ : E) :
    {x ∈ P.feasibleSliceLeft y |
      IsMinOn (fun u ↦ P.obj (u, y) + lam * ‖u - x₀‖ ^ 2)
        (P.feasibleSliceLeft y) x}.Subsingleton :=
  ConvexOn.subsingleton_isMinOn_add_prox (hP.convexOn_obj_sliceLeft y) hlam x₀

/-- When `0 < lam`, the right-block proximal subproblem admits at most one minimizer on
`P.feasibleSliceRight x`. -/
theorem IsBiconvex.subsingleton_isMinOn_prox_right {P : BiconvexProgram E F ιIneq ιEq}
    (hP : P.IsBiconvex) (x : E) {lam : ℝ} (hlam : 0 < lam) (y₀ : F) :
    {y ∈ P.feasibleSliceRight x |
      IsMinOn (fun v ↦ P.obj (x, v) + lam * ‖v - y₀‖ ^ 2)
        (P.feasibleSliceRight x) y}.Subsingleton :=
  ConvexOn.subsingleton_isMinOn_add_prox (hP.convexOn_obj_sliceRight x) hlam y₀

end ProximalSpecializations

end BiconvexProgram

namespace EpiBiconvexProgram
variable {E F ιIneq ιEq : Type*}
  [AddCommMonoid E] [SMul ℝ E] [AddCommMonoid F] [SMul ℝ F]

/-- The feasible set `P.feasibleSet` of an epigraph-biconvex `EpiBiconvexProgram` is biconvex on
`(P.domainX, P.domainY)`. -/
theorem IsEpiBiconvex.isBiconvexOn_feasibleSet {P : EpiBiconvexProgram E F ιIneq ιEq}
    (hP : P.IsEpiBiconvex) : Set.IsBiconvexOn P.feasibleSet P.domainX P.domainY := by
  let B : Unit ⊕ ιIneq ⊕ (ιEq ⊕ ιEq) → Set (E × F) := Sum.elim
    (fun _ ↦ biconvexDomain P.obj P.domainX P.domainY)
    (Sum.elim
      (fun i ↦ {p ∈ biconvexDomain (P.ineqCon i) P.domainX P.domainY |
        P.ineqCon i p ≤ (0 : ℝ)})
      (Sum.elim
        (fun j ↦ {p ∈ P.domainX ×ˢ P.domainY | P.eqCon j p ≤ 0})
        (fun j ↦ {p ∈ P.domainX ×ˢ P.domainY | (-P.eqCon j) p ≤ 0})))
  have hB : ∀ k, Set.IsBiconvexOn (B k) P.domainX P.domainY := by
    rintro (_ | i | j | j)
    · exact hP.epiBiconvexOn_obj.isBiconvexOn_biconvexDomain
    · exact (hP.epiBiconvexOn_ineqCon i).isBiconvexOn_sublevel 0
    · exact (hP.biaffineOn_eqCon j).biconvexOn.isBiconvexOn_sublevel 0
    · exact (hP.biaffineOn_eqCon j).biconcaveOn.neg.isBiconvexOn_sublevel 0
  have heq : P.feasibleSet = (P.domainX ×ˢ P.domainY) ∩ ⋂ k, B k := by
    ext p
    simp only [mem_feasibleSet_iff, isFeasible_iff, _root_.Set.mem_inter_iff, _root_.Set.mem_prod,
      _root_.Set.mem_iInter, Sum.forall, mem_biconvexDomain_iff, B]
    constructor
    · rintro ⟨hx, hy, hobj, hineq, heq'⟩
      refine ⟨⟨hx, hy⟩, fun _ ↦ ⟨⟨hx, hy⟩, hobj⟩, ?_, fun j ↦ ⟨⟨hx, hy⟩, (heq' j).le⟩,
        fun j ↦ ⟨⟨hx, hy⟩, ?_⟩⟩
      · intro i
        exact ⟨⟨hx, hy, lt_of_le_of_lt (hineq i) (WithTop.coe_lt_top (0 : ℝ))⟩, hineq i⟩
      · simp [heq' j]
    · rintro ⟨⟨hx, hy⟩, hobj, hineq, hle, hge⟩
      refine ⟨hx, hy, (hobj ()).2, fun i ↦ (hineq i).2, fun j ↦ le_antisymm (hle j).2 ?_⟩
      have hneg : -P.eqCon j p ≤ 0 := (hge j).2; linarith
  rw [heq]
  exact Set.isBiconvexOn_prod_inter_iInter hP.convex_domainX hP.convex_domainY hB

/-- Every left feasible slice `P.feasibleSliceLeft y` of an `IsEpiBiconvex` program is convex. -/
theorem IsEpiBiconvex.convex_feasibleSliceLeft {P : EpiBiconvexProgram E F ιIneq ιEq}
    (hP : P.IsEpiBiconvex) (y : F) : Convex ℝ (P.feasibleSliceLeft y) := by
  by_cases hy : y ∈ P.domainY
  · exact hP.isBiconvexOn_feasibleSet.convex_biconvexSliceLeft hy
  · have hemp : P.feasibleSliceLeft y = ∅ := by
      ext x
      simp only [mem_feasibleSliceLeft_iff, isFeasible_iff, _root_.Set.mem_empty_iff_false,
        iff_false]
      exact fun h ↦ hy h.2.1
    rw [hemp]; exact convex_empty

/-- Every right feasible slice `P.feasibleSliceRight x` of an `IsEpiBiconvex` program is convex.
-/
theorem IsEpiBiconvex.convex_feasibleSliceRight {P : EpiBiconvexProgram E F ιIneq ιEq}
    (hP : P.IsEpiBiconvex) (x : E) : Convex ℝ (P.feasibleSliceRight x) := by
  by_cases hx : x ∈ P.domainX
  · exact hP.isBiconvexOn_feasibleSet.convex_biconvexSliceRight hx
  · have hemp : P.feasibleSliceRight x = ∅ := by
      ext y
      simp only [mem_feasibleSliceRight_iff, isFeasible_iff, _root_.Set.mem_empty_iff_false,
        iff_false]
      exact fun h ↦ hx h.1
    rw [hemp]; exact convex_empty

/-- For every `y`, the slice real epigraph of `u ↦ P.obj (u, y)` restricted to
`P.feasibleSliceLeft y` is convex in `E × ℝ`. -/
theorem IsEpiBiconvex.convex_epigraph_sliceLeft {P : EpiBiconvexProgram E F ιIneq ιEq}
    (hP : P.IsEpiBiconvex) (y : F) :
    Convex ℝ {q : E × ℝ | q.1 ∈ P.feasibleSliceLeft y ∧ P.obj (q.1, y) ≤ (q.2 : WithTop ℝ)} := by
  by_cases hy : y ∈ P.domainY
  · have heq : {q : E × ℝ | q.1 ∈ P.feasibleSliceLeft y ∧ P.obj (q.1, y) ≤ (q.2 : WithTop ℝ)} =
        (P.feasibleSliceLeft y ×ˢ _root_.Set.univ) ∩
          {q : E × ℝ | q.1 ∈ P.domainX ∧ P.obj (q.1, y) ≤ (q.2 : WithTop ℝ)} := by
      ext q
      simp only [_root_.Set.mem_ofPred_eq, _root_.Set.mem_inter_iff, _root_.Set.mem_prod,
        _root_.Set.mem_univ, and_true, mem_feasibleSliceLeft_iff, isFeasible_iff]
      exact ⟨fun ⟨hfeas, hle⟩ ↦ ⟨hfeas, hfeas.1, hle⟩, fun ⟨hfeas, _, hle⟩ ↦ ⟨hfeas, hle⟩⟩
    rw [heq]
    exact ((hP.convex_feasibleSliceLeft y).prod convex_univ).inter
      (hP.epiBiconvexOn_obj.convex_epigraph_left hy)
  · have hemp : {q : E × ℝ | q.1 ∈ P.feasibleSliceLeft y ∧ P.obj (q.1, y) ≤ (q.2 : WithTop ℝ)} =
        ∅ := by
      ext q
      simp only [_root_.Set.mem_ofPred_eq, mem_feasibleSliceLeft_iff, isFeasible_iff,
        _root_.Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hy h.1.2.1
    rw [hemp]; exact convex_empty

/-- For every `x`, the slice real epigraph of `v ↦ P.obj (x, v)` restricted to
`P.feasibleSliceRight x` is convex in `F × ℝ`. -/
theorem IsEpiBiconvex.convex_epigraph_sliceRight {P : EpiBiconvexProgram E F ιIneq ιEq}
    (hP : P.IsEpiBiconvex) (x : E) :
    Convex ℝ {q : F × ℝ | q.1 ∈ P.feasibleSliceRight x ∧ P.obj (x, q.1) ≤ (q.2 : WithTop ℝ)} := by
  by_cases hx : x ∈ P.domainX
  · have heq : {q : F × ℝ | q.1 ∈ P.feasibleSliceRight x ∧ P.obj (x, q.1) ≤ (q.2 : WithTop ℝ)} =
        (P.feasibleSliceRight x ×ˢ _root_.Set.univ) ∩
          {q : F × ℝ | q.1 ∈ P.domainY ∧ P.obj (x, q.1) ≤ (q.2 : WithTop ℝ)} := by
      ext q
      simp only [_root_.Set.mem_ofPred_eq, _root_.Set.mem_inter_iff, _root_.Set.mem_prod,
        _root_.Set.mem_univ, and_true, mem_feasibleSliceRight_iff, isFeasible_iff]
      exact ⟨fun ⟨hfeas, hle⟩ ↦ ⟨hfeas, hfeas.2.1, hle⟩, fun ⟨hfeas, _, hle⟩ ↦ ⟨hfeas, hle⟩⟩
    rw [heq]
    exact ((hP.convex_feasibleSliceRight x).prod convex_univ).inter
      (hP.epiBiconvexOn_obj.convex_epigraph_right hx)
  · have hemp : {q : F × ℝ | q.1 ∈ P.feasibleSliceRight x ∧ P.obj (x, q.1) ≤ (q.2 : WithTop ℝ)} =
        ∅ := by
      ext q
      simp only [_root_.Set.mem_ofPred_eq, mem_feasibleSliceRight_iff, isFeasible_iff,
        _root_.Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hx h.1.1
    rw [hemp]; exact convex_empty

end EpiBiconvexProgram

end SubproblemConvexity

/-! ### 3. Stationarity Versus Partial Optimality and Coupled Counterexamples -/

section Stationarity

private lemma hasDerivAt_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} {f' : StrongDual ℝ V} {x y : V} (hd : HasFDerivAt f f' x) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • (y - x))) (f' (y - x)) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hdx : HasFDerivAt f f' (x + (0 : ℝ) • (y - x)) := by simpa using hd
  exact hdx.comp_hasDerivAt 0 hline

private lemma convexOn_add_fderiv_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set V} {f : V → ℝ} {f' : StrongDual ℝ V} {x y : V} (hf : ConvexOn ℝ S f)
    (hd : HasFDerivAt f f' x) (hx : x ∈ S) (hy : y ∈ S) :
    f x + f' (y - x) ≤ f y := by
  let g : ℝ → ℝ := fun t ↦ f (x + t • (y - x))
  have hslope : Tendsto (slope g 0) (𝓝[>] (0 : ℝ)) (𝓝 (f' (y - x))) :=
    (hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_line hd)).mono_left
      (nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt ht : _root_.Set.Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ))
  have hle : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), slope g 0 t ≤ f y - f x := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have hconv := hf.2 hx hy (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hxy : (1 - t) • x + t • y = x + t • (y - x) := by module
    rw [hxy] at hconv
    simp only [slope_def_field, g, sub_zero, zero_smul, add_zero]
    rw [div_le_iff₀ ht.1]
    simp only [smul_eq_mul] at hconv; linarith
  have hres : f' (y - x) ≤ f y - f x := le_of_tendsto hslope hle
  linarith

private lemma convexOn_le_of_fderiv_nonneg {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {S : Set V} {f : V → ℝ} {f' : StrongDual ℝ V} {x y : V} (hf : ConvexOn ℝ S f)
    (hd : HasFDerivAt f f' x) (hx : x ∈ S) (hy : y ∈ S) (hnonneg : 0 ≤ f' (y - x)) :
    f x ≤ f y :=
  le_trans (le_add_of_nonneg_right hnonneg) (convexOn_add_fderiv_le hf hd hx hy)

private lemma fderiv_nonneg_of_isMinOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set V} (hS : Convex ℝ S) {f : V → ℝ} {f' : StrongDual ℝ V} {x y : V}
    (hf : HasFDerivAt f f' x) (hmin : IsMinOn f S x) (hx : x ∈ S) (hy : y ∈ S) :
    0 ≤ f' (y - x) := by
  let g : ℝ → ℝ := fun t ↦ f (x + t • (y - x))
  have hslope : Tendsto (slope g 0) (𝓝[>] (0 : ℝ)) (𝓝 (f' (y - x))) :=
    (hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_line hf)).mono_left
      (nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt ht : _root_.Set.Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ))
  refine ge_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
  have hmem : x + t • (y - x) ∈ S := hS.add_smul_sub_mem hx hy ⟨ht.1.le, ht.2.le⟩
  have hle : f x ≤ g t := hmin hmem
  simp only [slope_def_field, g, sub_zero, zero_smul, add_zero]
  exact div_nonneg (sub_nonneg.mpr hle) ht.1.le

private lemma affineOn_add_fderiv_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set V} {g : V → ℝ} {g' : StrongDual ℝ V} {x y : V} (hg : AffineOn g S)
    (hd : HasFDerivAt g g' x) (hx : x ∈ S) (hy : y ∈ S) :
    g x + g' (y - x) = g y := by
  have hle : g x + g' (y - x) ≤ g y := convexOn_add_fderiv_le hg.convexOn hd hx hy
  have hge : -g x + (-g') (y - x) ≤ -g y :=
    convexOn_add_fderiv_le (neg_convexOn_iff.mpr hg.concaveOn) hd.fun_neg hx hy
  simp only [neg_apply] at hge; linarith

namespace BiconvexProgram

section GeneralStationarity
variable {E F ιIneq ιEq : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma mem_posTangentConeAt_left_of_convex {P : BiconvexProgram E F ιIneq ιEq}
    (hP : P.IsBiconvex) {p : E × F} (hp : P.IsFeasible p) {x : E}
    (hx : x ∈ P.feasibleSliceLeft p.2) :
    (x - p.1, (0 : F)) ∈ posTangentConeAt P.feasibleSet p := by
  have hpL : p.1 ∈ P.feasibleSliceLeft p.2 := (mem_feasibleSliceLeft_iff P).mpr hp
  have hconvL := hP.convex_feasibleSliceLeft p.2
  refine VariationalAnalysis.mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi
    (ξ := fun t : ℝ ↦ (p.1 + t • (x - p.1), p.2)) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [mem_feasibleSet_iff, ← mem_feasibleSliceLeft_iff]
    exact hconvL.add_smul_sub_mem hpL hx ⟨ht.1.le, ht.2.le⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    ext
    · simp only [Prod.fst_sub, add_sub_cancel_left, Prod.smul_fst, smul_smul,
        inv_mul_cancel₀ ht.ne', one_smul]
    · simp

private lemma mem_posTangentConeAt_right_of_convex {P : BiconvexProgram E F ιIneq ιEq}
    (hP : P.IsBiconvex) {p : E × F} (hp : P.IsFeasible p) {y : F}
    (hy : y ∈ P.feasibleSliceRight p.1) :
    ((0 : E), y - p.2) ∈ posTangentConeAt P.feasibleSet p := by
  have hpR : p.2 ∈ P.feasibleSliceRight p.1 := (mem_feasibleSliceRight_iff P).mpr hp
  have hconvR := hP.convex_feasibleSliceRight p.1
  refine VariationalAnalysis.mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi
    (ξ := fun t : ℝ ↦ (p.1, p.2 + t • (y - p.2))) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [mem_feasibleSet_iff, ← mem_feasibleSliceRight_iff]
    exact hconvR.add_smul_sub_mem hpR hy ⟨ht.1.le, ht.2.le⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    ext
    · simp
    · simp only [Prod.snd_sub, add_sub_cancel_left, Prod.smul_snd, smul_smul,
        inv_mul_cancel₀ ht.ne', one_smul]

private lemma hasFDerivAt_sliceLeft {f : E × F → ℝ} {p : E × F} (hf : DifferentiableAt ℝ f p) :
    HasFDerivAt (fun x ↦ f (x, p.2))
      ((fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E F)) p.1 :=
  (hf.hasFDerivAt : HasFDerivAt f (fderiv ℝ f p) (p.1, p.2)).comp p.1
    (hasFDerivAt_prodMk_left p.1 p.2)

private lemma hasFDerivAt_sliceRight {f : E × F → ℝ} {p : E × F} (hf : DifferentiableAt ℝ f p) :
    HasFDerivAt (fun y ↦ f (p.1, y))
      ((fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ E F)) p.2 :=
  (hf.hasFDerivAt : HasFDerivAt f (fderiv ℝ f p) (p.1, p.2)).comp p.2
    (hasFDerivAt_prodMk_right p.1 p.2)

/-- Tangent-cone stationarity implies partial optimality for any biconvex program. -/
theorem IsBiconvex.isPartiallyOptimal_of_isFeasibleStationary {P : BiconvexProgram E F ιIneq ιEq}
    (hP : P.IsBiconvex) {p : E × F} (hstat : P.IsFeasibleStationary p) :
    P.IsPartiallyOptimal p := by
  rcases hstat with ⟨hp, hdiff, htan⟩
  refine ⟨hp, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have htanx := htan (x - p.1, 0) (mem_posTangentConeAt_left_of_convex hP hp hx)
    exact convexOn_le_of_fderiv_nonneg (f := fun u ↦ P.obj (u, p.2))
      (hP.convexOn_obj_sliceLeft p.2) (hasFDerivAt_sliceLeft hdiff)
      ((mem_feasibleSliceLeft_iff P).mpr hp) hx htanx
  · have htany := htan (0, y - p.2) (mem_posTangentConeAt_right_of_convex hP hp hy)
    exact convexOn_le_of_fderiv_nonneg (f := fun v ↦ P.obj (p.1, v))
      (hP.convexOn_obj_sliceRight p.1) (hasFDerivAt_sliceRight hdiff)
      ((mem_feasibleSliceRight_iff P).mpr hp) hy htany

/-- Any KKT point of `P.toNonlinearProgram` for a biconvex `BiconvexProgram` with unconstrained
block domains `domainX = _root_.Set.univ` and `domainY = _root_.Set.univ` and differentiable
objective and constraints is partially optimal. -/
theorem IsBiconvex.isPartiallyOptimal_of_isKKTPoint [Fintype ιIneq] [Fintype ιEq]
    {P : BiconvexProgram E F ιIneq ιEq} (hP : P.IsBiconvex)
    (hX : P.domainX = _root_.Set.univ) (hY : P.domainY = _root_.Set.univ)
    {p : E × F} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hkkt : P.toNonlinearProgram.IsKKTPoint p μ lam)
    (hObj : DifferentiableAt ℝ P.obj p)
    (hIneq : ∀ i, DifferentiableAt ℝ (P.ineqCon i) p)
    (hEq : ∀ j, DifferentiableAt ℝ (P.eqCon j) p) :
    P.IsPartiallyOptimal p := by
  rw [NonlinearProgram.isKKTPoint_iff] at hkkt
  rcases hkkt with ⟨hfeas_nlp, hlam_nonneg, hcompl, hstat⟩
  have hp : P.IsFeasible p := (P.toNonlinearProgram_isFeasible_iff hX hY p).mp hfeas_nlp
  have hineq_deriv : ∀ (i : ιIneq) (v : E × F),
      fderiv ℝ (fun q ↦ -P.ineqCon i q) p v = -fderiv ℝ (P.ineqCon i) p v := fun i v ↦ by
    have hneg : HasFDerivAt (fun q ↦ -P.ineqCon i q) (-fderiv ℝ (P.ineqCon i) p) p :=
      (hIneq i).hasFDerivAt.fun_neg
    rw [hneg.fderiv]; rfl
  have hobj_eval : ∀ v : E × F, fderiv ℝ P.obj p v =
      (∑ j, μ j * fderiv ℝ (P.eqCon j) p v) +
      (∑ i, lam i * (-fderiv ℝ (P.ineqCon i) p v)) := by
    intro v
    have h0 := congr_arg (fun L : StrongDual ℝ (E × F) ↦ L v) hstat
    dsimp only [toNonlinearProgram] at h0
    simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      zero_apply] at h0
    have hsum_neg : (∑ i, lam i * fderiv ℝ (fun q ↦ -P.ineqCon i q) p v) =
        ∑ i, lam i * (-fderiv ℝ (P.ineqCon i) p v) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hineq_deriv i v]
    linarith
  refine ⟨hp, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have hx_feas : P.IsFeasible (x, p.2) := (mem_feasibleSliceLeft_iff P).mp hx
    have heq_zero : ∀ j : ιEq, fderiv ℝ (P.eqCon j) p (x - p.1, 0) = 0 := fun j ↦ by
      have heq_val := affineOn_add_fderiv_eq ((hP.biaffineOn_eqCon j).affineOn_left hp.mem_domainY)
        (hasFDerivAt_sliceLeft (hEq j)) hp.mem_domainX hx_feas.mem_domainX
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at heq_val
      rw [hp.eqCon_eq_zero j, hx_feas.eqCon_eq_zero j, zero_add] at heq_val; exact heq_val
    have hineq_nonneg : ∀ i : ιIneq,
        0 ≤ lam i * (-fderiv ℝ (P.ineqCon i) p (x - p.1, 0)) := fun i ↦ by
      have hle := convexOn_add_fderiv_le ((hP.biconvexOn_ineqCon i).convexOn_left hp.mem_domainY)
        (hasFDerivAt_sliceLeft (hIneq i)) hp.mem_domainX hx_feas.mem_domainX
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at hle
      have hcomp : lam i * P.ineqCon i p = 0 := by
        have hc := hcompl i; dsimp only [toNonlinearProgram] at hc; linarith
      have hmul : lam i * (P.ineqCon i p - P.ineqCon i (x, p.2)) ≤
          lam i * (-fderiv ℝ (P.ineqCon i) p (x - p.1, 0)) :=
        mul_le_mul_of_nonneg_left (by linarith) (hlam_nonneg i)
      have hnonpos : lam i * P.ineqCon i (x, p.2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hlam_nonneg i) (hx_feas.ineqCon_nonpos i)
      linarith
    have hderiv_nonneg : 0 ≤ fderiv ℝ P.obj p (x - p.1, 0) := by
      rw [hobj_eval]
      exact add_nonneg (Finset.sum_nonneg fun j _ ↦ by rw [heq_zero j, mul_zero])
        (Finset.sum_nonneg fun i _ ↦ hineq_nonneg i)
    exact convexOn_le_of_fderiv_nonneg (f := fun u ↦ P.obj (u, p.2))
      (hP.convexOn_obj_sliceLeft p.2) (hasFDerivAt_sliceLeft hObj)
      ((mem_feasibleSliceLeft_iff P).mpr hp) hx hderiv_nonneg
  · have hy_feas : P.IsFeasible (p.1, y) := (mem_feasibleSliceRight_iff P).mp hy
    have heq_zero : ∀ j : ιEq, fderiv ℝ (P.eqCon j) p (0, y - p.2) = 0 := fun j ↦ by
      have heq_val := affineOn_add_fderiv_eq ((hP.biaffineOn_eqCon j).affineOn_right hp.mem_domainX)
        (hasFDerivAt_sliceRight (hEq j)) hp.mem_domainY hy_feas.mem_domainY
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at heq_val
      rw [hp.eqCon_eq_zero j, hy_feas.eqCon_eq_zero j, zero_add] at heq_val; exact heq_val
    have hineq_nonneg : ∀ i : ιIneq,
        0 ≤ lam i * (-fderiv ℝ (P.ineqCon i) p (0, y - p.2)) := fun i ↦ by
      have hle := convexOn_add_fderiv_le ((hP.biconvexOn_ineqCon i).convexOn_right hp.mem_domainX)
        (hasFDerivAt_sliceRight (hIneq i)) hp.mem_domainY hy_feas.mem_domainY
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at hle
      have hcomp : lam i * P.ineqCon i p = 0 := by
        have hc := hcompl i; dsimp only [toNonlinearProgram] at hc; linarith
      have hmul : lam i * (P.ineqCon i p - P.ineqCon i (p.1, y)) ≤
          lam i * (-fderiv ℝ (P.ineqCon i) p (0, y - p.2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (hlam_nonneg i)
      have hnonpos : lam i * P.ineqCon i (p.1, y) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hlam_nonneg i) (hy_feas.ineqCon_nonpos i)
      linarith
    have hderiv_nonneg : 0 ≤ fderiv ℝ P.obj p (0, y - p.2) := by
      rw [hobj_eval]
      exact add_nonneg (Finset.sum_nonneg fun j _ ↦ by rw [heq_zero j, mul_zero])
        (Finset.sum_nonneg fun i _ ↦ hineq_nonneg i)
    exact convexOn_le_of_fderiv_nonneg (f := fun v ↦ P.obj (p.1, v))
      (hP.convexOn_obj_sliceRight p.1) (hasFDerivAt_sliceRight hObj)
      ((mem_feasibleSliceRight_iff P).mpr hp) hy hderiv_nonneg

/-- For an uncoupled biconvex `BiconvexProgram` (`IsEmpty ιIneq` and `IsEmpty ιEq`), partial
optimality at a feasible differentiable point `p` holds iff
`0 ≤ fderiv ℝ P.obj p (x - p.1, y - p.2)` for all `(x, y) ∈ domainX ×ˢ domainY`. -/
theorem IsBiconvex.isPartiallyOptimal_iff_forall_fderiv_nonneg_uncoupled
    [IsEmpty ιIneq] [IsEmpty ιEq] {P : BiconvexProgram E F ιIneq ιEq} (hP : P.IsBiconvex)
    {p : E × F} (hp : P.IsFeasible p) (hObj : DifferentiableAt ℝ P.obj p) :
    P.IsPartiallyOptimal p ↔
      ∀ x ∈ P.domainX, ∀ y ∈ P.domainY, 0 ≤ fderiv ℝ P.obj p (x - p.1, y - p.2) := by
  have hsliceL : P.feasibleSliceLeft p.2 = P.domainX := by
    ext x; simp [hp.mem_domainY, isFeasible_iff]
  have hsliceR : P.feasibleSliceRight p.1 = P.domainY := by
    ext y; simp [hp.mem_domainX, isFeasible_iff]
  constructor
  · intro hopt x hx y hy
    have h1 : 0 ≤ fderiv ℝ P.obj p (x - p.1, 0) := by
      simpa using fderiv_nonneg_of_isMinOn hP.convex_domainX (hasFDerivAt_sliceLeft hObj)
        (hsliceL ▸ hopt.isMinOn_left) hp.mem_domainX hx
    have h2 : 0 ≤ fderiv ℝ P.obj p (0, y - p.2) := by
      simpa using fderiv_nonneg_of_isMinOn hP.convex_domainY (hasFDerivAt_sliceRight hObj)
        (hsliceR ▸ hopt.isMinOn_right) hp.mem_domainY hy
    have hsplit : (x - p.1, y - p.2) = (x - p.1, (0 : F)) + ((0 : E), y - p.2) := by
      ext <;> simp
    rw [hsplit, map_add]; exact add_nonneg h1 h2
  · intro hderiv
    refine ⟨hp, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · have hderivx : 0 ≤ fderiv ℝ P.obj p (x - p.1, 0) := by
        rw [hsliceL] at hx; simpa using hderiv x hx p.2 hp.mem_domainY
      exact convexOn_le_of_fderiv_nonneg (f := fun u ↦ P.obj (u, p.2))
        (hP.convexOn_obj_sliceLeft p.2) (hasFDerivAt_sliceLeft hObj)
        ((mem_feasibleSliceLeft_iff P).mpr hp) hx hderivx
    · have hderivy : 0 ≤ fderiv ℝ P.obj p (0, y - p.2) := by
        rw [hsliceR] at hy; simpa using hderiv p.1 hp.mem_domainX y hy
      exact convexOn_le_of_fderiv_nonneg (f := fun v ↦ P.obj (p.1, v))
        (hP.convexOn_obj_sliceRight p.1) (hasFDerivAt_sliceRight hObj)
        ((mem_feasibleSliceRight_iff P).mpr hp) hy hderivy

/-- For an uncoupled biconvex `BiconvexProgram` (`IsEmpty ιIneq` and `IsEmpty ιEq`), partial
optimality at a feasible differentiable point `p` is equivalent to tangent-cone stationarity. -/
theorem IsBiconvex.isPartiallyOptimal_iff_isFeasibleStationary_uncoupled
    [IsEmpty ιIneq] [IsEmpty ιEq] {P : BiconvexProgram E F ιIneq ιEq} (hP : P.IsBiconvex)
    {p : E × F} (hp : P.IsFeasible p) (hObj : DifferentiableAt ℝ P.obj p) :
    P.IsPartiallyOptimal p ↔ P.IsFeasibleStationary p := by
  refine ⟨fun hopt ↦ ⟨hp, hObj, fun v hv ↦ ?_⟩, hP.isPartiallyOptimal_of_isFeasibleStationary⟩
  have hderiv := (hP.isPartiallyOptimal_iff_forall_fderiv_nonneg_uncoupled hp hObj).mp hopt
  have hfeas_eq : P.feasibleSet = P.domainX ×ˢ P.domainY := by
    ext q; simp [mem_feasibleSet_iff, isFeasible_iff]
  have hconv_prod : Convex ℝ (P.domainX ×ˢ P.domainY) :=
    hP.convex_domainX.prod hP.convex_domainY
  rw [hfeas_eq, VariationalAnalysis.posTangentConeAt_eq_closure_cone_of_convex hconv_prod
    ⟨hp.mem_domainX, hp.mem_domainY⟩] at hv
  have hclosed : IsClosed {w : E × F | 0 ≤ fderiv ℝ P.obj p w} :=
    isClosed_Ici.preimage (fderiv ℝ P.obj p).continuous
  refine hclosed.closure_subset_iff.mpr ?_ hv
  rintro w ⟨t, ht, q, hq, rfl⟩
  simp only [_root_.Set.mem_ofPred_eq, map_smul, smul_eq_mul]
  exact mul_nonneg ht (hderiv q.1 hq.1 q.2 hq.2)

end GeneralStationarity

end BiconvexProgram

/-! ### Coupled counterexamples: linear inequality and biaffine equality programs -/

section Counterexamples

/-- Coupled linear biconvex program on `ℝ × ℝ`: minimize `x + 2y` subject to `-x - y ≤ 0`. -/
@[expose, simps]
def coupledLinearProgram : BiconvexProgram ℝ ℝ (Fin 1) Empty where
  domainX := _root_.Set.univ
  domainY := _root_.Set.univ
  obj p := p.1 + 2 * p.2
  ineqCon _ p := -p.1 - p.2
  eqCon := isEmptyElim

private lemma fderiv_coupledLinear_obj (p : ℝ × ℝ) :
    fderiv ℝ coupledLinearProgram.obj p =
      ContinuousLinearMap.fst ℝ ℝ ℝ + (2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ 2 * q.2) ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hasFDerivAt_snd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p).const_mul 2
  exact (h1.fun_add h2).fderiv

private lemma fderiv_coupledLinear_ineq (p : ℝ × ℝ) :
    fderiv ℝ (coupledLinearProgram.ineqCon 0) p =
      -(ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ -q.1) (-ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst.fun_neg
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hneg : -(ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) =
      -ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ := by
    rw [neg_add, sub_eq_add_neg]
  rw [hneg]; exact (h1.fun_sub h2).fderiv

/-- On `coupledLinearProgram`, `(0, 0)` is partially optimal and satisfies Slater's condition and
LICQ, yet fails tangent-cone stationarity, fails KKT stationarity, and is not locally optimal. -/
theorem coupledLinearProgram_counterexample :
    coupledLinearProgram.IsBiconvex ∧
    (∃ p, coupledLinearProgram.ineqCon 0 p < 0) ∧
    coupledLinearProgram.toNonlinearProgram.HasLICQ (0, 0) ∧
    coupledLinearProgram.IsPartiallyOptimal (0, 0) ∧
    ¬ coupledLinearProgram.IsFeasibleStationary (0, 0) ∧
    (¬ ∃ μ lam, coupledLinearProgram.toNonlinearProgram.IsKKTPoint (0, 0) μ lam) ∧
    ¬ IsLocalMinOn coupledLinearProgram.obj coupledLinearProgram.feasibleSet (0, 0) := by
  have hvalid : coupledLinearProgram.IsBiconvex := by
    refine ⟨convex_univ, convex_univ, ?_, fun _ ↦ ?_, fun j ↦ j.elim⟩
    · refine ⟨convex_univ, convex_univ, fun y _ ↦ ?_, fun x _ ↦ ?_⟩
      · exact (LinearMap.affineOn_add_const (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (2 * y)
          convex_univ).convexOn
      · refine (LinearMap.affineOn_add_const (2 • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) x
          convex_univ).convexOn.congr fun u _ ↦ ?_
        dsimp only [coupledLinearProgram]
        simp only [LinearMap.smul_apply, LinearMap.id_apply]; ring
    · refine ⟨convex_univ, convex_univ, fun y _ ↦ ?_, fun x _ ↦ ?_⟩
      · refine (LinearMap.affineOn_add_const (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) (-y)
          convex_univ).convexOn.congr fun u _ ↦ ?_
        dsimp only [coupledLinearProgram]; simp only [LinearMap.neg_apply, LinearMap.id_apply]; ring
      · refine (LinearMap.affineOn_add_const (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) (-x)
          convex_univ).convexOn.congr fun v _ ↦ ?_
        dsimp only [coupledLinearProgram]; simp only [LinearMap.neg_apply, LinearMap.id_apply]; ring
  have hslater : ∃ p, coupledLinearProgram.ineqCon 0 p < 0 := ⟨(1, 0), by norm_num⟩
  have hineq_deriv : fderiv ℝ (fun q ↦ -coupledLinearProgram.ineqCon 0 q) (0, 0) =
      ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ := by
    have h0 : DifferentiableAt ℝ (coupledLinearProgram.ineqCon 0) (0, 0) := by
      change DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ -q.1 - q.2) (0, 0); fun_prop
    have hd : HasFDerivAt (fun q ↦ -coupledLinearProgram.ineqCon 0 q)
        (-fderiv ℝ (coupledLinearProgram.ineqCon 0) (0, 0)) (0, 0) := h0.hasFDerivAt.fun_neg
    rw [hd.fderiv, fderiv_coupledLinear_ineq (0, 0), neg_neg]
  have hlicq : coupledLinearProgram.toNonlinearProgram.HasLICQ (0, 0) := by
    rw [NonlinearProgram.hasLICQ_iff_forall_sum_eq_zero]
    intro μ lam _ hsum
    dsimp only [BiconvexProgram.toNonlinearProgram] at hsum
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, zero_add, smul_eq_zero] at hsum
    rcases hsum with hlam0 | hzero
    · exact ⟨funext isEmptyElim, funext fun i ↦ by fin_cases i; exact hlam0⟩
    · have heq : fderiv ℝ (fun q ↦ -coupledLinearProgram.ineqCon 0 q) (0, 0) = 0 := hzero
      rw [hineq_deriv] at heq
      have h10 := congr_arg (fun L : StrongDual ℝ (ℝ × ℝ) ↦ L (1, 0)) heq
      norm_num at h10
  have hfeas0 : coupledLinearProgram.IsFeasible (0, 0) := by
    simp [BiconvexProgram.isFeasible_iff]
  have hpopt : coupledLinearProgram.IsPartiallyOptimal (0, 0) := by
    refine ⟨hfeas0, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · have hle : -x - 0 ≤ 0 :=
        ((BiconvexProgram.mem_feasibleSliceLeft_iff _).mp hx).ineqCon_nonpos 0
      change 0 + 2 * 0 ≤ x + 2 * 0; linarith
    · have hle : -0 - y ≤ 0 :=
        ((BiconvexProgram.mem_feasibleSliceRight_iff _).mp hy).ineqCon_nonpos 0
      change 0 + 2 * 0 ≤ 0 + 2 * y; linarith
  have hnotstat : ¬ coupledLinearProgram.IsFeasibleStationary (0, 0) := by
    intro hstat
    have htan :
        ((1 : ℝ), (-1 : ℝ)) ∈ posTangentConeAt coupledLinearProgram.feasibleSet (0, 0) := by
      refine VariationalAnalysis.mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi
        (ξ := fun t : ℝ ↦ (t, -t)) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with t _
        simp [BiconvexProgram.mem_feasibleSet_iff, BiconvexProgram.isFeasible_iff]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        ext <;> simp [ht.ne']
    have hnn := hstat.2.2 (1, -1) htan
    rw [fderiv_coupledLinear_obj] at hnn; norm_num at hnn
  have hnotkkt : ¬ ∃ μ lam, coupledLinearProgram.toNonlinearProgram.IsKKTPoint (0, 0) μ lam := by
    rintro ⟨μ, lam, hkkt⟩
    rw [NonlinearProgram.isKKTPoint_iff] at hkkt
    have hst := hkkt.2.2.2
    dsimp only [BiconvexProgram.toNonlinearProgram] at hst
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, fderiv_coupledLinear_obj, hineq_deriv] at hst
    have h1 := congr_arg (fun L : StrongDual ℝ (ℝ × ℝ) ↦ L (1, 0)) hst
    have h2 := congr_arg (fun L : StrongDual ℝ (ℝ × ℝ) ↦ L (0, 1)) hst
    norm_num at h1 h2; linarith
  have hnotloc :
      ¬ IsLocalMinOn coupledLinearProgram.obj coupledLinearProgram.feasibleSet (0, 0) := by
    intro hmin
    have hcont : ContinuousAt (fun t : ℝ ↦ (t, -t)) 0 :=
      continuousAt_id.prodMk continuousAt_id.neg
    have htend : Tendsto (fun t : ℝ ↦ (t, -t)) (𝓝[>] (0 : ℝ))
        (𝓝[coupledLinearProgram.feasibleSet] (0, 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t _
        simp [BiconvexProgram.mem_feasibleSet_iff, BiconvexProgram.isFeasible_iff]
    rcases ((htend.eventually hmin).and self_mem_nhdsWithin).exists with ⟨t, hle, ht0⟩
    change coupledLinearProgram.obj (0, 0) ≤ coupledLinearProgram.obj (t, -t) at hle
    dsimp only [coupledLinearProgram] at hle; linarith [show (0 : ℝ) < t from ht0]
  exact ⟨hvalid, hslater, hlicq, hpopt, hnotstat, hnotkkt, hnotloc⟩

/-- Coupled biaffine equality biconvex program on `ℝ × ℝ`: minimize `x - y` subject to
`x * y - 1 = 0`. -/
@[expose, simps]
def coupledBiaffineProgram : BiconvexProgram ℝ ℝ Empty (Fin 1) where
  domainX := _root_.Set.univ
  domainY := _root_.Set.univ
  obj p := p.1 - p.2
  ineqCon := isEmptyElim
  eqCon _ p := p.1 * p.2 - 1

private lemma fderiv_coupledBiaffine_obj (p : ℝ × ℝ) :
    fderiv ℝ coupledBiaffineProgram.obj p =
      ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  exact (h1.fun_sub h2).fderiv

private lemma fderiv_coupledBiaffine_eq_one_one :
    fderiv ℝ (coupledBiaffineProgram.eqCon 0) (1, 1) =
      ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (1, 1) :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 1) :=
    hasFDerivAt_snd
  have hmul : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 * q.2 - 1)
      ((1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ + (1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (1, 1) :=
    (h1.fun_mul h2).sub_const 1
  simpa [coupledBiaffineProgram, add_comm] using hmul.fderiv

/-- On `coupledBiaffineProgram`, `(1, 1)` is partially optimal and satisfies LICQ, yet fails
tangent-cone stationarity, fails KKT stationarity, and is not locally optimal. -/
theorem coupledBiaffineProgram_counterexample :
    coupledBiaffineProgram.IsBiconvex ∧
    coupledBiaffineProgram.toNonlinearProgram.HasLICQ (1, 1) ∧
    coupledBiaffineProgram.IsPartiallyOptimal (1, 1) ∧
    ¬ coupledBiaffineProgram.IsFeasibleStationary (1, 1) ∧
    (¬ ∃ μ lam, coupledBiaffineProgram.toNonlinearProgram.IsKKTPoint (1, 1) μ lam) ∧
    ¬ IsLocalMinOn coupledBiaffineProgram.obj coupledBiaffineProgram.feasibleSet (1, 1) := by
  have hvalid : coupledBiaffineProgram.IsBiconvex := by
    refine ⟨convex_univ, convex_univ, ?_, fun i ↦ i.elim, fun _ ↦ ?_⟩
    · refine ⟨convex_univ, convex_univ, fun y _ ↦ ?_, fun x _ ↦ ?_⟩
      · refine (LinearMap.affineOn_add_const (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (-y)
          convex_univ).convexOn.congr fun u _ ↦ ?_
        dsimp only [coupledBiaffineProgram]; simp only [LinearMap.id_apply]; ring
      · refine (LinearMap.affineOn_add_const (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) x
          convex_univ).convexOn.congr fun v _ ↦ ?_
        dsimp only [coupledBiaffineProgram]
        simp only [LinearMap.neg_apply, LinearMap.id_apply]; ring
    · refine ⟨convex_univ, convex_univ, fun y _ ↦ ⟨convex_univ, ?_⟩,
        fun x _ ↦ ⟨convex_univ, ?_⟩⟩
      · intro x₁ _ x₂ _ a b _ _ hab
        dsimp only [coupledBiaffineProgram, smul_eq_mul]
        calc (a * x₁ + b * x₂) * y - 1
            = a * (x₁ * y - 1) + b * (x₂ * y - 1) + (a + b - 1) := by ring
          _ = a * (x₁ * y - 1) + b * (x₂ * y - 1) := by rw [hab]; ring
      · intro y₁ _ y₂ _ a b _ _ hab
        dsimp only [coupledBiaffineProgram, smul_eq_mul]
        calc x * (a * y₁ + b * y₂) - 1
            = a * (x * y₁ - 1) + b * (x * y₂ - 1) + (a + b - 1) := by ring
          _ = a * (x * y₁ - 1) + b * (x * y₂ - 1) := by rw [hab]; ring
  have hlicq : coupledBiaffineProgram.toNonlinearProgram.HasLICQ (1, 1) := by
    rw [NonlinearProgram.hasLICQ_iff_forall_sum_eq_zero]
    intro μ lam _ hsum
    dsimp only [BiconvexProgram.toNonlinearProgram] at hsum
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero, smul_eq_zero] at hsum
    rcases hsum with hμ0 | hzero
    · exact ⟨funext fun j ↦ by fin_cases j; exact hμ0, funext isEmptyElim⟩
    · rw [fderiv_coupledBiaffine_eq_one_one] at hzero
      have h10 := congr_arg (fun L : StrongDual ℝ (ℝ × ℝ) ↦ L (1, 0)) hzero
      norm_num at h10
  have hfeas1 : coupledBiaffineProgram.IsFeasible (1, 1) := by
    simp [BiconvexProgram.isFeasible_iff]
  have hpopt : coupledBiaffineProgram.IsPartiallyOptimal (1, 1) := by
    refine ⟨hfeas1, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · have heq : x * 1 - 1 = 0 :=
        ((BiconvexProgram.mem_feasibleSliceLeft_iff _).mp hx).eqCon_eq_zero 0
      have hx1 : x = 1 := by linarith
      subst hx1; exact le_rfl
    · have heq : 1 * y - 1 = 0 :=
        ((BiconvexProgram.mem_feasibleSliceRight_iff _).mp hy).eqCon_eq_zero 0
      have hy1 : y = 1 := by linarith
      subst hy1; exact le_rfl
  let ξ : ℝ → ℝ × ℝ := fun t ↦ (1 - t, (1 - t)⁻¹)
  have hξ_feas : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ξ t ∈ coupledBiaffineProgram.feasibleSet := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have hne : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
    simp [ξ, BiconvexProgram.mem_feasibleSet_iff, BiconvexProgram.isFeasible_iff,
      mul_inv_cancel₀ hne]
  have hnotstat : ¬ coupledBiaffineProgram.IsFeasibleStationary (1, 1) := by
    intro hstat
    have hderiv1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (0 : ℝ))
    have hderiv2 : HasDerivAt (fun t : ℝ ↦ (1 - t)⁻¹) 1 0 := by
      simpa using hderiv1.fun_inv (by norm_num)
    have hderiv : HasDerivAt ξ (-1, 1) 0 := hderiv1.prodMk hderiv2
    have htan :
        ((-1 : ℝ), (1 : ℝ)) ∈ posTangentConeAt coupledBiaffineProgram.feasibleSet (1, 1) := by
      refine VariationalAnalysis.mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi hξ_feas ?_
      have hslope := (hasDerivAt_iff_tendsto_slope.1 hderiv).mono_left
        (nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt ht : _root_.Set.Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ))
      refine hslope.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [slope_def_module]
      ext
      · simp [ξ, smul_eq_mul, ht.ne']
      · simp [ξ, smul_eq_mul]
    have hnn := hstat.2.2 (-1, 1) htan
    rw [fderiv_coupledBiaffine_obj] at hnn; norm_num at hnn
  have hnotkkt : ¬ ∃ μ lam, coupledBiaffineProgram.toNonlinearProgram.IsKKTPoint (1, 1) μ lam := by
    rintro ⟨μ, lam, hkkt⟩
    rw [NonlinearProgram.isKKTPoint_iff] at hkkt
    have hst := hkkt.2.2.2
    dsimp only [BiconvexProgram.toNonlinearProgram] at hst
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.univ_eq_empty,
      Finset.sum_empty, sub_zero, fderiv_coupledBiaffine_obj,
      fderiv_coupledBiaffine_eq_one_one] at hst
    have h1 := congr_arg (fun L : StrongDual ℝ (ℝ × ℝ) ↦ L (1, 0)) hst
    have h2 := congr_arg (fun L : StrongDual ℝ (ℝ × ℝ) ↦ L (0, 1)) hst
    norm_num at h1 h2; linarith
  have hnotloc :
      ¬ IsLocalMinOn coupledBiaffineProgram.obj coupledBiaffineProgram.feasibleSet (1, 1) := by
    intro hmin
    have hcont : ContinuousAt ξ 0 := by
      have hc1 : ContinuousAt (fun t : ℝ ↦ 1 - t) 0 := by fun_prop
      have hc2 : ContinuousAt (fun t : ℝ ↦ (1 - t)⁻¹) 0 :=
        ContinuousAt.inv₀ (by fun_prop) (by norm_num)
      exact hc1.prodMk hc2
    have htend : Tendsto ξ (𝓝[>] (0 : ℝ)) (𝓝[coupledBiaffineProgram.feasibleSet] (1, 1)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hξ_feas⟩
      have hξ0 : ξ 0 = (1, 1) := by simp [ξ]
      exact (hξ0 ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds
    rcases ((htend.eventually hmin).and (Ioo_mem_nhdsGT one_pos)).exists with ⟨t, hle, ht⟩
    have h1 : (1 - t) < 1 := by linarith [ht.1]
    have h2 : 1 < (1 - t)⁻¹ := one_lt_inv_iff₀.mpr ⟨by linarith [ht.2], h1⟩
    change coupledBiaffineProgram.obj (1, 1) ≤ coupledBiaffineProgram.obj (ξ t) at hle
    simp only [coupledBiaffineProgram, sub_self, ξ] at hle; linarith
  exact ⟨hvalid, hlicq, hpopt, hnotstat, hnotkkt, hnotloc⟩

end Counterexamples

end Stationarity

/-! ### 4. Feasibility and Zero-Slack Penalty Exactness -/

namespace BiconvexProgram

section RelaxationExactness
variable {E F ιIneq ιEq : Type*}

/-- Whenever `domainX` and `domainY` are nonempty, the slack relaxation is feasible. -/
theorem exists_isRelaxFeasible (P : BiconvexProgram E F ιIneq ιEq)
    (hX : P.domainX.Nonempty) (hY : P.domainY.Nonempty) :
    ∃ p s t, P.IsRelaxFeasible p s t := by
  rcases hX with ⟨x₀, hx₀⟩
  rcases hY with ⟨y₀, hy₀⟩
  exact ⟨(x₀, y₀), fun i ↦ max (P.ineqCon i (x₀, y₀)) 0, fun j ↦ P.eqCon j (x₀, y₀),
    hx₀, hy₀, fun _ ↦ le_max_right _ _, fun _ ↦ le_max_left _ _, fun _ ↦ rfl⟩

/-- Any relax-feasible tuple `(p, s, t)` with zero total slack penalty `slackPenalty s t = 0`
has `s = 0`, `t = 0`, and `P.IsFeasible p`. -/
theorem isFeasible_of_isRelaxFeasible_slack_zero [Fintype ιIneq] [Fintype ιEq]
    {P : BiconvexProgram E F ιIneq ιEq} {p : E × F} {s : ιIneq → ℝ} {t : ιEq → ℝ}
    (hfeas : P.IsRelaxFeasible p s t) (hzero : slackPenalty s t = 0) :
    s = 0 ∧ t = 0 ∧ P.IsFeasible p := by
  have hs_nn : 0 ≤ ∑ i, s i := Finset.sum_nonneg fun i _ ↦ hfeas.2.2.1 i
  have ht_nn : 0 ≤ ∑ j, |t j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg (t j)
  rw [slackPenalty_def] at hzero
  have hs_sum : ∑ i, s i = 0 := by linarith
  have ht_sum : ∑ j, |t j| = 0 := by linarith
  have hs0 : s = 0 := funext fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hfeas.2.2.1 k).mp hs_sum i (Finset.mem_univ i)
  have ht0 : t = 0 := funext fun j ↦
    abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ abs_nonneg (t k)).mp ht_sum j
      (Finset.mem_univ j))
  refine ⟨hs0, ht0, hfeas.1, hfeas.2.1, fun i ↦ ?_, fun j ↦ ?_⟩
  · simpa [hs0] using hfeas.2.2.2.1 i
  · simpa [ht0] using hfeas.2.2.2.2 j

/-- Any partially optimal point `(p, s, t)` for the penalty relaxation with zero slack
`slackPenalty s t = 0` is partially optimal for the original program `P`. -/
theorem isPartiallyOptimal_of_isPenaltyPartiallyOptimal_slack_zero [Fintype ιIneq] [Fintype ιEq]
    {P : BiconvexProgram E F ιIneq ιEq} {ν : ℝ} {p : E × F} {s : ιIneq → ℝ} {t : ιEq → ℝ}
    (hopt : P.IsPenaltyPartiallyOptimal ν p s t) (hzero : slackPenalty s t = 0) :
    P.IsPartiallyOptimal p := by
  have hfeas : P.IsFeasible p := (P.isFeasible_of_isRelaxFeasible_slack_zero hopt.1 hzero).2.2
  refine ⟨hfeas, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have hx_feas := (mem_feasibleSliceLeft_iff P).mp hx
    have hle := hopt.2.1 x 0 0
      ⟨hx_feas.1, hx_feas.2.1, fun _ ↦ le_rfl, hx_feas.2.2.1, hx_feas.2.2.2⟩
    simpa [penaltyObjective_def, hzero] using hle
  · have hy_feas := (mem_feasibleSliceRight_iff P).mp hy
    have hle := hopt.2.2 y 0 0
      ⟨hy_feas.1, hy_feas.2.1, fun _ ↦ le_rfl, hy_feas.2.2.1, hy_feas.2.2.2⟩
    simpa [penaltyObjective_def, hzero] using hle

end RelaxationExactness
end BiconvexProgram
end Optimization
end PaperLib
