/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.NonlinearProgramming.SemiInfinite.Basic
public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Topology.Order.Lattice

/-!
# Helly Finite-Dimensional Reduction and Quantitative Relaxation Stability for Minimax SIPs

This module develops Helly's finite-dimensional reduction theory and quantitative stability
estimates for convex constrained minimax semi-infinite programs of the form
$$\min_{x \in C_0} \sup_{u \in U} J(x, u) \quad \text{subject to} \quad g_0(x, u) \le 0
\quad (u \in U)$$
over a decision space `E` and constraint index space `I`.

1. **Minimax and finite-tuple subproblem API**: `PaperLib.Optimization.minimaxFeasibleSet`,
   `PaperLib.Optimization.minimaxObj`, `PaperLib.Optimization.minimaxValue`,
   `PaperLib.Optimization.tupleFeasibleSet`, `PaperLib.Optimization.tupleObj`,
   `PaperLib.Optimization.tupleSubproblem` (via `SemiInfiniteProgram.ofMinimax`),
   `PaperLib.Optimization.tupleValue`, `PaperLib.Optimization.IsTupleSlaterFeasible`, and
   `PaperLib.Optimization.tupleDomain`, together with `_def`/`@[grind =]` characterizations,
   Weierstrass attainment of `tupleSubproblem`, and the relaxation lower bound
   `tupleValue_le_minimaxValue`.
2. **Helly feasibility and strict lower approximation**:
   `PaperLib.Optimization.nonempty_minimaxFeasibleSet_of_isTupleSlaterFeasible` via
   `Convex.helly_theorem_compact'` and
   `PaperLib.Optimization.exists_lt_tupleValue_of_lt_minimaxValue`.
3. **Uniform Slater margin and quantitative Lipschitz stability**:
   `PaperLib.Optimization.exists_uniform_slater_margin` via Berge envelope continuity
   (`SemiInfiniteProgram.continuousOn_maxViolationOn_of_isCompact`),
   `PaperLib.Optimization.lipschitzOnWith_tupleValue` with convex blend weight
   `θ = L_g r / (δ + L_g r)`, `PaperLib.Optimization.continuousOn_tupleValue`, and
   `PaperLib.Optimization.exists_isMaxOn_tupleValue`.
4. **Exact finite reduction equality**: `PaperLib.Optimization.exists_exactReduction_of_isMinimax`
   unifying primal minimax epigraph optimality (`SemiInfiniteProgram.ofMinimax`), global Lipschitz
   regularity, and `minimaxValue C₀ U J g₀ = tupleValue C₀ J g₀ uStar` at a `dim E + 1` tuple
   maximizer `uStar`.
5. **Non-vacuity and Helly-dimension sharpness witnesses on `ℝ`**: `hellyWitnessPosProgram`,
   `hellyWitnessPos`, `hellyWitnessPos_exact`, `hellyWitnessSharpProgram`, and
   `hellyWitnessSharp_gap`.

## Main declarations

- `PaperLib.Optimization.minimaxFeasibleSet`, `PaperLib.Optimization.minimaxObj`,
  `PaperLib.Optimization.minimaxValue`, `PaperLib.Optimization.tupleFeasibleSet`,
  `PaperLib.Optimization.tupleObj`, `PaperLib.Optimization.tupleSubproblem`,
  `PaperLib.Optimization.tupleValue`, `PaperLib.Optimization.IsTupleSlaterFeasible`,
  `PaperLib.Optimization.tupleDomain`.
- `PaperLib.Optimization.exists_isOptimal_tupleSubproblem`,
  `PaperLib.Optimization.tupleValue_eq_of_isMinOn`, `PaperLib.Optimization.tupleValue_le_tupleObj`,
  `PaperLib.Optimization.le_tupleValue_of_forall`,
  `PaperLib.Optimization.tupleValue_le_minimaxValue`.
- `PaperLib.Optimization.exists_lt_tupleValue_of_lt_minimaxValue`,
  `PaperLib.Optimization.nonempty_minimaxFeasibleSet_of_isTupleSlaterFeasible`.
- `PaperLib.Optimization.exists_uniform_slater_margin`,
  `PaperLib.Optimization.lipschitzOnWith_tupleValue`,
  `PaperLib.Optimization.continuousOn_tupleValue`,
  `PaperLib.Optimization.exists_isMaxOn_tupleValue`,
  `PaperLib.Optimization.exists_exactReduction_of_isMinimax`.
- `PaperLib.Optimization.hellyWitnessPosProgram`, `PaperLib.Optimization.hellyWitnessPos`,
  `PaperLib.Optimization.hellyWitnessPos_exact`, `PaperLib.Optimization.hellyWitnessSharpProgram`,
  `PaperLib.Optimization.hellyWitnessSharp_gap`.
-/

public section

open Filter Set
open scoped NNReal Topology

namespace PaperLib.Optimization

/-! ### 1. Minimax and Finite-Tuple Subproblem API -/

section MinimaxDefs

variable {E I : Type*}

/-- Feasible set `{x ∈ C₀ | ∀ u ∈ U, g₀ x u ≤ 0}` of the constrained minimax problem over `C₀`
subject to parametric inequalities indexed by `U`. -/
def minimaxFeasibleSet (C₀ : Set E) (U : Set I) (g₀ : E → I → ℝ) : Set E :=
  {x ∈ C₀ | ∀ u ∈ U, g₀ x u ≤ 0}

theorem minimaxFeasibleSet_def (C₀ : Set E) (U : Set I) (g₀ : E → I → ℝ) :
    minimaxFeasibleSet C₀ U g₀ = {x ∈ C₀ | ∀ u ∈ U, g₀ x u ≤ 0} := by
  rfl

@[grind =]
theorem mem_minimaxFeasibleSet_iff {C₀ : Set E} {U : Set I} {g₀ : E → I → ℝ} {x : E} :
    x ∈ minimaxFeasibleSet C₀ U g₀ ↔ x ∈ C₀ ∧ ∀ u ∈ U, g₀ x u ≤ 0 := by
  rfl

/-- Worst-case minimax objective `sup_{u ∈ U} J x u` evaluated via `sSup ((J x) '' U)`. -/
noncomputable def minimaxObj (U : Set I) (J : E → I → ℝ) (x : E) : ℝ :=
  sSup ((J x) '' U)

theorem minimaxObj_def (U : Set I) (J : E → I → ℝ) (x : E) :
    minimaxObj U J x = sSup ((J x) '' U) := by
  rfl

/-- Upper bound `J x u ≤ minimaxObj U J x` for `u ∈ U` whenever `(J x) '' U` is bounded above. -/
theorem le_minimaxObj {U : Set I} {J : E → I → ℝ} {x : E} {u : I}
    (hbdd : BddAbove ((J x) '' U)) (hu : u ∈ U) : J x u ≤ minimaxObj U J x := by
  exact le_csSup hbdd (mem_image_of_mem (J x) hu)

/-- Characterization of `minimaxObj U J x ≤ c` when `U` is nonempty and `(J x) '' U` is bounded
above. -/
theorem minimaxObj_le_iff {U : Set I} {J : E → I → ℝ} {x : E} {c : ℝ}
    (hU : U.Nonempty) (hbdd : BddAbove ((J x) '' U)) :
    minimaxObj U J x ≤ c ↔ ∀ u ∈ U, J x u ≤ c := by
  rw [minimaxObj_def, csSup_le_iff hbdd (hU.image (J x)), forall_mem_image]

/-- Optimal value `inf_{x ∈ minimaxFeasibleSet C₀ U g₀} minimaxObj U J x` of the constrained
minimax problem. -/
noncomputable def minimaxValue (C₀ : Set E) (U : Set I) (J g₀ : E → I → ℝ) : ℝ :=
  sInf ((minimaxObj U J) '' minimaxFeasibleSet C₀ U g₀)

theorem minimaxValue_def (C₀ : Set E) (U : Set I) (J g₀ : E → I → ℝ) :
    minimaxValue C₀ U J g₀ = sInf ((minimaxObj U J) '' minimaxFeasibleSet C₀ U g₀) := by
  rfl

/-- Any feasible point `x ∈ minimaxFeasibleSet C₀ U g₀` gives an upper bound on `minimaxValue`
whenever the minimax objective image is bounded below on the feasible set. -/
theorem minimaxValue_le {C₀ : Set E} {U : Set I} {J g₀ : E → I → ℝ} {x : E}
    (hbdd : BddBelow ((minimaxObj U J) '' minimaxFeasibleSet C₀ U g₀))
    (hx : x ∈ minimaxFeasibleSet C₀ U g₀) :
    minimaxValue C₀ U J g₀ ≤ minimaxObj U J x := by
  exact csInf_le hbdd (mem_image_of_mem (minimaxObj U J) hx)

/-- Feasible set `{x ∈ C₀ | ∀ i : Fin m, g₀ x (u i) ≤ 0}` of the finite `m`-tuple relaxation
indexed by `u : Fin m → I`. -/
def tupleFeasibleSet {m : ℕ} (C₀ : Set E) (g₀ : E → I → ℝ) (u : Fin m → I) : Set E :=
  {x ∈ C₀ | ∀ i : Fin m, g₀ x (u i) ≤ 0}

theorem tupleFeasibleSet_def {m : ℕ} (C₀ : Set E) (g₀ : E → I → ℝ) (u : Fin m → I) :
    tupleFeasibleSet C₀ g₀ u = {x ∈ C₀ | ∀ i : Fin m, g₀ x (u i) ≤ 0} := by
  rfl

@[grind =]
theorem mem_tupleFeasibleSet_iff {m : ℕ} {C₀ : Set E} {g₀ : E → I → ℝ} {u : Fin m → I} {x : E} :
    x ∈ tupleFeasibleSet C₀ g₀ u ↔ x ∈ C₀ ∧ ∀ i : Fin m, g₀ x (u i) ≤ 0 := by
  rfl

/-- Finite minimax objective `sSup (Set.range fun i : Fin m ↦ J x (u i))` associated with the
`m`-tuple `u : Fin m → I`. -/
noncomputable def tupleObj {m : ℕ} (J : E → I → ℝ) (u : Fin m → I) (x : E) : ℝ :=
  sSup (Set.range fun i : Fin m ↦ J x (u i))

theorem tupleObj_def {m : ℕ} (J : E → I → ℝ) (u : Fin m → I) (x : E) :
    tupleObj J u x = sSup (Set.range fun i : Fin m ↦ J x (u i)) := by
  rfl

/-- Each coordinate evaluation `J x (u i)` is bounded above by `tupleObj J u x`. -/
theorem le_tupleObj {m : ℕ} {J : E → I → ℝ} {u : Fin m → I} {x : E} (i : Fin m) :
    J x (u i) ≤ tupleObj J u x := by
  exact le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩

/-- Characterization of `tupleObj J u x ≤ c` when `m ≠ 0` (`[NeZero m]`). -/
theorem tupleObj_le_iff {m : ℕ} [NeZero m] {J : E → I → ℝ} {u : Fin m → I} {x : E} {c : ℝ} :
    tupleObj J u x ≤ c ↔ ∀ i : Fin m, J x (u i) ≤ c := by
  rw [tupleObj_def, csSup_le_iff (Set.finite_range _).bddAbove (Set.range_nonempty _),
    Set.forall_mem_range]

/-- Epigraph semi-infinite program on `E × ℝ` with finite index set `Fin m` associated with the
`m`-tuple `u : Fin m → I`. -/
def tupleSubproblem {m : ℕ} (C₀ : Set E) (J g₀ : E → I → ℝ) (u : Fin m → I) :
    SemiInfiniteProgram (E × ℝ) (Fin m) :=
  SemiInfiniteProgram.ofMinimax C₀ Set.univ (fun x i ↦ J x (u i)) (fun x i ↦ g₀ x (u i))

theorem tupleSubproblem_def {m : ℕ} (C₀ : Set E) (J g₀ : E → I → ℝ) (u : Fin m → I) :
    tupleSubproblem C₀ J g₀ u =
      SemiInfiniteProgram.ofMinimax C₀ Set.univ (fun x i ↦ J x (u i)) (fun x i ↦ g₀ x (u i)) := by
  rfl

/-- Optimal value `sInf (tupleObj J u '' tupleFeasibleSet C₀ g₀ u)` of the `m`-tuple minimax
relaxation indexed by `u : Fin m → I`. -/
noncomputable def tupleValue {m : ℕ} (C₀ : Set E) (J g₀ : E → I → ℝ) (u : Fin m → I) : ℝ :=
  sInf (tupleObj J u '' tupleFeasibleSet C₀ g₀ u)

theorem tupleValue_def {m : ℕ} (C₀ : Set E) (J g₀ : E → I → ℝ) (u : Fin m → I) :
    tupleValue C₀ J g₀ u = sInf (tupleObj J u '' tupleFeasibleSet C₀ g₀ u) := by
  rfl

/-- `m`-tuple Slater feasibility: every `m`-tuple `u` in `U` admits a point `x ∈ C₀` strictly
satisfying `g₀ x (u i) < 0` for all `i : Fin m`. -/
def IsTupleSlaterFeasible {m : ℕ} (C₀ : Set E) (U : Set I) (g₀ : E → I → ℝ) : Prop :=
  ∀ u : Fin m → I, (∀ i, u i ∈ U) → ∃ x ∈ C₀, ∀ i, g₀ x (u i) < 0

theorem isTupleSlaterFeasible_def {m : ℕ} (C₀ : Set E) (U : Set I) (g₀ : E → I → ℝ) :
    IsTupleSlaterFeasible (m := m) C₀ U g₀ =
      (∀ u : Fin m → I, (∀ i, u i ∈ U) → ∃ x ∈ C₀, ∀ i, g₀ x (u i) < 0) := by
  rfl

@[grind =]
theorem isTupleSlaterFeasible_iff {m : ℕ} {C₀ : Set E} {U : Set I} {g₀ : E → I → ℝ} :
    IsTupleSlaterFeasible (m := m) C₀ U g₀ ↔
      ∀ u : Fin m → I, (∀ i, u i ∈ U) → ∃ x ∈ C₀, ∀ i, g₀ x (u i) < 0 := by
  rfl

/-- Domain `{u : Fin m → I | ∀ i, u i ∈ U}` of `m`-tuples valued in `U`. -/
def tupleDomain {m : ℕ} (U : Set I) : Set (Fin m → I) :=
  Set.pi Set.univ fun _ : Fin m ↦ U

theorem tupleDomain_def {m : ℕ} (U : Set I) :
    tupleDomain (m := m) U = Set.pi Set.univ fun _ : Fin m ↦ U := by
  rfl

@[grind =]
theorem mem_tupleDomain_iff {m : ℕ} {U : Set I} {u : Fin m → I} :
    u ∈ tupleDomain (m := m) U ↔ ∀ i : Fin m, u i ∈ U := by simp [tupleDomain_def]

/-- Exact evaluation of `tupleValue` at any minimizer of `tupleObj J u` on
`tupleFeasibleSet C₀ g₀ u`. -/
theorem tupleValue_eq_of_isMinOn {m : ℕ} {C₀ : Set E} {J g₀ : E → I → ℝ} {u : Fin m → I}
    {x : E} (hx : x ∈ tupleFeasibleSet C₀ g₀ u)
    (hmin : IsMinOn (tupleObj J u) (tupleFeasibleSet C₀ g₀ u) x) :
    tupleValue C₀ J g₀ u = tupleObj J u x := by
  rw [tupleValue_def]
  exact csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨_, mem_image_of_mem _ hx⟩
    (forall_mem_image.2 (isMinOn_iff.1 hmin)) fun _ hc ↦ ⟨_, mem_image_of_mem _ hx, hc⟩

/-- Any tuple-feasible point `x` upper-bounds `tupleValue C₀ J g₀ u` whenever the objective image is
bounded below. -/
theorem tupleValue_le_tupleObj {m : ℕ} {C₀ : Set E} {J g₀ : E → I → ℝ} {u : Fin m → I} {x : E}
    (hbdd : BddBelow (tupleObj J u '' tupleFeasibleSet C₀ g₀ u))
    (hx : x ∈ tupleFeasibleSet C₀ g₀ u) : tupleValue C₀ J g₀ u ≤ tupleObj J u x := by
  exact csInf_le hbdd (mem_image_of_mem (tupleObj J u) hx)

/-- Any uniform lower bound on `tupleObj J u` over a nonempty `tupleFeasibleSet C₀ g₀ u`
lower-bounds `tupleValue C₀ J g₀ u`. -/
theorem le_tupleValue_of_forall {m : ℕ} {C₀ : Set E} {J g₀ : E → I → ℝ} {u : Fin m → I}
    {c : ℝ} (hne : (tupleFeasibleSet C₀ g₀ u).Nonempty)
    (hc : ∀ x ∈ tupleFeasibleSet C₀ g₀ u, c ≤ tupleObj J u x) : c ≤ tupleValue C₀ J g₀ u := by
  exact le_csInf (hne.image (tupleObj J u)) (forall_mem_image.2 hc)

end MinimaxDefs

section TupleSubproblemAttainment

private lemma continuousOn_prod_fst_slice {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {A : Set α} {B : Set β} {f : α → β → ℝ} (hf : ContinuousOn (Function.uncurry f) (A ×ˢ B))
    {b : β} (hb : b ∈ B) : ContinuousOn (fun a ↦ f a b) A :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ ha ↦ ⟨ha, hb⟩

private lemma continuousOn_prod_snd_slice {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {A : Set α} {B : Set β} {f : α → β → ℝ} (hf : ContinuousOn (Function.uncurry f) (A ×ˢ B))
    {a : α} (ha : a ∈ A) : ContinuousOn (f a) B :=
  hf.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hb ↦ ⟨ha, hb⟩

private lemma tupleObj_eq_sup' {E I : Type*} {m : ℕ} [NeZero m]
    (J : E → I → ℝ) (u : Fin m → I) (x : E) :
    tupleObj J u x = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ J x (u i)) := by
  rw [tupleObj_def]
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨J x (u 0), ⟨0, rfl⟩⟩
    (by rintro _ ⟨i, rfl⟩; exact Finset.le_sup' (fun j ↦ J x (u j)) (Finset.mem_univ i)) ?_
  intro c hc; by_contra hnot; push Not at hnot
  exact not_lt_of_ge (Finset.sup'_le _ _ fun i _ ↦ hnot _ ⟨i, rfl⟩) hc

private lemma tupleObj_lt_iff {E I : Type*} {m : ℕ} [NeZero m] {J : E → I → ℝ}
    {u : Fin m → I} {x : E} {c : ℝ} :
    tupleObj J u x < c ↔ ∀ i : Fin m, J x (u i) < c := by
  rw [tupleObj_eq_sup', Finset.sup'_lt_iff]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

private lemma continuousOn_tupleObj {E I : Type*} [TopologicalSpace E] {m : ℕ} [NeZero m]
    {C₀ : Set E} {J : E → I → ℝ} {u : Fin m → I}
    (hJ : ∀ i : Fin m, ContinuousOn (fun x ↦ J x (u i)) C₀) :
    ContinuousOn (tupleObj J u) C₀ := by
  rw [show tupleObj J u = fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ J x (u i))
    from funext (tupleObj_eq_sup' J u)]
  exact ContinuousOn.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ hJ i

private lemma isCompact_tupleFeasibleSet {E I : Type*} [TopologicalSpace E] {m : ℕ}
    {C₀ : Set E} {g₀ : E → I → ℝ} {u : Fin m → I} (hC₀_comp : IsCompact C₀)
    (hg : ∀ i : Fin m, ContinuousOn (fun x ↦ g₀ x (u i)) C₀) :
    IsCompact (tupleFeasibleSet C₀ g₀ u) := by
  let P : SemiInfiniteProgram E (Fin m) :=
    { baseSet := C₀, indexSet := Set.univ, obj := fun _ ↦ 0, constraint := fun x i ↦ g₀ x (u i) }
  rw [show tupleFeasibleSet C₀ g₀ u = P.feasibleOn Set.univ by
    ext x; simp [P, mem_tupleFeasibleSet_iff, SemiInfiniteProgram.mem_feasibleOn_iff]]
  exact P.isCompact_feasibleOn hC₀_comp fun i _ ↦ hg i

private lemma bddBelow_tupleObj_of_isCompact {E I : Type*} [TopologicalSpace E] {m : ℕ}
    [NeZero m] {C₀ : Set E} {J g₀ : E → I → ℝ} {u : Fin m → I}
    (hC₀_comp : IsCompact C₀) (hJ : ∀ i : Fin m, ContinuousOn (fun x ↦ J x (u i)) C₀) :
    BddBelow (tupleObj J u '' tupleFeasibleSet C₀ g₀ u) :=
  (hC₀_comp.image_of_continuousOn (continuousOn_tupleObj hJ)).bddBelow.mono
    (image_mono (fun _ hx ↦ hx.1))

private lemma exists_isMinOn_tupleObj_of_isCompact {E I : Type*} [TopologicalSpace E] {m : ℕ}
    [NeZero m] {C₀ : Set E} {J g₀ : E → I → ℝ} {u : Fin m → I}
    (hC₀_comp : IsCompact C₀) (hJ : ∀ i : Fin m, ContinuousOn (fun x ↦ J x (u i)) C₀)
    (hg : ∀ i : Fin m, ContinuousOn (fun x ↦ g₀ x (u i)) C₀)
    (hfeas : (tupleFeasibleSet C₀ g₀ u).Nonempty) :
    ∃ x ∈ tupleFeasibleSet C₀ g₀ u, IsMinOn (tupleObj J u) (tupleFeasibleSet C₀ g₀ u) x :=
  (isCompact_tupleFeasibleSet hC₀_comp hg).exists_isMinOn hfeas
    ((continuousOn_tupleObj hJ).mono (fun _ hx ↦ hx.1))

/-- Weierstrass attainment for `tupleSubproblem C₀ J g₀ u`: under compactness of `C₀`, slice
continuity of `J` and `g₀` at each coordinate `u i`, and nonempty tuple feasibility, there exists
`x ∈ tupleFeasibleSet C₀ g₀ u` attaining `tupleValue C₀ J g₀ u` such that
`(x, tupleValue C₀ J g₀ u)` is globally optimal for `tupleSubproblem C₀ J g₀ u`. -/
theorem exists_isOptimal_tupleSubproblem {E I : Type*} [TopologicalSpace E] {m : ℕ} [NeZero m]
    {C₀ : Set E} {J g₀ : E → I → ℝ} {u : Fin m → I} (hC₀_comp : IsCompact C₀)
    (hJ : ∀ i : Fin m, ContinuousOn (fun x ↦ J x (u i)) C₀)
    (hg : ∀ i : Fin m, ContinuousOn (fun x ↦ g₀ x (u i)) C₀)
    (hfeas : (tupleFeasibleSet C₀ g₀ u).Nonempty) :
    ∃ x ∈ tupleFeasibleSet C₀ g₀ u,
      (tupleSubproblem C₀ J g₀ u).IsOptimal (x, tupleValue C₀ J g₀ u) ∧
        tupleValue C₀ J g₀ u = tupleObj J u x ∧
        IsMinOn (tupleObj J u) (tupleFeasibleSet C₀ g₀ u) x := by
  obtain ⟨x, hx, hmin⟩ := exists_isMinOn_tupleObj_of_isCompact hC₀_comp hJ hg hfeas
  have hval := tupleValue_eq_of_isMinOn hx hmin
  refine ⟨x, hx, ?_, hval, hmin⟩
  rw [tupleSubproblem_def, SemiInfiniteProgram.isOptimal_ofMinimax_iff Set.univ_nonempty]
  · refine ⟨hx.1, fun i _ ↦ hx.2 i, ?_, ?_⟩
    · simpa only [Set.image_univ, ← tupleObj_def] using hval
    · simpa only [Set.image_univ, ← tupleObj_def, Set.mem_univ, forall_true_left,
        ← tupleFeasibleSet_def] using hmin
  · intro _ _ _; rw [Set.image_univ]; exact (Set.finite_range _).bddAbove

/-- Relaxation lower bound: for every tuple `u ∈ tupleDomain U` (`m ≠ 0`), `tupleValue C₀ J g₀ u`
is bounded above by `minimaxValue C₀ U J g₀`. -/
theorem tupleValue_le_minimaxValue {E I : Type*} [TopologicalSpace E] [TopologicalSpace I]
    {m : ℕ} [NeZero m] {C₀ : Set E} {U : Set I} {J g₀ : E → I → ℝ} {u : Fin m → I}
    (hC₀_comp : IsCompact C₀) (hU_comp : IsCompact U)
    (hJ_cont : ContinuousOn (Function.uncurry J) (C₀ ×ˢ U))
    (hfeas : (minimaxFeasibleSet C₀ U g₀).Nonempty)
    (hu : u ∈ tupleDomain (m := m) U) :
    tupleValue C₀ J g₀ u ≤ minimaxValue C₀ U J g₀ := by
  have hu_mem : ∀ i : Fin m, u i ∈ U := mem_tupleDomain_iff.1 hu
  have hbdd : BddBelow (tupleObj J u '' tupleFeasibleSet C₀ g₀ u) :=
    bddBelow_tupleObj_of_isCompact hC₀_comp fun i ↦ continuousOn_prod_fst_slice hJ_cont (hu_mem i)
  rw [minimaxValue_def]
  refine le_csInf (hfeas.image (minimaxObj U J)) (forall_mem_image.2 fun x hx ↦ ?_)
  have hbdd_x : BddAbove ((J x) '' U) :=
    (hU_comp.image_of_continuousOn (continuousOn_prod_snd_slice hJ_cont hx.1)).bddAbove
  exact (tupleValue_le_tupleObj hbdd ⟨hx.1, fun i ↦ hx.2 (u i) (hu_mem i)⟩).trans
    (tupleObj_le_iff.2 fun i ↦ le_minimaxObj hbdd_x (hu_mem i))

end TupleSubproblemAttainment

/-! ### 2. Helly Feasibility and Exact Lower Approximation -/

section HellyReduction

private lemma convex_sep_le_of_convexOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {C₀ : Set E} (hC₀ : Convex ℝ C₀) {f : E → ℝ} (hf : ConvexOn ℝ C₀ f) (r : ℝ) :
    Convex ℝ {x ∈ C₀ | f x ≤ r} := fun _ hx _ hy _ _ ha hb hab ↦
  ⟨hC₀ hx.1 hy.1 ha hb hab, (hf.2 hx.1 hy.1 ha hb hab).trans
    ((add_le_add (smul_le_smul_of_nonneg_left hx.2 ha)
      (smul_le_smul_of_nonneg_left hy.2 hb)).trans_eq (Convex.combo_self hab r))⟩

private lemma isCompact_sep_le_of_continuousOn {E : Type*} [TopologicalSpace E]
    {C₀ : Set E} (hC₀ : IsCompact C₀) {f : E → ℝ} (hf : ContinuousOn f C₀) (r : ℝ) :
    IsCompact {x ∈ C₀ | f x ≤ r} := by
  have hcomp_univ : CompactSpace C₀ := isCompact_iff_compactSpace.1 hC₀
  let K : Set C₀ := (C₀.domRestrict f) ⁻¹' Iic r
  rw [show {x ∈ C₀ | f x ≤ r} = Subtype.val '' K by
    ext x; exact ⟨fun ⟨hC, hr⟩ ↦ ⟨⟨x, hC⟩, hr, rfl⟩,
      by rintro ⟨⟨y, hy⟩, hyK, rfl⟩; exact ⟨hy, hyK⟩⟩]
  exact (isClosed_Iic.preimage (continuousOn_iff_continuous_domRestrict.1 hf)).isCompact.image
    continuous_subtype_val

private lemma exists_tuple_mem_range_of_finset_card_le {I : Type*} {U : Set I}
    (hU_ne : U.Nonempty) (S : Finset ↥U) {m : ℕ} (hcard : S.card ≤ m) :
    ∃ u ∈ tupleDomain (m := m) U, ∀ s ∈ S, ∃ i : Fin m, u i = s.1 := by
  classical
  have ⟨u₀, hu₀⟩ := hU_ne
  let e := S.equivFin
  refine ⟨fun i ↦ if hi : (i : ℕ) < S.card then (e.symm ⟨i, hi⟩).1.1 else u₀,
    mem_tupleDomain_iff.2 fun i ↦ by
      split_ifs with hi
      · exact (e.symm ⟨i, hi⟩).1.2
      · exact hu₀,
    fun s hs ↦ ?_⟩
  let k : Fin S.card := e ⟨s, hs⟩
  refine ⟨⟨k, lt_of_lt_of_le k.isLt hcard⟩, ?_⟩
  have hk : ((⟨(k : ℕ), lt_of_lt_of_le k.isLt hcard⟩ : Fin m) : ℕ) < S.card := k.isLt
  simp only [hk, ↓reduceDIte]
  exact congrArg (fun x : ↥S ↦ x.1.1) (e.symm_apply_apply ⟨s, hs⟩)

/-- Helly feasibility transfer: if `C₀` is compact and convex in a finite-dimensional real normed
space `E`, `U` is nonempty, each constraint `x ↦ g₀ x u` (`u ∈ U`) is continuous and convex on
`C₀`, and `IsTupleSlaterFeasible (m := Module.finrank ℝ E + 1) C₀ U g₀` holds, then
`minimaxFeasibleSet C₀ U g₀` is nonempty. -/
theorem nonempty_minimaxFeasibleSet_of_isTupleSlaterFeasible {E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C₀ : Set E} {U : Set I} {g₀ : E → I → ℝ}
    (hC₀_comp : IsCompact C₀) (hC₀_conv : Convex ℝ C₀) (hU_ne : U.Nonempty)
    (hg_cont : ∀ u ∈ U, ContinuousOn (fun x ↦ g₀ x u) C₀)
    (hg_conv : ∀ u ∈ U, ConvexOn ℝ C₀ (fun x ↦ g₀ x u))
    (hslater : IsTupleSlaterFeasible (m := Module.finrank ℝ E + 1) C₀ U g₀) :
    (minimaxFeasibleSet C₀ U g₀).Nonempty := by
  let F : ↥U → Set E := fun u ↦ {x ∈ C₀ | g₀ x u.1 ≤ 0}
  have hF_inter : ∀ S : Finset ↥U, S.card ≤ Module.finrank ℝ E + 1 →
      (⋂ u ∈ S, F u).Nonempty := by
    intro S hcard
    rcases S.eq_empty_or_nonempty with rfl | _
    · exact ⟨0, by simp⟩
    · obtain ⟨u, hu_dom, hu_cov⟩ := exists_tuple_mem_range_of_finset_card_le hU_ne S hcard
      obtain ⟨x, hxC, hx_lt⟩ := hslater u (mem_tupleDomain_iff.1 hu_dom)
      exact ⟨x, mem_iInter₂.2 fun s hs ↦ let ⟨i, hi⟩ := hu_cov s hs; ⟨hxC, hi ▸ (hx_lt i).le⟩⟩
  obtain ⟨x₀, hx₀⟩ := Convex.helly_theorem_compact' (F := F)
    (fun u ↦ convex_sep_le_of_convexOn hC₀_conv (hg_conv u.1 u.2) 0)
    (fun u ↦ isCompact_sep_le_of_continuousOn hC₀_comp (hg_cont u.1 u.2) 0) hF_inter
  have ⟨u₀, hu₀⟩ := hU_ne
  exact ⟨x₀, (mem_iInter.1 hx₀ ⟨u₀, hu₀⟩).1, fun v hv ↦ (mem_iInter.1 hx₀ ⟨v, hv⟩).2⟩

/-- Helly exact lower approximation (Theorem A): for a convex minimax problem over a compact convex
subset `C₀` of a finite-dimensional real normed space `E` and nonempty compact `U`, every value
`r < minimaxValue C₀ U J g₀` is strictly exceeded by `tupleValue C₀ J g₀ u` for some
`(Module.finrank ℝ E + 1)`-tuple `u ∈ tupleDomain U`. -/
theorem exists_lt_tupleValue_of_lt_minimaxValue {E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace I]
    {C₀ : Set E} {U : Set I} {J g₀ : E → I → ℝ} {r : ℝ}
    (hC₀_comp : IsCompact C₀) (hC₀_conv : Convex ℝ C₀)
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hJ_cont : ContinuousOn (Function.uncurry J) (C₀ ×ˢ U))
    (hg_cont : ContinuousOn (Function.uncurry g₀) (C₀ ×ˢ U))
    (hJ_conv : ∀ u ∈ U, ConvexOn ℝ C₀ (fun x ↦ J x u))
    (hg_conv : ∀ u ∈ U, ConvexOn ℝ C₀ (fun x ↦ g₀ x u))
    (hfeas : (minimaxFeasibleSet C₀ U g₀).Nonempty)
    (hr : r < minimaxValue C₀ U J g₀) :
    ∃ u ∈ tupleDomain (m := Module.finrank ℝ E + 1) U, r < tupleValue C₀ J g₀ u := by
  by_contra hnot; push Not at hnot
  let m : ℕ := Module.finrank ℝ E + 1
  let K : ↥U → Set E := fun u ↦ {x ∈ C₀ | J x u.1 ≤ r} ∩ {x ∈ C₀ | g₀ x u.1 ≤ 0}
  have hK_inter : ∀ S : Finset ↥U, S.card ≤ m → (⋂ u ∈ S, K u).Nonempty := by
    intro S hcard
    rcases S.eq_empty_or_nonempty with rfl | _
    · exact ⟨0, by simp⟩
    · obtain ⟨u, hu_dom, hu_cov⟩ := exists_tuple_mem_range_of_finset_card_le hU_ne S hcard
      have hu_mem : ∀ i : Fin m, u i ∈ U := mem_tupleDomain_iff.1 hu_dom
      obtain ⟨x_feas, hx_feas⟩ := hfeas
      obtain ⟨x_u, hx_u, hmin⟩ := exists_isMinOn_tupleObj_of_isCompact hC₀_comp
        (fun i ↦ continuousOn_prod_fst_slice hJ_cont (hu_mem i))
        (fun i ↦ continuousOn_prod_fst_slice hg_cont (hu_mem i))
        ⟨x_feas, hx_feas.1, fun i ↦ hx_feas.2 (u i) (hu_mem i)⟩
      have hval_le : tupleObj J u x_u ≤ r := (tupleValue_eq_of_isMinOn hx_u hmin) ▸ hnot u hu_dom
      exact ⟨x_u, mem_iInter₂.2 fun s hs ↦ let ⟨i, hi⟩ := hu_cov s hs;
        ⟨⟨hx_u.1, hi ▸ (le_tupleObj i).trans hval_le⟩, ⟨hx_u.1, hi ▸ hx_u.2 i⟩⟩⟩
  obtain ⟨x₀, hx₀⟩ := Convex.helly_theorem_compact' (F := K)
    (fun u ↦ (convex_sep_le_of_convexOn hC₀_conv (hJ_conv u.1 u.2) r).inter
      (convex_sep_le_of_convexOn hC₀_conv (hg_conv u.1 u.2) 0))
    (fun u ↦ (isCompact_sep_le_of_continuousOn hC₀_comp
      (continuousOn_prod_fst_slice hJ_cont u.2) r).inter_right
      (isCompact_sep_le_of_continuousOn hC₀_comp
        (continuousOn_prod_fst_slice hg_cont u.2) 0).isClosed) hK_inter
  have ⟨u₀, hu₀⟩ := hU_ne
  have hx₀C : x₀ ∈ C₀ := (mem_iInter.1 hx₀ ⟨u₀, hu₀⟩).1.1
  have hbdd_x₀ : BddAbove ((J x₀) '' U) :=
    (hU_comp.image_of_continuousOn (continuousOn_prod_snd_slice hJ_cont hx₀C)).bddAbove
  have hobj_le : minimaxObj U J x₀ ≤ r :=
    (minimaxObj_le_iff hU_ne hbdd_x₀).2 fun v hv ↦ (mem_iInter.1 hx₀ ⟨v, hv⟩).1.2
  have hbdd_val : BddBelow ((minimaxObj U J) '' minimaxFeasibleSet C₀ U g₀) := by
    obtain ⟨m_J, _, hm_J⟩ :=
      (hC₀_comp.prod hU_comp).exists_isMinOn (Set.Nonempty.prod ⟨x₀, hx₀C⟩ hU_ne) hJ_cont
    refine ⟨Function.uncurry J m_J, fun _ ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ ?_⟩
    exact (le_minimaxObj (hU_comp.image_of_continuousOn
      (continuousOn_prod_snd_slice hJ_cont hx.1)).bddAbove hu₀).trans'
      (isMinOn_iff.1 hm_J (x, u₀) ⟨hx.1, hu₀⟩)
  exact not_lt_of_ge ((minimaxValue_le hbdd_val
    ⟨hx₀C, fun v hv ↦ (mem_iInter.1 hx₀ ⟨v, hv⟩).2.2⟩).trans hobj_le) hr

end HellyReduction

/-! ### 3. Uniform Slater Margin and Quantitative Lipschitz Stability -/

section QuantitativeStability

private lemma continuousOn_prod_tupleObj {E I : Type*} [TopologicalSpace E] [TopologicalSpace I]
    {m : ℕ} [NeZero m] {C₀ : Set E} {U : Set I} {g₀ : E → I → ℝ}
    (hg_cont : ContinuousOn (Function.uncurry g₀) (C₀ ×ˢ U)) :
    ContinuousOn (fun p : (Fin m → I) × E ↦ -tupleObj g₀ p.1 p.2)
      (tupleDomain (m := m) U ×ˢ C₀) := by
  have heq : (fun p : (Fin m → I) × E ↦ -tupleObj g₀ p.1 p.2) =
      fun p ↦ -(Finset.univ.sup' Finset.univ_nonempty fun i ↦ g₀ p.2 (p.1 i)) := by
    ext p; rw [tupleObj_eq_sup']
  rw [heq]
  refine (ContinuousOn.finset_sup'_apply (t := tupleDomain (m := m) U ×ˢ C₀) Finset.univ_nonempty
    fun i _ ↦ ?_).neg
  exact hg_cont.comp (continuous_snd.prodMk ((continuous_apply i).comp continuous_fst)).continuousOn
    fun p (hp : p ∈ tupleDomain (m := m) U ×ˢ C₀) ↦ ⟨hp.2, mem_tupleDomain_iff.1 hp.1 i⟩

private lemma sub_le_lip_mul_dist {I : Type*} [PseudoMetricSpace I] {m : ℕ} {U : Set I}
    {f : I → ℝ} {L : ℝ≥0} (hf : LipschitzOnWith L f U) {u v : Fin m → I}
    (hv : ∀ i, v i ∈ U) (hu : ∀ i, u i ∈ U) (i : Fin m) :
    f (v i) - f (u i) ≤ (L : ℝ) * dist v u := by
  have hd := hf.dist_le_mul (v i) (hv i) (u i) (hu i)
  rw [Real.dist_eq] at hd
  exact (le_abs_self _).trans (hd.trans (by gcongr; exact dist_le_pi_dist v u i))

/-- Uniform Slater margin on compact tuple domains: under compactness of `C₀` and nonempty `U`,
joint continuity of `g₀` on `C₀ ×ˢ U`, and `IsTupleSlaterFeasible (m := m) C₀ U g₀` (`m ≠ 0`),
there exists `δ > 0` such that every `u ∈ tupleDomain U` admits `x ∈ C₀` satisfying
`g₀ x (u i) ≤ -δ` for all `i : Fin m`. -/
theorem exists_uniform_slater_margin {E I : Type*} [PseudoMetricSpace E] [PseudoMetricSpace I]
    {m : ℕ} [NeZero m] {C₀ : Set E} {U : Set I} {g₀ : E → I → ℝ}
    (hC₀_comp : IsCompact C₀) (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hg_cont : ContinuousOn (Function.uncurry g₀) (C₀ ×ˢ U))
    (hslater : IsTupleSlaterFeasible (m := m) C₀ U g₀) :
    ∃ δ > 0, ∀ u ∈ tupleDomain (m := m) U, ∃ x ∈ C₀, ∀ i : Fin m, g₀ x (u i) ≤ -δ := by
  have ⟨u₀, hu₀⟩ := hU_ne
  have hC₀_ne : C₀.Nonempty := let ⟨x₀, hx₀, _⟩ := hslater (fun _ ↦ u₀) fun _ ↦ hu₀; ⟨x₀, hx₀⟩
  let P : SemiInfiniteProgram (Fin m → I) E :=
    { baseSet := tupleDomain (m := m) U, indexSet := C₀, obj := fun _ ↦ 0
      constraint := fun u x ↦ -tupleObj g₀ u x }
  have hdom_comp : IsCompact (tupleDomain (m := m) U) := isCompact_univ_pi fun _ ↦ hU_comp
  have hP_cont : ContinuousOn (Function.uncurry P.constraint) (P.baseSet ×ˢ P.indexSet) :=
    continuousOn_prod_tupleObj hg_cont
  have hphi_cont := P.continuousOn_maxViolationOn_of_isCompact hdom_comp hC₀_ne hC₀_comp hP_cont
  obtain ⟨u_min, hu_min, hmin⟩ := hdom_comp.exists_isMinOn
    ⟨fun _ ↦ u₀, mem_tupleDomain_iff.2 fun _ ↦ hu₀⟩ hphi_cont
  obtain ⟨x₀, hx₀C, hx₀_lt⟩ := hslater u_min (mem_tupleDomain_iff.1 hu_min)
  have hbdd_min : BddAbove (P.constraint u_min '' C₀) :=
    P.bddAbove_constraint_of_isCompact hC₀_comp (continuousOn_prod_snd_slice hP_cont hu_min)
  have hdelta_pos : 0 < P.maxViolationOn C₀ u_min := by
    refine lt_of_lt_of_le ?_ (P.le_maxViolationOn hbdd_min hx₀C)
    change 0 < -tupleObj g₀ u_min x₀
    linarith [tupleObj_lt_iff.2 hx₀_lt]
  refine ⟨P.maxViolationOn C₀ u_min, hdelta_pos, fun u hu ↦ ?_⟩
  obtain ⟨x_u, hw_u⟩ :=
    P.exists_isWorstCaseIndexOn hC₀_ne hC₀_comp (continuousOn_prod_snd_slice hP_cont hu)
  have hle : P.maxViolationOn C₀ u_min ≤ -tupleObj g₀ u x_u := by
    simpa only [P.maxViolationOn_eq_of_isWorstCaseIndexOn hw_u] using isMinOn_iff.1 hmin u hu
  exact ⟨x_u, (P.isWorstCaseIndexOn_iff.1 hw_u).1, fun i ↦ by
    linarith [le_tupleObj (J := g₀) (u := u) (x := x_u) i]⟩

/-- Quantitative global Lipschitz continuity of `tupleValue C₀ J g₀` on `tupleDomain U`:
if `C₀` is compact and convex, `U` is nonempty and compact, `J` and `g₀` are jointly continuous on
`C₀ ×ˢ U` and convex in `x ∈ C₀`, `IsTupleSlaterFeasible (m := m) C₀ U g₀` holds (`m ≠ 0`), and
`J x`, `g₀ x` are uniformly `L_J`- and `L_g`-Lipschitz in `u ∈ U` for all `x ∈ C₀`, then there
exists `K : ℝ≥0` such that `LipschitzOnWith K (tupleValue C₀ J g₀) (tupleDomain U)`. -/
theorem lipschitzOnWith_tupleValue {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [PseudoMetricSpace I] {m : ℕ} [NeZero m] {C₀ : Set E} {U : Set I} {J g₀ : E → I → ℝ}
    {L_J L_g : ℝ≥0} (hC₀_comp : IsCompact C₀) (hC₀_conv : Convex ℝ C₀)
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hJ_cont : ContinuousOn (Function.uncurry J) (C₀ ×ˢ U))
    (hg_cont : ContinuousOn (Function.uncurry g₀) (C₀ ×ˢ U))
    (hJ_conv : ∀ u ∈ U, ConvexOn ℝ C₀ (fun x ↦ J x u))
    (hg_conv : ∀ u ∈ U, ConvexOn ℝ C₀ (fun x ↦ g₀ x u))
    (hslater : IsTupleSlaterFeasible (m := m) C₀ U g₀)
    (hlip : ∀ x ∈ C₀, LipschitzOnWith L_J (J x) U ∧ LipschitzOnWith L_g (g₀ x) U) :
    ∃ K : ℝ≥0, LipschitzOnWith K (tupleValue C₀ J g₀) (tupleDomain (m := m) U) := by
  obtain ⟨δ, hδ, hmargin⟩ := exists_uniform_slater_margin hC₀_comp hU_ne hU_comp hg_cont hslater
  have ⟨u₀, hu₀⟩ := hU_ne
  have hC₀_ne : C₀.Nonempty := let ⟨x₀, hx₀, _⟩ := hslater (fun _ ↦ u₀) fun _ ↦ hu₀; ⟨x₀, hx₀⟩
  let P_J : SemiInfiniteProgram E I := ⟨C₀, U, fun _ ↦ 0, J⟩
  obtain ⟨m_J, M_J, hJ_bounds⟩ :=
    P_J.exists_bounds_on_isCompact_prod hC₀_ne hC₀_comp hU_ne hU_comp hJ_cont
  let D : ℝ := max (M_J - m_J) 0
  have hD_nonneg : 0 ≤ D := le_max_right _ _
  let K : ℝ≥0 := ⟨(L_J : ℝ) + D * (L_g : ℝ) / δ, by positivity⟩
  refine ⟨K, LipschitzOnWith.of_le_add_mul K fun v hv u hu ↦ ?_⟩
  have hu_mem : ∀ i : Fin m, u i ∈ U := mem_tupleDomain_iff.1 hu
  have hv_mem : ∀ i : Fin m, v i ∈ U := mem_tupleDomain_iff.1 hv
  have hu_feas : (tupleFeasibleSet C₀ g₀ u).Nonempty :=
    let ⟨x_s, hx_s, hx_lt⟩ := hslater u hu_mem; ⟨x_s, hx_s, fun i ↦ (hx_lt i).le⟩
  obtain ⟨x_star, hx_star_feas, hmin_u⟩ := exists_isMinOn_tupleObj_of_isCompact hC₀_comp
    (fun i ↦ continuousOn_prod_fst_slice hJ_cont (hu_mem i))
    (fun i ↦ continuousOn_prod_fst_slice hg_cont (hu_mem i)) hu_feas
  have hval_u := tupleValue_eq_of_isMinOn hx_star_feas hmin_u
  obtain ⟨x_hat, hx_hatC, hx_hat_g⟩ := hmargin v hv
  set r : ℝ := dist v u
  have hden_pos : 0 < δ + (L_g : ℝ) * r := by positivity
  let θ : ℝ := ((L_g : ℝ) * r) / (δ + (L_g : ℝ) * r)
  have hθ_nonneg : 0 ≤ θ := by positivity
  have h1θ_nonneg : 0 ≤ 1 - θ :=
    sub_nonneg.2 ((div_le_one hden_pos).2 (le_add_of_nonneg_left hδ.le))
  let x_θ : E := (1 - θ) • x_star + θ • x_hat
  have hx_θ_feas : x_θ ∈ tupleFeasibleSet C₀ g₀ v := by
    refine ⟨hC₀_conv hx_star_feas.1 hx_hatC h1θ_nonneg hθ_nonneg (by ring), fun i ↦ ?_⟩
    have hconv_g :=
      (hg_conv (v i) (hv_mem i)).2 hx_star_feas.1 hx_hatC h1θ_nonneg hθ_nonneg (by ring)
    have hlip_g := sub_le_lip_mul_dist (hlip x_star hx_star_feas.1).2 hv_mem hu_mem i
    have hblend_eq : (1 - θ) * ((L_g : ℝ) * r) + θ * (-δ) = 0 := by
      dsimp [θ]; field_simp [hden_pos.ne']; ring
    calc
      g₀ x_θ (v i) ≤ (1 - θ) * g₀ x_star (v i) + θ * g₀ x_hat (v i) := by
        simpa only [smul_eq_mul] using hconv_g
      _ ≤ (1 - θ) * ((L_g : ℝ) * r) + θ * (-δ) := add_le_add
        (mul_le_mul_of_nonneg_left (by linarith [hx_star_feas.2 i]) h1θ_nonneg)
        (mul_le_mul_of_nonneg_left (hx_hat_g i) hθ_nonneg)
      _ = 0 := hblend_eq
  have hbdd_v : BddBelow (tupleObj J v '' tupleFeasibleSet C₀ g₀ v) :=
    bddBelow_tupleObj_of_isCompact hC₀_comp fun i ↦ continuousOn_prod_fst_slice hJ_cont (hv_mem i)
  have hobj_v_le : tupleObj J v x_θ ≤ tupleObj J u x_star + (L_J : ℝ) * r + θ * D := by
    refine tupleObj_le_iff.2 fun i ↦ ?_
    have hconv_J :=
      (hJ_conv (v i) (hv_mem i)).2 hx_star_feas.1 hx_hatC h1θ_nonneg hθ_nonneg (by ring)
    have hlip_J := sub_le_lip_mul_dist (hlip x_star hx_star_feas.1).1 hv_mem hu_mem i
    have hJ_star_le : J x_star (v i) ≤ tupleObj J u x_star + (L_J : ℝ) * r := by
      linarith [le_tupleObj (J := J) (u := u) (x := x_star) i]
    have hdiff_le_D : J x_hat (v i) - J x_star (v i) ≤ D := (sub_le_sub
      (hJ_bounds x_hat hx_hatC (v i) (hv_mem i)).2
      (hJ_bounds x_star hx_star_feas.1 (v i) (hv_mem i)).1).trans (le_max_left _ _)
    calc
      J x_θ (v i) ≤ (1 - θ) * J x_star (v i) + θ * J x_hat (v i) := by
        simpa only [smul_eq_mul] using hconv_J
      _ = J x_star (v i) + θ * (J x_hat (v i) - J x_star (v i)) := by ring
      _ ≤ (tupleObj J u x_star + (L_J : ℝ) * r) + θ * D :=
        add_le_add hJ_star_le (mul_le_mul_of_nonneg_left hdiff_le_D hθ_nonneg)
  have hθD_le : θ * D ≤ (D * (L_g : ℝ) / δ) * r :=
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hδ
      (le_add_of_nonneg_right (by positivity))) hD_nonneg).trans_eq (by ring)
  exact ((tupleValue_le_tupleObj hbdd_v hx_θ_feas).trans hobj_v_le).trans
    (by rw [hval_u]; exact show tupleObj J u x_star + (L_J : ℝ) * r + θ * D ≤
      tupleObj J u x_star + ((L_J : ℝ) + D * (L_g : ℝ) / δ) * r by linarith)

/-- Continuity of `tupleValue C₀ J g₀` on `tupleDomain U`, deduced from global Lipschitz
continuity on `tupleDomain U`. -/
theorem continuousOn_tupleValue {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [PseudoMetricSpace I] {m : ℕ} [NeZero m] {C₀ : Set E} {U : Set I} {J g₀ : E → I → ℝ}
    {L_J L_g : ℝ≥0} (hC₀_comp : IsCompact C₀) (hC₀_conv : Convex ℝ C₀)
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hJ_cont : ContinuousOn (Function.uncurry J) (C₀ ×ˢ U))
    (hg_cont : ContinuousOn (Function.uncurry g₀) (C₀ ×ˢ U))
    (hJ_conv : ∀ u ∈ U, ConvexOn ℝ C₀ (fun x ↦ J x u))
    (hg_conv : ∀ u ∈ U, ConvexOn ℝ C₀ (fun x ↦ g₀ x u))
    (hslater : IsTupleSlaterFeasible (m := m) C₀ U g₀)
    (hlip : ∀ x ∈ C₀, LipschitzOnWith L_J (J x) U ∧ LipschitzOnWith L_g (g₀ x) U) :
    ContinuousOn (tupleValue C₀ J g₀) (tupleDomain (m := m) U) :=
  (lipschitzOnWith_tupleValue hC₀_comp hC₀_conv hU_ne hU_comp hJ_cont hg_cont hJ_conv hg_conv
    hslater hlip).choose_spec.continuousOn

/-- Weierstrass attainment of a maximizing `m`-tuple `uStar ∈ tupleDomain U` for `tupleValue`. -/
theorem exists_isMaxOn_tupleValue {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [PseudoMetricSpace I] {m : ℕ} [NeZero m] {C₀ : Set E} {U : Set I} {J g₀ : E → I → ℝ}
    {L_J L_g : ℝ≥0} (hC₀_comp : IsCompact C₀) (hC₀_conv : Convex ℝ C₀)
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hJ_cont : ContinuousOn (Function.uncurry J) (C₀ ×ˢ U))
    (hg_cont : ContinuousOn (Function.uncurry g₀) (C₀ ×ˢ U))
    (hJ_conv : ∀ u ∈ U, ConvexOn ℝ C₀ (fun x ↦ J x u))
    (hg_conv : ∀ u ∈ U, ConvexOn ℝ C₀ (fun x ↦ g₀ x u))
    (hslater : IsTupleSlaterFeasible (m := m) C₀ U g₀)
    (hlip : ∀ x ∈ C₀, LipschitzOnWith L_J (J x) U ∧ LipschitzOnWith L_g (g₀ x) U) :
    ∃ uStar ∈ tupleDomain (m := m) U,
      IsMaxOn (tupleValue C₀ J g₀) (tupleDomain (m := m) U) uStar := by
  have ⟨u₀, hu₀⟩ := hU_ne
  exact (isCompact_univ_pi fun _ ↦ hU_comp).exists_isMaxOn
    ⟨fun _ ↦ u₀, mem_tupleDomain_iff.2 fun _ ↦ hu₀⟩
    (continuousOn_tupleValue hC₀_comp hC₀_conv hU_ne hU_comp hJ_cont hg_cont hJ_conv hg_conv
      hslater hlip)

end QuantitativeStability

/-! ### 4. Exact Finite Reduction Equality -/

section ExactReduction

/-- Exact finite-dimensional Helly reduction (Theorem C): under compactness and convexity of `C₀` in
a finite-dimensional real normed space `E`, compactness and nonemptiness of `U`, joint continuity
and `x`-convexity of `J` and `g₀`, `(dim E + 1)`-tuple Slater feasibility, and uniform
`u`-Lipschitz regularity of `J x` and `g₀ x` on `U`, there exist `K : ℝ≥0`, a maximizing
`(dim E + 1)`-tuple `uStar ∈ tupleDomain U`, and an optimal epigraph pair `(xStar, sStar)` for
`SemiInfiniteProgram.ofMinimax C₀ U J g₀` such that `tupleValue C₀ J g₀` is `K`-Lipschitz on
`tupleDomain U` and `sStar = minimaxValue C₀ U J g₀ = tupleValue C₀ J g₀ uStar`. -/
theorem exists_exactReduction_of_isMinimax {E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [PseudoMetricSpace I]
    {C₀ : Set E} {U : Set I} {J g₀ : E → I → ℝ} {L_J L_g : ℝ≥0}
    (hC₀_comp : IsCompact C₀) (hC₀_conv : Convex ℝ C₀)
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hJ_cont : ContinuousOn (Function.uncurry J) (C₀ ×ˢ U))
    (hg_cont : ContinuousOn (Function.uncurry g₀) (C₀ ×ˢ U))
    (hJ_conv : ∀ u ∈ U, ConvexOn ℝ C₀ (fun x ↦ J x u))
    (hg_conv : ∀ u ∈ U, ConvexOn ℝ C₀ (fun x ↦ g₀ x u))
    (hslater : IsTupleSlaterFeasible (m := Module.finrank ℝ E + 1) C₀ U g₀)
    (hlip : ∀ x ∈ C₀, LipschitzOnWith L_J (J x) U ∧ LipschitzOnWith L_g (g₀ x) U) :
    ∃ (K : ℝ≥0) (uStar : Fin (Module.finrank ℝ E + 1) → I) (xStar : E) (sStar : ℝ),
      uStar ∈ tupleDomain (m := Module.finrank ℝ E + 1) U ∧
      LipschitzOnWith K (tupleValue C₀ J g₀) (tupleDomain (m := Module.finrank ℝ E + 1) U) ∧
      IsMaxOn (tupleValue C₀ J g₀) (tupleDomain (m := Module.finrank ℝ E + 1) U) uStar ∧
      (SemiInfiniteProgram.ofMinimax C₀ U J g₀).IsOptimal (xStar, sStar) ∧
      sStar = minimaxValue C₀ U J g₀ ∧
      minimaxValue C₀ U J g₀ = tupleValue C₀ J g₀ uStar := by
  have hg_slice : ∀ u ∈ U, ContinuousOn (fun x ↦ g₀ x u) C₀ := fun _ hu ↦
    continuousOn_prod_fst_slice hg_cont hu
  have hfeas : (minimaxFeasibleSet C₀ U g₀).Nonempty :=
    nonempty_minimaxFeasibleSet_of_isTupleSlaterFeasible hC₀_comp hC₀_conv hU_ne hg_slice hg_conv
      hslater
  obtain ⟨K, hK_lip⟩ := lipschitzOnWith_tupleValue hC₀_comp hC₀_conv hU_ne hU_comp hJ_cont hg_cont
    hJ_conv hg_conv hslater hlip
  obtain ⟨uStar, huStar_mem, huStar_max⟩ := exists_isMaxOn_tupleValue hC₀_comp hC₀_conv hU_ne
    hU_comp hJ_cont hg_cont hJ_conv hg_conv hslater hlip
  have hval_eq : minimaxValue C₀ U J g₀ = tupleValue C₀ J g₀ uStar := by
    refine le_antisymm ?_ (tupleValue_le_minimaxValue hC₀_comp hU_comp hJ_cont hfeas huStar_mem)
    by_contra hlt; push Not at hlt
    obtain ⟨u, hu_mem, hu_lt⟩ := exists_lt_tupleValue_of_lt_minimaxValue hC₀_comp hC₀_conv hU_ne
      hU_comp hJ_cont hg_cont hJ_conv hg_conv hfeas hlt
    exact not_lt_of_ge (isMaxOn_iff.1 huStar_max u hu_mem) hu_lt
  have hfeas_comp : IsCompact (minimaxFeasibleSet C₀ U g₀) := by
    let P_g : SemiInfiniteProgram E I := ⟨C₀, U, fun _ ↦ 0, g₀⟩
    rw [show minimaxFeasibleSet C₀ U g₀ = P_g.feasibleSet by
      ext x; simp [P_g, mem_minimaxFeasibleSet_iff, SemiInfiniteProgram.mem_feasibleSet_iff]]
    exact P_g.isCompact_feasibleSet hC₀_comp hg_slice
  have hobj_cont : ContinuousOn (minimaxObj U J) C₀ := by
    let P_J : SemiInfiniteProgram E I := ⟨C₀, U, fun _ ↦ 0, J⟩
    rw [show minimaxObj U J = P_J.maxViolationOn U by
      ext x; rw [minimaxObj_def, P_J.maxViolationOn_def]]
    exact P_J.continuousOn_maxViolationOn_of_isCompact hC₀_comp hU_ne hU_comp hJ_cont
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ :=
    hfeas_comp.exists_isMinOn hfeas (hobj_cont.mono (fun _ hx ↦ hx.1))
  have hsStar_eq : minimaxObj U J xStar = minimaxValue C₀ U J g₀ := by
    rw [minimaxValue_def]
    exact (csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨_, mem_image_of_mem _ hxStar_mem⟩
      (forall_mem_image.2 (isMinOn_iff.1 hxStar_min))
      fun c hc ↦ ⟨_, mem_image_of_mem _ hxStar_mem, hc⟩).symm
  have hopt :
      (SemiInfiniteProgram.ofMinimax C₀ U J g₀).IsOptimal (xStar, minimaxObj U J xStar) := by
    rw [SemiInfiniteProgram.isOptimal_ofMinimax_iff hU_ne]
    · refine ⟨hxStar_mem.1, hxStar_mem.2, rfl, ?_⟩
      simpa only [← minimaxObj_def, ← minimaxFeasibleSet_def] using hxStar_min
    · exact fun _ hyC _ ↦ (hU_comp.image_of_continuousOn
        (continuousOn_prod_snd_slice hJ_cont hyC)).bddAbove
  exact ⟨K, uStar, xStar, minimaxObj U J xStar, huStar_mem, hK_lip, huStar_max, hopt,
    hsStar_eq, hval_eq⟩

end ExactReduction

/-! ### 5. Non-Vacuity and Helly-Dimension Sharpness Witnesses on `ℝ` -/

section Witnesses

/-- Epigraph semi-infinite program on `ℝ × ℝ` for the positive Helly-reduction witness with
`C₀ = [-1, 1]`, `U = [0, 1]`, `J x u = (x - (2 * u - 1)) ^ 2`, and
`g₀ x u = (2 * u - 1) * x - 1 / 2`. -/
noncomputable def hellyWitnessPosProgram : SemiInfiniteProgram (ℝ × ℝ) ℝ :=
  SemiInfiniteProgram.ofMinimax (Set.Icc (-1 : ℝ) 1) (Set.Icc (0 : ℝ) 1)
    (fun x u ↦ (x - (2 * u - 1)) ^ 2) (fun x u ↦ (2 * u - 1) * x - 1 / 2)

/-- Epigraph semi-infinite program on `ℝ × ℝ` for the Helly-dimension sharpness witness with
`C₀ = [-1, 1]`, `U = [0, 1]`, `J x u = (x - (2 * u - 1)) ^ 2`, and `g₀ x _ = -1`. -/
noncomputable def hellyWitnessSharpProgram : SemiInfiniteProgram (ℝ × ℝ) ℝ :=
  SemiInfiniteProgram.ofMinimax (Set.Icc (-1 : ℝ) 1) (Set.Icc (0 : ℝ) 1)
    (fun x u ↦ (x - (2 * u - 1)) ^ 2) (fun _ _ ↦ (-1 : ℝ))

private lemma bddAbove_quad_Icc (x : ℝ) :
    BddAbove ((fun u : ℝ ↦ (x - (2 * u - 1)) ^ 2) '' Set.Icc (0 : ℝ) 1) := by
  refine ⟨(|x| + 1) ^ 2, fun _ ⟨u, ⟨hu0, hu1⟩, hu_eq⟩ ↦ hu_eq ▸ ?_⟩
  have habs : |x - (2 * u - 1)| ≤ |x| + 1 :=
    (abs_sub x (2 * u - 1)).trans (add_le_add_right (abs_le.2 ⟨by linarith, by linarith⟩) _)
  nlinarith [sq_abs (x - (2 * u - 1)), abs_nonneg (x - (2 * u - 1)), abs_nonneg x]

private lemma minimaxObj_quad_Icc_zero :
    minimaxObj (Set.Icc (0 : ℝ) 1) (fun x u : ℝ ↦ (x - (2 * u - 1)) ^ 2) 0 = 1 := by
  rw [minimaxObj_def]
  exact csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨1, 0, ⟨le_rfl, zero_le_one⟩, by ring⟩
    (by rintro _ ⟨u, ⟨hu0, hu1⟩, rfl⟩; nlinarith)
    fun _ hc ↦ ⟨1, ⟨0, ⟨le_rfl, zero_le_one⟩, by ring⟩, hc⟩

private lemma le_minimaxObj_quad_Icc {x : ℝ} :
    1 ≤ minimaxObj (Set.Icc (0 : ℝ) 1) (fun y u : ℝ ↦ (y - (2 * u - 1)) ^ 2) x := by
  let J : ℝ → ℝ → ℝ := fun y u ↦ (y - (2 * u - 1)) ^ 2
  rcases le_total 0 x with hx0 | hx0
  · exact (show (1 : ℝ) ≤ J x 0 by dsimp [J]; nlinarith).trans
      (le_minimaxObj (J := J) (bddAbove_quad_Icc x) ⟨le_rfl, zero_le_one⟩)
  · exact (show (1 : ℝ) ≤ J x 1 by dsimp [J]; nlinarith).trans
      (le_minimaxObj (J := J) (bddAbove_quad_Icc x) ⟨zero_le_one, le_rfl⟩)

private lemma minimaxValue_quad_Icc_eq_one {g₀ : ℝ → ℝ → ℝ}
    (hg0 : ∀ u ∈ Set.Icc (0 : ℝ) 1, g₀ 0 u ≤ 0) :
    minimaxValue (Set.Icc (-1 : ℝ) 1) (Set.Icc (0 : ℝ) 1)
      (fun x u : ℝ ↦ (x - (2 * u - 1)) ^ 2) g₀ = 1 := by
  have h0_feas : (0 : ℝ) ∈ minimaxFeasibleSet (Set.Icc (-1 : ℝ) 1) (Set.Icc (0 : ℝ) 1) g₀ :=
    ⟨⟨by norm_num, by norm_num⟩, hg0⟩
  refine le_antisymm
    ((minimaxValue_le ⟨1, forall_mem_image.2 fun _ _ ↦ le_minimaxObj_quad_Icc⟩ h0_feas).trans
      minimaxObj_quad_Icc_zero.le) ?_
  rw [minimaxValue_def]
  exact le_csInf ⟨_, mem_image_of_mem _ h0_feas⟩
    (forall_mem_image.2 fun _ _ ↦ le_minimaxObj_quad_Icc)

private lemma isOptimal_ofMinimax_quad_Icc {g₀ : ℝ → ℝ → ℝ}
    (hg0 : ∀ u ∈ Set.Icc (0 : ℝ) 1, g₀ 0 u ≤ 0) :
    (SemiInfiniteProgram.ofMinimax (Set.Icc (-1 : ℝ) 1) (Set.Icc (0 : ℝ) 1)
      (fun x u : ℝ ↦ (x - (2 * u - 1)) ^ 2) g₀).IsOptimal (0, 1) := by
  rw [SemiInfiniteProgram.isOptimal_ofMinimax_iff (U := Set.Icc (0 : ℝ) 1) ⟨0, le_rfl, zero_le_one⟩]
  · refine ⟨⟨by norm_num, by norm_num⟩, hg0, minimaxObj_quad_Icc_zero.symm,
      isMinOn_iff.2 fun y _ ↦ ?_⟩
    change minimaxObj (Set.Icc (0 : ℝ) 1) (fun x u : ℝ ↦ (x - (2 * u - 1)) ^ 2) 0 ≤
      minimaxObj (Set.Icc (0 : ℝ) 1) (fun x u : ℝ ↦ (x - (2 * u - 1)) ^ 2) y
    rw [minimaxObj_quad_Icc_zero]
    exact le_minimaxObj_quad_Icc
  · exact fun y _ _ ↦ bddAbove_quad_Icc y

/-- Concrete positive witness on `ℝ` (`E = ℝ`, `finrank ℝ ℝ = 1`, `m = 2`) verifying every
hypothesis of `exists_exactReduction_of_isMinimax`: `C₀ = [-1, 1]`, `U = [0, 1]`,
`J x u = (x - (2 * u - 1)) ^ 2`, `g₀ x u = (2 * u - 1) * x - 1 / 2`, `L_J = 8`, `L_g = 2`,
and `IsTupleSlaterFeasible (m := 2) C₀ U g₀`. -/
theorem hellyWitnessPos :
    IsCompact (Set.Icc (-1 : ℝ) 1) ∧ Convex ℝ (Set.Icc (-1 : ℝ) 1) ∧
      (Set.Icc (0 : ℝ) 1).Nonempty ∧ IsCompact (Set.Icc (0 : ℝ) 1) ∧
      ContinuousOn (Function.uncurry fun x u : ℝ ↦ (x - (2 * u - 1)) ^ 2)
        (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∧
      ContinuousOn (Function.uncurry fun x u : ℝ ↦ (2 * u - 1) * x - 1 / 2)
        (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1,
        ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ (x - (2 * u - 1)) ^ 2)) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1,
        ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ (2 * u - 1) * x - 1 / 2)) ∧
      IsTupleSlaterFeasible (m := Module.finrank ℝ ℝ + 1) (Set.Icc (-1 : ℝ) 1)
        (Set.Icc (0 : ℝ) 1) (fun x u : ℝ ↦ (2 * u - 1) * x - 1 / 2) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1,
        LipschitzOnWith (8 : ℝ≥0) (fun u : ℝ ↦ (x - (2 * u - 1)) ^ 2) (Set.Icc (0 : ℝ) 1) ∧
        LipschitzOnWith (2 : ℝ≥0) (fun u : ℝ ↦ (2 * u - 1) * x - 1 / 2) (Set.Icc (0 : ℝ) 1)) := by
  refine ⟨isCompact_Icc, convex_Icc (-1) 1, ⟨0, le_rfl, zero_le_one⟩, isCompact_Icc,
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1 - (2 * p.2 - 1)) ^ 2).continuousOn,
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (2 * p.2 - 1) * p.1 - 1 / 2).continuousOn,
    ?_, ?_, fun _ _ ↦ ⟨0, ⟨by norm_num, by norm_num⟩, fun _ ↦ by norm_num⟩, fun x hx ↦ ?_⟩
  · intro u _; refine ⟨convex_Icc (-1 : ℝ) 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]; have hb' : b = 1 - a := by linarith
    subst hb'; nlinarith [mul_nonneg ha hb, sq_nonneg (x - y)]
  · intro u _; refine ⟨convex_Icc (-1 : ℝ) 1, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [smul_eq_mul]
    nlinarith [show (2 * u - 1) * (a * x + b * y) - 1 / 2 =
      a * ((2 * u - 1) * x - 1 / 2) + b * ((2 * u - 1) * y - 1 / 2) - (1 - (a + b)) * (1 / 2)
      by ring, hab]
  · rw [mem_Icc] at hx
    refine ⟨LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_,
      LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_⟩
    · simp only [Real.dist_eq, NNReal.coe_ofNat]; rw [mem_Icc] at hu hv
      have hlin : |2 * x - 2 * u - 2 * v + 2| ≤ 4 := abs_le.2 ⟨by linarith, by linarith⟩
      rw [show (x - (2 * u - 1)) ^ 2 - (x - (2 * v - 1)) ^ 2 =
        (-2 * (2 * x - 2 * u - 2 * v + 2)) * (u - v) by ring, abs_mul, abs_mul,
        show |(-2 : ℝ)| = 2 by norm_num]
      nlinarith [abs_nonneg (u - v)]
    · simp only [Real.dist_eq, NNReal.coe_ofNat]
      have hx_abs : |x| ≤ 1 := abs_le.2 hx
      rw [show (2 * u - 1) * x - 1 / 2 - ((2 * v - 1) * x - 1 / 2) = 2 * x * (u - v) by ring,
        abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      nlinarith [abs_nonneg (u - v)]

/-- Exact minimax, epigraph optimality, and `2`-tuple value computation for
`hellyWitnessPosProgram`: `![0, 1] ∈ tupleDomain [0, 1]`, `hellyWitnessPosProgram.IsOptimal (0, 1)`,
and `minimaxValue = 1 = tupleValue C₀ J g₀ ![0, 1]` with `Module.finrank ℝ ℝ + 1 = 2`. -/
theorem hellyWitnessPos_exact :
    Module.finrank ℝ ℝ + 1 = 2 ∧
      (![(0 : ℝ), 1] ∈ tupleDomain (m := 2) (Set.Icc (0 : ℝ) 1)) ∧
      hellyWitnessPosProgram.IsOptimal (0, 1) ∧
      minimaxValue (Set.Icc (-1 : ℝ) 1) (Set.Icc (0 : ℝ) 1)
        (fun x u : ℝ ↦ (x - (2 * u - 1)) ^ 2) (fun x u : ℝ ↦ (2 * u - 1) * x - 1 / 2) = 1 ∧
      tupleValue (Set.Icc (-1 : ℝ) 1) (fun x u : ℝ ↦ (x - (2 * u - 1)) ^ 2)
        (fun x u : ℝ ↦ (2 * u - 1) * x - 1 / 2) ![(0 : ℝ), 1] = 1 := by
  let J : ℝ → ℝ → ℝ := fun x u ↦ (x - (2 * u - 1)) ^ 2
  let u : Fin 2 → ℝ := ![(0 : ℝ), 1]
  have h0_tfeas : (0 : ℝ) ∈ tupleFeasibleSet (Set.Icc (-1 : ℝ) 1)
      (fun x u : ℝ ↦ (2 * u - 1) * x - 1 / 2) u :=
    ⟨⟨by norm_num, by norm_num⟩, fun _ ↦ by norm_num⟩
  have h0_val : tupleObj J u 0 = 1 := le_antisymm
    (tupleObj_le_iff.2 fun i ↦ by fin_cases i <;> norm_num [J, u])
    ((le_tupleObj (J := J) (u := u) (x := 0) 0).trans' (by norm_num [J, u]))
  have hmin_t : IsMinOn (tupleObj J u) (tupleFeasibleSet (Set.Icc (-1 : ℝ) 1)
      (fun x u : ℝ ↦ (2 * u - 1) * x - 1 / 2) u) 0 := by
    refine isMinOn_iff.2 fun y _ ↦ h0_val ▸ ?_
    rcases le_total 0 y with hy0 | hy0
    · exact (show (1 : ℝ) ≤ J y (u 0) by dsimp [J, u]; nlinarith).trans (le_tupleObj 0)
    · exact (show (1 : ℝ) ≤ J y (u 1) by dsimp [J, u]; nlinarith).trans (le_tupleObj 1)
  exact ⟨by rw [Module.finrank_self ℝ], mem_tupleDomain_iff.2 fun i ↦ by fin_cases i <;> simp,
    isOptimal_ofMinimax_quad_Icc fun _ _ ↦ by norm_num,
    minimaxValue_quad_Icc_eq_one fun _ _ ↦ by norm_num,
    by rw [tupleValue_eq_of_isMinOn h0_tfeas hmin_t, h0_val]⟩

/-- Helly-dimension sharpness theorem (`m = 1 < 2 = finrank ℝ ℝ + 1` on `ℝ`): for `C₀ = [-1, 1]`,
`U = [0, 1]`, `J x u = (x - (2 * u - 1)) ^ 2`, and `g₀ x _ = -1`, `(0, 1)` is optimal for
`hellyWitnessSharpProgram`, `minimaxValue C₀ U J g₀ = 1`, yet every `1`-tuple
`u ∈ tupleDomain (m := 1) U` yields `tupleValue C₀ J g₀ u = 0 < 1`. -/
theorem hellyWitnessSharp_gap :
    hellyWitnessSharpProgram.IsOptimal (0, 1) ∧
      minimaxValue (Set.Icc (-1 : ℝ) 1) (Set.Icc (0 : ℝ) 1)
        (fun x u : ℝ ↦ (x - (2 * u - 1)) ^ 2) (fun _ _ ↦ (-1 : ℝ)) = 1 ∧
      ∀ u ∈ tupleDomain (m := 1) (Set.Icc (0 : ℝ) 1),
        tupleValue (Set.Icc (-1 : ℝ) 1) (fun x u : ℝ ↦ (x - (2 * u - 1)) ^ 2)
          (fun _ _ ↦ (-1 : ℝ)) u = 0 ∧
        tupleValue (Set.Icc (-1 : ℝ) 1) (fun x u : ℝ ↦ (x - (2 * u - 1)) ^ 2)
          (fun _ _ ↦ (-1 : ℝ)) u <
          minimaxValue (Set.Icc (-1 : ℝ) 1) (Set.Icc (0 : ℝ) 1)
            (fun x u : ℝ ↦ (x - (2 * u - 1)) ^ 2) (fun _ _ ↦ (-1 : ℝ)) := by
  let J : ℝ → ℝ → ℝ := fun x u ↦ (x - (2 * u - 1)) ^ 2
  have hmin_eq : minimaxValue (Set.Icc (-1 : ℝ) 1) (Set.Icc (0 : ℝ) 1) J (fun _ _ ↦ (-1 : ℝ)) = 1 :=
    minimaxValue_quad_Icc_eq_one fun _ _ ↦ by norm_num
  refine ⟨isOptimal_ofMinimax_quad_Icc fun _ _ ↦ by norm_num, hmin_eq, fun u hu ↦ ?_⟩
  have hu0 : u 0 ∈ Set.Icc (0 : ℝ) 1 := mem_tupleDomain_iff.1 hu 0
  let x₀ : ℝ := 2 * u 0 - 1
  have hobj_x₀ : tupleObj J u x₀ = 0 := le_antisymm
    (tupleObj_le_iff.2 fun i ↦ by fin_cases i; dsimp [J, x₀]; ring_nf; exact le_rfl)
    ((le_tupleObj (J := J) (u := u) (x := x₀) 0).trans' (sq_nonneg _))
  have hmin_x₀ : IsMinOn (tupleObj J u)
      (tupleFeasibleSet (Set.Icc (-1 : ℝ) 1) (fun _ _ ↦ (-1 : ℝ)) u) x₀ :=
    isMinOn_iff.2 fun y _ ↦ hobj_x₀ ▸
      (le_tupleObj (J := J) (u := u) (x := y) 0).trans' (sq_nonneg _)
  have hval0 : tupleValue (Set.Icc (-1 : ℝ) 1) J (fun _ _ ↦ (-1 : ℝ)) u = 0 := by
    rw [tupleValue_eq_of_isMinOn ?_ hmin_x₀, hobj_x₀]
    exact ⟨⟨by linarith [hu0.1], by linarith [hu0.2]⟩, fun _ ↦ by norm_num⟩
  exact ⟨hval0, by rw [hval0, hmin_eq]; norm_num⟩

end Witnesses

end PaperLib.Optimization
