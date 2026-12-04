module

public import PaperLib.Optimization.Nonconvex.OneDimUnimodal.Search
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cyclic Finite-Grid Coordinate Maximization

Reusable theory of cyclic coordinate maximization over finite Cartesian grids `∏ p : Fin P, G p`
with nonempty coordinate grids `G : Fin P → Finset α`:

- **Single-Coordinate Maximization & Cyclic Sweeps**: coordinatewise grid argmax
  `PaperLib.Optimization.coordMaxVal`, single-coordinate update
  `PaperLib.Optimization.coordMaxStep`, and full cyclic sweep `PaperLib.Optimization.coordMaxSweep`
  over `p = 0, …, P - 1`, proving grid capture from arbitrary (possibly off-grid) initializations
  (`PaperLib.Optimization.coordMaxSweep_mem_grid`) and single-sweep objective monotonicity on the
  grid (`PaperLib.Optimization.f_le_f_coordMaxSweep`).
- **Iterates, Box Invariance & Running-Best Record Tracking**: cyclic iterates
  `PaperLib.Optimization.coordMaxIter`, positivity-time grid membership and coordinate-box
  preservation (`PaperLib.Optimization.coordMaxIter_mem_grid_of_pos`,
  `PaperLib.Optimization.coordMaxIter_mem_box`), monotonicity from `t ≥ 1`
  (`PaperLib.Optimization.f_coordMaxIter_le_succ`, `PaperLib.Optimization.f_coordMaxIter_mono`),
  and running-best value/iterate tracking from `τ = 0` (`PaperLib.Optimization.coordBestVal`,
  `PaperLib.Optimization.coordBestArg`, `PaperLib.Optimization.coordBestVal_mono`,
  `PaperLib.Optimization.f_coordBestArg_eq_coordBestVal`,
  `PaperLib.Optimization.coordBestArg_mem_box`).
- **Finite-Grid Stabilization & Relative-Tolerance Stopping**: pigeonhole stabilization in at most
  `#(Finset.image f (Fintype.piFinset G))` sweeps
  (`PaperLib.Optimization.exists_coordMaxIter_eq_of_le`,
  `PaperLib.Optimization.exists_coordMaxIter_eq_of_le_prod`) and finite-time `ε`-relative
  tolerance termination (`PaperLib.Optimization.exists_coordMaxIter_rel_tol`).
- **Uniform Interval Grid Specialization**: `PaperLib.Optimization.uniformIntervalGrid` built on
  `PaperLib.Optimization.uniformGridNode`, with nonemptiness, interval containment, cardinality
  bounds and exactness, and explicit spacing formulas.
- **Coordinatewise Optimality, Separability & Private Sharpness Witnesses**: coordinatewise
  optimality predicates (`PaperLib.Optimization.IsCoordMax`,
  `PaperLib.Optimization.IsStrictCoordMax`), one-sweep global optimality for separable objectives
  (`PaperLib.Optimization.le_coordMaxSweep_of_separable`), plus private 2D sharpness witnesses for
  off-grid first-sweep decrease and suboptimal strict coordinatewise traps.

## Main declarations

- `PaperLib.Optimization.coordMaxVal`, `PaperLib.Optimization.coordMaxVal_mem`,
  `PaperLib.Optimization.le_f_update_coordMaxVal`, `PaperLib.Optimization.coordMaxStep`,
  `PaperLib.Optimization.coordMaxStep_def`, `PaperLib.Optimization.f_update_le_f_coordMaxStep`,
  `PaperLib.Optimization.f_le_f_coordMaxStep`, `PaperLib.Optimization.coordMaxSweep`,
  `PaperLib.Optimization.coordMaxSweep_mem_grid`, `PaperLib.Optimization.f_le_f_coordMaxSweep`.
- `PaperLib.Optimization.coordMaxIter`, `PaperLib.Optimization.coordMaxIter_mem_grid_of_pos`,
  `PaperLib.Optimization.coordMaxIter_mem_box`, `PaperLib.Optimization.f_coordMaxIter_le_succ`,
  `PaperLib.Optimization.f_coordMaxIter_mono`,
  `PaperLib.Optimization.f_coordMaxIter_mono_of_mem_grid`.
- `PaperLib.Optimization.coordBestVal`, `PaperLib.Optimization.le_coordBestVal`,
  `PaperLib.Optimization.coordBestVal_mono`, `PaperLib.Optimization.coordBestArg`,
  `PaperLib.Optimization.coordBestArg_def`,
  `PaperLib.Optimization.f_coordBestArg_eq_coordBestVal`,
  `PaperLib.Optimization.coordBestArg_mem_box`, `PaperLib.Optimization.coordBestVal_eq_max`.
- `PaperLib.Optimization.exists_coordMaxIter_eq_of_le`,
  `PaperLib.Optimization.exists_coordMaxIter_eq_of_le_prod`,
  `PaperLib.Optimization.exists_coordMaxIter_rel_tol`.
- `PaperLib.Optimization.uniformIntervalGrid`, `PaperLib.Optimization.uniformIntervalGrid_nonempty`,
  `PaperLib.Optimization.uniformIntervalGrid_subset_Icc`,
  `PaperLib.Optimization.uniformIntervalGrid_card_le`,
  `PaperLib.Optimization.uniformIntervalGrid_card_eq`,
  `PaperLib.Optimization.uniformIntervalGrid_eq_formula`,
  `PaperLib.Optimization.uniformIntervalGrid_two_zero_one`.
- `PaperLib.Optimization.IsCoordMax`, `PaperLib.Optimization.IsStrictCoordMax`,
  `PaperLib.Optimization.IsStrictCoordMax.coordMaxIter_eq`,
  `PaperLib.Optimization.le_coordMaxSweep_of_separable`.
-/

public section

namespace PaperLib.Optimization

section CoordStepAndSweep

variable {α : Type*} {P : ℕ}

/-- A single-coordinate grid maximizer `y ∈ G p` of `y ↦ f (Function.update x p y)`. -/
noncomputable def coordMaxVal (f : (Fin P → α) → ℝ) (G : Fin P → Finset α)
    (hG : ∀ p, (G p).Nonempty) (p : Fin P) (x : Fin P → α) : α :=
  Classical.choose
    (Finset.exists_max_image (G p) (fun y ↦ f (Function.update x p y)) (hG p))

/-- The chosen single-coordinate maximizer `PaperLib.Optimization.coordMaxVal` belongs to `G p`. -/
theorem coordMaxVal_mem (f : (Fin P → α) → ℝ) (G : Fin P → Finset α)
    (hG : ∀ p, (G p).Nonempty) (p : Fin P) (x : Fin P → α) :
    coordMaxVal f G hG p x ∈ G p :=
  (Classical.choose_spec
    (Finset.exists_max_image (G p) (fun y ↦ f (Function.update x p y)) (hG p))).1

/-- Every grid candidate `y ∈ G p` yields an objective value at most that at
`PaperLib.Optimization.coordMaxVal`. -/
theorem le_f_update_coordMaxVal (f : (Fin P → α) → ℝ) (G : Fin P → Finset α)
    (hG : ∀ p, (G p).Nonempty) (p : Fin P) (x : Fin P → α) :
    ∀ y ∈ G p, f (Function.update x p y) ≤ f (Function.update x p (coordMaxVal f G hG p x)) :=
  (Classical.choose_spec
    (Finset.exists_max_image (G p) (fun y ↦ f (Function.update x p y)) (hG p))).2

/-- Single-coordinate grid maximization step replacing coordinate `p` of `x` with
`PaperLib.Optimization.coordMaxVal`. -/
noncomputable def coordMaxStep (f : (Fin P → α) → ℝ) (G : Fin P → Finset α)
    (hG : ∀ p, (G p).Nonempty) (p : Fin P) (x : Fin P → α) : Fin P → α :=
  Function.update x p (coordMaxVal f G hG p x)

/-- Definitional unfolding of `PaperLib.Optimization.coordMaxStep`. -/
theorem coordMaxStep_def (f : (Fin P → α) → ℝ) (G : Fin P → Finset α)
    (hG : ∀ p, (G p).Nonempty) (p : Fin P) (x : Fin P → α) :
    coordMaxStep f G hG p x = Function.update x p (coordMaxVal f G hG p x) := by
  rfl

/-- Updating at coordinate `p` evaluates to `PaperLib.Optimization.coordMaxVal` at coordinate
`p`. -/
@[simp, grind =]
theorem coordMaxStep_apply_self (f : (Fin P → α) → ℝ) (G : Fin P → Finset α)
    (hG : ∀ p, (G p).Nonempty) (p : Fin P) (x : Fin P → α) :
    coordMaxStep f G hG p x p = coordMaxVal f G hG p x :=
  Function.update_self p _ x

/-- Updating at coordinate `p` leaves every coordinate `q ≠ p` unchanged. -/
@[simp, grind =]
theorem coordMaxStep_apply_ne (f : (Fin P → α) → ℝ) (G : Fin P → Finset α)
    (hG : ∀ p, (G p).Nonempty) (p : Fin P) (x : Fin P → α) {q : Fin P} (hq : q ≠ p) :
    coordMaxStep f G hG p x q = x q :=
  Function.update_of_ne hq _ x

/-- After `PaperLib.Optimization.coordMaxStep` at coordinate `p`, the `p`-th coordinate lies in
`G p`. -/
theorem coordMaxStep_apply_mem (f : (Fin P → α) → ℝ) (G : Fin P → Finset α)
    (hG : ∀ p, (G p).Nonempty) (p : Fin P) (x : Fin P → α) :
    coordMaxStep f G hG p x p ∈ G p := by
  rw [coordMaxStep_apply_self]
  exact coordMaxVal_mem f G hG p x

/-- `PaperLib.Optimization.coordMaxStep` preserves grid membership at coordinates other than `p`
and places coordinate `p` onto `G p`. -/
theorem coordMaxStep_mem_of_mem {f : (Fin P → α) → ℝ} {G : Fin P → Finset α}
    {hG : ∀ p, (G p).Nonempty} {p q : Fin P} {x : Fin P → α}
    (hq : q = p ∨ x q ∈ G q) :
    coordMaxStep f G hG p x q ∈ G q := by
  by_cases hqp : q = p
  · subst hqp
    exact coordMaxStep_apply_mem f G hG q x
  · rw [coordMaxStep_apply_ne f G hG p x hqp]
    exact hq.resolve_left hqp

/-- A single-coordinate grid update achieves at least the objective value of any candidate
replacement `y ∈ G p`. -/
theorem f_update_le_f_coordMaxStep (f : (Fin P → α) → ℝ) (G : Fin P → Finset α)
    (hG : ∀ p, (G p).Nonempty) (p : Fin P) (x : Fin P → α) {y : α} (hy : y ∈ G p) :
    f (Function.update x p y) ≤ f (coordMaxStep f G hG p x) :=
  le_f_update_coordMaxVal f G hG p x y hy

/-- If `x p ∈ G p`, then `PaperLib.Optimization.coordMaxStep` does not decrease `f`. -/
theorem f_le_f_coordMaxStep {f : (Fin P → α) → ℝ} {G : Fin P → Finset α}
    {hG : ∀ p, (G p).Nonempty} {p : Fin P} {x : Fin P → α} (hx : x p ∈ G p) :
    f x ≤ f (coordMaxStep f G hG p x) := by
  simpa [Function.update_eq_self] using f_update_le_f_coordMaxStep f G hG p x hx

/-- One full cyclic coordinate maximization sweep over `p = 0, 1, …, P - 1`. -/
noncomputable def coordMaxSweep (f : (Fin P → α) → ℝ) (G : Fin P → Finset α)
    (hG : ∀ p, (G p).Nonempty) (x : Fin P → α) : Fin P → α :=
  Fin.foldl P (fun acc p ↦ coordMaxStep f G hG p acc) x

/-- Definitional unfolding of `PaperLib.Optimization.coordMaxSweep`. -/
theorem coordMaxSweep_def (f : (Fin P → α) → ℝ) (G : Fin P → Finset α)
    (hG : ∀ p, (G p).Nonempty) (x : Fin P → α) :
    coordMaxSweep f G hG x = Fin.foldl P (fun acc p ↦ coordMaxStep f G hG p acc) x := by
  rfl

private lemma foldl_coordMaxStep_mem_grid {f : (Fin P → α) → ℝ} {G : Fin P → Finset α}
    {hG : ∀ p, (G p).Nonempty} (k : ℕ) (φ : Fin k → Fin P) (x : Fin P → α) (q : Fin P)
    (hq : (∃ i : Fin k, φ i = q) ∨ x q ∈ G q) :
    Fin.foldl k (fun acc i ↦ coordMaxStep f G hG (φ i) acc) x q ∈ G q := by
  induction k generalizing x with
  | zero =>
    rw [Fin.foldl_zero]
    rcases hq with ⟨i, _⟩ | hx
    · exact Fin.elim0 i
    · exact hx
  | succ k ih =>
    rw [Fin.foldl_succ]
    apply ih (fun i ↦ φ i.succ) (coordMaxStep f G hG (φ 0) x)
    rcases hq with ⟨i, hi⟩ | hx
    · induction i using Fin.cases with
      | zero => exact Or.inr (coordMaxStep_mem_of_mem (Or.inl hi.symm))
      | succ j => exact Or.inl ⟨j, hi⟩
    · exact Or.inr (coordMaxStep_mem_of_mem (Or.inr hx))

private lemma f_le_foldl_coordMaxStep {f : (Fin P → α) → ℝ} {G : Fin P → Finset α}
    {hG : ∀ p, (G p).Nonempty} (k : ℕ) (φ : Fin k → Fin P) (x : Fin P → α)
    (hx : ∀ p, x p ∈ G p) :
    f x ≤ f (Fin.foldl k (fun acc i ↦ coordMaxStep f G hG (φ i) acc) x) := by
  induction k generalizing x with
  | zero => simp [Fin.foldl_zero]
  | succ k ih =>
    rw [Fin.foldl_succ]
    have hstep : f x ≤ f (coordMaxStep f G hG (φ 0) x) := f_le_f_coordMaxStep (hx (φ 0))
    have hx' : ∀ p, coordMaxStep f G hG (φ 0) x p ∈ G p :=
      fun p ↦ coordMaxStep_mem_of_mem (Or.inr (hx p))
    exact hstep.trans (ih (fun i ↦ φ i.succ) (coordMaxStep f G hG (φ 0) x) hx')

/-- For any initialization `x` (even outside the grid), one full cyclic sweep lands in the
Cartesian grid `∏ p, G p`. -/
theorem coordMaxSweep_mem_grid (f : (Fin P → α) → ℝ) (G : Fin P → Finset α)
    (hG : ∀ p, (G p).Nonempty) (x : Fin P → α) :
    ∀ p, coordMaxSweep f G hG x p ∈ G p := by
  intro p
  rw [coordMaxSweep_def]
  exact foldl_coordMaxStep_mem_grid P id x p (Or.inl ⟨p, rfl⟩)

/-- If `x` lies on the Cartesian grid `∏ p, G p`, then one cyclic sweep does not decrease `f`. -/
theorem f_le_f_coordMaxSweep (f : (Fin P → α) → ℝ) (G : Fin P → Finset α)
    (hG : ∀ p, (G p).Nonempty) {x : Fin P → α} (hx : ∀ p, x p ∈ G p) :
    f x ≤ f (coordMaxSweep f G hG x) := by
  rw [coordMaxSweep_def]
  exact f_le_foldl_coordMaxStep P id x hx

end CoordStepAndSweep

section CoordIterAndBest

variable {α : Type*} {P : ℕ}

/-- Cyclic finite-grid coordinate maximization iterates starting from `x₀`. -/
noncomputable def coordMaxIter (f : (Fin P → α) → ℝ) (G : Fin P → Finset α)
    (hG : ∀ p, (G p).Nonempty) (x₀ : Fin P → α) : ℕ → Fin P → α
  | 0 => x₀
  | t + 1 => coordMaxSweep f G hG (coordMaxIter f G hG x₀ t)

/-- Base iterate `t = 0` equals the initial point `x₀`. -/
@[simp, grind =]
theorem coordMaxIter_zero (f : (Fin P → α) → ℝ) (G : Fin P → Finset α)
    (hG : ∀ p, (G p).Nonempty) (x₀ : Fin P → α) :
    coordMaxIter f G hG x₀ 0 = x₀ := by
  rfl

/-- Step `t + 1` applies one cyclic sweep `PaperLib.Optimization.coordMaxSweep` to iterate `t`. -/
@[simp, grind =]
theorem coordMaxIter_succ (f : (Fin P → α) → ℝ) (G : Fin P → Finset α)
    (hG : ∀ p, (G p).Nonempty) (x₀ : Fin P → α) (t : ℕ) :
    coordMaxIter f G hG x₀ (t + 1) = coordMaxSweep f G hG (coordMaxIter f G hG x₀ t) := by
  rfl

/-- Every positive iterate `t ≥ 1` of cyclic coordinate maximization lies on the grid `G`. -/
theorem coordMaxIter_mem_grid_of_pos (f : (Fin P → α) → ℝ) (G : Fin P → Finset α)
    (hG : ∀ p, (G p).Nonempty) (x₀ : Fin P → α) {t : ℕ} (ht : 1 ≤ t) :
    ∀ p, coordMaxIter f G hG x₀ t p ∈ G p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp ht)
  rw [coordMaxIter_succ]
  exact coordMaxSweep_mem_grid f G hG (coordMaxIter f G hG x₀ k)

/-- If the initial point `x₀` and all coordinate grids `G p` lie in `C`, then every iterate
`coordMaxIter f G hG x₀ t` remains inside `C`. -/
theorem coordMaxIter_mem_box (f : (Fin P → α) → ℝ) (G : Fin P → Finset α)
    (hG : ∀ p, (G p).Nonempty) {x₀ : Fin P → α} {C : Set α}
    (hx₀ : ∀ p, x₀ p ∈ C) (hGC : ∀ p, (G p : Set α) ⊆ C) :
    ∀ t p, coordMaxIter f G hG x₀ t p ∈ C := by
  intro t p
  cases t with
  | zero => exact hx₀ p
  | succ k => exact hGC p (coordMaxIter_mem_grid_of_pos f G hG x₀ (Nat.succ_pos k) p)

/-- Single-sweep monotonicity of `f` along iterates starting from `t ≥ 1`. -/
theorem f_coordMaxIter_le_succ (f : (Fin P → α) → ℝ) (G : Fin P → Finset α)
    (hG : ∀ p, (G p).Nonempty) (x₀ : Fin P → α) {t : ℕ} (ht : 1 ≤ t) :
    f (coordMaxIter f G hG x₀ t) ≤ f (coordMaxIter f G hG x₀ (t + 1)) := by
  rw [coordMaxIter_succ]
  exact f_le_f_coordMaxSweep f G hG (coordMaxIter_mem_grid_of_pos f G hG x₀ ht)

/-- Monotonicity of `f (coordMaxIter f G hG x₀ t)` for `1 ≤ t₁ ≤ t₂`. -/
theorem f_coordMaxIter_mono (f : (Fin P → α) → ℝ) (G : Fin P → Finset α)
    (hG : ∀ p, (G p).Nonempty) (x₀ : Fin P → α) {t₁ t₂ : ℕ}
    (ht₁ : 1 ≤ t₁) (hle : t₁ ≤ t₂) :
    f (coordMaxIter f G hG x₀ t₁) ≤ f (coordMaxIter f G hG x₀ t₂) := by
  induction hle with
  | refl => exact le_rfl
  | @step m hm ih => exact ih.trans (f_coordMaxIter_le_succ f G hG x₀ (ht₁.trans hm))

/-- If the initial point `x₀` lies on the grid `G`, then `t ↦ f (coordMaxIter f G hG x₀ t)` is
monotone from `t = 0`. -/
theorem f_coordMaxIter_mono_of_mem_grid (f : (Fin P → α) → ℝ) (G : Fin P → Finset α)
    (hG : ∀ p, (G p).Nonempty) {x₀ : Fin P → α} (hx₀ : ∀ p, x₀ p ∈ G p) :
    Monotone (fun t ↦ f (coordMaxIter f G hG x₀ t)) := by
  intro t₁ t₂ hle
  cases t₁ with
  | zero =>
    cases t₂ with
    | zero => exact le_rfl
    | succ k =>
      have h1 : f x₀ ≤ f (coordMaxIter f G hG x₀ 1) := f_le_f_coordMaxSweep f G hG hx₀
      exact h1.trans (f_coordMaxIter_mono f G hG x₀ le_rfl (Nat.succ_pos k))
  | succ k => exact f_coordMaxIter_mono f G hG x₀ (Nat.succ_pos k) hle

/-- Running-best objective value observed among iterates `0 ≤ τ ≤ t`. -/
noncomputable def coordBestVal (f : (Fin P → α) → ℝ) (G : Fin P → Finset α)
    (hG : ∀ p, (G p).Nonempty) (x₀ : Fin P → α) (t : ℕ) : ℝ :=
  (Finset.range (t + 1)).sup' Finset.nonempty_range_add_one
    (fun τ ↦ f (coordMaxIter f G hG x₀ τ))

/-- Definitional unfolding of `PaperLib.Optimization.coordBestVal`. -/
theorem coordBestVal_def (f : (Fin P → α) → ℝ) (G : Fin P → Finset α)
    (hG : ∀ p, (G p).Nonempty) (x₀ : Fin P → α) (t : ℕ) :
    coordBestVal f G hG x₀ t =
      (Finset.range (t + 1)).sup' Finset.nonempty_range_add_one
        (fun τ ↦ f (coordMaxIter f G hG x₀ τ)) := by
  rfl

/-- Every iterate `τ ≤ t` has objective value at most `PaperLib.Optimization.coordBestVal`. -/
theorem le_coordBestVal (f : (Fin P → α) → ℝ) (G : Fin P → Finset α)
    (hG : ∀ p, (G p).Nonempty) (x₀ : Fin P → α) {τ t : ℕ} (hτ : τ ≤ t) :
    f (coordMaxIter f G hG x₀ τ) ≤ coordBestVal f G hG x₀ t :=
  Finset.le_sup' (fun k ↦ f (coordMaxIter f G hG x₀ k)) (Finset.mem_range_succ_iff.mpr hτ)

/-- Monotonicity of the running-best objective value `t ↦ PaperLib.Optimization.coordBestVal`. -/
theorem coordBestVal_mono (f : (Fin P → α) → ℝ) (G : Fin P → Finset α)
    (hG : ∀ p, (G p).Nonempty) (x₀ : Fin P → α) :
    Monotone (coordBestVal f G hG x₀) := by
  intro t₁ t₂ hle
  refine Finset.sup'_le Finset.nonempty_range_add_one _ fun τ hτ ↦ ?_
  exact Finset.le_sup' (fun k ↦ f (coordMaxIter f G hG x₀ k))
    (Finset.range_mono (Nat.succ_le_succ hle) hτ)

/-- At time `t = 0`, `PaperLib.Optimization.coordBestVal` equals `f x₀`. -/
@[simp]
theorem coordBestVal_zero (f : (Fin P → α) → ℝ) (G : Fin P → Finset α)
    (hG : ∀ p, (G p).Nonempty) (x₀ : Fin P → α) :
    coordBestVal f G hG x₀ 0 = f x₀ := by
  simp [coordBestVal_def]

/-- For every `t : ℕ`, `PaperLib.Optimization.coordBestVal` reduces to `max (f x₀) (f (x_t))` by
sweep monotonicity on the grid. -/
theorem coordBestVal_eq_max (f : (Fin P → α) → ℝ) (G : Fin P → Finset α)
    (hG : ∀ p, (G p).Nonempty) (x₀ : Fin P → α) (t : ℕ) :
    coordBestVal f G hG x₀ t = max (f x₀) (f (coordMaxIter f G hG x₀ t)) := by
  refine le_antisymm ?_ ?_
  · rw [coordBestVal_def]
    refine Finset.sup'_le Finset.nonempty_range_add_one _ fun τ hτ ↦ ?_
    have hτt : τ ≤ t := Finset.mem_range_succ_iff.mp hτ
    cases τ with
    | zero => exact le_max_left _ _
    | succ k => exact (f_coordMaxIter_mono f G hG x₀ (Nat.succ_pos k) hτt).trans (le_max_right _ _)
  · exact max_le (le_coordBestVal f G hG x₀ (Nat.zero_le t)) (le_coordBestVal f G hG x₀ le_rfl)

/-- An iterate `coordMaxIter f G hG x₀ τ` (`τ ≤ t`) attaining
`PaperLib.Optimization.coordBestVal`. -/
noncomputable def coordBestArg (f : (Fin P → α) → ℝ) (G : Fin P → Finset α)
    (hG : ∀ p, (G p).Nonempty) (x₀ : Fin P → α) (t : ℕ) : Fin P → α :=
  coordMaxIter f G hG x₀
    (Classical.choose
      (Finset.exists_mem_eq_sup' (Finset.nonempty_range_add_one (n := t))
        (fun τ ↦ f (coordMaxIter f G hG x₀ τ))))

/-- Definitional unfolding of `PaperLib.Optimization.coordBestArg`. -/
theorem coordBestArg_def (f : (Fin P → α) → ℝ) (G : Fin P → Finset α)
    (hG : ∀ p, (G p).Nonempty) (x₀ : Fin P → α) (t : ℕ) :
    coordBestArg f G hG x₀ t =
      coordMaxIter f G hG x₀
        (Classical.choose
          (Finset.exists_mem_eq_sup' (Finset.nonempty_range_add_one (n := t))
            (fun τ ↦ f (coordMaxIter f G hG x₀ τ)))) := by
  rfl

/-- The running-best point `PaperLib.Optimization.coordBestArg` attains
`PaperLib.Optimization.coordBestVal`. -/
theorem f_coordBestArg_eq_coordBestVal (f : (Fin P → α) → ℝ) (G : Fin P → Finset α)
    (hG : ∀ p, (G p).Nonempty) (x₀ : Fin P → α) (t : ℕ) :
    f (coordBestArg f G hG x₀ t) = coordBestVal f G hG x₀ t :=
  (Classical.choose_spec
    (Finset.exists_mem_eq_sup' (Finset.nonempty_range_add_one (n := t))
      (fun τ ↦ f (coordMaxIter f G hG x₀ τ)))).2.symm

/-- If the initial point `x₀` and all grids `G p` lie in `C`, then
`PaperLib.Optimization.coordBestArg` remains inside `C`. -/
theorem coordBestArg_mem_box (f : (Fin P → α) → ℝ) (G : Fin P → Finset α)
    (hG : ∀ p, (G p).Nonempty) {x₀ : Fin P → α} {C : Set α}
    (hx₀ : ∀ p, x₀ p ∈ C) (hGC : ∀ p, (G p : Set α) ⊆ C) (t : ℕ) :
    ∀ p, coordBestArg f G hG x₀ t p ∈ C := by
  intro p
  rw [coordBestArg_def]
  exact coordMaxIter_mem_box f G hG hx₀ hGC _ p

/-- If the initial point `x₀` lies on the grid `G`, then `PaperLib.Optimization.coordBestArg` also
lies on the grid `G`. -/
theorem coordBestArg_mem_grid (f : (Fin P → α) → ℝ) (G : Fin P → Finset α)
    (hG : ∀ p, (G p).Nonempty) {x₀ : Fin P → α} (hx₀ : ∀ p, x₀ p ∈ G p) (t : ℕ) :
    ∀ p, coordBestArg f G hG x₀ t p ∈ G p := by
  intro p
  rw [coordBestArg_def]
  generalize Classical.choose
    (Finset.exists_mem_eq_sup' (Finset.nonempty_range_add_one (n := t))
      (fun τ ↦ f (coordMaxIter f G hG x₀ τ))) = τ
  cases τ with
  | zero => exact hx₀ p
  | succ k => exact coordMaxIter_mem_grid_of_pos f G hG x₀ (Nat.succ_pos k) p

end CoordIterAndBest

section FiniteGridStabilization

variable {α : Type*} {P : ℕ}

/-- Finite-grid stabilization: within at most `N := #(Finset.image f (Fintype.piFinset G))`
sweeps, two consecutive iterates `t ≥ 1` and `t + 1` achieve equal objective value. -/
theorem exists_coordMaxIter_eq_of_le (f : (Fin P → α) → ℝ) (G : Fin P → Finset α)
    (hG : ∀ p, (G p).Nonempty) (x₀ : Fin P → α) :
    ∃ t, 1 ≤ t ∧ t ≤ (Finset.image f (Fintype.piFinset G)).card ∧
      f (coordMaxIter f G hG x₀ (t + 1)) = f (coordMaxIter f G hG x₀ t) := by
  let S : Finset ℝ := Finset.image f (Fintype.piFinset G)
  let N : ℕ := S.card
  let g : ℕ → ℝ := fun k ↦ f (coordMaxIter f G hG x₀ (k + 1))
  have hg_mem : ∀ k, g k ∈ S := fun k ↦
    Finset.mem_image_of_mem f
      (Fintype.mem_piFinset.mpr (coordMaxIter_mem_grid_of_pos f G hG x₀ (Nat.succ_pos k)))
  have hg_mono : Monotone g := fun a b hab ↦
    f_coordMaxIter_mono f G hG x₀ (Nat.succ_pos a) (Nat.succ_le_succ hab)
  by_contra hno
  push Not at hno
  have hlt : ∀ j < N, g j < g (j + 1) := by
    intro j hj
    exact lt_of_le_of_ne (hg_mono (Nat.le_succ j)) (hno (j + 1) (Nat.succ_pos j) hj).symm
  have hstrict : ∀ ⦃a b : ℕ⦄, a < b → b ≤ N → g a < g b := by
    intro a b hab hbN
    induction b with
    | zero => exact (Nat.not_lt_zero a hab).elim
    | succ b ih =>
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hab) with hlt_ab | rfl
      · exact (ih hlt_ab (Nat.le_of_succ_le hbN)).trans (hlt b hbN)
      · exact hlt a hbN
  have hinj : Set.InjOn g (Finset.range (N + 1) : Set ℕ) := by
    intro a ha b hb hab_eq
    have haN : a ≤ N := Finset.mem_range_succ_iff.mp (Finset.mem_coe.mp ha)
    have hbN : b ≤ N := Finset.mem_range_succ_iff.mp (Finset.mem_coe.mp hb)
    rcases lt_trichotomy a b with hlt_ab | rfl | hgt_ab
    · exact ((hstrict hlt_ab hbN).ne hab_eq).elim
    · rfl
    · exact ((hstrict hgt_ab haN).ne hab_eq.symm).elim
  have hcard : (Finset.range (N + 1)).card ≤ S.card :=
    Finset.card_le_card_of_injOn g (fun k _ ↦ hg_mem k) hinj
  rw [Finset.card_range] at hcard
  exact Nat.not_succ_le_self N hcard

/-- Finite-grid stabilization bounded by the product grid size `∏ p, (G p).card`. -/
theorem exists_coordMaxIter_eq_of_le_prod (f : (Fin P → α) → ℝ) (G : Fin P → Finset α)
    (hG : ∀ p, (G p).Nonempty) (x₀ : Fin P → α) :
    ∃ t, 1 ≤ t ∧ t ≤ ∏ p, (G p).card ∧
      f (coordMaxIter f G hG x₀ (t + 1)) = f (coordMaxIter f G hG x₀ t) := by
  obtain ⟨t, ht1, htle, heq⟩ := exists_coordMaxIter_eq_of_le f G hG x₀
  exact ⟨t, ht1, htle.trans (Finset.card_image_le.trans (Fintype.card_piFinset G).le), heq⟩

/-- Finite-time relative-tolerance stopping guarantee: for every `ε > 0`, within at most
`∏ p, (G p).card` sweeps some iterate `t ≥ 1` satisfies
`|f(x_{t+1}) - f(x_t)| ≤ ε * (1 + |f(x_t)|)`. -/
theorem exists_coordMaxIter_rel_tol (f : (Fin P → α) → ℝ) (G : Fin P → Finset α)
    (hG : ∀ p, (G p).Nonempty) (x₀ : Fin P → α) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, 1 ≤ t ∧ t ≤ ∏ p, (G p).card ∧
      |f (coordMaxIter f G hG x₀ (t + 1)) - f (coordMaxIter f G hG x₀ t)| ≤
        ε * (1 + |f (coordMaxIter f G hG x₀ t)|) := by
  obtain ⟨t, ht1, htle, heq⟩ := exists_coordMaxIter_eq_of_le_prod f G hG x₀
  refine ⟨t, ht1, htle, ?_⟩
  rw [heq, sub_self, abs_zero]
  positivity

end FiniteGridStabilization

section UniformIntervalGrid

/-- Uniform discrete grid on `[a, b]` with `nG` nominal nodes, formed as the image of
`PaperLib.Optimization.uniformGridNode a b (nG - 1)`. When `nG ≤ 1`, this evaluates to `{a}`. -/
noncomputable def uniformIntervalGrid (a b : ℝ) (nG : ℕ) : Finset ℝ :=
  Finset.image (uniformGridNode a b (nG - 1)) Finset.univ

/-- Definitional unfolding of `PaperLib.Optimization.uniformIntervalGrid`. -/
theorem uniformIntervalGrid_def (a b : ℝ) (nG : ℕ) :
    uniformIntervalGrid a b nG = Finset.image (uniformGridNode a b (nG - 1)) Finset.univ := by
  rfl

/-- Every uniform interval grid is nonempty. -/
theorem uniformIntervalGrid_nonempty (a b : ℝ) (nG : ℕ) :
    (uniformIntervalGrid a b nG).Nonempty := by
  rw [uniformIntervalGrid_def]
  exact Finset.univ_nonempty.image _

/-- Every grid node `PaperLib.Optimization.uniformGridNode a b (nG - 1) g` belongs to
`PaperLib.Optimization.uniformIntervalGrid a b nG`. -/
theorem uniformGridNode_mem_uniformIntervalGrid (a b : ℝ) (nG : ℕ) (g : Fin (nG - 1 + 1)) :
    uniformGridNode a b (nG - 1) g ∈ uniformIntervalGrid a b nG :=
  Finset.mem_image_of_mem _ (Finset.mem_univ g)

/-- Whenever `a ≤ b`, every point of `PaperLib.Optimization.uniformIntervalGrid a b nG` lies in
`Set.Icc a b`. -/
theorem uniformIntervalGrid_subset_Icc {a b : ℝ} (hab : a ≤ b) (nG : ℕ) :
    (uniformIntervalGrid a b nG : Set ℝ) ⊆ Set.Icc a b := by
  intro x hx
  rw [Finset.mem_coe, uniformIntervalGrid_def, Finset.mem_image] at hx
  rcases hx with ⟨i, _, rfl⟩
  rcases le_or_gt nG 1 with hnG | hnG
  · have hi0 : (i : ℕ) = 0 := by omega
    rw [uniformGridNode_def, hi0]
    simp [hab]
  · exact uniformGridNode_mem_Icc hab (by omega) i

/-- For `1 ≤ nG`, `PaperLib.Optimization.uniformIntervalGrid a b nG` has cardinality at most
`nG`. -/
theorem uniformIntervalGrid_card_le (a b : ℝ) {nG : ℕ} (hnG : 1 ≤ nG) :
    (uniformIntervalGrid a b nG).card ≤ nG := by
  rw [uniformIntervalGrid_def]
  calc
    (Finset.image (uniformGridNode a b (nG - 1)) Finset.univ).card
      ≤ (Finset.univ : Finset (Fin (nG - 1 + 1))).card := Finset.card_image_le
    _ = nG := by simp [Nat.sub_add_cancel hnG]

/-- Whenever `a < b` and `1 ≤ nG`, all `nG` nodes of
`PaperLib.Optimization.uniformIntervalGrid a b nG` are distinct, so its cardinality equals
`nG`. -/
theorem uniformIntervalGrid_card_eq {a b : ℝ} (hab : a < b) {nG : ℕ} (hnG : 1 ≤ nG) :
    (uniformIntervalGrid a b nG).card = nG := by
  rw [uniformIntervalGrid_def]
  rcases eq_or_lt_of_le hnG with rfl | h2
  · simp
  · rw [Finset.card_image_of_injective _ (uniformGridNode_strictMono hab (by omega)).injective]
    simp [Nat.sub_add_cancel hnG]

/-- Explicit spacing formula `a + (g : ℝ) / ((nG : ℝ) - 1) * (b - a)` for the `g`-th node of
`PaperLib.Optimization.uniformIntervalGrid a b nG` when `1 ≤ nG`. -/
theorem uniformIntervalGrid_eq_formula (a b : ℝ) {nG : ℕ} (hnG : 1 ≤ nG)
    (g : Fin (nG - 1 + 1)) :
    uniformGridNode a b (nG - 1) g = a + (g : ℝ) / ((nG : ℝ) - 1) * (b - a) := by
  rw [uniformGridNode_def, Nat.cast_sub hnG, Nat.cast_one]
  ring

end UniformIntervalGrid

section OptimalityAndSeparability

variable {α : Type*} {P : ℕ}

/-- Coordinatewise grid maximizer: `x` lies on `G` and no single-coordinate grid replacement
strictly increases `f`. -/
def IsCoordMax (f : (Fin P → α) → ℝ) (G : Fin P → Finset α) (x : Fin P → α) : Prop :=
  (∀ p, x p ∈ G p) ∧ ∀ p y, y ∈ G p → f (Function.update x p y) ≤ f x

/-- Definitional unfolding of `PaperLib.Optimization.IsCoordMax`. -/
theorem isCoordMax_def (f : (Fin P → α) → ℝ) (G : Fin P → Finset α) (x : Fin P → α) :
    IsCoordMax f G x ↔ (∀ p, x p ∈ G p) ∧ ∀ p y, y ∈ G p → f (Function.update x p y) ≤ f x :=
  Iff.rfl

/-- Strict coordinatewise grid maximizer: `x` lies on `G` and every distinct single-coordinate grid
replacement strictly decreases `f`. -/
def IsStrictCoordMax (f : (Fin P → α) → ℝ) (G : Fin P → Finset α) (x : Fin P → α) : Prop :=
  (∀ p, x p ∈ G p) ∧ ∀ p y, y ∈ G p → y ≠ x p → f (Function.update x p y) < f x

/-- Definitional unfolding of `PaperLib.Optimization.IsStrictCoordMax`. -/
theorem isStrictCoordMax_def (f : (Fin P → α) → ℝ) (G : Fin P → Finset α) (x : Fin P → α) :
    IsStrictCoordMax f G x ↔
      (∀ p, x p ∈ G p) ∧ ∀ p y, y ∈ G p → y ≠ x p → f (Function.update x p y) < f x :=
  Iff.rfl

/-- Every strict coordinatewise grid maximizer is a coordinatewise grid maximizer. -/
theorem IsStrictCoordMax.toIsCoordMax {f : (Fin P → α) → ℝ} {G : Fin P → Finset α}
    {x : Fin P → α} (hx : IsStrictCoordMax f G x) : IsCoordMax f G x := by
  refine ⟨hx.1, fun p y hy ↦ ?_⟩
  by_cases hxy : y = x p
  · subst hxy; simp [Function.update_eq_self]
  · exact (hx.2 p y hy hxy).le

/-- At a strict coordinatewise grid maximizer `x`, `PaperLib.Optimization.coordMaxVal` uniquely
selects `x p`. -/
theorem IsStrictCoordMax.coordMaxVal_eq {f : (Fin P → α) → ℝ} {G : Fin P → Finset α}
    (hG : ∀ p, (G p).Nonempty) {x : Fin P → α} (hx : IsStrictCoordMax f G x) (p : Fin P) :
    coordMaxVal f G hG p x = x p := by
  by_contra hne
  have hlt := hx.2 p _ (coordMaxVal_mem f G hG p x) hne
  have hge := le_f_update_coordMaxVal f G hG p x (x p) (hx.1 p)
  rw [Function.update_eq_self] at hge
  exact hlt.not_ge hge

/-- Every single-coordinate update leaves a strict coordinatewise grid maximizer fixed. -/
theorem IsStrictCoordMax.coordMaxStep_eq {f : (Fin P → α) → ℝ} {G : Fin P → Finset α}
    (hG : ∀ p, (G p).Nonempty) {x : Fin P → α} (hx : IsStrictCoordMax f G x) (p : Fin P) :
    coordMaxStep f G hG p x = x := by
  rw [coordMaxStep_def, hx.coordMaxVal_eq hG p, Function.update_eq_self]

private lemma foldl_coordMaxStep_eq_self {f : (Fin P → α) → ℝ} {G : Fin P → Finset α}
    {hG : ∀ p, (G p).Nonempty} (k : ℕ) (φ : Fin k → Fin P) {x : Fin P → α}
    (hx : ∀ i : Fin k, coordMaxStep f G hG (φ i) x = x) :
    Fin.foldl k (fun acc i ↦ coordMaxStep f G hG (φ i) acc) x = x := by
  induction k with
  | zero => simp [Fin.foldl_zero]
  | succ k ih =>
    rw [Fin.foldl_succ, hx 0]
    exact ih (fun i ↦ φ i.succ) (fun i ↦ hx i.succ)

/-- A strict coordinatewise grid maximizer is a fixed point of
`PaperLib.Optimization.coordMaxSweep`. -/
theorem IsStrictCoordMax.coordMaxSweep_eq {f : (Fin P → α) → ℝ} {G : Fin P → Finset α}
    (hG : ∀ p, (G p).Nonempty) {x : Fin P → α} (hx : IsStrictCoordMax f G x) :
    coordMaxSweep f G hG x = x := by
  rw [coordMaxSweep_def]
  exact foldl_coordMaxStep_eq_self P id (fun p ↦ hx.coordMaxStep_eq hG p)

/-- Starting from a strict coordinatewise grid maximizer, all iterates stay constant at `x`. -/
theorem IsStrictCoordMax.coordMaxIter_eq {f : (Fin P → α) → ℝ} {G : Fin P → Finset α}
    (hG : ∀ p, (G p).Nonempty) {x : Fin P → α} (hx : IsStrictCoordMax f G x) (t : ℕ) :
    coordMaxIter f G hG x t = x := by
  induction t with
  | zero => rfl
  | succ t ih => rw [coordMaxIter_succ, ih, hx.coordMaxSweep_eq hG]

private lemma update_le_of_separable (g : Fin P → α → ℝ) (G : Fin P → Finset α)
    (hG : ∀ p, (G p).Nonempty) (p : Fin P) (x : Fin P → α) {y : α} (hy : y ∈ G p) :
    g p y ≤ g p (coordMaxVal (fun z ↦ ∑ q, g q (z q)) G hG p x) := by
  let f : (Fin P → α) → ℝ := fun z ↦ ∑ q, g q (z q)
  have hle : f (Function.update x p y) ≤ f (Function.update x p (coordMaxVal f G hG p x)) :=
    le_f_update_coordMaxVal f G hG p x y hy
  have hsum : ∀ z : α, f (Function.update x p z) =
      g p z + ∑ q ∈ Finset.univ.erase p, g q (x q) := by
    intro z
    dsimp [f]
    rw [← Finset.add_sum_erase Finset.univ (fun q ↦ g q (Function.update x p z q))
      (Finset.mem_univ p), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
  rw [hsum y, hsum (coordMaxVal f G hG p x)] at hle
  linarith

private lemma foldl_separable_opt (g : Fin P → α → ℝ) {G : Fin P → Finset α}
    {hG : ∀ p, (G p).Nonempty} (k : ℕ) (φ : Fin k → Fin P) (x : Fin P → α) (q : Fin P)
    (hq : (∃ i : Fin k, φ i = q) ∨ ∀ y ∈ G q, g q y ≤ g q (x q)) :
    ∀ y ∈ G q, g q y ≤
      g q (Fin.foldl k (fun acc i ↦
        coordMaxStep (fun z ↦ ∑ r, g r (z r)) G hG (φ i) acc) x q) := by
  induction k generalizing x with
  | zero =>
    rw [Fin.foldl_zero]
    rcases hq with ⟨i, _⟩ | hx
    · exact Fin.elim0 i
    · exact hx
  | succ k ih =>
    rw [Fin.foldl_succ]
    apply ih (fun i ↦ φ i.succ) (coordMaxStep (fun z ↦ ∑ r, g r (z r)) G hG (φ 0) x)
    rcases hq with ⟨i, hi⟩ | hx
    · induction i using Fin.cases with
      | zero =>
        refine Or.inr fun y hy ↦ ?_
        rw [← hi] at hy ⊢
        rw [coordMaxStep_apply_self]
        exact update_le_of_separable g G hG (φ 0) x hy
      | succ j => exact Or.inl ⟨j, hi⟩
    · refine Or.inr fun y hy ↦ ?_
      by_cases hqp : q = φ 0
      · subst hqp
        rw [coordMaxStep_apply_self]
        exact update_le_of_separable g G hG (φ 0) x hy
      · rw [coordMaxStep_apply_ne _ G hG (φ 0) x hqp]
        exact hx y hy

/-- For any separable objective `f x = ∑ p, g p (x p)`, a single cyclic sweep from any initial
point `x₀` (even off-grid) attains the global maximum over the entire Cartesian grid `∏ p, G p`. -/
theorem le_coordMaxSweep_of_separable (g : Fin P → α → ℝ) (G : Fin P → Finset α)
    (hG : ∀ p, (G p).Nonempty) (x₀ : Fin P → α) {y : Fin P → α} (hy : ∀ p, y p ∈ G p) :
    (∑ p, g p (y p)) ≤ ∑ p, g p (coordMaxSweep (fun z ↦ ∑ q, g q (z q)) G hG x₀ p) := by
  rw [coordMaxSweep_def]
  exact Finset.sum_le_sum fun p _ ↦
    foldl_separable_opt g P id x₀ p (Or.inl ⟨p, rfl⟩) (y p) (hy p)

end OptimalityAndSeparability

section Witnesses

/-- The two-point uniform interval grid on `[0, 1]` equals `{0, 1}`. -/
theorem uniformIntervalGrid_two_zero_one :
    uniformIntervalGrid 0 1 2 = ({0, 1} : Finset ℝ) := by
  rw [uniformIntervalGrid_def]
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · left; exact uniformGridNode_zero 0 1 1
    · right; exact uniformGridNode_last 0 1 one_pos
  · rintro (rfl | rfl)
    · exact ⟨0, uniformGridNode_zero 0 1 1⟩
    · exact ⟨1, uniformGridNode_last 0 1 one_pos⟩

/-- Sharpness witness for `t ≥ 1` in sweep monotonicity and running-best tracking from `τ = 0`:
starting off-grid at `x₀ = (2, 2)` for `f(x) = x₀ + x₁` over `{0, 1}²`, the first sweep moves onto
`(1, 1)` with `f(x₁) = 2 < 4 = f(x₀)`, while `PaperLib.Optimization.coordBestVal` retains `4` and
`PaperLib.Optimization.coordBestArg` equals `x₀`. -/
private theorem offGrid_sweep_decrease_witness :
    let G : Fin 2 → Finset ℝ := fun _ ↦ uniformIntervalGrid 0 1 2
    let hG : ∀ p, (G p).Nonempty := fun _ ↦ uniformIntervalGrid_nonempty 0 1 2
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 + x 1
    let x₀ : Fin 2 → ℝ := fun _ ↦ 2
    coordMaxIter f G hG x₀ 1 = (fun _ ↦ 1) ∧
      f (coordMaxIter f G hG x₀ 1) < f x₀ ∧
      coordBestVal f G hG x₀ 1 = f x₀ ∧
      coordBestArg f G hG x₀ 1 = x₀ := by
  intro G hG f x₀
  have hG_eq : ∀ p, G p = ({0, 1} : Finset ℝ) := fun _ ↦ uniformIntervalGrid_two_zero_one
  have hstep0 : coordMaxStep f G hG 0 x₀ = fun p : Fin 2 ↦ if p = 0 then (1 : ℝ) else 2 := by
    have hmem : coordMaxVal f G hG 0 x₀ ∈ ({0, 1} : Finset ℝ) :=
      hG_eq 0 ▸ coordMaxVal_mem f G hG 0 x₀
    have hge := le_f_update_coordMaxVal f G hG 0 x₀ 1 (by simp [hG_eq])
    dsimp [f, x₀] at hge
    simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)] at hge
    have hval : coordMaxVal f G hG 0 x₀ = 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h0 | h1
      · linarith
      · exact h1
    ext p
    fin_cases p <;> simp [hval, x₀]
  have hstep1 : coordMaxStep f G hG 1 (coordMaxStep f G hG 0 x₀) = fun _ ↦ 1 := by
    let x' := coordMaxStep f G hG 0 x₀
    have hmem : coordMaxVal f G hG 1 x' ∈ ({0, 1} : Finset ℝ) :=
      hG_eq 1 ▸ coordMaxVal_mem f G hG 1 x'
    have hge := le_f_update_coordMaxVal f G hG 1 x' 1 (by simp [hG_eq])
    dsimp [f] at hge
    simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] at hge
    have hval : coordMaxVal f G hG 1 x' = 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h0 | h1
      · linarith
      · exact h1
    change coordMaxStep f G hG 1 x' = fun _ ↦ 1
    ext p
    fin_cases p
    · rw [coordMaxStep_apply_ne f G hG 1 x' (by decide)]
      simp [x', hstep0]
    · change coordMaxStep f G hG 1 x' 1 = 1
      rw [coordMaxStep_apply_self, hval]
  have hx1 : coordMaxIter f G hG x₀ 1 = fun _ ↦ 1 := by
    change coordMaxSweep f G hG x₀ = fun _ ↦ 1
    rw [coordMaxSweep_def, Fin.foldl_succ, Fin.foldl_succ, Fin.foldl_zero]
    exact hstep1
  have hlt : f (coordMaxIter f G hG x₀ 1) < f x₀ := by
    rw [hx1]
    dsimp [f, x₀]
    norm_num
  have hbest : coordBestVal f G hG x₀ 1 = f x₀ := by
    rw [coordBestVal_eq_max f G hG x₀ 1]
    exact max_eq_left hlt.le
  have harg : coordBestArg f G hG x₀ 1 = x₀ := by
    have hfa : f (coordBestArg f G hG x₀ 1) = f x₀ :=
      (f_coordBestArg_eq_coordBestVal f G hG x₀ 1).trans hbest
    have hmem_τ :=
      (Classical.choose_spec
        (Finset.exists_mem_eq_sup' (Finset.nonempty_range_add_one (n := 1))
          (fun τ ↦ f (coordMaxIter f G hG x₀ τ)))).1
    set τ := Classical.choose
      (Finset.exists_mem_eq_sup' (Finset.nonempty_range_add_one (n := 1))
        (fun τ ↦ f (coordMaxIter f G hG x₀ τ)))
    have hτ_eq : τ = 0 := by
      have hle1 : τ ≤ 1 := Finset.mem_range_succ_iff.mp hmem_τ
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · exact h0
      · exfalso
        have hch : Classical.choose
            (Finset.exists_mem_eq_sup' (Finset.nonempty_range_add_one (n := 1))
              (fun τ ↦ f (coordMaxIter f G hG x₀ τ))) = 1 := h1
        rw [coordBestArg_def, hch] at hfa
        exact hlt.ne hfa
    rw [coordBestArg_def]
    change coordMaxIter f G hG x₀ τ = x₀
    rw [hτ_eq, coordMaxIter_zero]
  exact ⟨hx1, hlt, hbest, harg⟩

/-- Coupled 2D grid witness showing cyclic coordinate maximization can get permanently trapped at
a strict coordinatewise optimum strictly below the global grid maximum: for
`f(x) = 3 x₀ x₁ - x₀ - x₁` on `{0, 1}²`, starting at `(0, 0)` stays fixed at `(0, 0)` with value
`0`, strictly below `f(1, 1) = 1`. -/
private theorem coordMaxIter_strict_suboptimal_witness :
    let G : Fin 2 → Finset ℝ := fun _ ↦ uniformIntervalGrid 0 1 2
    let hG : ∀ p, (G p).Nonempty := fun _ ↦ uniformIntervalGrid_nonempty 0 1 2
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ 3 * x 0 * x 1 - x 0 - x 1
    let x₀ : Fin 2 → ℝ := fun _ ↦ 0
    let xStar : Fin 2 → ℝ := fun _ ↦ 1
    IsStrictCoordMax f G x₀ ∧
      (∀ t, coordMaxIter f G hG x₀ t = x₀) ∧
      (∀ t, coordBestVal f G hG x₀ t = f x₀) ∧
      (∀ p, xStar p ∈ G p) ∧
      (∀ t, coordBestVal f G hG x₀ t < f xStar) := by
  intro G hG f x₀ xStar
  have hG_eq : ∀ p, G p = ({0, 1} : Finset ℝ) := fun _ ↦ uniformIntervalGrid_two_zero_one
  have hstrict : IsStrictCoordMax f G x₀ := by
    refine ⟨fun p ↦ by simp [hG_eq, x₀], fun p y hy hne ↦ ?_⟩
    rw [hG_eq p] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact (hne rfl).elim
    · dsimp [f, x₀]
      fin_cases p <;> simp [Function.update_self]
  have hiter : ∀ t, coordMaxIter f G hG x₀ t = x₀ := hstrict.coordMaxIter_eq hG
  have hbest : ∀ t, coordBestVal f G hG x₀ t = f x₀ := by
    intro t
    rw [coordBestVal_def]
    exact Finset.sup'_eq_of_forall Finset.nonempty_range_add_one _ fun τ _ ↦ by rw [hiter τ]
  have hxStar : ∀ p, xStar p ∈ G p := fun p ↦ by simp [hG_eq, xStar]
  have hgap : ∀ t, coordBestVal f G hG x₀ t < f xStar := by
    intro t
    rw [hbest t]
    dsimp [f, x₀, xStar]
    norm_num
  exact ⟨hstrict, hiter, hbest, hxStar, hgap⟩

end Witnesses

end PaperLib.Optimization
