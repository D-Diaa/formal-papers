module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Growth and Bounded Space-Time Regularity Classes

This module defines polynomial-growth and bounded regularity classes (`C_p^k`, `C_b^k`,
`C_p^{l,k}`, `C_b^{l,k}`) for functions on `EuclideanSpace ℝ (Fin d)` and on space-time
cylinders `[0, T] × ℝ^d`, together with their mixed time-space derivatives, basic inclusions,
projection properties, vector-space closure properties, and concrete non-constant witnesses.

## Main Definitions

- `MeasureTheory.HasPolyGrowth`, `MeasureTheory.HasPolyGrowthUnifOn`: polynomial growth bounds
  on `ℝ^d` and uniformly on `[0, T] × ℝ^d`.
- `MeasureTheory.IsPolyGrowthContDiff`, `MeasureTheory.IsBoundedContDiff`: spatial `C_p^k` and
  `C_b^k` regularity classes.
- `MeasureTheory.spaceTimeMixedDeriv`: mixed time-space derivative of order `(a, b)` using the
  iterated derivative within `[0, T]` in time and the iterated Fréchet derivative in space.
- `MeasureTheory.IsPolyGrowthSpaceTime`, `MeasureTheory.IsBoundedSpaceTime`: space-time
  `C_p^{l,k}` and `C_b^{l,k}` regularity classes on `[0, T] × ℝ^d`.

## Main Results

- Agreement of `spaceTimeMixedDeriv` with unconstrained time derivatives on `(0, T)`
  (`spaceTimeMixedDeriv_eq_iteratedDeriv_of_mem_Ioo`).
- Closure under constants, addition, and scalar multiplication for `HasPolyGrowth`,
  `HasPolyGrowthUnifOn`, `IsBoundedContDiff`, and `IsPolyGrowthContDiff`.
- Inclusions `C_b^k ⊆ C_p^k` (`IsBoundedContDiff.isPolyGrowthContDiff`) and
  `C_b^{l,k} ⊆ C_p^{l,k}` (`IsBoundedSpaceTime.isPolyGrowthSpaceTime`), projections
  (`IsPolyGrowthSpaceTime.contDiff_spatial`, `IsPolyGrowthSpaceTime.contDiffOn_time`,
  `IsPolyGrowthSpaceTime.continuousOn`), and order monotonicity (`IsPolyGrowthSpaceTime.mono`).
- Constant and non-constant witnesses (`isBoundedSpaceTime_const`, `isPolyGrowthSpaceTime_const`,
  `isPolyGrowthContDiff_half_norm_sq`, `isPolyGrowthSpaceTime_of_spatial`).

All results are proved under standard Lean axioms.
-/

public section

namespace MeasureTheory

/-! ### Private Algebraic Helper -/

private lemma one_add_pow_le_two_mul_one_add_pow {r : ℝ} (hr : 0 ≤ r) {p q : ℕ} (hpq : p ≤ q) :
    1 + r ^ p ≤ 2 * (1 + r ^ q) := by
  by_cases hr1 : r ≤ 1
  · have h1 : r ^ p ≤ 1 := pow_le_one₀ hr hr1
    have h2 : 0 ≤ r ^ q := pow_nonneg hr q
    linarith
  · push Not at hr1
    have h1 : r ^ p ≤ r ^ q := pow_le_pow_right₀ hr1.le hpq
    have h2 : 0 ≤ r ^ q := pow_nonneg hr q
    linarith

/-! ### Section 1: Polynomial-Growth and Bounded Regularity Classes -/

/-- A function `f : EuclideanSpace ℝ (Fin d) → F` has polynomial growth if there exist `C ≥ 0`
and `q : ℕ` such that `‖f x‖ ≤ C * (1 + ‖x‖ ^ q)` for all `x`. -/
def HasPolyGrowth {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    (f : EuclideanSpace ℝ (Fin d) → F) : Prop :=
  ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖ ^ q)

/-- Definitional unfolding of `HasPolyGrowth`. -/
theorem hasPolyGrowth_def {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    (f : EuclideanSpace ℝ (Fin d) → F) :
    HasPolyGrowth f = ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖ ^ q) := by
  unfold HasPolyGrowth
  rfl

/-- Characterization of `HasPolyGrowth`. -/
@[simp]
theorem hasPolyGrowth_iff {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ (Fin d) → F} :
    HasPolyGrowth f ↔ ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖ ^ q) :=
  Iff.rfl

/-- A space-time function `f : ℝ → EuclideanSpace ℝ (Fin d) → F` has uniform polynomial growth
on `[0, T] × ℝ^d` if there exist `C ≥ 0` and `q : ℕ` such that `‖f t x‖ ≤ C * (1 + ‖x‖ ^ q)`
for all `t ∈ Set.Icc 0 T` and all `x`. -/
def HasPolyGrowthUnifOn {d : ℕ} {F : Type*} [NormedAddCommGroup F] (T : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → F) : Prop :=
  ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ t ∈ Set.Icc 0 T, ∀ x, ‖f t x‖ ≤ C * (1 + ‖x‖ ^ q)

/-- Definitional unfolding of `HasPolyGrowthUnifOn`. -/
theorem hasPolyGrowthUnifOn_def {d : ℕ} {F : Type*} [NormedAddCommGroup F] (T : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → F) :
    HasPolyGrowthUnifOn T f =
      ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ t ∈ Set.Icc 0 T, ∀ x, ‖f t x‖ ≤ C * (1 + ‖x‖ ^ q) := by
  unfold HasPolyGrowthUnifOn
  rfl

/-- Characterization of `HasPolyGrowthUnifOn`. -/
@[simp]
theorem hasPolyGrowthUnifOn_iff {d : ℕ} {F : Type*} [NormedAddCommGroup F] {T : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → F} :
    HasPolyGrowthUnifOn T f ↔
      ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ t ∈ Set.Icc 0 T, ∀ x, ‖f t x‖ ≤ C * (1 + ‖x‖ ^ q) :=
  Iff.rfl

/-- Spatial regularity class `C_p^k`: `f` is `k`-times continuously differentiable and every
iterated Fréchet derivative of order `j ≤ k` has polynomial growth. -/
def IsPolyGrowthContDiff {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (f : EuclideanSpace ℝ (Fin d) → F) : Prop :=
  ContDiff ℝ k f ∧ ∀ j ≤ k, HasPolyGrowth (iteratedFDeriv ℝ j f)

/-- Definitional unfolding of `IsPolyGrowthContDiff`. -/
theorem isPolyGrowthContDiff_def {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (f : EuclideanSpace ℝ (Fin d) → F) :
    IsPolyGrowthContDiff k f =
      (ContDiff ℝ k f ∧ ∀ j ≤ k, HasPolyGrowth (iteratedFDeriv ℝ j f)) := by
  unfold IsPolyGrowthContDiff
  rfl

/-- Characterization of `IsPolyGrowthContDiff`. -/
@[simp]
theorem isPolyGrowthContDiff_iff {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {f : EuclideanSpace ℝ (Fin d) → F} :
    IsPolyGrowthContDiff k f ↔
      ContDiff ℝ k f ∧ ∀ j ≤ k, HasPolyGrowth (iteratedFDeriv ℝ j f) :=
  Iff.rfl

/-- Spatial regularity class `C_b^k`: `f` is `k`-times continuously differentiable and every
iterated Fréchet derivative of order `j ≤ k` is globally bounded. -/
def IsBoundedContDiff {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (f : EuclideanSpace ℝ (Fin d) → F) : Prop :=
  ContDiff ℝ k f ∧ ∀ j ≤ k, ∃ C ≥ 0, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ C

/-- Definitional unfolding of `IsBoundedContDiff`. -/
theorem isBoundedContDiff_def {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (f : EuclideanSpace ℝ (Fin d) → F) :
    IsBoundedContDiff k f =
      (ContDiff ℝ k f ∧ ∀ j ≤ k, ∃ C ≥ 0, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ C) := by
  unfold IsBoundedContDiff
  rfl

/-- Characterization of `IsBoundedContDiff`. -/
@[simp]
theorem isBoundedContDiff_iff {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {f : EuclideanSpace ℝ (Fin d) → F} :
    IsBoundedContDiff k f ↔
      ContDiff ℝ k f ∧ ∀ j ≤ k, ∃ C ≥ 0, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ C :=
  Iff.rfl

/-- Mixed time-space derivative of order `(a, b)` on `[0, T] × ℝ^d`, obtained by taking the `a`-th
iterated time derivative within `[0, T]` at `t` followed by the `b`-th spatial iterated Fréchet
derivative at `x`. -/
noncomputable def spaceTimeMixedDeriv {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : ℝ) (a b : ℕ) (f : ℝ → EuclideanSpace ℝ (Fin d) → F) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ContinuousMultilinearMap ℝ (fun _ : Fin b ↦ EuclideanSpace ℝ (Fin d)) F :=
  iteratedFDeriv ℝ b (fun y ↦ iteratedDerivWithin a (fun s ↦ f s y) (Set.Icc 0 T) t) x

/-- Definitional unfolding of `spaceTimeMixedDeriv`. -/
theorem spaceTimeMixedDeriv_def {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : ℝ) (a b : ℕ) (f : ℝ → EuclideanSpace ℝ (Fin d) → F) :
    spaceTimeMixedDeriv T a b f = fun t x ↦
      iteratedFDeriv ℝ b (fun y ↦ iteratedDerivWithin a (fun s ↦ f s y) (Set.Icc 0 T) t) x := by
  unfold spaceTimeMixedDeriv
  rfl

/-- Pointwise evaluation of `spaceTimeMixedDeriv`. -/
@[simp]
theorem spaceTimeMixedDeriv_apply {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : ℝ) (a b : ℕ) (f : ℝ → EuclideanSpace ℝ (Fin d) → F) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    spaceTimeMixedDeriv T a b f t x =
      iteratedFDeriv ℝ b (fun y ↦ iteratedDerivWithin a (fun s ↦ f s y) (Set.Icc 0 T) t) x := by
  unfold spaceTimeMixedDeriv
  rfl

/-- On the open time interval `(0, T)`, `spaceTimeMixedDeriv` coincides with the unconstrained
iterated time derivative followed by the spatial iterated Fréchet derivative. -/
theorem spaceTimeMixedDeriv_eq_iteratedDeriv_of_mem_Ioo {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {a b : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → F} {t : ℝ} (ht : t ∈ Set.Ioo 0 T)
    (x : EuclideanSpace ℝ (Fin d)) :
    spaceTimeMixedDeriv T a b f t x =
      iteratedFDeriv ℝ b (fun y ↦ iteratedDeriv a (fun s ↦ f s y) t) x := by
  have hfun : (fun y ↦ iteratedDerivWithin a (fun s ↦ f s y) (Set.Icc 0 T) t) =
      fun y ↦ iteratedDeriv a (fun s ↦ f s y) t := by
    ext y
    have hs : Set.Icc 0 T =ᶠ[nhds t] Set.univ :=
      Filter.eventuallyEqSet_univ.mpr (Icc_mem_nhds ht.1 ht.2)
    rw [← iteratedDerivWithin_univ, iteratedDerivWithin_eq_equiv_comp,
      iteratedDerivWithin_eq_equiv_comp, Function.comp_apply, Function.comp_apply,
      iteratedFDerivWithin_congr_set hs a]
  rw [spaceTimeMixedDeriv_apply, hfun]

/-- Space-time regularity class `C_p^{l,k}` on `[0, T] × ℝ^d`: for every `a ≤ l` and
`t ∈ [0, T]`, the `a`-th time derivative within `[0, T]` is spatially `C^k`; for every `b ≤ k`
and `x ∈ ℝ^d`, the `b`-th spatial Fréchet derivative is temporally `C^l` on `[0, T]`; and every
mixed derivative `spaceTimeMixedDeriv T a b f` with `a ≤ l` and `b ≤ k` is jointly continuous on
`[0, T] × ℝ^d` with uniform polynomial growth. -/
def IsPolyGrowthSpaceTime {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : ℝ) (l k : ℕ) (f : ℝ → EuclideanSpace ℝ (Fin d) → F) : Prop :=
  (∀ a ≤ l, ∀ t ∈ Set.Icc 0 T,
    ContDiff ℝ k (fun y ↦ iteratedDerivWithin a (fun s ↦ f s y) (Set.Icc 0 T) t)) ∧
  (∀ b ≤ k, ∀ x, ContDiffOn ℝ l (fun t ↦ iteratedFDeriv ℝ b (f t) x) (Set.Icc 0 T)) ∧
  (∀ a ≤ l, ∀ b ≤ k,
    ContinuousOn (Function.uncurry (spaceTimeMixedDeriv T a b f)) (Set.Icc 0 T ×ˢ Set.univ)) ∧
  (∀ a ≤ l, ∀ b ≤ k, HasPolyGrowthUnifOn T (spaceTimeMixedDeriv T a b f))

/-- Definitional unfolding of `IsPolyGrowthSpaceTime`. -/
theorem isPolyGrowthSpaceTime_def {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : ℝ) (l k : ℕ) (f : ℝ → EuclideanSpace ℝ (Fin d) → F) :
    IsPolyGrowthSpaceTime T l k f =
      ((∀ a ≤ l, ∀ t ∈ Set.Icc 0 T,
          ContDiff ℝ k (fun y ↦ iteratedDerivWithin a (fun s ↦ f s y) (Set.Icc 0 T) t)) ∧
        (∀ b ≤ k, ∀ x, ContDiffOn ℝ l (fun t ↦ iteratedFDeriv ℝ b (f t) x) (Set.Icc 0 T)) ∧
        (∀ a ≤ l, ∀ b ≤ k,
          ContinuousOn (Function.uncurry (spaceTimeMixedDeriv T a b f))
            (Set.Icc 0 T ×ˢ Set.univ)) ∧
        (∀ a ≤ l, ∀ b ≤ k, HasPolyGrowthUnifOn T (spaceTimeMixedDeriv T a b f))) := by
  unfold IsPolyGrowthSpaceTime
  rfl

/-- Characterization of `IsPolyGrowthSpaceTime`. -/
@[simp]
theorem isPolyGrowthSpaceTime_iff {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} {l k : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d) → F} :
    IsPolyGrowthSpaceTime T l k f ↔
      (∀ a ≤ l, ∀ t ∈ Set.Icc 0 T,
        ContDiff ℝ k (fun y ↦ iteratedDerivWithin a (fun s ↦ f s y) (Set.Icc 0 T) t)) ∧
      (∀ b ≤ k, ∀ x, ContDiffOn ℝ l (fun t ↦ iteratedFDeriv ℝ b (f t) x) (Set.Icc 0 T)) ∧
      (∀ a ≤ l, ∀ b ≤ k,
        ContinuousOn (Function.uncurry (spaceTimeMixedDeriv T a b f)) (Set.Icc 0 T ×ˢ Set.univ)) ∧
      (∀ a ≤ l, ∀ b ≤ k, HasPolyGrowthUnifOn T (spaceTimeMixedDeriv T a b f)) :=
  Iff.rfl

/-- Space-time regularity class `C_b^{l,k}` on `[0, T] × ℝ^d`: for every `a ≤ l` and
`t ∈ [0, T]`, the `a`-th time derivative within `[0, T]` is spatially `C^k`; for every `b ≤ k`
and `x ∈ ℝ^d`, the `b`-th spatial Fréchet derivative is temporally `C^l` on `[0, T]`; and every
mixed derivative `spaceTimeMixedDeriv T a b f` with `a ≤ l` and `b ≤ k` is jointly continuous and
uniformly bounded on `[0, T] × ℝ^d`. -/
def IsBoundedSpaceTime {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : ℝ) (l k : ℕ) (f : ℝ → EuclideanSpace ℝ (Fin d) → F) : Prop :=
  (∀ a ≤ l, ∀ t ∈ Set.Icc 0 T,
    ContDiff ℝ k (fun y ↦ iteratedDerivWithin a (fun s ↦ f s y) (Set.Icc 0 T) t)) ∧
  (∀ b ≤ k, ∀ x, ContDiffOn ℝ l (fun t ↦ iteratedFDeriv ℝ b (f t) x) (Set.Icc 0 T)) ∧
  (∀ a ≤ l, ∀ b ≤ k,
    ContinuousOn (Function.uncurry (spaceTimeMixedDeriv T a b f)) (Set.Icc 0 T ×ˢ Set.univ)) ∧
  (∀ a ≤ l, ∀ b ≤ k,
    ∃ C ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ x, ‖spaceTimeMixedDeriv T a b f t x‖ ≤ C)

/-- Definitional unfolding of `IsBoundedSpaceTime`. -/
theorem isBoundedSpaceTime_def {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : ℝ) (l k : ℕ) (f : ℝ → EuclideanSpace ℝ (Fin d) → F) :
    IsBoundedSpaceTime T l k f =
      ((∀ a ≤ l, ∀ t ∈ Set.Icc 0 T,
          ContDiff ℝ k (fun y ↦ iteratedDerivWithin a (fun s ↦ f s y) (Set.Icc 0 T) t)) ∧
        (∀ b ≤ k, ∀ x, ContDiffOn ℝ l (fun t ↦ iteratedFDeriv ℝ b (f t) x) (Set.Icc 0 T)) ∧
        (∀ a ≤ l, ∀ b ≤ k,
          ContinuousOn (Function.uncurry (spaceTimeMixedDeriv T a b f))
            (Set.Icc 0 T ×ˢ Set.univ)) ∧
        (∀ a ≤ l, ∀ b ≤ k,
          ∃ C ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ x, ‖spaceTimeMixedDeriv T a b f t x‖ ≤ C)) := by
  unfold IsBoundedSpaceTime
  rfl

/-- Characterization of `IsBoundedSpaceTime`. -/
@[simp]
theorem isBoundedSpaceTime_iff {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} {l k : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d) → F} :
    IsBoundedSpaceTime T l k f ↔
      (∀ a ≤ l, ∀ t ∈ Set.Icc 0 T,
        ContDiff ℝ k (fun y ↦ iteratedDerivWithin a (fun s ↦ f s y) (Set.Icc 0 T) t)) ∧
      (∀ b ≤ k, ∀ x, ContDiffOn ℝ l (fun t ↦ iteratedFDeriv ℝ b (f t) x) (Set.Icc 0 T)) ∧
      (∀ a ≤ l, ∀ b ≤ k,
        ContinuousOn (Function.uncurry (spaceTimeMixedDeriv T a b f)) (Set.Icc 0 T ×ˢ Set.univ)) ∧
      (∀ a ≤ l, ∀ b ≤ k,
        ∃ C ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ x, ‖spaceTimeMixedDeriv T a b f t x‖ ≤ C) :=
  Iff.rfl

/-! ### Section 2: Closure Properties of Regularity Classes -/

/-- A globally bounded function has polynomial growth (with exponent `0`). -/
theorem HasPolyGrowth.of_bounded {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ∃ C ≥ 0, ∀ x, ‖f x‖ ≤ C) :
    HasPolyGrowth f := by
  rcases hf with ⟨C, hC, hbound⟩
  refine ⟨C, 0, hC, fun x ↦ ?_⟩
  have hx : ‖f x‖ ≤ C := hbound x
  simpa using hx.trans (by linarith)

/-- Every constant function has polynomial growth. -/
theorem hasPolyGrowth_const {d : ℕ} {F : Type*} [NormedAddCommGroup F] (c : F) :
    HasPolyGrowth (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) :=
  HasPolyGrowth.of_bounded ⟨‖c‖, norm_nonneg c, fun _ ↦ le_rfl⟩

/-- The zero function has polynomial growth. -/
theorem hasPolyGrowth_zero {d : ℕ} {F : Type*} [NormedAddCommGroup F] :
    HasPolyGrowth (0 : EuclideanSpace ℝ (Fin d) → F) :=
  hasPolyGrowth_const 0

/-- Polynomial growth is preserved under negation. -/
theorem HasPolyGrowth.neg {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : HasPolyGrowth f) :
    HasPolyGrowth (-f) := by
  rcases hf with ⟨C, q, hC, hbound⟩
  exact ⟨C, q, hC, fun x ↦ by simpa [Pi.neg_apply, norm_neg] using hbound x⟩

/-- Polynomial growth is preserved under pointwise comparison of norms. -/
theorem HasPolyGrowth.mono_norm {d : ℕ} {F G : Type*}
    [NormedAddCommGroup F] [NormedAddCommGroup G]
    {f : EuclideanSpace ℝ (Fin d) → F} {g : EuclideanSpace ℝ (Fin d) → G}
    (hf : HasPolyGrowth f) (hfg : ∀ x, ‖g x‖ ≤ ‖f x‖) :
    HasPolyGrowth g := by
  rcases hf with ⟨C, q, hC, hbound⟩
  exact ⟨C, q, hC, fun x ↦ (hfg x).trans (hbound x)⟩

/-- Polynomial growth is preserved under addition. -/
theorem HasPolyGrowth.add {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f g : EuclideanSpace ℝ (Fin d) → F} (hf : HasPolyGrowth f) (hg : HasPolyGrowth g) :
    HasPolyGrowth (f + g) := by
  rcases hf with ⟨C₁, q₁, hC₁, h1⟩
  rcases hg with ⟨C₂, q₂, hC₂, h2⟩
  refine ⟨2 * (C₁ + C₂), max q₁ q₂, by positivity, fun x ↦ ?_⟩
  have hle1 := one_add_pow_le_two_mul_one_add_pow (norm_nonneg x) (le_max_left q₁ q₂)
  have hle2 := one_add_pow_le_two_mul_one_add_pow (norm_nonneg x) (le_max_right q₁ q₂)
  calc
    ‖(f + g) x‖ = ‖f x + g x‖ := rfl
    _ ≤ ‖f x‖ + ‖g x‖ := norm_add_le _ _
    _ ≤ C₁ * (1 + ‖x‖ ^ q₁) + C₂ * (1 + ‖x‖ ^ q₂) := add_le_add (h1 x) (h2 x)
    _ ≤ C₁ * (2 * (1 + ‖x‖ ^ max q₁ q₂)) + C₂ * (2 * (1 + ‖x‖ ^ max q₁ q₂)) := by
      gcongr
    _ = 2 * (C₁ + C₂) * (1 + ‖x‖ ^ max q₁ q₂) := by ring

/-- Polynomial growth is preserved under scalar multiplication. -/
theorem HasPolyGrowth.const_smul {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℝ) {f : EuclideanSpace ℝ (Fin d) → F} (hf : HasPolyGrowth f) :
    HasPolyGrowth (c • f) := by
  rcases hf with ⟨C, q, hC, hbound⟩
  refine ⟨|c| * C, q, by positivity, fun x ↦ ?_⟩
  calc
    ‖(c • f) x‖ = |c| * ‖f x‖ := by simp [Pi.smul_apply, norm_smul]
    _ ≤ |c| * (C * (1 + ‖x‖ ^ q)) := mul_le_mul_of_nonneg_left (hbound x) (abs_nonneg c)
    _ = |c| * C * (1 + ‖x‖ ^ q) := by ring

/-- Uniform boundedness on `[0, T] × ℝ^d` implies uniform polynomial growth on `[0, T] × ℝ^d`. -/
theorem HasPolyGrowthUnifOn.of_bounded {d : ℕ} {F : Type*} [NormedAddCommGroup F] {T : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → F}
    (hf : ∃ C ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ x, ‖f t x‖ ≤ C) :
    HasPolyGrowthUnifOn T f := by
  rcases hf with ⟨C, hC, hbound⟩
  refine ⟨C, 0, hC, fun t ht x ↦ ?_⟩
  have hx := hbound t ht x
  simpa using hx.trans (by linarith)

/-- Every constant space-time function has uniform polynomial growth. -/
theorem hasPolyGrowthUnifOn_const {d : ℕ} {F : Type*} [NormedAddCommGroup F] (T : ℝ) (c : F) :
    HasPolyGrowthUnifOn T (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ c) :=
  HasPolyGrowthUnifOn.of_bounded ⟨‖c‖, norm_nonneg c, fun _ _ _ ↦ le_rfl⟩

/-- The zero space-time function has uniform polynomial growth. -/
theorem hasPolyGrowthUnifOn_zero {d : ℕ} {F : Type*} [NormedAddCommGroup F] (T : ℝ) :
    HasPolyGrowthUnifOn T (0 : ℝ → EuclideanSpace ℝ (Fin d) → F) :=
  hasPolyGrowthUnifOn_const T 0

/-- Uniform polynomial growth is preserved under addition. -/
theorem HasPolyGrowthUnifOn.add {d : ℕ} {F : Type*} [NormedAddCommGroup F] {T : ℝ}
    {f g : ℝ → EuclideanSpace ℝ (Fin d) → F}
    (hf : HasPolyGrowthUnifOn T f) (hg : HasPolyGrowthUnifOn T g) :
    HasPolyGrowthUnifOn T (f + g) := by
  rcases hf with ⟨C₁, q₁, hC₁, h1⟩
  rcases hg with ⟨C₂, q₂, hC₂, h2⟩
  refine ⟨2 * (C₁ + C₂), max q₁ q₂, by positivity, fun t ht x ↦ ?_⟩
  have hle1 := one_add_pow_le_two_mul_one_add_pow (norm_nonneg x) (le_max_left q₁ q₂)
  have hle2 := one_add_pow_le_two_mul_one_add_pow (norm_nonneg x) (le_max_right q₁ q₂)
  calc
    ‖(f + g) t x‖ = ‖f t x + g t x‖ := rfl
    _ ≤ ‖f t x‖ + ‖g t x‖ := norm_add_le _ _
    _ ≤ C₁ * (1 + ‖x‖ ^ q₁) + C₂ * (1 + ‖x‖ ^ q₂) := add_le_add (h1 t ht x) (h2 t ht x)
    _ ≤ C₁ * (2 * (1 + ‖x‖ ^ max q₁ q₂)) + C₂ * (2 * (1 + ‖x‖ ^ max q₁ q₂)) := by
      gcongr
    _ = 2 * (C₁ + C₂) * (1 + ‖x‖ ^ max q₁ q₂) := by ring

/-- Uniform polynomial growth is preserved under scalar multiplication. -/
theorem HasPolyGrowthUnifOn.const_smul {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} (c : ℝ)
    {f : ℝ → EuclideanSpace ℝ (Fin d) → F} (hf : HasPolyGrowthUnifOn T f) :
    HasPolyGrowthUnifOn T (c • f) := by
  rcases hf with ⟨C, q, hC, hbound⟩
  refine ⟨|c| * C, q, by positivity, fun t ht x ↦ ?_⟩
  calc
    ‖(c • f) t x‖ = |c| * ‖f t x‖ := by simp [Pi.smul_apply, norm_smul]
    _ ≤ |c| * (C * (1 + ‖x‖ ^ q)) := mul_le_mul_of_nonneg_left (hbound t ht x) (abs_nonneg c)
    _ = |c| * C * (1 + ‖x‖ ^ q) := by ring

/-- Every `C_b^k` function belongs to `C_p^k`. -/
theorem IsBoundedContDiff.isPolyGrowthContDiff {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : IsBoundedContDiff k f) :
    IsPolyGrowthContDiff k f :=
  ⟨hf.1, fun j hj ↦ HasPolyGrowth.of_bounded (hf.2 j hj)⟩

/-- Every constant function belongs to `C_b^k`. -/
theorem isBoundedContDiff_const {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (c : F) :
    IsBoundedContDiff k (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) := by
  refine ⟨contDiff_const, fun j _ ↦ ?_⟩
  cases j with
  | zero =>
    refine ⟨‖c‖, norm_nonneg c, fun x ↦ ?_⟩
    simp [iteratedFDeriv_zero_eq_comp]
  | succ n =>
    refine ⟨0, le_rfl, fun x ↦ ?_⟩
    simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]

/-- The zero function belongs to `C_b^k`. -/
theorem isBoundedContDiff_zero {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) :
    IsBoundedContDiff k (0 : EuclideanSpace ℝ (Fin d) → F) :=
  isBoundedContDiff_const k 0

/-- Every constant function belongs to `C_p^k`. -/
theorem isPolyGrowthContDiff_const {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (c : F) :
    IsPolyGrowthContDiff k (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) :=
  (isBoundedContDiff_const k c).isPolyGrowthContDiff

/-- The zero function belongs to `C_p^k`. -/
theorem isPolyGrowthContDiff_zero {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) :
    IsPolyGrowthContDiff k (0 : EuclideanSpace ℝ (Fin d) → F) :=
  isPolyGrowthContDiff_const k 0

/-- `C_b^k` is closed under addition. -/
theorem IsBoundedContDiff.add {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → F}
    (hf : IsBoundedContDiff k f) (hg : IsBoundedContDiff k g) :
    IsBoundedContDiff k (f + g) := by
  refine ⟨hf.1.add hg.1, fun j hj ↦ ?_⟩
  rcases hf.2 j hj with ⟨C₁, hC₁, h1⟩
  rcases hg.2 j hj with ⟨C₂, hC₂, h2⟩
  refine ⟨C₁ + C₂, by positivity, fun x ↦ ?_⟩
  have hle : (j : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast hj
  have hadd : iteratedFDeriv ℝ j (f + g) x =
      iteratedFDeriv ℝ j f x + iteratedFDeriv ℝ j g x :=
    iteratedFDeriv_add_apply (hf.1.of_le hle).contDiffAt (hg.1.of_le hle).contDiffAt
  rw [hadd]
  exact (norm_add_le _ _).trans (add_le_add (h1 x) (h2 x))

/-- `C_b^k` is closed under scalar multiplication. -/
theorem IsBoundedContDiff.const_smul {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} (c : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : IsBoundedContDiff k f) :
    IsBoundedContDiff k (c • f) := by
  refine ⟨hf.1.const_smul c, fun j hj ↦ ?_⟩
  rcases hf.2 j hj with ⟨C, hC, hbound⟩
  refine ⟨|c| * C, by positivity, fun x ↦ ?_⟩
  have hle : (j : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast hj
  have hsmul : iteratedFDeriv ℝ j (c • f) x = c • iteratedFDeriv ℝ j f x :=
    iteratedFDeriv_const_smul_apply (hf.1.of_le hle).contDiffAt
  rw [hsmul, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hbound x) (abs_nonneg c)

/-- `C_p^k` is closed under addition. -/
theorem IsPolyGrowthContDiff.add {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → F}
    (hf : IsPolyGrowthContDiff k f) (hg : IsPolyGrowthContDiff k g) :
    IsPolyGrowthContDiff k (f + g) := by
  refine ⟨hf.1.add hg.1, fun j hj ↦ ?_⟩
  have hle : (j : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast hj
  have hEq : iteratedFDeriv ℝ j (f + g) = iteratedFDeriv ℝ j f + iteratedFDeriv ℝ j g := by
    ext x v
    have hadd : iteratedFDeriv ℝ j (f + g) x =
        iteratedFDeriv ℝ j f x + iteratedFDeriv ℝ j g x :=
      iteratedFDeriv_add_apply (hf.1.of_le hle).contDiffAt (hg.1.of_le hle).contDiffAt
    simp [hadd]
  rw [hEq]
  exact (hf.2 j hj).add (hg.2 j hj)

/-- `C_p^k` is closed under scalar multiplication. -/
theorem IsPolyGrowthContDiff.const_smul {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} (c : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : IsPolyGrowthContDiff k f) :
    IsPolyGrowthContDiff k (c • f) := by
  refine ⟨hf.1.const_smul c, fun j hj ↦ ?_⟩
  have hle : (j : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast hj
  have hEq : iteratedFDeriv ℝ j (c • f) = c • iteratedFDeriv ℝ j f := by
    ext x v
    have hsmul : iteratedFDeriv ℝ j (c • f) x = c • iteratedFDeriv ℝ j f x :=
      iteratedFDeriv_const_smul_apply (hf.1.of_le hle).contDiffAt
    simp [hsmul]
  rw [hEq]
  exact (hf.2 j hj).const_smul c

/-- Every `C_b^{l,k}` space-time function belongs to `C_p^{l,k}`. -/
theorem IsBoundedSpaceTime.isPolyGrowthSpaceTime {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {l k : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → F} (hf : IsBoundedSpaceTime T l k f) :
    IsPolyGrowthSpaceTime T l k f :=
  ⟨hf.1, hf.2.1, hf.2.2.1, fun a ha b hb ↦ HasPolyGrowthUnifOn.of_bounded (hf.2.2.2 a ha b hb)⟩

/-- Every `C_p^{l,k}` function is spatially `C^k` at each `t ∈ [0, T]`. -/
theorem IsPolyGrowthSpaceTime.contDiff_spatial {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {l k : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → F} (hf : IsPolyGrowthSpaceTime T l k f) :
    ∀ t ∈ Set.Icc 0 T, ContDiff ℝ k (f t) := by
  intro t ht
  simpa [iteratedDerivWithin_zero] using hf.1 0 (Nat.zero_le l) t ht

/-- Every `C_p^{l,k}` function is temporally `C^l` on `[0, T]` at each spatial point `x`. -/
theorem IsPolyGrowthSpaceTime.contDiffOn_time {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {l k : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → F} (hf : IsPolyGrowthSpaceTime T l k f) :
    ∀ x, ContDiffOn ℝ l (fun t ↦ f t x) (Set.Icc 0 T) := by
  intro x
  have h0 : ContDiffOn ℝ l (fun t ↦ iteratedFDeriv ℝ 0 (f t) x) (Set.Icc 0 T) :=
    hf.2.1 0 (Nat.zero_le k) x
  have hcomp :
      (fun t ↦ f t x) =
        (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin d)) F) ∘
          (fun t ↦ iteratedFDeriv ℝ 0 (f t) x) := by
    ext t
    simp [iteratedFDeriv_zero_eq_comp]
  rw [hcomp]
  exact (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin d)) F).toLinearIsometry
    |>.toContinuousLinearMap.contDiff.comp_contDiffOn h0

/-- Every `C_p^{l,k}` function is jointly continuous on `[0, T] × ℝ^d`. -/
theorem IsPolyGrowthSpaceTime.continuousOn {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {l k : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → F} (hf : IsPolyGrowthSpaceTime T l k f) :
    ContinuousOn (Function.uncurry f) (Set.Icc 0 T ×ˢ Set.univ) := by
  have h0 := hf.2.2.1 0 (Nat.zero_le l) 0 (Nat.zero_le k)
  have hcomp :
      Function.uncurry f =
        (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin d)) F) ∘
          Function.uncurry (spaceTimeMixedDeriv T 0 0 f) := by
    ext ⟨t, x⟩
    simp [spaceTimeMixedDeriv_apply, iteratedDerivWithin_zero, iteratedFDeriv_zero_eq_comp]
  rw [hcomp]
  exact (continuousMultilinearCurryFin0 ℝ
    (EuclideanSpace ℝ (Fin d)) F).continuous.comp_continuousOn h0

/-- Monotonicity of `C_p^{l,k}` in the temporal and spatial differentiability orders. -/
theorem IsPolyGrowthSpaceTime.mono {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {l l' k k' : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → F} (hf : IsPolyGrowthSpaceTime T l k f)
    (hl : l' ≤ l) (hk : k' ≤ k) :
    IsPolyGrowthSpaceTime T l' k' f := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha t ht
    exact (hf.1 a (ha.trans hl) t ht).of_le (by exact_mod_cast hk)
  · intro b hb x
    exact (hf.2.1 b (hb.trans hk) x).of_le (by exact_mod_cast hl)
  · intro a ha b hb
    exact hf.2.2.1 a (ha.trans hl) b (hb.trans hk)
  · intro a ha b hb
    exact hf.2.2.2 a (ha.trans hl) b (hb.trans hk)

/-- Every constant space-time function belongs to `C_b^{l,k}`. -/
theorem isBoundedSpaceTime_const {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : ℝ) (l k : ℕ) (c : F) :
    IsBoundedSpaceTime T l k (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ c) := by
  refine ⟨fun _ _ _ _ ↦ contDiff_const, fun _ _ _ ↦ contDiffOn_const, ?_, ?_⟩
  · intro a _ b _
    cases a with
    | zero =>
      cases b with
      | zero =>
        have hEq :
            Function.uncurry
              (spaceTimeMixedDeriv T 0 0 (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ c)) =
              fun _ ↦ (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin d)) F).symm c := by
          ext ⟨t, x⟩ v
          simp [spaceTimeMixedDeriv_apply, iteratedDerivWithin_zero, iteratedFDeriv_zero_eq_comp]
        rw [hEq]
        exact continuousOn_const
      | succ m =>
        have hEq :
            Function.uncurry
              (spaceTimeMixedDeriv T 0 (m + 1) (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ c)) =
              fun _ ↦ 0 := by
          ext ⟨t, x⟩ v
          simp [spaceTimeMixedDeriv_apply, iteratedDerivWithin_zero,
            iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
        rw [hEq]
        exact continuousOn_const
    | succ n =>
      have hEq :
          Function.uncurry
            (spaceTimeMixedDeriv T (n + 1) b (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ c)) =
            fun _ ↦ 0 := by
        ext ⟨t, x⟩ v
        have h0 :
            (fun _ : EuclideanSpace ℝ (Fin d) ↦
              iteratedDerivWithin (n + 1) (fun _ : ℝ ↦ c) (Set.Icc 0 T) t) =
              fun _ ↦ (0 : F) := by
          ext y
          simp [iteratedDerivWithin_const]
        rw [Function.uncurry_apply_pair, spaceTimeMixedDeriv_apply, h0]
        cases b with
        | zero => simp
        | succ m => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
      rw [hEq]
      exact continuousOn_const
  · intro a _ b _
    cases a with
    | zero =>
      cases b with
      | zero =>
        refine ⟨‖c‖, norm_nonneg c, fun _ _ _ ↦ ?_⟩
        simp [spaceTimeMixedDeriv_apply, iteratedDerivWithin_zero, iteratedFDeriv_zero_eq_comp]
      | succ m =>
        refine ⟨0, le_rfl, fun _ _ _ ↦ ?_⟩
        simp [spaceTimeMixedDeriv_apply, iteratedDerivWithin_zero,
          iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
    | succ n =>
      refine ⟨0, le_rfl, fun t _ x ↦ ?_⟩
      have h0 :
          (fun _ : EuclideanSpace ℝ (Fin d) ↦
            iteratedDerivWithin (n + 1) (fun _ : ℝ ↦ c) (Set.Icc 0 T) t) =
            fun _ ↦ (0 : F) := by
        ext y
        simp [iteratedDerivWithin_const]
      rw [spaceTimeMixedDeriv_apply, h0]
      cases b with
      | zero => simp
      | succ m => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]

/-- Every constant space-time function belongs to `C_p^{l,k}`. -/
theorem isPolyGrowthSpaceTime_const {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : ℝ) (l k : ℕ) (c : F) :
    IsPolyGrowthSpaceTime T l k (fun _ (_ : EuclideanSpace ℝ (Fin d)) ↦ c) :=
  (isBoundedSpaceTime_const T l k c).isPolyGrowthSpaceTime

/-- The quadratic potential `x ↦ (1 / 2) * ‖x‖ ^ 2` belongs to `C_p^k` for every `k : ℕ`,
providing a concrete non-constant, unbounded spatial witness. -/
theorem isPolyGrowthContDiff_half_norm_sq {d : ℕ} (k : ℕ) :
    IsPolyGrowthContDiff k (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x‖ ^ 2
  have hsq : IsPolyGrowthContDiff k q := by
    refine ⟨contDiff_norm_sq ℝ, fun j _ ↦ ?_⟩
    match j with
    | 0 =>
      refine ⟨1, 2, zero_le_one, fun x ↦ ?_⟩
      rw [norm_iteratedFDeriv_zero]
      have hnn : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
      rw [Real.norm_of_nonneg hnn]
      linarith
    | 1 =>
      refine ⟨2, 1, by positivity, fun x ↦ ?_⟩
      rw [norm_iteratedFDeriv_one, fderiv_norm_sq_apply, two_smul]
      have hinner : ‖innerSL ℝ x‖ ≤ ‖x‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun v ↦ ?_
        simpa [Real.norm_eq_abs] using abs_real_inner_le_norm x v
      have hadd : ‖innerSL ℝ x + innerSL ℝ x‖ ≤ ‖innerSL ℝ x‖ + ‖innerSL ℝ x‖ :=
        norm_add_le _ _
      have h1 : ‖innerSL ℝ x + innerSL ℝ x‖ ≤ 2 * ‖x‖ := by linarith
      simpa [pow_one] using h1.trans (by linarith)
    | 2 =>
      let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
        (2 : ℝ) • innerSL ℝ
      refine HasPolyGrowth.of_bounded ⟨‖L‖, norm_nonneg L, fun x ↦ ?_⟩
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map,
        norm_iteratedFDeriv_one]
      have hfd : fderiv ℝ q = fun y ↦ L y := by
        funext y
        simp [q, L, fderiv_norm_sq_apply, two_smul]
      rw [hfd, L.fderiv]
    | m + 3 =>
      let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
        (2 : ℝ) • innerSL ℝ
      refine HasPolyGrowth.of_bounded ⟨0, le_rfl, fun x ↦ ?_⟩
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map,
        iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map]
      have hfd : fderiv ℝ q = fun y ↦ L y := by
        funext y
        simp [q, L, fderiv_norm_sq_apply, two_smul]
      have hfd2 : fderiv ℝ (fderiv ℝ q) = fun _ ↦ L := by
        rw [hfd]
        funext y
        exact L.fderiv
      rw [hfd2, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply, norm_zero]
  have hEq :
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) = (1 / 2 : ℝ) • q := by
    ext x
    simp [q]
  rw [hEq]
  exact hsq.const_smul (1 / 2 : ℝ)

/-- Lifting any spatial `C_p^k` function `g` to the time-independent space-time function
`(t, x) ↦ g x` yields an element of `C_p^{l,k}` for all `T`, `l`, and `k`. -/
theorem isPolyGrowthSpaceTime_of_spatial {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : ℝ) (l k : ℕ)
    {g : EuclideanSpace ℝ (Fin d) → F} (hg : IsPolyGrowthContDiff k g) :
    IsPolyGrowthSpaceTime T l k (fun _ x ↦ g x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a _ t _
    cases a with
    | zero =>
      simpa [iteratedDerivWithin_zero] using hg.1
    | succ n =>
      have h0 :
          (fun y : EuclideanSpace ℝ (Fin d) ↦
            iteratedDerivWithin (n + 1) (fun _ : ℝ ↦ g y) (Set.Icc 0 T) t) =
            fun _ ↦ (0 : F) := by
        ext y
        simp [iteratedDerivWithin_const]
      rw [h0]
      exact contDiff_const
  · intro b _ x
    exact contDiffOn_const
  · intro a _ b hb
    cases a with
    | zero =>
      have hEq :
          Function.uncurry (spaceTimeMixedDeriv T 0 b (fun _ x ↦ g x)) =
            fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ iteratedFDeriv ℝ b g p.2 := by
        ext ⟨t, x⟩ v
        simp [spaceTimeMixedDeriv_apply, iteratedDerivWithin_zero]
      rw [hEq]
      have hcont : Continuous (iteratedFDeriv ℝ b g) :=
        hg.1.continuous_iteratedFDeriv (by exact_mod_cast hb)
      exact (hcont.comp continuous_snd).continuousOn
    | succ n =>
      have hEq :
          Function.uncurry (spaceTimeMixedDeriv T (n + 1) b (fun _ x ↦ g x)) = fun _ ↦ 0 := by
        ext ⟨t, x⟩ v
        have h0 :
            (fun y : EuclideanSpace ℝ (Fin d) ↦
              iteratedDerivWithin (n + 1) (fun _ : ℝ ↦ g y) (Set.Icc 0 T) t) =
              fun _ ↦ (0 : F) := by
          ext y
          simp [iteratedDerivWithin_const]
        rw [Function.uncurry_apply_pair, spaceTimeMixedDeriv_apply, h0]
        cases b with
        | zero => simp
        | succ m => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
      rw [hEq]
      exact continuousOn_const
  · intro a _ b hb
    cases a with
    | zero =>
      rcases hg.2 b hb with ⟨C, q, hC, hbound⟩
      refine ⟨C, q, hC, fun t _ x ↦ ?_⟩
      simpa [spaceTimeMixedDeriv_apply, iteratedDerivWithin_zero] using hbound x
    | succ n =>
      refine HasPolyGrowthUnifOn.of_bounded ⟨0, le_rfl, fun t _ x ↦ ?_⟩
      have h0 :
          (fun y : EuclideanSpace ℝ (Fin d) ↦
            iteratedDerivWithin (n + 1) (fun _ : ℝ ↦ g y) (Set.Icc 0 T) t) =
            fun _ ↦ (0 : F) := by
        ext y
        simp [iteratedDerivWithin_const]
      rw [spaceTimeMixedDeriv_apply, h0]
      cases b with
      | zero => simp
      | succ m => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]

end MeasureTheory

end
