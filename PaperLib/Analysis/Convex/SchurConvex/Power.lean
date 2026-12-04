/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.SchurConvex.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Power Schur Convexity, Yang's Differential Criterion, and Non-Convex Domain Sharpness

Extending `PaperLib.Analysis.Convex.SchurConvex.Basic` to positive tuples `x ∈ posOrthant n` via
the deformed-logarithm generator `powerSchurGen m`, this module develops Zhen-Hang Yang's unified
theory of Schur `m`-power convex and concave functions for all `m ∈ ℝ`:

1. **Open positive orthant and power Schur generator**: `PaperLib.SchurConvex.posOrthant`,
   `PaperLib.SchurConvex.powerSchurGen`, `PaperLib.SchurConvex.powerSchurRange`, and
   `PaperLib.SchurConvex.powerSchurGenInv`, with derivative `x ^ (m - 1)` on `(0, ∞)` for every
   `m ∈ ℝ`, strict monotonicity, explicit two-sided bijection between `(0, ∞)` and
   `powerSchurRange m`, and preservation of topological interiors under coordinatewise application.
2. **`m`-power convex sets and Schur `m`-power convexity**:
   `PaperLib.SchurConvex.IsMPowerConvexSet`, `PaperLib.SchurConvex.SchurMPowerConvexOn`, and
   `PaperLib.SchurConvex.SchurMPowerConcaveOn`, algebraic closure properties, `m`-power convexity
   of `posOrthant n`, and arithmetic (`m = 1`), geometric (`m = 0`), and harmonic (`m = -1`)
   specializations.
3. **Yang's Schur `m`-power differential criterion**:
   `PaperLib.SchurConvex.schurMPowerConvexOn_iff_deriv_update` and
   `PaperLib.SchurConvex.schurMPowerConcaveOn_iff_deriv_update` for all `m ∈ ℝ`, equivalence with
   the classical power-difference (`m ≠ 0`) and logarithmic-difference (`m = 0`) forms, and ordered
   binary criteria `PaperLib.SchurConvex.schurMPowerConvexOn_posOrthant_fin2_iff` and
   `PaperLib.SchurConvex.schurMPowerConcaveOn_posOrthant_fin2_iff` on `posOrthant 2`.
4. **Sharpness of `m`-power convexity**:
   `PaperLib.SchurConvex.exists_open_pathConnected_not_schurMPowerConvexOn` constructs an explicit
   nonempty, open, path-connected, permutation-invariant subset `U ⊆ posOrthant 2` failing
   `1`-power convexity and a symmetric function `φ` differentiable on `U` with `∂_0 φ = ∂_1 φ`
   everywhere on `U` that fails `SchurMPowerConvexOn 1 U φ`.

## Main declarations

* `PaperLib.SchurConvex.posOrthant`, `PaperLib.SchurConvex.powerSchurGen`,
  `PaperLib.SchurConvex.powerSchurRange`, `PaperLib.SchurConvex.powerSchurGenInv`,
  `PaperLib.SchurConvex.hasDerivAt_powerSchurGen`,
  `PaperLib.SchurConvex.strictMonoOn_powerSchurGen`,
  `PaperLib.SchurConvex.hasDerivAt_powerSchurGenInv`
* `PaperLib.SchurConvex.IsMPowerConvexSet`, `PaperLib.SchurConvex.isMPowerConvexSet_posOrthant`,
  `PaperLib.SchurConvex.SchurMPowerConvexOn`, `PaperLib.SchurConvex.SchurMPowerConcaveOn`,
  `PaperLib.SchurConvex.schurMPowerConvexOn_one_iff`,
  `PaperLib.SchurConvex.schurMPowerConvexOn_zero_iff`,
  `PaperLib.SchurConvex.schurMPowerConvexOn_neg_one_iff`
* `PaperLib.SchurConvex.schurMPowerConvexOn_iff_deriv_update`,
  `PaperLib.SchurConvex.schurMPowerConcaveOn_iff_deriv_update`,
  `PaperLib.SchurConvex.schurMPowerConvexOn_iff_rpow_deriv_update`,
  `PaperLib.SchurConvex.schurMPowerConvexOn_zero_iff_log_deriv_update`,
  `PaperLib.SchurConvex.schurMPowerConvexOn_posOrthant_fin2_iff`,
  `PaperLib.SchurConvex.schurMPowerConcaveOn_posOrthant_fin2_iff`
* `PaperLib.SchurConvex.schurMPowerConvexOn_zero_add_posOrthant_fin2`,
  `PaperLib.SchurConvex.not_schurMPowerConcaveOn_zero_add_posOrthant_fin2`,
  `PaperLib.SchurConvex.exists_open_pathConnected_not_schurMPowerConvexOn`

## References

* A. W. Marshall, I. Olkin, and B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer, 2010, doi:10.1007/978-0-387-68276-1.
* F. Qi, *A Note on Schur-Convexity of Extended Mean Values*, Rocky Mountain J. Math. **35**
  (2005), 1787–1793, doi:10.1216/rmjm/1181069663.
* H.-N. Shi, S.-H. Wu, and F. Qi, *An alternative note on the Schur-convexity of the extended mean
  values*, Math. Inequal. Appl. **9** (2006), 219–224, doi:10.7153/mia-09-22.
* X.-M. Zhang, *Schur-convex functions and isoperimetric inequalities*, Proc. Amer. Math. Soc.
  **126** (1998), 461–470, doi:10.1090/s0002-9939-98-04151-3.
-/

public section

open Filter Function Topology

namespace PaperLib.SchurConvex

open TauCeti

/-! ### 1. Open positive orthant -/

section PosOrthant

/-- The open positive orthant `{x : Fin n → ℝ | ∀ i, 0 < x i}`. -/
def posOrthant (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i, 0 < x i}

theorem posOrthant_def (n : ℕ) : posOrthant n = {x | ∀ i, 0 < x i} := by rw [posOrthant]

@[grind =]
theorem mem_posOrthant_iff {n : ℕ} {x : Fin n → ℝ} : x ∈ posOrthant n ↔ ∀ i, 0 < x i := Iff.rfl

/-- The positive orthant `posOrthant n` is open in `Fin n → ℝ`. -/
theorem isOpen_posOrthant (n : ℕ) : IsOpen (posOrthant n) := by
  have heq : posOrthant n = ⋂ i : Fin n, (fun x : Fin n → ℝ ↦ x i) ⁻¹' Set.Ioi 0 := by
    ext x; simp [mem_posOrthant_iff]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)

/-- Since `posOrthant n` is open, its interior is itself. -/
@[simp]
theorem interior_posOrthant (n : ℕ) : interior (posOrthant n) = posOrthant n :=
  (isOpen_posOrthant n).interior_eq

/-- The positive orthant `posOrthant n` is convex. -/
theorem convex_posOrthant (n : ℕ) : Convex ℝ (posOrthant n) :=
  fun _ hx _ hy _ _ ha hb hab i ↦ convex_Ioi (0 : ℝ) (hx i) (hy i) ha hb hab

/-- The positive orthant `posOrthant n` is permutation-invariant. -/
theorem isPermInvariantSet_posOrthant (n : ℕ) : IsPermInvariantSet (posOrthant n) :=
  isPermInvariantSet_iff.mpr fun _ hx σ i ↦ hx (σ i)

/-- The positive orthant `posOrthant n` is nonempty (inhabited by `fun _ ↦ 1`). -/
theorem nonempty_posOrthant (n : ℕ) : (posOrthant n).Nonempty :=
  ⟨fun _ ↦ 1, fun _ ↦ one_pos⟩

end PosOrthant

/-! ### 2. Power Schur generator, open range, and explicit inverse -/

section PowerGenerator

/-- The *power Schur generator* (deformed logarithm) `powerSchurGen m x`, equal to `Real.log x` at
`m = 0` and `(x ^ m - 1) / m` for `m ≠ 0`. -/
noncomputable def powerSchurGen (m x : ℝ) : ℝ :=
  if m = 0 then Real.log x else (x ^ m - 1) / m

theorem powerSchurGen_def (m x : ℝ) :
    powerSchurGen m x = if m = 0 then Real.log x else (x ^ m - 1) / m := by rw [powerSchurGen]

@[simp, grind =]
theorem powerSchurGen_zero (x : ℝ) : powerSchurGen 0 x = Real.log x := by simp [powerSchurGen]

/-- Formula for `powerSchurGen m x` when `m ≠ 0`. -/
theorem powerSchurGen_of_ne_zero {m : ℝ} (hm : m ≠ 0) (x : ℝ) :
    powerSchurGen m x = (x ^ m - 1) / m := by simp [powerSchurGen, hm]

@[simp]
theorem powerSchurGen_one (x : ℝ) : powerSchurGen 1 x = x - 1 := by simp [powerSchurGen]

/-- At `m = -1`, `powerSchurGen (-1) x = 1 - x⁻¹`. -/
theorem powerSchurGen_neg_one (x : ℝ) : powerSchurGen (-1) x = 1 - x⁻¹ := by
  rw [powerSchurGen_of_ne_zero (by norm_num), Real.rpow_neg_one]; ring

@[simp]
theorem powerSchurGen_apply_one (m : ℝ) : powerSchurGen m 1 = 0 := by
  by_cases hm : m = 0 <;> simp [powerSchurGen, hm]

/-- The open interval range `powerSchurRange m` of `powerSchurGen m` on `(0, ∞)`: `Set.univ` for
`m = 0`, `(-1 / m, ∞)` for `0 < m`, and `(-∞, -1 / m)` for `m < 0`. -/
noncomputable def powerSchurRange (m : ℝ) : Set ℝ :=
  if m = 0 then Set.univ else if 0 < m then Set.Ioi (-1 / m) else Set.Iio (-1 / m)

theorem powerSchurRange_def (m : ℝ) :
    powerSchurRange m =
      if m = 0 then Set.univ else if 0 < m then Set.Ioi (-1 / m) else Set.Iio (-1 / m) := by
  rw [powerSchurRange]

@[simp]
theorem powerSchurRange_zero : powerSchurRange 0 = Set.univ := by simp [powerSchurRange]

/-- For `0 < m`, `powerSchurRange m = Set.Ioi (-1 / m)`. -/
theorem powerSchurRange_of_pos {m : ℝ} (hm : 0 < m) : powerSchurRange m = Set.Ioi (-1 / m) := by
  simp [powerSchurRange, hm.ne', hm]

/-- For `m < 0`, `powerSchurRange m = Set.Iio (-1 / m)`. -/
theorem powerSchurRange_of_neg {m : ℝ} (hm : m < 0) : powerSchurRange m = Set.Iio (-1 / m) := by
  simp [powerSchurRange, hm.ne, not_lt.mpr hm.le]

/-- `powerSchurRange m` is an open subset of `ℝ` for every `m : ℝ`. -/
theorem isOpen_powerSchurRange (m : ℝ) : IsOpen (powerSchurRange m) := by
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · rw [powerSchurRange_of_neg hm]; exact isOpen_Iio
  · rw [powerSchurRange_zero]; exact isOpen_univ
  · rw [powerSchurRange_of_pos hm]; exact isOpen_Ioi

/-- `powerSchurRange m` is a convex subset of `ℝ` for every `m : ℝ`. -/
theorem convex_powerSchurRange (m : ℝ) : Convex ℝ (powerSchurRange m) := by
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · rw [powerSchurRange_of_neg hm]; exact convex_Iio _
  · rw [powerSchurRange_zero]; exact convex_univ
  · rw [powerSchurRange_of_pos hm]; exact convex_Ioi _

/-- For `m ≠ 0`, membership `u ∈ powerSchurRange m` is equivalent to `0 < 1 + m * u`. -/
theorem mem_powerSchurRange_iff_of_ne_zero {m : ℝ} (hm : m ≠ 0) {u : ℝ} :
    u ∈ powerSchurRange m ↔ 0 < 1 + m * u := by
  rcases lt_or_gt_of_ne hm with hneg | hpos
  · rw [powerSchurRange_of_neg hneg, Set.mem_Iio, neg_div]
    constructor <;> intro h
    · have hmul : m * (-(1 / m)) < m * u := mul_lt_mul_of_neg_left h hneg
      have hcancel : m * (-(1 / m)) = -1 := by field_simp
      linarith
    · have hmul : m * (-(1 / m)) < m * u := by
        have hcancel : m * (-(1 / m)) = -1 := by field_simp
        linarith
      exact (mul_lt_mul_left_of_neg hneg).mp hmul
  · rw [powerSchurRange_of_pos hpos, Set.mem_Ioi, div_lt_iff₀ hpos]
    constructor <;> intro h <;> linarith

/-- Explicit inverse `powerSchurGenInv m` of `powerSchurGen m` on `powerSchurRange m`: `Real.exp u`
for `m = 0` and `(1 + m * u) ^ (1 / m)` for `m ≠ 0`. -/
noncomputable def powerSchurGenInv (m u : ℝ) : ℝ :=
  if m = 0 then Real.exp u else (1 + m * u) ^ (1 / m)

theorem powerSchurGenInv_def (m u : ℝ) :
    powerSchurGenInv m u = if m = 0 then Real.exp u else (1 + m * u) ^ (1 / m) := by
  rw [powerSchurGenInv]

@[simp]
theorem powerSchurGenInv_zero (u : ℝ) : powerSchurGenInv 0 u = Real.exp u := by
  simp [powerSchurGenInv]

/-- Formula for `powerSchurGenInv m u` when `m ≠ 0`. -/
theorem powerSchurGenInv_of_ne_zero {m : ℝ} (hm : m ≠ 0) (u : ℝ) :
    powerSchurGenInv m u = (1 + m * u) ^ (1 / m) := by simp [powerSchurGenInv, hm]

/-- For every `m : ℝ` and `0 < x`, `powerSchurGen m` has derivative `x ^ (m - 1)` at `x`. -/
theorem hasDerivAt_powerSchurGen (m : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (powerSchurGen m) (x ^ (m - 1)) x := by
  by_cases hm : m = 0
  · subst hm
    have hfn : powerSchurGen 0 = Real.log := funext powerSchurGen_zero
    rw [hfn, zero_sub, Real.rpow_neg_one]
    exact Real.hasDerivAt_log hx.ne'
  · have hfn : powerSchurGen m = fun t : ℝ ↦ (t ^ m - 1) / m :=
      funext (powerSchurGen_of_ne_zero hm)
    rw [hfn]
    have hd := ((Real.hasDerivAt_rpow_const (p := m) (Or.inl hx.ne')).sub_const 1).div_const m
    simpa [mul_div_cancel_left₀ _ hm] using hd

/-- Derivative of `powerSchurGen m` on `(0, ∞)`. -/
theorem deriv_powerSchurGen (m : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (powerSchurGen m) x = x ^ (m - 1) :=
  (hasDerivAt_powerSchurGen m hx).deriv

/-- `powerSchurGen m` is strictly increasing on `(0, ∞)` for every `m : ℝ`. -/
theorem strictMonoOn_powerSchurGen (m : ℝ) : StrictMonoOn (powerSchurGen m) (Set.Ioi 0) := by
  have hdiff : DifferentiableOn ℝ (powerSchurGen m) (Set.Ioi 0) :=
    fun x hx ↦ (hasDerivAt_powerSchurGen m hx).differentiableAt.differentiableWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hdiff.continuousOn fun x hx ↦ ?_
  rw [isOpen_Ioi.interior_eq] at hx
  rw [deriv_powerSchurGen m hx]
  exact Real.rpow_pos_of_pos hx (m - 1)

/-- `powerSchurGen m` maps `(0, ∞)` into `powerSchurRange m`. -/
theorem powerSchurGen_mem_range (m : ℝ) {x : ℝ} (hx : 0 < x) :
    powerSchurGen m x ∈ powerSchurRange m := by
  by_cases hm : m = 0
  · subst hm; simp
  · rw [mem_powerSchurRange_iff_of_ne_zero hm, powerSchurGen_of_ne_zero hm,
      mul_div_cancel₀ _ hm]
    linarith [Real.rpow_pos_of_pos hx m]

/-- `powerSchurGenInv m` maps `powerSchurRange m` into `(0, ∞)`. -/
theorem powerSchurGenInv_pos (m : ℝ) {u : ℝ} (hu : u ∈ powerSchurRange m) :
    0 < powerSchurGenInv m u := by
  by_cases hm : m = 0
  · subst hm; rw [powerSchurGenInv_zero]; exact Real.exp_pos u
  · rw [powerSchurGenInv_of_ne_zero hm]
    exact Real.rpow_pos_of_pos ((mem_powerSchurRange_iff_of_ne_zero hm).mp hu) (1 / m)

/-- Left-inverse identity `powerSchurGenInv m (powerSchurGen m x) = x` for `0 < x`. -/
theorem powerSchurGenInv_powerSchurGen (m : ℝ) {x : ℝ} (hx : 0 < x) :
    powerSchurGenInv m (powerSchurGen m x) = x := by
  by_cases hm : m = 0
  · subst hm; rw [powerSchurGen_zero, powerSchurGenInv_zero]; exact Real.exp_log hx
  · rw [powerSchurGen_of_ne_zero hm, powerSchurGenInv_of_ne_zero hm, mul_div_cancel₀ _ hm,
      add_sub_cancel, ← Real.rpow_mul hx.le, mul_one_div_cancel hm, Real.rpow_one]

/-- Right-inverse identity `powerSchurGen m (powerSchurGenInv m u) = u` for
`u ∈ powerSchurRange m`. -/
theorem powerSchurGen_powerSchurGenInv (m : ℝ) {u : ℝ} (hu : u ∈ powerSchurRange m) :
    powerSchurGen m (powerSchurGenInv m u) = u := by
  by_cases hm : m = 0
  · subst hm; rw [powerSchurGenInv_zero, powerSchurGen_zero]; exact Real.log_exp u
  · have hw : 0 < 1 + m * u := (mem_powerSchurRange_iff_of_ne_zero hm).mp hu
    rw [powerSchurGenInv_of_ne_zero hm, powerSchurGen_of_ne_zero hm,
      ← Real.rpow_mul hw.le, one_div_mul_cancel hm, Real.rpow_one, add_sub_cancel_left,
      mul_div_cancel_left₀ u hm]

/-- Derivative of `powerSchurGenInv m` on `powerSchurRange m`: for `u ∈ powerSchurRange m`,
`HasDerivAt (powerSchurGenInv m) ((powerSchurGenInv m u) ^ (1 - m)) u`. -/
theorem hasDerivAt_powerSchurGenInv (m : ℝ) {u : ℝ} (hu : u ∈ powerSchurRange m) :
    HasDerivAt (powerSchurGenInv m) ((powerSchurGenInv m u) ^ (1 - m)) u := by
  by_cases hm : m = 0
  · subst hm
    have hfn : powerSchurGenInv 0 = Real.exp := funext powerSchurGenInv_zero
    rw [hfn, sub_zero, Real.rpow_one]
    exact Real.hasDerivAt_exp u
  · have hw : 0 < 1 + m * u := (mem_powerSchurRange_iff_of_ne_zero hm).mp hu
    have hfn : powerSchurGenInv m = fun s : ℝ ↦ (1 + m * s) ^ (1 / m) :=
      funext (powerSchurGenInv_of_ne_zero hm)
    have hinner : HasDerivAt (fun s : ℝ ↦ 1 + m * s) m u := by
      simpa using ((hasDerivAt_id u).const_mul m).const_add 1
    have houter : HasDerivAt (fun w : ℝ ↦ w ^ (1 / m))
        ((1 / m) * (1 + m * u) ^ (1 / m - 1)) (1 + m * u) :=
      Real.hasDerivAt_rpow_const (p := 1 / m) (Or.inl hw.ne')
    have hcomp := houter.comp u hinner
    have hexp : (1 / m) * (1 + m * u) ^ (1 / m - 1) * m =
        (powerSchurGenInv m u) ^ (1 - m) := by
      rw [powerSchurGenInv_of_ne_zero hm, ← Real.rpow_mul hw.le,
        show (1 / m) * (1 - m) = 1 / m - 1 by field_simp]
      field_simp
    simpa only [Function.comp_def, ← hfn, hexp] using hcomp

end PowerGenerator

/-! ### 3. `m`-power convex sets and Schur `m`-power convexity -/

section MPowerDefs

variable {n : ℕ} {m : ℝ} {U U₁ U₂ : Set (Fin n → ℝ)} {φ ψ : (Fin n → ℝ) → ℝ}

/-- A subset `U ⊆ Fin n → ℝ` is an *`m`-power convex set* if `U ⊆ posOrthant n` and its image
under coordinatewise application of `powerSchurGen m` is convex in `Fin n → ℝ`. -/
def IsMPowerConvexSet (m : ℝ) (U : Set (Fin n → ℝ)) : Prop :=
  U ⊆ posOrthant n ∧ Convex ℝ ((fun x i ↦ powerSchurGen m (x i)) '' U)

theorem isMPowerConvexSet_def :
    IsMPowerConvexSet m U ↔
      U ⊆ posOrthant n ∧ Convex ℝ ((fun x i ↦ powerSchurGen m (x i)) '' U) := Iff.rfl

@[simp, grind =]
theorem isMPowerConvexSet_iff :
    IsMPowerConvexSet m U ↔
      U ⊆ posOrthant n ∧ Convex ℝ ((fun x i ↦ powerSchurGen m (x i)) '' U) := Iff.rfl

/-- An `m`-power convex set is contained in `posOrthant n`. -/
theorem IsMPowerConvexSet.subset_posOrthant (hU : IsMPowerConvexSet m U) : U ⊆ posOrthant n :=
  hU.1

/-- The image of an `m`-power convex set under coordinatewise `powerSchurGen m` is convex. -/
theorem IsMPowerConvexSet.convex_image (hU : IsMPowerConvexSet m U) :
    Convex ℝ ((fun x i ↦ powerSchurGen m (x i)) '' U) :=
  hU.2

/-- The positive orthant `posOrthant n` is an `m`-power convex set for every `m : ℝ`. -/
theorem isMPowerConvexSet_posOrthant (m : ℝ) (n : ℕ) : IsMPowerConvexSet m (posOrthant n) := by
  refine ⟨Set.Subset.rfl, ?_⟩
  have himg : (fun x i ↦ powerSchurGen m (x i)) '' posOrthant n =
      {u : Fin n → ℝ | ∀ i, u i ∈ powerSchurRange m} := by
    ext u
    constructor
    · rintro ⟨x, hx, rfl⟩ i
      exact powerSchurGen_mem_range m (hx i)
    · intro hu
      exact ⟨fun i ↦ powerSchurGenInv m (u i), fun i ↦ powerSchurGenInv_pos m (hu i),
        by ext i; exact powerSchurGen_powerSchurGenInv m (hu i)⟩
  rw [himg]
  exact fun _ hu _ hv _ _ ha hb hab i ↦ convex_powerSchurRange m (hu i) (hv i) ha hb hab

/-- A function `φ : (Fin n → ℝ) → ℝ` is *Schur `m`-power convex on `U`* if `φ x ≤ φ y` whenever
`x, y ∈ U` and `(powerSchurGen m (x i))_i` is majorized by `(powerSchurGen m (y i))_i`. -/
def SchurMPowerConvexOn (m : ℝ) (U : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ U → ∀ ⦃y⦄, y ∈ U →
    MajorizedBy (fun i ↦ powerSchurGen m (x i)) (fun i ↦ powerSchurGen m (y i)) → φ x ≤ φ y

theorem schurMPowerConvexOn_def :
    SchurMPowerConvexOn m U φ ↔
      ∀ ⦃x⦄, x ∈ U → ∀ ⦃y⦄, y ∈ U →
        MajorizedBy (fun i ↦ powerSchurGen m (x i)) (fun i ↦ powerSchurGen m (y i)) →
          φ x ≤ φ y := Iff.rfl

@[grind =]
theorem schurMPowerConvexOn_iff :
    SchurMPowerConvexOn m U φ ↔
      ∀ ⦃x⦄, x ∈ U → ∀ ⦃y⦄, y ∈ U →
        MajorizedBy (fun i ↦ powerSchurGen m (x i)) (fun i ↦ powerSchurGen m (y i)) →
          φ x ≤ φ y := Iff.rfl

/-- Applying `SchurMPowerConvexOn` to `x, y ∈ U` with `m`-power majorization. -/
theorem SchurMPowerConvexOn.le (hφ : SchurMPowerConvexOn m U φ) {x y : Fin n → ℝ} (hx : x ∈ U)
    (hy : y ∈ U)
    (hxy : MajorizedBy (fun i ↦ powerSchurGen m (x i)) (fun i ↦ powerSchurGen m (y i))) :
    φ x ≤ φ y :=
  hφ hx hy hxy

/-- A function `φ : (Fin n → ℝ) → ℝ` is *Schur `m`-power concave on `U`* if `φ y ≤ φ x` whenever
`x, y ∈ U` and `(powerSchurGen m (x i))_i` is majorized by `(powerSchurGen m (y i))_i`. -/
def SchurMPowerConcaveOn (m : ℝ) (U : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ U → ∀ ⦃y⦄, y ∈ U →
    MajorizedBy (fun i ↦ powerSchurGen m (x i)) (fun i ↦ powerSchurGen m (y i)) → φ y ≤ φ x

theorem schurMPowerConcaveOn_def :
    SchurMPowerConcaveOn m U φ ↔
      ∀ ⦃x⦄, x ∈ U → ∀ ⦃y⦄, y ∈ U →
        MajorizedBy (fun i ↦ powerSchurGen m (x i)) (fun i ↦ powerSchurGen m (y i)) →
          φ y ≤ φ x := Iff.rfl

@[grind =]
theorem schurMPowerConcaveOn_iff :
    SchurMPowerConcaveOn m U φ ↔
      ∀ ⦃x⦄, x ∈ U → ∀ ⦃y⦄, y ∈ U →
        MajorizedBy (fun i ↦ powerSchurGen m (x i)) (fun i ↦ powerSchurGen m (y i)) →
          φ y ≤ φ x := Iff.rfl

/-- Applying `SchurMPowerConcaveOn` to `x, y ∈ U` with `m`-power majorization. -/
theorem SchurMPowerConcaveOn.le (hφ : SchurMPowerConcaveOn m U φ) {x y : Fin n → ℝ} (hx : x ∈ U)
    (hy : y ∈ U)
    (hxy : MajorizedBy (fun i ↦ powerSchurGen m (x i)) (fun i ↦ powerSchurGen m (y i))) :
    φ y ≤ φ x :=
  hφ hx hy hxy

/-- Duality between `SchurMPowerConcaveOn` and `SchurMPowerConvexOn` under negation. -/
theorem schurMPowerConcaveOn_iff_neg_schurMPowerConvexOn :
    SchurMPowerConcaveOn m U φ ↔ SchurMPowerConvexOn m U (-φ) := by
  simp only [schurMPowerConcaveOn_iff, schurMPowerConvexOn_iff, Pi.neg_apply, neg_le_neg_iff]

/-- Restriction of `SchurMPowerConvexOn` to a subset. -/
theorem SchurMPowerConvexOn.mono (hφ : SchurMPowerConvexOn m U₂ φ) (hsub : U₁ ⊆ U₂) :
    SchurMPowerConvexOn m U₁ φ :=
  fun _ hx _ hy hxy ↦ hφ (hsub hx) (hsub hy) hxy

/-- Restriction of `SchurMPowerConcaveOn` to a subset. -/
theorem SchurMPowerConcaveOn.mono (hφ : SchurMPowerConcaveOn m U₂ φ) (hsub : U₁ ⊆ U₂) :
    SchurMPowerConcaveOn m U₁ φ :=
  fun _ hx _ hy hxy ↦ hφ (hsub hx) (hsub hy) hxy

/-- Every Schur `m`-power convex function on a permutation-invariant set `U` is
permutation-invariant on `U`. -/
theorem SchurMPowerConvexOn.isPermInvariantOn (hφ : SchurMPowerConvexOn m U φ)
    (hU : IsPermInvariantSet U) : IsPermInvariantOn φ U :=
  isPermInvariantOn_iff.mpr fun x hx σ ↦
    le_antisymm
      (hφ (hU.comp_perm_mem hx σ) hx
        ((MajorizedBy.refl (fun i ↦ powerSchurGen m (x i))).comp_perm_left σ))
      (hφ hx (hU.comp_perm_mem hx σ)
        ((MajorizedBy.refl (fun i ↦ powerSchurGen m (x i))).comp_perm_right σ))

/-- Every Schur `m`-power concave function on a permutation-invariant set `U` is
permutation-invariant on `U`. -/
theorem SchurMPowerConcaveOn.isPermInvariantOn (hφ : SchurMPowerConcaveOn m U φ)
    (hU : IsPermInvariantSet U) : IsPermInvariantOn φ U :=
  isPermInvariantOn_iff.mpr fun _ hx σ ↦ neg_inj.mp
    (((schurMPowerConcaveOn_iff_neg_schurMPowerConvexOn.mp hφ).isPermInvariantOn hU).comp_perm_eq
      hx σ)

/-- Sums of Schur `m`-power convex functions on `U` are Schur `m`-power convex on `U`. -/
theorem SchurMPowerConvexOn.add (hφ : SchurMPowerConvexOn m U φ)
    (hψ : SchurMPowerConvexOn m U ψ) : SchurMPowerConvexOn m U (φ + ψ) :=
  fun _ hx _ hy hxy ↦ add_le_add (hφ hx hy hxy) (hψ hx hy hxy)

/-- Sums of Schur `m`-power concave functions on `U` are Schur `m`-power concave on `U`. -/
theorem SchurMPowerConcaveOn.add (hφ : SchurMPowerConcaveOn m U φ)
    (hψ : SchurMPowerConcaveOn m U ψ) : SchurMPowerConcaveOn m U (φ + ψ) :=
  fun _ hx _ hy hxy ↦ add_le_add (hφ hx hy hxy) (hψ hx hy hxy)

/-- Nonnegative scalar multiples of Schur `m`-power convex functions are Schur `m`-power convex. -/
theorem SchurMPowerConvexOn.smul (hφ : SchurMPowerConvexOn m U φ) {c : ℝ} (hc : 0 ≤ c) :
    SchurMPowerConvexOn m U (c • φ) :=
  fun _ hx _ hy hxy ↦ mul_le_mul_of_nonneg_left (hφ hx hy hxy) hc

/-- Nonnegative scalar multiples of Schur `m`-power concave functions are Schur `m`-power concave.
-/
theorem SchurMPowerConcaveOn.smul (hφ : SchurMPowerConcaveOn m U φ) {c : ℝ} (hc : 0 ≤ c) :
    SchurMPowerConcaveOn m U (c • φ) :=
  fun _ hx _ hy hxy ↦ mul_le_mul_of_nonneg_left (hφ hx hy hxy) hc

/-- Post-composition of a Schur `m`-power convex function with a monotone real function. -/
theorem SchurMPowerConvexOn.comp_monotone (hφ : SchurMPowerConvexOn m U φ) {g : ℝ → ℝ}
    (hg : Monotone g) : SchurMPowerConvexOn m U (g ∘ φ) :=
  fun _ hx _ hy hxy ↦ hg (hφ hx hy hxy)

/-- Post-composition of a Schur `m`-power concave function with a monotone real function. -/
theorem SchurMPowerConcaveOn.comp_monotone (hφ : SchurMPowerConcaveOn m U φ) {g : ℝ → ℝ}
    (hg : Monotone g) : SchurMPowerConcaveOn m U (g ∘ φ) :=
  fun _ hx _ hy hxy ↦ hg (hφ hx hy hxy)

/-- **Arithmetic specialization (`m = 1`):** `U` is `1`-power convex iff `U ⊆ posOrthant n` and
`U` is convex. -/
theorem isMPowerConvexSet_one_iff :
    IsMPowerConvexSet 1 U ↔ U ⊆ posOrthant n ∧ Convex ℝ U := by
  rw [isMPowerConvexSet_iff]
  refine and_congr Iff.rfl ?_
  simp only [powerSchurGen_one]
  constructor
  · intro hconv x hx y hy a b ha hb hab
    rcases hconv ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ha hb hab with ⟨z, hzU, hzeq⟩
    have hz : z = a • x + b • y := by
      ext i
      have hi := congr_fun hzeq i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linarith
    exact hz ▸ hzU
  · intro hconv _ hu _ hv a b ha hb hab
    rcases hu with ⟨x, hx, rfl⟩
    rcases hv with ⟨y, hy, rfl⟩
    refine ⟨a • x + b • y, hconv hx hy ha hb hab, ?_⟩
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith

private lemma majorizedBy_powerSchurGen_one_iff {x y : Fin n → ℝ} :
    MajorizedBy (fun i ↦ powerSchurGen 1 (x i)) (fun i ↦ powerSchurGen 1 (y i)) ↔
      MajorizedBy x y := by
  simp only [powerSchurGen_one, sub_eq_add_neg]
  exact ⟨fun h ↦ by simpa using MajorizedBy.add_const h 1, fun h ↦ MajorizedBy.add_const h (-1)⟩

/-- **Arithmetic specialization (`m = 1`):** `SchurMPowerConvexOn 1 U φ` is equivalent to ordinary
`SchurConvexOn U φ`. -/
theorem schurMPowerConvexOn_one_iff :
    SchurMPowerConvexOn 1 U φ ↔ SchurConvexOn U φ := by
  simp only [schurMPowerConvexOn_iff, schurConvexOn_iff, majorizedBy_powerSchurGen_one_iff]

/-- **Arithmetic specialization (`m = 1`):** `SchurMPowerConcaveOn 1 U φ` is equivalent to ordinary
`SchurConcaveOn U φ`. -/
theorem schurMPowerConcaveOn_one_iff :
    SchurMPowerConcaveOn 1 U φ ↔ SchurConcaveOn U φ := by
  simp only [schurMPowerConcaveOn_iff, schurConcaveOn_iff, majorizedBy_powerSchurGen_one_iff]

/-- **Geometric specialization (`m = 0`):** `SchurMPowerConvexOn 0 U φ` is Schur geometric
convexity (`MajorizedBy (Real.log ∘ x) (Real.log ∘ y) → φ x ≤ φ y`). -/
theorem schurMPowerConvexOn_zero_iff :
    SchurMPowerConvexOn 0 U φ ↔
      ∀ ⦃x⦄, x ∈ U → ∀ ⦃y⦄, y ∈ U → MajorizedBy (Real.log ∘ x) (Real.log ∘ y) → φ x ≤ φ y := by
  simp only [schurMPowerConvexOn_iff, powerSchurGen_zero, Function.comp_def]

/-- **Geometric specialization (`m = 0`):** `SchurMPowerConcaveOn 0 U φ` is Schur geometric
concavity (`MajorizedBy (Real.log ∘ x) (Real.log ∘ y) → φ y ≤ φ x`). -/
theorem schurMPowerConcaveOn_zero_iff :
    SchurMPowerConcaveOn 0 U φ ↔
      ∀ ⦃x⦄, x ∈ U → ∀ ⦃y⦄, y ∈ U → MajorizedBy (Real.log ∘ x) (Real.log ∘ y) → φ y ≤ φ x := by
  simp only [schurMPowerConcaveOn_iff, powerSchurGen_zero, Function.comp_def]

private lemma majorizedBy_powerSchurGen_neg_one_iff {x y : Fin n → ℝ} :
    MajorizedBy (fun i ↦ powerSchurGen (-1) (x i)) (fun i ↦ powerSchurGen (-1) (y i)) ↔
      MajorizedBy (fun i ↦ (x i)⁻¹) (fun i ↦ (y i)⁻¹) := by
  simp only [powerSchurGen_neg_one]
  constructor
  · intro h
    have h1 := (MajorizedBy.add_const h (-1)).neg
    have hx_eq : -(fun i ↦ 1 - (x i)⁻¹ + (-1)) = fun i ↦ (x i)⁻¹ := by
      ext i; simp only [Pi.neg_apply]; ring
    have hy_eq : -(fun i ↦ 1 - (y i)⁻¹ + (-1)) = fun i ↦ (y i)⁻¹ := by
      ext i; simp only [Pi.neg_apply]; ring
    rwa [hx_eq, hy_eq] at h1
  · intro h
    have h1 := MajorizedBy.add_const h.neg 1
    have hx_eq : (fun i ↦ (-fun j ↦ (x j)⁻¹) i + 1) = fun i ↦ 1 - (x i)⁻¹ := by
      ext i; simp [sub_eq_add_neg, add_comm]
    have hy_eq : (fun i ↦ (-fun j ↦ (y j)⁻¹) i + 1) = fun i ↦ 1 - (y i)⁻¹ := by
      ext i; simp [sub_eq_add_neg, add_comm]
    rwa [hx_eq, hy_eq] at h1

/-- **Harmonic specialization (`m = -1`):** `SchurMPowerConvexOn (-1) U φ` is Schur harmonic
convexity (`MajorizedBy (fun i ↦ (x i)⁻¹) (fun i ↦ (y i)⁻¹) → φ x ≤ φ y`). -/
theorem schurMPowerConvexOn_neg_one_iff :
    SchurMPowerConvexOn (-1) U φ ↔
      ∀ ⦃x⦄, x ∈ U → ∀ ⦃y⦄, y ∈ U →
        MajorizedBy (fun i ↦ (x i)⁻¹) (fun i ↦ (y i)⁻¹) → φ x ≤ φ y := by
  simp only [schurMPowerConvexOn_iff, majorizedBy_powerSchurGen_neg_one_iff]

/-- **Harmonic specialization (`m = -1`):** `SchurMPowerConcaveOn (-1) U φ` is Schur harmonic
concavity (`MajorizedBy (fun i ↦ (x i)⁻¹) (fun i ↦ (y i)⁻¹) → φ y ≤ φ x`). -/
theorem schurMPowerConcaveOn_neg_one_iff :
    SchurMPowerConcaveOn (-1) U φ ↔
      ∀ ⦃x⦄, x ∈ U → ∀ ⦃y⦄, y ∈ U →
        MajorizedBy (fun i ↦ (x i)⁻¹) (fun i ↦ (y i)⁻¹) → φ y ≤ φ x := by
  simp only [schurMPowerConcaveOn_iff, majorizedBy_powerSchurGen_neg_one_iff]

end MPowerDefs

/-! ### 4. Yang's Schur `m`-power convexity differential criterion -/

section YangCriterion

variable {n : ℕ}

private noncomputable def powerMap (m : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ powerSchurGen m (x i)

private noncomputable def powerMapInv (m : ℝ) (u : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ powerSchurGenInv m (u i)

private noncomputable def powerRangeOrthant (m : ℝ) (n : ℕ) : Set (Fin n → ℝ) :=
  {u | ∀ i, u i ∈ powerSchurRange m}

private lemma isOpen_powerRangeOrthant (m : ℝ) (n : ℕ) : IsOpen (powerRangeOrthant m n) := by
  have heq : powerRangeOrthant m n =
      ⋂ i : Fin n, (fun u : Fin n → ℝ ↦ u i) ⁻¹' powerSchurRange m := by
    ext u; simp [powerRangeOrthant]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ (isOpen_powerSchurRange m).preimage (continuous_apply i)

private lemma continuousOn_powerMap (m : ℝ) : ContinuousOn (powerMap (n := n) m) (posOrthant n) :=
  continuousOn_pi.mpr fun i ↦
    ContinuousOn.comp (t := Set.Ioi 0)
      (fun _ hz ↦ (hasDerivAt_powerSchurGen m hz).continuousAt.continuousWithinAt)
      (continuous_apply i).continuousOn (fun _ hx ↦ mem_posOrthant_iff.mp hx i)

private lemma differentiableAt_powerMapInv (m : ℝ) {u : Fin n → ℝ}
    (hu : u ∈ powerRangeOrthant m n) : DifferentiableAt ℝ (powerMapInv (n := n) m) u :=
  differentiableAt_pi.mpr fun i ↦
    (hasDerivAt_powerSchurGenInv m (hu i)).differentiableAt.comp u (differentiableAt_apply i u)

private lemma continuousOn_powerMapInv (m : ℝ) :
    ContinuousOn (powerMapInv (n := n) m) (powerRangeOrthant m n) :=
  fun _ hu ↦ (differentiableAt_powerMapInv m hu).continuousAt.continuousWithinAt

private lemma interior_image_powerMap {m : ℝ} {U : Set (Fin n → ℝ)} (hU : U ⊆ posOrthant n) :
    interior (powerMap m '' U) = powerMap m '' interior U := by
  apply Set.Subset.antisymm
  · intro u hu
    rcases interior_subset hu with ⟨x, hxU, rfl⟩
    let W : Set (Fin n → ℝ) := posOrthant n ∩ powerMap m ⁻¹' interior (powerMap m '' U)
    have hWopen : IsOpen W :=
      (continuousOn_powerMap m).isOpen_inter_preimage (isOpen_posOrthant n) isOpen_interior
    have hWsub : W ⊆ U := by
      rintro z ⟨hzpos, hzint⟩
      rcases interior_subset hzint with ⟨y, hyU, hyz⟩
      have hzy : y = z := by
        ext i
        have hi := congr_fun hyz i
        have h1 := powerSchurGenInv_powerSchurGen m (mem_posOrthant_iff.mp (hU hyU) i)
        have h2 := powerSchurGenInv_powerSchurGen m (mem_posOrthant_iff.mp hzpos i)
        simp only [powerMap] at hi
        rw [← h1, hi, h2]
      exact hzy ▸ hyU
    exact ⟨x, interior_maximal hWsub hWopen ⟨hU hxU, hu⟩, rfl⟩
  · rintro _ ⟨x, hxint, rfl⟩
    have hxpos : x ∈ posOrthant n := hU (interior_subset hxint)
    let V : Set (Fin n → ℝ) := powerRangeOrthant m n ∩ powerMapInv m ⁻¹' interior U
    have hVopen : IsOpen V :=
      (continuousOn_powerMapInv m).isOpen_inter_preimage (isOpen_powerRangeOrthant m n)
        isOpen_interior
    have hVsub : V ⊆ powerMap m '' U := by
      rintro u ⟨huV, huint⟩
      refine ⟨powerMapInv m u, interior_subset huint, ?_⟩
      ext i; exact powerSchurGen_powerSchurGenInv m (huV i)
    have hxV : powerMap m x ∈ V := by
      refine ⟨fun i ↦ powerSchurGen_mem_range m (mem_posOrthant_iff.mp hxpos i), ?_⟩
      have hinv : powerMapInv m (powerMap m x) = x := by
        ext i; exact powerSchurGenInv_powerSchurGen m (mem_posOrthant_iff.mp hxpos i)
      change powerMapInv m (powerMap m x) ∈ interior U
      rwa [hinv]
    exact interior_maximal hVsub hVopen hxV

private lemma sign_powerSchurGen_sub_mul_nonneg_iff (m : ℝ) {a b Δ : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (powerSchurGen m a - powerSchurGen m b) * Δ ↔ 0 ≤ (a - b) * Δ := by
  have hmono := strictMonoOn_powerSchurGen m
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hlt' : powerSchurGen m a < powerSchurGen m b := hmono ha hb hlt
    rw [mul_nonneg_iff, mul_nonneg_iff]
    constructor <;> rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · linarith
    · exact Or.inr ⟨by linarith, h2⟩
    · linarith
    · exact Or.inr ⟨by linarith, h2⟩
  · simp
  · have hgt' : powerSchurGen m b < powerSchurGen m a := hmono hb ha hgt
    exact ⟨fun h ↦ mul_nonneg (by linarith) (nonneg_of_mul_nonneg_right h (by linarith)),
      fun h ↦ mul_nonneg (by linarith) (nonneg_of_mul_nonneg_right h (by linarith))⟩

/-- Sign equivalence for positive coordinates when `m ≠ 0`: `(x i - x j) * Δ ≥ 0` is equivalent to
`((x i ^ m - x j ^ m) / m) * Δ ≥ 0`. -/
theorem powerSchur_sign_mul_nonneg_iff_of_ne_zero {m : ℝ} (hm : m ≠ 0) {x : Fin n → ℝ}
    (hx : x ∈ posOrthant n) (i j : Fin n) (Δ : ℝ) :
    0 ≤ (x i - x j) * Δ ↔ 0 ≤ ((x i ^ m - x j ^ m) / m) * Δ := by
  rw [← sign_powerSchurGen_sub_mul_nonneg_iff m (mem_posOrthant_iff.mp hx i)
      (mem_posOrthant_iff.mp hx j),
    powerSchurGen_of_ne_zero hm, powerSchurGen_of_ne_zero hm]
  have hsub : (x i ^ m - 1) / m - (x j ^ m - 1) / m = (x i ^ m - x j ^ m) / m := by ring
  rw [hsub]

/-- Sign equivalence for positive coordinates at `m = 0`: `(x i - x j) * Δ ≥ 0` is equivalent to
`(Real.log (x i) - Real.log (x j)) * Δ ≥ 0`. -/
theorem powerSchur_sign_mul_nonneg_iff_zero {x : Fin n → ℝ} (hx : x ∈ posOrthant n)
    (i j : Fin n) (Δ : ℝ) :
    0 ≤ (x i - x j) * Δ ↔ 0 ≤ (Real.log (x i) - Real.log (x j)) * Δ := by
  simpa using (sign_powerSchurGen_sub_mul_nonneg_iff 0 (mem_posOrthant_iff.mp hx i)
    (mem_posOrthant_iff.mp hx j) (Δ := Δ)).symm

/-- **Yang's Schur `m`-power convexity theorem:** on an `m`-power convex, permutation-invariant
domain `U ⊆ posOrthant n` with nonempty interior, a function `φ` that is continuous on `U` and
Fréchet differentiable on `interior U` is Schur `m`-power convex on `U` iff `φ` is
permutation-invariant on `U` and
`0 ≤ (x i - x j) * ((x i) ^ (1 - m) * ∂_i φ x - (x j) ^ (1 - m) * ∂_j φ x)` on `interior U`. -/
theorem schurMPowerConvexOn_iff_deriv_update {m : ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsMPowerConvexSet m U) (hperm : IsPermInvariantSet U) (hne : (interior U).Nonempty)
    {φ : (Fin n → ℝ) → ℝ} (hcont : ContinuousOn φ U) (hdiff : DifferentiableOn ℝ φ (interior U)) :
    SchurMPowerConvexOn m U φ ↔
      IsPermInvariantOn φ U ∧
        ∀ x ∈ interior U, ∀ i j : Fin n, i ≠ j →
          0 ≤ (x i - x j) *
            ((x i) ^ (1 - m) * deriv (fun t ↦ φ (Function.update x i t)) (x i) -
              (x j) ^ (1 - m) * deriv (fun t ↦ φ (Function.update x j t)) (x j)) := by
  rcases isMPowerConvexSet_iff.mp hU with ⟨hUpos, hΩconv_raw⟩
  set Ω : Set (Fin n → ℝ) := powerMap m '' U
  have hΩconv : Convex ℝ Ω := hΩconv_raw
  set ψ : (Fin n → ℝ) → ℝ := φ ∘ powerMapInv m
  have hΩsub : Ω ⊆ powerRangeOrthant m n := by
    rintro _ ⟨x, hx, rfl⟩ i
    exact powerSchurGen_mem_range m (mem_posOrthant_iff.mp (hUpos hx) i)
  have hleft_inv : ∀ x ∈ posOrthant n, powerMapInv m (powerMap m x) = x := fun x hx ↦ by
    ext i; exact powerSchurGenInv_powerSchurGen m (mem_posOrthant_iff.mp hx i)
  have hψ_eval : ∀ x ∈ U, ψ (powerMap m x) = φ x := fun x hx ↦ by
    simp [ψ, hleft_inv x (hUpos hx)]
  have hΩperm : IsPermInvariantSet Ω := by
    rw [isPermInvariantSet_iff]
    intro _ hu σ
    rcases hu with ⟨x, hx, rfl⟩
    exact ⟨x ∘ σ, hperm.comp_perm_mem hx σ, rfl⟩
  have hint_eq : interior Ω = powerMap m '' interior U := interior_image_powerMap hUpos
  have hΩne : (interior Ω).Nonempty := by
    rcases hne with ⟨x₀, hx₀⟩
    exact hint_eq ▸ ⟨powerMap m x₀, x₀, hx₀, rfl⟩
  have hmaps_Ω : Set.MapsTo (powerMapInv m) Ω U := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hleft_inv x (hUpos hx)]; exact hx
  have hmaps_int : Set.MapsTo (powerMapInv m) (interior Ω) (interior U) := by
    rw [hint_eq]
    rintro _ ⟨x, hx, rfl⟩
    rw [hleft_inv x (hUpos (interior_subset hx))]; exact hx
  have hψ_cont : ContinuousOn ψ Ω :=
    hcont.comp ((continuousOn_powerMapInv m).mono hΩsub) hmaps_Ω
  have hψ_diff : DifferentiableOn ℝ ψ (interior Ω) := by
    intro u hu
    have hu_range : u ∈ powerRangeOrthant m n := hΩsub (interior_subset hu)
    have hx_int : powerMapInv m u ∈ interior U := hmaps_int hu
    have hφ_at : DifferentiableAt ℝ φ (powerMapInv m u) :=
      (hdiff _ hx_int).differentiableAt (isOpen_interior.mem_nhds hx_int)
    exact (hφ_at.comp u (differentiableAt_powerMapInv m hu_range)).differentiableWithinAt
  have hschur_eq : SchurMPowerConvexOn m U φ ↔ SchurConvexOn Ω ψ := by
    rw [schurMPowerConvexOn_iff, schurConvexOn_iff]
    constructor
    · intro h _ hu _ hv hmaj
      rcases hu with ⟨x, hx, rfl⟩
      rcases hv with ⟨y, hy, rfl⟩
      rw [hψ_eval x hx, hψ_eval y hy]
      exact h hx hy hmaj
    · intro h x hx y hy hmaj
      rw [← hψ_eval x hx, ← hψ_eval y hy]
      exact h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hmaj
  have hperm_eq : IsPermInvariantOn ψ Ω ↔ IsPermInvariantOn φ U := by
    rw [isPermInvariantOn_iff, isPermInvariantOn_iff]
    constructor
    · intro h x hx σ
      have hcomp : powerMap m (x ∘ σ) = powerMap m x ∘ σ := rfl
      rw [← hψ_eval (x ∘ σ) (hperm.comp_perm_mem hx σ), ← hψ_eval x hx, hcomp]
      exact h ⟨x, hx, rfl⟩ σ
    · intro h _ hu σ
      rcases hu with ⟨x, hx, rfl⟩
      have hcomp : powerMap m x ∘ σ = powerMap m (x ∘ σ) := rfl
      rw [hcomp, hψ_eval (x ∘ σ) (hperm.comp_perm_mem hx σ), hψ_eval x hx]
      exact h hx σ
  have hderiv_chain : ∀ x ∈ interior U, ∀ k : Fin n,
      deriv (fun s ↦ ψ (Function.update (powerMap m x) k s)) (powerMap m x k) =
        (x k) ^ (1 - m) * deriv (fun t ↦ φ (Function.update x k t)) (x k) := by
    intro x hx k
    have hxpos : x ∈ posOrthant n := hUpos (interior_subset hx)
    have hφ_at : DifferentiableAt ℝ φ x :=
      (hdiff x hx).differentiableAt (isOpen_interior.mem_nhds hx)
    have hupd_eq : ∀ s : ℝ, powerMapInv m (Function.update (powerMap m x) k s) =
        Function.update x k (powerSchurGenInv m s) := by
      intro s; ext r
      rcases eq_or_ne r k with rfl | hrk
      · simp [powerMapInv]
      · simp [powerMapInv, powerMap, hrk,
          powerSchurGenInv_powerSchurGen m (mem_posOrthant_iff.mp hxpos r)]
    have hfn_eq : (fun s ↦ ψ (Function.update (powerMap m x) k s)) =
        (fun t ↦ φ (Function.update x k t)) ∘ powerSchurGenInv m := by
      ext s; simp [ψ, hupd_eq s]
    have huk_mem : powerMap m x k ∈ powerSchurRange m :=
      powerSchurGen_mem_range m (mem_posOrthant_iff.mp hxpos k)
    have hinv_k : powerSchurGenInv m (powerMap m x k) = x k :=
      powerSchurGenInv_powerSchurGen m (mem_posOrthant_iff.mp hxpos k)
    have hd_inner : HasDerivAt (powerSchurGenInv m) ((x k) ^ (1 - m)) (powerMap m x k) := by
      simpa only [hinv_k] using hasDerivAt_powerSchurGenInv m huk_mem
    have hd_outer : HasDerivAt (fun t ↦ φ (Function.update x k t))
        (deriv (fun t ↦ φ (Function.update x k t)) (x k))
        (powerSchurGenInv m (powerMap m x k)) := by
      rw [hinv_k, deriv_comp_update hφ_at k]
      exact hasDerivAt_comp_update hφ_at k
    rw [hfn_eq, (hd_outer.comp (powerMap m x k) hd_inner).deriv, mul_comm]
  rw [hschur_eq, schurConvexOn_iff_deriv_update hΩconv hΩperm hΩne hψ_cont hψ_diff, hperm_eq,
    hint_eq]
  refine and_congr Iff.rfl ?_
  constructor
  · intro h x hx i j hij
    have h1 := h (powerMap m x) ⟨x, hx, rfl⟩ i j hij
    rw [hderiv_chain x hx i, hderiv_chain x hx j] at h1
    exact (sign_powerSchurGen_sub_mul_nonneg_iff m
      (mem_posOrthant_iff.mp (hUpos (interior_subset hx)) i)
      (mem_posOrthant_iff.mp (hUpos (interior_subset hx)) j)).mp h1
  · rintro h _ ⟨x, hx, rfl⟩ i j hij
    rw [hderiv_chain x hx i, hderiv_chain x hx j]
    exact (sign_powerSchurGen_sub_mul_nonneg_iff m
      (mem_posOrthant_iff.mp (hUpos (interior_subset hx)) i)
      (mem_posOrthant_iff.mp (hUpos (interior_subset hx)) j)).mpr (h x hx i j hij)

/-- **Yang's Schur `m`-power concavity theorem:** dual differential characterization with
`(x i - x j) * ((x i) ^ (1 - m) * ∂_i φ x - (x j) ^ (1 - m) * ∂_j φ x) ≤ 0` on `interior U`. -/
theorem schurMPowerConcaveOn_iff_deriv_update {m : ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsMPowerConvexSet m U) (hperm : IsPermInvariantSet U) (hne : (interior U).Nonempty)
    {φ : (Fin n → ℝ) → ℝ} (hcont : ContinuousOn φ U) (hdiff : DifferentiableOn ℝ φ (interior U)) :
    SchurMPowerConcaveOn m U φ ↔
      IsPermInvariantOn φ U ∧
        ∀ x ∈ interior U, ∀ i j : Fin n, i ≠ j →
          (x i - x j) *
            ((x i) ^ (1 - m) * deriv (fun t ↦ φ (Function.update x i t)) (x i) -
              (x j) ^ (1 - m) * deriv (fun t ↦ φ (Function.update x j t)) (x j)) ≤ 0 := by
  rw [schurMPowerConcaveOn_iff_neg_schurMPowerConvexOn,
    schurMPowerConvexOn_iff_deriv_update hU hperm hne hcont.neg hdiff.neg]
  refine and_congr ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩
    (forall₂_congr fun x _ ↦ forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ ?_)
  have hneg_deriv (k : Fin n) :
      deriv (fun t ↦ (-φ) (Function.update x k t)) (x k) =
        -deriv (fun t ↦ φ (Function.update x k t)) (x k) := by
    change deriv (fun t ↦ -(φ (Function.update x k t))) (x k) =
      -deriv (fun t ↦ φ (Function.update x k t)) (x k)
    exact deriv.neg
  rw [hneg_deriv i, hneg_deriv j]
  constructor <;> intro h <;> linarith

/-- **Yang's theorem in classical power-difference form (`m ≠ 0`):** equivalent characterization
using `((x i ^ m - x j ^ m) / m) * ((x i) ^ (1 - m) * ∂_i φ - (x j) ^ (1 - m) * ∂_j φ) ≥ 0`. -/
theorem schurMPowerConvexOn_iff_rpow_deriv_update {m : ℝ} (hm : m ≠ 0) {U : Set (Fin n → ℝ)}
    (hU : IsMPowerConvexSet m U) (hperm : IsPermInvariantSet U) (hne : (interior U).Nonempty)
    {φ : (Fin n → ℝ) → ℝ} (hcont : ContinuousOn φ U) (hdiff : DifferentiableOn ℝ φ (interior U)) :
    SchurMPowerConvexOn m U φ ↔
      IsPermInvariantOn φ U ∧
        ∀ x ∈ interior U, ∀ i j : Fin n, i ≠ j →
          0 ≤ ((x i ^ m - x j ^ m) / m) *
            ((x i) ^ (1 - m) * deriv (fun t ↦ φ (Function.update x i t)) (x i) -
              (x j) ^ (1 - m) * deriv (fun t ↦ φ (Function.update x j t)) (x j)) := by
  rw [schurMPowerConvexOn_iff_deriv_update hU hperm hne hcont hdiff]
  refine and_congr Iff.rfl (forall₂_congr fun x hx ↦ forall₂_congr fun i j ↦
    imp_congr_right fun _ ↦ ?_)
  exact powerSchur_sign_mul_nonneg_iff_of_ne_zero hm
    ((isMPowerConvexSet_iff.mp hU).1 (interior_subset hx)) i j _

/-- **Yang's concavity theorem in classical power-difference form (`m ≠ 0`).** -/
theorem schurMPowerConcaveOn_iff_rpow_deriv_update {m : ℝ} (hm : m ≠ 0) {U : Set (Fin n → ℝ)}
    (hU : IsMPowerConvexSet m U) (hperm : IsPermInvariantSet U) (hne : (interior U).Nonempty)
    {φ : (Fin n → ℝ) → ℝ} (hcont : ContinuousOn φ U) (hdiff : DifferentiableOn ℝ φ (interior U)) :
    SchurMPowerConcaveOn m U φ ↔
      IsPermInvariantOn φ U ∧
        ∀ x ∈ interior U, ∀ i j : Fin n, i ≠ j →
          ((x i ^ m - x j ^ m) / m) *
            ((x i) ^ (1 - m) * deriv (fun t ↦ φ (Function.update x i t)) (x i) -
              (x j) ^ (1 - m) * deriv (fun t ↦ φ (Function.update x j t)) (x j)) ≤ 0 := by
  rw [schurMPowerConcaveOn_iff_deriv_update hU hperm hne hcont hdiff]
  refine and_congr Iff.rfl (forall₂_congr fun x hx ↦ forall₂_congr fun i j ↦
    imp_congr_right fun _ ↦ ?_)
  have hiff := powerSchur_sign_mul_nonneg_iff_of_ne_zero hm
    ((isMPowerConvexSet_iff.mp hU).1 (interior_subset hx)) i j
    (-((x i) ^ (1 - m) * deriv (fun t ↦ φ (Function.update x i t)) (x i) -
      (x j) ^ (1 - m) * deriv (fun t ↦ φ (Function.update x j t)) (x j)))
  rw [mul_neg, mul_neg, neg_nonneg, neg_nonneg] at hiff
  exact hiff

/-- **Schur geometric convexity criterion (`m = 0` logarithmic-difference form):**
`(Real.log (x i) - Real.log (x j)) * (x i * ∂_i φ x - x j * ∂_j φ x) ≥ 0`. -/
theorem schurMPowerConvexOn_zero_iff_log_deriv_update {U : Set (Fin n → ℝ)}
    (hU : IsMPowerConvexSet 0 U) (hperm : IsPermInvariantSet U) (hne : (interior U).Nonempty)
    {φ : (Fin n → ℝ) → ℝ} (hcont : ContinuousOn φ U) (hdiff : DifferentiableOn ℝ φ (interior U)) :
    SchurMPowerConvexOn 0 U φ ↔
      IsPermInvariantOn φ U ∧
        ∀ x ∈ interior U, ∀ i j : Fin n, i ≠ j →
          0 ≤ (Real.log (x i) - Real.log (x j)) *
            (x i * deriv (fun t ↦ φ (Function.update x i t)) (x i) -
              x j * deriv (fun t ↦ φ (Function.update x j t)) (x j)) := by
  rw [schurMPowerConvexOn_iff_deriv_update hU hperm hne hcont hdiff]
  refine and_congr Iff.rfl (forall₂_congr fun x hx ↦ forall₂_congr fun i j ↦
    imp_congr_right fun _ ↦ ?_)
  simp only [sub_zero, Real.rpow_one]
  exact powerSchur_sign_mul_nonneg_iff_zero
    ((isMPowerConvexSet_iff.mp hU).1 (interior_subset hx)) i j _

/-- **Schur geometric concavity criterion (`m = 0` logarithmic-difference form):**
`(Real.log (x i) - Real.log (x j)) * (x i * ∂_i φ x - x j * ∂_j φ x) ≤ 0`. -/
theorem schurMPowerConcaveOn_zero_iff_log_deriv_update {U : Set (Fin n → ℝ)}
    (hU : IsMPowerConvexSet 0 U) (hperm : IsPermInvariantSet U) (hne : (interior U).Nonempty)
    {φ : (Fin n → ℝ) → ℝ} (hcont : ContinuousOn φ U) (hdiff : DifferentiableOn ℝ φ (interior U)) :
    SchurMPowerConcaveOn 0 U φ ↔
      IsPermInvariantOn φ U ∧
        ∀ x ∈ interior U, ∀ i j : Fin n, i ≠ j →
          (Real.log (x i) - Real.log (x j)) *
            (x i * deriv (fun t ↦ φ (Function.update x i t)) (x i) -
              x j * deriv (fun t ↦ φ (Function.update x j t)) (x j)) ≤ 0 := by
  rw [schurMPowerConcaveOn_iff_deriv_update hU hperm hne hcont hdiff]
  refine and_congr Iff.rfl (forall₂_congr fun x hx ↦ forall₂_congr fun i j ↦
    imp_congr_right fun _ ↦ ?_)
  simp only [sub_zero, Real.rpow_one]
  have hiff := powerSchur_sign_mul_nonneg_iff_zero
    ((isMPowerConvexSet_iff.mp hU).1 (interior_subset hx)) i j
    (-(x i * deriv (fun t ↦ φ (Function.update x i t)) (x i) -
      x j * deriv (fun t ↦ φ (Function.update x j t)) (x j)))
  rw [mul_neg, mul_neg, neg_nonneg, neg_nonneg] at hiff
  exact hiff

/-! ### 5. Ordered binary criterion on `posOrthant 2` -/

private lemma tuple_fin2_eta (z : Fin 2 → ℝ) : ![z 0, z 1] = z := by
  ext k; fin_cases k <;> rfl

private lemma update_fin2_zero' (z : Fin 2 → ℝ) (t : ℝ) : Function.update z 0 t = ![t, z 1] := by
  ext k; fin_cases k <;> rfl

private lemma update_fin2_one' (z : Fin 2 → ℝ) (t : ℝ) : Function.update z 1 t = ![z 0, t] := by
  ext k; fin_cases k <;> rfl

/-- **Ordered binary Schur `m`-power convexity criterion on `posOrthant 2`:** a Fréchet
differentiable function `φ` on `posOrthant 2` is Schur `m`-power convex on `posOrthant 2` iff it is
symmetric (`φ ![y, x] = φ ![x, y]` for `0 < x, y`) and satisfies
`x ^ (1 - m) * deriv (fun t ↦ φ ![t, y]) x ≤ y ^ (1 - m) * deriv (fun t ↦ φ ![x, t]) y` whenever
`0 < x < y`. -/
theorem schurMPowerConvexOn_posOrthant_fin2_iff {m : ℝ} {φ : (Fin 2 → ℝ) → ℝ}
    (hdiff : DifferentiableOn ℝ φ (posOrthant 2)) :
    SchurMPowerConvexOn m (posOrthant 2) φ ↔
      (∀ x y : ℝ, 0 < x → 0 < y → φ ![y, x] = φ ![x, y]) ∧
        ∀ x y : ℝ, 0 < x → x < y →
          x ^ (1 - m) * deriv (fun t ↦ φ ![t, y]) x ≤
            y ^ (1 - m) * deriv (fun t ↦ φ ![x, t]) y := by
  have hint : interior (posOrthant 2) = posOrthant 2 := interior_posOrthant 2
  have hdiff' : DifferentiableOn ℝ φ (interior (posOrthant 2)) := hint.symm ▸ hdiff
  rw [schurMPowerConvexOn_iff_deriv_update (isMPowerConvexSet_posOrthant m 2)
    (isPermInvariantSet_posOrthant 2) (hint.symm ▸ nonempty_posOrthant 2) hdiff.continuousOn
    hdiff', hint, isPermInvariantOn_fin2_iff]
  constructor
  · rintro ⟨hsym, hcond⟩
    refine ⟨fun x y hx hy ↦ ?_, fun x y hx hxy ↦ ?_⟩
    · have hz : ![x, y] ∈ posOrthant 2 :=
        mem_posOrthant_iff.mpr fun k ↦ by fin_cases k <;> simp [hx, hy]
      simpa using hsym ![x, y] hz
    · have hz : ![x, y] ∈ posOrthant 2 :=
        mem_posOrthant_iff.mpr fun k ↦ by fin_cases k <;> simp <;> linarith
      have h10 := hcond ![x, y] hz 1 0 (by decide)
      simp only [update_fin2_zero', update_fin2_one', Matrix.cons_val_zero,
        Matrix.cons_val_one] at h10
      have hnonneg : 0 ≤ y ^ (1 - m) * deriv (fun t ↦ φ ![x, t]) y -
          x ^ (1 - m) * deriv (fun t ↦ φ ![t, y]) x :=
        nonneg_of_mul_nonneg_right h10 (sub_pos.mpr hxy)
      linarith
  · rintro ⟨hsym, hord⟩
    have hperm_on : ∀ z ∈ posOrthant 2, φ ![z 1, z 0] = φ z := fun z hz ↦ by
      simpa only [tuple_fin2_eta z] using
        hsym (z 0) (z 1) (mem_posOrthant_iff.mp hz 0) (mem_posOrthant_iff.mp hz 1)
    refine ⟨hperm_on, fun z hz i j hij ↦ ?_⟩
    have h01 : 0 ≤ (z 1 - z 0) *
        (z 1 ^ (1 - m) * deriv (fun t ↦ φ ![z 0, t]) (z 1) -
          z 0 ^ (1 - m) * deriv (fun t ↦ φ ![t, z 1]) (z 0)) := by
      rcases lt_trichotomy (z 0) (z 1) with hlt | heq | hgt
      · have hle := hord (z 0) (z 1) (mem_posOrthant_iff.mp hz 0) hlt
        exact mul_nonneg (sub_nonneg.mpr hlt.le) (sub_nonneg.mpr hle)
      · simp [heq]
      · set x := z 1
        set y := z 0
        have hx : 0 < x := mem_posOrthant_iff.mp hz 1
        have hy : 0 < y := mem_posOrthant_iff.mp hz 0
        have hev1 : (fun t ↦ φ ![y, t]) =ᶠ[𝓝 x] (fun t ↦ φ ![t, y]) := by
          filter_upwards [Ioi_mem_nhds hx] with t ht
          exact hsym t y ht hy
        have hev0 : (fun t ↦ φ ![t, x]) =ᶠ[𝓝 y] (fun t ↦ φ ![x, t]) := by
          filter_upwards [Ioi_mem_nhds hy] with t ht
          exact hsym x t hx ht
        rw [show deriv (fun t ↦ φ ![z 0, t]) (z 1) = deriv (fun t ↦ φ ![t, y]) x from
            hev1.deriv_eq,
          show deriv (fun t ↦ φ ![t, z 1]) (z 0) = deriv (fun t ↦ φ ![x, t]) y from
            hev0.deriv_eq]
        have hle := hord x y hx hgt
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp only [Fin.zero_eta, Fin.mk_one, update_fin2_zero', update_fin2_one']
      linarith
    · simpa only [Fin.mk_one, Fin.zero_eta, update_fin2_zero', update_fin2_one'] using h01
    · exact absurd rfl hij

/-- **Ordered binary Schur `m`-power concavity criterion on `posOrthant 2`:** dual criterion with
`y ^ (1 - m) * deriv (fun t ↦ φ ![x, t]) y ≤ x ^ (1 - m) * deriv (fun t ↦ φ ![t, y]) x` whenever
`0 < x < y`. -/
theorem schurMPowerConcaveOn_posOrthant_fin2_iff {m : ℝ} {φ : (Fin 2 → ℝ) → ℝ}
    (hdiff : DifferentiableOn ℝ φ (posOrthant 2)) :
    SchurMPowerConcaveOn m (posOrthant 2) φ ↔
      (∀ x y : ℝ, 0 < x → 0 < y → φ ![y, x] = φ ![x, y]) ∧
        ∀ x y : ℝ, 0 < x → x < y →
          y ^ (1 - m) * deriv (fun t ↦ φ ![x, t]) y ≤
            x ^ (1 - m) * deriv (fun t ↦ φ ![t, y]) x := by
  rw [schurMPowerConcaveOn_iff_neg_schurMPowerConvexOn,
    schurMPowerConvexOn_posOrthant_fin2_iff hdiff.neg]
  refine and_congr
    ⟨fun h x y hx hy ↦ neg_inj.mp (h x y hx hy), fun h x y hx hy ↦ neg_inj.mpr (h x y hx hy)⟩
    (forall₂_congr fun x y ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_)
  have hd1 : deriv (fun t ↦ (-φ) ![t, y]) x = -deriv (fun t ↦ φ ![t, y]) x := by
    change deriv (fun t ↦ -(φ ![t, y])) x = -deriv (fun t ↦ φ ![t, y]) x; exact deriv.neg
  have hd2 : deriv (fun t ↦ (-φ) ![x, t]) y = -deriv (fun t ↦ φ ![x, t]) y := by
    change deriv (fun t ↦ -(φ ![x, t])) y = -deriv (fun t ↦ φ ![x, t]) y; exact deriv.neg
  rw [hd1, hd2]
  constructor <;> intro h <;> linarith

/-- The arithmetic sum `x ↦ x 0 + x 1` is Schur `0`-power convex (Schur geometrically convex) on
`posOrthant 2`. -/
theorem schurMPowerConvexOn_zero_add_posOrthant_fin2 :
    SchurMPowerConvexOn 0 (posOrthant 2) (fun x : Fin 2 → ℝ ↦ x 0 + x 1) := by
  have hdiff : Differentiable ℝ (fun x : Fin 2 → ℝ ↦ x 0 + x 1) :=
    (differentiable_apply 0).add (differentiable_apply 1)
  rw [schurMPowerConvexOn_posOrthant_fin2_iff hdiff.differentiableOn]
  refine ⟨fun x y _ _ ↦ by simp [add_comm], fun x y _ hxy ↦ ?_⟩
  have hd1 : HasDerivAt (fun t : ℝ ↦ (![t, y] : Fin 2 → ℝ) 0 + (![t, y] : Fin 2 → ℝ) 1) 1 x := by
    simpa using (hasDerivAt_id x).add_const y
  have hd2 : HasDerivAt (fun t : ℝ ↦ (![x, t] : Fin 2 → ℝ) 0 + (![x, t] : Fin 2 → ℝ) 1) 1 y := by
    simpa using (hasDerivAt_id y).const_add x
  rw [hd1.deriv, hd2.deriv]
  simpa using hxy.le

/-- The arithmetic sum `x ↦ x 0 + x 1` is not Schur `0`-power concave on `posOrthant 2`. -/
theorem not_schurMPowerConcaveOn_zero_add_posOrthant_fin2 :
    ¬ SchurMPowerConcaveOn 0 (posOrthant 2) (fun x : Fin 2 → ℝ ↦ x 0 + x 1) := by
  intro hconc
  have hx : (![2, 2] : Fin 2 → ℝ) ∈ posOrthant 2 :=
    mem_posOrthant_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hy : (![1, 4] : Fin 2 → ℝ) ∈ posOrthant 2 :=
    mem_posOrthant_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hmaj : MajorizedBy (fun i ↦ powerSchurGen 0 ((![2, 2] : Fin 2 → ℝ) i))
      (fun i ↦ powerSchurGen 0 ((![1, 4] : Fin 2 → ℝ) i)) := by
    have heq1 : (fun i ↦ powerSchurGen 0 ((![2, 2] : Fin 2 → ℝ) i)) =
        ![Real.log 2, Real.log 2] := by ext i; fin_cases i <;> simp
    have heq2 : (fun i ↦ powerSchurGen 0 ((![1, 4] : Fin 2 → ℝ) i)) =
        ![Real.log 1, Real.log 4] := by ext i; fin_cases i <;> simp
    rw [heq1, heq2, majorizedBy_fin2_iff]
    refine ⟨?_, ?_⟩
    · rw [Real.log_one, min_self]
      exact (min_le_left _ _).trans (Real.log_nonneg (by norm_num))
    · rw [Real.log_one, zero_add, show (4 : ℝ) = 2 * 2 by norm_num,
        Real.log_mul (by norm_num) (by norm_num)]
  have hle := hconc hx hy hmaj
  norm_num at hle

end YangCriterion

/-! ### 6. Sharpness of `m`-power convexity on open path-connected domains -/

section Counterexample

private def counterDom : Set (Fin 2 → ℝ) :=
  {x | 0 < x 0 ∧ 0 < x 1 ∧ (15 < x 0 + x 1 ∨ (x 0 - x 1) ^ 2 < 4 ∨ 9 < (x 0 - x 1) ^ 2)}

private noncomputable def counterAux (s : ℝ) : ℝ :=
  if s < 15 then (15 - s) ^ 2 else 0

private noncomputable def counterAuxDeriv (s : ℝ) : ℝ :=
  if s < 15 then -2 * (15 - s) else 0

private noncomputable def counterFn (x : Fin 2 → ℝ) : ℝ :=
  if (x 0 - x 1) ^ 2 < 4 then counterAux (x 0 + x 1)
  else if 9 < (x 0 - x 1) ^ 2 then -counterAux (x 0 + x 1)
  else 0

private lemma hasDerivAt_counterAux (s : ℝ) :
    HasDerivAt counterAux (counterAuxDeriv s) s := by
  rcases lt_trichotomy s 15 with hlt | rfl | hgt
  · have hev : counterAux =ᶠ[𝓝 s] fun t : ℝ ↦ (15 - t) ^ 2 := by
      filter_upwards [Iio_mem_nhds hlt] with t (ht : t < 15)
      simp [counterAux, ht]
    have hd : HasDerivAt (fun t : ℝ ↦ (15 - t) ^ 2) (-2 * (15 - s)) s := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 15 - t) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub 15
      convert h1.pow 2 using 1
      ring
    rw [show counterAuxDeriv s = -2 * (15 - s) by simp [counterAuxDeriv, hlt]]
    exact hd.congr_of_eventuallyEq hev
  · rw [show counterAuxDeriv 15 = 0 by simp [counterAuxDeriv], hasDerivAt_iff_tendsto_slope]
    refine squeeze_zero_norm (a := fun t ↦ |t - 15|) (fun t ↦ ?_) ?_
    · rw [slope_def_field]
      by_cases ht : t < 15
      · have hne : t - 15 ≠ 0 := sub_ne_zero.mpr ht.ne
        have hval : (counterAux t - counterAux 15) / (t - 15) = t - 15 := by
          simp only [counterAux, ht, ↓reduceIte, lt_irrefl, sub_zero]
          field_simp; ring
        rw [hval, Real.norm_eq_abs]
      · simp [counterAux, ht]
    · have hcont : Continuous (fun t : ℝ ↦ |t - 15|) :=
        continuous_abs.comp (continuous_id.sub continuous_const)
      have h0 : |(15 : ℝ) - 15| = 0 := by norm_num
      rw [← h0]
      exact (hcont.continuousAt (x := 15)).tendsto.mono_left nhdsWithin_le_nhds
  · have hev : counterAux =ᶠ[𝓝 s] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with t (ht : 15 < t)
      simp [counterAux, not_lt.mpr ht.le]
    rw [show counterAuxDeriv s = 0 by simp [counterAuxDeriv, not_lt.mpr hgt.le]]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev

private lemma isOpen_counterDom : IsOpen counterDom := by
  have h0 : IsOpen {x : Fin 2 → ℝ | 0 < x 0} := isOpen_Ioi.preimage (continuous_apply 0)
  have h1 : IsOpen {x : Fin 2 → ℝ | 0 < x 1} := isOpen_Ioi.preimage (continuous_apply 1)
  have hA : IsOpen {x : Fin 2 → ℝ | 15 < x 0 + x 1} :=
    isOpen_lt continuous_const ((continuous_apply 0).add (continuous_apply 1))
  have hdiff_cont : Continuous (fun x : Fin 2 → ℝ ↦ (x 0 - x 1) ^ 2) :=
    ((continuous_apply 0).sub (continuous_apply 1)).pow 2
  have hB : IsOpen {x : Fin 2 → ℝ | (x 0 - x 1) ^ 2 < 4} := isOpen_lt hdiff_cont continuous_const
  have hC : IsOpen {x : Fin 2 → ℝ | 9 < (x 0 - x 1) ^ 2} := isOpen_lt continuous_const hdiff_cont
  have heq : counterDom = {x | 0 < x 0} ∩ ({x | 0 < x 1} ∩
      ({x | 15 < x 0 + x 1} ∪ ({x | (x 0 - x 1) ^ 2 < 4} ∪ {x | 9 < (x 0 - x 1) ^ 2}))) := by
    ext x; simp [counterDom]
  rw [heq]
  exact h0.inter (h1.inter (hA.union (hB.union hC)))

private lemma isPathConnected_counterDom : IsPathConnected counterDom := by
  set p₀ : Fin 2 → ℝ := ![10, 10]
  set W : Set (Fin 2 → ℝ) := {x | 0 < x 0 ∧ 0 < x 1 ∧ 15 < x 0 + x 1}
  have hWsub : W ⊆ counterDom := fun x ⟨h0, h1, hsum⟩ ↦ ⟨h0, h1, Or.inl hsum⟩
  have hp₀W : p₀ ∈ W := by simp [W, p₀]; norm_num
  have hWconv : Convex ℝ W := by
    intro x hx y hy a b ha hb hab
    refine ⟨convex_Ioi (0 : ℝ) hx.1 hy.1 ha hb hab,
      convex_Ioi (0 : ℝ) hx.2.1 hy.2.1 ha hb hab, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | hapos
    · rw [zero_add] at hab; subst hab; simpa using hy.2.2
    · have h1 : 15 * a < a * (x 0 + x 1) := by nlinarith [hx.2.2]
      have h2 : 15 * b ≤ b * (y 0 + y 1) := by nlinarith [hy.2.2]
      linarith
  have hWpath : IsPathConnected W := hWconv.isPathConnected ⟨p₀, hp₀W⟩
  refine ⟨p₀, hWsub hp₀W, fun x hx ↦ ?_⟩
  set x' : Fin 2 → ℝ := fun i ↦ x i + 15
  have hx'W : x' ∈ W := ⟨by linarith [hx.1], by linarith [hx.2.1], by linarith [hx.1, hx.2.1]⟩
  have hjoin1 : JoinedIn counterDom p₀ x' := (hWpath.joinedIn p₀ hp₀W x' hx'W).mono hWsub
  let γ : Path x' x :=
    { toFun := fun t i ↦ x i + (1 - (t : ℝ)) * 15
      continuous_toFun := continuous_pi fun i ↦
        continuous_const.add ((continuous_const.sub continuous_subtype_val).mul continuous_const)
      source' := by ext i; simp [x']
      target' := by ext i; simp }
  have hγ_mem : ∀ t : unitInterval, γ t ∈ counterDom := by
    intro t
    have ht0 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    have h0 : 0 < γ t 0 := by change 0 < x 0 + (1 - (t : ℝ)) * 15; nlinarith [hx.1]
    have h1 : 0 < γ t 1 := by change 0 < x 1 + (1 - (t : ℝ)) * 15; nlinarith [hx.2.1]
    have hdiff_eq : (γ t 0 - γ t 1) ^ 2 = (x 0 - x 1) ^ 2 := by
      change (x 0 + (1 - (t : ℝ)) * 15 - (x 1 + (1 - (t : ℝ)) * 15)) ^ 2 = _; ring
    have hsum_ge : x 0 + x 1 ≤ γ t 0 + γ t 1 := by
      change x 0 + x 1 ≤ (x 0 + (1 - (t : ℝ)) * 15) + (x 1 + (1 - (t : ℝ)) * 15); nlinarith
    refine ⟨h0, h1, ?_⟩
    rcases hx.2.2 with hA | hB | hC
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (hdiff_eq ▸ hB))
    · exact Or.inr (Or.inr (hdiff_eq ▸ hC))
  exact hjoin1.trans ⟨γ, hγ_mem⟩

private lemma differentiable_model (c : ℝ) :
    Differentiable ℝ (fun z : Fin 2 → ℝ ↦ c * counterAux (z 0 + z 1)) ∧
      ∀ x : Fin 2 → ℝ,
        deriv (fun t ↦ c * counterAux (Function.update x 0 t 0 + Function.update x 0 t 1))
            (x 0) =
          deriv (fun t ↦ c * counterAux (Function.update x 1 t 0 + Function.update x 1 t 1))
            (x 1) := by
  have hdiff_aux : Differentiable ℝ counterAux := fun s ↦ (hasDerivAt_counterAux s).differentiableAt
  refine ⟨(hdiff_aux.comp ((differentiable_apply 0).add (differentiable_apply 1))).const_mul c,
    fun x ↦ ?_⟩
  have hd0 : HasDerivAt
      (fun t : ℝ ↦ c * counterAux (Function.update x 0 t 0 + Function.update x 0 t 1))
      (c * counterAuxDeriv (x 0 + x 1)) (x 0) := by
    have hlin : HasDerivAt (fun t : ℝ ↦ t + x 1) 1 (x 0) := (hasDerivAt_id (x 0)).add_const (x 1)
    have hc := ((hasDerivAt_counterAux (x 0 + x 1)).comp (x 0) hlin).const_mul c
    simpa [Function.comp_def] using hc
  have hd1 : HasDerivAt
      (fun t : ℝ ↦ c * counterAux (Function.update x 1 t 0 + Function.update x 1 t 1))
      (c * counterAuxDeriv (x 0 + x 1)) (x 1) := by
    have hlin : HasDerivAt (fun t : ℝ ↦ x 0 + t) 1 (x 1) := (hasDerivAt_id (x 1)).const_add (x 0)
    have hc := ((hasDerivAt_counterAux (x 0 + x 1)).comp (x 1) hlin).const_mul c
    simpa [Function.comp_def] using hc
  rw [hd0.deriv, hd1.deriv]

private lemma counterFn_differentiableAt_and_partials_eq {x : Fin 2 → ℝ} (hx : x ∈ counterDom) :
    DifferentiableAt ℝ counterFn x ∧
      deriv (fun t ↦ counterFn (Function.update x 0 t)) (x 0) =
        deriv (fun t ↦ counterFn (Function.update x 1 t)) (x 1) := by
  have hlocal : ∃ c : ℝ, counterFn =ᶠ[𝓝 x] (fun z : Fin 2 → ℝ ↦ c * counterAux (z 0 + z 1)) := by
    have hdiff_cont : Continuous (fun z : Fin 2 → ℝ ↦ (z 0 - z 1) ^ 2) :=
      ((continuous_apply 0).sub (continuous_apply 1)).pow 2
    rcases hx.2.2 with hA | hB | hC
    · refine ⟨0, ?_⟩
      have hopen : IsOpen {z : Fin 2 → ℝ | 15 < z 0 + z 1} :=
        isOpen_lt continuous_const ((continuous_apply 0).add (continuous_apply 1))
      filter_upwards [hopen.mem_nhds hA] with z hz
      have hg0 : counterAux (z 0 + z 1) = 0 := by simp [counterAux, not_lt.mpr (le_of_lt hz)]
      simp [counterFn, hg0]
    · refine ⟨1, ?_⟩
      have hopen : IsOpen {z : Fin 2 → ℝ | (z 0 - z 1) ^ 2 < 4} :=
        isOpen_lt hdiff_cont continuous_const
      filter_upwards [hopen.mem_nhds hB] with z (hz : (z 0 - z 1) ^ 2 < 4)
      simp [counterFn, hz]
    · refine ⟨-1, ?_⟩
      have hopen : IsOpen {z : Fin 2 → ℝ | 9 < (z 0 - z 1) ^ 2} :=
        isOpen_lt continuous_const hdiff_cont
      filter_upwards [hopen.mem_nhds hC] with z (hz : 9 < (z 0 - z 1) ^ 2)
      have hnot4 : ¬ (z 0 - z 1) ^ 2 < 4 := by linarith
      simp [counterFn, hnot4, hz]
  rcases hlocal with ⟨c, hev⟩
  obtain ⟨hmod_diff, hmod_eq⟩ := differentiable_model c
  have hdiff_x : DifferentiableAt ℝ counterFn x := (hmod_diff x).congr_of_eventuallyEq hev
  have hev0 : (fun t ↦ counterFn (Function.update x 0 t)) =ᶠ[𝓝 (x 0)]
      (fun t ↦ c * counterAux (Function.update x 0 t 0 + Function.update x 0 t 1)) := by
    have hcont0 : Continuous (Function.update x 0) :=
      continuous_pi fun k ↦ by
        fin_cases k
        · simp only [Fin.zero_eta, Function.update_self]; exact continuous_id'
        · simp only [Fin.mk_one, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
          exact continuous_const
    have htend0 : Tendsto (Function.update x 0) (𝓝 (x 0)) (𝓝 (Function.update x 0 (x 0))) :=
      (hcont0.continuousAt (x := x 0)).tendsto
    rw [Function.update_eq_self] at htend0
    exact hev.comp_tendsto htend0
  have hev1 : (fun t ↦ counterFn (Function.update x 1 t)) =ᶠ[𝓝 (x 1)]
      (fun t ↦ c * counterAux (Function.update x 1 t 0 + Function.update x 1 t 1)) := by
    have hcont1 : Continuous (Function.update x 1) :=
      continuous_pi fun k ↦ by
        fin_cases k
        · simp only [Fin.zero_eta, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
          exact continuous_const
        · simp only [Fin.mk_one, Function.update_self]; exact continuous_id'
    have htend1 : Tendsto (Function.update x 1) (𝓝 (x 1)) (𝓝 (Function.update x 1 (x 1))) :=
      (hcont1.continuousAt (x := x 1)).tendsto
    rw [Function.update_eq_self] at htend1
    exact hev.comp_tendsto htend1
  exact ⟨hdiff_x, by rw [hev0.deriv_eq, hev1.deriv_eq, hmod_eq x]⟩

/-- **Sharpness of `IsMPowerConvexSet` in Yang's theorem (and `Convex` in Schur–Ostrowski):**
there exists a nonempty, open, path-connected, permutation-invariant domain `U ⊆ posOrthant 2`
failing `IsMPowerConvexSet 1 U` and a function `φ : (Fin 2 → ℝ) → ℝ` that is continuous on `U`,
Fréchet differentiable on `interior U`, permutation-invariant on `U`, and satisfies Yang's
differential inequality at `m = 1` everywhere on `interior U`, yet fails
`SchurMPowerConvexOn 1 U φ`. -/
theorem exists_open_pathConnected_not_schurMPowerConvexOn :
    ∃ (U : Set (Fin 2 → ℝ)) (φ : (Fin 2 → ℝ) → ℝ),
      U ⊆ posOrthant 2 ∧ U.Nonempty ∧ IsOpen U ∧ IsPathConnected U ∧
        IsPermInvariantSet U ∧ ¬ IsMPowerConvexSet 1 U ∧
        ContinuousOn φ U ∧ DifferentiableOn ℝ φ (interior U) ∧
        IsPermInvariantOn φ U ∧
        (∀ x ∈ interior U, ∀ i j : Fin 2, i ≠ j →
          0 ≤ (x i - x j) *
            ((x i) ^ (1 - (1 : ℝ)) * deriv (fun t ↦ φ (Function.update x i t)) (x i) -
              (x j) ^ (1 - (1 : ℝ)) * deriv (fun t ↦ φ (Function.update x j t)) (x j))) ∧
        ¬ SchurMPowerConvexOn 1 U φ := by
  have hsub : counterDom ⊆ posOrthant 2 := fun x hx ↦
    mem_posOrthant_iff.mpr fun i ↦ by fin_cases i <;> [exact hx.1; exact hx.2.1]
  have hp55 : (![5, 5] : Fin 2 → ℝ) ∈ counterDom := by simp [counterDom]
  have hp73 : (![7, 3] : Fin 2 → ℝ) ∈ counterDom := by simp [counterDom]; norm_num
  have hpermU : IsPermInvariantSet counterDom := by
    rw [isPermInvariantSet_fin2_iff]
    rintro x ⟨h0, h1, hcases⟩
    refine ⟨h1, h0, ?_⟩
    have hsum : (![x 1, x 0] : Fin 2 → ℝ) 0 + (![x 1, x 0] : Fin 2 → ℝ) 1 = x 0 + x 1 := by
      simp [add_comm]
    have hsq : ((![x 1, x 0] : Fin 2 → ℝ) 0 - (![x 1, x 0] : Fin 2 → ℝ) 1) ^ 2 =
        (x 0 - x 1) ^ 2 := by simp; ring
    simpa only [hsum, hsq] using hcases
  have hnot_mconv : ¬ IsMPowerConvexSet 1 counterDom := by
    rw [isMPowerConvexSet_one_iff]
    rintro ⟨_, hconv⟩
    have hmid := hconv hp55 hp73 (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    have h64 : (1 / 2 : ℝ) • (![5, 5] : Fin 2 → ℝ) + (1 / 2 : ℝ) • (![7, 3] : Fin 2 → ℝ) =
        ![6, 4] := by ext i; fin_cases i <;> norm_num
    rw [h64] at hmid
    simp only [counterDom, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at hmid
    norm_num at hmid
  have hint_eq : interior counterDom = counterDom := isOpen_counterDom.interior_eq
  have hdiffU : DifferentiableOn ℝ counterFn counterDom :=
    fun x hx ↦ (counterFn_differentiableAt_and_partials_eq hx).1.differentiableWithinAt
  have hpermφ : IsPermInvariantOn counterFn counterDom := by
    rw [isPermInvariantOn_fin2_iff]
    intro x _
    have hsum : (![x 1, x 0] : Fin 2 → ℝ) 0 + (![x 1, x 0] : Fin 2 → ℝ) 1 = x 0 + x 1 := by
      simp [add_comm]
    have hsq : ((![x 1, x 0] : Fin 2 → ℝ) 0 - (![x 1, x 0] : Fin 2 → ℝ) 1) ^ 2 =
        (x 0 - x 1) ^ 2 := by simp; ring
    simp only [counterFn, hsum, hsq]
  refine ⟨counterDom, counterFn, hsub, ⟨![5, 5], hp55⟩, isOpen_counterDom,
    isPathConnected_counterDom, hpermU, hnot_mconv, hdiffU.continuousOn, hint_eq.symm ▸ hdiffU,
    hpermφ, ?_, ?_⟩
  · rw [hint_eq]
    intro x hx i j _
    have heq := (counterFn_differentiableAt_and_partials_eq hx).2
    simp only [sub_self, Real.rpow_zero, one_mul]
    fin_cases i <;> fin_cases j <;> simp [heq]
  · rw [schurMPowerConvexOn_one_iff]
    intro hschur
    have hmaj : MajorizedBy (![5, 5] : Fin 2 → ℝ) ![7, 3] := by
      rw [majorizedBy_fin2_iff]; norm_num
    have hle := schurConvexOn_iff.mp hschur hp55 hp73 hmaj
    have hv55 : counterFn ![5, 5] = 25 := by simp [counterFn, counterAux]; norm_num
    have hv73 : counterFn ![7, 3] = -25 := by simp [counterFn, counterAux]; norm_num
    linarith

end Counterexample

end PaperLib.SchurConvex
