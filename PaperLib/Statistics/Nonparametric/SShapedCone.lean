module

public import PaperLib.Optimization.Convex.ConeProjection
public import PaperLib.Statistics.Nonparametric.PiecewiseAffineGrid
public import PaperLib.Statistics.Nonparametric.SShapedFunction

import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Grid Cones and Piecewise Affine Shape Classes for S-Shaped Functions

This module defines the discrete grid cones and piecewise affine shape classes associated with
S-shaped, increasing convex, and increasing concave functions on a strictly increasing finite grid
$x : \mathrm{Fin}\,n \to \mathbb{R}$ in $[0, 1]$, and proves their consecutive-slope, hinge-basis,
grid-node, and endpoint closed convex cone properties.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Discrete grid cones and piecewise affine classes: `ProbabilityTheory.sShapedGridCone`,
  `ProbabilityTheory.sShapedGridConeUnion`, `ProbabilityTheory.incConvexCone`,
  `ProbabilityTheory.incConcaveCone`, `ProbabilityTheory.sShapedGridClass`,
  `ProbabilityTheory.sShapedGridClassUnion`, `ProbabilityTheory.sShapedGridConeUnion_eq_iUnion`.
- Slope, hinge-basis, and grid-node characterizations:
  `ProbabilityTheory.mem_incConvexCone_iff_primalCoeff_nonneg`,
  `ProbabilityTheory.incConvexCone_eq_sShapedGridCone_one`,
  `ProbabilityTheory.incConcaveCone_eq_sShapedGridCone_zero`,
  `ProbabilityTheory.mem_sShapedGridCone_grid_iff`,
  `ProbabilityTheory.sShapedGridClass_eq_inter_at_grid`,
  `ProbabilityTheory.piecewiseAffineInterp_mem_sShapedGridClass_iff`.
- Closed convex cone structure for `incConvexCone` and `incConcaveCone`, basis vector membership
  (`ProbabilityTheory.lastBasis_mem_incConvexCone`,
  `ProbabilityTheory.neg_firstBasis_mem_incConcaveCone`), and a compiled positive witness
  (`ProbabilityTheory.witness_mem_incConvexCone_fin3`).
-/

public section

open scoped InnerProductSpace

namespace ProbabilityTheory

section GridConesAndClasses

variable {n : ℕ}

/-! ### Discrete grid cones and piecewise affine classes -/

/-- The discrete grid cone of vectors $\theta \in \mathbb{R}^n$ realized on grid $x$ by an
S-shaped function on $[0, 1]$ with inflection point $m$. -/
def sShapedGridCone (m : ℝ) (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {θ | ∃ f ∈ sShapedClassAt m, ∀ i, f (x i) = θ i}

/-- Definitional expansion of `ProbabilityTheory.sShapedGridCone`. -/
theorem sShapedGridCone_def (m : ℝ) (x : Fin n → ℝ) :
    sShapedGridCone m x = {θ | ∃ f ∈ sShapedClassAt m, ∀ i, f (x i) = θ i} := by rfl

/-- Membership characterization for `ProbabilityTheory.sShapedGridCone`. -/
@[simp, grind =]
theorem mem_sShapedGridCone_iff (m : ℝ) (x : Fin n → ℝ) (θ : Fin n → ℝ) :
    θ ∈ sShapedGridCone m x ↔ ∃ f ∈ sShapedClassAt m, ∀ i, f (x i) = θ i := Iff.rfl

/-- The union over all $m \in [0, 1]$ of discrete S-shaped grid cones on $x$. -/
def sShapedGridConeUnion (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {θ | ∃ f ∈ sShapedClass, ∀ i, f (x i) = θ i}

/-- Definitional expansion of `ProbabilityTheory.sShapedGridConeUnion`. -/
theorem sShapedGridConeUnion_def (x : Fin n → ℝ) :
    sShapedGridConeUnion x = {θ | ∃ f ∈ sShapedClass, ∀ i, f (x i) = θ i} := by rfl

/-- Membership characterization for `ProbabilityTheory.sShapedGridConeUnion`. -/
@[simp, grind =]
theorem mem_sShapedGridConeUnion_iff (x : Fin n → ℝ) (θ : Fin n → ℝ) :
    θ ∈ sShapedGridConeUnion x ↔ ∃ f ∈ sShapedClass, ∀ i, f (x i) = θ i := Iff.rfl

/-- `sShapedGridConeUnion x` is the union of `sShapedGridCone m x` over $m \in [0, 1]$. -/
theorem sShapedGridConeUnion_eq_iUnion (x : Fin n → ℝ) :
    sShapedGridConeUnion x = ⋃ m ∈ Set.Icc (0 : ℝ) 1, sShapedGridCone m x := by
  ext θ
  simp only [mem_sShapedGridConeUnion_iff, mem_sShapedClass_iff, isSShaped_def,
    Set.mem_iUnion, mem_sShapedGridCone_iff, mem_sShapedClassAt_iff]
  constructor
  · rintro ⟨f, ⟨m, hm⟩, hf⟩
    have hm_at : IsSShapedAt m f := hm
    rw [isSShapedAt_def] at hm
    exact ⟨m, hm.mem_Icc, f, hm_at, hf⟩
  · rintro ⟨m, _, f, hm, hf⟩
    exact ⟨f, ⟨m, hm⟩, hf⟩

/-- The cone of vectors $\theta \in \mathbb{R}^n$ with nonnegative nondecreasing grid slopes on
$x$. -/
def incConvexCone (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {θ | (∀ k, k + 1 < n → 0 ≤ gridSlope x θ k) ∧
    (∀ k, k + 2 < n → gridSlope x θ k ≤ gridSlope x θ (k + 1))}

/-- Definitional expansion of `ProbabilityTheory.incConvexCone`. -/
theorem incConvexCone_def (x : Fin n → ℝ) :
    incConvexCone x =
      {θ | (∀ k, k + 1 < n → 0 ≤ gridSlope x θ k) ∧
        (∀ k, k + 2 < n → gridSlope x θ k ≤ gridSlope x θ (k + 1))} := by rfl

/-- Membership characterization for `ProbabilityTheory.incConvexCone`. -/
@[simp, grind =]
theorem mem_incConvexCone_iff (x : Fin n → ℝ) (θ : Fin n → ℝ) :
    θ ∈ incConvexCone x ↔
      (∀ k, k + 1 < n → 0 ≤ gridSlope x θ k) ∧
        (∀ k, k + 2 < n → gridSlope x θ k ≤ gridSlope x θ (k + 1)) := Iff.rfl

/-- The cone of vectors $\theta \in \mathbb{R}^n$ with nonnegative nonincreasing grid slopes on
$x$. -/
def incConcaveCone (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {θ | (∀ k, k + 1 < n → 0 ≤ gridSlope x θ k) ∧
    (∀ k, k + 2 < n → gridSlope x θ (k + 1) ≤ gridSlope x θ k)}

/-- Definitional expansion of `ProbabilityTheory.incConcaveCone`. -/
theorem incConcaveCone_def (x : Fin n → ℝ) :
    incConcaveCone x =
      {θ | (∀ k, k + 1 < n → 0 ≤ gridSlope x θ k) ∧
        (∀ k, k + 2 < n → gridSlope x θ (k + 1) ≤ gridSlope x θ k)} := by rfl

/-- Membership characterization for `ProbabilityTheory.incConcaveCone`. -/
@[simp, grind =]
theorem mem_incConcaveCone_iff (x : Fin n → ℝ) (θ : Fin n → ℝ) :
    θ ∈ incConcaveCone x ↔
      (∀ k, k + 1 < n → 0 ≤ gridSlope x θ k) ∧
        (∀ k, k + 2 < n → gridSlope x θ (k + 1) ≤ gridSlope x θ k) := Iff.rfl

/-- Piecewise affine interpolants on grid $x$ whose grid values agree with some function in
`sShapedClassAt m`. -/
noncomputable def sShapedGridClass (m : ℝ) (x : Fin n → ℝ) : Set (ℝ → ℝ) :=
  {f ∈ piecewiseAffineGrid x | ∃ g ∈ sShapedClassAt m, ∀ i, f (x i) = g (x i)}

/-- Definitional expansion of `ProbabilityTheory.sShapedGridClass`. -/
theorem sShapedGridClass_def (m : ℝ) (x : Fin n → ℝ) :
    sShapedGridClass m x =
      {f ∈ piecewiseAffineGrid x | ∃ g ∈ sShapedClassAt m, ∀ i, f (x i) = g (x i)} := by rfl

/-- Membership characterization for `ProbabilityTheory.sShapedGridClass`. -/
@[simp, grind =]
theorem mem_sShapedGridClass_iff (m : ℝ) (x : Fin n → ℝ) (f : ℝ → ℝ) :
    f ∈ sShapedGridClass m x ↔
      f ∈ piecewiseAffineGrid x ∧ ∃ g ∈ sShapedClassAt m, ∀ i, f (x i) = g (x i) := Iff.rfl

/-- The class of S-shaped piecewise affine functions on grid $x$. -/
noncomputable def sShapedGridClassUnion (x : Fin n → ℝ) : Set (ℝ → ℝ) :=
  sShapedClass ∩ piecewiseAffineGrid x

/-- Definitional expansion of `ProbabilityTheory.sShapedGridClassUnion`. -/
theorem sShapedGridClassUnion_def (x : Fin n → ℝ) :
    sShapedGridClassUnion x = sShapedClass ∩ piecewiseAffineGrid x := by rfl

/-- Membership characterization for `ProbabilityTheory.sShapedGridClassUnion`. -/
@[simp, grind =]
theorem mem_sShapedGridClassUnion_iff (x : Fin n → ℝ) (f : ℝ → ℝ) :
    f ∈ sShapedGridClassUnion x ↔ f ∈ sShapedClass ∧ f ∈ piecewiseAffineGrid x := Iff.rfl

/-! ### Private shape and slope helpers -/

private lemma gridSlope_nonneg_of_monotoneOn {x : Fin n → ℝ} (hx : StrictMono x)
    {f : ℝ → ℝ} {s : Set ℝ} (hf : MonotoneOn f s) (hxs : ∀ i, x i ∈ s) {θ : Fin n → ℝ}
    (hθ : ∀ i, f (x i) = θ i) {k : ℕ} (hk : k + 1 < n) : 0 ≤ gridSlope x θ k := by
  rw [gridSlope_of_lt x θ hk, ← hθ ⟨k + 1, hk⟩, ← hθ ⟨k, by omega⟩]
  have hlt : x ⟨k, by omega⟩ < x ⟨k + 1, hk⟩ := hx (Fin.mk_lt_mk.mpr (by omega))
  exact div_nonneg (sub_nonneg.mpr (hf (hxs _) (hxs _) hlt.le)) (sub_pos.mpr hlt).le

private lemma gridSlope_mono_of_convexOn {x : Fin n → ℝ} (hx : StrictMono x)
    {f : ℝ → ℝ} {s : Set ℝ} (hf : ConvexOn ℝ s f) {θ : Fin n → ℝ} (hθ : ∀ i, f (x i) = θ i)
    {k : ℕ} (hk : k + 2 < n) (hxk : x ⟨k, by omega⟩ ∈ s) (hxk2 : x ⟨k + 2, hk⟩ ∈ s) :
    gridSlope x θ k ≤ gridSlope x θ (k + 1) := by
  have h1 : x ⟨k, by omega⟩ < x ⟨k + 1, by omega⟩ := hx (Fin.mk_lt_mk.mpr (by omega))
  have h2 : x ⟨k + 1, by omega⟩ < x ⟨k + 2, hk⟩ := hx (Fin.mk_lt_mk.mpr (by omega))
  have hslope := hf.slope_mono_adjacent hxk hxk2 h1 h2
  rw [hθ ⟨k, by omega⟩, hθ ⟨k + 1, by omega⟩, hθ ⟨k + 2, hk⟩] at hslope
  rwa [gridSlope_of_lt x θ (by omega), gridSlope_of_lt x θ hk]

private lemma gridSlope_anti_of_concaveOn {x : Fin n → ℝ} (hx : StrictMono x)
    {f : ℝ → ℝ} {s : Set ℝ} (hf : ConcaveOn ℝ s f) {θ : Fin n → ℝ} (hθ : ∀ i, f (x i) = θ i)
    {k : ℕ} (hk : k + 2 < n) (hxk : x ⟨k, by omega⟩ ∈ s) (hxk2 : x ⟨k + 2, hk⟩ ∈ s) :
    gridSlope x θ (k + 1) ≤ gridSlope x θ k := by
  have hnegθ : ∀ i, (-f) (x i) = (-θ) i := fun i ↦ by simp [Pi.neg_apply, hθ i]
  have hmono := gridSlope_mono_of_convexOn hx hf.neg hnegθ hk hxk hxk2
  rw [gridSlope_of_lt x (-θ) hk, gridSlope_of_lt x (-θ) (by omega)] at hmono
  rw [gridSlope_of_lt x θ hk, gridSlope_of_lt x θ (by omega)]
  have h01 : ((-θ) ⟨k + 1, by omega⟩ - (-θ) ⟨k, by omega⟩) /
      (x ⟨k + 1, by omega⟩ - x ⟨k, by omega⟩) =
      -((θ ⟨k + 1, by omega⟩ - θ ⟨k, by omega⟩) /
        (x ⟨k + 1, by omega⟩ - x ⟨k, by omega⟩)) := by
    simp only [Pi.neg_apply]; ring
  have h12 : ((-θ) ⟨k + 1 + 1, hk⟩ - (-θ) ⟨k + 1, by omega⟩) /
      (x ⟨k + 1 + 1, hk⟩ - x ⟨k + 1, by omega⟩) =
      -((θ ⟨k + 1 + 1, hk⟩ - θ ⟨k + 1, by omega⟩) /
        (x ⟨k + 1 + 1, hk⟩ - x ⟨k + 1, by omega⟩)) := by
    simp only [Pi.neg_apply]; ring
  linarith

private lemma continuous_gridSlope (x : Fin n → ℝ) (k : ℕ) :
    Continuous (fun θ : Fin n → ℝ ↦ gridSlope x θ k) := by
  by_cases hk : k + 1 < n
  · have hfn : (fun θ : Fin n → ℝ ↦ gridSlope x θ k) =
        fun θ ↦ (θ ⟨k + 1, hk⟩ - θ ⟨k, by omega⟩) /
          (x ⟨k + 1, hk⟩ - x ⟨k, by omega⟩) :=
      funext fun θ ↦ gridSlope_of_lt x θ hk
    rw [hfn]
    exact Continuous.div_const
      ((continuous_apply (⟨k + 1, hk⟩ : Fin n)).sub (continuous_apply (⟨k, by omega⟩ : Fin n))) _
  · have hfn : (fun θ : Fin n → ℝ ↦ gridSlope x θ k) = fun _ ↦ (0 : ℝ) :=
      funext fun θ ↦ gridSlope_of_ge x θ (by omega)
    rw [hfn]
    exact continuous_const

private lemma isClosedConvexCone_toLp_of {Θ : Set (Fin n → ℝ)}
    (hclosed : IsClosed Θ) (hconv : Convex ℝ Θ) (hzero : (0 : Fin n → ℝ) ∈ Θ)
    (hsmul : ∀ c : ℝ, 0 ≤ c → ∀ θ ∈ Θ, c • θ ∈ Θ) :
    Optimization.IsClosedConvexCone (WithLp.toLp 2 '' Θ) := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  have himage : (WithLp.toLp 2 '' Θ : Set (EuclideanSpace ℝ (Fin n))) = e ⁻¹' Θ := by
    ext z; simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨_, hx, h⟩ ↦ h ▸ hx, fun hz ↦ ⟨e z, hz, rfl⟩⟩
  rw [Optimization.isClosedConvexCone_iff]
  refine ⟨himage ▸ hclosed.preimage e.continuous, himage ▸ hconv.linear_preimage e.toLinearMap,
    ⟨0, hzero, rfl⟩, ?_⟩
  rintro c hc _ ⟨θ, hθ, rfl⟩
  exact ⟨c • θ, hsmul c hc θ hθ, rfl⟩

/-! ### Slope, hinge-basis, and grid-point characterizations -/

/-- For any grid $x \in \mathbb{R}^n$, $\theta \in \mathrm{incConvexCone}(x)$ if and only if all
non-constant primal hinge coefficients ($l \ge 1$) are nonnegative. -/
theorem mem_incConvexCone_iff_primalCoeff_nonneg {x : Fin n → ℝ} (θ : Fin n → ℝ) :
    θ ∈ incConvexCone x ↔ ∀ l : Fin n, 1 ≤ l.val → 0 ≤ primalCoeff x θ l := by
  rw [mem_incConvexCone_iff]
  constructor
  · rintro ⟨hmono, hconv⟩ l hl
    by_cases h1 : l.val = 1
    · rw [primalCoeff_one x θ h1]
      exact hmono 0 (by omega)
    · rw [primalCoeff_ge_two x θ (by omega)]
      have hle := hconv (l.val - 2) (by omega)
      rw [show l.val - 2 + 1 = l.val - 1 by omega] at hle
      exact sub_nonneg.mpr hle
  · intro hcoeff
    have hconv : ∀ k, k + 2 < n → gridSlope x θ k ≤ gridSlope x θ (k + 1) := fun k hk ↦ by
      have hc := hcoeff ⟨k + 2, hk⟩ (by simp)
      rw [primalCoeff_ge_two x θ (by simp)] at hc
      simp only [show (⟨k + 2, hk⟩ : Fin n).val - 1 = k + 1 by simp,
        show (⟨k + 2, hk⟩ : Fin n).val - 2 = k by simp] at hc
      linarith
    refine ⟨fun k hk ↦ ?_, hconv⟩
    induction k with
    | zero =>
      have hc := hcoeff ⟨1, hk⟩ (by simp)
      rwa [primalCoeff_one x θ (by simp)] at hc
    | succ k ih =>
      exact le_trans (ih (by omega)) (hconv k hk)

/-- On a strictly increasing grid in $[0, 1]$, `incConvexCone x` coincides with
`sShapedGridCone 1 x`. -/
theorem incConvexCone_eq_sShapedGridCone_one {x : Fin n → ℝ} (hx : StrictMono x)
    (hx01 : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    incConvexCone x = sShapedGridCone 1 x := by
  ext θ
  rw [mem_incConvexCone_iff, mem_sShapedGridCone_iff]
  constructor
  · rintro ⟨hmono, hconv⟩
    refine ⟨piecewiseAffineInterp x θ, ?_, piecewiseAffineInterp_apply_grid hx θ⟩
    rw [mem_sShapedClassAt_iff, isSShapedAt_def, isSShapedOn_right_iff (by norm_num)]
    exact ⟨(monotone_piecewiseAffineInterp_iff_gridSlope_nonneg hx θ).mpr hmono |>.monotoneOn _,
      ((convexOn_univ_piecewiseAffineInterp_iff hx θ).mpr hconv).subset
        (Set.subset_univ _) (convex_Icc 0 1)⟩
  · rintro ⟨f, hf, hθ⟩
    rw [mem_sShapedClassAt_iff, isSShapedAt_def, isSShapedOn_right_iff (by norm_num)] at hf
    exact ⟨fun _ hk ↦ gridSlope_nonneg_of_monotoneOn hx hf.1 hx01 hθ hk,
      fun _ hk ↦ gridSlope_mono_of_convexOn hx hf.2 hθ hk (hx01 _) (hx01 _)⟩

/-- On a strictly increasing grid in $[0, 1]$, `incConcaveCone x` coincides with
`sShapedGridCone 0 x`. -/
theorem incConcaveCone_eq_sShapedGridCone_zero {x : Fin n → ℝ} (hx : StrictMono x)
    (hx01 : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    incConcaveCone x = sShapedGridCone 0 x := by
  ext θ
  rw [mem_incConcaveCone_iff, mem_sShapedGridCone_iff]
  constructor
  · rintro ⟨hmono, hconc⟩
    refine ⟨piecewiseAffineInterp x θ, ?_, piecewiseAffineInterp_apply_grid hx θ⟩
    rw [mem_sShapedClassAt_iff, isSShapedAt_def, isSShapedOn_left_iff (by norm_num)]
    exact ⟨(monotone_piecewiseAffineInterp_iff_gridSlope_nonneg hx θ).mpr hmono |>.monotoneOn _,
      ((concaveOn_univ_piecewiseAffineInterp_iff hx θ).mpr hconc).subset
        (Set.subset_univ _) (convex_Icc 0 1)⟩
  · rintro ⟨f, hf, hθ⟩
    rw [mem_sShapedClassAt_iff, isSShapedAt_def, isSShapedOn_left_iff (by norm_num)] at hf
    exact ⟨fun _ hk ↦ gridSlope_nonneg_of_monotoneOn hx hf.1 hx01 hθ hk,
      fun _ hk ↦ gridSlope_anti_of_concaveOn hx hf.2 hθ hk (hx01 _) (hx01 _)⟩

/-- Exact slope characterization of `sShapedGridCone (x j) x` when the inflection point $m = x_j$
is a grid node. -/
theorem mem_sShapedGridCone_grid_iff {x : Fin n → ℝ} (hx : StrictMono x)
    (hx01 : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (j : Fin n) (θ : Fin n → ℝ) :
    θ ∈ sShapedGridCone (x j) x ↔
      (∀ k, k + 1 < n → 0 ≤ gridSlope x θ k) ∧
      (∀ k, k + 1 < j.val → gridSlope x θ k ≤ gridSlope x θ (k + 1)) ∧
      (∀ k, j.val ≤ k → k + 2 < n → gridSlope x θ (k + 1) ≤ gridSlope x θ k) := by
  rw [mem_sShapedGridCone_iff]
  constructor
  · rintro ⟨f, hf, hθ⟩
    rw [mem_sShapedClassAt_iff, isSShapedAt_def, isSShapedOn_def] at hf
    rcases hf with ⟨_, hmono, hconv, hconc⟩
    refine ⟨fun _ hk ↦ gridSlope_nonneg_of_monotoneOn hx hmono hx01 hθ hk,
      fun k hk ↦ ?_, fun k hjk hk ↦ ?_⟩
    · have hxk : x ⟨k, by omega⟩ ∈ Set.Icc (0 : ℝ) (x j) :=
        ⟨(hx01 ⟨k, by omega⟩).1, hx.monotone (Fin.mk_le_mk.mpr (by omega))⟩
      have hxk2 : x ⟨k + 2, by omega⟩ ∈ Set.Icc (0 : ℝ) (x j) :=
        ⟨(hx01 ⟨k + 2, by omega⟩).1, hx.monotone (Fin.mk_le_mk.mpr (by omega))⟩
      exact gridSlope_mono_of_convexOn hx hconv hθ (by omega) hxk hxk2
    · have hxk : x ⟨k, by omega⟩ ∈ Set.Icc (x j) 1 :=
        ⟨hx.monotone (Fin.mk_le_mk.mpr hjk), (hx01 ⟨k, by omega⟩).2⟩
      have hxk2 : x ⟨k + 2, hk⟩ ∈ Set.Icc (x j) 1 :=
        ⟨hx.monotone (Fin.mk_le_mk.mpr (by omega)), (hx01 ⟨k + 2, hk⟩).2⟩
      exact gridSlope_anti_of_concaveOn hx hconc hθ hk hxk hxk2
  · rintro ⟨hmono, hleft, hright⟩
    refine ⟨piecewiseAffineInterp x θ, ?_, piecewiseAffineInterp_apply_grid hx θ⟩
    rw [mem_sShapedClassAt_iff, isSShapedAt_def, isSShapedOn_def]
    exact ⟨hx01 j,
      (monotone_piecewiseAffineInterp_iff_gridSlope_nonneg hx θ).mpr hmono |>.monotoneOn _,
      (convexOn_Iic_piecewiseAffineInterp_of_slopes hx θ j hleft).subset
        Set.Icc_subset_Iic_self (convex_Icc 0 (x j)),
      (concaveOn_Ici_piecewiseAffineInterp_of_slopes hx θ j hright).subset
        Set.Icc_subset_Ici_self (convex_Icc (x j) 1)⟩

/-- At every grid node $x_j$, `sShapedGridClass (x j) x` coincides with
`sShapedClassAt (x j) ∩ piecewiseAffineGrid x`. -/
theorem sShapedGridClass_eq_inter_at_grid {x : Fin n → ℝ} (hx : StrictMono x)
    (hx01 : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (j : Fin n) :
    sShapedGridClass (x j) x = sShapedClassAt (x j) ∩ piecewiseAffineGrid x := by
  ext f
  rw [mem_sShapedGridClass_iff, Set.mem_inter_iff]
  constructor
  · rintro ⟨hf_grid, g, hg, hfg⟩
    rcases (mem_piecewiseAffineGrid_iff x f).mp hf_grid with ⟨θ, rfl⟩
    have hθ_mem : θ ∈ sShapedGridCone (x j) x := by
      rw [mem_sShapedGridCone_iff]
      refine ⟨g, hg, fun i ↦ ?_⟩
      rw [← hfg i, piecewiseAffineInterp_apply_grid hx θ i]
    obtain ⟨hmono, hleft, hright⟩ := (mem_sShapedGridCone_grid_iff hx hx01 j θ).mp hθ_mem
    refine ⟨?_, hf_grid⟩
    rw [mem_sShapedClassAt_iff, isSShapedAt_def, isSShapedOn_def]
    exact ⟨hx01 j,
      (monotone_piecewiseAffineInterp_iff_gridSlope_nonneg hx θ).mpr hmono |>.monotoneOn _,
      (convexOn_Iic_piecewiseAffineInterp_of_slopes hx θ j hleft).subset
        Set.Icc_subset_Iic_self (convex_Icc 0 (x j)),
      (concaveOn_Ici_piecewiseAffineInterp_of_slopes hx θ j hright).subset
        Set.Icc_subset_Ici_self (convex_Icc (x j) 1)⟩
  · rintro ⟨hf_at, hf_grid⟩
    exact ⟨hf_grid, f, hf_at, fun _ ↦ rfl⟩

/-- On a strictly increasing grid, `piecewiseAffineInterp x θ` lies in `sShapedGridClass m x` if
and only if $\theta \in \mathrm{sShapedGridCone}(m, x)$. -/
theorem piecewiseAffineInterp_mem_sShapedGridClass_iff {x : Fin n → ℝ} (hx : StrictMono x)
    (m : ℝ) (θ : Fin n → ℝ) :
    piecewiseAffineInterp x θ ∈ sShapedGridClass m x ↔ θ ∈ sShapedGridCone m x := by
  rw [mem_sShapedGridClass_iff, mem_sShapedGridCone_iff]
  refine ⟨fun ⟨_, g, hg, hfg⟩ ↦ ⟨g, hg, fun i ↦ (hfg i).symm.trans
    (piecewiseAffineInterp_apply_grid hx θ i)⟩,
    fun ⟨g, hg, hθ⟩ ↦ ⟨piecewiseAffineInterp_mem_piecewiseAffineGrid x θ, g, hg,
      fun i ↦ (piecewiseAffineInterp_apply_grid hx θ i).trans (hθ i).symm⟩⟩

/-! ### Closed convex cone structure for `incConvexCone` and `incConcaveCone` -/

/-- `incConvexCone x` is closed in $\mathbb{R}^n$. -/
theorem isClosed_incConvexCone (x : Fin n → ℝ) : IsClosed (incConvexCone x) := by
  have heq : incConvexCone x =
      (⋂ k, ⋂ _ : k + 1 < n, {θ | 0 ≤ gridSlope x θ k}) ∩
        (⋂ k, ⋂ _ : k + 2 < n, {θ | gridSlope x θ k ≤ gridSlope x θ (k + 1)}) := by
    ext θ; simp [mem_incConvexCone_iff]
  rw [heq]
  exact (isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (continuous_gridSlope x k)).inter
    (isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_gridSlope x k) (continuous_gridSlope x (k + 1)))

/-- `incConvexCone x` is convex over $\mathbb{R}$. -/
theorem convex_incConvexCone (x : Fin n → ℝ) : Convex ℝ (incConvexCone x) := by
  intro θ₁ hθ₁ θ₂ hθ₂ a b ha hb _
  rw [mem_incConvexCone_iff] at hθ₁ hθ₂ ⊢
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [gridSlope_add, gridSlope_smul, gridSlope_smul]
    exact add_nonneg (mul_nonneg ha (hθ₁.1 k hk)) (mul_nonneg hb (hθ₂.1 k hk))
  · simp only [gridSlope_add, gridSlope_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hθ₁.2 k hk) ha)
      (mul_le_mul_of_nonneg_left (hθ₂.2 k hk) hb)

/-- The zero vector belongs to `incConvexCone x`. -/
theorem zero_mem_incConvexCone (x : Fin n → ℝ) : (0 : Fin n → ℝ) ∈ incConvexCone x := by
  rw [mem_incConvexCone_iff]; simp

/-- `incConvexCone x` is nonempty. -/
theorem nonempty_incConvexCone (x : Fin n → ℝ) : (incConvexCone x).Nonempty :=
  ⟨0, zero_mem_incConvexCone x⟩

/-- `incConvexCone x` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_incConvexCone (x : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) {θ : Fin n → ℝ}
    (hθ : θ ∈ incConvexCone x) : c • θ ∈ incConvexCone x := by
  rw [mem_incConvexCone_iff] at hθ ⊢
  exact ⟨fun k hk ↦ by rw [gridSlope_smul]; exact mul_nonneg hc (hθ.1 k hk),
    fun k hk ↦ by rw [gridSlope_smul,
      gridSlope_smul]; exact mul_le_mul_of_nonneg_left (hθ.2 k hk) hc⟩

/-- `incConvexCone x` is closed under adding any constant vector. -/
theorem add_const_mem_incConvexCone (x : Fin n → ℝ) {θ : Fin n → ℝ} (hθ : θ ∈ incConvexCone x)
    (c : ℝ) : (fun i ↦ θ i + c) ∈ incConvexCone x := by
  rw [show (fun i ↦ θ i + c) = θ + fun _ ↦ c from rfl, mem_incConvexCone_iff]
  rw [mem_incConvexCone_iff] at hθ
  simpa [gridSlope_add, gridSlope_const] using hθ

/-- The Euclidean image of `incConvexCone x` is a closed convex cone. -/
theorem isClosedConvexCone_toLp_incConvexCone (x : Fin n → ℝ) :
    Optimization.IsClosedConvexCone (WithLp.toLp 2 '' incConvexCone x) :=
  isClosedConvexCone_toLp_of (isClosed_incConvexCone x) (convex_incConvexCone x)
    (zero_mem_incConvexCone x) (fun _ hc _ hθ ↦ smul_mem_incConvexCone x hc hθ)

/-- `incConcaveCone x` is closed in $\mathbb{R}^n$. -/
theorem isClosed_incConcaveCone (x : Fin n → ℝ) : IsClosed (incConcaveCone x) := by
  have heq : incConcaveCone x =
      (⋂ k, ⋂ _ : k + 1 < n, {θ | 0 ≤ gridSlope x θ k}) ∩
        (⋂ k, ⋂ _ : k + 2 < n, {θ | gridSlope x θ (k + 1) ≤ gridSlope x θ k}) := by
    ext θ; simp [mem_incConcaveCone_iff]
  rw [heq]
  exact (isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (continuous_gridSlope x k)).inter
    (isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_gridSlope x (k + 1)) (continuous_gridSlope x k))

/-- `incConcaveCone x` is convex over $\mathbb{R}$. -/
theorem convex_incConcaveCone (x : Fin n → ℝ) : Convex ℝ (incConcaveCone x) := by
  intro θ₁ hθ₁ θ₂ hθ₂ a b ha hb _
  rw [mem_incConcaveCone_iff] at hθ₁ hθ₂ ⊢
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [gridSlope_add, gridSlope_smul, gridSlope_smul]
    exact add_nonneg (mul_nonneg ha (hθ₁.1 k hk)) (mul_nonneg hb (hθ₂.1 k hk))
  · simp only [gridSlope_add, gridSlope_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hθ₁.2 k hk) ha)
      (mul_le_mul_of_nonneg_left (hθ₂.2 k hk) hb)

/-- The zero vector belongs to `incConcaveCone x`. -/
theorem zero_mem_incConcaveCone (x : Fin n → ℝ) : (0 : Fin n → ℝ) ∈ incConcaveCone x := by
  rw [mem_incConcaveCone_iff]; simp

/-- `incConcaveCone x` is nonempty. -/
theorem nonempty_incConcaveCone (x : Fin n → ℝ) : (incConcaveCone x).Nonempty :=
  ⟨0, zero_mem_incConcaveCone x⟩

/-- `incConcaveCone x` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_incConcaveCone (x : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) {θ : Fin n → ℝ}
    (hθ : θ ∈ incConcaveCone x) : c • θ ∈ incConcaveCone x := by
  rw [mem_incConcaveCone_iff] at hθ ⊢
  exact ⟨fun k hk ↦ by rw [gridSlope_smul]; exact mul_nonneg hc (hθ.1 k hk),
    fun k hk ↦ by rw [gridSlope_smul,
      gridSlope_smul]; exact mul_le_mul_of_nonneg_left (hθ.2 k hk) hc⟩

/-- `incConcaveCone x` is closed under adding any constant vector. -/
theorem add_const_mem_incConcaveCone (x : Fin n → ℝ) {θ : Fin n → ℝ} (hθ : θ ∈ incConcaveCone x)
    (c : ℝ) : (fun i ↦ θ i + c) ∈ incConcaveCone x := by
  rw [show (fun i ↦ θ i + c) = θ + fun _ ↦ c from rfl, mem_incConcaveCone_iff]
  rw [mem_incConcaveCone_iff] at hθ
  simpa [gridSlope_add, gridSlope_const] using hθ

/-- The Euclidean image of `incConcaveCone x` is a closed convex cone. -/
theorem isClosedConvexCone_toLp_incConcaveCone (x : Fin n → ℝ) :
    Optimization.IsClosedConvexCone (WithLp.toLp 2 '' incConcaveCone x) :=
  isClosedConvexCone_toLp_of (isClosed_incConcaveCone x) (convex_incConcaveCone x)
    (zero_mem_incConcaveCone x) (fun _ hc _ hθ ↦ smul_mem_incConcaveCone x hc hθ)

/-! ### Basis vector membership and compiled witness -/

/-- On a nonempty strictly increasing grid $x$, the last standard basis vector $e_{n-1}$ lies in
`incConvexCone x`. -/
theorem lastBasis_mem_incConvexCone {x : Fin n → ℝ} (hx : StrictMono x) [NeZero n] :
    Pi.single ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ (1 : ℝ) ∈ incConvexCone x := by
  set j : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
  set e : Fin n → ℝ := Pi.single j (1 : ℝ)
  have hslope_nn : ∀ k, k + 1 < n → 0 ≤ gridSlope x e k := fun k hk ↦ by
    rw [gridSlope_of_lt x e hk]
    have hden : 0 < x ⟨k + 1, hk⟩ - x ⟨k, by omega⟩ :=
      sub_pos.mpr (hx (Fin.mk_lt_mk.mpr (by omega)))
    have hk_eq : (⟨k, by omega⟩ : Fin n) ≠ j := fun h ↦ by
      have := congrArg Fin.val h; simp [j] at this; omega
    have hek : e ⟨k, by omega⟩ = 0 := Pi.single_eq_of_ne hk_eq 1
    rw [hek, sub_zero]
    by_cases hk1 : (⟨k + 1, hk⟩ : Fin n) = j
    · have hek1 : e ⟨k + 1, hk⟩ = 1 := by simp [e, hk1]
      rw [hek1]; positivity
    · have hek1 : e ⟨k + 1, hk⟩ = 0 := Pi.single_eq_of_ne hk1 1
      rw [hek1]; positivity
  rw [mem_incConvexCone_iff]
  refine ⟨hslope_nn, fun k hk ↦ ?_⟩
  have h0 : gridSlope x e k = 0 := by
    rw [gridSlope_of_lt x e (by omega)]
    have ha : (⟨k + 1, by omega⟩ : Fin n) ≠ j := fun h ↦ by
      have := congrArg Fin.val h; simp [j] at this; omega
    have hb : (⟨k, by omega⟩ : Fin n) ≠ j := fun h ↦ by
      have := congrArg Fin.val h; simp [j] at this; omega
    have hea : e ⟨k + 1, by omega⟩ = 0 := Pi.single_eq_of_ne ha 1
    have heb : e ⟨k, by omega⟩ = 0 := Pi.single_eq_of_ne hb 1
    rw [hea, heb, sub_self, zero_div]
  rw [h0]
  exact hslope_nn (k + 1) hk

/-- On a nonempty strictly increasing grid $x$, the negated first standard basis vector $-e_0$
lies in `incConcaveCone x`. -/
theorem neg_firstBasis_mem_incConcaveCone {x : Fin n → ℝ} (hx : StrictMono x) [NeZero n] :
    -(Pi.single ⟨0, NeZero.pos n⟩ (1 : ℝ)) ∈ incConcaveCone x := by
  set j : Fin n := ⟨0, NeZero.pos n⟩
  set e : Fin n → ℝ := -(Pi.single j (1 : ℝ))
  have hslope_nn : ∀ k, k + 1 < n → 0 ≤ gridSlope x e k := fun k hk ↦ by
    rw [gridSlope_of_lt x e hk]
    have hden : 0 < x ⟨k + 1, hk⟩ - x ⟨k, by omega⟩ :=
      sub_pos.mpr (hx (Fin.mk_lt_mk.mpr (by omega)))
    have hk1_ne : (⟨k + 1, hk⟩ : Fin n) ≠ j := fun h ↦ by
      have := congrArg Fin.val h; simp [j] at this
    have hek1 : e ⟨k + 1, hk⟩ = 0 := by
      simp [e, Pi.single_eq_of_ne hk1_ne]
    rw [hek1, zero_sub]
    by_cases hk0 : (⟨k, by omega⟩ : Fin n) = j
    · have hek0 : e ⟨k, by omega⟩ = -1 := by
        simp [e, hk0]
      rw [hek0]; positivity
    · have hek0 : e ⟨k, by omega⟩ = 0 := by
        simp [e, Pi.single_eq_of_ne hk0]
      rw [hek0]; positivity
  rw [mem_incConcaveCone_iff]
  refine ⟨hslope_nn, fun k hk ↦ ?_⟩
  have h0 : gridSlope x e (k + 1) = 0 := by
    rw [gridSlope_of_lt x e hk]
    have ha : (⟨k + 2, hk⟩ : Fin n) ≠ j := fun h ↦ by
      have := congrArg Fin.val h; simp [j] at this
    have hb : (⟨k + 1, by omega⟩ : Fin n) ≠ j := fun h ↦ by
      have := congrArg Fin.val h; simp [j] at this
    simp [e, ha, hb]
  rw [h0]
  exact hslope_nn k (by omega)

/-- Positive witness: $(0, 1, 3) \in \mathrm{incConvexCone}(0, 1/2, 1)$. -/
theorem witness_mem_incConvexCone_fin3 :
    (![0, 1, 3] : Fin 3 → ℝ) ∈ incConvexCone ![0, 1 / 2, 1] := by
  rw [mem_incConvexCone_iff]
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have hlt : k < 2 := by omega
    interval_cases k <;>
      · rw [gridSlope_of_lt _ _ hk]
        norm_num
  · rw [show k = 0 by omega, gridSlope_of_lt _ _ (by omega), gridSlope_of_lt _ _ (by omega)]
    norm_num

end GridConesAndClasses

end ProbabilityTheory
