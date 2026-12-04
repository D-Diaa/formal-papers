module

public import PaperLib.Analysis.Normed.TwoNormedSpace.Basic

import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Bounded Bilinear 2-Functionals, Hahn--Banach Duality, and Directional Best Approximation

This module develops the duality and directional best-approximation theory for linear `2`-normed
spaces over normed fields `𝕜` (specializing to `RCLike 𝕜` for local convexity, Hahn--Banach
extension, and strict convexity). Given a subset `Y : Set E`, a point `x₀ : E`, and a fixed
direction `b : E`, `PaperLib.NormedSpace.twoInfDist 𝕜 x₀ Y b` is the directional infimal
`2`-distance `\inf_{y ∈ Y} ‖x₀ - y, b‖`, and `PaperLib.NormedSpace.twoMetricProjSet 𝕜 Y b x₀` is
the set of `b`-directional best approximations to `x₀` in `Y`.

Following White (1969), Gähler (1969), Franzen (1972), Diminnie--Gähler--White (1974), and
Cobzaș--Mustață (1998), we formalize bounded bilinear `2`-functionals on `A × B`, their
`2`-functional norm, the White--Cobzaș--Mustață norm-preserving Hahn--Banach extension and
directional separation theorems on `E × span 𝕜 {b}`, the dual extremal characterization of
directional best approximations, and strict-convexity uniqueness together with shear
non-uniqueness when the direction `b` lies in the approximating subspace.

## Main definitions

* `PaperLib.NormedSpace.twoInfDist`, `PaperLib.NormedSpace.twoMetricProjSet`: directional infimal
  `2`-distance and directional metric projection set.
* `PaperLib.NormedSpace.IsBoundedTwoFunctional`, `PaperLib.NormedSpace.twoFunctionalNorm`:
  bounded bilinear `2`-functionals on `A × B` and their operator `2`-norm.
* `PaperLib.NormedSpace.IsBoundedTwoFunctionalLeft`, `PaperLib.NormedSpace.twoFunctionalNormLeft`:
  whole-space first-argument boundedness and operator `2`-norm on `E × B`.

## Main results

* `PaperLib.NormedSpace.abs_twoInfDist_sub_le`, `PaperLib.NormedSpace.convex_twoMetricProjSet`,
  `PaperLib.IsCompact.exists_mem_twoMetricProjSet`,
  `PaperLib.Submodule.exists_mem_twoMetricProjSet_of_finiteDimensional`: Lipschitz continuity of
  directional distance, convexity of metric projection sets, compactness proximinality, and
  finite-dimensional subspace proximinality.
* `PaperLib.NormedSpace.norm_apply_le_twoFunctionalNorm`,
  `PaperLib.NormedSpace.apply_swap_eq_neg`, `PaperLib.NormedSpace.twoFunctionalNorm_eq_sSup_unit`,
  `PaperLib.NormedSpace.twoFunctionalNorm_eq_sSup_div`: fundamental norm bound, alternating
  property on `A × A`, and unit-ball and ratio supremum formulas.
* `PaperLib.NormedSpace.exists_extension_twoFunctional_span_singleton`,
  `PaperLib.NormedSpace.exists_extension_twoFunctionalLeft_span_singleton`,
  `PaperLib.NormedSpace.exists_twoFunctional_norm_one_eq_twoInfDist`,
  `PaperLib.NormedSpace.exists_twoFunctional_eq_one_norm_inv`,
  `PaperLib.NormedSpace.mem_twoMetricProjSet_iff_exists_twoFunctional`: White--Cobzaș--Mustață
  Hahn--Banach extension on `E × span 𝕜 {b}`, unit-norm and Cobzaș--Mustață distance-functional
  separation, and dual extremal characterization of directional best approximations.
* `PaperLib.NormedSpace.subsingleton_twoMetricProjSet_of_convex`,
  `PaperLib.IsCompact.existsUnique_mem_twoMetricProjSet_of_convex`,
  `PaperLib.Submodule.subsingleton_twoMetricProjSet_of_not_mem`,
  `PaperLib.Submodule.existsUnique_mem_twoMetricProjSet_of_finiteDimensional`,
  `PaperLib.Submodule.mem_twoMetricProjSet_add_smul_of_mem`: strict-convexity uniqueness of
  directional best approximations on convex sets and subspaces off the shear direction, and shear
  non-uniqueness when `b ∈ Y`.

## References

* A. G. White, Jr., *2-Banach spaces*, Math. Nachr. **42** (1969), 43–60.
* S. Gähler, *Über 2-Banach-Räume*, Math. Nachr. **42** (1969), 335–347.
* R. Franzen, *Best approximation in 2-normed spaces* (1972).
* C. Diminnie, S. Gähler, and A. White, *Strictly convex linear 2-normed spaces*,
  Math. Nachr. **59** (1974), 319–324.
* S. Cobzaș and C. Mustață, *Extension of bilinear operators and best approximation in
  2-normed spaces*, Studia Univ. Babeș-Bolyai Math. **43** (1998), 1–13.
-/

public section

open Filter Function Set
open scoped Topology

namespace PaperLib.NormedSpace

/-! ### Section 1: Directional infimal 2-distance and directional metric projections -/

/-- The **directional infimal `2`-distance** from `x₀ : E` to `Y : Set E` with respect to the
direction `b : E`: `δ_b(x₀, Y) = sInf ((fun y ↦ twoNorm 𝕜 (x₀ - y) b) '' Y)`. Defaults to `0`
when `Y` is empty. -/
@[expose]
noncomputable def twoInfDist (𝕜 : Type*) {E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TwoNormedSpace 𝕜 E] (x₀ : E) (Y : Set E) (b : E) : ℝ :=
  sInf ((fun y ↦ twoNorm 𝕜 (x₀ - y) b) '' Y)

/-- Definitional unfolding of `twoInfDist`. -/
theorem twoInfDist_def (𝕜 : Type*) {E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TwoNormedSpace 𝕜 E] (x₀ : E) (Y : Set E) (b : E) :
    twoInfDist 𝕜 x₀ Y b = sInf ((fun y ↦ twoNorm 𝕜 (x₀ - y) b) '' Y) := rfl

section DirectionalDistance

variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TwoNormedSpace 𝕜 E]

@[simp, grind =]
theorem twoInfDist_empty (x₀ b : E) : twoInfDist 𝕜 x₀ (∅ : Set E) b = 0 := by
  simp [twoInfDist_def]

@[simp, grind =]
theorem twoInfDist_singleton (x₀ y b : E) :
    twoInfDist 𝕜 x₀ ({y} : Set E) b = twoNorm 𝕜 (x₀ - y) b := by
  simp [twoInfDist_def]

@[simp, grind =]
theorem twoInfDist_zero_right (x₀ : E) (Y : Set E) : twoInfDist 𝕜 x₀ Y 0 = 0 := by
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · simp
  · rw [twoInfDist_def]
    have himg : ((fun y ↦ twoNorm 𝕜 (x₀ - y) 0) '' Y) = {0} := by
      ext r
      simp only [mem_image, twoNorm_zero_right, mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ by
        obtain ⟨y, hy⟩ := hY
        exact ⟨y, hy, h.symm⟩⟩
    rw [himg, csInf_singleton]

private lemma twoInfDist_image_bddBelow (x₀ : E) (Y : Set E) (b : E) :
    BddBelow ((fun y ↦ twoNorm 𝕜 (x₀ - y) b) '' Y) :=
  ⟨0, by rintro _ ⟨y, _, rfl⟩; exact twoNorm_nonneg (x₀ - y) b⟩

/-- Nonnegativity of `twoInfDist`. -/
theorem twoInfDist_nonneg {x₀ : E} {Y : Set E} {b : E} :
    0 ≤ twoInfDist 𝕜 x₀ Y b := by
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · simp
  · rw [twoInfDist_def]
    exact le_csInf (hY.image _) fun _ ⟨y, _, hy⟩ ↦ hy ▸ twoNorm_nonneg (x₀ - y) b

/-- The directional infimal `2`-distance is bounded above by the `2`-distance to any member of
`Y`. -/
theorem twoInfDist_le_of_mem {x₀ : E} {Y : Set E} {b y : E} (hy : y ∈ Y) :
    twoInfDist 𝕜 x₀ Y b ≤ twoNorm 𝕜 (x₀ - y) b :=
  csInf_le (twoInfDist_image_bddBelow (𝕜 := 𝕜) x₀ Y b) (mem_image_of_mem _ hy)

/-- If `x₀ ∈ Y`, then `twoInfDist 𝕜 x₀ Y b = 0`. -/
theorem twoInfDist_zero_of_mem {x₀ : E} {Y : Set E} {b : E} (hx₀ : x₀ ∈ Y) :
    twoInfDist 𝕜 x₀ Y b = 0 :=
  le_antisymm
    (by simpa using twoInfDist_le_of_mem (𝕜 := 𝕜) (x₀ := x₀) (b := b) hx₀)
    twoInfDist_nonneg

/-- Guarded lower-bound characterization of `twoInfDist` on a nonempty set `Y`. -/
theorem le_twoInfDist_iff {x₀ : E} {Y : Set E} {b : E} {r : ℝ} (hY : Y.Nonempty) :
    r ≤ twoInfDist 𝕜 x₀ Y b ↔ ∀ y ∈ Y, r ≤ twoNorm 𝕜 (x₀ - y) b := by
  rw [twoInfDist_def, le_csInf_iff (twoInfDist_image_bddBelow (𝕜 := 𝕜) x₀ Y b) (hY.image _)]
  simp

/-- Guarded strict upper-bound characterization of `twoInfDist` on a nonempty set `Y`. -/
theorem twoInfDist_lt_iff {x₀ : E} {Y : Set E} {b : E} {r : ℝ} (hY : Y.Nonempty) :
    twoInfDist 𝕜 x₀ Y b < r ↔ ∃ y ∈ Y, twoNorm 𝕜 (x₀ - y) b < r := by
  simpa [not_le] using (le_twoInfDist_iff (𝕜 := 𝕜) (x₀ := x₀) (b := b) (r := r) hY).not

/-- `1`-Lipschitz continuity of `x ↦ twoInfDist 𝕜 x Y b` in the directional `2`-seminorm for a
nonempty set `Y`. -/
theorem abs_twoInfDist_sub_le {x₁ x₂ : E} {Y : Set E} {b : E} (hY : Y.Nonempty) :
    |twoInfDist 𝕜 x₁ Y b - twoInfDist 𝕜 x₂ Y b| ≤ twoNorm 𝕜 (x₁ - x₂) b := by
  have hle : ∀ u v : E, twoInfDist 𝕜 u Y b - twoInfDist 𝕜 v Y b ≤ twoNorm 𝕜 (u - v) b := by
    intro u v
    have hsub : twoInfDist 𝕜 u Y b - twoNorm 𝕜 (u - v) b ≤ twoInfDist 𝕜 v Y b := by
      refine (le_twoInfDist_iff hY).mpr fun y hy ↦ ?_
      have htri : twoNorm 𝕜 (u - y) b ≤ twoNorm 𝕜 (u - v) b + twoNorm 𝕜 (v - y) b :=
        twoNorm_sub_le u v y b
      have hinf := twoInfDist_le_of_mem (𝕜 := 𝕜) (x₀ := u) (b := b) hy
      linarith
    linarith
  rw [abs_sub_le_iff]
  exact ⟨hle x₁ x₂, by simpa only [twoNorm_sub_rev x₂ x₁ b] using hle x₂ x₁⟩

end DirectionalDistance

/-- The **directional metric projection set** (set of `b`-directional best approximations) to
`x₀ : E` in `Y : Set E`: `{y ∈ Y | twoNorm 𝕜 (x₀ - y) b = twoInfDist 𝕜 x₀ Y b}`. -/
@[expose]
def twoMetricProjSet (𝕜 : Type*) {E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TwoNormedSpace 𝕜 E] (Y : Set E) (b x₀ : E) : Set E :=
  {y ∈ Y | twoNorm 𝕜 (x₀ - y) b = twoInfDist 𝕜 x₀ Y b}

/-- Definitional unfolding of `twoMetricProjSet`. -/
theorem twoMetricProjSet_def (𝕜 : Type*) {E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TwoNormedSpace 𝕜 E] (Y : Set E) (b x₀ : E) :
    twoMetricProjSet 𝕜 Y b x₀ = {y ∈ Y | twoNorm 𝕜 (x₀ - y) b = twoInfDist 𝕜 x₀ Y b} := rfl

section DirectionalProjection

variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TwoNormedSpace 𝕜 E]

@[simp, grind =]
theorem mem_twoMetricProjSet_iff {Y : Set E} {b x₀ y : E} :
    y ∈ twoMetricProjSet 𝕜 Y b x₀ ↔ y ∈ Y ∧ twoNorm 𝕜 (x₀ - y) b = twoInfDist 𝕜 x₀ Y b :=
  Iff.rfl

@[simp, grind =]
theorem twoMetricProjSet_empty (b x₀ : E) : twoMetricProjSet 𝕜 (∅ : Set E) b x₀ = ∅ := by
  ext y
  simp

/-- Every directional best approximation in `twoMetricProjSet 𝕜 Y b x₀` belongs to `Y`. -/
theorem twoMetricProjSet_subset (Y : Set E) (b x₀ : E) :
    twoMetricProjSet 𝕜 Y b x₀ ⊆ Y := fun _ hy ↦ hy.1

/-- Guarded characterization of `twoMetricProjSet` on a nonempty set `Y`. -/
theorem mem_twoMetricProjSet_iff_forall_le {Y : Set E} (hY : Y.Nonempty) {b x₀ y : E} :
    y ∈ twoMetricProjSet 𝕜 Y b x₀ ↔
      y ∈ Y ∧ ∀ z ∈ Y, twoNorm 𝕜 (x₀ - y) b ≤ twoNorm 𝕜 (x₀ - z) b := by
  rw [mem_twoMetricProjSet_iff]
  refine and_congr_right fun hy ↦ ⟨fun h z hz ↦ h ▸ twoInfDist_le_of_mem hz, fun h ↦ ?_⟩
  exact le_antisymm ((le_twoInfDist_iff hY).mpr h) (twoInfDist_le_of_mem hy)

/-- Any point `x₀ ∈ Y` is a `b`-directional best approximation to itself in `Y`. -/
theorem self_mem_twoMetricProjSet {Y : Set E} {b x₀ : E} (hx₀ : x₀ ∈ Y) :
    x₀ ∈ twoMetricProjSet 𝕜 Y b x₀ :=
  ⟨hx₀, by simp [twoInfDist_zero_of_mem hx₀]⟩

end DirectionalProjection

section DirectionalProjectionConvex

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TwoNormedSpace 𝕜 E]

private lemma twoNorm_real_smul_left (r : ℝ) (x b : E) :
    twoNorm 𝕜 (r • x) b = |r| * twoNorm 𝕜 x b := by
  rw [← algebraMap_smul 𝕜 r x, RCLike.algebraMap_eq_ofReal, twoNorm_smul_left, RCLike.norm_ofReal]

/-- Convexity of the directional metric projection set `twoMetricProjSet 𝕜 Y b x₀` whenever `Y` is
real-convex. -/
theorem convex_twoMetricProjSet {Y : Set E} (hY : Convex ℝ Y) (b x₀ : E) :
    Convex ℝ (twoMetricProjSet 𝕜 Y b x₀) := by
  rintro y₁ ⟨hy₁Y, hy₁d⟩ y₂ ⟨hy₂Y, hy₂d⟩ a c ha hc hac
  have hmY : a • y₁ + c • y₂ ∈ Y := hY hy₁Y hy₂Y ha hc hac
  refine ⟨hmY, le_antisymm ?_ (twoInfDist_le_of_mem hmY)⟩
  have hdiff : x₀ - (a • y₁ + c • y₂) = a • (x₀ - y₁) + c • (x₀ - y₂) := by
    calc
      x₀ - (a • y₁ + c • y₂) = (a + c) • x₀ - (a • y₁ + c • y₂) := by rw [hac, one_smul]
      _ = a • (x₀ - y₁) + c • (x₀ - y₂) := by
        rw [add_smul, smul_sub, smul_sub]
        abel
  calc
    twoNorm 𝕜 (x₀ - (a • y₁ + c • y₂)) b
      = twoNorm 𝕜 (a • (x₀ - y₁) + c • (x₀ - y₂)) b := by rw [hdiff]
    _ ≤ twoNorm 𝕜 (a • (x₀ - y₁)) b + twoNorm 𝕜 (c • (x₀ - y₂)) b := twoNorm_add_le _ _ b
    _ = |a| * twoNorm 𝕜 (x₀ - y₁) b + |c| * twoNorm 𝕜 (x₀ - y₂) b := by
        rw [twoNorm_real_smul_left, twoNorm_real_smul_left]
    _ = a * twoInfDist 𝕜 x₀ Y b + c * twoInfDist 𝕜 x₀ Y b := by
        rw [abs_of_nonneg ha, abs_of_nonneg hc, hy₁d, hy₂d]
    _ = twoInfDist 𝕜 x₀ Y b := by rw [← add_mul, hac, one_mul]

end DirectionalProjectionConvex

end PaperLib.NormedSpace

namespace PaperLib.IsCompact

open PaperLib.NormedSpace

/-- Every nonempty compact subset `Y` admits a `b`-directional best approximation to `x₀` in any
topology generated by `twoNormSeminormFamily 𝕜 E`. -/
theorem exists_mem_twoMetricProjSet {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TwoNormedSpace 𝕜 E] [TopologicalSpace E]
    (hws : WithSeminorms (twoNormSeminormFamily 𝕜 E)) {Y : Set E} (hY : IsCompact Y)
    (hne : Y.Nonempty) (b x₀ : E) :
    (twoMetricProjSet 𝕜 Y b x₀).Nonempty := by
  obtain ⟨y₀, hy₀Y, hmin⟩ :=
    hY.exists_isMinOn hne (continuous_twoNorm_sub_left hws x₀ b).continuousOn
  exact ⟨y₀, (mem_twoMetricProjSet_iff_forall_le hne).mpr ⟨hy₀Y, fun z hz ↦ hmin hz⟩⟩

end PaperLib.IsCompact

namespace PaperLib.Submodule

open PaperLib.NormedSpace

section TwoInfDistSubmodule

variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TwoNormedSpace 𝕜 E]

/-- Translating the target point by an element `y₀ ∈ Y` of a submodule preserves `twoInfDist`. -/
theorem twoInfDist_sub_of_mem (Y : Submodule 𝕜 E) {x₀ y₀ b : E} (hy₀ : y₀ ∈ Y) :
    twoInfDist 𝕜 (x₀ - y₀) (Y : Set E) b = twoInfDist 𝕜 x₀ (Y : Set E) b := by
  have hY : (Y : Set E).Nonempty := ⟨0, Y.zero_mem⟩
  refine le_antisymm ?_ ?_
  · refine (le_twoInfDist_iff hY).mpr fun y hy ↦ ?_
    have hle := twoInfDist_le_of_mem (𝕜 := 𝕜) (x₀ := x₀ - y₀) (b := b) (Y.sub_mem hy hy₀)
    have hdiff : (x₀ - y₀) - (y - y₀) = x₀ - y := by abel
    rwa [hdiff] at hle
  · refine (le_twoInfDist_iff hY).mpr fun y hy ↦ ?_
    have hle := twoInfDist_le_of_mem (𝕜 := 𝕜) (x₀ := x₀) (b := b) (Y.add_mem hy hy₀)
    have hdiff : x₀ - (y + y₀) = (x₀ - y₀) - y := by abel
    rwa [hdiff] at hle

/-- Shear non-uniqueness in a linear `2`-normed space: if `b ∈ Y` and `y₁` is a `b`-directional
best approximation to `x₀` in `Y`, then `y₁ + c • b` is also a `b`-directional best approximation
to `x₀` in `Y` for every `c : 𝕜`. -/
theorem mem_twoMetricProjSet_add_smul_of_mem (Y : Submodule 𝕜 E) {b x₀ y₁ : E} (hb : b ∈ Y)
    (hy₁ : y₁ ∈ twoMetricProjSet 𝕜 (Y : Set E) b x₀) (c : 𝕜) :
    y₁ + c • b ∈ twoMetricProjSet 𝕜 (Y : Set E) b x₀ := by
  rw [mem_twoMetricProjSet_iff] at hy₁ ⊢
  refine ⟨Y.add_mem hy₁.1 (Y.smul_mem c hb), ?_⟩
  have hdiff : x₀ - (y₁ + c • b) = (x₀ - y₁) - c • b := by abel
  rw [hdiff, twoNorm_sub_smul_left, hy₁.2]

end TwoInfDistSubmodule

section FiniteDimensionalProximinality

private lemma exists_mem_twoNorm_min_of_disjoint_span {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TwoNormedSpace 𝕜 E] (H : Submodule 𝕜 E) [FiniteDimensional 𝕜 H] {b : E}
    (hb : b ≠ 0) (hHb : H ⊓ (𝕜 ∙ b) = ⊥) (x₀ : E) :
    ∃ h₀ ∈ H, ∀ h ∈ H, twoNorm 𝕜 (x₀ - h₀) b ≤ twoNorm 𝕜 (x₀ - h) b := by
  let : Norm H := ⟨fun h ↦ twoNorm 𝕜 (h : E) b⟩
  have hnorm_eq : ∀ h : H, ‖h‖ = twoNorm 𝕜 (h : E) b := fun _ ↦ rfl
  let core : NormedSpace.Core 𝕜 H :=
    { norm_nonneg := fun h ↦ twoNorm_nonneg (h : E) b
      norm_smul := fun c h ↦ twoNorm_smul_left c (h : E) b
      norm_triangle := fun h₁ h₂ ↦ twoNorm_add_le (h₁ : E) (h₂ : E) b
      norm_eq_zero_iff := fun h ↦ by
        refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
        · have hdep : ¬ LinearIndependent 𝕜 ![b, (h : E)] := by
            rw [← twoNorm_eq_zero_iff, twoNorm_comm]
            exact hz
          rw [LinearIndependent.pair_iff' hb, not_forall] at hdep
          obtain ⟨c, hc⟩ := hdep
          rw [not_not] at hc
          have hmem : (h : E) ∈ H ⊓ (𝕜 ∙ b) :=
            ⟨h.2, hc ▸ Submodule.smul_mem _ c (Submodule.mem_span_singleton_self b)⟩
          rw [hHb, Submodule.mem_bot] at hmem
          exact Subtype.ext hmem
        · subst hz
          exact twoNorm_zero_left b }
  let : NormedAddCommGroup H := NormedAddCommGroup.ofCore core
  let : NormedSpace 𝕜 H := NormedSpace.ofCore core
  have : ProperSpace H := FiniteDimensional.proper_rclike 𝕜 H
  let f : H → ℝ := fun h ↦ twoNorm 𝕜 (x₀ - (h : E)) b
  have hf_lip : LipschitzWith 1 f := by
    refine LipschitzWith.of_le_add fun h₁ h₂ ↦ ?_
    have h1 : f h₁ - f h₂ ≤ twoNorm 𝕜 ((h₂ : E) - (h₁ : E)) b := by
      have htri := abs_twoNorm_sub_twoNorm_le (𝕜 := 𝕜) (x₀ - (h₁ : E)) (x₀ - (h₂ : E)) b
      have hdiff : (x₀ - (h₁ : E)) - (x₀ - (h₂ : E)) = (h₂ : E) - (h₁ : E) := by abel
      rw [hdiff] at htri
      exact (abs_sub_le_iff.mp htri).1
    have hdist : twoNorm 𝕜 ((h₂ : E) - (h₁ : E)) b = dist h₁ h₂ := by
      rw [dist_comm, dist_eq_norm, hnorm_eq]
      rfl
    linarith
  have hf_cont : Continuous f := hf_lip.continuous
  let S : Set H := {h : H | f h ≤ twoNorm 𝕜 x₀ b}
  have h0S : (0 : H) ∈ S := by simp [S, f]
  have hS_closed : IsClosed S := isClosed_Iic.preimage hf_cont
  have hS_sub : S ⊆ Metric.closedBall (0 : H) (2 * twoNorm 𝕜 x₀ b) := by
    intro h hh
    rw [Metric.mem_closedBall, dist_zero_right, hnorm_eq]
    have htri : twoNorm 𝕜 (h : E) b ≤ twoNorm 𝕜 x₀ b + twoNorm 𝕜 (x₀ - (h : E)) b := by
      have hadd := twoNorm_add_le (𝕜 := 𝕜) x₀ ((h : E) - x₀) b
      have heq : x₀ + ((h : E) - x₀) = (h : E) := by abel
      have hrev : twoNorm 𝕜 ((h : E) - x₀) b = twoNorm 𝕜 (x₀ - (h : E)) b :=
        twoNorm_sub_rev (h : E) x₀ b
      rw [heq, hrev] at hadd
      exact hadd
    have hh' : twoNorm 𝕜 (x₀ - (h : E)) b ≤ twoNorm 𝕜 x₀ b := hh
    linarith
  have hS_compact : IsCompact S :=
    (isCompact_closedBall (0 : H) (2 * twoNorm 𝕜 x₀ b)).of_isClosed_subset hS_closed hS_sub
  obtain ⟨h₀, _, hh₀_min⟩ := hS_compact.exists_isMinOn ⟨0, h0S⟩ hf_cont.continuousOn
  refine ⟨(h₀ : E), h₀.2, fun h hh ↦ ?_⟩
  by_cases hmem : ⟨h, hh⟩ ∈ S
  · exact hh₀_min hmem
  · have hlt : twoNorm 𝕜 x₀ b < f ⟨h, hh⟩ := not_le.mp hmem
    have hle0 : f h₀ ≤ f 0 := hh₀_min h0S
    have hf0 : f 0 = twoNorm 𝕜 x₀ b := by simp [f]
    exact (hle0.trans_eq hf0).trans hlt.le

/-- Every finite-dimensional subspace `M : Submodule 𝕜 E` over `RCLike 𝕜` is directionally
proximinal in every direction `b : E`. -/
theorem exists_mem_twoMetricProjSet_of_finiteDimensional {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TwoNormedSpace 𝕜 E] (M : Submodule 𝕜 E)
    [FiniteDimensional 𝕜 M] (b x₀ : E) :
    (twoMetricProjSet 𝕜 (M : Set E) b x₀).Nonempty := by
  by_cases hb : b = 0
  · subst hb
    exact ⟨0, M.zero_mem, by simp⟩
  · let K₀ : Submodule 𝕜 M := (𝕜 ∙ b).comap M.subtype
    obtain ⟨H₀, hKH⟩ := Submodule.exists_isCompl K₀
    let H : Submodule 𝕜 E := H₀.map M.subtype
    have hHM : H ≤ M := Submodule.map_subtype_le M H₀
    have hH_fin : FiniteDimensional 𝕜 H := Submodule.finiteDimensional_of_le hHM
    have hHb : H ⊓ (𝕜 ∙ b) = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rcases hx with ⟨⟨m, hmH, rfl⟩, hxb⟩
      have hm_bot : m ∈ K₀ ⊓ H₀ := ⟨hxb, hmH⟩
      rw [hKH.inf_eq_bot, Submodule.mem_bot] at hm_bot
      simp [hm_bot]
    obtain ⟨h₀, hh₀H, hh₀_min⟩ := exists_mem_twoNorm_min_of_disjoint_span H hb hHb x₀
    refine ⟨h₀, (mem_twoMetricProjSet_iff_forall_le ⟨0, M.zero_mem⟩).mpr
      ⟨hHM hh₀H, fun m hmM ↦ ?_⟩⟩
    have hmem_sup : (⟨m, hmM⟩ : M) ∈ K₀ ⊔ H₀ := by
      rw [hKH.sup_eq_top]
      trivial
    obtain ⟨k₀, hk₀, h₁, hh₁, hsum⟩ := Submodule.mem_sup.mp hmem_sup
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hk₀
    have hm_eq : m = (h₁ : E) + c • b := by
      have hval := congrArg Subtype.val hsum
      simpa [hc, add_comm] using hval.symm
    have hshear : twoNorm 𝕜 (x₀ - m) b = twoNorm 𝕜 (x₀ - (h₁ : E)) b := by
      rw [hm_eq]
      have hdiff : x₀ - ((h₁ : E) + c • b) = (x₀ - (h₁ : E)) - c • b := by abel
      rw [hdiff, twoNorm_sub_smul_left]
    rw [hshear]
    exact hh₀_min (h₁ : E) ⟨h₁, hh₁, rfl⟩

end FiniteDimensionalProximinality

end PaperLib.Submodule

namespace PaperLib.NormedSpace

/-! ### Section 2: Bounded bilinear 2-functionals and their 2-functional norm -/

/-- A bilinear `2`-functional `F : A →ₗ[𝕜] B →ₗ[𝕜] 𝕜` on `A × B` is **bounded** if there exists
`M ≥ 0` such that `‖F a b‖ ≤ M * twoNorm 𝕜 (a : E) (b : E)` for all `a : A` and `b : B`. -/
@[expose]
def IsBoundedTwoFunctional (𝕜 : Type*) {E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TwoNormedSpace 𝕜 E] {A B : Submodule 𝕜 E} (F : A →ₗ[𝕜] B →ₗ[𝕜] 𝕜) : Prop :=
  ∃ M ≥ 0, ∀ (a : A) (b : B), ‖F a b‖ ≤ M * twoNorm 𝕜 (a : E) (b : E)

/-- Definitional characterization of `IsBoundedTwoFunctional`. -/
theorem isBoundedTwoFunctional_def (𝕜 : Type*) {E : Type*} [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TwoNormedSpace 𝕜 E] {A B : Submodule 𝕜 E} (F : A →ₗ[𝕜] B →ₗ[𝕜] 𝕜) :
    IsBoundedTwoFunctional 𝕜 F =
      (∃ M ≥ 0, ∀ (a : A) (b : B), ‖F a b‖ ≤ M * twoNorm 𝕜 (a : E) (b : E)) := rfl

/-- The **operator `2`-norm** of a bilinear `2`-functional `F : A →ₗ[𝕜] B →ₗ[𝕜] 𝕜`, defined as the
infimum of all nonnegative bounding constants `M ≥ 0`. -/
@[expose]
noncomputable def twoFunctionalNorm (𝕜 : Type*) {E : Type*} [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TwoNormedSpace 𝕜 E] {A B : Submodule 𝕜 E} (F : A →ₗ[𝕜] B →ₗ[𝕜] 𝕜) : ℝ :=
  sInf {M : ℝ | 0 ≤ M ∧ ∀ (a : A) (b : B), ‖F a b‖ ≤ M * twoNorm 𝕜 (a : E) (b : E)}

/-- Definitional unfolding of `twoFunctionalNorm`. -/
theorem twoFunctionalNorm_def (𝕜 : Type*) {E : Type*} [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TwoNormedSpace 𝕜 E] {A B : Submodule 𝕜 E} (F : A →ₗ[𝕜] B →ₗ[𝕜] 𝕜) :
    twoFunctionalNorm 𝕜 F =
      sInf {M : ℝ | 0 ≤ M ∧ ∀ (a : A) (b : B), ‖F a b‖ ≤ M * twoNorm 𝕜 (a : E) (b : E)} := rfl

/-- Boundedness predicate for a bilinear `2`-functional `F : E →ₗ[𝕜] B →ₗ[𝕜] 𝕜` whose first
argument ranges over the entire space `E`. Bridged `@[simp]` to `F.domRestrict ⊤`. -/
@[expose]
def IsBoundedTwoFunctionalLeft (𝕜 : Type*) {E : Type*} [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TwoNormedSpace 𝕜 E] {B : Submodule 𝕜 E} (F : E →ₗ[𝕜] B →ₗ[𝕜] 𝕜) : Prop :=
  IsBoundedTwoFunctional 𝕜 (F.domRestrict (⊤ : Submodule 𝕜 E))

/-- Definitional characterization of `IsBoundedTwoFunctionalLeft`. -/
theorem isBoundedTwoFunctionalLeft_def (𝕜 : Type*) {E : Type*} [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TwoNormedSpace 𝕜 E] {B : Submodule 𝕜 E} (F : E →ₗ[𝕜] B →ₗ[𝕜] 𝕜) :
    IsBoundedTwoFunctionalLeft 𝕜 F =
      IsBoundedTwoFunctional 𝕜 (F.domRestrict (⊤ : Submodule 𝕜 E)) := rfl

/-- Operator `2`-norm of a bilinear `2`-functional `F : E →ₗ[𝕜] B →ₗ[𝕜] 𝕜` whose first argument
ranges over the entire space `E`. Bridged `@[simp]` to `F.domRestrict ⊤`. -/
@[expose]
noncomputable def twoFunctionalNormLeft (𝕜 : Type*) {E : Type*} [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TwoNormedSpace 𝕜 E] {B : Submodule 𝕜 E} (F : E →ₗ[𝕜] B →ₗ[𝕜] 𝕜) : ℝ :=
  twoFunctionalNorm 𝕜 (F.domRestrict (⊤ : Submodule 𝕜 E))

/-- Definitional unfolding of `twoFunctionalNormLeft`. -/
theorem twoFunctionalNormLeft_def (𝕜 : Type*) {E : Type*} [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TwoNormedSpace 𝕜 E] {B : Submodule 𝕜 E} (F : E →ₗ[𝕜] B →ₗ[𝕜] 𝕜) :
    twoFunctionalNormLeft 𝕜 F = twoFunctionalNorm 𝕜 (F.domRestrict (⊤ : Submodule 𝕜 E)) := rfl

section BoundedTwoFunctionals

variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TwoNormedSpace 𝕜 E]

@[grind =]
theorem isBoundedTwoFunctional_iff {A B : Submodule 𝕜 E} {F : A →ₗ[𝕜] B →ₗ[𝕜] 𝕜} :
    IsBoundedTwoFunctional 𝕜 F ↔
      ∃ M ≥ 0, ∀ (a : A) (b : B), ‖F a b‖ ≤ M * twoNorm 𝕜 (a : E) (b : E) := Iff.rfl

/-- The zero bilinear `2`-functional is bounded. -/
theorem IsBoundedTwoFunctional.zero {A B : Submodule 𝕜 E} :
    IsBoundedTwoFunctional 𝕜 (0 : A →ₗ[𝕜] B →ₗ[𝕜] 𝕜) :=
  ⟨0, le_rfl, fun _ _ ↦ by simp⟩

/-- Scalar multiples of bounded bilinear `2`-functionals are bounded. -/
theorem IsBoundedTwoFunctional.smul {A B : Submodule 𝕜 E} {F : A →ₗ[𝕜] B →ₗ[𝕜] 𝕜}
    (hF : IsBoundedTwoFunctional 𝕜 F) (c : 𝕜) :
    IsBoundedTwoFunctional 𝕜 (c • F) := by
  obtain ⟨M, hM, hbound⟩ := hF
  refine ⟨‖c‖ * M, mul_nonneg (norm_nonneg c) hM, fun a b ↦ ?_⟩
  simp only [LinearMap.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbound a b) (norm_nonneg c)

/-- Nonnegativity of `twoFunctionalNorm`. -/
theorem twoFunctionalNorm_nonneg {A B : Submodule 𝕜 E} (F : A →ₗ[𝕜] B →ₗ[𝕜] 𝕜) :
    0 ≤ twoFunctionalNorm 𝕜 F := by
  rw [twoFunctionalNorm_def]
  set S : Set ℝ := {M : ℝ | 0 ≤ M ∧ ∀ (a : A) (b : B), ‖F a b‖ ≤ M * twoNorm 𝕜 (a : E) (b : E)}
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  · exact le_csInf hS fun M hM ↦ hM.1

@[simp, grind =]
theorem twoFunctionalNorm_zero {A B : Submodule 𝕜 E} :
    twoFunctionalNorm 𝕜 (0 : A →ₗ[𝕜] B →ₗ[𝕜] 𝕜) = 0 := by
  refine le_antisymm ?_ (twoFunctionalNorm_nonneg _)
  rw [twoFunctionalNorm_def]
  exact csInf_le ⟨0, fun _ hM ↦ hM.1⟩ ⟨le_rfl, fun _ _ ↦ by simp⟩

/-- Fundamental norm bound for a bounded bilinear `2`-functional:
`‖F a b‖ ≤ twoFunctionalNorm 𝕜 F * twoNorm 𝕜 (a : E) (b : E)`. -/
theorem norm_apply_le_twoFunctionalNorm {A B : Submodule 𝕜 E} {F : A →ₗ[𝕜] B →ₗ[𝕜] 𝕜}
    (hF : IsBoundedTwoFunctional 𝕜 F) (a : A) (b : B) :
    ‖F a b‖ ≤ twoFunctionalNorm 𝕜 F * twoNorm 𝕜 (a : E) (b : E) := by
  rcases eq_or_lt_of_le (twoNorm_nonneg (𝕜 := 𝕜) (a : E) (b : E)) with h0 | hpos
  · obtain ⟨M, _, hM⟩ := hF
    have hFab : ‖F a b‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      simpa [← h0] using hM a b
    rw [hFab, ← h0, mul_zero]
  · rw [← div_le_iff₀ hpos, twoFunctionalNorm_def]
    refine le_csInf hF fun M hM ↦ (div_le_iff₀ hpos).mpr (hM.2 a b)

/-- Any nonnegative constant `M` bounding `‖F a b‖ ≤ M * twoNorm 𝕜 (a : E) (b : E)` everywhere
bounds `twoFunctionalNorm 𝕜 F` from above. -/
theorem twoFunctionalNorm_le {A B : Submodule 𝕜 E} {F : A →ₗ[𝕜] B →ₗ[𝕜] 𝕜} {M : ℝ}
    (hM : 0 ≤ M) (hbound : ∀ (a : A) (b : B), ‖F a b‖ ≤ M * twoNorm 𝕜 (a : E) (b : E)) :
    twoFunctionalNorm 𝕜 F ≤ M := by
  rw [twoFunctionalNorm_def]
  exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hM, hbound⟩

/-- Characterization of `twoFunctionalNorm 𝕜 F ≤ M` for a bounded bilinear `2`-functional `F` and
`0 ≤ M`. -/
theorem twoFunctionalNorm_le_iff {A B : Submodule 𝕜 E} {F : A →ₗ[𝕜] B →ₗ[𝕜] 𝕜}
    (hF : IsBoundedTwoFunctional 𝕜 F) {M : ℝ} (hM : 0 ≤ M) :
    twoFunctionalNorm 𝕜 F ≤ M ↔ ∀ (a : A) (b : B), ‖F a b‖ ≤ M * twoNorm 𝕜 (a : E) (b : E) := by
  refine ⟨fun hle a b ↦ ?_, twoFunctionalNorm_le hM⟩
  calc
    ‖F a b‖ ≤ twoFunctionalNorm 𝕜 F * twoNorm 𝕜 (a : E) (b : E) :=
      norm_apply_le_twoFunctionalNorm hF a b
    _ ≤ M * twoNorm 𝕜 (a : E) (b : E) :=
      mul_le_mul_of_nonneg_right hle (twoNorm_nonneg _ _)

/-- Positive homogeneity of `twoFunctionalNorm` under scalar multiplication. -/
theorem twoFunctionalNorm_smul {A B : Submodule 𝕜 E} (c : 𝕜) (F : A →ₗ[𝕜] B →ₗ[𝕜] 𝕜) :
    twoFunctionalNorm 𝕜 (c • F) = ‖c‖ * twoFunctionalNorm 𝕜 F := by
  by_cases hc : c = 0
  · subst hc
    simp
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    by_cases hF : IsBoundedTwoFunctional 𝕜 F
    · refine le_antisymm ?_ ?_
      · refine twoFunctionalNorm_le (mul_nonneg (norm_nonneg c) (twoFunctionalNorm_nonneg F))
          fun a b ↦ ?_
        simp only [LinearMap.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (norm_apply_le_twoFunctionalNorm hF a b) (norm_nonneg c)
      · have hsmul : IsBoundedTwoFunctional 𝕜 (c • F) := hF.smul c
        have hle : twoFunctionalNorm 𝕜 F ≤ ‖c‖⁻¹ * twoFunctionalNorm 𝕜 (c • F) := by
          refine twoFunctionalNorm_le
            (mul_nonneg (inv_nonneg.mpr (norm_nonneg c)) (twoFunctionalNorm_nonneg _)) fun a b ↦ ?_
          have h := norm_apply_le_twoFunctionalNorm hsmul a b
          simp only [LinearMap.smul_apply, smul_eq_mul, norm_mul] at h
          rw [mul_assoc]
          exact (le_inv_mul_iff₀ hc_pos).mpr h
        calc
          ‖c‖ * twoFunctionalNorm 𝕜 F ≤ ‖c‖ * (‖c‖⁻¹ * twoFunctionalNorm 𝕜 (c • F)) :=
            mul_le_mul_of_nonneg_left hle (norm_nonneg c)
          _ = twoFunctionalNorm 𝕜 (c • F) := by
            rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
    · have hcF : ¬ IsBoundedTwoFunctional 𝕜 (c • F) := by
        intro hsmul
        apply hF
        simpa [inv_smul_smul₀ hc] using hsmul.smul c⁻¹
      have h0 : twoFunctionalNorm 𝕜 F = 0 := by
        rw [twoFunctionalNorm_def]
        have hempty :
            {M : ℝ | 0 ≤ M ∧ ∀ (a : A) (b : B), ‖F a b‖ ≤ M * twoNorm 𝕜 (a : E) (b : E)} = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun M hM ↦ hF ⟨M, hM⟩
        rw [hempty, Real.sInf_empty]
      have h1 : twoFunctionalNorm 𝕜 (c • F) = 0 := by
        rw [twoFunctionalNorm_def]
        have hempty :
            {M : ℝ | 0 ≤ M ∧
              ∀ (a : A) (b : B), ‖(c • F) a b‖ ≤ M * twoNorm 𝕜 (a : E) (b : E)} = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun M hM ↦ hcF ⟨M, hM⟩
        rw [hempty, Real.sInf_empty]
      rw [h0, h1, mul_zero]

/-- A bounded bilinear `2`-functional vanishes on every `𝕜`-linearly dependent pair. -/
theorem apply_eq_zero_of_not_linearIndependent {A B : Submodule 𝕜 E} {F : A →ₗ[𝕜] B →ₗ[𝕜] 𝕜}
    (hF : IsBoundedTwoFunctional 𝕜 F) {a : A} {b : B}
    (hdep : ¬ LinearIndependent 𝕜 ![(a : E), (b : E)]) :
    F a b = 0 := by
  rw [← norm_le_zero_iff]
  simpa [twoNorm_eq_zero_iff.mpr hdep] using norm_apply_le_twoFunctionalNorm hF a b

/-- Every bounded bilinear `2`-functional on `A × A` vanishes on the diagonal. -/
theorem apply_self_eq_zero {A : Submodule 𝕜 E} {F : A →ₗ[𝕜] A →ₗ[𝕜] 𝕜}
    (hF : IsBoundedTwoFunctional 𝕜 F) (a : A) :
    F a a = 0 :=
  apply_eq_zero_of_not_linearIndependent hF (twoNorm_eq_zero_iff.mp (twoNorm_self (𝕜 := 𝕜) (a : E)))

/-- Every bounded bilinear `2`-functional on `A × A` is alternating (skew-symmetric). -/
theorem apply_swap_eq_neg {A : Submodule 𝕜 E} {F : A →ₗ[𝕜] A →ₗ[𝕜] 𝕜}
    (hF : IsBoundedTwoFunctional 𝕜 F) (a₁ a₂ : A) :
    F a₁ a₂ = -F a₂ a₁ := by
  have hdiag : F (a₁ + a₂) (a₁ + a₂) = 0 := apply_self_eq_zero hF (a₁ + a₂)
  simp only [map_add, LinearMap.add_apply, apply_self_eq_zero hF a₁,
    apply_self_eq_zero hF a₂, zero_add, add_zero] at hdiag
  exact eq_neg_of_add_eq_zero_right hdiag

/-- Ratio supremum characterization of `twoFunctionalNorm` (with `sSup ∅ = 0` when `twoNorm`
vanishes identically on `A × B`). -/
theorem twoFunctionalNorm_eq_sSup_div {A B : Submodule 𝕜 E} {F : A →ₗ[𝕜] B →ₗ[𝕜] 𝕜}
    (hF : IsBoundedTwoFunctional 𝕜 F) :
    twoFunctionalNorm 𝕜 F =
      sSup ((fun p : A × B ↦ ‖F p.1 p.2‖ / twoNorm 𝕜 (p.1 : E) (p.2 : E)) ''
        {p : A × B | 0 < twoNorm 𝕜 (p.1 : E) (p.2 : E)}) := by
  set P : Set (A × B) := {p : A × B | 0 < twoNorm 𝕜 (p.1 : E) (p.2 : E)}
  let g : A × B → ℝ := fun p ↦ ‖F p.1 p.2‖ / twoNorm 𝕜 (p.1 : E) (p.2 : E)
  set S : Set ℝ := g '' P
  have hS_bdd : BddAbove S := by
    refine ⟨twoFunctionalNorm 𝕜 F, ?_⟩
    rintro _ ⟨⟨a, b⟩, hab, rfl⟩
    exact (div_le_iff₀ hab).mpr (norm_apply_le_twoFunctionalNorm hF a b)
  rcases P.eq_empty_or_nonempty with hP | hP
  · have hS : S = ∅ := by simp [S, hP]
    rw [hS, Real.sSup_empty]
    refine le_antisymm (twoFunctionalNorm_le le_rfl fun a b ↦ ?_) (twoFunctionalNorm_nonneg F)
    have h0 : twoNorm 𝕜 (a : E) (b : E) = 0 := by
      have hnot : (a, b) ∉ P := by simp [hP]
      exact le_antisymm (not_lt.mp hnot) (twoNorm_nonneg _ _)
    rw [apply_eq_zero_of_not_linearIndependent hF (twoNorm_eq_zero_iff.mp h0), norm_zero, h0,
      mul_zero]
  · refine le_antisymm ?_ ?_
    · have hS_nonneg : 0 ≤ sSup S := by
        obtain ⟨⟨a, b⟩, hab⟩ := hP
        exact le_trans (div_nonneg (norm_nonneg _) hab.le)
          (le_csSup hS_bdd (mem_image_of_mem g hab))
      refine twoFunctionalNorm_le hS_nonneg fun a b ↦ ?_
      rcases eq_or_lt_of_le (twoNorm_nonneg (𝕜 := 𝕜) (a : E) (b : E)) with h0 | hpos
      · have hdep : ¬ LinearIndependent 𝕜 ![(a : E), (b : E)] := twoNorm_eq_zero_iff.mp h0.symm
        rw [apply_eq_zero_of_not_linearIndependent hF hdep, norm_zero, ← h0, mul_zero]
      · exact (div_le_iff₀ hpos).mp
          (le_csSup hS_bdd (mem_image_of_mem g (show (a, b) ∈ P from hpos)))
    · refine csSup_le (hP.image _) ?_
      rintro _ ⟨⟨a, b⟩, hab, rfl⟩
      exact (div_le_iff₀ hab).mpr (norm_apply_le_twoFunctionalNorm hF a b)

@[simp, grind =]
theorem isBoundedTwoFunctional_domRestrict_top {B : Submodule 𝕜 E} (F : E →ₗ[𝕜] B →ₗ[𝕜] 𝕜) :
    IsBoundedTwoFunctional 𝕜 (F.domRestrict (⊤ : Submodule 𝕜 E)) ↔
      IsBoundedTwoFunctionalLeft 𝕜 F := Iff.rfl

/-- Explicit constant-bound characterization of `IsBoundedTwoFunctionalLeft`. -/
theorem isBoundedTwoFunctionalLeft_iff {B : Submodule 𝕜 E} {F : E →ₗ[𝕜] B →ₗ[𝕜] 𝕜} :
    IsBoundedTwoFunctionalLeft 𝕜 F ↔
      ∃ M ≥ 0, ∀ (x : E) (b : B), ‖F x b‖ ≤ M * twoNorm 𝕜 x (b : E) := by
  rw [isBoundedTwoFunctionalLeft_def, isBoundedTwoFunctional_iff]
  exact ⟨fun ⟨M, hM, h⟩ ↦ ⟨M, hM, fun x b ↦ h ⟨x, trivial⟩ b⟩,
    fun ⟨M, hM, h⟩ ↦ ⟨M, hM, fun ⟨x, _⟩ b ↦ h x b⟩⟩

/-- The zero `2`-functional on `E × B` is bounded. -/
theorem IsBoundedTwoFunctionalLeft.zero {B : Submodule 𝕜 E} :
    IsBoundedTwoFunctionalLeft 𝕜 (0 : E →ₗ[𝕜] B →ₗ[𝕜] 𝕜) :=
  isBoundedTwoFunctionalLeft_iff.mpr ⟨0, le_rfl, fun _ _ ↦ by simp⟩

/-- Scalar multiples of bounded `2`-functionals on `E × B` are bounded. -/
theorem IsBoundedTwoFunctionalLeft.smul {B : Submodule 𝕜 E} {F : E →ₗ[𝕜] B →ₗ[𝕜] 𝕜}
    (hF : IsBoundedTwoFunctionalLeft 𝕜 F) (c : 𝕜) :
    IsBoundedTwoFunctionalLeft 𝕜 (c • F) := by
  have hdom : (c • F).domRestrict (⊤ : Submodule 𝕜 E) =
      c • F.domRestrict (⊤ : Submodule 𝕜 E) := by
    ext ⟨x, _⟩ b
    simp
  rw [isBoundedTwoFunctionalLeft_def, hdom]
  exact IsBoundedTwoFunctional.smul hF c

@[simp, grind =]
theorem twoFunctionalNorm_domRestrict_top {B : Submodule 𝕜 E} (F : E →ₗ[𝕜] B →ₗ[𝕜] 𝕜) :
    twoFunctionalNorm 𝕜 (F.domRestrict (⊤ : Submodule 𝕜 E)) = twoFunctionalNormLeft 𝕜 F := rfl

/-- Explicit `sInf` formula for `twoFunctionalNormLeft`. -/
theorem twoFunctionalNormLeft_eq_sInf {B : Submodule 𝕜 E} (F : E →ₗ[𝕜] B →ₗ[𝕜] 𝕜) :
    twoFunctionalNormLeft 𝕜 F =
      sInf {M : ℝ | 0 ≤ M ∧ ∀ (x : E) (b : B), ‖F x b‖ ≤ M * twoNorm 𝕜 x (b : E)} := by
  rw [twoFunctionalNormLeft_def, twoFunctionalNorm_def]
  congr 1
  ext M
  simp only [Set.mem_ofPred_eq, LinearMap.domRestrict_apply]
  exact and_congr_right fun _ ↦ ⟨fun h x b ↦ h ⟨x, trivial⟩ b, fun h ⟨x, _⟩ b ↦ h x b⟩

/-- Nonnegativity of `twoFunctionalNormLeft`. -/
theorem twoFunctionalNormLeft_nonneg {B : Submodule 𝕜 E} (F : E →ₗ[𝕜] B →ₗ[𝕜] 𝕜) :
    0 ≤ twoFunctionalNormLeft 𝕜 F :=
  twoFunctionalNorm_nonneg _

@[simp, grind =]
theorem twoFunctionalNormLeft_zero {B : Submodule 𝕜 E} :
    twoFunctionalNormLeft 𝕜 (0 : E →ₗ[𝕜] B →ₗ[𝕜] 𝕜) = 0 := by
  have hdom : (0 : E →ₗ[𝕜] B →ₗ[𝕜] 𝕜).domRestrict (⊤ : Submodule 𝕜 E) = 0 := by
    ext
    simp
  rw [twoFunctionalNormLeft_def, hdom, twoFunctionalNorm_zero]

/-- Fundamental norm bound for a bounded bilinear `2`-functional on `E × B`. -/
theorem norm_apply_le_twoFunctionalNormLeft {B : Submodule 𝕜 E} {F : E →ₗ[𝕜] B →ₗ[𝕜] 𝕜}
    (hF : IsBoundedTwoFunctionalLeft 𝕜 F) (x : E) (b : B) :
    ‖F x b‖ ≤ twoFunctionalNormLeft 𝕜 F * twoNorm 𝕜 x (b : E) :=
  norm_apply_le_twoFunctionalNorm hF ⟨x, trivial⟩ b

/-- Upper-bound introduction for `twoFunctionalNormLeft`. -/
theorem twoFunctionalNormLeft_le {B : Submodule 𝕜 E} {F : E →ₗ[𝕜] B →ₗ[𝕜] 𝕜} {M : ℝ}
    (hM : 0 ≤ M) (hbound : ∀ (x : E) (b : B), ‖F x b‖ ≤ M * twoNorm 𝕜 x (b : E)) :
    twoFunctionalNormLeft 𝕜 F ≤ M :=
  twoFunctionalNorm_le hM fun ⟨x, _⟩ b ↦ hbound x b

/-- Characterization of `twoFunctionalNormLeft 𝕜 F ≤ M` for a bounded `F : E →ₗ[𝕜] B →ₗ[𝕜] 𝕜`
and `0 ≤ M`. -/
theorem twoFunctionalNormLeft_le_iff {B : Submodule 𝕜 E} {F : E →ₗ[𝕜] B →ₗ[𝕜] 𝕜}
    (hF : IsBoundedTwoFunctionalLeft 𝕜 F) {M : ℝ} (hM : 0 ≤ M) :
    twoFunctionalNormLeft 𝕜 F ≤ M ↔ ∀ (x : E) (b : B), ‖F x b‖ ≤ M * twoNorm 𝕜 x (b : E) := by
  rw [twoFunctionalNormLeft_def, twoFunctionalNorm_le_iff hF hM]
  exact ⟨fun h x b ↦ h ⟨x, trivial⟩ b, fun h ⟨x, _⟩ b ↦ h x b⟩

/-- Positive homogeneity of `twoFunctionalNormLeft` under scalar multiplication. -/
theorem twoFunctionalNormLeft_smul {B : Submodule 𝕜 E} (c : 𝕜) (F : E →ₗ[𝕜] B →ₗ[𝕜] 𝕜) :
    twoFunctionalNormLeft 𝕜 (c • F) = ‖c‖ * twoFunctionalNormLeft 𝕜 F := by
  rw [twoFunctionalNormLeft_def, twoFunctionalNormLeft_def]
  have hdom : (c • F).domRestrict (⊤ : Submodule 𝕜 E) =
      c • F.domRestrict (⊤ : Submodule 𝕜 E) := by
    ext ⟨x, _⟩ b
    simp
  rw [hdom, twoFunctionalNorm_smul]

/-- Ratio supremum characterization of `twoFunctionalNormLeft`. -/
theorem twoFunctionalNormLeft_eq_sSup_div {B : Submodule 𝕜 E} {F : E →ₗ[𝕜] B →ₗ[𝕜] 𝕜}
    (hF : IsBoundedTwoFunctionalLeft 𝕜 F) :
    twoFunctionalNormLeft 𝕜 F =
      sSup ((fun p : E × B ↦ ‖F p.1 p.2‖ / twoNorm 𝕜 p.1 (p.2 : E)) ''
        {p : E × B | 0 < twoNorm 𝕜 p.1 (p.2 : E)}) := by
  rw [twoFunctionalNormLeft_def, twoFunctionalNorm_eq_sSup_div hF]
  congr 1
  ext r
  simp only [mem_image, Set.mem_ofPred_eq, Prod.exists, Subtype.exists, LinearMap.domRestrict_apply]
  exact ⟨fun ⟨x, _, b, hx, heq⟩ ↦ ⟨x, b, hx, heq⟩,
    fun ⟨x, b, hx, heq⟩ ↦ ⟨x, trivial, b, hx, heq⟩⟩

end BoundedTwoFunctionals

section BoundedTwoFunctionalsRCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TwoNormedSpace 𝕜 E]

/-- Unit-ball supremum characterization of `twoFunctionalNorm` over `RCLike 𝕜`. -/
theorem twoFunctionalNorm_eq_sSup_unit {A B : Submodule 𝕜 E} {F : A →ₗ[𝕜] B →ₗ[𝕜] 𝕜}
    (hF : IsBoundedTwoFunctional 𝕜 F) :
    twoFunctionalNorm 𝕜 F =
      sSup ((fun p : A × B ↦ ‖F p.1 p.2‖) ''
        {p : A × B | twoNorm 𝕜 (p.1 : E) (p.2 : E) ≤ 1}) := by
  set U : Set (A × B) := {p : A × B | twoNorm 𝕜 (p.1 : E) (p.2 : E) ≤ 1}
  set S₁ : Set ℝ := (fun p : A × B ↦ ‖F p.1 p.2‖) '' U
  have hU_ne : U.Nonempty := ⟨(0, 0), by simp [U]⟩
  have hS₁_bdd : BddAbove S₁ := by
    refine ⟨twoFunctionalNorm 𝕜 F, ?_⟩
    rintro _ ⟨⟨a, b⟩, hab, rfl⟩
    calc
      ‖F a b‖ ≤ twoFunctionalNorm 𝕜 F * twoNorm 𝕜 (a : E) (b : E) :=
        norm_apply_le_twoFunctionalNorm hF a b
      _ ≤ twoFunctionalNorm 𝕜 F * 1 :=
        mul_le_mul_of_nonneg_left hab (twoFunctionalNorm_nonneg F)
      _ = twoFunctionalNorm 𝕜 F := mul_one _
  have hS₁_nonneg : 0 ≤ sSup S₁ :=
    le_csSup hS₁_bdd ⟨(0, 0), ⟨by simp [U], by simp⟩⟩
  refine le_antisymm ?_ (csSup_le (hU_ne.image _) ?_)
  · refine twoFunctionalNorm_le hS₁_nonneg fun a b ↦ ?_
    rcases eq_or_lt_of_le (twoNorm_nonneg (𝕜 := 𝕜) (a : E) (b : E)) with h0 | hpos
    · have hdep : ¬ LinearIndependent 𝕜 ![(a : E), (b : E)] := twoNorm_eq_zero_iff.mp h0.symm
      rw [apply_eq_zero_of_not_linearIndependent hF hdep, norm_zero, ← h0, mul_zero]
    · set t : ℝ := twoNorm 𝕜 (a : E) (b : E)
      have hnorm_scaled : twoNorm 𝕜 ((((t⁻¹ : ℝ) : 𝕜) • a : A) : E) (b : E) = 1 := by
        change twoNorm 𝕜 (((t⁻¹ : ℝ) : 𝕜) • (a : E)) (b : E) = 1
        rw [twoNorm_smul_left, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hpos),
          inv_mul_cancel₀ hpos.ne']
      have hmemU : (((t⁻¹ : ℝ) : 𝕜) • a, b) ∈ U := by
        change twoNorm 𝕜 ((((t⁻¹ : ℝ) : 𝕜) • a : A) : E) (b : E) ≤ 1
        exact hnorm_scaled.le
      have hle : ‖F (((t⁻¹ : ℝ) : 𝕜) • a) b‖ ≤ sSup S₁ :=
        le_csSup hS₁_bdd (mem_image_of_mem _ hmemU)
      have hscale : ‖F (((t⁻¹ : ℝ) : 𝕜) • a) b‖ = t⁻¹ * ‖F a b‖ := by
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal,
          abs_of_pos (inv_pos.mpr hpos)]
      rw [hscale, inv_mul_le_iff₀ hpos, mul_comm t (sSup S₁)] at hle
      exact hle
  · rintro _ ⟨⟨a, b⟩, hab, rfl⟩
    calc
      ‖F a b‖ ≤ twoFunctionalNorm 𝕜 F * twoNorm 𝕜 (a : E) (b : E) :=
        norm_apply_le_twoFunctionalNorm hF a b
      _ ≤ twoFunctionalNorm 𝕜 F * 1 :=
        mul_le_mul_of_nonneg_left hab (twoFunctionalNorm_nonneg F)
      _ = twoFunctionalNorm 𝕜 F := mul_one _

/-- Unit-ball supremum characterization of `twoFunctionalNormLeft` over `RCLike 𝕜`. -/
theorem twoFunctionalNormLeft_eq_sSup_unit {B : Submodule 𝕜 E} {F : E →ₗ[𝕜] B →ₗ[𝕜] 𝕜}
    (hF : IsBoundedTwoFunctionalLeft 𝕜 F) :
    twoFunctionalNormLeft 𝕜 F =
      sSup ((fun p : E × B ↦ ‖F p.1 p.2‖) '' {p : E × B | twoNorm 𝕜 p.1 (p.2 : E) ≤ 1}) := by
  rw [twoFunctionalNormLeft_def, twoFunctionalNorm_eq_sSup_unit hF]
  congr 1
  ext r
  simp only [mem_image, Set.mem_ofPred_eq, Prod.exists, Subtype.exists, LinearMap.domRestrict_apply]
  exact ⟨fun ⟨x, _, b, hx, heq⟩ ↦ ⟨x, b, hx, heq⟩,
    fun ⟨x, b, hx, heq⟩ ↦ ⟨x, trivial, b, hx, heq⟩⟩

end BoundedTwoFunctionalsRCLike

/-! ### Section 3: White--Cobzaș--Mustață Hahn--Banach extension and directional separation -/

section DualLiftHelper

variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]

private noncomputable def twoFunctionalFromDual {b : E} (hb : b ≠ 0) (φ : Module.Dual 𝕜 E) :
    E →ₗ[𝕜] (𝕜 ∙ b) →ₗ[𝕜] 𝕜 :=
  let eb := LinearEquiv.toSpanNonzeroSingleton 𝕜 E b hb
  { toFun := fun x ↦ φ x • (eb.symm : (𝕜 ∙ b) →ₗ[𝕜] 𝕜)
    map_add' := fun x y ↦ by ext w; simp [add_mul]
    map_smul' := fun c x ↦ by ext w; simp [mul_assoc] }

private lemma twoFunctionalFromDual_apply {b : E} (hb : b ≠ 0) (φ : Module.Dual 𝕜 E)
    (x : E) (w : 𝕜 ∙ b) :
    twoFunctionalFromDual hb φ x w =
      φ x * (LinearEquiv.toSpanNonzeroSingleton 𝕜 E b hb).symm w := rfl

private lemma twoFunctionalFromDual_apply_self {b : E} (hb : b ≠ 0) (φ : Module.Dual 𝕜 E)
    (x : E) :
    twoFunctionalFromDual hb φ x ⟨b, Submodule.mem_span_singleton_self b⟩ = φ x := by
  rw [twoFunctionalFromDual_apply]
  have hone : (LinearEquiv.toSpanNonzeroSingleton 𝕜 E b hb).symm
      ⟨b, Submodule.mem_span_singleton_self b⟩ = 1 := by
    rw [← LinearEquiv.toSpanNonzeroSingleton_one 𝕜 E b hb, LinearEquiv.symm_apply_apply]
  rw [hone, mul_one]

end DualLiftHelper

section HahnBanach

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TwoNormedSpace 𝕜 E]

private lemma exists_linearMap_extension_of_le_twoNorm (A : Submodule 𝕜 E) (φ₀ : Module.Dual 𝕜 A)
    {b : E} {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ a : A, ‖φ₀ a‖ ≤ M * twoNorm 𝕜 (a : E) b) :
    ∃ φ : Module.Dual 𝕜 E, (∀ a : A, φ (a : E) = φ₀ a) ∧
      ∀ x : E, ‖φ x‖ ≤ M * twoNorm 𝕜 x b := by
  let p : Seminorm 𝕜 E :=
    { toFun := fun x ↦ M * twoNorm 𝕜 x b
      map_zero' := by simp
      add_le' := fun x y ↦ by
        calc
          M * twoNorm 𝕜 (x + y) b ≤ M * (twoNorm 𝕜 x b + twoNorm 𝕜 y b) :=
            mul_le_mul_of_nonneg_left (twoNorm_add_le x y b) hM
          _ = M * twoNorm 𝕜 x b + M * twoNorm 𝕜 y b := mul_add _ _ _
      neg' := fun x ↦ by simp
      smul' := fun c x ↦ by
        rw [twoNorm_smul_left]
        ring }
  exact Module.Dual.exists_extension_of_le_seminorm A φ₀ (p := p) hbound

private lemma norm_twoFunctionalFromDual_le {b : E} (hb : b ≠ 0) (φ : Module.Dual 𝕜 E)
    {M : ℝ} (hφ : ∀ x : E, ‖φ x‖ ≤ M * twoNorm 𝕜 x b) (x : E) (w : 𝕜 ∙ b) :
    ‖twoFunctionalFromDual hb φ x w‖ ≤ M * twoNorm 𝕜 x (w : E) := by
  set c : 𝕜 := (LinearEquiv.toSpanNonzeroSingleton 𝕜 E b hb).symm w
  have hw : (w : E) = c • b := (LinearEquiv.toSpanNonzeroSingleton_symm_apply_smul 𝕜 E b hb w).symm
  rw [twoFunctionalFromDual_apply, norm_mul, hw, twoNorm_smul_right]
  calc
    ‖φ x‖ * ‖c‖ ≤ (M * twoNorm 𝕜 x b) * ‖c‖ := mul_le_mul_of_nonneg_right (hφ x) (norm_nonneg c)
    _ = M * (‖c‖ * twoNorm 𝕜 x b) := by ring

/-- **White--Cobzaș--Mustață Hahn--Banach extension theorem** (ergonomic `E →ₗ[𝕜] (𝕜 ∙ b) →ₗ[𝕜] 𝕜`
form): any bounded bilinear `2`-functional `F₀` on `A × span 𝕜 {b}` extends to a bounded bilinear
`2`-functional `F` on `E × span 𝕜 {b}` with `twoFunctionalNormLeft 𝕜 F = twoFunctionalNorm 𝕜 F₀`. -/
theorem exists_extension_twoFunctionalLeft_span_singleton {A : Submodule 𝕜 E} {b : E}
    (F₀ : A →ₗ[𝕜] (𝕜 ∙ b) →ₗ[𝕜] 𝕜) (hF₀ : IsBoundedTwoFunctional 𝕜 F₀) :
    ∃ F : E →ₗ[𝕜] (𝕜 ∙ b) →ₗ[𝕜] 𝕜,
      IsBoundedTwoFunctionalLeft 𝕜 F ∧
      twoFunctionalNormLeft 𝕜 F = twoFunctionalNorm 𝕜 F₀ ∧
      ∀ (a : A) (w : 𝕜 ∙ b), F (a : E) w = F₀ a w := by
  by_cases hb : b = 0
  · subst hb
    have hzero : ∀ w : 𝕜 ∙ (0 : E), w = 0 := fun w ↦
      Subtype.ext (Submodule.mem_span_singleton.mp w.2 |>.elim fun _ hc ↦ by simp [← hc])
    have hnorm0 : twoFunctionalNorm 𝕜 F₀ = 0 :=
      le_antisymm (twoFunctionalNorm_le le_rfl fun a w ↦ by simp [hzero w])
        (twoFunctionalNorm_nonneg F₀)
    exact ⟨0, IsBoundedTwoFunctionalLeft.zero, by simp [hnorm0], fun a w ↦ by simp [hzero w]⟩
  · let b₀ : 𝕜 ∙ b := ⟨b, Submodule.mem_span_singleton_self b⟩
    let φ₀ : Module.Dual 𝕜 A :=
      { toFun := fun a ↦ F₀ a b₀
        map_add' := fun a₁ a₂ ↦ by simp
        map_smul' := fun c a ↦ by simp }
    have hφ₀ : ∀ a : A, ‖φ₀ a‖ ≤ twoFunctionalNorm 𝕜 F₀ * twoNorm 𝕜 (a : E) b :=
      fun a ↦ norm_apply_le_twoFunctionalNorm hF₀ a b₀
    obtain ⟨φ, hφ_ext, hφ_bound⟩ :=
      exists_linearMap_extension_of_le_twoNorm A φ₀ (twoFunctionalNorm_nonneg F₀) hφ₀
    let F : E →ₗ[𝕜] (𝕜 ∙ b) →ₗ[𝕜] 𝕜 := twoFunctionalFromDual hb φ
    have hF_bound : ∀ (x : E) (w : 𝕜 ∙ b),
        ‖F x w‖ ≤ twoFunctionalNorm 𝕜 F₀ * twoNorm 𝕜 x (w : E) :=
      norm_twoFunctionalFromDual_le hb φ hφ_bound
    have hF_bdd : IsBoundedTwoFunctionalLeft 𝕜 F :=
      isBoundedTwoFunctionalLeft_iff.mpr
        ⟨twoFunctionalNorm 𝕜 F₀, twoFunctionalNorm_nonneg F₀, hF_bound⟩
    have hF_ext : ∀ (a : A) (w : 𝕜 ∙ b), F (a : E) w = F₀ a w := by
      intro a w
      set c : 𝕜 := (LinearEquiv.toSpanNonzeroSingleton 𝕜 E b hb).symm w
      have hw_eq : w = c • b₀ := by
        apply Subtype.ext
        exact (LinearEquiv.toSpanNonzeroSingleton_symm_apply_smul 𝕜 E b hb w).symm
      rw [hw_eq, map_smul, map_smul, twoFunctionalFromDual_apply_self, hφ_ext a]
      rfl
    have hF_norm : twoFunctionalNormLeft 𝕜 F = twoFunctionalNorm 𝕜 F₀ := by
      refine le_antisymm (twoFunctionalNormLeft_le (twoFunctionalNorm_nonneg F₀) hF_bound) ?_
      refine twoFunctionalNorm_le (twoFunctionalNormLeft_nonneg F) fun a w ↦ ?_
      rw [← hF_ext a w]
      exact norm_apply_le_twoFunctionalNormLeft hF_bdd (a : E) w
    exact ⟨F, hF_bdd, hF_norm, hF_ext⟩

/-- **White--Cobzaș--Mustață Hahn--Banach extension theorem** on `(⊤ : Submodule 𝕜 E) × span 𝕜 {b}`:
any bounded bilinear `2`-functional `F₀` on `A × span 𝕜 {b}` extends to a bounded bilinear
`2`-functional `F` on `(⊤ : Submodule 𝕜 E) × span 𝕜 {b}` with
`twoFunctionalNorm 𝕜 F = twoFunctionalNorm 𝕜 F₀`. -/
theorem exists_extension_twoFunctional_span_singleton {A : Submodule 𝕜 E} {b : E}
    (F₀ : A →ₗ[𝕜] (𝕜 ∙ b) →ₗ[𝕜] 𝕜) (hF₀ : IsBoundedTwoFunctional 𝕜 F₀) :
    ∃ F : (⊤ : Submodule 𝕜 E) →ₗ[𝕜] (𝕜 ∙ b) →ₗ[𝕜] 𝕜,
      IsBoundedTwoFunctional 𝕜 F ∧
      twoFunctionalNorm 𝕜 F = twoFunctionalNorm 𝕜 F₀ ∧
      ∀ (a : A) (w : 𝕜 ∙ b), F ⟨(a : E), trivial⟩ w = F₀ a w := by
  obtain ⟨F, hF_bdd, hF_norm, hF_ext⟩ :=
    exists_extension_twoFunctionalLeft_span_singleton F₀ hF₀
  exact ⟨F.domRestrict ⊤, hF_bdd, hF_norm, hF_ext⟩

/-- **Directional Hahn--Banach separation theorem**: if `Y : Submodule 𝕜 E` and `x₀, b : E`
satisfy `0 < twoInfDist 𝕜 x₀ (Y : Set E) b`, there exists a bounded bilinear `2`-functional
`F : E →ₗ[𝕜] (𝕜 ∙ b) →ₗ[𝕜] 𝕜` of norm `1` vanishing on `Y × span 𝕜 {b}` with
`F x₀ ⟨b, _⟩ = twoInfDist 𝕜 x₀ (Y : Set E) b`. -/
theorem exists_twoFunctional_norm_one_eq_twoInfDist (Y : Submodule 𝕜 E) {x₀ b : E}
    (hδ : 0 < twoInfDist 𝕜 x₀ (Y : Set E) b) :
    ∃ F : E →ₗ[𝕜] (𝕜 ∙ b) →ₗ[𝕜] 𝕜,
      IsBoundedTwoFunctionalLeft 𝕜 F ∧
      twoFunctionalNormLeft 𝕜 F = 1 ∧
      (∀ y ∈ Y, ∀ w : 𝕜 ∙ b, F y w = 0) ∧
      F x₀ ⟨b, Submodule.mem_span_singleton_self b⟩ = (twoInfDist 𝕜 x₀ (Y : Set E) b : 𝕜) := by
  set δ : ℝ := twoInfDist 𝕜 x₀ (Y : Set E) b
  have hb : b ≠ 0 := by
    rintro rfl
    simp [δ] at hδ
  have hx₀ : x₀ ∉ Y := fun hx₀Y ↦ by
    have h0 : δ = 0 := twoInfDist_zero_of_mem hx₀Y
    linarith
  have hq : Y.mkQ x₀ ≠ 0 := fun hzero ↦ hx₀ ((Submodule.Quotient.mk_eq_zero Y).mp hzero)
  let eq_x₀ := LinearEquiv.toSpanNonzeroSingleton 𝕜 (E ⧸ Y) (Y.mkQ x₀) hq
  let A : Submodule 𝕜 E := (𝕜 ∙ Y.mkQ x₀).comap Y.mkQ
  let φ₀ : Module.Dual 𝕜 A :=
    { toFun := fun a ↦ (δ : 𝕜) * eq_x₀.symm ⟨Y.mkQ (a : E), a.2⟩
      map_add' := fun a₁ a₂ ↦ by
        simp only [Submodule.coe_add, map_add]
        have hsum : (⟨Y.mkQ (a₁ : E) + Y.mkQ (a₂ : E),
            (𝕜 ∙ Y.mkQ x₀).add_mem a₁.2 a₂.2⟩ : 𝕜 ∙ Y.mkQ x₀) =
            ⟨Y.mkQ (a₁ : E), a₁.2⟩ + ⟨Y.mkQ (a₂ : E), a₂.2⟩ := rfl
        rw [hsum, map_add, mul_add]
      map_smul' := fun c a ↦ by
        simp only [Submodule.coe_smul, map_smul, smul_eq_mul]
        have hsmul : (⟨c • Y.mkQ (a : E), (𝕜 ∙ Y.mkQ x₀).smul_mem c a.2⟩ : 𝕜 ∙ Y.mkQ x₀) =
            c • ⟨Y.mkQ (a : E), a.2⟩ := rfl
        rw [hsmul, map_smul, smul_eq_mul, RingHom.id_apply, mul_left_comm] }
  have hφ₀_bound : ∀ a : A, ‖φ₀ a‖ ≤ 1 * twoNorm 𝕜 (a : E) b := by
    intro a
    set μ : 𝕜 := eq_x₀.symm ⟨Y.mkQ (a : E), a.2⟩
    change ‖(δ : 𝕜) * μ‖ ≤ 1 * twoNorm 𝕜 (a : E) b
    rw [one_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos hδ]
    by_cases hμ : μ = 0
    · simp [hμ, twoNorm_nonneg]
    · have hmk : Y.mkQ (a : E) = μ • Y.mkQ x₀ :=
        (LinearEquiv.toSpanNonzeroSingleton_symm_apply_smul 𝕜 (E ⧸ Y) (Y.mkQ x₀) hq
          ⟨Y.mkQ (a : E), a.2⟩).symm
      have hy_mem : (a : E) - μ • x₀ ∈ Y := by
        rw [← Submodule.Quotient.mk_eq_zero Y, ← Y.mkQ_apply, map_sub, map_smul, hmk, sub_self]
      have hy'_mem : -(μ⁻¹ • ((a : E) - μ • x₀)) ∈ Y := Y.neg_mem (Y.smul_mem μ⁻¹ hy_mem)
      have hdist_le : δ ≤ twoNorm 𝕜 (x₀ - (-(μ⁻¹ • ((a : E) - μ • x₀)))) b :=
        twoInfDist_le_of_mem hy'_mem
      have hdiff : x₀ - (-(μ⁻¹ • ((a : E) - μ • x₀))) = μ⁻¹ • (a : E) := by
        rw [sub_neg_eq_add, smul_sub, smul_smul, inv_mul_cancel₀ hμ, one_smul]
        abel
      rw [hdiff, twoNorm_smul_left, norm_inv] at hdist_le
      have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ
      calc
        δ * ‖μ‖ ≤ (‖μ‖⁻¹ * twoNorm 𝕜 (a : E) b) * ‖μ‖ :=
          mul_le_mul_of_nonneg_right hdist_le (norm_nonneg μ)
        _ = twoNorm 𝕜 (a : E) b := by
          rw [mul_comm (‖μ‖⁻¹), mul_assoc, inv_mul_cancel₀ hμ_pos.ne', mul_one]
  obtain ⟨φ, hφ_ext, hφ_bound⟩ :=
    exists_linearMap_extension_of_le_twoNorm A φ₀ zero_le_one hφ₀_bound
  let F : E →ₗ[𝕜] (𝕜 ∙ b) →ₗ[𝕜] 𝕜 := twoFunctionalFromDual hb φ
  have hF_bound : ∀ (x : E) (w : 𝕜 ∙ b), ‖F x w‖ ≤ 1 * twoNorm 𝕜 x (w : E) :=
    norm_twoFunctionalFromDual_le hb φ hφ_bound
  have hF_bdd : IsBoundedTwoFunctionalLeft 𝕜 F :=
    isBoundedTwoFunctionalLeft_iff.mpr ⟨1, zero_le_one, hF_bound⟩
  have hF_van : ∀ y ∈ Y, ∀ w : 𝕜 ∙ b, F y w = 0 := by
    intro y hy w
    have hyA : y ∈ A := by
      change Y.mkQ y ∈ 𝕜 ∙ Y.mkQ x₀
      rw [Y.mkQ_apply y, (Submodule.Quotient.mk_eq_zero Y).mpr hy]
      exact Submodule.zero_mem _
    have hφy : φ y = 0 := by
      rw [hφ_ext ⟨y, hyA⟩]
      have hy0 : (⟨Y.mkQ y, hyA⟩ : 𝕜 ∙ Y.mkQ x₀) = 0 :=
        Subtype.ext ((Submodule.Quotient.mk_eq_zero Y).mpr hy)
      change (δ : 𝕜) * eq_x₀.symm ⟨Y.mkQ y, hyA⟩ = 0
      rw [hy0, map_zero, mul_zero]
    change φ y * (LinearEquiv.toSpanNonzeroSingleton 𝕜 E b hb).symm w = 0
    rw [hφy, zero_mul]
  have hFx₀ : F x₀ ⟨b, Submodule.mem_span_singleton_self b⟩ = (δ : 𝕜) := by
    change twoFunctionalFromDual hb φ x₀ ⟨b, Submodule.mem_span_singleton_self b⟩ = (δ : 𝕜)
    rw [twoFunctionalFromDual_apply_self]
    have hx₀A : x₀ ∈ A := Submodule.mem_span_singleton_self (Y.mkQ x₀)
    rw [hφ_ext ⟨x₀, hx₀A⟩]
    have hone : eq_x₀.symm ⟨Y.mkQ x₀, hx₀A⟩ = 1 := by
      rw [← LinearEquiv.toSpanNonzeroSingleton_one 𝕜 (E ⧸ Y) (Y.mkQ x₀) hq,
        LinearEquiv.symm_apply_apply]
    change (δ : 𝕜) * eq_x₀.symm ⟨Y.mkQ x₀, hx₀A⟩ = (δ : 𝕜)
    rw [hone, mul_one]
  have hF_norm : twoFunctionalNormLeft 𝕜 F = 1 := by
    refine le_antisymm (twoFunctionalNormLeft_le zero_le_one hF_bound) ?_
    by_contra! hlt
    set t : ℝ := twoFunctionalNormLeft 𝕜 F
    have ht0 : 0 ≤ t := twoFunctionalNormLeft_nonneg F
    set ε : ℝ := (1 - t) * δ / 2
    have hε : 0 < ε := by positivity
    obtain ⟨y, hyY, hy_lt⟩ :=
      (twoInfDist_lt_iff (𝕜 := 𝕜) (x₀ := x₀) (Y := (Y : Set E)) (b := b)
        ⟨0, Y.zero_mem⟩).mp (lt_add_of_pos_right δ hε)
    have hδ_le : δ ≤ t * (δ + ε) := by
      have hval : F (x₀ - y) ⟨b, Submodule.mem_span_singleton_self b⟩ = (δ : 𝕜) := by
        rw [map_sub, LinearMap.sub_apply, hF_van y hyY, sub_zero, hFx₀]
      calc
        δ = ‖(δ : 𝕜)‖ := by rw [RCLike.norm_ofReal, abs_of_pos hδ]
        _ = ‖F (x₀ - y) ⟨b, Submodule.mem_span_singleton_self b⟩‖ := by rw [hval]
        _ ≤ t * twoNorm 𝕜 (x₀ - y) b := norm_apply_le_twoFunctionalNormLeft hF_bdd _ _
        _ ≤ t * (δ + ε) := mul_le_mul_of_nonneg_left hy_lt.le ht0
    have hcontra : t * (δ + ε) < δ := by
      have ht_eps : t * ε ≤ ε := mul_le_of_le_one_left hε.le hlt.le
      have hmid : t * δ + ε = (1 + t) / 2 * δ := by simp only [ε]; ring
      have hlt_one : (1 + t) / 2 < 1 := by linarith
      calc
        t * (δ + ε) = t * δ + t * ε := mul_add t δ ε
        _ ≤ t * δ + ε := by linarith
        _ = (1 + t) / 2 * δ := hmid
        _ < 1 * δ := mul_lt_mul_of_pos_right hlt_one hδ
        _ = δ := one_mul δ
    linarith
  exact ⟨F, hF_bdd, hF_norm, hF_van, hFx₀⟩

/-- **Cobzaș--Mustață directional separation theorem**: if `Y : Submodule 𝕜 E` and `x₀, b : E`
satisfy `0 < twoInfDist 𝕜 x₀ (Y : Set E) b`, there exists a bounded bilinear `2`-functional
`F : E →ₗ[𝕜] (𝕜 ∙ b) →ₗ[𝕜] 𝕜` vanishing on `Y × span 𝕜 {b}` with
`F x₀ ⟨b, _⟩ = 1` and `twoFunctionalNormLeft 𝕜 F = (twoInfDist 𝕜 x₀ (Y : Set E) b)⁻¹`. -/
theorem exists_twoFunctional_eq_one_norm_inv (Y : Submodule 𝕜 E) {x₀ b : E}
    (hδ : 0 < twoInfDist 𝕜 x₀ (Y : Set E) b) :
    ∃ F : E →ₗ[𝕜] (𝕜 ∙ b) →ₗ[𝕜] 𝕜,
      IsBoundedTwoFunctionalLeft 𝕜 F ∧
      twoFunctionalNormLeft 𝕜 F = (twoInfDist 𝕜 x₀ (Y : Set E) b)⁻¹ ∧
      (∀ y ∈ Y, ∀ w : 𝕜 ∙ b, F y w = 0) ∧
      F x₀ ⟨b, Submodule.mem_span_singleton_self b⟩ = 1 := by
  obtain ⟨F₀, hF₀_bdd, hF₀_norm, hF₀_van, hF₀x₀⟩ :=
    exists_twoFunctional_norm_one_eq_twoInfDist Y hδ
  set δ : ℝ := twoInfDist 𝕜 x₀ (Y : Set E) b
  set c : 𝕜 := (δ : 𝕜)⁻¹
  have hδ_ne : (δ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hδ.ne'
  refine ⟨c • F₀, hF₀_bdd.smul c, ?_, ?_, ?_⟩
  · rw [twoFunctionalNormLeft_smul, hF₀_norm, mul_one, norm_inv, RCLike.norm_ofReal, abs_of_pos hδ]
  · intro y hy w
    simp [hF₀_van y hy w]
  · simp [c, hF₀x₀, inv_mul_cancel₀ hδ_ne]

/-- **Dual extremal characterization of directional best approximations**: for a subspace
`Y : Submodule 𝕜 E`, `x₀ : E`, and `y₀ ∈ Y` with `0 < twoNorm 𝕜 (x₀ - y₀) b`, `y₀` is a
`b`-directional best approximation to `x₀` in `Y` if and only if there exists a bounded bilinear
`2`-functional `F : E →ₗ[𝕜] (𝕜 ∙ b) →ₗ[𝕜] 𝕜` of norm `1` vanishing on `Y × span 𝕜 {b}` such that
`F (x₀ - y₀) ⟨b, _⟩ = twoNorm 𝕜 (x₀ - y₀) b`. -/
theorem mem_twoMetricProjSet_iff_exists_twoFunctional (Y : Submodule 𝕜 E) {x₀ y₀ b : E}
    (hy₀ : y₀ ∈ Y) (hpos : 0 < twoNorm 𝕜 (x₀ - y₀) b) :
    y₀ ∈ twoMetricProjSet 𝕜 (Y : Set E) b x₀ ↔
      ∃ F : E →ₗ[𝕜] (𝕜 ∙ b) →ₗ[𝕜] 𝕜,
        IsBoundedTwoFunctionalLeft 𝕜 F ∧
        twoFunctionalNormLeft 𝕜 F = 1 ∧
        (∀ y ∈ Y, ∀ w : 𝕜 ∙ b, F y w = 0) ∧
        F (x₀ - y₀) ⟨b, Submodule.mem_span_singleton_self b⟩ = (twoNorm 𝕜 (x₀ - y₀) b : 𝕜) := by
  constructor
  · intro hy₀_proj
    have hinf_eq : twoInfDist 𝕜 (x₀ - y₀) (Y : Set E) b = twoNorm 𝕜 (x₀ - y₀) b := by
      rw [PaperLib.Submodule.twoInfDist_sub_of_mem Y hy₀]
      exact (mem_twoMetricProjSet_iff.mp hy₀_proj).2.symm
    have hδ : 0 < twoInfDist 𝕜 (x₀ - y₀) (Y : Set E) b := hinf_eq ▸ hpos
    obtain ⟨F, hF_bdd, hF_norm, hF_van, hF_val⟩ :=
      exists_twoFunctional_norm_one_eq_twoInfDist Y hδ
    exact ⟨F, hF_bdd, hF_norm, hF_van, by rwa [hinf_eq] at hF_val⟩
  · rintro ⟨F, hF_bdd, hF_norm, hF_van, hF_val⟩
    refine (mem_twoMetricProjSet_iff_forall_le ⟨0, Y.zero_mem⟩).mpr ⟨hy₀, fun y hy ↦ ?_⟩
    have hsub_mem : y - y₀ ∈ Y := Y.sub_mem hy hy₀
    have hval' : F (x₀ - y) ⟨b, Submodule.mem_span_singleton_self b⟩ =
        (twoNorm 𝕜 (x₀ - y₀) b : 𝕜) := by
      have hdecomp : x₀ - y₀ = (x₀ - y) + (y - y₀) := by abel
      rw [← hF_val, hdecomp, map_add, LinearMap.add_apply, hF_van (y - y₀) hsub_mem, add_zero]
    calc
      twoNorm 𝕜 (x₀ - y₀) b = ‖(twoNorm 𝕜 (x₀ - y₀) b : 𝕜)‖ := by
        rw [RCLike.norm_ofReal, abs_of_nonneg (twoNorm_nonneg _ _)]
      _ = ‖F (x₀ - y) ⟨b, Submodule.mem_span_singleton_self b⟩‖ := by rw [hval']
      _ ≤ twoFunctionalNormLeft 𝕜 F * twoNorm 𝕜 (x₀ - y) b :=
        norm_apply_le_twoFunctionalNormLeft hF_bdd _ _
      _ = twoNorm 𝕜 (x₀ - y) b := by rw [hF_norm, one_mul]

end HahnBanach

/-! ### Section 4: Strict-convexity uniqueness of directional best approximations -/

section StrictConvexityHelpers

private lemma exists_smul_eq_sub_of_twoNorm_eq_zero {𝕜 E : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TwoNormedSpace 𝕜 E] {x₀ y b : E} (hb : b ≠ 0)
    (h0 : twoNorm 𝕜 (x₀ - y) b = 0) : ∃ c : 𝕜, c • b = x₀ - y := by
  have hdep : ¬ LinearIndependent 𝕜 ![b, x₀ - y] := by
    rw [← twoNorm_eq_zero_iff, twoNorm_comm]
    exact h0
  rw [LinearIndependent.pair_iff' hb, not_forall] at hdep
  obtain ⟨c, hc⟩ := hdep
  rw [not_not] at hc
  exact ⟨c, hc⟩

private lemma eq_of_twoInfDist_pos_of_midpoint_le {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TwoNormedSpace 𝕜 E] [IsStrictlyConvexTwoNorm 𝕜 E]
    {d : ℝ} (hd : 0 < d) {x₀ b y₁ y₂ : E}
    (hy₁d : twoNorm 𝕜 (x₀ - y₁) b = d) (hy₂d : twoNorm 𝕜 (x₀ - y₂) b = d)
    (hm_le : d ≤ (2⁻¹ : ℝ) * twoNorm 𝕜 ((x₀ - y₁) + (x₀ - y₂)) b)
    (hb : b ∉ Submodule.span 𝕜 ({x₀ - y₁, x₀ - y₂} : Set E)) : y₁ = y₂ := by
  have htri : twoNorm 𝕜 ((x₀ - y₁) + (x₀ - y₂)) b ≤ 2 * d := by
    calc
      twoNorm 𝕜 ((x₀ - y₁) + (x₀ - y₂)) b
        ≤ twoNorm 𝕜 (x₀ - y₁) b + twoNorm 𝕜 (x₀ - y₂) b := twoNorm_add_le _ _ b
      _ = d + d := by rw [hy₁d, hy₂d]
      _ = 2 * d := by ring
  have hsum_eq : twoNorm 𝕜 ((x₀ - y₁) + (x₀ - y₂)) b = 2 * d := by linarith
  set s : 𝕜 := ((d⁻¹ : ℝ) : 𝕜)
  set u₁ : E := s • (x₀ - y₁)
  set u₂ : E := s • (x₀ - y₂)
  have hs_norm : ‖s‖ = d⁻¹ := by rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hd)]
  have hu₁ : twoNorm 𝕜 u₁ b = 1 := by
    rw [twoNorm_smul_left, hs_norm, hy₁d, inv_mul_cancel₀ hd.ne']
  have hu₂ : twoNorm 𝕜 u₂ b = 1 := by
    rw [twoNorm_smul_left, hs_norm, hy₂d, inv_mul_cancel₀ hd.ne']
  have hu₁₂ : twoNorm 𝕜 (u₁ + u₂) b = 2 := by
    have heq : u₁ + u₂ = s • ((x₀ - y₁) + (x₀ - y₂)) := by rw [smul_add]
    rw [heq, twoNorm_smul_left, hs_norm, hsum_eq, mul_left_comm, inv_mul_cancel₀ hd.ne', mul_one]
  have hb_span : b ∉ Submodule.span 𝕜 ({u₁, u₂} : Set E) := by
    intro hmem
    have hsub_span : Submodule.span 𝕜 ({u₁, u₂} : Set E) ≤
        Submodule.span 𝕜 ({x₀ - y₁, x₀ - y₂} : Set E) := by
      rw [Submodule.span_le]
      rintro z (rfl | rfl)
      · exact Submodule.smul_mem _ s (Submodule.subset_span (Or.inl rfl))
      · exact Submodule.smul_mem _ s (Submodule.subset_span (Or.inr rfl))
    exact hb (hsub_span hmem)
  have hu_eq : u₁ = u₂ := IsStrictlyConvexTwoNorm.eq_of_twoNorm_add_eq hu₁ hu₂ hu₁₂ hb_span
  have hs_ne : s ≠ 0 := RCLike.ofReal_ne_zero.mpr (inv_ne_zero hd.ne')
  have hdiff_eq : x₀ - y₁ = x₀ - y₂ := by
    calc
      x₀ - y₁ = s⁻¹ • u₁ := by rw [smul_smul, inv_mul_cancel₀ hs_ne, one_smul]
      _ = s⁻¹ • u₂ := by rw [hu_eq]
      _ = x₀ - y₂ := by rw [smul_smul, inv_mul_cancel₀ hs_ne, one_smul]
  exact sub_right_inj.mp hdiff_eq

end StrictConvexityHelpers

section StrictConvexityUniqueness

/-- **Uniqueness of directional best approximations on convex subsets**: in a strictly convex
linear `2`-normed space over `RCLike 𝕜`, if `C : Set E` is real-convex and
`b ∉ Submodule.span 𝕜 ((fun y ↦ x₀ - y) '' C)`, then `twoMetricProjSet 𝕜 C b x₀` has at most one
element. -/
theorem subsingleton_twoMetricProjSet_of_convex {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TwoNormedSpace 𝕜 E]
    [IsStrictlyConvexTwoNorm 𝕜 E] {C : Set E} (hC : Convex ℝ C) {x₀ b : E}
    (hb : b ∉ Submodule.span 𝕜 ((fun y ↦ x₀ - y) '' C)) :
    (twoMetricProjSet 𝕜 C b x₀).Subsingleton := by
  rintro y₁ ⟨hy₁C, hy₁d⟩ y₂ ⟨hy₂C, hy₂d⟩
  set d : ℝ := twoInfDist 𝕜 x₀ C b
  rcases eq_or_lt_of_le (twoInfDist_nonneg (𝕜 := 𝕜) (x₀ := x₀) (Y := C) (b := b)) with hd0 | hd
  · have hb_ne : b ≠ 0 := by
      rintro rfl
      exact hb (Submodule.zero_mem _)
    have hcoord : ∀ {y : E}, y ∈ C → twoNorm 𝕜 (x₀ - y) b = 0 → y = x₀ := by
      intro y hyC hy0
      obtain ⟨c, hc⟩ := exists_smul_eq_sub_of_twoNorm_eq_zero hb_ne hy0
      have hc0 : c = 0 := by
        by_contra hc_ne
        have hb_mem : b ∈ Submodule.span 𝕜 ((fun z ↦ x₀ - z) '' C) := by
          have hmem : x₀ - y ∈ Submodule.span 𝕜 ((fun z ↦ x₀ - z) '' C) :=
            Submodule.subset_span (mem_image_of_mem _ hyC)
          have hb_eq : b = c⁻¹ • (x₀ - y) := by
            rw [← hc, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
          rw [hb_eq]
          exact Submodule.smul_mem _ c⁻¹ hmem
        exact hb hb_mem
      rw [hc0, zero_smul] at hc
      exact (sub_eq_zero.mp hc.symm).symm
    exact (hcoord hy₁C (hy₁d.trans hd0.symm)).trans (hcoord hy₂C (hy₂d.trans hd0.symm)).symm
  · set m : E := (2⁻¹ : ℝ) • y₁ + (2⁻¹ : ℝ) • y₂
    have hmC : m ∈ C := hC hy₁C hy₂C (by positivity) (by positivity) (by norm_num)
    have hdiff_m : x₀ - m = (2⁻¹ : ℝ) • ((x₀ - y₁) + (x₀ - y₂)) := by
      have hsum : (2⁻¹ : ℝ) • x₀ + (2⁻¹ : ℝ) • x₀ = x₀ := by
        rw [← add_smul]
        norm_num
      calc
        x₀ - m = ((2⁻¹ : ℝ) • x₀ + (2⁻¹ : ℝ) • x₀) - ((2⁻¹ : ℝ) • y₁ + (2⁻¹ : ℝ) • y₂) := by
          rw [hsum]
        _ = (2⁻¹ : ℝ) • ((x₀ - y₁) + (x₀ - y₂)) := by
          rw [smul_add, smul_sub, smul_sub]
          abel
    have hm_le : d ≤ (2⁻¹ : ℝ) * twoNorm 𝕜 ((x₀ - y₁) + (x₀ - y₂)) b := by
      have h1 : d ≤ twoNorm 𝕜 (x₀ - m) b := twoInfDist_le_of_mem hmC
      rwa [hdiff_m, twoNorm_real_smul_left, abs_of_pos (by norm_num)] at h1
    have hb_pair : b ∉ Submodule.span 𝕜 ({x₀ - y₁, x₀ - y₂} : Set E) := by
      intro hmem
      apply hb
      have hsub : Submodule.span 𝕜 ({x₀ - y₁, x₀ - y₂} : Set E) ≤
          Submodule.span 𝕜 ((fun y ↦ x₀ - y) '' C) := by
        rw [Submodule.span_le]
        rintro z (rfl | rfl)
        · exact Submodule.subset_span (mem_image_of_mem _ hy₁C)
        · exact Submodule.subset_span (mem_image_of_mem _ hy₂C)
      exact hsub hmem
    exact eq_of_twoInfDist_pos_of_midpoint_le hd hy₁d hy₂d hm_le hb_pair

end StrictConvexityUniqueness

end PaperLib.NormedSpace

namespace PaperLib.IsCompact

open PaperLib.NormedSpace

/-- Every nonempty compact real-convex subset `C` off the directional shear span admits a unique
`b`-directional best approximation to `x₀` in a strictly convex linear `2`-normed space over
`RCLike 𝕜`. -/
theorem existsUnique_mem_twoMetricProjSet_of_convex {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TwoNormedSpace 𝕜 E]
    [IsStrictlyConvexTwoNorm 𝕜 E] [TopologicalSpace E]
    (hws : WithSeminorms (twoNormSeminormFamily 𝕜 E)) {C : Set E} (hC_compact : IsCompact C)
    (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C) {x₀ b : E}
    (hb : b ∉ Submodule.span 𝕜 ((fun y ↦ x₀ - y) '' C)) :
    ∃! y : E, y ∈ twoMetricProjSet 𝕜 C b x₀ := by
  obtain ⟨y, hy⟩ := exists_mem_twoMetricProjSet hws hC_compact hC_ne b x₀
  exact ⟨y, hy, fun z hz ↦ (subsingleton_twoMetricProjSet_of_convex hC_conv hb) hz hy⟩

end PaperLib.IsCompact

namespace PaperLib.Submodule

open PaperLib.NormedSpace

section StrictConvexitySubmodule

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TwoNormedSpace 𝕜 E]
  [IsStrictlyConvexTwoNorm 𝕜 E]

/-- **Sharp subspace uniqueness of directional best approximations**: in a strictly convex linear
`2`-normed space over `RCLike 𝕜`, if `Y : Submodule 𝕜 E` and `b ∉ Y`, then every `x₀ : E` admits
at most one `b`-directional best approximation in `Y` (with no positivity assumption on
`twoInfDist 𝕜 x₀ (Y : Set E) b`). -/
theorem subsingleton_twoMetricProjSet_of_not_mem (Y : Submodule 𝕜 E) {b : E} (hb : b ∉ Y)
    (x₀ : E) :
    (twoMetricProjSet 𝕜 (Y : Set E) b x₀).Subsingleton := by
  rintro y₁ ⟨hy₁Y, hy₁d⟩ y₂ ⟨hy₂Y, hy₂d⟩
  have hb_ne : b ≠ 0 := by
    rintro rfl
    exact hb Y.zero_mem
  set d : ℝ := twoInfDist 𝕜 x₀ (Y : Set E) b
  rcases eq_or_lt_of_le
      (twoInfDist_nonneg (𝕜 := 𝕜) (x₀ := x₀) (Y := (Y : Set E)) (b := b)) with hd0 | hd
  · obtain ⟨c₁, hc₁⟩ := exists_smul_eq_sub_of_twoNorm_eq_zero hb_ne (hy₁d.trans hd0.symm)
    obtain ⟨c₂, hc₂⟩ := exists_smul_eq_sub_of_twoNorm_eq_zero hb_ne (hy₂d.trans hd0.symm)
    have hdiff_mem : (c₁ - c₂) • b ∈ Y := by
      have heq : (c₁ - c₂) • b = y₂ - y₁ := by
        calc
          (c₁ - c₂) • b = (x₀ - y₁) - (x₀ - y₂) := by rw [sub_smul, hc₁, hc₂]
          _ = y₂ - y₁ := by abel
      rw [heq]
      exact Y.sub_mem hy₂Y hy₁Y
    have hcdiff : c₁ - c₂ = 0 := by
      by_contra hne
      have hb_eq : b = (c₁ - c₂)⁻¹ • ((c₁ - c₂) • b) := by
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      exact hb (hb_eq ▸ Y.smul_mem _ hdiff_mem)
    have hy_diff : y₂ - y₁ = 0 := by
      calc
        y₂ - y₁ = (x₀ - y₁) - (x₀ - y₂) := by abel
        _ = (c₁ - c₂) • b := by rw [← hc₁, ← hc₂, sub_smul]
        _ = 0 := by rw [hcdiff, zero_smul]
    exact (sub_eq_zero.mp hy_diff).symm
  · set half : 𝕜 := (2 : 𝕜)⁻¹
    have hhalf_norm : ‖half‖ = 2⁻¹ := by simp [half]
    have htwo_half : (2 : 𝕜) * half = 1 := mul_inv_cancel₀ two_ne_zero
    set m : E := half • (y₁ + y₂)
    have hmY : m ∈ Y := Y.smul_mem half (Y.add_mem hy₁Y hy₂Y)
    have hdiff_m : x₀ - m = half • ((x₀ - y₁) + (x₀ - y₂)) := by
      have hx_eq : x₀ = half • (x₀ + x₀) := by
        rw [← two_smul 𝕜 x₀, smul_smul, mul_comm half 2, htwo_half, one_smul]
      calc
        x₀ - m = half • (x₀ + x₀) - half • (y₁ + y₂) := by conv_lhs => rw [hx_eq]
        _ = half • ((x₀ - y₁) + (x₀ - y₂)) := by
          rw [← smul_sub]
          congr 1
          abel
    have hm_le : d ≤ (2⁻¹ : ℝ) * twoNorm 𝕜 ((x₀ - y₁) + (x₀ - y₂)) b := by
      have h1 : d ≤ twoNorm 𝕜 (x₀ - m) b := twoInfDist_le_of_mem hmY
      rwa [hdiff_m, twoNorm_smul_left, hhalf_norm] at h1
    have hb_pair : b ∉ Submodule.span 𝕜 ({x₀ - y₁, x₀ - y₂} : Set E) := by
      intro hmem
      obtain ⟨α, β, hab⟩ := Submodule.mem_span_pair.mp hmem
      by_cases hsum0 : α + β = 0
      · have hb_eq : b = -(α • y₁ + β • y₂) := by
          calc
            b = α • (x₀ - y₁) + β • (x₀ - y₂) := hab.symm
            _ = (α + β) • x₀ - (α • y₁ + β • y₂) := by
              rw [add_smul, smul_sub, smul_sub]
              abel
            _ = -(α • y₁ + β • y₂) := by rw [hsum0, zero_smul, zero_sub]
        exact hb (hb_eq ▸ Y.neg_mem (Y.add_mem (Y.smul_mem α hy₁Y) (Y.smul_mem β hy₂Y)))
      · set γ : 𝕜 := (α + β)⁻¹
        set y_star : E := γ • (α • y₁ + β • y₂)
        have hy_starY : y_star ∈ Y :=
          Y.smul_mem γ (Y.add_mem (Y.smul_mem α hy₁Y) (Y.smul_mem β hy₂Y))
        have hdiff_star : x₀ - y_star = γ • b := by
          have hγb : γ • b = γ • ((α + β) • x₀ - (α • y₁ + β • y₂)) := by
            congr 1
            rw [← hab, add_smul, smul_sub, smul_sub]
            abel
          rw [hγb, smul_sub, smul_smul, inv_mul_cancel₀ hsum0, one_smul]
        have hd_le : d ≤ twoNorm 𝕜 (x₀ - y_star) b := twoInfDist_le_of_mem hy_starY
        rw [hdiff_star, twoNorm_smul_left, twoNorm_self, mul_zero] at hd_le
        linarith
    exact eq_of_twoInfDist_pos_of_midpoint_le hd hy₁d hy₂d hm_le hb_pair

/-- Every finite-dimensional subspace `Y : Submodule 𝕜 E` not containing `b` admits a unique
`b`-directional best approximation to every `x₀ : E` in a strictly convex linear `2`-normed space
over `RCLike 𝕜`. -/
theorem existsUnique_mem_twoMetricProjSet_of_finiteDimensional (Y : Submodule 𝕜 E)
    [FiniteDimensional 𝕜 Y] {b : E} (hb : b ∉ Y) (x₀ : E) :
    ∃! y : E, y ∈ twoMetricProjSet 𝕜 (Y : Set E) b x₀ := by
  obtain ⟨y, hy⟩ := exists_mem_twoMetricProjSet_of_finiteDimensional Y b x₀
  exact ⟨y, hy, fun z hz ↦ (subsingleton_twoMetricProjSet_of_not_mem Y hb x₀) hz hy⟩

end StrictConvexitySubmodule

end PaperLib.Submodule
