/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Topology.Instances.Int
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Radial Lipschitz Cutoffs, Controlled Semi-Local Operators, and Tapering

General pseudometric-space infrastructure for radial $1$-Lipschitz cutoffs, bounded-support
$1$-Lipschitz tapering, and semi-local operators at controlled scale, proved under standard Lean
axioms:

1. **Radial $1$-Lipschitz cutoffs (`PaperLib.Metric.radialCutoff`)**: for a center `x` and scale
   `ζ`, `radialCutoff x ζ z = max (min ζ (2 * ζ - dist x z)) 0` is globally $1$-Lipschitz, equals
   `ζ` on `closedBall x ζ`, vanishes outside `ball x (2 * ζ)`, and has compact support in proper
   spaces and finite support whenever balls are finite.
2. **$1$-Lipschitz tapering (`PaperLib.Metric.lipTaper`)**: truncating `f` pointwise to the band
   `[-radialCutoff x ζ, radialCutoff x ζ]` preserves $1$-Lipschitzness, bounds
   `|lipTaper x ζ f|` by `ζ`, localizes support to `ball x (2 * ζ)`, and coincides with `f` on
   `closedBall x r` whenever `|f x| ≤ M` and `M + r ≤ ζ`.
3. **Semi-local operators (`PaperLib.Metric.IsSemiLocalOn`,
   `PaperLib.Metric.IsUniformlySemiLocalOn`, `PaperLib.Metric.IsControlledSemiLocalOn`,
   `PaperLib.Metric.IsStronglySemiLocalOn`)**: abstract locality classes for not necessarily
   linear operators `A : (α → ℝ) → (α → ℝ)` on a domain `D`, equivalence with vanishing on closed
   balls for subtractive/linear operators, bridges from uniform semi-locality to controlled and
   strong semi-locality, semi-locality of compositions and iterates, and the Lipschitz tapering
   invariance theorem for controlled semi-local operators.
4. **Sharpness (`PaperLib.Metric.exists_lipTaper_ne_of_le_const_real`)**: positive and negative
   internal witnesses on `ℝ` and `ℤ`, plus a sharpness counterexample showing that the two-sided
   bound `|f x| ≤ M` (rather than the one-sided bound `f x ≤ M`) is necessary for uniform-scale
   Lipschitz tapering.

## Main definitions

* `PaperLib.Metric.radialCutoff`: radial $1$-Lipschitz cutoff centered at `x` with scale `ζ`.
* `PaperLib.Metric.lipTaper`: $1$-Lipschitz tapering of `f` to the band
  `[-radialCutoff x ζ, radialCutoff x ζ]`.
* `PaperLib.Metric.IsSemiLocalOn`, `PaperLib.Metric.IsUniformlySemiLocalOn`,
  `PaperLib.Metric.IsControlledSemiLocalOn`, `PaperLib.Metric.IsStronglySemiLocalOn`: locality
  classes for operators on pseudometric spaces.

## Main results

* `PaperLib.Metric.radialCutoff_def`, `PaperLib.Metric.radialCutoff_self`,
  `PaperLib.Metric.radialCutoff_nonneg`, `PaperLib.Metric.radialCutoff_le`,
  `PaperLib.Metric.radialCutoff_eq_zero_of_nonpos`, `PaperLib.Metric.radialCutoff_eq_of_dist_le`,
  `PaperLib.Metric.radialCutoff_eq_of_mem_closedBall`,
  `PaperLib.Metric.radialCutoff_eq_zero_of_le_dist`,
  `PaperLib.Metric.support_radialCutoff_subset_ball`,
  `PaperLib.Metric.lipschitzWith_one_radialCutoff`,
  `PaperLib.Metric.hasCompactSupport_radialCutoff`, `PaperLib.Metric.finite_support_radialCutoff`,
  `PaperLib.Metric.finite_support_radialCutoff_of_closedBall`.
* `PaperLib.Metric.lipTaper_def`, `PaperLib.Metric.lipTaper_zero`,
  `PaperLib.Metric.lipTaper_neg`, `PaperLib.Metric.lipschitzWith_lipTaper`,
  `PaperLib.Metric.lipschitzWith_one_lipTaper`, `PaperLib.Metric.abs_lipTaper_le_radialCutoff`,
  `PaperLib.Metric.abs_lipTaper_le`, `PaperLib.Metric.lipTaper_eq_zero_of_le_dist`,
  `PaperLib.Metric.support_lipTaper_subset_support_radialCutoff`,
  `PaperLib.Metric.support_lipTaper_subset_ball`, `PaperLib.Metric.hasCompactSupport_lipTaper`,
  `PaperLib.Metric.finite_support_lipTaper`,
  `PaperLib.Metric.finite_support_lipTaper_of_closedBall`,
  `PaperLib.Metric.lipTaper_eq_of_abs_le`, `PaperLib.Metric.lipTaper_self_eq_of_abs_le`,
  `PaperLib.Metric.lipTaper_eq_of_lipschitzWith_one`,
  `PaperLib.Metric.lipTaper_eq_of_lipschitzWith_one_of_eq_zero`.
* `PaperLib.Metric.isSemiLocalOn_iff`, `PaperLib.Metric.isUniformlySemiLocalOn_iff`,
  `PaperLib.Metric.isControlledSemiLocalOn_iff`, `PaperLib.Metric.isStronglySemiLocalOn_iff`,
  `PaperLib.Metric.IsSemiLocalOn.radius_pos`, `PaperLib.Metric.IsSemiLocalOn.apply_eq_of_eqOn`,
  `PaperLib.Metric.IsSemiLocalOn.mono_domain`, `PaperLib.Metric.IsSemiLocalOn.mono_radius`,
  `PaperLib.Metric.IsSemiLocalOn.congr`, `PaperLib.Metric.IsUniformlySemiLocalOn.radius_pos`,
  `PaperLib.Metric.IsUniformlySemiLocalOn.apply_eq_of_eqOn`,
  `PaperLib.Metric.IsControlledSemiLocalOn.isSemiLocalOn`,
  `PaperLib.Metric.IsControlledSemiLocalOn.radius_pos`,
  `PaperLib.Metric.IsControlledSemiLocalOn.monotoneOn_modulus`,
  `PaperLib.Metric.IsControlledSemiLocalOn.modulus_nonneg`,
  `PaperLib.Metric.IsControlledSemiLocalOn.abs_radius_sub_le`,
  `PaperLib.Metric.IsControlledSemiLocalOn.radius_le_of_mem_closedBall`,
  `PaperLib.Metric.IsControlledSemiLocalOn.closedBall_subset_of_mem_closedBall`,
  `PaperLib.Metric.IsStronglySemiLocalOn.isSemiLocalOn`,
  `PaperLib.Metric.IsStronglySemiLocalOn.finite_support_apply`,
  `PaperLib.Metric.isSemiLocalOn_iff_zero_of_eqOn_zero`,
  `PaperLib.Metric.isSemiLocalOn_linearMap_iff_zero_of_eqOn_zero`,
  `PaperLib.Metric.IsUniformlySemiLocalOn.isControlledSemiLocalOn`,
  `PaperLib.Metric.IsUniformlySemiLocalOn.support_apply_subset_biUnion`,
  `PaperLib.Metric.IsUniformlySemiLocalOn.isStronglySemiLocalOn`,
  `PaperLib.Metric.IsSemiLocalOn.comp_of_controlled`,
  `PaperLib.Metric.IsControlledSemiLocalOn.comp_self`,
  `PaperLib.Metric.IsUniformlySemiLocalOn.iterate`,
  `PaperLib.Metric.lipTaper_apply_eq_on_closedBall_sharp`,
  `PaperLib.Metric.lipTaper_apply_eq_on_closedBall`,
  `PaperLib.Metric.lipTaper_apply_eq_on_closedBall_of_eq_zero`,
  `PaperLib.Metric.lipTaper_apply_eq_of_pair`.
* `PaperLib.Metric.exists_lipTaper_ne_of_le_const_real`.

## References

* E. J. McShane, *Extension of range of functions*, Bulletin of the American Mathematical Society
  (1934), `doi:10.1090/s0002-9904-1934-05978-0`.
* Jean-Baptiste Hiriart-Urruty, *Extension of Lipschitz functions*, Journal of Mathematical Analysis
  and Applications (1980), `doi:10.1016/0022-247x(80)90246-2`.
* Nik Weaver, *Lipschitz Algebras*, World Scientific, 1999, `doi:10.1142/4100`.
* Juha Heinonen, *Lectures on Analysis on Metric Spaces*, Springer, 2001,
  `doi:10.1007/978-1-4613-0131-8`.
* Ştefan Cobzaş, Radu Miculescu, and Adriana Nicolae, *Lipschitz Functions*, Springer, 2019,
  `doi:10.1007/978-3-030-16489-8`.
-/

public section

open Set
open scoped NNReal

namespace PaperLib

namespace Metric

open _root_.Metric

/-! ### Radial $1$-Lipschitz cutoffs -/

section RadialCutoff
variable {α : Type*} [PseudoMetricSpace α]

/-- The radial $1$-Lipschitz cutoff centered at `x` with scale `ζ`:
`χ_ζ(z) = max (min ζ (2 * ζ - dist x z)) 0`. It equals `ζ` on `closedBall x ζ`, interpolates
linearly to `0` across `ζ ≤ dist x z ≤ 2 * ζ`, and vanishes outside `ball x (2 * ζ)`. -/
noncomputable def radialCutoff (x : α) (ζ : ℝ) (z : α) : ℝ :=
  max (min ζ (2 * ζ - dist x z)) 0

theorem radialCutoff_def (x : α) (ζ : ℝ) (z : α) :
    radialCutoff x ζ z = max (min ζ (2 * ζ - dist x z)) 0 := by rfl

@[simp, grind =]
theorem radialCutoff_self (x : α) (ζ : ℝ) : radialCutoff x ζ x = max ζ 0 := by
  rw [radialCutoff_def, dist_self, sub_zero]
  by_cases hζ : 0 ≤ ζ
  · rw [min_eq_left (by linarith : ζ ≤ 2 * ζ)]
  · push Not at hζ
    rw [min_eq_right (by linarith : 2 * ζ ≤ ζ), max_eq_right (by linarith),
      max_eq_right hζ.le]

theorem radialCutoff_nonneg (x : α) (ζ : ℝ) (z : α) : 0 ≤ radialCutoff x ζ z :=
  le_max_right _ _

theorem radialCutoff_le (x : α) {ζ : ℝ} (hζ : 0 ≤ ζ) (z : α) : radialCutoff x ζ z ≤ ζ :=
  max_le (min_le_left _ _) hζ

theorem radialCutoff_eq_zero_of_nonpos (x : α) {ζ : ℝ} (hζ : ζ ≤ 0) (z : α) :
    radialCutoff x ζ z = 0 :=
  max_eq_right ((min_le_left _ _).trans hζ)

/-- On `dist x z ≤ ζ`, the radial cutoff equals `ζ`. -/
theorem radialCutoff_eq_of_dist_le {x z : α} {ζ : ℝ} (hz : dist x z ≤ ζ) :
    radialCutoff x ζ z = ζ := by
  have hζ : 0 ≤ ζ := dist_nonneg.trans hz
  rw [radialCutoff_def, min_eq_left (by linarith), max_eq_left hζ]

/-- On `closedBall x ζ`, the radial cutoff equals `ζ`. -/
theorem radialCutoff_eq_of_mem_closedBall {x z : α} {ζ : ℝ} (hz : z ∈ closedBall x ζ) :
    radialCutoff x ζ z = ζ :=
  radialCutoff_eq_of_dist_le (mem_closedBall'.mp hz)

/-- Outside `ball x (2 * ζ)`, the radial cutoff vanishes. -/
theorem radialCutoff_eq_zero_of_le_dist {x z : α} {ζ : ℝ} (hz : 2 * ζ ≤ dist x z) :
    radialCutoff x ζ z = 0 :=
  max_eq_right ((min_le_right _ _).trans (by linarith))

/-- The support of `radialCutoff x ζ` is contained in `ball x (2 * ζ)`. -/
theorem support_radialCutoff_subset_ball (x : α) (ζ : ℝ) :
    Function.support (radialCutoff x ζ) ⊆ ball x (2 * ζ) := by
  intro z hz
  rw [Function.mem_support] at hz
  rw [mem_ball']
  by_contra hle
  push Not at hle
  exact hz (radialCutoff_eq_zero_of_le_dist hle)

/-- The radial cutoff `radialCutoff x ζ` is globally $1$-Lipschitz for every `ζ : ℝ`. -/
theorem lipschitzWith_one_radialCutoff (x : α) (ζ : ℝ) :
    LipschitzWith 1 (radialCutoff x ζ) := by
  have hlin : LipschitzWith 1 (fun z : α ↦ 2 * ζ - dist x z) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [_root_.Real.dist_eq, NNReal.coe_one, one_mul, sub_sub_sub_cancel_left, abs_sub_comm,
        dist_comm x u, dist_comm x v]
      exact abs_dist_sub_le u v x
  have hmin : LipschitzWith 1 (fun z : α ↦ min ζ (2 * ζ - dist x z)) := by
    simpa only [max_eq_right (zero_le_one' ℝ≥0)] using (LipschitzWith.const ζ).min hlin
  change LipschitzWith 1 (fun z : α ↦ max (min ζ (2 * ζ - dist x z)) 0)
  simpa only [max_eq_left (zero_le_one' ℝ≥0)] using hmin.max (LipschitzWith.const (0 : ℝ))

/-- In a proper pseudometric space, `radialCutoff x ζ` has compact support. -/
theorem hasCompactSupport_radialCutoff [ProperSpace α] (x : α) (ζ : ℝ) :
    HasCompactSupport (radialCutoff x ζ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (2 * ζ))
    ((support_radialCutoff_subset_ball x ζ).trans ball_subset_closedBall)

/-- If `ball x (2 * ζ)` is finite, then `radialCutoff x ζ` has finite support. -/
theorem finite_support_radialCutoff {x : α} {ζ : ℝ} (hfin : (ball x (2 * ζ)).Finite) :
    (Function.support (radialCutoff x ζ)).Finite :=
  hfin.subset (support_radialCutoff_subset_ball x ζ)

/-- If `closedBall x (2 * ζ)` is finite, then `radialCutoff x ζ` has finite support. -/
theorem finite_support_radialCutoff_of_closedBall {x : α} {ζ : ℝ}
    (hfin : (closedBall x (2 * ζ)).Finite) :
    (Function.support (radialCutoff x ζ)).Finite :=
  hfin.subset ((support_radialCutoff_subset_ball x ζ).trans ball_subset_closedBall)

end RadialCutoff

/-! ### $1$-Lipschitz tapering -/

section LipTaper
variable {α : Type*} [PseudoMetricSpace α]

/-- The $1$-Lipschitz tapering of `f` centered at `x` with scale `ζ`:
`lipTaper x ζ f z = min (max (-radialCutoff x ζ z) (f z)) (radialCutoff x ζ z)`. -/
noncomputable def lipTaper (x : α) (ζ : ℝ) (f : α → ℝ) (z : α) : ℝ :=
  min (max (-radialCutoff x ζ z) (f z)) (radialCutoff x ζ z)

theorem lipTaper_def (x : α) (ζ : ℝ) (f : α → ℝ) (z : α) :
    lipTaper x ζ f z = min (max (-radialCutoff x ζ z) (f z)) (radialCutoff x ζ z) := by rfl

@[simp, grind =]
theorem lipTaper_zero (x : α) (ζ : ℝ) (z : α) : lipTaper x ζ 0 z = 0 := by
  have hc := radialCutoff_nonneg x ζ z
  rw [lipTaper_def, Pi.zero_apply, max_eq_right (by linarith), min_eq_left hc]

theorem lipTaper_neg (x : α) (ζ : ℝ) (f : α → ℝ) (z : α) :
    lipTaper x ζ (-f) z = -lipTaper x ζ f z := by
  have hc := radialCutoff_nonneg x ζ z
  simp only [lipTaper_def, Pi.neg_apply]
  rcases le_total (f z) (-radialCutoff x ζ z) with hlo | hlo
  · have h1 : max (-radialCutoff x ζ z) (-f z) = -f z := max_eq_right (by linarith)
    have h2 : min (-f z) (radialCutoff x ζ z) = radialCutoff x ζ z := min_eq_right (by linarith)
    have h3 : max (-radialCutoff x ζ z) (f z) = -radialCutoff x ζ z := max_eq_left hlo
    have h4 : min (-radialCutoff x ζ z) (radialCutoff x ζ z) = -radialCutoff x ζ z :=
      min_eq_left (by linarith)
    rw [h1, h2, h3, h4, neg_neg]
  · rcases le_total (f z) (radialCutoff x ζ z) with hhi | hhi
    · have h1 : max (-radialCutoff x ζ z) (-f z) = -f z := max_eq_right (by linarith)
      have h2 : min (-f z) (radialCutoff x ζ z) = -f z := min_eq_left (by linarith)
      have h3 : max (-radialCutoff x ζ z) (f z) = f z := max_eq_right hlo
      have h4 : min (f z) (radialCutoff x ζ z) = f z := min_eq_left hhi
      rw [h1, h2, h3, h4]
    · have h1 : max (-radialCutoff x ζ z) (-f z) = -radialCutoff x ζ z := max_eq_left (by linarith)
      have h2 : min (-radialCutoff x ζ z) (radialCutoff x ζ z) = -radialCutoff x ζ z :=
        min_eq_left (by linarith)
      have h3 : max (-radialCutoff x ζ z) (f z) = f z := max_eq_right hlo
      have h4 : min (f z) (radialCutoff x ζ z) = radialCutoff x ζ z := min_eq_right hhi
      rw [h1, h2, h3, h4]

/-- Tapering a `K`-Lipschitz function produces a `(max 1 K)`-Lipschitz function. -/
theorem lipschitzWith_lipTaper {K : ℝ≥0} {f : α → ℝ} (hf : LipschitzWith K f) (x : α) (ζ : ℝ) :
    LipschitzWith (max 1 K) (lipTaper x ζ f) := by
  have hχ : LipschitzWith 1 (radialCutoff x ζ) := lipschitzWith_one_radialCutoff x ζ
  have hneg : LipschitzWith 1 (fun z ↦ -radialCutoff x ζ z) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [_root_.Real.dist_eq, neg_sub_neg, abs_sub_comm]
      simpa only [_root_.Real.dist_eq] using hχ.dist_le_mul u v
  have hmax : LipschitzWith (max 1 K) (fun z ↦ max (-radialCutoff x ζ z) (f z)) :=
    hneg.max hf
  have hmin : LipschitzWith (max (max 1 K) 1) (lipTaper x ζ f) := hmax.min hχ
  simpa only [max_eq_left (le_max_left (1 : ℝ≥0) K)] using hmin

/-- Tapering a $1$-Lipschitz function preserves $1$-Lipschitz regularity. -/
theorem lipschitzWith_one_lipTaper {f : α → ℝ} (hf : LipschitzWith 1 f) (x : α) (ζ : ℝ) :
    LipschitzWith 1 (lipTaper x ζ f) := by
  simpa only [max_self] using lipschitzWith_lipTaper hf x ζ

/-- Pointwise envelope bound `|lipTaper x ζ f z| ≤ radialCutoff x ζ z`. -/
theorem abs_lipTaper_le_radialCutoff (x : α) (ζ : ℝ) (f : α → ℝ) (z : α) :
    |lipTaper x ζ f z| ≤ radialCutoff x ζ z := by
  have hc := radialCutoff_nonneg x ζ z
  rw [lipTaper_def, abs_le]
  exact ⟨le_min (le_max_left _ _) (by linarith), min_le_right _ _⟩

/-- Uniform bound `|lipTaper x ζ f z| ≤ ζ` for `0 ≤ ζ`. -/
theorem abs_lipTaper_le (x : α) {ζ : ℝ} (hζ : 0 ≤ ζ) (f : α → ℝ) (z : α) :
    |lipTaper x ζ f z| ≤ ζ :=
  (abs_lipTaper_le_radialCutoff x ζ f z).trans (radialCutoff_le x hζ z)

/-- Outside `ball x (2 * ζ)`, the tapered function vanishes. -/
theorem lipTaper_eq_zero_of_le_dist {x z : α} {ζ : ℝ} (hz : 2 * ζ ≤ dist x z) (f : α → ℝ) :
    lipTaper x ζ f z = 0 := by
  have h := abs_lipTaper_le_radialCutoff x ζ f z
  rw [radialCutoff_eq_zero_of_le_dist hz] at h
  exact abs_nonpos_iff.mp h

theorem support_lipTaper_subset_support_radialCutoff (x : α) (ζ : ℝ) (f : α → ℝ) :
    Function.support (lipTaper x ζ f) ⊆ Function.support (radialCutoff x ζ) := by
  intro z hz
  rw [Function.mem_support] at hz ⊢
  intro h0
  have h := abs_lipTaper_le_radialCutoff x ζ f z
  rw [h0] at h
  exact hz (abs_nonpos_iff.mp h)

/-- The support of `lipTaper x ζ f` is contained in `ball x (2 * ζ)`. -/
theorem support_lipTaper_subset_ball (x : α) (ζ : ℝ) (f : α → ℝ) :
    Function.support (lipTaper x ζ f) ⊆ ball x (2 * ζ) :=
  (support_lipTaper_subset_support_radialCutoff x ζ f).trans (support_radialCutoff_subset_ball x ζ)

/-- In a proper pseudometric space, `lipTaper x ζ f` has compact support. -/
theorem hasCompactSupport_lipTaper [ProperSpace α] (x : α) (ζ : ℝ) (f : α → ℝ) :
    HasCompactSupport (lipTaper x ζ f) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (2 * ζ))
    ((support_lipTaper_subset_ball x ζ f).trans ball_subset_closedBall)

/-- If `ball x (2 * ζ)` is finite, then `lipTaper x ζ f` has finite support. -/
theorem finite_support_lipTaper {x : α} {ζ : ℝ} (hfin : (ball x (2 * ζ)).Finite) (f : α → ℝ) :
    (Function.support (lipTaper x ζ f)).Finite :=
  hfin.subset (support_lipTaper_subset_ball x ζ f)

/-- If `closedBall x (2 * ζ)` is finite, then `lipTaper x ζ f` has finite support. -/
theorem finite_support_lipTaper_of_closedBall {x : α} {ζ : ℝ}
    (hfin : (closedBall x (2 * ζ)).Finite) (f : α → ℝ) :
    (Function.support (lipTaper x ζ f)).Finite :=
  hfin.subset ((support_lipTaper_subset_ball x ζ f).trans ball_subset_closedBall)

/-- Pointwise agreement: `lipTaper x ζ f z = f z` whenever `dist x z ≤ ζ` and `|f z| ≤ ζ`. -/
theorem lipTaper_eq_of_abs_le {x z : α} {ζ : ℝ} {f : α → ℝ}
    (hz : dist x z ≤ ζ) (hfz : |f z| ≤ ζ) :
    lipTaper x ζ f z = f z := by
  rw [lipTaper_def, radialCutoff_eq_of_dist_le hz]
  rcases abs_le.mp hfz with ⟨hlo, hhi⟩
  rw [max_eq_right hlo, min_eq_left hhi]

/-- At the center `x`, `lipTaper x ζ f x = f x` whenever `|f x| ≤ ζ`. -/
theorem lipTaper_self_eq_of_abs_le {x : α} {ζ : ℝ} {f : α → ℝ} (hfx : |f x| ≤ ζ) :
    lipTaper x ζ f x = f x :=
  lipTaper_eq_of_abs_le (by rw [dist_self]; exact (abs_nonneg _).trans hfx) hfx

/-- Sharp tapering agreement on `closedBall x r`: if `f` is $1$-Lipschitz with `|f x| ≤ M` and
`M + r ≤ ζ`, then `lipTaper x ζ f` coincides with `f` on `closedBall x r`. -/
theorem lipTaper_eq_of_lipschitzWith_one {x z : α} {M r ζ : ℝ} {f : α → ℝ}
    (hf : LipschitzWith 1 f) (hfx : |f x| ≤ M) (hζ : M + r ≤ ζ) (hz : z ∈ closedBall x r) :
    lipTaper x ζ f z = f z := by
  have hM : 0 ≤ M := (abs_nonneg (f x)).trans hfx
  have hdist : dist x z ≤ r := mem_closedBall'.mp hz
  have hdiff : |f z - f x| ≤ dist x z := by
    have h := hf.dist_le_mul z x
    rwa [_root_.Real.dist_eq, NNReal.coe_one, one_mul, dist_comm] at h
  have hfz : |f z| ≤ ζ := by
    calc |f z| = |(f z - f x) + f x| := by ring_nf
      _ ≤ |f z - f x| + |f x| := abs_add_le _ _
      _ ≤ dist x z + M := add_le_add hdiff hfx
      _ ≤ r + M := by linarith
      _ ≤ ζ := by linarith
  exact lipTaper_eq_of_abs_le (by linarith) hfz

/-- Tapering agreement on `closedBall x r` for a $1$-Lipschitz function normalized by `f x = 0`. -/
theorem lipTaper_eq_of_lipschitzWith_one_of_eq_zero {x z : α} {r ζ : ℝ} {f : α → ℝ}
    (hf : LipschitzWith 1 f) (hfx : f x = 0) (hζ : r ≤ ζ) (hz : z ∈ closedBall x r) :
    lipTaper x ζ f z = f z :=
  lipTaper_eq_of_lipschitzWith_one hf (by rw [hfx, abs_zero]) (by linarith) hz

end LipTaper

/-! ### Semi-local operators at controlled scale -/

section SemiLocal
variable {α : Type*} [PseudoMetricSpace α]

/-- An operator `A : (α → ℝ) → (α → ℝ)` (not necessarily linear) is `R`-semi-local on a domain
`D ⊆ α → ℝ` if `R x > 0` for every `x` and `A f x = A g x` whenever `f, g ∈ D` coincide on
`closedBall x (R x)`. -/
def IsSemiLocalOn (A : (α → ℝ) → (α → ℝ)) (D : Set (α → ℝ)) (R : α → ℝ) : Prop :=
  (∀ x, 0 < R x) ∧
    ∀ x, ∀ f ∈ D, ∀ g ∈ D, (∀ z ∈ closedBall x (R x), f z = g z) → A f x = A g x

/-- An operator `A : (α → ℝ) → (α → ℝ)` is uniformly semi-local on `D` at scale `R₀` if it is
semi-local on `D` with the constant radius function `fun _ ↦ R₀`. -/
def IsUniformlySemiLocalOn (A : (α → ℝ) → (α → ℝ)) (D : Set (α → ℝ)) (R₀ : ℝ) : Prop :=
  IsSemiLocalOn A D (fun _ ↦ R₀)

/-- An operator `A : (α → ℝ) → (α → ℝ)` is semi-local on `D` at a controlled scale `(R, s)` if it
is `R`-semi-local on `D` and `s : ℝ → ℝ` is a nonnegative nondecreasing modulus on `[0, ∞)`
satisfying `|R y - R x| ≤ s (dist x y)` for all `x, y`. -/
def IsControlledSemiLocalOn (A : (α → ℝ) → (α → ℝ)) (D : Set (α → ℝ))
    (R : α → ℝ) (s : ℝ → ℝ) : Prop :=
  IsSemiLocalOn A D R ∧ MonotoneOn s (Set.Ici 0) ∧ (∀ r ≥ 0, 0 ≤ s r) ∧
    ∀ x y, |R y - R x| ≤ s (dist x y)

/-- An operator `A : (α → ℝ) → (α → ℝ)` is strongly `R`-semi-local on `D` if it is `R`-semi-local
on `D` and maps finitely supported functions in `D` to finitely supported functions. -/
def IsStronglySemiLocalOn (A : (α → ℝ) → (α → ℝ)) (D : Set (α → ℝ)) (R : α → ℝ) : Prop :=
  IsSemiLocalOn A D R ∧
    ∀ f ∈ D, (Function.support f).Finite → (Function.support (A f)).Finite

theorem isSemiLocalOn_iff {A : (α → ℝ) → (α → ℝ)} {D : Set (α → ℝ)} {R : α → ℝ} :
    IsSemiLocalOn A D R ↔
      (∀ x, 0 < R x) ∧
        ∀ x, ∀ f ∈ D, ∀ g ∈ D, (∀ z ∈ closedBall x (R x), f z = g z) → A f x = A g x :=
  Iff.rfl

theorem isUniformlySemiLocalOn_iff {A : (α → ℝ) → (α → ℝ)} {D : Set (α → ℝ)} {R₀ : ℝ} :
    IsUniformlySemiLocalOn A D R₀ ↔ IsSemiLocalOn A D (fun _ ↦ R₀) :=
  Iff.rfl

theorem isControlledSemiLocalOn_iff {A : (α → ℝ) → (α → ℝ)} {D : Set (α → ℝ)}
    {R : α → ℝ} {s : ℝ → ℝ} :
    IsControlledSemiLocalOn A D R s ↔
      IsSemiLocalOn A D R ∧ MonotoneOn s (Set.Ici 0) ∧ (∀ r ≥ 0, 0 ≤ s r) ∧
        ∀ x y, |R y - R x| ≤ s (dist x y) :=
  Iff.rfl

theorem isStronglySemiLocalOn_iff {A : (α → ℝ) → (α → ℝ)} {D : Set (α → ℝ)} {R : α → ℝ} :
    IsStronglySemiLocalOn A D R ↔
      IsSemiLocalOn A D R ∧
        ∀ f ∈ D, (Function.support f).Finite → (Function.support (A f)).Finite :=
  Iff.rfl

theorem IsSemiLocalOn.radius_pos {A : (α → ℝ) → (α → ℝ)} {D : Set (α → ℝ)} {R : α → ℝ}
    (hA : IsSemiLocalOn A D R) (x : α) : 0 < R x :=
  hA.1 x

theorem IsSemiLocalOn.apply_eq_of_eqOn {A : (α → ℝ) → (α → ℝ)} {D : Set (α → ℝ)} {R : α → ℝ}
    (hA : IsSemiLocalOn A D R) {x : α} {f g : α → ℝ} (hf : f ∈ D) (hg : g ∈ D)
    (heq : ∀ z ∈ closedBall x (R x), f z = g z) : A f x = A g x :=
  hA.2 x f hf g hg heq

theorem IsSemiLocalOn.mono_domain {A : (α → ℝ) → (α → ℝ)} {D D' : Set (α → ℝ)} {R : α → ℝ}
    (hA : IsSemiLocalOn A D R) (hsub : D' ⊆ D) : IsSemiLocalOn A D' R :=
  ⟨hA.1, fun x f hf g hg heq ↦ hA.2 x f (hsub hf) g (hsub hg) heq⟩

theorem IsSemiLocalOn.mono_radius {A : (α → ℝ) → (α → ℝ)} {D : Set (α → ℝ)} {R R' : α → ℝ}
    (hA : IsSemiLocalOn A D R) (hle : ∀ x, R x ≤ R' x) : IsSemiLocalOn A D R' :=
  ⟨fun x ↦ (hA.1 x).trans_le (hle x), fun x f hf g hg heq ↦
    hA.2 x f hf g hg fun z hz ↦ heq z (closedBall_subset_closedBall (hle x) hz)⟩

theorem IsSemiLocalOn.congr {A B : (α → ℝ) → (α → ℝ)} {D : Set (α → ℝ)} {R : α → ℝ}
    (hAB : ∀ f ∈ D, ∀ x, A f x = B f x) :
    IsSemiLocalOn A D R ↔ IsSemiLocalOn B D R := by
  refine and_congr Iff.rfl ?_
  constructor <;> intro h x f hf g hg heq
  · rw [← hAB f hf x, ← hAB g hg x]; exact h x f hf g hg heq
  · rw [hAB f hf x, hAB g hg x]; exact h x f hf g hg heq

theorem IsUniformlySemiLocalOn.radius_pos {A : (α → ℝ) → (α → ℝ)} {D : Set (α → ℝ)} {R₀ : ℝ}
    [Nonempty α] (hA : IsUniformlySemiLocalOn A D R₀) : 0 < R₀ :=
  hA.1 (Classical.arbitrary α)

theorem IsUniformlySemiLocalOn.apply_eq_of_eqOn {A : (α → ℝ) → (α → ℝ)} {D : Set (α → ℝ)} {R₀ : ℝ}
    (hA : IsUniformlySemiLocalOn A D R₀) {x : α} {f g : α → ℝ} (hf : f ∈ D) (hg : g ∈ D)
    (heq : ∀ z ∈ closedBall x R₀, f z = g z) : A f x = A g x :=
  hA.2 x f hf g hg heq

theorem IsControlledSemiLocalOn.isSemiLocalOn {A : (α → ℝ) → (α → ℝ)} {D : Set (α → ℝ)}
    {R : α → ℝ} {s : ℝ → ℝ} (hA : IsControlledSemiLocalOn A D R s) : IsSemiLocalOn A D R :=
  hA.1

theorem IsControlledSemiLocalOn.radius_pos {A : (α → ℝ) → (α → ℝ)} {D : Set (α → ℝ)}
    {R : α → ℝ} {s : ℝ → ℝ} (hA : IsControlledSemiLocalOn A D R s) (x : α) : 0 < R x :=
  hA.1.1 x

theorem IsControlledSemiLocalOn.monotoneOn_modulus {A : (α → ℝ) → (α → ℝ)} {D : Set (α → ℝ)}
    {R : α → ℝ} {s : ℝ → ℝ} (hA : IsControlledSemiLocalOn A D R s) : MonotoneOn s (Set.Ici 0) :=
  hA.2.1

theorem IsControlledSemiLocalOn.modulus_nonneg {A : (α → ℝ) → (α → ℝ)} {D : Set (α → ℝ)}
    {R : α → ℝ} {s : ℝ → ℝ} (hA : IsControlledSemiLocalOn A D R s) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ s r :=
  hA.2.2.1 r hr

theorem IsControlledSemiLocalOn.abs_radius_sub_le {A : (α → ℝ) → (α → ℝ)} {D : Set (α → ℝ)}
    {R : α → ℝ} {s : ℝ → ℝ} (hA : IsControlledSemiLocalOn A D R s) (x y : α) :
    |R y - R x| ≤ s (dist x y) :=
  hA.2.2.2 x y

/-- Controlled growth of the locality radius across a closed ball: for `y ∈ closedBall x r`,
`R y ≤ R x + s r`. -/
theorem IsControlledSemiLocalOn.radius_le_of_mem_closedBall {A : (α → ℝ) → (α → ℝ)}
    {D : Set (α → ℝ)} {R : α → ℝ} {s : ℝ → ℝ} (hA : IsControlledSemiLocalOn A D R s)
    {x y : α} {r : ℝ} (hy : y ∈ closedBall x r) :
    R y ≤ R x + s r := by
  have hd : dist x y ≤ r := mem_closedBall'.mp hy
  have hr : 0 ≤ r := dist_nonneg.trans hd
  have hs : s (dist x y) ≤ s r := hA.monotoneOn_modulus dist_nonneg hr hd
  have habs := hA.abs_radius_sub_le x y
  linarith [(abs_le.mp habs).2]

/-- Ball containment under controlled semi-locality: if `y ∈ closedBall x r`, then
`closedBall y (R y) ⊆ closedBall x (r + R x + s r)`. -/
theorem IsControlledSemiLocalOn.closedBall_subset_of_mem_closedBall {A : (α → ℝ) → (α → ℝ)}
    {D : Set (α → ℝ)} {R : α → ℝ} {s : ℝ → ℝ} (hA : IsControlledSemiLocalOn A D R s)
    {x y : α} {r : ℝ} (hy : y ∈ closedBall x r) :
    closedBall y (R y) ⊆ closedBall x (r + R x + s r) := by
  intro z hz
  rw [mem_closedBall'] at hy hz ⊢
  have hRy := hA.radius_le_of_mem_closedBall (mem_closedBall'.mpr hy)
  calc dist x z ≤ dist x y + dist y z := dist_triangle x y z
    _ ≤ r + R y := add_le_add hy hz
    _ ≤ r + (R x + s r) := by linarith
    _ = r + R x + s r := by ring

theorem IsStronglySemiLocalOn.isSemiLocalOn {A : (α → ℝ) → (α → ℝ)} {D : Set (α → ℝ)} {R : α → ℝ}
    (hA : IsStronglySemiLocalOn A D R) : IsSemiLocalOn A D R :=
  hA.1

theorem IsStronglySemiLocalOn.finite_support_apply {A : (α → ℝ) → (α → ℝ)} {D : Set (α → ℝ)}
    {R : α → ℝ} (hA : IsStronglySemiLocalOn A D R) {f : α → ℝ} (hf : f ∈ D)
    (hsupp : (Function.support f).Finite) : (Function.support (A f)).Finite :=
  hA.2 f hf hsupp

/-- For a subtractive operator `A` on a domain `D` containing `0` and closed under subtraction,
`R`-semi-locality is equivalent to vanishing at `x` whenever `f ∈ D` vanishes on
`closedBall x (R x)`. -/
theorem isSemiLocalOn_iff_zero_of_eqOn_zero {A : (α → ℝ) → (α → ℝ)} {D : Set (α → ℝ)} {R : α → ℝ}
    (hD0 : (0 : α → ℝ) ∈ D) (hD_sub : ∀ f ∈ D, ∀ g ∈ D, f - g ∈ D)
    (hA_sub : ∀ f ∈ D, ∀ g ∈ D, ∀ x, A (f - g) x = A f x - A g x) :
    IsSemiLocalOn A D R ↔
      (∀ x, 0 < R x) ∧ ∀ x, ∀ f ∈ D, (∀ z ∈ closedBall x (R x), f z = 0) → A f x = 0 := by
  have hA0 : ∀ x, A 0 x = 0 := fun x ↦ by
    have h := hA_sub 0 hD0 0 hD0 x
    simpa only [sub_self] using h
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · intro h x f hf hzero
    rw [← hA0 x]
    exact h x f hf 0 hD0 fun z hz ↦ by simpa only [Pi.zero_apply] using hzero z hz
  · intro h x f hf g hg heq
    have hsub : A (f - g) x = 0 :=
      h x (f - g) (hD_sub f hf g hg) fun z hz ↦ by
        simp only [Pi.sub_apply, sub_eq_zero]; exact heq z hz
    rw [hA_sub f hf g hg x] at hsub
    exact sub_eq_zero.mp hsub

/-- For a linear operator `A : (α → ℝ) →ₗ[ℝ] (α → ℝ)` on a submodule `D`, `R`-semi-locality is
equivalent to vanishing at `x` whenever `f ∈ D` vanishes on `closedBall x (R x)`. -/
theorem isSemiLocalOn_linearMap_iff_zero_of_eqOn_zero
    (A : (α → ℝ) →ₗ[ℝ] (α → ℝ)) (D : Submodule ℝ (α → ℝ)) (R : α → ℝ) :
    IsSemiLocalOn A (D : Set (α → ℝ)) R ↔
      (∀ x, 0 < R x) ∧
        ∀ x, ∀ f ∈ D, (∀ z ∈ closedBall x (R x), f z = 0) → A f x = 0 :=
  isSemiLocalOn_iff_zero_of_eqOn_zero D.zero_mem (fun _ hf _ hg ↦ D.sub_mem hf hg)
    (fun f _ g _ x ↦ by rw [map_sub, Pi.sub_apply])

/-- Every uniformly semi-local operator is semi-local at a controlled scale with zero modulus. -/
theorem IsUniformlySemiLocalOn.isControlledSemiLocalOn {A : (α → ℝ) → (α → ℝ)}
    {D : Set (α → ℝ)} {R₀ : ℝ} (hA : IsUniformlySemiLocalOn A D R₀) :
    IsControlledSemiLocalOn A D (fun _ ↦ R₀) (fun _ ↦ 0) :=
  ⟨hA, monotoneOn_const, fun _ _ ↦ le_rfl, fun _ _ ↦ by simp only [sub_self, abs_zero, le_rfl]⟩

/-- Support propagation for uniformly semi-local operators preserving `0`: `support (A f)` lies in
the `R₀`-neighborhood of `support f`. -/
theorem IsUniformlySemiLocalOn.support_apply_subset_biUnion {A : (α → ℝ) → (α → ℝ)}
    {D : Set (α → ℝ)} {R₀ : ℝ} (hA : IsUniformlySemiLocalOn A D R₀)
    (hD0 : (0 : α → ℝ) ∈ D) (hA0 : A 0 = 0) {f : α → ℝ} (hf : f ∈ D) :
    Function.support (A f) ⊆ ⋃ z ∈ Function.support f, closedBall z R₀ := by
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hnot
  apply hx
  have heq : ∀ z ∈ closedBall x R₀, f z = (0 : α → ℝ) z := by
    intro z hz
    by_contra hfz
    exact hnot <|
      mem_biUnion (Function.mem_support.mpr hfz) (mem_closedBall'.mpr (mem_closedBall.mp hz))
  have hAf := hA.apply_eq_of_eqOn hf hD0 heq
  rw [hAf, hA0, Pi.zero_apply]

/-- Every uniformly semi-local operator preserving `0` on a space with finite `R₀`-balls is
strongly semi-local. -/
theorem IsUniformlySemiLocalOn.isStronglySemiLocalOn {A : (α → ℝ) → (α → ℝ)}
    {D : Set (α → ℝ)} {R₀ : ℝ} (hA : IsUniformlySemiLocalOn A D R₀)
    (hball : ∀ x : α, (closedBall x R₀).Finite)
    (hD0 : (0 : α → ℝ) ∈ D) (hA0 : A 0 = 0) :
    IsStronglySemiLocalOn A D (fun _ ↦ R₀) :=
  ⟨hA, fun _ hf hsupp ↦
    (hsupp.biUnion fun z _ ↦ hball z).subset (hA.support_apply_subset_biUnion hD0 hA0 hf)⟩

/-- Composition of a semi-local operator `B` with a controlled semi-local operator `A`:
`B ∘ A` is semi-local on `D` with radius `x ↦ R_B x + R_A x + s_A (R_B x)`. -/
theorem IsSemiLocalOn.comp_of_controlled {A B : (α → ℝ) → (α → ℝ)} {D D' : Set (α → ℝ)}
    {R_A R_B : α → ℝ} {s_A : ℝ → ℝ}
    (hA : IsControlledSemiLocalOn A D R_A s_A) (hB : IsSemiLocalOn B D' R_B)
    (hmap : ∀ f ∈ D, A f ∈ D') :
    IsSemiLocalOn (B ∘ A) D (fun x ↦ R_B x + R_A x + s_A (R_B x)) := by
  refine ⟨fun x ↦ ?_, fun x f hf g hg heq ↦ ?_⟩
  · have hRB := hB.radius_pos x
    have hRA := hA.radius_pos x
    have hs := hA.modulus_nonneg hRB.le
    linarith
  · apply hB.apply_eq_of_eqOn (hmap f hf) (hmap g hg)
    intro y hy
    exact hA.isSemiLocalOn.apply_eq_of_eqOn hf hg fun z hz ↦
      heq z (hA.closedBall_subset_of_mem_closedBall hy hz)

/-- The square `A ∘ A` of a controlled semi-local operator with scale `(R, s)` is semi-local with
radius `x ↦ 2 * R x + s (R x)`. -/
theorem IsControlledSemiLocalOn.comp_self {A : (α → ℝ) → (α → ℝ)} {D : Set (α → ℝ)}
    {R : α → ℝ} {s : ℝ → ℝ} (hA : IsControlledSemiLocalOn A D R s)
    (hmap : ∀ f ∈ D, A f ∈ D) :
    IsSemiLocalOn (A ∘ A) D (fun x ↦ 2 * R x + s (R x)) := by
  have h := hA.isSemiLocalOn.comp_of_controlled hA hmap
  have hfun : (fun x ↦ R x + R x + s (R x)) = (fun x ↦ 2 * R x + s (R x)) := by
    funext x; ring
  rwa [hfun] at h

/-- The `n`-th iterate (`n ≥ 1`) of a uniformly semi-local operator at scale `R₀` is uniformly
semi-local at scale `n * R₀`. -/
theorem IsUniformlySemiLocalOn.iterate {A : (α → ℝ) → (α → ℝ)} {D : Set (α → ℝ)} {R₀ : ℝ}
    (hA : IsUniformlySemiLocalOn A D R₀) (hmap : ∀ f ∈ D, A f ∈ D) :
    ∀ {n : ℕ}, 0 < n → IsUniformlySemiLocalOn (A^[n]) D (n * R₀) := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction k with
  | zero =>
    simpa only [Nat.cast_one, one_mul, Function.iterate_one] using hA
  | succ m ih =>
    have hm : 0 < m + 1 := Nat.succ_pos m
    have hprev := ih hm
    have hmap_iter : ∀ f ∈ D, A^[m + 1] f ∈ D := by
      intro f hf
      clear ih hprev
      induction (m + 1) with
      | zero => simpa only [Function.iterate_zero, id_eq] using hf
      | succ j hj =>
        rw [Function.iterate_succ_apply']
        exact hmap _ hj
    have hcomp := hA.comp_of_controlled hprev.isControlledSemiLocalOn hmap_iter
    have hfun : (fun _ : α ↦ R₀ + (↑(m + 1) : ℝ) * R₀ + 0) =
        (fun _ : α ↦ (↑(m + 2) : ℝ) * R₀) := by
      funext _; push_cast; ring
    have hiter : A ∘ A^[m + 1] = A^[m + 2] := by
      funext f; exact (Function.iterate_succ_apply' A (m + 1) f).symm
    rw [hfun, hiter] at hcomp
    exact hcomp

/-- Sharp Lipschitz tapering invariance theorem for controlled semi-local operators: if `A` is
controlled semi-local with scale `(R, s)`, `M + (r + R x + s r) ≤ ζ`, `f ∈ D` is $1$-Lipschitz
with `|f x| ≤ M`, and `lipTaper x ζ f ∈ D`, then `lipTaper x ζ f` agrees with `f` on
`closedBall x (r + R x + s r)`, `A (lipTaper x ζ f)` agrees with `A f` on `closedBall x r`,
and `support (lipTaper x ζ f) ⊆ ball x (2 * ζ)`. -/
theorem lipTaper_apply_eq_on_closedBall_sharp {A : (α → ℝ) → (α → ℝ)} {D : Set (α → ℝ)}
    {R : α → ℝ} {s : ℝ → ℝ} (hA : IsControlledSemiLocalOn A D R s)
    {x : α} {M r ζ : ℝ} {f : α → ℝ}
    (hζ : M + (r + R x + s r) ≤ ζ) (hfD : f ∈ D) (hf : LipschitzWith 1 f)
    (hfx : |f x| ≤ M) (htD : lipTaper x ζ f ∈ D) :
    (∀ z ∈ closedBall x (r + R x + s r), lipTaper x ζ f z = f z) ∧
      (∀ y ∈ closedBall x r, A (lipTaper x ζ f) y = A f y) ∧
      Function.support (lipTaper x ζ f) ⊆ ball x (2 * ζ) := by
  have hagree : ∀ z ∈ closedBall x (r + R x + s r), lipTaper x ζ f z = f z :=
    fun z hz ↦ lipTaper_eq_of_lipschitzWith_one hf hfx hζ hz
  refine ⟨hagree, fun y hy ↦ ?_, support_lipTaper_subset_ball x ζ f⟩
  exact hA.isSemiLocalOn.apply_eq_of_eqOn htD hfD fun z hz ↦
    hagree z (hA.closedBall_subset_of_mem_closedBall hy hz)

/-- Lipschitz tapering invariance theorem for controlled semi-local operators at scale `Λ ≥ R x`:
if `M + 2 * Λ + s Λ ≤ ζ`, `f ∈ D` is $1$-Lipschitz with `|f x| ≤ M`, and `lipTaper x ζ f ∈ D`,
then `lipTaper x ζ f` agrees with `f` on `closedBall x (2 * Λ + s Λ)`, `A (lipTaper x ζ f)`
agrees with `A f` on `closedBall x Λ`, and `support (lipTaper x ζ f) ⊆ ball x (2 * ζ)`. -/
theorem lipTaper_apply_eq_on_closedBall {A : (α → ℝ) → (α → ℝ)} {D : Set (α → ℝ)}
    {R : α → ℝ} {s : ℝ → ℝ} (hA : IsControlledSemiLocalOn A D R s)
    {x : α} {Λ M ζ : ℝ} {f : α → ℝ}
    (hΛ : R x ≤ Λ) (hζ : M + 2 * Λ + s Λ ≤ ζ) (hfD : f ∈ D) (hf : LipschitzWith 1 f)
    (hfx : |f x| ≤ M) (htD : lipTaper x ζ f ∈ D) :
    (∀ z ∈ closedBall x (2 * Λ + s Λ), lipTaper x ζ f z = f z) ∧
      (∀ y ∈ closedBall x Λ, A (lipTaper x ζ f) y = A f y) ∧
      Function.support (lipTaper x ζ f) ⊆ ball x (2 * ζ) := by
  have hsharp := lipTaper_apply_eq_on_closedBall_sharp hA (r := Λ) (by linarith) hfD hf hfx htD
  refine ⟨fun z hz ↦ lipTaper_eq_of_lipschitzWith_one hf hfx (by linarith) hz,
    hsharp.2.1, hsharp.2.2⟩

/-- Specialization of `lipTaper_apply_eq_on_closedBall` to `1`-Lipschitz functions normalized by
`f x = 0`. -/
theorem lipTaper_apply_eq_on_closedBall_of_eq_zero {A : (α → ℝ) → (α → ℝ)} {D : Set (α → ℝ)}
    {R : α → ℝ} {s : ℝ → ℝ} (hA : IsControlledSemiLocalOn A D R s)
    {x : α} {Λ ζ : ℝ} {f : α → ℝ}
    (hΛ : R x ≤ Λ) (hζ : 2 * Λ + s Λ ≤ ζ) (hfD : f ∈ D) (hf : LipschitzWith 1 f)
    (hfx : f x = 0) (htD : lipTaper x ζ f ∈ D) :
    (∀ z ∈ closedBall x (2 * Λ + s Λ), lipTaper x ζ f z = f z) ∧
      (∀ y ∈ closedBall x Λ, A (lipTaper x ζ f) y = A f y) ∧
      Function.support (lipTaper x ζ f) ⊆ ball x (2 * ζ) :=
  lipTaper_apply_eq_on_closedBall hA hΛ (by linarith) hfD hf (by rw [hfx, abs_zero]) htD

/-- Two-point tapering invariance for variational formulations: if `f ∈ D` is $1$-Lipschitz with
`f x = 0`, `R x + dist x y + s (dist x y) ≤ ζ`, and `lipTaper x ζ f ∈ D`, then `lipTaper x ζ f`
and `A (lipTaper x ζ f)` agree with `f` and `A f` at both `x` and `y`, while
`support (lipTaper x ζ f) ⊆ ball x (2 * ζ)`. -/
theorem lipTaper_apply_eq_of_pair {A : (α → ℝ) → (α → ℝ)} {D : Set (α → ℝ)}
    {R : α → ℝ} {s : ℝ → ℝ} (hA : IsControlledSemiLocalOn A D R s)
    {x y : α} {ζ : ℝ} {f : α → ℝ}
    (hζ : R x + dist x y + s (dist x y) ≤ ζ) (hfD : f ∈ D) (hf : LipschitzWith 1 f)
    (hfx : f x = 0) (htD : lipTaper x ζ f ∈ D) :
    lipTaper x ζ f x = f x ∧ lipTaper x ζ f y = f y ∧
      A (lipTaper x ζ f) x = A f x ∧ A (lipTaper x ζ f) y = A f y ∧
      Function.support (lipTaper x ζ f) ⊆ ball x (2 * ζ) := by
  have hsharp := lipTaper_apply_eq_on_closedBall_sharp hA (r := dist x y) (M := 0)
    (by linarith) hfD hf (by rw [hfx, abs_zero]) htD
  have hRx := hA.radius_pos x
  have hs := hA.modulus_nonneg (dist_nonneg (x := x) (y := y))
  have hx_mem : x ∈ closedBall x (dist x y) := mem_closedBall_self dist_nonneg
  have hy_mem : y ∈ closedBall x (dist x y) := mem_closedBall'.mpr le_rfl
  refine ⟨?_, ?_, hsharp.2.1 x hx_mem, hsharp.2.1 y hy_mem, hsharp.2.2⟩
  · exact hsharp.1 x (mem_closedBall_self (by linarith [dist_nonneg (x := x) (y := y)]))
  · exact hsharp.1 y (mem_closedBall'.mpr (by linarith))

end SemiLocal

/-! ### Nontrivial witnesses and sharpness counterexample -/

section Witnesses

/-- Positive `[Nontrivial]` witness on `ℝ`: the identity operator is uniformly semi-local at
scale `1` (and hence controlled semi-local with constant radius `1` and zero modulus). -/
private theorem exists_isUniformlySemiLocalOn_real :
    ∃ A : (ℝ → ℝ) → (ℝ → ℝ),
      IsUniformlySemiLocalOn A Set.univ 1 ∧
        IsControlledSemiLocalOn A Set.univ (fun _ ↦ 1) (fun _ ↦ 0) := by
  have hid : IsUniformlySemiLocalOn (id : (ℝ → ℝ) → (ℝ → ℝ)) Set.univ 1 :=
    ⟨fun _ ↦ zero_lt_one, fun x f _ g _ heq ↦ heq x (mem_closedBall_self zero_le_one)⟩
  exact ⟨id, hid, hid.isControlledSemiLocalOn⟩

/-- Positive `[Nontrivial]` witness on `ℤ`: the unit shift `f ↦ (z ↦ f (z + 1))` is uniformly
semi-local at scale `1` and strongly semi-local on `Set.univ`. -/
private theorem exists_isStronglySemiLocalOn_int :
    ∃ A : (ℤ → ℝ) → (ℤ → ℝ),
      IsUniformlySemiLocalOn A Set.univ 1 ∧ IsStronglySemiLocalOn A Set.univ (fun _ ↦ 1) := by
  let A : (ℤ → ℝ) → (ℤ → ℝ) := fun f z ↦ f (z + 1)
  have hA : IsUniformlySemiLocalOn A Set.univ 1 := by
    refine ⟨fun _ ↦ zero_lt_one, fun x f _ g _ heq ↦ ?_⟩
    apply heq (x + 1)
    rw [mem_closedBall, Int.dist_eq]
    norm_num
  have hball : ∀ x : ℤ, (closedBall x 1).Finite :=
    fun x ↦ (isCompact_closedBall x 1).finite_of_discrete
  exact ⟨A, hA, hA.isStronglySemiLocalOn hball (mem_univ 0) rfl⟩

/-- Negative `[Nontrivial]` witness on `ℝ`: the global evaluation operator `f ↦ (fun _ ↦ f 0)` is
not uniformly semi-local at any scale `R₀`. -/
private theorem exists_not_isUniformlySemiLocalOn_real :
    ∃ A : (ℝ → ℝ) → (ℝ → ℝ), ∀ R₀ : ℝ, ¬ IsUniformlySemiLocalOn A Set.univ R₀ := by
  classical
  refine ⟨fun f _ ↦ f 0, fun R₀ hA ↦ ?_⟩
  have hpos : 0 < R₀ := hA.1 0
  let g : ℝ → ℝ := fun z ↦ if z = 0 then 1 else 0
  have heq : ∀ z ∈ closedBall (R₀ + 1) R₀, (0 : ℝ → ℝ) z = g z := by
    intro z hz
    rw [mem_closedBall, _root_.Real.dist_eq] at hz
    have hz_ne : z ≠ 0 := by
      intro h0
      rw [h0, zero_sub, abs_neg, abs_of_pos (by linarith)] at hz
      linarith
    simp only [Pi.zero_apply, g, hz_ne, ↓reduceIte]
  have h01 := hA.apply_eq_of_eqOn (mem_univ 0) (mem_univ g) heq
  simp only [Pi.zero_apply, g, ↓reduceIte] at h01
  norm_num at h01

/-- Negative `[Nontrivial]` witness on `ℝ`: the global support indicator
`f ↦ (fun _ ↦ if f = 0 then 0 else 1)` is not `R`-semi-local for any radius function `R`. -/
private theorem exists_not_isSemiLocalOn_real :
    ∃ A : (ℝ → ℝ) → (ℝ → ℝ), ∀ R : ℝ → ℝ, ¬ IsSemiLocalOn A Set.univ R := by
  classical
  refine ⟨fun f _ ↦ if f = 0 then 0 else 1, fun R hA ↦ ?_⟩
  have hpos : 0 < R 0 := hA.1 0
  let z₀ : ℝ := R 0 + 1
  let g : ℝ → ℝ := fun z ↦ if z = z₀ then 1 else 0
  have hg_ne : g ≠ 0 := by
    intro h0
    have := congr_fun h0 z₀
    simp only [g, ↓reduceIte, Pi.zero_apply] at this
    norm_num at this
  have heq : ∀ z ∈ closedBall (0 : ℝ) (R 0), (0 : ℝ → ℝ) z = g z := by
    intro z hz
    rw [mem_closedBall, _root_.Real.dist_eq, sub_zero] at hz
    have hz_ne : z ≠ z₀ := by
      intro hEq
      rw [hEq, abs_of_pos (by linarith)] at hz
      linarith
    simp only [Pi.zero_apply, g, hz_ne, ↓reduceIte]
  have h01 := hA.apply_eq_of_eqOn (mem_univ 0) (mem_univ g) heq
  simp only [↓reduceIte, hg_ne] at h01
  norm_num at h01

/-- Sharpness of the two-sided bound `|f x| ≤ M` in uniform-scale Lipschitz tapering: for any
`M : ℝ` and `ζ > 0`, there exists a $1$-Lipschitz function `f : ℝ → ℝ` satisfying `f 0 ≤ M` such
that no $1$-Lipschitz function `g : ℝ → ℝ` with `support g ⊆ ball 0 (2 * ζ)` can agree with `f`
at `0` (in particular, `lipTaper 0 ζ f 0 ≠ f 0`). -/
theorem exists_lipTaper_ne_of_le_const_real (M : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ f : ℝ → ℝ, LipschitzWith 1 f ∧ f 0 ≤ M ∧
      (∀ g : ℝ → ℝ, LipschitzWith 1 g → Function.support g ⊆ ball 0 (2 * ζ) → g 0 ≠ f 0) ∧
      lipTaper 0 ζ f 0 ≠ f 0 := by
  let c : ℝ := min M 0 - 2 * ζ - 1
  let f : ℝ → ℝ := fun _ ↦ c
  have hf_lip : LipschitzWith 1 f :=
    (LipschitzWith.const c).weaken (zero_le_one' ℝ≥0)
  have hf0 : f 0 ≤ M := by
    have : min M 0 ≤ M := min_le_left M 0
    simp only [f, c]
    linarith
  have hno : ∀ g : ℝ → ℝ, LipschitzWith 1 g → Function.support g ⊆ ball 0 (2 * ζ) → g 0 ≠ f 0 := by
    intro g hg hsupp hEq
    have hnot : (2 * ζ : ℝ) ∉ ball (0 : ℝ) (2 * ζ) := by
      rw [mem_ball, _root_.Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      exact lt_irrefl _
    have hg2 : g (2 * ζ) = 0 := by
      by_contra hne
      exact hnot (hsupp (Function.mem_support.mpr hne))
    have hdist := hg.dist_le_mul (0 : ℝ) (2 * ζ)
    have h2 : |0 - 2 * ζ| = 2 * ζ := by
      rw [zero_sub, abs_neg, abs_of_pos (by linarith)]
    rw [_root_.Real.dist_eq, _root_.Real.dist_eq, hg2, sub_zero, h2, NNReal.coe_one, one_mul,
      hEq] at hdist
    have hlo : -2 * ζ ≤ f 0 := by linarith [(abs_le.mp hdist).1]
    have : min M 0 ≤ 0 := min_le_right M 0
    simp only [f, c] at hlo
    linarith
  exact ⟨f, hf_lip, hf0, hno,
    hno (lipTaper 0 ζ f) (lipschitzWith_one_lipTaper hf_lip 0 ζ)
      (support_lipTaper_subset_ball 0 ζ f)⟩

end Witnesses

end Metric

end PaperLib
