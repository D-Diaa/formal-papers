module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Cauchy–Fantappiè Bézout Gluing and Henkin Integral Operators

Under standard Lean axioms, infrastructure for the Cauchy–Fantappiè–Henkin–Range method on
`EuclideanSpace ℂ (Fin n)`:
Leray denominators (`Complex.lerayDenominator`), pointwise holomorphic Bézout maps
(`Complex.IsHolomorphicBezoutOn`) and their holomorphic perturbation stability
(`Complex.bezoutPerturbDenom`, `Complex.perturbedBezoutMap`), smooth partition-of-unity gluing of
local holomorphic Bézout maps into global holomorphic Leray supports
(`Complex.IsHolomorphicLeraySupport`, `Complex.gluedLeraySupport`), and unbundled piecewise-`C¹`
boundary predicates (`Complex.HasPiecewiseC1Boundary`) together with uniform `L¹`-to-`L∞` bounds for
the Henkin–Cauchy–Fantappiè boundary, volume, and total solution operators.

## Main declarations

* `Complex.lerayDenominator`, `Complex.normalizedLeraySection`: Cauchy–Fantappiè Leray denominator
  `Φ_w(ζ, z) = ∑ j, (w ζ z)_j (ζ_j - z_j)` and its normalized section `w(ζ, z) / Φ_w(ζ, z)`.
* `Complex.bezoutPerturbDenom`, `Complex.IsHolomorphicBezoutOn`, `Complex.perturbedBezoutMap`,
  `Complex.exists_ball_half_le_norm_bezoutPerturbDenom`,
  `Complex.isHolomorphicBezoutOn_perturbedBezoutMap`,
  `Complex.contDiffOn_perturbedBezoutMap_left`: holomorphic Bézout maps, compact-set `1/2`
  perturbation lower bound, and smooth/holomorphic perturbation stability.
* `Complex.unitBallPointwiseBezout`, `Complex.isHolomorphicBezoutOn_unitBallPointwiseBezout`,
  `Complex.bochnerMartinelliSupport`, `Complex.bochnerMartinelliMap`,
  `Complex.sum_bochnerMartinelliMap_mul_sub`,
  `Complex.isHolomorphicBezoutOn_bochnerMartinelliMap_fin1`,
  `Complex.not_isHolomorphicBezoutOn_bochnerMartinelliMap`: positive Cauchy–Szegő unit-ball
  witness, 1D Cauchy kernel sharpness, and higher-dimensional Bochner–Martinelli non-holomorphicity.
* `Complex.IsHolomorphicLeraySupport`, `Complex.gluedLeraySupport`,
  `Complex.lerayDenominator_gluedLeraySupport`,
  `Complex.lerayDenominator_gluedLeraySupport_eq_one`,
  `Complex.exists_glued_holomorphicLeraySupport_of_isHolomorphicBezoutOn`,
  `Complex.exists_glued_holomorphicLeraySupport_frontier`,
  `Complex.exists_exhaustion_glued_leray_of_isHolomorphicBezoutOn`: smooth partition-of-unity
  holomorphic Leray gluing over compact sets, boundaries, and domain exhaustions.
* `Complex.HasPiecewiseC1Boundary`, `Complex.infDist_frontier_pos_of_hasPiecewiseC1Boundary`,
  `Complex.hasPiecewiseC1Boundary_unitBall_dirac`, `Complex.not_hasPiecewiseC1Boundary_univ`:
  unbundled piecewise-`C¹` boundary predicate, interior boundary-distance positivity, and witnesses.
* `Complex.henkinBoundaryOp`, `Complex.henkinVolumeOp`, `Complex.henkinSolutionOp`,
  `Complex.norm_henkinBoundaryOp_le`, `Complex.norm_henkinVolumeOp_le`,
  `Complex.norm_henkinSolutionOp_le`, `Complex.norm_henkinSolutionOp_le_uniform`: unbundled Henkin
  boundary, volume, and total solution operators with uniform `L¹`-transgression `L∞` bounds.
-/

@[expose] public section

open Bornology Filter Finset MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace Complex

/-! ### Leray Denominators and Holomorphic Bézout Perturbation Stability -/

section BezoutPerturbation

variable {n : ℕ}

section LerayDefs

variable (w : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))

/-- The **Cauchy–Fantappiè Leray denominator** `Φ_w(ζ, z) = ∑ j, (w ζ z)_j * (ζ_j - z_j)`. -/
noncomputable def lerayDenominator (ζ z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ∑ j : Fin n, (w ζ z).ofLp j * (ζ.ofLp j - z.ofLp j)

/-- Definitional unfolding of `lerayDenominator`. -/
theorem lerayDenominator_def (ζ z : EuclideanSpace ℂ (Fin n)) :
    lerayDenominator w ζ z = ∑ j : Fin n, (w ζ z).ofLp j * (ζ.ofLp j - z.ofLp j) := rfl

/-- Coordinate-sum expansion of `lerayDenominator`. -/
@[simp, grind =] theorem lerayDenominator_apply (ζ z : EuclideanSpace ℂ (Fin n)) :
    lerayDenominator w ζ z = ∑ j : Fin n, (w ζ z).ofLp j * (ζ.ofLp j - z.ofLp j) := rfl

/-- On the diagonal `ζ = z`, `lerayDenominator w z z` vanishes. -/
@[grind =] theorem lerayDenominator_self (z : EuclideanSpace ℂ (Fin n)) :
    lerayDenominator w z z = 0 := by simp [lerayDenominator_apply]

/-- The **normalized Leray section** `w(ζ, z) / Φ_w(ζ, z)`. -/
noncomputable def normalizedLeraySection (ζ z : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) := (lerayDenominator w ζ z)⁻¹ • w ζ z

/-- Definitional unfolding of `normalizedLeraySection`. -/
theorem normalizedLeraySection_def (ζ z : EuclideanSpace ℂ (Fin n)) :
    normalizedLeraySection w ζ z = (lerayDenominator w ζ z)⁻¹ • w ζ z := rfl

/-- Unfolding of `normalizedLeraySection w ζ z` as `(lerayDenominator w ζ z)⁻¹ • w ζ z`. -/
@[simp, grind =] theorem normalizedLeraySection_apply (ζ z : EuclideanSpace ℂ (Fin n)) :
    normalizedLeraySection w ζ z = (lerayDenominator w ζ z)⁻¹ • w ζ z := rfl

/-- Coordinate `j` of `normalizedLeraySection w ζ z`. -/
theorem normalizedLeraySection_ofLp (ζ z : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    (normalizedLeraySection w ζ z).ofLp j = (w ζ z).ofLp j / lerayDenominator w ζ z := by
  simp [normalizedLeraySection_apply, div_eq_inv_mul]

/-- Wherever `lerayDenominator w ζ z ≠ 0`, `normalizedLeraySection w` has unit Leray denominator. -/
theorem lerayDenominator_normalizedLeraySection {ζ z : EuclideanSpace ℂ (Fin n)}
    (hΦ : lerayDenominator w ζ z ≠ 0) :
    lerayDenominator (normalizedLeraySection w) ζ z = 1 := by
  rw [lerayDenominator_apply]
  simp only [normalizedLeraySection_ofLp, div_mul_eq_mul_div, ← Finset.sum_div]
  exact div_self hΦ

/-- Wherever `lerayDenominator w ζ z = 1`, `normalizedLeraySection w ζ z` equals `w ζ z`. -/
theorem normalizedLeraySection_eq_of_lerayDenominator_eq_one {ζ z : EuclideanSpace ℂ (Fin n)}
    (hΦ : lerayDenominator w ζ z = 1) : normalizedLeraySection w ζ z = w ζ z := by
  rw [normalizedLeraySection_apply, hΦ, inv_one, one_smul]

end LerayDefs

section PerturbDefs

variable (g : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))

/-- The **Bézout perturbation denominator** `Ψ_g(ζ, z) = ∑ j, (g z)_j * (ζ_j - z_j)`. -/
noncomputable def bezoutPerturbDenom (ζ z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ∑ j : Fin n, (g z).ofLp j * (ζ.ofLp j - z.ofLp j)

/-- Definitional unfolding of `bezoutPerturbDenom`. -/
theorem bezoutPerturbDenom_def (ζ z : EuclideanSpace ℂ (Fin n)) :
    bezoutPerturbDenom g ζ z = ∑ j : Fin n, (g z).ofLp j * (ζ.ofLp j - z.ofLp j) := rfl

/-- Coordinate-sum expansion of `bezoutPerturbDenom`. -/
@[simp, grind =] theorem bezoutPerturbDenom_apply (ζ z : EuclideanSpace ℂ (Fin n)) :
    bezoutPerturbDenom g ζ z = ∑ j : Fin n, (g z).ofLp j * (ζ.ofLp j - z.ofLp j) := rfl

/-- On the diagonal `ζ = z`, `bezoutPerturbDenom g z z` vanishes. -/
@[grind =] theorem bezoutPerturbDenom_self (z : EuclideanSpace ℂ (Fin n)) :
    bezoutPerturbDenom g z z = 0 := by simp [bezoutPerturbDenom_apply]

/-- The **perturbed Bézout map** `g̃(η, z) = (Ψ_g(η, z))⁻¹ • g(z)`. -/
noncomputable def perturbedBezoutMap (η z : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) := (bezoutPerturbDenom g η z)⁻¹ • g z

/-- Definitional unfolding of `perturbedBezoutMap`. -/
theorem perturbedBezoutMap_def (η z : EuclideanSpace ℂ (Fin n)) :
    perturbedBezoutMap g η z = (bezoutPerturbDenom g η z)⁻¹ • g z := rfl

/-- Unfolding of `perturbedBezoutMap g η z` as `(bezoutPerturbDenom g η z)⁻¹ • g z`. -/
@[simp, grind =] theorem perturbedBezoutMap_apply (η z : EuclideanSpace ℂ (Fin n)) :
    perturbedBezoutMap g η z = (bezoutPerturbDenom g η z)⁻¹ • g z := rfl

/-- Coordinate `j` of `perturbedBezoutMap g η z`. -/
theorem perturbedBezoutMap_ofLp (η z : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    (perturbedBezoutMap g η z).ofLp j = (g z).ofLp j / bezoutPerturbDenom g η z := by
  simp [perturbedBezoutMap_apply, div_eq_inv_mul]

/-- Smoothness (`C^∞` over `ℝ`) of `η ↦ bezoutPerturbDenom g η z` for every fixed `z`. -/
theorem contDiff_bezoutPerturbDenom_left (z : EuclideanSpace ℂ (Fin n)) :
    ContDiff ℝ ∞ (fun η ↦ bezoutPerturbDenom g η z) :=
  ContDiff.sum fun j _ ↦ contDiff_const.mul
    (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℂ) j).contDiff).sub contDiff_const)

/-- Continuity of `η ↦ bezoutPerturbDenom g η z` on `ℂ^n` for every fixed `z`. -/
theorem continuous_bezoutPerturbDenom_left (z : EuclideanSpace ℂ (Fin n)) :
    Continuous (fun η ↦ bezoutPerturbDenom g η z) :=
  (contDiff_bezoutPerturbDenom_left g z).continuous

/-- Exact Bézout identity `∑ j, (perturbedBezoutMap g η z)_j * (η_j - z_j) = 1` wherever
`bezoutPerturbDenom g η z ≠ 0`. -/
theorem sum_perturbedBezoutMap_mul_sub {η z : EuclideanSpace ℂ (Fin n)}
    (hΨ : bezoutPerturbDenom g η z ≠ 0) :
    ∑ j : Fin n, (perturbedBezoutMap g η z).ofLp j * (η.ofLp j - z.ofLp j) = 1 := by
  simp only [perturbedBezoutMap_ofLp, div_mul_eq_mul_div, ← Finset.sum_div]; exact div_self hΨ

/-- Smoothness (`C^∞` over `ℝ`) of `η ↦ perturbedBezoutMap g η z` on any subset `V ⊆ ℂ^n` where
`bezoutPerturbDenom g · z` is nonvanishing. -/
theorem contDiffOn_perturbedBezoutMap_left {V : Set (EuclideanSpace ℂ (Fin n))}
    (z : EuclideanSpace ℂ (Fin n)) (hΨ : ∀ η ∈ V, bezoutPerturbDenom g η z ≠ 0) :
    ContDiffOn ℝ ∞ (fun η ↦ perturbedBezoutMap g η z) V :=
  ((contDiff_bezoutPerturbDenom_left g z).contDiffOn.inv hΨ).smul contDiffOn_const

end PerturbDefs

/-- `lerayDenominator w ζ z` coincides with `bezoutPerturbDenom (w ζ) ζ z`. -/
theorem lerayDenominator_eq_bezoutPerturbDenom
    (w : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (ζ z : EuclideanSpace ℂ (Fin n)) :
    lerayDenominator w ζ z = bezoutPerturbDenom (w ζ) ζ z := rfl

/-- A map `g : ℂ^n → ℂ^n` is a **holomorphic Bézout map** on `U` centered at `ζ` if `g` is
holomorphic on `U` and satisfies `∑ j, (g z)_j * (ζ_j - z_j) = 1` for all `z ∈ U`. -/
def IsHolomorphicBezoutOn (U : Set (EuclideanSpace ℂ (Fin n)))
    (ζ : EuclideanSpace ℂ (Fin n)) (g : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :
    Prop :=
  DifferentiableOn ℂ g U ∧ ∀ z ∈ U, ∑ j : Fin n, (g z).ofLp j * (ζ.ofLp j - z.ofLp j) = 1

/-- Definitional unfolding of `IsHolomorphicBezoutOn`. -/
theorem isHolomorphicBezoutOn_def (U : Set (EuclideanSpace ℂ (Fin n)))
    (ζ : EuclideanSpace ℂ (Fin n)) (g : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :
    IsHolomorphicBezoutOn U ζ g =
      (DifferentiableOn ℂ g U ∧ ∀ z ∈ U, ∑ j : Fin n, (g z).ofLp j * (ζ.ofLp j - z.ofLp j) = 1) :=
  rfl

/-- Characterization of `IsHolomorphicBezoutOn`. -/
@[simp, grind =] theorem isHolomorphicBezoutOn_iff {U : Set (EuclideanSpace ℂ (Fin n))}
    {ζ : EuclideanSpace ℂ (Fin n)} {g : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} :
    IsHolomorphicBezoutOn U ζ g ↔
      DifferentiableOn ℂ g U ∧ ∀ z ∈ U, ∑ j : Fin n, (g z).ofLp j * (ζ.ofLp j - z.ofLp j) = 1 :=
  Iff.rfl

section BezoutAPI

variable {U U' K : Set (EuclideanSpace ℂ (Fin n))} {ζ η : EuclideanSpace ℂ (Fin n)}
  {g : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}

/-- A holomorphic Bézout map on `U` is complex-differentiable on `U`. -/
theorem IsHolomorphicBezoutOn.differentiableOn (hg : IsHolomorphicBezoutOn U ζ g) :
    DifferentiableOn ℂ g U := hg.1

/-- Each coordinate `(g ·).ofLp j` of a holomorphic Bézout map on `U` is holomorphic on `U`. -/
theorem IsHolomorphicBezoutOn.differentiableOn_coord (hg : IsHolomorphicBezoutOn U ζ g)
    (j : Fin n) : DifferentiableOn ℂ (fun z ↦ (g z).ofLp j) U :=
  (EuclideanSpace.proj (𝕜 := ℂ) j).differentiable.comp_differentiableOn hg.1

/-- Pointwise Bézout identity `∑ j, (g z)_j * (ζ_j - z_j) = 1` on `U`. -/
theorem IsHolomorphicBezoutOn.sum_mul_sub_eq_one (hg : IsHolomorphicBezoutOn U ζ g)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ U) :
    ∑ j : Fin n, (g z).ofLp j * (ζ.ofLp j - z.ofLp j) = 1 := hg.2 z hz

/-- Monotonicity of `IsHolomorphicBezoutOn` under domain restriction `U' ⊆ U`. -/
theorem IsHolomorphicBezoutOn.mono (hg : IsHolomorphicBezoutOn U ζ g) (hsub : U' ⊆ U) :
    IsHolomorphicBezoutOn U' ζ g := ⟨hg.1.mono hsub, fun z hz ↦ hg.2 z (hsub hz)⟩

/-- If `g` satisfies `IsHolomorphicBezoutOn U ζ g`, then the center `ζ` cannot lie in `U`. -/
theorem IsHolomorphicBezoutOn.notMem (hg : IsHolomorphicBezoutOn U ζ g) : ζ ∉ U := fun hζ ↦ by
  have h1 := hg.sum_mul_sub_eq_one hζ; simp at h1

/-- Holomorphicity of `z ↦ bezoutPerturbDenom g η z` on `U` when `IsHolomorphicBezoutOn U ζ g`. -/
theorem differentiableOn_bezoutPerturbDenom_right (hg : IsHolomorphicBezoutOn U ζ g) :
    DifferentiableOn ℂ (fun z ↦ bezoutPerturbDenom g η z) U :=
  DifferentiableOn.fun_sum fun j _ ↦ (hg.differentiableOn_coord j).mul
    ((differentiableOn_const (η.ofLp j)).sub (EuclideanSpace.proj (𝕜 := ℂ) j).differentiableOn)

/-- Exact evaluation `bezoutPerturbDenom g ζ z = 1` for `z ∈ U`. -/
theorem bezoutPerturbDenom_self_of_isHolomorphicBezoutOn (hg : IsHolomorphicBezoutOn U ζ g)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ U) : bezoutPerturbDenom g ζ z = 1 :=
  hg.sum_mul_sub_eq_one hz

/-- Affine perturbation identity `Ψ_g(η, z) - 1 = ∑ j, (g z)_j * (η_j - ζ_j)` for `z ∈ U`. -/
theorem bezoutPerturbDenom_sub_one_of_isHolomorphicBezoutOn (hg : IsHolomorphicBezoutOn U ζ g)
    (η : EuclideanSpace ℂ (Fin n)) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ U) :
    bezoutPerturbDenom g η z - 1 = ∑ j : Fin n, (g z).ofLp j * (η.ofLp j - ζ.ofLp j) := by
  rw [← bezoutPerturbDenom_self_of_isHolomorphicBezoutOn hg hz, bezoutPerturbDenom_apply,
    bezoutPerturbDenom_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Uniform Compact-Set Perturbation Lower Bound**: if `IsHolomorphicBezoutOn U ζ g`, then for
every compact subset `K ⊆ U` there exists `r > 0` such that `1 / 2 ≤ ‖bezoutPerturbDenom g η z‖`
for all `η ∈ ball ζ r` and all `z ∈ K`. -/
theorem exists_ball_half_le_norm_bezoutPerturbDenom (hK : IsCompact K) (hKU : K ⊆ U)
    (hg : IsHolomorphicBezoutOn U ζ g) :
    ∃ r : ℝ, 0 < r ∧ ∀ η ∈ ball ζ r, ∀ z ∈ K, (1 / 2 : ℝ) ≤ ‖bezoutPerturbDenom g η z‖ := by
  have hcont_sum : ContinuousOn (fun z ↦ ∑ j : Fin n, ‖(g z).ofLp j‖) K :=
    continuousOn_finsetSum Finset.univ fun j _ ↦
      ((hg.differentiableOn_coord j).continuousOn.mono hKU).norm
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hcont_sum
  let M : ℝ := max M₀ 0 + 1
  have hM_pos : 0 < M := by positivity
  let r : ℝ := 1 / (2 * M)
  refine ⟨r, by positivity, fun η hη z hz ↦ ?_⟩
  have hη_lt : ‖η - ζ‖ < r := by simpa [mem_ball, dist_eq_norm] using hη
  have hsum_le : (∑ j : Fin n, ‖(g z).ofLp j‖) ≤ M := by
    have h1 := hM₀ z hz
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at h1
    exact h1.trans (by dsimp [M]; linarith [le_max_left M₀ 0])
  have hdiff_le : ‖bezoutPerturbDenom g η z - 1‖ ≤ 1 / 2 := by
    rw [bezoutPerturbDenom_sub_one_of_isHolomorphicBezoutOn hg η (hKU hz)]
    calc ‖∑ j : Fin n, (g z).ofLp j * (η.ofLp j - ζ.ofLp j)‖ ≤
        ∑ j : Fin n, ‖(g z).ofLp j‖ * ‖(η - ζ).ofLp j‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by rw [norm_mul, PiLp.sub_apply])
      _ ≤ ∑ j : Fin n, ‖(g z).ofLp j‖ * ‖η - ζ‖ := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (η - ζ) j) (norm_nonneg _)
      _ = (∑ j : Fin n, ‖(g z).ofLp j‖) * ‖η - ζ‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ M * r := mul_le_mul hsum_le hη_lt.le (norm_nonneg _) hM_pos.le
      _ = 1 / 2 := by dsimp [r]; field_simp [hM_pos.ne']
  have htri : (1 : ℝ) ≤ ‖bezoutPerturbDenom g η z‖ + ‖1 - bezoutPerturbDenom g η z‖ := by
    simpa using norm_add_le (bezoutPerturbDenom g η z) (1 - bezoutPerturbDenom g η z)
  rw [norm_sub_rev] at hdiff_le
  linarith

/-- Pointwise specialization of `exists_ball_half_le_norm_bezoutPerturbDenom` at `z ∈ U`. -/
theorem exists_ball_half_le_norm_bezoutPerturbDenom_at {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ U)
    (hg : IsHolomorphicBezoutOn U ζ g) :
    ∃ r : ℝ, 0 < r ∧ ∀ η ∈ ball ζ r, (1 / 2 : ℝ) ≤ ‖bezoutPerturbDenom g η z‖ := by
  obtain ⟨r, hr, h⟩ := exists_ball_half_le_norm_bezoutPerturbDenom isCompact_singleton
    (singleton_subset_iff.mpr hz) hg
  exact ⟨r, hr, fun η hη ↦ h η hη z (mem_singleton z)⟩

/-- **Perturbed Holomorphic Bézout Theorem**: if `IsHolomorphicBezoutOn U ζ g`, `U' ⊆ U`, and
`bezoutPerturbDenom g η z ≠ 0` on `U'`, then `perturbedBezoutMap g η` satisfies
`IsHolomorphicBezoutOn U' η`. -/
theorem isHolomorphicBezoutOn_perturbedBezoutMap (hsub : U' ⊆ U)
    (hg : IsHolomorphicBezoutOn U ζ g) (hΨ : ∀ z ∈ U', bezoutPerturbDenom g η z ≠ 0) :
    IsHolomorphicBezoutOn U' η (perturbedBezoutMap g η) :=
  ⟨(((differentiableOn_bezoutPerturbDenom_right hg).mono hsub).inv hΨ).smul
    (hg.differentiableOn.mono hsub), fun z hz ↦ sum_perturbedBezoutMap_mul_sub g (hΨ z hz)⟩

end BezoutAPI

end BezoutPerturbation

/-! ### Unit-Ball Cauchy–Szegő Positive Witness and Bochner–Martinelli Obstruction -/

section UnitBallAndBochnerMartinelli

variable {n : ℕ}

/-- The **pointwise Cauchy–Szegő Bézout map** `ζ, z ↦ (1 - ⟪ζ, z⟫_ℂ)⁻¹ • conj ζ` on `ℂ^n`. -/
noncomputable def unitBallPointwiseBezout (ζ z : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) :=
  (1 - ⟪ζ, z⟫_ℂ)⁻¹ • WithLp.toLp 2 fun j ↦ starRingEnd ℂ (ζ.ofLp j)

/-- Definitional unfolding of `unitBallPointwiseBezout`. -/
theorem unitBallPointwiseBezout_def (ζ z : EuclideanSpace ℂ (Fin n)) :
    unitBallPointwiseBezout ζ z =
      (1 - ⟪ζ, z⟫_ℂ)⁻¹ • WithLp.toLp 2 fun j ↦ starRingEnd ℂ (ζ.ofLp j) := rfl

/-- Formula for `unitBallPointwiseBezout ζ z`. -/
@[simp, grind =] theorem unitBallPointwiseBezout_apply (ζ z : EuclideanSpace ℂ (Fin n)) :
    unitBallPointwiseBezout ζ z =
      (1 - ⟪ζ, z⟫_ℂ)⁻¹ • WithLp.toLp 2 fun j ↦ starRingEnd ℂ (ζ.ofLp j) := rfl

/-- Coordinate `j` of `unitBallPointwiseBezout ζ z`. -/
theorem unitBallPointwiseBezout_ofLp (ζ z : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    (unitBallPointwiseBezout ζ z).ofLp j = starRingEnd ℂ (ζ.ofLp j) / (1 - ⟪ζ, z⟫_ℂ) := by
  simp [unitBallPointwiseBezout_apply, div_eq_inv_mul]

/-- **Positive witness**: for every `n` and every boundary point `ζ ∈ sphere 0 1` in `ℂ^{n+1}`,
`unitBallPointwiseBezout ζ` satisfies `IsHolomorphicBezoutOn (ball 0 1) ζ`. -/
theorem isHolomorphicBezoutOn_unitBallPointwiseBezout
    {ζ : EuclideanSpace ℂ (Fin (n + 1))}
    (hζ : ζ ∈ sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    IsHolomorphicBezoutOn (ball (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) ζ
      (unitBallPointwiseBezout ζ) := by
  have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hden_ne : ∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin (n + 1))) 1, (1 : ℂ) - ⟪ζ, z⟫_ℂ ≠ 0 := by
    intro z hz heq
    have hcs : ‖(⟪ζ, z⟫_ℂ : ℂ)‖ < 1 :=
      (norm_inner_le_norm ζ z).trans_lt (by rw [hζ_norm, one_mul]; exact mem_ball_zero_iff.mp hz)
    rw [← sub_eq_zero.mp heq, norm_one] at hcs
    exact lt_irrefl 1 hcs
  have hden_holo : DifferentiableOn ℂ
      (fun z : EuclideanSpace ℂ (Fin (n + 1)) ↦ (1 : ℂ) - ⟪ζ, z⟫_ℂ) (ball 0 1) :=
    (differentiableOn_const (1 : ℂ)).sub (innerSL ℂ ζ).differentiableOn
  refine ⟨(hden_holo.inv hden_ne).smul (differentiableOn_const _), fun z hz ↦ ?_⟩
  simp only [unitBallPointwiseBezout_ofLp, div_mul_eq_mul_div, ← Finset.sum_div]
  have hnum : ∑ j : Fin (n + 1), starRingEnd ℂ (ζ.ofLp j) * (ζ.ofLp j - z.ofLp j) =
      1 - ⟪ζ, z⟫_ℂ := by
    have hζ_sq : (∑ j : Fin (n + 1), (‖ζ.ofLp j‖ : ℂ) ^ 2) = 1 := by
      norm_cast; rw [← EuclideanSpace.norm_sq_eq, hζ_norm, one_pow]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ← hζ_sq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_sub]; congr 1
    · rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp
    · simp [mul_comm]
  rw [hnum, div_self (hden_ne z hz)]

/-- The **unnormalized Bochner–Martinelli support map** `ζ, z ↦ conj (ζ - z)` on `ℂ^n`. -/
noncomputable def bochnerMartinelliSupport (ζ z : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun j ↦ starRingEnd ℂ (ζ.ofLp j - z.ofLp j)

/-- Definitional unfolding of `bochnerMartinelliSupport`. -/
theorem bochnerMartinelliSupport_def (ζ z : EuclideanSpace ℂ (Fin n)) :
    bochnerMartinelliSupport ζ z = WithLp.toLp 2 fun j ↦ starRingEnd ℂ (ζ.ofLp j - z.ofLp j) :=
  rfl

/-- Coordinate `j` of `bochnerMartinelliSupport ζ z`. -/
@[simp, grind =] theorem bochnerMartinelliSupport_ofLp (ζ z : EuclideanSpace ℂ (Fin n))
    (j : Fin n) : (bochnerMartinelliSupport ζ z).ofLp j = starRingEnd ℂ (ζ.ofLp j - z.ofLp j) :=
  rfl

/-- The Leray denominator of `bochnerMartinelliSupport` equals `‖ζ - z‖ ^ 2`. -/
@[grind =] theorem lerayDenominator_bochnerMartinelliSupport
    (ζ z : EuclideanSpace ℂ (Fin n)) :
    lerayDenominator bochnerMartinelliSupport ζ z = ((‖ζ - z‖ ^ 2 : ℝ) : ℂ) := by
  rw [lerayDenominator_apply, EuclideanSpace.norm_sq_eq]; push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [bochnerMartinelliSupport_ofLp, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    PiLp.sub_apply]
  push_cast; rfl

/-- The Bochner–Martinelli Leray denominator is nonzero if and only if `ζ ≠ z`. -/
theorem lerayDenominator_bochnerMartinelliSupport_ne_zero {ζ z : EuclideanSpace ℂ (Fin n)} :
    lerayDenominator bochnerMartinelliSupport ζ z ≠ 0 ↔ ζ ≠ z := by
  rw [lerayDenominator_bochnerMartinelliSupport]; simp [sub_ne_zero]

/-- The **normalized Bochner–Martinelli map** `ζ, z ↦ ‖ζ - z‖⁻² • conj (ζ - z)` on `ℂ^n`. -/
noncomputable def bochnerMartinelliMap (ζ z : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) := normalizedLeraySection bochnerMartinelliSupport ζ z

/-- Definitional unfolding of `bochnerMartinelliMap`. -/
theorem bochnerMartinelliMap_def (ζ z : EuclideanSpace ℂ (Fin n)) :
    bochnerMartinelliMap ζ z = normalizedLeraySection bochnerMartinelliSupport ζ z := rfl

/-- Unfolding of `bochnerMartinelliMap ζ z` via `normalizedLeraySection`. -/
@[simp, grind =] theorem bochnerMartinelliMap_apply (ζ z : EuclideanSpace ℂ (Fin n)) :
    bochnerMartinelliMap ζ z = normalizedLeraySection bochnerMartinelliSupport ζ z := rfl

/-- Coordinate `j` of `bochnerMartinelliMap ζ z`. -/
theorem bochnerMartinelliMap_ofLp (ζ z : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    (bochnerMartinelliMap ζ z).ofLp j =
      starRingEnd ℂ (ζ.ofLp j - z.ofLp j) / ((‖ζ - z‖ ^ 2 : ℝ) : ℂ) := by
  rw [bochnerMartinelliMap_apply, normalizedLeraySection_ofLp, bochnerMartinelliSupport_ofLp,
    lerayDenominator_bochnerMartinelliSupport]

/-- Away from the diagonal (`ζ ≠ z`), the Bochner–Martinelli map satisfies the pointwise algebraic
Bézout identity `∑ j, (bochnerMartinelliMap ζ z)_j * (ζ_j - z_j) = 1`. -/
theorem sum_bochnerMartinelliMap_mul_sub {ζ z : EuclideanSpace ℂ (Fin n)} (hne : ζ ≠ z) :
    ∑ j : Fin n, (bochnerMartinelliMap ζ z).ofLp j * (ζ.ofLp j - z.ofLp j) = 1 :=
  lerayDenominator_normalizedLeraySection bochnerMartinelliSupport
    (lerayDenominator_bochnerMartinelliSupport_ne_zero.mpr hne)

/-- **Dimension-one sharpness**: on `ℂ^1`, the Bochner–Martinelli map reduces to the holomorphic
Cauchy kernel `(ζ_0 - z_0)⁻¹`, hence satisfies `IsHolomorphicBezoutOn (ball 0 1) ζ` for every
`ζ ∈ sphere 0 1`. -/
theorem isHolomorphicBezoutOn_bochnerMartinelliMap_fin1
    {ζ : EuclideanSpace ℂ (Fin 1)} (hζ : ζ ∈ sphere (0 : EuclideanSpace ℂ (Fin 1)) 1) :
    IsHolomorphicBezoutOn (ball (0 : EuclideanSpace ℂ (Fin 1)) 1) ζ (bochnerMartinelliMap ζ) := by
  have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hne : ∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin 1)) 1, ζ.ofLp 0 - z.ofLp 0 ≠ 0 :=
    fun z hz h0 ↦ by
      have heq : ζ = z := by ext j; fin_cases j; exact sub_eq_zero.mp h0
      have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      rw [← heq, hζ_norm] at hz_lt; exact lt_irrefl 1 hz_lt
  refine ⟨?_, fun z hz ↦ sum_bochnerMartinelliMap_mul_sub fun heq ↦ hne z hz (by simp [heq])⟩
  have hEqOn : EqOn (bochnerMartinelliMap ζ)
      (fun z ↦ (ζ.ofLp 0 - z.ofLp 0)⁻¹ • EuclideanSpace.single 0 (1 : ℂ)) (ball 0 1) := by
    intro z hz; ext j; fin_cases j
    change (bochnerMartinelliMap ζ z).ofLp 0 =
      ((ζ.ofLp 0 - z.ofLp 0)⁻¹ •
        (EuclideanSpace.single 0 (1 : ℂ) : EuclideanSpace ℂ (Fin 1))).ofLp 0
    rw [bochnerMartinelliMap_ofLp, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, PiLp.sub_apply]
    simp only [PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one]
    have hconj : ((‖ζ.ofLp 0 - z.ofLp 0‖ ^ 2 : ℝ) : ℂ) =
        (ζ.ofLp 0 - z.ofLp 0) * starRingEnd ℂ (ζ.ofLp 0 - z.ofLp 0) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hconj, div_mul_cancel_right₀ ((map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr (hne z hz))]
  have hsub_holo : DifferentiableOn ℂ (fun z : EuclideanSpace ℂ (Fin 1) ↦ ζ.ofLp 0 - z.ofLp 0)
      (ball 0 1) :=
    (differentiableOn_const (ζ.ofLp 0)).sub
      (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).differentiableOn
  exact ((hsub_holo.inv hne).smul (differentiableOn_const _)).congr hEqOn

/-- Complex conjugation `z ↦ conj z` is not `ℂ`-differentiable at `0`. -/
theorem not_differentiableAt_complex_conj_zero :
    ¬ DifferentiableAt ℂ (starRingEnd ℂ : ℂ → ℂ) 0 := fun hconj ↦ by
  have heq : (fderiv ℂ (starRingEnd ℂ : ℂ → ℂ) 0).restrictScalars ℝ =
      Complex.conjCLE.toContinuousLinearMap :=
    (hconj.hasFDerivAt.restrictScalars ℝ).unique Complex.conjCLE.hasFDerivAt
  have hval1 : fderiv ℂ (starRingEnd ℂ : ℂ → ℂ) 0 1 = 1 := by
    simpa using congrArg (fun L ↦ L 1) heq
  have hvalI : fderiv ℂ (starRingEnd ℂ : ℂ → ℂ) 0 Complex.I = -Complex.I := by
    simpa using congrArg (fun L ↦ L Complex.I) heq
  have hlin : fderiv ℂ (starRingEnd ℂ : ℂ → ℂ) 0 Complex.I = Complex.I := by
    calc fderiv ℂ (starRingEnd ℂ : ℂ → ℂ) 0 Complex.I =
        fderiv ℂ (starRingEnd ℂ : ℂ → ℂ) 0 (Complex.I • 1) := by simp
      _ = Complex.I • fderiv ℂ (starRingEnd ℂ : ℂ → ℂ) 0 1 := map_smul _ _ _
      _ = Complex.I := by rw [hval1, smul_eq_mul, mul_one]
  have him := congrArg Complex.im (hvalI.symm.trans hlin)
  norm_num at him

/-- **Negative witness in dimension `m + 2 ≥ 2`**: at `ζ = e_0 ∈ sphere 0 1` in `ℂ^{m+2}`, the
normalized Bochner–Martinelli map fails `IsHolomorphicBezoutOn (ball 0 1)` because its tangential
coordinate is not complex-differentiable in `z`. -/
theorem not_isHolomorphicBezoutOn_bochnerMartinelliMap (m : ℕ) :
    ¬ IsHolomorphicBezoutOn (ball (0 : EuclideanSpace ℂ (Fin (m + 2))) 1)
        (EuclideanSpace.single 0 1)
        (bochnerMartinelliMap (EuclideanSpace.single 0 1)) := fun hh ↦ by
  let p : EuclideanSpace ℂ (Fin (m + 2)) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin (m + 2)) := EuclideanSpace.single 1 1
  let ι : ℂ →L[ℂ] EuclideanSpace ℂ (Fin (m + 2)) := (ContinuousLinearMap.id ℂ ℂ).smulRight e₁
  have hd1 : DifferentiableAt ℂ (fun z ↦ (bochnerMartinelliMap p z).ofLp 1) (ι 0) := by
    rw [map_zero ι]
    exact (hh.differentiableOn_coord 1).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  have hcomp : DifferentiableAt ℂ ((fun z ↦ (bochnerMartinelliMap p z).ofLp 1) ∘ ι) 0 :=
    hd1.comp 0 ι.differentiableAt
  have hfn : ((fun z ↦ (bochnerMartinelliMap p z).ofLp 1) ∘ ι) =
      fun ζ : ℂ ↦ -starRingEnd ℂ ζ / (1 + ((‖ζ‖ ^ 2 : ℝ) : ℂ)) := funext fun ζ ↦ by
    dsimp only [Function.comp_apply]; rw [bochnerMartinelliMap_ofLp]
    have hnsq : ‖p - ι ζ‖ ^ 2 = 1 + ‖ζ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_succ]
      have htail : ∑ i : Fin m, ‖(p - ι ζ).ofLp i.succ.succ‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have hne0 : i.succ.succ ≠ 0 := Fin.succ_ne_zero _
          have hne1 : i.succ.succ ≠ 1 := fun h ↦ Fin.succ_ne_zero i (Fin.succ_injective _ h)
          simp [p, ι, e₁, hne0, hne1]
      rw [htail, add_zero]; simp [p, ι, e₁]
    have hp1 : p.ofLp 1 - (ι ζ).ofLp 1 = -ζ := by simp [p, ι, e₁]
    rw [hp1, map_neg, hnsq, Complex.ofReal_add, Complex.ofReal_one]
  rw [hfn] at hcomp
  have hd_den_C : HasFDerivAt (fun ζ : ℂ ↦ (1 : ℂ) + ((‖ζ‖ ^ 2 : ℝ) : ℂ)) (0 : ℂ →L[ℂ] ℂ) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, norm_zero, zero_pow two_ne_zero, Complex.ofReal_zero, add_zero,
      add_sub_cancel_left, zero_apply, sub_zero]
    exact Asymptotics.isLittleO_iff.mpr fun c hc ↦ by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hc] with h hh
      rw [mem_ball_zero_iff] at hh
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  have hprod : DifferentiableAt ℂ (fun ζ : ℂ ↦
      (-starRingEnd ℂ ζ / (1 + ((‖ζ‖ ^ 2 : ℝ) : ℂ))) * (1 + ((‖ζ‖ ^ 2 : ℝ) : ℂ))) 0 :=
    hcomp.mul hd_den_C.differentiableAt
  have hsimp : (fun ζ : ℂ ↦ (-starRingEnd ℂ ζ / (1 + ((‖ζ‖ ^ 2 : ℝ) : ℂ))) *
      (1 + ((‖ζ‖ ^ 2 : ℝ) : ℂ))) = fun ζ : ℂ ↦ -starRingEnd ℂ ζ := funext fun ζ ↦
    div_mul_cancel₀ _ fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
      linarith [sq_nonneg ‖ζ‖]
  rw [hsimp] at hprod
  exact not_differentiableAt_complex_conj_zero (by simpa using hprod.neg)

end UnitBallAndBochnerMartinelli

/-! ### Smooth Partition-of-Unity Holomorphic Leray Gluing -/

section PartitionOfUnityLerayGluing

variable {n : ℕ}

/-- A map `w : ℂ^n → ℂ^n → ℂ^n` is a **holomorphic Leray support** on `(U, K)` if for every
`z ∈ U` the nonvanishing locus `{ζ | lerayDenominator w ζ z ≠ 0}` is open and `ζ ↦ w ζ z` is `C¹`
on it, the Leray denominator does not vanish on `(K × U) \ diag`, and `z ↦ w ζ z` is holomorphic on
`U` for every `ζ ∈ K`. -/
def IsHolomorphicLeraySupport (U K : Set (EuclideanSpace ℂ (Fin n)))
    (w : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) : Prop :=
  (∀ z ∈ U, IsOpen {ζ | lerayDenominator w ζ z ≠ 0}) ∧
  (∀ z ∈ U, ContDiffOn ℝ 1 (fun ζ ↦ w ζ z) {ζ | lerayDenominator w ζ z ≠ 0}) ∧
  (∀ z ∈ U, ∀ ζ ∈ K, ζ ≠ z → lerayDenominator w ζ z ≠ 0) ∧
  (∀ ζ ∈ K, DifferentiableOn ℂ (w ζ) U)

/-- Definitional unfolding of `IsHolomorphicLeraySupport`. -/
theorem isHolomorphicLeraySupport_def (U K : Set (EuclideanSpace ℂ (Fin n)))
    (w : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :
    IsHolomorphicLeraySupport U K w =
      ((∀ z ∈ U, IsOpen {ζ | lerayDenominator w ζ z ≠ 0}) ∧
        (∀ z ∈ U, ContDiffOn ℝ 1 (fun ζ ↦ w ζ z) {ζ | lerayDenominator w ζ z ≠ 0}) ∧
        (∀ z ∈ U, ∀ ζ ∈ K, ζ ≠ z → lerayDenominator w ζ z ≠ 0) ∧
        (∀ ζ ∈ K, DifferentiableOn ℂ (w ζ) U)) := rfl

/-- Characterization of `IsHolomorphicLeraySupport`. -/
@[simp, grind =] theorem isHolomorphicLeraySupport_iff {U K : Set (EuclideanSpace ℂ (Fin n))}
    {w : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} :
    IsHolomorphicLeraySupport U K w ↔
      (∀ z ∈ U, IsOpen {ζ | lerayDenominator w ζ z ≠ 0}) ∧
      (∀ z ∈ U, ContDiffOn ℝ 1 (fun ζ ↦ w ζ z) {ζ | lerayDenominator w ζ z ≠ 0}) ∧
      (∀ z ∈ U, ∀ ζ ∈ K, ζ ≠ z → lerayDenominator w ζ z ≠ 0) ∧
      (∀ ζ ∈ K, DifferentiableOn ℂ (w ζ) U) := Iff.rfl

section LerayAPI

variable {U U' K K' : Set (EuclideanSpace ℂ (Fin n))}
  {w : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}

/-- For `z ∈ U`, the nonvanishing locus of `lerayDenominator w · z` is open. -/
theorem IsHolomorphicLeraySupport.isOpen_nonvanishing (hw : IsHolomorphicLeraySupport U K w)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ U) : IsOpen {ζ | lerayDenominator w ζ z ≠ 0} :=
  hw.1 z hz

/-- For `z ∈ U`, `ζ ↦ w ζ z` is `C¹` over `ℝ` where `lerayDenominator` is nonzero. -/
theorem IsHolomorphicLeraySupport.contDiffOn_left (hw : IsHolomorphicLeraySupport U K w)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ U) :
    ContDiffOn ℝ 1 (fun ζ ↦ w ζ z) {ζ | lerayDenominator w ζ z ≠ 0} := hw.2.1 z hz

/-- For `z ∈ U` and `ζ ∈ K` with `ζ ≠ z`, `lerayDenominator w ζ z ≠ 0`. -/
theorem IsHolomorphicLeraySupport.lerayDenominator_ne_zero (hw : IsHolomorphicLeraySupport U K w)
    {z ζ : EuclideanSpace ℂ (Fin n)} (hz : z ∈ U) (hζ : ζ ∈ K) (hne : ζ ≠ z) :
    lerayDenominator w ζ z ≠ 0 := hw.2.2.1 z hz ζ hζ hne

/-- For `ζ ∈ K`, `z ↦ w ζ z` is holomorphic on `U`. -/
theorem IsHolomorphicLeraySupport.differentiableOn_right (hw : IsHolomorphicLeraySupport U K w)
    {ζ : EuclideanSpace ℂ (Fin n)} (hζ : ζ ∈ K) : DifferentiableOn ℂ (w ζ) U := hw.2.2.2 ζ hζ

/-- Monotonicity of `IsHolomorphicLeraySupport` under shrinking `U` and `K`. -/
theorem IsHolomorphicLeraySupport.mono (hw : IsHolomorphicLeraySupport U K w)
    (hU : U' ⊆ U) (hK : K' ⊆ K) : IsHolomorphicLeraySupport U' K' w :=
  ⟨fun z hz ↦ hw.1 z (hU hz), fun z hz ↦ hw.2.1 z (hU hz),
    fun z hz ζ hζ hne ↦ hw.2.2.1 z (hU hz) ζ (hK hζ) hne,
    fun ζ hζ ↦ (hw.2.2.2 ζ (hK hζ)).mono hU⟩

end LerayAPI

/-- **Positive witness for `IsHolomorphicLeraySupport`**: on the unit ball `B(0, 1) ⊆ ℂ^{n+1}`,
`unitBallPointwiseBezout` is a holomorphic Leray support on `(ball 0 1, sphere 0 1)`. -/
theorem isHolomorphicLeraySupport_unitBallPointwiseBezout (n : ℕ) :
    IsHolomorphicLeraySupport
      (ball (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
      (sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
      unitBallPointwiseBezout := by
  have hden_ne_of_leray : ∀ (z ζ : EuclideanSpace ℂ (Fin (n + 1))),
      lerayDenominator unitBallPointwiseBezout ζ z ≠ 0 → (1 : ℂ) - ⟪ζ, z⟫_ℂ ≠ 0 :=
    fun _ _ hler h0 ↦ hler (by simp [lerayDenominator_apply, h0])
  have hden_smooth : ∀ z : EuclideanSpace ℂ (Fin (n + 1)),
      ContDiff ℝ ∞ (fun ζ : EuclideanSpace ℂ (Fin (n + 1)) ↦ (1 : ℂ) - ⟪ζ, z⟫_ℂ) := fun z ↦ by
    have hinner : ContDiff ℝ ∞ (fun ζ : EuclideanSpace ℂ (Fin (n + 1)) ↦ ⟪ζ, z⟫_ℂ) := by
      have h : (fun ζ : EuclideanSpace ℂ (Fin (n + 1)) ↦ ⟪ζ, z⟫_ℂ) =
          fun ζ ↦ ∑ j : Fin (n + 1), starRingEnd ℂ (ζ.ofLp j) * z.ofLp j := funext fun ζ ↦ by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
      rw [h]
      exact ContDiff.sum fun j _ ↦
        (Complex.conjCLE.contDiff.comp
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) ↦ ℂ) j).contDiff).mul contDiff_const
    exact contDiff_const.sub hinner
  have hconj_smooth : ContDiff ℝ ∞
      (fun ζ : EuclideanSpace ℂ (Fin (n + 1)) ↦
        WithLp.toLp 2 fun j : Fin (n + 1) ↦ starRingEnd ℂ (ζ.ofLp j)) := by
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) ↦ ℂ)
    exact e.symm.contDiff.comp (contDiff_pi.mpr fun j ↦
      Complex.conjCLE.contDiff.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) ↦ ℂ) j).contDiff)
  refine ⟨fun z _ ↦ ?_, fun z _ ↦ ?_, fun z hz ζ hζ _ ↦ ?_, fun ζ hζ ↦
      (isHolomorphicBezoutOn_unitBallPointwiseBezout hζ).differentiableOn⟩
  · have hopen_inv : IsOpen {ζ : EuclideanSpace ℂ (Fin (n + 1)) | (1 : ℂ) - ⟪ζ, z⟫_ℂ ≠ 0} :=
      isOpen_ne_fun (hden_smooth z).continuous continuous_const
    have hopen_num : IsOpen {ζ : EuclideanSpace ℂ (Fin (n + 1)) |
        ∑ j : Fin (n + 1), starRingEnd ℂ (ζ.ofLp j) * (ζ.ofLp j - z.ofLp j) ≠ 0} :=
      isOpen_ne_fun (continuous_finsetSum Finset.univ fun j _ ↦
        ((Complex.conjCLE.continuous.comp
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) ↦ ℂ) j).continuous)).mul
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) ↦ ℂ) j).continuous.sub continuous_const))
        continuous_const
    have hset : {ζ : EuclideanSpace ℂ (Fin (n + 1)) |
        lerayDenominator unitBallPointwiseBezout ζ z ≠ 0} =
        {ζ | (1 : ℂ) - ⟪ζ, z⟫_ℂ ≠ 0} ∩
        {ζ | ∑ j : Fin (n + 1), starRingEnd ℂ (ζ.ofLp j) * (ζ.ofLp j - z.ofLp j) ≠ 0} := by
      ext ζ
      simp only [mem_ofPred_eq, mem_inter_iff, lerayDenominator_apply,
        unitBallPointwiseBezout_ofLp, div_mul_eq_mul_div, ← Finset.sum_div, div_ne_zero_iff]
      tauto
    rw [hset]; exact hopen_inv.inter hopen_num
  · exact (((hden_smooth z).contDiffOn.inv (fun ζ hζ ↦ hden_ne_of_leray z ζ hζ)).smul
      hconj_smooth.contDiffOn).of_le (by simp)
  · rw [lerayDenominator_apply,
      (isHolomorphicBezoutOn_unitBallPointwiseBezout hζ).sum_mul_sub_eq_one hz]
    exact one_ne_zero

/-- **Negative witness for `IsHolomorphicLeraySupport`**: in dimension `m + 2 ≥ 2`, the
Bochner–Martinelli map fails `IsHolomorphicLeraySupport (ball 0 1) (sphere 0 1)`. -/
theorem not_isHolomorphicLeraySupport_bochnerMartinelliMap (m : ℕ) :
    ¬ IsHolomorphicLeraySupport
      (ball (0 : EuclideanSpace ℂ (Fin (m + 2))) 1)
      (sphere (0 : EuclideanSpace ℂ (Fin (m + 2))) 1)
      bochnerMartinelliMap := fun h ↦ by
  have he0 : (EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin (m + 2))) ∈ sphere 0 1 := by simp
  refine not_isHolomorphicBezoutOn_bochnerMartinelliMap m ⟨h.differentiableOn_right he0, ?_⟩
  intro z hz
  refine sum_bochnerMartinelliMap_mul_sub fun heq ↦ ?_
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hp_norm : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin (m + 2)))‖ = 1 := by simp
  rw [← heq, hp_norm] at hz_lt; exact lt_irrefl 1 hz_lt

section GluingDefs

variable {α : Type*} (F : Finset α) (χ : α → EuclideanSpace ℂ (Fin n) → ℝ)
  (w : α → EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))

/-- **Partition-of-unity glued Leray support map** `ζ, z ↦ ∑ a ∈ F, (χ a ζ : ℂ) • w a ζ z`. -/
noncomputable def gluedLeraySupport (ζ z : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) := ∑ a ∈ F, (χ a ζ : ℂ) • w a ζ z

/-- Definitional unfolding of `gluedLeraySupport`. -/
theorem gluedLeraySupport_def (ζ z : EuclideanSpace ℂ (Fin n)) :
    gluedLeraySupport F χ w ζ z = ∑ a ∈ F, (χ a ζ : ℂ) • w a ζ z := rfl

/-- Sum formula for `gluedLeraySupport F χ w ζ z`. -/
@[simp, grind =] theorem gluedLeraySupport_apply (ζ z : EuclideanSpace ℂ (Fin n)) :
    gluedLeraySupport F χ w ζ z = ∑ a ∈ F, (χ a ζ : ℂ) • w a ζ z := rfl

/-- Coordinate `j` of `gluedLeraySupport F χ w ζ z`. -/
theorem gluedLeraySupport_ofLp (ζ z : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    (gluedLeraySupport F χ w ζ z).ofLp j = ∑ a ∈ F, (χ a ζ : ℂ) * (w a ζ z).ofLp j := by
  simp [gluedLeraySupport_apply]

/-- **Exact Linear/Convex Preservation of the Leray Denominator**: the Leray denominator of
`gluedLeraySupport F χ w` equals the `χ`-weighted sum of the local Leray denominators. -/
theorem lerayDenominator_gluedLeraySupport (ζ z : EuclideanSpace ℂ (Fin n)) :
    lerayDenominator (gluedLeraySupport F χ w) ζ z =
      ∑ a ∈ F, (χ a ζ : ℂ) * lerayDenominator (w a) ζ z := by
  rw [lerayDenominator_apply]; simp only [gluedLeraySupport_ofLp, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [lerayDenominator_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _

/-- **Algebraic Bézout Gluing Identity**: whenever `∑ a ∈ F, χ a ζ = 1` and every active local map
(`χ a ζ ≠ 0`) has unit Leray denominator, the glued support has unit Leray denominator. -/
theorem lerayDenominator_gluedLeraySupport_eq_one {ζ z : EuclideanSpace ℂ (Fin n)}
    (hsum1 : ∑ a ∈ F, χ a ζ = 1)
    (hbez : ∀ a ∈ F, χ a ζ ≠ 0 → lerayDenominator (w a) ζ z = 1) :
    lerayDenominator (gluedLeraySupport F χ w) ζ z = 1 := by
  rw [lerayDenominator_gluedLeraySupport]
  have hterm : ∑ a ∈ F, (χ a ζ : ℂ) * lerayDenominator (w a) ζ z = ∑ a ∈ F, (χ a ζ : ℂ) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    by_cases h0 : χ a ζ = 0
    · simp [h0]
    · rw [hbez a ha h0, mul_one]
  rw [hterm, ← Complex.ofReal_sum, hsum1, Complex.ofReal_one]

end GluingDefs

private lemma exists_smooth_ball_partition_of_isCompact
    {K : Set (EuclideanSpace ℂ (Fin n))} (hK : IsCompact K)
    (r_fn : EuclideanSpace ℂ (Fin n) → ℝ) (hr_pos : ∀ p, 0 < r_fn p) :
    ∃ (F : Finset (EuclideanSpace ℂ (Fin n)))
      (χ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) → ℝ)
      (V : Set (EuclideanSpace ℂ (Fin n))),
      (∀ p ∈ F, p ∈ K) ∧ IsOpen V ∧ K ⊆ V ∧
      (∀ p ∈ F, ContDiff ℝ ∞ (χ p) ∧ (∀ ζ, 0 ≤ χ p ζ) ∧
        ∀ ζ ∉ closedBall p (2 * r_fn p), χ p ζ = 0) ∧
      ∀ ζ ∈ V, ∑ p ∈ F, χ p ζ = 1 := by
  classical
  let B_p : (p : EuclideanSpace ℂ (Fin n)) → ContDiffBump p :=
    fun p ↦ ⟨r_fn p, 2 * r_fn p, hr_pos p, by linarith [hr_pos p]⟩
  let ψ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) → ℝ := fun p ζ ↦ B_p p ζ
  obtain ⟨F₀, hF₀_cov⟩ := hK.elim_finite_subcover (fun x : K ↦ ball x.1 (r_fn x.1))
    (fun _ ↦ isOpen_ball) fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (hr_pos y)⟩
  let F : Finset (EuclideanSpace ℂ (Fin n)) := F₀.map ⟨Subtype.val, Subtype.val_injective⟩
  have hFK : ∀ p ∈ F, p ∈ K := fun p hp ↦ by
    rcases Finset.mem_map.mp hp with ⟨x, _, rfl⟩; exact x.2
  let W : Set (EuclideanSpace ℂ (Fin n)) := ⋃ p ∈ F, ball p (r_fn p)
  have hW_open : IsOpen W := isOpen_biUnion fun _ _ ↦ isOpen_ball
  have hKW : K ⊆ W := fun y hy ↦ by
    obtain ⟨x, hxF₀, hy_b⟩ := mem_iUnion₂.mp (hF₀_cov hy)
    exact mem_iUnion₂.mpr ⟨x.1, Finset.mem_map_of_mem _ hxF₀, hy_b⟩
  obtain ⟨θ, hθ_sm, _, hKV_int, _, hθ_tsupp⟩ := hK.exists_contDiff_cutoff hW_open hKW
  let V : Set (EuclideanSpace ℂ (Fin n)) := interior (θ ⁻¹' {1}) ∩ W
  let θ₂ : EuclideanSpace ℂ (Fin n) → ℝ := fun ζ ↦ θ ζ ^ 2
  have hS_ge_one : ∀ ζ ∈ W, 1 ≤ ∑ q ∈ F, ψ q ζ := fun ζ hζ ↦ by
    obtain ⟨q₀, hq₀F, hζ_b⟩ := mem_iUnion₂.mp hζ
    have h1 : ψ q₀ ζ = 1 := (B_p q₀).one_of_mem_closedBall (ball_subset_closedBall hζ_b)
    exact h1 ▸ Finset.single_le_sum (fun q _ ↦ (B_p q).nonneg) hq₀F
  let χ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) → ℝ :=
    fun p ζ ↦ if ζ ∈ W then θ₂ ζ * ψ p ζ / ∑ q ∈ F, ψ q ζ else 0
  refine ⟨F, χ, V, hFK, isOpen_interior.inter hW_open, subset_inter hKV_int hKW,
    fun p _ ↦ ⟨?_, ?_, ?_⟩, fun ζ hζV ↦ ?_⟩
  · rw [contDiff_iff_contDiffAt]; intro ζ₀
    by_cases hζ₀ : ζ₀ ∈ W
    · have hden_sm : ContDiff ℝ ∞ (fun ζ ↦ ∑ q ∈ F, ψ q ζ) :=
        ContDiff.sum fun q _ ↦ (B_p q).contDiff
      have hden_ne : ∑ q ∈ F, ψ q ζ₀ ≠ 0 := by linarith [hS_ge_one ζ₀ hζ₀]
      exact ((((hθ_sm.pow 2).mul (B_p p).contDiff).contDiffAt).div
        hden_sm.contDiffAt hden_ne).congr_of_eventuallyEq <| by
          filter_upwards [hW_open.mem_nhds hζ₀] with ζ hζ; simp [χ, θ₂, ψ, hζ]
    · have hnot_ts : ζ₀ ∈ (tsupport θ)ᶜ := fun hts ↦ hζ₀ (hθ_tsupp hts)
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq <| by
        filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds hnot_ts] with ζ hζ_out
        have h0 : θ ζ = 0 := image_eq_zero_of_notMem_tsupport hζ_out
        by_cases hζW : ζ ∈ W <;> simp [χ, θ₂, h0, hζW]
  · intro ζ; dsimp only [χ]; split_ifs with hζW
    · exact div_nonneg (mul_nonneg (sq_nonneg _) (B_p p).nonneg)
        (Finset.sum_nonneg fun q _ ↦ (B_p q).nonneg)
    · exact le_rfl
  · intro ζ hnot
    have hψ0 : ψ p ζ = 0 := (B_p p).zero_of_le_dist (le_of_lt (lt_of_not_ge (by simpa using hnot)))
    by_cases hW : ζ ∈ W <;> simp [χ, hW, hψ0]
  · have hθ_eq : θ ζ = 1 := interior_subset hζV.1
    have hθ1 : θ₂ ζ = 1 := by simp [θ₂, hθ_eq]
    have hS_ne : (∑ q ∈ F, ψ q ζ) ≠ 0 := by linarith [hS_ge_one ζ hζV.2]
    calc ∑ p ∈ F, χ p ζ = ∑ p ∈ F, (ψ p ζ / ∑ q ∈ F, ψ q ζ) :=
          Finset.sum_congr rfl fun p _ ↦ by simp [χ, hζV.2, hθ1]
      _ = (∑ p ∈ F, ψ p ζ) / ∑ q ∈ F, ψ q ζ := (Finset.sum_div _ _ _).symm
      _ = 1 := div_self hS_ne

/-- **Compact-Cover Smooth Partition-of-Unity Holomorphic Leray Gluing Theorem**: let `K ⊆ ℂ^n` be
compact, let `D' ⊆ ℂ^n` be bounded with `closure D' ⊆ D`, and let `g p` satisfy
`IsHolomorphicBezoutOn D p (g p)` for every `p ∈ K`. Then there exist a finite set `F ⊆ K`,
smooth nonnegative weights `χ p ∈ C^∞(ℂ^n, ℝ)` summing to `1` on an open neighborhood `V ⊇ K`, such
that the glued map `P := gluedLeraySupport F χ (fun p ↦ perturbedBezoutMap (g p))` has unit Leray
denominator on `V × D'`, is `C^∞` in `ζ` for every `z ∈ D'`, and satisfies
`IsHolomorphicLeraySupport D' V P`. -/
theorem exists_glued_holomorphicLeraySupport_of_isHolomorphicBezoutOn
    {D K D' : Set (EuclideanSpace ℂ (Fin n))}
    (hK : IsCompact K) (hD'_bdd : Bornology.IsBounded D') (hD'_cl : closure D' ⊆ D)
    {g : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hg : ∀ p ∈ K, IsHolomorphicBezoutOn D p (g p)) :
    ∃ (F : Finset (EuclideanSpace ℂ (Fin n)))
      (χ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) → ℝ)
      (V : Set (EuclideanSpace ℂ (Fin n))),
      (∀ p ∈ F, p ∈ K) ∧ IsOpen V ∧ K ⊆ V ∧
      (∀ p ∈ F, ContDiff ℝ ∞ (χ p) ∧ ∀ ζ, 0 ≤ χ p ζ) ∧
      (∀ ζ ∈ V, ∑ p ∈ F, χ p ζ = 1) ∧
      (∀ p ∈ F, ∀ z ∈ D', ∀ ζ, χ p ζ ≠ 0 → (1 / 2 : ℝ) ≤ ‖bezoutPerturbDenom (g p) ζ z‖) ∧
      (∀ z ∈ D', ∀ ζ ∈ V,
        lerayDenominator (gluedLeraySupport F χ (fun p ↦ perturbedBezoutMap (g p))) ζ z = 1) ∧
      (∀ z ∈ D', ContDiff ℝ ∞
        (fun ζ ↦ gluedLeraySupport F χ (fun p ↦ perturbedBezoutMap (g p)) ζ z)) ∧
      IsHolomorphicLeraySupport D' V
        (gluedLeraySupport F χ (fun p ↦ perturbedBezoutMap (g p))) := by
  classical
  have hrad : ∀ x : K, ∃ r : ℝ, 0 < r ∧
      ∀ ζ ∈ ball x.1 (4 * r), ∀ z ∈ closure D',
        (1 / 2 : ℝ) ≤ ‖bezoutPerturbDenom (g x.1) ζ z‖ := fun x ↦ by
    obtain ⟨R, hR_pos, hR⟩ := exists_ball_half_le_norm_bezoutPerturbDenom
      hD'_bdd.isCompact_closure hD'_cl (hg x.1 x.2)
    refine ⟨R / 4, by positivity, fun ζ hζ z hz ↦ hR ζ ?_ z hz⟩
    rwa [show 4 * (R / 4) = R by ring] at hζ
  choose r_sub hr_sub_pos hr_sub_est using hrad
  let r_fn : EuclideanSpace ℂ (Fin n) → ℝ := fun p ↦ if hp : p ∈ K then r_sub ⟨p, hp⟩ else 1
  have hr_pos : ∀ p, 0 < r_fn p := fun p ↦ by
    dsimp [r_fn]; split_ifs with hp; exacts [hr_sub_pos ⟨p, hp⟩, zero_lt_one]
  obtain ⟨F, χ, V, hFK, hV_open, hKV, hχ_props, hχ_sum_V⟩ :=
    exists_smooth_ball_partition_of_isCompact hK r_fn hr_pos
  have hΨ_ball3 : ∀ p ∈ F, ∀ ζ ∈ ball p (3 * r_fn p), ∀ z ∈ closure D',
      (1 / 2 : ℝ) ≤ ‖bezoutPerturbDenom (g p) ζ z‖ := fun p hpF ζ hζ z hz ↦ by
    have hpK : p ∈ K := hFK p hpF
    have hr_eq : r_fn p = r_sub ⟨p, hpK⟩ := by simp [r_fn, hpK]
    rw [hr_eq] at hζ
    exact hr_sub_est ⟨p, hpK⟩ ζ
      (ball_subset_ball (by linarith [hr_sub_pos ⟨p, hpK⟩]) hζ) z hz
  have hχ_denom : ∀ p ∈ F, ∀ z ∈ D', ∀ ζ, χ p ζ ≠ 0 →
      (1 / 2 : ℝ) ≤ ‖bezoutPerturbDenom (g p) ζ z‖ := fun p hpF z hz ζ hne ↦ by
    have hmem : ζ ∈ closedBall p (2 * r_fn p) := by
      by_contra hnot; exact hne ((hχ_props p hpF).2.2 ζ hnot)
    exact hΨ_ball3 p hpF ζ
      (closedBall_subset_ball (by linarith [hr_pos p]) hmem) z (subset_closure hz)
  let P := gluedLeraySupport F χ (fun p ↦ perturbedBezoutMap (g p))
  have hP_den : ∀ z ∈ D', ∀ ζ ∈ V, lerayDenominator P ζ z = 1 := fun z hz ζ hζV ↦
    lerayDenominator_gluedLeraySupport_eq_one F χ _ (hχ_sum_V ζ hζV) fun p hpF hne ↦
      sum_perturbedBezoutMap_mul_sub (g p) fun h0 ↦ by
        have hge := hχ_denom p hpF z hz ζ hne; rw [h0, norm_zero] at hge; norm_num at hge
  have hP_smooth : ∀ z ∈ D', ContDiff ℝ ∞ (fun ζ ↦ P ζ z) := fun z hz ↦ by
    refine ContDiff.sum fun p hpF ↦ ?_
    rw [contDiff_iff_contDiffAt]; intro ζ₀
    by_cases hζ₀_b : ζ₀ ∈ ball p (3 * r_fn p)
    · have hΨ_ne_b : ∀ ζ ∈ ball p (3 * r_fn p), bezoutPerturbDenom (g p) ζ z ≠ 0 :=
        fun ζ hζ h0 ↦ by
          have hge := hΨ_ball3 p hpF ζ hζ z (subset_closure hz)
          rw [h0, norm_zero] at hge; norm_num at hge
      exact ((Complex.ofRealCLM.contDiff.comp (hχ_props p hpF).1).contDiffAt).smul
        ((contDiffOn_perturbedBezoutMap_left (g p) z hΨ_ne_b).contDiffAt
          (isOpen_ball.mem_nhds hζ₀_b))
    · have hout : ζ₀ ∈ (closedBall p (2 * r_fn p))ᶜ := fun hm ↦
        hζ₀_b (closedBall_subset_ball (by linarith [hr_pos p]) hm)
      exact (contDiffAt_const (c := (0 : EuclideanSpace ℂ (Fin n)))).congr_of_eventuallyEq <| by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hout] with ζ hζ_out
        simp [(hχ_props p hpF).2.2 ζ hζ_out]
  refine ⟨F, χ, V, hFK, hV_open, hKV,
    fun p hpF ↦ ⟨(hχ_props p hpF).1, (hχ_props p hpF).2.1⟩,
    hχ_sum_V, hχ_denom, hP_den, hP_smooth, ⟨fun z hz ↦ ?_,
      fun z hz ↦ ((hP_smooth z hz).of_le (by simp)).contDiffOn,
      fun z hz ζ hζV _ ↦ by rw [hP_den z hz ζ hζV]; exact one_ne_zero, fun ζ _ ↦ ?_⟩⟩
  · have hc_den : Continuous (fun ζ ↦ lerayDenominator P ζ z) :=
      continuous_finsetSum Finset.univ fun j _ ↦
        (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℂ) j).continuous.comp
          (hP_smooth z hz).continuous)).mul
          (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℂ) j).continuous).sub continuous_const)
    exact isOpen_ne_fun hc_den continuous_const
  · refine DifferentiableOn.fun_sum fun p hpF ↦ ?_
    by_cases hχ0 : χ p ζ = 0
    · simp [hχ0, differentiableOn_const]
    · have hΨ_ne : ∀ z ∈ D', bezoutPerturbDenom (g p) ζ z ≠ 0 := fun z hz h0 ↦ by
        have hge := hχ_denom p hpF z hz ζ hχ0; rw [h0, norm_zero] at hge; norm_num at hge
      exact (differentiableOn_const (χ p ζ : ℂ)).smul
        ((isHolomorphicBezoutOn_perturbedBezoutMap (subset_closure.trans hD'_cl)
          (hg p (hFK p hpF)) hΨ_ne).differentiableOn)

/-- Boundary-cover specialization of `exists_glued_holomorphicLeraySupport_of_isHolomorphicBezoutOn`
to `K = frontier Ω` for any bounded domain `Ω ⊆ ℂ^n` and subdomain `D'` (`closure D' ⊆ Ω`). -/
theorem exists_glued_holomorphicLeraySupport_frontier
    {Ω D' : Set (EuclideanSpace ℂ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    (hD'_cl : closure D' ⊆ Ω)
    {g : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hg : ∀ p ∈ frontier Ω, IsHolomorphicBezoutOn Ω p (g p)) :
    ∃ (F : Finset (EuclideanSpace ℂ (Fin n)))
      (χ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) → ℝ)
      (V : Set (EuclideanSpace ℂ (Fin n))),
      (∀ p ∈ F, p ∈ frontier Ω) ∧ IsOpen V ∧ frontier Ω ⊆ V ∧
      (∀ z ∈ D', ∀ ζ ∈ V,
        lerayDenominator (gluedLeraySupport F χ (fun p ↦ perturbedBezoutMap (g p))) ζ z = 1) ∧
      (∀ z ∈ D', ContDiff ℝ ∞
        (fun ζ ↦ gluedLeraySupport F χ (fun p ↦ perturbedBezoutMap (g p)) ζ z)) ∧
      IsHolomorphicLeraySupport D' V
        (gluedLeraySupport F χ (fun p ↦ perturbedBezoutMap (g p))) := by
  have hK : IsCompact (frontier Ω) :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨F, χ, V, hFK, hV_open, hKV, _, _, _, hden, hsm, hleray⟩ :=
    exists_glued_holomorphicLeraySupport_of_isHolomorphicBezoutOn hK
      (hΩ_bdd.subset (subset_closure.trans hD'_cl)) hD'_cl hg
  exact ⟨F, χ, V, hFK, hV_open, hKV, hden, hsm, hleray⟩

/-- **Sequence-Level Glued Exhaustion Holomorphic Leray Construction**: for any bounded domain
`Ω ⊆ ℂ^n`, any sequence of relatively compact exhaustion subdomains `D_seq k`
(`closure (D_seq k) ⊆ Ω`), and any boundary-indexed family of holomorphic Bézout maps `g p` on `Ω`
(`p ∈ frontier Ω`), smooth partition-of-unity gluing produces open neighborhoods
`V k ⊇ frontier Ω` and smooth glued holomorphic Leray supports `P k` on `(D_seq k, V k)` with unit
Leray denominator. -/
theorem exists_exhaustion_glued_leray_of_isHolomorphicBezoutOn
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    {D_seq : ℕ → Set (EuclideanSpace ℂ (Fin n))} (hcl : ∀ k, closure (D_seq k) ⊆ Ω)
    {g : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hg : ∀ p ∈ frontier Ω, IsHolomorphicBezoutOn Ω p (g p)) :
    ∃ (P : ℕ → EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
      (V : ℕ → Set (EuclideanSpace ℂ (Fin n))),
      (∀ k, IsOpen (V k) ∧ frontier Ω ⊆ V k) ∧
      (∀ k, ∀ z ∈ D_seq k, ∀ ζ ∈ V k, lerayDenominator (P k) ζ z = 1) ∧
      (∀ k, ∀ z ∈ D_seq k, ContDiff ℝ ∞ (fun ζ ↦ P k ζ z)) ∧
      ∀ k, IsHolomorphicLeraySupport (D_seq k) (V k) (P k) := by
  have hex : ∀ k, ∃ (P_k : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) →
        EuclideanSpace ℂ (Fin n)) (V_k : Set (EuclideanSpace ℂ (Fin n))),
      (IsOpen V_k ∧ frontier Ω ⊆ V_k) ∧
      (∀ z ∈ D_seq k, ∀ ζ ∈ V_k, lerayDenominator P_k ζ z = 1) ∧
      (∀ z ∈ D_seq k, ContDiff ℝ ∞ (fun ζ ↦ P_k ζ z)) ∧
      IsHolomorphicLeraySupport (D_seq k) V_k P_k := fun k ↦ by
    obtain ⟨F, χ, V_k, _, hV_open, hKV, hden, hsm, hleray⟩ :=
      exists_glued_holomorphicLeraySupport_frontier hΩ_bdd (hcl k) hg
    exact ⟨gluedLeraySupport F χ (fun p ↦ perturbedBezoutMap (g p)),
      V_k, ⟨hV_open, hKV⟩, hden, hsm, hleray⟩
  choose P V hPV using hex
  exact ⟨P, V, fun k ↦ (hPV k).1, fun k ↦ (hPV k).2.1, fun k ↦ (hPV k).2.2.1,
    fun k ↦ (hPV k).2.2.2⟩

end PartitionOfUnityLerayGluing

/-! ### Piecewise-`C¹` Boundaries and Henkin–Cauchy–Fantappiè Integral Operators -/

section HenkinOperators

variable {n : ℕ}

/-- Unbundled piecewise-`C¹` boundary predicate for a domain `D ⊆ ℂ^n` equipped with a surface
measure `σ` and outward unit normal field `ν`: `D` is open and bounded, `σ` is a finite measure
supported on `frontier D`, and `ν` is `σ`-a.e. strongly measurable with `‖ν ζ‖ = 1` for
`σ`-a.e. `ζ`. -/
def HasPiecewiseC1Boundary
    (D : Set (EuclideanSpace ℂ (Fin n))) (σ : Measure (EuclideanSpace ℂ (Fin n)))
    (ν : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) : Prop :=
  IsOpen D ∧ Bornology.IsBounded D ∧ IsFiniteMeasure σ ∧
    (∀ᵐ ζ ∂σ, ζ ∈ frontier D) ∧ AEStronglyMeasurable ν σ ∧ ∀ᵐ ζ ∂σ, ‖ν ζ‖ = 1

/-- Definitional unfolding of `HasPiecewiseC1Boundary`. -/
theorem hasPiecewiseC1Boundary_def
    (D : Set (EuclideanSpace ℂ (Fin n))) (σ : Measure (EuclideanSpace ℂ (Fin n)))
    (ν : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :
    HasPiecewiseC1Boundary D σ ν =
      (IsOpen D ∧ Bornology.IsBounded D ∧ IsFiniteMeasure σ ∧
        (∀ᵐ ζ ∂σ, ζ ∈ frontier D) ∧ AEStronglyMeasurable ν σ ∧ ∀ᵐ ζ ∂σ, ‖ν ζ‖ = 1) := rfl

/-- Characterization of `HasPiecewiseC1Boundary`. -/
@[simp, grind =] theorem hasPiecewiseC1Boundary_iff
    {D : Set (EuclideanSpace ℂ (Fin n))} {σ : Measure (EuclideanSpace ℂ (Fin n))}
    {ν : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} :
    HasPiecewiseC1Boundary D σ ν ↔
      IsOpen D ∧ Bornology.IsBounded D ∧ IsFiniteMeasure σ ∧
        (∀ᵐ ζ ∂σ, ζ ∈ frontier D) ∧ AEStronglyMeasurable ν σ ∧ ∀ᵐ ζ ∂σ, ‖ν ζ‖ = 1 := Iff.rfl

section BoundaryAPI

variable {D : Set (EuclideanSpace ℂ (Fin n))} {σ : Measure (EuclideanSpace ℂ (Fin n))}
  {ν : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}

/-- A domain with a piecewise-`C¹` boundary is open. -/
theorem HasPiecewiseC1Boundary.isOpen (hB : HasPiecewiseC1Boundary D σ ν) : IsOpen D := hB.1

/-- A domain with a piecewise-`C¹` boundary is bounded. -/
theorem HasPiecewiseC1Boundary.isBounded (hB : HasPiecewiseC1Boundary D σ ν) :
    Bornology.IsBounded D := hB.2.1

/-- The boundary measure `σ` of `HasPiecewiseC1Boundary D σ ν` is finite. -/
theorem HasPiecewiseC1Boundary.isFiniteMeasure (hB : HasPiecewiseC1Boundary D σ ν) :
    IsFiniteMeasure σ := hB.2.2.1

/-- The boundary measure `σ` is concentrated `σ`-a.e. on `frontier D`. -/
theorem HasPiecewiseC1Boundary.ae_mem_frontier (hB : HasPiecewiseC1Boundary D σ ν) :
    ∀ᵐ ζ ∂σ, ζ ∈ frontier D := hB.2.2.2.1

/-- The unit outer normal `ν` is `σ`-a.e. strongly measurable. -/
theorem HasPiecewiseC1Boundary.aestronglyMeasurable_normal (hB : HasPiecewiseC1Boundary D σ ν) :
    AEStronglyMeasurable ν σ := hB.2.2.2.2.1

/-- The normal vector `ν` has norm `1` `σ`-almost everywhere. -/
theorem HasPiecewiseC1Boundary.ae_norm_normal_eq_one (hB : HasPiecewiseC1Boundary D σ ν) :
    ∀ᵐ ζ ∂σ, ‖ν ζ‖ = 1 := hB.2.2.2.2.2

/-- Restricting `σ` to `frontier D` recovers `σ`. -/
theorem HasPiecewiseC1Boundary.restrict_frontier_eq (hB : HasPiecewiseC1Boundary D σ ν) :
    σ.restrict (frontier D) = σ := Measure.restrict_eq_self_of_ae_mem hB.ae_mem_frontier

end BoundaryAPI

private lemma not_isBounded_univ_euclideanSpace (n : ℕ) :
    ¬ Bornology.IsBounded (univ : Set (EuclideanSpace ℂ (Fin (n + 1)))) := fun hbdd ↦ by
  obtain ⟨R, hR⟩ := hbdd.subset_ball (0 : EuclideanSpace ℂ (Fin (n + 1)))
  let r : ℝ := max R 0 + 1
  have hr : 0 < r := by positivity
  let w : EuclideanSpace ℂ (Fin (n + 1)) := EuclideanSpace.single 0 ((r : ℝ) : ℂ)
  have hw := mem_ball_zero_iff.mp (hR (mem_univ w))
  simp only [w, PiLp.norm_single, Complex.norm_real, Real.norm_of_nonneg hr.le] at hw
  linarith [le_max_left R 0, show r = max R 0 + 1 from rfl]

/-- **Strict Positivity of Interior Boundary Distance**: at every interior point `z ∈ Ω` of a
bounded open subset `Ω ⊆ ℂ^{n+1}`, `frontier Ω` is nonempty and `0 < infDist z (frontier Ω)`. -/
theorem infDist_frontier_pos_of_isOpen_isBounded
    {Ω : Set (EuclideanSpace ℂ (Fin (n + 1)))} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {z : EuclideanSpace ℂ (Fin (n + 1))} (hz : z ∈ Ω) :
    0 < infDist z (frontier Ω) := by
  have hfr_ne : (frontier Ω).Nonempty := by
    by_contra hfr_empty
    rw [Set.not_nonempty_iff_eq_empty, ← isClopen_iff_frontier_eq_empty] at hfr_empty
    rcases isClopen_iff.mp hfr_empty with h_empty | h_univ
    · exact Set.notMem_empty z (h_empty ▸ hz)
    · exact not_isBounded_univ_euclideanSpace n (h_univ ▸ hΩ_bdd)
  rw [← infDist_pos_iff_notMem_closure hfr_ne, isClosed_frontier.closure_eq]
  exact fun hz_fr ↦ hz_fr.2 (hΩ_open.interior_eq.symm ▸ hz)

/-- **Strict Positivity of Interior Boundary Distance**: at every interior point `z ∈ D` of a
domain in `ℂ^{n+1}` satisfying `HasPiecewiseC1Boundary D σ ν`, `frontier D` is nonempty and
`0 < infDist z (frontier D)`. -/
theorem infDist_frontier_pos_of_hasPiecewiseC1Boundary
    {D : Set (EuclideanSpace ℂ (Fin (n + 1)))} {σ : Measure (EuclideanSpace ℂ (Fin (n + 1)))}
    {ν : EuclideanSpace ℂ (Fin (n + 1)) → EuclideanSpace ℂ (Fin (n + 1))}
    (hB : HasPiecewiseC1Boundary D σ ν) {z : EuclideanSpace ℂ (Fin (n + 1))} (hz : z ∈ D) :
    0 < infDist z (frontier D) :=
  infDist_frontier_pos_of_isOpen_isBounded hB.isOpen hB.isBounded hz

/-- **Positive witness for `HasPiecewiseC1Boundary`**: the unit ball in `ℂ^{n+1}` equipped with a
unit Dirac boundary measure at `e_0 ∈ ∂B(0, 1)` and outward normal `ζ ↦ ζ`. -/
theorem hasPiecewiseC1Boundary_unitBall_dirac (n : ℕ) :
    HasPiecewiseC1Boundary (ball (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
      (Measure.dirac (EuclideanSpace.single 0 1)) id := by
  have he0_fr : (EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin (n + 1))) ∈
      frontier (ball (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) := by
    rw [frontier_ball (0 : EuclideanSpace ℂ (Fin (n + 1))) one_ne_zero, mem_sphere_zero_iff_norm]
    simp
  refine ⟨isOpen_ball, isBounded_ball, inferInstance, ?_, continuous_id.aestronglyMeasurable, ?_⟩
  · exact (ae_dirac_iff (p := fun ζ ↦ ζ ∈ frontier (ball 0 1))
      isClosed_frontier.measurableSet).mpr he0_fr
  · exact (ae_dirac_iff (p := fun ζ ↦ ‖id ζ‖ = 1)
      (isClosed_eq continuous_norm continuous_const).measurableSet).mpr (by simp)

/-- **Negative witness for `HasPiecewiseC1Boundary`**: the unbounded space `univ ⊆ ℂ^{n+1}` fails
`HasPiecewiseC1Boundary` for every measure `σ` and vector field `ν`. -/
theorem not_hasPiecewiseC1Boundary_univ (n : ℕ)
    (σ : Measure (EuclideanSpace ℂ (Fin (n + 1))))
    (ν : EuclideanSpace ℂ (Fin (n + 1)) → EuclideanSpace ℂ (Fin (n + 1))) :
    ¬ HasPiecewiseC1Boundary (univ : Set (EuclideanSpace ℂ (Fin (n + 1)))) σ ν :=
  fun hB ↦ not_isBounded_univ_euclideanSpace n hB.isBounded

section OperatorDefs

variable (D : Set (EuclideanSpace ℂ (Fin n))) (σ : Measure (EuclideanSpace ℂ (Fin n)))
  (ν : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
  (Kvol : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
  (Kbdy : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) →
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))

/-- **Unbundled Henkin–Cauchy–Fantappiè boundary integral operator**
`∫_{∂D} ∑ r, (ν ζ)_r * (K_bdy z ζ (f ζ))_r dσ(ζ)` on `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def henkinBoundaryOp (f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ∫ ζ in frontier D, ∑ r : Fin n, (ν ζ).ofLp r * (Kbdy z ζ (f ζ)).ofLp r ∂σ

/-- Definitional unfolding of `henkinBoundaryOp`. -/
theorem henkinBoundaryOp_def (f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin n)) :
    henkinBoundaryOp D σ ν Kbdy f z =
      ∫ ζ in frontier D, ∑ r : Fin n, (ν ζ).ofLp r * (Kbdy z ζ (f ζ)).ofLp r ∂σ := rfl

/-- Integral expansion of `henkinBoundaryOp`. -/
@[simp, grind =] theorem henkinBoundaryOp_apply
    (f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) (z : EuclideanSpace ℂ (Fin n)) :
    henkinBoundaryOp D σ ν Kbdy f z =
      ∫ ζ in frontier D, ∑ r : Fin n, (ν ζ).ofLp r * (Kbdy z ζ (f ζ)).ofLp r ∂σ := rfl

/-- The Henkin boundary operator vanishes on the zero `(0, 1)`-form. -/
@[grind =] theorem henkinBoundaryOp_zero (z : EuclideanSpace ℂ (Fin n)) :
    henkinBoundaryOp D σ ν Kbdy 0 z = 0 := by simp [henkinBoundaryOp_apply]

/-- Complex scalar homogeneity of `henkinBoundaryOp`. -/
theorem henkinBoundaryOp_smul (c : ℂ) (f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin n)) :
    henkinBoundaryOp D σ ν Kbdy (fun ζ ↦ c • f ζ) z =
      c * henkinBoundaryOp D σ ν Kbdy f z := by
  rw [henkinBoundaryOp_apply, henkinBoundaryOp_apply, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
  dsimp only; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [map_smul, PiLp.smul_apply, smul_eq_mul]; ring

/-- **Unbundled Henkin / Bochner–Martinelli volume integral operator**
`∫_D ∑ j, (f ζ)_j * (K_vol z ζ)_j dV(ζ)` on `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def henkinVolumeOp (f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ∫ ζ in D, ∑ j : Fin n, (f ζ).ofLp j * (Kvol z ζ).ofLp j

/-- Definitional unfolding of `henkinVolumeOp`. -/
theorem henkinVolumeOp_def (f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin n)) :
    henkinVolumeOp D Kvol f z = ∫ ζ in D, ∑ j : Fin n, (f ζ).ofLp j * (Kvol z ζ).ofLp j := rfl

/-- Integral expansion of `henkinVolumeOp`. -/
@[simp, grind =] theorem henkinVolumeOp_apply
    (f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) (z : EuclideanSpace ℂ (Fin n)) :
    henkinVolumeOp D Kvol f z = ∫ ζ in D, ∑ j : Fin n, (f ζ).ofLp j * (Kvol z ζ).ofLp j := rfl

/-- The Henkin volume operator vanishes on the zero `(0, 1)`-form. -/
@[grind =] theorem henkinVolumeOp_zero (z : EuclideanSpace ℂ (Fin n)) :
    henkinVolumeOp D Kvol 0 z = 0 := by simp [henkinVolumeOp_apply]

/-- Complex scalar homogeneity of `henkinVolumeOp`. -/
theorem henkinVolumeOp_smul (c : ℂ) (f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin n)) :
    henkinVolumeOp D Kvol (fun ζ ↦ c • f ζ) z = c * henkinVolumeOp D Kvol f z := by
  rw [henkinVolumeOp_apply, henkinVolumeOp_apply, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
  dsimp only; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul]; ring

/-- **Unbundled Henkin–Cauchy–Fantappiè total solution operator**
`henkinVolumeOp D K_vol f z + henkinBoundaryOp D σ ν K_bdy f z`. -/
noncomputable def henkinSolutionOp (f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  henkinVolumeOp D Kvol f z + henkinBoundaryOp D σ ν Kbdy f z

/-- Definitional unfolding of `henkinSolutionOp`. -/
theorem henkinSolutionOp_def (f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin n)) :
    henkinSolutionOp D σ ν Kvol Kbdy f z =
      henkinVolumeOp D Kvol f z + henkinBoundaryOp D σ ν Kbdy f z := rfl

/-- Decomposition of `henkinSolutionOp` as `henkinVolumeOp + henkinBoundaryOp`. -/
@[simp, grind =] theorem henkinSolutionOp_apply
    (f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) (z : EuclideanSpace ℂ (Fin n)) :
    henkinSolutionOp D σ ν Kvol Kbdy f z =
      henkinVolumeOp D Kvol f z + henkinBoundaryOp D σ ν Kbdy f z := rfl

/-- The Henkin solution operator vanishes on the zero `(0, 1)`-form. -/
@[grind =] theorem henkinSolutionOp_zero (z : EuclideanSpace ℂ (Fin n)) :
    henkinSolutionOp D σ ν Kvol Kbdy 0 z = 0 := by simp [henkinSolutionOp_apply]

/-- Complex scalar homogeneity of `henkinSolutionOp`. -/
theorem henkinSolutionOp_smul (c : ℂ) (f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin n)) :
    henkinSolutionOp D σ ν Kvol Kbdy (fun ζ ↦ c • f ζ) z =
      c * henkinSolutionOp D σ ν Kvol Kbdy f z := by
  rw [henkinSolutionOp_apply, henkinSolutionOp_apply, henkinVolumeOp_smul,
    henkinBoundaryOp_smul, mul_add]

end OperatorDefs

/-- Under `HasPiecewiseC1Boundary D σ ν`, `henkinBoundaryOp` equals the full `σ`-integral. -/
theorem henkinBoundaryOp_eq_integral_of_hasPiecewiseC1Boundary
    {D : Set (EuclideanSpace ℂ (Fin n))} {σ : Measure (EuclideanSpace ℂ (Fin n))}
    {ν : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hB : HasPiecewiseC1Boundary D σ ν)
    (Kbdy : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) →
      EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) (z : EuclideanSpace ℂ (Fin n)) :
    henkinBoundaryOp D σ ν Kbdy f z =
      ∫ ζ, ∑ r : Fin n, (ν ζ).ofLp r * (Kbdy z ζ (f ζ)).ofLp r ∂σ := by
  rw [henkinBoundaryOp_apply, hB.restrict_frontier_eq]

private lemma norm_sum_ofLp_mul_le (u v : EuclideanSpace ℂ (Fin n)) :
    ‖∑ j : Fin n, u.ofLp j * v.ofLp j‖ ≤ ‖u‖ * ‖v‖ := by
  let u' : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun j ↦ starRingEnd ℂ (u.ofLp j)
  have hinner : ⟪u', v⟫_ℂ = ∑ j : Fin n, u.ofLp j * v.ofLp j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [u', mul_comm]
  have hnorm : ‖u'‖ = ‖u‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp [u']
  rw [← hinner, ← hnorm]
  exact norm_inner_le_norm u' v

section OperatorBounds

variable {D : Set (EuclideanSpace ℂ (Fin n))} {σ : Measure (EuclideanSpace ℂ (Fin n))}
  {ν : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
  {Kvol : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
  {Kbdy : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) →
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)}
  {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} {M K₀ K₁ : ℝ}

/-- **Uniform `L¹(∂D)`-Transgression `L∞` Bound for `henkinBoundaryOp`**: if `(D, σ, ν)` satisfies
`HasPiecewiseC1Boundary`, `‖f ζ‖ ≤ M` on `frontier D`, and the boundary kernel norm `‖Kbdy z ·‖` is
`σ`-integrable with integral at most `K₁`, then `‖henkinBoundaryOp D σ ν Kbdy f z‖ ≤ K₁ * M`. -/
theorem norm_henkinBoundaryOp_le (hB : HasPiecewiseC1Boundary D σ ν)
    (hM : 0 ≤ M) (hf_bdd : ∀ ζ ∈ frontier D, ‖f ζ‖ ≤ M) {z : EuclideanSpace ℂ (Fin n)}
    (hint : Integrable (fun ζ ↦ ‖Kbdy z ζ‖) σ) (hl1 : (∫ ζ, ‖Kbdy z ζ‖ ∂σ) ≤ K₁) :
    ‖henkinBoundaryOp D σ ν Kbdy f z‖ ≤ K₁ * M := by
  rw [henkinBoundaryOp_eq_integral_of_hasPiecewiseC1Boundary hB]
  refine (norm_integral_le_of_norm_le (hint.mul_const M) ?_).trans ?_
  · filter_upwards [hB.ae_mem_frontier, hB.ae_norm_normal_eq_one] with ζ hζ_fr hζ_n
    calc ‖∑ r : Fin n, (ν ζ).ofLp r * (Kbdy z ζ (f ζ)).ofLp r‖ ≤
        ‖ν ζ‖ * ‖Kbdy z ζ (f ζ)‖ := norm_sum_ofLp_mul_le _ _
      _ = ‖Kbdy z ζ (f ζ)‖ := by rw [hζ_n, one_mul]
      _ ≤ ‖Kbdy z ζ‖ * ‖f ζ‖ := (Kbdy z ζ).le_opNorm (f ζ)
      _ ≤ ‖Kbdy z ζ‖ * M := mul_le_mul_of_nonneg_left (hf_bdd ζ hζ_fr) (norm_nonneg _)
  · rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right hl1 hM

/-- **Uniform `L¹(D)` Volume `L∞` Bound for `henkinVolumeOp`**: if `D` is measurable,
`‖f ζ‖ ≤ M` on `D`, and `‖Kvol z ·‖` is integrable on `D` with integral at most `K₀`, then
`‖henkinVolumeOp D Kvol f z‖ ≤ K₀ * M`. -/
theorem norm_henkinVolumeOp_le (hD : MeasurableSet D)
    (hM : 0 ≤ M) (hf_bdd : ∀ ζ ∈ D, ‖f ζ‖ ≤ M) {z : EuclideanSpace ℂ (Fin n)}
    (hint : IntegrableOn (fun ζ ↦ ‖Kvol z ζ‖) D volume) (hl1 : (∫ ζ in D, ‖Kvol z ζ‖) ≤ K₀) :
    ‖henkinVolumeOp D Kvol f z‖ ≤ K₀ * M := by
  rw [henkinVolumeOp_apply]
  refine (norm_integral_le_of_norm_le (hint.mul_const M) ?_).trans ?_
  · filter_upwards [ae_restrict_mem hD] with ζ hζ
    calc ‖∑ j : Fin n, (f ζ).ofLp j * (Kvol z ζ).ofLp j‖ ≤
        ‖f ζ‖ * ‖Kvol z ζ‖ := norm_sum_ofLp_mul_le _ _
      _ = ‖Kvol z ζ‖ * ‖f ζ‖ := mul_comm _ _
      _ ≤ ‖Kvol z ζ‖ * M := mul_le_mul_of_nonneg_left (hf_bdd ζ hζ) (norm_nonneg _)
  · rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right hl1 hM

/-- **Combined `L¹`-Transgression `L∞` Bound for `henkinSolutionOp`**: under
`HasPiecewiseC1Boundary D σ ν`, if `‖f ζ‖ ≤ M` on `closure D`, the volume kernel has `L¹(D)` norm
at most `K₀`, and the boundary transgression kernel has `L¹(σ)` norm at most `K₁`, then
`‖henkinSolutionOp D σ ν Kvol Kbdy f z‖ ≤ (K₀ + K₁) * M`. -/
theorem norm_henkinSolutionOp_le (hB : HasPiecewiseC1Boundary D σ ν)
    (hM : 0 ≤ M) (hf_bdd : ∀ ζ ∈ closure D, ‖f ζ‖ ≤ M) {z : EuclideanSpace ℂ (Fin n)}
    (hint_vol : IntegrableOn (fun ζ ↦ ‖Kvol z ζ‖) D volume)
    (hl1_vol : (∫ ζ in D, ‖Kvol z ζ‖) ≤ K₀)
    (hint_bdy : Integrable (fun ζ ↦ ‖Kbdy z ζ‖) σ) (hl1_bdy : (∫ ζ, ‖Kbdy z ζ‖ ∂σ) ≤ K₁) :
    ‖henkinSolutionOp D σ ν Kvol Kbdy f z‖ ≤ (K₀ + K₁) * M := by
  rw [henkinSolutionOp_apply]
  have h1 := norm_henkinVolumeOp_le hB.isOpen.measurableSet hM
    (fun ζ hζ ↦ hf_bdd ζ (subset_closure hζ)) hint_vol hl1_vol
  have h2 := norm_henkinBoundaryOp_le hB hM
    (fun ζ hζ ↦ hf_bdd ζ (frontier_subset_closure hζ)) hint_bdy hl1_bdy
  calc ‖henkinVolumeOp D Kvol f z + henkinBoundaryOp D σ ν Kbdy f z‖ ≤
      ‖henkinVolumeOp D Kvol f z‖ + ‖henkinBoundaryOp D σ ν Kbdy f z‖ := norm_add_le _ _
    _ ≤ (K₀ + K₁) * M := by linarith

/-- **Uniform-on-`D` `L∞` Bound for `henkinSolutionOp`**: uniform `L¹(D)` and `L¹(σ)` kernel
bounds across all `z ∈ D` yield a uniform `L∞(D)` bound on `henkinSolutionOp D σ ν Kvol Kbdy f`. -/
theorem norm_henkinSolutionOp_le_uniform (hB : HasPiecewiseC1Boundary D σ ν)
    (hM : 0 ≤ M) (hf_bdd : ∀ ζ ∈ closure D, ‖f ζ‖ ≤ M)
    (hint_vol : ∀ z ∈ D, IntegrableOn (fun ζ ↦ ‖Kvol z ζ‖) D volume)
    (hl1_vol : ∀ z ∈ D, (∫ ζ in D, ‖Kvol z ζ‖) ≤ K₀)
    (hint_bdy : ∀ z ∈ D, Integrable (fun ζ ↦ ‖Kbdy z ζ‖) σ)
    (hl1_bdy : ∀ z ∈ D, (∫ ζ, ‖Kbdy z ζ‖ ∂σ) ≤ K₁) :
    ∀ z ∈ D, ‖henkinSolutionOp D σ ν Kvol Kbdy f z‖ ≤ (K₀ + K₁) * M :=
  fun z hz ↦ norm_henkinSolutionOp_le hB hM hf_bdd (hint_vol z hz) (hl1_vol z hz)
    (hint_bdy z hz) (hl1_bdy z hz)

end OperatorBounds

end HenkinOperators

end Complex
