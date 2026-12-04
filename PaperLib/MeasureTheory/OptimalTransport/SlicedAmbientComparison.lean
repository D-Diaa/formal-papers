/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.OptimalTransport.SlicedWasserstein
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment

import PaperLib.Statistics.Nonparametric.MultidimensionalFejerKernel.Approximation
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Measurable

/-!
# Sliced-to-Ambient Wasserstein Comparison via Multidimensional Fejér Approximation

This module establishes quantitative comparisons between one-dimensional inner-product projections
and the ambient `1`-Wasserstein distance on real inner product spaces and finite-dimensional
Euclidean spaces `EuclideanSpace ℝ (Fin d)`. All results are proved unconditionally under standard
Lean axioms.

1. **Lipschitz continuity of inner-product projections**: for any measure `η` on a real inner
   product space `E` with measurable open sets and any `θ₁, θ₂ : E`, the diagonal coupling yields
   `W₁(⟪θ₁, ·⟫_# η, ⟪θ₂, ·⟫_# η) ≤ ‖θ₁ - θ₂‖ₑ * ∫⁻ x, ‖x‖ₑ ∂η`, with a corresponding real-valued
   bound under first-moment integrability.
2. **Torus folding, unfolding, and integer lattice directions**: maps `torusFoldCoord`,
   `torusFoldVec`, and `torusUnfoldVec` identify the closed Euclidean ball `closedBall 0 R` with
   a subset of `UnitAddTorus (Fin d)` on which `torusUnfoldVec` is a left inverse, globally
   bounded by `√d * R`, and `(4 * R * √d)`-Lipschitz, while nonzero lattice points in
   `torusLatticeBox d M` normalize to unit directions `torusLatticeDir d k ∈ sphere 0 1`.
3. **Deterministic and random sliced-to-ambient `W₁` comparison**: combining Kantorovich–Rubinstein
   duality at basepoint `0`, `1/2`-Hölder multidimensional Fejér approximation on
   `UnitAddTorus (Fin d)`, and character-frequency Lipschitz bounds on each nonzero lattice mode
   yields explicit quantitative upper bounds on `(W₁(μ, η)).toReal` in terms of radial tail moments
   outside `closedBall 0 R`, the Fejér truncation error `16 * R * d^(3/2) / √M`, and finitely many
   one-dimensional projected `W₁` distances (and `maxSlicedWassersteinEDist 1 μ η`). Integrating
   against a mixing law `P` shows that uniform integrability of first moments plus directional
   `L¹(P)` convergence on `sphere 0 1` implies `L¹(P)` convergence in ambient `W₁`.

## Main definitions

* `MeasureTheory.torusFoldCoord`, `MeasureTheory.torusFoldVec`, `MeasureTheory.torusUnfoldVec`:
  quarter-period torus folding and global unfolding maps between `EuclideanSpace ℝ (Fin d)` and
  `UnitAddTorus (Fin d)`.
* `MeasureTheory.torusLatticeBox`, `MeasureTheory.torusLatticeNorm`,
  `MeasureTheory.torusLatticeDir`: punctured integer frequency hypercube, Euclidean lattice norm,
  and normalized unit directions.

## Main results

* `MeasureTheory.wassersteinEDist_map_inner_le`,
  `MeasureTheory.toReal_wassersteinEDist_map_inner_le`: projection Lipschitz bounds in `W₁`.
* `MeasureTheory.torusUnfoldVec_torusFoldVec_eq_of_norm_le`,
  `MeasureTheory.norm_torusUnfoldVec_le`, `MeasureTheory.lipschitzWith_torusUnfoldVec`,
  `MeasureTheory.torusLatticeDir_mem_sphere`: analytic properties of torus folding/unfolding and
  normalized lattice directions.
* `MeasureTheory.toReal_wassersteinEDist_one_le_of_sliced`,
  `MeasureTheory.toReal_wassersteinEDist_one_le_of_maxSliced`: deterministic quantitative
  sliced-to-ambient and max-sliced-to-ambient `W₁` bounds.
* `MeasureTheory.tendsto_integral_wassersteinEDist_one_of_sliced`: sliced-to-ambient `W₁`
  convergence for random probability measures with uniformly integrable first moments.
* `MeasureTheory.exists_euclideanFinTwo_dirac_sliced_comparison_witness`: planar Dirac witness
  comparing `δ_{(1, 0)}` and `δ_{(0, 1)}`.

## References

* C. Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen Wissenschaften 338,
  Springer-Verlag, Berlin, 2009, `doi:10.1007/978-3-540-71050-9`.
* N. Bonneel, J. Rabin, G. Peyré, and H. Pfister, *Sliced and Radon Wasserstein Barycenters of
  Measures*, J. Math. Imaging Vis. **51** (2015), 22–45, `doi:10.1007/s10851-014-0506-3`.
* G. Peyré and M. Cuturi, *Computational Optimal Transport with Applications to Data Sciences*,
  Found. Trends Mach. Learn. **11** (2019), 355–607, `doi:10.1561/2200000073`.
* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton
  Mathematical Series 32, Princeton University Press, 1971, `doi:10.1515/9781400883899`.
* P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Studies in Advanced
  Mathematics 44, Cambridge University Press, 1995, `doi:10.1017/cbo9780511623813`.
-/

public section

noncomputable section

open Filter Metric ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace MeasureTheory

private lemma lintegral_eNorm_eq_ofReal_integral_norm {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {ν : Measure E} (hν : Integrable (fun x : E ↦ ‖x‖) ν) :
    ∫⁻ x, ‖x‖ₑ ∂ν = ENNReal.ofReal (∫ x, ‖x‖ ∂ν) := by
  rw [ofReal_integral_eq_lintegral_ofReal hν (.of_forall fun _ ↦ norm_nonneg _)]
  exact lintegral_congr fun x ↦ (ofReal_norm x).symm

section InnerProjectionLipschitz

/-- **Projection Lipschitz continuity in `W₁` (extended form)**: on any real inner product space
`E` with measurable open sets, pushing a measure `η` forward along `x ↦ ⟪θ₁, x⟫_ℝ` and
`x ↦ ⟪θ₂, x⟫_ℝ` satisfies `W₁(⟪θ₁, ·⟫_# η, ⟪θ₂, ·⟫_# η) ≤ ‖θ₁ - θ₂‖ₑ * ∫⁻ x, ‖x‖ₑ ∂η`. -/
theorem wassersteinEDist_map_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (η : Measure E)
    (θ₁ θ₂ : E) :
    TauCeti.wassersteinEDist 1 (η.map fun x ↦ ⟪θ₁, x⟫_ℝ) (η.map fun x ↦ ⟪θ₂, x⟫_ℝ) ≤
      ‖θ₁ - θ₂‖ₑ * ∫⁻ x, ‖x‖ₑ ∂η := by
  have hm₁ : Measurable fun x : E ↦ ⟪θ₁, x⟫_ℝ :=
    (continuous_const.inner continuous_id).measurable
  have hm₂ : Measurable fun x : E ↦ ⟪θ₂, x⟫_ℝ :=
    (continuous_const.inner continuous_id).measurable
  let g : E → ℝ × ℝ := fun x ↦ (⟪θ₁, x⟫_ℝ, ⟪θ₂, x⟫_ℝ)
  have hg : Measurable g := hm₁.prodMk hm₂
  have hπ : TauCeti.IsCoupling (η.map g)
      (η.map fun x ↦ ⟪θ₁, x⟫_ℝ) (η.map fun x ↦ ⟪θ₂, x⟫_ℝ) :=
    ⟨Measure.fst_map_prodMk hm₁ hm₂, Measure.snd_map_prodMk hm₁ hm₂⟩
  refine (TauCeti.wassersteinEDist_le hπ 1).trans ?_
  rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable hg.aemeasurable,
    eLpNorm_one_eq_lintegral_eNorm (measurable_edist.comp hg).aestronglyMeasurable]
  simp only [Function.comp_apply, eNorm_eq_self]
  calc
    ∫⁻ x, edist ⟪θ₁, x⟫_ℝ ⟪θ₂, x⟫_ℝ ∂η
        ≤ ∫⁻ x, ‖θ₁ - θ₂‖ₑ * ‖x‖ₑ ∂η := by
          refine lintegral_mono fun x ↦ ?_
          rw [eDist_eq_eNorm_sub, ← inner_sub_left, Real.eNorm_eq_ofReal_abs,
            ← ofReal_norm (θ₁ - θ₂), ← ofReal_norm x, ← ENNReal.ofReal_mul (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (abs_real_inner_le_norm (θ₁ - θ₂) x)
    _ = ‖θ₁ - θ₂‖ₑ * ∫⁻ x, ‖x‖ₑ ∂η :=
          lintegral_const_mul' _ _ eNorm_ne_top

/-- **Projection Lipschitz continuity in `W₁` (real-valued form)**: when `x ↦ ‖x‖` is
`η`-integrable, `(W₁(⟪θ₁, ·⟫_# η, ⟪θ₂, ·⟫_# η)).toReal ≤ ‖θ₁ - θ₂‖ * ∫ x, ‖x‖ ∂η`. -/
theorem toReal_wassersteinEDist_map_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] (η : Measure E)
    (hη : Integrable (fun x : E ↦ ‖x‖) η) (θ₁ θ₂ : E) :
    (TauCeti.wassersteinEDist 1 (η.map fun x ↦ ⟪θ₁, x⟫_ℝ)
      (η.map fun x ↦ ⟪θ₂, x⟫_ℝ)).toReal ≤ ‖θ₁ - θ₂‖ * ∫ x, ‖x‖ ∂η := by
  have hbound : TauCeti.wassersteinEDist 1 (η.map fun x ↦ ⟪θ₁, x⟫_ℝ)
      (η.map fun x ↦ ⟪θ₂, x⟫_ℝ) ≤ ENNReal.ofReal (‖θ₁ - θ₂‖ * ∫ x, ‖x‖ ∂η) := by
    refine (wassersteinEDist_map_inner_le η θ₁ θ₂).trans_eq ?_
    rw [lintegral_eNorm_eq_ofReal_integral_norm hη, ← ofReal_norm (θ₁ - θ₂),
      ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _)) hbound

end InnerProjectionLipschitz

section TorusFolding

/-- Coordinate folding map sending `t ∈ [-R, R]` into `[0, 1/2] ⊆ UnitAddCircle = ℝ / ℤ`. -/
@[expose] def torusFoldCoord (R t : ℝ) : UnitAddCircle :=
  ((t / (4 * R) + 1 / 4 : ℝ) : UnitAddCircle)

/-- Definitional unfolding of `MeasureTheory.torusFoldCoord`. -/
theorem torusFoldCoord_def (R t : ℝ) :
    torusFoldCoord R t = ((t / (4 * R) + 1 / 4 : ℝ) : UnitAddCircle) :=
  rfl

/-- At `t = 0`, `torusFoldCoord R 0` evaluates to the quarter-period point `[1 / 4]`. -/
@[simp, grind =]
theorem torusFoldCoord_zero (R : ℝ) :
    torusFoldCoord R 0 = ((1 / 4 : ℝ) : UnitAddCircle) := by
  simp [torusFoldCoord]

/-- Vector torus folding map embedding `closedBall 0 R ⊆ EuclideanSpace ℝ (Fin d)` into
`UnitAddTorus (Fin d)`. -/
@[expose] def torusFoldVec (d : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    UnitAddTorus (Fin d) :=
  fun i ↦ torusFoldCoord R (x i)

/-- Definitional unfolding of `MeasureTheory.torusFoldVec`. -/
theorem torusFoldVec_def (d : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    torusFoldVec d R x = fun i ↦ torusFoldCoord R (x i) :=
  rfl

/-- Coordinate evaluation of `MeasureTheory.torusFoldVec`. -/
@[simp, grind =]
theorem torusFoldVec_apply (d : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    torusFoldVec d R x i = torusFoldCoord R (x i) :=
  rfl

/-- Global torus unfolding map sending `UnitAddTorus (Fin d)` into `EuclideanSpace ℝ (Fin d)` via
`4 * R * ‖u i‖ - R` in each coordinate. -/
@[expose] def torusUnfoldVec (d : ℕ) (R : ℝ) (u : UnitAddTorus (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ 4 * R * ‖u i‖ - R

/-- Definitional unfolding of `MeasureTheory.torusUnfoldVec`. -/
theorem torusUnfoldVec_def (d : ℕ) (R : ℝ) (u : UnitAddTorus (Fin d)) :
    torusUnfoldVec d R u = WithLp.toLp 2 fun i : Fin d ↦ 4 * R * ‖u i‖ - R :=
  rfl

/-- Coordinate evaluation of `MeasureTheory.torusUnfoldVec`. -/
@[simp, grind =]
theorem torusUnfoldVec_apply (d : ℕ) (R : ℝ) (u : UnitAddTorus (Fin d)) (i : Fin d) :
    torusUnfoldVec d R u i = 4 * R * ‖u i‖ - R :=
  rfl

/-- On the closed ball `‖x‖ ≤ R` (for `R > 0`), `torusUnfoldVec d R` is a left inverse to
`torusFoldVec d R`. -/
theorem torusUnfoldVec_torusFoldVec_eq_of_norm_le {d : ℕ} {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) :
    torusUnfoldVec d R (torusFoldVec d R x) = x := by
  ext i
  rw [torusUnfoldVec_apply, torusFoldVec_apply, torusFoldCoord_def]
  have hxi_abs : |x i| ≤ R := (PiLp.norm_apply_le x i).trans hx
  obtain ⟨hxi_lo, hxi_hi⟩ := abs_le.mp hxi_abs
  have h4R : 0 < 4 * R := by positivity
  have harg_lo : 0 ≤ x i / (4 * R) + 1 / 4 := by
    have h1 : -(1 / 4 : ℝ) ≤ x i / (4 * R) := by
      rw [le_div_iff₀ h4R]
      linarith
    linarith
  have harg_hi : x i / (4 * R) + 1 / 4 ≤ 1 / 2 := by
    have h2 : x i / (4 * R) ≤ 1 / 4 := by
      rw [div_le_iff₀ h4R]
      linarith
    linarith
  have habs : |x i / (4 * R) + 1 / 4| ≤ |(1 : ℝ)| / 2 := by
    rw [abs_of_nonneg harg_lo, abs_one]
    exact harg_hi
  rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr habs,
    abs_of_nonneg harg_lo]
  field_simp
  ring

/-- Global Euclidean norm bound `‖torusUnfoldVec d R u‖ ≤ √d * R` for `R > 0`. -/
theorem norm_torusUnfoldVec_le {d : ℕ} {R : ℝ} (hR : 0 < R) (u : UnitAddTorus (Fin d)) :
    ‖torusUnfoldVec d R u‖ ≤ Real.sqrt d * R := by
  have hsq : ‖torusUnfoldVec d R u‖ ^ 2 ≤ (Real.sqrt d * R) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc
      ∑ i : Fin d, (torusUnfoldVec d R u i) ^ 2
          ≤ ∑ _i : Fin d, R ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [torusUnfoldVec_apply]
            have hu_nonneg : 0 ≤ ‖u i‖ := norm_nonneg _
            have hu_half : ‖u i‖ ≤ 1 / 2 := by
              simpa using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := u i)
            exact sq_le_sq' (by nlinarith) (by nlinarith)
      _ = (d : ℝ) * R ^ 2 := by simp
  exact le_of_sq_le_sq hsq (by positivity)

/-- Global Lipschitz bound `LipschitzWith ⟨4 * R * √d, _⟩ (torusUnfoldVec d R)` for `R > 0`. -/
theorem lipschitzWith_torusUnfoldVec {d : ℕ} {R : ℝ} (hR : 0 < R) :
    LipschitzWith ⟨4 * R * Real.sqrt d, by positivity⟩ (torusUnfoldVec d R) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  have h4R_pos : 0 < 4 * R := by positivity
  have hsq : dist (torusUnfoldVec d R u) (torusUnfoldVec d R v) ^ 2 ≤
      ((4 * R * Real.sqrt d) * dist u v) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    calc
      ∑ i : Fin d, dist (torusUnfoldVec d R u i) (torusUnfoldVec d R v i) ^ 2
          ≤ ∑ _i : Fin d, (4 * R * dist u v) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [torusUnfoldVec_apply, torusUnfoldVec_apply, Real.dist_eq]
            have hdiff : |(4 * R * ‖u i‖ - R) - (4 * R * ‖v i‖ - R)| =
                4 * R * |‖u i‖ - ‖v i‖| := by
              rw [show (4 * R * ‖u i‖ - R) - (4 * R * ‖v i‖ - R) = 4 * R * (‖u i‖ - ‖v i‖) by ring,
                abs_mul, abs_of_pos h4R_pos]
            have hcoord : |‖u i‖ - ‖v i‖| ≤ dist u v :=
              (abs_norm_sub_norm_le (u i) (v i)).trans
                ((dist_eq_norm (u i) (v i)).symm ▸ dist_le_pi_dist u v i)
            have hle : |(4 * R * ‖u i‖ - R) - (4 * R * ‖v i‖ - R)| ≤ 4 * R * dist u v := by
              rw [hdiff]
              exact mul_le_mul_of_nonneg_left hcoord h4R_pos.le
            exact sq_le_sq' (by linarith [abs_nonneg ((4 * R * ‖u i‖ - R) - (4 * R * ‖v i‖ - R))])
              hle
      _ = (d : ℝ) * (4 * R * dist u v) ^ 2 := by simp
      _ = (Real.sqrt d) ^ 2 * (4 * R * dist u v) ^ 2 := by
            congr 1
            exact (Real.sq_sqrt (Nat.cast_nonneg d)).symm
      _ = ((4 * R * Real.sqrt d) * dist u v) ^ 2 := by ring
  exact le_of_sq_le_sq hsq
    (mul_nonneg (mul_nonneg h4R_pos.le (Real.sqrt_nonneg d)) dist_nonneg)

/-- Punctured integer hypercube `([-M, M] ∩ ℤ)^d \ {0}` of nonzero Fourier frequency modes. -/
@[expose] def torusLatticeBox (d M : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) M).erase 0

/-- Definitional unfolding of `MeasureTheory.torusLatticeBox`. -/
theorem torusLatticeBox_def (d M : ℕ) :
    torusLatticeBox d M = (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) M).erase 0 :=
  rfl

/-- Zero frequency `0 : Fin d → ℤ` never belongs to `torusLatticeBox d M`. -/
@[simp]
theorem zero_notMem_torusLatticeBox (d M : ℕ) : (0 : Fin d → ℤ) ∉ torusLatticeBox d M :=
  Finset.notMem_erase 0 _

/-- Euclidean `ℓ²` norm `√(∑ i, (k i)²)` of an integer multi-index `k : Fin d → ℤ`. -/
@[expose] def torusLatticeNorm (d : ℕ) (k : Fin d → ℤ) : ℝ :=
  Real.sqrt (∑ i : Fin d, (k i : ℝ) ^ 2)

/-- Definitional unfolding of `MeasureTheory.torusLatticeNorm`. -/
theorem torusLatticeNorm_def (d : ℕ) (k : Fin d → ℤ) :
    torusLatticeNorm d k = Real.sqrt (∑ i : Fin d, (k i : ℝ) ^ 2) :=
  rfl

/-- `torusLatticeNorm` vanishes at `0`. -/
@[simp, grind =]
theorem torusLatticeNorm_zero (d : ℕ) : torusLatticeNorm d 0 = 0 := by
  simp [torusLatticeNorm]

/-- `torusLatticeNorm` is invariant under negation `k ↦ -k`. -/
@[simp, grind =]
theorem torusLatticeNorm_neg (d : ℕ) (k : Fin d → ℤ) :
    torusLatticeNorm d (-k) = torusLatticeNorm d k := by
  simp [torusLatticeNorm]

/-- Normalized unit direction `(torusLatticeNorm d k)⁻¹ • k` in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def torusLatticeDir (d : ℕ) (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  (torusLatticeNorm d k)⁻¹ • WithLp.toLp 2 fun i : Fin d ↦ (k i : ℝ)

/-- Definitional unfolding of `MeasureTheory.torusLatticeDir`. -/
theorem torusLatticeDir_def (d : ℕ) (k : Fin d → ℤ) :
    torusLatticeDir d k = (torusLatticeNorm d k)⁻¹ • WithLp.toLp 2 fun i : Fin d ↦ (k i : ℝ) :=
  rfl

/-- `torusLatticeDir` vanishes at `0` (by `0⁻¹ = 0`). -/
@[simp, grind =]
theorem torusLatticeDir_zero (d : ℕ) : torusLatticeDir d 0 = 0 := by
  ext i
  simp [torusLatticeDir]

/-- `torusLatticeDir` is odd in the multi-index `k`. -/
@[simp, grind =]
theorem torusLatticeDir_neg (d : ℕ) (k : Fin d → ℤ) :
    torusLatticeDir d (-k) = -torusLatticeDir d k := by
  ext i
  simp [torusLatticeDir]

private lemma torusLatticeNorm_pos_of_ne_zero {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) :
    0 < torusLatticeNorm d k := by
  rw [torusLatticeNorm_def, Real.sqrt_pos]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hk
  have hi₀_pos : 0 < (k i₀ : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hi₀)
  exact lt_of_lt_of_le hi₀_pos
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg (k i : ℝ)) (Finset.mem_univ i₀))

/-- Every nonzero lattice vector `k ∈ torusLatticeBox d M` normalizes to the unit sphere
`Metric.sphere 0 1` in `EuclideanSpace ℝ (Fin d)`. -/
theorem torusLatticeDir_mem_sphere {d M : ℕ} {k : Fin d → ℤ} (hk : k ∈ torusLatticeBox d M) :
    torusLatticeDir d k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  rw [mem_sphere_zero_iff_norm, torusLatticeDir_def, norm_smul, Real.norm_eq_abs, abs_inv]
  have hnorm_vec : ‖WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))‖ = torusLatticeNorm d k := by
    rw [EuclideanSpace.norm_eq, torusLatticeNorm_def]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Real.norm_eq_abs, sq_abs]
  have hpos : 0 < torusLatticeNorm d k :=
    torusLatticeNorm_pos_of_ne_zero (Finset.ne_of_mem_erase hk)
  rw [hnorm_vec, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']

end TorusFolding

section QuantitativeComparison

private lemma continuous_torusFoldVec (d : ℕ) (R : ℝ) : Continuous (torusFoldVec d R) := by
  refine continuous_pi fun i ↦ continuous_quotient_mk'.comp ?_
  exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).div_const (4 * R)).add continuous_const

private lemma lipschitzWith_inner_of_mem_sphere {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    LipschitzWith 1 fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪θ, x⟫_ℝ := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, ← inner_sub_right]
  have hθ_norm : ‖θ‖ = 1 := mem_sphere_zero_iff_norm.mp hθ
  calc
    |⟪θ, x - y⟫_ℝ| ≤ ‖θ‖ * ‖x - y‖ := abs_real_inner_le_norm θ (x - y)
    _ = ‖x - y‖ := by rw [hθ_norm, one_mul]

private lemma dist_unitAddTorus_le_one {d : ℕ} (u v : UnitAddTorus (Fin d)) :
    dist u v ≤ 1 := by
  rw [dist_pi_le_iff zero_le_one]
  intro i
  rw [dist_eq_norm]
  exact (AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := u i - v i)).trans (by norm_num)

private lemma dist_unitAddTorus_le_rpow_half {d : ℕ} (u v : UnitAddTorus (Fin d)) :
    dist u v ≤ dist u v ^ ((1 : ℝ) / 2) := by
  rw [← Real.sqrt_eq_rpow]
  calc
    dist u v = Real.sqrt (dist u v) * Real.sqrt (dist u v) :=
      (Real.mul_self_sqrt dist_nonneg).symm
    _ ≤ 1 * Real.sqrt (dist u v) :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr (dist_unitAddTorus_le_one u v))
        (Real.sqrt_nonneg _)
    _ = Real.sqrt (dist u v) := one_mul _

private lemma sqrt_natCast_mul_natCast (d : ℕ) :
    Real.sqrt d * (d : ℝ) = (d : ℝ) ^ ((3 : ℝ) / 2) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    rw [Real.sqrt_eq_rpow]
    conv_lhs =>
      rhs
      rw [← Real.rpow_one (d : ℝ)]
    rw [← Real.rpow_add hd_pos]
    norm_num

private lemma mFourier_zero_eq_one {d : ℕ} (u : UnitAddTorus (Fin d)) :
    UnitAddTorus.mFourier (0 : Fin d → ℤ) u = 1 := by
  simp [UnitAddTorus.mFourier]

private lemma norm_cexp_I_mul_ofReal_sub_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have h := TauCeti.norm_fourier_coe_sub_le (T := 2 * Real.pi) 1 a b
  simp only [fourier_coe_apply, Int.cast_one, mul_one] at h
  have hdiv (x : ℝ) : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) / (2 * (Real.pi : ℂ)) =
      Complex.I * (x : ℂ) := by
    field_simp [hpi]
  have hfreq : (2 * (Real.pi : ℂ) * Complex.I / (2 * (Real.pi : ℂ))) = Complex.I := by
    field_simp [hpi]
  simpa [hdiv, hfreq] using h

private lemma mFourier_torusFoldVec_eq {d : ℕ} {R : ℝ} (hR : 0 < R)
    {k : Fin d → ℤ} (hk : k ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    UnitAddTorus.mFourier k (torusFoldVec d R x) =
      Complex.exp (Complex.I * (Real.pi / 2 * ∑ i : Fin d, (k i : ℂ))) *
        Complex.exp (Complex.I *
          ((Real.pi * torusLatticeNorm d k / (2 * R) * ⟪torusLatticeDir d k, x⟫_ℝ : ℝ) : ℂ)) := by
  rw [torusFoldVec_def]
  have hcoe := TauCeti.UnitAddTorus.mFourier_coe_apply k (fun i : Fin d ↦ x i / (4 * R) + 1 / 4)
  simp only [torusFoldCoord] at hcoe ⊢
  rw [hcoe, ← Complex.exp_add]
  refine congrArg Complex.exp ?_
  have hinner : torusLatticeNorm d k * ⟪torusLatticeDir d k, x⟫_ℝ =
      ∑ i : Fin d, (k i : ℝ) * x i := by
    rw [torusLatticeDir_def, inner_smul_left, starRingEnd_apply, star_trivial,
      ← mul_assoc, mul_inv_cancel₀ (torusLatticeNorm_pos_of_ne_zero hk).ne', one_mul,
      PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    simp [mul_comm]
  have hexp_real :
      (Real.pi * torusLatticeNorm d k / (2 * R) * ⟪torusLatticeDir d k, x⟫_ℝ : ℝ) =
        Real.pi / (2 * R) * ∑ i : Fin d, (k i : ℝ) * x i := by
    rw [← hinner]
    ring
  rw [hexp_real]
  push_cast
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  field_simp [hR_ne]
  ring

private lemma norm_mFourierCoeff_le_of_forall_norm_le {d : ℕ}
    (F : C(UnitAddTorus (Fin d), ℂ)) {C : ℝ} (hC : ∀ u, ‖F u‖ ≤ C) (k : Fin d → ℤ) :
    ‖UnitAddTorus.mFourierCoeff F k‖ ≤ C := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hint : Integrable (fun _ : UnitAddTorus (Fin d) ↦ C) := integrable_const C
  have hnorm_int :
      Integrable (fun z : UnitAddTorus (Fin d) ↦ ‖UnitAddTorus.mFourier (-k) z • F z‖) :=
    (((UnitAddTorus.mFourier (-k)).continuous.smul
      F.continuous).norm).integrable_of_hasCompactSupport (.of_compactSpace _)
  calc
    ‖∫ z : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-k) z • F z‖
        ≤ ∫ z : UnitAddTorus (Fin d), ‖UnitAddTorus.mFourier (-k) z • F z‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ _ : UnitAddTorus (Fin d), C := by
          refine integral_mono hnorm_int hint fun z ↦ ?_
          rw [norm_smul, UnitAddTorus.norm_mFourier_apply, one_mul]
          exact hC z
    _ = C := by
          have hprob : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) := by
            rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
            infer_instance
          simp

/-- Bound the `L¹(ρ)` approximation error between a `1`-Lipschitz potential `f` (anchored at `0`)
and the real part of its Fejér-convolved folded lifting `g` in terms of the uniform Fejér bias on
`closedBall 0 R` and the `(1 + √d)`-weighted radial tail outside `closedBall 0 R`. -/
private lemma abs_integral_sub_fejerFolded_le {d : ℕ} {R fejerErr : ℝ} (hR : 0 < R)
    (hfejer_nonneg : 0 ≤ fejerErr) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : C(UnitAddTorus (Fin d), ℂ)} (hF_eq : ∀ u, F u = (f (torusUnfoldVec d R u) : ℂ))
    {N : Fin d → ℕ}
    (hf_abs_le : ∀ x, |f x| ≤ ‖x‖)
    (hfejer_bound : ∀ u, ‖PaperLib.UnitAddTorus.mFejerConv N F u - F u‖ ≤ fejerErr)
    (hF_bound : ∀ u, ‖F u‖ ≤ Real.sqrt d * R)
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    (hf_ρ : Integrable f ρ) (hn_ρ : Integrable (fun x ↦ ‖x‖) ρ) :
    let g : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ (PaperLib.UnitAddTorus.mFejerConv N F (torusFoldVec d R x)).re
    |∫ x, (f x - g x) ∂ρ| ≤
      fejerErr + (1 + Real.sqrt d) * ∫ x in (Metric.closedBall 0 R)ᶜ, ‖x‖ ∂ρ := by
  intro g
  let B_R : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 R
  have hg_cont : Continuous g :=
    Complex.continuous_re.comp
      ((PaperLib.UnitAddTorus.continuous_mFejerConv N F).comp (continuous_torusFoldVec d R))
  have hg_abs_le (x : EuclideanSpace ℝ (Fin d)) : |g x| ≤ Real.sqrt d * R :=
    (Complex.abs_re_le_norm _).trans
      (PaperLib.UnitAddTorus.norm_mFejerConv_le_of_forall_norm_le hF_bound N _)
  have hg_ρ : Integrable g ρ :=
    .of_bound hg_cont.aestronglyMeasurable (Real.sqrt d * R) (.of_forall hg_abs_le)
  have hdiff_int : Integrable (fun x ↦ f x - g x) ρ := hf_ρ.sub hg_ρ
  calc
    |∫ x, (f x - g x) ∂ρ|
        ≤ ∫ x, |f x - g x| ∂ρ := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x ↦ f x - g x)
    _ = (∫ x in B_R, |f x - g x| ∂ρ) + (∫ x in B_Rᶜ, |f x - g x| ∂ρ) :=
          (integral_add_compl measurableSet_closedBall hdiff_int.norm).symm
    _ ≤ fejerErr + (1 + Real.sqrt d) * ∫ x in B_Rᶜ, ‖x‖ ∂ρ := by
          refine add_le_add ?_ ?_
          · calc
              ∫ x in B_R, |f x - g x| ∂ρ
                  ≤ ∫ _ in B_R, fejerErr ∂ρ := by
                    refine setIntegral_mono_on hdiff_int.norm.integrableOn
                      (integrable_const _).integrableOn measurableSet_closedBall fun x hx ↦ ?_
                    have hnorm_le : ‖x‖ ≤ R := by simpa [B_R] using hx
                    have hunfold : f x = (F (torusFoldVec d R x)).re := by
                      rw [hF_eq, torusUnfoldVec_torusFoldVec_eq_of_norm_le hR hnorm_le,
                        Complex.ofReal_re]
                    rw [hunfold, show g x =
                        (PaperLib.UnitAddTorus.mFejerConv N F (torusFoldVec d R x)).re from rfl,
                      ← Complex.sub_re]
                    exact (Complex.abs_re_le_norm _).trans
                      ((norm_sub_rev _ _).trans_le (hfejer_bound _))
              _ = ρ.real B_R * fejerErr := by simp [smul_eq_mul]
              _ ≤ 1 * fejerErr := by
                    have hle1 : ρ.real B_R ≤ 1 := by
                      rw [Measure.real]
                      exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq
                        ENNReal.toReal_one
                    exact mul_le_mul_of_nonneg_right hle1 hfejer_nonneg
              _ = fejerErr := one_mul _
          · rw [← integral_const_mul]
            refine setIntegral_mono_on hdiff_int.norm.integrableOn
              (hn_ρ.const_mul _).integrableOn measurableSet_closedBall.compl fun x hx ↦ ?_
            have hR_lt : R < ‖x‖ := by
              have hnot : ¬ ‖x‖ ≤ R := by simpa [B_R] using hx
              exact lt_of_not_ge hnot
            calc
              |f x - g x| ≤ |f x| + |g x| := abs_sub _ _
              _ ≤ ‖x‖ + Real.sqrt d * R := add_le_add (hf_abs_le x) (hg_abs_le x)
              _ ≤ ‖x‖ + Real.sqrt d * ‖x‖ :=
                    add_le_add_right (mul_le_mul_of_nonneg_left hR_lt.le (Real.sqrt_nonneg d)) _
              _ = (1 + Real.sqrt d) * ‖x‖ := by ring

/-- Expand the integral difference of a Fejér-convolved folded function against two probability
measures into the punctured Fourier sum over `torusLatticeBox d M`, cancelling the `k = 0` mode. -/
private lemma integral_sub_fejerFolded_eq_sum {d M : ℕ} {R : ℝ}
    (F : C(UnitAddTorus (Fin d), ℂ)) (hF_bound : ∀ u, ‖F u‖ ≤ Real.sqrt d * R)
    (μ η : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure η] :
    let N : Fin d → ℕ := fun _ ↦ M
    let g : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ (PaperLib.UnitAddTorus.mFejerConv N F (torusFoldVec d R x)).re
    let modeTerm : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℝ := fun k x ↦
      ((PaperLib.UnitAddTorus.mBartlettWeight N k : ℂ) * UnitAddTorus.mFourierCoeff F k *
        UnitAddTorus.mFourier k (torusFoldVec d R x)).re
    ∫ x, g x ∂μ - ∫ x, g x ∂η =
      ∑ k ∈ torusLatticeBox d M, (∫ x, modeTerm k x ∂μ - ∫ x, modeTerm k x ∂η) := by
  intro N g modeTerm
  let S_box : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) M
  have h0_mem : (0 : Fin d → ℤ) ∈ S_box := by
    rw [Fintype.mem_piFinset]
    intro _
    rw [Finset.mem_Icc]
    exact ⟨Int.neg_nonpos_of_nonneg (Nat.cast_nonneg M), Nat.cast_nonneg M⟩
  have hF_int : Integrable (F : UnitAddTorus (Fin d) → ℂ) :=
    F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hg_eq_sum (x : EuclideanSpace ℝ (Fin d)) :
      g x = (∑ k ∈ torusLatticeBox d M, modeTerm k x) + modeTerm 0 x := by
    change (PaperLib.UnitAddTorus.mFejerConv N F (torusFoldVec d R x)).re = _
    rw [PaperLib.UnitAddTorus.mFejerConv_eq_sum_mBartlettWeight_mFourierCoeff hF_int N
        (torusFoldVec d R x),
      Complex.re_sum, ← Finset.sum_erase_add S_box _ h0_mem]
    rfl
  have hmode_cont (k : Fin d → ℤ) : Continuous (modeTerm k) :=
    Complex.continuous_re.comp
      (continuous_const.mul
        ((UnitAddTorus.mFourier k).continuous.comp (continuous_torusFoldVec d R)))
  have hmode_bound (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
      |modeTerm k x| ≤ Real.sqrt d * R := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (PaperLib.UnitAddTorus.mBartlettWeight_nonneg N k),
      UnitAddTorus.norm_mFourier_apply, mul_one]
    calc
      PaperLib.UnitAddTorus.mBartlettWeight N k * ‖UnitAddTorus.mFourierCoeff F k‖
          ≤ 1 * (Real.sqrt d * R) :=
            mul_le_mul (PaperLib.UnitAddTorus.mBartlettWeight_le_one N k)
              (norm_mFourierCoeff_le_of_forall_norm_le F hF_bound k) (norm_nonneg _) zero_le_one
      _ = Real.sqrt d * R := one_mul _
  have hmode_int (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
      (k : Fin d → ℤ) : Integrable (modeTerm k) ρ :=
    .of_bound (hmode_cont k).aestronglyMeasurable (Real.sqrt d * R) (.of_forall (hmode_bound k))
  let c₀ : ℝ :=
    ((PaperLib.UnitAddTorus.mBartlettWeight N 0 : ℂ) * UnitAddTorus.mFourierCoeff F 0).re
  have hc₀ (x : EuclideanSpace ℝ (Fin d)) : modeTerm 0 x = c₀ := by
    simp [modeTerm, c₀, mFourier_zero_eq_one]
  have hint_eq (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ] :
      ∫ x, g x ∂ρ = (∑ k ∈ torusLatticeBox d M, ∫ x, modeTerm k x ∂ρ) + c₀ := by
    simp_rw [hg_eq_sum, hc₀]
    rw [integral_add (integrable_finsetSum _ fun k _ ↦ hmode_int ρ k) (integrable_const c₀),
      integral_finsetSum _ fun k _ ↦ hmode_int ρ k]
    simp
  rw [hint_eq μ, hint_eq η, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]

/-- Bound the integral difference of a single nonzero folded Fourier mode `k ∈ torusLatticeBox d M`
by the corresponding one-dimensional projected `W₁` distance along `torusLatticeDir d k`. -/
private lemma integral_fejerMode_sub_le_sliced {d M : ℕ} {R : ℝ} (hR : 0 < R)
    (F : C(UnitAddTorus (Fin d), ℂ)) (hF_bound : ∀ u, ‖F u‖ ≤ Real.sqrt d * R)
    (μ η : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hη : TauCeti.HasFiniteMoment 1 η)
    {k : Fin d → ℤ} (hk : k ∈ torusLatticeBox d M) :
    let N : Fin d → ℕ := fun _ ↦ M
    let modeTerm : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      ((PaperLib.UnitAddTorus.mBartlettWeight N k : ℂ) * UnitAddTorus.mFourierCoeff F k *
        UnitAddTorus.mFourier k (torusFoldVec d R x)).re
    ∫ x, modeTerm x ∂μ - ∫ x, modeTerm x ∂η ≤
      Real.pi * Real.sqrt d * torusLatticeNorm d k *
        (TauCeti.wassersteinEDist 1
          (μ.map fun x ↦ ⟪torusLatticeDir d k, x⟫_ℝ)
          (η.map fun x ↦ ⟪torusLatticeDir d k, x⟫_ℝ)).toReal := by
  intro N modeTerm
  have hk0 : k ≠ 0 := Finset.ne_of_mem_erase hk
  let θ : EuclideanSpace ℝ (Fin d) := torusLatticeDir d k
  let z_k : ℂ := (PaperLib.UnitAddTorus.mBartlettWeight N k : ℂ) * UnitAddTorus.mFourierCoeff F k *
    Complex.exp (Complex.I * (Real.pi / 2 * ∑ i : Fin d, (k i : ℂ)))
  have hz_k : ‖z_k‖ ≤ Real.sqrt d * R := by
    have hexp_norm : ‖Complex.exp (Complex.I * (Real.pi / 2 * ∑ i : Fin d, (k i : ℂ)))‖ = 1 := by
      have harg : Complex.I * (Real.pi / 2 * ∑ i : Fin d, (k i : ℂ)) =
          ((Real.pi / 2 * ∑ i : Fin d, (k i : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, hexp_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (PaperLib.UnitAddTorus.mBartlettWeight_nonneg N k)]
    calc
      PaperLib.UnitAddTorus.mBartlettWeight N k * ‖UnitAddTorus.mFourierCoeff F k‖
          ≤ 1 * (Real.sqrt d * R) :=
            mul_le_mul (PaperLib.UnitAddTorus.mBartlettWeight_le_one N k)
              (norm_mFourierCoeff_le_of_forall_norm_le F hF_bound k) (norm_nonneg _) zero_le_one
      _ = Real.sqrt d * R := one_mul _
  let ω_k : ℝ := Real.pi * torusLatticeNorm d k / (2 * R)
  have hω_nonneg : 0 ≤ ω_k :=
    div_nonneg (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _)) (by positivity)
  let ψ_k : ℝ → ℝ := fun t ↦ (z_k * Complex.exp (Complex.I * ((ω_k * t : ℝ) : ℂ))).re
  have hmode_comp (x : EuclideanSpace ℝ (Fin d)) : modeTerm x = ψ_k ⟪θ, x⟫_ℝ := by
    simp only [modeTerm, ψ_k, z_k, ω_k, θ]
    rw [mFourier_torusFoldVec_eq hR hk0 x]
    simp only [mul_assoc]
  let L_k : ℝ≥0 := ⟨Real.pi * Real.sqrt d * torusLatticeNorm d k,
    mul_nonneg (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg d)) (Real.sqrt_nonneg _)⟩
  have hL_pos : 0 < (L_k : ℝ) := by
    have hd_pos : 0 < d := by
      by_contra hd0
      have hd_eq : d = 0 := Nat.eq_zero_of_not_pos hd0
      subst hd_eq
      exact hk0 (Subsingleton.elim k 0)
    have htn_pos : 0 < torusLatticeNorm d k := torusLatticeNorm_pos_of_ne_zero hk0
    exact mul_pos (mul_pos Real.pi_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos))) htn_pos
  have hψ_lip : LipschitzWith L_k ψ_k := by
    refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    calc
      |ψ_k t₁ - ψ_k t₂|
          = |(z_k * (Complex.exp (Complex.I * ((ω_k * t₁ : ℝ) : ℂ)) -
              Complex.exp (Complex.I * ((ω_k * t₂ : ℝ) : ℂ)))).re| := by
            simp [ψ_k, mul_sub]
      _ ≤ ‖z_k‖ * ‖Complex.exp (Complex.I * ((ω_k * t₁ : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((ω_k * t₂ : ℝ) : ℂ))‖ :=
            (Complex.abs_re_le_norm _).trans_eq (norm_mul _ _)
      _ ≤ (Real.sqrt d * R) * |ω_k * t₁ - ω_k * t₂| :=
            mul_le_mul hz_k (norm_cexp_I_mul_ofReal_sub_le _ _) (norm_nonneg _) (by positivity)
      _ = (Real.pi * Real.sqrt d * torusLatticeNorm d k / 2) * |t₁ - t₂| := by
            rw [← mul_sub, abs_mul, abs_of_nonneg hω_nonneg]
            simp only [ω_k]
            have hR_ne : R ≠ 0 := hR.ne'
            field_simp [hR_ne]
      _ ≤ (L_k : ℝ) * |t₁ - t₂| :=
            mul_le_mul_of_nonneg_right (half_le_self L_k.coe_nonneg) (abs_nonneg _)
  have hψ_cont : Continuous ψ_k := hψ_lip.continuous
  have hψ_bound (t : ℝ) : |ψ_k t| ≤ Real.sqrt d * R := by
    refine (Complex.abs_re_le_norm _).trans ?_
    have hexp1 : ‖Complex.exp (Complex.I * ((ω_k * t : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hexp1, mul_one]
    exact hz_k
  have hθ_meas : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪θ, x⟫_ℝ :=
    (continuous_const.inner continuous_id).measurable
  have hθ_lip : LipschitzWith 1 fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪θ, x⟫_ℝ :=
    lipschitzWith_inner_of_mem_sphere (torusLatticeDir_mem_sphere hk)
  have hprob_μ : IsProbabilityMeasure (μ.map fun x ↦ ⟪θ, x⟫_ℝ) :=
    (Measure.isProbabilityMeasure_map_iff hθ_meas.aemeasurable).2 inferInstance
  have hprob_η : IsProbabilityMeasure (η.map fun x ↦ ⟪θ, x⟫_ℝ) :=
    (Measure.isProbabilityMeasure_map_iff hθ_meas.aemeasurable).2 inferInstance
  have hψ_int_μ : Integrable ψ_k (μ.map fun x ↦ ⟪θ, x⟫_ℝ) :=
    .of_bound hψ_cont.aestronglyMeasurable (Real.sqrt d * R) (.of_forall hψ_bound)
  have hψ_int_η : Integrable ψ_k (η.map fun x ↦ ⟪θ, x⟫_ℝ) :=
    .of_bound hψ_cont.aestronglyMeasurable (Real.sqrt d * R) (.of_forall hψ_bound)
  have hscaled_lip : LipschitzWith 1 fun t : ℝ ↦ (L_k : ℝ)⁻¹ * ψ_k t := by
    refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.mpr hL_pos)]
    have h := LipschitzWith.dist_le_mul hψ_lip t₁ t₂
    rw [Real.dist_eq, Real.dist_eq] at h
    rw [inv_mul_le_iff₀ hL_pos]
    exact h
  have hkr := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
    hscaled_lip (hψ_int_μ.const_mul _) (hψ_int_η.const_mul _)
  have hfin_μ : TauCeti.HasFiniteMoment 1 (μ.map fun x ↦ ⟪θ, x⟫_ℝ) :=
    hμ.map (fun _ ↦ measurable_edist_right) hθ_meas hθ_lip
  have hfin_η : TauCeti.HasFiniteMoment 1 (η.map fun x ↦ ⟪θ, x⟫_ℝ) :=
    hη.map (fun _ ↦ measurable_edist_right) hθ_meas hθ_lip
  have hne_top :
      TauCeti.wassersteinEDist 1 (μ.map fun x ↦ ⟪θ, x⟫_ℝ) (η.map fun x ↦ ⟪θ, x⟫_ℝ) ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hfin_μ).mp hfin_η
  have hkr' : ENNReal.ofReal
      ((L_k : ℝ)⁻¹ * (∫ t, ψ_k t ∂(μ.map fun x ↦ ⟪θ, x⟫_ℝ) -
        ∫ t, ψ_k t ∂(η.map fun x ↦ ⟪θ, x⟫_ℝ))) ≤
      TauCeti.wassersteinEDist 1 (μ.map fun x ↦ ⟪θ, x⟫_ℝ) (η.map fun x ↦ ⟪θ, x⟫_ℝ) := by
    simpa only [integral_const_mul, mul_sub] using hkr
  have htoReal :
      (L_k : ℝ)⁻¹ * (∫ t, ψ_k t ∂(μ.map fun x ↦ ⟪θ, x⟫_ℝ) -
        ∫ t, ψ_k t ∂(η.map fun x ↦ ⟪θ, x⟫_ℝ)) ≤
        (TauCeti.wassersteinEDist 1
          (μ.map fun x ↦ ⟪θ, x⟫_ℝ) (η.map fun x ↦ ⟪θ, x⟫_ℝ)).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hkr'
  have hmap_μ : ∫ x, modeTerm x ∂μ = ∫ t, ψ_k t ∂(μ.map fun x ↦ ⟪θ, x⟫_ℝ) := by
    simp_rw [hmode_comp]
    exact (integral_map hθ_meas.aemeasurable hψ_cont.aestronglyMeasurable).symm
  have hmap_η : ∫ x, modeTerm x ∂η = ∫ t, ψ_k t ∂(η.map fun x ↦ ⟪θ, x⟫_ℝ) := by
    simp_rw [hmode_comp]
    exact (integral_map hθ_meas.aemeasurable hψ_cont.aestronglyMeasurable).symm
  rw [hmap_μ, hmap_η]
  change _ ≤ (L_k : ℝ) * _
  exact (inv_mul_le_iff₀ hL_pos).mp htoReal

/-- **Deterministic quantitative sliced-to-ambient `W₁` bound**: for probability measures `μ, η`
on `EuclideanSpace ℝ (Fin d)` with finite first moments, any truncation radius `R > 0`, and any
integer frequency cutoff `M ≥ 1`, `(W₁(μ, η)).toReal` is bounded above by the `(1 + √d)`-weighted
radial first-moment tails outside `closedBall 0 R`, the multidimensional Fejér approximation error
`16 * R * d^(3/2) / √M`, and a finite weighted sum of `1`-Wasserstein distances along the normalized
lattice directions `torusLatticeDir d k` for `k ∈ torusLatticeBox d M`. -/
theorem toReal_wassersteinEDist_one_le_of_sliced {d : ℕ}
    (μ η : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hη : TauCeti.HasFiniteMoment 1 η)
    {R : ℝ} (hR : 0 < R) {M : ℕ} (hM : 1 ≤ M) :
    (TauCeti.wassersteinEDist 1 μ η).toReal ≤
      (1 + Real.sqrt d) *
        ((∫ x in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, ‖x‖ ∂μ) +
         (∫ x in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, ‖x‖ ∂η)) +
      16 * R * (d : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt M +
      ∑ k ∈ torusLatticeBox d M,
        Real.pi * Real.sqrt d * torusLatticeNorm d k *
          (TauCeti.wassersteinEDist 1
            (μ.map fun x ↦ ⟪torusLatticeDir d k, x⟫_ℝ)
            (η.map fun x ↦ ⟪torusLatticeDir d k, x⟫_ℝ)).toReal := by
  let B_R : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 R
  let bound : ℝ :=
    (1 + Real.sqrt d) *
      ((∫ x in B_Rᶜ, ‖x‖ ∂μ) + (∫ x in B_Rᶜ, ‖x‖ ∂η)) +
    16 * R * (d : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt M +
    ∑ k ∈ torusLatticeBox d M,
      Real.pi * Real.sqrt d * torusLatticeNorm d k *
        (TauCeti.wassersteinEDist 1
          (μ.map fun x ↦ ⟪torusLatticeDir d k, x⟫_ℝ)
          (η.map fun x ↦ ⟪torusLatticeDir d k, x⟫_ℝ)).toReal
  have hbound_nonneg : 0 ≤ bound := by
    refine add_nonneg
      (add_nonneg (mul_nonneg (by positivity) (add_nonneg ?_ ?_)) (by positivity)) ?_
    · exact setIntegral_nonneg measurableSet_closedBall.compl fun _ _ ↦ norm_nonneg _
    · exact setIntegral_nonneg measurableSet_closedBall.compl fun _ _ ↦ norm_nonneg _
    · exact Finset.sum_nonneg fun k _ ↦ mul_nonneg
        (mul_nonneg (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg d)) (Real.sqrt_nonneg _))
        ENNReal.toReal_nonneg
  -- Step 1: Reduce via Kantorovich–Rubinstein duality anchored at `0`
  refine ENNReal.toReal_le_of_le_ofReal hbound_nonneg ?_
  rw [TauCeti.wassersteinEDist_one_eq_iSup_apply_eq_zero hμ hη 0]
  refine iSup₂_le fun f hf ↦ iSup_le fun hf0 ↦ ENNReal.ofReal_le_ofReal ?_
  have hf_int_μ : Integrable f μ := hμ.integrable_of_lipschitzWith hf
  have hf_int_η : Integrable f η := hη.integrable_of_lipschitzWith hf
  have hf_abs_le (x : EuclideanSpace ℝ (Fin d)) : |f x| ≤ ‖x‖ := by
    have hdist := LipschitzWith.dist_le_mul hf x 0
    rw [hf0, Real.dist_eq, sub_zero, NNReal.coe_one, one_mul, dist_zero_right] at hdist
    exact hdist
  -- Step 2: Lift `f` to a `(1/2)`-Hölder function `F` on `UnitAddTorus (Fin d)` and apply Fejér
  let F : C(UnitAddTorus (Fin d), ℂ) :=
    ⟨fun u ↦ (f (torusUnfoldVec d R u) : ℂ),
      Complex.continuous_ofReal.comp
        (hf.continuous.comp (lipschitzWith_torusUnfoldVec hR).continuous)⟩
  have hF_bound (u : UnitAddTorus (Fin d)) : ‖F u‖ ≤ Real.sqrt d * R := by
    change ‖(f (torusUnfoldVec d R u) : ℂ)‖ ≤ Real.sqrt d * R
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (hf_abs_le _).trans (norm_torusUnfoldVec_le hR u)
  have hF_holder (u v : UnitAddTorus (Fin d)) :
      ‖F u - F v‖ ≤ (4 * R * Real.sqrt d) * dist u v ^ ((1 : ℝ) / 2) := by
    change ‖(f (torusUnfoldVec d R u) : ℂ) - (f (torusUnfoldVec d R v) : ℂ)‖ ≤ _
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Real.dist_eq]
    have h1 := LipschitzWith.dist_le_mul hf (torusUnfoldVec d R u) (torusUnfoldVec d R v)
    have h2 := LipschitzWith.dist_le_mul (lipschitzWith_torusUnfoldVec hR) u v
    simp only [NNReal.coe_one, one_mul] at h1 h2
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left
      (dist_unitAddTorus_le_rpow_half u v)
      (mul_nonneg (mul_nonneg (by norm_num) hR.le) (Real.sqrt_nonneg d))))
  let N : Fin d → ℕ := fun _ ↦ M
  let fejerErr : ℝ := 8 * R * (d : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt M
  have hfejer_nonneg : 0 ≤ fejerErr := by positivity
  have hfejer_bound (u : UnitAddTorus (Fin d)) :
      ‖PaperLib.UnitAddTorus.mFejerConv N F u - F u‖ ≤ fejerErr := by
    have hbias := PaperLib.UnitAddTorus.norm_mFejerConv_sub_le_of_dist_rpow_le
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (by positivity : 0 ≤ 4 * R * Real.sqrt d) hF_holder (fun _ ↦ hM) u
    refine hbias.trans_eq ?_
    have hconst : (3 - 2 * ((1 : ℝ) / 2)) / (2 * (1 - (1 : ℝ) / 2)) = 2 := by norm_num
    have hsum : (∑ _i : Fin d, ((M : ℝ)) ^ (-((1 : ℝ) / 2))) = (d : ℝ) / Real.sqrt M := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        Real.rpow_neg (Nat.cast_nonneg M), ← Real.sqrt_eq_rpow, div_eq_mul_inv]
    rw [hconst, hsum]
    calc
      4 * R * Real.sqrt d * 2 * ((d : ℝ) / Real.sqrt M)
          = 8 * R * (Real.sqrt d * (d : ℝ)) / Real.sqrt M := by ring
      _ = fejerErr := by rw [sqrt_natCast_mul_natCast]
  -- Step 3: Split `∫ f dμ - ∫ f dη` around the Fejér-folded surrogate `g`
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ (PaperLib.UnitAddTorus.mFejerConv N F (torusFoldVec d R x)).re
  have hg_cont : Continuous g :=
    Complex.continuous_re.comp
      ((PaperLib.UnitAddTorus.continuous_mFejerConv N F).comp (continuous_torusFoldVec d R))
  have hg_abs_le (x : EuclideanSpace ℝ (Fin d)) : |g x| ≤ Real.sqrt d * R :=
    (Complex.abs_re_le_norm _).trans
      (PaperLib.UnitAddTorus.norm_mFejerConv_le_of_forall_norm_le hF_bound N _)
  have hg_int_μ : Integrable g μ :=
    .of_bound hg_cont.aestronglyMeasurable (Real.sqrt d * R) (.of_forall hg_abs_le)
  have hg_int_η : Integrable g η :=
    .of_bound hg_cont.aestronglyMeasurable (Real.sqrt d * R) (.of_forall hg_abs_le)
  have hnorm_int_μ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) μ :=
    (memLp_one_iff_integrable.mp hμ.memLp_id).norm
  have hnorm_int_η : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) η :=
    (memLp_one_iff_integrable.mp hη.memLp_id).norm
  have hμ_part : ∫ x, (f x - g x) ∂μ ≤ fejerErr + (1 + Real.sqrt d) * ∫ x in B_Rᶜ, ‖x‖ ∂μ :=
    (le_abs_self _).trans (abs_integral_sub_fejerFolded_le hR hfejer_nonneg (fun _ ↦ rfl)
      hf_abs_le hfejer_bound hF_bound μ hf_int_μ hnorm_int_μ)
  have hη_part : ∫ x, (g x - f x) ∂η ≤ fejerErr + (1 + Real.sqrt d) * ∫ x in B_Rᶜ, ‖x‖ ∂η := by
    have hneg : ∫ x, (g x - f x) ∂η = -(∫ x, (f x - g x) ∂η) := by
      rw [← integral_neg]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      ring
    rw [hneg]
    exact (neg_le_abs _).trans (abs_integral_sub_fejerFolded_le hR hfejer_nonneg (fun _ ↦ rfl)
      hf_abs_le hfejer_bound hF_bound η hf_int_η hnorm_int_η)
  -- Step 4: Expand `∫ g dμ - ∫ g dη` into lattice Fourier modes and bound each mode by 1D `W₁`
  have hfourier_part : ∫ x, g x ∂μ - ∫ x, g x ∂η ≤ ∑ k ∈ torusLatticeBox d M,
      Real.pi * Real.sqrt d * torusLatticeNorm d k *
        (TauCeti.wassersteinEDist 1
          (μ.map fun x ↦ ⟪torusLatticeDir d k, x⟫_ℝ)
          (η.map fun x ↦ ⟪torusLatticeDir d k, x⟫_ℝ)).toReal := by
    rw [integral_sub_fejerFolded_eq_sum F hF_bound μ η]
    exact Finset.sum_le_sum fun k hk ↦
      integral_fejerMode_sub_le_sliced hR F hF_bound μ η hμ hη hk
  have hsplit : ∫ x, f x ∂μ - ∫ x, f x ∂η =
      (∫ x, (f x - g x) ∂μ) + (∫ x, g x ∂μ - ∫ x, g x ∂η) + (∫ x, (g x - f x) ∂η) := by
    rw [integral_sub hf_int_μ hg_int_μ, integral_sub hg_int_η hf_int_η]
    ring
  calc
    ∫ x, f x ∂μ - ∫ x, f x ∂η
        = (∫ x, (f x - g x) ∂μ) + (∫ x, g x ∂μ - ∫ x, g x ∂η) + (∫ x, (g x - f x) ∂η) := hsplit
    _ ≤ (fejerErr + (1 + Real.sqrt d) * ∫ x in B_Rᶜ, ‖x‖ ∂μ) +
          (∑ k ∈ torusLatticeBox d M, Real.pi * Real.sqrt d * torusLatticeNorm d k *
            (TauCeti.wassersteinEDist 1
              (μ.map fun x ↦ ⟪torusLatticeDir d k, x⟫_ℝ)
              (η.map fun x ↦ ⟪torusLatticeDir d k, x⟫_ℝ)).toReal) +
          (fejerErr + (1 + Real.sqrt d) * ∫ x in B_Rᶜ, ‖x‖ ∂η) :=
        add_le_add (add_le_add hμ_part hfourier_part) hη_part
    _ = bound := by
        simp only [bound, fejerErr]
        ring

/-- **Deterministic quantitative max-sliced-to-ambient `W₁` bound**: replacing each directional
`1`-Wasserstein distance by `maxSlicedWassersteinEDist 1 μ η` bounds `(W₁(μ, η)).toReal` in terms
of the radial tails, `16 * R * d^(3/2) / √M`, and `(maxSlicedWassersteinEDist 1 μ η).toReal`. -/
theorem toReal_wassersteinEDist_one_le_of_maxSliced {d : ℕ}
    (μ η : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hη : TauCeti.HasFiniteMoment 1 η)
    {R : ℝ} (hR : 0 < R) {M : ℕ} (hM : 1 ≤ M) :
    (TauCeti.wassersteinEDist 1 μ η).toReal ≤
      (1 + Real.sqrt d) *
        ((∫ x in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, ‖x‖ ∂μ) +
         (∫ x in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, ‖x‖ ∂η)) +
      16 * R * (d : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt M +
      (maxSlicedWassersteinEDist 1 μ η).toReal *
        ∑ k ∈ torusLatticeBox d M, Real.pi * Real.sqrt d * torusLatticeNorm d k := by
  refine (toReal_wassersteinEDist_one_le_of_sliced μ η hμ hη hR hM).trans ?_
  have hW_ne_top : TauCeti.wassersteinEDist 1 μ η ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hμ).mp hη
  have hmax_ne_top : maxSlicedWassersteinEDist 1 μ η ≠ ⊤ :=
    ne_top_of_le_ne_top hW_ne_top
      (maxSlicedWassersteinEDist_le_wassersteinEDist_of_isProbabilityMeasure 1 μ η)
  gcongr
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [mul_comm (maxSlicedWassersteinEDist 1 μ η).toReal]
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg d)) (Real.sqrt_nonneg _))
  refine ENNReal.toReal_mono hmax_ne_top ?_
  let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (torusLatticeDir d k)
  have hℓ_norm : ‖ℓ‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact (mem_sphere_zero_iff_norm.mp (torusLatticeDir_mem_sphere hk)).le
  have hℓ_apply : (⇑ℓ : EuclideanSpace ℝ (Fin d) → ℝ) = fun x ↦ ⟪torusLatticeDir d k, x⟫_ℝ :=
    funext fun _ ↦ InnerProductSpace.toDual_apply_apply
  simpa only [hℓ_apply] using le_maxSlicedWassersteinEDist (p := 1) (μ := μ) (ν := η) hℓ_norm

private lemma hasFiniteMoment_one_of_integrable_norm {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {ν : Measure E} [IsFiniteMeasure ν]
    (hν : Integrable (fun x : E ↦ ‖x‖) ν) : TauCeti.HasFiniteMoment 1 ν := by
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top one_ne_zero ENNReal.one_ne_top 0 ν]
  have heq : (∫⁻ y, edist (0 : E) y ^ (1 : ℝ≥0∞).toReal ∂ν) = ENNReal.ofReal (∫ x, ‖x‖ ∂ν) := by
    rw [← lintegral_eNorm_eq_ofReal_integral_norm hν]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.toReal_one, ENNReal.rpow_one, eDist_eq_eNorm_sub, zero_sub, eNorm_neg]
  rw [heq]
  exact ENNReal.ofReal_ne_top

private lemma toReal_wassersteinEDist_one_le_integral_norm_add
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] (ν₁ ν₂ : Measure E) [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] (h₁ : Integrable (fun x : E ↦ ‖x‖) ν₁)
    (h₂ : Integrable (fun x : E ↦ ‖x‖) ν₂) :
    (TauCeti.wassersteinEDist 1 ν₁ ν₂).toReal ≤ (∫ x, ‖x‖ ∂ν₁) + (∫ x, ‖x‖ ∂ν₂) := by
  have hprod : TauCeti.IsCoupling (ν₁.prod ν₂) ν₁ ν₂ := TauCeti.isCoupling_prod ν₁ ν₂
  have hW : TauCeti.wassersteinEDist 1 ν₁ ν₂ ≤
      ENNReal.ofReal ((∫ x, ‖x‖ ∂ν₁) + (∫ x, ‖x‖ ∂ν₂)) := by
    refine (TauCeti.wassersteinEDist_le hprod 1).trans ?_
    rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
    simp only [eNorm_eq_self]
    have htri : (∫⁻ z : E × E, edist z.1 z.2 ∂(ν₁.prod ν₂)) ≤
        ∫⁻ z : E × E, (‖z.1‖ₑ + ‖z.2‖ₑ) ∂(ν₁.prod ν₂) := by
      refine lintegral_mono fun z ↦ ?_
      calc
        edist z.1 z.2 ≤ edist z.1 0 + edist 0 z.2 := edist_triangle z.1 0 z.2
        _ = ‖z.1‖ₑ + ‖z.2‖ₑ := by simp [eDist_eq_eNorm_sub]
    have hm₁ : Measurable fun x : E ↦ ‖x‖ₑ := continuous_eNorm.measurable
    have hsum_int : ∫⁻ z : E × E, (‖z.1‖ₑ + ‖z.2‖ₑ) ∂(ν₁.prod ν₂) =
        (∫⁻ x, ‖x‖ₑ ∂ν₁) + (∫⁻ y, ‖y‖ₑ ∂ν₂) := by
      change ∫⁻ z : E × E, ((fun x : E ↦ ‖x‖ₑ) ∘ Prod.fst) z +
        ((fun y : E ↦ ‖y‖ₑ) ∘ Prod.snd) z ∂(ν₁.prod ν₂) = _
      rw [lintegral_add_left (hm₁.comp measurable_fst)]
      congr 1
      · rw [lintegral_prod_symm _ (hm₁.comp measurable_fst).aemeasurable]
        simp [measure_univ]
      · rw [lintegral_prod _ (hm₁.comp measurable_snd).aemeasurable]
        simp [measure_univ]
    refine htri.trans_eq ?_
    rw [hsum_int, lintegral_eNorm_eq_ofReal_integral_norm h₁,
      lintegral_eNorm_eq_ofReal_integral_norm h₂, ENNReal.ofReal_add
      (integral_nonneg fun _ ↦ norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact ENNReal.toReal_le_of_le_ofReal
    (add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _)) hW

private lemma integrable_setIntegral_compl_bind {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [NormedAddCommGroup E] {P : Measure Ω} {K : Ω → Measure E}
    (hK : Measurable K) {s : Set E} (hs : MeasurableSet s)
    (h_int : Integrable (fun x : E ↦ ‖x‖) (P.bind K)) :
    Integrable (fun ω ↦ ∫ x in sᶜ, ‖x‖ ∂(K ω)) P := by
  have hind : Integrable (sᶜ.indicator fun x : E ↦ ‖x‖) (P.bind K) := h_int.indicator hs.compl
  have heq : (fun ω ↦ ∫ x in sᶜ, ‖x‖ ∂(K ω)) =
      fun ω ↦ ∫ x, sᶜ.indicator (fun x : E ↦ ‖x‖) x ∂(K ω) :=
    funext fun ω ↦ (integral_indicator hs.compl).symm
  rw [heq]
  exact Measure.integrable_integral_bind hK hind

private lemma setIntegral_compl_bind {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [NormedAddCommGroup E] {P : Measure Ω} {K : Ω → Measure E} (hK : Measurable K)
    {s : Set E} (hs : MeasurableSet s) (h_int : Integrable (fun x : E ↦ ‖x‖) (P.bind K)) :
    ∫ ω, (∫ x in sᶜ, ‖x‖ ∂(K ω)) ∂P = ∫ x in sᶜ, ‖x‖ ∂(P.bind K) := by
  have hind : Integrable (sᶜ.indicator fun x : E ↦ ‖x‖) (P.bind K) := h_int.indicator hs.compl
  have heq : (fun ω ↦ ∫ x in sᶜ, ‖x‖ ∂(K ω)) =
      fun ω ↦ ∫ x, sᶜ.indicator (fun x : E ↦ ‖x‖) x ∂(K ω) :=
    funext fun ω ↦ (integral_indicator hs.compl).symm
  rw [heq, ← integral_indicator hs.compl]
  exact (Measure.integral_bind hK.aemeasurable hind).symm

private lemma integrable_toReal_wassersteinEDist_map_inner
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {μ η : Ω → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hμ_meas : Measurable μ) (hη_meas : Measurable η)
    (hμ_ae : ∀ᵐ ω ∂P, Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) (μ ω : Measure _))
    (hη_ae : ∀ᵐ ω ∂P, Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) (η ω : Measure _))
    (hW_int : Integrable (fun ω ↦ (TauCeti.wassersteinEDist 1
      (μ ω : Measure (EuclideanSpace ℝ (Fin d)))
      (η ω : Measure (EuclideanSpace ℝ (Fin d)))).toReal) P)
    {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Integrable (fun ω ↦ (TauCeti.wassersteinEDist 1
      ((μ ω : Measure (EuclideanSpace ℝ (Fin d))).map fun x ↦ ⟪θ, x⟫_ℝ)
      ((η ω : Measure (EuclideanSpace ℝ (Fin d))).map fun x ↦ ⟪θ, x⟫_ℝ)).toReal) P := by
  have hdir_cont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪θ, x⟫_ℝ :=
    continuous_const.inner continuous_id
  have hm_dir : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪θ, x⟫_ℝ := hdir_cont.measurable
  have hmap_μ : Measurable fun ω ↦ (μ ω).map fun x ↦ ⟪θ, x⟫_ℝ :=
    (ProbabilityMeasure.continuous_map hdir_cont).measurable.comp hμ_meas
  have hmap_η : Measurable fun ω ↦ (η ω).map fun x ↦ ⟪θ, x⟫_ℝ :=
    (ProbabilityMeasure.continuous_map hdir_cont).measurable.comp hη_meas
  have hmeas_w : Measurable fun ω ↦ (TauCeti.wassersteinEDist 1
      ((μ ω : Measure (EuclideanSpace ℝ (Fin d))).map fun x ↦ ⟪θ, x⟫_ℝ)
      ((η ω : Measure (EuclideanSpace ℝ (Fin d))).map fun x ↦ ⟪θ, x⟫_ℝ)).toReal :=
    ((TauCeti.measurable_wassersteinEDist 1).comp (hmap_μ.prodMk hmap_η)).ennreal_toReal
  refine hW_int.mono' hmeas_w.aestronglyMeasurable ?_
  filter_upwards [hμ_ae, hη_ae] with ω hωμ hωη
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have hW_fin : TauCeti.wassersteinEDist 1
      (μ ω : Measure (EuclideanSpace ℝ (Fin d)))
      (η ω : Measure (EuclideanSpace ℝ (Fin d))) ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist (hasFiniteMoment_one_of_integrable_norm hωμ)).mp
      (hasFiniteMoment_one_of_integrable_norm hωη)
  refine ENNReal.toReal_mono hW_fin ?_
  simpa only [ENNReal.coe_one, one_mul] using TauCeti.wassersteinEDist_map_le_mul (p := 1)
    measurable_edist hm_dir (lipschitzWith_inner_of_mem_sphere hθ)
    (μ ω : Measure (EuclideanSpace ℝ (Fin d))) (η ω : Measure (EuclideanSpace ℝ (Fin d)))

/-- **Sliced-to-ambient `W₁` convergence under uniform first-moment integrability**: on a
probability space `(Ω, P)`, if sequences
`μ, η : ℕ → Ω → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))` have `P`-integrable expected
first moments, uniformly integrable radial first-moment tails under the mixture laws `P.bind (μ n)`
and `P.bind (η n)`, and `∫ ω, (W₁(⟪θ, ·⟫_# μ_n(ω), ⟪θ, ·⟫_# η_n(ω))).toReal ∂P → 0` for every
unit vector `θ ∈ sphere 0 1`, then `∫ ω, (W₁(μ_n(ω), η_n(ω))).toReal ∂P → 0`. -/
theorem tendsto_integral_wassersteinEDist_one_of_sliced
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (d : ℕ) (μ η : ℕ → Ω → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hμ_meas : ∀ n, Measurable (μ n)) (hη_meas : ∀ n, Measurable (η n))
    (hμ_int : ∀ n, Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖)
      (P.bind fun ω ↦ (μ n ω : Measure (EuclideanSpace ℝ (Fin d)))))
    (hη_int : ∀ n, Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖)
      (P.bind fun ω ↦ (η n ω : Measure (EuclideanSpace ℝ (Fin d)))))
    (h_ui : ∀ ε > 0, ∃ R > 0, ∀ n,
      (∫ x in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, ‖x‖ ∂
        (P.bind fun ω ↦ (μ n ω : Measure (EuclideanSpace ℝ (Fin d))))) +
      (∫ x in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, ‖x‖ ∂
        (P.bind fun ω ↦ (η n ω : Measure (EuclideanSpace ℝ (Fin d))))) ≤ ε)
    (h_sliced : ∀ θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      Tendsto (fun n ↦ ∫ ω,
        (TauCeti.wassersteinEDist 1
          ((μ n ω).map (fun x ↦ ⟪θ, x⟫_ℝ) : Measure ℝ)
          ((η n ω).map (fun x ↦ ⟪θ, x⟫_ℝ) : Measure ℝ)).toReal ∂P)
        atTop (nhds 0)) :
    Tendsto (fun n ↦ ∫ ω,
      (TauCeti.wassersteinEDist 1
        (μ n ω : Measure (EuclideanSpace ℝ (Fin d)))
        (η n ω : Measure (EuclideanSpace ℝ (Fin d)))).toReal ∂P)
      atTop (nhds 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  let Kμ : ℕ → Ω → Measure E := fun n ω ↦ (μ n ω : Measure E)
  let Kη : ℕ → Ω → Measure E := fun n ω ↦ (η n ω : Measure E)
  have hKμ_meas : ∀ n, Measurable (Kμ n) := fun n ↦ measurable_subtype_coe.comp (hμ_meas n)
  have hKη_meas : ∀ n, Measurable (Kη n) := fun n ↦ measurable_subtype_coe.comp (hη_meas n)
  -- Step 1: Disintegrate the mixture first-moment bounds and establish `P`-integrability of `W₁`
  have hbind_μ (n : ℕ) :
      (∀ᵐ ω ∂P, Integrable (fun x : E ↦ ‖x‖) (Kμ n ω)) ∧
        Integrable (fun ω ↦ ∫ x : E, ‖x‖ ∂(Kμ n ω)) P := by
    have hb := (Measure.integrable_bind_iff (hKμ_meas n)
      continuous_norm.aestronglyMeasurable).mp (hμ_int n)
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hb
  have hbind_η (n : ℕ) :
      (∀ᵐ ω ∂P, Integrable (fun x : E ↦ ‖x‖) (Kη n ω)) ∧
        Integrable (fun ω ↦ ∫ x : E, ‖x‖ ∂(Kη n ω)) P := by
    have hb := (Measure.integrable_bind_iff (hKη_meas n)
      continuous_norm.aestronglyMeasurable).mp (hη_int n)
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hb
  have hW_meas (n : ℕ) :
      Measurable fun ω ↦ (TauCeti.wassersteinEDist 1 (Kμ n ω) (Kη n ω)).toReal :=
    ((TauCeti.measurable_wassersteinEDist 1).comp
      ((hμ_meas n).prodMk (hη_meas n))).ennreal_toReal
  have hW_int (n : ℕ) :
      Integrable (fun ω ↦ (TauCeti.wassersteinEDist 1 (Kμ n ω) (Kη n ω)).toReal) P := by
    refine ((hbind_μ n).2.add (hbind_η n).2).mono' (hW_meas n).aestronglyMeasurable ?_
    filter_upwards [(hbind_μ n).1, (hbind_η n).1] with ω hωμ hωη
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact toReal_wassersteinEDist_one_le_integral_norm_add (Kμ n ω) (Kη n ω) hωμ hωη
  -- Step 2: Given `ε > 0`, pick truncation radius `R`, Fejér cutoff `M`, and convergence index `N₀`
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R, hR, hR_ui⟩ := h_ui (ε / (3 * (1 + Real.sqrt d))) (by positivity)
  let B_R : Set E := Metric.closedBall 0 R
  let C_fejer : ℝ := 16 * R * (d : ℝ) ^ ((3 : ℝ) / 2)
  let M : ℕ := Nat.ceil ((3 * C_fejer / ε) ^ 2) + 1
  have hM : 1 ≤ M := Nat.le_add_left 1 _
  have hsqrtM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM)
  have hfejer_le : C_fejer / Real.sqrt M ≤ ε / 3 := by
    have hsq : (3 * C_fejer / ε) ^ 2 ≤ M :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have hle_sqrt : 3 * C_fejer / ε ≤ Real.sqrt M := by
      have h := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity)] at h
    have hle_div : C_fejer / (ε / 3) ≤ Real.sqrt M := by
      refine le_trans (le_of_eq ?_) hle_sqrt
      ring
    exact (div_le_comm₀ (by positivity) hsqrtM_pos).mp hle_div
  let dirTerm : ℕ → (Fin d → ℤ) → ℝ := fun n k ↦
    Real.pi * Real.sqrt d * torusLatticeNorm d k *
      ∫ ω, (TauCeti.wassersteinEDist 1
        ((Kμ n ω).map fun x ↦ ⟪torusLatticeDir d k, x⟫_ℝ)
        ((Kη n ω).map fun x ↦ ⟪torusLatticeDir d k, x⟫_ℝ)).toReal ∂P
  have hdir_tendsto (k : Fin d → ℤ) (hk : k ∈ torusLatticeBox d M) :
      Tendsto (fun n ↦ dirTerm n k) atTop (nhds 0) := by
    have hs := h_sliced (torusLatticeDir d k) (torusLatticeDir_mem_sphere hk)
    simpa only [dirTerm, Kμ, Kη, ProbabilityMeasure.toMeasure_map, mul_zero] using
      hs.const_mul (Real.pi * Real.sqrt d * torusLatticeNorm d k)
  have hsum_tendsto :
      Tendsto (fun n ↦ ∑ k ∈ torusLatticeBox d M, dirTerm n k) atTop (nhds 0) := by
    simpa using tendsto_finsetSum (torusLatticeBox d M) hdir_tendsto
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hsum_tendsto (ε / 3) (by positivity)
  -- Step 3: Integrate the deterministic sliced-to-ambient bound against `P` for `n ≥ N₀`
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have ha_nonneg : 0 ≤ ∫ ω, (TauCeti.wassersteinEDist 1 (Kμ n ω) (Kη n ω)).toReal ∂P :=
    integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ha_nonneg]
  have htail_μ_int : Integrable (fun ω ↦ ∫ x in B_Rᶜ, ‖x‖ ∂(Kμ n ω)) P :=
    integrable_setIntegral_compl_bind (hKμ_meas n) measurableSet_closedBall (hμ_int n)
  have htail_η_int : Integrable (fun ω ↦ ∫ x in B_Rᶜ, ‖x‖ ∂(Kη n ω)) P :=
    integrable_setIntegral_compl_bind (hKη_meas n) measurableSet_closedBall (hη_int n)
  have htail_μ_eq : ∫ ω, (∫ x in B_Rᶜ, ‖x‖ ∂(Kμ n ω)) ∂P =
      ∫ x in B_Rᶜ, ‖x‖ ∂(P.bind (Kμ n)) :=
    setIntegral_compl_bind (hKμ_meas n) measurableSet_closedBall (hμ_int n)
  have htail_η_eq : ∫ ω, (∫ x in B_Rᶜ, ‖x‖ ∂(Kη n ω)) ∂P =
      ∫ x in B_Rᶜ, ‖x‖ ∂(P.bind (Kη n)) :=
    setIntegral_compl_bind (hKη_meas n) measurableSet_closedBall (hη_int n)
  have hproj_int (k : Fin d → ℤ) (hk : k ∈ torusLatticeBox d M) :
      Integrable (fun ω ↦ (TauCeti.wassersteinEDist 1
        ((Kμ n ω).map fun x ↦ ⟪torusLatticeDir d k, x⟫_ℝ)
        ((Kη n ω).map fun x ↦ ⟪torusLatticeDir d k, x⟫_ℝ)).toReal) P :=
    integrable_toReal_wassersteinEDist_map_inner (hμ_meas n) (hη_meas n)
      (hbind_μ n).1 (hbind_η n).1 (hW_int n) (torusLatticeDir_mem_sphere hk)
  let rhsFn : Ω → ℝ := fun ω ↦
    (1 + Real.sqrt d) * ((∫ x in B_Rᶜ, ‖x‖ ∂(Kμ n ω)) + (∫ x in B_Rᶜ, ‖x‖ ∂(Kη n ω))) +
    C_fejer / Real.sqrt M +
    ∑ k ∈ torusLatticeBox d M, Real.pi * Real.sqrt d * torusLatticeNorm d k *
      (TauCeti.wassersteinEDist 1
        ((Kμ n ω).map fun x ↦ ⟪torusLatticeDir d k, x⟫_ℝ)
        ((Kη n ω).map fun x ↦ ⟪torusLatticeDir d k, x⟫_ℝ)).toReal
  have hrhs_int : Integrable rhsFn P := by
    refine (((htail_μ_int.add htail_η_int).const_mul _).add (integrable_const _)).add ?_
    exact integrable_finsetSum _ fun k hk ↦ (hproj_int k hk).const_mul _
  have hae_le : (fun ω ↦ (TauCeti.wassersteinEDist 1 (Kμ n ω) (Kη n ω)).toReal) ≤ᵐ[P] rhsFn := by
    filter_upwards [(hbind_μ n).1, (hbind_η n).1] with ω hωμ hωη
    exact toReal_wassersteinEDist_one_le_of_sliced (Kμ n ω) (Kη n ω)
      (hasFiniteMoment_one_of_integrable_norm hωμ)
      (hasFiniteMoment_one_of_integrable_norm hωη) hR hM
  have hrhs_eq : ∫ ω, rhsFn ω ∂P =
      (1 + Real.sqrt d) *
        ((∫ x in B_Rᶜ, ‖x‖ ∂(P.bind (Kμ n))) + (∫ x in B_Rᶜ, ‖x‖ ∂(P.bind (Kη n)))) +
      C_fejer / Real.sqrt M +
      ∑ k ∈ torusLatticeBox d M, dirTerm n k := by
    have htail_sum_int : Integrable (fun ω ↦ (1 + Real.sqrt d) *
        ((∫ x in B_Rᶜ, ‖x‖ ∂(Kμ n ω)) + (∫ x in B_Rᶜ, ‖x‖ ∂(Kη n ω)))) P :=
      (htail_μ_int.add htail_η_int).const_mul _
    have h1 : Integrable (fun ω ↦ (1 + Real.sqrt d) *
        ((∫ x in B_Rᶜ, ‖x‖ ∂(Kμ n ω)) + (∫ x in B_Rᶜ, ‖x‖ ∂(Kη n ω))) +
        C_fejer / Real.sqrt M) P :=
      htail_sum_int.add (integrable_const _)
    have h2 : Integrable (fun ω ↦ ∑ k ∈ torusLatticeBox d M,
        Real.pi * Real.sqrt d * torusLatticeNorm d k *
          (TauCeti.wassersteinEDist 1
            ((Kμ n ω).map fun x ↦ ⟪torusLatticeDir d k, x⟫_ℝ)
            ((Kη n ω).map fun x ↦ ⟪torusLatticeDir d k, x⟫_ℝ)).toReal) P :=
      integrable_finsetSum _ fun k hk ↦ (hproj_int k hk).const_mul _
    rw [integral_add h1 h2, integral_add htail_sum_int (integrable_const _),
      integral_const_mul, integral_add htail_μ_int htail_η_int, htail_μ_eq, htail_η_eq,
      integral_const, probReal_univ, one_smul,
      integral_finsetSum _ fun k hk ↦ (hproj_int k hk).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul]
  -- Step 4: Combine the three `ε / 3` budgets
  have hsum_lt : ∑ k ∈ torusLatticeBox d M, dirTerm n k < ε / 3 := by
    have h := hN₀ n hn
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  have htail_le : (1 + Real.sqrt d) *
      ((∫ x in B_Rᶜ, ‖x‖ ∂(P.bind (Kμ n))) + (∫ x in B_Rᶜ, ‖x‖ ∂(P.bind (Kη n)))) ≤ ε / 3 := by
    have h := hR_ui n
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  calc
    ∫ ω, (TauCeti.wassersteinEDist 1 (Kμ n ω) (Kη n ω)).toReal ∂P
        ≤ ∫ ω, rhsFn ω ∂P := integral_mono_ae (hW_int n) hrhs_int hae_le
    _ = (1 + Real.sqrt d) *
          ((∫ x in B_Rᶜ, ‖x‖ ∂(P.bind (Kμ n))) + (∫ x in B_Rᶜ, ‖x‖ ∂(P.bind (Kη n)))) +
        C_fejer / Real.sqrt M +
        ∑ k ∈ torusLatticeBox d M, dirTerm n k := hrhs_eq
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add_of_le_of_lt (add_le_add htail_le hfejer_le) hsum_lt
    _ = ε := by ring

end QuantitativeComparison

section PlanarWitness

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` comparing Dirac point masses at
`(1, 0)` and `(0, 1)`: both have unit norm (so radial tails outside `closedBall 0 1` vanish),
their ambient and max-sliced `1`-Wasserstein distances equal `√2`, and the quantitative Fejér
comparison bound holds at `R = 1, M = 1`. -/
theorem exists_euclideanFinTwo_dirac_sliced_comparison_witness :
    ∃ x y : EuclideanSpace ℝ (Fin 2),
      x 0 = 1 ∧ x 1 = 0 ∧ y 0 = 0 ∧ y 1 = 1 ∧
      (TauCeti.wassersteinEDist 1 (Measure.dirac x) (Measure.dirac y)).toReal = Real.sqrt 2 ∧
      (maxSlicedWassersteinEDist 1 (Measure.dirac x) (Measure.dirac y)).toReal = Real.sqrt 2 ∧
      (∫ z in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ, ‖z‖ ∂Measure.dirac x) = 0 ∧
      (∫ z in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ, ‖z‖ ∂Measure.dirac y) = 0 ∧
      (TauCeti.wassersteinEDist 1 (Measure.dirac x) (Measure.dirac y)).toReal ≤
        16 * (2 : ℝ) ^ ((3 : ℝ) / 2) +
          ∑ k ∈ torusLatticeBox 2 1,
            Real.pi * Real.sqrt 2 * torusLatticeNorm 2 k *
              (TauCeti.wassersteinEDist 1
                ((Measure.dirac x).map fun z ↦ ⟪torusLatticeDir 2 k, z⟫_ℝ)
                ((Measure.dirac y).map fun z ↦ ⟪torusLatticeDir 2 k, z⟫_ℝ)).toReal := by
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let y : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hx_notMem : x ∉ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ := by
    simp [x]
  have hy_notMem : y ∉ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ := by
    simp [y]
  have htailx :
      (∫ z in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ, ‖z‖ ∂Measure.dirac x) = 0 := by
    rw [← integral_indicator measurableSet_closedBall.compl, integral_dirac,
      Set.indicator_of_notMem hx_notMem]
  have htaily :
      (∫ z in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ, ‖z‖ ∂Measure.dirac y) = 0 := by
    rw [← integral_indicator measurableSet_closedBall.compl, integral_dirac,
      Set.indicator_of_notMem hy_notMem]
  have hdist : dist x y = Real.sqrt 2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp [x, y]
    norm_num
  refine ⟨x, y, ?_, ?_, ?_, ?_, ?_, ?_, htailx, htaily, ?_⟩
  · simp [x]
  · simp [x]
  · simp [y]
  · simp [y]
  · rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist, hdist,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg 2)]
  · rw [maxSlicedWassersteinEDist_dirac_dirac one_ne_zero, edist_dist, hdist,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg 2)]
  · have hle := toReal_wassersteinEDist_one_le_of_sliced (Measure.dirac x) (Measure.dirac y)
      (TauCeti.hasFiniteMoment_dirac 1 x) (TauCeti.hasFiniteMoment_dirac 1 y)
      zero_lt_one (le_rfl : 1 ≤ 1)
    rw [htailx, htaily, add_zero, mul_zero, zero_add] at hle
    simpa using hle

end PlanarWitness

end MeasureTheory
