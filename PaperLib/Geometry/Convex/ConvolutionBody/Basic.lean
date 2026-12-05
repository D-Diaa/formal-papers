module

public import PaperLib.Geometry.Convex.Autoconvolution
public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.IsotropicConvex.PConcave

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic

/-!
# Cross Covariograms, Maximum Overlap, and $\theta$-Convolution Bodies

Coordinate-free theory of the cross covariogram (generalized covariogram)
$g_{K, L}(z) = \mathrm{vol}(K \cap (z - L)) = (\mathbf{1}_K * \mathbf{1}_L)(z)$, the maximum
overlap functional $M(K, L) = \sup_{z \in E} g_{K, L}(z)$, and the $\theta$-convolution bodies
$K +_\theta L = \{z \in K + L \mid \theta M(K, L) \le g_{K, L}(z)\}$ for subsets of additive
measure spaces and full-dimensional convex bodies in finite-dimensional real inner product spaces.

## Main declarations

- **Cross covariogram (`PaperLib.Convex.crossCovariogram`)**:
  `PaperLib.Convex.crossCovariogram_def`,
  `PaperLib.Convex.crossCovariogram_eq_volume_real_inter_sub`,
  `PaperLib.Convex.crossCovariogram_eq_integral_indicator`,
  `PaperLib.Convex.crossCovariogram_neg_right`, `PaperLib.Convex.crossCovariogram_self`,
  `PaperLib.Convex.crossCovariogram_zero`, `PaperLib.Convex.crossCovariogram_nonneg`,
  `PaperLib.Convex.crossCovariogram_empty_left`, `PaperLib.Convex.crossCovariogram_empty_right`,
  `PaperLib.Convex.crossCovariogram_comm`, `PaperLib.Convex.crossCovariogram_neg_neg`,
  `PaperLib.Convex.crossCovariogram_vadd_left`, `PaperLib.Convex.crossCovariogram_vadd_right`,
  `PaperLib.Convex.crossCovariogram_image_linearEquiv`, `PaperLib.Convex.crossCovariogram_smul`,
  `PaperLib.Convex.crossCovariogram_eq_zero_of_notMem_add`,
  `PaperLib.Convex.support_crossCovariogram_subset_add`, `PaperLib.Convex.crossCovariogram_le_left`,
  `PaperLib.Convex.crossCovariogram_le_right`, `PaperLib.Convex.crossCovariogram_le_min`.
- **Maximum overlap (`PaperLib.Convex.maxOverlap`)**: `PaperLib.Convex.maxOverlap_def`,
  `PaperLib.Convex.maxOverlap_nonneg`, `PaperLib.Convex.maxOverlap_comm`,
  `PaperLib.Convex.maxOverlap_vadd_left`, `PaperLib.Convex.maxOverlap_vadd_right`,
  `PaperLib.Convex.maxOverlap_neg_neg`, `PaperLib.Convex.maxOverlap_neg_right`,
  `PaperLib.Convex.maxOverlap_smul`, `PaperLib.Convex.crossCovariogram_le_maxOverlap`,
  `PaperLib.Convex.maxOverlap_le_left`, `PaperLib.Convex.maxOverlap_le_right`,
  `PaperLib.Convex.maxOverlap_le_min`.
- **Regularity, support, and $(1/n)$-concavity**: `PaperLib.Convex.continuous_crossCovariogram`,
  `PaperLib.Convex.integrable_crossCovariogram`, `PaperLib.Convex.integral_crossCovariogram`,
  `PaperLib.Convex.crossCovariogram_pos_of_mem_interior_add`,
  `PaperLib.Convex.support_crossCovariogram_eq_interior_add`,
  `PaperLib.Convex.tsupport_crossCovariogram_eq_add`,
  `PaperLib.Convex.crossCovariogram_eq_zero_of_mem_frontier_add`,
  `PaperLib.Convex.exists_mem_add_crossCovariogram_eq_maxOverlap`, `PaperLib.Convex.maxOverlap_pos`,
  `PaperLib.Convex.exists_vadd_maxOverlap_eq_zero`,
  `PaperLib.Convex.zero_mem_interior_add_of_maxOverlap_eq_zero`,
  `PaperLib.Convex.nonempty_interior_inter_neg_of_maxOverlap_eq_zero`,
  `PaperLib.Convex.concaveOn_crossCovariogram_rpow`,
  `PaperLib.Convex.isAlphaConcaveOn_crossCovariogram`,
  `PaperLib.Convex.isAlphaConcave_crossCovariogram`.
- **$\theta$-convolution bodies (`PaperLib.Convex.thetaConvolutionBody`)**:
  `PaperLib.Convex.thetaConvolutionBody_def`, `PaperLib.Convex.mem_thetaConvolutionBody_iff`,
  `PaperLib.Convex.thetaConvolutionBody_subset_add`, `PaperLib.Convex.thetaConvolutionBody_zero`,
  `PaperLib.Convex.thetaConvolutionBody_anti`, `PaperLib.Convex.thetaConvolutionBody_comm`,
  `PaperLib.Convex.thetaConvolutionBody_vadd_left`,
  `PaperLib.Convex.thetaConvolutionBody_vadd_right`,
  `PaperLib.Convex.thetaConvolutionBody_neg_neg`,
  `PaperLib.Convex.thetaConvolutionBody_smul_pos`,
  `PaperLib.Convex.isCompact_thetaConvolutionBody`,
  `PaperLib.Convex.convex_thetaConvolutionBody`,
  `PaperLib.Convex.isConvexBody_thetaConvolutionBody`,
  `PaperLib.Convex.zero_mem_thetaConvolutionBody_of_maxOverlap_eq_zero`,
  `PaperLib.Convex.zero_mem_interior_thetaConvolutionBody_of_maxOverlap_eq_zero`,
  `PaperLib.Convex.inv_one_sub_rpow_smul_thetaConvolutionBody_mono`,
  `PaperLib.Convex.one_sub_rpow_smul_add_subset_thetaConvolutionBody`,
  `PaperLib.Convex.one_sub_rpow_mul_add_le_volumeReal_thetaConvolutionBody_rpow`.
- **Concrete 1D benchmarks and sharpness witnesses**:
  `PaperLib.Convex.crossCovariogram_Icc_zero_one`, `PaperLib.Convex.maxOverlap_Icc_zero_one`,
  `PaperLib.Convex.thetaConvolutionBody_Icc_zero_one`,
  `PaperLib.Convex.not_isConvexBody_thetaConvolutionBody_one_Icc_zero_one`,
  `PaperLib.Convex.zero_notMem_thetaConvolutionBody_half_Icc_zero_one`.

## References

- M. Schmuckenschläger, *The distribution function of the convolution square of a convex symmetric
  body in $\mathbb{R}^n$*, Israel J. Math. (1992). DOI: `10.1007/bf02808061`.
- G. Bianchi, *The covariogram determines three-dimensional convex polytopes*, Adv. Math. (2008).
  DOI: `10.1016/j.aim.2008.11.011`.
- G. Averkov and G. Bianchi, *Confirmation of Matheron's conjecture on the covariogram of a planar
  convex body*, J. Eur. Math. Soc. (2009). DOI: `10.4171/jems/179`.
- R. J. Gardner, *Geometric Tomography*, 2nd ed., Cambridge University Press, 2006.
  DOI: `10.1017/cbo9781107341029`.
- R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd ed., Cambridge University Press,
  2013. DOI: `10.1017/cbo9781139003858`.
-/

public section

open Convex Filter MeasureTheory Metric Module Set
open scoped ENNReal Pointwise RealInnerProductSpace Topology

namespace PaperLib.Convex

/-! ### 1. Cross covariogram and maximum overlap -/

section PureGroupHelpers

variable {E : Type*} [AddCommGroup E]

private lemma mem_vadd_neg_iff_sub_mem (z y : E) (L : Set E) : y ∈ z +ᵥ (-L) ↔ z - y ∈ L := by
  rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_neg, neg_add, neg_neg, ← sub_eq_add_neg]

private lemma vadd_neg_eq_singleton_sub (z : E) (L : Set E) : z +ᵥ (-L) = ({z} : Set E) - L := by
  ext y; rw [mem_vadd_neg_iff_sub_mem]
  simp only [Set.mem_sub, mem_singleton_iff, exists_eq_left]
  exact ⟨fun hy ↦ ⟨z - y, hy, sub_sub_cancel z y⟩,
    fun ⟨w, hw, hwy⟩ ↦ by rwa [← hwy, sub_sub_cancel]⟩

private lemma vadd_neg_vadd_eq (b z : E) (L : Set E) : z +ᵥ (-(b +ᵥ L)) = (z - b) +ᵥ (-L) := by
  ext y; rw [mem_vadd_neg_iff_sub_mem, mem_vadd_neg_iff_sub_mem, mem_vadd_set_iff_neg_vadd_mem,
    vadd_eq_add]
  exact ⟨fun h ↦ by convert h using 1; abel, fun h ↦ by convert h using 1; abel⟩

end PureGroupHelpers

section BasicMeasureSpace

variable {E : Type*} [AddCommGroup E] [MeasureSpace E]

/-- The **cross covariogram** (or generalized covariogram) of two sets `K, L ⊆ E` at `z ∈ E` is
the real-valued volume $g_{K, L}(z) = \mathrm{vol}(K \cap (z - L))$. -/
noncomputable def crossCovariogram (K L : Set E) (z : E) : ℝ := volume.real (K ∩ (z +ᵥ (-L)))

/-- Definitional unfolding of `PaperLib.Convex.crossCovariogram`. -/
theorem crossCovariogram_def (K L : Set E) (z : E) :
    crossCovariogram K L z = volume.real (K ∩ (z +ᵥ (-L))) := by rfl

/-- Pointwise Minkowski-difference form: $g_{K, L}(z) = \mathrm{vol}(K \cap (\{z\} - L))$. -/
theorem crossCovariogram_eq_volume_real_inter_sub (K L : Set E) (z : E) :
    crossCovariogram K L z = volume.real (K ∩ (({z} : Set E) - L)) := by
  rw [crossCovariogram_def, vadd_neg_eq_singleton_sub]

/-- Specializing the second argument to `-K` recovers the single-body covariogram `g_K`. -/
@[simp, grind =] theorem crossCovariogram_neg_right (K : Set E) (z : E) :
    crossCovariogram K (-K) z = covariogram K z := by
  rw [crossCovariogram_def, neg_neg, covariogram_def]

/-- Specializing both arguments to `K` recovers the autoconvolution `ω_K`. -/
@[simp, grind =] theorem crossCovariogram_self (K : Set E) (z : E) :
    crossCovariogram K K z = autoconvolution K z := by
  rw [crossCovariogram_def, autoconvolution_eq_volume_real_inter_vadd_neg]

/-- At the origin, `crossCovariogram K L 0 = volume.real (K ∩ (-L))`. -/
@[simp, grind =] theorem crossCovariogram_zero (K L : Set E) :
    crossCovariogram K L 0 = volume.real (K ∩ (-L)) := by rw [crossCovariogram_def, zero_vadd]

/-- The cross covariogram is pointwise nonnegative. -/
theorem crossCovariogram_nonneg (K L : Set E) (z : E) : 0 ≤ crossCovariogram K L z :=
  measureReal_nonneg

/-- The cross covariogram with the empty set on the left is identically zero. -/
@[simp, grind =] theorem crossCovariogram_empty_left (L : Set E) (z : E) :
    crossCovariogram (∅ : Set E) L z = 0 := by simp [crossCovariogram_def]

/-- The cross covariogram with the empty set on the right is identically zero. -/
@[simp, grind =] theorem crossCovariogram_empty_right (K : Set E) (z : E) :
    crossCovariogram K (∅ : Set E) z = 0 := by simp [crossCovariogram_def]

/-- Right-translation identity: translating `L` by `b` shifts the argument by `-b`. -/
theorem crossCovariogram_vadd_right (b : E) (K L : Set E) (z : E) :
    crossCovariogram K (b +ᵥ L) z = crossCovariogram K L (z - b) := by
  rw [crossCovariogram_def, crossCovariogram_def, vadd_neg_vadd_eq]

/-- The cross covariogram vanishes outside the Minkowski sum `K + L`. -/
theorem crossCovariogram_eq_zero_of_notMem_add {K L : Set E} {z : E} (hz : z ∉ K + L) :
    crossCovariogram K L z = 0 := by
  have hempty : K ∩ (z +ᵥ (-L)) = ∅ := eq_empty_iff_forall_notMem.mpr fun y ⟨hyK, hyL⟩ ↦
    hz ⟨y, hyK, z - y, (mem_vadd_neg_iff_sub_mem z y L).mp hyL, add_sub_cancel y z⟩
  rw [crossCovariogram_def, hempty, measureReal_empty]

/-- The algebraic support of `crossCovariogram K L` is contained in `K + L`. -/
theorem support_crossCovariogram_subset_add (K L : Set E) :
    Function.support (crossCovariogram K L) ⊆ K + L :=
  Function.support_subset_iff'.mpr fun _ ↦ crossCovariogram_eq_zero_of_notMem_add

/-- When `K` has finite measure, `crossCovariogram K L z ≤ volume.real K`. -/
theorem crossCovariogram_le_left {K : Set E} (hK : volume K ≠ ⊤) (L : Set E) (z : E) :
    crossCovariogram K L z ≤ volume.real K := measureReal_mono inter_subset_left hK

/-- The **maximum overlap** $M(K, L) = \sup_{z \in E} g_{K, L}(z)$ of two sets `K, L ⊆ E`. -/
noncomputable def maxOverlap (K L : Set E) : ℝ := sSup (Set.range (crossCovariogram K L))

/-- Definitional unfolding of `PaperLib.Convex.maxOverlap`. -/
theorem maxOverlap_def (K L : Set E) :
    maxOverlap K L = sSup (Set.range (crossCovariogram K L)) := by rfl

/-- The maximum overlap `maxOverlap K L` is always nonnegative. -/
theorem maxOverlap_nonneg (K L : Set E) : 0 ≤ maxOverlap K L :=
  maxOverlap_def K L ▸ Real.sSup_nonneg (by rintro _ ⟨z, rfl⟩; exact crossCovariogram_nonneg K L z)

private lemma bddAbove_range_crossCovariogram_left {K : Set E} (hK : volume K ≠ ⊤) (L : Set E) :
    BddAbove (Set.range (crossCovariogram K L)) :=
  ⟨volume.real K, by rintro _ ⟨z, rfl⟩; exact crossCovariogram_le_left hK L z⟩

/-- When `K` has finite measure, `crossCovariogram K L` is bounded above by `maxOverlap K L`. -/
theorem crossCovariogram_le_maxOverlap {K : Set E} (hK : volume K ≠ ⊤) (L : Set E) (z : E) :
    crossCovariogram K L z ≤ maxOverlap K L :=
  le_csSup (bddAbove_range_crossCovariogram_left hK L) ⟨z, rfl⟩

/-- When `K` has finite measure, `maxOverlap K L ≤ volume.real K`. -/
theorem maxOverlap_le_left {K : Set E} (hK : volume K ≠ ⊤) (L : Set E) :
    maxOverlap K L ≤ volume.real K :=
  csSup_le ⟨crossCovariogram K L 0, 0, rfl⟩
    (by rintro _ ⟨z, rfl⟩; exact crossCovariogram_le_left hK L z)

/-- Right-translation invariance of `maxOverlap`. -/
@[simp, grind =] theorem maxOverlap_vadd_right (b : E) (K L : Set E) :
    maxOverlap K (b +ᵥ L) = maxOverlap K L := by
  rw [maxOverlap_def, maxOverlap_def]; congr 1; ext r
  simp only [mem_range, crossCovariogram_vadd_right]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨z - b, hz⟩, fun ⟨w, hw⟩ ↦ ⟨w + b, by rwa [add_sub_cancel_right]⟩⟩

/-- For any finite-measure set `K`, `maxOverlap K (-K) = volume.real K`. -/
@[simp, grind =] theorem maxOverlap_neg_right {K : Set E} (hK : volume K ≠ ⊤) :
    maxOverlap K (-K) = volume.real K := by
  rw [maxOverlap_def, show crossCovariogram K (-K) = covariogram K from
    funext (crossCovariogram_neg_right K)]
  exact sSup_range_covariogram hK

end BasicMeasureSpace

section AddLeftInvariant

variable {E : Type*} [AddCommGroup E] [MeasureSpace E] [MeasurableAdd E]

private lemma measure_vadd_set_eq [(volume : Measure E).IsAddLeftInvariant] (a : E) (s : Set E) :
    volume (a +ᵥ s) = volume s := by
  have hpre : a +ᵥ s = (fun y ↦ -a + y) ⁻¹' s := by
    ext y; simp [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  rw [hpre]; exact measure_preimage_add volume (-a) s

/-- Left-translation covariance: translating `K` by `a` shifts the argument by `-a`. -/
theorem crossCovariogram_vadd_left [(volume : Measure E).IsAddLeftInvariant]
    (a : E) (K L : Set E) (z : E) :
    crossCovariogram (a +ᵥ K) L z = crossCovariogram K L (z - a) := by
  have hset : (a +ᵥ K) ∩ (z +ᵥ (-L)) = a +ᵥ (K ∩ ((z - a) +ᵥ (-L))) := by
    ext y; simp only [mem_inter_iff, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_neg]
    exact and_congr_right fun _ ↦ by rw [show -(-z + y) = -(-(z - a) + (-a + y)) by abel]
  rw [crossCovariogram_def, crossCovariogram_def, hset, measureReal_def, measureReal_def,
    measure_vadd_set_eq]

/-- Left-translation invariance of `maxOverlap`. -/
@[simp, grind =] theorem maxOverlap_vadd_left [(volume : Measure E).IsAddLeftInvariant]
    (a : E) (K L : Set E) : maxOverlap (a +ᵥ K) L = maxOverlap K L := by
  rw [maxOverlap_def, maxOverlap_def]; congr 1; ext r
  simp only [mem_range, crossCovariogram_vadd_left]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨z - a, hz⟩, fun ⟨w, hw⟩ ↦ ⟨w + a, by rwa [add_sub_cancel_right]⟩⟩

end AddLeftInvariant

section NegInvariant

variable {E : Type*} [AddCommGroup E] [MeasureSpace E] [MeasurableNeg E]

/-- Simultaneous negation invariance of `crossCovariogram`: $g_{-K, -L}(-z) = g_{K, L}(z)$. -/
theorem crossCovariogram_neg_neg [(volume : Measure E).IsNegInvariant] (K L : Set E) (z : E) :
    crossCovariogram (-K) (-L) (-z) = crossCovariogram K L z := by
  have hset : (-K) ∩ ((-z) +ᵥ (-(-L))) = -(K ∩ (z +ᵥ (-L))) := by
    ext y
    simp only [mem_inter_iff, Set.mem_neg, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_neg]
    exact and_congr_right fun _ ↦ by rw [show z + y = -(-z + -y) by abel]
  rw [crossCovariogram_def, crossCovariogram_def, hset, measureReal_def, Measure.measure_neg,
    ← measureReal_def]

/-- Simultaneous negation invariance of `maxOverlap`: $M(-K, -L) = M(K, L)$. -/
@[simp, grind =] theorem maxOverlap_neg_neg [(volume : Measure E).IsNegInvariant] (K L : Set E) :
    maxOverlap (-K) (-L) = maxOverlap K L := by
  rw [maxOverlap_def, maxOverlap_def]; congr 1; ext r; simp only [mem_range]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨-z, by rwa [← crossCovariogram_neg_neg, neg_neg]⟩,
    fun ⟨z, hz⟩ ↦ ⟨-z, by rwa [crossCovariogram_neg_neg]⟩⟩

end NegInvariant

section AddAndNegInvariant

variable {E : Type*} [AddCommGroup E] [MeasureSpace E] [MeasurableAdd E] [MeasurableNeg E]

private lemma measurableSet_inter_vadd_neg {K L : Set E}
    (hK : MeasurableSet K) (hL : MeasurableSet L) (z : E) : MeasurableSet (K ∩ (z +ᵥ (-L))) := by
  have hpre : z +ᵥ (-L) = (fun y ↦ z + -y) ⁻¹' L := by
    ext y; rw [mem_vadd_neg_iff_sub_mem, mem_preimage, sub_eq_add_neg]
  exact hK.inter (hpre ▸ ((measurable_const_add z).comp measurable_neg) hL)

/-- Convolution-integral representation: for measurable sets `K` and `L`,
$g_{K, L}(z) = \int_E \mathbf{1}_K(y)\,\mathbf{1}_L(z - y)\,dy$ (both sides vanish by convention
when `K ∩ (z +ᵥ (-L))` has infinite measure). -/
theorem crossCovariogram_eq_integral_indicator {K L : Set E}
    (hK : MeasurableSet K) (hL : MeasurableSet L) (z : E) :
    crossCovariogram K L z =
      ∫ y, K.indicator (1 : E → ℝ) y * L.indicator (1 : E → ℝ) (z - y) := by
  have hprod : (fun y ↦ K.indicator (1 : E → ℝ) y * L.indicator (1 : E → ℝ) (z - y)) =
      (K ∩ (z +ᵥ (-L))).indicator (fun _ ↦ (1 : ℝ)) := funext fun y ↦ by
    by_cases hyK : y ∈ K <;> by_cases hyL : y ∈ z +ᵥ (-L)
    · simp [hyK, hyL, (mem_vadd_neg_iff_sub_mem z y L).mp hyL]
    · simp [hyK, hyL, mt (mem_vadd_neg_iff_sub_mem z y L).mpr hyL]
    · simp [hyK]
    · simp [hyK]
  rw [hprod, integral_indicator_const _ (measurableSet_inter_vadd_neg hK hL z), smul_eq_mul,
    mul_one, crossCovariogram_def]

/-- Symmetry of `crossCovariogram` under an additive left- and negation-invariant measure:
$g_{K, L}(z) = g_{L, K}(z)$. -/
theorem crossCovariogram_comm [(volume : Measure E).IsAddLeftInvariant]
    [(volume : Measure E).IsNegInvariant] (K L : Set E) (z : E) :
    crossCovariogram K L z = crossCovariogram L K z := by
  have hset : L ∩ (z +ᵥ (-K)) = z +ᵥ (-(K ∩ (z +ᵥ (-L)))) := by
    ext y; simp only [mem_inter_iff, mem_vadd_neg_iff_sub_mem]
    exact ⟨fun ⟨hyL, hzyK⟩ ↦ ⟨hzyK, by rwa [sub_sub_cancel]⟩,
      fun ⟨hzyK, hyL⟩ ↦ ⟨by rwa [sub_sub_cancel] at hyL, hzyK⟩⟩
  rw [crossCovariogram_def, crossCovariogram_def, hset, measureReal_def, measureReal_def,
    measure_vadd_set_eq, Measure.measure_neg]

/-- Symmetry of `maxOverlap` under an additive left- and negation-invariant measure. -/
theorem maxOverlap_comm [(volume : Measure E).IsAddLeftInvariant]
    [(volume : Measure E).IsNegInvariant] (K L : Set E) : maxOverlap K L = maxOverlap L K := by
  rw [maxOverlap_def, maxOverlap_def,
    show crossCovariogram K L = crossCovariogram L K from funext (crossCovariogram_comm K L)]

/-- When `L` has finite measure, `crossCovariogram K L z ≤ volume.real L`. -/
theorem crossCovariogram_le_right [(volume : Measure E).IsAddLeftInvariant]
    [(volume : Measure E).IsNegInvariant] {L : Set E} (hL : volume L ≠ ⊤) (K : Set E) (z : E) :
    crossCovariogram K L z ≤ volume.real L :=
  crossCovariogram_comm K L z ▸ crossCovariogram_le_left hL K z

/-- For finite-measure sets `K` and `L`, `crossCovariogram K L z` is bounded by both volumes. -/
theorem crossCovariogram_le_min [(volume : Measure E).IsAddLeftInvariant]
    [(volume : Measure E).IsNegInvariant] {K L : Set E}
    (hK : volume K ≠ ⊤) (hL : volume L ≠ ⊤) (z : E) :
    crossCovariogram K L z ≤ min (volume.real K) (volume.real L) :=
  le_min (crossCovariogram_le_left hK L z) (crossCovariogram_le_right hL K z)

/-- When `L` has finite measure, `maxOverlap K L ≤ volume.real L`. -/
theorem maxOverlap_le_right [(volume : Measure E).IsAddLeftInvariant]
    [(volume : Measure E).IsNegInvariant] {L : Set E} (hL : volume L ≠ ⊤) (K : Set E) :
    maxOverlap K L ≤ volume.real L := maxOverlap_comm K L ▸ maxOverlap_le_left hL K

/-- For finite-measure sets `K, L`, `maxOverlap K L ≤ min (volume.real K) (volume.real L)`. -/
theorem maxOverlap_le_min [(volume : Measure E).IsAddLeftInvariant]
    [(volume : Measure E).IsNegInvariant] {K L : Set E} (hK : volume K ≠ ⊤) (hL : volume L ≠ ⊤) :
    maxOverlap K L ≤ min (volume.real K) (volume.real L) :=
  le_min (maxOverlap_le_left hK L) (maxOverlap_le_right hL K)

private lemma crossCovariogram_congr_ae [(volume : Measure E).IsAddLeftInvariant]
    [(volume : Measure E).IsNegInvariant] {K₁ K₂ L₁ L₂ : Set E}
    (hK : K₁ =ᵐ[volume] K₂) (hL : L₁ =ᵐ[volume] L₂) :
    crossCovariogram K₁ L₁ = crossCovariogram K₂ L₂ := by
  ext z
  have hshift (A B : Set E) (hAB : volume (A \ B) = 0) :
      volume ((z +ᵥ (-A)) \ (z +ᵥ (-B))) = 0 := by
    have hset : (z +ᵥ (-A)) \ (z +ᵥ (-B)) = z +ᵥ (-(A \ B)) := by
      ext y; simp only [Set.mem_sdiff, mem_vadd_neg_iff_sub_mem]
    rw [hset, measure_vadd_set_eq, Measure.measure_neg, hAB]
  have hLz : (z +ᵥ (-L₁) : Set E) =ᵐ[volume] z +ᵥ (-L₂) := by
    rw [ae_eq_set] at hL ⊢; exact ⟨hshift L₁ L₂ hL.1, hshift L₂ L₁ hL.2⟩
  rw [crossCovariogram_def, crossCovariogram_def, measureReal_def, measureReal_def,
    measure_congr (hK.inter hLz)]

end AddAndNegInvariant

section LinearScaling

private lemma image_linearEquiv_inter_vadd_neg {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (T : E ≃ₗ[ℝ] F) (K L : Set E) (z : E) :
    (T '' K) ∩ (T z +ᵥ (-(T '' L))) = T '' (K ∩ (z +ᵥ (-L))) := by
  ext y; obtain ⟨x, rfl⟩ := T.surjective y
  simp only [mem_inter_iff, T.injective.mem_set_image, mem_vadd_neg_iff_sub_mem, ← map_sub]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Equivariance of `crossCovariogram` under a linear equivalence `T : E ≃ₗ[ℝ] E`:
$g_{T(K), T(L)}(Tz) = |\det T|\,g_{K, L}(z)$. -/
theorem crossCovariogram_image_linearEquiv (T : E ≃ₗ[ℝ] E) (K L : Set E) (z : E) :
    crossCovariogram (T '' K) (T '' L) (T z) =
      |LinearMap.det (T : E →ₗ[ℝ] E)| * crossCovariogram K L z := by
  rw [crossCovariogram_def, crossCovariogram_def, image_linearEquiv_inter_vadd_neg,
    measureReal_def, measureReal_def]
  change (volume (⇑(T : E →ₗ[ℝ] E) '' (K ∩ (z +ᵥ (-L))))).toReal = _
  rw [Measure.addHaar_image_linearMap, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Positive scaling law for `crossCovariogram`: for $c > 0$,
$g_{cK, cL}(cz) = c^{\dim E}\,g_{K, L}(z)$. -/
theorem crossCovariogram_smul {c : ℝ} (hc : 0 < c) (K L : Set E) (z : E) :
    crossCovariogram (c • K) (c • L) (c • z) =
      c ^ (Module.finrank ℝ E) * crossCovariogram K L z := by
  let T : E ≃ₗ[ℝ] E := LinearEquiv.smulOfNeZero ℝ E c hc.ne'
  change crossCovariogram (T '' K) (T '' L) (T z) = _
  rw [crossCovariogram_image_linearEquiv]
  have hdet : LinearMap.det (T : E →ₗ[ℝ] E) = c ^ (Module.finrank ℝ E) := by
    change LinearMap.det (c • (LinearMap.id : E →ₗ[ℝ] E)) = _; simp
  rw [hdet, abs_of_nonneg (pow_nonneg hc.le _)]

/-- Positive scaling law for `maxOverlap`: for $c > 0$, $M(cK, cL) = c^{\dim E}\,M(K, L)$. -/
theorem maxOverlap_smul {c : ℝ} (hc : 0 < c) (K L : Set E) :
    maxOverlap (c • K) (c • L) = c ^ (Module.finrank ℝ E) * maxOverlap K L := by
  rw [maxOverlap_def, maxOverlap_def, ← smul_eq_mul,
    ← Real.sSup_smul_of_nonneg (pow_nonneg hc.le _)]
  congr 1; ext r; simp only [mem_range, mem_smul_set, smul_eq_mul]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨crossCovariogram K L (c⁻¹ • w), ⟨c⁻¹ • w, rfl⟩, ?_⟩,
    fun ⟨_, ⟨z, rfl⟩, hr⟩ ↦ ⟨c • z, by rw [crossCovariogram_smul hc, hr]⟩⟩
  rw [← crossCovariogram_smul hc, smul_inv_smul₀ hc.ne', hw]

end LinearScaling

/-! ### 2. Regularity, support, and Brunn–Minkowski `(1/n)`-concavity -/

section InteriorAddHelper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_mem_interior_add_eq_of_mem_interior_add {K L : Set E}
    (hK : IsConvexBody K) (hL : IsConvexBody L) {z : E} (hz : z ∈ interior (K + L)) :
    ∃ x ∈ interior K, ∃ y ∈ interior L, x + y = z := by
  obtain ⟨x₀, hx₀⟩ := hK.nonempty_interior; obtain ⟨y₀, hy₀⟩ := hL.nonempty_interior
  let f : ℝ → E := fun t ↦ z + t • (z - (x₀ + y₀))
  have hf_cont : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have hf0 : f 0 ∈ interior (K + L) := by simpa [f] using hz
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.mem_nhds_iff.mp (hf_cont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hf0))
  set ε : ℝ := r / 2; have hε : 0 < ε := half_pos hr_pos
  have hfε : f ε ∈ K + L := interior_subset <| hr_sub <| by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε]; exact half_lt_self hr_pos
  obtain ⟨u, hu, v, hv, huv⟩ := Set.mem_add.mp hfε
  have h1ε : 0 < 1 + ε := by linarith
  set a : ℝ := ε / (1 + ε); set b : ℝ := 1 / (1 + ε)
  have ha : 0 < a := div_pos hε h1ε; have hb : 0 ≤ b := (div_pos zero_lt_one h1ε).le
  have hab : a + b = 1 := by dsimp [a, b]; field_simp [h1ε.ne']; ring
  refine ⟨a • x₀ + b • u,
    hK.convex.combo_interior_closure_mem_interior hx₀ (subset_closure hu) ha hb hab,
    a • y₀ + b • v,
    hL.convex.combo_interior_closure_mem_interior hy₀ (subset_closure hv) ha hb hab, ?_⟩
  have hsum : (a • x₀ + b • u) + (a • y₀ + b • v) = a • (x₀ + y₀) + b • (u + v) := by module
  rw [hsum, huv]; dsimp [f]
  have hlin : a • (x₀ + y₀) + b • (z + ε • (z - (x₀ + y₀))) =
      (a - b * ε) • (x₀ + y₀) + (b * (1 + ε)) • z := by module
  rw [hlin, show a - b * ε = 0 by dsimp [a, b]; field_simp [h1ε.ne']; ring,
    show b * (1 + ε) = 1 by dsimp [b]; exact one_div_mul_cancel h1ε.ne', zero_smul, one_smul,
    zero_add]

end InteriorAddHelper

section RegularityAndConcavity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Continuity of the cross covariogram**: for any null-measurable finite-measure sets `K` and
`L`, `crossCovariogram K L` is continuous on `E`. -/
theorem continuous_crossCovariogram {K L : Set E}
    (hK : NullMeasurableSet K volume) (hK_fin : volume K ≠ ⊤)
    (hL : NullMeasurableSet L volume) (hL_fin : volume L ≠ ⊤) :
    Continuous (crossCovariogram K L) := by
  rw [crossCovariogram_congr_ae hK.toMeasurable_ae_eq.symm hL.toMeasurable_ae_eq.symm]
  set MK : Set E := toMeasurable volume K; set ML : Set E := toMeasurable volume L
  have hMK : MeasurableSet MK := measurableSet_toMeasurable volume K
  have hMK_fin : volume MK ≠ ⊤ := by dsimp [MK]; rwa [measure_toMeasurable]
  have hML : MeasurableSet ML := measurableSet_toMeasurable volume L
  have hML_neg : MeasurableSet (-ML) := hML.neg
  have hML_neg_fin : volume (-ML) ≠ ⊤ := by
    rw [Measure.measure_neg]; dsimp [ML]; rwa [measure_toMeasurable]
  have hf_mem : MemLp (MK.indicator (fun _ : E ↦ (1 : ℝ))) 2 volume :=
    memLp_indicator_const 2 hMK.nullMeasurableSet (1 : ℝ) (Or.inr hMK_fin)
  have hg_mem : MemLp ((-ML).indicator (fun _ : E ↦ (1 : ℝ))) 2 volume :=
    memLp_indicator_const 2 hML_neg.nullMeasurableSet (1 : ℝ) (Or.inr hML_neg_fin)
  let f : Lp ℝ 2 volume := hf_mem.toLp (MK.indicator (fun _ : E ↦ (1 : ℝ)))
  let g : Lp ℝ 2 volume := hg_mem.toLp ((-ML).indicator (fun _ : E ↦ (1 : ℝ)))
  have hcont : Continuous (fun z : E ↦ ⟪f, Measure.translateLp volume 2 (-z) g⟫) :=
    continuous_const.inner
      ((Measure.continuous_translateLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) g).comp continuous_neg)
  refine hcont.congr fun z ↦ ?_
  rw [L2.inner_def]
  have htr : ⇑(Measure.translateLp volume 2 (-z) g) =ᵐ[volume]
      (z +ᵥ (-ML)).indicator (fun _ : E ↦ (1 : ℝ)) := by
    filter_upwards [Measure.coeFn_translateLp (mu := (volume : Measure E)) (p := 2) (-z) g,
      (measurePreserving_add_right (volume : Measure E) (-z)).quasiMeasurePreserving.ae_eq_comp
        hg_mem.coeFn_toLp] with y hy1 hy2
    rw [hy1, Function.comp_apply]; rw [Function.comp_apply, Function.comp_apply] at hy2; rw [hy2]
    have hiff : y ∈ z +ᵥ (-ML) ↔ y + (-z) ∈ -ML := by
      rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_comm]
    by_cases hy : y ∈ z +ᵥ (-ML) <;> [simp [hy, hiff.mp hy]; simp [hy, mt hiff.mpr hy]]
  have hae : (fun y ↦ ⟪f y, (Measure.translateLp volume 2 (-z) g) y⟫) =ᵐ[volume]
      (MK ∩ (z +ᵥ (-ML))).indicator (fun _ : E ↦ (1 : ℝ)) := by
    filter_upwards [hf_mem.coeFn_toLp, htr] with y hyf hytr
    rw [hyf, hytr]; by_cases h1 : y ∈ MK <;> by_cases h2 : y ∈ z +ᵥ (-ML) <;> simp [h1, h2]
  rw [integral_congr_ae hae,
    integral_indicator_const _ (measurableSet_inter_vadd_neg hMK hML z), smul_eq_mul, mul_one,
    crossCovariogram_def]

private lemma lintegral_crossCovariogram {K L : Set E}
    (hK : MeasurableSet K) (hK_fin : volume K ≠ ⊤) (hL : MeasurableSet L) :
    ∫⁻ z, ENNReal.ofReal (crossCovariogram K L z) = volume K * volume L := by
  have hval (z : E) : ENNReal.ofReal (crossCovariogram K L z) =
      ∫⁻ y, K.indicator (1 : E → ℝ≥0∞) y * L.indicator (1 : E → ℝ≥0∞) (z - y) := by
    rw [crossCovariogram_def, measureReal_def,
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top hK_fin (measure_mono inter_subset_left))]
    have hEq : (fun y ↦ K.indicator (1 : E → ℝ≥0∞) y * L.indicator (1 : E → ℝ≥0∞) (z - y)) =
        (K ∩ (z +ᵥ (-L))).indicator (1 : E → ℝ≥0∞) := funext fun y ↦ by
      by_cases h1 : y ∈ K <;> by_cases h2 : y ∈ z +ᵥ (-L)
      · simp [h1, h2, (mem_vadd_neg_iff_sub_mem z y L).mp h2]
      · simp [h1, h2, mt (mem_vadd_neg_iff_sub_mem z y L).mpr h2]
      · simp [h1]
      · simp [h1]
    rw [hEq, lintegral_indicator_one (measurableSet_inter_vadd_neg hK hL z)]
  have hmeas : Measurable (fun p : E × E ↦
      K.indicator (1 : E → ℝ≥0∞) p.2 * L.indicator (1 : E → ℝ≥0∞) (p.1 - p.2)) :=
    ((measurable_const.indicator hK).comp measurable_snd).mul
      ((measurable_const.indicator hL).comp (continuous_fst.sub continuous_snd).measurable)
  simp_rw [hval]; rw [lintegral_lintegral_swap hmeas.aemeasurable]
  calc ∫⁻ y, ∫⁻ z, K.indicator (1 : E → ℝ≥0∞) y * L.indicator (1 : E → ℝ≥0∞) (z - y)
      = ∫⁻ y, K.indicator (1 : E → ℝ≥0∞) y * ∫⁻ z, L.indicator (1 : E → ℝ≥0∞) (z - y) :=
        lintegral_congr fun y ↦ lintegral_const_mul _
          ((measurable_const.indicator hL).comp (continuous_id.sub continuous_const).measurable)
    _ = ∫⁻ y, K.indicator (1 : E → ℝ≥0∞) y * volume L := lintegral_congr fun y ↦ by
        rw [lintegral_sub_right_eq_self (L.indicator (1 : E → ℝ≥0∞)) y, lintegral_indicator_one hL]
    _ = (∫⁻ y, K.indicator (1 : E → ℝ≥0∞) y) * volume L :=
        lintegral_mul_const _ (measurable_const.indicator hK)
    _ = volume K * volume L := by rw [lintegral_indicator_one hK]

/-- For measurable finite-measure sets `K` and `L`, `crossCovariogram K L` is integrable on `E`. -/
theorem integrable_crossCovariogram {K L : Set E}
    (hK : MeasurableSet K) (hK_fin : volume K ≠ ⊤)
    (hL : MeasurableSet L) (hL_fin : volume L ≠ ⊤) : Integrable (crossCovariogram K L) volume := by
  refine ⟨(continuous_crossCovariogram hK.nullMeasurableSet hK_fin
    hL.nullMeasurableSet hL_fin).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral,
    show (fun z ↦ ‖crossCovariogram K L z‖ₑ) = fun z ↦ ENNReal.ofReal (crossCovariogram K L z) from
      funext fun z ↦ Real.eNorm_eq_ofReal (crossCovariogram_nonneg K L z),
    lintegral_crossCovariogram hK hK_fin hL]
  exact ENNReal.mul_lt_top hK_fin.lt_top hL_fin.lt_top

/-- **Total-mass identity**: for measurable finite-measure sets `K` and `L`,
$\int_E g_{K, L}(z)\,dz = \mathrm{vol}(K)\,\mathrm{vol}(L)$. -/
theorem integral_crossCovariogram {K L : Set E}
    (hK : MeasurableSet K) (hK_fin : volume K ≠ ⊤)
    (hL : MeasurableSet L) (hL_fin : volume L ≠ ⊤) :
    ∫ z, crossCovariogram K L z = volume.real K * volume.real L := by
  have heq := ofReal_integral_eq_lintegral_ofReal
    (integrable_crossCovariogram hK hK_fin hL hL_fin)
    (Eventually.of_forall (crossCovariogram_nonneg K L))
  rw [lintegral_crossCovariogram hK hK_fin hL] at heq
  have h := congrArg ENNReal.toReal heq
  rwa [ENNReal.toReal_ofReal (integral_nonneg (crossCovariogram_nonneg K L)), ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def] at h

/-- For full-dimensional convex bodies `K` and `L`, `crossCovariogram K L` is strictly positive on
`interior (K + L)`. -/
theorem crossCovariogram_pos_of_mem_interior_add {K L : Set E}
    (hK : IsConvexBody K) (hL : IsConvexBody L) {z : E} (hz : z ∈ interior (K + L)) :
    0 < crossCovariogram K L z := by
  obtain ⟨x, hx, y, hy, rfl⟩ := exists_mem_interior_add_eq_of_mem_interior_add hK hL hz
  let U : Set E := interior K ∩ ((x + y) +ᵥ (-(interior L)))
  have hU_open : IsOpen U := isOpen_interior.inter (isOpen_interior.neg.vadd (x + y))
  have hxU : x ∈ U := ⟨hx, by rw [mem_vadd_neg_iff_sub_mem, add_sub_cancel_left]; exact hy⟩
  have hU_sub : U ⊆ K ∩ ((x + y) +ᵥ (-L)) :=
    inter_subset_inter interior_subset (Set.vadd_set_mono (Set.neg_subset_neg.mpr interior_subset))
  rw [crossCovariogram_def, measureReal_def]
  exact ENNReal.toReal_pos
    (lt_of_lt_of_le (hU_open.measure_pos volume ⟨x, hxU⟩) (measure_mono hU_sub)).ne'
    (ne_top_of_le_ne_top hK.volume_ne_top (measure_mono inter_subset_left))

/-- For full-dimensional convex bodies `K` and `L`, the algebraic support of `crossCovariogram K L`
equals `interior (K + L)`. -/
theorem support_crossCovariogram_eq_interior_add {K L : Set E}
    (hK : IsConvexBody K) (hL : IsConvexBody L) :
    Function.support (crossCovariogram K L) = interior (K + L) := by
  have hKL : IsConvexBody (K + L) := hK.add hL
  ext z; constructor
  · intro hz
    have hz_add : z ∈ K + L := support_crossCovariogram_subset_add K L hz
    by_contra hz_not_int
    obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hKL.convex.interior
      isOpen_interior hz_not_int
    let ν : E := (InnerProductSpace.toDual ℝ E).symm f
    have hf_eq (w : E) : f w = ⟪ν, w⟫ := by simp [ν]
    obtain ⟨w₀, hw₀⟩ := hKL.nonempty_interior
    have hν_ne : ν ≠ 0 := fun h0 ↦ by have hlt := hf w₀ hw₀; simp [hf_eq, h0] at hlt
    have hcl : closure (interior (K + L)) = K + L := by
      rw [hKL.convex.closure_interior_eq_closure_of_nonempty_interior hKL.nonempty_interior,
        hKL.isClosed.closure_eq]
    have hle : ∀ w ∈ K + L, ⟪w, ν⟫ ≤ ⟪z, ν⟫ := fun w hw ↦ by
      have hsub_cl : interior (K + L) ⊆ {u : E | ⟪u, ν⟫ ≤ ⟪z, ν⟫} := fun u hu ↦ by
        have hlt := hf u hu
        rw [hf_eq, hf_eq, real_inner_comm u ν, real_inner_comm z ν] at hlt; exact hlt.le
      exact closure_minimal hsub_cl
        (isClosed_le (continuous_id.inner continuous_const) continuous_const) (by rwa [hcl])
    obtain ⟨p₀, hp₀, q₀, hq₀, rfl⟩ := Set.mem_add.mp hz_add
    have hsub_hyp : K ∩ ((p₀ + q₀) +ᵥ (-L)) ⊆ {y : E | ⟪y, ν⟫ = ⟪p₀, ν⟫} := fun y ⟨hyK, hyL⟩ ↦ by
      have hzyL : (p₀ + q₀) - y ∈ L := (mem_vadd_neg_iff_sub_mem (p₀ + q₀) y L).mp hyL
      have hle1 := hle (y + q₀) ⟨y, hyK, q₀, hq₀, rfl⟩
      have hle2 := hle (p₀ + ((p₀ + q₀) - y)) ⟨p₀, hp₀, (p₀ + q₀) - y, hzyL, rfl⟩
      rw [inner_add_left, inner_add_left] at hle1
      rw [inner_add_left, inner_sub_left, inner_add_left] at hle2
      change ⟪y, ν⟫ = ⟪p₀, ν⟫; linarith
    have hnull : volume (K ∩ ((p₀ + q₀) +ᵥ (-L))) = 0 :=
      measure_mono_null hsub_hyp (Measure.addHaar_setOf_inner_eq volume hν_ne ⟪p₀, ν⟫)
    exact hz (by rw [crossCovariogram_def, measureReal_def, hnull, ENNReal.toReal_zero])
  · exact fun hz_int ↦ (crossCovariogram_pos_of_mem_interior_add hK hL hz_int).ne'

/-- For full-dimensional convex bodies `K` and `L`, `tsupport (crossCovariogram K L) = K + L`. -/
theorem tsupport_crossCovariogram_eq_add {K L : Set E}
    (hK : IsConvexBody K) (hL : IsConvexBody L) : tsupport (crossCovariogram K L) = K + L := by
  have hKL : IsConvexBody (K + L) := hK.add hL
  rw [tsupport, support_crossCovariogram_eq_interior_add hK hL,
    hKL.convex.closure_interior_eq_closure_of_nonempty_interior hKL.nonempty_interior,
    hKL.isClosed.closure_eq]

/-- For full-dimensional convex bodies `K, L`, `crossCovariogram K L` vanishes on
`frontier (K + L)`. -/
theorem crossCovariogram_eq_zero_of_mem_frontier_add {K L : Set E}
    (hK : IsConvexBody K) (hL : IsConvexBody L) {z : E} (hz : z ∈ frontier (K + L)) :
    crossCovariogram K L z = 0 :=
  Function.notMem_support.mp (by rw [support_crossCovariogram_eq_interior_add hK hL]; exact hz.2)

/-- For full-dimensional convex bodies `K` and `L`, `crossCovariogram K L` attains `maxOverlap K L`
at some point `z₀ ∈ K + L`. -/
theorem exists_mem_add_crossCovariogram_eq_maxOverlap {K L : Set E}
    (hK : IsConvexBody K) (hL : IsConvexBody L) :
    ∃ z₀ ∈ K + L, crossCovariogram K L z₀ = maxOverlap K L := by
  have hKL : IsConvexBody (K + L) := hK.add hL
  have hcont := continuous_crossCovariogram hK.nullMeasurableSet hK.volume_ne_top
    hL.nullMeasurableSet hL.volume_ne_top
  obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := hKL.isCompact.exists_isMaxOn hKL.nonempty hcont.continuousOn
  refine ⟨z₀, hz₀_mem, Eq.symm ?_⟩
  rw [maxOverlap_def]
  refine IsGreatest.csSup_eq ⟨⟨z₀, rfl⟩, ?_⟩
  rintro _ ⟨z, rfl⟩
  by_cases hz : z ∈ K + L
  · exact hz₀_max hz
  · rw [crossCovariogram_eq_zero_of_notMem_add hz]; exact crossCovariogram_nonneg K L z₀

/-- For full-dimensional convex bodies `K` and `L`, `0 < maxOverlap K L`. -/
theorem maxOverlap_pos {K L : Set E} (hK : IsConvexBody K) (hL : IsConvexBody L) :
    0 < maxOverlap K L :=
  let ⟨z, hz⟩ := (hK.add hL).nonempty_interior
  (crossCovariogram_pos_of_mem_interior_add hK hL hz).trans_le
    (crossCovariogram_le_maxOverlap hK.volume_ne_top L z)

/-- Every pair of full-dimensional convex bodies `K, L` admits a translate `x₀ +ᵥ K` achieving its
maximum overlap with `L` at the origin. -/
theorem exists_vadd_maxOverlap_eq_zero {K L : Set E} (hK : IsConvexBody K) (hL : IsConvexBody L) :
    ∃ x₀ : E, maxOverlap (x₀ +ᵥ K) L = crossCovariogram (x₀ +ᵥ K) L 0 := by
  obtain ⟨z₀, _, hz₀⟩ := exists_mem_add_crossCovariogram_eq_maxOverlap hK hL
  exact ⟨-z₀, by rw [maxOverlap_vadd_left, crossCovariogram_vadd_left, sub_neg_eq_add, zero_add,
    hz₀]⟩

/-- If full-dimensional convex bodies `K` and `L` attain `maxOverlap K L` at the origin, then
`0 ∈ interior (K + L)`. -/
theorem zero_mem_interior_add_of_maxOverlap_eq_zero {K L : Set E}
    (hK : IsConvexBody K) (hL : IsConvexBody L) (hmax : maxOverlap K L = crossCovariogram K L 0) :
    (0 : E) ∈ interior (K + L) := by
  rw [← support_crossCovariogram_eq_interior_add hK hL, Function.mem_support, ← hmax]
  exact (maxOverlap_pos hK hL).ne'

/-- If full-dimensional convex bodies `K` and `L` attain `maxOverlap K L` at the origin, then
`K ∩ (-L)` has nonempty interior. -/
theorem nonempty_interior_inter_neg_of_maxOverlap_eq_zero {K L : Set E}
    (hK : IsConvexBody K) (hL : IsConvexBody L) (hmax : maxOverlap K L = crossCovariogram K L 0) :
    (interior (K ∩ (-L))).Nonempty := by
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_mem_interior_add_eq_of_mem_interior_add hK hL
    (zero_mem_interior_add_of_maxOverlap_eq_zero hK hL hmax)
  rw [interior_inter]
  have hx_neg : x ∈ -(interior L) := by
    rw [Set.mem_neg, show -x = y by calc -x = -x + (x + y) := by rw [hxy, add_zero]
      _ = y := by abel]
    exact hy
  have heq : -(interior L) = interior (-L) := by
    simpa [← image_neg_eq_neg] using (Homeomorph.neg E).image_interior L
  exact ⟨x, hx, heq ▸ hx_neg⟩

/-- **Brunn–Minkowski $(1/n)$-concavity of the cross covariogram**: in positive dimension, for
full-dimensional convex bodies `K` and `L`, $z \mapsto g_{K, L}(z)^{1/\dim E}$ is concave on
`K + L`. -/
theorem concaveOn_crossCovariogram_rpow (hn : 0 < Module.finrank ℝ E) {K L : Set E}
    (hK : IsConvexBody K) (hL : IsConvexBody L) :
    ConcaveOn ℝ (K + L) (fun z ↦ (crossCovariogram K L z) ^ (1 / (Module.finrank ℝ E : ℝ))) := by
  refine ⟨(hK.add hL).convex, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
  set A : Set E := K ∩ (z₁ +ᵥ (-L)); set B : Set E := K ∩ (z₂ +ᵥ (-L))
  set C : Set E := K ∩ ((a • z₁ + b • z₂) +ᵥ (-L))
  obtain ⟨u₁, hu₁, v₁, hv₁, rfl⟩ := Set.mem_add.mp hz₁
  obtain ⟨u₂, hu₂, v₂, hv₂, rfl⟩ := Set.mem_add.mp hz₂
  have hAn : A.Nonempty := ⟨u₁, hu₁, (mem_vadd_neg_iff_sub_mem _ _ _).mpr (by simpa using hv₁)⟩
  have hBn : B.Nonempty := ⟨u₂, hu₂, (mem_vadd_neg_iff_sub_mem _ _ _).mpr (by simpa using hv₂)⟩
  have hB_meas : NullMeasurableSet B volume :=
    (measurableSet_inter_vadd_neg hK.measurableSet hL.measurableSet _).nullMeasurableSet
  have hsub : a • A + b • B ⊆ C := by
    rintro _ ⟨_, ⟨p, ⟨hpK, hpL⟩, rfl⟩, _, ⟨q, ⟨hqK, hqL⟩, rfl⟩, rfl⟩
    refine ⟨hK.convex hpK hqK ha hb hab, (mem_vadd_neg_iff_sub_mem _ _ _).mpr ?_⟩
    rw [show (a • (u₁ + v₁) + b • (u₂ + v₂)) - (a • p + b • q) =
        a • ((u₁ + v₁) - p) + b • ((u₂ + v₂) - q) by module]
    exact hL.convex ((mem_vadd_neg_iff_sub_mem _ _ _).mp hpL)
      ((mem_vadd_neg_iff_sub_mem _ _ _).mp hqL) ha hb hab
  have hC_fin : volume C ≠ ∞ :=
    ne_top_of_le_ne_top hK.volume_ne_top (measure_mono inter_subset_left)
  have hbm := TauCeti.mul_volume_real_rpow_add_mul_volume_real_rpow_le hn.ne'
    hAn hBn hB_meas ha hb (ne_top_of_le_ne_top hC_fin (measure_mono hsub))
  have hmono : volume.real (a • A + b • B) ^ ((Module.finrank ℝ E : ℝ)⁻¹) ≤
      volume.real C ^ ((Module.finrank ℝ E : ℝ)⁻¹) :=
    Real.rpow_le_rpow measureReal_nonneg (measureReal_mono hsub hC_fin) (by positivity)
  simpa only [one_div, smul_eq_mul, crossCovariogram_def, A, B, C] using hbm.trans hmono

/-- In positive dimension, `crossCovariogram K L` is $(1/\dim E)$-concave on `K + L` for
full-dimensional convex bodies `K` and `L`. -/
theorem isAlphaConcaveOn_crossCovariogram (hn : 0 < Module.finrank ℝ E) {K L : Set E}
    (hK : IsConvexBody K) (hL : IsConvexBody L) :
    IsAlphaConcaveOn (1 / (Module.finrank ℝ E : ℝ)) (K + L) (crossCovariogram K L) :=
  isAlphaConcaveOn_of_concaveOn (by positivity) (fun z _ ↦ crossCovariogram_nonneg K L z)
    (concaveOn_crossCovariogram_rpow hn hK hL)

/-- In positive dimension, `crossCovariogram K L` is globally $(1/\dim E)$-concave on `E` for
full-dimensional convex bodies `K` and `L`. -/
theorem isAlphaConcave_crossCovariogram (hn : 0 < Module.finrank ℝ E) {K L : Set E}
    (hK : IsConvexBody K) (hL : IsConvexBody L) :
    IsAlphaConcave (1 / (Module.finrank ℝ E : ℝ)) (crossCovariogram K L) :=
  isAlphaConcave_of_concaveOn_subset (by positivity) (crossCovariogram_nonneg K L)
    (support_crossCovariogram_subset_add K L) (concaveOn_crossCovariogram_rpow hn hK hL)

end RegularityAndConcavity

/-! ### 3. $\theta$-convolution bodies (`thetaConvolutionBody`) -/

section ThetaConvolutionBasic

variable {E : Type*} [AddCommGroup E] [MeasureSpace E]

/-- The **$\theta$-convolution body** $K +_\theta L$ of two sets `K, L ⊆ E` at level `θ ∈ ℝ` is
the superlevel set `{z ∈ K + L | θ * maxOverlap K L ≤ crossCovariogram K L z}`. -/
noncomputable def thetaConvolutionBody (θ : ℝ) (K L : Set E) : Set E :=
  {z ∈ K + L | θ * maxOverlap K L ≤ crossCovariogram K L z}

/-- Definitional unfolding of `PaperLib.Convex.thetaConvolutionBody`. -/
theorem thetaConvolutionBody_def (θ : ℝ) (K L : Set E) :
    thetaConvolutionBody θ K L =
      {z ∈ K + L | θ * maxOverlap K L ≤ crossCovariogram K L z} := by rfl

/-- Membership characterization for `PaperLib.Convex.thetaConvolutionBody`. -/
@[simp, grind =] theorem mem_thetaConvolutionBody_iff {θ : ℝ} {K L : Set E} {z : E} :
    z ∈ thetaConvolutionBody θ K L ↔
      z ∈ K + L ∧ θ * maxOverlap K L ≤ crossCovariogram K L z := Iff.rfl

/-- Every $\theta$-convolution body `thetaConvolutionBody θ K L` is contained in `K + L`. -/
theorem thetaConvolutionBody_subset_add (θ : ℝ) (K L : Set E) :
    thetaConvolutionBody θ K L ⊆ K + L := sep_subset _ _

/-- At level `θ = 0`, the $0$-convolution body coincides with the Minkowski sum `K + L`. -/
@[simp, grind =] theorem thetaConvolutionBody_zero (K L : Set E) :
    thetaConvolutionBody 0 K L = K + L := by ext z; simp [crossCovariogram_nonneg]

/-- Antitonicity of `thetaConvolutionBody` in `θ`: if `θ₁ ≤ θ₂`, then
$K +_{\theta_2} L \subseteq K +_{\theta_1} L$. -/
theorem thetaConvolutionBody_anti {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) (K L : Set E) :
    thetaConvolutionBody θ₂ K L ⊆ thetaConvolutionBody θ₁ K L := fun _ ⟨hz_add, hz_ge⟩ ↦
  ⟨hz_add, (mul_le_mul_of_nonneg_right hθ (maxOverlap_nonneg K L)).trans hz_ge⟩

/-- Right-translation equivariance: $K +_\theta (y + L) = y + (K +_\theta L)$. -/
theorem thetaConvolutionBody_vadd_right (θ : ℝ) (y : E) (K L : Set E) :
    thetaConvolutionBody θ K (y +ᵥ L) = y +ᵥ thetaConvolutionBody θ K L := by
  ext z
  have hadd : z ∈ K + (y +ᵥ L) ↔ z - y ∈ K + L := by
    simp only [Set.mem_add, mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨u, hu, _, ⟨v, hv, rfl⟩, h⟩ ↦ ⟨u, hu, v, hv, by rw [← h]; abel⟩,
      fun ⟨u, hu, v, hv, huv⟩ ↦ ⟨u, hu, y + v, ⟨v, hv, rfl⟩,
        calc u + (y + v) = (u + v) + y := by abel
          _ = z := by rw [huv, sub_add_cancel]⟩⟩
  simp only [mem_thetaConvolutionBody_iff, hadd, maxOverlap_vadd_right,
    crossCovariogram_vadd_right, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  rw [show -y + z = z - y by abel]

end ThetaConvolutionBasic

section ThetaConvolutionSymmetries

/-- Left-translation equivariance: $(x + K) +_\theta L = x + (K +_\theta L)$. -/
theorem thetaConvolutionBody_vadd_left {E : Type*} [AddCommGroup E] [MeasureSpace E]
    [MeasurableAdd E] [(volume : Measure E).IsAddLeftInvariant] (θ : ℝ) (x : E) (K L : Set E) :
    thetaConvolutionBody θ (x +ᵥ K) L = x +ᵥ thetaConvolutionBody θ K L := by
  ext z
  have hadd : z ∈ (x +ᵥ K) + L ↔ z - x ∈ K + L := by
    simp only [Set.mem_add, mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, v, hv, h⟩ ↦ ⟨u, hu, v, hv, by rw [← h]; abel⟩,
      fun ⟨u, hu, v, hv, huv⟩ ↦ ⟨x + u, ⟨u, hu, rfl⟩, v, hv,
        calc x + u + v = x + (u + v) := by abel
          _ = z := by rw [huv, add_sub_cancel]⟩⟩
  simp only [mem_thetaConvolutionBody_iff, hadd, maxOverlap_vadd_left,
    crossCovariogram_vadd_left, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  rw [show -x + z = z - x by abel]

/-- Simultaneous negation equivariance: $(-K) +_\theta (-L) = -(K +_\theta L)$. -/
theorem thetaConvolutionBody_neg_neg {E : Type*} [AddCommGroup E] [MeasureSpace E]
    [MeasurableNeg E] [(volume : Measure E).IsNegInvariant] (θ : ℝ) (K L : Set E) :
    thetaConvolutionBody θ (-K) (-L) = -thetaConvolutionBody θ K L := by
  ext z
  have hadd : z ∈ (-K) + (-L) ↔ -z ∈ K + L := by rw [← neg_add_rev, add_comm L K, Set.mem_neg]
  have hcov : crossCovariogram (-K) (-L) z = crossCovariogram K L (-z) := by
    simpa using crossCovariogram_neg_neg K L (-z)
  simp only [mem_thetaConvolutionBody_iff, Set.mem_neg, hadd, maxOverlap_neg_neg, hcov]

/-- Commutativity of `thetaConvolutionBody` under an additive left- and negation-invariant
measure: $K +_\theta L = L +_\theta K$. -/
theorem thetaConvolutionBody_comm {E : Type*} [AddCommGroup E] [MeasureSpace E]
    [MeasurableAdd E] [MeasurableNeg E] [(volume : Measure E).IsAddLeftInvariant]
    [(volume : Measure E).IsNegInvariant] (θ : ℝ) (K L : Set E) :
    thetaConvolutionBody θ K L = thetaConvolutionBody θ L K := by
  ext z; simp only [mem_thetaConvolutionBody_iff, add_comm K L, maxOverlap_comm K L,
    crossCovariogram_comm K L]

/-- Positive homogeneity of `thetaConvolutionBody`: for $c > 0$,
$(cK) +_\theta (cL) = c(K +_\theta L)$. -/
theorem thetaConvolutionBody_smul_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    {c : ℝ} (hc : 0 < c) (θ : ℝ) (K L : Set E) :
    thetaConvolutionBody θ (c • K) (c • L) = c • thetaConvolutionBody θ K L := by
  have hcn : 0 < c ^ (Module.finrank ℝ E) := pow_pos hc _
  ext z
  simp only [mem_thetaConvolutionBody_iff, ← smul_add, mem_smul_set_iff_inv_smul_mem₀ hc.ne',
    maxOverlap_smul hc]
  refine and_congr_right fun _ ↦ ?_
  have hcov : crossCovariogram (c • K) (c • L) z =
      c ^ (Module.finrank ℝ E) * crossCovariogram K L (c⁻¹ • z) := by
    conv_lhs => rw [← smul_inv_smul₀ hc.ne' z]
    exact crossCovariogram_smul hc K L (c⁻¹ • z)
  rw [hcov, show θ * (c ^ (Module.finrank ℝ E) * maxOverlap K L) =
      c ^ (Module.finrank ℝ E) * (θ * maxOverlap K L) by ring]
  exact mul_le_mul_iff_right₀ hcn

end ThetaConvolutionSymmetries

section ThetaConvolutionConvexBodies

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For full-dimensional convex bodies `K` and `L`, `thetaConvolutionBody θ K L` is compact for
every `θ : ℝ`. -/
theorem isCompact_thetaConvolutionBody {K L : Set E}
    (hK : IsConvexBody K) (hL : IsConvexBody L) (θ : ℝ) :
    IsCompact (thetaConvolutionBody θ K L) := by
  have hKL : IsConvexBody (K + L) := hK.add hL
  have hcont := continuous_crossCovariogram hK.nullMeasurableSet hK.volume_ne_top
    hL.nullMeasurableSet hL.volume_ne_top
  exact hKL.isCompact.of_isClosed_subset
    (hKL.isClosed.inter (isClosed_le continuous_const hcont))
    (thetaConvolutionBody_subset_add θ K L)

/-- For full-dimensional convex bodies `K` and `L`, `thetaConvolutionBody θ K L` is convex for
every `θ : ℝ`. -/
theorem convex_thetaConvolutionBody {K L : Set E}
    (hK : IsConvexBody K) (hL : IsConvexBody L) (θ : ℝ) :
    Convex ℝ (thetaConvolutionBody θ K L) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · intro x hx y _ a b _ _ hab; rw [Subsingleton.elim y x, ← add_smul, hab, one_smul]; exact hx
  · rcases le_or_gt θ 0 with hθ | hθ
    · have heq : thetaConvolutionBody θ K L = K + L :=
        Subset.antisymm (thetaConvolutionBody_subset_add θ K L)
          ((thetaConvolutionBody_zero K L).symm.trans_subset (thetaConvolutionBody_anti hθ K L))
      rw [heq]; exact (hK.add hL).convex
    · exact (isAlphaConcaveOn_crossCovariogram Module.finrank_pos hK hL).convex_superlevel_ge
        (mul_pos hθ (maxOverlap_pos hK hL))

/-- If full-dimensional convex bodies `K` and `L` attain `maxOverlap K L` at the origin and
`θ ≤ 1`, then `0 ∈ thetaConvolutionBody θ K L`. -/
theorem zero_mem_thetaConvolutionBody_of_maxOverlap_eq_zero {K L : Set E}
    (hK : IsConvexBody K) (hL : IsConvexBody L) {θ : ℝ} (hθ : θ ≤ 1)
    (hmax : maxOverlap K L = crossCovariogram K L 0) : (0 : E) ∈ thetaConvolutionBody θ K L :=
  ⟨interior_subset (zero_mem_interior_add_of_maxOverlap_eq_zero hK hL hmax), by
    calc θ * maxOverlap K L ≤ 1 * maxOverlap K L :=
          mul_le_mul_of_nonneg_right hθ (maxOverlap_nonneg K L)
      _ = crossCovariogram K L 0 := by rw [one_mul, hmax]⟩

/-- If full-dimensional convex bodies `K` and `L` attain `maxOverlap K L` at the origin and
`θ < 1`, then `0 ∈ interior (thetaConvolutionBody θ K L)`. -/
theorem zero_mem_interior_thetaConvolutionBody_of_maxOverlap_eq_zero {K L : Set E}
    (hK : IsConvexBody K) (hL : IsConvexBody L) {θ : ℝ} (hθ : θ < 1)
    (hmax : maxOverlap K L = crossCovariogram K L 0) :
    (0 : E) ∈ interior (thetaConvolutionBody θ K L) := by
  have hcont := continuous_crossCovariogram hK.nullMeasurableSet hK.volume_ne_top
    hL.nullMeasurableSet hL.volume_ne_top
  let U : Set E := interior (K + L) ∩ {z : E | θ * maxOverlap K L < crossCovariogram K L z}
  have hU_open : IsOpen U := isOpen_interior.inter (isOpen_lt continuous_const hcont)
  have hU_sub : U ⊆ thetaConvolutionBody θ K L := fun z ⟨hz1, hz2⟩ ↦ ⟨interior_subset hz1, hz2.le⟩
  refine interior_maximal hU_sub hU_open
    ⟨zero_mem_interior_add_of_maxOverlap_eq_zero hK hL hmax, ?_⟩
  change θ * maxOverlap K L < crossCovariogram K L 0
  rw [← hmax]; exact (mul_lt_mul_of_pos_right hθ (maxOverlap_pos hK hL)).trans_eq (one_mul _)

/-- For full-dimensional convex bodies `K` and `L` and any `θ` with `0 ≤ θ` and `θ < 1`,
`thetaConvolutionBody θ K L` is a full-dimensional convex body. -/
theorem isConvexBody_thetaConvolutionBody {K L : Set E}
    (hK : IsConvexBody K) (hL : IsConvexBody L) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) :
    IsConvexBody (thetaConvolutionBody θ K L) := by
  rcases hθ₀.eq_or_lt with rfl | _
  · rw [thetaConvolutionBody_zero]; exact hK.add hL
  · refine ⟨convex_thetaConvolutionBody hK hL θ, isCompact_thetaConvolutionBody hK hL θ, ?_⟩
    obtain ⟨x₀, hx₀⟩ := exists_vadd_maxOverlap_eq_zero hK hL
    have h0_int := zero_mem_interior_thetaConvolutionBody_of_maxOverlap_eq_zero
      (hK.vadd x₀) hL hθ₁ hx₀
    rw [thetaConvolutionBody_vadd_left] at h0_int
    have hmem : (-x₀) ∈
        (Homeomorph.addLeft (-x₀)) '' interior (x₀ +ᵥ thetaConvolutionBody θ K L) :=
      ⟨0, h0_int, by simp⟩
    have himg : (Homeomorph.addLeft (-x₀)) '' (x₀ +ᵥ thetaConvolutionBody θ K L) =
        thetaConvolutionBody θ K L := by
      ext y; simp [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    rw [Homeomorph.image_interior, himg] at hmem; exact ⟨-x₀, hmem⟩

/-- **Monotonicity of normalized $\theta$-convolution bodies** (Alonso-Gutiérrez, Jiménez, and
Villa): if full-dimensional convex bodies `K, L` in positive dimension satisfy
`maxOverlap K L = crossCovariogram K L 0`, then
$(1 - \theta^{1/\dim E})^{-1} (K +_\theta L)$ is increasing in $\theta \in [0, 1)$. -/
theorem inv_one_sub_rpow_smul_thetaConvolutionBody_mono (hn : 0 < Module.finrank ℝ E)
    {K L : Set E} (hK : IsConvexBody K) (hL : IsConvexBody L)
    (hmax : maxOverlap K L = crossCovariogram K L 0) {θ₁ θ₂ : ℝ}
    (hθ₁ : 0 ≤ θ₁) (hθ₁₂ : θ₁ ≤ θ₂) (hθ₂ : θ₂ < 1) :
    (1 - θ₁ ^ (1 / (Module.finrank ℝ E : ℝ)))⁻¹ • thetaConvolutionBody θ₁ K L ⊆
      (1 - θ₂ ^ (1 / (Module.finrank ℝ E : ℝ)))⁻¹ • thetaConvolutionBody θ₂ K L := by
  set α : ℝ := 1 / (Module.finrank ℝ E : ℝ); have hα : 0 < α := by positivity
  have hθ₂₀ : 0 ≤ θ₂ := hθ₁.trans hθ₁₂
  set t₁ : ℝ := θ₁ ^ α; set t₂ : ℝ := θ₂ ^ α
  have ht₁₂ : t₁ ≤ t₂ := Real.rpow_le_rpow hθ₁ hθ₁₂ hα.le
  have ht₂_lt : t₂ < 1 := Real.rpow_lt_one hθ₂₀ hθ₂ hα
  have h1t₂_pos : 0 < 1 - t₂ := sub_pos.mpr ht₂_lt
  have h1t₁_pos : 0 < 1 - t₁ := by linarith
  rintro _ ⟨z₁, ⟨hz₁_add, hz₁_ge⟩, rfl⟩
  set lam : ℝ := (1 - t₂) / (1 - t₁)
  have hlam₀ : 0 ≤ lam := (div_pos h1t₂_pos h1t₁_pos).le
  have h1lam₀ : 0 ≤ 1 - lam := sub_nonneg.mpr ((div_le_one h1t₁_pos).mpr (by linarith))
  have hz₀_add : (0 : E) ∈ K + L :=
    interior_subset (zero_mem_interior_add_of_maxOverlap_eq_zero hK hL hmax)
  have hmem_add : lam • z₁ ∈ K + L := by
    simpa using (hK.add hL).convex hz₀_add hz₁_add h1lam₀ hlam₀ (sub_add_cancel 1 lam)
  refine ⟨lam • z₁, ⟨hmem_add, ?_⟩, ?_⟩
  · set M : ℝ := maxOverlap K L; have hM : 0 ≤ M := maxOverlap_nonneg K L
    have hconc := (concaveOn_crossCovariogram_rpow hn hK hL).2 hz₀_add hz₁_add h1lam₀ hlam₀
      (sub_add_cancel 1 lam)
    dsimp only [smul_eq_mul] at hconc; rw [smul_zero, zero_add, ← hmax] at hconc
    have hz₁_rpow : t₁ * M ^ α ≤ (crossCovariogram K L z₁) ^ α :=
      (Real.mul_rpow hθ₁ hM).symm.trans_le (Real.rpow_le_rpow (mul_nonneg hθ₁ hM) hz₁_ge hα.le)
    have hcomb : (θ₂ * M) ^ α ≤ (crossCovariogram K L (lam • z₁)) ^ α := by
      calc (θ₂ * M) ^ α = t₂ * M ^ α := Real.mul_rpow hθ₂₀ hM
        _ = ((1 - lam) + lam * t₁) * M ^ α := by
            congr 1; dsimp [lam]; field_simp [h1t₁_pos.ne']; ring
        _ = (1 - lam) * M ^ α + lam * (t₁ * M ^ α) := by ring
        _ ≤ (1 - lam) * M ^ α + lam * (crossCovariogram K L z₁) ^ α :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hz₁_rpow hlam₀)
        _ ≤ (crossCovariogram K L (lam • z₁)) ^ α := hconc
    exact (Real.rpow_le_rpow_iff (mul_nonneg hθ₂₀ hM)
      (crossCovariogram_nonneg K L (lam • z₁)) hα).mp hcomb
  · dsimp only; rw [smul_smul]; congr 1; dsimp [lam]; field_simp [h1t₂_pos.ne', h1t₁_pos.ne']

/-- If full-dimensional convex bodies `K` and `L` in positive dimension satisfy
`maxOverlap K L = crossCovariogram K L 0`, then for every `θ ∈ [0, 1]`,
$(1 - \theta^{1/\dim E})(K + L) \subseteq K +_\theta L$. -/
theorem one_sub_rpow_smul_add_subset_thetaConvolutionBody (hn : 0 < Module.finrank ℝ E)
    {K L : Set E} (hK : IsConvexBody K) (hL : IsConvexBody L)
    (hmax : maxOverlap K L = crossCovariogram K L 0) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) :
    (1 - θ ^ (1 / (Module.finrank ℝ E : ℝ))) • (K + L) ⊆ thetaConvolutionBody θ K L := by
  set α : ℝ := 1 / (Module.finrank ℝ E : ℝ); have hα : 0 < α := by positivity
  set t : ℝ := θ ^ α
  have ht₀ : 0 ≤ t := Real.rpow_nonneg hθ.1 α
  have ht₁ : 0 ≤ 1 - t := sub_nonneg.mpr (Real.rpow_le_one hθ.1 hθ.2 hα.le)
  have hz₀_add : (0 : E) ∈ K + L :=
    interior_subset (zero_mem_interior_add_of_maxOverlap_eq_zero hK hL hmax)
  rintro _ ⟨z, hz_add, rfl⟩
  refine ⟨by simpa using (hK.add hL).convex hz₀_add hz_add ht₀ ht₁ (add_sub_cancel t 1), ?_⟩
  set M : ℝ := maxOverlap K L; have hM : 0 ≤ M := maxOverlap_nonneg K L
  have hconc := (concaveOn_crossCovariogram_rpow hn hK hL).2 hz₀_add hz_add ht₀ ht₁
    (add_sub_cancel t 1)
  dsimp only [smul_eq_mul] at hconc; rw [smul_zero, zero_add, ← hmax] at hconc
  have hnonneg : 0 ≤ (1 - t) * (crossCovariogram K L z) ^ α :=
    mul_nonneg ht₁ (Real.rpow_nonneg (crossCovariogram_nonneg K L z) α)
  have hrpow : (θ * M) ^ α ≤ (crossCovariogram K L ((1 - t) • z)) ^ α := by
    calc (θ * M) ^ α = t * M ^ α := Real.mul_rpow hθ.1 hM
      _ ≤ t * M ^ α + (1 - t) * (crossCovariogram K L z) ^ α := le_add_of_nonneg_right hnonneg
      _ ≤ (crossCovariogram K L ((1 - t) • z)) ^ α := hconc
  exact (Real.rpow_le_rpow_iff (mul_nonneg hθ.1 hM)
    (crossCovariogram_nonneg K L ((1 - t) • z)) hα).mp hrpow

/-- **Baseline Brunn–Minkowski inequality for $\theta$-convolution bodies**: for full-dimensional
convex bodies `K` and `L` in positive dimension and any `θ ∈ [0, 1]`,
$(1 - \theta^{1/\dim E})(\mathrm{vol}(K)^{1/\dim E} + \mathrm{vol}(L)^{1/\dim E}) \le
\mathrm{vol}(K +_\theta L)^{1/\dim E}$. -/
theorem one_sub_rpow_mul_add_le_volumeReal_thetaConvolutionBody_rpow (hn : 0 < Module.finrank ℝ E)
    {K L : Set E} (hK : IsConvexBody K) (hL : IsConvexBody L) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) :
    (1 - θ ^ (1 / (Module.finrank ℝ E : ℝ))) *
        ((volume.real K) ^ (1 / (Module.finrank ℝ E : ℝ)) +
          (volume.real L) ^ (1 / (Module.finrank ℝ E : ℝ))) ≤
      (volume.real (thetaConvolutionBody θ K L)) ^ (1 / (Module.finrank ℝ E : ℝ)) := by
  obtain ⟨x₀, hx₀⟩ := exists_vadd_maxOverlap_eq_zero hK hL
  set K' : Set E := x₀ +ᵥ K; have hK' : IsConvexBody K' := hK.vadd x₀
  set α : ℝ := 1 / (Module.finrank ℝ E : ℝ); have hα : 0 < α := by positivity
  set t : ℝ := θ ^ α
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr (Real.rpow_le_one hθ.1 hθ.2 hα.le)
  have hsub := one_sub_rpow_smul_add_subset_thetaConvolutionBody hn hK' hL hx₀ hθ
  have hvol_le : volume.real ((1 - t) • (K' + L)) ≤ volume.real (thetaConvolutionBody θ K' L) :=
    measureReal_mono hsub (isCompact_thetaConvolutionBody hK' hL θ).measure_lt_top.ne
  have hvol_vadd : volume.real (thetaConvolutionBody θ K' L) =
      volume.real (thetaConvolutionBody θ K L) := by
    rw [thetaConvolutionBody_vadd_left, measureReal_def, measureReal_def, measure_vadd]
  rw [volumeReal_smul_nonneg h1t (K' + L), hvol_vadd] at hvol_le
  have hrpow_le := Real.rpow_le_rpow
    (mul_nonneg (pow_nonneg h1t _) measureReal_nonneg) hvol_le hα.le
  rw [Real.mul_rpow (pow_nonneg h1t _) measureReal_nonneg,
    show α = (Module.finrank ℝ E : ℝ)⁻¹ from one_div _,
    Real.pow_rpow_inv_natCast h1t hn.ne'] at hrpow_le
  have hbm := TauCeti.volume_real_rpow_add_volume_real_rpow_le hn.ne'
    hK'.nonempty hL.nonempty hL.nullMeasurableSet (hK'.add hL).volume_ne_top
  have hvolK' : volume.real K' = volume.real K := by
    dsimp [K']; rw [measureReal_def, measureReal_def, measure_vadd]
  rw [hvolK'] at hbm
  have hfin := (mul_le_mul_of_nonneg_left hbm h1t).trans hrpow_le
  simpa only [α, one_div] using hfin

end ThetaConvolutionConvexBodies

/-! ### 4. Concrete 1D benchmark lemmas and sharpness witnesses -/

section RealBenchmarks

private lemma vadd_neg_Icc_zero_one : (1 : ℝ) +ᵥ (-Icc (0 : ℝ) 1) = Icc (0 : ℝ) 1 := by
  ext x; simp only [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_neg, Set.mem_Icc]
  exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Explicit cross covariogram of `[0, 1] ⊂ ℝ` with itself:
$g_{[0, 1], [0, 1]}(z) = \max(0, 1 - |z - 1|)$. -/
theorem crossCovariogram_Icc_zero_one (z : ℝ) :
    crossCovariogram (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) z = max 0 (1 - |z - 1|) :=
  calc crossCovariogram (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) z
      = crossCovariogram (Icc (0 : ℝ) 1) ((1 : ℝ) +ᵥ (-Icc (0 : ℝ) 1)) z := by
        rw [vadd_neg_Icc_zero_one]
    _ = crossCovariogram (Icc (0 : ℝ) 1) (-Icc (0 : ℝ) 1) (z - 1) :=
        crossCovariogram_vadd_right _ _ _ _
    _ = max 0 (1 - |z - 1|) := by rw [crossCovariogram_neg_right, covariogram_Icc_zero_one]

/-- The maximum overlap of `[0, 1] ⊂ ℝ` with itself equals `1`. -/
@[simp, grind =] theorem maxOverlap_Icc_zero_one :
    maxOverlap (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) = 1 :=
  calc maxOverlap (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)
      = maxOverlap (Icc (0 : ℝ) 1) ((1 : ℝ) +ᵥ (-Icc (0 : ℝ) 1)) := by rw [vadd_neg_Icc_zero_one]
    _ = 1 := by
        rw [maxOverlap_vadd_right, maxOverlap_neg_right isCompact_Icc.measure_lt_top.ne,
          Real.volume_real_Icc]
        norm_num

/-- Explicit $\theta$-convolution body of `[0, 1] ⊂ ℝ` with itself for `θ ∈ [0, 1]`:
$[0, 1] +_\theta [0, 1] = [\theta, 2 - \theta]$. -/
theorem thetaConvolutionBody_Icc_zero_one {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    thetaConvolutionBody θ (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) = Icc θ (2 - θ) := by
  have hadd : Icc (0 : ℝ) 1 + Icc (0 : ℝ) 1 = Icc (0 : ℝ) 2 := by
    simpa [zero_add, one_add_one_eq_two] using Icc_add_Icc (zero_le_one' ℝ) (zero_le_one' ℝ)
  ext z
  rw [mem_thetaConvolutionBody_iff, hadd, maxOverlap_Icc_zero_one, mul_one,
    crossCovariogram_Icc_zero_one]
  rcases hθ.1.eq_or_lt with rfl | hθ_pos
  · simp
  · constructor
    · rintro ⟨_, hle⟩
      have h1 : θ ≤ 1 - |z - 1| := (le_max_iff.mp hle).elim (fun h0 ↦ by linarith) id
      have habs := abs_le.mp (by linarith : |z - 1| ≤ 1 - θ)
      exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
    · rintro ⟨hz1, hz2⟩
      refine ⟨⟨by linarith [hθ_pos], by linarith [hθ_pos]⟩, ?_⟩
      have habs : |z - 1| ≤ 1 - θ := abs_le.mpr ⟨by linarith, by linarith⟩
      exact le_max_of_le_right (by linarith)

/-- Sharpness of `θ < 1` in `PaperLib.Convex.isConvexBody_thetaConvolutionBody`: at `θ = 1`,
`thetaConvolutionBody 1 [0, 1] [0, 1] = {1}` is not a full-dimensional convex body in `ℝ`. -/
theorem not_isConvexBody_thetaConvolutionBody_one_Icc_zero_one :
    ¬ IsConvexBody (thetaConvolutionBody 1 (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)) := by
  have heq : thetaConvolutionBody 1 (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) = {(1 : ℝ)} := by
    rw [thetaConvolutionBody_Icc_zero_one ⟨zero_le_one, le_rfl⟩, show (2 : ℝ) - 1 = 1 by norm_num,
      Icc_self]
  rw [heq]; exact not_isConvexBody_singleton (1 : ℝ)

/-- Sharpness of `maxOverlap K L = crossCovariogram K L 0` in
`PaperLib.Convex.zero_mem_thetaConvolutionBody_of_maxOverlap_eq_zero`: for `K = L = [0, 1] ⊂ ℝ`,
`0 ∉ thetaConvolutionBody (1 / 2) [0, 1] [0, 1]`. -/
theorem zero_notMem_thetaConvolutionBody_half_Icc_zero_one :
    (0 : ℝ) ∉ thetaConvolutionBody (1 / 2) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
  rw [thetaConvolutionBody_Icc_zero_one ⟨by norm_num, by norm_num⟩, Set.mem_Icc]; norm_num

end RealBenchmarks

end PaperLib.Convex
