module

public import PaperLib.Analysis.SeipSamplingInterpolation.BeurlingDensity.Density
public import PaperLib.Analysis.SeipSamplingInterpolation.BeurlingDensity.UniformlyDiscrete
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Topology.MetricSpace.Cover

import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Uniform Beurling Density of Planar Lattices in `ℂ`

This module establishes uniform discreteness, covering radii, closed-disk count bounds, and exact
lower and upper planar Beurling densities directly on Mathlib's canonical lattice carriers in `ℂ`:
two-generator integer spans `Submodule.span ℤ ({ω₁, ω₂} : Set ℂ)` with
`(starRingEnd ℂ ω₁ * ω₂).im ≠ 0`, general full real `ℤ`-lattices `L : Submodule ℤ ℂ`
(`[DiscreteTopology L] [IsZLattice ℝ L]`), elliptic `PeriodPair.lattice`, and scaled Gaussian
lattices `Submodule.span ℤ ({a, Complex.I * a} : Set ℂ)`.

## Main declarations

- `Complex.mem_span_int_pair_iff`, `Complex.infinite_span_int_pair`,
  `Complex.isUniformlyDiscrete_span_int_pair`, `Complex.hasBoundedDiskCounts_span_int_pair`,
  `Complex.exists_dist_le_span_int_pair`, `Complex.isCover_span_int_pair`,
  `Complex.lowerBeurlingDensity_span_int_pair`, `Complex.upperBeurlingDensity_span_int_pair`:
  geometry and exact uniform Beurling density `|(starRingEnd ℂ ω₁ * ω₂).im|⁻¹` of
  `(Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ)`.
- `Complex.isUniformlyDiscrete_zLattice`, `Complex.hasBoundedDiskCounts_zLattice`,
  `Complex.lowerBeurlingDensity_zLattice`, `Complex.upperBeurlingDensity_zLattice`:
  uniform discreteness and exact uniform Beurling density `(ZLattice.covolume L)⁻¹` of any full
  `ℤ`-lattice `L : Submodule ℤ ℂ`.
- `Complex.isUniformlyDiscrete_periodPair_lattice`,
  `Complex.hasBoundedDiskCounts_periodPair_lattice`, `Complex.covolume_periodPair_lattice`,
  `Complex.lowerBeurlingDensity_periodPair_lattice`,
  `Complex.upperBeurlingDensity_periodPair_lattice`: specialization to `PeriodPair.lattice`.
- `Complex.infinite_span_int_I_mul`, `Complex.isUniformlyDiscreteWith_span_int_I_mul`,
  `Complex.exists_dist_le_span_int_I_mul`, `Complex.isCover_span_int_I_mul`,
  `Complex.hasBoundedDiskCounts_span_int_I_mul`, `Complex.lowerBeurlingDensity_span_int_I_mul`,
  `Complex.upperBeurlingDensity_span_int_I_mul`: scaled Gaussian lattice (`‖a‖⁻¹ ^ 2`).
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set
open scoped NNReal ENNReal Topology

namespace Complex

/-- Explicit integer-coordinate characterization of membership in the `ℤ`-submodule of `ℂ` spanned
by `{ω₁, ω₂}`. -/
theorem mem_span_int_pair_iff {ω₁ ω₂ z : ℂ} :
    z ∈ Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) ↔ ∃ m n : ℤ, z = (m : ℂ) * ω₁ + (n : ℂ) * ω₂ := by
  rw [Submodule.mem_span_pair]
  simp only [zsmul_eq_mul, eq_comm]

private noncomputable def latticeLinearMap (ω₁ ω₂ : ℂ) : ℂ →ₗ[ℝ] ℂ where
  toFun z := z.re • ω₁ + z.im • ω₂
  map_add' z w := by simp [add_smul]; abel
  map_smul' c z := by simp [mul_smul, smul_add]

private lemma det_latticeLinearMap (ω₁ ω₂ : ℂ) :
    LinearMap.det (latticeLinearMap ω₁ ω₂) = (starRingEnd ℂ ω₁ * ω₂).im := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, latticeLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
    Complex.coe_basisOneI_repr, Complex.coe_basisOneI, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, one_smul, zero_smul, add_zero,
    zero_add, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private noncomputable def latticeLinearEquiv {ω₁ ω₂ : ℂ}
    (hω : (starRingEnd ℂ ω₁ * ω₂).im ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  ((latticeLinearMap ω₁ ω₂).equivOfDetNeZero
    (by rwa [det_latticeLinearMap])).toContinuousLinearEquiv

private lemma latticeLinearEquiv_apply {ω₁ ω₂ : ℂ} (hω : (starRingEnd ℂ ω₁ * ω₂).im ≠ 0)
    (z : ℂ) : latticeLinearEquiv hω z = z.re • ω₁ + z.im • ω₂ := rfl

private lemma gaussianInt_norm_ge_one {m n : ℤ} (hmn : m ≠ 0 ∨ n ≠ 0) :
    (1 : ℝ) ≤ ‖(m : ℂ) + (n : ℂ) * I‖ := by
  have hsq : (1 : ℝ) ≤ (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by
    have hpos : (1 : ℤ) ≤ m ^ 2 + n ^ 2 := by
      rcases hmn with hm | hn
      · have := sq_pos_of_ne_zero hm; have := sq_nonneg n; omega
      · have := sq_pos_of_ne_zero hn; have := sq_nonneg m; omega
    exact_mod_cast hpos
  have hnorm : ‖(m : ℂ) + (n : ℂ) * I‖ = Real.sqrt ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) := by
    have hcast : (m : ℂ) + (n : ℂ) * I = ((m : ℝ) : ℂ) + ((n : ℝ) : ℂ) * I := by simp
    rw [hcast, Complex.norm_add_mul_I]
  rw [← Real.sqrt_one, hnorm]
  exact Real.sqrt_le_sqrt hsq

/-- Every non-degenerate planar lattice `Submodule.span ℤ ({ω₁, ω₂} : Set ℂ)` with
`(starRingEnd ℂ ω₁ * ω₂).im ≠ 0` is infinite. -/
theorem infinite_span_int_pair {ω₁ ω₂ : ℂ} (hω : (starRingEnd ℂ ω₁ * ω₂).im ≠ 0) :
    (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ).Infinite := by
  have hω₁ : ω₁ ≠ 0 := fun h0 ↦ by simp [h0] at hω
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℤ ↦ (m : ℂ) * ω₁)
    (fun _ _ heq ↦ Int.cast_injective (mul_right_cancel₀ hω₁ heq)) fun m ↦ ?_
  rw [SetLike.mem_coe, mem_span_int_pair_iff]
  exact ⟨m, 0, by simp⟩

/-- Every non-degenerate planar lattice `Submodule.span ℤ ({ω₁, ω₂} : Set ℂ)` is uniformly
discrete in `ℂ`. -/
theorem isUniformlyDiscrete_span_int_pair {ω₁ ω₂ : ℂ} (hω : (starRingEnd ℂ ω₁ * ω₂).im ≠ 0) :
    Metric.IsUniformlyDiscrete (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) := by
  let e := latticeLinearEquiv hω
  have hnorm_pos : 0 < ‖(e.symm : ℂ →L[ℝ] ℂ)‖ := norm_pos_iff.mpr fun hzero ↦ by
    have h1 : (e.symm : ℂ →L[ℝ] ℂ) (e 1) = 0 := by rw [hzero]; simp
    exact one_ne_zero (e.symm_apply_apply (1 : ℂ) ▸ h1)
  rw [Metric.isUniformlyDiscrete_iff]
  refine ⟨‖(e.symm : ℂ →L[ℝ] ℂ)‖⁻¹, inv_pos.mpr hnorm_pos, fun x hx y hy hxy ↦ ?_⟩
  obtain ⟨m, n, hmn_eq⟩ := mem_span_int_pair_iff.mp (Submodule.sub_mem _ hx hy)
  have hmn_ne : m ≠ 0 ∨ n ≠ 0 := by
    by_contra! h0; exact hxy (sub_eq_zero.mp (by simp [hmn_eq, h0.1, h0.2]))
  let u : ℂ := (m : ℂ) + (n : ℂ) * I
  have heu : e u = x - y := by rw [latticeLinearEquiv_apply, hmn_eq]; simp [u, Complex.real_smul]
  have hbound : ‖u‖ ≤ ‖(e.symm : ℂ →L[ℝ] ℂ)‖ * ‖e u‖ := by
    simpa [e.symm_apply_apply u] using (e.symm : ℂ →L[ℝ] ℂ).le_opNorm (e u)
  rw [heu, ← dist_eq_norm] at hbound
  exact (inv_le_iff_one_le_mul₀' hnorm_pos).mpr ((gaussianInt_norm_ge_one hmn_ne).trans hbound)

/-- Every non-degenerate planar lattice `Submodule.span ℤ ({ω₁, ω₂} : Set ℂ)` has bounded
closed-disk counts. -/
theorem hasBoundedDiskCounts_span_int_pair {ω₁ ω₂ : ℂ} (hω : (starRingEnd ℂ ω₁ * ω₂).im ≠ 0) :
    HasBoundedDiskCounts (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) :=
  (isUniformlyDiscrete_span_int_pair hω).hasBoundedDiskCounts

private def unitHalfOpenSquare : Set ℂ :=
  {z : ℂ | z.re ∈ Ico (0 : ℝ) 1 ∧ z.im ∈ Ico (0 : ℝ) 1}

private noncomputable def latticeTile (ω₁ ω₂ : ℂ) : Set ℂ :=
  latticeLinearMap ω₁ ω₂ '' unitHalfOpenSquare

private lemma volume_unitHalfOpenSquare : volume unitHalfOpenSquare = 1 := by
  have hbox : unitHalfOpenSquare =
      Complex.measurableEquivRealProd ⁻¹' (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) := by
    ext z; simp [unitHalfOpenSquare, Complex.measurableEquivRealProd]
  rw [hbox, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, mul_one]

private lemma volume_latticeTile (ω₁ ω₂ : ℂ) :
    volume (latticeTile ω₁ ω₂) = ENNReal.ofReal |(starRingEnd ℂ ω₁ * ω₂).im| := by
  rw [latticeTile, Measure.addHaar_image_linearMap, det_latticeLinearMap,
    volume_unitHalfOpenSquare, mul_one]

private lemma measurableSet_latticeTile {ω₁ ω₂ : ℂ} (hω : (starRingEnd ℂ ω₁ * ω₂).im ≠ 0) :
    MeasurableSet (latticeTile ω₁ ω₂) := by
  have hmeas_sq : MeasurableSet unitHalfOpenSquare := by
    have hbox : unitHalfOpenSquare =
        Complex.measurableEquivRealProd ⁻¹' (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) := by
      ext z; simp [unitHalfOpenSquare, Complex.measurableEquivRealProd]
    exact hbox ▸
      Complex.measurableEquivRealProd.measurable (measurableSet_Ico.prod measurableSet_Ico)
  exact (latticeLinearEquiv hω).toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hmeas_sq

private lemma norm_le_of_mem_latticeTile {ω₁ ω₂ u : ℂ} (hu : u ∈ latticeTile ω₁ ω₂) :
    ‖u‖ ≤ ‖ω₁‖ + ‖ω₂‖ := by
  obtain ⟨w, ⟨hw_re, hw_im⟩, rfl⟩ := hu
  simp only [latticeLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  calc ‖w.re • ω₁ + w.im • ω₂‖ ≤ ‖w.re • ω₁‖ + ‖w.im • ω₂‖ := norm_add_le _ _
    _ = |w.re| * ‖ω₁‖ + |w.im| * ‖ω₂‖ := by simp [Real.norm_eq_abs]
    _ ≤ 1 * ‖ω₁‖ + 1 * ‖ω₂‖ := add_le_add
        (by rw [abs_of_nonneg hw_re.1]; exact mul_le_mul_of_nonneg_right hw_re.2.le (norm_nonneg _))
        (by rw [abs_of_nonneg hw_im.1]; exact mul_le_mul_of_nonneg_right hw_im.2.le (norm_nonneg _))
    _ = ‖ω₁‖ + ‖ω₂‖ := by ring

private lemma exists_tile_mem_of_span_int_pair {ω₁ ω₂ : ℂ}
    (hω : (starRingEnd ℂ ω₁ * ω₂).im ≠ 0) (z : ℂ) :
    ∃ w ∈ (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ), z - w ∈ latticeTile ω₁ ω₂ := by
  let e := latticeLinearEquiv hω
  let c := e.symm z
  let m : ℤ := ⌊c.re⌋
  let n : ℤ := ⌊c.im⌋
  refine ⟨(m : ℂ) * ω₁ + (n : ℂ) * ω₂, mem_span_int_pair_iff.mpr ⟨m, n, rfl⟩,
    ((c.re - m : ℝ) : ℂ) + ((c.im - n : ℝ) : ℂ) * I, ?_, ?_⟩
  · have hre : c.re - m ∈ Ico (0 : ℝ) 1 :=
      ⟨by linarith [Int.floor_le c.re], by linarith [Int.lt_floor_add_one c.re]⟩
    have him : c.im - n ∈ Ico (0 : ℝ) 1 :=
      ⟨by linarith [Int.floor_le c.im], by linarith [Int.lt_floor_add_one c.im]⟩
    simpa [unitHalfOpenSquare] using And.intro hre him
  · rw [← e.apply_symm_apply z, latticeLinearEquiv_apply]
    simp only [latticeLinearMap, LinearMap.coe_mk, AddHom.coe_mk, add_re, ofReal_re, mul_re, I_re,
      mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero, add_im, mul_im, zero_add,
      Complex.real_smul]
    push_cast; ring

private lemma pairwiseDisjoint_latticeTiles {ω₁ ω₂ : ℂ}
    (hω : (starRingEnd ℂ ω₁ * ω₂).im ≠ 0) :
    (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ).PairwiseDisjoint
      fun w ↦ (w + ·) '' latticeTile ω₁ ω₂ := by
  intro w₁ hw₁ w₂ hw₂ hw_ne
  refine Set.disjoint_left.mpr ?_
  rintro z ⟨_, ⟨q₁, hq₁, rfl⟩, rfl⟩ ⟨_, ⟨q₂, hq₂, rfl⟩, heq⟩
  apply hw_ne
  obtain ⟨m₁, n₁, rfl⟩ := mem_span_int_pair_iff.mp hw₁
  obtain ⟨m₂, n₂, rfl⟩ := mem_span_int_pair_iff.mp hw₂
  let e := latticeLinearEquiv hω
  have hL : ∀ (m n : ℤ) (q : ℂ), (m : ℂ) * ω₁ + (n : ℂ) * ω₂ + latticeLinearMap ω₁ ω₂ q =
      e (((m : ℝ) + q.re : ℝ) + ((n : ℝ) + q.im : ℝ) * I) := fun m n q ↦ by
    simp [e, latticeLinearEquiv_apply, latticeLinearMap, Complex.real_smul]; ring
  have heq' : (m₂ : ℂ) * ω₁ + (n₂ : ℂ) * ω₂ + latticeLinearMap ω₁ ω₂ q₂ =
      (m₁ : ℂ) * ω₁ + (n₁ : ℂ) * ω₂ + latticeLinearMap ω₁ ω₂ q₁ := heq
  have hinj := e.injective ((hL m₂ n₂ q₂).symm.trans (heq'.trans (hL m₁ n₁ q₁)))
  have hre : (m₂ : ℝ) + q₂.re = (m₁ : ℝ) + q₁.re := by simpa using congrArg Complex.re hinj
  have him : (n₂ : ℝ) + q₂.im = (n₁ : ℝ) + q₁.im := by simpa using congrArg Complex.im hinj
  have int_eq : ∀ {a b : ℤ} {x y : ℝ}, x ∈ Ico (0 : ℝ) 1 → y ∈ Ico (0 : ℝ) 1 →
      (b : ℝ) + y = (a : ℝ) + x → a = b := fun {a b x y} hx hy hxy ↦ by
    have hlt1 : (a : ℝ) - (b : ℝ) < 1 := by linarith [hx.1, hy.2]
    have hgt1 : (-1 : ℝ) < (a : ℝ) - (b : ℝ) := by linarith [hx.2, hy.1]
    have hi1 : a - b < (1 : ℤ) := by exact_mod_cast hlt1
    have hi2 : (-1 : ℤ) < a - b := by exact_mod_cast hgt1
    omega
  rw [int_eq hq₁.1 hq₂.1 hre, int_eq hq₁.2 hq₂.2 him]

/-- Covering radius of a non-degenerate planar lattice: every `z : ℂ` lies within distance
`‖ω₁‖ + ‖ω₂‖` of some point in `Submodule.span ℤ ({ω₁, ω₂} : Set ℂ)`. -/
theorem exists_dist_le_span_int_pair {ω₁ ω₂ : ℂ} (hω : (starRingEnd ℂ ω₁ * ω₂).im ≠ 0)
    (z : ℂ) : ∃ w ∈ (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ), dist z w ≤ ‖ω₁‖ + ‖ω₂‖ :=
  let ⟨w, hw, htile⟩ := exists_tile_mem_of_span_int_pair hω z
  ⟨w, hw, (dist_eq_norm z w).trans_le (norm_le_of_mem_latticeTile htile)⟩

/-- Metric cover formulation of `exists_dist_le_span_int_pair` (`Metric.IsCover`). -/
theorem isCover_span_int_pair {ω₁ ω₂ : ℂ} (hω : (starRingEnd ℂ ω₁ * ω₂).im ≠ 0) :
    Metric.IsCover (Real.toNNReal (‖ω₁‖ + ‖ω₂‖)) Set.univ
      (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) := by
  rw [Metric.isCover_iff_subset_iUnion_closedBall]
  intro z _
  obtain ⟨w, hw, hdist⟩ := exists_dist_le_span_int_pair hω z
  exact mem_iUnion₂.mpr ⟨w, hw, by
    rw [mem_closedBall, Real.coe_toNNReal _ (by positivity)]; exact hdist⟩

private lemma span_int_pair_ncard_bounds {ω₁ ω₂ : ℂ} (hω : (starRingEnd ℂ ω₁ * ω₂).im ≠ 0)
    (z : ℂ) {r : ℝ} (hr : ‖ω₁‖ + ‖ω₂‖ < r) :
    let Λ : Set ℂ := Submodule.span ℤ ({ω₁, ω₂} : Set ℂ)
    let d := ‖ω₁‖ + ‖ω₂‖
    let V := |(starRingEnd ℂ ω₁ * ω₂).im|
    Real.pi * (r - d) ^ 2 ≤ ((Λ ∩ closedBall z r).ncard : ℝ) * V ∧
      ((Λ ∩ closedBall z r).ncard : ℝ) * V ≤ Real.pi * (r + d) ^ 2 := by
  intro Λ d V
  have hV_pos : 0 < V := abs_pos.mpr hω
  have hrd_pos : 0 < r - d := sub_pos.mpr hr
  have hfin : (Λ ∩ closedBall z r).Finite :=
    (hasBoundedDiskCounts_span_int_pair hω).finite_inter_closedBall z r
  let F := hfin.toFinset
  have hdisj : (F : Set ℂ).PairwiseDisjoint fun w ↦ (w + ·) '' latticeTile ω₁ ω₂ :=
    (pairwiseDisjoint_latticeTiles hω).subset fun w hw ↦ (hfin.mem_toFinset.mp hw).1
  have hmeas_tr : ∀ w : ℂ, MeasurableSet ((w + ·) '' latticeTile ω₁ ω₂) := fun w ↦
    (Homeomorph.addLeft w).toMeasurableEquiv.measurableSet_image.mpr (measurableSet_latticeTile hω)
  have hvol_tr : ∀ w : ℂ, volume ((w + ·) '' latticeTile ω₁ ω₂) = ENNReal.ofReal V := fun w ↦ by
    have himg : (w + ·) '' latticeTile ω₁ ω₂ = (fun u ↦ -w + u) ⁻¹' latticeTile ω₁ ω₂ := by
      ext u; simp [neg_add_eq_sub]
    rw [himg, measure_preimage_add, volume_latticeTile]
  have hvol_union : volume (⋃ w ∈ F, (w + ·) '' latticeTile ω₁ ω₂) =
      ((Λ ∩ closedBall z r).ncard : ℝ≥0∞) * ENNReal.ofReal V := by
    rw [measure_biUnion_finset hdisj (fun w _ ↦ hmeas_tr w)]
    simp only [hvol_tr, Finset.sum_const, nsmul_eq_mul, F, Set.ncard_eq_toFinset_card _ hfin]
  have hsub_upper : (⋃ w ∈ F, (w + ·) '' latticeTile ω₁ ω₂) ⊆ closedBall z (r + d) := by
    intro u hu
    obtain ⟨w, hwF, v, hv, rfl⟩ := mem_iUnion₂.mp hu
    have hwB : ‖w - z‖ ≤ r := dist_eq_norm w z ▸ mem_closedBall.mp (hfin.mem_toFinset.mp hwF).2
    rw [mem_closedBall, dist_eq_norm]
    calc ‖w + v - z‖ = ‖(w - z) + v‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖v‖ := norm_add_le _ _
      _ ≤ r + d := add_le_add hwB (norm_le_of_mem_latticeTile hv)
  have hsub_lower : closedBall z (r - d) ⊆ ⋃ w ∈ F, (w + ·) '' latticeTile ω₁ ω₂ := by
    intro u hu
    obtain ⟨w, hwΛ, htile⟩ := exists_tile_mem_of_span_int_pair hω u
    have hwB : w ∈ closedBall z r := by
      rw [mem_closedBall, dist_eq_norm] at hu ⊢
      calc ‖w - z‖ = ‖(u - z) - (u - w)‖ := by ring_nf
        _ ≤ ‖u - z‖ + ‖u - w‖ := norm_sub_le _ _
        _ ≤ (r - d) + d := add_le_add hu (norm_le_of_mem_latticeTile htile)
        _ = r := sub_add_cancel _ _
    exact mem_iUnion₂.mpr ⟨w, hfin.mem_toFinset.mpr ⟨hwΛ, hwB⟩, u - w, htile, add_sub_cancel _ _⟩
  have hball_top : volume (closedBall z (r + d)) ≠ ⊤ :=
    (measure_closedBall_lt_top (x := z) (r := r + d)).ne
  have htop_union : volume (⋃ w ∈ F, (w + ·) '' latticeTile ω₁ ω₂) ≠ ⊤ :=
    ne_top_of_le_ne_top hball_top (measure_mono hsub_upper)
  constructor
  · have hm := ENNReal.toReal_mono htop_union (measure_mono hsub_lower)
    rw [hvol_union, Complex.volume_closedBall] at hm
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hrd_pos.le,
      ENNReal.coe_toReal, NNReal.coe_real_pi, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal hV_pos.le] at hm
    linarith
  · have hm := ENNReal.toReal_mono hball_top (measure_mono hsub_upper)
    rw [hvol_union, Complex.volume_closedBall] at hm
    have hd_nn : 0 ≤ d := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hrd_add : 0 ≤ r + d := by linarith
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hrd_add,
      ENNReal.coe_toReal, NNReal.coe_real_pi, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal hV_pos.le] at hm
    linarith

private lemma span_int_pair_density_pinch {ω₁ ω₂ : ℂ} (hω : (starRingEnd ℂ ω₁ * ω₂).im ≠ 0) :
    let Λ : Set ℂ := Submodule.span ℤ ({ω₁, ω₂} : Set ℂ)
    |(starRingEnd ℂ ω₁ * ω₂).im|⁻¹ ≤ lowerBeurlingDensity Λ ∧
      upperBeurlingDensity Λ ≤ |(starRingEnd ℂ ω₁ * ω₂).im|⁻¹ := by
  intro Λ
  let d := ‖ω₁‖ + ‖ω₂‖
  let V := |(starRingEnd ℂ ω₁ * ω₂).im|
  have hV_pos : 0 < V := abs_pos.mpr hω
  have hB : HasBoundedDiskCounts Λ := hasBoundedDiskCounts_span_int_pair hω
  constructor
  · refine hB.le_lowerBeurlingDensity_of_eventually_le (a := -d) ?_
    filter_upwards [eventually_gt_atTop d] with r hr
    have hceil : ⌈Real.pi * (r - d) ^ 2 / V⌉₊ ≤ minDiskCount Λ r :=
      le_minDiskCount_iff.mpr fun z ↦ Nat.ceil_le.mpr
        ((div_le_iff₀ hV_pos).mpr (span_int_pair_ncard_bounds hω z hr).1)
    have hmin_ge : Real.pi * (r - d) ^ 2 / V ≤ (minDiskCount Λ r : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil)
    simpa only [sub_eq_add_neg, div_eq_inv_mul] using hmin_ge
  · refine hB.upperBeurlingDensity_le_of_eventually_le (a := d) ?_
    filter_upwards [eventually_gt_atTop d] with r hr
    have hr0 : 0 < r := (by positivity : 0 ≤ d).trans_lt hr
    have hfl : maxDiskCount Λ r ≤ ⌊Real.pi * (r + d) ^ 2 / V⌋₊ :=
      (maxDiskCount_le_iff hB hr0).mpr fun z ↦ Nat.le_floor
        ((le_div_iff₀ hV_pos).mpr (span_int_pair_ncard_bounds hω z hr).2)
    have hmax_le : (maxDiskCount Λ r : ℝ) ≤ Real.pi * (r + d) ^ 2 / V :=
      (Nat.cast_le.mpr hfl).trans (Nat.floor_le (by positivity))
    simpa only [div_eq_inv_mul] using hmax_le

/-- Exact lower Beurling density of a non-degenerate planar lattice:
`lowerBeurlingDensity (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ)) = |(starRingEnd ℂ ω₁ * ω₂).im|⁻¹`. -/
theorem lowerBeurlingDensity_span_int_pair {ω₁ ω₂ : ℂ} (hω : (starRingEnd ℂ ω₁ * ω₂).im ≠ 0) :
    lowerBeurlingDensity (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) =
      |(starRingEnd ℂ ω₁ * ω₂).im|⁻¹ :=
  let ⟨hlow, hupp⟩ := span_int_pair_density_pinch hω
  le_antisymm
    ((lowerBeurlingDensity_le_upperBeurlingDensity
      (hasBoundedDiskCounts_span_int_pair hω)).trans hupp) hlow

/-- Exact upper Beurling density of a non-degenerate planar lattice:
`upperBeurlingDensity (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ)) = |(starRingEnd ℂ ω₁ * ω₂).im|⁻¹`. -/
theorem upperBeurlingDensity_span_int_pair {ω₁ ω₂ : ℂ} (hω : (starRingEnd ℂ ω₁ * ω₂).im ≠ 0) :
    upperBeurlingDensity (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) =
      |(starRingEnd ℂ ω₁ * ω₂).im|⁻¹ :=
  let ⟨hlow, hupp⟩ := span_int_pair_density_pinch hω
  le_antisymm hupp
    (hlow.trans (lowerBeurlingDensity_le_upperBeurlingDensity
      (hasBoundedDiskCounts_span_int_pair hω)))

section ZLattice

private lemma det_basisOneI_pair (ω₁ ω₂ : ℂ) :
    Complex.basisOneI.det ![ω₁, ω₂] = (starRingEnd ℂ ω₁ * ω₂).im := by
  rw [Basis.det_apply, Matrix.det_fin_two]
  simp only [Basis.toMatrix_apply, Complex.coe_basisOneI_repr, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma volume_real_fundamentalDomain_basisOneI :
    volume.real (ZSpan.fundamentalDomain Complex.basisOneI) = 1 := by
  have heq : ZSpan.fundamentalDomain Complex.basisOneI = unitHalfOpenSquare := by
    ext z; simp [ZSpan.mem_fundamentalDomain, Fin.forall_fin_two, unitHalfOpenSquare]
  simp [Measure.real, heq, volume_unitHalfOpenSquare]

private lemma exists_span_pair_and_covolume_of_zLattice (L : Submodule ℤ ℂ)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ ω₁ ω₂ : ℂ, L = Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) ∧
      (starRingEnd ℂ ω₁ * ω₂).im ≠ 0 ∧
      ZLattice.covolume L = |(starRingEnd ℂ ω₁ * ω₂).im| := by
  have := ZLattice.module_finite ℝ L
  have := ZLattice.module_free ℝ L
  let e : Free.ChooseBasisIndex ℤ L ≃ Fin 2 := Fintype.equivOfCardEq
    (by rw [← finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L,
      Complex.finrank_real_complex, Fintype.card_fin])
  let b : Basis (Fin 2) ℤ L := (Free.chooseBasis ℤ L).reindex e
  have hcov : ZLattice.covolume L = |(starRingEnd ℂ (b 0 : ℂ) * (b 1 : ℂ)).im| := by
    rw [ZLattice.covolume_eq_det_mul_measureReal L volume b Complex.basisOneI,
      volume_real_fundamentalDomain_basisOneI, mul_one, ← det_basisOneI_pair]
    congr 2; ext i; fin_cases i <;> rfl
  refine ⟨b 0, b 1, (b.ofZLatticeBasis_span ℝ L).symm.trans ?_,
    fun h0 ↦ ZLattice.covolume_ne_zero L volume (by simp [hcov, h0]), hcov⟩
  congr 1; ext z; simp [Fin.exists_fin_two, eq_comm]

/-- Every full real `ℤ`-lattice `L : Submodule ℤ ℂ` is uniformly discrete in `ℂ`. -/
theorem isUniformlyDiscrete_zLattice (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L] :
    Metric.IsUniformlyDiscrete (L : Set ℂ) := by
  obtain ⟨ω₁, ω₂, hL, hω, -⟩ := exists_span_pair_and_covolume_of_zLattice L
  exact hL ▸ isUniformlyDiscrete_span_int_pair hω

/-- Every full real `ℤ`-lattice `L : Submodule ℤ ℂ` has bounded closed-disk counts. -/
theorem hasBoundedDiskCounts_zLattice (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L] :
    HasBoundedDiskCounts (L : Set ℂ) :=
  (isUniformlyDiscrete_zLattice L).hasBoundedDiskCounts

/-- Exact lower Beurling density of a full `ℤ`-lattice `L : Submodule ℤ ℂ`:
`lowerBeurlingDensity (L : Set ℂ) = (ZLattice.covolume L)⁻¹`. -/
theorem lowerBeurlingDensity_zLattice (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L] :
    lowerBeurlingDensity (L : Set ℂ) = (ZLattice.covolume L)⁻¹ := by
  obtain ⟨ω₁, ω₂, hL, hω, hcov⟩ := exists_span_pair_and_covolume_of_zLattice L
  rw [hcov, ← lowerBeurlingDensity_span_int_pair hω, ← hL]

/-- Exact upper Beurling density of a full `ℤ`-lattice `L : Submodule ℤ ℂ`:
`upperBeurlingDensity (L : Set ℂ) = (ZLattice.covolume L)⁻¹`. -/
theorem upperBeurlingDensity_zLattice (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L] :
    upperBeurlingDensity (L : Set ℂ) = (ZLattice.covolume L)⁻¹ := by
  obtain ⟨ω₁, ω₂, hL, hω, hcov⟩ := exists_span_pair_and_covolume_of_zLattice L
  rw [hcov, ← upperBeurlingDensity_span_int_pair hω, ← hL]

/-- Every elliptic period lattice `L.lattice` (`L : PeriodPair`) is uniformly discrete in `ℂ`. -/
theorem isUniformlyDiscrete_periodPair_lattice (L : PeriodPair) :
    Metric.IsUniformlyDiscrete (L.lattice : Set ℂ) :=
  isUniformlyDiscrete_zLattice L.lattice

/-- Every elliptic period lattice `L.lattice` (`L : PeriodPair`) has bounded closed-disk counts. -/
theorem hasBoundedDiskCounts_periodPair_lattice (L : PeriodPair) :
    HasBoundedDiskCounts (L.lattice : Set ℂ) :=
  hasBoundedDiskCounts_zLattice L.lattice

/-- Exact covolume of the period lattice of `L : PeriodPair`:
`ZLattice.covolume L.lattice = |(starRingEnd ℂ L.ω₁ * L.ω₂).im|`. -/
theorem covolume_periodPair_lattice (L : PeriodPair) :
    ZLattice.covolume L.lattice = |(starRingEnd ℂ L.ω₁ * L.ω₂).im| := by
  rw [ZLattice.covolume_eq_det_mul_measureReal L.lattice volume L.latticeBasis Complex.basisOneI,
    volume_real_fundamentalDomain_basisOneI, mul_one, ← det_basisOneI_pair]
  congr 2; ext i; fin_cases i <;> simp

/-- Exact lower Beurling density of `PeriodPair.lattice`:
`lowerBeurlingDensity (L.lattice : Set ℂ) = |(starRingEnd ℂ L.ω₁ * L.ω₂).im|⁻¹`. -/
theorem lowerBeurlingDensity_periodPair_lattice (L : PeriodPair) :
    lowerBeurlingDensity (L.lattice : Set ℂ) = |(starRingEnd ℂ L.ω₁ * L.ω₂).im|⁻¹ := by
  rw [lowerBeurlingDensity_zLattice L.lattice, covolume_periodPair_lattice]

/-- Exact upper Beurling density of `PeriodPair.lattice`:
`upperBeurlingDensity (L.lattice : Set ℂ) = |(starRingEnd ℂ L.ω₁ * L.ω₂).im|⁻¹`. -/
theorem upperBeurlingDensity_periodPair_lattice (L : PeriodPair) :
    upperBeurlingDensity (L.lattice : Set ℂ) = |(starRingEnd ℂ L.ω₁ * L.ω₂).im|⁻¹ := by
  rw [upperBeurlingDensity_zLattice L.lattice, covolume_periodPair_lattice]

end ZLattice

section GaussianLattice

private lemma im_conj_mul_I_mul (a : ℂ) :
    (starRingEnd ℂ a * (Complex.I * a)).im = ‖a‖ ^ 2 := by
  rw [← mul_assoc, mul_comm (starRingEnd ℂ a) Complex.I, mul_assoc, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.I_mul_im, Complex.ofReal_re]

private lemma span_int_I_mul_im_ne_zero {a : ℂ} (ha : a ≠ 0) :
    (starRingEnd ℂ a * (Complex.I * a)).im ≠ 0 := by
  rw [im_conj_mul_I_mul]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)

/-- For `a ≠ 0`, the scaled Gaussian lattice `Submodule.span ℤ ({a, Complex.I * a} : Set ℂ)` is
infinite. -/
theorem infinite_span_int_I_mul {a : ℂ} (ha : a ≠ 0) :
    (Submodule.span ℤ ({a, Complex.I * a} : Set ℂ) : Set ℂ).Infinite :=
  infinite_span_int_pair (span_int_I_mul_im_ne_zero ha)

/-- For `a ≠ 0`, the scaled Gaussian lattice `Submodule.span ℤ ({a, Complex.I * a} : Set ℂ)` is
uniformly discrete with exact separation constant `‖a‖`. -/
theorem isUniformlyDiscreteWith_span_int_I_mul {a : ℂ} (ha : a ≠ 0) :
    Metric.IsUniformlyDiscreteWith ‖a‖ (Submodule.span ℤ ({a, Complex.I * a} : Set ℂ) : Set ℂ) := by
  rw [Metric.isUniformlyDiscreteWith_iff]
  refine ⟨norm_pos_iff.mpr ha, fun x hx y hy hxy ↦ ?_⟩
  obtain ⟨m, n, hsub⟩ := mem_span_int_pair_iff.mp (Submodule.sub_mem _ hx hy)
  have hmn_ne : m ≠ 0 ∨ n ≠ 0 := by
    by_contra! h0; exact hxy (sub_eq_zero.mp (by simp [hsub, h0.1, h0.2]))
  have hfac : x - y = a * ((m : ℂ) + (n : ℂ) * I) := by rw [hsub]; ring
  rw [dist_eq_norm, hfac, norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg a) (gaussianInt_norm_ge_one hmn_ne)

/-- Covering bound for the scaled Gaussian lattice (`a ≠ 0`): every `z : ℂ` lies within distance
`2 * ‖a‖` of a point in `Submodule.span ℤ ({a, Complex.I * a} : Set ℂ)`. -/
theorem exists_dist_le_span_int_I_mul {a : ℂ} (ha : a ≠ 0) (z : ℂ) :
    ∃ w ∈ (Submodule.span ℤ ({a, Complex.I * a} : Set ℂ) : Set ℂ), dist z w ≤ 2 * ‖a‖ :=
  let ⟨w, hw, hdist⟩ := exists_dist_le_span_int_pair (span_int_I_mul_im_ne_zero ha) z
  ⟨w, hw, hdist.trans_eq (by simp [two_mul])⟩

/-- Metric cover property for the scaled Gaussian lattice (`a ≠ 0`) at radius `2 * ‖a‖`. -/
theorem isCover_span_int_I_mul {a : ℂ} (ha : a ≠ 0) :
    Metric.IsCover (Real.toNNReal (2 * ‖a‖)) Set.univ
      (Submodule.span ℤ ({a, Complex.I * a} : Set ℂ) : Set ℂ) := by
  have hcov := isCover_span_int_pair (span_int_I_mul_im_ne_zero ha)
  have heq : ‖a‖ + ‖Complex.I * a‖ = 2 * ‖a‖ := by simp [two_mul]
  rwa [heq] at hcov

/-- For `a ≠ 0`, the scaled Gaussian lattice `Submodule.span ℤ ({a, Complex.I * a} : Set ℂ)` has
bounded closed-disk counts. -/
theorem hasBoundedDiskCounts_span_int_I_mul {a : ℂ} (ha : a ≠ 0) :
    HasBoundedDiskCounts (Submodule.span ℤ ({a, Complex.I * a} : Set ℂ) : Set ℂ) :=
  (isUniformlyDiscreteWith_span_int_I_mul ha).isUniformlyDiscrete.hasBoundedDiskCounts

/-- Exact lower Beurling density of the scaled Gaussian lattice (`a ≠ 0`):
`lowerBeurlingDensity (Submodule.span ℤ ({a, Complex.I * a} : Set ℂ)) = ‖a‖⁻¹ ^ 2`. -/
theorem lowerBeurlingDensity_span_int_I_mul {a : ℂ} (ha : a ≠ 0) :
    lowerBeurlingDensity (Submodule.span ℤ ({a, Complex.I * a} : Set ℂ) : Set ℂ) = ‖a‖⁻¹ ^ 2 := by
  rw [lowerBeurlingDensity_span_int_pair (span_int_I_mul_im_ne_zero ha), im_conj_mul_I_mul,
    abs_of_nonneg (sq_nonneg ‖a‖), inv_pow]

/-- Exact upper Beurling density of the scaled Gaussian lattice (`a ≠ 0`):
`upperBeurlingDensity (Submodule.span ℤ ({a, Complex.I * a} : Set ℂ)) = ‖a‖⁻¹ ^ 2`. -/
theorem upperBeurlingDensity_span_int_I_mul {a : ℂ} (ha : a ≠ 0) :
    upperBeurlingDensity (Submodule.span ℤ ({a, Complex.I * a} : Set ℂ) : Set ℂ) = ‖a‖⁻¹ ^ 2 := by
  rw [upperBeurlingDensity_span_int_pair (span_int_I_mul_im_ne_zero ha), im_conj_mul_I_mul,
    abs_of_nonneg (sq_nonneg ‖a‖), inv_pow]

end GaussianLattice

end Complex
