module

public import PaperLib.AlgebraicGeometry.ArithmeticOkounkovFujita.ConcaveTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima

import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond

/-!
# Minkowski Successive-Minima Sandwich for Norm-Filtered Graded Algebras

Building on `ConcaveTransform`, this module establishes the geometry-of-numbers sandwich relating
the arithmetic section count `L.arithSectionCount m`
(`L.h0Hat m = Real.log (L.arithSectionCount m)`) to the Minkowski successive minima of the standard
integer lattice `ℤ^N` (`Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin N) ℝ).toBasis)`)
in `EuclideanSpace ℝ (Fin N)` (where `N = [K : ℚ] * finrank K (L.series m)`) with respect to the
unit-norm convex body `L.unitNormBody m = {v | L.euclideanNorm m v ≤ 1}`:

* `covolume_stdIntLattice`: `ZLattice.covolume` of the standard integer lattice equals `1`,
  plus the coordinatewise bridge `mem_stdIntLattice_iff_exists_intVec`.
* `L.unitNormBody m`: the symmetric compact convex body `{v | L.euclideanNorm m v ≤ 1}` with `0`
  in its interior and Minkowski gauge equal to `L.euclideanNorm m`.
* `L.successiveMinima m`, `L.minimaRank m t`: the `i`-th Minkowski successive minimum and counting
  function `#{i | λ_i ≤ exp (-m * t)}`, with linear boundedness lower bound
  `exp (-m * C) ≤ L.successiveMinima m i`.
* `abs_h0Hat_sub_sum_max_neg_log_le`: Minkowski lattice-point / successive-minima sandwich
  `|L.h0Hat m - ∑ i, max (-Real.log (L.successiveMinima m i)) 0| ≤ 3 * N * Real.log (N + 2)`.

## Main declarations

* `NormFilteredGradedAlgebra.mem_stdIntLattice_iff_exists_intVec`,
  `NormFilteredGradedAlgebra.covolume_stdIntLattice`: standard integer lattice coordinate bridge
  and unit covolume.
* `NormFilteredGradedAlgebra.unitNormBody`, `NormFilteredGradedAlgebra.gauge_unitNormBody_eq`:
  unit norm convex body and gauge identity.
* `NormFilteredGradedAlgebra.successiveMinima`, `NormFilteredGradedAlgebra.minimaRank`,
  `NormFilteredGradedAlgebra.exp_neg_mul_le_successiveMinima`: successive minima API.
* `NormFilteredGradedAlgebra.abs_h0Hat_sub_sum_max_neg_log_le`: `O(N log (N + 2))` lattice-point
  and successive-minima sandwich.
-/

namespace AlgebraicGeometry.ArithmeticOkounkovFujita

open Filter MeasureTheory Module Pointwise Set
open scoped ENNReal NumberField TensorProduct Topology

namespace NormFilteredGradedAlgebra

public section

/-! ### Standard Integer Lattice, Unit Norm Convex Body, and Successive Minima -/

private noncomputable abbrev stdIntLattice (k : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin k)) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin k) ℝ).toBasis)

private abbrev intVecToEuclidean (n : ℕ) (z : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ (z i : ℝ))

private lemma intVecToEuclidean_apply {n : ℕ} (z : Fin n → ℤ) (i : Fin n) :
    intVecToEuclidean n z i = (z i : ℝ) := rfl

private lemma intVecToEuclidean_injective (n : ℕ) : Function.Injective (intVecToEuclidean n) :=
  fun _ _ h ↦ funext fun i ↦
    Int.cast_injective (congr_arg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) h)

private lemma finite_preimage_intVecToEuclidean_of_isBounded {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : Bornology.IsBounded A) :
    (intVecToEuclidean n ⁻¹' A).Finite := by
  obtain ⟨R, hR⟩ := hA.exists_norm_le
  let B : Finset (Fin n → ℤ) :=
    Fintype.piFinset fun _ ↦ Finset.Icc (Int.floor (-R)) (Int.ceil R)
  refine B.finite_toSet.subset fun z hz ↦ ?_
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc, B]
  intro i
  have hi : |(z i : ℝ)| ≤ R := by
    have hnorm := PiLp.norm_apply_le (intVecToEuclidean n z) i
    rw [intVecToEuclidean_apply, Real.norm_eq_abs] at hnorm
    exact hnorm.trans (hR _ hz)
  rw [abs_le] at hi
  exact ⟨Int.floor_le_iff.mpr (by linarith [hi.1]), Int.le_ceil_iff.mpr (by linarith [hi.2])⟩

private def halfOpenUnitCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, -(1 / 2 : ℝ) ≤ x i ∧ x i < 1 / 2}

private lemma measurableSet_halfOpenUnitCube (n : ℕ) : MeasurableSet (halfOpenUnitCube n) := by
  rw [show halfOpenUnitCube n = ⋂ i : Fin n,
      (EuclideanSpace.proj i) ⁻¹' Set.Ico (-(1 / 2 : ℝ)) (1 / 2) from by
    ext x; simp [halfOpenUnitCube, Set.mem_Ico]]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ico.preimage (EuclideanSpace.proj i).continuous.measurable

private lemma volume_halfOpenUnitCube (n : ℕ) : volume (halfOpenUnitCube n) = 1 := by
  have hpre : halfOpenUnitCube n = (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹'
      Set.univ.pi (fun _ : Fin n ↦ Set.Ico (-(1 / 2 : ℝ)) (1 / 2)) := by
    ext x; simp only [halfOpenUnitCube, mem_ofPred_eq, mem_preimage, mem_univ_pi, Set.mem_Ico]; rfl
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet, volume_pi, Measure.pi_pi]
  simp only [Real.volume_Ico, sub_neg_eq_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    ENNReal.ofReal_one, Finset.prod_const_one]

private noncomputable def floorCell (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : Fin n → ℤ :=
  fun i ↦ ⌊x i + 1 / 2⌋

private lemma mem_vadd_halfOpenUnitCube_iff_eq_floorCell {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} {z : Fin n → ℤ} :
    x ∈ intVecToEuclidean n z +ᵥ halfOpenUnitCube n ↔ z = floorCell n x := by
  rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
  constructor
  · intro hx
    funext i
    have hi := hx i
    change -(1 / 2 : ℝ) ≤ x i - (z i : ℝ) ∧ x i - (z i : ℝ) < 1 / 2 at hi
    exact (Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩).symm
  · rintro rfl i
    change -(1 / 2 : ℝ) ≤ x i - (⌊x i + 1 / 2⌋ : ℝ) ∧ x i - (⌊x i + 1 / 2⌋ : ℝ) < 1 / 2
    exact ⟨by linarith [Int.floor_le (x i + 1 / 2)],
      by linarith [Int.lt_floor_add_one (x i + 1 / 2)]⟩

private lemma pairwise_disjoint_vadd_halfOpenUnitCube (n : ℕ) :
    Pairwise (fun z w : Fin n → ℤ ↦
      Disjoint (intVecToEuclidean n z +ᵥ halfOpenUnitCube n)
        (intVecToEuclidean n w +ᵥ halfOpenUnitCube n)) := by
  intro z w hzw
  rw [Set.disjoint_left]
  intro x hxz hxw
  rw [mem_vadd_halfOpenUnitCube_iff_eq_floorCell] at hxz hxw
  exact hzw (hxz.trans hxw.symm)

/-- Characterization of `Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin N) ℝ).toBasis)`
via integer coordinate vectors. -/
theorem mem_stdIntLattice_iff_exists_intVec {N : ℕ} {v : EuclideanSpace ℝ (Fin N)} :
    v ∈ Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin N) ℝ).toBasis) ↔
      ∃ z : Fin N → ℤ, (WithLp.toLp 2 (fun i ↦ (z i : ℝ)) : EuclideanSpace ℝ (Fin N)) = v := by
  let b := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis
  rw [b.mem_span_iff_repr_mem ℤ]
  constructor
  · intro h
    have hx : ∀ i : Fin N, ∃ k : ℤ, v i = k := fun i ↦ by
      obtain ⟨k, hk⟩ := h i
      exact ⟨k, by simpa [b] using hk.symm⟩
    choose z hz using hx
    exact ⟨z, by ext i; exact (hz i).symm⟩
  · rintro ⟨z, rfl⟩ i
    refine ⟨z i, by simp [b]⟩

/-- Every integer vector `WithLp.toLp 2 (fun i ↦ (z i : ℝ))` lies in the standard integer
lattice. -/
theorem intVecToEuclidean_mem_stdIntLattice (N : ℕ) (z : Fin N → ℤ) :
    (WithLp.toLp 2 (fun i ↦ (z i : ℝ)) : EuclideanSpace ℝ (Fin N)) ∈
      Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin N) ℝ).toBasis) :=
  mem_stdIntLattice_iff_exists_intVec.mpr ⟨z, rfl⟩

/-- The standard integer lattice has unit covolume `1`. -/
theorem covolume_stdIntLattice (N : ℕ) :
    ZLattice.covolume
      (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin N) ℝ).toBasis)) volume = 1 := by
  have hsq : ZLattice.covolume (stdIntLattice N) volume ^ 2 = 1 := by
    rw [ZLattice.covolume_span_sq_eq_det_gram]
    have hgram : Matrix.gram ℝ (EuclideanSpace.basisFun (Fin N) ℝ).toBasis = 1 := by
      ext i j
      classical
      have horth := (EuclideanSpace.basisFun (Fin N) ℝ).orthonormal
      by_cases hij : i = j
      · subst hij
        rw [Matrix.gram_apply, OrthonormalBasis.coe_toBasis, real_inner_self_eq_norm_sq,
          horth.1 i, one_pow, Matrix.one_apply_eq]
      · rw [Matrix.gram_apply, OrthonormalBasis.coe_toBasis, horth.2 hij, Matrix.one_apply_ne hij]
    rw [hgram, Matrix.det_one]
  nlinarith [(ZLattice.covolume_pos (stdIntLattice N) volume).le]

variable {K A : Type*} [Field K] [NumberField K] [CommRing A] [Algebra K A]

/-- Unit ball convex body `{v | L.euclideanNorm m v ≤ 1}` in `EuclideanSpace ℝ (Fin N)`. -/
@[expose] noncomputable def unitNormBody (L : NormFilteredGradedAlgebra K A) (m : ℕ) :
    ConvexBody (EuclideanSpace ℝ (Fin (Module.finrank ℚ K * Module.finrank K (L.series m)))) where
  carrier := {v | L.euclideanNorm m v ≤ 1}
  convex' := fun x hx y hy a b ha hb hab ↦ by
    change L.euclideanNorm m (a • x + b • y) ≤ 1
    calc
      L.euclideanNorm m (a • x + b • y)
        ≤ L.euclideanNorm m (a • x) + L.euclideanNorm m (b • y) := L.euclideanNorm_add_le m _ _
      _ = a * L.euclideanNorm m x + b * L.euclideanNorm m y := by
        rw [L.euclideanNorm_smul m, L.euclideanNorm_smul m, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
      _ = 1 := by linarith
  isCompact' := by
    obtain ⟨c, hc, hle⟩ := L.exists_pos_mul_norm_le_euclideanNorm m
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_le (L.continuous_euclideanNorm m) continuous_const) ?_
    refine (Metric.isBounded_closedBall
      (x := (0 : EuclideanSpace ℝ (Fin (Module.finrank ℚ K * Module.finrank K (L.series m)))))
      (r := 1 / c)).subset fun v hv ↦ ?_
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact (le_div_iff₀' hc).mpr ((hle v).trans hv)
  nonempty' := ⟨0, by simp⟩

@[simp]
theorem mem_unitNormBody_iff (L : NormFilteredGradedAlgebra K A) (m : ℕ)
    (v : EuclideanSpace ℝ (Fin (Module.finrank ℚ K * Module.finrank K (L.series m)))) :
    v ∈ L.unitNormBody m ↔ L.euclideanNorm m v ≤ 1 := Iff.rfl

theorem zero_mem_interior_unitNormBody (L : NormFilteredGradedAlgebra K A) (m : ℕ) :
    (0 : EuclideanSpace ℝ (Fin (Module.finrank ℚ K * Module.finrank K (L.series m)))) ∈
      interior (L.unitNormBody m : Set _) := by
  have hopen : IsOpen {v | L.euclideanNorm m v < 1} :=
    isOpen_lt (L.continuous_euclideanNorm m) continuous_const
  have hsub : {v | L.euclideanNorm m v < 1} ⊆ (L.unitNormBody m : Set _) :=
    fun _ (hv : L.euclideanNorm m _ < 1) ↦ hv.le
  exact interior_maximal hsub hopen (by simp)

theorem unitNormBody_symm (L : NormFilteredGradedAlgebra K A) (m : ℕ)
    {v : EuclideanSpace ℝ (Fin (Module.finrank ℚ K * Module.finrank K (L.series m)))}
    (hv : v ∈ L.unitNormBody m) : -v ∈ L.unitNormBody m := by
  change L.euclideanNorm m (-v) ≤ 1
  rw [L.euclideanNorm_neg m v]
  exact hv

/-- The Minkowski gauge of `L.unitNormBody m` equals `L.euclideanNorm m`. -/
theorem gauge_unitNormBody_eq (L : NormFilteredGradedAlgebra K A) (m : ℕ)
    (v : EuclideanSpace ℝ (Fin (Module.finrank ℚ K * Module.finrank K (L.series m)))) :
    gauge (L.unitNormBody m : Set _) v = L.euclideanNorm m v := by
  by_cases hv : v = 0
  · simp [hv]
  · have hK0 := L.zero_mem_interior_unitNormBody m
    have hg_pos : 0 < gauge (L.unitNormBody m : Set _) v := (ConvexBody.gauge_pos_iff hK0).2 hv
    have hn_pos : 0 < L.euclideanNorm m v := L.euclideanNorm_pos_of_ne_zero m hv
    have hiff : ∀ t : ℝ, 0 < t →
      (gauge (L.unitNormBody m : Set _) v ≤ t ↔ L.euclideanNorm m v ≤ t) :=
      fun t ht ↦ by
        rw [ConvexBody.gauge_le_iff_mem_smul hK0 ht]
        constructor
        · rintro ⟨w, hw, rfl⟩
          rw [L.euclideanNorm_smul m, abs_of_pos ht]
          exact mul_le_of_le_one_right ht.le hw
        · intro hle
          refine ⟨t⁻¹ • v, ?_, smul_inv_smul₀ ht.ne' v⟩
          change L.euclideanNorm m (t⁻¹ • v) ≤ 1
          rw [L.euclideanNorm_smul m, abs_inv, abs_of_pos ht]
          exact (inv_mul_le_one₀ ht).mpr hle
    exact le_antisymm ((hiff _ hn_pos).2 le_rfl) ((hiff _ hg_pos).1 le_rfl)

/-- The `i`-th Minkowski successive minimum of the standard integer lattice with respect to
`L.unitNormBody m`. -/
@[expose] noncomputable def successiveMinima (L : NormFilteredGradedAlgebra K A) (m : ℕ)
    (i : Fin (Module.finrank ℚ K * Module.finrank K (L.series m))) : ℝ :=
  ZLattice.successiveMin
    (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin _) ℝ).toBasis)) (L.unitNormBody m)
    (i.cast finrank_euclideanSpace_fin.symm)

theorem successiveMinima_def (L : NormFilteredGradedAlgebra K A) (m : ℕ)
    (i : Fin (Module.finrank ℚ K * Module.finrank K (L.series m))) :
    L.successiveMinima m i = ZLattice.successiveMin
      (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin _) ℝ).toBasis)) (L.unitNormBody m)
      (i.cast finrank_euclideanSpace_fin.symm) := rfl

theorem successiveMinima_pos (L : NormFilteredGradedAlgebra K A) (m : ℕ)
    (i : Fin (Module.finrank ℚ K * Module.finrank K (L.series m))) :
    0 < L.successiveMinima m i :=
  ZLattice.successiveMin_pos _ (L.zero_mem_interior_unitNormBody m) _

theorem monotone_successiveMinima (L : NormFilteredGradedAlgebra K A) (m : ℕ) :
    Monotone (L.successiveMinima m) := fun _ _ hij ↦
  ZLattice.monotone_successiveMin _ (L.zero_mem_interior_unitNormBody m) hij

/-- Lower bound `exp (-m * C) ≤ L.successiveMinima m i` under linear boundedness constant `C`. -/
theorem exp_neg_mul_le_successiveMinima (L : NormFilteredGradedAlgebra K A) {C : ℝ}
    (hC : ∀ m : ℕ, 1 ≤ m → ∀ x ∈ L.integralSections m, x ≠ 0 →
      Real.exp (-m * C) ≤ L.sectionNorm m x)
    {m : ℕ} (hm : 1 ≤ m)
    (i : Fin (Module.finrank ℚ K * Module.finrank K (L.series m))) :
    Real.exp (-m * C) ≤ L.successiveMinima m i := by
  obtain ⟨a, ha_ind, haL⟩ := ZLattice.exists_linearIndependent_gauge_eq_successiveMin
    (stdIntLattice _) (L.zero_mem_interior_unitNormBody m)
  let j := i.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm
  have hj_mem : a j ∈ stdIntLattice _ := (haL j).1
  have hj_ne : a j ≠ 0 := ha_ind.ne_zero j
  obtain ⟨z, hz⟩ := mem_stdIntLattice_iff_exists_intVec.mp hj_mem
  let x : L.integralSections m := (L.integralBasis m).equivFun.symm z
  have hx_ne : (x : L.series m) ≠ 0 := by
    intro hx0
    have hx_sub : x = 0 := Subtype.ext hx0
    have hz0 : z = 0 := by
      have h0 := congrArg (L.integralBasis m).equivFun hx_sub
      rw [(L.integralBasis m).equivFun.apply_symm_apply z, LinearEquiv.map_zero] at h0
      exact h0
    have hzero : (WithLp.toLp 2 fun _ : Fin (Module.finrank ℚ K * Module.finrank K (L.series m)) ↦
        ((0 : ℤ) : ℝ)) = 0 := by
      ext l; simp
    rw [hz0] at hz
    change (WithLp.toLp 2 fun _ ↦ ((0 : ℤ) : ℝ)) = a j at hz
    rw [hzero] at hz
    exact hj_ne hz.symm
  have hnorm_eq : L.sectionNorm m x.1 = L.successiveMinima m i := by
    rw [← L.euclideanNorm_intVecToEuclidean_equivFun m x,
      show (L.integralBasis m).equivFun x = z from (L.integralBasis m).equivFun.apply_symm_apply z,
      hz, ← L.gauge_unitNormBody_eq m (a j), (haL j).2]
    rfl
  rw [← hnorm_eq]
  exact hC m hm x.1 x.2 hx_ne

/-- Number of successive minima `λ_i ≤ exp (-m * t)`. -/
@[expose] noncomputable def minimaRank (L : NormFilteredGradedAlgebra K A) (m : ℕ) (t : ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin (Module.finrank ℚ K * Module.finrank K (L.series m)) ↦
    L.successiveMinima m i ≤ Real.exp (-m * t)).card

theorem minimaRank_def (L : NormFilteredGradedAlgebra K A) (m : ℕ) (t : ℝ) :
    L.minimaRank m t = (Finset.univ.filter fun
      i : Fin (Module.finrank ℚ K * Module.finrank K (L.series m)) ↦
        L.successiveMinima m i ≤ Real.exp (-m * t)).card := rfl

theorem minimaRank_anti (L : NormFilteredGradedAlgebra K A) (m : ℕ) :
    Antitone (L.minimaRank m) := by
  intro t₁ t₂ ht
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.trans (Real.exp_le_exp.mpr (by nlinarith))

theorem minimaRank_le_rank (L : NormFilteredGradedAlgebra K A) (m : ℕ) (t : ℝ) :
    L.minimaRank m t ≤ Module.finrank ℚ K * Module.finrank K (L.series m) :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_fin _)

/-! ### Minkowski Lattice-Point vs. Successive-Minima Sandwich -/

private lemma abs_h0Hat_sub_sum_lower (L : NormFilteredGradedAlgebra K A) (m : ℕ) :
    ∑ i, max (-Real.log (L.successiveMinima m i)) 0 -
        3 * ((Module.finrank ℚ K * Module.finrank K (L.series m) : ℕ) : ℝ) *
          Real.log ((Module.finrank ℚ K * Module.finrank K (L.series m) : ℕ) + 2) ≤
      L.h0Hat m := by
  let N := Module.finrank ℚ K * Module.finrank K (L.series m)
  let I : Finset (Fin N) := Finset.univ.filter fun i ↦ L.successiveMinima m i ≤ 1
  have hsum_eq : ∑ i : Fin N, max (-Real.log (L.successiveMinima m i)) 0 =
      ∑ i ∈ I, Real.log ((L.successiveMinima m i)⁻¹) := by
    have hsplit : ∑ i : Fin N, max (-Real.log (L.successiveMinima m i)) 0 =
        ∑ i ∈ I, max (-Real.log (L.successiveMinima m i)) 0 +
          ∑ i ∈ Finset.univ.filter (fun i ↦ ¬L.successiveMinima m i ≤ 1),
            max (-Real.log (L.successiveMinima m i)) 0 :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
    rw [hsplit]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬L.successiveMinima m i ≤ 1),
        max (-Real.log (L.successiveMinima m i)) 0 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hgt : 1 < L.successiveMinima m i := not_le.mp (Finset.mem_filter.mp hi).2
      exact max_eq_right (neg_nonpos.mpr (Real.log_nonneg hgt.le))
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hle : L.successiveMinima m i ≤ 1 := (Finset.mem_filter.mp hi).2
    have hnonneg : 0 ≤ -Real.log (L.successiveMinima m i) :=
      neg_nonneg.mpr (Real.log_nonpos (L.successiveMinima_pos m i).le hle)
    rw [max_eq_left hnonneg, Real.log_inv]
  rw [hsum_eq]
  by_cases hI : I.card = 0
  · have hI_empty : I = ∅ := Finset.card_eq_zero.mp hI
    rw [hI_empty, Finset.sum_empty, zero_sub]
    have hlog_nonneg : 0 ≤ Real.log ((N : ℝ) + 2) :=
      Real.log_nonneg (by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N])
    have hnonneg : 0 ≤ L.h0Hat m := L.h0Hat_nonneg m
    nlinarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]
  have hN_pos : 0 < N :=
    lt_of_lt_of_le (Nat.pos_of_ne_zero hI) ((Finset.card_le_univ I).trans_eq (Fintype.card_fin N))
  obtain ⟨a_raw, ha_ind, haL⟩ := ZLattice.exists_linearIndependent_gauge_eq_successiveMin
    (stdIntLattice N) (L.zero_mem_interior_unitNormBody m)
  let a : Fin N → EuclideanSpace ℝ (Fin N) := fun i ↦ a_raw (i.cast finrank_euclideanSpace_fin.symm)
  have ha_ind' : LinearIndependent ℝ a :=
    ha_ind.comp _ (Fin.cast_injective _)
  have ha_norm : ∀ i : Fin N, L.euclideanNorm m (a i) = L.successiveMinima m i := fun i ↦ by
    rw [← L.gauge_unitNormBody_eq m (a i)]
    exact (haL (i.cast finrank_euclideanSpace_fin.symm)).2
  have ha_lat : ∀ i : Fin N, a i ∈ stdIntLattice N := fun i ↦
    (haL (i.cast finrank_euclideanSpace_fin.symm)).1
  let M : Fin N → ℕ := fun i ↦ Nat.floor (1 / ((N : ℝ) * L.successiveMinima m i))
  classical
  let box : Finset (Fin N → ℕ) :=
    Fintype.piFinset fun i ↦ if i ∈ I then Finset.Icc 0 (M i) else {0}
  let phi : (Fin N → ℕ) → EuclideanSpace ℝ (Fin N) := fun z ↦ ∑ i : Fin N, (z i : ℝ) • a i
  have hphi_inj : Set.InjOn phi (box : Set (Fin N → ℕ)) := by
    intro z₁ _ z₂ _ hzz
    have hlin : (∑ i : Fin N, ((z₁ i : ℝ) - (z₂ i : ℝ)) • a i) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
      exact hzz
    have hcoeff := Fintype.linearIndependent_iff.mp ha_ind' _ hlin
    ext i
    exact Nat.cast_injective (sub_eq_zero.mp (hcoeff i))
  have hphi_mem : ∀ z ∈ box, ∃ w : Fin N → ℤ,
      intVecToEuclidean N w = phi z ∧ L.euclideanNorm m (phi z) ≤ 1 := by
    intro z hz
    have hz' := Fintype.mem_piFinset.mp hz
    have hlat : phi z ∈ stdIntLattice N := by
      refine (stdIntLattice N).sum_mem fun i _ ↦ ?_
      rw [Nat.cast_smul_eq_nsmul ℝ (z i) (a i)]
      exact nsmul_mem (ha_lat i) (z i)
    obtain ⟨w, hw⟩ := mem_stdIntLattice_iff_exists_intVec.mp hlat
    refine ⟨w, hw, ?_⟩
    have htri : ∀ s : Finset (Fin N),
        L.euclideanNorm m (∑ i ∈ s, (z i : ℝ) • a i) ≤
          ∑ i ∈ s, L.euclideanNorm m ((z i : ℝ) • a i) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx]
        exact (L.euclideanNorm_add_le m _ _).trans (add_le_add le_rfl ih)
    calc
      L.euclideanNorm m (phi z)
        ≤ ∑ i : Fin N, L.euclideanNorm m ((z i : ℝ) • a i) := htri Finset.univ
      _ = ∑ i : Fin N, (z i : ℝ) * L.successiveMinima m i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [L.euclideanNorm_smul m, abs_of_nonneg (Nat.cast_nonneg _), ha_norm i]
      _ = ∑ i ∈ I, (z i : ℝ) * L.successiveMinima m i := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ I)]
          have hfilter : Finset.univ.filter (· ∈ I) = I := by ext i; simp
          have hzero : ∑ i ∈ Finset.univ.filter (· ∉ I),
              (z i : ℝ) * L.successiveMinima m i = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            have hni : i ∉ I := (Finset.mem_filter.mp hi).2
            have hz0 := hz' i
            simp only [hni, ↓reduceIte, Finset.mem_singleton] at hz0
            simp [hz0]
          rw [hfilter, hzero, add_zero]
      _ ≤ ∑ _i ∈ I, (1 : ℝ) / (N : ℝ) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hzi := hz' i
          simp only [hi, ↓reduceIte, Finset.mem_Icc] at hzi
          have hpos_i : 0 < L.successiveMinima m i := L.successiveMinima_pos m i
          have hle_M : (z i : ℝ) ≤ (M i : ℝ) := Nat.cast_le.mpr hzi.2
          have hle_inv : (M i : ℝ) ≤ 1 / ((N : ℝ) * L.successiveMinima m i) :=
            Nat.floor_le (by positivity)
          calc
            (z i : ℝ) * L.successiveMinima m i ≤ (1 / ((N : ℝ) * L.successiveMinima m i)) *
                L.successiveMinima m i :=
              mul_le_mul_of_nonneg_right (hle_M.trans hle_inv) hpos_i.le
            _ = 1 / (N : ℝ) := by
              field_simp [hpos_i.ne', (show (N : ℝ) ≠ 0 by exact_mod_cast hN_pos.ne')]
      _ = (I.card : ℝ) / (N : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ 1 := (div_le_one (by exact_mod_cast hN_pos)).mpr
          (by exact_mod_cast (Finset.card_le_univ I).trans_eq (Fintype.card_fin N))
  have hcard_le : box.card ≤ L.arithSectionCount m := by
    rw [L.arithSectionCount_eq_ncard_intVec m]
    let S_int : Set (Fin N → ℤ) :=
      {w | L.euclideanNorm m (intVecToEuclidean N w) ≤ 1}
    have hS_fin : S_int.Finite := by
      obtain ⟨c, hc, hle⟩ := L.exists_pos_mul_norm_le_euclideanNorm m
      refine (finite_preimage_intVecToEuclidean_of_isBounded
        (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin N))) (r := 1 / c))).subset
        fun w hw ↦ ?_
      simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
      exact (le_div_iff₀' hc).mpr ((hle _).trans hw)
    choose w hw_eq hw_norm using hphi_mem
    let g : (Fin N → ℕ) → (Fin N → ℤ) := fun z ↦ if hz : z ∈ box then w z hz else 0
    have hg_mem : ∀ z ∈ box, g z ∈ S_int := fun z hz ↦ by
      simp only [g, hz, ↓reduceDIte, S_int, Set.mem_ofPred_eq, hw_eq z hz]
      exact hw_norm z hz
    have hg_inj : Set.InjOn g (box : Set (Fin N → ℕ)) := fun z₁ hz₁ z₂ hz₂ hzz ↦ by
      have hz₁' : z₁ ∈ box := hz₁
      have hz₂' : z₂ ∈ box := hz₂
      have hzz' : w z₁ hz₁' = w z₂ hz₂' := by simpa [g, hz₁', hz₂'] using hzz
      have hphi_eq : phi z₁ = phi z₂ :=
        (hw_eq z₁ hz₁').symm.trans (by rw [hzz', hw_eq z₂ hz₂'])
      exact hphi_inj hz₁ hz₂ hphi_eq
    simpa [Finset.coe_sort_coe, Set.ncard_coe_finset] using
      Set.ncard_le_ncard_of_injOn g hg_mem hg_inj hS_fin
  have hbox_card : box.card = ∏ i ∈ I, (M i + 1) := by
    rw [Fintype.card_piFinset]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ I)]
    have h1 : Finset.univ.filter (· ∈ I) = I := by ext i; simp
    have h2 : ∏ i ∈ Finset.univ.filter (· ∉ I),
        (if i ∈ I then Finset.Icc 0 (M i) else {0}).card = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hni : i ∉ I := (Finset.mem_filter.mp hi).2
      simp [hni]
    rw [h1, h2, mul_one]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [hi]
  have hlog_card : ∑ i ∈ I, Real.log ((1 : ℝ) / ((N : ℝ) * L.successiveMinima m i)) ≤
      L.h0Hat m := by
    have hprod_le : ∏ i ∈ I, ((1 : ℝ) / ((N : ℝ) * L.successiveMinima m i)) ≤
        (L.arithSectionCount m : ℝ) := by
      calc
        ∏ i ∈ I, ((1 : ℝ) / ((N : ℝ) * L.successiveMinima m i))
          ≤ ∏ i ∈ I, ((M i : ℝ) + 1) := by
            refine Finset.prod_le_prod₀
              (fun i _ ↦ div_nonneg zero_le_one
                (mul_nonneg (Nat.cast_nonneg N) (L.successiveMinima_pos m i).le))
              fun i _ ↦ ?_
            exact (Nat.lt_floor_add_one _).le
        _ = (box.card : ℝ) := by
            rw [hbox_card]
            push_cast
            rfl
        _ ≤ (L.arithSectionCount m : ℝ) := by exact_mod_cast hcard_le
    have hlog_prod : ∑ i ∈ I, Real.log ((1 : ℝ) / ((N : ℝ) * L.successiveMinima m i)) =
        Real.log (∏ i ∈ I, ((1 : ℝ) / ((N : ℝ) * L.successiveMinima m i))) := by
      symm
      exact Real.log_prod fun i _ ↦
        ne_of_gt (div_pos zero_lt_one (mul_pos (by exact_mod_cast hN_pos)
          (L.successiveMinima_pos m i)))
    rw [hlog_prod, L.h0Hat_def m]
    exact Real.log_le_log (Finset.prod_pos fun i _ ↦
      div_pos zero_lt_one (mul_pos (by exact_mod_cast hN_pos) (L.successiveMinima_pos m i)))
      hprod_le
  have hsplit : ∑ i ∈ I, Real.log ((1 : ℝ) / ((N : ℝ) * L.successiveMinima m i)) =
      ∑ i ∈ I, Real.log ((L.successiveMinima m i)⁻¹) - (I.card : ℝ) * Real.log (N : ℝ) := by
    have hterm : ∀ i ∈ I, Real.log ((1 : ℝ) / ((N : ℝ) * L.successiveMinima m i)) =
        Real.log ((L.successiveMinima m i)⁻¹) - Real.log (N : ℝ) := fun i _ ↦ by
      rw [one_div, mul_inv, Real.log_mul (inv_ne_zero (by exact_mod_cast hN_pos.ne'))
        (inv_ne_zero (L.successiveMinima_pos m i).ne'), Real.log_inv]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hsplit] at hlog_card
  have hbound : (I.card : ℝ) * Real.log (N : ℝ) ≤ 3 * (N : ℝ) * Real.log ((N : ℝ) + 2) := by
    have hlogN : Real.log (N : ℝ) ≤ Real.log ((N : ℝ) + 2) :=
      Real.log_le_log (by exact_mod_cast hN_pos) (by linarith)
    have hlog_nonneg : 0 ≤ Real.log ((N : ℝ) + 2) :=
      Real.log_nonneg (by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N])
    have hI_le : (I.card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Finset.card_le_univ I).trans_eq (Fintype.card_fin N)
    calc
      (I.card : ℝ) * Real.log (N : ℝ) ≤ (N : ℝ) * Real.log ((N : ℝ) + 2) :=
        mul_le_mul hI_le hlogN (Real.log_nonneg (by exact_mod_cast hN_pos)) (Nat.cast_nonneg N)
      _ ≤ 3 * (N : ℝ) * Real.log ((N : ℝ) + 2) := by
        nlinarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]
  linarith

private lemma exists_slice_convexBody (L : NormFilteredGradedAlgebra K A) (m k : ℕ)
    (hk_pos : 0 < k) (hk_le : k ≤ Module.finrank ℚ K * Module.finrank K (L.series m))
    (hI_eq_Iio : ∀ i : Fin (Module.finrank ℚ K * Module.finrank K (L.series m)),
      L.successiveMinima m i ≤ 1 ↔ (i : ℕ) < k) :
    ∃ K_0 : ConvexBody (EuclideanSpace ℝ (Fin k)),
      (0 : EuclideanSpace ℝ (Fin k)) ∈ interior (K_0 : Set (EuclideanSpace ℝ (Fin k))) ∧
      (∀ u : EuclideanSpace ℝ (Fin k), u ∈ K_0 → -u ∈ K_0) ∧
      L.arithSectionCount m =
        {z : Fin k → ℤ |
          intVecToEuclidean k z ∈ (K_0 : Set (EuclideanSpace ℝ (Fin k)))}.ncard ∧
      ∀ i : Fin k,
        ZLattice.successiveMin (stdIntLattice k) K_0 (i.cast finrank_euclideanSpace_fin.symm) =
          L.successiveMinima m (i.castLE hk_le) := by
  let N := Module.finrank ℚ K * Module.finrank K (L.series m)
  obtain ⟨b_raw, hb_flag⟩ := ZLattice.exists_basis_mem_flag_of_gauge_lt_successiveMin
    (stdIntLattice N) (L.zero_mem_interior_unitNormBody m)
  let bN : Basis (Fin N) ℤ (stdIntLattice N) := b_raw.reindex (finCongr finrank_euclideanSpace_fin)
  let b_sub : Fin k → EuclideanSpace ℝ (Fin N) := fun i ↦ (bN (i.castLE hk_le) : _)
  have hbN_ind : LinearIndependent ℝ (fun i : Fin N ↦ (bN i : EuclideanSpace ℝ (Fin N))) := by
    convert (bN.ofZLatticeBasis ℝ (stdIntLattice N)).linearIndependent using 1
    funext i
    exact (Basis.ofZLatticeBasis_apply ℝ (stdIntLattice N) bN i).symm
  have hb_sub_ind : LinearIndependent ℝ b_sub :=
    hbN_ind.comp _ (Fin.castLE_injective hk_le)
  let E_k : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := Submodule.span ℝ (Set.range b_sub)
  let b_Ek : Basis (Fin k) ℝ ↥E_k := Basis.span hb_sub_ind
  have hb_Ek_apply : ∀ i : Fin k, (b_Ek i : EuclideanSpace ℝ (Fin N)) = b_sub i := fun i ↦
    congrArg Subtype.val (Basis.span_apply hb_sub_ind i)
  let e_0 : ↥E_k ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
    (b_Ek.equiv (EuclideanSpace.basisFun (Fin k) ℝ).toBasis (Equiv.refl (Fin k)))
      |>.toContinuousLinearEquiv
  let ι_k : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    E_k.subtypeL.comp e_0.symm.toContinuousLinearMap
  have hι_k_inj : Function.Injective ι_k := Subtype.val_injective.comp e_0.symm.injective
  have hι_k_basis : ∀ i : Fin k, ι_k (EuclideanSpace.basisFun (Fin k) ℝ i) = b_sub i := fun i ↦ by
    change ((e_0.symm (EuclideanSpace.basisFun (Fin k) ℝ i) : ↥E_k) : EuclideanSpace ℝ (Fin N)) =
      b_sub i
    have h1 : e_0.symm (EuclideanSpace.basisFun (Fin k) ℝ i) = b_Ek i := by
      dsimp [e_0]
      rw [Basis.equiv_symm]
      change ((EuclideanSpace.basisFun (Fin k) ℝ).toBasis.equiv b_Ek (Equiv.refl (Fin k)).symm)
        ((EuclideanSpace.basisFun (Fin k) ℝ).toBasis i) = b_Ek i
      rw [Basis.equiv_apply]
      rfl
    rw [h1, hb_Ek_apply]
  have hι_k_int : ∀ u : EuclideanSpace ℝ (Fin k), u ∈ stdIntLattice k →
      ι_k u ∈ stdIntLattice N := fun u hu ↦ by
    obtain ⟨z, hz_eq⟩ := mem_stdIntLattice_iff_exists_intVec.mp hu
    have hu_sum : intVecToEuclidean k z =
        ∑ i : Fin k, (z i : ℤ) • EuclideanSpace.basisFun (Fin k) ℝ i := by
      have := (EuclideanSpace.basisFun (Fin k) ℝ).sum_repr (intVecToEuclidean k z)
      refine this.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [EuclideanSpace.basisFun_repr, intVecToEuclidean_apply, ← Int.cast_smul_eq_zsmul ℝ]
    rw [← hz_eq]
    change ι_k (intVecToEuclidean k z) ∈ stdIntLattice N
    rw [hu_sum, map_sum]
    simp_rw [map_zsmul]
    refine (stdIntLattice N).sum_mem fun i _ ↦ ?_
    change ((z i : ℤ) • ι_k (EuclideanSpace.basisFun (Fin k) ℝ i)) ∈ stdIntLattice N
    rw [hι_k_basis i]
    exact zsmul_mem (bN (i.castLE hk_le)).2 _
  let K_0 : ConvexBody (EuclideanSpace ℝ (Fin k)) :=
    { carrier := {u | L.euclideanNorm m (ι_k u) ≤ 1}
      convex' := fun x hx y hy a b ha hb hab ↦ by
        change L.euclideanNorm m (ι_k (a • x + b • y)) ≤ 1
        have hx' : L.euclideanNorm m (ι_k x) ≤ 1 := hx
        have hy' : L.euclideanNorm m (ι_k y) ≤ 1 := hy
        rw [map_add, map_smul, map_smul]
        exact (L.euclideanNorm_add_le m _ _).trans (by
          rw [L.euclideanNorm_smul m, L.euclideanNorm_smul m, abs_of_nonneg ha, abs_of_nonneg hb]
          nlinarith)
      isCompact' := by
        obtain ⟨c, hc, hle⟩ := L.exists_pos_mul_norm_le_euclideanNorm m
        obtain ⟨c', hc', hanti⟩ := LinearMap.exists_antilipschitzWith
          (ι_k.toLinearMap) (LinearMap.ker_eq_bot.mpr hι_k_inj)
        have hc'_pos : 0 < (c' : ℝ) := NNReal.coe_pos.mpr hc'
        refine Metric.isCompact_of_isClosed_isBounded
          (isClosed_le ((L.continuous_euclideanNorm m).comp ι_k.continuous) continuous_const) ?_
        refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin k)))
            (r := (1 / c) * (c' : ℝ))).subset fun u hu ↦ ?_
        simp only [Metric.mem_closedBall, dist_zero_right]
        have h1 : ‖u‖ ≤ (c' : ℝ) * ‖ι_k u‖ := by
          simpa [dist_zero_right] using hanti.le_mul_dist u 0
        have h2 : ‖ι_k u‖ ≤ 1 / c := (le_div_iff₀' hc).mpr ((hle (ι_k u)).trans hu)
        calc
          ‖u‖ ≤ (c' : ℝ) * ‖ι_k u‖ := h1
          _ ≤ (c' : ℝ) * (1 / c) := mul_le_mul_of_nonneg_left h2 hc'_pos.le
          _ = (1 / c) * (c' : ℝ) := mul_comm _ _
      nonempty' := ⟨0, by simp⟩ }
  have hK0_int : (0 : EuclideanSpace ℝ (Fin k)) ∈ interior (K_0 : Set _) := by
    have hopen : IsOpen {u | L.euclideanNorm m (ι_k u) < 1} :=
      isOpen_lt ((L.continuous_euclideanNorm m).comp ι_k.continuous) continuous_const
    have hsub : {u | L.euclideanNorm m (ι_k u) < 1} ⊆ (K_0 : Set _) :=
      fun _ (hu : L.euclideanNorm m (ι_k _) < 1) ↦ (hu.le : L.euclideanNorm m (ι_k _) ≤ 1)
    exact interior_maximal hsub hopen (by simp)
  have hK0_symm : ∀ u : EuclideanSpace ℝ (Fin k), u ∈ K_0 → -u ∈ K_0 := fun u hu ↦ by
    change L.euclideanNorm m (ι_k (-u)) ≤ 1
    rw [map_neg, L.euclideanNorm_neg m]
    exact hu
  have hK0_gauge : ∀ u, gauge (K_0 : Set _) u = L.euclideanNorm m (ι_k u) := fun u ↦ by
    by_cases hu : u = 0
    · simp [hu]
    · have h_pos1 : 0 < gauge (K_0 : Set _) u := (ConvexBody.gauge_pos_iff hK0_int).2 hu
      have h_pos2 : 0 < L.euclideanNorm m (ι_k u) :=
        L.euclideanNorm_pos_of_ne_zero m (fun h ↦ hu (hι_k_inj (h.trans (map_zero ι_k).symm)))
      have hiff : ∀ t : ℝ, 0 < t → (gauge (K_0 : Set _) u ≤ t ↔ L.euclideanNorm m (ι_k u) ≤ t) :=
        fun t ht ↦ by
          rw [ConvexBody.gauge_le_iff_mem_smul hK0_int ht]
          constructor
          · rintro ⟨w, hw, rfl⟩
            rw [map_smul, L.euclideanNorm_smul m, abs_of_pos ht]
            exact mul_le_of_le_one_right ht.le hw
          · intro hle
            refine ⟨t⁻¹ • u, ?_, smul_inv_smul₀ ht.ne' u⟩
            change L.euclideanNorm m (ι_k (t⁻¹ • u)) ≤ 1
            rw [map_smul, L.euclideanNorm_smul m, abs_inv, abs_of_pos ht]
            exact (inv_mul_le_one₀ ht).mpr hle
      exact le_antisymm ((hiff _ h_pos2).2 le_rfl) ((hiff _ h_pos1).1 le_rfl)
  have hbij_mem : ∀ v ∈ stdIntLattice N, L.euclideanNorm m v ≤ 1 →
      ∃ u ∈ stdIntLattice k, ι_k u = v := by
    intro v hv hnorm
    have hv_Ek : v ∈ E_k := by
      by_cases hkN : k = N
      · subst hkN
        have htop : E_k = ⊤ := by
          rw [eq_top_iff]
          intro x _
          have hx := (bN.ofZLatticeBasis ℝ (stdIntLattice N)).sum_repr x
          rw [← hx]
          refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
          exact Submodule.subset_span ⟨i, by simp [b_sub]⟩
        rw [htop]
        trivial
      · have hk_lt : k < N := lt_of_le_of_ne hk_le hkN
        have hgt : 1 < L.successiveMinima m ⟨k, hk_lt⟩ :=
          not_le.mp ((hI_eq_Iio ⟨k, hk_lt⟩).not.mpr (lt_irrefl k))
        have hlt_gauge : gauge (L.unitNormBody m : Set _) v <
            ZLattice.successiveMin (stdIntLattice N) (L.unitNormBody m)
              ⟨k, finrank_euclideanSpace_fin (𝕜 := ℝ) ▸ hk_lt⟩ := by
          rw [L.gauge_unitNormBody_eq m v]
          exact hnorm.trans_lt hgt
        have hflag := hb_flag ⟨k, finrank_euclideanSpace_fin (𝕜 := ℝ) ▸ hk_lt⟩ v hv hlt_gauge
        rw [Basis.flag] at hflag
        refine Submodule.span_le.mpr ?_ hflag
        rintro _ ⟨i, hi, rfl⟩
        have hi_lt : (i : ℕ) < k := by simpa [Fin.lt_def] using hi
        refine Submodule.subset_span ⟨⟨i, hi_lt⟩, ?_⟩
        simp [b_sub, bN, Basis.ofZLatticeBasis_apply]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv_Ek
    let z := bN.equivFun ⟨v, hv⟩
    have hv_sum : ∑ i : Fin N, (z i : ℝ) • (bN i : EuclideanSpace ℝ (Fin N)) = v := by
      have hsub := congrArg Subtype.val (bN.sum_equivFun ⟨v, hv⟩)
      simp only [Submodule.coe_sum, SetLike.val_smul] at hsub
      change ∑ i : Fin N, (z i : ℤ) • (bN i : EuclideanSpace ℝ (Fin N)) = v at hsub
      simpa only [Int.cast_smul_eq_zsmul ℝ] using hsub
    have hc_eq : ∀ i : Fin N, (if h : (i : ℕ) < k then c ⟨i, h⟩ else 0) = (z i : ℝ) := fun i ↦ by
      have hdiff : ∑ j : Fin N, ((if h : (j : ℕ) < k then c ⟨j, h⟩ else 0) - (z j : ℝ)) •
          (bN j : EuclideanSpace ℝ (Fin N)) = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, hv_sum, sub_eq_zero]
        have h1 : ∑ j : Fin N, (if h : (j : ℕ) < k then c ⟨j, h⟩ else 0) •
            (bN j : EuclideanSpace ℝ (Fin N)) = ∑ j : Fin k, c j • b_sub j := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ (j : ℕ) < k)]
          have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬(j : ℕ) < k),
              (if h : (j : ℕ) < k then c ⟨j, h⟩ else 0) •
                (bN j : EuclideanSpace ℝ (Fin N)) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              have hnj : ¬(j : ℕ) < k := (Finset.mem_filter.mp hj).2
              simp [hnj]
          rw [h0, add_zero]
          refine Finset.sum_bij (fun j hj ↦ (⟨j, (Finset.mem_filter.mp hj).2⟩ : Fin k))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
            (fun j _ ↦ ⟨j.castLE hk_le,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
            (fun j hj ↦ by
              have hj_lt : (j : ℕ) < k := (Finset.mem_filter.mp hj).2
              simp only [hj_lt, ↓reduceDIte, b_sub]
              rfl)
        rw [h1, hc]
      have h0 := Fintype.linearIndependent_iff.mp hbN_ind _ hdiff i
      exact sub_eq_zero.mp h0
    refine ⟨intVecToEuclidean k fun i ↦ z (i.castLE hk_le),
      intVecToEuclidean_mem_stdIntLattice k _, ?_⟩
    have h_u_sum : intVecToEuclidean k (fun i ↦ z (i.castLE hk_le)) =
        ∑ i : Fin k, (z (i.castLE hk_le) : ℝ) • EuclideanSpace.basisFun (Fin k) ℝ i := by
      have := (EuclideanSpace.basisFun (Fin k) ℝ).sum_repr
        (intVecToEuclidean k fun i ↦ z (i.castLE hk_le))
      refine this.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      simp
    rw [h_u_sum, map_sum]
    simp_rw [map_smul, hι_k_basis]
    rw [← hc]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := hc_eq (i.castLE hk_le)
    simp only [Fin.val_castLE, i.isLt, ↓reduceDIte] at hi
    rw [hi]
  have hcount_eq : L.arithSectionCount m =
      {z : Fin k → ℤ |
        intVecToEuclidean k z ∈ (K_0 : Set (EuclideanSpace ℝ (Fin k)))}.ncard := by
    rw [L.arithSectionCount_eq_ncard_intVec m]
    let S₁ : Set (Fin N → ℤ) := {z | L.euclideanNorm m (intVecToEuclidean N z) ≤ 1}
    let S₂ : Set (Fin k → ℤ) := {z | intVecToEuclidean k z ∈ (K_0 : Set _)}
    have hbij : ∀ z ∈ S₁, ∃ w ∈ S₂, ι_k (intVecToEuclidean k w) =
        intVecToEuclidean N z := fun z hz ↦ by
      obtain ⟨u, hu, heq⟩ := hbij_mem (intVecToEuclidean N z)
        (intVecToEuclidean_mem_stdIntLattice N z) hz
      obtain ⟨w, rfl⟩ := mem_stdIntLattice_iff_exists_intVec.mp hu
      exact ⟨w, by
        change L.euclideanNorm m (ι_k (intVecToEuclidean k w)) ≤ 1
        rw [heq]; exact hz, heq⟩
    have hS₁_fin : S₁.Finite := by
      obtain ⟨c, hc, hle⟩ := L.exists_pos_mul_norm_le_euclideanNorm m
      refine (finite_preimage_intVecToEuclidean_of_isBounded
        (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin N))) (r := 1 / c))).subset
        fun w hw ↦ ?_
      simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
      exact (le_div_iff₀' hc).mpr ((hle _).trans hw)
    refine (Set.ncard_congr (fun w _ ↦ Classical.choose (mem_stdIntLattice_iff_exists_intVec.mp
      (hι_k_int _ (intVecToEuclidean_mem_stdIntLattice k w)))) ?_ ?_ ?_).symm
    · intro w hw
      have hspec := Classical.choose_spec (mem_stdIntLattice_iff_exists_intVec.mp
        (hι_k_int _ (intVecToEuclidean_mem_stdIntLattice k w)))
      change L.euclideanNorm m _ ≤ 1
      rw [hspec]
      exact hw
    · intro w₁ w₂ _ _ heq
      have hspec₁ := Classical.choose_spec (mem_stdIntLattice_iff_exists_intVec.mp
        (hι_k_int _ (intVecToEuclidean_mem_stdIntLattice k w₁)))
      have hspec₂ := Classical.choose_spec (mem_stdIntLattice_iff_exists_intVec.mp
        (hι_k_int _ (intVecToEuclidean_mem_stdIntLattice k w₂)))
      have h_eq : ι_k (intVecToEuclidean k w₁) = ι_k (intVecToEuclidean k w₂) :=
        hspec₁.symm.trans ((congrArg (intVecToEuclidean N) heq).trans hspec₂)
      exact intVecToEuclidean_injective k (hι_k_inj h_eq)
    · intro z hz
      obtain ⟨w, hw, heq⟩ := hbij z hz
      refine ⟨w, hw, intVecToEuclidean_injective N ?_⟩
      exact (Classical.choose_spec (mem_stdIntLattice_iff_exists_intVec.mp
        (hι_k_int _ (intVecToEuclidean_mem_stdIntLattice k w)))).trans heq
  have hmin_eq : ∀ i : Fin k,
      ZLattice.successiveMin (stdIntLattice k) K_0 (i.cast finrank_euclideanSpace_fin.symm) =
        L.successiveMinima m (i.castLE hk_le) := fun i ↦ by
    apply le_antisymm
    · obtain ⟨a_raw, ha_ind, haL⟩ := ZLattice.exists_linearIndependent_gauge_eq_successiveMin
        (stdIntLattice N) (L.zero_mem_interior_unitNormBody m)
      have hsub : ∀ j : Fin (i + 1), ∃ u ∈ stdIntLattice k,
          ι_k u = a_raw ⟨j, finrank_euclideanSpace_fin (𝕜 := ℝ) ▸
            lt_of_lt_of_le (Fin.isLt j) (Nat.le_trans (Fin.isLt i) hk_le)⟩ :=
        fun j ↦ by
          let jN : Fin N := ⟨j, lt_of_lt_of_le (Fin.isLt j) (Nat.le_trans (Fin.isLt i) hk_le)⟩
          have hj_le : L.euclideanNorm m (a_raw (jN.cast finrank_euclideanSpace_fin.symm)) ≤ 1 := by
            rw [← L.gauge_unitNormBody_eq m _, (haL _).2]
            exact (hI_eq_Iio jN).mpr (lt_of_lt_of_le (Fin.isLt j) (Fin.isLt i))
          exact hbij_mem _ (haL _).1 hj_le
      choose u huL hu_eq using hsub
      have hu_ind : LinearIndependent ℝ u := by
        have hcomp : ι_k.toLinearMap ∘ u = fun j : Fin (i + 1) ↦
            a_raw ⟨j, finrank_euclideanSpace_fin (𝕜 := ℝ) ▸ lt_of_lt_of_le (Fin.isLt j)
              (Nat.le_trans (Fin.isLt i) hk_le)⟩ := funext hu_eq
        refine LinearIndependent.of_comp ι_k.toLinearMap ?_
        rw [hcomp]
        exact ha_ind.comp _ (fun _ _ h ↦
          Fin.ext (congrArg (Fin.val : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) → ℕ) h))
      refine ZLattice.successiveMin_le (L.successiveMinima_pos m (i.castLE hk_le)).le hu_ind huL
        fun j ↦ ?_
      let jN : Fin N := ⟨j, lt_of_lt_of_le (Fin.isLt j) (Nat.le_trans (Fin.isLt i) hk_le)⟩
      rw [← ConvexBody.gauge_le_iff_mem_smul hK0_int
        (L.successiveMinima_pos m (i.castLE hk_le)), hK0_gauge, hu_eq j,
        ← L.gauge_unitNormBody_eq m _]
      change gauge (L.unitNormBody m : Set _)
        (a_raw (jN.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)) ≤ _
      rw [(haL (jN.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)).2]
      exact L.monotone_successiveMinima m (show jN ≤ i.castLE hk_le by
        simp only [jN, Fin.le_def]; exact Fin.is_le j)
    · obtain ⟨a_k, ha_k_ind, ha_k⟩ := ZLattice.exists_linearIndependent_gauge_eq_successiveMin
        (stdIntLattice k) hK0_int
      let w : Fin ((i : ℕ) + 1) → EuclideanSpace ℝ (Fin N) := fun j ↦
        ι_k.toLinearMap (a_k ⟨j, finrank_euclideanSpace_fin (𝕜 := ℝ) ▸
          lt_of_lt_of_le (Fin.isLt j) (Fin.isLt i)⟩)
      have hw_ind : LinearIndependent ℝ w := by
        have h_sub_ind : LinearIndependent ℝ (fun j : Fin ((i : ℕ) + 1) ↦
            a_k ⟨j, finrank_euclideanSpace_fin (𝕜 := ℝ) ▸
              lt_of_lt_of_le (Fin.isLt j) (Fin.isLt i)⟩) :=
          ha_k_ind.comp _ (fun _ _ h ↦ Fin.ext
            (congrArg (Fin.val : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin k))) → ℕ) h))
        exact h_sub_ind.map' ι_k.toLinearMap (LinearMap.ker_eq_bot.mpr hι_k_inj)
      have hw_lat : ∀ j, w j ∈ stdIntLattice N := fun j ↦ hι_k_int _ (ha_k _).1
      have ht_pos : 0 < ZLattice.successiveMin (stdIntLattice k) K_0
          (i.cast finrank_euclideanSpace_fin.symm) :=
        ZLattice.successiveMin_pos _ hK0_int _
      have hw_K : ∀ j, w j ∈ ZLattice.successiveMin (stdIntLattice k) K_0
          (i.cast finrank_euclideanSpace_fin.symm) •
            (L.unitNormBody m : Set (EuclideanSpace ℝ (Fin N))) := fun j ↦ by
        rw [← ConvexBody.gauge_le_iff_mem_smul (L.zero_mem_interior_unitNormBody m) ht_pos,
          L.gauge_unitNormBody_eq m]
        change L.euclideanNorm m (ι_k (a_k _)) ≤ _
        rw [← hK0_gauge, (ha_k _).2]
        exact ZLattice.monotone_successiveMin _ hK0_int
          (show (⟨j, _⟩ : Fin _) ≤ i.cast finrank_euclideanSpace_fin.symm by
            simp only [Fin.le_def]; exact Fin.is_le j)
      exact ZLattice.successiveMin_le ht_pos.le hw_ind hw_lat hw_K
  exact ⟨K_0, hK0_int, hK0_symm, hcount_eq, hmin_eq⟩

private lemma exists_reduced_minima_body (L : NormFilteredGradedAlgebra K A) (m k : ℕ)
    (hk_pos : 0 < k) (hk_le : k ≤ Module.finrank ℚ K * Module.finrank K (L.series m))
    (hI_eq_Iio : ∀ i : Fin (Module.finrank ℚ K * Module.finrank K (L.series m)),
      L.successiveMinima m i ≤ 1 ↔ (i : ℕ) < k) :
    ∃ K_1 : ConvexBody (EuclideanSpace ℝ (Fin k)),
      (0 : EuclideanSpace ℝ (Fin k)) ∈ interior (K_1 : Set (EuclideanSpace ℝ (Fin k))) ∧
      (∀ x : EuclideanSpace ℝ (Fin k), x ∈ K_1 → -x ∈ K_1) ∧
      (∀ i : Fin k, gauge (K_1 : Set (EuclideanSpace ℝ (Fin k)))
        (EuclideanSpace.basisFun (Fin k) ℝ i) ≤ (k : ℝ)) ∧
      L.arithSectionCount m =
        {z : Fin k → ℤ |
          intVecToEuclidean k z ∈ (K_1 : Set (EuclideanSpace ℝ (Fin k)))}.ncard ∧
      ∀ i : Fin k,
        ZLattice.successiveMin (stdIntLattice k) K_1 (i.cast finrank_euclideanSpace_fin.symm) =
          L.successiveMinima m (i.castLE hk_le) := by
  obtain ⟨K_0, hK0_int, hK0_symm, hcount_eq, hmin_eq⟩ :=
    L.exists_slice_convexBody m k hk_pos hk_le hI_eq_Iio
  obtain ⟨c_basis, hc_smul⟩ := ZLattice.exists_basis_mem_smul_successiveMin
    (stdIntLattice k) hK0_int hK0_symm
  let cN : Basis (Fin k) ℤ (stdIntLattice k) :=
    c_basis.reindex (finCongr finrank_euclideanSpace_fin)
  let cR : Basis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)) := cN.ofZLatticeBasis ℝ (stdIntLattice k)
  let A_eq : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
    (cR.equiv (EuclideanSpace.basisFun (Fin k) ℝ).toBasis (Equiv.refl (Fin k)))
      |>.toContinuousLinearEquiv
  let K_1 : ConvexBody (EuclideanSpace ℝ (Fin k)) := K_0.map A_eq.toContinuousLinearMap
  have hcR_eq : ∀ i : Fin k, (cN i : EuclideanSpace ℝ (Fin k)) = cR i := fun i ↦
    (Basis.ofZLatticeBasis_apply ℝ (stdIntLattice k) cN i).symm
  have hAe : ∀ i : Fin k, A_eq (cR i) = EuclideanSpace.basisFun (Fin k) ℝ i := fun i ↦ by
    change (cR.equiv (EuclideanSpace.basisFun (Fin k) ℝ).toBasis (Equiv.refl (Fin k))) (cR i) = _
    simp
  have hA_lat : (stdIntLattice k).map
      ((A_eq : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] _).restrictScalars ℤ) = stdIntLattice k := by
    apply le_antisymm
    · rintro y ⟨x, hx, rfl⟩
      have hx_sum := congrArg Subtype.val (cN.sum_equivFun ⟨x, hx⟩).symm
      simp only [Submodule.coe_sum, SetLike.val_smul] at hx_sum
      change x = ∑ i : Fin k, (cN.equivFun ⟨x, hx⟩ i : ℤ) •
        (cN i : EuclideanSpace ℝ (Fin k)) at hx_sum
      rw [hx_sum, map_sum]
      simp_rw [map_zsmul]
      refine (stdIntLattice k).sum_mem fun i _ ↦ ?_
      change ((cN.equivFun ⟨x,
        hx⟩ i : ℤ) • A_eq (cN i : EuclideanSpace ℝ (Fin k))) ∈ stdIntLattice k
      rw [hcR_eq i, hAe i]
      refine zsmul_mem ?_ _
      change (EuclideanSpace.basisFun (Fin k) ℝ).toBasis i ∈
        Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin k) ℝ).toBasis)
      exact Submodule.subset_span ⟨i, rfl⟩
    · intro y hy
      obtain ⟨z, rfl⟩ := mem_stdIntLattice_iff_exists_intVec.mp hy
      let x : stdIntLattice k := cN.equivFun.symm z
      refine ⟨x.1, x.2, ?_⟩
      have hx_sum := congrArg Subtype.val (cN.sum_equivFun x).symm
      simp only [Submodule.coe_sum, SetLike.val_smul] at hx_sum
      change x.1 = ∑ i : Fin k, (cN.equivFun x i : ℤ) •
        (cN i : EuclideanSpace ℝ (Fin k)) at hx_sum
      rw [show cN.equivFun x = z from cN.equivFun.apply_symm_apply z] at hx_sum
      rw [hx_sum, map_sum]
      have hterm : ∀ i : Fin k,
          ((A_eq : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] _).restrictScalars ℤ)
            ((z i : ℤ) • (cN i : EuclideanSpace ℝ (Fin k))) =
          (z i : ℝ) • EuclideanSpace.basisFun (Fin k) ℝ i := fun i ↦ by
        change A_eq ((z i : ℤ) • (cN i : EuclideanSpace ℝ (Fin k))) = _
        rw [map_zsmul, hcR_eq i, hAe i, Int.cast_smul_eq_zsmul ℝ]
      simp_rw [hterm]
      exact (EuclideanSpace.basisFun (Fin k) ℝ).sum_repr (intVecToEuclidean k z)
  have hK1_int : (0 : EuclideanSpace ℝ (Fin k)) ∈ interior (K_1 : Set (EuclideanSpace ℝ (Fin k)))
    := by
    rw [ConvexBody.coe_map]
    change (0 : EuclideanSpace ℝ (Fin k)) ∈ interior (A_eq.toHomeomorph '' (K_0 : Set _))
    rw [← A_eq.toHomeomorph.image_interior (K_0 : Set _)]
    exact ⟨0, hK0_int, A_eq.map_zero⟩
  have hK1_symm : ∀ x : EuclideanSpace ℝ (Fin k), x ∈ K_1 → -x ∈ K_1 := by
    intro x hx
    change x ∈ (K_1 : Set (EuclideanSpace ℝ (Fin k))) at hx
    change -x ∈ (K_1 : Set (EuclideanSpace ℝ (Fin k)))
    rw [ConvexBody.coe_map] at hx ⊢
    obtain ⟨u, hu, rfl⟩ := hx
    exact ⟨-u, hK0_symm u hu, A_eq.map_neg u⟩
  have hK1_basis : ∀ i : Fin k,
      gauge (K_1 : Set (EuclideanSpace ℝ (Fin k))) (EuclideanSpace.basisFun (Fin k) ℝ i) ≤
        (k : ℝ) := fun i ↦ by
    rw [← hAe i]
    have h_gauge_A : gauge (K_1 : Set (EuclideanSpace ℝ (Fin k))) (A_eq (cR i)) =
        gauge (K_0 : Set (EuclideanSpace ℝ (Fin k))) (cR i) := by
      have hpos1 : 0 < gauge (K_1 : Set (EuclideanSpace ℝ (Fin k))) (A_eq (cR i)) :=
        (ConvexBody.gauge_pos_iff hK1_int).2
          (fun h ↦ cR.ne_zero i (A_eq.injective (h.trans A_eq.map_zero.symm)))
      have hpos0 : 0 < gauge (K_0 : Set (EuclideanSpace ℝ (Fin k))) (cR i) :=
        (ConvexBody.gauge_pos_iff hK0_int).2 (cR.ne_zero i)
      have hiff : ∀ t : ℝ, 0 < t →
          (gauge (K_1 : Set (EuclideanSpace ℝ (Fin k))) (A_eq (cR i)) ≤ t ↔
           gauge (K_0 : Set (EuclideanSpace ℝ (Fin k))) (cR i) ≤ t) := fun t ht ↦ by
        rw [ConvexBody.gauge_le_iff_mem_smul hK1_int ht,
          ConvexBody.gauge_le_iff_mem_smul hK0_int ht, ConvexBody.coe_map]
        constructor
        · rintro ⟨_, ⟨u, hu, rfl⟩, heq⟩
          dsimp only at heq
          change t • A_eq u = A_eq (cR i) at heq
          rw [← map_smul] at heq
          exact ⟨u, hu, A_eq.injective heq⟩
        · rintro ⟨u, hu, heq⟩
          dsimp only at heq
          refine ⟨A_eq u, ⟨u, hu, rfl⟩, ?_⟩
          dsimp only
          change t • A_eq u = A_eq (cR i)
          rw [← map_smul, heq]
      exact le_antisymm ((hiff _ hpos0).2 le_rfl) ((hiff _ hpos1).1 le_rfl)
    rw [h_gauge_A]
    have hc_mem := hc_smul (i.cast finrank_euclideanSpace_fin.symm)
    have hpos_m : 0 < max 1 (((((i.cast finrank_euclideanSpace_fin.symm :
        Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin k)))) : ℕ) : ℝ) + 1) / 2) *
        ZLattice.successiveMin (stdIntLattice k) K_0 (i.cast finrank_euclideanSpace_fin.symm) :=
      mul_pos (lt_max_of_lt_left one_pos) (ZLattice.successiveMin_pos _ hK0_int _)
    rw [← ConvexBody.gauge_le_iff_mem_smul hK0_int hpos_m] at hc_mem
    have hmin_le : ZLattice.successiveMin (stdIntLattice k) K_0
        (i.cast finrank_euclideanSpace_fin.symm) ≤ 1 := by
      rw [hmin_eq i]
      exact (hI_eq_Iio (i.castLE hk_le)).mpr i.isLt
    have hmax_le : max 1 ((((i : ℕ) : ℝ) + 1) / 2) ≤ (k : ℝ) := by
      refine max_le (by exact_mod_cast hk_pos) ?_
      have hi1 : ((i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast i.isLt
      linarith [show (0 : ℝ) ≤ (i : ℕ) from Nat.cast_nonneg _]
    calc
      gauge (K_0 : Set _) (cR i)
        = gauge (K_0 : Set _) ((c_basis (i.cast finrank_euclideanSpace_fin.symm) :
            ↥(stdIntLattice k)) : EuclideanSpace ℝ (Fin k)) := by
          rw [← hcR_eq i]
          dsimp only [cN]
          rw [Basis.reindex_apply]
          rfl
      _ ≤ max 1 ((((i : ℕ) : ℝ) + 1) / 2) *
          ZLattice.successiveMin (stdIntLattice k) K_0
            (i.cast finrank_euclideanSpace_fin.symm) := hc_mem
      _ ≤ (k : ℝ) * 1 := mul_le_mul hmax_le hmin_le
          (ZLattice.successiveMin_pos _ hK0_int _).le (Nat.cast_nonneg k)
      _ = k := mul_one _
  have hcount_K1 : L.arithSectionCount m =
      {z : Fin k → ℤ |
        intVecToEuclidean k z ∈ (K_1 : Set (EuclideanSpace ℝ (Fin k)))}.ncard := by
    rw [hcount_eq]
    have hA_pre : ∀ z : Fin k → ℤ, intVecToEuclidean k z ∈ (stdIntLattice k : Set _) :=
      fun z ↦ intVecToEuclidean_mem_stdIntLattice k z
    let f_lat : stdIntLattice k ≃ stdIntLattice k :=
      { toFun := fun x ↦ ⟨A_eq x.1, by
          have hx : A_eq x.1 ∈ (stdIntLattice k).map
              ((A_eq : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] _).restrictScalars ℤ) :=
            Submodule.mem_map_of_mem x.2
          rw [hA_lat] at hx
          exact hx⟩
        invFun := fun y ↦ ⟨A_eq.symm y.1, by
          let yv : EuclideanSpace ℝ (Fin k) := y.1
          have hy : yv ∈ stdIntLattice k := y.2
          rw [← hA_lat, Submodule.mem_map] at hy
          obtain ⟨x, hx, hxy⟩ := hy
          simpa [yv, ← hxy] using hx⟩
        left_inv := fun x ↦ Subtype.ext (A_eq.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (A_eq.apply_symm_apply y.1) }
    refine Set.ncard_congr (fun z _ ↦ Classical.choose
      (mem_stdIntLattice_iff_exists_intVec.mp (f_lat ⟨intVecToEuclidean k z, hA_pre z⟩).2)) ?_ ?_ ?_
    · intro z hz
      have hspec := Classical.choose_spec
        (mem_stdIntLattice_iff_exists_intVec.mp (f_lat ⟨intVecToEuclidean k z, hA_pre z⟩).2)
      change (WithLp.toLp 2 fun i ↦ _) ∈ (K_1 : Set (EuclideanSpace ℝ (Fin k)))
      rw [hspec, ConvexBody.coe_map]
      exact ⟨intVecToEuclidean k z, hz, rfl⟩
    · intro z₁ z₂ _ _ heq
      have hspec₁ := Classical.choose_spec
        (mem_stdIntLattice_iff_exists_intVec.mp (f_lat ⟨intVecToEuclidean k z₁, hA_pre z₁⟩).2)
      have hspec₂ := Classical.choose_spec
        (mem_stdIntLattice_iff_exists_intVec.mp (f_lat ⟨intVecToEuclidean k z₂, hA_pre z₂⟩).2)
      have hA_eq : A_eq (intVecToEuclidean k z₁) = A_eq (intVecToEuclidean k z₂) :=
        hspec₁.symm.trans ((congrArg (intVecToEuclidean k) heq).trans hspec₂)
      exact intVecToEuclidean_injective k (A_eq.injective hA_eq)
    · intro w hw
      change intVecToEuclidean k w ∈ (K_1 : Set (EuclideanSpace ℝ (Fin k))) at hw
      rw [ConvexBody.coe_map] at hw
      obtain ⟨u, hu, heq⟩ := hw
      have hu_lat : u ∈ stdIntLattice k := by
        have heq' : A_eq u = intVecToEuclidean k w := heq
        have hAu : A_eq u ∈ (stdIntLattice k).map
            ((A_eq : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] _).restrictScalars ℤ) := by
          rw [hA_lat, heq']
          exact intVecToEuclidean_mem_stdIntLattice k w
        rw [Submodule.mem_map] at hAu
        obtain ⟨x, hx, hxu⟩ := hAu
        simpa [A_eq.injective hxu] using hx
      obtain ⟨z, rfl⟩ := mem_stdIntLattice_iff_exists_intVec.mp hu_lat
      refine ⟨z, hu, intVecToEuclidean_injective k ?_⟩
      exact (Classical.choose_spec (mem_stdIntLattice_iff_exists_intVec.mp
        (f_lat ⟨intVecToEuclidean k z, hA_pre z⟩).2)).trans heq
  have hmin_eq₁ : ∀ i : Fin k,
      ZLattice.successiveMin (stdIntLattice k) K_1 (i.cast finrank_euclideanSpace_fin.symm) =
        L.successiveMinima m (i.castLE hk_le) := fun i ↦ by
    have hmap := ZLattice.successiveMin_map (stdIntLattice k) K_0
      (f := A_eq.toContinuousLinearMap) A_eq.injective
      (i := i.cast finrank_euclideanSpace_fin.symm)
      (j := i.cast finrank_euclideanSpace_fin.symm) rfl
    have hA_lat' : (stdIntLattice k).map
        ((A_eq.toContinuousLinearMap : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] _).restrictScalars ℤ) =
        stdIntLattice k := hA_lat
    rw [hA_lat'] at hmap
    exact hmap.trans (hmin_eq i)
  exact ⟨K_1, hK1_int, hK1_symm, hK1_basis, hcount_K1, hmin_eq₁⟩

private lemma abs_h0Hat_sub_sum_upper (L : NormFilteredGradedAlgebra K A) (m : ℕ) :
    L.h0Hat m ≤ ∑ i, max (-Real.log (L.successiveMinima m i)) 0 +
      3 * ((Module.finrank ℚ K * Module.finrank K (L.series m) : ℕ) : ℝ) *
        Real.log ((Module.finrank ℚ K * Module.finrank K (L.series m) : ℕ) + 2) := by
  let N := Module.finrank ℚ K * Module.finrank K (L.series m)
  let I : Finset (Fin N) := Finset.univ.filter fun i ↦ L.successiveMinima m i ≤ 1
  have hsum_eq : ∑ i : Fin N, max (-Real.log (L.successiveMinima m i)) 0 =
      ∑ i ∈ I, Real.log ((L.successiveMinima m i)⁻¹) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ L.successiveMinima m i ≤ 1)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬L.successiveMinima m i ≤ 1),
        max (-Real.log (L.successiveMinima m i)) 0 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hgt : 1 < L.successiveMinima m i := not_le.mp (Finset.mem_filter.mp hi).2
      exact max_eq_right (neg_nonpos.mpr (Real.log_nonneg hgt.le))
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hle : L.successiveMinima m i ≤ 1 := (Finset.mem_filter.mp hi).2
    have hnonneg : 0 ≤ -Real.log (L.successiveMinima m i) :=
      neg_nonneg.mpr (Real.log_nonpos (L.successiveMinima_pos m i).le hle)
    rw [max_eq_left hnonneg, Real.log_inv]
  rw [hsum_eq]
  let k := I.card
  by_cases hk0 : k = 0
  · have hk_empty : I = ∅ := Finset.card_eq_zero.mp hk0
    have hcard_one : L.arithSectionCount m = 1 := by
      rw [L.arithSectionCount_eq_ncard_intVec m]
      have hset : {z : Fin N → ℤ |
          L.euclideanNorm m (intVecToEuclidean N z) ≤ 1} = {0} := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · intro hz
          by_cases hz0 : z = 0
          · exact hz0
          · exfalso
            have hN_pos : 0 < N := by
              by_contra h0
              exact hz0 (funext fun i ↦ False.elim (h0 (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)))
            have h0_not : (⟨0, hN_pos⟩ : Fin N) ∉ I := by rw [hk_empty]; simp
            have hgt : 1 < L.successiveMinima m ⟨0, hN_pos⟩ := by
              simpa [I] using h0_not
            have hlat_ne : intVecToEuclidean N z ≠ 0 := by
              intro h
              exact hz0 (intVecToEuclidean_injective N (h.trans (by ext l; simp)))
            have hle_min : ZLattice.successiveMin (stdIntLattice N) (L.unitNormBody m)
                ⟨0, finrank_euclideanSpace_fin (𝕜 := ℝ) ▸ hN_pos⟩ ≤ 1 := by
              rw [ZLattice.successiveMin_zero_le_iff _ (L.zero_mem_interior_unitNormBody m)
                (finrank_euclideanSpace_fin (𝕜 := ℝ) ▸ hN_pos) zero_le_one]
              refine ⟨intVecToEuclidean N z, intVecToEuclidean_mem_stdIntLattice N z,
                hlat_ne, ?_⟩
              rw [one_smul]
              exact hz
            exact hgt.not_ge hle_min
        · rintro rfl
          change L.euclideanNorm m (WithLp.toLp 2 fun _ : Fin N ↦ ((0 : ℤ) : ℝ)) ≤ 1
          rw [show (WithLp.toLp 2 fun _ : Fin N ↦ ((0 : ℤ) : ℝ)) = 0 by ext; simp]
          simp
      change {z : Fin N → ℤ | L.euclideanNorm m (intVecToEuclidean N z) ≤ 1}.ncard = 1
      rw [hset, Set.ncard_singleton]
    rw [L.h0Hat_def m, hcard_one, Nat.cast_one, Real.log_one, hk_empty, Finset.sum_empty]
    have hlog_nonneg : 0 ≤ Real.log ((N : ℝ) + 2) :=
      Real.log_nonneg (by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N])
    positivity
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  have hk_le : k ≤ N := (Finset.card_le_univ I).trans_eq (Fintype.card_fin N)
  have hI_eq_Iio : ∀ i : Fin N, i ∈ I ↔ (i : ℕ) < k := fun i ↦ by
    have hmono := L.monotone_successiveMinima m
    constructor
    · intro hi
      by_contra hge
      have hk_le_i : k ≤ (i : ℕ) := not_lt.mp hge
      have hsub : Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) ≤ (i : ℕ)) ⊆ I := fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hmono hj).trans (Finset.mem_filter.mp hi).2
      have hcard : (i : ℕ) + 1 ≤ k := by
        calc
          (i : ℕ) + 1 = (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) ≤ (i : ℕ)).card := by
            have h_eq : Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) ≤ (i : ℕ)) =
                Finset.Iic i := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def]
            rw [h_eq, Fin.card_Iic]
          _ ≤ I.card := Finset.card_le_card hsub
      omega
    · intro hi_lt
      by_contra hni
      have hsub : I ⊆ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < (i : ℕ)) := fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hij
        have hij' : i ≤ j := not_lt.mp hij
        have h1 : 1 < L.successiveMinima m i := not_le.mp (by simpa [I] using hni)
        exact h1.not_ge ((hmono hij').trans (Finset.mem_filter.mp hj).2)
      have hcard : k ≤ (i : ℕ) := by
        calc
          k = I.card := rfl
          _ ≤ (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < (i : ℕ)).card :=
            Finset.card_le_card hsub
          _ = (i : ℕ) := by
            have h_eq : Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < (i : ℕ)) =
                Finset.Iio i := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
            rw [h_eq, Fin.card_Iio]
      omega
  obtain ⟨K_1, hK1_int, hK1_symm, hK1_basis, hcount_K1, hmin_eq⟩ :=
    L.exists_reduced_minima_body m k hk_pos hk_le (fun i ↦ by simpa [I] using hI_eq_Iio i)
  let S_K1 : Set (Fin k → ℤ) :=
    {z | intVecToEuclidean k z ∈ (K_1 : Set (EuclideanSpace ℝ (Fin k)))}
  have hS_K1_fin : S_K1.Finite :=
    finite_preimage_intVecToEuclidean_of_isBounded K_1.isCompact.isBounded
  let F := hS_K1_fin.toFinset
  have hcell_sub : ∀ z ∈ F, intVecToEuclidean k z +ᵥ halfOpenUnitCube k ⊆
      (1 + (k : ℝ) ^ 2) • (K_1 : Set (EuclideanSpace ℝ (Fin k))) := by
    intro z hz u hu
    obtain ⟨v, hv, rfl⟩ := Set.mem_vadd_set.mp hu
    have hz_mem : intVecToEuclidean k z ∈ (K_1 : Set (EuclideanSpace ℝ (Fin k))) :=
      hS_K1_fin.mem_toFinset.mp hz
    have hgz : gauge (K_1 : Set (EuclideanSpace ℝ (Fin k))) (intVecToEuclidean k z) ≤ 1 :=
      (ConvexBody.gauge_le_iff_mem_smul hK1_int zero_lt_one).2 (by simpa using hz_mem)
    have hgv : gauge (K_1 : Set (EuclideanSpace ℝ (Fin k))) v ≤ (k : ℝ) ^ 2 := by
      have hv_sum : v = ∑ i : Fin k, v i • EuclideanSpace.basisFun (Fin k) ℝ i :=
        ((EuclideanSpace.basisFun (Fin k) ℝ).sum_repr v).symm
      have hle : gauge (K_1 : Set (EuclideanSpace ℝ (Fin k))) v ≤ ∑ i : Fin k, |v i| *
          gauge (K_1 : Set (EuclideanSpace ℝ (Fin k))) (EuclideanSpace.basisFun (Fin k) ℝ i) := by
        conv_lhs => rw [hv_sum]
        calc
          gauge (K_1 : Set (EuclideanSpace ℝ (Fin k)))
              (∑ i : Fin k, v i • EuclideanSpace.basisFun (Fin k) ℝ i)
            ≤ ∑ i : Fin k, gauge (K_1 : Set (EuclideanSpace ℝ (Fin k)))
                (v i • EuclideanSpace.basisFun (Fin k) ℝ i) := by
              clear hv_sum
              induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha]
                exact (gauge_add_le K_1.convex (absorbent_nhds_zero (mem_interior_iff_mem_nhds.1
                  hK1_int)) _ _).trans (add_le_add_right ih _)
          _ ≤ ∑ i : Fin k, |v i| * gauge (K_1 : Set (EuclideanSpace ℝ (Fin k)))
                (EuclideanSpace.basisFun (Fin k) ℝ i) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              by_cases hvi : 0 ≤ v i
              · rw [abs_of_nonneg hvi, gauge_smul_of_nonneg hvi, smul_eq_mul]
              · rw [abs_of_neg (not_le.mp hvi)]
                have h_neg := gauge_smul_of_nonneg (neg_nonneg.mpr (not_le.mp hvi).le)
                  (s := (K_1 : Set (EuclideanSpace ℝ (Fin k))))
                  (-EuclideanSpace.basisFun (Fin k) ℝ i)
                have h_gn : gauge (K_1 : Set (EuclideanSpace ℝ (Fin k)))
                    (-EuclideanSpace.basisFun (Fin k) ℝ i) =
                    gauge (K_1 : Set (EuclideanSpace ℝ (Fin k)))
                    (EuclideanSpace.basisFun (Fin k) ℝ i) :=
                  gauge_neg (fun x hx ↦ hK1_symm x hx) _
                rw [neg_smul, smul_neg, neg_neg, h_gn, smul_eq_mul] at h_neg
                exact h_neg.le
      calc
        gauge (K_1 : Set (EuclideanSpace ℝ (Fin k))) v
          ≤ ∑ i : Fin k, |v i| * gauge (K_1 : Set (EuclideanSpace ℝ (Fin k)))
              (EuclideanSpace.basisFun (Fin k) ℝ i) := hle
        _ ≤ ∑ _i : Fin k, (1 / 2 : ℝ) * (k : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul ?_ (hK1_basis i) (gauge_nonneg _)
              (by norm_num)
            have hvi := hv i
            change -(1 / 2 : ℝ) ≤ v i ∧ v i < 1 / 2 at hvi
            exact abs_le.mpr ⟨hvi.1, hvi.2.le⟩
        _ = (1 / 2 : ℝ) * (k : ℝ) ^ 2 := by simp [sq]; ring
        _ ≤ (k : ℝ) ^ 2 := by nlinarith [sq_nonneg (k : ℝ)]
    have hsum_gauge : gauge (K_1 : Set (EuclideanSpace ℝ (Fin k)))
        (intVecToEuclidean k z + v) ≤ 1 + (k : ℝ) ^ 2 :=
      (gauge_add_le K_1.convex
        (absorbent_nhds_zero (mem_interior_iff_mem_nhds.1 hK1_int)) _ _).trans
          (add_le_add hgz hgv)
    rw [vadd_eq_add]
    exact (ConvexBody.gauge_le_iff_mem_smul hK1_int (by positivity)).1 hsum_gauge
  have hF_vol : (F.card : ℝ) ≤
      (1 + (k : ℝ) ^ 2) ^ k * volume.real (K_1 : Set (EuclideanSpace ℝ (Fin k))) := by
    have hmeas : ∀ z ∈ F,
      MeasurableSet (intVecToEuclidean k z +ᵥ halfOpenUnitCube k) :=
      fun _ _ ↦ (measurableSet_halfOpenUnitCube k).const_vadd _
    have hdisj : PairwiseDisjoint (F : Set (Fin k → ℤ))
        (fun z ↦ intVecToEuclidean k z +ᵥ halfOpenUnitCube k) := fun _ _ _ _ hzw ↦
      pairwise_disjoint_vadd_halfOpenUnitCube k hzw
    have hvol : (F.card : ℝ≥0∞) ≤
        ENNReal.ofReal ((1 + (k : ℝ) ^ 2) ^ k) *
          volume (K_1 : Set (EuclideanSpace ℝ (Fin k))) := by
      calc
        (F.card : ℝ≥0∞)
          = ∑ _z ∈ F, (1 : ℝ≥0∞) := by simp
        _ = ∑ z ∈ F, volume (intVecToEuclidean k z +ᵥ halfOpenUnitCube k) := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [measure_vadd, volume_halfOpenUnitCube]
        _ = volume (⋃ z ∈ F, intVecToEuclidean k z +ᵥ halfOpenUnitCube k) := by
            rw [measure_biUnion_finset hdisj hmeas]
        _ ≤ volume ((1 + (k : ℝ) ^ 2) • (K_1 : Set (EuclideanSpace ℝ (Fin k)))) :=
            measure_mono (Set.iUnion₂_subset hcell_sub)
        _ = ENNReal.ofReal ((1 + (k : ℝ) ^ 2) ^ k) *
              volume (K_1 : Set (EuclideanSpace ℝ (Fin k))) := by
            rw [Measure.addHaar_smul_of_nonneg volume (by positivity : (0 : ℝ) ≤ 1 + (k : ℝ) ^ 2),
              finrank_euclideanSpace_fin]
    have hfin_rhs : ENNReal.ofReal ((1 + (k : ℝ) ^ 2) ^ k) *
        volume (K_1 : Set (EuclideanSpace ℝ (Fin k))) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top K_1.isCompact.measure_lt_top.ne
    have hreal := ENNReal.toReal_mono hfin_rhs hvol
    rw [ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ← measureReal_def] at hreal
    exact hreal
  have hmink : (∏ i : Fin k, L.successiveMinima m (i.castLE hk_le)) *
      volume.real (K_1 : Set (EuclideanSpace ℝ (Fin k))) ≤ (2 : ℝ) ^ k := by
    have hprod_eq : ∏ i : Fin k, L.successiveMinima m (i.castLE hk_le) =
        ∏ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin k))),
          ZLattice.successiveMin (stdIntLattice k) K_1 i := by
      refine (Finset.prod_equiv (finCongr finrank_euclideanSpace_fin.symm)
        (fun _ ↦ by simp) fun i _ ↦ ?_)
      exact (hmin_eq i).symm
    rw [hprod_eq]
    have h2 := ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume
      (stdIntLattice k) volume hK1_symm
    simpa [covolume_stdIntLattice k, finrank_euclideanSpace_fin] using h2
  have hprod_pos : 0 < ∏ i : Fin k, L.successiveMinima m (i.castLE hk_le) :=
    Finset.prod_pos fun i _ ↦ L.successiveMinima_pos m _
  have hvol_K1 : volume.real (K_1 : Set (EuclideanSpace ℝ (Fin k))) ≤
      (2 : ℝ) ^ k * ∏ i : Fin k, (L.successiveMinima m (i.castLE hk_le))⁻¹ := by
    calc
      volume.real (K_1 : Set (EuclideanSpace ℝ (Fin k)))
        ≤ (2 : ℝ) ^ k / ∏ i : Fin k, L.successiveMinima m (i.castLE hk_le) :=
          (le_div_iff₀' hprod_pos).mpr hmink
      _ = (2 : ℝ) ^ k * ∏ i : Fin k, (L.successiveMinima m (i.castLE hk_le))⁻¹ := by
          rw [div_eq_mul_inv, Finset.prod_inv_distrib]
  have hcard_bound : (L.arithSectionCount m : ℝ) ≤
      (2 * (1 + (k : ℝ) ^ 2)) ^ k * ∏ i : Fin k, (L.successiveMinima m (i.castLE hk_le))⁻¹ := by
    calc
      (L.arithSectionCount m : ℝ)
        = (F.card : ℝ) := by
          rw [hcount_K1, Set.ncard_eq_toFinset_card S_K1 hS_K1_fin]
      _ ≤ (1 + (k : ℝ) ^ 2) ^ k * volume.real (K_1 : Set (EuclideanSpace ℝ (Fin k))) := hF_vol
      _ ≤ (1 + (k : ℝ) ^ 2) ^ k *
          ((2 : ℝ) ^ k * ∏ i : Fin k, (L.successiveMinima m (i.castLE hk_le))⁻¹) :=
          mul_le_mul_of_nonneg_left hvol_K1 (by positivity)
      _ = (2 * (1 + (k : ℝ) ^ 2)) ^ k *
          ∏ i : Fin k, (L.successiveMinima m (i.castLE hk_le))⁻¹ := by
          rw [← mul_assoc, ← mul_pow, mul_comm (1 + (k : ℝ) ^ 2) 2]
  have hsum_I_eq : ∑ i ∈ I, Real.log ((L.successiveMinima m i)⁻¹) =
      ∑ i : Fin k, Real.log ((L.successiveMinima m (i.castLE hk_le))⁻¹) := by
    refine Finset.sum_bij (fun i hi ↦ ⟨i, (hI_eq_Iio i).mp hi⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)) ?_ (fun _ _ ↦ rfl)
    intro j _
    exact ⟨j.castLE hk_le, (hI_eq_Iio _).mpr j.isLt, Fin.ext rfl⟩
  have hlog_bound : L.h0Hat m ≤ ∑ i : Fin k, Real.log ((L.successiveMinima m (i.castLE hk_le))⁻¹) +
      (k : ℝ) * Real.log (2 * (1 + (k : ℝ) ^ 2)) := by
    rw [L.h0Hat_def m]
    have hlog := Real.log_le_log (by exact_mod_cast L.arithSectionCount_pos m) hcard_bound
    rw [Real.log_mul (by positivity) (Finset.prod_pos fun i _ ↦
        inv_pos.mpr (L.successiveMinima_pos m _)).ne',
      Real.log_pow, Real.log_prod fun i _ ↦
        inv_ne_zero (L.successiveMinima_pos m _).ne'] at hlog
    linarith
  have hk_err : (k : ℝ) * Real.log (2 * (1 + (k : ℝ) ^ 2)) ≤
      3 * (N : ℝ) * Real.log ((N : ℝ) + 2) := by
    have hkN : (k : ℝ) ≤ N := by exact_mod_cast hk_le
    have hpoly : 2 * (1 + (k : ℝ) ^ 2) ≤ ((N : ℝ) + 2) ^ 3 := by
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast lt_of_lt_of_le hk_pos hk_le
      nlinarith [sq_nonneg ((N : ℝ) - 1), hkN]
    have hlog_le : Real.log (2 * (1 + (k : ℝ) ^ 2)) ≤ 3 * Real.log ((N : ℝ) + 2) := by
      calc
        Real.log (2 * (1 + (k : ℝ) ^ 2)) ≤ Real.log (((N : ℝ) + 2) ^ 3) :=
          Real.log_le_log (by positivity) hpoly
        _ = 3 * Real.log ((N : ℝ) + 2) := by rw [Real.log_pow]; norm_num
    calc
      (k : ℝ) * Real.log (2 * (1 + (k : ℝ) ^ 2))
        ≤ (N : ℝ) * (3 * Real.log ((N : ℝ) + 2)) :=
          mul_le_mul hkN hlog_le (Real.log_nonneg (by linarith [sq_nonneg (k : ℝ)]))
            (Nat.cast_nonneg N)
      _ = 3 * (N : ℝ) * Real.log ((N : ℝ) + 2) := by ring
  linarith

/-- **Minkowski lattice-point / successive-minima sandwich**:
`|L.h0Hat m - ∑ i, max (-Real.log (L.successiveMinima m i)) 0| ≤ 3 * N * Real.log (N + 2)`. -/
theorem abs_h0Hat_sub_sum_max_neg_log_le (L : NormFilteredGradedAlgebra K A) (m : ℕ) :
    |L.h0Hat m - ∑ i, max (-Real.log (L.successiveMinima m i)) 0| ≤
      3 * ((Module.finrank ℚ K * Module.finrank K (L.series m) : ℕ) : ℝ) *
        Real.log ((Module.finrank ℚ K * Module.finrank K (L.series m) : ℕ) + 2) :=
  abs_sub_le_iff.mpr ⟨by linarith [L.abs_h0Hat_sub_sum_upper m],
    by linarith [L.abs_h0Hat_sub_sum_lower m]⟩

end

end NormFilteredGradedAlgebra

end AlgebraicGeometry.ArithmeticOkounkovFujita
