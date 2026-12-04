module

public import PaperLib.Probability.Coupling.QuasiCopula.SignedMeasure

/-!
# Checkerboard Signed Measures and Non-Copula Measure-Inducing Witness

This module constructs the canonical Borel signed measure `checkerboardSignedMeasure A` on
`unitInterval × unitInterval` induced by any `m × m` real matrix `A` (`m ≥ 1`), proves its exact
Jordan decomposition, total variation norm, and vertical-strip positive mass formulas, identifies
`checkerboardSignedMeasure (uniformWeightMatrix m)` with `Copula.unitMeasure Copula.indep`, and
shows that the `3 × 3` diamond quasi-copula `QuasiCopula.diamond3` induces a signed measure with
positive Jordan mass `4 / 3` and total variation `5 / 3`.

## Main declarations

* `PaperLib.ProbabilityTheory.gridCellMeasure`,
  `PaperLib.ProbabilityTheory.gridCellMeasure_def`,
  `PaperLib.ProbabilityTheory.gridOpenSquare`: uniform `1 / m` cell probability measures and open
  grid cells on `unitInterval`.
* `PaperLib.ProbabilityTheory.checkerboardSignedMeasure`,
  `PaperLib.ProbabilityTheory.checkerboardSignedMeasure_Iic_prod_Iic`,
  `PaperLib.ProbabilityTheory.QuasiCopula.inducesMeasure_checkerboardOfMatrix`,
  `PaperLib.ProbabilityTheory.posPart_real_checkerboardSignedMeasure`,
  `PaperLib.ProbabilityTheory.negPart_real_checkerboardSignedMeasure`,
  `PaperLib.ProbabilityTheory.posPart_real_checkerboardSignedMeasure_prod_univ`,
  `PaperLib.ProbabilityTheory.tvNorm_checkerboardSignedMeasure`: signed checkerboard measures and
  exact Jordan mass and total variation formulas.
* `PaperLib.ProbabilityTheory.QuasiCopula.inducesMeasure_diamond3`,
  `PaperLib.ProbabilityTheory.QuasiCopula.exists_diamond3_inducesMeasure`,
  `PaperLib.ProbabilityTheory.QuasiCopula.diamond3_posPart_and_tvNorm`,
  `PaperLib.ProbabilityTheory.QuasiCopula.diamond3_negPart`: non-copula
  measure-inducing witness on `QuasiCopula.diamond3`.

## References

* R. B. Nelsen, *An Introduction to Copulas*, Springer, 1999.
  DOI: `10.1007/978-1-4757-3076-0`.
* J. J. Quesada-Molina, C. Sempi, *Discrete quasi-copulas*,
  Insurance: Mathematics and Economics 37(1) (2005), 27–41.
  DOI: `10.1016/j.insmatheco.2005.01.007`.
* I. Aguiló, J. Suñer, J. Torrens, *Matrix representation of discrete quasi-copulas*,
  Fuzzy Sets and Systems 159(13) (2007), 1658–1672.
  DOI: `10.1016/j.fss.2007.10.004`.
* R. B. Nelsen, J. J. Quesada-Molina, J. A. Rodríguez-Lallena, M. Úbeda-Flores,
  *Quasi-copulas and signed measures*, Fuzzy Sets and Systems 161(17) (2010), 2328–2336.
  DOI: `10.1016/j.fss.2010.03.020`.
* J. Fernández Sánchez, J. A. Rodríguez-Lallena, M. Úbeda-Flores,
  *Bivariate quasi-copulas and doubly stochastic signed measures*,
  Fuzzy Sets and Systems 168(1) (2010), 81–88.
  DOI: `10.1016/j.fss.2010.12.015`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open PaperLib.MeasureTheory
open scoped ENNReal NNReal unitInterval

namespace PaperLib.ProbabilityTheory

/-! ### 1. Grid Cell Probability Measures and Open Grid Squares -/

/-- Rescaled uniform probability measure `(m : ℝ≥0∞) • volume.restrict [i/m, (i+1)/m]` on the
`i`-th uniform grid cell of `unitInterval`. -/
def gridCellMeasure (m : ℕ) [NeZero m] (i : Fin m) : Measure unitInterval :=
  (m : ℝ≥0∞) • volume.restrict
    (Set.Icc (copulaGridPoint m i.castSucc) (copulaGridPoint m i.succ))

/-- Definitional unfolding of `gridCellMeasure`. -/
theorem gridCellMeasure_def (m : ℕ) [NeZero m] (i : Fin m) :
    gridCellMeasure m i = (m : ℝ≥0∞) • volume.restrict
      (Set.Icc (copulaGridPoint m i.castSucc) (copulaGridPoint m i.succ)) := (rfl)

/-- Each `gridCellMeasure m i` (`m ≥ 1`) is a Borel probability measure on `unitInterval`. -/
instance instIsProbabilityMeasureGridCellMeasure (m : ℕ) [NeZero m] (i : Fin m) :
    IsProbabilityMeasure (gridCellMeasure m i) where
  measure_univ := by
    rw [gridCellMeasure, smul_apply, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, unitInterval.volume_Icc, coe_copulaGridPoint_succ_sub_castSucc,
      smul_eq_mul, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (NeZero.pos m)),
      ENNReal.ofReal_natCast, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne m))
        (ENNReal.natCast_ne_top m)]

/-- Cumulative distribution `Set.Iic u` under `gridCellMeasure m i` equals `cellCoverage m i u`. -/
@[simp] theorem gridCellMeasure_real_Iic (m : ℕ) [NeZero m] (i : Fin m) (u : unitInterval) :
    (gridCellMeasure m i).real (Set.Iic u) = cellCoverage m i u := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  rw [measureReal_def, gridCellMeasure, smul_apply,
    Measure.restrict_apply measurableSet_Iic, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, coe_cellCoverage, Set.coe_projIcc]
  have hinter : Set.Iic u ∩ Set.Icc (copulaGridPoint m i.castSucc) (copulaGridPoint m i.succ) =
      Set.Icc (copulaGridPoint m i.castSucc) (min u (copulaGridPoint m i.succ)) := by
    ext x; simp [le_min_iff]; tauto
  rw [hinter, unitInterval.volume_Icc]
  rcases le_or_gt u (copulaGridPoint m i.castSucc) with hu | hu
  · have hmin : ((min u (copulaGridPoint m i.succ) : unitInterval) : ℝ) ≤
        (copulaGridPoint m i.castSucc : ℝ) :=
      Subtype.coe_le_coe.mpr ((min_le_left _ _).trans hu)
    have hmu : (m : ℝ) * u - i ≤ 0 := by
      have hu' : (u : ℝ) ≤ (i : ℝ) / m := by
        simpa [coe_copulaGridPoint, Fin.val_castSucc] using Subtype.coe_le_coe.mpr hu
      have hmul := mul_le_mul_of_nonneg_left hu' hm_pos.le
      rw [mul_div_cancel₀ _ hm_pos.ne'] at hmul
      linarith
    rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hmin), ENNReal.toReal_zero, mul_zero,
      min_eq_right (le_trans hmu zero_le_one), max_eq_left hmu]
  · have hsub_nn : 0 ≤ ((min u (copulaGridPoint m i.succ) : unitInterval) : ℝ) -
        (copulaGridPoint m i.castSucc : ℝ) :=
      sub_nonneg.mpr (Subtype.coe_le_coe.mpr
        (le_min hu.le (monotone_copulaGridPoint m (Fin.castSucc_le_succ i))))
    rw [ENNReal.toReal_ofReal hsub_nn]
    rcases le_or_gt u (copulaGridPoint m i.succ) with hu2 | hu2
    · have hmin : ((min u (copulaGridPoint m i.succ) : unitInterval) : ℝ) = u := by
        rw [min_eq_left hu2]
      have hge0 : 0 ≤ (m : ℝ) * u - i := by
        have hu' : (i : ℝ) / m ≤ u := by
          simpa [coe_copulaGridPoint, Fin.val_castSucc] using Subtype.coe_le_coe.mpr hu.le
        have hmul := mul_le_mul_of_nonneg_left hu' hm_pos.le
        rw [mul_div_cancel₀ _ hm_pos.ne'] at hmul
        linarith
      have hle1 : (m : ℝ) * u - i ≤ 1 := by
        have hu2' : (u : ℝ) ≤ ((i : ℝ) + 1) / m := by
          simpa [coe_copulaGridPoint, Fin.val_succ] using Subtype.coe_le_coe.mpr hu2
        have hmul := mul_le_mul_of_nonneg_left hu2' hm_pos.le
        rw [mul_div_cancel₀ _ hm_pos.ne'] at hmul
        linarith
      rw [hmin, coe_copulaGridPoint, Fin.val_castSucc, mul_sub, mul_div_cancel₀ _ hm_pos.ne',
        min_eq_right hle1, max_eq_right hge0]
    · have hmin : ((min u (copulaGridPoint m i.succ) : unitInterval) : ℝ) =
          copulaGridPoint m i.succ := by
        rw [min_eq_right hu2.le]
      have hge1 : 1 ≤ (m : ℝ) * u - i := by
        have hu2' : ((i : ℝ) + 1) / m ≤ u := by
          simpa [coe_copulaGridPoint, Fin.val_succ] using Subtype.coe_le_coe.mpr hu2.le
        have hmul := mul_le_mul_of_nonneg_left hu2' hm_pos.le
        rw [mul_div_cancel₀ _ hm_pos.ne'] at hmul
        linarith
      rw [hmin, coe_copulaGridPoint_succ_sub_castSucc, mul_inv_cancel₀ hm_pos.ne',
        min_eq_left hge1, max_eq_right zero_le_one]

/-- Each `gridCellMeasure m i` assigns probability `1` to the open cell interior
`((i : ℝ) / m, (i + 1 : ℝ) / m)`. -/
theorem gridCellMeasure_Ioo_eq_one (m : ℕ) [NeZero m] (i : Fin m) :
    gridCellMeasure m i
      (Set.Ioo (copulaGridPoint m i.castSucc) (copulaGridPoint m i.succ)) = 1 := by
  rw [gridCellMeasure, smul_apply, Measure.restrict_apply measurableSet_Ioo,
    Set.inter_eq_left.mpr Set.Ioo_subset_Icc_self, unitInterval.volume_Ioo,
    coe_copulaGridPoint_succ_sub_castSucc, smul_eq_mul,
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (NeZero.pos m)), ENNReal.ofReal_natCast,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne m)) (ENNReal.natCast_ne_top m)]

/-- Each `gridCellMeasure m i` assigns `0` to the complement of its open cell interior. -/
theorem gridCellMeasure_compl_Ioo_eq_zero (m : ℕ) [NeZero m] (i : Fin m) :
    gridCellMeasure m i
      (Set.Ioo (copulaGridPoint m i.castSucc) (copulaGridPoint m i.succ))ᶜ = 0 := by
  rw [measure_compl measurableSet_Ioo (measure_ne_top _ _), gridCellMeasure_Ioo_eq_one,
    measure_univ, tsub_self]

/-- Any set containing the open cell `(i/m, (i+1)/m)` has `gridCellMeasure m i`-measure `1`. -/
theorem gridCellMeasure_real_eq_one_of_Ioo_subset {m : ℕ} [NeZero m] {i : Fin m}
    {s : Set unitInterval}
    (hs : Set.Ioo (copulaGridPoint m i.castSucc) (copulaGridPoint m i.succ) ⊆ s) :
    (gridCellMeasure m i).real s = 1 := by
  have h1 : gridCellMeasure m i s = 1 :=
    le_antisymm ((measure_mono (Set.subset_univ s)).trans_eq measure_univ)
      ((gridCellMeasure_Ioo_eq_one m i).symm.trans_le (measure_mono hs))
  rw [measureReal_def, h1, ENNReal.toReal_one]

/-- Any set disjoint from `(i/m, (i+1)/m)` has `gridCellMeasure m i`-measure `0`. -/
theorem gridCellMeasure_real_eq_zero_of_disjoint_Ioo {m : ℕ} [NeZero m] {i : Fin m}
    {s : Set unitInterval}
    (hs : Disjoint (Set.Ioo (copulaGridPoint m i.castSucc) (copulaGridPoint m i.succ)) s) :
    (gridCellMeasure m i).real s = 0 := by
  have h0 : gridCellMeasure m i s = 0 :=
    measure_mono_null hs.subset_compl_left (gridCellMeasure_compl_Ioo_eq_zero m i)
  rw [measureReal_def, h0, ENNReal.toReal_zero]

/-- Open grid square `(i/m, (i+1)/m) × (j/m, (j+1)/m)` inside `unitInterval × unitInterval`. -/
def gridOpenSquare (m : ℕ) [NeZero m] (i j : Fin m) : Set (unitInterval × unitInterval) :=
  Set.Ioo (copulaGridPoint m i.castSucc) (copulaGridPoint m i.succ) ×ˢ
    Set.Ioo (copulaGridPoint m j.castSucc) (copulaGridPoint m j.succ)

/-- Definitional unfolding of `gridOpenSquare`. -/
theorem gridOpenSquare_def (m : ℕ) [NeZero m] (i j : Fin m) :
    gridOpenSquare m i j =
      Set.Ioo (copulaGridPoint m i.castSucc) (copulaGridPoint m i.succ) ×ˢ
        Set.Ioo (copulaGridPoint m j.castSucc) (copulaGridPoint m j.succ) := (rfl)

/-- Every `gridOpenSquare m i j` is measurable. -/
@[measurability]
theorem measurableSet_gridOpenSquare (m : ℕ) [NeZero m] (i j : Fin m) :
    MeasurableSet (gridOpenSquare m i j) :=
  measurableSet_Ioo.prod measurableSet_Ioo

private lemma disjoint_gridOpenSquare {m : ℕ} [NeZero m] {i₁ j₁ i₂ j₂ : Fin m}
    (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    Disjoint (gridOpenSquare m i₁ j₁) (gridOpenSquare m i₂ j₂) := by
  refine Set.disjoint_left.mpr fun ⟨x, y⟩ hx1 hx2 ↦ ?_
  have hdisj (a b : Fin m) (hab : a ≠ b) (z : unitInterval)
      (hz1 : z ∈ Set.Ioo (copulaGridPoint m a.castSucc) (copulaGridPoint m a.succ))
      (hz2 : z ∈ Set.Ioo (copulaGridPoint m b.castSucc) (copulaGridPoint m b.succ)) : False := by
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · have hs : a.succ ≤ b.castSucc := Nat.succ_le_of_lt hlt
      exact absurd (hz1.2.trans_le (monotone_copulaGridPoint m hs)) (not_lt_of_gt hz2.1)
    · have hs : b.succ ≤ a.castSucc := Nat.succ_le_of_lt hlt
      exact absurd (hz2.2.trans_le (monotone_copulaGridPoint m hs)) (not_lt_of_gt hz1.1)
  by_cases hi : i₁ = i₂
  · exact hdisj j₁ j₂ (fun hj ↦ hne (Prod.ext hi hj)) y hx1.2 hx2.2
  · exact hdisj i₁ i₂ hi x hx1.1 hx2.1

/-! ### 2. Checkerboard Signed Measures and Exact Jordan Decomposition -/

private lemma signedMeasure_finset_sum_apply {X ι : Type*} [MeasurableSpace X] (s : Finset ι)
    (v : ι → SignedMeasure X) (A : Set X) : (∑ i ∈ s, v i) A = ∑ i ∈ s, v i A := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, FunLike.coe_add, Pi.add_apply, ih]

private lemma measure_finset_sum_apply {X ι : Type*} [MeasurableSpace X] (s : Finset ι)
    (μ : ι → Measure X) (A : Set X) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, add_apply, ih]

private lemma isFiniteMeasure_finset_sum {X ι : Type*} [MeasurableSpace X] (s : Finset ι)
    (μ : ι → Measure X) (hμ : ∀ i ∈ s, IsFiniteMeasure (μ i)) :
    IsFiniteMeasure (∑ i ∈ s, μ i) := by
  refine ⟨?_⟩
  rw [measure_finset_sum_apply]
  exact ENNReal.sum_lt_top.mpr fun i hi ↦ have := hμ i hi; measure_lt_top (μ i) Set.univ

/-- Canonical Borel signed measure induced by an `m × m` real checkerboard matrix `A`. -/
def checkerboardSignedMeasure {m : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin m) ℝ) :
    SignedMeasure (unitInterval × unitInterval) :=
  ∑ i : Fin m, ∑ j : Fin m,
    A i j • ((gridCellMeasure m i).prod (gridCellMeasure m j)).toSignedMeasure

/-- Definitional unfolding of `checkerboardSignedMeasure`. -/
theorem checkerboardSignedMeasure_def {m : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin m) ℝ) :
    checkerboardSignedMeasure A = ∑ i : Fin m, ∑ j : Fin m,
      A i j • ((gridCellMeasure m i).prod (gridCellMeasure m j)).toSignedMeasure := (rfl)

/-- Measurable-set evaluation of `checkerboardSignedMeasure`. -/
theorem checkerboardSignedMeasure_apply {m : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin m) ℝ)
    {s : Set (unitInterval × unitInterval)} (hs : MeasurableSet s) :
    checkerboardSignedMeasure A s =
      ∑ i : Fin m, ∑ j : Fin m,
        A i j * ((gridCellMeasure m i).prod (gridCellMeasure m j)).real s := by
  rw [checkerboardSignedMeasure_def, signedMeasure_finset_sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [signedMeasure_finset_sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.toSignedMeasure_apply_measurable hs]

/-- Linearity of `checkerboardSignedMeasure` under matrix subtraction. -/
theorem checkerboardSignedMeasure_sub {m : ℕ} [NeZero m] (A B : Matrix (Fin m) (Fin m) ℝ) :
    checkerboardSignedMeasure (A - B) =
      checkerboardSignedMeasure A - checkerboardSignedMeasure B := by
  ext s hs
  rw [sub_apply, checkerboardSignedMeasure_apply _ hs,
    checkerboardSignedMeasure_apply _ hs, checkerboardSignedMeasure_apply _ hs,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.sub_apply]; ring

/-- Cumulative evaluation `checkerboardSignedMeasure A ([0, u] × [0, v]) = checkerboardFun A u v`
for any real `m × m` matrix `A`. -/
theorem checkerboardSignedMeasure_Iic_prod_Iic {m : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin m) ℝ) (u v : unitInterval) :
    checkerboardSignedMeasure A (Set.Iic u ×ˢ Set.Iic v) = checkerboardFun A u v := by
  rw [checkerboardSignedMeasure_apply A (measurableSet_Iic.prod measurableSet_Iic),
    checkerboardFun_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
    ← measureReal_def, gridCellMeasure_real_Iic, gridCellMeasure_real_Iic, mul_assoc]

/-- Every checkerboard quasi-copula induces `checkerboardSignedMeasure A`. -/
theorem QuasiCopula.inducesMeasure_checkerboardOfMatrix {m : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : IsQuasiCheckerboardMatrix A) :
    (QuasiCopula.checkerboardOfMatrix A hA).InducesMeasure (checkerboardSignedMeasure A) := by
  rw [QuasiCopula.inducesMeasure_iff]
  intro u v
  rw [checkerboardSignedMeasure_Iic_prod_Iic, QuasiCopula.checkerboardOfMatrix_apply]

/-- `checkerboardSignedMeasure (uniformWeightMatrix m)` equals the unit-square independence
copula measure. -/
@[simp] theorem checkerboardSignedMeasure_uniformWeightMatrix (m : ℕ) [NeZero m] :
    checkerboardSignedMeasure (uniformWeightMatrix m) =
      (Copula.unitMeasure Copula.indep).toSignedMeasure := by
  have hQ : QuasiCopula.checkerboardOfMatrix (uniformWeightMatrix m)
      (IsCheckerboardWeightMatrix.isQuasiCheckerboardMatrix
        (isCheckerboardWeightMatrix_uniformWeightMatrix m)) =
      Copula.toQuasiCopula Copula.indep := by
    ext u v
    rw [QuasiCopula.checkerboardOfMatrix_apply, Copula.toQuasiCopula_apply,
      ← Copula.checkerboardOfMatrix_apply (uniformWeightMatrix m)
        (isCheckerboardWeightMatrix_uniformWeightMatrix m),
      Copula.checkerboardOfMatrix_uniformWeightMatrix]
  have h1 := QuasiCopula.inducesMeasure_checkerboardOfMatrix (uniformWeightMatrix m)
    (IsCheckerboardWeightMatrix.isQuasiCheckerboardMatrix
      (isCheckerboardWeightMatrix_uniformWeightMatrix m))
  rw [hQ] at h1
  exact QuasiCopula.InducesMeasure.eq h1 (Copula.toQuasiCopula_inducesMeasure Copula.indep)

private lemma jordanDecomposition_checkerboardSignedMeasure {m : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin m) ℝ) :
    (checkerboardSignedMeasure A).toJordanDecomposition =
      @JordanDecomposition.mk (unitInterval × unitInterval) _
        (∑ i : Fin m, ∑ j : Fin m,
          ENNReal.ofReal (max (A i j) 0) • ((gridCellMeasure m i).prod (gridCellMeasure m j)))
        (∑ i : Fin m, ∑ j : Fin m,
          ENNReal.ofReal (max (-A i j) 0) • ((gridCellMeasure m i).prod (gridCellMeasure m j)))
        (isFiniteMeasure_finset_sum Finset.univ _ fun i _ ↦
          isFiniteMeasure_finset_sum Finset.univ _ fun j _ ↦
            ⟨by simp [smul_apply, smul_eq_mul]⟩)
        (isFiniteMeasure_finset_sum Finset.univ _ fun i _ ↦
          isFiniteMeasure_finset_sum Finset.univ _ fun j _ ↦
            ⟨by simp [smul_apply, smul_eq_mul]⟩)
        (by
          classical
          let S : Set (unitInterval × unitInterval) :=
            ⋃ i : Fin m, ⋃ j : Fin m, if 0 < A i j then gridOpenSquare m i j else ∅
          have hS_meas : MeasurableSet S := by
            refine MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦ ?_
            split_ifs
            · exact measurableSet_gridOpenSquare m i j
            · exact MeasurableSet.empty
          have hcell_compl (i j : Fin m) :
              ((gridCellMeasure m i).prod (gridCellMeasure m j)) (gridOpenSquare m i j)ᶜ = 0 := by
            have hsub : (gridOpenSquare m i j)ᶜ =
                ((Set.Ioo (copulaGridPoint m i.castSucc) (copulaGridPoint m i.succ))ᶜ ×ˢ
                  Set.univ) ∪
                  (Set.univ ×ˢ
                    (Set.Ioo (copulaGridPoint m j.castSucc) (copulaGridPoint m j.succ))ᶜ) := by
              ext ⟨x, y⟩
              simp only [gridOpenSquare_def, Set.mem_compl_iff, Set.mem_prod, not_and_or,
                Set.mem_union, Set.mem_univ, and_true, true_and]
            rw [hsub]
            refine measure_mono_null Set.Subset.rfl (measure_union_null ?_ ?_)
            · rw [Measure.prod_prod, gridCellMeasure_compl_Ioo_eq_zero, zero_mul]
            · rw [Measure.prod_prod, gridCellMeasure_compl_Ioo_eq_zero, mul_zero]
          refine ⟨Sᶜ, hS_meas.compl, ?_, ?_⟩
          · simp only [measure_finset_sum_apply, smul_apply, smul_eq_mul]
            refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
            by_cases hij : 0 < A i j
            · have hsub : Sᶜ ⊆ (gridOpenSquare m i j)ᶜ := by
                intro p hp hpij; apply hp
                refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
                simp [hij, hpij]
              rw [measure_mono_null hsub (hcell_compl i j), mul_zero]
            · have hle : max (A i j) 0 = 0 := max_eq_right (not_lt.mp hij)
              rw [hle, ENNReal.ofReal_zero, zero_mul]
          · rw [compl_compl]
            simp only [measure_finset_sum_apply, smul_apply, smul_eq_mul]
            refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
            by_cases hij : A i j < 0
            · have hsub : S ⊆ (gridOpenSquare m i j)ᶜ := by
                intro p hp hpij
                rcases Set.mem_iUnion.mp hp with ⟨i', hp'⟩
                rcases Set.mem_iUnion.mp hp' with ⟨j', hp''⟩
                by_cases hpos : 0 < A i' j'
                · simp only [hpos, ite_true] at hp''
                  have hne : (i, j) ≠ (i', j') := fun h ↦ by
                    have h1 : i = i' := congrArg Prod.fst h
                    have h2 : j = j' := congrArg Prod.snd h
                    subst h1; subst h2; linarith
                  exact (Set.disjoint_left.mp (disjoint_gridOpenSquare hne) hpij) hp''
                · simp [hpos] at hp''
              rw [measure_mono_null hsub (hcell_compl i j), mul_zero]
            · have hle : max (-A i j) 0 = 0 := max_eq_right (by linarith [not_lt.mp hij])
              rw [hle, ENNReal.ofReal_zero, zero_mul]) := by
  let Ppos : Measure (unitInterval × unitInterval) :=
    ∑ i : Fin m, ∑ j : Fin m,
      ENNReal.ofReal (max (A i j) 0) • ((gridCellMeasure m i).prod (gridCellMeasure m j))
  let Pneg : Measure (unitInterval × unitInterval) :=
    ∑ i : Fin m, ∑ j : Fin m,
      ENNReal.ofReal (max (-A i j) 0) • ((gridCellMeasure m i).prod (gridCellMeasure m j))
  have : IsFiniteMeasure Ppos :=
    isFiniteMeasure_finset_sum Finset.univ _ fun i _ ↦
      isFiniteMeasure_finset_sum Finset.univ _ fun j _ ↦
        ⟨by simp [smul_apply, smul_eq_mul]⟩
  have : IsFiniteMeasure Pneg :=
    isFiniteMeasure_finset_sum Finset.univ _ fun i _ ↦
      isFiniteMeasure_finset_sum Finset.univ _ fun j _ ↦
        ⟨by simp [smul_apply, smul_eq_mul]⟩
  refine SignedMeasure.toJordanDecomposition_eq ?_
  ext s hs
  rw [JordanDecomposition.toSignedMeasure, sub_apply,
    Measure.toSignedMeasure_apply_measurable hs, Measure.toSignedMeasure_apply_measurable hs,
    checkerboardSignedMeasure_apply A hs, measureReal_def, measureReal_def]
  symm
  change (Ppos s).toReal - (Pneg s).toReal = _
  simp only [Ppos, Pneg, measure_finset_sum_apply, smul_apply, smul_eq_mul]
  have hf_fin1 (i j : Fin m) :
      ENNReal.ofReal (max (A i j) 0) * ((gridCellMeasure m i).prod (gridCellMeasure m j)) s ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hf_fin2 (i j : Fin m) :
      ENNReal.ofReal (max (-A i j) 0) * ((gridCellMeasure m i).prod (gridCellMeasure m j)) s ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [ENNReal.toReal_sum (fun i _ ↦ ENNReal.sum_ne_top.mpr fun j _ ↦ hf_fin1 i j),
    ENNReal.toReal_sum (fun i _ ↦ ENNReal.sum_ne_top.mpr fun j _ ↦ hf_fin2 i j),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.toReal_sum (fun j _ ↦ hf_fin1 i j), ENNReal.toReal_sum (fun j _ ↦ hf_fin2 i j),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_max_right _ _),
    ENNReal.toReal_ofReal (le_max_right _ _), ← measureReal_def]
  have hsplit : max (A i j) 0 - max (-A i j) 0 = A i j := by
    rcases le_total 0 (A i j) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
  linear_combination ((gridCellMeasure m i).prod (gridCellMeasure m j)).real s * hsplit

/-- Real Jordan positive part of `checkerboardSignedMeasure A` on any set `s`. -/
theorem posPart_real_checkerboardSignedMeasure {m : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin m) ℝ) (s : Set (unitInterval × unitInterval)) :
    (checkerboardSignedMeasure A).toJordanDecomposition.posPart.real s =
      ∑ i : Fin m, ∑ j : Fin m,
        max (A i j) 0 * ((gridCellMeasure m i).prod (gridCellMeasure m j)).real s := by
  rw [measureReal_def, jordanDecomposition_checkerboardSignedMeasure]
  simp only [measure_finset_sum_apply, smul_apply, smul_eq_mul]
  have hfin (i j : Fin m) :
      ENNReal.ofReal (max (A i j) 0) * ((gridCellMeasure m i).prod (gridCellMeasure m j)) s ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [ENNReal.toReal_sum (fun i _ ↦ ENNReal.sum_ne_top.mpr fun j _ ↦ hfin i j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.toReal_sum (fun j _ ↦ hfin i j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_max_right _ _), ← measureReal_def]

/-- Real Jordan negative part of `checkerboardSignedMeasure A` on any set `s`. -/
theorem negPart_real_checkerboardSignedMeasure {m : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin m) ℝ) (s : Set (unitInterval × unitInterval)) :
    (checkerboardSignedMeasure A).toJordanDecomposition.negPart.real s =
      ∑ i : Fin m, ∑ j : Fin m,
        max (-A i j) 0 * ((gridCellMeasure m i).prod (gridCellMeasure m j)).real s := by
  rw [measureReal_def, jordanDecomposition_checkerboardSignedMeasure]
  simp only [measure_finset_sum_apply, smul_apply, smul_eq_mul]
  have hfin (i j : Fin m) :
      ENNReal.ofReal (max (-A i j) 0) *
        ((gridCellMeasure m i).prod (gridCellMeasure m j)) s ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [ENNReal.toReal_sum (fun i _ ↦ ENNReal.sum_ne_top.mpr fun j _ ↦ hfin i j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.toReal_sum (fun j _ ↦ hfin i j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_max_right _ _), ← measureReal_def]

/-- Exact positive Jordan mass of `checkerboardSignedMeasure A` on a vertical strip
`s ×ˢ Set.univ`. -/
theorem posPart_real_checkerboardSignedMeasure_prod_univ {m : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin m) ℝ) (s : Set unitInterval) :
    (checkerboardSignedMeasure A).toJordanDecomposition.posPart.real (s ×ˢ Set.univ) =
      ∑ i : Fin m, (gridCellMeasure m i).real s * ∑ j : Fin m, max (A i j) 0 := by
  rw [posPart_real_checkerboardSignedMeasure]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def, mul_comm]

/-- Exact total variation norm of `checkerboardSignedMeasure A` equals `∑ i, ∑ j, |A i j|`. -/
theorem tvNorm_checkerboardSignedMeasure {m : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin m) ℝ) :
    SignedMeasure.tvNorm (checkerboardSignedMeasure A) = ∑ i : Fin m, ∑ j : Fin m, |A i j| := by
  rw [SignedMeasure.tvNorm_eq_posPart_add_negPart, posPart_real_checkerboardSignedMeasure,
    negPart_real_checkerboardSignedMeasure, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one, mul_one]
  exact max_zero_add_max_neg_zero_eq_abs_self (A i j)

/-! ### 3. Non-Copula Measure-Inducing Witness (`QuasiCopula.diamond3`) -/

/-- `QuasiCopula.diamond3` induces `checkerboardSignedMeasure diamond3Matrix`. -/
theorem QuasiCopula.inducesMeasure_diamond3 :
    QuasiCopula.diamond3.InducesMeasure
      (checkerboardSignedMeasure QuasiCopula.diamond3Matrix) := by
  rw [QuasiCopula.diamond3_def]
  exact QuasiCopula.inducesMeasure_checkerboardOfMatrix QuasiCopula.diamond3Matrix
    QuasiCopula.isQuasiCheckerboardMatrix_diamond3Matrix

/-- Non-copula measure-inducing witness: `QuasiCopula.diamond3` induces a Borel signed measure. -/
theorem QuasiCopula.exists_diamond3_inducesMeasure :
    ∃ μ : SignedMeasure (unitInterval × unitInterval), QuasiCopula.diamond3.InducesMeasure μ :=
  ⟨checkerboardSignedMeasure QuasiCopula.diamond3Matrix, QuasiCopula.inducesMeasure_diamond3⟩

/-- Positive Jordan mass `4/3` and total variation `5/3` of the measure induced by `diamond3`. -/
theorem QuasiCopula.diamond3_posPart_and_tvNorm :
    (checkerboardSignedMeasure QuasiCopula.diamond3Matrix).toJordanDecomposition.posPart.real
        Set.univ = 4 / 3 ∧
      SignedMeasure.tvNorm (checkerboardSignedMeasure QuasiCopula.diamond3Matrix) = 5 / 3 := by
  refine ⟨?_, ?_⟩
  · rw [posPart_real_checkerboardSignedMeasure]
    have h1 (i j : Fin 3) :
        ((gridCellMeasure 3 i).prod (gridCellMeasure 3 j)).real Set.univ = 1 := by
      rw [measureReal_def, measure_univ, ENNReal.toReal_one]
    simp_rw [h1, mul_one, Fin.sum_univ_three, QuasiCopula.diamond3Matrix_apply]
    norm_num
  · rw [tvNorm_checkerboardSignedMeasure]
    simp only [Fin.sum_univ_three, QuasiCopula.diamond3Matrix_apply]
    norm_num

/-- Negative Jordan mass `1/3` of the signed measure induced by `diamond3`. -/
theorem QuasiCopula.diamond3_negPart :
    (checkerboardSignedMeasure QuasiCopula.diamond3Matrix).toJordanDecomposition.negPart.real
        Set.univ = 1 / 3 := by
  rw [negPart_real_checkerboardSignedMeasure]
  have h1 (i j : Fin 3) :
      ((gridCellMeasure 3 i).prod (gridCellMeasure 3 j)).real Set.univ = 1 := by
    rw [measureReal_def, measure_univ, ENNReal.toReal_one]
  simp_rw [h1, mul_one, Fin.sum_univ_three, QuasiCopula.diamond3Matrix_apply]
  norm_num

end PaperLib.ProbabilityTheory
