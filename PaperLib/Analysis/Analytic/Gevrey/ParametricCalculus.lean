/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Analytic.Gevrey.MultiIndex
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Parameter Cube, Product Measure, and Finite-Section Calculus

This module builds the foundational measure-theoretic and differential-calculus infrastructure
on the countable unit parameter cube `[-1/2, 1/2]^ℕ`.

## Main definitions

- `PaperLib.Gevrey.paramCube`, `PaperLib.Gevrey.finParamCube`, `PaperLib.Gevrey.paramSection`,
  `PaperLib.Gevrey.truncateParam`: the countable parameter cube `[-1/2, 1/2]^ℕ`, its
  `m`-dimensional finite cube, finite-coordinate sections, and dimension-`s` coordinate
  truncation.
- `PaperLib.Gevrey.paramCoordMeasure`, `PaperLib.Gevrey.paramMeasure`: the uniform probability
  measure on `[-1/2, 1/2]` and its countable product probability measure on `[-1/2, 1/2]^ℕ`.
- `PaperLib.Gevrey.paramCoordDeriv`, `PaperLib.Gevrey.paramCoordIterDeriv`,
  `PaperLib.Gevrey.paramPartialDeriv`: coordinate and mixed partial derivatives on `paramCube`.
- `PaperLib.Gevrey.HasSmoothParamSections`: smooth finite-coordinate sections on `finParamCube m`.

## Main results

- `PaperLib.Gevrey.paramMeasure_paramCube`, `PaperLib.Gevrey.integral_id_paramCoordMeasure`,
  `PaperLib.Gevrey.integral_coord_paramMeasure`,
  `PaperLib.Gevrey.integral_weightPow_mul_truncate_eq_zero`: full measure on `paramCube`,
  centeredness of the coordinate and product measures, and product-measure cancellation for
  multi-indices with a unit exponent in `[s, M)`.
- `PaperLib.Gevrey.HasSmoothParamSections.coordDeriv`,
  `PaperLib.Gevrey.HasSmoothParamSections.coordIterDeriv`,
  `PaperLib.Gevrey.HasSmoothParamSections.partialDeriv`: closure of smooth finite-coordinate
  sections under coordinate and mixed partial differentiation.
- `PaperLib.Gevrey.paramCoordDeriv_comm`, `PaperLib.Gevrey.paramPartialDeriv_add_single_one`,
  `PaperLib.Gevrey.paramPartialDeriv_comp_continuousLinearMap`: Schwarz commutativity, multi-index
  stepping, and commutation with continuous linear maps.

## References

- L. Boutet de Monvel and P. Krée, *Pseudo-differential operators and Gevrey classes*,
  Ann. Inst. Fourier **17** (1967), no. 1, 295–323.
- R. W. Braun, R. Meise, and B. A. Taylor, *Ultradifferentiable functions and Fourier analysis*,
  Results Math. **17** (1990), no. 3–4, 206–237.
- A. B. Ferrari and E. S. Titi, *Gevrey regularity for nonlinear analytic parabolic equations*,
  Comm. Partial Differential Equations **23** (1998), no. 1–2, 424–448.
- L. Rodino, *Linear Partial Differential Operators in Gevrey Spaces*, World Scientific, 1993.
- L. Hörmander, *The Analysis of Linear Partial Differential Operators I*,
  Classics in Mathematics, Springer, 2003.
-/

public section

open MeasureTheory Filter Topology Set
open scoped BigOperators Nat ENNReal Interval ContDiff

namespace PaperLib.Gevrey

/-! ### Parameter cube, finite sections, truncation, and product measure -/

/-- The countable unit parameter cube `U = [-1/2, 1/2]^ℕ`. -/
@[expose]
noncomputable def paramCube : Set (ℕ → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Icc (-1 / 2 : ℝ) (1 / 2)

lemma paramCube_def :
    paramCube = Set.pi Set.univ fun _ ↦ Set.Icc (-1 / 2 : ℝ) (1 / 2) := rfl

@[simp, grind =]
lemma mem_paramCube {y : ℕ → ℝ} :
    y ∈ paramCube ↔ ∀ j : ℕ, y j ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
  simp only [paramCube, Set.mem_pi, Set.mem_univ, true_implies]

lemma zero_mem_paramCube : (0 : ℕ → ℝ) ∈ paramCube :=
  mem_paramCube.mpr fun _ ↦ by norm_num

lemma abs_le_half_of_mem_paramCube {y : ℕ → ℝ} (hy : y ∈ paramCube) (j : ℕ) : |y j| ≤ 1 / 2 := by
  rw [abs_le]; have hj := mem_paramCube.mp hy j; exact ⟨by linarith [hj.1], hj.2⟩

lemma update_mem_paramCube {y : ℕ → ℝ} (hy : y ∈ paramCube) (j : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) : Function.update y j t ∈ paramCube :=
  mem_paramCube.mpr fun i ↦ by
    by_cases hi : i = j
    · subst hi; simpa using ht
    · simpa [Function.update_of_ne hi] using mem_paramCube.mp hy i

lemma isCompact_paramCube : IsCompact paramCube := isCompact_univ_pi fun _ ↦ isCompact_Icc

lemma measurableSet_paramCube : MeasurableSet paramCube :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- The `m`-dimensional finite parameter cube `[-1/2, 1/2]^m`. -/
@[expose]
noncomputable def finParamCube (m : ℕ) : Set (Fin m → ℝ) :=
  Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (-1 / 2 : ℝ) (1 / 2)

lemma finParamCube_def (m : ℕ) :
    finParamCube m = Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (-1 / 2 : ℝ) (1 / 2) := rfl

@[simp, grind =]
lemma mem_finParamCube {m : ℕ} {z : Fin m → ℝ} :
    z ∈ finParamCube m ↔ ∀ i : Fin m, z i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
  simp only [finParamCube, Set.mem_pi, Set.mem_univ, true_implies]

lemma uniqueDiffOn_finParamCube (m : ℕ) : UniqueDiffOn ℝ (finParamCube m) :=
  UniqueDiffOn.univ_pi fun _ ↦ uniqueDiffOn_Icc (by norm_num)

lemma finParamCube_subset_closure_interior (m : ℕ) :
    finParamCube m ⊆ closure (interior (finParamCube m)) := by
  rw [finParamCube_def, interior_pi_set Set.finite_univ, closure_pi_set]
  intro z hz i _
  rw [interior_Icc, closure_Ioo (by norm_num : (-1 / 2 : ℝ) ≠ 1 / 2)]
  exact hz i (Set.mem_univ i)

/-- Finite-coordinate section embedding `z : Fin m → ℝ` into the first `m` coordinates of `y`. -/
@[expose]
def paramSection (m : ℕ) (y : ℕ → ℝ) (z : Fin m → ℝ) : ℕ → ℝ :=
  fun j ↦ if h : j < m then z ⟨j, h⟩ else y j

lemma paramSection_def (m : ℕ) (y : ℕ → ℝ) (z : Fin m → ℝ) :
    paramSection m y z = fun j ↦ if h : j < m then z ⟨j, h⟩ else y j := rfl

@[simp, grind =]
lemma paramSection_apply_of_lt {m : ℕ} {y : ℕ → ℝ} {z : Fin m → ℝ} {j : ℕ} (hj : j < m) :
    paramSection m y z j = z ⟨j, hj⟩ := by simp [paramSection, hj]

@[simp, grind =]
lemma paramSection_apply_of_ge {m : ℕ} {y : ℕ → ℝ} {z : Fin m → ℝ} {j : ℕ} (hj : m ≤ j) :
    paramSection m y z j = y j := by simp [paramSection, Nat.not_lt.mpr hj]

lemma paramSection_mem_paramCube {m : ℕ} {y : ℕ → ℝ} {z : Fin m → ℝ}
    (hy : y ∈ paramCube) (hz : z ∈ finParamCube m) : paramSection m y z ∈ paramCube :=
  mem_paramCube.mpr fun j ↦ by
    by_cases hj : j < m
    · rw [paramSection_apply_of_lt hj]; exact mem_finParamCube.mp hz ⟨j, hj⟩
    · rw [paramSection_apply_of_ge (Nat.not_lt.mp hj)]; exact mem_paramCube.mp hy j

lemma paramSection_self (m : ℕ) (y : ℕ → ℝ) : paramSection m y (fun i : Fin m ↦ y i.1) = y := by
  ext j; by_cases hj : j < m <;> simp [paramSection, hj]

lemma paramSection_update {m : ℕ} (y : ℕ → ℝ) (z : Fin m → ℝ) {j : ℕ} (hj : j < m) (t : ℝ) :
    paramSection m y (Function.update z ⟨j, hj⟩ t) = Function.update (paramSection m y z) j t := by
  ext i
  by_cases hij : i = j
  · subst hij; simp [paramSection_apply_of_lt hj]
  · rw [Function.update_of_ne hij]
    by_cases hi : i < m
    · have hne : (⟨i, hi⟩ : Fin m) ≠ ⟨j, hj⟩ := fun h ↦ hij (congrArg Fin.val h)
      simp [paramSection_apply_of_lt hi, Function.update_of_ne hne]
    · simp [paramSection_apply_of_ge (Nat.not_lt.mp hi)]

/-- Dimension-`s` coordinate truncation: retains coordinates `j < s` and zeros `j ≥ s`. -/
@[expose]
def truncateParam (s : ℕ) (y : ℕ → ℝ) : ℕ → ℝ :=
  fun j ↦ if j < s then y j else 0

lemma truncateParam_def (s : ℕ) (y : ℕ → ℝ) :
    truncateParam s y = fun j ↦ if j < s then y j else 0 := rfl

@[simp, grind =]
lemma truncateParam_apply_of_lt {s j : ℕ} (y : ℕ → ℝ) (hj : j < s) :
    truncateParam s y j = y j := by simp [truncateParam, hj]

@[simp, grind =]
lemma truncateParam_apply_of_ge {s j : ℕ} (y : ℕ → ℝ) (hj : s ≤ j) :
    truncateParam s y j = 0 := by simp [truncateParam, Nat.not_lt.mpr hj]

@[simp, grind =]
lemma truncateParam_zero (y : ℕ → ℝ) : truncateParam 0 y = 0 := by ext j; simp [truncateParam]

lemma truncateParam_mem_paramCube (s : ℕ) {y : ℕ → ℝ} (hy : y ∈ paramCube) :
    truncateParam s y ∈ paramCube :=
  mem_paramCube.mpr fun j ↦ by
    by_cases hj : j < s
    · rw [truncateParam_apply_of_lt y hj]; exact mem_paramCube.mp hy j
    · rw [truncateParam_apply_of_ge y (Nat.not_lt.mp hj)]; norm_num

lemma continuous_truncateParam (s : ℕ) : Continuous (truncateParam s) :=
  continuous_pi fun j ↦ by
    by_cases hj : j < s
    · simpa [truncateParam, hj] using continuous_apply j
    · simpa [truncateParam, hj] using continuous_const

lemma tendsto_truncateParam_self (y : ℕ → ℝ) :
    Tendsto (fun s : ℕ ↦ truncateParam s y) atTop (𝓝 y) :=
  tendsto_pi_nhds.mpr fun j ↦ tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_gt_atTop j] with s hs using (truncateParam_apply_of_lt y hs).symm

/-- Uniform probability measure on a single parameter coordinate `[-1/2, 1/2]`. -/
@[expose]
noncomputable def paramCoordMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))

lemma paramCoordMeasure_def :
    paramCoordMeasure = volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := rfl

instance instIsProbabilityMeasureParamCoordMeasure : IsProbabilityMeasure paramCoordMeasure :=
  ⟨by rw [paramCoordMeasure_def, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

lemma paramCoordMeasure_Icc : paramCoordMeasure (Set.Icc (-1 / 2 : ℝ) (1 / 2)) = 1 := by
  rw [paramCoordMeasure_def, Measure.restrict_apply measurableSet_Icc, Set.inter_self,
    Real.volume_Icc]; norm_num

/-- The single-coordinate uniform measure on `[-1/2, 1/2]` is centered. -/
theorem integral_id_paramCoordMeasure : ∫ t : ℝ, t ∂paramCoordMeasure = 0 := by
  rw [paramCoordMeasure_def, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
  have hderiv : ∀ x ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2), HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x :=
    fun x _ ↦ by convert (hasDerivAt_pow 2 x).div_const (2 : ℝ) using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (continuous_id.intervalIntegrable _ _)]
  norm_num

/-- Centered uniform product probability measure `π = ⨂_{j ≥ 0} dy_j` on `[-1/2, 1/2]^ℕ`. -/
@[expose]
noncomputable def paramMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ ↦ paramCoordMeasure

lemma paramMeasure_def : paramMeasure = Measure.infinitePi fun _ ↦ paramCoordMeasure := rfl

instance instIsProbabilityMeasureParamMeasure : IsProbabilityMeasure paramMeasure := by
  rw [paramMeasure_def]; infer_instance

/-- The countable parameter cube has full `paramMeasure`-measure `1`. -/
theorem paramMeasure_paramCube : paramMeasure paramCube = 1 := by
  rw [paramMeasure_def, paramCube_def, Measure.infinitePi_pi_univ _ fun _ ↦ measurableSet_Icc]
  simp_rw [paramCoordMeasure_Icc]; exact tprod_one

/-- `paramMeasure`-almost every parameter sequence lies in `paramCube`. -/
theorem ae_mem_paramCube : ∀ᵐ y ∂paramMeasure, y ∈ paramCube := by
  rw [ae_iff]; change paramMeasure paramCubeᶜ = 0
  rw [prob_compl_eq_zero_iff measurableSet_paramCube]; exact paramMeasure_paramCube

/-- `paramMeasure`-almost every parameter sequence satisfies `|y j| ≤ 1/2` for all `j`. -/
theorem ae_abs_le_half : ∀ᵐ y ∂paramMeasure, ∀ j : ℕ, |y j| ≤ 1 / 2 := by
  filter_upwards [ae_mem_paramCube] with y hy j using abs_le_half_of_mem_paramCube hy j

/-- Each coordinate has zero expectation under `paramMeasure`. -/
theorem integral_coord_paramMeasure (j : ℕ) : ∫ y, y j ∂paramMeasure = 0 := by
  have hmap := integral_map (μ := paramMeasure) (measurable_pi_apply j).aemeasurable
    aestronglyMeasurable_id
  rw [paramMeasure_def, Measure.infinitePi_map_eval] at hmap
  simpa [paramMeasure_def] using hmap.symm.trans integral_id_paramCoordMeasure

/-- Centeredness cancellation: if `ν` is supported in `[s, M)` and has some coordinate `ν j₀ = 1`,
then `∫ y^ν * f(truncateParam s y) ∂paramMeasure = 0` for any `f` continuous on `paramCube`. -/
theorem integral_weightPow_mul_truncate_eq_zero {s M : ℕ} {ν : ℕ →₀ ℕ} {f : (ℕ → ℝ) → ℝ}
    (hsupp : ν.support ⊆ Finset.Ico s M) (j₀ : ℕ) (hj₀ : j₀ ∈ Finset.Ico s M) (hνj₀ : ν j₀ = 1)
    (hf : ContinuousOn f paramCube) :
    ∫ y, weightPow y ν * f (truncateParam s y) ∂paramMeasure = 0 := by
  have hsM : s ≤ M := by have := Finset.mem_Ico.mp hj₀; omega
  let I : Finset ℕ := Finset.range M
  let μI : Measure (I → ℝ) := Measure.pi fun _ : I ↦ paramCoordMeasure
  let emb : (I → ℝ) → (ℕ → ℝ) := fun z j ↦ if hj : j ∈ I then z ⟨j, hj⟩ else 0
  let h : (I → ℝ) → ℝ := fun z ↦ weightPow (emb z) ν * f (truncateParam s (emb z))
  have hI_sub : Finset.Ico s M ⊆ I := fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
  have hj₀I : j₀ ∈ I := hI_sub hj₀
  have hrest : ∀ y : ℕ → ℝ, h (I.restrict y) = weightPow y ν * f (truncateParam s y) := fun y ↦ by
    dsimp only [h]; congr 1
    · rw [weightPow_eq_prod_of_support_subset _ hsupp, weightPow_eq_prod_of_support_subset _ hsupp]
      exact Finset.prod_congr rfl fun j hj ↦ by simp [emb, hI_sub hj, Finset.restrict]
    · congr 1; ext j
      by_cases hjs : j < s
      · have hjI : j ∈ I := Finset.mem_range.mpr (lt_of_lt_of_le hjs hsM)
        simp [truncateParam_apply_of_lt, hjs, emb, hjI, Finset.restrict]
      · simp [truncateParam_apply_of_ge, Nat.not_lt.mp hjs]
  have hmeas_h : AEStronglyMeasurable h μI := by
    let CI : Set (I → ℝ) := Set.pi Set.univ fun _ : I ↦ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    have hCI_meas : MeasurableSet CI := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    have hCI_full : μI CIᶜ = 0 := by
      rw [prob_compl_eq_zero_iff hCI_meas]; dsimp only [μI, CI]
      rw [Measure.pi_pi]; simp_rw [paramCoordMeasure_Icc]; simp
    have hemb_cont : Continuous emb := continuous_pi fun j ↦ by
      by_cases hj : j ∈ I
      · simpa [emb, hj] using continuous_apply (⟨j, hj⟩ : I)
      · simpa [emb, hj] using continuous_const
    have hemb_maps : MapsTo emb CI paramCube := fun z hz ↦ mem_paramCube.mpr fun j ↦ by
      by_cases hj : j ∈ I
      · simpa [emb, hj] using hz ⟨j, hj⟩ (Set.mem_univ _)
      · simp only [emb, hj, ↓reduceDIte]; norm_num
    have hw_cont : Continuous fun z : I → ℝ ↦ weightPow (emb z) ν := by
      rw [show (fun z : I → ℝ ↦ weightPow (emb z) ν) =
        fun z ↦ ∏ j ∈ Finset.Ico s M, (emb z j) ^ (ν j) from
        funext fun z ↦ weightPow_eq_prod_of_support_subset (emb z) hsupp]
      fun_prop
    rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hCI_full)]
    exact (hw_cont.continuousOn.mul
      (hf.comp ((continuous_truncateParam s).comp hemb_cont).continuousOn
        fun _ hz ↦ truncateParam_mem_paramCube s (hemb_maps hz))).aestronglyMeasurable_of_isCompact
      (isCompact_univ_pi fun _ ↦ isCompact_Icc) hCI_meas
  rw [show ∫ y, weightPow y ν * f (truncateParam s y) ∂paramMeasure = ∫ z, h z ∂μI by
    simp_rw [← hrest]; exact integral_restrict_infinitePi (μ := fun _ ↦ paramCoordMeasure) hmeas_h]
  let p : I → Prop := fun i ↦ i.1 = j₀
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I ↦ ℝ) p
  let μ1 : Measure ({i : I // p i} → ℝ) := Measure.pi fun _ ↦ paramCoordMeasure
  rw [← (measurePreserving_piEquivPiSubtypeProd
    (fun _ : I ↦ paramCoordMeasure) p).symm.integral_comp']
  let i₀ : {i : I // p i} := ⟨⟨j₀, hj₀I⟩, rfl⟩
  let emb2 : ({i : I // ¬ p i} → ℝ) → ℕ → ℝ := fun w₂ j ↦
    if hj : j ∈ I then if hne : j = j₀ then 0 else w₂ ⟨⟨j, hj⟩, hne⟩ else 0
  let f2 : ({i : I // ¬ p i} → ℝ) → ℝ := fun w₂ ↦
    (∏ j ∈ (Finset.Ico s M).erase j₀, (emb2 w₂ j) ^ (ν j)) * f (truncateParam s (emb2 w₂))
  have hsplit : ∀ w : ({i : I // p i} → ℝ) × ({i : I // ¬ p i} → ℝ),
      h (e.symm w) = w.1 i₀ * f2 w.2 := fun ⟨w₁, w₂⟩ ↦ by
    have he_ne : ∀ j : ℕ, j ∈ I → j ≠ j₀ → emb (e.symm (w₁, w₂)) j = emb2 w₂ j :=
      fun j hj hne ↦ by simp [emb, emb2, hj, e, p, hne]
    have hwp : weightPow (emb (e.symm (w₁, w₂))) ν =
        w₁ i₀ * ∏ j ∈ (Finset.Ico s M).erase j₀, (emb2 w₂ j) ^ (ν j) := by
      rw [weightPow_eq_prod_of_support_subset _ hsupp, ← Finset.mul_prod_erase _ _ hj₀,
        show emb (e.symm (w₁, w₂)) j₀ = w₁ i₀ by simp [emb, hj₀I, e, p, i₀], hνj₀, pow_one]
      exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ by
        rw [he_ne j (hI_sub (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj)])
    have htr : truncateParam s (emb (e.symm (w₁, w₂))) = truncateParam s (emb2 w₂) := by
      ext j; by_cases hjs : j < s
      · rw [truncateParam_apply_of_lt _ hjs, truncateParam_apply_of_lt _ hjs,
          he_ne j (Finset.mem_range.mpr (lt_of_lt_of_le hjs hsM))
            (by have := (Finset.mem_Ico.mp hj₀).1; omega)]
      · rw [truncateParam_apply_of_ge _ (Nat.not_lt.mp hjs),
          truncateParam_apply_of_ge _ (Nat.not_lt.mp hjs)]
    dsimp only [h, f2]; rw [hwp, htr, mul_assoc]
  rw [show (fun w ↦ h ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I ↦ ℝ) p).symm w)) =
      fun w ↦ w.1 i₀ * f2 w.2 from funext hsplit]
  rw [integral_prod_mul (f := fun w₁ : Subtype p → ℝ ↦ w₁ i₀) (g := f2)]
  have : Unique {i : I // p i} :=
    { default := i₀, uniq := fun ⟨⟨_, _⟩, hpk⟩ ↦ Subtype.ext (Subtype.ext hpk) }
  have hzero : ∫ w₁, w₁ i₀ ∂μ1 = 0 := by
    have h1 := (measurePreserving_piUnique
      (fun _ : {i : I // p i} ↦ paramCoordMeasure)).integral_comp' (g := fun t : ℝ ↦ t)
    simp only [MeasurableEquiv.piUnique, MeasurableEquiv.coe_mk, Equiv.piUnique_apply] at h1
    rw [Subsingleton.elim default i₀] at h1
    exact h1.trans integral_id_paramCoordMeasure
  rw [hzero, zero_mul]

/-! ### Coordinate partial derivatives and finite-section calculus -/

section PartialDerivs

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- First-order partial derivative along coordinate `j` within `[-1/2, 1/2]`. -/
@[expose]
noncomputable def paramCoordDeriv (j : ℕ) (g : (ℕ → ℝ) → X) (y : ℕ → ℝ) : X :=
  derivWithin (fun t : ℝ ↦ g (Function.update y j t)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (y j)

/-- `k`-th iterated partial derivative along coordinate `j` within `[-1/2, 1/2]`. -/
@[expose]
noncomputable def paramCoordIterDeriv (j k : ℕ) (g : (ℕ → ℝ) → X) (y : ℕ → ℝ) : X :=
  iteratedDerivWithin k (fun t : ℝ ↦ g (Function.update y j t))
    (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (y j)

lemma paramCoordDeriv_def (j : ℕ) (g : (ℕ → ℝ) → X) (y : ℕ → ℝ) :
    paramCoordDeriv j g y =
      derivWithin (fun t : ℝ ↦ g (Function.update y j t))
        (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (y j) := rfl

lemma paramCoordIterDeriv_def (j k : ℕ) (g : (ℕ → ℝ) → X) (y : ℕ → ℝ) :
    paramCoordIterDeriv j k g y =
      iteratedDerivWithin k (fun t : ℝ ↦ g (Function.update y j t))
        (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (y j) := rfl

@[simp, grind =]
lemma paramCoordIterDeriv_zero (j : ℕ) (g : (ℕ → ℝ) → X) (y : ℕ → ℝ) :
    paramCoordIterDeriv j 0 g y = g y := by simp [paramCoordIterDeriv]

lemma paramCoordIterDeriv_one (j : ℕ) (g : (ℕ → ℝ) → X) (y : ℕ → ℝ) :
    paramCoordIterDeriv j 1 g y = paramCoordDeriv j g y := by
  simp [paramCoordIterDeriv, paramCoordDeriv, iteratedDerivWithin_one]

lemma paramCoordIterDeriv_succ (j k : ℕ) (g : (ℕ → ℝ) → X) (y : ℕ → ℝ) :
    paramCoordIterDeriv j (k + 1) g y = paramCoordDeriv j (paramCoordIterDeriv j k g) y := by
  rw [paramCoordIterDeriv_def, iteratedDerivWithin_succ, paramCoordDeriv_def]
  congr 1; ext t; simp [paramCoordIterDeriv_def]

/-- Sequential coordinate differentiation over coordinates `0, 1, ..., m - 1` according to `ν`. -/
@[expose]
noncomputable def paramPartialDerivAux :
    ℕ → (ℕ →₀ ℕ) → ((ℕ → ℝ) → X) → (ℕ → ℝ) → X
  | 0, _, g => g
  | m + 1, ν, g => paramCoordIterDeriv m (ν m) (paramPartialDerivAux m ν g)

@[simp, grind =]
lemma paramPartialDerivAux_zero (ν : ℕ →₀ ℕ) (g : (ℕ → ℝ) → X) :
    paramPartialDerivAux 0 ν g = g := rfl

@[simp, grind =]
lemma paramPartialDerivAux_succ (m : ℕ) (ν : ℕ →₀ ℕ) (g : (ℕ → ℝ) → X) :
    paramPartialDerivAux (m + 1) ν g =
      paramCoordIterDeriv m (ν m) (paramPartialDerivAux m ν g) := rfl

private lemma paramPartialDerivAux_eq_of_ge {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) {ν : ℕ →₀ ℕ}
    (hzero : ∀ j, m₁ ≤ j → ν j = 0) (g : (ℕ → ℝ) → X) :
    paramPartialDerivAux m₂ ν g = paramPartialDerivAux m₁ ν g := by
  induction m₂ with
  | zero => have h0 := Nat.eq_zero_of_le_zero hle; subst h0; rfl
  | succ m₂ ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · have hm1 : m₁ ≤ m₂ := Nat.lt_succ_iff.mp hlt
      rw [paramPartialDerivAux, hzero m₂ hm1]; ext y; rw [paramCoordIterDeriv_zero, ih hm1]

/-- Iterated mixed coordinate partial derivative `∂_y^ν g` on `paramCube`. -/
@[expose]
noncomputable def paramPartialDeriv (ν : ℕ →₀ ℕ) (g : (ℕ → ℝ) → X) : (ℕ → ℝ) → X :=
  paramPartialDerivAux (ν.support.sup id + 1) ν g

lemma paramPartialDeriv_def (ν : ℕ →₀ ℕ) (g : (ℕ → ℝ) → X) (y : ℕ → ℝ) :
    paramPartialDeriv ν g y = paramPartialDerivAux (ν.support.sup id + 1) ν g y := rfl

private lemma paramPartialDeriv_eq_aux {M : ℕ} {ν : ℕ →₀ ℕ}
    (hM : ∀ j, M ≤ j → ν j = 0) (g : (ℕ → ℝ) → X) :
    paramPartialDeriv ν g = paramPartialDerivAux M ν g := by
  have h1 := paramPartialDerivAux_eq_of_ge (le_max_left M (ν.support.sup id + 1)) hM g
  have h2 : paramPartialDerivAux (max M (ν.support.sup id + 1)) ν g =
      paramPartialDerivAux (ν.support.sup id + 1) ν g :=
    paramPartialDerivAux_eq_of_ge (le_max_right _ _) (fun j hj ↦ by
      by_contra hne
      have hle : j ≤ ν.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
      change id j ≤ _ at hle; simp only [id_eq] at hle; omega) g
  exact h2.symm.trans h1

@[simp, grind =]
lemma paramPartialDeriv_zero (g : (ℕ → ℝ) → X) (y : ℕ → ℝ) : paramPartialDeriv 0 g y = g y :=
  congrFun (paramPartialDeriv_eq_aux (M := 0) (ν := 0) (fun _ _ ↦ rfl) g) y

private lemma paramPartialDerivAux_single_of_le {m j k : ℕ} (hmj : m ≤ j) (g : (ℕ → ℝ) → X) :
    paramPartialDerivAux m (Finsupp.single j k) g = g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [paramPartialDerivAux, Finsupp.single_eq_of_ne (by omega : m ≠ j)]
    ext y; rw [paramCoordIterDeriv_zero, ih (by omega)]

lemma paramPartialDeriv_single (j k : ℕ) (g : (ℕ → ℝ) → X) (y : ℕ → ℝ) :
    paramPartialDeriv (Finsupp.single j k) g y = paramCoordIterDeriv j k g y := by
  have h := paramPartialDeriv_eq_aux (M := j + 1) (ν := Finsupp.single j k)
    (fun i hi ↦ Finsupp.single_eq_of_ne (by omega : i ≠ j)) g
  rw [congrFun h y, paramPartialDerivAux, Finsupp.single_eq_same,
    paramPartialDerivAux_single_of_le le_rfl]

/-- Finite-section smoothness: every finite-coordinate section is `C^∞` on `finParamCube m`. -/
@[expose]
def HasSmoothParamSections (g : (ℕ → ℝ) → X) : Prop :=
  ∀ m : ℕ, ∀ y ∈ paramCube,
    ContDiffOn ℝ ∞ (fun z : Fin m → ℝ ↦ g (paramSection m y z)) (finParamCube m)

lemma hasSmoothParamSections_def (g : (ℕ → ℝ) → X) :
    HasSmoothParamSections g =
      (∀ m : ℕ, ∀ y ∈ paramCube,
        ContDiffOn ℝ ∞ (fun z : Fin m → ℝ ↦ g (paramSection m y z)) (finParamCube m)) := rfl

@[grind =]
lemma hasSmoothParamSections_iff {g : (ℕ → ℝ) → X} :
    HasSmoothParamSections g ↔
      ∀ m : ℕ, ∀ y ∈ paramCube,
        ContDiffOn ℝ ∞ (fun z : Fin m → ℝ ↦ g (paramSection m y z)) (finParamCube m) := Iff.rfl

private lemma hasDerivAt_update_line {m : ℕ} (z : Fin m → ℝ) (i : Fin m) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Function.update z i u) (Pi.single (M := fun _ : Fin m ↦ ℝ) i 1) t := by
  rw [hasDerivAt_pi]; intro k
  by_cases hki : k = i
  · subst hki
    rw [show (fun u : ℝ ↦ Function.update z k u k) = id from funext fun u ↦ by simp,
      Pi.single_eq_same]
    exact hasDerivAt_id t
  · simpa [Function.update_of_ne hki, Pi.single_eq_of_ne hki] using hasDerivAt_const t (z k)

/-- On a `C^∞` finite section, the coordinate derivative equals the directional Fréchet derivative
along `Pi.single ⟨j, hj⟩ 1`. -/
lemma paramCoordDeriv_eq_fderivWithin {g : (ℕ → ℝ) → X} (hg : HasSmoothParamSections g)
    {m j : ℕ} (hj : j < m) {y : ℕ → ℝ} (hy : y ∈ paramCube) {z : Fin m → ℝ}
    (hz : z ∈ finParamCube m) :
    paramCoordDeriv j g (paramSection m y z) =
      fderivWithin ℝ (fun w : Fin m → ℝ ↦ g (paramSection m y w)) (finParamCube m) z
        (Pi.single (M := fun _ : Fin m ↦ ℝ) ⟨j, hj⟩ 1) := by
  set Φ : (Fin m → ℝ) → X := fun w ↦ g (paramSection m y w)
  have hmaps : MapsTo (fun u : ℝ ↦ Function.update z ⟨j, hj⟩ u)
      (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (finParamCube m) := fun u hu ↦ mem_finParamCube.mpr fun k ↦ by
    by_cases hk : k = ⟨j, hj⟩
    · subst hk; simpa using hu
    · simpa [Function.update_of_ne hk] using mem_finParamCube.mp hz k
  have hfz := ((hg m y hy z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
  rw [← Function.update_eq_self ⟨j, hj⟩ z] at hfz
  have hcomp : HasDerivWithinAt (fun u : ℝ ↦ g (Function.update (paramSection m y z) j u))
      (fderivWithin ℝ Φ (finParamCube m) z (Pi.single (M := fun _ : Fin m ↦ ℝ) ⟨j, hj⟩ 1))
      (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (z ⟨j, hj⟩) := by
    have heq : (fun u : ℝ ↦ g (Function.update (paramSection m y z) j u)) =
        fun u ↦ Φ (Function.update z ⟨j, hj⟩ u) :=
      funext fun u ↦ congrArg g (paramSection_update y z hj u).symm
    rw [heq]
    simpa [Function.comp_def, Function.update_eq_self] using
      hfz.comp_hasDerivWithinAt (z ⟨j, hj⟩)
        (hasDerivAt_update_line z ⟨j, hj⟩ (z ⟨j, hj⟩)).hasDerivWithinAt hmaps
  rw [paramCoordDeriv_def, paramSection_apply_of_lt hj]
  exact hcomp.derivWithin (uniqueDiffOn_Icc (by norm_num) (z ⟨j, hj⟩)
    (mem_finParamCube.mp hz ⟨j, hj⟩))

/-- Coordinate differentiation preserves `HasSmoothParamSections`. -/
theorem HasSmoothParamSections.coordDeriv {g : (ℕ → ℝ) → X} (hg : HasSmoothParamSections g)
    (j : ℕ) : HasSmoothParamSections (paramCoordDeriv j g) := by
  intro m y hy
  set M := max m (j + 1)
  have hjM : j < M := Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right _ _)
  set Φ : (Fin M → ℝ) → X := fun w ↦ g (paramSection M y w)
  have hfderiv : ContDiffOn ℝ ∞ (fun w : Fin M → ℝ ↦
      fderivWithin ℝ Φ (finParamCube M) w (Pi.single (M := fun _ : Fin M ↦ ℝ) ⟨j, hjM⟩ 1))
      (finParamCube M) :=
    (ContinuousLinearMap.apply ℝ X (Pi.single (M := fun _ : Fin M ↦ ℝ) ⟨j, hjM⟩ 1)).contDiff
      |>.comp_contDiffOn ((hg M y hy).fderivWithin (uniqueDiffOn_finParamCube M) (m := ∞) (by simp))
  let ι : (Fin m → ℝ) → (Fin M → ℝ) := fun z k ↦ if hk : k.1 < m then z ⟨k.1, hk⟩ else y k.1
  have hι_cont : ContDiff ℝ ∞ ι := contDiff_pi.mpr fun k ↦ by
    by_cases hk : k.1 < m
    · simpa [ι, hk] using contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) ⟨k.1, hk⟩
    · simpa [ι, hk] using contDiff_const
  have hι_maps : MapsTo ι (finParamCube m) (finParamCube M) := fun z hz ↦
    mem_finParamCube.mpr fun k ↦ by
      by_cases hk : k.1 < m
      · simpa [ι, hk] using mem_finParamCube.mp hz ⟨k.1, hk⟩
      · simpa [ι, hk] using mem_paramCube.mp hy k.1
  have hι_sec : ∀ z : Fin m → ℝ, paramSection M y (ι z) = paramSection m y z := fun z ↦ by
    ext k
    by_cases hkm : k < m
    · rw [paramSection_apply_of_lt (lt_of_lt_of_le hkm (le_max_left _ _)),
        paramSection_apply_of_lt hkm]
      simp [ι, hkm]
    · by_cases hkM : k < M
      · simp [paramSection_apply_of_lt hkM, paramSection_apply_of_ge (Nat.not_lt.mp hkm), ι, hkm]
      · simp [paramSection_apply_of_ge (Nat.not_lt.mp hkM),
          paramSection_apply_of_ge (Nat.not_lt.mp hkm)]
  refine (hfderiv.comp hι_cont.contDiffOn hι_maps).congr fun z hz ↦ ?_
  rw [← hι_sec z]
  exact paramCoordDeriv_eq_fderivWithin hg hjM hy (hι_maps hz)

/-- Iterated single-coordinate differentiation preserves `HasSmoothParamSections`. -/
theorem HasSmoothParamSections.coordIterDeriv {g : (ℕ → ℝ) → X}
    (hg : HasSmoothParamSections g) (j k : ℕ) :
    HasSmoothParamSections (paramCoordIterDeriv j k g) := by
  induction k with
  | zero =>
    have h0 : paramCoordIterDeriv j 0 g = g := funext (paramCoordIterDeriv_zero j g)
    rwa [h0]
  | succ k ih =>
    have hs : paramCoordIterDeriv j (k + 1) g = paramCoordDeriv j (paramCoordIterDeriv j k g) :=
      funext (paramCoordIterDeriv_succ j k g)
    rw [hs]; exact ih.coordDeriv j

private lemma HasSmoothParamSections.partialDerivAux {g : (ℕ → ℝ) → X}
    (hg : HasSmoothParamSections g) (m : ℕ) (ν : ℕ →₀ ℕ) :
    HasSmoothParamSections (paramPartialDerivAux m ν g) := by
  induction m with
  | zero => exact hg
  | succ m ih => exact ih.coordIterDeriv m (ν m)

/-- Mixed partial differentiation preserves `HasSmoothParamSections`. -/
theorem HasSmoothParamSections.partialDeriv {g : (ℕ → ℝ) → X}
    (hg : HasSmoothParamSections g) (ν : ℕ →₀ ℕ) :
    HasSmoothParamSections (paramPartialDeriv ν g) :=
  hg.partialDerivAux (ν.support.sup id + 1) ν

/-- Schwarz's theorem on `paramCube`: coordinate partial derivatives commute on functions with
smooth finite-coordinate sections. -/
theorem paramCoordDeriv_comm {g : (ℕ → ℝ) → X} (hg : HasSmoothParamSections g)
    (i j : ℕ) {y : ℕ → ℝ} (hy : y ∈ paramCube) :
    paramCoordDeriv i (paramCoordDeriv j g) y = paramCoordDeriv j (paramCoordDeriv i g) y := by
  set M := max i j + 1
  have hiM : i < M := by omega
  have hjM : j < M := by omega
  set Φ : (Fin M → ℝ) → X := fun w ↦ g (paramSection M y w)
  have hΦ : ContDiffOn ℝ ∞ Φ (finParamCube M) := hg M y hy
  set z₀ : Fin M → ℝ := fun k ↦ y k.1
  have hz₀ : z₀ ∈ finParamCube M := mem_finParamCube.mpr fun k ↦ mem_paramCube.mp hy k.1
  have hstep : ∀ (a b : ℕ) (ha : a < M) (hb : b < M),
      paramCoordDeriv a (paramCoordDeriv b g) y =
        fderivWithin ℝ (fderivWithin ℝ Φ (finParamCube M)) (finParamCube M) z₀
          (Pi.single (M := fun _ : Fin M ↦ ℝ) ⟨a, ha⟩ 1)
          (Pi.single (M := fun _ : Fin M ↦ ℝ) ⟨b, hb⟩ 1) := fun a b ha hb ↦ by
    rw [← paramSection_self M y, paramCoordDeriv_eq_fderivWithin (hg.coordDeriv b) ha hy hz₀]
    let ev := ContinuousLinearMap.apply ℝ X (Pi.single (M := fun _ : Fin M ↦ ℝ) ⟨b, hb⟩ 1)
    have hcongr : EqOn (fun w : Fin M → ℝ ↦ paramCoordDeriv b g (paramSection M y w))
        (ev ∘ fderivWithin ℝ Φ (finParamCube M)) (finParamCube M) :=
      fun w hw ↦ paramCoordDeriv_eq_fderivWithin hg hb hy hw
    rw [fderivWithin_congr hcongr (hcongr hz₀)]
    have hfd_diff := ((hΦ.fderivWithin (uniqueDiffOn_finParamCube M) (m := ∞) (by simp))
      z₀ hz₀).differentiableWithinAt (by simp)
    rw [(ev.hasFDerivAt.comp_hasFDerivWithinAt z₀ hfd_diff.hasFDerivWithinAt).fderivWithin
      (uniqueDiffOn_finParamCube M z₀ hz₀)]
    rfl
  rw [hstep i j hiM hjM, hstep j i hjM hiM]
  exact (hΦ z₀ hz₀).isSymmSndFDerivWithinAt (by simp) (uniqueDiffOn_finParamCube M)
    (finParamCube_subset_closure_interior M hz₀) hz₀
    (Pi.single (M := fun _ : Fin M ↦ ℝ) ⟨i, hiM⟩ 1)
    (Pi.single (M := fun _ : Fin M ↦ ℝ) ⟨j, hjM⟩ 1)

private lemma paramCoordDeriv_comm_iter {g : (ℕ → ℝ) → X} (hg : HasSmoothParamSections g)
    (i j k : ℕ) {y : ℕ → ℝ} (hy : y ∈ paramCube) :
    paramCoordDeriv i (paramCoordIterDeriv j k g) y =
      paramCoordIterDeriv j k (paramCoordDeriv i g) y := by
  induction k generalizing y with
  | zero =>
    rw [show paramCoordIterDeriv j 0 g = g from funext (paramCoordIterDeriv_zero j g),
      paramCoordIterDeriv_zero]
  | succ k ih =>
    rw [show paramCoordIterDeriv j (k + 1) g = paramCoordDeriv j (paramCoordIterDeriv j k g) from
      funext (paramCoordIterDeriv_succ j k g),
      paramCoordDeriv_comm (hg.coordIterDeriv j k) i j hy,
      paramCoordIterDeriv_succ, paramCoordDeriv_def, paramCoordDeriv_def]
    exact derivWithin_congr (fun t ht ↦ ih (update_mem_paramCube hy j ht)) (by simpa using ih hy)

/-- Coordinate differentiation commutes with `paramPartialDerivAux`. -/
lemma paramPartialDerivAux_coordDeriv {g : (ℕ → ℝ) → X} (hg : HasSmoothParamSections g)
    (m : ℕ) (ν : ℕ →₀ ℕ) (j : ℕ) {y : ℕ → ℝ} (hy : y ∈ paramCube) :
    paramPartialDerivAux m ν (paramCoordDeriv j g) y =
      paramCoordDeriv j (paramPartialDerivAux m ν g) y := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
    rw [paramPartialDerivAux, paramPartialDerivAux,
      paramCoordDeriv_comm_iter (hg.partialDerivAux m ν) j m (ν m) hy,
      paramCoordIterDeriv_def, paramCoordIterDeriv_def]
    exact iteratedDerivWithin_congr
      (fun t ht ↦ ih (update_mem_paramCube hy m ht)) (mem_paramCube.mp hy m)

/-- Adding `Finsupp.single j 1` to `ν` differentiates `paramPartialDeriv ν g` along
coordinate `j`. -/
theorem paramPartialDeriv_add_single_one {g : (ℕ → ℝ) → X} (hg : HasSmoothParamSections g)
    (ν : ℕ →₀ ℕ) (j : ℕ) {y : ℕ → ℝ} (hy : y ∈ paramCube) :
    paramPartialDeriv (ν + Finsupp.single j 1) g y =
      paramCoordDeriv j (paramPartialDeriv ν g) y := by
  let M := max (ν.support.sup id + 1) (j + 1)
  have hMν : ∀ i, M ≤ i → ν i = 0 := fun i hi ↦ by
    by_contra hne
    have hle : i ≤ ν.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
    change id i ≤ _ at hle; simp only [id_eq] at hle; omega
  have hMν' : ∀ i, M ≤ i → (ν + Finsupp.single j (1 : ℕ)) i = 0 := fun i hi ↦ by
    rw [Finsupp.add_apply, hMν i hi, Finsupp.single_eq_of_ne (by omega : i ≠ j), add_zero]
  rw [paramPartialDeriv_eq_aux hMν', paramPartialDeriv_eq_aux hMν]
  have hgen : ∀ m : ℕ, ∀ u ∈ paramCube,
      paramPartialDerivAux m (ν + Finsupp.single j (1 : ℕ)) g u =
        if j < m then paramCoordDeriv j (paramPartialDerivAux m ν g) u
        else paramPartialDerivAux m ν g u := by
    intro m; induction m with
    | zero => intro u _; simp [paramPartialDerivAux]
    | succ m ih =>
      intro u hu
      have hval_ne : m ≠ j → (ν + Finsupp.single j (1 : ℕ)) m = ν m := fun hne ↦ by
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, add_zero]
      by_cases hjm : j < m
      · rw [ite_eq_left (Nat.lt_succ_of_lt hjm), paramPartialDerivAux, paramPartialDerivAux,
          hval_ne (by omega)]
        have hcongr : paramCoordIterDeriv m (ν m)
            (paramPartialDerivAux m (ν + Finsupp.single j (1 : ℕ)) g) u =
            paramCoordIterDeriv m (ν m) (paramCoordDeriv j (paramPartialDerivAux m ν g)) u := by
          rw [paramCoordIterDeriv_def, paramCoordIterDeriv_def]
          exact iteratedDerivWithin_congr
            (fun t ht ↦ by simpa [ite_eq_left hjm] using ih _ (update_mem_paramCube hu m ht))
            (mem_paramCube.mp hu m)
        rw [hcongr, ← paramCoordDeriv_comm_iter (hg.partialDerivAux m ν) j m (ν m) hu]
      · by_cases hjeq : j = m
        · subst hjeq
          rw [ite_eq_left (Nat.lt_succ_self j), paramPartialDerivAux, paramPartialDerivAux,
            show (ν + Finsupp.single j (1 : ℕ)) j = ν j + 1 by simp,
            paramCoordIterDeriv_succ, paramCoordDeriv_def, paramCoordDeriv_def]
          refine derivWithin_congr (fun t ht ↦ ?_) ?_
          · rw [paramCoordIterDeriv_def, paramCoordIterDeriv_def]
            exact iteratedDerivWithin_congr (fun r hr ↦ by
              simpa [ite_eq_right hjm] using
                ih _ (update_mem_paramCube (update_mem_paramCube hu j ht) j hr))
              (by simpa using ht)
          · rw [paramCoordIterDeriv_def, paramCoordIterDeriv_def]
            exact iteratedDerivWithin_congr (fun r hr ↦ by
              simpa [ite_eq_right hjm] using ih _ (update_mem_paramCube hu j hr))
              (by simpa using mem_paramCube.mp hu j)
        · rw [ite_eq_right (show ¬ j < m + 1 by omega), paramPartialDerivAux,
            paramPartialDerivAux, hval_ne (Ne.symm hjeq),
            paramCoordIterDeriv_def, paramCoordIterDeriv_def]
          exact iteratedDerivWithin_congr
            (fun t ht ↦ by simpa [ite_eq_right hjm] using ih _ (update_mem_paramCube hu m ht))
            (mem_paramCube.mp hu m)
  simpa [ite_eq_left (show j < M by omega)] using hgen M y hy

/-- `paramPartialDeriv` commutes with post-composition by a continuous linear map on functions
with smooth finite-coordinate sections. -/
theorem paramPartialDeriv_comp_continuousLinearMap (L : X →L[ℝ] Y) {g : (ℕ → ℝ) → X}
    (hg : HasSmoothParamSections g) (ν : ℕ →₀ ℕ) {y : ℕ → ℝ} (hy : y ∈ paramCube) :
    paramPartialDeriv ν (L ∘ g) y = L (paramPartialDeriv ν g y) := by
  have hiter : ∀ (j k : ℕ) (h : (ℕ → ℝ) → X), HasSmoothParamSections h →
      ∀ u ∈ paramCube, paramCoordIterDeriv j k (L ∘ h) u = L (paramCoordIterDeriv j k h u) := by
    intro j k h hh u hu
    rw [paramCoordIterDeriv_def, paramCoordIterDeriv_def]
    have hline_smooth : ContDiffOn ℝ ∞ (fun t : ℝ ↦ h (Function.update u j t))
        (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
      let γ : ℝ → (Fin (j + 1) → ℝ) :=
        fun t ↦ Function.update (fun i : Fin (j + 1) ↦ u i.1) ⟨j, Nat.lt_succ_self j⟩ t
      have hγ_smooth : ContDiff ℝ ∞ γ := contDiff_pi.mpr fun i ↦ by
        by_cases hi : i = ⟨j, Nat.lt_succ_self j⟩
        · subst hi
          have heq : (fun t : ℝ ↦ γ t ⟨j, Nat.lt_succ_self j⟩) = id := funext fun t ↦ by simp [γ]
          rw [heq]; exact contDiff_id
        · simpa [γ, Function.update_of_ne hi] using contDiff_const
      have hγ_maps : MapsTo γ (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (finParamCube (j + 1)) :=
        fun t ht ↦ mem_finParamCube.mpr fun i ↦ by
          by_cases hi : i = ⟨j, Nat.lt_succ_self j⟩
          · subst hi; simpa [γ] using ht
          · simpa [γ, Function.update_of_ne hi] using mem_paramCube.mp hu i.1
      have heq : (fun t : ℝ ↦ h (Function.update u j t)) =
          (fun w : Fin (j + 1) → ℝ ↦ h (paramSection (j + 1) u w)) ∘ γ :=
        funext fun t ↦ by
          simp only [Function.comp_apply, γ]; rw [paramSection_update, paramSection_self]
      rw [heq]; exact (hh (j + 1) u hu).comp hγ_smooth.contDiffOn hγ_maps
    have hcomp := L.iteratedFDerivWithin_comp_left
      (hline_smooth (u j) (mem_paramCube.mp hu j))
      (uniqueDiffOn_Icc (by norm_num)) (mem_paramCube.mp hu j) (i := k) (by simp)
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin]
    simpa [Function.comp_def] using congrArg (fun M ↦ M (fun _ ↦ 1)) hcomp
  have haux : ∀ m : ℕ, ∀ u ∈ paramCube,
      paramPartialDerivAux m ν (L ∘ g) u = L (paramPartialDerivAux m ν g u) := by
    intro m; induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro u hu
      rw [paramPartialDerivAux, paramPartialDerivAux,
        ← hiter m (ν m) _ (hg.partialDerivAux m ν) u hu,
        paramCoordIterDeriv_def, paramCoordIterDeriv_def]
      exact iteratedDerivWithin_congr
        (fun t ht ↦ ih _ (update_mem_paramCube hu m ht)) (mem_paramCube.mp hu m)
  exact haux (ν.support.sup id + 1) y hy

end PartialDerivs

end PaperLib.Gevrey
