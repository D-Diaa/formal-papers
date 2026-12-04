/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BoundedDeformation.StrainMeasure
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
public import TauCeti.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.BoundedDeformation.Operations
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
import TauCeti.MeasureTheory.VectorMeasure.Uniqueness
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Cylindrical Extension of Functions of Bounded Deformation

This module develops cylindrical extensions from the open unit square `(0, 1)²` to the open unit
cube `(0, 1)ⁿ` (`n ≥ 2`) for vector fields with symmetric distributional derivatives
(`MeasureTheory.HasSymmDeriv`):

* `MeasureTheory.openUnitCube`: the open unit cube `(0, 1)ⁿ` as `Opens (EuclideanSpace ℝ (Fin n))`,
  with membership and unit-volume lemmas.
* `MeasureTheory.embedTwo`, `MeasureTheory.projTwo`, `MeasureTheory.embedMatrixTwo`: isometric
  embedding `ℝ² → ℝⁿ`, first-two-coordinates projection `ℝⁿ → ℝ²`, and Frobenius-norm-preserving
  top-left `2 × 2` block matrix embedding.
* `MeasureTheory.cylMeasure`: cylindrical product measure `μ ⊗ (ℒ^{n-2} ↾ (0, 1)^{n-2})` on
  `openUnitCube n`.
* `MeasureTheory.hasSymmDeriv_cylExtend`: if `u` on `(0, 1)²` has symmetric derivative
  `H · ℒ² + P · μ`, then `x ↦ embedTwo n hn (u (projTwo n hn x))` on `(0, 1)ⁿ` has symmetric
  derivative `(embedMatrixTwo ∘ H ∘ projTwo) · ℒⁿ + embedMatrixTwo P · cylMeasure n hn μ`.

## Main declarations

* `MeasureTheory.openUnitCube`, `MeasureTheory.mem_openUnitCube_iff`,
  `MeasureTheory.nonempty_openUnitCube`, `MeasureTheory.volume_openUnitCube`,
  `MeasureTheory.closure_openUnitCube`, `MeasureTheory.isCompact_closure_openUnitCube`
* `MeasureTheory.embedTwo`, `MeasureTheory.projTwo`, `MeasureTheory.continuous_cylExtend`
* `MeasureTheory.embedMatrixTwo`, `MeasureTheory.norm_embedMatrixTwo`
* `MeasureTheory.cylMeasure`, `MeasureTheory.cylMeasure_preimage_projTwo`,
  `MeasureTheory.cylMeasure_volume_comap`
* `MeasureTheory.hasSymmDeriv_cylExtend`
-/

public section

open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Matrix Matrix.Norms.Frobenius Distributions CompactlySupported

namespace MeasureTheory

/-! ### Cylindrical extension from `ℝ²` to `ℝⁿ` (`n ≥ 2`) -/

section CylindricalExtension

/-- The open unit cube `(0, 1)ⁿ` as an open subset of `EuclideanSpace ℝ (Fin n)`. -/
def openUnitCube (n : ℕ) : Opens (EuclideanSpace ℝ (Fin n)) where
  carrier := WithLp.ofLp ⁻¹' (Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1)
  is_open' := (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage
    (PiLp.continuous_ofLp 2 _)

@[simp, grind =]
theorem mem_openUnitCube_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ openUnitCube n ↔ ∀ i : Fin n, x i ∈ Set.Ioo (0 : ℝ) 1 := by simp [openUnitCube]

theorem nonempty_openUnitCube (n : ℕ) :
    (openUnitCube n : Set (EuclideanSpace ℝ (Fin n))).Nonempty :=
  ⟨WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ), mem_openUnitCube_iff.2 fun _ ↦ by norm_num⟩

@[simp]
theorem volume_openUnitCube (n : ℕ) :
    volume (openUnitCube n : Set (EuclideanSpace ℝ (Fin n))) = 1 := by
  change volume (WithLp.ofLp ⁻¹' (Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1)) = 1
  rw [(PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    ((MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet), Real.volume_pi_Ioo]
  simp

/-- The closure of `openUnitCube n` is the closed unit cube `[0, 1]^n`. -/
theorem closure_openUnitCube (n : ℕ) :
    closure (openUnitCube n : Set (EuclideanSpace ℝ (Fin n))) =
      {x | ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1} := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) := (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  have hpre : (openUnitCube n : Set (EuclideanSpace ℝ (Fin n))) =
      e ⁻¹' Set.univ.pi (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1) := by
    ext x; simp [e, mem_openUnitCube_iff]
  rw [hpre, ← e.preimage_closure, closure_pi_set]
  ext x
  simp [e, closure_Ioo (zero_ne_one' ℝ), Pi.le_def, forall_and]

/-- The closure of `openUnitCube n` is compact. -/
theorem isCompact_closure_openUnitCube (n : ℕ) :
    IsCompact (closure (openUnitCube n : Set (EuclideanSpace ℝ (Fin n)))) := by
  rw [closure_openUnitCube]
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) := (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  have hpre : {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} =
      e.symm '' Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_const]
    refine ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩ i
    exact hy i
  rw [hpre]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image e.symm.continuous

private instance isProbabilityMeasure_volume_comap_openUnitCube (n : ℕ) :
    IsProbabilityMeasure
      (volume.comap (Subtype.val : openUnitCube n → EuclideanSpace ℝ (Fin n))) where
  measure_univ := by
    have hcoe : MeasurableEmbedding (Subtype.val : openUnitCube n → EuclideanSpace ℝ (Fin n)) :=
      MeasurableEmbedding.subtype_coe (openUnitCube n).isOpen.measurableSet
    have hset : {x | x ∈ openUnitCube n} = (openUnitCube n : Set (EuclideanSpace ℝ (Fin n))) := rfl
    rw [hcoe.comap_apply volume Set.univ, Set.image_univ, Subtype.range_coe_subtype, hset,
      volume_openUnitCube]

/-- Coordinate embedding `ℝ² → ℝⁿ` (`n ≥ 2`) placing `(y₀, y₁)` in the first two coordinates and
`0` elsewhere. -/
noncomputable def embedTwo (n : ℕ) (hn : 2 ≤ n) (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin n) :=
  LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hn) y

theorem embedTwo_def (n : ℕ) (hn : 2 ≤ n) (y : EuclideanSpace ℝ (Fin 2)) :
    embedTwo n hn y = LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hn) y := by rfl

theorem embedTwo_apply_castLE (n : ℕ) (hn : 2 ≤ n) (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    embedTwo n hn y (Fin.castLE hn i) = y i :=
  EuclideanSpace.piLpExtendByZero_castLEEmb_apply_castLE hn y i

theorem embedTwo_apply_of_two_le (n : ℕ) (hn : 2 ≤ n) (y : EuclideanSpace ℝ (Fin 2)) {j : Fin n}
    (hj : 2 ≤ (j : ℕ)) : embedTwo n hn y j = 0 :=
  EuclideanSpace.piLpExtendByZero_castLEEmb_apply_of_le hn y hj

@[simp, grind =]
theorem embedTwo_apply (n : ℕ) (hn : 2 ≤ n) (y : EuclideanSpace ℝ (Fin 2)) (j : Fin n) :
    embedTwo n hn y j = if hj : (j : ℕ) < 2 then y ⟨j, hj⟩ else 0 := by
  by_cases hj : (j : ℕ) < 2
  · simpa [hj] using embedTwo_apply_castLE n hn y ⟨j, hj⟩
  · simp [hj, embedTwo_apply_of_two_le n hn y (not_lt.1 hj)]

@[simp]
theorem embedTwo_zero (n : ℕ) (hn : 2 ≤ n) : embedTwo n hn 0 = 0 :=
  (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hn)).map_zero

@[simp]
theorem norm_embedTwo (n : ℕ) (hn : 2 ≤ n) (y : EuclideanSpace ℝ (Fin 2)) :
    ‖embedTwo n hn y‖ = ‖y‖ :=
  (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hn)).norm_map y

@[fun_prop]
theorem continuous_embedTwo (n : ℕ) (hn : 2 ≤ n) : Continuous (embedTwo n hn) :=
  (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hn)).continuous

/-- Coordinate projection `ℝⁿ → ℝ²` (`n ≥ 2`) extracting the first two coordinates `(x₀, x₁)`. -/
noncomputable def projTwo (n : ℕ) (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.take hn x

theorem projTwo_def (n : ℕ) (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    projTwo n hn x = EuclideanSpace.take hn x := by rfl

@[simp, grind =]
theorem projTwo_apply (n : ℕ) (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) (i : Fin 2) :
    projTwo n hn x i = x (Fin.castLE hn i) :=
  EuclideanSpace.take_apply hn x i

@[simp]
theorem projTwo_embedTwo (n : ℕ) (hn : 2 ≤ n) (y : EuclideanSpace ℝ (Fin 2)) :
    projTwo n hn (embedTwo n hn y) = y :=
  EuclideanSpace.take_piLpExtendByZero_castLEEmb hn y

@[simp]
theorem projTwo_zero (n : ℕ) (hn : 2 ≤ n) : projTwo n hn 0 = 0 := by ext i; simp

@[fun_prop]
theorem continuous_projTwo (n : ℕ) (hn : 2 ≤ n) : Continuous (projTwo n hn) :=
  EuclideanSpace.continuous_take hn

/-- Projecting a point of `openUnitCube n` (`n ≥ 2`) lands in `openUnitCube 2`. -/
theorem projTwo_mem_openUnitCube {n : ℕ} (hn : 2 ≤ n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ openUnitCube n) : projTwo n hn x ∈ openUnitCube 2 :=
  mem_openUnitCube_iff.2 fun i ↦ by
    rw [projTwo_apply]; exact mem_openUnitCube_iff.1 hx (Fin.castLE hn i)

/-- Continuity of `x ↦ embedTwo n hn (u (projTwo n hn x))` when `u` is continuous. -/
theorem continuous_cylExtend {n : ℕ} (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hu : Continuous u) :
    Continuous (fun x ↦ embedTwo n hn (u (projTwo n hn x))) :=
  (continuous_embedTwo n hn).comp (hu.comp (continuous_projTwo n hn))

private lemma sum_fin_eq_sum_fin_two {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ℝ)
    (hf : ∀ j : Fin n, 2 ≤ (j : ℕ) → f j = 0) :
    ∑ j : Fin n, f j = ∑ i : Fin 2, f (Fin.castLE hn i) := by
  change ∑ j : Fin n, f j = ∑ i : Fin 2, f (Fin.castLEEmb hn i)
  rw [← Finset.sum_map Finset.univ (Fin.castLEEmb hn)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
  exact hf j (not_lt.1 fun hlt ↦ hj (Finset.mem_map.2 ⟨⟨j, hlt⟩, Finset.mem_univ _, rfl⟩))

/-- Top-left block matrix embedding `Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin n) (Fin n) ℝ`
(`n ≥ 2`), padding rows and columns of index `≥ 2` by `0`. -/
def embedMatrixTwo (n : ℕ) (hn : 2 ≤ n) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ i : Fin 2, ∑ l : Fin 2, Matrix.single (Fin.castLE hn i) (Fin.castLE hn l) (A i l)

theorem embedMatrixTwo_def (n : ℕ) (hn : 2 ≤ n) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    embedMatrixTwo n hn A =
      ∑ i : Fin 2, ∑ l : Fin 2, Matrix.single (Fin.castLE hn i) (Fin.castLE hn l) (A i l) := by rfl

@[simp, grind =]
theorem embedMatrixTwo_apply (n : ℕ) (hn : 2 ≤ n) (A : Matrix (Fin 2) (Fin 2) ℝ) (j k : Fin n) :
    embedMatrixTwo n hn A j k =
      if hj : (j : ℕ) < 2 then if hk : (k : ℕ) < 2 then A ⟨j, hj⟩ ⟨k, hk⟩ else 0 else 0 := by
  simp only [embedMatrixTwo, Matrix.sum_apply]
  by_cases hj : (j : ℕ) < 2
  · have hj_eq : Fin.castLE hn ⟨j, hj⟩ = j := rfl
    rw [Finset.sum_eq_single ⟨j, hj⟩]
    · by_cases hk : (k : ℕ) < 2
      · have hk_eq : Fin.castLE hn ⟨k, hk⟩ = k := rfl
        rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp only [hj, hk, ↓reduceDIte, hj_eq, hk_eq, Matrix.single_apply_same]
        · intro l _ hl
          exact Matrix.single_apply_of_col_ne _ j
            (fun h ↦ hl (Fin.castLE_injective hn (h.trans hk_eq.symm))) (A ⟨j, hj⟩ l)
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · simp only [hj, hk, ↓reduceDIte]
        exact Finset.sum_eq_zero fun l _ ↦ Matrix.single_apply_of_col_ne _ j
          (fun h : Fin.castLE hn l = k ↦ hk ((congr_arg Fin.val h : (l : ℕ) = k) ▸ l.isLt))
          (A ⟨j, hj⟩ l)
    · intro i _ hi
      exact Finset.sum_eq_zero fun l _ ↦ Matrix.single_apply_of_row_ne
        (fun h ↦ hi (Fin.castLE_injective hn (h.trans hj_eq.symm))) _ k (A i l)
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · simp only [hj, ↓reduceDIte]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun l _ ↦ Matrix.single_apply_of_row_ne
      (fun h : Fin.castLE hn i = j ↦ hj ((congr_arg Fin.val h : (i : ℕ) = j) ▸ i.isLt)) _ k (A i l)

theorem embedMatrixTwo_apply_castLE (n : ℕ) (hn : 2 ≤ n) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (i l : Fin 2) :
    embedMatrixTwo n hn A (Fin.castLE hn i) (Fin.castLE hn l) = A i l := by
  simp [embedMatrixTwo_apply, i.isLt, l.isLt]

@[simp]
theorem embedMatrixTwo_zero (n : ℕ) (hn : 2 ≤ n) : embedMatrixTwo n hn 0 = 0 := by
  simp [embedMatrixTwo]

@[simp]
theorem embedMatrixTwo_transpose (n : ℕ) (hn : 2 ≤ n) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (embedMatrixTwo n hn A)ᵀ = embedMatrixTwo n hn Aᵀ := by
  simp only [embedMatrixTwo, Matrix.transpose_sum, Matrix.transpose_single, Matrix.transpose_apply]
  exact Finset.sum_comm

@[simp]
theorem embedMatrixTwo_isSymm (n : ℕ) (hn : 2 ≤ n) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (embedMatrixTwo n hn A).IsSymm ↔ A.IsSymm := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext i l
    simpa only [Matrix.transpose_apply, embedMatrixTwo_apply_castLE] using
      congr_fun (congr_fun h (Fin.castLE hn i)) (Fin.castLE hn l)
  · change (embedMatrixTwo n hn A)ᵀ = embedMatrixTwo n hn A
    rw [embedMatrixTwo_transpose, h.eq]

/-- Block-embedding a `2 × 2` matrix into `Matrix (Fin n) (Fin n) ℝ` preserves its Frobenius
norm. -/
@[simp]
theorem norm_embedMatrixTwo (n : ℕ) (hn : 2 ≤ n) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖embedMatrixTwo n hn A‖ = ‖A‖ := by
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]; congr 1
  refine (sum_fin_eq_sum_fin_two hn
    (fun j ↦ ∑ k : Fin n, ‖embedMatrixTwo n hn A j k‖ ^ (2 : ℝ)) fun j hj ↦ ?_).trans ?_
  · exact Finset.sum_eq_zero fun k _ ↦ by simp [embedMatrixTwo_apply, not_lt.2 hj]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine (sum_fin_eq_sum_fin_two hn
      (fun k ↦ ‖embedMatrixTwo n hn A (Fin.castLE hn i) k‖ ^ (2 : ℝ)) fun k hk ↦ ?_).trans ?_
    · simp [embedMatrixTwo_apply, i.isLt, not_lt.2 hk]
    · simp only [embedMatrixTwo_apply_castLE]

private lemma continuous_embedMatrixTwo (n : ℕ) (hn : 2 ≤ n) :
    Continuous (embedMatrixTwo n hn) := by
  have hterm (i l : Fin 2) : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦
      Matrix.single (Fin.castLE hn i) (Fin.castLE hn l) (A i l)) := by
    simpa [Function.comp_def] using
      (VectorMeasure.singleMatrixCLM (Fin.castLE hn i) (Fin.castLE hn l)).continuous.comp
        (VectorMeasure.matrixEntryCLM i l).continuous
  have heq : embedMatrixTwo n hn = fun A ↦
      (Matrix.single (Fin.castLE hn 0) (Fin.castLE hn 0) (A 0 0) +
        Matrix.single (Fin.castLE hn 0) (Fin.castLE hn 1) (A 0 1)) +
      (Matrix.single (Fin.castLE hn 1) (Fin.castLE hn 0) (A 1 0) +
        Matrix.single (Fin.castLE hn 1) (Fin.castLE hn 1) (A 1 1)) := by
    funext A; simp [embedMatrixTwo, Fin.sum_univ_two]
  rw [heq]; exact ((hterm 0 0).add (hterm 0 1)).add ((hterm 1 0).add (hterm 1 1))

private def splitTwoIdx {n : ℕ} (hn : 2 ≤ n) : Fin 2 ⊕ Fin (n - 2) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))

private noncomputable def splitTwoCLE {n : ℕ} (hn : 2 ≤ n) :
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin (n - 2))) ≃L[ℝ]
      EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin 2) (κ := Fin (n - 2))).symm.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (splitTwoIdx hn)).toContinuousLinearEquiv

private lemma splitTwoIdx_inl {n : ℕ} (hn : 2 ≤ n) (i : Fin 2) :
    splitTwoIdx hn (.inl i) = Fin.castLE hn i := by ext; simp [splitTwoIdx]

private lemma splitTwoCLE_symm_fst {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    ((splitTwoCLE hn).symm x).1 = projTwo n hn x := by
  ext i; simp [splitTwoCLE, Equiv.piCongrLeft', splitTwoIdx_inl]

private lemma splitTwoCLE_symm_snd_apply {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n))
    (l : Fin (n - 2)) :
    ((splitTwoCLE hn).symm x).2 l = x (splitTwoIdx hn (.inr l)) := by
  simp [splitTwoCLE, Equiv.piCongrLeft']

private lemma projTwo_splitTwoCLE {n : ℕ} (hn : 2 ≤ n)
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin (n - 2))) :
    projTwo n hn (splitTwoCLE hn p) = p.1 := by
  rw [← splitTwoCLE_symm_fst hn, ContinuousLinearEquiv.symm_apply_apply]

private lemma splitTwoCLE_single_inl {n : ℕ} (hn : 2 ≤ n) (i : Fin 2) :
    splitTwoCLE hn (EuclideanSpace.single i 1, 0) =
      EuclideanSpace.single (Fin.castLE hn i) 1 := by
  apply (splitTwoCLE hn).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]; ext q
  · rw [splitTwoCLE_symm_fst, projTwo_apply]; simp [(Fin.castLE_injective hn).eq_iff]
  · rw [splitTwoCLE_symm_snd_apply]
    have hne : splitTwoIdx hn (.inr q) ≠ Fin.castLE hn i := by
      intro h; have hv := congr_arg Fin.val h; simp [splitTwoIdx] at hv; omega
    simp [hne]

private lemma splitTwoCLE_single_inr {n : ℕ} (hn : 2 ≤ n) {m : Fin n} (hm : 2 ≤ (m : ℕ)) :
    splitTwoCLE hn (0, EuclideanSpace.single ⟨(m : ℕ) - 2, by omega⟩ 1) =
      EuclideanSpace.single m 1 := by
  let l : Fin (n - 2) := ⟨(m : ℕ) - 2, by omega⟩
  change splitTwoCLE hn (0, EuclideanSpace.single l 1) = EuclideanSpace.single m 1
  apply (splitTwoCLE hn).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]; ext q
  · rw [splitTwoCLE_symm_fst, projTwo_apply]
    have hne : Fin.castLE hn q ≠ m := by
      intro h; have hv := congr_arg Fin.val h; simp at hv; omega
    simp [hne]
  · rw [splitTwoCLE_symm_snd_apply]
    have hm_eq : m = splitTwoIdx hn (.inr l) := by ext; simp [splitTwoIdx, l]; omega
    rw [hm_eq]; simp [(splitTwoIdx hn).injective.eq_iff]

private lemma splitTwoCLE_mem_openUnitCube_iff {n : ℕ} (hn : 2 ≤ n)
    {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin (n - 2))} :
    splitTwoCLE hn p ∈ openUnitCube n ↔
      p.1 ∈ openUnitCube 2 ∧ p.2 ∈ openUnitCube (n - 2) := by
  simp only [mem_openUnitCube_iff]; constructor
  · intro h; refine ⟨fun i ↦ ?_, fun l ↦ ?_⟩
    · rw [← projTwo_splitTwoCLE hn p, projTwo_apply]; exact h (Fin.castLE hn i)
    · have h2 := splitTwoCLE_symm_snd_apply hn (splitTwoCLE hn p) l
      rw [ContinuousLinearEquiv.symm_apply_apply] at h2
      simpa [← h2] using h (splitTwoIdx hn (.inr l))
  · rintro ⟨h1, h2⟩ j; rcases (splitTwoIdx hn).surjective j with ⟨i | l, rfl⟩
    · rw [splitTwoIdx_inl, ← projTwo_apply n hn, projTwo_splitTwoCLE]; exact h1 i
    · have hsnd := splitTwoCLE_symm_snd_apply hn (splitTwoCLE hn p) l
      rw [ContinuousLinearEquiv.symm_apply_apply] at hsnd; simpa [hsnd] using h2 l

private lemma measurePreserving_splitTwoCLE {n : ℕ} (hn : 2 ≤ n) :
    MeasurePreserving (splitTwoCLE hn) (volume.prod volume) volume :=
  ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (splitTwoIdx hn)).measurePreserving.comp
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin 2 ⊕ Fin (n - 2) ↦ ℝ)).symm.measurePreserving).comp
    (WithLp.volume_preserving_toLp
      (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin (n - 2))))

private noncomputable def openUnitCubeSplitHomeo {n : ℕ} (hn : 2 ≤ n) :
    (openUnitCube 2 × openUnitCube (n - 2)) ≃ₜ openUnitCube n where
  toFun p := ⟨splitTwoCLE hn (p.1.1, p.2.1),
    (splitTwoCLE_mem_openUnitCube_iff hn).2 ⟨p.1.2, p.2.2⟩⟩
  invFun x :=
    have hx : ((splitTwoCLE hn).symm x.1).1 ∈ openUnitCube 2 ∧
        ((splitTwoCLE hn).symm x.1).2 ∈ openUnitCube (n - 2) :=
      (splitTwoCLE_mem_openUnitCube_iff hn).1 (by simp [x.2])
    (⟨((splitTwoCLE hn).symm x.1).1, hx.1⟩, ⟨((splitTwoCLE hn).symm x.1).2, hx.2⟩)
  left_inv p := by
    ext : 1 <;> refine Subtype.ext ?_
    · exact congr_arg Prod.fst ((splitTwoCLE hn).symm_apply_apply (p.1.1, p.2.1))
    · exact congr_arg Prod.snd ((splitTwoCLE hn).symm_apply_apply (p.1.1, p.2.1))
  right_inv x := Subtype.ext ((splitTwoCLE hn).apply_symm_apply x.1)
  continuous_toFun :=
    Continuous.subtype_mk
      ((splitTwoCLE hn).continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))) _
  continuous_invFun :=
    (Continuous.subtype_mk
      (continuous_fst.comp ((splitTwoCLE hn).symm.continuous.comp continuous_subtype_val))
      _).prodMk
      (Continuous.subtype_mk
        (continuous_snd.comp ((splitTwoCLE hn).symm.continuous.comp continuous_subtype_val)) _)

@[simp]
private lemma openUnitCubeSplitHomeo_coe {n : ℕ} (hn : 2 ≤ n)
    (p : openUnitCube 2 × openUnitCube (n - 2)) :
    (openUnitCubeSplitHomeo hn p : EuclideanSpace ℝ (Fin n)) =
      splitTwoCLE hn (p.1.1, p.2.1) := rfl

private lemma projTwo_openUnitCubeSplitHomeo {n : ℕ} (hn : 2 ≤ n)
    (p : openUnitCube 2 × openUnitCube (n - 2)) :
    (⟨projTwo n hn (openUnitCubeSplitHomeo hn p).1,
        projTwo_mem_openUnitCube hn (openUnitCubeSplitHomeo hn p).2⟩ : openUnitCube 2) = p.1 :=
  Subtype.ext (projTwo_splitTwoCLE hn (p.1.1, p.2.1))

/-- Cylindrical product measure `μ ⊗ (L^{n - 2} ↾ (0, 1)^{n - 2})` on `openUnitCube n` (`n ≥ 2`). -/
noncomputable def cylMeasure (n : ℕ) (hn : 2 ≤ n) (μ : Measure (openUnitCube 2)) :
    Measure (openUnitCube n) :=
  (μ.prod (volume.comap Subtype.val)).map (openUnitCubeSplitHomeo hn)

private lemma cylMeasure_eq_map (n : ℕ) (hn : 2 ≤ n) (μ : Measure (openUnitCube 2)) :
    cylMeasure n hn μ =
      (μ.prod (volume.comap (Subtype.val : openUnitCube (n - 2) → _))).map
        (openUnitCubeSplitHomeo hn) := rfl

/-- The cylindrical extension of a finite measure on `openUnitCube 2` is finite. -/
instance isFiniteMeasure_cylMeasure (n : ℕ) (hn : 2 ≤ n) (μ : Measure (openUnitCube 2))
    [IsFiniteMeasure μ] : IsFiniteMeasure (cylMeasure n hn μ) :=
  Measure.isFiniteMeasure_map _ _

/-- The cylindrical extension of a probability measure on `openUnitCube 2` is a probability
measure. -/
instance isProbabilityMeasure_cylMeasure (n : ℕ) (hn : 2 ≤ n) (μ : Measure (openUnitCube 2))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (cylMeasure n hn μ) :=
  (Measure.isProbabilityMeasure_map_iff (openUnitCubeSplitHomeo hn).continuous.aemeasurable).2
    inferInstance

/-- The cylindrical measure over `F ⊆ (0, 1)²` recovers `μ F`. -/
theorem cylMeasure_preimage_projTwo (n : ℕ) (hn : 2 ≤ n) (μ : Measure (openUnitCube 2))
    {F : Set (openUnitCube 2)} (hF : MeasurableSet F) :
    cylMeasure n hn μ {x : openUnitCube n |
        ⟨projTwo n hn x.1, projTwo_mem_openUnitCube hn x.2⟩ ∈ F} = μ F := by
  let pr : openUnitCube n → openUnitCube 2 :=
    fun x ↦ ⟨projTwo n hn x.1, projTwo_mem_openUnitCube hn x.2⟩
  have hm : Measurable pr :=
    (Continuous.subtype_mk ((continuous_projTwo n hn).comp continuous_subtype_val) _).measurable
  change cylMeasure n hn μ (pr ⁻¹' F) = μ F
  rw [cylMeasure_eq_map,
    Measure.map_apply (openUnitCubeSplitHomeo hn).continuous.measurable (hm hF)]
  have hpre : (openUnitCubeSplitHomeo hn) ⁻¹' (pr ⁻¹' F) = F ×ˢ Set.univ := by
    ext p
    simp only [Set.mem_preimage, pr, projTwo_openUnitCubeSplitHomeo, Set.mem_prod, Set.mem_univ,
      and_true]
  rw [hpre, Measure.prod_prod, measure_univ, mul_one]

private lemma integrable_opens_comap_iff {α E : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α} (Ω : Opens α) {f : α → E} :
    Integrable (fun x : Ω ↦ f x.1) (μ.comap Subtype.val) ↔ IntegrableOn f Ω μ := by
  change Integrable (fun x : (Ω : Set α) ↦ f x.1) (μ.comap Subtype.val) ↔ IntegrableOn f Ω μ
  rw [IntegrableOn, ← map_comap_subtype_coe Ω.isOpen.measurableSet,
    (MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet).integrable_map_iff]; rfl

private lemma map_comap_opens_coe {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] (Ω : Opens α) (μ : Measure α) :
    (μ.comap (Subtype.val : Ω → α)).map (Subtype.val : Ω → α) = μ.restrict Ω :=
  map_comap_subtype_coe Ω.isOpen.measurableSet μ

private lemma integral_opens_comap {α E : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Opens α) (f : α → E) {μ : Measure α} :
    ∫ x : Ω, f x.1 ∂(μ.comap Subtype.val) = ∫ x in Ω, f x ∂μ :=
  integral_subtype_comap Ω.isOpen.measurableSet f

/-- Extending restricted Lebesgue measure on `(0, 1)²` via `cylMeasure` produces restricted
Lebesgue measure on `(0, 1)ⁿ`. -/
theorem cylMeasure_volume_comap (n : ℕ) (hn : 2 ≤ n) :
    cylMeasure n hn (volume.comap Subtype.val) = volume.comap Subtype.val := by
  have hcoe_n : MeasurableEmbedding (Subtype.val : openUnitCube n → EuclideanSpace ℝ (Fin n)) :=
    MeasurableEmbedding.subtype_coe (openUnitCube n).isOpen.measurableSet
  have hcoe_2 : MeasurableEmbedding (Subtype.val : openUnitCube 2 → EuclideanSpace ℝ (Fin 2)) :=
    MeasurableEmbedding.subtype_coe (openUnitCube 2).isOpen.measurableSet
  have hcoe_r : MeasurableEmbedding
      (Subtype.val : openUnitCube (n - 2) → EuclideanSpace ℝ (Fin (n - 2))) :=
    MeasurableEmbedding.subtype_coe (openUnitCube (n - 2)).isOpen.measurableSet
  refine hcoe_n.map_injective ?_
  rw [map_comap_opens_coe (openUnitCube n) volume, cylMeasure_eq_map,
    Measure.map_map hcoe_n.measurable (openUnitCubeSplitHomeo hn).continuous.measurable]
  have hcomp : (Subtype.val : openUnitCube n → EuclideanSpace ℝ (Fin n)) ∘
      openUnitCubeSplitHomeo hn = splitTwoCLE hn ∘ Prod.map Subtype.val Subtype.val := rfl
  rw [hcomp, ← Measure.map_map (splitTwoCLE hn).continuous.measurable
      (hcoe_2.measurable.prodMap hcoe_r.measurable),
    ← Measure.map_prod_map _ _ hcoe_2.measurable hcoe_r.measurable,
    map_comap_opens_coe (openUnitCube 2) volume,
    map_comap_opens_coe (openUnitCube (n - 2)) volume,
    Measure.prod_restrict]
  have himg : ((openUnitCube 2 : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ
      (openUnitCube (n - 2) : Set (EuclideanSpace ℝ (Fin (n - 2))))) =
      (splitTwoCLE hn) ⁻¹' (openUnitCube n : Set (EuclideanSpace ℝ (Fin n))) := by
    ext p; exact (splitTwoCLE_mem_openUnitCube_iff hn).symm
  rw [himg, ← Measure.restrict_map (splitTwoCLE hn).continuous.measurable
      (openUnitCube n).isOpen.measurableSet, (measurePreserving_splitTwoCLE hn).map_eq]

private lemma integrable_openUnitCube_split_iff {E : Type*} [TopologicalSpace E]
    [ENormedAddCommMonoid E] {n : ℕ} (hn : 2 ≤ n) {f : openUnitCube n → E} :
    Integrable f (volume.comap Subtype.val) ↔
      Integrable (f ∘ openUnitCubeSplitHomeo hn)
        ((volume.comap Subtype.val).prod (volume.comap Subtype.val)) := by
  rw [← cylMeasure_volume_comap n hn, cylMeasure_eq_map,
    (openUnitCubeSplitHomeo hn).isClosedEmbedding.measurableEmbedding.integrable_map_iff]

private lemma integral_openUnitCube_split {n : ℕ} (hn : 2 ≤ n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ x in openUnitCube n, f x =
      ∫ p : openUnitCube 2 × openUnitCube (n - 2), f (splitTwoCLE hn (p.1.1, p.2.1))
        ∂((volume.comap Subtype.val).prod (volume.comap Subtype.val)) := by
  rw [← integral_opens_comap (openUnitCube n) f,
    ← cylMeasure_volume_comap n hn, cylMeasure_eq_map,
    (openUnitCubeSplitHomeo hn).isClosedEmbedding.measurableEmbedding.integral_map]
  rfl

private lemma matrixEntry_add_withDensityᵥ {α : Type*} [MeasurableSpace α] {N m : ℕ}
    {ν₁ ν₂ : Measure α} {f₁ : α → Matrix (Fin N) (Fin m) ℝ} {f₂ : α → Matrix (Fin N) (Fin m) ℝ}
    (hf₁ : Integrable f₁ ν₁) (hf₂ : Integrable f₂ ν₂) (k : Fin N) (j : Fin m) :
    ((ν₁.withDensityᵥ f₁ + ν₂.withDensityᵥ f₂ :
        VectorMeasure α (Matrix (Fin N) (Fin m) ℝ))).matrixEntry k j =
      ν₁.withDensityᵥ (fun x ↦ f₁ x k j) + ν₂.withDensityᵥ (fun x ↦ f₂ x k j) := by
  let μ₁ : VectorMeasure α (Matrix (Fin N) (Fin m) ℝ) := ν₁.withDensityᵥ f₁
  let μ₂ : VectorMeasure α (Matrix (Fin N) (Fin m) ℝ) := ν₂.withDensityᵥ f₂
  have h12 : (ν₁.withDensityᵥ f₁ + ν₂.withDensityᵥ f₂ :
      VectorMeasure α (Matrix (Fin N) (Fin m) ℝ)) = μ₁ + μ₂ := by ext s hs; rfl
  rw [h12, VectorMeasure.matrixEntry_add, VectorMeasure.matrixEntry_withDensityᵥ hf₁ k j,
    VectorMeasure.matrixEntry_withDensityᵥ hf₂ k j]

private noncomputable def sliceRightTestFunction {n : ℕ} (hn : 2 ≤ n)
    (φ : 𝓓(openUnitCube n, ℝ)) (y : openUnitCube 2) : 𝓓(openUnitCube (n - 2), ℝ) := by
  let ins : EuclideanSpace ℝ (Fin (n - 2)) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ splitTwoCLE hn (y.1, z)
  have hins_smooth : ContDiff ℝ (⊤ : ℕ∞) ins :=
    (splitTwoCLE hn).contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hprod : Topology.IsClosedEmbedding (Prod.mk y.1 : EuclideanSpace ℝ (Fin (n - 2)) → _) :=
    { toIsEmbedding := isEmbedding_prodMkRight y.1
      isClosed_range := by
        have hrng : Set.range (Prod.mk y.1 : EuclideanSpace ℝ (Fin (n - 2)) → _) =
            ({y.1} : Set _) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin (n - 2)))) := by
          ext ⟨a, b⟩; simp [eq_comm]
        rw [hrng]; exact isClosed_singleton.prod isClosed_univ }
  refine ⟨φ ∘ ins, φ.contDiff.comp hins_smooth, φ.hasCompactSupport.comp_isClosedEmbedding
    ((splitTwoCLE hn).toHomeomorph.isClosedEmbedding.comp hprod), fun z hz ↦ ?_⟩
  exact ((splitTwoCLE_mem_openUnitCube_iff hn).1
    (φ.tsupport_subset (tsupport_comp_subset_preimage (⇑φ) hins_smooth.continuous hz))).2

private noncomputable def sliceLeftTestFunction {n : ℕ} (hn : 2 ≤ n)
    (φ : 𝓓(openUnitCube n, ℝ)) (z : openUnitCube (n - 2)) : 𝓓(openUnitCube 2, ℝ) := by
  let ins : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ splitTwoCLE hn (y, z.1)
  have hins_smooth : ContDiff ℝ (⊤ : ℕ∞) ins :=
    (splitTwoCLE hn).contDiff.comp (contDiff_id.prodMk contDiff_const)
  have hprod : Topology.IsClosedEmbedding (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y, z.1)) :=
    { toIsEmbedding := isEmbedding_prodMkLeft z.1
      isClosed_range := by
        have hrng : Set.range (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y, z.1)) =
            (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ ({z.1} : Set _) := by
          ext ⟨a, b⟩; simp [eq_comm]
        rw [hrng]; exact isClosed_univ.prod isClosed_singleton }
  refine ⟨φ ∘ ins, φ.contDiff.comp hins_smooth, φ.hasCompactSupport.comp_isClosedEmbedding
    ((splitTwoCLE hn).toHomeomorph.isClosedEmbedding.comp hprod), fun y hy ↦ ?_⟩
  exact ((splitTwoCLE_mem_openUnitCube_iff hn).1
    (φ.tsupport_subset (tsupport_comp_subset_preimage (⇑φ) hins_smooth.continuous hy))).1

private lemma integral_cylExtend_coord_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu_ext : IntegrableOn (fun x ↦ embedTwo n hn (u (projTwo n hn x))) (openUnitCube n) volume)
    (φ : 𝓓(openUnitCube n, ℝ)) {a b : Fin n} (hab : ¬ ((a : ℕ) < 2 ∧ (b : ℕ) < 2)) :
    ∫ x in openUnitCube n, embedTwo n hn (u (projTwo n hn x)) a *
        lineDeriv ℝ (⇑φ) x (EuclideanSpace.single b 1) = 0 := by
  by_cases ha : (a : ℕ) < 2
  · have hb : 2 ≤ (b : ℕ) := not_lt.1 fun hlt ↦ hab ⟨ha, hlt⟩
    let i : Fin 2 := ⟨a, ha⟩
    simp_rw [show ∀ x, embedTwo n hn (u (projTwo n hn x)) a *
        lineDeriv ℝ (⇑φ) x (EuclideanSpace.single b 1) =
        u (projTwo n hn x) i * lineDeriv ℝ (⇑φ) x (EuclideanSpace.single b 1)
      from fun x ↦ by simp [ha, i]]
    have hprod_int : Integrable (fun p : openUnitCube 2 × openUnitCube (n - 2) ↦
        u p.1.1 i * lineDeriv ℝ (⇑φ) (splitTwoCLE hn (p.1.1, p.2.1))
          (EuclideanSpace.single b 1))
        ((volume.comap Subtype.val).prod (volume.comap Subtype.val)) := by
      have hsub := (integrable_openUnitCube_split_iff hn).1
        ((integrableOn_iff_comap_subtypeVal (openUnitCube n).isOpen.measurableSet).mp
          (integrableOn_coord_mul_lineDeriv hu_ext φ (Fin.castLE hn i) (EuclideanSpace.single b 1)))
      exact hsub.congr (Filter.Eventually.of_forall fun p ↦ by
        simp only [Function.comp_apply, openUnitCubeSplitHomeo_coe, embedTwo_apply_castLE,
          projTwo_splitTwoCLE])
    have hcongr :
        (∫ p : openUnitCube 2 × openUnitCube (n - 2),
          u (projTwo n hn (splitTwoCLE hn (p.1.1, p.2.1))) i *
            lineDeriv ℝ (⇑φ) (splitTwoCLE hn (p.1.1, p.2.1)) (EuclideanSpace.single b 1)
          ∂((volume.comap Subtype.val).prod (volume.comap Subtype.val))) =
        ∫ p : openUnitCube 2 × openUnitCube (n - 2),
          u p.1.1 i * lineDeriv ℝ (⇑φ) (splitTwoCLE hn (p.1.1, p.2.1)) (EuclideanSpace.single b 1)
          ∂((volume.comap Subtype.val).prod (volume.comap Subtype.val)) :=
      integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
        dsimp only; rw [projTwo_splitTwoCLE])
    rw [integral_openUnitCube_split hn, hcongr, integral_prod _ hprod_int]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [Pi.zero_apply]; rw [integral_const_mul]
    let φy : 𝓓(openUnitCube (n - 2), ℝ) := sliceRightTestFunction hn φ y
    let vr : EuclideanSpace ℝ (Fin (n - 2)) := EuclideanSpace.single ⟨(b : ℕ) - 2, by omega⟩ 1
    let Lr : EuclideanSpace ℝ (Fin (n - 2)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (splitTwoCLE hn).toContinuousLinearMap.comp (.inr ℝ _ _)
    have hdir : ∀ z : EuclideanSpace ℝ (Fin (n - 2)),
        lineDeriv ℝ (⇑φ) (splitTwoCLE hn (y.1, z)) (EuclideanSpace.single b 1) =
          lineDeriv ℝ (⇑φy) z vr := fun z ↦ by
      have hdf : HasFDerivAt (fun w ↦ splitTwoCLE hn (y.1, w)) Lr z := by
        convert (hasFDerivAt_const (𝕜 := ℝ) (splitTwoCLE hn (y.1, 0)) z).add Lr.hasFDerivAt using 1
        · funext w
          simp only [Pi.add_apply, Lr, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.inr_apply, ContinuousLinearEquiv.coe_coe, ← map_add,
            Prod.mk_add_mk, add_zero, zero_add]
        · simp
      have hLr : Lr vr = EuclideanSpace.single b 1 := splitTwoCLE_single_inr hn hb
      change lineDeriv ℝ (⇑φ) (splitTwoCLE hn (y.1, z)) (EuclideanSpace.single b 1) =
        lineDeriv ℝ (⇑φ ∘ fun w ↦ splitTwoCLE hn (y.1, w)) z vr
      rw [← hLr]
      exact (lineDeriv_testFunction_comp_eq φ (v := vr) hdf).symm
    have hinner : ∫ z : openUnitCube (n - 2),
        lineDeriv ℝ (⇑φ) (splitTwoCLE hn (y.1, z.1)) (EuclideanSpace.single b 1)
          ∂(volume.comap Subtype.val) = 0 := by
      simp_rw [hdir]
      rw [integral_opens_comap (openUnitCube (n - 2)) (fun w ↦ lineDeriv ℝ (⇑φy) w vr),
        setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦
          TauCeti.lineDeriv_of_notMem_tsupport (fun hm ↦ hz (φy.tsupport_subset hm)) vr]
      exact TestFunction.integral_lineDeriv_eq_zero φy vr
    rw [hinner, mul_zero]
  · exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ by simp [ha])

private lemma integral_cylExtend_slice_eq {n : ℕ} (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {H : openUnitCube 2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hH : Integrable H (volume.comap Subtype.val))
    (μ : Measure (openUnitCube 2)) [IsFiniteMeasure μ] (P : Matrix (Fin 2) (Fin 2) ℝ)
    (hu : HasSymmDeriv (openUnitCube 2) u
      ((volume.comap Subtype.val).withDensityᵥ H + μ.withDensityᵥ (fun _ ↦ P)))
    (φ : 𝓓(openUnitCube n, ℝ)) (j' k' : Fin 2) (z : openUnitCube (n - 2)) :
    (1 / 2 : ℝ) * ∫ y : openUnitCube 2,
        (u y.1 j' * lineDeriv ℝ (⇑φ) (splitTwoCLE hn (y.1, z.1))
            (EuclideanSpace.single (Fin.castLE hn k') 1) +
          u y.1 k' * lineDeriv ℝ (⇑φ) (splitTwoCLE hn (y.1, z.1))
            (EuclideanSpace.single (Fin.castLE hn j') 1))
        ∂(volume.comap Subtype.val) =
      -((∫ y : openUnitCube 2, φ (splitTwoCLE hn (y.1, z.1)) * H y j' k'
            ∂(volume.comap Subtype.val)) +
        (∫ y : openUnitCube 2, φ (splitTwoCLE hn (y.1, z.1)) * P j' k' ∂μ)) := by
  let φz : 𝓓(openUnitCube 2, ℝ) := sliceLeftTestFunction hn φ z
  let Ll : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (splitTwoCLE hn).toContinuousLinearMap.comp (.inl ℝ _ _)
  have hdir : ∀ (y : EuclideanSpace ℝ (Fin 2)) (l : Fin 2),
      lineDeriv ℝ (⇑φ) (splitTwoCLE hn (y, z.1)) (EuclideanSpace.single (Fin.castLE hn l) 1) =
        lineDeriv ℝ (⇑φz) y (EuclideanSpace.single l 1) := fun y l ↦ by
    have hdf : HasFDerivAt (fun w ↦ splitTwoCLE hn (w, z.1)) Ll y := by
      convert Ll.hasFDerivAt.add
        (hasFDerivAt_const (𝕜 := ℝ) (splitTwoCLE hn (0, z.1)) y) using 1
      · funext w
        simp only [Pi.add_apply, Ll, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.inl_apply, ContinuousLinearEquiv.coe_coe, ← map_add,
          Prod.mk_add_mk, add_zero, zero_add]
      · simp
    have hLl : Ll (EuclideanSpace.single l 1) = EuclideanSpace.single (Fin.castLE hn l) 1 :=
      splitTwoCLE_single_inl hn l
    change lineDeriv ℝ (⇑φ) (splitTwoCLE hn (y, z.1)) (EuclideanSpace.single (Fin.castLE hn l) 1) =
      lineDeriv ℝ (⇑φ ∘ fun w ↦ splitTwoCLE hn (w, z.1)) y (EuclideanSpace.single l 1)
    rw [← hLl]
    exact (lineDeriv_testFunction_comp_eq φ (v := EuclideanSpace.single l 1) hdf).symm
  have hint_eq : ∫ y : openUnitCube 2,
        (u y.1 j' * lineDeriv ℝ (⇑φ) (splitTwoCLE hn (y.1, z.1))
            (EuclideanSpace.single (Fin.castLE hn k') 1) +
          u y.1 k' * lineDeriv ℝ (⇑φ) (splitTwoCLE hn (y.1, z.1))
            (EuclideanSpace.single (Fin.castLE hn j') 1)) ∂(volume.comap Subtype.val) =
      ∫ y in openUnitCube 2, (u y j' * lineDeriv ℝ (⇑φz) y (EuclideanSpace.single k' 1) +
        u y k' * lineDeriv ℝ (⇑φz) y (EuclideanSpace.single j' 1)) := by
    rw [← integral_opens_comap (openUnitCube 2)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
      dsimp only; rw [hdir y.1 k', hdir y.1 j'])
  have hHjk : Integrable (fun x : openUnitCube 2 ↦ H x j' k') (volume.comap Subtype.val) :=
    ((VectorMeasure.matrixEntryCLM j' k').integrable_comp hH).congr
      (.of_forall fun _ ↦ VectorMeasure.matrixEntryCLM_apply j' k' _)
  rw [hint_eq, (hasSymmDeriv_iff_testFunction.1 hu).2.2 φz j' k',
    matrixEntry_add_withDensityᵥ hH (integrable_const P) j' k',
    VectorMeasure.integral_add_vectorMeasure
      (integrable_testFunction_signed _ φz) (integrable_testFunction_signed _ φz),
    VectorMeasure.integral_mul_withDensityᵥ hHjk,
    VectorMeasure.integral_mul_withDensityᵥ (integrable_const (P j' k'))]; rfl

/-- Cylindrical extension of bounded-deformation strains from `(0, 1)²` to `(0, 1)ⁿ`: if `u` on
`(0, 1)²` has symmetric distributional derivative `H · ℒ² + P · μ`, then its cylindrical extension
to `(0, 1)ⁿ` has symmetric distributional derivative
`(embedMatrixTwo ∘ H ∘ projTwo) · ℒⁿ + embedMatrixTwo P · cylMeasure n hn μ`. -/
theorem hasSymmDeriv_cylExtend {n : ℕ} (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {H : openUnitCube 2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hH : Integrable H (volume.comap Subtype.val))
    (μ : Measure (openUnitCube 2)) [IsFiniteMeasure μ]
    (P : Matrix (Fin 2) (Fin 2) ℝ)
    (hu : HasSymmDeriv (openUnitCube 2) u
      ((volume.comap Subtype.val).withDensityᵥ H + μ.withDensityᵥ (fun _ ↦ P))) :
    HasSymmDeriv (openUnitCube n) (fun x ↦ embedTwo n hn (u (projTwo n hn x)))
      ((volume.comap Subtype.val).withDensityᵥ
          (fun x : openUnitCube n ↦
            embedMatrixTwo n hn (H ⟨projTwo n hn x.1, projTwo_mem_openUnitCube hn x.2⟩)) +
        (cylMeasure n hn μ).withDensityᵥ (fun _ ↦ embedMatrixTwo n hn P)) := by
  obtain ⟨hu_int_on, -, _⟩ := hasSymmDeriv_iff_testFunction.1 hu
  let ν2 : Measure (openUnitCube 2) := volume.comap Subtype.val
  let νr : Measure (openUnitCube (n - 2)) := volume.comap Subtype.val
  have hemb : MeasurableEmbedding (openUnitCubeSplitHomeo hn) :=
    (openUnitCubeSplitHomeo hn).isClosedEmbedding.measurableEmbedding
  have hu_int2 : Integrable (fun y : openUnitCube 2 ↦ u y.1) ν2 :=
    (integrable_opens_comap_iff (openUnitCube 2)).2 hu_int_on
  have hu_ext_int : IntegrableOn (fun x ↦ embedTwo n hn (u (projTwo n hn x)))
      (openUnitCube n) volume := by
    rw [← integrable_opens_comap_iff (openUnitCube n), integrable_openUnitCube_split_iff hn]
    have hcomp : ((fun x : openUnitCube n ↦ embedTwo n hn (u (projTwo n hn x.1))) ∘
        openUnitCubeSplitHomeo hn) =
        fun p : openUnitCube 2 × openUnitCube (n - 2) ↦ embedTwo n hn (u p.1.1) := by
      ext p j; simp [projTwo_splitTwoCLE]
    rw [hcomp]
    exact (hu_int2.norm.mono' ((continuous_embedTwo n hn).comp_aestronglyMeasurable hu_int2.1)
      (Filter.Eventually.of_forall fun _ ↦ (norm_embedTwo n hn _).le)).comp_fst νr
  let Hext : openUnitCube n → Matrix (Fin n) (Fin n) ℝ := fun x ↦
    embedMatrixTwo n hn (H ⟨projTwo n hn x.1, projTwo_mem_openUnitCube hn x.2⟩)
  have hHext_int : Integrable Hext (volume.comap Subtype.val) := by
    rw [integrable_openUnitCube_split_iff hn]
    have hcomp : Hext ∘ openUnitCubeSplitHomeo hn =
        fun p : openUnitCube 2 × openUnitCube (n - 2) ↦ embedMatrixTwo n hn (H p.1) := by
      funext p; simp only [Function.comp_apply, Hext, projTwo_openUnitCubeSplitHomeo]
    rw [hcomp]
    exact (hH.norm.mono' ((continuous_embedMatrixTwo n hn).comp_aestronglyMeasurable hH.1)
      (Filter.Eventually.of_forall fun y ↦ (norm_embedMatrixTwo n hn (H y)).le)).comp_fst νr
  refine hasSymmDeriv_of_forall_testFunction hu_ext_int fun φ j k ↦ ?_
  rw [matrixEntry_add_withDensityᵥ hHext_int (integrable_const (embedMatrixTwo n hn P)) j k]
  by_cases hjk : (j : ℕ) < 2 ∧ (k : ℕ) < 2
  · rcases hjk with ⟨hj, hk⟩
    let j' : Fin 2 := ⟨j, hj⟩; let k' : Fin 2 := ⟨k, hk⟩
    have hj_eq : Fin.castLE hn j' = j := rfl
    have hk_eq : Fin.castLE hn k' = k := rfl
    have hprod_int : Integrable (fun p : openUnitCube 2 × openUnitCube (n - 2) ↦
        u p.1.1 j' * lineDeriv ℝ (⇑φ) (splitTwoCLE hn (p.1.1, p.2.1))
            (EuclideanSpace.single (Fin.castLE hn k') 1) +
          u p.1.1 k' * lineDeriv ℝ (⇑φ) (splitTwoCLE hn (p.1.1, p.2.1))
            (EuclideanSpace.single (Fin.castLE hn j') 1)) (ν2.prod νr) := by
      have hon := (integrableOn_coord_mul_lineDeriv hu_ext_int φ j (EuclideanSpace.single k 1)).add
        (integrableOn_coord_mul_lineDeriv hu_ext_int φ k (EuclideanSpace.single j 1))
      have hsub := (integrable_openUnitCube_split_iff hn).1
        ((integrable_opens_comap_iff (openUnitCube n)).2 hon)
      exact hsub.congr (Filter.Eventually.of_forall fun p ↦ by
        simp [Function.comp_apply, hj, hk, projTwo_splitTwoCLE, j', k', hj_eq, hk_eq])
    have hlhs_fub :
        ∫ x in openUnitCube n,
          (embedTwo n hn (u (projTwo n hn x)) j * lineDeriv ℝ (⇑φ) x (EuclideanSpace.single k 1) +
            embedTwo n hn (u (projTwo n hn x)) k *
              lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j 1)) =
        ∫ z : openUnitCube (n - 2),
          (∫ y : openUnitCube 2,
            (u y.1 j' * lineDeriv ℝ (⇑φ) (splitTwoCLE hn (y.1, z.1))
                 (EuclideanSpace.single (Fin.castLE hn k') 1) +
              u y.1 k' * lineDeriv ℝ (⇑φ) (splitTwoCLE hn (y.1, z.1))
                (EuclideanSpace.single (Fin.castLE hn j') 1)) ∂ν2) ∂νr := by
      rw [integral_openUnitCube_split hn]
      have hcongr_p : (∫ p : openUnitCube 2 × openUnitCube (n - 2),
          (embedTwo n hn (u (projTwo n hn (splitTwoCLE hn (p.1.1, p.2.1)))) j *
              lineDeriv ℝ (⇑φ) (splitTwoCLE hn (p.1.1, p.2.1)) (EuclideanSpace.single k 1) +
            embedTwo n hn (u (projTwo n hn (splitTwoCLE hn (p.1.1, p.2.1)))) k *
              lineDeriv ℝ (⇑φ) (splitTwoCLE hn (p.1.1, p.2.1)) (EuclideanSpace.single j 1))
          ∂(ν2.prod νr)) =
          ∫ p : openUnitCube 2 × openUnitCube (n - 2),
            (u p.1.1 j' * lineDeriv ℝ (⇑φ) (splitTwoCLE hn (p.1.1, p.2.1))
                (EuclideanSpace.single (Fin.castLE hn k') 1) +
              u p.1.1 k' * lineDeriv ℝ (⇑φ) (splitTwoCLE hn (p.1.1, p.2.1))
                (EuclideanSpace.single (Fin.castLE hn j') 1)) ∂(ν2.prod νr) :=
        integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
          simp [hj, hk, projTwo_splitTwoCLE, j', k', hj_eq, hk_eq])
      rw [hcongr_p, integral_prod_symm _ hprod_int]
    rw [hlhs_fub, ← integral_const_mul,
      integral_congr_ae (Filter.Eventually.of_forall fun z ↦
        integral_cylExtend_slice_eq hn hH μ P hu φ j' k' z), integral_neg]
    obtain ⟨Cφ, hCφ⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
    have hφ_cont : Continuous (fun p : openUnitCube 2 × openUnitCube (n - 2) ↦
        φ (splitTwoCLE hn (p.1.1, p.2.1))) :=
      φ.continuous.comp ((splitTwoCLE hn).continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)))
    have hH_jk : Integrable (fun x : openUnitCube 2 ↦ H x j' k') ν2 :=
      ((VectorMeasure.matrixEntryCLM j' k').integrable_comp hH).congr
        (.of_forall fun _ ↦ VectorMeasure.matrixEntryCLM_apply j' k' _)
    have hφH_prod : Integrable (fun p : openUnitCube 2 × openUnitCube (n - 2) ↦
        φ (splitTwoCLE hn (p.1.1, p.2.1)) * H p.1 j' k') (ν2.prod νr) :=
      Integrable.mono' ((hH_jk.comp_fst νr).norm.const_mul Cφ)
        (hφ_cont.aestronglyMeasurable.mul (hH_jk.comp_fst νr).1)
        (Filter.Eventually.of_forall fun _ ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hCφ _) (norm_nonneg _))
    have hφP_prod : Integrable (fun p : openUnitCube 2 × openUnitCube (n - 2) ↦
        φ (splitTwoCLE hn (p.1.1, p.2.1)) * P j' k') (μ.prod νr) :=
      Integrable.of_bound (hφ_cont.mul continuous_const).aestronglyMeasurable (Cφ * ‖P j' k'‖)
        (Filter.Eventually.of_forall fun _ ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hCφ _) (norm_nonneg _))
    have hHext_jk : Integrable (fun x : openUnitCube n ↦ Hext x j k)
        (volume.comap Subtype.val) :=
      ((VectorMeasure.matrixEntryCLM j k).integrable_comp hHext_int).congr
        (.of_forall fun _ ↦ VectorMeasure.matrixEntryCLM_apply j k _)
    rw [integral_add hφH_prod.integral_prod_right hφP_prod.integral_prod_right,
      ← integral_prod_symm _ hφH_prod, ← integral_prod_symm _ hφP_prod,
      VectorMeasure.integral_add_vectorMeasure
        (integrable_testFunction_signed _ φ) (integrable_testFunction_signed _ φ),
      VectorMeasure.integral_mul_withDensityᵥ hHext_jk,
      VectorMeasure.integral_mul_withDensityᵥ (integrable_const (embedMatrixTwo n hn P j k))]
    congr 1; congr 1
    · rw [← cylMeasure_volume_comap n hn, cylMeasure_eq_map, hemb.integral_map]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only [Hext]; rw [projTwo_openUnitCubeSplitHomeo]; simp [hj, hk, j', k']
    · rw [cylMeasure_eq_map, hemb.integral_map]
      exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by simp [hj, hk, j', k'])
  · rw [integral_add
        (integrableOn_coord_mul_lineDeriv hu_ext_int φ j (EuclideanSpace.single k 1))
        (integrableOn_coord_mul_lineDeriv hu_ext_int φ k (EuclideanSpace.single j 1)),
      integral_cylExtend_coord_eq_zero hn hu_ext_int φ hjk,
      integral_cylExtend_coord_eq_zero hn hu_ext_int φ (fun h ↦ hjk ⟨h.2, h.1⟩)]
    have h0_entry (A : Matrix (Fin 2) (Fin 2) ℝ) : embedMatrixTwo n hn A j k = 0 := by
      by_cases hj : (j : ℕ) < 2
      · have hk : ¬ (k : ℕ) < 2 := fun hk ↦ hjk ⟨hj, hk⟩
        simp [hj, hk]
      · simp [hj]
    have hH0 : (fun x : openUnitCube n ↦ Hext x j k) = 0 := funext fun _ ↦ h0_entry _
    have hP0 : (fun _ : openUnitCube n ↦ embedMatrixTwo n hn P j k) = 0 :=
      funext fun _ ↦ h0_entry _
    simp only [hH0, hP0, withDensityᵥ_zero, add_zero, mul_zero,
      VectorMeasure.integral_zero_vectorMeasure, neg_zero]

end CylindricalExtension

end MeasureTheory
