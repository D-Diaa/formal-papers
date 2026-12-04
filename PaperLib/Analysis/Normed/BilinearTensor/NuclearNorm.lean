module

public import PaperLib.Analysis.Normed.BilinearTensor.Basic

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Tensor Nuclear Norm and Friedland–Lim Attainment

This module develops the tensor nuclear norm (projective tensor norm) of a continuous real
bilinear operator `B : U →L[ℝ] V →L[ℝ] W`, defined as the infimum of the growth factors
`D.growthFactor = ∑ i, ‖φᵢ‖ * ‖ψᵢ‖ * ‖wᵢ‖` over all finite rank-one decompositions `D` of `B`.

We establish the core norm properties (nonnegativity, operator-norm dominance, homogeneity,
triangle inequality, exact evaluation on rank-one bilinear maps, and invariance under linear
isometric equivalences), dual-functional lower bounds for certifying exact nuclear norms, and the
**Friedland–Lim nuclear decomposition attainment theorem** on finite-dimensional real normed
spaces: every continuous bilinear map `B` attains its nuclear norm via an optimal finite rank-one
decomposition, proved via compactness of the convex hull of the unit rank-one ball
(`TauCeti.Analysis.Convex.Caratheodory.IsCompact.convexHull`).

## Main definitions

* `PaperLib.BilinearTensor.growthFactorSet`: set of growth factors of finite rank-one
  decompositions of `B`.
* `PaperLib.BilinearTensor.tensorNuclearNorm`: infimum of `growthFactorSet B`.
* `PaperLib.BilinearTensor.BilinearDecomp.IsNuclearDecompOf`: optimality predicate for nuclear
  decompositions.

## Main results

* `PaperLib.BilinearTensor.tensorNuclearNorm_nonneg`,
  `PaperLib.BilinearTensor.tensorNuclearNorm_le_growthFactor_of_isDecompOf`,
  `PaperLib.BilinearTensor.norm_le_tensorNuclearNorm`,
  `PaperLib.BilinearTensor.tensorNuclearNorm_zero`,
  `PaperLib.BilinearTensor.tensorNuclearNorm_smul`,
  `PaperLib.BilinearTensor.tensorNuclearNorm_add_le`,
  `PaperLib.BilinearTensor.tensorNuclearNorm_rankOneBilin`,
  `PaperLib.BilinearTensor.tensorNuclearNorm_congr_isometry`,
  `PaperLib.BilinearTensor.tensorNuclearNorm_eq_zero_iff`: core norm properties and isometric
  invariance.
* `PaperLib.BilinearTensor.le_tensorNuclearNorm_of_dual`,
  `PaperLib.BilinearTensor.le_tensorNuclearNorm_of_dual_unitBall`: dual-functional lower bounds.
* `PaperLib.BilinearTensor.exists_isNuclearDecompOf`,
  `PaperLib.BilinearTensor.isLeast_growthFactorSet`: Friedland–Lim attainment of the tensor
  nuclear norm on finite-dimensional real normed spaces.

## References

* S. Friedland and L.-H. Lim, *Nuclear norm of higher-order tensors*, Math. Comp. 87 (2018),
  1255–1281, DOI `10.1090/mcom/3239`.
* R. A. Ryan, *Introduction to Tensor Products of Banach Spaces*, Springer, 2002,
  DOI `10.1007/978-1-4471-3903-4`.
* J. M. Landsberg, *Tensors: Geometry and Applications*, AMS GSM 128, 2011,
  DOI `10.1090/gsm/128`.
-/

public section

namespace PaperLib.BilinearTensor

section BasicProperties

variable {U V W U' V' W' : Type*}
  [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup W] [NormedSpace ℝ W]
  [SeminormedAddCommGroup U'] [NormedSpace ℝ U']
  [SeminormedAddCommGroup V'] [NormedSpace ℝ V']
  [SeminormedAddCommGroup W'] [NormedSpace ℝ W']

/-- The set of growth factors realized by finite rank-one decompositions of `B`. -/
def growthFactorSet (B : U →L[ℝ] V →L[ℝ] W) : Set ℝ :=
  {r : ℝ | ∃ D : BilinearDecomp U V W, D.IsDecompOf B ∧ D.growthFactor = r}

theorem mem_growthFactorSet_iff (B : U →L[ℝ] V →L[ℝ] W) (r : ℝ) :
    r ∈ growthFactorSet B ↔ ∃ D : BilinearDecomp U V W, D.IsDecompOf B ∧ D.growthFactor = r :=
  by rfl

/-- `growthFactorSet B` is bounded below by `0`. -/
theorem bddBelow_growthFactorSet (B : U →L[ℝ] V →L[ℝ] W) : BddBelow (growthFactorSet B) :=
  ⟨0, fun _ ⟨D, _, hr⟩ ↦ hr ▸ D.growthFactor_nonneg⟩

/-- If `B` admits a finite rank-one decomposition, then `growthFactorSet B` is nonempty. -/
theorem growthFactorSet_nonempty_of_exists {B : U →L[ℝ] V →L[ℝ] W}
    (hB : ∃ D : BilinearDecomp U V W, D.IsDecompOf B) :
    (growthFactorSet B).Nonempty :=
  let ⟨D, hD⟩ := hB
  ⟨D.growthFactor, D, hD, rfl⟩

/-- The tensor nuclear norm (projective norm) of a bounded real bilinear operator `B`, defined as
the infimum of the growth factors of its finite rank-one decompositions. -/
noncomputable def tensorNuclearNorm (B : U →L[ℝ] V →L[ℝ] W) : ℝ :=
  sInf (growthFactorSet B)

theorem tensorNuclearNorm_def (B : U →L[ℝ] V →L[ℝ] W) :
    tensorNuclearNorm B = sInf (growthFactorSet B) :=
  by rfl

/-- The tensor nuclear norm is always nonnegative. -/
theorem tensorNuclearNorm_nonneg (B : U →L[ℝ] V →L[ℝ] W) : 0 ≤ tensorNuclearNorm B :=
  Real.sInf_nonneg fun _ ⟨D, _, hr⟩ ↦ hr ▸ D.growthFactor_nonneg

/-- Any finite rank-one decomposition of `B` gives an upper bound on `tensorNuclearNorm B`. -/
theorem tensorNuclearNorm_le_growthFactor_of_isDecompOf {B : U →L[ℝ] V →L[ℝ] W}
    {D : BilinearDecomp U V W} (hD : D.IsDecompOf B) :
    tensorNuclearNorm B ≤ D.growthFactor :=
  csInf_le (bddBelow_growthFactorSet B) ⟨D, hD, rfl⟩

/-- The operator norm of `B` is bounded above by `tensorNuclearNorm B` whenever `B` admits a
finite rank-one decomposition. -/
theorem norm_le_tensorNuclearNorm_of_exists {B : U →L[ℝ] V →L[ℝ] W}
    (hB : ∃ D : BilinearDecomp U V W, D.IsDecompOf B) :
    ‖B‖ ≤ tensorNuclearNorm B := by
  refine le_csInf (growthFactorSet_nonempty_of_exists hB) ?_
  rintro r ⟨D, hD, rfl⟩
  rw [BilinearDecomp.isDecompOf_iff] at hD
  exact hD ▸ D.norm_eval_le_growthFactor

/-- The tensor nuclear norm of the zero bilinear operator is `0`. -/
@[simp]
theorem tensorNuclearNorm_zero :
    tensorNuclearNorm (0 : U →L[ℝ] V →L[ℝ] W) = 0 := by
  refine le_antisymm ?_ (tensorNuclearNorm_nonneg 0)
  calc
    tensorNuclearNorm (0 : U →L[ℝ] V →L[ℝ] W)
      ≤ (BilinearDecomp.zero (U := U) (V := V) (W := W)).growthFactor :=
        tensorNuclearNorm_le_growthFactor_of_isDecompOf (by simp)
    _ = 0 := BilinearDecomp.growthFactor_zero

private lemma tensorNuclearNorm_smul_le (c : ℝ) (B : U →L[ℝ] V →L[ℝ] W)
    (hB : ∃ D : BilinearDecomp U V W, D.IsDecompOf B) :
    tensorNuclearNorm (c • B) ≤ |c| * tensorNuclearNorm B := by
  by_cases hc : c = 0
  · simp [hc]
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    rw [← div_le_iff₀' hc_pos]
    refine le_csInf (growthFactorSet_nonempty_of_exists hB) ?_
    rintro r ⟨D, hD, rfl⟩
    rw [div_le_iff₀' hc_pos]
    have hDc : (D.smul c).IsDecompOf (c • B) := by
      rw [BilinearDecomp.isDecompOf_iff] at hD ⊢
      simp [hD]
    simpa only [BilinearDecomp.growthFactor_smul] using
      tensorNuclearNorm_le_growthFactor_of_isDecompOf hDc

/-- Absolute homogeneity of the tensor nuclear norm: `‖c • B‖_* = |c| * ‖B‖_*`. -/
theorem tensorNuclearNorm_smul (c : ℝ) (B : U →L[ℝ] V →L[ℝ] W) :
    tensorNuclearNorm (c • B) = |c| * tensorNuclearNorm B := by
  by_cases hc : c = 0
  · simp [hc]
  · by_cases hB : ∃ D : BilinearDecomp U V W, D.IsDecompOf B
    · refine le_antisymm (tensorNuclearNorm_smul_le c B hB) ?_
      have hBc : ∃ D : BilinearDecomp U V W, D.IsDecompOf (c • B) :=
        let ⟨D, hD⟩ := hB
        ⟨D.smul c, by rw [BilinearDecomp.isDecompOf_iff] at hD ⊢; simp [hD]⟩
      have hinv := tensorNuclearNorm_smul_le c⁻¹ (c • B) hBc
      rw [inv_smul_smul₀ hc, abs_inv] at hinv
      have hc_pos : 0 < |c| := abs_pos.mpr hc
      have hmul := mul_le_mul_of_nonneg_left hinv hc_pos.le
      simpa only [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] using hmul
    · have hBc : ¬ ∃ D : BilinearDecomp U V W, D.IsDecompOf (c • B) := by
        rintro ⟨D, hD⟩
        refine hB ⟨D.smul c⁻¹, ?_⟩
        rw [BilinearDecomp.isDecompOf_iff] at hD ⊢
        simp [hD, inv_smul_smul₀ hc]
      have hemp1 : growthFactorSet B = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨D, hD, _⟩ ↦
        hB ⟨D, hD⟩
      have hemp2 : growthFactorSet (c • B) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨D, hD, _⟩ ↦ hBc ⟨D, hD⟩
      simp [tensorNuclearNorm, hemp1, hemp2]

/-- Subadditivity of the tensor nuclear norm for decomposable bilinear operators. -/
theorem tensorNuclearNorm_add_le_of_exists {B₁ B₂ : U →L[ℝ] V →L[ℝ] W}
    (h₁ : ∃ D : BilinearDecomp U V W, D.IsDecompOf B₁)
    (h₂ : ∃ D : BilinearDecomp U V W, D.IsDecompOf B₂) :
    tensorNuclearNorm (B₁ + B₂) ≤ tensorNuclearNorm B₁ + tensorNuclearNorm B₂ := by
  have hle : ∀ r₁ ∈ growthFactorSet B₁, ∀ r₂ ∈ growthFactorSet B₂,
      tensorNuclearNorm (B₁ + B₂) ≤ r₁ + r₂ := by
    rintro r₁ ⟨D₁, hD₁, rfl⟩ r₂ ⟨D₂, hD₂, rfl⟩
    have hadd : (D₁.add D₂).IsDecompOf (B₁ + B₂) := by
      rw [BilinearDecomp.isDecompOf_iff] at hD₁ hD₂ ⊢
      simp [hD₁, hD₂]
    simpa only [BilinearDecomp.growthFactor_add] using
      tensorNuclearNorm_le_growthFactor_of_isDecompOf hadd
  have hstep1 : ∀ r₁ ∈ growthFactorSet B₁,
      tensorNuclearNorm (B₁ + B₂) - r₁ ≤ tensorNuclearNorm B₂ := fun r₁ hr₁ ↦
    le_csInf (growthFactorSet_nonempty_of_exists h₂) fun r₂ hr₂ ↦
      sub_le_iff_le_add'.mpr (hle r₁ hr₁ r₂ hr₂)
  have hstep2 : tensorNuclearNorm (B₁ + B₂) - tensorNuclearNorm B₂ ≤ tensorNuclearNorm B₁ :=
    le_csInf (growthFactorSet_nonempty_of_exists h₁) fun r₁ hr₁ ↦
      sub_le_iff_le_add.mpr (by linarith [hstep1 r₁ hr₁])
  linarith

/-- Exact tensor nuclear norm of a rank-one bilinear operator:
`tensorNuclearNorm (rankOneBilin φ ψ w) = ‖φ‖ * ‖ψ‖ * ‖w‖`. -/
@[simp]
theorem tensorNuclearNorm_rankOneBilin (φ : StrongDual ℝ U) (ψ : StrongDual ℝ V) (w : W) :
    tensorNuclearNorm (rankOneBilin φ ψ w) = ‖φ‖ * ‖ψ‖ * ‖w‖ := by
  refine le_antisymm ?_ ?_
  · simpa only [BilinearDecomp.growthFactor_single] using
      tensorNuclearNorm_le_growthFactor_of_isDecompOf
        (D := BilinearDecomp.single φ ψ w) (by simp)
  · rw [← norm_rankOneBilin φ ψ w]
    exact norm_le_tensorNuclearNorm_of_exists ⟨BilinearDecomp.single φ ψ w, by simp⟩

/-- Invariance of `growthFactorSet` under linear isometric equivalences. -/
theorem growthFactorSet_congr_isometry
    (eU : U ≃ₗᵢ[ℝ] U') (eV : V ≃ₗᵢ[ℝ] V') (eW : W ≃ₗᵢ[ℝ] W')
    (B : U →L[ℝ] V →L[ℝ] W) :
    growthFactorSet (congrBilinIsometry eU eV eW B) = growthFactorSet B := by
  ext r
  simp only [mem_growthFactorSet_iff]
  constructor
  · rintro ⟨D', hD', rfl⟩
    refine ⟨D'.mapIsometry eU.symm eV.symm eW.symm, ?_, by simp⟩
    rw [BilinearDecomp.isDecompOf_iff] at hD' ⊢
    simp [hD']
  · rintro ⟨D, hD, rfl⟩
    refine ⟨D.mapIsometry eU eV eW, ?_, by simp⟩
    rw [BilinearDecomp.isDecompOf_iff] at hD ⊢
    simp [hD]

/-- The tensor nuclear norm is invariant under transport along linear isometric equivalences. -/
@[simp]
theorem tensorNuclearNorm_congr_isometry
    (eU : U ≃ₗᵢ[ℝ] U') (eV : V ≃ₗᵢ[ℝ] V') (eW : W ≃ₗᵢ[ℝ] W')
    (B : U →L[ℝ] V →L[ℝ] W) :
    tensorNuclearNorm (congrBilinIsometry eU eV eW B) = tensorNuclearNorm B := by
  simp only [tensorNuclearNorm, growthFactorSet_congr_isometry]

/-- Predicate asserting that `D` is a nuclear-norm optimal finite rank-one decomposition of `B`. -/
def BilinearDecomp.IsNuclearDecompOf (D : BilinearDecomp U V W) (B : U →L[ℝ] V →L[ℝ] W) : Prop :=
  D.IsDecompOf B ∧ D.growthFactor = tensorNuclearNorm B

theorem BilinearDecomp.isNuclearDecompOf_iff (D : BilinearDecomp U V W) (B : U →L[ℝ] V →L[ℝ] W) :
    D.IsNuclearDecompOf B ↔ D.IsDecompOf B ∧ D.growthFactor = tensorNuclearNorm B :=
  by rfl

/-- Dual-functional lower bound for any decomposable bilinear operator: if a linear functional
`Λ : (U →L[ℝ] V →L[ℝ] W) →ₗ[ℝ] ℝ` satisfies `Λ (rankOneBilin φ ψ w) ≤ M * (‖φ‖ * ‖ψ‖ * ‖w‖)` on
all rank-one bilinear operators, then `Λ B ≤ M * tensorNuclearNorm B`. -/
theorem dual_le_mul_tensorNuclearNorm_of_exists
    (Λ : (U →L[ℝ] V →L[ℝ] W) →ₗ[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hΛ : ∀ φ : StrongDual ℝ U, ∀ ψ : StrongDual ℝ V, ∀ w : W,
      Λ (rankOneBilin φ ψ w) ≤ M * (‖φ‖ * ‖ψ‖ * ‖w‖))
    {B : U →L[ℝ] V →L[ℝ] W} (hB : ∃ D : BilinearDecomp U V W, D.IsDecompOf B) :
    Λ B ≤ M * tensorNuclearNorm B := by
  by_cases hM0 : M = 0
  · subst hM0
    obtain ⟨D, hD⟩ := hB
    rw [BilinearDecomp.isDecompOf_iff] at hD
    rw [← hD, BilinearDecomp.eval_def, map_sum, zero_mul]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    simpa only [zero_mul] using hΛ (D.φ i) (D.ψ i) (D.w i)
  · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
    rw [← div_le_iff₀' hMpos]
    refine le_csInf (growthFactorSet_nonempty_of_exists hB) ?_
    rintro r ⟨D, hD, rfl⟩
    rw [div_le_iff₀' hMpos]
    rw [BilinearDecomp.isDecompOf_iff] at hD
    rw [← hD, BilinearDecomp.eval_def, map_sum, BilinearDecomp.growthFactor_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hΛ (D.φ i) (D.ψ i) (D.w i)

/-- Unit-ratio dual lower bound: if `Λ (rankOneBilin φ ψ w) ≤ ‖φ‖ * ‖ψ‖ * ‖w‖` for all rank-one
bilinear maps, then `Λ B ≤ tensorNuclearNorm B` for every decomposable `B`. -/
theorem le_tensorNuclearNorm_of_dual_of_exists
    (Λ : (U →L[ℝ] V →L[ℝ] W) →ₗ[ℝ] ℝ)
    (hΛ : ∀ φ : StrongDual ℝ U, ∀ ψ : StrongDual ℝ V, ∀ w : W,
      Λ (rankOneBilin φ ψ w) ≤ ‖φ‖ * ‖ψ‖ * ‖w‖)
    {B : U →L[ℝ] V →L[ℝ] W} (hB : ∃ D : BilinearDecomp U V W, D.IsDecompOf B) :
    Λ B ≤ tensorNuclearNorm B := by
  simpa only [one_mul] using
    dual_le_mul_tensorNuclearNorm_of_exists Λ zero_le_one
      (fun φ ψ w ↦ by simpa only [one_mul] using hΛ φ ψ w) hB

end BasicProperties

section FiniteDimensionalNuclear

variable {U V W : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- On finite-dimensional real normed spaces (at least in the domain slots `U` and `V`),
`growthFactorSet B` is always nonempty. -/
theorem growthFactorSet_nonempty (B : U →L[ℝ] V →L[ℝ] W) :
    (growthFactorSet B).Nonempty :=
  let ⟨D, hD, _⟩ := exists_isDecompOf_rank_eq_mul_finrank B
  ⟨D.growthFactor, D, hD, rfl⟩

/-- On finite-dimensional domain spaces, the operator norm is bounded above by the tensor nuclear
norm. -/
theorem norm_le_tensorNuclearNorm (B : U →L[ℝ] V →L[ℝ] W) :
    ‖B‖ ≤ tensorNuclearNorm B :=
  let ⟨D, hD, _⟩ := exists_isDecompOf_rank_eq_mul_finrank B
  norm_le_tensorNuclearNorm_of_exists ⟨D, hD⟩

/-- Subadditivity of the tensor nuclear norm on finite-dimensional domain spaces. -/
theorem tensorNuclearNorm_add_le (B₁ B₂ : U →L[ℝ] V →L[ℝ] W) :
    tensorNuclearNorm (B₁ + B₂) ≤ tensorNuclearNorm B₁ + tensorNuclearNorm B₂ :=
  let ⟨D₁, hD₁, _⟩ := exists_isDecompOf_rank_eq_mul_finrank B₁
  let ⟨D₂, hD₂, _⟩ := exists_isDecompOf_rank_eq_mul_finrank B₂
  tensorNuclearNorm_add_le_of_exists ⟨D₁, hD₁⟩ ⟨D₂, hD₂⟩

/-- Definiteness of the tensor nuclear norm on finite-dimensional domain spaces:
`tensorNuclearNorm B = 0 ↔ B = 0`. -/
@[simp]
theorem tensorNuclearNorm_eq_zero_iff (B : U →L[ℝ] V →L[ℝ] W) :
    tensorNuclearNorm B = 0 ↔ B = 0 := by
  constructor
  · intro h
    have hnorm : ‖B‖ ≤ 0 := h ▸ norm_le_tensorNuclearNorm B
    exact norm_le_zero_iff.mp hnorm
  · rintro rfl
    exact tensorNuclearNorm_zero

/-- Dual-functional lower bound on finite-dimensional domain spaces: if
`Λ (rankOneBilin φ ψ w) ≤ M * (‖φ‖ * ‖ψ‖ * ‖w‖)` for all `φ, ψ, w` with `0 < M`, then
`Λ B / M ≤ tensorNuclearNorm B`. -/
theorem le_tensorNuclearNorm_of_dual
    (Λ : (U →L[ℝ] V →L[ℝ] W) →ₗ[ℝ] ℝ) {M : ℝ} (hM : 0 < M)
    (hΛ : ∀ φ : StrongDual ℝ U, ∀ ψ : StrongDual ℝ V, ∀ w : W,
      Λ (rankOneBilin φ ψ w) ≤ M * (‖φ‖ * ‖ψ‖ * ‖w‖))
    (B : U →L[ℝ] V →L[ℝ] W) :
    Λ B / M ≤ tensorNuclearNorm B := by
  obtain ⟨D, hD, _⟩ := exists_isDecompOf_rank_eq_mul_finrank B
  exact (div_le_iff₀' hM).mpr (dual_le_mul_tensorNuclearNorm_of_exists Λ hM.le hΛ ⟨D, hD⟩)

/-- Unit-ball dual-functional lower bound: if `Λ (rankOneBilin φ ψ w) ≤ M` on the product of closed
unit balls `‖φ‖ ≤ 1, ‖ψ‖ ≤ 1, ‖w‖ ≤ 1` with `0 < M`, then `Λ B / M ≤ tensorNuclearNorm B`. -/
theorem le_tensorNuclearNorm_of_dual_unitBall
    (Λ : (U →L[ℝ] V →L[ℝ] W) →ₗ[ℝ] ℝ) {M : ℝ} (hM : 0 < M)
    (hΛ : ∀ φ : StrongDual ℝ U, ∀ ψ : StrongDual ℝ V, ∀ w : W,
      ‖φ‖ ≤ 1 → ‖ψ‖ ≤ 1 → ‖w‖ ≤ 1 → Λ (rankOneBilin φ ψ w) ≤ M)
    (B : U →L[ℝ] V →L[ℝ] W) :
    Λ B / M ≤ tensorNuclearNorm B := by
  refine le_tensorNuclearNorm_of_dual Λ hM (fun φ ψ w ↦ ?_) B
  by_cases hφ : φ = 0
  · simp [hφ]
  by_cases hψ : ψ = 0
  · simp [hψ]
  by_cases hw : w = 0
  · simp [hw]
  have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
  have hψ_pos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let φ' : StrongDual ℝ U := ‖φ‖⁻¹ • φ
  let ψ' : StrongDual ℝ V := ‖ψ‖⁻¹ • ψ
  let w' : W := ‖w‖⁻¹ • w
  have hφ' : ‖φ'‖ ≤ 1 := by
    simp [φ', norm_smul, inv_mul_cancel₀ hφ_pos.ne']
  have hψ' : ‖ψ'‖ ≤ 1 := by
    simp [ψ', norm_smul, inv_mul_cancel₀ hψ_pos.ne']
  have hw' : ‖w'‖ ≤ 1 := by
    simp [w', norm_smul, inv_mul_cancel₀ hw_pos.ne']
  have hscale :
      rankOneBilin φ ψ w = (‖φ‖ * ‖ψ‖ * ‖w‖) • rankOneBilin φ' ψ' w' := by
    simp only [φ', ψ', w', rankOneBilin_smul_left, rankOneBilin_smul_mid, rankOneBilin_smul_right,
      smul_smul]
    have hcoeff : ‖φ‖ * ‖ψ‖ * ‖w‖ * (‖w‖⁻¹ * (‖ψ‖⁻¹ * ‖φ‖⁻¹)) = 1 := by
      field_simp [hφ_pos.ne', hψ_pos.ne', hw_pos.ne']
    rw [hcoeff, one_smul]
  rw [hscale, map_smul, smul_eq_mul, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hΛ φ' ψ' w' hφ' hψ' hw') (by positivity)

end FiniteDimensionalNuclear

section ConvexHullHelper

variable {U V W : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private lemma inv_growthFactor_smul_mem_convexHull_unitBall
    {B : U →L[ℝ] V →L[ℝ] W} {D : BilinearDecomp U V W}
    (hD : D.IsDecompOf B) (hg : 0 < D.growthFactor) :
    D.growthFactor⁻¹ • B ∈
      convexHull ℝ
        ((fun p : StrongDual ℝ U × StrongDual ℝ V × W ↦ rankOneBilin p.1 p.2.1 p.2.2) ''
          (Metric.closedBall 0 1 ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) := by
  classical
  set S : Set (U →L[ℝ] V →L[ℝ] W) :=
    (fun p : StrongDual ℝ U × StrongDual ℝ V × W ↦ rankOneBilin p.1 p.2.1 p.2.2) ''
      (Metric.closedBall 0 1 ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))
  have h0S : (0 : U →L[ℝ] V →L[ℝ] W) ∈ S :=
    ⟨(0, 0, 0), ⟨by simp, by simp, by simp⟩, by simp⟩
  let g : ℝ := D.growthFactor
  let c : Fin D.rank → ℝ := fun i ↦ ‖D.φ i‖ * ‖D.ψ i‖ * ‖D.w i‖
  let lam : Fin D.rank → ℝ := fun i ↦ c i / g
  let T : Fin D.rank → (U →L[ℝ] V →L[ℝ] W) := fun i ↦
    if c i = 0 then 0
    else rankOneBilin (‖D.φ i‖⁻¹ • D.φ i) (‖D.ψ i‖⁻¹ • D.ψ i) (‖D.w i‖⁻¹ • D.w i)
  have hlam_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin D.rank)), 0 ≤ lam i := fun i _ ↦
    div_nonneg (by positivity) hg.le
  have hlam_sum : ∑ i : Fin D.rank, lam i = 1 := by
    simp only [lam, ← Finset.sum_div, c, g, ← BilinearDecomp.growthFactor_def]
    exact div_self hg.ne'
  have hTS : ∀ i ∈ (Finset.univ : Finset (Fin D.rank)), T i ∈ S := by
    intro i _
    by_cases hci : c i = 0
    · simp [T, hci, h0S]
    · simp only [T, hci, ↓reduceIte]
      have hφ0 : ‖D.φ i‖ ≠ 0 := fun h ↦ hci (by simp [c, h])
      have hψ0 : ‖D.ψ i‖ ≠ 0 := fun h ↦ hci (by simp [c, h])
      have hw0 : ‖D.w i‖ ≠ 0 := fun h ↦ hci (by simp [c, h])
      refine ⟨(‖D.φ i‖⁻¹ • D.φ i, ‖D.ψ i‖⁻¹ • D.ψ i, ‖D.w i‖⁻¹ • D.w i),
        ⟨?_, ?_, ?_⟩, rfl⟩
      · simp [Metric.mem_closedBall, norm_smul, inv_mul_cancel₀ hφ0]
      · simp [Metric.mem_closedBall, norm_smul, inv_mul_cancel₀ hψ0]
      · simp [Metric.mem_closedBall, norm_smul, inv_mul_cancel₀ hw0]
  have hcomb : g⁻¹ • B = ∑ i : Fin D.rank, lam i • T i := by
    rw [BilinearDecomp.isDecompOf_iff] at hD
    rw [← hD, BilinearDecomp.eval_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hci : c i = 0
    · have hzero : rankOneBilin (D.φ i) (D.ψ i) (D.w i) = 0 := by
        rw [← norm_eq_zero, norm_rankOneBilin]
        exact hci
      simp [T, lam, hci, hzero]
    · have hφ0 : ‖D.φ i‖ ≠ 0 := fun h ↦ hci (by simp [c, h])
      have hψ0 : ‖D.ψ i‖ ≠ 0 := fun h ↦ hci (by simp [c, h])
      have hw0 : ‖D.w i‖ ≠ 0 := fun h ↦ hci (by simp [c, h])
      simp only [T, lam, hci, ↓reduceIte, rankOneBilin_smul_left, rankOneBilin_smul_mid,
        rankOneBilin_smul_right, smul_smul]
      congr 1
      dsimp only [c]
      field_simp [hφ0, hψ0, hw0, hg.ne']
  rw [hcomb]
  exact (convex_convexHull ℝ S).sum_mem hlam_nonneg hlam_sum fun i hi ↦
    subset_convexHull ℝ S (hTS i hi)

end ConvexHullHelper

section Attainment

variable {U V W : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Friedland–Lim Nuclear Decomposition Attainment Theorem**: on finite-dimensional real normed
spaces, every continuous bilinear operator `B : U →L[ℝ] V →L[ℝ] W` admits a finite rank-one
decomposition whose growth factor equals `tensorNuclearNorm B`. -/
theorem exists_isNuclearDecompOf (B : U →L[ℝ] V →L[ℝ] W) :
    ∃ D : BilinearDecomp U V W, D.IsNuclearDecompOf B := by
  classical
  by_cases hB0 : B = 0
  · subst hB0
    exact ⟨BilinearDecomp.zero, by simp [BilinearDecomp.isNuclearDecompOf_iff]⟩
  set ν : ℝ := tensorNuclearNorm B
  have hν_pos : 0 < ν := lt_of_lt_of_le (norm_pos_iff.mpr hB0) (norm_le_tensorNuclearNorm B)
  set S : Set (U →L[ℝ] V →L[ℝ] W) :=
    (fun p : StrongDual ℝ U × StrongDual ℝ V × W ↦ rankOneBilin p.1 p.2.1 p.2.2) ''
      (Metric.closedBall 0 1 ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))
  have hS_compact : IsCompact S := by
    have hprod : IsCompact
        (Metric.closedBall (0 : StrongDual ℝ U) 1 ×ˢ
          (Metric.closedBall (0 : StrongDual ℝ V) 1 ×ˢ Metric.closedBall (0 : W) 1)) :=
      (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    exact hprod.image continuous_rankOneBilin
  have hK_closed : IsClosed (convexHull ℝ S) := (hS_compact.convexHull (𝕜 := ℝ)).isClosed
  have hexists_seq : ∀ n : ℕ, ∃ D : BilinearDecomp U V W,
      D.IsDecompOf B ∧ ν ≤ D.growthFactor ∧ D.growthFactor < ν + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : ν < ν + 1 / ((n : ℝ) + 1) := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨r, ⟨D, hD, rfl⟩, hr⟩ := exists_lt_of_csInf_lt (growthFactorSet_nonempty B) hlt
    exact ⟨D, hD, tensorNuclearNorm_le_growthFactor_of_isDecompOf hD, hr⟩
  choose Dseq hDseq_decomp hDseq_ge hDseq_lt using hexists_seq
  have hgf_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ (Dseq n).growthFactor) Filter.atTop (nhds ν) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using
        (tendsto_const_nhds (x := ν)).add tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun n ↦ hDseq_ge n) (fun n ↦ (hDseq_lt n).le)
  have hseq_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ (Dseq n).growthFactor⁻¹ • B) Filter.atTop (nhds (ν⁻¹ • B)) :=
    (hgf_tendsto.inv₀ hν_pos.ne').smul_const B
  have hseq_mem : ∀ n : ℕ, (Dseq n).growthFactor⁻¹ • B ∈ convexHull ℝ S := fun n ↦
    inv_growthFactor_smul_mem_convexHull_unitBall (hDseq_decomp n)
      (lt_of_lt_of_le hν_pos (hDseq_ge n))
  have hmem : ν⁻¹ • B ∈ convexHull ℝ S :=
    hK_closed.mem_of_tendsto hseq_tendsto (Filter.Eventually.of_forall hseq_mem)
  obtain ⟨ι, _, z, w, hzS, _, hw_pos, hw_sum, hcomb⟩ :=
    eq_pos_convex_span_of_mem_convexHull hmem
  have hchoice : ∀ i : ι, ∃ p : StrongDual ℝ U × StrongDual ℝ V × W,
      ‖p.1‖ ≤ 1 ∧ ‖p.2.1‖ ≤ 1 ∧ ‖p.2.2‖ ≤ 1 ∧ rankOneBilin p.1 p.2.1 p.2.2 = z i := by
    intro i
    obtain ⟨p, ⟨hp1, hp2, hp3⟩, hp_eq⟩ := hzS (Set.mem_range_self i)
    exact ⟨p, by simpa [Metric.mem_closedBall] using hp1,
      by simpa [Metric.mem_closedBall] using hp2,
      by simpa [Metric.mem_closedBall] using hp3, hp_eq⟩
  choose p hp1 hp2 hp3 hp_eq using hchoice
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let D : BilinearDecomp U V W :=
    { rank := Fintype.card ι
      φ := fun j ↦ (p (e.symm j)).1
      ψ := fun j ↦ (p (e.symm j)).2.1
      w := fun j ↦ (ν * w (e.symm j)) • (p (e.symm j)).2.2 }
  have hD_eval : D.IsDecompOf B := by
    rw [BilinearDecomp.isDecompOf_iff, BilinearDecomp.eval_def]
    have hsum :
        ∑ j : Fin (Fintype.card ι), rankOneBilin (D.φ j) (D.ψ j) (D.w j) =
          ∑ i : ι, (ν * w i) • z i := by
      refine Fintype.sum_equiv e.symm _ _ fun j ↦ ?_
      simp [D, rankOneBilin_smul_right, hp_eq]
    rw [hsum]
    have hpull : ∑ i : ι, (ν * w i) • z i = ν • ∑ i : ι, w i • z i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul]
    rw [hpull, hcomb, smul_smul, mul_inv_cancel₀ hν_pos.ne', one_smul]
  refine ⟨D, hD_eval, le_antisymm ?_ (tensorNuclearNorm_le_growthFactor_of_isDecompOf hD_eval)⟩
  rw [BilinearDecomp.growthFactor_def]
  have hgf_eq :
      ∑ j : Fin (Fintype.card ι), ‖D.φ j‖ * ‖D.ψ j‖ * ‖D.w j‖ =
        ∑ i : ι, ‖(p i).1‖ * ‖(p i).2.1‖ * (ν * w i * ‖(p i).2.2‖) := by
    refine Fintype.sum_equiv e.symm _ _ fun j ↦ ?_
    have hcoeff_nonneg : 0 ≤ ν * w (e.symm j) := mul_nonneg hν_pos.le (hw_pos _).le
    simp only [D, norm_smul, Real.norm_of_nonneg hcoeff_nonneg]
  rw [hgf_eq]
  calc
    ∑ i : ι, ‖(p i).1‖ * ‖(p i).2.1‖ * (ν * w i * ‖(p i).2.2‖)
      ≤ ∑ i : ι, 1 * 1 * (ν * w i * 1) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h12 : ‖(p i).1‖ * ‖(p i).2.1‖ ≤ 1 * 1 :=
          mul_le_mul (hp1 i) (hp2 i) (norm_nonneg _) zero_le_one
        have h3 : ν * w i * ‖(p i).2.2‖ ≤ ν * w i * 1 :=
          mul_le_mul_of_nonneg_left (hp3 i) (mul_nonneg hν_pos.le (hw_pos i).le)
        exact mul_le_mul h12 h3 (mul_nonneg (mul_nonneg hν_pos.le (hw_pos i).le) (norm_nonneg _))
          (mul_nonneg zero_le_one zero_le_one)
    _ = ν * ∑ i : ι, w i := by
        simp only [one_mul, mul_one, Finset.mul_sum]
    _ = ν := by rw [hw_sum, mul_one]

/-- On finite-dimensional real normed spaces, `tensorNuclearNorm B` is the minimum (least element)
of `growthFactorSet B`. -/
theorem isLeast_growthFactorSet (B : U →L[ℝ] V →L[ℝ] W) :
    IsLeast (growthFactorSet B) (tensorNuclearNorm B) :=
  let ⟨D, hD_eval, hD_gf⟩ := exists_isNuclearDecompOf B
  ⟨⟨D, hD_eval, hD_gf⟩, fun _ ⟨_, hD', hr⟩ ↦
    hr ▸ tensorNuclearNorm_le_growthFactor_of_isDecompOf hD'⟩

end Attainment

section Witnesses

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: a rank-one decomposition of a nonzero
rank-one bilinear map is nuclear-optimal. -/
private theorem exists_isNuclearDecompOf_witness :
    ∃ (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2))
      (D : BilinearDecomp (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2))),
      B ≠ 0 ∧ D.IsNuclearDecompOf B := by
  let e₀ := euclideanVec2 1 0
  let φ := euclideanLinearFunctional e₀
  refine ⟨rankOneBilin φ φ e₀, BilinearDecomp.single φ φ e₀, ?_,
    by simp [BilinearDecomp.isNuclearDecompOf_iff]⟩
  intro h
  have h0 : (rankOneBilin φ φ e₀) e₀ e₀ = 0 := by simp [h]
  have h1 : ((rankOneBilin φ φ e₀) e₀ e₀).ofLp 0 = 1 := by
    simp [e₀, φ, norm_sq_euclideanVec2]
  rw [h0] at h1
  norm_num at h1

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: a valid decomposition of a nonzero rank-one
bilinear map that strictly fails nuclear optimality (growth factor `3 > 1`). -/
private theorem exists_isDecompOf_not_isNuclearDecompOf_witness :
    ∃ (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2))
      (D : BilinearDecomp (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2))),
      D.IsDecompOf B ∧ ¬ D.IsNuclearDecompOf B := by
  let e₀ := euclideanVec2 1 0
  let φ := euclideanLinearFunctional e₀
  let S := BilinearDecomp.single φ φ e₀
  let D := (S.add S).add (BilinearDecomp.single (-φ) φ e₀)
  refine ⟨rankOneBilin φ φ e₀, D, ?_, ?_⟩
  · rw [BilinearDecomp.isDecompOf_iff]
    simp [D, S]
  · intro h
    have hgf := h.2
    have he₀ : ‖e₀‖ = 1 := by
      rw [norm_euclideanVec2]
      norm_num
    simp only [D, S, BilinearDecomp.growthFactor_add, BilinearDecomp.growthFactor_single,
      norm_neg, tensorNuclearNorm_rankOneBilin, φ, norm_euclideanLinearFunctional, he₀] at hgf
    norm_num at hgf

end Witnesses

end PaperLib.BilinearTensor
