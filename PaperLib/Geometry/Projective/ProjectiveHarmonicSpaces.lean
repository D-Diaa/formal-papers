/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.ProjectiveZonalHarmonics
public import PaperLib.Geometry.Projective.OctonionicProjectiveMeasure
public import PaperLib.Geometry.Projective.ProjectiveMetricMeasure

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic

/-!
# Compact Projective Harmonic Space Instances and Spectral Multiplicities

This module instantiates `ProjectiveZonal.CompactProjectiveHarmonicSpace` for all four families of
compact rank-one symmetric projective spaces (two-point homogeneous projective spaces):

1. Real projective spaces `ℝℙ^n` (`1 ≤ n`, `α = (n - 2) / 2`, `β = -1 / 2`),
2. Complex projective spaces `ℂℙ^n` (`1 ≤ n`, `α = n - 1`, `β = 0`),
3. Quaternionic projective spaces `ℍℙ^n` (`1 ≤ n`, `α = 2n - 1`, `β = 1`),
4. The octonionic projective (Cayley) plane `𝕆ℙ²` (`α = 7`, `β = 3`).

In addition, it establishes closed-form formulas for the radial Laplace--Beltrami eigenvalues
(`PaperLib.ProjectiveSpaceMetric.realProjective_eigenvalue`,
`PaperLib.ProjectiveSpaceMetric.complexProjective_eigenvalue`,
`PaperLib.ProjectiveSpaceMetric.quaternionicProjective_eigenvalue`,
`PaperLib.ProjectiveSpaceMetric.octonionicProjective_eigenvalue`) and the Jacobi spectral
multiplicities `Polynomial.projJacobiMult α β k` across all four families. All proofs use only
the standard Lean axioms.

## Main definitions

* `PaperLib.ProjectiveSpaceMetric.realProjectiveHarmonicSpace`,
  `PaperLib.ProjectiveSpaceMetric.complexProjectiveHarmonicSpace`,
  `PaperLib.ProjectiveSpaceMetric.quaternionicProjectiveHarmonicSpace`,
  `PaperLib.ProjectiveSpaceMetric.octonionicProjectiveHarmonicSpace`: canonical
  `ProjectiveZonal.CompactProjectiveHarmonicSpace` structures on `ℝℙ^n`, `ℂℙ^n`, `ℍℙ^n`,
  and `𝕆ℙ²`.

## Main results

* `PaperLib.ProjectiveSpaceMetric.realProjective_eigenvalue`,
  `PaperLib.ProjectiveSpaceMetric.complexProjective_eigenvalue`,
  `PaperLib.ProjectiveSpaceMetric.quaternionicProjective_eigenvalue`,
  `PaperLib.ProjectiveSpaceMetric.octonionicProjective_eigenvalue`: radial Laplace--Beltrami
  eigenvalues across all four projective families.
* `PaperLib.ProjectiveSpaceMetric.projJacobiMult_nat`,
  `PaperLib.ProjectiveSpaceMetric.projJacobiMult_realProjective`,
  `PaperLib.ProjectiveSpaceMetric.projJacobiMult_realProjectiveOne`,
  `PaperLib.ProjectiveSpaceMetric.projJacobiMult_complexProjective`,
  `PaperLib.ProjectiveSpaceMetric.projJacobiMult_quaternionicProjective`,
  `PaperLib.ProjectiveSpaceMetric.projJacobiMult_octonionicProjective`: closed-form Jacobi
  spectral multiplicities.

## References

* A. L. Besse, *Manifolds All of Whose Geodesics Are Closed*, Springer, 1978,
  doi:10.1007/978-3-642-61876-5.
* S. Helgason, *Groups and Geometric Analysis*, American Mathematical Society, 2000,
  doi:10.1090/surv/083.
-/

public section

open Filter MeasureTheory Metric ProjectiveSpaceMetric Set
open scoped BigOperators ENNReal NNReal OctonionicProjectivePlane ProjectiveSpaceMetric
  RealInnerProductSpace

namespace PaperLib.ProjectiveSpaceMetric

noncomputable section

/-! ### 1. Scoped Fubini--Study MetricSpace Instances on Projective Spaces -/

attribute [scoped instance] realProjectiveMetricSpace
attribute [scoped instance] complexProjectiveMetricSpace
attribute [scoped instance] quaternionicProjectiveMetricSpace

/-! ### 2. The Four Canonical `CompactProjectiveHarmonicSpace` Structures -/

section CanonicalSpaces

/-- Canonical `CompactProjectiveHarmonicSpace` structure on `ℝℙ^n` (`1 ≤ n`), with Jacobi
parameters `α = (n - 2) / 2`, `β = -1 / 2` and invariant probability measure
`realProjectiveMeasure n`. -/
def realProjectiveHarmonicSpace {n : ℕ} (hn : 1 ≤ n) :
    ProjectiveZonal.CompactProjectiveHarmonicSpace (TauCeti.RealProjectiveSpace n) where
  σ := realProjectiveMeasure n
  isProbabilityMeasure_σ := isProbabilityMeasure_realProjectiveMeasure n
  E := EuclideanSpace ℝ (Fin ((n + 1) ^ 2))
  embed := realEmbed n
  continuous_embed := continuous_realEmbed n
  injective_embed := injective_realEmbed n
  inner_embed_eq_cos_sq := inner_realEmbed n
  dist_le_pi_div_two := realDist_le_pi_div_two
  α := ((n : ℝ) - 2) / 2
  β := -1 / 2
  neg_half_le_α := by have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; linarith
  neg_half_le_β := le_rfl
  β_le_α := by have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; linarith
  geodesic := realGeodesicPoint hn
  dist_geodesic θ hθ := realDist_geodesicPoint hn hθ
  e₀ := realE₀ hn
  e₁ := realE₁ hn
  e₂ := realE₂ hn
  embed_geodesic := realEmbed_geodesicPoint hn
  signFlip :=
    { toFun := realAction (realSignFlip hn)
      invFun := realAction (realSignFlip hn)⁻¹
      left_inv := fun a ↦ by rw [← realAction_mul, inv_mul_cancel, realAction_one]
      right_inv := fun a ↦ by rw [← realAction_mul, mul_inv_cancel, realAction_one] }
  signFlipLin := realEmbedAction (realSignFlip hn)
  signFlip_geodesic θ := (realAction_realSignFlip_geodesicPoint hn θ).2
  embed_signFlip := realEmbed_realAction (realSignFlip hn)
  twoPointHomogeneous _ _ _ _ h := real_twoPoint_homogeneous h
  zonalIntegral y f hf_meas _ := by
    change ∫ x, f (realDist y x) ∂realProjectiveMeasure n = _
    rw [integral_realDist_eq hn y hf_meas,
      show ((n : ℝ) - 2) / 2 + -1 / 2 + 2 = ((n + 1 : ℕ) : ℝ) / 2 by push_cast; ring,
      show ((n : ℝ) - 2) / 2 + 1 = (n : ℝ) / 2 by ring,
      show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, mul_comm (Real.Gamma ((n : ℝ) / 2)),
      show 2 * (((n : ℝ) - 2) / 2) + 1 = ((n - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub hn, Nat.cast_one]; ring,
      show (2 : ℝ) * (-1 / 2) + 1 = 0 by norm_num]
    congr 1
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      rw [Real.rpow_natCast, Real.rpow_zero, mul_one]

@[simp]
theorem realProjectiveHarmonicSpace_α {n : ℕ} (hn : 1 ≤ n) :
    (realProjectiveHarmonicSpace hn).α = ((n : ℝ) - 2) / 2 := by rw [realProjectiveHarmonicSpace]

@[simp]
theorem realProjectiveHarmonicSpace_β {n : ℕ} (hn : 1 ≤ n) :
    (realProjectiveHarmonicSpace hn).β = -1 / 2 := by rw [realProjectiveHarmonicSpace]

@[simp]
theorem realProjectiveHarmonicSpace_σ {n : ℕ} (hn : 1 ≤ n) :
    (realProjectiveHarmonicSpace hn).σ = realProjectiveMeasure n := by
  rw [realProjectiveHarmonicSpace]

/-- Canonical `CompactProjectiveHarmonicSpace` structure on `ℂℙ^n` (`1 ≤ n`), with Jacobi
parameters `α = n - 1`, `β = 0` and invariant probability measure `complexProjectiveMeasure n`. -/
def complexProjectiveHarmonicSpace {n : ℕ} (hn : 1 ≤ n) :
    ProjectiveZonal.CompactProjectiveHarmonicSpace (TauCeti.ComplexProjectiveSpace n) where
  σ := complexProjectiveMeasure n
  isProbabilityMeasure_σ := isProbabilityMeasure_complexProjectiveMeasure n
  E := EuclideanSpace ℝ (Fin (2 * (n + 1) ^ 2))
  embed := complexEmbed n
  continuous_embed := continuous_complexEmbed n
  injective_embed := injective_complexEmbed n
  inner_embed_eq_cos_sq := inner_complexEmbed n
  dist_le_pi_div_two := TauCeti.ComplexProjectiveSpace.fubiniStudyDist_le_pi_div_two
  α := (n : ℝ) - 1
  β := 0
  neg_half_le_α := by have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; linarith
  neg_half_le_β := by norm_num
  β_le_α := by have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; linarith
  geodesic := complexGeodesicPoint hn
  dist_geodesic θ hθ := complexDist_geodesicPoint hn hθ
  e₀ := complexE₀ hn
  e₁ := complexE₁ hn
  e₂ := complexE₂ hn
  embed_geodesic := complexEmbed_geodesicPoint hn
  signFlip := MulAction.toPerm (complexSignFlip hn)
  signFlipLin := complexEmbedAction (complexSignFlip hn)
  signFlip_geodesic θ := (smul_complexSignFlip_geodesicPoint hn θ).2
  embed_signFlip := complexEmbed_smul (complexSignFlip hn)
  twoPointHomogeneous _ _ _ _ h := complex_twoPoint_homogeneous h
  zonalIntegral y f hf_meas _ := by
    change ∫ x, f (TauCeti.ComplexProjectiveSpace.fubiniStudyDist y x)
      ∂complexProjectiveMeasure n = _
    rw [integral_complexDist_eq hn y hf_meas]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hgn : Real.Gamma (n : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hn_pos).ne'
    have hconst :
        2 * Real.Gamma ((n : ℝ) - 1 + 0 + 2) /
            (Real.Gamma ((n : ℝ) - 1 + 1) * Real.Gamma ((0 : ℝ) + 1)) =
          2 * (n : ℝ) := by
      rw [show (n : ℝ) - 1 + 0 + 2 = (n : ℝ) + 1 by ring,
        show (n : ℝ) - 1 + 1 = (n : ℝ) by ring, zero_add, Real.Gamma_one, mul_one,
        Real.Gamma_add_one hn_pos.ne']
      field_simp [hgn]
    rw [hconst,
      show 2 * ((n : ℝ) - 1) + 1 = ((2 * n - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring,
      show (2 : ℝ) * 0 + 1 = 1 by norm_num]
    congr 1
    exact intervalIntegral.integral_congr fun θ _ ↦ by rw [Real.rpow_natCast, Real.rpow_one]

@[simp]
theorem complexProjectiveHarmonicSpace_α {n : ℕ} (hn : 1 ≤ n) :
    (complexProjectiveHarmonicSpace hn).α = (n : ℝ) - 1 := by rw [complexProjectiveHarmonicSpace]

@[simp]
theorem complexProjectiveHarmonicSpace_β {n : ℕ} (hn : 1 ≤ n) :
    (complexProjectiveHarmonicSpace hn).β = 0 := by rw [complexProjectiveHarmonicSpace]

@[simp]
theorem complexProjectiveHarmonicSpace_σ {n : ℕ} (hn : 1 ≤ n) :
    (complexProjectiveHarmonicSpace hn).σ = complexProjectiveMeasure n := by
  rw [complexProjectiveHarmonicSpace]

/-- Canonical `CompactProjectiveHarmonicSpace` structure on `ℍℙ^n` (`1 ≤ n`), with Jacobi
parameters `α = 2n - 1`, `β = 1` and invariant probability measure
`quaternionicProjectiveMeasure n`. -/
def quaternionicProjectiveHarmonicSpace {n : ℕ} (hn : 1 ≤ n) :
    ProjectiveZonal.CompactProjectiveHarmonicSpace (TauCeti.QuaternionicProjectiveSpace n) where
  σ := quaternionicProjectiveMeasure n
  isProbabilityMeasure_σ := isProbabilityMeasure_quaternionicProjectiveMeasure n
  E := EuclideanSpace ℝ (Fin (4 * (n + 1) ^ 2))
  embed := quaternionicEmbed n
  continuous_embed := continuous_quaternionicEmbed n
  injective_embed := injective_quaternionicEmbed n
  inner_embed_eq_cos_sq := inner_quaternionicEmbed n
  dist_le_pi_div_two := quaternionicDist_le_pi_div_two
  α := 2 * (n : ℝ) - 1
  β := 1
  neg_half_le_α := by have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; linarith
  neg_half_le_β := by norm_num
  β_le_α := by have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; linarith
  geodesic := quaternionicGeodesicPoint hn
  dist_geodesic θ hθ := quaternionicDist_geodesicPoint hn hθ
  e₀ := quaternionicE₀ hn
  e₁ := quaternionicE₁ hn
  e₂ := quaternionicE₂ hn
  embed_geodesic := quaternionicEmbed_geodesicPoint hn
  signFlip := MulAction.toPerm (quaternionicSignFlip hn)
  signFlipLin := quaternionicEmbedAction (quaternionicSignFlip hn)
  signFlip_geodesic θ := (smul_quaternionicSignFlip_geodesicPoint hn θ).2
  embed_signFlip := quaternionicEmbed_smul (quaternionicSignFlip hn)
  twoPointHomogeneous _ _ _ _ h := quaternionic_twoPoint_homogeneous h
  zonalIntegral y f hf_meas _ := by
    change ∫ x, f (quaternionicDist y x) ∂quaternionicProjectiveMeasure n = _
    rw [integral_quaternionicDist_eq hn y hf_meas]
    have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
    have hgn : Real.Gamma (2 * (n : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hn_pos).ne'
    have hconst :
        2 * Real.Gamma (2 * (n : ℝ) - 1 + 1 + 2) /
            (Real.Gamma (2 * (n : ℝ) - 1 + 1) * Real.Gamma ((1 : ℝ) + 1)) =
          4 * (n : ℝ) * (2 * (n : ℝ) + 1) := by
      rw [show 2 * (n : ℝ) - 1 + 1 + 2 = (2 * (n : ℝ) + 1) + 1 by ring,
        show 2 * (n : ℝ) - 1 + 1 = 2 * (n : ℝ) by ring,
        show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, mul_one,
        Real.Gamma_add_one (by linarith), Real.Gamma_add_one hn_pos.ne']
      field_simp [hgn]; ring
    rw [hconst,
      show 2 * (2 * (n : ℝ) - 1) + 1 = ((4 * n - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring,
      show (2 : ℝ) * 1 + 1 = ((3 : ℕ) : ℝ) by norm_num]
    congr 1
    exact intervalIntegral.integral_congr fun θ _ ↦ by rw [Real.rpow_natCast, Real.rpow_natCast]

@[simp]
theorem quaternionicProjectiveHarmonicSpace_α {n : ℕ} (hn : 1 ≤ n) :
    (quaternionicProjectiveHarmonicSpace hn).α = 2 * (n : ℝ) - 1 := by
  rw [quaternionicProjectiveHarmonicSpace]

@[simp]
theorem quaternionicProjectiveHarmonicSpace_β {n : ℕ} (hn : 1 ≤ n) :
    (quaternionicProjectiveHarmonicSpace hn).β = 1 := by
  rw [quaternionicProjectiveHarmonicSpace]

@[simp]
theorem quaternionicProjectiveHarmonicSpace_σ {n : ℕ} (hn : 1 ≤ n) :
    (quaternionicProjectiveHarmonicSpace hn).σ = quaternionicProjectiveMeasure n := by
  rw [quaternionicProjectiveHarmonicSpace]

private def octJordanAutEquiv (Φ : OctonionicProjectivePlane.JordanAut) :
    OctonionicProjectivePlane.CayleyPlane ≃ OctonionicProjectivePlane.CayleyPlane where
  toFun := Φ.toPlane
  invFun := Φ.symm.toPlane
  left_inv := Φ.toPlane_symm_apply
  right_inv := Φ.toPlane_apply_symm

private def octJordanAutEmbedAction (Φ : OctonionicProjectivePlane.JordanAut) :
    EuclideanSpace ℝ (Fin 27) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 27) where
  toLinearEquiv :=
    OctonionicProjectivePlane.frobCoordEquiv.symm.trans
      (Φ.toLinearEquiv.trans OctonionicProjectivePlane.frobCoordEquiv)
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖OctonionicProjectivePlane.frobCoordEquiv
        (Φ (OctonionicProjectivePlane.frobCoordEquiv.symm v))‖ ^ 2 = ‖v‖ ^ 2
    rw [OctonionicProjectivePlane.norm_sq_frobCoordEquiv, Φ.map_frobInner,
      ← OctonionicProjectivePlane.norm_sq_frobCoordEquiv, LinearEquiv.apply_symm_apply]

private lemma octJordanAutEmbedAction_embed (Φ : OctonionicProjectivePlane.JordanAut)
    (P : OctonionicProjectivePlane.CayleyPlane) :
    OctonionicProjectivePlane.embed (Φ.toPlane P) =
      octJordanAutEmbedAction Φ (OctonionicProjectivePlane.embed P) := by
  change OctonionicProjectivePlane.embed (Φ.toPlane P) =
    OctonionicProjectivePlane.frobCoordEquiv
      (Φ (OctonionicProjectivePlane.frobCoordEquiv.symm (OctonionicProjectivePlane.embed P)))
  rw [OctonionicProjectivePlane.embed_def, OctonionicProjectivePlane.embed_def,
    LinearEquiv.symm_apply_apply, Φ.toPlane_coe]

private def octE₀ : EuclideanSpace ℝ (Fin 27) :=
  OctonionicProjectivePlane.frobCoordEquiv ⟨![1, 0, 0], ![0, 0, 0]⟩

private def octE₁ : EuclideanSpace ℝ (Fin 27) :=
  OctonionicProjectivePlane.frobCoordEquiv ⟨![0, 1, 0], ![0, 0, 0]⟩

private def octE₂ : EuclideanSpace ℝ (Fin 27) :=
  OctonionicProjectivePlane.frobCoordEquiv ⟨![0, 0, 0], ![0, 0, 1]⟩

private lemma oct_embed_geodesicPoint (θ : ℝ) :
    OctonionicProjectivePlane.embed (OctonionicProjectivePlane.geodesicPoint θ) =
      Real.cos θ ^ 2 • octE₀ + Real.sin θ ^ 2 • octE₁ + (Real.sin θ * Real.cos θ) • octE₂ := by
  rw [OctonionicProjectivePlane.embed_def, octE₀, octE₁, octE₂,
    ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
  congr 1
  refine TauCeti.CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
    fin_cases i <;> simp

private lemma integral_zonal_octonionic_measurable (Q : OctonionicProjectivePlane.CayleyPlane)
    {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ P, f (OctonionicProjectivePlane.octonionicDist Q P)
        ∂OctonionicProjectivePlane.octonionicProjectiveMeasure =
      (2 * Real.Gamma 12 / (Real.Gamma 8 * Real.Gamma 4)) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ * Real.sin θ ^ 15 * Real.cos θ ^ 7 := by
  have hmeas_d : AEMeasurable (OctonionicProjectivePlane.octonionicDist Q)
      OctonionicProjectivePlane.octonionicProjectiveMeasure :=
    (OctonionicProjectivePlane.continuous_octonionicDist.comp
      (continuous_const.prodMk continuous_id)).measurable.aemeasurable
  rw [← integral_map hmeas_d hf.aestronglyMeasurable,
    OctonionicProjectivePlane.map_octonionicDist_octonionicProjectiveMeasure,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with θ hθ
  rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, Real.pi_pos])
  have hcos := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hnonneg : 0 ≤ (2 * Real.Gamma 12 / (Real.Gamma 8 * Real.Gamma 4)) *
      Real.sin θ ^ 15 * Real.cos θ ^ 7 := by
    rw [OctonionicProjectivePlane.octZonalConst_eq]; positivity
  rw [ENNReal.toReal_ofReal hnonneg, smul_eq_mul]; ring

/-- Canonical `CompactProjectiveHarmonicSpace` structure on the octonionic projective (Cayley)
plane `𝕆ℙ²`, with Jacobi parameters `α = 7`, `β = 3` and invariant probability measure
`OctonionicProjectivePlane.octonionicProjectiveMeasure`. -/
def octonionicProjectiveHarmonicSpace :
    ProjectiveZonal.CompactProjectiveHarmonicSpace OctonionicProjectivePlane.CayleyPlane where
  σ := OctonionicProjectivePlane.octonionicProjectiveMeasure
  E := EuclideanSpace ℝ (Fin 27)
  embed := OctonionicProjectivePlane.embed
  continuous_embed := OctonionicProjectivePlane.continuous_embed
  injective_embed := OctonionicProjectivePlane.injective_embed
  inner_embed_eq_cos_sq P Q := by
    rw [OctonionicProjectivePlane.dist_eq_octonionicDist,
      OctonionicProjectivePlane.inner_embed_eq_cos_sq]
  dist_le_pi_div_two P Q := by
    rw [OctonionicProjectivePlane.dist_eq_octonionicDist]
    exact OctonionicProjectivePlane.octonionicDist_le_pi_div_two P Q
  α := 7
  β := 3
  neg_half_le_α := by norm_num
  neg_half_le_β := by norm_num
  β_le_α := by norm_num
  geodesic := OctonionicProjectivePlane.geodesicPoint
  dist_geodesic θ hθ := by
    rw [OctonionicProjectivePlane.dist_eq_octonionicDist,
      OctonionicProjectivePlane.geodesicPoint_zero,
      OctonionicProjectivePlane.octonionicDist_basePoint_geodesicPoint hθ.1 hθ.2]
  e₀ := octE₀
  e₁ := octE₁
  e₂ := octE₂
  embed_geodesic := oct_embed_geodesicPoint
  signFlip := octJordanAutEquiv OctonionicProjectivePlane.signFlipAut
  signFlipLin := octJordanAutEmbedAction OctonionicProjectivePlane.signFlipAut
  signFlip_geodesic := OctonionicProjectivePlane.signFlipAut_toPlane_geodesicPoint
  embed_signFlip := octJordanAutEmbedAction_embed OctonionicProjectivePlane.signFlipAut
  twoPointHomogeneous P₁ P₂ Q₁ Q₂ h := by
    rw [OctonionicProjectivePlane.dist_eq_octonionicDist,
      OctonionicProjectivePlane.dist_eq_octonionicDist] at h
    obtain ⟨Φ, hΦ_gen, h1, h2⟩ :=
      OctonionicProjectivePlane.octonionic_exists_generatedJordanAut_pair_eq h
    refine ⟨octJordanAutEquiv Φ, octJordanAutEmbedAction Φ, h1, h2, fun a b ↦ ?_,
      OctonionicProjectivePlane.measurePreserving_toPlane_of_isGeneratedJordanAut hΦ_gen,
      octJordanAutEmbedAction_embed Φ⟩
    simp only [OctonionicProjectivePlane.dist_eq_octonionicDist, octJordanAutEquiv,
      Equiv.coe_fn_mk, OctonionicProjectivePlane.octonionicDist_toPlane]
  zonalIntegral Q f hf_meas _ := by
    simp_rw [OctonionicProjectivePlane.dist_eq_octonionicDist]
    rw [integral_zonal_octonionic_measurable Q hf_meas,
      show (7 : ℝ) + 3 + 2 = 12 by norm_num, show (7 : ℝ) + 1 = 8 by norm_num,
      show (3 : ℝ) + 1 = 4 by norm_num, show (2 : ℝ) * 7 + 1 = ((15 : ℕ) : ℝ) by norm_num,
      show (2 : ℝ) * 3 + 1 = ((7 : ℕ) : ℝ) by norm_num]
    congr 1
    exact intervalIntegral.integral_congr fun θ _ ↦ by rw [Real.rpow_natCast, Real.rpow_natCast]

@[simp]
theorem octonionicProjectiveHarmonicSpace_α : octonionicProjectiveHarmonicSpace.α = 7 := by
  rw [octonionicProjectiveHarmonicSpace]

@[simp]
theorem octonionicProjectiveHarmonicSpace_β : octonionicProjectiveHarmonicSpace.β = 3 := by
  rw [octonionicProjectiveHarmonicSpace]

@[simp]
theorem octonionicProjectiveHarmonicSpace_σ :
    octonionicProjectiveHarmonicSpace.σ =
      OctonionicProjectivePlane.octonionicProjectiveMeasure := by
  rw [octonionicProjectiveHarmonicSpace]

end CanonicalSpaces

/-! ### 3. Closed-Form Eigenvalues and Jacobi Spectral Multiplicities -/

section SpectralFormulas

/-- Radial Laplace--Beltrami eigenvalue on `ℝℙ^{d-1}` (`α = (d - 3) / 2`, `β = -1 / 2`). -/
theorem realProjective_eigenvalue (d k : ℕ) :
    4 * (k : ℝ) * ((k : ℝ) + ((d : ℝ) - 3) / 2 + (-1 / 2) + 1) =
      2 * (k : ℝ) * (2 * (k : ℝ) + (d : ℝ) - 2) := by ring

/-- Radial Laplace--Beltrami eigenvalue on `ℂℙ^{d-1}` (`α = d - 2`, `β = 0`). -/
theorem complexProjective_eigenvalue (d k : ℕ) :
    4 * (k : ℝ) * ((k : ℝ) + ((d : ℝ) - 2) + 0 + 1) =
      4 * (k : ℝ) * ((k : ℝ) + (d : ℝ) - 1) := by ring

/-- Radial Laplace--Beltrami eigenvalue on `ℍℙ^{d-1}` (`α = 2d - 3`, `β = 1`). -/
theorem quaternionicProjective_eigenvalue (d k : ℕ) :
    4 * (k : ℝ) * ((k : ℝ) + (2 * (d : ℝ) - 3) + 1 + 1) =
      4 * (k : ℝ) * ((k : ℝ) + 2 * (d : ℝ) - 1) := by ring

/-- Radial Laplace--Beltrami eigenvalue on `𝕆ℙ²` (`α = 7`, `β = 3`). -/
theorem octonionicProjective_eigenvalue (k : ℕ) :
    4 * (k : ℝ) * ((k : ℝ) + 7 + 3 + 1) = 4 * (k : ℝ) * ((k : ℝ) + 11) := by ring

private lemma fac_ne_zero (m : ℕ) : (m.factorial : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)

private lemma ascPochhammer_eval_nat_add_one (a m : ℕ) :
    (ascPochhammer ℝ m).eval ((a : ℝ) + 1) =
      ((a + m).factorial : ℝ) / (a.factorial : ℝ) := by
  induction m with
  | zero => simp [fac_ne_zero a]
  | succ j ih =>
    rw [ascPochhammer_succ_eval, ih, show a + (j + 1) = (a + j) + 1 by omega, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    field_simp [fac_ne_zero a]; ring

private lemma ascPochhammer_duplication (x : ℝ) (m : ℕ) :
    (2 : ℝ) ^ (2 * m) * (ascPochhammer ℝ m).eval x * (ascPochhammer ℝ m).eval (x + 1 / 2) =
      (ascPochhammer ℝ (2 * m)).eval (2 * x) := by
  induction m with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, ascPochhammer_succ_eval,
      ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval, ← ih]
    push_cast; rw [pow_succ, pow_succ]; ring

private lemma ascPochhammer_mul_shift (x : ℝ) (m : ℕ) :
    x * (ascPochhammer ℝ m).eval (x + 1) = (ascPochhammer ℝ (m + 1)).eval x := by
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]

/-- General closed-form multiplicity formula for integer Jacobi parameters `a, b : ℕ`. -/
theorem projJacobiMult_nat (a b k : ℕ) :
    Polynomial.projJacobiMult (a : ℝ) (b : ℝ) k =
      ((2 * (k : ℝ) + (a : ℝ) + (b : ℝ) + 1) * (a.factorial : ℝ) * (b.factorial : ℝ) /
        ((a + b + 1).factorial : ℝ)) *
        (Nat.choose (k + a + b) a : ℝ) * (Nat.choose (k + a) a : ℝ) := by
  cases k with
  | zero =>
    rw [Polynomial.projJacobiMult_zero, zero_add, Nat.choose_self, Nat.cast_one, mul_one,
      Nat.cast_choose ℝ (Nat.le_add_right a b), Nat.add_sub_cancel_left,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    push_cast
    have hpos : (a : ℝ) + (b : ℝ) + 1 ≠ 0 := by positivity
    field_simp [fac_ne_zero a, fac_ne_zero b, fac_ne_zero (a + b), hpos]; ring
  | succ m =>
    rw [Polynomial.projJacobiMult_succ]
    have h1 : (ascPochhammer ℝ m).eval ((a : ℝ) + (b : ℝ) + 2) =
        ((a + b + 1 + m).factorial : ℝ) / ((a + b + 1).factorial : ℝ) := by
      simpa [Nat.cast_add, add_assoc, show (1 : ℝ) + 1 = 2 by norm_num] using
        ascPochhammer_eval_nat_add_one (a + b + 1) m
    rw [h1, ascPochhammer_eval_nat_add_one a (m + 1), ascPochhammer_eval_nat_add_one b (m + 1),
      Nat.cast_choose ℝ (by omega : a ≤ m + 1 + a + b),
      Nat.cast_choose ℝ (by omega : a ≤ m + 1 + a),
      show m + 1 + a + b - a = b + (m + 1) by omega,
      show m + 1 + a - a = m + 1 by omega,
      show a + b + 1 + m = m + 1 + a + b by omega,
      show a + (m + 1) = m + 1 + a by omega]
    push_cast
    field_simp [fac_ne_zero a, fac_ne_zero b, fac_ne_zero (a + b + 1),
      fac_ne_zero (m + 1), fac_ne_zero (b + (m + 1))]

/-- Exact multiplicity formula on `ℝℙ^{d-1}` for `d ≥ 3` (`α = (d - 3) / 2`, `β = -1 / 2`). -/
theorem projJacobiMult_realProjective {d : ℕ} (hd : 3 ≤ d) (k : ℕ) :
    Polynomial.projJacobiMult (((d : ℝ) - 3) / 2) (-1 / 2) k =
      ((4 * (k : ℝ) + (d : ℝ) - 2) / ((d : ℝ) - 2)) *
        (Nat.choose (2 * k + d - 3) (d - 3) : ℝ) := by
  have hd_cast : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd2 : (d : ℝ) - 2 ≠ 0 := by linarith
  cases k with
  | zero =>
    rw [Polynomial.projJacobiMult_zero, mul_zero, zero_add, Nat.choose_self, Nat.cast_one, mul_one]
    push_cast; field_simp [hd2]; ring
  | succ m =>
    rw [Polynomial.projJacobiMult_succ]
    set n := m + 1
    rw [show ((d : ℝ) - 3) / 2 + -1 / 2 + 2 = ((d : ℝ) - 2) / 2 + 1 by ring,
      show ((d : ℝ) - 3) / 2 + 1 = ((d : ℝ) - 2) / 2 + 1 / 2 by ring,
      show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
    have hsh := ascPochhammer_mul_shift (((d : ℝ) - 2) / 2) m
    have hdup_num := ascPochhammer_duplication (((d : ℝ) - 2) / 2) n
    have hdup_den := ascPochhammer_duplication (1 / 2 : ℝ) n
    rw [show 2 * (((d : ℝ) - 2) / 2) = ((d - 3 : ℕ) : ℝ) + 1 by
        rw [Nat.cast_sub hd, Nat.cast_ofNat]; ring,
      ascPochhammer_eval_nat_add_one (d - 3) (2 * n)] at hdup_num
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at hdup_den
    simp only [ascPochhammer_eval_one] at hdup_den
    rw [show 2 * n + d - 3 = d - 3 + 2 * n by omega,
      Nat.cast_choose ℝ (Nat.le_add_right (d - 3) (2 * n)),
      Nat.add_sub_cancel_left]
    have hpow : (2 : ℝ) ^ (2 * n) ≠ 0 := by positivity
    have hnum_eq :
        ((d : ℝ) - 2) / 2 * (ascPochhammer ℝ m).eval (((d : ℝ) - 2) / 2 + 1) *
            (ascPochhammer ℝ n).eval (((d : ℝ) - 2) / 2 + 1 / 2) =
          ((d - 3 + 2 * n).factorial : ℝ) / (((d - 3).factorial : ℝ) * (2 : ℝ) ^ (2 * n)) := by
      rw [hsh, eq_div_iff (mul_ne_zero (fac_ne_zero (d - 3)) hpow)]
      have htmp := congrArg (· * ((d - 3).factorial : ℝ)) hdup_num
      rw [div_mul_cancel₀ _ (fac_ne_zero (d - 3))] at htmp
      linear_combination htmp
    have hden_eq :
        (n.factorial : ℝ) * (ascPochhammer ℝ n).eval (1 / 2 : ℝ) =
          ((2 * n).factorial : ℝ) / (2 : ℝ) ^ (2 * n) := by
      rw [eq_div_iff hpow]; linear_combination hdup_den
    have hlin : 2 * ((m : ℝ) + 1) + ((d : ℝ) - 3) / 2 + -1 / 2 + 1 =
        (4 * (n : ℝ) + (d : ℝ) - 2) / 2 := by push_cast [n]; ring
    have hnum_div :
        (ascPochhammer ℝ m).eval (((d : ℝ) - 2) / 2 + 1) *
            (ascPochhammer ℝ n).eval (((d : ℝ) - 2) / 2 + 1 / 2) =
          ((d - 3 + 2 * n).factorial : ℝ) /
            ((((d : ℝ) - 2) / 2) * ((d - 3).factorial : ℝ) * (2 : ℝ) ^ (2 * n)) := by
      rw [eq_div_iff (mul_ne_zero (mul_ne_zero (div_ne_zero hd2 two_ne_zero)
        (fac_ne_zero (d - 3))) hpow)]
      have htmp := congrArg (· * (((d - 3).factorial : ℝ) * (2 : ℝ) ^ (2 * n))) hnum_eq
      rw [div_mul_cancel₀ _ (mul_ne_zero (fac_ne_zero (d - 3)) hpow)] at htmp
      linear_combination htmp
    rw [hlin, hden_eq, mul_assoc, hnum_div]
    field_simp [hd2, fac_ne_zero (d - 3), fac_ne_zero (2 * n), hpow]

/-- Exact multiplicity formula on `ℝℙ¹ ≃ S¹` (`α = -1 / 2`, `β = -1 / 2`). -/
theorem projJacobiMult_realProjectiveOne (k : ℕ) :
    Polynomial.projJacobiMult (-1 / 2) (-1 / 2) k = if k = 0 then 1 else 2 := by
  cases k with
  | zero => simp [Polynomial.projJacobiMult_zero]
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero m), Polynomial.projJacobiMult_succ,
      show (-1 / 2 : ℝ) + -1 / 2 + 2 = 1 by norm_num,
      show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
      ascPochhammer_eval_one, Nat.factorial_succ, Nat.cast_mul]
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hpoch : (ascPochhammer ℝ (m + 1)).eval (1 / 2 : ℝ) ≠ 0 := by
      have hdup := ascPochhammer_duplication (1 / 2 : ℝ) (m + 1)
      rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num,
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at hdup
      simp only [ascPochhammer_eval_one] at hdup
      intro h0; rw [h0, mul_zero, zero_mul] at hdup
      exact fac_ne_zero (2 * (m + 1)) hdup.symm
    push_cast
    field_simp [fac_ne_zero m, hm1, hpoch]; ring

/-- Exact multiplicity formula on `ℂℙ^{d-1}` for `d ≥ 2` (`α = d - 2`, `β = 0`). -/
theorem projJacobiMult_complexProjective {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    Polynomial.projJacobiMult ((d : ℝ) - 2) 0 k =
      ((2 * (k : ℝ) + (d : ℝ) - 1) / ((d : ℝ) - 1)) *
        ((Nat.choose (d + k - 2) (d - 2) : ℝ) ^ 2) := by
  have h := projJacobiMult_nat (d - 2) 0 k
  rw [Nat.cast_sub hd, Nat.cast_ofNat, Nat.cast_zero, add_zero] at h
  rw [h, Nat.factorial_zero, Nat.cast_one, mul_one,
    show d - 2 + 1 = (d - 2) + 1 by rfl, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_sub hd, Nat.cast_ofNat, Nat.cast_one,
    show k + (d - 2) = d + k - 2 by omega, sq,
    show (d : ℝ) - 2 + 1 = (d : ℝ) - 1 by ring]
  have hd_cast : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hd1, fac_ne_zero (d - 2)]; ring_nf

/-- Exact multiplicity formula on `ℍℙ^{d-1}` for `d ≥ 2` (`α = 2d - 3`, `β = 1`). -/
theorem projJacobiMult_quaternionicProjective {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    Polynomial.projJacobiMult (2 * (d : ℝ) - 3) 1 k =
      ((2 * (k : ℝ) + 2 * (d : ℝ) - 1) / ((2 * (d : ℝ) - 1) * (2 * (d : ℝ) - 2))) *
        (Nat.choose (k + 2 * d - 2) (2 * d - 3) : ℝ) *
        (Nat.choose (k + 2 * d - 3) (2 * d - 3) : ℝ) := by
  have h := projJacobiMult_nat (2 * d - 3) 1 k
  rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_one] at h
  rw [h, Nat.factorial_one, Nat.cast_one, mul_one,
    show 2 * d - 3 + 1 + 1 = (2 * d - 3 + 1) + 1 by rfl,
    Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul,
    show k + (2 * d - 3) + 1 = k + 2 * d - 2 by omega,
    show k + (2 * d - 3) = k + 2 * d - 3 by omega,
    show ((2 * d - 3 + 1 + 1 : ℕ) : ℝ) = 2 * (d : ℝ) - 1 by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring,
    show ((2 * d - 3 + 1 : ℕ) : ℝ) = 2 * (d : ℝ) - 2 by
      rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring]
  have hd_cast : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 : 2 * (d : ℝ) - 1 ≠ 0 := by linarith
  have h2 : 2 * (d : ℝ) - 2 ≠ 0 := by linarith
  field_simp [h1, h2, fac_ne_zero (2 * d - 3)]; ring

/-- Exact multiplicity formula on `𝕆ℙ²` (`α = 7`, `β = 3`). -/
theorem projJacobiMult_octonionicProjective (k : ℕ) :
    Polynomial.projJacobiMult 7 3 k =
      ((2 * (k : ℝ) + 11) / 1320) *
        (Nat.choose (k + 10) 7 : ℝ) * (Nat.choose (k + 7) 7 : ℝ) := by
  have h := projJacobiMult_nat 7 3 k
  norm_num [Nat.factorial] at h
  rw [h, show k + 7 + 3 = k + 10 by omega]; ring

end SpectralFormulas

end

end PaperLib.ProjectiveSpaceMetric
