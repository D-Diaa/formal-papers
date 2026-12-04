module

public import PaperLib.Geometry.Projective.OctonionicProjectivePlane

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Metric, Two-Point Homogeneity, and Topology on `𝕆ℙ²`

This module defines the Frobenius overlap and Fubini–Study geodesic distance on the octonionic
projective plane `OctonionicProjectivePlane.CayleyPlane` (`𝕆ℙ²`), proves two-point homogeneity
under the generated Jordan automorphism group `IsGeneratedJordanAut`, establishes the triangle
inequality and `MetricSpace CayleyPlane` structure, and proves that `embed` is a closed bilipschitz
embedding, yielding `CompactSpace CayleyPlane` and `SecondCountableTopology CayleyPlane`.
All results use only the standard Lean axioms.

## Main declarations

* `OctonionicProjectivePlane.octonionicOverlap`: Frobenius overlap `frobInner P.1 Q.1 ∈ [0, 1]`.
* `OctonionicProjectivePlane.octonionicDist`: Fubini–Study distance
  `Real.arccos (Real.sqrt (frobInner P.1 Q.1)) ∈ [0, π / 2]`.
* `OctonionicProjectivePlane.exists_generatedJordanAut_toPlane_eq_basePoint`: transitivity of
  `IsGeneratedJordanAut` on `CayleyPlane`.
* `OctonionicProjectivePlane.exists_generatedJordanAut_fix_basePoint_eq_geodesicPoint`:
  stabilizer transitivity on spheres around `basePoint`.
* `OctonionicProjectivePlane.octonionic_exists_generatedJordanAut_pair_eq`: two-point homogeneity
  of `CayleyPlane` under `IsGeneratedJordanAut`.
* `OctonionicProjectivePlane.octonionicDist_triangle`: triangle inequality for `octonionicDist`.
* `OctonionicProjectivePlane.instMetricSpaceCayleyPlane`: `MetricSpace CayleyPlane`.
* `OctonionicProjectivePlane.lipschitzWith_embed`,
  `OctonionicProjectivePlane.antilipschitzWith_embed`,
  `OctonionicProjectivePlane.isClosedEmbedding_embed`,
  `OctonionicProjectivePlane.instCompactSpaceCayleyPlane`,
  `OctonionicProjectivePlane.instSecondCountableTopologyCayleyPlane`,
  `OctonionicProjectivePlane.continuous_affineChartPoint`.
-/

public section

noncomputable section

open Metric Set Filter
open TauCeti TauCeti.CompactAlbertAlgebra TauCeti.DivisionOctonionReal
open scoped InnerProductSpace Topology

namespace OctonionicProjectivePlane

/-! ### Part 1: Overlap and Distance Definitions -/

/-- Frobenius overlap `frobInner P.1 Q.1` between two points of `CayleyPlane`. -/
def octonionicOverlap (P Q : CayleyPlane) : ℝ :=
  frobInner P.1 Q.1

/-- Definitional unfolding of `octonionicOverlap`. -/
theorem octonionicOverlap_def (P Q : CayleyPlane) :
    octonionicOverlap P Q = frobInner P.1 Q.1 := by
  rw [octonionicOverlap]

/-- Symmetry of `octonionicOverlap`. -/
theorem octonionicOverlap_symm (P Q : CayleyPlane) :
    octonionicOverlap P Q = octonionicOverlap Q P := by
  rw [octonionicOverlap_def, octonionicOverlap_def, frobInner_symm]

/-- Self-overlap `octonionicOverlap P P = 1`. -/
@[simp] theorem octonionicOverlap_self (P : CayleyPlane) :
    octonionicOverlap P P = 1 := by
  rw [octonionicOverlap_def, frobInner_def, mul_self P, trace_eq_one P]

/-- Invariance of `octonionicOverlap` under any `JordanAut`. -/
@[simp] theorem octonionicOverlap_toPlane (Φ : JordanAut) (P Q : CayleyPlane) :
    octonionicOverlap (Φ.toPlane P) (Φ.toPlane Q) = octonionicOverlap P Q := by
  rw [octonionicOverlap_def, octonionicOverlap_def, Φ.frobInner_toPlane]

/-- Overlap with `basePoint` on the left equals `P.1.diag 0`. -/
@[simp] theorem octonionicOverlap_basePoint_left (P : CayleyPlane) :
    octonionicOverlap basePoint P = P.1.diag 0 := by
  rw [octonionicOverlap_def, frobInner_basePoint_left]

/-- Overlap with `basePoint` on the right equals `P.1.diag 0`. -/
@[simp] theorem octonionicOverlap_basePoint_right (P : CayleyPlane) :
    octonionicOverlap P basePoint = P.1.diag 0 := by
  rw [octonionicOverlap_def, frobInner_basePoint_right]

/-- Fubini–Study geodesic distance `arccos √(frobInner P.1 Q.1)` on `CayleyPlane`, taking values in
`[0, π / 2]`. -/
def octonionicDist (P Q : CayleyPlane) : ℝ :=
  Real.arccos (Real.sqrt (frobInner P.1 Q.1))

/-- Definitional unfolding of `octonionicDist`. -/
theorem octonionicDist_def (P Q : CayleyPlane) :
    octonionicDist P Q = Real.arccos (Real.sqrt (frobInner P.1 Q.1)) := by
  rw [octonionicDist]

/-- Symmetry of `octonionicDist`. -/
theorem octonionicDist_symm (P Q : CayleyPlane) :
    octonionicDist P Q = octonionicDist Q P := by
  rw [octonionicDist_def, octonionicDist_def, frobInner_symm]

/-- Self-distance `octonionicDist P P = 0`. -/
@[simp] theorem octonionicDist_self (P : CayleyPlane) :
    octonionicDist P P = 0 := by
  rw [octonionicDist_def, frobInner_def, mul_self P, trace_eq_one P, Real.sqrt_one, Real.arccos_one]

/-- Invariance of `octonionicDist` under any `JordanAut`. -/
@[simp] theorem octonionicDist_toPlane (Φ : JordanAut) (P Q : CayleyPlane) :
    octonionicDist (Φ.toPlane P) (Φ.toPlane Q) = octonionicDist P Q := by
  rw [octonionicDist_def, octonionicDist_def, Φ.frobInner_toPlane]

/-- Nonnegativity of `octonionicDist`. -/
theorem octonionicDist_nonneg (P Q : CayleyPlane) :
    0 ≤ octonionicDist P Q := by
  rw [octonionicDist_def]
  exact Real.arccos_nonneg _

/-- Upper bound `octonionicDist P Q ≤ π / 2`. -/
theorem octonionicDist_le_pi_div_two (P Q : CayleyPlane) :
    octonionicDist P Q ≤ Real.pi / 2 := by
  rw [octonionicDist_def, ← Real.arccos_zero]
  exact Real.arccos_le_arccos (Real.sqrt_nonneg _)

/-- Fubini–Study distance from `basePoint` to `P` equals `arccos √(P.1.diag 0)`. -/
@[simp] theorem octonionicDist_basePoint_left (P : CayleyPlane) :
    octonionicDist basePoint P = Real.arccos (Real.sqrt (P.1.diag 0)) := by
  rw [octonionicDist_def, frobInner_basePoint_left]

/-- Fubini–Study distance from `P` to `basePoint` equals `arccos √(P.1.diag 0)`. -/
@[simp] theorem octonionicDist_basePoint_right (P : CayleyPlane) :
    octonionicDist P basePoint = Real.arccos (Real.sqrt (P.1.diag 0)) := by
  rw [octonionicDist_def, frobInner_basePoint_right]

/-- Arc-length parametrization of `geodesicPoint θ` for `θ ∈ [0, π / 2]`. -/
theorem octonionicDist_basePoint_geodesicPoint {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) :
    octonionicDist basePoint (geodesicPoint θ) = θ := by
  rw [octonionicDist_basePoint_left, geodesicPoint_diag, Matrix.cons_val_zero]
  have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩
  rw [Real.sqrt_sq hcos, Real.arccos_cos h0 (by linarith [Real.pi_pos])]

/-- Distance from `basePoint` to `affineChartPoint x y`. -/
theorem octonionicDist_basePoint_affineChartPoint (x y : DivisionOctonionReal) :
    octonionicDist basePoint (affineChartPoint x y) =
      Real.arccos (Real.sqrt (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2)⁻¹) := by
  rw [octonionicDist_basePoint_left, affineChartPoint_diag_zero]

/-! ### Part 2: Two-Point Homogeneity under `IsGeneratedJordanAut` -/

private theorem exists_unit_star_mul_eq_norm_smul_one (z : DivisionOctonionReal) :
    ∃ u : DivisionOctonionReal, ‖u‖ = 1 ∧ star u * z = ‖z‖ • (1 : DivisionOctonionReal) := by
  by_cases hz : z = 0
  · exact ⟨1, by simp, by simp [hz]⟩
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    refine ⟨‖z‖⁻¹ • z, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    · rw [CayleyDickson.star_smul, smul_mul_assoc, CayleyDickson.star_mul_self,
        ← CayleyDickson.norm_sq_eq_normSq, smul_smul]
      congr 1
      field_simp [hpos.ne']

private theorem triality1_toPlane_diagPoint_two (v : DivisionOctonionReal) (hv : ‖v‖ = 1) :
    (triality1 v hv).toPlane (diagPoint 2) = diagPoint 2 := by
  refine ext (CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
  · simp
  · match i with | 0 | 1 | 2 => simp

private theorem rot01Aut_toPlane_diagPoint_two (θ : ℝ) :
    (rot01Aut θ).toPlane (diagPoint 2) = diagPoint 2 := by
  refine ext (CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
  · match i with
    | 0 => simp [rot01Aut_diag]
    | 1 => simp [rot01Aut_diag]
    | 2 => simp
  · match i with
    | 0 => simp [rot01Aut_offDiag]
    | 1 => simp [rot01Aut_offDiag]
    | 2 => simp [rot01Aut_offDiag]

private theorem cycleAut_toPlane_basePoint :
    cycleAut.toPlane basePoint = diagPoint 2 := by
  refine ext (CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
  · match i with | 0 | 1 | 2 => simp
  · simp

private theorem exists_rot01_triality1_diag_one_eq_zero (P : CayleyPlane) :
    ∃ Φ : JordanAut, IsGeneratedJordanAut Φ ∧
      (Φ.toPlane P).1.diag 1 = 0 ∧ (Φ.toPlane P).1.diag 2 = P.1.diag 2 ∧
      Φ.toPlane (diagPoint 2) = diagPoint 2 := by
  obtain ⟨v, hv, hvz⟩ := exists_unit_star_mul_eq_norm_smul_one (P.1.offDiag 2)
  set P₁ : CayleyPlane := (triality1 v hv).toPlane P
  have hd0 : 0 ≤ P₁.1.diag 0 := diag_nonneg P₁ 0
  have hd1 : 0 ≤ P₁.1.diag 1 := diag_nonneg P₁ 1
  have hP1_d2 : P₁.1.diag 2 = P.1.diag 2 := by simp [P₁]
  have hP1_o2 : P₁.1.offDiag 2 = ‖P.1.offDiag 2‖ • (1 : DivisionOctonionReal) := by
    simpa [P₁] using hvz
  have hnorm_eq : ‖P.1.offDiag 2‖ = Real.sqrt (P₁.1.diag 0) * Real.sqrt (P₁.1.diag 1) := by
    have hsq : ‖P.1.offDiag 2‖ ^ 2 = P₁.1.diag 0 * P₁.1.diag 1 := by
      simpa [P₁] using norm_sq_offDiag_eq P 2
    rw [← Real.sqrt_mul hd0, ← hsq, Real.sqrt_sq (norm_nonneg _)]
  have htr : CayleyDickson.trace (P₁.1.offDiag 2) =
      2 * (Real.sqrt (P₁.1.diag 0) * Real.sqrt (P₁.1.diag 1)) := by
    rw [hP1_o2, _root_.map_smul, CayleyDickson.trace_one, smul_eq_mul, hnorm_eq]; ring
  by_cases h1 : P₁.1.diag 1 = 0
  · exact ⟨triality1 v hv, isGeneratedJordanAut_triality1 v hv, h1, hP1_d2,
      triality1_toPlane_diagPoint_two v hv⟩
  · have h1_pos : 0 < P₁.1.diag 1 := lt_of_le_of_ne hd1 (Ne.symm h1)
    have hsum_pos : 0 < P₁.1.diag 0 + P₁.1.diag 1 := by linarith
    set R : ℝ := Real.sqrt (P₁.1.diag 0 + P₁.1.diag 1)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr hsum_pos
    have hR_sq : R ^ 2 = P₁.1.diag 0 + P₁.1.diag 1 := Real.sq_sqrt hsum_pos.le
    set a : ℝ := Real.sqrt (P₁.1.diag 0)
    set b : ℝ := Real.sqrt (P₁.1.diag 1)
    have ha_sq : a ^ 2 = P₁.1.diag 0 := Real.sq_sqrt hd0
    have hb_sq : b ^ 2 = P₁.1.diag 1 := Real.sq_sqrt hd1
    have hfrac_nonneg : 0 ≤ a / R := div_nonneg (Real.sqrt_nonneg _) hR_pos.le
    have hfrac_le : a / R ≤ 1 := by
      rw [div_le_one hR_pos]
      exact Real.sqrt_le_sqrt (by linarith)
    set θ : ℝ := -Real.arccos (a / R)
    have hcos : Real.cos θ = a / R := by
      rw [Real.cos_neg, Real.cos_arccos (by linarith) hfrac_le]
    have hsin : Real.sin θ = -(b / R) := by
      rw [Real.sin_neg, Real.sin_arccos]
      congr 1
      have h1sub : 1 - (a / R) ^ 2 = (b / R) ^ 2 := by
        field_simp [hR_pos.ne']; linarith [ha_sq, hb_sq, hR_sq]
      rw [h1sub, Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) hR_pos.le)]
    refine ⟨(rot01Aut θ).comp (triality1 v hv),
      (IsGeneratedJordanAut.rot01 θ).comp (isGeneratedJordanAut_triality1 v hv), ?_, ?_, ?_⟩
    · rw [JordanAut.toPlane_comp, JordanAut.toPlane_coe]
      change (rot01Aut θ P₁.1).diag 1 = 0
      rw [rot01Aut_diag, Matrix.cons_val_one, Matrix.cons_val_zero, htr, hcos, hsin]
      have hfact :
          (-(b / R)) ^ 2 * P₁.1.diag 0 + (a / R) ^ 2 * P₁.1.diag 1 +
            (a / R) * (-(b / R)) * (2 * (a * b)) =
          ((-(b / R)) * a + (a / R) * b) ^ 2 := by
        linear_combination (-(b / R)) ^ 2 * ha_sq.symm + (a / R) ^ 2 * hb_sq.symm
      rw [hfact]
      have hzero : -(b / R) * a + a / R * b = 0 := by ring
      rw [hzero, zero_pow two_ne_zero]
    · rw [JordanAut.toPlane_comp, JordanAut.toPlane_coe]
      change (rot01Aut θ P₁.1).diag 2 = P.1.diag 2
      rw [rot01Aut_diag_two, hP1_d2]
    · rw [JordanAut.toPlane_comp, triality1_toPlane_diagPoint_two, rot01Aut_toPlane_diagPoint_two]

/-- Transitivity of `IsGeneratedJordanAut` on `CayleyPlane`: every point maps to `basePoint`. -/
theorem exists_generatedJordanAut_toPlane_eq_basePoint (P : CayleyPlane) :
    ∃ Φ : JordanAut, IsGeneratedJordanAut Φ ∧ Φ.toPlane P = basePoint := by
  obtain ⟨Φ₁, hΦ₁, h1_d1, _, _⟩ := exists_rot01_triality1_diag_one_eq_zero P
  set P₂ : CayleyPlane := swap12Aut.toPlane (Φ₁.toPlane P)
  have h2_d2 : P₂.1.diag 2 = 0 := by
    rw [show P₂.1.diag 2 = (Φ₁.toPlane P).1.diag 1 by simp [P₂]]
    exact h1_d1
  obtain ⟨Φ₃, hΦ₃, h3_d1, h3_d2, _⟩ := exists_rot01_triality1_diag_one_eq_zero P₂
  refine ⟨Φ₃.comp (swap12Aut.comp Φ₁),
    hΦ₃.comp (isGeneratedJordanAut_swap12Aut.comp hΦ₁), ?_⟩
  set P₃ : CayleyPlane := (Φ₃.comp (swap12Aut.comp Φ₁)).toPlane P
  have hP3_eq : P₃ = Φ₃.toPlane P₂ := by
    simp [P₃, P₂, JordanAut.toPlane_comp]
  have hd1 : P₃.1.diag 1 = 0 := by rw [hP3_eq]; exact h3_d1
  have hd2 : P₃.1.diag 2 = 0 := by rw [hP3_eq, h3_d2, h2_d2]
  have hd0 : P₃.1.diag 0 = 1 := by
    have htr : P₃.1.diag 0 + P₃.1.diag 1 + P₃.1.diag 2 = 1 := by
      simpa [CompactAlbertAlgebra.trace_apply, Fin.sum_univ_three] using trace_eq_one P₃
    linarith
  have hoff : ∀ i : Fin 3, P₃.1.offDiag i = 0 := by
    intro i
    have hsq := norm_sq_offDiag_eq P₃ i
    have hzero : ‖P₃.1.offDiag i‖ ^ 2 = 0 := by
      match i with
      | 0 => simpa [hd1, hd2] using hsq
      | 1 => simpa [hd2, hd0] using hsq
      | 2 => simpa [hd0, hd1] using hsq
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  refine ext (CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
  · match i with
    | 0 => simp [hd0]
    | 1 => simp [hd1]
    | 2 => simp [hd2]
  · simp [hoff i]

/-- Nonnegativity of `octonionicOverlap P Q`. -/
theorem octonionicOverlap_nonneg (P Q : CayleyPlane) :
    0 ≤ octonionicOverlap P Q := by
  obtain ⟨Φ, _, hΦ⟩ := exists_generatedJordanAut_toPlane_eq_basePoint P
  rw [← octonionicOverlap_toPlane Φ P Q, hΦ, octonionicOverlap_basePoint_left]
  exact diag_nonneg _ 0

/-- Upper bound `octonionicOverlap P Q ≤ 1`. -/
theorem octonionicOverlap_le_one (P Q : CayleyPlane) :
    octonionicOverlap P Q ≤ 1 := by
  obtain ⟨Φ, _, hΦ⟩ := exists_generatedJordanAut_toPlane_eq_basePoint P
  rw [← octonionicOverlap_toPlane Φ P Q, hΦ, octonionicOverlap_basePoint_left]
  exact diag_le_one _ 0

/-- Nonnegativity of `frobInner P.1 Q.1` for `P, Q : CayleyPlane`. -/
theorem frobInner_nonneg_of_cayleyPlane (P Q : CayleyPlane) :
    0 ≤ frobInner P.1 Q.1 :=
  octonionicOverlap_nonneg P Q

/-- Upper bound `frobInner P.1 Q.1 ≤ 1` for `P, Q : CayleyPlane`. -/
theorem frobInner_le_one_of_cayleyPlane (P Q : CayleyPlane) :
    frobInner P.1 Q.1 ≤ 1 :=
  octonionicOverlap_le_one P Q

/-- Cosine of `octonionicDist P Q` equals `√(frobInner P.1 Q.1)`. -/
theorem cos_octonionicDist (P Q : CayleyPlane) :
    Real.cos (octonionicDist P Q) = Real.sqrt (frobInner P.1 Q.1) := by
  rw [octonionicDist_def]
  have h0 : 0 ≤ Real.sqrt (frobInner P.1 Q.1) := Real.sqrt_nonneg _
  have h1 : Real.sqrt (frobInner P.1 Q.1) ≤ 1 := by
    calc Real.sqrt (frobInner P.1 Q.1) ≤ Real.sqrt 1 :=
          Real.sqrt_le_sqrt (frobInner_le_one_of_cayleyPlane P Q)
      _ = 1 := Real.sqrt_one
  exact Real.cos_arccos (by linarith) h1

/-- Squared cosine of `octonionicDist P Q` equals `frobInner P.1 Q.1`. -/
theorem cos_octonionicDist_sq (P Q : CayleyPlane) :
    Real.cos (octonionicDist P Q) ^ 2 = frobInner P.1 Q.1 := by
  rw [cos_octonionicDist, Real.sq_sqrt (frobInner_nonneg_of_cayleyPlane P Q)]

/-- Euclidean inner product `⟪embed P, embed Q⟫_ℝ` equals `cos² (octonionicDist P Q)`. -/
theorem inner_embed_eq_cos_sq (P Q : CayleyPlane) :
    ⟪embed P, embed Q⟫_ℝ = Real.cos (octonionicDist P Q) ^ 2 := by
  rw [inner_embed, cos_octonionicDist_sq]

/-- Chordal distance formula `‖embed P - embed Q‖ = √2 * sin (octonionicDist P Q)`. -/
theorem norm_embed_sub_embed (P Q : CayleyPlane) :
    ‖embed P - embed Q‖ = Real.sqrt 2 * Real.sin (octonionicDist P Q) := by
  have hsin : 0 ≤ Real.sin (octonionicDist P Q) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (octonionicDist_nonneg P Q)
      (le_trans (octonionicDist_le_pi_div_two P Q) (by linarith [Real.pi_pos]))
  have hsq : ‖embed P - embed Q‖ ^ 2 = (Real.sqrt 2 * Real.sin (octonionicDist P Q)) ^ 2 := by
    rw [norm_sub_sq_real, norm_embed, norm_embed, inner_embed_eq_cos_sq, mul_pow,
      Real.sq_sqrt zero_le_two]
    linear_combination 2 * (Real.cos_sq_add_sin_sq (octonionicDist P Q)).symm
  nlinarith [norm_nonneg (embed P - embed Q), mul_nonneg (Real.sqrt_nonneg 2) hsin]

/-- Stabilizer transitivity on spheres around `basePoint`: every `Q : CayleyPlane` maps to
`geodesicPoint (octonionicDist basePoint Q)` under an element of `IsGeneratedJordanAut` fixing
`basePoint`. -/
theorem exists_generatedJordanAut_fix_basePoint_eq_geodesicPoint (Q : CayleyPlane) :
    ∃ Φ : JordanAut, IsGeneratedJordanAut Φ ∧
      Φ.toPlane basePoint = basePoint ∧
      Φ.toPlane Q = geodesicPoint (octonionicDist basePoint Q) := by
  obtain ⟨Ψ, hΨ, hΨ_d1, _, hΨ_e2⟩ := exists_rot01_triality1_diag_one_eq_zero (cycleAut.toPlane Q)
  set Φ₁ : JordanAut := cycleAut.symm.comp (Ψ.comp cycleAut)
  have hΦ₁_gen : IsGeneratedJordanAut Φ₁ :=
    IsGeneratedJordanAut.cycle.symm.comp (hΨ.comp IsGeneratedJordanAut.cycle)
  have hΦ₁_base : Φ₁.toPlane basePoint = basePoint := by
    rw [JordanAut.toPlane_comp, JordanAut.toPlane_comp, cycleAut_toPlane_basePoint, hΨ_e2,
      ← cycleAut_toPlane_basePoint, JordanAut.toPlane_symm_apply]
  set Q₁ : CayleyPlane := Φ₁.toPlane Q
  have hQ1_d2 : Q₁.1.diag 2 = 0 := by
    simpa [Q₁, Φ₁] using hΨ_d1
  obtain ⟨u, hu, huz⟩ := exists_unit_star_mul_eq_norm_smul_one (Q₁.1.offDiag 2)
  set Φ : JordanAut := (triality1 u hu).comp Φ₁
  refine ⟨Φ, (isGeneratedJordanAut_triality1 u hu).comp hΦ₁_gen, ?_, ?_⟩
  · rw [JordanAut.toPlane_comp, hΦ₁_base, triality1_toPlane_basePoint]
  · set Q₂ : CayleyPlane := Φ.toPlane Q
    set θ : ℝ := octonionicDist basePoint Q
    have hθ0 : 0 ≤ θ := octonionicDist_nonneg basePoint Q
    have hθ1 : θ ≤ Real.pi / 2 := octonionicDist_le_pi_div_two basePoint Q
    have hcos_nonneg : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ1⟩
    have hsin_nonneg : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
    have hd0 : Q₂.1.diag 0 = Real.cos θ ^ 2 := by
      have hov : frobInner basePoint.1 Q₂.1 = frobInner basePoint.1 Q.1 := by
        have hbase : Φ.toPlane basePoint = basePoint := by
          rw [JordanAut.toPlane_comp, hΦ₁_base, triality1_toPlane_basePoint]
        simpa only [hbase] using Φ.frobInner_toPlane basePoint Q
      rw [← frobInner_basePoint_left Q₂, hov, ← cos_octonionicDist_sq basePoint Q]
    have hd2 : Q₂.1.diag 2 = 0 := by
      simpa [Q₂, Φ, Q₁] using hQ1_d2
    have hd1 : Q₂.1.diag 1 = Real.sin θ ^ 2 := by
      have htr : Q₂.1.diag 0 + Q₂.1.diag 1 + Q₂.1.diag 2 = 1 := by
        simpa [CompactAlbertAlgebra.trace_apply, Fin.sum_univ_three] using trace_eq_one Q₂
      linear_combination htr - hd0 - hd2 - Real.cos_sq_add_sin_sq θ
    have ho0 : Q₂.1.offDiag 0 = 0 := by
      have hsq : ‖Q₂.1.offDiag 0‖ ^ 2 = 0 := by
        simpa [hd2] using norm_sq_offDiag_eq Q₂ 0
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have ho1 : Q₂.1.offDiag 1 = 0 := by
      have hsq : ‖Q₂.1.offDiag 1‖ ^ 2 = 0 := by
        simpa [hd2] using norm_sq_offDiag_eq Q₂ 1
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have ho2 : Q₂.1.offDiag 2 = (Real.sin θ * Real.cos θ) • (1 : DivisionOctonionReal) := by
      have hnorm : ‖Q₁.1.offDiag 2‖ = Real.sin θ * Real.cos θ := by
        have hsq : ‖Q₁.1.offDiag 2‖ ^ 2 = (Real.sin θ * Real.cos θ) ^ 2 := by
          have hq1_d0 : Q₁.1.diag 0 = Real.cos θ ^ 2 := by simpa [Q₂, Φ, Q₁] using hd0
          have hq1_d1 : Q₁.1.diag 1 = Real.sin θ ^ 2 := by simpa [Q₂, Φ, Q₁] using hd1
          have hns := norm_sq_offDiag_eq Q₁ 2
          simp only [Fin.isValue, Fin.reduceAdd, hq1_d0, hq1_d1] at hns
          linarith [show Real.cos θ ^ 2 * Real.sin θ ^ 2 = (Real.sin θ * Real.cos θ) ^ 2 by ring]
        nlinarith [norm_nonneg (Q₁.1.offDiag 2), mul_nonneg hsin_nonneg hcos_nonneg]
      rw [hnorm] at huz
      simpa [Q₂, Φ, Q₁] using huz
    refine ext (CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
    · match i with
      | 0 => simp [hd0]
      | 1 => simp [hd1]
      | 2 => simp [hd2]
    · match i with
      | 0 => simp [ho0]
      | 1 => simp [ho1]
      | 2 => simp [ho2]

/-- **Two-point homogeneity of `𝕆ℙ²`**: any two pairs of points in `CayleyPlane` at the same
Fubini–Study distance are carried to one another by a generated Jordan automorphism. -/
theorem octonionic_exists_generatedJordanAut_pair_eq {P₁ P₂ Q₁ Q₂ : CayleyPlane}
    (h : octonionicDist P₁ P₂ = octonionicDist Q₁ Q₂) :
    ∃ Φ : JordanAut, IsGeneratedJordanAut Φ ∧ Φ.toPlane P₁ = Q₁ ∧ Φ.toPlane P₂ = Q₂ := by
  obtain ⟨Φ₁, hΦ₁, hP1⟩ := exists_generatedJordanAut_toPlane_eq_basePoint P₁
  obtain ⟨Φ₂, hΦ₂, hΦ2_base, hP2⟩ :=
    exists_generatedJordanAut_fix_basePoint_eq_geodesicPoint (Φ₁.toPlane P₂)
  obtain ⟨Ψ₁, hΨ₁, hQ1⟩ := exists_generatedJordanAut_toPlane_eq_basePoint Q₁
  obtain ⟨Ψ₂, hΨ₂, hΨ2_base, hQ2⟩ :=
    exists_generatedJordanAut_fix_basePoint_eq_geodesicPoint (Ψ₁.toPlane Q₂)
  have hd_eq : octonionicDist basePoint (Φ₁.toPlane P₂) =
      octonionicDist basePoint (Ψ₁.toPlane Q₂) := by
    calc octonionicDist basePoint (Φ₁.toPlane P₂)
        = octonionicDist (Φ₁.toPlane P₁) (Φ₁.toPlane P₂) := by rw [hP1]
      _ = octonionicDist P₁ P₂ := octonionicDist_toPlane Φ₁ P₁ P₂
      _ = octonionicDist Q₁ Q₂ := h
      _ = octonionicDist (Ψ₁.toPlane Q₁) (Ψ₁.toPlane Q₂) := (octonionicDist_toPlane Ψ₁ Q₁ Q₂).symm
      _ = octonionicDist basePoint (Ψ₁.toPlane Q₂) := by rw [hQ1]
  refine ⟨(Ψ₂.comp Ψ₁).symm.comp (Φ₂.comp Φ₁),
    (hΨ₂.comp hΨ₁).symm.comp (hΦ₂.comp hΦ₁), ?_, ?_⟩
  · have hstep : (Φ₂.comp Φ₁).toPlane P₁ = (Ψ₂.comp Ψ₁).toPlane Q₁ := by
      rw [JordanAut.toPlane_comp, JordanAut.toPlane_comp, hP1, hQ1, hΦ2_base, hΨ2_base]
    rw [JordanAut.toPlane_comp, hstep, JordanAut.toPlane_symm_apply]
  · have hstep : (Φ₂.comp Φ₁).toPlane P₂ = (Ψ₂.comp Ψ₁).toPlane Q₂ := by
      rw [JordanAut.toPlane_comp, JordanAut.toPlane_comp, hP2, hd_eq, ← hQ2]
    rw [JordanAut.toPlane_comp, hstep, JordanAut.toPlane_symm_apply]

/-! ### Part 3: Metric Space, Bilipschitz Embedding, and Compactness -/

/-- Separation of points: `octonionicDist P Q = 0 ↔ P = Q`. -/
theorem octonionicDist_eq_zero_iff (P Q : CayleyPlane) :
    octonionicDist P Q = 0 ↔ P = Q := by
  constructor
  · intro h
    have hnorm : ‖embed P - embed Q‖ = 0 := by
      rw [norm_embed_sub_embed, h, Real.sin_zero, mul_zero]
    exact injective_embed (sub_eq_zero.mp (norm_eq_zero.mp hnorm))
  · rintro rfl
    exact octonionicDist_self P

/-- Triangle inequality for the Fubini–Study distance on `CayleyPlane`. -/
theorem octonionicDist_triangle (P Q R : CayleyPlane) :
    octonionicDist P R ≤ octonionicDist P Q + octonionicDist Q R := by
  set θ : ℝ := octonionicDist Q P
  set ψ : ℝ := octonionicDist Q R
  have hθ0 : 0 ≤ θ := octonionicDist_nonneg Q P
  have hθ1 : θ ≤ Real.pi / 2 := octonionicDist_le_pi_div_two Q P
  have hψ0 : 0 ≤ ψ := octonionicDist_nonneg Q R
  have hψ1 : ψ ≤ Real.pi / 2 := octonionicDist_le_pi_div_two Q R
  rw [octonionicDist_symm P Q]
  by_cases hsum : Real.pi / 2 ≤ θ + ψ
  · exact le_trans (octonionicDist_le_pi_div_two P R) hsum
  · push Not at hsum
    obtain ⟨Φ₁, _, hQ⟩ := exists_generatedJordanAut_toPlane_eq_basePoint Q
    obtain ⟨Φ₂, _, hΦ2_base, hP'⟩ :=
      exists_generatedJordanAut_fix_basePoint_eq_geodesicPoint (Φ₁.toPlane P)
    set Φ : JordanAut := Φ₂.comp Φ₁
    have hΦQ : Φ.toPlane Q = basePoint := by rw [JordanAut.toPlane_comp, hQ, hΦ2_base]
    have hθ_eq : octonionicDist basePoint (Φ₁.toPlane P) = θ := by
      rw [← hQ, octonionicDist_toPlane]
    have hΦP : Φ.toPlane P = geodesicPoint θ := by
      rw [JordanAut.toPlane_comp, hP', hθ_eq]
    set R' : CayleyPlane := Φ.toPlane R
    have hψ_eq : octonionicDist basePoint R' = ψ := by
      rw [← hΦQ, octonionicDist_toPlane]
    have hd0 : R'.1.diag 0 = Real.cos ψ ^ 2 := by
      rw [← frobInner_basePoint_left R', ← cos_octonionicDist_sq basePoint R', hψ_eq]
    have hcosθ : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ1⟩
    have hsinθ : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
    have hcosψ : 0 ≤ Real.cos ψ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hψ1⟩
    have hsinψ : 0 ≤ Real.sin ψ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hψ0 (by linarith [Real.pi_pos])
    set b : ℝ := Real.sqrt (R'.1.diag 1)
    have hb0 : 0 ≤ b := Real.sqrt_nonneg _
    have hb_sq : b ^ 2 = R'.1.diag 1 := Real.sq_sqrt (diag_nonneg R' 1)
    have hb_le : b ≤ Real.sin ψ := by
      have htr : R'.1.diag 0 + R'.1.diag 1 + R'.1.diag 2 = 1 := by
        simpa [CompactAlbertAlgebra.trace_apply, Fin.sum_univ_three] using trace_eq_one R'
      have hd1_le : R'.1.diag 1 ≤ Real.sin ψ ^ 2 := by
        linarith [diag_nonneg R' 2, Real.cos_sq_add_sin_sq ψ, htr, hd0]
      nlinarith [hb_sq, hsinψ, hb0]
    have hnorm_o2 : ‖R'.1.offDiag 2‖ = Real.cos ψ * b := by
      have hsq : ‖R'.1.offDiag 2‖ ^ 2 = (Real.cos ψ * b) ^ 2 := by
        have hns := norm_sq_offDiag_eq R' 2
        simp only [Fin.isValue, Fin.reduceAdd, hd0, ← hb_sq] at hns
        linarith [show Real.cos ψ ^ 2 * b ^ 2 = (Real.cos ψ * b) ^ 2 by ring]
      nlinarith [norm_nonneg (R'.1.offDiag 2), mul_nonneg hcosψ hb0]
    have hcs : -(Real.cos ψ * b) ≤ ⟪(1 : DivisionOctonionReal), R'.1.offDiag 2⟫_ℝ := by
      have h := abs_real_inner_le_norm (1 : DivisionOctonionReal) (R'.1.offDiag 2)
      have h1 : ‖(1 : DivisionOctonionReal)‖ = 1 := by simp
      rw [h1, one_mul, hnorm_o2, abs_le] at h
      exact h.1
    have hfrob_eq : frobInner (geodesicPoint θ).1 R'.1 =
        Real.cos θ ^ 2 * Real.cos ψ ^ 2 + Real.sin θ ^ 2 * b ^ 2 +
          2 * (Real.sin θ * Real.cos θ) * ⟪(1 : DivisionOctonionReal), R'.1.offDiag 2⟫_ℝ := by
      rw [frobInner_eq_sum_diag_add_two_mul_inner, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [geodesicPoint_diag, geodesicPoint_offDiag, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        zero_mul, add_zero, inner_zero_left, zero_add, real_inner_smul_left, hd0, hb_sq]
      ring
    have hlin_ge : Real.cos (θ + ψ) ≤ Real.cos θ * Real.cos ψ - Real.sin θ * b := by
      rw [Real.cos_add]
      nlinarith [hb_le, hsinθ]
    have hcos_sum_nonneg : 0 ≤ Real.cos (θ + ψ) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hsum.le⟩
    have hfrob_ge : Real.cos (θ + ψ) ^ 2 ≤ frobInner (geodesicPoint θ).1 R'.1 := by
      have h1 : (Real.cos θ * Real.cos ψ - Real.sin θ * b) ^ 2 ≤
          frobInner (geodesicPoint θ).1 R'.1 := by
        rw [hfrob_eq]
        nlinarith [mul_nonneg hsinθ hcosθ, hcs]
      nlinarith [hlin_ge, hcos_sum_nonneg]
    have hsqrt_ge : Real.cos (θ + ψ) ≤ Real.sqrt (frobInner (geodesicPoint θ).1 R'.1) := by
      calc Real.cos (θ + ψ) = Real.sqrt (Real.cos (θ + ψ) ^ 2) :=
        (Real.sqrt_sq hcos_sum_nonneg).symm
        _ ≤ Real.sqrt (frobInner (geodesicPoint θ).1 R'.1) := Real.sqrt_le_sqrt hfrob_ge
    rw [← octonionicDist_toPlane Φ P R, hΦP, octonionicDist_def]
    calc Real.arccos (Real.sqrt (frobInner (geodesicPoint θ).1 R'.1))
        ≤ Real.arccos (Real.cos (θ + ψ)) := Real.arccos_le_arccos hsqrt_ge
      _ = θ + ψ := Real.arccos_cos (by linarith) (by linarith [Real.pi_pos])

/-- Metric space structure on `CayleyPlane` given by the Fubini–Study distance `octonionicDist`. -/
instance instMetricSpaceCayleyPlane : MetricSpace CayleyPlane where
  dist := octonionicDist
  dist_self := octonionicDist_self
  dist_comm := octonionicDist_symm
  dist_triangle := octonionicDist_triangle
  eq_of_dist_eq_zero {P Q} h := (octonionicDist_eq_zero_iff P Q).mp h

/-- Definitional equality between metric `dist` and `octonionicDist` on `CayleyPlane`. -/
@[simp] theorem dist_eq_octonionicDist (P Q : CayleyPlane) :
    dist P Q = octonionicDist P Q := rfl

/-- Joint continuity of `octonionicDist` on `CayleyPlane × CayleyPlane`. -/
theorem continuous_octonionicDist :
    Continuous (fun p : CayleyPlane × CayleyPlane ↦ octonionicDist p.1 p.2) :=
  continuous_dist

/-- Every `JordanAut` acts isometrically on `CayleyPlane`. -/
theorem isometry_toPlane (Φ : JordanAut) : Isometry Φ.toPlane :=
  Isometry.of_dist_eq fun P Q ↦ octonionicDist_toPlane Φ P Q

/-- Every `JordanAut` acts continuously on `CayleyPlane`. -/
theorem continuous_toPlane (Φ : JordanAut) : Continuous Φ.toPlane :=
  (isometry_toPlane Φ).continuous

/-- `embed` is `√2`-Lipschitz with respect to `octonionicDist`. -/
theorem lipschitzWith_embed :
    LipschitzWith ⟨Real.sqrt 2, Real.sqrt_nonneg 2⟩ embed := by
  refine LipschitzWith.of_dist_le_mul fun P Q ↦ ?_
  rw [dist_eq_norm, norm_embed_sub_embed, dist_eq_octonionicDist]
  exact mul_le_mul_of_nonneg_left (Real.sin_le (octonionicDist_nonneg P Q)) (Real.sqrt_nonneg 2)

/-- `embed` is `(π / (2 √2))`-antilipschitz with respect to `octonionicDist`. -/
theorem antilipschitzWith_embed :
    AntilipschitzWith ⟨Real.pi / (2 * Real.sqrt 2), by positivity⟩ embed := by
  refine AntilipschitzWith.of_le_mul_dist fun P Q ↦ ?_
  rw [dist_eq_norm, norm_embed_sub_embed, dist_eq_octonionicDist]
  have hsin : 2 / Real.pi * octonionicDist P Q ≤ Real.sin (octonionicDist P Q) :=
    Real.mul_le_sin (octonionicDist_nonneg P Q) (octonionicDist_le_pi_div_two P Q)
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmul := mul_le_mul_of_nonneg_left hsin (show 0 ≤ Real.pi / 2 by positivity)
  have hcancel : Real.pi / 2 * (2 / Real.pi * octonionicDist P Q) = octonionicDist P Q := by
    field_simp [hpi.ne']
  calc octonionicDist P Q
      = Real.pi / 2 * (2 / Real.pi * octonionicDist P Q) := hcancel.symm
    _ ≤ Real.pi / 2 * Real.sin (octonionicDist P Q) := hmul
    _ = Real.pi / (2 * Real.sqrt 2) * (Real.sqrt 2 * Real.sin (octonionicDist P Q)) := by
        field_simp [hsqrt.ne']

/-- Continuity of the Frobenius embedding `embed`. -/
theorem continuous_embed : Continuous embed :=
  lipschitzWith_embed.continuous

/-- `embed` is a topological inducing map onto its image in `EuclideanSpace ℝ (Fin 27)`. -/
theorem isInducing_embed : Topology.IsInducing embed :=
  (antilipschitzWith_embed.isUniformInducing lipschitzWith_embed.uniformContinuous).isInducing

private theorem isClosed_range_embed : IsClosed (Set.range embed) := by
  set B : EuclideanSpace ℝ (Fin 27) →ₗ[ℝ] EuclideanSpace ℝ (Fin 27) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 27) :=
    LinearMap.mk₂ ℝ (fun u v ↦ frobCoordEquiv (frobCoordEquiv.symm u * frobCoordEquiv.symm v))
      (fun u₁ u₂ v ↦ by simp [add_mul])
      (fun r u v ↦ by simp [smul_mul_assoc])
      (fun u v₁ v₂ ↦ by simp [mul_add])
      (fun r u v ↦ by simp [mul_smul_comm])
  let BL : EuclideanSpace ℝ (Fin 27) →L[ℝ] EuclideanSpace ℝ (Fin 27) →L[ℝ]
      EuclideanSpace ℝ (Fin 27) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ (B u).toContinuousLinearMap
        map_add' := fun u₁ u₂ ↦ by ext v; simp [B]
        map_smul' := fun r u ↦ by ext v; simp [B] }
  have hsq_cont : Continuous (fun v : EuclideanSpace ℝ (Fin 27) ↦
      frobCoordEquiv (frobCoordEquiv.symm v * frobCoordEquiv.symm v)) := by
    have heq : (fun v : EuclideanSpace ℝ (Fin 27) ↦
        frobCoordEquiv (frobCoordEquiv.symm v * frobCoordEquiv.symm v)) =
        fun v ↦ (BL v) v := rfl
    rw [heq]
    exact BL.continuous₂.comp (continuous_id.prodMk continuous_id)
  have htr_cont : Continuous (fun v : EuclideanSpace ℝ (Fin 27) ↦
      CompactAlbertAlgebra.trace (frobCoordEquiv.symm v)) :=
    (CompactAlbertAlgebra.trace.comp
      frobCoordEquiv.symm.toLinearMap).continuous_of_finiteDimensional
  have hrange : Set.range embed =
      { v : EuclideanSpace ℝ (Fin 27) |
          frobCoordEquiv (frobCoordEquiv.symm v * frobCoordEquiv.symm v) = v } ∩
      { v : EuclideanSpace ℝ (Fin 27) |
          CompactAlbertAlgebra.trace (frobCoordEquiv.symm v) = 1 } := by
    ext v
    constructor
    · rintro ⟨P, rfl⟩
      rw [embed_def]
      exact ⟨by simp [mul_self P], by
        change CompactAlbertAlgebra.trace (frobCoordEquiv.symm (frobCoordEquiv P.1)) = 1
        rw [frobCoordEquiv.symm_apply_apply]
        exact trace_eq_one P⟩
    · rintro ⟨h1, h2⟩
      have hmul : frobCoordEquiv.symm v * frobCoordEquiv.symm v = frobCoordEquiv.symm v :=
        frobCoordEquiv.injective (by simpa using h1)
      let P : CayleyPlane := ⟨frobCoordEquiv.symm v, hmul, h2⟩
      refine ⟨P, ?_⟩
      rw [embed_def]
      exact frobCoordEquiv.apply_symm_apply v
  rw [hrange]
  exact (isClosed_eq hsq_cont continuous_id).inter (isClosed_eq htr_cont continuous_const)

/-- `embed` is a closed topological embedding of `CayleyPlane` into `EuclideanSpace ℝ (Fin 27)`. -/
theorem isClosedEmbedding_embed : Topology.IsClosedEmbedding embed :=
  ⟨⟨isInducing_embed, injective_embed⟩, isClosed_range_embed⟩

/-- Compactness of `CayleyPlane` via its closed embedding into the unit ball of `ℝ²⁷`. -/
instance instCompactSpaceCayleyPlane : CompactSpace CayleyPlane := by
  refine ⟨?_⟩
  have hsub : Set.range embed ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 27)) 1 := by
    rintro _ ⟨P, rfl⟩
    simp [mem_closedBall, dist_zero_right, norm_embed]
  have hcomp : IsCompact (Set.range embed) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 27)) 1).of_isClosed_subset
      isClosed_range_embed hsub
  simpa using isClosedEmbedding_embed.isCompact_preimage hcomp

/-- Second-countability of `CayleyPlane` induced via `embed`. -/
instance instSecondCountableTopologyCayleyPlane : SecondCountableTopology CayleyPlane :=
  isInducing_embed.secondCountableTopology

/-- Continuity of the `i`-th diagonal coordinate map `P ↦ P.1.diag i` on `CayleyPlane`. -/
theorem continuous_diag (i : Fin 3) :
    Continuous (fun P : CayleyPlane ↦ P.1.diag i) := by
  let L : EuclideanSpace ℝ (Fin 27) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ (frobCoordEquiv.symm v).diag i
      map_add' := fun u v ↦ by simp
      map_smul' := fun r v ↦ by simp }
  have heq : (fun P : CayleyPlane ↦ P.1.diag i) = L ∘ embed := by
    funext P; simp [L, embed_def]
  rw [heq]
  exact L.continuous_of_finiteDimensional.comp continuous_embed

/-- Continuity of the `i`-th off-diagonal octonion coordinate `P ↦ P.1.offDiag i` on
`CayleyPlane`. -/
theorem continuous_offDiag (i : Fin 3) :
    Continuous (fun P : CayleyPlane ↦ P.1.offDiag i) := by
  let L : EuclideanSpace ℝ (Fin 27) →ₗ[ℝ] DivisionOctonionReal :=
    { toFun := fun v ↦ (frobCoordEquiv.symm v).offDiag i
      map_add' := fun u v ↦ by simp
      map_smul' := fun r v ↦ by simp }
  have heq : (fun P : CayleyPlane ↦ P.1.offDiag i) = L ∘ embed := by
    funext P; simp [L, embed_def]
  rw [heq]
  exact L.continuous_of_finiteDimensional.comp continuous_embed

/-- The affine chart domain `{ P : CayleyPlane | 0 < P.1.diag 0 }` is open in `CayleyPlane`. -/
theorem isOpen_diag_zero_pos :
    IsOpen { P : CayleyPlane | 0 < P.1.diag 0 } :=
  isOpen_lt continuous_const (continuous_diag 0)

/-- Continuity of the standard affine chart `(x, y) ↦ affineChartPoint x y`. -/
theorem continuous_affineChartPoint :
    Continuous (fun p : DivisionOctonionReal × DivisionOctonionReal ↦
      affineChartPoint p.1 p.2) := by
  rw [isInducing_embed.continuous_iff]
  let L : (Fin 3 → ℝ) × (Fin 3 → DivisionOctonionReal) →ₗ[ℝ] EuclideanSpace ℝ (Fin 27) :=
    frobCoordEquiv.toLinearMap.comp (CompactAlbertAlgebra.linearEquivProd ℝ ℝ).symm.toLinearMap
  have hS : Continuous (fun p : DivisionOctonionReal × DivisionOctonionReal ↦
      (1 : ℝ) + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
    fun_prop
  have hS_ne : ∀ p : DivisionOctonionReal × DivisionOctonionReal,
      (1 : ℝ) + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≠ 0 := fun p ↦ by positivity
  have hdiag : Continuous (fun p : DivisionOctonionReal × DivisionOctonionReal ↦
      (affineChartPoint p.1 p.2).1.diag) := by
    refine continuous_pi fun i ↦ ?_
    match i with
    | 0 =>
      have heq : (fun p : DivisionOctonionReal × DivisionOctonionReal ↦
          (affineChartPoint p.1 p.2).1.diag 0) =
          fun p ↦ 1 / (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
        funext p; simp
      rw [heq]; exact continuous_const.div hS hS_ne
    | 1 =>
      have heq : (fun p : DivisionOctonionReal × DivisionOctonionReal ↦
          (affineChartPoint p.1 p.2).1.diag 1) =
          fun p ↦ ‖p.1‖ ^ 2 / (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
        funext p; simp [affineChartPoint_diag]
      rw [heq]; exact (continuous_norm.comp continuous_fst |>.pow 2).div hS hS_ne
    | 2 =>
      have heq : (fun p : DivisionOctonionReal × DivisionOctonionReal ↦
          (affineChartPoint p.1 p.2).1.diag 2) =
          fun p ↦ ‖p.2‖ ^ 2 / (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
        funext p; simp [affineChartPoint_diag]
      rw [heq]; exact (continuous_norm.comp continuous_snd |>.pow 2).div hS hS_ne
  have hoff : Continuous (fun p : DivisionOctonionReal × DivisionOctonionReal ↦
      (affineChartPoint p.1 p.2).1.offDiag) := by
    refine continuous_pi fun i ↦ ?_
    have hSinv : Continuous (fun p : DivisionOctonionReal × DivisionOctonionReal ↦
        (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)⁻¹) := hS.inv₀ hS_ne
    have hstar : Continuous (star : DivisionOctonionReal → DivisionOctonionReal) :=
      (CayleyDickson.contDiff_star (n := 0)).continuous
    match i with
    | 0 =>
      have heq : (fun p : DivisionOctonionReal × DivisionOctonionReal ↦
          (affineChartPoint p.1 p.2).1.offDiag 0) =
          fun p ↦ (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)⁻¹ • (star p.1 * p.2) := by
        funext p; simp [affineChartPoint_offDiag]
      rw [heq]
      exact hSinv.smul ((hstar.comp continuous_fst).mul continuous_snd)
    | 1 =>
      have heq : (fun p : DivisionOctonionReal × DivisionOctonionReal ↦
          (affineChartPoint p.1 p.2).1.offDiag 1) =
          fun p ↦ (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)⁻¹ • star p.2 := by
        funext p; simp [affineChartPoint_offDiag]
      rw [heq]
      exact hSinv.smul (hstar.comp continuous_snd)
    | 2 =>
      have heq : (fun p : DivisionOctonionReal × DivisionOctonionReal ↦
          (affineChartPoint p.1 p.2).1.offDiag 2) =
          fun p ↦ (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)⁻¹ • p.1 := by
        funext p; simp [affineChartPoint_offDiag]
      rw [heq]
      exact hSinv.smul continuous_fst
  have hcomp : (embed ∘ fun p : DivisionOctonionReal × DivisionOctonionReal ↦
      affineChartPoint p.1 p.2) =
      fun p ↦ L ((affineChartPoint p.1 p.2).1.diag, (affineChartPoint p.1 p.2).1.offDiag) := by
    funext p
    simp [L, embed_def, CompactAlbertAlgebra.linearEquivProd_symm_apply]
  rw [hcomp]
  exact L.continuous_of_finiteDimensional.comp (hdiag.prodMk hoff)

end OctonionicProjectivePlane

end
